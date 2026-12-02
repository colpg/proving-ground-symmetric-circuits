import Sym.Statements

open Circuits
namespace DxFour

private abbrev W := BitVec 16
private def fill (b : Bool) : W := if b then 65535 else 0
private theorem bitFill (b : Bool) (k : Nat) (hk : k<16) : (fill b).getLsbD k = b := by
  cases b
  · simp [fill]
  · change (BitVec.allOnes 16).getLsbD k = true
    rw [BitVec.getLsbD_allOnes];exact decide_eq_true hk

private def lut (o : Nat) (a b : W) : W :=
  ((~~~a &&& ~~~b) &&& fill (o.testBit 0)) ||| ((~~~a &&& b) &&& fill (o.testBit 1)) |||
  ((a &&& ~~~b) &&& fill (o.testBit 2)) ||| ((a &&& b) &&& fill (o.testBit 3))

private theorem bitLut (o : Nat) (a b : W) (k : Nat) (hk : k<16) :
    (lut o a b).getLsbD k = o.testBit (2*(a.getLsbD k).toNat+(b.getLsbD k).toNat) := by
  simp only [lut,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,bitFill _ _ hk,
    decide_eq_true hk,Bool.true_and]
  cases a.getLsbD k <;> cases b.getLsbD k <;> simp

private def more (p : List W) : List W :=
  (p.flatMap fun a => p.flatMap fun b => (List.range 16).map fun o => lut o a b).eraseDups
private theorem allowed (p : List W) (a b : W) (ha : a∈p) (hb : b∈p) (o : Nat) :
    lut o a b ∈ more p := by
  have bit (i : Nat) (h : i<4) : (o%16).testBit i=o.testBit i := by
    change (o%2^4).testBit i=o.testBit i
    rw [Nat.testBit_mod_two_pow];simp [h]
  have same : lut (o%16) a b=lut o a b := by
    unfold lut
    rw [bit 0 (by decide),bit 1 (by decide),bit 2 (by decide),bit 3 (by decide)]
  unfold more
  rw [List.mem_eraseDups,List.mem_flatMap]
  refine ⟨a,ha,?_⟩
  rw [List.mem_flatMap]
  refine ⟨b,hb,?_⟩
  exact List.mem_map.mpr ⟨o%16,List.mem_range.mpr (Nat.mod_lt _ (by decide)),same⟩

private def tabRun (gs : List Gate) (ws : List W) :=
  gs.foldl (fun w g => w ++ [lut g.op (w.getD g.a 0) (w.getD g.b 0)]) ws
private def row (ws : List W) (k : Nat) := ws.map (fun w => w.getLsbD k)
private theorem readRow (ws : List W) (k i : Nat) :
    (row ws k).getD i false = (ws.getD i 0).getLsbD k := by
  induction ws generalizing i with
  | nil => simp [row,List.getD_eq_getElem?_getD]
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => simpa [row,List.getD_eq_getElem?_getD] using ih i
private theorem rows (gs : List Gate) (ws : List W) (k : Nat) (hk : k<16) :
    row (tabRun gs ws) k = run gs (row ws k) := by
  induction gs generalizing ws with
  | nil => rfl
  | cons g gs ih =>
    simp only [tabRun,List.foldl_cons,run]
    change row (tabRun gs _) k = run gs (row ws k ++ [g.eval (row ws k)])
    rw [ih]
    congr 1
    simp only [row,List.map_append,List.map_cons,List.map_nil]
    change (ws.map (fun z => z.getLsbD k) ++ [(lut g.op (ws.getD g.a 0) (ws.getD g.b 0)).getLsbD k]) = _ 
    rw [bitLut _ _ _ _ hk,←readRow,←readRow]
    rfl

private theorem appended (ws p : List W) (z : W) (old : ∀ j,ws.getD j 0∈p) (j : Nat) :
    (ws++[z]).getD j 0∈z::p := by
  by_cases eq : j=ws.length
  · subst j;simp [List.getD_eq_getElem?_getD,List.getElem?_concat_length]
  · have h : (ws++[z]).getD j 0=ws.getD j 0 := by
      simp only [List.getD_eq_getElem?_getD]
      by_cases hl : j<ws.length
      · rw [List.getElem?_append_left hl]
      · rw [List.getElem?_eq_none (by simp;omega), List.getElem?_eq_none (by omega)]
    exact h ▸ List.mem_cons_of_mem _ (old j)

private theorem snocInd {P : List Gate → Prop} (nil : P [])
    (snoc : ∀ gs g, P gs → P (gs ++ [g])) (gs : List Gate) : P gs := by
  have aux : ∀ xs : List Gate, P xs.reverse := by
    intro xs
    induction xs with
    | nil => exact nil
    | cons g xs ih => simpa using snoc xs.reverse g ih
  simpa using aux gs.reverse

private theorem push (gs : List Gate) (g : Gate) (x : List Bool) :
    run (gs ++ [g]) x = run gs x ++ [g.eval (run gs x)] := by
  simp [run,List.foldl_append]

private theorem width (gs : List Gate) (x : List Bool) :
    (run gs x).length = x.length+gs.length := by
  induction gs using snocInd with
  | nil => simp [run]
  | snoc gs g ih => simp [push,ih,Nat.add_assoc]

private theorem readPush (x : List Bool) (b : Bool) (i : Nat) :
    (x ++ [b]).getD i false = if i=x.length then b else x.getD i false := by
  by_cases eq : i=x.length
  · subst i;simp [List.getD_eq_getElem?_getD,List.getElem?_concat_length]
  · simp only [eq,if_false,List.getD_eq_getElem?_getD]
    by_cases hl : i<x.length
    · rw [List.getElem?_append_left hl]
    · rw [List.getElem?_eq_none (by simp;omega), List.getElem?_eq_none (by omega)]

private def Agree (xs ys : List Bool) (q : List Nat) :=
  ∀ j, j∈q → xs.getD j false = ys.getD j false

private theorem support (gs : List Gate) (n : Nat) (q : List Nat) :
    ∃ t : List Nat, t.length ≤ q.length+gs.length ∧
      ∀ x y : List Bool, x.length=n → y.length=n → Agree x y t →
        Agree (run gs x) (run gs y) q := by
  induction gs using snocInd generalizing q with
  | nil => exact ⟨q,by simp,fun _ _ _ _ h => h⟩
  | snoc gs g ih =>
    let p := n+gs.length
    let q' := if p∈q then g.a :: g.b :: q.erase p else q
    have bound : q'.length ≤ q.length+1 := by
      by_cases h : p∈q
      · have pos : 0<q.length := List.length_pos_of_mem h
        simp [q',h,List.length_erase];omega
      · simp [q',h]
    obtain ⟨t,ht,hs⟩ := ih q'
    refine ⟨t,by simp only [List.length_append,List.length_singleton];omega,?_⟩
    intro x y hx hy hxy j hj
    have before := hs x y hx hy hxy
    simp only [push,readPush,width,hx,hy]
    by_cases eq : j=p
    · have hm : p∈q := eq ▸ hj
      have ha := before g.a (by simp [q',hm])
      have hb := before g.b (by simp [q',hm])
      simp only [show j=n+gs.length from eq,if_true,Gate.eval,ha,hb]
    · have keep : j∈q' := by
        by_cases hm : p∈q
        · have he := (List.mem_erase_of_ne eq).2 hj
          simp [q',hm,he]
        · simpa [q',hm] using hj
      simpa [show j≠n+gs.length from eq] using before j keep


private def start : List W := [43690,52428,61680,65280]
private def pool : List W := [0,43690,52428,61680,65280]
private theorem inputRows : ∀ k, k<16 → row start k=bits 4 k := by decide
private theorem startMem (i : Nat) : start.getD i 0 ∈ pool := by
  rcases i with _|i; · decide
  rcases i with _|i; · decide
  rcases i with _|i; · decide
  rcases i with _|i; · decide
  simp [start,pool,List.getD_eq_getElem?_getD]
private def pick (x y : W) (i : Fin 7) : W := (y::x::pool).getD i.val 0
private theorem represented {x y a : W} (h : a∈y::x::pool) : ∃ i, pick x y i=a := by
  obtain ⟨j,hj,e⟩ := List.getElem_of_mem h
  refine ⟨⟨j,by simpa [pool] using hj⟩,?_⟩
  simpa [pick,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj] using e
private def selector (w : W) (i : Nat) : W := if w.getLsbD i then w else ~~~w
private def common (a b c : W) (i : Nat) : W := selector a i &&& selector b i &&& selector c i &&& 32766
private def test (a b c : W) := (common a b c 0 != 0) || (common a b c 15 != 0)
private def Agree3 (a b c : W) (i j : Nat) := a.getLsbD i=a.getLsbD j ∧ b.getLsbD i=b.getLsbD j ∧ c.getLsbD i=c.getLsbD j
private theorem selected {w : W} {i j : Nat} (hj : j<16) (h : (selector w i).getLsbD j=true) :
    w.getLsbD i=w.getLsbD j := by
  cases p:w.getLsbD i <;> cases q:w.getLsbD j <;> simp_all [selector,BitVec.getLsbD_not]
private theorem maskRow : ∀ j, j<16 → (32766:W).getLsbD j=true → j≠0 ∧ j≠15 := by decide
private theorem hit {a b c : W} {i : Nat} (h : common a b c i ≠ 0) :
    ∃ j, j<16 ∧ j≠0 ∧ j≠15 ∧ Agree3 a b c i j := by
  have ex : ∃ j, j<16 ∧ (common a b c i).getLsbD j=true := by
    apply Classical.byContradiction; intro no;apply h
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    cases e : (common a b c i).getLsbD j with
    | false => simp
    | true => exact (no ⟨j,hj,e⟩).elim
  obtain ⟨j,hj,ok⟩ := ex
  simp only [common,BitVec.getLsbD_and,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨ha,hb⟩,hc⟩,hm⟩:=ok
  exact ⟨j,hj,(maskRow j hj hm).1,(maskRow j hj hm).2,selected hj ha,selected hj hb,selected hj hc⟩
private abbrev T := Fin 7 × Fin 7 × Fin 7
private def tri : List T := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]

private def group (q : T) := [q.1,q.2.1,q.2.2]
private theorem covers : ∀ a b c : Fin 7, ∃ q ∈ tri, a∈group q ∧ b∈group q ∧ c∈group q := by
  intro a b c
  have table : ∀ i j k : Fin 7, tri.any (fun q => (group q).contains i && (group q).contains j && (group q).contains k)=true := by decide +kernel
  simpa only [List.any_eq_true,Bool.and_eq_true,List.contains_iff_mem,and_assoc] using table a b c
private def checked (x y : W) := tri.all fun q => test (pick x y q.1) (pick x y q.2.1) (pick x y q.2.2)
private theorem ambiguity {x y : W} (cert : checked x y=true) (a b c : Fin 7) :
   ∃ i j, (i=0 ∨ i=15) ∧ j<16 ∧ j≠0 ∧ j≠15 ∧ Agree3 (pick x y a) (pick x y b) (pick x y c) i j := by
  obtain ⟨q,hq,ha,hb,hc⟩:=covers a b c
  have h:=List.all_eq_true.mp cert q hq
  simp only [test,Bool.or_eq_true,bne_iff_ne] at h
  have reduce (i j : Nat) (hh : Agree3 (pick x y q.1) (pick x y q.2.1) (pick x y q.2.2) i j) :
      Agree3 (pick x y a) (pick x y b) (pick x y c) i j := by
    have atMem (z : Fin 7) (hz : z∈group q) : (pick x y z).getLsbD i=(pick x y z).getLsbD j := by
      simp only [group,List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with h|h|h
      · exact h ▸ hh.1
      · exact h ▸ hh.2.1
      · exact h ▸ hh.2.2
    exact ⟨atMem a ha,atMem b hb,atMem c hc⟩
  rcases h with h|h
  · obtain ⟨j,hj,p,q',a'⟩:=hit h
    exact ⟨0,j,Or.inl rfl,hj,p,q',reduce 0 j a'⟩
  · obtain ⟨j,hj,p,q',a'⟩:=hit h
    exact ⟨15,j,Or.inr rfl,hj,p,q',reduce 15 j a'⟩
private theorem expand2 (pre : List Gate) (hl : pre.length≤2) :
   ∃ x ∈ more pool, ∃ y ∈ more (x::pool), ∀ j,(tabRun pre start).getD j 0 ∈ y::x::pool := by
  have orZero (p : List W) (h : (0:W)∈p) : (0:W)∈more p := allowed p 0 0 h h 0
  have z : (0:W)∈pool := by decide
  cases pre with
  | nil => exact ⟨0,orZero pool z,0,orZero _ (by simp),fun j => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (startMem j))⟩
  | cons g rest =>
    let x := lut g.op (start.getD g.a 0) (start.getD g.b 0)
    have hx : x∈more pool := allowed _ _ _ (startMem _) (startMem _) _
    have in1 := appended start pool x startMem
    cases rest with
    | nil => exact ⟨x,hx,0,orZero _ (List.mem_cons_of_mem _ z),fun j => List.mem_cons_of_mem _ (in1 j)⟩
    | cons g' tail =>
      have htail : tail=[] := by simpa using hl
      subst tail
      let ws := start++[x]
      let y := lut g'.op (ws.getD g'.a 0) (ws.getD g'.b 0)
      exact ⟨x,hx,y,allowed _ _ _ (in1 _) (in1 _) _,appended ws (x::pool) y in1⟩
private theorem groupMem {t : List Nat} (ht : t.length≤3) (u : Nat) (hu : u∈t) :
    u=t.getD 0 0 ∨ u=t.getD 1 0 ∨ u=t.getD 2 0 := by
  obtain ⟨i,hi,q⟩ := List.getElem_of_mem hu
  have e : t.getD i 0=u := by simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi] using q
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with h|h|h <;> subst i <;> simp_all
private theorem target : ∀ i,i<16 → sym 17 (bits 4 i)=decide (i=0 ∨ i=15) := by decide
private def firsts : List W := [0,15,51,85,170,204,240,255,771,1285,2570,3084,3840,3855,4080,4095,4369,8738,12336,13056,13107,13260,13311,15420,16191,17476,20560,21760,21845,21930,22015,23130,24415,26214,30583,34952,39321,41120,42405,43520,43605,43690,43775,44975,48059,49344,50115,52224,52275,52428,52479,53199,56797,61166,61440,61455,61680,61695,62451,62965,64250,64764,65280,65295,65331,65365,65450,65484,65520,65535]
private theorem firstCover : (more pool).all (fun x=>firsts.contains x)=true := by decide +kernel
private theorem first0 : (more (0::pool)).all (checked 0)=true := by decide +kernel
private theorem first15 : (more (15::pool)).all (checked 15)=true := by decide +kernel
private theorem first51 : (more (51::pool)).all (checked 51)=true := by decide +kernel
private theorem first85 : (more (85::pool)).all (checked 85)=true := by decide +kernel
private theorem first170 : (more (170::pool)).all (checked 170)=true := by decide +kernel
private theorem first204 : (more (204::pool)).all (checked 204)=true := by decide +kernel
private theorem first240 : (more (240::pool)).all (checked 240)=true := by decide +kernel
private theorem first255 : (more (255::pool)).all (checked 255)=true := by decide +kernel
private theorem first771 : (more (771::pool)).all (checked 771)=true := by decide +kernel
private theorem first1285 : (more (1285::pool)).all (checked 1285)=true := by decide +kernel
private theorem first2570 : (more (2570::pool)).all (checked 2570)=true := by decide +kernel
private theorem first3084 : (more (3084::pool)).all (checked 3084)=true := by decide +kernel
private theorem first3840 : (more (3840::pool)).all (checked 3840)=true := by decide +kernel
private theorem first3855 : (more (3855::pool)).all (checked 3855)=true := by decide +kernel
private theorem first4080 : (more (4080::pool)).all (checked 4080)=true := by decide +kernel
private theorem first4095 : (more (4095::pool)).all (checked 4095)=true := by decide +kernel
private theorem first4369 : (more (4369::pool)).all (checked 4369)=true := by decide +kernel
private theorem first8738 : (more (8738::pool)).all (checked 8738)=true := by decide +kernel
private theorem first12336 : (more (12336::pool)).all (checked 12336)=true := by decide +kernel
private theorem first13056 : (more (13056::pool)).all (checked 13056)=true := by decide +kernel
private theorem first13107 : (more (13107::pool)).all (checked 13107)=true := by decide +kernel
private theorem first13260 : (more (13260::pool)).all (checked 13260)=true := by decide +kernel
private theorem first13311 : (more (13311::pool)).all (checked 13311)=true := by decide +kernel
private theorem first15420 : (more (15420::pool)).all (checked 15420)=true := by decide +kernel
private theorem first16191 : (more (16191::pool)).all (checked 16191)=true := by decide +kernel
private theorem first17476 : (more (17476::pool)).all (checked 17476)=true := by decide +kernel
private theorem first20560 : (more (20560::pool)).all (checked 20560)=true := by decide +kernel
private theorem first21760 : (more (21760::pool)).all (checked 21760)=true := by decide +kernel
private theorem first21845 : (more (21845::pool)).all (checked 21845)=true := by decide +kernel
private theorem first21930 : (more (21930::pool)).all (checked 21930)=true := by decide +kernel
private theorem first22015 : (more (22015::pool)).all (checked 22015)=true := by decide +kernel
private theorem first23130 : (more (23130::pool)).all (checked 23130)=true := by decide +kernel
private theorem first24415 : (more (24415::pool)).all (checked 24415)=true := by decide +kernel
private theorem first26214 : (more (26214::pool)).all (checked 26214)=true := by decide +kernel
private theorem first30583 : (more (30583::pool)).all (checked 30583)=true := by decide +kernel
private theorem first34952 : (more (34952::pool)).all (checked 34952)=true := by decide +kernel
private theorem first39321 : (more (39321::pool)).all (checked 39321)=true := by decide +kernel
private theorem first41120 : (more (41120::pool)).all (checked 41120)=true := by decide +kernel
private theorem first42405 : (more (42405::pool)).all (checked 42405)=true := by decide +kernel
private theorem first43520 : (more (43520::pool)).all (checked 43520)=true := by decide +kernel
private theorem first43605 : (more (43605::pool)).all (checked 43605)=true := by decide +kernel
private theorem first43690 : (more (43690::pool)).all (checked 43690)=true := by decide +kernel
private theorem first43775 : (more (43775::pool)).all (checked 43775)=true := by decide +kernel
private theorem first44975 : (more (44975::pool)).all (checked 44975)=true := by decide +kernel
private theorem first48059 : (more (48059::pool)).all (checked 48059)=true := by decide +kernel
private theorem first49344 : (more (49344::pool)).all (checked 49344)=true := by decide +kernel
private theorem first50115 : (more (50115::pool)).all (checked 50115)=true := by decide +kernel
private theorem first52224 : (more (52224::pool)).all (checked 52224)=true := by decide +kernel
private theorem first52275 : (more (52275::pool)).all (checked 52275)=true := by decide +kernel
private theorem first52428 : (more (52428::pool)).all (checked 52428)=true := by decide +kernel
private theorem first52479 : (more (52479::pool)).all (checked 52479)=true := by decide +kernel
private theorem first53199 : (more (53199::pool)).all (checked 53199)=true := by decide +kernel
private theorem first56797 : (more (56797::pool)).all (checked 56797)=true := by decide +kernel
private theorem first61166 : (more (61166::pool)).all (checked 61166)=true := by decide +kernel
private theorem first61440 : (more (61440::pool)).all (checked 61440)=true := by decide +kernel
private theorem first61455 : (more (61455::pool)).all (checked 61455)=true := by decide +kernel
private theorem first61680 : (more (61680::pool)).all (checked 61680)=true := by decide +kernel
private theorem first61695 : (more (61695::pool)).all (checked 61695)=true := by decide +kernel
private theorem first62451 : (more (62451::pool)).all (checked 62451)=true := by decide +kernel
private theorem first62965 : (more (62965::pool)).all (checked 62965)=true := by decide +kernel
private theorem first64250 : (more (64250::pool)).all (checked 64250)=true := by decide +kernel
private theorem first64764 : (more (64764::pool)).all (checked 64764)=true := by decide +kernel
private theorem first65280 : (more (65280::pool)).all (checked 65280)=true := by decide +kernel
private theorem first65295 : (more (65295::pool)).all (checked 65295)=true := by decide +kernel
private theorem first65331 : (more (65331::pool)).all (checked 65331)=true := by decide +kernel
private theorem first65365 : (more (65365::pool)).all (checked 65365)=true := by decide +kernel
private theorem first65450 : (more (65450::pool)).all (checked 65450)=true := by decide +kernel
private theorem first65484 : (more (65484::pool)).all (checked 65484)=true := by decide +kernel
private theorem first65520 : (more (65520::pool)).all (checked 65520)=true := by decide +kernel
private theorem first65535 : (more (65535::pool)).all (checked 65535)=true := by decide +kernel
private theorem allFirst : firsts.all (fun x => (more (x::pool)).all (checked x))=true := by
  simp only [firsts,List.all_cons,List.all_nil,first0,first15,first51,first85,first170,first204,first240,first255,first771,first1285,first2570,first3084,first3840,first3855,first4080,first4095,first4369,first8738,first12336,first13056,first13107,first13260,first13311,first15420,first16191,first17476,first20560,first21760,first21845,first21930,first22015,first23130,first24415,first26214,first30583,first34952,first39321,first41120,first42405,first43520,first43605,first43690,first43775,first44975,first48059,first49344,first50115,first52224,first52275,first52428,first52479,first53199,first56797,first61166,first61440,first61455,first61680,first61695,first62451,first62965,first64250,first64764,first65280,first65295,first65331,first65365,first65450,first65484,first65520,first65535,Bool.true_and]

private theorem certificate {x y : W} (hx : x∈more pool) (hy : y∈more (x::pool)) : checked x y=true := by
  have h:=List.all_eq_true.mp firstCover x hx
  exact List.all_eq_true.mp (List.all_eq_true.mp allFirst x (by simpa using h)) y hy
theorem result : Sym.low_4_10001.Statement := by
  rintro ⟨gs,o,sz,correct⟩
  let pre:=gs.take 2
  let afterGs:=gs.drop 2
  let ws:=tabRun pre start
  have hp : pre.length≤2 := by simp [pre]; omega
  have hr : afterGs.length≤2 := by simp [afterGs];omega
  obtain ⟨x,hx,y,hy,incl⟩:=expand2 pre hp
  obtain ⟨t,ht,dep⟩:=support afterGs ws.length [o]
  have sz' : t.length≤3 := by simp at ht;omega
  obtain ⟨a,ea⟩:=represented (incl (t.getD 0 0))
  obtain ⟨b,eb⟩:=represented (incl (t.getD 1 0))
  obtain ⟨c,ec⟩:=represented (incl (t.getD 2 0))
  obtain ⟨i,j,hi,hj,nj,zj,cl⟩:=ambiguity (certificate hx hy) a b c
  have hi' : i<16 := by omega
  have eqRow : Agree (row ws i) (row ws j) t := by
    intro u hu
    rw [readRow,readRow]
    rw [ea,eb,ec] at cl
    rcases groupMem sz' u hu with h|h|h
    · exact h ▸ cl.1
    · exact h ▸ cl.2.1
    · exact h ▸ cl.2.2
  have seen := dep _ _ (by simp [row]) (by simp [row]) eqRow o (by simp)
  have out (k : Nat) (hk : k<16) : (run afterGs (row ws k)).getD o false = decide (k=0 ∨ k=15) := by
    rw [show row ws k=run pre (bits 4 k) by rw [show ws=tabRun pre start from rfl,rows _ _ _ hk,inputRows k hk]]
    have hjoin : run afterGs (run pre (bits 4 k)) = run gs (bits 4 k) := by
      unfold run;rw [←List.foldl_append];simp [pre,afterGs]
    rw [hjoin,correct k hk,target k hk]
  rw [out i hi',out j hj] at seen
  simp [hi,nj,zj] at seen
end DxFour
theorem Sym.low_4_10001 : Sym.low_4_10001.Statement := DxFour.result
