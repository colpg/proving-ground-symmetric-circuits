import Sym.Statements

open Circuits
namespace DxThree

private abbrev W := BitVec 8
private def fill (b : Bool) : W := if b then 255 else 0
private theorem bitFill (b : Bool) (k : Nat) (hk : k<8) : (fill b).getLsbD k = b := by
  cases b
  · simp [fill]
  · change (BitVec.allOnes 8).getLsbD k = true
    rw [BitVec.getLsbD_allOnes];exact decide_eq_true hk

private def lut (o : Nat) (a b : W) : W :=
  ((~~~a &&& ~~~b) &&& fill (o.testBit 0)) ||| ((~~~a &&& b) &&& fill (o.testBit 1)) |||
  ((a &&& ~~~b) &&& fill (o.testBit 2)) ||| ((a &&& b) &&& fill (o.testBit 3))

private theorem bitLut (o : Nat) (a b : W) (k : Nat) (hk : k<8) :
    (lut o a b).getLsbD k = o.testBit (2*(a.getLsbD k).toNat+(b.getLsbD k).toNat) := by
  simp only [lut,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,bitFill _ _ hk,
    decide_eq_true hk,Bool.true_and]
  cases a.getLsbD k <;> cases b.getLsbD k <;> simp

private def mono (c t : W) := ((c &&& t)==0) || ((c &&& t)==c)
private theorem cell (c t : W) (v : Bool)
    (h : ∀ k, k<8 → c.getLsbD k=true → t.getLsbD k=v) : mono c t=true := by
  cases v with
  | false =>
    have q : c &&& t=0 := by
      apply BitVec.eq_of_getLsbD_eq;intro k hk
      cases e : c.getLsbD k <;> simp_all
    simp [mono,q]
  | true =>
    have q : c &&& t=c := by
      apply BitVec.eq_of_getLsbD_eq;intro k hk
      cases e : c.getLsbD k <;> simp_all
    simp [mono,q]

private def fits (a b t : W) :=
  mono (~~~a &&& ~~~b) t && mono (~~~a &&& b) t && mono (a &&& ~~~b) t && mono (a &&& b) t
private theorem fitsLut (o : Nat) (a b : W) : fits a b (lut o a b)=true := by
  simp only [fits,Bool.and_eq_true]
  refine ⟨⟨⟨cell _ _ (o.testBit 0) ?_,cell _ _ (o.testBit 1) ?_⟩,
    cell _ _ (o.testBit 2) ?_⟩,cell _ _ (o.testBit 3) ?_⟩ <;>
    intro k hk h <;> rw [bitLut o a b k hk] <;>
    simp only [BitVec.getLsbD_and,BitVec.getLsbD_not,decide_eq_true hk,Bool.true_and] at h <;>
    cases ha : a.getLsbD k <;> cases hb : b.getLsbD k <;> simp [ha,hb] at h <;> rfl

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

private def safe (t : W) : Nat → List W → Bool
  | 0,p => !p.contains t
  | 1,p => !p.contains t && p.all (fun a => p.all (fun b => !fits a b t))
  | k+2,p => !p.contains t && (more p).all (fun z => safe t (k+1) (z::p))
private theorem notHere (t : W) (r : Nat) (p : List W) (h : safe t r p=true) : t∉p := by
  cases r with
  | zero => simpa [safe] using h
  | succ r => cases r <;> simp [safe] at h <;> exact h.1
private theorem next (t a b : W) (o r : Nat) (p : List W) (ha : a∈p) (hb : b∈p)
    (h : safe t (r+1) p=true) : safe t r (lut o a b :: p)=true := by
  cases r with
  | zero =>
    simp [safe] at h ⊢
    refine ⟨?_,h.1⟩
    intro e
    have key := h.2 a ha b hb
    subst t
    simp [fitsLut] at key
  | succ r =>
    simp only [safe,Bool.and_eq_true,List.all_eq_true] at h
    exact h.2 _ (allowed p a b ha hb o)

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
private theorem rows (gs : List Gate) (ws : List W) (k : Nat) (hk : k<8) :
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

private theorem exclude (t : W) (r : Nat) (p ws : List W) (gs : List Gate) (o : Nat)
    (h : safe t r p=true) (incl : ∀ i,ws.getD i 0∈p) (sz : gs.length≤r) :
    (tabRun gs ws).getD o 0 ≠ t := by
  induction gs generalizing r p ws with
  | nil =>
    intro e
    exact notHere t r p h (e ▸ incl o)
  | cons g gs ih =>
    cases r with
    | zero => simp at sz
    | succ r =>
      exact ih r _ _ (next t _ _ g.op r p (incl g.a) (incl g.b) h)
        (appended ws p _ incl) (by simpa using sz)

private def start : List W := [170,204,240]
private def pool : List W := [0,170,204,240]
private theorem initial (i : Nat) : start.getD i 0∈pool := by
  cases i with
  | zero => decide
  | succ i =>
    cases i with
    | zero => decide
    | succ i =>
      cases i with
      | zero => decide
      | succ i => simp [start,pool,List.getD_eq_getElem?_getD]
private theorem inputRows : ∀ k, k<8 → row start k=bits 3 k := by decide
private theorem majorityRows : ∀ k, k<8 → (232 : W).getLsbD k=sym 12 (bits 3 k) := by decide
private theorem m0 : safe 232 2 (0::pool)=true := by decide +kernel
private theorem m3 : safe 232 2 (3::pool)=true := by decide +kernel
private theorem m5 : safe 232 2 (5::pool)=true := by decide +kernel
private theorem m10 : safe 232 2 (10::pool)=true := by decide +kernel
private theorem m12 : safe 232 2 (12::pool)=true := by decide +kernel
private theorem m15 : safe 232 2 (15::pool)=true := by decide +kernel
private theorem m17 : safe 232 2 (17::pool)=true := by decide +kernel
private theorem m34 : safe 232 2 (34::pool)=true := by decide +kernel
private theorem m48 : safe 232 2 (48::pool)=true := by decide +kernel
private theorem m51 : safe 232 2 (51::pool)=true := by decide +kernel
private theorem m60 : safe 232 2 (60::pool)=true := by decide +kernel
private theorem m63 : safe 232 2 (63::pool)=true := by decide +kernel
private theorem m68 : safe 232 2 (68::pool)=true := by decide +kernel
private theorem m80 : safe 232 2 (80::pool)=true := by decide +kernel
private theorem m85 : safe 232 2 (85::pool)=true := by decide +kernel
private theorem m90 : safe 232 2 (90::pool)=true := by decide +kernel
private theorem m95 : safe 232 2 (95::pool)=true := by decide +kernel
private theorem m102 : safe 232 2 (102::pool)=true := by decide +kernel
private theorem m119 : safe 232 2 (119::pool)=true := by decide +kernel
private theorem m136 : safe 232 2 (136::pool)=true := by decide +kernel
private theorem m153 : safe 232 2 (153::pool)=true := by decide +kernel
private theorem m160 : safe 232 2 (160::pool)=true := by decide +kernel
private theorem m165 : safe 232 2 (165::pool)=true := by decide +kernel
private theorem m170 : safe 232 2 (170::pool)=true := by decide +kernel
private theorem m175 : safe 232 2 (175::pool)=true := by decide +kernel
private theorem m187 : safe 232 2 (187::pool)=true := by decide +kernel
private theorem m192 : safe 232 2 (192::pool)=true := by decide +kernel
private theorem m195 : safe 232 2 (195::pool)=true := by decide +kernel
private theorem m204 : safe 232 2 (204::pool)=true := by decide +kernel
private theorem m207 : safe 232 2 (207::pool)=true := by decide +kernel
private theorem m221 : safe 232 2 (221::pool)=true := by decide +kernel
private theorem m238 : safe 232 2 (238::pool)=true := by decide +kernel
private theorem m240 : safe 232 2 (240::pool)=true := by decide +kernel
private theorem m243 : safe 232 2 (243::pool)=true := by decide +kernel
private theorem m245 : safe 232 2 (245::pool)=true := by decide +kernel
private theorem m250 : safe 232 2 (250::pool)=true := by decide +kernel
private theorem m252 : safe 232 2 (252::pool)=true := by decide +kernel
private theorem m255 : safe 232 2 (255::pool)=true := by decide +kernel
private def firstLayer : List W := [0,3,5,10,12,15,17,34,48,51,60,63,68,80,85,90,95,102,119,136,153,160,165,170,175,187,192,195,204,207,221,238,240,243,245,250,252,255]
private theorem coverFirst : (more pool).all (fun x => firstLayer.contains x)=true := by decide +kernel
private theorem certifiedFirst : firstLayer.all (fun x => safe 232 2 (x::pool))=true := by
  simp only [firstLayer,List.all_cons,List.all_nil,m0,m3,m5,m10,m12,m15,m17,m34,m48,m51,m60,m63,m68,m80,m85,m90,m95,m102,m119,m136,m153,m160,m165,m170,m175,m187,m192,m195,m204,m207,m221,m238,m240,m243,m245,m250,m252,m255,Bool.true_and]
private theorem certificate : safe 232 3 pool=true := by
  change ((!pool.contains (232:W)) && (more pool).all (fun x => safe 232 2 (x::pool)))=true
  rw [Bool.and_eq_true]
  refine ⟨by decide, List.all_eq_true.mpr ?_⟩
  intro x hx
  have hy := List.all_eq_true.mp coverFirst x hx
  exact List.all_eq_true.mp certifiedFirst x (by simpa using hy)


theorem lower : Sym.low_3_0011.Statement := by
  rintro ⟨gs,o,sz,good⟩
  apply exclude 232 3 pool start gs o certificate initial sz
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [←readRow,rows _ _ _ hk,inputRows _ hk,good _ hk,majorityRows _ hk]
end DxThree




open Circuits

private theorem snocInd {P : List Gate → Prop} (nil : P [])
    (snoc : ∀ gs g, P gs → P (gs ++ [g])) (gs : List Gate) : P gs := by
  have aux : ∀ xs : List Gate, P xs.reverse := by
    intro xs
    induction xs with
    | nil => exact nil
    | cons g xs ih => simpa using snoc xs.reverse g ih
  simpa using aux gs.reverse

private theorem pushWire (gs : List Gate) (g : Gate) (x : List Bool) :
    run (gs ++ [g]) x = run gs x ++ [g.eval (run gs x)] := by
  simp [run, List.foldl_append]

private theorem width (gs : List Gate) (x : List Bool) :
    (run gs x).length = x.length + gs.length := by
  induction gs using snocInd with
  | nil => simp [run]
  | snoc gs g ih => simp [pushWire, ih, Nat.add_assoc]

private theorem lastWire (x : List Bool) (b : Bool) :
    (x ++ [b]).getD x.length false = b := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_concat_length]; rfl

private theorem otherWire (x : List Bool) (b : Bool) (i : Nat) (h : i ≠ x.length) :
    (x ++ [b]).getD i false = x.getD i false := by
  simp only [List.getD_eq_getElem?_getD]
  by_cases hl : i < x.length
  · rw [List.getElem?_append_left hl]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

private theorem invertGate (g : Gate) (x : List Bool) :
    (Gate.mk (g.op ^^^ 15) g.a g.b).eval x = !g.eval x := by
  simp only [Gate.eval, Nat.testBit_xor]
  have h1 : Nat.testBit 15 1 = true := by decide
  have h2 : Nat.testBit 15 2 = true := by decide
  have h3 : Nat.testBit 15 3 = true := by decide
  cases x.getD g.a false <;> cases x.getD g.b false <;> simp [h1,h2,h3]

private theorem invertWire (n : Nat) (gs : List Gate) (out : Nat) :
    ∃ (hs : List Gate) (y : Nat), hs.length ≤ max 1 gs.length ∧
      ∀ x : List Bool, x.length = n →
        (run hs x).getD y false = !((run gs x).getD out false) := by
  induction gs using snocInd with
  | nil =>
    refine ⟨[⟨3,out,out⟩], n, by simp, ?_⟩
    intro x hx
    subst n
    change (x ++ [_]).getD x.length false = !x.getD out false
    rw [lastWire]
    simp only [Gate.eval]
    cases x.getD out false <;> decide
  | snoc gs g ih =>
    by_cases hl : out = n + gs.length
    · refine ⟨gs ++ [⟨g.op ^^^ 15,g.a,g.b⟩], out, by simp, ?_⟩
      intro x hx
      have ho : out = (run gs x).length := by rw [width, hx, hl]
      rw [pushWire, pushWire, ho, lastWire, lastWire, invertGate]
    · obtain ⟨hs,y,hsize,hfun⟩ := ih
      refine ⟨hs,y,?_,?_⟩
      · simp only [List.length_append, List.length_singleton]; omega
      · intro x hx
        rw [pushWire, otherWire _ _ _ (by simpa [width,hx] using hl)]
        exact hfun x hx

private theorem dxNeg : Sym.neg_out.Statement := by
  intro n v w s hs hpattern h
  obtain ⟨g,o,hsize,hcorrect⟩ := h
  obtain ⟨g',o',hlen,hinv⟩ := invertWire n g o
  refine ⟨g',o',by omega,?_⟩
  intro k hk
  have hlenx : (bits n k).length = n := by simp [bits]
  have hc : ones (bits n k) ≤ (bits n k).length := List.count_le_length
  have hw : ones (bits n k) ≤ n := by omega
  rw [hinv _ hlenx, hcorrect k hk]
  exact (hpattern _ hw).symm

-- An at-most-three-gate circuit for the complement would, by the accepted
-- output-negation construction, give one for majority. The standalone file
-- includes Dexagon's two previously accepted arguments so it needs no
-- unpublished import and no additional numerical search.
theorem Sym.low_3_1100 : Sym.low_3_1100.Statement := by
  intro h
  apply DxThree.lower
  apply dxNeg 3 0b0011 0b1100 3 (by decide) _ h
  have flip : ∀ j : Fin 4, (12:Nat).testBit j.val = !(3:Nat).testBit j.val := by decide
  intro j hj
  exact flip ⟨j,by omega⟩
