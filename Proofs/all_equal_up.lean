import Sym.Statements

open Circuits

private def chain (n : Nat) : Nat → List Gate
  | 0 => [⟨9,0,1⟩]
  | k+1 => (chain n k ++ [⟨9,0,k+2⟩]) ++ [⟨8,n+2*k,n+2*k+1⟩]

private theorem csize (n k : Nat) : (chain n k).length = 2*k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [chain,ih]; omega

private theorem push (gs : List Gate) (g : Gate) (x : List Bool) :
    run (gs ++ [g]) x = run gs x ++ [g.eval (run gs x)] := by
  simp [run,List.foldl_append]

private theorem extent (gs : List Gate) (x : List Bool) :
    ∃ ys : List Bool, run gs x = x ++ ys ∧ ys.length = gs.length := by
  induction gs generalizing x with
  | nil => exact ⟨[],by simp [run],rfl⟩
  | cons g gs ih =>
    obtain ⟨ys,he,hl⟩ := ih (x ++ [g.eval x])
    refine ⟨g.eval x :: ys,?_,by simpa using hl⟩
    change run gs (x ++ [g.eval x]) = _
    simpa [List.append_assoc] using he

private theorem old (x ys : List Bool) (i : Nat) (h : i < x.length) :
    (x ++ ys).getD i false = x.getD i false := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left h]

private theorem lastW (x : List Bool) (b : Bool) :
    (x ++ [b]).getD x.length false = b := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_concat_length];rfl

private theorem cmp (w : List Bool) (i j : Nat) :
    (Gate.mk 9 i j).eval w = true ↔ w.getD i false = w.getD j false := by
  change Nat.testBit 9 (2*(w.getD i false).toNat + (w.getD j false).toNat)=true ↔ _
  cases w.getD i false <;> cases w.getD j false <;> decide

private theorem both (w : List Bool) (i j : Nat) :
    (Gate.mk 8 i j).eval w = true ↔ w.getD i false = true ∧ w.getD j false = true := by
  change Nat.testBit 8 (2*(w.getD i false).toNat + (w.getD j false).toNat)=true ↔ _
  cases w.getD i false <;> cases w.getD j false <;> decide

private theorem signal (n k : Nat) (x : List Bool) (hx : x.length=n) (hk : k+2≤n) :
    (run (chain n k) x).getD (n+2*k) false = true ↔
       ∀ i, i<k+2 → x.getD 0 false = x.getD i false := by
  induction k with
  | zero =>
    change (x ++ [(Gate.mk 9 0 1).eval x]).getD n false = true ↔ _
    have hl := lastW x ((Gate.mk 9 0 1).eval x)
    rw [hx] at hl
    rw [hl,cmp]
    constructor
    · intro h i hi
      by_cases he : i=0
      · simp [he]
      · have he' : i=1 := by omega
        simpa [he'] using h
    · intro h;exact h 1 (by decide)
  | succ k ih =>
    let gs := chain n k
    let w := run gs x
    let b := (Gate.mk 9 0 (k+2)).eval w
    let t := w ++ [b]
    let g := Gate.mk 8 (n+2*k) (n+2*k+1)
    obtain ⟨ys,hy,hc⟩ := extent gs x
    have hw : w.length = n+2*k+1 := by simpa [w,hy,hx,hc,gs,csize,Nat.add_assoc]
    have ht : t.length = n+2*(k+1) := by simp [t,hw];omega
    have hb : b=true ↔ x.getD 0 false = x.getD (k+2) false := by
      dsimp [b,w];rw [cmp,hy,old _ _ _ (by omega),old _ _ _ (by omega)]
    have hlast := lastW w b
    rw [hw] at hlast
    have hprev : t.getD (n+2*k) false = w.getD (n+2*k) false := old _ _ _ (by omega)
    have ho := lastW t (g.eval t)
    rw [ht] at ho
    simp only [chain,push]
    change (t ++ [g.eval t]).getD (n+2*(k+1)) false = true ↔ _
    rw [ho,show g.eval t = _ from rfl,both,hprev,hlast,hb]
    change ((run (chain n k) x).getD _ false = true ∧ _) ↔ _
    rw [ih (by omega)]
    constructor
    · rintro ⟨h,hnew⟩ i hi
      by_cases he : i=k+2
      · simpa [he] using hnew
      · exact h i (by omega)
    · intro h;exact ⟨fun i hi => h i (by omega),h _ (by omega)⟩

private theorem uniform (x : List Bool) (nonempty : 0<x.length) :
    (∀ i, i<x.length → x.getD 0 false = x.getD i false) ↔
     ones x=0 ∨ ones x=x.length := by
  have atI (i : Nat) (h : i<x.length) : x.getD i false = x[i] := by
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]
  constructor
  · intro h
    have eq (b : Bool) (hb : b∈x) : x.getD 0 false = b := by
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hb
      exact (h i hi).trans (atI i hi)
    cases e : x.getD 0 false with
    | false =>
      left;apply List.count_eq_zero.mpr
      intro htrue; have := eq true htrue;simp_all
    | true =>
      right;apply List.count_eq_length.mpr
      intro b hb;exact e.symm.trans (eq b hb)
  · intro h i hi
    rw [atI 0 nonempty,atI i hi]
    rcases h with z|full
    · have ht := List.count_eq_zero.mp z
      have f (b : Bool) (hb : b∈x) : b=false := by cases b <;> simp_all
      rw [f _ (List.getElem_mem ..),f _ (List.getElem_mem ..)]
    · have all := List.count_eq_length.mp full
      exact (all _ (List.getElem_mem ..)).symm.trans (all _ (List.getElem_mem ..))

theorem Sym.all_equal_up : Sym.all_equal_up.Statement := by
  intro n hn
  let k := n-2
  have hk : k+2=n := by dsimp [k];omega
  refine ⟨chain n k,n+2*k,by rw [csize];omega,?_⟩
  intro i hi
  let x := bits n i
  have hx : x.length=n := by simp [x,bits]
  have bit (j : Nat) : (2^n+1).testBit j=true ↔ j=0 ∨ j=n := by
    have hor := Nat.two_pow_add_eq_or_of_lt (b:=1) (i:=n) (Nat.one_lt_two_pow (by omega)) 1
    simp only [Nat.mul_one,Nat.one_mul] at hor
    rw [hor,Nat.testBit_or,Nat.testBit_two_pow]
    simp only [Bool.or_eq_true,decide_eq_true_eq,Nat.testBit_one_eq_true_iff_self_eq_zero]
    grind
  change (run (chain n k) x).getD _ false = (2^n+1).testBit (ones x)
  apply Bool.eq_iff_iff.mpr
  rw [signal n k x hx (by omega),bit]
  simpa [hk,←hx] using uniform x (by omega)
