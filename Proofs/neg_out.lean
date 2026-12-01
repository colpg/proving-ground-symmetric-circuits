import Sym.Statements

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

theorem Sym.neg_out : Sym.neg_out.Statement := by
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
