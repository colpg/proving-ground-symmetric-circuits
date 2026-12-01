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

private theorem bitRead (n k j : Nat) :
    (bits n k).getD j false = if j<n then k.testBit j else false := by
  by_cases h : j<n
  · have hh : j<(bits n k).length := by simpa [bits] using h
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hh,bits,h]
  · have hh : (bits n k).length ≤ j := by simp [bits];omega
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none hh];simp [h]

private theorem dxSupportBound : Sym.needs_all.Statement := by
  intro n s f essential h
  obtain ⟨gs,o,hsize,hf⟩ := h
  obtain ⟨t,ht,hs⟩ := support gs n [o]
  have cover : List.range n ⊆ t := by
    intro i hi
    have hin : i<n := List.mem_range.mp hi
    apply Classical.byContradiction
    intro notin
    obtain ⟨k,hk,changed⟩ := essential i hin
    have hpow : 2^i < 2^n := Nat.pow_lt_pow_right (by decide) hin
    have hv := hf _ (Nat.xor_lt_two_pow hk hpow)
    apply changed
    rw [← hf _ hk, ← hv]
    apply hs _ _ (by simp [bits]) (by simp [bits]) _ o (by simp)
    intro j hj
    have neq : i≠j := fun e => notin (e ▸ hj)
    rw [bitRead,bitRead]
    simp [Nat.testBit_xor,Nat.testBit_two_pow,neq]
  have count := (List.nodup_range (n:=n)).length_le_of_subset cover
  simp only [List.length_range] at count
  simp only [List.length_singleton] at ht
  omega

theorem Sym.low_4_01111 : Sym.low_4_01111.Statement := by
  intro small
  have test : ∀ t : Fin 4, sym 0b11110 (bits 4 0) ≠ sym 0b11110 (bits 4 (0 ^^^ 2^t.val)) := by decide +kernel
  have essential : ∀ i, i < 4 → ∃ k, k < 2^4 ∧
      sym 0b11110 (bits 4 k) ≠ sym 0b11110 (bits 4 (k ^^^ 2^i)) := by
    intro i hi
    exact ⟨0,by decide,test ⟨i,hi⟩⟩
  have h := dxSupportBound 4 2 (sym 0b11110) essential small
  omega
