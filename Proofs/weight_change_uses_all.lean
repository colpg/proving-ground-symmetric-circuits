import Sym.Statements

open Circuits

namespace Sym.WCUA

theorem map_range_succ (n : Nat) (f : Nat → Bool) :
    (List.range (n+1)).map f = (List.range n).map f ++ [f n] := by
  rw [List.range_succ, List.map_append]
  rfl

theorem count_prefix (m : Nat) : ∀ n : Nat,
    ((List.range n).map fun t => decide (t < m)).count true = min m n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [map_range_succ, List.count_append, ih, List.count_singleton]
    by_cases h : n < m
    · simp [h]; omega
    · simp [h]; omega

theorem count_flip : ∀ n : Nat, ∀ (f : Nat → Bool) (i : Nat), i < n → f i = false →
    ((List.range n).map fun t => (f t ^^ decide (i = t))).count true
      = ((List.range n).map f).count true + 1 := by
  intro n
  induction n with
  | zero => intro f i hi _; exact absurd hi (Nat.not_lt_zero _)
  | succ n ih =>
    intro f i hi hfi
    rw [map_range_succ, map_range_succ, List.count_append, List.count_append,
      List.count_singleton, List.count_singleton]
    by_cases h : i < n
    · rw [ih f i h hfi]
      have hne : (i = n) = False := propext ⟨fun e => by omega, fun e => e.elim⟩
      simp only [hne, decide_false, Bool.xor_false]
      omega
    · have hin : i = n := by omega
      subst hin
      have hsame : ((List.range i).map fun t => (f t ^^ decide (i = t)))
          = (List.range i).map f := by
        apply List.map_congr_left
        intro t ht
        have : t < i := List.mem_range.mp ht
        have hne : (i = t) = False := propext ⟨fun e => by omega, fun e => e.elim⟩
        simp only [hne, decide_false, Bool.xor_false]
      rw [hsame, hfi]
      simp

theorem ones_flip (n k i : Nat) (hi : i < n) (hk : k.testBit i = false) :
    Circuits.ones (Circuits.bits n (k ^^^ 2^i)) = Circuits.ones (Circuits.bits n k) + 1 := by
  have h : Circuits.bits n (k ^^^ 2^i)
      = (List.range n).map fun t => (k.testBit t ^^ decide (i = t)) := by
    unfold Circuits.bits
    apply List.map_congr_left
    intro t _
    rw [Nat.testBit_xor, Nat.testBit_two_pow]
  unfold Circuits.ones
  rw [h]
  exact count_flip n (fun t => k.testBit t) i hi hk

theorem ones_low (n m : Nat) (hm : m ≤ n) : Circuits.ones (Circuits.bits n (2^m - 1)) = m := by
  have h : Circuits.bits n (2^m - 1) = (List.range n).map fun t => decide (t < m) := by
    unfold Circuits.bits
    apply List.map_congr_left
    intro t _
    rw [Nat.testBit_two_pow_sub_one]
  unfold Circuits.ones
  rw [h, count_prefix]
  omega

end Sym.WCUA

theorem Sym.weight_change_uses_all : Sym.weight_change_uses_all.Statement := by
  intro n v j hj hv i hi
  have key : ∀ k, k < 2^n → k.testBit i = false → Circuits.ones (Circuits.bits n k) = j →
      ∃ k, k < 2^n ∧
        Circuits.sym v (Circuits.bits n k) ≠ Circuits.sym v (Circuits.bits n (k ^^^ 2^i)) := by
    intro k hk hki hok
    refine ⟨k, hk, ?_⟩
    unfold Circuits.sym
    rw [Sym.WCUA.ones_flip n k i hi hki, hok]
    exact hv
  by_cases hij : j ≤ i
  · apply key (2^j - 1)
    · have h1 : 2^j ≤ 2^n := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt hj)
      have h2 : 0 < 2^j := Nat.two_pow_pos j
      omega
    · rw [Nat.testBit_two_pow_sub_one]
      simp only [decide_eq_false_iff_not]
      omega
    · exact Sym.WCUA.ones_low n j (Nat.le_of_lt hj)
  · have hij' : i < j := by omega
    apply key ((2^(j+1) - 1) ^^^ 2^i)
    · apply Nat.xor_lt_two_pow
      · have h1 : 2^(j+1) ≤ 2^n := Nat.pow_le_pow_right (by decide) hj
        have h2 : 0 < 2^(j+1) := Nat.two_pow_pos (j+1)
        omega
      · exact Nat.pow_lt_pow_right (by decide) hi
    · rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_self]
      have : i < j + 1 := by omega
      simp [this]
    · have hb : ((2^(j+1) - 1) ^^^ 2^i).testBit i = false := by
        rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_self]
        have : i < j + 1 := by omega
        simp [this]
      have h3 := Sym.WCUA.ones_flip n ((2^(j+1) - 1) ^^^ 2^i) i hi hb
      rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Sym.WCUA.ones_low n (j+1) hj] at h3
      omega
