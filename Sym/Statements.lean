import Sym.Defs
open Circuits

/-!
# One named statement per problem

Written by the maintainer's generator. `sym v` is the function whose value is bit number (how many inputs are true) of `v`,
and `v` is written in binary: its digits from the right are the values for 0, 1, 2, ... true inputs.
-/

/-- Some circuit of at most 1 gates decides whether at least 1 of the 2 inputs is true. -/
abbrev Sym.up_2_011.Statement : Prop :=
  HasSize 2 (sym 0b110) 1

/-- No circuit of 0 gates decides whether at least 1 of the 2 inputs is true. -/
abbrev Sym.low_2_011.Statement : Prop :=
  ¬ HasSize 2 (sym 0b110) 0

/-- The smallest circuit that decides whether at least 1 of the 2 inputs is true has exactly 1 gates. -/
abbrev Sym.exact_2_011.Statement : Prop :=
  HasSize 2 (sym 0b110) 1 ∧ ¬ HasSize 2 (sym 0b110) 0

/-- Some circuit of at most 1 gates decides whether exactly 1 of the 2 inputs is true. -/
abbrev Sym.up_2_010.Statement : Prop :=
  HasSize 2 (sym 0b010) 1

/-- No circuit of 0 gates decides whether exactly 1 of the 2 inputs is true. -/
abbrev Sym.low_2_010.Statement : Prop :=
  ¬ HasSize 2 (sym 0b010) 0

/-- The smallest circuit that decides whether exactly 1 of the 2 inputs is true has exactly 1 gates. -/
abbrev Sym.exact_2_010.Statement : Prop :=
  HasSize 2 (sym 0b010) 1 ∧ ¬ HasSize 2 (sym 0b010) 0

/-- Some circuit of at most 2 gates decides whether at least 1 of the 3 inputs is true. -/
abbrev Sym.up_3_0111.Statement : Prop :=
  HasSize 3 (sym 0b1110) 2

/-- No circuit of 1 gates decides whether at least 1 of the 3 inputs is true. -/
abbrev Sym.low_3_0111.Statement : Prop :=
  ¬ HasSize 3 (sym 0b1110) 1

/-- The smallest circuit that decides whether at least 1 of the 3 inputs is true has exactly 2 gates. -/
abbrev Sym.exact_3_0111.Statement : Prop :=
  HasSize 3 (sym 0b1110) 2 ∧ ¬ HasSize 3 (sym 0b1110) 1

/-- Some circuit of at most 4 gates decides whether at least 2 of the 3 inputs are true. -/
abbrev Sym.up_3_0011.Statement : Prop :=
  HasSize 3 (sym 0b1100) 4

/-- No circuit of 3 gates decides whether at least 2 of the 3 inputs are true. -/
abbrev Sym.low_3_0011.Statement : Prop :=
  ¬ HasSize 3 (sym 0b1100) 3

/-- The smallest circuit that decides whether at least 2 of the 3 inputs are true has exactly 4 gates. -/
abbrev Sym.exact_3_0011.Statement : Prop :=
  HasSize 3 (sym 0b1100) 4 ∧ ¬ HasSize 3 (sym 0b1100) 3

/-- Some circuit of at most 2 gates decides whether an odd number of the 3 inputs are true. -/
abbrev Sym.up_3_0101.Statement : Prop :=
  HasSize 3 (sym 0b1010) 2

/-- No circuit of 1 gates decides whether an odd number of the 3 inputs are true. -/
abbrev Sym.low_3_0101.Statement : Prop :=
  ¬ HasSize 3 (sym 0b1010) 1

/-- The smallest circuit that decides whether an odd number of the 3 inputs are true has exactly 2 gates. -/
abbrev Sym.exact_3_0101.Statement : Prop :=
  HasSize 3 (sym 0b1010) 2 ∧ ¬ HasSize 3 (sym 0b1010) 1

/-- Some circuit of at most 4 gates decides whether the number of true inputs among the 3 is 0 or 1. -/
abbrev Sym.up_3_1100.Statement : Prop :=
  HasSize 3 (sym 0b0011) 4

/-- No circuit of 3 gates decides whether the number of true inputs among the 3 is 0 or 1. -/
abbrev Sym.low_3_1100.Statement : Prop :=
  ¬ HasSize 3 (sym 0b0011) 3

/-- The smallest circuit that decides whether the number of true inputs among the 3 is 0 or 1 has exactly 4 gates. -/
abbrev Sym.exact_3_1100.Statement : Prop :=
  HasSize 3 (sym 0b0011) 4 ∧ ¬ HasSize 3 (sym 0b0011) 3

/-- Some circuit of at most 3 gates decides whether at least 1 of the 4 inputs is true. -/
abbrev Sym.up_4_01111.Statement : Prop :=
  HasSize 4 (sym 0b11110) 3

/-- No circuit of 2 gates decides whether at least 1 of the 4 inputs is true. -/
abbrev Sym.low_4_01111.Statement : Prop :=
  ¬ HasSize 4 (sym 0b11110) 2

/-- The smallest circuit that decides whether at least 1 of the 4 inputs is true has exactly 3 gates. -/
abbrev Sym.exact_4_01111.Statement : Prop :=
  HasSize 4 (sym 0b11110) 3 ∧ ¬ HasSize 4 (sym 0b11110) 2

/-- Some circuit of at most 7 gates decides whether at least 2 of the 4 inputs are true. -/
abbrev Sym.up_4_00111.Statement : Prop :=
  HasSize 4 (sym 0b11100) 7

/-- No circuit of 6 gates decides whether at least 2 of the 4 inputs are true. -/
abbrev Sym.low_4_00111.Statement : Prop :=
  ¬ HasSize 4 (sym 0b11100) 6

/-- The smallest circuit that decides whether at least 2 of the 4 inputs are true has exactly 7 gates. -/
abbrev Sym.exact_4_00111.Statement : Prop :=
  HasSize 4 (sym 0b11100) 7 ∧ ¬ HasSize 4 (sym 0b11100) 6

/-- Some circuit of at most 7 gates decides whether exactly 1 of the 4 inputs is true. -/
abbrev Sym.up_4_01000.Statement : Prop :=
  HasSize 4 (sym 0b00010) 7

/-- No circuit of 6 gates decides whether exactly 1 of the 4 inputs is true. -/
abbrev Sym.low_4_01000.Statement : Prop :=
  ¬ HasSize 4 (sym 0b00010) 6

/-- The smallest circuit that decides whether exactly 1 of the 4 inputs is true has exactly 7 gates. -/
abbrev Sym.exact_4_01000.Statement : Prop :=
  HasSize 4 (sym 0b00010) 7 ∧ ¬ HasSize 4 (sym 0b00010) 6

/-- Some circuit of at most 7 gates decides whether exactly 3 of the 4 inputs are true. -/
abbrev Sym.up_4_00010.Statement : Prop :=
  HasSize 4 (sym 0b01000) 7

/-- No circuit of 6 gates decides whether exactly 3 of the 4 inputs are true. -/
abbrev Sym.low_4_00010.Statement : Prop :=
  ¬ HasSize 4 (sym 0b01000) 6

/-- The smallest circuit that decides whether exactly 3 of the 4 inputs are true has exactly 7 gates. -/
abbrev Sym.exact_4_00010.Statement : Prop :=
  HasSize 4 (sym 0b01000) 7 ∧ ¬ HasSize 4 (sym 0b01000) 6

/-- Some circuit of at most 3 gates decides whether an odd number of the 4 inputs are true. -/
abbrev Sym.up_4_01010.Statement : Prop :=
  HasSize 4 (sym 0b01010) 3

/-- No circuit of 2 gates decides whether an odd number of the 4 inputs are true. -/
abbrev Sym.low_4_01010.Statement : Prop :=
  ¬ HasSize 4 (sym 0b01010) 2

/-- The smallest circuit that decides whether an odd number of the 4 inputs are true has exactly 3 gates. -/
abbrev Sym.exact_4_01010.Statement : Prop :=
  HasSize 4 (sym 0b01010) 3 ∧ ¬ HasSize 4 (sym 0b01010) 2

/-- Some circuit of at most 5 gates decides whether the 4 inputs are all equal. -/
abbrev Sym.up_4_10001.Statement : Prop :=
  HasSize 4 (sym 0b10001) 5

/-- No circuit of 4 gates decides whether the 4 inputs are all equal. -/
abbrev Sym.low_4_10001.Statement : Prop :=
  ¬ HasSize 4 (sym 0b10001) 4

/-- The smallest circuit that decides whether the 4 inputs are all equal has exactly 5 gates. -/
abbrev Sym.exact_4_10001.Statement : Prop :=
  HasSize 4 (sym 0b10001) 5 ∧ ¬ HasSize 4 (sym 0b10001) 4

/-- Some circuit of at most 6 gates decides whether the number of true inputs among the 4 is 0 or 2. -/
abbrev Sym.up_4_10100.Statement : Prop :=
  HasSize 4 (sym 0b00101) 6

/-- No circuit of 5 gates decides whether the number of true inputs among the 4 is 0 or 2. -/
abbrev Sym.low_4_10100.Statement : Prop :=
  ¬ HasSize 4 (sym 0b00101) 5

/-- The smallest circuit that decides whether the number of true inputs among the 4 is 0 or 2 has exactly 6 gates. -/
abbrev Sym.exact_4_10100.Statement : Prop :=
  HasSize 4 (sym 0b00101) 6 ∧ ¬ HasSize 4 (sym 0b00101) 5

/-- Some circuit of at most 6 gates decides whether the number of true inputs among the 4 is 1 or 2. -/
abbrev Sym.up_4_01100.Statement : Prop :=
  HasSize 4 (sym 0b00110) 6

/-- No circuit of 5 gates decides whether the number of true inputs among the 4 is 1 or 2. -/
abbrev Sym.low_4_01100.Statement : Prop :=
  ¬ HasSize 4 (sym 0b00110) 5

/-- The smallest circuit that decides whether the number of true inputs among the 4 is 1 or 2 has exactly 6 gates. -/
abbrev Sym.exact_4_01100.Statement : Prop :=
  HasSize 4 (sym 0b00110) 6 ∧ ¬ HasSize 4 (sym 0b00110) 5

/-- Some circuit of at most 6 gates decides whether the number of true inputs among the 4 is 2 or 4. -/
abbrev Sym.up_4_00101.Statement : Prop :=
  HasSize 4 (sym 0b10100) 6

/-- No circuit of 5 gates decides whether the number of true inputs among the 4 is 2 or 4. -/
abbrev Sym.low_4_00101.Statement : Prop :=
  ¬ HasSize 4 (sym 0b10100) 5

/-- The smallest circuit that decides whether the number of true inputs among the 4 is 2 or 4 has exactly 6 gates. -/
abbrev Sym.exact_4_00101.Statement : Prop :=
  HasSize 4 (sym 0b10100) 6 ∧ ¬ HasSize 4 (sym 0b10100) 5

/-- Some circuit of at most 4 gates decides whether at least 1 of the 5 inputs is true. -/
abbrev Sym.up_5_011111.Statement : Prop :=
  HasSize 5 (sym 0b111110) 4

/-- Some circuit of at most 10 gates decides whether at least 2 of the 5 inputs are true. -/
abbrev Sym.up_5_001111.Statement : Prop :=
  HasSize 5 (sym 0b111100) 10

/-- Some circuit of at most 9 gates decides whether at least 3 of the 5 inputs are true. -/
abbrev Sym.up_5_000111.Statement : Prop :=
  HasSize 5 (sym 0b111000) 9

/-- No circuit of 8 gates decides whether at least 3 of the 5 inputs are true. -/
abbrev Sym.low_5_000111.Statement : Prop :=
  ¬ HasSize 5 (sym 0b111000) 8

/-- The smallest circuit that decides whether at least 3 of the 5 inputs are true has exactly 9 gates. -/
abbrev Sym.exact_5_000111.Statement : Prop :=
  HasSize 5 (sym 0b111000) 9 ∧ ¬ HasSize 5 (sym 0b111000) 8

/-- Some circuit of at most 10 gates decides whether exactly 1 of the 5 inputs is true. -/
abbrev Sym.up_5_010000.Statement : Prop :=
  HasSize 5 (sym 0b000010) 10

/-- Some circuit of at most 9 gates decides whether exactly 2 of the 5 inputs are true. -/
abbrev Sym.up_5_001000.Statement : Prop :=
  HasSize 5 (sym 0b000100) 9

/-- No circuit of 8 gates decides whether exactly 2 of the 5 inputs are true. -/
abbrev Sym.low_5_001000.Statement : Prop :=
  ¬ HasSize 5 (sym 0b000100) 8

/-- The smallest circuit that decides whether exactly 2 of the 5 inputs are true has exactly 9 gates. -/
abbrev Sym.exact_5_001000.Statement : Prop :=
  HasSize 5 (sym 0b000100) 9 ∧ ¬ HasSize 5 (sym 0b000100) 8

/-- Some circuit of at most 4 gates decides whether an odd number of the 5 inputs are true. -/
abbrev Sym.up_5_010101.Statement : Prop :=
  HasSize 5 (sym 0b101010) 4

/-- Some circuit of at most 7 gates decides whether the 5 inputs are all equal. -/
abbrev Sym.up_5_100001.Statement : Prop :=
  HasSize 5 (sym 0b100001) 7

/-- Some circuit of at most 10 gates decides whether the number of true inputs among the 5 is 0 or 2. -/
abbrev Sym.up_5_101000.Statement : Prop :=
  HasSize 5 (sym 0b000101) 10

/-- Some circuit of at most 10 gates decides whether the number of true inputs among the 5 is 1 or 2. -/
abbrev Sym.up_5_011000.Statement : Prop :=
  HasSize 5 (sym 0b000110) 10

/-- Some circuit of at most 8 gates decides whether the number of true inputs among the 5 is 1 or 3. -/
abbrev Sym.up_5_010100.Statement : Prop :=
  HasSize 5 (sym 0b001010) 8

/-- No circuit of 7 gates decides whether the number of true inputs among the 5 is 1 or 3. -/
abbrev Sym.low_5_010100.Statement : Prop :=
  ¬ HasSize 5 (sym 0b001010) 7

/-- The smallest circuit that decides whether the number of true inputs among the 5 is 1 or 3 has exactly 8 gates. -/
abbrev Sym.exact_5_010100.Statement : Prop :=
  HasSize 5 (sym 0b001010) 8 ∧ ¬ HasSize 5 (sym 0b001010) 7

/-- Some circuit of at most 9 gates decides whether the number of true inputs among the 5 is 0, 1 or 3. -/
abbrev Sym.up_5_110100.Statement : Prop :=
  HasSize 5 (sym 0b001011) 9

/-- Some circuit of at most 8 gates decides whether the number of true inputs among the 5 is 2 or 3. -/
abbrev Sym.up_5_001100.Statement : Prop :=
  HasSize 5 (sym 0b001100) 8

/-- No circuit of 7 gates decides whether the number of true inputs among the 5 is 2 or 3. -/
abbrev Sym.low_5_001100.Statement : Prop :=
  ¬ HasSize 5 (sym 0b001100) 7

/-- The smallest circuit that decides whether the number of true inputs among the 5 is 2 or 3 has exactly 8 gates. -/
abbrev Sym.exact_5_001100.Statement : Prop :=
  HasSize 5 (sym 0b001100) 8 ∧ ¬ HasSize 5 (sym 0b001100) 7

/-- Some circuit of at most 10 gates decides whether the number of true inputs among the 5 is 0, 2 or 3. -/
abbrev Sym.up_5_101100.Statement : Prop :=
  HasSize 5 (sym 0b001101) 10

/-- Some circuit of at most 10 gates decides whether the number of true inputs among the 5 is 1, 2 or 3. -/
abbrev Sym.up_5_011100.Statement : Prop :=
  HasSize 5 (sym 0b001110) 10

/-- Some circuit of at most 9 gates decides whether the number of true inputs among the 5 is 0 or 4. -/
abbrev Sym.up_5_100010.Statement : Prop :=
  HasSize 5 (sym 0b010001) 9

/-- No circuit of 8 gates decides whether the number of true inputs among the 5 is 0 or 4. -/
abbrev Sym.low_5_100010.Statement : Prop :=
  ¬ HasSize 5 (sym 0b010001) 8

/-- The smallest circuit that decides whether the number of true inputs among the 5 is 0 or 4 has exactly 9 gates. -/
abbrev Sym.exact_5_100010.Statement : Prop :=
  HasSize 5 (sym 0b010001) 9 ∧ ¬ HasSize 5 (sym 0b010001) 8

/-- Some circuit of at most 8 gates decides whether the number of true inputs among the 5 is 2 or 4. -/
abbrev Sym.up_5_001010.Statement : Prop :=
  HasSize 5 (sym 0b010100) 8

/-- No circuit of 7 gates decides whether the number of true inputs among the 5 is 2 or 4. -/
abbrev Sym.low_5_001010.Statement : Prop :=
  ¬ HasSize 5 (sym 0b010100) 7

/-- The smallest circuit that decides whether the number of true inputs among the 5 is 2 or 4 has exactly 8 gates. -/
abbrev Sym.exact_5_001010.Statement : Prop :=
  HasSize 5 (sym 0b010100) 8 ∧ ¬ HasSize 5 (sym 0b010100) 7

/-- Some circuit of at most 11 gates decides whether the number of true inputs among the 5 is 1, 2 or 4. -/
abbrev Sym.up_5_011010.Statement : Prop :=
  HasSize 5 (sym 0b010110) 11

/-- Some circuit of at most 9 gates decides whether the number of true inputs among the 5 is 0, 3 or 4. -/
abbrev Sym.up_5_100110.Statement : Prop :=
  HasSize 5 (sym 0b011001) 9

/-- Some circuit of at most 11 gates decides whether exactly 3 of the 6 inputs are true. -/
abbrev Sym.up_6_0001000.Statement : Prop :=
  HasSize 6 (sym 0b0001000) 11

/-- No circuit of 10 gates decides whether exactly 3 of the 6 inputs are true. -/
abbrev Sym.low_6_0001000.Statement : Prop :=
  ¬ HasSize 6 (sym 0b0001000) 10

/-- The smallest circuit that decides whether exactly 3 of the 6 inputs are true has exactly 11 gates. -/
abbrev Sym.exact_6_0001000.Statement : Prop :=
  HasSize 6 (sym 0b0001000) 11 ∧ ¬ HasSize 6 (sym 0b0001000) 10

/-- Some circuit of at most 11 gates decides whether the number of true inputs among the 6 is 1 or 5. -/
abbrev Sym.up_6_0100010.Statement : Prop :=
  HasSize 6 (sym 0b0100010) 11

/-- No circuit of 10 gates decides whether the number of true inputs among the 6 is 1 or 5. -/
abbrev Sym.low_6_0100010.Statement : Prop :=
  ¬ HasSize 6 (sym 0b0100010) 10

/-- The smallest circuit that decides whether the number of true inputs among the 6 is 1 or 5 has exactly 11 gates. -/
abbrev Sym.exact_6_0100010.Statement : Prop :=
  HasSize 6 (sym 0b0100010) 11 ∧ ¬ HasSize 6 (sym 0b0100010) 10

/-- Some circuit of at most 10 gates decides whether the number of true inputs among the 6 is 2, 4 or 6. -/
abbrev Sym.up_6_0010101.Statement : Prop :=
  HasSize 6 (sym 0b1010100) 10

/-- No circuit of 9 gates decides whether the number of true inputs among the 6 is 2, 4 or 6. -/
abbrev Sym.low_6_0010101.Statement : Prop :=
  ¬ HasSize 6 (sym 0b1010100) 9

/-- The smallest circuit that decides whether the number of true inputs among the 6 is 2, 4 or 6 has exactly 10 gates. -/
abbrev Sym.exact_6_0010101.Statement : Prop :=
  HasSize 6 (sym 0b1010100) 10 ∧ ¬ HasSize 6 (sym 0b1010100) 9

/-- If fixing two inputs of a function of the number of true inputs leaves three different functions, a circuit for it has two gates more than a circuit for what fixing one input leaves, for either value. -/
abbrev Sym.step.Statement : Prop :=
  ∀ n v s : Nat, 2 ≤ n →
    v % 2 ^ n ≠ v / 2 % 2 ^ n → v / 2 % 2 ^ n ≠ v / 4 % 2 ^ n → v % 2 ^ n ≠ v / 4 % 2 ^ n →
    HasSize (n + 1) (sym v) (s + 2) →
    HasSize n (sym (v % 2 ^ (n + 1))) s ∧ HasSize n (sym (v / 2)) s

/-- Negating every input of a function of the number of true inputs costs no gate, in a circuit that has at least one. -/
abbrev Sym.neg_in.Statement : Prop :=
  ∀ n v w s : Nat, 1 ≤ s → (∀ j, j ≤ n → w.testBit j = v.testBit (n - j)) →
    HasSize n (sym v) s → HasSize n (sym w) s

/-- Negating the output of a function of the number of true inputs costs no gate, in a circuit that has at least one. -/
abbrev Sym.neg_out.Statement : Prop :=
  ∀ n v w s : Nat, 1 ≤ s → (∀ j, j ≤ n → w.testBit j = !v.testBit j) →
    HasSize n (sym v) s → HasSize n (sym w) s

/-- A function that depends on every one of its n inputs has no circuit of fewer than n - 1 gates. -/
abbrev Sym.needs_all.Statement : Prop :=
  ∀ (n s : Nat) (f : List Bool → Bool),
    (∀ i, i < n → ∃ k, k < 2 ^ n ∧ f (bits n k) ≠ f (bits n (k ^^^ 2 ^ i))) →
    HasSize n f s → n ≤ s + 1

/-- For every n from 2 on, some circuit of 2n - 3 gates decides whether its n inputs are all equal. -/
abbrev Sym.all_equal_up.Statement : Prop :=
  ∀ n : Nat, 2 ≤ n → HasSize n (sym (2 ^ n + 1)) (2 * n - 3)

/-- For every n from 2 on, no circuit of 2n - 4 gates decides whether its n inputs are all equal. -/
abbrev Sym.all_equal_low.Statement : Prop :=
  ∀ n : Nat, 2 ≤ n → ¬ HasSize n (sym (2 ^ n + 1)) (2 * n - 4)


/-! ## The statements of cut proposal `4b03eed4-f587-45b3-9c36-ec908faedcab` (a cut of `low_4_01010`), as dexagon filed them on 2026-12-01, from here to the next such heading or the end of the file.
Nothing of the text is changed. sha256 of the text as filed: b033cf26fd3706101272e9bc710672e587fbd2c2e315ab06a67f5e22ac4cb82f -/
abbrev Sym.weight_change_uses_all.Statement : Prop :=
  ∀ n v j : Nat, j < n → v.testBit j ≠ v.testBit (j+1) →
    ∀ i, i < n → ∃ k, k < 2^n ∧
      Circuits.sym v (Circuits.bits n k) ≠ Circuits.sym v (Circuits.bits n (k ^^^ 2^i))


/-! ## The statements the maintainer added on 2026-12-02 for six inputs, from here to the next such heading or the end of the file.
They are for the functions whose smallest size is not settled: for each one an upper bound to prove, and a question to settle either way about fewer gates.
No part of a cut proposal reaches into this. -/

/-- Some circuit of at most 13 gates decides whether the number of true inputs among the 6 is 1 or 3. -/
abbrev Sym.up_6_0101000.Statement : Prop :=
  HasSize 6 (sym 0b0001010) 13

/-- Some circuit of at most 12 gates decides whether the number of true inputs among the 6 is 1 or 3. -/
abbrev Sym.within_6_0101000_12.Statement : Prop :=
  HasSize 6 (sym 0b0001010) 12

/-- Some circuit of at most 15 gates decides whether the number of true inputs among the 6 is 0, 1 or 3. -/
abbrev Sym.up_6_1101000.Statement : Prop :=
  HasSize 6 (sym 0b0001011) 15

/-- Some circuit of at most 12 gates decides whether the number of true inputs among the 6 is 0, 1 or 3. -/
abbrev Sym.within_6_1101000_12.Statement : Prop :=
  HasSize 6 (sym 0b0001011) 12

/-- Some circuit of at most 14 gates decides whether the number of true inputs among the 6 is 0, 1 or 3. -/
abbrev Sym.within_6_1101000_14.Statement : Prop :=
  HasSize 6 (sym 0b0001011) 14

/-- Some circuit of at most 13 gates decides whether the number of true inputs among the 6 is 2 or 3. -/
abbrev Sym.up_6_0011000.Statement : Prop :=
  HasSize 6 (sym 0b0001100) 13

/-- Some circuit of at most 12 gates decides whether the number of true inputs among the 6 is 2 or 3. -/
abbrev Sym.within_6_0011000_12.Statement : Prop :=
  HasSize 6 (sym 0b0001100) 12

/-- Some circuit of at most 14 gates decides whether the number of true inputs among the 6 is 0, 2 or 3. -/
abbrev Sym.up_6_1011000.Statement : Prop :=
  HasSize 6 (sym 0b0001101) 14

/-- Some circuit of at most 12 gates decides whether the number of true inputs among the 6 is 0, 2 or 3. -/
abbrev Sym.within_6_1011000_12.Statement : Prop :=
  HasSize 6 (sym 0b0001101) 12

/-- Some circuit of at most 13 gates decides whether the number of true inputs among the 6 is 0, 2 or 3. -/
abbrev Sym.within_6_1011000_13.Statement : Prop :=
  HasSize 6 (sym 0b0001101) 13

/-- Some circuit of at most 14 gates decides whether the number of true inputs among the 6 is 1, 2 or 3. -/
abbrev Sym.up_6_0111000.Statement : Prop :=
  HasSize 6 (sym 0b0001110) 14

/-- Some circuit of at most 12 gates decides whether the number of true inputs among the 6 is 1, 2 or 3. -/
abbrev Sym.within_6_0111000_12.Statement : Prop :=
  HasSize 6 (sym 0b0001110) 12

/-- Some circuit of at most 13 gates decides whether the number of true inputs among the 6 is 1, 2 or 3. -/
abbrev Sym.within_6_0111000_13.Statement : Prop :=
  HasSize 6 (sym 0b0001110) 13

/-- Some circuit of at most 14 gates decides whether the number of true inputs among the 6 is 0, 1 or 4. -/
abbrev Sym.up_6_1100100.Statement : Prop :=
  HasSize 6 (sym 0b0010011) 14

/-- Some circuit of at most 13 gates decides whether the number of true inputs among the 6 is 0, 1 or 4. -/
abbrev Sym.within_6_1100100_13.Statement : Prop :=
  HasSize 6 (sym 0b0010011) 13

/-- Some circuit of at most 15 gates decides whether the number of true inputs among the 6 is 1, 2 or 4. -/
abbrev Sym.up_6_0110100.Statement : Prop :=
  HasSize 6 (sym 0b0010110) 15

/-- Some circuit of at most 13 gates decides whether the number of true inputs among the 6 is 1, 2 or 4. -/
abbrev Sym.within_6_0110100_13.Statement : Prop :=
  HasSize 6 (sym 0b0010110) 13

/-- Some circuit of at most 14 gates decides whether the number of true inputs among the 6 is 1, 2 or 4. -/
abbrev Sym.within_6_0110100_14.Statement : Prop :=
  HasSize 6 (sym 0b0010110) 14

/-- Some circuit of at most 15 gates decides whether the number of true inputs among the 6 is 1, 3 or 4. -/
abbrev Sym.up_6_0101100.Statement : Prop :=
  HasSize 6 (sym 0b0011010) 15

/-- Some circuit of at most 13 gates decides whether the number of true inputs among the 6 is 1, 3 or 4. -/
abbrev Sym.within_6_0101100_13.Statement : Prop :=
  HasSize 6 (sym 0b0011010) 13

/-- Some circuit of at most 14 gates decides whether the number of true inputs among the 6 is 1, 3 or 4. -/
abbrev Sym.within_6_0101100_14.Statement : Prop :=
  HasSize 6 (sym 0b0011010) 14

/-- Some circuit of at most 14 gates decides whether the number of true inputs among the 6 is 0, 2, 3 or 4. -/
abbrev Sym.up_6_1011100.Statement : Prop :=
  HasSize 6 (sym 0b0011101) 14

/-- Some circuit of at most 12 gates decides whether the number of true inputs among the 6 is 0, 2, 3 or 4. -/
abbrev Sym.within_6_1011100_12.Statement : Prop :=
  HasSize 6 (sym 0b0011101) 12

/-- Some circuit of at most 13 gates decides whether the number of true inputs among the 6 is 0, 2, 3 or 4. -/
abbrev Sym.within_6_1011100_13.Statement : Prop :=
  HasSize 6 (sym 0b0011101) 13

/-- Some circuit of at most 14 gates decides whether the number of true inputs among the 6 is 0, 2 or 5. -/
abbrev Sym.up_6_1010010.Statement : Prop :=
  HasSize 6 (sym 0b0100101) 14

/-- Some circuit of at most 13 gates decides whether the number of true inputs among the 6 is 0, 2 or 5. -/
abbrev Sym.within_6_1010010_13.Statement : Prop :=
  HasSize 6 (sym 0b0100101) 13

/-- Some circuit of at most 13 gates decides whether the number of true inputs among the 6 is 1, 2 or 5. -/
abbrev Sym.up_6_0110010.Statement : Prop :=
  HasSize 6 (sym 0b0100110) 13

/-- Some circuit of at most 12 gates decides whether the number of true inputs among the 6 is 1, 2 or 5. -/
abbrev Sym.within_6_0110010_12.Statement : Prop :=
  HasSize 6 (sym 0b0100110) 12

/-- Some circuit of at most 14 gates decides whether the number of true inputs among the 6 is 0, 3 or 5. -/
abbrev Sym.up_6_1001010.Statement : Prop :=
  HasSize 6 (sym 0b0101001) 14

/-- Some circuit of at most 13 gates decides whether the number of true inputs among the 6 is 0, 3 or 5. -/
abbrev Sym.within_6_1001010_13.Statement : Prop :=
  HasSize 6 (sym 0b0101001) 13

/-- Some circuit of at most 13 gates decides whether the number of true inputs among the 6 is 1, 2, 3 or 5. -/
abbrev Sym.up_6_0111010.Statement : Prop :=
  HasSize 6 (sym 0b0101110) 13

/-- Some circuit of at most 12 gates decides whether the number of true inputs among the 6 is 1, 2, 3 or 5. -/
abbrev Sym.within_6_0111010_12.Statement : Prop :=
  HasSize 6 (sym 0b0101110) 12

/-- Some circuit of at most 14 gates decides whether the number of true inputs among the 6 is 0, 4 or 5. -/
abbrev Sym.up_6_1000110.Statement : Prop :=
  HasSize 6 (sym 0b0110001) 14

/-- Some circuit of at most 12 gates decides whether the number of true inputs among the 6 is 0, 4 or 5. -/
abbrev Sym.within_6_1000110_12.Statement : Prop :=
  HasSize 6 (sym 0b0110001) 12

/-- Some circuit of at most 13 gates decides whether the number of true inputs among the 6 is 0, 4 or 5. -/
abbrev Sym.within_6_1000110_13.Statement : Prop :=
  HasSize 6 (sym 0b0110001) 13

/-- Some circuit of at most 13 gates decides whether the number of true inputs among the 6 is 0, 1 or 3. -/
abbrev Sym.within_6_1101000_13.Statement : Prop :=
  HasSize 6 (sym 0b0001011) 13
