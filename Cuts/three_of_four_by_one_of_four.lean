import Sym.Statements

/-- Complementing all four inputs exchanges weights 1 and 3. The existing
input-negation theorem folds complements into truth tables at no gate cost. -/
theorem ProvingGround.Cuts.three_of_four_by_one_of_four
    (h1 : Sym.neg_in.Statement) (h2 : Sym.low_4_01000.Statement) :
    Sym.low_4_00010.Statement := by
  intro three
  exact h2 (h1 4 0b01000 0b00010 6 (by decide) (by decide) three)
