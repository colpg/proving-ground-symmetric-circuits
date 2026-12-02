import Sym.Statements

-- Six-input decomposition and local resynthesis by Dexagon. Small functions use
-- Donald Knuth's five-input chains via Adam P. Goucher's optimal5 database.
open Circuits

theorem Sym.within_6_0110100_14 : Sym.within_6_0110100_14.Statement :=
  ⟨[⟨6, 0, 1⟩, ⟨6, 0, 4⟩, ⟨14, 6, 7⟩, ⟨6, 1, 7⟩, ⟨6, 9, 3⟩, ⟨2, 3, 10⟩, ⟨6, 11, 8⟩, ⟨6, 5, 10⟩, ⟨4, 13, 12⟩, ⟨6, 2, 5⟩, ⟨14, 14, 15⟩, ⟨14, 8, 9⟩, ⟨4, 17, 10⟩, ⟨6, 16, 18⟩], 19, by decide, by decide +kernel⟩
