import Sym.Statements

-- Six-input decomposition and local resynthesis by Dexagon. Small functions use
-- Donald Knuth's five-input chains via Adam P. Goucher's optimal5 database.
open Circuits

theorem Sym.up_6_1000110 : Sym.up_6_1000110.Statement :=
  ⟨[⟨6, 0, 1⟩, ⟨6, 0, 4⟩, ⟨14, 6, 7⟩, ⟨6, 6, 4⟩, ⟨6, 8, 9⟩, ⟨6, 2, 9⟩, ⟨14, 3, 5⟩, ⟨6, 3, 5⟩, ⟨6, 13, 8⟩, ⟨14, 11, 14⟩, ⟨6, 15, 12⟩, ⟨14, 11, 13⟩, ⟨4, 17, 10⟩, ⟨1, 16, 18⟩], 19, by decide, by decide +kernel⟩
