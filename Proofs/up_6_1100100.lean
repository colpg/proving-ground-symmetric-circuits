import Sym.Statements

-- Six-input decomposition and local resynthesis by Dexagon. Small functions use
-- Donald Knuth's five-input chains via Adam P. Goucher's optimal5 database.
open Circuits

theorem Sym.up_6_1100100 : Sym.up_6_1100100.Statement :=
  ⟨[⟨6, 0, 1⟩, ⟨6, 0, 4⟩, ⟨14, 6, 7⟩, ⟨6, 6, 4⟩, ⟨6, 2, 9⟩, ⟨8, 5, 3⟩, ⟨14, 5, 3⟩, ⟨4, 12, 8⟩, ⟨6, 11, 10⟩, ⟨14, 13, 14⟩, ⟨14, 11, 2⟩, ⟨6, 16, 12⟩, ⟨2, 17, 15⟩, ⟨9, 18, 8⟩], 19, by decide, by decide +kernel⟩
