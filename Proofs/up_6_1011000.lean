import Sym.Statements

-- Six-input decomposition and local resynthesis by Dexagon. Small functions use
-- Donald Knuth's five-input chains via Adam P. Goucher's optimal5 database.
open Circuits

theorem Sym.up_6_1011000 : Sym.up_6_1011000.Statement :=
  ⟨[⟨6, 0, 1⟩, ⟨6, 6, 2⟩, ⟨6, 7, 3⟩, ⟨6, 0, 7⟩, ⟨14, 9, 6⟩, ⟨2, 7, 8⟩, ⟨6, 10, 11⟩, ⟨6, 1, 4⟩, ⟨14, 13, 12⟩, ⟨4, 14, 8⟩, ⟨6, 4, 15⟩, ⟨6, 4, 5⟩, ⟨14, 16, 17⟩, ⟨9, 12, 18⟩], 19, by decide, by decide +kernel⟩
