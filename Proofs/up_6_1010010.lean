import Sym.Statements

-- Six-input decomposition and local resynthesis by Dexagon. Small functions use
-- Donald Knuth's five-input chains via Adam P. Goucher's optimal5 database.
open Circuits

theorem Sym.up_6_1010010 : Sym.up_6_1010010.Statement :=
  ⟨[⟨6, 0, 1⟩, ⟨6, 0, 4⟩, ⟨14, 6, 7⟩, ⟨6, 6, 4⟩, ⟨6, 2, 9⟩, ⟨8, 3, 5⟩, ⟨14, 3, 5⟩, ⟨4, 8, 10⟩, ⟨6, 2, 11⟩, ⟨14, 13, 14⟩, ⟨6, 15, 8⟩, ⟨4, 10, 12⟩, ⟨14, 17, 16⟩, ⟨9, 18, 12⟩], 19, by decide, by decide +kernel⟩
