import Sym.Statements

-- Six-input decomposition and local resynthesis by Dexagon. Small functions use
-- Donald Knuth's five-input chains via Adam P. Goucher's optimal5 database.
open Circuits

theorem Sym.up_6_0011000 : Sym.up_6_0011000.Statement :=
  ⟨[⟨6, 0, 1⟩, ⟨6, 0, 4⟩, ⟨14, 6, 7⟩, ⟨6, 4, 6⟩, ⟨8, 5, 2⟩, ⟨4, 10, 8⟩, ⟨6, 8, 10⟩, ⟨6, 9, 3⟩, ⟨14, 13, 11⟩, ⟨6, 2, 9⟩, ⟨6, 15, 5⟩, ⟨8, 14, 16⟩, ⟨6, 17, 12⟩], 18, by decide, by decide +kernel⟩
