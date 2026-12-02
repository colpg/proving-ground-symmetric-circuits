import Sym.Statements

-- Six-input decomposition and local resynthesis by Dexagon. Small functions use
-- Donald Knuth's five-input chains via Adam P. Goucher's optimal5 database.
open Circuits

theorem Sym.within_6_1101000_14 : Sym.within_6_1101000_14.Statement :=
  ⟨[⟨6, 0, 1⟩, ⟨6, 0, 4⟩, ⟨14, 6, 7⟩, ⟨6, 4, 6⟩, ⟨6, 2, 9⟩, ⟨8, 5, 3⟩, ⟨6, 5, 3⟩, ⟨6, 2, 12⟩, ⟨14, 13, 8⟩, ⟨4, 14, 10⟩, ⟨6, 8, 2⟩, ⟨2, 16, 11⟩, ⟨14, 15, 17⟩, ⟨9, 18, 12⟩], 19, by decide, by decide +kernel⟩
