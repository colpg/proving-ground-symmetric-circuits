import Sym.Statements

-- Six-input decomposition and local resynthesis by Dexagon. Small functions use
-- Donald Knuth's five-input chains via Adam P. Goucher's optimal5 database.
open Circuits

theorem Sym.up_6_0110010 : Sym.up_6_0110010.Statement :=
  ⟨[⟨6, 0, 1⟩, ⟨6, 6, 2⟩, ⟨6, 0, 7⟩, ⟨14, 8, 6⟩, ⟨6, 4, 5⟩, ⟨6, 5, 3⟩, ⟨14, 11, 10⟩, ⟨14, 9, 12⟩, ⟨8, 13, 3⟩, ⟨6, 14, 10⟩, ⟨8, 15, 7⟩, ⟨6, 16, 12⟩, ⟨6, 17, 9⟩], 18, by decide, by decide +kernel⟩
