import Sym.Statements

-- Six-input decomposition and local resynthesis by Dexagon. Small functions use
-- Donald Knuth's five-input chains via Adam P. Goucher's optimal5 database.
open Circuits

theorem Sym.within_6_0111000_13 : Sym.within_6_0111000_13.Statement :=
  ⟨[⟨6, 0, 1⟩, ⟨6, 0, 3⟩, ⟨14, 6, 7⟩, ⟨6, 1, 7⟩, ⟨6, 2, 9⟩, ⟨6, 8, 2⟩, ⟨8, 4, 5⟩, ⟨14, 4, 5⟩, ⟨2, 11, 13⟩, ⟨6, 14, 12⟩, ⟨2, 15, 8⟩, ⟨14, 16, 10⟩, ⟨6, 17, 14⟩], 18, by decide, by decide +kernel⟩
