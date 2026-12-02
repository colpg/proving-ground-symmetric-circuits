import Sym.Statements

-- Six-input decomposition and local resynthesis by Dexagon. Small functions use
-- Donald Knuth's five-input chains via Adam P. Goucher's optimal5 database.
open Circuits

theorem Sym.up_6_0111000 : Sym.up_6_0111000.Statement :=
  ⟨[⟨6, 0, 1⟩, ⟨6, 6, 2⟩, ⟨4, 6, 2⟩, ⟨14, 0, 1⟩, ⟨2, 8, 9⟩, ⟨14, 4, 5⟩, ⟨8, 4, 5⟩, ⟨14, 3, 7⟩, ⟨8, 3, 7⟩, ⟨6, 10, 13⟩, ⟨4, 15, 12⟩, ⟨6, 11, 10⟩, ⟨4, 17, 14⟩, ⟨14, 16, 18⟩], 19, by decide, by decide +kernel⟩
