import Sym.Statements

-- Six-input decomposition and local resynthesis by Dexagon. Small functions use
-- Donald Knuth's five-input chains via Adam P. Goucher's optimal5 database.
open Circuits

theorem Sym.up_6_0111010 : Sym.up_6_0111010.Statement :=
  ⟨[⟨6, 0, 1⟩, ⟨6, 6, 2⟩, ⟨6, 7, 3⟩, ⟨6, 0, 7⟩, ⟨14, 6, 9⟩, ⟨4, 10, 8⟩, ⟨2, 11, 7⟩, ⟨14, 4, 5⟩, ⟨2, 12, 13⟩, ⟨6, 14, 10⟩, ⟨6, 5, 8⟩, ⟨6, 16, 4⟩, ⟨14, 15, 17⟩], 18, by decide, by decide +kernel⟩
