import Sym.Statements

-- Six-input decomposition and local resynthesis by Dexagon. Small functions use
-- Donald Knuth's five-input chains via Adam P. Goucher's optimal5 database.
open Circuits

theorem Sym.up_6_1101000 : Sym.up_6_1101000.Statement :=
  ⟨[⟨6, 0, 1⟩, ⟨6, 2, 3⟩, ⟨6, 0, 4⟩, ⟨14, 6, 8⟩, ⟨6, 6, 4⟩, ⟨6, 9, 10⟩, ⟨6, 2, 10⟩, ⟨6, 10, 7⟩, ⟨4, 12, 7⟩, ⟨6, 9, 14⟩, ⟨14, 5, 15⟩, ⟨2, 13, 16⟩, ⟨6, 17, 5⟩, ⟨2, 15, 11⟩, ⟨1, 18, 19⟩], 20, by decide, by decide +kernel⟩
