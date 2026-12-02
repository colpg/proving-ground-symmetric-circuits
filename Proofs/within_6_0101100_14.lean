import Sym.Statements

-- Six-input decomposition and local resynthesis by Dexagon. Small functions use
-- Donald Knuth's five-input chains via Adam P. Goucher's optimal5 database.
open Circuits

theorem Sym.within_6_0101100_14 : Sym.within_6_0101100_14.Statement :=
  ⟨[⟨6, 0, 1⟩, ⟨6, 2, 3⟩, ⟨6, 0, 4⟩, ⟨14, 6, 8⟩, ⟨6, 6, 4⟩, ⟨6, 5, 10⟩, ⟨6, 2, 11⟩, ⟨2, 7, 12⟩, ⟨6, 9, 13⟩, ⟨2, 11, 14⟩, ⟨6, 5, 9⟩, ⟨14, 13, 16⟩, ⟨4, 17, 15⟩, ⟨6, 18, 7⟩], 19, by decide, by decide +kernel⟩
