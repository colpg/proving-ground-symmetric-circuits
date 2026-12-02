import Sym.Statements

-- Six-input decomposition and local resynthesis by Dexagon. Small functions use
-- Donald Knuth's five-input chains via Adam P. Goucher's optimal5 database.
open Circuits

theorem Sym.up_6_1001010 : Sym.up_6_1001010.Statement :=
  ⟨[⟨6, 0, 1⟩, ⟨6, 6, 2⟩, ⟨4, 6, 2⟩, ⟨14, 0, 1⟩, ⟨2, 8, 9⟩, ⟨8, 4, 5⟩, ⟨14, 4, 5⟩, ⟨6, 7, 3⟩, ⟨14, 3, 10⟩, ⟨6, 14, 12⟩, ⟨4, 13, 10⟩, ⟨4, 15, 16⟩, ⟨14, 17, 11⟩, ⟨9, 18, 13⟩], 19, by decide, by decide +kernel⟩
