import Sym.Statements

open Circuits

theorem Sym.up_4_01010 : Sym.up_4_01010.Statement :=
  ⟨[⟨6, 0, 1⟩, ⟨6, 2, 4⟩, ⟨6, 3, 5⟩], 6, by decide, by decide +kernel⟩
