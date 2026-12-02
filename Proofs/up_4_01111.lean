import Sym.Statements

open Circuits

theorem Sym.up_4_01111 : Sym.up_4_01111.Statement :=
  ⟨[⟨14, 0, 1⟩, ⟨14, 2, 4⟩, ⟨14, 3, 5⟩], 6, by decide, by decide +kernel⟩
