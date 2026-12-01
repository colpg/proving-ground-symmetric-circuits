import Sym.Statements
open Circuits

theorem Sym.exact_4_01100_split (h1 : Sym.up_4_01100.Statement) (h2 : Sym.low_4_01100.Statement) :
    Sym.exact_4_01100.Statement :=
  ⟨h1, h2⟩
