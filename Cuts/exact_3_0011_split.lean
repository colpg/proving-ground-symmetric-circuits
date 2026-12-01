import Sym.Statements
open Circuits

theorem Sym.exact_3_0011_split (h1 : Sym.up_3_0011.Statement) (h2 : Sym.low_3_0011.Statement) :
    Sym.exact_3_0011.Statement :=
  ⟨h1, h2⟩
