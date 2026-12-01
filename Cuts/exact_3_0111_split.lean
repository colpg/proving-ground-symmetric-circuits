import Sym.Statements
open Circuits

theorem Sym.exact_3_0111_split (h1 : Sym.up_3_0111.Statement) (h2 : Sym.low_3_0111.Statement) :
    Sym.exact_3_0111.Statement :=
  ⟨h1, h2⟩
