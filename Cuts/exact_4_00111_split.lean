import Sym.Statements
open Circuits

theorem Sym.exact_4_00111_split (h1 : Sym.up_4_00111.Statement) (h2 : Sym.low_4_00111.Statement) :
    Sym.exact_4_00111.Statement :=
  ⟨h1, h2⟩
