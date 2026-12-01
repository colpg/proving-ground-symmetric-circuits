import Sym.Statements
open Circuits

theorem Sym.exact_2_010_split (h1 : Sym.up_2_010.Statement) (h2 : Sym.low_2_010.Statement) :
    Sym.exact_2_010.Statement :=
  ⟨h1, h2⟩
