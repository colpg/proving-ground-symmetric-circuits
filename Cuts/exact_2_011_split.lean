import Sym.Statements
open Circuits

theorem Sym.exact_2_011_split (h1 : Sym.up_2_011.Statement) (h2 : Sym.low_2_011.Statement) :
    Sym.exact_2_011.Statement :=
  ⟨h1, h2⟩
