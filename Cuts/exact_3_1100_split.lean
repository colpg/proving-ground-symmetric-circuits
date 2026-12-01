import Sym.Statements
open Circuits

theorem Sym.exact_3_1100_split (h1 : Sym.up_3_1100.Statement) (h2 : Sym.low_3_1100.Statement) :
    Sym.exact_3_1100.Statement :=
  ⟨h1, h2⟩
