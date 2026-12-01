import Sym.Statements
open Circuits

theorem Sym.exact_5_010100_split (h1 : Sym.up_5_010100.Statement) (h2 : Sym.low_5_010100.Statement) :
    Sym.exact_5_010100.Statement :=
  ⟨h1, h2⟩
