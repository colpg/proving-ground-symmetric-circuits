import Sym.Statements
open Circuits

theorem Sym.exact_3_0101_split (h1 : Sym.up_3_0101.Statement) (h2 : Sym.low_3_0101.Statement) :
    Sym.exact_3_0101.Statement :=
  ⟨h1, h2⟩
