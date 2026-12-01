import Sym.Statements
open Circuits

theorem Sym.exact_5_100010_split (h1 : Sym.up_5_100010.Statement) (h2 : Sym.low_5_100010.Statement) :
    Sym.exact_5_100010.Statement :=
  ⟨h1, h2⟩
