import Sym.Statements
open Circuits

theorem Sym.exact_6_0100010_split (h1 : Sym.up_6_0100010.Statement) (h2 : Sym.low_6_0100010.Statement) :
    Sym.exact_6_0100010.Statement :=
  ⟨h1, h2⟩
