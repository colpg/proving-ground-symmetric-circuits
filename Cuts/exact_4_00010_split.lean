import Sym.Statements
open Circuits

theorem Sym.exact_4_00010_split (h1 : Sym.up_4_00010.Statement) (h2 : Sym.low_4_00010.Statement) :
    Sym.exact_4_00010.Statement :=
  ⟨h1, h2⟩
