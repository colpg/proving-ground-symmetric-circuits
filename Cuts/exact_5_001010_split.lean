import Sym.Statements
open Circuits

theorem Sym.exact_5_001010_split (h1 : Sym.up_5_001010.Statement) (h2 : Sym.low_5_001010.Statement) :
    Sym.exact_5_001010.Statement :=
  ⟨h1, h2⟩
