import Sym.Statements
open Circuits

theorem Sym.exact_4_01000_split (h1 : Sym.up_4_01000.Statement) (h2 : Sym.low_4_01000.Statement) :
    Sym.exact_4_01000.Statement :=
  ⟨h1, h2⟩
