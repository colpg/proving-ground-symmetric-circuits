import Sym.Statements
open Circuits

theorem Sym.exact_5_000111_split (h1 : Sym.up_5_000111.Statement) (h2 : Sym.low_5_000111.Statement) :
    Sym.exact_5_000111.Statement :=
  ⟨h1, h2⟩
