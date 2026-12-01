import Sym.Statements
open Circuits

theorem Sym.exact_4_10001_split (h1 : Sym.up_4_10001.Statement) (h2 : Sym.low_4_10001.Statement) :
    Sym.exact_4_10001.Statement :=
  ⟨h1, h2⟩
