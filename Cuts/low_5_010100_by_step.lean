import Sym.Statements
open Circuits

theorem Sym.low_5_010100_by_step (h1 : Sym.step.Statement) (h2 : Sym.low_4_10100.Statement) :
    Sym.low_5_010100.Statement :=
  fun h => h2 (h1 4 0b001010 5 (by decide) (by decide) (by decide) (by decide) h).2
