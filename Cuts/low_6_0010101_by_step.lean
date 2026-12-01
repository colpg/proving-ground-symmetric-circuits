import Sym.Statements
open Circuits

theorem Sym.low_6_0010101_by_step (h1 : Sym.step.Statement) (h2 : Sym.low_5_001010.Statement) :
    Sym.low_6_0010101.Statement :=
  fun h => h2 (h1 5 0b1010100 7 (by decide) (by decide) (by decide) (by decide) h).1
