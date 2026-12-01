import Sym.Statements
open Circuits

theorem Sym.low_6_0001000_by_step (h1 : Sym.step.Statement) (h2 : Sym.low_5_001000.Statement) :
    Sym.low_6_0001000.Statement :=
  fun h => h2 (h1 5 0b0001000 8 (by decide) (by decide) (by decide) (by decide) h).2
