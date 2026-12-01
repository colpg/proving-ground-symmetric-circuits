import Sym.Statements
open Circuits

theorem Sym.low_5_001000_by_step (h1 : Sym.step.Statement) (h2 : Sym.low_4_01000.Statement) :
    Sym.low_5_001000.Statement :=
  fun h => h2 (h1 4 0b000100 6 (by decide) (by decide) (by decide) (by decide) h).2
