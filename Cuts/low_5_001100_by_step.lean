import Sym.Statements
open Circuits

theorem Sym.low_5_001100_by_step (h1 : Sym.step.Statement) (h2 : Sym.low_4_01100.Statement) :
    Sym.low_5_001100.Statement :=
  fun h => h2 (h1 4 0b001100 5 (by decide) (by decide) (by decide) (by decide) h).2
