import Sym.Statements
open Circuits

theorem Sym.low_4_01100_by_step (h1 : Sym.step.Statement) (h2 : Sym.low_3_1100.Statement) :
    Sym.low_4_01100.Statement :=
  fun h => h2 (h1 3 0b00110 3 (by decide) (by decide) (by decide) (by decide) h).2
