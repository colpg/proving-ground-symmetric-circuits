import Sym.Statements
open Circuits

theorem Sym.low_5_001010_by_step (h1 : Sym.step.Statement) (h2 : Sym.low_4_00101.Statement) :
    Sym.low_5_001010.Statement :=
  fun h => h2 (h1 4 0b010100 5 (by decide) (by decide) (by decide) (by decide) h).1
