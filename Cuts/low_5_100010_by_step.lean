import Sym.Statements
open Circuits

theorem Sym.low_5_100010_by_step (h1 : Sym.step.Statement) (h2 : Sym.low_4_00010.Statement) :
    Sym.low_5_100010.Statement :=
  fun h => h2 (h1 4 0b010001 6 (by decide) (by decide) (by decide) (by decide) h).2
