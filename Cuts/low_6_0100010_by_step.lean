import Sym.Statements
open Circuits

theorem Sym.low_6_0100010_by_step (h1 : Sym.step.Statement) (h2 : Sym.low_5_100010.Statement) :
    Sym.low_6_0100010.Statement :=
  fun h => h2 (h1 5 0b0100010 8 (by decide) (by decide) (by decide) (by decide) h).2
