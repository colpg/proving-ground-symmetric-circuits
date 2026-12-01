import Sym.Statements
open Circuits

theorem Sym.low_5_000111_by_step (h1 : Sym.step.Statement) (h2 : Sym.low_4_00111.Statement) :
    Sym.low_5_000111.Statement :=
  fun h => h2 (h1 4 0b111000 6 (by decide) (by decide) (by decide) (by decide) h).2
