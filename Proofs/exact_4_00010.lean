import Cuts.exact_4_00010_split
import Proofs.up_4_00010
import Proofs.low_4_00010
-- The closing proof of cut exact_4_00010_split: written from names, and judged like any other answer.

theorem Sym.exact_4_00010 : Sym.exact_4_00010.Statement := Sym.exact_4_00010_split Sym.up_4_00010 Sym.low_4_00010
