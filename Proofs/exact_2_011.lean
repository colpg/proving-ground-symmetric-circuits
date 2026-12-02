import Cuts.exact_2_011_split
import Proofs.up_2_011
import Proofs.low_2_011
-- The closing proof of cut exact_2_011_split: written from names, and judged like any other answer.

theorem Sym.exact_2_011 : Sym.exact_2_011.Statement := Sym.exact_2_011_split Sym.up_2_011 Sym.low_2_011
