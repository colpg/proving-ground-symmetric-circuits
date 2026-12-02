import Cuts.exact_2_010_split
import Proofs.up_2_010
import Proofs.low_2_010
-- The closing proof of cut exact_2_010_split: written from names, and judged like any other answer.

theorem Sym.exact_2_010 : Sym.exact_2_010.Statement := Sym.exact_2_010_split Sym.up_2_010 Sym.low_2_010
