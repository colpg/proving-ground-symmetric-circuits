import Cuts.exact_3_1100_split
import Proofs.up_3_1100
import Proofs.low_3_1100
-- The closing proof of cut exact_3_1100_split: written from names, and judged like any other answer.

theorem Sym.exact_3_1100 : Sym.exact_3_1100.Statement := Sym.exact_3_1100_split Sym.up_3_1100 Sym.low_3_1100
