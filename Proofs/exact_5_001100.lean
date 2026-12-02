import Cuts.exact_5_001100_split
import Proofs.up_5_001100
import Proofs.low_5_001100
-- The closing proof of cut exact_5_001100_split: written from names, and judged like any other answer.

theorem Sym.exact_5_001100 : Sym.exact_5_001100.Statement := Sym.exact_5_001100_split Sym.up_5_001100 Sym.low_5_001100
