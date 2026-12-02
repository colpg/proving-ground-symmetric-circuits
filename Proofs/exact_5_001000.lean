import Cuts.exact_5_001000_split
import Proofs.up_5_001000
import Proofs.low_5_001000
-- The closing proof of cut exact_5_001000_split: written from names, and judged like any other answer.

theorem Sym.exact_5_001000 : Sym.exact_5_001000.Statement := Sym.exact_5_001000_split Sym.up_5_001000 Sym.low_5_001000
