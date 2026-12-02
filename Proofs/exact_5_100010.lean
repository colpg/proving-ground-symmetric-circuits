import Cuts.exact_5_100010_split
import Proofs.up_5_100010
import Proofs.low_5_100010
-- The closing proof of cut exact_5_100010_split: written from names, and judged like any other answer.

theorem Sym.exact_5_100010 : Sym.exact_5_100010.Statement := Sym.exact_5_100010_split Sym.up_5_100010 Sym.low_5_100010
