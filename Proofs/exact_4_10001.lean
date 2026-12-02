import Cuts.exact_4_10001_split
import Proofs.up_4_10001
import Proofs.low_4_10001
-- The closing proof of cut exact_4_10001_split: written from names, and judged like any other answer.

theorem Sym.exact_4_10001 : Sym.exact_4_10001.Statement := Sym.exact_4_10001_split Sym.up_4_10001 Sym.low_4_10001
