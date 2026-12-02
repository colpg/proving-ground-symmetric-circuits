import Cuts.exact_4_00101_split
import Proofs.up_4_00101
import Proofs.low_4_00101
-- The closing proof of cut exact_4_00101_split: written from names, and judged like any other answer.

theorem Sym.exact_4_00101 : Sym.exact_4_00101.Statement := Sym.exact_4_00101_split Sym.up_4_00101 Sym.low_4_00101
