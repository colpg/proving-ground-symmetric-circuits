import Cuts.exact_4_01100_split
import Proofs.up_4_01100
import Proofs.low_4_01100
-- The closing proof of cut exact_4_01100_split: written from names, and judged like any other answer.

theorem Sym.exact_4_01100 : Sym.exact_4_01100.Statement := Sym.exact_4_01100_split Sym.up_4_01100 Sym.low_4_01100
