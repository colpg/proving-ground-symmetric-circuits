import Cuts.exact_4_01000_split
import Proofs.up_4_01000
import Proofs.low_4_01000
-- The closing proof of cut exact_4_01000_split: written from names, and judged like any other answer.

theorem Sym.exact_4_01000 : Sym.exact_4_01000.Statement := Sym.exact_4_01000_split Sym.up_4_01000 Sym.low_4_01000
