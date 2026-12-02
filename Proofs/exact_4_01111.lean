import Cuts.exact_4_01111_split
import Proofs.up_4_01111
import Proofs.low_4_01111
-- The closing proof of cut exact_4_01111_split: written from names, and judged like any other answer.

theorem Sym.exact_4_01111 : Sym.exact_4_01111.Statement := Sym.exact_4_01111_split Sym.up_4_01111 Sym.low_4_01111
