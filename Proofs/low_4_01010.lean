import Cuts.four_parity_by_essentiality
import Proofs.needs_all
import Proofs.weight_change_uses_all
-- The closing proof of cut four_parity_by_essentiality: written from names, and judged like any other answer.

theorem Sym.low_4_01010 : Sym.low_4_01010.Statement := Sym.four_parity_by_essentiality Sym.needs_all Sym.weight_change_uses_all
