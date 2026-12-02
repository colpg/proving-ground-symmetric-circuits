import Sym.Statements

theorem Sym.four_parity_by_essentiality
    (h1 : Sym.needs_all.Statement) (h2 : Sym.weight_change_uses_all.Statement) :
    Sym.low_4_01010.Statement := by
  intro small
  have essential := h2 4 0b01010 0 (by decide) (by decide)
  have bound := h1 4 2 (Circuits.sym 0b01010) essential small
  omega
