import Sym.Statements

open Circuits

theorem Sym.up_3_0011 : Sym.up_3_0011.Statement :=
  -- Start with the first bit. Flip it precisely when the other two both differ.
  ⟨[⟨6, 0, 1⟩, ⟨6, 0, 2⟩, ⟨8, 3, 4⟩, ⟨6, 0, 5⟩], 6, by decide, by decide +kernel⟩
