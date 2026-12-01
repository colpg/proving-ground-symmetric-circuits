import Sym.Statements

open Circuits

private theorem snocInd {P : List Gate → Prop} (nil : P [])
    (snoc : ∀ gs g, P gs → P (gs ++ [g])) (gs : List Gate) : P gs := by
  have aux : ∀ xs : List Gate, P xs.reverse := by
    intro xs
    induction xs with
    | nil => exact nil
    | cons g xs ih => simpa using snoc xs.reverse g ih
  simpa using aux gs.reverse

private theorem push (gs : List Gate) (g : Gate) (x : List Bool) :
    run (gs ++ [g]) x = run gs x ++ [g.eval (run gs x)] := by
  simp [run, List.foldl_append]

private theorem width (gs : List Gate) (x : List Bool) :
    (run gs x).length = x.length + gs.length := by
  induction gs using snocInd with
  | nil => simp [run]
  | snoc gs g ih => simp [push, ih, Nat.add_assoc]

private theorem lastWire (x : List Bool) (b : Bool) :
    (x ++ [b]).getD x.length false = b := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_concat_length]; rfl

private theorem otherWire (x : List Bool) (b : Bool) (i : Nat) (h : i ≠ x.length) :
    (x ++ [b]).getD i false = x.getD i false := by
  simp only [List.getD_eq_getElem?_getD]
  by_cases hl : i < x.length
  · rw [List.getElem?_append_left hl]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

private def table (f : Bool → Bool → Bool) :=
  (f false false).toNat + 2 * (f false true).toNat +
    4 * (f true false).toNat + 8 * (f true true).toNat

private theorem lookup (f : Bool → Bool → Bool) (a b : Bool) :
    (table f).testBit (2*a.toNat+b.toNat) = f a b := by
  unfold table
  cases a <;> cases b <;> cases f false false <;> cases f false true <;>
    cases f true false <;> cases f true true <;> decide

private def flipAt (n i : Nat) (v : Bool) := if i<n then !v else v
private def recode (n : Nat) (g : Gate) : Gate :=
  ⟨table (fun a b => g.op.testBit (2*(flipAt n g.a a).toNat+(flipAt n g.b b).toNat)),g.a,g.b⟩

private theorem mappedRead (x : List Bool) (i : Nat) :
    (x.map Bool.not).getD i false = flipAt x.length i (x.getD i false) := by
  induction x generalizing i with
  | nil => simp [flipAt, List.getD_eq_getElem?_getD]
  | cons a xs ih =>
    cases i with
    | zero => simp [flipAt,List.getD_eq_getElem?_getD]
    | succ j => simpa [List.getD_eq_getElem?_getD,flipAt] using ih j

private theorem simWires (gs : List Gate) (x : List Bool) (i : Nat) :
    (run gs (x.map Bool.not)).getD i false =
      flipAt x.length i ((run (gs.map (recode x.length)) x).getD i false) := by
  induction gs using snocInd generalizing i with
  | nil => exact mappedRead x i
  | snoc gs g ih =>
    simp only [List.map_append,List.map_cons,List.map_nil,push]
    have ho : (run gs (x.map Bool.not)).length = x.length + gs.length := by simp [width]
    have hn : (run (gs.map (recode x.length)) x).length = x.length + gs.length := by simp [width]
    by_cases eq : i=x.length+gs.length
    · rw [show i=(run gs (x.map Bool.not)).length by omega,lastWire]
      rw [ho,← hn,lastWire,hn]
      simp only [flipAt, show ¬ x.length+gs.length < x.length by omega, if_false]
      simp only [Gate.eval,recode,lookup]
      rw [ih g.a,ih g.b]
    · rw [otherWire _ _ _ (by omega),otherWire _ _ _ (by omega)]
      exact ih _

private theorem inputWire (gs : List Gate) (x : List Bool) (i : Nat) (h : i<x.length) :
    (run gs x).getD i false = x.getD i false := by
  induction gs using snocInd with
  | nil => rfl
  | snoc gs g ih => rw [push,otherWire _ _ _ (by rw [width]; omega),ih]

private theorem invertedBits (n k : Nat) :
    bits n (k ^^^ (2^n-1)) = (bits n k).map Bool.not := by
  simp only [bits,List.map_map]
  apply List.map_congr_left
  intro i hi
  have h : i<n := List.mem_range.mp hi
  simp [Function.comp_def,Nat.testBit_xor,h]

private theorem countPair (x : List Bool) : ones (x.map Bool.not) + ones x = x.length := by
  induction x with
  | nil => decide
  | cons a xs ih =>
    unfold ones at *
    cases a <;> simp_all [List.count_cons] <;> omega

theorem Sym.neg_in : Sym.neg_in.Statement := by
  intro n v w s hs hpat h
  obtain ⟨gs,o,hlen,hc⟩ := h
  have val (k : Nat) (hk : k<2^n) :
      (run gs ((bits n k).map Bool.not)).getD o false = sym w (bits n k) := by
    have hp : 0<2^n := Nat.two_pow_pos _
    have hx : (bits n k).length = n := by simp [bits]
    have he := hc _ (Nat.xor_lt_two_pow hk (show 2^n-1<2^n by omega))
    rw [invertedBits] at he
    rw [he]
    have cnt := countPair (bits n k)
    have hw : ones (bits n k) ≤ n := by omega
    show v.testBit _ = w.testBit _
    rw [hpat _ hw,show ones ((bits n k).map Bool.not)=n-ones (bits n k) by omega]
  by_cases hi : o<n
  · refine ⟨[⟨3,o,o⟩],n,by simpa using hs,?_⟩
    intro k hk
    have hx : (bits n k).length = n := by simp [bits]
    rw [←val k hk,inputWire gs ((bits n k).map Bool.not) o (by simpa [hx] using hi),mappedRead,hx]
    change (bits n k ++ [_]).getD n false = flipAt n o _
    have hp := lastWire (bits n k) ((Gate.mk 3 o o).eval (bits n k))
    rw [hx] at hp
    rw [hp]
    simp only [Gate.eval,flipAt,hx,hi,if_true]
    cases (bits n k).getD o false <;> decide
  · refine ⟨gs.map (recode n),o,by simpa using hlen,?_⟩
    intro k hk
    have hx : (bits n k).length=n := by simp [bits]
    rw [←val k hk,simWires,hx]
    simp [flipAt,hi]
