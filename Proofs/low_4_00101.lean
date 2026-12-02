import Sym.Statements
open Circuits
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

/-!
`Sym.low_4_00101` from the step lemma plus a three-input bound, all inlined (Apache-2.0 parts reused):
* namespace `Sym.L4C.StepProof` and `Sym.L4C.stepLemma` are `Proofs/step.lean` of this goal
  (by Excelsior, adapted from the Apache-2.0 proof of Mod3.step in colpg/proving-ground-mod3
  at 6662667b0825010c6e66c62661aafdf00eca43b6), renamed only;
* namespace `Sym.L4C.Three` is `Proofs/low_3_0011.lean` of this goal with the target table
  changed to 104 = sym 4 on three inputs (no circuit of 3 gates computes it).
Step with n = 3, s = 3, v = 20: a 5-gate circuit for sym 20 on 4 inputs would give a 3-gate
circuit for sym 4 on 3 inputs.
-/

namespace Sym.L4C.StepProof

abbrev Asg := Nat → Bool
abbrev Fn := Asg → Bool

/-- The truth table read as a function. -/
def tab (op : Nat) (p q : Bool) : Bool := op.testBit (2 * p.toNat + q.toNat)

/-- A truth table made from a function. -/
def mkOp (f : Bool → Bool → Bool) : Nat :=
  (f false false).toNat + 2 * (f false true).toNat + 4 * (f true false).toNat + 8 * (f true true).toNat

theorem tab_mkOp (f : Bool → Bool → Bool) (p q : Bool) : tab (mkOp f) p q = f p q := by
  unfold tab mkOp
  cases p <;> cases q <;>
    (generalize f false false = a; generalize f false true = b
     generalize f true false = c; generalize f true true = d
     cases a <;> cases b <;> cases c <;> cases d <;> decide)

def cF : Fn := fun _ => false
def proj (i : Nat) : Fn := fun x => x i
def neg (f : Fn) : Fn := fun x => !f x

theorem neg_neg (f : Fn) : neg (neg f) = f := by
  funext x; simp [neg]

/-- A gate that stores the functions it reads. -/
structure SGate where
  op : Nat
  a : Fn
  b : Fn

def SGate.val (g : SGate) : Fn := fun x => tab g.op (g.a x) (g.b x)

/-- Available, or the negation of something available. -/
def Lit (A : Fn → Prop) (f : Fn) : Prop := A f ∨ A (neg f)

theorem Lit.neg {A : Fn → Prop} {f : Fn} (h : Lit A f) : Lit A (neg f) := by
  rcases h with h | h
  · exact Or.inr (by rwa [neg_neg])
  · exact Or.inl h

theorem Lit_mono {A A' : Fn → Prop} (h : ∀ f, A f → Lit A' f) {f : Fn} (hf : Lit A f) : Lit A' f := by
  rcases hf with hf | hf
  · exact h f hf
  · have := (h _ hf).neg
    rwa [neg_neg] at this

/-- Every gate reads literals of what is available: `A`, then also the values of earlier gates. -/
def V (A : Fn → Prop) : List SGate → Prop
  | [] => True
  | g :: gs => Lit A g.a ∧ Lit A g.b ∧ V (fun f => A f ∨ f = g.val) gs

/-- What is available after the chain. -/
def End (A : Fn → Prop) (gs : List SGate) (f : Fn) : Prop := A f ∨ ∃ g, g ∈ gs ∧ f = g.val

theorem V_mono : ∀ (gs : List SGate) {A A' : Fn → Prop}, (∀ f, A f → Lit A' f) → V A gs → V A' gs
  | [], _, _, _, _ => trivial
  | g :: gs, A, A', h, hv => by
    obtain ⟨ha, hb, hr⟩ := hv
    refine ⟨Lit_mono h ha, Lit_mono h hb, V_mono gs ?_ hr⟩
    intro f hf
    rcases hf with hf | hf
    · rcases h f hf with h1 | h1
      · exact Or.inl (Or.inl h1)
      · exact Or.inr (Or.inl h1)
    · exact Or.inl (Or.inr hf)

theorem End_cons {A : Fn → Prop} {g : SGate} {gs : List SGate} {f : Fn} :
    End A (g :: gs) f ↔ End (fun f => A f ∨ f = g.val) gs f := by
  unfold End
  constructor
  · rintro (h | ⟨k, hk, rfl⟩)
    · exact Or.inl (Or.inl h)
    · rcases List.mem_cons.mp hk with rfl | hk
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr ⟨k, hk, rfl⟩
  · rintro ((h | h) | ⟨k, hk, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨g, List.mem_cons_self, h⟩
    · exact Or.inr ⟨k, List.mem_cons_of_mem _ hk, rfl⟩

/-- The arguments of a gate inside a valid chain are literals of what came before it. -/
theorem V_args : ∀ (pre : List SGate) {A : Fn → Prop} {d : SGate} {post : List SGate},
    V A (pre ++ d :: post) → Lit (End A pre) d.a ∧ Lit (End A pre) d.b
  | [], _, _, _, hv => ⟨Lit_mono (fun _ h => Or.inl (Or.inl h)) hv.1, Lit_mono (fun _ h => Or.inl (Or.inl h)) hv.2.1⟩
  | g :: pre, A, d, post, hv => by
    have ih := V_args pre hv.2.2
    exact ⟨Lit_mono (fun _ h => Or.inl (End_cons.mpr h)) ih.1, Lit_mono (fun _ h => Or.inl (End_cons.mpr h)) ih.2⟩

/-- A gate whose value was already available as a literal can be taken out. -/
theorem V_delete : ∀ (pre : List SGate) {A : Fn → Prop} {d : SGate} {post : List SGate},
    V A (pre ++ d :: post) → Lit (End A pre) d.val → V A (pre ++ post)
  | [], A, d, post, hv, hd => by
    have hd' : Lit A d.val := Lit_mono (fun f h => by
      rcases h with h | ⟨k, hk, _⟩
      · exact Or.inl h
      · cases hk) hd
    refine V_mono post ?_ hv.2.2
    intro f hf
    rcases hf with hf | rfl
    · exact Or.inl hf
    · exact hd'
  | g :: pre, A, d, post, hv, hd => by
    refine ⟨hv.1, hv.2.1, V_delete pre hv.2.2 ?_⟩
    exact Lit_mono (fun _ h => Or.inl (End_cons.mp h)) hd

/-- After the deletion, whatever was available at the end still is, as a literal. -/
theorem End_delete {A : Fn → Prop} {pre post : List SGate} {d : SGate} {f : Fn}
    (hd : Lit (End A pre) d.val) (hf : End A (pre ++ d :: post) f) : Lit (End A (pre ++ post)) f := by
  have up : ∀ f, End A pre f → Lit (End A (pre ++ post)) f := by
    intro f h
    rcases h with h | ⟨k, hk, rfl⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨k, List.mem_append_left _ hk, rfl⟩)
  rcases hf with h | ⟨k, hk, rfl⟩
  · exact Or.inl (Or.inl h)
  · rcases List.mem_append.mp hk with hk | hk
    · exact Or.inl (Or.inr ⟨k, List.mem_append_left _ hk, rfl⟩)
    · rcases List.mem_cons.mp hk with rfl | hk
      · exact Lit_mono up hd
      · exact Or.inl (Or.inr ⟨k, List.mem_append_right _ hk, rfl⟩)

/-- A function of one bit, applied after `b`, is `b`, its negation, or a constant. -/
theorem unary_cases (u : Bool → Bool) (b : Fn) :
    (fun x => u (b x)) = b ∨ (fun x => u (b x)) = neg b ∨ (fun x => u (b x)) = cF ∨ (fun x => u (b x)) = neg cF := by
  cases h0 : u false <;> cases h1 : u true
  · right; right; left
    funext x; simp only [cF]; cases hb : b x <;> simp [h0, h1]
  · left
    funext x; cases hb : b x <;> simp [h0, h1]
  · right; left
    funext x; simp only [neg]; cases hb : b x <;> simp [h0, h1]
  · right; right; right
    funext x; simp only [neg, cF]; cases hb : b x <;> simp [h0, h1]

theorem Lit_unary {E : Fn → Prop} (hE : E cF) (u : Bool → Bool) {b : Fn} (hb : Lit E b) :
    Lit E (fun x => u (b x)) := by
  rcases unary_cases u b with h | h | h | h <;> rw [h]
  · exact hb
  · exact hb.neg
  · exact Or.inl hE
  · exact Or.inr (by rw [neg_neg]; exact hE)

def IsConst (a : Fn) : Prop := a = cF ∨ a = neg cF

/-- A gate with a constant argument has a value that is a literal of its other argument or a constant. -/
theorem Lit_val_of_const {E : Fn → Prop} (hE : E cF) {d : SGate} (ha : Lit E d.a) (hb : Lit E d.b)
    (hc : IsConst d.a ∨ IsConst d.b) : Lit E d.val := by
  rcases hc with (h | h) | (h | h)
  · have : d.val = fun x => (tab d.op false) (d.b x) := by funext x; simp [SGate.val, h, cF]
    rw [this]; exact Lit_unary hE _ hb
  · have : d.val = fun x => (tab d.op true) (d.b x) := by funext x; simp [SGate.val, h, cF, neg]
    rw [this]; exact Lit_unary hE _ hb
  · have : d.val = fun x => (fun p => tab d.op p false) (d.a x) := by funext x; simp [SGate.val, h, cF]
    rw [this]; exact Lit_unary hE (fun p => tab d.op p false) ha
  · have : d.val = fun x => (fun p => tab d.op p true) (d.a x) := by funext x; simp [SGate.val, h, cF, neg]
    rw [this]; exact Lit_unary hE (fun p => tab d.op p true) ha

/-! ## Fixing one input -/

/-- The assignment `x` with the value `c` put in at place `i`. -/
def ins (i : Nat) (c : Bool) (x : Asg) : Asg := fun j => if j < i then x j else if j = i then c else x (j - 1)

def rho (i : Nat) (c : Bool) (f : Fn) : Fn := fun x => f (ins i c x)

def rhoG (i : Nat) (c : Bool) (g : SGate) : SGate := ⟨g.op, rho i c g.a, rho i c g.b⟩

theorem rho_neg (i : Nat) (c : Bool) (f : Fn) : rho i c (neg f) = neg (rho i c f) := rfl

/-- What a chain on `m` inputs starts from: the constant false and the `m` inputs. -/
def Avail0 (m : Nat) (f : Fn) : Prop := f = cF ∨ ∃ i, i < m ∧ f = proj i

theorem rho_avail {n i : Nat} (c : Bool) (hi : i ≤ n) {f : Fn} (hf : Avail0 (n + 1) f) :
    Lit (Avail0 n) (rho i c f) := by
  rcases hf with rfl | ⟨k, hk, rfl⟩
  · exact Or.inl (Or.inl rfl)
  · rcases Nat.lt_trichotomy k i with h | h | h
    · refine Or.inl (Or.inr ⟨k, by omega, ?_⟩)
      funext x; simp [rho, proj, ins, h]
    · subst h
      cases c
      · refine Or.inl (Or.inl ?_); funext x; simp [rho, proj, ins, cF]
      · refine Or.inr (Or.inl ?_); funext x; simp [rho, proj, ins, cF, neg]
    · refine Or.inl (Or.inr ⟨k - 1, by omega, ?_⟩)
      funext x
      have h1 : ¬ k < i := by omega
      have h2 : ¬ k = i := by omega
      simp [rho, proj, ins, h1, h2]

theorem Lit_rho {A A' : Fn → Prop} {i : Nat} {c : Bool} (h : ∀ f, A f → Lit A' (rho i c f)) {f : Fn}
    (hf : Lit A f) : Lit A' (rho i c f) := by
  rcases hf with hf | hf
  · exact h f hf
  · have := (h _ hf).neg
    rw [rho_neg, neg_neg] at this
    exact this

theorem V_rho (i : Nat) (c : Bool) : ∀ (gs : List SGate) {A A' : Fn → Prop},
    (∀ f, A f → Lit A' (rho i c f)) → V A gs → V A' (gs.map (rhoG i c))
  | [], _, _, _, _ => trivial
  | g :: gs, A, A', h, hv => by
    refine ⟨Lit_rho h hv.1, Lit_rho h hv.2.1, V_rho i c gs ?_ hv.2.2⟩
    intro f hf
    rcases hf with hf | rfl
    · exact Lit_mono (fun _ h' => Or.inl (Or.inl h')) (h f hf)
    · exact Or.inl (Or.inr rfl)

theorem End_rho {i : Nat} {c : Bool} {A A' : Fn → Prop} (h : ∀ f, A f → Lit A' (rho i c f))
    {gs : List SGate} {f : Fn} (hf : End A gs f) : Lit (End A' (gs.map (rhoG i c))) (rho i c f) := by
  rcases hf with hf | ⟨k, hk, rfl⟩
  · exact Lit_mono (fun _ h' => Or.inl (Or.inl h')) (h f hf)
  · exact Or.inl (Or.inr ⟨rhoG i c k, List.mem_map.mpr ⟨k, hk, rfl⟩, rfl⟩)

/-! ## The function, and counting -/

/-- How many of the first `m` values of `x` are true. -/
def cnt (m : Nat) (x : Asg) : Nat := ((List.range m).map x).count true

/-- The goal's function on `m` inputs, as a function of an assignment. -/
def F (m r : Nat) : Fn := fun x => sym r ((List.range m).map x)

theorem F_eq (m r : Nat) (x : Asg) : F m r x = r.testBit (cnt m x) := rfl

theorem cnt_succ (m : Nat) (x : Asg) : cnt (m + 1) x = cnt m x + (x m).toNat := by
  unfold cnt
  rw [List.range_succ, List.map_append, List.count_append]
  cases h : x m <;> simp [h]

theorem cnt_congr {m : Nat} {x y : Asg} (h : ∀ j, j < m → x j = y j) : cnt m x = cnt m y := by
  unfold cnt
  congr 1
  apply List.map_congr_left
  intro j hj
  exact h j (List.mem_range.mp hj)

theorem cnt_ins : ∀ (n : Nat) {i : Nat} (c : Bool) (x : Asg), i ≤ n →
    cnt (n + 1) (ins i c x) = cnt n x + c.toNat
  | 0, i, c, x, hi => by
    have : i = 0 := by omega
    subst this
    cases c <;> simp [cnt_succ, cnt, ins]
  | n + 1, i, c, x, hi => by
    rw [cnt_succ]
    by_cases h : i ≤ n
    · have h1 : ¬ n + 1 < i := by omega
      have h2 : ¬ n + 1 = i := by omega
      have e : ins i c x (n + 1) = x n := by simp [ins, h1, h2]
      rw [cnt_ins n c x h, cnt_succ, e]; omega
    · have hi' : i = n + 1 := by omega
      subst hi'
      have e1 : cnt (n + 1) (ins (n + 1) c x) = cnt (n + 1) x := cnt_congr (fun j hj => by simp [ins, hj])
      have e2 : ins (n + 1) c x (n + 1) = c := by simp [ins]
      rw [e1, e2]

theorem rho_F {n i : Nat} (hi : i ≤ n) (r : Nat) (c : Bool) :
    rho i c (F (n + 1) r) = F n (r / 2 ^ c.toNat) := by
  funext x
  show F (n + 1) r (ins i c x) = _
  rw [F_eq, F_eq, cnt_ins n c x hi, Nat.testBit_div_two_pow]

/-- The assignment `x` with the value at place `i` changed to `v`. -/
def upd (x : Asg) (i : Nat) (v : Bool) : Asg := fun j => if j = i then v else x j

theorem cnt_upd : ∀ (m : Nat) (x : Asg) {i : Nat} (v : Bool), i < m →
    cnt m (upd x i v) + (x i).toNat = cnt m x + v.toNat
  | 0, _, _, _, h => by omega
  | m + 1, x, i, v, h => by
    rw [cnt_succ, cnt_succ]
    by_cases h' : i < m
    · have ih := cnt_upd m x v h'
      have hne : ¬ m = i := by omega
      have e : upd x i v m = x m := by simp [upd, hne]
      rw [e]; omega
    · have hi : i = m := by omega
      subst hi
      have e1 : cnt i (upd x i v) = cnt i x := cnt_congr (fun j hj => by
        have hne : ¬ j = i := by omega
        simp [upd, hne])
      have e2 : upd x i v i = v := by simp [upd]
      rw [e1, e2]; omega

def zero : Asg := fun _ => false

theorem cnt_zero (m : Nat) : cnt m zero = 0 := by
  unfold cnt
  rw [List.count_eq_zero]
  simp [zero]

/-- An input or its negation. -/
def lit (i : Nat) (σ : Bool) : Fn := fun x => (x i != σ)

theorem Lit_avail0_cases {m : Nat} {a : Fn} (h : Lit (Avail0 m) a) :
    IsConst a ∨ ∃ i σ, i < m ∧ a = lit i σ := by
  rcases h with (h | ⟨i, hi, h⟩) | (h | ⟨i, hi, h⟩)
  · exact Or.inl (Or.inl h)
  · exact Or.inr ⟨i, false, hi, by rw [h]; funext x; simp [lit, proj]⟩
  · exact Or.inl (Or.inr (by rw [← neg_neg a, h]))
  · exact Or.inr ⟨i, true, hi, by rw [← neg_neg a, h]; funext x; simp [lit, proj, neg]⟩

/-- A gate that reads one input twice has a value that needs no gate. -/
theorem Lit_val_same {m : Nat} {d : SGate} {i : Nat} {σ τ : Bool} (hi : i < m) (ha : d.a = lit i σ)
    (hb : d.b = lit i τ) : Lit (Avail0 m) d.val := by
  have : d.val = fun x => (fun p => tab d.op (p != σ) (p != τ)) (proj i x) := by
    funext x; simp [SGate.val, ha, hb, lit, proj]
  rw [this]
  exact Lit_unary (Or.inl rfl) (fun p => tab d.op (p != σ) (p != τ)) (Or.inl (Or.inr ⟨i, hi, rfl⟩))

def headOnes (k : Nat) : Asg := fun i => decide (i < k)

theorem cnt_headOnes (m k : Nat) : cnt m (headOnes k) = min m k := by
  induction m with
  | zero => simp [cnt]
  | succ m ih =>
    rw [cnt_succ, ih]
    by_cases h : m < k
    · simp [headOnes, h, Nat.min_eq_left (by omega : m ≤ k), Nat.min_eq_left (by omega : m + 1 ≤ k)]
    · simp [headOnes, h, Nat.min_eq_right (by omega : k ≤ m), Nat.min_eq_right (by omega : k ≤ m + 1)]

theorem word_eq {n v w : Nat} (h : ∀ k, k < n → v.testBit k = w.testBit k) :
    v % 2 ^ n = w % 2 ^ n := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < n
  · simp [Nat.testBit_mod_two_pow, hk, h k hk]
  · simp [Nat.testBit_mod_two_pow, hk]

theorem change_of_ne {n v : Nat} (h : v % 2 ^ n ≠ v / 2 % 2 ^ n) :
    ∃ k, k < n ∧ v.testBit k ≠ v.testBit (k + 1) := by
  classical
  by_cases hex : ∃ k, k < n ∧ v.testBit k ≠ v.testBit (k + 1)
  · exact hex
  · apply False.elim
    apply h
    apply word_eq
    intro k hk
    rw [Nat.testBit_div_two]
    by_cases he : v.testBit k = v.testBit (k + 1)
    · exact he
    · exact False.elim (hex ⟨k, hk, he⟩)

theorem change_lift {n v : Nat} (h : ∃ k, k < n ∧ v.testBit k ≠ v.testBit (k + 1)) :
    ∃ k, k < n + 1 ∧ v.testBit k ≠ v.testBit (k + 1) := by
  obtain ⟨k, hk, he⟩ := h
  exact ⟨k, by omega, he⟩

theorem F_not_lit {m r : Nat} (hm : 2 ≤ m)
    (hr : ∃ k, k < m ∧ r.testBit k ≠ r.testBit (k + 1)) : ¬ Lit (Avail0 m) (F m r) := by
  intro h
  obtain ⟨t, ht, hchange⟩ := hr
  have ep : ∀ k, k ≤ m → F m r (headOnes k) = r.testBit k := by
    intro k hk
    simp [F_eq, cnt_headOnes, Nat.min_eq_right hk]
  have c1 : ∀ k, k < m → cnt m (upd zero k true) = 1 := by
    intro k hk
    have := cnt_upd m zero true hk
    simp [cnt_zero, zero] at this
    exact this
  rcases Lit_avail0_cases h with (h | h) | ⟨k, σ, hk, h⟩
  · have h0 := congrFun h (headOnes t)
    have h1 := congrFun h (headOnes (t + 1))
    rw [ep t (by omega)] at h0
    rw [ep (t + 1) (by omega)] at h1
    exact hchange (h0.trans h1.symm)
  · have h0 := congrFun h (headOnes t)
    have h1 := congrFun h (headOnes (t + 1))
    rw [ep t (by omega)] at h0
    rw [ep (t + 1) (by omega)] at h1
    exact hchange (h0.trans h1.symm)
  · obtain ⟨j, hj, hjk⟩ : ∃ j, j < m ∧ j ≠ k := by
      by_cases h0 : k = 0
      · exact ⟨1, by omega, by omega⟩
      · exact ⟨0, by omega, by omega⟩
    have h1 := congrFun h (upd zero j true)
    have h2 := congrFun h (upd zero k true)
    have hkj : ¬ k = j := fun e => hjk e.symm
    simp [F_eq, c1 j hj, c1 k hk, lit, upd, zero, hkj] at h1 h2
    cases σ <;> simp_all

/-! ## The argument -/

/-- The gate reads input `i`, negated or not. -/
def Reads (i : Nat) (d : SGate) : Prop := (∃ σ, d.a = lit i σ) ∨ (∃ σ, d.b = lit i σ)

theorem rho_lit_self (i : Nat) (c σ : Bool) : IsConst (rho i c (lit i σ)) := by
  have e : rho i c (lit i σ) = fun _ => (c != σ) := by funext x; simp [rho, lit, ins]
  rw [e]
  cases c <;> cases σ
  · left; funext x; rfl
  · right; funext x; rfl
  · right; funext x; rfl
  · left; funext x; rfl

theorem const_of_reads {i : Nat} (c : Bool) {d : SGate} (h : Reads i d) :
    IsConst (rhoG i c d).a ∨ IsConst (rhoG i c d).b := by
  rcases h with ⟨σ, h⟩ | ⟨σ, h⟩
  · left; show IsConst (rho i c d.a); rw [h]; exact rho_lit_self i c σ
  · right; show IsConst (rho i c d.b); rw [h]; exact rho_lit_self i c σ

/-- Two gates read the same input: fix it, and both can go. -/
theorem caseA {n r : Nat} {i : Nat} (hi : i ≤ n) (c : Bool) {g1 d : SGate} {pre post : List SGate}
    (hv : V (Avail0 (n + 1)) (g1 :: (pre ++ d :: post))) (h1 : Reads i g1) (hd : Reads i d)
    (hF : Lit (End (Avail0 (n + 1)) (g1 :: (pre ++ d :: post))) (F (n + 1) r)) :
    ∃ gs', gs'.length + 2 ≤ (g1 :: (pre ++ d :: post)).length ∧ V (Avail0 n) gs' ∧
      Lit (End (Avail0 n) gs') (F n (r / 2 ^ c.toNat)) := by
  have h0 : ∀ f, Avail0 (n + 1) f → Lit (Avail0 n) (rho i c f) := fun f hf => rho_avail c hi hf
  have hv' := V_rho i c _ h0 hv
  have hF' := Lit_rho (fun f hf => End_rho h0 hf) hF
  rw [rho_F hi r c] at hF'
  rw [List.map_cons, List.map_append, List.map_cons] at hv' hF'
  -- the later gate
  have hv1 : V (Avail0 n) ((rhoG i c g1 :: pre.map (rhoG i c)) ++ rhoG i c d :: post.map (rhoG i c)) := hv'
  have args1 := V_args _ hv1
  have red1 : Lit (End (Avail0 n) (rhoG i c g1 :: pre.map (rhoG i c))) (rhoG i c d).val :=
    Lit_val_of_const (Or.inl (Or.inl rfl)) args1.1 args1.2 (const_of_reads c hd)
  have hv2 := V_delete _ hv1 red1
  have hF2 : Lit (End (Avail0 n) ((rhoG i c g1 :: pre.map (rhoG i c)) ++ post.map (rhoG i c))) _ :=
    Lit_mono (fun f hf => End_delete red1 hf) hF'
  -- the first gate
  have hv3 : V (Avail0 n) ([] ++ rhoG i c g1 :: (pre.map (rhoG i c) ++ post.map (rhoG i c))) := hv2
  have args2 := V_args [] hv3
  have red2 : Lit (End (Avail0 n) []) (rhoG i c g1).val :=
    Lit_val_of_const (Or.inl (Or.inl rfl)) args2.1 args2.2 (const_of_reads c h1)
  have hv4 := V_delete [] hv3 red2
  have hF4 : Lit (End (Avail0 n) ([] ++ (pre.map (rhoG i c) ++ post.map (rhoG i c)))) _ :=
    Lit_mono (fun f hf => End_delete (pre := []) red2 hf) hF2
  refine ⟨pre.map (rhoG i c) ++ post.map (rhoG i c), ?_, hv4, hF4⟩
  simp only [List.length_append, List.length_map, List.length_cons]
  omega

theorem proj_eq_lit (i : Nat) : proj i = lit i false := by funext x; simp [lit, proj]
theorem neg_proj_eq_lit (i : Nat) : neg (proj i) = lit i true := by funext x; simp [lit, proj, neg]

theorem arg_agree {i j : Nat} {x y : Asg} {A : Fn → Prop} {a : Fn}
    (hA : ∀ f, A f → f = proj i ∨ f = proj j ∨ f x = f y) (ha : Lit A a)
    (hi : ¬ ∃ σ, a = lit i σ) (hj : ¬ ∃ σ, a = lit j σ) : a x = a y := by
  rcases ha with ha | ha
  · rcases hA a ha with h | h | h
    · exact absurd ⟨false, h.trans (proj_eq_lit i)⟩ hi
    · exact absurd ⟨false, h.trans (proj_eq_lit j)⟩ hj
    · exact h
  · rcases hA _ ha with h | h | h
    · exact absurd ⟨true, by rw [← neg_neg a, h, neg_proj_eq_lit]⟩ hi
    · exact absurd ⟨true, by rw [← neg_neg a, h, neg_proj_eq_lit]⟩ hj
    · simp only [neg] at h
      cases hx : a x <;> cases hy : a y <;> simp_all

/-- Gates that read neither of two inputs take the same value on two assignments that differ only there,
    once everything they can read does. -/
theorem agree_tail (i j : Nat) (x y : Asg) : ∀ (gs : List SGate) (A : Fn → Prop),
    (∀ f, A f → f = proj i ∨ f = proj j ∨ f x = f y) → V A gs →
    (∀ d, d ∈ gs → ¬ Reads i d ∧ ¬ Reads j d) → ∀ d, d ∈ gs → d.val x = d.val y
  | [], _, _, _, _, d, hd => by cases hd
  | g :: gs, A, hA, hv, hR, d, hd => by
    have hg := hR g List.mem_cons_self
    have ea : g.a x = g.a y := arg_agree hA hv.1 (fun h => hg.1 (Or.inl h)) (fun h => hg.2 (Or.inl h))
    have eb : g.b x = g.b y := arg_agree hA hv.2.1 (fun h => hg.1 (Or.inr h)) (fun h => hg.2 (Or.inr h))
    have eg : g.val x = g.val y := by simp [SGate.val, ea, eb]
    rcases List.mem_cons.mp hd with rfl | hd
    · exact eg
    · refine agree_tail i j x y gs _ ?_ hv.2.2 (fun d hd => hR d (List.mem_cons_of_mem _ hd)) d hd
      intro f hf
      rcases hf with hf | rfl
      · exact hA f hf
      · exact Or.inr (Or.inr eg)

def base (i j : Nat) (x : Asg) : Asg :=
  if i < j then ins j false (ins i false x) else ins i false (ins j false x)

theorem base_properties {n i j : Nat} (hi : i < n + 2) (hj : j < n + 2) (hij : i ≠ j) (x : Asg) :
    cnt (n + 2) (base i j x) = cnt n x ∧ base i j x i = false ∧ base i j x j = false := by
  by_cases h : i < j
  · have hi' : i ≤ n := by omega
    have hj' : j ≤ n + 1 := by omega
    have hji : ¬ j < i := by omega
    simp only [base, if_pos h]
    constructor
    · rw [cnt_ins (n + 1) false (ins i false x) hj', cnt_ins n false x hi']
      simp
    · simp [ins, h, hji]
  · have hj' : j ≤ n := by omega
    have hi' : i ≤ n + 1 := by omega
    have hji : j < i := by omega
    simp only [base, if_neg h]
    constructor
    · rw [cnt_ins (n + 1) false (ins j false x) hi', cnt_ins n false x hj']
      simp
    · simp [ins, h, hji]

def pair (i j : Nat) (x : Asg) (α β : Bool) : Asg := upd (upd (base i j x) i α) j β

theorem cnt_pair {n i j : Nat} (hi : i < n + 2) (hj : j < n + 2) (hij : i ≠ j)
    (x : Asg) (α β : Bool) : cnt (n + 2) (pair i j x α β) = cnt n x + α.toNat + β.toNat := by
  obtain ⟨hcnt, hx, hy⟩ := base_properties hi hj hij x
  have e1 := cnt_upd (n + 2) (base i j x) α hi
  have e2 := cnt_upd (n + 2) (upd (base i j x) i α) β hj
  have hji : j ≠ i := Ne.symm hij
  simp only [hx, Bool.toNat_false, Nat.add_zero, hcnt] at e1
  have e : upd (base i j x) i α j = false := by simp [upd, hji, hy]
  rw [e, e1] at e2
  simpa [pair] using e2

theorem bit_div_four (v k : Nat) : (v / 4).testBit k = v.testBit (k + 2) := by
  simpa using (Nat.testBit_div_two_pow (n := 2) v k)

/-- Three distinct residual profiles cannot be encoded by the one-bit output of the first gate. -/
theorem caseB {n r : Nat} (hn : 2 ≤ n)
    (h01 : r % 2 ^ n ≠ r / 2 % 2 ^ n)
    (h12 : r / 2 % 2 ^ n ≠ r / 4 % 2 ^ n) (h02 : r % 2 ^ n ≠ r / 4 % 2 ^ n)
    {g1 : SGate} {tail : List SGate} {i j : Nat} {σ τ : Bool}
    (hi : i < n + 1) (hj : j < n + 1) (hij : i ≠ j) (ha : g1.a = lit i σ) (hb : g1.b = lit j τ)
    (hv : V (Avail0 (n + 1)) (g1 :: tail)) (hR : ∀ d, d ∈ tail → ¬ Reads i d ∧ ¬ Reads j d)
    (hF : Lit (End (Avail0 (n + 1)) (g1 :: tail)) (F (n + 1) r)) : False := by
  have hnot := F_not_lit (m := n + 1) (by omega) (change_lift (change_of_ne h01))
  have key : ∀ x y : Asg, (∀ k, k ≠ i → k ≠ j → x k = y k) → g1.val x = g1.val y → F (n + 1) r x = F (n + 1) r y := by
    intro x y hxy hg
    have hA : ∀ f, (Avail0 (n + 1) f ∨ f = g1.val) → f = proj i ∨ f = proj j ∨ f x = f y := by
      intro f hf
      rcases hf with (rfl | ⟨k, _, rfl⟩) | rfl
      · exact Or.inr (Or.inr rfl)
      · by_cases h1 : k = i
        · exact Or.inl (by rw [h1])
        · by_cases h2 : k = j
          · exact Or.inr (Or.inl (by rw [h2]))
          · exact Or.inr (Or.inr (hxy k h1 h2))
      · exact Or.inr (Or.inr hg)
    have tl := agree_tail i j x y tail _ hA hv.2.2 hR
    have all : ∀ k, k ∈ g1 :: tail → k.val x = k.val y := by
      intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact hg
      · exact tl k hk
    rcases hF with (h | ⟨k, hk, h⟩) | (h | ⟨k, hk, h⟩)
    · exact absurd (Or.inl h) hnot
    · rw [h]; exact all k hk
    · exact absurd (Or.inr h) hnot
    · have := all k hk
      rw [← h] at this
      simp only [neg] at this
      cases hx : F (n + 1) r x <;> cases hy : F (n + 1) r y <;> simp_all
  have hji : j ≠ i := Ne.symm hij
  have gv : ∀ x α β, g1.val (pair i j x α β) = tab g1.op (α != σ) (β != τ) := by
    intro x α β
    simp [SGate.val, ha, hb, lit, pair, upd, hij, hji]
  have off : ∀ x α β α' β' k, k ≠ i → k ≠ j → pair i j x α β k = pair i j x α' β' k := by
    intro x α β α' β' k h1 h2
    simp [pair, upd, h1, h2]
  have E : ∀ (α β α' β' : Bool) (k : Nat), k < n →
      tab g1.op (α != σ) (β != τ) = tab g1.op (α' != σ) (β' != τ) →
      r.testBit (k + α.toNat + β.toNat) = r.testBit (k + α'.toNat + β'.toNat) := by
    intro α β α' β' k hk he
    have e := key (pair i j (headOnes k) α β) (pair i j (headOnes k) α' β')
      (off (headOnes k) α β α' β') (by rw [gv, gv, he])
    have hdim : n - 1 + 2 = n + 1 := by omega
    have cp : ∀ a b, cnt (n + 1) (pair i j (headOnes k) a b) = k + a.toNat + b.toNat := by
      intro a b
      have cp := cnt_pair (n := n - 1) (by omega : i < n - 1 + 2) (by omega : j < n - 1 + 2) hij (headOnes k) a b
      simpa [hdim, cnt_headOnes, Nat.min_eq_right (by omega : k ≤ n - 1)] using cp
    simpa only [F_eq, cp] using e
  let p := tab g1.op (false != σ) (false != τ)
  let q := tab g1.op (true != σ) (false != τ)
  let t := tab g1.op (true != σ) (true != τ)
  have collide : p = q ∨ q = t ∨ p = t := by cases p <;> cases q <;> cases t <;> simp
  rcases collide with he | he | he
  · apply h01
    apply word_eq
    intro k hk
    rw [Nat.testBit_div_two]
    simpa using E false false true false k hk he
  · apply h12
    apply word_eq
    intro k hk
    rw [Nat.testBit_div_two, bit_div_four]
    simpa [Nat.add_assoc] using E true false true true k hk he
  · apply h02
    apply word_eq
    intro k hk
    rw [bit_div_four]
    simpa [Nat.add_assoc] using E false false true true k hk he

/-- The step, for chains by value. -/
theorem core {n r : Nat} (hn : 2 ≤ n) (h01 : r % 2 ^ n ≠ r / 2 % 2 ^ n)
    (h12 : r / 2 % 2 ^ n ≠ r / 4 % 2 ^ n) (h02 : r % 2 ^ n ≠ r / 4 % 2 ^ n) : ∀ (gs : List SGate), V (Avail0 (n + 1)) gs →
    Lit (End (Avail0 (n + 1)) gs) (F (n + 1) r) → ∀ c : Bool,
    ∃ gs', gs'.length + 2 ≤ gs.length ∧ V (Avail0 n) gs' ∧
      Lit (End (Avail0 n) gs') (F n (r / 2 ^ c.toNat))
  | [], _, hF, _ => by
    exfalso
    refine F_not_lit (m := n + 1) (by omega) (change_lift (change_of_ne h01)) ?_
    rcases hF with (h | ⟨k, hk, _⟩) | (h | ⟨k, hk, _⟩)
    · exact Or.inl h
    · cases hk
    · exact Or.inr h
    · cases hk
  | g1 :: tail, hv, hF, c => by
    -- when the first gate's value needs no gate, drop it and use the tail
    have drop : Lit (Avail0 (n + 1)) g1.val → ∃ gs', gs'.length + 2 ≤ (g1 :: tail).length ∧ V (Avail0 n) gs' ∧
        Lit (End (Avail0 n) gs') (F n (r / 2 ^ c.toNat)) := by
      intro hred
      have red : Lit (End (Avail0 (n + 1)) []) g1.val := Lit_mono (fun _ h => Or.inl (Or.inl h)) hred
      have hv0 : V (Avail0 (n + 1)) ([] ++ g1 :: tail) := hv
      have hv' := V_delete [] hv0 red
      have hF' : Lit (End (Avail0 (n + 1)) ([] ++ tail)) (F (n + 1) r) :=
        Lit_mono (fun f hf => End_delete (pre := []) red hf) hF
      obtain ⟨gs', hlen, hv'', hF''⟩ := core hn h01 h12 h02 tail hv' hF' c
      exact ⟨gs', by simp only [List.length_cons]; omega, hv'', hF''⟩
    rcases Lit_avail0_cases hv.1 with ha | ⟨i, σ, hi, ha⟩
    · exact drop (Lit_val_of_const (Or.inl rfl) hv.1 hv.2.1 (Or.inl ha))
    · rcases Lit_avail0_cases hv.2.1 with hb | ⟨j, τ, hj, hb⟩
      · exact drop (Lit_val_of_const (Or.inl rfl) hv.1 hv.2.1 (Or.inr hb))
      · by_cases hij : i = j
        · subst hij
          exact drop (Lit_val_same hi ha hb)
        · by_cases hRi : ∃ d, d ∈ tail ∧ Reads i d
          · obtain ⟨d, hd, hrd⟩ := hRi
            obtain ⟨pre, post, rfl⟩ := List.append_of_mem hd
            exact caseA (by omega) c hv (Or.inl ⟨σ, ha⟩) hrd hF
          · by_cases hRj : ∃ d, d ∈ tail ∧ Reads j d
            · obtain ⟨d, hd, hrd⟩ := hRj
              obtain ⟨pre, post, rfl⟩ := List.append_of_mem hd
              exact caseA (by omega) c hv (Or.inr ⟨τ, hb⟩) hrd hF
            · exfalso
              refine caseB hn h01 h12 h02 hi hj hij ha hb hv ?_ hF
              intro d hd
              exact ⟨fun h => hRi ⟨d, hd, h⟩, fun h => hRj ⟨d, hd, h⟩⟩

/-! ## Bridges to the goal's own model -/

/-- The first `m` values of an assignment, as the goal's input list. -/
def inp (m : Nat) (x : Asg) : List Bool := (List.range m).map x

theorem inp_length (m : Nat) (x : Asg) : (inp m x).length = m := by simp [inp]

theorem inp_getD (m : Nat) (x : Asg) (i : Nat) : (inp m x).getD i false = (decide (i < m) && x i) := by
  unfold inp
  by_cases h : i < m <;> simp [List.getD_eq_getElem?_getD, h]

theorem run_cons (g : Gate) (gs : List Gate) (x : List Bool) : run (g :: gs) x = run gs (x ++ [g.eval x]) := rfl

theorem run_snoc (pre : List Gate) (g : Gate) (x : List Bool) :
    run (pre ++ [g]) x = run pre x ++ [g.eval (run pre x)] := by
  simp [run, List.foldl_append]

theorem run_length : ∀ (gs : List Gate) (x : List Bool), (run gs x).length = x.length + gs.length
  | [], x => by simp [run]
  | g :: gs, x => by rw [run_cons, run_length gs]; simp; omega

theorem getD_snoc_ne {w : List Bool} {v : Bool} {i : Nat} (h : i ≠ w.length) :
    (w ++ [v]).getD i false = w.getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
  rcases Nat.lt_or_gt_of_ne h with h1 | h1
  · simp [h1]
  · have h2 : ¬ i < w.length := by omega
    have h3 : w[i]? = none := List.getElem?_eq_none (by omega)
    have e : i - w.length = (i - w.length - 1) + 1 := by omega
    rw [ite_cond_eq_false _ _ (eq_false h2), h3, e]
    simp

theorem getD_snoc_eq (w : List Bool) (v : Bool) : (w ++ [v]).getD w.length false = v := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append]

/-- The function a wire of the list circuit computes. -/
def wf (m : Nat) (pre : List Gate) (idx : Nat) : Fn := fun x => (run pre (inp m x)).getD idx false

/-- A gate of the list circuit, as a gate by value. -/
def sgOf (m : Nat) (pre : List Gate) (g : Gate) : SGate := ⟨g.op, wf m pre g.a, wf m pre g.b⟩

theorem wf_snoc_ne (m : Nat) (pre : List Gate) (g : Gate) {idx : Nat} (h : idx ≠ m + pre.length) :
    wf m (pre ++ [g]) idx = wf m pre idx := by
  funext x
  simp only [wf, run_snoc]
  exact getD_snoc_ne (by rw [run_length, inp_length]; exact h)

theorem wf_snoc_eq (m : Nat) (pre : List Gate) (g : Gate) :
    wf m (pre ++ [g]) (m + pre.length) = (sgOf m pre g).val := by
  funext x
  simp only [wf, run_snoc]
  have := getD_snoc_eq (run pre (inp m x)) (g.eval (run pre (inp m x)))
  rw [run_length, inp_length] at this
  rw [this]; rfl

def sem (m : Nat) : List Gate → List Gate → List SGate
  | _, [] => []
  | pre, g :: gl => sgOf m pre g :: sem m (pre ++ [g]) gl

theorem sem_length (m : Nat) : ∀ (gl pre : List Gate), (sem m pre gl).length = gl.length
  | [], _ => rfl
  | g :: gl, pre => by simp [sem, sem_length m gl]

def AvailOf (m : Nat) (pre : List Gate) (f : Fn) : Prop := ∃ idx, f = wf m pre idx

theorem availOf_snoc {m : Nat} {pre : List Gate} {g : Gate} {f : Fn} (h : AvailOf m (pre ++ [g]) f) :
    AvailOf m pre f ∨ f = (sgOf m pre g).val := by
  obtain ⟨idx, rfl⟩ := h
  by_cases e : idx = m + pre.length
  · right; rw [e]; exact wf_snoc_eq m pre g
  · left; exact ⟨idx, wf_snoc_ne m pre g e⟩

theorem V_sem (m : Nat) : ∀ (gl pre : List Gate), V (AvailOf m pre) (sem m pre gl)
  | [], _ => trivial
  | g :: gl, pre => by
    refine ⟨Or.inl ⟨g.a, rfl⟩, Or.inl ⟨g.b, rfl⟩, V_mono _ ?_ (V_sem m gl (pre ++ [g]))⟩
    intro f hf
    exact Or.inl (availOf_snoc hf)

theorem End_sem (m : Nat) : ∀ (gl pre : List Gate) (idx : Nat),
    End (AvailOf m pre) (sem m pre gl) (wf m (pre ++ gl) idx)
  | [], pre, idx => Or.inl ⟨idx, by simp⟩
  | g :: gl, pre, idx => by
    have ih := End_sem m gl (pre ++ [g]) idx
    rw [List.append_assoc, List.singleton_append] at ih
    rcases ih with h | ⟨k, hk, h⟩
    · rcases availOf_snoc h with h | h
      · exact Or.inl h
      · exact Or.inr ⟨sgOf m pre g, List.mem_cons_self, h⟩
    · exact Or.inr ⟨k, List.mem_cons_of_mem _ hk, h⟩

theorem availOf_nil {m : Nat} {f : Fn} (h : AvailOf m [] f) : Avail0 m f := by
  obtain ⟨idx, rfl⟩ := h
  by_cases hi : idx < m
  · right
    refine ⟨idx, hi, ?_⟩
    funext x
    show (inp m x).getD idx false = x idx
    rw [inp_getD]; simp [hi]
  · left
    funext x
    show (inp m x).getD idx false = false
    rw [inp_getD]; simp [hi]

/-- Every assignment agrees on its first `m` places with the bits of some number below `2 ^ m`. -/
theorem exists_code : ∀ (m : Nat) (x : Asg), ∃ k, k < 2 ^ m ∧ ∀ i, i < m → k.testBit i = x i
  | 0, _ => ⟨0, by simp, by intro i hi; omega⟩
  | m + 1, x => by
    obtain ⟨k, hk, hb⟩ := exists_code m x
    refine ⟨2 ^ m * (x m).toNat + k, ?_, ?_⟩
    · have h1 : (x m).toNat ≤ 1 := by cases x m <;> simp
      have h2 := Nat.mul_le_mul_left (2 ^ m) h1
      rw [Nat.pow_succ]
      omega
    · intro i hi
      rw [Nat.testBit_two_pow_mul_add _ hk]
      by_cases h : i < m
      · simp [h, hb i h]
      · have e : i = m := by omega
        subst e
        cases x i <;> simp

theorem bridge1 {m r S : Nat} (h : HasSize m (sym r) S) :
    ∃ gs, gs.length ≤ S ∧ V (Avail0 m) gs ∧ Lit (End (Avail0 m) gs) (F m r) := by
  obtain ⟨gl, out, hlen, hc⟩ := h
  refine ⟨sem m [] gl, by rw [sem_length]; exact hlen,
    V_mono _ (fun f hf => Or.inl (availOf_nil hf)) (V_sem m gl []), ?_⟩
  have hw : wf m gl out = F m r := by
    funext x
    obtain ⟨k, hk, hb⟩ := exists_code m x
    have e : bits m k = inp m x := by
      unfold bits inp
      apply List.map_congr_left
      intro i hi
      exact hb i (List.mem_range.mp hi)
    have := hc k hk
    rw [e] at this
    exact this
  have := End_sem m gl [] out
  rw [List.nil_append, hw] at this
  rcases this with h | ⟨k, hk, h⟩
  · exact Or.inl (Or.inl (availOf_nil h))
  · exact Or.inl (Or.inr ⟨k, hk, h⟩)

/-- Each available function sits on a wire of the list circuit built so far, or on a wire that will never exist. -/
def Inv (n T : Nat) (A : Fn → Prop) (pre : List Gate) : Prop :=
  ∀ f, A f → ∃ idx, (idx < n + pre.length ∨ n + T ≤ idx) ∧ ∀ x, (run pre (inp n x)).getD idx false = f x

theorem conv (n T : Nat) : ∀ (gs : List SGate) (A : Fn → Prop) (pre : List Gate),
    pre.length + gs.length ≤ T → V A gs → Inv n T A pre →
    ∃ gl : List Gate, gl.length = gs.length ∧ Inv n T (End A gs) (pre ++ gl)
  | [], A, pre, _, _, hI => by
    refine ⟨[], rfl, ?_⟩
    intro f hf
    rcases hf with hf | ⟨k, hk, _⟩
    · simpa using hI f hf
    · cases hk
  | g :: gs, A, pre, hT, hv, hI => by
    have hT' : pre.length + (gs.length + 1) ≤ T := by simpa using hT
    have arg : ∀ a, Lit A a → ∃ idx σ, (idx < n + pre.length ∨ n + T ≤ idx) ∧
        ∀ x, ((run pre (inp n x)).getD idx false != σ) = a x := by
      intro a ha
      rcases ha with ha | ha
      · obtain ⟨idx, h1, h2⟩ := hI a ha
        exact ⟨idx, false, h1, fun x => by rw [h2 x]; simp⟩
      · obtain ⟨idx, h1, h2⟩ := hI _ ha
        refine ⟨idx, true, h1, fun x => ?_⟩
        have := h2 x
        simp only [neg] at this
        rw [this]; cases a x <;> rfl
    obtain ⟨ia, σa, _, ha⟩ := arg g.a hv.1
    obtain ⟨ib, σb, _, hb⟩ := arg g.b hv.2.1
    have hG : ∀ x, (Gate.mk (mkOp (fun p q => tab g.op (p != σa) (q != σb))) ia ib).eval (run pre (inp n x)) = g.val x := by
      intro x
      show tab (mkOp fun p q => tab g.op (p != σa) (q != σb)) ((run pre (inp n x)).getD ia false)
        ((run pre (inp n x)).getD ib false) = tab g.op (g.a x) (g.b x)
      rw [tab_mkOp, ha x, hb x]
    have hI' : Inv n T (fun f => A f ∨ f = g.val)
        (pre ++ [Gate.mk (mkOp (fun p q => tab g.op (p != σa) (q != σb))) ia ib]) := by
      intro f hf
      rcases hf with hf | rfl
      · obtain ⟨idx, h1, h2⟩ := hI f hf
        refine ⟨idx, ?_, fun x => ?_⟩
        · rcases h1 with h1 | h1
          · left; simp only [List.length_append, List.length_singleton]; omega
          · right; exact h1
        · have hne : idx ≠ (run pre (inp n x)).length := by
            rw [run_length, inp_length]
            rcases h1 with h1 | h1 <;> omega
          rw [run_snoc, getD_snoc_ne hne, h2 x]
      · refine ⟨n + pre.length, by left; simp, fun x => ?_⟩
        rw [run_snoc]
        have := getD_snoc_eq (run pre (inp n x)) ((Gate.mk (mkOp (fun p q => tab g.op (p != σa) (q != σb))) ia ib).eval (run pre (inp n x)))
        rw [run_length, inp_length] at this
        rw [this, hG x]
    obtain ⟨gl, hl, hI''⟩ := conv n T gs _ (pre ++ [Gate.mk (mkOp (fun p q => tab g.op (p != σa) (q != σb))) ia ib])
      (by simp only [List.length_append, List.length_singleton]; omega) hv.2.2 hI'
    refine ⟨Gate.mk (mkOp (fun p q => tab g.op (p != σa) (q != σb))) ia ib :: gl, by simp [hl], ?_⟩
    intro f hf
    have := hI'' f (End_cons.mp hf)
    rwa [List.append_assoc, List.singleton_append] at this

/-- The same gate with its value negated. -/
def negG (k : SGate) : SGate := ⟨mkOp (fun p q => !tab k.op p q), k.a, k.b⟩

theorem negG_val (k : SGate) : (negG k).val = neg k.val := by
  funext x; simp [SGate.val, negG, tab_mkOp, neg]

theorem V_negG : ∀ (pre : List SGate) {A : Fn → Prop} {k : SGate} {post : List SGate},
    V A (pre ++ k :: post) → V A (pre ++ negG k :: post)
  | [], A, k, post, hv => by
    refine ⟨hv.1, hv.2.1, V_mono post ?_ hv.2.2⟩
    intro f hf
    rcases hf with hf | rfl
    · exact Or.inl (Or.inl hf)
    · exact Or.inr (Or.inr (negG_val k).symm)
  | g :: pre, A, k, post, hv => ⟨hv.1, hv.2.1, V_negG pre hv.2.2⟩

theorem bridge2 {n r : Nat} (hn : 2 ≤ n) (hr : ∃ k, k < n ∧ r.testBit k ≠ r.testBit (k + 1)) {gs : List SGate} (hv : V (Avail0 n) gs)
    (hF : Lit (End (Avail0 n) gs) (F n r)) : HasSize n (sym r) gs.length := by
  have pos : ∃ gs', gs'.length = gs.length ∧ V (Avail0 n) gs' ∧ ∃ k, k ∈ gs' ∧ F n r = k.val := by
    rcases hF with (h | ⟨k, hk, h⟩) | (h | ⟨k, hk, h⟩)
    · exact absurd (Or.inl h) (F_not_lit hn hr)
    · exact ⟨gs, rfl, hv, k, hk, h⟩
    · exact absurd (Or.inr h) (F_not_lit hn hr)
    · obtain ⟨pre, post, rfl⟩ := List.append_of_mem hk
      refine ⟨pre ++ negG k :: post, by simp, V_negG pre hv, negG k, by simp, ?_⟩
      rw [negG_val, ← h, neg_neg]
  obtain ⟨gs', hl, hv', k, hk, hkF⟩ := pos
  have I0 : Inv n gs'.length (Avail0 n) [] := by
    intro f hf
    rcases hf with rfl | ⟨i, hi, rfl⟩
    · refine ⟨n + gs'.length, Or.inr (Nat.le_refl _), fun x => ?_⟩
      have h : ¬ n + gs'.length < n := by omega
      show (inp n x).getD (n + gs'.length) false = false
      rw [inp_getD]; simp [h]
    · refine ⟨i, Or.inl (by simpa using hi), fun x => ?_⟩
      show (inp n x).getD i false = x i
      rw [inp_getD]; simp [hi]
  obtain ⟨gl, hgl, hI⟩ := conv n gs'.length gs' (Avail0 n) [] (by simp) hv' I0
  obtain ⟨idx, _, hidx⟩ := hI (F n r) (Or.inr ⟨k, hk, hkF⟩)
  refine ⟨gl, idx, by rw [hgl, hl]; exact Nat.le_refl _, ?_⟩
  intro c _
  have := hidx (fun i => c.testBit i)
  rw [List.nil_append] at this
  exact this

end Sym.L4C.StepProof

open Sym.L4C.StepProof in
theorem Sym.L4C.stepLemma : Sym.step.Statement := by
  intro n r s hn h01 h12 h02 h
  obtain ⟨gs, hlen, hv, hF⟩ := bridge1 h
  have C := core hn h01 h12 h02 gs hv hF
  constructor
  · obtain ⟨gs', hl, hv', hF'⟩ := C false
    obtain ⟨gl, out, hgl, hc⟩ := bridge2 hn (change_of_ne h01) hv' (by simpa using hF')
    refine ⟨gl, out, by omega, ?_⟩
    intro k hk
    rw [hc k hk]
    unfold sym ones
    rw [Nat.testBit_mod_two_pow]
    have hcount : (bits n k).count true ≤ n := by
      have := List.count_le_length (a := true) (l := bits n k)
      simpa [bits] using this
    simp [show (bits n k).count true < n + 1 by omega]
  · obtain ⟨gs', hl, hv', hF'⟩ := C true
    have h12' : r / 2 % 2 ^ n ≠ (r / 2) / 2 % 2 ^ n := by
      simpa [Nat.div_div_eq_div_mul] using h12
    obtain ⟨gl, out, hgl, hc⟩ := bridge2 hn (change_of_ne h12') hv' (by simpa using hF')
    exact ⟨gl, out, by omega, hc⟩

namespace Sym.L4C.Three

private abbrev W := BitVec 8
private def fill (b : Bool) : W := if b then 255 else 0
private theorem bitFill (b : Bool) (k : Nat) (hk : k<8) : (fill b).getLsbD k = b := by
  cases b
  · simp [fill]
  · change (BitVec.allOnes 8).getLsbD k = true
    rw [BitVec.getLsbD_allOnes];exact decide_eq_true hk

private def lut (o : Nat) (a b : W) : W :=
  ((~~~a &&& ~~~b) &&& fill (o.testBit 0)) ||| ((~~~a &&& b) &&& fill (o.testBit 1)) |||
  ((a &&& ~~~b) &&& fill (o.testBit 2)) ||| ((a &&& b) &&& fill (o.testBit 3))

private theorem bitLut (o : Nat) (a b : W) (k : Nat) (hk : k<8) :
    (lut o a b).getLsbD k = o.testBit (2*(a.getLsbD k).toNat+(b.getLsbD k).toNat) := by
  simp only [lut,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,bitFill _ _ hk,
    decide_eq_true hk,Bool.true_and]
  cases a.getLsbD k <;> cases b.getLsbD k <;> simp

private def mono (c t : W) := ((c &&& t)==0) || ((c &&& t)==c)
private theorem cell (c t : W) (v : Bool)
    (h : ∀ k, k<8 → c.getLsbD k=true → t.getLsbD k=v) : mono c t=true := by
  cases v with
  | false =>
    have q : c &&& t=0 := by
      apply BitVec.eq_of_getLsbD_eq;intro k hk
      cases e : c.getLsbD k <;> simp_all
    simp [mono,q]
  | true =>
    have q : c &&& t=c := by
      apply BitVec.eq_of_getLsbD_eq;intro k hk
      cases e : c.getLsbD k <;> simp_all
    simp [mono,q]

private def fits (a b t : W) :=
  mono (~~~a &&& ~~~b) t && mono (~~~a &&& b) t && mono (a &&& ~~~b) t && mono (a &&& b) t
private theorem fitsLut (o : Nat) (a b : W) : fits a b (lut o a b)=true := by
  simp only [fits,Bool.and_eq_true]
  refine ⟨⟨⟨cell _ _ (o.testBit 0) ?_,cell _ _ (o.testBit 1) ?_⟩,
    cell _ _ (o.testBit 2) ?_⟩,cell _ _ (o.testBit 3) ?_⟩ <;>
    intro k hk h <;> rw [bitLut o a b k hk] <;>
    simp only [BitVec.getLsbD_and,BitVec.getLsbD_not,decide_eq_true hk,Bool.true_and] at h <;>
    cases ha : a.getLsbD k <;> cases hb : b.getLsbD k <;> simp [ha,hb] at h <;> rfl

private def more (p : List W) : List W :=
  (p.flatMap fun a => p.flatMap fun b => (List.range 16).map fun o => lut o a b).eraseDups
private theorem allowed (p : List W) (a b : W) (ha : a∈p) (hb : b∈p) (o : Nat) :
    lut o a b ∈ more p := by
  have bit (i : Nat) (h : i<4) : (o%16).testBit i=o.testBit i := by
    change (o%2^4).testBit i=o.testBit i
    rw [Nat.testBit_mod_two_pow];simp [h]
  have same : lut (o%16) a b=lut o a b := by
    unfold lut
    rw [bit 0 (by decide),bit 1 (by decide),bit 2 (by decide),bit 3 (by decide)]
  unfold more
  rw [List.mem_eraseDups,List.mem_flatMap]
  refine ⟨a,ha,?_⟩
  rw [List.mem_flatMap]
  refine ⟨b,hb,?_⟩
  exact List.mem_map.mpr ⟨o%16,List.mem_range.mpr (Nat.mod_lt _ (by decide)),same⟩

private def safe (t : W) : Nat → List W → Bool
  | 0,p => !p.contains t
  | 1,p => !p.contains t && p.all (fun a => p.all (fun b => !fits a b t))
  | k+2,p => !p.contains t && (more p).all (fun z => safe t (k+1) (z::p))
private theorem notHere (t : W) (r : Nat) (p : List W) (h : safe t r p=true) : t∉p := by
  cases r with
  | zero => simpa [safe] using h
  | succ r => cases r <;> simp [safe] at h <;> exact h.1
private theorem next (t a b : W) (o r : Nat) (p : List W) (ha : a∈p) (hb : b∈p)
    (h : safe t (r+1) p=true) : safe t r (lut o a b :: p)=true := by
  cases r with
  | zero =>
    simp [safe] at h ⊢
    refine ⟨?_,h.1⟩
    intro e
    have key := h.2 a ha b hb
    subst t
    simp [fitsLut] at key
  | succ r =>
    simp only [safe,Bool.and_eq_true,List.all_eq_true] at h
    exact h.2 _ (allowed p a b ha hb o)

private def tabRun (gs : List Gate) (ws : List W) :=
  gs.foldl (fun w g => w ++ [lut g.op (w.getD g.a 0) (w.getD g.b 0)]) ws
private def row (ws : List W) (k : Nat) := ws.map (fun w => w.getLsbD k)
private theorem readRow (ws : List W) (k i : Nat) :
    (row ws k).getD i false = (ws.getD i 0).getLsbD k := by
  induction ws generalizing i with
  | nil => simp [row,List.getD_eq_getElem?_getD]
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => simpa [row,List.getD_eq_getElem?_getD] using ih i
private theorem rows (gs : List Gate) (ws : List W) (k : Nat) (hk : k<8) :
    row (tabRun gs ws) k = run gs (row ws k) := by
  induction gs generalizing ws with
  | nil => rfl
  | cons g gs ih =>
    simp only [tabRun,List.foldl_cons,run]
    change row (tabRun gs _) k = run gs (row ws k ++ [g.eval (row ws k)])
    rw [ih]
    congr 1
    simp only [row,List.map_append,List.map_cons,List.map_nil]
    change (ws.map (fun z => z.getLsbD k) ++ [(lut g.op (ws.getD g.a 0) (ws.getD g.b 0)).getLsbD k]) = _ 
    rw [bitLut _ _ _ _ hk,←readRow,←readRow]
    rfl

private theorem appended (ws p : List W) (z : W) (old : ∀ j,ws.getD j 0∈p) (j : Nat) :
    (ws++[z]).getD j 0∈z::p := by
  by_cases eq : j=ws.length
  · subst j;simp [List.getD_eq_getElem?_getD,List.getElem?_concat_length]
  · have h : (ws++[z]).getD j 0=ws.getD j 0 := by
      simp only [List.getD_eq_getElem?_getD]
      by_cases hl : j<ws.length
      · rw [List.getElem?_append_left hl]
      · rw [List.getElem?_eq_none (by simp;omega), List.getElem?_eq_none (by omega)]
    exact h ▸ List.mem_cons_of_mem _ (old j)

private theorem exclude (t : W) (r : Nat) (p ws : List W) (gs : List Gate) (o : Nat)
    (h : safe t r p=true) (incl : ∀ i,ws.getD i 0∈p) (sz : gs.length≤r) :
    (tabRun gs ws).getD o 0 ≠ t := by
  induction gs generalizing r p ws with
  | nil =>
    intro e
    exact notHere t r p h (e ▸ incl o)
  | cons g gs ih =>
    cases r with
    | zero => simp at sz
    | succ r =>
      exact ih r _ _ (next t _ _ g.op r p (incl g.a) (incl g.b) h)
        (appended ws p _ incl) (by simpa using sz)

private def start : List W := [170,204,240]
private def pool : List W := [0,170,204,240]
private theorem initial (i : Nat) : start.getD i 0∈pool := by
  cases i with
  | zero => decide
  | succ i =>
    cases i with
    | zero => decide
    | succ i =>
      cases i with
      | zero => decide
      | succ i => simp [start,pool,List.getD_eq_getElem?_getD]
private theorem inputRows : ∀ k, k<8 → row start k=bits 3 k := by decide
private theorem targetRows : ∀ k, k<8 → (104 : W).getLsbD k=sym 4 (bits 3 k) := by decide
private theorem m0 : safe 104 2 (0::pool)=true := by decide +kernel
private theorem m3 : safe 104 2 (3::pool)=true := by decide +kernel
private theorem m5 : safe 104 2 (5::pool)=true := by decide +kernel
private theorem m10 : safe 104 2 (10::pool)=true := by decide +kernel
private theorem m12 : safe 104 2 (12::pool)=true := by decide +kernel
private theorem m15 : safe 104 2 (15::pool)=true := by decide +kernel
private theorem m17 : safe 104 2 (17::pool)=true := by decide +kernel
private theorem m34 : safe 104 2 (34::pool)=true := by decide +kernel
private theorem m48 : safe 104 2 (48::pool)=true := by decide +kernel
private theorem m51 : safe 104 2 (51::pool)=true := by decide +kernel
private theorem m60 : safe 104 2 (60::pool)=true := by decide +kernel
private theorem m63 : safe 104 2 (63::pool)=true := by decide +kernel
private theorem m68 : safe 104 2 (68::pool)=true := by decide +kernel
private theorem m80 : safe 104 2 (80::pool)=true := by decide +kernel
private theorem m85 : safe 104 2 (85::pool)=true := by decide +kernel
private theorem m90 : safe 104 2 (90::pool)=true := by decide +kernel
private theorem m95 : safe 104 2 (95::pool)=true := by decide +kernel
private theorem m102 : safe 104 2 (102::pool)=true := by decide +kernel
private theorem m119 : safe 104 2 (119::pool)=true := by decide +kernel
private theorem m136 : safe 104 2 (136::pool)=true := by decide +kernel
private theorem m153 : safe 104 2 (153::pool)=true := by decide +kernel
private theorem m160 : safe 104 2 (160::pool)=true := by decide +kernel
private theorem m165 : safe 104 2 (165::pool)=true := by decide +kernel
private theorem m170 : safe 104 2 (170::pool)=true := by decide +kernel
private theorem m175 : safe 104 2 (175::pool)=true := by decide +kernel
private theorem m187 : safe 104 2 (187::pool)=true := by decide +kernel
private theorem m192 : safe 104 2 (192::pool)=true := by decide +kernel
private theorem m195 : safe 104 2 (195::pool)=true := by decide +kernel
private theorem m204 : safe 104 2 (204::pool)=true := by decide +kernel
private theorem m207 : safe 104 2 (207::pool)=true := by decide +kernel
private theorem m221 : safe 104 2 (221::pool)=true := by decide +kernel
private theorem m238 : safe 104 2 (238::pool)=true := by decide +kernel
private theorem m240 : safe 104 2 (240::pool)=true := by decide +kernel
private theorem m243 : safe 104 2 (243::pool)=true := by decide +kernel
private theorem m245 : safe 104 2 (245::pool)=true := by decide +kernel
private theorem m250 : safe 104 2 (250::pool)=true := by decide +kernel
private theorem m252 : safe 104 2 (252::pool)=true := by decide +kernel
private theorem m255 : safe 104 2 (255::pool)=true := by decide +kernel
private def firstLayer : List W := [0,3,5,10,12,15,17,34,48,51,60,63,68,80,85,90,95,102,119,136,153,160,165,170,175,187,192,195,204,207,221,238,240,243,245,250,252,255]
private theorem coverFirst : (more pool).all (fun x => firstLayer.contains x)=true := by decide +kernel
private theorem certifiedFirst : firstLayer.all (fun x => safe 104 2 (x::pool))=true := by
  simp only [firstLayer,List.all_cons,List.all_nil,m0,m3,m5,m10,m12,m15,m17,m34,m48,m51,m60,m63,m68,m80,m85,m90,m95,m102,m119,m136,m153,m160,m165,m170,m175,m187,m192,m195,m204,m207,m221,m238,m240,m243,m245,m250,m252,m255,Bool.true_and]
private theorem certificate : safe 104 3 pool=true := by
  change ((!pool.contains (104:W)) && (more pool).all (fun x => safe 104 2 (x::pool)))=true
  rw [Bool.and_eq_true]
  refine ⟨by decide, List.all_eq_true.mpr ?_⟩
  intro x hx
  have hy := List.all_eq_true.mp coverFirst x hx
  exact List.all_eq_true.mp certifiedFirst x (by simpa using hy)


theorem lower : ¬ HasSize 3 (sym 4) 3 := by
  rintro ⟨gs,o,sz,good⟩
  apply exclude 104 3 pool start gs o certificate initial sz
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [←readRow,rows _ _ _ hk,inputRows _ hk,good _ hk,targetRows _ hk]
end Sym.L4C.Three

theorem Sym.low_4_00101 : Sym.low_4_00101.Statement := by
  intro h
  exact Sym.L4C.Three.lower
    (Sym.L4C.stepLemma 3 20 3 (by decide) (by decide) (by decide) (by decide) h).1
