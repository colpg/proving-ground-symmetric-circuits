import Sym.Statements
open Circuits

/-!
A proof of `Sym.all_equal_low`: no circuit of `2n - 4` gates decides whether its `n ≥ 2` inputs are all equal.

The theorem is C. P. Schnorr's (Theoretical Computer Science 1 (1976), 289-295). The argument here was found
without that paper and may or may not be his.

The circuit is first read "by value": a gate stores the two functions it reads, not wire numbers, so a gate can be
taken out without renumbering. That way of reading a circuit follows the accepted proof of `Sym.step` in this goal,
by Excelsior. The text below is written from scratch.
-/

namespace all_equal_low

abbrev Asg := Nat → Bool
abbrev Fn := Asg → Bool

/-- The truth table read as a function. -/
def tab (op : Nat) (p q : Bool) : Bool := op.testBit (2 * p.toNat + q.toNat)

def cF : Fn := fun _ => false
def proj (i : Nat) : Fn := fun x => x i

/-- A gate that stores the functions it reads. -/
structure SG where
  op : Nat
  a : Fn
  b : Fn

def SG.val (g : SG) : Fn := fun x => tab g.op (g.a x) (g.b x)

/-- Every gate reads what is available: `A`, then also the values of earlier gates. -/
def Vd (A : Fn → Prop) : List SG → Prop
  | [] => True
  | g :: gs => A g.a ∧ A g.b ∧ Vd (fun f => A f ∨ f = g.val) gs

/-- What is available after the chain. -/
def End (A : Fn → Prop) (gs : List SG) (f : Fn) : Prop := A f ∨ ∃ g, g ∈ gs ∧ f = g.val

theorem Vd_mono : ∀ (gs : List SG) {A A' : Fn → Prop}, (∀ f, A f → A' f) → Vd A gs → Vd A' gs
  | [], _, _, _, _ => trivial
  | g :: gs, A, A', h, hv => by
    obtain ⟨ha, hb, hr⟩ := hv
    refine ⟨h _ ha, h _ hb, Vd_mono gs ?_ hr⟩
    intro f hf
    rcases hf with hf | hf
    · exact Or.inl (h f hf)
    · exact Or.inr hf

theorem End_cons {A : Fn → Prop} {g : SG} {gs : List SG} {f : Fn} :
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

/-! ## From the goal's own model -/

/-- The first `m` values of an assignment, as the goal's input list. -/
def inp (m : Nat) (x : Asg) : List Bool := (List.range m).map x

theorem inp_length (m : Nat) (x : Asg) : (inp m x).length = m := by simp [inp]

theorem inp_getD (m : Nat) (x : Asg) (i : Nat) : (inp m x).getD i false = (decide (i < m) && x i) := by
  unfold inp
  by_cases h : i < m <;> simp [List.getD_eq_getElem?_getD, h]

theorem run_snoc (pre : List Gate) (g : Gate) (x : List Bool) :
    run (pre ++ [g]) x = run pre x ++ [g.eval (run pre x)] := by
  simp [run, List.foldl_append]

theorem run_length : ∀ (gs : List Gate) (x : List Bool), (run gs x).length = x.length + gs.length
  | [], x => by simp [run]
  | g :: gs, x => by
    show (run gs (x ++ [g.eval x])).length = _
    rw [run_length gs]; simp; omega

theorem getD_snoc_ne {w : List Bool} {v : Bool} {i : Nat} (h : i ≠ w.length) :
    (w ++ [v]).getD i false = w.getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
  by_cases h1 : i < w.length
  · simp [h1]
  · have h3 : w[i]? = none := List.getElem?_eq_none (by omega)
    have h4 : [v][i - w.length]? = none := List.getElem?_eq_none (by simp; omega)
    simp [h1, h3, h4]

theorem getD_snoc_eq (w : List Bool) (v : Bool) : (w ++ [v]).getD w.length false = v := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append]

/-- The function a wire of the list circuit computes. -/
def wf (m : Nat) (pre : List Gate) (idx : Nat) : Fn := fun x => (run pre (inp m x)).getD idx false

/-- A gate of the list circuit, as a gate by value. -/
def sgOf (m : Nat) (pre : List Gate) (g : Gate) : SG := ⟨g.op, wf m pre g.a, wf m pre g.b⟩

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

def sem (m : Nat) : List Gate → List Gate → List SG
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

theorem Vd_sem (m : Nat) : ∀ (gl pre : List Gate), Vd (AvailOf m pre) (sem m pre gl)
  | [], _ => trivial
  | g :: gl, pre => by
    refine ⟨⟨g.a, rfl⟩, ⟨g.b, rfl⟩, Vd_mono _ ?_ (Vd_sem m gl (pre ++ [g]))⟩
    intro f hf
    exact availOf_snoc hf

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

/-- Available before any gate: the constant false and the inputs. -/
def Avail0 (m : Nat) (f : Fn) : Prop := f = cF ∨ ∃ i, i < m ∧ f = proj i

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

/-- A circuit of the goal's model that computes `f`, read by value. -/
theorem bridge {m S : Nat} {f : List Bool → Bool} (h : HasSize m f S) :
    ∃ gs, gs.length ≤ S ∧ Vd (Avail0 m) gs ∧ End (Avail0 m) gs (fun x => f (inp m x)) := by
  obtain ⟨gl, out, hlen, hc⟩ := h
  refine ⟨sem m [] gl, by rw [sem_length]; exact hlen, Vd_mono _ (fun f hf => availOf_nil hf) (Vd_sem m gl []), ?_⟩
  have hw : wf m gl out = (fun x => f (inp m x)) := by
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
  · exact Or.inl (availOf_nil h)
  · exact Or.inr ⟨k, hk, h⟩

/-! ## Poles, flat and faithful, and the five sorts of gate -/

def zero : Asg := fun _ => false
def one : Asg := fun _ => true

/-- A function is flat if it has the same value at the two constant assignments. -/
def Flat (f : Fn) : Prop := f zero = f one

instance decFlat (f : Fn) : Decidable (Flat f) := by unfold Flat; infer_instance

/-- A function, turned so that it is false at the all-false assignment. -/
def hat (f : Fn) : Fn := fun x => (f x != f zero)

/-- Reads two faithful functions and is flat. -/
def kA (g : SG) : Bool := decide (¬ Flat g.a ∧ ¬ Flat g.b ∧ Flat g.val)
/-- Reads two faithful functions and is faithful. -/
def kB (g : SG) : Bool := decide (¬ Flat g.a ∧ ¬ Flat g.b ∧ ¬ Flat g.val)
/-- Reads one faithful and one flat function and is faithful. -/
def kC (g : SG) : Bool := decide (¬ (Flat g.a ↔ Flat g.b) ∧ ¬ Flat g.val)
/-- Reads one faithful and one flat function and is flat. -/
def kD (g : SG) : Bool := decide (¬ (Flat g.a ↔ Flat g.b) ∧ Flat g.val)
/-- Reads two flat functions. -/
def kE (g : SG) : Bool := decide (Flat g.a ∧ Flat g.b)

theorem kinds_one (g : SG) : (kA g).toNat + (kB g).toNat + (kC g).toNat + (kD g).toNat + (kE g).toNat = 1 := by
  unfold kA kB kC kD kE
  by_cases ha : Flat g.a <;> by_cases hb : Flat g.b <;> by_cases hv : Flat g.val <;> simp [ha, hb, hv]

theorem length_kinds : ∀ gs : List SG,
    gs.length = gs.countP kA + gs.countP kB + gs.countP kC + gs.countP kD + gs.countP kE
  | [] => rfl
  | g :: gs => by
    have h := kinds_one g
    have ih := length_kinds gs
    simp only [List.length_cons, List.countP_cons]
    cases hA : kA g <;> cases hB : kB g <;> cases hC : kC g <;> cases hD : kD g <;> cases hE : kE g <;>
      simp [hA, hB, hC, hD, hE] at h ⊢ <;> omega

/-- A gate that reads two flat functions is flat. -/
theorem flat_of_flat {g : SG} (ha : Flat g.a) (hb : Flat g.b) : Flat g.val := by
  unfold Flat SG.val at *
  rw [ha, hb]

/-! Four facts about one table, each a finite check. `a0 a1` are the first argument's values at the two poles,
`b0 b1` the second's, and `az bz` the values at the assignment in hand. -/

theorem tA (T : Bool → Bool → Bool) (a0 a1 b0 b1 az bz : Bool) (ha : a0 ≠ a1) (hb : b0 ≠ b1)
    (hv : T a0 b0 = T a1 b1) (h : (az != a0) = (bz != b0)) : T az bz = T a0 b0 := by
  cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> cases az <;> cases bz <;> simp_all

theorem tB (T : Bool → Bool → Bool) (a0 a1 b0 b1 az bz : Bool) (ha : a0 ≠ a1) (hb : b0 ≠ b1)
    (hv : T a0 b0 ≠ T a1 b1) :
    (T az bz != T a0 b0) =
      (if (T a0 b1 != T a0 b0) && (T a1 b0 != T a0 b0) then ((az != a0) || (bz != b0))
       else if (T a0 b1 != T a0 b0) then (bz != b0)
       else if (T a1 b0 != T a0 b0) then (az != a0)
       else ((az != a0) && (bz != b0))) := by
  cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> cases az <;> cases bz <;> simp at ha hb ⊢ <;>
    (cases h00 : T false false <;> cases h01 : T false true <;> cases h10 : T true false <;>
      cases h11 : T true true <;> simp_all)

theorem tC (T : Bool → Bool → Bool) (a0 a1 b0 az : Bool) (ha : a0 ≠ a1)
    (hv : T a0 b0 ≠ T a1 b0) : (T az b0 != T a0 b0) = (az != a0) := by
  cases a0 <;> cases a1 <;> cases az <;> simp at ha ⊢ <;>
    (cases h0 : T false b0 <;> cases h1 : T true b0 <;> simp_all)

theorem tD (T : Bool → Bool → Bool) (a0 a1 b0 az : Bool) (ha : a0 ≠ a1)
    (hv : T a0 b0 = T a1 b0) : T az b0 = T a0 b0 := by
  cases a0 <;> cases a1 <;> cases az <;> simp_all

/-! ## Monotone circuits by value, and pairs -/

/-- A monotone gate: the AND or the OR of two functions. -/
structure MG where
  isAnd : Bool
  a : Fn
  b : Fn

def MG.val (m : MG) : Fn := fun x => if m.isAnd then (m.a x && m.b x) else (m.a x || m.b x)

def MV (A : Fn → Prop) : List MG → Prop
  | [] => True
  | m :: ms => A m.a ∧ A m.b ∧ MV (fun f => A f ∨ f = m.val) ms

def MEnd (A : Fn → Prop) (ms : List MG) (f : Fn) : Prop := A f ∨ ∃ m, m ∈ ms ∧ f = m.val

/-- One of the first `n` variables. -/
def Var (n : Nat) (f : Fn) : Prop := ∃ i, i < n ∧ f = proj i

theorem MV_mono : ∀ (ms : List MG) {A A' : Fn → Prop}, (∀ f, A f → A' f) → MV A ms → MV A' ms
  | [], _, _, _, _ => trivial
  | m :: ms, A, A', h, hv => by
    obtain ⟨ha, hb, hr⟩ := hv
    refine ⟨h _ ha, h _ hb, MV_mono ms ?_ hr⟩
    intro f hf
    rcases hf with hf | hf
    · exact Or.inl (h f hf)
    · exact Or.inr hf

theorem MEnd_cons {A : Fn → Prop} {m : MG} {ms : List MG} {f : Fn} :
    MEnd A (m :: ms) f ↔ MEnd (fun f => A f ∨ f = m.val) ms f := by
  unfold MEnd
  constructor
  · rintro (h | ⟨k, hk, rfl⟩)
    · exact Or.inl (Or.inl h)
    · rcases List.mem_cons.mp hk with rfl | hk
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr ⟨k, hk, rfl⟩
  · rintro ((h | h) | ⟨k, hk, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨m, List.mem_cons_self, h⟩
    · exact Or.inr ⟨k, List.mem_cons_of_mem _ hk, rfl⟩

/-- A gate may be put at the end if what it reads is available there. -/
theorem MV_snoc : ∀ (ms : List MG) {A : Fn → Prop} (m : MG), MV A ms → MEnd A ms m.a → MEnd A ms m.b →
    MV A (ms ++ [m])
  | [], A, m, _, ha, hb => by
    refine ⟨?_, ?_, trivial⟩
    · rcases ha with h | ⟨k, hk, _⟩
      · exact h
      · cases hk
    · rcases hb with h | ⟨k, hk, _⟩
      · exact h
      · cases hk
  | k :: ms, A, m, hv, ha, hb => by
    exact ⟨hv.1, hv.2.1, MV_snoc ms m hv.2.2 (MEnd_cons.mp ha) (MEnd_cons.mp hb)⟩

theorem MEnd_snoc {A : Fn → Prop} {ms : List MG} {m : MG} {f : Fn} (h : MEnd A ms f) : MEnd A (ms ++ [m]) f := by
  rcases h with h | ⟨k, hk, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨k, List.mem_append_left _ hk, rfl⟩

theorem MEnd_last {A : Fn → Prop} {ms : List MG} {m : MG} : MEnd A (ms ++ [m]) m.val :=
  Or.inr ⟨m, by simp, rfl⟩

/-- No pair separates the assignment. -/
def NS (prs : List (Fn × Fn)) (z : Asg) : Prop := ∀ pq, pq ∈ prs → pq.1 z = pq.2 z

/-! ## Lemma 1: the skeleton, and the pairs that cover -/

/-- What is kept true while the chain is read. `ms` is the skeleton so far and `prs` the pairs so far.
Where no pair separates, a flat function has its value at the poles, and a faithful one, turned, is its skeleton. -/
structure Inv (n : Nat) (A : Fn → Prop) (ms : List MG) (prs : List (Fn × Fn)) : Prop where
  flat : ∀ f, A f → Flat f → ∀ z, NS prs z → f z = f zero
  faith : ∀ f, A f → ¬ Flat f → ∃ m, MEnd (Var n) ms m ∧ ∀ z, NS prs z → hat f z = m z
  mv : MV (Var n) ms
  pr : ∀ pq, pq ∈ prs → MEnd (Var n) ms pq.1 ∧ MEnd (Var n) ms pq.2

theorem Inv_weaken {n : Nat} {A A' : Fn → Prop} {ms : List MG} {prs : List (Fn × Fn)}
    (h : ∀ f, A' f → A f) (I : Inv n A ms prs) : Inv n A' ms prs :=
  ⟨fun f hf => I.flat f (h f hf), fun f hf => I.faith f (h f hf), I.mv, I.pr⟩

theorem faithful_one {f : Fn} (h : ¬ Flat f) : f one = !f zero := by
  unfold Flat at h
  cases h0 : f zero <;> cases h1 : f one <;> simp_all

/-- One gate more. -/
theorem Inv_step {n : Nat} {A : Fn → Prop} {ms : List MG} {prs : List (Fn × Fn)} (g : SG)
    (I : Inv n A ms prs) (ha : A g.a) (hb : A g.b) :
    ∃ ms' prs', Inv n (fun f => A f ∨ f = g.val) ms' prs' ∧
      prs'.length = prs.length + (kA g).toNat ∧ ms'.length ≤ ms.length + (kB g).toNat := by
  by_cases fa : Flat g.a <;> by_cases fb : Flat g.b
  · -- two flat arguments
    have fv : Flat g.val := flat_of_flat fa fb
    refine ⟨ms, prs, ⟨?_, ?_, I.mv, I.pr⟩, by simp [kA, fa], by simp⟩
    · rintro f (hf | rfl) hflat z hz
      · exact I.flat f hf hflat z hz
      · show tab g.op (g.a z) (g.b z) = tab g.op (g.a zero) (g.b zero)
        rw [I.flat _ ha fa z hz, I.flat _ hb fb z hz]
    · rintro f (hf | rfl) hfaith
      · exact I.faith f hf hfaith
      · exact absurd fv hfaith
  · -- the first flat, the second faithful
    refine ⟨ms, prs, ⟨?_, ?_, I.mv, I.pr⟩, by simp [kA, fa], by simp⟩
    · rintro f (hf | rfl) hflat z hz
      · exact I.flat f hf hflat z hz
      · show tab g.op (g.a z) (g.b z) = tab g.op (g.a zero) (g.b zero)
        rw [I.flat _ ha fa z hz]
        have hv : tab g.op (g.a zero) (g.b zero) = tab g.op (g.a one) (g.b one) := hflat
        rw [← fa] at hv
        exact tD (fun q p => tab g.op p q) (g.b zero) (g.b one) (g.a zero) (g.b z) fb hv
    · rintro f (hf | rfl) hfaith
      · exact I.faith f hf hfaith
      · obtain ⟨m, hm, hmz⟩ := I.faith _ hb fb
        refine ⟨m, hm, fun z hz => ?_⟩
        rw [← hmz z hz]
        show (tab g.op (g.a z) (g.b z) != tab g.op (g.a zero) (g.b zero)) = (g.b z != g.b zero)
        rw [I.flat _ ha fa z hz]
        have hv : ¬ tab g.op (g.a zero) (g.b zero) = tab g.op (g.a one) (g.b one) := hfaith
        rw [← fa] at hv
        exact tC (fun q p => tab g.op p q) (g.b zero) (g.b one) (g.a zero) (g.b z) fb hv
  · -- the first faithful, the second flat
    refine ⟨ms, prs, ⟨?_, ?_, I.mv, I.pr⟩, by simp [kA, fb], by simp⟩
    · rintro f (hf | rfl) hflat z hz
      · exact I.flat f hf hflat z hz
      · show tab g.op (g.a z) (g.b z) = tab g.op (g.a zero) (g.b zero)
        rw [I.flat _ hb fb z hz]
        have hv : tab g.op (g.a zero) (g.b zero) = tab g.op (g.a one) (g.b one) := hflat
        rw [← fb] at hv
        exact tD (tab g.op) (g.a zero) (g.a one) (g.b zero) (g.a z) fa hv
    · rintro f (hf | rfl) hfaith
      · exact I.faith f hf hfaith
      · obtain ⟨m, hm, hmz⟩ := I.faith _ ha fa
        refine ⟨m, hm, fun z hz => ?_⟩
        rw [← hmz z hz]
        show (tab g.op (g.a z) (g.b z) != tab g.op (g.a zero) (g.b zero)) = (g.a z != g.a zero)
        rw [I.flat _ hb fb z hz]
        have hv : ¬ tab g.op (g.a zero) (g.b zero) = tab g.op (g.a one) (g.b one) := hfaith
        rw [← fb] at hv
        exact tC (tab g.op) (g.a zero) (g.a one) (g.b zero) (g.a z) fa hv
  · -- two faithful arguments
    obtain ⟨ma, hma, hmaz⟩ := I.faith _ ha fa
    obtain ⟨mb, hmb, hmbz⟩ := I.faith _ hb fb
    by_cases fv : Flat g.val
    · -- sort a: a new pair
      refine ⟨ms, (ma, mb) :: prs, ⟨?_, ?_, I.mv, ?_⟩, by simp [kA, fa, fb, fv], by simp⟩
      · rintro f (hf | rfl) hflat z hz
        · exact I.flat f hf hflat z (fun pq hpq => hz pq (List.mem_cons_of_mem _ hpq))
        · have hz' : NS prs z := fun pq hpq => hz pq (List.mem_cons_of_mem _ hpq)
          have e : ma z = mb z := hz (ma, mb) List.mem_cons_self
          have h1 := hmaz z hz'
          have h2 := hmbz z hz'
          exact tA (tab g.op) (g.a zero) (g.a one) (g.b zero) (g.b one) (g.a z) (g.b z) fa fb fv
            (by show hat g.a z = hat g.b z; rw [h1, h2, e])
      · rintro f (hf | rfl) hfaith
        · obtain ⟨m, hm, hmz⟩ := I.faith f hf hfaith
          exact ⟨m, hm, fun z hz => hmz z (fun pq hpq => hz pq (List.mem_cons_of_mem _ hpq))⟩
        · exact absurd fv hfaith
      · intro pq hpq
        rcases List.mem_cons.mp hpq with rfl | hpq
        · exact ⟨hma, hmb⟩
        · exact I.pr pq hpq
    · -- sort b: the skeleton grows by at most one gate
      have key := fun z => tB (tab g.op) (g.a zero) (g.a one) (g.b zero) (g.b one) (g.a z) (g.b z) fa fb fv
      have hkA : (kA g).toNat = 0 := by simp [kA, fv]
      have hkB : (kB g).toNat = 1 := by simp [kB, fa, fb, fv]
      by_cases hx : (tab g.op (g.a zero) (g.b one) != tab g.op (g.a zero) (g.b zero)) = true <;>
        by_cases hy : (tab g.op (g.a one) (g.b zero) != tab g.op (g.a zero) (g.b zero)) = true
      · -- OR
        refine ⟨ms ++ [⟨false, ma, mb⟩], prs, ⟨?_, ?_, MV_snoc ms _ I.mv hma hmb, ?_⟩, by rw [hkA]; rfl, by rw [hkB]; simp⟩
        · rintro f (hf | rfl) hflat z hz
          · exact I.flat f hf hflat z hz
          · exact absurd hflat fv
        · rintro f (hf | rfl) hfaith
          · obtain ⟨m, hm, hmz⟩ := I.faith f hf hfaith
            exact ⟨m, MEnd_snoc hm, hmz⟩
          · refine ⟨_, MEnd_last, fun z hz => ?_⟩
            have k := key z
            rw [hx, hy] at k
            show (tab g.op (g.a z) (g.b z) != tab g.op (g.a zero) (g.b zero)) = (ma z || mb z)
            rw [k, ← hmaz z hz, ← hmbz z hz]; rfl
        · intro pq hpq
          exact ⟨MEnd_snoc (I.pr pq hpq).1, MEnd_snoc (I.pr pq hpq).2⟩
      · -- a copy of the second argument
        refine ⟨ms, prs, ⟨?_, ?_, I.mv, I.pr⟩, by rw [hkA]; rfl, by simp⟩
        · rintro f (hf | rfl) hflat z hz
          · exact I.flat f hf hflat z hz
          · exact absurd hflat fv
        · rintro f (hf | rfl) hfaith
          · exact I.faith f hf hfaith
          · refine ⟨mb, hmb, fun z hz => ?_⟩
            have k := key z
            rw [hx] at k
            simp only [Bool.not_eq_true] at hy
            rw [hy] at k
            show (tab g.op (g.a z) (g.b z) != tab g.op (g.a zero) (g.b zero)) = mb z
            rw [k, ← hmbz z hz]; rfl
      · -- a copy of the first argument
        refine ⟨ms, prs, ⟨?_, ?_, I.mv, I.pr⟩, by rw [hkA]; rfl, by simp⟩
        · rintro f (hf | rfl) hflat z hz
          · exact I.flat f hf hflat z hz
          · exact absurd hflat fv
        · rintro f (hf | rfl) hfaith
          · exact I.faith f hf hfaith
          · refine ⟨ma, hma, fun z hz => ?_⟩
            have k := key z
            simp only [Bool.not_eq_true] at hx
            rw [hx, hy] at k
            show (tab g.op (g.a z) (g.b z) != tab g.op (g.a zero) (g.b zero)) = ma z
            rw [k, ← hmaz z hz]; rfl
      · -- AND
        refine ⟨ms ++ [⟨true, ma, mb⟩], prs, ⟨?_, ?_, MV_snoc ms _ I.mv hma hmb, ?_⟩, by rw [hkA]; rfl, by rw [hkB]; simp⟩
        · rintro f (hf | rfl) hflat z hz
          · exact I.flat f hf hflat z hz
          · exact absurd hflat fv
        · rintro f (hf | rfl) hfaith
          · obtain ⟨m, hm, hmz⟩ := I.faith f hf hfaith
            exact ⟨m, MEnd_snoc hm, hmz⟩
          · refine ⟨_, MEnd_last, fun z hz => ?_⟩
            have k := key z
            simp only [Bool.not_eq_true] at hx hy
            rw [hx, hy] at k
            show (tab g.op (g.a z) (g.b z) != tab g.op (g.a zero) (g.b zero)) = (ma z && mb z)
            rw [k, ← hmaz z hz, ← hmbz z hz]; rfl
        · intro pq hpq
          exact ⟨MEnd_snoc (I.pr pq hpq).1, MEnd_snoc (I.pr pq hpq).2⟩

/-- The whole chain. -/
theorem Inv_chain {n : Nat} : ∀ (gs : List SG) {A : Fn → Prop} {ms : List MG} {prs : List (Fn × Fn)},
    Vd A gs → Inv n A ms prs →
    ∃ ms' prs', Inv n (End A gs) ms' prs' ∧
      prs'.length = prs.length + gs.countP kA ∧ ms'.length ≤ ms.length + gs.countP kB
  | [], A, ms, prs, _, I => by
    refine ⟨ms, prs, Inv_weaken ?_ I, by simp, by simp⟩
    rintro f (h | ⟨k, hk, _⟩)
    · exact h
    · cases hk
  | g :: gs, A, ms, prs, hv, I => by
    obtain ⟨ms1, prs1, I1, hp1, hm1⟩ := Inv_step g I hv.1 hv.2.1
    obtain ⟨ms2, prs2, I2, hp2, hm2⟩ := Inv_chain gs hv.2.2 I1
    refine ⟨ms2, prs2, Inv_weaken (fun f hf => End_cons.mp hf) I2, ?_, ?_⟩
    · rw [hp2, hp1, List.countP_cons]; cases kA g <;> simp <;> omega
    · rw [List.countP_cons]; cases hk : kB g <;> simp [hk] at hm1 ⊢ <;> omega

/-! ## Lemma 3: the count for monotone circuits

Counting is done on lists of functions, with equality of functions decided classically. -/

theorem proj_inj {i j : Nat} (h : proj i = proj j) : i = j := by
  have := congrFun h (fun k => decide (k = i))
  simp [proj] at this
  exact this.symm

open Classical in
/-- How many entries of the list are `v`. -/
noncomputable def cnt (v : Fn) : List Fn → Nat
  | [] => 0
  | f :: l => (if f = v then 1 else 0) + cnt v l

open Classical in
/-- The list without the entries that are `v`. -/
noncomputable def rem (v : Fn) : List Fn → List Fn
  | [] => []
  | f :: l => if f = v then rem v l else f :: rem v l

theorem rem_length (v : Fn) : ∀ l : List Fn, (rem v l).length + cnt v l = l.length
  | [] => rfl
  | f :: l => by
    have ih := rem_length v l
    by_cases h : f = v <;> simp [rem, cnt, h] <;> omega

theorem mem_rem {v f : Fn} : ∀ {l : List Fn}, f ∈ rem v l ↔ f ∈ l ∧ f ≠ v
  | [] => by simp [rem]
  | g :: l => by
    have ih := @mem_rem v f l
    by_cases h : g = v
    · simp only [rem, h, if_true, List.mem_cons]
      constructor
      · intro hf; exact ⟨Or.inr (ih.mp hf).1, (ih.mp hf).2⟩
      · rintro ⟨hf | hf, hne⟩
        · exact absurd hf hne
        · exact ih.mpr ⟨hf, hne⟩
    · simp only [rem, h, if_false, List.mem_cons]
      constructor
      · rintro (hf | hf)
        · exact ⟨Or.inl hf, fun e => h (hf ▸ e)⟩
        · exact ⟨Or.inr (ih.mp hf).1, (ih.mp hf).2⟩
      · rintro ⟨hf | hf, hne⟩
        · exact Or.inl hf
        · exact Or.inr (ih.mpr ⟨hf, hne⟩)

theorem cnt_rem_ne {v w : Fn} (h : w ≠ v) : ∀ l : List Fn, cnt w (rem v l) = cnt w l
  | [] => rfl
  | g :: l => by
    have ih := cnt_rem_ne h l
    by_cases hg : g = v
    · have hne : ¬ g = w := fun e => h (e.symm.trans hg)
      simp [rem, cnt, hg, ih]
      intro e; exact absurd e.symm h
    · simp [rem, cnt, hg, ih]

theorem cnt_pos {v : Fn} : ∀ {l : List Fn}, v ∈ l → 1 ≤ cnt v l
  | [], h => by cases h
  | g :: l, h => by
    by_cases hg : g = v
    · simp [cnt, hg]
    · have : v ∈ l := by
        rcases List.mem_cons.mp h with e | e
        · exact absurd e.symm hg
        · exact e
      have := cnt_pos this
      simp [cnt, hg]; omega

theorem cnt_zero {v : Fn} {l : List Fn} (h : cnt v l = 0) : ∀ f, f ∈ l → f ≠ v := by
  intro f hf e
  have := cnt_pos (e ▸ hf)
  omega

theorem cnt_append (v : Fn) : ∀ l1 l2 : List Fn, cnt v (l1 ++ l2) = cnt v l1 + cnt v l2
  | [], _ => by simp [cnt]
  | g :: l1, l2 => by
    have ih := cnt_append v l1 l2
    simp only [List.cons_append, cnt, ih]; omega

theorem count_vals : ∀ (vals slots : List Fn), vals.Nodup → (∀ v, v ∈ vals → v ∈ slots) →
    vals.length ≤ slots.length
  | [], _, _, _ => Nat.zero_le _
  | v :: vs, slots, hn, hm => by
    have hnd := List.nodup_cons.mp hn
    have h1 := rem_length v slots
    have h2 := cnt_pos (hm v List.mem_cons_self)
    have ih := count_vals vs (rem v slots) hnd.2
      (fun w hw => mem_rem.mpr ⟨hm w (List.mem_cons_of_mem _ hw), fun e => hnd.1 (e ▸ hw)⟩)
    simp only [List.length_cons]; omega

/-- Each variable of `S` fills two slots or more, and each value fills one or more: so many slots there are. -/
theorem count_slots : ∀ (S : List Nat) (vals slots : List Fn), S.Nodup → vals.Nodup →
    (∀ i, i ∈ S → 2 ≤ cnt (proj i) slots) → (∀ v, v ∈ vals → v ∈ slots ∧ ∀ i, i ∈ S → v ≠ proj i) →
    2 * S.length + vals.length ≤ slots.length
  | [], vals, slots, _, hv, _, hm => by
    have := count_vals vals slots hv (fun v h => (hm v h).1)
    simpa using this
  | i :: S, vals, slots, hS, hv, h2, hm => by
    have hnd := List.nodup_cons.mp hS
    have h1 := rem_length (proj i) slots
    have h3 := h2 i List.mem_cons_self
    have ih := count_slots S vals (rem (proj i) slots) hnd.2 hv
      (fun j hj => by
        have hne : proj j ≠ proj i := fun e => hnd.1 (proj_inj e ▸ hj)
        rw [cnt_rem_ne hne]; exact h2 j (List.mem_cons_of_mem _ hj))
      (fun v hvm => ⟨mem_rem.mpr ⟨(hm v hvm).1, (hm v hvm).2 i List.mem_cons_self⟩,
        fun j hj => (hm v hvm).2 j (List.mem_cons_of_mem _ hj)⟩)
    simp only [List.length_cons]; omega

/-- The two slots of each pair. -/
def slotsP : List (Fn × Fn) → List Fn
  | [] => []
  | pq :: r => pq.1 :: pq.2 :: slotsP r

/-- The two slots of each gate. -/
def slotsM : List MG → List Fn
  | [] => []
  | m :: r => m.a :: m.b :: slotsM r

theorem slotsP_length : ∀ prs : List (Fn × Fn), (slotsP prs).length = 2 * prs.length
  | [] => rfl
  | _ :: r => by simp [slotsP, slotsP_length r]; omega

theorem slotsM_length : ∀ ms : List MG, (slotsM ms).length = 2 * ms.length
  | [] => rfl
  | _ :: r => by simp [slotsM, slotsM_length r]; omega

theorem mem_slotsP : ∀ {prs : List (Fn × Fn)} {pq : Fn × Fn}, pq ∈ prs → pq.1 ∈ slotsP prs ∧ pq.2 ∈ slotsP prs
  | [], _, h => by cases h
  | r :: prs, pq, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp [slotsP]
    · have := mem_slotsP h
      simp [slotsP, this]

theorem mem_slotsM : ∀ {ms : List MG} {m : MG}, m ∈ ms → m.a ∈ slotsM ms ∧ m.b ∈ slotsM ms
  | [], _, h => by cases h
  | r :: ms, m, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp [slotsM]
    · have := mem_slotsM h
      simp [slotsM, this]

/-- With the variable alone true, the gate is false once what it reads besides the variable is false. -/
def H0 (v : Fn) (m : MG) : Prop := (m.a ≠ v ∧ m.b ≠ v) ∨ (m.isAnd = true ∧ (m.a ≠ v ∨ m.b ≠ v))
/-- With the variable alone false, the gate is true once what it reads besides the variable is true. -/
def H1 (v : Fn) (m : MG) : Prop := (m.a ≠ v ∧ m.b ≠ v) ∨ (m.isAnd = false ∧ (m.a ≠ v ∨ m.b ≠ v))

theorem slotsM_zero {v : Fn} {ms : List MG} (h : cnt v (slotsM ms) = 0) : ∀ m, m ∈ ms → m.a ≠ v ∧ m.b ≠ v :=
  fun _ hm => ⟨cnt_zero h _ (mem_slotsM hm).1, cnt_zero h _ (mem_slotsM hm).2⟩

theorem slotsP_zero {v : Fn} {prs : List (Fn × Fn)} (h : cnt v (slotsP prs) = 0) :
    ∀ pq, pq ∈ prs → pq.1 ≠ v ∧ pq.2 ≠ v :=
  fun _ hm => ⟨cnt_zero h _ (mem_slotsP hm).1, cnt_zero h _ (mem_slotsP hm).2⟩

theorem slotsM_one {v : Fn} : ∀ {ms : List MG}, cnt v (slotsM ms) = 1 →
    (∀ m, m ∈ ms → H0 v m) ∨ (∀ m, m ∈ ms → H1 v m)
  | [], h => by simp [slotsM, cnt] at h
  | m :: ms, h => by
    simp only [slotsM, cnt] at h
    by_cases ha : m.a = v <;> by_cases hb : m.b = v
    · simp [ha, hb] at h
    · simp [ha, hb] at h
      have hz := slotsM_zero (show cnt v (slotsM ms) = 0 by omega)
      cases hand : m.isAnd
      · right
        intro k hk
        rcases List.mem_cons.mp hk with rfl | hk
        · exact Or.inr ⟨hand, Or.inr hb⟩
        · exact Or.inl (hz k hk)
      · left
        intro k hk
        rcases List.mem_cons.mp hk with rfl | hk
        · exact Or.inr ⟨hand, Or.inr hb⟩
        · exact Or.inl (hz k hk)
    · simp [ha, hb] at h
      have hz := slotsM_zero (show cnt v (slotsM ms) = 0 by omega)
      cases hand : m.isAnd
      · right
        intro k hk
        rcases List.mem_cons.mp hk with rfl | hk
        · exact Or.inr ⟨hand, Or.inl ha⟩
        · exact Or.inl (hz k hk)
      · left
        intro k hk
        rcases List.mem_cons.mp hk with rfl | hk
        · exact Or.inr ⟨hand, Or.inl ha⟩
        · exact Or.inl (hz k hk)
    · simp [ha, hb] at h
      rcases slotsM_one h with ih | ih
      · left
        intro k hk
        rcases List.mem_cons.mp hk with rfl | hk
        · exact Or.inl ⟨ha, hb⟩
        · exact ih k hk
      · right
        intro k hk
        rcases List.mem_cons.mp hk with rfl | hk
        · exact Or.inl ⟨ha, hb⟩
        · exact ih k hk

theorem slotsP_one {v : Fn} : ∀ {prs : List (Fn × Fn)}, cnt v (slotsP prs) = 1 →
    ∃ p1 pq p2, prs = p1 ++ pq :: p2 ∧ ((pq.1 = v ∧ pq.2 ≠ v) ∨ (pq.2 = v ∧ pq.1 ≠ v)) ∧
      ∀ r, r ∈ p1 ++ p2 → r.1 ≠ v ∧ r.2 ≠ v
  | [], h => by simp [slotsP, cnt] at h
  | pq :: prs, h => by
    simp only [slotsP, cnt] at h
    by_cases ha : pq.1 = v <;> by_cases hb : pq.2 = v
    · simp [ha, hb] at h
    · simp [ha, hb] at h
      exact ⟨[], pq, prs, rfl, Or.inl ⟨ha, hb⟩, by simpa using slotsP_zero (show cnt v (slotsP prs) = 0 by omega)⟩
    · simp [ha, hb] at h
      exact ⟨[], pq, prs, rfl, Or.inr ⟨hb, ha⟩, by simpa using slotsP_zero (show cnt v (slotsP prs) = 0 by omega)⟩
    · simp [ha, hb] at h
      obtain ⟨p1, r, p2, e, hr, hall⟩ := slotsP_one h
      refine ⟨pq :: p1, r, p2, by rw [e]; rfl, hr, ?_⟩
      intro x hx
      rcases List.mem_cons.mp (by simpa using hx : x ∈ pq :: (p1 ++ p2)) with rfl | hx
      · exact ⟨ha, hb⟩
      · exact hall x hx

/-- The variable alone true. -/
def eAt (i : Nat) : Asg := fun k => decide (k = i)
/-- The variable alone false. -/
def nAt (i : Nat) : Asg := fun k => decide (k ≠ i)

theorem lowAll (i : Nat) : ∀ (ms : List MG) (A : Fn → Prop), MV A ms → (∀ m, m ∈ ms → H0 (proj i) m) →
    (∀ f, A f → f ≠ proj i → f (eAt i) = false) → ∀ f, MEnd A ms f → f ≠ proj i → f (eAt i) = false
  | [], A, _, _, hA, f, hf, hne => by
    rcases hf with hf | ⟨k, hk, _⟩
    · exact hA f hf hne
    · cases hk
  | m :: ms, A, hv, hH, hA, f, hf, hne => by
    refine lowAll i ms _ hv.2.2 (fun k hk => hH k (List.mem_cons_of_mem _ hk)) ?_ f (MEnd_cons.mp hf) hne
    rintro g (hg | rfl) hgne
    · exact hA g hg hgne
    · show (if m.isAnd then (m.a (eAt i) && m.b (eAt i)) else (m.a (eAt i) || m.b (eAt i))) = false
      rcases hH m List.mem_cons_self with ⟨h1, h2⟩ | ⟨hand, h1 | h1⟩
      · rw [hA _ hv.1 h1, hA _ hv.2.1 h2]; simp
      · rw [hand, hA _ hv.1 h1]; simp
      · rw [hand, hA _ hv.2.1 h1]; simp

theorem highAll (i : Nat) : ∀ (ms : List MG) (A : Fn → Prop), MV A ms → (∀ m, m ∈ ms → H1 (proj i) m) →
    (∀ f, A f → f ≠ proj i → f (nAt i) = true) → ∀ f, MEnd A ms f → f ≠ proj i → f (nAt i) = true
  | [], A, _, _, hA, f, hf, hne => by
    rcases hf with hf | ⟨k, hk, _⟩
    · exact hA f hf hne
    · cases hk
  | m :: ms, A, hv, hH, hA, f, hf, hne => by
    refine highAll i ms _ hv.2.2 (fun k hk => hH k (List.mem_cons_of_mem _ hk)) ?_ f (MEnd_cons.mp hf) hne
    rintro g (hg | rfl) hgne
    · exact hA g hg hgne
    · show (if m.isAnd then (m.a (nAt i) && m.b (nAt i)) else (m.a (nAt i) || m.b (nAt i))) = true
      rcases hH m List.mem_cons_self with ⟨h1, h2⟩ | ⟨hand, h1 | h1⟩
      · rw [hA _ hv.1 h1, hA _ hv.2.1 h2]; simp
      · rw [hand, hA _ hv.1 h1]; simp
      · rw [hand, hA _ hv.2.1 h1]; simp

/-- Two assignments on which everything available but `v` agrees: then so does every gate that does not read `v`. -/
theorem indep (v : Fn) (z z' : Asg) : ∀ (ms : List MG) (A : Fn → Prop), MV A ms →
    (∀ m, m ∈ ms → m.a ≠ v ∧ m.b ≠ v) → (∀ f, A f → f ≠ v → f z' = f z) →
    ∀ f, MEnd A ms f → f ≠ v → f z' = f z
  | [], A, _, _, hA, f, hf, hne => by
    rcases hf with hf | ⟨k, hk, _⟩
    · exact hA f hf hne
    · cases hk
  | m :: ms, A, hv, hH, hA, f, hf, hne => by
    refine indep v z z' ms _ hv.2.2 (fun k hk => hH k (List.mem_cons_of_mem _ hk)) ?_ f (MEnd_cons.mp hf) hne
    rintro g (hg | rfl) hgne
    · exact hA g hg hgne
    · show (if m.isAnd then (m.a z' && m.b z') else (m.a z' || m.b z')) =
        (if m.isAnd then (m.a z && m.b z) else (m.a z || m.b z))
      rw [hA _ hv.1 (hH m List.mem_cons_self).1, hA _ hv.2.1 (hH m List.mem_cons_self).2]

/-! Taking a gate out of a monotone circuit. -/

theorem MEnd_append_left {A : Fn → Prop} {pre post : List MG} {f : Fn} (h : MEnd A pre f) : MEnd A (pre ++ post) f := by
  rcases h with h | ⟨k, hk, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨k, List.mem_append_left _ hk, rfl⟩

/-- A gate whose value was available before it can be taken out. -/
theorem MV_delete : ∀ (pre : List MG) {A : Fn → Prop} {d : MG} {post : List MG},
    MV A (pre ++ d :: post) → MEnd A pre d.val → MV A (pre ++ post)
  | [], A, d, post, hv, hd => by
    have hd' : A d.val := by
      rcases hd with h | ⟨k, hk, _⟩
      · exact h
      · cases hk
    refine MV_mono post ?_ hv.2.2
    rintro f (hf | rfl)
    · exact hf
    · exact hd'
  | g :: pre, A, d, post, hv, hd => ⟨hv.1, hv.2.1, MV_delete pre hv.2.2 (MEnd_cons.mp hd)⟩

theorem MEnd_delete {A : Fn → Prop} {pre post : List MG} {d : MG} {f : Fn}
    (hd : MEnd A pre d.val) (hf : MEnd A (pre ++ d :: post) f) : MEnd A (pre ++ post) f := by
  rcases hf with h | ⟨k, hk, rfl⟩
  · exact Or.inl h
  · rcases List.mem_append.mp hk with hk | hk
    · exact Or.inr ⟨k, List.mem_append_left _ hk, rfl⟩
    · rcases List.mem_cons.mp hk with rfl | hk
      · exact MEnd_append_left hd
      · exact Or.inr ⟨k, List.mem_append_right _ hk, rfl⟩

theorem MV_drop (v : Fn) : ∀ (post : List MG) {A : Fn → Prop}, MV (fun f => A f ∨ f = v) post →
    (∀ h, h ∈ post → h.a ≠ v ∧ h.b ≠ v) → MV A post
  | [], _, _, _ => trivial
  | h :: post, A, hv, hu => by
    have h1 := hu h List.mem_cons_self
    refine ⟨hv.1.resolve_right h1.1, hv.2.1.resolve_right h1.2, ?_⟩
    refine MV_drop v post (MV_mono post ?_ hv.2.2) (fun k hk => hu k (List.mem_cons_of_mem _ hk))
    rintro f ((hf | hf) | hf)
    · exact Or.inl (Or.inl hf)
    · exact Or.inr hf
    · exact Or.inl (Or.inr hf)

/-- A gate that no later gate reads can be taken out. -/
theorem MV_unread : ∀ (pre : List MG) {A : Fn → Prop} {d : MG} {post : List MG},
    MV A (pre ++ d :: post) → (∀ h, h ∈ post → h.a ≠ d.val ∧ h.b ≠ d.val) → MV A (pre ++ post)
  | [], _, d, post, hv, hu => MV_drop d.val post hv.2.2 hu
  | g :: pre, _, _, _, hv, hu => ⟨hv.1, hv.2.1, MV_unread pre hv.2.2 hu⟩

theorem MEnd_unread {A : Fn → Prop} {pre post : List MG} {d : MG} {f : Fn}
    (hne : f ≠ d.val) (hf : MEnd A (pre ++ d :: post) f) : MEnd A (pre ++ post) f := by
  rcases hf with h | ⟨k, hk, rfl⟩
  · exact Or.inl h
  · rcases List.mem_append.mp hk with hk | hk
    · exact Or.inr ⟨k, List.mem_append_left _ hk, rfl⟩
    · rcases List.mem_cons.mp hk with rfl | hk
      · exact absurd rfl hne
      · exact Or.inr ⟨k, List.mem_append_right _ hk, rfl⟩

/-- Values that are each new when they are made are all different. -/
theorem vals_nodup : ∀ (ms : List MG),
    (∀ pre m post, ms = pre ++ m :: post → ∀ k, k ∈ pre → m.val ≠ k.val) → (ms.map MG.val).Nodup
  | [], _ => List.nodup_nil
  | m0 :: ms, h => by
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, vals_nodup ms (fun pre m post e k hk => h (m0 :: pre) m post (by rw [e]; rfl) k (List.mem_cons_of_mem _ hk))⟩
    intro hmem
    obtain ⟨m', hm', e⟩ := List.mem_map.mp hmem
    obtain ⟨r1, r2, er⟩ := List.append_of_mem hm'
    exact h (m0 :: r1) m' r2 (by rw [er]; rfl) m0 List.mem_cons_self e

theorem var_low {n i : Nat} : ∀ f, Var n f → f ≠ proj i → f (eAt i) = false := by
  rintro f ⟨j, _, rfl⟩ hne
  have : j ≠ i := fun e => hne (e ▸ rfl)
  simp [proj, eAt, this]

theorem var_high {n i : Nat} : ∀ f, Var n f → f ≠ proj i → f (nAt i) = true := by
  rintro f ⟨j, _, rfl⟩ hne
  have : j ≠ i := fun e => hne (e ▸ rfl)
  simp [proj, nAt, this]

/-- The assignment takes both values on `S`. -/
def NonConst (S : List Nat) (z : Asg) : Prop := ∃ i, i ∈ S ∧ ∃ j, j ∈ S ∧ z i = true ∧ z j = false

theorem other_mem {S : List Nat} (hS : S.Nodup) (h2 : 2 ≤ S.length) (i : Nat) : ∃ j, j ∈ S ∧ j ≠ i := by
  match S, hS, h2 with
  | a :: b :: _, hS, _ =>
    by_cases h : a = i
    · refine ⟨b, by simp, fun e => ?_⟩
      have := (List.nodup_cons.mp hS).1
      exact this (by rw [h, ← e]; simp)
    · exact ⟨a, by simp, h⟩

/-- **Lemma 3.** If the pairs separate every assignment that is not constant on `S`, then `2|S| - 2 ≤ 2a + b`. -/
theorem claimM (n : Nat) : ∀ (k : Nat) (ms : List MG) (prs : List (Fn × Fn)) (S : List Nat),
    prs.length + ms.length ≤ k → MV (Var n) ms →
    (∀ pq, pq ∈ prs → MEnd (Var n) ms pq.1 ∧ MEnd (Var n) ms pq.2) →
    S.Nodup → (∀ i, i ∈ S → i < n) → 2 ≤ S.length →
    (∀ z, NonConst S z → ∃ pq, pq ∈ prs ∧ pq.1 z ≠ pq.2 z) →
    2 * S.length ≤ 2 * prs.length + ms.length + 2
  | k, ms, prs, S, hk, hv, hp, hS, hSn, h2, hsep => by
    -- a gate whose value was there already
    by_cases hdup : ∃ pre m post, ms = pre ++ m :: post ∧ MEnd (Var n) pre m.val
    · obtain ⟨pre, m, post, rfl, hm⟩ := hdup
      match k, hk with
      | 0, hk => simp at hk
      | k + 1, hk =>
        have := claimM n k (pre ++ post) prs S (by simp at hk ⊢; omega) (MV_delete pre hv hm)
          (fun pq hpq => ⟨MEnd_delete hm (hp pq hpq).1, MEnd_delete hm (hp pq hpq).2⟩) hS hSn h2 hsep
        simp at this ⊢; omega
    -- a gate that nothing reads
    by_cases hun : ∃ pre m post, ms = pre ++ m :: post ∧ (∀ h, h ∈ post → h.a ≠ m.val ∧ h.b ≠ m.val) ∧
        (∀ pq, pq ∈ prs → pq.1 ≠ m.val ∧ pq.2 ≠ m.val)
    · obtain ⟨pre, m, post, rfl, hu, hpu⟩ := hun
      match k, hk with
      | 0, hk => simp at hk
      | k + 1, hk =>
        have := claimM n k (pre ++ post) prs S (by simp at hk ⊢; omega) (MV_unread pre hv hu)
          (fun pq hpq => ⟨MEnd_unread (hpu pq hpq).1 (hp pq hpq).1, MEnd_unread (hpu pq hpq).2 (hp pq hpq).2⟩)
          hS hSn h2 hsep
        simp at this ⊢; omega
    -- every variable of S fills two slots
    by_cases hall : ∀ i, i ∈ S → 2 ≤ cnt (proj i) (slotsP prs ++ slotsM ms)
    · have hnd : (ms.map MG.val).Nodup := vals_nodup ms (fun pre m post e q hq e2 =>
        hdup ⟨pre, m, post, e, Or.inr ⟨q, hq, e2⟩⟩)
      have := count_slots S (ms.map MG.val) (slotsP prs ++ slotsM ms) hS hnd hall (by
        intro v hvm
        obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hvm
        obtain ⟨pre, post, e⟩ := List.append_of_mem hm
        constructor
        · apply Classical.byContradiction
          intro hnot
          refine hun ⟨pre, m, post, e, fun h hh => ?_, fun pq hpq => ?_⟩
          · have hh' : h ∈ ms := by rw [e]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hh)
            exact ⟨fun e2 => hnot (List.mem_append_right _ (e2 ▸ (mem_slotsM hh').1)),
              fun e2 => hnot (List.mem_append_right _ (e2 ▸ (mem_slotsM hh').2))⟩
          · exact ⟨fun e2 => hnot (List.mem_append_left _ (e2 ▸ (mem_slotsP hpq).1)),
              fun e2 => hnot (List.mem_append_left _ (e2 ▸ (mem_slotsP hpq).2))⟩
        · intro i hi e2
          exact hdup ⟨pre, m, post, e, Or.inl ⟨i, hSn i hi, e2⟩⟩)
      rw [List.length_append, slotsP_length, slotsM_length, List.length_map] at this
      omega
    -- some variable of S fills at most one slot
    · have ⟨i, hi, hlt⟩ : ∃ i, i ∈ S ∧ cnt (proj i) (slotsP prs ++ slotsM ms) < 2 := by
        apply Classical.byContradiction
        intro hnot
        exact hall (fun i hi => Nat.le_of_not_lt (fun hlt => hnot ⟨i, hi, hlt⟩))
      rw [cnt_append] at hlt
      obtain ⟨j, hj, hji⟩ := other_mem hS h2 i
      have nc_e : NonConst S (eAt i) := ⟨i, hi, j, hj, by simp [eAt], by simp [eAt, hji]⟩
      have nc_n : NonConst S (nAt i) := ⟨j, hj, i, hi, by simp [nAt, hji], by simp [nAt]⟩
      by_cases hcP : cnt (proj i) (slotsP prs) = 0
      · -- no pair holds the variable
        have hpz := slotsP_zero hcP
        have hgood : (∀ m, m ∈ ms → H0 (proj i) m) ∨ (∀ m, m ∈ ms → H1 (proj i) m) := by
          by_cases hcM : cnt (proj i) (slotsM ms) = 0
          · exact Or.inl (fun m hm => Or.inl (slotsM_zero hcM m hm))
          · exact slotsM_one (by omega)
        rcases hgood with hg | hg
        · obtain ⟨pq, hpq, hne⟩ := hsep _ nc_e
          have l := lowAll i ms _ hv hg var_low
          rw [l _ (hp pq hpq).1 (hpz pq hpq).1, l _ (hp pq hpq).2 (hpz pq hpq).2] at hne
          exact absurd rfl hne
        · obtain ⟨pq, hpq, hne⟩ := hsep _ nc_n
          have l := highAll i ms _ hv hg var_high
          rw [l _ (hp pq hpq).1 (hpz pq hpq).1, l _ (hp pq hpq).2 (hpz pq hpq).2] at hne
          exact absurd rfl hne
      · -- one pair holds the variable, and nothing else does
        have hcM : cnt (proj i) (slotsM ms) = 0 := by omega
        have hmz := slotsM_zero hcM
        obtain ⟨p1, pq, p2, rfl, hpq, hrest⟩ := slotsP_one (show cnt (proj i) (slotsP prs) = 1 by omega)
        by_cases hlen : S.length = 2
        · simp; omega
        · match k, hk with
          | 0, hk => simp at hk
          | k + 1, hk =>
            have ind : ∀ z z' : Asg, (∀ t, t ≠ i → z' t = z t) → ∀ f, MEnd (Var n) ms f → f ≠ proj i → f z' = f z := by
              intro z z' hzz
              refine indep (proj i) z z' ms _ hv hmz ?_
              rintro f ⟨t, _, rfl⟩ hne
              exact hzz t (fun e => hne (e ▸ rfl))
            have hmem : ∀ r, r ∈ p1 ++ p2 → r ∈ p1 ++ pq :: p2 := by
              intro r hr
              rcases List.mem_append.mp hr with h | h
              · exact List.mem_append_left _ h
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
            have hSe : ∀ t, t ∈ S.erase i → t ∈ S ∧ t ≠ i := fun t ht =>
              ⟨List.mem_of_mem_erase ht, fun e => (List.Nodup.mem_erase_iff hS).mp ht |>.1 e⟩
            have := claimM n k ms (p1 ++ p2) (S.erase i) (by simp at hk ⊢; omega) hv
              (fun r hr => hp r (hmem r hr)) (hS.erase i) (fun t ht => hSn t (hSe t ht).1)
              (by rw [List.length_erase_of_mem hi]; omega)
              (by
                rintro z ⟨t1, ht1, t2, ht2, hz1, hz2⟩
                -- the other wire of the pair, and the assignment that gives its value to the variable
                have key : ∀ Q : Fn, MEnd (Var n) ms Q → Q ≠ proj i →
                    ∃ r, r ∈ p1 ++ pq :: p2 ∧ r.1 (fun t => if t = i then Q z else z t) ≠ r.2 (fun t => if t = i then Q z else z t) := by
                  intro Q _ _
                  refine hsep _ ⟨t1, (hSe t1 ht1).1, t2, (hSe t2 ht2).1, ?_, ?_⟩
                  · simp [(hSe t1 ht1).2, hz1]
                  · simp [(hSe t2 ht2).2, hz2]
                have fin : ∀ Q : Fn, MEnd (Var n) ms Q → Q ≠ proj i →
                    ((pq.1 = proj i ∧ pq.2 = Q) ∨ (pq.2 = proj i ∧ pq.1 = Q)) →
                    ∃ r, r ∈ p1 ++ p2 ∧ r.1 z ≠ r.2 z := by
                  intro Q hQ hQne hQpq
                  obtain ⟨r, hr, hne⟩ := key Q hQ hQne
                  have hzz : ∀ t, t ≠ i → (fun t => if t = i then Q z else z t) t = z t := by
                    intro t ht; simp [ht]
                  have hQz := ind z _ hzz Q hQ hQne
                  rcases List.mem_append.mp hr with h | h
                  · have hr' : r ∈ p1 ++ p2 := List.mem_append_left _ h
                    refine ⟨r, hr', ?_⟩
                    rw [← ind z _ hzz r.1 (hp r hr).1 (hrest r hr').1, ← ind z _ hzz r.2 (hp r hr).2 (hrest r hr').2]
                    exact hne
                  · rcases List.mem_cons.mp h with rfl | h
                    · exfalso
                      rcases hQpq with ⟨e1, e2⟩ | ⟨e1, e2⟩
                      · rw [e1, e2, hQz] at hne
                        exact hne (by simp [proj])
                      · rw [e1, e2, hQz] at hne
                        exact hne (by simp [proj])
                    · have hr' : r ∈ p1 ++ p2 := List.mem_append_right _ h
                      refine ⟨r, hr', ?_⟩
                      rw [← ind z _ hzz r.1 (hp r hr).1 (hrest r hr').1, ← ind z _ hzz r.2 (hp r hr).2 (hrest r hr').2]
                      exact hne
                have hpqm : pq ∈ p1 ++ pq :: p2 := List.mem_append_right _ List.mem_cons_self
                rcases hpq with ⟨e1, e2⟩ | ⟨e1, e2⟩
                · exact fin pq.2 (hp pq hpqm).2 e2 (Or.inl ⟨e1, rfl⟩)
                · exact fin pq.1 (hp pq hpqm).1 e2 (Or.inr ⟨e1, rfl⟩))
            rw [List.length_erase_of_mem hi] at this
            simp at this ⊢; omega

/-! ## Lemma 2: counting the reads of flat functions -/

theorem End_append_left {A : Fn → Prop} {pre post : List SG} {f : Fn} (h : End A pre f) : End A (pre ++ post) f := by
  rcases h with h | ⟨k, hk, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨k, List.mem_append_left _ hk, rfl⟩

/-- A gate whose value was available before it can be taken out. -/
theorem Vd_delete : ∀ (pre : List SG) {A : Fn → Prop} {d : SG} {post : List SG},
    Vd A (pre ++ d :: post) → End A pre d.val → Vd A (pre ++ post)
  | [], A, d, post, hv, hd => by
    have hd' : A d.val := by
      rcases hd with h | ⟨k, hk, _⟩
      · exact h
      · cases hk
    refine Vd_mono post ?_ hv.2.2
    rintro f (hf | rfl)
    · exact hf
    · exact hd'
  | _ :: pre, _, _, _, hv, hd => ⟨hv.1, hv.2.1, Vd_delete pre hv.2.2 (End_cons.mp hd)⟩

theorem End_delete {A : Fn → Prop} {pre post : List SG} {d : SG} {f : Fn}
    (hd : End A pre d.val) (hf : End A (pre ++ d :: post) f) : End A (pre ++ post) f := by
  rcases hf with h | ⟨k, hk, rfl⟩
  · exact Or.inl h
  · rcases List.mem_append.mp hk with hk | hk
    · exact Or.inr ⟨k, List.mem_append_left _ hk, rfl⟩
    · rcases List.mem_cons.mp hk with rfl | hk
      · exact End_append_left hd
      · exact Or.inr ⟨k, List.mem_append_right _ hk, rfl⟩

theorem Vd_drop (v : Fn) : ∀ (post : List SG) {A : Fn → Prop}, Vd (fun f => A f ∨ f = v) post →
    (∀ h, h ∈ post → h.a ≠ v ∧ h.b ≠ v) → Vd A post
  | [], _, _, _ => trivial
  | h :: post, A, hv, hu => by
    have h1 := hu h List.mem_cons_self
    refine ⟨hv.1.resolve_right h1.1, hv.2.1.resolve_right h1.2, ?_⟩
    refine Vd_drop v post (Vd_mono post ?_ hv.2.2) (fun k hk => hu k (List.mem_cons_of_mem _ hk))
    rintro f ((hf | hf) | hf)
    · exact Or.inl (Or.inl hf)
    · exact Or.inr hf
    · exact Or.inl (Or.inr hf)

/-- A gate that no later gate reads can be taken out. -/
theorem Vd_unread : ∀ (pre : List SG) {A : Fn → Prop} {d : SG} {post : List SG},
    Vd A (pre ++ d :: post) → (∀ h, h ∈ post → h.a ≠ d.val ∧ h.b ≠ d.val) → Vd A (pre ++ post)
  | [], _, d, post, hv, hu => Vd_drop d.val post hv.2.2 hu
  | _ :: pre, _, _, _, hv, hu => ⟨hv.1, hv.2.1, Vd_unread pre hv.2.2 hu⟩

theorem End_unread {A : Fn → Prop} {pre post : List SG} {d : SG} {f : Fn}
    (hne : f ≠ d.val) (hf : End A (pre ++ d :: post) f) : End A (pre ++ post) f := by
  rcases hf with h | ⟨k, hk, rfl⟩
  · exact Or.inl h
  · rcases List.mem_append.mp hk with hk | hk
    · exact Or.inr ⟨k, List.mem_append_left _ hk, rfl⟩
    · rcases List.mem_cons.mp hk with rfl | hk
      · exact absurd rfl hne
      · exact Or.inr ⟨k, List.mem_append_right _ hk, rfl⟩

theorem rem_nodup (v : Fn) : ∀ {l : List Fn}, l.Nodup → (rem v l).Nodup
  | [], _ => by simp [rem]
  | g :: l, h => by
    have hnd := List.nodup_cons.mp h
    by_cases e : g = v
    · simp only [rem, e, if_true]; exact rem_nodup v hnd.2
    · simp only [rem, e, if_false]
      exact List.nodup_cons.mpr ⟨fun hm => hnd.1 (mem_rem.mp hm).1, rem_nodup v hnd.2⟩

theorem cnt_not_mem {v : Fn} : ∀ {l : List Fn}, v ∉ l → cnt v l = 0
  | [], _ => rfl
  | g :: l, h => by
    have h1 : ¬ g = v := fun e => h (e ▸ List.mem_cons_self)
    have h2 : v ∉ l := fun hm => h (List.mem_cons_of_mem _ hm)
    simp [cnt, h1, cnt_not_mem h2]

theorem cnt_le_one {v : Fn} : ∀ {l : List Fn}, l.Nodup → cnt v l ≤ 1
  | [], _ => by simp [cnt]
  | g :: l, h => by
    have hnd := List.nodup_cons.mp h
    by_cases e : g = v
    · have : cnt v l = 0 := cnt_not_mem (e ▸ hnd.1)
      simp [cnt, e, this]
    · have := cnt_le_one (v := v) hnd.2
      simp [cnt, e]; exact this

theorem length_le_one_of_all_eq {F : Fn} : ∀ {U : List Fn}, U.Nodup → (∀ f, f ∈ U → f = F) → U.length ≤ 1
  | [], _, _ => by simp
  | [_], _, _ => by simp
  | x :: y :: _, hn, h => by
    exfalso
    have hx := h x (by simp)
    have hy := h y (by simp)
    exact (List.nodup_cons.mp hn).1 (by rw [hx, ← hy]; simp)

/-- `U` holds the flat functions made so far that nothing has read. Each must be read by a gate still to come,
unless it is `F`. Gates of sort a add to `U`; only gates of sorts c and e take more from it than they add. -/
theorem reads_count (F : Fn) : ∀ (gs : List SG) (U : List Fn) (A : Fn → Prop),
    U.Nodup → (∀ f, f ∈ U → Flat f ∧ A f) →
    (∀ pre d post, gs = pre ++ d :: post → ¬ End A pre d.val) →
    (∀ f, f ∈ U → f = F ∨ ∃ h, h ∈ gs ∧ (h.a = f ∨ h.b = f)) →
    (∀ pre d post, gs = pre ++ d :: post → d.val = F ∨ ∃ h, h ∈ post ∧ (h.a = d.val ∨ h.b = d.val)) →
    U.length + gs.countP kA ≤ 1 + gs.countP kC + gs.countP kE
  | [], U, _, hU, _, _, hr, _ => by
    have := length_le_one_of_all_eq hU (fun f hf => (hr f hf).resolve_right (fun ⟨h, hh, _⟩ => by cases hh))
    simp; omega
  | g :: rest, U, A, hU, hUA, hnew, hr, hr2 => by
    -- what is left of `U` after the gate has read
    have hU1 : (rem g.a (rem g.b U)).Nodup := rem_nodup _ (rem_nodup _ hU)
    have hsub : ∀ f, f ∈ rem g.a (rem g.b U) → f ∈ U ∧ f ≠ g.a ∧ f ≠ g.b := fun f hf =>
      ⟨(mem_rem.mp (mem_rem.mp hf).1).1, (mem_rem.mp hf).2, (mem_rem.mp (mem_rem.mp hf).1).2⟩
    have hgv : ¬ A g.val := fun h => hnew [] g rest rfl (Or.inl h)
    have hvn : g.val ∉ rem g.a (rem g.b U) := fun hm => hgv (hUA _ (hsub _ hm).1).2
    have hnew' : ∀ pre d post, rest = pre ++ d :: post → ¬ End (fun f => A f ∨ f = g.val) pre d.val :=
      fun pre d post e h => hnew (g :: pre) d post (by rw [e]; rfl) (End_cons.mpr h)
    have hr2' : ∀ pre d post, rest = pre ++ d :: post →
        d.val = F ∨ ∃ h, h ∈ post ∧ (h.a = d.val ∨ h.b = d.val) :=
      fun pre d post e => hr2 (g :: pre) d post (by rw [e]; rfl)
    have hr1 : ∀ f, f ∈ rem g.a (rem g.b U) → f = F ∨ ∃ h, h ∈ rest ∧ (h.a = f ∨ h.b = f) := by
      intro f hf
      rcases hr f (hsub f hf).1 with h | ⟨h, hh, hab⟩
      · exact Or.inl h
      · rcases List.mem_cons.mp hh with rfl | hh
        · rcases hab with e | e
          · exact absurd e.symm (hsub f hf).2.1
          · exact absurd e.symm (hsub f hf).2.2
        · exact Or.inr ⟨h, hh, hab⟩
    have hrv : g.val = F ∨ ∃ h, h ∈ rest ∧ (h.a = g.val ∨ h.b = g.val) := hr2 [] g rest rfl
    have hUA1 : ∀ f, f ∈ rem g.a (rem g.b U) → Flat f ∧ (A f ∨ f = g.val) := fun f hf =>
      ⟨(hUA f (hsub f hf).1).1, Or.inl (hUA f (hsub f hf).1).2⟩
    -- how much shorter the list got
    have l1 := rem_length g.b U
    have l2 := rem_length g.a (rem g.b U)
    have c1 : cnt g.b U ≤ 1 := cnt_le_one hU
    have c2 : cnt g.a (rem g.b U) ≤ 1 := cnt_le_one (rem_nodup _ hU)
    have z1 : ¬ Flat g.b → cnt g.b U = 0 := fun hb => cnt_not_mem (fun hm => hb (hUA _ hm).1)
    have z2 : ¬ Flat g.a → cnt g.a (rem g.b U) = 0 := fun ha =>
      cnt_not_mem (fun hm => ha (hUA _ (mem_rem.mp hm).1).1)
    by_cases fv : Flat g.val
    · have ih := reads_count F rest (g.val :: rem g.a (rem g.b U)) _ (List.nodup_cons.mpr ⟨hvn, hU1⟩)
        (by
          intro f hf
          rcases List.mem_cons.mp hf with rfl | hf
          · exact ⟨fv, Or.inr rfl⟩
          · exact hUA1 f hf)
        hnew'
        (by
          intro f hf
          rcases List.mem_cons.mp hf with rfl | hf
          · exact hrv
          · exact hr1 f hf)
        hr2'
      simp only [List.length_cons] at ih
      by_cases fa : Flat g.a <;> by_cases fb : Flat g.b <;>
        simp [List.countP_cons, kA, kC, kE, fa, fb, fv] <;>
        first
          | omega
          | (have := z1 fb; omega)
          | (have := z2 fa; omega)
          | (have := z1 fb; have := z2 fa; omega)
    · have ih := reads_count F rest (rem g.a (rem g.b U)) _ hU1 hUA1 hnew' hr1 hr2'
      by_cases fa : Flat g.a <;> by_cases fb : Flat g.b
      · exact absurd (flat_of_flat fa fb) fv
      · have := z1 fb
        simp [List.countP_cons, kA, kC, kE, fa, fb, fv]; omega
      · have := z2 fa
        simp [List.countP_cons, kA, kC, kE, fa, fb, fv]; omega
      · have := z1 fb
        have := z2 fa
        simp [List.countP_cons, kA, kC, kE, fa, fb, fv]; omega

/-! ## The function, and the theorem -/

/-- "The first `n` inputs are all equal", on assignments. -/
def Fq (n : Nat) : Fn := fun x => sym (2 ^ n + 1) (inp n x)

theorem count_lt_of_false : ∀ l : List Bool, false ∈ l → l.count true < l.length
  | [], h => by cases h
  | b :: l, h => by
    cases b
    · have := List.count_le_length (a := true) (l := l)
      simp; omega
    · have : false ∈ l := by
        rcases List.mem_cons.mp h with e | e
        · cases e
        · exact e
      have := count_lt_of_false l this
      simp; omega

theorem one_testBit {k : Nat} (h : 1 ≤ k) : (1 : Nat).testBit k = false := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp [Nat.testBit_succ]

theorem bit_low {n : Nat} (hn : 1 ≤ n) : (2 ^ n + 1).testBit 0 = true := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.testBit_zero, Nat.pow_succ]
  simp

theorem bit_top {n : Nat} (hn : 1 ≤ n) : (2 ^ n + 1).testBit n = true := by
  rw [Nat.testBit_two_pow_add_eq]
  simp [one_testBit hn]

theorem bit_mid {n k : Nat} (h1 : 1 ≤ k) (h2 : k < n) : (2 ^ n + 1).testBit k = false := by
  rw [Nat.testBit_two_pow_add_gt h2]
  exact one_testBit h1

theorem Fq_zero {n : Nat} (hn : 1 ≤ n) : Fq n zero = true := by
  unfold Fq sym ones
  have : (inp n zero).count true = 0 := by
    rw [List.count_eq_zero]
    simp [inp, zero]
  rw [this]; exact bit_low hn

theorem Fq_one {n : Nat} (hn : 1 ≤ n) : Fq n one = true := by
  unfold Fq sym ones
  have : (inp n one).count true = n := by
    have h : (inp n one).count true = (inp n one).length := by
      rw [List.count_eq_length]
      simp [inp, one]
    rw [h, inp_length]
  rw [this]; exact bit_top hn

theorem Fq_mid {n : Nat} {z : Asg} (h : NonConst (List.range n) z) : Fq n z = false := by
  obtain ⟨i, hi, j, hj, hzi, hzj⟩ := h
  unfold Fq sym ones
  have h1 : 1 ≤ (inp n z).count true := by
    apply List.count_pos_iff.mpr
    exact List.mem_map.mpr ⟨i, hi, hzi⟩
  have h2 : (inp n z).count true < n := by
    have := count_lt_of_false (inp n z) (List.mem_map.mpr ⟨j, hj, hzj⟩)
    rwa [inp_length] at this
  exact bit_mid h1 h2

theorem Fq_flat {n : Nat} (hn : 1 ≤ n) : Flat (Fq n) := by
  unfold Flat; rw [Fq_zero hn, Fq_one hn]

theorem inv0 (n : Nat) : Inv n (Avail0 n) [] [] := by
  refine ⟨?_, ?_, trivial, fun pq h => by cases h⟩
  · rintro f (rfl | ⟨i, _, rfl⟩) hflat z _
    · rfl
    · exact absurd hflat (by simp [Flat, proj, zero, one])
  · rintro f (rfl | ⟨i, hi, rfl⟩) hfaith
    · exact absurd (by simp [Flat, cF]) hfaith
    · exact ⟨proj i, Or.inl ⟨i, hi, rfl⟩, fun z _ => by simp [hat, proj, zero]⟩

/-- A chain that makes "all equal" on `n ≥ 2` inputs has at least `2n - 3` gates. -/
theorem chain_bound {n : Nat} (hn : 2 ≤ n) : ∀ (k : Nat) (gs : List SG), gs.length ≤ k →
    Vd (Avail0 n) gs → End (Avail0 n) gs (Fq n) → 2 * n ≤ gs.length + 3
  | k, gs, hk, hv, hF => by
    -- a gate whose value was there already
    by_cases hdup : ∃ pre d post, gs = pre ++ d :: post ∧ End (Avail0 n) pre d.val
    · obtain ⟨pre, d, post, rfl, hd⟩ := hdup
      match k, hk with
      | 0, hk => simp at hk
      | k + 1, hk =>
        have := chain_bound hn k (pre ++ post) (by simp at hk ⊢; omega) (Vd_delete pre hv hd) (End_delete hd hF)
        simp at this ⊢; omega
    -- a gate that nothing reads, and that is not the answer
    by_cases hun : ∃ pre d post, gs = pre ++ d :: post ∧ d.val ≠ Fq n ∧
        (∀ h, h ∈ post → h.a ≠ d.val ∧ h.b ≠ d.val)
    · obtain ⟨pre, d, post, rfl, hd, hu⟩ := hun
      match k, hk with
      | 0, hk => simp at hk
      | k + 1, hk =>
        have := chain_bound hn k (pre ++ post) (by simp at hk ⊢; omega) (Vd_unread pre hv hu)
          (End_unread (fun e => hd e.symm) hF)
        simp at this ⊢; omega
    -- the reduced chain
    · obtain ⟨ms, prs, I, hp, hm⟩ := Inv_chain gs hv (inv0 n)
      have hsep : ∀ z, NonConst (List.range n) z → ∃ pq, pq ∈ prs ∧ pq.1 z ≠ pq.2 z := by
        intro z hz
        apply Classical.byContradiction
        intro hnot
        have hns : NS prs z := fun pq hpq => Classical.byContradiction (fun hne => hnot ⟨pq, hpq, hne⟩)
        have := I.flat (Fq n) hF (Fq_flat (by omega)) z hns
        rw [Fq_mid hz, Fq_zero (by omega)] at this
        cases this
      have hM := claimM n (prs.length + ms.length) ms prs (List.range n) (Nat.le_refl _) I.mv I.pr
        List.nodup_range (fun i hi => List.mem_range.mp hi) (by simpa using hn) hsep
      have hR := reads_count (Fq n) gs [] (Avail0 n) List.nodup_nil (fun f hf => by cases hf)
        (fun pre d post e h => hdup ⟨pre, d, post, e, h⟩) (fun f hf => by cases hf)
        (fun pre d post e => by
          apply Classical.byContradiction
          intro hnot
          refine hun ⟨pre, d, post, e, fun e2 => hnot (Or.inl e2), fun h hh => ?_⟩
          exact ⟨fun e2 => hnot (Or.inr ⟨h, hh, Or.inl e2⟩), fun e2 => hnot (Or.inr ⟨h, hh, Or.inr e2⟩)⟩)
      have hL := length_kinds gs
      simp only [List.length_nil, List.length_range, Nat.zero_add] at hM hR hp hm
      omega

end all_equal_low

open all_equal_low in
theorem Sym.all_equal_low : Sym.all_equal_low.Statement := by
  intro n hn h
  obtain ⟨gs, hlen, hv, hF⟩ := bridge h
  have := chain_bound hn gs.length gs (Nat.le_refl _) hv hF
  omega
