module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Salzberg, Hiroki Sayama, "Reflexive
   Composition of Elementary State Machines, with an Application to the Reversal of Cellular
   Automata Rule 90", arXiv:2505.07186, https://arxiv.org/abs/2505.07186. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_07186.Defs
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Prod

/-!
# Symmetries, Equivalence Orbits, and State-Message Transposition

Formalizes the Klein four-group symmetry transformations (`complement`, `mirror`, `compMirror`)
of Section 2.2 (`main.tex:81-83`), their exact dynamical conjugacy under reflexive composition,
the exact counts of 76 unique elementary FSMs and 88 unique ECA rules (`main.tex:83`) via
Burnside's lemma, the six equivalence orbits tabulated in Table 2 (`\label{canonicals}`,
`main.tex:211-235`), and the state-message transposition of Section 3.4 (`main.tex:409-418`).

## Main results

- `latticeStepState_complement`, `latticeStepState_mirror`, `latticeStepState_compMirror` and
  `trajectory_complement`, `trajectory_mirror`, `trajectory_compMirror`: exact dynamical
  conjugacy of complement, mirror, and complementary-mirror machines under reflexive composition.
- `card_fsmOrbit_le_four`: every elementary FSM is equivalent to at most three other machines.
- `card_fsmOrbit_image` and `card_elemFSM_orbits`: exactly 76 unique elementary FSMs under
  complement and mirror.
- `card_ecaOrbit_image` and `card_eca_orbits`: exactly 88 unique ECA rules under left-right
  reflection and color complement.
- `table2_orbits`: exact equivalence classes for `M7`, `M44`, `M45`, `M54`, `M60`, `M61`.
- `transpose_m45_eq_m54`, `transpose_m54_eq_m45`, `transpose_m60_eq_m60`, `transpose_m44_eq_m52`:
  state-message transposition identities (`main.tex:409, Fig. 17`).
-/

public section

namespace Papers.arxiv_2505_07186

/-! ### 1. Elementary FSM Symmetries (Complement, Mirror, Complementary Mirror) -/

/-- Complementary machine obtained by exchanging message symbols `0 ↔ 1` (`main.tex:81`). -/
@[expose] def complement (M : ElemFSM) : ElemFSM where
  delta i q := M.delta (!i) q
  phi i q := !(M.phi (!i) q)

/-- Mirror machine obtained by exchanging states `S0 ↔ S1` (`main.tex:81`). -/
@[expose] def mirror (M : ElemFSM) : ElemFSM where
  delta i q := !(M.delta i (!q))
  phi i q := M.phi i (!q)

/-- Complementary mirror machine obtained by exchanging both message symbols and states
(`main.tex:81`). -/
@[expose] def compMirror (M : ElemFSM) : ElemFSM :=
  complement (mirror M)

/-- `complement` is an involution. -/
@[simp]
theorem complement_complement (M : ElemFSM) : complement (complement M) = M := by
  ext i q <;> simp [complement]

/-- `mirror` is an involution. -/
@[simp]
theorem mirror_mirror (M : ElemFSM) : mirror (mirror M) = M := by
  ext i q <;> simp [mirror]

/-- `complement` and `mirror` commute. -/
theorem complement_mirror_comm (M : ElemFSM) :
    complement (mirror M) = mirror (complement M) := by
  ext i q <;> simp [complement, mirror]

/-- `compMirror` is an involution. -/
@[simp]
theorem compMirror_compMirror (M : ElemFSM) : compMirror (compMirror M) = M := by
  unfold compMirror
  rw [← complement_mirror_comm (mirror M), mirror_mirror, complement_complement]

/-! ### 2. Exact Dynamical Conjugacy Under Reflexive Composition -/

/-- Message propagation of `complement M` under inverted input `!i` negates every message. -/
theorem latticeMsg_complement (M : ElemFSM) (i : Bool) {n : ℕ} (q : Fin n → Bool)
    (k : Fin (n + 1)) :
    latticeMsg (complement M) (!i) q k = !(latticeMsg M i q k) := by
  refine Fin.induction ?_ ?_ k
  · simp
  · intro j ih
    rw [latticeMsg_succ, latticeMsg_succ, ih]
    simp [complement]

/-- Row output of `complement M` under inverted input `!i` is the negation of `M`'s output. -/
theorem latticeOutput_complement (M : ElemFSM) (i : Bool) {n : ℕ} (q : Fin n → Bool) :
    latticeOutput (complement M) (!i) q = !(latticeOutput M i q) :=
  latticeMsg_complement M i q (Fin.last n)

/-- State update of `complement M` under inverted input `!i` is identical to `M`'s state update. -/
theorem latticeStepState_complement (M : ElemFSM) (i : Bool) {n : ℕ} (q : Fin n → Bool) :
    latticeStepState (complement M) (!i) q = latticeStepState M i q := by
  funext k
  rw [latticeStepState_eq_unrev_rev, latticeStepUnrev_eq_delta,
    latticeStepState_eq_unrev_rev, latticeStepUnrev_eq_delta, latticeMsg_complement]
  simp [complement]

/-- Multi-step trajectory of `complement M` with inverted input stream equals `M`'s trajectory. -/
theorem trajectory_complement (M : ElemFSM) {n : ℕ} (q₀ : Fin n → Bool) (inputs : ℕ → Bool)
    (t : ℕ) :
    trajectory (complement M) q₀ (fun s ↦ !(inputs s)) t = trajectory M q₀ inputs t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [trajectory_succ, ih, latticeStepState_complement]

/-- Message propagation of `mirror M` on the state-negated lattice `(! ·) ∘ q` agrees with `M`. -/
theorem latticeMsg_mirror (M : ElemFSM) (i : Bool) {n : ℕ} (q : Fin n → Bool)
    (k : Fin (n + 1)) :
    latticeMsg (mirror M) i (fun j ↦ !(q j)) k = latticeMsg M i q k := by
  refine Fin.induction ?_ ?_ k
  · simp
  · intro j ih
    rw [latticeMsg_succ, latticeMsg_succ, ih]
    simp [mirror]

/-- Row output of `mirror M` on the state-negated lattice equals `M`'s row output. -/
theorem latticeOutput_mirror (M : ElemFSM) (i : Bool) {n : ℕ} (q : Fin n → Bool) :
    latticeOutput (mirror M) i (fun j ↦ !(q j)) = latticeOutput M i q :=
  latticeMsg_mirror M i q (Fin.last n)

/-- State update of `mirror M` on the state-negated lattice negates `M`'s next state. -/
theorem latticeStepState_mirror (M : ElemFSM) (i : Bool) {n : ℕ} (q : Fin n → Bool) :
    latticeStepState (mirror M) i (fun j ↦ !(q j)) = fun j ↦ !(latticeStepState M i q j) := by
  funext k
  rw [latticeStepState_eq_unrev_rev, latticeStepUnrev_eq_delta,
    latticeStepState_eq_unrev_rev, latticeStepUnrev_eq_delta, latticeMsg_mirror]
  simp [mirror]

/-- Multi-step trajectory of `mirror M` from the negated initial configuration is the bitwise
negation of `M`'s trajectory. -/
theorem trajectory_mirror (M : ElemFSM) {n : ℕ} (q₀ : Fin n → Bool) (inputs : ℕ → Bool)
    (t : ℕ) :
    trajectory (mirror M) (fun j ↦ !(q₀ j)) inputs t =
      fun j ↦ !(trajectory M q₀ inputs t j) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [trajectory_succ, ih, latticeStepState_mirror]

/-- State update of `compMirror M` under inverted input and negated states negates `M`'s update. -/
theorem latticeStepState_compMirror (M : ElemFSM) (i : Bool) {n : ℕ} (q : Fin n → Bool) :
    latticeStepState (compMirror M) (!i) (fun j ↦ !(q j)) =
      fun j ↦ !(latticeStepState M i q j) := by
  rw [compMirror, latticeStepState_complement, latticeStepState_mirror]

/-- Multi-step trajectory of `compMirror M` under inverted inputs and negated initial configuration
is the bitwise negation of `M`'s trajectory. -/
theorem trajectory_compMirror (M : ElemFSM) {n : ℕ} (q₀ : Fin n → Bool) (inputs : ℕ → Bool)
    (t : ℕ) :
    trajectory (compMirror M) (fun j ↦ !(q₀ j)) (fun s ↦ !(inputs s)) t =
      fun j ↦ !(trajectory M q₀ inputs t j) := by
  rw [compMirror, trajectory_complement, trajectory_mirror]

/-! ### 3. Klein Four-Group Burnside's Lemma -/

private theorem klein4_burnside {X : Type*} [Fintype X] [DecidableEq X]
    (f g : X → X) (hf : ∀ x, f (f x) = x) (hg : ∀ x, g (g x) = x)
    (hcomm : ∀ x, f (g x) = g (f x)) :
    let orb : X → Finset X := fun x ↦ {x, f x, g x, f (g x)}
    4 * (Finset.univ.image orb).card =
      Fintype.card X +
      (Finset.univ.filter fun x ↦ f x = x).card +
      (Finset.univ.filter fun x ↦ g x = x).card +
      (Finset.univ.filter fun x ↦ f (g x) = x).card := by
  intro orb
  let stab : X → ℕ := fun x ↦
    1 + (if f x = x then 1 else 0) + (if g x = x then 1 else 0) + (if f (g x) = x then 1 else 0)
  have horb_f : ∀ x, orb (f x) = orb x := by
    intro x; ext y
    simp only [orb, Finset.mem_insert, Finset.mem_singleton, hf, ← hcomm x]
    tauto
  have horb_g : ∀ x, orb (g x) = orb x := by
    intro x; ext y
    simp only [orb, Finset.mem_insert, Finset.mem_singleton, hg, hcomm x]
    tauto
  have horb_eq : ∀ {x y : X}, y ∈ orb x → orb y = orb x := by
    intro x y hy
    simp only [orb, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · rfl
    · exact horb_f x
    · exact horb_g x
    · rw [horb_f, horb_g]
  have hstab_mul : ∀ x : X, (orb x).card * stab x = 4 := by
    intro x
    have h1 : f x = g x ↔ f (g x) = x :=
      ⟨fun h ↦ by calc f (g x) = f (f x) := congrArg f h.symm
          _ = x := hf x,
       fun h ↦ by calc f x = f (f (g x)) := congrArg f h.symm
          _ = g x := hf (g x)⟩
    have h2 : f x = f (g x) ↔ g x = x :=
      ⟨fun h ↦ by calc g x = f (f (g x)) := (hf (g x)).symm
          _ = f (f x) := congrArg f h.symm
          _ = x := hf x,
       fun h ↦ congrArg f h.symm⟩
    have h3 : g x = f (g x) ↔ f x = x :=
      ⟨fun h ↦ by calc f x = g (g (f x)) := (hg (f x)).symm
          _ = g (f (g x)) := by rw [hcomm]
          _ = g (g x) := congrArg g h.symm
          _ = x := hg x,
       fun h ↦ by rw [hcomm, h]⟩
    by_cases hfx : f x = x <;> by_cases hgx : g x = x <;> by_cases hfgx : f (g x) = x
    · simp [orb, stab, hfx, hgx]
    · exfalso; exact hfgx (by rw [hgx, hfx])
    · exfalso; exact hgx (h2.mp (by rw [hfx, hfgx]))
    · have hfg_eq : f (g x) = g x := by rw [hcomm, hfx]
      have horb_pair : orb x = {x, g x} := by
        ext y; simp only [orb, Finset.mem_insert, Finset.mem_singleton, hfx, hfg_eq]; tauto
      have hcard : (orb x).card = 2 := by
        rw [horb_pair, Finset.card_pair (Ne.symm hgx)]
      simp [stab, hfx, hgx, hfgx, hcard]
    · exfalso; exact hfx (h3.mp (by rw [hfgx, hgx]))
    · have horb_pair : orb x = {x, f x} := by
        ext y; simp only [orb, Finset.mem_insert, Finset.mem_singleton, hgx]; tauto
      have hcard : (orb x).card = 2 := by
        rw [horb_pair, Finset.card_pair (Ne.symm hfx)]
      simp [stab, hfx, hgx, hcard]
    · have hgf : g x = f x := (h1.mpr hfgx).symm
      have horb_pair : orb x = {x, f x} := by
        ext y; simp only [orb, Finset.mem_insert, Finset.mem_singleton, hgf, hf]; tauto
      have hcard : (orb x).card = 2 := by
        rw [horb_pair, Finset.card_pair (Ne.symm hfx)]
      simp [stab, hfx, hgx, hfgx, hcard]
    · have hne1 : x ≠ f x := Ne.symm hfx
      have hne2 : x ≠ g x := Ne.symm hgx
      have hne3 : x ≠ f (g x) := Ne.symm hfgx
      have hne4 : f x ≠ g x := fun h ↦ hfgx (h1.mp h)
      have hne5 : f x ≠ f (g x) := fun h ↦ hgx (h2.mp h)
      have hne6 : g x ≠ f (g x) := fun h ↦ hfx (h3.mp h)
      have hcard : (orb x).card = 4 := by
        simp only [orb]
        rw [Finset.card_insert_of_notMem (by simp [hne1, hne2, hne3]),
          Finset.card_insert_of_notMem (by simp [hne4, hne5]),
          Finset.card_insert_of_notMem (by simp [hne6]),
          Finset.card_singleton]
      simp [stab, hfx, hgx, hfgx, hcard]
  have hstab_eq : ∀ {x y : X}, y ∈ orb x → stab y = stab x := by
    intro x y hy
    have hmul : (orb x).card * stab y = (orb x).card * stab x := by
      calc (orb x).card * stab y = (orb y).card * stab y := by rw [horb_eq hy]
        _ = 4 := hstab_mul y
        _ = (orb x).card * stab x := (hstab_mul x).symm
    have hpos : 0 < (orb x).card := Finset.card_pos.mpr ⟨x, by simp [orb]⟩
    exact Nat.eq_of_mul_eq_mul_left hpos hmul
  have hsum_orb : ∀ O ∈ Finset.univ.image orb, ∑ y ∈ O, stab y = 4 := by
    intro O hO
    rcases Finset.mem_image.mp hO with ⟨x, _, rfl⟩
    rw [Finset.sum_congr rfl (fun y hy ↦ hstab_eq hy), Finset.sum_const_nat (fun _ _ ↦ rfl)]
    exact hstab_mul x
  have hdisj : (Finset.univ.image orb : Set (Finset X)).PairwiseDisjoint id := by
    intro O₁ hO₁ O₂ hO₂ hne
    change Disjoint O₁ O₂
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    rcases Finset.mem_image.mp hO₁ with ⟨x₁, _, rfl⟩
    rcases Finset.mem_image.mp hO₂ with ⟨x₂, _, rfl⟩
    exact hne ((horb_eq hz₁).symm.trans (horb_eq hz₂))
  have hbiUnion : (Finset.univ.image orb).biUnion id = Finset.univ := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, id_eq, iff_true]
    exact ⟨orb x, ⟨x, rfl⟩, by simp [orb]⟩
  have htotal : ∑ x : X, stab x = 4 * (Finset.univ.image orb).card := by
    calc ∑ x : X, stab x
        = ∑ x ∈ (Finset.univ.image orb).biUnion id, stab x := by rw [hbiUnion]
      _ = ∑ O ∈ Finset.univ.image orb, ∑ y ∈ O, stab y := Finset.sum_biUnion hdisj
      _ = ∑ _O ∈ Finset.univ.image orb, 4 := Finset.sum_congr rfl hsum_orb
      _ = (Finset.univ.image orb).card * 4 := Finset.sum_const_nat (fun _ _ ↦ rfl)
      _ = 4 * (Finset.univ.image orb).card := Nat.mul_comm _ _
  rw [← htotal]
  simp only [stab, Finset.sum_add_distrib, Finset.sum_const_nat (fun _ _ ↦ rfl), Finset.card_univ,
    Nat.mul_one, Finset.card_filter]

/-! ### 4. Equivalence Orbits: 76 Unique Elementary FSMs and Table 2 -/

/-- The symmetry orbit `{M, complement M, mirror M, compMirror M}` of an elementary FSM
(`main.tex:81`). -/
@[expose] def fsmOrbit (M : ElemFSM) : Finset ElemFSM :=
  {M, complement M, mirror M, compMirror M}

/-- The symmetry orbit expressed as a set of decimal machine codes in `ℕ` (`Table 2`). -/
@[expose] def fsmOrbitCodes (M : ElemFSM) : Finset ℕ :=
  (fsmOrbit M).image elemFSMCodeNat

/-- Every elementary FSM has orbit size at most 4 (computationally equivalent to at most three
other machines, `main.tex:81`). -/
theorem card_fsmOrbit_le_four (M : ElemFSM) : (fsmOrbit M).card ≤ 4 := by
  unfold fsmOrbit
  have h1 := Finset.card_insert_le M {complement M, mirror M, compMirror M}
  have h2 := Finset.card_insert_le (complement M) {mirror M, compMirror M}
  have h3 := Finset.card_insert_le (mirror M) ({compMirror M} : Finset ElemFSM)
  have h4 : ({compMirror M} : Finset ElemFSM).card = 1 := Finset.card_singleton _
  omega

/-- Symmetry equivalence relation on `ElemFSM`: two machines are equivalent iff one lies in the
Klein four-group orbit of the other (`main.tex:81`). -/
@[expose] def fsmEquiv (M₁ M₂ : ElemFSM) : Prop :=
  M₂ ∈ fsmOrbit M₁

instance : DecidableRel fsmEquiv := fun M₁ M₂ ↦
  inferInstanceAs (Decidable (M₂ ∈ fsmOrbit M₁))

/-- `fsmOrbit` is invariant under `complement`. -/
theorem fsmOrbit_complement (M : ElemFSM) : fsmOrbit (complement M) = fsmOrbit M := by
  ext X
  simp only [fsmOrbit, Finset.mem_insert, Finset.mem_singleton, complement_complement]
  have h1 : mirror (complement M) = compMirror M := (complement_mirror_comm M).symm
  have h2 : compMirror (complement M) = mirror M := by
    rw [compMirror, ← complement_mirror_comm, complement_complement]
  rw [h1, h2]
  tauto

/-- `fsmOrbit` is invariant under `mirror`. -/
theorem fsmOrbit_mirror (M : ElemFSM) : fsmOrbit (mirror M) = fsmOrbit M := by
  ext X
  simp only [fsmOrbit, Finset.mem_insert, Finset.mem_singleton, mirror_mirror]
  have h1 : complement (mirror M) = compMirror M := rfl
  have h2 : compMirror (mirror M) = complement M := by
    rw [compMirror, mirror_mirror]
  rw [h1, h2]
  tauto

/-- `fsmOrbit` is invariant under `compMirror`. -/
theorem fsmOrbit_compMirror (M : ElemFSM) : fsmOrbit (compMirror M) = fsmOrbit M := by
  rw [compMirror, fsmOrbit_complement, fsmOrbit_mirror]

/-- `fsmEquiv` is an equivalence relation on `ElemFSM`. -/
theorem fsmEquiv_equivalence : Equivalence fsmEquiv where
  refl M := by simp [fsmEquiv, fsmOrbit]
  symm := by
    intro M₁ M₂ h
    simp only [fsmEquiv, fsmOrbit, Finset.mem_insert, Finset.mem_singleton] at h ⊢
    rcases h with rfl | rfl | rfl | rfl <;> simp
  trans := by
    intro M₁ M₂ M₃ h12 h23
    have horb : fsmOrbit M₂ = fsmOrbit M₁ := by
      simp only [fsmEquiv, fsmOrbit, Finset.mem_insert, Finset.mem_singleton] at h12
      rcases h12 with rfl | rfl | rfl | rfl
      · rfl
      · exact fsmOrbit_complement M₁
      · exact fsmOrbit_mirror M₁
      · exact fsmOrbit_compMirror M₁
    change M₃ ∈ fsmOrbit M₁
    exact horb ▸ h23

/-- Setoid of elementary FSMs modulo complement and mirror equivalence (`main.tex:81-83`). -/
@[expose] def fsmSetoid : Setoid ElemFSM :=
  ⟨fsmEquiv, fsmEquiv_equivalence⟩

private theorem card_fix_complement :
    (Finset.univ.filter fun M : ElemFSM ↦ complement M = M).card = 16 := by
  have hbij : (Finset.univ.filter fun M : ElemFSM ↦ complement M = M).card =
      Fintype.card ((Bool × Bool) × (Bool × Bool)) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij
      (fun M _ ↦ ((M.delta false false, M.phi false false),
        (M.delta false true, M.phi false true))) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro M₁ hM₁ M₂ hM₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM₁ hM₂
      have hd0 : M₁.delta false false = M₂.delta false false := congrArg (·.1.1) h
      have hp0 : M₁.phi false false = M₂.phi false false := congrArg (·.1.2) h
      have hd1 : M₁.delta false true = M₂.delta false true := congrArg (·.2.1) h
      have hp1 : M₁.phi false true = M₂.phi false true := congrArg (·.2.2) h
      have h1d : ∀ i q, M₁.delta (!i) q = M₁.delta i q := fun i q ↦
        congrFun (congrFun (congrArg FSM.delta hM₁) i) q
      have h2d : ∀ i q, M₂.delta (!i) q = M₂.delta i q := fun i q ↦
        congrFun (congrFun (congrArg FSM.delta hM₂) i) q
      have h1p : ∀ i q, (!(M₁.phi (!i) q)) = M₁.phi i q := fun i q ↦
        congrFun (congrFun (congrArg FSM.phi hM₁) i) q
      have h2p : ∀ i q, (!(M₂.phi (!i) q)) = M₂.phi i q := fun i q ↦
        congrFun (congrFun (congrArg FSM.phi hM₂) i) q
      ext i q
      · cases i <;> cases q
        · exact hd0
        · exact hd1
        · rw [← h1d false false, ← h2d false false] at hd0; exact hd0
        · rw [← h1d false true, ← h2d false true] at hd1; exact hd1
      · cases i <;> cases q
        · exact hp0
        · exact hp1
        · have := congrArg Bool.not hp0
          rw [← h1p false false, ← h2p false false, Bool.not_not, Bool.not_not] at this
          exact this
        · have := congrArg Bool.not hp1
          rw [← h1p false true, ← h2p false true, Bool.not_not, Bool.not_not] at this
          exact this
    · rintro ⟨⟨d0, p0⟩, ⟨d1, p1⟩⟩ _
      let M : ElemFSM :=
        { delta := fun _ q ↦ if q then d1 else d0
          phi := fun i q ↦ if i then !(if q then p1 else p0) else (if q then p1 else p0) }
      refine ⟨M, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      ext i q <;> cases i <;> cases q <;> simp [M, complement]
  rw [hbij]
  simp

private theorem card_fix_mirror :
    (Finset.univ.filter fun M : ElemFSM ↦ mirror M = M).card = 16 := by
  have hbij : (Finset.univ.filter fun M : ElemFSM ↦ mirror M = M).card =
      Fintype.card ((Bool × Bool) × (Bool × Bool)) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij
      (fun M _ ↦ ((M.delta false false, M.phi false false),
        (M.delta true false, M.phi true false))) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro M₁ hM₁ M₂ hM₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM₁ hM₂
      have hd0 : M₁.delta false false = M₂.delta false false := congrArg (·.1.1) h
      have hp0 : M₁.phi false false = M₂.phi false false := congrArg (·.1.2) h
      have hd1 : M₁.delta true false = M₂.delta true false := congrArg (·.2.1) h
      have hp1 : M₁.phi true false = M₂.phi true false := congrArg (·.2.2) h
      have h1d : ∀ i q, (!(M₁.delta i (!q))) = M₁.delta i q := fun i q ↦
        congrFun (congrFun (congrArg FSM.delta hM₁) i) q
      have h2d : ∀ i q, (!(M₂.delta i (!q))) = M₂.delta i q := fun i q ↦
        congrFun (congrFun (congrArg FSM.delta hM₂) i) q
      have h1p : ∀ i q, M₁.phi i (!q) = M₁.phi i q := fun i q ↦
        congrFun (congrFun (congrArg FSM.phi hM₁) i) q
      have h2p : ∀ i q, M₂.phi i (!q) = M₂.phi i q := fun i q ↦
        congrFun (congrFun (congrArg FSM.phi hM₂) i) q
      ext i q
      · cases i <;> cases q
        · exact hd0
        · have := congrArg Bool.not hd0
          rw [← h1d false false, ← h2d false false, Bool.not_not, Bool.not_not] at this
          exact this
        · exact hd1
        · have := congrArg Bool.not hd1
          rw [← h1d true false, ← h2d true false, Bool.not_not, Bool.not_not] at this
          exact this
      · cases i <;> cases q
        · exact hp0
        · rw [← h1p false false, ← h2p false false] at hp0; exact hp0
        · exact hp1
        · rw [← h1p true false, ← h2p true false] at hp1; exact hp1
    · rintro ⟨⟨d0, p0⟩, ⟨d1, p1⟩⟩ _
      let M : ElemFSM :=
        { delta := fun i q ↦ if q then !(if i then d1 else d0) else (if i then d1 else d0)
          phi := fun i _ ↦ if i then p1 else p0 }
      refine ⟨M, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      ext i q <;> cases i <;> cases q <;> simp [M, mirror]
  rw [hbij]
  simp

private theorem card_fix_compMirror :
    (Finset.univ.filter fun M : ElemFSM ↦ complement (mirror M) = M).card = 16 := by
  have hbij : (Finset.univ.filter fun M : ElemFSM ↦ complement (mirror M) = M).card =
      Fintype.card ((Bool × Bool) × (Bool × Bool)) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij
      (fun M _ ↦ ((M.delta false false, M.phi false false),
        (M.delta true false, M.phi true false))) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro M₁ hM₁ M₂ hM₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM₁ hM₂
      have hd0 : M₁.delta false false = M₂.delta false false := congrArg (·.1.1) h
      have hp0 : M₁.phi false false = M₂.phi false false := congrArg (·.1.2) h
      have hd1 : M₁.delta true false = M₂.delta true false := congrArg (·.2.1) h
      have hp1 : M₁.phi true false = M₂.phi true false := congrArg (·.2.2) h
      have h1d : ∀ i q, (!(M₁.delta (!i) (!q))) = M₁.delta i q := fun i q ↦
        congrFun (congrFun (congrArg FSM.delta hM₁) i) q
      have h2d : ∀ i q, (!(M₂.delta (!i) (!q))) = M₂.delta i q := fun i q ↦
        congrFun (congrFun (congrArg FSM.delta hM₂) i) q
      have h1p : ∀ i q, (!(M₁.phi (!i) (!q))) = M₁.phi i q := fun i q ↦
        congrFun (congrFun (congrArg FSM.phi hM₁) i) q
      have h2p : ∀ i q, (!(M₂.phi (!i) (!q))) = M₂.phi i q := fun i q ↦
        congrFun (congrFun (congrArg FSM.phi hM₂) i) q
      ext i q
      · cases i <;> cases q
        · exact hd0
        · have := congrArg Bool.not hd1
          rw [← h1d true false, ← h2d true false, Bool.not_not, Bool.not_not] at this
          exact this
        · exact hd1
        · have := congrArg Bool.not hd0
          rw [← h1d false false, ← h2d false false, Bool.not_not, Bool.not_not] at this
          exact this
      · cases i <;> cases q
        · exact hp0
        · have := congrArg Bool.not hp1
          rw [← h1p true false, ← h2p true false, Bool.not_not, Bool.not_not] at this
          exact this
        · exact hp1
        · have := congrArg Bool.not hp0
          rw [← h1p false false, ← h2p false false, Bool.not_not, Bool.not_not] at this
          exact this
    · rintro ⟨⟨d0, p0⟩, ⟨d1, p1⟩⟩ _
      let M : ElemFSM :=
        { delta := fun i q ↦ if q then !(if !i then d1 else d0) else (if i then d1 else d0)
          phi := fun i q ↦ if q then !(if !i then p1 else p0) else (if i then p1 else p0) }
      refine ⟨M, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      ext i q <;> cases i <;> cases q <;> simp [M, complement, mirror]
  rw [hbij]
  simp

/-- Number of distinct symmetry orbits of elementary FSMs is 76 (`main.tex:83`). -/
theorem card_fsmOrbit_image :
    (Finset.univ.image fsmOrbit).card = 76 := by
  have hb := klein4_burnside complement mirror
    complement_complement mirror_mirror complement_mirror_comm
  have horb : (fun x : ElemFSM ↦
      ({x, complement x, mirror x, complement (mirror x)} : Finset ElemFSM)) = fsmOrbit := rfl
  rw [horb, card_elemFSM, card_fix_complement, card_fix_mirror, card_fix_compMirror] at hb
  omega

/-- Of the 256 elementary FSMs, exactly 76 are unique under complement and mirror
transformations (`main.tex:83`, `Table 2` caption). -/
theorem card_elemFSM_orbits : Nat.card (Quotient fsmSetoid) = 76 := by
  let f : Quotient fsmSetoid → {s // s ∈ Finset.univ.image fsmOrbit} :=
    Quotient.lift
      (fun M ↦ ⟨fsmOrbit M, Finset.mem_image_of_mem fsmOrbit (Finset.mem_univ M)⟩)
      (fun M₁ M₂ h ↦ Subtype.ext <| by
        change M₂ ∈ fsmOrbit M₁ at h
        simp only [fsmOrbit, Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl | rfl | rfl
        · rfl
        · exact (fsmOrbit_complement M₁).symm
        · exact (fsmOrbit_mirror M₁).symm
        · exact (fsmOrbit_compMirror M₁).symm)
  have hbij : Function.Bijective f := by
    constructor
    · intro q₁ q₂ h
      induction q₁ using Quotient.ind with
      | _ M₁ =>
        induction q₂ using Quotient.ind with
        | _ M₂ =>
          have hEq : fsmOrbit M₁ = fsmOrbit M₂ := congrArg Subtype.val h
          apply Quotient.sound
          change M₂ ∈ fsmOrbit M₁
          rw [hEq]
          simp [fsmOrbit]
    · rintro ⟨s, hs⟩
      rcases Finset.mem_image.mp hs with ⟨M, _, rfl⟩
      exact ⟨Quotient.mk fsmSetoid M, rfl⟩
  rw [Nat.card_eq_of_bijective f hbij, Nat.card_eq_fintype_card, Fintype.card_coe,
    card_fsmOrbit_image]

/-- Verification of the six symmetry equivalence classes in Table 2 (`\label{canonicals}`,
`main.tex:211-235`):
- `M7` ↔ `{7, 47, 88, 218}`
- `M44` ↔ `{44, 104, 199, 214}`
- `M45` ↔ `{45, 120, 135, 210}`
- `M54` ↔ `{54, 99, 156, 201}`
- `M60` ↔ `{60, 105, 150, 195}`
- `M61` ↔ `{61, 121, 131, 146}` -/
theorem table2_orbits :
    fsmOrbitCodes m7 = {7, 47, 88, 218} ∧
    fsmOrbitCodes m44 = {44, 104, 199, 214} ∧
    fsmOrbitCodes m45 = {45, 120, 135, 210} ∧
    fsmOrbitCodes m54 = {54, 99, 156, 201} ∧
    fsmOrbitCodes m60 = {60, 105, 150, 195} ∧
    fsmOrbitCodes m61 = {61, 121, 131, 146} := by
  decide

/-- Explicit mirror and complement identifications for `M7` and `M45` used in Table 2. -/
theorem m7_m45_symmetry_identities :
    complement m7 = m88 ∧ mirror m7 = m218 ∧ compMirror m7 = m47 ∧
    complement m45 = m210 ∧ mirror m45 = m120 ∧ compMirror m45 = m135 := by
  decide

/-! ### 5. ECA Symmetries and 88 Unique Elementary Cellular Automata -/

/-- Left-right spatial reflection of an ECA rule (`main.tex:83`). -/
@[expose] def ecaReflect (E : ECA) : ECA where
  rule l c r := E.rule r c l

/-- Color (0/1) complement of an ECA rule (`main.tex:83`). -/
@[expose] def ecaColorComplement (E : ECA) : ECA where
  rule l c r := !(E.rule (!l) (!c) (!r))

/-- Combined reflection and color complement of an ECA rule. -/
@[expose] def ecaReflectComplement (E : ECA) : ECA :=
  ecaReflect (ecaColorComplement E)

/-- Spatial reflection conjugates `ecaStep` by lattice reversal `Fin.rev`. -/
theorem ecaStep_reflect (E : ECA) (bL bR : Bool) {n : ℕ} (q : Fin n → Bool) (k : Fin n) :
    ecaStep (ecaReflect E) bR bL (q ∘ Fin.rev) k = ecaStep E bL bR q k.rev := by
  rw [ecaStep_eq_rule, ecaStep_eq_rule]
  dsimp only [ecaReflect, Function.comp_apply]
  have hL :
      (if h : k.val + 1 < n then q (⟨k.val + 1, h⟩ : Fin n).rev else bL) =
      (if h : 0 < k.rev.val then q ⟨k.rev.val - 1, by omega⟩ else bL) := by
    split_ifs with h1 h2 h2
    · congr 1
    · exfalso; simp [Fin.val_rev] at h2; omega
    · exfalso; simp [Fin.val_rev] at h2; omega
    · rfl
  have hR :
      (if h : 0 < k.val then q (⟨k.val - 1, by omega⟩ : Fin n).rev else bR) =
      (if h : k.rev.val + 1 < n then q ⟨k.rev.val + 1, h⟩ else bR) := by
    split_ifs with h1 h2 h2
    · congr 1; ext; simp [Fin.val_rev]; omega
    · exfalso; simp [Fin.val_rev] at h2; omega
    · exfalso; simp [Fin.val_rev] at h2; omega
    · rfl
  rw [hL, hR]

/-- Color complement conjugates `ecaStep` by bitwise negation. -/
theorem ecaStep_colorComplement (E : ECA) (bL bR : Bool) {n : ℕ} (q : Fin n → Bool)
    (k : Fin n) :
    ecaStep (ecaColorComplement E) (!bL) (!bR) (fun j ↦ !(q j)) k = !(ecaStep E bL bR q k) := by
  rw [ecaStep_eq_rule, ecaStep_eq_rule]
  dsimp only [ecaColorComplement]
  split_ifs <;> simp

/-- Symmetry orbit `{E, reflect E, colorComplement E, reflectComplement E}` of an ECA rule. -/
@[expose] def ecaOrbit (E : ECA) : Finset ECA :=
  {E, ecaReflect E, ecaColorComplement E, ecaReflectComplement E}

/-- Symmetry equivalence relation on `ECA` (`main.tex:83`). -/
@[expose] def ecaEquiv (E₁ E₂ : ECA) : Prop :=
  E₂ ∈ ecaOrbit E₁

instance : DecidableRel ecaEquiv := fun E₁ E₂ ↦
  inferInstanceAs (Decidable (E₂ ∈ ecaOrbit E₁))

private theorem ecaReflect_ecaReflect (E : ECA) : ecaReflect (ecaReflect E) = E := by
  ext l c r; rfl

private theorem ecaColorComplement_invol (E : ECA) :
    ecaColorComplement (ecaColorComplement E) = E := by
  ext l c r; simp [ecaColorComplement]

private theorem ecaReflect_colorComplement_comm (E : ECA) :
    ecaReflect (ecaColorComplement E) = ecaColorComplement (ecaReflect E) := by
  ext l c r; rfl

private theorem ecaOrbit_reflect (E : ECA) : ecaOrbit (ecaReflect E) = ecaOrbit E := by
  ext X
  simp only [ecaOrbit, Finset.mem_insert, Finset.mem_singleton, ecaReflect_ecaReflect]
  have h1 : ecaColorComplement (ecaReflect E) = ecaReflectComplement E :=
    (ecaReflect_colorComplement_comm E).symm
  have h2 : ecaReflectComplement (ecaReflect E) = ecaColorComplement E := by
    rw [ecaReflectComplement, ← ecaReflect_colorComplement_comm, ecaReflect_ecaReflect]
  rw [h1, h2]
  tauto

private theorem ecaOrbit_colorComplement (E : ECA) :
    ecaOrbit (ecaColorComplement E) = ecaOrbit E := by
  ext X
  simp only [ecaOrbit, Finset.mem_insert, Finset.mem_singleton, ecaColorComplement_invol]
  have h1 : ecaReflect (ecaColorComplement E) = ecaReflectComplement E := rfl
  have h2 : ecaReflectComplement (ecaColorComplement E) = ecaReflect E := by
    rw [ecaReflectComplement, ecaColorComplement_invol]
  rw [h1, h2]
  tauto

private theorem ecaOrbit_reflectComplement (E : ECA) :
    ecaOrbit (ecaReflectComplement E) = ecaOrbit E := by
  rw [ecaReflectComplement, ecaOrbit_reflect, ecaOrbit_colorComplement]

/-- `ecaEquiv` is an equivalence relation on `ECA`. -/
theorem ecaEquiv_equivalence : Equivalence ecaEquiv where
  refl E := by simp [ecaEquiv, ecaOrbit]
  symm := by
    intro E₁ E₂ h
    simp only [ecaEquiv, ecaOrbit, Finset.mem_insert, Finset.mem_singleton] at h ⊢
    rcases h with rfl | rfl | rfl | rfl <;>
      simp [ecaReflect_ecaReflect, ecaColorComplement_invol, ecaReflectComplement,
        ecaReflect_colorComplement_comm]
  trans := by
    intro E₁ E₂ E₃ h12 h23
    have horb : ecaOrbit E₂ = ecaOrbit E₁ := by
      simp only [ecaEquiv, ecaOrbit, Finset.mem_insert, Finset.mem_singleton] at h12
      rcases h12 with rfl | rfl | rfl | rfl
      · rfl
      · exact ecaOrbit_reflect E₁
      · exact ecaOrbit_colorComplement E₁
      · exact ecaOrbit_reflectComplement E₁
    change E₃ ∈ ecaOrbit E₁
    exact horb ▸ h23

/-- Setoid of Wolfram ECA rules modulo left-right reflection and color complement. -/
@[expose] def ecaSetoid : Setoid ECA :=
  ⟨ecaEquiv, ecaEquiv_equivalence⟩

private theorem card_fix_of_param {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (T : α → α) (proj : α → β) (mk : β → α)
    (hmk_fix : ∀ b, T (mk b) = mk b) (hproj_mk : ∀ b, proj (mk b) = b)
    (hmk_proj : ∀ a, T a = a → mk (proj a) = a) :
    (Finset.univ.filter fun a : α ↦ T a = a).card = Fintype.card β := by
  rw [← Finset.card_univ]
  refine Finset.card_bij (fun a _ ↦ proj a) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
  · intro a₁ ha₁ a₂ ha₂ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
    rw [← hmk_proj a₁ ha₁, ← hmk_proj a₂ ha₂, h]
  · intro b _
    exact ⟨mk b, by simp [hmk_fix b], hproj_mk b⟩

private theorem card_fix_ecaReflect :
    (Finset.univ.filter fun E : ECA ↦ ecaReflect E = E).card = 64 := by
  let proj : ECA → ((Bool × Bool) × (Bool × Bool)) × (Bool × Bool) := fun E ↦
    (((E.rule false false false, E.rule false true false),
      (E.rule true false true, E.rule true true true)),
      (E.rule false false true, E.rule false true true))
  let mk : ((Bool × Bool) × (Bool × Bool)) × (Bool × Bool) → ECA :=
    fun ⟨⟨⟨a0, a1⟩, ⟨b0, b1⟩⟩, ⟨c0, c1⟩⟩ ↦
      ⟨fun l c r ↦
        match l, c, r with
        | false, false, false => a0 | false, true, false => a1
        | true, false, true => b0 | true, true, true => b1
        | false, false, true => c0 | true, false, false => c0
        | false, true, true => c1 | true, true, false => c1⟩
  have hcard := card_fix_of_param ecaReflect proj mk
    (by
      rintro ⟨⟨⟨a0, a1⟩, ⟨b0, b1⟩⟩, ⟨c0, c1⟩⟩
      ext l c r; cases l <;> cases c <;> cases r <;> rfl)
    (by rintro ⟨⟨⟨a0, a1⟩, ⟨b0, b1⟩⟩, ⟨c0, c1⟩⟩; rfl)
    (by
      intro E hE
      have h : ∀ l c r, E.rule r c l = E.rule l c r := fun l c r ↦
        congrFun (congrFun (congrFun (congrArg ECA.rule hE) l) c) r
      ext l c r; cases l <;> cases c <;> cases r <;> first | rfl | exact h _ _ _)
  simpa using hcard

private theorem card_fix_ecaColorComplement :
    (Finset.univ.filter fun E : ECA ↦ ecaColorComplement E = E).card = 16 := by
  let proj : ECA → (Bool × Bool) × (Bool × Bool) := fun E ↦
    ((E.rule false false false, E.rule false false true),
     (E.rule false true false, E.rule false true true))
  let mk : (Bool × Bool) × (Bool × Bool) → ECA := fun ⟨⟨a0, a1⟩, ⟨b0, b1⟩⟩ ↦
    ⟨fun l c r ↦
      match l, c, r with
      | false, false, false => a0 | false, false, true => a1
      | false, true, false => b0 | false, true, true => b1
      | true, false, false => !b1 | true, false, true => !b0
      | true, true, false => !a1 | true, true, true => !a0⟩
  have hcard := card_fix_of_param ecaColorComplement proj mk
    (by
      rintro ⟨⟨a0, a1⟩, ⟨b0, b1⟩⟩
      ext l c r; cases l <;> cases c <;> cases r <;> simp [mk, ecaColorComplement])
    (by rintro ⟨⟨a0, a1⟩, ⟨b0, b1⟩⟩; rfl)
    (by
      intro E hE
      ext l c r
      have hl : (!(E.rule (!l) (!c) (!r))) = E.rule l c r :=
        congrFun (congrFun (congrFun (congrArg ECA.rule hE) l) c) r
      cases l <;> cases c <;> cases r <;> first | rfl | exact hl)
  simpa using hcard

private theorem card_fix_ecaReflectComplement :
    (Finset.univ.filter fun E : ECA ↦ ecaReflect (ecaColorComplement E) = E).card = 16 := by
  let proj : ECA → (Bool × Bool) × (Bool × Bool) := fun E ↦
    ((E.rule false false false, E.rule false false true),
     (E.rule true false false, E.rule true false true))
  let mk : (Bool × Bool) × (Bool × Bool) → ECA := fun ⟨⟨a0, a1⟩, ⟨b0, b1⟩⟩ ↦
    ⟨fun l c r ↦
      match l, c, r with
      | false, false, false => a0 | false, false, true => a1
      | true, false, false => b0 | true, false, true => b1
      | false, true, false => !b1 | false, true, true => !a1
      | true, true, false => !b0 | true, true, true => !a0⟩
  have hcard := card_fix_of_param (fun E ↦ ecaReflect (ecaColorComplement E)) proj mk
    (by
      rintro ⟨⟨a0, a1⟩, ⟨b0, b1⟩⟩
      ext l c r; cases l <;> cases c <;> cases r <;> simp [mk, ecaReflect, ecaColorComplement])
    (by rintro ⟨⟨a0, a1⟩, ⟨b0, b1⟩⟩; rfl)
    (by
      intro E hE
      ext l c r
      have hl : (!(E.rule (!r) (!c) (!l))) = E.rule l c r :=
        congrFun (congrFun (congrFun (congrArg ECA.rule hE) l) c) r
      cases l <;> cases c <;> cases r <;> first | rfl | exact hl)
  simpa using hcard

/-- Number of distinct symmetry orbits of Wolfram ECA rules is 88 (`main.tex:83`). -/
theorem card_ecaOrbit_image :
    (Finset.univ.image ecaOrbit).card = 88 := by
  have hb := klein4_burnside ecaReflect ecaColorComplement
    ecaReflect_ecaReflect ecaColorComplement_invol ecaReflect_colorComplement_comm
  have horb : (fun x : ECA ↦
      ({x, ecaReflect x, ecaColorComplement x, ecaReflect (ecaColorComplement x)} :
        Finset ECA)) = ecaOrbit := rfl
  rw [horb, card_eca, card_fix_ecaReflect, card_fix_ecaColorComplement,
    card_fix_ecaReflectComplement] at hb
  omega

/-- Of the 256 Wolfram ECA rules, exactly 88 are computationally unique under reflection and
color complement (`main.tex:83`). -/
theorem card_eca_orbits : Nat.card (Quotient ecaSetoid) = 88 := by
  let f : Quotient ecaSetoid → {s // s ∈ Finset.univ.image ecaOrbit} :=
    Quotient.lift
      (fun E ↦ ⟨ecaOrbit E, Finset.mem_image_of_mem ecaOrbit (Finset.mem_univ E)⟩)
      (fun E₁ E₂ h ↦ Subtype.ext <| by
        change E₂ ∈ ecaOrbit E₁ at h
        simp only [ecaOrbit, Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl | rfl | rfl
        · rfl
        · exact (ecaOrbit_reflect E₁).symm
        · exact (ecaOrbit_colorComplement E₁).symm
        · exact (ecaOrbit_reflectComplement E₁).symm)
  have hbij : Function.Bijective f := by
    constructor
    · intro q₁ q₂ h
      induction q₁ using Quotient.ind with
      | _ E₁ =>
        induction q₂ using Quotient.ind with
        | _ E₂ =>
          have hEq : ecaOrbit E₁ = ecaOrbit E₂ := congrArg Subtype.val h
          apply Quotient.sound
          change E₂ ∈ ecaOrbit E₁
          rw [hEq]
          simp [ecaOrbit]
    · rintro ⟨s, hs⟩
      rcases Finset.mem_image.mp hs with ⟨E, _, rfl⟩
      exact ⟨Quotient.mk ecaSetoid E, rfl⟩
  rw [Nat.card_eq_of_bijective f hbij, Nat.card_eq_fintype_card, Fintype.card_coe,
    card_ecaOrbit_image]

/-- Color complement swaps Rule 90 ↔ Rule 165 and Rule 128 ↔ Rule 254 (`Table 2`). -/
theorem eca_colorComplement_table2 :
    ecaColorComplement rule90 = rule165 ∧
    ecaColorComplement rule165 = rule90 ∧
    ecaColorComplement rule128 = rule254 ∧
    ecaColorComplement rule254 = rule128 := by
  decide

/-! ### 6. State-Message Transposition (Section 3.4, Fig. 17) -/

/-- State-message transposition of an elementary FSM (`main.tex:409-418`):
treats messages (inputs and outputs) as states (`S0 ↔ 0`, `S1 ↔ 1`) and states (source and
destination nodes) as messages: `δ^T(i, q) = φ(q, i)` and `φ^T(i, q) = δ(q, i)`. -/
@[expose] def transpose (M : ElemFSM) : ElemFSM where
  delta i q := M.phi q i
  phi i q := M.delta q i

/-- State-message transposition is an involution. -/
@[simp]
theorem transpose_transpose (M : ElemFSM) : transpose (transpose M) = M := by
  ext i q <;> rfl

/-- Transposing `M45` produces `M54` (`main.tex:409, Fig. 17`). -/
theorem transpose_m45_eq_m54 : transpose m45 = m54 := by
  decide

/-- Transposing `M54` produces `M45` (`main.tex:409, Fig. 17`). -/
theorem transpose_m54_eq_m45 : transpose m54 = m45 := by
  decide

/-- `M60` transposes into itself (`main.tex:409` footnote). -/
theorem transpose_m60_eq_m60 : transpose m60 = m60 := by
  decide

/-- Transposing `M44` produces `M52` (not `M44`, `main.tex:409` footnote). -/
theorem transpose_m44_eq_m52 : transpose m44 = m52 := by
  decide

end Papers.arxiv_2505_07186
