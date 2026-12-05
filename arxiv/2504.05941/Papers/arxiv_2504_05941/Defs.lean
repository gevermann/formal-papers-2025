module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kang Tong, Christian Grussler, Michelle S.
   Chong, "Self-sustained oscillations in discrete-time relay feedback systems",
   arXiv:2504.05941, https://arxiv.org/abs/2504.05941. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2504_05941/README.md.
-/

public import PaperLib.Analysis.SignRegularity.CyclicUnimodal
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Data.Fin.Basic

/-!
# Core Definitions and Carrier Bridges for Discrete-Time Relay Feedback Systems

Core definitions and API for Kang Tong, Christian Grussler, and Michelle S. Chong,
*Self-sustained oscillations in discrete-time relay feedback systems* (`arXiv:2504.05941`):

* Ideal relay function `relay`, vector sign map `relayVec`, and sign-count functionals
  `posCount` (`P_p`), `negCount` (`P_n`), and `zeroCount` (`P_z`).
* Bounded `P`-periodic sequences `IsPeriodicBounded` (`ℓ_∞(P)`), single-period truncations
  `truncation` (`x^P`), periodic extensions `periodicExt`, convolution operator `conv`,
  periodic summation `periodicSum`, transfer function `transferFun`, and the circulant
  representation `(conv g u)^P = H_{overline{g}^P} u^P = H_{u^P} overline{g}^P`.
* Assumption `IsMonoDecImpulse`, discrete convexity `IsConvexImpulse`,
  Definition `IsSelfOscillation`, Assumption
  `IsUnimodalOscillationPattern`, and delayed closed-loop
  oscillations `IsDelayedSelfOscillation` (`\eqref{eq:dt_rfs_with_delay}`).

## Source correspondence

* `main.tex`:
  - Section 2 (`sec:prelim`, `main.tex:84-168`) -> `relay`, `posCount`, `negCount`, `zeroCount`,
    `truncation`, `IsPeriodicBounded`, `conv`, `periodicSum`, `transferFun`, and circulant
    identities
  - Assumption `ass:mono_dec_g` (`main.tex:178-180`) -> `IsMonoDecImpulse`
  - Definition `def:osci_orig` (`main.tex:200-202`) -> `IsSelfOscillation`
  - Assumption `ass:osci_constr_1` (`main.tex:206-211`) -> `IsUnimodalOscillationPattern`
  - Delay system (`main.tex:278-290`) -> `IsDelayedSelfOscillation` and matrix form `(8)`
  - Convexity on support (`main.tex:90`, `510`) -> `IsConvexImpulse`

## Formalization Notes

None in the definitions collected in this file.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2504_05941

/-! ### 1. Ideal Relay / Sign Function and Entry Sign Counts -/

section RelayAndCounts

/-- The ideal relay (sign) function `ℝ → ℝ`, taking `-1` on `t < 0`, `0` at `t = 0`, and `+1` on
`0 < t`. -/
noncomputable def relay (t : ℝ) : ℝ := (SignType.sign t : ℝ)

theorem relay_def (t : ℝ) : relay t = (SignType.sign t : ℝ) := by unfold relay; rfl

@[simp]
theorem relay_of_pos {t : ℝ} (ht : 0 < t) : relay t = 1 := by
  simp [relay, sign_eq_one_iff.mpr ht]

@[simp]
theorem relay_of_neg {t : ℝ} (ht : t < 0) : relay t = -1 := by
  simp [relay, sign_eq_neg_one_iff.mpr ht]

@[simp]
theorem relay_zero : relay 0 = 0 := by simp [relay]

/-- Indicator-function expression matching `-1_{ℝ_{<0}} + 1_{ℝ_{>0}}`. -/
theorem relay_eq_indicator (t : ℝ) :
    relay t = -Set.indicator (Set.Iio (0 : ℝ)) 1 t +
      Set.indicator (Set.Ioi (0 : ℝ)) 1 t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [relay_of_neg ht, Set.indicator_of_mem (Set.mem_Iio.mpr ht),
      Set.indicator_of_notMem (Set.notMem_Ioi.mpr ht.le), Pi.one_apply, add_zero]
  · simp
  · rw [relay_of_pos ht, Set.indicator_of_notMem (Set.notMem_Iio.mpr ht.le),
      Set.indicator_of_mem (Set.mem_Ioi.mpr ht), Pi.one_apply, neg_zero, zero_add]

@[simp]
theorem relay_neg (t : ℝ) : relay (-t) = -relay t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · simp [ht, neg_pos.mpr ht]
  · simp
  · simp [ht, neg_neg_of_pos ht]

theorem abs_relay_le_one (t : ℝ) : |relay t| ≤ 1 := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · simp [ht]
  · simp
  · simp [ht]

theorem norm_relay_le_one (t : ℝ) : ‖relay t‖ ≤ 1 := by
  simpa [Real.norm_eq_abs] using abs_relay_le_one t

@[simp]
theorem relay_eq_zero_iff {t : ℝ} : relay t = 0 ↔ t = 0 := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · simp [ht, ht.ne]
  · simp
  · simp [ht, ht.ne']

@[simp]
theorem sign_relay (t : ℝ) : SignType.sign (relay t) = SignType.sign t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · simp [ht, sign_eq_neg_one_iff.mpr ht]
  · simp
  · simp [ht, sign_eq_one_iff.mpr ht]

theorem relay_pos_iff {t : ℝ} : 0 < relay t ↔ 0 < t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [relay_of_neg ht]
    constructor <;> intro h <;> linarith
  · simp
  · simp [ht]

theorem relay_neg_iff {t : ℝ} : relay t < 0 ↔ t < 0 := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · simp [ht]
  · simp
  · rw [relay_of_pos ht]
    constructor <;> intro h <;> linarith

/-- Entrywise ideal relay / sign applied to a vector `Fin n → ℝ`. -/
noncomputable def relayVec {n : ℕ} (v : Fin n → ℝ) : Fin n → ℝ := fun i ↦ relay (v i)

theorem relayVec_def {n : ℕ} (v : Fin n → ℝ) : relayVec v = fun i ↦ relay (v i) := by
  unfold relayVec; rfl

@[simp]
theorem relayVec_apply {n : ℕ} (v : Fin n → ℝ) (i : Fin n) : relayVec v i = relay (v i) := by
  unfold relayVec; rfl

@[simp]
theorem relayVec_neg {n : ℕ} (v : Fin n → ℝ) : relayVec (-v) = -relayVec v := by
  ext i; simp

theorem relayVec_comp_finRotate_pow {n : ℕ} (v : Fin n → ℝ) (k : ℕ) :
    relayVec (v ∘ ⇑(finRotate n ^ k)) = relayVec v ∘ ⇑(finRotate n ^ k) := by
  ext i; simp

@[simp]
theorem cyclicWeakSignChanges_relayVec {n : ℕ} (v : Fin n → ℝ) :
    Matrix.cyclicWeakSignChanges (relayVec v) = Matrix.cyclicWeakSignChanges v := by
  simp only [Matrix.cyclicWeakSignChanges_def]
  congr 1
  ext k
  have hlist :
      List.ofFn (relayVec v ∘ ⇑(finRotate n ^ k.1)) ++ [relayVec v k] =
        (List.ofFn (v ∘ ⇑(finRotate n ^ k.1)) ++ [v k]).map relay := by
    simp [List.map_ofFn, Function.comp_def, relayVec]
  rw [hlist, List.signVariations_map sign_relay]

@[simp]
theorem cyclicStrongSignChanges_relayVec {n : ℕ} (v : Fin n → ℝ) :
    Matrix.cyclicStrongSignChanges (relayVec v) = Matrix.cyclicStrongSignChanges v := by
  classical
  simp only [Matrix.cyclicStrongSignChanges_def]
  have hfilt : (Finset.univ.filter (Matrix.IsSignCompletion (relayVec v))) =
      Finset.univ.filter (Matrix.IsSignCompletion v) := by
    ext s
    simp [Matrix.isSignCompletion_def, relayVec]
  rw [hfilt]

/-- Number of strictly positive entries `P_p(v)` of `v : Fin n → ℝ`. -/
noncomputable def posCount {n : ℕ} (v : Fin n → ℝ) : ℕ :=
  Nat.card {i : Fin n // 0 < v i}

theorem posCount_def {n : ℕ} (v : Fin n → ℝ) [DecidablePred fun i : Fin n ↦ 0 < v i] :
    posCount v = (Finset.univ.filter fun i : Fin n ↦ 0 < v i).card := by
  unfold posCount
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Number of strictly negative entries `P_n(v)` of `v : Fin n → ℝ`. -/
noncomputable def negCount {n : ℕ} (v : Fin n → ℝ) : ℕ :=
  Nat.card {i : Fin n // v i < 0}

theorem negCount_def {n : ℕ} (v : Fin n → ℝ) [DecidablePred fun i : Fin n ↦ v i < 0] :
    negCount v = (Finset.univ.filter fun i : Fin n ↦ v i < 0).card := by
  unfold negCount
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Number of zero entries `P_z(v)` of `v : Fin n → ℝ`. -/
noncomputable def zeroCount {n : ℕ} (v : Fin n → ℝ) : ℕ :=
  Nat.card {i : Fin n // v i = 0}

theorem zeroCount_def {n : ℕ} (v : Fin n → ℝ) [DecidablePred fun i : Fin n ↦ v i = 0] :
    zeroCount v = (Finset.univ.filter fun i : Fin n ↦ v i = 0).card := by
  unfold zeroCount
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem posCount_add_negCount_add_zeroCount {n : ℕ} (v : Fin n → ℝ) :
    posCount v + negCount v + zeroCount v = n := by
  classical
  rw [posCount_def, negCount_def, zeroCount_def]
  let P := Finset.univ.filter fun i : Fin n ↦ 0 < v i
  let N := Finset.univ.filter fun i : Fin n ↦ v i < 0
  let Z := Finset.univ.filter fun i : Fin n ↦ v i = 0
  have hPN : Disjoint P N := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
  have hPZ : Disjoint P Z := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1.ne' h2
  have hNZ : Disjoint N Z := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1.ne h2
  have hPNZ : Disjoint (P ∪ N) Z := Finset.disjoint_union_left.mpr ⟨hPZ, hNZ⟩
  have huniv : P ∪ N ∪ Z = Finset.univ := by
    ext i
    simp only [P, N, Z, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases lt_trichotomy (v i) 0 with h | h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
    · exact Or.inl (Or.inl h)
  change P.card + N.card + Z.card = n
  rw [← Finset.card_union_of_disjoint hPN, ← Finset.card_union_of_disjoint hPNZ, huniv,
    Finset.card_fin]

@[simp]
theorem posCount_neg {n : ℕ} (v : Fin n → ℝ) : posCount (-v) = negCount v := by
  classical
  rw [posCount_def, negCount_def]
  congr 1
  ext i
  simp

@[simp]
theorem negCount_neg {n : ℕ} (v : Fin n → ℝ) : negCount (-v) = posCount v := by
  classical
  rw [negCount_def, posCount_def]
  congr 1
  ext i
  simp

@[simp]
theorem zeroCount_neg {n : ℕ} (v : Fin n → ℝ) : zeroCount (-v) = zeroCount v := by
  classical
  rw [zeroCount_def, zeroCount_def]
  congr 1
  ext i
  simp

private lemma card_filter_comp_finRotate_pow {n : ℕ} (p : ℝ → Prop) [DecidablePred p]
    (v : Fin n → ℝ) (k : ℕ) :
    (Finset.univ.filter fun i : Fin n ↦ p ((v ∘ ⇑(finRotate n ^ k)) i)).card =
      (Finset.univ.filter fun i : Fin n ↦ p (v i)).card := by
  refine Finset.card_bij (fun i _ ↦ (finRotate n ^ k) i) ?_ ?_ ?_
  · intro i hi
    simpa using hi
  · intro i _ j _ hij
    exact (finRotate n ^ k).injective hij
  · intro j hj
    refine ⟨(finRotate n ^ k).symm j, ?_, by simp⟩
    simpa using hj

@[simp]
theorem posCount_comp_finRotate_pow {n : ℕ} (v : Fin n → ℝ) (k : ℕ) :
    posCount (v ∘ ⇑(finRotate n ^ k)) = posCount v := by
  classical
  rw [posCount_def, posCount_def]
  exact card_filter_comp_finRotate_pow (fun x ↦ 0 < x) v k

@[simp]
theorem negCount_comp_finRotate_pow {n : ℕ} (v : Fin n → ℝ) (k : ℕ) :
    negCount (v ∘ ⇑(finRotate n ^ k)) = negCount v := by
  classical
  rw [negCount_def, negCount_def]
  exact card_filter_comp_finRotate_pow (fun x ↦ x < 0) v k

@[simp]
theorem zeroCount_comp_finRotate_pow {n : ℕ} (v : Fin n → ℝ) (k : ℕ) :
    zeroCount (v ∘ ⇑(finRotate n ^ k)) = zeroCount v := by
  classical
  rw [zeroCount_def, zeroCount_def]
  exact card_filter_comp_finRotate_pow (fun x ↦ x = 0) v k

@[simp]
theorem posCount_relayVec {n : ℕ} (v : Fin n → ℝ) : posCount (relayVec v) = posCount v := by
  classical
  rw [posCount_def, posCount_def]
  congr 1
  ext i
  simp [relayVec_apply, relay_pos_iff]

@[simp]
theorem negCount_relayVec {n : ℕ} (v : Fin n → ℝ) : negCount (relayVec v) = negCount v := by
  classical
  rw [negCount_def, negCount_def]
  congr 1
  ext i
  simp [relayVec_apply, relay_neg_iff]

@[simp]
theorem zeroCount_relayVec {n : ℕ} (v : Fin n → ℝ) : zeroCount (relayVec v) = zeroCount v := by
  classical
  rw [zeroCount_def, zeroCount_def]
  congr 1
  ext i
  simp [relayVec_apply]

theorem sum_relayVec_eq_posCount_sub_negCount {n : ℕ} (v : Fin n → ℝ) :
    ∑ i : Fin n, relayVec v i = (posCount v : ℝ) - (negCount v : ℝ) := by
  classical
  have hpart : ∀ i : Fin n, relayVec v i =
      (if 0 < v i then (1 : ℝ) else 0) - (if v i < 0 then (1 : ℝ) else 0) := fun i ↦ by
    rcases lt_trichotomy (v i) 0 with h | h | h
    · simp [relayVec_apply, h, not_lt_of_gt h]
    · simp [relayVec_apply, h]
    · simp [relayVec_apply, h, not_lt_of_gt h]
  simp_rw [hpart, Finset.sum_sub_distrib, Finset.sum_boole, posCount_def, negCount_def]

end RelayAndCounts

/-! ### 2. Periodic Sequences, Truncations, and Convolution Operators -/

section PeriodicAndConvolution

/-- Single-period truncation `x^P = [x(0), ..., x(P - 1)]^T` of `x : ℤ → ℝ`. -/
def truncation (P : ℕ) (x : ℤ → ℝ) : Fin P → ℝ := fun i ↦ x (i : ℤ)

theorem truncation_def (P : ℕ) (x : ℤ → ℝ) :
    truncation P x = fun i : Fin P ↦ x (i : ℤ) := by
  unfold truncation; rfl

@[simp]
theorem truncation_apply (P : ℕ) (x : ℤ → ℝ) (i : Fin P) : truncation P x i = x (i : ℤ) := by
  unfold truncation; rfl

@[simp]
theorem truncation_neg (P : ℕ) (x : ℤ → ℝ) : truncation P (-x) = -truncation P x := by
  ext i; simp

@[simp]
theorem truncation_add (P : ℕ) (x y : ℤ → ℝ) :
    truncation P (x + y) = truncation P x + truncation P y := by
  ext i; simp

@[simp]
theorem truncation_sub (P : ℕ) (x y : ℤ → ℝ) :
    truncation P (x - y) = truncation P x - truncation P y := by
  ext i; simp

@[simp]
theorem truncation_smul (P : ℕ) (c : ℝ) (x : ℤ → ℝ) :
    truncation P (c • x) = c • truncation P x := by
  ext i; simp

theorem relayVec_truncation (P : ℕ) (x : ℤ → ℝ) :
    relayVec (truncation P x) = truncation P (fun t ↦ relay (x t)) := by
  ext i; simp

/-- Bounded `P`-periodic sequences `ℓ_∞(P)` (`P > 0`). -/
def IsPeriodicBounded (P : ℕ) (x : ℤ → ℝ) : Prop :=
  0 < P ∧ Function.Periodic x (P : ℤ) ∧ Memℓp x ⊤

theorem isPeriodicBounded_def (P : ℕ) (x : ℤ → ℝ) :
    IsPeriodicBounded P x ↔ 0 < P ∧ Function.Periodic x (P : ℤ) ∧ Memℓp x ⊤ := Iff.rfl

private lemma periodic_add_zsmul {α β : Type*} [AddCommGroup α] {f : α → β} {c : α}
    (hf : Function.Periodic f c) (k : ℤ) (x : α) : f (x + k • c) = f x := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have heq : x + ((k : ℤ) + 1) • c = (x + (k : ℤ) • c) + c := by
      rw [add_smul, one_smul, add_assoc]
    rw [heq]
    exact (hf (x + (k : ℤ) • c)).trans ih
  | pred k ih =>
    have hstep := hf (x + (-(k : ℤ) - 1) • c)
    have heq : x + (-(k : ℤ) - 1) • c + c = x + (-(k : ℤ)) • c := by
      rw [add_assoc, sub_smul, one_smul, sub_add_cancel]
    rw [heq] at hstep
    exact hstep.symm.trans ih

private lemma periodic_add_mul {x : ℤ → ℝ} {P : ℕ} (hx : Function.Periodic x (P : ℤ))
    (t m : ℤ) : x (t + m * (P : ℤ)) = x t := by
  simpa [zsmul_eq_mul] using periodic_add_zsmul hx m t

theorem periodic_eq_mod {x : ℤ → ℝ} {P : ℕ}
    (hx : Function.Periodic x (P : ℤ)) (t : ℤ) :
    x t = x (t % (P : ℤ)) := by
  have hdiv : t = t % (P : ℤ) + (t / (P : ℤ)) * (P : ℤ) := by
    have h := Int.mul_ediv_add_emod t (P : ℤ)
    linarith
  conv_lhs => rw [hdiv]
  exact periodic_add_mul hx (t % (P : ℤ)) (t / (P : ℤ))

private lemma intMod_lt {P : ℕ} (hP : 0 < P) (t : ℤ) : (t % (P : ℤ)).toNat < P := by
  have hP0 : (0 : ℤ) < (P : ℤ) := by exact_mod_cast hP
  have hlt := Int.emod_lt_of_pos t hP0
  have hnn := Int.emod_nonneg t hP0.ne'
  exact (Int.toNat_lt hnn).mpr (by exact_mod_cast hlt)

theorem memℓp_infty_of_periodic {P : ℕ} (hP : 0 < P) {x : ℤ → ℝ}
    (hx : Function.Periodic x (P : ℤ)) : Memℓp x ⊤ := by
  have : Nonempty (Fin P) := ⟨⟨0, hP⟩⟩
  refine memℓp_infty ⟨Finset.univ.sup' Finset.univ_nonempty (fun i : Fin P ↦ |x (i : ℤ)|), ?_⟩
  rintro _ ⟨t, rfl⟩
  dsimp only
  rw [Real.norm_eq_abs, periodic_eq_mod hx t]
  have hP0 : (P : ℤ) ≠ 0 := by exact_mod_cast hP.ne'
  have hnn : 0 ≤ t % (P : ℤ) := Int.emod_nonneg t hP0
  let i : Fin P := ⟨(t % (P : ℤ)).toNat, intMod_lt hP t⟩
  have hi : (i : ℤ) = t % (P : ℤ) := by simp [i, Int.toNat_of_nonneg hnn]
  rw [← hi]
  exact Finset.le_sup' (fun j : Fin P ↦ |x (j : ℤ)|) (Finset.mem_univ i)

theorem isPeriodicBounded_of_periodic {P : ℕ} (hP : 0 < P) {x : ℤ → ℝ}
    (hx : Function.Periodic x (P : ℤ)) : IsPeriodicBounded P x :=
  ⟨hP, hx, memℓp_infty_of_periodic hP hx⟩

theorem IsPeriodicBounded.pos_period {P : ℕ} {x : ℤ → ℝ} (hx : IsPeriodicBounded P x) :
    0 < P := hx.1

theorem IsPeriodicBounded.periodic {P : ℕ} {x : ℤ → ℝ} (hx : IsPeriodicBounded P x) :
    Function.Periodic x (P : ℤ) := hx.2.1

theorem IsPeriodicBounded.memℓp {P : ℕ} {x : ℤ → ℝ} (hx : IsPeriodicBounded P x) :
    Memℓp x ⊤ := hx.2.2

theorem IsPeriodicBounded.neg {P : ℕ} {x : ℤ → ℝ} (hx : IsPeriodicBounded P x) :
    IsPeriodicBounded P (-x) :=
  isPeriodicBounded_of_periodic hx.pos_period fun t ↦ by simp [hx.periodic t]

/-- Periodic extension `ℤ → ℝ` of a finite period vector `v : Fin P → ℝ` (`0 < P`). -/
def periodicExt {P : ℕ} (hP : 0 < P) (v : Fin P → ℝ) : ℤ → ℝ :=
  fun t ↦ v ⟨(t % (P : ℤ)).toNat, intMod_lt hP t⟩

theorem periodicExt_apply {P : ℕ} (hP : 0 < P) (v : Fin P → ℝ) (t : ℤ)
    (h : (t % (P : ℤ)).toNat < P) :
    periodicExt hP v t = v ⟨(t % (P : ℤ)).toNat, h⟩ := by
  unfold periodicExt; rfl

theorem periodic_periodicExt {P : ℕ} (hP : 0 < P) (v : Fin P → ℝ) :
    Function.Periodic (periodicExt hP v) (P : ℤ) := by
  intro t
  rw [periodicExt_apply hP v (t + (P : ℤ)) (intMod_lt hP _),
    periodicExt_apply hP v t (intMod_lt hP _)]
  simp only [Int.add_emod_right]

theorem isPeriodicBounded_periodicExt {P : ℕ} (hP : 0 < P) (v : Fin P → ℝ) :
    IsPeriodicBounded P (periodicExt hP v) :=
  isPeriodicBounded_of_periodic hP (periodic_periodicExt hP v)

@[simp]
theorem truncation_periodicExt {P : ℕ} (hP : 0 < P) (v : Fin P → ℝ) :
    truncation P (periodicExt hP v) = v := by
  ext i
  rw [truncation_apply, periodicExt_apply hP v (i : ℤ) (intMod_lt hP _)]
  congr 1
  ext
  change ((i : ℤ) % (P : ℤ)).toNat = i.1
  have hlt : (i : ℤ) < (P : ℤ) := by exact_mod_cast i.2
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) hlt]
  exact Int.toNat_natCast i.1

theorem truncation_shift_add {P : ℕ} {x : ℤ → ℝ}
    (hx : Function.Periodic x (P : ℤ)) (k : ℕ) :
    truncation P (fun t ↦ x (t + (k : ℤ))) = truncation P x ∘ ⇑(finRotate P ^ k) := by
  ext i
  simp only [truncation_apply, Function.comp_apply, Fin.coe_finRotate_pow]
  rw [periodic_eq_mod hx ((i : ℤ) + (k : ℤ))]
  congr 1

theorem truncation_shift_sub {P : ℕ} {x : ℤ → ℝ}
    (hx : Function.Periodic x (P : ℤ)) (k : ℕ) :
    truncation P (fun t ↦ x (t - (k : ℤ))) =
      (Matrix.cyclicBackShiftMatrix P ℝ ^ k) *ᵥ truncation P x := by
  ext i
  rw [Matrix.cyclicBackShiftMatrix_pow_mulVec]
  simp only [truncation_apply]
  set hj := (finRotate P ^ k).symm i
  rw [periodic_eq_mod hx ((i : ℤ) - (k : ℤ)), periodic_eq_mod hx (hj.1 : ℤ)]
  congr 1
  have hsymm : ((finRotate P ^ k) hj).1 = i.1 := by
    change ((finRotate P ^ k) ((finRotate P ^ k).symm i)).1 = i.1
    simp
  rw [Fin.coe_finRotate_pow] at hsymm
  have hcong : ((i : ℤ) - (k : ℤ)) ≡ (hj.1 : ℤ) [ZMOD (P : ℤ)] := by
    have hz : ((hj.1 : ℤ) + (k : ℤ)) % (P : ℤ) = (i : ℤ) := by
      have h1 : (i : ℤ) = ((i.1 : ℕ) : ℤ) := rfl
      have h2 : (i.1 : ℤ) = ((hj.1 + k) % P : ℕ) := by exact_mod_cast hsymm.symm
      rw [h1, h2]
      push_cast
      rfl
    have hmod := Int.mul_ediv_add_emod ((hj.1 : ℤ) + (k : ℤ)) (P : ℤ)
    rw [hz] at hmod
    rw [Int.ModEq, Int.emod_eq_emod_iff_emod_sub_eq_zero]
    exact Int.emod_eq_zero_of_dvd ⟨-(((hj.1 : ℤ) + (k : ℤ)) / (P : ℤ)), by linarith⟩
  exact hcong

private lemma summable_abs_of_memℓp_one {g : ℤ → ℝ} (hg : Memℓp g 1) :
    Summable fun t : ℤ ↦ |g t| := by
  have hg' := (memℓp_gen_iff (ENNReal.toReal_one.symm ▸ zero_lt_one)).mp hg
  simpa [ENNReal.toReal_one, Real.norm_eq_abs] using hg'

/-- Discrete-time convolution `\mathcal{C}_g(u)(t) = \sum_{\tau \in \mathbb{Z}} g(t - \tau) u(\tau)`
for `g, u : ℤ → ℝ`. -/
noncomputable def conv (g u : ℤ → ℝ) (t : ℤ) : ℝ :=
  ∑' τ : ℤ, g (t - τ) * u τ

theorem conv_def (g u : ℤ → ℝ) (t : ℤ) : conv g u t = ∑' τ : ℤ, g (t - τ) * u τ := by
  unfold conv; rfl

theorem summable_abs_conv {g u : ℤ → ℝ} (hg : Memℓp g 1) (hu : Memℓp u ⊤) (t : ℤ) :
    Summable fun τ : ℤ ↦ |g (t - τ) * u τ| := by
  obtain ⟨C, hC⟩ := memℓp_infty_iff.mp hu
  have hg_abs : Summable fun τ : ℤ ↦ |g (t - τ)| := by
    let e : ℤ ≃ ℤ := Equiv.subLeft t
    have : (fun τ : ℤ ↦ |g (t - τ)|) = (fun s : ℤ ↦ |g s|) ∘ e := rfl
    rw [this]
    exact e.summable_iff.mpr (summable_abs_of_memℓp_one hg)
  refine Summable.of_norm_bounded (hg_abs.mul_right C) fun τ ↦ ?_
  have hle : |u τ| ≤ C := by simpa only [Real.norm_eq_abs] using hC ⟨τ, rfl⟩
  simp only [Real.norm_eq_abs, abs_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)

theorem summable_conv {g u : ℤ → ℝ} (hg : Memℓp g 1) (hu : Memℓp u ⊤) (t : ℤ) :
    Summable fun τ : ℤ ↦ g (t - τ) * u τ :=
  (summable_abs_conv hg hu t).of_abs

theorem memℓp_infty_conv {g u : ℤ → ℝ} (hg : Memℓp g 1) (hu : Memℓp u ⊤) :
    Memℓp (conv g u) ⊤ := by
  obtain ⟨C, hC⟩ := memℓp_infty_iff.mp hu
  have hg_abs := summable_abs_of_memℓp_one hg
  refine memℓp_infty ⟨C * ∑' s : ℤ, |g s|, ?_⟩
  rintro _ ⟨t, rfl⟩
  dsimp only
  rw [Real.norm_eq_abs, conv_def]
  calc
    |∑' τ : ℤ, g (t - τ) * u τ| ≤ ∑' τ : ℤ, |g (t - τ) * u τ| := by
      simpa only [Real.norm_eq_abs] using
        norm_tsum_le_tsum_norm (f := fun τ : ℤ ↦ g (t - τ) * u τ)
          (by simpa only [Real.norm_eq_abs] using summable_abs_conv hg hu t)
    _ ≤ ∑' τ : ℤ, C * |g (t - τ)| := by
      refine (summable_abs_conv hg hu t).tsum_le_tsum (fun τ ↦ ?_) ?_
      · have hle : |u τ| ≤ C := by simpa only [Real.norm_eq_abs] using hC ⟨τ, rfl⟩
        rw [abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
      · let e : ℤ ≃ ℤ := Equiv.subLeft t
        exact (e.summable_iff.mpr hg_abs).mul_left C
    _ = C * ∑' τ : ℤ, |g (t - τ)| := tsum_mul_left
    _ = C * ∑' s : ℤ, |g s| := by
      congr 1
      let e : ℤ ≃ ℤ := Equiv.subLeft t
      exact e.tsum_eq fun s ↦ |g s|

theorem conv_neg_right (g u : ℤ → ℝ) (t : ℤ) : conv g (-u) t = -conv g u t := by
  simp [conv_def, tsum_neg]

theorem conv_shift_right (g u : ℤ → ℝ) (d t : ℤ) :
    conv (fun s ↦ g (s - d)) u t = conv g u (t - d) := by
  simp only [conv_def]
  congr 1; ext τ; ring_nf

theorem conv_shift_input (g u : ℤ → ℝ) (d t : ℤ) :
    conv g (fun s ↦ u (s + d)) t = conv g u (t + d) := by
  simp only [conv_def]
  let e : ℤ ≃ ℤ := Equiv.addRight d
  have h1 : (fun τ : ℤ ↦ g (t - τ) * u (τ + d)) =
      (fun τ' : ℤ ↦ g (t + d - τ') * u τ') ∘ e := by
    ext τ
    simp only [Function.comp_apply, e, Equiv.coe_addRight]
    congr 2; ring
  rw [h1]
  exact e.tsum_eq fun τ' ↦ g (t + d - τ') * u τ'

/-- Periodic summation `\overline{g}(t) = \sum_{m \in \mathbb{Z}} g(t + m P)` for `g ∈ ℓ₁`. -/
noncomputable def periodicSum (g : ℤ → ℝ) (P : ℕ) (t : ℤ) : ℝ :=
  ∑' m : ℤ, g (t + m * (P : ℤ))

theorem periodicSum_def (g : ℤ → ℝ) (P : ℕ) (t : ℤ) :
    periodicSum g P t = ∑' m : ℤ, g (t + m * (P : ℤ)) := by
  unfold periodicSum; rfl

theorem summable_abs_periodicSum {g : ℤ → ℝ} (hg : Memℓp g 1) {P : ℕ} (hP : 0 < P) (t : ℤ) :
    Summable fun m : ℤ ↦ |g (t + m * (P : ℤ))| := by
  let f : ℤ → ℤ := fun m ↦ t + m * (P : ℤ)
  have hfinj : Function.Injective f := fun m₁ m₂ h ↦ by
    have hP0 : (P : ℤ) ≠ 0 := by omega
    have hm : m₁ * (P : ℤ) = m₂ * (P : ℤ) := add_left_cancel h
    exact mul_right_cancel₀ hP0 hm
  exact (summable_abs_of_memℓp_one hg).comp_injective hfinj

theorem summable_periodicSum {g : ℤ → ℝ} (hg : Memℓp g 1) {P : ℕ} (hP : 0 < P) (t : ℤ) :
    Summable fun m : ℤ ↦ g (t + m * (P : ℤ)) :=
  (summable_abs_periodicSum hg hP t).of_abs

theorem periodic_periodicSum (g : ℤ → ℝ) (P : ℕ) :
    Function.Periodic (periodicSum g P) (P : ℤ) := by
  intro t
  simp only [periodicSum_def]
  let e : ℤ ≃ ℤ := Equiv.addRight 1
  have h1 : (fun m : ℤ ↦ g (t + (P : ℤ) + m * (P : ℤ))) =
      (fun m' : ℤ ↦ g (t + m' * (P : ℤ))) ∘ e := by
    ext m
    simp [e, add_mul, add_assoc, add_comm]
  rw [h1]
  exact e.tsum_eq fun m' ↦ g (t + m' * (P : ℤ))

theorem periodicSum_shift (g : ℤ → ℝ) (P : ℕ) (d t : ℤ) :
    periodicSum (fun s ↦ g (s - d)) P t = periodicSum g P (t - d) := by
  simp [periodicSum_def, sub_add_eq_add_sub]

private def intModDivEquiv (P : ℕ) (hP : 0 < P) : ℤ ≃ Fin P × ℤ where
  toFun τ := (⟨(τ % (P : ℤ)).toNat, intMod_lt hP τ⟩, τ / (P : ℤ))
  invFun p := p.2 * (P : ℤ) + (p.1 : ℤ)
  left_inv τ := by
    have hnn : 0 ≤ τ % (P : ℤ) := Int.emod_nonneg τ (by omega)
    dsimp only
    rw [Int.toNat_of_nonneg hnn]
    linarith [Int.mul_ediv_add_emod τ (P : ℤ)]
  right_inv p := by
    ext
    · dsimp only
      have hj_nn : (0 : ℤ) ≤ (p.1 : ℤ) := Int.natCast_nonneg _
      have hj_lt : (p.1 : ℤ) < (P : ℤ) := by exact_mod_cast p.1.2
      rw [Int.mul_add_emod_self_right, Int.emod_eq_of_lt hj_nn hj_lt]
      simp
    · dsimp only
      have hj_nn : (0 : ℤ) ≤ (p.1 : ℤ) := Int.natCast_nonneg _
      have hj_lt : (p.1 : ℤ) < (P : ℤ) := by exact_mod_cast p.1.2
      rw [add_comm, Int.add_mul_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt hj_nn hj_lt,
        zero_add]

/-- Equation (4): `C_g(u)(t) = ∑_{j=0}^{P-1} u(j) * \overline{g}(t - j)` for `g ∈ ℓ₁`,
`u ∈ ℓ_∞(P)`. -/
theorem conv_eq_sum_periodicSum {g u : ℤ → ℝ} (hg : Memℓp g 1) {P : ℕ} (hP : 0 < P)
    (hu : Function.Periodic u (P : ℤ)) (t : ℤ) :
    conv g u t = ∑ j : Fin P, u (j : ℤ) * periodicSum g P (t - (j : ℤ)) := by
  have hu_mem : Memℓp u ⊤ := memℓp_infty_of_periodic hP hu
  have hsum : Summable fun τ : ℤ ↦ g (t - τ) * u τ := summable_conv hg hu_mem t
  let e := intModDivEquiv P hP
  have hpair_sum : Summable fun p : Fin P × ℤ ↦
      g (t - (p.2 * (P : ℤ) + (p.1 : ℤ))) * u (p.2 * (P : ℤ) + (p.1 : ℤ)) :=
    e.symm.summable_iff.mpr hsum
  have h1 : conv g u t = ∑' p : Fin P × ℤ,
      g (t - (p.2 * (P : ℤ) + (p.1 : ℤ))) * u (p.2 * (P : ℤ) + (p.1 : ℤ)) := by
    rw [conv_def]
    exact (e.symm.tsum_eq fun τ ↦ g (t - τ) * u τ).symm
  rw [h1, hpair_sum.tsum_prod, tsum_fintype]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hper : ∀ m : ℤ, g (t - (m * (P : ℤ) + (j : ℤ))) * u (m * (P : ℤ) + (j : ℤ)) =
      u (j : ℤ) * g (t - (j : ℤ) + (-m) * (P : ℤ)) := fun m ↦ by
    rw [add_comm (m * (P : ℤ)) (j : ℤ), periodic_add_mul hu (j : ℤ) m, mul_comm]
    congr 1; ring_nf
  simp_rw [hper, tsum_mul_left, periodicSum_def]
  congr 1
  let eneg : ℤ ≃ ℤ := Equiv.neg ℤ
  exact eneg.tsum_eq fun k ↦ g (t - (j : ℤ) + k * (P : ℤ))

theorem periodic_conv {g u : ℤ → ℝ} (hg : Memℓp g 1) {P : ℕ} (hP : 0 < P)
    (hu : Function.Periodic u (P : ℤ)) : Function.Periodic (conv g u) (P : ℤ) := by
  intro t
  rw [conv_eq_sum_periodicSum hg hP hu (t + (P : ℤ)), conv_eq_sum_periodicSum hg hP hu t]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  rw [show t + (P : ℤ) - (j : ℤ) = (t - (j : ℤ)) + (P : ℤ) by ring]
  exact periodic_periodicSum g P (t - (j : ℤ))

/-- Equation (5): circulant matrix identities
`(C_g(u))^P = H_{\overline{g}^P} u^P = H_{u^P} \overline{g}^P`. -/
theorem truncation_conv_eq_circulant {g u : ℤ → ℝ} (hg : Memℓp g 1) {P : ℕ} (hP : 0 < P)
    (hu : Function.Periodic u (P : ℤ)) :
    truncation P (conv g u) =
      Matrix.circulant (truncation P (periodicSum g P)) *ᵥ truncation P u ∧
      truncation P (conv g u) =
      Matrix.circulant (truncation P u) *ᵥ truncation P (periodicSum g P) := by
  have hfirst : truncation P (conv g u) =
      Matrix.circulant (truncation P (periodicSum g P)) *ᵥ truncation P u := by
    ext i
    rw [truncation_apply, conv_eq_sum_periodicSum hg hP hu (i : ℤ), Matrix.mulVec]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.circulant_apply, truncation_apply]
    rw [mul_comm (u (j : ℤ))]
    congr 1
    rw [periodic_eq_mod (periodic_periodicSum g P) ((i : ℤ) - (j : ℤ)),
      periodic_eq_mod (periodic_periodicSum g P) (((i - j : Fin P).1 : ℕ) : ℤ)]
    congr 1
    have hlt : (((i - j : Fin P).1 : ℕ) : ℤ) < (P : ℤ) := by exact_mod_cast (i - j).2
    have hnn : (0 : ℤ) ≤ (((i - j : Fin P).1 : ℕ) : ℤ) := Int.natCast_nonneg _
    rw [Int.emod_eq_of_lt hnn hlt]
    have hsub : ((i - j : Fin P).1 : ℤ) = ((i : ℤ) - (j : ℤ)) % (P : ℤ) := by
      rcases le_or_gt j i with hji | hij
      · have hval : (i - j : Fin P).1 = i.1 - j.1 := Fin.coe_sub_iff_le.mpr hji
        have h1 : ((i.1 - j.1 : ℕ) : ℤ) = (i : ℤ) - (j : ℤ) := by
          have : j.1 ≤ i.1 := hji; omega
        rw [hval, h1, Int.emod_eq_of_lt (by have : j.1 ≤ i.1 := hji; omega)
          (by have := i.2; omega)]
      · have hval : (i - j : Fin P).1 = P + i.1 - j.1 := Fin.coe_sub_iff_lt.mpr hij
        have h1 : ((P + i.1 - j.1 : ℕ) : ℤ) = (P : ℤ) + ((i : ℤ) - (j : ℤ)) := by
          have : j.1 < P := j.2; have : i.1 < j.1 := hij; omega
        rw [hval, h1]
        have hmod : ((i : ℤ) - (j : ℤ)) % (P : ℤ) = ((P : ℤ) + ((i : ℤ) - (j : ℤ))) % (P : ℤ) := by
          rw [Int.add_emod, Int.emod_self, zero_add, Int.emod_emod]
        rw [hmod, Int.emod_eq_of_lt (by have : j.1 < P := j.2; have : i.1 < j.1 := hij; omega)
          (by have := j.2; have : i.1 < j.1 := hij; omega)]
    exact hsub.symm
  refine ⟨hfirst, ?_⟩
  rw [hfirst]
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.circulant_apply]
  have : NeZero P := ⟨hP.ne'⟩
  refine Finset.sum_bij (fun j _ ↦ i - j) ?_ ?_ ?_ ?_
  · intro j _; exact Finset.mem_univ _
  · intro j₁ _ j₂ _ h; exact sub_right_inj.mp h
  · intro k _; exact ⟨i - k, Finset.mem_univ _, by simp⟩
  · intro j _
    rw [sub_sub_cancel, mul_comm]

/-- Transfer function `G(z) = \sum_{t = 0}^\infty g(t) z^{-t}` for a causal `ℓ₁` impulse
response (`eq:def_trans_fun`). -/
noncomputable def transferFun (g : ℤ → ℝ) (z : ℂ) : ℂ :=
  ∑' t : ℕ, (g (t : ℤ) : ℂ) * z⁻¹ ^ t

theorem transferFun_def (g : ℤ → ℝ) (z : ℂ) :
    transferFun g z = ∑' t : ℕ, (g (t : ℤ) : ℂ) * z⁻¹ ^ t := by
  unfold transferFun; rfl

end PeriodicAndConvolution

/-! ### 3. Structural Assumptions and Oscillation Definitions -/

section AssumptionsAndOscillations

/-- Assumption `\label{ass:mono_dec_g}`: `g ∈ ℓ₁` has connected support
`{t₁ + i | i ∈ ℤ_{≥ 0}}` for some `t₁ ∈ ℕ` and is strictly monotonically decreasing on its
support. -/
def IsMonoDecImpulse (g : ℤ → ℝ) : Prop :=
  Memℓp g 1 ∧
    ∃ t₁ : ℕ, (∀ t : ℤ, g t ≠ 0 ↔ (t₁ : ℤ) ≤ t) ∧
      ∀ ⦃s t : ℤ⦄, (t₁ : ℤ) ≤ s → s < t → g t < g s

theorem isMonoDecImpulse_def (g : ℤ → ℝ) :
    IsMonoDecImpulse g ↔
      Memℓp g 1 ∧
        ∃ t₁ : ℕ, (∀ t : ℤ, g t ≠ 0 ↔ (t₁ : ℤ) ≤ t) ∧
          ∀ ⦃s t : ℤ⦄, (t₁ : ℤ) ≤ s → s < t → g t < g s := Iff.rfl

theorem IsMonoDecImpulse.memℓp {g : ℤ → ℝ} (hg : IsMonoDecImpulse g) : Memℓp g 1 := hg.1

/-- Since `g ∈ ℓ₁` and `g` is strictly decreasing on `{t ≥ t₁}`, `g` is strictly positive on its
support (`main.tex:181`). -/
theorem IsMonoDecImpulse.pos_of_ne_zero {g : ℤ → ℝ} (hg : IsMonoDecImpulse g)
    {t : ℤ} (ht : g t ≠ 0) : 0 < g t := by
  rcases hg with ⟨hg1, t₁, hsupp, hdec⟩
  have hge : (t₁ : ℤ) ≤ t := (hsupp t).mp ht
  by_contra hle
  push Not at hle
  have hneg : g t < 0 := lt_of_le_of_ne hle ht
  have htail : ∀ k : ℕ, |g t| ≤ |g (t + (k : ℤ))| := fun k ↦ by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have hlt : g (t + (k : ℤ)) < g t := hdec hge (by omega)
      have hneg' : g (t + (k : ℤ)) < 0 := hlt.trans hneg
      rw [abs_of_neg hneg, abs_of_neg hneg']
      linarith
  have hsum : Summable fun k : ℕ ↦ |g (t + (k : ℤ))| :=
    (summable_abs_of_memℓp_one hg1).comp_injective fun k₁ k₂ h ↦ by
      have : (k₁ : ℤ) = (k₂ : ℤ) := add_left_cancel h
      exact Int.ofNat.inj this
  have htend := hsum.tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop] at htend
  have hpos : 0 < |g t| := abs_pos.mpr ht
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend |g t| hpos
  have hlt := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (abs_nonneg _)] at hlt
  exact not_lt_of_ge (htail N) hlt

theorem IsMonoDecImpulse.nonneg {g : ℤ → ℝ} (hg : IsMonoDecImpulse g) (t : ℤ) : 0 ≤ g t := by
  by_cases ht : g t = 0
  · exact ht.symm.le
  · exact (hg.pos_of_ne_zero ht).le

theorem IsMonoDecImpulse.zero_of_lt_zero {g : ℤ → ℝ} (hg : IsMonoDecImpulse g)
    {t : ℤ} (ht : t < 0) : g t = 0 := by
  rcases hg with ⟨_, t₁, hsupp, _⟩
  by_contra hne
  have := (hsupp t).mp hne
  omega

theorem IsMonoDecImpulse.periodicSum_pos {g : ℤ → ℝ} (hg : IsMonoDecImpulse g)
    {P : ℕ} (hP : 0 < P) (t : ℤ) : 0 < periodicSum g P t := by
  have hnn : ∀ m : ℤ, 0 ≤ g (t + m * (P : ℤ)) := fun m ↦ hg.nonneg _
  have hpos := @IsMonoDecImpulse.pos_of_ne_zero g hg
  rcases hg with ⟨hg1, t₁, hsupp, _⟩
  have hsum := summable_periodicSum hg1 hP t
  have hex : ∃ m : ℤ, 0 < g (t + m * (P : ℤ)) := by
    let k : ℤ := ((t₁ : ℤ) - t).natAbs + 1
    have hk : (t₁ : ℤ) ≤ t + k * (P : ℤ) := by
      have hk1 : (1 : ℤ) ≤ k := by dsimp [k]; omega
      have hP1 : (1 : ℤ) ≤ (P : ℤ) := by omega
      have hmul : k * (1 : ℤ) ≤ k * (P : ℤ) := mul_le_mul_of_nonneg_left hP1 (by omega)
      have hkabs : (t₁ : ℤ) - t ≤ k := by dsimp [k]; omega
      linarith
    exact ⟨k, hpos ((hsupp _).mpr hk)⟩
  obtain ⟨m₀, hm₀⟩ := hex
  rw [periodicSum_def]
  exact hsum.tsum_pos hnn m₀ hm₀

/-- Under `IsMonoDecImpulse g`, rotating `\overline{g}^P` by `t₁ % P` yields a strictly
decreasing vector on `Fin P`. -/
theorem IsMonoDecImpulse.exists_shift_strictAnti_periodicSum {g : ℤ → ℝ}
    (hg : IsMonoDecImpulse g) {P : ℕ} (hP : 0 < P) :
    ∃ r : Fin P, StrictAnti ((truncation P (periodicSum g P)) ∘ ⇑(finRotate P ^ r.1)) := by
  rcases hg with ⟨hg1, t₁, hsupp, hdec⟩
  let q : ℕ := t₁ / P
  let r_nat : ℕ := t₁ % P
  let r : Fin P := ⟨r_nat, Nat.mod_lt t₁ hP⟩
  refine ⟨r, fun i j hij ↦ ?_⟩
  simp only [Function.comp_apply, truncation_apply, Fin.coe_finRotate_pow]
  let a : ℕ := (i.1 + r_nat) % P
  let b : ℕ := (j.1 + r_nat) % P
  have ha : periodicSum g P (a : ℤ) = periodicSum g P ((i.1 : ℤ) + (r_nat : ℤ)) := by
    rw [periodic_eq_mod (periodic_periodicSum g P) ((i.1 : ℤ) + (r_nat : ℤ)),
      periodic_eq_mod (periodic_periodicSum g P) (a : ℤ)]
    congr 1
    have hlt : (a : ℤ) < (P : ℤ) := by exact_mod_cast Nat.mod_lt _ hP
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) hlt]
    exact_mod_cast (rfl : ((i.1 + r_nat) % P : ℤ) = ((i.1 : ℤ) + (r_nat : ℤ)) % (P : ℤ))
  have hb : periodicSum g P (b : ℤ) = periodicSum g P ((j.1 : ℤ) + (r_nat : ℤ)) := by
    rw [periodic_eq_mod (periodic_periodicSum g P) ((j.1 : ℤ) + (r_nat : ℤ)),
      periodic_eq_mod (periodic_periodicSum g P) (b : ℤ)]
    congr 1
    have hlt : (b : ℤ) < (P : ℤ) := by exact_mod_cast Nat.mod_lt _ hP
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) hlt]
    exact_mod_cast (rfl : ((j.1 + r_nat) % P : ℤ) = ((j.1 : ℤ) + (r_nat : ℤ)) % (P : ℤ))
  have hgoal_eq : periodicSum g P (((j.1 + r_nat) % P : ℕ) : ℤ) <
      periodicSum g P (((i.1 + r_nat) % P : ℕ) : ℤ) ↔
      periodicSum g P (b : ℤ) < periodicSum g P (a : ℤ) := Iff.rfl
  change periodicSum g P (((j.1 + r.1) % P : ℕ) : ℤ) <
    periodicSum g P (((i.1 + r.1) % P : ℕ) : ℤ)
  rw [hgoal_eq, ha, hb, periodicSum_def, periodicSum_def]
  have hsum_a := summable_periodicSum hg1 hP ((i.1 : ℤ) + (r_nat : ℤ))
  have hsum_b := summable_periodicSum hg1 hP ((j.1 : ℤ) + (r_nat : ℤ))
  have ht1 : (t₁ : ℤ) = (q : ℤ) * (P : ℤ) + (r_nat : ℤ) := by
    dsimp [q, r_nat]
    exact_mod_cast (by rw [mul_comm]; exact (Nat.div_add_mod t₁ P).symm)
  have hle_all : ∀ m : ℤ, g ((j.1 : ℤ) + (r_nat : ℤ) + m * (P : ℤ)) ≤
      g ((i.1 : ℤ) + (r_nat : ℤ) + m * (P : ℤ)) := fun m ↦ by
    rcases lt_or_ge m (q : ℤ) with hm | hm
    · have hj_lt : (j.1 : ℤ) + (r_nat : ℤ) + m * (P : ℤ) < (t₁ : ℤ) := by
        have hm1 : m + 1 ≤ (q : ℤ) := hm
        have hjP : (j.1 : ℤ) < (P : ℤ) := by exact_mod_cast j.2
        have hmul : (m + 1) * (P : ℤ) ≤ (q : ℤ) * (P : ℤ) :=
          mul_le_mul_of_nonneg_right hm1 (by omega)
        linarith
      have hi_lt : (i.1 : ℤ) + (r_nat : ℤ) + m * (P : ℤ) < (t₁ : ℤ) := by
        have : i.1 < j.1 := hij; linarith
      have hj0 : g ((j.1 : ℤ) + (r_nat : ℤ) + m * (P : ℤ)) = 0 := by
        by_contra hne; exact absurd ((hsupp _).mp hne) (not_le_of_gt hj_lt)
      have hi0 : g ((i.1 : ℤ) + (r_nat : ℤ) + m * (P : ℤ)) = 0 := by
        by_contra hne; exact absurd ((hsupp _).mp hne) (not_le_of_gt hi_lt)
      rw [hj0, hi0]
    · have hi_ge : (t₁ : ℤ) ≤ (i.1 : ℤ) + (r_nat : ℤ) + m * (P : ℤ) := by
        have hmul : (q : ℤ) * (P : ℤ) ≤ m * (P : ℤ) :=
          mul_le_mul_of_nonneg_right hm (by omega)
        have hi0 : (0 : ℤ) ≤ (i.1 : ℤ) := Int.natCast_nonneg _
        linarith
      have hlt : (i.1 : ℤ) + (r_nat : ℤ) + m * (P : ℤ) <
          (j.1 : ℤ) + (r_nat : ℤ) + m * (P : ℤ) := by
        have : i.1 < j.1 := hij; omega
      exact (hdec hi_ge hlt).le
  have hlt_q : g ((j.1 : ℤ) + (r_nat : ℤ) + (q : ℤ) * (P : ℤ)) <
      g ((i.1 : ℤ) + (r_nat : ℤ) + (q : ℤ) * (P : ℤ)) := by
    have hi_ge : (t₁ : ℤ) ≤ (i.1 : ℤ) + (r_nat : ℤ) + (q : ℤ) * (P : ℤ) := by
      have : (0 : ℤ) ≤ (i.1 : ℤ) := Int.natCast_nonneg _
      linarith
    have hlt : (i.1 : ℤ) + (r_nat : ℤ) + (q : ℤ) * (P : ℤ) <
        (j.1 : ℤ) + (r_nat : ℤ) + (q : ℤ) * (P : ℤ) := by
      have : i.1 < j.1 := hij; omega
    exact hdec hi_ge hlt
  exact hsum_b.tsum_lt_tsum hle_all hlt_q hsum_a

/-- When `0 < g 0` (i.e. `t₁ = 0`), `\overline{g}^P` is strictly decreasing on `Fin P`. -/
theorem IsMonoDecImpulse.strictAnti_periodicSum_of_zero_lt {g : ℤ → ℝ}
    (hg : IsMonoDecImpulse g) (hg0 : 0 < g 0) {P : ℕ} (hP : 0 < P) :
    StrictAnti (truncation P (periodicSum g P)) := by
  rcases hg with ⟨hg1, t₁, hsupp, hdec⟩
  have ht1 : t₁ = 0 := by
    have hle := (hsupp 0).mp hg0.ne'
    omega
  subst ht1
  intro i j hij
  simp only [truncation_apply, periodicSum_def]
  have hsum_i := summable_periodicSum hg1 hP (i : ℤ)
  have hsum_j := summable_periodicSum hg1 hP (j : ℤ)
  have hle_all : ∀ m : ℤ, g ((j : ℤ) + m * (P : ℤ)) ≤ g ((i : ℤ) + m * (P : ℤ)) := fun m ↦ by
    rcases lt_or_ge m 0 with hm | hm
    · have hj_lt : (j : ℤ) + m * (P : ℤ) < 0 := by
        have hm1 : m + 1 ≤ 0 := hm
        have hjP : (j : ℤ) < (P : ℤ) := by exact_mod_cast j.2
        have hmul : (m + 1) * (P : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hm1 (by omega)
        linarith
      have hi_lt : (i : ℤ) + m * (P : ℤ) < 0 := by
        have : i.1 < j.1 := hij; linarith
      have hj0 : g ((j : ℤ) + m * (P : ℤ)) = 0 := by
        by_contra hne; exact absurd ((hsupp _).mp hne) (by simp; omega)
      have hi0 : g ((i : ℤ) + m * (P : ℤ)) = 0 := by
        by_contra hne; exact absurd ((hsupp _).mp hne) (by simp; omega)
      rw [hj0, hi0]
    · have hi_ge : (0 : ℤ) ≤ (i : ℤ) + m * (P : ℤ) := by
        have hmul : 0 ≤ m * (P : ℤ) := mul_nonneg hm (by omega)
        have : (0 : ℤ) ≤ (i : ℤ) := Int.natCast_nonneg _
        omega
      have hlt : (i : ℤ) + m * (P : ℤ) < (j : ℤ) + m * (P : ℤ) := by
        have : i.1 < j.1 := hij; omega
      exact (hdec (by simpa using hi_ge) hlt).le
  have hlt0 : g ((j : ℤ) + 0 * (P : ℤ)) < g ((i : ℤ) + 0 * (P : ℤ)) := by
    simp only [zero_mul, add_zero]
    exact hdec (by simp) (by exact_mod_cast hij)
  exact hsum_j.tsum_lt_tsum hle_all hlt0 hsum_i

theorem IsMonoDecImpulse.isCyclicUnimodal_periodicSum {g : ℤ → ℝ} (hg : IsMonoDecImpulse g)
    {P : ℕ} (hP : 0 < P) :
    Matrix.IsCyclicUnimodal (truncation P (periodicSum g P)) := by
  obtain ⟨r, hr⟩ := hg.exists_shift_strictAnti_periodicSum hP
  rw [Matrix.isCyclicUnimodal_def]
  refine Or.inr ⟨r, ⟨0, hP⟩, ?_, ?_⟩
  · intro i j hij hjm
    change j.1 ≤ 0 at hjm
    have hi0 : i = ⟨0, hP⟩ := Fin.ext (by dsimp; have : i.1 ≤ j.1 := hij; omega)
    have hj0 : j = ⟨0, hP⟩ := Fin.ext (by dsimp; omega)
    subst hi0; subst hj0; exact le_rfl
  · intro i j _ hij
    exact hr.antitone hij

theorem IsMonoDecImpulse.cyclicWeakSignChanges_periodicSum {g : ℤ → ℝ}
    (hg : IsMonoDecImpulse g) {P : ℕ} (hP : 0 < P) :
    Matrix.cyclicWeakSignChanges (truncation P (periodicSum g P)) = 0 := by
  rw [Matrix.cyclicWeakSignChanges_eq_zero_iff]
  exact ⟨1, fun i _ ↦ by
    simp [sign_eq_one_iff.mpr (hg.periodicSum_pos hP (i : ℤ))]⟩

theorem IsMonoDecImpulse.cyclicStrongSignChanges_periodicSum {g : ℤ → ℝ}
    (hg : IsMonoDecImpulse g) {P : ℕ} (hP : 0 < P) :
    Matrix.cyclicStrongSignChanges (truncation P (periodicSum g P)) = 0 := by
  rw [Matrix.cyclicStrongSignChanges_eq_weakSignChanges_of_forall_ne_zero]
  · exact hg.cyclicWeakSignChanges_periodicSum hP
  · intro i; exact (hg.periodicSum_pos hP (i : ℤ)).ne'

theorem IsMonoDecImpulse.cyclicWeakSignChanges_diff_periodicSum {g : ℤ → ℝ}
    (hg : IsMonoDecImpulse g) {P : ℕ} (hP : 0 < P) :
    Matrix.cyclicWeakSignChanges (Matrix.cyclicForwardDiff (truncation P (periodicSum g P))) ≤ 2 :=
  (Matrix.cyclicWeakSignChanges_cyclicForwardDiff_le_two_iff_isCyclicUnimodal _).mpr
    (hg.isCyclicUnimodal_periodicSum hP)

theorem IsMonoDecImpulse.pos_of_zero_lt_nat {g : ℤ → ℝ} (hg : IsMonoDecImpulse g)
    (hg0 : 0 < g 0) (n : ℕ) : 0 < g (n : ℤ) := by
  have hsupp : ∀ t : ℤ, g t ≠ 0 ↔ 0 ≤ t := by
    rcases hg with ⟨_, t₁, hsupp, _⟩
    have ht1 : t₁ = 0 := by have := (hsupp 0).mp hg0.ne'; omega
    simpa [ht1] using hsupp
  exact hg.pos_of_ne_zero ((hsupp (n : ℤ)).mpr (Int.natCast_nonneg n))

theorem IsMonoDecImpulse.summable_nat {g : ℤ → ℝ} (hg : IsMonoDecImpulse g) :
    Summable fun n : ℕ ↦ g (n : ℤ) :=
  ((summable_abs_of_memℓp_one hg.memℓp).comp_injective fun _ _ h ↦ Int.ofNat.inj h).of_abs

/-- Discrete convexity of `g` on its support `{t ≥ t₁}` (`\Delta g(t) \ge \Delta g(t - 1)` for
`t - 1 ≥ t₁`). -/
def IsConvexImpulse (g : ℤ → ℝ) : Prop :=
  IsMonoDecImpulse g ∧
    ∃ t₁ : ℕ, (∀ t : ℤ, g t ≠ 0 ↔ (t₁ : ℤ) ≤ t) ∧
      ∀ t : ℤ, (t₁ : ℤ) ≤ t → g (t + 1) - g t ≤ g (t + 2) - g (t + 1)

theorem isConvexImpulse_def (g : ℤ → ℝ) :
    IsConvexImpulse g ↔
      IsMonoDecImpulse g ∧
        ∃ t₁ : ℕ, (∀ t : ℤ, g t ≠ 0 ↔ (t₁ : ℤ) ≤ t) ∧
          ∀ t : ℤ, (t₁ : ℤ) ≤ t → g (t + 1) - g t ≤ g (t + 2) - g (t + 1) := Iff.rfl

theorem IsConvexImpulse.isMonoDecImpulse {g : ℤ → ℝ} (hg : IsConvexImpulse g) :
    IsMonoDecImpulse g := hg.1

/-- Discrete four-point convexity inequality for `\overline{g}_0^P` when `0 < g 0` and
`i ≤ a ≤ b ≤ j < P` with `i + j = a + b`. -/
theorem IsConvexImpulse.periodicSum_quad_ineq {g : ℤ → ℝ} (hg : IsConvexImpulse g)
    (hg0 : 0 < g 0) {P : ℕ} (hP : 0 < P) {i a b j : ℕ}
    (hia : i ≤ a) (hab : a ≤ b) (hbj : b ≤ j) (hjP : j < P) (hsum : i + j = a + b) :
    periodicSum g P (a : ℤ) + periodicSum g P (b : ℤ) ≤
      periodicSum g P (i : ℤ) + periodicSum g P (j : ℤ) := by
  rcases hg with ⟨⟨hg1, _, _, _⟩, t₁, hsupp, hconv⟩
  have ht1 : t₁ = 0 := by
    have := (hsupp 0).mp hg0.ne'
    omega
  subst ht1
  have hconv0 : ∀ t : ℕ, g ((t : ℤ) + 1) - g (t : ℤ) ≤ g ((t : ℤ) + 2) - g ((t : ℤ) + 1) :=
    fun t ↦ hconv (t : ℤ) (by simp)
  have hstep : ∀ s t : ℕ, s ≤ t →
      g ((s : ℤ) + 1) - g (s : ℤ) ≤ g ((t : ℤ) + 1) - g (t : ℤ) := fun s t hst ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hst
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 := ih (Nat.le_add_right s d)
      have h2 := hconv0 (s + d)
      push_cast at h1 h2 ⊢
      ring_nf at h1 h2 ⊢
      linarith
  have htele : ∀ u d : ℕ, g ((u + d : ℕ) : ℤ) - g (u : ℤ) =
      ∑ k ∈ Finset.range d, (g (((u + k : ℕ) : ℤ) + 1) - g ((u + k : ℕ) : ℤ)) := fun u d ↦ by
    induction d with
    | zero => simp
    | succ d ihu =>
      rw [Finset.sum_range_succ, ← ihu]
      push_cast
      ring_nf
  have hpt : ∀ x y w z : ℕ, x ≤ y → y ≤ w → w ≤ z → x + z = y + w →
      g (y : ℤ) + g (w : ℤ) ≤ g (x : ℤ) + g (z : ℤ) := fun x y w z hxy hyw hwz heq ↦ by
    let d : ℕ := y - x
    have hy : y = x + d := (Nat.add_sub_cancel' hxy).symm
    have hz : z = w + d := by omega
    have hsum_le :
        ∑ k ∈ Finset.range d, (g (((x + k : ℕ) : ℤ) + 1) - g ((x + k : ℕ) : ℤ)) ≤
          ∑ k ∈ Finset.range d, (g (((w + k : ℕ) : ℤ) + 1) - g ((w + k : ℕ) : ℤ)) :=
      Finset.sum_le_sum fun k _ ↦ hstep (x + k) (w + k) (by omega)
    have hdiff_x := htele x d
    have hdiff_w := htele w d
    rw [← hy] at hdiff_x
    rw [← hz] at hdiff_w
    linarith
  have hterm_all : ∀ m : ℤ,
      g ((a : ℤ) + m * (P : ℤ)) + g ((b : ℤ) + m * (P : ℤ)) ≤
        g ((i : ℤ) + m * (P : ℤ)) + g ((j : ℤ) + m * (P : ℤ)) := fun m ↦ by
    rcases le_or_gt 0 m with hm | hm
    · obtain ⟨m', rfl⟩ := Int.eq_ofNat_of_zero_le hm
      have := hpt (i + m' * P) (a + m' * P) (b + m' * P) (j + m' * P)
        (Nat.add_le_add_right hia (m' * P)) (by omega) (by omega) (by omega)
      push_cast at this ⊢
      exact this
    · have hzero : ∀ x : ℕ, x < P → g ((x : ℤ) + m * (P : ℤ)) = 0 := fun x hxP ↦ by
        have hm1 : m + 1 ≤ 0 := hm
        have hxlt : (x : ℤ) < (P : ℤ) := by exact_mod_cast hxP
        have hmul : (m + 1) * (P : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hm1 (by omega)
        have hlt0 : (x : ℤ) + m * (P : ℤ) < 0 := by linarith
        by_contra hne
        have := (hsupp _).mp hne
        omega
      rw [hzero a (by omega), hzero b (by omega), hzero i (by omega), hzero j hjP]
  have hsi := summable_periodicSum hg1 hP (i : ℤ)
  have hsa := summable_periodicSum hg1 hP (a : ℤ)
  have hsb := summable_periodicSum hg1 hP (b : ℤ)
  have hsj := summable_periodicSum hg1 hP (j : ℤ)
  simp only [periodicSum_def]
  rw [← hsa.tsum_add hsb, ← hsi.tsum_add hsj]
  exact (hsa.add hsb).tsum_le_tsum hterm_all (hsi.add hsj)

/-- Definition `\label{def:osci_orig}`: `u ∈ ℓ_∞(P)` is a self-sustained oscillation of
`u(t) = -C_g(sign(u))(t)` if `P > 0`, `u` is `P`-periodic, `u = -C_g(sign(u))`, and
`S_c^-(Δ_c u^P) ≥ 2`. -/
def IsSelfOscillation (P : ℕ) (g u : ℤ → ℝ) : Prop :=
  0 < P ∧ Function.Periodic u (P : ℤ) ∧
    (∀ t : ℤ, u t = -conv g (fun s ↦ relay (u s)) t) ∧
    2 ≤ Matrix.cyclicWeakSignChanges (Matrix.cyclicForwardDiff (truncation P u))

theorem isSelfOscillation_def (P : ℕ) (g u : ℤ → ℝ) :
    IsSelfOscillation P g u ↔
      0 < P ∧ Function.Periodic u (P : ℤ) ∧
        (∀ t : ℤ, u t = -conv g (fun s ↦ relay (u s)) t) ∧
        2 ≤ Matrix.cyclicWeakSignChanges (Matrix.cyclicForwardDiff (truncation P u)) := Iff.rfl

theorem IsSelfOscillation.pos_period {P : ℕ} {g u : ℤ → ℝ} (hu : IsSelfOscillation P g u) :
    0 < P := hu.1

theorem IsSelfOscillation.periodic {P : ℕ} {g u : ℤ → ℝ} (hu : IsSelfOscillation P g u) :
    Function.Periodic u (P : ℤ) := hu.2.1

theorem IsSelfOscillation.isPeriodicBounded {P : ℕ} {g u : ℤ → ℝ}
    (hu : IsSelfOscillation P g u) : IsPeriodicBounded P u :=
  isPeriodicBounded_of_periodic hu.pos_period hu.periodic

theorem IsSelfOscillation.fixed_point {P : ℕ} {g u : ℤ → ℝ} (hu : IsSelfOscillation P g u)
    (t : ℤ) : u t = -conv g (fun s ↦ relay (u s)) t := hu.2.2.1 t

theorem IsSelfOscillation.neg {P : ℕ} {g u : ℤ → ℝ} (hu : IsSelfOscillation P g u) :
    IsSelfOscillation P g (-u) := by
  refine ⟨hu.1, fun t ↦ by simp [hu.2.1 t], fun t ↦ ?_, ?_⟩
  · have hfn : (fun s : ℤ ↦ relay ((-u) s)) = -(fun s : ℤ ↦ relay (u s)) := by
      ext s; simp
    rw [Pi.neg_apply, hfn, conv_neg_right, neg_neg, hu.2.2.1 t, neg_neg]
  · simpa [truncation_neg, Matrix.cyclicForwardDiff_neg, Matrix.cyclicWeakSignChanges_neg]
      using hu.2.2.2

/-- Assumption `\label{ass:osci_constr_1}`: `u ∈ ℓ_∞(P)` satisfies `S_c^-(Δ_c u^P) = 2` and
`S_c^+(u^P) = 2`. -/
def IsUnimodalOscillationPattern (P : ℕ) (u : ℤ → ℝ) : Prop :=
  0 < P ∧ Function.Periodic u (P : ℤ) ∧
    Matrix.cyclicWeakSignChanges (Matrix.cyclicForwardDiff (truncation P u)) = 2 ∧
    Matrix.cyclicStrongSignChanges (truncation P u) = 2

theorem isUnimodalOscillationPattern_def (P : ℕ) (u : ℤ → ℝ) :
    IsUnimodalOscillationPattern P u ↔
      0 < P ∧ Function.Periodic u (P : ℤ) ∧
        Matrix.cyclicWeakSignChanges (Matrix.cyclicForwardDiff (truncation P u)) = 2 ∧
        Matrix.cyclicStrongSignChanges (truncation P u) = 2 := Iff.rfl

theorem IsUnimodalOscillationPattern.pos_period {P : ℕ} {u : ℤ → ℝ}
    (hu : IsUnimodalOscillationPattern P u) : 0 < P := hu.1

theorem IsUnimodalOscillationPattern.periodic {P : ℕ} {u : ℤ → ℝ}
    (hu : IsUnimodalOscillationPattern P u) : Function.Periodic u (P : ℤ) := hu.2.1

theorem IsUnimodalOscillationPattern.cyclicWeakSignChanges_diff {P : ℕ} {u : ℤ → ℝ}
    (hu : IsUnimodalOscillationPattern P u) :
    Matrix.cyclicWeakSignChanges (Matrix.cyclicForwardDiff (truncation P u)) = 2 := hu.2.2.1

theorem IsUnimodalOscillationPattern.cyclicStrongSignChanges {P : ℕ} {u : ℤ → ℝ}
    (hu : IsUnimodalOscillationPattern P u) :
    Matrix.cyclicStrongSignChanges (truncation P u) = 2 := hu.2.2.2

theorem IsUnimodalOscillationPattern.isCyclicUnimodal {P : ℕ} {u : ℤ → ℝ}
    (hu : IsUnimodalOscillationPattern P u) :
    Matrix.IsCyclicUnimodal (truncation P u) :=
  (Matrix.cyclicWeakSignChanges_cyclicForwardDiff_le_two_iff_isCyclicUnimodal _).mp
    hu.cyclicWeakSignChanges_diff.le

theorem IsUnimodalOscillationPattern.one_lt_period {P : ℕ} {u : ℤ → ℝ}
    (hu : IsUnimodalOscillationPattern P u) : 1 < P := by
  by_contra hle
  have h1 : P = 1 := by have := hu.1; omega
  subst h1
  have h0 : Matrix.cyclicWeakSignChanges (Matrix.cyclicForwardDiff (truncation 1 u)) = 0 :=
    Matrix.cyclicWeakSignChanges_of_n_eq_one _
  have h2 := hu.2.2.1
  omega

theorem IsUnimodalOscillationPattern.neg {P : ℕ} {u : ℤ → ℝ}
    (hu : IsUnimodalOscillationPattern P u) : IsUnimodalOscillationPattern P (-u) :=
  ⟨hu.1, fun t ↦ by simp [hu.2.1 t],
    by simpa [truncation_neg, Matrix.cyclicForwardDiff_neg, Matrix.cyclicWeakSignChanges_neg]
      using hu.2.2.1,
    by simpa [truncation_neg, Matrix.cyclicStrongSignChanges_neg] using hu.2.2.2⟩

theorem IsUnimodalOscillationPattern.shift {P : ℕ} {u : ℤ → ℝ}
    (hu : IsUnimodalOscillationPattern P u) (k : ℤ) :
    IsUnimodalOscillationPattern P (fun t ↦ u (t + k)) := by
  have hper : Function.Periodic (fun t ↦ u (t + k)) (P : ℤ) := fun t ↦ by
    simpa [add_assoc, add_comm (k : ℤ) (P : ℤ)] using hu.2.1 (t + k)
  let r : ℕ := (k % (P : ℤ)).toNat
  have hr : ∀ t : ℤ, u (t + k) = u (t + (r : ℤ)) := fun t ↦ by
    rw [periodic_eq_mod hu.2.1 (t + k), periodic_eq_mod hu.2.1 (t + (r : ℤ))]
    congr 1
    have hP0 : (0 : ℤ) < (P : ℤ) := by exact_mod_cast hu.1
    have hnn : 0 ≤ k % (P : ℤ) := Int.emod_nonneg k (by omega)
    have hr_eq : (r : ℤ) = k % (P : ℤ) := Int.toNat_of_nonneg hnn
    rw [hr_eq, Int.add_emod_emod]
  have htrunc : truncation P (fun t ↦ u (t + k)) =
      truncation P u ∘ ⇑(finRotate P ^ r) := by
    have heq : (fun t ↦ u (t + k)) = fun t ↦ u (t + (r : ℤ)) := funext hr
    rw [heq]
    exact truncation_shift_add hu.2.1 r
  refine ⟨hu.1, hper, ?_, ?_⟩
  · rw [htrunc, Matrix.cyclicForwardDiff_comp_finRotate_pow,
      Matrix.cyclicWeakSignChanges_comp_finRotate_pow]
    exact hu.2.2.1
  · rw [htrunc, Matrix.cyclicStrongSignChanges_comp_finRotate_pow]
    exact hu.2.2.2

/-- Delayed closed-loop self-oscillation `u(t) = -C_{g₀}(sign(u))(t - P_d)`
(`\eqref{eq:dt_rfs_with_delay}`). -/
def IsDelayedSelfOscillation (P P_d : ℕ) (g₀ u : ℤ → ℝ) : Prop :=
  0 < P ∧ Function.Periodic u (P : ℤ) ∧
    (∀ t : ℤ, u t = -conv g₀ (fun s ↦ relay (u s)) (t - (P_d : ℤ))) ∧
    2 ≤ Matrix.cyclicWeakSignChanges (Matrix.cyclicForwardDiff (truncation P u))

theorem isDelayedSelfOscillation_def (P P_d : ℕ) (g₀ u : ℤ → ℝ) :
    IsDelayedSelfOscillation P P_d g₀ u ↔
      0 < P ∧ Function.Periodic u (P : ℤ) ∧
        (∀ t : ℤ, u t = -conv g₀ (fun s ↦ relay (u s)) (t - (P_d : ℤ))) ∧
        2 ≤ Matrix.cyclicWeakSignChanges (Matrix.cyclicForwardDiff (truncation P u)) := Iff.rfl

theorem IsDelayedSelfOscillation.pos_period {P P_d : ℕ} {g₀ u : ℤ → ℝ}
    (hu : IsDelayedSelfOscillation P P_d g₀ u) : 0 < P := hu.1

theorem IsDelayedSelfOscillation.periodic {P P_d : ℕ} {g₀ u : ℤ → ℝ}
    (hu : IsDelayedSelfOscillation P P_d g₀ u) : Function.Periodic u (P : ℤ) := hu.2.1

theorem IsDelayedSelfOscillation.fixed_point {P P_d : ℕ} {g₀ u : ℤ → ℝ}
    (hu : IsDelayedSelfOscillation P P_d g₀ u) (t : ℤ) :
    u t = -conv g₀ (fun s ↦ relay (u s)) (t - (P_d : ℤ)) := hu.2.2.1 t

theorem IsDelayedSelfOscillation.cyclicWeakSignChanges_diff {P P_d : ℕ} {g₀ u : ℤ → ℝ}
    (hu : IsDelayedSelfOscillation P P_d g₀ u) :
    2 ≤ Matrix.cyclicWeakSignChanges (Matrix.cyclicForwardDiff (truncation P u)) := hu.2.2.2

theorem isDelayedSelfOscillation_iff_isSelfOscillation_shift (P P_d : ℕ) (g₀ u : ℤ → ℝ) :
    IsDelayedSelfOscillation P P_d g₀ u ↔
      IsSelfOscillation P (fun t ↦ g₀ (t - (P_d : ℤ))) u := by
  simp [IsDelayedSelfOscillation, IsSelfOscillation, conv_shift_right]

theorem IsDelayedSelfOscillation.shift {P P_d : ℕ} {g₀ u : ℤ → ℝ}
    (hu : IsDelayedSelfOscillation P P_d g₀ u) (k : ℤ) :
    IsDelayedSelfOscillation P P_d g₀ (fun t ↦ u (t + k)) := by
  have hper : Function.Periodic (fun t ↦ u (t + k)) (P : ℤ) := fun t ↦ by
    simpa [add_assoc, add_comm k (P : ℤ)] using hu.2.1 (t + k)
  let r : ℕ := (k % (P : ℤ)).toNat
  have hr : ∀ t : ℤ, u (t + k) = u (t + (r : ℤ)) := fun t ↦ by
    rw [periodic_eq_mod hu.2.1 (t + k), periodic_eq_mod hu.2.1 (t + (r : ℤ))]
    congr 1
    have hP0 : (0 : ℤ) < (P : ℤ) := by exact_mod_cast hu.1
    have hnn : 0 ≤ k % (P : ℤ) := Int.emod_nonneg k (by omega)
    have hr_eq : (r : ℤ) = k % (P : ℤ) := Int.toNat_of_nonneg hnn
    rw [hr_eq, Int.add_emod_emod]
  have htrunc : truncation P (fun t ↦ u (t + k)) =
      truncation P u ∘ ⇑(finRotate P ^ r) := by
    have heq : (fun t ↦ u (t + k)) = fun t ↦ u (t + (r : ℤ)) := funext hr
    rw [heq]
    exact truncation_shift_add hu.2.1 r
  refine ⟨hu.1, hper, fun t ↦ ?_, ?_⟩
  · dsimp only
    have hfp := hu.2.2.1 (t + k)
    rw [hfp, show t + k - (P_d : ℤ) = t - (P_d : ℤ) + k by ring]
    rw [← conv_shift_input g₀ (fun s ↦ relay (u s)) k (t - (P_d : ℤ))]
  · rw [htrunc, Matrix.cyclicForwardDiff_comp_finRotate_pow,
      Matrix.cyclicWeakSignChanges_comp_finRotate_pow]
    exact hu.2.2.2

/-- Equation (8): matrix form `u^P = -Q_P^{P_d} H_{\overline{g}_0^P} sign(u^P)` of a delayed
self-oscillation. -/
theorem truncation_eq_of_isDelayedSelfOscillation {P P_d : ℕ} {g₀ u : ℤ → ℝ}
    (hg₀ : Memℓp g₀ 1) (hu : IsDelayedSelfOscillation P P_d g₀ u) :
    truncation P u =
      -((Matrix.cyclicBackShiftMatrix P ℝ ^ P_d) *ᵥ
        (Matrix.circulant (truncation P (periodicSum g₀ P)) *ᵥ relayVec (truncation P u))) := by
  have hper_s : Function.Periodic (fun t ↦ relay (u t)) (P : ℤ) := fun t ↦ by
    simp [hu.2.1 t]
  have hper_y : Function.Periodic (conv g₀ (fun s ↦ relay (u s))) (P : ℤ) :=
    periodic_conv hg₀ hu.1 hper_s
  have hconv := (truncation_conv_eq_circulant hg₀ hu.1 hper_s).1
  rw [← relayVec_truncation] at hconv
  rw [← hconv, ← truncation_shift_sub hper_y P_d]
  ext i
  simp [truncation_apply, hu.2.2.1 (i : ℤ)]

/-! ### 4. Standard Block Sign Vectors and Geometric Impulse Responses -/

/-- The alternating two-block sign vector `[1_p, -1_q]` in `ℝ^{p + q}`. -/
def twoBlockSign (p q : ℕ) : Fin (p + q) → ℝ :=
  fun i ↦ if i.1 < p then 1 else -1

@[simp]
theorem twoBlockSign_apply (p q : ℕ) (i : Fin (p + q)) :
    twoBlockSign p q i = if i.1 < p then 1 else -1 := by
  unfold twoBlockSign; rfl

/-- The four-block sign pattern `[1_p, 0_{z₁}, -1_q, 0_{z₂}]` in `ℝ^{p + z₁ + q + z₂}`. -/
def fourBlockSign (p z₁ q z₂ : ℕ) : Fin (p + z₁ + q + z₂) → ℝ :=
  fun i ↦
    if i.1 < p then 1
    else if i.1 < p + z₁ then 0
    else if i.1 < p + z₁ + q then -1
    else 0

@[simp]
theorem fourBlockSign_apply (p z₁ q z₂ : ℕ) (i : Fin (p + z₁ + q + z₂)) :
    fourBlockSign p z₁ q z₂ i =
      if i.1 < p then 1
      else if i.1 < p + z₁ then 0
      else if i.1 < p + z₁ + q then -1
      else 0 := by
  unfold fourBlockSign; rfl

/-- Causal geometric impulse response `g(t) = a^t` for `t ≥ 0` (`0` for `t < 0`). -/
def geomImpulse (a : ℝ) (t : ℤ) : ℝ :=
  if 0 ≤ t then a ^ t.toNat else 0

@[simp]
theorem geomImpulse_nat (a : ℝ) (n : ℕ) : geomImpulse a (n : ℤ) = a ^ n := by
  unfold geomImpulse; simp

@[simp]
theorem geomImpulse_of_neg {a : ℝ} {t : ℤ} (ht : t < 0) : geomImpulse a t = 0 := by
  unfold geomImpulse; simp [not_le_of_gt ht]

theorem memℓp_geomImpulse {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) : Memℓp (geomImpulse a) 1 := by
  rw [memℓp_gen_iff (ENNReal.toReal_one.symm ▸ zero_lt_one)]
  simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs]
  have h1 : Summable fun n : ℕ ↦ |geomImpulse a (n : ℤ)| := by
    simpa [abs_of_nonneg (pow_nonneg ha0 _)] using summable_geometric_of_lt_one ha0 ha1
  have h2 : Summable fun n : ℕ ↦ |geomImpulse a (-((n : ℤ) + 1))| := by
    have hzero : (fun n : ℕ ↦ |geomImpulse a (-((n : ℤ) + 1))|) = 0 := by
      ext n
      rw [geomImpulse_of_neg (by omega), abs_zero]
      rfl
    rw [hzero]
    exact summable_zero
  exact Summable.of_nat_of_neg_add_one h1 h2

theorem geomImpulse_isMonoDecImpulse {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    IsMonoDecImpulse (geomImpulse a) := by
  refine ⟨memℓp_geomImpulse ha0.le ha1, 0, fun t ↦ ?_, fun s t hs hst ↦ ?_⟩
  · rcases le_or_gt 0 t with ht | ht
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le ht
      simp [pow_ne_zero n ha0.ne']
    · simp [ht]
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hs
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (hs.trans hst.le)
    have hmn : m < n := by exact_mod_cast hst
    simp only [geomImpulse_nat]
    exact pow_lt_pow_right_of_lt_one₀ ha0 ha1 hmn

theorem geomImpulse_isConvexImpulse {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    IsConvexImpulse (geomImpulse a) := by
  refine ⟨geomImpulse_isMonoDecImpulse ha0 ha1, 0, fun t ↦ ?_, fun t ht ↦ ?_⟩
  · rcases le_or_gt 0 t with ht' | ht'
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le ht'
      simp [pow_ne_zero n ha0.ne']
    · simp [ht']
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le ht
    have h1 : ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) := by push_cast; rfl
    have h2 : ((n : ℤ) + 2) = ((n + 2 : ℕ) : ℤ) := by push_cast; rfl
    rw [h1, h2, geomImpulse_nat, geomImpulse_nat, geomImpulse_nat]
    have hsq : 0 ≤ a ^ n * (1 - a) ^ 2 := mul_nonneg (pow_nonneg ha0.le n) (sq_nonneg _)
    have hdiff : a ^ (n + 2) - a ^ (n + 1) - (a ^ (n + 1) - a ^ n) = a ^ n * (1 - a) ^ 2 := by
      ring
    linarith

/-- Closed-form transfer function `G(z) = z / (z - a)` for `geomImpulse a` when
`‖(a : ℂ)‖ < ‖z‖`. -/
theorem transferFun_geomImpulse {a : ℝ} {z : ℂ} (hz : ‖(a : ℂ)‖ < ‖z‖) :
    transferFun (geomImpulse a) z = z / (z - (a : ℂ)) := by
  have hz0 : z ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hz
    exact not_lt_of_ge (norm_nonneg _) hz
  have hsub : z - (a : ℂ) ≠ 0 := by
    intro h0
    have hza : z = (a : ℂ) := sub_eq_zero.mp h0
    rw [hza] at hz
    exact lt_irrefl _ hz
  have hnorm : ‖(a : ℂ) * z⁻¹‖ < 1 := by
    rw [norm_mul, norm_inv]
    have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    calc
      ‖(a : ℂ)‖ * ‖z‖⁻¹ < ‖z‖ * ‖z‖⁻¹ := mul_lt_mul_of_pos_right hz (inv_pos.mpr hzpos)
      _ = 1 := mul_inv_cancel₀ hzpos.ne'
  rw [transferFun_def]
  have hpow : (fun t : ℕ ↦ ((geomImpulse a (t : ℤ) : ℝ) : ℂ) * z⁻¹ ^ t) =
      fun t : ℕ ↦ ((a : ℂ) * z⁻¹) ^ t := by
    ext t
    simp [mul_pow]
  rw [hpow, tsum_geometric_of_norm_lt_one hnorm]
  field_simp [hz0, hsub]

/-- Non-vacuity witness showing the standing hypotheses `IsMonoDecImpulse` and
`IsUnimodalOscillationPattern` are jointly inhabited (`P = 2`, `g(t) = (1/2)^t`,
`u(t) = (-1)^t`). -/
theorem standing_hypotheses_nonvacuous :
    ∃ (g : ℤ → ℝ) (P : ℕ) (u : ℤ → ℝ),
      IsMonoDecImpulse g ∧ IsUnimodalOscillationPattern P u := by
  let g := geomImpulse (1 / 2)
  have hg := geomImpulse_isMonoDecImpulse
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  let u : ℤ → ℝ := periodicExt (by norm_num : 0 < 2) ![1, -1]
  have htrunc : truncation 2 u = ![1, -1] := truncation_periodicExt (by norm_num) ![1, -1]
  have hw2 :
      Matrix.cyclicWeakSignChanges (Matrix.cyclicForwardDiff (![1, -1] : Fin 2 → ℝ)) = 2 := by
    refine le_antisymm (Matrix.cyclicWeakSignChanges_le_two_of_le_three (by norm_num) _) ?_
    have hrot0 : finRotate 2 0 = 1 := by decide
    have hrot1 : finRotate 2 1 = 0 := by decide
    have hdiff0 : Matrix.cyclicForwardDiff (![1, -1] : Fin 2 → ℝ) 0 = -2 := by
      simp [Matrix.cyclicForwardDiff_apply, hrot0]; norm_num
    have hdiff1 : Matrix.cyclicForwardDiff (![1, -1] : Fin 2 → ℝ) 1 = 2 := by
      simp [Matrix.cyclicForwardDiff_apply, hrot1]; norm_num
    refine (Matrix.two_le_cyclicWeakSignChanges_iff _).mpr ⟨1, 0, 1, ?_, ?_⟩
    · rw [hdiff1]; simp
    · rw [hdiff0]; simp
  have hs2 : Matrix.cyclicStrongSignChanges (![1, -1] : Fin 2 → ℝ) = 2 := by
    rw [Matrix.cyclicStrongSignChanges_eq_weakSignChanges_of_forall_ne_zero (fun i ↦ by
      fin_cases i <;> norm_num)]
    refine le_antisymm (Matrix.cyclicWeakSignChanges_le_two_of_le_three (by norm_num) _) ?_
    exact (Matrix.two_le_cyclicWeakSignChanges_iff _).mpr ⟨0, 1, 1, by simp, by simp⟩
  have hu : IsUnimodalOscillationPattern 2 u := by
    refine ⟨by norm_num, periodic_periodicExt (by norm_num) ![1, -1], ?_, ?_⟩
    · rw [htrunc]; exact hw2
    · rw [htrunc]; exact hs2
  exact ⟨g, 2, u, hg, hu⟩

end AssumptionsAndOscillations

end Papers.arxiv_2504_05941
