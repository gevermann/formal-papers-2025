module

/- Source paper attribution (adapted work):
   Adapted from Ernesto Araya, Hemant Tyagi (https://arxiv.org/abs/2511.18553); copyright (c)
   2026 the author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   Papers/arxiv-2511.18553/README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ernesto Araya and Hemant Tyagi,
"Matching correlated VAR time series", arXiv:2511.18553 (staged 2026-06-14 source),
https://arxiv.org/abs/2511.18553. Original paper copyright (c) 2026 Ernesto Araya and
Hemant Tyagi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of the CC BY 4.0 legal code at
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2511.18553/README.md.
-/

public import Papers.arxiv_2511_18553.CycleMatrix
public import Papers.arxiv_2511_18553.Defs
public import TauCeti.Analysis.Matrix.L2OpNorm

import PaperLib.Analysis.Matrix.BlockGershgorin.Toeplitz
import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Probability.Distributions.Gaussian.QuadraticForm

/-!
# Augmenting Cycles, Cycle Counting, and Gaussian Tail Bounds for CVAR(1)

This module formalizes the deterministic augmenting-cycle decomposition of the linear assignment
estimator and Gaussian conditional-tail probability bounds for 2-cycles and general `t`-cycles.

## Main declarations

* `Papers.«arxiv-2511.18553».IsAugmentingCycle`, `Papers.«arxiv-2511.18553».IsCanonicalCycle`,
  `Papers.«arxiv-2511.18553».canonicalCycles`, `Papers.«arxiv-2511.18553».augmentingCyclesOf`:
  augmenting-cycle predicate, canonical cycle representatives with maximum index at position `0`,
  counting bound `t * (canonicalCycles t T).card ≤ T ^ t`, and Borel measurability of
  `(augmentingCyclesOf W t).card`.
* `Papers.«arxiv-2511.18553».isLAEstimator_iff_perm_one`,
  `Papers.«arxiv-2511.18553».card_mismatchSet_eq_card_mismatchSet_one`,
  `Papers.«arxiv-2511.18553».card_mismatchSet_le_sum_augmentingCycles`:
  reduction of arbitrary ground-truth `πStar` to `1` and deterministic mismatch bound via disjoint
  augmenting cycles of `πStar.symm.trans πHat`.
* `Papers.«arxiv-2511.18553».isAugmentingCycle_similarityMat_iff`,
  `Papers.«arxiv-2511.18553».isAugmentingCycle_two_iff`:
  algebraic equivalences for augmenting `t`-cycles and `2`-cycles.
* `Papers.«arxiv-2511.18553».hasLaw_sum_inner_pi_stdGaussian`,
  `Papers.«arxiv-2511.18553».twoCycleVar1`, `Papers.«arxiv-2511.18553».twoCycleVar2`,
  `Papers.«arxiv-2511.18553».hasLaw_twoCycle_gaussian`,
  `Papers.«arxiv-2511.18553».twoCycle_sigma_bound`,
  `Papers.«arxiv-2511.18553».measure_isAugmentingCycle_two_le`:
  Gaussian linear-functional law and the warm-up `2`-cycle probability bound.
* `Papers.«arxiv-2511.18553».cycleCondCoeff`, `Papers.«arxiv-2511.18553».barSigmaSq`,
  `Papers.«arxiv-2511.18553».varTrajectory_cond_inner_eq`,
  `Papers.«arxiv-2511.18553».barSigmaSq_le_div_pow_three`,
  `Papers.«arxiv-2511.18553».measure_isAugmentingCycle_le`:
  block-Toeplitz conditional-variance bound and general `t`-cycle probability bound.

## Source correspondence

* `analysis.tex`:
  * `\label{sec:analysis_upper_bound}` (`\label{eq:augmenting}`): `IsAugmentingCycle`,
    `IsCanonicalCycle`, `canonicalCycles`, `augmentingCyclesOf`,
    `card_mismatchSet_le_sum_augmentingCycles`.
  * `\label{subsec:analsysis_LA_2cycle}` (`\label{lem:Gaussian_2cycles}`,
    `\label{eq:sigma_bound}`, `\label{eq:2cycle_fin_bound}`): `isAugmentingCycle_two_iff`,
    `twoCycleVar1`, `twoCycleVar2`, `hasLaw_twoCycle_gaussian`, `twoCycle_sigma_bound`,
    `measure_isAugmentingCycle_two_le`.
  * `\label{subsec:analsysis_LA_gen_cycle}` (`\label{prop:tcycles}`,
    `\label{eq:augmenting_proba_bound}`) and `\label{subsec:proof_Prop_tcycles}`:
    `isAugmentingCycle_similarityMat_iff`, `cycleCondCoeff`, `barSigmaSq`,
    `varTrajectory_cond_inner_eq`, `barSigmaSq_le_div_pow_three`,
    `measure_isAugmentingCycle_le`.
* `appendix_proofs.tex`:
  * `\label{app:proof_Gaussian_2cycles}`: `twoCycleVar1`, `twoCycleVar2`, `twoCycle_sigma_bound`.

-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2511_18553

/-! ### 1. Augmenting cycles, canonical cycle counting, and cycle decomposition -/

section CycleCounting

/-- A `t`-tuple `c : Fin t → Fin T` is an augmenting cycle for similarity matrix `W` if its cyclic
edge weight sum is at least its diagonal sum. -/
def IsAugmentingCycle {T t : ℕ} (W : Matrix (Fin T) (Fin T) ℝ) (c : Fin t → Fin T) : Prop :=
  ∑ k : Fin t, W (c k) (c k) ≤ ∑ k : Fin t, W (c k) (c (cycleNext k))

/-- Definitional expansion of `IsAugmentingCycle`. -/
lemma isAugmentingCycle_def {T t : ℕ} (W : Matrix (Fin T) (Fin T) ℝ) (c : Fin t → Fin T) :
    IsAugmentingCycle W c =
      (∑ k : Fin t, W (c k) (c k) ≤ ∑ k : Fin t, W (c k) (c (cycleNext k))) := by rfl

/-- Unfolding equivalence for `IsAugmentingCycle`. -/
@[simp, grind =]
lemma isAugmentingCycle_iff {T t : ℕ} (W : Matrix (Fin T) (Fin T) ℝ) (c : Fin t → Fin T) :
    IsAugmentingCycle W c ↔
      ∑ k : Fin t, W (c k) (c k) ≤ ∑ k : Fin t, W (c k) (c (cycleNext k)) := by
  rw [isAugmentingCycle_def]

/-- A tuple `c : Fin t → Fin T` (with `0 < t`) is canonical if it is injective and places its
unique maximum vertex at index `0`. -/
def IsCanonicalCycle {t T : ℕ} (ht : 0 < t) (c : Fin t → Fin T) : Prop :=
  Function.Injective c ∧ ∀ k : Fin t, k ≠ ⟨0, ht⟩ → c k < c ⟨0, ht⟩

/-- Definitional expansion of `IsCanonicalCycle`. -/
lemma isCanonicalCycle_def {t T : ℕ} (ht : 0 < t) (c : Fin t → Fin T) :
    IsCanonicalCycle ht c =
      (Function.Injective c ∧ ∀ k : Fin t, k ≠ ⟨0, ht⟩ → c k < c ⟨0, ht⟩) := by rfl

/-- Unfolding equivalence for `IsCanonicalCycle`. -/
@[simp, grind =]
lemma isCanonicalCycle_iff {t T : ℕ} (ht : 0 < t) (c : Fin t → Fin T) :
    IsCanonicalCycle ht c ↔
      Function.Injective c ∧ ∀ k : Fin t, k ≠ ⟨0, ht⟩ → c k < c ⟨0, ht⟩ := by
  rw [isCanonicalCycle_def]

/-- A canonical cycle is injective. -/
lemma IsCanonicalCycle.injective {t T : ℕ} {ht : 0 < t} {c : Fin t → Fin T}
    (hc : IsCanonicalCycle ht c) : Function.Injective c :=
  (isCanonicalCycle_iff ht c).mp hc |>.1

/-- Every non-initial vertex of a canonical cycle is strictly smaller than `c ⟨0, ht⟩`. -/
lemma IsCanonicalCycle.lt_zero {t T : ℕ} {ht : 0 < t} {c : Fin t → Fin T}
    (hc : IsCanonicalCycle ht c) {k : Fin t} (hk : k ≠ ⟨0, ht⟩) : c k < c ⟨0, ht⟩ :=
  ((isCanonicalCycle_iff ht c).mp hc).2 k hk

/-- Every vertex of a canonical cycle is at most `c ⟨0, ht⟩`. -/
lemma IsCanonicalCycle.le_zero {t T : ℕ} {ht : 0 < t} {c : Fin t → Fin T}
    (hc : IsCanonicalCycle ht c) (k : Fin t) : c k ≤ c ⟨0, ht⟩ := by
  by_cases hk : k = ⟨0, ht⟩
  · subst hk; exact le_rfl
  · exact (hc.lt_zero hk).le

/-- The finset of canonical `t`-cycles in `Fin T` (empty when `t < 2`). -/
def canonicalCycles (t T : ℕ) : Finset (Fin t → Fin T) :=
  @Finset.filter (Fin t → Fin T)
    (fun c ↦ if ht : 2 ≤ t then IsCanonicalCycle (by omega) c else False)
    (Classical.decPred _) Finset.univ

/-- Definitional expansion of `canonicalCycles`. -/
lemma canonicalCycles_def (t T : ℕ) :
    canonicalCycles t T =
      @Finset.filter (Fin t → Fin T)
        (fun c ↦ if ht : 2 ≤ t then IsCanonicalCycle (by omega) c else False)
        (Classical.decPred _) Finset.univ := by rfl

/-- Membership characterization for `canonicalCycles`. -/
@[simp, grind =]
theorem mem_canonicalCycles_iff {t T : ℕ} (c : Fin t → Fin T) :
    c ∈ canonicalCycles t T ↔ ∃ ht : 2 ≤ t, IsCanonicalCycle (by omega) c := by
  rw [canonicalCycles_def, @Finset.mem_filter _ _ (Classical.decPred _)]
  by_cases ht : 2 ≤ t <;> simp [ht]

/-- Membership characterization for `canonicalCycles` when `2 ≤ t`. -/
theorem mem_canonicalCycles_iff_of_le {t T : ℕ} (ht : 2 ≤ t) (c : Fin t → Fin T) :
    c ∈ canonicalCycles t T ↔ IsCanonicalCycle (by omega) c := by
  simp [ht]

/-- For `t < 2`, `canonicalCycles t T` is empty. -/
theorem canonicalCycles_eq_empty_of_lt {t T : ℕ} (ht : t < 2) :
    canonicalCycles t T = ∅ := by
  ext c; simp only [mem_canonicalCycles_iff, Finset.notMem_empty, iff_false]
  rintro ⟨h2, -⟩; omega

/-- Counting bound for canonical cycles: `t * (canonicalCycles t T).card ≤ T ^ t`. -/
theorem card_mul_canonicalCycles_le {t T : ℕ} (ht : 2 ≤ t) :
    t * (canonicalCycles t T).card ≤ T ^ t := by
  have ht0 : 0 < t := by omega
  let shift : (Fin t → Fin T) × Fin t → Fin t → Fin T :=
    fun p j ↦ p.1 ⟨(j.1 + p.2.1) % t, Nat.mod_lt _ ht0⟩
  have hinj : ∀ p₁ ∈ canonicalCycles t T ×ˢ (Finset.univ : Finset (Fin t)),
      ∀ p₂ ∈ canonicalCycles t T ×ˢ (Finset.univ : Finset (Fin t)),
      shift p₁ = shift p₂ → p₁ = p₂ := by
    rintro ⟨c₁, r₁⟩ hp₁ ⟨c₂, r₂⟩ hp₂ hsh
    rw [Finset.mem_product, mem_canonicalCycles_iff_of_le ht] at hp₁ hp₂
    have hc₁ := hp₁.1; have hc₂ := hp₂.1
    have hj_eq : ∀ (c : Fin t → Fin T) (r : Fin t),
        shift (c, r) ⟨(t - r.1) % t, Nat.mod_lt _ ht0⟩ = c ⟨0, ht0⟩ := fun c r ↦ by
      dsimp [shift]; congr 1; apply Fin.ext
      change ((t - r.1) % t + r.1) % t = 0
      rw [Nat.mod_add_mod, show t - r.1 + r.1 = t by omega, Nat.mod_self]
    let j₁ : Fin t := ⟨(t - r₁.1) % t, Nat.mod_lt _ ht0⟩
    let j₂ : Fin t := ⟨(t - r₂.1) % t, Nat.mod_lt _ ht0⟩
    have hmax : c₁ ⟨0, ht0⟩ = c₂ ⟨0, ht0⟩ := le_antisymm
      (by rw [← hj_eq c₁ r₁, congrFun hsh j₁]; exact hc₂.le_zero _)
      (by rw [← hj_eq c₂ r₂, ← congrFun hsh j₂]; exact hc₁.le_zero _)
    have hzero : c₂ ⟨(j₁.1 + r₂.1) % t, Nat.mod_lt _ ht0⟩ = c₂ ⟨0, ht0⟩ := by
      calc c₂ ⟨(j₁.1 + r₂.1) % t, Nat.mod_lt _ ht0⟩ = shift (c₂, r₂) j₁ := rfl
        _ = shift (c₁, r₁) j₁ := (congrFun hsh j₁).symm
        _ = c₂ ⟨0, ht0⟩ := (hj_eq c₁ r₁).trans hmax
    have hk2_mod : (j₁.1 + r₂.1) % t = 0 := congrArg Fin.val (hc₂.injective hzero)
    have hr_eq : r₁ = r₂ := by
      ext; dsimp [j₁] at hk2_mod
      rcases eq_or_ne r₁.1 0 with hr10 | hr10
      · simp only [hr10, Nat.sub_zero, Nat.mod_self, zero_add,
          Nat.mod_eq_of_lt r₂.isLt] at hk2_mod
        omega
      · rw [Nat.mod_eq_of_lt (show t - r₁.1 < t by omega)] at hk2_mod
        obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hk2_mod
        have := r₁.isLt; have := r₂.isLt
        rcases q with _ | _ | q
        · omega
        · omega
        · have hle : t * 2 ≤ t * (q + 1 + 1) := Nat.mul_le_mul_left t (by omega)
          omega
    subst hr_eq
    have hc_eq : c₁ = c₂ := by
      ext k
      let j : Fin t := ⟨(k.1 + (t - r₁.1)) % t, Nat.mod_lt _ ht0⟩
      have hj_mod : (j.1 + r₁.1) % t = k.1 := by
        dsimp [j]
        rw [Nat.mod_add_mod, show k.1 + (t - r₁.1) + r₁.1 = k.1 + t by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
      have hjk : ∀ c, shift (c, r₁) j = c k := fun c ↦ by
        dsimp [shift]; congr 1; exact Fin.ext hj_mod
      rw [← hjk c₁, ← hjk c₂, congrFun hsh j]
    exact Prod.ext hc_eq rfl
  have hle := Finset.card_le_univ
    ((canonicalCycles t T ×ˢ (Finset.univ : Finset (Fin t))).image shift)
  rw [Finset.card_image_iff.mpr hinj, Finset.card_product, Finset.card_univ, Fintype.card_fin,
    mul_comm, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hle
  exact hle

/-- The finset of canonical augmenting `t`-cycles for similarity matrix `W`. -/
def augmentingCyclesOf {T : ℕ} (W : Matrix (Fin T) (Fin T) ℝ) (t : ℕ) :
    Finset (Fin t → Fin T) :=
  @Finset.filter (Fin t → Fin T) (fun c ↦ IsAugmentingCycle W c) (Classical.decPred _)
    (canonicalCycles t T)

/-- Definitional expansion of `augmentingCyclesOf`. -/
lemma augmentingCyclesOf_def {T : ℕ} (W : Matrix (Fin T) (Fin T) ℝ) (t : ℕ) :
    augmentingCyclesOf W t =
      @Finset.filter (Fin t → Fin T) (fun c ↦ IsAugmentingCycle W c) (Classical.decPred _)
        (canonicalCycles t T) := by rfl

/-- Membership characterization for `augmentingCyclesOf`. -/
@[simp, grind =]
theorem mem_augmentingCyclesOf_iff {T : ℕ} (W : Matrix (Fin T) (Fin T) ℝ) (t : ℕ)
    (c : Fin t → Fin T) :
    c ∈ augmentingCyclesOf W t ↔ c ∈ canonicalCycles t T ∧ IsAugmentingCycle W c := by
  rw [augmentingCyclesOf_def, @Finset.mem_filter _ _ (Classical.decPred _)]

/-- Every canonical augmenting cycle is a canonical cycle. -/
theorem augmentingCyclesOf_subset_canonicalCycles {T : ℕ} (W : Matrix (Fin T) (Fin T) ℝ)
    (t : ℕ) : augmentingCyclesOf W t ⊆ canonicalCycles t T := fun _ hc ↦
  (mem_augmentingCyclesOf_iff W t _).mp hc |>.1

/-- Cardinality bound `t * (augmentingCyclesOf W t).card ≤ T ^ t` for `2 ≤ t`. -/
theorem card_mul_augmentingCyclesOf_le {T : ℕ} (W : Matrix (Fin T) (Fin T) ℝ) {t : ℕ}
    (ht : 2 ≤ t) : t * (augmentingCyclesOf W t).card ≤ T ^ t :=
  (Nat.mul_le_mul_left t (Finset.card_le_card
    (augmentingCyclesOf_subset_canonicalCycles W t))).trans (card_mul_canonicalCycles_le ht)

/-- For a fixed `c`, `{W | IsAugmentingCycle W c}` is Borel measurable. -/
theorem measurableSet_isAugmentingCycle {T t : ℕ} (c : Fin t → Fin T) :
    MeasurableSet {W : Matrix (Fin T) (Fin T) ℝ | IsAugmentingCycle W c} := by
  have hL : Continuous fun W : Matrix (Fin T) (Fin T) ℝ ↦ ∑ k : Fin t, W (c k) (c k) :=
    continuous_finsetSum Finset.univ fun k _ ↦
      (continuous_apply (c k)).comp (continuous_apply (c k))
  have hR : Continuous fun W : Matrix (Fin T) (Fin T) ℝ ↦
      ∑ k : Fin t, W (c k) (c (cycleNext k)) :=
    continuous_finsetSum Finset.univ fun k _ ↦
      (continuous_apply (c (cycleNext k))).comp (continuous_apply (c k))
  simpa only [Set.preimage_ofPred_eq, isAugmentingCycle_iff] using
    (isClosed_le hL hR).measurableSet

/-- The count `(augmentingCyclesOf W t).card` is a Borel-measurable function of `W`. -/
@[fun_prop]
theorem measurable_card_augmentingCyclesOf (t T : ℕ) :
    Measurable (fun W : Matrix (Fin T) (Fin T) ℝ ↦ (augmentingCyclesOf W t).card) := by
  classical
  have heq : (fun W : Matrix (Fin T) (Fin T) ℝ ↦ (augmentingCyclesOf W t).card) =
      fun W ↦ ∑ c ∈ canonicalCycles t T, if IsAugmentingCycle W c then (1 : ℕ) else 0 := by
    ext W; rw [augmentingCyclesOf_def, Finset.card_filter]
  rw [heq]
  exact Finset.measurable_sum (canonicalCycles t T) fun c _ ↦
    Measurable.ite (measurableSet_isAugmentingCycle c) measurable_const measurable_const

/-- Reduction of `IsLAEstimator X XSharp πHat` to the identity ground-truth permutation `1`. -/
theorem isLAEstimator_iff_perm_one {d T : ℕ} (X XSharp : Matrix (Fin d) (Fin T) ℝ)
    (πHat πStar : Equiv.Perm (Fin T)) :
    IsLAEstimator X XSharp πHat ↔
      IsLAEstimator X (XSharp * permMat πStar) (πStar.symm.trans πHat) := by
  rw [isLAEstimator_iff_similarityMat, isLAEstimator_iff_similarityMat]
  have hsum_eq : ∀ π : Equiv.Perm (Fin T),
      ∑ t : Fin T, similarityMat X (XSharp * permMat πStar) t ((πStar.symm.trans π) t) =
        ∑ u : Fin T, similarityMat X XSharp u (π u) := fun π ↦ by
    have hterm : ∀ t : Fin T,
        similarityMat X (XSharp * permMat πStar) t ((πStar.symm.trans π) t) =
          similarityMat X XSharp (πStar.symm t) (π (πStar.symm t)) := fun t ↦ by
      rw [similarityMat_apply, similarityMat_apply, colVec_mul_permMat, Equiv.trans_apply]
    simp_rw [hterm]
    exact Equiv.sum_comp πStar.symm (fun u ↦ similarityMat X XSharp u (π u))
  constructor
  · intro h σ
    have hid : πStar.symm.trans (πStar.trans σ) = σ := by ext t; simp
    conv_lhs => rw [← hid]
    rw [hsum_eq (πStar.trans σ), hsum_eq πHat]
    exact h (πStar.trans σ)
  · intro h π
    rw [← hsum_eq π, ← hsum_eq πHat]
    exact h (πStar.symm.trans π)

/-- The mismatch cardinality between `πHat` and `πStar` equals that between
`πStar.symm.trans πHat` and `1`. -/
theorem card_mismatchSet_eq_card_mismatchSet_one {T : ℕ} (πHat πStar : Equiv.Perm (Fin T)) :
    (mismatchSet πHat πStar).card = (mismatchSet (πStar.symm.trans πHat) 1).card := by
  refine (Finset.card_bij (fun t _ ↦ πStar.symm t) ?_ ?_ ?_).symm
  · intro t ht; rw [mem_mismatchSet_iff, Equiv.Perm.one_apply, Equiv.trans_apply] at ht
    rw [mem_mismatchSet_iff]; simpa only [Equiv.apply_symm_apply] using ht
  · intro _ _ _ _ heq; exact πStar.symm.injective heq
  · intro u hu; rw [mem_mismatchSet_iff] at hu
    refine ⟨πStar u, ?_, πStar.symm_apply_apply u⟩
    rw [mem_mismatchSet_iff, Equiv.Perm.one_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
    exact hu

private lemma cycleFactor_mem_augmentingCyclesOf {d T : ℕ}
    (X XSharp : Matrix (Fin d) (Fin T) ℝ) {σHat : Equiv.Perm (Fin T)}
    (hla : IsLAEstimator X XSharp σHat) {γ : Equiv.Perm (Fin T)}
    (hγ : γ ∈ σHat.cycleFactorsFinset) :
    let hcyc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hγ).1
    let m₀ := γ.support.max' hcyc.nonempty_support
    γ.support.card ∈ Finset.Icc 2 T ∧
      (fun k : Fin γ.support.card ↦ (γ ^ k.1) m₀) ∈
        augmentingCyclesOf (similarityMat X XSharp) γ.support.card := by
  intro hcyc m₀
  let W := similarityMat X XSharp
  have hagree : ∀ a ∈ γ.support, γ a = σHat a := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hγ).2
  have h2 : 2 ≤ γ.support.card := hcyc.two_le_card_support
  have ht0 : 0 < γ.support.card := by omega
  have hleT : γ.support.card ≤ T := by simpa using Finset.card_le_univ γ.support
  have hm₀_mem : m₀ ∈ γ.support := Finset.max'_mem _ hcyc.nonempty_support
  have hcycon : γ.IsCycleOn (γ.support : Set (Fin T)) := by
    convert hcyc.isCycleOn using 1; ext x; simp [Equiv.Perm.mem_support]
  let c : Fin γ.support.card → Fin T := fun k ↦ (γ ^ k.1) m₀
  have hmem_k : ∀ k : Fin γ.support.card, c k ∈ γ.support := fun k ↦
    Equiv.Perm.pow_apply_mem_support.mpr hm₀_mem
  have hinj : Function.Injective c := fun k₁ k₂ heq ↦
    Fin.ext (hcycon.injOn_pow_apply hm₀_mem k₁.isLt k₂.isLt heq)
  have hmax : ∀ k : Fin γ.support.card, k ≠ ⟨0, ht0⟩ → c k < c ⟨0, ht0⟩ := fun k hk ↦ by
    have hne : c k ≠ c ⟨0, ht0⟩ := fun heq ↦ hk (hinj heq)
    have h0 : c ⟨0, ht0⟩ = m₀ := by simp [c]
    rw [h0] at hne ⊢
    exact lt_of_le_of_ne (Finset.le_max' _ _ (hmem_k k)) hne
  have hcan : c ∈ canonicalCycles γ.support.card T :=
    (mem_canonicalCycles_iff_of_le h2 _).mpr ⟨hinj, hmax⟩
  have hnext : ∀ k : Fin γ.support.card, c (cycleNext k) = γ (c k) := fun k ↦ by
    by_cases hlt : k.1 + 1 < γ.support.card
    · rw [cycleNext_lt hlt]; dsimp [c]; rw [Fin.val_mk, pow_succ', Equiv.Perm.mul_apply]
    · have hlast : k.1 = γ.support.card - 1 := by omega
      rw [cycleNext_last ht0 hlast]; dsimp [c]
      rw [Fin.val_mk, pow_zero, Equiv.Perm.one_apply, ← Equiv.Perm.mul_apply, ← pow_succ',
        show k.1 + 1 = γ.support.card by omega]
      exact (hcycon.pow_card_apply hm₀_mem).symm
  let τ : Equiv.Perm (Fin T) := γ⁻¹ * σHat
  have hopt := (isLAEstimator_iff_similarityMat X XSharp σHat).mp hla τ
  have hτ_in : ∀ i ∈ γ.support, τ i = i := fun i hi ↦ by
    change (γ⁻¹ * σHat) i = i; rw [Equiv.Perm.mul_apply, ← hagree i hi]
    exact γ.symm_apply_apply i
  have hτ_out : ∀ i, i ∉ γ.support → τ i = σHat i := fun i hi ↦ by
    have hσ_out : σHat i ∉ γ.support := fun hmem' ↦
      hi ((Equiv.Perm.mem_cycleFactorsFinset_support hγ i).mp hmem')
    rw [Equiv.Perm.notMem_support] at hσ_out
    change (γ⁻¹ * σHat) i = σHat i; rw [Equiv.Perm.mul_apply]
    exact γ.inv_eq_iff_eq.mpr hσ_out.symm
  have hsplit_lhs : ∑ i : Fin T, W i (τ i) =
      (∑ i ∈ γ.support, W i i) + ∑ i ∈ Finset.univ.filter (· ∉ γ.support), W i (σHat i) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ γ.support)]
    congr 1
    · simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [hτ_in i hi]
    · exact Finset.sum_congr rfl fun i hi ↦ by rw [hτ_out i (Finset.mem_filter.mp hi).2]
  have hsplit_rhs : ∑ i : Fin T, W i (σHat i) =
      (∑ i ∈ γ.support, W i (γ i)) +
        ∑ i ∈ Finset.univ.filter (· ∉ γ.support), W i (σHat i) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ γ.support)]
    congr 1
    · simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [hagree i hi]
  rw [hsplit_lhs, hsplit_rhs, add_le_add_iff_right] at hopt
  have hsub : Finset.univ.image c = γ.support :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun k _ ↦ hmem_k k)
      (by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin])
  have hbij_sum : ∀ f : Fin T → ℝ, ∑ k : Fin γ.support.card, f (c k) = ∑ i ∈ γ.support, f i :=
    fun f ↦ by conv_rhs => rw [← hsub, Finset.sum_image fun _ _ _ _ h ↦ hinj h]
  have haug : IsAugmentingCycle W c := by
    rw [isAugmentingCycle_iff]
    have hl := hbij_sum fun i ↦ W i i; have hr := hbij_sum fun i ↦ W i (γ i)
    simp_rw [hnext]; linarith
  exact ⟨Finset.mem_Icc.mpr ⟨h2, hleT⟩, (mem_augmentingCyclesOf_iff W _ _).mpr ⟨hcan, haug⟩⟩

/-- Deterministic cycle decomposition bound: the number of mismatched indices of any linear
assignment estimator is at most `∑ t ∈ Icc 2 T, t * (augmentingCyclesOf W t).card` for
`W = similarityMat X (XSharp * permMat πStar)`. -/
theorem card_mismatchSet_le_sum_augmentingCycles {d T : ℕ}
    (X XSharp : Matrix (Fin d) (Fin T) ℝ) {πHat πStar : Equiv.Perm (Fin T)}
    (hla : IsLAEstimator X XSharp πHat) :
    (mismatchSet πHat πStar).card ≤
      ∑ t ∈ Finset.Icc 2 T,
        t * (augmentingCyclesOf (similarityMat X (XSharp * permMat πStar)) t).card := by
  classical
  let σHat : Equiv.Perm (Fin T) := πStar.symm.trans πHat
  have hla' : IsLAEstimator X (XSharp * permMat πStar) σHat :=
    (isLAEstimator_iff_perm_one X XSharp πHat πStar).mp hla
  rw [card_mismatchSet_eq_card_mismatchSet_one πHat πStar]
  have hsupp_eq : mismatchSet σHat 1 = σHat.support := by
    ext t; simp [mem_mismatchSet_iff, Equiv.Perm.mem_support]
  rw [hsupp_eq]
  have hsupp_sub : σHat.support ⊆ σHat.cycleFactorsFinset.biUnion Equiv.Perm.support := fun x hx ↦
    Finset.mem_biUnion.mpr
      (Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset.mp hx)
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := σHat.cycleFactorsFinset) (t := Finset.Icc 2 T) (g := fun γ ↦ γ.support.card)
    (fun γ hγ ↦ (cycleFactor_mem_augmentingCyclesOf X (XSharp * permMat πStar) hla' hγ).1)
    (fun γ ↦ γ.support.card)
  refine ((Finset.card_le_card hsupp_sub).trans Finset.card_biUnion_le).trans ?_
  rw [← hfib]
  refine Finset.sum_le_sum fun t ht ↦ ?_
  have ht0 : 0 < t := by linarith [(Finset.mem_Icc.mp ht).1]
  have hT0 : 0 < T := by linarith [(Finset.mem_Icc.mp ht).1, (Finset.mem_Icc.mp ht).2]
  have hsum_t :
      ∑ γ ∈ σHat.cycleFactorsFinset.filter (fun γ ↦ γ.support.card = t), γ.support.card =
        t * (σHat.cycleFactorsFinset.filter (fun γ ↦ γ.support.card = t)).card := by
    rw [Finset.sum_congr rfl fun γ hγ ↦ (Finset.mem_filter.mp hγ).2, Finset.sum_const,
      smul_eq_mul, mul_comm]
  rw [hsum_t]
  refine Nat.mul_le_mul_left t ?_
  let f : Equiv.Perm (Fin T) → Fin t → Fin T := fun γ k ↦
    if h : γ.support.Nonempty then (γ ^ k.1) (γ.support.max' h) else ⟨0, hT0⟩
  refine Finset.card_le_card_of_injOn f (fun γ hγ_mem ↦ ?_) (fun γ₁ h₁ γ₂ h₂ heq ↦ ?_)
  · have hγ := (Finset.mem_filter.mp hγ_mem).1
    have ht_eq : γ.support.card = t := (Finset.mem_filter.mp hγ_mem).2
    have hres := cycleFactor_mem_augmentingCyclesOf X (XSharp * permMat πStar) hla' hγ
    have hcyc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hγ).1
    have hmap : f γ = fun k : Fin t ↦ (γ ^ k.1) (γ.support.max' hcyc.nonempty_support) := by
      ext k; simp [f, hcyc.nonempty_support]
    rw [hmap]; subst ht_eq; exact hres.2
  · by_contra hne
    have hγ₁ := (Finset.mem_filter.mp h₁).1; have hγ₂ := (Finset.mem_filter.mp h₂).1
    have hdisj := σHat.cycleFactorsFinset_pairwise_disjoint hγ₁ hγ₂ hne
    rw [Equiv.Perm.disjoint_iff_disjoint_support] at hdisj
    have hne1 := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hγ₁).1.nonempty_support
    have hne2 := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hγ₂).1.nonempty_support
    have h0 := congrFun heq ⟨0, ht0⟩
    simp only [f, hne1, hne2, ↓reduceDIte, pow_zero, Equiv.Perm.one_apply] at h0
    have hm1 : γ₁.support.max' hne1 ∈ γ₁.support := Finset.max'_mem _ hne1
    rw [h0] at hm1
    exact Finset.disjoint_left.mp hdisj hm1 (Finset.max'_mem _ hne2)

end CycleCounting

/-! ### 2. Algebraic equivalences for augmenting `t`-cycles and `2`-cycles -/

section AlgebraicEquivalence

/-- Algebraic characterization (`eq:augmenting_t_cycle`) of an augmenting `t`-cycle for
`x' i = x i + σ • xtilde i`. -/
theorem isAugmentingCycle_similarityMat_iff {d t T : ℕ}
    (x xtilde : Fin T → EuclideanSpace ℝ (Fin d)) (σ : ℝ) (c : Fin t → Fin T) :
    IsAugmentingCycle
        (similarityMat (trajMatrix x) (trajMatrix (fun i ↦ x i + σ • xtilde i))) c ↔
      (1 / 2 : ℝ) * ∑ k : Fin t, ‖x (c (cycleNext k)) - x (c k)‖ ^ 2 ≤
        σ * ∑ k : Fin t, ⟪xtilde (c k), x (c (cycleNext k)) - x (c k)⟫_ℝ := by
  rw [isAugmentingCycle_iff]
  let x' : Fin T → EuclideanSpace ℝ (Fin d) := fun i ↦ x i + σ • xtilde i
  have hdiff :
      (∑ k : Fin t, similarityMat (trajMatrix x) (trajMatrix x') (c k) (c (cycleNext k))) -
        ∑ k : Fin t, similarityMat (trajMatrix x) (trajMatrix x') (c k) (c k) =
      -(1 / 2 : ℝ) * ∑ k : Fin t, ‖x (c (cycleNext k)) - x (c k)‖ ^ 2 +
        σ * ∑ k : Fin t, ⟪xtilde (c k), x (c (cycleNext k)) - x (c k)⟫_ℝ := by
    simp only [similarityMat_apply, colVec_trajMatrix]
    rw [← Finset.sum_sub_distrib]
    have hsplit :
        (∑ k : Fin t, (⟪x' (c k), x (c (cycleNext k))⟫_ℝ - ⟪x' (c k), x (c k)⟫_ℝ)) =
          (∑ k : Fin t, ⟪x (c k), x (c (cycleNext k)) - x (c k)⟫_ℝ) +
            σ * ∑ k : Fin t, ⟪xtilde (c k), x (c (cycleNext k)) - x (c k)⟫_ℝ := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [x']; rw [← inner_sub_right, inner_add_left, real_inner_smul_left]
    rw [hsplit]; congr 1
    have htel :
        ∑ k : Fin t, (‖x (c (cycleNext k)) - x (c k)‖ ^ 2 +
          2 * ⟪x (c k), x (c (cycleNext k)) - x (c k)⟫_ℝ) = 0 := by
      have hterm : ∀ k : Fin t,
          ‖x (c (cycleNext k)) - x (c k)‖ ^ 2 +
            2 * ⟪x (c k), x (c (cycleNext k)) - x (c k)⟫_ℝ =
          ‖x (c (cycleNext k))‖ ^ 2 - ‖x (c k)‖ ^ 2 := fun k ↦ by
        rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq,
          real_inner_comm (x (c (cycleNext k))) (x (c k))]; ring
      simp_rw [hterm, Finset.sum_sub_distrib]
      have hcyc : ∑ k : Fin t, ‖x (c (cycleNext k))‖ ^ 2 = ∑ k : Fin t, ‖x (c k)‖ ^ 2 :=
        Fintype.sum_bijective cycleNext (cycleNext_bijective t) _ _ fun _ ↦ rfl
      rw [hcyc, sub_self]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at htel; linarith
  constructor <;> intro h <;> linarith [hdiff]

/-- Specialized `2`-cycle equivalence (`eq:2cycle_4`). -/
theorem isAugmentingCycle_two_iff {d T : ℕ}
    (x xtilde : Fin T → EuclideanSpace ℝ (Fin d)) (σ : ℝ) (a b : Fin T) :
    IsAugmentingCycle
        (similarityMat (trajMatrix x) (trajMatrix (fun i ↦ x i + σ • xtilde i))) ![a, b] ↔
      ‖x b - x a‖ ^ 2 ≤ σ * ⟪xtilde a - xtilde b, x b - x a⟫_ℝ := by
  rw [isAugmentingCycle_similarityMat_iff, Fin.sum_univ_two, Fin.sum_univ_two]
  have hn0 : cycleNext (0 : Fin 2) = 1 := by ext; simp [cycleNext_val]
  have hn1 : cycleNext (1 : Fin 2) = 0 := by ext; simp [cycleNext_val]
  simp only [hn0, hn1, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [norm_sub_rev (x a) (x b), show x a - x b = -(x b - x a) from (neg_sub _ _).symm,
    inner_neg_right, inner_sub_left]
  constructor <;> intro h <;> linarith

end AlgebraicEquivalence

/-! ### 3. Gaussian linear functionals and warm-up `2`-cycle bound -/

section GaussianTwoCycles

private lemma inner_toEuclideanLin_transpose {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (u y : EuclideanSpace ℝ (Fin d)) :
    ⟪M.toEuclideanLin u, y⟫_ℝ = ⟪(Mᵀ).toEuclideanLin y, u⟫_ℝ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial M,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left,
    real_inner_comm]

private lemma norm_toEuclideanLin_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (M : Matrix ι κ ℝ) (x : EuclideanSpace ℝ κ) :
    ‖M.toEuclideanLin x‖ ≤ ‖M‖ * ‖x‖ :=
  M.l2_opNorm_mulVec x

private lemma norm_sq_transpose_toEuclideanLin {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    ‖(Mᵀ).toEuclideanLin y‖ ^ 2 = ⟪y, (M * Mᵀ).toEuclideanLin y⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_transpose, Matrix.transpose_transpose,
    ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same 2, real_inner_comm]

private lemma l2_opNorm_pow_le {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    ∀ k : ℕ, ‖A ^ k‖ ≤ ‖A‖ ^ k
  | 0 => by simpa using Matrix.l2_opNorm_one_le (n := Fin d) (𝕜 := ℝ)
  | k + 1 => by
    rw [pow_succ, pow_succ]
    exact (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_right (l2_opNorm_pow_le A k) (norm_nonneg A))

private lemma opNorm_transpose_pow_mulVec_sq_le {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖((A ^ k)ᵀ).toEuclideanLin x‖ ^ 2 ≤ ‖x‖ ^ 2 * (‖A‖ ^ 2) ^ k := by
  have hn : ‖((A ^ k)ᵀ).toEuclideanLin x‖ ≤ ‖x‖ * ‖A‖ ^ k := by
    calc ‖((A ^ k)ᵀ).toEuclideanLin x‖
        ≤ ‖(A ^ k)ᵀ‖ * ‖x‖ := norm_toEuclideanLin_le _ x
      _ = ‖A ^ k‖ * ‖x‖ := by
          rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
      _ ≤ ‖A‖ ^ k * ‖x‖ := mul_le_mul_of_nonneg_right (l2_opNorm_pow_le A k) (norm_nonneg x)
      _ = ‖x‖ * ‖A‖ ^ k := mul_comm _ _
  calc ‖((A ^ k)ᵀ).toEuclideanLin x‖ ^ 2
      ≤ (‖x‖ * ‖A‖ ^ k) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
    _ = ‖x‖ ^ 2 * (‖A‖ ^ 2) ^ k := by rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]

private lemma sum_range_pow_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ i ∈ Finset.range n, r ^ i ≤ (1 - r)⁻¹ := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  rw [geom_sum_eq hr1.ne n, ← neg_div_neg_eq, neg_sub, neg_sub, inv_eq_one_div]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 n]) h1r.le

private lemma sum_fin_dite_lt {T m : ℕ} {α : Type*} [AddCommMonoid α] (hm : m ≤ T)
    (g : Fin T → Fin m → α) :
    (∑ t : Fin T, if ht : (t : ℕ) < m then g t ⟨t, ht⟩ else 0) =
      ∑ b : Fin m, g (Fin.castLE hm b) b := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin T ↦ (t : ℕ) < m)]
  have hzero : (∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ ¬ (t : ℕ) < m),
      if ht : (t : ℕ) < m then g t ⟨t, ht⟩ else 0) = 0 :=
    Finset.sum_eq_zero fun t ht ↦ by simp [(Finset.mem_filter.mp ht).2]
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun t ht ↦ ⟨t.1, (Finset.mem_filter.mp ht).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
    (fun b _ ↦ ⟨Fin.castLE hm b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, Fin.ext rfl⟩)
    fun t ht ↦ by simp [(Finset.mem_filter.mp ht).2]

/-- A weighted sum of independent standard Gaussian inner products `∑ j, ⟪v j, ξ j⟫` has the
centered Gaussian law with variance `∑ j, ‖v j‖ ^ 2`. -/
theorem hasLaw_sum_inner_pi_stdGaussian {m d : ℕ} (v : Fin m → EuclideanSpace ℝ (Fin d)) :
    HasLaw (fun ξ : Fin m → EuclideanSpace ℝ (Fin d) ↦ ∑ j : Fin m, ⟪v j, ξ j⟫_ℝ)
      (gaussianReal 0 ⟨∑ j : Fin m, ‖v j‖ ^ 2, Finset.sum_nonneg fun _ _ ↦ sq_nonneg _⟩)
      (Measure.pi fun _ : Fin m ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  let μ : Measure (Fin m → EuclideanSpace ℝ (Fin d)) :=
    Measure.pi fun _ : Fin m ↦ stdGaussian (EuclideanSpace ℝ (Fin d))
  have hmeas : Measurable
      (fun ξ : Fin m → EuclideanSpace ℝ (Fin d) ↦ ∑ j : Fin m, ⟪v j, ξ j⟫_ℝ) :=
    Finset.measurable_sum Finset.univ fun j _ ↦
      (continuous_const.inner (continuous_apply j)).measurable
  refine ⟨hmeas.aemeasurable, ?_⟩
  let vNN : ℝ≥0 := NNReal.mk (∑ j : Fin m, ‖v j‖ ^ 2) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  change Measure.map (fun ξ : Fin m → EuclideanSpace ℝ (Fin d) ↦ ∑ j : Fin m, ⟪v j, ξ j⟫_ℝ) μ =
    gaussianReal 0 vNN
  have _ : IsProbabilityMeasure (gaussianReal 0 vNN) :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _
  refine Measure.ext_of_charFun (E := ℝ) (funext fun t ↦ ?_)
  have hindep_pi : iIndepFun (fun (j : Fin m) (ξ : Fin m → EuclideanSpace ℝ (Fin d)) ↦ ξ j) μ :=
    iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have hindep : iIndepFun (fun (j : Fin m) (ξ : Fin m → EuclideanSpace ℝ (Fin d)) ↦
      ⟪v j, ξ j⟫_ℝ) μ :=
    hindep_pi.comp (fun j x ↦ ⟪v j, x⟫_ℝ) fun j ↦
      (continuous_const.inner continuous_id).measurable
  have hchar_sum := congrFun (hindep.charFun_map_fun_sum_eq_prod fun j ↦
    ((continuous_const.inner (continuous_apply j)).measurable).aemeasurable) t
  rw [hchar_sum, Finset.prod_apply, charFun_gaussianReal]
  have hterm : ∀ j : Fin m,
      charFun (μ.map (fun ξ ↦ ⟪v j, ξ j⟫_ℝ)) t =
        Complex.exp (-((‖v j‖ ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2) := fun j ↦ by
    have heval : μ.map (fun ξ : Fin m → EuclideanSpace ℝ (Fin d) ↦ ξ j) =
        stdGaussian (EuclideanSpace ℝ (Fin d)) :=
      (measurePreserving_eval (fun _ : Fin m ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) j).map_eq
    have hcomp : (fun ξ : Fin m → EuclideanSpace ℝ (Fin d) ↦ ⟪v j, ξ j⟫_ℝ) =
        (fun x ↦ ⟪v j, x⟫_ℝ) ∘ fun ξ ↦ ξ j := rfl
    have hlin_meas : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪v j, x⟫_ℝ) := by fun_prop
    rw [hcomp, ← Measure.map_map hlin_meas (measurable_pi_apply j), heval, charFun_apply_real,
      integral_map hlin_meas.aemeasurable (by fun_prop)]
    have hinner : ∀ x : EuclideanSpace ℝ (Fin d),
        Complex.exp ((t : ℂ) * (⟪v j, x⟫_ℝ : ℂ) * Complex.I) =
          Complex.exp ((⟪x, t • v j⟫_ℝ : ℂ) * Complex.I) := fun x ↦ by
      congr 2; rw [real_inner_smul_right, real_inner_comm x (v j), Complex.ofReal_mul]
    simp_rw [hinner]
    change charFun (stdGaussian (EuclideanSpace ℝ (Fin d))) (t • v j) = _
    rw [charFun_stdGaussian, norm_smul, Real.norm_eq_abs]
    congr 1; rw [← Complex.ofReal_pow, mul_pow, sq_abs]; push_cast; ring
  simp_rw [hterm, ← Complex.exp_sum]
  congr 1
  simp only [vNN, Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_mk,
    Complex.ofReal_sum, Complex.ofReal_pow, Finset.sum_neg_distrib, ← Finset.sum_div,
    ← Finset.sum_mul]
  ring

private lemma gaussianReal_Ici_toReal_le {v c : ℝ} (hv : 0 < v) (hc : 0 ≤ c) :
    ((gaussianReal 0 ⟨v, hv.le⟩) (Set.Ici c)).toReal ≤
      (1 / 2 : ℝ) * Real.exp (-c ^ 2 / (2 * v)) := by
  have hmap : (gaussianReal 0 1).map (Real.sqrt v * ·) = gaussianReal 0 ⟨v, hv.le⟩ := by
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1; exact NNReal.coe_injective (by simp [Real.sq_sqrt hv.le]; rfl)
  have hs_pos : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  have hpre : (Real.sqrt v * ·) ⁻¹' Set.Ici c = Set.Ici (c / Real.sqrt v) := by
    ext u; simp only [Set.mem_preimage, Set.mem_Ici, div_le_iff₀ hs_pos, mul_comm]
  rw [← hmap, Measure.map_apply (measurable_const_mul _) measurableSet_Ici, hpre]
  let _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  change (gaussianReal 0 1).real (Set.Ici (c / Real.sqrt v)) ≤ _
  rw [← measureReal_congr (Ioi_ae_eq_Ici (a := c / Real.sqrt v)), ← gaussianQ_eq_measureReal_Ioi]
  refine (gaussianQ_le_half_mul_exp_neg_sq_div_two (div_nonneg hc hs_pos.le)).trans_eq ?_
  congr 2; rw [div_pow, Real.sq_sqrt hv.le]; ring

private lemma ae_varTrajectory_ne {d T : ℕ} (hd : 0 < d) (A : Matrix (Fin d) (Fin d) ℝ)
    {i j : Fin T} (hij : i ≠ j) :
    ∀ᵐ ξ ∂(Measure.pi fun _ : Fin T ↦ stdGaussian (EuclideanSpace ℝ (Fin d))),
      varTrajectory A ξ i ≠ varTrajectory A ξ j := by
  let μ₁ : Measure (Fin T → EuclideanSpace ℝ (Fin d)) :=
    Measure.pi fun _ : Fin T ↦ stdGaussian (EuclideanSpace ℝ (Fin d))
  have hfst : cvarNoiseMeasure d T
      {ω : NoiseSpace d T | varTrajectory A ω.1 i = varTrajectory A ω.1 j} =
      μ₁ {ξ | varTrajectory A ξ i = varTrajectory A ξ j} := by
    rw [cvarNoiseMeasure_def]
    have hpre : {ω : NoiseSpace d T | varTrajectory A ω.1 i = varTrajectory A ω.1 j} =
        {ξ | varTrajectory A ξ i = varTrajectory A ξ j} ×ˢ Set.univ := by
      ext ⟨ξ₁, ξ₂⟩; simp
    rw [hpre, Measure.prod_prod, measure_univ, mul_one]
  rw [measure_varTrajectory_eq_self_eq_zero hd A hij.symm] at hfst
  exact ae_iff.mpr (by simpa [ne_eq, not_not] using hfst.symm)

private lemma measurableSet_cvarAugmentingCycle {d t T : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (σ : ℝ) (c : Fin t → Fin T) :
    MeasurableSet {ω : NoiseSpace d T | IsAugmentingCycle
      (similarityMat (trajMatrix (varTrajectory A ω.1))
        (trajMatrix (cvarPrimeTraj A σ ω))) c} := by
  have hcont : Continuous fun ω : NoiseSpace d T ↦
      similarityMat (trajMatrix (varTrajectory A ω.1)) (trajMatrix (cvarPrimeTraj A σ ω)) :=
    continuous_similarityMat.comp
      ((continuous_trajMatrix.comp ((continuous_varTrajectory A).comp continuous_fst)).prodMk
        (continuous_trajMatrix.comp (continuous_cvarPrimeTraj A σ)))
  exact (measurableSet_isAugmentingCycle c).preimage hcont.measurable

private lemma hasLaw_trajBlockVec_stdGaussian {d T m : ℕ} (hm : m ≤ T) :
    HasLaw
      (fun ξ : Fin T → EuclideanSpace ℝ (Fin d) ↦
        WithLp.toLp 2 (trajBlockVec (fun b : Fin m ↦ ξ (Fin.castLE hm b))))
      (stdGaussian (EuclideanSpace ℝ (Fin m × Fin d)))
      (Measure.pi fun _ : Fin T ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  let μ : Measure (Fin T → EuclideanSpace ℝ (Fin d)) :=
    Measure.pi fun _ : Fin T ↦ stdGaussian (EuclideanSpace ℝ (Fin d))
  let Z : (Fin T → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin m × Fin d) :=
    fun ξ ↦ WithLp.toLp 2 (trajBlockVec (fun b : Fin m ↦ ξ (Fin.castLE hm b)))
  have hmeas : Measurable Z :=
    (PiLp.continuous_toLp 2 _).measurable.comp <| measurable_pi_iff.mpr fun p ↦ by
      simp_rw [trajBlockVec_apply]
      exact (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) p.2).measurable.comp
        (continuous_apply (Fin.castLE hm p.1)).measurable
  refine ⟨hmeas.aemeasurable, ?_⟩
  apply Measure.ext_of_charFun; funext u
  let uBlock : Fin m → EuclideanSpace ℝ (Fin d) := fun b ↦ WithLp.toLp 2 fun i ↦ u (b, i)
  have hu_norm : ∑ b : Fin m, ‖uBlock b‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [PiLp.norm_sq_eq_of_L2]
  have hinner : ∀ ξ : Fin T → EuclideanSpace ℝ (Fin d),
      ⟪Z ξ, u⟫_ℝ = ∑ t : Fin T,
        ⟪(if ht : (t : ℕ) < m then uBlock ⟨t, ht⟩ else 0), ξ t⟫_ℝ := fun ξ ↦ by
    rw [PiLp.inner_apply, Fintype.sum_prod_type]
    have hsum_m : (∑ b : Fin m, ∑ i : Fin d, ⟪(Z ξ) (b, i), u (b, i)⟫_ℝ) =
        ∑ b : Fin m, ⟪uBlock b, ξ (Fin.castLE hm b)⟫_ℝ :=
      Finset.sum_congr rfl fun b _ ↦ by
        rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by
          simp [Z, uBlock, trajBlockVec_apply, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hsum_m, show (∑ t : Fin T,
        ⟪(if ht : (t : ℕ) < m then uBlock ⟨t, ht⟩ else 0), ξ t⟫_ℝ) =
        ∑ t : Fin T, if ht : (t : ℕ) < m then ⟪uBlock ⟨t, ht⟩, ξ t⟫_ℝ else 0 from
      Finset.sum_congr rfl fun t _ ↦ by split_ifs <;> simp,
      sum_fin_dite_lt hm fun t b ↦ ⟪uBlock b, ξ t⟫_ℝ]
  have hcoeff_norm :
      ∑ t : Fin T, ‖if ht : (t : ℕ) < m then uBlock ⟨t, ht⟩ else 0‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [show (∑ t : Fin T, ‖if ht : (t : ℕ) < m then uBlock ⟨t, ht⟩ else 0‖ ^ 2) =
        ∑ t : Fin T, if ht : (t : ℕ) < m then ‖uBlock ⟨t, ht⟩‖ ^ 2 else 0 from
      Finset.sum_congr rfl fun t _ ↦ by split_ifs <;> simp,
      sum_fin_dite_lt hm fun _ b ↦ ‖uBlock b‖ ^ 2, hu_norm]
  let w : Fin T → EuclideanSpace ℝ (Fin d) :=
    fun t ↦ if ht : (t : ℕ) < m then uBlock ⟨t, ht⟩ else 0
  have hw_meas : Measurable
      fun ξ : Fin T → EuclideanSpace ℝ (Fin d) ↦ ∑ t : Fin T, ⟪w t, ξ t⟫_ℝ :=
    Finset.measurable_sum Finset.univ fun t _ ↦
      (continuous_const.inner (continuous_apply t)).measurable
  let wNN : ℝ≥0 := NNReal.mk (∑ j : Fin T, ‖w j‖ ^ 2) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hmap_w : μ.map (fun ξ ↦ ∑ t : Fin T, ⟪w t, ξ t⟫_ℝ) = gaussianReal 0 wNN :=
    (hasLaw_sum_inner_pi_stdGaussian w).map_eq
  rw [charFun_apply, integral_map hmeas.aemeasurable (by fun_prop)]
  simp_rw [hinner]
  have h1' : charFun (μ.map fun ξ ↦ ∑ t : Fin T, ⟪w t, ξ t⟫_ℝ) 1 =
      ∫ ξ, Complex.exp (((∑ t : Fin T, ⟪w t, ξ t⟫_ℝ : ℝ) : ℂ) * Complex.I) ∂μ := by
    rw [charFun_apply_real, integral_map hw_meas.aemeasurable (by fun_prop)]
    simp only [Complex.ofReal_one, one_mul]
  rw [← h1', hmap_w, charFun_gaussianReal, charFun_stdGaussian]
  simp [w, wNN, hcoeff_norm, neg_div]

private lemma mgf_toLp_trajBlockVec_eq_det {d T m : ℕ} (hm : m ≤ T)
    {Θ : Matrix (Fin m × Fin d) (Fin m × Fin d) ℝ} (hΘ : Θ.PosSemidef)
    {c₀ : ℝ} (hc₀ : 0 ≤ c₀) :
    (∫ ξ : Fin T → EuclideanSpace ℝ (Fin d),
        Real.exp ((-c₀ / 2) *
          (trajBlockVec (fun b : Fin m ↦ ξ (Fin.castLE hm b)) ⬝ᵥ
            (Θ *ᵥ trajBlockVec (fun b : Fin m ↦ ξ (Fin.castLE hm b)))))
        ∂(Measure.pi fun _ : Fin T ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))) =
      (c₀ • Θ + 1).det ^ (-(1 / 2 : ℝ)) := by
  let Z : (Fin T → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin m × Fin d) :=
    fun ξ ↦ WithLp.toLp 2 (trajBlockVec (fun b : Fin m ↦ ξ (Fin.castLE hm b)))
  have hZ := hasLaw_trajBlockVec_stdGaussian (d := d) hm
  have hquad : ∀ ξ : Fin T → EuclideanSpace ℝ (Fin d),
      trajBlockVec (fun b : Fin m ↦ ξ (Fin.castLE hm b)) ⬝ᵥ
        (Θ *ᵥ trajBlockVec (fun b : Fin m ↦ ξ (Fin.castLE hm b))) =
        ⟪Z ξ, Θ.toEuclideanLin (Z ξ)⟫_ℝ := fun ξ ↦ by
    rw [PiLp.inner_apply]; simp only [Matrix.toLpLin_apply, dotProduct]
    exact Finset.sum_congr rfl fun p _ ↦ by simp [Z, mul_comm]
  simp_rw [hquad]
  have hcomp :
      (∫ ξ, Real.exp ((-c₀ / 2) * ⟪Z ξ, Θ.toEuclideanLin (Z ξ)⟫_ℝ)
          ∂(Measure.pi fun _ : Fin T ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))) =
        mgf (fun x : EuclideanSpace ℝ (Fin m × Fin d) ↦ ⟪x, Θ.toEuclideanLin x⟫_ℝ)
          (stdGaussian (EuclideanSpace ℝ (Fin m × Fin d))) (-c₀ / 2) := by
    rw [mgf, ← hZ.integral_comp]
    · rfl
    · exact (Real.continuous_exp.comp
        ((continuous_id.inner (Θ.toEuclideanLin.continuous_of_finiteDimensional)).const_mul
          (-c₀ / 2))).aestronglyMeasurable
  rw [hcomp, TauCeti.Probability.mgf_inner_toEuclideanLin_stdGaussian hΘ.isHermitian
    fun j ↦ by have := hΘ.eigenvalues_nonneg j; nlinarith]
  have hdet := hΘ.isHermitian.det_one_sub_smul (-c₀)
  simp only [RCLike.ofReal_real_eq_id, id_eq, neg_smul, sub_neg_eq_add, neg_mul] at hdet
  have hprod_pos : ∀ j ∈ (Finset.univ : Finset (Fin m × Fin d)),
      0 ≤ 1 + c₀ * hΘ.isHermitian.eigenvalues j := fun j _ ↦ by
    have := hΘ.eigenvalues_nonneg j; nlinarith
  rw [Finset.prod_congr rfl (fun j _ ↦ show (1 - 2 * (-c₀ / 2) *
      hΘ.isHermitian.eigenvalues j) ^ (-1 / 2 : ℝ) =
      (1 + c₀ * hΘ.isHermitian.eigenvalues j) ^ (-(1 / 2 : ℝ)) by congr 1 <;> ring),
    Real.finsetProd_rpow Finset.univ _ hprod_pos (-(1 / 2 : ℝ)), ← hdet, add_comm]

private lemma cvar_condGaussian_mgf_le {d T m : ℕ}
    (hm : m ≤ T) {Θ : Matrix (Fin m × Fin d) (Fin m × Fin d) ℝ} (hΘ : Θ.PosSemidef)
    {c₀ : ℝ} (hc₀ : 0 ≤ c₀) {S : Set (NoiseSpace d T)} (hS_meas : MeasurableSet S)
    (quad : (Fin T → EuclideanSpace ℝ (Fin d)) → ℝ)
    (hquad_cont : Continuous quad) (hquad_nn : ∀ ξ, 0 ≤ quad ξ)
    (hquad_mat : ∀ ξ : Fin T → EuclideanSpace ℝ (Fin d),
      trajBlockVec (fun j : Fin m ↦ ξ (Fin.castLE hm j)) ⬝ᵥ
        (Θ *ᵥ trajBlockVec (fun j : Fin m ↦ ξ (Fin.castLE hm j))) = quad ξ)
    (hae : ∀ᵐ ξ ∂(Measure.pi fun _ : Fin T ↦ stdGaussian (EuclideanSpace ℝ (Fin d))),
      ∃ v : ℝ, ∃ hv : 0 < v, ∃ thresh : ℝ, 0 ≤ thresh ∧ c₀ * quad ξ ≤ thresh ^ 2 / v ∧
        (Measure.pi fun _ : Fin T ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))
          (Prod.mk ξ ⁻¹' S) = (gaussianReal 0 ⟨v, hv.le⟩) (Set.Ici thresh)) :
    (cvarNoiseMeasure d T S).toReal ≤ (c₀ • Θ + 1).det ^ (-(1 / 2 : ℝ)) := by
  let μ₁ : Measure (Fin T → EuclideanSpace ℝ (Fin d)) :=
    Measure.pi fun _ : Fin T ↦ stdGaussian (EuclideanSpace ℝ (Fin d))
  let f : (Fin T → EuclideanSpace ℝ (Fin d)) → ℝ := fun ξ ↦ Real.exp ((-c₀ / 2) * quad ξ)
  have hae_le : ∀ᵐ ξ ∂μ₁, μ₁ (Prod.mk ξ ⁻¹' S) ≤ ENNReal.ofReal (f ξ) := by
    filter_upwards [hae] with ξ ⟨v, hv_pos, thresh, hthresh_nn, hbound, hmeas_sec⟩
    refine (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ₁ _) (Real.exp_pos _).le).mpr ?_
    rw [hmeas_sec]
    refine (gaussianReal_Ici_toReal_le hv_pos hthresh_nn).trans ?_
    have hexp_le : -thresh ^ 2 / (2 * v) ≤ (-c₀ / 2) * quad ξ := by
      have h1 : c₀ * quad ξ / 2 ≤ (thresh ^ 2 / v) / 2 :=
        div_le_div_of_nonneg_right hbound (by norm_num)
      linarith [show -thresh ^ 2 / (2 * v) = -((thresh ^ 2 / v) / 2) by ring,
        show (-c₀ / 2) * quad ξ = -(c₀ * quad ξ / 2) by ring]
    calc (1 / 2 : ℝ) * Real.exp (-thresh ^ 2 / (2 * v))
        ≤ Real.exp (-thresh ^ 2 / (2 * v)) := by
          have := (Real.exp_pos (-thresh ^ 2 / (2 * v))).le; linarith
      _ ≤ Real.exp ((-c₀ / 2) * quad ξ) := Real.exp_le_exp.mpr hexp_le
  have hf_int : Integrable f μ₁ := Integrable.of_bound
    (Real.continuous_exp.comp (hquad_cont.const_mul (-c₀ / 2))).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ξ ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (hquad_nn ξ))
  have hlint_le : ∫⁻ ξ, μ₁ (Prod.mk ξ ⁻¹' S) ∂μ₁ ≤ ENNReal.ofReal (∫ ξ, f ξ ∂μ₁) := by
    rw [ofReal_integral_eq_lintegral_ofReal hf_int
      (Filter.Eventually.of_forall fun ξ ↦ (Real.exp_pos _).le)]
    exact lintegral_mono_ae hae_le
  rw [cvarNoiseMeasure_def, Measure.prod_apply hS_meas]
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_le
  rw [ENNReal.toReal_ofReal (integral_nonneg fun ξ ↦ (Real.exp_pos _).le)] at htoReal
  refine htoReal.trans_eq ?_
  change (∫ ξ, Real.exp ((-c₀ / 2) * quad ξ) ∂μ₁) = _
  simp_rw [← hquad_mat]; exact mgf_toLp_trajBlockVec_eq_det hm hΘ hc₀

/-- First conditional variance component `σ̃₁²` for a `2`-cycle `(a, b)` (`b < a`). -/
def twoCycleVar1 {d T : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (a b : Fin T)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i ∈ Finset.range (b.1 + 1),
    ‖((A ^ i * (A ^ (a.1 - b.1) - 1))ᵀ).toEuclideanLin y‖ ^ 2

/-- Definitional expansion of `twoCycleVar1`. -/
lemma twoCycleVar1_def {d T : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (a b : Fin T)
    (y : EuclideanSpace ℝ (Fin d)) :
    twoCycleVar1 A a b y = ∑ i ∈ Finset.range (b.1 + 1),
      ‖((A ^ i * (A ^ (a.1 - b.1) - 1))ᵀ).toEuclideanLin y‖ ^ 2 := by rfl

/-- `twoCycleVar1` is nonnegative. -/
lemma twoCycleVar1_nonneg {d T : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (a b : Fin T)
    (y : EuclideanSpace ℝ (Fin d)) : 0 ≤ twoCycleVar1 A a b y := by
  rw [twoCycleVar1_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Quadratic-form identity matching `lem:Gaussian_2cycles` for `twoCycleVar1`. -/
theorem twoCycleVar1_eq_inner {d T : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (a b : Fin T)
    (y : EuclideanSpace ℝ (Fin d)) :
    twoCycleVar1 A a b y =
      ⟪y, (∑ i ∈ Finset.range (b.1 + 1),
        A ^ i * (A ^ (a.1 - b.1) - 1) * (A ^ (a.1 - b.1) - 1)ᵀ * (Aᵀ) ^ i).toEuclideanLin
          y⟫_ℝ := by
  rw [twoCycleVar1_def, map_sum, LinearMap.sum_apply, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [norm_sq_transpose_toEuclideanLin (A ^ i * (A ^ (a.1 - b.1) - 1)) y,
    Matrix.transpose_mul, Matrix.transpose_pow, ← Matrix.mul_assoc]

/-- Second conditional variance component `σ̃₂²` for a `2`-cycle `(a, b)` (`b < a`). -/
def twoCycleVar2 {d T : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (a b : Fin T)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i ∈ Finset.range (a.1 - b.1), ‖((A ^ i)ᵀ).toEuclideanLin y‖ ^ 2

/-- Definitional expansion of `twoCycleVar2`. -/
lemma twoCycleVar2_def {d T : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (a b : Fin T)
    (y : EuclideanSpace ℝ (Fin d)) :
    twoCycleVar2 A a b y =
      ∑ i ∈ Finset.range (a.1 - b.1), ‖((A ^ i)ᵀ).toEuclideanLin y‖ ^ 2 := by rfl

/-- `twoCycleVar2` is nonnegative. -/
lemma twoCycleVar2_nonneg {d T : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (a b : Fin T)
    (y : EuclideanSpace ℝ (Fin d)) : 0 ≤ twoCycleVar2 A a b y := by
  rw [twoCycleVar2_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Quadratic-form identity matching `lem:Gaussian_2cycles` for `twoCycleVar2`. -/
theorem twoCycleVar2_eq_inner {d T : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (a b : Fin T)
    (y : EuclideanSpace ℝ (Fin d)) :
    twoCycleVar2 A a b y =
      ⟪y, (∑ i ∈ Finset.range (a.1 - b.1), A ^ i * (Aᵀ) ^ i).toEuclideanLin y⟫_ℝ := by
  rw [twoCycleVar2_def, map_sum, LinearMap.sum_apply, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [norm_sq_transpose_toEuclideanLin (A ^ i) y, Matrix.transpose_pow]

/-- Conditional Gaussian law for `2`-cycles (`lem:Gaussian_2cycles`). -/
theorem hasLaw_twoCycle_gaussian {d T : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ)
    {a b : Fin T} (hab : b < a) (y : EuclideanSpace ℝ (Fin d)) :
    HasLaw
      (fun ξtilde : Fin T → EuclideanSpace ℝ (Fin d) ↦
        σ * ⟪varTrajectory A ξtilde a - varTrajectory A ξtilde b, y⟫_ℝ)
      (gaussianReal 0 ⟨σ ^ 2 * (twoCycleVar1 A a b y + twoCycleVar2 A a b y),
        mul_nonneg (sq_nonneg σ)
          (add_nonneg (twoCycleVar1_nonneg A a b y) (twoCycleVar2_nonneg A a b y))⟩)
      (Measure.pi fun _ : Fin T ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  let v : Fin T → EuclideanSpace ℝ (Fin d) := fun s ↦
    if s ≤ b then σ • ((A ^ (b.1 - s.1) * (A ^ (a.1 - b.1) - 1))ᵀ).toEuclideanLin y
    else if s ≤ a then σ • ((A ^ (a.1 - s.1))ᵀ).toEuclideanLin y
    else 0
  have hinner : ∀ ξtilde : Fin T → EuclideanSpace ℝ (Fin d),
      σ * ⟪varTrajectory A ξtilde a - varTrajectory A ξtilde b, y⟫_ℝ =
        ∑ s : Fin T, ⟪v s, ξtilde s⟫_ℝ := fun ξtilde ↦ by
    rw [varTrajectory_apply, varTrajectory_apply, ← Finset.sum_sub_distrib, sum_inner,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hsb : s ≤ b
    · have hsa : s ≤ a := hsb.trans hab.le
      simp only [Fin.le_def.mp hsb, Fin.le_def.mp hsa, ↓reduceIte]
      have hmat :
          A ^ (a.1 - s.1) - A ^ (b.1 - s.1) = A ^ (b.1 - s.1) * (A ^ (a.1 - b.1) - 1) := by
        rw [show a.1 - s.1 = (b.1 - s.1) + (a.1 - b.1) by omega, pow_add, mul_sub, mul_one]
      have hlin : (A ^ (a.1 - s.1)).toEuclideanLin (ξtilde s) -
            (A ^ (b.1 - s.1)).toEuclideanLin (ξtilde s) =
          (A ^ (a.1 - s.1) - A ^ (b.1 - s.1)).toEuclideanLin (ξtilde s) := by
        rw [← LinearMap.sub_apply, ← map_sub]
      rw [hlin, hmat, inner_toEuclideanLin_transpose, ← real_inner_smul_left]
      dsimp [v]; simp only [hsb, ↓reduceIte]
    · by_cases hsa : s ≤ a
      · simp only [Fin.le_def.not.mp hsb, Fin.le_def.mp hsa, ↓reduceIte, sub_zero]
        rw [inner_toEuclideanLin_transpose, ← real_inner_smul_left]
        dsimp [v]; simp only [hsb, hsa, ↓reduceIte]
      · dsimp [v]; simp [hsb, hsa, Fin.le_def.not.mp hsb, Fin.le_def.not.mp hsa]
  have hvar :
      ∑ s : Fin T, ‖v s‖ ^ 2 = σ ^ 2 * (twoCycleVar1 A a b y + twoCycleVar2 A a b y) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : Fin T ↦ s ≤ b)]
    have h1 : (∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s ≤ b), ‖v s‖ ^ 2) =
        σ ^ 2 * twoCycleVar1 A a b y := by
      rw [twoCycleVar1_def, Finset.mul_sum]
      refine Finset.sum_bij (fun s _ ↦ b.1 - s.1)
        (fun s hs ↦ by rw [Finset.mem_filter, Fin.le_def] at hs; rw [Finset.mem_range]; omega)
        (fun s₁ hs₁ s₂ hs₂ heq ↦ by
          rw [Finset.mem_filter, Fin.le_def] at hs₁ hs₂; exact Fin.ext (by omega))
        (fun i hi ↦ by
          rw [Finset.mem_range] at hi
          exact ⟨⟨b.1 - i, by omega⟩, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Fin.le_def.mpr (by simp)⟩, by simp; omega⟩)
        fun s hs ↦ by
          rw [Finset.mem_filter] at hs
          simp only [v, hs.2, ↓reduceIte, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have h2 : (∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ ¬ s ≤ b), ‖v s‖ ^ 2) =
        σ ^ 2 * twoCycleVar2 A a b y := by
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun s : Fin T ↦ s ≤ a)]
      have hzero : (∑ s ∈ (Finset.univ.filter (fun s : Fin T ↦ ¬ s ≤ b)).filter
          (fun s : Fin T ↦ ¬ s ≤ a), ‖v s‖ ^ 2) = 0 := Finset.sum_eq_zero fun s hs ↦ by
        rw [Finset.mem_filter, Finset.mem_filter] at hs
        simp only [v, hs.1.2, hs.2, ↓reduceIte, norm_zero, zero_pow two_ne_zero]
      rw [hzero, add_zero, twoCycleVar2_def, Finset.mul_sum]
      refine Finset.sum_bij (fun s _ ↦ a.1 - s.1)
        (fun s hs ↦ by
          rw [Finset.mem_filter, Finset.mem_filter, Fin.le_def] at hs
          rw [Finset.mem_range]; omega)
        (fun s₁ hs₁ s₂ hs₂ heq ↦ by
          rw [Finset.mem_filter, Finset.mem_filter, Fin.le_def] at hs₁ hs₂
          exact Fin.ext (by omega))
        (fun i hi ↦ by
          rw [Finset.mem_range] at hi
          exact ⟨⟨a.1 - i, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Fin.le_def.not.mpr (by simp; omega)⟩,
            Fin.le_def.mpr (by simp)⟩, by simp; omega⟩)
        fun s hs ↦ by
          rw [Finset.mem_filter, Finset.mem_filter] at hs
          simp only [v, hs.1.2, hs.2, ↓reduceIte, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [h1, h2, mul_add]
  have hv :
      (⟨σ ^ 2 * (twoCycleVar1 A a b y + twoCycleVar2 A a b y),
          mul_nonneg (sq_nonneg σ)
            (add_nonneg (twoCycleVar1_nonneg A a b y) (twoCycleVar2_nonneg A a b y))⟩ : ℝ≥0) =
        ⟨∑ s : Fin T, ‖v s‖ ^ 2, Finset.sum_nonneg fun _ _ ↦ sq_nonneg _⟩ :=
    NNReal.coe_injective hvar.symm
  rw [hv, show (fun ξtilde : Fin T → EuclideanSpace ℝ (Fin d) ↦
      σ * ⟪varTrajectory A ξtilde a - varTrajectory A ξtilde b, y⟫_ℝ) =
      (fun ξtilde ↦ ∑ s : Fin T, ⟪v s, ξtilde s⟫_ℝ) from funext hinner]
  exact hasLaw_sum_inner_pi_stdGaussian v

/-- Conditional variance upper bound (`eq:sigma_bound`) for `2`-cycles. -/
theorem twoCycle_sigma_bound {d T : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : ‖A‖ < 1)
    (σ : ℝ) (a b : Fin T) (y : EuclideanSpace ℝ (Fin d)) :
    σ ^ 2 * (twoCycleVar1 A a b y + twoCycleVar2 A a b y) ≤
      5 * σ ^ 2 * ‖y‖ ^ 2 / (1 - ‖A‖ ^ 2) := by
  have hAn : 0 ≤ ‖A‖ := norm_nonneg A
  have hA2_lt : ‖A‖ ^ 2 < 1 := by nlinarith
  have hdiff_norm : ‖A ^ (a.1 - b.1) - 1‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    calc ‖A ^ (a.1 - b.1)‖ + ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖
        ≤ ‖A‖ ^ (a.1 - b.1) + 1 := add_le_add (l2_opNorm_pow_le A _) Matrix.l2_opNorm_one_le
      _ ≤ 1 ^ (a.1 - b.1) + 1 := add_le_add (pow_le_pow_left₀ hAn hA.le _) le_rfl
      _ = 2 := by norm_num
  have hvar1 : twoCycleVar1 A a b y ≤ 4 * ‖y‖ ^ 2 / (1 - ‖A‖ ^ 2) := by
    rw [twoCycleVar1_def]
    have hterm : ∀ i ∈ Finset.range (b.1 + 1),
        ‖((A ^ i * (A ^ (a.1 - b.1) - 1))ᵀ).toEuclideanLin y‖ ^ 2 ≤
          4 * ‖y‖ ^ 2 * (‖A‖ ^ 2) ^ i := fun i _ ↦ by
      rw [Matrix.transpose_mul, Matrix.toLpLin_mul_same 2, LinearMap.comp_apply]
      have h2 : ‖((A ^ (a.1 - b.1) - 1)ᵀ).toEuclideanLin (((A ^ i)ᵀ).toEuclideanLin y)‖ ≤
          2 * ‖((A ^ i)ᵀ).toEuclideanLin y‖ := by
        refine (norm_toEuclideanLin_le _ _).trans ?_
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
        exact mul_le_mul_of_nonneg_right hdiff_norm (norm_nonneg _)
      calc ‖((A ^ (a.1 - b.1) - 1)ᵀ).toEuclideanLin (((A ^ i)ᵀ).toEuclideanLin y)‖ ^ 2
          ≤ (2 * ‖((A ^ i)ᵀ).toEuclideanLin y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
        _ ≤ 4 * (‖y‖ ^ 2 * (‖A‖ ^ 2) ^ i) := by
            rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
            exact mul_le_mul_of_nonneg_left
              (opNorm_transpose_pow_mulVec_sq_le A i y) (by norm_num : (0 : ℝ) ≤ 4)
        _ = 4 * ‖y‖ ^ 2 * (‖A‖ ^ 2) ^ i := by ring
    calc ∑ i ∈ Finset.range (b.1 + 1),
            ‖((A ^ i * (A ^ (a.1 - b.1) - 1))ᵀ).toEuclideanLin y‖ ^ 2
        ≤ 4 * ‖y‖ ^ 2 * ∑ i ∈ Finset.range (b.1 + 1), (‖A‖ ^ 2) ^ i := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
      _ ≤ 4 * ‖y‖ ^ 2 / (1 - ‖A‖ ^ 2) := by
          rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left
            (sum_range_pow_le_inv_one_sub (sq_nonneg _) hA2_lt _) (by positivity)
  have hvar2 : twoCycleVar2 A a b y ≤ ‖y‖ ^ 2 / (1 - ‖A‖ ^ 2) := by
    rw [twoCycleVar2_def, div_eq_mul_inv]
    calc ∑ i ∈ Finset.range (a.1 - b.1), ‖((A ^ i)ᵀ).toEuclideanLin y‖ ^ 2
        ≤ ‖y‖ ^ 2 * ∑ i ∈ Finset.range (a.1 - b.1), (‖A‖ ^ 2) ^ i := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun i _ ↦ opNorm_transpose_pow_mulVec_sq_le A i y
      _ ≤ ‖y‖ ^ 2 * (1 - ‖A‖ ^ 2)⁻¹ := mul_le_mul_of_nonneg_left
          (sum_range_pow_le_inv_one_sub (sq_nonneg _) hA2_lt _) (by positivity)
  calc σ ^ 2 * (twoCycleVar1 A a b y + twoCycleVar2 A a b y)
      ≤ σ ^ 2 * (4 * ‖y‖ ^ 2 / (1 - ‖A‖ ^ 2) + ‖y‖ ^ 2 / (1 - ‖A‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (add_le_add hvar1 hvar2) (sq_nonneg σ)
    _ = 5 * σ ^ 2 * ‖y‖ ^ 2 / (1 - ‖A‖ ^ 2) := by ring

/-- Upper bound on the probability that a `2`-cycle `(a, b)` (`b < a`) is augmenting
(`eq:2cycle_fin_bound`). -/
theorem measure_isAugmentingCycle_two_le {d T : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) {σ : ℝ}
    (hσ : 0 < σ) (hA : ‖A‖ < 1) {a b : Fin T} (hab : b < a) :
    (cvarNoiseMeasure d T
        {ω | IsAugmentingCycle
          (similarityMat (trajMatrix (varTrajectory A ω.1))
            (trajMatrix (cvarPrimeTraj A σ ω))) ![a, b]}).toReal ≤
      let B := cycleEdgeB A (a.1 + 1) (a.1 + 1) (b.1 + 1)
      (((1 - ‖A‖ ^ 2) / (5 * σ ^ 2)) • (B * Bᵀ) + 1).det ^ (-(1 / 2 : ℝ)) := by
  dsimp only; let B := cycleEdgeB A (a.1 + 1) (a.1 + 1) (b.1 + 1)
  by_cases hd0 : d = 0
  · subst hd0; rw [Matrix.det_isEmpty, Real.one_rpow]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  · have hd : 0 < d := Nat.pos_of_ne_zero hd0
    let S : Set (NoiseSpace d T) :=
      {ω | IsAugmentingCycle
        (similarityMat (trajMatrix (varTrajectory A ω.1))
          (trajMatrix (cvarPrimeTraj A σ ω))) ![a, b]}
    have hBB_psd : (B * Bᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_self_mul_conjTranspose B
    have h1A2 : 0 < 1 - ‖A‖ ^ 2 := sub_pos.mpr (by nlinarith [norm_nonneg A])
    let c₀ : ℝ := (1 - ‖A‖ ^ 2) / (5 * σ ^ 2)
    have hc₀_nn : 0 ≤ c₀ := div_nonneg h1A2.le (by positivity)
    have hm : a.1 + 1 ≤ T := a.isLt
    let quad : (Fin T → EuclideanSpace ℝ (Fin d)) → ℝ :=
      fun ξ ↦ ‖varTrajectory A ξ b - varTrajectory A ξ a‖ ^ 2
    have hquad_mat : ∀ ξ : Fin T → EuclideanSpace ℝ (Fin d),
        trajBlockVec (fun j : Fin (a.1 + 1) ↦ ξ (Fin.castLE hm j)) ⬝ᵥ
          ((B * Bᵀ) *ᵥ trajBlockVec (fun j : Fin (a.1 + 1) ↦ ξ (Fin.castLE hm j))) = quad ξ :=
      fun ξ ↦ by
        have hnorm := norm_sq_varTrajectory_sub_eq_dotProduct A ξ hm (le_refl (a.1 + 1))
          (Nat.succ_le_succ hab.le)
        dsimp [quad]; rw [norm_sub_rev (varTrajectory A ξ b) (varTrajectory A ξ a), hnorm]
        simp only [max_eq_left (Nat.succ_le_succ hab.le), min_eq_right (Nat.succ_le_succ hab.le)]
        rfl
    refine cvar_condGaussian_mgf_le hm hBB_psd hc₀_nn
      (measurableSet_cvarAugmentingCycle A σ ![a, b]) quad
      (((continuous_varTrajectory_apply A b).sub (continuous_varTrajectory_apply A a)).norm.pow 2)
      (fun _ ↦ sq_nonneg _) hquad_mat ?_
    filter_upwards [ae_varTrajectory_ne hd A hab.ne] with ξ hξ
    let y := varTrajectory A ξ b - varTrajectory A ξ a
    have hy_pos : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hξ))
    have hvar2_ge : ‖y‖ ^ 2 ≤ twoCycleVar2 A a b y := by
      rw [twoCycleVar2_def, ← show ‖((A ^ 0)ᵀ).toEuclideanLin y‖ ^ 2 = ‖y‖ ^ 2 by
        simp [pow_zero, Matrix.transpose_one]]
      exact Finset.single_le_sum (f := fun i ↦ ‖((A ^ i)ᵀ).toEuclideanLin y‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr (by omega))
    let v : ℝ := σ ^ 2 * (twoCycleVar1 A a b y + twoCycleVar2 A a b y)
    have hv_pos : 0 < v :=
      mul_pos (sq_pos_iff.mpr hσ.ne') (by linarith [twoCycleVar1_nonneg A a b y])
    have hbound : c₀ * quad ξ ≤ (‖y‖ ^ 2) ^ 2 / v := by
      rw [le_div_iff₀ hv_pos]
      calc c₀ * quad ξ * v
          ≤ c₀ * ‖y‖ ^ 2 * (5 * σ ^ 2 * ‖y‖ ^ 2 / (1 - ‖A‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (twoCycle_sigma_bound hA σ a b y)
              (mul_nonneg hc₀_nn (sq_nonneg _))
        _ = (‖y‖ ^ 2) ^ 2 := by dsimp [c₀]; field_simp [h1A2.ne', hσ.ne']
    have hsec_eq : Prod.mk ξ ⁻¹' S =
        {ξtilde : Fin T → EuclideanSpace ℝ (Fin d) |
          ‖y‖ ^ 2 ≤ σ * ⟪varTrajectory A ξtilde a - varTrajectory A ξtilde b, y⟫_ℝ} := by
      ext ξtilde; change IsAugmentingCycle _ ![a, b] ↔ _
      rw [show cvarPrimeTraj A σ (ξ, ξtilde) =
          fun i ↦ varTrajectory A ξ i + σ • varTrajectory A ξtilde i from
        funext fun i ↦ cvarPrimeTraj_apply A σ (ξ, ξtilde) i]
      exact isAugmentingCycle_two_iff (varTrajectory A ξ) (varTrajectory A ξtilde) σ a b
    have hlaw := hasLaw_twoCycle_gaussian A σ hab y
    refine ⟨v, hv_pos, ‖y‖ ^ 2, sq_nonneg _, hbound, ?_⟩
    rw [hsec_eq, ← hlaw.map_eq, Measure.map_apply_of_aemeasurable hlaw.aemeasurable
      measurableSet_Ici]
    rfl

end GaussianTwoCycles

/-! ### 4. General `t`-cycle variance bound and Proposition `prop:tcycles` -/

section GeneralCycles

/-- Conditional linear-functional coefficient `v_j` for `j : Fin ((c ⟨0, ht⟩).1 + 1)` in the
general `t`-cycle Gaussian representation. -/
def cycleCondCoeff {d t T : ℕ} (ht : 0 < t) (A : Matrix (Fin d) (Fin d) ℝ)
    (c : Fin t → Fin T) (y : Fin t → EuclideanSpace ℝ (Fin d))
    (j : Fin ((c ⟨0, ht⟩).1 + 1)) : EuclideanSpace ℝ (Fin d) :=
  ∑ k : Fin t,
    if (j : ℕ) ≤ (c k).1 then ((A ^ ((c k).1 - (j : ℕ)))ᵀ).toEuclideanLin (y k) else 0

/-- Definitional expansion of `cycleCondCoeff`. -/
lemma cycleCondCoeff_def {d t T : ℕ} (ht : 0 < t) (A : Matrix (Fin d) (Fin d) ℝ)
    (c : Fin t → Fin T) (y : Fin t → EuclideanSpace ℝ (Fin d))
    (j : Fin ((c ⟨0, ht⟩).1 + 1)) :
    cycleCondCoeff ht A c y j = ∑ k : Fin t,
      if (j : ℕ) ≤ (c k).1 then
        ((A ^ ((c k).1 - (j : ℕ)))ᵀ).toEuclideanLin (y k) else 0 := by rfl

/-- Total conditional variance `barSigmaSq = ∑ j, ‖v j‖ ^ 2` for a `t`-cycle. -/
def barSigmaSq {d t T : ℕ} (ht : 0 < t) (A : Matrix (Fin d) (Fin d) ℝ)
    (c : Fin t → Fin T) (y : Fin t → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin ((c ⟨0, ht⟩).1 + 1), ‖cycleCondCoeff ht A c y j‖ ^ 2

/-- Definitional expansion of `barSigmaSq`. -/
lemma barSigmaSq_def {d t T : ℕ} (ht : 0 < t) (A : Matrix (Fin d) (Fin d) ℝ)
    (c : Fin t → Fin T) (y : Fin t → EuclideanSpace ℝ (Fin d)) :
    barSigmaSq ht A c y =
      ∑ j : Fin ((c ⟨0, ht⟩).1 + 1), ‖cycleCondCoeff ht A c y j‖ ^ 2 := by rfl

/-- `barSigmaSq` is nonnegative. -/
lemma barSigmaSq_nonneg {d t T : ℕ} (ht : 0 < t) (A : Matrix (Fin d) (Fin d) ℝ)
    (c : Fin t → Fin T) (y : Fin t → EuclideanSpace ℝ (Fin d)) :
    0 ≤ barSigmaSq ht A c y := by
  rw [barSigmaSq_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Rewriting `∑ k, ⟪varTrajectory A ξtilde (c k), y k⟫` as a sum of inner products against
independent innovation vectors `ξtilde j`. -/
theorem varTrajectory_cond_inner_eq {d t T : ℕ} {ht : 0 < t} (A : Matrix (Fin d) (Fin d) ℝ)
    {c : Fin t → Fin T} (hc : IsCanonicalCycle ht c) (ξtilde : Fin T → EuclideanSpace ℝ (Fin d))
    (y : Fin t → EuclideanSpace ℝ (Fin d)) :
    ∑ k : Fin t, ⟪varTrajectory A ξtilde (c k), y k⟫_ℝ =
      ∑ j : Fin T,
        ⟪if hj : (j : ℕ) < (c ⟨0, ht⟩).1 + 1 then cycleCondCoeff ht A c y ⟨j, hj⟩ else 0,
          ξtilde j⟫_ℝ := by
  simp_rw [varTrajectory_apply, sum_inner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [show ∀ k : Fin t, ⟪if (j : ℕ) ≤ (c k).1 then
      (A ^ ((c k).1 - (j : ℕ))).toEuclideanLin (ξtilde j) else 0, y k⟫_ℝ =
      ⟪if (j : ℕ) ≤ (c k).1 then ((A ^ ((c k).1 - (j : ℕ)))ᵀ).toEuclideanLin (y k) else 0,
        ξtilde j⟫_ℝ from fun k ↦ by
    split_ifs <;> [exact inner_toEuclideanLin_transpose _ (ξtilde j) (y k); simp], ← sum_inner]
  congr 1
  by_cases hj : (j : ℕ) < (c ⟨0, ht⟩).1 + 1
  · simp [hj, cycleCondCoeff_def]
  · simp only [hj, ↓reduceDIte]
    exact Finset.sum_eq_zero fun k _ ↦ by
      have hk_le : (c k).1 ≤ (c ⟨0, ht⟩).1 := hc.le_zero k
      simp [show ¬ (j : ℕ) ≤ (c k).1 by omega]

/-- Conditional Gaussian law of `σ * ∑ k, ⟪varTrajectory A ξtilde (c k), y k⟫`. -/
theorem hasLaw_varTrajectory_cond_inner {d t T : ℕ} {ht : 0 < t} (A : Matrix (Fin d) (Fin d) ℝ)
    (σ : ℝ) {c : Fin t → Fin T} (hc : IsCanonicalCycle ht c)
    (y : Fin t → EuclideanSpace ℝ (Fin d)) :
    HasLaw
      (fun ξtilde : Fin T → EuclideanSpace ℝ (Fin d) ↦
        σ * ∑ k : Fin t, ⟪varTrajectory A ξtilde (c k), y k⟫_ℝ)
      (gaussianReal 0 ⟨σ ^ 2 * barSigmaSq ht A c y,
        mul_nonneg (sq_nonneg σ) (barSigmaSq_nonneg ht A c y)⟩)
      (Measure.pi fun _ : Fin T ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  let m := (c ⟨0, ht⟩).1 + 1
  have hm : m ≤ T := (c ⟨0, ht⟩).isLt
  let v : Fin T → EuclideanSpace ℝ (Fin d) := fun j ↦
    σ • if hj : (j : ℕ) < m then cycleCondCoeff ht A c y ⟨j, hj⟩ else 0
  have heq : ∀ ξtilde : Fin T → EuclideanSpace ℝ (Fin d),
      σ * ∑ k : Fin t, ⟪varTrajectory A ξtilde (c k), y k⟫_ℝ =
        ∑ j : Fin T, ⟪v j, ξtilde j⟫_ℝ := fun ξtilde ↦ by
    rw [varTrajectory_cond_inner_eq A hc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp [v]; rw [real_inner_smul_left]
  have hvar : ∑ j : Fin T, ‖v j‖ ^ 2 = σ ^ 2 * barSigmaSq ht A c y := by
    rw [show (∑ j : Fin T, ‖v j‖ ^ 2) = ∑ j : Fin T, if hj : (j : ℕ) < m then
        σ ^ 2 * ‖cycleCondCoeff ht A c y ⟨j, hj⟩‖ ^ 2 else 0 from
      Finset.sum_congr rfl fun j _ ↦ by
        dsimp [v]; split_ifs <;> simp [norm_smul, Real.norm_eq_abs, mul_pow],
      sum_fin_dite_lt hm fun _ b ↦ σ ^ 2 * ‖cycleCondCoeff ht A c y b‖ ^ 2,
      ← Finset.mul_sum, barSigmaSq_def]
  rw [show (⟨σ ^ 2 * barSigmaSq ht A c y,
      mul_nonneg (sq_nonneg σ) (barSigmaSq_nonneg ht A c y)⟩ : ℝ≥0) =
      ⟨∑ j : Fin T, ‖v j‖ ^ 2, Finset.sum_nonneg fun _ _ ↦ sq_nonneg _⟩ from
    NNReal.coe_injective hvar.symm, funext heq]
  exact hasLaw_sum_inner_pi_stdGaussian v

/-- Conditional variance bound (`analysis.tex:405-536`):
`barSigmaSq ≤ (1 - ‖A‖)⁻¹ ^ 3 * ∑ k, ‖y k‖ ^ 2`. -/
theorem barSigmaSq_le_div_pow_three {d t T : ℕ} (ht : 2 ≤ t)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : ‖A‖ < 1)
    {c : Fin t → Fin T} (hc : IsCanonicalCycle (by omega) c)
    (y : Fin t → EuclideanSpace ℝ (Fin d)) :
    barSigmaSq (by omega) A c y ≤ (1 - ‖A‖)⁻¹ ^ 3 * ∑ k : Fin t, ‖y k‖ ^ 2 := by
  have ht0 : 0 < t := by omega
  have hAn : 0 ≤ ‖A‖ := norm_nonneg A
  have h1A_pos : 0 < 1 - ‖A‖ := sub_pos.mpr hA
  have hA2_lt : ‖A‖ ^ 2 < 1 := by nlinarith
  have hcard_img : (Finset.univ.image c).card = t := by
    rw [Finset.card_image_of_injective _ hc.injective, Finset.card_univ, Fintype.card_fin]
  let eInc : Fin t ≃o (Finset.univ.image c) := (Finset.univ.image c).orderIsoOfFin hcard_img
  let eC : Fin t ≃ (Finset.univ.image c) :=
    Equiv.ofBijective (fun k ↦ ⟨c k, Finset.mem_image_of_mem c (Finset.mem_univ k)⟩)
      ⟨fun _ _ h ↦ hc.injective (congrArg Subtype.val h), fun ⟨u, hu⟩ ↦ by
        obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hu; exact ⟨k, Subtype.ext hk⟩⟩
  let σ : Equiv.Perm (Fin t) := Fin.revPerm.trans (eInc.toEquiv.trans eC.symm)
  let r : Fin t → ℕ := fun s ↦ (c (σ s)).1
  let y' : Fin t → EuclideanSpace ℝ (Fin d) := fun s ↦ y (σ s)
  have hr_anti : StrictAnti r := fun s₁ s₂ hlt ↦ by
    have hcs : ∀ s : Fin t, c (σ s) = (eInc s.rev).1 := fun s ↦
      congrArg Subtype.val (eC.apply_symm_apply (eInc s.rev))
    change (c (σ s₂)).1 < (c (σ s₁)).1
    rw [hcs s₂, hcs s₁]; exact eInc.strictMono (Fin.rev_lt_rev.mpr hlt)
  let m := (c ⟨0, ht0⟩).1 + 1
  have hr_le0 : ∀ s : Fin t, r s ≤ r ⟨0, ht0⟩ := fun s ↦
    hr_anti.antitone (Fin.le_def.mpr (Nat.zero_le s.1))
  have hr0_eq : r ⟨0, ht0⟩ = (c ⟨0, ht0⟩).1 :=
    le_antisymm (Fin.le_def.mp (hc.le_zero (σ ⟨0, ht0⟩)))
      (by simpa [r] using hr_le0 (σ.symm ⟨0, ht0⟩))
  have hy_sum : ∑ k : Fin t, ‖y k‖ ^ 2 = ∑ s : Fin t, ‖y' s‖ ^ 2 :=
    (Equiv.sum_comp σ fun k ↦ ‖y k‖ ^ 2).symm
  let low : Fin t → ℕ := fun s ↦ if hs : s.1 + 1 < t then r ⟨s.1 + 1, hs⟩ + 1 else 0
  let S : Fin t → Finset (Fin m) := fun s ↦
    Finset.univ.filter fun j : Fin m ↦ low s ≤ j.1 ∧ j.1 ≤ r s
  have hlt_disj : ∀ {s₁ s₂ : Fin t}, s₁ < s₂ → Disjoint (S s₁) (S s₂) :=
      fun {s₁ s₂} hlt ↦ by
    rw [Finset.disjoint_left]; intro j hj₁ hj₂
    dsimp [S] at hj₁ hj₂; rw [Finset.mem_filter] at hj₁ hj₂
    have hs1 : s₁.1 + 1 < t := Nat.lt_of_le_of_lt hlt s₂.isLt
    have hlow1 : r ⟨s₁.1 + 1, hs1⟩ + 1 ≤ j.1 := by simpa [low, hs1] using hj₁.2.1
    have hr2 : r s₂ ≤ r ⟨s₁.1 + 1, hs1⟩ := hr_anti.antitone (Fin.le_def.mpr hlt)
    omega
  have hS_disj : Pairwise fun s₁ s₂ ↦ Disjoint (S s₁) (S s₂) := fun _ _ hne ↦
    (lt_or_gt_of_ne hne).elim (fun h ↦ hlt_disj h) (fun h ↦ (hlt_disj h).symm)
  have hS_cover : (Finset.univ : Finset (Fin m)) = Finset.univ.biUnion S := by
    ext j; simp only [Finset.mem_univ, Finset.mem_biUnion, true_and, true_iff]
    let Tset := Finset.univ.filter fun s : Fin t ↦ j.1 ≤ r s
    have hTne : Tset.Nonempty :=
      ⟨⟨0, ht0⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := j.isLt; omega⟩⟩
    let s₀ := Tset.max' hTne
    refine ⟨s₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_,
      (Finset.mem_filter.mp (Finset.max'_mem Tset hTne)).2⟩⟩
    by_cases hs : s₀.1 + 1 < t
    · simp only [low, hs, ↓reduceDIte]; by_contra! hle
      have hmax := Finset.le_max' Tset ⟨s₀.1 + 1, hs⟩
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
      rw [Fin.le_def] at hmax; dsimp at hmax; omega
    · simp [low, hs]
  let w : Fin t → EuclideanSpace ℝ (Fin d) := fun s ↦
    ∑ k : Fin t, if k ≤ s then ((A ^ (r k - r s))ᵀ).toEuclideanLin (y' k) else 0
  have hv_factor : ∀ (s : Fin t) (j : Fin m), j ∈ S s →
      cycleCondCoeff ht0 A c y j = ((A ^ (r s - j.1))ᵀ).toEuclideanLin (w s) := fun s j hj ↦ by
    dsimp [S] at hj; rw [Finset.mem_filter] at hj
    have hlow := hj.2.1; have hup := hj.2.2
    rw [cycleCondCoeff_def, ← Equiv.sum_comp σ]
    change (∑ k : Fin t, if (j : ℕ) ≤ r k then
        ((A ^ (r k - (j : ℕ)))ᵀ).toEuclideanLin (y' k) else 0) =
      ((A ^ (r s - j.1))ᵀ).toEuclideanLin (w s)
    dsimp [w]; rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hiff : (j : ℕ) ≤ r k ↔ k ≤ s := ⟨fun hjk ↦ by
      by_contra hnot
      have hsk : s < k := lt_of_not_ge hnot
      have hs1 : s.1 + 1 < t := Nat.lt_of_le_of_lt hsk k.isLt
      have hlow' : r ⟨s.1 + 1, hs1⟩ + 1 ≤ j.1 := by simpa [low, hs1] using hlow
      have hrk : r k ≤ r ⟨s.1 + 1, hs1⟩ := hr_anti.antitone (Fin.le_def.mpr hsk)
      omega, fun hks ↦ hup.trans (hr_anti.antitone hks)⟩
    by_cases hks : k ≤ s
    · have hjk : (j : ℕ) ≤ r k := hiff.mpr hks
      have hrsk : r s ≤ r k := hr_anti.antitone hks
      simp only [hjk, hks, ↓reduceIte]
      rw [show r k - (j : ℕ) = (r k - r s) + (r s - j.1) by omega,
        pow_add, Matrix.transpose_mul, Matrix.toLpLin_mul_same 2]
      rfl
    · have hjk : ¬ (j : ℕ) ≤ r k := fun h ↦ hks (hiff.mp h)
      simp [hjk, hks]
  have hpart_sum :
      barSigmaSq ht0 A c y ≤ (1 - ‖A‖ ^ 2)⁻¹ * ∑ s : Fin t, ‖w s‖ ^ 2 := by
    rw [barSigmaSq_def]; conv_lhs => rw [hS_cover]
    rw [Finset.sum_biUnion fun s₁ _ s₂ _ hne ↦ hS_disj hne, Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    have hsub_sum :
        ∑ j ∈ S s, (‖A‖ ^ 2) ^ (r s - j.1) ≤ ∑ i ∈ Finset.range (r s + 1), (‖A‖ ^ 2) ^ i := by
      refine (Finset.sum_image (f := fun i ↦ (‖A‖ ^ 2) ^ i) (g := fun j : Fin m ↦ r s - j.1)
        fun j₁ hj₁ j₂ hj₂ heq ↦ by
          dsimp [S] at hj₁ hj₂; rw [Finset.mem_coe, Finset.mem_filter] at hj₁ hj₂
          dsimp only at heq; exact Fin.ext (by omega)).symm.trans_le
        (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.image_subset_iff.mpr fun j _ ↦ Finset.mem_range.mpr (by omega))
          fun _ _ _ ↦ pow_nonneg (sq_nonneg _) _)
    calc ∑ j ∈ S s, ‖cycleCondCoeff ht0 A c y j‖ ^ 2
        ≤ ∑ j ∈ S s, ‖w s‖ ^ 2 * (‖A‖ ^ 2) ^ (r s - j.1) := Finset.sum_le_sum fun j hj ↦ by
          rw [hv_factor s j hj]; exact opNorm_transpose_pow_mulVec_sq_le A (r s - j.1) (w s)
      _ = ‖w s‖ ^ 2 * ∑ j ∈ S s, (‖A‖ ^ 2) ^ (r s - j.1) := by rw [← Finset.mul_sum]
      _ ≤ (1 - ‖A‖ ^ 2)⁻¹ * ‖w s‖ ^ 2 := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right
            (hsub_sum.trans (sum_range_pow_le_inv_one_sub (sq_nonneg _) hA2_lt _)) (sq_nonneg _)
  let Tker : ℤ → Matrix (Fin d) (Fin d) ℝ := fun l ↦ if 0 ≤ l then (A ^ l.toNat)ᵀ else 0
  let G : Matrix (Fin m × Fin d) (Fin m × Fin d) ℝ := Matrix.intBlockToeplitz m Tker
  let pos : Fin t → Fin m := fun s ↦ ⟨m - 1 - r s, by have := hr_le0 s; omega⟩
  have hpos_inj : Function.Injective pos := fun s₁ s₂ heq ↦ by
    have hval := congrArg Fin.val heq; dsimp [pos] at hval
    have := hr_le0 s₁; have := hr_le0 s₂; exact hr_anti.injective (by omega)
  let Y : EuclideanSpace ℝ (Fin m × Fin d) :=
    WithLp.toLp 2 fun q : Fin m × Fin d ↦ ∑ k : Fin t, if q.1 = pos k then y' k q.2 else 0
  have hY_pos : ∀ (k₀ : Fin t) (u : Fin d), Y (pos k₀, u) = y' k₀ u := fun k₀ u ↦ by
    simp only [Y]; rw [Finset.sum_eq_single k₀]
    · simp
    · intro k _ hk; simp [show pos k₀ ≠ pos k from fun h ↦ hk (hpos_inj h).symm]
    · exact fun hm' ↦ absurd (Finset.mem_univ k₀) hm'
  have hY_zero : ∀ a : Fin m, (∀ k : Fin t, a ≠ pos k) → ∀ u : Fin d, Y (a, u) = 0 :=
    fun a ha u ↦ by simp only [Y]; exact Finset.sum_eq_zero fun k _ ↦ by simp [ha k]
  have hsum_pos : ∀ f : Fin m → ℝ, (∀ a : Fin m, (∀ k : Fin t, a ≠ pos k) → f a = 0) →
      ∑ a : Fin m, f a = ∑ k : Fin t, f (pos k) := fun f hf ↦ by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ Finset.univ.image pos)]
    have h0 : ∑ a ∈ Finset.univ.filter (· ∉ Finset.univ.image pos), f a = 0 :=
      Finset.sum_eq_zero fun a ha ↦ hf a fun k heq ↦
        (Finset.mem_filter.mp ha).2 (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, heq.symm⟩)
    rw [h0, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_image fun s₁ _ s₂ _ h ↦ hpos_inj h]
  have hY_norm : ‖Y‖ ^ 2 = ∑ k : Fin t, ‖y' k‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, hsum_pos _ fun a ha ↦
      Finset.sum_eq_zero fun u _ ↦ by simp [hY_zero a ha u]]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [PiLp.norm_sq_eq_of_L2]; exact Finset.sum_congr rfl fun u _ ↦ by rw [hY_pos]
  have hGY : ∀ (s : Fin t) (u : Fin d), (G.toEuclideanLin Y) (pos s, u) = w s u := fun s u ↦ by
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, G,
      Matrix.intBlockToeplitz_apply]
    rw [hsum_pos _ fun b hb ↦ Finset.sum_eq_zero fun v _ ↦ by simp [hY_zero b hb v]]
    dsimp [w]; rw [WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hdiff_z : (pos s : ℤ) - (pos k : ℤ) = (r k : ℤ) - (r s : ℤ) := by
      dsimp [pos]; have := hr_le0 s; have := hr_le0 k; omega
    rw [hdiff_z]
    by_cases hks : k ≤ s
    · have hrs : r s ≤ r k := hr_anti.antitone hks
      simp only [hks, ↓reduceIte, Tker, show 0 ≤ (r k : ℤ) - (r s : ℤ) by omega,
        show ((r k : ℤ) - (r s : ℤ)).toNat = r k - r s by omega,
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun v _ ↦ by rw [hY_pos]
    · have hrs : r k < r s := hr_anti (lt_of_not_ge hks)
      simp [hks, Tker, show ¬ r s ≤ r k by omega]
  have hw_sum : ∑ s : Fin t, ‖w s‖ ^ 2 ≤ ‖G.toEuclideanLin Y‖ ^ 2 := by
    rw [show (∑ s : Fin t, ‖w s‖ ^ 2) =
        ∑ a ∈ Finset.univ.image pos, ∑ u : Fin d, ‖(G.toEuclideanLin Y) (a, u)‖ ^ 2 by
      rw [Finset.sum_image fun s₁ _ s₂ _ h ↦ hpos_inj h]
      exact Finset.sum_congr rfl fun s _ ↦ by
        rw [PiLp.norm_sq_eq_of_L2]; exact Finset.sum_congr rfl fun u _ ↦ by rw [hGY s u],
      PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hG_norm : ‖G‖ ≤ (1 - ‖A‖)⁻¹ := by
    refine (Matrix.l2_opNorm_intBlockToeplitz_le m Tker).trans
      (le_trans ?_ (sum_range_pow_le_inv_one_sub hAn hA m))
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun l : ℤ ↦ 0 ≤ l)]
    have hneg0 :
        ∑ l ∈ (Finset.Icc (-(m : ℤ) + 1) ((m : ℤ) - 1)).filter (fun l : ℤ ↦ ¬ 0 ≤ l),
          ‖Tker l‖ = 0 :=
      Finset.sum_eq_zero fun l hl ↦ by simp [Tker, (Finset.mem_filter.mp hl).2]
    rw [hneg0, add_zero]
    calc ∑ l ∈ (Finset.Icc (-(m : ℤ) + 1) ((m : ℤ) - 1)).filter (fun l : ℤ ↦ 0 ≤ l), ‖Tker l‖
        = ∑ n ∈ Finset.range m, ‖Tker (n : ℤ)‖ := Finset.sum_bij' (fun l _ ↦ l.toNat)
          (fun n _ ↦ (n : ℤ)) (fun l hl ↦ by simp at hl ⊢; omega)
          (fun n hn ↦ by simp at hn ⊢; omega)
          (fun l hl ↦ by rw [Finset.mem_filter] at hl; omega) (fun _ _ ↦ Int.toNat_natCast _)
          fun l hl ↦ by rw [Finset.mem_filter] at hl; rw [Int.toNat_of_nonneg hl.2]
      _ ≤ ∑ n ∈ Finset.range m, ‖A‖ ^ n := Finset.sum_le_sum fun n _ ↦ by
          simp only [Tker, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast,
            ← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
          exact l2_opNorm_pow_le A n
  have hw_bound : ∑ s : Fin t, ‖w s‖ ^ 2 ≤ (1 - ‖A‖)⁻¹ ^ 2 * ∑ k : Fin t, ‖y k‖ ^ 2 := by
    rw [hy_sum, ← hY_norm]
    calc ∑ s : Fin t, ‖w s‖ ^ 2 ≤ ‖G.toEuclideanLin Y‖ ^ 2 := hw_sum
      _ ≤ (‖G‖ * ‖Y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_toEuclideanLin_le G Y) 2
      _ ≤ (1 - ‖A‖)⁻¹ ^ 2 * ‖Y‖ ^ 2 := by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg G) hG_norm 2) (sq_nonneg _)
  have h1A2_inv_le : (1 - ‖A‖ ^ 2)⁻¹ ≤ (1 - ‖A‖)⁻¹ :=
    inv_anti₀ h1A_pos (by nlinarith [norm_nonneg A])
  calc barSigmaSq ht0 A c y
      ≤ (1 - ‖A‖ ^ 2)⁻¹ * ∑ s : Fin t, ‖w s‖ ^ 2 := hpart_sum
    _ ≤ (1 - ‖A‖)⁻¹ * ((1 - ‖A‖)⁻¹ ^ 2 * ∑ k : Fin t, ‖y k‖ ^ 2) :=
        mul_le_mul h1A2_inv_le hw_bound (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (inv_nonneg.mpr h1A_pos.le)
    _ = (1 - ‖A‖)⁻¹ ^ 3 * ∑ k : Fin t, ‖y k‖ ^ 2 := by ring

/-- **Proposition (`prop:tcycles`)**: upper bound on the probability that a canonical
`t`-cycle `c` (`2 ≤ t`) is augmenting under `CVAR(1)` (`eq:augmenting_proba_bound`). -/
theorem measure_isAugmentingCycle_le {d t T : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) {σ : ℝ}
    (hσ : 0 < σ) (hA : ‖A‖ < 1) {ht : 2 ≤ t} {c : Fin t → Fin T}
    (hc : IsCanonicalCycle (by omega) c) :
    (cvarNoiseMeasure d T
        {ω | IsAugmentingCycle
          (similarityMat (trajMatrix (varTrajectory A ω.1))
            (trajMatrix (cvarPrimeTraj A σ ω))) c}).toReal ≤
      (((1 - ‖A‖) ^ 3 / (4 * σ ^ 2)) •
        cycleMatrixL A ((c ⟨0, by omega⟩).1 + 1) c + 1).det ^ (-(1 / 2 : ℝ)) := by
  have ht0 : 0 < t := by omega
  let m := (c ⟨0, ht0⟩).1 + 1
  let L := cycleMatrixL A m c
  by_cases hd0 : d = 0
  · subst hd0; rw [Matrix.det_isEmpty, Real.one_rpow]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  · have hd : 0 < d := Nat.pos_of_ne_zero hd0
    let S : Set (NoiseSpace d T) :=
      {ω | IsAugmentingCycle
        (similarityMat (trajMatrix (varTrajectory A ω.1))
          (trajMatrix (cvarPrimeTraj A σ ω))) c}
    have h1A_pos := sub_pos.mpr hA; let c₀ : ℝ := (1 - ‖A‖) ^ 3 / (4 * σ ^ 2)
    have hc₀_nn : 0 ≤ c₀ := div_nonneg (pow_nonneg h1A_pos.le 3) (by positivity)
    have hm : m ≤ T := (c ⟨0, ht0⟩).isLt
    let quad : (Fin T → EuclideanSpace ℝ (Fin d)) → ℝ := fun ξ ↦
      ∑ k : Fin t, ‖varTrajectory A ξ (c (cycleNext k)) - varTrajectory A ξ (c k)‖ ^ 2
    have hquad_mat : ∀ ξ : Fin T → EuclideanSpace ℝ (Fin d),
        trajBlockVec (fun j : Fin m ↦ ξ (Fin.castLE hm j)) ⬝ᵥ
          (L *ᵥ trajBlockVec (fun j : Fin m ↦ ξ (Fin.castLE hm j))) = quad ξ := fun ξ ↦
      (sum_norm_sq_varTrajectory_sub_eq_dotProduct_cycleMatrixL A ξ hm
        (fun k ↦ Nat.succ_le_succ (hc.le_zero k))).symm
    have hne_idx : c (cycleNext ⟨0, ht0⟩) ≠ c ⟨0, ht0⟩ := fun heq ↦
      cycleNext_ne ht ⟨0, ht0⟩ (hc.injective heq)
    refine cvar_condGaussian_mgf_le hm (posSemidef_cycleMatrixL A m c) hc₀_nn
      (measurableSet_cvarAugmentingCycle A σ c) quad
      (continuous_finsetSum Finset.univ fun k _ ↦ ((continuous_varTrajectory_apply A
        (c (cycleNext k))).sub (continuous_varTrajectory_apply A (c k))).norm.pow 2)
      (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hquad_mat ?_
    filter_upwards [ae_varTrajectory_ne hd A hne_idx] with ξ hξ
    let y : Fin t → EuclideanSpace ℝ (Fin d) :=
      fun k ↦ varTrajectory A ξ (c (cycleNext k)) - varTrajectory A ξ (c k)
    have hy0_ne : y ⟨0, ht0⟩ ≠ 0 := sub_ne_zero.mpr hξ
    have hysum_pos : 0 < ∑ k : Fin t, ‖y k‖ ^ 2 := lt_of_lt_of_le
      (sq_pos_of_pos (norm_pos_iff.mpr hy0_ne))
      (Finset.single_le_sum (fun k _ ↦ sq_nonneg (‖y k‖)) (Finset.mem_univ _))
    have hbar_pos : 0 < barSigmaSq ht0 A c y := by
      refine lt_of_le_of_ne (barSigmaSq_nonneg ht0 A c y) (Ne.symm fun hzero ↦ ?_)
      rw [barSigmaSq_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hzero
      have hcoeff0 : ∀ j : Fin m, cycleCondCoeff ht0 A c y j = 0 := fun j ↦
        norm_eq_zero.mp (sq_eq_zero_iff.mp (hzero j (Finset.mem_univ j)))
      have hy_zero : ∀ s : ℕ, ∀ k : Fin t, m - 1 - (c k).1 = s → y k = 0 := by
        intro s; induction s using Nat.strong_induction_on with
        | ind s ih =>
          intro k hk
          let j : Fin m := ⟨(c k).1, Nat.lt_succ_of_le (hc.le_zero k)⟩
          have hj0 := hcoeff0 j
          rw [cycleCondCoeff_def, Finset.sum_eq_single k] at hj0
          · simpa [j, Matrix.transpose_one] using hj0
          · intro k' _ hne; by_cases hlt : (c k).1 < (c k').1
            · simp [ih (m - 1 - (c k').1) (by have := hc.le_zero k'; omega) k' rfl]
            · have hne' : (c k').1 ≠ (c k).1 := fun heq ↦ hne (hc.injective (Fin.ext heq))
              simp [show ¬ (j : ℕ) ≤ (c k').1 by dsimp [j]; omega]
          · exact fun hm' ↦ absurd (Finset.mem_univ k) hm'
      exact hy0_ne (hy_zero (m - 1 - (c ⟨0, ht0⟩).1) ⟨0, ht0⟩ rfl)
    let v : ℝ := σ ^ 2 * barSigmaSq ht0 A c y
    have hv_pos : 0 < v := mul_pos (sq_pos_iff.mpr hσ.ne') hbar_pos
    let thresh : ℝ := (1 / 2 : ℝ) * ∑ k : Fin t, ‖y k‖ ^ 2
    have hbound : c₀ * quad ξ ≤ thresh ^ 2 / v := by
      have hv_le : v ≤ σ ^ 2 * ((1 - ‖A‖)⁻¹ ^ 3 * ∑ k : Fin t, ‖y k‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (barSigmaSq_le_div_pow_three ht hA hc y) (sq_nonneg σ)
      rw [le_div_iff₀ hv_pos]
      calc c₀ * quad ξ * v
          ≤ c₀ * quad ξ * (σ ^ 2 * ((1 - ‖A‖)⁻¹ ^ 3 * ∑ k : Fin t, ‖y k‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hv_le (mul_nonneg hc₀_nn hysum_pos.le)
        _ = thresh ^ 2 := by
            dsimp [c₀, quad, thresh]; rw [inv_pow]; field_simp [h1A_pos.ne', hσ.ne']; ring
    have hsec_eq : Prod.mk ξ ⁻¹' S =
        {ξtilde : Fin T → EuclideanSpace ℝ (Fin d) |
          thresh ≤ σ * ∑ k : Fin t, ⟪varTrajectory A ξtilde (c k), y k⟫_ℝ} := by
      ext ξtilde; change IsAugmentingCycle _ c ↔ _
      rw [show cvarPrimeTraj A σ (ξ, ξtilde) =
          fun i ↦ varTrajectory A ξ i + σ • varTrajectory A ξtilde i from
        funext fun i ↦ cvarPrimeTraj_apply A σ (ξ, ξtilde) i]
      exact isAugmentingCycle_similarityMat_iff (varTrajectory A ξ) (varTrajectory A ξtilde) σ c
    have hlaw := hasLaw_varTrajectory_cond_inner A σ hc y
    refine ⟨v, hv_pos, thresh, mul_nonneg (by norm_num) hysum_pos.le, hbound, ?_⟩
    rw [hsec_eq, ← hlaw.map_eq, Measure.map_apply_of_aemeasurable hlaw.aemeasurable
      measurableSet_Ici]
    rfl

end GeneralCycles

end Papers.arxiv_2511_18553
