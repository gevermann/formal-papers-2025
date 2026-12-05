module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Janasz, Izabela Leśniak, "On free
   line arrangements with double, triple and quadruple points", arXiv:2504.05872,
   https://arxiv.org/abs/2504.05872. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.ComplexGeometricAnalysis.OrbifoldBMY
public import PaperLib.Geometry.HyperplaneArrangement.JacobianSyzygy
public import PaperLib.Geometry.HyperplaneArrangement.Melchior
public import PaperLib.Geometry.HyperplaneArrangement.PlaneTjurina
public import PaperLib.Geometry.HyperplaneArrangement.Simplicial
public import Mathlib.Basic.Complex.Basic

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Shared Definitions and Bridge Lemmas for `arxiv-2504.05872`

Core predicates, weak-combinatorics invariants, and canonical bridges to `PaperLib` for the
formalization of Marek Janasz and Izabela Leśniak, *"On free line arrangements with double, triple
and quadruple points"* (`arXiv:2504.05872`).

## Main declarations

* `HasAtMostQuadruplePoints`: every point in `ℙ K (Fin 3 → K)` lies on at most `4` lines of `𝒜`.
* `IsNonPencil`: no point in `ℙ K (Fin 3 → K)` lies on every line of `𝒜`.
* `IsComplexFree`: a real projective line arrangement `𝒜` whose complexification
  `baseChangeArrangement (algebraMap ℝ ℂ) 𝒜` is free (`IsFreeLineArrangement`).
* `weakCombinatorics`: the weak-combinatorics tuple `(d, n₂, n₃, n₄)`.
* `IsMLineArrangement`: a projective line arrangement with at most quadruple intersection points
  attaining total Tjurina number `3m² + 1` (`d = 2m + 1 ≥ 5`) or `3m² - 3m + 3` (`d = 2m ≥ 4`).
* `admissibleFreeRealWeakCombinatorics`, `admissibleMLineWeakCombinatorics`,
  `nonRealizableMLineWeakCombinatorics`, `realizableMLineWeakCombinatorics`: the explicit finite
  tables of weak combinatorics from Theorems `ThExists`, `classy`, and `B`.

## Source correspondence

Corresponds to `source.tex` (`arXiv:2504.05872`):
* Section 1 (`source.tex:102-104`): `weakCombinatorics`.
* Section 2 (`source.tex:112-153`): `IsComplexFree`,
  `isFreeLineArrangement_iff_isIrrelevantSaturated_jacobianIdeal`,
  `totalTjurinaNumber_eq_mdr_of_isFreeLineArrangement`, `melchior_quadruple`,
  `isSimplicialLineArrangement_iff_quadruple`.
* Section 3 (`source.tex:203-229`): `admissibleFreeRealWeakCombinatorics`.
* Section 4 (`source.tex:258-276, 314-319, 346-352`): `IsMLineArrangement`,
  `isMLineArrangement_odd_iff`, `isMLineArrangement_even_iff`,
  `admissibleMLineWeakCombinatorics`, `nonRealizableMLineWeakCombinatorics`,
  `realizableMLineWeakCombinatorics`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_05872

open scoped LinearAlgebra.Projectivization
open Projectivization (IsProjectiveLineArrangement pointMultiplicity singularPoints
  concurrencyCount baseChangeArrangement totalTjurinaNumber centralOfLineArrangement
  IsFreeLineArrangement IsSimplicialLineArrangement)

/-! ### 1. Quadruple-point bound, non-pencil condition, and naive / Tjurina counts -/

section QuadrupleAndNonPencil

variable {K L : Type*} [Field K] [Field L]

/-- A projective line arrangement `𝒜` in `ℙ²_K` has at most quadruple intersection points if every
projective point lies on at most `4` lines of `𝒜`. -/
def HasAtMostQuadruplePoints (𝒜 : Finset (Projectivization.Subspace K (Fin 3 → K))) : Prop :=
  ∀ p : ℙ K (Fin 3 → K), pointMultiplicity 𝒜 p ≤ 4

/-- Definitional expansion of `HasAtMostQuadruplePoints`. -/
theorem hasAtMostQuadruplePoints_def (𝒜 : Finset (Projectivization.Subspace K (Fin 3 → K))) :
    HasAtMostQuadruplePoints 𝒜 ↔ ∀ p : ℙ K (Fin 3 → K), pointMultiplicity 𝒜 p ≤ 4 := Iff.rfl

/-- Characterization of `HasAtMostQuadruplePoints`. -/
@[simp, grind =]
theorem hasAtMostQuadruplePoints_iff (𝒜 : Finset (Projectivization.Subspace K (Fin 3 → K))) :
    HasAtMostQuadruplePoints 𝒜 ↔ ∀ p : ℙ K (Fin 3 → K), pointMultiplicity 𝒜 p ≤ 4 := Iff.rfl

/-- Under `HasAtMostQuadruplePoints`, every concurrency count `n_k` with `k ≥ 5` vanishes. -/
theorem concurrencyCount_eq_zero_of_hasAtMostQuadruplePoints
    {𝒜 : Finset (Projectivization.Subspace K (Fin 3 → K))}
    (h4 : HasAtMostQuadruplePoints 𝒜) {k : ℕ} (hk : 5 ≤ k) :
    concurrencyCount 𝒜 k = 0 := by
  rw [Projectivization.concurrencyCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ hpk
  have hle := h4 p
  omega

/-- A projective line arrangement has at most quadruple points iff `concurrencyCount 𝒜 k = 0` for
every `k ≥ 5`. -/
theorem hasAtMostQuadruplePoints_iff_forall_concurrencyCount
    {𝒜 : Finset (Projectivization.Subspace K (Fin 3 → K))} (h𝒜 : IsProjectiveLineArrangement 𝒜) :
    HasAtMostQuadruplePoints 𝒜 ↔ ∀ k : ℕ, 5 ≤ k → concurrencyCount 𝒜 k = 0 := by
  refine ⟨fun h4 k hk ↦ concurrencyCount_eq_zero_of_hasAtMostQuadruplePoints h4 hk, fun h0 p ↦ ?_⟩
  by_contra hgt
  have h5 : 5 ≤ pointMultiplicity 𝒜 p := by omega
  have hp : p ∈ singularPoints 𝒜 :=
    (Projectivization.mem_singularPoints_iff h𝒜 p).mpr (by omega)
  have hpos : 0 < concurrencyCount 𝒜 (pointMultiplicity 𝒜 p) := by
    rw [Projectivization.concurrencyCount_def, Finset.card_pos]
    exact ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
  have hzero := h0 (pointMultiplicity 𝒜 p) h5
  omega

/-- Field base change preserves `HasAtMostQuadruplePoints`. -/
theorem hasAtMostQuadruplePoints_baseChangeArrangement (σ : K →+* L)
    {𝒜 : Finset (Projectivization.Subspace K (Fin 3 → K))} (h𝒜 : IsProjectiveLineArrangement 𝒜) :
    HasAtMostQuadruplePoints (baseChangeArrangement σ 𝒜) ↔ HasAtMostQuadruplePoints 𝒜 := by
  rw [hasAtMostQuadruplePoints_iff_forall_concurrencyCount
      (Projectivization.isProjectiveLineArrangement_baseChangeArrangement σ h𝒜),
    hasAtMostQuadruplePoints_iff_forall_concurrencyCount h𝒜]
  simp only [Projectivization.concurrencyCount_baseChangeArrangement σ h𝒜]

/-- Helper splitting `∑ k ∈ Finset.Icc 2 d, f k (concurrencyCount 𝒜 k)` when `𝒜` has at most
quadruple points and `f k 0 = 0`. -/
theorem sum_Icc_two_eq_of_hasAtMostQuadruplePoints {M : Type*} [AddCommMonoid M]
    {𝒜 : Finset (Projectivization.Subspace K (Fin 3 → K))} (h4 : HasAtMostQuadruplePoints 𝒜)
    (f : ℕ → ℕ → M) (hf0 : ∀ k, f k 0 = 0) :
    ∑ k ∈ Finset.Icc 2 𝒜.card, f k (concurrencyCount 𝒜 k) =
      f 2 (concurrencyCount 𝒜 2) + f 3 (concurrencyCount 𝒜 3) +
        f 4 (concurrencyCount 𝒜 4) := by
  have hzero_gt : ∀ k : ℕ, 𝒜.card < k → concurrencyCount 𝒜 k = 0 := fun k hk ↦ by
    rw [Projectivization.concurrencyCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ hpk
    have hle := Projectivization.pointMultiplicity_le_card 𝒜 p
    omega
  have hsub : Finset.Icc 2 𝒜.card ⊆ Finset.Icc 2 (max 4 𝒜.card) :=
    Finset.Icc_subset_Icc_right (le_max_right 4 𝒜.card)
  rw [Finset.sum_subset hsub]
  · have hsplit : Finset.Icc 2 (max 4 𝒜.card) =
        insert 2 (insert 3 (insert 4 (Finset.Icc 5 (max 4 𝒜.card)))) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_insert (by simp), Finset.sum_eq_zero, add_zero, add_assoc]
    intro k hk
    rw [concurrencyCount_eq_zero_of_hasAtMostQuadruplePoints h4 (Finset.mem_Icc.mp hk).1, hf0]
  · intro k hk hnot
    have hk_gt : 𝒜.card < k := by
      simp only [Finset.mem_Icc] at hk hnot; omega
    rw [hzero_gt k hk_gt, hf0]

/-- **Naive combinatorial count** for a line arrangement with at most quadruple points:
`d * (d - 1) = 2 * n₂ + 6 * n₃ + 12 * n₄`. -/
theorem naive_count_of_hasAtMostQuadruplePoints
    {𝒜 : Finset (Projectivization.Subspace K (Fin 3 → K))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (h4 : HasAtMostQuadruplePoints 𝒜) :
    𝒜.card * (𝒜.card - 1) =
      2 * concurrencyCount 𝒜 2 + 6 * concurrencyCount 𝒜 3 + 12 * concurrencyCount 𝒜 4 := by
  have hq := Projectivization.sum_sq_sub_mul_concurrencyCount h𝒜
  have hsum : ∑ r ∈ Finset.Icc 2 𝒜.card,
      ((r : ℚ) ^ 2 - (r : ℚ)) * (concurrencyCount 𝒜 r : ℚ) =
      2 * (concurrencyCount 𝒜 2 : ℚ) + 6 * (concurrencyCount 𝒜 3 : ℚ) +
        12 * (concurrencyCount 𝒜 4 : ℚ) := by
    have h := sum_Icc_two_eq_of_hasAtMostQuadruplePoints h4
      (fun k c ↦ ((k : ℚ) ^ 2 - (k : ℚ)) * (c : ℚ)) (fun _ ↦ by simp)
    norm_num at h
    linarith
  rw [hsum] at hq
  rcases Nat.eq_zero_or_pos 𝒜.card with hd0 | hdpos
  · have hzero : ∀ k ≥ 2, concurrencyCount 𝒜 k = 0 := fun k hk ↦ by
      rw [Projectivization.concurrencyCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _ hpk
      have hle := Projectivization.pointMultiplicity_le_card 𝒜 p
      omega
    simp [hd0, hzero 2 (by omega), hzero 3 (by omega), hzero 4 (by omega)]
  · have hq' : ((𝒜.card * (𝒜.card - 1) : ℕ) : ℚ) =
        ((2 * concurrencyCount 𝒜 2 + 6 * concurrencyCount 𝒜 3 +
          12 * concurrencyCount 𝒜 4 : ℕ) : ℚ) := by
      push_cast [Nat.cast_sub hdpos]
      linarith
    exact_mod_cast hq'

/-- **Total Tjurina number formula** for a line arrangement with at most quadruple points:
`τ(𝒜) = n₂ + 4 * n₃ + 9 * n₄`. -/
theorem totalTjurinaNumber_of_hasAtMostQuadruplePoints
    {𝒜 : Finset (Projectivization.Subspace K (Fin 3 → K))}
    (h4 : HasAtMostQuadruplePoints 𝒜) :
    totalTjurinaNumber 𝒜 =
      concurrencyCount 𝒜 2 + 4 * concurrencyCount 𝒜 3 + 9 * concurrencyCount 𝒜 4 := by
  rw [Projectivization.totalTjurinaNumber_eq_sum_concurrencyCount]
  have h := sum_Icc_two_eq_of_hasAtMostQuadruplePoints h4
    (fun k c ↦ (k - 1) ^ 2 * c) (fun _ ↦ by simp)
  simpa only [Nat.reduceSub, one_pow, one_mul, Nat.reducePow] using h

/-- A projective line arrangement `𝒜` is non-trivial (not a pencil) if no single point lies on
every line of `𝒜`. -/
def IsNonPencil (𝒜 : Finset (Projectivization.Subspace K (Fin 3 → K))) : Prop :=
  ¬ ∃ p : ℙ K (Fin 3 → K), ∀ L ∈ 𝒜, p ∈ L

/-- Definitional expansion of `IsNonPencil`. -/
theorem isNonPencil_def (𝒜 : Finset (Projectivization.Subspace K (Fin 3 → K))) :
    IsNonPencil 𝒜 ↔ ¬ ∃ p : ℙ K (Fin 3 → K), ∀ L ∈ 𝒜, p ∈ L := Iff.rfl

/-- Characterization of `IsNonPencil`. -/
@[simp, grind =]
theorem isNonPencil_iff (𝒜 : Finset (Projectivization.Subspace K (Fin 3 → K))) :
    IsNonPencil 𝒜 ↔ ¬ ∃ p : ℙ K (Fin 3 → K), ∀ L ∈ 𝒜, p ∈ L := Iff.rfl

/-- Every non-pencil projective line arrangement has at least `3` lines. -/
theorem three_le_card_of_isNonPencil {𝒜 : Finset (Projectivization.Subspace K (Fin 3 → K))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (hnp : IsNonPencil 𝒜) : 3 ≤ 𝒜.card := by
  classical
  by_contra hlt
  have hle : 𝒜.card ≤ 2 := by omega
  rcases Finset.eq_empty_or_nonempty 𝒜 with rfl | ⟨L₁, hL₁⟩
  · exact hnp ⟨Projectivization.mk K ![1, 0, 0] (fun h ↦ by
        have h0 := congr_fun h 0; simp at h0),
      fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  · rcases Finset.eq_empty_or_nonempty (𝒜.erase L₁) with he | ⟨L₂, hL₂⟩
    · have hdim : Module.finrank K L₁.submodule = 2 :=
        (Projectivization.isProjectiveLineArrangement_iff 𝒜).mp h𝒜 L₁ hL₁
      obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := L₁.submodule) fun hb ↦ by
        rw [hb, finrank_bot] at hdim; omega
      refine hnp ⟨Projectivization.mk K v hv0, fun L hL ↦ ?_⟩
      have hLL₁ : L = L₁ := by
        by_contra hne
        exact Finset.notMem_empty L (he ▸ Finset.mem_erase.mpr ⟨hne, hL⟩)
      subst hLL₁
      exact (Projectivization.Subspace.mem_submodule_iff L hv0).mp hv
    · have hne : L₂ ≠ L₁ := (Finset.mem_erase.mp hL₂).1
      have hL₂' : L₂ ∈ 𝒜 := (Finset.mem_erase.mp hL₂).2
      have hdim1 : Module.finrank K L₁.submodule = 2 :=
        (Projectivization.isProjectiveLineArrangement_iff 𝒜).mp h𝒜 L₁ hL₁
      have hdim2 : Module.finrank K L₂.submodule = 2 :=
        (Projectivization.isProjectiveLineArrangement_iff 𝒜).mp h𝒜 L₂ hL₂'
      have hsup : Module.finrank K (L₁.submodule ⊔ L₂.submodule : Submodule K (Fin 3 → K)) ≤ 3 := by
        simpa using Submodule.finrank_le (L₁.submodule ⊔ L₂.submodule)
      have hinf := Submodule.finrank_sup_add_finrank_inf_eq L₁.submodule L₂.submodule
      obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (p := L₁.submodule ⊓ L₂.submodule) fun hb ↦ by rw [hb, finrank_bot] at hinf; omega
      refine hnp ⟨Projectivization.mk K v hv0, fun L hL ↦ ?_⟩
      have h𝒜eq : 𝒜 = {L₁, L₂} := by
        refine (Finset.eq_of_subset_of_card_le (Finset.insert_subset hL₁
          (Finset.singleton_subset_iff.mpr hL₂')) ?_).symm
        rw [Finset.card_pair hne.symm]; exact hle
      rw [h𝒜eq, Finset.mem_insert, Finset.mem_singleton] at hL
      rcases hL with rfl | rfl
      · exact (Projectivization.Subspace.mem_submodule_iff L hv0).mp hv.1
      · exact (Projectivization.Subspace.mem_submodule_iff L hv0).mp hv.2

/-- Any projective line arrangement with `HasAtMostQuadruplePoints` and at least `5` lines is
automatically not a pencil. -/
theorem isNonPencil_of_five_le_card {𝒜 : Finset (Projectivization.Subspace K (Fin 3 → K))}
    (h4 : HasAtMostQuadruplePoints 𝒜) (h5 : 5 ≤ 𝒜.card) : IsNonPencil 𝒜 := by
  classical
  rintro ⟨p, hp⟩
  have hmult : pointMultiplicity 𝒜 p = 𝒜.card := by
    rw [Projectivization.pointMultiplicity_def, Finset.filter_true_of_mem fun L hL ↦ hp L hL]
  have hle := h4 p
  omega

end QuadrupleAndNonPencil

/-! ### 2. Real Melchior, simpliciality, and complexified freeness bridges -/

section RealAndFreeBridges

/-- **Melchior's inequality for quadruple-point real arrangements**: if `𝒜 ⊂ ℙ²_ℝ` is a non-pencil
arrangement with at most quadruple points, then `3 + n₄ ≤ n₂`. -/
theorem melchior_quadruple {𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (hnp : IsNonPencil 𝒜)
    (h4 : HasAtMostQuadruplePoints 𝒜) :
    3 + concurrencyCount 𝒜 4 ≤ concurrencyCount 𝒜 2 := by
  have hm := Projectivization.melchior_inequality_lineArrangement h𝒜 hnp
  have hsum := sum_Icc_two_eq_of_hasAtMostQuadruplePoints h4
    (fun k c ↦ (3 - (k : ℤ)) * (c : ℤ)) (fun _ ↦ by simp)
  rw [hsum] at hm
  norm_num at hm
  omega

/-- **Melchior equality characterization for quadruple-point real arrangements**: a non-pencil
real arrangement `𝒜` with at most quadruple points is simplicial iff `n₂ = 3 + n₄`. -/
theorem isSimplicialLineArrangement_iff_quadruple
    {𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (hnp : IsNonPencil 𝒜)
    (h4 : HasAtMostQuadruplePoints 𝒜) :
    IsSimplicialLineArrangement 𝒜 ↔ concurrencyCount 𝒜 2 = 3 + concurrencyCount 𝒜 4 := by
  rw [Projectivization.melchior_equality_lineArrangement_iff h𝒜 hnp]
  have hsum := sum_Icc_two_eq_of_hasAtMostQuadruplePoints h4
    (fun k c ↦ (3 - (k : ℤ)) * (c : ℤ)) (fun _ ↦ by simp)
  rw [hsum]
  norm_num
  omega

/-- Every non-pencil simplicial real arrangement of `d ≥ 6` lines with at most quadruple points has
at least `4` triple points (`4 ≤ n₃`). -/
theorem four_le_n3_of_simplicial_quadruple {𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (hnp : IsNonPencil 𝒜)
    (h4 : HasAtMostQuadruplePoints 𝒜) (h6 : 6 ≤ 𝒜.card)
    (hsimp : IsSimplicialLineArrangement 𝒜) :
    4 ≤ concurrencyCount 𝒜 3 := by
  have hlb := Projectivization.simplicial_triple_point_lower_bound h𝒜 hnp hsimp fun p ↦ by
    have hp := h4 p; omega
  omega

/-- A real projective line arrangement `𝒜 ⊂ ℙ²_ℝ` is free over `ℂ` (under the natural inclusion
`ℝ ⊂ ℂ`) if its complexification `baseChangeArrangement (algebraMap ℝ ℂ) 𝒜` is free. -/
def IsComplexFree (𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))) : Prop :=
  IsFreeLineArrangement (baseChangeArrangement (algebraMap ℝ ℂ) 𝒜)

/-- Definitional expansion of `IsComplexFree`. -/
theorem isComplexFree_def (𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))) :
    IsComplexFree 𝒜 ↔ IsFreeLineArrangement (baseChangeArrangement (algebraMap ℝ ℂ) 𝒜) := Iff.rfl

/-- Characterization of `IsComplexFree`. -/
@[simp, grind =]
theorem isComplexFree_iff (𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))) :
    IsComplexFree 𝒜 ↔ IsFreeLineArrangement (baseChangeArrangement (algebraMap ℝ ℂ) 𝒜) := Iff.rfl

/-- Every real-free line arrangement is complex-free under `ℝ ⊂ ℂ`. -/
theorem isComplexFree_of_isFreeLineArrangement
    {𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (hfree : IsFreeLineArrangement 𝒜) :
    IsComplexFree 𝒜 :=
  Projectivization.isFreeLineArrangement_baseChangeArrangement (algebraMap ℝ ℂ) h𝒜 hfree

/-- **Jacobian-saturation characterization of freeness** (matching Section 2 of the paper): over a
field `K` of characteristic zero, a nonempty projective line arrangement `𝒜` is free if and only if
the Jacobian ideal of its defining polynomial is irrelevant-saturated. -/
theorem isFreeLineArrangement_iff_isIrrelevantSaturated_jacobianIdeal
    {K : Type*} [Field K] [CharZero K] {𝒜 : Finset (Projectivization.Subspace K (Fin 3 → K))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (hne : 𝒜.Nonempty) :
    IsFreeLineArrangement 𝒜 ↔
      MvPolynomial.IsIrrelevantSaturated
        (MvPolynomial.jacobianIdeal
          (HyperplaneArrangement.definingPoly (centralOfLineArrangement 𝒜))) := by
  have hneA : (centralOfLineArrangement 𝒜).Nonempty := by
    rw [← Finset.card_pos, Projectivization.card_centralOfLineArrangement h𝒜]
    exact Finset.card_pos.mpr hne
  rw [Projectivization.isFreeLineArrangement_iff,
    HyperplaneArrangement.isIrrelevantSaturated_jacobianIdeal_iff_isFreeCentral hneA]

/-- Complexified freeness of a nonempty real line arrangement `𝒜` is equivalent to irrelevant
saturation of the Jacobian ideal of its complexified defining polynomial. -/
theorem isComplexFree_iff_isIrrelevantSaturated_jacobianIdeal
    {𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))} (h𝒜 : IsProjectiveLineArrangement 𝒜)
    (hne : 𝒜.Nonempty) :
    IsComplexFree 𝒜 ↔
      MvPolynomial.IsIrrelevantSaturated
        (MvPolynomial.jacobianIdeal
          (HyperplaneArrangement.definingPoly
            (centralOfLineArrangement (baseChangeArrangement (algebraMap ℝ ℂ) 𝒜)))) := by
  have h𝒜C := Projectivization.isProjectiveLineArrangement_baseChangeArrangement (algebraMap ℝ ℂ) h𝒜
  have hneC : (baseChangeArrangement (algebraMap ℝ ℂ) 𝒜).Nonempty := by
    rw [← Finset.card_pos, Projectivization.card_baseChangeArrangement (algebraMap ℝ ℂ) h𝒜]
    exact Finset.card_pos.mpr hne
  exact isFreeLineArrangement_iff_isIrrelevantSaturated_jacobianIdeal h𝒜C hneC

/-- **du Plessis–Wall equality for free line arrangements via `mdr`** (Section 2): for a nonempty
free projective line arrangement `𝒜` over a characteristic-zero field `K`, the minimal Jacobian
syzygy degree `r = mdr(Q(𝒜))` satisfies `2 * r ≤ d - 1` and
`τ(𝒜) = r² - r * (d - 1) + (d - 1)²`. -/
theorem totalTjurinaNumber_eq_mdr_of_isFreeLineArrangement
    {K : Type*} [Field K] [CharZero K] {𝒜 : Finset (Projectivization.Subspace K (Fin 3 → K))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (hne : 𝒜.Nonempty) (hfree : IsFreeLineArrangement 𝒜) :
    let r := MvPolynomial.mdr (HyperplaneArrangement.definingPoly (centralOfLineArrangement 𝒜))
    2 * r ≤ 𝒜.card - 1 ∧
      (totalTjurinaNumber 𝒜 : ℤ) =
        (r : ℤ) ^ 2 - (r : ℤ) * ((𝒜.card : ℤ) - 1) + ((𝒜.card : ℤ) - 1) ^ 2 := by
  have hneA : (centralOfLineArrangement 𝒜).Nonempty := by
    rw [← Finset.card_pos, Projectivization.card_centralOfLineArrangement h𝒜]
    exact Finset.card_pos.mpr hne
  have hfreeA : HyperplaneArrangement.IsFreeCentral (centralOfLineArrangement 𝒜) :=
    (Projectivization.isFreeLineArrangement_iff 𝒜).mp hfree
  obtain ⟨hr2, hexp⟩ := HyperplaneArrangement.exponents_eq_of_isFreeCentral_three hneA hfreeA
  rw [Projectivization.card_centralOfLineArrangement h𝒜] at hr2 hexp
  exact ⟨hr2, Projectivization.totalTjurinaNumber_eq_of_exponents h𝒜 hfree (by omega) hexp⟩

/-- For a nonempty real line arrangement `𝒜` that is complex-free, there exists `r : ℕ` with
`2 * r ≤ d - 1` and `τ(𝒜) = (d - 1) * (d - 1 - r) + r²`. -/
theorem exists_mdr_totalTjurinaNumber_eq_of_isComplexFree
    {𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))} (h𝒜 : IsProjectiveLineArrangement 𝒜)
    (hne : 𝒜.Nonempty) (hfree : IsComplexFree 𝒜) :
    ∃ r : ℕ, 2 * r ≤ 𝒜.card - 1 ∧
      totalTjurinaNumber 𝒜 = (𝒜.card - 1) * (𝒜.card - 1 - r) + r ^ 2 := by
  have h𝒜C := Projectivization.isProjectiveLineArrangement_baseChangeArrangement (algebraMap ℝ ℂ) h𝒜
  have hcardC := Projectivization.card_baseChangeArrangement (algebraMap ℝ ℂ) h𝒜
  have hneC : (baseChangeArrangement (algebraMap ℝ ℂ) 𝒜).Nonempty := by
    rw [← Finset.card_pos, hcardC]; exact Finset.card_pos.mpr hne
  obtain ⟨r, hr2, -, htau⟩ :=
    Projectivization.exists_exponent_totalTjurinaNumber_eq_of_isFreeLineArrangement h𝒜C hneC hfree
  rw [hcardC] at hr2 htau
  rw [Projectivization.totalTjurinaNumber_baseChangeArrangement (algebraMap ℝ ℂ) h𝒜] at htau
  exact ⟨r, hr2, htau⟩

end RealAndFreeBridges

/-! ### 3. Weak combinatorics, `M`-line arrangements, and admissible tables -/

section WeakCombinatoricsAndMLine

variable {K L : Type*} [Field K] [Field L]

/-- The weak-combinatorics vector `W(𝒜) = (d; n₂, n₃, n₄)` of a projective line arrangement `𝒜`. -/
noncomputable def weakCombinatorics (𝒜 : Finset (Projectivization.Subspace K (Fin 3 → K))) :
    ℕ × ℕ × ℕ × ℕ :=
  (𝒜.card, concurrencyCount 𝒜 2, concurrencyCount 𝒜 3, concurrencyCount 𝒜 4)

/-- Definitional expansion of `weakCombinatorics`. -/
theorem weakCombinatorics_def (𝒜 : Finset (Projectivization.Subspace K (Fin 3 → K))) :
    weakCombinatorics 𝒜 =
      (𝒜.card, concurrencyCount 𝒜 2, concurrencyCount 𝒜 3, concurrencyCount 𝒜 4) := by rfl

/-- Field base change preserves `weakCombinatorics`. -/
theorem weakCombinatorics_baseChangeArrangement (σ : K →+* L)
    {𝒜 : Finset (Projectivization.Subspace K (Fin 3 → K))} (h𝒜 : IsProjectiveLineArrangement 𝒜) :
    weakCombinatorics (baseChangeArrangement σ 𝒜) = weakCombinatorics 𝒜 := by
  simp only [weakCombinatorics_def, Projectivization.card_baseChangeArrangement σ h𝒜,
    Projectivization.concurrencyCount_baseChangeArrangement σ h𝒜]

/-- An **`M`-line arrangement** is a projective line arrangement with at most quadruple
intersection points whose total Tjurina number attains `3m² + 1` in odd degree `d = 2m + 1 ≥ 5` or
`3m² - 3m + 3` in even degree `d = 2m ≥ 4`. -/
def IsMLineArrangement (𝒜 : Finset (Projectivization.Subspace K (Fin 3 → K))) : Prop :=
  HasAtMostQuadruplePoints 𝒜 ∧
    ((∃ m : ℕ, 2 ≤ m ∧ 𝒜.card = 2 * m + 1 ∧ totalTjurinaNumber 𝒜 = 3 * m ^ 2 + 1) ∨
     (∃ m : ℕ, 2 ≤ m ∧ 𝒜.card = 2 * m ∧ totalTjurinaNumber 𝒜 = 3 * m ^ 2 - 3 * m + 3))

/-- Definitional expansion of `IsMLineArrangement`. -/
theorem isMLineArrangement_def (𝒜 : Finset (Projectivization.Subspace K (Fin 3 → K))) :
    IsMLineArrangement 𝒜 ↔
      HasAtMostQuadruplePoints 𝒜 ∧
        ((∃ m : ℕ, 2 ≤ m ∧ 𝒜.card = 2 * m + 1 ∧ totalTjurinaNumber 𝒜 = 3 * m ^ 2 + 1) ∨
         (∃ m : ℕ, 2 ≤ m ∧ 𝒜.card = 2 * m ∧ totalTjurinaNumber 𝒜 = 3 * m ^ 2 - 3 * m + 3)) :=
  Iff.rfl

/-- Characterization of `IsMLineArrangement`. -/
@[simp, grind =]
theorem isMLineArrangement_iff (𝒜 : Finset (Projectivization.Subspace K (Fin 3 → K))) :
    IsMLineArrangement 𝒜 ↔
      HasAtMostQuadruplePoints 𝒜 ∧
        ((∃ m : ℕ, 2 ≤ m ∧ 𝒜.card = 2 * m + 1 ∧ totalTjurinaNumber 𝒜 = 3 * m ^ 2 + 1) ∨
         (∃ m : ℕ, 2 ≤ m ∧ 𝒜.card = 2 * m ∧ totalTjurinaNumber 𝒜 = 3 * m ^ 2 - 3 * m + 3)) :=
  Iff.rfl

/-- Odd-degree characterization of `M`-line arrangements (`d = 2m + 1 ≥ 5`):
`n₂ + 4n₃ + 9n₄ = 3m² + 1`. -/
theorem isMLineArrangement_odd_iff {𝒜 : Finset (Projectivization.Subspace K (Fin 3 → K))} {m : ℕ}
    (hm : 2 ≤ m) (hd : 𝒜.card = 2 * m + 1) :
    IsMLineArrangement 𝒜 ↔
      HasAtMostQuadruplePoints 𝒜 ∧
        concurrencyCount 𝒜 2 + 4 * concurrencyCount 𝒜 3 + 9 * concurrencyCount 𝒜 4 =
          3 * m ^ 2 + 1 := by
  constructor
  · rintro ⟨h4, ⟨m', -, hd', htau⟩ | ⟨m', -, hd', -⟩⟩
    · have hmm' : m' = m := by omega
      subst hmm'
      exact ⟨h4, by rwa [← totalTjurinaNumber_of_hasAtMostQuadruplePoints h4]⟩
    · omega
  · rintro ⟨h4, heq⟩
    exact ⟨h4, Or.inl ⟨m, hm, hd, by rwa [totalTjurinaNumber_of_hasAtMostQuadruplePoints h4]⟩⟩

/-- Even-degree characterization of `M`-line arrangements (`d = 2m ≥ 4`):
`n₂ + 4n₃ + 9n₄ = 3m² - 3m + 3`. -/
theorem isMLineArrangement_even_iff {𝒜 : Finset (Projectivization.Subspace K (Fin 3 → K))} {m : ℕ}
    (hm : 2 ≤ m) (hd : 𝒜.card = 2 * m) :
    IsMLineArrangement 𝒜 ↔
      HasAtMostQuadruplePoints 𝒜 ∧
        concurrencyCount 𝒜 2 + 4 * concurrencyCount 𝒜 3 + 9 * concurrencyCount 𝒜 4 =
          3 * m ^ 2 - 3 * m + 3 := by
  constructor
  · rintro ⟨h4, ⟨m', -, hd', -⟩ | ⟨m', -, hd', htau⟩⟩
    · omega
    · have hmm' : m' = m := by omega
      subst hmm'
      exact ⟨h4, by rwa [← totalTjurinaNumber_of_hasAtMostQuadruplePoints h4]⟩
  · rintro ⟨h4, heq⟩
    exact ⟨h4, Or.inr ⟨m, hm, hd, by rwa [totalTjurinaNumber_of_hasAtMostQuadruplePoints h4]⟩⟩

/-- Field base change preserves `IsMLineArrangement`. -/
theorem isMLineArrangement_baseChangeArrangement (σ : K →+* L)
    {𝒜 : Finset (Projectivization.Subspace K (Fin 3 → K))} (h𝒜 : IsProjectiveLineArrangement 𝒜) :
    IsMLineArrangement (baseChangeArrangement σ 𝒜) ↔ IsMLineArrangement 𝒜 := by
  simp only [isMLineArrangement_iff, hasAtMostQuadruplePoints_baseChangeArrangement σ h𝒜,
    Projectivization.card_baseChangeArrangement σ h𝒜,
    Projectivization.totalTjurinaNumber_baseChangeArrangement σ h𝒜]

/-- The explicit `53`-element table of admissible weak combinatorics `(d, n₂, n₃, n₄)` for
non-trivial free real line arrangements with at most quadruple intersection points. -/
def admissibleFreeRealWeakCombinatorics : Finset (ℕ × ℕ × ℕ × ℕ) :=
  { (3, 3, 0, 0),
    (4, 3, 1, 0),
    (5, 4, 0, 1), (5, 4, 2, 0),
    (6, 3, 4, 0), (6, 6, 1, 1),
    (7, 3, 6, 0), (7, 6, 1, 2), (7, 6, 3, 1), (7, 9, 0, 2),
    (8, 4, 6, 1), (8, 7, 1, 3), (8, 7, 3, 2), (8, 10, 0, 3),
    (9, 6, 4, 3), (9, 6, 6, 2), (9, 9, 1, 4), (9, 9, 3, 3), (9, 12, 0, 4),
    (10, 6, 7, 3), (10, 9, 0, 6), (10, 9, 2, 5), (10, 9, 4, 4), (10, 12, 1, 5),
    (11, 7, 8, 4), (11, 10, 1, 7), (11, 10, 3, 6), (11, 10, 5, 5), (11, 13, 0, 7), (11, 13, 2, 6),
    (12, 9, 7, 6), (12, 12, 0, 9), (12, 12, 2, 8), (12, 12, 4, 7), (12, 15, 1, 8),
    (13, 12, 4, 9), (13, 12, 6, 8), (13, 15, 1, 10), (13, 15, 3, 9), (13, 18, 0, 10),
    (14, 13, 6, 10), (14, 16, 1, 12), (14, 16, 3, 11), (14, 19, 0, 12),
    (15, 15, 6, 12), (15, 18, 1, 14), (15, 18, 3, 13), (15, 21, 0, 14),
    (16, 18, 4, 15), (16, 21, 1, 16),
    (17, 22, 0, 19), (17, 22, 2, 18),
    (18, 24, 1, 21) }

/-- Definitional expansion of `admissibleFreeRealWeakCombinatorics`. -/
theorem admissibleFreeRealWeakCombinatorics_def :
    admissibleFreeRealWeakCombinatorics =
      { (3, 3, 0, 0),
        (4, 3, 1, 0),
        (5, 4, 0, 1), (5, 4, 2, 0),
        (6, 3, 4, 0), (6, 6, 1, 1),
        (7, 3, 6, 0), (7, 6, 1, 2), (7, 6, 3, 1), (7, 9, 0, 2),
        (8, 4, 6, 1), (8, 7, 1, 3), (8, 7, 3, 2), (8, 10, 0, 3),
        (9, 6, 4, 3), (9, 6, 6, 2), (9, 9, 1, 4), (9, 9, 3, 3), (9, 12, 0, 4),
        (10, 6, 7, 3), (10, 9, 0, 6), (10, 9, 2, 5), (10, 9, 4, 4), (10, 12, 1, 5),
        (11, 7, 8, 4), (11, 10, 1, 7), (11, 10, 3, 6), (11, 10, 5, 5), (11, 13, 0, 7),
        (11, 13, 2, 6),
        (12, 9, 7, 6), (12, 12, 0, 9), (12, 12, 2, 8), (12, 12, 4, 7), (12, 15, 1, 8),
        (13, 12, 4, 9), (13, 12, 6, 8), (13, 15, 1, 10), (13, 15, 3, 9), (13, 18, 0, 10),
        (14, 13, 6, 10), (14, 16, 1, 12), (14, 16, 3, 11), (14, 19, 0, 12),
        (15, 15, 6, 12), (15, 18, 1, 14), (15, 18, 3, 13), (15, 21, 0, 14),
        (16, 18, 4, 15), (16, 21, 1, 16),
        (17, 22, 0, 19), (17, 22, 2, 18),
        (18, 24, 1, 21) } := by rfl

/-- The table `admissibleFreeRealWeakCombinatorics` contains exactly `53` weak-combinatorics tuples.
-/
theorem card_admissibleFreeRealWeakCombinatorics :
    admissibleFreeRealWeakCombinatorics.card = 53 := by decide

/-- Every entry in `admissibleFreeRealWeakCombinatorics` has degree `d ≤ 18`. -/
theorem degree_le_eighteen_of_mem_admissibleFreeReal {w : ℕ × ℕ × ℕ × ℕ}
    (hw : w ∈ admissibleFreeRealWeakCombinatorics) : w.1 ≤ 18 := by
  revert w; decide

/-- The `12` admissible weak-combinatorics tuples for non-trivial real `M`-line arrangements. -/
def admissibleMLineWeakCombinatorics : Finset (ℕ × ℕ × ℕ × ℕ) :=
  { (5, 4, 0, 1), (7, 6, 1, 2), (9, 6, 4, 3), (9, 9, 1, 4),
    (10, 9, 0, 6), (11, 10, 3, 6), (11, 13, 0, 7), (12, 12, 0, 9),
    (13, 12, 4, 9), (13, 15, 1, 10), (15, 18, 1, 14), (17, 22, 0, 19) }

/-- Definitional expansion of `admissibleMLineWeakCombinatorics`. -/
theorem admissibleMLineWeakCombinatorics_def :
    admissibleMLineWeakCombinatorics =
      { (5, 4, 0, 1), (7, 6, 1, 2), (9, 6, 4, 3), (9, 9, 1, 4),
        (10, 9, 0, 6), (11, 10, 3, 6), (11, 13, 0, 7), (12, 12, 0, 9),
        (13, 12, 4, 9), (13, 15, 1, 10), (15, 18, 1, 14), (17, 22, 0, 19) } := by rfl

/-- The `9` weak-combinatorics tuples that cannot be realized geometrically over `ℝ`. -/
def nonRealizableMLineWeakCombinatorics : Finset (ℕ × ℕ × ℕ × ℕ) :=
  { (7, 6, 1, 2), (9, 9, 1, 4), (10, 9, 0, 6), (11, 10, 3, 6),
    (11, 13, 0, 7), (12, 12, 0, 9), (13, 15, 1, 10), (15, 18, 1, 14),
    (17, 22, 0, 19) }

/-- Definitional expansion of `nonRealizableMLineWeakCombinatorics`. -/
theorem nonRealizableMLineWeakCombinatorics_def :
    nonRealizableMLineWeakCombinatorics =
      { (7, 6, 1, 2), (9, 9, 1, 4), (10, 9, 0, 6), (11, 10, 3, 6),
        (11, 13, 0, 7), (12, 12, 0, 9), (13, 15, 1, 10), (15, 18, 1, 14),
        (17, 22, 0, 19) } := by rfl

/-- The `3` realizable weak-combinatorics tuples for non-trivial real `M`-line arrangements. -/
def realizableMLineWeakCombinatorics : Finset (ℕ × ℕ × ℕ × ℕ) :=
  { (5, 4, 0, 1), (9, 6, 4, 3), (13, 12, 4, 9) }

/-- Definitional expansion of `realizableMLineWeakCombinatorics`. -/
theorem realizableMLineWeakCombinatorics_def :
    realizableMLineWeakCombinatorics = { (5, 4, 0, 1), (9, 6, 4, 3), (13, 12, 4, 9) } := by rfl

/-- Partition of the `12` admissible `M`-line weak combinatorics into the `3` realizable and `9`
non-realizable cases. -/
theorem admissibleMLineWeakCombinatorics_eq_union :
    admissibleMLineWeakCombinatorics =
      realizableMLineWeakCombinatorics ∪ nonRealizableMLineWeakCombinatorics := by decide

end WeakCombinatoricsAndMLine

end Papers.arxiv_2504_05872
