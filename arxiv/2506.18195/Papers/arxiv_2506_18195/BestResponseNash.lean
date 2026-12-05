module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Como, Fabio Fagnani, and Anton
   Proskurnikov, "Wisdom of Crowds Through Myopic Self-Confidence Adaptation", arXiv:2506.18195
   (2025-06-22, centrality-game-main.tex), https://arxiv.org/abs/2506.18195.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2506_18195.ParetoFrontier

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Best-Response Correspondences and Pure-Strategy Nash Equilibria

Formalization of Section 4 of Como, Fagnani, and Proskurnikov, *Wisdom of Crowds Through Myopic
Self-Confidence Adaptation* (`arXiv:2506.18195`, `centrality-game-main.tex`):

* `Papers.arxiv_2506_18195.otherAggSum`, `Papers.arxiv_2506_18195.otherAggSqSum`,
  `Papers.arxiv_2506_18195.interiorBestResponse`, `Papers.arxiv_2506_18195.yToZ`,
  `Papers.arxiv_2506_18195.zToY`, `Papers.arxiv_2506_18195.commonCostY`,
  `Papers.arxiv_2506_18195.hasDerivAt_commonCostY_update`:
  aggregated best-response quantities `A_i(z_{-i})`, `B_i(z_{-i})`, the change of variables
  `y_i = (1 - z_i)⁻¹`, and the partial derivative formula `\eqref{eq.partial}`.
* `Papers.arxiv_2506_18195.tendsto_limitMatrix_update_one`,
  `Papers.arxiv_2506_18195.bestResponseSet_eq_singleton_of_otherStubbornSet_eq_empty`:
  unique interior best response when `S(z_{-i}) = ∅` (Proposition 3).
* `Papers.arxiv_2506_18195.estVariance_update_eqOn_Ico`,
  `Papers.arxiv_2506_18195.bestResponseSet_cases_of_otherStubbornSet_nonempty`,
  `Papers.arxiv_2506_18195.bestResponseSet_cases_of_le_of_otherStubbornSet_nonempty`,
  `Papers.arxiv_2506_18195.bestResponseSet_eq_Ico_of_lt_of_otherStubbornSet_nonempty`:
  best-response dichotomy when `S(z_{-i}) ≠ ∅` (Proposition 4).
* `Papers.arxiv_2506_18195.one_mem_bestResponseSet_tfae`:
  reachability equivalence for `1 ∈ B_i(z_{-i})` (Proposition 5).
* `Papers.arxiv_2506_18195.nashEqSet_inter_interiorCube_eq_paretoSet`:
  interior Nash equilibria coincide with `Z*` and are strict (Theorem 1).
* `Papers.arxiv_2506_18195.boundary_nashEq_props`:
  necessary conditions for boundary Nash equilibria (Theorem 2).
* `Papers.arxiv_2506_18195.strictNashEqSet_eq_paretoSet`,
  `Papers.arxiv_2506_18195.stubbornSet_ncard_eq_two_of_isSymmetric`,
  `Papers.arxiv_2506_18195.mem_nashEqSet_sdiff_strict_of_ncard_eq_two`:
  uniqueness under distinct variances (Corollary 1), the undirected
  2-stubborn-agent corollary (Corollary 2), and a sufficient condition
  for non-strict boundary equilibria (Proposition 6).

## Source correspondence

* Section 4.1 (`\label{sec:main}`, lines 431–558):
  `otherAggSum` / `otherAggSqSum` (`\eqref{eq.aux1}`), `zToY` (`\eqref{change}`),
  `hasDerivAt_commonCostY_update` (`\eqref{eq.partial}`),
  `bestResponseSet_eq_singleton_of_otherStubbornSet_eq_empty`,
  `bestResponseSet_cases_of_otherStubbornSet_nonempty`,
  `one_mem_bestResponseSet_tfae`.
* Section 4.2 (`\label{sec:main}`, lines 561–744):
  `nashEqSet_inter_interiorCube_eq_paretoSet`,
  `boundary_nashEq_props`,
  `strictNashEqSet_eq_paretoSet`,
  `stubbornSet_ncard_eq_two_of_isSymmetric`,
  `mem_nashEqSet_sdiff_strict_of_ncard_eq_two`.

## Formalization Notes

* Line 495 (`\label{prop:brm}` proof) prints `y_i^* = min {1, ...}` instead of `max {1, ...}`.
* Line 539 assumes `σ_j^2 ≤ σ_i^2` for all `j ∈ V`, whereas
  Theorem 2 applies Proposition 5 to `i ∈ argmax_{ℓ ∈ S(z)} σ_ℓ^2`,
  which only guarantees `σ_j^2 ≤ σ_i^2` for `j ∈ S(z_{-i})`. `one_mem_bestResponseSet_tfae`
  weakens the hypothesis to `∀ j ∈ otherStubbornSet z i, σSq j ≤ σSq i` (and
  `one_mem_bestResponseSet_tfae_of_minimal_wisdom` records the global-maximum form).
-/

@[expose] public section

open Filter Matrix Relation
open scoped BigOperators Topology

namespace Papers.arxiv_2506_18195

/-! ### 1. Aggregated sums, bar-variable transformation, and partial derivative
(`\eqref{eq.partial}`) -/

section AggregatedAndDeriv

variable {V : Type*}

/-- Aggregated sum `A_i(z_{-i}) = ∑_{j ≠ i} π_j / (1 - z_j)` (`\eqref{eq.aux1}`). -/
noncomputable def otherAggSum [Fintype V] [DecidableEq V] [Nonempty V]
    (P : Matrix V V ℝ) (z : V → ℝ) (i : V) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, centralityVec P j / (1 - z j)

theorem otherAggSum_def [Fintype V] [DecidableEq V] [Nonempty V]
    (P : Matrix V V ℝ) (z : V → ℝ) (i : V) :
    otherAggSum P z i = ∑ j ∈ Finset.univ.erase i, centralityVec P j / (1 - z j) := rfl

/-- Aggregated quadratic sum `B_i(z_{-i}) = ∑_{j ≠ i} π_j^2 σ_j^2 / (1 - z_j)^2`
(`\eqref{eq.aux1}`). -/
noncomputable def otherAggSqSum [Fintype V] [DecidableEq V] [Nonempty V]
    (P : Matrix V V ℝ) (σSq : V → ℝ) (z : V → ℝ) (i : V) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, (centralityVec P j) ^ 2 * σSq j / (1 - z j) ^ 2

theorem otherAggSqSum_def [Fintype V] [DecidableEq V] [Nonempty V]
    (P : Matrix V V ℝ) (σSq : V → ℝ) (z : V → ℝ) (i : V) :
    otherAggSqSum P σSq z i =
      ∑ j ∈ Finset.univ.erase i, (centralityVec P j) ^ 2 * σSq j / (1 - z j) ^ 2 := rfl

/-- Best-response formula `[1 - A_i(z_{-i}) π_i σ_i^2 / B_i(z_{-i})]_+` when `S(z_{-i}) = ∅`
(`\eqref{eq.brm}`). -/
noncomputable def interiorBestResponse [Fintype V] [DecidableEq V] [Nonempty V]
    (P : Matrix V V ℝ) (σSq : V → ℝ) (z : V → ℝ) (i : V) : ℝ :=
  max 0 (1 - otherAggSum P z i * centralityVec P i * σSq i / otherAggSqSum P σSq z i)

theorem interiorBestResponse_def [Fintype V] [DecidableEq V] [Nonempty V]
    (P : Matrix V V ℝ) (σSq : V → ℝ) (z : V → ℝ) (i : V) :
    interiorBestResponse P σSq z i =
      max 0 (1 - otherAggSum P z i * centralityVec P i * σSq i / otherAggSqSum P σSq z i) := rfl

@[simp] theorem otherAggSum_update_self [Fintype V] [DecidableEq V] [Nonempty V]
    (P : Matrix V V ℝ) (z : V → ℝ) (i : V) (a : ℝ) :
    otherAggSum P (Function.update z i a) i = otherAggSum P z i := by
  rw [otherAggSum_def, otherAggSum_def]
  exact Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]

@[simp] theorem otherAggSqSum_update_self [Fintype V] [DecidableEq V] [Nonempty V]
    (P : Matrix V V ℝ) (σSq : V → ℝ) (z : V → ℝ) (i : V) (a : ℝ) :
    otherAggSqSum P σSq (Function.update z i a) i = otherAggSqSum P σSq z i := by
  rw [otherAggSqSum_def, otherAggSqSum_def]
  exact Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]

@[simp] theorem interiorBestResponse_update_self [Fintype V] [DecidableEq V] [Nonempty V]
    (P : Matrix V V ℝ) (σSq : V → ℝ) (z : V → ℝ) (i : V) (a : ℝ) :
    interiorBestResponse P σSq (Function.update z i a) i = interiorBestResponse P σSq z i := by
  simp [interiorBestResponse_def]

theorem otherAggSum_eq_of_eq_on_ne [Fintype V] [DecidableEq V] [Nonempty V]
    (P : Matrix V V ℝ) {z₁ z₂ : V → ℝ} {i : V} (h : ∀ j, j ≠ i → z₁ j = z₂ j) :
    otherAggSum P z₁ i = otherAggSum P z₂ i := by
  rw [otherAggSum_def, otherAggSum_def]
  exact Finset.sum_congr rfl fun j hj ↦ by rw [h j (Finset.mem_erase.mp hj).1]

theorem otherAggSqSum_eq_of_eq_on_ne [Fintype V] [DecidableEq V] [Nonempty V]
    (P : Matrix V V ℝ) (σSq : V → ℝ) {z₁ z₂ : V → ℝ} {i : V} (h : ∀ j, j ≠ i → z₁ j = z₂ j) :
    otherAggSqSum P σSq z₁ i = otherAggSqSum P σSq z₂ i := by
  rw [otherAggSqSum_def, otherAggSqSum_def]
  exact Finset.sum_congr rfl fun j hj ↦ by rw [h j (Finset.mem_erase.mp hj).1]

theorem interiorBestResponse_eq_of_eq_on_ne [Fintype V] [DecidableEq V] [Nonempty V]
    (P : Matrix V V ℝ) (σSq : V → ℝ) {z₁ z₂ : V → ℝ} {i : V} (h : ∀ j, j ≠ i → z₁ j = z₂ j) :
    interiorBestResponse P σSq z₁ i = interiorBestResponse P σSq z₂ i := by
  simp only [interiorBestResponse_def, otherAggSum_eq_of_eq_on_ne P h,
    otherAggSqSum_eq_of_eq_on_ne P σSq h]

/-- Change of variables `y_i = (1 - z_i)⁻¹` (`\eqref{change}`). -/
noncomputable def zToY (z : V → ℝ) (i : V) : ℝ := (1 - z i)⁻¹

theorem zToY_def (z : V → ℝ) (i : V) : zToY z i = (1 - z i)⁻¹ := rfl

/-- Inverse change of variables `z_i = 1 - y_i⁻¹`. -/
noncomputable def yToZ (y : V → ℝ) (i : V) : ℝ := 1 - (y i)⁻¹

theorem yToZ_def (y : V → ℝ) (i : V) : yToZ y i = 1 - (y i)⁻¹ := rfl

/-- Common interior cost `\bar V(y)` in the transformed variables `y_i = (1 - z_i)⁻¹`. -/
noncomputable def commonCostY [Fintype V] [DecidableEq V] [Nonempty V]
    (P : Matrix V V ℝ) (σSq : V → ℝ) (y : V → ℝ) : ℝ :=
  ((∑ j : V, centralityVec P j * y j) ^ 2)⁻¹ * ∑ j : V, (centralityVec P j) ^ 2 * σSq j * (y j) ^ 2

theorem commonCostY_def [Fintype V] [DecidableEq V] [Nonempty V]
    (P : Matrix V V ℝ) (σSq : V → ℝ) (y : V → ℝ) :
    commonCostY P σSq y =
      ((∑ j : V, centralityVec P j * y j) ^ 2)⁻¹ *
        ∑ j : V, (centralityVec P j) ^ 2 * σSq j * (y j) ^ 2 := rfl

/-- Aggregated sum `\bar A_i(y_{-i}) = ∑_{j ≠ i} π_j y_j`. -/
noncomputable def otherAggSumY [Fintype V] [DecidableEq V] [Nonempty V]
    (P : Matrix V V ℝ) (y : V → ℝ) (i : V) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, centralityVec P j * y j

theorem otherAggSumY_def [Fintype V] [DecidableEq V] [Nonempty V]
    (P : Matrix V V ℝ) (y : V → ℝ) (i : V) :
    otherAggSumY P y i = ∑ j ∈ Finset.univ.erase i, centralityVec P j * y j := rfl

/-- Aggregated quadratic sum `\bar B_i(y_{-i}) = ∑_{j ≠ i} π_j^2 σ_j^2 y_j^2`. -/
noncomputable def otherAggSqSumY [Fintype V] [DecidableEq V] [Nonempty V]
    (P : Matrix V V ℝ) (σSq : V → ℝ) (y : V → ℝ) (i : V) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, (centralityVec P j) ^ 2 * σSq j * (y j) ^ 2

theorem otherAggSqSumY_def [Fintype V] [DecidableEq V] [Nonempty V]
    (P : Matrix V V ℝ) (σSq : V → ℝ) (y : V → ℝ) (i : V) :
    otherAggSqSumY P σSq y i =
      ∑ j ∈ Finset.univ.erase i, (centralityVec P j) ^ 2 * σSq j * (y j) ^ 2 := rfl

theorem commonCost_eq_commonCostY [Fintype V] [DecidableEq V] [Nonempty V]
    (P : Matrix V V ℝ) (σSq : V → ℝ) (z : V → ℝ) :
    commonCost P σSq z = commonCostY P σSq (zToY z) := by
  rw [commonCost_def, commonCostY_def]
  simp only [gammaScale_def, zToY_def, div_eq_mul_inv, inv_pow]

theorem otherAggSum_eq_otherAggSumY [Fintype V] [DecidableEq V] [Nonempty V]
    (P : Matrix V V ℝ) (z : V → ℝ) (i : V) :
    otherAggSum P z i = otherAggSumY P (zToY z) i := by
  simp only [otherAggSum_def, otherAggSumY_def, zToY_def, div_eq_mul_inv]

theorem otherAggSqSum_eq_otherAggSqSumY [Fintype V] [DecidableEq V] [Nonempty V]
    (P : Matrix V V ℝ) (σSq : V → ℝ) (z : V → ℝ) (i : V) :
    otherAggSqSum P σSq z i = otherAggSqSumY P σSq (zToY z) i := by
  simp only [otherAggSqSum_def, otherAggSqSumY_def, zToY_def, div_eq_mul_inv, inv_pow]

theorem commonCostY_update_eq [Fintype V] [DecidableEq V] [Nonempty V]
    (P : Matrix V V ℝ) (σSq : V → ℝ) (y : V → ℝ) (i : V) (t : ℝ) :
    commonCostY P σSq (Function.update y i t) =
      ((centralityVec P i) ^ 2 * σSq i * t ^ 2 + otherAggSqSumY P σSq y i) /
        (centralityVec P i * t + otherAggSumY P y i) ^ 2 := by
  rw [commonCostY_def, otherAggSumY_def, otherAggSqSumY_def]
  have h1 : ∑ j : V, centralityVec P j * Function.update y i t j =
      centralityVec P i * t + ∑ j ∈ Finset.univ.erase i, centralityVec P j * y j := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have h2 : ∑ j : V, (centralityVec P j) ^ 2 * σSq j * (Function.update y i t j) ^ 2 =
      (centralityVec P i) ^ 2 * σSq i * t ^ 2 +
        ∑ j ∈ Finset.univ.erase i, (centralityVec P j) ^ 2 * σSq j * (y j) ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [h1, h2, div_eq_mul_inv, mul_comm]

/-- Partial derivative formula (`\eqref{eq.partial}`) for `\bar V(y)` with respect to `y_i`. -/
theorem hasDerivAt_commonCostY_update [Fintype V] [DecidableEq V] [Nonempty V]
    (P : Matrix V V ℝ) (σSq : V → ℝ) (y : V → ℝ) (i : V) {t : ℝ}
    (hden : centralityVec P i * t + otherAggSumY P y i ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ commonCostY P σSq (Function.update y i s))
      (2 * centralityVec P i *
        (otherAggSumY P y i * centralityVec P i * σSq i * t - otherAggSqSumY P σSq y i) /
          (centralityVec P i * t + otherAggSumY P y i) ^ 3) t := by
  let c := centralityVec P i
  let s := σSq i
  let A := otherAggSumY P y i
  let B := otherAggSqSumY P σSq y i
  have hnum : HasDerivAt (fun x : ℝ ↦ c ^ 2 * s * x ^ 2 + B) (2 * c ^ 2 * s * t) t := by
    convert ((hasDerivAt_pow 2 t).const_mul (c ^ 2 * s)).add_const B using 1
    simp [Nat.cast_ofNat]
    ring
  have hlin : HasDerivAt (fun x : ℝ ↦ c * x + A) c t := by
    simpa [mul_one] using ((hasDerivAt_id t).const_mul c).add_const A
  have hden_d : HasDerivAt (fun x : ℝ ↦ (c * x + A) ^ 2) (2 * (c * t + A) * c) t := by
    convert hlin.pow 2 using 1
    simp [Nat.cast_ofNat]
  have hdiv := hnum.fun_div hden_d (pow_ne_zero 2 hden)
  have hval : (2 * c ^ 2 * s * t * (c * t + A) ^ 2 -
      (c ^ 2 * s * t ^ 2 + B) * (2 * (c * t + A) * c)) / ((c * t + A) ^ 2) ^ 2 =
      2 * c * (A * c * s * t - B) / (c * t + A) ^ 3 := by
    field_simp [hden]
    ring
  rw [hval] at hdiv
  refine hdiv.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)
  exact commonCostY_update_eq P σSq y i x

end AggregatedAndDeriv

/-! ### 2. Best-response correspondences -/

section BestResponseCharacterization

variable {V : Type*}

private lemma update_mem_selfConfCube [DecidableEq V] {z : V → ℝ} (hz : z ∈ selfConfCube V)
    (i : V) {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) : Function.update z i a ∈ selfConfCube V :=
  mem_selfConfCube_iff.mpr fun j ↦ by
    by_cases hj : j = i
    · subst hj; simpa using ha
    · rw [Function.update_of_ne hj]; exact mem_selfConfCube_iff.mp hz j

private lemma stubbornSet_update_of_lt_one [DecidableEq V] (z : V → ℝ) (i : V) {a : ℝ}
    (ha : a < 1) : stubbornSet (Function.update z i a) = otherStubbornSet z i := by
  ext j
  rw [mem_stubbornSet_iff, mem_otherStubbornSet_iff]
  by_cases hj : j = i
  · subst hj; simp [ha.ne]
  · simp [hj]

private lemma update_mem_interiorCube_of_other_empty [DecidableEq V] {z : V → ℝ}
    (hz : z ∈ selfConfCube V) {i : V} (hSe : otherStubbornSet z i = ∅) {a : ℝ}
    (ha : a ∈ Set.Ico (0 : ℝ) 1) : Function.update z i a ∈ interiorCube V :=
  mem_interiorCube_iff.mpr fun j ↦ by
    by_cases hj : j = i
    · subst hj; simpa using ha
    · have hj_ne : z j ≠ 1 := fun h1 ↦ (Set.eq_empty_iff_forall_notMem.mp hSe j) ⟨hj, h1⟩
      simp only [Function.update_of_ne hj]
      exact ⟨(mem_selfConfCube_iff.mp hz j).1,
        lt_of_le_of_ne (mem_selfConfCube_iff.mp hz j).2 hj_ne⟩

section BrmLemmas

variable [Fintype V] [DecidableEq V] [Nontrivial V] {P : Matrix V V ℝ}
  (hSto : P ∈ Matrix.rowStochastic ℝ V) (hIrr : P.IsIrreducible)
  {σSq : V → ℝ} (hσ : ∀ j, 0 < σSq j)

include hSto hIrr

theorem otherAggSum_pos {z : V → ℝ} (hz : z ∈ selfConfCube V) {i : V}
    (hSe : otherStubbornSet z i = ∅) : 0 < otherAggSum P z i := by
  obtain ⟨k, hki⟩ := exists_ne i
  have hk_ne : z k ≠ 1 := fun h1 ↦ (Set.eq_empty_iff_forall_notMem.mp hSe k) ⟨hki, h1⟩
  have hlt : z k < 1 := lt_of_le_of_ne (mem_selfConfCube_iff.mp hz k).2 hk_ne
  rw [otherAggSum_def]
  refine Finset.sum_pos' (fun j hj ↦ ?_) ⟨k, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩, ?_⟩
  · have hj_ne : z j ≠ 1 := fun h1 ↦
      (Set.eq_empty_iff_forall_notMem.mp hSe j) ⟨(Finset.mem_erase.mp hj).1, h1⟩
    have hj_lt : z j < 1 := lt_of_le_of_ne (mem_selfConfCube_iff.mp hz j).2 hj_ne
    exact div_nonneg (centralityVec_pos hSto hIrr j).le (sub_pos.mpr hj_lt).le
  · exact div_pos (centralityVec_pos hSto hIrr k) (sub_pos.mpr hlt)

include hσ

theorem otherAggSqSum_pos {z : V → ℝ} (hz : z ∈ selfConfCube V) {i : V}
    (hSe : otherStubbornSet z i = ∅) : 0 < otherAggSqSum P σSq z i := by
  obtain ⟨k, hki⟩ := exists_ne i
  have hk_ne : z k ≠ 1 := fun h1 ↦ (Set.eq_empty_iff_forall_notMem.mp hSe k) ⟨hki, h1⟩
  have hlt : z k < 1 := lt_of_le_of_ne (mem_selfConfCube_iff.mp hz k).2 hk_ne
  rw [otherAggSqSum_def]
  refine Finset.sum_pos' (fun j hj ↦ ?_) ⟨k, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩, ?_⟩
  · exact div_nonneg (mul_nonneg (sq_nonneg _) (hσ j).le) (sq_nonneg _)
  · exact div_pos (mul_pos (sq_pos_of_ne_zero (centralityVec_pos hSto hIrr k).ne') (hσ k))
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hlt.ne'))

theorem interiorBestResponse_mem_Ico {z : V → ℝ} (hz : z ∈ selfConfCube V) {i : V}
    (hSe : otherStubbornSet z i = ∅) : interiorBestResponse P σSq z i ∈ Set.Ico (0 : ℝ) 1 := by
  rw [interiorBestResponse_def, Set.mem_Ico]
  have hA := otherAggSum_pos hSto hIrr hz hSe
  have hB := otherAggSqSum_pos hSto hIrr hσ hz hSe
  have hfrac : 0 < otherAggSum P z i * centralityVec P i * σSq i / otherAggSqSum P σSq z i :=
    div_pos (mul_pos (mul_pos hA (centralityVec_pos hSto hIrr i)) (hσ i)) hB
  exact ⟨le_max_left _ _, max_lt zero_lt_one (by linarith)⟩

end BrmLemmas

/-- Continuity of `a ↦ H(a, z_{-i})` as `a ↑ 1` when `S(z_{-i}) = ∅` (used in Proposition 3,
line 503). -/
theorem tendsto_limitMatrix_update_one [Fintype V] [DecidableEq V] [Nontrivial V]
    {P : Matrix V V ℝ} (hSto : P ∈ Matrix.rowStochastic ℝ V) (hIrr : P.IsIrreducible)
    (hAp : P.IsAperiodic) {z : V → ℝ} (hz : z ∈ selfConfCube V) {i : V}
    (hSe : otherStubbornSet z i = ∅) :
    Tendsto (fun a : ℝ ↦ limitMatrix P (Function.update z i a)) (𝓝[<] 1)
      (𝓝 (limitMatrix P (Function.update z i 1))) := by
  have h1cube : Function.update z i 1 ∈ selfConfCube V :=
    update_mem_selfConfCube hz i ⟨zero_le_one, le_rfl⟩
  have h1stub : stubbornSet (Function.update z i 1) = {i} := by
    ext j
    rw [mem_stubbornSet_iff, Set.mem_singleton_iff]
    by_cases hj : j = i
    · subst hj; simp
    · simp only [hj, iff_false]
      intro h1
      rw [Function.update_of_ne hj] at h1
      exact (Set.eq_empty_iff_forall_notMem.mp hSe j) ⟨hj, h1⟩
  rw [limitMatrix_eq_singleton_stubborn hSto hIrr hAp h1cube h1stub]
  refine tendsto_pi_nhds.mpr fun r ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  have hev : ∀ᶠ a in 𝓝[<] (1 : ℝ),
      limitMatrix P (Function.update z i a) r j = socialPowerVec P (Function.update z i a) j := by
    filter_upwards [Ico_mem_nhdsLT (zero_lt_one' ℝ)] with a ha
    have hz_a := update_mem_interiorCube_of_other_empty hz hSe ha
    have hSa := (mem_interiorCube_iff_selfConf_and_stubbornSet_empty.mp hz_a).2
    rw [limitMatrix_eq_vecMulVec_of_stubbornSet_eq_empty P hSa]
    simp [Matrix.vecMulVec_apply]
  refine Tendsto.congr' (EventuallyEq.symm hev) ?_
  have hπi : centralityVec P i ≠ 0 := (centralityVec_pos hSto hIrr i).ne'
  let A := otherAggSum P z i
  have hγ_eq : ∀ a : ℝ, gammaScale P (Function.update z i a) =
      centralityVec P i / (1 - a) + A := fun a ↦ by
    rw [gammaScale_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      Function.update_self]
    congr 1
    dsimp only [A]
    rw [otherAggSum_def]
    exact Finset.sum_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
  have hev_sp : ∀ᶠ a in 𝓝[<] (1 : ℝ),
      socialPowerVec P (Function.update z i a) j =
        (if j = i then centralityVec P i else (1 - a) * (centralityVec P j / (1 - z j))) /
          (centralityVec P i + (1 - a) * A) := by
    filter_upwards [Ico_mem_nhdsLT (zero_lt_one' ℝ)] with a ha
    have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr ha.2.ne'
    rw [socialPowerVec_def, hγ_eq a]
    by_cases hji : j = i
    · subst hji; simp only [Function.update_self, ↓reduceIte]; field_simp [h1a]
    · simp only [hji, Function.update_of_ne hji, ↓reduceIte]; field_simp [h1a]
  refine Tendsto.congr' (EventuallyEq.symm hev_sp) ?_
  have hcont_den : Tendsto (fun a : ℝ ↦ centralityVec P i + (1 - a) * A) (𝓝[<] 1)
      (𝓝 (centralityVec P i)) := by
    have hlim : Tendsto (fun a : ℝ ↦ centralityVec P i + (1 - a) * A) (𝓝 1)
        (𝓝 (centralityVec P i + (1 - 1) * A)) :=
      (continuous_const.add ((continuous_const.sub continuous_id).mul continuous_const)).tendsto 1
    simpa using hlim.mono_left nhdsWithin_le_nhds
  by_cases hji : j = i
  · subst hji
    simp only [↓reduceIte, Matrix.vecMulVec_apply, Pi.single_eq_same, one_mul]
    have hdiv : Tendsto (fun a : ℝ ↦ centralityVec P j / (centralityVec P j + (1 - a) * A))
        (𝓝[<] 1) (𝓝 (centralityVec P j / centralityVec P j)) :=
      tendsto_const_nhds.div hcont_den hπi
    simpa [div_self hπi] using hdiv
  · simp only [hji, ↓reduceIte, Matrix.vecMulVec_apply, Pi.single_eq_of_ne hji, mul_zero]
    have hcont_num : Tendsto (fun a : ℝ ↦ (1 - a) * (centralityVec P j / (1 - z j)))
        (𝓝[<] 1) (𝓝 0) := by
      have hlim : Tendsto (fun a : ℝ ↦ (1 - a) * (centralityVec P j / (1 - z j))) (𝓝 1)
          (𝓝 ((1 - 1) * (centralityVec P j / (1 - z j)))) :=
        ((continuous_const.sub continuous_id).mul continuous_const).tendsto 1
      simpa using hlim.mono_left nhdsWithin_le_nhds
    have hdiv : Tendsto
        (fun a : ℝ ↦
          (1 - a) * (centralityVec P j / (1 - z j)) / (centralityVec P i + (1 - a) * A))
        (𝓝[<] 1) (𝓝 (0 / centralityVec P i)) :=
      hcont_num.div hcont_den hπi
    simpa [zero_div] using hdiv

/-- **Proposition 3**: Under `[Nontrivial V]`, when `S(z_{-i}) = ∅`, agent
`i`'s best-response set is the singleton `{interiorBestResponse P σSq z i}` inside `[0, 1)`. -/
theorem bestResponseSet_eq_singleton_of_otherStubbornSet_eq_empty [Fintype V] [DecidableEq V]
    [Nontrivial V] {P : Matrix V V ℝ} (hSto : P ∈ Matrix.rowStochastic ℝ V)
    (hIrr : P.IsIrreducible) {σSq : V → ℝ} (hσ : ∀ j, 0 < σSq j)
    {z : V → ℝ} (hz : z ∈ selfConfCube V) (i : V) (hSe : otherStubbornSet z i = ∅) :
    bestResponseSet P σSq z i = {interiorBestResponse P σSq z i} ∧
      interiorBestResponse P σSq z i ∈ Set.Ico (0 : ℝ) 1 := by
  have hz_mem := interiorBestResponse_mem_Ico hSto hIrr hσ hz hSe
  refine ⟨?_, hz_mem⟩
  let c := centralityVec P i; let s := σSq i
  let A := otherAggSum P z i; let B := otherAggSqSum P σSq z i
  have hc : 0 < c := centralityVec_pos hSto hIrr i
  have hs : 0 < s := hσ i
  have hA : 0 < A := otherAggSum_pos hSto hIrr hz hSe
  have hB : 0 < B := otherAggSqSum_pos hSto hIrr hσ hz hSe
  let t₀ : ℝ := max 1 (B / (A * c * s))
  have ht₀_ge1 : 1 ≤ t₀ := le_max_left _ _
  have ht₀_pos : 0 < t₀ := lt_of_lt_of_le zero_lt_one ht₀_ge1
  have hacs_ge : B ≤ A * c * s * t₀ := by
    have hdiv := (div_le_iff₀ (mul_pos (mul_pos hA hc) hs)).mp
      (le_max_right (1 : ℝ) (B / (A * c * s)))
    linarith
  have hzstar_eq : interiorBestResponse P σSq z i = 1 - t₀⁻¹ := by
    rw [interiorBestResponse_def]
    change max 0 (1 - A * c * s / B) = 1 - (max 1 (B / (A * c * s)))⁻¹
    by_cases hle : B / (A * c * s) ≤ 1
    · rw [max_eq_left hle]
      have h1 : 1 ≤ A * c * s / B := by
        have := (div_le_one (mul_pos (mul_pos hA hc) hs)).mp hle
        exact (le_div_iff₀ hB).mpr (by linarith)
      rw [max_eq_left (by linarith), inv_one, sub_self]
    · push Not at hle
      rw [max_eq_right hle.le, inv_div]
      have h1 : A * c * s / B < 1 := by
        have := (one_lt_div (mul_pos (mul_pos hA hc) hs)).mp hle
        exact (div_lt_one hB).mpr (by linarith)
      rw [max_eq_right (by linarith)]
  have hupd_cost : ∀ a ∈ Set.Ico (0 : ℝ) 1,
      estVariance P σSq (Function.update z i a) i =
        (c ^ 2 * s * ((1 - a)⁻¹) ^ 2 + B) / (c * (1 - a)⁻¹ + A) ^ 2 := fun a ha ↦ by
    have hz_a := update_mem_interiorCube_of_other_empty hz hSe ha
    rw [estVariance_eq_commonCost P σSq hz_a i, commonCost_eq_commonCostY,
      show zToY (Function.update z i a) = Function.update (zToY z) i (1 - a)⁻¹ from by
        ext j; by_cases hj : j = i <;> simp [zToY_def, hj],
      commonCostY_update_eq, ← otherAggSum_eq_otherAggSumY, ← otherAggSqSum_eq_otherAggSqSumY]
  let f : ℝ → ℝ := fun t ↦ (c ^ 2 * s * t ^ 2 + B) / (c * t + A) ^ 2
  have hf_strict : ∀ t : ℝ, 1 ≤ t → t ≠ t₀ → f t₀ < f t := fun t ht1 htne ↦ by
    have hden_t : 0 < c * t + A := by positivity
    have hden_t₀ : 0 < c * t₀ + A := by positivity
    have hprod_pos : 0 < c * (t - t₀) *
        ((A * c * s * t₀ - B) * (c * t + c * t₀ + 2 * A) +
          c * s * A * (c * t₀ + A) * (t - t₀)) := by
      rcases lt_or_gt_of_ne htne with hlt | hgt
      · have h1lt : 1 < t₀ := lt_of_le_of_lt ht1 hlt
        have ht₀_eq : t₀ = B / (A * c * s) := by
          by_cases hle : B / (A * c * s) ≤ 1
          · exfalso; have h1 : t₀ = 1 := max_eq_left hle; linarith
          · exact max_eq_right (not_le.mp hle).le
        have hzero : A * c * s * t₀ - B = 0 := by
          rw [ht₀_eq]; field_simp [(mul_pos (mul_pos hA hc) hs).ne']; ring
        rw [hzero, zero_mul, zero_add,
          show c * (t - t₀) * (c * s * A * (c * t₀ + A) * (t - t₀)) =
            c ^ 2 * s * A * (c * t₀ + A) * (t - t₀) ^ 2 by ring]
        exact mul_pos (mul_pos (mul_pos (mul_pos (sq_pos_of_pos hc) hs) hA) hden_t₀)
          (sq_pos_of_ne_zero (sub_ne_zero.mpr htne))
      · have h1 : 0 < c * (t - t₀) := mul_pos hc (sub_pos.mpr hgt)
        have h2 : 0 ≤ (A * c * s * t₀ - B) * (c * t + c * t₀ + 2 * A) :=
          mul_nonneg (sub_nonneg.mpr hacs_ge) (by positivity)
        have h3 : 0 < c * s * A * (c * t₀ + A) * (t - t₀) :=
          mul_pos (mul_pos (mul_pos (mul_pos hc hs) hA) hden_t₀) (sub_pos.mpr hgt)
        exact mul_pos h1 (by linarith)
    have hdiff : f t - f t₀ =
        (c * (t - t₀) * ((A * c * s * t₀ - B) * (c * t + c * t₀ + 2 * A) +
          c * s * A * (c * t₀ + A) * (t - t₀))) /
          ((c * t + A) ^ 2 * (c * t₀ + A) ^ 2) := by
      dsimp only [f]; field_simp [hden_t.ne', hden_t₀.ne']; ring
    linarith [show 0 < f t - f t₀ from
      hdiff ▸ div_pos hprod_pos (mul_pos (sq_pos_of_pos hden_t) (sq_pos_of_pos hden_t₀))]
  have hf_lt_s : f t₀ < s := by
    have hden_t₀ : 0 < c * t₀ + A := by positivity
    have hdiff : s - f t₀ =
        (A * c * s * t₀ + A ^ 2 * s + (A * c * s * t₀ - B)) / (c * t₀ + A) ^ 2 := by
      dsimp only [f]; field_simp [hden_t₀.ne']; ring
    have hnum_pos : 0 < A * c * s * t₀ + A ^ 2 * s + (A * c * s * t₀ - B) := by
      have h1 : 0 < A * c * s * t₀ := mul_pos (mul_pos (mul_pos hA hc) hs) ht₀_pos
      have h2 : 0 < A ^ 2 * s := mul_pos (sq_pos_of_pos hA) hs
      linarith [sub_nonneg.mpr hacs_ge]
    linarith [show 0 < s - f t₀ from hdiff ▸ div_pos hnum_pos (sq_pos_of_pos hden_t₀)]
  have h1zstar : (1 - interiorBestResponse P σSq z i)⁻¹ = t₀ := by
    rw [hzstar_eq, show 1 - (1 - t₀⁻¹) = t₀⁻¹ by ring, inv_inv]
  have hlt_other : ∀ b ∈ Set.Icc (0 : ℝ) 1, b ≠ interiorBestResponse P σSq z i →
      estVariance P σSq (Function.update z i (interiorBestResponse P σSq z i)) i <
        estVariance P σSq (Function.update z i b) i := fun b hb hne ↦ by
    rw [hupd_cost _ hz_mem, h1zstar]
    by_cases hb1 : b = 1
    · subst hb1
      rw [estVariance_of_mem_stubbornSet P σSq (by simp [mem_stubbornSet_iff])]
      exact hf_lt_s
    · have hb_ico : b ∈ Set.Ico (0 : ℝ) 1 := ⟨hb.1, lt_of_le_of_ne hb.2 hb1⟩
      rw [hupd_cost b hb_ico]
      have hinv_ge1 : 1 ≤ (1 - b)⁻¹ :=
        one_le_inv₀ (sub_pos.mpr hb_ico.2) |>.mpr (by linarith [hb_ico.1])
      have hinv_ne : (1 - b)⁻¹ ≠ t₀ := fun heq ↦ hne (by rw [hzstar_eq, ← heq, inv_inv]; ring)
      exact hf_strict ((1 - b)⁻¹) hinv_ge1 hinv_ne
  ext a
  simp only [mem_bestResponseSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨ha, hle⟩
    by_contra hne
    linarith [hlt_other a ha hne, hle (interiorBestResponse P σSq z i) ⟨hz_mem.1, hz_mem.2.le⟩]
  · rintro rfl
    refine ⟨⟨hz_mem.1, hz_mem.2.le⟩, fun b hb ↦ ?_⟩
    by_cases hbe : b = interiorBestResponse P σSq z i
    · subst hbe; exact le_rfl
    · exact (hlt_other b hb hbe).le

/-- **Proposition 4(i)**: When `S(z_{-i}) ≠ ∅`, agent `i`'s asymptotic
estimation variance `v_i(·, z_{-i})` is constant on `[0, 1)`. -/
theorem estVariance_update_eqOn_Ico [Fintype V] [DecidableEq V] [Nonempty V]
    {P : Matrix V V ℝ} (hSto : P ∈ Matrix.rowStochastic ℝ V) (hIrr : P.IsIrreducible)
    (hAp : P.IsAperiodic) (σSq : V → ℝ) {z : V → ℝ} (hz : z ∈ selfConfCube V) {i : V}
    (hSne : (otherStubbornSet z i).Nonempty) {a b : ℝ}
    (ha : a ∈ Set.Ico (0 : ℝ) 1) (hb : b ∈ Set.Ico (0 : ℝ) 1) :
    estVariance P σSq (Function.update z i a) i =
      estVariance P σSq (Function.update z i b) i := by
  have heq : stubbornSet (Function.update z i a) = stubbornSet (Function.update z i b) := by
    rw [stubbornSet_update_of_lt_one z i ha.2, stubbornSet_update_of_lt_one z i hb.2]
  have hS : (stubbornSet (Function.update z i a)).Nonempty := by
    rwa [stubbornSet_update_of_lt_one z i ha.2]
  exact congrFun (estVariance_eq_of_stubbornSet_eq hSto hIrr hAp σSq
    (update_mem_selfConfCube hz i ⟨ha.1, ha.2.le⟩)
    (update_mem_selfConfCube hz i ⟨hb.1, hb.2.le⟩) heq hS) i

/-- **Proposition 4(ii)**: When `S(z_{-i}) ≠ ∅`, `B_i(z_{-i})` is one of
`[0, 1)`, `[0, 1]`, or `{1}`. -/
theorem bestResponseSet_cases_of_otherStubbornSet_nonempty [Fintype V] [DecidableEq V] [Nonempty V]
    {P : Matrix V V ℝ} (hSto : P ∈ Matrix.rowStochastic ℝ V) (hIrr : P.IsIrreducible)
    (hAp : P.IsAperiodic) (σSq : V → ℝ) {z : V → ℝ} (hz : z ∈ selfConfCube V) {i : V}
    (hSne : (otherStubbornSet z i).Nonempty) :
    bestResponseSet P σSq z i = Set.Ico (0 : ℝ) 1 ∨
      bestResponseSet P σSq z i = Set.Icc (0 : ℝ) 1 ∨
      bestResponseSet P σSq z i = {1} := by
  let c₀ := estVariance P σSq (Function.update z i 0) i
  let c₁ := estVariance P σSq (Function.update z i 1) i
  have hval : ∀ a ∈ Set.Icc (0 : ℝ) 1,
      estVariance P σSq (Function.update z i a) i = if a = 1 then c₁ else c₀ := fun a ha ↦ by
    by_cases ha1 : a = 1
    · subst ha1; simp [c₁]
    · simp only [ha1, ↓reduceIte]
      exact estVariance_update_eqOn_Ico hSto hIrr hAp σSq hz hSne
        ⟨ha.1, lt_of_le_of_ne ha.2 ha1⟩ ⟨le_rfl, zero_lt_one⟩
  rcases lt_trichotomy c₀ c₁ with hlt | heq | hgt
  · left; ext a
    simp only [mem_bestResponseSet_iff, Set.mem_Ico, Set.mem_Icc]
    refine ⟨fun ⟨ha, hle⟩ ↦ ⟨ha.1, lt_of_le_of_ne ha.2 fun ha1 ↦ ?_⟩, fun ha ↦ ⟨⟨ha.1, ha.2.le⟩,
      fun b hb ↦ ?_⟩⟩
    · have h1 := hle 0 ⟨le_rfl, zero_le_one⟩
      rw [hval a ha, ite_eq_left ha1, hval 0 ⟨le_rfl, zero_le_one⟩, ite_eq_right zero_ne_one] at h1
      linarith
    · rw [hval a ⟨ha.1, ha.2.le⟩, ite_eq_right ha.2.ne, hval b hb]
      split_ifs with hb1 <;> [exact hlt.le; exact le_rfl]
  · right; left; ext a
    simp only [mem_bestResponseSet_iff, Set.mem_Icc]
    refine ⟨fun h ↦ h.1, fun ha ↦ ⟨ha, fun b hb ↦ ?_⟩⟩
    rw [hval a ha, hval b hb]; split_ifs <;> simp [heq]
  · right; right; ext a
    simp only [mem_bestResponseSet_iff, Set.mem_singleton_iff, Set.mem_Icc]
    refine ⟨fun ⟨ha, hle⟩ ↦ by_contra fun ha1 ↦ ?_, ?_⟩
    · have h1 := hle 1 ⟨zero_le_one, le_rfl⟩
      rw [hval a ha, ite_eq_right ha1, hval 1 ⟨zero_le_one, le_rfl⟩, ite_eq_left rfl] at h1
      linarith
    · rintro rfl
      refine ⟨⟨zero_le_one, le_rfl⟩, fun b hb ↦ ?_⟩
      rw [hval 1 ⟨zero_le_one, le_rfl⟩, ite_eq_left rfl, hval b hb]
      split_ifs with hb1 <;> [exact le_rfl; exact hgt.le]

private lemma estVariance_update_sum_le [Fintype V] [DecidableEq V] [Nonempty V]
    {P : Matrix V V ℝ} (hSto : P ∈ Matrix.rowStochastic ℝ V) (hIrr : P.IsIrreducible)
    (hAp : P.IsAperiodic) {σSq : V → ℝ} (hσ : ∀ j, 0 < σSq j) {z : V → ℝ}
    (hz : z ∈ selfConfCube V) {i : V} (hSne : (otherStubbornSet z i).Nonempty)
    (hmax : ∀ j ∈ otherStubbornSet z i, σSq j ≤ σSq i) {a : ℝ} (ha : a ∈ Set.Ico (0 : ℝ) 1) :
    let z' := Function.update z i a
    estVariance P σSq z' i ≤ ∑ j : V, limitMatrix P z' i j * σSq j ∧
      ∑ j : V, limitMatrix P z' i j * σSq j ≤ estVariance P σSq (Function.update z i 1) i := by
  let z' := Function.update z i a
  have hz' := update_mem_selfConfCube hz i ⟨ha.1, ha.2.le⟩
  have hS' := stubbornSet_update_of_lt_one z i ha.2
  have hSne' : (stubbornSet z').Nonempty := by rwa [hS']
  have hHsto := limitMatrix_mem_rowStochastic hSto hIrr hAp hz'
  have hH_nn : ∀ j : V, 0 ≤ limitMatrix P z' i j := fun _ ↦
    Matrix.nonneg_of_mem_rowStochastic hHsto
  have hH_sum : ∑ j : V, limitMatrix P z' i j = 1 := Matrix.sum_row_of_mem_rowStochastic hHsto i
  have hH_le1 : ∀ j : V, limitMatrix P z' i j ≤ 1 := fun j ↦ by
    rw [← hH_sum]; exact Finset.single_le_sum (fun k _ ↦ hH_nn k) (Finset.mem_univ j)
  refine ⟨?_, ?_⟩
  · rw [estVariance_apply]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (by nlinarith [hH_nn j, hH_le1 j]) (hσ j).le
  · rw [estVariance_of_mem_stubbornSet P σSq (by simp [mem_stubbornSet_iff])]
    calc ∑ j : V, limitMatrix P z' i j * σSq j
        ≤ ∑ j : V, limitMatrix P z' i j * σSq i := Finset.sum_le_sum fun j _ ↦ by
          by_cases hj : j ∈ stubbornSet z'
          · exact mul_le_mul_of_nonneg_left (hmax j (hS' ▸ hj)) (hH_nn j)
          · rw [limitMatrix_apply_notMem_stubbornSet_right P hSne' i hj, zero_mul, zero_mul]
      _ = σSq i := by rw [← Finset.sum_mul, hH_sum, one_mul]

/-- **Proposition 4(iii)**: If `S(z_{-i}) ≠ ∅` and `σ_j^2 ≤ σ_i^2` for all
`j ∈ S(z_{-i})`, then `B_i(z_{-i})` is either `[0, 1)` or `[0, 1]`. -/
theorem bestResponseSet_cases_of_le_of_otherStubbornSet_nonempty [Fintype V] [DecidableEq V]
    [Nonempty V] {P : Matrix V V ℝ} (hSto : P ∈ Matrix.rowStochastic ℝ V)
    (hIrr : P.IsIrreducible) (hAp : P.IsAperiodic) {σSq : V → ℝ} (hσ : ∀ j, 0 < σSq j)
    {z : V → ℝ} (hz : z ∈ selfConfCube V) {i : V} (hSne : (otherStubbornSet z i).Nonempty)
    (hmax : ∀ j ∈ otherStubbornSet z i, σSq j ≤ σSq i) :
    bestResponseSet P σSq z i = Set.Ico (0 : ℝ) 1 ∨
      bestResponseSet P σSq z i = Set.Icc (0 : ℝ) 1 := by
  have h01 := estVariance_update_sum_le hSto hIrr hAp hσ hz hSne hmax ⟨le_rfl, zero_lt_one⟩
  have hle : estVariance P σSq (Function.update z i 0) i ≤
      estVariance P σSq (Function.update z i 1) i := h01.1.trans h01.2
  rcases bestResponseSet_cases_of_otherStubbornSet_nonempty hSto hIrr hAp σSq hz hSne with
    h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exfalso
    have h0_not : (0 : ℝ) ∉ bestResponseSet P σSq z i := by rw [h]; exact zero_ne_one
    apply h0_not
    refine ⟨⟨le_rfl, zero_le_one⟩, fun b hb ↦ ?_⟩
    by_cases hb1 : b = 1
    · subst hb1; exact hle
    · rw [estVariance_update_eqOn_Ico hSto hIrr hAp σSq hz hSne ⟨le_rfl, zero_lt_one⟩
        ⟨hb.1, lt_of_le_of_ne hb.2 hb1⟩]

/-- **Proposition 4(iv)**: If `S(z_{-i}) ≠ ∅` and `σ_j^2 < σ_i^2` for all
`j ∈ S(z_{-i})`, then `B_i(z_{-i}) = [0, 1)`. -/
theorem bestResponseSet_eq_Ico_of_lt_of_otherStubbornSet_nonempty [Fintype V] [DecidableEq V]
    [Nonempty V] {P : Matrix V V ℝ} (hSto : P ∈ Matrix.rowStochastic ℝ V)
    (hIrr : P.IsIrreducible) (hAp : P.IsAperiodic) {σSq : V → ℝ} (hσ : ∀ j, 0 < σSq j)
    {z : V → ℝ} (hz : z ∈ selfConfCube V) {i : V} (hSne : (otherStubbornSet z i).Nonempty)
    (hlt : ∀ j ∈ otherStubbornSet z i, σSq j < σSq i) :
    bestResponseSet P σSq z i = Set.Ico (0 : ℝ) 1 := by
  have hmax : ∀ j ∈ otherStubbornSet z i, σSq j ≤ σSq i := fun j hj ↦ (hlt j hj).le
  rcases bestResponseSet_cases_of_le_of_otherStubbornSet_nonempty hSto hIrr hAp hσ hz hSne hmax
    with h | h
  · exact h
  · exfalso
    let z' := Function.update z i 0
    have hz' := update_mem_selfConfCube hz i ⟨le_rfl, zero_le_one⟩
    have hS' := stubbornSet_update_of_lt_one z i zero_lt_one
    have hSne' : (stubbornSet z').Nonempty := by rwa [hS']
    have hHsto := limitMatrix_mem_rowStochastic hSto hIrr hAp hz'
    have hH_nn : ∀ j : V, 0 ≤ limitMatrix P z' i j := fun _ ↦
      Matrix.nonneg_of_mem_rowStochastic hHsto
    have hH_sum : ∑ j : V, limitMatrix P z' i j = 1 := Matrix.sum_row_of_mem_rowStochastic hHsto i
    obtain ⟨j₀, hj₀_pos⟩ : ∃ j : V, 0 < limitMatrix P z' i j := by
      by_contra hno; push Not at hno
      have h0 : ∑ j : V, limitMatrix P z' i j = 0 :=
        Finset.sum_eq_zero fun j _ ↦ le_antisymm (hno j) (hH_nn j)
      linarith
    have hj₀_mem : j₀ ∈ stubbornSet z' := by
      by_contra hnot
      rw [limitMatrix_apply_notMem_stubbornSet_right P hSne' i hnot] at hj₀_pos
      exact lt_irrefl 0 hj₀_pos
    have hchain := estVariance_update_sum_le hSto hIrr hAp hσ hz hSne hmax ⟨le_rfl, zero_lt_one⟩
    have hlt_sum : ∑ j : V, limitMatrix P z' i j * σSq j < σSq i := by
      calc ∑ j : V, limitMatrix P z' i j * σSq j
          < ∑ j : V, limitMatrix P z' i j * σSq i := by
            refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀,
              mul_lt_mul_of_pos_left (hlt j₀ (hS' ▸ hj₀_mem)) hj₀_pos⟩
            by_cases hj : j ∈ stubbornSet z'
            · exact mul_le_mul_of_nonneg_left (hmax j (hS' ▸ hj)) (hH_nn j)
            · rw [limitMatrix_apply_notMem_stubbornSet_right P hSne' i hj, zero_mul, zero_mul]
        _ = σSq i := by rw [← Finset.sum_mul, hH_sum, one_mul]
    have h1_mem : (1 : ℝ) ∈ bestResponseSet P σSq z i := by rw [h]; exact ⟨zero_le_one, le_rfl⟩
    have h1_le := h1_mem.2 0 ⟨le_rfl, zero_le_one⟩
    rw [estVariance_of_mem_stubbornSet P σSq (by simp [mem_stubbornSet_iff])] at h1_le
    linarith [hchain.1]

/-- **Proposition 5**: If `S(z_{-i}) ≠ ∅` and `σ_j^2 ≤ σ_i^2` for all
`j ∈ S(z_{-i})`, then `1 ∈ B_i(z_{-i})`, `B_i(z_{-i}) = [0, 1]`, and unique reachability in
`S(z_{-i})` with equal variance are equivalent. -/
theorem one_mem_bestResponseSet_tfae [Fintype V] [DecidableEq V] [Nonempty V]
    {P : Matrix V V ℝ} (hSto : P ∈ Matrix.rowStochastic ℝ V) (hIrr : P.IsIrreducible)
    (hAp : P.IsAperiodic) {σSq : V → ℝ} (hσ : ∀ j, 0 < σSq j)
    {z : V → ℝ} (hz : z ∈ selfConfCube V) {i : V} (hSne : (otherStubbornSet z i).Nonempty)
    (hmax : ∀ j ∈ otherStubbornSet z i, σSq j ≤ σSq i) :
    List.TFAE [
      (1 : ℝ) ∈ bestResponseSet P σSq z i,
      bestResponseSet P σSq z i = Set.Icc (0 : ℝ) 1,
      ∀ a ∈ Set.Ico (0 : ℝ) 1,
        ∃ j ∈ otherStubbornSet z i,
          ReflTransGen (selfConfMatrix P (Function.update z i a)).supportDigraph.Adj i j ∧
          (∀ k ∈ otherStubbornSet z i,
            ReflTransGen (selfConfMatrix P (Function.update z i a)).supportDigraph.Adj i k →
              k = j) ∧
          σSq i = σSq j
    ] := by
  tfae_have 1 → 2 := fun h1 ↦ by
    rcases bestResponseSet_cases_of_le_of_otherStubbornSet_nonempty hSto hIrr hAp hσ hz hSne hmax
      with h | h
    · exfalso; exact lt_irrefl (1 : ℝ) (show (1 : ℝ) ∈ Set.Ico 0 1 from h ▸ h1).2
    · exact h
  tfae_have 2 → 3 := fun hB a ha ↦ by
    let z' := Function.update z i a
    have hz' := update_mem_selfConfCube hz i ⟨ha.1, ha.2.le⟩
    have hS' := stubbornSet_update_of_lt_one z i ha.2
    have hSne' : (stubbornSet z').Nonempty := by rwa [hS']
    have hi_not : i ∉ stubbornSet z' := by simp [z', mem_stubbornSet_iff, ha.2.ne]
    have hHsto := limitMatrix_mem_rowStochastic hSto hIrr hAp hz'
    have hH_nn : ∀ j : V, 0 ≤ limitMatrix P z' i j := fun _ ↦
      Matrix.nonneg_of_mem_rowStochastic hHsto
    have hH_sum : ∑ j : V, limitMatrix P z' i j = 1 := Matrix.sum_row_of_mem_rowStochastic hHsto i
    have hH_le1 : ∀ j : V, limitMatrix P z' i j ≤ 1 := fun j ↦ by
      rw [← hH_sum]; exact Finset.single_le_sum (fun k _ ↦ hH_nn k) (Finset.mem_univ j)
    have h1_mem : (1 : ℝ) ∈ bestResponseSet P σSq z i := by rw [hB]; exact ⟨zero_le_one, le_rfl⟩
    have hi1 : i ∈ stubbornSet (Function.update z i 1) := by simp [mem_stubbornSet_iff]
    have hchain := estVariance_update_sum_le hSto hIrr hAp hσ hz hSne hmax ha
    have hv_eq : estVariance P σSq z' i = estVariance P σSq (Function.update z i 1) i :=
      le_antisymm (hchain.1.trans hchain.2) (h1_mem.2 a ⟨ha.1, ha.2.le⟩)
    have heq1 : estVariance P σSq z' i = ∑ j : V, limitMatrix P z' i j * σSq j :=
      le_antisymm hchain.1 (by linarith [hchain.2, hv_eq])
    have heq2 : ∑ j : V, limitMatrix P z' i j * σSq j =
        ∑ j : V, limitMatrix P z' i j * σSq i := by
      have h1 : estVariance P σSq (Function.update z i 1) i =
          ∑ j : V, limitMatrix P z' i j * σSq i := by
        rw [estVariance_of_mem_stubbornSet P σSq hi1, ← Finset.sum_mul, hH_sum, one_mul]
      linarith [hchain.2, hv_eq]
    have h01 : ∀ j : V, limitMatrix P z' i j = 0 ∨ limitMatrix P z' i j = 1 := fun j ↦ by
      have hdiff0 : ∑ k : V, (limitMatrix P z' i k - (limitMatrix P z' i k) ^ 2) * σSq k = 0 := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, ← estVariance_apply, heq1, sub_self]
      have hnn : ∀ k ∈ Finset.univ,
          0 ≤ (limitMatrix P z' i k - (limitMatrix P z' i k) ^ 2) * σSq k :=
        fun k _ ↦ mul_nonneg (by nlinarith [hH_nn k, hH_le1 k]) (hσ k).le
      have hj0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff0 j (Finset.mem_univ j)
      have hj_sub := (mul_eq_zero.mp hj0).resolve_right (hσ j).ne'
      rcases mul_eq_zero.mp (show limitMatrix P z' i j * (limitMatrix P z' i j - 1) = 0 by linarith)
        with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1)
    obtain ⟨j, hj1⟩ : ∃ j : V, limitMatrix P z' i j = 1 := by
      by_contra hno; push Not at hno
      have h0 : ∑ j : V, limitMatrix P z' i j = 0 :=
        Finset.sum_eq_zero fun j _ ↦ (h01 j).resolve_right (hno j)
      linarith
    have hj_mem : j ∈ stubbornSet z' := by
      by_contra hnot
      rw [limitMatrix_apply_notMem_stubbornSet_right P hSne' i hnot] at hj1
      linarith
    have hother0 : ∀ k : V, k ≠ j → limitMatrix P z' i k = 0 := fun k hkj ↦ by
      rcases h01 k with hk0 | hk1
      · exact hk0
      · exfalso
        have hge2 := Finset.add_le_sum (fun m _ ↦ hH_nn m)
          (Finset.mem_univ k) (Finset.mem_univ j) hkj
        linarith
    have hj_reach := (limitMatrix_apply_pos_iff_reaches hSto hIrr hz' hSne' hi_not hj_mem).mp
      (by rw [hj1]; exact zero_lt_one)
    have huniq : ∀ k ∈ otherStubbornSet z i,
        ReflTransGen (selfConfMatrix P z').supportDigraph.Adj i k → k = j := fun k hk hrtk ↦ by
      by_contra hkj
      have hpos :=
        (limitMatrix_apply_pos_iff_reaches hSto hIrr hz' hSne' hi_not (hS' ▸ hk)).mpr hrtk
      rw [hother0 k hkj] at hpos
      exact lt_irrefl 0 hpos
    have hvar_eq : σSq i = σSq j := by
      have hdiff0 : ∑ k : V, limitMatrix P z' i k * (σSq i - σSq k) = 0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, heq2, sub_self]
      have hnn : ∀ k ∈ Finset.univ, 0 ≤ limitMatrix P z' i k * (σSq i - σSq k) := fun k _ ↦ by
        by_cases hk : k ∈ stubbornSet z'
        · exact mul_nonneg (hH_nn k) (sub_nonneg.mpr (hmax k (hS' ▸ hk)))
        · rw [limitMatrix_apply_notMem_stubbornSet_right P hSne' i hk, zero_mul]
      have hj0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff0 j (Finset.mem_univ j)
      rw [hj1, one_mul] at hj0
      exact sub_eq_zero.mp hj0
    exact ⟨j, hS' ▸ hj_mem, hj_reach, huniq, hvar_eq⟩
  tfae_have 3 → 1 := fun h3 ↦ by
    obtain ⟨j, hj_other, _, huniq, hvar_eq⟩ := h3 0 ⟨le_rfl, zero_lt_one⟩
    let z0 := Function.update z i 0
    have hz0 := update_mem_selfConfCube hz i ⟨le_rfl, zero_le_one⟩
    have hS0 := stubbornSet_update_of_lt_one z i zero_lt_one
    have hSne0 : (stubbornSet z0).Nonempty := by rwa [hS0]
    have hi_not : i ∉ stubbornSet z0 := by simp [z0, mem_stubbornSet_iff]
    have hHsto := limitMatrix_mem_rowStochastic hSto hIrr hAp hz0
    have hH_nn : ∀ k : V, 0 ≤ limitMatrix P z0 i k := fun _ ↦
      Matrix.nonneg_of_mem_rowStochastic hHsto
    have hH_sum : ∑ k : V, limitMatrix P z0 i k = 1 := Matrix.sum_row_of_mem_rowStochastic hHsto i
    have hk0 : ∀ k : V, k ≠ j → limitMatrix P z0 i k = 0 := fun k hkj ↦ by
      by_cases hkS : k ∈ stubbornSet z0
      · have hle0 : ¬ 0 < limitMatrix P z0 i k := by
          rw [limitMatrix_apply_pos_iff_reaches hSto hIrr hz0 hSne0 hi_not hkS]
          exact fun hrt ↦ hkj (huniq k (hS0 ▸ hkS) hrt)
        exact le_antisymm (not_lt.mp hle0) (hH_nn k)
      · exact limitMatrix_apply_notMem_stubbornSet_right P hSne0 i hkS
    have hj1 : limitMatrix P z0 i j = 1 := by
      have h1 : ∑ k : V, limitMatrix P z0 i k = limitMatrix P z0 i j :=
        Finset.sum_eq_single j (fun k _ hkj ↦ hk0 k hkj) (fun hj ↦ absurd (Finset.mem_univ j) hj)
      linarith
    have hv0 : estVariance P σSq z0 i = σSq i := by
      rw [estVariance_apply, Finset.sum_eq_single j]
      · rw [hj1, one_pow, one_mul, hvar_eq]
      · intro k _ hkj; rw [hk0 k hkj, sq, zero_mul, zero_mul]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hi1 : i ∈ stubbornSet (Function.update z i 1) := by simp [mem_stubbornSet_iff]
    refine ⟨⟨zero_le_one, le_rfl⟩, fun b hb ↦ ?_⟩
    rw [estVariance_of_mem_stubbornSet P σSq hi1]
    by_cases hb1 : b = 1
    · subst hb1; rw [estVariance_of_mem_stubbornSet P σSq hi1]
    · rw [estVariance_update_eqOn_Ico hSto hIrr hAp σSq hz hSne ⟨hb.1, lt_of_le_of_ne hb.2 hb1⟩
        ⟨le_rfl, zero_lt_one⟩]
      exact hv0.ge
  tfae_finish

/-- Global minimal-wisdom version of Proposition 5 (`\label{prop:reachable}`, lines 537–548):
reduces to `one_mem_bestResponseSet_tfae` since global maximality of `σ_i^2` implies
maximality over `S(z_{-i})`. -/
theorem one_mem_bestResponseSet_tfae_of_minimal_wisdom [Fintype V] [DecidableEq V] [Nonempty V]
    {P : Matrix V V ℝ} (hSto : P ∈ Matrix.rowStochastic ℝ V) (hIrr : P.IsIrreducible)
    (hAp : P.IsAperiodic) {σSq : V → ℝ} (hσ : ∀ j, 0 < σSq j)
    {z : V → ℝ} (hz : z ∈ selfConfCube V) {i : V} (hmin : ∀ j : V, σSq j ≤ σSq i)
    (hSne : (otherStubbornSet z i).Nonempty) :
    List.TFAE [
      (1 : ℝ) ∈ bestResponseSet P σSq z i,
      bestResponseSet P σSq z i = Set.Icc (0 : ℝ) 1,
      ∀ a ∈ Set.Ico (0 : ℝ) 1,
        ∃ j ∈ otherStubbornSet z i,
          ReflTransGen (selfConfMatrix P (Function.update z i a)).supportDigraph.Adj i j ∧
          (∀ k ∈ otherStubbornSet z i,
            ReflTransGen (selfConfMatrix P (Function.update z i a)).supportDigraph.Adj i k →
              k = j) ∧
          σSq i = σSq j
    ] :=
  one_mem_bestResponseSet_tfae hSto hIrr hAp hσ hz hSne fun j _ ↦ hmin j

end BestResponseCharacterization

/-! ### 3. Pure-strategy Nash equilibria (`\label{theo:internalNash}` – `\label{prop:main}`) -/

section NashEquilibriumCharacterization

variable {V : Type*}

private lemma socialPowerVec_eq_optWeights_of_zero_nash [Fintype V] [DecidableEq V] [Nontrivial V]
    {P : Matrix V V ℝ} (hSto : P ∈ Matrix.rowStochastic ℝ V) (hIrr : P.IsIrreducible)
    {σSq : V → ℝ} (hσ : ∀ j, 0 < σSq j) (h0N : (0 : V → ℝ) ∈ nashEqSet P σSq) :
    centralityVec P = optWeights σSq := by
  have h0_cube : (0 : V → ℝ) ∈ selfConfCube V :=
    mem_selfConfCube_iff.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩
  let B0 : ℝ := ∑ j : V, (centralityVec P j) ^ 2 * σSq j
  have hle_B0 : ∀ i : V, B0 ≤ centralityVec P i * σSq i := fun i ↦ by
    have hSe : otherStubbornSet (0 : V → ℝ) i = ∅ := by ext j; simp [mem_otherStubbornSet_iff]
    have hbr := isNashEq_iff_forall_mem_bestResponseSet.mp (mem_nashEqSet_iff.mp h0N) i
    rw [(bestResponseSet_eq_singleton_of_otherStubbornSet_eq_empty hSto hIrr hσ h0_cube i hSe).1,
      Set.mem_singleton_iff, interiorBestResponse_def, Pi.zero_apply] at hbr
    have hA0 : otherAggSum P (0 : V → ℝ) i = 1 - centralityVec P i := by
      rw [otherAggSum_def]
      simp only [Pi.zero_apply, sub_zero, div_one]
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), sum_centralityVec hSto hIrr]
    have hB0 : otherAggSqSum P σSq (0 : V → ℝ) i = B0 - (centralityVec P i) ^ 2 * σSq i := by
      rw [otherAggSqSum_def]
      simp only [Pi.zero_apply, sub_zero, one_pow, div_one]
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]
    have hB0_pos := otherAggSqSum_pos hSto hIrr hσ h0_cube hSe
    have hle1 : 1 ≤ otherAggSum P (0 : V → ℝ) i * centralityVec P i * σSq i /
        otherAggSqSum P σSq (0 : V → ℝ) i := by
      have hrm := le_max_right (0 : ℝ) (1 - otherAggSum P (0 : V → ℝ) i * centralityVec P i *
        σSq i / otherAggSqSum P σSq (0 : V → ℝ) i)
      linarith
    have hmul := (one_le_div hB0_pos).mp hle1
    rw [hA0, hB0] at hmul
    linarith
  have hsum0 : ∑ i : V, (centralityVec P i * σSq i - B0) * centralityVec P i = 0 := by
    have hexp : ∑ i : V, (centralityVec P i * σSq i - B0) * centralityVec P i =
        (∑ i : V, (centralityVec P i) ^ 2 * σSq i) - B0 * ∑ i : V, centralityVec P i := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hexp, sum_centralityVec hSto hIrr, mul_one, sub_self]
  have hnn : ∀ i ∈ Finset.univ, 0 ≤ (centralityVec P i * σSq i - B0) * centralityVec P i :=
    fun i _ ↦ mul_nonneg (sub_nonneg.mpr (hle_B0 i)) (centralityVec_pos hSto hIrr i).le
  have hconst : ∀ i : V, centralityVec P i * σSq i = B0 := fun i ↦
    sub_eq_zero.mp ((mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 i
      (Finset.mem_univ i))).resolve_right (centralityVec_pos hSto hIrr i).ne')
  have hB0_pos : 0 < B0 := by
    obtain ⟨i₀⟩ := ‹Nontrivial V›.to_nonempty
    rw [← hconst i₀]; exact mul_pos (centralityVec_pos hSto hIrr i₀) (hσ i₀)
  have hinv_sum : ∑ j : V, (σSq j)⁻¹ = B0⁻¹ := by
    have h1 : ∀ j : V, (σSq j)⁻¹ = centralityVec P j * B0⁻¹ := fun j ↦ by
      have hσj := (hσ j).ne'; have hB := hB0_pos.ne'; have hc := hconst j
      field_simp [hσj, hB]; linarith
    simp_rw [h1, ← Finset.sum_mul, sum_centralityVec hSto hIrr, one_mul]
  ext i
  rw [optWeights_def, hinv_sum]
  have hσi := (hσ i).ne'; have hB := hB0_pos.ne'; have hc := hconst i
  field_simp [hσi, hB]; linarith

/-- **Theorem 1**: Under `[Nontrivial V]`, the interior Nash
equilibria and interior strict Nash equilibria both coincide with the Pareto frontier `Z*`. -/
theorem nashEqSet_inter_interiorCube_eq_paretoSet [Fintype V] [DecidableEq V] [Nontrivial V]
    {P : Matrix V V ℝ} (hSto : P ∈ Matrix.rowStochastic ℝ V) (hIrr : P.IsIrreducible)
    (hAp : P.IsAperiodic) {σSq : V → ℝ} (hσ : ∀ j, 0 < σSq j) :
    nashEqSet P σSq ∩ interiorCube V = paretoSet P σSq ∧
      strictNashEqSet P σSq ∩ interiorCube V = paretoSet P σSq := by
  have hP := paretoFrontier_eq_paretoSet_and_subset_strictNashEqSet hSto hIrr hσ hAp
  have hpar_int := paretoSet_subset_interiorCube hSto hIrr hσ
  have hpar_strict := hP.2.1
  have hstrict_nash := strictNashEqSet_subset_nashEqSet P σSq
  suffices hsub : nashEqSet P σSq ∩ interiorCube V ⊆ paretoSet P σSq from
    ⟨Set.Subset.antisymm hsub (Set.subset_inter (hpar_strict.trans hstrict_nash) hpar_int),
      Set.Subset.antisymm ((Set.inter_subset_inter_left _ hstrict_nash).trans hsub)
        (Set.subset_inter hpar_strict hpar_int)⟩
  rintro zBar ⟨hzN, hzInt⟩
  let PBar := selfConfMatrix P zBar
  have hPBar_sto := selfConfMatrix_mem_rowStochastic hSto (interiorCube_subset_selfConfCube hzInt)
  have hPBar_irr := selfConfMatrix_isIrreducible hIrr hzInt
  have hπBar : centralityVec PBar = socialPowerVec P zBar :=
    (centralityVec_unique hPBar_sto hPBar_irr (socialPowerVec_pos hSto hIrr hzInt)
      (sum_socialPowerVec hSto hIrr hzInt)
      (vecMul_selfConfMatrix_socialPowerVec hSto hIrr hzInt)).symm
  have h0N_bar : (0 : V → ℝ) ∈ nashEqSet PBar σSq := by
    rw [mem_nashEqSet_iff, isNashEq_iff]
    refine ⟨mem_selfConfCube_iff.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun i a ha ↦ ?_⟩
    let zHat := Function.update (0 : V → ℝ) i a
    let z_a := Function.update zBar i (zBar i + (1 - zBar i) * a)
    have h0_int : (0 : V → ℝ) ∈ interiorCube V :=
      mem_interiorCube_iff.mpr fun _ ↦ ⟨le_rfl, zero_lt_one⟩
    have hv0 : estVariance PBar σSq 0 i = estVariance P σSq zBar i := by
      rw [estVariance_eq_commonCost PBar σSq h0_int i, commonCost_eq_sum_socialPowerVec,
        socialPowerVec_zero hPBar_sto hPBar_irr, hπBar, ← commonCost_eq_sum_socialPowerVec,
        ← estVariance_eq_commonCost P σSq hzInt i]
    have hza_range : 0 ≤ zBar i + (1 - zBar i) * a ∧ zBar i + (1 - zBar i) * a ≤ 1 := by
      have hzbi := mem_interiorCube_iff.mp hzInt i
      exact ⟨by nlinarith [hzbi.1, hzbi.2, ha.1], by nlinarith [hzbi.1, hzbi.2, ha.2]⟩
    have hNash_za := ((isNashEq_iff P σSq zBar).mp (mem_nashEqSet_iff.mp hzN)).2 i _ hza_range
    rw [hv0]
    refine hNash_za.trans_eq ?_
    by_cases ha1 : a = 1
    · subst ha1
      have hi1 : i ∈ stubbornSet zHat := by simp [zHat, mem_stubbornSet_iff]
      have hza1 : i ∈ stubbornSet z_a := by rw [mem_stubbornSet_iff]; simp [z_a]
      rw [estVariance_of_mem_stubbornSet P σSq hza1, estVariance_of_mem_stubbornSet PBar σSq hi1]
    · have ha_ico : a ∈ Set.Ico (0 : ℝ) 1 := ⟨ha.1, lt_of_le_of_ne ha.2 ha1⟩
      have hzHat_int : zHat ∈ interiorCube V := mem_interiorCube_iff.mpr fun j ↦ by
        by_cases hj : j = i
        · subst hj; simpa [zHat] using ha_ico
        · simp [zHat, hj]
      have hza_int : z_a ∈ interiorCube V := mem_interiorCube_iff.mpr fun j ↦ by
        by_cases hj : j = i
        · subst hj
          have hzi := mem_interiorCube_iff.mp hzInt j
          simp only [z_a, Function.update_self]
          exact ⟨by nlinarith [hzi.1, hzi.2, ha_ico.1], by nlinarith [hzi.2, ha_ico.2]⟩
        · simpa [z_a, hj] using mem_interiorCube_iff.mp hzInt j
      have h1z_eq : ∀ j : V, 1 - z_a j = (1 - zBar j) * (1 - zHat j) := fun j ↦ by
        by_cases hj : j = i
        · subst hj; simp [z_a, zHat]; ring
        · simp [z_a, zHat, hj]
      have hγ_eq : gammaScale P z_a = gammaScale P zBar * gammaScale PBar zHat := by
        calc gammaScale P z_a
            = ∑ j : V, centralityVec P j / (1 - z_a j) := gammaScale_def P z_a
          _ = ∑ j : V, gammaScale P zBar * (centralityVec PBar j / (1 - zHat j)) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [hπBar, socialPowerVec_def, h1z_eq j]
              have hγ0 := (gammaScale_pos hSto hIrr hzInt).ne'
              have h1zb := sub_ne_zero.mpr (mem_interiorCube_iff.mp hzInt j).2.ne'
              have h1zh := sub_ne_zero.mpr (mem_interiorCube_iff.mp hzHat_int j).2.ne'
              field_simp [hγ0, h1zb, h1zh]
          _ = gammaScale P zBar * gammaScale PBar zHat := by
              rw [← Finset.mul_sum, ← gammaScale_def]
      have hsp_eq : socialPowerVec P z_a = socialPowerVec PBar zHat := by
        ext j
        rw [socialPowerVec_def, socialPowerVec_def, hπBar, socialPowerVec_def, h1z_eq j, hγ_eq]
        have hγ0 := (gammaScale_pos hSto hIrr hzInt).ne'
        have hγh := (gammaScale_pos hPBar_sto hPBar_irr hzHat_int).ne'
        have h1zb := sub_ne_zero.mpr (mem_interiorCube_iff.mp hzInt j).2.ne'
        have h1zh := sub_ne_zero.mpr (mem_interiorCube_iff.mp hzHat_int j).2.ne'
        field_simp [hγ0, hγh, h1zb, h1zh]
      rw [estVariance_eq_commonCost P σSq hza_int i, commonCost_eq_sum_socialPowerVec, hsp_eq,
        ← commonCost_eq_sum_socialPowerVec, ← estVariance_eq_commonCost PBar σSq hzHat_int i]
  have hopt : socialPowerVec P zBar = optWeights σSq := by
    rw [← hπBar]; exact socialPowerVec_eq_optWeights_of_zero_nash hPBar_sto hPBar_irr hσ h0N_bar
  exact (socialPowerVec_eq_optWeights_iff hSto hIrr hσ hzInt).mp hopt

private lemma reflTransGen_selfConfMatrix_of_restricted [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} {z : V → ℝ} (hz : z ∈ selfConfCube V) {u v : stubbornSet z}
    (hadj : (restrictedDigraph P.supportDigraph (stubbornSet z)).Adj u v) :
    ReflTransGen (selfConfMatrix P (Function.update z u.1 0)).supportDigraph.Adj u.1 v.1 := by
  let z' := Function.update z u.1 0
  rw [restrictedDigraph_adj_iff_isWalk] at hadj
  rcases hadj with ⟨hne, γ, hw, hhd, hgl, hinter⟩
  have hwalk' : ∀ (l : List V) (a b : V), l.IsChain P.supportDigraph.Adj →
      l.head? = some a → l.getLast? = some b →
      (∀ m (_ : m + 1 < l.length), z' (l[m]'(by omega)) < 1) →
      ReflTransGen (selfConfMatrix P z').supportDigraph.Adj a b := fun l ↦ by
    induction l with
    | nil => intro _ _ _ h1 _; simp at h1
    | cons x xs ih =>
      intro a b hc hhd1 hgl1 hlt
      simp only [List.head?_cons, Option.some.injEq] at hhd1
      subst hhd1
      cases xs with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hgl1
        subst hgl1
        exact .refl
      | cons y ys =>
        simp only [List.isChain_cons_cons] at hc
        have hzx : z' x < 1 := hlt 0 (by simp)
        have hzx_nn : 0 ≤ z' x := by
          by_cases hxu : x = u.1
          · subst hxu; simp [z']
          · simp only [z', Function.update_of_ne hxu]; exact (mem_selfConfCube_iff.mp hz x).1
        have hWx : 0 < selfConfMatrix P z' x y := by
          by_cases hxy : x = y
          · subst hxy; rw [selfConfMatrix_apply_self]; linarith [mul_pos (sub_pos.mpr hzx) hc.1]
          · rw [selfConfMatrix_apply_of_ne _ _ hxy]; exact mul_pos (sub_pos.mpr hzx) hc.1
        exact .head hWx (ih y b hc.2 rfl (by simpa using hgl1) fun m hm ↦ by
          simpa using hlt (m + 1) (by simp at hm ⊢; omega))
  refine hwalk' γ u.1 v.1 hw.2 hhd hgl fun m hm ↦ ?_
  by_cases hm0 : m = 0
  · subst hm0
    have h0 : γ[0]'(by omega) = u.1 := by
      cases γ with | nil => simp at hm | cons x xs => simpa using Option.some.inj hhd
    rw [h0]; simp [z']
  · have hnotS := hinter m (Nat.pos_of_ne_zero hm0) hm
    by_cases hmu : γ[m]'(by omega) = u.1
    · rw [hmu]; simp [z']
    · simp only [z', Function.update_of_ne hmu]
      exact lt_of_le_of_ne (mem_selfConfCube_iff.mp hz _).2 (mem_stubbornSet_iff.not.mp hnotS)

/-- **Theorem 2**: Under `[Nontrivial V]`, every boundary Nash
equilibrium (`S(z) ≠ ∅`) is non-strict, has at least two stubborn agents, has equal variance across
all stubborn agents, and induces a directed ring `G_P[S(z)]`. -/
theorem boundary_nashEq_props [Fintype V] [DecidableEq V] [Nontrivial V]
    {P : Matrix V V ℝ} (hSto : P ∈ Matrix.rowStochastic ℝ V) (hIrr : P.IsIrreducible)
    (hAp : P.IsAperiodic) {σSq : V → ℝ} (hσ : ∀ j, 0 < σSq j) {z : V → ℝ}
    (hzN : z ∈ nashEqSet P σSq) (hSne : (stubbornSet z).Nonempty) :
    z ∉ strictNashEqSet P σSq ∧
      2 ≤ (stubbornSet z).ncard ∧
      (∀ i ∈ stubbornSet z, ∀ j ∈ stubbornSet z, σSq i = σSq j) ∧
      ∀ [Fintype (stubbornSet z)],
        IsDirectedRing (restrictedDigraph P.supportDigraph (stubbornSet z)) := by
  classical
  have hz := ((isNashEq_iff P σSq z).mp (mem_nashEqSet_iff.mp hzN)).1
  have hbr := isNashEq_iff_forall_mem_bestResponseSet.mp (mem_nashEqSet_iff.mp hzN)
  have hcard2 : 2 ≤ (stubbornSet z).ncard := by
    have hpos := (Set.ncard_pos (Set.toFinite _)).mpr hSne
    by_contra hlt
    obtain ⟨i, hiS⟩ := (Set.ncard_eq_one (s := stubbornSet z)).mp (by omega)
    have hSe : otherStubbornSet z i = ∅ := by
      ext j; rw [mem_otherStubbornSet_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hji, hjS⟩
      have : j ∈ stubbornSet z := hjS
      rw [hiS, Set.mem_singleton_iff] at this
      exact hji this
    have hbrm := bestResponseSet_eq_singleton_of_otherStubbornSet_eq_empty hSto hIrr hσ hz i hSe
    have hzi1 : z i = 1 := mem_stubbornSet_iff.mp (by rw [hiS]; exact rfl)
    have h1_mem : (1 : ℝ) ∈ bestResponseSet P σSq z i := hzi1 ▸ hbr i
    rw [hbrm.1, Set.mem_singleton_iff] at h1_mem
    linarith [hbrm.2.2]
  have heq_var : ∀ i ∈ stubbornSet z, ∀ j ∈ stubbornSet z, σSq i = σSq j := by
    let Sfin := (stubbornSet z).toFinset
    have hSfin_ne : Sfin.Nonempty := Set.toFinset_nonempty.mpr hSne
    obtain ⟨m, hmS, hm_max⟩ := Finset.exists_max_image Sfin σSq hSfin_ne
    have hm_stub : m ∈ stubbornSet z := Set.mem_toFinset.mp hmS
    have hle_m : ∀ k ∈ stubbornSet z, σSq k ≤ σSq m := fun k hk ↦
      hm_max k (Set.mem_toFinset.mpr hk)
    suffices hconst : ∀ k ∈ stubbornSet z, σSq k = σSq m from
      fun i hi j hj ↦ (hconst i hi).trans (hconst j hj).symm
    intro k hk
    by_contra hne
    have hlt_k : σSq k < σSq m := lt_of_le_of_ne (hle_m k hk) hne
    let D := restrictedDigraph P.supportDigraph (stubbornSet z)
    have hDconn := restrictedDigraph_isStronglyConnected
      hIrr.isStronglyConnected_supportDigraph (stubbornSet z)
    have hstep : ∀ {a b : stubbornSet z}, ReflTransGen D.Adj a b →
        σSq a.1 = σSq m → σSq b.1 < σSq m →
        ∃ u v : stubbornSet z, D.Adj u v ∧ σSq u.1 = σSq m ∧ σSq v.1 < σSq m := by
      intro a b hab ha hb
      induction hab using ReflTransGen.head_induction_on with
      | refl => linarith
      | @head x y hxy _ ih =>
        by_cases hvy : σSq y.1 = σSq m
        · exact ih hvy
        · exact ⟨x, y, hxy, ha, lt_of_le_of_ne (hle_m y.1 y.2) hvy⟩
    obtain ⟨u, v, huv, hu_eq, hv_lt⟩ := hstep (hDconn ⟨m, hm_stub⟩ ⟨k, hk⟩) rfl hlt_k
    have huv_ne : u ≠ v := (restrictedDigraph_isLoopless _ _).ne_of_adj huv
    have hv_other : v.1 ∈ otherStubbornSet z u.1 :=
      ⟨fun hvu ↦ huv_ne (Subtype.ext hvu.symm), mem_stubbornSet_iff.mp v.2⟩
    have hSne_u : (otherStubbornSet z u.1).Nonempty := ⟨v.1, hv_other⟩
    have hmax_u : ∀ ℓ ∈ otherStubbornSet z u.1, σSq ℓ ≤ σSq u.1 := fun ℓ hℓ ↦
      hu_eq ▸ hle_m ℓ (mem_stubbornSet_iff.mpr hℓ.2)
    have h1_mem : (1 : ℝ) ∈ bestResponseSet P σSq z u.1 := (mem_stubbornSet_iff.mp u.2) ▸ hbr u.1
    have htfae := one_mem_bestResponseSet_tfae hSto hIrr hAp hσ hz hSne_u hmax_u
    have h3 := (htfae.out 1 3).mp h1_mem
    obtain ⟨j, _, _, huniq, hj_eq⟩ := h3 0 ⟨le_rfl, zero_lt_one⟩
    have hvj : v.1 = j := huniq v.1 hv_other (reflTransGen_selfConfMatrix_of_restricted hz huv)
    linarith [hvj ▸ hu_eq ▸ hj_eq]
  have hnot_strict : z ∉ strictNashEqSet P σSq := by
    obtain ⟨i, hiS⟩ := hSne
    obtain ⟨k, hkS, hki⟩ : ∃ k ∈ stubbornSet z, k ≠ i := by
      have hne : (stubbornSet z \ {i}).Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
        have hle1 := Set.ncard_le_ncard hempty (Set.toFinite {i})
        rw [Set.ncard_singleton] at hle1
        omega
      obtain ⟨k, hk, hkn⟩ := hne
      exact ⟨k, hk, fun h ↦ hkn h⟩
    have htfae := one_mem_bestResponseSet_tfae hSto hIrr hAp hσ hz
      ⟨k, hki, mem_stubbornSet_iff.mp hkS⟩ (fun ℓ hℓ ↦ (heq_var ℓ hℓ.2 i hiS).le)
    have hIcc := (htfae.out 1 2).mp ((mem_stubbornSet_iff.mp hiS) ▸ hbr i)
    intro hstrict
    have hsing := isStrictNashEq_iff_forall_bestResponseSet_eq_singleton.mp
      (mem_strictNashEqSet_iff.mp hstrict) i
    rw [hIcc, mem_stubbornSet_iff.mp hiS] at hsing
    exact zero_ne_one (show (0 : ℝ) ∈ ({1} : Set ℝ) from by
      rw [← hsing]; exact ⟨le_rfl, zero_le_one⟩)
  refine ⟨hnot_strict, hcard2, heq_var, ?_⟩
  intro _
  let D := restrictedDigraph P.supportDigraph (stubbornSet z)
  have hDconn := restrictedDigraph_isStronglyConnected
    hIrr.isStronglyConnected_supportDigraph (stubbornSet z)
  have hNontriv_S : Nontrivial (stubbornSet z) := by
    rw [← Fintype.one_lt_card_iff_nontrivial]
    have hnc : Fintype.card (stubbornSet z) = (stubbornSet z).ncard := by simp
    omega
  have hout : ∀ u : stubbornSet z, D.outDegree u = 1 := fun u ↦ by
    obtain ⟨v, hvu⟩ := exists_ne u
    have hex_adj : ∃ w : stubbornSet z, D.Adj u w :=
      (ReflTransGen.cases_head (hDconn u v)).elim (fun h ↦ absurd h hvu.symm)
        fun ⟨w, huw, _⟩ ↦ ⟨w, huw⟩
    obtain ⟨w₀, hw₀⟩ := hex_adj
    have hw_other : ∀ w : stubbornSet z, D.Adj u w → w.1 ∈ otherStubbornSet z u.1 := fun w hw ↦
      ⟨fun hwu ↦ (restrictedDigraph_isLoopless _ _).ne_of_adj hw (Subtype.ext hwu.symm), w.2⟩
    have htfae := one_mem_bestResponseSet_tfae hSto hIrr hAp hσ hz ⟨w₀.1, hw_other w₀ hw₀⟩
      (fun ℓ hℓ ↦ (heq_var ℓ hℓ.2 u.1 u.2).le)
    have h3 := (htfae.out 1 3).mp ((mem_stubbornSet_iff.mp u.2) ▸ hbr u.1)
    obtain ⟨j, _, _, huniq, _⟩ := h3 0 ⟨le_rfl, zero_lt_one⟩
    have huniv : D.outNeighborSet u = {w₀} := by
      ext w
      simp only [Digraph.mem_outNeighborSet_iff, Set.mem_singleton_iff]
      refine ⟨fun hw ↦ Subtype.ext ((huniq w.1 (hw_other w hw)
        (reflTransGen_selfConfMatrix_of_restricted hz hw)).trans
        (huniq w₀.1 (hw_other w₀ hw₀)
          (reflTransGen_selfConfMatrix_of_restricted hz hw₀)).symm), fun heq ↦ heq ▸ hw₀⟩
    rw [Digraph.outDegree_eq_ncard, huniv, Set.ncard_singleton]
  have hin_ge1 : ∀ u : stubbornSet z, 1 ≤ D.inDegree u := fun u ↦ by
    obtain ⟨v, hvu⟩ := exists_ne u
    obtain ⟨w, hwu⟩ : ∃ w : stubbornSet z, D.Adj w u := by
      cases hDconn v u with
      | refl => exact absurd rfl hvu
      | tail _ hwu => exact ⟨_, hwu⟩
    exact Digraph.inDegree_pos_iff.mpr ⟨w, hwu⟩
  have hsum_in : ∑ u : stubbornSet z, D.inDegree u = ∑ _ : stubbornSet z, (1 : ℕ) := by
    rw [← Digraph.sum_outDegree_eq_sum_inDegree]
    exact Finset.sum_congr rfl fun u _ ↦ hout u
  have hin : ∀ u : stubbornSet z, D.inDegree u = 1 := fun u ↦ by
    have hdiff : ∑ v : stubbornSet z, (D.inDegree v - 1) = 0 := by
      have h1 : ∀ v ∈ Finset.univ, 1 ≤ D.inDegree v := fun v _ ↦ hin_ge1 v
      rw [← Int.natCast_inj, Nat.cast_sum, Nat.cast_zero]
      have hsub_cast :
          ∑ v : stubbornSet z, ((D.inDegree v - 1 : ℕ) : ℤ) =
            ∑ v : stubbornSet z, ((D.inDegree v : ℤ) - 1) :=
        Finset.sum_congr rfl fun v _ ↦ by rw [Nat.cast_sub (hin_ge1 v), Nat.cast_one]
      have hsum' : (∑ v : stubbornSet z, (D.inDegree v : ℤ)) = ∑ _ : stubbornSet z, (1 : ℤ) := by
        exact_mod_cast hsum_in
      rw [hsub_cast, Finset.sum_sub_distrib, hsum', sub_self]
    have hu0 := Finset.sum_eq_zero_iff.mp hdiff u (Finset.mem_univ u)
    have hge := hin_ge1 u
    omega
  exact ⟨fun u ↦ ⟨hin u, hout u⟩, hDconn⟩

/-- **Corollary 1**: Under `[Nontrivial V]`, the strict Nash
equilibria coincide with `Z*`, and when agent variances are pairwise distinct, `N = N* = Z*`. -/
theorem strictNashEqSet_eq_paretoSet [Fintype V] [DecidableEq V] [Nontrivial V]
    {P : Matrix V V ℝ} (hSto : P ∈ Matrix.rowStochastic ℝ V) (hIrr : P.IsIrreducible)
    (hAp : P.IsAperiodic) {σSq : V → ℝ} (hσ : ∀ j, 0 < σSq j) :
    strictNashEqSet P σSq = paretoSet P σSq ∧
      (Function.Injective σSq → nashEqSet P σSq = paretoSet P σSq) := by
  have hInt := nashEqSet_inter_interiorCube_eq_paretoSet hSto hIrr hAp hσ
  have hStrict : strictNashEqSet P σSq = paretoSet P σSq := by
    rw [← hInt.2]
    refine Set.Subset.antisymm (fun z hz ↦ ⟨hz, ?_⟩) Set.inter_subset_left
    by_contra hnot
    have hSne : (stubbornSet z).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      exact hnot (mem_interiorCube_iff_selfConf_and_stubbornSet_empty.mpr
        ⟨((isStrictNashEq_iff P σSq z).mp (mem_strictNashEqSet_iff.mp hz)).1, hempty⟩)
    exact (boundary_nashEq_props hSto hIrr hAp hσ hz.isNashEq hSne).1 hz
  refine ⟨hStrict, fun hinj ↦ ?_⟩
  rw [← hInt.1]
  refine Set.Subset.antisymm (fun z hz ↦ ⟨hz, ?_⟩) Set.inter_subset_left
  by_contra hnot
  have hSne : (stubbornSet z).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    exact hnot (mem_interiorCube_iff_selfConf_and_stubbornSet_empty.mpr
      ⟨((isNashEq_iff P σSq z).mp (mem_nashEqSet_iff.mp hz)).1, hempty⟩)
  have hB := boundary_nashEq_props hSto hIrr hAp hσ hz hSne
  obtain ⟨i, hi, j, hj, hij⟩ :=
    (Set.one_lt_ncard (Set.toFinite _)).mp (by omega : 1 < (stubbornSet z).ncard)
  exact hij (hinj (hB.2.2.1 i hi j hj))

/-- **Corollary 2**: If `G_P` is undirected (symmetric), then
`|S(z)| = 2` for every non-strict Nash equilibrium `z`. -/
theorem stubbornSet_ncard_eq_two_of_isSymmetric [Fintype V] [DecidableEq V] [Nontrivial V]
    {P : Matrix V V ℝ} (hSto : P ∈ Matrix.rowStochastic ℝ V) (hIrr : P.IsIrreducible)
    (hAp : P.IsAperiodic) {σSq : V → ℝ} (hσ : ∀ j, 0 < σSq j)
    (hsym : P.supportDigraph.IsSymmetric) {z : V → ℝ}
    (hz : z ∈ nashEqSet P σSq \ strictNashEqSet P σSq) :
    (stubbornSet z).ncard = 2 := by
  classical
  have hInt := nashEqSet_inter_interiorCube_eq_paretoSet hSto hIrr hAp hσ
  have hnotInt : z ∉ interiorCube V := fun hzInt ↦ by
    have hz_par : z ∈ paretoSet P σSq := by rw [← hInt.1]; exact ⟨hz.1, hzInt⟩
    have hz_str : z ∈ strictNashEqSet P σSq := by
      have : z ∈ strictNashEqSet P σSq ∩ interiorCube V := hInt.2.symm ▸ hz_par
      exact this.1
    exact hz.2 hz_str
  have hSne : (stubbornSet z).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    exact hnotInt (mem_interiorCube_iff_selfConf_and_stubbornSet_empty.mpr
      ⟨((isNashEq_iff P σSq z).mp (mem_nashEqSet_iff.mp hz.1)).1, hempty⟩)
  have hB := boundary_nashEq_props hSto hIrr hAp hσ hz.1 hSne
  have hlt3 : (stubbornSet z).ncard < 3 := by
    rw [← Set.fintypeCard_eq_ncard (stubbornSet z)]
    by_contra hge3
    push Not at hge3
    exact not_isDirectedRing_of_isLoopless_of_isSymmetric_of_three_le_card
      (restrictedDigraph_isLoopless P.supportDigraph (stubbornSet z))
      (restrictedDigraph_isSymmetric hsym (stubbornSet z)) hge3 hB.2.2.2
  omega

/-- **Proposition 6**: Every `z ∈ [0, 1]^V` with `|S(z)| = 2` whose two
stubborn agents attain the global minimum variance `σ_j^2 ≤ σ_i^2` is a non-strict Nash
equilibrium. -/
theorem mem_nashEqSet_sdiff_strict_of_ncard_eq_two [Fintype V] [DecidableEq V] [Nonempty V]
    {P : Matrix V V ℝ} (hSto : P ∈ Matrix.rowStochastic ℝ V) (hIrr : P.IsIrreducible)
    (hAp : P.IsAperiodic) {σSq : V → ℝ} (hσ : ∀ j, 0 < σSq j) {z : V → ℝ}
    (hz : z ∈ selfConfCube V) (hcard : (stubbornSet z).ncard = 2)
    (hmin : ∀ j ∈ stubbornSet z, ∀ i : V, σSq j ≤ σSq i) :
    z ∈ nashEqSet P σSq \ strictNashEqSet P σSq := by
  obtain ⟨k, ℓ, hkl, hS_eq⟩ := (Set.ncard_eq_two (s := stubbornSet z)).mp hcard
  have hkS : k ∈ stubbornSet z := by rw [hS_eq]; exact Set.mem_insert k {ℓ}
  have hℓS : ℓ ∈ stubbornSet z := by rw [hS_eq]; exact Set.mem_insert_of_mem k rfl
  have h_eq : σSq k = σSq ℓ := le_antisymm (hmin k hkS ℓ) (hmin ℓ hℓS k)
  have hbr : ∀ i : V, z i ∈ bestResponseSet P σSq z i := fun i ↦ by
    by_cases hiS : i ∈ stubbornSet z
    · have hi_mem : i = k ∨ i = ℓ := by rw [hS_eq] at hiS; simpa using hiS
      obtain ⟨j, hjS, hji⟩ : ∃ j ∈ stubbornSet z, j ≠ i := by
        rcases hi_mem with rfl | rfl
        · exact ⟨ℓ, hℓS, hkl.symm⟩
        · exact ⟨k, hkS, hkl⟩
      have hother_sing : otherStubbornSet z i = {j} := by
        ext w
        rw [mem_otherStubbornSet_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hwi, hwS⟩
          change w ∈ stubbornSet z at hwS
          have hw' : w = k ∨ w = ℓ := by rw [hS_eq] at hwS; simpa using hwS
          have hj' : j = k ∨ j = ℓ := by rw [hS_eq] at hjS; simpa using hjS
          rcases hi_mem with rfl | rfl <;> rcases hj' with rfl | rfl <;>
            rcases hw' with rfl | rfl <;> tauto
        · rintro rfl; exact ⟨hji, mem_stubbornSet_iff.mp hjS⟩
      rw [mem_stubbornSet_iff.mp hiS, mem_bestResponseSet_iff]
      refine ⟨⟨zero_le_one, le_rfl⟩, fun b hb ↦ ?_⟩
      by_cases hb1 : b = 1
      · subst hb1; exact le_rfl
      · have hstub_b : stubbornSet (Function.update z i b) = {j} := by
          rw [stubbornSet_update_of_lt_one z i (lt_of_le_of_ne hb.2 hb1), hother_sing]
        rw [estVariance_eq_of_singleton_stubborn hSto hIrr hAp σSq (update_mem_selfConfCube hz i hb)
          hstub_b i, estVariance_of_mem_stubbornSet P σSq (by simp [mem_stubbornSet_iff])]
        have hj' : j = k ∨ j = ℓ := by rw [hS_eq] at hjS; simpa using hjS
        rcases hi_mem with rfl | rfl <;> rcases hj' with rfl | rfl <;> simp [h_eq]
    · have hother_eq : otherStubbornSet z i = stubbornSet z := by
        ext m; rw [mem_otherStubbornSet_iff, mem_stubbornSet_iff]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun hmi ↦ hiS (hmi ▸ h), h⟩⟩
      have hSne : (otherStubbornSet z i).Nonempty := ⟨k, by rw [hother_eq]; exact hkS⟩
      have hzi_ico : z i ∈ Set.Ico (0 : ℝ) 1 :=
        ⟨(mem_selfConfCube_iff.mp hz i).1,
          lt_of_le_of_ne (mem_selfConfCube_iff.mp hz i).2 (mem_stubbornSet_iff.not.mp hiS)⟩
      rcases bestResponseSet_cases_of_le_of_otherStubbornSet_nonempty hSto hIrr hAp hσ hz hSne
        (fun j hj ↦ hmin j (hother_eq ▸ hj) i) with h | h
      · rw [h]; exact hzi_ico
      · rw [h]; exact ⟨hzi_ico.1, hzi_ico.2.le⟩
  have hzN : z ∈ nashEqSet P σSq :=
    mem_nashEqSet_iff.mpr (isNashEq_iff_forall_mem_bestResponseSet.mpr hbr)
  have _ : Nontrivial V := ⟨⟨k, ℓ, hkl⟩⟩
  exact ⟨hzN, (boundary_nashEq_props hSto hIrr hAp hσ hzN ⟨k, hkS⟩).1⟩

end NashEquilibriumCharacterization

end Papers.arxiv_2506_18195
