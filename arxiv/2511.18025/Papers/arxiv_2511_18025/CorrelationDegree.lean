module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifan Luo, Meng Zhang, Jin Xu, Junting
   Chen, Jianwei Huang, "Correlated-Sequence Differential Privacy", arXiv:2511.18025 (v1),
   https://arxiv.org/abs/2511.18025, DOI: https://doi.org/10.1109/ICCCN65249.2025.11133721.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.TotalVariationAmplification
public import Papers.arxiv_2511_18025.Preliminaries
public import Papers.arxiv_2511_18025.CSDP
public import Papers.arxiv_2511_18025.CSDPGeneralization

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Correlation Degree and Aged Correlation Distance (Section V.A, Definitions 7 and 9)

This module formalizes Definitions 7 (`def:k`) and 9 (`def:tvk`) of Luo, Zhang, Xu, Chen, and
Huang, *Correlated-Sequence Differential Privacy* (`arXiv:2511.18025v1`), under standard Lean
axioms:

- `condAgedPMF`, `subsetSliceMarginal`, `condSubsetAgedPMF`, `splitSubsetEquiv`, and
  `franMechanism_condOutput_eq_condAgedPMF`.
- `HasCorrelationDegree`, together with the trivial universal bound `hasCorrelationDegree_univ`
  ($k = s$) and the independent-sources reduction
  `hasCorrelationDegree_one_of_hasIndependentSources` ($k = 1$).
- `agedCorrDist` ($\Delta_k(\pi, A_t)$) and `familyAgedCorrDist` ($\Delta_k(\Lambda, A_t)$) with
  bounds and singleton identity.
-/

public section

namespace Papers.arxiv_2511_18025

open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators ENNReal

section CorrelationDegree

variable {𝒳 : Type*} {s T : ℕ}

/-- Conditional distribution of the aged snapshot `franAgedSnapshot t A hA X` given $X_t = x_t$. -/
noncomputable def condAgedPMF (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (A : Fin s → ℕ)
    (hA : ∀ i, A i ≤ t.1) (x_t : Fin s → 𝒳) (hx : sliceMarginal π t x_t ≠ 0) :
    PMF (Fin s → 𝒳) :=
  (condDatabasePMF π t x_t hx).map (franAgedSnapshot t A hA)

/-- Unfolding formula for `condAgedPMF`. -/
lemma condAgedPMF_def (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (A : Fin s → ℕ)
    (hA : ∀ i, A i ≤ t.1) (x_t : Fin s → 𝒳) (hx : sliceMarginal π t x_t ≠ 0) :
    condAgedPMF π t A hA x_t hx = (condDatabasePMF π t x_t hx).map (franAgedSnapshot t A hA) :=
  by rfl

/-- Pointwise evaluation formula for `condAgedPMF`. -/
@[simp, grind =]
lemma condAgedPMF_apply (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (A : Fin s → ℕ)
    (hA : ∀ i, A i ≤ t.1) (x_t : Fin s → 𝒳) (hx : sliceMarginal π t x_t ≠ 0)
    (z : Fin s → 𝒳) :
    condAgedPMF π t A hA x_t hx z =
      ∑' X : Fin T → Fin s → 𝒳,
        {Y : Fin T → Fin s → 𝒳 | franAgedSnapshot t A hA Y = z}.indicator
          (condDatabasePMF π t x_t hx) X := by
  classical
  rw [condAgedPMF_def, PMF.map_apply]
  refine tsum_congr fun X ↦ ?_
  by_cases hX : franAgedSnapshot t A hA X = z
  · simp [hX]
  · simp [hX, Ne.symm hX]

/-- Conditional output law of FRAN in terms of `condAgedPMF`. -/
theorem franMechanism_condOutput_eq_condAgedPMF [Countable 𝒳] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] {d : ℕ} (π : PMF (Fin T → Fin s → 𝒳))
    (f : (Fin s → 𝒳) → (Fin d → ℝ)) (Δ ε_C : ℝ) (t : Fin T) (A : Fin s → ℕ)
    (hA : ∀ i, A i ≤ t.1) (x_t : Fin s → 𝒳) (hx : sliceMarginal π t x_t ≠ 0) :
    condMechanismOutput π (franMechanism f Δ ε_C t A hA) t x_t hx =
      (condAgedPMF π t A hA x_t hx).toMeasure.bind (laplaceMechanism f Δ ε_C) := by
  rw [franMechanism_condOutput_eq_bind, condAgedPMF_def]

/-- Marginal PMF of the $K$-subsnapshot `(i : K) ↦ X t i.1` at slot $t$ under $\pi$. -/
noncomputable def subsetSliceMarginal (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T)
    (K : Finset (Fin s)) : PMF ((i : K) → 𝒳) :=
  π.map fun X (i : K) ↦ X t i.1

/-- Unfolding formula for `subsetSliceMarginal`. -/
lemma subsetSliceMarginal_def (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (K : Finset (Fin s)) :
    subsetSliceMarginal π t K = π.map fun X (i : K) ↦ X t i.1 := by rfl

/-- Pointwise evaluation formula for `subsetSliceMarginal`. -/
@[simp, grind =]
lemma subsetSliceMarginal_apply (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T)
    (K : Finset (Fin s)) (x_K : (i : K) → 𝒳) :
    subsetSliceMarginal π t K x_K =
      ∑' X : Fin T → Fin s → 𝒳,
        {Y : Fin T → Fin s → 𝒳 | (fun i : K ↦ Y t i.1) = x_K}.indicator π X := by
  classical
  rw [subsetSliceMarginal_def, PMF.map_apply]
  refine tsum_congr fun X ↦ ?_
  by_cases hX : (fun i : K ↦ X t i.1) = x_K
  · simp [hX]
  · simp [hX, Ne.symm hX]

/-- Full-slice marginal support implies subset-slice marginal support. -/
lemma subsetSliceMarginal_ne_zero_of_sliceMarginal_ne_zero (π : PMF (Fin T → Fin s → 𝒳))
    (t : Fin T) (K : Finset (Fin s)) {x_t : Fin s → 𝒳} (hx : sliceMarginal π t x_t ≠ 0) :
    subsetSliceMarginal π t K (fun i : K ↦ x_t i.1) ≠ 0 := by
  intro h0
  apply hx
  rw [← le_zero_iff, ← h0, sliceMarginal_apply, subsetSliceMarginal_apply]
  refine tsum_le_tsum fun X ↦ ?_
  by_cases hX : X t = x_t
  · have hXK : (fun i : K ↦ X t i.1) = fun i : K ↦ x_t i.1 := by ext i; exact congrFun hX i.1
    rw [Set.indicator_of_mem hX, Set.indicator_of_mem hXK]
  · rw [Set.indicator_of_notMem hX]
    exact zero_le

private lemma condSubsetAgedPMF_sum (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (A : Fin s → ℕ)
    (hA : ∀ i, A i ≤ t.1) (K : Finset (Fin s)) (x_K : (i : K) → 𝒳)
    (hx : subsetSliceMarginal π t K x_K ≠ 0) :
    HasSum (fun z_K : (i : K) → 𝒳 ↦
      (∑' X : Fin T → Fin s → 𝒳,
        {Y : Fin T → Fin s → 𝒳 |
          (fun i : K ↦ Y t i.1) = x_K ∧
            (fun i : K ↦ Y (franAgedIndex t A hA i.1) i.1) = z_K}.indicator π X) /
        subsetSliceMarginal π t K x_K) 1 := by
  refine CompleteLattice.summable.hasSum_iff.mpr ?_
  have hm_top : subsetSliceMarginal π t K x_K ≠ ⊤ := (subsetSliceMarginal π t K).apply_ne_top x_K
  simp_rw [div_eq_mul_inv]
  rw [ENNReal.tsum_mul_right, tsum_comm]
  have hinner : ∀ X : Fin T → Fin s → 𝒳,
      (∑' z_K : (i : K) → 𝒳,
        {Y : Fin T → Fin s → 𝒳 |
          (fun i : K ↦ Y t i.1) = x_K ∧
            (fun i : K ↦ Y (franAgedIndex t A hA i.1) i.1) = z_K}.indicator π X) =
        {Y : Fin T → Fin s → 𝒳 | (fun i : K ↦ Y t i.1) = x_K}.indicator π X := fun X ↦ by
    rw [tsum_eq_single (fun i : K ↦ X (franAgedIndex t A hA i.1) i.1)]
    · by_cases hX : (fun i : K ↦ X t i.1) = x_K
      · rw [Set.indicator_of_mem (show _ ∧ _ from ⟨hX, rfl⟩), Set.indicator_of_mem hX]
      · rw [Set.indicator_of_notMem (fun (h : _ ∧ _) ↦ hX h.1), Set.indicator_of_notMem hX]
    · intro z hz
      exact Set.indicator_of_notMem (fun (h : _ ∧ _) ↦ hz h.2.symm) _
  simp_rw [hinner, ← subsetSliceMarginal_apply]
  exact ENNReal.mul_inv_cancel hx hm_top

/-- Conditional PMF of the aged $K$-subsnapshot given $(X_t^{(i)})_{i \in K} = x_K$. -/
noncomputable def condSubsetAgedPMF (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T)
    (A : Fin s → ℕ) (hA : ∀ i, A i ≤ t.1) (K : Finset (Fin s)) (x_K : (i : K) → 𝒳)
    (hx : subsetSliceMarginal π t K x_K ≠ 0) : PMF ((i : K) → 𝒳) :=
  ⟨fun z_K ↦
    (∑' X : Fin T → Fin s → 𝒳,
      {Y : Fin T → Fin s → 𝒳 |
        (fun i : K ↦ Y t i.1) = x_K ∧
          (fun i : K ↦ Y (franAgedIndex t A hA i.1) i.1) = z_K}.indicator π X) /
      subsetSliceMarginal π t K x_K,
    condSubsetAgedPMF_sum π t A hA K x_K hx⟩

/-- Unfolding formula for `condSubsetAgedPMF`. -/
lemma condSubsetAgedPMF_def (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (A : Fin s → ℕ)
    (hA : ∀ i, A i ≤ t.1) (K : Finset (Fin s)) (x_K : (i : K) → 𝒳)
    (hx : subsetSliceMarginal π t K x_K ≠ 0) :
    (⇑(condSubsetAgedPMF π t A hA K x_K hx) : ((i : K) → 𝒳) → ℝ≥0∞) =
      fun z_K ↦
        (∑' X : Fin T → Fin s → 𝒳,
          {Y : Fin T → Fin s → 𝒳 |
            (fun i : K ↦ Y t i.1) = x_K ∧
              (fun i : K ↦ Y (franAgedIndex t A hA i.1) i.1) = z_K}.indicator π X) /
          subsetSliceMarginal π t K x_K := by rfl

/-- Pointwise evaluation formula for `condSubsetAgedPMF`. -/
@[grind =]
lemma condSubsetAgedPMF_apply (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (A : Fin s → ℕ)
    (hA : ∀ i, A i ≤ t.1) (K : Finset (Fin s)) (x_K : (i : K) → 𝒳)
    (hx : subsetSliceMarginal π t K x_K ≠ 0) (z_K : (i : K) → 𝒳) :
    condSubsetAgedPMF π t A hA K x_K hx z_K =
      (∑' X : Fin T → Fin s → 𝒳,
        {Y : Fin T → Fin s → 𝒳 |
          (fun i : K ↦ Y t i.1) = x_K ∧
            (fun i : K ↦ Y (franAgedIndex t A hA i.1) i.1) = z_K}.indicator π X) /
        subsetSliceMarginal π t K x_K := by rfl

/-- Equivalence splitting a snapshot `Fin s → 𝒳` into $K$-coordinates and $K^c$-coordinates. -/
def splitSubsetEquiv (K : Finset (Fin s)) :
    (Fin s → 𝒳) ≃ ((i : K) → 𝒳) × ((i : {j : Fin s // j ∉ K}) → 𝒳) where
  toFun z := (fun i ↦ z i.1, fun i ↦ z i.1)
  invFun p j := if hj : j ∈ K then p.1 ⟨j, hj⟩ else p.2 ⟨j, hj⟩
  left_inv z := by ext j; by_cases hj : j ∈ K <;> simp [hj]
  right_inv p := by
    ext i
    · simp [i.2]
    · simp [i.2]

/-- Unfolding formula for `splitSubsetEquiv`. -/
lemma splitSubsetEquiv_def (K : Finset (Fin s)) :
    (splitSubsetEquiv (𝒳 := 𝒳) K).toFun = fun z ↦ (fun i ↦ z i.1, fun i ↦ z i.1) := by rfl

/-- Forward evaluation formula for `splitSubsetEquiv`. -/
@[simp, grind =]
lemma splitSubsetEquiv_apply (K : Finset (Fin s)) (z : Fin s → 𝒳) :
    splitSubsetEquiv K z = (fun i ↦ z i.1, fun i ↦ z i.1) := by rfl

/-- Inverse evaluation formula for `splitSubsetEquiv`. -/
@[simp, grind =]
lemma splitSubsetEquiv_symm_apply (K : Finset (Fin s))
    (p : ((i : K) → 𝒳) × ((i : {j : Fin s // j ∉ K}) → 𝒳)) (j : Fin s) :
    (splitSubsetEquiv K).symm p j = if hj : j ∈ K then p.1 ⟨j, hj⟩ else p.2 ⟨j, hj⟩ := by rfl

/-- Correlation degree $k$ with neighbourhood map `nbr`: every `nbr i₀` contains `i₀` and has
cardinality $\le k$, and under every $\pi \in \Lambda$ conditioning on $X_t = x_t$ splits the
aged snapshot into an independent `(nbr i₀)`-block `condSubsetAgedPMF` and a `(nbr i₀)ᶜ`-block
invariant under changing $x_t$ at coordinate `i₀` alone. -/
def HasCorrelationDegree (Λ : Set (PMF (Fin T → Fin s → 𝒳))) (t : Fin T)
    (A : Fin s → ℕ) (hA : ∀ i, A i ≤ t.1) (k : ℕ) (nbr : Fin s → Finset (Fin s)) : Prop :=
  (∀ i₀ : Fin s, i₀ ∈ nbr i₀ ∧ (nbr i₀).card ≤ k) ∧
    ∀ π ∈ Λ, ∀ (i₀ : Fin s),
      (∀ (x_t : Fin s → 𝒳) (hx : sliceMarginal π t x_t ≠ 0)
         (z_K : (i : nbr i₀) → 𝒳) (z_c : (i : {j : Fin s // j ∉ nbr i₀}) → 𝒳),
        (condAgedPMF π t A hA x_t hx).map (splitSubsetEquiv (nbr i₀)) (z_K, z_c) =
          condSubsetAgedPMF π t A hA (nbr i₀) (fun i ↦ x_t i.1)
            (subsetSliceMarginal_ne_zero_of_sliceMarginal_ne_zero π t (nbr i₀) hx) z_K *
          ((condAgedPMF π t A hA x_t hx).map
            (fun z (i : {j : Fin s // j ∉ nbr i₀}) ↦ z i.1)) z_c) ∧
      (∀ (x_t x'_t : Fin s → 𝒳) (hx : sliceMarginal π t x_t ≠ 0)
         (hx' : sliceMarginal π t x'_t ≠ 0),
        (∀ j : Fin s, j ≠ i₀ → x_t j = x'_t j) →
        (condAgedPMF π t A hA x_t hx).map
          (fun z (i : {j : Fin s // j ∉ nbr i₀}) ↦ z i.1) =
        (condAgedPMF π t A hA x'_t hx').map
          (fun z (i : {j : Fin s // j ∉ nbr i₀}) ↦ z i.1))

/-- Unfolding formula for `HasCorrelationDegree`. -/
lemma hasCorrelationDegree_def (Λ : Set (PMF (Fin T → Fin s → 𝒳))) (t : Fin T)
    (A : Fin s → ℕ) (hA : ∀ i, A i ≤ t.1) (k : ℕ) (nbr : Fin s → Finset (Fin s)) :
    HasCorrelationDegree Λ t A hA k nbr =
      ((∀ i₀ : Fin s, i₀ ∈ nbr i₀ ∧ (nbr i₀).card ≤ k) ∧
        ∀ π ∈ Λ, ∀ (i₀ : Fin s),
          (∀ (x_t : Fin s → 𝒳) (hx : sliceMarginal π t x_t ≠ 0)
             (z_K : (i : nbr i₀) → 𝒳) (z_c : (i : {j : Fin s // j ∉ nbr i₀}) → 𝒳),
            (condAgedPMF π t A hA x_t hx).map (splitSubsetEquiv (nbr i₀)) (z_K, z_c) =
              condSubsetAgedPMF π t A hA (nbr i₀) (fun i ↦ x_t i.1)
                (subsetSliceMarginal_ne_zero_of_sliceMarginal_ne_zero π t (nbr i₀) hx) z_K *
              ((condAgedPMF π t A hA x_t hx).map
                (fun z (i : {j : Fin s // j ∉ nbr i₀}) ↦ z i.1)) z_c) ∧
          (∀ (x_t x'_t : Fin s → 𝒳) (hx : sliceMarginal π t x_t ≠ 0)
             (hx' : sliceMarginal π t x'_t ≠ 0),
            (∀ j : Fin s, j ≠ i₀ → x_t j = x'_t j) →
            (condAgedPMF π t A hA x_t hx).map
              (fun z (i : {j : Fin s // j ∉ nbr i₀}) ↦ z i.1) =
            (condAgedPMF π t A hA x'_t hx').map
              (fun z (i : {j : Fin s // j ∉ nbr i₀}) ↦ z i.1))) := by rfl

/-- Characterization of `HasCorrelationDegree`. -/
@[grind =]
lemma hasCorrelationDegree_iff (Λ : Set (PMF (Fin T → Fin s → 𝒳))) (t : Fin T)
    (A : Fin s → ℕ) (hA : ∀ i, A i ≤ t.1) (k : ℕ) (nbr : Fin s → Finset (Fin s)) :
    HasCorrelationDegree Λ t A hA k nbr ↔
      (∀ i₀ : Fin s, i₀ ∈ nbr i₀ ∧ (nbr i₀).card ≤ k) ∧
        ∀ π ∈ Λ, ∀ (i₀ : Fin s),
          (∀ (x_t : Fin s → 𝒳) (hx : sliceMarginal π t x_t ≠ 0)
             (z_K : (i : nbr i₀) → 𝒳) (z_c : (i : {j : Fin s // j ∉ nbr i₀}) → 𝒳),
            (condAgedPMF π t A hA x_t hx).map (splitSubsetEquiv (nbr i₀)) (z_K, z_c) =
              condSubsetAgedPMF π t A hA (nbr i₀) (fun i ↦ x_t i.1)
                (subsetSliceMarginal_ne_zero_of_sliceMarginal_ne_zero π t (nbr i₀) hx) z_K *
              ((condAgedPMF π t A hA x_t hx).map
                (fun z (i : {j : Fin s // j ∉ nbr i₀}) ↦ z i.1)) z_c) ∧
          (∀ (x_t x'_t : Fin s → 𝒳) (hx : sliceMarginal π t x_t ≠ 0)
             (hx' : sliceMarginal π t x'_t ≠ 0),
            (∀ j : Fin s, j ≠ i₀ → x_t j = x'_t j) →
            (condAgedPMF π t A hA x_t hx).map
              (fun z (i : {j : Fin s // j ∉ nbr i₀}) ↦ z i.1) =
            (condAgedPMF π t A hA x'_t hx').map
              (fun z (i : {j : Fin s // j ∉ nbr i₀}) ↦ z i.1)) := Iff.rfl

private lemma pmf_apply_eq_one_of_subsingleton {α : Type*} [Subsingleton α] (p : PMF α)
    (a : α) : p a = 1 := by
  have ht := p.tsum_coe
  rw [tsum_eq_single a (fun b hb ↦ absurd (Subsingleton.elim b a) hb)] at ht
  exact ht

/-- Any prior family $\Lambda$ has correlation degree at most $s$ with neighbourhood
`fun _ ↦ Finset.univ`. -/
theorem hasCorrelationDegree_univ (Λ : Set (PMF (Fin T → Fin s → 𝒳))) (t : Fin T)
    (A : Fin s → ℕ) (hA : ∀ i, A i ≤ t.1) :
    HasCorrelationDegree Λ t A hA s (fun _ ↦ Finset.univ) := by
  classical
  refine ⟨fun i₀ ↦ ⟨Finset.mem_univ i₀, by simp⟩, fun π _ i₀ ↦ ⟨?_, ?_⟩⟩
  · intro x_t hx z_K z_c
    have _ : Subsingleton ((i : {j : Fin s // j ∉ Finset.univ}) → 𝒳) :=
      ⟨fun a b ↦ funext fun i ↦ False.elim (i.2 (Finset.mem_univ i.1))⟩
    rw [pmf_apply_eq_one_of_subsingleton _ z_c, mul_one]
    let y : Fin s → 𝒳 := fun j ↦ z_K ⟨j, Finset.mem_univ j⟩
    have hmap : (condAgedPMF π t A hA x_t hx).map (splitSubsetEquiv Finset.univ) (z_K, z_c) =
        condAgedPMF π t A hA x_t hx y := by
      rw [PMF.map_apply, tsum_eq_single y]
      · simp [y, splitSubsetEquiv_apply, Subsingleton.elim _ z_c]
      · intro z hz
        split_ifs with hEq
        · exfalso
          apply hz
          ext j
          exact (congrFun (congrArg Prod.fst hEq) ⟨j, Finset.mem_univ j⟩).symm
        · rfl
    have hmarg : subsetSliceMarginal π t Finset.univ (fun i ↦ x_t i.1) = sliceMarginal π t x_t := by
      rw [subsetSliceMarginal_apply, sliceMarginal_apply]
      refine tsum_congr fun X ↦ ?_
      have heqv : ((fun i : (Finset.univ : Finset (Fin s)) ↦ X t i.1) = fun i ↦ x_t i.1) ↔
          X t = x_t :=
        ⟨fun h ↦ funext fun j ↦ congrFun h ⟨j, Finset.mem_univ j⟩,
          fun h ↦ funext fun i ↦ congrFun h i.1⟩
      by_cases hX : X t = x_t
      · rw [Set.indicator_of_mem (heqv.mpr hX), Set.indicator_of_mem hX]
      · rw [Set.indicator_of_notMem (mt heqv.mp hX), Set.indicator_of_notMem hX]
    have hsub : condSubsetAgedPMF π t A hA Finset.univ (fun i ↦ x_t i.1)
          (subsetSliceMarginal_ne_zero_of_sliceMarginal_ne_zero π t Finset.univ hx) z_K =
        condAgedPMF π t A hA x_t hx y := by
      have heq1 : ∀ X : Fin T → Fin s → 𝒳,
          ((fun i : (Finset.univ : Finset (Fin s)) ↦ X t i.1) = fun i ↦ x_t i.1) ↔
            X t = x_t := fun X ↦
        ⟨fun h ↦ funext fun j ↦ congrFun h ⟨j, Finset.mem_univ j⟩,
          fun h ↦ funext fun i ↦ congrFun h i.1⟩
      have heq2 : ∀ X : Fin T → Fin s → 𝒳,
          ((fun i : (Finset.univ : Finset (Fin s)) ↦
            X (franAgedIndex t A hA i.1) i.1) = z_K) ↔ franAgedSnapshot t A hA X = y := fun X ↦
        ⟨fun h ↦ funext fun j ↦ by
          rw [franAgedSnapshot_apply]; exact congrFun h ⟨j, Finset.mem_univ j⟩,
          fun h ↦ funext fun i ↦ by
          rw [← franAgedSnapshot_apply (X := X)]; exact congrFun h i.1⟩
      have hterm : ∀ X : Fin T → Fin s → 𝒳,
          {Y : Fin T → Fin s → 𝒳 | franAgedSnapshot t A hA Y = y}.indicator
              (condDatabasePMF π t x_t hx) X =
            {Y : Fin T → Fin s → 𝒳 |
              (fun i : (Finset.univ : Finset (Fin s)) ↦ Y t i.1) = (fun i ↦ x_t i.1) ∧
                (fun i : (Finset.univ : Finset (Fin s)) ↦
                  Y (franAgedIndex t A hA i.1) i.1) = z_K}.indicator π X *
              (sliceMarginal π t x_t)⁻¹ := fun X ↦ by
        by_cases h1 : X t = x_t <;> by_cases h2 : franAgedSnapshot t A hA X = y
        · rw [Set.indicator_of_mem h2, condDatabasePMF_apply_of_eq _ _ _ _ h1,
            Set.indicator_of_mem (show _ ∧ _ from ⟨(heq1 X).mpr h1, (heq2 X).mpr h2⟩),
            div_eq_mul_inv]
        · rw [Set.indicator_of_notMem h2,
            Set.indicator_of_notMem (fun (h : _ ∧ _) ↦ h2 ((heq2 X).mp h.2)), zero_mul]
        · rw [Set.indicator_of_mem h2, condDatabasePMF_apply_of_ne _ _ _ _ h1,
            Set.indicator_of_notMem (fun (h : _ ∧ _) ↦ h1 ((heq1 X).mp h.1)), zero_mul]
        · rw [Set.indicator_of_notMem h2,
            Set.indicator_of_notMem (fun (h : _ ∧ _) ↦ h2 ((heq2 X).mp h.2)), zero_mul]
      rw [condSubsetAgedPMF_apply, condAgedPMF_apply, hmarg, div_eq_mul_inv]
      simp_rw [hterm, ENNReal.tsum_mul_right]
    rw [hmap, hsub]
  · intro x_t x'_t hx hx' _
    have _ : Subsingleton ((i : {j : Fin s // j ∉ Finset.univ}) → 𝒳) :=
      ⟨fun a b ↦ funext fun i ↦ False.elim (i.2 (Finset.mem_univ i.1))⟩
    ext z_c
    rw [pmf_apply_eq_one_of_subsingleton _ z_c, pmf_apply_eq_one_of_subsingleton _ z_c]

private lemma pmf_sum_eq_one_lb {α : Type*} [Fintype α] (p : PMF α) : ∑ a : α, p a = 1 :=
  (tsum_fintype fun a ↦ p a).symm.trans p.tsum_coe

private noncomputable def condSourceAtPMF [Fintype 𝒳] (σ : PMF (Fin T → 𝒳))
    (t t_old : Fin T) (a : 𝒳) (ha : sourceSliceMarginal σ t a ≠ 0) : PMF 𝒳 :=
  PMF.ofFintype
    (fun z ↦ (∑ seq : Fin T → 𝒳, {s | s t = a ∧ s t_old = z}.indicator σ seq) /
      sourceSliceMarginal σ t a) (by
    classical
    have ha_top : sourceSliceMarginal σ t a ≠ ⊤ := (sourceSliceMarginal σ t).apply_ne_top a
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    have hsum :
        (∑ z : 𝒳, ∑ seq : Fin T → 𝒳, {s | s t = a ∧ s t_old = z}.indicator σ seq) =
          sourceSliceMarginal σ t a := by
      rw [Finset.sum_comm]
      have hinner : ∀ seq : Fin T → 𝒳,
          (∑ z : 𝒳, {s | s t = a ∧ s t_old = z}.indicator σ seq) =
            {s | s t = a}.indicator σ seq := fun seq ↦ by
        by_cases hseq : seq t = a
        · rw [Set.indicator_of_mem hseq]
          refine (Finset.sum_eq_single (seq t_old) (fun z _ hz ↦ ?_) (by simp)).trans ?_
          · rw [Set.indicator_of_notMem]; exact fun h ↦ hz h.2.symm
          · rw [Set.indicator_of_mem]; exact ⟨hseq, rfl⟩
        · rw [Set.indicator_of_notMem hseq]
          refine Finset.sum_eq_zero fun z _ ↦ ?_
          rw [Set.indicator_of_notMem]; exact fun h ↦ hseq h.1
      rw [sourceSliceMarginal_apply, tsum_fintype]
      exact Finset.sum_congr rfl fun seq _ ↦ hinner seq
    rw [hsum, ENNReal.mul_inv_cancel ha ha_top])

private lemma prod_div_eq_div_prod_lb {ι : Type*} (u : Finset ι) (f g : ι → ℝ≥0∞)
    (hg0 : ∀ i ∈ u, g i ≠ 0) (hgtop : ∀ i ∈ u, g i ≠ ⊤) :
    (∏ i ∈ u, f i / g i) = (∏ i ∈ u, f i) / (∏ i ∈ u, g i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert i u hi ih =>
    have hg0_i : g i ≠ 0 := hg0 i (Finset.mem_insert_self i u)
    have hgtop_i : g i ≠ ⊤ := hgtop i (Finset.mem_insert_self i u)
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.prod_insert hi,
      ih (fun j hj ↦ hg0 j (Finset.mem_insert_of_mem hj))
         (fun j hj ↦ hgtop j (Finset.mem_insert_of_mem hj)),
      div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
      ENNReal.mul_inv (Or.inl hg0_i) (Or.inl hgtop_i)]
    ring

private lemma subsetSliceMarginal_of_hasIndependentSources [Finite 𝒳]
    {π : PMF (Fin T → Fin s → 𝒳)} {π_src : Fin s → PMF (Fin T → 𝒳)}
    (hIndep : ∀ X, π X = ∏ i : Fin s, π_src i (fun u ↦ X u i))
    (t : Fin T) (K : Finset (Fin s)) (x_K : (i : K) → 𝒳) :
    subsetSliceMarginal π t K x_K =
      ∏ i : K, sourceSliceMarginal (π_src i.1) t (x_K i) := by
  classical
  let _ := Fintype.ofFinite 𝒳
  rw [subsetSliceMarginal_apply, tsum_fintype]
  let e : (Fin T → Fin s → 𝒳) ≃ (Fin s → Fin T → 𝒳) :=
    ⟨fun X i u ↦ X u i, fun Y u i ↦ Y i u, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let g : Fin s → (Fin T → 𝒳) → ℝ≥0∞ := fun i seq ↦
    if hi : i ∈ K then {s' | s' t = x_K ⟨i, hi⟩}.indicator (π_src i) seq else π_src i seq
  have hsum : (∑ X : Fin T → Fin s → 𝒳, {Y | (fun i : K ↦ Y t i.1) = x_K}.indicator π X) =
      ∑ Y : Fin s → Fin T → 𝒳, ∏ i : Fin s, g i (Y i) := by
    refine Fintype.sum_equiv e _ _ fun X ↦ ?_
    by_cases hX : (fun i : K ↦ X t i.1) = x_K
    · rw [Set.indicator_of_mem hX, hIndep]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases hi : i ∈ K
      · have hieq : e X i t = x_K ⟨i, hi⟩ := congrFun hX ⟨i, hi⟩
        have hmem : (fun u ↦ X u i) ∈ {s' : Fin T → 𝒳 | s' t = x_K ⟨i, hi⟩} := hieq
        simp only [g, hi, ↓reduceDIte]
        exact (Set.indicator_of_mem hmem (π_src i)).symm
      · simp [g, hi, e]
    · rw [Set.indicator_of_notMem hX]
      obtain ⟨i₀, hi₀⟩ : ∃ i : K, X t i.1 ≠ x_K i := by
        by_contra hAll; push Not at hAll; exact hX (funext hAll)
      refine (Finset.prod_eq_zero (Finset.mem_univ i₀.1) ?_).symm
      simp only [g, i₀.2, ↓reduceDIte, Set.indicator_apply, Set.mem_ofPred_eq, ite_eq_right_iff]
      exact fun h ↦ absurd h hi₀
  rw [hsum, ← Fintype.prod_sum g]
  have hg : ∀ i : Fin s, (∑ seq : Fin T → 𝒳, g i seq) =
      if hi : i ∈ K then sourceSliceMarginal (π_src i) t (x_K ⟨i, hi⟩) else 1 := fun i ↦ by
    by_cases hi : i ∈ K
    · simp only [g, hi, ↓reduceDIte, sourceSliceMarginal_apply, tsum_fintype]
    · simp only [g, hi, ↓reduceDIte, pmf_sum_eq_one_lb]
  simp_rw [hg]
  rw [← Fintype.prod_equiv (Equiv.sumCompl (· ∈ K))
    (fun s' ↦ match s' with
      | Sum.inl i => sourceSliceMarginal (π_src i.1) t (x_K i)
      | Sum.inr _ => (1 : ℝ≥0∞))
    _
    (fun s' ↦ by rcases s' with i | i <;> simp [i.2]),
    Fintype.prod_sum_type, Finset.prod_const_one, mul_one]

private lemma condSubsetAgedPMF_of_hasIndependentSources [Fintype 𝒳]
    {π : PMF (Fin T → Fin s → 𝒳)} {π_src : Fin s → PMF (Fin T → 𝒳)}
    (hIndep : ∀ X, π X = ∏ i : Fin s, π_src i (fun u ↦ X u i))
    (t : Fin T) (A : Fin s → ℕ) (hA : ∀ i, A i ≤ t.1) (K : Finset (Fin s))
    (x_K : (i : K) → 𝒳) (hx : subsetSliceMarginal π t K x_K ≠ 0)
    (hSrc : ∀ i : K, sourceSliceMarginal (π_src i.1) t (x_K i) ≠ 0)
    (z_K : (i : K) → 𝒳) :
    condSubsetAgedPMF π t A hA K x_K hx z_K =
      ∏ i : K,
        condSourceAtPMF (π_src i.1) t (franAgedIndex t A hA i.1) (x_K i) (hSrc i) (z_K i) := by
  classical
  rw [condSubsetAgedPMF_apply, tsum_fintype]
  let e : (Fin T → Fin s → 𝒳) ≃ (Fin s → Fin T → 𝒳) :=
    ⟨fun X i u ↦ X u i, fun Y u i ↦ Y i u, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let g : Fin s → (Fin T → 𝒳) → ℝ≥0∞ := fun i seq ↦
    if hi : i ∈ K then
      {s' | s' t = x_K ⟨i, hi⟩ ∧ s' (franAgedIndex t A hA i) = z_K ⟨i, hi⟩}.indicator
        (π_src i) seq
    else π_src i seq
  have hsum : (∑ X : Fin T → Fin s → 𝒳,
      {Y : Fin T → Fin s → 𝒳 |
        (fun i : K ↦ Y t i.1) = x_K ∧
          (fun i : K ↦ Y (franAgedIndex t A hA i.1) i.1) = z_K}.indicator π X) =
      ∑ Y : Fin s → Fin T → 𝒳, ∏ i : Fin s, g i (Y i) := by
    refine Fintype.sum_equiv e _ _ fun X ↦ ?_
    by_cases hX1 : (fun i : K ↦ X t i.1) = x_K
    · by_cases hX2 : (fun i : K ↦ X (franAgedIndex t A hA i.1) i.1) = z_K
      · rw [Set.indicator_of_mem (show _ ∧ _ from ⟨hX1, hX2⟩), hIndep]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        by_cases hi : i ∈ K
        · have h1 : e X i t = x_K ⟨i, hi⟩ := congrFun hX1 ⟨i, hi⟩
          have h2 : e X i (franAgedIndex t A hA i) = z_K ⟨i, hi⟩ := congrFun hX2 ⟨i, hi⟩
          simp only [g, hi, ↓reduceDIte]
          exact (Set.indicator_of_mem (show _ ∧ _ from ⟨h1, h2⟩) (π_src i)).symm
        · simp [g, hi, e]
      · rw [Set.indicator_of_notMem (fun (h : _ ∧ _) ↦ hX2 h.2)]
        obtain ⟨i₀, hi₀⟩ : ∃ i : K, X (franAgedIndex t A hA i.1) i.1 ≠ z_K i := by
          by_contra hAll; push Not at hAll; exact hX2 (funext hAll)
        refine (Finset.prod_eq_zero (Finset.mem_univ i₀.1) ?_).symm
        simp only [g, i₀.2, ↓reduceDIte]
        exact Set.indicator_of_notMem (fun (h : _ ∧ _) ↦ hi₀ h.2) _
    · rw [Set.indicator_of_notMem (fun (h : _ ∧ _) ↦ hX1 h.1)]
      obtain ⟨i₀, hi₀⟩ : ∃ i : K, X t i.1 ≠ x_K i := by
        by_contra hAll; push Not at hAll; exact hX1 (funext hAll)
      refine (Finset.prod_eq_zero (Finset.mem_univ i₀.1) ?_).symm
      simp only [g, i₀.2, ↓reduceDIte]
      exact Set.indicator_of_notMem (fun (h : _ ∧ _) ↦ hi₀ h.1) _
  rw [hsum, ← Fintype.prod_sum g, subsetSliceMarginal_of_hasIndependentSources hIndep]
  have hg : ∀ i : Fin s, (∑ seq : Fin T → 𝒳, g i seq) =
      if hi : i ∈ K then
        ∑ seq : Fin T → 𝒳,
          {s' | s' t = x_K ⟨i, hi⟩ ∧ s' (franAgedIndex t A hA i) = z_K ⟨i, hi⟩}.indicator
            (π_src i) seq
      else 1 := fun i ↦ by
    by_cases hi : i ∈ K
    · simp only [g, hi, ↓reduceDIte]
    · simp only [g, hi, ↓reduceDIte, pmf_sum_eq_one_lb]
  simp_rw [hg]
  have hnum :
      (∏ i : Fin s,
        if hi : i ∈ K then
          ∑ seq : Fin T → 𝒳,
            {s' | s' t = x_K ⟨i, hi⟩ ∧ s' (franAgedIndex t A hA i) = z_K ⟨i, hi⟩}.indicator
              (π_src i) seq
        else 1) =
        ∏ i : K, ∑ seq : Fin T → 𝒳,
          {s' | s' t = x_K i ∧ s' (franAgedIndex t A hA i.1) = z_K i}.indicator
            (π_src i.1) seq := by
    rw [← Fintype.prod_equiv (Equiv.sumCompl (· ∈ K))
      (fun s' ↦ match s' with
        | Sum.inl i => ∑ seq : Fin T → 𝒳,
            {s' | s' t = x_K i ∧ s' (franAgedIndex t A hA i.1) = z_K i}.indicator
              (π_src i.1) seq
        | Sum.inr _ => (1 : ℝ≥0∞))
      _
      (fun s' ↦ by rcases s' with i | i <;> simp [i.2]),
      Fintype.prod_sum_type, Finset.prod_const_one, mul_one]
  rw [hnum, ← prod_div_eq_div_prod_lb Finset.univ _ _ (fun i _ ↦ hSrc i)
    (fun i _ ↦ (sourceSliceMarginal (π_src i.1) t).apply_ne_top (x_K i))]
  rfl

private lemma condAgedPMF_of_hasIndependentSources [Fintype 𝒳]
    {π : PMF (Fin T → Fin s → 𝒳)} {π_src : Fin s → PMF (Fin T → 𝒳)}
    (hIndep : ∀ X, π X = ∏ i : Fin s, π_src i (fun u ↦ X u i))
    (t : Fin T) (A : Fin s → ℕ) (hA : ∀ i, A i ≤ t.1)
    (x_t : Fin s → 𝒳) (hx : sliceMarginal π t x_t ≠ 0)
    (hSrc : ∀ i : Fin s, sourceSliceMarginal (π_src i) t (x_t i) ≠ 0)
    (z : Fin s → 𝒳) :
    condAgedPMF π t A hA x_t hx z =
      ∏ i : Fin s,
        condSourceAtPMF (π_src i) t (franAgedIndex t A hA i) (x_t i) (hSrc i) (z i) := by
  have heqv := condSubsetAgedPMF_of_hasIndependentSources hIndep t A hA Finset.univ
    (fun i ↦ x_t i.1) (subsetSliceMarginal_ne_zero_of_sliceMarginal_ne_zero π t Finset.univ hx)
    (fun i ↦ hSrc i.1) (fun i ↦ z i.1)
  have hsub : condSubsetAgedPMF π t A hA Finset.univ (fun i ↦ x_t i.1)
      (subsetSliceMarginal_ne_zero_of_sliceMarginal_ne_zero π t Finset.univ hx)
      (fun i ↦ z i.1) = condAgedPMF π t A hA x_t hx z := by
    have hmarg : subsetSliceMarginal π t Finset.univ (fun i ↦ x_t i.1) = sliceMarginal π t x_t := by
      rw [subsetSliceMarginal_apply, sliceMarginal_apply]
      refine tsum_congr fun X ↦ ?_
      have hiff : ((fun i : (Finset.univ : Finset (Fin s)) ↦ X t i.1) = fun i ↦ x_t i.1) ↔
          X t = x_t :=
        ⟨fun h ↦ funext fun j ↦ congrFun h ⟨j, Finset.mem_univ j⟩,
          fun h ↦ funext fun i ↦ congrFun h i.1⟩
      by_cases hX : X t = x_t
      · rw [Set.indicator_of_mem (hiff.mpr hX), Set.indicator_of_mem hX]
      · rw [Set.indicator_of_notMem (mt hiff.mp hX), Set.indicator_of_notMem hX]
    have h1 : ∀ X : Fin T → Fin s → 𝒳,
        ((fun i : (Finset.univ : Finset (Fin s)) ↦ X t i.1) = fun i ↦ x_t i.1) ↔
          X t = x_t := fun X ↦
      ⟨fun h ↦ funext fun j ↦ congrFun h ⟨j, Finset.mem_univ j⟩,
        fun h ↦ funext fun i ↦ congrFun h i.1⟩
    have h2 : ∀ X : Fin T → Fin s → 𝒳,
        ((fun i : (Finset.univ : Finset (Fin s)) ↦
          X (franAgedIndex t A hA i.1) i.1) = fun i ↦ z i.1) ↔
          franAgedSnapshot t A hA X = z := fun X ↦
      ⟨fun h ↦ funext fun j ↦ by
        rw [franAgedSnapshot_apply]; exact congrFun h ⟨j, Finset.mem_univ j⟩,
        fun h ↦ funext fun i ↦ by
        rw [← franAgedSnapshot_apply (X := X)]; exact congrFun h i.1⟩
    have hterm : ∀ X : Fin T → Fin s → 𝒳,
        {Y : Fin T → Fin s → 𝒳 | franAgedSnapshot t A hA Y = z}.indicator
            (condDatabasePMF π t x_t hx) X =
          {Y : Fin T → Fin s → 𝒳 |
            (fun i : (Finset.univ : Finset (Fin s)) ↦ Y t i.1) = (fun i ↦ x_t i.1) ∧
              (fun i : (Finset.univ : Finset (Fin s)) ↦
                Y (franAgedIndex t A hA i.1) i.1) = fun i ↦ z i.1}.indicator π X *
            (sliceMarginal π t x_t)⁻¹ := fun X ↦ by
      by_cases ht : X t = x_t <;> by_cases hz : franAgedSnapshot t A hA X = z
      · rw [Set.indicator_of_mem hz, condDatabasePMF_apply_of_eq _ _ _ _ ht,
          Set.indicator_of_mem (show _ ∧ _ from ⟨(h1 X).mpr ht, (h2 X).mpr hz⟩), div_eq_mul_inv]
      · rw [Set.indicator_of_notMem hz,
          Set.indicator_of_notMem (fun (h : _ ∧ _) ↦ hz ((h2 X).mp h.2)), zero_mul]
      · rw [Set.indicator_of_mem hz, condDatabasePMF_apply_of_ne _ _ _ _ ht,
          Set.indicator_of_notMem (fun (h : _ ∧ _) ↦ ht ((h1 X).mp h.1)), zero_mul]
      · rw [Set.indicator_of_notMem hz,
          Set.indicator_of_notMem (fun (h : _ ∧ _) ↦ hz ((h2 X).mp h.2)), zero_mul]
    rw [condSubsetAgedPMF_apply, condAgedPMF_apply, hmarg, div_eq_mul_inv]
    simp_rw [hterm, ENNReal.tsum_mul_right]
  rw [← hsub, heqv]
  exact Fintype.prod_equiv (Equiv.subtypeUnivEquiv (Finset.mem_univ)) _ _ (fun _ ↦ rfl)

/-- Under `HasIndependentSources`, $\Lambda$ has correlation degree $k = 1$ with singleton
neighbourhoods `fun i₀ ↦ {i₀}`. -/
theorem hasCorrelationDegree_one_of_hasIndependentSources [Finite 𝒳]
    (Λ : Set (PMF (Fin T → Fin s → 𝒳))) (t : Fin T) (A : Fin s → ℕ) (hA : ∀ i, A i ≤ t.1)
    (hIndep : ∀ π ∈ Λ, HasIndependentSources π) :
    HasCorrelationDegree Λ t A hA 1 (fun i₀ ↦ {i₀}) := by
  classical
  let _ := Fintype.ofFinite 𝒳
  refine ⟨fun i₀ ↦ ⟨Finset.mem_singleton_self i₀, by simp⟩, fun π hπ i₀ ↦ ?_⟩
  obtain ⟨π_src, hfac⟩ := (hasIndependentSources_iff π).mp (hIndep π hπ)
  have hm_src : ∀ (x_t : Fin s → 𝒳), sliceMarginal π t x_t ≠ 0 →
      ∀ i : Fin s, sourceSliceMarginal (π_src i) t (x_t i) ≠ 0 := fun x_t hx i ↦ by
    rw [sliceMarginal_of_hasIndependentSources hfac, Finset.prod_ne_zero_iff] at hx
    exact hx i (Finset.mem_univ i)
  let f_src (x_t : Fin s → 𝒳) (hx : sliceMarginal π t x_t ≠ 0) :
      ∀ i : Fin s, 𝒳 → ℝ≥0∞ := fun i a ↦
    condSourceAtPMF (π_src i) t (franAgedIndex t A hA i) (x_t i) (hm_src x_t hx i) a
  have hcompl_eq : ∀ (x_t : Fin s → 𝒳) (hx : sliceMarginal π t x_t ≠ 0)
      (z_c : (i : {j : Fin s // j ∉ ({i₀} : Finset (Fin s))}) → 𝒳),
      ((condAgedPMF π t A hA x_t hx).map
        (fun z (i : {j : Fin s // j ∉ ({i₀} : Finset (Fin s))}) ↦ z i.1)) z_c =
        ∏ i : {j : Fin s // j ∉ ({i₀} : Finset (Fin s))}, f_src x_t hx i.1 (z_c i) := by
    intro x_t hx z_c
    let e := splitSubsetEquiv (𝒳 := 𝒳) {i₀}
    rw [PMF.map_apply, tsum_fintype]
    rw [Fintype.sum_equiv e _
      (fun p ↦ if z_c = p.2 then condAgedPMF π t A hA x_t hx (e.symm p) else 0)
      (fun z ↦ by
        rw [Equiv.symm_apply_apply]
        simp [e, splitSubsetEquiv_apply])]
    rw [Fintype.sum_prod_type]
    have hcollapse : (∑ x : (i : ({i₀} : Finset (Fin s))) → 𝒳,
        ∑ y : {j : Fin s // j ∉ ({i₀} : Finset (Fin s))} → 𝒳,
          if z_c = y then condAgedPMF π t A hA x_t hx (e.symm (x, y)) else 0) =
        ∑ z_K : (i : ({i₀} : Finset (Fin s))) → 𝒳,
          condAgedPMF π t A hA x_t hx (e.symm (z_K, z_c)) := by
      refine Finset.sum_congr rfl fun z_K _ ↦ ?_
      rw [Finset.sum_eq_single z_c]
      · simp
      · intro w _ hw; simp [Ne.symm hw]
      · simp
    rw [hcollapse]
    have hprod : ∀ z_K : (i : ({i₀} : Finset (Fin s))) → 𝒳,
        condAgedPMF π t A hA x_t hx (e.symm (z_K, z_c)) =
          (∏ i : ({i₀} : Finset (Fin s)), f_src x_t hx i.1 (z_K i)) *
            ∏ i : {j : Fin s // j ∉ ({i₀} : Finset (Fin s))}, f_src x_t hx i.1 (z_c i) := by
      intro z_K
      rw [condAgedPMF_of_hasIndependentSources hfac (hSrc := hm_src x_t hx)]
      change (∏ i : Fin s, f_src x_t hx i (e.symm (z_K, z_c) i)) = _
      rw [← Fintype.prod_equiv (Equiv.sumCompl (· ∈ ({i₀} : Finset (Fin s))))
        (fun s' ↦ match s' with
          | Sum.inl i => f_src x_t hx i.1 (z_K i)
          | Sum.inr i => f_src x_t hx i.1 (z_c i))
        _
        (fun s' ↦ by rcases s' with i | i <;> simp [i.2, e]),
        Fintype.prod_sum_type]
    simp_rw [hprod, ← Finset.sum_mul]
    have hsum1 :
        (∑ z_K : (i : ({i₀} : Finset (Fin s))) → 𝒳,
          ∏ i : ({i₀} : Finset (Fin s)), f_src x_t hx i.1 (z_K i)) = 1 := by
      have hsub := condSubsetAgedPMF_of_hasIndependentSources hfac t A hA {i₀} (fun i ↦ x_t i.1)
        (subsetSliceMarginal_ne_zero_of_sliceMarginal_ne_zero π t {i₀} hx)
        (fun i ↦ hm_src x_t hx i.1)
      have hfun : (fun z_K ↦ ∏ i : ({i₀} : Finset (Fin s)), f_src x_t hx i.1 (z_K i)) =
          ⇑(condSubsetAgedPMF π t A hA {i₀} (fun i ↦ x_t i.1)
            (subsetSliceMarginal_ne_zero_of_sliceMarginal_ne_zero π t {i₀} hx)) := by
        ext z_K; exact (hsub z_K).symm
      rw [hfun]
      exact pmf_sum_eq_one_lb _
    rw [hsum1, one_mul]
  refine ⟨?_, ?_⟩
  · intro x_t hx z_K z_c
    rw [hcompl_eq x_t hx z_c,
      condSubsetAgedPMF_of_hasIndependentSources hfac (hSrc := fun i ↦ hm_src x_t hx i.1)]
    rw [PMF.map_apply, tsum_fintype,
      Finset.sum_eq_single ((splitSubsetEquiv {i₀}).symm (z_K, z_c))]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte]
      rw [condAgedPMF_of_hasIndependentSources hfac (hSrc := hm_src x_t hx)]
      change (∏ i : Fin s, f_src x_t hx i ((splitSubsetEquiv {i₀}).symm (z_K, z_c) i)) = _
      rw [← Fintype.prod_equiv (Equiv.sumCompl (· ∈ ({i₀} : Finset (Fin s))))
        (fun s' ↦ match s' with
          | Sum.inl i => f_src x_t hx i.1 (z_K i)
          | Sum.inr i => f_src x_t hx i.1 (z_c i))
        _
        (fun s' ↦ by rcases s' with i | i <;> simp [i.2]),
        Fintype.prod_sum_type]
    · intro z _ hz
      split_ifs with hEq
      · exact absurd ((Equiv.symm_apply_apply (splitSubsetEquiv {i₀}) z).symm.trans
          (congrArg (splitSubsetEquiv {i₀}).symm hEq.symm)) hz
      · rfl
    · simp
  · intro x_t x'_t hx hx' hEq
    ext z_c
    rw [hcompl_eq x_t hx z_c, hcompl_eq x'_t hx' z_c]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hi : i.1 ≠ i₀ := Finset.notMem_singleton.mp i.2
    simp only [f_src, hEq i.1 hi]

/-- Maximal conditional aged total-variation distance $\Delta_k(\pi, A_t)$ for a single prior
$\pi$. -/
noncomputable def agedCorrDist [MeasurableSpace 𝒳] (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T)
    (A : Fin s → ℕ) (hA : ∀ i, A i ≤ t.1) (nbr : Fin s → Finset (Fin s)) : ℝ :=
  sSup {r : ℝ | ∃ (i₀ : Fin s) (x_K x'_K : (i : nbr i₀) → 𝒳)
    (hx : subsetSliceMarginal π t (nbr i₀) x_K ≠ 0)
    (hx' : subsetSliceMarginal π t (nbr i₀) x'_K ≠ 0),
    r = probTvDist
      (condSubsetAgedPMF π t A hA (nbr i₀) x_K hx).toMeasure
      (condSubsetAgedPMF π t A hA (nbr i₀) x'_K hx').toMeasure}

/-- Unfolding formula for `agedCorrDist`. -/
lemma agedCorrDist_def [MeasurableSpace 𝒳] (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T)
    (A : Fin s → ℕ) (hA : ∀ i, A i ≤ t.1) (nbr : Fin s → Finset (Fin s)) :
    agedCorrDist π t A hA nbr =
      sSup {r : ℝ | ∃ (i₀ : Fin s) (x_K x'_K : (i : nbr i₀) → 𝒳)
        (hx : subsetSliceMarginal π t (nbr i₀) x_K ≠ 0)
        (hx' : subsetSliceMarginal π t (nbr i₀) x'_K ≠ 0),
        r = probTvDist
          (condSubsetAgedPMF π t A hA (nbr i₀) x_K hx).toMeasure
          (condSubsetAgedPMF π t A hA (nbr i₀) x'_K hx').toMeasure} := by rfl

/-- Evaluation formula for `agedCorrDist`. -/
@[grind =]
lemma agedCorrDist_apply [MeasurableSpace 𝒳] (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T)
    (A : Fin s → ℕ) (hA : ∀ i, A i ≤ t.1) (nbr : Fin s → Finset (Fin s)) :
    agedCorrDist π t A hA nbr =
      sSup {r : ℝ | ∃ (i₀ : Fin s) (x_K x'_K : (i : nbr i₀) → 𝒳)
        (hx : subsetSliceMarginal π t (nbr i₀) x_K ≠ 0)
        (hx' : subsetSliceMarginal π t (nbr i₀) x'_K ≠ 0),
        r = probTvDist
          (condSubsetAgedPMF π t A hA (nbr i₀) x_K hx).toMeasure
          (condSubsetAgedPMF π t A hA (nbr i₀) x'_K hx').toMeasure} := by rfl

/-- Family aged correlation distance $\Delta_k(\Lambda, A_t) = \sup_{\pi \in \Lambda}
\Delta_k(\pi, A_t)$. -/
noncomputable def familyAgedCorrDist [MeasurableSpace 𝒳]
    (Λ : Set (PMF (Fin T → Fin s → 𝒳))) (t : Fin T) (A : Fin s → ℕ) (hA : ∀ i, A i ≤ t.1)
    (nbr : Fin s → Finset (Fin s)) : ℝ :=
  sSup {r : ℝ | ∃ π ∈ Λ, ∃ (i₀ : Fin s) (x_K x'_K : (i : nbr i₀) → 𝒳)
    (hx : subsetSliceMarginal π t (nbr i₀) x_K ≠ 0)
    (hx' : subsetSliceMarginal π t (nbr i₀) x'_K ≠ 0),
    r = probTvDist
      (condSubsetAgedPMF π t A hA (nbr i₀) x_K hx).toMeasure
      (condSubsetAgedPMF π t A hA (nbr i₀) x'_K hx').toMeasure}

/-- Unfolding formula for `familyAgedCorrDist`. -/
lemma familyAgedCorrDist_def [MeasurableSpace 𝒳]
    (Λ : Set (PMF (Fin T → Fin s → 𝒳))) (t : Fin T) (A : Fin s → ℕ) (hA : ∀ i, A i ≤ t.1)
    (nbr : Fin s → Finset (Fin s)) :
    familyAgedCorrDist Λ t A hA nbr =
      sSup {r : ℝ | ∃ π ∈ Λ, ∃ (i₀ : Fin s) (x_K x'_K : (i : nbr i₀) → 𝒳)
        (hx : subsetSliceMarginal π t (nbr i₀) x_K ≠ 0)
        (hx' : subsetSliceMarginal π t (nbr i₀) x'_K ≠ 0),
        r = probTvDist
          (condSubsetAgedPMF π t A hA (nbr i₀) x_K hx).toMeasure
          (condSubsetAgedPMF π t A hA (nbr i₀) x'_K hx').toMeasure} := by rfl

/-- Evaluation formula for `familyAgedCorrDist`. -/
@[grind =]
lemma familyAgedCorrDist_apply [MeasurableSpace 𝒳]
    (Λ : Set (PMF (Fin T → Fin s → 𝒳))) (t : Fin T) (A : Fin s → ℕ) (hA : ∀ i, A i ≤ t.1)
    (nbr : Fin s → Finset (Fin s)) :
    familyAgedCorrDist Λ t A hA nbr =
      sSup {r : ℝ | ∃ π ∈ Λ, ∃ (i₀ : Fin s) (x_K x'_K : (i : nbr i₀) → 𝒳)
        (hx : subsetSliceMarginal π t (nbr i₀) x_K ≠ 0)
        (hx' : subsetSliceMarginal π t (nbr i₀) x'_K ≠ 0),
        r = probTvDist
          (condSubsetAgedPMF π t A hA (nbr i₀) x_K hx).toMeasure
          (condSubsetAgedPMF π t A hA (nbr i₀) x'_K hx').toMeasure} := by rfl

lemma bddAbove_agedCorrDist [MeasurableSpace 𝒳] (π : PMF (Fin T → Fin s → 𝒳))
    (t : Fin T) (A : Fin s → ℕ) (hA : ∀ i, A i ≤ t.1) (nbr : Fin s → Finset (Fin s)) :
    BddAbove {r : ℝ | ∃ (i₀ : Fin s) (x_K x'_K : (i : nbr i₀) → 𝒳)
      (hx : subsetSliceMarginal π t (nbr i₀) x_K ≠ 0)
      (hx' : subsetSliceMarginal π t (nbr i₀) x'_K ≠ 0),
      r = probTvDist
        (condSubsetAgedPMF π t A hA (nbr i₀) x_K hx).toMeasure
        (condSubsetAgedPMF π t A hA (nbr i₀) x'_K hx').toMeasure} :=
  ⟨1, by rintro r ⟨_, _, _, _, _, rfl⟩; exact probTvDist_le_one _ _⟩

lemma bddAbove_familyAgedCorrDist [MeasurableSpace 𝒳]
    (Λ : Set (PMF (Fin T → Fin s → 𝒳))) (t : Fin T) (A : Fin s → ℕ) (hA : ∀ i, A i ≤ t.1)
    (nbr : Fin s → Finset (Fin s)) :
    BddAbove {r : ℝ | ∃ π ∈ Λ, ∃ (i₀ : Fin s) (x_K x'_K : (i : nbr i₀) → 𝒳)
      (hx : subsetSliceMarginal π t (nbr i₀) x_K ≠ 0)
      (hx' : subsetSliceMarginal π t (nbr i₀) x'_K ≠ 0),
      r = probTvDist
        (condSubsetAgedPMF π t A hA (nbr i₀) x_K hx).toMeasure
        (condSubsetAgedPMF π t A hA (nbr i₀) x'_K hx').toMeasure} :=
  ⟨1, by rintro r ⟨_, _, _, _, _, _, _, rfl⟩; exact probTvDist_le_one _ _⟩

/-- Nonnegativity of `agedCorrDist`. -/
lemma agedCorrDist_nonneg [MeasurableSpace 𝒳] (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T)
    (A : Fin s → ℕ) (hA : ∀ i, A i ≤ t.1) (nbr : Fin s → Finset (Fin s)) :
    0 ≤ agedCorrDist π t A hA nbr := by
  rw [agedCorrDist_apply]
  exact Real.sSup_nonneg (by rintro r ⟨_, _, _, _, _, rfl⟩; exact probTvDist_nonneg _ _)

/-- Unit upper bound `agedCorrDist π t A hA nbr ≤ 1`. -/
lemma agedCorrDist_le_one [MeasurableSpace 𝒳] (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T)
    (A : Fin s → ℕ) (hA : ∀ i, A i ≤ t.1) (nbr : Fin s → Finset (Fin s)) :
    agedCorrDist π t A hA nbr ≤ 1 := by
  rw [agedCorrDist_apply]
  exact Real.sSup_le (by rintro r ⟨_, _, _, _, _, rfl⟩; exact probTvDist_le_one _ _) zero_le_one

/-- Nonnegativity of `familyAgedCorrDist`. -/
lemma familyAgedCorrDist_nonneg [MeasurableSpace 𝒳] (Λ : Set (PMF (Fin T → Fin s → 𝒳)))
    (t : Fin T) (A : Fin s → ℕ) (hA : ∀ i, A i ≤ t.1) (nbr : Fin s → Finset (Fin s)) :
    0 ≤ familyAgedCorrDist Λ t A hA nbr := by
  rw [familyAgedCorrDist_apply]
  exact Real.sSup_nonneg (by rintro r ⟨_, _, _, _, _, _, _, rfl⟩; exact probTvDist_nonneg _ _)

/-- Unit upper bound `familyAgedCorrDist Λ t A hA nbr ≤ 1`. -/
lemma familyAgedCorrDist_le_one [MeasurableSpace 𝒳] (Λ : Set (PMF (Fin T → Fin s → 𝒳)))
    (t : Fin T) (A : Fin s → ℕ) (hA : ∀ i, A i ≤ t.1) (nbr : Fin s → Finset (Fin s)) :
    familyAgedCorrDist Λ t A hA nbr ≤ 1 := by
  rw [familyAgedCorrDist_apply]
  exact Real.sSup_le
    (by rintro r ⟨_, _, _, _, _, _, _, rfl⟩; exact probTvDist_le_one _ _) zero_le_one

/-- Every pairwise subset-conditional TV distance is bounded by `agedCorrDist`. -/
lemma probTvDist_le_agedCorrDist [MeasurableSpace 𝒳] (π : PMF (Fin T → Fin s → 𝒳))
    (t : Fin T) (A : Fin s → ℕ) (hA : ∀ i, A i ≤ t.1) (nbr : Fin s → Finset (Fin s))
    (i₀ : Fin s) (x_K x'_K : (i : nbr i₀) → 𝒳)
    (hx : subsetSliceMarginal π t (nbr i₀) x_K ≠ 0)
    (hx' : subsetSliceMarginal π t (nbr i₀) x'_K ≠ 0) :
    probTvDist
      (condSubsetAgedPMF π t A hA (nbr i₀) x_K hx).toMeasure
      (condSubsetAgedPMF π t A hA (nbr i₀) x'_K hx').toMeasure ≤
        agedCorrDist π t A hA nbr := by
  rw [agedCorrDist_apply]
  exact le_csSup (bddAbove_agedCorrDist π t A hA nbr) ⟨i₀, x_K, x'_K, hx, hx', rfl⟩

/-- `agedCorrDist π` is bounded by `familyAgedCorrDist Λ` for any `π ∈ Λ`. -/
lemma agedCorrDist_le_familyAgedCorrDist [MeasurableSpace 𝒳]
    {Λ : Set (PMF (Fin T → Fin s → 𝒳))} {π : PMF (Fin T → Fin s → 𝒳)} (hπ : π ∈ Λ)
    (t : Fin T) (A : Fin s → ℕ) (hA : ∀ i, A i ≤ t.1) (nbr : Fin s → Finset (Fin s)) :
    agedCorrDist π t A hA nbr ≤ familyAgedCorrDist Λ t A hA nbr := by
  rw [agedCorrDist_apply, familyAgedCorrDist_apply]
  refine Real.sSup_le ?_ (by
    rw [← familyAgedCorrDist_apply]
    exact familyAgedCorrDist_nonneg Λ t A hA nbr)
  rintro r ⟨i₀, x_K, x'_K, hx, hx', rfl⟩
  exact le_csSup (bddAbove_familyAgedCorrDist Λ t A hA nbr) ⟨π, hπ, i₀, x_K, x'_K, hx, hx', rfl⟩

/-- Every pairwise subset-conditional TV distance for `π ∈ Λ` is bounded by
`familyAgedCorrDist Λ`. -/
lemma probTvDist_le_familyAgedCorrDist [MeasurableSpace 𝒳]
    {Λ : Set (PMF (Fin T → Fin s → 𝒳))} {π : PMF (Fin T → Fin s → 𝒳)} (hπ : π ∈ Λ)
    (t : Fin T) (A : Fin s → ℕ) (hA : ∀ i, A i ≤ t.1) (nbr : Fin s → Finset (Fin s))
    (i₀ : Fin s) (x_K x'_K : (i : nbr i₀) → 𝒳)
    (hx : subsetSliceMarginal π t (nbr i₀) x_K ≠ 0)
    (hx' : subsetSliceMarginal π t (nbr i₀) x'_K ≠ 0) :
    probTvDist
      (condSubsetAgedPMF π t A hA (nbr i₀) x_K hx).toMeasure
      (condSubsetAgedPMF π t A hA (nbr i₀) x'_K hx').toMeasure ≤
        familyAgedCorrDist Λ t A hA nbr :=
  (probTvDist_le_agedCorrDist π t A hA nbr i₀ x_K x'_K hx hx').trans
    (agedCorrDist_le_familyAgedCorrDist hπ t A hA nbr)

/-- On a singleton family `{π}`, `familyAgedCorrDist {π}` equals `agedCorrDist π`. -/
lemma familyAgedCorrDist_singleton [MeasurableSpace 𝒳] (π : PMF (Fin T → Fin s → 𝒳))
    (t : Fin T) (A : Fin s → ℕ) (hA : ∀ i, A i ≤ t.1) (nbr : Fin s → Finset (Fin s)) :
    familyAgedCorrDist {π} t A hA nbr = agedCorrDist π t A hA nbr := by
  rw [familyAgedCorrDist_apply, agedCorrDist_apply]
  congr 1
  ext r
  simp

end CorrelationDegree

end Papers.arxiv_2511_18025
