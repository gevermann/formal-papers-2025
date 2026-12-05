module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André F. B. Menezes, Andrew C. Parnell,
   Keefe Murphy, "Finite mixture representations of zero-and-$N$-inflated distributions for
   count-compositional data", arXiv:2501.13879 (v2), https://arxiv.org/abs/2501.13879, DOI:
   https://doi.org/10.1016/j.jmva.2025.105492. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.MGFAnalytic
public import Papers.arxiv_2501_13879.Moments
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Probability.Distributions.DirichletMultinomial.Moments
import TauCeti.Probability.Distributions.DirichletMultinomial.Transforms
import TauCeti.Probability.Distributions.Multinomial.Transforms

/-!
# Active Component Counts and Moment Generating Functions of $\mathrm{ZANIM}$ and $\mathrm{ZANIDM}$

This module formalizes the $2^q$ active-component count and classification for the
$\mathrm{ZANIM}$ PMF on $\bm{\Omega}_{d,N}$ (and the $\mathbf{0}_d$ singleton), together with
finite-mixture moment generating functions ($\mathrm{MGF}$s), closed-form $\mathrm{MGF}$s, and
first and second partial derivatives recovering means and second moments / variances for
$\mathrm{ZANIM}$ and $\mathrm{ZANIDM}$ from `arXiv:2501.13879v2`, verified under standard Lean
axioms.

## Main declarations

* Active component count: `zeroCoords`, `card_zeroCoords_le_sub_one`,
  `card_powerset_zeroCoords`, `card_powerset_zeroCoords_bounds`,
  `zanimMeasure_real_singleton_eq_sum_powerset_zeroCoords`,
  `zanimMeasure_real_singleton_eq_active_components`, and
  `zanimMeasure_real_singleton_zero_eq_sum_singleton_univ`.
* Mixture and component MGFs: `mgf_finset_sum_ofReal_smul`, `mgf_diracZeroMeasure`,
  `mgf_singleCategoryMeasure`, `mgf_multinomialMeasure`, `mgf_dirichletMultinomialMeasure`, and
  `mgf_reducedDirichletMultinomialMeasure`.
* $\mathrm{ZANIM}$ / $\mathrm{ZANIDM}$ MGFs and derivatives: `mgf_zanimMeasure_eq_mixture`,
  `mgf_zanimMeasure`, `mgf_zanidmMeasure_eq_mixture`, `mgf_zanidmMeasure`,
  `hasDerivAt_mgf_zanimMeasure`, `deriv_mgf_zanimMeasure_zero`,
  `iteratedDeriv_two_mgf_zanimMeasure_zero`, `hasDerivAt_mgf_zanidmMeasure`,
  `deriv_mgf_zanidmMeasure_zero`, and `iteratedDeriv_two_mgf_zanidmMeasure_zero`.

## Source correspondence

* Active component count ($2^q \in [1, 2^{d-1}]$): Section 2.1 (`00__main_arXiv.tex` L341–342).
* Moment generating functions and partial derivatives: Supplementary Material S.C
  (`\label{app:mgf}`, `00__main_arXiv.tex` L1645–1684).
-/

public section
noncomputable section
namespace Papers.arxiv_2501_13879

open Convexity MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal unitInterval

/-! ### Active component count on $\bm{\Omega}_{d,N}$ and $\mathbf{0}_d$ (§2.1) -/

/-- Set of zero-count coordinates $\{j : y_j = 0\}$ of a count vector $\mathbf{y} \in
\mathbb{N}^d$. -/
def zeroCoords {d : ℕ} (y : Fin d → ℕ) : Finset (Fin d) :=
  Finset.univ.filter fun j ↦ y j = 0

/-- Definitional unfolding of `zeroCoords`. -/
theorem zeroCoords_def {d : ℕ} (y : Fin d → ℕ) :
    zeroCoords y = Finset.univ.filter fun j ↦ y j = 0 := (rfl)

@[simp, grind =]
theorem mem_zeroCoords_iff {d : ℕ} {y : Fin d → ℕ} {j : Fin d} : j ∈ zeroCoords y ↔ y j = 0 := by
  simp [zeroCoords]

/-- A subset $K$ is contained in `zeroCoords y` iff $\sum_{k \in K} y_k = 0$. -/
theorem subset_zeroCoords_iff {d : ℕ} {y : Fin d → ℕ} {K : Finset (Fin d)} :
    K ⊆ zeroCoords y ↔ ∑ k ∈ K, y k = 0 := by
  simp [Finset.subset_iff, Finset.sum_eq_zero_iff]

@[simp]
theorem zeroCoords_zero (d : ℕ) : zeroCoords (0 : Fin d → ℕ) = Finset.univ := by
  ext j; simp

/-- For $N \ge 1$, the zero-count coordinates of `Pi.single j N` are precisely $\{j\}^c$. -/
theorem zeroCoords_single {d N : ℕ} (hN : 1 ≤ N) (j : Fin d) :
    zeroCoords (Pi.single j N) = ({j} : Finset (Fin d))ᶜ := by
  ext k; simp only [mem_zeroCoords_iff, Finset.mem_compl, Finset.mem_singleton]
  by_cases hkj : k = j
  · subst hkj; simp; omega
  · simp [hkj]

/-- For $N \ge 1$ and $\mathbf{y} \in \bm{\Omega}_{d,N}$, `zeroCoords y ≠ Finset.univ`. -/
theorem zeroCoords_ne_univ_of_mem_multinomialSupport {d N : ℕ} (hN : 1 ≤ N) {y : Fin d → ℕ}
    (hy : y ∈ multinomialSupport d N) : zeroCoords y ≠ Finset.univ := by
  intro huniv
  have h0 : ∀ j : Fin d, y j = 0 := fun j ↦ mem_zeroCoords_iff.mp (huniv ▸ Finset.mem_univ j)
  have hsum : ∑ j : Fin d, y j = N := mem_multinomialSupport_iff.mp hy
  simp only [h0, Finset.sum_const_zero] at hsum; omega

/-- For $N \ge 1$ and $\mathbf{y} \in \bm{\Omega}_{d,N}$, $q = \lvert\mathrm{zero}(\mathbf{y})
\rvert \le d - 1$. -/
theorem card_zeroCoords_le_sub_one {d N : ℕ} (hN : 1 ≤ N) {y : Fin d → ℕ}
    (hy : y ∈ multinomialSupport d N) : (zeroCoords y).card ≤ d - 1 := by
  have hss : zeroCoords y ⊂ Finset.univ :=
    Finset.ssubset_univ_iff.mpr (zeroCoords_ne_univ_of_mem_multinomialSupport hN hy)
  have hlt : (zeroCoords y).card < d := by simpa [Fintype.card_fin] using Finset.card_lt_card hss
  omega

/-- The power set of `zeroCoords y` has cardinality $2^q$ where $q = \lvert\mathrm{zero}(
\mathbf{y})\rvert$. -/
theorem card_powerset_zeroCoords {d : ℕ} (y : Fin d → ℕ) :
    (zeroCoords y).powerset.card = 2 ^ (zeroCoords y).card := Finset.card_powerset _

/-- For $N \ge 1$ and $\mathbf{y} \in \bm{\Omega}_{d,N}$, $2^q \in [1, 2^{d-1}]$. -/
theorem card_powerset_zeroCoords_bounds {d N : ℕ} (hN : 1 ≤ N) {y : Fin d → ℕ}
    (hy : y ∈ multinomialSupport d N) :
    1 ≤ (zeroCoords y).powerset.card ∧ (zeroCoords y).powerset.card ≤ 2 ^ (d - 1) := by
  rw [card_powerset_zeroCoords]
  exact ⟨Nat.one_le_two_pow,
    Nat.pow_le_pow_right (by decide) (card_zeroCoords_le_sub_one hN hy)⟩

/-- When $\mathbf{y}$ has no zero coordinates ($q = 0$), only $\emptyset$ is active. -/
theorem powerset_zeroCoords_of_card_eq_zero {d : ℕ} {y : Fin d → ℕ}
    (hq : (zeroCoords y).card = 0) : (zeroCoords y).powerset = {∅} := by
  rw [Finset.card_eq_zero.mp hq, Finset.powerset_empty]

theorem card_powerset_zeroCoords_of_card_eq_zero {d : ℕ} {y : Fin d → ℕ}
    (hq : (zeroCoords y).card = 0) : (zeroCoords y).powerset.card = 1 := by
  rw [powerset_zeroCoords_of_card_eq_zero hq, Finset.card_singleton]

private lemma zanimMeasure_real_apply_sum' {d : ℕ} (N : ℕ) (θ : StdSimplex ℝ≥0 (Fin d))
    (ζ : Fin d → I) (s : Set (Fin d → ℕ)) :
    (zanimMeasure N θ ζ).real s =
      ∑ S : Finset (Fin d), subsetWeight (zetaReal ζ) S * (zanimSubsetComponent N θ S).real s := by
  rw [measureReal_def, zanimMeasure_def]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_sum fun S _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (by have := isProbabilityMeasure_zanimSubsetComponent N θ S; exact measure_ne_top _ _)]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (subsetWeight_nonneg (zetaReal_mem_Icc ζ) S), ← measureReal_def]

private lemma zanimSubsetComponent_real_singleton_eq_zero_of_not_subset {d N : ℕ}
    (θ : StdSimplex ℝ≥0 (Fin d)) {y : Fin d → ℕ} (hy : y ∈ multinomialSupport d N)
    {S : Finset (Fin d)} (hS : ¬ S ⊆ zeroCoords y) :
    (zanimSubsetComponent N θ S).real {y} = 0 := by
  obtain ⟨k, hkS, hky⟩ : ∃ k ∈ S, y k ≠ 0 := by
    rw [Finset.not_subset] at hS; rcases hS with ⟨k, hkS, hk0⟩
    exact ⟨k, hkS, fun h ↦ hk0 (mem_zeroCoords_iff.mpr h)⟩
  have hy0 : y ≠ 0 := fun h ↦ hky (by simp [h])
  rw [zanimSubsetComponent_def]; split_ifs with hpos
  · rw [measureReal_def, multinomialMeasure_singleton,
      ite_eq_left_iff.mpr (fun h ↦ absurd (mem_multinomialSupport_iff.mp hy) h),
      multinomialWeight_toReal, multinomialWeightReal_def]
    have hw0 : ((reducedSimplexOfPos θ S hpos).weights k : ℝ) = 0 := by
      rw [reducedSimplexOfPos_weights_apply, reducedThetaZero_of_mem θ hkS]
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (by rw [hw0, zero_pow hky]), mul_zero]
  · rw [diracZeroMeasure_real_singleton, ite_eq_right_iff.mpr (fun h ↦ absurd h hy0)]

/-- For $\mathbf{y} \in \bm{\Omega}_{d,N}$, the $\mathrm{ZANIM}$ probability mass at
$\{\mathbf{y}\}$ reduces to the sum over `(zeroCoords y).powerset`. -/
theorem zanimMeasure_real_singleton_eq_sum_powerset_zeroCoords {d N : ℕ}
    (θ : StdSimplex ℝ≥0 (Fin d)) (ζ : Fin d → I) {y : Fin d → ℕ}
    (hy : y ∈ multinomialSupport d N) :
    (zanimMeasure N θ ζ).real {y} =
      ∑ S ∈ (zeroCoords y).powerset,
        subsetWeight (zetaReal ζ) S * (zanimSubsetComponent N θ S).real {y} := by
  rw [zanimMeasure_real_apply_sum']; symm
  refine Finset.sum_subset (Finset.subset_univ _) fun S _ hS ↦ ?_
  rw [Finset.mem_powerset] at hS
  rw [zanimSubsetComponent_real_singleton_eq_zero_of_not_subset θ hy hS, mul_zero]

/-- When $\mathbf{y} \in \bm{\Omega}_{d,N}$ has no zero coordinates ($q = 0$), only the
full-dimensional multinomial component contributes. -/
theorem zanimMeasure_real_singleton_of_card_zeroCoords_eq_zero {d N : ℕ}
    (θ : StdSimplex ℝ≥0 (Fin d)) (ζ : Fin d → I) {y : Fin d → ℕ}
    (hy : y ∈ multinomialSupport d N) (hq : (zeroCoords y).card = 0) :
    (zanimMeasure N θ ζ).real {y} =
      etaAllActive (zetaReal ζ) * (multinomialMeasure N θ).real {y} := by
  rw [zanimMeasure_real_singleton_eq_sum_powerset_zeroCoords θ ζ hy,
    powerset_zeroCoords_of_card_eq_zero hq, Finset.sum_singleton, subsetWeight_empty,
    zanimSubsetComponent_empty]

/-- For $N \ge 1$ and $\mathbf{y} \in \bm{\Omega}_{d,N}$, $\{j\}^c \in \mathcal{P}(
\mathrm{zero}(\mathbf{y}))$ iff $\mathbf{y} = N \mathbf{e}_j$. -/
theorem compl_singleton_mem_powerset_zeroCoords_iff {d N : ℕ} (hN : 1 ≤ N) {y : Fin d → ℕ}
    (hy : y ∈ multinomialSupport d N) (j : Fin d) :
    ({j} : Finset (Fin d))ᶜ ∈ (zeroCoords y).powerset ↔ y = Pi.single j N := by
  rw [Finset.mem_powerset]; constructor
  · intro hsub
    have hzero : ∀ k ≠ j, y k = 0 := fun k hkj ↦
      mem_zeroCoords_iff.mp (hsub (Finset.mem_compl.mpr (Finset.notMem_singleton.mpr hkj)))
    have hsum : ∑ i, y i = N := mem_multinomialSupport_iff.mp hy
    have hsplit := Finset.add_sum_erase Finset.univ y (Finset.mem_univ j)
    have her : ∑ k ∈ Finset.univ.erase j, y k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ hzero k (Finset.mem_erase.mp hk).1
    rw [her, add_zero, hsum] at hsplit
    ext k; by_cases hkj : k = j
    · subst hkj; simp [hsplit]
    · simp [hzero k hkj, Pi.single_eq_of_ne hkj]
  · intro hyj; subst hyj; rw [zeroCoords_single hN j]

/-- For $N \ge 1$ and $\mathbf{y} \in \bm{\Omega}_{d,N}$, $q = d - 1$ iff $\mathbf{y} =
N \mathbf{e}_j$ for some category $j$. -/
theorem card_zeroCoords_eq_sub_one_iff {d N : ℕ} (hN : 1 ≤ N) {y : Fin d → ℕ}
    (hy : y ∈ multinomialSupport d N) :
    (zeroCoords y).card = d - 1 ↔ ∃ j : Fin d, y = Pi.single j N := by
  constructor
  · intro hq
    have hd1 : 1 ≤ d := by
      by_contra hd0; have hle : d = 0 := by omega
      subst hle; have hsum : ∑ j : Fin 0, y j = N := mem_multinomialSupport_iff.mp hy
      simp at hsum; omega
    have hcompl : (zeroCoords y)ᶜ.card = 1 := by
      have hadd := Finset.card_add_card_compl (zeroCoords y); rw [Fintype.card_fin] at hadd; omega
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcompl
    refine ⟨j, (compl_singleton_mem_powerset_zeroCoords_iff hN hy j).mp ?_⟩
    rw [Finset.mem_powerset, ← hj, compl_compl]
  · rintro ⟨j, rfl⟩
    rw [zeroCoords_single hN j, Finset.card_compl, Fintype.card_fin, Finset.card_singleton]

/-- For $N \ge 1$, the unit-multiple count vectors `Pi.single j N` are pairwise distinct. -/
theorem pi_single_inj_of_pos {d N : ℕ} (hN : 1 ≤ N) {j k : Fin d}
    (h : (Pi.single j N : Fin d → ℕ) = Pi.single k N) : j = k := by
  by_contra hjk; have hj := congrFun h j
  rw [Pi.single_eq_same, Pi.single_eq_of_ne hjk] at hj; omega

/-- Partition of `(zeroCoords y).powerset` when $q < d - 1$ ($d \ge 2$). -/
theorem powerset_zeroCoords_partition_of_card_lt {d : ℕ} (hd : 2 ≤ d) {y : Fin d → ℕ}
    (hlt : (zeroCoords y).card < d - 1) :
    (zeroCoords y).powerset =
        insert ∅ ((zeroInflationSubsets d).filter fun K ↦ K ⊆ zeroCoords y) ∧
      (∅ : Finset (Fin d)) ∉ (zeroInflationSubsets d).filter fun K ↦ K ⊆ zeroCoords y := by
  refine ⟨?_, by simp [mem_zeroInflationSubsets_iff]⟩
  ext S; simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_filter,
    mem_zeroInflationSubsets_iff]
  constructor
  · intro hS; by_cases h0 : S.card = 0
    · exact Or.inl (Finset.card_eq_zero.mp h0)
    · have hle : S.card ≤ (zeroCoords y).card := Finset.card_le_card hS
      exact Or.inr ⟨⟨by omega, by omega⟩, hS⟩
  · rintro (rfl | ⟨_, hS⟩)
    · exact Finset.empty_subset _
    · exact hS

/-- Partition of `(zeroCoords y).powerset` when $\mathbf{y} = N \mathbf{e}_j$ ($q = d - 1$). -/
theorem powerset_zeroCoords_partition_of_eq_single {d N : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N)
    (j : Fin d) :
    (zeroCoords (Pi.single j N)).powerset =
        insert ∅ (insert ({j} : Finset (Fin d))ᶜ
          ((zeroInflationSubsets d).filter fun K ↦ K ⊆ zeroCoords (Pi.single j N))) ∧
      (∅ : Finset (Fin d)) ∉ insert ({j} : Finset (Fin d))ᶜ
        ((zeroInflationSubsets d).filter fun K ↦ K ⊆ zeroCoords (Pi.single j N)) ∧
      ({j} : Finset (Fin d))ᶜ ∉
        (zeroInflationSubsets d).filter fun K ↦ K ⊆ zeroCoords (Pi.single j N) := by
  have hcard_compl : (({j} : Finset (Fin d))ᶜ).card = d - 1 := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_singleton]
  have hemp : (∅ : Finset (Fin d)) ∉ insert ({j} : Finset (Fin d))ᶜ
      ((zeroInflationSubsets d).filter fun K ↦ K ⊆ zeroCoords (Pi.single j N)) := by
    simp only [Finset.mem_insert, Finset.mem_filter, mem_zeroInflationSubsets_iff,
      Finset.card_empty]
    rintro (h | ⟨⟨h1, _⟩, _⟩)
    · have hc := congrArg Finset.card h; rw [Finset.card_empty, hcard_compl] at hc; omega
    · omega
  have hcompl_not : ({j} : Finset (Fin d))ᶜ ∉
      (zeroInflationSubsets d).filter fun K ↦ K ⊆ zeroCoords (Pi.single j N) := by
    simp only [Finset.mem_filter, mem_zeroInflationSubsets_iff, hcard_compl]
    rintro ⟨⟨_, h2⟩, _⟩; omega
  refine ⟨?_, hemp, hcompl_not⟩
  ext S; simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_filter,
    mem_zeroInflationSubsets_iff, zeroCoords_single hN j]
  constructor
  · intro hS; by_cases h0 : S.card = 0
    · exact Or.inl (Finset.card_eq_zero.mp h0)
    have hle : S.card ≤ d - 1 := by simpa [hcard_compl] using Finset.card_le_card hS
    by_cases htop : S.card = d - 1
    · right; left; exact Finset.eq_of_subset_of_card_le hS (by rw [hcard_compl, htop])
    · right; right; exact ⟨⟨by omega, by omega⟩, hS⟩
  · rintro (rfl | rfl | ⟨_, hS⟩)
    · exact Finset.empty_subset _
    · exact Finset.Subset.refl _
    · exact hS

/-- Active-component PMF decomposition and $2^q$ component-count identity for $\mathbf{y} \in
\bm{\Omega}_{d,N}$ ($d \ge 2$, $N \ge 1$, $\theta_i > 0$). -/
theorem zanimMeasure_real_singleton_eq_active_components {d N : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N)
    (θ : StdSimplex ℝ≥0 (Fin d)) (hθ : ∀ i, 0 < θ.weights i) (ζ : Fin d → I)
    {y : Fin d → ℕ} (hy : y ∈ multinomialSupport d N) :
    (zanimMeasure N θ ζ).real {y} =
      etaAllActive (zetaReal ζ) * (multinomialMeasure N θ).real {y} +
      (∑ j ∈ Finset.univ.filter (fun j ↦ y = Pi.single j N), etaSingleActive (zetaReal ζ) j) +
      (∑ K ∈ (zeroInflationSubsets d).filter (fun K ↦ K ⊆ zeroCoords y),
        etaSubset (zetaReal ζ) K *
          (multinomialMeasure N (reducedSimplexOrSelf θ K)).real {y}) ∧
    1 + (Finset.univ.filter (fun j ↦ y = Pi.single j N)).card +
      ((zeroInflationSubsets d).filter (fun K ↦ K ⊆ zeroCoords y)).card =
      2 ^ (zeroCoords y).card := by
  have hsub_eq : ∀ K ∈ zeroInflationSubsets d,
      subsetWeight (zetaReal ζ) K * (zanimSubsetComponent N θ K).real {y} =
        etaSubset (zetaReal ζ) K *
          (multinomialMeasure N (reducedSimplexOrSelf θ K)).real {y} := fun K hK ↦ by
    have hpos : 0 < ∑ j ∈ Kᶜ, θ.weights j := sum_compl_weights_pos_of_ne_univ θ hθ
      (nonempty_and_ne_univ_of_mem_zeroInflationSubsets hK).2
    rw [subsetWeight_def, ← etaSubset_def, zanimSubsetComponent_def, reducedSimplexOrSelf_def,
      dite_eq_left_of_eq_true (eq_true hpos), dite_eq_left_of_eq_true (eq_true hpos)]
  have hle : (zeroCoords y).card ≤ d - 1 := card_zeroCoords_le_sub_one hN hy
  by_cases htop : (zeroCoords y).card = d - 1
  · obtain ⟨j, rfl⟩ := (card_zeroCoords_eq_sub_one_iff hN hy).mp htop
    have hfilt_single : Finset.univ.filter (fun k : Fin d ↦
        (Pi.single j N : Fin d → ℕ) = (Pi.single k N : Fin d → ℕ)) = {j} := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h ↦ (pi_single_inj_of_pos hN h).symm, fun h ↦ h ▸ rfl⟩
    obtain ⟨hpart, hemp, hcompl⟩ := powerset_zeroCoords_partition_of_eq_single hd hN j
    refine ⟨?_, ?_⟩
    · rw [zanimMeasure_real_singleton_eq_sum_powerset_zeroCoords θ ζ hy, hpart,
        Finset.sum_insert hemp, Finset.sum_insert hcompl, subsetWeight_empty,
        zanimSubsetComponent_empty, subsetWeight_compl_singleton,
        zanimSubsetComponent_compl_singleton N hθ, singleCategoryMeasure_real_singleton,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one, hfilt_single, Finset.sum_singleton,
        Finset.sum_congr rfl fun K hK ↦ hsub_eq K (Finset.mem_filter.mp hK).1]; ring
    · have hcard := card_powerset_zeroCoords (Pi.single j N)
      rw [hpart, Finset.card_insert_of_notMem hemp,
        Finset.card_insert_of_notMem hcompl] at hcard
      rw [hfilt_single, Finset.card_singleton]; omega
  · have hlt : (zeroCoords y).card < d - 1 := lt_of_le_of_ne hle htop
    have hno_single : ∀ j : Fin d, y ≠ Pi.single j N := fun j hj ↦
      htop ((card_zeroCoords_eq_sub_one_iff hN hy).mpr ⟨j, hj⟩)
    have hfilt_empty : Finset.univ.filter (fun j : Fin d ↦ y = Pi.single j N) = ∅ := by
      ext j; simp [hno_single j]
    obtain ⟨hpart, hemp⟩ := powerset_zeroCoords_partition_of_card_lt hd hlt
    refine ⟨?_, ?_⟩
    · rw [zanimMeasure_real_singleton_eq_sum_powerset_zeroCoords θ ζ hy, hpart,
        Finset.sum_insert hemp, subsetWeight_empty, zanimSubsetComponent_empty, hfilt_empty,
        Finset.sum_empty, add_zero,
        Finset.sum_congr rfl fun K hK ↦ hsub_eq K (Finset.mem_filter.mp hK).1]
    · have hcard := card_powerset_zeroCoords y
      rw [hpart, Finset.card_insert_of_notMem hemp] at hcard
      rw [hfilt_empty, Finset.card_empty, add_zero]; omega

/-- For $N \ge 1$ and $\theta_i > 0$, every $S \neq \mathrm{univ}$ assigns zero mass to
$\mathbf{0}_d$. -/
theorem zanimSubsetComponent_real_singleton_zero_eq_ite {d N : ℕ} (hN : 1 ≤ N)
    {θ : StdSimplex ℝ≥0 (Fin d)} (hθ : ∀ i, 0 < θ.weights i) (S : Finset (Fin d)) :
    (zanimSubsetComponent N θ S).real {0} = if S = Finset.univ then 1 else 0 := by
  by_cases hS : S = Finset.univ
  · subst hS; rw [zanimSubsetComponent_univ, diracZeroMeasure_real_singleton]; simp
  · have hpos : 0 < ∑ j ∈ Sᶜ, θ.weights j := sum_compl_weights_pos_of_ne_univ θ hθ hS
    have hsum0 : ∑ j : Fin d, (0 : Fin d → ℕ) j ≠ N := by simp; omega
    rw [zanimSubsetComponent_def, dite_eq_left_of_eq_true (eq_true hpos), measureReal_def,
      multinomialMeasure_singleton, ite_eq_right_iff.mpr (fun h ↦ absurd h hsum0),
      ENNReal.toReal_zero, ite_eq_right_iff.mpr (fun h ↦ absurd h hS)]

/-- For $N \ge 1$ and $\theta_i > 0$, only $S = \mathrm{univ}$ contributes at $\mathbf{0}_d$,
giving $\eta_0$. -/
theorem zanimMeasure_real_singleton_zero_eq_sum_singleton_univ {d N : ℕ} (hN : 1 ≤ N)
    {θ : StdSimplex ℝ≥0 (Fin d)} (hθ : ∀ i, 0 < θ.weights i) (ζ : Fin d → I) :
    (zanimMeasure N θ ζ).real {0} =
        ∑ S ∈ ({Finset.univ} : Finset (Finset (Fin d))),
          subsetWeight (zetaReal ζ) S * (zanimSubsetComponent N θ S).real {0} ∧
      (zanimMeasure N θ ζ).real {0} = etaAllZero (zetaReal ζ) := by
  have heval : (zanimMeasure N θ ζ).real {0} =
      ∑ S ∈ ({Finset.univ} : Finset (Finset (Fin d))),
        subsetWeight (zetaReal ζ) S * (zanimSubsetComponent N θ S).real {0} := by
    rw [zanimMeasure_real_apply_sum']; symm
    refine Finset.sum_subset (Finset.subset_univ _) fun S _ hS ↦ ?_
    rw [Finset.mem_singleton] at hS
    rw [zanimSubsetComponent_real_singleton_zero_eq_ite hN hθ S,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hS), mul_zero]
  refine ⟨heval, ?_⟩
  rw [heval, Finset.sum_singleton, subsetWeight_univ,
    zanimSubsetComponent_real_singleton_zero_eq_ite hN hθ Finset.univ]; simp

/-! ### Finite-mixture MGF decomposition and component MGFs (Supp. Mat. S.C) -/

/-- Moment generating function under a finite mixture $\sum_{k \in s} w_k \mu_k$ ($w_k \ge 0$)
equals the weighted sum of component MGFs. -/
theorem mgf_finset_sum_ofReal_smul {X κ : Type*} [MeasurableSpace X] (s : Finset κ)
    {w : κ → ℝ} (hw : ∀ k ∈ s, 0 ≤ w k) {μ : κ → Measure X} {g : X → ℝ} {u : ℝ}
    (hg : ∀ k ∈ s, Integrable (fun y ↦ Real.exp (u * g y)) (μ k)) :
    mgf g (∑ k ∈ s, ENNReal.ofReal (w k) • μ k) u = ∑ k ∈ s, w k * mgf g (μ k) u := by
  simpa [mgf] using integral_finset_sum_ofReal_smul s hw hg

/-- MGF of the all-zeros Dirac measure $\delta_{\mathbf{0}_d}$ at $\mathbf{t}$ is $1$. -/
theorem mgf_diracZeroMeasure (d : ℕ) (t : Fin d → ℝ) :
    mgf (fun y : Fin d → ℕ ↦ ∑ j, t j * (y j : ℝ)) (diracZeroMeasure d) 1 = 1 := by
  rw [diracZeroMeasure_def, mgf_dirac']; simp

/-- MGF of the $N$-inflated single-category measure $\mathbf{E}_d^{(j)}$ at $\mathbf{t}$ is
$\exp(N t_j)$. -/
theorem mgf_singleCategoryMeasure {d : ℕ} (N : ℕ) (j : Fin d) (t : Fin d → ℝ) :
    mgf (fun y : Fin d → ℕ ↦ ∑ i, t i * (y i : ℝ)) (singleCategoryMeasure N j) 1 =
      Real.exp ((N : ℝ) * t j) := by
  rw [singleCategoryMeasure_def, mgf_dirac']
  have hsum : (∑ i : Fin d, t i * ((Pi.single j N : Fin d → ℕ) i : ℝ)) = (N : ℝ) * t j := by
    rw [Finset.sum_eq_single j]
    · simp [mul_comm]
    · intro i _ hij; simp [Pi.single_eq_of_ne hij]
    · simp
  rw [one_mul, hsum]

private lemma mgf_linear_eq_mgf_inner_map {ι : Type*} [Fintype ι]
    (μ : Measure (ι → ℕ)) (t : ι → ℝ) :
    mgf (fun y : ι → ℕ ↦ ∑ j, t j * (y j : ℝ)) μ 1 =
      mgf (fun x : EuclideanSpace ℝ ι ↦
        inner ℝ ((EuclideanSpace.equiv ι ℝ).symm t) x) (μ.map multinomialToEuclidean) 1 := by
  have hmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ ι ↦
      Real.exp (1 * inner ℝ ((EuclideanSpace.equiv ι ℝ).symm t) x))
      (μ.map multinomialToEuclidean) := by fun_prop
  rw [mgf_map measurable_multinomialToEuclidean.aemeasurable hmeas]
  refine mgf_congr (ae_of_all _ fun y ↦ ?_)
  dsimp only [Function.comp_def]
  rw [inner_multinomialToEuclidean]; rfl

/-- MGF of $\mathrm{Multinomial}_d[N, \mathbf{p}]$ at $\mathbf{t}$ equals $(\sum_{j=1}^d p_j
\exp(t_j))^N$. -/
theorem mgf_multinomialMeasure {d : ℕ} (N : ℕ) (p : StdSimplex ℝ≥0 (Fin d)) (t : Fin d → ℝ) :
    mgf (fun y : Fin d → ℕ ↦ ∑ j, t j * (y j : ℝ)) (multinomialMeasure N p) 1 =
      (∑ j : Fin d, (p.weights j : ℝ) * Real.exp (t j)) ^ N := by
  rw [mgf_linear_eq_mgf_inner_map, mgf_inner_multinomial]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  change (p.weights j : ℝ) * Real.exp (1 * t j) = (p.weights j : ℝ) * Real.exp (t j); rw [one_mul]

private lemma mgf_subtype_dirichletMultinomial {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] (N : ℕ) {a : ι → ℝ} (ha : ∀ i, 0 < a i) (t : ι → ℝ) :
    mgf (fun y : ι → ℕ ↦ ∑ i, t i * (y i : ℝ)) (dirichletMultinomialMeasure N a) 1 =
      ∑ k ∈ Finset.piAntidiag Finset.univ N,
        (((N.factorial : ℝ) / ∏ i, ((k i).factorial : ℝ)) *
          (Real.Gamma (∑ i, a i) / Real.Gamma ((∑ i, a i) + (N : ℝ)) *
            ∏ i, Real.Gamma (a i + (k i : ℝ)) / Real.Gamma (a i))) *
          Real.exp (∑ i, t i * (k i : ℝ)) := by
  rw [mgf_linear_eq_mgf_inner_map, mgf_inner_dirichletMultinomialMeasure ha]
  refine Finset.sum_congr (by convert rfl) fun k _ ↦ ?_
  rw [one_mul]; rfl

/-- MGF of $\mathrm{DM}_d[N, \bm{\alpha}]$ at $\mathbf{t}$ via
`TauCeti.Probability.mgf_inner_dirichletMultinomialMeasure`. -/
theorem mgf_dirichletMultinomialMeasure {d : ℕ} [NeZero d] (N : ℕ) {α : Fin d → ℝ}
    (hα : ∀ i, 0 < α i) (t : Fin d → ℝ) :
    mgf (fun y : Fin d → ℕ ↦ ∑ j, t j * (y j : ℝ)) (dirichletMultinomialMeasure N α) 1 =
      ∑ k ∈ Finset.piAntidiag Finset.univ N,
        (((N.factorial : ℝ) / ∏ i, ((k i).factorial : ℝ)) *
          (Real.Gamma (alphaSum α) / Real.Gamma (alphaSum α + (N : ℝ)) *
            ∏ i, Real.Gamma (α i + (k i : ℝ)) / Real.Gamma (α i))) *
          Real.exp (∑ i, t i * (k i : ℝ)) := by
  simpa [alphaSum_def] using mgf_subtype_dirichletMultinomial N hα t

private lemma sum_compl_subtype_eq' {d : ℕ} {M : Type*} [AddCommMonoid M]
    (K : Finset (Fin d)) (g : Fin d → M) :
    (∑ j : {j : Fin d // j ∉ K}, g j.1) = ∑ j ∈ Kᶜ, g j :=
  Finset.sum_bij (fun j _ ↦ j.1) (fun j _ ↦ Finset.mem_compl.mpr j.2)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun j hj ↦ ⟨⟨j, Finset.mem_compl.mp hj⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

private lemma nonempty_subtype_compl_of_ne_univ {d : ℕ} {K : Finset (Fin d)}
    (hK : K ≠ Finset.univ) : Nonempty {j : Fin d // j ∉ K} := by
  by_contra hemp; rw [not_nonempty_iff] at hemp
  exact hK (Finset.eq_univ_iff_forall.mpr fun j ↦ by by_contra hj; exact hemp.false ⟨j, hj⟩)

private lemma mgf_linear_map_zeroExtend {d : ℕ} {K : Finset (Fin d)}
    (μ : Measure ({j : Fin d // j ∉ K} → ℕ)) (t : Fin d → ℝ) :
    mgf (fun y : Fin d → ℕ ↦ ∑ j, t j * (y j : ℝ)) (μ.map (zeroExtendCount K)) 1 =
      mgf (fun ySub : {j : Fin d // j ∉ K} → ℕ ↦ ∑ j, t j.1 * (ySub j : ℝ)) μ 1 := by
  have hmeas : AEStronglyMeasurable (fun y : Fin d → ℕ ↦ Real.exp (1 * ∑ j, t j * (y j : ℝ)))
      (μ.map (zeroExtendCount K)) := Measurable.of_discrete.aestronglyMeasurable
  rw [mgf_map Measurable.of_discrete.aemeasurable hmeas]
  refine mgf_congr (ae_of_all _ fun ySub ↦ ?_)
  dsimp only [Function.comp_def]
  rw [← Finset.sum_add_sum_compl K,
    Finset.sum_eq_zero (fun k hk ↦ by rw [zeroExtendCount_of_mem ySub hk]; simp), zero_add,
    ← sum_compl_subtype_eq' K (fun j ↦ t j * (zeroExtendCount K ySub j : ℝ))]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [zeroExtendCount_of_notMem ySub j.2]

/-- MGF of the reduced Dirichlet-multinomial component `reducedDirichletMultinomialMeasure N α K`
at $\mathbf{t}$ for $\mathcal{K} \neq \mathrm{univ}$. -/
theorem mgf_reducedDirichletMultinomialMeasure {d : ℕ} (N : ℕ) {α : Fin d → ℝ}
    (hα : ∀ i, 0 < α i) {K : Finset (Fin d)} (hK : K ≠ Finset.univ) (t : Fin d → ℝ) :
    mgf (fun y : Fin d → ℕ ↦ ∑ j, t j * (y j : ℝ))
        (reducedDirichletMultinomialMeasure N α K) 1 =
      ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset {j : Fin d // j ∉ K}) N,
        (((N.factorial : ℝ) / ∏ i, ((k i).factorial : ℝ)) *
          (Real.Gamma (alphaSubsetSum α K) / Real.Gamma (alphaSubsetSum α K + (N : ℝ)) *
            ∏ i, Real.Gamma (α i.1 + (k i : ℝ)) / Real.Gamma (α i.1))) *
          Real.exp (∑ i, t i.1 * (k i : ℝ)) := by
  have hne := nonempty_subtype_compl_of_ne_univ hK
  rw [reducedDirichletMultinomialMeasure_def, dite_eq_left_of_eq_true (eq_true hne),
    mgf_linear_map_zeroExtend,
    @mgf_subtype_dirichletMultinomial {j : Fin d // j ∉ K} _ hne _ N (fun m ↦ α m.1)
      (fun m ↦ hα m.1) (fun m ↦ t m.1),
    sum_compl_subtype_eq' K α, ← alphaSubsetSum_def α K]

/-- Every real observable on `Fin d → ℕ` has full exponential-integrability domain under
`zanimMeasure`. -/
theorem integrableExpSet_zanimMeasure {d : ℕ} (N : ℕ) (θ : StdSimplex ℝ≥0 (Fin d))
    (ζ : Fin d → I) (g : (Fin d → ℕ) → ℝ) :
    integrableExpSet g (zanimMeasure N θ ζ) = Set.univ :=
  Set.eq_univ_of_forall fun u ↦ integrable_zanimMeasure N θ ζ (fun y ↦ Real.exp (u * g y))

/-- For $d \ge 2$ and $\alpha_i > 0$, every real observable on `Fin d → ℕ` has full
exponential-integrability domain under `zanidmMeasure`. -/
theorem integrableExpSet_zanidmMeasure {d : ℕ} (hd : 2 ≤ d) (N : ℕ) {α : Fin d → ℝ}
    (hα : ∀ i, 0 < α i) (ζ : Fin d → I) (g : (Fin d → ℕ) → ℝ) :
    integrableExpSet g (zanidmMeasure N α ζ) = Set.univ :=
  Set.eq_univ_of_forall fun u ↦ integrable_zanidmMeasure hd N hα ζ (fun y ↦ Real.exp (u * g y))

/-! ### $\mathrm{ZANIM}$ and $\mathrm{ZANIDM}$ MGFs ($\label{eq:zanim_mgf_deriv}$) -/

private lemma mgf_four_group_mixture {d : ℕ} {μ μ₀ μFull : Measure (Fin d → ℕ)}
    {μSingle : Fin d → Measure (Fin d → ℕ)} {μSub : Finset (Fin d) → Measure (Fin d → ℕ)}
    (ζ : Fin d → I)
    (hmix : μ = ENNReal.ofReal (etaAllZero (zetaReal ζ)) • μ₀ +
      (∑ k : Fin d, ENNReal.ofReal (etaSingleActive (zetaReal ζ) k) • μSingle k) +
      ENNReal.ofReal (etaAllActive (zetaReal ζ)) • μFull +
      ∑ K ∈ zeroInflationSubsets d, ENNReal.ofReal (etaSubset (zetaReal ζ) K) • μSub K)
    {g : (Fin d → ℕ) → ℝ} {u : ℝ} (h₀ : Integrable (fun y ↦ Real.exp (u * g y)) μ₀)
    (hSingle : ∀ k, Integrable (fun y ↦ Real.exp (u * g y)) (μSingle k))
    (hFull : Integrable (fun y ↦ Real.exp (u * g y)) μFull)
    (hSub : ∀ K ∈ zeroInflationSubsets d, Integrable (fun y ↦ Real.exp (u * g y)) (μSub K)) :
    mgf g μ u = etaAllZero (zetaReal ζ) * mgf g μ₀ u +
      (∑ k : Fin d, etaSingleActive (zetaReal ζ) k * mgf g (μSingle k) u) +
      etaAllActive (zetaReal ζ) * mgf g μFull u +
      ∑ K ∈ zeroInflationSubsets d, etaSubset (zetaReal ζ) K * mgf g (μSub K) u := by
  have hz := zetaReal_mem_Icc ζ
  have hi₀ : Integrable (fun y ↦ Real.exp (u * g y))
      (ENNReal.ofReal (etaAllZero (zetaReal ζ)) • μ₀) :=
    h₀.smul_measure ENNReal.ofReal_ne_top
  have hiS : Integrable (fun y ↦ Real.exp (u * g y))
      (∑ k : Fin d, ENNReal.ofReal (etaSingleActive (zetaReal ζ) k) • μSingle k) := by
    rw [integrable_finsetSum_measure]
    exact fun k _ ↦ (hSingle k).smul_measure ENNReal.ofReal_ne_top
  have hiF : Integrable (fun y ↦ Real.exp (u * g y))
      (ENNReal.ofReal (etaAllActive (zetaReal ζ)) • μFull) :=
    hFull.smul_measure ENNReal.ofReal_ne_top
  have hiSub : Integrable (fun y ↦ Real.exp (u * g y))
      (∑ K ∈ zeroInflationSubsets d, ENNReal.ofReal (etaSubset (zetaReal ζ) K) • μSub K) := by
    rw [integrable_finsetSum_measure]
    exact fun K hK ↦ (hSub K hK).smul_measure ENNReal.ofReal_ne_top
  rw [hmix, mgf_add_measure ((hi₀.add_measure hiS).add_measure hiF) hiSub,
    mgf_add_measure (hi₀.add_measure hiS) hiF, mgf_add_measure hi₀ hiS,
    mgf_smul_measure, mgf_smul_measure,
    mgf_finset_sum_ofReal_smul Finset.univ (fun k _ ↦ etaSingleActive_nonneg hz k)
      (fun k _ ↦ hSingle k),
    mgf_finset_sum_ofReal_smul (zeroInflationSubsets d) (fun K _ ↦ etaSubset_nonneg hz K) hSub]
  simp only [ENNReal.toReal_ofReal (etaAllZero_nonneg hz),
    ENNReal.toReal_ofReal (etaAllActive_nonneg hz)]

/-- Four-group finite-mixture decomposition of the $\mathrm{ZANIM}$ MGF. -/
theorem mgf_zanimMeasure_eq_mixture {d : ℕ} (hd : 2 ≤ d) (N : ℕ)
    (θ : StdSimplex ℝ≥0 (Fin d)) (hθ : ∀ j, 0 < θ.weights j) (ζ : Fin d → I) (t : Fin d → ℝ) :
    mgf (fun y : Fin d → ℕ ↦ ∑ j, t j * (y j : ℝ)) (zanimMeasure N θ ζ) 1 =
      etaAllZero (zetaReal ζ) *
        mgf (fun y : Fin d → ℕ ↦ ∑ j, t j * (y j : ℝ)) (diracZeroMeasure d) 1 +
      (∑ j : Fin d, etaSingleActive (zetaReal ζ) j *
        mgf (fun y : Fin d → ℕ ↦ ∑ i, t i * (y i : ℝ)) (singleCategoryMeasure N j) 1) +
      etaAllActive (zetaReal ζ) *
        mgf (fun y : Fin d → ℕ ↦ ∑ j, t j * (y j : ℝ)) (multinomialMeasure N θ) 1 +
      ∑ K ∈ zeroInflationSubsets d, etaSubset (zetaReal ζ) K *
        mgf (fun y : Fin d → ℕ ↦ ∑ j, t j * (y j : ℝ))
          (multinomialMeasure N (reducedSimplexOrSelf θ K)) 1 :=
  mgf_four_group_mixture ζ (zanimMeasure_eq_finiteMixture hd N θ hθ ζ)
    (by rw [diracZeroMeasure_def]; exact integrable_dirac eNorm_lt_top)
    (fun k ↦ by rw [singleCategoryMeasure_def]; exact integrable_dirac eNorm_lt_top)
    (integrable_multinomialMeasure _ N θ) (fun _ _ ↦ integrable_multinomialMeasure _ N _)

/-- Closed-form moment generating function of $\mathrm{ZANIM}_d[N, \bm{\theta}, \bm{\zeta}]$
at $\mathbf{t} \in \mathbb{R}^d$. -/
theorem mgf_zanimMeasure {d : ℕ} (hd : 2 ≤ d) (N : ℕ) (θ : StdSimplex ℝ≥0 (Fin d))
    (hθ : ∀ j, 0 < θ.weights j) (ζ : Fin d → I) (t : Fin d → ℝ) :
    mgf (fun y : Fin d → ℕ ↦ ∑ j, t j * (y j : ℝ)) (zanimMeasure N θ ζ) 1 =
      etaAllZero (zetaReal ζ) +
      (∑ j : Fin d, etaSingleActive (zetaReal ζ) j * Real.exp ((N : ℝ) * t j)) +
      etaAllActive (zetaReal ζ) * (∑ j : Fin d, (θ.weights j : ℝ) * Real.exp (t j)) ^ N +
      ∑ K ∈ zeroInflationSubsets d,
        etaSubset (zetaReal ζ) K * (∑ j ∈ Kᶜ, reducedTheta θ K j * Real.exp (t j)) ^ N := by
  rw [mgf_zanimMeasure_eq_mixture hd N θ hθ ζ t, mgf_diracZeroMeasure, mul_one]
  simp_rw [mgf_singleCategoryMeasure, mgf_multinomialMeasure]
  congr 1; refine Finset.sum_congr rfl fun K hK ↦ ?_
  have hKne := (nonempty_and_ne_univ_of_mem_zeroInflationSubsets hK).2
  congr 2
  rw [← Finset.sum_add_sum_compl K, Finset.sum_eq_zero (fun k hk ↦ by
    rw [reducedSimplexOrSelf_weights_apply hθ hKne k, reducedThetaZero_of_mem θ hk, zero_mul]),
    zero_add]
  exact Finset.sum_congr rfl fun j hj ↦ by
    rw [reducedSimplexOrSelf_weights_apply hθ hKne j,
      reducedThetaZero_of_notMem θ (Finset.mem_compl.mp hj)]

private lemma integrable_reducedDirichletMultinomialMeasure' {d : ℕ} (N : ℕ) (α : Fin d → ℝ)
    (K : Finset (Fin d)) (g : (Fin d → ℕ) → ℝ) :
    Integrable g (reducedDirichletMultinomialMeasure N α K) := by
  rw [reducedDirichletMultinomialMeasure_def]; split_ifs with hne
  · rw [integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
      Measurable.of_discrete.aemeasurable]
    exact @integrable_dirichletMultinomialMeasure {j : Fin d // j ∉ K} _ hne _ _ _ N _
  · rw [diracZeroMeasure_def]; exact integrable_dirac eNorm_lt_top

/-- Four-group finite-mixture decomposition of the $\mathrm{ZANIDM}$ MGF. -/
theorem mgf_zanidmMeasure_eq_mixture {d : ℕ} [NeZero d] (hd : 2 ≤ d) (N : ℕ) {α : Fin d → ℝ}
    (hα : ∀ i, 0 < α i) (ζ : Fin d → I) (t : Fin d → ℝ) :
    mgf (fun y : Fin d → ℕ ↦ ∑ j, t j * (y j : ℝ)) (zanidmMeasure N α ζ) 1 =
      etaAllZero (zetaReal ζ) *
        mgf (fun y : Fin d → ℕ ↦ ∑ j, t j * (y j : ℝ)) (diracZeroMeasure d) 1 +
      (∑ j : Fin d, etaSingleActive (zetaReal ζ) j *
        mgf (fun y : Fin d → ℕ ↦ ∑ i, t i * (y i : ℝ)) (singleCategoryMeasure N j) 1) +
      etaAllActive (zetaReal ζ) *
        mgf (fun y : Fin d → ℕ ↦ ∑ j, t j * (y j : ℝ)) (dirichletMultinomialMeasure N α) 1 +
      ∑ K ∈ zeroInflationSubsets d, etaSubset (zetaReal ζ) K *
        mgf (fun y : Fin d → ℕ ↦ ∑ j, t j * (y j : ℝ))
          (reducedDirichletMultinomialMeasure N α K) 1 :=
  mgf_four_group_mixture ζ (zanidmMeasure_eq_finiteMixture hd N hα ζ)
    (by rw [diracZeroMeasure_def]; exact integrable_dirac eNorm_lt_top)
    (fun k ↦ by rw [singleCategoryMeasure_def]; exact integrable_dirac eNorm_lt_top)
    (integrable_dirichletMultinomialMeasure _ N α)
    (fun K _ ↦ integrable_reducedDirichletMultinomialMeasure' N α K _)

/-- Closed-form moment generating function of $\mathrm{ZANIDM}_d[N, \bm{\alpha}, \bm{\zeta}]$
at $\mathbf{t} \in \mathbb{R}^d$. -/
theorem mgf_zanidmMeasure {d : ℕ} [NeZero d] (hd : 2 ≤ d) (N : ℕ) {α : Fin d → ℝ}
    (hα : ∀ i, 0 < α i) (ζ : Fin d → I) (t : Fin d → ℝ) :
    mgf (fun y : Fin d → ℕ ↦ ∑ j, t j * (y j : ℝ)) (zanidmMeasure N α ζ) 1 =
      etaAllZero (zetaReal ζ) +
      (∑ j : Fin d, etaSingleActive (zetaReal ζ) j * Real.exp ((N : ℝ) * t j)) +
      etaAllActive (zetaReal ζ) * (∑ k ∈ Finset.piAntidiag Finset.univ N,
        (((N.factorial : ℝ) / ∏ i, ((k i).factorial : ℝ)) *
          (Real.Gamma (alphaSum α) / Real.Gamma (alphaSum α + (N : ℝ)) *
            ∏ i, Real.Gamma (α i + (k i : ℝ)) / Real.Gamma (α i))) *
          Real.exp (∑ i, t i * (k i : ℝ))) +
      ∑ K ∈ zeroInflationSubsets d, etaSubset (zetaReal ζ) K *
        ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset {j : Fin d // j ∉ K}) N,
          (((N.factorial : ℝ) / ∏ i, ((k i).factorial : ℝ)) *
            (Real.Gamma (alphaSubsetSum α K) / Real.Gamma (alphaSubsetSum α K + (N : ℝ)) *
              ∏ i, Real.Gamma (α i.1 + (k i : ℝ)) / Real.Gamma (α i.1))) *
            Real.exp (∑ i, t i.1 * (k i : ℝ)) := by
  rw [mgf_zanidmMeasure_eq_mixture hd N hα ζ t, mgf_diracZeroMeasure, mul_one,
    mgf_dirichletMultinomialMeasure N hα t]
  simp_rw [mgf_singleCategoryMeasure]
  congr 1; refine Finset.sum_congr rfl fun K hK ↦ ?_
  rw [mgf_reducedDirichletMultinomialMeasure N hα
    (nonempty_and_ne_univ_of_mem_zeroInflationSubsets hK).2 t]

/-! ### Partial derivatives along $s \mapsto \mathrm{update}\,\mathbf{t}\,j\,s$ and moments -/

private lemma hasDerivAt_sum_exp_update {d : ℕ} (w : Fin d → ℝ) (A : Finset (Fin d))
    (t : Fin d → ℝ) (j : Fin d) (hj : j ∈ A) (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ ∑ k ∈ A, w k * Real.exp (Function.update t j x k))
      (w j * Real.exp s) s := by
  have hsum : (fun x : ℝ ↦ ∑ k ∈ A, w k * Real.exp (Function.update t j x k)) =
      fun x : ℝ ↦ w j * Real.exp x + ∑ k ∈ A.erase j, w k * Real.exp (t k) := by
    ext x; rw [← Finset.add_sum_erase A _ hj, Function.update_self]; congr 1
    exact Finset.sum_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
  rw [hsum]
  exact ((Real.hasDerivAt_exp s).const_mul (w j)).add_const _

private lemma sum_exp_update_const_of_notMem {d : ℕ} (w : Fin d → ℝ) (A : Finset (Fin d))
    (t : Fin d → ℝ) (j : Fin d) (hj : j ∉ A) (x : ℝ) :
    (∑ k ∈ A, w k * Real.exp (Function.update t j x k)) = ∑ k ∈ A, w k * Real.exp (t k) :=
  Finset.sum_congr rfl fun k hk ↦ by
    rw [Function.update_of_ne fun (hkj : k = j) ↦ hj (hkj ▸ hk)]

private lemma hasDerivAt_single_sum_exp {d : ℕ} (N : ℕ) (ζ : Fin d → I) (t : Fin d → ℝ)
    (j : Fin d) (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ ∑ k : Fin d,
        etaSingleActive (zetaReal ζ) k * Real.exp ((N : ℝ) * Function.update t j x k))
      ((N : ℝ) * etaSingleActive (zetaReal ζ) j * Real.exp ((N : ℝ) * s)) s := by
  have hsplit : (fun x : ℝ ↦ ∑ k : Fin d,
        etaSingleActive (zetaReal ζ) k * Real.exp ((N : ℝ) * Function.update t j x k)) =
      fun x : ℝ ↦ etaSingleActive (zetaReal ζ) j * Real.exp ((N : ℝ) * x) +
        ∑ k ∈ Finset.univ.erase j, etaSingleActive (zetaReal ζ) k * Real.exp ((N : ℝ) * t k) := by
    ext x; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
  rw [hsplit]
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp ((N : ℝ) * x))
      (Real.exp ((N : ℝ) * s) * (N : ℝ)) s := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_exp ((N : ℝ) * s)).comp s ((hasDerivAt_id s).const_mul (N : ℝ))
  convert (hexp.const_mul (etaSingleActive (zetaReal ζ) j)).add_const
    (∑ k ∈ Finset.univ.erase j,
      etaSingleActive (zetaReal ζ) k * Real.exp ((N : ℝ) * t k)) using 1; ring

/-- Partial derivative of the $\mathrm{ZANIM}$ MGF along
$s \mapsto \mathrm{update}\,\mathbf{t}\,j\,s$ at any $s \in \mathbb{R}$, with terms outside
$\mathfrak{S}_j$ vanishing identically. -/
theorem hasDerivAt_mgf_zanimMeasure_update {d : ℕ} (hd : 2 ≤ d) (N : ℕ)
    (θ : StdSimplex ℝ≥0 (Fin d)) (hθ : ∀ i, 0 < θ.weights i) (ζ : Fin d → I)
    (t : Fin d → ℝ) (j : Fin d) (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ mgf (fun y : Fin d → ℕ ↦
        ∑ i, Function.update t j x i * (y i : ℝ)) (zanimMeasure N θ ζ) 1)
      ((N : ℝ) * etaSingleActive (zetaReal ζ) j * Real.exp ((N : ℝ) * s) +
        (N : ℝ) * etaAllActive (zetaReal ζ) * (θ.weights j : ℝ) * Real.exp s *
          (∑ k : Fin d, (θ.weights k : ℝ) * Real.exp (Function.update t j s k)) ^ (N - 1) +
        (N : ℝ) * ∑ S ∈ marginalZeroSubsets j,
          etaSubset (zetaReal ζ) S * reducedTheta θ S j * Real.exp s *
            (∑ k ∈ Sᶜ, reducedTheta θ S k * Real.exp (Function.update t j s k)) ^ (N - 1)) s := by
  have hfun : (fun x : ℝ ↦ mgf (fun y : Fin d → ℕ ↦
        ∑ i, Function.update t j x i * (y i : ℝ)) (zanimMeasure N θ ζ) 1) =
      fun x : ℝ ↦ etaAllZero (zetaReal ζ) + (∑ k : Fin d, etaSingleActive (zetaReal ζ) k *
        Real.exp ((N : ℝ) * Function.update t j x k)) + etaAllActive (zetaReal ζ) *
          (∑ k : Fin d, (θ.weights k : ℝ) * Real.exp (Function.update t j x k)) ^ N +
        ∑ K ∈ zeroInflationSubsets d, etaSubset (zetaReal ζ) K *
          (∑ k ∈ Kᶜ, reducedTheta θ K k * Real.exp (Function.update t j x k)) ^ N :=
    funext fun x ↦ mgf_zanimMeasure hd N θ hθ ζ (Function.update t j x)
  rw [hfun]
  have hd_full : HasDerivAt (fun x : ℝ ↦ etaAllActive (zetaReal ζ) *
      (∑ k : Fin d, (θ.weights k : ℝ) * Real.exp (Function.update t j x k)) ^ N)
      ((N : ℝ) * etaAllActive (zetaReal ζ) * (θ.weights j : ℝ) * Real.exp s *
        (∑ k : Fin d, (θ.weights k : ℝ) * Real.exp (Function.update t j s k)) ^ (N - 1)) s := by
    convert ((hasDerivAt_sum_exp_update (fun k ↦ (θ.weights k : ℝ)) Finset.univ t j
      (Finset.mem_univ j) s).pow N).const_mul (etaAllActive (zetaReal ζ)) using 1; ring
  have hd_sub_each : ∀ K ∈ zeroInflationSubsets d,
      HasDerivAt (fun x : ℝ ↦ etaSubset (zetaReal ζ) K *
        (∑ k ∈ Kᶜ, reducedTheta θ K k * Real.exp (Function.update t j x k)) ^ N)
        (if j ∉ K then (N : ℝ) * etaSubset (zetaReal ζ) K * reducedTheta θ K j * Real.exp s *
          (∑ k ∈ Kᶜ, reducedTheta θ K k * Real.exp (Function.update t j s k)) ^ (N - 1)
        else 0) s := fun K _ ↦ by
    by_cases hj : j ∉ K
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]
      convert ((hasDerivAt_sum_exp_update (reducedTheta θ K) Kᶜ t j
        (Finset.mem_compl.mpr hj) s).pow N).const_mul (etaSubset (zetaReal ζ) K) using 1; ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj)]
      have hconst : (fun x : ℝ ↦ etaSubset (zetaReal ζ) K *
            (∑ k ∈ Kᶜ, reducedTheta θ K k * Real.exp (Function.update t j x k)) ^ N) =
          fun _ : ℝ ↦ etaSubset (zetaReal ζ) K *
            (∑ k ∈ Kᶜ, reducedTheta θ K k * Real.exp (t k)) ^ N := by
        ext x; rw [sum_exp_update_const_of_notMem _ Kᶜ t j (fun h ↦ hj (Finset.mem_compl.mp h)) x]
      rw [hconst]; exact hasDerivAt_const s _
  have hd_sub := HasDerivAt.fun_sum fun K hK ↦ hd_sub_each K hK
  have hsum_eq : (∑ K ∈ zeroInflationSubsets d, if j ∉ K then
        (N : ℝ) * etaSubset (zetaReal ζ) K * reducedTheta θ K j * Real.exp s *
          (∑ k ∈ Kᶜ, reducedTheta θ K k * Real.exp (Function.update t j s k)) ^ (N - 1)
      else 0) = (N : ℝ) * ∑ S ∈ marginalZeroSubsets j,
        etaSubset (zetaReal ζ) S * reducedTheta θ S j * Real.exp s *
          (∑ k ∈ Sᶜ, reducedTheta θ S k * Real.exp (Function.update t j s k)) ^ (N - 1) := by
    rw [marginalZeroSubsets_def, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun K _ ↦ ?_; split_ifs <;> ring
  rw [hsum_eq] at hd_sub
  convert (((hasDerivAt_const s (etaAllZero (zetaReal ζ))).add
    (hasDerivAt_single_sum_exp N ζ t j s)).add hd_full).add hd_sub using 1; ring

/-- First partial derivative of the $\mathrm{ZANIM}$ MGF w.r.t. $t_j$ at $\mathbf{t}$
(`\label{app:mgf}` / S.C). -/
theorem hasDerivAt_mgf_zanimMeasure {d : ℕ} (hd : 2 ≤ d) (N : ℕ) (θ : StdSimplex ℝ≥0 (Fin d))
    (hθ : ∀ i, 0 < θ.weights i) (ζ : Fin d → I) (t : Fin d → ℝ) (j : Fin d) :
    HasDerivAt (fun s : ℝ ↦ mgf (fun y : Fin d → ℕ ↦
        ∑ i, Function.update t j s i * (y i : ℝ)) (zanimMeasure N θ ζ) 1)
      ((N : ℝ) * etaSingleActive (zetaReal ζ) j * Real.exp ((N : ℝ) * t j) +
        (N : ℝ) * etaAllActive (zetaReal ζ) * (θ.weights j : ℝ) * Real.exp (t j) *
          (∑ k : Fin d, (θ.weights k : ℝ) * Real.exp (t k)) ^ (N - 1) +
        (N : ℝ) * ∑ S ∈ marginalZeroSubsets j,
          etaSubset (zetaReal ζ) S * reducedTheta θ S j * Real.exp (t j) *
            (∑ k ∈ Sᶜ, reducedTheta θ S k * Real.exp (t k)) ^ (N - 1)) (t j) := by
  simpa [Function.update_eq_self] using hasDerivAt_mgf_zanimMeasure_update hd N θ hθ ζ t j (t j)

private lemma mgf_update_zero_eq_mgf_eval {d : ℕ} (μ : Measure (Fin d → ℕ)) (j : Fin d) (s : ℝ) :
    mgf (fun y : Fin d → ℕ ↦ ∑ i, Function.update (0 : Fin d → ℝ) j s i * (y i : ℝ)) μ 1 =
      mgf (fun y : Fin d → ℕ ↦ (y j : ℝ)) μ s := by
  simp only [mgf, one_mul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  have hsum : (∑ i : Fin d, Function.update (0 : Fin d → ℝ) j s i * (y i : ℝ)) = s * (y j : ℝ) := by
    rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [Function.update_of_ne hij]) (by simp),
      Function.update_self]
  dsimp only; rw [hsum]

private lemma sum_reducedTheta_compl_eq_one {d : ℕ} (θ : StdSimplex ℝ≥0 (Fin d))
    (hθ : ∀ i, 0 < θ.weights i) {S : Finset (Fin d)} (hS : S ≠ Finset.univ) :
    ∑ k ∈ Sᶜ, reducedTheta θ S k = 1 := by
  have hpos : 0 < ∑ k ∈ Sᶜ, (θ.weights k : ℝ) := by
    exact_mod_cast sum_compl_weights_pos_of_ne_univ θ hθ hS
  simp_rw [reducedTheta_def, one_sub_sum_weights_eq_sum_compl, ← Finset.sum_div]
  exact div_self hpos.ne'

/-- Evaluating the first partial derivative of the $\mathrm{ZANIM}$ MGF at $\mathbf{t} = 0$
recovers `integral_eval_zanimMeasure` $\mathbb{E}[Y_j]$. -/
theorem deriv_mgf_zanimMeasure_zero {d : ℕ} (hd : 2 ≤ d) (N : ℕ) (θ : StdSimplex ℝ≥0 (Fin d))
    (hθ : ∀ i, 0 < θ.weights i) (ζ : Fin d → I) (j : Fin d) :
    deriv (fun s : ℝ ↦ mgf (fun y : Fin d → ℕ ↦
        ∑ i, Function.update (0 : Fin d → ℝ) j s i * (y i : ℝ)) (zanimMeasure N θ ζ) 1) 0 =
        ∫ y : Fin d → ℕ, (y j : ℝ) ∂zanimMeasure N θ ζ ∧
      deriv (fun s : ℝ ↦ mgf (fun y : Fin d → ℕ ↦
        ∑ i, Function.update (0 : Fin d → ℝ) j s i * (y i : ℝ)) (zanimMeasure N θ ζ) 1) 0 =
        (N : ℝ) * (etaSingleActive (zetaReal ζ) j +
          etaAllActive (zetaReal ζ) * (θ.weights j : ℝ) +
          ∑ S ∈ marginalZeroSubsets j, etaSubset (zetaReal ζ) S * reducedTheta θ S j) := by
  have hfn : (fun s : ℝ ↦ mgf (fun y : Fin d → ℕ ↦
        ∑ i, Function.update (0 : Fin d → ℝ) j s i * (y i : ℝ)) (zanimMeasure N θ ζ) 1) =
      mgf (fun y : Fin d → ℕ ↦ (y j : ℝ)) (zanimMeasure N θ ζ) :=
    funext (mgf_update_zero_eq_mgf_eval (zanimMeasure N θ ζ) j)
  have h0 : (0 : ℝ) ∈ interior
      (integrableExpSet (fun y : Fin d → ℕ ↦ (y j : ℝ)) (zanimMeasure N θ ζ)) := by
    rw [integrableExpSet_zanimMeasure, interior_univ]; trivial
  have htot : (∑ k : Fin d, (θ.weights k : ℝ)) = 1 := by exact_mod_cast θ.total_of_fintype
  refine ⟨by rw [hfn, deriv_mgf_zero h0], ?_⟩
  have hd_at := (hasDerivAt_mgf_zanimMeasure hd N θ hθ ζ 0 j).deriv
  simp only [Pi.zero_apply, mul_zero, Real.exp_zero, mul_one] at hd_at
  rw [htot, one_pow, mul_one] at hd_at
  have hS1 : (∑ S ∈ marginalZeroSubsets j, etaSubset (zetaReal ζ) S * reducedTheta θ S j *
        (∑ k ∈ Sᶜ, reducedTheta θ S k) ^ (N - 1)) =
      ∑ S ∈ marginalZeroSubsets j, etaSubset (zetaReal ζ) S * reducedTheta θ S j := by
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hmem := mem_marginalZeroSubsets_iff.mp hS
    have hSne := (nonempty_and_ne_univ_of_mem_zeroInflationSubsets
      (mem_zeroInflationSubsets_iff.mpr ⟨hmem.1, hmem.2.1⟩)).2
    rw [sum_reducedTheta_compl_eq_one θ hθ hSne, one_pow, mul_one]
  rw [hd_at, hS1]; ring

/-- Evaluating the second partial derivative of the $\mathrm{ZANIM}$ MGF at $\mathbf{t} = 0$
recovers $\mathbb{E}[Y_j^2] = \mathrm{Var}[Y_j] + (\mathbb{E}[Y_j])^2$ and its closed form. -/
theorem iteratedDeriv_two_mgf_zanimMeasure_zero {d : ℕ} (hd : 2 ≤ d) (N : ℕ)
    (θ : StdSimplex ℝ≥0 (Fin d)) (hθ : ∀ i, 0 < θ.weights i) (ζ : Fin d → I) (j : Fin d) :
    iteratedDeriv 2 (fun s : ℝ ↦ mgf (fun y : Fin d → ℕ ↦
        ∑ i, Function.update (0 : Fin d → ℝ) j s i * (y i : ℝ)) (zanimMeasure N θ ζ) 1) 0 =
        ∫ y : Fin d → ℕ, (y j : ℝ) ^ 2 ∂zanimMeasure N θ ζ ∧
      iteratedDeriv 2 (fun s : ℝ ↦ mgf (fun y : Fin d → ℕ ↦
        ∑ i, Function.update (0 : Fin d → ℝ) j s i * (y i : ℝ)) (zanimMeasure N θ ζ) 1) 0 =
        Var[fun y : Fin d → ℕ ↦ (y j : ℝ); zanimMeasure N θ ζ] +
          (∫ y : Fin d → ℕ, (y j : ℝ) ∂zanimMeasure N θ ζ) ^ 2 ∧
      iteratedDeriv 2 (fun s : ℝ ↦ mgf (fun y : Fin d → ℕ ↦
        ∑ i, Function.update (0 : Fin d → ℝ) j s i * (y i : ℝ)) (zanimMeasure N θ ζ) 1) 0 =
        etaSingleActive (zetaReal ζ) j * (N : ℝ) ^ 2 +
          etaAllActive (zetaReal ζ) * (N : ℝ) * (θ.weights j : ℝ) *
            (1 + (θ.weights j : ℝ) * ((N : ℝ) - 1)) +
          ∑ S ∈ marginalZeroSubsets j, etaSubset (zetaReal ζ) S * (N : ℝ) * reducedTheta θ S j *
            (1 + reducedTheta θ S j * ((N : ℝ) - 1)) := by
  have hfn : (fun s : ℝ ↦ mgf (fun y : Fin d → ℕ ↦
        ∑ i, Function.update (0 : Fin d → ℝ) j s i * (y i : ℝ)) (zanimMeasure N θ ζ) 1) =
      mgf (fun y : Fin d → ℕ ↦ (y j : ℝ)) (zanimMeasure N θ ζ) :=
    funext (mgf_update_zero_eq_mgf_eval (zanimMeasure N θ ζ) j)
  have h0 : (0 : ℝ) ∈ interior
      (integrableExpSet (fun y : Fin d → ℕ ↦ (y j : ℝ)) (zanimMeasure N θ ζ)) := by
    rw [integrableExpSet_zanimMeasure, interior_univ]; trivial
  have hsecond : iteratedDeriv 2 (fun s : ℝ ↦ mgf (fun y : Fin d → ℕ ↦
        ∑ i, Function.update (0 : Fin d → ℝ) j s i * (y i : ℝ)) (zanimMeasure N θ ζ) 1) 0 =
      ∫ y : Fin d → ℕ, (y j : ℝ) ^ 2 ∂zanimMeasure N θ ζ := by
    rw [hfn, iteratedDeriv_mgf_zero h0 2]; rfl
  have hmem : MemLp (fun y : Fin d → ℕ ↦ (y j : ℝ)) 2 (zanimMeasure N θ ζ) :=
    (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).mpr
      (integrable_zanimMeasure N θ ζ _)
  have hvar : Var[fun y : Fin d → ℕ ↦ (y j : ℝ); zanimMeasure N θ ζ] +
      (∫ y : Fin d → ℕ, (y j : ℝ) ∂zanimMeasure N θ ζ) ^ 2 =
      ∫ y : Fin d → ℕ, (y j : ℝ) ^ 2 ∂zanimMeasure N θ ζ := by
    have hv := variance_eq_sub hmem; simp only [Pi.pow_apply] at hv; linarith
  have hderiv_eq : deriv (fun s : ℝ ↦ mgf (fun y : Fin d → ℕ ↦
        ∑ i, Function.update (0 : Fin d → ℝ) j s i * (y i : ℝ)) (zanimMeasure N θ ζ) 1) =
      fun s : ℝ ↦ (N : ℝ) * etaSingleActive (zetaReal ζ) j * Real.exp ((N : ℝ) * s) +
        (N : ℝ) * etaAllActive (zetaReal ζ) * (θ.weights j : ℝ) * Real.exp s *
          (∑ k : Fin d, (θ.weights k : ℝ) *
            Real.exp (Function.update (0 : Fin d → ℝ) j s k)) ^ (N - 1) +
        (N : ℝ) * ∑ S ∈ marginalZeroSubsets j,
          etaSubset (zetaReal ζ) S * reducedTheta θ S j * Real.exp s *
            (∑ k ∈ Sᶜ, reducedTheta θ S k *
              Real.exp (Function.update (0 : Fin d → ℝ) j s k)) ^ (N - 1) :=
    funext fun s ↦ (hasDerivAt_mgf_zanimMeasure_update hd N θ hθ ζ 0 j s).deriv
  refine ⟨hsecond, hsecond.trans hvar.symm, ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_eq]
  have hexp_n : HasDerivAt (fun s : ℝ ↦
      (N : ℝ) * etaSingleActive (zetaReal ζ) j * Real.exp ((N : ℝ) * s))
      (etaSingleActive (zetaReal ζ) j * (N : ℝ) ^ 2) 0 := by
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp ((N : ℝ) * s))
        (Real.exp ((N : ℝ) * 0) * (N : ℝ)) 0 := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_exp ((N : ℝ) * 0)).comp 0 ((hasDerivAt_id 0).const_mul (N : ℝ))
    convert hexp.const_mul ((N : ℝ) * etaSingleActive (zetaReal ζ) j) using 1; simp; ring
  have hpow_term : ∀ (w : Fin d → ℝ) (A : Finset (Fin d)) (hj : j ∈ A) (hsum1 : ∑ k ∈ A, w k = 1),
      HasDerivAt (fun s : ℝ ↦ Real.exp s *
          (∑ k ∈ A, w k * Real.exp (Function.update (0 : Fin d → ℝ) j s k)) ^ (N - 1))
        (1 + ((N - 1 : ℕ) : ℝ) * w j) 0 := fun w A hj hsum1 ↦ by
    have hg := hasDerivAt_sum_exp_update w A 0 j hj 0
    refine ((Real.hasDerivAt_exp 0).fun_mul (hg.fun_pow (N - 1))).congr_deriv ?_
    simp [hsum1]
  have htot : (∑ k : Fin d, (θ.weights k : ℝ)) = 1 := by exact_mod_cast θ.total_of_fintype
  have hnat_mul : ∀ a : ℝ, (N : ℝ) * (1 + ((N - 1 : ℕ) : ℝ) * a) =
      (N : ℝ) * (1 + a * ((N : ℝ) - 1)) := fun a ↦ by
    cases N with | zero => simp | succ n => simp [Nat.cast_add, mul_comm a]
  have hd_full : HasDerivAt (fun s : ℝ ↦ (N : ℝ) * etaAllActive (zetaReal ζ) *
        (θ.weights j : ℝ) * Real.exp s *
          (∑ k : Fin d, (θ.weights k : ℝ) *
            Real.exp (Function.update (0 : Fin d → ℝ) j s k)) ^ (N - 1))
      (etaAllActive (zetaReal ζ) * (N : ℝ) * (θ.weights j : ℝ) *
        (1 + (θ.weights j : ℝ) * ((N : ℝ) - 1))) 0 := by
    have hp := (hpow_term (fun k ↦ (θ.weights k : ℝ)) Finset.univ
      (Finset.mem_univ j) htot).const_mul
      ((N : ℝ) * etaAllActive (zetaReal ζ) * (θ.weights j : ℝ))
    convert hp using 1
    · ext s; ring
    · rw [show (N : ℝ) * etaAllActive (zetaReal ζ) * (θ.weights j : ℝ) *
          (1 + ((N - 1 : ℕ) : ℝ) * (θ.weights j : ℝ)) =
          etaAllActive (zetaReal ζ) * (θ.weights j : ℝ) *
            ((N : ℝ) * (1 + ((N - 1 : ℕ) : ℝ) * (θ.weights j : ℝ))) by ring,
        hnat_mul]; ring
  have hd_sub_each : ∀ S ∈ marginalZeroSubsets j,
      HasDerivAt (fun s : ℝ ↦ etaSubset (zetaReal ζ) S * reducedTheta θ S j * Real.exp s *
          (∑ k ∈ Sᶜ, reducedTheta θ S k *
            Real.exp (Function.update (0 : Fin d → ℝ) j s k)) ^ (N - 1))
        (etaSubset (zetaReal ζ) S * reducedTheta θ S j *
          (1 + ((N - 1 : ℕ) : ℝ) * reducedTheta θ S j)) 0 := fun S hS ↦ by
    have hmem := mem_marginalZeroSubsets_iff.mp hS
    have hSne := (nonempty_and_ne_univ_of_mem_zeroInflationSubsets
      (mem_zeroInflationSubsets_iff.mpr ⟨hmem.1, hmem.2.1⟩)).2
    have hp := (hpow_term (reducedTheta θ S) Sᶜ (Finset.mem_compl.mpr hmem.2.2)
      (sum_reducedTheta_compl_eq_one θ hθ hSne)).const_mul
      (etaSubset (zetaReal ζ) S * reducedTheta θ S j)
    convert hp using 1; ext s; ring
  have hd_sub := (HasDerivAt.fun_sum hd_sub_each).const_mul (N : ℝ)
  rw [((hexp_n.fun_add hd_full).fun_add hd_sub).deriv, Finset.mul_sum]; congr 1
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [show (N : ℝ) * (etaSubset (zetaReal ζ) S * reducedTheta θ S j *
      (1 + ((N - 1 : ℕ) : ℝ) * reducedTheta θ S j)) = etaSubset (zetaReal ζ) S *
      reducedTheta θ S j * ((N : ℝ) * (1 + ((N - 1 : ℕ) : ℝ) * reducedTheta θ S j)) by ring,
    hnat_mul]; ring

private lemma hasDerivAt_piAntidiag_exp_update {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : (ι → ℕ) → ℝ) (N : ℕ) (f : ι → Fin d) (j : Fin d) (t : Fin d → ℝ) (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ ∑ k ∈ Finset.piAntidiag Finset.univ N,
        w k * Real.exp (∑ i : ι, Function.update t j x (f i) * (k i : ℝ)))
      (∑ k ∈ Finset.piAntidiag Finset.univ N, w k * (∑ i : ι, (if f i = j then (k i : ℝ) else 0)) *
        Real.exp (∑ i : ι, Function.update t j s (f i) * (k i : ℝ))) s := by
  refine HasDerivAt.fun_sum fun k _ ↦ ?_
  have hd_each : ∀ i : ι, HasDerivAt (fun x : ℝ ↦ Function.update t j x (f i) * (k i : ℝ))
      (if f i = j then (k i : ℝ) else 0) s := fun i ↦ by
    by_cases hij : f i = j
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hij h)]
      have heq : (fun x : ℝ ↦ Function.update t j x (f i) * (k i : ℝ)) =
          fun x : ℝ ↦ x * (k i : ℝ) := by ext x; rw [hij, Function.update_self]
      rw [heq]; simpa using (hasDerivAt_id s).mul_const (k i : ℝ)
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
      have heq : (fun x : ℝ ↦ Function.update t j x (f i) * (k i : ℝ)) =
          fun _ : ℝ ↦ t (f i) * (k i : ℝ) := by ext x; rw [Function.update_of_ne hij]
      rw [heq]; exact hasDerivAt_const s _
  have hexp := (Real.hasDerivAt_exp _).comp s
    (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hd_each i)
  convert hexp.const_mul (w k) using 1
  · rfl
  · ring

/-- Partial derivative of the $\mathrm{ZANIDM}$ MGF along
$s \mapsto \mathrm{update}\,\mathbf{t}\,j\,s$ at any $s \in \mathbb{R}$, with terms outside
$\mathfrak{S}_j$ vanishing identically. -/
theorem hasDerivAt_mgf_zanidmMeasure_update {d : ℕ} [NeZero d] (hd : 2 ≤ d) (N : ℕ)
    {α : Fin d → ℝ} (hα : ∀ i, 0 < α i) (ζ : Fin d → I) (t : Fin d → ℝ) (j : Fin d) (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ mgf (fun y : Fin d → ℕ ↦
        ∑ i, Function.update t j x i * (y i : ℝ)) (zanidmMeasure N α ζ) 1)
      ((N : ℝ) * etaSingleActive (zetaReal ζ) j * Real.exp ((N : ℝ) * s) +
        etaAllActive (zetaReal ζ) * ∑ k ∈ Finset.piAntidiag Finset.univ N,
          (((N.factorial : ℝ) / ∏ i, ((k i).factorial : ℝ)) *
            (Real.Gamma (alphaSum α) / Real.Gamma (alphaSum α + (N : ℝ)) *
              ∏ i, Real.Gamma (α i + (k i : ℝ)) / Real.Gamma (α i))) *
            (k j : ℝ) * Real.exp (∑ i, Function.update t j s i * (k i : ℝ)) +
        ∑ S ∈ marginalZeroSubsets j, etaSubset (zetaReal ζ) S *
          ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset {m : Fin d // m ∉ S}) N,
            (((N.factorial : ℝ) / ∏ i, ((k i).factorial : ℝ)) *
              (Real.Gamma (alphaSubsetSum α S) / Real.Gamma (alphaSubsetSum α S + (N : ℝ)) *
                ∏ i, Real.Gamma (α i.1 + (k i : ℝ)) / Real.Gamma (α i.1))) *
              (zeroExtendCount S k j : ℝ) *
                Real.exp (∑ i, Function.update t j s i.1 * (k i : ℝ))) s := by
  have hfun : (fun x : ℝ ↦ mgf (fun y : Fin d → ℕ ↦
        ∑ i, Function.update t j x i * (y i : ℝ)) (zanidmMeasure N α ζ) 1) =
      fun x : ℝ ↦ etaAllZero (zetaReal ζ) +
        (∑ k : Fin d, etaSingleActive (zetaReal ζ) k *
          Real.exp ((N : ℝ) * Function.update t j x k)) +
        etaAllActive (zetaReal ζ) * (∑ k ∈ Finset.piAntidiag Finset.univ N,
          (((N.factorial : ℝ) / ∏ i, ((k i).factorial : ℝ)) *
            (Real.Gamma (alphaSum α) / Real.Gamma (alphaSum α + (N : ℝ)) *
              ∏ i, Real.Gamma (α i + (k i : ℝ)) / Real.Gamma (α i))) *
            Real.exp (∑ i, Function.update t j x i * (k i : ℝ))) +
        ∑ K ∈ zeroInflationSubsets d, etaSubset (zetaReal ζ) K *
          ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset {m : Fin d // m ∉ K}) N,
            (((N.factorial : ℝ) / ∏ i, ((k i).factorial : ℝ)) *
              (Real.Gamma (alphaSubsetSum α K) / Real.Gamma (alphaSubsetSum α K + (N : ℝ)) *
                ∏ i, Real.Gamma (α i.1 + (k i : ℝ)) / Real.Gamma (α i.1))) *
              Real.exp (∑ i, Function.update t j x i.1 * (k i : ℝ)) :=
    funext fun x ↦ mgf_zanidmMeasure hd N hα ζ (Function.update t j x)
  rw [hfun]
  have hd_full : HasDerivAt (fun x : ℝ ↦ etaAllActive (zetaReal ζ) *
      ∑ k ∈ Finset.piAntidiag Finset.univ N,
        (((N.factorial : ℝ) / ∏ i, ((k i).factorial : ℝ)) *
          (Real.Gamma (alphaSum α) / Real.Gamma (alphaSum α + (N : ℝ)) *
            ∏ i, Real.Gamma (α i + (k i : ℝ)) / Real.Gamma (α i))) *
          Real.exp (∑ i, Function.update t j x i * (k i : ℝ)))
      (etaAllActive (zetaReal ζ) * ∑ k ∈ Finset.piAntidiag Finset.univ N,
        (((N.factorial : ℝ) / ∏ i, ((k i).factorial : ℝ)) *
          (Real.Gamma (alphaSum α) / Real.Gamma (alphaSum α + (N : ℝ)) *
            ∏ i, Real.Gamma (α i + (k i : ℝ)) / Real.Gamma (α i))) *
          (k j : ℝ) * Real.exp (∑ i, Function.update t j s i * (k i : ℝ))) s := by
    have hp := (hasDerivAt_piAntidiag_exp_update (fun k : Fin d → ℕ ↦
      ((N.factorial : ℝ) / ∏ i, ((k i).factorial : ℝ)) *
        (Real.Gamma (alphaSum α) / Real.Gamma (alphaSum α + (N : ℝ)) *
          ∏ i, Real.Gamma (α i + (k i : ℝ)) / Real.Gamma (α i))) N id j t s).const_mul
      (etaAllActive (zetaReal ζ))
    simpa [Finset.sum_ite_eq'] using hp
  have hd_sub_each : ∀ K ∈ zeroInflationSubsets d,
      HasDerivAt (fun x : ℝ ↦ etaSubset (zetaReal ζ) K *
          ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset {m : Fin d // m ∉ K}) N,
            (((N.factorial : ℝ) / ∏ i, ((k i).factorial : ℝ)) *
              (Real.Gamma (alphaSubsetSum α K) / Real.Gamma (alphaSubsetSum α K + (N : ℝ)) *
                ∏ i, Real.Gamma (α i.1 + (k i : ℝ)) / Real.Gamma (α i.1))) *
              Real.exp (∑ i, Function.update t j x i.1 * (k i : ℝ)))
        (if j ∉ K then etaSubset (zetaReal ζ) K *
          ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset {m : Fin d // m ∉ K}) N,
            (((N.factorial : ℝ) / ∏ i, ((k i).factorial : ℝ)) *
              (Real.Gamma (alphaSubsetSum α K) / Real.Gamma (alphaSubsetSum α K + (N : ℝ)) *
                ∏ i, Real.Gamma (α i.1 + (k i : ℝ)) / Real.Gamma (α i.1))) *
              (zeroExtendCount K k j : ℝ) *
                Real.exp (∑ i, Function.update t j s i.1 * (k i : ℝ)) else 0) s := fun K _ ↦ by
    by_cases hj : j ∉ K
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]
      have hp := (hasDerivAt_piAntidiag_exp_update
        (fun k : {m : Fin d // m ∉ K} → ℕ ↦
          ((N.factorial : ℝ) / ∏ i, ((k i).factorial : ℝ)) *
            (Real.Gamma (alphaSubsetSum α K) / Real.Gamma (alphaSubsetSum α K + (N : ℝ)) *
              ∏ i, Real.Gamma (α i.1 + (k i : ℝ)) / Real.Gamma (α i.1)))
        N Subtype.val j t s).const_mul (etaSubset (zetaReal ζ) K)
      have hsum_ite : ∀ k : {m : Fin d // m ∉ K} → ℕ,
          (∑ i : {m : Fin d // m ∉ K}, if i.1 = j then (k i : ℝ) else 0) =
            (zeroExtendCount K k j : ℝ) := fun k ↦ by
        rw [Finset.sum_eq_single (⟨j, hj⟩ : {m : Fin d // m ∉ K})
          (fun i _ hij ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Subtype.ext h) hij) (by simp),
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), zeroExtendCount_of_notMem k hj]
      refine hp.congr_deriv ?_
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [hsum_ite]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj)]
      have hconst : (fun x : ℝ ↦ etaSubset (zetaReal ζ) K *
            ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset {m : Fin d // m ∉ K}) N,
              (((N.factorial : ℝ) / ∏ i, ((k i).factorial : ℝ)) *
                (Real.Gamma (alphaSubsetSum α K) / Real.Gamma (alphaSubsetSum α K + (N : ℝ)) *
                  ∏ i, Real.Gamma (α i.1 + (k i : ℝ)) / Real.Gamma (α i.1))) *
                Real.exp (∑ i, Function.update t j x i.1 * (k i : ℝ))) =
          fun _ : ℝ ↦ etaSubset (zetaReal ζ) K *
            ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset {m : Fin d // m ∉ K}) N,
              (((N.factorial : ℝ) / ∏ i, ((k i).factorial : ℝ)) *
                (Real.Gamma (alphaSubsetSum α K) / Real.Gamma (alphaSubsetSum α K + (N : ℝ)) *
                  ∏ i, Real.Gamma (α i.1 + (k i : ℝ)) / Real.Gamma (α i.1))) *
                Real.exp (∑ i, t i.1 * (k i : ℝ)) := by
        ext x; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 2
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [Function.update_of_ne fun (h : i.1 = j) ↦ hj (h ▸ i.2)]
      rw [hconst]; exact hasDerivAt_const s _
  have hd_sub := HasDerivAt.fun_sum fun K hK ↦ hd_sub_each K hK
  rw [show (∑ K ∈ zeroInflationSubsets d, if j ∉ K then etaSubset (zetaReal ζ) K *
        ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset {m : Fin d // m ∉ K}) N,
          (((N.factorial : ℝ) / ∏ i, ((k i).factorial : ℝ)) *
            (Real.Gamma (alphaSubsetSum α K) / Real.Gamma (alphaSubsetSum α K + (N : ℝ)) *
              ∏ i, Real.Gamma (α i.1 + (k i : ℝ)) / Real.Gamma (α i.1))) *
            (zeroExtendCount K k j : ℝ) *
              Real.exp (∑ i, Function.update t j s i.1 * (k i : ℝ)) else 0) =
      ∑ S ∈ marginalZeroSubsets j, etaSubset (zetaReal ζ) S *
        ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset {m : Fin d // m ∉ S}) N,
          (((N.factorial : ℝ) / ∏ i, ((k i).factorial : ℝ)) *
            (Real.Gamma (alphaSubsetSum α S) / Real.Gamma (alphaSubsetSum α S + (N : ℝ)) *
              ∏ i, Real.Gamma (α i.1 + (k i : ℝ)) / Real.Gamma (α i.1))) *
            (zeroExtendCount S k j : ℝ) *
              Real.exp (∑ i, Function.update t j s i.1 * (k i : ℝ)) by
    rw [marginalZeroSubsets_def, Finset.sum_filter]] at hd_sub
  convert (((hasDerivAt_const s (etaAllZero (zetaReal ζ))).add
    (hasDerivAt_single_sum_exp N ζ t j s)).add hd_full).add hd_sub using 1; ring

/-- First partial derivative of the $\mathrm{ZANIDM}$ MGF w.r.t. $t_j$ at $\mathbf{t}$. -/
theorem hasDerivAt_mgf_zanidmMeasure {d : ℕ} [NeZero d] (hd : 2 ≤ d) (N : ℕ) {α : Fin d → ℝ}
    (hα : ∀ i, 0 < α i) (ζ : Fin d → I) (t : Fin d → ℝ) (j : Fin d) :
    HasDerivAt (fun s : ℝ ↦ mgf (fun y : Fin d → ℕ ↦
        ∑ i, Function.update t j s i * (y i : ℝ)) (zanidmMeasure N α ζ) 1)
      ((N : ℝ) * etaSingleActive (zetaReal ζ) j * Real.exp ((N : ℝ) * t j) +
        etaAllActive (zetaReal ζ) * ∑ k ∈ Finset.piAntidiag Finset.univ N,
          (((N.factorial : ℝ) / ∏ i, ((k i).factorial : ℝ)) *
            (Real.Gamma (alphaSum α) / Real.Gamma (alphaSum α + (N : ℝ)) *
              ∏ i, Real.Gamma (α i + (k i : ℝ)) / Real.Gamma (α i))) *
            (k j : ℝ) * Real.exp (∑ i, t i * (k i : ℝ)) +
        ∑ S ∈ marginalZeroSubsets j, etaSubset (zetaReal ζ) S *
          ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset {m : Fin d // m ∉ S}) N,
            (((N.factorial : ℝ) / ∏ i, ((k i).factorial : ℝ)) *
              (Real.Gamma (alphaSubsetSum α S) / Real.Gamma (alphaSubsetSum α S + (N : ℝ)) *
                ∏ i, Real.Gamma (α i.1 + (k i : ℝ)) / Real.Gamma (α i.1))) *
              (zeroExtendCount S k j : ℝ) * Real.exp (∑ i, t i.1 * (k i : ℝ))) (t j) := by
  simpa [Function.update_eq_self] using hasDerivAt_mgf_zanidmMeasure_update hd N hα ζ t j (t j)

private lemma sum_piAntidiag_dm_eq_integral {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (N : ℕ) {a : ι → ℝ} (ha : ∀ i, 0 < a i) (g : (ι → ℕ) → ℝ) :
    (∑ k ∈ Finset.piAntidiag Finset.univ N,
      (((N.factorial : ℝ) / ∏ i, ((k i).factorial : ℝ)) *
        (Real.Gamma (∑ i, a i) / Real.Gamma ((∑ i, a i) + (N : ℝ)) *
          ∏ i, Real.Gamma (a i + (k i : ℝ)) / Real.Gamma (a i))) * g k) =
      ∫ y : ι → ℕ, g y ∂dirichletMultinomialMeasure N a := by
  classical
  rw [integral_dirichletMultinomialMeasure]
  symm
  refine Finset.sum_congr (by convert rfl) fun k hk ↦ ?_
  rw [dirichletMultinomialMeasure_real_singleton ha,
    ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_piAntidiag.mp hk).1 h), smul_eq_mul]

private lemma integral_cast_apply_dm {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → ℝ}
    (ha : ∀ i, 0 < a i) (N : ℕ) (i : ι) :
    ∫ y : ι → ℕ, (y i : ℝ) ∂dirichletMultinomialMeasure N a = (N : ℝ) * (a i / ∑ l, a l) := by
  have _ : IsProbabilityMeasure ((dirichletMultinomialMeasure N a).map multinomialToEuclidean) :=
    (Measure.isProbabilityMeasure_map_iff measurable_multinomialToEuclidean.aemeasurable).mpr
      (isProbabilityMeasure_dirichletMultinomialMeasure ha N)
  have hint := (memLp_id_map_multinomialToEuclidean_dirichletMultinomialMeasure N a).integrable
    one_le_two
  have hproj := (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).integral_comp_id_comm hint
  change (∫ z : EuclideanSpace ℝ ι, z i ∂_) = (∫ x : EuclideanSpace ℝ ι, x ∂_) i at hproj
  rw [integral_id_map_multinomialToEuclidean_dirichletMultinomialMeasure ha N,
    integral_map measurable_multinomialToEuclidean.aemeasurable (by fun_prop)] at hproj
  simpa [multinomialToEuclidean_apply] using hproj

private lemma integral_sq_cast_apply_dm {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {a : ι → ℝ} (ha : ∀ i, 0 < a i) (N : ℕ) (i : ι) :
    ∫ y : ι → ℕ, (y i : ℝ) ^ 2 ∂dirichletMultinomialMeasure N a =
      (N : ℝ) * a i * ((N : ℝ) * (1 + a i) + ∑ l ∈ Finset.univ.erase i, a l) /
        ((a i + ∑ l ∈ Finset.univ.erase i, a l) * (1 + a i + ∑ l ∈ Finset.univ.erase i, a l)) := by
  have _ := isProbabilityMeasure_dirichletMultinomialMeasure ha N
  have hmi : MemLp (fun y : ι → ℕ ↦ (y i : ℝ)) 2 (dirichletMultinomialMeasure N a) :=
    (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).mpr
      (integrable_dirichletMultinomialMeasure _ N a)
  have hvar := variance_eval_map_multinomialToEuclidean_dirichletMultinomialMeasure ha N i
  rw [variance_map (by fun_prop) measurable_multinomialToEuclidean.aemeasurable,
    show ((fun z : EuclideanSpace ℝ ι ↦ z i) ∘ multinomialToEuclidean) =
      fun y : ι → ℕ ↦ (y i : ℝ) from funext fun y ↦ multinomialToEuclidean_apply y i,
    variance_eq_sub hmi] at hvar
  simp only [Pi.pow_apply, integral_cast_apply_dm ha N i] at hvar
  let B : ℝ := ∑ l ∈ Finset.univ.erase i, a l
  have hA : 0 < a i + B := add_pos_of_pos_of_nonneg (ha i) (Finset.sum_nonneg fun l _ ↦ (ha l).le)
  rw [(Finset.add_sum_erase Finset.univ a (Finset.mem_univ i)).symm] at hvar
  rw [show ∫ y : ι → ℕ, (y i : ℝ) ^ 2 ∂dirichletMultinomialMeasure N a =
    (N : ℝ) * (a i / (a i + B)) * (1 - a i / (a i + B)) *
      (a i + B + (N : ℝ)) / (a i + B + 1) + ((N : ℝ) * (a i / (a i + B))) ^ 2 by linarith]
  change _ = (N : ℝ) * a i * ((N : ℝ) * (1 + a i) + B) / ((a i + B) * (1 + a i + B))
  field_simp [hA.ne', (by linarith : 1 + a i + B ≠ 0), (by linarith : a i + B + 1 ≠ 0)]; ring

private lemma sum_subtype_erase_eq' {d : ℕ} (α : Fin d → ℝ) {S : Finset (Fin d)} {j : Fin d}
    (hj : j ∉ S) : (∑ m ∈ (Finset.univ : Finset {i : Fin d // i ∉ S}).erase ⟨j, hj⟩, α m.1) =
      alphaMarginalSubsetSum α j S := by
  rw [alphaMarginalSubsetSum_def]
  refine Finset.sum_bij (fun m _ ↦ m.1) (fun m hm ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
  · exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr
      ⟨fun h ↦ (Finset.mem_erase.mp hm).1 (Subtype.ext h), Finset.mem_univ _⟩, m.2⟩
  · rcases Finset.mem_sdiff.mp hk with ⟨her, hkS⟩
    exact ⟨⟨k, hkS⟩, Finset.mem_erase.mpr
      ⟨fun h ↦ (Finset.mem_erase.mp her).1 (congrArg Subtype.val h), Finset.mem_univ _⟩, rfl⟩

/-- Evaluating the first partial derivative of the $\mathrm{ZANIDM}$ MGF at $\mathbf{t} = 0$
recovers `integral_eval_zanidmMeasure` $\mathbb{E}[Y_j]$. -/
theorem deriv_mgf_zanidmMeasure_zero {d : ℕ} [NeZero d] (hd : 2 ≤ d) (N : ℕ) {α : Fin d → ℝ}
    (hα : ∀ i, 0 < α i) (ζ : Fin d → I) (j : Fin d) :
    deriv (fun s : ℝ ↦ mgf (fun y : Fin d → ℕ ↦
        ∑ i, Function.update (0 : Fin d → ℝ) j s i * (y i : ℝ)) (zanidmMeasure N α ζ) 1) 0 =
        ∫ y : Fin d → ℕ, (y j : ℝ) ∂zanidmMeasure N α ζ ∧
      deriv (fun s : ℝ ↦ mgf (fun y : Fin d → ℕ ↦
        ∑ i, Function.update (0 : Fin d → ℝ) j s i * (y i : ℝ)) (zanidmMeasure N α ζ) 1) 0 =
        (N : ℝ) * (etaSingleActive (zetaReal ζ) j +
          etaAllActive (zetaReal ζ) * (α j / alphaSum α) +
          ∑ S ∈ marginalZeroSubsets j, etaSubset (zetaReal ζ) S *
            (α j / (α j + alphaMarginalSubsetSum α j S))) := by
  have hfn : (fun s : ℝ ↦ mgf (fun y : Fin d → ℕ ↦
        ∑ i, Function.update (0 : Fin d → ℝ) j s i * (y i : ℝ)) (zanidmMeasure N α ζ) 1) =
      mgf (fun y : Fin d → ℕ ↦ (y j : ℝ)) (zanidmMeasure N α ζ) :=
    funext (mgf_update_zero_eq_mgf_eval (zanidmMeasure N α ζ) j)
  have h0 : (0 : ℝ) ∈ interior
      (integrableExpSet (fun y : Fin d → ℕ ↦ (y j : ℝ)) (zanidmMeasure N α ζ)) := by
    rw [integrableExpSet_zanidmMeasure hd N hα, interior_univ]; trivial
  refine ⟨by rw [hfn, deriv_mgf_zero h0], ?_⟩
  have hd_at := (hasDerivAt_mgf_zanidmMeasure hd N hα ζ 0 j).deriv
  simp only [Pi.zero_apply, mul_zero, zero_mul, Real.exp_zero, Finset.sum_const_zero,
    mul_one] at hd_at
  rw [alphaSum_def α, sum_piAntidiag_dm_eq_integral N hα (fun k ↦ (k j : ℝ)),
    integral_cast_apply_dm hα N j, ← alphaSum_def α] at hd_at
  have hS : (∑ S ∈ marginalZeroSubsets j, etaSubset (zetaReal ζ) S *
        ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset {m : Fin d // m ∉ S}) N,
          (((N.factorial : ℝ) / ∏ i, ((k i).factorial : ℝ)) *
            (Real.Gamma (alphaSubsetSum α S) / Real.Gamma (alphaSubsetSum α S + (N : ℝ)) *
              ∏ i, Real.Gamma (α i.1 + (k i : ℝ)) / Real.Gamma (α i.1))) *
            (zeroExtendCount S k j : ℝ)) =
      ∑ S ∈ marginalZeroSubsets j, etaSubset (zetaReal ζ) S *
        ((N : ℝ) * (α j / (α j + alphaMarginalSubsetSum α j S))) := by
    refine Finset.sum_congr rfl fun S hSmem ↦ ?_
    have hjS : j ∉ S := (mem_marginalZeroSubsets_iff.mp hSmem).2.2
    have hne : Nonempty {m : Fin d // m ∉ S} := ⟨⟨j, hjS⟩⟩
    congr 1
    rw [alphaSubsetSum_def α S, ← sum_compl_subtype_eq' S α]
    simp_rw [zeroExtendCount_of_notMem _ hjS]
    rw [@sum_piAntidiag_dm_eq_integral {m : Fin d // m ∉ S} _ hne _ N (fun m ↦ α m.1)
        (fun m ↦ hα m.1) (fun k ↦ (k ⟨j, hjS⟩ : ℝ)),
      @integral_cast_apply_dm {m : Fin d // m ∉ S} _ hne (fun m ↦ α m.1) (fun m ↦ hα m.1) N
        ⟨j, hjS⟩,
      sum_compl_subtype_eq' S α, ← alphaSubsetSum_def α S,
      ← add_alphaMarginalSubsetSum_eq_alphaSubsetSum α hjS]
  rw [hd_at, hS, mul_add, Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Evaluating the second partial derivative of the $\mathrm{ZANIDM}$ MGF at $\mathbf{t} = 0$
recovers $\mathbb{E}[Y_j^2] = \mathrm{Var}[Y_j] + (\mathbb{E}[Y_j])^2$ and its closed form. -/
theorem iteratedDeriv_two_mgf_zanidmMeasure_zero {d : ℕ} [NeZero d] (hd : 2 ≤ d) (N : ℕ)
    {α : Fin d → ℝ} (hα : ∀ i, 0 < α i) (ζ : Fin d → I) (j : Fin d) :
    iteratedDeriv 2 (fun s : ℝ ↦ mgf (fun y : Fin d → ℕ ↦
        ∑ i, Function.update (0 : Fin d → ℝ) j s i * (y i : ℝ)) (zanidmMeasure N α ζ) 1) 0 =
        ∫ y : Fin d → ℕ, (y j : ℝ) ^ 2 ∂zanidmMeasure N α ζ ∧
      iteratedDeriv 2 (fun s : ℝ ↦ mgf (fun y : Fin d → ℕ ↦
        ∑ i, Function.update (0 : Fin d → ℝ) j s i * (y i : ℝ)) (zanidmMeasure N α ζ) 1) 0 =
        Var[fun y : Fin d → ℕ ↦ (y j : ℝ); zanidmMeasure N α ζ] +
          (∫ y : Fin d → ℕ, (y j : ℝ) ∂zanidmMeasure N α ζ) ^ 2 ∧
      iteratedDeriv 2 (fun s : ℝ ↦ mgf (fun y : Fin d → ℕ ↦
        ∑ i, Function.update (0 : Fin d → ℝ) j s i * (y i : ℝ)) (zanidmMeasure N α ζ) 1) 0 =
        etaSingleActive (zetaReal ζ) j * (N : ℝ) ^ 2 + etaAllActive (zetaReal ζ) *
          ((N : ℝ) * α j * ((N : ℝ) * (1 + α j) + alphaOtherSum α j) /
            ((α j + alphaOtherSum α j) * (1 + α j + alphaOtherSum α j))) +
          ∑ S ∈ marginalZeroSubsets j, etaSubset (zetaReal ζ) S *
            ((N : ℝ) * α j * ((N : ℝ) * (1 + α j) + alphaMarginalSubsetSum α j S) /
              ((α j + alphaMarginalSubsetSum α j S) *
                (1 + α j + alphaMarginalSubsetSum α j S))) := by
  have hfn : (fun s : ℝ ↦ mgf (fun y : Fin d → ℕ ↦
        ∑ i, Function.update (0 : Fin d → ℝ) j s i * (y i : ℝ)) (zanidmMeasure N α ζ) 1) =
      mgf (fun y : Fin d → ℕ ↦ (y j : ℝ)) (zanidmMeasure N α ζ) :=
    funext (mgf_update_zero_eq_mgf_eval (zanidmMeasure N α ζ) j)
  have h0 : (0 : ℝ) ∈ interior
      (integrableExpSet (fun y : Fin d → ℕ ↦ (y j : ℝ)) (zanidmMeasure N α ζ)) := by
    rw [integrableExpSet_zanidmMeasure hd N hα, interior_univ]; trivial
  have hsecond : iteratedDeriv 2 (fun s : ℝ ↦ mgf (fun y : Fin d → ℕ ↦
        ∑ i, Function.update (0 : Fin d → ℝ) j s i * (y i : ℝ)) (zanidmMeasure N α ζ) 1) 0 =
      ∫ y : Fin d → ℕ, (y j : ℝ) ^ 2 ∂zanidmMeasure N α ζ := by
    rw [hfn, iteratedDeriv_mgf_zero h0 2]; rfl
  have _ := isProbabilityMeasure_zanidmMeasure N hα ζ
  have hmem : MemLp (fun y : Fin d → ℕ ↦ (y j : ℝ)) 2 (zanidmMeasure N α ζ) :=
    (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).mpr
      (integrable_zanidmMeasure hd N hα ζ _)
  have hvar : Var[fun y : Fin d → ℕ ↦ (y j : ℝ); zanidmMeasure N α ζ] +
      (∫ y : Fin d → ℕ, (y j : ℝ) ∂zanidmMeasure N α ζ) ^ 2 =
      ∫ y : Fin d → ℕ, (y j : ℝ) ^ 2 ∂zanidmMeasure N α ζ := by
    have hv := variance_eq_sub hmem; simp only [Pi.pow_apply] at hv; linarith
  refine ⟨hsecond, hsecond.trans hvar.symm, ?_⟩
  have hderiv_eq : deriv (fun s : ℝ ↦ mgf (fun y : Fin d → ℕ ↦
        ∑ i, Function.update (0 : Fin d → ℝ) j s i * (y i : ℝ)) (zanidmMeasure N α ζ) 1) =
      fun s : ℝ ↦ (N : ℝ) * etaSingleActive (zetaReal ζ) j * Real.exp ((N : ℝ) * s) +
        etaAllActive (zetaReal ζ) * ∑ k ∈ Finset.piAntidiag Finset.univ N,
          (((N.factorial : ℝ) / ∏ i, ((k i).factorial : ℝ)) *
            (Real.Gamma (alphaSum α) / Real.Gamma (alphaSum α + (N : ℝ)) *
              ∏ i, Real.Gamma (α i + (k i : ℝ)) / Real.Gamma (α i))) *
            (k j : ℝ) *
              Real.exp (∑ i, Function.update (0 : Fin d → ℝ) j s i * (k i : ℝ)) +
        ∑ S ∈ marginalZeroSubsets j, etaSubset (zetaReal ζ) S *
          ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset {m : Fin d // m ∉ S}) N,
            (((N.factorial : ℝ) / ∏ i, ((k i).factorial : ℝ)) *
              (Real.Gamma (alphaSubsetSum α S) / Real.Gamma (alphaSubsetSum α S + (N : ℝ)) *
                ∏ i, Real.Gamma (α i.1 + (k i : ℝ)) / Real.Gamma (α i.1))) *
              (zeroExtendCount S k j : ℝ) *
                Real.exp (∑ i, Function.update (0 : Fin d → ℝ) j s i.1 * (k i : ℝ)) :=
    funext fun s ↦ (hasDerivAt_mgf_zanidmMeasure_update hd N hα ζ 0 j s).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_eq]
  have hexp_n : HasDerivAt (fun s : ℝ ↦
      (N : ℝ) * etaSingleActive (zetaReal ζ) j * Real.exp ((N : ℝ) * s))
      (etaSingleActive (zetaReal ζ) j * (N : ℝ) ^ 2) 0 := by
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp ((N : ℝ) * s))
        (Real.exp ((N : ℝ) * 0) * (N : ℝ)) 0 := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_exp ((N : ℝ) * 0)).comp 0 ((hasDerivAt_id 0).const_mul (N : ℝ))
    convert hexp.const_mul ((N : ℝ) * etaSingleActive (zetaReal ζ) j) using 1; simp; ring
  have hd_full : HasDerivAt (fun s : ℝ ↦ etaAllActive (zetaReal ζ) *
      ∑ k ∈ Finset.piAntidiag Finset.univ N,
        (((N.factorial : ℝ) / ∏ i, ((k i).factorial : ℝ)) *
          (Real.Gamma (alphaSum α) / Real.Gamma (alphaSum α + (N : ℝ)) *
            ∏ i, Real.Gamma (α i + (k i : ℝ)) / Real.Gamma (α i))) *
          (k j : ℝ) *
            Real.exp (∑ i, Function.update (0 : Fin d → ℝ) j s i * (k i : ℝ)))
      (etaAllActive (zetaReal ζ) * ((N : ℝ) * α j * ((N : ℝ) * (1 + α j) + alphaOtherSum α j) /
        ((α j + alphaOtherSum α j) * (1 + α j + alphaOtherSum α j)))) 0 := by
    have hp := (hasDerivAt_piAntidiag_exp_update (fun k : Fin d → ℕ ↦
      (((N.factorial : ℝ) / ∏ i, ((k i).factorial : ℝ)) *
        (Real.Gamma (alphaSum α) / Real.Gamma (alphaSum α + (N : ℝ)) *
          ∏ i, Real.Gamma (α i + (k i : ℝ)) / Real.Gamma (α i))) * (k j : ℝ)) N id j 0 0).const_mul
      (etaAllActive (zetaReal ζ))
    have heval : (∑ k ∈ Finset.piAntidiag Finset.univ N,
        (((N.factorial : ℝ) / ∏ i, ((k i).factorial : ℝ)) *
          (Real.Gamma (alphaSum α) / Real.Gamma (alphaSum α + (N : ℝ)) *
            ∏ i, Real.Gamma (α i + (k i : ℝ)) / Real.Gamma (α i))) *
          (k j : ℝ) * (∑ i : Fin d, if i = j then (k i : ℝ) else 0) *
          Real.exp (∑ i, Function.update (0 : Fin d → ℝ) j 0 i * (k i : ℝ))) =
        (N : ℝ) * α j * ((N : ℝ) * (1 + α j) + alphaOtherSum α j) /
          ((α j + alphaOtherSum α j) * (1 + α j + alphaOtherSum α j)) := by
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply, zero_mul,
        Function.update_apply, ite_self, Finset.sum_const_zero, Real.exp_zero, mul_one]
      rw [alphaSum_def α]
      have hsq : ∀ k : Fin d → ℕ,
          (((N.factorial : ℝ) / ∏ i, ((k i).factorial : ℝ)) *
            (Real.Gamma (∑ i, α i) / Real.Gamma ((∑ i, α i) + (N : ℝ)) *
              ∏ i, Real.Gamma (α i + (k i : ℝ)) / Real.Gamma (α i))) *
            (k j : ℝ) * (k j : ℝ) =
          (((N.factorial : ℝ) / ∏ i, ((k i).factorial : ℝ)) *
            (Real.Gamma (∑ i, α i) / Real.Gamma ((∑ i, α i) + (N : ℝ)) *
              ∏ i, Real.Gamma (α i + (k i : ℝ)) / Real.Gamma (α i))) *
            (k j : ℝ) ^ 2 := fun _ ↦ by ring
      rw [Finset.sum_congr rfl (fun k _ ↦ hsq k),
        sum_piAntidiag_dm_eq_integral N hα (fun k ↦ (k j : ℝ) ^ 2),
        integral_sq_cast_apply_dm hα N j, ← alphaOtherSum_def]
    refine hp.congr_deriv ?_
    exact congrArg _ heval
  have hd_sub_each : ∀ S ∈ marginalZeroSubsets j, HasDerivAt (fun s : ℝ ↦
      etaSubset (zetaReal ζ) S * ∑ k ∈ Finset.piAntidiag
          (Finset.univ : Finset {m : Fin d // m ∉ S}) N,
        (((N.factorial : ℝ) / ∏ i, ((k i).factorial : ℝ)) *
          (Real.Gamma (alphaSubsetSum α S) / Real.Gamma (alphaSubsetSum α S + (N : ℝ)) *
            ∏ i, Real.Gamma (α i.1 + (k i : ℝ)) / Real.Gamma (α i.1))) *
          (zeroExtendCount S k j : ℝ) *
            Real.exp (∑ i, Function.update (0 : Fin d → ℝ) j s i.1 * (k i : ℝ)))
      (etaSubset (zetaReal ζ) S *
        ((N : ℝ) * α j * ((N : ℝ) * (1 + α j) + alphaMarginalSubsetSum α j S) /
          ((α j + alphaMarginalSubsetSum α j S) *
            (1 + α j + alphaMarginalSubsetSum α j S)))) 0 := fun S hS ↦ by
    have hjS : j ∉ S := (mem_marginalZeroSubsets_iff.mp hS).2.2
    have hne : Nonempty {m : Fin d // m ∉ S} := ⟨⟨j, hjS⟩⟩
    have hp := (hasDerivAt_piAntidiag_exp_update (fun k : {m : Fin d // m ∉ S} → ℕ ↦
      (((N.factorial : ℝ) / ∏ i, ((k i).factorial : ℝ)) *
        (Real.Gamma (alphaSubsetSum α S) / Real.Gamma (alphaSubsetSum α S + (N : ℝ)) *
          ∏ i, Real.Gamma (α i.1 + (k i : ℝ)) / Real.Gamma (α i.1))) *
        (zeroExtendCount S k j : ℝ)) N Subtype.val j 0 0).const_mul (etaSubset (zetaReal ζ) S)
    have heval : (∑ k ∈ Finset.piAntidiag (Finset.univ : Finset {m : Fin d // m ∉ S}) N,
        (((N.factorial : ℝ) / ∏ i, ((k i).factorial : ℝ)) *
          (Real.Gamma (alphaSubsetSum α S) / Real.Gamma (alphaSubsetSum α S + (N : ℝ)) *
            ∏ i, Real.Gamma (α i.1 + (k i : ℝ)) / Real.Gamma (α i.1))) *
          (zeroExtendCount S k j : ℝ) *
          (∑ i : {m : Fin d // m ∉ S}, if i.1 = j then (k i : ℝ) else 0) *
          Real.exp (∑ i, Function.update (0 : Fin d → ℝ) j 0 i.1 * (k i : ℝ))) =
        (N : ℝ) * α j * ((N : ℝ) * (1 + α j) + alphaMarginalSubsetSum α j S) /
          ((α j + alphaMarginalSubsetSum α j S) *
            (1 + α j + alphaMarginalSubsetSum α j S)) := by
      have hterm : ∀ k : {m : Fin d // m ∉ S} → ℕ,
          (∑ i : {m : Fin d // m ∉ S}, if i.1 = j then (k i : ℝ) else 0) = (k ⟨j, hjS⟩ : ℝ) :=
        fun k ↦ by
          rw [Finset.sum_eq_single (⟨j, hjS⟩ : {m : Fin d // m ∉ S})
            (fun i _ hij ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Subtype.ext h) hij) (by simp)]
          simp
      simp only [hterm, Pi.zero_apply, Function.update_apply, ite_self, zero_mul,
        Finset.sum_const_zero, Real.exp_zero, mul_one, zeroExtendCount_of_notMem _ hjS]
      rw [alphaSubsetSum_def α S, ← sum_compl_subtype_eq' S α]
      have hsq : ∀ k : {m : Fin d // m ∉ S} → ℕ,
          (((N.factorial : ℝ) / ∏ i, ((k i).factorial : ℝ)) *
            (Real.Gamma (∑ m : {i : Fin d // i ∉ S}, α m.1) /
              Real.Gamma ((∑ m : {i : Fin d // i ∉ S}, α m.1) + (N : ℝ)) *
              ∏ i, Real.Gamma (α i.1 + (k i : ℝ)) / Real.Gamma (α i.1))) *
            (k ⟨j, hjS⟩ : ℝ) * (k ⟨j, hjS⟩ : ℝ) =
          (((N.factorial : ℝ) / ∏ i, ((k i).factorial : ℝ)) *
            (Real.Gamma (∑ m : {i : Fin d // i ∉ S}, α m.1) /
              Real.Gamma ((∑ m : {i : Fin d // i ∉ S}, α m.1) + (N : ℝ)) *
              ∏ i, Real.Gamma (α i.1 + (k i : ℝ)) / Real.Gamma (α i.1))) *
            (k ⟨j, hjS⟩ : ℝ) ^ 2 := fun _ ↦ by ring
      rw [Finset.sum_congr rfl (fun k _ ↦ hsq k),
        @sum_piAntidiag_dm_eq_integral {m : Fin d // m ∉ S} _ hne _ N (fun m ↦ α m.1)
          (fun m ↦ hα m.1) (fun k ↦ (k ⟨j, hjS⟩ : ℝ) ^ 2),
        @integral_sq_cast_apply_dm {m : Fin d // m ∉ S} _ _ hne (fun m ↦ α m.1)
          (fun m ↦ hα m.1) N ⟨j, hjS⟩, sum_subtype_erase_eq' α hjS]
    refine hp.congr_deriv ?_
    exact congrArg _ heval
  exact ((hexp_n.fun_add hd_full).fun_add (HasDerivAt.fun_sum hd_sub_each)).deriv

end Papers.arxiv_2501_13879
