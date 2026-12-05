module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheyuan Lai, Michael C. H. Choi,
   "Information-theoretic coordinate subset and partition selection of multivariate Markov
   chains via submodular optimization", arXiv:2503.23340, https://arxiv.org/abs/2503.23340, DOI:
   https://doi.org/10.1007/s10878-026-01417-4. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Polymatroid
public import Papers.arxiv_2503_23340.MarkovProjection

import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Edge Distributions, Projected Entropy Rates, Markov KL Divergence, and the Partition Lemma

This module formalizes Markov edge distributions $\pi \boxtimes M$, projected Markov entropy rates
$H_{\pi^{(S)}}(P_\pi^{(S)})$ and projected edge entropies $H(\pi^{(S)} \boxtimes P_\pi^{(S)})$,
Fujishige's entropic polymatroid property for projected edge entropies, extended-real and
real-valued $\pi$-weighted Markov Kullback–Leibler divergences $D_{\mathrm{KL}}^\pi(M \Vert L)$,
and the partition lemma for keep-$S$-in and leave-$S$-out projections under standard Lean axioms.

## Main declarations

- `edgeDist`, `isProbDist_edgeDist`, `markovEntropyRate_eq_sub_finiteShannonEntropy`,
  `markovEntropyRate_tensorMatrix`: Markov edge distribution $\pi \boxtimes M$, entropy-rate
  decomposition $H_\pi(M) = H(\pi \boxtimes M) - H(\pi)$, and binary tensorization.
- `keepInEntropyRate`, `keepInEdgeEntropy`, `keepInEntropyRate_empty`, `keepInEntropyRate_univ`,
  `keepInEdgeEntropy_empty`, `keepInEdgeEntropy_univ`, `keepInEntropyRate_nonneg`,
  `keepInEntropyRate_eq_keepInEdgeEntropy_sub`, `keepInEntropyRate_singleton_le_log_card`,
  `isPolymatroidRank_keepInEdgeEntropy`, `isSubmodular_keepInEdgeEntropy`,
  `monotone_keepInEdgeEntropy`: projected entropy rates and edge entropies, together with
  polymatroid rank, submodularity, and monotonicity of
  $S \mapsto H(\pi^{(S)} \boxtimes P_\pi^{(S)})$.
- `markovKLDivENNReal`, `markovKLDiv`, `markovKLDiv_reindex`,
  `markovKLDivENNReal_eq_ofReal_markovKLDiv`, `markovKLDivENNReal_eq_top_of_eq_zero`,
  `markovKLDiv_nonneg`, `markovKLDiv_self`, `markovKLDiv_eq_zero_iff`, `markovKLDiv_tensorMatrix`:
  extended-real and real-valued $\pi$-weighted Markov KL divergences, equivalence under support
  domination, nonnegativity, definiteness, and binary tensorization.
- `markovKLDivENNReal_keepInMatrix_le`, `markovKLDiv_keepInMatrix_le`,
  `markovKLDivENNReal_leaveOutMatrix_le`, `markovKLDiv_leaveOutMatrix_le`: the partition lemma for
  keep-$S$-in and leave-$S$-out projected transition matrices.

## Source correspondence

Source file: `submodular_untracked.tex` (`arXiv:2503.23340`):

- `\label{subsec:infotheoryMC}`: `markovKLDivENNReal`, `markovKLDiv`,
  `markovKLDivENNReal_eq_ofReal_markovKLDiv`, `markovKLDiv_nonneg`, `markovKLDiv_self`,
  `markovKLDiv_eq_zero_iff`, `markovKLDiv_tensorMatrix`.
- `\label{thm:part_lem}`: `markovKLDivENNReal_keepInMatrix_le`, `markovKLDiv_keepInMatrix_le`,
  `markovKLDivENNReal_leaveOutMatrix_le`, `markovKLDiv_leaveOutMatrix_le`.
- `\label{sec:entropy_rate}`, `\label{eq:map_productform_entropyrate}`: `edgeDist`,
  `isProbDist_edgeDist`, `markovEntropyRate_eq_sub_finiteShannonEntropy`, `keepInEntropyRate`,
  `keepInEdgeEntropy`, `keepInEntropyRate_empty`, `keepInEntropyRate_univ`,
  `keepInEntropyRate_nonneg`, `keepInEntropyRate_eq_keepInEdgeEntropy_sub`,
  `keepInEntropyRate_singleton_le_log_card`, `isPolymatroidRank_keepInEdgeEntropy`,
  `isSubmodular_keepInEdgeEntropy`, `monotone_keepInEdgeEntropy`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_23340

open Finset Matrix MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators ENNReal

/-! ### 1. Edge Distributions, Entropy-Rate Decomposition, and Markov KL Divergence -/

noncomputable section EdgeDistAndMarkovKL

/-- Edge distribution $(\pi \boxtimes M)(x, y) = \pi(x)\,M(x, y)$ on $\alpha \times \alpha$. -/
def edgeDist {α : Type*} (π : α → ℝ) (M : Matrix α α ℝ) : α × α → ℝ :=
  fun p ↦ π p.1 * M p.1 p.2

lemma edgeDist_def {α : Type*} (π : α → ℝ) (M : Matrix α α ℝ) :
    edgeDist π M = fun p ↦ π p.1 * M p.1 p.2 := rfl

@[simp, grind =] lemma edgeDist_apply {α : Type*} (π : α → ℝ) (M : Matrix α α ℝ) (p : α × α) :
    edgeDist π M p = π p.1 * M p.1 p.2 := rfl

/-- If $\pi$ is a probability distribution and $M$ is row-stochastic, then `edgeDist π M` is a
probability distribution on $\alpha \times \alpha$. -/
theorem isProbDist_edgeDist {α : Type*} [Fintype α] {π : α → ℝ} {M : Matrix α α ℝ}
    (hπ : IsProbDist π) (hM : IsStochasticMatrix M) :
    IsProbDist (edgeDist π M) := by
  rw [isProbDist_iff]
  refine ⟨fun p ↦ mul_nonneg (hπ.nonneg p.1) (hM.nonneg p.1 p.2), ?_⟩
  rw [Fintype.sum_prod_type]
  simp_rw [edgeDist_apply, ← Finset.mul_sum, hM.row_sum, mul_one, hπ.sum_eq_one]

/-- Entropy-rate decomposition $H_\pi(M) = H(\pi \boxtimes M) - H(\pi)$ for any weight function
$\pi$ and row-stochastic matrix $M$. -/
theorem markovEntropyRate_eq_sub_finiteShannonEntropy {α : Type*} [Fintype α] (π : α → ℝ)
    {M : Matrix α α ℝ} (hM : IsStochasticMatrix M) :
    markovEntropyRate π M =
      finiteShannonEntropy (edgeDist π M) - finiteShannonEntropy π := by
  rw [markovEntropyRate_def, finiteShannonEntropy_def, finiteShannonEntropy_def,
    Fintype.sum_prod_type]
  have hsum : ∑ x : α, ∑ y : α, edgeDist π M (x, y) * Real.log (edgeDist π M (x, y)) =
      (∑ x : α, ∑ y : α, π x * M x y * Real.log (M x y)) +
        ∑ x : α, π x * Real.log (π x) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hinner : (∑ y : α, π x * M x y * Real.log (π x * M x y)) =
        (∑ y : α, π x * M x y * Real.log (M x y)) + π x * Real.log (π x) := by
      by_cases hπx : π x = 0
      · simp [hπx]
      · have hterm : ∀ y : α, π x * M x y * Real.log (π x * M x y) =
            π x * M x y * Real.log (M x y) + M x y * (π x * Real.log (π x)) := fun y ↦ by
          by_cases hMxy : M x y = 0
          · simp [hMxy]
          · rw [Real.log_mul hπx hMxy]; ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hM.row_sum x, one_mul]
    simpa [edgeDist_apply] using hinner
  linarith

private lemma finiteShannonEntropy_tensorDist {α β : Type*} [Fintype α] [Fintype β]
    {μ₁ : α → ℝ} {μ₂ : β → ℝ} (hμ₁ : IsProbDist μ₁) (hμ₂ : IsProbDist μ₂) :
    finiteShannonEntropy (tensorDist μ₁ μ₂) =
      finiteShannonEntropy μ₁ + finiteShannonEntropy μ₂ := by
  rw [finiteShannonEntropy_def, finiteShannonEntropy_def, finiteShannonEntropy_def,
    Fintype.sum_prod_type]
  have hrow : ∀ a : α, (∑ b : β, μ₁ a * μ₂ b * Real.log (μ₁ a * μ₂ b)) =
      μ₁ a * Real.log (μ₁ a) + μ₁ a * ∑ b : β, μ₂ b * Real.log (μ₂ b) := fun a ↦ by
    by_cases ha : μ₁ a = 0
    · simp [ha]
    · have hterm : ∀ b : β, μ₁ a * μ₂ b * Real.log (μ₁ a * μ₂ b) =
          μ₂ b * (μ₁ a * Real.log (μ₁ a)) + μ₁ a * (μ₂ b * Real.log (μ₂ b)) := fun b ↦ by
        by_cases hb : μ₂ b = 0
        · simp [hb]
        · rw [Real.log_mul ha hb]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hμ₂.sum_eq_one, one_mul,
        ← Finset.mul_sum]
  simp_rw [tensorDist_apply, hrow, Finset.sum_add_distrib, ← Finset.sum_mul, hμ₁.sum_eq_one,
    one_mul]
  ring

/-- Binary tensorization of Markov entropy rate:
$H_{\pi_1 \otimes \pi_2}(M_1 \otimes M_2) = H_{\pi_1}(M_1) + H_{\pi_2}(M_2)$. -/
theorem markovEntropyRate_tensorMatrix {α β : Type*} [Fintype α] [Fintype β] {π₁ : α → ℝ}
    {π₂ : β → ℝ} (hπ₁ : IsProbDist π₁) (hπ₂ : IsProbDist π₂) {M₁ : Matrix α α ℝ}
    {M₂ : Matrix β β ℝ} (hM₁ : IsStochasticMatrix M₁) (hM₂ : IsStochasticMatrix M₂) :
    markovEntropyRate (tensorDist π₁ π₂) (tensorMatrix M₁ M₂) =
      markovEntropyRate π₁ M₁ + markovEntropyRate π₂ M₂ := by
  rw [markovEntropyRate_eq_sub_finiteShannonEntropy (tensorDist π₁ π₂)
        (isStochasticMatrix_tensorMatrix hM₁ hM₂),
    markovEntropyRate_eq_sub_finiteShannonEntropy π₁ hM₁,
    markovEntropyRate_eq_sub_finiteShannonEntropy π₂ hM₂]
  have hedge : edgeDist (tensorDist π₁ π₂) (tensorMatrix M₁ M₂) =
      tensorDist (edgeDist π₁ M₁) (edgeDist π₂ M₂) ∘ Equiv.prodProdProdComm α β α β := by
    ext ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩
    simp [edgeDist_apply, tensorDist_apply, tensorMatrix_apply]
    ring
  rw [hedge, finiteShannonEntropy_comp_equiv (Equiv.prodProdProdComm α β α β),
    finiteShannonEntropy_tensorDist (isProbDist_edgeDist hπ₁ hM₁) (isProbDist_edgeDist hπ₂ hM₂),
    finiteShannonEntropy_tensorDist hπ₁ hπ₂]
  ring

/-- Extended-real $\pi$-weighted Markov Kullback–Leibler divergence $D_{\mathrm{KL}}^\pi(M \Vert L)
\in [0, \infty]$ defined as `klDiv` between the induced edge probability measures. -/
def markovKLDivENNReal {α : Type*} [Fintype α] (π : α → ℝ) (M L : Matrix α α ℝ)
    (hπ : IsProbDist π) (hM : IsStochasticMatrix M) (hL : IsStochasticMatrix L) : ℝ≥0∞ :=
  @klDiv (α × α) ⊤
    (@PMF.toMeasure (α × α) ⊤ (isProbDist_edgeDist hπ hM).toPMF)
    (@PMF.toMeasure (α × α) ⊤ (isProbDist_edgeDist hπ hL).toPMF)

lemma markovKLDivENNReal_def {α : Type*} [Fintype α] (π : α → ℝ) (M L : Matrix α α ℝ)
    (hπ : IsProbDist π) (hM : IsStochasticMatrix M) (hL : IsStochasticMatrix L) :
    markovKLDivENNReal π M L hπ hM hL =
      @klDiv (α × α) ⊤
        (@PMF.toMeasure (α × α) ⊤ (isProbDist_edgeDist hπ hM).toPMF)
        (@PMF.toMeasure (α × α) ⊤ (isProbDist_edgeDist hπ hL).toPMF) := rfl

/-- Real-valued $\pi$-weighted Markov Kullback–Leibler divergence
$D_{\mathrm{KL}}^\pi(M \Vert L) = \sum_{x} \pi(x) \sum_{y} M(x, y) \log(M(x, y) / L(x, y))$. -/
def markovKLDiv {α : Type*} [Fintype α] (π : α → ℝ) (M L : Matrix α α ℝ) : ℝ :=
  ∑ x : α, π x * ∑ y : α, M x y * Real.log (M x y / L x y)

lemma markovKLDiv_def {α : Type*} [Fintype α] (π : α → ℝ) (M L : Matrix α α ℝ) :
    markovKLDiv π M L = ∑ x : α, π x * ∑ y : α, M x y * Real.log (M x y / L x y) := rfl

@[simp, grind =] lemma markovKLDiv_self {α : Type*} [Fintype α] (π : α → ℝ) (M : Matrix α α ℝ) :
    markovKLDiv π M M = 0 := by
  rw [markovKLDiv_def]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  have hrow : ∑ y : α, M x y * Real.log (M x y / M x y) = 0 :=
    Finset.sum_eq_zero fun y _ ↦ by
      by_cases hM : M x y = 0
      · simp [hM]
      · simp [div_self hM]
  simp only [hrow, mul_zero]

/-- Reindexing invariance of `markovKLDiv` along a state-space equivalence `e : α ≃ β`. -/
theorem markovKLDiv_reindex {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (π : β → ℝ) (M L : Matrix β β ℝ) :
    markovKLDiv (π ∘ e) (Matrix.reindex e.symm e.symm M) (Matrix.reindex e.symm e.symm L) =
      markovKLDiv π M L := by
  rw [markovKLDiv_def, markovKLDiv_def, ← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [Function.comp_apply, e.apply_symm_apply]
  congr 1; rw [← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun b' _ ↦ ?_
  simp [Matrix.reindex_apply, Matrix.submatrix_apply]

/-- Equivalence between `markovKLDivENNReal` and `ENNReal.ofReal (markovKLDiv π M L)` under support
domination `∀ x y, L x y = 0 → M x y = 0`. -/
theorem markovKLDivENNReal_eq_ofReal_markovKLDiv {α : Type*} [Fintype α] {π : α → ℝ}
    {M L : Matrix α α ℝ} (hπ : IsProbDist π) (hM : IsStochasticMatrix M)
    (hL : IsStochasticMatrix L) (hdom : ∀ x y, L x y = 0 → M x y = 0) :
    markovKLDivENNReal π M L hπ hM hL = ENNReal.ofReal (markovKLDiv π M L) := by
  let _ : MeasurableSpace (α × α) := ⊤
  have _ : MeasurableSingletonClass (α × α) := ⟨fun _ ↦ trivial⟩
  let μM : Measure (α × α) := (isProbDist_edgeDist hπ hM).toPMF.toMeasure
  let μL : Measure (α × α) := (isProbDist_edgeDist hπ hL).toPMF.toMeasure
  have hac : μM ≪ μL := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
    have hpt : ∀ q ∈ s, μM {q} = 0 := fun q hq ↦ by
      have hLq : μL {q} = 0 := measure_mono_null (Set.singleton_subset_iff.mpr hq) hs
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), IsProbDist.toPMF_apply,
        ENNReal.ofReal_eq_zero] at hLq
      have hLq0 : edgeDist π L q = 0 := le_antisymm hLq ((isProbDist_edgeDist hπ hL).nonneg q)
      have hMq0 : edgeDist π M q = 0 := by
        rcases mul_eq_zero.mp hLq0 with hπ0 | hL0
        · simp [edgeDist_apply, hπ0]
        · simp [edgeDist_apply, hdom q.1 q.2 hL0]
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), IsProbDist.toPMF_apply,
        hMq0, ENNReal.ofReal_zero]
    have hfin : s.Finite := Set.toFinite s
    have hsum_s : μM s = ∑ q ∈ hfin.toFinset, μM {q} := by
      calc
        μM s = μM (⋃ q ∈ hfin.toFinset, ({q} : Set (α × α))) := by
              congr 1; ext q; simp [hfin.mem_toFinset]
        _ = ∑ q ∈ hfin.toFinset, μM {q} :=
              measure_biUnion_finset (fun a _ b _ hab ↦ by simp [hab])
                fun _ _ ↦ measurableSet_singleton _
    rw [hsum_s]
    exact Finset.sum_eq_zero fun q hq ↦ hpt q (hfin.mem_toFinset.mp hq)
  rw [markovKLDivENNReal_def]
  change klDiv μM μL = ENNReal.ofReal (markovKLDiv π M L)
  rw [klDiv_of_ac_of_integrable hac Integrable.of_finite,
    integral_fintype (f := llr μM μL) (μ := μM) Integrable.of_finite]
  have hunivM : μM.real Set.univ = 1 := probReal_univ
  have hunivL : μL.real Set.univ = 1 := probReal_univ
  have hsum : (∑ q : α × α, μM.real {q} • llr μM μL q) = markovKLDiv π M L := by
    rw [Fintype.sum_prod_type, markovKLDiv_def]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hMx : μM.real {(x, y)} = π x * M x y := by
      rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        IsProbDist.toReal_toPMF_apply, edgeDist_apply]
    have hLx : μL.real {(x, y)} = π x * L x y := by
      rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        IsProbDist.toReal_toPMF_apply, edgeDist_apply]
    by_cases hπ0 : π x = 0
    · simp [smul_eq_mul, hMx, hπ0]
    · by_cases hM0 : M x y = 0
      · simp [smul_eq_mul, hMx, hM0]
      · have hL0 : L x y ≠ 0 := fun h ↦ hM0 (hdom x y h)
        have hLne : μL {(x, y)} ≠ 0 := by
          intro h0
          rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), IsProbDist.toPMF_apply,
            ENNReal.ofReal_eq_zero, edgeDist_apply] at h0
          exact absurd h0 (not_le.mpr (mul_pos (lt_of_le_of_ne (hπ.nonneg x) (Ne.symm hπ0))
            (lt_of_le_of_ne (hL.nonneg x y) (Ne.symm hL0))))
        simp only [smul_eq_mul]
        rw [Measure.llr_eq_log_real_div_real_singleton μM μL (x, y) hLne
          (measure_ne_top μL _), hMx, hLx, mul_div_mul_left _ _ hπ0]
        ring
  rw [hsum, hunivM, hunivL, add_sub_cancel_right]

/-- If $\pi(x) > 0$, $M(x, y) > 0$, and $L(x, y) = 0$, then the extended-real Markov KL divergence
$D_{\mathrm{KL}}^\pi(M \Vert L)$ equals $\infty$. -/
theorem markovKLDivENNReal_eq_top_of_eq_zero {α : Type*} [Fintype α] {π : α → ℝ}
    {M L : Matrix α α ℝ} (hπ : IsProbDist π) (hM : IsStochasticMatrix M)
    (hL : IsStochasticMatrix L) {x y : α} (hπx : 0 < π x) (hMxy : 0 < M x y) (hLxy : L x y = 0) :
    markovKLDivENNReal π M L hπ hM hL = ⊤ := by
  have hnot_ac : ¬ ((@PMF.toMeasure (α × α) ⊤ (isProbDist_edgeDist hπ hM).toPMF) ≪
      (@PMF.toMeasure (α × α) ⊤ (isProbDist_edgeDist hπ hL).toPMF)) := by
    intro hac
    let _ : MeasurableSpace (α × α) := ⊤
    have hR0 : (@PMF.toMeasure (α × α) ⊤ (isProbDist_edgeDist hπ hL).toPMF) {(x, y)} = 0 := by
      rw [PMF.toMeasure_apply_singleton _ _ (by trivial : @MeasurableSet _ ⊤ _),
        IsProbDist.toPMF_apply, edgeDist_apply, hLxy, mul_zero, ENNReal.ofReal_zero]
    have hM0 := hac hR0
    rw [PMF.toMeasure_apply_singleton _ _ (by trivial : @MeasurableSet _ ⊤ _),
      IsProbDist.toPMF_apply, ENNReal.ofReal_eq_zero, edgeDist_apply] at hM0
    exact absurd hM0 (not_le.mpr (mul_pos hπx hMxy))
  rw [markovKLDivENNReal_def, @klDiv_of_not_ac (α × α) ⊤ _ _ hnot_ac]

/-- Nonnegativity of `markovKLDiv π M L` when `L` dominates `M`. -/
theorem markovKLDiv_nonneg {α : Type*} [Fintype α] {π : α → ℝ} {M L : Matrix α α ℝ}
    (hπ : IsProbDist π) (hM : IsStochasticMatrix M) (hL : IsStochasticMatrix L)
    (hdom : ∀ x y, L x y = 0 → M x y = 0) : 0 ≤ markovKLDiv π M L := by
  classical
  rw [markovKLDiv_def]
  refine Finset.sum_nonneg fun x _ ↦ mul_nonneg (hπ.nonneg x) ?_
  let s : Finset α := Finset.univ.filter fun y ↦ 0 < L x y
  have hs_eq : (∑ y : α, M x y * Real.log (M x y / L x y)) =
      ∑ y ∈ s, M x y * Real.log (M x y / L x y) := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun y ↦ 0 < L x y)]
    have hzero : (∑ y ∈ Finset.univ.filter (fun y ↦ ¬ 0 < L x y),
        M x y * Real.log (M x y / L x y)) = 0 := Finset.sum_eq_zero fun y hy ↦ by
      have hL0 : L x y = 0 := le_antisymm (not_lt.mp (Finset.mem_filter.mp hy).2) (hL.nonneg x y)
      simp [hdom x y hL0]
    rw [hzero, add_zero]
  rw [hs_eq]
  rcases s.eq_empty_or_nonempty with hse | hsne
  · simp [hse]
  · have hM_sum : ∑ y ∈ s, M x y = 1 := by
      rw [← hM.row_sum x, Finset.sum_subset (Finset.filter_subset (fun y : α ↦ 0 < L x y)
        Finset.univ)]
      intro y _ hys
      have hL0 : L x y = 0 := le_antisymm
        (not_lt.mp fun h ↦ hys (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩)) (hL.nonneg x y)
      exact hdom x y hL0
    have hL_sum_le : ∑ y ∈ s, L x y ≤ 1 := by
      rw [← hL.row_sum x]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun y _ _ ↦
        hL.nonneg x y
    have hL_sum_pos : 0 < ∑ y ∈ s, L x y :=
      Finset.sum_pos (fun y hy ↦ (Finset.mem_filter.mp hy).2) hsne
    have hls := sum_mul_log_div_le hsne (fun y _ ↦ hM.nonneg x y)
      (fun y hy ↦ (Finset.mem_filter.mp hy).2)
    rw [hM_sum, one_mul] at hls
    exact (Real.log_nonneg ((one_le_div hL_sum_pos).mpr hL_sum_le)).trans hls

/-- For a full-support distribution $\pi$ and row-stochastic $M, L$ with $L$ dominating $M$,
$D_{\mathrm{KL}}^\pi(M \Vert L) = 0$ if and only if $M = L$. -/
theorem markovKLDiv_eq_zero_iff {α : Type*} [Fintype α] {π : α → ℝ} {M L : Matrix α α ℝ}
    (hπ : IsFullSupportProbDist π) (hM : IsStochasticMatrix M) (hL : IsStochasticMatrix L)
    (hdom : ∀ x y, L x y = 0 → M x y = 0) : markovKLDiv π M L = 0 ↔ M = L := by
  let _ : MeasurableSpace (α × α) := ⊤
  have _ : MeasurableSingletonClass (α × α) := ⟨fun _ ↦ trivial⟩
  have hkl : @klDiv (α × α) ⊤
      (@PMF.toMeasure (α × α) ⊤ (isProbDist_edgeDist hπ.isProbDist hM).toPMF)
      (@PMF.toMeasure (α × α) ⊤ (isProbDist_edgeDist hπ.isProbDist hL).toPMF) =
      ENNReal.ofReal (markovKLDiv π M L) :=
    markovKLDivENNReal_eq_ofReal_markovKLDiv hπ.isProbDist hM hL hdom
  constructor
  · intro h0
    rw [h0, ENNReal.ofReal_zero, klDiv_eq_zero_iff, PMF.toMeasure_inj] at hkl
    ext x y
    have hxy := congrArg (fun q : PMF (α × α) ↦ (q (x, y)).toReal) hkl
    rw [IsProbDist.toReal_toPMF_apply, IsProbDist.toReal_toPMF_apply, edgeDist_apply,
      edgeDist_apply] at hxy
    exact mul_left_cancel₀ (hπ.ne_zero x) hxy
  · intro hML
    subst hML; exact markovKLDiv_self π M

/-- Binary tensorization of Markov KL divergence:
$D_{\mathrm{KL}}^{\pi_1 \otimes \pi_2}(M_1 \otimes M_2 \Vert L_1 \otimes L_2) =
D_{\mathrm{KL}}^{\pi_1}(M_1 \Vert L_1) + D_{\mathrm{KL}}^{\pi_2}(M_2 \Vert L_2)$. -/
theorem markovKLDiv_tensorMatrix {α β : Type*} [Fintype α] [Fintype β] {π₁ : α → ℝ} {π₂ : β → ℝ}
    (hπ₁ : IsProbDist π₁) (hπ₂ : IsProbDist π₂) {M₁ L₁ : Matrix α α ℝ} {M₂ L₂ : Matrix β β ℝ}
    (hM₁ : IsStochasticMatrix M₁) (hM₂ : IsStochasticMatrix M₂)
    (hdom₁ : ∀ x₁ y₁, L₁ x₁ y₁ = 0 → M₁ x₁ y₁ = 0)
    (hdom₂ : ∀ x₂ y₂, L₂ x₂ y₂ = 0 → M₂ x₂ y₂ = 0) :
    markovKLDiv (tensorDist π₁ π₂) (tensorMatrix M₁ M₂) (tensorMatrix L₁ L₂) =
      markovKLDiv π₁ M₁ L₁ + markovKLDiv π₂ M₂ L₂ := by
  rw [markovKLDiv_def, markovKLDiv_def, markovKLDiv_def, Fintype.sum_prod_type]
  have hrow : ∀ x₁ x₂,
      (∑ y : α × β, tensorMatrix M₁ M₂ (x₁, x₂) y *
        Real.log (tensorMatrix M₁ M₂ (x₁, x₂) y / tensorMatrix L₁ L₂ (x₁, x₂) y)) =
      (∑ y₁ : α, M₁ x₁ y₁ * Real.log (M₁ x₁ y₁ / L₁ x₁ y₁)) +
        ∑ y₂ : β, M₂ x₂ y₂ * Real.log (M₂ x₂ y₂ / L₂ x₂ y₂) := fun x₁ x₂ ↦ by
    rw [Fintype.sum_prod_type]
    have hterm : ∀ y₁ y₂,
        M₁ x₁ y₁ * M₂ x₂ y₂ * Real.log ((M₁ x₁ y₁ * M₂ x₂ y₂) / (L₁ x₁ y₁ * L₂ x₂ y₂)) =
          M₂ x₂ y₂ * (M₁ x₁ y₁ * Real.log (M₁ x₁ y₁ / L₁ x₁ y₁)) +
            M₁ x₁ y₁ * (M₂ x₂ y₂ * Real.log (M₂ x₂ y₂ / L₂ x₂ y₂)) := fun y₁ y₂ ↦ by
      by_cases h1 : M₁ x₁ y₁ = 0
      · simp [h1]
      · by_cases h2 : M₂ x₂ y₂ = 0
        · simp [h2]
        · have hL1 : L₁ x₁ y₁ ≠ 0 := fun h ↦ h1 (hdom₁ x₁ y₁ h)
          have hL2 : L₂ x₂ y₂ ≠ 0 := fun h ↦ h2 (hdom₂ x₂ y₂ h)
          rw [mul_div_mul_comm, Real.log_mul (div_ne_zero h1 hL1) (div_ne_zero h2 hL2)]
          ring
    simp_rw [tensorMatrix_apply, hterm, Finset.sum_add_distrib]
    have hfst : (∑ y₁ : α, ∑ y₂ : β, M₂ x₂ y₂ * (M₁ x₁ y₁ * Real.log (M₁ x₁ y₁ / L₁ x₁ y₁))) =
        ∑ y₁ : α, M₁ x₁ y₁ * Real.log (M₁ x₁ y₁ / L₁ x₁ y₁) :=
      Finset.sum_congr rfl fun y₁ _ ↦ by rw [← Finset.sum_mul, hM₂.row_sum x₂, one_mul]
    have hsnd : (∑ y₁ : α, ∑ y₂ : β, M₁ x₁ y₁ * (M₂ x₂ y₂ * Real.log (M₂ x₂ y₂ / L₂ x₂ y₂))) =
        ∑ y₂ : β, M₂ x₂ y₂ * Real.log (M₂ x₂ y₂ / L₂ x₂ y₂) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hM₁.row_sum x₁, one_mul]
    rw [hfst, hsnd]
  simp_rw [hrow, tensorDist_apply, mul_add, Finset.sum_add_distrib]
  have hs1 : (∑ x₁ : α, ∑ x₂ : β,
      π₁ x₁ * π₂ x₂ * ∑ y₁ : α, M₁ x₁ y₁ * Real.log (M₁ x₁ y₁ / L₁ x₁ y₁)) =
      ∑ x₁ : α, π₁ x₁ * ∑ y₁ : α, M₁ x₁ y₁ * Real.log (M₁ x₁ y₁ / L₁ x₁ y₁) :=
    Finset.sum_congr rfl fun x₁ _ ↦ by
      simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hπ₂.sum_eq_one, one_mul]
  have hs2 : (∑ x₁ : α, ∑ x₂ : β,
      π₁ x₁ * π₂ x₂ * ∑ y₂ : β, M₂ x₂ y₂ * Real.log (M₂ x₂ y₂ / L₂ x₂ y₂)) =
      ∑ x₂ : β, π₂ x₂ * ∑ y₂ : β, M₂ x₂ y₂ * Real.log (M₂ x₂ y₂ / L₂ x₂ y₂) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
    have hassoc : ∀ x₁ : α,
        π₁ x₁ * π₂ x₂ * (∑ y₂ : β, M₂ x₂ y₂ * Real.log (M₂ x₂ y₂ / L₂ x₂ y₂)) =
          π₁ x₁ * (π₂ x₂ * ∑ y₂ : β, M₂ x₂ y₂ * Real.log (M₂ x₂ y₂ / L₂ x₂ y₂)) :=
      fun _ ↦ by ring
    simp_rw [hassoc, ← Finset.sum_mul, hπ₁.sum_eq_one, one_mul]
  rw [hs1, hs2]

end EdgeDistAndMarkovKL

/-! ### 2. Projected Entropy Rate, Edge Polymatroid, and the Partition Lemma -/

noncomputable section ProjectedEntropyAndPartitionLemma

variable {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

private lemma sum_edgeDist_restrict_eq {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    (P : Matrix (CoordSpace X) (CoordSpace X) ℝ) (S : Finset I) (xS yS : SubCoordSpace X S) :
    (∑ p : CoordSpace X × CoordSpace X with (S.restrict p.1, S.restrict p.2) = (xS, yS),
        edgeDist π P p) =
      edgeDist (marginalDist π S) (keepInMatrix π P S) (xS, yS) := by
  rw [edgeDist_apply, keepInMatrix_apply, mul_div_cancel₀ _ ((hπ.marginalDist S).ne_zero xS)]
  have hprod_eq : (Finset.univ.filter fun p : CoordSpace X × CoordSpace X ↦
      (S.restrict p.1, S.restrict p.2) = (xS, yS)) =
      (Finset.univ.filter fun x : CoordSpace X ↦ S.restrict x = xS) ×ˢ
        (Finset.univ.filter fun y : CoordSpace X ↦ S.restrict y = yS) := by
    ext ⟨x, y⟩; simp [Prod.ext_iff]
  rw [hprod_eq, Finset.sum_product]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ rfl

private lemma map_edgeDist_pmf {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P) (S : Finset I) :
    (isProbDist_edgeDist hπ.isProbDist hP).toPMF.map (fun p : CoordSpace X × CoordSpace X ↦
      (S.restrict p.1, S.restrict p.2)) =
    (isProbDist_edgeDist (isProbDist_marginalDist hπ.isProbDist S)
      (isStochasticMatrix_keepInMatrix hπ hP S)).toPMF := by
  ext ⟨xS, yS⟩
  rw [IsProbDist.toPMF_apply, PMF.map_apply, tsum_fintype, ← sum_edgeDist_restrict_eq hπ P S xS yS,
    ENNReal.ofReal_sum_of_nonneg (fun p _ ↦ (isProbDist_edgeDist hπ.isProbDist hP).nonneg p),
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : (S.restrict p.1, S.restrict p.2) = (xS, yS)
  · simp_all [IsProbDist.toPMF_apply]
  · have hp1 : (xS, yS) ≠ (S.restrict p.1, S.restrict p.2) := Ne.symm hp
    simp only [hp, hp1]
    split_ifs <;> rfl

/-- Projected Markov entropy rate $H_{\pi^{(S)}}(P_\pi^{(S)})$ on coordinate subset $S$. -/
def keepInEntropyRate (π : CoordSpace X → ℝ) (P : Matrix (CoordSpace X) (CoordSpace X) ℝ)
    (S : Finset I) : ℝ :=
  markovEntropyRate (marginalDist π S) (keepInMatrix π P S)

lemma keepInEntropyRate_def (π : CoordSpace X → ℝ) (P : Matrix (CoordSpace X) (CoordSpace X) ℝ)
    (S : Finset I) :
    keepInEntropyRate π P S = markovEntropyRate (marginalDist π S) (keepInMatrix π P S) := rfl

/-- Projected edge Shannon entropy $H(\pi^{(S)} \boxtimes P_\pi^{(S)})$ on coordinate subset $S$. -/
def keepInEdgeEntropy (π : CoordSpace X → ℝ) (P : Matrix (CoordSpace X) (CoordSpace X) ℝ)
    (S : Finset I) : ℝ :=
  finiteShannonEntropy (edgeDist (marginalDist π S) (keepInMatrix π P S))

lemma keepInEdgeEntropy_def (π : CoordSpace X → ℝ) (P : Matrix (CoordSpace X) (CoordSpace X) ℝ)
    (S : Finset I) :
    keepInEdgeEntropy π P S =
      finiteShannonEntropy (edgeDist (marginalDist π S) (keepInMatrix π P S)) := rfl

/-- Keep-`∅`-in Markov entropy rate vanishes. -/
@[grind =] theorem keepInEntropyRate_empty {π : CoordSpace X → ℝ}
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hπ : IsFullSupportProbDist π)
    (hP : IsStochasticMatrix P) : keepInEntropyRate π P ∅ = 0 := by
  rw [keepInEntropyRate_def, keepInMatrix_empty hπ hP, markovEntropyRate_one]

/-- Keep-`Finset.univ`-in Markov entropy rate equals `markovEntropyRate π P`. -/
@[grind =] theorem keepInEntropyRate_univ {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) (P : Matrix (CoordSpace X) (CoordSpace X) ℝ) :
    keepInEntropyRate π P Finset.univ = markovEntropyRate π P := by
  rw [keepInEntropyRate_def, keepInMatrix_univ hπ P,
    markovEntropyRate_eq_sum_finiteShannonEntropy,
    markovEntropyRate_eq_sum_finiteShannonEntropy,
    ← Equiv.sum_comp subCoordUnivEquiv]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [marginalDist_univ, subCoordUnivEquiv.symm_apply_apply]
  have hrow : Matrix.reindex subCoordUnivEquiv subCoordUnivEquiv P (subCoordUnivEquiv x) =
      P x ∘ subCoordUnivEquiv.symm := by
    ext y; rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]; rfl
  rw [hrow, finiteShannonEntropy_comp_equiv]

/-- Nonnegativity of the projected Markov entropy rate $H_{\pi^{(S)}}(P_\pi^{(S)}) \ge 0$. -/
theorem keepInEntropyRate_nonneg {π : CoordSpace X → ℝ}
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hπ : IsFullSupportProbDist π)
    (hP : IsStochasticMatrix P) (S : Finset I) : 0 ≤ keepInEntropyRate π P S :=
  markovEntropyRate_nonneg (isProbDist_marginalDist hπ.isProbDist S)
    (isStochasticMatrix_keepInMatrix hπ hP S)

/-- Decomposition $H_{\pi^{(S)}}(P_\pi^{(S)}) = H(\pi^{(S)} \boxtimes P_\pi^{(S)}) -
H(\pi^{(S)})$. -/
theorem keepInEntropyRate_eq_keepInEdgeEntropy_sub {π : CoordSpace X → ℝ}
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hπ : IsFullSupportProbDist π)
    (hP : IsStochasticMatrix P) (S : Finset I) :
    keepInEntropyRate π P S =
      keepInEdgeEntropy π P S - finiteShannonEntropy (marginalDist π S) :=
  markovEntropyRate_eq_sub_finiteShannonEntropy (marginalDist π S)
    (isStochasticMatrix_keepInMatrix hπ hP S)

/-- Single-coordinate entropy rate bound $H_{\pi^{(\{i\})}}(P_\pi^{(\{i\})}) \le \log |X_i|$. -/
theorem keepInEntropyRate_singleton_le_log_card {π : CoordSpace X → ℝ}
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hπ : IsFullSupportProbDist π)
    (hP : IsStochasticMatrix P) (i : I) :
    keepInEntropyRate π P {i} ≤ Real.log (Fintype.card (X i)) := by
  rw [keepInEntropyRate_def, markovEntropyRate_eq_sum_finiteShannonEntropy]
  have hrow : ∀ xS : SubCoordSpace X {i},
      finiteShannonEntropy (keepInMatrix π P {i} xS) ≤ Real.log (Fintype.card (X i)) := fun xS ↦ by
    have hst := isStochasticMatrix_keepInMatrix hπ hP {i}
    have hbd :=
      finiteShannonEntropy_le_log_card (isProbDist_iff.mpr ⟨hst.nonneg xS, hst.row_sum xS⟩)
    rwa [Fintype.card_congr (subCoordSingletonEquiv i)] at hbd
  calc
    ∑ xS : SubCoordSpace X {i},
        marginalDist π {i} xS * finiteShannonEntropy (keepInMatrix π P {i} xS)
      ≤ ∑ xS : SubCoordSpace X {i}, marginalDist π {i} xS * Real.log (Fintype.card (X i)) :=
        Finset.sum_le_sum fun xS _ ↦ mul_le_mul_of_nonneg_left (hrow xS)
          ((isProbDist_marginalDist hπ.isProbDist {i}).nonneg xS)
    _ = Real.log (Fintype.card (X i)) := by
        rw [← Finset.sum_mul, (isProbDist_marginalDist hπ.isProbDist {i}).sum_eq_one, one_mul]

/-- Entropic polymatroid property for projected edge entropies: for any full-support probability
distribution $\pi$ and row-stochastic matrix $P$, $S \mapsto H(\pi^{(S)} \boxtimes P_\pi^{(S)})$ is
a polymatroid rank function on `Finset I`. -/
theorem isPolymatroidRank_keepInEdgeEntropy {π : CoordSpace X → ℝ}
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hπ : IsFullSupportProbDist π)
    (hP : IsStochasticMatrix P) :
    IsPolymatroidRank (keepInEdgeEntropy π P) := by
  let _ : ∀ i : I, MeasurableSpace (X i × X i) := fun _ ↦ ⊤
  have _ : ∀ i : I, MeasurableSingletonClass (X i × X i) := fun _ ↦ ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace (CoordSpace X × CoordSpace X) := ⊤
  have _ : MeasurableSingletonClass (CoordSpace X × CoordSpace X) := ⟨fun _ ↦ trivial⟩
  let ePair : (CoordSpace X × CoordSpace X) ≃ (∀ i : I, X i × X i) :=
    { toFun := fun p i ↦ (p.1 i, p.2 i)
      invFun := fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eSub : ∀ S : Finset I,
      (SubCoordSpace X S × SubCoordSpace X S) ≃ (∀ i : ↥S, X i.1 × X i.1) := fun S ↦
    { toFun := fun p i ↦ (p.1 i, p.2 i)
      invFun := fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hedge : IsProbDist (edgeDist π P) := isProbDist_edgeDist hπ.isProbDist hP
  let μ : Measure (∀ i : I, X i × X i) := (hedge.toPMF.map ePair).toMeasure
  have : IsProbabilityMeasure μ := by dsimp only [μ]; infer_instance
  have hpoly := isPolymatroidRank_subsetEntropyReal μ
  have hEq : ∀ S : Finset I, keepInEdgeEntropy π P S = subsetEntropyReal μ S := by
    intro S; classical
    let _ : MeasurableSpace (SubCoordSpace X S × SubCoordSpace X S) := ⊤
    rw [keepInEdgeEntropy_def, subsetEntropyReal_eq_shannonEntropyReal]
    have hcomp : S.restrict ∘ ePair = eSub S ∘ (fun p : CoordSpace X × CoordSpace X ↦
        (S.restrict p.1, S.restrict p.2)) := rfl
    have hm1 : Measurable (S.restrict : (∀ i : I, X i × X i) → (∀ i : ↥S, X i.1 × X i.1)) :=
      measurable_of_countable _
    have hmap : μ.map S.restrict =
        (@PMF.toMeasure (∀ i : ↥S, X i.1 × X i.1) MeasurableSpace.pi
          ((hedge.toPMF.map (fun p : CoordSpace X × CoordSpace X ↦
            (S.restrict p.1, S.restrict p.2))).map (eSub S))) := by
      dsimp only [μ]
      rw [PMF.toMeasure_map (S.restrict : (∀ i : I, X i × X i) → (∀ i : ↥S, X i.1 × X i.1))
          (hedge.toPMF.map ePair) hm1,
        PMF.map_comp, hcomp, ← PMF.map_comp]
    rw [hmap, shannonEntropyReal_toMeasure,
      pmfShannonEntropyReal_map_of_injective _ (eSub S).injective,
      map_edgeDist_pmf hπ hP S, ← IsProbDist.finiteShannonEntropy_eq_pmfShannonEntropyReal]
  simpa only [funext hEq] using hpoly

/-- Keep-`∅`-in edge Shannon entropy vanishes. -/
@[grind =] theorem keepInEdgeEntropy_empty {π : CoordSpace X → ℝ}
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hπ : IsFullSupportProbDist π)
    (hP : IsStochasticMatrix P) : keepInEdgeEntropy π P ∅ = 0 :=
  (isPolymatroidRank_keepInEdgeEntropy hπ hP).map_empty

/-- Keep-`Finset.univ`-in edge Shannon entropy equals `finiteShannonEntropy (edgeDist π P)`. -/
@[grind =] theorem keepInEdgeEntropy_univ {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) (P : Matrix (CoordSpace X) (CoordSpace X) ℝ) :
    keepInEdgeEntropy π P Finset.univ = finiteShannonEntropy (edgeDist π P) := by
  rw [keepInEdgeEntropy_def, keepInMatrix_univ hπ P]
  have hedge : edgeDist (marginalDist π Finset.univ)
      (Matrix.reindex subCoordUnivEquiv subCoordUnivEquiv P) =
      edgeDist π P ∘ Equiv.prodCongr subCoordUnivEquiv.symm subCoordUnivEquiv.symm := by
    ext ⟨x, y⟩
    rw [Function.comp_apply, Equiv.prodCongr_apply, Prod.map_apply, edgeDist_apply, edgeDist_apply,
      marginalDist_univ, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [hedge, finiteShannonEntropy_comp_equiv]

/-- Submodularity of projected edge Shannon entropy
$S \mapsto H(\pi^{(S)} \boxtimes P_\pi^{(S)})$. -/
theorem isSubmodular_keepInEdgeEntropy {π : CoordSpace X → ℝ}
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hπ : IsFullSupportProbDist π)
    (hP : IsStochasticMatrix P) : TauCeti.IsSubmodular (keepInEdgeEntropy π P) :=
  (TauCeti.isSubmodular_def _).mpr fun S T ↦
    (isPolymatroidRank_keepInEdgeEntropy hπ hP).submodular S T

/-- Monotonicity of projected edge Shannon entropy
$S \mapsto H(\pi^{(S)} \boxtimes P_\pi^{(S)})$. -/
theorem monotone_keepInEdgeEntropy {π : CoordSpace X → ℝ}
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hπ : IsFullSupportProbDist π)
    (hP : IsStochasticMatrix P) : Monotone (keepInEdgeEntropy π P) :=
  (isPolymatroidRank_keepInEdgeEntropy hπ hP).mono

private lemma keepInMatrix_dom_of_dom {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P L : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    (hL : IsStochasticMatrix L) (hdom : ∀ x y, L x y = 0 → P x y = 0) (S : Finset I) :
    ∀ xS yS, keepInMatrix π L S xS yS = 0 → keepInMatrix π P S xS yS = 0 := by
  intro xS yS hLS
  rw [keepInMatrix_eq_zero_iff hπ hL] at hLS; rw [keepInMatrix_eq_zero_iff hπ hP]
  exact fun x y hx hy ↦ hdom x y (hLS x y hx hy)

/-- Partition lemma (extended-real form): for any full-support distribution $\pi$, any
row-stochastic matrices $P, L$, and any coordinate subset $S \subseteq I$,
$D_{\mathrm{KL}}^{\pi^{(S)}}(P_\pi^{(S)} \Vert L_\pi^{(S)}) \le D_{\mathrm{KL}}^\pi(P \Vert L)$
in $[0, \infty]$. -/
theorem markovKLDivENNReal_keepInMatrix_le {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P L : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    (hL : IsStochasticMatrix L) (S : Finset I) :
    markovKLDivENNReal (marginalDist π S) (keepInMatrix π P S) (keepInMatrix π L S)
        (isProbDist_marginalDist hπ.isProbDist S) (isStochasticMatrix_keepInMatrix hπ hP S)
        (isStochasticMatrix_keepInMatrix hπ hL S) ≤
      markovKLDivENNReal π P L hπ.isProbDist hP hL := by
  let _ : MeasurableSpace (CoordSpace X × CoordSpace X) := ⊤
  let _ : MeasurableSpace (SubCoordSpace X S × SubCoordSpace X S) := ⊤
  let g : (CoordSpace X × CoordSpace X) → (SubCoordSpace X S × SubCoordSpace X S) :=
    fun p ↦ (S.restrict p.1, S.restrict p.2)
  have hg : Measurable g := measurable_of_countable g
  rw [markovKLDivENNReal_def, markovKLDivENNReal_def, ← map_edgeDist_pmf hπ hP S,
    ← map_edgeDist_pmf hπ hL S, ← PMF.toMeasure_map g _ hg, ← PMF.toMeasure_map g _ hg]
  exact klDiv_map_le _ _ hg

/-- Partition lemma (real-valued form): for any full-support distribution $\pi$, row-stochastic
$P, L$ with $L$ dominating $P$ (`∀ x y, L x y = 0 → P x y = 0`), and any $S \subseteq I$,
$D_{\mathrm{KL}}^{\pi^{(S)}}(P_\pi^{(S)} \Vert L_\pi^{(S)}) \le
D_{\mathrm{KL}}^\pi(P \Vert L)$. -/
theorem markovKLDiv_keepInMatrix_le {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P L : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    (hL : IsStochasticMatrix L) (hdom : ∀ x y, L x y = 0 → P x y = 0) (S : Finset I) :
    markovKLDiv (marginalDist π S) (keepInMatrix π P S) (keepInMatrix π L S) ≤
      markovKLDiv π P L := by
  have hle := markovKLDivENNReal_keepInMatrix_le hπ hP hL S
  rw [markovKLDivENNReal_eq_ofReal_markovKLDiv (isProbDist_marginalDist hπ.isProbDist S)
        (isStochasticMatrix_keepInMatrix hπ hP S) (isStochasticMatrix_keepInMatrix hπ hL S)
        (keepInMatrix_dom_of_dom hπ hP hL hdom S),
      markovKLDivENNReal_eq_ofReal_markovKLDiv hπ.isProbDist hP hL hdom] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (markovKLDiv_nonneg hπ.isProbDist hP hL hdom)).mp hle

/-- Leave-$S$-out partition lemma (extended-real form): for any full-support distribution $\pi$,
row-stochastic matrices $P, L$, and any coordinate subset $S \subseteq I$,
$D_{\mathrm{KL}}^{\pi^{(-S)}}(P_\pi^{(-S)} \Vert L_\pi^{(-S)}) \le D_{\mathrm{KL}}^\pi(P \Vert L)$
in $[0, \infty]$. -/
theorem markovKLDivENNReal_leaveOutMatrix_le {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P L : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    (hL : IsStochasticMatrix L) (S : Finset I) :
    markovKLDivENNReal (marginalDist π (Finset.univ \ S)) (leaveOutMatrix π P S)
        (leaveOutMatrix π L S) (isProbDist_marginalDist hπ.isProbDist (Finset.univ \ S))
        (isStochasticMatrix_leaveOutMatrix hπ hP S)
        (isStochasticMatrix_leaveOutMatrix hπ hL S) ≤
      markovKLDivENNReal π P L hπ.isProbDist hP hL :=
  markovKLDivENNReal_keepInMatrix_le hπ hP hL (Finset.univ \ S)

/-- Leave-$S$-out partition lemma (real-valued form): for any full-support distribution $\pi$,
row-stochastic $P, L$ with $L$ dominating $P$, and any coordinate subset $S \subseteq I$,
$D_{\mathrm{KL}}^{\pi^{(-S)}}(P_\pi^{(-S)} \Vert L_\pi^{(-S)}) \le
D_{\mathrm{KL}}^\pi(P \Vert L)$. -/
theorem markovKLDiv_leaveOutMatrix_le {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P L : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    (hL : IsStochasticMatrix L) (hdom : ∀ x y, L x y = 0 → P x y = 0) (S : Finset I) :
    markovKLDiv (marginalDist π (Finset.univ \ S)) (leaveOutMatrix π P S) (leaveOutMatrix π L S) ≤
      markovKLDiv π P L := by
  rw [leaveOutMatrix_def, leaveOutMatrix_def]
  exact markovKLDiv_keepInMatrix_le hπ hP hL hdom (Finset.univ \ S)

end ProjectedEntropyAndPartitionLemma

end Papers.arxiv_2503_23340
