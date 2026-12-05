module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salman Habib, Remi Chou, Taejoon Kim,
   "Stabilization of Perturbed Loss Function: Differential Privacy without Gradient Noise",
   arXiv:2508.15523 (v1), https://arxiv.org/abs/2508.15523. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.LaplaceMechanism
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Core Definitions for Distributed Autoencoders and SPOF Differential Privacy (`arXiv:2508.15523v1`)

This module formalizes the foundational definitions from Sections II and III of Habib, Chou, and
Kim, *Stabilization of Perturbed Loss Function: Differential Privacy without Gradient Noise*,
`arXiv:2508.15523v1` (`main.tex:135-231`):

1. **Datasets, Hamming adjacency, $\varepsilon$-DP, and $\ell_1$-sensitivity**: normalized user
   datasets $\mathcal{D} \in [0, 1]^{m \times n}$, single-user adjacency via
   `InformationTheory.AdjacentDatasets` and `InformationTheory.HammingDistOne`, PDF-ratio and
   measure-theoretic $\varepsilon$-differential privacy
   (`InformationTheory.IsDifferentiallyPrivate`), $\ell_1$-sensitivity, and product Laplace
   mechanisms (`InformationTheory.laplacePiMeasure`).
2. **Standard and distributed autoencoders**: sigmoid activations (`Real.sigmoid`), encoder
   matrices $\mathbf{W}_j \in \mathbb{R}^{n \times l}$, shared stacked decoder
   $\hat{\mathbf{W}} \in \mathbb{R}^{(ml) \times n}$ with user sub-columns
   $\hat{\mathbf{W}}_{(:i[j])}$, hidden outputs $h_{j,r} \in (0, 1)$, decoder logits $z_{j,i}$, and
   binary cross-entropy loss $L_C = \sum_{j=1}^m \sum_{i=1}^n \sum_{k=1}^2 f_{j,i,k}(z_{j,i})$.

## Main declarations

- `Papers.arxiv_2508_15523.NormalizedUserVec`, `Papers.arxiv_2508_15523.IsNormalizedDataset`,
  `Papers.arxiv_2508_15523.HasPDFRatioDP`, `Papers.arxiv_2508_15523.l1Sensitivity`,
  `Papers.arxiv_2508_15523.laplaceVecPDF`, `Papers.arxiv_2508_15523.laplaceVecMechanism`.
- `Papers.arxiv_2508_15523.stdAutoencoderDistortion`,
  `Papers.arxiv_2508_15523.stdAutoencoderLoss`,
  `Papers.arxiv_2508_15523.daHidden`, `Papers.arxiv_2508_15523.decoderSubCol`,
  `Papers.arxiv_2508_15523.daLogit`, `Papers.arxiv_2508_15523.lossTerm₁`,
  `Papers.arxiv_2508_15523.daUserLoss`, `Papers.arxiv_2508_15523.daTotalLoss`,
  `Papers.arxiv_2508_15523.spofAlpha1`, `Papers.arxiv_2508_15523.spofAlpha2`,
  `Papers.arxiv_2508_15523.spofAlpha3`, `Papers.arxiv_2508_15523.spofSensitivityBound`,
  `Papers.arxiv_2508_15523.lossStabSensitivity`,
  `Papers.arxiv_2508_15523.noisyHiddenScale`, `Papers.arxiv_2508_15523.noisyTotalScale`,
  `Papers.arxiv_2508_15523.noisyShift`.
- `Papers.arxiv_2508_15523.daHidden_pos`, `Papers.arxiv_2508_15523.daHidden_lt_one`,
  `Papers.arxiv_2508_15523.isDifferentiallyPrivate_laplaceVecMechanism`,
  `Papers.arxiv_2508_15523.da_architecture_nonvacuous`.

## Source correspondence

- `main.tex:137-142` (neighboring datasets $[\mathcal{D} - \mathcal{D}'] = 1$):
  `hammingDiffCount`, `hammingDiffCount_eq_one_iff`.
- `main.tex:144-168` (`\label{def:DP}`, $\ell_1$-sensitivity, Laplace mechanism):
  `HasPDFRatioDP`, `l1Sensitivity`, `laplaceVecPDF`, `laplaceVecMechanism`,
  `isDifferentiallyPrivate_laplaceVecMechanism`, `hasPDFRatioDP_laplaceVecPDF`.
- `main.tex:182-202`:
  `stdAutoencoderDistortion`, `stdAutoencoderProb`, `stdAutoencoderLoss`.
- `main.tex:208-228`:
  `daHidden`, `daHidden_pos`, `daHidden_lt_one`, `decoderSubCol`, `finProdFinEquiv_val`,
  `daLogit`, `lossTerm₁`, `lossTerm₁_def`, `lossTerm₂`, `lossTerm₂_def`, `daUserLoss`,
  `daTotalLoss`.
- `main.tex:314-318, 340, 614, 778-808` (SPOF coefficients, sensitivities, noisy scales):
  `spofAlpha1`, `spofAlpha1_def`, `spofAlpha2`, `spofAlpha2_def`, `spofAlpha3`, `spofAlpha3_def`,
  `spofSensitivityBound`, `spofSensitivityBound_def`, `lossStabSensitivity`,
  `lossStabSensitivity_def`, `noisyHiddenScale`, `noisyTotalScale`, `noisyShift`.

## Formalization Notes

None in the definitions formalized here (Section II defines
$\mathcal{D} \in \mathbb{R}^{m \times n}$ while Section III imposes $0 \le x_{j,i} \le 1$ so
$\ell_1$-sensitivities are finite).
-/

public section

open InformationTheory MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators

namespace Papers.arxiv_2508_15523

/-! ### Datasets, Hamming adjacency, differential privacy, and Laplace mechanism -/

section DifferentialPrivacy

/-- A single user's normalized feature vector in $[0, 1]^n$. -/
abbrev NormalizedUserVec (n : ℕ) : Type :=
  {x : Fin n → ℝ // ∀ i : Fin n, x i ∈ Set.Icc (0 : ℝ) 1}

/-- Predicate stating that every entry of a multi-user dataset
$\mathcal{D} \in \mathbb{R}^{m \times n}$ lies in $[0, 1]$. -/
def IsNormalizedDataset {m n : ℕ} (D : Fin m → Fin n → ℝ) : Prop :=
  ∀ (j : Fin m) (i : Fin n), D j i ∈ Set.Icc (0 : ℝ) 1

/-- Unfolding formula for `IsNormalizedDataset`. -/
lemma isNormalizedDataset_def {m n : ℕ} (D : Fin m → Fin n → ℝ) :
    IsNormalizedDataset D = ∀ (j : Fin m) (i : Fin n), D j i ∈ Set.Icc (0 : ℝ) 1 := by rfl

/-- Characterization of `IsNormalizedDataset`. -/
@[simp, grind =] lemma isNormalizedDataset_iff {m n : ℕ} (D : Fin m → Fin n → ℝ) :
    IsNormalizedDataset D ↔ ∀ (j : Fin m) (i : Fin n), D j i ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

/-- Forgetful embedding from normalized user datasets `Fin m → NormalizedUserVec n` to
`Fin m → Fin n → ℝ`. -/
def normalizedToRealDataset {m n : ℕ} (D : Fin m → NormalizedUserVec n) :
    Fin m → Fin n → ℝ :=
  fun j i ↦ (D j).1 i

/-- Unfolding formula for `normalizedToRealDataset`. -/
lemma normalizedToRealDataset_def {m n : ℕ} (D : Fin m → NormalizedUserVec n) :
    normalizedToRealDataset D = fun j i ↦ (D j).1 i := by rfl

/-- Evaluation lemma for `normalizedToRealDataset`. -/
@[simp] lemma normalizedToRealDataset_apply {m n : ℕ} (D : Fin m → NormalizedUserVec n)
    (j : Fin m) (i : Fin n) : normalizedToRealDataset D j i = (D j).1 i := by rfl

/-- Every `normalizedToRealDataset` satisfies `IsNormalizedDataset`. -/
lemma isNormalizedDataset_normalizedToRealDataset {m n : ℕ} (D : Fin m → NormalizedUserVec n) :
    IsNormalizedDataset (normalizedToRealDataset D) :=
  fun j i ↦ (D j).2 i

/-- Adjacency of `D, D' : Fin m → NormalizedUserVec n` transfers to adjacency of their underlying
real matrices. -/
lemma adjacentDatasets_normalizedToRealDataset {m n : ℕ} {D D' : Fin m → NormalizedUserVec n}
    (h : AdjacentDatasets D D') :
    AdjacentDatasets (normalizedToRealDataset D) (normalizedToRealDataset D') := by
  rw [InformationTheory.adjacentDatasets_iff] at h ⊢
  rcases h with ⟨j₀, hj₀⟩
  exact ⟨j₀, fun j hj ↦ congrArg Subtype.val (hj₀ j hj)⟩

/-- Number of user rows in which two datasets $\mathcal{D}, \mathcal{D}'$ differ, corresponding to
$[\mathcal{D} - \mathcal{D}'] = \sum_{j=1}^m \mathbbm{1}(\mathbf{x}_j \neq \mathbf{x}_j')$. -/
noncomputable def hammingDiffCount {m n : ℕ} (D D' : Fin m → Fin n → ℝ) : ℕ :=
  let _ : DecidableEq (Fin n → ℝ) := Classical.decEq _
  ∑ j : Fin m, if D j ≠ D' j then 1 else 0

/-- Unfolding formula for `hammingDiffCount`. -/
lemma hammingDiffCount_def {m n : ℕ} (D D' : Fin m → Fin n → ℝ) :
    hammingDiffCount D D' =
      let _ : DecidableEq (Fin n → ℝ) := Classical.decEq _
      ∑ j : Fin m, if D j ≠ D' j then 1 else 0 := by rfl

/-- Two datasets satisfy `hammingDiffCount D D' = 1` if and only if they have Hamming distance `1`
(`InformationTheory.HammingDistOne`). -/
@[simp] lemma hammingDiffCount_eq_one_iff {m n : ℕ} (D D' : Fin m → Fin n → ℝ) :
    hammingDiffCount D D' = 1 ↔ HammingDistOne D D' := by
  classical
  rw [hammingDiffCount_def, InformationTheory.hammingDistOne_iff_hammingDist_eq_one,
    hammingDist, Finset.card_filter]
  exact Iff.of_eq (congrArg (· = 1) (Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> rfl))

/-- PDF-ratio formulation of $\varepsilon$-differential privacy for mechanisms with joint density
$p_{\mathcal{D}}(\mathbf{q})$ on $\mathbb{R}^k$ over normalized datasets
$\mathcal{D} \in [0, 1]^{m \times n}$. -/
def HasPDFRatioDP {m n k : ℕ} (p : (Fin m → Fin n → ℝ) → (Fin k → ℝ) → ℝ) (ε : ℝ) : Prop :=
  ∀ D D' : Fin m → Fin n → ℝ, IsNormalizedDataset D → IsNormalizedDataset D' →
    HammingDistOne D D' → ∀ q : Fin k → ℝ, p D q ≤ Real.exp ε * p D' q

/-- Unfolding formula for `HasPDFRatioDP`. -/
lemma hasPDFRatioDP_def {m n k : ℕ} (p : (Fin m → Fin n → ℝ) → (Fin k → ℝ) → ℝ) (ε : ℝ) :
    HasPDFRatioDP p ε = (∀ D D' : Fin m → Fin n → ℝ, IsNormalizedDataset D →
      IsNormalizedDataset D' → HammingDistOne D D' →
      ∀ q : Fin k → ℝ, p D q ≤ Real.exp ε * p D' q) := by rfl

/-- Characterization of `HasPDFRatioDP`. -/
@[simp, grind =] lemma hasPDFRatioDP_iff {m n k : ℕ}
    (p : (Fin m → Fin n → ℝ) → (Fin k → ℝ) → ℝ) (ε : ℝ) :
    HasPDFRatioDP p ε ↔ ∀ D D' : Fin m → Fin n → ℝ, IsNormalizedDataset D →
      IsNormalizedDataset D' → HammingDistOne D D' →
      ∀ q : Fin k → ℝ, p D q ≤ Real.exp ε * p D' q := Iff.rfl

/-- Division form of `HasPDFRatioDP` when the denominator PDF is positive. -/
lemma HasPDFRatioDP.div_le_exp {m n k : ℕ} {p : (Fin m → Fin n → ℝ) → (Fin k → ℝ) → ℝ} {ε : ℝ}
    (hp : HasPDFRatioDP p ε) {D D' : Fin m → Fin n → ℝ} (hD : IsNormalizedDataset D)
    (hD' : IsNormalizedDataset D') (hAdj : HammingDistOne D D') (q : Fin k → ℝ)
    (hpos : 0 < p D' q) : p D q / p D' q ≤ Real.exp ε :=
  (div_le_iff₀ hpos).mpr (hp D D' hD hD' hAdj q)

/-- $\ell_1$ sensitivity $\Delta f$ of a vector-valued query
$f : [0, 1]^{m \times n} \to \mathbb{R}^k$ over neighboring normalized datasets
(`main.tex:157-162`). -/
noncomputable def l1Sensitivity {m n k : ℕ} (f : (Fin m → Fin n → ℝ) → Fin k → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ D D' : Fin m → Fin n → ℝ, IsNormalizedDataset D ∧ IsNormalizedDataset D' ∧
    HammingDistOne D D' ∧ r = ∑ i : Fin k, |f D i - f D' i|}

/-- Unfolding formula for `l1Sensitivity`. -/
lemma l1Sensitivity_def {m n k : ℕ} (f : (Fin m → Fin n → ℝ) → Fin k → ℝ) :
    l1Sensitivity f = sSup {r : ℝ | ∃ D D' : Fin m → Fin n → ℝ, IsNormalizedDataset D ∧
      IsNormalizedDataset D' ∧ HammingDistOne D D' ∧
      r = ∑ i : Fin k, |f D i - f D' i|} := by rfl

/-- Any uniform upper bound on pairwise $\ell_1$-differences over neighboring normalized datasets
bounds `l1Sensitivity`. -/
lemma l1Sensitivity_le {m n k : ℕ} {f : (Fin m → Fin n → ℝ) → Fin k → ℝ} {B : ℝ}
    (hB : 0 ≤ B)
    (hf : ∀ D D', IsNormalizedDataset D → IsNormalizedDataset D' → HammingDistOne D D' →
      ∑ i : Fin k, |f D i - f D' i| ≤ B) :
    l1Sensitivity f ≤ B := by
  rw [l1Sensitivity_def]
  refine Real.sSup_le ?_ hB
  rintro r ⟨D, D', hD, hD', hAdj, rfl⟩
  exact hf D D' hD hD' hAdj

/-- Product Laplace PDF on $\mathbb{R}^k$ with mean $\mu$ and scale $d$ (`main.tex:166`). -/
noncomputable def laplaceVecPDF {k : ℕ} (μ : Fin k → ℝ) (d : ℝ) (q : Fin k → ℝ) : ℝ :=
  ∏ i : Fin k, TauCeti.Probability.laplacePDFReal (μ i) d (q i)

/-- Unfolding formula for `laplaceVecPDF`. -/
lemma laplaceVecPDF_def {k : ℕ} (μ : Fin k → ℝ) (d : ℝ) :
    laplaceVecPDF μ d =
      fun q ↦ ∏ i : Fin k, TauCeti.Probability.laplacePDFReal (μ i) d (q i) := by rfl

/-- Evaluation lemma for `laplaceVecPDF`. -/
@[simp] lemma laplaceVecPDF_apply {k : ℕ} (μ : Fin k → ℝ) (d : ℝ) (q : Fin k → ℝ) :
    laplaceVecPDF μ d q =
      ∏ i : Fin k, TauCeti.Probability.laplacePDFReal (μ i) d (q i) := by rfl

/-- Positivity of `laplaceVecPDF` when $d > 0$. -/
lemma laplaceVecPDF_pos {k : ℕ} (μ : Fin k → ℝ) {d : ℝ} (hd : 0 < d) (q : Fin k → ℝ) :
    0 < laplaceVecPDF μ d q :=
  Finset.prod_pos fun i _ ↦ TauCeti.Probability.laplacePDFReal_pos hd (μ i) (q i)

/-- Exact closed form of the product Laplace density ratio for common scale $d > 0$. -/
lemma laplaceVecPDF_div_eq_exp {k : ℕ} (μ₁ μ₂ : Fin k → ℝ) {d : ℝ} (hd : 0 < d)
    (q : Fin k → ℝ) :
    laplaceVecPDF μ₁ d q / laplaceVecPDF μ₂ d q =
      Real.exp (∑ i : Fin k, (|q i - μ₂ i| - |q i - μ₁ i|) / d) := by
  simp only [laplaceVecPDF_apply]
  rw [← Finset.prod_div_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [TauCeti.Probability.laplacePDFReal_of_pos hd, TauCeti.Probability.laplacePDFReal_of_pos hd]
  have hinv : (2 * d)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  rw [mul_div_mul_left _ _ hinv, ← Real.exp_sub]
  congr 1
  ring

/-- Upper bound on the product Laplace density ratio in terms of the $\ell_1$ distance
$\sum_i |\mu_{1,i} - \mu_{2,i}|$. -/
lemma laplaceVecPDF_div_le_exp {k : ℕ} (μ₁ μ₂ : Fin k → ℝ) {d : ℝ} (hd : 0 < d)
    (q : Fin k → ℝ) :
    laplaceVecPDF μ₁ d q / laplaceVecPDF μ₂ d q ≤
      Real.exp ((∑ i : Fin k, |μ₁ i - μ₂ i|) / d) := by
  rw [laplaceVecPDF_div_eq_exp μ₁ μ₂ hd q, Real.exp_le_exp, Finset.sum_div]
  refine Finset.sum_le_sum fun i _ ↦ div_le_div_of_nonneg_right ?_ hd.le
  have htri : |q i - μ₂ i| ≤ |q i - μ₁ i| + |μ₁ i - μ₂ i| := abs_sub_le (q i) (μ₁ i) (μ₂ i)
  linarith

/-- Product Laplace randomizing mechanism $\mathcal{M}(\mathcal{D}, f(\mathcal{D}), d) =
f(\mathcal{D}) + (N_1, \ldots, N_k)$ with $N_i \stackrel{\text{i.i.d.}}{\sim} \mathrm{Lap}(d)$. -/
noncomputable def laplaceVecMechanism {m n k : ℕ} (f : (Fin m → Fin n → ℝ) → Fin k → ℝ)
    (d : ℝ) (D : Fin m → NormalizedUserVec n) : Measure (Fin k → ℝ) :=
  InformationTheory.laplacePiMeasure (f (normalizedToRealDataset D)) d

/-- Unfolding formula for `laplaceVecMechanism`. -/
lemma laplaceVecMechanism_def {m n k : ℕ} (f : (Fin m → Fin n → ℝ) → Fin k → ℝ) (d : ℝ) :
    laplaceVecMechanism f d =
      fun D ↦ InformationTheory.laplacePiMeasure (f (normalizedToRealDataset D)) d := by rfl

/-- Evaluation lemma for `laplaceVecMechanism`. -/
@[simp] lemma laplaceVecMechanism_apply {m n k : ℕ} (f : (Fin m → Fin n → ℝ) → Fin k → ℝ)
    (d : ℝ) (D : Fin m → NormalizedUserVec n) :
    laplaceVecMechanism f d D =
      InformationTheory.laplacePiMeasure (f (normalizedToRealDataset D)) d := by rfl

/-- If $f$ has $\ell_1$-sensitivity bounded by $\Delta > 0$ on normalized datasets and
$\varepsilon > 0$, then `laplaceVecPDF` with scale $\Delta / \varepsilon$ satisfies
`HasPDFRatioDP`. -/
theorem hasPDFRatioDP_laplaceVecPDF {m n k : ℕ} {f : (Fin m → Fin n → ℝ) → Fin k → ℝ}
    {Δ ε : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε)
    (hf : ∀ D D', IsNormalizedDataset D → IsNormalizedDataset D' → HammingDistOne D D' →
      ∑ i : Fin k, |f D i - f D' i| ≤ Δ) :
    HasPDFRatioDP (fun D q ↦ laplaceVecPDF (f D) (Δ / ε) q) ε := by
  intro D D' hD hD' hAdj q
  have hd : 0 < Δ / ε := div_pos hΔ hε
  have hdiv := laplaceVecPDF_div_le_exp (f D) (f D') hd q
  have hexp : (∑ i : Fin k, |f D i - f D' i|) / (Δ / ε) ≤ ε := by
    rw [div_le_iff₀ hd]
    calc
      ∑ i : Fin k, |f D i - f D' i| ≤ Δ := hf D D' hD hD' hAdj
      _ = ε * (Δ / ε) := by field_simp [hε.ne']
  have hpos := laplaceVecPDF_pos (f D') hd q
  calc
    laplaceVecPDF (f D) (Δ / ε) q =
        (laplaceVecPDF (f D) (Δ / ε) q / laplaceVecPDF (f D') (Δ / ε) q) *
          laplaceVecPDF (f D') (Δ / ε) q := by field_simp [hpos.ne']
    _ ≤ Real.exp ((∑ i : Fin k, |f D i - f D' i|) / (Δ / ε)) *
          laplaceVecPDF (f D') (Δ / ε) q :=
      mul_le_mul_of_nonneg_right hdiv hpos.le
    _ ≤ Real.exp ε * laplaceVecPDF (f D') (Δ / ε) q :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp) hpos.le

/-- Measure-theoretic $\varepsilon$-differential privacy
(`InformationTheory.IsDifferentiallyPrivate`) of the product Laplace mechanism
`laplaceVecMechanism` (`main.tex:166-168`). -/
theorem isDifferentiallyPrivate_laplaceVecMechanism {m n k : ℕ}
    {f : (Fin m → Fin n → ℝ) → Fin k → ℝ} {Δ ε : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε)
    (hf : ∀ D D', IsNormalizedDataset D → IsNormalizedDataset D' → HammingDistOne D D' →
      ∑ i : Fin k, |f D i - f D' i| ≤ Δ) :
    IsDifferentiallyPrivate (laplaceVecMechanism f (Δ / ε)) ε 0 := by
  refine InformationTheory.isDifferentiallyPrivate_laplaceMechanism hΔ hε fun D D' hAdj ↦ ?_
  rcases hAdj.eq_or_hammingDistOne with hEq | hOne
  · subst hEq
    simp only [sub_self, abs_zero, Finset.sum_const_zero]
    exact hΔ.le
  · rw [InformationTheory.hammingDistOne_iff] at hOne
    refine hf (normalizedToRealDataset D) (normalizedToRealDataset D')
      (isNormalizedDataset_normalizedToRealDataset D)
      (isNormalizedDataset_normalizedToRealDataset D') ?_
    rw [InformationTheory.hammingDistOne_iff]
    rcases hOne with ⟨j₀, hj₀ne, hj₀eq⟩
    refine ⟨j₀, ?_, fun j hj ↦ congrArg Subtype.val (hj₀eq j hj)⟩
    intro hEqVal
    exact hj₀ne (Subtype.ext hEqVal)

end DifferentialPrivacy

/-! ### Standard and distributed autoencoders and binary cross-entropy loss -/

section AutoencoderLoss

/-- Squared $\ell_2$ distortion
$d(\mathbf{x}, \hat{\mathbf{x}}) = \|\mathbf{x} - \hat{\mathbf{x}}\|_2^2$ (`main.tex:189`). -/
noncomputable def stdAutoencoderDistortion {n : ℕ} (x xHat : Fin n → ℝ) : ℝ :=
  ‖WithLp.toLp 2 x - WithLp.toLp 2 xHat‖ ^ 2

/-- Unfolding formula for `stdAutoencoderDistortion` as a coordinate sum of squares. -/
lemma stdAutoencoderDistortion_eq_sum {n : ℕ} (x xHat : Fin n → ℝ) :
    stdAutoencoderDistortion x xHat = ∑ i : Fin n, (x i - xHat i) ^ 2 := by
  simp [stdAutoencoderDistortion, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]

/-- Standard autoencoder reconstruction probability
$p_i(\mathbf{x}) = \sigma(\hat{\mathbf{W}}_{(:i)}^\top \sigma(\mathbf{W}^\top \mathbf{x}))$
(`main.tex:192`). -/
noncomputable def stdAutoencoderProb {n l : ℕ} (W : Matrix (Fin n) (Fin l) ℝ)
    (W_hat : Matrix (Fin l) (Fin n) ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  Real.sigmoid ((W_hatᵀ *ᵥ fun r ↦ Real.sigmoid ((Wᵀ *ᵥ x) r)) i)

/-- Unfolding formula for `stdAutoencoderProb`. -/
lemma stdAutoencoderProb_def {n l : ℕ} (W : Matrix (Fin n) (Fin l) ℝ)
    (W_hat : Matrix (Fin l) (Fin n) ℝ) (x : Fin n → ℝ) (i : Fin n) :
    stdAutoencoderProb W W_hat x i =
      Real.sigmoid ((W_hatᵀ *ᵥ fun r ↦ Real.sigmoid ((Wᵀ *ᵥ x) r)) i) := by rfl

/-- Standard autoencoder binary cross-entropy loss (`main.tex:200-201`). -/
noncomputable def stdAutoencoderLoss {n l : ℕ} (W : Matrix (Fin n) (Fin l) ℝ)
    (W_hat : Matrix (Fin l) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  let h : Fin l → ℝ := fun r ↦ Real.sigmoid ((Wᵀ *ᵥ x) r)
  ∑ i : Fin n, (x i * Real.log (1 + Real.exp (-((W_hatᵀ *ᵥ h) i))) +
    (1 - x i) * Real.log (1 + Real.exp ((W_hatᵀ *ᵥ h) i)))

/-- Unfolding formula for `stdAutoencoderLoss`. -/
lemma stdAutoencoderLoss_def {n l : ℕ} (W : Matrix (Fin n) (Fin l) ℝ)
    (W_hat : Matrix (Fin l) (Fin n) ℝ) (x : Fin n → ℝ) :
    stdAutoencoderLoss W W_hat x =
      let h : Fin l → ℝ := fun r ↦ Real.sigmoid ((Wᵀ *ᵥ x) r)
      ∑ i : Fin n, (x i * Real.log (1 + Real.exp (-((W_hatᵀ *ᵥ h) i))) +
        (1 - x i) * Real.log (1 + Real.exp ((W_hatᵀ *ᵥ h) i))) := by rfl

/-- Hidden representation $\mathbf{h}_j = \sigma(\mathbf{W}_j^\top \mathbf{x}_j) \in \mathbb{R}^l$
of the $j$-th user's encoder in a distributed autoencoder (`main.tex:208`). -/
noncomputable def daHidden {m n l : ℕ} (W : Fin m → Matrix (Fin n) (Fin l) ℝ)
    (x : Fin m → Fin n → ℝ) (j : Fin m) (r : Fin l) : ℝ :=
  Real.sigmoid (((W j)ᵀ *ᵥ x j) r)

/-- Unfolding formula for `daHidden`. -/
lemma daHidden_def {m n l : ℕ} (W : Fin m → Matrix (Fin n) (Fin l) ℝ)
    (x : Fin m → Fin n → ℝ) (j : Fin m) (r : Fin l) :
    daHidden W x j r = Real.sigmoid (((W j)ᵀ *ᵥ x j) r) := by rfl

/-- Explicit inner-product formula for `daHidden`. -/
lemma daHidden_eq_sigmoid_sum {m n l : ℕ} (W : Fin m → Matrix (Fin n) (Fin l) ℝ)
    (x : Fin m → Fin n → ℝ) (j : Fin m) (r : Fin l) :
    daHidden W x j r = Real.sigmoid (∑ i : Fin n, W j i r * x j i) := by
  simp [daHidden_def, Matrix.mulVec, dotProduct]

/-- Every coordinate of `daHidden` is strictly positive (`0 < h_{j,r}`, `main.tex:208`). -/
lemma daHidden_pos {m n l : ℕ} (W : Fin m → Matrix (Fin n) (Fin l) ℝ)
    (x : Fin m → Fin n → ℝ) (j : Fin m) (r : Fin l) : 0 < daHidden W x j r :=
  Real.sigmoid_pos _

/-- Every coordinate of `daHidden` is strictly less than `1` (`h_{j,r} < 1`, `main.tex:208`). -/
lemma daHidden_lt_one {m n l : ℕ} (W : Fin m → Matrix (Fin n) (Fin l) ℝ)
    (x : Fin m → Fin n → ℝ) (j : Fin m) (r : Fin l) : daHidden W x j r < 1 :=
  Real.sigmoid_lt_one _

/-- The $j$-th user's sub-column $\hat{\mathbf{W}}_{(:i[j])} \in \mathbb{R}^l$ extracted from
the shared decoder weight matrix $\hat{\mathbf{W}} \in \mathbb{R}^{(ml) \times n}$ via the canonical
block index $(j, r) \mapsto r + l \cdot j$ (`main.tex:214`). -/
def decoderSubCol {m n l : ℕ} (W_hat : Matrix (Fin (m * l)) (Fin n) ℝ)
    (j : Fin m) (i : Fin n) (r : Fin l) : ℝ :=
  W_hat (finProdFinEquiv (j, r)) i

/-- Unfolding formula for `decoderSubCol`. -/
lemma decoderSubCol_def {m n l : ℕ} (W_hat : Matrix (Fin (m * l)) (Fin n) ℝ)
    (j : Fin m) (i : Fin n) (r : Fin l) :
    decoderSubCol W_hat j i r = W_hat (finProdFinEquiv (j, r)) i := by rfl

/-- Evaluation lemma for `decoderSubCol`. -/
@[simp] lemma decoderSubCol_apply {m n l : ℕ} (W_hat : Matrix (Fin (m * l)) (Fin n) ℝ)
    (j : Fin m) (i : Fin n) (r : Fin l) :
    decoderSubCol W_hat j i r = W_hat (finProdFinEquiv (j, r)) i := by rfl

/-- Block index arithmetic for `finProdFinEquiv (j, r)` (`main.tex:214`). -/
lemma finProdFinEquiv_val {m l : ℕ} (j : Fin m) (r : Fin l) :
    (finProdFinEquiv (j, r)).val = r.val + l * j.val := by
  simp [finProdFinEquiv]

/-- Decoder logit $z_{j,i} = \hat{\mathbf{W}}_{(:i[j])}^\top \mathbf{h}_j$ (`main.tex:214`). -/
noncomputable def daLogit {m n l : ℕ} (W : Fin m → Matrix (Fin n) (Fin l) ℝ)
    (W_hat : Matrix (Fin (m * l)) (Fin n) ℝ) (x : Fin m → Fin n → ℝ) (j : Fin m) (i : Fin n) :
    ℝ :=
  dotProduct (decoderSubCol W_hat j i) (daHidden W x j)

/-- Unfolding formula for `daLogit`. -/
lemma daLogit_def {m n l : ℕ} (W : Fin m → Matrix (Fin n) (Fin l) ℝ)
    (W_hat : Matrix (Fin (m * l)) (Fin n) ℝ) (x : Fin m → Fin n → ℝ) (j : Fin m) (i : Fin n) :
    daLogit W W_hat x j i = ∑ r : Fin l, decoderSubCol W_hat j i r * daHidden W x j r := by rfl

/-- First binary cross-entropy summand $f_{j,i,1}(z) = x \log(1 + e^{-z})$ (`main.tex:214`). -/
noncomputable def lossTerm₁ (x z : ℝ) : ℝ :=
  x * Real.log (1 + Real.exp (-z))

/-- Unfolding formula for `lossTerm₁`. -/
lemma lossTerm₁_def (x z : ℝ) : lossTerm₁ x z = x * Real.log (1 + Real.exp (-z)) := by rfl

/-- Evaluation lemma for `lossTerm₁`. -/
@[simp] lemma lossTerm₁_apply (x z : ℝ) : lossTerm₁ x z = x * Real.log (1 + Real.exp (-z)) := by
  rfl

/-- Second binary cross-entropy summand $f_{j,i,2}(z) = (1 - x) \log(1 + e^z)$
(`main.tex:214`). -/
noncomputable def lossTerm₂ (x z : ℝ) : ℝ :=
  (1 - x) * Real.log (1 + Real.exp z)

/-- Unfolding formula for `lossTerm₂`. -/
lemma lossTerm₂_def (x z : ℝ) : lossTerm₂ x z = (1 - x) * Real.log (1 + Real.exp z) := by rfl

/-- Evaluation lemma for `lossTerm₂`. -/
@[simp] lemma lossTerm₂_apply (x z : ℝ) :
    lossTerm₂ x z = (1 - x) * Real.log (1 + Real.exp z) := by rfl

/-- Per-user binary cross-entropy loss $L_j$ in the distributed autoencoder (`main.tex:224`). -/
noncomputable def daUserLoss {m n l : ℕ} (W : Fin m → Matrix (Fin n) (Fin l) ℝ)
    (W_hat : Matrix (Fin (m * l)) (Fin n) ℝ) (x : Fin m → Fin n → ℝ) (j : Fin m) : ℝ :=
  ∑ i : Fin n, (lossTerm₁ (x j i) (daLogit W W_hat x j i) +
    lossTerm₂ (x j i) (daLogit W W_hat x j i))

/-- Unfolding formula for `daUserLoss`. -/
lemma daUserLoss_def {m n l : ℕ} (W : Fin m → Matrix (Fin n) (Fin l) ℝ)
    (W_hat : Matrix (Fin (m * l)) (Fin n) ℝ) (x : Fin m → Fin n → ℝ) (j : Fin m) :
    daUserLoss W W_hat x j = ∑ i : Fin n, (lossTerm₁ (x j i) (daLogit W W_hat x j i) +
      lossTerm₂ (x j i) (daLogit W W_hat x j i)) := by rfl

/-- Total distributed autoencoder loss $L_C = \sum_{j=1}^m L_j$ (`main.tex:216-224`). -/
noncomputable def daTotalLoss {m n l : ℕ} (W : Fin m → Matrix (Fin n) (Fin l) ℝ)
    (W_hat : Matrix (Fin (m * l)) (Fin n) ℝ) (x : Fin m → Fin n → ℝ) : ℝ :=
  ∑ j : Fin m, daUserLoss W W_hat x j

/-- Unfolding formula for `daTotalLoss`. -/
lemma daTotalLoss_def {m n l : ℕ} (W : Fin m → Matrix (Fin n) (Fin l) ℝ)
    (W_hat : Matrix (Fin (m * l)) (Fin n) ℝ) (x : Fin m → Fin n → ℝ) :
    daTotalLoss W W_hat x = ∑ j : Fin m, daUserLoss W W_hat x j := by rfl

/-- Non-vacuity check on the WBAN benchmark dimensions (`m = 2`, `n = 14`, `l = 7`,
`main.tex:491`): there exist two neighboring normalized datasets and non-degenerate encoder/decoder
weights with distinct hidden activations and strictly positive DA loss. -/
theorem da_architecture_nonvacuous :
    ∃ (D D' : Fin 2 → Fin 14 → ℝ) (W : Fin 2 → Matrix (Fin 14) (Fin 7) ℝ)
      (W_hat : Matrix (Fin (2 * 7)) (Fin 14) ℝ),
      IsNormalizedDataset D ∧ IsNormalizedDataset D' ∧ HammingDistOne D D' ∧
      daHidden W D 0 0 ≠ daHidden W D' 0 0 ∧ 0 < daTotalLoss W W_hat D := by
  let D : Fin 2 → Fin 14 → ℝ := fun j i ↦ if j = 0 ∧ i = 0 then 0 else 1 / 2
  let D' : Fin 2 → Fin 14 → ℝ := fun _ _ ↦ 1 / 2
  let W : Fin 2 → Matrix (Fin 14) (Fin 7) ℝ := fun _ ↦ Matrix.of fun _ _ ↦ 1
  let W_hat : Matrix (Fin (2 * 7)) (Fin 14) ℝ := Matrix.of fun _ _ ↦ 1
  have hD : IsNormalizedDataset D := by
    intro j i; simp only [D]; split_ifs <;> constructor <;> norm_num
  have hD' : IsNormalizedDataset D' := by
    intro _ _; simp only [D']; constructor <;> norm_num
  have hAdj : HammingDistOne D D' := by
    rw [InformationTheory.hammingDistOne_iff]
    refine ⟨0, ?_, fun j hj ↦ ?_⟩
    · intro hEq
      have h0 := congrFun hEq 0
      simp [D, D'] at h0
    · ext i
      simp [D, D', hj]
  have hHid : daHidden W D 0 0 ≠ daHidden W D' 0 0 := by
    simp only [daHidden_eq_sigmoid_sum, W, Matrix.of_apply, one_mul, ne_eq, Real.sigmoid_inj]
    have hsumD : (∑ i : Fin 14, D 0 i) = 13 / 2 := by
      have h0 : D 0 0 = 0 := by simp [D]
      have hrest : ∀ i : Fin 14, i ≠ 0 → D 0 i = 1 / 2 := fun i hi ↦ by simp [D, hi]
      rw [Fin.sum_univ_succ]
      simp only [h0, zero_add]
      have h13 : ∑ i : Fin 13, D 0 i.succ = ∑ _ : Fin 13, (1 / 2 : ℝ) :=
        Finset.sum_congr rfl fun i _ ↦ hrest i.succ (Fin.succ_ne_zero i)
      rw [h13]
      norm_num
    have hsumD' : (∑ i : Fin 14, D' 0 i) = 7 := by
      simp [D']
      norm_num
    rw [hsumD, hsumD']
    norm_num
  have hLoss : 0 < daTotalLoss W W_hat D := by
    refine Finset.sum_pos (fun j _ ↦ Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty)
      Finset.univ_nonempty
    have hx : D j i ∈ Set.Icc (0 : ℝ) 1 := hD j i
    have h1 : 0 < Real.log (1 + Real.exp (-daLogit W W_hat D j i)) :=
      Real.log_pos (by linarith [Real.exp_pos (-daLogit W W_hat D j i)])
    have h2 : 0 < Real.log (1 + Real.exp (daLogit W W_hat D j i)) :=
      Real.log_pos (by linarith [Real.exp_pos (daLogit W W_hat D j i)])
    have hnonneg2 : 0 ≤ lossTerm₂ (D j i) (daLogit W W_hat D j i) := by
      rw [lossTerm₂_apply]
      exact mul_nonneg (sub_nonneg.mpr hx.2) h2.le
    by_cases hj : D j i = 0
    · simp only [lossTerm₁_apply, lossTerm₂_apply, hj, zero_mul, sub_zero, one_mul, zero_add]
      exact h2
    · have hpos_x : 0 < D j i := lt_of_le_of_ne hx.1 (Ne.symm hj)
      rw [lossTerm₁_apply]
      exact add_pos_of_pos_of_nonneg (mul_pos hpos_x h1) hnonneg2
  exact ⟨D, D', W, W_hat, hD, hD', hAdj, hHid, hLoss⟩

end AutoencoderLoss

/-! ### Shared SPOF coefficients, sensitivities, and noisy-input scaling factors -/

section SPOFShared

/-- Constant-order coefficient $\alpha_{j,i,1} = \log 2$ (`main.tex:318`). -/
noncomputable def spofAlpha1 : ℝ := Real.log 2

/-- Unfolding formula for `spofAlpha1`. -/
lemma spofAlpha1_def : spofAlpha1 = Real.log 2 := by rfl

/-- Linear coefficient $\alpha_{j,i,2}(x) = 0.5 - x$ (`main.tex:318`). -/
noncomputable def spofAlpha2 (x : ℝ) : ℝ := 1 / 2 - x

/-- Unfolding formula for `spofAlpha2`. -/
lemma spofAlpha2_def (x : ℝ) : spofAlpha2 x = 1 / 2 - x := by rfl

/-- Evaluation lemma for `spofAlpha2`. -/
@[simp] lemma spofAlpha2_apply (x : ℝ) : spofAlpha2 x = 1 / 2 - x := by rfl

/-- Paper's quadratic-term coefficient $\alpha_{j,i,3}(x) = 0.5 x - 0.25$ (`main.tex:318`).
Note that the true 2nd-order Taylor term carries an extra $1/2$ factor. -/
noncomputable def spofAlpha3 (x : ℝ) : ℝ := x / 2 - 1 / 4

/-- Unfolding formula for `spofAlpha3`. -/
lemma spofAlpha3_def (x : ℝ) : spofAlpha3 x = x / 2 - 1 / 4 := by rfl

/-- Evaluation lemma for `spofAlpha3`. -/
@[simp] lemma spofAlpha3_apply (x : ℝ) : spofAlpha3 x = x / 2 - 1 / 4 := by rfl

/-- Noiseless SPOF sensitivity upper bound $\bar{\Delta}_{\mathrm{SPOF}} = \frac{3n}{2}$
(`main.tex:614`). -/
noncomputable def spofSensitivityBound (n : ℕ) : ℝ := 3 * (n : ℝ) / 2

/-- Unfolding formula for `spofSensitivityBound`. -/
lemma spofSensitivityBound_def (n : ℕ) : spofSensitivityBound n = 3 * (n : ℝ) / 2 := by rfl

/-- Evaluation lemma for `spofSensitivityBound`. -/
@[simp] lemma spofSensitivityBound_apply (n : ℕ) :
    spofSensitivityBound n = 3 * (n : ℝ) / 2 := by rfl

/-- Positivity of `spofSensitivityBound` for $n \ge 1$. -/
lemma spofSensitivityBound_pos {n : ℕ} (hn : 0 < n) : 0 < spofSensitivityBound n := by
  rw [spofSensitivityBound_apply]
  positivity

/-- Loss-stabilized SPOF sensitivity
$\hat{\Delta}_{\mathrm{SPOF}}(n, c) = \bar{\Delta}_{\mathrm{SPOF}}(n) + n c (c/2 + 2)$
(`main.tex:340`). -/
noncomputable def lossStabSensitivity (n : ℕ) (c : ℝ) : ℝ :=
  spofSensitivityBound n + (n : ℝ) * c * (c / 2 + 2)

/-- Unfolding formula for `lossStabSensitivity`. -/
lemma lossStabSensitivity_def (n : ℕ) (c : ℝ) :
    lossStabSensitivity n c = spofSensitivityBound n + (n : ℝ) * c * (c / 2 + 2) := by rfl

/-- Evaluation lemma for `lossStabSensitivity`. -/
@[simp] lemma lossStabSensitivity_apply (n : ℕ) (c : ℝ) :
    lossStabSensitivity n c = spofSensitivityBound n + (n : ℝ) * c * (c / 2 + 2) := by rfl

/-- Noisy hidden activation scaling factor
$b_{j,r} = \frac{e^{d}}{1 + (e^{d} - 1) h}$ (`main.tex:778`). -/
noncomputable def noisyHiddenScale (h d : ℝ) : ℝ :=
  Real.exp d / (1 + (Real.exp d - 1) * h)

/-- Unfolding formula for `noisyHiddenScale`. -/
lemma noisyHiddenScale_def (h d : ℝ) :
    noisyHiddenScale h d = Real.exp d / (1 + (Real.exp d - 1) * h) := by rfl

/-- Evaluation lemma for `noisyHiddenScale`. -/
@[simp] lemma noisyHiddenScale_apply (h d : ℝ) :
    noisyHiddenScale h d = Real.exp d / (1 + (Real.exp d - 1) * h) := by rfl

/-- Positivity of `noisyHiddenScale` for $h \in [0, 1]$. -/
lemma noisyHiddenScale_pos {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (d : ℝ) :
    0 < noisyHiddenScale h d := by
  rw [noisyHiddenScale_apply]
  refine div_pos (Real.exp_pos d) ?_
  have hden : 1 + (Real.exp d - 1) * h = (1 - h) + h * Real.exp d := by ring
  rw [hden]
  have h1 : 0 ≤ 1 - h := sub_nonneg.mpr hh1
  have h2 : 0 ≤ h * Real.exp d := mul_nonneg hh0 (Real.exp_pos d).le
  by_cases hh : h = 0
  · subst hh; norm_num
  · have hhpos : 0 < h := lt_of_le_of_ne hh0 (Ne.symm hh)
    linarith [mul_pos hhpos (Real.exp_pos d)]

/-- Total noisy scaling factor $b_j = \sum_{r=1}^l b_{j,r}$ (`main.tex:799`). -/
noncomputable def noisyTotalScale {n l : ℕ} (W_j : Matrix (Fin n) (Fin l) ℝ)
    (h_j : Fin l → ℝ) (noise : Fin n → ℝ) : ℝ :=
  ∑ r : Fin l, noisyHiddenScale (h_j r) ((W_jᵀ *ᵥ noise) r)

/-- Unfolding formula for `noisyTotalScale`. -/
lemma noisyTotalScale_def {n l : ℕ} (W_j : Matrix (Fin n) (Fin l) ℝ)
    (h_j : Fin l → ℝ) (noise : Fin n → ℝ) :
    noisyTotalScale W_j h_j noise =
      ∑ r : Fin l, noisyHiddenScale (h_j r) ((W_jᵀ *ᵥ noise) r) := by rfl

/-- Positivity of `noisyTotalScale` when $l \ge 1$ and $h_{j,r} \in [0, 1]$. -/
lemma noisyTotalScale_pos {n l : ℕ} [NeZero l] (W_j : Matrix (Fin n) (Fin l) ℝ)
    {h_j : Fin l → ℝ} (hh : ∀ r, h_j r ∈ Set.Icc (0 : ℝ) 1) (noise : Fin n → ℝ) :
    0 < noisyTotalScale W_j h_j noise := by
  rw [noisyTotalScale_def]
  exact Finset.sum_pos (fun r _ ↦ noisyHiddenScale_pos (hh r).1 (hh r).2 _) Finset.univ_nonempty

/-- Noisy logit shift $t_{j,i} = \sum_{r=1}^l (b_j - b_{j,r}) \hat{W}_{(:i[j]), r} h_{j,r}$
(`main.tex:807`). -/
noncomputable def noisyShift {n l : ℕ} (W_j : Matrix (Fin n) (Fin l) ℝ)
    (w_hat_col : Fin l → ℝ) (h_j : Fin l → ℝ) (noise : Fin n → ℝ) : ℝ :=
  let bj := noisyTotalScale W_j h_j noise
  ∑ r : Fin l, (bj - noisyHiddenScale (h_j r) ((W_jᵀ *ᵥ noise) r)) * w_hat_col r * h_j r

/-- Unfolding formula for `noisyShift`. -/
lemma noisyShift_def {n l : ℕ} (W_j : Matrix (Fin n) (Fin l) ℝ)
    (w_hat_col : Fin l → ℝ) (h_j : Fin l → ℝ) (noise : Fin n → ℝ) :
    noisyShift W_j w_hat_col h_j noise =
      let bj := noisyTotalScale W_j h_j noise
      ∑ r : Fin l, (bj - noisyHiddenScale (h_j r) ((W_jᵀ *ᵥ noise) r)) *
        w_hat_col r * h_j r := by rfl

end SPOFShared

end Papers.arxiv_2508_15523
