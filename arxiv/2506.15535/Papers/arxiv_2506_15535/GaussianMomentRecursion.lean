module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandru Meterez, Depen Morwani,
   Costin-Andrei Oncescu, Jingfeng Wu, Cengiz Pehlevan, Sham Kakade, "A Simplified Analysis of
   SGD for Linear Regression with Weight Averaging", arXiv:2506.15535 (v1),
   https://arxiv.org/abs/2506.15535. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.Isserlis
public import PaperLib.Probability.Moments.SecondMomentMatrix
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2506_15535.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gaussian Fourth Moments and Single-Sample SGD Covariance Recursions

Formalizes Section 2 and Appendix A of
Meterez et al. (`arXiv:2506.15535v1`), establishing Isserlis' fourth-moment matrix identity,
the second-moment matrix recursion for single-sample constant-stepsize SGD, its rotation into
the covariance eigenbasis, and the resulting diagonal vector recurrence.

## Main declarations

- **Gaussian fourth-moment identities**:
  `integral_prod_four_multivariateGaussian_zero`,
  `integral_quadForm_mul_mul_multivariateGaussian_zero`.
- **Single-step & multi-step SGD covariance & diagonal recursions**:
  `sgdStep1`, `sgdStep1_def`, `sgdErrorStep1`, `sgdErrorStep1_def`, `continuous_sgdErrorStep1`,
  `sgdStep1_sub_wStar`, `memLp_sgdErrorStep1_of_indep`, `secondMomentMatrix_sgdErrorStep1_of_indep`,
  `rotatedCov_sgdErrorStep1`, `diagVec_rotatedCov_sgdErrorStep1`, `sgdIterate1`,
  `sgdIterate1_zero`, `sgdIterate1_succ`, `sgdErrorIterate1`, `sgdErrorIterate1_zero`,
  `sgdErrorIterate1_succ`, `sgdIterate1_sub_wStar`, `memLp_sgdErrorIterate1`,
  `diagVec_rotatedCov_sgdIterate1_eq`, `diagVec_rotatedCov_sgdIterate1_eq_bias_add_variance`.

## Source correspondence

- `arxiv.tex` (`arXiv:2506.15535v1`), Section 2, Lemma 1 (`\label{lem:4th_moment}`, proved in
  Appendix A
  `\label{app:proofs}`), and Equation 1.

## Formalization notes

- Equation (1) and Lemma 1 hold exactly as stated; see `VarianceBounds.lean` and `README.md` for
  the Section 3.4 small-eigenvalue tail exponent note.
-/

@[expose] public section

open Filter Finset MeasureTheory Matrix ProbabilityTheory WithLp
open scoped BigOperators ENNReal InnerProductSpace MatrixOrder NNReal

namespace Papers.arxiv_2506_15535

private lemma integrable_sum_of_integrable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsum : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; rw [Finset.sum_insert ha]
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_of_integrable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    (∫ ω, ∑ i ∈ s, f i ω ∂P) = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsum : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; rw [Finset.sum_insert ha]
    rw [hsum, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_of_integrable s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-! ### 1. Gaussian Fourth-Moment Identity (Isserlis / Wick Reduction) -/

section GaussianFourthMoment

private def pairing4_01 : Finpartition (Finset.univ : Finset (Fin 4)) where
  parts := {{0, 1}, {2, 3}}
  supIndep := by
    rw [Finset.supIndep_iff_disjoint_erase]
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> decide
  sup_parts := by decide
  bot_notMem := by decide

private def pairing4_02 : Finpartition (Finset.univ : Finset (Fin 4)) where
  parts := {{0, 2}, {1, 3}}
  supIndep := by
    rw [Finset.supIndep_iff_disjoint_erase]
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> decide
  sup_parts := by decide
  bot_notMem := by decide

private def pairing4_03 : Finpartition (Finset.univ : Finset (Fin 4)) where
  parts := {{0, 3}, {1, 2}}
  supIndep := by
    rw [Finset.supIndep_iff_disjoint_erase]
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> decide
  sup_parts := by decide
  bot_notMem := by decide

private lemma finset_fin4_pair_cases (B : Finset (Fin 4)) (h0 : 0 ∈ B) (hcard : #B = 2) :
    B = {0, 1} ∨ B = {0, 2} ∨ B = {0, 3} := by
  revert B; decide

private lemma filter_isPairing_fin4 :
    (Finset.univ.filter fun P : Finpartition (Finset.univ : Finset (Fin 4)) ↦ P.IsPairing) =
      {pairing4_01, pairing4_02, pairing4_03} := by
  ext P
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hP
    rw [Finpartition.isPairing_iff] at hP
    obtain ⟨B₀, hB₀, h0B₀⟩ := P.exists_mem (Finset.mem_univ (0 : Fin 4))
    have hcardB₀ : #B₀ = 2 := hP B₀ hB₀
    have hB₀_cases : B₀ = {0, 1} ∨ B₀ = {0, 2} ∨ B₀ = {0, 3} :=
      finset_fin4_pair_cases B₀ h0B₀ hcardB₀
    have hparts_eq (y : Fin 4) (hy0 : (0 : Fin 4) ≠ y) (hB₀_eq : B₀ = {0, y}) :
        P.parts = {B₀, Finset.univ \ B₀} := by
      ext C
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hC
        by_cases hCB : C = B₀
        · exact Or.inl hCB
        · right
          have hdisj : Disjoint C B₀ := P.disjoint hC hB₀ hCB
          have hcardC : #C = 2 := hP C hC
          have hsubC : C ⊆ Finset.univ \ B₀ := Finset.subset_sdiff.mpr ⟨Finset.subset_univ C, hdisj⟩
          have hcard_sdiff : #(Finset.univ \ B₀) = 2 := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ B₀),
              Finset.card_univ, Fintype.card_fin, hcardB₀]
          exact Finset.eq_of_subset_of_card_le hsubC (by omega)
      · rintro (rfl | rfl)
        · exact hB₀
        · have hne_sdiff : (Finset.univ \ B₀).Nonempty := by
            rw [← Finset.card_pos, Finset.card_sdiff,
              Finset.inter_eq_left.mpr (Finset.subset_univ B₀), Finset.card_univ,
              Fintype.card_fin, hcardB₀]
            omega
          obtain ⟨z, hz⟩ := hne_sdiff
          obtain ⟨C, hC, hzC⟩ := P.exists_mem (Finset.mem_univ z)
          have hCB : C ≠ B₀ := fun h ↦ (Finset.mem_sdiff.mp hz).2 (h ▸ hzC)
          have hdisj : Disjoint C B₀ := P.disjoint hC hB₀ hCB
          have hsubC : C ⊆ Finset.univ \ B₀ := Finset.subset_sdiff.mpr ⟨Finset.subset_univ C, hdisj⟩
          have hcard_sdiff : #(Finset.univ \ B₀) = 2 := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ B₀),
              Finset.card_univ, Fintype.card_fin, hcardB₀]
          have hC_eq : C = Finset.univ \ B₀ :=
            Finset.eq_of_subset_of_card_le hsubC (by rw [hP C hC]; omega)
          rwa [← hC_eq]
    rcases hB₀_cases with h1 | h2 | h3
    · left; ext C; rw [hparts_eq 1 (by decide) h1, h1]
      have hs : (Finset.univ \ ({0, 1} : Finset (Fin 4))) = {2, 3} := by decide
      rw [hs]; rfl
    · right; left; ext C; rw [hparts_eq 2 (by decide) h2, h2]
      have hs : (Finset.univ \ ({0, 2} : Finset (Fin 4))) = {1, 3} := by decide
      rw [hs]; rfl
    · right; right; ext C; rw [hparts_eq 3 (by decide) h3, h3]
      have hs : (Finset.univ \ ({0, 3} : Finset (Fin 4))) = {1, 2} := by decide
      rw [hs]; rfl
  · rintro (rfl | rfl | rfl) <;>
    · rw [Finpartition.isPairing_iff]
      intro B hB
      simp only [pairing4_01, pairing4_02, pairing4_03, Finset.mem_insert,
        Finset.mem_singleton] at hB
      rcases hB with rfl | rfl <;> decide

/-- Explicit four-factor Isserlis / Wick formula for centered multivariate Gaussian vectors:
$\mathbb{E}[x_{i_0} x_{i_1} x_{i_2} x_{i_3}] =
H_{i_0 i_1} H_{i_2 i_3} + H_{i_0 i_2} H_{i_1 i_3} + H_{i_0 i_3} H_{i_1 i_2}$. -/
theorem integral_prod_four_multivariateGaussian_zero {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosSemidef) (i₀ i₁ i₂ i₃ : Fin d) :
    ∫ x : EuclideanSpace ℝ (Fin d),
        x i₀ * x i₁ * x i₂ * x i₃ ∂(multivariateGaussian 0 H) =
      H i₀ i₁ * H i₂ i₃ + H i₀ i₂ * H i₁ i₃ + H i₀ i₃ * H i₁ i₂ := by
  let idx : Fin 4 → Fin d := ![i₀, i₁, i₂, i₃]
  let H4 : Matrix (Fin 4) (Fin 4) ℝ := fun u v ↦ H (idx u) (idx v)
  have hprod : (fun x : EuclideanSpace ℝ (Fin d) ↦ x i₀ * x i₁ * x i₂ * x i₃) =
      fun x ↦ ∏ u ∈ (Finset.univ : Finset (Fin 4)), x (idx u) := by
    ext x
    simp [Fin.prod_univ_four, idx, mul_assoc]
  have hsym : ∀ u v : Fin 4, H4 u v = H4 v u := fun u v ↦
    hH.isHermitian.apply (idx v) (idx u)
  rw [hprod, integral_prod_eval_multivariateGaussian_zero hH Finset.univ idx, filter_isPairing_fin4]
  have h12 : pairing4_01 ≠ pairing4_02 := by
    intro h; have := congrArg Finpartition.parts h; revert this; decide
  have h13 : pairing4_01 ≠ pairing4_03 := by
    intro h; have := congrArg Finpartition.parts h; revert this; decide
  have h23 : pairing4_02 ≠ pairing4_03 := by
    intro h; have := congrArg Finpartition.parts h; revert this; decide
  rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
    Finset.sum_singleton]
  have hp1 : (∏ B ∈ pairing4_01.parts, pairBlockWeight H4 B) = H i₀ i₁ * H i₂ i₃ := by
    change ∏ B ∈ ({{0, 1}, {2, 3}} : Finset (Finset (Fin 4))), pairBlockWeight H4 B = _
    rw [Finset.prod_pair (by decide), pairBlockWeight_pair (by decide) (hsym 0 1),
      pairBlockWeight_pair (by decide) (hsym 2 3)]
    simp [H4, idx]
  have hp2 : (∏ B ∈ pairing4_02.parts, pairBlockWeight H4 B) = H i₀ i₂ * H i₁ i₃ := by
    change ∏ B ∈ ({{0, 2}, {1, 3}} : Finset (Finset (Fin 4))), pairBlockWeight H4 B = _
    rw [Finset.prod_pair (by decide), pairBlockWeight_pair (by decide) (hsym 0 2),
      pairBlockWeight_pair (by decide) (hsym 1 3)]
    simp [H4, idx]
  have hp3 : (∏ B ∈ pairing4_03.parts, pairBlockWeight H4 B) = H i₀ i₃ * H i₁ i₂ := by
    change ∏ B ∈ ({{0, 3}, {1, 2}} : Finset (Finset (Fin 4))), pairBlockWeight H4 B = _
    rw [Finset.prod_pair (by decide), pairBlockWeight_pair (by decide) (hsym 0 3),
      pairBlockWeight_pair (by decide) (hsym 1 2)]
    simp [H4, idx]
  exact calc
    (∏ B ∈ pairing4_01.parts, pairBlockWeight H4 B) +
        ((∏ B ∈ pairing4_02.parts, pairBlockWeight H4 B) +
          ∏ B ∈ pairing4_03.parts, pairBlockWeight H4 B) =
      H i₀ i₁ * H i₂ i₃ + (H i₀ i₂ * H i₁ i₃ + H i₀ i₃ * H i₁ i₂) := by rw [hp1, hp2, hp3]
    _ = H i₀ i₁ * H i₂ i₃ + H i₀ i₂ * H i₁ i₃ + H i₀ i₃ * H i₁ i₂ := by ring

/-- **Gaussian Fourth-Moment Matrix Identity** (`arxiv.tex`, Lemma 1 `\label{lem:4th_moment}`):
for $\mathbf{x} \sim \mathcal{N}(0, \mathbf{H})$ ($\mathbf{H} \succeq 0$) and any symmetric matrix
$\mathbf{S}$,
$\mathbb{E}_{\mathbf{x}}[(\mathbf{x}^\top \mathbf{S} \mathbf{x})\mathbf{x}\mathbf{x}^\top]
= 2 \mathbf{H}\mathbf{S}\mathbf{H} + \mathrm{tr}(\mathbf{H}\mathbf{S})\mathbf{H}$. -/
theorem integral_quadForm_mul_mul_multivariateGaussian_zero {d : ℕ}
    {H S : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef) (hS : S.IsSymm) (i j : Fin d) :
    ∫ x : EuclideanSpace ℝ (Fin d),
        (x.ofLp ⬝ᵥ (S *ᵥ x.ofLp)) * (x i * x j) ∂(multivariateGaussian 0 H) =
      (2 • (H * S * H) + (H * S).trace • H) i j := by
  have hint (k l : Fin d) :
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ S k l * (x k * x l * x i * x j))
        (multivariateGaussian 0 H) := by
    have h4 := integrable_prod_eval_multivariateGaussian_zero H (Finset.univ : Finset (Fin 4))
      ![k, l, i, j]
    have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ x k * x l * x i * x j) =
        fun x ↦ ∏ u ∈ (Finset.univ : Finset (Fin 4)), x (![k, l, i, j] u) := by
      ext x; simp [Fin.prod_univ_four, mul_assoc]
    rw [← heq] at h4
    exact h4.const_mul (S k l)
  have hexpand :
      (fun x : EuclideanSpace ℝ (Fin d) ↦ (x.ofLp ⬝ᵥ (S *ᵥ x.ofLp)) * (x i * x j)) =
        fun x ↦ ∑ k : Fin d, ∑ l : Fin d, S k l * (x k * x l * x i * x j) := by
    ext x
    simp only [dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  rw [hexpand, integral_sum_of_integrable Finset.univ fun k _ ↦
    integrable_sum_of_integrable Finset.univ fun l _ ↦ hint k l]
  simp_rw [integral_sum_of_integrable Finset.univ fun l _ ↦ hint _ l, integral_const_mul,
    integral_prod_four_multivariateGaussian_zero hH]
  have hH_symm : ∀ a b : Fin d, H a b = H b a := fun a b ↦ hH.isHermitian.apply b a
  have hS_symm : ∀ a b : Fin d, S a b = S b a := fun a b ↦ hS.apply b a
  have hsum :
      (∑ k : Fin d, ∑ l : Fin d, S k l * (H k l * H i j + H k i * H l j + H k j * H l i)) =
        (∑ k : Fin d, ∑ l : Fin d, H l k * S k l) * H i j +
          (∑ k : Fin d, ∑ l : Fin d, H i k * S k l * H l j) +
          (∑ k : Fin d, ∑ l : Fin d, H i l * S l k * H k j) := by
    have h1 : ∀ k l : Fin d,
        S k l * (H k l * H i j + H k i * H l j + H k j * H l i) =
          (H l k * S k l) * H i j + (H i k * S k l * H l j) + (H i l * S l k * H k j) := by
      intro k l
      rw [hH_symm k l, hH_symm k i, hH_symm k j, hH_symm l i, hS_symm k l]
      ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [hsum]
  have hterm1 : (∑ k : Fin d, ∑ l : Fin d, H l k * S k l) = (H * S).trace := by
    rw [Finset.sum_comm]
    simp [Matrix.trace, Matrix.mul_apply]
  have hterm2 : (∑ k : Fin d, ∑ l : Fin d, H i k * S k l * H l j) = (H * S * H) i j := by
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hterm3 : (∑ k : Fin d, ∑ l : Fin d, H i l * S l k * H k j) = (H * S * H) i j := by
    rw [Finset.sum_comm]
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hterm1, hterm2, hterm3]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

end GaussianFourthMoment

/-! ### 2. Single-Step and Multi-Step SGD Covariance Recursions -/

section SingleStepRecursion

private lemma integral_coord_mul_multivariateGaussian_zero {d : ℕ}
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef) (i j : Fin d) :
    ∫ x : EuclideanSpace ℝ (Fin d), x i * x j ∂(multivariateGaussian 0 H) = H i j := by
  have hmean (k : Fin d) :
      ∫ x : EuclideanSpace ℝ (Fin d), x k ∂(multivariateGaussian 0 H) = 0 := by
    have hproj := (EuclideanSpace.proj (𝕜 := ℝ) k).integral_comp_comm
      (IsGaussian.integrable_id (μ := multivariateGaussian 0 H))
    simpa [integral_id_multivariateGaussian] using hproj
  have hcov := covariance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin d))) hH i j
  rw [covariance, hmean i, hmean j] at hcov
  simpa using hcov

/-- Single-sample SGD weight update
$\mathbf{w}_{t+1} = \mathbf{w}_t - \eta (\langle \mathbf{w}_t, \mathbf{x}_t \rangle -
(\langle \mathbf{w}^\star, \mathbf{x}_t \rangle + \varepsilon_t)) \mathbf{x}_t$. -/
noncomputable def sgdStep1 {d : ℕ} (wStar : EuclideanSpace ℝ (Fin d)) (η : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (eps : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  w - (η * (⟪w, x⟫_ℝ - (⟪wStar, x⟫_ℝ + eps))) • x

theorem sgdStep1_def {d : ℕ} (wStar : EuclideanSpace ℝ (Fin d)) (η : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (eps : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    sgdStep1 wStar η x eps w = w - (η * (⟪w, x⟫_ℝ - (⟪wStar, x⟫_ℝ + eps))) • x := rfl

/-- Single-sample SGD error update
$\mathbf{e}_{t+1} = (\mathbf{I} - \eta \mathbf{x}_t \mathbf{x}_t^\top)\mathbf{e}_t +
\eta \varepsilon_t \mathbf{x}_t$. -/
noncomputable def sgdErrorStep1 {d : ℕ} (η : ℝ) (x : EuclideanSpace ℝ (Fin d)) (eps : ℝ)
    (e : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  e - (η * (e.ofLp ⬝ᵥ x.ofLp)) • x + (η * eps) • x

theorem sgdErrorStep1_def {d : ℕ} (η : ℝ) (x : EuclideanSpace ℝ (Fin d)) (eps : ℝ)
    (e : EuclideanSpace ℝ (Fin d)) :
    sgdErrorStep1 η x eps e = e - (η * (e.ofLp ⬝ᵥ x.ofLp)) • x + (η * eps) • x := rfl

theorem continuous_sgdErrorStep1 {d : ℕ} (η : ℝ) :
    Continuous (fun p : (EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) ↦
      sgdErrorStep1 η p.1.1 p.1.2 p.2) := by
  simp_rw [sgdErrorStep1_def]
  fun_prop

theorem sgdStep1_sub_wStar {d : ℕ} (wStar : EuclideanSpace ℝ (Fin d)) (η : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (eps : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    sgdStep1 wStar η x eps w - wStar = sgdErrorStep1 η x eps (w - wStar) := by
  rw [sgdStep1_def, sgdErrorStep1_def]
  have hinner : ⟪w, x⟫_ℝ - (⟪wStar, x⟫_ℝ + eps) = ((w - wStar).ofLp ⬝ᵥ x.ofLp) - eps := by
    have h1 : ⟪w, x⟫_ℝ - ⟪wStar, x⟫_ℝ = ⟪w - wStar, x⟫_ℝ := (inner_sub_left w wStar x).symm
    have h2 : ⟪w - wStar, x⟫_ℝ = (w - wStar).ofLp ⬝ᵥ x.ofLp := by
      simp [PiLp.inner_apply, RCLike.inner_apply, dotProduct, mul_comm]
    linarith
  rw [hinner]
  ext j
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma integrable_X_prod4 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} {σSq : ℝ}
    {X : Ω → EuclideanSpace ℝ (Fin d)} {Eps : Ω → ℝ}
    (hLaw : HasLaw (fun ω ↦ (X ω, Eps ω))
      ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H).prod
        (gaussianReal 0 (Real.toNNReal σSq))) P)
    (i₀ i₁ i₂ i₃ : Fin d) :
    Integrable (fun ω ↦ X ω i₀ * X ω i₁ * (X ω i₂ * X ω i₃)) P := by
  have h4 := integrable_prod_eval_multivariateGaussian_zero H
    (Finset.univ : Finset (Fin 4)) ![i₀, i₁, i₂, i₃]
  have hprod : (fun x : EuclideanSpace ℝ (Fin d) ↦ x i₀ * x i₁ * (x i₂ * x i₃)) =
      fun x ↦ ∏ u ∈ (Finset.univ : Finset (Fin 4)), x (![i₀, i₁, i₂, i₃] u) := by
    ext x; simp [Fin.prod_univ_four, mul_assoc]
  rw [← hprod] at h4
  have hcomp : (fun ω ↦ X ω i₀ * X ω i₁ * (X ω i₂ * X ω i₃)) =
      (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ z.1 i₀ * z.1 i₁ * (z.1 i₂ * z.1 i₃)) ∘
        (fun ω ↦ (X ω, Eps ω)) := rfl
  rw [hcomp]
  exact hLaw.integrable_comp (h4.comp_fst (ν := gaussianReal 0 (Real.toNNReal σSq)))

private lemma integrable_X_prod2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} {σSq : ℝ}
    {X : Ω → EuclideanSpace ℝ (Fin d)} {Eps : Ω → ℝ}
    (hLaw : HasLaw (fun ω ↦ (X ω, Eps ω))
      ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H).prod
        (gaussianReal 0 (Real.toNNReal σSq))) P)
    (i₀ i₁ : Fin d) :
    Integrable (fun ω ↦ X ω i₀ * X ω i₁) P := by
  have h2 := integrable_prod_eval_multivariateGaussian_zero H
    (Finset.univ : Finset (Fin 2)) ![i₀, i₁]
  have hprod : (fun x : EuclideanSpace ℝ (Fin d) ↦ x i₀ * x i₁) =
      fun x ↦ ∏ u ∈ (Finset.univ : Finset (Fin 2)), x (![i₀, i₁] u) := by
    ext x; simp [Fin.prod_univ_two]
  rw [← hprod] at h2
  have hcomp : (fun ω ↦ X ω i₀ * X ω i₁) =
      (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ z.1 i₀ * z.1 i₁) ∘
        (fun ω ↦ (X ω, Eps ω)) := rfl
  rw [hcomp]
  exact hLaw.integrable_comp (h2.comp_fst (ν := gaussianReal 0 (Real.toNNReal σSq)))

private lemma integrable_Eps_X_prod {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} {σSq : ℝ}
    {X : Ω → EuclideanSpace ℝ (Fin d)} {Eps : Ω → ℝ}
    (hLaw : HasLaw (fun ω ↦ (X ω, Eps ω))
      ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H).prod
        (gaussianReal 0 (Real.toNNReal σSq))) P)
    (i₀ : Fin d) :
    Integrable (fun ω ↦ Eps ω * X ω i₀) P := by
  have hX := IsGaussian.integrable_dual (multivariateGaussian 0 H)
    (EuclideanSpace.proj (𝕜 := ℝ) i₀)
  have hEps := (memLp_id_gaussianReal 2 (μ := 0) (v := Real.toNNReal σSq)).integrable one_le_two
  have hprod := hX.mul_prod hEps
  have hcomp : (fun ω ↦ Eps ω * X ω i₀) =
      (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ z.1 i₀ * z.2) ∘ (fun ω ↦ (X ω, Eps ω)) := by
    ext ω; simp [mul_comm]
  rw [hcomp]
  exact hLaw.integrable_comp hprod

private lemma integrable_Eps_X_prod3 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} {σSq : ℝ}
    {X : Ω → EuclideanSpace ℝ (Fin d)} {Eps : Ω → ℝ}
    (hLaw : HasLaw (fun ω ↦ (X ω, Eps ω))
      ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H).prod
        (gaussianReal 0 (Real.toNNReal σSq))) P)
    (i₀ i₁ i₂ : Fin d) :
    Integrable (fun ω ↦ Eps ω * (X ω i₀ * X ω i₁ * X ω i₂)) P := by
  have hX3 := integrable_prod_eval_multivariateGaussian_zero H
    (Finset.univ : Finset (Fin 3)) ![i₀, i₁, i₂]
  have hEps := (memLp_id_gaussianReal 2 (μ := 0) (v := Real.toNNReal σSq)).integrable one_le_two
  have hprod := hX3.mul_prod hEps
  have hcomp : (fun ω ↦ Eps ω * (X ω i₀ * X ω i₁ * X ω i₂)) =
      (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
        (∏ u ∈ (Finset.univ : Finset (Fin 3)), z.1 (![i₀, i₁, i₂] u)) * z.2) ∘
        (fun ω ↦ (X ω, Eps ω)) := by
    ext ω; simp [Fin.prod_univ_three]; ring
  rw [hcomp]
  exact hLaw.integrable_comp hprod

private lemma integrable_Eps2_X_prod2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} {σSq : ℝ}
    {X : Ω → EuclideanSpace ℝ (Fin d)} {Eps : Ω → ℝ}
    (hLaw : HasLaw (fun ω ↦ (X ω, Eps ω))
      ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H).prod
        (gaussianReal 0 (Real.toNNReal σSq))) P)
    (i₀ i₁ : Fin d) :
    Integrable (fun ω ↦ (Eps ω) ^ 2 * (X ω i₀ * X ω i₁)) P := by
  have hX2 := integrable_prod_eval_multivariateGaussian_zero H
    (Finset.univ : Finset (Fin 2)) ![i₀, i₁]
  have hEps2 : Integrable (fun e : ℝ ↦ e ^ 2) (gaussianReal 0 (Real.toNNReal σSq)) :=
    (memLp_id_gaussianReal 2 (μ := 0) (v := Real.toNNReal σSq)).integrable_sq
  have hprod := hX2.mul_prod hEps2
  have hcomp : (fun ω ↦ (Eps ω) ^ 2 * (X ω i₀ * X ω i₁)) =
      (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
        (∏ u ∈ (Finset.univ : Finset (Fin 2)), z.1 (![i₀, i₁] u)) * z.2 ^ 2) ∘
        (fun ω ↦ (X ω, Eps ω)) := by
    ext ω; simp [Fin.prod_univ_two]; ring
  rw [hcomp]
  exact hLaw.integrable_comp hprod

private lemma finset_sq_sum_le_card_mul_sum_sq {d : ℕ} (f : Fin d → ℝ) :
    (∑ k : Fin d, f k) ^ 2 ≤ (d : ℝ) * ∑ k : Fin d, (f k) ^ 2 := by
  have h1 : (∑ k : Fin d, f k) ^ 2 = ∑ k : Fin d, ∑ l : Fin d, f k * f l := by
    rw [sq, Finset.sum_mul_sum]
  have h2 : (∑ k : Fin d, ∑ l : Fin d, f k * f l) ≤
      ∑ k : Fin d, ∑ l : Fin d, ((f k) ^ 2 + (f l) ^ 2) / 2 := by
    refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ ?_
    nlinarith [sq_nonneg (f k - f l)]
  have h3 : (∑ k : Fin d, ∑ l : Fin d, ((f k) ^ 2 + (f l) ^ 2) / 2) =
      (d : ℝ) * ∑ k : Fin d, (f k) ^ 2 := by
    simp_rw [add_div, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun k l ↦ (f l) ^ 2 / 2)]
    simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.sum_add_distrib]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  linarith

/-- Square-integrability propagates across one single-sample SGD step whenever `(X, Eps)` is
independent of `E` and `MemLp E 2 P`. -/
theorem memLp_sgdErrorStep1_of_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} {σSq : ℝ} (hσ : 0 ≤ σSq)
    (η : ℝ) {X : Ω → EuclideanSpace ℝ (Fin d)} {Eps : Ω → ℝ}
    {E : Ω → EuclideanSpace ℝ (Fin d)}
    (hLaw : HasLaw (fun ω ↦ (X ω, Eps ω))
      ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H).prod
        (gaussianReal 0 (Real.toNNReal σSq))) P)
    (hindep : IndepFun (fun ω ↦ (X ω, Eps ω)) E P) (hE : MemLp E 2 P) :
    MemLp (fun ω ↦ sgdErrorStep1 η (X ω) (Eps ω) (E ω)) 2 P := by
  have hv : Real.toNNReal σSq = ⟨σSq, hσ⟩ := Subtype.ext (max_eq_left hσ)
  have hLaw' : HasLaw (fun ω ↦ (X ω, Eps ω))
      ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H).prod
        (gaussianReal 0 ⟨σSq, hσ⟩)) P := by
    rw [← hv]
    exact hLaw
  have hmeas_XE : AEMeasurable (fun ω ↦ (X ω, Eps ω)) P := hLaw'.aemeasurable
  have hmeas_E : AEMeasurable E P := hE.aemeasurable
  have hmeas_step : AEStronglyMeasurable (fun ω ↦ sgdErrorStep1 η (X ω) (Eps ω) (E ω)) P := by
    have hcont : Continuous (fun p : (EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) ↦
        sgdErrorStep1 η p.1.1 p.1.2 p.2) := by
      simp_rw [sgdErrorStep1_def]
      fun_prop
    exact (hcont.measurable.comp_aemeasurable (hmeas_XE.prodMk hmeas_E)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas_step]
  have hnorm_eq :
      (fun ω ↦ ‖sgdErrorStep1 η (X ω) (Eps ω) (E ω)‖ ^ 2) =
        fun ω ↦ ∑ i : Fin d, (sgdErrorStep1 η (X ω) (Eps ω) (E ω) i) ^ 2 := by
    ext ω; rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  rw [hnorm_eq]
  refine integrable_sum_of_integrable Finset.univ fun i _ ↦ ?_
  have hint_E2 (k : Fin d) : Integrable (fun ω ↦ (E ω k) ^ 2) P := by
    have hmul := ((EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp' hE).integrable_mul
      ((EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp' hE)
    have hsq : (fun ω ↦ (E ω k) ^ 2) =
        ((EuclideanSpace.proj (𝕜 := ℝ) k) ∘ E) * ((EuclideanSpace.proj (𝕜 := ℝ) k) ∘ E) := by
      ext ω; simp [pow_two]
    rw [hsq]
    exact hmul
  have hint_X4 (k : Fin d) :
      Integrable (fun ω ↦ (X ω k) ^ 2 * (X ω i) ^ 2) P := by
    simpa [pow_two] using integrable_X_prod4 hLaw k k i i
  have hint_Eps2X2 : Integrable (fun ω ↦ (Eps ω) ^ 2 * (X ω i) ^ 2) P := by
    simpa [pow_two] using integrable_Eps2_X_prod2 hLaw i i
  let dom : Ω → ℝ := fun ω ↦ 3 * ((E ω i) ^ 2 +
    η ^ 2 * (d : ℝ) * (∑ k : Fin d, (E ω k) ^ 2 * ((X ω k) ^ 2 * (X ω i) ^ 2)) +
    η ^ 2 * ((Eps ω) ^ 2 * (X ω i) ^ 2))
  have hint_dom : Integrable dom P := by
    refine ((hint_E2 i).add ((integrable_sum_of_integrable Finset.univ fun k _ ↦
      (hindep.comp
        (φ := fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ (z.1 k) ^ 2 * (z.1 i) ^ 2)
        (ψ := fun e : EuclideanSpace ℝ (Fin d) ↦ (e k) ^ 2)
        (by fun_prop) (by fun_prop)).symm.integrable_mul
        (hint_E2 k) (hint_X4 k)).const_mul (η ^ 2 * (d : ℝ)))).add
      (hint_Eps2X2.const_mul (η ^ 2)) |>.const_mul 3
  have hmeas_coord : AEStronglyMeasurable
      (fun ω ↦ (sgdErrorStep1 η (X ω) (Eps ω) (E ω) i) ^ 2) P :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp_aemeasurable
      hmeas_step.aemeasurable).aestronglyMeasurable.pow 2
  refine hint_dom.mono' hmeas_coord (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  simp only [dom, sgdErrorStep1_def, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    dotProduct]
  set a := E ω i
  set b := η * (∑ k : Fin d, E ω k * X ω k) * X ω i
  set c := η * Eps ω * X ω i
  have h3 : (a - b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
    nlinarith [sq_nonneg (a + b), sq_nonneg (a - c), sq_nonneg (b + c)]
  have hcs : (∑ k : Fin d, E ω k * X ω k) ^ 2 ≤
      (d : ℝ) * ∑ k : Fin d, (E ω k * X ω k) ^ 2 :=
    finset_sq_sum_le_card_mul_sum_sq (fun k : Fin d ↦ E ω k * X ω k)
  have hb_sq : b ^ 2 ≤ η ^ 2 * (d : ℝ) *
      ∑ k : Fin d, (E ω k) ^ 2 * ((X ω k) ^ 2 * (X ω i) ^ 2) := by
    have hb1 : b ^ 2 = (∑ k : Fin d, E ω k * X ω k) ^ 2 * (η ^ 2 * (X ω i) ^ 2) := by
      dsimp only [b]; ring
    have hb2 : ((d : ℝ) * ∑ k : Fin d, (E ω k * X ω k) ^ 2) * (η ^ 2 * (X ω i) ^ 2) =
        η ^ 2 * (d : ℝ) * ∑ k : Fin d, (E ω k) ^ 2 * ((X ω k) ^ 2 * (X ω i) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    calc b ^ 2 = (∑ k : Fin d, E ω k * X ω k) ^ 2 * (η ^ 2 * (X ω i) ^ 2) := hb1
      _ ≤ ((d : ℝ) * ∑ k : Fin d, (E ω k * X ω k) ^ 2) * (η ^ 2 * (X ω i) ^ 2) :=
        mul_le_mul_of_nonneg_right hcs (by positivity)
      _ = η ^ 2 * (d : ℝ) * ∑ k : Fin d, (E ω k) ^ 2 * ((X ω k) ^ 2 * (X ω i) ^ 2) := hb2
  have hc_sq : c ^ 2 = η ^ 2 * ((Eps ω) ^ 2 * (X ω i) ^ 2) := by
    dsimp only [c]; ring
  nlinarith

/-- **Single-Step SGD Covariance Matrix Recursion** (`arxiv.tex`, Section 2.1, eq. (235)):
when $\mathbf{e}$ has second-moment matrix $\mathbf{\Sigma} = \mathbb{E}[\mathbf{e}\mathbf{e}^\top]$
and is independent of $(\mathbf{x}, \varepsilon) \sim \mathcal{N}(0, \mathbf{H}) \otimes
\mathcal{N}(0, \sigma^2)$, the updated error
$\mathbf{e}' = (\mathbf{I} - \eta \mathbf{x}\mathbf{x}^\top)\mathbf{e} +
\eta \varepsilon \mathbf{x}$ has second-moment matrix
$\mathbf{\Sigma}' = \mathbf{\Sigma} - \eta \mathbf{H}\mathbf{\Sigma} -
\eta \mathbf{\Sigma}\mathbf{H} + 2\eta^2 \mathbf{H}\mathbf{\Sigma}\mathbf{H} +
\eta^2 \mathrm{tr}(\mathbf{H}\mathbf{\Sigma})\mathbf{H} + \eta^2 \sigma^2 \mathbf{H}$. -/
theorem secondMomentMatrix_sgdErrorStep1_of_indep {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosSemidef) {σSq : ℝ} (hσ : 0 ≤ σSq) (η : ℝ)
    {X : Ω → EuclideanSpace ℝ (Fin d)} {Eps : Ω → ℝ}
    {E : Ω → EuclideanSpace ℝ (Fin d)}
    (hLaw : HasLaw (fun ω ↦ (X ω, Eps ω))
      ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H).prod
        (gaussianReal 0 (Real.toNNReal σSq))) P)
    (hindep : IndepFun (fun ω ↦ (X ω, Eps ω)) E P) (hE : MemLp E 2 P) :
    let S := secondMomentMatrix P E
    secondMomentMatrix P (fun ω ↦ sgdErrorStep1 η (X ω) (Eps ω) (E ω)) =
      S - η • (H * S) - η • (S * H) + (2 * η ^ 2) • (H * S * H) +
        (η ^ 2 * (H * S).trace) • H + (η ^ 2 * σSq) • H := by
  intro S
  let μX := multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H
  let μEps := gaussianReal 0 (Real.toNNReal σSq)
  have hS_symm : S.IsSymm := secondMomentMatrix_transpose P E
  ext i j
  rw [secondMomentMatrix_apply]
  let t1 : Ω → ℝ := fun ω ↦ E ω i * E ω j
  let t2 : Ω → ℝ := fun ω ↦ ∑ k : Fin d, (E ω i * E ω k) * (η * (X ω k * X ω j))
  let t3 : Ω → ℝ := fun ω ↦ ∑ k : Fin d, (E ω k * E ω j) * (η * (X ω k * X ω i))
  let t4 : Ω → ℝ := fun ω ↦ ∑ k : Fin d, ∑ l : Fin d,
    (E ω k * E ω l) * (η ^ 2 * (X ω k * X ω l * (X ω i * X ω j)))
  let t5 : Ω → ℝ := fun ω ↦ (E ω i) * (η * (Eps ω * X ω j))
  let t6 : Ω → ℝ := fun ω ↦ (E ω j) * (η * (Eps ω * X ω i))
  let t7 : Ω → ℝ := fun ω ↦ ∑ k : Fin d, (E ω k) * (η ^ 2 * (Eps ω * (X ω k * X ω i * X ω j)))
  let t8 : Ω → ℝ := fun ω ↦ ∑ k : Fin d, (E ω k) * (η ^ 2 * (Eps ω * (X ω k * X ω j * X ω i)))
  let t9 : Ω → ℝ := fun ω ↦ η ^ 2 * ((Eps ω) ^ 2 * (X ω i * X ω j))
  have hprod_expand :
      (fun ω ↦ sgdErrorStep1 η (X ω) (Eps ω) (E ω) i * sgdErrorStep1 η (X ω) (Eps ω) (E ω) j) =
        fun ω ↦ t1 ω - t2 ω - t3 ω + t4 ω + t5 ω + t6 ω - t7 ω - t8 ω + t9 ω := by
    ext ω
    simp only [sgdErrorStep1_def, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      dotProduct]
    have hmul :
        (E ω i - η * (∑ k : Fin d, E ω k * X ω k) * X ω i + η * Eps ω * X ω i) *
          (E ω j - η * (∑ l : Fin d, E ω l * X ω l) * X ω j + η * Eps ω * X ω j) =
          (E ω i * E ω j) -
            η * E ω i * (∑ l : Fin d, E ω l * X ω l) * X ω j -
            η * (∑ k : Fin d, E ω k * X ω k) * X ω i * E ω j +
            η ^ 2 * ((∑ k : Fin d, E ω k * X ω k) * (∑ l : Fin d, E ω l * X ω l)) *
              (X ω i * X ω j) +
            η * E ω i * Eps ω * X ω j +
            η * Eps ω * X ω i * E ω j -
            η ^ 2 * (∑ k : Fin d, E ω k * X ω k) * X ω i * (Eps ω * X ω j) -
            η ^ 2 * (Eps ω * X ω i) * (∑ k : Fin d, E ω k * X ω k) * X ω j +
            η ^ 2 * ((Eps ω) ^ 2 * (X ω i * X ω j)) := by ring
    have h2 : η * E ω i * (∑ l : Fin d, E ω l * X ω l) * X ω j = t2 ω := by
      simp only [t2, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have h3 : η * (∑ k : Fin d, E ω k * X ω k) * X ω i * E ω j = t3 ω := by
      simp only [t3, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have h4 : η ^ 2 * ((∑ k : Fin d, E ω k * X ω k) * (∑ l : Fin d, E ω l * X ω l)) *
        (X ω i * X ω j) = t4 ω := by
      rw [Finset.sum_mul_sum]
      simp only [t4, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    have h5 : η * E ω i * Eps ω * X ω j = t5 ω := by dsimp only [t5]; ring
    have h6 : η * Eps ω * X ω i * E ω j = t6 ω := by dsimp only [t6]; ring
    have h7 : η ^ 2 * (∑ k : Fin d, E ω k * X ω k) * X ω i * (Eps ω * X ω j) = t7 ω := by
      simp only [t7, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have h8 : η ^ 2 * (Eps ω * X ω i) * (∑ k : Fin d, E ω k * X ω k) * X ω j = t8 ω := by
      simp only [t8, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hmul, h2, h3, h4, h5, h6, h7, h8]
  have hint_E_coord (k : Fin d) : Integrable (fun ω ↦ E ω k) P :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).integrable_comp (hE.integrable one_le_two)
  have hint_E_prod (k l : Fin d) : Integrable (fun ω ↦ E ω k * E ω l) P :=
    ((EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp' hE).integrable_mul
      ((EuclideanSpace.proj (𝕜 := ℝ) l).comp_memLp' hE)
  have hint_t2 (k : Fin d) : Integrable (fun ω ↦ (E ω i * E ω k) * (η * (X ω k * X ω j))) P :=
    (hindep.comp
      (φ := fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ η * (z.1 k * z.1 j))
      (ψ := fun e : EuclideanSpace ℝ (Fin d) ↦ e i * e k)
      (by fun_prop) (by fun_prop)).symm.integrable_mul
      (hint_E_prod i k) ((integrable_X_prod2 hLaw k j).const_mul η)
  have hint_t3 (k : Fin d) : Integrable (fun ω ↦ (E ω k * E ω j) * (η * (X ω k * X ω i))) P :=
    (hindep.comp
      (φ := fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ η * (z.1 k * z.1 i))
      (ψ := fun e : EuclideanSpace ℝ (Fin d) ↦ e k * e j)
      (by fun_prop) (by fun_prop)).symm.integrable_mul
      (hint_E_prod k j) ((integrable_X_prod2 hLaw k i).const_mul η)
  have hint_t4 (k l : Fin d) :
      Integrable (fun ω ↦ (E ω k * E ω l) * (η ^ 2 * (X ω k * X ω l * (X ω i * X ω j)))) P :=
    (hindep.comp
      (φ := fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ η ^ 2 * (z.1 k * z.1 l * (z.1 i * z.1 j)))
      (ψ := fun e : EuclideanSpace ℝ (Fin d) ↦ e k * e l)
      (by fun_prop) (by fun_prop)).symm.integrable_mul
      (hint_E_prod k l) ((integrable_X_prod4 hLaw k l i j).const_mul (η ^ 2))
  have hint_t5 : Integrable t5 P :=
    (hindep.comp
      (φ := fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ η * (z.2 * z.1 j))
      (ψ := fun e : EuclideanSpace ℝ (Fin d) ↦ e i)
      (by fun_prop) (by fun_prop)).symm.integrable_mul
      (hint_E_coord i) ((integrable_Eps_X_prod hLaw j).const_mul η)
  have hint_t6 : Integrable t6 P :=
    (hindep.comp
      (φ := fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ η * (z.2 * z.1 i))
      (ψ := fun e : EuclideanSpace ℝ (Fin d) ↦ e j)
      (by fun_prop) (by fun_prop)).symm.integrable_mul
      (hint_E_coord j) ((integrable_Eps_X_prod hLaw i).const_mul η)
  have hint_t7 (k : Fin d) :
      Integrable (fun ω ↦ (E ω k) * (η ^ 2 * (Eps ω * (X ω k * X ω i * X ω j)))) P :=
    (hindep.comp
      (φ := fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ η ^ 2 * (z.2 * (z.1 k * z.1 i * z.1 j)))
      (ψ := fun e : EuclideanSpace ℝ (Fin d) ↦ e k)
      (by fun_prop) (by fun_prop)).symm.integrable_mul
      (hint_E_coord k) ((integrable_Eps_X_prod3 hLaw k i j).const_mul (η ^ 2))
  have hint_t8 (k : Fin d) :
      Integrable (fun ω ↦ (E ω k) * (η ^ 2 * (Eps ω * (X ω k * X ω j * X ω i)))) P :=
    (hindep.comp
      (φ := fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ η ^ 2 * (z.2 * (z.1 k * z.1 j * z.1 i)))
      (ψ := fun e : EuclideanSpace ℝ (Fin d) ↦ e k)
      (by fun_prop) (by fun_prop)).symm.integrable_mul
      (hint_E_coord k) ((integrable_Eps_X_prod3 hLaw k j i).const_mul (η ^ 2))
  have hint_t9 : Integrable t9 P :=
    (integrable_Eps2_X_prod2 hLaw i j).const_mul (η ^ 2)
  have hi1 : Integrable t1 P := hint_E_prod i j
  have hi2 : Integrable t2 P := integrable_sum_of_integrable Finset.univ fun k _ ↦ hint_t2 k
  have hi3 : Integrable t3 P := integrable_sum_of_integrable Finset.univ fun k _ ↦ hint_t3 k
  have hi4 : Integrable t4 P := integrable_sum_of_integrable Finset.univ fun k _ ↦
    integrable_sum_of_integrable Finset.univ fun l _ ↦ hint_t4 k l
  have hi7 : Integrable t7 P := integrable_sum_of_integrable Finset.univ fun k _ ↦ hint_t7 k
  have hi8 : Integrable t8 P := integrable_sum_of_integrable Finset.univ fun k _ ↦ hint_t8 k
  rw [hprod_expand,
    integral_add (f := fun ω ↦ t1 ω - t2 ω - t3 ω + t4 ω + t5 ω + t6 ω - t7 ω - t8 ω) (g := t9)
      (((((((hi1.sub hi2).sub hi3).add hi4).add hint_t5).add hint_t6).sub hi7).sub hi8) hint_t9,
    integral_sub (f := fun ω ↦ t1 ω - t2 ω - t3 ω + t4 ω + t5 ω + t6 ω - t7 ω) (g := t8)
      ((((((hi1.sub hi2).sub hi3).add hi4).add hint_t5).add hint_t6).sub hi7) hi8,
    integral_sub (f := fun ω ↦ t1 ω - t2 ω - t3 ω + t4 ω + t5 ω + t6 ω) (g := t7)
      (((((hi1.sub hi2).sub hi3).add hi4).add hint_t5).add hint_t6) hi7,
    integral_add (f := fun ω ↦ t1 ω - t2 ω - t3 ω + t4 ω + t5 ω) (g := t6)
      ((((hi1.sub hi2).sub hi3).add hi4).add hint_t5) hint_t6,
    integral_add (f := fun ω ↦ t1 ω - t2 ω - t3 ω + t4 ω) (g := t5)
      (((hi1.sub hi2).sub hi3).add hi4) hint_t5,
    integral_add (f := fun ω ↦ t1 ω - t2 ω - t3 ω) (g := t4)
      ((hi1.sub hi2).sub hi3) hi4,
    integral_sub (f := fun ω ↦ t1 ω - t2 ω) (g := t3) (hi1.sub hi2) hi3,
    integral_sub (f := t1) (g := t2) hi1 hi2]
  dsimp only [t1, t2, t3, t4, t5, t6, t7, t8, t9]
  rw [integral_sum_of_integrable Finset.univ fun k _ ↦ hint_t2 k,
    integral_sum_of_integrable Finset.univ fun k _ ↦ hint_t3 k,
    integral_sum_of_integrable Finset.univ fun k _ ↦
      integrable_sum_of_integrable Finset.univ fun l _ ↦ hint_t4 k l,
    integral_sum_of_integrable Finset.univ fun k _ ↦ hint_t7 k,
    integral_sum_of_integrable Finset.univ fun k _ ↦ hint_t8 k]
  simp_rw [integral_sum_of_integrable Finset.univ fun l _ ↦ hint_t4 _ l]
  have hE_indep_prod (k l : Fin d) {g : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
      (hg_meas : Measurable g) (hg_int : Integrable (fun ω ↦ g (X ω, Eps ω)) P) :
      ∫ ω, (E ω k * E ω l) * g (X ω, Eps ω) ∂P =
        S k l * ∫ ω, g (X ω, Eps ω) ∂P := by
    have hind : IndepFun (fun ω ↦ E ω k * E ω l) (fun ω ↦ g (X ω, Eps ω)) P :=
      (hindep.comp (φ := g) (ψ := fun e : EuclideanSpace ℝ (Fin d) ↦ e k * e l)
        hg_meas (by fun_prop)).symm
    have hmul_int := hind.integral_mul_eq_mul_integral (hint_E_prod k l).aestronglyMeasurable
      hg_int.aestronglyMeasurable
    simp only [Pi.mul_apply] at hmul_int
    exact hmul_int
  have hE1_indep_prod (k : Fin d) {g : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
      (hg_meas : Measurable g) (hg_int : Integrable (fun ω ↦ g (X ω, Eps ω)) P) :
      ∫ ω, E ω k * g (X ω, Eps ω) ∂P =
        (∫ ω, E ω k ∂P) * ∫ ω, g (X ω, Eps ω) ∂P := by
    have hind : IndepFun (fun ω ↦ E ω k) (fun ω ↦ g (X ω, Eps ω)) P :=
      (hindep.comp (φ := g) (ψ := fun e : EuclideanSpace ℝ (Fin d) ↦ e k)
        hg_meas (by fun_prop)).symm
    have hmul_int := hind.integral_mul_eq_mul_integral (hint_E_coord k).aestronglyMeasurable
      hg_int.aestronglyMeasurable
    simp only [Pi.mul_apply] at hmul_int
    exact hmul_int
  have hexp_X2 (a b : Fin d) : ∫ ω, X ω a * X ω b ∂P = H a b := by
    have heq : (fun ω ↦ X ω a * X ω b) =
        (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ z.1 a * z.1 b) ∘ (fun ω ↦ (X ω, Eps ω)) := rfl
    rw [heq, hLaw.integral_comp (by fun_prop), integral_prod _ (by
      have h2 := integrable_prod_eval_multivariateGaussian_zero H
        (Finset.univ : Finset (Fin 2)) ![a, b]
      have hp : (fun x : EuclideanSpace ℝ (Fin d) ↦ x a * x b) =
          fun x ↦ ∏ u ∈ (Finset.univ : Finset (Fin 2)), x (![a, b] u) := by
        ext x; simp [Fin.prod_univ_two]
      rw [← hp] at h2; exact h2.comp_fst (ν := μEps))]
    simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    exact integral_coord_mul_multivariateGaussian_zero hH a b
  have hexp_EpsX (a : Fin d) : ∫ ω, Eps ω * X ω a ∂P = 0 := by
    have heq : (fun ω ↦ Eps ω * X ω a) =
        (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ z.1 a * z.2) ∘ (fun ω ↦ (X ω, Eps ω)) := by
      ext ω; simp [mul_comm]
    rw [heq, hLaw.integral_comp (by fun_prop),
      integral_prod_mul (f := fun x : EuclideanSpace ℝ (Fin d) ↦ x a) (g := fun e : ℝ ↦ e)]
    simp [integral_id_gaussianReal]
  have hexp_EpsX3 (a b c : Fin d) :
      ∫ ω, Eps ω * (X ω a * X ω b * X ω c) ∂P = 0 := by
    have heq : (fun ω ↦ Eps ω * (X ω a * X ω b * X ω c)) =
        (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
          (z.1 a * z.1 b * z.1 c) * z.2) ∘ (fun ω ↦ (X ω, Eps ω)) := by
      ext ω; simp [mul_comm]
    rw [heq, hLaw.integral_comp (by fun_prop),
      integral_prod_mul (f := fun x : EuclideanSpace ℝ (Fin d) ↦ x a * x b * x c)
        (g := fun e : ℝ ↦ e)]
    simp [integral_id_gaussianReal]
  have hexp_Eps2X2 : ∫ ω, (Eps ω) ^ 2 * (X ω i * X ω j) ∂P = σSq * H i j := by
    have heq : (fun ω ↦ (Eps ω) ^ 2 * (X ω i * X ω j)) =
        (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ (z.1 i * z.1 j) * z.2 ^ 2) ∘
          (fun ω ↦ (X ω, Eps ω)) := by
      ext ω; simp [mul_comm]
    rw [heq, hLaw.integral_comp (by fun_prop),
      integral_prod_mul (f := fun x : EuclideanSpace ℝ (Fin d) ↦ x i * x j)
        (g := fun e : ℝ ↦ e ^ 2)]
    have hEps2 : ∫ e : ℝ, e ^ 2 ∂μEps = σSq := by
      have hv := variance_id_gaussianReal (μ := (0 : ℝ)) (v := Real.toNNReal σSq)
      rw [variance_eq_sub (memLp_id_gaussianReal 2 (μ := 0) (v := Real.toNNReal σSq))] at hv
      have hcoe : (Real.toNNReal σSq : ℝ) = σSq := Real.coe_toNNReal σSq hσ
      simpa [μEps, integral_id_gaussianReal, Pi.pow_apply, hcoe] using hv
    rw [integral_coord_mul_multivariateGaussian_zero hH i j, hEps2, mul_comm]
  have hterm2 :
      (∑ k : Fin d, ∫ ω, (E ω i * E ω k) * (η * (X ω k * X ω j)) ∂P) =
        η * (S * H) i j := by
    simp only [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hE_indep_prod i k (g := fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ η * (z.1 k * z.1 j))
        (by fun_prop) ((integrable_X_prod2 hLaw k j).const_mul η),
      integral_const_mul, hexp_X2]
    ring
  have hterm3 :
      (∑ k : Fin d, ∫ ω, (E ω k * E ω j) * (η * (X ω k * X ω i)) ∂P) =
        η * (H * S) i j := by
    have hH_symm : ∀ k : Fin d, H k i = H i k := fun k ↦ hH.isHermitian.apply i k
    simp only [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hE_indep_prod k j (g := fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ η * (z.1 k * z.1 i))
        (by fun_prop) ((integrable_X_prod2 hLaw k i).const_mul η),
      integral_const_mul, hexp_X2, hH_symm]
    ring
  have hterm4 :
      (∑ k : Fin d, ∑ l : Fin d,
        ∫ ω, (E ω k * E ω l) * (η ^ 2 * (X ω k * X ω l * (X ω i * X ω j))) ∂P) =
        (2 * η ^ 2) * (H * S * H) i j + (η ^ 2 * (H * S).trace) * H i j := by
    have hexp4 (k l : Fin d) :
        ∫ ω, X ω k * X ω l * (X ω i * X ω j) ∂P =
          ∫ x : EuclideanSpace ℝ (Fin d), x k * x l * (x i * x j) ∂μX := by
      have heq : (fun ω ↦ X ω k * X ω l * (X ω i * X ω j)) =
          (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ z.1 k * z.1 l * (z.1 i * z.1 j)) ∘
            (fun ω ↦ (X ω, Eps ω)) := rfl
      rw [heq, hLaw.integral_comp (by fun_prop), integral_prod _ (by
        have h4 := integrable_prod_eval_multivariateGaussian_zero H
          (Finset.univ : Finset (Fin 4)) ![k, l, i, j]
        have hp : (fun x : EuclideanSpace ℝ (Fin d) ↦ x k * x l * (x i * x j)) =
            fun x ↦ ∏ u ∈ (Finset.univ : Finset (Fin 4)), x (![k, l, i, j] u) := by
          ext x; simp [Fin.prod_univ_four, mul_assoc]
        rw [← hp] at h4; exact h4.comp_fst (ν := μEps))]
      simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
      rfl
    have hint_mu (k l : Fin d) :
        Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ S k l * (x k * x l * (x i * x j))) μX := by
      have h4 := integrable_prod_eval_multivariateGaussian_zero H
        (Finset.univ : Finset (Fin 4)) ![k, l, i, j]
      have hp : (fun x : EuclideanSpace ℝ (Fin d) ↦ x k * x l * (x i * x j)) =
          fun x ↦ ∏ u ∈ (Finset.univ : Finset (Fin 4)), x (![k, l, i, j] u) := by
        ext x; simp [Fin.prod_univ_four, mul_assoc]
      rw [← hp] at h4; exact h4.const_mul (S k l)
    have h4id := integral_quadForm_mul_mul_multivariateGaussian_zero hH hS_symm i j
    have hquad_exp :
        (fun x : EuclideanSpace ℝ (Fin d) ↦ (x.ofLp ⬝ᵥ (S *ᵥ x.ofLp)) * (x i * x j)) =
          fun x ↦ ∑ k : Fin d, ∑ l : Fin d, S k l * (x k * x l * (x i * x j)) := by
      ext x
      simp only [dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hquad_exp, integral_sum_of_integrable Finset.univ fun k _ ↦
      integrable_sum_of_integrable Finset.univ fun l _ ↦ hint_mu k l] at h4id
    simp_rw [integral_sum_of_integrable Finset.univ fun l _ ↦ hint_mu _ l,
      integral_const_mul] at h4id
    have hsum_eq :
        (∑ k : Fin d, ∑ l : Fin d,
          ∫ ω, (E ω k * E ω l) * (η ^ 2 * (X ω k * X ω l * (X ω i * X ω j))) ∂P) =
        η ^ 2 * ∑ k : Fin d, ∑ l : Fin d, S k l *
          ∫ x : EuclideanSpace ℝ (Fin d), x k * x l * (x i * x j) ∂μX := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hE_indep_prod k l
          (g := fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ η ^ 2 * (z.1 k * z.1 l * (z.1 i * z.1 j)))
          (by fun_prop) ((integrable_X_prod4 hLaw k l i j).const_mul (η ^ 2)),
        integral_const_mul, hexp4]
      ring
    rw [hsum_eq, h4id]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hterm5 : ∫ ω, (E ω i) * (η * (Eps ω * X ω j)) ∂P = 0 := by
    rw [hE1_indep_prod i (g := fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ η * (z.2 * z.1 j))
        (by fun_prop) ((integrable_Eps_X_prod hLaw j).const_mul η),
      integral_const_mul, hexp_EpsX, mul_zero, mul_zero]
  have hterm6 : ∫ ω, (E ω j) * (η * (Eps ω * X ω i)) ∂P = 0 := by
    rw [hE1_indep_prod j (g := fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ η * (z.2 * z.1 i))
        (by fun_prop) ((integrable_Eps_X_prod hLaw i).const_mul η),
      integral_const_mul, hexp_EpsX, mul_zero, mul_zero]
  have hterm7 :
      (∑ k : Fin d, ∫ ω, (E ω k) * (η ^ 2 * (Eps ω * (X ω k * X ω i * X ω j))) ∂P) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [hE1_indep_prod k
        (g := fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ η ^ 2 * (z.2 * (z.1 k * z.1 i * z.1 j)))
        (by fun_prop) ((integrable_Eps_X_prod3 hLaw k i j).const_mul (η ^ 2)),
      integral_const_mul, hexp_EpsX3, mul_zero, mul_zero]
  have hterm8 :
      (∑ k : Fin d, ∫ ω, (E ω k) * (η ^ 2 * (Eps ω * (X ω k * X ω j * X ω i))) ∂P) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [hE1_indep_prod k
        (g := fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ η ^ 2 * (z.2 * (z.1 k * z.1 j * z.1 i)))
        (by fun_prop) ((integrable_Eps_X_prod3 hLaw k j i).const_mul (η ^ 2)),
      integral_const_mul, hexp_EpsX3, mul_zero, mul_zero]
  have hterm9 : ∫ ω, η ^ 2 * ((Eps ω) ^ 2 * (X ω i * X ω j)) ∂P = (η ^ 2 * σSq) * H i j := by
    rw [integral_const_mul, hexp_Eps2X2, mul_assoc]
  rw [hterm2, hterm3, hterm4, hterm5, hterm6, hterm7, hterm8, hterm9]
  simp only [secondMomentMatrix_apply, S, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul]
  ring

/-- **Rotated Covariance Matrix Recursion** (`arxiv.tex`, Section 2.1, eq. (246)):
in the sorted eigenbasis $\mathbf{Q}$ of $\mathbf{H} = \mathbf{Q}\mathbf{\Lambda}\mathbf{Q}^\top$,
$\mathbf{M}' = \mathbf{Q}^\top \mathbf{\Sigma}' \mathbf{Q}$ satisfies
$\mathbf{M}' = \mathbf{M} - \eta \mathbf{M}\mathbf{\Lambda} - \eta \mathbf{\Lambda}\mathbf{M}
+ 2\eta^2 \mathbf{\Lambda}\mathbf{M}\mathbf{\Lambda} + \eta^2
\mathrm{tr}(\mathbf{\Lambda}\mathbf{M})\mathbf{\Lambda} + \eta^2 \sigma^2 \mathbf{\Lambda}$. -/
theorem rotatedCov_sgdErrorStep1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef)
    {σSq : ℝ} (hσ : 0 ≤ σSq) (η : ℝ)
    {X : Ω → EuclideanSpace ℝ (Fin d)} {Eps : Ω → ℝ}
    {E : Ω → EuclideanSpace ℝ (Fin d)}
    (hLaw : HasLaw (fun ω ↦ (X ω, Eps ω))
      ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H).prod
        (gaussianReal 0 (Real.toNNReal σSq))) P)
    (hindep : IndepFun (fun ω ↦ (X ω, Eps ω)) E P) (hE : MemLp E 2 P) :
    let Q := eigenbasisMatrix hH
    let Λ := Matrix.diagonal (eigvalsH hH)
    let M := rotatedCov Q (secondMomentMatrix P E)
    rotatedCov Q (secondMomentMatrix P (fun ω ↦ sgdErrorStep1 η (X ω) (Eps ω) (E ω))) =
      M - η • (M * Λ) - η • (Λ * M) + (2 * η ^ 2) • (Λ * M * Λ) +
        (η ^ 2 * (Λ * M).trace) • Λ + (η ^ 2 * σSq) • Λ := by
  intro Q Λ M
  let S := secondMomentMatrix P E
  have hS_rec := secondMomentMatrix_sgdErrorStep1_of_indep hH hσ η hLaw hindep hE
  have hQ_orth1 : Qᵀ * Q = 1 := eigenbasisMatrix_transpose_mul hH
  have hQ_orth2 : Q * Qᵀ = 1 := eigenbasisMatrix_mul_transpose hH
  have hH_spec : H = Q * Λ * Qᵀ := spectral_decomp_H hH
  have hQH : Qᵀ * H = Λ * Qᵀ := by
    rw [hH_spec, ← Matrix.mul_assoc Qᵀ, ← Matrix.mul_assoc Qᵀ, hQ_orth1, Matrix.one_mul]
  have hHQ : H * Q = Q * Λ := by
    rw [hH_spec, Matrix.mul_assoc (Q * Λ), hQ_orth1, Matrix.mul_one]
  have hQHSQ : Qᵀ * (H * S) * Q = Λ * M := by
    calc Qᵀ * (H * S) * Q
        = (Qᵀ * H) * (S * Q) := by simp only [Matrix.mul_assoc]
      _ = (Λ * Qᵀ) * (S * Q) := by rw [hQH]
      _ = Λ * M := by simp only [M, S, rotatedCov_def, Matrix.mul_assoc]
  have hQSHQ : Qᵀ * (S * H) * Q = M * Λ := by
    calc Qᵀ * (S * H) * Q
        = (Qᵀ * S) * (H * Q) := by simp only [Matrix.mul_assoc]
      _ = (Qᵀ * S) * (Q * Λ) := by rw [hHQ]
      _ = M * Λ := by simp only [M, S, rotatedCov_def, Matrix.mul_assoc]
  have hQHSHQ : Qᵀ * (H * S * H) * Q = Λ * M * Λ := by
    calc Qᵀ * (H * S * H) * Q
        = (Qᵀ * H) * S * (H * Q) := by simp only [Matrix.mul_assoc]
      _ = (Λ * Qᵀ) * S * (Q * Λ) := by rw [hQH, hHQ]
      _ = Λ * M * Λ := by simp only [M, S, rotatedCov_def, Matrix.mul_assoc]
  have hQHQ : Qᵀ * H * Q = Λ := by
    calc Qᵀ * H * Q = (Qᵀ * H) * Q := rfl
      _ = (Λ * Qᵀ) * Q := by rw [hQH]
      _ = Λ := by rw [Matrix.mul_assoc, hQ_orth1, Matrix.mul_one]
  have htr : (H * S).trace = (Λ * M).trace := by
    have hc : (Qᵀ * (H * S) * Q).trace = (H * S).trace := by
      rw [Matrix.trace_mul_cycle, hQ_orth2, Matrix.one_mul]
    rw [← hc, hQHSQ]
  rw [rotatedCov_def, hS_rec]
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_sub,
    Matrix.mul_smul, hQHSQ, hQSHQ, hQHSHQ, hQHQ, htr, M, S, rotatedCov_def]
  abel

/-- **Diagonal Covariance Vector Recurrence** (`arxiv.tex`, Equation 1 `\label{eq:main_recur}`):
$\mathbf{m}_{t+1} = (\mathbf{I} - 2\eta\mathbf{\Lambda} + 2\eta^2\mathbf{\Lambda}^2 +
\eta^2\boldsymbol{\lambda}\boldsymbol{\lambda}^\top)\mathbf{m}_t +
\eta^2\sigma^2\boldsymbol{\lambda}$. -/
theorem diagVec_rotatedCov_sgdErrorStep1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef)
    {σSq : ℝ} (hσ : 0 ≤ σSq) (η : ℝ)
    {X : Ω → EuclideanSpace ℝ (Fin d)} {Eps : Ω → ℝ}
    {E : Ω → EuclideanSpace ℝ (Fin d)}
    (hLaw : HasLaw (fun ω ↦ (X ω, Eps ω))
      ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H).prod
        (gaussianReal 0 (Real.toNNReal σSq))) P)
    (hindep : IndepFun (fun ω ↦ (X ω, Eps ω)) E P) (hE : MemLp E 2 P) :
    let Q := eigenbasisMatrix hH
    let m := diagVec (rotatedCov Q (secondMomentMatrix P E))
    diagVec (rotatedCov Q (secondMomentMatrix P (fun ω ↦ sgdErrorStep1 η (X ω) (Eps ω) (E ω)))) =
      sgdDiagMatrix1 (eigvalsH hH) η *ᵥ m + (η ^ 2 * σSq) • eigvalsH hH := by
  intro Q m
  let Λ := Matrix.diagonal (eigvalsH hH)
  let M := rotatedCov Q (secondMomentMatrix P E)
  have hM_rec := rotatedCov_sgdErrorStep1 hH hσ η hLaw hindep hE
  have htr : (Λ * M).trace = eigvalsH hH ⬝ᵥ m := by
    simp only [Λ, Matrix.trace, dotProduct, m, M, diagVec_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Matrix.mul_apply, Matrix.diagonal_apply]
  ext j
  rw [diagVec_apply]
  have hML : (M * Λ) j j = m j * eigvalsH hH j := by
    simp [M, Λ, m, Matrix.mul_apply, Matrix.diagonal_apply]
  have hLM : (Λ * M) j j = eigvalsH hH j * m j := by
    simp [M, Λ, m, Matrix.mul_apply, Matrix.diagonal_apply]
  have hLML : (Λ * M * Λ) j j = eigvalsH hH j * m j * eigvalsH hH j := by
    simp [M, Λ, m, Matrix.mul_apply, Matrix.diagonal_apply]
  have hL : Λ j j = eigvalsH hH j := by simp [Λ]
  have hM : M j j = m j := rfl
  have hj := congrFun (congrFun hM_rec j) j
  change (rotatedCov Q (secondMomentMatrix P (fun ω ↦ sgdErrorStep1 η (X ω) (Eps ω) (E ω)))) j j = _
  rw [hj]
  change (M - η • (M * Λ) - η • (Λ * M) + (2 * η ^ 2) • (Λ * M * Λ) +
    (η ^ 2 * (Λ * M).trace) • Λ + (η ^ 2 * σSq) • Λ) j j = _
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    hM, hML, hLM, hLML, hL, htr, sgdDiagMatrix1_apply, Matrix.mulVec, dotProduct,
    Pi.add_apply, Pi.smul_apply]
  have hsum_diag :
      (∑ i : Fin d, ((if j = i then
          1 - 2 * η * eigvalsH hH j + 2 * η ^ 2 * eigvalsH hH j ^ 2 else 0) +
        η ^ 2 * eigvalsH hH j * eigvalsH hH i) * m i) =
      (1 - 2 * η * eigvalsH hH j + 2 * η ^ 2 * eigvalsH hH j ^ 2) * m j +
        η ^ 2 * (∑ i : Fin d, eigvalsH hH i * m i) * eigvalsH hH j := by
    simp_rw [add_mul]
    rw [Finset.sum_add_distrib]
    have h1 : (∑ i : Fin d, (if j = i then
        1 - 2 * η * eigvalsH hH j + 2 * η ^ 2 * eigvalsH hH j ^ 2 else 0) * m i) =
        (1 - 2 * η * eigvalsH hH j + 2 * η ^ 2 * eigvalsH hH j ^ 2) * m j := by
      rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [Ne.symm hij])
        (fun h ↦ absurd (Finset.mem_univ j) h)]
      simp
    have h2 : (∑ i : Fin d, η ^ 2 * eigvalsH hH j * eigvalsH hH i * m i) =
        η ^ 2 * (∑ i : Fin d, eigvalsH hH i * m i) * eigvalsH hH j := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h1, h2]
    ring
  rw [hsum_diag]
  ring

/-- Multi-step single-sample SGD trajectory $(\mathbf{w}_t)_{t \ge 0}$. -/
noncomputable def sgdIterate1 {d : ℕ} (wStar : EuclideanSpace ℝ (Fin d)) (η : ℝ)
    (X : ℕ → EuclideanSpace ℝ (Fin d)) (Eps : ℕ → ℝ)
    (w0 : EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => w0
  | t + 1 => sgdStep1 wStar η (X t) (Eps t) (sgdIterate1 wStar η X Eps w0 t)

@[simp]
theorem sgdIterate1_zero {d : ℕ} (wStar : EuclideanSpace ℝ (Fin d)) (η : ℝ)
    (X : ℕ → EuclideanSpace ℝ (Fin d)) (Eps : ℕ → ℝ)
    (w0 : EuclideanSpace ℝ (Fin d)) :
    sgdIterate1 wStar η X Eps w0 0 = w0 := rfl

@[simp]
theorem sgdIterate1_succ {d : ℕ} (wStar : EuclideanSpace ℝ (Fin d)) (η : ℝ)
    (X : ℕ → EuclideanSpace ℝ (Fin d)) (Eps : ℕ → ℝ)
    (w0 : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    sgdIterate1 wStar η X Eps w0 (t + 1) =
      sgdStep1 wStar η (X t) (Eps t) (sgdIterate1 wStar η X Eps w0 t) := rfl

/-- Multi-step single-sample SGD error trajectory $(\mathbf{e}_t)_{t \ge 0}$ with
$\mathbf{e}_t = \mathbf{w}_t - \mathbf{w}^\star$. -/
noncomputable def sgdErrorIterate1 {d : ℕ} (η : ℝ)
    (X : ℕ → EuclideanSpace ℝ (Fin d)) (Eps : ℕ → ℝ)
    (e0 : EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => e0
  | t + 1 => sgdErrorStep1 η (X t) (Eps t) (sgdErrorIterate1 η X Eps e0 t)

@[simp]
theorem sgdErrorIterate1_zero {d : ℕ} (η : ℝ)
    (X : ℕ → EuclideanSpace ℝ (Fin d)) (Eps : ℕ → ℝ)
    (e0 : EuclideanSpace ℝ (Fin d)) :
    sgdErrorIterate1 η X Eps e0 0 = e0 := rfl

@[simp]
theorem sgdErrorIterate1_succ {d : ℕ} (η : ℝ)
    (X : ℕ → EuclideanSpace ℝ (Fin d)) (Eps : ℕ → ℝ)
    (e0 : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    sgdErrorIterate1 η X Eps e0 (t + 1) =
      sgdErrorStep1 η (X t) (Eps t) (sgdErrorIterate1 η X Eps e0 t) := rfl

theorem sgdIterate1_sub_wStar {d : ℕ} (wStar : EuclideanSpace ℝ (Fin d)) (η : ℝ)
    (X : ℕ → EuclideanSpace ℝ (Fin d)) (Eps : ℕ → ℝ)
    (w0 : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    sgdIterate1 wStar η X Eps w0 t - wStar =
      sgdErrorIterate1 η X Eps (w0 - wStar) t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sgdIterate1_succ, sgdErrorIterate1_succ, sgdStep1_sub_wStar, ih]

theorem memLp_sgdErrorIterate1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} {σSq : ℝ} (hσ : 0 ≤ σSq) (η : ℝ)
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {Eps : ℕ → Ω → ℝ}
    {e0 : Ω → EuclideanSpace ℝ (Fin d)}
    (hLaw : ∀ t, HasLaw (fun ω ↦ (X t ω, Eps t ω))
      ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H).prod
        (gaussianReal 0 (Real.toNNReal σSq))) P)
    (hindep : ∀ t, IndepFun (fun ω ↦ (X t ω, Eps t ω))
      (fun ω ↦ sgdErrorIterate1 η (fun s ↦ X s ω) (fun s ↦ Eps s ω) (e0 ω) t) P)
    (he0 : MemLp e0 2 P) (t : ℕ) :
    MemLp (fun ω ↦ sgdErrorIterate1 η (fun s ↦ X s ω) (fun s ↦ Eps s ω) (e0 ω) t) 2 P := by
  induction t with
  | zero => exact he0
  | succ t ih =>
    exact memLp_sgdErrorStep1_of_indep hσ η (hLaw t) (hindep t) ih

/-- Unrolled diagonal covariance recurrence for single-sample SGD (`arxiv.tex`, eq. (306)):
$\mathbf{m}_t = \mathrm{diag}(\mathbf{Q}^\top \mathbf{\Sigma}_t \mathbf{Q})$ evolves according to
`diagIterate (sgdDiagMatrix1 (eigvalsH hH) η) (eigvalsH hH) m_0 η σSq t` and decomposes into bias
plus variance iterates. -/
theorem diagVec_rotatedCov_sgdIterate1_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef)
    {σSq : ℝ} (hσ : 0 ≤ σSq) (η : ℝ)
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {Eps : ℕ → Ω → ℝ}
    {e0 : Ω → EuclideanSpace ℝ (Fin d)}
    (hLaw : ∀ t, HasLaw (fun ω ↦ (X t ω, Eps t ω))
      ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H).prod
        (gaussianReal 0 (Real.toNNReal σSq))) P)
    (hindep : ∀ t, IndepFun (fun ω ↦ (X t ω, Eps t ω))
      (fun ω ↦ sgdErrorIterate1 η (fun s ↦ X s ω) (fun s ↦ Eps s ω) (e0 ω) t) P)
    (he0 : MemLp e0 2 P) (t : ℕ) :
    let Q := eigenbasisMatrix hH
    let m0 := diagVec (rotatedCov Q (secondMomentMatrix P e0))
    diagVec (rotatedCov Q (secondMomentMatrix P
      (fun ω ↦ sgdErrorIterate1 η (fun s ↦ X s ω) (fun s ↦ Eps s ω) (e0 ω) t))) =
      diagIterate (sgdDiagMatrix1 (eigvalsH hH) η) (eigvalsH hH) m0 η σSq t := by
  intro Q m0
  induction t with
  | zero => rfl
  | succ t ih =>
    have hstep := diagVec_rotatedCov_sgdErrorStep1 hH hσ η (hLaw t) (hindep t)
      (memLp_sgdErrorIterate1 hσ η hLaw hindep he0 t)
    dsimp only at hstep ih ⊢
    change diagVec (rotatedCov Q (secondMomentMatrix P
      (fun ω ↦ sgdErrorStep1 η (X t ω) (Eps t ω)
        (sgdErrorIterate1 η (fun s ↦ X s ω) (fun s ↦ Eps s ω) (e0 ω) t)))) = _
    rw [hstep, ih, diagIterate_succ]

theorem diagVec_rotatedCov_sgdIterate1_eq_bias_add_variance {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosSemidef) {σSq : ℝ} (hσ : 0 ≤ σSq) (η : ℝ)
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {Eps : ℕ → Ω → ℝ}
    {e0 : Ω → EuclideanSpace ℝ (Fin d)}
    (hLaw : ∀ t, HasLaw (fun ω ↦ (X t ω, Eps t ω))
      ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H).prod
        (gaussianReal 0 (Real.toNNReal σSq))) P)
    (hindep : ∀ t, IndepFun (fun ω ↦ (X t ω, Eps t ω))
      (fun ω ↦ sgdErrorIterate1 η (fun s ↦ X s ω) (fun s ↦ Eps s ω) (e0 ω) t) P)
    (he0 : MemLp e0 2 P) (t : ℕ) :
    let Q := eigenbasisMatrix hH
    let m0 := diagVec (rotatedCov Q (secondMomentMatrix P e0))
    let A := sgdDiagMatrix1 (eigvalsH hH) η
    diagVec (rotatedCov Q (secondMomentMatrix P
      (fun ω ↦ sgdErrorIterate1 η (fun s ↦ X s ω) (fun s ↦ Eps s ω) (e0 ω) t))) =
      biasIterate A m0 t + varianceIterate A (eigvalsH hH) η σSq t := by
  intro Q m0 A
  rw [diagVec_rotatedCov_sgdIterate1_eq hH hσ η hLaw hindep he0 t,
    diagIterate_eq_bias_add_variance]

end SingleStepRecursion

end Papers.arxiv_2506_15535
