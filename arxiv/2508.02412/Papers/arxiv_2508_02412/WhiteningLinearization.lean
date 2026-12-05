module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Una Radojicic, Klaus Nordhausen, Joni
   Virta, "Unsupervised linear discrimination using skewness", arXiv:2508.02412,
   https://arxiv.org/abs/2508.02412, DOI: https://doi.org/10.1016/j.jmva.2025.105524. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02412.AffineEquivariantAsymptotics
public import Papers.arxiv_2508_02412.TobiCore

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.StrongLaw
import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Standardized Sample Linearization for Whitened Covariance and Third-Order Slices

This module collects shared asymptotic linearization infrastructure for whitened sample
estimators under the standardized Gaussian location mixture
$\mathbf{z}_i \sim \alpha_1 \mathcal{N}_p(-\alpha_2 \mathbf{m}, \mathbf{I}_p) +
\alpha_2 \mathcal{N}_p(\alpha_1 \mathbf{m}, \mathbf{I}_p)$:

1. Sample mean, raw second moment, and strong-law / CLT / measurability utilities.
2. First-order Sylvester linearization of $\hat{\mathbf{C}}_2(\mathbf{z}_i)^{-1/2}$ and
   $\hat{\mathbf{C}}_2(\mathbf{z}_i)^{-1}$.
3. Convergence rate and orthogonal linearization of the whitened sample third-order slice
   matrices $\hat{\mathbf{T}}_k(\mathbf{z}_i)$.
4. Orthonormal-projection bivariate independence and univariate $C_0$ variance calculation.

## Source correspondence

Supports Sections 4, 5, and 6 and Appendix A (`lines 1383–1938`) of
`main.tex` (`arXiv:2508.02412v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_02412

open Finset Filter Matrix MeasureTheory ProbabilityTheory Real Set Topology WithLp
open scoped BigOperators ENNReal Kronecker Matrix.Norms.Frobenius MatrixOrder NNReal
  RealInnerProductSpace

/-! ### 1. Matrix, Inner Product, Probabilistic Order, and Measurability Utilities -/

section SharedUtilities

private lemma toEuclideanLin_ofLp_eq {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (v : EuclideanSpace ℝ (Fin q)) : (A.toEuclideanLin v).ofLp = A *ᵥ v.ofLp := by
  simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) A v

lemma toEuclideanLin_mul_apply {p q r : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (B : Matrix (Fin q) (Fin r) ℝ) (v : EuclideanSpace ℝ (Fin r)) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  ext i
  simpa only [toEuclideanLin_ofLp_eq] using (congr_fun (Matrix.mulVec_mulVec v.ofLp A B) i).symm

private lemma toEuclideanLin_one_apply {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) :
    (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin v = v := by
  simp [Matrix.toEuclideanLin]

private lemma inner_eq_dotProduct_ofLp {p : ℕ} (u v : EuclideanSpace ℝ (Fin p)) :
    ⟪u, v⟫ = u.ofLp ⬝ᵥ v.ofLp := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

private lemma dotProduct_ofLp_self_eq_norm_sq {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) :
    v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
  rw [← inner_eq_dotProduct_ofLp, real_inner_self_eq_norm_sq]

lemma inner_toEuclideanLin_left {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (u : EuclideanSpace ℝ (Fin q)) (v : EuclideanSpace ℝ (Fin p)) :
    ⟪A.toEuclideanLin u, v⟫ = ⟪u, Aᵀ.toEuclideanLin v⟫ := by
  rw [inner_eq_dotProduct_ofLp, inner_eq_dotProduct_ofLp, toEuclideanLin_ofLp_eq,
    toEuclideanLin_ofLp_eq, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    transpose_transpose]

lemma inv_norm_eq_rpow_sq {p : ℕ} (m : EuclideanSpace ℝ (Fin p)) :
    ‖m‖⁻¹ = (‖m‖ ^ 2) ^ (-(1 : ℝ) / 2) := by
  by_cases hm : m = 0
  · subst hm; simp
  · have hm_pos : 0 < ‖m‖ := norm_pos_iff.mpr hm
    calc ‖m‖⁻¹ = ‖m‖ ^ (-1 : ℝ) := (Real.rpow_neg_one ‖m‖).symm
      _ = (‖m‖ ^ (2 : ℝ)) ^ (-(1 : ℝ) / 2) := by
          rw [← Real.rpow_mul hm_pos.le]; congr 1; norm_num
      _ = (‖m‖ ^ 2) ^ (-(1 : ℝ) / 2) := by norm_cast

lemma norm_vecMulVec_le {p q : ℕ} (a : EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin q)) : ‖Matrix.vecMulVec a.ofLp b.ofLp‖ ≤ ‖a‖ * ‖b‖ := by
  have hfac : Matrix.vecMulVec a.ofLp b.ofLp =
      Matrix.replicateCol Unit a.ofLp * Matrix.replicateRow Unit b.ofLp := by
    ext i j; simp [Matrix.mul_apply, Matrix.vecMulVec_apply]
  rw [hfac]
  simpa only [frobenius_norm_replicateCol, frobenius_norm_replicateRow, WithLp.toLp_ofLp] using
    Matrix.frobenius_norm_mul (Matrix.replicateCol Unit a.ofLp) (Matrix.replicateRow Unit b.ofLp)

lemma norm_toEuclideanLin_le {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (v : EuclideanSpace ℝ (Fin q)) : ‖M.toEuclideanLin v‖ ≤ ‖M‖ * ‖v‖ := by
  set w : EuclideanSpace ℝ (Fin p) := M.toEuclideanLin v
  by_cases hw : w = 0
  · rw [hw, norm_zero]; exact mul_nonneg (norm_nonneg M) (norm_nonneg v)
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hinner : ⟪w, M.toEuclideanLin v⟫ = ⟪M, Matrix.vecMulVec w.ofLp v.ofLp⟫ := by
      rw [frobenius_real_inner_eq_sum_mul, inner_eq_dotProduct_ofLp, toEuclideanLin_ofLp_eq]
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hle : ‖w‖ ^ 2 ≤ (‖M‖ * ‖v‖) * ‖w‖ := by
      calc ‖w‖ ^ 2 = ⟪w, w⟫ := (real_inner_self_eq_norm_sq w).symm
        _ = ⟪M, Matrix.vecMulVec w.ofLp v.ofLp⟫ := hinner
        _ ≤ ‖M‖ * ‖Matrix.vecMulVec w.ofLp v.ofLp‖ := real_inner_le_norm _ _
        _ ≤ ‖M‖ * (‖w‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_left (norm_vecMulVec_le w v) (norm_nonneg M)
        _ = (‖M‖ * ‖v‖) * ‖w‖ := by ring
    rw [sq] at hle; exact le_of_mul_le_mul_right hle hw_pos

lemma abs_dotProduct_mulVec_le {p : ℕ} (u v : EuclideanSpace ℝ (Fin p))
    (M : Matrix (Fin p) (Fin p) ℝ) : |u.ofLp ⬝ᵥ (M *ᵥ v.ofLp)| ≤ ‖M‖ * ‖u‖ * ‖v‖ := by
  rw [show u.ofLp ⬝ᵥ (M *ᵥ v.ofLp) = ⟪u, M.toEuclideanLin v⟫ by
    rw [inner_eq_dotProduct_ofLp, toEuclideanLin_ofLp_eq]]
  calc |⟪u, M.toEuclideanLin v⟫| ≤ ‖u‖ * ‖M.toEuclideanLin v‖ := abs_real_inner_le_norm u _
    _ ≤ ‖u‖ * (‖M‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le M v) (norm_nonneg u)
    _ = ‖M‖ * ‖u‖ * ‖v‖ := by ring

lemma frobenius_norm_sq_eq {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    ‖M‖ ^ 2 = ∑ i : Fin p, ∑ j : Fin q, |M i j| ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp [Real.norm_eq_abs]

lemma matrix_entry_abs_le_norm {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (r : Fin p) (s : Fin q) : |M r s| ≤ ‖M‖ := by
  have hsq : |M r s| ^ 2 ≤ ‖M‖ ^ 2 := by
    rw [frobenius_norm_sq_eq]
    exact (Finset.single_le_sum (f := fun j ↦ |M r j| ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ s)).trans (Finset.single_le_sum (f := fun i ↦ ∑ j, |M i j| ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r))
  exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg M)).mp hsq

lemma matrix_norm_le_card_mul_entry {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) {B : ℝ}
    (hB : 0 ≤ B) (hM : ∀ r s, |M r s| ≤ B) : ‖M‖ ≤ (Fintype.card (Fin p) : ℝ) * B := by
  have hsq : ‖M‖ ^ 2 ≤ ((Fintype.card (Fin p) : ℝ) * B) ^ 2 := by
    rw [frobenius_norm_sq_eq]
    calc ∑ r : Fin p, ∑ s : Fin p, |M r s| ^ 2
        ≤ ∑ _r : Fin p, ∑ _s : Fin p, B ^ 2 := Finset.sum_le_sum fun r _ ↦
          Finset.sum_le_sum fun s _ ↦ pow_le_pow_left₀ (abs_nonneg _) (hM r s) 2
      _ = ((Fintype.card (Fin p) : ℝ) * B) ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

lemma frobenius_norm_vecMulVec_self_eq {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) :
    ‖Matrix.vecMulVec v.ofLp v.ofLp‖ = ‖v‖ ^ 2 := by
  have hsq : ‖Matrix.vecMulVec v.ofLp v.ofLp‖ ^ 2 = (‖v‖ ^ 2) ^ 2 := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    simp only [Real.rpow_two]
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp only [Matrix.vecMulVec_apply, Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.mul_sum]
    have hv2 : ∑ i : Fin p, v.ofLp i ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    rw [← Finset.sum_mul, hv2]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (sq_nonneg ‖v‖)).mp hsq

lemma isLittleOInProb_sum {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] {f : ι → (n : ℕ) → Ω n → E} (hf : ∀ j : ι, IsLittleOInProb P (f j)) :
    IsLittleOInProb P (fun n ω ↦ ∑ j : ι, f j n ω) := by
  classical
  suffices hs : ∀ s : Finset ι, IsLittleOInProb P (fun n ω ↦ ∑ j ∈ s, f j n ω) from hs Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simpa using (IsLittleOInProb.zero : IsLittleOInProb P (fun (_ : ℕ) (_ : _) ↦ (0 : E)))
  | insert j s' hj ih => simpa [Finset.sum_insert hj] using (hf j).add ih

lemma isBigOInProb_sum {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] {f : ι → (n : ℕ) → Ω n → E} (hf : ∀ j : ι, IsBigOInProb P (f j)) :
    IsBigOInProb P (fun n ω ↦ ∑ j : ι, f j n ω) := by
  classical
  suffices hs : ∀ s : Finset ι, IsBigOInProb P (fun n ω ↦ ∑ j ∈ s, f j n ω) from hs Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simpa using (IsBigOInProb.const (0 : E) : IsBigOInProb P (fun _ _ ↦ (0 : E)))
  | insert j s' hj ih => simpa [Finset.sum_insert hj] using (hf j).add ih

lemma isBigOInProb_const_add_of_isLittleOInProb {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {E : Type*} [NormedAddCommGroup E]
    {X : (n : ℕ) → Ω n → E} {c : E} (hX : IsLittleOInProb P (fun n ω ↦ X n ω - c)) :
    IsBigOInProb P X :=
  ((IsBigOInProb.of_isLittleOInProb hX).add (IsBigOInProb.const c)).congr_ae_eventually
    (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ sub_add_cancel _ _)

lemma isBigOInProb_matrix_mul {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {p q r : ℕ}
    {A : (n : ℕ) → Ω n → Matrix (Fin p) (Fin q) ℝ} {B : (n : ℕ) → Ω n → Matrix (Fin q) (Fin r) ℝ}
    (hA : IsBigOInProb P A) (hB : IsBigOInProb P B) :
    IsBigOInProb P (fun n ω ↦ A n ω * B n ω) :=
  ((isBigOInProb_norm_iff.mpr hA).mul (isBigOInProb_norm_iff.mpr hB)).of_norm_le zero_le_one
    (Eventually.of_forall fun n ω ↦ by
      rw [one_mul, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact Matrix.frobenius_norm_mul _ _)

lemma isBigOInProb_matrix_transpose {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} {p q : ℕ} {A : (n : ℕ) → Ω n → Matrix (Fin p) (Fin q) ℝ}
    (hA : IsBigOInProb P A) : IsBigOInProb P (fun n ω ↦ (A n ω)ᵀ) := by
  simpa only [isBigOInProb_iff, Matrix.frobenius_norm_transpose] using hA

lemma isBigOInProb_matrix_entry {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {p q : ℕ}
    {A : (n : ℕ) → Ω n → Matrix (Fin p) (Fin q) ℝ} (k : Fin p) (a : Fin q)
    (hA : IsBigOInProb P A) : IsBigOInProb P (fun n ω ↦ A n ω k a) :=
  (isBigOInProb_norm_iff.mpr hA).of_norm_le zero_le_one (Eventually.of_forall fun n ω ↦ by
    rw [one_mul, Real.norm_eq_abs, Real.norm_of_nonneg (norm_nonneg _)]
    exact matrix_entry_abs_le_norm (A n ω) k a)

lemma isBigOInProb_sqrt_matrix_mul_sub {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {p q r : ℕ}
    {A : ℕ → Ω → Matrix (Fin p) (Fin q) ℝ} {A₀ : Matrix (Fin p) (Fin q) ℝ}
    {B : ℕ → Ω → Matrix (Fin q) (Fin r) ℝ} {B₀ : Matrix (Fin q) (Fin r) ℝ}
    (hA : IsBigOInProb (fun _ : ℕ ↦ P) (fun n ω ↦ Real.sqrt n • (A n ω - A₀)))
    (hB_big : IsBigOInProb (fun _ : ℕ ↦ P) B)
    (hB : IsBigOInProb (fun _ : ℕ ↦ P) (fun n ω ↦ Real.sqrt n • (B n ω - B₀))) :
    IsBigOInProb (fun _ : ℕ ↦ P) (fun n ω ↦ Real.sqrt n • (A n ω * B n ω - A₀ * B₀)) := by
  refine ((isBigOInProb_matrix_mul hA hB_big).add
    (isBigOInProb_matrix_mul (IsBigOInProb.const A₀) hB)).congr_ae_eventually
      (Eventually.of_forall fun n ↦ Eventually.of_forall fun ω ↦ ?_)
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

lemma isBigOInProb_toEuclideanLin {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {p q : ℕ}
    {M : (n : ℕ) → Ω n → Matrix (Fin p) (Fin q) ℝ} (v : EuclideanSpace ℝ (Fin q))
    (hM : IsBigOInProb P M) : IsBigOInProb P (fun n ω ↦ (M n ω).toEuclideanLin v) :=
  (isBigOInProb_norm_iff.mpr hM).of_norm_le (norm_nonneg v) (Eventually.of_forall fun n ω ↦ by
    rw [Real.norm_of_nonneg (norm_nonneg _), mul_comm ‖v‖]; exact norm_toEuclideanLin_le _ v)

lemma isLittleOInProb_toEuclideanLin {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {p q : ℕ}
    {M : (n : ℕ) → Ω n → Matrix (Fin p) (Fin q) ℝ} (v : EuclideanSpace ℝ (Fin q))
    (hM : IsLittleOInProb P M) : IsLittleOInProb P (fun n ω ↦ (M n ω).toEuclideanLin v) :=
  (isLittleOInProb_norm_iff.mpr hM).of_norm_le (norm_nonneg v) (Eventually.of_forall fun n ω ↦ by
    rw [Real.norm_of_nonneg (norm_nonneg _), mul_comm ‖v‖]; exact norm_toEuclideanLin_le _ v)

lemma isBigOInProb_dotProduct_mulVec {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {p : ℕ}
    {M : (n : ℕ) → Ω n → Matrix (Fin p) (Fin p) ℝ} (u v : EuclideanSpace ℝ (Fin p))
    (hM : IsBigOInProb P M) : IsBigOInProb P (fun n ω ↦ u.ofLp ⬝ᵥ (M n ω).mulVec v.ofLp) :=
  (isBigOInProb_norm_iff.mpr hM).of_norm_le (mul_nonneg (norm_nonneg u) (norm_nonneg v))
    (Eventually.of_forall fun n ω ↦ by
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (norm_nonneg _)]
      nlinarith [abs_dotProduct_mulVec_le u v (M n ω)])

lemma isLittleOInProb_dotProduct_mulVec {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {p : ℕ}
    {M : (n : ℕ) → Ω n → Matrix (Fin p) (Fin p) ℝ} (u v : EuclideanSpace ℝ (Fin p))
    (hM : IsLittleOInProb P M) : IsLittleOInProb P (fun n ω ↦ u.ofLp ⬝ᵥ (M n ω).mulVec v.ofLp) :=
  (isLittleOInProb_norm_iff.mpr hM).of_norm_le (mul_nonneg (norm_nonneg u) (norm_nonneg v))
    (Eventually.of_forall fun n ω ↦ by
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (norm_nonneg _)]
      nlinarith [abs_dotProduct_mulVec_le u v (M n ω)])

lemma measurable_posDefInvSqrt_sampleCovMatrix {p n : ℕ} :
    Measurable (fun x : Fin n → EuclideanSpace ℝ (Fin p) ↦ posDefInvSqrt (sampleCovMatrix x)) := by
  have hcov_cfc : (fun x : Fin n → EuclideanSpace ℝ (Fin p) ↦ covSqrt (sampleCovMatrix x)) =
      fun x ↦ cfc Real.sqrt (sampleCovMatrix x) := by
    funext x
    have hpsd := posSemidef_sampleCovMatrix x
    have hcfc : (cfc Real.sqrt (sampleCovMatrix x)).PosSemidef := by
      rw [← cfcₙ_eq_cfc, ← CFC.sqrt_eq_real_sqrt _ hpsd.nonneg]
      exact Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
    have hsq : cfc Real.sqrt (sampleCovMatrix x) * cfc Real.sqrt (sampleCovMatrix x) =
        sampleCovMatrix x := by
      rw [← cfcₙ_eq_cfc, ← CFC.sqrt_eq_real_sqrt _ hpsd.nonneg]
      exact CFC.sqrt_mul_sqrt_self _ hpsd.nonneg
    exact ((hpsd.eq_covSqrt_iff hcfc).mpr hsq).symm
  have hfun : (fun x : Fin n → EuclideanSpace ℝ (Fin p) ↦ posDefInvSqrt (sampleCovMatrix x)) =
      fun x ↦ (cfc Real.sqrt (sampleCovMatrix x))⁻¹ := by
    funext x
    rw [posDefInvSqrt_def, ← congrFun hcov_cfc x]
  rw [hfun]
  exact TauCeti.measurable_matrix_inv.comp
    ((TauCeti.measurable_matrix_cfc Real.continuous_sqrt).comp measurable_sampleCovMatrix)

lemma measurable_matrix_apply_euclidean {p n : ℕ}
    {M : (Fin n → EuclideanSpace ℝ (Fin p)) → Matrix (Fin p) (Fin p) ℝ}
    {v : (Fin n → EuclideanSpace ℝ (Fin p)) → EuclideanSpace ℝ (Fin p)}
    (hM : Measurable M) (hv : Measurable v) :
    Measurable (fun x ↦ (M x).toEuclideanLin (v x)) := by
  have hfun : (fun x ↦ (M x).toEuclideanLin (v x)) =
      fun x ↦ WithLp.toLp 2 (fun r ↦ ∑ j : Fin p, M x r j * (v x).ofLp j) := by
    ext x r
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [hfun]
  refine (WithLp.measurable_toLp 2 (Fin p → ℝ)).comp (Measurable.of_eval fun r ↦ ?_)
  exact Finset.measurable_sum Finset.univ fun j _ ↦
    ((measurable_pi_apply j).comp ((measurable_pi_apply r).comp hM)).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).measurable.comp hv)

lemma measurable_whitenSample {p n : ℕ} :
    Measurable (whitenSample :
      (Fin n → EuclideanSpace ℝ (Fin p)) → Fin n → EuclideanSpace ℝ (Fin p)) := by
  refine Measurable.of_eval fun i ↦ ?_
  have hdiff : Measurable (fun x : Fin n → EuclideanSpace ℝ (Fin p) ↦ x i - sampleMeanVec x) :=
    (measurable_pi_apply i).sub measurable_sampleMeanVec
  exact measurable_matrix_apply_euclidean measurable_posDefInvSqrt_sampleCovMatrix hdiff

lemma measurable_whiteningEstimator {p n : ℕ}
    {uhat : (Fin n → EuclideanSpace ℝ (Fin p)) → EuclideanSpace ℝ (Fin p)}
    (huhat : Measurable uhat) :
    Measurable (whiteningEstimator uhat) :=
  measurable_matrix_apply_euclidean measurable_posDefInvSqrt_sampleCovMatrix
    (huhat.comp measurable_whitenSample)

lemma posDefInvSqrt_eq_zero_of_posSemidef_not_posDef {p : ℕ}
    {C : Matrix (Fin p) (Fin p) ℝ} (hC_psd : C.PosSemidef) (hC_npd : ¬ C.PosDef) :
    posDefInvSqrt C = 0 := by
  have hS_psd : (covSqrt C).PosSemidef := posSemidef_covSqrt C
  have hdet0 : (covSqrt C).det = 0 := by
    by_contra hdet
    have hS_pd : (covSqrt C).PosDef := (hS_psd.posDef_iff_det_ne_zero).mpr hdet
    have hS_unit : IsUnit (covSqrt C) := hS_pd.isUnit
    have hS_star : star (covSqrt C) = covSqrt C := by
      rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, (isSymm_covSqrt C).eq]
    have hC_eq : C = covSqrt C * (1 : Matrix (Fin p) (Fin p) ℝ) * star (covSqrt C) := by
      rw [Matrix.mul_one, hS_star, hC_psd.covSqrt_mul_self]
    exact hC_npd
      (hC_eq ▸ (Matrix.IsUnit.posDef_star_right_conjugate_iff hS_unit).mpr Matrix.PosDef.one)
  rw [posDefInvSqrt_def, Matrix.nonsing_inv_apply_not_isUnit _ (by simp [hdet0])]

lemma whiteningEstimator_isSampleAffineEquivariant {p n : ℕ}
    {uhat : (Fin n → EuclideanSpace ℝ (Fin p)) → EuclideanSpace ℝ (Fin p)}
    (huhat : IsSampleOrthEquivariant uhat) :
    IsSampleAffineEquivariant (whiteningEstimator uhat) := by
  intro x A hA b
  by_cases hC : (sampleCovMatrix x).PosDef
  · exact whiteningEstimator_affineEquivariant huhat x hC hA b
  · have hCx_zero : posDefInvSqrt (sampleCovMatrix x) = 0 :=
      posDefInvSqrt_eq_zero_of_posSemidef_not_posDef (posSemidef_sampleCovMatrix x) hC
    have hcov_aff := sampleCovMatrix_affine x A b
    have hCy_psd : (sampleCovMatrix (fun i ↦ Aᵀ.toEuclideanLin (x i) + b)).PosSemidef :=
      posSemidef_sampleCovMatrix _
    have hCy_npd : ¬ (sampleCovMatrix (fun i ↦ Aᵀ.toEuclideanLin (x i) + b)).PosDef := by
      intro hCy_pd
      rw [hcov_aff] at hCy_pd
      have hA_inv_unit : IsUnit (A⁻¹)ᵀ := by
        rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, Matrix.det_nonsing_inv,
          Ring.inverse_eq_inv]
        exact ((Matrix.isUnit_iff_isUnit_det A).mp hA).inv
      have hstar : star ((A⁻¹)ᵀ) = A⁻¹ := by
        rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, transpose_transpose]
      have hAt_inv : (A⁻¹)ᵀ * Aᵀ = 1 := by
        rw [← Matrix.transpose_mul,
          Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det A).mp hA), Matrix.transpose_one]
      have hCx_eq : sampleCovMatrix x =
          (A⁻¹)ᵀ * (Aᵀ * sampleCovMatrix x * A) * star ((A⁻¹)ᵀ) := by
        rw [hstar, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hAt_inv, Matrix.one_mul,
          Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det A).mp hA),
          Matrix.mul_one]
      exact hC (hCx_eq ▸ (Matrix.IsUnit.posDef_star_right_conjugate_iff hA_inv_unit).mpr hCy_pd)
    have hCy_zero : posDefInvSqrt (sampleCovMatrix (fun i ↦ Aᵀ.toEuclideanLin (x i) + b)) = 0 :=
      posDefInvSqrt_eq_zero_of_posSemidef_not_posDef hCy_psd hCy_npd
    rw [whiteningEstimator_def, whiteningEstimator_def, hCx_zero, hCy_zero]
    simp

lemma isSymm_posDefInvSqrt_of_posSemidef {p : ℕ} {C : Matrix (Fin p) (Fin p) ℝ} :
    (posDefInvSqrt C).IsSymm := by
  rw [posDefInvSqrt_def, Matrix.IsSymm, Matrix.transpose_nonsing_inv, (isSymm_covSqrt C).eq]

lemma isLittleOInProb_lln_of_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {Y : ℕ → Ω → E}
    (hint : Integrable (Y 0) P) (hindep : iIndepFun Y P)
    (hident : ∀ k, IdentDistrib (Y k) (Y 0) P P) :
    IsLittleOInProb (fun _ : ℕ ↦ P)
      (fun n ω ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, Y k ω - ∫ ω', Y 0 ω' ∂P) := by
  have hae : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, Y k ω -
      ∫ ω', Y 0 ω' ∂P) atTop (𝓝 0) := by
    have hpair : Pairwise (fun i j ↦ IndepFun (Y i) (Y j) P) :=
      fun _ _ hij ↦ hindep.indepFun hij
    have hlln := ProbabilityTheory.strong_law_ae Y hint hpair hident
    filter_upwards [hlln] with ω hω
    simpa only [sub_self] using hω.sub_const (∫ ω', Y 0 ω' ∂P)
  refine IsLittleOInProb.of_tendsto_ae (fun n ↦ ?_) hae
  have hsum : AEMeasurable (fun ω ↦ ∑ k ∈ Finset.range n, Y k ω) P :=
    Finset.aemeasurable_fun_sum (Finset.range n) fun k _ ↦ (hident k).aemeasurable_fst
  exact ((measurable_const_smul (n : ℝ)⁻¹).comp_aemeasurable hsum).sub_const _

lemma iid_mixture_sample_avg_clt {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hsum : α₁ + α₂ = 1) (m : EuclideanSpace ℝ (Fin p))
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hz : IsIIDGaussianLocationMixture P α₁ α₂ (-α₂ • m) (α₁ • m) 1 z)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ ι) (hf : Measurable f)
    {C : ℝ} {d : ℕ} (hbound : ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖) ^ d) :
    let μ_z := gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i : Fin n, f (z i.1 ω) - ∫ y, f y ∂μ_z))
      atTop id (fun _ : ℕ ↦ P) (multivariateGaussian 0 (TauCeti.covMatrix (μ_z.map f))) := by
  dsimp only; obtain ⟨hz_indep, hz_law⟩ := (isIIDGaussianLocationMixture_iff _ _ _ _ _ _ _).mp hz
  let μ_z := gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1
  have hprob := isProbabilityMeasure_gaussianLocationMixture hα₁ hα₂ hsum (-α₂ • m) (α₁ • m) 1
  let Y : ℕ → Ω → EuclideanSpace ℝ ι := fun k ω ↦ f (z k ω)
  have hmem_μ := memLp_of_norm_le_pow_gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1 2 hf hbound
  have hY_Lp : MemLp (Y 0) 2 P :=
    (memLp_map_measure_iff hf.aestronglyMeasurable (hz_law 0).aemeasurable).mp
      ((hz_law 0).map_eq ▸ hmem_μ)
  have hY_int : ∫ ω', Y 0 ω' ∂P = ∫ y, f y ∂μ_z := by
    dsimp only [μ_z, Y]
    rw [← (hz_law 0).map_eq, integral_map (hz_law 0).aemeasurable hf.aestronglyMeasurable]
  have hmap_eq : P.map (Y 0) = μ_z.map f := by
    change P.map (f ∘ z 0) = _
    rw [← AEMeasurable.map_map_of_aemeasurable hf.aemeasurable (hz_law 0).aemeasurable,
      (hz_law 0).map_eq]
  have hclt := tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
    (hz_indep.comp (fun _ ↦ f) (fun _ ↦ hf)) (fun k ↦ ((hz_law k).identDistrib (hz_law 0)).comp hf)
    hY_Lp (hmap_eq ▸ (HasLaw.id (μ := multivariateGaussian 0 (TauCeti.covMatrix (μ_z.map f)))))
  have hrew : (fun (n : ℕ) ω ↦
      Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i : Fin n, f (z i.1 ω) - ∫ y, f y ∂μ_z)) =
      fun (n : ℕ) ω ↦
        (Real.sqrt n)⁻¹ • (∑ k ∈ Finset.range n, Y k ω - (n : ℝ) • ∫ ω', Y 0 ω' ∂P) := by
    ext n ω j; rw [hY_int]; rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hs : Real.sqrt n ≠ 0 := Real.sqrt_ne_zero'.mpr hn_pos
      have hsq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
      rw [← Fin.sum_univ_eq_sum_range]
      simp only [Y, PiLp.smul_apply, PiLp.sub_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
      field_simp [hs, hn_pos.ne']; rw [hsq]
  rw [hrew, ← hmap_eq]; exact hclt

lemma iid_mixture_sample_avg_isBigOInProb {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hsum : α₁ + α₂ = 1) (m : EuclideanSpace ℝ (Fin p))
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hz : IsIIDGaussianLocationMixture P α₁ α₂ (-α₂ • m) (α₁ • m) 1 z) {ι : Type*} [Fintype ι]
    (f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ ι) (hf : Measurable f)
    {C : ℝ} {d : ℕ} (hbound : ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖) ^ d) :
    let μ_z := gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1
    IsBigOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
      Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i : Fin n, f (z i.1 ω) - ∫ y, f y ∂μ_z)) := by
  classical
  exact IsBigOInProb.of_tendstoInDistribution
    (iid_mixture_sample_avg_clt hα₁ hα₂ hsum m hz f hf hbound)

end SharedUtilities

/-! ### 2. Standardized Sample Moments and `posDefInvSqrt` Sylvester Linearization -/

section StandardizedCovarianceAndInvSqrt

/-- Empirical uncentered second-moment matrix $\hat{\mathbf{C}}_{0,2}(\mathbf{x}) :=
n^{-1} \sum_{i=1}^n \mathbf{x}_i \mathbf{x}_i^\top$. -/
noncomputable def rawSecondMomentMatrix {p n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin p)) : Matrix (Fin p) (Fin p) ℝ :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, Matrix.vecMulVec (x i).ofLp (x i).ofLp

lemma rawSecondMomentMatrix_apply {p n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (r s : Fin p) :
    rawSecondMomentMatrix x r s = (n : ℝ)⁻¹ * ∑ i : Fin n, (x i).ofLp r * (x i).ofLp s := by
  unfold rawSecondMomentMatrix
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, smul_eq_mul]

lemma sampleCovMatrix_eq_rawSecondMomentMatrix_sub {p n : ℕ} (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    sampleCovMatrix x =
      rawSecondMomentMatrix x -
        Matrix.vecMulVec (sampleMeanVec x).ofLp (sampleMeanVec x).ofLp := by
  have hn₀ : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  ext k l
  simp only [sampleCovMatrix_def, rawSecondMomentMatrix, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.sum_apply, Matrix.vecMulVec_apply, PiLp.sub_apply, smul_eq_mul]
  have hsum_r (r : Fin p) : ∑ i : Fin n, x i r = (n : ℝ) * sampleMeanVec x r := by
    rw [sampleMeanVec_apply, ← mul_assoc, mul_inv_cancel₀ hn₀, one_mul]
  have hexp : ∑ i : Fin n, (x i k - sampleMeanVec x k) * (x i l - sampleMeanVec x l) =
      (∑ i : Fin n, x i k * x i l) - (∑ i : Fin n, x i k) * sampleMeanVec x l -
        sampleMeanVec x k * (∑ i : Fin n, x i l) +
        (n : ℝ) * (sampleMeanVec x k * sampleMeanVec x l) := by
    calc ∑ i : Fin n, (x i k - sampleMeanVec x k) * (x i l - sampleMeanVec x l)
        = ∑ i : Fin n, ((x i k * x i l - x i k * sampleMeanVec x l) -
            sampleMeanVec x k * x i l + sampleMeanVec x k * sampleMeanVec x l) :=
          Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (∑ i : Fin n, x i k * x i l) - (∑ i : Fin n, x i k) * sampleMeanVec x l -
            sampleMeanVec x k * (∑ i : Fin n, x i l) +
            (n : ℝ) * (sampleMeanVec x k * sampleMeanVec x l) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
            ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  rw [hexp, hsum_r k, hsum_r l]
  field_simp [hn₀]; ring

lemma std_sampleMeanVec_orders {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hsum : α₁ + α₂ = 1) (m : EuclideanSpace ℝ (Fin p))
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hz : IsIIDGaussianLocationMixture P α₁ α₂ (-α₂ • m) (α₁ • m) 1 z) :
    let zFin : (n : ℕ) → Ω → Fin n → EuclideanSpace ℝ (Fin p) := fun _ ω i ↦ z i.1 ω
    IsBigOInProb (fun _ : ℕ ↦ P) (fun n ω ↦ Real.sqrt n • sampleMeanVec (zFin n ω)) ∧
      IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦ sampleMeanVec (zFin n ω)) ∧
      IsLittleOInProb (fun _ : ℕ ↦ P)
        (fun n ω ↦ Real.sqrt n * ‖sampleMeanVec (zFin n ω)‖ ^ 2) := by
  dsimp only
  have hO := iid_mixture_sample_avg_isBigOInProb hα₁ hα₂ hsum m hz id measurable_id (C := 1)
    (d := 1) fun x ↦ by simp [le_add_of_nonneg_left zero_le_one]
  dsimp only at hO
  simp_rw [id_eq, ← popMeanVec_def, popMeanVec_gaussianLocationMixture_centered hα₁ hα₂ m 1,
    sub_zero, ← sampleMeanVec_def] at hO
  have hr : Tendsto (fun n : ℕ ↦ Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  exact ⟨hO, IsLittleOInProb.of_tendsto_atTop_smul_isBigOInProb hr hO,
    IsLittleOInProb.mul_norm_sq_of_tendsto_atTop_smul_isBigOInProb hr hO⟩

lemma std_rawSecondMomentMatrix_orders {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hsum : α₁ + α₂ = 1) (m : EuclideanSpace ℝ (Fin p))
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hz : IsIIDGaussianLocationMixture P α₁ α₂ (-α₂ • m) (α₁ • m) 1 z) :
    let C₂ := popCovMatrix (gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1)
    let zFin : (n : ℕ) → Ω → Fin n → EuclideanSpace ℝ (Fin p) := fun _ ω i ↦ z i.1 ω
    IsBigOInProb (fun _ : ℕ ↦ P) (fun n ω ↦ Real.sqrt n • (rawSecondMomentMatrix (zFin n ω) - C₂)) ∧
      IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦ rawSecondMomentMatrix (zFin n ω) - C₂) ∧
      IsBigOInProb (fun _ : ℕ ↦ P) (fun n ω ↦ rawSecondMomentMatrix (zFin n ω)) := by
  dsimp only
  let C₂ := popCovMatrix (gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1)
  let zFin : (n : ℕ) → Ω → Fin n → EuclideanSpace ℝ (Fin p) := fun _ ω i ↦ z i.1 ω
  have ⟨hzbar_O, hzbar_o, hzbar2_o⟩ := std_sampleMeanVec_orders hα₁ hα₂ hsum m hz
  have ⟨hcov_O, _⟩ := sampleCovMatrix_std_isBigOInProb hα₁ hα₂ hsum m hz
  have hzz_sqrt_o : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦ Real.sqrt n •
      Matrix.vecMulVec (sampleMeanVec (zFin n ω)).ofLp (sampleMeanVec (zFin n ω)).ofLp) := by
    refine hzbar2_o.of_norm_le zero_le_one (Eventually.of_forall fun n ω ↦ ?_)
    rw [one_mul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)),
      frobenius_norm_vecMulVec_self_eq]
  have hrawC2_O : IsBigOInProb (fun _ : ℕ ↦ P)
      (fun n ω ↦ Real.sqrt n • (rawSecondMomentMatrix (zFin n ω) - C₂)) := by
    refine (hcov_O.add (IsBigOInProb.of_isLittleOInProb hzz_sqrt_o)).congr_ae_eventually
      ((eventually_ge_atTop 1).mono fun n hn ↦ Eventually.of_forall fun ω ↦ ?_)
    have h0 := sampleCovMatrix_eq_rawSecondMomentMatrix_sub hn (zFin n ω)
    change Real.sqrt n • (sampleCovMatrix (zFin n ω) - C₂) +
        Real.sqrt n • Matrix.vecMulVec _ _ = _
    rw [h0, ← smul_add]; congr 1; abel
  have hrawC2_o := IsLittleOInProb.of_tendsto_atTop_smul_isBigOInProb
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) hrawC2_O
  exact ⟨hrawC2_O, hrawC2_o, isBigOInProb_const_add_of_isLittleOInProb hrawC2_o⟩

/-- Closed-form inverse Sylvester map
$\mathbf{Y} \mapsto \{2(\Delta^{-1} + 1)\}^{-1}(\mathbf{Y} + \Delta^{-1}
\mathbf{A}_0 \mathbf{Y} \mathbf{A}_0)$ for rank-one perturbations of $\mathbf{I}_p$
(`Lemma \ref{lem:kronecker_sum_inverse}`). -/
noncomputable def sylvesterInvRankOne {p : ℕ}
    (A₀ : Matrix (Fin p) (Fin p) ℝ) (Δ : ℝ) :
    Matrix (Fin p) (Fin p) ℝ →ₗ[ℝ] Matrix (Fin p) (Fin p) ℝ where
  toFun Y := (2 * (Δ⁻¹ + 1))⁻¹ • (Y + Δ⁻¹ • (A₀ * Y * A₀))
  map_add' X Y := by
    simp only [Matrix.mul_add, Matrix.add_mul, smul_add]
    abel
  map_smul' c Y := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_smul, RingHom.id_apply]
    ring_nf

lemma sylvesterInvRankOne_apply {p : ℕ} (A₀ : Matrix (Fin p) (Fin p) ℝ) (Δ : ℝ)
    (Y : Matrix (Fin p) (Fin p) ℝ) :
    sylvesterInvRankOne A₀ Δ Y = (2 * (Δ⁻¹ + 1))⁻¹ • (Y + Δ⁻¹ • (A₀ * Y * A₀)) := by
  unfold sylvesterInvRankOne; rfl

/-- First-order derivative of $\mathbf{C} \mapsto \mathbf{C}^{-1/2}$ at $\mathbf{C}_2$ via
`sylvesterInvRankOne`: $\mathbf{Y} \mapsto -\mathrm{sylvesterInvRankOne}(\mathbf{A}_0, \Delta)
(\mathbf{A}_0 \mathbf{Y} \mathbf{A}_0)$. -/
noncomputable def sylvesterLinA {p : ℕ}
    (A₀ : Matrix (Fin p) (Fin p) ℝ) (Δ : ℝ) :
    Matrix (Fin p) (Fin p) ℝ →ₗ[ℝ] Matrix (Fin p) (Fin p) ℝ where
  toFun Y := -sylvesterInvRankOne A₀ Δ (A₀ * Y * A₀)
  map_add' X Y := by
    simp only [Matrix.mul_add, Matrix.add_mul, map_add, neg_add]
  map_smul' c Y := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, map_smul, RingHom.id_apply, smul_neg]

lemma sylvesterLinA_apply {p : ℕ} (A₀ : Matrix (Fin p) (Fin p) ℝ) (Δ : ℝ)
    (Y : Matrix (Fin p) (Fin p) ℝ) :
    sylvesterLinA A₀ Δ Y = -sylvesterInvRankOne A₀ Δ (A₀ * Y * A₀) := by
  unfold sylvesterLinA; rfl

/-- First-order derivative of $\mathbf{C} \mapsto \mathbf{C}^{-1}$ at $\mathbf{C}_2$ induced by
`sylvesterLinA`: $\mathbf{Y} \mapsto \mathbf{A}_0 T_A(\mathbf{Y}) + T_A(\mathbf{Y})
\mathbf{A}_0$. -/
noncomputable def sylvesterLinA2 {p : ℕ}
    (A₀ : Matrix (Fin p) (Fin p) ℝ) (Δ : ℝ) :
    Matrix (Fin p) (Fin p) ℝ →ₗ[ℝ] Matrix (Fin p) (Fin p) ℝ where
  toFun Y := A₀ * sylvesterLinA A₀ Δ Y + sylvesterLinA A₀ Δ Y * A₀
  map_add' X Y := by
    simp only [map_add, Matrix.mul_add, Matrix.add_mul]; abel
  map_smul' c Y := by
    simp only [map_smul, Matrix.mul_smul, Matrix.smul_mul, smul_add, RingHom.id_apply]

lemma sylvesterLinA2_apply {p : ℕ} (A₀ : Matrix (Fin p) (Fin p) ℝ) (Δ : ℝ)
    (Y : Matrix (Fin p) (Fin p) ℝ) :
    sylvesterLinA2 A₀ Δ Y = A₀ * sylvesterLinA A₀ Δ Y + sylvesterLinA A₀ Δ Y * A₀ := by
  unfold sylvesterLinA2; rfl

private lemma norm_sylvesterInvRankOne_le {p : ℕ} (A₀ : Matrix (Fin p) (Fin p) ℝ) {Δ : ℝ}
    (hΔ : 0 < Δ) (X : Matrix (Fin p) (Fin p) ℝ) :
    ‖sylvesterInvRankOne A₀ Δ X‖ ≤
      ((2 * (Δ⁻¹ + 1))⁻¹ * (1 + Δ⁻¹ * ‖A₀‖ ^ 2)) * ‖X‖ := by
  have hc1 : 0 ≤ (2 * (Δ⁻¹ + 1))⁻¹ := by positivity
  have hc2 : 0 ≤ Δ⁻¹ := by positivity
  rw [sylvesterInvRankOne_apply, norm_smul, Real.norm_of_nonneg hc1]
  have htri : ‖X + Δ⁻¹ • (A₀ * X * A₀)‖ ≤ ‖X‖ + Δ⁻¹ * (‖A₀‖ ^ 2 * ‖X‖) := by
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, Real.norm_of_nonneg hc2]
    refine mul_le_mul_of_nonneg_left ?_ hc2
    calc ‖A₀ * X * A₀‖ ≤ ‖A₀ * X‖ * ‖A₀‖ := Matrix.frobenius_norm_mul _ _
      _ ≤ (‖A₀‖ * ‖X‖) * ‖A₀‖ := mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _)
          (norm_nonneg _)
      _ = ‖A₀‖ ^ 2 * ‖X‖ := by ring
  nlinarith

private lemma norm_sylvesterLinA_le {p : ℕ} (A₀ : Matrix (Fin p) (Fin p) ℝ) {Δ : ℝ}
    (hΔ : 0 < Δ) (X : Matrix (Fin p) (Fin p) ℝ) :
    ‖sylvesterLinA A₀ Δ X‖ ≤
      ((2 * (Δ⁻¹ + 1))⁻¹ * (1 + Δ⁻¹ * ‖A₀‖ ^ 2) * ‖A₀‖ ^ 2) * ‖X‖ := by
  rw [sylvesterLinA_apply, norm_neg]
  have h1 := norm_sylvesterInvRankOne_le A₀ hΔ (A₀ * X * A₀)
  have h2 : ‖A₀ * X * A₀‖ ≤ ‖A₀‖ ^ 2 * ‖X‖ := by
    calc ‖A₀ * X * A₀‖ ≤ ‖A₀ * X‖ * ‖A₀‖ := Matrix.frobenius_norm_mul _ _
      _ ≤ (‖A₀‖ * ‖X‖) * ‖A₀‖ := mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _)
          (norm_nonneg _)
      _ = ‖A₀‖ ^ 2 * ‖X‖ := by ring
  have hc : 0 ≤ (2 * (Δ⁻¹ + 1))⁻¹ * (1 + Δ⁻¹ * ‖A₀‖ ^ 2) := by positivity
  calc ‖sylvesterInvRankOne A₀ Δ (A₀ * X * A₀)‖
      ≤ ((2 * (Δ⁻¹ + 1))⁻¹ * (1 + Δ⁻¹ * ‖A₀‖ ^ 2)) * ‖A₀ * X * A₀‖ := h1
    _ ≤ ((2 * (Δ⁻¹ + 1))⁻¹ * (1 + Δ⁻¹ * ‖A₀‖ ^ 2)) * (‖A₀‖ ^ 2 * ‖X‖) :=
        mul_le_mul_of_nonneg_left h2 hc
    _ = ((2 * (Δ⁻¹ + 1))⁻¹ * (1 + Δ⁻¹ * ‖A₀‖ ^ 2) * ‖A₀‖ ^ 2) * ‖X‖ := by ring

lemma norm_sylvesterLinA2_le {p : ℕ} (A₀ : Matrix (Fin p) (Fin p) ℝ) {Δ : ℝ}
    (hΔ : 0 < Δ) (X : Matrix (Fin p) (Fin p) ℝ) :
    ‖sylvesterLinA2 A₀ Δ X‖ ≤
      (2 * ‖A₀‖ * ((2 * (Δ⁻¹ + 1))⁻¹ * (1 + Δ⁻¹ * ‖A₀‖ ^ 2) * ‖A₀‖ ^ 2)) * ‖X‖ := by
  rw [sylvesterLinA2_apply]
  have hA := norm_sylvesterLinA_le A₀ hΔ X
  have h1 : ‖A₀ * sylvesterLinA A₀ Δ X‖ ≤ ‖A₀‖ * ‖sylvesterLinA A₀ Δ X‖ :=
    Matrix.frobenius_norm_mul _ _
  have h2 : ‖sylvesterLinA A₀ Δ X * A₀‖ ≤ ‖sylvesterLinA A₀ Δ X‖ * ‖A₀‖ :=
    Matrix.frobenius_norm_mul _ _
  calc ‖A₀ * sylvesterLinA A₀ Δ X + sylvesterLinA A₀ Δ X * A₀‖
      ≤ ‖A₀ * sylvesterLinA A₀ Δ X‖ + ‖sylvesterLinA A₀ Δ X * A₀‖ := norm_add_le _ _
    _ ≤ 2 * ‖A₀‖ * ‖sylvesterLinA A₀ Δ X‖ := by linarith
    _ ≤ 2 * ‖A₀‖ * (((2 * (Δ⁻¹ + 1))⁻¹ * (1 + Δ⁻¹ * ‖A₀‖ ^ 2) * ‖A₀‖ ^ 2) * ‖X‖) :=
        mul_le_mul_of_nonneg_left hA (by positivity)
    _ = (2 * ‖A₀‖ * ((2 * (Δ⁻¹ + 1))⁻¹ * (1 + Δ⁻¹ * ‖A₀‖ ^ 2) * ‖A₀‖ ^ 2)) * ‖X‖ := by ring

private lemma sylvesterInvRankOne_sylvester {p : ℕ}
    {S₀ A₀ : Matrix (Fin p) (Fin p) ℝ} {Δ : ℝ} (hΔ : 0 < Δ)
    (hAS : A₀ * S₀ = 1) (hSA : S₀ * A₀ = 1) (hsum : S₀ + Δ⁻¹ • A₀ = (1 + Δ⁻¹) • 1)
    (X : Matrix (Fin p) (Fin p) ℝ) :
    sylvesterInvRankOne A₀ Δ (S₀ * X + X * S₀) = X := by
  have hden : 2 * (Δ⁻¹ + 1) ≠ 0 := by positivity
  rw [sylvesterInvRankOne_apply]
  have hinner :
      S₀ * X + X * S₀ + Δ⁻¹ • (A₀ * (S₀ * X + X * S₀) * A₀) =
        (2 * (Δ⁻¹ + 1)) • X := by
    calc S₀ * X + X * S₀ + Δ⁻¹ • (A₀ * (S₀ * X + X * S₀) * A₀)
        = S₀ * X + X * S₀ + Δ⁻¹ • (((A₀ * S₀) * X) * A₀ + A₀ * (X * (S₀ * A₀))) := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = S₀ * X + X * S₀ + Δ⁻¹ • (X * A₀ + A₀ * X) := by
          rw [hAS, hSA, Matrix.one_mul, Matrix.mul_one]
      _ = (S₀ + Δ⁻¹ • A₀) * X + X * (S₀ + Δ⁻¹ • A₀) := by
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add]
          abel
      _ = ((1 + Δ⁻¹) • (1 : Matrix (Fin p) (Fin p) ℝ)) * X +
            X * ((1 + Δ⁻¹) • (1 : Matrix (Fin p) (Fin p) ℝ)) := by rw [hsum]
      _ = (2 * (Δ⁻¹ + 1)) • X := by
          simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, ← add_smul]
          congr 1; ring
  rw [hinner, smul_smul, inv_mul_cancel₀ hden, one_smul]

lemma posDefInvSqrt_std_linearization {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hsum : α₁ + α₂ = 1) (m : EuclideanSpace ℝ (Fin p))
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hz : IsIIDGaussianLocationMixture P α₁ α₂ (-α₂ • m) (α₁ • m) 1 z) :
    let β := mixtureBeta α₁ α₂
    let Δ := (Real.sqrt (1 + β * ‖m‖ ^ 2))⁻¹
    let C₂ := popCovMatrix (gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1)
    let A₀ := posDefInvSqrt C₂
    let zFin : (n : ℕ) → Ω → Fin n → EuclideanSpace ℝ (Fin p) := fun _ ω i ↦ z i.1 ω
    IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
        Real.sqrt n • (posDefInvSqrt (sampleCovMatrix (zFin n ω)) - A₀) -
          sylvesterLinA A₀ Δ (Real.sqrt n • (rawSecondMomentMatrix (zFin n ω) - C₂))) ∧
      IsBigOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
        Real.sqrt n • (posDefInvSqrt (sampleCovMatrix (zFin n ω)) - A₀)) := by
  dsimp only
  set β := mixtureBeta α₁ α₂
  set Δ := (Real.sqrt (1 + β * ‖m‖ ^ 2))⁻¹
  set C₂ := popCovMatrix (gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1)
  set A₀ := posDefInvSqrt C₂
  set S₀ := covSqrt C₂
  set T_A := sylvesterLinA A₀ Δ
  set zFin : (n : ℕ) → Ω → Fin n → EuclideanSpace ℝ (Fin p) := fun _ ω i ↦ z i.1 ω
  have hβ : 0 ≤ β := mul_nonneg hα₁ hα₂
  have h1βτ : 0 < 1 + β * ‖m‖ ^ 2 := by positivity
  have hΔ : 0 < Δ := inv_pos.mpr (Real.sqrt_pos.mpr h1βτ)
  have hC₂_eq : C₂ = (1 : Matrix (Fin p) (Fin p) ℝ) + β • Matrix.vecMulVec m.ofLp m.ofLp :=
    cov_x hα₁ hα₂ hsum m Matrix.PosSemidef.one
  have hC₂_pd : C₂.PosDef := hC₂_eq ▸ posDef_one_add_smul_vecMulVec m hβ
  have hS₀_eq : S₀ = 1 + (Δ⁻¹ - 1) • lineProjMatrix m := by
    dsimp only [S₀, Δ]
    rw [hC₂_eq, covSqrt_one_add_smul_vecMulVec m hβ, inv_inv]
  have hA₀_eq : A₀ = 1 + (Δ - 1) • lineProjMatrix m := by
    dsimp only [A₀, Δ]
    rw [hC₂_eq, posDefInvSqrt_one_add_smul_vecMulVec m hβ]
  have hS₀A₀_sum : S₀ + Δ⁻¹ • A₀ = (1 + Δ⁻¹) • 1 := by
    rw [hS₀_eq, hA₀_eq, smul_add, smul_smul]
    have hcoef : Δ⁻¹ - 1 + Δ⁻¹ * (Δ - 1) = 0 := by field_simp [hΔ.ne']; ring
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    linear_combination lineProjMatrix m i j * hcoef
  obtain ⟨δ, hδ_pos, K, hK_pos, hbound⟩ := posDefInvSqrt_sub_sylvester_bound hC₂_pd
  have hcov_O := (sampleCovMatrix_std_isBigOInProb hα₁ hα₂ hsum m hz).1
  have hcov_o := (sampleCovMatrix_std_isBigOInProb hα₁ hα₂ hsum m hz).2
  have hzBar := std_sampleMeanVec_orders hα₁ hα₂ hsum m hz
  have hr : Tendsto (fun n : ℕ ↦ Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hquad_o := IsLittleOInProb.mul_norm_sq_of_tendsto_atTop_smul_isBigOInProb hr hcov_O
  have hdiff_C_o : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
      Real.sqrt n • (sampleCovMatrix (zFin n ω) - rawSecondMomentMatrix (zFin n ω))) := by
    refine hzBar.2.2.of_norm_le zero_le_one ((eventually_ge_atTop 1).mono fun n hn ω ↦ ?_)
    have hcov_id := sampleCovMatrix_eq_rawSecondMomentMatrix_sub hn (zFin n ω)
    rw [hcov_id, sub_sub_cancel_left, smul_neg, norm_neg, norm_smul,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), frobenius_norm_vecMulVec_self_eq, one_mul,
      Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))]
  have hlin_C : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
      Real.sqrt n • (posDefInvSqrt (sampleCovMatrix (zFin n ω)) - A₀) -
        T_A (Real.sqrt n • (sampleCovMatrix (zFin n ω) - C₂))) := by
    rw [isLittleOInProb_def] at hcov_o hquad_o ⊢
    let L_syl := sylvesterInvRankOne A₀ Δ
    let C_syl : ℝ := (2 * (Δ⁻¹ + 1))⁻¹ * (1 + Δ⁻¹ * ‖A₀‖ ^ 2)
    let C_bd : ℝ := C_syl * K + 1
    have hC_syl_nn : 0 ≤ C_syl := by dsimp only [C_syl]; positivity
    have hC_bd_pos : 0 < C_bd := by dsimp only [C_bd]; positivity
    intro ε hε
    have hquad_o' : Tendsto
        (fun n : ℕ ↦ P.real {ω | ε / C_bd ≤ Real.sqrt n * ‖sampleCovMatrix (zFin n ω) - C₂‖ ^ 2})
        atTop (𝓝 0) := by
      have h_eq :
          (fun n : ℕ ↦ P.real {ω | ε / C_bd ≤
            ‖Real.sqrt n * ‖sampleCovMatrix (zFin n ω) - C₂‖ ^ 2‖}) =
          (fun n : ℕ ↦ P.real {ω | ε / C_bd ≤
            Real.sqrt n * ‖sampleCovMatrix (zFin n ω) - C₂‖ ^ 2}) := by
        ext n; congr 1 with ω
        simp only [Set.mem_ofPred_eq,
          Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))]
      rw [← h_eq]
      exact hquad_o (ε / C_bd) (div_pos hε hC_bd_pos)
    have hsum_lim : Tendsto (fun n ↦
        P.real {ω | δ ≤ ‖sampleCovMatrix (zFin n ω) - C₂‖} +
          P.real {ω | ε / C_bd ≤ Real.sqrt n * ‖sampleCovMatrix (zFin n ω) - C₂‖ ^ 2})
        atTop (𝓝 0) := by
      simpa only [add_zero] using (hcov_o δ hδ_pos).add hquad_o'
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hsum_lim
    have hsub :
        {ω | ε ≤ ‖Real.sqrt n • (posDefInvSqrt (sampleCovMatrix (zFin n ω)) - A₀) -
            T_A (Real.sqrt n • (sampleCovMatrix (zFin n ω) - C₂))‖} ⊆
          {ω | δ ≤ ‖sampleCovMatrix (zFin n ω) - C₂‖} ∪
            {ω | ε / C_bd ≤ Real.sqrt n * ‖sampleCovMatrix (zFin n ω) - C₂‖ ^ 2} := by
      intro ω hω
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
      have hR := (hbound (sampleCovMatrix (zFin n ω)) (isSymm_sampleCovMatrix _) hnot.1).2
      set ΔA := posDefInvSqrt (sampleCovMatrix (zFin n ω)) - A₀
      set ΔC := sampleCovMatrix (zFin n ω) - C₂
      have hid : ΔA - T_A ΔC = L_syl (S₀ * ΔA + ΔA * S₀ + A₀ * ΔC * A₀) := by
        have h1 : L_syl (S₀ * ΔA + ΔA * S₀) = ΔA :=
          sylvesterInvRankOne_sylvester hΔ hC₂_pd.posDefInvSqrt_mul_covSqrt
            hC₂_pd.covSqrt_mul_posDefInvSqrt hS₀A₀_sum ΔA
        have h2 : T_A ΔC = -L_syl (A₀ * ΔC * A₀) := sylvesterLinA_apply A₀ Δ ΔC
        rw [map_add, h1, h2, sub_neg_eq_add]
      have hnorm_le : ‖Real.sqrt n • ΔA - T_A (Real.sqrt n • ΔC)‖ ≤
          C_bd * (Real.sqrt n * ‖ΔC‖ ^ 2) := by
        rw [map_smul, ← smul_sub, hid, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        calc Real.sqrt n * ‖L_syl (S₀ * ΔA + ΔA * S₀ + A₀ * ΔC * A₀)‖
            ≤ Real.sqrt n * (C_syl * ‖S₀ * ΔA + ΔA * S₀ + A₀ * ΔC * A₀‖) :=
              mul_le_mul_of_nonneg_left (norm_sylvesterInvRankOne_le A₀ hΔ _) (Real.sqrt_nonneg _)
          _ ≤ Real.sqrt n * (C_syl * (K * ‖ΔC‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hR hC_syl_nn) (Real.sqrt_nonneg _)
          _ = (C_syl * K) * (Real.sqrt n * ‖ΔC‖ ^ 2) := by ring
          _ ≤ C_bd * (Real.sqrt n * ‖ΔC‖ ^ 2) := by dsimp only [C_bd]; gcongr; linarith
      have hlt : C_bd * (Real.sqrt n * ‖ΔC‖ ^ 2) < ε := by
        calc C_bd * (Real.sqrt n * ‖ΔC‖ ^ 2)
            < C_bd * (ε / C_bd) := mul_lt_mul_of_pos_left hnot.2 hC_bd_pos
          _ = ε := mul_div_cancel₀ ε hC_bd_pos.ne'
      exact not_le_of_gt (hnorm_le.trans_lt hlt) hω
    exact (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_union_le _ _)
  have hlin_C02 : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
      Real.sqrt n • (posDefInvSqrt (sampleCovMatrix (zFin n ω)) - A₀) -
        T_A (Real.sqrt n • (rawSecondMomentMatrix (zFin n ω) - C₂))) := by
    have hdiff : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
        T_A (Real.sqrt n • (sampleCovMatrix (zFin n ω) - rawSecondMomentMatrix (zFin n ω)))) :=
      hdiff_C_o.of_norm_le (by positivity)
        (Eventually.of_forall fun _ _ ↦ norm_sylvesterLinA_le A₀ hΔ _)
    refine (hlin_C.add hdiff).congr_eventually (Eventually.of_forall fun n ω ↦ ?_)
    have hrew :
        T_A (Real.sqrt n • (sampleCovMatrix (zFin n ω) - rawSecondMomentMatrix (zFin n ω))) =
        T_A (Real.sqrt n • (sampleCovMatrix (zFin n ω) - C₂)) -
          T_A (Real.sqrt n • (rawSecondMomentMatrix (zFin n ω) - C₂)) := by
      rw [← map_sub, ← smul_sub]
      congr 2; abel
    rw [hrew]
    abel
  have hA_bigO : IsBigOInProb (fun _ : ℕ ↦ P)
      (fun n ω ↦ Real.sqrt n • (posDefInvSqrt (sampleCovMatrix (zFin n ω)) - A₀)) := by
    have hTA_O : IsBigOInProb (fun _ : ℕ ↦ P)
        (fun n ω ↦ T_A (Real.sqrt n • (sampleCovMatrix (zFin n ω) - C₂))) :=
      hcov_O.of_norm_le (by positivity)
        (Eventually.of_forall fun _ _ ↦ norm_sylvesterLinA_le A₀ hΔ _)
    have h1 := (IsBigOInProb.of_isLittleOInProb hlin_C).add hTA_O
    refine h1.congr_ae_eventually (Eventually.of_forall fun n ↦ Eventually.of_forall fun ω ↦ ?_)
    exact sub_add_cancel _ _
  exact ⟨hlin_C02, hA_bigO⟩

lemma posDefInvSqrt_sq_std_linearization {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hsum : α₁ + α₂ = 1) (m : EuclideanSpace ℝ (Fin p))
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hz : IsIIDGaussianLocationMixture P α₁ α₂ (-α₂ • m) (α₁ • m) 1 z) :
    let β := mixtureBeta α₁ α₂
    let Δ := (Real.sqrt (1 + β * ‖m‖ ^ 2))⁻¹
    let C₂ := popCovMatrix (gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1)
    let A₀ := posDefInvSqrt C₂
    let zFin : (n : ℕ) → Ω → Fin n → EuclideanSpace ℝ (Fin p) := fun _ ω i ↦ z i.1 ω
    IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
        Real.sqrt n • (posDefInvSqrt (sampleCovMatrix (zFin n ω)) ^ 2 - A₀ ^ 2) -
          sylvesterLinA2 A₀ Δ (Real.sqrt n • (rawSecondMomentMatrix (zFin n ω) - C₂))) ∧
      IsBigOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
        Real.sqrt n • (posDefInvSqrt (sampleCovMatrix (zFin n ω)) ^ 2 - A₀ ^ 2)) := by
  dsimp only
  set β := mixtureBeta α₁ α₂
  set Δ := (Real.sqrt (1 + β * ‖m‖ ^ 2))⁻¹
  set C₂ := popCovMatrix (gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1)
  set A₀ := posDefInvSqrt C₂
  set zFin : (n : ℕ) → Ω → Fin n → EuclideanSpace ℝ (Fin p) := fun _ ω i ↦ z i.1 ω
  have hβ : 0 ≤ β := mul_nonneg hα₁ hα₂
  have h1βτ : 0 < 1 + β * ‖m‖ ^ 2 := by positivity
  have hΔ : 0 < Δ := inv_pos.mpr (Real.sqrt_pos.mpr h1βτ)
  have hA := posDefInvSqrt_std_linearization hα₁ hα₂ hsum m hz
  have hraw := std_rawSecondMomentMatrix_orders hα₁ hα₂ hsum m hz
  have hA_o := posDefInvSqrt_std_sub_isLittleOInProb hα₁ hα₂ hsum m hz
  have hquad_o : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
      (posDefInvSqrt (sampleCovMatrix (zFin n ω)) - A₀) *
        (Real.sqrt n • (posDefInvSqrt (sampleCovMatrix (zFin n ω)) - A₀))) := by
    have hprod := (isLittleOInProb_norm_iff.mpr hA_o).mul_of_isBigOInProb
      (isBigOInProb_norm_iff.mpr hA.2)
    refine hprod.of_norm_le zero_le_one (Eventually.of_forall fun n ω ↦ ?_)
    rw [one_mul, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact Matrix.frobenius_norm_mul _ _
  have hL_o : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
      A₀ * (Real.sqrt n • (posDefInvSqrt (sampleCovMatrix (zFin n ω)) - A₀) -
          sylvesterLinA A₀ Δ (Real.sqrt n • (rawSecondMomentMatrix (zFin n ω) - C₂))) +
        (Real.sqrt n • (posDefInvSqrt (sampleCovMatrix (zFin n ω)) - A₀) -
          sylvesterLinA A₀ Δ (Real.sqrt n • (rawSecondMomentMatrix (zFin n ω) - C₂))) * A₀) := by
    refine hA.1.of_norm_le (C := 2 * ‖A₀‖) (by positivity) (Eventually.of_forall fun n ω ↦ ?_)
    set E := Real.sqrt n • (posDefInvSqrt (sampleCovMatrix (zFin n ω)) - A₀) -
      sylvesterLinA A₀ Δ (Real.sqrt n • (rawSecondMomentMatrix (zFin n ω) - C₂))
    have h1 : ‖A₀ * E‖ ≤ ‖A₀‖ * ‖E‖ := Matrix.frobenius_norm_mul _ _
    have h2 : ‖E * A₀‖ ≤ ‖E‖ * ‖A₀‖ := Matrix.frobenius_norm_mul _ _
    linarith [norm_add_le (A₀ * E) (E * A₀)]
  have hlin_sq : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
      Real.sqrt n • (posDefInvSqrt (sampleCovMatrix (zFin n ω)) ^ 2 - A₀ ^ 2) -
        sylvesterLinA2 A₀ Δ (Real.sqrt n • (rawSecondMomentMatrix (zFin n ω) - C₂))) := by
    refine (hL_o.add hquad_o).congr_eventually (Eventually.of_forall fun n ω ↦ ?_)
    set A := posDefInvSqrt (sampleCovMatrix (zFin n ω))
    set R := Real.sqrt n • (rawSecondMomentMatrix (zFin n ω) - C₂)
    have hsplit : A ^ 2 - A₀ ^ 2 = A₀ * (A - A₀) + (A - A₀) * A₀ + (A - A₀) * (A - A₀) := by
      simp only [sq, Matrix.mul_sub, Matrix.sub_mul]; abel
    rw [sylvesterLinA2_apply, hsplit, smul_add, smul_add, Matrix.mul_smul]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    abel
  have hA2_bigO : IsBigOInProb (fun _ : ℕ ↦ P)
      (fun n ω ↦ Real.sqrt n • (posDefInvSqrt (sampleCovMatrix (zFin n ω)) ^ 2 - A₀ ^ 2)) := by
    have hTA2_O : IsBigOInProb (fun _ : ℕ ↦ P)
        (fun n ω ↦ sylvesterLinA2 A₀ Δ (Real.sqrt n • (rawSecondMomentMatrix (zFin n ω) - C₂))) :=
      hraw.1.of_norm_le (by positivity)
        (Eventually.of_forall fun _ _ ↦ norm_sylvesterLinA2_le A₀ hΔ _)
    have h1 := (IsBigOInProb.of_isLittleOInProb hlin_sq).add hTA2_O
    refine h1.congr_ae_eventually (Eventually.of_forall fun n ↦ Eventually.of_forall fun ω ↦ ?_)
    exact sub_add_cancel _ _
  exact ⟨hlin_sq, hA2_bigO⟩

end StandardizedCovarianceAndInvSqrt

end Papers.arxiv_2508_02412
