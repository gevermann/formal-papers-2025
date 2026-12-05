module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pravesh K. Kothari, Jeff Xu, "Smooth
   Trade-off for Tensor PCA via Sharp Bounds for Kikuchi Matrices", arXiv:2510.03061,
   https://arxiv.org/abs/2510.03061. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2510_03061.Defs

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.Trace.Pow
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Spectral Norm, Trace Moment, and Moment Bounds Foundations

This module builds the foundational spectral, probabilistic, and combinatorial inequalities used
throughout the formalization of `arXiv:2510.03061`:

## Main results

* `finRotate_val`, `finRotate_val_of_lt`, `finRotate_val_last`: explicit cyclic index formulas
  for `finRotate`.
* `abs_eigenvalue_le_matrixSpectralNorm`, `matrixSpectralNorm_pow_two_mul_le_trace_pow`,
  `trace_pow_two_mul_le_card_mul_matrixSpectralNorm_pow`: exact trace-moment inequalities
  `‖M‖^{2q} ≤ Tr(M^{2q}) ≤ |ι| · ‖M‖^{2q}` for real symmetric matrices (`main.tex:537-539`,
  `main.tex:941-948`).
* `abs_rayleigh_le_matrixSpectralNorm`, `rayleigh_div_le_matrixSpectralNorm`,
  `exists_max_eigenvalue_unit_vec`: Rayleigh quotient bounds and top-eigenvector existence.
* `abs_gaussian_moment_le`, `abs_rademacher_moment_le`: `E[g] = 0`, `E[g^2] = 1`, and
  `|E[g^t]| ≤ (2t)^{t/2}` (`Fact`, `assignmentscheme.tex:92-96`).
* `edgeValue_assignment_complete`: edge-value assignment completeness (`Claim`,
  `assignmentscheme.tex:113-127`) and global-to-step product verification (`Proposition`,
  `assignmentscheme.tex:131-136`).
* `integral_trace_pow_kikuchiEven_eq_sum_walks`,
  `integral_trace_pow_kikuchiOdd_eq_sum_walks`: exact expected trace-walk expansions for even-`r`
  and odd-`r` Kikuchi matrices (`Proposition`, `assignmentscheme.tex:28-35`).
-/

public section

namespace Papers.arxiv_2510_03061

open MeasureTheory ProbabilityTheory
open scoped NNReal Nat symmDiff Matrix

/-- Explicit value formula for `finRotate`: `(finRotate m t).val = t.val + 1` when `t.val + 1 < m`,
and `0` at the final index `t.val + 1 = m`. -/
theorem finRotate_val {m : ℕ} (t : Fin m) :
    (finRotate m t).val = if t.val + 1 < m then t.val + 1 else 0 := by
  cases m with
  | zero => exact t.elim0
  | succ k =>
    by_cases hlast : t = Fin.last k
    · rw [hlast]; simp [Fin.val_last]
    · have hlt : t.val + 1 < k + 1 := by
        have := t.isLt
        have hne : t.val ≠ k := fun hc ↦ hlast (Fin.ext (by simpa [Fin.val_last] using hc))
        omega
      rw [coe_finRotate, ite_eq_right hlast, ite_eq_left hlt]

/-- Non-wrapping step of `finRotate`: if `t.val + 1 < m`, then `(finRotate m t).val = t.val + 1`. -/
theorem finRotate_val_of_lt {m : ℕ} {t : Fin m} (h : t.val + 1 < m) :
    (finRotate m t).val = t.val + 1 := by
  rw [finRotate_val, ite_eq_left h]

/-- Wrapping step of `finRotate`: if `t.val + 1 = m`, then `(finRotate m t).val = 0`. -/
theorem finRotate_val_last {m : ℕ} {t : Fin m} (h : t.val + 1 = m) :
    (finRotate m t).val = 0 := by
  rw [finRotate_val, ite_eq_right (by omega)]

section MatrixSpectral

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For a real symmetric matrix `A`, `‖A‖_{sp} = 0` iff `A = 0`, and in general every eigenvalue
satisfies `|λ_i| ≤ ‖A‖_{sp}`. -/
theorem abs_eigenvalue_le_matrixSpectralNorm {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (i : ι) :
    |hA.eigenvalues i| ≤ matrixSpectralNorm A := by
  have hv : ‖hA.eigenvectorBasis i‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i
  have heig : Matrix.toEuclideanCLM (𝕜 := ℝ) A (hA.eigenvectorBasis i) =
      (hA.eigenvalues i) • hA.eigenvectorBasis i := by
    change ((Matrix.toEuclideanCLM (𝕜 := ℝ) A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)
      (hA.eigenvectorBasis i)) = _
    rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
    exact hA.toEuclideanLin_eigenvectorBasis i
  have hle := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℝ) A)
    (hA.eigenvectorBasis i)
  rw [heig, norm_smul, Real.norm_eq_abs, hv, mul_one, mul_one] at hle
  exact hle

/-- For a real symmetric matrix `A`, `‖A‖_{sp}` is bounded above by `sup_i |λ_i|`, hence equals
the maximum absolute eigenvalue when `ι` is nonempty. -/
theorem matrixSpectralNorm_le_of_forall_abs_eigenvalue_le {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    {C : ℝ} (hC : 0 ≤ C) (heig : ∀ i, |hA.eigenvalues i| ≤ C) :
    matrixSpectralNorm A ≤ C := by
  rw [matrixSpectralNorm_eq_opNorm]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x ↦ ?_
  have hrepr : x = ∑ i, (hA.eigenvectorBasis.repr x i) • hA.eigenvectorBasis i :=
    (hA.eigenvectorBasis.sum_repr x).symm
  have hAx : Matrix.toEuclideanCLM (𝕜 := ℝ) A x =
      ∑ i, (hA.eigenvalues i * hA.eigenvectorBasis.repr x i) • hA.eigenvectorBasis i := by
    conv_lhs => rw [hrepr]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have heig_i : Matrix.toEuclideanCLM (𝕜 := ℝ) A (hA.eigenvectorBasis i) =
        (hA.eigenvalues i) • hA.eigenvectorBasis i := by
      change ((Matrix.toEuclideanCLM (𝕜 := ℝ) A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)
        (hA.eigenvectorBasis i)) = _
      rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
      exact hA.toEuclideanLin_eigenvectorBasis i
    rw [map_smul, heig_i, smul_smul, mul_comm]
  have hnorm_sq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A x‖ ^ 2 =
      ∑ i, (hA.eigenvalues i * hA.eigenvectorBasis.repr x i) ^ 2 := by
    have h1 := hA.eigenvectorBasis.repr.norm_map (Matrix.toEuclideanCLM (𝕜 := ℝ) A x)
    rw [← h1, EuclideanSpace.norm_sq_eq, hAx]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [map_sum, map_smul, OrthonormalBasis.repr_self, Pi.single_apply, Real.norm_eq_abs,
      ← abs_mul]
  have hx_sq : ‖x‖ ^ 2 = ∑ i, (hA.eigenvectorBasis.repr x i) ^ 2 := by
    have := hA.eigenvectorBasis.repr.norm_map x
    rw [← this, EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  have hbound : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A x‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
    rw [hnorm_sq, mul_pow, hx_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [mul_pow]
    have hsq : hA.eigenvalues i ^ 2 ≤ C ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (heig i) 2
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) A x), mul_nonneg hC (norm_nonneg x)]

/-- Every real symmetric matrix on a nonempty finite index type attains its spectral norm at some
eigenvalue `|λ_i| = ‖A‖_{sp}`. -/
theorem exists_abs_eigenvalue_eq_matrixSpectralNorm [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) :
    ∃ i : ι, |hA.eigenvalues i| = matrixSpectralNorm A := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j ↦ |hA.eigenvalues j|)
    Finset.univ_nonempty
  refine ⟨i, le_antisymm (abs_eigenvalue_le_matrixSpectralNorm hA i) ?_⟩
  exact matrixSpectralNorm_le_of_forall_abs_eigenvalue_le hA (abs_nonneg _)
    (fun j ↦ hi j (Finset.mem_univ j))

/-- Trace-moment upper bound on the spectral norm: `‖A‖_{sp}^{2q} ≤ Tr(A^{2q})` for any real
symmetric matrix `A` and any `q ≥ 1` (`main.tex:537-539`). -/
theorem matrixSpectralNorm_pow_two_mul_le_trace_pow {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    {q : ℕ} (hq : 1 ≤ q) :
    matrixSpectralNorm A ^ (2 * q) ≤ (A ^ (2 * q)).trace := by
  rw [hA.trace_pow_eq_sum_eigenvalues_pow]
  by_cases hne : Nonempty ι
  · obtain ⟨i, hi⟩ := exists_abs_eigenvalue_eq_matrixSpectralNorm hA
    calc matrixSpectralNorm A ^ (2 * q)
        = |hA.eigenvalues i| ^ (2 * q) := by rw [hi]
      _ = hA.eigenvalues i ^ (2 * q) := by rw [pow_mul, sq_abs, ← pow_mul]
      _ ≤ ∑ j : ι, hA.eigenvalues j ^ (2 * q) := by
          refine Finset.single_le_sum (f := fun j : ι ↦ hA.eigenvalues j ^ (2 * q))
            (fun j _ ↦ ?_) (Finset.mem_univ i)
          rw [pow_mul]
          exact pow_nonneg (sq_nonneg _) q
  · have hzero : matrixSpectralNorm A = 0 := by
      refine le_antisymm ?_ (matrixSpectralNorm_nonneg A)
      exact matrixSpectralNorm_le_of_forall_abs_eigenvalue_le hA le_rfl (fun i ↦ (hne ⟨i⟩).elim)
    rw [hzero, zero_pow (by omega)]
    simp [Finset.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hne)]

/-- Trace-moment lower bound on the spectral norm: `Tr(A^{2q}) ≤ |ι| · ‖A‖_{sp}^{2q}` for any real
symmetric matrix `A` (`main.tex:941-948`). -/
theorem trace_pow_two_mul_le_card_mul_matrixSpectralNorm_pow {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (q : ℕ) :
    (A ^ (2 * q)).trace ≤ (Fintype.card ι : ℝ) * matrixSpectralNorm A ^ (2 * q) := by
  rw [hA.trace_pow_eq_sum_eigenvalues_pow]
  calc ∑ j : ι, hA.eigenvalues j ^ (2 * q)
      ≤ ∑ _j : ι, matrixSpectralNorm A ^ (2 * q) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have h1 := abs_eigenvalue_le_matrixSpectralNorm hA j
        have h2 : hA.eigenvalues j ^ (2 * q) = |hA.eigenvalues j| ^ (2 * q) := by
          rw [pow_mul, ← sq_abs, ← pow_mul]
        rw [h2]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 (2 * q)
    _ = (Fintype.card ι : ℝ) * matrixSpectralNorm A ^ (2 * q) := by
        simp [Finset.sum_const, nsmul_eq_mul]

/-- Rayleigh quotient lower bound on the spectral norm: for any nonzero vector `v : ι → ℝ`,
`|v ⬝ᵥ (A *ᵥ v)| / (v ⬝ᵥ v) ≤ ‖A‖_{sp}`. -/
theorem abs_rayleigh_le_matrixSpectralNorm (A : Matrix ι ι ℝ) (v : ι → ℝ) :
    |v ⬝ᵥ (A *ᵥ v)| ≤ matrixSpectralNorm A * (v ⬝ᵥ v) := by
  let u : EuclideanSpace ℝ ι := WithLp.toLp 2 v
  have hinner : v ⬝ᵥ (A *ᵥ v) = inner ℝ u (Matrix.toEuclideanCLM (𝕜 := ℝ) A u) := by
    rw [Matrix.inner_toEuclideanCLM]
  have hnorm_sq : ‖u‖ ^ 2 = v ⬝ᵥ v := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, u, Real.norm_eq_abs, sq]
  rw [hinner, ← hnorm_sq]
  calc |inner ℝ u (Matrix.toEuclideanCLM (𝕜 := ℝ) A u)|
      ≤ ‖u‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A u‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖u‖ * (matrixSpectralNorm A * ‖u‖) := by
        gcongr
        exact ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℝ) A) u
    _ = matrixSpectralNorm A * ‖u‖ ^ 2 := by ring

/-- Rayleigh quotient lower bound in division form for nonzero `v`. -/
theorem rayleigh_div_le_matrixSpectralNorm (A : Matrix ι ι ℝ) {v : ι → ℝ} (hv : 0 < v ⬝ᵥ v) :
    (v ⬝ᵥ (A *ᵥ v)) / (v ⬝ᵥ v) ≤ matrixSpectralNorm A := by
  rw [div_le_iff₀ hv]
  exact (le_abs_self _).trans (abs_rayleigh_le_matrixSpectralNorm A v)

/-- The spectral norm map `A ↦ ‖A‖_{sp}` is continuous on `Matrix ι ι ℝ`. -/
theorem continuous_matrixSpectralNorm : Continuous (matrixSpectralNorm (ι := ι)) := by
  have hlin : Continuous (fun A : Matrix ι ι ℝ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) A) :=
    LinearMap.continuous_of_finiteDimensional
      { toFun := Matrix.toEuclideanCLM (𝕜 := ℝ)
        map_add' := map_add _
        map_smul' := map_smul _ }
  exact continuous_norm.comp hlin

/-- Any continuous matrix-valued map into `Matrix ι ι ℝ` composed with `matrixSpectralNorm` is
measurable on any space with an `OpensMeasurableSpace` (such as a Borel space). -/
theorem measurable_matrixSpectralNorm_comp {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {f : X → Matrix ι ι ℝ} (hf : ∀ i j, Continuous fun x ↦ f x i j) :
    Measurable fun x ↦ matrixSpectralNorm (f x) :=
  (continuous_matrixSpectralNorm.comp
    (show Continuous f from continuous_pi fun i ↦ continuous_pi fun j ↦ hf i j)).measurable

/-- Convexity of the spectral norm on `Matrix ι ι ℝ`. -/
theorem convexOn_matrixSpectralNorm :
    ConvexOn ℝ Set.univ (matrixSpectralNorm (ι := ι)) := by
  refine ⟨convex_univ, fun A _ B _ a b ha hb hab ↦ ?_⟩
  calc matrixSpectralNorm (a • A + b • B)
      ≤ matrixSpectralNorm (a • A) + matrixSpectralNorm (b • B) :=
        matrixSpectralNorm_add_le _ _
    _ = |a| * matrixSpectralNorm A + |b| * matrixSpectralNorm B := by
        rw [matrixSpectralNorm_smul, matrixSpectralNorm_smul]
    _ = a * matrixSpectralNorm A + b * matrixSpectralNorm B := by
        rw [abs_of_nonneg ha, abs_of_nonneg hb]

/-- For a real symmetric matrix `A` on a nonempty finite index type, there exists a unit vector
`v` attaining the maximum eigenvalue `λ_max(A) = v ⬝ᵥ (A *ᵥ v)`. -/
theorem exists_max_eigenvalue_unit_vec [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    ∃ i : ι, ∀ x : EuclideanSpace ℝ ι, ‖x‖ = 1 →
      x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) ≤ hA.eigenvalues i := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ hA.eigenvalues Finset.univ_nonempty
  refine ⟨i, fun x hx ↦ ?_⟩
  have hrepr : x = ∑ j, (hA.eigenvectorBasis.repr x j) • hA.eigenvectorBasis j :=
    (hA.eigenvectorBasis.sum_repr x).symm
  have hquad : x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) =
      ∑ j, hA.eigenvalues j * (hA.eigenvectorBasis.repr x j) ^ 2 := by
    have h1 : x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) = inner ℝ x (A.toEuclideanLin x) := by
      have hclm : Matrix.toEuclideanCLM (𝕜 := ℝ) A x = A.toEuclideanLin x :=
        congrArg (fun f ↦ f x) (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin A)
      rw [← hclm]
      exact (Matrix.inner_toEuclideanCLM A x x).symm
    rw [h1]
    conv_lhs => rw [hrepr]
    have h2 := hA.inner_toEuclideanLin_sum_smul_eigenvectorBasis (hA.eigenvectorBasis.repr x)
    simpa [Real.norm_eq_abs, sq_abs] using h2
  have hx_sq : ∑ j, (hA.eigenvectorBasis.repr x j) ^ 2 = 1 := by
    have h1 := hA.eigenvectorBasis.repr.norm_map x
    rw [hx] at h1
    have h2 : ‖hA.eigenvectorBasis.repr x‖ ^ 2 = 1 := by rw [h1]; norm_num
    rw [EuclideanSpace.norm_sq_eq] at h2
    simpa [Real.norm_eq_abs, sq_abs] using h2
  rw [hquad]
  calc ∑ j, hA.eigenvalues j * (hA.eigenvectorBasis.repr x j) ^ 2
      ≤ ∑ j, hA.eigenvalues i * (hA.eigenvectorBasis.repr x j) ^ 2 := by
        refine Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right (hi j (Finset.mem_univ j)) (sq_nonneg _)
    _ = hA.eigenvalues i * ∑ j, (hA.eigenvectorBasis.repr x j) ^ 2 := by
        rw [← Finset.mul_sum]
    _ = hA.eigenvalues i := by rw [hx_sq, mul_one]

/-- Markov spectral-norm tail bound from an expected `2q`-th trace moment bound. -/
theorem measureReal_spectralNorm_ge_le_of_trace_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : Ω → Matrix ι ι ℝ}
    (hHerm : ∀ ω, (M ω).IsHermitian)
    {q : ℕ} (hq : 1 ≤ q) (hInt : Integrable (fun ω ↦ (M ω ^ (2 * q)).trace) P)
    {B : ℝ} (hB : 0 < B) :
    P.real {ω | B ≤ matrixSpectralNorm (M ω)} ≤
      (∫ ω, (M ω ^ (2 * q)).trace ∂P) / B ^ (2 * q) := by
  have hBpow : 0 < B ^ (2 * q) := pow_pos hB (2 * q)
  have hsub : {ω | B ≤ matrixSpectralNorm (M ω)} ⊆
      {ω | B ^ (2 * q) ≤ (M ω ^ (2 * q)).trace} := by
    intro ω hω
    calc B ^ (2 * q) ≤ matrixSpectralNorm (M ω) ^ (2 * q) :=
          pow_le_pow_left₀ hB.le hω (2 * q)
      _ ≤ (M ω ^ (2 * q)).trace :=
          matrixSpectralNorm_pow_two_mul_le_trace_pow (hHerm ω) hq
  have hnonneg : 0 ≤ᵐ[P] fun ω ↦ (M ω ^ (2 * q)).trace :=
    Filter.Eventually.of_forall fun ω ↦
      (pow_nonneg (matrixSpectralNorm_nonneg (M ω)) (2 * q)).trans
        (matrixSpectralNorm_pow_two_mul_le_trace_pow (hHerm ω) hq)
  have hmarkov := MeasureTheory.mul_meas_ge_le_integral_of_nonneg hnonneg hInt (B ^ (2 * q))
  have hmono : P.real {ω | B ≤ matrixSpectralNorm (M ω)} ≤
      P.real {ω | B ^ (2 * q) ≤ (M ω ^ (2 * q)).trace} :=
    measureReal_mono hsub
  rw [le_div_iff₀ hBpow, mul_comm]
  exact (mul_le_mul_of_nonneg_left hmono hBpow.le).trans hmarkov

end MatrixSpectral

section MomentsAndEdgeValue

/-- Double factorial bound `(2k - 1)!! ≤ (2k)^k` for all `k : ℕ`. -/
theorem doubleFactorial_two_mul_sub_one_le (k : ℕ) :
    ((2 * k - 1 : ℕ)‼ : ℝ) ≤ ((2 * k : ℕ) : ℝ) ^ k := by
  have hnat : (2 * k - 1 : ℕ)‼ ≤ (2 * k) ^ k := by
    induction k with
    | zero => simp [Nat.doubleFactorial]
    | succ m ih =>
      have h1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      rw [h1, Nat.doubleFactorial_add_one]
      rcases m with _ | m'
      · norm_num [Nat.doubleFactorial]
      · have h2 : 2 * (m' + 1) - 1 = 2 * m' + 1 := by omega
        rw [h2] at ih
        have hstep : (2 * (m' + 1) + 1) * (2 * m' + 1)‼ ≤
            (2 * (m' + 1) + 1) * (2 * (m' + 1)) ^ (m' + 1) :=
          Nat.mul_le_mul_left _ ih
        have hpow : (2 * (m' + 1)) ^ (m' + 1) ≤ (2 * (m' + 2)) ^ (m' + 1) :=
          Nat.pow_le_pow_left (by omega) _
        calc (2 * (m' + 1) + 1) * (2 * m' + 1)‼
            ≤ (2 * (m' + 1) + 1) * (2 * (m' + 2)) ^ (m' + 1) :=
              hstep.trans (Nat.mul_le_mul_left _ hpow)
          _ ≤ (2 * (m' + 2)) * (2 * (m' + 2)) ^ (m' + 1) :=
              Nat.mul_le_mul_right _ (by omega)
          _ = (2 * (m' + 2)) ^ (m' + 2) := by ring
  exact_mod_cast hnat

/-- Gaussian moment bounds (`Fact`, `assignmentscheme.tex:92-96`): for `g ~ N(0, 1)`,
`E[g] = 0`, `E[g^2] = 1`, `E[g^{2k+1}] = 0`, `E[g^{2k}] = (2k-1)!! ≥ 0`, and
`|E[g^t]| ≤ (2t)^{t/2}` for all `t : ℕ`. -/
theorem gaussian_moment_eq_doubleFactorial (k : ℕ) :
    ∫ x : ℝ, x ^ (2 * k) ∂(ProbabilityTheory.gaussianReal 0 1) = ((2 * k - 1 : ℕ)‼ : ℝ) := by
  have h := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 k
  simpa using h

/-- Odd moments of the standard real Gaussian `N(0, 1)` vanish. -/
theorem gaussian_moment_odd_eq_zero (k : ℕ) :
    ∫ x : ℝ, x ^ (2 * k + 1) ∂(ProbabilityTheory.gaussianReal 0 1) = 0 := by
  have h := TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 1 k
  simpa [centralMoment, integral_id_gaussianReal] using h

/-- All moments of `N(0, 1)` satisfy `|E[g^t]| ≤ (2t)^{t/2}` (`Fact`,
`assignmentscheme.tex:92-96`). -/
theorem abs_gaussian_moment_le (t : ℕ) :
    |∫ x : ℝ, x ^ t ∂(ProbabilityTheory.gaussianReal 0 1)| ≤
      ((2 * t : ℝ)) ^ ((t : ℝ) / 2) := by
  rcases Nat.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul, gaussian_moment_eq_doubleFactorial, abs_of_nonneg (by positivity)]
    have hhalf : ((2 * k : ℕ) : ℝ) / 2 = (k : ℝ) := by push_cast; ring
    have h2 : (2 : ℝ) * (2 * k : ℕ) = ((2 * (2 * k) : ℕ) : ℝ) := by push_cast; ring
    rw [hhalf, Real.rpow_natCast]
    calc ((2 * k - 1 : ℕ)‼ : ℝ) ≤ ((2 * k : ℕ) : ℝ) ^ k :=
          doubleFactorial_two_mul_sub_one_le k
      _ ≤ (2 * (2 * k : ℕ) : ℝ) ^ k := by
          gcongr
          linarith
  · rw [gaussian_moment_odd_eq_zero, abs_zero]
    positivity

/-- All moments of the Rademacher law satisfy `|E[g^t]| ≤ (2t)^{t/2}` (`Fact`,
`assignmentscheme.tex:92-96`). -/
theorem abs_rademacher_moment_le (t : ℕ) :
    |∫ x : ℝ, x ^ t ∂TauCeti.Probability.rademacherMeasure| ≤
      ((2 * t : ℝ)) ^ ((t : ℝ) / 2) := by
  rw [TauCeti.Probability.integral_pow_rademacherMeasure]
  split_ifs with he
  · rw [abs_one]
    rcases he with ⟨k, rfl⟩
    rcases k with _ | k
    · norm_num
    · have hge : (1 : ℝ) ≤ 2 * (k + 1 + (k + 1) : ℕ) := by
        push_cast; linarith
      exact Real.one_le_rpow hge (by positivity)
  · rw [abs_zero]
    positivity

/-- Second moment of the standard Gaussian `N(0, 1)` is `1`. -/
theorem gaussian_moment_two :
    ∫ x : ℝ, x ^ 2 ∂(ProbabilityTheory.gaussianReal 0 1) = 1 := by
  have h := gaussian_moment_eq_doubleFactorial 1
  simpa [Nat.doubleFactorial] using h

/-- **Edge-Value Assignment Completeness** (`Claim`, `assignmentscheme.tex:113-127`):
for any `q ≥ 1` and any even multiplicity `4 ≤ t ≤ 2 * q`, `(4 * q)^{t - 2} ≥ (2 * t)^{t / 2}`,
hence `≥ |E[g^t]|` for standard Gaussian and Rademacher `g` (while for `t = 2`,
`E[g^2] = 1 = (4 * q)^0`). -/
theorem edgeValue_assignment_complete {q t : ℕ} (ht4 : 4 ≤ t) (htq : t ≤ 2 * q) (heven : Even t) :
    ((2 * t : ℝ)) ^ ((t : ℝ) / 2) ≤ ((4 * q : ℕ) : ℝ) ^ (t - 2) := by
  rcases heven with ⟨k, rfl⟩
  have hk2 : 2 ≤ k := by omega
  have hhalf : ((k + k : ℕ) : ℝ) / 2 = (k : ℝ) := by push_cast; ring
  rw [hhalf, Real.rpow_natCast]
  have hexp : k ≤ k + k - 2 := by omega
  have hbase : (2 * (k + k : ℕ) : ℝ) ≤ ((4 * q : ℕ) : ℝ) := by
    have : 2 * (k + k) ≤ 4 * q := by omega
    exact_mod_cast this
  have h1le : (1 : ℝ) ≤ ((4 * q : ℕ) : ℝ) := by
    have : 1 ≤ 4 * q := by omega
    exact_mod_cast this
  calc (2 * (k + k : ℕ) : ℝ) ^ k
      ≤ ((4 * q : ℕ) : ℝ) ^ k := pow_le_pow_left₀ (by positivity) hbase k
    _ ≤ ((4 * q : ℕ) : ℝ) ^ (k + k - 2) := pow_le_pow_right₀ h1le hexp

/-- Global-to-step product verification (`Proposition`, `assignmentscheme.tex:131-136`): for any
finite index set `S` (the step slots) and edge assignment `edge : S → E`, the product of
`(4 * q)` over middle appearances (all slots except the first and last occurrence of each edge
that appears at least twice) equals `∏ e, (4 * q)^{mul(e) - 2}`. -/
theorem prod_middle_slots_eq_prod_edge_sub_two {S E : Type*} [Fintype S]
    [Fintype E] [DecidableEq E] [LinearOrder S] (edge : S → E) (c : ℝ)
    (heven : ∀ e : E, (Finset.univ.filter fun s : S ↦ edge s = e).card ≠ 1) :
    (∏ s : S,
        if (∃ s' < s, edge s' = edge s) ∧ (∃ s' > s, edge s' = edge s) then c else 1) =
      ∏ e : E, c ^ ((Finset.univ.filter fun s : S ↦ edge s = e).card - 2) := by
  classical
  have hfiber : ∀ e : E,
      (∏ s ∈ Finset.univ.filter (fun s : S ↦ edge s = e),
        if (∃ s' < s, edge s' = edge s) ∧ (∃ s' > s, edge s' = edge s) then c else 1) =
        c ^ ((Finset.univ.filter fun s : S ↦ edge s = e).card - 2) := by
    intro e
    set F := Finset.univ.filter (fun s : S ↦ edge s = e) with hFdef
    by_cases hne : F.Nonempty
    · have hcard2 : 2 ≤ F.card := by
        have hpos : 0 < F.card := Finset.card_pos.mpr hne
        have hne1 : F.card ≠ 1 := heven e
        omega
      let sMin := F.min' hne
      let sMax := F.max' hne
      have hsMin_mem : sMin ∈ F := Finset.min'_mem F hne
      have hsMax_mem : sMax ∈ F := Finset.max'_mem F hne
      have hsMin_ne_sMax : sMin ≠ sMax := by
        intro heq
        have hsub : F ⊆ {sMin} := by
          intro x hx
          rw [Finset.mem_singleton]
          exact le_antisymm (heq ▸ Finset.le_max' F x hx) (Finset.min'_le F x hx)
        have := Finset.card_le_card hsub
        simp at this
        omega
      have hmid : ∀ s ∈ F,
          ((∃ s' < s, edge s' = edge s) ∧ (∃ s' > s, edge s' = edge s)) ↔
            (s ≠ sMin ∧ s ≠ sMax) := by
        intro s hs
        have hse : edge s = e := (Finset.mem_filter.mp hs).2
        constructor
        · rintro ⟨⟨s', hs'lt, hs'e⟩, ⟨s'', hs''gt, hs''e⟩⟩
          have hs'F : s' ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs'e.trans hse⟩
          have hs''F : s'' ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs''e.trans hse⟩
          refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
          · subst h; exact not_lt_of_ge (Finset.min'_le F s' hs'F) hs'lt
          · subst h; exact not_lt_of_ge (Finset.le_max' F s'' hs''F) hs''gt
        · rintro ⟨hneMin, hneMax⟩
          have hltMin : sMin < s := lt_of_le_of_ne (Finset.min'_le F s hs) (Ne.symm hneMin)
          have hltMax : s < sMax := lt_of_le_of_ne (Finset.le_max' F s hs) hneMax
          exact ⟨⟨sMin, hltMin, (Finset.mem_filter.mp hsMin_mem).2.trans hse.symm⟩,
            ⟨sMax, hltMax, (Finset.mem_filter.mp hsMax_mem).2.trans hse.symm⟩⟩
      have hrew : (∏ s ∈ F,
          if (∃ s' < s, edge s' = edge s) ∧ (∃ s' > s, edge s' = edge s) then c else 1) =
          ∏ s ∈ F, if s ≠ sMin ∧ s ≠ sMax then c else 1 :=
        Finset.prod_congr rfl fun s hs ↦ by rw [if_congr (hmid s hs) rfl rfl]
      rw [hrew, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      congr 1
      have hfilt : F.filter (fun s ↦ s ≠ sMin ∧ s ≠ sMax) = (F.erase sMin).erase sMax := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_erase]
        tauto
      rw [hfilt, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hsMin_ne_sMax.symm, hsMax_mem⟩),
        Finset.card_erase_of_mem hsMin_mem]
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp
  rw [← Finset.prod_fiberwise_of_maps_to (g := edge) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  exact Finset.prod_congr rfl fun e _ ↦ hfiber e

end MomentsAndEdgeValue

section TraceWalkExpansion

/-- Product expectation over a finite product measure `Measure.pi μ`: for any function `f`
depending on independent coordinates via `edge : S → E`, the expectation of `∏ s, x (edge s)`
factorizes as `∏ e, ∫ y, y^{mul(e)} ∂(μ e)`. -/
theorem integral_prod_pi_eq_prod_moment {S E : Type*} [Fintype S]
    [Fintype E] [DecidableEq E] {μ : E → Measure ℝ} [∀ e, IsProbabilityMeasure (μ e)]
    (_hint : ∀ e m, m ≤ Fintype.card S → Integrable (fun y : ℝ ↦ y ^ m) (μ e))
    (edge : S → E) :
    ∫ x : E → ℝ, (∏ s : S, x (edge s)) ∂(Measure.pi μ) =
      ∏ e : E, ∫ y : ℝ, y ^ (Finset.univ.filter fun s : S ↦ edge s = e).card ∂(μ e) := by
  classical
  have hrew : (fun x : E → ℝ ↦ ∏ s : S, x (edge s)) =
      fun x : E → ℝ ↦ ∏ e : E, x e ^ (Finset.univ.filter fun s : S ↦ edge s = e).card := by
    ext x
    rw [← Finset.prod_fiberwise_of_maps_to (g := edge) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    rw [Finset.prod_congr rfl (fun s hs ↦ by rw [(Finset.mem_filter.mp hs).2]), Finset.prod_const]
  rw [hrew]
  exact MeasureTheory.integral_fintype_prod_eq_prod (f := fun e y ↦
    y ^ (Finset.univ.filter fun s : S ↦ edge s = e).card)

/-- Integrability of a finite product of coordinates under `Measure.pi μ`. -/
theorem integrable_prod_pi {S E : Type*} [Fintype S]
    [Fintype E] {μ : E → Measure ℝ} [∀ e, IsProbabilityMeasure (μ e)]
    (hint : ∀ e m, m ≤ Fintype.card S → Integrable (fun y : ℝ ↦ y ^ m) (μ e))
    (edge : S → E) :
    Integrable (fun x : E → ℝ ↦ ∏ s : S, x (edge s)) (Measure.pi μ) := by
  classical
  have hrew : (fun x : E → ℝ ↦ ∏ s : S, x (edge s)) =
      fun x : E → ℝ ↦ ∏ e : E, x e ^ (Finset.univ.filter fun s : S ↦ edge s = e).card := by
    ext x
    rw [← Finset.prod_fiberwise_of_maps_to (g := edge) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    rw [Finset.prod_congr rfl (fun s hs ↦ by rw [(Finset.mem_filter.mp hs).2]), Finset.prod_const]
  rw [hrew]
  refine MeasureTheory.Integrable.fintype_prod
    (f := fun e y ↦ y ^ (Finset.univ.filter fun s : S ↦ edge s = e).card) fun e ↦ ?_
  exact hint e _ (Finset.card_le_univ _)

/-- Every natural power of the identity is integrable under `gaussianReal 0 1`. -/
theorem integrable_pow_gaussianReal_std (m : ℕ) :
    Integrable (fun y : ℝ ↦ y ^ m) (ProbabilityTheory.gaussianReal 0 1) := by
  have hmem : MemLp (id : ℝ → ℝ) m (ProbabilityTheory.gaussianReal 0 1) :=
    ProbabilityTheory.memLp_id_gaussianReal' (μ := 0) (v := 1) m (ENNReal.natCast_ne_top m)
  rcases m with _ | m
  · simp
  · have hpow := hmem.integrable_norm_pow (Nat.succ_ne_zero m)
    refine hpow.mono' (by fun_prop) (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [Real.norm_eq_abs]

/-- Exact expected trace-walk expansion for the even-`r` Kikuchi matrix (`Proposition`,
`assignmentscheme.tex:28-35`): for any `q ≥ 1` and any symmetric product measure `Measure.pi μ`
whose odd moments vanish and moments up to `2q` are integrable,
`E[Tr(M_ℓ^{2q})] = ∑ P : EvenTraceWalk n r ℓ q, ∏ e, E[G_e^{mul_P(e)}]`. -/
theorem integral_trace_pow_kikuchiEven_eq_sum_walks {n r ℓ q : ℕ} (hq : 1 ≤ q)
    {μ : SubsetIdx n r → Measure ℝ} [∀ e, IsProbabilityMeasure (μ e)]
    (hodd : ∀ e k, ∫ y : ℝ, y ^ (2 * k + 1) ∂(μ e) = 0)
    (hint : ∀ e m, m ≤ 2 * q → Integrable (fun y : ℝ ↦ y ^ m) (μ e)) :
    (∫ G : SymTensor n r, (kikuchiMatrixEven n r ℓ G ^ (2 * q)).trace ∂(Measure.pi μ)) =
      ∑ P : EvenTraceWalk n r ℓ q,
        ∏ e : SubsetIdx n r, ∫ y : ℝ, y ^ (P.edgeMul e) ∂(μ e) := by
  have h2q : 2 * q ≠ 0 := by omega
  have hexpand : ∀ G : SymTensor n r,
      (kikuchiMatrixEven n r ℓ G ^ (2 * q)).trace =
        ∑ w : Fin (2 * q) → SubsetIdx n ℓ,
          ∏ t : Fin (2 * q), kikuchiMatrixEven n r ℓ G (w t) (w (finRotate (2 * q) t)) :=
    fun G ↦ Matrix.trace_pow_eq_sum_prod (kikuchiMatrixEven n r ℓ G) h2q
  simp_rw [hexpand]
  have hint_w : ∀ w : Fin (2 * q) → SubsetIdx n ℓ,
      Integrable (fun G : SymTensor n r ↦
        ∏ t : Fin (2 * q), kikuchiMatrixEven n r ℓ G (w t) (w (finRotate (2 * q) t)))
        (Measure.pi μ) := by
    intro w
    by_cases hw : ∀ t : Fin (2 * q), ((w t).1 ∆ (w (finRotate (2 * q) t)).1).card = r
    · have hfun : (fun G : SymTensor n r ↦
          ∏ t : Fin (2 * q), kikuchiMatrixEven n r ℓ G (w t) (w (finRotate (2 * q) t))) =
          fun G : SymTensor n r ↦
            ∏ t : Fin (2 * q), G ⟨(w t).1 ∆ (w (finRotate (2 * q) t)).1, hw t⟩ := by
        ext G; refine Finset.prod_congr rfl fun t _ ↦ by
          rw [kikuchiMatrixEven_apply, dite_eq_left (hw t)]
      rw [hfun]
      exact integrable_prod_pi (fun e m hm ↦ hint e m (by simpa using hm)) _
    · have hfun : (fun G : SymTensor n r ↦
          ∏ t : Fin (2 * q), kikuchiMatrixEven n r ℓ G (w t) (w (finRotate (2 * q) t))) = 0 := by
        ext G
        push Not at hw
        rcases hw with ⟨t, ht⟩
        exact Finset.prod_eq_zero (Finset.mem_univ t) (by
          rw [kikuchiMatrixEven_apply, dite_eq_right ht])
      rw [hfun]
      exact integrable_zero _ _ _
  rw [MeasureTheory.integral_finsetSum _ (fun w _ ↦ hint_w w)]
  let Good : Finset (Fin (2 * q) → SubsetIdx n ℓ) :=
    Finset.univ.filter fun w ↦
      (∀ t, ((w t).1 ∆ (w (finRotate (2 * q) t)).1).card = r) ∧
      (∀ e : SubsetIdx n r,
        Even (Finset.univ.filter fun t : Fin (2 * q) ↦
          (w t).1 ∆ (w (finRotate (2 * q) t)).1 = e.1).card)
  have hvanish : ∀ w : Fin (2 * q) → SubsetIdx n ℓ, w ∉ Good →
      (∫ G : SymTensor n r,
        ∏ t : Fin (2 * q), kikuchiMatrixEven n r ℓ G (w t) (w (finRotate (2 * q) t))
        ∂(Measure.pi μ)) = 0 := by
    intro w hw
    simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    by_cases hcard : ∀ t, ((w t).1 ∆ (w (finRotate (2 * q) t)).1).card = r
    · have hfun : (fun G : SymTensor n r ↦
          ∏ t : Fin (2 * q), kikuchiMatrixEven n r ℓ G (w t) (w (finRotate (2 * q) t))) =
          fun G : SymTensor n r ↦
            ∏ t : Fin (2 * q), G ⟨(w t).1 ∆ (w (finRotate (2 * q) t)).1, hcard t⟩ := by
        ext G; refine Finset.prod_congr rfl fun t _ ↦ by
          rw [kikuchiMatrixEven_apply, dite_eq_left (hcard t)]
      rw [hfun, integral_prod_pi_eq_prod_moment (fun e m hm ↦ hint e m (by simpa using hm))]
      have hnotEven : ∃ e : SubsetIdx n r,
          ¬ Even (Finset.univ.filter fun t : Fin (2 * q) ↦
            (w t).1 ∆ (w (finRotate (2 * q) t)).1 = e.1).card := by
        by_contra hall
        push Not at hall
        exact hw ⟨hcard, hall⟩
      rcases hnotEven with ⟨e, he⟩
      rw [Nat.not_even_iff_odd] at he
      rcases he with ⟨k, hk⟩
      refine Finset.prod_eq_zero (Finset.mem_univ e) ?_
      have hfilt : (Finset.univ.filter fun t : Fin (2 * q) ↦
          (⟨(w t).1 ∆ (w (finRotate (2 * q) t)).1, hcard t⟩ : SubsetIdx n r) = e) =
          Finset.univ.filter fun t : Fin (2 * q) ↦
            (w t).1 ∆ (w (finRotate (2 * q) t)).1 = e.1 := by
        ext t; simp [Subtype.ext_iff]
      rw [hfilt, hk, hodd]
    · push Not at hcard
      rcases hcard with ⟨t, ht⟩
      have hfun : (fun G : SymTensor n r ↦
          ∏ t : Fin (2 * q), kikuchiMatrixEven n r ℓ G (w t) (w (finRotate (2 * q) t))) = 0 := by
        ext G
        exact Finset.prod_eq_zero (Finset.mem_univ t) (by
          rw [kikuchiMatrixEven_apply, dite_eq_right ht])
      rw [hfun]
      exact MeasureTheory.integral_zero _ _
  rw [← Finset.sum_subset (Finset.subset_univ Good) (fun w _ hw ↦ hvanish w hw)]
  refine Finset.sum_bij (fun w hw ↦ ⟨w, (Finset.mem_filter.mp hw).2.1,
    (Finset.mem_filter.mp hw).2.2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ congrArg EvenTraceWalk.boundary h)
    (fun P _ ↦ ⟨P.boundary, Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.step_card, P.even_mul⟩,
      by cases P; rfl⟩)
    (fun w hw ↦ ?_)
  have hcard := (Finset.mem_filter.mp hw).2.1
  have hfun : (fun G : SymTensor n r ↦
      ∏ t : Fin (2 * q), kikuchiMatrixEven n r ℓ G (w t) (w (finRotate (2 * q) t))) =
      fun G : SymTensor n r ↦
        ∏ t : Fin (2 * q), G ⟨(w t).1 ∆ (w (finRotate (2 * q) t)).1, hcard t⟩ := by
    ext G; refine Finset.prod_congr rfl fun t _ ↦ by
      rw [kikuchiMatrixEven_apply, dite_eq_left (hcard t)]
  rw [hfun, integral_prod_pi_eq_prod_moment (fun e m hm ↦ hint e m (by simpa using hm))]
  exact Finset.prod_congr rfl fun e _ ↦ rfl

/-- Exact expected trace-walk expansion for the odd-`r` Kikuchi matrix (`Proposition`,
`assignmentscheme.tex:28-35`): for any `q ≥ 1` and any symmetric product measure `Measure.pi μ`
whose odd moments vanish and moments up to `4q` are integrable,
`E[Tr(M_ℓ^{2q})] = ∑ P : OddTraceWalk n r ℓ q, ∏ e, E[G_e^{mul_P(e)}]`. -/
theorem integral_trace_pow_kikuchiOdd_eq_sum_walks {n r ℓ q : ℕ} (hq : 1 ≤ q)
    {μ : SubsetIdx n r → Measure ℝ} [∀ e, IsProbabilityMeasure (μ e)]
    (hodd : ∀ e k, ∫ y : ℝ, y ^ (2 * k + 1) ∂(μ e) = 0)
    (hint : ∀ e m, m ≤ 4 * q → Integrable (fun y : ℝ ↦ y ^ m) (μ e)) :
    (∫ G : SymTensor n r, (kikuchiMatrixOdd n r ℓ G ^ (2 * q)).trace ∂(Measure.pi μ)) =
      ∑ P : OddTraceWalk n r ℓ q,
        ∏ e : SubsetIdx n r, ∫ y : ℝ, y ^ (P.edgeMul e) ∂(μ e) := by
  have h2q : 2 * q ≠ 0 := by omega
  have hexpand : ∀ G : SymTensor n r,
      (kikuchiMatrixOdd n r ℓ G ^ (2 * q)).trace =
        ∑ w : Fin (2 * q) → SubsetIdx n ℓ,
          ∏ t : Fin (2 * q), kikuchiMatrixOdd n r ℓ G (w t) (w (finRotate (2 * q) t)) :=
    fun G ↦ Matrix.trace_pow_eq_sum_prod (kikuchiMatrixOdd n r ℓ G) h2q
  simp_rw [hexpand]
  have hstep_expand : ∀ (w : Fin (2 * q) → SubsetIdx n ℓ)
      (hw : ∀ t, Odd r ∧ ((w t).1 ∆ (w (finRotate (2 * q) t)).1).card = 2 * r - 2)
      (G : SymTensor n r),
      (∏ t : Fin (2 * q), kikuchiMatrixOdd n r ℓ G (w t) (w (finRotate (2 * q) t))) =
        ∑ c : ∀ t : Fin (2 * q),
            {cfg // cfg ∈ kikuchiOddStepSet (r := r) (w t) (w (finRotate (2 * q) t))},
          ∏ p : Fin (2 * q) × Bool,
            G (if p.2 then
                ⟨kikuchiOddEdge₂ (w p.1) (w (finRotate (2 * q) p.1)) (c p.1).1,
                  card_kikuchiOddEdge₂ (hw p.1).1 (hw p.1).2 (c p.1).2⟩
              else
                ⟨kikuchiOddEdge₁ (c p.1).1,
                  card_kikuchiOddEdge₁ (hw p.1).1 (hw p.1).2 (c p.1).2⟩) := by
    intro w hw G
    have h1 : ∀ t : Fin (2 * q),
        kikuchiMatrixOdd n r ℓ G (w t) (w (finRotate (2 * q) t)) =
          ∑ cfg ∈ (kikuchiOddStepSet (r := r) (w t) (w (finRotate (2 * q) t))).attach,
            G ⟨kikuchiOddEdge₁ cfg.1, card_kikuchiOddEdge₁ (hw t).1 (hw t).2 cfg.2⟩ *
              G ⟨kikuchiOddEdge₂ (w t) (w (finRotate (2 * q) t)) cfg.1,
                card_kikuchiOddEdge₂ (hw t).1 (hw t).2 cfg.2⟩ := by
      intro t
      change (if h : Odd r ∧ ((w t).1 ∆ (w (finRotate (2 * q) t)).1).card = 2 * r - 2 then _
        else 0) = _
      rw [dite_eq_left (hw t)]
    simp_rw [h1, Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    rw [Fintype.prod_bool, mul_comm]
    simp
  have hint_w : ∀ w : Fin (2 * q) → SubsetIdx n ℓ,
      Integrable (fun G : SymTensor n r ↦
        ∏ t : Fin (2 * q), kikuchiMatrixOdd n r ℓ G (w t) (w (finRotate (2 * q) t)))
        (Measure.pi μ) := by
    intro w
    by_cases hw : ∀ t, Odd r ∧ ((w t).1 ∆ (w (finRotate (2 * q) t)).1).card = 2 * r - 2
    · simp_rw [hstep_expand w hw]
      refine MeasureTheory.integrable_finsetSum _ fun c _ ↦ ?_
      exact integrable_prod_pi (fun e m hm ↦ hint e m (by
        have hcard : Fintype.card (Fin (2 * q) × Bool) = 4 * q := by simp; omega
        omega)) _
    · have hfun : (fun G : SymTensor n r ↦
          ∏ t : Fin (2 * q), kikuchiMatrixOdd n r ℓ G (w t) (w (finRotate (2 * q) t))) = 0 := by
        ext G
        push Not at hw
        rcases hw with ⟨t, ht⟩
        have hnot : ¬ (Odd r ∧ ((w t).1 ∆ (w (finRotate (2 * q) t)).1).card = 2 * r - 2) := by
          intro hc; exact ht hc.1 hc.2
        exact Finset.prod_eq_zero (Finset.mem_univ t) (by
          change (if h : Odd r ∧ ((w t).1 ∆ (w (finRotate (2 * q) t)).1).card = 2 * r - 2 then _
            else 0) = 0
          rw [dite_eq_right hnot])
      rw [hfun]
      exact integrable_zero _ _ _
  rw [MeasureTheory.integral_finsetSum _ (fun w _ ↦ hint_w w)]
  let GoodW : Finset (Fin (2 * q) → SubsetIdx n ℓ) :=
    Finset.univ.filter fun w ↦
      ∀ t, Odd r ∧ ((w t).1 ∆ (w (finRotate (2 * q) t)).1).card = 2 * r - 2
  have hvanishW : ∀ w : Fin (2 * q) → SubsetIdx n ℓ, w ∉ GoodW →
      (∫ G : SymTensor n r,
        ∏ t : Fin (2 * q), kikuchiMatrixOdd n r ℓ G (w t) (w (finRotate (2 * q) t))
        ∂(Measure.pi μ)) = 0 := by
    intro w hw
    simp only [GoodW, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    push Not at hw
    rcases hw with ⟨t, ht⟩
    have hnot : ¬ (Odd r ∧ ((w t).1 ∆ (w (finRotate (2 * q) t)).1).card = 2 * r - 2) := by
      intro hc; exact ht hc.1 hc.2
    have hfun : (fun G : SymTensor n r ↦
        ∏ t : Fin (2 * q), kikuchiMatrixOdd n r ℓ G (w t) (w (finRotate (2 * q) t))) = 0 := by
      ext G
      exact Finset.prod_eq_zero (Finset.mem_univ t) (by
        change (if h : Odd r ∧ ((w t).1 ∆ (w (finRotate (2 * q) t)).1).card = 2 * r - 2 then _
          else 0) = 0
        rw [dite_eq_right hnot])
    rw [hfun]
    exact MeasureTheory.integral_zero _ _
  rw [← Finset.sum_subset (Finset.subset_univ GoodW) (fun w _ hw ↦ hvanishW w hw)]
  have hsum_inner :
      (∑ w ∈ GoodW, ∫ G : SymTensor n r,
        ∏ t : Fin (2 * q), kikuchiMatrixOdd n r ℓ G (w t) (w (finRotate (2 * q) t))
        ∂(Measure.pi μ)) =
      ∑ w ∈ GoodW.attach,
        ∑ c : ∀ t : Fin (2 * q),
            {cfg // cfg ∈ kikuchiOddStepSet (r := r) (w.1 t) (w.1 (finRotate (2 * q) t))},
          if ∀ e : SubsetIdx n r,
              Even (Finset.univ.filter fun p : Fin (2 * q) × Bool ↦
                (if p.2 then kikuchiOddEdge₂ (w.1 p.1) (w.1 (finRotate (2 * q) p.1)) (c p.1).1
                  else kikuchiOddEdge₁ (c p.1).1) = e.1).card then
            ∏ e : SubsetIdx n r,
              ∫ y : ℝ, y ^ (Finset.univ.filter fun p : Fin (2 * q) × Bool ↦
                (if p.2 then kikuchiOddEdge₂ (w.1 p.1) (w.1 (finRotate (2 * q) p.1)) (c p.1).1
                  else kikuchiOddEdge₁ (c p.1).1) = e.1).card ∂(μ e)
          else 0 := by
    rw [← Finset.sum_attach GoodW]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hw := (Finset.mem_filter.mp w.2).2
    simp_rw [hstep_expand w.1 hw]
    rw [MeasureTheory.integral_finsetSum _ (fun c _ ↦
      integrable_prod_pi (fun e m hm ↦ hint e m (by
        have hcard : Fintype.card (Fin (2 * q) × Bool) = 4 * q := by simp; omega
        omega)) _)]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [integral_prod_pi_eq_prod_moment (fun e m hm ↦ hint e m (by
      have hcard : Fintype.card (Fin (2 * q) × Bool) = 4 * q := by simp; omega
      omega))]
    split_ifs with heven
    · refine Finset.prod_congr rfl fun e _ ↦ ?_
      refine congrArg (fun m ↦ ∫ y : ℝ, y ^ m ∂(μ e)) ?_
      congr 1
      ext p
      by_cases hp : p.2 <;> simp [hp, Subtype.ext_iff]
    · push Not at heven
      rcases heven with ⟨e, he⟩
      rcases he with ⟨k, hk⟩
      refine Finset.prod_eq_zero (Finset.mem_univ e) ?_
      have hfilt : (Finset.univ.filter fun p : Fin (2 * q) × Bool ↦
          (if p.2 then
              ⟨kikuchiOddEdge₂ (w.1 p.1) (w.1 (finRotate (2 * q) p.1)) (c p.1).1,
                card_kikuchiOddEdge₂ (hw p.1).1 (hw p.1).2 (c p.1).2⟩
            else
              ⟨kikuchiOddEdge₁ (c p.1).1,
                card_kikuchiOddEdge₁ (hw p.1).1 (hw p.1).2 (c p.1).2⟩) = e) =
          Finset.univ.filter fun p : Fin (2 * q) × Bool ↦
            (if p.2 then kikuchiOddEdge₂ (w.1 p.1) (w.1 (finRotate (2 * q) p.1)) (c p.1).1
              else kikuchiOddEdge₁ (c p.1).1) = e.1 := by
        ext p; by_cases hp : p.2 <;> simp [hp, Subtype.ext_iff]
      rw [hfilt, hk, hodd]
  rw [hsum_inner]
  rw [Finset.sum_sigma']
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun x hx ↦
    ⟨x.1.1, fun t ↦ (x.2 t).1, (Finset.mem_filter.mp x.1.2).2, fun t ↦ (x.2 t).2,
      (Finset.mem_filter.mp hx).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun a _ b _ hab ↦ by
      rcases a with ⟨⟨wa, hwa⟩, ca⟩
      rcases b with ⟨⟨wb, hwb⟩, cb⟩
      have hwb_eq : wa = wb := congrArg OddTraceWalk.boundary hab
      subst hwb_eq
      have hcb_eq : (fun t ↦ (ca t).1) = (fun t ↦ (cb t).1) := congrArg OddTraceWalk.stepCfg hab
      have hcb : ca = cb := funext fun t ↦ Subtype.ext (congrFun hcb_eq t)
      subst hcb
      rfl)
    (fun P _ ↦ ⟨⟨⟨P.boundary, Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.step_card⟩⟩,
      fun t ↦ ⟨P.stepCfg t, P.stepCfg_mem t⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.even_mul⟩, by cases P; rfl⟩)
    (fun x _ ↦ ?_)
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  refine congrArg (fun m ↦ ∫ y : ℝ, y ^ m ∂(μ e)) ?_
  congr 1
  ext p
  simp [OddTraceWalk.edge_val, Subtype.ext_iff]

end TraceWalkExpansion

end Papers.arxiv_2510_03061
