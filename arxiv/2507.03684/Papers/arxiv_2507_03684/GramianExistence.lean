module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Heike Faßbender, Serkan Gugercin, and Till Peters, "Bilinear quadratic output systems and
balanced truncation", arXiv:2507.03684 (v1), https://arxiv.org/abs/2507.03684. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2507_03684.TruncatedGramians

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Existence of BQO Gramians and Equivalence of Standard and Padhi Gramians

Formalization of Theorem 4.1, Remark 4.2 (lines 773–786), the bilinear
observability Lyapunov equation (line 519), and the series equivalence `Q^S = Q^P` and Lyapunov
equations for Padhi's observability Gramian (lines 517–547 and Corollary 4.5) from Heike
Faßbender, Serkan Gugercin, and Till Peters, *Bilinear quadratic output systems and balanced
truncation* (`arXiv:2507.03684v1`).

## Main declarations

- **Stability & thresholds**: `Papers.arxiv_2507_03684.IsExpStableWith`,
  `Papers.arxiv_2507_03684.isExpStableWith_def`,
  `Papers.arxiv_2507_03684.IsExpStableWith.transpose`,
  `Papers.arxiv_2507_03684.exists_isExpStableWith_of_isHurwitzStable`,
  `Papers.arxiv_2507_03684.IsExpStableWith.re_eigenvalue_le_neg_alpha`,
  `Papers.arxiv_2507_03684.IsExpStableWith.isHurwitzStable`, `Papers.arxiv_2507_03684.gammaP`,
  `Papers.arxiv_2507_03684.gammaQS`,
  `Papers.arxiv_2507_03684.gammaQA`, `Papers.arxiv_2507_03684.gammaQM`.
- **Pointwise kernel bounds (`\label{eq:norm_pi}`, `\label{eq:Qs0}`–`\label{eq:Qs2}`)**:
  `Papers.arxiv_2507_03684.norm_barP_mul_transpose_le`,
  `Papers.arxiv_2507_03684.norm_barQM_mul_transpose_le`,
  `Papers.arxiv_2507_03684.norm_barQS_mul_transpose_le`,
  `Papers.arxiv_2507_03684.norm_barQA_zero_mul_transpose_le`,
  `Papers.arxiv_2507_03684.norm_barQA_succ_mul_transpose_le`,
  `Papers.arxiv_2507_03684.norm_barQB_mul_transpose_le`,
  `Papers.arxiv_2507_03684.norm_barQPair_mul_transpose_le`.
- **Orthant exponential integral & Gramian existence**:
  `Papers.arxiv_2507_03684.integrableOn_exp_neg_sum_nonnegOrthant`,
  `Papers.arxiv_2507_03684.setIntegral_exp_neg_sum_nonnegOrthant`,
  `Papers.arxiv_2507_03684.norm_reachTerm_succ_le`,
  `Papers.arxiv_2507_03684.existsReachGramian_of_gammaP_lt`,
  `Papers.arxiv_2507_03684.existsObsMixedGramian_of_gammaQM_lt`,
  `Papers.arxiv_2507_03684.existsObsStdGramian_of_gammaQS_lt`,
  `Papers.arxiv_2507_03684.existsObsBilinearGramian_of_gammaQS_lt`,
  `Papers.arxiv_2507_03684.existsObsPadhiGramian_of_gammaQS_lt`,
  `Papers.arxiv_2507_03684.existsObsAltGramian_of_gammaQA_lt`.
- **Sum-of-squares bounds (Remark 4.2)**: `Papers.arxiv_2507_03684.gammaP_le_sum_sq`,
  `Papers.arxiv_2507_03684.norm_mathcalNT_sq_le_sum_sq`,
  `Papers.arxiv_2507_03684.norm_mathcalM_sq_le_sum_sq`,
  `Papers.arxiv_2507_03684.existsReachGramian_of_sum_sq_lt`,
  `Papers.arxiv_2507_03684.existsObsStdGramian_of_sum_sq_lt`,
  `Papers.arxiv_2507_03684.existsObsPadhiGramian_of_sum_sq_lt`,
  `Papers.arxiv_2507_03684.existsObsAltGramian_of_sum_sq_lt`.
- **Bilinear & Padhi Gramian Lyapunov equations and `Q^S = Q^P`**:
  `Papers.arxiv_2507_03684.obsBilinearGramian_lyapunov`,
  `Papers.arxiv_2507_03684.obsStdTerm_eq_obsBilinearTerm_add_sum_antidiagonal`,
  `Papers.arxiv_2507_03684.obsStdTerm_succ_eq_obsBilinearTerm_add_sum_fin`,
  `Papers.arxiv_2507_03684.existsObsStdGramian_of_existsObsPadhiGramian`,
  `Papers.arxiv_2507_03684.obsStdGramian_eq_obsPadhiGramian`,
  `Papers.arxiv_2507_03684.obsStdGramian_eq_obsPadhiGramian_of_gammaQS_lt`,
  `Papers.arxiv_2507_03684.obsPadhiGramian_lyapunov`,
  `Papers.arxiv_2507_03684.obsPadhiGramian_lyapunov_of_isSymmOutput`.

## Source correspondence

Corresponds to `bqo_bt.tex` (`arXiv:2507.03684v1`), lines 517–547
(`Q^B`, `Q^P`), lines 639–770 (`\label{thm:PQexist}`, Theorem 4.1), lines 773–786 (Remark 4.2),
and lines 854–856 (Corollary 4.5).

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2507_03684

private lemma summable_prod_geom_shift {r : ℝ} (C : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun q : ℕ × ℕ ↦ r ^ q.1 * (C * r ^ (q.2 - 1)) := by
  have hr := summable_geometric_of_lt_one hr0 hr1
  have h2 : Summable fun j : ℕ ↦ C * r ^ (j - 1) :=
    (summable_nat_add_iff 1).mp (by simpa only [Nat.add_sub_cancel] using hr.mul_left C)
  exact summable_mul_of_summable_norm hr.norm h2.norm

open scoped Kronecker Matrix Matrix.Norms.L2Operator

/-! ### 1. Exponential Decay Stability Predicate and Threshold Constants -/

section StabilityAndConstants

/-- Exponential `L²`-operator norm decay `‖exp(t • A)‖ ≤ β * exp(-α * t)` for all `t ≥ 0`
with positive decay parameters `α, β > 0`. -/
def IsExpStableWith {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (α β : ℝ) : Prop :=
  0 < α ∧ 0 < β ∧ ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • A)‖ ≤ β * Real.exp (-α * t)

/-- Definitional expansion of `Papers.arxiv_2507_03684.IsExpStableWith`. -/
theorem isExpStableWith_def {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (α β : ℝ) :
    IsExpStableWith A α β =
      (0 < α ∧ 0 < β ∧ ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • A)‖ ≤ β * Real.exp (-α * t)) := rfl

/-- Exponential `L²`-operator decay is preserved under transposition. -/
theorem IsExpStableWith.transpose {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {α β : ℝ} (h : IsExpStableWith A α β) : IsExpStableWith Aᵀ α β := by
  refine ⟨h.1, h.2.1, fun t ht ↦ ?_⟩
  rw [← Matrix.transpose_smul, Matrix.exp_transpose]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.l2_opNorm_conjTranspose (NormedSpace.exp (t • A))).le.trans (h.2.2 t ht)

/-- Every Hurwitz-stable matrix admits exponential decay parameters `(α, β)` with `α, β > 0`. -/
theorem exists_isExpStableWith_of_isHurwitzStable {n : Type*} [Fintype n]
    [DecidableEq n] {A : Matrix n n ℝ} (hA : Matrix.IsHurwitzStable A) :
    ∃ α β : ℝ, IsExpStableWith A α β := by
  obtain ⟨K, α, hK, hα, hdecay⟩ := hA.exists_l2_opNorm_exp_smul_le
  exact ⟨α, K, hα, hK, hdecay⟩

/-- Any complex eigenvalue `z` of a matrix satisfying `IsExpStableWith A α β` has `z.re ≤ -α`. -/
theorem IsExpStableWith.re_eigenvalue_le_neg_alpha {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {α β : ℝ} (h : IsExpStableWith A α β) {z : ℂ} {v : n → ℂ}
    (hv : v ≠ 0) (hmv : A.map (algebraMap ℝ ℂ) *ᵥ v = z • v) : z.re ≤ -α := by
  have hpow : ∀ (t : ℝ) (k : ℕ),
      ((t • A) ^ k).map (algebraMap ℝ ℂ) *ᵥ v = ((t : ℂ) * z) ^ k • v := fun t k ↦ by
    induction k with
    | zero =>
      rw [pow_zero, pow_zero, one_smul,
        show (1 : Matrix n n ℝ).map (algebraMap ℝ ℂ) = 1 by
          ext i j; simp [Matrix.one_apply]; split_ifs <;> simp, Matrix.one_mulVec]
    | succ k ih =>
      rw [pow_succ', pow_succ', Matrix.map_mul, ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul,
        show (t • A).map (algebraMap ℝ ℂ) = (t : ℂ) • A.map (algebraMap ℝ ℂ) by
          ext i j; simp [Matrix.smul_apply], Matrix.smul_mulVec, hmv, smul_smul, smul_smul]
      congr 1; ring
  have hexp_eig : ∀ t : ℝ,
      (NormedSpace.exp (t • A)).map (algebraMap ℝ ℂ) *ᵥ v = Complex.exp ((t : ℂ) * z) • v := by
    intro t
    let L : Matrix n n ℝ →L[ℝ] (n → ℂ) :=
      { toFun := fun M ↦ M.map (algebraMap ℝ ℂ) *ᵥ v
        map_add' := fun _ _ ↦ by
          ext i; simp [Matrix.mulVec, dotProduct, Finset.sum_add_distrib, add_mul]
        map_smul' := fun _ _ ↦ by ext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
        cont := continuous_pi fun i ↦ continuous_finsetSum _ fun j _ ↦
          (Complex.continuous_ofReal.comp ((continuous_apply j).comp (continuous_apply i))).mul
            continuous_const }
    have hsumL := (show HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • ((t • A) ^ k))
        (NormedSpace.exp (t • A)) by
      let : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
      exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) (t • A)).map L.toAddMonoidHom L.continuous
    have hsumC : HasSum (fun k : ℕ ↦ ((k.factorial⁻¹ : ℚ) • ((t : ℂ) * z) ^ k) • v)
        (Complex.exp ((t : ℂ) * z) • v) := by
      rw [Complex.exp_eq_exp_ℂ]
      let R : ℂ →L[ℂ] (n → ℂ) := ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) v
      exact (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) ((t : ℂ) * z)).map
        R.toAddMonoidHom R.continuous
    rw [show (L.toAddMonoidHom ∘ fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • ((t • A) ^ k)) =
        fun k : ℕ ↦ ((k.factorial⁻¹ : ℚ) • ((t : ℂ) * z) ^ k) • v by
      funext k; change (((k.factorial⁻¹ : ℚ) • ((t • A) ^ k)).map (algebraMap ℝ ℂ)) *ᵥ v = _
      rw [show ((k.factorial⁻¹ : ℚ) • ((t • A) ^ k)).map (algebraMap ℝ ℂ) =
          (k.factorial⁻¹ : ℚ) • ((t • A) ^ k).map (algebraMap ℝ ℂ) by ext i j; simp [Rat.smul_def],
        Matrix.smul_mulVec, hpow t k, ← smul_assoc]] at hsumL
    exact hsumL.unique hsumC
  obtain ⟨i, hi⟩ : ∃ i : n, v i ≠ 0 := by by_contra hall; push Not at hall; exact hv (funext hall)
  have hvi_pos : 0 < ‖v i‖ := norm_pos_iff.mpr hi
  have hbound : ∀ t : ℝ, 0 ≤ t →
      Real.exp (t * (z.re + α)) ≤ β * (∑ j : n, ‖v j‖) / ‖v i‖ := fun t ht ↦ by
    have hcoord := congrArg (fun w : n → ℂ ↦ ‖w i‖) (hexp_eig t)
    simp only [Pi.smul_apply, norm_smul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at hcoord
    have hle : Real.exp (t * z.re) * ‖v i‖ ≤ β * Real.exp (-α * t) * ∑ j : n, ‖v j‖ := by
      rw [← hcoord]
      calc ‖∑ j : n, ((NormedSpace.exp (t • A) i j : ℝ) : ℂ) * v j‖
          ≤ ∑ j : n, ‖((NormedSpace.exp (t • A) i j : ℝ) : ℂ) * v j‖ := norm_sum_le _ _
        _ = ∑ j : n, ‖NormedSpace.exp (t • A) i j‖ * ‖v j‖ := by simp
        _ ≤ ∑ j : n, (β * Real.exp (-α * t)) * ‖v j‖ := Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right
              ((Matrix.norm_apply_le_l2_opNorm (NormedSpace.exp (t • A)) i j).trans (h.2.2 t ht))
              (norm_nonneg _)
        _ = β * Real.exp (-α * t) * ∑ j : n, ‖v j‖ := (Finset.mul_sum _ _ _).symm
    refine (le_div_iff₀ hvi_pos).mpr ?_
    calc Real.exp (t * (z.re + α)) * ‖v i‖
        = Real.exp (α * t) * (Real.exp (t * z.re) * ‖v i‖) := by
          rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ Real.exp (α * t) * (β * Real.exp (-α * t) * ∑ j : n, ‖v j‖) :=
          mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
      _ = β * (Real.exp (α * t) * Real.exp (-α * t)) * ∑ j : n, ‖v j‖ := by ring
      _ = β * ∑ j : n, ‖v j‖ := by
          rw [← Real.exp_add, show α * t + -α * t = 0 by ring, Real.exp_zero, mul_one]
  by_contra hlt; push Not at hlt
  have hpos : 0 < z.re + α := by linarith
  let C : ℝ := β * (∑ j : n, ‖v j‖) / ‖v i‖
  let t : ℝ := max (C + 1) 1 / (z.re + α)
  have h1 := hbound t (div_nonneg (le_trans zero_le_one (le_max_right _ _)) hpos.le)
  have h2 := Real.add_one_le_exp (t * (z.re + α))
  rw [show t * (z.re + α) = max (C + 1) 1 from div_mul_cancel₀ _ hpos.ne'] at h1 h2
  linarith [le_max_left (C + 1) 1]

/-- Exponential `L²`-operator decay `IsExpStableWith A α β` implies Hurwitz stability of `A`. -/
theorem IsExpStableWith.isHurwitzStable {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {α β : ℝ} (h : IsExpStableWith A α β) : A.IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro z v hv hmv; linarith [h.re_eigenvalue_le_neg_alpha hv hmv, h.1]

private lemma mathcalNTMixed_apply' {n m p : Type*} (sys : System n m p) (φ : m → ℝ) (i : n)
    (kj : m × n) : sys.mathcalNTMixed φ i kj = φ kj.1 * (sys.N kj.1)ᵀ i kj.2 := rfl

section ThresholdDefs
variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Reachability threshold constant `Γ_P := ‖𝒩‖²`. -/
def gammaP (sys : System n m p) : ℝ := ‖sys.mathcalN‖ ^ 2
/-- Definitional expansion of `Papers.arxiv_2507_03684.gammaP`. -/
theorem gammaP_def (sys : System n m p) : gammaP sys = ‖sys.mathcalN‖ ^ 2 := rfl
/-- Nonnegativity of `Γ_P`. -/
theorem gammaP_nonneg (sys : System n m p) : 0 ≤ gammaP sys := sq_nonneg _

variable [Fintype p] [DecidableEq p]

/-- Standard and Padhi observability threshold constant
`Γ_{Q^S} = Γ_{Q^P} := max{Γ_P, ‖𝒩_T‖², ‖ℳ‖²}`. -/
def gammaQS (sys : System n m p) : ℝ :=
  max (gammaP sys) (max (‖sys.mathcalNT‖ ^ 2) (‖sys.mathcalM‖ ^ 2))
/-- Definitional expansion of `Papers.arxiv_2507_03684.gammaQS`. -/
theorem gammaQS_def (sys : System n m p) :
    gammaQS sys = max (gammaP sys) (max (‖sys.mathcalNT‖ ^ 2) (‖sys.mathcalM‖ ^ 2)) := rfl
/-- Nonnegativity of `Γ_{Q^S}`. -/
theorem gammaQS_nonneg (sys : System n m p) : 0 ≤ gammaQS sys :=
  (gammaP_nonneg sys).trans (le_max_left _ _)

/-- Alternative observability threshold constant `Γ_{Q^A} := max{Γ_P, ‖ℳ‖²}`. -/
def gammaQA (sys : System n m p) : ℝ := max (gammaP sys) (‖sys.mathcalM‖ ^ 2)
/-- Definitional expansion of `Papers.arxiv_2507_03684.gammaQA`. -/
theorem gammaQA_def (sys : System n m p) :
    gammaQA sys = max (gammaP sys) (‖sys.mathcalM‖ ^ 2) := rfl
/-- Nonnegativity of `Γ_{Q^A}`. -/
theorem gammaQA_nonneg (sys : System n m p) : 0 ≤ gammaQA sys :=
  (gammaP_nonneg sys).trans (le_max_left _ _)

/-- Mixed observability threshold constant `Γ_{Q^M}(φ) := max{Γ_P, ‖𝒩_{T, φ}‖², ‖ℳ‖²}`. -/
def gammaQM (sys : System n m p) (φ : m → ℝ) : ℝ :=
  max (gammaP sys) (max (‖sys.mathcalNTMixed φ‖ ^ 2) (‖sys.mathcalM‖ ^ 2))
/-- Definitional expansion of `Papers.arxiv_2507_03684.gammaQM`. -/
theorem gammaQM_def (sys : System n m p) (φ : m → ℝ) :
    gammaQM sys φ = max (gammaP sys) (max (‖sys.mathcalNTMixed φ‖ ^ 2) (‖sys.mathcalM‖ ^ 2)) := rfl
/-- Nonnegativity of `Γ_{Q^M}(φ)`. -/
theorem gammaQM_nonneg (sys : System n m p) (φ : m → ℝ) : 0 ≤ gammaQM sys φ :=
  (gammaP_nonneg sys).trans (le_max_left _ _)
/-- For `φ ≡ 1`, `gammaQM sys (fun _ ↦ 1) = gammaQS sys`. -/
@[simp] theorem gammaQM_one (sys : System n m p) : gammaQM sys (fun _ ↦ 1) = gammaQS sys := by
  simp [gammaQM, gammaQS]
/-- For `φ ≡ 0`, `gammaQM sys (fun _ ↦ 0) = gammaQA sys`. -/
@[simp] theorem gammaQM_zero (sys : System n m p) : gammaQM sys (fun _ ↦ 0) = gammaQA sys := by
  have h0 : sys.mathcalNTMixed (fun _ ↦ 0) = 0 := by
    ext i kj; rw [mathcalNTMixed_apply']; simp
  simp [gammaQM, gammaQA, h0]

end ThresholdDefs
end StabilityAndConstants

/-! ### 2. Pointwise Kernel Norm Bounds -/

section PointwiseKernelBounds

universe u v

private lemma l2_opNorm_exp_conj_le {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} {α β : ℝ} (hM : IsExpStableWith M α β)
    {r : ℝ} (hr : 0 ≤ r) (R : Matrix n n ℝ) :
    ‖NormedSpace.exp (r • M) * R * NormedSpace.exp (r • Mᵀ)‖ ≤
      β ^ 2 * Real.exp (-2 * α * r) * ‖R‖ := by
  have hexp : Real.exp (-α * r) * Real.exp (-α * r) = Real.exp (-2 * α * r) := by
    rw [← Real.exp_add]; congr 1; ring
  calc ‖NormedSpace.exp (r • M) * R * NormedSpace.exp (r • Mᵀ)‖
      ≤ (‖NormedSpace.exp (r • M)‖ * ‖R‖) * ‖NormedSpace.exp (r • Mᵀ)‖ :=
        (Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ ((β * Real.exp (-α * r)) * ‖R‖) * (β * Real.exp (-α * r)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hM.2.2 r hr) (norm_nonneg _))
          (hM.transpose.2.2 r hr) (norm_nonneg _)
          (mul_nonneg (mul_nonneg hM.2.1.le (Real.exp_pos _).le) (norm_nonneg _))
    _ = β ^ 2 * (Real.exp (-α * r) * Real.exp (-α * r)) * ‖R‖ := by ring
    _ = β ^ 2 * Real.exp (-2 * α * r) * ‖R‖ := by rw [hexp]

private lemma l2_opNorm_sum_mul_transpose_le {n q : Type*} [Fintype n] [DecidableEq n]
    [Fintype q] [DecidableEq q] (G : q → Matrix n n ℝ) (R : Matrix n n ℝ) :
    ‖∑ k : q, G k * R * (G k)ᵀ‖ ≤ ‖blockRow G‖ ^ 2 * ‖R‖ := by
  rw [← blockRow_mul_one_kronecker_mul_blockRow_transpose G R]
  have hT : ‖(blockRow G)ᵀ‖ = ‖blockRow G‖ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.l2_opNorm_conjTranspose (blockRow G)
  calc ‖blockRow G * ((1 : Matrix q q ℝ) ⊗ₖ R) * (blockRow G)ᵀ‖
      ≤ (‖blockRow G‖ * ‖(1 : Matrix q q ℝ) ⊗ₖ R‖) * ‖(blockRow G)ᵀ‖ :=
        (Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ (‖blockRow G‖ * ‖R‖) * ‖blockRow G‖ := by
        rw [hT]; exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (l2_opNorm_one_kronecker_le R) (norm_nonneg _)) (norm_nonneg _)
    _ = ‖blockRow G‖ ^ 2 * ‖R‖ := by ring

private lemma l2_opNorm_exp_conj_sum_le {n q : Type*} [Fintype n] [DecidableEq n]
    [Fintype q] [DecidableEq q] {M : Matrix n n ℝ} {α β : ℝ} (Γ : ℝ)
    (hM : IsExpStableWith M α β) {r : ℝ} (hr : 0 ≤ r) (G : q → Matrix n n ℝ)
    (hG : ‖blockRow G‖ ^ 2 ≤ Γ) (R : Matrix n n ℝ) :
    ‖NormedSpace.exp (r • M) * (∑ k : q, G k * R * (G k)ᵀ) * NormedSpace.exp (r • Mᵀ)‖ ≤
      β ^ 2 * Real.exp (-2 * α * r) * (Γ * ‖R‖) :=
  (l2_opNorm_exp_conj_le hM hr _).trans <| mul_le_mul_of_nonneg_left
    ((l2_opNorm_sum_mul_transpose_le G R).trans (mul_le_mul_of_nonneg_right hG (norm_nonneg _)))
    (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)

private lemma exp_neg_two_mul_sum_succ (α : ℝ) {k : ℕ} (t : Fin (k + 2) → ℝ) :
    Real.exp (-2 * α * t (Fin.last (k + 1))) * Real.exp (-2 * α * ∑ s : Fin (k + 1), Fin.init t s) =
      Real.exp (-2 * α * ∑ s : Fin (k + 2), t s) := by
  rw [← Real.exp_add]; congr 1
  conv_rhs => rw [Fin.sum_univ_castSucc]
  simp only [Fin.init_def]; ring

private lemma mem_nonnegOrthant_init {k : ℕ} {t : Fin (k + 2) → ℝ}
    (ht : t ∈ nonnegOrthant (k + 2)) : Fin.init t ∈ nonnegOrthant (k + 1) :=
  mem_nonnegOrthant_iff.mpr fun j ↦ mem_nonnegOrthant_iff.mp ht (Fin.castSucc j)

variable {n : Type u} {m p : Type v} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Pointwise `L²`-operator norm bound for the reachability kernel outer product
`barP sys i t * (barP sys i t)ᵀ` on `nonnegOrthant (i + 1)`. -/
theorem norm_barP_mul_transpose_le {sys : System n m p} {α β : ℝ}
    (hA : IsExpStableWith sys.A α β) :
    ∀ (i : ℕ) {t : Fin (i + 1) → ℝ}, t ∈ nonnegOrthant (i + 1) →
      ‖barP sys i t * (barP sys i t)ᵀ‖ ≤
        β ^ (2 * (i + 1)) * Real.exp (-2 * α * ∑ s : Fin (i + 1), t s) *
          (gammaP sys) ^ i * ‖sys.B * sys.Bᵀ‖
  | 0, t, ht => by
      rw [barP_zero_mul_transpose, Fin.sum_univ_one, pow_zero, mul_one]
      simpa only [zero_add, mul_one] using
        l2_opNorm_exp_conj_le hA (mem_nonnegOrthant_iff.mp ht 0) (sys.B * sys.Bᵀ)
  | i + 1, t, ht => by
      have ih := norm_barP_mul_transpose_le hA i (mem_nonnegOrthant_init ht)
      rw [barP_succ_mul_transpose]
      calc _ ≤ β ^ 2 * Real.exp (-2 * α * t (Fin.last (i + 1))) *
              (gammaP sys * ‖barP sys i (Fin.init t) * (barP sys i (Fin.init t))ᵀ‖) :=
            l2_opNorm_exp_conj_sum_le (gammaP sys) hA (mem_nonnegOrthant_iff.mp ht _) sys.N le_rfl _
        _ ≤ β ^ 2 * Real.exp (-2 * α * t (Fin.last (i + 1))) *
              (gammaP sys * (β ^ (2 * (i + 1)) * Real.exp (-2 * α * ∑ s, Fin.init t s) *
                (gammaP sys) ^ i * ‖sys.B * sys.Bᵀ‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ih (gammaP_nonneg sys))
              (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
        _ = β ^ (2 * (i + 2)) * (Real.exp (-2 * α * t (Fin.last (i + 1))) *
              Real.exp (-2 * α * ∑ s, Fin.init t s)) * (gammaP sys) ^ (i + 1) *
              ‖sys.B * sys.Bᵀ‖ := by
            rw [show 2 * (i + 2) = 2 * (i + 1) + 2 by omega, pow_add, pow_succ]; ring
        _ = _ := by rw [exp_neg_two_mul_sum_succ]

private lemma norm_barP_mul_transpose_le_of_le {sys : System n m p} {α β Γ : ℝ}
    (hA : IsExpStableWith sys.A α β) (hΓ : gammaP sys ≤ Γ) (i : ℕ) {t : Fin (i + 1) → ℝ}
    (ht : t ∈ nonnegOrthant (i + 1)) :
    ‖barP sys i t * (barP sys i t)ᵀ‖ ≤
      β ^ (2 * (i + 1)) * Real.exp (-2 * α * ∑ s : Fin (i + 1), t s) * Γ ^ i * ‖sys.B * sys.Bᵀ‖ :=
  (norm_barP_mul_transpose_le hA i ht).trans <| mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (gammaP_nonneg sys) hΓ i)
      (mul_nonneg (pow_nonneg hA.2.1.le _) (Real.exp_pos _).le)) (norm_nonneg _)

variable [Fintype p] [DecidableEq p]

/-- Pointwise `L²`-operator norm bound for the mixed observability kernel outer product
`barQM sys φ i t * (barQM sys φ i t)ᵀ` on `nonnegOrthant (i + 1)`. -/
theorem norm_barQM_mul_transpose_le {sys : System n m p} {α β : ℝ}
    (hA : IsExpStableWith sys.A α β) (φ : m → ℝ) :
    ∀ (i : ℕ) {t : Fin (i + 1) → ℝ}, t ∈ nonnegOrthant (i + 1) →
      ‖barQM sys φ i t * (barQM sys φ i t)ᵀ‖ ≤
        β ^ (2 * (i + 1)) * Real.exp (-2 * α * ∑ s : Fin (i + 1), t s) *
          (gammaQM sys φ) ^ i * ((i : ℝ) * ‖sys.B * sys.Bᵀ‖ + ‖sys.Cᵀ * sys.C‖)
  | 0, t, ht => by
      rw [barQM_zero_mul_transpose, Fin.sum_univ_one, pow_zero, mul_one, Nat.cast_zero,
        zero_mul, zero_add]
      simpa only [zero_add, mul_one, Matrix.transpose_transpose] using
        l2_opNorm_exp_conj_le hA.transpose (mem_nonnegOrthant_iff.mp ht 0) (sys.Cᵀ * sys.C)
  | i + 1, t, ht => by
      have ihQ := norm_barQM_mul_transpose_le hA φ i (mem_nonnegOrthant_init ht)
      have hP_le := norm_barP_mul_transpose_le_of_le hA
        (le_max_left _ _ : gammaP sys ≤ gammaQM sys φ) i (mem_nonnegOrthant_init ht)
      have hGN : ‖sys.mathcalNTMixed φ‖ ^ 2 ≤ gammaQM sys φ :=
        (le_max_left _ _).trans (le_max_right _ _)
      have hGM : ‖sys.mathcalM‖ ^ 2 ≤ gammaQM sys φ := (le_max_right _ _).trans (le_max_right _ _)
      have hN_le : ‖∑ r : m, (φ r) ^ 2 • ((sys.N r)ᵀ *
            (barQM sys φ i (Fin.init t) * (barQM sys φ i (Fin.init t))ᵀ) * sys.N r)‖ ≤
          gammaQM sys φ * ‖barQM sys φ i (Fin.init t) * (barQM sys φ i (Fin.init t))ᵀ‖ := by
        rw [show (∑ r : m, (φ r) ^ 2 • ((sys.N r)ᵀ *
              (barQM sys φ i (Fin.init t) * (barQM sys φ i (Fin.init t))ᵀ) * sys.N r)) =
            ∑ r : m, (φ r • (sys.N r)ᵀ) *
              (barQM sys φ i (Fin.init t) * (barQM sys φ i (Fin.init t))ᵀ) *
              (φ r • (sys.N r)ᵀ)ᵀ from Finset.sum_congr rfl fun r _ ↦ by
          simp only [Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.smul_mul,
            Matrix.mul_smul, smul_smul, sq]]
        exact (l2_opNorm_sum_mul_transpose_le (fun r ↦ φ r • (sys.N r)ᵀ) _).trans
          (mul_le_mul_of_nonneg_right hGN (norm_nonneg _))
      have hM_le : ‖∑ j : p, sys.M j *
            (barP sys i (Fin.init t) * (barP sys i (Fin.init t))ᵀ) * (sys.M j)ᵀ‖ ≤
          gammaQM sys φ * ‖barP sys i (Fin.init t) * (barP sys i (Fin.init t))ᵀ‖ :=
        (l2_opNorm_sum_mul_transpose_le sys.M _).trans
          (mul_le_mul_of_nonneg_right hGM (norm_nonneg _))
      rw [barQM_succ_mul_transpose]
      have hexp := l2_opNorm_exp_conj_le hA.transpose
        (mem_nonnegOrthant_iff.mp ht (Fin.last (i + 1)))
        ((∑ r : m, (φ r) ^ 2 • ((sys.N r)ᵀ *
          (barQM sys φ i (Fin.init t) * (barQM sys φ i (Fin.init t))ᵀ) * sys.N r)) +
        ∑ j : p, sys.M j * (barP sys i (Fin.init t) * (barP sys i (Fin.init t))ᵀ) * (sys.M j)ᵀ)
      simp only [Matrix.transpose_transpose] at hexp
      calc _ ≤ β ^ 2 * Real.exp (-2 * α * t (Fin.last (i + 1))) *
              (gammaQM sys φ * (‖barQM sys φ i (Fin.init t) * (barQM sys φ i (Fin.init t))ᵀ‖ +
                ‖barP sys i (Fin.init t) * (barP sys i (Fin.init t))ᵀ‖)) :=
            hexp.trans <| mul_le_mul_of_nonneg_left
              (by rw [mul_add]; exact (norm_add_le _ _).trans (add_le_add hN_le hM_le))
              (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
        _ ≤ β ^ 2 * Real.exp (-2 * α * t (Fin.last (i + 1))) * (gammaQM sys φ *
              (β ^ (2 * (i + 1)) * Real.exp (-2 * α * ∑ s, Fin.init t s) * (gammaQM sys φ) ^ i *
                ((i : ℝ) * ‖sys.B * sys.Bᵀ‖ + ‖sys.Cᵀ * sys.C‖) +
              β ^ (2 * (i + 1)) * Real.exp (-2 * α * ∑ s, Fin.init t s) * (gammaQM sys φ) ^ i *
                ‖sys.B * sys.Bᵀ‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (add_le_add ihQ hP_le) (gammaQM_nonneg sys φ))
              (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
        _ = β ^ (2 * (i + 2)) * (Real.exp (-2 * α * t (Fin.last (i + 1))) *
              Real.exp (-2 * α * ∑ s, Fin.init t s)) * (gammaQM sys φ) ^ (i + 1) *
              (((i + 1 : ℕ) : ℝ) * ‖sys.B * sys.Bᵀ‖ + ‖sys.Cᵀ * sys.C‖) := by
            rw [show 2 * (i + 2) = 2 * (i + 1) + 2 by omega, pow_add, pow_succ, Nat.cast_add,
              Nat.cast_one]; ring
        _ = _ := by rw [exp_neg_two_mul_sum_succ]

/-- Pointwise `L²`-operator norm bound for the standard observability kernel outer product
`barQS sys i t * (barQS sys i t)ᵀ` on `nonnegOrthant (i + 1)`. -/
theorem norm_barQS_mul_transpose_le {sys : System n m p} {α β : ℝ}
    (hA : IsExpStableWith sys.A α β) (i : ℕ) {t : Fin (i + 1) → ℝ}
    (ht : t ∈ nonnegOrthant (i + 1)) :
    ‖barQS sys i t * (barQS sys i t)ᵀ‖ ≤
      β ^ (2 * (i + 1)) * Real.exp (-2 * α * ∑ s : Fin (i + 1), t s) *
        (gammaQS sys) ^ i * ((i : ℝ) * ‖sys.B * sys.Bᵀ‖ + ‖sys.Cᵀ * sys.C‖) := by
  simpa only [barQM_one, gammaQM_one] using norm_barQM_mul_transpose_le hA (fun _ ↦ 1) i ht

/-- Pointwise `L²`-operator norm bound for `barQA sys 0 t * (barQA sys 0 t)ᵀ` (`i = 0`). -/
theorem norm_barQA_zero_mul_transpose_le {sys : System n m p} {α β : ℝ}
    (hA : IsExpStableWith sys.A α β) {t : Fin 1 → ℝ} (ht : t ∈ nonnegOrthant 1) :
    ‖barQA sys 0 t * (barQA sys 0 t)ᵀ‖ ≤ β ^ 2 * Real.exp (-2 * α * t 0) * ‖sys.Cᵀ * sys.C‖ := by
  rw [barQA_zero_mul_transpose]
  simpa only [Matrix.transpose_transpose] using
    l2_opNorm_exp_conj_le hA.transpose (mem_nonnegOrthant_iff.mp ht 0) (sys.Cᵀ * sys.C)

/-- Pointwise `L²`-operator norm bound for `barQA sys (i + 1) t * (barQA sys (i + 1) t)ᵀ`. -/
theorem norm_barQA_succ_mul_transpose_le {sys : System n m p} {α β : ℝ}
    (hA : IsExpStableWith sys.A α β) (i : ℕ) {t : Fin (i + 2) → ℝ}
    (ht : t ∈ nonnegOrthant (i + 2)) :
    ‖barQA sys (i + 1) t * (barQA sys (i + 1) t)ᵀ‖ ≤
      β ^ (2 * (i + 2)) * Real.exp (-2 * α * ∑ s : Fin (i + 2), t s) *
        (gammaQA sys) ^ (i + 1) * ‖sys.B * sys.Bᵀ‖ := by
  have hP := norm_barP_mul_transpose_le_of_le hA (le_max_left _ _ : gammaP sys ≤ gammaQA sys)
    i (mem_nonnegOrthant_init ht)
  rw [barQA_succ_mul_transpose]
  calc _ ≤ β ^ 2 * Real.exp (-2 * α * t (Fin.last (i + 1))) *
          (gammaQA sys * ‖barP sys i (Fin.init t) * (barP sys i (Fin.init t))ᵀ‖) := by
        simpa only [Matrix.transpose_transpose] using
          l2_opNorm_exp_conj_sum_le (gammaQA sys) hA.transpose (mem_nonnegOrthant_iff.mp ht _) sys.M
            (le_max_right _ _) _
    _ ≤ β ^ 2 * Real.exp (-2 * α * t (Fin.last (i + 1))) *
          (gammaQA sys * (β ^ (2 * (i + 1)) * Real.exp (-2 * α * ∑ s, Fin.init t s) *
            (gammaQA sys) ^ i * ‖sys.B * sys.Bᵀ‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP (gammaQA_nonneg sys))
          (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
    _ = β ^ (2 * (i + 2)) * (Real.exp (-2 * α * t (Fin.last (i + 1))) *
          Real.exp (-2 * α * ∑ s, Fin.init t s)) * (gammaQA sys) ^ (i + 1) * ‖sys.B * sys.Bᵀ‖ := by
        rw [show 2 * (i + 2) = 2 * (i + 1) + 2 by omega, pow_add, pow_succ]; ring
    _ = _ := by rw [exp_neg_two_mul_sum_succ]

/-- Pointwise `L²`-operator norm bound for the bilinear observability kernel outer product
`barQB sys i t * (barQB sys i t)ᵀ` on `nonnegOrthant (i + 1)`. -/
theorem norm_barQB_mul_transpose_le {sys : System n m p} {α β : ℝ}
    (hA : IsExpStableWith sys.A α β) :
    ∀ (i : ℕ) {t : Fin (i + 1) → ℝ}, t ∈ nonnegOrthant (i + 1) →
      ‖barQB sys i t * (barQB sys i t)ᵀ‖ ≤
        β ^ (2 * (i + 1)) * Real.exp (-2 * α * ∑ s : Fin (i + 1), t s) *
          (gammaQS sys) ^ i * ‖sys.Cᵀ * sys.C‖
  | 0, t, ht => by
      rw [barQB_zero_mul_transpose, Fin.sum_univ_one, pow_zero, mul_one]
      simpa only [zero_add, mul_one, Matrix.transpose_transpose] using
        l2_opNorm_exp_conj_le hA.transpose (mem_nonnegOrthant_iff.mp ht 0) (sys.Cᵀ * sys.C)
  | i + 1, t, ht => by
      have ih := norm_barQB_mul_transpose_le hA i (mem_nonnegOrthant_init ht)
      rw [barQB_succ_mul_transpose]
      calc _ ≤ β ^ 2 * Real.exp (-2 * α * t (Fin.last (i + 1))) *
              (gammaQS sys * ‖barQB sys i (Fin.init t) * (barQB sys i (Fin.init t))ᵀ‖) := by
            simpa only [Matrix.transpose_transpose] using
              l2_opNorm_exp_conj_sum_le (gammaQS sys) hA.transpose (mem_nonnegOrthant_iff.mp ht _)
                (fun r ↦ (sys.N r)ᵀ) ((le_max_left _ _).trans (le_max_right _ _)) _
        _ ≤ β ^ 2 * Real.exp (-2 * α * t (Fin.last (i + 1))) *
              (gammaQS sys * (β ^ (2 * (i + 1)) * Real.exp (-2 * α * ∑ s, Fin.init t s) *
                (gammaQS sys) ^ i * ‖sys.Cᵀ * sys.C‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ih (gammaQS_nonneg sys))
              (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
        _ = β ^ (2 * (i + 2)) * (Real.exp (-2 * α * t (Fin.last (i + 1))) *
              Real.exp (-2 * α * ∑ s, Fin.init t s)) * (gammaQS sys) ^ (i + 1) *
              ‖sys.Cᵀ * sys.C‖ := by
            rw [show 2 * (i + 2) = 2 * (i + 1) + 2 by omega, pow_add, pow_succ]; ring
        _ = _ := by rw [exp_neg_two_mul_sum_succ]

/-- Pointwise `L²`-operator norm bound for Padhi's mixed bilinear-quadratic kernel outer product
`barQPair sys i j s t * (barQPair sys i j s t)ᵀ`. -/
theorem norm_barQPair_mul_transpose_le {sys : System n m p} {α β : ℝ}
    (hA : IsExpStableWith sys.A α β) :
    ∀ (i j : ℕ) {s : Fin (i + 1) → ℝ} {t : Fin (j + 1) → ℝ},
      s ∈ nonnegOrthant (i + 1) → t ∈ nonnegOrthant (j + 1) →
      ‖barQPair sys i j s t * (barQPair sys i j s t)ᵀ‖ ≤
        (β ^ (2 * (i + 1)) * Real.exp (-2 * α * ∑ u : Fin (i + 1), s u) *
          (gammaQS sys) ^ (i + 1)) *
        (β ^ (2 * (j + 1)) * Real.exp (-2 * α * ∑ v : Fin (j + 1), t v) *
          (gammaQS sys) ^ j * ‖sys.B * sys.Bᵀ‖)
  | 0, j, s, t, hs, ht => by
      have hP := norm_barP_mul_transpose_le_of_le hA (le_max_left _ _ : gammaP sys ≤ gammaQS sys)
        j ht
      rw [barQPair_zero_mul_transpose, Fin.sum_univ_one]
      calc _ ≤ β ^ 2 * Real.exp (-2 * α * s 0) *
              (gammaQS sys * ‖barP sys j t * (barP sys j t)ᵀ‖) := by
            simpa only [Matrix.transpose_transpose] using
              l2_opNorm_exp_conj_sum_le (gammaQS sys) hA.transpose (mem_nonnegOrthant_iff.mp hs 0)
                sys.M ((le_max_right _ _).trans (le_max_right _ _)) _
        _ ≤ β ^ 2 * Real.exp (-2 * α * s 0) * (gammaQS sys *
              (β ^ (2 * (j + 1)) * Real.exp (-2 * α * ∑ v, t v) *
                (gammaQS sys) ^ j * ‖sys.B * sys.Bᵀ‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP (gammaQS_nonneg sys))
              (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
        _ = _ := by ring
  | i + 1, j, s, t, hs, ht => by
      have ih := norm_barQPair_mul_transpose_le hA i j (mem_nonnegOrthant_init hs) ht
      rw [barQPair_succ_mul_transpose]
      calc _ ≤ β ^ 2 * Real.exp (-2 * α * s (Fin.last (i + 1))) *
              (gammaQS sys *
                ‖barQPair sys i j (Fin.init s) t * (barQPair sys i j (Fin.init s) t)ᵀ‖) := by
            simpa only [Matrix.transpose_transpose] using
              l2_opNorm_exp_conj_sum_le (gammaQS sys) hA.transpose (mem_nonnegOrthant_iff.mp hs _)
                (fun r ↦ (sys.N r)ᵀ) ((le_max_left _ _).trans (le_max_right _ _)) _
        _ ≤ β ^ 2 * Real.exp (-2 * α * s (Fin.last (i + 1))) *
              (gammaQS sys * ((β ^ (2 * (i + 1)) * Real.exp (-2 * α * ∑ u, Fin.init s u) *
                (gammaQS sys) ^ (i + 1)) * (β ^ (2 * (j + 1)) * Real.exp (-2 * α * ∑ v, t v) *
                (gammaQS sys) ^ j * ‖sys.B * sys.Bᵀ‖))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ih (gammaQS_nonneg sys))
              (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
        _ = (β ^ (2 * (i + 2)) * (Real.exp (-2 * α * s (Fin.last (i + 1))) *
              Real.exp (-2 * α * ∑ u, Fin.init s u)) * (gammaQS sys) ^ (i + 2)) *
              (β ^ (2 * (j + 1)) * Real.exp (-2 * α * ∑ v, t v) *
                (gammaQS sys) ^ j * ‖sys.B * sys.Bᵀ‖) := by
            rw [show 2 * (i + 2) = 2 * (i + 1) + 2 by omega, pow_add, pow_succ (gammaQS sys)]; ring
        _ = _ := by rw [exp_neg_two_mul_sum_succ]

end PointwiseKernelBounds

/-! ### 3. Orthant Exponential Integral, Gramian Existence, and Sum-of-Squares Bounds -/

section OrthantIntegralAndTheorem41

/-- Integrability of `t ↦ exp(-c * ∑ s, t s)` on `nonnegOrthant k` for `c > 0`. -/
theorem integrableOn_exp_neg_sum_nonnegOrthant (k : ℕ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : Fin k → ℝ ↦ Real.exp (-c * ∑ s : Fin k, t s)) (nonnegOrthant k) := by
  have hvol : (volume : Measure (Fin k → ℝ)).restrict (nonnegOrthant k) =
      Measure.pi (fun _ : Fin k ↦ (volume : Measure ℝ).restrict (Set.Ici (0 : ℝ))) :=
    Measure.restrict_pi_pi (μ := fun _ : Fin k ↦ (volume : Measure ℝ)) (fun _ ↦ Set.Ici (0 : ℝ))
  rw [IntegrableOn, hvol, show (fun t : Fin k → ℝ ↦ Real.exp (-c * ∑ s : Fin k, t s)) =
      fun t ↦ ∏ s : Fin k, Real.exp (-c * t s) from
    funext fun t ↦ by rw [Finset.mul_sum, Real.exp_sum]]
  exact Integrable.fintype_prod fun _ ↦
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr (integrableOn_exp_mul_Ioi (by linarith) 0)

/-- Exact orthant exponential integral: `∫ t in nonnegOrthant k, exp(-c * ∑ s, t s) = c⁻¹ ^ k`. -/
theorem setIntegral_exp_neg_sum_nonnegOrthant (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∫ t in nonnegOrthant k, Real.exp (-c * ∑ s : Fin k, t s) = c⁻¹ ^ k := by
  have hvol : (volume : Measure (Fin k → ℝ)).restrict (nonnegOrthant k) =
      Measure.pi (fun _ : Fin k ↦ (volume : Measure ℝ).restrict (Set.Ici (0 : ℝ))) :=
    Measure.restrict_pi_pi (μ := fun _ : Fin k ↦ (volume : Measure ℝ)) (fun _ ↦ Set.Ici (0 : ℝ))
  rw [hvol, show (fun t : Fin k → ℝ ↦ Real.exp (-c * ∑ s : Fin k, t s)) =
      fun t ↦ ∏ s : Fin k, Real.exp (-c * t s) from
        funext fun t ↦ by rw [Finset.mul_sum, Real.exp_sum],
    integral_fintype_prod_eq_pow (f := fun r ↦ Real.exp (-c * r))
      (μ := (volume : Measure ℝ).restrict (Set.Ici (0 : ℝ)))]
  simp only [Fintype.card_fin]
  rw [integral_Ici_eq_integral_Ioi, integral_exp_mul_Ioi (by linarith) 0]; simp

private lemma ofBilinear_A' {n m p : Type*} (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix p n ℝ) (N : m → Matrix n n ℝ) : (System.ofBilinear A B C N).A = A := rfl
private lemma ofBilinear_B' {n m p : Type*} (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix p n ℝ) (N : m → Matrix n n ℝ) : (System.ofBilinear A B C N).B = B := rfl
private lemma ofBilinear_C' {n m p : Type*} (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix p n ℝ) (N : m → Matrix n n ℝ) : (System.ofBilinear A B C N).C = C := rfl
private lemma ofBilinear_N' {n m p : Type*} (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix p n ℝ) (N : m → Matrix n n ℝ) : (System.ofBilinear A B C N).N = N := rfl
private lemma ofBilinear_M' {n m p : Type*} (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix p n ℝ) (N : m → Matrix n n ℝ) (j : p) : (System.ofBilinear A B C N).M j = 0 := rfl

private lemma ratio_lt_one_of_gamma_lt {α β Γ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hΓ : Γ < 2 * α / β ^ 2) : β ^ 2 * Γ / (2 * α) < 1 := by
  have hβ2 : 0 < β ^ 2 := sq_pos_of_pos hβ
  rw [div_lt_one (by linarith)]
  exact (mul_lt_mul_of_pos_left hΓ hβ2).trans_eq (mul_div_cancel₀ _ hβ2.ne')

private lemma integrableOn_exp_neg_two_mul_sum (k : ℕ) {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun t : Fin k → ℝ ↦ Real.exp (-2 * α * ∑ s : Fin k, t s)) (nonnegOrthant k) := by
  simpa only [neg_mul] using integrableOn_exp_neg_sum_nonnegOrthant k (by linarith : 0 < 2 * α)

private lemma setIntegral_exp_neg_two_mul_sum (k : ℕ) {α : ℝ} (hα : 0 < α) :
    ∫ t in nonnegOrthant k, Real.exp (-2 * α * ∑ s : Fin k, t s) = (2 * α)⁻¹ ^ k := by
  simpa only [neg_mul] using setIntegral_exp_neg_sum_nonnegOrthant k (by linarith : 0 < 2 * α)

private lemma norm_setIntegral_orthant_le {k : ℕ} {α β Γ C : ℝ} {n : Type*} [Fintype n]
    [DecidableEq n] (hα : 0 < α) {F : (Fin (k + 1) → ℝ) → Matrix n n ℝ}
    (hInt : IntegrableOn F (nonnegOrthant (k + 1)))
    (hF : ∀ t ∈ nonnegOrthant (k + 1),
      ‖F t‖ ≤ β ^ (2 * (k + 1)) * Real.exp (-2 * α * ∑ s, t s) * Γ ^ k * C) :
    ‖∫ t in nonnegOrthant (k + 1), F t‖ ≤
      (β ^ 2 / (2 * α)) * (β ^ 2 * Γ / (2 * α)) ^ k * C := by
  have hbound_int : IntegrableOn (fun t : Fin (k + 1) → ℝ ↦
      β ^ (2 * (k + 1)) * Real.exp (-2 * α * ∑ s, t s) * Γ ^ k * C) (nonnegOrthant (k + 1)) :=
    (((integrableOn_exp_neg_two_mul_sum (k + 1) hα).const_mul _).mul_const _).mul_const _
  calc ‖∫ t in nonnegOrthant (k + 1), F t‖
      ≤ ∫ t in nonnegOrthant (k + 1), ‖F t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in nonnegOrthant (k + 1),
          β ^ (2 * (k + 1)) * Real.exp (-2 * α * ∑ s, t s) * Γ ^ k * C :=
        setIntegral_mono_on hInt.norm hbound_int (measurableSet_nonnegOrthant (k + 1)) hF
    _ = β ^ (2 * (k + 1)) * (2 * α)⁻¹ ^ (k + 1) * Γ ^ k * C := by
        rw [integral_mul_const, integral_mul_const, integral_const_mul,
          setIntegral_exp_neg_two_mul_sum (k + 1) hα]
    _ = (β ^ 2 / (2 * α)) * (β ^ 2 * Γ / (2 * α)) ^ k * C := by
        rw [show β ^ (2 * (k + 1)) = β ^ 2 * (β ^ 2) ^ k by
          rw [mul_add, mul_one, pow_add, pow_mul, mul_comm],
          pow_succ', div_pow, mul_pow, div_eq_mul_inv, div_eq_mul_inv, inv_pow]; ring

universe u v
variable {n : Type u} {m p : Type v} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

private lemma reachTerm_zero' (sys : System n m p) : reachTerm sys 0 = 0 := rfl
private lemma reachTerm_succ' (sys : System n m p) (k : ℕ) :
    reachTerm sys (k + 1) = ∫ t in nonnegOrthant (k + 1), barP sys k t * (barP sys k t)ᵀ := rfl

/-- Explicit `L²`-operator norm bound on each reachability Gramian term `P_{i+1}`. -/
theorem norm_reachTerm_succ_le {sys : System n m p} {α β : ℝ}
    (hA : IsExpStableWith sys.A α β) (i : ℕ) :
    ‖reachTerm sys (i + 1)‖ ≤
      (β ^ 2 / (2 * α)) * (β ^ 2 * gammaP sys / (2 * α)) ^ i * ‖sys.B * sys.Bᵀ‖ :=
  norm_setIntegral_orthant_le hA.1 (integrableOn_barP_outer hA.isHurwitzStable i)
    fun _ ht ↦ norm_barP_mul_transpose_le hA i ht

/-- If `IsExpStableWith sys.A α β` and `Γ_P < 2α / β²`, then the reachability Gramian `P` exists
(`ExistsReachGramian sys`). -/
theorem existsReachGramian_of_gammaP_lt {sys : System n m p} {α β : ℝ}
    (hA : IsExpStableWith sys.A α β) (hΓ : gammaP sys < 2 * α / β ^ 2) :
    ExistsReachGramian sys := by
  refine ⟨fun k ↦ integrableOn_barP_outer hA.isHurwitzStable k, ?_⟩
  let r : ℝ := β ^ 2 * gammaP sys / (2 * α)
  have hr0 : 0 ≤ r := div_nonneg (mul_nonneg (sq_nonneg _) (gammaP_nonneg sys)) (by linarith [hA.1])
  have hr1 : r < 1 := ratio_lt_one_of_gamma_lt hA.1 hA.2.1 hΓ
  rw [← summable_nat_add_iff 1]
  exact Summable.of_norm_bounded (((summable_geometric_of_lt_one hr0 hr1).mul_left _).mul_right _)
    fun i ↦ norm_reachTerm_succ_le hA i

/-- Sum-of-squares upper bound `Γ_P = ‖𝒩‖² ≤ ∑ k, ‖N_k‖²`. -/
theorem gammaP_le_sum_sq (sys : System n m p) : gammaP sys ≤ ∑ k : m, ‖sys.N k‖ ^ 2 :=
  l2_opNorm_blockRow_sq_le sys.N

/-- Sum-of-squares upper bound `‖𝒩_T‖² ≤ ∑ k, ‖N_k‖²`. -/
theorem norm_mathcalNT_sq_le_sum_sq (sys : System n m p) :
    ‖sys.mathcalNT‖ ^ 2 ≤ ∑ k : m, ‖sys.N k‖ ^ 2 :=
  (l2_opNorm_blockRow_sq_le (fun k ↦ (sys.N k)ᵀ)).trans_eq <| Finset.sum_congr rfl fun k _ ↦ by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      congrArg (· ^ 2) (Matrix.l2_opNorm_conjTranspose (sys.N k))

/-- If `IsExpStableWith sys.A α β` and `∑ k, ‖N_k‖² < 2α / β²`, then `ExistsReachGramian sys`. -/
theorem existsReachGramian_of_sum_sq_lt {sys : System n m p} {α β : ℝ}
    (hA : IsExpStableWith sys.A α β) (hN : ∑ k : m, ‖sys.N k‖ ^ 2 < 2 * α / β ^ 2) :
    ExistsReachGramian sys :=
  existsReachGramian_of_gammaP_lt hA ((gammaP_le_sum_sq sys).trans_lt hN)

variable [Fintype p] [DecidableEq p]

private lemma barQB_outer_eq_barQS_ofBilinear (sys : System n m p) :
    ∀ (k : ℕ) (t : Fin (k + 1) → ℝ),
      barQB sys k t * (barQB sys k t)ᵀ =
        barQS (System.ofBilinear sys.A 0 sys.C sys.N) k t *
          (barQS (System.ofBilinear sys.A 0 sys.C sys.N) k t)ᵀ
  | 0, t => by rw [barQB_zero_mul_transpose, barQS_zero_mul_transpose]; rfl
  | k + 1, t => by
      rw [barQB_succ_mul_transpose, barQS_succ_mul_transpose]
      simp [ofBilinear_A', ofBilinear_N', ofBilinear_M',
        barQB_outer_eq_barQS_ofBilinear sys k (Fin.init t)]

omit [DecidableEq p] in
private lemma obsBilinearTerm_zero' (sys : System n m p) : obsBilinearTerm sys 0 = 0 := rfl
omit [DecidableEq p] in
private lemma obsBilinearTerm_succ' (sys : System n m p) (k : ℕ) :
    obsBilinearTerm sys (k + 1) =
      ∫ t in nonnegOrthant (k + 1), barQB sys k t * (barQB sys k t)ᵀ := rfl
private lemma obsStdTerm_zero' (sys : System n m p) : obsStdTerm sys 0 = 0 := rfl
private lemma obsStdTerm_succ' (sys : System n m p) (k : ℕ) :
    obsStdTerm sys (k + 1) = ∫ t in nonnegOrthant (k + 1), barQS sys k t * (barQS sys k t)ᵀ := rfl
private lemma obsPadhiPairTerm_zero_left' (sys : System n m p) (j : ℕ) :
    obsPadhiPairTerm sys 0 j = 0 := rfl
private lemma obsPadhiPairTerm_zero_right' (sys : System n m p) (i : ℕ) :
    obsPadhiPairTerm sys i 0 = 0 := by cases i <;> rfl
private lemma obsPadhiPairTerm_succ' (sys : System n m p) (k l : ℕ) :
    obsPadhiPairTerm sys (k + 1) (l + 1) =
      ∫ z in nonnegOrthant (k + 1) ×ˢ nonnegOrthant (l + 1),
        barQPair sys k l z.1 z.2 * (barQPair sys k l z.1 z.2)ᵀ := rfl
omit [DecidableEq p] in
private lemma obsBilinearGramian_eq' (sys : System n m p) :
    obsBilinearGramian sys = ∑' i : ℕ, obsBilinearTerm sys i := rfl
private lemma obsStdGramian_eq' (sys : System n m p) :
    obsStdGramian sys = ∑' i : ℕ, obsStdTerm sys i := rfl
private lemma obsPadhiGramian_eq' (sys : System n m p) :
    obsPadhiGramian sys =
      obsBilinearGramian sys + ∑' q : ℕ × ℕ, obsPadhiPairTerm sys q.1 q.2 := rfl

/-- If `IsExpStableWith sys.A α β` and `Γ_{Q^M}(φ) < 2α / β²`, then the mixed observability
Gramian `Q^M(φ)` exists (`ExistsObsMixedGramian sys φ`). -/
theorem existsObsMixedGramian_of_gammaQM_lt {sys : System n m p} {α β : ℝ} (φ : m → ℝ)
    (hA : IsExpStableWith sys.A α β) (hΓ : gammaQM sys φ < 2 * α / β ^ 2) :
    ExistsObsMixedGramian sys φ := by
  refine ⟨fun k ↦ integrableOn_barQM_outer hA.isHurwitzStable φ k, ?_⟩
  let r : ℝ := β ^ 2 * gammaQM sys φ / (2 * α)
  have hr0 : 0 ≤ r :=
    div_nonneg (mul_nonneg (sq_nonneg _) (gammaQM_nonneg sys φ)) (by linarith [hA.1])
  have hr1 : r < 1 := ratio_lt_one_of_gamma_lt hA.1 hA.2.1 hΓ
  have hsum1 : Summable (fun i : ℕ ↦ (β ^ 2 / (2 * α)) * ((i : ℝ) * r ^ i) * ‖sys.B * sys.Bᵀ‖) := by
    have hs := summable_pow_mul_geometric_of_norm_lt_one 1 (by rwa [Real.norm_of_nonneg hr0])
    simp only [pow_one] at hs; exact (hs.mul_left _).mul_right _
  have hsum2 : Summable (fun i : ℕ ↦ (β ^ 2 / (2 * α)) * r ^ i * ‖sys.Cᵀ * sys.C‖) :=
    ((summable_geometric_of_lt_one hr0 hr1).mul_left _).mul_right _
  rw [← summable_nat_add_iff 1]
  refine Summable.of_norm_bounded (hsum1.add hsum2) fun i ↦ ?_
  exact (norm_setIntegral_orthant_le hA.1 (integrableOn_barQM_outer hA.isHurwitzStable φ i)
    fun _ ht ↦ norm_barQM_mul_transpose_le hA φ i ht).trans_eq (by dsimp [r]; ring)

/-- If `IsExpStableWith sys.A α β` and `Γ_{Q^S} < 2α / β²`, then the standard observability
Gramian `Q^S` exists (`ExistsObsStdGramian sys`). -/
theorem existsObsStdGramian_of_gammaQS_lt {sys : System n m p} {α β : ℝ}
    (hA : IsExpStableWith sys.A α β) (hΓ : gammaQS sys < 2 * α / β ^ 2) :
    ExistsObsStdGramian sys := by
  have hQM := existsObsMixedGramian_of_gammaQM_lt (fun _ ↦ 1) hA
    (by simpa only [gammaQM_one] using hΓ)
  exact ⟨fun k ↦ by simpa only [barQM_one] using hQM.1 k,
    by simpa only [funext (obsMixedTerm_one sys)] using hQM.2⟩

/-- Existence of the bilinear observability Gramian `Q^B` under `Γ_{Q^S} < 2α / β²`. -/
theorem existsObsBilinearGramian_of_gammaQS_lt {sys : System n m p} {α β : ℝ}
    (hA : IsExpStableWith sys.A α β) (hΓ : gammaQS sys < 2 * α / β ^ 2) :
    ExistsObsBilinearGramian sys := by
  refine ⟨fun k ↦ integrableOn_barQB_outer hA.isHurwitzStable k, ?_⟩
  let r : ℝ := β ^ 2 * gammaQS sys / (2 * α)
  have hr0 : 0 ≤ r :=
    div_nonneg (mul_nonneg (sq_nonneg _) (gammaQS_nonneg sys)) (by linarith [hA.1])
  have hr1 : r < 1 := ratio_lt_one_of_gamma_lt hA.1 hA.2.1 hΓ
  rw [← summable_nat_add_iff 1]
  exact Summable.of_norm_bounded
    (((summable_geometric_of_lt_one hr0 hr1).mul_left _).mul_right _) fun i ↦
      norm_setIntegral_orthant_le hA.1 (integrableOn_barQB_outer hA.isHurwitzStable i)
        fun _ ht ↦ norm_barQB_mul_transpose_le hA i ht

private lemma norm_obsPadhiPairTerm_succ_le {sys : System n m p} {α β : ℝ}
    (hA : IsExpStableWith sys.A α β) (i j : ℕ) :
    ‖obsPadhiPairTerm sys (i + 1) (j + 1)‖ ≤
      (β ^ 2 * gammaQS sys / (2 * α)) ^ (i + 1) *
        ((β ^ 2 / (2 * α)) * (β ^ 2 * gammaQS sys / (2 * α)) ^ j * ‖sys.B * sys.Bᵀ‖) := by
  rw [obsPadhiPairTerm_succ']
  have h1 : IntegrableOn (fun s : Fin (i + 1) → ℝ ↦
      β ^ (2 * (i + 1)) * Real.exp (-2 * α * ∑ u, s u) * (gammaQS sys) ^ (i + 1))
      (nonnegOrthant (i + 1)) :=
    ((integrableOn_exp_neg_two_mul_sum (i + 1) hA.1).const_mul _).mul_const _
  have h2 : IntegrableOn (fun t : Fin (j + 1) → ℝ ↦
      β ^ (2 * (j + 1)) * Real.exp (-2 * α * ∑ v, t v) * (gammaQS sys) ^ j * ‖sys.B * sys.Bᵀ‖)
      (nonnegOrthant (j + 1)) :=
    (((integrableOn_exp_neg_two_mul_sum (j + 1) hA.1).const_mul _).mul_const _).mul_const _
  have hbound_int : IntegrableOn (fun z : (Fin (i + 1) → ℝ) × (Fin (j + 1) → ℝ) ↦
      (β ^ (2 * (i + 1)) * Real.exp (-2 * α * ∑ u, z.1 u) * (gammaQS sys) ^ (i + 1)) *
      (β ^ (2 * (j + 1)) * Real.exp (-2 * α * ∑ v, z.2 v) * (gammaQS sys) ^ j *
        ‖sys.B * sys.Bᵀ‖)) (nonnegOrthant (i + 1) ×ˢ nonnegOrthant (j + 1)) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]; exact h1.mul_prod h2
  calc ‖∫ z in nonnegOrthant (i + 1) ×ˢ nonnegOrthant (j + 1),
          barQPair sys i j z.1 z.2 * (barQPair sys i j z.1 z.2)ᵀ‖
      ≤ ∫ z in nonnegOrthant (i + 1) ×ˢ nonnegOrthant (j + 1),
          ‖barQPair sys i j z.1 z.2 * (barQPair sys i j z.1 z.2)ᵀ‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ z in nonnegOrthant (i + 1) ×ˢ nonnegOrthant (j + 1),
          (β ^ (2 * (i + 1)) * Real.exp (-2 * α * ∑ u, z.1 u) * (gammaQS sys) ^ (i + 1)) *
          (β ^ (2 * (j + 1)) * Real.exp (-2 * α * ∑ v, z.2 v) * (gammaQS sys) ^ j *
            ‖sys.B * sys.Bᵀ‖) :=
        setIntegral_mono_on (integrableOn_barQPair_outer hA.isHurwitzStable i j).norm
          hbound_int ((measurableSet_nonnegOrthant _).prod (measurableSet_nonnegOrthant _))
          fun z hz ↦ norm_barQPair_mul_transpose_le hA i j hz.1 hz.2
    _ = (β ^ (2 * (i + 1)) * (2 * α)⁻¹ ^ (i + 1) * (gammaQS sys) ^ (i + 1)) *
        (β ^ (2 * (j + 1)) * (2 * α)⁻¹ ^ (j + 1) * (gammaQS sys) ^ j * ‖sys.B * sys.Bᵀ‖) := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
          integral_prod_mul
            (f := fun s : Fin (i + 1) → ℝ ↦
              β ^ (2 * (i + 1)) * Real.exp (-2 * α * ∑ u, s u) * (gammaQS sys) ^ (i + 1))
            (g := fun t : Fin (j + 1) → ℝ ↦
              β ^ (2 * (j + 1)) * Real.exp (-2 * α * ∑ v, t v) * (gammaQS sys) ^ j *
                ‖sys.B * sys.Bᵀ‖),
          integral_mul_const, integral_const_mul, setIntegral_exp_neg_two_mul_sum (i + 1) hA.1,
          integral_mul_const, integral_mul_const, integral_const_mul,
          setIntegral_exp_neg_two_mul_sum (j + 1) hA.1]
    _ = (β ^ 2 * gammaQS sys / (2 * α)) ^ (i + 1) *
        ((β ^ 2 / (2 * α)) * (β ^ 2 * gammaQS sys / (2 * α)) ^ j * ‖sys.B * sys.Bᵀ‖) := by
        rw [show β ^ (2 * (i + 1)) = (β ^ 2) ^ (i + 1) by rw [pow_mul],
          show β ^ (2 * (j + 1)) = β ^ 2 * (β ^ 2) ^ j by
            rw [mul_add, mul_one, pow_add, pow_mul, mul_comm], pow_succ' (2 * α)⁻¹ j]
        simp only [mul_pow, div_eq_mul_inv, inv_pow]; ring

/-- If `IsExpStableWith sys.A α β` and `Γ_{Q^S} < 2α / β²`, then Padhi's observability Gramian
`Q^P` exists (`ExistsObsPadhiGramian sys`). -/
theorem existsObsPadhiGramian_of_gammaQS_lt {sys : System n m p} {α β : ℝ}
    (hA : IsExpStableWith sys.A α β) (hΓ : gammaQS sys < 2 * α / β ^ 2) :
    ExistsObsPadhiGramian sys := by
  refine ⟨existsObsBilinearGramian_of_gammaQS_lt hA hΓ,
    fun k l ↦ integrableOn_barQPair_outer hA.isHurwitzStable k l, ?_⟩
  let r : ℝ := β ^ 2 * gammaQS sys / (2 * α)
  let C : ℝ := (β ^ 2 / (2 * α)) * ‖sys.B * sys.Bᵀ‖
  have h2α : 0 < 2 * α := by linarith [hA.1]
  have hr0 : 0 ≤ r := div_nonneg (mul_nonneg (sq_nonneg _) (gammaQS_nonneg sys)) h2α.le
  have hr1 : r < 1 := ratio_lt_one_of_gamma_lt hA.1 hA.2.1 hΓ
  have hC : 0 ≤ C := mul_nonneg (div_nonneg (sq_nonneg _) h2α.le) (norm_nonneg _)
  refine Summable.of_norm_bounded (summable_prod_geom_shift C hr0 hr1) fun ⟨i, j⟩ ↦ ?_
  cases i with
  | zero =>
      rw [obsPadhiPairTerm_zero_left', norm_zero]
      exact mul_nonneg (pow_nonneg hr0 _) (mul_nonneg hC (pow_nonneg hr0 _))
  | succ i =>
    cases j with
    | zero =>
        rw [obsPadhiPairTerm_zero_right', norm_zero]
        exact mul_nonneg (pow_nonneg hr0 _) (mul_nonneg hC (pow_nonneg hr0 _))
    | succ j =>
      simpa only [Nat.add_sub_cancel] using
        (norm_obsPadhiPairTerm_succ_le hA i j).trans_eq (by dsimp [r, C]; ring)

/-- If `IsExpStableWith sys.A α β` and `Γ_{Q^A} < 2α / β²`, then the alternative observability
Gramian `Q^A` exists (`ExistsObsAltGramian sys`). -/
theorem existsObsAltGramian_of_gammaQA_lt {sys : System n m p} {α β : ℝ}
    (hA : IsExpStableWith sys.A α β) (hΓ : gammaQA sys < 2 * α / β ^ 2) :
    ExistsObsAltGramian sys := by
  have hQM := existsObsMixedGramian_of_gammaQM_lt (fun _ ↦ 0) hA
    (by simpa only [gammaQM_zero] using hΓ)
  exact ⟨fun k ↦ by simpa only [barQM_zero_phi_mul_transpose] using hQM.1 k,
    by simpa only [funext (obsMixedTerm_zero sys)] using hQM.2⟩

omit [Fintype m] [DecidableEq m] in
/-- Sum-of-squares upper bound `‖ℳ‖² ≤ ∑ j, ‖M_j‖²`. -/
theorem norm_mathcalM_sq_le_sum_sq (sys : System n m p) :
    ‖sys.mathcalM‖ ^ 2 ≤ ∑ j : p, ‖sys.M j‖ ^ 2 :=
  l2_opNorm_blockRow_sq_le sys.M

private lemma gammaQS_le_max_sum_sq (sys : System n m p) :
    gammaQS sys ≤ max (∑ k : m, ‖sys.N k‖ ^ 2) (∑ j : p, ‖sys.M j‖ ^ 2) :=
  max_le ((gammaP_le_sum_sq sys).trans (le_max_left _ _))
    (max_le ((norm_mathcalNT_sq_le_sum_sq sys).trans (le_max_left _ _))
      ((norm_mathcalM_sq_le_sum_sq sys).trans (le_max_right _ _)))

/-- If `IsExpStableWith sys.A α β` and `max (∑ k, ‖N_k‖²) (∑ j, ‖M_j‖²) < 2α / β²`, then
`ExistsObsStdGramian sys`. -/
theorem existsObsStdGramian_of_sum_sq_lt {sys : System n m p} {α β : ℝ}
    (hA : IsExpStableWith sys.A α β)
    (hNM : max (∑ k : m, ‖sys.N k‖ ^ 2) (∑ j : p, ‖sys.M j‖ ^ 2) < 2 * α / β ^ 2) :
    ExistsObsStdGramian sys :=
  existsObsStdGramian_of_gammaQS_lt hA ((gammaQS_le_max_sum_sq sys).trans_lt hNM)

/-- If `IsExpStableWith sys.A α β` and `max (∑ k, ‖N_k‖²) (∑ j, ‖M_j‖²) < 2α / β²`, then
`ExistsObsPadhiGramian sys`. -/
theorem existsObsPadhiGramian_of_sum_sq_lt {sys : System n m p} {α β : ℝ}
    (hA : IsExpStableWith sys.A α β)
    (hNM : max (∑ k : m, ‖sys.N k‖ ^ 2) (∑ j : p, ‖sys.M j‖ ^ 2) < 2 * α / β ^ 2) :
    ExistsObsPadhiGramian sys :=
  existsObsPadhiGramian_of_gammaQS_lt hA ((gammaQS_le_max_sum_sq sys).trans_lt hNM)

/-- If `IsExpStableWith sys.A α β` and `max (∑ k, ‖N_k‖²) (∑ j, ‖M_j‖²) < 2α / β²`, then
`ExistsObsAltGramian sys`. -/
theorem existsObsAltGramian_of_sum_sq_lt {sys : System n m p} {α β : ℝ}
    (hA : IsExpStableWith sys.A α β)
    (hNM : max (∑ k : m, ‖sys.N k‖ ^ 2) (∑ j : p, ‖sys.M j‖ ^ 2) < 2 * α / β ^ 2) :
    ExistsObsAltGramian sys :=
  existsObsAltGramian_of_gammaQA_lt hA <|
    (max_le ((gammaP_le_sum_sq sys).trans (le_max_left _ _))
      ((norm_mathcalM_sq_le_sum_sq sys).trans (le_max_right _ _))).trans_lt hNM

end OrthantIntegralAndTheorem41

/-! ### 4. Bilinear & Padhi Gramian Lyapunov Equations and `Q^S = Q^P` -/

section PadhiLyapunovAndEquivalence

universe u v
variable {n : Type u} {m p : Type v} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [Fintype p] [DecidableEq p]

private lemma obsBilinearTerm_eq_obsStdTerm_ofBilinear (sys : System n m p) (i : ℕ) :
    obsBilinearTerm sys i = obsStdTerm (System.ofBilinear sys.A 0 sys.C sys.N) i := by
  cases i with
  | zero => rw [obsBilinearTerm_zero', obsStdTerm_zero']
  | succ k =>
      rw [obsBilinearTerm_succ', obsStdTerm_succ']
      simp_rw [barQB_outer_eq_barQS_ofBilinear]

omit [Fintype p] [DecidableEq p] in
private lemma barP_ofBilinear_zeroB (sys : System n m p) :
    ∀ (k : ℕ) (t : Fin (k + 1) → ℝ),
      barP (System.ofBilinear sys.A 0 sys.C sys.N) k t *
        (barP (System.ofBilinear sys.A 0 sys.C sys.N) k t)ᵀ = 0
  | 0, t => by rw [barP_zero_mul_transpose, ofBilinear_B']; simp
  | k + 1, t => by rw [barP_succ_mul_transpose, barP_ofBilinear_zeroB sys k (Fin.init t)]; simp

omit [DecidableEq p] in
/-- If `sys.A` is Hurwitz stable and `Q^B` exists, then `Q^B` solves the bilinear generalized
Lyapunov equation `Aᵀ Q^B + Q^B A + ∑ k, N_kᵀ Q^B N_k + Cᵀ C = 0`. -/
theorem obsBilinearGramian_lyapunov {sys : System n m p} (hA : sys.A.IsHurwitzStable)
    (hQB : ExistsObsBilinearGramian sys) :
    sys.Aᵀ * obsBilinearGramian sys + obsBilinearGramian sys * sys.A +
      (∑ k : m, (sys.N k)ᵀ * obsBilinearGramian sys * sys.N k) + sys.Cᵀ * sys.C = 0 := by
  classical
  let sys0 := System.ofBilinear sys.A 0 sys.C sys.N
  have hP0 : ExistsReachGramian sys0 := by
    refine ⟨fun k ↦ by
      have h0 : (fun t ↦ barP sys0 k t * (barP sys0 k t)ᵀ) = 0 :=
        funext fun t ↦ barP_ofBilinear_zeroB sys k t
      rw [h0]; exact integrableOn_zero, ?_⟩
    have hzero : reachTerm sys0 = 0 := funext fun i ↦ by
      cases i with
      | zero => exact reachTerm_zero' sys0
      | succ k =>
        rw [reachTerm_succ']
        have h0 : (fun t ↦ barP sys0 k t * (barP sys0 k t)ᵀ) = fun _ ↦ 0 :=
          funext fun t ↦ barP_ofBilinear_zeroB sys k t
        rw [h0, integral_zero]; rfl
    rw [hzero]; exact summable_zero
  have hQS0 : ExistsObsStdGramian sys0 :=
    ⟨fun k ↦ by simpa only [barQB_outer_eq_barQS_ofBilinear sys k] using hQB.1 k,
      by simpa only [funext (obsBilinearTerm_eq_obsStdTerm_ofBilinear sys)] using hQB.2⟩
  have hEq : obsBilinearGramian sys = obsStdGramian sys0 := by
    rw [obsBilinearGramian_eq', obsStdGramian_eq']
    exact tsum_congr (obsBilinearTerm_eq_obsStdTerm_ofBilinear sys)
  rw [hEq]
  have h := obsStdGramian_lyapunov (sys := sys0) hA hP0 hQS0
  simpa only [sys0, ofBilinear_A', ofBilinear_C', ofBilinear_N', ofBilinear_M', Matrix.zero_mul,
    Matrix.mul_zero, Matrix.transpose_zero, Finset.sum_const_zero, add_zero] using h

/-- Antidiagonal decomposition of standard observability Gramian terms: for Hurwitz-stable `sys.A`
and every `i : ℕ`, `Q^S_i = Q^B_i + ∑_{(k, l) ∈ antidiagonal i} Q_{k, l}`. -/
theorem obsStdTerm_eq_obsBilinearTerm_add_sum_antidiagonal {sys : System n m p}
    (hA : sys.A.IsHurwitzStable) :
    ∀ i : ℕ, obsStdTerm sys i =
      obsBilinearTerm sys i + ∑ kl ∈ Finset.antidiagonal i, obsPadhiPairTerm sys kl.1 kl.2
  | 0 => by
      rw [obsStdTerm_zero', obsBilinearTerm_zero',
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ obsPadhiPairTerm sys a b),
        Finset.sum_range_one, obsPadhiPairTerm_zero_left', add_zero]
  | k + 1 => by
      rw [obsStdTerm_eq_obsBilinearTerm_add_sum_obsPadhiPairTerm hA (k + 1) (by omega),
        Nat.add_sub_cancel,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ obsPadhiPairTerm sys a b),
        Finset.sum_range_succ', obsPadhiPairTerm_zero_left', add_zero,
        Finset.sum_range_succ, show k + 1 - (k + 1) = 0 by omega,
        obsPadhiPairTerm_zero_right', add_zero]
      congr 1
      refine Finset.sum_bij (fun l _ ↦ l - 1)
        (fun l hl ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hl ⊢; omega)
        (fun l₁ hl₁ l₂ hl₂ h ↦ by simp only [Finset.mem_Icc] at hl₁ hl₂; omega)
        (fun l hl ↦ ⟨l + 1, by simp only [Finset.mem_range, Finset.mem_Icc] at hl ⊢; omega,
          by omega⟩)
        (fun l hl ↦ by
          simp only [Finset.mem_Icc] at hl
          rw [show l - 1 + 1 = l by omega])

/-- Finite-index antidiagonal decomposition: for Hurwitz-stable `sys.A` and every `i : ℕ`,
`Q^S_{i+2} = Q^B_{i+2} + ∑ l : Fin (i + 1), Q_{l+1, i+1-l}`. -/
theorem obsStdTerm_succ_eq_obsBilinearTerm_add_sum_fin {sys : System n m p}
    (hA : sys.A.IsHurwitzStable) (i : ℕ) :
    obsStdTerm sys (i + 2) = obsBilinearTerm sys (i + 2) +
      ∑ l : Fin (i + 1), obsPadhiPairTerm sys (l.1 + 1) (i + 1 - l.1) := by
  rw [obsStdTerm_eq_obsBilinearTerm_add_sum_antidiagonal hA (i + 2),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ obsPadhiPairTerm sys a b),
    Finset.sum_range_succ', Finset.sum_range_succ, obsPadhiPairTerm_zero_left', add_zero,
    show i + 2 - (i + 1 + 1) = 0 by omega, obsPadhiPairTerm_zero_right', add_zero,
    Fin.sum_univ_eq_sum_range (fun l ↦ obsPadhiPairTerm sys (l + 1) (i + 1 - l))]
  exact congrArg (obsBilinearTerm sys (i + 2) + ·) <|
    Finset.sum_congr rfl fun l _ ↦ by congr 1; omega

private lemma summable_and_tsum_antidiagonal {E : Type*} [NormedAddCommGroup E]
    {F : ℕ × ℕ → E} (hF : Summable F) :
    Summable (fun d : ℕ ↦ ∑ kl ∈ Finset.antidiagonal d, F kl) ∧
      (∑' d : ℕ, ∑ kl ∈ Finset.antidiagonal d, F kl) = ∑' q : ℕ × ℕ, F q := by
  have hsig : Summable fun x : Σ d : ℕ, Finset.antidiagonal d ↦ F x.2 :=
    Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff.mpr hF
  have htsum_eq : ∀ d : ℕ, (∑ kl ∈ Finset.antidiagonal d, F kl) =
      ∑' kl : Finset.antidiagonal d, F kl.1 := fun d ↦ by
    rw [tsum_fintype, Finset.sum_coe_sort (Finset.antidiagonal d) F]
  simp_rw [htsum_eq]
  refine ⟨hsig.sigma' fun d ↦ (hasSum_fintype _).summable, ?_⟩
  rw [← hsig.tsum_sigma' fun d ↦ (hasSum_fintype _).summable]
  exact Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq F

/-- Existence of Padhi's observability Gramian `Q^P` implies existence of the standard
observability Gramian `Q^S` whenever `sys.A` is Hurwitz stable. -/
theorem existsObsStdGramian_of_existsObsPadhiGramian {sys : System n m p}
    (hA : sys.A.IsHurwitzStable) (hQP : ExistsObsPadhiGramian sys) :
    ExistsObsStdGramian sys := by
  refine ⟨fun k ↦ integrableOn_barQS_outer hA k, ?_⟩
  rw [show obsStdTerm sys = fun i ↦
      obsBilinearTerm sys i + ∑ kl ∈ Finset.antidiagonal i, obsPadhiPairTerm sys kl.1 kl.2 from
    funext (obsStdTerm_eq_obsBilinearTerm_add_sum_antidiagonal hA)]
  exact hQP.1.2.add (summable_and_tsum_antidiagonal hQP.2.2).1

/-- Equality `Q^S = Q^P`: whenever `sys.A` is Hurwitz stable and `Q^P` exists,
`obsStdGramian sys = obsPadhiGramian sys`. -/
theorem obsStdGramian_eq_obsPadhiGramian {sys : System n m p}
    (hA : sys.A.IsHurwitzStable) (hQP : ExistsObsPadhiGramian sys) :
    obsStdGramian sys = obsPadhiGramian sys := by
  obtain ⟨hD_sum, hD_tsum⟩ := summable_and_tsum_antidiagonal hQP.2.2
  rw [obsStdGramian_eq', obsPadhiGramian_eq', obsBilinearGramian_eq']
  simp_rw [obsStdTerm_eq_obsBilinearTerm_add_sum_antidiagonal hA]
  rw [hQP.1.2.tsum_add hD_sum, hD_tsum]

/-- If `IsExpStableWith sys.A α β` and `Γ_{Q^S} < 2α / β²`, then
`obsStdGramian sys = obsPadhiGramian sys`. -/
theorem obsStdGramian_eq_obsPadhiGramian_of_gammaQS_lt {sys : System n m p} {α β : ℝ}
    (hA : IsExpStableWith sys.A α β) (hΓ : gammaQS sys < 2 * α / β ^ 2) :
    obsStdGramian sys = obsPadhiGramian sys :=
  obsStdGramian_eq_obsPadhiGramian hA.isHurwitzStable (existsObsPadhiGramian_of_gammaQS_lt hA hΓ)

/-- If `sys.A` is Hurwitz stable and `P` and `Q^P` exist, then `Q^P` satisfies the standard
generalized Lyapunov equation
`Aᵀ Q^P + Q^P A + ∑ k, N_kᵀ Q^P N_k + ∑ j, M_j P M_jᵀ + Cᵀ C = 0`. -/
theorem obsPadhiGramian_lyapunov {sys : System n m p} (hA : sys.A.IsHurwitzStable)
    (hP : ExistsReachGramian sys) (hQP : ExistsObsPadhiGramian sys) :
    sys.Aᵀ * obsPadhiGramian sys + obsPadhiGramian sys * sys.A +
      (∑ k : m, (sys.N k)ᵀ * obsPadhiGramian sys * sys.N k) +
      (∑ j : p, sys.M j * reachGramian sys * (sys.M j)ᵀ) + sys.Cᵀ * sys.C = 0 := by
  rw [← obsStdGramian_eq_obsPadhiGramian hA hQP]
  exact obsStdGramian_lyapunov hA hP (existsObsStdGramian_of_existsObsPadhiGramian hA hQP)

/-- Symmetric-output form of `obsPadhiGramian_lyapunov` with `M_j P M_j`. -/
theorem obsPadhiGramian_lyapunov_of_isSymmOutput {sys : System n m p} (hA : sys.A.IsHurwitzStable)
    (hSymm : sys.IsSymmOutput) (hP : ExistsReachGramian sys) (hQP : ExistsObsPadhiGramian sys) :
    sys.Aᵀ * obsPadhiGramian sys + obsPadhiGramian sys * sys.A +
      (∑ k : m, (sys.N k)ᵀ * obsPadhiGramian sys * sys.N k) +
      (∑ j : p, sys.M j * reachGramian sys * sys.M j) + sys.Cᵀ * sys.C = 0 := by
  rw [← obsStdGramian_eq_obsPadhiGramian hA hQP]
  exact obsStdGramian_lyapunov_of_isSymmOutput hA hSymm hP
    (existsObsStdGramian_of_existsObsPadhiGramian hA hQP)

end PadhiLyapunovAndEquivalence

end Papers.arxiv_2507_03684

end
