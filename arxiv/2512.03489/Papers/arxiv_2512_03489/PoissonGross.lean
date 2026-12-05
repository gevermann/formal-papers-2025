module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Gan Yao, "Optimal Hypercontractivity and Log--Sobolev
inequalities on Cyclic Groups \mathbb{Z}_{m\cdot 2^k}", arXiv:2512.03489 (v1),
https://arxiv.org/abs/2512.03489. Original paper copyright (c) 2025 Gan Yao,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Probability.MarkovChain.WeightedLp
public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import Papers.arxiv_2512_03489.FourierKKT

import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Poisson-like Semigroup, Discrete Gross Equivalence, and Optimal-Time Lower Bound

Continuous-time semigroup infrastructure on cyclic groups $\mathbb{Z}/n\mathbb{Z}$ (`ZMod n`,
`[NeZero n]`) in `namespace Papers.«arxiv-2512.03489»`, formalizing Section 1 of Gan Yao,
*Optimal Hypercontractivity and Log--Sobolev inequalities on Cyclic Groups
$\mathbb{Z}_{m\cdot 2^k}$* (`arXiv:2512.03489v1`), proved purely from standard Lean axioms:

1. **Uniform probability measure and normalized $L^p(\mathbb{Z}/n\mathbb{Z}, \mu_n)$ norms**:
   `uniformDist`, `isProbDist_uniformDist`, `cyclicLpNorm`, `cyclicLpNorm_of_pos`, and
   `cyclicLpNorm_ofReal`.
2. **Poisson-like semigroup $(P_t)_{t \ge 0}$ and symmetric Markov generator $Q_n = -A_{\psi_n}$**:
   `poissonSemigroup`, `poissonSemigroup_sum_zmodChar`, `poissonSemigroup_zero`,
   `poissonSemigroup_add`, `poissonGenerator`, `isSymm_poissonGenerator`,
   `isMarkovGenerator_poissonGenerator`, `poissonSemigroupReal`, `poissonSemigroup_ofReal`,
   `isStochasticMatrix_exp_poissonGenerator`, and `norm_poissonSemigroup_le`.
3. **Discrete Gross equivalence on `ZMod n`**:
   `stroockVaropoulos_scalar`, `stroockVaropoulos_dirichletMatrixReal`,
   `hypercontractivity_real_of_lsi`, `hypercontractivity_of_lsi`,
   `lsi_of_hypercontractivity_real`, `lsi_of_hypercontractivity`,
   `hypercontractivity_real_forall_iff_lsi`, and `hypercontractivity_forall_iff_lsi`.
4. **Universal lower bound on optimal hypercontractivity time**:
   `le_time_of_hypercontractivity_real`, `le_time_of_hypercontractivity`,
   `hypercontractivity_real_iff_le_time_of_lsi`, and `hypercontractivity_iff_le_time_of_lsi`.

## Source correspondence

- Section 1 (`arXiv:2512.03489v1`, lines 72–79): `uniformDist`, `cyclicLpNorm`,
  `poissonSemigroup`, `poissonSemigroup_sum_zmodChar`.
- Section 1 (`arXiv:2512.03489v1`, lines 88–95, `\label{Thm: Hypercontractivity on tower of n}`):
  `le_time_of_hypercontractivity_real`, `le_time_of_hypercontractivity`,
  `hypercontractivity_iff_le_time_of_lsi`.
- Section 1 (`arXiv:2512.03489v1`, lines 96–100): `poissonGenerator`,
  `isMarkovGenerator_poissonGenerator`, `hypercontractivity_of_lsi`,
  `lsi_of_hypercontractivity`, `hypercontractivity_forall_iff_lsi`.
-/

@[expose] public section

open Filter
open scoped BigOperators ComplexConjugate Matrix Topology ZMod

namespace Papers.arxiv_2512_03489

/-! ### 1. Uniform probability measure and normalized $L^p(\mathbb{Z}/n\mathbb{Z}, \mu_n)$ norms -/

section UniformMeasureAndLp

/-- The normalized counting probability distribution `μ_n(x) = n⁻¹` on `ZMod n`. -/
noncomputable def uniformDist (n : ℕ) : ZMod n → ℝ := fun _ ↦ (n : ℝ)⁻¹

/-- Definitional unfolding of `uniformDist`. -/
lemma uniformDist_def (n : ℕ) : uniformDist n = fun _ ↦ (n : ℝ)⁻¹ := rfl

/-- Pointwise evaluation formula for `uniformDist`. -/
@[simp, grind =]
lemma uniformDist_apply (n : ℕ) (x : ZMod n) : uniformDist n x = (n : ℝ)⁻¹ := rfl

/-- Nonnegativity of `uniformDist n`. -/
lemma uniformDist_nonneg (n : ℕ) (x : ZMod n) : 0 ≤ uniformDist n x :=
  inv_nonneg.mpr (Nat.cast_nonneg n)

/-- For `n ≠ 0`, `uniformDist n` is a probability distribution on `ZMod n`. -/
theorem isProbDist_uniformDist (n : ℕ) [NeZero n] :
    ProbabilityTheory.IsProbDist (uniformDist n) := by
  rw [ProbabilityTheory.isProbDist_iff]
  exact ⟨uniformDist_nonneg n, by simp [ZMod.card, mul_inv_cancel₀ (NeZero.ne (n : ℝ))]⟩

/-- Normalized $L^p(\mathbb{Z}/n\mathbb{Z}, \mu_n)$ norm of a complex-valued function on
`ZMod n`, defined via `ProbabilityTheory.weightedLpNorm` against `uniformDist n`. -/
noncomputable def cyclicLpNorm (n : ℕ) [NeZero n] (p : ℝ) (f : ZMod n → ℂ) : ℝ :=
  ProbabilityTheory.weightedLpNorm (uniformDist n) (fun x ↦ ‖f x‖) (ENNReal.ofReal p)

/-- Definitional unfolding of `cyclicLpNorm`. -/
lemma cyclicLpNorm_def (n : ℕ) [NeZero n] (p : ℝ) (f : ZMod n → ℂ) :
    cyclicLpNorm n p f =
      ProbabilityTheory.weightedLpNorm (uniformDist n) (fun x ↦ ‖f x‖) (ENNReal.ofReal p) := rfl

/-- Explicit power-mean formula `(n⁻¹ ∑_x ‖f x‖^p)^(1 / p)` for `cyclicLpNorm n p f` when
`0 < p`. -/
theorem cyclicLpNorm_of_pos {n : ℕ} [NeZero n] {p : ℝ} (hp : 0 < p) (f : ZMod n → ℂ) :
    cyclicLpNorm n p f = ((n : ℝ)⁻¹ * ∑ x : ZMod n, ‖f x‖ ^ p) ^ (1 / p) := by
  rw [cyclicLpNorm_def, ProbabilityTheory.weightedLpNorm_of_ne_zero_ne_top _ _
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le]
  simp_rw [uniformDist_apply, abs_of_nonneg (norm_nonneg _), ← Finset.mul_sum]

/-- Compatibility of `cyclicLpNorm` with real-valued functions embedded into `ℂ`. -/
theorem cyclicLpNorm_ofReal (n : ℕ) [NeZero n] (p : ℝ) (f : ZMod n → ℝ) :
    cyclicLpNorm n p (Complex.ofReal ∘ f) =
      ProbabilityTheory.weightedLpNorm (uniformDist n) f (ENNReal.ofReal p) := by
  rw [cyclicLpNorm_def, show (fun x : ZMod n ↦ ‖(Complex.ofReal ∘ f) x‖) = fun x ↦ |f x| from
    funext fun x ↦ Complex.norm_real (f x), ProbabilityTheory.weightedLpNorm_abs]

end UniformMeasureAndLp

/-! ### 2. Poisson-like semigroup $(P_t)$ and symmetric Markov generator $Q_n = -A_{\psi_n}$ -/

section PoissonSemigroupAndGenerator

private lemma fourierMultiplier_const_one {n : ℕ} [NeZero n] (f : ZMod n → ℂ) :
    fourierMultiplier (fun _ ↦ 1) f = f := by
  have hdiag : Matrix.diagonal (Complex.ofReal ∘ fun _ : ZMod n ↦ (1 : ℝ)) = 1 := by
    ext j k; by_cases h : j = k <;> simp [h, Matrix.one_apply]
  rw [fourierMultiplier_def, hdiag, Matrix.one_mulVec, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, dftMatrix_mul_conjTranspose, Matrix.smul_mulVec,
    Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ (NeZero.ne (n : ℂ)), one_smul]

private lemma fourierMultiplier_comp {n : ℕ} [NeZero n] (γ₁ γ₂ : ZMod n → ℝ) (f : ZMod n → ℂ) :
    fourierMultiplier γ₁ (fourierMultiplier γ₂ f) =
      fourierMultiplier (fun k ↦ γ₁ k * γ₂ k) f := by
  have hcancel : (n : ℂ)⁻¹ • ((dftMatrix n)ᴴ *ᵥ (dftMatrix n *ᵥ
      (Matrix.diagonal (Complex.ofReal ∘ γ₂) *ᵥ ((n : ℂ)⁻¹ • ((dftMatrix n)ᴴ *ᵥ f))))) =
      Matrix.diagonal (Complex.ofReal ∘ γ₂) *ᵥ ((n : ℂ)⁻¹ • ((dftMatrix n)ᴴ *ᵥ f)) := by
    rw [Matrix.mulVec_mulVec, conjTranspose_mul_dftMatrix, Matrix.smul_mulVec,
      Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ (NeZero.ne (n : ℂ)), one_smul]
  have hdiag : Matrix.diagonal (Complex.ofReal ∘ γ₁) * Matrix.diagonal (Complex.ofReal ∘ γ₂) =
      Matrix.diagonal (Complex.ofReal ∘ fun k ↦ γ₁ k * γ₂ k) := by
    rw [Matrix.diagonal_mul_diagonal]; ext j k; by_cases h : j = k <;> simp [h]
  rw [fourierMultiplier_def, fourierMultiplier_def, hcancel, fourierMultiplier_def]
  congr 1; rw [Matrix.mulVec_mulVec, hdiag]

/-- The Poisson-like semigroup `P_t = exp(-t A_{ψ_n})` on `ZMod n → ℂ` associated with the
word-length function `wordLength n`. -/
noncomputable def poissonSemigroup {n : ℕ} [NeZero n] (t : ℝ) (f : ZMod n → ℂ) : ZMod n → ℂ :=
  fourierMultiplier (fun k ↦ Real.exp (-t * wordLength n k)) f

/-- Definitional unfolding of `poissonSemigroup`. -/
lemma poissonSemigroup_def {n : ℕ} [NeZero n] (t : ℝ) (f : ZMod n → ℂ) :
    poissonSemigroup t f = fourierMultiplier (fun k ↦ Real.exp (-t * wordLength n k)) f := rfl

/-- Action of `poissonSemigroup t` on a single character `zmodChar n k`. -/
theorem poissonSemigroup_zmodChar {n : ℕ} [NeZero n] (t : ℝ) (k : ZMod n) :
    poissonSemigroup t (zmodChar n k) = (Real.exp (-t * wordLength n k) : ℂ) • zmodChar n k :=
  fourierMultiplier_zmodChar _ k

/-- Explicit Fourier-series action of `poissonSemigroup t`:
`P_t (∑ k, a_k χ_k) = ∑ k, (exp(-t ψ_n(k)) * a_k) • χ_k`. -/
theorem poissonSemigroup_sum_zmodChar {n : ℕ} [NeZero n] (t : ℝ) (a : ZMod n → ℂ) :
    poissonSemigroup t (∑ k : ZMod n, a k • zmodChar n k) =
      ∑ k : ZMod n, ((Real.exp (-t * wordLength n k) : ℂ) * a k) • zmodChar n k :=
  fourierMultiplier_sum_zmodChar _ a

/-- Identity property `P_0 f = f` for `poissonSemigroup`. -/
@[simp]
theorem poissonSemigroup_zero {n : ℕ} [NeZero n] (f : ZMod n → ℂ) : poissonSemigroup 0 f = f := by
  rw [poissonSemigroup_def, show (fun k : ZMod n ↦ Real.exp (-0 * wordLength n k)) = fun _ ↦ 1
    by ext k; simp, fourierMultiplier_const_one]

/-- Semigroup composition property `P_{s + t} f = P_s (P_t f)` for `poissonSemigroup`. -/
theorem poissonSemigroup_add {n : ℕ} [NeZero n] (s t : ℝ) (f : ZMod n → ℂ) :
    poissonSemigroup (s + t) f = poissonSemigroup s (poissonSemigroup t f) := by
  rw [poissonSemigroup_def, poissonSemigroup_def, poissonSemigroup_def, fourierMultiplier_comp,
    show (fun k : ZMod n ↦ Real.exp (-(s + t) * wordLength n k)) =
      fun k ↦ Real.exp (-s * wordLength n k) * Real.exp (-t * wordLength n k) by
        ext k; rw [← Real.exp_add]; congr 1; ring]

/-- The real generator matrix `Q_n = -n • dirichletMatrixReal (wordLength n)` of the
Poisson-like semigroup on `ZMod n`. -/
noncomputable def poissonGenerator (n : ℕ) [NeZero n] : Matrix (ZMod n) (ZMod n) ℝ :=
  -(n : ℝ) • dirichletMatrixReal (wordLength n)

/-- Definitional unfolding of `poissonGenerator`. -/
lemma poissonGenerator_def (n : ℕ) [NeZero n] :
    poissonGenerator n = -(n : ℝ) • dirichletMatrixReal (wordLength n) := rfl

/-- `poissonGenerator n` is a symmetric real matrix. -/
theorem isSymm_poissonGenerator (n : ℕ) [NeZero n] : (poissonGenerator n).IsSymm := by
  rw [poissonGenerator_def]; exact (isSymm_dirichletMatrixReal (wordLength n)).smul (-(n : ℝ))

private lemma sum_dirichletMatrixReal_row {n : ℕ} [NeZero n] {γ : ZMod n → ℝ}
    (hγ0 : γ 0 = 0) (j : ZMod n) : ∑ l : ZMod n, dirichletMatrixReal γ j l = 0 := by
  have hmul : (n : ℂ) • (dirichletMatrix γ *ᵥ fun _ ↦ (1 : ℂ)) = 0 := by
    rw [← fourierMultiplier_eq_n_smul_dirichletMatrix_mulVec,
      ← show zmodChar n 0 = fun _ ↦ (1 : ℂ) by ext x; simp [zmodChar_apply],
      fourierMultiplier_zmodChar, hγ0, Complex.ofReal_zero, zero_smul]
  have hrow_c : ∑ l : ZMod n, dirichletMatrix γ j l = 0 := by
    have h := congrFun hmul j
    simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_eq_zero,
      NeZero.ne (n : ℂ), false_or, Matrix.mulVec, dotProduct, mul_one] at h
    exact h
  calc ∑ l : ZMod n, dirichletMatrixReal γ j l = (∑ l : ZMod n, dirichletMatrix γ j l).re := by
        rw [Complex.re_sum]; rfl
    _ = 0 := by rw [hrow_c, Complex.zero_re]

private def halfInd (n : ℕ) (r : ZMod n) : ℝ := if r.val < n / 2 then 1 else 0

private lemma card_filter_val_Ico {n a b : ℕ} [NeZero n] (hb : b ≤ n) :
    ((Finset.univ : Finset (ZMod n)).filter (fun r ↦ a ≤ r.val ∧ r.val < b)).card = b - a := by
  rw [← Nat.card_Ico a b]
  refine Finset.card_bij (fun r _ ↦ r.val)
    (fun r hr ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hr).2)
    (fun _ _ _ _ h ↦ ZMod.val_injective n h) fun m hm ↦ ?_
  rcases Finset.mem_Ico.mp hm with ⟨hma, hmb⟩
  refine ⟨(m : ZMod n), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩ <;>
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hmb.trans_le hb)]
  exact ⟨hma, hmb⟩

private lemma wordLength_eq_half_sub_autocorr {n : ℕ} [NeZero n] (k : ZMod n) :
    wordLength n k = (n / 2 : ℕ) - ∑ r : ZMod n, halfInd n r * halfInd n (r + k) := by
  have hk_lt : k.val < n := ZMod.val_lt k
  by_cases hk : k.val ≤ n / 2
  · have hwl : wordLength n k = (k.val : ℝ) := by
      rw [wordLength_apply, min_eq_left]
      have : (2 : ℝ) * (k.val : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 * k.val ≤ n by omega)
      linarith
    have hhit (r : ZMod n) :
        halfInd n r * halfInd n (r + k) = if 0 ≤ r.val ∧ r.val < n / 2 - k.val then 1 else 0 := by
      simp only [halfInd]
      by_cases hr : r.val < n / 2
      · rw [show (r + k).val = r.val + k.val by rw [ZMod.val_add, Nat.mod_eq_of_lt (by omega)]]
        split_ifs <;> norm_num <;> omega
      · split_ifs <;> norm_num <;> omega
    simp_rw [hhit, Finset.sum_boole, card_filter_val_Ico (show n / 2 - k.val ≤ n by omega),
      Nat.sub_zero, Nat.cast_sub hk, hwl]; ring
  · push Not at hk
    have hwl : wordLength n k = ((n - k.val : ℕ) : ℝ) := by
      rw [wordLength_apply, Nat.cast_sub hk_lt.le, min_eq_right]
      have : (n : ℝ) < (2 : ℝ) * (k.val : ℝ) := by exact_mod_cast (show n < 2 * k.val by omega)
      linarith
    have hhit (r : ZMod n) :
        halfInd n r * halfInd n (r + k) = if n - k.val ≤ r.val ∧ r.val < n / 2 then 1 else 0 := by
      simp only [halfInd]
      by_cases hr : r.val < n / 2
      · by_cases hge : n - k.val ≤ r.val
        · have hval : (r + k).val = r.val + k.val - n := by
            rw [ZMod.val_add]
            conv_lhs => rw [show r.val + k.val = (r.val + k.val - n) + n by omega]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hval]; split_ifs <;> norm_num <;> omega
        · rw [show (r + k).val = r.val + k.val by rw [ZMod.val_add, Nat.mod_eq_of_lt (by omega)]]
          split_ifs <;> norm_num <;> omega
      · split_ifs <;> norm_num <;> omega
    simp_rw [hhit, Finset.sum_boole, card_filter_val_Ico (show n / 2 ≤ n by omega),
      Nat.cast_sub (show n - k.val ≤ n / 2 by omega), hwl]; ring

private lemma dirichletMatrixReal_wordLength_nonpos_of_ne {n : ℕ} [NeZero n] {j l : ZMod n}
    (hjl : j ≠ l) : dirichletMatrixReal (wordLength n) j l ≤ 0 := by
  let m : ZMod n := j - l
  have hsum_zero : ∑ k : ZMod n, ZMod.stdAddChar (k * m) = 0 := by
    rw [Finset.sum_congr rfl fun k _ ↦ by rw [mul_comm]]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar n (sub_ne_zero.mpr hjl))
  let S : ℂ := ∑ s : ZMod n, (halfInd n s : ℂ) * ZMod.stdAddChar (s * m)
  have hauto : ∑ k : ZMod n,
      ((∑ r : ZMod n, halfInd n r * halfInd n (r + k) : ℝ) : ℂ) * ZMod.stdAddChar (k * m) =
      star S * S := by
    calc ∑ k : ZMod n, ((∑ r : ZMod n, halfInd n r * halfInd n (r + k) : ℝ) : ℂ) *
            ZMod.stdAddChar (k * m)
        = ∑ k : ZMod n, ∑ r : ZMod n,
            (halfInd n r : ℂ) * (halfInd n (r + k) : ℂ) * ZMod.stdAddChar (k * m) :=
          Finset.sum_congr rfl fun k _ ↦ by push_cast; rw [Finset.sum_mul]
      _ = ∑ r : ZMod n, ∑ k : ZMod n,
            (halfInd n r : ℂ) * (halfInd n (r + k) : ℂ) * ZMod.stdAddChar (k * m) :=
          Finset.sum_comm
      _ = ∑ r : ZMod n, ∑ s : ZMod n,
            (halfInd n r : ℂ) * (halfInd n s : ℂ) * ZMod.stdAddChar ((s - r) * m) :=
          Finset.sum_congr rfl fun r _ ↦ Fintype.sum_equiv (Equiv.addLeft r) _ _ fun k ↦ by
            change (halfInd n r : ℂ) * (halfInd n (r + k) : ℂ) * ZMod.stdAddChar (k * m) =
              (halfInd n r : ℂ) * (halfInd n (r + k) : ℂ) * ZMod.stdAddChar ((r + k - r) * m)
            rw [add_sub_cancel_left]
      _ = star S * S := by
          simp only [S, star_sum]; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          have hch : ZMod.stdAddChar ((s - r) * m) =
              star (ZMod.stdAddChar (r * m)) * ZMod.stdAddChar (s * m) := by
            have hstar : star (ZMod.stdAddChar (r * m)) = ZMod.stdAddChar (-(r * m)) := by
              rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv,
                Circle.coe_inv_eq_conj, Complex.star_def]
            rw [hstar, ← AddChar.map_add_eq_mul]; congr 1; ring
          rw [hch, star_mul, Complex.star_def, Complex.conj_ofReal]; ring
  have hfour : ∑ k : ZMod n, (wordLength n k : ℂ) * ZMod.stdAddChar (k * m) = -(star S * S) := by
    have hterm (k : ZMod n) : (wordLength n k : ℂ) * ZMod.stdAddChar (k * m) =
        ((n / 2 : ℕ) : ℂ) * ZMod.stdAddChar (k * m) -
          ((∑ r : ZMod n, halfInd n r * halfInd n (r + k) : ℝ) : ℂ) * ZMod.stdAddChar (k * m) := by
      rw [wordLength_eq_half_sub_autocorr k, Complex.ofReal_sub, Complex.ofReal_natCast, sub_mul]
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_zero, mul_zero, zero_sub, hauto]
  rw [dirichletMatrixReal_apply_re, dirichletMatrix_apply,
    show ((n : ℂ)⁻¹ ^ 2) = (((n : ℝ)⁻¹ ^ 2 : ℝ) : ℂ) by push_cast; rfl, hfour,
    Complex.re_ofReal_mul, Complex.neg_re, Complex.star_def, Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.ofReal_re]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (neg_nonpos.mpr (sq_nonneg _))

/-- `poissonGenerator n = -n • dirichletMatrixReal (wordLength n)` is a finite-state Markov
generator on `ZMod n` (nonnegative off-diagonal entries and zero row sums). -/
theorem isMarkovGenerator_poissonGenerator (n : ℕ) [NeZero n] :
    (poissonGenerator n).IsMarkovGenerator := by
  rw [Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · rw [poissonGenerator_def, Matrix.smul_apply, smul_eq_mul]
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (Nat.cast_nonneg n))
      (dirichletMatrixReal_wordLength_nonpos_of_ne hij)
  · rw [poissonGenerator_def]
    simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [sum_dirichletMatrixReal_row (wordLength_zero n), mul_zero]

/-- Real-valued action `P_t f = exp(t • poissonGenerator n) *ᵥ f` of the Poisson-like semigroup
on `ZMod n → ℝ`. -/
noncomputable def poissonSemigroupReal {n : ℕ} [NeZero n] (t : ℝ) (f : ZMod n → ℝ) :
    ZMod n → ℝ := NormedSpace.exp (t • poissonGenerator n) *ᵥ f

/-- Definitional unfolding of `poissonSemigroupReal`. -/
lemma poissonSemigroupReal_def {n : ℕ} [NeZero n] (t : ℝ) (f : ZMod n → ℝ) :
    poissonSemigroupReal t f = NormedSpace.exp (t • poissonGenerator n) *ᵥ f := rfl

private lemma exp_poissonGenerator_map_ofReal {n : ℕ} [NeZero n] (t : ℝ) :
    (NormedSpace.exp (t • poissonGenerator n)).map Complex.ofReal =
      (n : ℂ) • dirichletMatrix (fun k ↦ Real.exp (-t * wordLength n k)) := by
  open scoped Matrix.Norms.Operator in
  let U : (Matrix (ZMod n) (ZMod n) ℂ)ˣ :=
    ⟨dftMatrix n, (n : ℂ)⁻¹ • (dftMatrix n)ᴴ,
      by rw [Matrix.mul_smul, dftMatrix_mul_conjTranspose, smul_smul,
           inv_mul_cancel₀ (NeZero.ne (n : ℂ)), one_smul],
      by rw [Matrix.smul_mul, conjTranspose_mul_dftMatrix, smul_smul,
           inv_mul_cancel₀ (NeZero.ne (n : ℂ)), one_smul]⟩
  let φ : Matrix (ZMod n) (ZMod n) ℝ →+* Matrix (ZMod n) (ZMod n) ℂ :=
    Complex.ofRealHom.mapMatrix
  have hmap_exp : (NormedSpace.exp (t • poissonGenerator n)).map Complex.ofReal =
      NormedSpace.exp (φ (t • poissonGenerator n)) :=
    NormedSpace.map_exp φ (continuous_matrix fun i j ↦
      Complex.continuous_ofReal.comp ((continuous_apply j).comp (continuous_apply i))) _
  let D : Matrix (ZMod n) (ZMod n) ℂ :=
    Matrix.diagonal (fun k ↦ ((-t * wordLength n k : ℝ) : ℂ))
  have harg : φ (t • poissonGenerator n) = U.val * D * (U⁻¹).val := by
    have hrhs_mat : U.val * D * (U⁻¹).val =
        ((-t * (n : ℝ) : ℝ) : ℂ) • dirichletMatrix (wordLength n) := by
      change dftMatrix n * D * ((n : ℂ)⁻¹ • (dftMatrix n)ᴴ) =
        ((-t * (n : ℝ) : ℝ) : ℂ) • ((n : ℂ)⁻¹ •
          (dftMatrix n * Matrix.diagonal (Complex.ofReal ∘ wordLength n) *
            ((n : ℂ)⁻¹ • (dftMatrix n)ᴴ)))
      have hdiag : D = ((-t : ℝ) : ℂ) • Matrix.diagonal (Complex.ofReal ∘ wordLength n) := by
        ext a b; by_cases hab : a = b <;> simp [D, hab]
      rw [hdiag, Matrix.mul_smul (dftMatrix n), Matrix.smul_mul, smul_smul]
      congr 1; push_cast; rw [mul_assoc, mul_inv_cancel₀ (NeZero.ne (n : ℂ)), mul_one]
    rw [hrhs_mat, dirichletMatrix_eq_map_of_even (n := n) wordLength_neg]
    ext i j
    simp only [φ, RingHom.mapMatrix_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe,
      poissonGenerator_def, Matrix.smul_apply, smul_eq_mul]
    push_cast; ring
  have hexp_diag : (NormedSpace.exp fun k : ZMod n ↦ ((-t * wordLength n k : ℝ) : ℂ)) =
      Complex.ofReal ∘ fun k ↦ Real.exp (-t * wordLength n k) := by
    ext k
    have heval := NormedSpace.map_exp (Pi.evalRingHom (fun _ : ZMod n ↦ ℂ) k)
      (continuous_apply k) (fun k : ZMod n ↦ ((-t * wordLength n k : ℝ) : ℂ))
    change (Pi.evalRingHom (fun _ : ZMod n ↦ ℂ) k)
        (NormedSpace.exp fun k : ZMod n ↦ ((-t * wordLength n k : ℝ) : ℂ)) =
      (Real.exp (-t * wordLength n k) : ℂ)
    rw [heval, Pi.evalRingHom_apply, ← congrFun Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]
  have hconj : NormedSpace.exp (U.val * D * (U⁻¹).val) =
      U.val * NormedSpace.exp D * (U⁻¹).val := NormedSpace.exp_units_conj U D
  rw [hmap_exp, harg, hconj, Matrix.exp_diagonal, hexp_diag]
  change dftMatrix n * Matrix.diagonal (Complex.ofReal ∘ fun k ↦ Real.exp (-t * wordLength n k)) *
      ((n : ℂ)⁻¹ • (dftMatrix n)ᴴ) =
    (n : ℂ) • ((n : ℂ)⁻¹ •
      (dftMatrix n * Matrix.diagonal (Complex.ofReal ∘ fun k ↦ Real.exp (-t * wordLength n k)) *
        ((n : ℂ)⁻¹ • (dftMatrix n)ᴴ)))
  rw [smul_smul, mul_inv_cancel₀ (NeZero.ne (n : ℂ)), one_smul]

private lemma poissonSemigroup_eq_exp_mulVec {n : ℕ} [NeZero n] (t : ℝ) (f : ZMod n → ℂ) :
    poissonSemigroup t f =
      ((NormedSpace.exp (t • poissonGenerator n)).map Complex.ofReal) *ᵥ f := by
  rw [poissonSemigroup_def, fourierMultiplier_eq_n_smul_dirichletMatrix_mulVec,
    exp_poissonGenerator_map_ofReal, Matrix.smul_mulVec]

/-- Compatibility between `poissonSemigroup` and `poissonSemigroupReal` on real-valued
functions: `P_t (Complex.ofReal ∘ f) = Complex.ofReal ∘ (exp(t • Q_n) *ᵥ f)`. -/
theorem poissonSemigroup_ofReal {n : ℕ} [NeZero n] (t : ℝ) (f : ZMod n → ℝ) :
    poissonSemigroup t (Complex.ofReal ∘ f) = Complex.ofReal ∘ poissonSemigroupReal t f := by
  rw [poissonSemigroup_eq_exp_mulVec, poissonSemigroupReal_def]
  exact funext fun i ↦
    (RingHom.map_mulVec Complex.ofRealHom (NormedSpace.exp (t • poissonGenerator n)) f i).symm

/-- For every `0 ≤ t`, `NormedSpace.exp (t • poissonGenerator n)` is a row-stochastic matrix. -/
theorem isStochasticMatrix_exp_poissonGenerator {n : ℕ} [NeZero n] {t : ℝ} (ht : 0 ≤ t) :
    ProbabilityTheory.IsStochasticMatrix (NormedSpace.exp (t • poissonGenerator n)) :=
  Matrix.isStochasticMatrix_exp_smul (isMarkovGenerator_poissonGenerator n) ht

private lemma isStationaryMeasure_exp_poissonGenerator {n : ℕ} [NeZero n] (t : ℝ) :
    ProbabilityTheory.IsStationaryMeasure
      (NormedSpace.exp (t • poissonGenerator n)) (uniformDist n) := by
  rw [ProbabilityTheory.isStationaryMeasure_iff]
  refine Matrix.vecMul_exp_smul_eq_self_of_vecMul_eq_zero ?_ t
  ext j
  simp only [Matrix.vecMul, dotProduct, uniformDist_apply, Pi.zero_apply, ← Finset.mul_sum]
  rw [Finset.sum_congr rfl fun i _ ↦ (isSymm_poissonGenerator n).apply j i,
    (isMarkovGenerator_poissonGenerator n).row_sum j, mul_zero]

/-- Pointwise Markov positivity domination `‖P_t f x‖ ≤ (P_t ‖f‖)(x)` for `0 ≤ t` and every
complex-valued function `f : ZMod n → ℂ`. -/
theorem norm_poissonSemigroup_le {n : ℕ} [NeZero n] {t : ℝ} (ht : 0 ≤ t)
    (f : ZMod n → ℂ) (x : ZMod n) :
    ‖poissonSemigroup t f x‖ ≤ poissonSemigroupReal t (fun y ↦ ‖f y‖) x := by
  have hstoch :=
    (ProbabilityTheory.isStochasticMatrix_iff (NormedSpace.exp (t • poissonGenerator n))).mp
      (isStochasticMatrix_exp_poissonGenerator ht)
  rw [poissonSemigroup_eq_exp_mulVec, poissonSemigroupReal_def]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun y _ ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hstoch.1 x y)]

end PoissonSemigroupAndGenerator

/-! ### 3. Discrete Gross equivalence on `ZMod n` -/

section GrossEquivalence

private lemma stroockVaropoulos_ratio {q r : ℝ} (hq : 1 < q) (hr : 1 ≤ r) :
    ((r ^ (q / 2) - 1) / (q / 2)) ^ 2 ≤ (r ^ (q - 1) - 1) / (q - 1) * (r - 1) := by
  have hq1 : q - 1 ≠ 0 := by linarith
  have hq2 : q / 2 ≠ 0 := by linarith
  have hdp (p : ℝ) (hp : p ≠ 0) (x : ℝ) (hx : 0 < x) :
      HasDerivAt (fun t : ℝ ↦ (t ^ p - 1) / p) (x ^ (p - 1)) x := by
    convert (((hasDerivAt_id' x).rpow_const (p := p) (Or.inl hx.ne')).sub_const 1).div_const p
      using 1; field_simp
  let K : ℝ → ℝ := fun x ↦
    (x ^ (q - 1) - 1) / (q - 1) * (x - 1) - ((x ^ (q / 2) - 1) / (q / 2)) ^ 2
  let K' : ℝ → ℝ := fun x ↦
    x ^ (q - 2) * (x - 1) + (x ^ (q - 1) - 1) / (q - 1) -
      2 * ((x ^ (q / 2) - 1) / (q / 2)) * x ^ (q / 2 - 1)
  have hKd (x : ℝ) (hx : x ∈ Set.Ici (1 : ℝ)) : HasDerivAt K (K' x) x := by
    have hx_pos : 0 < x := by simp only [Set.mem_Ici] at hx; linarith
    have hd1 : HasDerivAt (fun t : ℝ ↦ (t ^ (q - 1) - 1) / (q - 1)) (x ^ (q - 2)) x := by
      simpa [show q - 1 - 1 = q - 2 by ring] using hdp (q - 1) hq1 x hx_pos
    have hd3 := hdp (q / 2) hq2 x hx_pos
    have hsq : HasDerivAt (fun t : ℝ ↦ ((t ^ (q / 2) - 1) / (q / 2)) ^ 2)
        (2 * ((x ^ (q / 2) - 1) / (q / 2)) * x ^ (q / 2 - 1)) x := by
      convert hd3.mul hd3 using 1; · ext t; exact sq _
      · ring
    convert (hd1.mul ((hasDerivAt_id' x).sub_const 1)).sub hsq using 1; simp only [K']; ring
  have hK'0 (x : ℝ) (hx : x ∈ Set.Ici (1 : ℝ)) : 0 ≤ K' x := by
    have hx1 : 1 ≤ x := hx
    have hx_pos : 0 < x := by linarith
    let c : ℝ := x ^ (q / 2 - 1)
    let Φ : ℝ → ℝ := fun t ↦
      (t ^ (q - 1) - 1) / (q - 1) - 2 * c * ((t ^ (q / 2) - 1) / (q / 2)) + c ^ 2 * (t - 1)
    have hΦd (t : ℝ) (ht : t ∈ Set.Ici (1 : ℝ)) : HasDerivAt Φ ((t ^ (q / 2 - 1) - c) ^ 2) t := by
      have ht_pos : 0 < t := by simp only [Set.mem_Ici] at ht; linarith
      have hd1 : HasDerivAt (fun u : ℝ ↦ (u ^ (q - 1) - 1) / (q - 1)) (t ^ (q - 2)) t := by
        simpa [show q - 1 - 1 = q - 2 by ring] using hdp (q - 1) hq1 t ht_pos
      have ht_sq : (t ^ (q / 2 - 1)) ^ 2 = t ^ (q - 2) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ht_pos.le]; congr 1; ring
      convert (hd1.sub ((hdp (q / 2) hq2 t ht_pos).const_mul (2 * c))).add
        (((hasDerivAt_id' t).sub_const 1).const_mul (c ^ 2)) using 1
      linear_combination ht_sq
    have hΦm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (1 : ℝ))
      (fun t ht ↦ (hΦd t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hΦd t (interior_subset ht)).hasDerivWithinAt) fun _ _ ↦ sq_nonneg _
    have hc_sq : c ^ 2 = x ^ (q - 2) := by
      rw [← Real.rpow_natCast c 2, ← Real.rpow_mul hx_pos.le]; congr 1; ring
    rw [show K' x = Φ x by simp only [Φ, K', hc_sq]; ring,
      show (0 : ℝ) = Φ 1 by simp only [Φ, Real.one_rpow]; ring]
    exact hΦm (le_refl (1 : ℝ)) hx1 hx1
  have hKm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (1 : ℝ))
    (fun x hx ↦ (hKd x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hKd x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx ↦ hK'0 x (interior_subset hx))
  have hKr : 0 ≤ K r := by
    rw [show (0 : ℝ) = K 1 by simp only [K, Real.one_rpow]; ring]; exact hKm (le_refl 1) hr hr
  simpa [K, sub_nonneg] using hKr

/-- Scalar Stroock–Varopoulos inequality: for `1 < q` and `0 < a, b`,
`4 * (q - 1) / q ^ 2 * (a ^ (q / 2) - b ^ (q / 2)) ^ 2 ≤ (a ^ (q - 1) - b ^ (q - 1)) * (a - b)`. -/
theorem stroockVaropoulos_scalar {q a b : ℝ} (hq : 1 < q) (ha : 0 < a) (hb : 0 < b) :
    4 * (q - 1) / q ^ 2 * (a ^ (q / 2) - b ^ (q / 2)) ^ 2 ≤
      (a ^ (q - 1) - b ^ (q - 1)) * (a - b) := by
  have aux {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hvu : v ≤ u) :
      4 * (q - 1) / q ^ 2 * (u ^ (q / 2) - v ^ (q / 2)) ^ 2 ≤
        (u ^ (q - 1) - v ^ (q - 1)) * (u - v) := by
    let r : ℝ := u / v
    have hr_pos : 0 < r := div_pos hu hv
    have hu_eq : u = r * v := (div_mul_cancel₀ u hv.ne').symm
    have h_lhs : (u ^ (q / 2) - v ^ (q / 2)) ^ 2 = v ^ q * (r ^ (q / 2) - 1) ^ 2 := by
      have hvq : (v ^ (q / 2)) ^ 2 = v ^ q := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hv.le]; congr 1; ring
      rw [hu_eq, Real.mul_rpow hr_pos.le hv.le]; linear_combination (r ^ (q / 2) - 1) ^ 2 * hvq
    have h_rhs : (u ^ (q - 1) - v ^ (q - 1)) * (u - v) =
        v ^ q * ((r ^ (q - 1) - 1) * (r - 1)) := by
      have hvq : v ^ (q - 1) * v = v ^ q := by
        nth_rw 2 [← Real.rpow_one v]; rw [← Real.rpow_add hv]; congr 1; ring
      rw [hu_eq, Real.mul_rpow hr_pos.le hv.le]
      linear_combination (r ^ (q - 1) - 1) * (r - 1) * hvq
    have hscaled : 4 * (q - 1) / q ^ 2 * (r ^ (q / 2) - 1) ^ 2 ≤
        (r ^ (q - 1) - 1) * (r - 1) := by
      have hmul := mul_le_mul_of_nonneg_left
        (stroockVaropoulos_ratio hq ((one_le_div hv).mpr hvu)) (by linarith : 0 ≤ q - 1)
      have hq_ne : q ≠ 0 := by linarith
      have hq1_ne : q - 1 ≠ 0 := by linarith
      have hl : (q - 1) * (((r ^ (q / 2) - 1) / (q / 2)) ^ 2) =
          4 * (q - 1) / q ^ 2 * (r ^ (q / 2) - 1) ^ 2 := by field_simp; ring
      have hr' : (q - 1) * ((r ^ (q - 1) - 1) / (q - 1) * (r - 1)) =
          (r ^ (q - 1) - 1) * (r - 1) := by field_simp
      linarith
    rw [h_lhs, h_rhs, ← mul_assoc, mul_comm (4 * (q - 1) / q ^ 2) (v ^ q), mul_assoc]
    exact mul_le_mul_of_nonneg_left hscaled (Real.rpow_pos_of_pos hv q).le
  rcases le_total b a with hba | hab
  · exact aux ha hb hba
  · calc 4 * (q - 1) / q ^ 2 * (a ^ (q / 2) - b ^ (q / 2)) ^ 2
        = 4 * (q - 1) / q ^ 2 * (b ^ (q / 2) - a ^ (q / 2)) ^ 2 := by ring
      _ ≤ (b ^ (q - 1) - a ^ (q - 1)) * (b - a) := aux hb ha hab
      _ = (a ^ (q - 1) - b ^ (q - 1)) * (a - b) := by ring

private lemma dotProduct_mulVec_eq_half_sum_diff {n : ℕ} [NeZero n]
    {A : Matrix (ZMod n) (ZMod n) ℝ} (hSymm : A.IsSymm) (hRow : ∀ i, ∑ j, A i j = 0)
    (α β : ZMod n → ℝ) :
    α ⬝ᵥ (A *ᵥ β) =
      (1 / 2 : ℝ) * ∑ x : ZMod n, ∑ y : ZMod n, (-A x y) * (α x - α y) * (β x - β y) := by
  have h1 : ∑ x : ZMod n, ∑ y : ZMod n, A x y * (α x * β x) = 0 := by
    simp_rw [← Finset.sum_mul, hRow, zero_mul, Finset.sum_const_zero]
  have h2 : ∑ x : ZMod n, ∑ y : ZMod n, A x y * (α y * β y) = 0 := by
    rw [Finset.sum_comm]
    have hcol (y : ZMod n) : ∑ x : ZMod n, A x y = 0 := by simpa [hSymm.apply] using hRow y
    simp_rw [← Finset.sum_mul, hcol, zero_mul, Finset.sum_const_zero]
  have h3 : ∑ x : ZMod n, ∑ y : ZMod n, A x y * (α x * β y) = α ⬝ᵥ (A *ᵥ β) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have h4 : ∑ x : ZMod n, ∑ y : ZMod n, A x y * (α y * β x) = α ⬝ᵥ (A *ᵥ β) := by
    rw [Finset.sum_comm, ← h3]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by rw [hSymm.apply y x]
  have hexp : ∑ x : ZMod n, ∑ y : ZMod n, (-A x y) * (α x - α y) * (β x - β y) =
      -(∑ x : ZMod n, ∑ y : ZMod n, A x y * (α x * β x)) -
        ∑ x : ZMod n, ∑ y : ZMod n, A x y * (α y * β y) +
        ∑ x : ZMod n, ∑ y : ZMod n, A x y * (α x * β y) +
        ∑ x : ZMod n, ∑ y : ZMod n, A x y * (α y * β x) := by
    simp only [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexp, h1, h2, h3, h4]; ring

/-- Discrete Stroock–Varopoulos Dirichlet-form inequality for `dirichletMatrixReal (wordLength n)`:
for `1 < q` and strictly positive `u : ZMod n → ℝ`,
`4 * (q - 1) / q ^ 2 * ⟨u^(q / 2), Γ u^(q / 2)⟩ ≤ ⟨u^(q - 1), Γ u⟩`. -/
theorem stroockVaropoulos_dirichletMatrixReal {n : ℕ} [NeZero n] {q : ℝ} (hq : 1 < q)
    {u : ZMod n → ℝ} (hu : ∀ x, 0 < u x) :
    4 * (q - 1) / q ^ 2 *
        ((fun x ↦ u x ^ (q / 2)) ⬝ᵥ
          (dirichletMatrixReal (wordLength n) *ᵥ fun x ↦ u x ^ (q / 2))) ≤
      (fun x ↦ u x ^ (q - 1)) ⬝ᵥ (dirichletMatrixReal (wordLength n) *ᵥ u) := by
  let Γ := dirichletMatrixReal (wordLength n)
  rw [dotProduct_mulVec_eq_half_sum_diff (isSymm_dirichletMatrixReal _)
      (sum_dirichletMatrixReal_row (wordLength_zero n)),
    dotProduct_mulVec_eq_half_sum_diff (isSymm_dirichletMatrixReal _)
      (sum_dirichletMatrixReal_row (wordLength_zero n)),
    ← mul_assoc, mul_comm (4 * (q - 1) / q ^ 2) (1 / 2 : ℝ), mul_assoc, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ ?_) (by norm_num)
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun y _ ↦ ?_
  by_cases hxy : x = y
  · subst hxy; simp
  · have hnonneg : 0 ≤ -Γ x y := neg_nonneg.mpr (dirichletMatrixReal_wordLength_nonpos_of_ne hxy)
    calc 4 * (q - 1) / q ^ 2 * (-Γ x y * (u x ^ (q / 2) - u y ^ (q / 2)) *
            (u x ^ (q / 2) - u y ^ (q / 2)))
        = (-Γ x y) * (4 * (q - 1) / q ^ 2 * (u x ^ (q / 2) - u y ^ (q / 2)) ^ 2) := by ring
      _ ≤ (-Γ x y) * ((u x ^ (q - 1) - u y ^ (q - 1)) * (u x - u y)) :=
          mul_le_mul_of_nonneg_left (stroockVaropoulos_scalar hq (hu x) (hu y)) hnonneg
      _ = -Γ x y * (u x ^ (q - 1) - u y ^ (q - 1)) * (u x - u y) := by ring

private lemma poissonSemigroupReal_pos {n : ℕ} [NeZero n] {s : ℝ} (hs : 0 ≤ s)
    {g : ZMod n → ℝ} (hg : ∀ x, 0 < g x) (x : ZMod n) : 0 < poissonSemigroupReal s g x := by
  let c : ℝ := Finset.univ.inf' Finset.univ_nonempty g
  have hstoch :=
    (ProbabilityTheory.isStochasticMatrix_iff (NormedSpace.exp (s • poissonGenerator n))).mp
      (isStochasticMatrix_exp_poissonGenerator hs)
  refine ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun y _ ↦ hg y).trans_le ?_
  rw [poissonSemigroupReal_def]
  calc c = (∑ y : ZMod n, NormedSpace.exp (s • poissonGenerator n) x y) * c := by
          rw [hstoch.2 x, one_mul]
    _ = ∑ y : ZMod n, NormedSpace.exp (s • poissonGenerator n) x y * c := Finset.sum_mul _ _ _
    _ ≤ ∑ y : ZMod n, NormedSpace.exp (s • poissonGenerator n) x y * g y :=
          Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
            (Finset.inf'_le g (Finset.mem_univ y)) (hstoch.1 x y)

private lemma weightedLpNorm_eq_exp_log_div {n : ℕ} [NeZero n] {q : ℝ} (hq : 0 < q)
    {u : ZMod n → ℝ} (hu : ∀ x, 0 < u x) :
    ProbabilityTheory.weightedLpNorm (uniformDist n) u (ENNReal.ofReal q) =
      Real.exp (Real.log ((n : ℝ)⁻¹ * ∑ x : ZMod n, u x ^ q) / q) := by
  have hM : 0 < (n : ℝ)⁻¹ * ∑ x : ZMod n, u x ^ q :=
    mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n)))
      (Finset.sum_pos (fun x _ ↦ Real.rpow_pos_of_pos (hu x) _) Finset.univ_nonempty)
  rw [ProbabilityTheory.weightedLpNorm_of_ne_zero_ne_top _ _
    (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hq.le,
    show ∑ x : ZMod n, uniformDist n x * |u x| ^ q = (n : ℝ)⁻¹ * ∑ x : ZMod n, u x ^ q by
      simp only [uniformDist_apply, ← Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun x _ ↦ by rw [abs_of_pos (hu x)],
    Real.rpow_def_of_pos hM]; ring_nf

private lemma hasDerivAt_log_lp_curve {n : ℕ} [NeZero n] {C p : ℝ} (hp : 1 < p)
    {g : ZMod n → ℝ} (hg : ∀ x, 0 < g x) {s : ℝ} (hs : 0 ≤ s) :
    let r : ℝ → ℝ := fun τ ↦ 1 + (p - 1) * Real.exp (4 * τ / C)
    let M : ℝ → ℝ := fun τ ↦ (n : ℝ)⁻¹ * ∑ x : ZMod n, poissonSemigroupReal τ g x ^ r τ
    let lam : ZMod n → ℝ := fun x ↦ poissonSemigroupReal s g x ^ (r s / 2)
    HasDerivAt (fun τ ↦ Real.log (M τ) / r τ)
      (((4 / C) * (r s - 1) * vecEntropy n lam - (r s) ^ 2 *
          ((fun x ↦ poissonSemigroupReal s g x ^ (r s - 1)) ⬝ᵥ
            (dirichletMatrixReal (wordLength n) *ᵥ poissonSemigroupReal s g))) /
        (M s * (r s) ^ 2)) s := by
  intro r M lam
  have hr_pos : 1 < r s := by
    have : 0 < (p - 1) * Real.exp (4 * s / C) := mul_pos (by linarith) (Real.exp_pos _)
    linarith
  have hu_pos := poissonSemigroupReal_pos hs hg
  have hM_pos : 0 < M s := mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n)))
    (Finset.sum_pos (fun x _ ↦ Real.rpow_pos_of_pos (hu_pos x) _) Finset.univ_nonempty)
  let r' : ℝ := (4 / C) * (r s - 1)
  have hr_deriv : HasDerivAt r r' s := by
    have hlin : HasDerivAt (fun τ : ℝ ↦ 4 * τ / C) (4 / C) s := by
      simpa using ((hasDerivAt_id s).const_mul 4).div_const C
    convert ((hlin.exp).const_mul (p - 1)).const_add 1 using 1; simp only [r', r]; ring
  have hre_fm (γ : ZMod n → ℝ) (f : ZMod n → ℝ) (x : ZMod n) :
      (fourierMultiplier γ (Complex.ofReal ∘ f) x).re =
        (n : ℝ) * (dirichletMatrixReal γ *ᵥ f) x := by
    rw [fourierMultiplier_eq_n_smul_dirichletMatrix_mulVec, Pi.smul_apply, smul_eq_mul,
      show (n : ℂ) = ((n : ℝ) : ℂ) from rfl, Complex.re_ofReal_mul, Matrix.mulVec, dotProduct,
      Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [Function.comp_apply, dirichletMatrixReal_apply_re]
    rw [mul_comm (dirichletMatrix γ x y), Complex.re_ofReal_mul, mul_comm]
  have hu_deriv (x : ZMod n) : HasDerivAt (fun τ ↦ poissonSemigroupReal τ g x)
      (-(n : ℝ) * (dirichletMatrixReal (wordLength n) *ᵥ poissonSemigroupReal s g) x) s := by
    have hfun : (fun τ ↦ poissonSemigroupReal τ g x) = fun τ ↦
        (n : ℝ) * ∑ y : ZMod n,
          ((n : ℝ)⁻¹ ^ 2 * ∑ k : ZMod n,
            Real.exp (-τ * wordLength n k) *
              Real.cos (2 * Real.pi * ((k * (x - y)).val : ℝ) / n)) * g y := by
      ext τ
      have hpt := congrArg Complex.re (congrFun (poissonSemigroup_ofReal τ g) x)
      simp only [Function.comp_apply, Complex.ofReal_re] at hpt
      rw [← hpt, poissonSemigroup_def, hre_fm]
      simp only [Matrix.mulVec, dotProduct, dirichletMatrixReal_apply]
    have hderiv_raw :
        HasDerivAt (fun τ ↦ (n : ℝ) * ∑ y : ZMod n,
          ((n : ℝ)⁻¹ ^ 2 * ∑ k : ZMod n,
            Real.exp (-τ * wordLength n k) *
              Real.cos (2 * Real.pi * ((k * (x - y)).val : ℝ) / n)) * g y)
          ((n : ℝ) * ∑ y : ZMod n,
            ((n : ℝ)⁻¹ ^ 2 * ∑ k : ZMod n,
              Real.exp (-s * wordLength n k) * (-1 * wordLength n k) *
                Real.cos (2 * Real.pi * ((k * (x - y)).val : ℝ) / n)) * g y) s := by
      refine (HasDerivAt.fun_sum fun y _ ↦ ?_).const_mul (n : ℝ)
      refine ((HasDerivAt.fun_sum fun k _ ↦ ?_).const_mul ((n : ℝ)⁻¹ ^ 2)).mul_const (g y)
      exact (((hasDerivAt_id s).neg.mul_const (wordLength n k)).exp).mul_const _
    rw [hfun]
    refine hderiv_raw.congr_deriv ?_
    have heq_fm :
        (n : ℝ) *
            (dirichletMatrixReal (fun k ↦ wordLength n k * Real.exp (-s * wordLength n k)) *ᵥ g)
              x =
          (n : ℝ) * (dirichletMatrixReal (wordLength n) *ᵥ poissonSemigroupReal s g) x := by
      rw [← hre_fm, ← hre_fm, ← poissonSemigroup_ofReal, poissonSemigroup_def,
        fourierMultiplier_comp]
    rw [neg_mul, ← heq_fm]
    simp only [Matrix.mulVec, dotProduct, dirichletMatrixReal_apply]
    rw [← mul_neg (n : ℝ), ← Finset.sum_neg_distrib]
    refine congrArg ((n : ℝ) * ·) (Finset.sum_congr rfl fun y _ ↦ ?_)
    rw [← neg_mul, ← mul_neg ((n : ℝ)⁻¹ ^ 2)]
    refine congrArg (· * g y) (congrArg ((n : ℝ)⁻¹ ^ 2 * ·) ?_)
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  let S_log : ℝ := (n : ℝ)⁻¹ * ∑ x : ZMod n,
    poissonSemigroupReal s g x ^ r s * Real.log (poissonSemigroupReal s g x)
  let D_quad : ℝ := (fun x ↦ poissonSemigroupReal s g x ^ (r s - 1)) ⬝ᵥ
    (dirichletMatrixReal (wordLength n) *ᵥ poissonSemigroupReal s g)
  let M' : ℝ := -r s * D_quad + r' * S_log
  have hM_deriv : HasDerivAt M M' s := by
    convert (HasDerivAt.fun_sum fun x (_ : x ∈ (Finset.univ : Finset (ZMod n))) ↦
      (hu_deriv x).rpow hr_deriv (hu_pos x)).const_mul (n : ℝ)⁻¹ using 1
    change -r s * D_quad + r' * S_log = _
    simp only [D_quad, S_log, dotProduct, Finset.mul_sum, mul_add]
    rw [Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun x _ ↦ ?_)
      (Finset.sum_congr rfl fun _ _ ↦ by ring)
    have hn_ne : (n : ℝ) ≠ 0 := NeZero.ne (n : ℝ); field_simp
  convert (hM_deriv.log hM_pos.ne').div hr_deriv (by linarith) using 1
  have hlam_sq (x : ZMod n) : lam x ^ 2 = poissonSemigroupReal s g x ^ r s := by
    simp only [lam, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (hu_pos x).le]; congr 1; ring
  have hent : r s * (r' * S_log) - r' * M s * Real.log (M s) = r' * vecEntropy n lam := by
    rw [vecEntropy_def, ← show M s = (∑ x : ZMod n, lam x ^ 2) / n by
      simp only [M, hlam_sq, div_eq_inv_mul]]
    rw [show r s * (r' * S_log) = r' * ((n : ℝ)⁻¹ * ∑ x : ZMod n, lam x ^ 2 * Real.log (lam x ^ 2))
      by simp only [S_log, Finset.mul_sum]
         exact Finset.sum_congr rfl fun x _ ↦ by rw [hlam_sq, Real.log_rpow (hu_pos x)]; ring]
    ring
  have hnum : r' * vecEntropy n lam - (r s) ^ 2 * D_quad =
      M' * r s - Real.log (M s) * r' * M s := by
    change r' * vecEntropy n lam - (r s) ^ 2 * D_quad =
      (-r s * D_quad + r' * S_log) * r s - Real.log (M s) * r' * M s
    linear_combination hent.symm
  change (r' * vecEntropy n lam - (r s) ^ 2 * D_quad) / (M s * (r s) ^ 2) =
    (M' / M s * r s - Real.log (M s) * r') / (r s) ^ 2
  rw [hnum]
  have hMr_ne : M s ≠ 0 := hM_pos.ne'
  have hr_ne : r s ≠ 0 := by linarith
  field_simp [hMr_ne, hr_ne]

private lemma weightedLpNorm_mono_pointwise {n : ℕ} [NeZero n] {p : ℝ} (hp : 0 < p)
    {f g : ZMod n → ℝ} (hfg : ∀ x, |f x| ≤ g x) :
    ProbabilityTheory.weightedLpNorm (uniformDist n) f (ENNReal.ofReal p) ≤
      ProbabilityTheory.weightedLpNorm (uniformDist n) g (ENNReal.ofReal p) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  rw [ProbabilityTheory.weightedLpNorm_of_ne_zero_ne_top _ _ hp0 ENNReal.ofReal_ne_top,
    ProbabilityTheory.weightedLpNorm_of_ne_zero_ne_top _ _ hp0 ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le]
  exact Real.rpow_le_rpow
    (Finset.sum_nonneg fun x _ ↦ mul_nonneg (uniformDist_nonneg n x)
      (Real.rpow_nonneg (abs_nonneg _) _))
    (Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) ((hfg x).trans (le_abs_self (g x))) hp.le)
      (uniformDist_nonneg n x)) (by positivity)

/-- **Gross integration (LSI implies hypercontractivity, real functions)**: if `0 < C` and the
cyclic Log–Sobolev inequality holds with constant `C` on `ZMod n`, then `poissonSemigroupReal t`
is a contraction from $L^p(\mu_n)$ to $L^q(\mu_n)$ for all `1 < p ≤ q` and
`t ≥ (C / 4) * log ((q - 1) / (p - 1))`. -/
theorem hypercontractivity_real_of_lsi {n : ℕ} [NeZero n] {C : ℝ} (hC : 0 < C)
    (hlsi : ∀ lam : ZMod n → ℝ, (∀ k, 0 ≤ lam k) →
      vecEntropy n lam ≤ C * (lam ⬝ᵥ (dirichletMatrixReal (wordLength n) *ᵥ lam)))
    {p q t : ℝ} (hp : 1 < p) (hpq : p ≤ q)
    (ht : (C / 4) * Real.log ((q - 1) / (p - 1)) ≤ t) (f : ZMod n → ℝ) :
    ProbabilityTheory.weightedLpNorm (uniformDist n) (poissonSemigroupReal t f)
      (ENNReal.ofReal q) ≤
      ProbabilityTheory.weightedLpNorm (uniformDist n) f (ENNReal.ofReal p) := by
  have hq : 1 < q := hp.trans_le hpq
  let s₀ : ℝ := (C / 4) * Real.log ((q - 1) / (p - 1))
  have hs₀_nonneg : 0 ≤ s₀ := mul_nonneg (by positivity)
    (Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith)))
  have hpos_s₀ : ∀ g : ZMod n → ℝ, (∀ x, 0 < g x) →
      ProbabilityTheory.weightedLpNorm (uniformDist n) (poissonSemigroupReal s₀ g)
        (ENNReal.ofReal q) ≤
        ProbabilityTheory.weightedLpNorm (uniformDist n) g (ENNReal.ofReal p) := by
    intro g hg
    let r : ℝ → ℝ := fun τ ↦ 1 + (p - 1) * Real.exp (4 * τ / C)
    let M : ℝ → ℝ := fun τ ↦ (n : ℝ)⁻¹ * ∑ x : ZMod n, poissonSemigroupReal τ g x ^ r τ
    let L : ℝ → ℝ := fun τ ↦ Real.log (M τ) / r τ
    let L' : ℝ → ℝ := fun s ↦
      ((4 / C) * (r s - 1) * vecEntropy n (fun x ↦ poissonSemigroupReal s g x ^ (r s / 2)) -
          (r s) ^ 2 * ((fun x ↦ poissonSemigroupReal s g x ^ (r s - 1)) ⬝ᵥ
            (dirichletMatrixReal (wordLength n) *ᵥ poissonSemigroupReal s g))) /
        (M s * (r s) ^ 2)
    have hderiv (s : ℝ) (hs : s ∈ Set.Icc 0 s₀) : HasDerivAt L (L' s) s :=
      hasDerivAt_log_lp_curve (C := C) hp hg hs.1
    have hnonpos (s : ℝ) (hs : s ∈ Set.Icc 0 s₀) : L' s ≤ 0 := by
      have hr_gt1 : 1 < r s := by
        have : 0 < (p - 1) * Real.exp (4 * s / C) := mul_pos (by linarith) (Real.exp_pos _)
        linarith
      have hu_pos := poissonSemigroupReal_pos hs.1 hg
      have hM_pos : 0 < M s := mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n)))
        (Finset.sum_pos (fun x _ ↦ Real.rpow_pos_of_pos (hu_pos x) _) Finset.univ_nonempty)
      let lam : ZMod n → ℝ := fun x ↦ poissonSemigroupReal s g x ^ (r s / 2)
      have h1 : (4 / C) * (r s - 1) * vecEntropy n lam ≤
          4 * (r s - 1) * (lam ⬝ᵥ (dirichletMatrixReal (wordLength n) *ᵥ lam)) :=
        (mul_le_mul_of_nonneg_left (hlsi lam fun x ↦ (Real.rpow_pos_of_pos (hu_pos x) _).le)
          (mul_nonneg (by positivity) (by linarith))).trans_eq (by field_simp [hC.ne'])
      have h2 : 4 * (r s - 1) * (lam ⬝ᵥ (dirichletMatrixReal (wordLength n) *ᵥ lam)) ≤
          (r s) ^ 2 * ((fun x ↦ poissonSemigroupReal s g x ^ (r s - 1)) ⬝ᵥ
            (dirichletMatrixReal (wordLength n) *ᵥ poissonSemigroupReal s g)) := by
        have hmul := mul_le_mul_of_nonneg_left
          (stroockVaropoulos_dirichletMatrixReal hr_gt1 hu_pos) (sq_nonneg (r s))
        have hr_ne : r s ≠ 0 := by linarith
        rwa [show (r s) ^ 2 * (4 * (r s - 1) / (r s) ^ 2 *
          (lam ⬝ᵥ (dirichletMatrixReal (wordLength n) *ᵥ lam))) =
          4 * (r s - 1) * (lam ⬝ᵥ (dirichletMatrixReal (wordLength n) *ᵥ lam)) by
            field_simp [hr_ne]] at hmul
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (mul_nonneg hM_pos.le (sq_nonneg _))
    have hant := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 s₀)
      (fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hderiv s (interior_subset hs)).hasDerivWithinAt)
      (fun s hs ↦ hnonpos s (interior_subset hs))
    have hrs₀ : r s₀ = q := by
      simp only [r]; rw [show 4 * s₀ / C = Real.log ((q - 1) / (p - 1)) by
        simp only [s₀]; field_simp [hC.ne'], Real.exp_log (by positivity)]
      field_simp [show p - 1 ≠ 0 by linarith]; ring
    have hexp := Real.exp_le_exp.mpr
      (hant ⟨le_refl 0, hs₀_nonneg⟩ ⟨hs₀_nonneg, le_refl s₀⟩ hs₀_nonneg)
    rwa [← weightedLpNorm_eq_exp_log_div (by linarith : 0 < r s₀)
        (poissonSemigroupReal_pos hs₀_nonneg hg),
      ← weightedLpNorm_eq_exp_log_div (by rw [show r 0 = p by simp [r]]; linarith)
        (poissonSemigroupReal_pos (le_refl 0) hg), hrs₀, show r 0 = p by simp [r],
      show poissonSemigroupReal 0 g = g by simp [poissonSemigroupReal_def]] at hexp
  have hstoch :=
    (ProbabilityTheory.isStochasticMatrix_iff (NormedSpace.exp (s₀ • poissonGenerator n))).mp
      (isStochasticMatrix_exp_poissonGenerator hs₀_nonneg)
  have hnonneg_s₀ : ∀ g : ZMod n → ℝ, (∀ x, 0 ≤ g x) →
      ProbabilityTheory.weightedLpNorm (uniformDist n) (poissonSemigroupReal s₀ g)
        (ENNReal.ofReal q) ≤
        ProbabilityTheory.weightedLpNorm (uniformDist n) g (ENNReal.ofReal p) := by
    intro g hg; by_contra hlt; push Not at hlt
    let ε : ℝ := (ProbabilityTheory.weightedLpNorm (uniformDist n) (poissonSemigroupReal s₀ g)
      (ENNReal.ofReal q) -
      ProbabilityTheory.weightedLpNorm (uniformDist n) g (ENNReal.ofReal p)) / 2
    have hε : 0 < ε := by simp only [ε]; linarith
    let cε : ZMod n → ℝ := fun _ ↦ ε
    have hstep := hpos_s₀ (g + cε) fun x ↦ add_pos_of_nonneg_of_pos (hg x) hε
    have hlhs_le := weightedLpNorm_mono_pointwise (by linarith : 0 < q)
      (f := poissonSemigroupReal s₀ g) (g := poissonSemigroupReal s₀ (g + cε)) fun x ↦ by
        have h1 : 0 ≤ poissonSemigroupReal s₀ g x :=
          Finset.sum_nonneg (s := Finset.univ) fun y _ ↦ mul_nonneg (hstoch.1 x y) (hg y)
        have h2 : poissonSemigroupReal s₀ cε x = ε := by
          simp only [poissonSemigroupReal_def, cε, Matrix.mulVec, dotProduct, ← Finset.sum_mul,
            hstoch.2 x, one_mul]
        have h3 : poissonSemigroupReal s₀ (g + cε) x = poissonSemigroupReal s₀ g x + ε := by
          rw [poissonSemigroupReal_def, Matrix.mulVec_add, ← poissonSemigroupReal_def,
            ← poissonSemigroupReal_def, Pi.add_apply, h2]
        rw [abs_of_nonneg h1, h3]; linarith
    have hp1 : (1 : ENNReal) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp.le
    have hrhs_le :=
      (ProbabilityTheory.weightedLpNorm_add_le (uniformDist_nonneg n) g cε hp1).trans_eq
        (by rw [ProbabilityTheory.weightedLpNorm_const (isProbDist_uniformDist n) ε hp1,
          abs_of_pos hε])
    linarith [show 2 * ε = ProbabilityTheory.weightedLpNorm (uniformDist n)
      (poissonSemigroupReal s₀ g) (ENNReal.ofReal q) -
      ProbabilityTheory.weightedLpNorm (uniformDist n) g (ENNReal.ofReal p) by simp only [ε]; ring]
  have hs₀_all : ProbabilityTheory.weightedLpNorm (uniformDist n) (poissonSemigroupReal s₀ f)
      (ENNReal.ofReal q) ≤
      ProbabilityTheory.weightedLpNorm (uniformDist n) f (ENNReal.ofReal p) := by
    have hpt (x : ZMod n) : |poissonSemigroupReal s₀ f x| ≤
        poissonSemigroupReal s₀ (fun y ↦ |f y|) x := by
      simp only [poissonSemigroupReal_def, Matrix.mulVec, dotProduct]
      exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun y _ ↦ by
        rw [abs_mul, abs_of_nonneg (hstoch.1 x y)])
    exact ((weightedLpNorm_mono_pointwise (by linarith) hpt).trans
      (hnonneg_s₀ _ fun y ↦ abs_nonneg (f y))).trans_eq (ProbabilityTheory.weightedLpNorm_abs _ _ _)
  rw [show poissonSemigroupReal t f =
      NormedSpace.exp ((t - s₀) • poissonGenerator n) *ᵥ poissonSemigroupReal s₀ f by
    rw [poissonSemigroupReal_def, poissonSemigroupReal_def, Matrix.mulVec_mulVec,
      ← Matrix.exp_add_smul, sub_add_cancel]]
  exact ((isStochasticMatrix_exp_poissonGenerator (sub_nonneg.mpr ht)).weightedLpNorm_mulVec_le
    (isStationaryMeasure_exp_poissonGenerator (t - s₀)) (uniformDist_nonneg n) _
    (ENNReal.one_le_ofReal.mpr hq.le)).trans hs₀_all

/-- **Gross integration (LSI implies hypercontractivity, complex functions)**: if `0 < C` and the
cyclic Log–Sobolev inequality holds with constant `C` on `ZMod n`, then `poissonSemigroup t` is a
contraction from $L^p(\mathbb{Z}/n\mathbb{Z}, \mu_n)$ to $L^q(\mathbb{Z}/n\mathbb{Z}, \mu_n)$ for
all `1 < p ≤ q` and `t ≥ (C / 4) * log ((q - 1) / (p - 1))`. -/
theorem hypercontractivity_of_lsi {n : ℕ} [NeZero n] {C : ℝ} (hC : 0 < C)
    (hlsi : ∀ lam : ZMod n → ℝ, (∀ k, 0 ≤ lam k) →
      vecEntropy n lam ≤ C * (lam ⬝ᵥ (dirichletMatrixReal (wordLength n) *ᵥ lam)))
    {p q t : ℝ} (hp : 1 < p) (hpq : p ≤ q)
    (ht : (C / 4) * Real.log ((q - 1) / (p - 1)) ≤ t) (f : ZMod n → ℂ) :
    cyclicLpNorm n q (poissonSemigroup t f) ≤ cyclicLpNorm n p f := by
  have ht0 : 0 ≤ t := (mul_nonneg (by positivity)
    (Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith)))).trans ht
  rw [cyclicLpNorm_def, cyclicLpNorm_def]
  exact (weightedLpNorm_mono_pointwise (by linarith : 0 < q) fun x ↦ by
    rw [abs_of_nonneg (norm_nonneg _)]; exact norm_poissonSemigroup_le ht0 f x).trans
    (hypercontractivity_real_of_lsi hC hlsi hp hpq ht _)

/-- **Gross differentiation (hypercontractivity implies LSI, real functions)**: if `0 < C` and
`poissonSemigroupReal t` contracts $L^p(\mu_n)$ into $L^q(\mu_n)$ whenever `1 < p ≤ q` and
`t ≥ (C / 4) * log ((q - 1) / (p - 1))`, then the cyclic Log–Sobolev inequality holds with
constant `C`. -/
theorem lsi_of_hypercontractivity_real {n : ℕ} [NeZero n] {C : ℝ} (hC : 0 < C)
    (hhyp : ∀ p q t : ℝ, 1 < p → p ≤ q → (C / 4) * Real.log ((q - 1) / (p - 1)) ≤ t →
      ∀ f : ZMod n → ℝ,
        ProbabilityTheory.weightedLpNorm (uniformDist n) (poissonSemigroupReal t f)
          (ENNReal.ofReal q) ≤
          ProbabilityTheory.weightedLpNorm (uniformDist n) f (ENNReal.ofReal p))
    (lam : ZMod n → ℝ) (hlam : ∀ k, 0 ≤ lam k) :
    vecEntropy n lam ≤ C * (lam ⬝ᵥ (dirichletMatrixReal (wordLength n) *ᵥ lam)) := by
  have hpos : ∀ g : ZMod n → ℝ, (∀ x, 0 < g x) →
      vecEntropy n g ≤ C * (g ⬝ᵥ (dirichletMatrixReal (wordLength n) *ᵥ g)) := by
    intro g hg
    let r : ℝ → ℝ := fun τ ↦ 1 + ((2 : ℝ) - 1) * Real.exp (4 * τ / C)
    let M : ℝ → ℝ := fun τ ↦ (n : ℝ)⁻¹ * ∑ x : ZMod n, poissonSemigroupReal τ g x ^ r τ
    let L : ℝ → ℝ := fun τ ↦ Real.log (M τ) / r τ
    have hderiv0 := hasDerivAt_log_lp_curve (C := C)
      (by norm_num : (1 : ℝ) < 2) hg (le_refl (0 : ℝ))
    have hle0 (s : ℝ) (hs : 0 < s) : L s ≤ L 0 := by
      have hrs_ge2 : 2 ≤ r s := by
        have := Real.one_le_exp (show 0 ≤ 4 * s / C by positivity); simp only [r]; linarith
      have ht_eq : (C / 4) * Real.log ((r s - 1) / ((2 : ℝ) - 1)) ≤ s := by
        rw [show (r s - 1) / ((2 : ℝ) - 1) = Real.exp (4 * s / C) by simp only [r]; ring,
          Real.log_exp]
        exact le_of_eq (by field_simp [hC.ne'])
      have hstep := hhyp 2 (r s) s (by norm_num) hrs_ge2 ht_eq g
      rw [← show r 0 = 2 by simp [r]] at hstep
      nth_rw 2 [← show poissonSemigroupReal 0 g = g by simp [poissonSemigroupReal_def]] at hstep
      rw [weightedLpNorm_eq_exp_log_div (by linarith) (poissonSemigroupReal_pos hs.le hg),
        weightedLpNorm_eq_exp_log_div (by simp only [r]; norm_num)
          (poissonSemigroupReal_pos (le_refl 0) hg)] at hstep
      exact Real.exp_le_exp.mp hstep
    have hslope_tendsto := (hasDerivAt_iff_tendsto_slope_zero.mp hderiv0).mono_left
      (nhdsWithin_mono (0 : ℝ) (show Set.Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) from fun _ hx ↦ ne_of_gt hx))
    have hlim_nonpos := le_of_tendsto (by simpa only [zero_add] using hslope_tendsto) <| by
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hs.le) (sub_nonpos.mpr (hle0 s hs))
    have hM0_pos : 0 < M 0 := mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n)))
      (Finset.sum_pos (fun x _ ↦ by
        rw [show poissonSemigroupReal 0 g x = g x by simp [poissonSemigroupReal_def]]
        exact Real.rpow_pos_of_pos (hg x) _) Finset.univ_nonempty)
    have hden_pos : 0 < M 0 * (r 0) ^ 2 := by rw [show r 0 = 2 by simp [r]]; positivity
    have hnum_nonpos := mul_le_mul_of_nonneg_right hlim_nonpos hden_pos.le
    rw [zero_mul, div_mul_cancel₀ _ hden_pos.ne',
      show (1 : ℝ) + ((2 : ℝ) - 1) * Real.exp (4 * 0 / C) = 2 by norm_num,
      show poissonSemigroupReal 0 g = g by simp [poissonSemigroupReal_def],
      show (fun x ↦ g x ^ ((2 : ℝ) / 2)) = g by ext x; norm_num,
      show (fun x ↦ g x ^ ((2 : ℝ) - 1)) = g by ext x; norm_num] at hnum_nonpos
    have hm := mul_le_mul_of_nonneg_left
      (show (4 / C) * vecEntropy n g ≤
        4 * (g ⬝ᵥ (dirichletMatrixReal (wordLength n) *ᵥ g)) by linarith)
      (div_nonneg hC.le (by norm_num : (0 : ℝ) ≤ 4))
    have hl : C / 4 * (4 / C * vecEntropy n g) = vecEntropy n g := by field_simp [hC.ne']
    have hr' : C / 4 * (4 * (g ⬝ᵥ (dirichletMatrixReal (wordLength n) *ᵥ g))) =
        C * (g ⬝ᵥ (dirichletMatrixReal (wordLength n) *ᵥ g)) := by ring
    linarith
  have hcont_ent : Continuous (vecEntropy n) := by
    rw [show vecEntropy n = fun v : ZMod n → ℝ ↦
        (n : ℝ)⁻¹ * ∑ k : ZMod n, v k ^ 2 * Real.log (v k ^ 2) -
          ((∑ k : ZMod n, v k ^ 2) / n) * Real.log ((∑ k : ZMod n, v k ^ 2) / n) from
      funext (vecEntropy_def n)]
    have := Real.continuous_mul_log; fun_prop
  have hcont_dir : Continuous fun v : ZMod n → ℝ ↦
      C * (v ⬝ᵥ (dirichletMatrixReal (wordLength n) *ᵥ v)) := by
    simp only [dotProduct, Matrix.mulVec]; fun_prop
  have htend_vec : Tendsto (fun ε : ℝ ↦ fun k : ZMod n ↦ lam k + ε) (𝓝[>] 0) (𝓝 lam) :=
    tendsto_pi_nhds.mpr fun k ↦ by
      have h0 : Tendsto (fun ε : ℝ ↦ lam k + ε) (𝓝[>] 0) (𝓝 (lam k + 0)) :=
        tendsto_const_nhds.add (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
      simpa using h0
  exact le_of_tendsto_of_tendsto (hcont_ent.continuousAt.tendsto.comp htend_vec)
    (hcont_dir.continuousAt.tendsto.comp htend_vec) <| by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact hpos _ fun k ↦ add_pos_of_nonneg_of_pos (hlam k) hε

/-- **Gross differentiation (hypercontractivity implies LSI, complex functions)**: if `0 < C` and
`poissonSemigroup t` contracts $L^p(\mathbb{Z}/n\mathbb{Z}, \mu_n)$ into
$L^q(\mathbb{Z}/n\mathbb{Z}, \mu_n)$ whenever `1 < p ≤ q` and
`t ≥ (C / 4) * log ((q - 1) / (p - 1))`, then the cyclic Log–Sobolev inequality holds with
constant `C`. -/
theorem lsi_of_hypercontractivity {n : ℕ} [NeZero n] {C : ℝ} (hC : 0 < C)
    (hhyp : ∀ p q t : ℝ, 1 < p → p ≤ q → (C / 4) * Real.log ((q - 1) / (p - 1)) ≤ t →
      ∀ f : ZMod n → ℂ, cyclicLpNorm n q (poissonSemigroup t f) ≤ cyclicLpNorm n p f)
    (lam : ZMod n → ℝ) (hlam : ∀ k, 0 ≤ lam k) :
    vecEntropy n lam ≤ C * (lam ⬝ᵥ (dirichletMatrixReal (wordLength n) *ᵥ lam)) := by
  refine lsi_of_hypercontractivity_real hC (fun p q t hp hpq ht f ↦ ?_) lam hlam
  have h := hhyp p q t hp hpq ht (Complex.ofReal ∘ f)
  rwa [poissonSemigroup_ofReal, cyclicLpNorm_ofReal, cyclicLpNorm_ofReal] at h

/-- **Gross equivalence on `ZMod n` (real functions)**: for `0 < C`, `poissonSemigroupReal t` is
hypercontractive for all `1 < p ≤ q` and `t ≥ (C / 4) * log ((q - 1) / (p - 1))` if and only if
the cyclic Log–Sobolev inequality holds with constant `C`. -/
theorem hypercontractivity_real_forall_iff_lsi {n : ℕ} [NeZero n] {C : ℝ} (hC : 0 < C) :
    (∀ p q t : ℝ, 1 < p → p ≤ q → (C / 4) * Real.log ((q - 1) / (p - 1)) ≤ t →
      ∀ f : ZMod n → ℝ,
        ProbabilityTheory.weightedLpNorm (uniformDist n) (poissonSemigroupReal t f)
          (ENNReal.ofReal q) ≤
          ProbabilityTheory.weightedLpNorm (uniformDist n) f (ENNReal.ofReal p)) ↔
    (∀ lam : ZMod n → ℝ, (∀ k, 0 ≤ lam k) →
      vecEntropy n lam ≤ C * (lam ⬝ᵥ (dirichletMatrixReal (wordLength n) *ᵥ lam))) :=
  ⟨lsi_of_hypercontractivity_real hC,
    fun hlsi _ _ _ hp hpq ht f ↦ hypercontractivity_real_of_lsi hC hlsi hp hpq ht f⟩

/-- **Gross equivalence on `ZMod n` (complex functions)**: for `0 < C`, `poissonSemigroup t` is
hypercontractive for all `1 < p ≤ q` and `t ≥ (C / 4) * log ((q - 1) / (p - 1))` if and only if
the cyclic Log–Sobolev inequality holds with constant `C`. -/
theorem hypercontractivity_forall_iff_lsi {n : ℕ} [NeZero n] {C : ℝ} (hC : 0 < C) :
    (∀ p q t : ℝ, 1 < p → p ≤ q → (C / 4) * Real.log ((q - 1) / (p - 1)) ≤ t →
      ∀ f : ZMod n → ℂ, cyclicLpNorm n q (poissonSemigroup t f) ≤ cyclicLpNorm n p f) ↔
    (∀ lam : ZMod n → ℝ, (∀ k, 0 ≤ lam k) →
      vecEntropy n lam ≤ C * (lam ⬝ᵥ (dirichletMatrixReal (wordLength n) *ᵥ lam))) :=
  ⟨lsi_of_hypercontractivity hC,
    fun hlsi _ _ _ hp hpq ht f ↦ hypercontractivity_of_lsi hC hlsi hp hpq ht f⟩

end GrossEquivalence

/-! ### 4. Universal lower bound on optimal hypercontractivity time -/

section OptimalTimeLowerBound

private lemma tendsto_weightedLpNorm_one_add_smul {n : ℕ} [NeZero n] {s : ℝ} (hs : 1 < s)
    {h : ZMod n → ℝ} (hmean : ∑ x : ZMod n, h x = 0) :
    Tendsto (fun ε : ℝ ↦
      (ProbabilityTheory.weightedLpNorm (uniformDist n) (fun x ↦ 1 + ε * h x)
        (ENNReal.ofReal s) - 1) / ε ^ 2)
      (𝓝[>] 0) (𝓝 (((s - 1) / 2) * ((n : ℝ)⁻¹ * ∑ x : ZMod n, h x ^ 2))) := by
  have hs_pos : 0 < s := by linarith
  have hs_ne : s ≠ 0 := hs_pos.ne'
  let M : ℝ := 1 + ∑ x : ZMod n, |h x|
  have hM_pos : 0 < M := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  let δ : ℝ := (2 * M)⁻¹
  have hδ_pos : 0 < δ := inv_pos.mpr (by positivity)
  have hpos_ball {u : ℝ} (hu : |u| < δ) (x : ZMod n) : 0 < 1 + u * h x := by
    have hx_le : |h x| ≤ M := by
      have := Finset.single_le_sum (fun y _ ↦ abs_nonneg (h y)) (Finset.mem_univ x)
      simp only [M]; linarith
    have hub : |u * h x| ≤ 1 / 2 := by
      rw [abs_mul]
      exact (mul_le_mul hu.le hx_le (abs_nonneg _) hδ_pos.le).trans_eq
        (by simp only [δ]; field_simp [hM_pos.ne'])
    linarith [(abs_le.mp hub).1]
  let G : ℝ → ℝ := fun u ↦ (n : ℝ)⁻¹ * ∑ x : ZMod n, (1 + u * h x) ^ s
  let G' : ℝ → ℝ := fun u ↦ (n : ℝ)⁻¹ * ∑ x : ZMod n, s * (1 + u * h x) ^ (s - 1) * h x
  let F : ℝ → ℝ := fun u ↦ G u ^ (1 / s)
  let F' : ℝ → ℝ := fun u ↦ (1 / s) * G u ^ (1 / s - 1) * G' u
  have hG0 : G 0 = 1 := by simp [G, ZMod.card, inv_mul_cancel₀ (NeZero.ne (n : ℝ))]
  have hG'0 : G' 0 = 0 := by
    change (n : ℝ)⁻¹ * ∑ x : ZMod n, s * (1 + 0 * h x) ^ (s - 1) * h x = 0
    rw [show ∑ x : ZMod n, s * (1 + 0 * h x) ^ (s - 1) * h x = s * ∑ x : ZMod n, h x by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp, hmean, mul_zero, mul_zero]
  have hG_pos {u : ℝ} (hu : |u| < δ) : 0 < G u :=
    mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n)))
      (Finset.sum_pos (fun x _ ↦ Real.rpow_pos_of_pos (hpos_ball hu x) s) Finset.univ_nonempty)
  have hG_deriv {u : ℝ} (hu : |u| < δ) : HasDerivAt G (G' u) u :=
    (HasDerivAt.fun_sum fun x _ ↦ by
      have hlin : HasDerivAt (fun v : ℝ ↦ 1 + v * h x) (h x) u := by
        simpa using ((hasDerivAt_id u).mul_const (h x)).const_add 1
      convert hlin.rpow_const (p := s) (Or.inl (hpos_ball hu x).ne') using 1; ring).const_mul _
  have hF_deriv {u : ℝ} (hu : |u| < δ) : HasDerivAt F (F' u) u := by
    convert (hG_deriv hu).rpow_const (Or.inl (hG_pos hu).ne') using 1; simp only [F']; ring
  let V : ℝ := (n : ℝ)⁻¹ * ∑ x : ZMod n, h x ^ 2
  have hG'_deriv0 : HasDerivAt G' (s * (s - 1) * V) 0 := by
    have hsum : HasDerivAt (fun v : ℝ ↦ ∑ x : ZMod n, s * (1 + v * h x) ^ (s - 1) * h x)
        (∑ x : ZMod n, s * (s - 1) * h x ^ 2) 0 :=
      HasDerivAt.fun_sum fun x _ ↦ by
        have hlin : HasDerivAt (fun v : ℝ ↦ 1 + v * h x) (h x) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (h x)).const_add 1
        convert ((hlin.rpow_const (p := s - 1) (Or.inl (by norm_num))).const_mul s).mul_const (h x)
          using 1
        simp only [zero_mul, add_zero, Real.one_rpow]; ring
    convert hsum.const_mul (n : ℝ)⁻¹ using 1
    simp only [V, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hF'_deriv0 : HasDerivAt F' ((s - 1) * V) 0 := by
    have h0 : |(0 : ℝ)| < δ := by simpa using hδ_pos
    convert (((hG_deriv h0).rpow_const (Or.inl (hG_pos h0).ne')).const_mul (1 / s)).mul hG'_deriv0
      using 1
    rw [hG0, hG'0]; simp only [Real.one_rpow]; field_simp [hs_ne]; ring
  have hdiv : Tendsto (fun u : ℝ ↦ F' u / (2 * u)) (𝓝[>] 0) (𝓝 (((s - 1) / 2) * V)) := by
    have hslope : Tendsto (fun c : ℝ ↦ F' c / c) (𝓝[>] 0) (𝓝 ((s - 1) * V)) := by
      have ht := (hasDerivAt_iff_tendsto_slope_zero.mp hF'_deriv0).mono_left
        (nhdsWithin_mono (0 : ℝ) (show Set.Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) from
          fun _ hx ↦ ne_of_gt hx))
      simpa [show F' 0 = 0 by simp [F', hG'0], zero_add, smul_eq_mul, inv_mul_eq_div] using ht
    have hscaled : Tendsto (fun u : ℝ ↦ (F' u / u) / 2) (𝓝[>] 0) (𝓝 (((s - 1) * V) / 2)) :=
      hslope.div_const (2 : ℝ)
    convert hscaled using 1
    · ext u; ring
    · congr 1; ring
  have h0 : |(0 : ℝ)| < δ := by simpa using hδ_pos
  have hF_lim : Tendsto (fun u : ℝ ↦ F u - 1) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun u : ℝ ↦ F u - 1) (𝓝 0) (𝓝 (F 0 - 1)) :=
      (hF_deriv h0).continuousAt.tendsto.sub tendsto_const_nhds
    rw [show F 0 - 1 = 0 by simp [F, hG0]] at ht
    exact tendsto_nhdsWithin_of_tendsto_nhds ht
  have hsq_lim : Tendsto (fun u : ℝ ↦ u ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun u : ℝ ↦ u ^ 2) (𝓝 0) (𝓝 ((0 : ℝ) ^ 2)) :=
      (continuous_pow 2).continuousAt.tendsto
    simpa using tendsto_nhdsWithin_of_tendsto_nhds ht
  have hlhop : Tendsto (fun u : ℝ ↦ (F u - 1) / u ^ 2) (𝓝[>] 0) (𝓝 (((s - 1) / 2) * V)) :=
    HasDerivAt.lhopital_zero_right_on_Ioo hδ_pos
      (fun u hu ↦ (hF_deriv (by rw [abs_of_pos hu.1]; exact hu.2)).sub_const 1)
      (fun u _ ↦ by convert (hasDerivAt_id' u).pow 2 using 1; norm_num)
      (fun u hu ↦ mul_ne_zero (by norm_num) hu.1.ne') hF_lim hsq_lim hdiv
  refine hlhop.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hδ_pos] with ε hε
  have hε_lt_δ : |ε| < δ := by rw [abs_of_pos hε.1]; exact hε.2
  congr 2
  rw [ProbabilityTheory.weightedLpNorm_of_ne_zero_ne_top _ _
    (ENNReal.ofReal_pos.mpr hs_pos).ne' ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hs_pos.le]
  simp only [F, G, uniformDist_apply, ← Finset.mul_sum]
  congr 2; exact Finset.sum_congr rfl fun x _ ↦ by rw [abs_of_pos (hpos_ball hε_lt_δ x)]

/-- **Universal optimal-time lower bound (real functions)**: for `2 ≤ n` and `1 < p ≤ q`, if
`poissonSemigroupReal t` contracts $L^p(\mu_n)$ into $L^q(\mu_n)$ on `ZMod n`, then
`(1 / 2) * log ((q - 1) / (p - 1)) ≤ t`. -/
theorem le_time_of_hypercontractivity_real {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {p q t : ℝ} (hp : 1 < p) (hpq : p ≤ q)
    (hhyp : ∀ f : ZMod n → ℝ,
      ProbabilityTheory.weightedLpNorm (uniformDist n) (poissonSemigroupReal t f)
        (ENNReal.ofReal q) ≤
        ProbabilityTheory.weightedLpNorm (uniformDist n) f (ENNReal.ofReal p)) :
    (1 / 2 : ℝ) * Real.log ((q - 1) / (p - 1)) ≤ t := by
  have hq : 1 < q := hp.trans_le hpq
  let g : ZMod n → ℝ := fun x ↦ (zmodChar n 1 x).re
  have h1_ne : (1 : ZMod n) ≠ 0 := fun h ↦ by
    have hv := congrArg ZMod.val h
    rw [ZMod.val_one'' (by omega), ZMod.val_zero] at hv; omega
  have hg_mean : ∑ x : ZMod n, g x = 0 := by
    have hsum_c : ∑ x : ZMod n, zmodChar n 1 x = 0 := by
      have h := sum_star_zmodChar_mul n 0 1
      rw [ite_eq_right_iff.mpr fun h01 ↦ absurd h01.symm h1_ne] at h
      rw [← h]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [zmodChar_apply]
    calc ∑ x : ZMod n, g x = (∑ x : ZMod n, zmodChar n 1 x).re := (Complex.re_sum _ _).symm
      _ = 0 := by rw [hsum_c, Complex.zero_re]
  have hg_sq_pos : 0 < (n : ℝ)⁻¹ * ∑ x : ZMod n, g x ^ 2 := by
    refine mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))) ?_
    have hle := Finset.single_le_sum (fun x _ ↦ sq_nonneg (g x)) (Finset.mem_univ (0 : ZMod n))
    rw [show g 0 = 1 by simp [g, zmodChar_apply]] at hle; linarith
  have hPt_g : poissonSemigroupReal t g = fun x ↦ Real.exp (-t) * g x := by
    have hc_decomp : (Complex.ofReal ∘ g) =
        (1 / 2 : ℂ) • zmodChar n 1 + (1 / 2 : ℂ) • zmodChar n (-1) := by
      ext x : 1
      simp only [Function.comp_apply, g, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← star_zmodChar]
      apply Complex.ext; · simp; ring
      · simp
    have hc_img := poissonSemigroup_ofReal t g
    rw [hc_decomp, poissonSemigroup_def, fourierMultiplier_add, fourierMultiplier_smul,
      fourierMultiplier_smul, fourierMultiplier_zmodChar, fourierMultiplier_zmodChar,
      wordLength_one hn, wordLength_neg_one hn] at hc_img
    ext x
    have hx := congrArg Complex.re (congrFun hc_img x)
    simp only [Function.comp_apply, Complex.ofReal_re] at hx
    rw [← hx, show ((1 / 2 : ℂ) • (Real.exp (-t * 1) : ℂ) • zmodChar n 1 +
        (1 / 2 : ℂ) • (Real.exp (-t * 1) : ℂ) • zmodChar n (-1)) x =
        (Real.exp (-t) : ℂ) * ((Complex.ofReal ∘ g) x) by
          rw [hc_decomp]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]; ring,
      Function.comp_apply, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hPt_lin (ε : ℝ) : poissonSemigroupReal t (fun x ↦ 1 + ε * g x) =
      fun x ↦ 1 + ε * (Real.exp (-t) * g x) := by
    have hPt_one : poissonSemigroupReal t (fun _ : ZMod n ↦ 1) = fun _ ↦ 1 := by
      ext x; simp only [poissonSemigroupReal_def, Matrix.mulVec, dotProduct, mul_one]
      exact Matrix.sum_exp_smul_row_eq_one (Q := poissonGenerator n)
        (isMarkovGenerator_poissonGenerator n).row_sum t x
    rw [show (fun x : ZMod n ↦ 1 + ε * g x) = (fun _ ↦ 1) + ε • g from rfl,
      poissonSemigroupReal_def, Matrix.mulVec_add, Matrix.mulVec_smul,
      ← poissonSemigroupReal_def, ← poissonSemigroupReal_def, hPt_one, hPt_g]
    ext x; simp
  have hineq := le_of_tendsto_of_tendsto
    (tendsto_weightedLpNorm_one_add_smul hq
      (show ∑ x : ZMod n, Real.exp (-t) * g x = 0 by rw [← Finset.mul_sum, hg_mean, mul_zero]))
    (tendsto_weightedLpNorm_one_add_smul hp hg_mean) <| by
      filter_upwards [self_mem_nhdsWithin] with ε _
      rw [← hPt_lin ε]
      exact div_le_div_of_nonneg_right (sub_le_sub_right (hhyp _) 1) (sq_nonneg ε)
  rw [show (n : ℝ)⁻¹ * ∑ x : ZMod n, (Real.exp (-t) * g x) ^ 2 =
      Real.exp (-2 * t) * ((n : ℝ)⁻¹ * ∑ x : ZMod n, g x ^ 2) by
    have hsum : ∑ x : ZMod n, (Real.exp (-t) * g x) ^ 2 =
        Real.exp (-2 * t) * ∑ x : ZMod n, g x ^ 2 := by
      rw [← show Real.exp (-t) ^ 2 = Real.exp (-2 * t) by rw [sq, ← Real.exp_add]; congr 1; ring,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_pow _ _ 2
    rw [hsum]; ring] at hineq
  have hcancel : (q - 1) * Real.exp (-2 * t) ≤ p - 1 := by
    have : 0 < ((n : ℝ)⁻¹ * ∑ x : ZMod n, g x ^ 2) / 2 := by positivity
    nlinarith
  have hexp_bound : (q - 1) / (p - 1) ≤ Real.exp (2 * t) := by
    rw [div_le_iff₀ (by linarith : 0 < p - 1)]
    have hm := mul_le_mul_of_nonneg_right hcancel (Real.exp_pos (2 * t)).le
    have hl : (q - 1) * Real.exp (-2 * t) * Real.exp (2 * t) = q - 1 := by
      rw [mul_assoc, ← Real.exp_add]; simp
    linarith
  have hlog := Real.log_le_log (by positivity) hexp_bound
  rw [Real.log_exp] at hlog; linarith

/-- **Universal optimal-time lower bound (complex functions)**: for `2 ≤ n` and `1 < p ≤ q`, if
`poissonSemigroup t` contracts $L^p(\mathbb{Z}/n\mathbb{Z}, \mu_n)$ into
$L^q(\mathbb{Z}/n\mathbb{Z}, \mu_n)$, then `(1 / 2) * log ((q - 1) / (p - 1)) ≤ t`. -/
theorem le_time_of_hypercontractivity {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {p q t : ℝ} (hp : 1 < p) (hpq : p ≤ q)
    (hhyp : ∀ f : ZMod n → ℂ, cyclicLpNorm n q (poissonSemigroup t f) ≤ cyclicLpNorm n p f) :
    (1 / 2 : ℝ) * Real.log ((q - 1) / (p - 1)) ≤ t := by
  refine le_time_of_hypercontractivity_real hn hp hpq fun f ↦ ?_
  have h := hhyp (Complex.ofReal ∘ f)
  rwa [poissonSemigroup_ofReal, cyclicLpNorm_ofReal, cyclicLpNorm_ofReal] at h

/-- Sharp optimal-time hypercontractivity equivalence (real functions) whenever `2 ≤ n` and the
cyclic Log–Sobolev inequality holds with constant `2`. -/
theorem hypercontractivity_real_iff_le_time_of_lsi {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (hlsi : ∀ lam : ZMod n → ℝ, (∀ k, 0 ≤ lam k) →
      vecEntropy n lam ≤ 2 * (lam ⬝ᵥ (dirichletMatrixReal (wordLength n) *ᵥ lam)))
    {p q t : ℝ} (hp : 1 < p) (hpq : p ≤ q) :
    (∀ f : ZMod n → ℝ,
      ProbabilityTheory.weightedLpNorm (uniformDist n) (poissonSemigroupReal t f)
        (ENNReal.ofReal q) ≤
        ProbabilityTheory.weightedLpNorm (uniformDist n) f (ENNReal.ofReal p)) ↔
      (1 / 2 : ℝ) * Real.log ((q - 1) / (p - 1)) ≤ t :=
  ⟨le_time_of_hypercontractivity_real hn hp hpq, fun ht f ↦
    hypercontractivity_real_of_lsi (by norm_num : (0 : ℝ) < 2) hlsi hp hpq (by linarith) f⟩

/-- Sharp optimal-time hypercontractivity equivalence (complex functions) whenever `2 ≤ n` and
the cyclic Log–Sobolev inequality holds with constant `2`. -/
theorem hypercontractivity_iff_le_time_of_lsi {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (hlsi : ∀ lam : ZMod n → ℝ, (∀ k, 0 ≤ lam k) →
      vecEntropy n lam ≤ 2 * (lam ⬝ᵥ (dirichletMatrixReal (wordLength n) *ᵥ lam)))
    {p q t : ℝ} (hp : 1 < p) (hpq : p ≤ q) :
    (∀ f : ZMod n → ℂ, cyclicLpNorm n q (poissonSemigroup t f) ≤ cyclicLpNorm n p f) ↔
      (1 / 2 : ℝ) * Real.log ((q - 1) / (p - 1)) ≤ t :=
  ⟨le_time_of_hypercontractivity hn hp hpq, fun ht f ↦
    hypercontractivity_of_lsi (by norm_num : (0 : ℝ) < 2) hlsi hp hpq (by linarith) f⟩

end OptimalTimeLowerBound

end Papers.arxiv_2512_03489
