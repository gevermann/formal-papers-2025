module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Fan, Mark Schmidt, Christos
   Thrampoulidis, "Implicit Bias of Spectral Descent and Muon on Multiclass Separable Data",
   arXiv:2502.04664 (v1), https://arxiv.org/abs/2502.04664v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_04664.NSD

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# PairLogLoss Extension (`arXiv:2502.04664v1`, Appendix F)

Formalizes the PairLogLoss (PLL) analysis (`main.tex:1642-1788`):
1. Basic bounds (`pllProxy_pos`, `pllProxy_le_sub_one`, `pllLoss_zero_eq`) and the repaired
   gradient-proxy sandwich `pll_G_and_gradient_repaired` (`lem:PLL G and gradient`, Erratum 4).
2. Second-order Taylor remainder (`hasDerivAt_pllGrad_line`, `pllLoss_taylor_lagrange`) and
   Hessian bound `pllLoss_hessian_bound`.
3. Loss-proxy inequalities (`lem:pll G and L`).
4. Perturbation ratio `pllProxy_sub_smul_le` / `pllProxy_sub_smul_le_repaired` (`lem:G_ratio_pll`,
   Erratum 3), separability `logitDiff_nonneg_of_pllLoss_le` (`lem:sep_pll`), and repaired
   Lipschitz bound `abs_pllLoss_sub_le` (`lem:l_pll_fast_bound`, Erratum 2).
5. NSD descent, unnormalized margin, general margin convergence, and `powerLR` rates.
-/

public section

noncomputable section

open scoped BigOperators Matrix

namespace Papers.arxiv_2502_04664

/-! ### 1. Basic Properties and Gradient-Proxy Sandwich (`lem:PLL G and gradient`) -/

section PLLBasic

variable {n k d : ℕ}

private lemma logistic_prob_pos (z : ℝ) : 0 < Real.exp (-z) / (1 + Real.exp (-z)) :=
  div_pos (Real.exp_pos (-z)) (by positivity)

private lemma logistic_prob_le_one (z : ℝ) : Real.exp (-z) / (1 + Real.exp (-z)) ≤ 1 := by
  have he := Real.exp_pos (-z); exact (div_le_one (by linarith)).mpr (by linarith)

private lemma card_filter_ne_y {k : ℕ} (c : Fin k) :
    ((Finset.univ.filter (· ≠ c) : Finset (Fin k)).card : ℝ) = ((k - 1 : ℕ) : ℝ) := by
  classical
  rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ c),
    Finset.card_univ, Fintype.card_fin]

/-- Positivity of `pllProxy` when `0 < n` and `2 ≤ k`. -/
theorem pllProxy_pos (data : Dataset n k d) (W : Matrix (Fin k) (Fin d) ℝ)
    (hn : 0 < n) (hk : 2 ≤ k) : 0 < pllProxy data W := by
  obtain ⟨⟨i₀, c₀⟩, hp⟩ := offDiagPairs_nonempty data hn hk
  have hi₀ : 0 < ∑ c ∈ Finset.univ.filter (· ≠ data.y i₀),
      Real.exp (-logitDiff data W i₀ c) / (1 + Real.exp (-logitDiff data W i₀ c)) :=
    Finset.sum_pos (fun _ _ ↦ logistic_prob_pos _)
      ⟨c₀, Finset.mem_filter.mpr ⟨Finset.mem_univ c₀, (Finset.mem_filter.mp hp).2⟩⟩
  rw [pllProxy_def]; exact mul_pos (div_pos one_pos (Nat.cast_pos.mpr hn)) (lt_of_lt_of_le hi₀
    (Finset.single_le_sum (f := fun i ↦ ∑ c ∈ Finset.univ.filter (· ≠ data.y i),
      Real.exp (-logitDiff data W i c) / (1 + Real.exp (-logitDiff data W i c)))
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ (logistic_prob_pos _).le) (Finset.mem_univ i₀)))

/-- Upper bound `pllProxy data W ≤ k - 1` (repaired normalization bound for Erratum 2). -/
theorem pllProxy_le_sub_one (data : Dataset n k d) (W : Matrix (Fin k) (Fin d) ℝ) :
    pllProxy data W ≤ ((k - 1 : ℕ) : ℝ) := by
  by_cases hn : n = 0
  · subst hn; simp [pllProxy_def]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [pllProxy_def, one_div, inv_mul_le_iff₀ hn_pos]
    exact (Finset.sum_le_sum fun i _ ↦ (Finset.sum_le_sum fun _ _ ↦
      logistic_prob_le_one _).trans_eq (by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_filter_ne_y])).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])

/-- Exact PairLogLoss at the zero matrix when `0 < n`:
`pllLoss data 0 = ((k - 1 : ℕ) : ℝ) * Real.log 2`. -/
theorem pllLoss_zero_eq (data : Dataset n k d) (hn : 0 < n) :
    pllLoss data 0 = ((k - 1 : ℕ) : ℝ) * Real.log 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hterm : ∀ i : Fin n, ∑ c ∈ Finset.univ.filter (· ≠ data.y i),
      Real.log (1 + Real.exp (-logitDiff data 0 i c)) = ((k - 1 : ℕ) : ℝ) * Real.log 2 :=
    fun i ↦ by
      simp_rw [show ∀ c : Fin k, Real.log (1 + Real.exp (-logitDiff data 0 i c)) = Real.log 2
        from fun c ↦ by simp [logitDiff_def]; norm_num]
      rw [Finset.sum_const, nsmul_eq_mul, card_filter_ne_y]
  rw [pllLoss_def]; simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]; field_simp [hn_pos.ne']

/-- Lower bound `Real.log 2 / n ≤ pllLoss data 0` when `0 < n` and `2 ≤ k`. -/
theorem pllLoss_zero_ge_log_two (data : Dataset n k d) (hn : 0 < n) (hk : 2 ≤ k) :
    Real.log 2 / (n : ℝ) ≤ pllLoss data 0 := by
  rw [pllLoss_zero_eq data hn]
  exact (div_le_self (Real.log_nonneg one_le_two) (Nat.one_le_cast.mpr hn)).trans
    (le_mul_of_one_le_left (Real.log_nonneg one_le_two)
      (by exact_mod_cast (by omega : 1 ≤ k - 1)))

/-- Margin-proxy lower bound on `⟨A, -∇L_pll(W)⟩_F` (`0 < n`, `2 ≤ k`). -/
theorem unnormMargin_mul_pllProxy_le_frobeniusBilin_neg_pllGrad (data : Dataset n k d)
    (W A : Matrix (Fin k) (Fin d) ℝ) (hn : 0 < n) (hk : 2 ≤ k) :
    unnormMargin data A * pllProxy data W ≤
      Matrix.frobeniusBilin (Fin k) (Fin d) A (-pllGrad data W) := by
  rw [frobeniusBilin_neg_pllGrad, pllProxy_def, mul_comm (unnormMargin data A), mul_assoc,
    Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
  rw [Finset.sum_mul]; exact Finset.sum_le_sum fun c hc ↦ mul_le_mul_of_nonneg_left
    (unnormMargin_le data A hn hk (Finset.mem_filter.mp hc).2) (logistic_prob_pos _).le

/-- Lower bound of `lem:PLL G and gradient` (`main.tex:1680`, Erratum 4):
`maxMargin data nk * pllProxy data W ≤ nk.dual.eval (pllGrad data W)` for `0 < n`, `2 ≤ k`. -/
theorem maxMargin_mul_pllProxy_le_dual_pllGrad (data : Dataset n k d) (nk : MatrixNormKind)
    (W : Matrix (Fin k) (Fin d) ℝ) (hn : 0 < n) (hk : 2 ≤ k) :
    maxMargin data nk * pllProxy data W ≤ nk.dual.eval (pllGrad data W) := by
  open scoped Matrix.Norms.Frobenius in
  obtain ⟨A, hA_norm, hA_max⟩ := exists_isMax_maxMargin data nk
  have h1 := unnormMargin_mul_pllProxy_le_frobeniusBilin_neg_pllGrad data W A hn hk
  rw [hA_max] at h1
  have hhold : Matrix.frobeniusBilin (Fin k) (Fin d) A (-pllGrad data W) ≤
      nk.eval A * nk.dual.eval (-pllGrad data W) := by
    rw [← Matrix.matInner_eq_frobeniusBilin]; exact nk.isDualNormPair.inner_le A (-pllGrad data W)
  have h2 : nk.eval A * nk.dual.eval (-pllGrad data W) ≤ nk.dual.eval (pllGrad data W) := by
    rw [nk.dual.eval_neg]
    exact (mul_le_mul_of_nonneg_right hA_norm (nk.dual.eval_nonneg _)).trans_eq (one_mul _)
  exact h1.trans (hhold.trans h2)

private lemma entryLPNorm_one_sum_le {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin k) (Fin d) ℝ) :
    Matrix.entryLPNorm 1 (∑ x ∈ s, f x) ≤ ∑ x ∈ s, Matrix.entryLPNorm 1 (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (Matrix.entryLPNorm_add_le le_rfl _ _).trans (add_le_add le_rfl ih)

private lemma l1_norm_single (c : Fin k) :
    ‖WithLp.toLp 1 (Pi.single c (1 : ℝ) : Fin k → ℝ)‖ = 1 := by
  classical
  rw [PiLp.norm_eq_sum (ENNReal.toReal_one ▸ zero_lt_one)]
  simp [ENNReal.toReal_one, Pi.single_apply, apply_ite abs]

/-- Upper bound of `lem:PLL G and gradient` (`main.tex:1680`):
under `AssDataBound data B`, `nk.dual.eval (pllGrad data W) ≤ 2 * B * pllProxy data W`. -/
theorem dual_pllGrad_le_two_mul_pllProxy {data : Dataset n k d} {B : ℝ}
    (hB : AssDataBound data B) (nk : MatrixNormKind) (W : Matrix (Fin k) (Fin d) ℝ) :
    nk.dual.eval (pllGrad data W) ≤ 2 * B * pllProxy data W := by
  have hterm : ∀ (i : Fin n) (c : Fin k), Matrix.entryLPNorm 1
      ((Real.exp (-logitDiff data W i c) / (1 + Real.exp (-logitDiff data W i c))) •
        Matrix.vecMulVec (Pi.single (data.y i) (1 : ℝ) - Pi.single c (1 : ℝ)) (data.h i)) ≤
      (Real.exp (-logitDiff data W i c) / (1 + Real.exp (-logitDiff data W i c))) * (2 * B) :=
    fun i c ↦ by
      rw [Matrix.entryLPNorm_smul le_rfl, abs_of_nonneg (logistic_prob_pos _).le,
        Matrix.entryLPNorm_vecMulVec le_rfl]
      have hdiff : ‖WithLp.toLp 1 ((Pi.single (data.y i) (1 : ℝ) : Fin k → ℝ) -
          (Pi.single c (1 : ℝ) : Fin k → ℝ))‖ ≤ 2 :=
        (norm_sub_le (WithLp.toLp 1 (Pi.single (data.y i) (1 : ℝ) : Fin k → ℝ))
          (WithLp.toLp 1 (Pi.single c (1 : ℝ) : Fin k → ℝ))).trans
          (by rw [l1_norm_single, l1_norm_single]; norm_num)
      exact mul_le_mul_of_nonneg_left (mul_le_mul hdiff (assDataBound_le hB i)
        (norm_nonneg _) zero_le_two) (logistic_prob_pos _).le
  calc nk.dual.eval (pllGrad data W)
      ≤ Matrix.entryL1Norm (pllGrad data W) := nk.dual_eval_le_entryL1Norm _
    _ = (1 / (n : ℝ)) * Matrix.entryLPNorm 1 (∑ i : Fin n,
          ∑ c ∈ Finset.univ.filter (· ≠ data.y i),
            (Real.exp (-logitDiff data W i c) / (1 + Real.exp (-logitDiff data W i c))) •
              Matrix.vecMulVec (Pi.single (data.y i) (1 : ℝ) - Pi.single c (1 : ℝ))
                (data.h i)) := by
        rw [pllGrad_def, ← Matrix.entryLPNorm_one_eq_entryL1Norm,
          Matrix.entryLPNorm_smul le_rfl, abs_neg, abs_of_nonneg (by positivity)]
    _ ≤ (1 / (n : ℝ)) * ∑ i : Fin n, ∑ c ∈ Finset.univ.filter (· ≠ data.y i),
          (Real.exp (-logitDiff data W i c) / (1 + Real.exp (-logitDiff data W i c))) *
            (2 * B) := mul_le_mul_of_nonneg_left ((entryLPNorm_one_sum_le Finset.univ _).trans
          (Finset.sum_le_sum fun i _ ↦ (entryLPNorm_one_sum_le _ _).trans
            (Finset.sum_le_sum fun c _ ↦ hterm i c))) (by positivity)
    _ = 2 * B * pllProxy data W := by rw [pllProxy_def]; simp_rw [← Finset.sum_mul]; ring

/-- Repaired `lem:PLL G and gradient` (`main.tex:1676-1682`, Erratum 4):
`maxMargin data nk * pllProxy data W ≤ nk.dual.eval (pllGrad data W) ≤ 2 * B * pllProxy data W`.
-/
theorem pll_G_and_gradient_repaired {data : Dataset n k d} {B : ℝ} (hB : AssDataBound data B)
    (nk : MatrixNormKind) (W : Matrix (Fin k) (Fin d) ℝ) (hn : 0 < n) (hk : 2 ≤ k) :
    maxMargin data nk * pllProxy data W ≤ nk.dual.eval (pllGrad data W) ∧
      nk.dual.eval (pllGrad data W) ≤ 2 * B * pllProxy data W :=
  ⟨maxMargin_mul_pllProxy_le_dual_pllGrad data nk W hn hk,
    dual_pllGrad_le_two_mul_pllProxy hB nk W⟩

end PLLBasic

/-! ### 2. Second-Order Taylor Remainder and Hessian Bound -/

section PLLTaylor

variable {n k d : ℕ}

/-- Second directional derivative of `t ↦ pllLoss data (W + t • Δ)` along `Δ`. -/
theorem hasDerivAt_pllGrad_line (data : Dataset n k d) (W Δ : Matrix (Fin k) (Fin d) ℝ)
    (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Matrix.frobeniusBilin (Fin k) (Fin d) (pllGrad data (W + s • Δ)) Δ)
      ((1 / (n : ℝ)) * ∑ i : Fin n, ∑ c ∈ Finset.univ.filter (· ≠ data.y i),
        (Real.exp (-logitDiff data (W + t • Δ) i c) /
          (1 + Real.exp (-logitDiff data (W + t • Δ) i c)) ^ 2) *
          (logitDiff data Δ i c) ^ 2) t := by
  have hld : ∀ (i : Fin n) (c : Fin k),
      HasDerivAt (fun s : ℝ ↦ -logitDiff data (W + s • Δ) i c) (-logitDiff data Δ i c) t :=
    fun i c ↦ by
      rw [show (fun s : ℝ ↦ -logitDiff data (W + s • Δ) i c) =
          fun s : ℝ ↦ -logitDiff data W i c + s * (-logitDiff data Δ i c) by
        ext s; simp [logitDiff_def, Matrix.add_mulVec, Matrix.smul_mulVec]; ring]
      simpa using ((hasDerivAt_id t).mul_const (-logitDiff data Δ i c)).const_add
        (-logitDiff data W i c)
  have hpair : ∀ (i : Fin n) (c : Fin k), HasDerivAt (fun s : ℝ ↦
        -((Real.exp (-logitDiff data (W + s • Δ) i c) /
          (1 + Real.exp (-logitDiff data (W + s • Δ) i c))) * logitDiff data Δ i c))
        ((Real.exp (-logitDiff data (W + t • Δ) i c) /
          (1 + Real.exp (-logitDiff data (W + t • Δ) i c)) ^ 2) *
          (logitDiff data Δ i c) ^ 2) t := fun i c ↦ by
    have hexp := (hld i c).exp
    have hmul := (hexp.div (hexp.const_add (1 : ℝ)) (by positivity)).neg.mul_const
      (logitDiff data Δ i c)
    convert hmul using 1
    · ext s; simp only [Pi.div_apply, Pi.neg_apply]; ring
    · set e := Real.exp (-logitDiff data (W + t • Δ) i c); set d₀ := logitDiff data Δ i c; ring
  have hsum : HasDerivAt (fun s : ℝ ↦ ∑ i : Fin n, ∑ c ∈ Finset.univ.filter (· ≠ data.y i),
        -((Real.exp (-logitDiff data (W + s • Δ) i c) /
          (1 + Real.exp (-logitDiff data (W + s • Δ) i c))) * logitDiff data Δ i c))
      (∑ i : Fin n, ∑ c ∈ Finset.univ.filter (· ≠ data.y i),
        (Real.exp (-logitDiff data (W + t • Δ) i c) /
          (1 + Real.exp (-logitDiff data (W + t • Δ) i c)) ^ 2) *
          (logitDiff data Δ i c) ^ 2) t :=
    HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun c _ ↦ hpair i c
  have hscaled := hsum.const_mul (1 / (n : ℝ))
  have hfn : (fun s : ℝ ↦ (1 / (n : ℝ)) * ∑ i : Fin n,
        ∑ c ∈ Finset.univ.filter (· ≠ data.y i),
          -((Real.exp (-logitDiff data (W + s • Δ) i c) /
            (1 + Real.exp (-logitDiff data (W + s • Δ) i c))) * logitDiff data Δ i c)) =
      fun s : ℝ ↦ Matrix.frobeniusBilin (Fin k) (Fin d) (pllGrad data (W + s • Δ)) Δ := by
    ext s; rw [Matrix.frobeniusBilin_symm, ← neg_neg (pllGrad data (W + s • Δ)),
      map_neg, frobeniusBilin_neg_pllGrad]; simp_rw [Finset.sum_neg_distrib, mul_neg]
  rwa [hfn] at hscaled

/-- Exact second-order Lagrange remainder expansion for `pllLoss` (`eq:pll taylor`). -/
theorem pllLoss_taylor_lagrange (data : Dataset n k d) (W Δ : Matrix (Fin k) (Fin d) ℝ) :
    ∃ ζ ∈ Set.Ioo (0 : ℝ) 1,
      pllLoss data (W + Δ) =
        pllLoss data W + Matrix.frobeniusBilin (Fin k) (Fin d) (pllGrad data W) Δ +
          (1 / (2 * (n : ℝ))) * ∑ i : Fin n, ∑ c ∈ Finset.univ.filter (· ≠ data.y i),
            (Real.exp (-logitDiff data (W + ζ • Δ) i c) /
              (1 + Real.exp (-logitDiff data (W + ζ • Δ) i c)) ^ 2) *
              (logitDiff data Δ i c) ^ 2 := by
  obtain ⟨ζ, hζ, hrem⟩ := taylor_lagrange_unit
    (φ := fun t ↦ pllLoss data (W + t • Δ))
    (φ' := fun t ↦ Matrix.frobeniusBilin (Fin k) (Fin d) (pllGrad data (W + t • Δ)) Δ)
    (φ'' := fun t ↦ (1 / (n : ℝ)) * ∑ i : Fin n, ∑ c ∈ Finset.univ.filter (· ≠ data.y i),
      (Real.exp (-logitDiff data (W + t • Δ) i c) /
        (1 + Real.exp (-logitDiff data (W + t • Δ) i c)) ^ 2) *
        (logitDiff data Δ i c) ^ 2)
    (fun t _ ↦ hasDerivAt_pllLoss_line data W Δ t)
    (fun t _ ↦ hasDerivAt_pllGrad_line data W Δ t)
  refine ⟨ζ, hζ, ?_⟩; rw [one_smul, zero_smul, add_zero] at hrem; rw [hrem]
  by_cases hn : n = 0
  · subst hn; simp
  · field_simp [Nat.cast_ne_zero.mpr hn]

/-- Hessian upper bound for PairLogLoss (`main.tex:1691-1705`): under `AssDataBound data B`,
the second-order remainder at `W` along `Δ` is bounded by
`2 * B ^ 2 * (nk.eval Δ) ^ 2 * pllProxy data W`. -/
theorem pllLoss_hessian_bound {data : Dataset n k d} {B : ℝ} (hB : AssDataBound data B)
    (nk : MatrixNormKind) (W Δ : Matrix (Fin k) (Fin d) ℝ) :
    (1 / (2 * (n : ℝ))) * ∑ i : Fin n, ∑ c ∈ Finset.univ.filter (· ≠ data.y i),
        (Real.exp (-logitDiff data W i c) /
          (1 + Real.exp (-logitDiff data W i c)) ^ 2) * (logitDiff data Δ i c) ^ 2 ≤
      2 * B ^ 2 * (nk.eval Δ) ^ 2 * pllProxy data W := by
  by_cases hn : n = 0
  · subst hn; simp [pllProxy_def]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hpt : ∀ (i : Fin n) (c : Fin k), (Real.exp (-logitDiff data W i c) /
          (1 + Real.exp (-logitDiff data W i c)) ^ 2) * (logitDiff data Δ i c) ^ 2 ≤
        (Real.exp (-logitDiff data W i c) / (1 + Real.exp (-logitDiff data W i c))) *
          (4 * B ^ 2 * (nk.eval Δ) ^ 2) := fun i c ↦ by
      have h1 : 1 ≤ 1 + Real.exp (-logitDiff data W i c) :=
        le_add_of_nonneg_right (Real.exp_nonneg _)
      have hden : 1 + Real.exp (-logitDiff data W i c) ≤
          (1 + Real.exp (-logitDiff data W i c)) ^ 2 := by nlinarith
      have hcoeff := div_le_div_of_nonneg_left (Real.exp_nonneg (-logitDiff data W i c))
        (by positivity) hden
      have hpow := pow_le_pow_left₀ (abs_nonneg _) (abs_logitDiff_le_two_mul_eval_mul hB nk Δ i c) 2
      rw [sq_abs] at hpow
      exact mul_le_mul hcoeff (by linarith [show (2 * nk.eval Δ * B) ^ 2 =
        4 * B ^ 2 * (nk.eval Δ) ^ 2 by ring]) (sq_nonneg _) (logistic_prob_pos _).le
    calc (1 / (2 * (n : ℝ))) * ∑ i : Fin n, ∑ c ∈ Finset.univ.filter (· ≠ data.y i),
            (Real.exp (-logitDiff data W i c) /
              (1 + Real.exp (-logitDiff data W i c)) ^ 2) * (logitDiff data Δ i c) ^ 2
        ≤ (1 / (2 * (n : ℝ))) * ∑ i : Fin n, ∑ c ∈ Finset.univ.filter (· ≠ data.y i),
            (Real.exp (-logitDiff data W i c) / (1 + Real.exp (-logitDiff data W i c))) *
              (4 * B ^ 2 * (nk.eval Δ) ^ 2) := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun c _ ↦ hpt i c) (by positivity)
      _ = 2 * B ^ 2 * (nk.eval Δ) ^ 2 * pllProxy data W := by
          rw [pllProxy_def]; simp_rw [← Finset.sum_mul]; field_simp [hn_pos.ne']; ring

end PLLTaylor

/-! ### 3. Loss and Proxy Inequalities (`lem:pll G and L`) -/

section PLLProxyAndLoss

variable {n k d : ℕ}

private lemma exp_neg_le_one_sub_add_sq {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  let g : ℝ → ℝ := fun t ↦ 1 - t + t ^ 2 / 2 - Real.exp (-t)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (t - (1 - Real.exp (-t))) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := (hasDerivAt_id t).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      convert (hasDerivAt_pow 2 t).div_const (2 : ℝ) using 1; ring
    have h3 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    convert (h1.add h2).sub h3 using 1; ring
  have hmono : MonotoneOn g (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt) fun t _ ↦ by
      rw [(hg_deriv t).deriv]; linarith [Real.add_one_le_exp (-t)]
  have hg0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simp only [g, neg_zero, Real.exp_zero] at hg0; linarith

/-- Lower bound `pllProxy data W ≤ pllLoss data W` (`lem:pll G and L (i)` upper ratio `≤ 1`). -/
theorem pllProxy_le_pllLoss (data : Dataset n k d) (W : Matrix (Fin k) (Fin d) ℝ) :
    pllProxy data W ≤ pllLoss data W := by
  rw [pllProxy_def, pllLoss_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
    Finset.sum_le_sum fun c _ ↦ ?_) (by positivity)
  set x := Real.exp (-logitDiff data W i c)
  have hlog : -Real.log (1 + x) ≤ (1 + x)⁻¹ - 1 := by
    rw [← Real.log_inv (1 + x)]; exact Real.log_le_sub_one_of_pos (inv_pos.mpr (by positivity))
  have hid : (1 + x)⁻¹ - 1 = -(x / (1 + x)) := by field_simp [(by positivity : 0 < 1 + x).ne']; ring
  linarith

/-- Lower bound `pllLoss data W - n * (pllLoss data W)^2 / 2 ≤ pllProxy data W`
(`lem:pll G and L (i)` lower ratio bound). -/
theorem pllLoss_mul_one_sub_le_pllProxy (data : Dataset n k d) (W : Matrix (Fin k) (Fin d) ℝ) :
    pllLoss data W - (n : ℝ) * (pllLoss data W) ^ 2 / 2 ≤ pllProxy data W := by
  classical
  by_cases hn : n = 0
  · subst hn; simp [pllLoss_def, pllProxy_def]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    let S := Finset.univ.filter fun p : Fin n × Fin k ↦ p.2 ≠ data.y p.1
    let a : Fin n × Fin k → ℝ := fun p ↦ Real.log (1 + Real.exp (-logitDiff data W p.1 p.2))
    have ha_nn : ∀ p : Fin n × Fin k, 0 ≤ a p := fun p ↦
      Real.log_nonneg (by linarith [Real.exp_nonneg (-logitDiff data W p.1 p.2)])
    have hpt : ∀ p : Fin n × Fin k, a p - (a p) ^ 2 / 2 ≤
        Real.exp (-logitDiff data W p.1 p.2) / (1 + Real.exp (-logitDiff data W p.1 p.2)) :=
      fun p ↦ by
        set x := Real.exp (-logitDiff data W p.1 p.2)
        have hexp : Real.exp (-a p) = (1 + x)⁻¹ := by
          rw [Real.exp_neg, Real.exp_log (by positivity : 0 < 1 + x)]
        have hid : 1 - (1 + x)⁻¹ = x / (1 + x) := by
          field_simp [(by positivity : 0 < 1 + x).ne']; ring
        linarith [exp_neg_le_one_sub_add_sq (ha_nn p)]
    have hsq_sum : ∑ p ∈ S, (a p) ^ 2 ≤ (∑ p ∈ S, a p) ^ 2 := by
      have hsub : (∑ p ∈ S, a p) ^ 2 - ∑ p ∈ S, (a p) ^ 2 =
          ∑ p ∈ S, a p * (∑ q ∈ S.erase p, a q) := by
        rw [sq, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [← Finset.add_sum_erase S a hp]; ring
      have hnn : 0 ≤ ∑ p ∈ S, a p * (∑ q ∈ S.erase p, a q) :=
        Finset.sum_nonneg fun p _ ↦ mul_nonneg (ha_nn p) (Finset.sum_nonneg fun q _ ↦ ha_nn q)
      linarith
    have hbij (g : Fin n × Fin k → ℝ) :
        ∑ i : Fin n, ∑ c ∈ Finset.univ.filter (· ≠ data.y i), g (i, c) = ∑ p ∈ S, g p := by
      simp_rw [Finset.sum_filter]; rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
    have hL : pllLoss data W = (1 / (n : ℝ)) * ∑ p ∈ S, a p := by
      rw [pllLoss_def, hbij (fun p ↦ Real.log (1 + Real.exp (-logitDiff data W p.1 p.2)))]
    have hG : pllProxy data W = (1 / (n : ℝ)) * ∑ p ∈ S,
        Real.exp (-logitDiff data W p.1 p.2) / (1 + Real.exp (-logitDiff data W p.1 p.2)) := by
      rw [pllProxy_def, hbij (fun p ↦
        Real.exp (-logitDiff data W p.1 p.2) / (1 + Real.exp (-logitDiff data W p.1 p.2)))]
    have hsum_ineq : ∑ p ∈ S, a p - (∑ p ∈ S, a p) ^ 2 / 2 ≤ ∑ p ∈ S,
        Real.exp (-logitDiff data W p.1 p.2) / (1 + Real.exp (-logitDiff data W p.1 p.2)) := by
      calc ∑ p ∈ S, a p - (∑ p ∈ S, a p) ^ 2 / 2
          ≤ ∑ p ∈ S, (a p - (a p) ^ 2 / 2) := by
              rw [Finset.sum_sub_distrib, ← Finset.sum_div]; linarith
        _ ≤ ∑ p ∈ S, Real.exp (-logitDiff data W p.1 p.2) /
              (1 + Real.exp (-logitDiff data W p.1 p.2)) := Finset.sum_le_sum fun p _ ↦ hpt p
    have hdiv := mul_le_mul_of_nonneg_left hsum_ineq (one_div_nonneg.mpr hn_pos.le)
    rw [show (1 / (n : ℝ)) * (∑ p ∈ S, a p - (∑ p ∈ S, a p) ^ 2 / 2) =
        pllLoss data W - (n : ℝ) * (pllLoss data W) ^ 2 / 2 by rw [hL]; field_simp [hn_pos.ne']]
      at hdiv
    linarith [hG ▸ hdiv]

/-- Ratio formulation of `lem:pll G and L (i)` when `0 < pllLoss data W`:
`1 - (n * pllLoss data W) / 2 ≤ pllProxy data W / pllLoss data W ≤ 1`. -/
theorem pllProxy_div_pllLoss_bounds {data : Dataset n k d} {W : Matrix (Fin k) (Fin d) ℝ}
    (hL : 0 < pllLoss data W) :
    1 - (n : ℝ) * pllLoss data W / 2 ≤ pllProxy data W / pllLoss data W ∧
      pllProxy data W / pllLoss data W ≤ 1 := by
  refine ⟨(le_div_iff₀ hL).mpr ?_, (div_le_one hL).mpr (pllProxy_le_pllLoss data W)⟩
  linarith [pllLoss_mul_one_sub_le_pllProxy data W,
    show (1 - (n : ℝ) * pllLoss data W / 2) * pllLoss data W =
      pllLoss data W - (n : ℝ) * (pllLoss data W) ^ 2 / 2 by ring]

/-- `lem:pll G and L (ii)` first trigger: if `pllLoss data W ≤ Real.log 2 / n`, then
`pllLoss data W ≤ 2 * pllProxy data W`. -/
theorem pllLoss_le_two_mul_pllProxy_of_pllLoss_le {data : Dataset n k d}
    {W : Matrix (Fin k) (Fin d) ℝ} (hn : 0 < n)
    (hL : pllLoss data W ≤ Real.log 2 / (n : ℝ)) : pllLoss data W ≤ 2 * pllProxy data W := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
  have hnL : (n : ℝ) * pllLoss data W ≤ 1 := ((mul_le_mul_of_nonneg_left hL hn_pos.le).trans
    (by rw [mul_div_cancel₀ _ hn_pos.ne'])).trans hlog2
  nlinarith [pllLoss_mul_one_sub_le_pllProxy data W, pllLoss_nonneg data W]

private lemma log_one_add_le_two_mul_div {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.log (1 + x) ≤ 2 * (x / (1 + x)) := by
  let g : ℝ → ℝ := fun a ↦ 2 * (1 - Real.exp (-a)) - a
  have hg_deriv : ∀ a : ℝ, HasDerivAt g (2 * Real.exp (-a) - 1) a := fun a ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 2 * (1 - Real.exp (-s))) (2 * Real.exp (-a)) a := by
      simpa using ((hasDerivAt_id a).neg.exp.const_sub 1).const_mul (2 : ℝ)
    convert h1.sub (hasDerivAt_id a) using 1; ext s; simp [g]
  have hmono : MonotoneOn g (Set.Iic (Real.log 2)) := monotoneOn_of_deriv_nonneg (convex_Iic _)
    (fun a _ ↦ (hg_deriv a).continuousAt.continuousWithinAt)
    (fun a _ ↦ (hg_deriv a).differentiableAt.differentiableWithinAt) fun a ha ↦ by
      rw [(hg_deriv a).deriv]
      have hexp : (1 / 2 : ℝ) ≤ Real.exp (-a) := by
        rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by
          rw [Real.exp_neg, Real.exp_log zero_lt_two]; norm_num]
        exact Real.exp_le_exp.mpr (neg_le_neg (interior_subset ha))
      linarith
  let a := Real.log (1 + x)
  have ha0 : 0 ≤ a := Real.log_nonneg (by linarith)
  have ha2 : a ≤ Real.log 2 := Real.log_le_log (by linarith) (by linarith)
  have hg0 : g 0 ≤ g a := hmono (Set.mem_Iic.mpr (Real.log_nonneg one_le_two)) ha2 ha0
  have hid : 1 - Real.exp (-a) = x / (1 + x) := by
    rw [Real.exp_neg, Real.exp_log (by linarith : 0 < 1 + x)]
    field_simp [(by linarith : 0 < 1 + x).ne']; ring
  simp only [g, neg_zero, Real.exp_zero, sub_self, mul_zero, sub_zero, hid] at hg0; linarith

/-- `lem:pll G and L (ii)` second trigger: if `pllProxy data W ≤ 1 / (2 * n)`, then
`pllLoss data W ≤ 2 * pllProxy data W`. -/
theorem pllLoss_le_two_mul_pllProxy_of_pllProxy_le {data : Dataset n k d}
    {W : Matrix (Fin k) (Fin d) ℝ} (hn : 0 < n)
    (hG : pllProxy data W ≤ 1 / (2 * (n : ℝ))) : pllLoss data W ≤ 2 * pllProxy data W := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum_le : ∑ i : Fin n, ∑ c ∈ Finset.univ.filter (· ≠ data.y i),
      Real.exp (-logitDiff data W i c) / (1 + Real.exp (-logitDiff data W i c)) ≤ 1 / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hG hn_pos.le
    rw [pllProxy_def, ← mul_assoc, mul_one_div_cancel hn_pos.ne', one_mul] at hmul
    exact hmul.trans_eq (by field_simp [hn_pos.ne'])
  have hpt : ∀ (i : Fin n) (c : Fin k), c ≠ data.y i →
      Real.log (1 + Real.exp (-logitDiff data W i c)) ≤
        2 * (Real.exp (-logitDiff data W i c) / (1 + Real.exp (-logitDiff data W i c))) :=
    fun i c hc ↦ by
      set x := Real.exp (-logitDiff data W i c)
      have hle_sum := (Finset.single_le_sum (f := fun c' ↦
        Real.exp (-logitDiff data W i c') / (1 + Real.exp (-logitDiff data W i c')))
        (fun c' _ ↦ (logistic_prob_pos _).le)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩)).trans
        (Finset.single_le_sum (f := fun j ↦ ∑ c' ∈ Finset.univ.filter (· ≠ data.y j),
          Real.exp (-logitDiff data W j c') / (1 + Real.exp (-logitDiff data W j c')))
          (fun j _ ↦ Finset.sum_nonneg fun c' _ ↦ (logistic_prob_pos _).le) (Finset.mem_univ i))
      have hx1 : x ≤ 1 := by
        have hhalf := hle_sum.trans hsum_le
        rw [div_le_div_iff₀ (by positivity : 0 < 1 + x) zero_lt_two] at hhalf; linarith
      exact log_one_add_le_two_mul_div (Real.exp_nonneg _) hx1
  rw [pllLoss_def, pllProxy_def, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr hn_pos.le)
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_; rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun c hc ↦ hpt i c (Finset.mem_filter.mp hc).2

end PLLProxyAndLoss

/-! ### 4. Ratio, Separability, and Repaired Lipschitz Bound -/

section PLLRatioAndSep

variable {n k d : ℕ}

private lemma logistic_prob_ratio_le (z₁ z₂ : ℝ) :
    Real.exp (-z₁) / (1 + Real.exp (-z₁)) ≤
      Real.exp |z₂ - z₁| * (Real.exp (-z₂) / (1 + Real.exp (-z₂))) := by
  have heq : ∀ z : ℝ, Real.exp (-z) / (1 + Real.exp (-z)) = (1 + Real.exp z)⁻¹ := fun z ↦ by
    have h1 : Real.exp (-z) * Real.exp z = 1 := by rw [← Real.exp_add]; simp
    rw [div_eq_iff (by positivity : 0 < 1 + Real.exp (-z)).ne']
    calc Real.exp (-z) = (1 + Real.exp z)⁻¹ * ((1 + Real.exp z) * Real.exp (-z)) := by
          rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
      _ = (1 + Real.exp z)⁻¹ * (1 + Real.exp (-z)) := by
          congr 1; rw [add_mul, one_mul, mul_comm (Real.exp z), h1, add_comm]
  rw [heq z₁, heq z₂, inv_eq_one_div, inv_eq_one_div, mul_one_div,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have h1 : 1 ≤ Real.exp |z₂ - z₁| := Real.one_le_exp (abs_nonneg _)
  have h2 : Real.exp z₂ ≤ Real.exp |z₂ - z₁| * Real.exp z₁ := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [le_abs_self (z₂ - z₁)])
  linarith

/-- Ratio of `pllProxy` under max-norm perturbation (`lem:G_ratio_pll`, Erratum 3). -/
theorem pllProxy_sub_smul_le_entryMaxNorm {data : Dataset n k d} {B : ℝ}
    (hB : AssDataBound data B) (W Δ : Matrix (Fin k) (Fin d) ℝ) (ψ η : ℝ) :
    pllProxy data (W - (ψ * η) • Δ) ≤
      Real.exp (2 * B * |ψ * η| * Matrix.entryMaxNorm Δ) * pllProxy data W := by
  have hpt : ∀ (i : Fin n) (c : Fin k),
      Real.exp (-logitDiff data (W - (ψ * η) • Δ) i c) /
          (1 + Real.exp (-logitDiff data (W - (ψ * η) • Δ) i c)) ≤
        Real.exp (2 * B * |ψ * η| * Matrix.entryMaxNorm Δ) *
          (Real.exp (-logitDiff data W i c) / (1 + Real.exp (-logitDiff data W i c))) :=
    fun i c ↦ by
      have hdiff : logitDiff data W i c - logitDiff data (W - (ψ * η) • Δ) i c =
          (ψ * η) * logitDiff data Δ i c := by
        simp [logitDiff_def, Matrix.sub_mulVec, Matrix.smul_mulVec]; ring
      have hld := abs_logitDiff_le_two_mul_eval_mul hB MatrixNormKind.signGDNorm Δ i c
      rw [MatrixNormKind.signGDNorm_eval] at hld
      have habs : |logitDiff data W i c - logitDiff data (W - (ψ * η) • Δ) i c| ≤
          2 * B * |ψ * η| * Matrix.entryMaxNorm Δ := by
        rw [hdiff, abs_mul]; exact (mul_le_mul_of_nonneg_left hld (abs_nonneg _)).trans_eq (by ring)
      exact (logistic_prob_ratio_le _ _).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr habs) (logistic_prob_pos _).le)
  rw [pllProxy_def, pllProxy_def, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_; rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun c _ ↦ hpt i c

/-- Sharp `lem:G_ratio_pll` (`main.tex:1740`, Erratum 3 repaired with `η` in the exponent):
`pllProxy data (W - (ψ * η) • Δ) ≤ Real.exp (2 * B * ψ * η * nk.eval Δ) * pllProxy data W`. -/
theorem pllProxy_sub_smul_le {data : Dataset n k d} {B : ℝ} (hB : AssDataBound data B)
    (nk : MatrixNormKind) (W Δ : Matrix (Fin k) (Fin d) ℝ)
    {ψ η : ℝ} (hψ : 0 ≤ ψ) (hη : 0 ≤ η) :
    pllProxy data (W - (ψ * η) • Δ) ≤
      Real.exp (2 * B * ψ * η * nk.eval Δ) * pllProxy data W := by
  refine (pllProxy_sub_smul_le_entryMaxNorm hB W Δ ψ η).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (pllProxy_nonneg data W))
  rw [abs_of_nonneg (mul_nonneg hψ hη)]
  exact (mul_le_mul_of_nonneg_left (nk.entryMaxNorm_le_eval Δ) (mul_nonneg (mul_nonneg
    (mul_nonneg zero_le_two (assDataBound_pos hB).le) hψ) hη)).trans_eq' (by ring)

/-- Repaired paper form of `lem:G_ratio_pll` (`main.tex:1740`, Erratum 3 with `η` in the exponent):
`pllProxy data (W - (ψ * η) • Δ) ≤ (Real.exp (2 * B * ψ * η * nk.eval Δ) + 2) * pllProxy data W`.
-/
theorem pllProxy_sub_smul_le_repaired {data : Dataset n k d} {B : ℝ} (hB : AssDataBound data B)
    (nk : MatrixNormKind) (W Δ : Matrix (Fin k) (Fin d) ℝ)
    {ψ η : ℝ} (hψ : 0 ≤ ψ) (hη : 0 ≤ η) :
    pllProxy data (W - (ψ * η) • Δ) ≤
      (Real.exp (2 * B * ψ * η * nk.eval Δ) + 2) * pllProxy data W :=
  (pllProxy_sub_smul_le hB nk W Δ hψ hη).trans
    (mul_le_mul_of_nonneg_right (by linarith) (pllProxy_nonneg data W))

/-- Low PairLogLoss implies weak separability (`lem:sep_pll`, `main.tex:1762-1768`):
if `pllLoss data W ≤ Real.log 2 / n`, then `0 ≤ logitDiff data W i c` for `c ≠ y_i`. -/
theorem logitDiff_nonneg_of_pllLoss_le {data : Dataset n k d} {W : Matrix (Fin k) (Fin d) ℝ}
    (hn : 0 < n) (hL : pllLoss data W ≤ Real.log 2 / (n : ℝ)) (i : Fin n) (c : Fin k)
    (hc : c ≠ data.y i) : 0 ≤ logitDiff data W i c := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum_log : ∑ j : Fin n, ∑ c' ∈ Finset.univ.filter (· ≠ data.y j),
      Real.log (1 + Real.exp (-logitDiff data W j c')) ≤ Real.log 2 := by
    have hmul := mul_le_mul_of_nonneg_left hL hn_pos.le
    rw [pllLoss_def, ← mul_assoc, mul_one_div_cancel hn_pos.ne', one_mul] at hmul
    exact hmul.trans_eq (by field_simp [hn_pos.ne'])
  have hterm_log := (Finset.single_le_sum (f := fun c' ↦
    Real.log (1 + Real.exp (-logitDiff data W i c'))) (fun c' _ ↦ Real.log_nonneg (by
      linarith [Real.exp_nonneg (-logitDiff data W i c')]))
    (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩)).trans ((Finset.single_le_sum
    (f := fun j ↦ ∑ c' ∈ Finset.univ.filter (· ≠ data.y j),
      Real.log (1 + Real.exp (-logitDiff data W j c')))
    (fun j _ ↦ Finset.sum_nonneg fun c' _ ↦ Real.log_nonneg (by
      linarith [Real.exp_nonneg (-logitDiff data W j c')])) (Finset.mem_univ i)).trans hsum_log)
  have hexp_le2 := (Real.log_le_log_iff (by positivity) zero_lt_two).mp hterm_log
  linarith [Real.exp_le_one_iff.mp (by linarith : Real.exp (-logitDiff data W i c) ≤ 1)]

/-- Repaired Lipschitz bound for PairLogLoss (`lem:l_pll_fast_bound`, `main.tex:1777-1783`,
Erratum 2): `|pllLoss data W - pllLoss data W₀| ≤ 2 * ((k - 1 : ℕ) : ℝ) * B * nk.eval (W - W₀)`.
-/
theorem abs_pllLoss_sub_le {data : Dataset n k d} {B : ℝ} (hB : AssDataBound data B)
    (nk : MatrixNormKind) (W W₀ : Matrix (Fin k) (Fin d) ℝ) :
    |pllLoss data W - pllLoss data W₀| ≤ 2 * ((k - 1 : ℕ) : ℝ) * B * nk.eval (W - W₀) := by
  open scoped Matrix.Norms.Frobenius in
  let φ : ℝ → ℝ := fun t ↦ pllLoss data (W₀ + t • (W - W₀))
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (Matrix.frobeniusBilin (Fin k) (Fin d)
      (pllGrad data (W₀ + t • (W - W₀))) (W - W₀)) t :=
    fun t _ ↦ hasDerivAt_pllLoss_line data W₀ (W - W₀) t
  obtain ⟨ξ, _, hslope⟩ := exists_hasDerivAt_eq_slope φ _ zero_lt_one
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    fun t ht ↦ hderiv t ⟨ht.1.le, ht.2.le⟩
  rw [show pllLoss data W - pllLoss data W₀ = Matrix.frobeniusBilin (Fin k) (Fin d)
      (pllGrad data (W₀ + ξ • (W - W₀))) (W - W₀) by
    have h0 : φ 0 = pllLoss data W₀ := by simp [φ]
    have h1 : φ 1 = pllLoss data W := by simp [φ]
    rw [sub_zero, div_one, h1, h0] at hslope; exact hslope.symm]
  have hinner : |Matrix.frobeniusBilin (Fin k) (Fin d)
        (pllGrad data (W₀ + ξ • (W - W₀))) (W - W₀)| ≤
      nk.dual.eval (pllGrad data (W₀ + ξ • (W - W₀))) * nk.eval (W - W₀) := by
    rw [abs_le]; refine ⟨?_, ?_⟩
    · rw [neg_le, ← map_neg, ← Matrix.matInner_eq_frobeniusBilin]; simpa only [nk.eval_neg] using
        nk.isDualNormPair.symm.inner_le (pllGrad data (W₀ + ξ • (W - W₀))) (-(W - W₀))
    · rw [← Matrix.matInner_eq_frobeniusBilin]
      exact nk.isDualNormPair.symm.inner_le (pllGrad data (W₀ + ξ • (W - W₀))) (W - W₀)
  have hgrad := (dual_pllGrad_le_two_mul_pllProxy hB nk (W₀ + ξ • (W - W₀))).trans
    ((mul_le_mul_of_nonneg_left (pllProxy_le_sub_one data _)
      (mul_nonneg zero_le_two (assDataBound_pos hB).le)).trans_eq
      (show 2 * B * ((k - 1 : ℕ) : ℝ) = 2 * ((k - 1 : ℕ) : ℝ) * B by ring))
  exact hinner.trans (mul_le_mul_of_nonneg_right hgrad (nk.eval_nonneg _))

end PLLRatioAndSep

/-! ### 5. Implicit Bias of NSD under PairLogLoss (`main.tex:1788`) -/

section PLLNSD

variable {n k d : ℕ}

/-- Unfactored one-step NSD descent bound for PairLogLoss (`0 < n`, `2 ≤ k`). -/
theorem pllLoss_nsd_descent_add {data : Dataset n k d} {nk : MatrixNormKind} {B : ℝ} {η : ℕ → ℝ}
    {W Δ : ℕ → Matrix (Fin k) (Fin d) ℝ} (hn : 0 < n) (hk : 2 ≤ k) (hB : AssDataBound data B)
    (hη_anti : Antitone η) (hη_nn : ∀ s, 0 ≤ η s)
    (hW : IsNSDTraj nk (pllGrad data) η W Δ) (t : ℕ) :
    pllLoss data (W (t + 1)) ≤
      pllLoss data (W t) - maxMargin data nk * η t * pllProxy data (W t) +
        2 * (η t) ^ 2 * B ^ 2 * Real.exp (2 * B * η 0) * pllProxy data (W t) := by
  have hB_pos := assDataBound_pos hB; have hηt_nn := hη_nn t; let step := -(η t • Δ t)
  obtain ⟨ζ, hζ, hrem⟩ := pllLoss_taylor_lagrange data (W t) step
  rw [← show W (t + 1) = W t + step by rw [isNSDTraj_update hW t, sub_eq_add_neg]] at hrem
  have hfo : Matrix.frobeniusBilin (Fin k) (Fin d) (pllGrad data (W t)) step ≤
      -(maxMargin data nk * η t * pllProxy data (W t)) := by
    simp only [step, map_neg, map_smul, smul_eq_mul, isSteepestStep_inner_eq (isNSDTraj_step hW t)]
    nlinarith [mul_le_mul_of_nonneg_left
      (maxMargin_mul_pllProxy_le_dual_pllGrad data nk (W t) hn hk) hηt_nn]
  have hsn : nk.eval step ≤ η t := by
    rw [show step = (-η t) • Δ t by simp [step], nk.eval_smul, abs_neg, abs_of_nonneg hηt_nn]
    exact mul_le_of_le_one_right hηt_nn (isSteepestStep_norm_le (isNSDTraj_step hW t))
  have hso_coeff : 2 * B ^ 2 * (nk.eval step) ^ 2 ≤ 2 * (η t) ^ 2 * B ^ 2 := by
    nlinarith [pow_le_pow_left₀ (nk.eval_nonneg step) hsn 2, sq_nonneg B]
  have hso_sum := (pllLoss_hessian_bound hB nk (W t + ζ • step) step).trans
    (mul_le_mul_of_nonneg_right hso_coeff (pllProxy_nonneg data _))
  have hratio : pllProxy data (W t + ζ • step) ≤
      Real.exp (2 * B * η 0) * pllProxy data (W t) := by
    rw [show W t + ζ • step = W t - (ζ * η t) • Δ t by simp [step, smul_smul, sub_eq_add_neg]]
    refine (pllProxy_sub_smul_le hB nk (W t) (Δ t) hζ.1.le hηt_nn).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (pllProxy_nonneg data (W t)))
    nlinarith [mul_le_of_le_one_right (mul_nonneg hζ.1.le hηt_nn)
      (isSteepestStep_norm_le (isNSDTraj_step hW t)),
      (mul_le_of_le_one_left hηt_nn hζ.2.le).trans (hη_anti (Nat.zero_le t)), hB_pos.le]
  linarith [mul_le_mul_of_nonneg_left hratio (by positivity : 0 ≤ 2 * (η t) ^ 2 * B ^ 2)]

/-- NSD one-step descent lemma for PairLogLoss (`main.tex:1788`). -/
theorem pllLoss_nsd_descent {data : Dataset n k d} {nk : MatrixNormKind} {B : ℝ} {η : ℕ → ℝ}
    {W Δ : ℕ → Matrix (Fin k) (Fin d) ℝ} (hn : 0 < n) (hk : 2 ≤ k) (hsep : AssSep data)
    (hB : AssDataBound data B) (hη_anti : Antitone η) (hη_nn : ∀ s, 0 ≤ η s)
    (hW : IsNSDTraj nk (pllGrad data) η W Δ) (t : ℕ) :
    pllLoss data (W (t + 1)) ≤ pllLoss data (W t) - maxMargin data nk * η t *
      (1 - (2 * B ^ 2 * Real.exp (2 * B * η 0) / maxMargin data nk) * η t) *
      pllProxy data (W t) := by
  have hγ : 0 < maxMargin data nk := (assSep_iff_maxMargin_pos data nk hn hk).mp hsep
  refine (pllLoss_nsd_descent_add hn hk hB hη_anti hη_nn hW t).trans_eq ?_
  field_simp [hγ.ne']; ring

private lemma sum_Ico_sub_pll (f : ℕ → ℝ) {M N : ℕ} (h : M ≤ N) :
    ∑ s ∈ Finset.Ico M N, (f s - f (s + 1)) = f M - f N :=
  Nat.le_induction (by simp) (fun _ hN ih ↦ by rw [Finset.sum_Ico_succ_top hN, ih]; ring) N h

/-- Given PairLogLoss proxy descent from `t₁` onward and `AssLR1 η`, produces `t₂ > t₁` after
which `L_pll(W_t) ≤ log 2 / n` and bounds `∑_{s < t₂} η_s`. -/
theorem exists_time_pllLoss_le_of_descent {data : Dataset n k d} {η : ℕ → ℝ}
    {W : ℕ → Matrix (Fin k) (Fin d) ℝ} (hn : 0 < n) (hη : AssLR1 η) (t₁ : ℕ)
    {c_desc : ℝ} (hc_desc : 0 < c_desc) (hdec : ∀ t, t₁ ≤ t →
      pllLoss data (W (t + 1)) ≤ pllLoss data (W t) - c_desc * η t * pllProxy data (W t)) :
    ∃ t₂ : ℕ, t₁ < t₂ ∧ ∑ s ∈ Finset.range t₂, η s ≤ ∑ s ∈ Finset.range t₁, η s + η 0 +
        (2 * pllLoss data (W t₁)) / (c_desc * (Real.log 2 / (n : ℝ))) ∧
      ∀ t, t₂ ≤ t → pllLoss data (W t) ≤ Real.log 2 / (n : ℝ) := by
  classical
  let Ltilde := Real.log 2 / (n : ℝ); let R := (2 * pllLoss data (W t₁)) / (c_desc * Ltilde)
  have hη_nn : ∀ s, 0 ≤ η s := fun s ↦ (assLR1_pos hη s).le
  have hLt_pos : 0 < Ltilde := div_pos (Real.log_pos one_lt_two) (Nat.cast_pos.mpr hn)
  have hR_nn : 0 ≤ R := div_nonneg (mul_nonneg zero_le_two (pllLoss_nonneg data _)) (by positivity)
  have hex : ∃ t : ℕ, t₁ + 1 ≤ t ∧ R < ∑ s ∈ Finset.Ico t₁ t, η s := by
    by_contra! hno; refine assLR1_not_summable hη (summable_of_sum_range_le
      (c := ∑ s ∈ Finset.range t₁, η s + R) hη_nn fun t ↦ ?_)
    rcases le_or_gt t t₁ with ht | ht
    · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ht)
        fun _ _ _ ↦ hη_nn _).trans (by linarith)
    · rw [← Finset.sum_range_add_sum_Ico η ht.le]; linarith [hno t ht]
  let t₂ := Nat.find hex; have ht₂ := Nat.find_spec hex
  have hsum_range_le : ∑ s ∈ Finset.range t₂, η s ≤ ∑ s ∈ Finset.range t₁, η s + η 0 + R := by
    have hprev : ∑ s ∈ Finset.Ico t₁ (t₂ - 1), η s ≤ R := by
      rcases ht₂.1.eq_or_lt with h | _
      · simpa [show t₂ = t₁ + 1 from h.symm] using hR_nn
      · by_contra! h; exact Nat.find_min hex (by omega) ⟨by omega, h⟩
    rw [← Finset.sum_range_add_sum_Ico η (by omega : t₁ ≤ t₂),
      ← Nat.sub_add_cancel (by omega : 1 ≤ t₂), Finset.sum_Ico_succ_top (by omega : t₁ ≤ t₂ - 1)]
    linarith [assLR1_antitone hη (Nat.zero_le (t₂ - 1))]
  have hL_anti : ∀ a b, t₁ ≤ a → a ≤ b → pllLoss data (W b) ≤ pllLoss data (W a) :=
    fun a b ha hb ↦ Nat.le_induction le_rfl (fun b hb ih ↦ by
      linarith [hdec b (ha.trans hb),
        mul_nonneg (mul_nonneg hc_desc.le (hη_nn b)) (pllProxy_nonneg data (W b))]) b hb
  obtain ⟨t_star, ht_star_mem, ht_star_min⟩ := Finset.exists_min_image (Finset.Ico t₁ t₂)
    (fun s ↦ pllProxy data (W s)) ⟨t₁, Finset.mem_Ico.mpr ⟨le_rfl, ht₂.1⟩⟩
  have hts := Finset.mem_Ico.mp ht_star_mem
  have hG_star : pllProxy data (W t_star) ≤ Ltilde / 2 := by
    have hmin_mul : c_desc * pllProxy data (W t_star) * ∑ s ∈ Finset.Ico t₁ t₂, η s ≤
        pllLoss data (W t₁) := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun s hs ↦ (mul_le_mul_of_nonneg_left
        (ht_star_min s hs) (mul_nonneg hc_desc.le (hη_nn s))).trans_eq' (by ring)).trans ?_
      exact (Finset.sum_le_sum fun s hs ↦ by linarith [hdec s (Finset.mem_Ico.mp hs).1]).trans
        ((sum_Ico_sub_pll (fun s ↦ pllLoss data (W s)) (by omega)).trans_le
          (by linarith [pllLoss_nonneg data (W t₂)]))
    have hlt := mul_lt_mul_of_pos_left ht₂.2 (mul_pos hc_desc (div_pos hLt_pos zero_lt_two))
    rw [show c_desc * (Ltilde / 2) * R = pllLoss data (W t₁) by
      dsimp only [R]; field_simp [hc_desc.ne', hLt_pos.ne']] at hlt
    exact le_of_mul_le_mul_right (by linarith) (mul_pos hc_desc (lt_of_le_of_lt hR_nn ht₂.2))
  have hL2_le : Ltilde / 2 ≤ 1 / (2 * (n : ℝ)) := by
    dsimp only [Ltilde]; rw [div_div, mul_comm (n : ℝ) 2]
    exact div_le_div_of_nonneg_right (by linarith [Real.log_le_sub_one_of_pos zero_lt_two])
      (by positivity)
  exact ⟨t₂, ht₂.1, hsum_range_le, fun t ht ↦ (hL_anti t_star t hts.1 (hts.2.le.trans ht)).trans
    ((pllLoss_le_two_mul_pllProxy_of_pllProxy_le hn (hG_star.trans hL2_le)).trans (by linarith))⟩

/-- Exponential PairLogLoss decay
`L_pll(W_t) ≤ (log 2 / n) * exp (-(c_desc / 2) * ∑_{s=t₂}^{t-1} η_s)`. -/
theorem pllLoss_le_exp_of_descent {data : Dataset n k d} {η : ℕ → ℝ}
    {W : ℕ → Matrix (Fin k) (Fin d) ℝ} (hn : 0 < n) {t₂ : ℕ} {c_desc : ℝ} (hc_desc : 0 ≤ c_desc)
    (hη_nn : ∀ s, 0 ≤ η s) (hL : ∀ t, t₂ ≤ t → pllLoss data (W t) ≤ Real.log 2 / (n : ℝ))
    (hdec : ∀ t, t₂ ≤ t → pllLoss data (W (t + 1)) ≤
      pllLoss data (W t) - c_desc * η t * pllProxy data (W t)) {t : ℕ} (ht : t₂ ≤ t) :
    pllLoss data (W t) ≤
      (Real.log 2 / (n : ℝ)) * Real.exp (-(c_desc / 2) * ∑ s ∈ Finset.Ico t₂ t, η s) := by
  induction t, ht using Nat.le_induction with
  | base => simp [hL t₂ le_rfl]
  | succ m hm ih =>
    have hstep1 : pllLoss data (W (m + 1)) ≤ (1 - (c_desc / 2) * η m) * pllLoss data (W m) := by
      nlinarith [mul_le_mul_of_nonneg_left
        (pllLoss_le_two_mul_pllProxy_of_pllLoss_le hn (hL m hm))
        (mul_nonneg hc_desc (hη_nn m)), hdec m hm]
    refine ((hstep1.trans (mul_le_mul_of_nonneg_right ((Real.add_one_le_exp
      (-(c_desc / 2) * η m)).trans_eq' (by ring)) (pllLoss_nonneg data _))).trans
      (mul_le_mul_of_nonneg_left ih (Real.exp_nonneg _))).trans_eq ?_
    rw [Finset.sum_Ico_succ_top hm, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]; ring_nf

private lemma exp_neg_mul_log_two_le_pll {z : ℝ} (hz : 0 ≤ z) :
    Real.exp (-z) * Real.log 2 ≤ Real.log (1 + Real.exp (-z)) := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log 2)) (sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz))) (Real.exp_nonneg _) (sub_add_cancel 1 _)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, Real.exp_log zero_lt_two] at hconv
  simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos (Real.exp (-z) * Real.log 2))
    (hconv.trans_eq (by ring) : Real.exp (Real.exp (-z) * Real.log 2) ≤ 1 + Real.exp (-z))

/-- NSD unnormalized margin lower bound for PairLogLoss (`main.tex:1788`). -/
theorem pllLoss_nsd_unnormMargin {data : Dataset n k d} {nk : MatrixNormKind} {B : ℝ}
    {η : ℕ → ℝ} {W Δ : ℕ → Matrix (Fin k) (Fin d) ℝ} (hn : 0 < n) (hk : 2 ≤ k)
    (hB : AssDataBound data B) (hη_anti : Antitone η) (hη_nn : ∀ s, 0 ≤ η s)
    (hW : IsNSDTraj nk (pllGrad data) η W Δ) {t₀ : ℕ}
    (hL : ∀ t, t₀ ≤ t → pllLoss data (W t) ≤ Real.log 2 / (n : ℝ))
    {t : ℕ} (ht : t₀ ≤ t) :
    maxMargin data nk * ∑ s ∈ Finset.Ico t₀ t, η s * (pllProxy data (W s) / pllLoss data (W s)) -
        2 * B ^ 2 * Real.exp (2 * B * η 0) * ∑ s ∈ Finset.Ico t₀ t, (η s) ^ 2 ≤
      unnormMargin data (W t) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let γ := maxMargin data nk; let α₂ := 2 * B ^ 2 * Real.exp (2 * B * η 0)
  have hL_bound : ∀ m, t₀ ≤ m → pllLoss data (W m) ≤ (Real.log 2 / (n : ℝ)) *
      Real.exp (-γ * ∑ s ∈ Finset.Ico t₀ m, η s * (pllProxy data (W s) / pllLoss data (W s)) +
        α₂ * ∑ s ∈ Finset.Ico t₀ m, (η s) ^ 2) := fun m hm ↦ by
    induction m, hm using Nat.le_induction with | base => simp [hL t₀ le_rfl] | succ m hm ih =>
      have hL_pos := lt_of_lt_of_le (pllProxy_pos data (W m) hn hk) (pllProxy_le_pllLoss data (W m))
      let r := pllProxy data (W m) / pllLoss data (W m)
      have hfac : pllLoss data (W (m + 1)) ≤
          pllLoss data (W m) * (1 - γ * η m * r + α₂ * (η m) ^ 2 * r) :=
        (pllLoss_nsd_descent_add hn hk hB hη_anti hη_nn hW m).trans_eq
          (by dsimp only [γ, α₂, r]; field_simp [hL_pos.ne'])
      have harg : 1 - γ * η m * r + α₂ * (η m) ^ 2 * r ≤
          Real.exp (-γ * (η m * r) + α₂ * (η m) ^ 2) := by
        have hq := mul_le_of_le_one_right (mul_nonneg (by positivity : 0 ≤ α₂) (sq_nonneg (η m)))
          ((div_le_one hL_pos).mpr (pllProxy_le_pllLoss data (W m)))
        linarith [Real.add_one_le_exp (-γ * (η m * r) + α₂ * (η m) ^ 2)]
      refine ((hfac.trans (mul_le_mul_of_nonneg_left harg hL_pos.le)).trans
        (mul_le_mul_of_nonneg_right ih (Real.exp_nonneg _))).trans_eq ?_
      rw [mul_assoc, ← Real.exp_add, Finset.sum_Ico_succ_top hm, Finset.sum_Ico_succ_top hm]
      dsimp only [r]; ring_nf
  obtain ⟨i, c, hc, hmargin⟩ := exists_eq_unnormMargin data (W t) hn hk
  have h1 := exp_neg_mul_log_two_le_pll
    (hmargin ▸ logitDiff_nonneg_of_pllLoss_le hn (hL t ht) i c hc)
  have h2 : Real.log (1 + Real.exp (-unnormMargin data (W t))) ≤
      (n : ℝ) * pllLoss data (W t) := by
    rw [pllLoss_def, one_div, ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
    exact (hmargin ▸ Finset.single_le_sum
      (f := fun c' ↦ Real.log (1 + Real.exp (-logitDiff data (W t) i c')))
      (fun c' _ ↦ Real.log_nonneg (by linarith [Real.exp_nonneg (-logitDiff data (W t) i c')]))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩)).trans (Finset.single_le_sum
      (f := fun j ↦ ∑ c' ∈ Finset.univ.filter (· ≠ data.y j),
        Real.log (1 + Real.exp (-logitDiff data (W t) j c')))
      (fun j _ ↦ Finset.sum_nonneg fun c' _ ↦
        Real.log_nonneg (by linarith [Real.exp_nonneg (-logitDiff data (W t) j c')]))
      (Finset.mem_univ i))
  have hlin := Real.exp_le_exp.mp (le_of_mul_le_mul_right ((h1.trans (h2.trans
    ((mul_le_mul_of_nonneg_left (hL_bound t ht) hn_pos.le).trans_eq
      (by rw [← mul_assoc, mul_div_cancel₀ _ hn_pos.ne'])))).trans_eq (mul_comm _ _))
    (Real.log_pos one_lt_two))
  dsimp only [γ, α₂] at hlin; linarith

private lemma pllLoss_nsd_marginGap_explicit {data : Dataset n k d} {nk : MatrixNormKind} {B : ℝ}
    {η : ℕ → ℝ} {W Δ : ℕ → Matrix (Fin k) (Fin d) ℝ} (hn : 0 < n) (hk : 2 ≤ k)
    (hsep : AssSep data) (hη : AssLR1 η) (hB : AssDataBound data B)
    (hW : IsNSDTraj nk (pllGrad data) η W Δ) :
    ∃ (t₂ : ℕ) (C C₀ : ℝ), 0 < C ∧ 0 < C₀ ∧
      ∑ s ∈ Finset.range t₂, η s ≤ C₀ * (n : ℝ) * (1 + pllLoss data (W 0)) ∧
      ∀ t, t₂ < t → 0 < nk.eval (W t) ∧
        |unnormMargin data (W t) / nk.eval (W t) - maxMargin data nk| ≤
          C * ((∑ s ∈ Finset.Ico t₂ t,
              η s * Real.exp (-(maxMargin data nk / 4) * ∑ τ ∈ Finset.Ico t₂ s, η τ)) +
            ∑ s ∈ Finset.range t₂, η s + ∑ s ∈ Finset.Ico t₂ t, (η s) ^ 2) /
            ∑ s ∈ Finset.range t, η s := by
  have hγ : 0 < maxMargin data nk := (assSep_iff_maxMargin_pos data nk hn hk).mp hsep
  have hB_pos := assDataBound_pos hB; have hη_anti := assLR1_antitone hη
  have hη_pos := assLR1_pos hη; have hη_nn : ∀ s, 0 ≤ η s := fun s ↦ (hη_pos s).le
  let γ := maxMargin data nk; let α₂ := 2 * B ^ 2 * Real.exp (2 * B * η 0); let α₁ := α₂ / γ
  have hα₂_pos : 0 < α₂ := by positivity
  obtain ⟨t₁, ht₁⟩ := ((assLR1_tendsto hη).eventually
    (gt_mem_nhds (by positivity : 0 < 1 / (4 * α₁)))).exists_forall_of_atTop
  have hdec_t₁ : ∀ t, t₁ ≤ t → pllLoss data (W (t + 1)) ≤
      pllLoss data (W t) - (γ / 2) * η t * pllProxy data (W t) := fun t ht ↦ by
    have hα_le : α₁ * η t ≤ 1 / 4 := (mul_le_mul_of_nonneg_left (ht₁ t ht).le
      (div_pos hα₂_pos hγ).le).trans_eq (by dsimp only [α₁, γ]; field_simp [hα₂_pos.ne', hγ.ne'])
    nlinarith [pllLoss_nsd_descent hn hk hsep hB hη_anti hη_nn hW t,
      mul_nonneg (mul_nonneg hγ.le (hη_nn t)) (pllProxy_nonneg data (W t))]
  obtain ⟨t₂, ht₁₂, hsum_t₂, hloss_le⟩ :=
    exists_time_pllLoss_le_of_descent hn hη t₁ (by positivity : 0 < γ / 2) hdec_t₁
  have hloss_exp : ∀ t, t₂ ≤ t → pllLoss data (W t) ≤
      (Real.log 2 / (n : ℝ)) * Real.exp (-(γ / 4) * ∑ s ∈ Finset.Ico t₂ t, η s) := fun t ht ↦
    (pllLoss_le_exp_of_descent hn (by positivity : 0 ≤ γ / 2) hη_nn hloss_le
      (fun s hs ↦ hdec_t₁ s (ht₁₂.le.trans hs)) ht).trans_eq (by ring_nf)
  have hsmall : ∀ s, t₂ ≤ s → α₂ * η s ≤ γ / 4 := fun s hs ↦
    (mul_le_mul_of_nonneg_left (ht₁ s (ht₁₂.le.trans hs)).le hα₂_pos.le).trans_eq
      (by dsimp only [α₁]; field_simp [hγ.ne', hα₂_pos.ne'])
  have ht₂_pos : 0 < t₂ := Nat.lt_of_le_of_lt (Nat.zero_le t₁) ht₁₂
  let C := max (2 * γ) (8 * max (γ * (nk.eval (W 0) / η 0 + 1)) (max γ α₂))
  have hgap : ∀ t, t₂ < t → 0 < nk.eval (W t) ∧
      |unnormMargin data (W t) / nk.eval (W t) - γ| ≤
        C * ((∑ s ∈ Finset.Ico t₂ t, η s * Real.exp (-(γ / 4) * ∑ τ ∈ Finset.Ico t₂ s, η τ)) +
          ∑ s ∈ Finset.range t₂, η s + ∑ s ∈ Finset.Ico t₂ t, (η s) ^ 2) /
          ∑ s ∈ Finset.range t, η s := fun t ht ↦ by
    let B₁ := ∑ s ∈ Finset.range t₂, η s
    let A := ∑ s ∈ Finset.Ico t₂ t, η s * Real.exp (-(γ / 4) * ∑ τ ∈ Finset.Ico t₂ s, η τ)
    let Q := ∑ s ∈ Finset.Ico t₂ t, (η s) ^ 2; let S₂ := ∑ s ∈ Finset.Ico t₂ t, η s
    let S := ∑ s ∈ Finset.range t, η s
    have hB₁_pos : 0 < B₁ := lt_of_lt_of_le (hη_pos 0)
      (Finset.single_le_sum (f := η) (fun _ _ ↦ hη_nn _) (Finset.mem_range.mpr ht₂_pos))
    have hS₂_pos : 0 < S₂ := lt_of_lt_of_le (hη_pos t₂)
      (Finset.single_le_sum (f := η) (fun _ _ ↦ hη_nn _) (Finset.mem_Ico.mpr ⟨le_rfl, ht⟩))
    have hS_split : S = B₁ + S₂ := (Finset.sum_range_add_sum_Ico η ht.le).symm
    have hS_pos : 0 < S := hS_split ▸ add_pos hB₁_pos hS₂_pos
    have hA_nn : 0 ≤ A := Finset.sum_nonneg fun s _ ↦ mul_nonneg (hη_nn s) (Real.exp_nonneg _)
    have hQ_nn : 0 ≤ Q := Finset.sum_nonneg fun s _ ↦ sq_nonneg (η s)
    have hnorm_pos : 0 < nk.eval (W t) := lt_of_le_of_ne (nk.eval_nonneg _) fun h0 ↦ by
      have hL_lt : pllLoss data (W t) < Real.log 2 / (n : ℝ) := (hloss_exp t ht.le).trans_lt
        (mul_lt_of_lt_one_right (by positivity) (Real.exp_lt_one_iff.mpr (by nlinarith)))
      linarith [pllLoss_zero_ge_log_two data hn hk, (nk.eval_eq_zero_iff _).mp h0.symm ▸ hL_lt]
    refine ⟨hnorm_pos, ?_⟩
    rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ hnorm_pos).mpr
      (unnormMargin_le_maxMargin_mul data nk (W t) hn hk))), neg_sub]
    rcases le_or_gt S₂ B₁ with hcase | hcase
    · obtain ⟨i, c, hc, heq⟩ := exists_eq_unnormMargin data (W t) hn hk
      have h1 : γ - unnormMargin data (W t) / nk.eval (W t) ≤ γ := by
        linarith [div_nonneg (heq ▸ logitDiff_nonneg_of_pllLoss_le hn (hloss_le t ht.le) i c hc)
          hnorm_pos.le]
      have : 2 * γ ≤ C := le_max_left _ _
      exact h1.trans ((le_div_iff₀ hS_pos).mpr (by dsimp only [S, B₁, A, Q] at *; nlinarith))
    · have hL_pos : ∀ s, 0 < pllLoss data (W s) := fun s ↦
        lt_of_lt_of_le (pllProxy_pos data (W s) hn hk) (pllProxy_le_pllLoss data (W s))
      have hrat1 : ∀ s, t₂ ≤ s → 1 / 2 ≤ pllProxy data (W s) / pllLoss data (W s) := fun s hs ↦
        (le_div_iff₀ (hL_pos s)).mpr
          (by linarith [pllLoss_le_two_mul_pllProxy_of_pllLoss_le hn (hloss_le s hs)])
      have hrat2 : ∀ s, t₂ ≤ s → 1 - Real.exp (-(γ / 4) * ∑ τ ∈ Finset.Ico t₂ s, η τ) ≤
          pllProxy data (W s) / pllLoss data (W s) := fun s hs ↦ by
        have h1 := (mul_le_mul_of_nonneg_left (hloss_exp s hs) (Nat.cast_nonneg n)).trans_eq
          (by rw [← mul_assoc, mul_div_cancel₀ _ (Nat.cast_pos.mpr hn).ne'])
        have h2 := mul_le_of_le_one_left (Real.exp_nonneg (-(γ / 4) * ∑ τ ∈ Finset.Ico t₂ s, η τ))
          (by linarith [Real.log_le_sub_one_of_pos zero_lt_two] : Real.log 2 / 2 ≤ 1)
        linarith [(pllProxy_div_pllLoss_bounds (hL_pos s)).1]
      have hmargin_lb := pllLoss_nsd_unnormMargin hn hk hB hη_anti hη_nn hW hloss_le ht.le
      have hnorm_ge : S / 8 ≤ nk.eval (W t) := by
        have hsum : (γ / 4) * S₂ ≤ γ * ∑ s ∈ Finset.Ico t₂ t, η s *
            (pllProxy data (W s) / pllLoss data (W s)) - α₂ * Q := by
          dsimp only [S₂, Q]; simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_le_sum fun s hs ↦ ?_
          have hg := (Finset.mem_Ico.mp hs).1
          linarith [mul_le_mul_of_nonneg_left (hrat1 s hg) (mul_nonneg hγ.le (hη_nn s)),
            mul_le_mul_of_nonneg_right (hsmall s hg) (hη_nn s),
            show α₂ * (η s) ^ 2 = α₂ * η s * η s by ring]
        have hq : (γ / 4) * S₂ ≤ unnormMargin data (W t) := by
          dsimp only [S₂, Q] at hsum ⊢; linarith
        nlinarith [unnormMargin_le_maxMargin_mul data nk (W t) hn hk]
      have hmargin_sharp : γ * S₂ - γ * A - α₂ * Q ≤ unnormMargin data (W t) := by
        have hsum : S₂ - A ≤
            ∑ s ∈ Finset.Ico t₂ t, η s * (pllProxy data (W s) / pllLoss data (W s)) := by
          dsimp only [S₂, A]; rw [← Finset.sum_sub_distrib]
          refine Finset.sum_le_sum fun s hs ↦ ?_
          linarith [mul_le_mul_of_nonneg_left (hrat2 s (Finset.mem_Ico.mp hs).1) (hη_nn s)]
        dsimp only [S₂, A, Q] at hsum ⊢; nlinarith
      have hW0_le : nk.eval (W 0) ≤ (nk.eval (W 0) / η 0) * B₁ :=
        (le_of_eq (by field_simp [(hη_pos 0).ne'])).trans (mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (f := η) (fun _ _ ↦ hη_nn _) (Finset.mem_range.mpr ht₂_pos))
          (div_nonneg (nk.eval_nonneg (W 0)) (hη_pos 0).le))
      let M₁ := max (γ * (nk.eval (W 0) / η 0 + 1)) (max γ α₂)
      have hM₁_nn : 0 ≤ M₁ := le_trans hγ.le (le_trans (le_max_left _ _) (le_max_right _ _))
      have hnorm_t : nk.eval (W t) ≤ nk.eval (W 0) + S := nsd_eval_le nk hη_nn hW t
      have hnum_le : γ * nk.eval (W t) - unnormMargin data (W t) ≤ M₁ * (A + B₁ + Q) := by
        nlinarith [hnorm_t, (le_max_left _ _ : γ * (nk.eval (W 0) / η 0 + 1) ≤ M₁),
          (le_trans (le_max_left _ _) (le_max_right _ _) : γ ≤ M₁),
          (le_trans (le_max_right _ _) (le_max_right _ _) : α₂ ≤ M₁)]
      have hABQ_nn : 0 ≤ A + B₁ + Q := add_nonneg (add_nonneg hA_nn hB₁_pos.le) hQ_nn
      rw [show γ - unnormMargin data (W t) / nk.eval (W t) =
          (γ * nk.eval (W t) - unnormMargin data (W t)) / nk.eval (W t)
        by field_simp [hnorm_pos.ne']]
      exact (div_le_div₀ (mul_nonneg hM₁_nn hABQ_nn) hnum_le (by positivity) hnorm_ge).trans
        ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _ : 8 * M₁ ≤ C)
          hABQ_nn) hS_pos.le).trans_eq' (by ring))
  let S₀ := ∑ s ∈ Finset.range t₁, η s; have hS₀_nn : 0 ≤ S₀ := Finset.sum_nonneg fun s _ ↦ hη_nn s
  have hWt₁_le : pllLoss data (W t₁) ≤
      pllLoss data (W 0) + 2 * ((k - 1 : ℕ) : ℝ) * B * S₀ := by
    have h1 := (le_abs_self (pllLoss data (W t₁) - pllLoss data (W 0))).trans
      (abs_pllLoss_sub_le hB nk (W t₁) (W 0))
    have h2 := mul_le_mul_of_nonneg_left (eval_sub_init_le_sum nk hη_nn
      (fun s ↦ isSteepestStep_norm_le (isNSDTraj_step hW s))
      (fun s ↦ isNSDTraj_update hW s) t₁) (by positivity : 0 ≤ 2 * ((k - 1 : ℕ) : ℝ) * B)
    dsimp only [S₀]; linarith
  let C₀ := S₀ + η 0 + 4 * max 1 (2 * ((k - 1 : ℕ) : ℝ) * B * S₀) / (γ * Real.log 2)
  have hsum_C₀ : ∑ s ∈ Finset.range t₂, η s ≤ C₀ * (n : ℝ) * (1 + pllLoss data (W 0)) := by
    have hnum : pllLoss data (W t₁) ≤
        max 1 (2 * ((k - 1 : ℕ) : ℝ) * B * S₀) * (1 + pllLoss data (W 0)) := by
      nlinarith [le_max_left (1 : ℝ) (2 * ((k - 1 : ℕ) : ℝ) * B * S₀),
        le_max_right (1 : ℝ) (2 * ((k - 1 : ℕ) : ℝ) * B * S₀), pllLoss_nonneg data (W 0)]
    have hfrac : (2 * pllLoss data (W t₁)) / ((γ / 2) * (Real.log 2 / (n : ℝ))) ≤
        (4 * max 1 (2 * ((k - 1 : ℕ) : ℝ) * B * S₀) / (γ * Real.log 2)) *
          (n : ℝ) * (1 + pllLoss data (W 0)) :=
      ((mul_le_mul_of_nonneg_left hnum (by positivity :
          0 ≤ 4 * (n : ℝ) / (γ * Real.log 2))).trans_eq (by ring)).trans_eq'
        (by field_simp [(Nat.cast_pos.mpr hn).ne', hγ.ne', (Real.log_pos one_lt_two).ne']; ring)
    have hpre : S₀ + η 0 ≤ (S₀ + η 0) * ((n : ℝ) * (1 + pllLoss data (W 0))) :=
      le_mul_of_one_le_right (add_nonneg hS₀_nn (hη_nn 0))
        (by nlinarith [(Nat.one_le_cast (α := ℝ)).mpr hn, pllLoss_nonneg data (W 0)])
    dsimp only [C₀]; linarith
  exact ⟨t₂, C, C₀, lt_of_lt_of_le (by positivity) (le_max_left _ _),
    add_pos_of_nonneg_of_pos (add_nonneg hS₀_nn (hη_nn 0)) (by positivity), hsum_C₀, hgap⟩

/-- General NSD margin-gap convergence theorem for PairLogLoss (`main.tex:1788`). -/
theorem pllLoss_nsd_marginGap {data : Dataset n k d} {nk : MatrixNormKind} {B : ℝ} {η : ℕ → ℝ}
    {W Δ : ℕ → Matrix (Fin k) (Fin d) ℝ} (hn : 0 < n) (hk : 2 ≤ k) (hsep : AssSep data)
    (hη : AssLR1 η) (hB : AssDataBound data B) (hW : IsNSDTraj nk (pllGrad data) η W Δ) :
    ∃ (t₂ : ℕ) (C : ℝ), 0 < C ∧ ∀ t, t₂ < t → 0 < nk.eval (W t) ∧
      |unnormMargin data (W t) / nk.eval (W t) - maxMargin data nk| ≤
        C * ((∑ s ∈ Finset.Ico t₂ t,
            η s * Real.exp (-(maxMargin data nk / 4) * ∑ τ ∈ Finset.Ico t₂ s, η τ)) +
          ∑ s ∈ Finset.range t₂, η s + ∑ s ∈ Finset.Ico t₂ t, (η s) ^ 2) /
          ∑ s ∈ Finset.range t, η s :=
  let ⟨t₂, C, _, hC, _, _, hgap⟩ := pllLoss_nsd_marginGap_explicit hn hk hsep hη hB hW
  ⟨t₂, C, hC, hgap⟩

private lemma pllLoss_nsd_marginGap_rate_core {data : Dataset n k d} {nk : MatrixNormKind}
    {B c a : ℝ} {W Δ : ℕ → Matrix (Fin k) (Fin d) ℝ} (hn : 0 < n) (hk : 2 ≤ k)
    (hsep : AssSep data) (hB : AssDataBound data B) (hc : 0 < c) (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hW : IsNSDTraj nk (pllGrad data) (powerLR c a) W Δ) {T₁ : ℕ} {g den : ℕ → ℝ}
    {M_Q c_den : ℝ} (hMQ : 0 < M_Q) (hcden : 0 < c_den) (hn_le : ∀ t, T₁ ≤ t → (n : ℝ) ≤ g t)
    (hQ_bd : ∀ M t, T₁ ≤ t → ∑ s ∈ Finset.Ico M t, (powerLR c a s) ^ 2 ≤ M_Q * g t)
    (hden_bd : ∀ t, T₁ ≤ t → c_den * den t ≤ ∑ s ∈ Finset.range t, powerLR c a s)
    (hden_pos : ∀ t, T₁ ≤ t → 0 < den t) :
    ∃ (C : ℝ) (T₀ : ℕ), 0 < C ∧ ∀ t, T₀ ≤ t → 0 < nk.eval (W t) ∧
      |unnormMargin data (W t) / nk.eval (W t) - maxMargin data nk| ≤ C * g t / den t := by
  have hη := powerLR_satisfies_assLR1 hc ha0 ha1
  have hγ : 0 < maxMargin data nk := (assSep_iff_maxMargin_pos data nk hn hk).mp hsep
  obtain ⟨t₂, C, C₀, hC, hC₀, hsum_t₂, hgap⟩ := pllLoss_nsd_marginGap_explicit hn hk hsep hη hB hW
  let C_A := Real.exp ((maxMargin data nk / 4) * powerLR c a 0) / (maxMargin data nk / 4)
  let C_B := C₀ * (1 + pllLoss data (W 0))
  have hCA_pos : 0 < C_A := by positivity
  have hCB_pos : 0 < C_B := mul_pos hC₀ (by linarith [pllLoss_nonneg data (W 0)])
  refine ⟨C * (C_A + C_B + M_Q) / c_den, max (t₂ + 1) T₁, by positivity, fun t ht ↦ ?_⟩
  have ht_gt : t₂ < t := Nat.lt_of_succ_le ((le_max_left _ _).trans ht)
  have ht₁ : T₁ ≤ t := (le_max_right _ _).trans ht
  obtain ⟨hnorm_pos, hbd⟩ := hgap t ht_gt; refine ⟨hnorm_pos, ?_⟩
  have hA := sum_mul_exp_neg_sum_le (by positivity : 0 < maxMargin data nk / 4)
    (assLR1_antitone hη) (fun s ↦ (assLR1_pos hη s).le) ht_gt.le
  have hng := hn_le t ht₁; have hden := hden_bd t ht₁; have hdpos := hden_pos t ht₁
  have hsum_pos := lt_of_lt_of_le (mul_pos hcden hdpos) hden
  calc |unnormMargin data (W t) / nk.eval (W t) - maxMargin data nk|
      ≤ C * (C_A * g t + C_B * g t + M_Q * g t) / ∑ s ∈ Finset.range t, powerLR c a s :=
        hbd.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
          (hA.trans (le_mul_of_one_le_right hCA_pos.le (((Nat.one_le_cast (α := ℝ)).mpr hn).trans
            hng))) (hsum_t₂.trans ((mul_le_mul_of_nonneg_left hng hCB_pos.le).trans_eq'
            (by dsimp only [C_B]; ring)))) (hQ_bd t₂ t ht₁)) hC.le) hsum_pos.le)
    _ ≤ C * (C_A + C_B + M_Q) * g t / (c_den * den t) :=
        (div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg hC.le (by positivity))
          ((Nat.cast_nonneg n).trans hng)) (mul_pos hcden hdpos) hden).trans_eq' (by ring)
    _ = C * (C_A + C_B + M_Q) / c_den * g t / den t := by ring

/-- Unified four-regime NSD margin convergence rates for PairLogLoss (`main.tex:1788`,
`cor:nsd` rates) under `powerLR c a` (`0 < a ≤ 1`). -/
theorem pllLoss_nsd_marginGap_rates {data : Dataset n k d} {nk : MatrixNormKind} {B c a : ℝ}
    {W Δ : ℕ → Matrix (Fin k) (Fin d) ℝ} (hn : 0 < n) (hk : 2 ≤ k) (hsep : AssSep data)
    (hB : AssDataBound data B) (hc : 0 < c) (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hW : IsNSDTraj nk (pllGrad data) (powerLR c a) W Δ) :
    ∃ (C : ℝ) (T₀ : ℕ), 0 < C ∧ ∀ t, T₀ ≤ t → 0 < nk.eval (W t) ∧
      |unnormMargin data (W t) / nk.eval (W t) - maxMargin data nk| ≤
        if a < 1 / 2 then C * ((t : ℝ) ^ (1 - 2 * a) + (n : ℝ)) / (t : ℝ) ^ (1 - a)
        else if a = 1 / 2 then C * (Real.log (t : ℝ) + (n : ℝ)) / (t : ℝ) ^ (1 / 2 : ℝ)
        else if a < 1 then C * (n : ℝ) / (t : ℝ) ^ (1 - a)
        else C * (n : ℝ) / Real.log (t : ℝ) := by
  by_cases hlt : a < 1 / 2
  · obtain ⟨T_sum, hT_sum, hsum_lb⟩ := sum_powerLR_ge_rpow hc ha0.le (by linarith : a < 1)
    have ⟨h12a, h1a⟩ : 0 < 1 - 2 * a ∧ 0 < 1 - a := ⟨by linarith, by linarith⟩
    simpa only [hlt, ↓reduceIte] using
      pllLoss_nsd_marginGap_rate_core hn hk hsep hB hc ha0 ha1 hW
        (by positivity : 0 < c ^ 2 * 2 ^ (1 - 2 * a) / (1 - 2 * a))
        (by positivity : 0 < c / (2 * (1 - a)))
        (fun t _ ↦ le_add_of_nonneg_left (Real.rpow_nonneg (Nat.cast_nonneg t) _))
        (fun M t ht ↦ (sum_powerLR_sq_le_lt_half ha0.le hlt c M (hT_sum.trans ht)).trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Nat.cast_nonneg n)) (by positivity)))
        hsum_lb (fun t ht ↦ Real.rpow_pos_of_pos (by exact_mod_cast hT_sum.trans ht) _)
  · by_cases heq : a = 1 / 2
    · subst heq; obtain ⟨T_sum, hT_sum, hsum_lb⟩ :=
        sum_powerLR_ge_rpow hc (a := 1 / 2) (by norm_num) (by norm_num)
      simpa only [lt_irrefl, ↓reduceIte] using
        pllLoss_nsd_marginGap_rate_core (T₁ := max T_sum 2) hn hk hsep hB hc
          (by norm_num) (by norm_num) hW (by positivity : 0 < 2 * c ^ 2) hc
          (fun t ht ↦ le_add_of_nonneg_left
            (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ t))))
          (fun M t ht ↦ (sum_powerLR_sq_le_eq_half c M ((le_max_right T_sum 2).trans ht)).trans
            (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Nat.cast_nonneg n))
              (by positivity)))
          (fun t ht ↦ (hsum_lb t ((le_max_left T_sum 2).trans ht)).trans_eq' (by norm_num))
          (fun t ht ↦ Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 1 ≤ t)) _)
    · by_cases hlt1 : a < 1
      · have ha_gt : 1 / 2 < a := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
        obtain ⟨T_sum, hT_sum, hsum_lb⟩ := sum_powerLR_ge_rpow hc (by linarith : 0 ≤ a) hlt1
        simpa only [hlt, heq, hlt1, ↓reduceIte] using
          pllLoss_nsd_marginGap_rate_core hn hk hsep hB hc ha0 ha1 hW
            (div_pos (sq_pos_of_pos hc) (by linarith)) (div_pos hc (by linarith))
            (fun _ _ ↦ le_rfl)
            (fun M t _ ↦ (sum_powerLR_sq_le_gt_half ha_gt c M t).trans
              (le_mul_of_one_le_right (div_nonneg (sq_nonneg c) (by linarith))
                (by exact_mod_cast hn)))
            hsum_lb (fun t ht ↦ Real.rpow_pos_of_pos (by exact_mod_cast hT_sum.trans ht) _)
      · have ha_eq : a = 1 := le_antisymm ha1 (not_lt.mp hlt1); subst ha_eq
        simpa only [hlt, heq, hlt1, ↓reduceIte] using
          pllLoss_nsd_marginGap_rate_core (T₁ := 2) hn hk hsep hB hc zero_lt_one le_rfl hW
            (by norm_num; exact sq_pos_of_pos hc : 0 < c ^ 2 / (2 * (1 : ℝ) - 1))
            (by positivity : 0 < c / 2) (fun _ _ ↦ le_rfl)
            (fun M t _ ↦ (sum_powerLR_sq_le_gt_half (by norm_num : (1 / 2 : ℝ) < 1) c M t).trans
              (le_mul_of_one_le_right (by positivity) (by exact_mod_cast hn : (1 : ℝ) ≤ n)))
            (fun _ ht ↦ sum_powerLR_ge_log hc.le (by omega))
            (fun t ht ↦ Real.log_pos (by exact_mod_cast (by omega : 1 < t)))

end PLLNSD

end Papers.arxiv_2502_04664
