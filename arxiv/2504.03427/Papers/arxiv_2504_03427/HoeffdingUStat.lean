module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan-Paul Lerch, Martin Wahl, Petr
   Zamolodtchikov, "On empirical Hodge Laplacians under the manifold hypothesis",
   arXiv:2504.03427 (v2), https://arxiv.org/abs/2504.03427. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_03427.HoeffdingDecomp
public import Papers.arxiv_2504_03427.SymmetrizationChaos
public import Papers.arxiv_2504_03427.UStatDecoupling

import PaperLib.Analysis.BooleanFunction.Hypercontractivity
import PaperLib.Statistics.Asymptotic.UStatisticMoment
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Degenerate U-Statistic Moment Bounds and Finite-Sample Concentration

This module combines Rademacher symmetrization, the Bonami chaos inequality, permutation
decoupling, and the nonnegative-sum moment inequality to prove $L^p$ moment bounds for degenerate
$U$-statistics and high-probability concentration inequalities for centered general $U$-statistics
on product probability spaces.

## Main declarations

- `degenerate_uStat_moment_bound`: $L^p$ moment bound for degenerate symmetric $U$-statistics.
- `uStatConcConst`, `uStatConcConst_pos`: explicit concentration constant.
- `uStat_tail_of_hoeffding_bounds`, `uStat_concentration_of_hoeffding_bounds`: tail and
  high-probability concentration bounds for centered $U$-statistics on $\mu^{\otimes n}$.

## Source correspondence

Formalizes the degenerate $U$-statistic moment bound and tail concentration proof of Proposition
`\ref{Prop:conc:U:statistic}` in Section `\label{section:variance}` of `arXiv:2504.03427v2`.
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2504_03427

private lemma cubeExpect_fin {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    BooleanFunction.cubeExpect f = (∑ x : Fin n → Bool, f x) / (2 : ℝ) ^ n := by
  rw [BooleanFunction.cubeExpect_def, Fintype.card_fin]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext x
  simp [@Finset.mem_univ _ BooleanFunction.instFintypeBoolCube, @Finset.mem_univ _ Pi.instFintype]

private lemma lpNorm_rpow_eq_toReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {q : ℝ} (hq0 : 0 < q) {u : Ω → ℝ} (hu0 : ∀ y, 0 ≤ u y) (hu_meas : Measurable u) :
    (eLpNorm u (ENNReal.ofReal q) P).toReal = (∫ y, (u y) ^ q ∂P) ^ (1 / q) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hq0)
      ENNReal.ofReal_ne_top hu_meas.aestronglyMeasurable,
    ENNReal.toReal_ofReal hq0.le, ← ENNReal.toReal_rpow,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y ↦ Real.rpow_nonneg (hu0 y) q)
      (hu_meas.pow_const q).aestronglyMeasurable]
  congr 2; refine lintegral_congr fun y ↦ ?_
  rw [Real.eNorm_eq_ofReal (hu0 y), ENNReal.ofReal_rpow_of_nonneg (hu0 y) hq0.le]

/-! ### 6. Degenerate $U$-Statistic Moment Bounds and High-Probability Concentration -/

section Concentration

variable {α : Type*} [MeasurableSpace α]

/-- **Moment Bound for Degenerate Symmetric $U$-Statistics**: for $1 \le k \le n$, block count
$m = n / k$, a bounded measurable symmetric degenerate kernel $g : (\mathrm{Fin}\,k \to \alpha)
\to \mathbb{R}$ satisfying $|g| \le B_\infty$ and $\|g\|_{L^2(\mu^{\otimes k})} \le B_2$, and any
exponent $p \ge 2$,
$\bigl(\mathbb{E}\,\bigl|\binom{n}{k}^{-1/2} \sum_{e : \mathrm{Fin}\,k \hookrightarrow_o
\mathrm{Fin}\,n} g(X \circ e)\bigr|^p\bigr)^{1/p} \le
2^k (p - 1)^{k / 2} \bigl(\sqrt{2}\,B_2 + 2 \sqrt{p / m}\,B_\infty\bigr)$. -/
theorem degenerate_uStat_moment_bound {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {μ : Measure α} [IsProbabilityMeasure μ] {g : (Fin k → α) → ℝ}
    (hg_sym : ProbabilityTheory.IsSymmetricKernel g) (hg_meas : Measurable g)
    (hdeg : ∀ (r : Fin k) (z : Fin k → α), ∫ u, g (Function.update z r u) ∂μ = 0)
    {B_inf B_two : ℝ} (hB_inf0 : 0 ≤ B_inf) (hB_two0 : 0 ≤ B_two)
    (h_inf : ∀ z, |g z| ≤ B_inf)
    (h_two : (∫ z, (g z) ^ 2 ∂(Measure.pi fun _ ↦ μ)) ^ (1 / 2 : ℝ) ≤ B_two)
    {p : ℝ} (hp : 2 ≤ p) :
    (∫ x : Fin n → α,
        |((n.choose k : ℝ) ^ (-(1 / 2 : ℝ))) * ∑ e : Fin k ↪o Fin n, g (x ∘ e)| ^ p
        ∂(Measure.pi fun _ ↦ μ)) ^ (1 / p) ≤
      (2 : ℝ) ^ k * (p - 1) ^ ((k : ℝ) / 2) *
        (Real.sqrt 2 * B_two + 2 * Real.sqrt (p / ((n / k : ℕ) : ℝ)) * B_inf) := by
  classical
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  let m : ℕ := n / k
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.div_pos hkn hk)
  have hch_pos : (0 : ℝ) < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  let Pn : Measure (Fin n → α) := Measure.pi fun _ ↦ μ
  let Pk : Measure (Fin k → α) := Measure.pi fun _ ↦ μ
  have hpull : (∫ x : Fin n → α,
        |((n.choose k : ℝ) ^ (-(1 / 2 : ℝ))) * ∑ e : Fin k ↪o Fin n, g (x ∘ e)| ^ p ∂Pn) ^
          (1 / p) =
      ((n.choose k : ℝ) ^ (-(1 / 2 : ℝ))) *
        (∫ x : Fin n → α, |∑ e : Fin k ↪o Fin n, g (x ∘ e)| ^ p ∂Pn) ^ (1 / p) := by
    have hc_nn : 0 ≤ (n.choose k : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hch_pos.le _
    simp_rw [abs_mul, abs_of_nonneg hc_nn, Real.mul_rpow hc_nn (abs_nonneg _)]
    rw [integral_const_mul, Real.mul_rpow (Real.rpow_nonneg hc_nn p)
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p),
      ← Real.rpow_mul hc_nn, mul_one_div_cancel hp0.ne', Real.rpow_one]
  have hbonami_pt : ∀ x : Fin n → α,
      BooleanFunction.cubeExpect (fun ε : Fin n → Bool ↦
        |∑ e : Fin k ↪o Fin n,
          (∏ r : Fin k, CommunicationComplexity.boolSign (ε (e r))) * g (x ∘ e)| ^ p) ≤
        ((p - 1) ^ ((k : ℝ) / 2)) ^ p *
          (∑ e : Fin k ↪o Fin n, (g (x ∘ e)) ^ 2) ^ (p / 2) := fun x ↦ by
    have hb := bonami_rademacher_chaos (fun e : Fin k ↪o Fin n ↦ g (x ∘ e)) hp
    have hr := Real.rpow_le_rpow (BooleanFunction.cubeLpNorm_nonneg p _) hb hp0.le
    rw [BooleanFunction.cubeLpNorm_rpow hp0,
      Real.mul_rpow (Real.rpow_nonneg (by linarith) _) (Real.sqrt_nonneg _),
      Real.sqrt_eq_rpow, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      one_div_mul_eq_div] at hr
    exact hr
  have hrad_int : Integrable (fun x : Fin n → α ↦
      BooleanFunction.cubeExpect (fun ε : Fin n → Bool ↦
        |∑ e : Fin k ↪o Fin n,
          (∏ r : Fin k, CommunicationComplexity.boolSign (ε (e r))) * g (x ∘ e)| ^ p)) Pn := by
    simp_rw [cubeExpect_fin]
    refine (integrable_finsetSum Finset.univ fun ε _ ↦ ?_).div_const _
    refine Integrable.of_bound
      ((continuous_abs.measurable.comp <| Finset.measurable_sum _ fun e _ ↦
        measurable_const.mul
          (hg_meas.comp (measurable_pi_iff.mpr fun r ↦ measurable_pi_apply (e r)))
        ).pow_const p).aestronglyMeasurable (((n.choose k : ℝ) * B_inf) ^ p)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
    refine Real.rpow_le_rpow (abs_nonneg _) ((Finset.abs_sum_le_sum_abs _ _).trans ?_) hp0.le
    refine (Finset.sum_le_sum (g := fun _ ↦ B_inf) fun e _ ↦ ?_).trans_eq
      (by simp [Finset.sum_const])
    rw [abs_mul, Finset.abs_prod]
    simp only [CommunicationComplexity.abs_boolSign, Finset.prod_const_one, one_mul]
    exact h_inf _
  have hsq_sum_int : Integrable (fun x : Fin n → α ↦
      (∑ e : Fin k ↪o Fin n, (g (x ∘ e)) ^ 2) ^ (p / 2)) Pn :=
    Integrable.of_bound
      ((Finset.measurable_sum _ fun e _ ↦
        (hg_meas.comp (measurable_pi_iff.mpr fun r ↦ measurable_pi_apply (e r))).pow_const 2
        ).pow_const (p / 2)).aestronglyMeasurable
      (((n.choose k : ℝ) * B_inf ^ 2) ^ (p / 2)) (ae_of_all _ fun x ↦ by
        have hnn : 0 ≤ ∑ e : Fin k ↪o Fin n, (g (x ∘ e)) ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        rw [Real.norm_of_nonneg (Real.rpow_nonneg hnn _)]
        exact Real.rpow_le_rpow hnn ((Finset.sum_le_sum (g := fun _ ↦ B_inf ^ 2) fun e _ ↦ by
          rw [← sq_abs (g _)]; exact pow_le_pow_left₀ (abs_nonneg _) (h_inf _) 2).trans_eq
          (by simp [Finset.sum_const])) (by positivity))
  have hstep12 :
      ((n.choose k : ℝ) ^ (-(1 / 2 : ℝ))) *
          (∫ x : Fin n → α, |∑ e : Fin k ↪o Fin n, g (x ∘ e)| ^ p ∂Pn) ^ (1 / p) ≤
        (2 : ℝ) ^ k * (p - 1) ^ ((k : ℝ) / 2) *
          (∫ x : Fin n → α,
            (((n.choose k : ℝ)⁻¹) * ∑ e : Fin k ↪o Fin n, (g (x ∘ e)) ^ 2) ^ (p / 2) ∂Pn) ^
              (1 / p) := by
    have hsym := symmetrization_degenerate_uStat (n := n) hg_meas ⟨B_inf, h_inf⟩ hdeg hp1
    have hint_b := integral_mono hrad_int (hsq_sum_int.const_mul (((p - 1) ^ ((k : ℝ) / 2)) ^ p))
      hbonami_pt
    rw [integral_const_mul] at hint_b
    have hr_b := Real.rpow_le_rpow
      (integral_nonneg fun _ ↦ BooleanFunction.cubeExpect_nonneg fun _ ↦
        Real.rpow_nonneg (abs_nonneg _) p) hint_b (by positivity : 0 ≤ 1 / p)
    rw [Real.mul_rpow (Real.rpow_nonneg (Real.rpow_nonneg (by linarith) _) p)
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _),
      ← Real.rpow_mul (Real.rpow_nonneg (by linarith : 0 ≤ p - 1) _),
      mul_one_div_cancel hp0.ne', Real.rpow_one] at hr_b
    have hscale_sq :
        ((n.choose k : ℝ) ^ (-(1 / 2 : ℝ))) *
          (∫ x : Fin n → α, (∑ e : Fin k ↪o Fin n, (g (x ∘ e)) ^ 2) ^ (p / 2) ∂Pn) ^ (1 / p) =
        (∫ x : Fin n → α,
          (((n.choose k : ℝ)⁻¹) * ∑ e : Fin k ↪o Fin n, (g (x ∘ e)) ^ 2) ^ (p / 2) ∂Pn) ^
            (1 / p) := by
      simp_rw [Real.mul_rpow (inv_nonneg.mpr hch_pos.le)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      rw [integral_const_mul,
        Real.mul_rpow (Real.rpow_nonneg (inv_nonneg.mpr hch_pos.le) _)
          (integral_nonneg fun _ ↦ Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _),
        ← Real.rpow_mul (inv_nonneg.mpr hch_pos.le),
        show (p / 2) * (1 / p) = (1 / 2 : ℝ) by field_simp [hp0.ne'],
        Real.inv_rpow hch_pos.le, ← Real.rpow_neg hch_pos.le]
    calc ((n.choose k : ℝ) ^ (-(1 / 2 : ℝ))) *
            (∫ x : Fin n → α, |∑ e : Fin k ↪o Fin n, g (x ∘ e)| ^ p ∂Pn) ^ (1 / p)
        ≤ ((n.choose k : ℝ) ^ (-(1 / 2 : ℝ))) *
            ((2 : ℝ) ^ k * ((p - 1) ^ ((k : ℝ) / 2) *
              (∫ x : Fin n → α, (∑ e : Fin k ↪o Fin n, (g (x ∘ e)) ^ 2) ^ (p / 2) ∂Pn) ^
                (1 / p))) :=
          mul_le_mul_of_nonneg_left
            (hsym.trans (mul_le_mul_of_nonneg_left hr_b (by positivity)))
            (Real.rpow_nonneg hch_pos.le _)
      _ = (2 : ℝ) ^ k * (p - 1) ^ ((k : ℝ) / 2) *
            (((n.choose k : ℝ) ^ (-(1 / 2 : ℝ))) *
              (∫ x : Fin n → α, (∑ e : Fin k ↪o Fin n, (g (x ∘ e)) ^ 2) ^ (p / 2) ∂Pn) ^
                (1 / p)) := by ring
      _ = _ := by rw [hscale_sq]
  have hdec := uStat_sq_decoupling (μ := μ) hk hkn hg_sym hg_meas ⟨B_inf, h_inf⟩ hp
  have hmom := nonneg_sum_rpow_moment_bound (ν := Pk) (m := m)
    (Z := fun _ z ↦ (g z) ^ 2) (fun _ ↦ hg_meas.pow_const 2) (sq_nonneg B_inf)
    (fun _ _ ↦ sq_nonneg _)
    (fun _ z ↦ by rw [← sq_abs (g z)]; exact pow_le_pow_left₀ (abs_nonneg _) (h_inf z) 2) hp
  have hE_sq_le : ∫ z, (g z) ^ 2 ∂Pk ≤ B_two ^ 2 := by
    have hnn : 0 ≤ ∫ z, (g z) ^ 2 ∂Pk := integral_nonneg fun z ↦ sq_nonneg (g z)
    have hsq := pow_le_pow_left₀ (Real.rpow_nonneg hnn _) h_two 2
    rwa [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnn,
      show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one] at hsq
  have hblock_bound :
      ((m : ℝ) ^ (-(1 / 2 : ℝ))) *
          (∫ y : Fin m → (Fin k → α), (∑ r : Fin m, (g (y r)) ^ 2) ^ (p / 2)
            ∂(Measure.pi fun _ ↦ Pk)) ^ (1 / p) ≤
        Real.sqrt 2 * B_two + 2 * Real.sqrt (p / (m : ℝ)) * B_inf := by
    have h1 : Real.sqrt (2 * ∑ _ : Fin m, ∫ z, (g z) ^ 2 ∂Pk) ≤
        Real.sqrt 2 * Real.sqrt (m : ℝ) * B_two := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc Real.sqrt (2 * ((m : ℝ) * ∫ z, (g z) ^ 2 ∂Pk))
          ≤ Real.sqrt (2 * ((m : ℝ) * B_two ^ 2)) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hE_sq_le hm_pos_r.le) zero_le_two)
        _ = Real.sqrt 2 * Real.sqrt (m : ℝ) * B_two := by
            rw [Real.sqrt_mul zero_le_two, Real.sqrt_mul hm_pos_r.le, Real.sqrt_sq hB_two0,
              mul_assoc]
    have h2 : 2 * Real.sqrt (p * B_inf ^ 2) = 2 * Real.sqrt p * B_inf := by
      rw [Real.sqrt_mul hp0.le, Real.sqrt_sq hB_inf0, mul_assoc]
    have hm_inv : (m : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (m : ℝ))⁻¹ := by
      rw [Real.rpow_neg hm_pos_r.le, ← Real.sqrt_eq_rpow]
    calc ((m : ℝ) ^ (-(1 / 2 : ℝ))) *
            (∫ y : Fin m → (Fin k → α), (∑ r : Fin m, (g (y r)) ^ 2) ^ (p / 2)
              ∂(Measure.pi fun _ ↦ Pk)) ^ (1 / p)
        ≤ (Real.sqrt (m : ℝ))⁻¹ *
            (Real.sqrt 2 * Real.sqrt (m : ℝ) * B_two + 2 * Real.sqrt p * B_inf) := by
          rw [hm_inv]
          exact mul_le_mul_of_nonneg_left (hmom.trans (by rw [h2]; linarith)) (by positivity)
      _ = Real.sqrt 2 * B_two + 2 * Real.sqrt (p / (m : ℝ)) * B_inf := by
          have hsm_ne : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos_r).ne'
          rw [Real.sqrt_div hp0.le]; field_simp [hsm_ne]
  change (∫ x : Fin n → α,
      |((n.choose k : ℝ) ^ (-(1 / 2 : ℝ))) * ∑ e : Fin k ↪o Fin n, g (x ∘ e)| ^ p ∂Pn) ^ (1 / p) ≤ _
  rw [hpull]
  exact hstep12.trans (mul_le_mul_of_nonneg_left (hdec.trans hblock_bound)
    (mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _)))

/-- Explicit positive concentration constant depending only on the order parameter $\ell$, the tail
exponent $A$, and the kernel norm constant $B$. -/
noncomputable def uStatConcConst (ℓ : ℕ) (A B : ℝ) : ℝ :=
  6 * Real.exp A * B * (24 : ℝ) ^ (ℓ + 1) * (((ℓ + 1).factorial : ℕ) : ℝ) ^ 2

/-- Strict positivity of `uStatConcConst` for $B > 0$. -/
theorem uStatConcConst_pos (ℓ : ℕ) {A B : ℝ} (hB : 0 < B) : 0 < uStatConcConst ℓ A B := by
  unfold uStatConcConst
  have hf : (0 : ℝ) < ((ℓ + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  positivity

private lemma descFactorial_ge_half_pow : ∀ {k n : ℕ}, 2 * k ≤ n →
    ((n : ℝ) / 2) ^ k ≤ (n.descFactorial k : ℝ)
  | 0, _, _ => by simp
  | k + 1, n, hn => by
    rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ']
    have hih := descFactorial_ge_half_pow (k := k) (n := n) (by omega)
    have hfac : (n : ℝ) / 2 ≤ ((n - k : ℕ) : ℝ) := by
      have hc : (n : ℝ) ≤ 2 * ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * (n - k))
      linarith
    exact mul_le_mul hfac hih (by positivity) (Nat.cast_nonneg _)

private lemma choose_ge_pow_div_factorial {k n : ℕ} (hn : 2 * k ≤ n) :
    ((n : ℝ) / 2) ^ k / (k.factorial : ℝ) ≤ (n.choose k : ℝ) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k)), mul_comm,
    ← (by exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose n k :
      (n.descFactorial k : ℝ) = (k.factorial : ℝ) * (n.choose k : ℝ))]
  exact descFactorial_ge_half_pow hn

private lemma two_le_four_mul_log_two : (2 : ℝ) ≤ 4 * Real.log 2 := by
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hm := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(1 / 2 : ℝ)))
      (Real.exp_pos (1 / 2 : ℝ)).le
    rw [add_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at hm
    linarith [Real.exp_pos (1 / 2 : ℝ)]
  have hexp2 : Real.exp 2 ≤ 16 := by
    have hpow : Real.exp 2 = (Real.exp (1 / 2 : ℝ)) ^ 4 := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    rw [hpow, show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hexp_half 4
  have hlog : (2 : ℝ) ≤ Real.log 16 := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hexp2
  have h16_eq : Real.log (16 : ℝ) = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
  linarith

/-- **Tail Probability Bound for Centered $U$-Statistics from Hoeffding Kernel Bounds**:
under uniform $L^\infty$ and $L^2$ bounds on every Hoeffding projection kernel `hoeffdingKernel`,
the centered $U$-statistic exceeds the multi-scale deviation bound with probability at most
$n^{-A}$ for all $n \ge 2 + 2 \ell$. -/
theorem uStat_tail_of_hoeffding_bounds {ℓ d n : ℕ} {t A B : ℝ}
    (ht : t ∈ Set.Ioc 0 1) (hA : 0 < A) (hB : 0 < B) (hn : 2 + 2 * ℓ ≤ n)
    {μ : Measure α} [IsProbabilityMeasure μ] {h : (Fin (ℓ + 1) → α) → ℝ}
    (hh_sym : ProbabilityTheory.IsSymmetricKernel h) (hh_meas : Measurable h)
    (hbdd : ∃ M, ∀ y, |h y| ≤ M)
    (h_inf : ∀ j : Fin (ℓ + 1), ∀ x,
      |hoeffdingKernel μ h j.1 (Nat.lt_succ_iff.mp j.2) x| ≤
        B / t ^ ((d * j.1 : ℝ) / 2))
    (h_two : ∀ j : Fin (ℓ + 1),
      (∫ x, (hoeffdingKernel μ h j.1 (Nat.lt_succ_iff.mp j.2) x) ^ 2
        ∂(Measure.pi fun _ ↦ μ)) ^ (1 / 2 : ℝ) ≤
        B / t ^ ((d * j.1 : ℝ) / 4)) :
    (Measure.pi fun _ : Fin n ↦ μ).real
      {x : Fin n → α |
        uStatConcConst ℓ A B *
          ∑ j : Fin (ℓ + 1),
            ((Real.log n) ^ (((j.1 + 1 : ℕ) : ℝ) / 2) /
                (t ^ ((d * j.1 : ℝ) / 4) * (n : ℝ) ^ (((j.1 + 1 : ℕ) : ℝ) / 2)) +
              (Real.log n) ^ (((j.1 + 2 : ℕ) : ℝ) / 2) /
                (t ^ ((d * j.1 : ℝ) / 2) * (n : ℝ) ^ (((j.1 + 2 : ℕ) : ℝ) / 2))) <
        |((n.choose (ℓ + 1) : ℝ)⁻¹) * (∑ e : Fin (ℓ + 1) ↪o Fin n, h (x ∘ e)) -
          ∫ y, h y ∂(Measure.pi fun _ ↦ μ)|} ≤
      (n : ℝ) ^ (-A) := by
  classical
  let Pn : Measure (Fin n → α) := Measure.pi fun _ ↦ μ
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht0 : 0 < t := ht.1
  have hlogn_ge : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn2)
  have hlogn_pos : 0 < Real.log (n : ℝ) := (Real.log_pos (by norm_num)).trans_le hlogn_ge
  let p : ℝ := max 2 (Real.log (n : ℝ))
  have hp2 : 2 ≤ p := le_max_left _ _
  have hp0 : 0 < p := by linarith
  have hp_ge_log : Real.log (n : ℝ) ≤ p := le_max_right _ _
  have hp_le_4log : p ≤ 4 * Real.log (n : ℝ) :=
    max_le (two_le_four_mul_log_two.trans (mul_le_mul_of_nonneg_left hlogn_ge (by norm_num)))
      (by linarith)
  let T : Fin (ℓ + 1) → (Fin n → α) → ℝ := fun j x ↦
    (((ℓ + 1).choose (j.1 + 1) : ℝ) / (n.choose (j.1 + 1) : ℝ)) *
      ∑ e : Fin (j.1 + 1) ↪o Fin n,
        hoeffdingKernel μ h j.1 (Nat.lt_succ_iff.mp j.2) (x ∘ e)
  have hT_meas : ∀ j, Measurable (T j) := fun j ↦
    measurable_const.mul <| Finset.measurable_sum _ fun e _ ↦
      (measurable_hoeffdingKernel hh_meas j.1 (Nat.lt_succ_iff.mp j.2)).comp
        (measurable_pi_iff.mpr fun r ↦ measurable_pi_apply (e r))
  let rateTerm : Fin (ℓ + 1) → ℝ := fun j ↦
    (Real.log n) ^ (((j.1 + 1 : ℕ) : ℝ) / 2) /
        (t ^ ((d * j.1 : ℝ) / 4) * (n : ℝ) ^ (((j.1 + 1 : ℕ) : ℝ) / 2)) +
      (Real.log n) ^ (((j.1 + 2 : ℕ) : ℝ) / 2) /
        (t ^ ((d * j.1 : ℝ) / 2) * (n : ℝ) ^ (((j.1 + 2 : ℕ) : ℝ) / 2))
  let C₀ : ℝ := 6 * B * (24 : ℝ) ^ (ℓ + 1) * (((ℓ + 1).factorial : ℕ) : ℝ) ^ 2
  have hT_mem : ∀ j, MemLp (T j) (ENNReal.ofReal p) Pn := fun j ↦ by
    obtain ⟨Mj, hMj⟩ := exists_bound_hoeffdingKernel (μ := μ) hbdd j.1 (Nat.lt_succ_iff.mp j.2)
    refine MemLp.of_bound (hT_meas j).aestronglyMeasurable
      ((((ℓ + 1).choose (j.1 + 1) : ℝ) / (n.choose (j.1 + 1) : ℝ)) *
        ((n.choose (j.1 + 1) : ℝ) * |Mj|)) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
    refine (Finset.sum_le_sum (g := fun _ ↦ |Mj|) fun _ _ ↦
      (hMj _).trans (le_abs_self _)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, ProbabilityTheory.card_orderEmbedding_fin, nsmul_eq_mul]
  have hT_lp_bound : ∀ j : Fin (ℓ + 1),
      (∫ x, |T j x| ^ p ∂Pn) ^ (1 / p) ≤ C₀ * rateTerm j := fun j ↦ by
    let k : ℕ := j.1 + 1
    have hk1 : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le _)
    have hk_le : k ≤ ℓ + 1 := Nat.succ_le_of_lt j.2
    have h2k_le_n : 2 * k ≤ n := by omega
    have hkn : k ≤ n := by omega
    let B_inf : ℝ := B / t ^ ((d * j.1 : ℝ) / 2)
    let B_two : ℝ := B / t ^ ((d * j.1 : ℝ) / 4)
    have hdeg_mom := degenerate_uStat_moment_bound (k := k) (n := n) hk1 hkn
      (isSymmetricKernel_hoeffdingKernel hh_sym j.1 (Nat.lt_succ_iff.mp j.2))
      (measurable_hoeffdingKernel hh_meas j.1 (Nat.lt_succ_iff.mp j.2))
      (isDegenerate_hoeffdingKernel hh_meas hbdd j.1 (Nat.lt_succ_iff.mp j.2))
      (by positivity : 0 ≤ B_inf) (by positivity : 0 ≤ B_two) (h_inf j) (h_two j) hp2
    have hch_pos : (0 : ℝ) < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
    have hscale_T : (∫ x, |T j x| ^ p ∂Pn) ^ (1 / p) =
        (((ℓ + 1).choose k : ℝ) * (n.choose k : ℝ) ^ (-(1 / 2 : ℝ))) *
          (∫ x, |((n.choose k : ℝ) ^ (-(1 / 2 : ℝ))) *
            ∑ e : Fin k ↪o Fin n,
              hoeffdingKernel μ h j.1 (Nat.lt_succ_iff.mp j.2) (x ∘ e)| ^ p ∂Pn) ^ (1 / p) := by
      let c : ℝ := ((ℓ + 1).choose k : ℝ) * (n.choose k : ℝ) ^ (-(1 / 2 : ℝ))
      have hc_nn : 0 ≤ c :=
        mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hch_pos.le _)
      have hId : ∀ x : Fin n → α, |T j x| ^ p =
          c ^ p * |((n.choose k : ℝ) ^ (-(1 / 2 : ℝ))) *
            ∑ e : Fin k ↪o Fin n,
              hoeffdingKernel μ h j.1 (Nat.lt_succ_iff.mp j.2) (x ∘ e)| ^ p := fun x ↦ by
        have hT_eq : T j x = c * (((n.choose k : ℝ) ^ (-(1 / 2 : ℝ))) *
            ∑ e : Fin k ↪o Fin n,
              hoeffdingKernel μ h j.1 (Nat.lt_succ_iff.mp j.2) (x ∘ e)) := by
          dsimp only [T, c, k]
          rw [mul_assoc (((ℓ + 1).choose (j.1 + 1) : ℝ)),
            ← mul_assoc ((n.choose (j.1 + 1) : ℝ) ^ _),
            ← Real.rpow_add hch_pos, show -(1 / 2 : ℝ) + -(1 / 2) = -1 by ring,
            Real.rpow_neg_one, div_eq_mul_inv, mul_assoc]
        rw [hT_eq, abs_mul, abs_of_nonneg hc_nn, Real.mul_rpow hc_nn (abs_nonneg _)]
      simp_rw [hId]
      rw [integral_const_mul, Real.mul_rpow (Real.rpow_nonneg hc_nn p)
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p),
        ← Real.rpow_mul hc_nn, mul_one_div_cancel hp0.ne', Real.rpow_one]
    have hch_inv_sqrt : (n.choose k : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        ((k.factorial : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2)) /
          (n : ℝ) ^ ((k : ℝ) / 2) := by
      have hlow := choose_ge_pow_div_factorial h2k_le_n
      have hlow_pos : 0 < ((n : ℝ) / 2) ^ k / (k.factorial : ℝ) := by
        have : 0 < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
        positivity
      refine (Real.rpow_le_rpow_of_nonpos hlow_pos hlow
        (by norm_num : -(1 / 2 : ℝ) ≤ 0)).trans_eq ?_
      rw [Real.rpow_neg hlow_pos.le, Real.div_rpow (by positivity) (Nat.cast_nonneg _),
        inv_div, ← Real.rpow_natCast ((n : ℝ) / 2) k, Real.div_rpow hn_pos.le zero_le_two,
        Real.div_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hn_pos.le, ← Real.rpow_mul zero_le_two,
        div_div_eq_mul_div, mul_one_div]
    have hm_low : (n : ℝ) / (2 * (k : ℝ)) ≤ ((n / k : ℕ) : ℝ) := by
      have hmod : n % k < k := Nat.mod_lt n (by omega)
      have hdiv_mul : k * (n / k) + n % k = n := Nat.div_add_mod n k
      have hkn_ge : k ≤ k * (n / k) := by omega
      have hnat : n ≤ 2 * (k * (n / k)) := by omega
      have hcast : (n : ℝ) ≤ 2 * ((k : ℝ) * ((n / k : ℕ) : ℝ)) := by exact_mod_cast hnat
      exact (div_le_iff₀ (by positivity : 0 < 2 * (k : ℝ))).mpr (by linarith)
    have hpm_le : Real.sqrt (p / ((n / k : ℕ) : ℝ)) ≤
        Real.sqrt (8 * (k : ℝ)) * (Real.log (n : ℝ)) ^ (1 / 2 : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ) := by
      have hdiv_le : p / ((n / k : ℕ) : ℝ) ≤ 8 * (k : ℝ) * Real.log (n : ℝ) / (n : ℝ) := by
        calc p / ((n / k : ℕ) : ℝ)
            ≤ (4 * Real.log (n : ℝ)) / ((n : ℝ) / (2 * (k : ℝ))) :=
              (div_le_div_of_nonneg_left hp0.le (by positivity) hm_low).trans
                (div_le_div_of_nonneg_right hp_le_4log (by positivity))
          _ = 8 * (k : ℝ) * Real.log (n : ℝ) / (n : ℝ) := by field_simp; ring
      exact (Real.sqrt_le_sqrt hdiv_le).trans_eq (by
        rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
          ← Real.sqrt_eq_rpow (Real.log (n : ℝ)), ← Real.sqrt_eq_rpow (n : ℝ)])
    have hp_sub_rpow : (p - 1) ^ ((k : ℝ) / 2) ≤
        (4 : ℝ) ^ ((k : ℝ) / 2) * (Real.log (n : ℝ)) ^ ((k : ℝ) / 2) :=
      (Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)).trans_eq
        (Real.mul_rpow (by norm_num) hlogn_pos.le)
    have hch_ell : ((ℓ + 1).choose k : ℝ) ≤ (2 : ℝ) ^ (ℓ + 1) := by
      exact_mod_cast Nat.choose_le_two_pow (ℓ + 1) k
    have hf1 : (1 : ℝ) ≤ ((ℓ + 1).factorial : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos _)
    have hfac_le : (k.factorial : ℝ) ^ (1 / 2 : ℝ) ≤ ((ℓ + 1).factorial : ℝ) :=
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.factorial_le hk_le))
        (by positivity)).trans ((Real.rpow_le_rpow_of_exponent_le hf1 (by norm_num)).trans_eq
          (Real.rpow_one _))
    have h8k_le : Real.sqrt (8 * (k : ℝ)) ≤ 3 * ((ℓ + 1).factorial : ℝ) := by
      have hcast : (k : ℝ) ≤ ((ℓ + 1).factorial : ℝ) :=
        Nat.cast_le.mpr (hk_le.trans (Nat.self_le_factorial (ℓ + 1)))
      exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    have h24_pow : (2 : ℝ) ^ (ℓ + 1) * (2 : ℝ) ^ ((k : ℝ) / 2) *
        (2 : ℝ) ^ k * (4 : ℝ) ^ ((k : ℝ) / 2) ≤ (24 : ℝ) ^ (ℓ + 1) := by
      have h2k2 : (2 : ℝ) ^ ((k : ℝ) / 2) ≤ (2 : ℝ) ^ (k : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      have h4k2 : (4 : ℝ) ^ ((k : ℝ) / 2) = (2 : ℝ) ^ (k : ℝ) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two,
          mul_div_cancel₀ _ two_ne_zero]
      have h8k_eq : (2 : ℝ) ^ k * (2 : ℝ) ^ k * (2 : ℝ) ^ k = (8 : ℝ) ^ k := by
        rw [← mul_pow, ← mul_pow]; norm_num
      calc (2 : ℝ) ^ (ℓ + 1) * (2 : ℝ) ^ ((k : ℝ) / 2) * (2 : ℝ) ^ k * (4 : ℝ) ^ ((k : ℝ) / 2)
          ≤ (2 : ℝ) ^ (ℓ + 1) * (2 : ℝ) ^ (k : ℝ) * (2 : ℝ) ^ k * (2 : ℝ) ^ (k : ℝ) := by
            rw [h4k2]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h2k2 (by positivity)) (by positivity))
              (by positivity)
        _ = (2 : ℝ) ^ (ℓ + 1) * (8 : ℝ) ^ k := by
            rw [Real.rpow_natCast]
            linear_combination (2 : ℝ) ^ (ℓ + 1) * h8k_eq
        _ ≤ (2 : ℝ) ^ (ℓ + 1) * (8 : ℝ) ^ (ℓ + 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hk_le) (by positivity)
        _ = (16 : ℝ) ^ (ℓ + 1) := by rw [← mul_pow]; norm_num
        _ ≤ (24 : ℝ) ^ (ℓ + 1) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hcomb1 : (((ℓ + 1).choose k : ℝ) * (n.choose k : ℝ) ^ (-(1 / 2 : ℝ))) *
          ((2 : ℝ) ^ k * (p - 1) ^ ((k : ℝ) / 2)) ≤
        ((24 : ℝ) ^ (ℓ + 1) * ((ℓ + 1).factorial : ℝ)) *
          ((Real.log (n : ℝ)) ^ ((k : ℝ) / 2) / (n : ℝ) ^ ((k : ℝ) / 2)) := by
      have hA1 : ((ℓ + 1).choose k : ℝ) * (n.choose k : ℝ) ^ (-(1 / 2 : ℝ)) ≤
          (2 : ℝ) ^ (ℓ + 1) * (((ℓ + 1).factorial : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2) /
            (n : ℝ) ^ ((k : ℝ) / 2)) :=
        mul_le_mul hch_ell (hch_inv_sqrt.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hfac_le (by positivity)) (by positivity)))
          (Real.rpow_nonneg hch_pos.le _) (by positivity)
      have hA2 : (2 : ℝ) ^ k * (p - 1) ^ ((k : ℝ) / 2) ≤
          (2 : ℝ) ^ k * ((4 : ℝ) ^ ((k : ℝ) / 2) * (Real.log (n : ℝ)) ^ ((k : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hp_sub_rpow (by positivity)
      calc (((ℓ + 1).choose k : ℝ) * (n.choose k : ℝ) ^ (-(1 / 2 : ℝ))) *
              ((2 : ℝ) ^ k * (p - 1) ^ ((k : ℝ) / 2))
          ≤ ((2 : ℝ) ^ (ℓ + 1) * (((ℓ + 1).factorial : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2) /
              (n : ℝ) ^ ((k : ℝ) / 2))) *
              ((2 : ℝ) ^ k * ((4 : ℝ) ^ ((k : ℝ) / 2) * (Real.log (n : ℝ)) ^ ((k : ℝ) / 2))) :=
            mul_le_mul hA1 hA2 (mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _))
              (by positivity)
        _ = ((2 : ℝ) ^ (ℓ + 1) * (2 : ℝ) ^ ((k : ℝ) / 2) *
              (2 : ℝ) ^ k * (4 : ℝ) ^ ((k : ℝ) / 2)) * ((ℓ + 1).factorial : ℝ) *
              ((Real.log (n : ℝ)) ^ ((k : ℝ) / 2) / (n : ℝ) ^ ((k : ℝ) / 2)) := by ring
        _ ≤ ((24 : ℝ) ^ (ℓ + 1) * ((ℓ + 1).factorial : ℝ)) *
              ((Real.log (n : ℝ)) ^ ((k : ℝ) / 2) / (n : ℝ) ^ ((k : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h24_pow (by positivity))
              (by positivity)
    have hsqrt2_le : Real.sqrt 2 ≤ 6 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hcomb2 : Real.sqrt 2 * B_two + 2 * Real.sqrt (p / ((n / k : ℕ) : ℝ)) * B_inf ≤
        (6 * B * ((ℓ + 1).factorial : ℝ)) *
          (1 / t ^ ((d * j.1 : ℝ) / 4) +
            (Real.log (n : ℝ)) ^ (1 / 2 : ℝ) /
              (t ^ ((d * j.1 : ℝ) / 2) * (n : ℝ) ^ (1 / 2 : ℝ))) := by
      have ht1 : Real.sqrt 2 * B_two ≤
          (6 * B * ((ℓ + 1).factorial : ℝ)) * (1 / t ^ ((d * j.1 : ℝ) / 4)) := by
        dsimp only [B_two]
        rw [div_eq_mul_one_div, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      have ht2 : 2 * Real.sqrt (p / ((n / k : ℕ) : ℝ)) * B_inf ≤
          (6 * B * ((ℓ + 1).factorial : ℝ)) *
            ((Real.log (n : ℝ)) ^ (1 / 2 : ℝ) /
              (t ^ ((d * j.1 : ℝ) / 2) * (n : ℝ) ^ (1 / 2 : ℝ))) := by
        dsimp only [B_inf]
        calc 2 * Real.sqrt (p / ((n / k : ℕ) : ℝ)) * (B / t ^ ((d * j.1 : ℝ) / 2))
            ≤ 2 * (Real.sqrt (8 * (k : ℝ)) * (Real.log (n : ℝ)) ^ (1 / 2 : ℝ) /
                (n : ℝ) ^ (1 / 2 : ℝ)) * (B / t ^ ((d * j.1 : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hpm_le zero_le_two) (by positivity)
          _ ≤ 2 * (3 * ((ℓ + 1).factorial : ℝ) * (Real.log (n : ℝ)) ^ (1 / 2 : ℝ) /
                (n : ℝ) ^ (1 / 2 : ℝ)) * (B / t ^ ((d * j.1 : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_right h8k_le (by positivity)) (by positivity))
                zero_le_two) (by positivity)
          _ = (6 * B * ((ℓ + 1).factorial : ℝ)) *
                ((Real.log (n : ℝ)) ^ (1 / 2 : ℝ) /
                  (t ^ ((d * j.1 : ℝ) / 2) * (n : ℝ) ^ (1 / 2 : ℝ))) := by ring
      linarith
    have hexp_add_log : (Real.log (n : ℝ)) ^ ((k : ℝ) / 2) * (Real.log (n : ℝ)) ^ (1 / 2 : ℝ) =
        (Real.log (n : ℝ)) ^ (((j.1 + 2 : ℕ) : ℝ) / 2) := by
      rw [← Real.rpow_add hlogn_pos]; congr 1; dsimp [k]; push_cast; ring
    have hexp_add_n : (n : ℝ) ^ ((k : ℝ) / 2) * (n : ℝ) ^ (1 / 2 : ℝ) =
        (n : ℝ) ^ (((j.1 + 2 : ℕ) : ℝ) / 2) := by
      rw [← Real.rpow_add hn_pos]; congr 1; dsimp [k]; push_cast; ring
    have hcomb1_nn : 0 ≤ (((ℓ + 1).choose k : ℝ) * (n.choose k : ℝ) ^ (-(1 / 2 : ℝ))) *
        ((2 : ℝ) ^ k * (p - 1) ^ ((k : ℝ) / 2)) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hch_pos.le _))
        (mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _))
    rw [hscale_T]
    calc (((ℓ + 1).choose k : ℝ) * (n.choose k : ℝ) ^ (-(1 / 2 : ℝ))) *
            (∫ x, |((n.choose k : ℝ) ^ (-(1 / 2 : ℝ))) *
              ∑ e : Fin k ↪o Fin n,
                hoeffdingKernel μ h j.1 (Nat.lt_succ_iff.mp j.2) (x ∘ e)| ^ p ∂Pn) ^ (1 / p)
        ≤ (((ℓ + 1).choose k : ℝ) * (n.choose k : ℝ) ^ (-(1 / 2 : ℝ))) *
            ((2 : ℝ) ^ k * (p - 1) ^ ((k : ℝ) / 2) *
              (Real.sqrt 2 * B_two + 2 * Real.sqrt (p / ((n / k : ℕ) : ℝ)) * B_inf)) :=
          mul_le_mul_of_nonneg_left hdeg_mom (by positivity)
      _ = ((((ℓ + 1).choose k : ℝ) * (n.choose k : ℝ) ^ (-(1 / 2 : ℝ))) *
            ((2 : ℝ) ^ k * (p - 1) ^ ((k : ℝ) / 2))) *
            (Real.sqrt 2 * B_two + 2 * Real.sqrt (p / ((n / k : ℕ) : ℝ)) * B_inf) := by ring
      _ ≤ (((24 : ℝ) ^ (ℓ + 1) * ((ℓ + 1).factorial : ℝ)) *
              ((Real.log (n : ℝ)) ^ ((k : ℝ) / 2) / (n : ℝ) ^ ((k : ℝ) / 2))) *
            ((6 * B * ((ℓ + 1).factorial : ℝ)) *
              (1 / t ^ ((d * j.1 : ℝ) / 4) +
                (Real.log (n : ℝ)) ^ (1 / 2 : ℝ) /
                  (t ^ ((d * j.1 : ℝ) / 2) * (n : ℝ) ^ (1 / 2 : ℝ)))) :=
          mul_le_mul hcomb1 hcomb2 (by positivity)
            (mul_nonneg (mul_nonneg (by positivity) (by positivity)) (by positivity))
      _ = C₀ * rateTerm j := by
          dsimp only [C₀, rateTerm, k]
          have hnum := hexp_add_log; dsimp only [k] at hnum
          have hden := hexp_add_n; dsimp only [k] at hden
          have h1 : (((24 : ℝ) ^ (ℓ + 1) * ((ℓ + 1).factorial : ℝ)) *
                ((Real.log (n : ℝ)) ^ (((j.1 + 1 : ℕ) : ℝ) / 2) /
                  (n : ℝ) ^ (((j.1 + 1 : ℕ) : ℝ) / 2))) *
              ((6 * B * ((ℓ + 1).factorial : ℝ)) * (1 / t ^ ((d * j.1 : ℝ) / 4))) =
              (6 * B * (24 : ℝ) ^ (ℓ + 1) * ((ℓ + 1).factorial : ℝ) ^ 2) *
                ((Real.log (n : ℝ)) ^ (((j.1 + 1 : ℕ) : ℝ) / 2) /
                  (t ^ ((d * j.1 : ℝ) / 4) * (n : ℝ) ^ (((j.1 + 1 : ℕ) : ℝ) / 2))) := by ring
          have h2 : (((24 : ℝ) ^ (ℓ + 1) * ((ℓ + 1).factorial : ℝ)) *
                ((Real.log (n : ℝ)) ^ (((j.1 + 1 : ℕ) : ℝ) / 2) /
                  (n : ℝ) ^ (((j.1 + 1 : ℕ) : ℝ) / 2))) *
              ((6 * B * ((ℓ + 1).factorial : ℝ)) *
                ((Real.log (n : ℝ)) ^ (1 / 2 : ℝ) /
                  (t ^ ((d * j.1 : ℝ) / 2) * (n : ℝ) ^ (1 / 2 : ℝ)))) =
              (6 * B * (24 : ℝ) ^ (ℓ + 1) * ((ℓ + 1).factorial : ℝ) ^ 2) *
                ((Real.log (n : ℝ)) ^ (((j.1 + 2 : ℕ) : ℝ) / 2) /
                  (t ^ ((d * j.1 : ℝ) / 2) * (n : ℝ) ^ (((j.1 + 2 : ℕ) : ℝ) / 2))) := by
            rw [← hnum, ← hden]; ring
          linear_combination h1 + h2
  let D_fn : (Fin n → α) → ℝ := fun x ↦
    ((n.choose (ℓ + 1) : ℝ)⁻¹) * (∑ e : Fin (ℓ + 1) ↪o Fin n, h (x ∘ e)) -
      ∫ y, h y ∂(Measure.pi fun _ ↦ μ)
  have hD_eq : D_fn = ∑ j : Fin (ℓ + 1), T j := funext fun x ↦ by
    rw [Finset.sum_apply]
    exact hoeffding_decomposition (by omega) hh_sym x
  have hD_meas : Measurable D_fn := by
    have hD_fun : D_fn = fun x ↦ ∑ j : Fin (ℓ + 1), T j x :=
      funext fun x ↦ hoeffding_decomposition (by omega) hh_sym x
    rw [hD_fun]; exact Finset.measurable_sum _ fun j _ ↦ hT_meas j
  have hD_mem : MemLp D_fn (ENNReal.ofReal p) Pn := by
    have hD_fun : D_fn = fun x ↦ ∑ j : Fin (ℓ + 1), T j x :=
      funext fun x ↦ hoeffding_decomposition (by omega) hh_sym x
    rw [hD_fun]; exact memLp_finsetSum Finset.univ fun j _ ↦ hT_mem j
  have hp1_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hD_lp : (∫ x, |D_fn x| ^ p ∂Pn) ^ (1 / p) ≤ C₀ * ∑ j : Fin (ℓ + 1), rateTerm j := by
    have htri : eLpNorm D_fn (ENNReal.ofReal p) Pn ≤
        ∑ j : Fin (ℓ + 1), eLpNorm (T j) (ENNReal.ofReal p) Pn := by
      rw [hD_eq]; exact eLpNorm_sum_le hp1_enn
    have hfin_sum : (∑ j : Fin (ℓ + 1), eLpNorm (T j) (ENNReal.ofReal p) Pn) ≠ ⊤ :=
      (ENNReal.sum_lt_top.mpr fun j _ ↦ (hT_mem j).eLpNorm_lt_top).ne
    have htr := ENNReal.toReal_mono hfin_sum htri
    rw [ENNReal.toReal_sum fun j _ ↦ (hT_mem j).eLpNorm_lt_top.ne] at htr
    have hnorm_eq : ∀ (g0 : (Fin n → α) → ℝ), Measurable g0 →
        (eLpNorm g0 (ENNReal.ofReal p) Pn).toReal = (∫ x, |g0 x| ^ p ∂Pn) ^ (1 / p) := by
      intro g0 hg0
      have heq_n : eLpNorm g0 (ENNReal.ofReal p) Pn =
          eLpNorm (fun x ↦ |g0 x|) (ENNReal.ofReal p) Pn :=
        eLpNorm_congr_norm_ae hg0.aestronglyMeasurable
          (continuous_abs.measurable.comp hg0).aestronglyMeasurable
          (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs])
      rw [heq_n, lpNorm_rpow_eq_toReal hp0 (fun _ ↦ abs_nonneg _)
        (continuous_abs.measurable.comp hg0)]
    rw [hnorm_eq D_fn hD_meas] at htr
    calc (∫ x, |D_fn x| ^ p ∂Pn) ^ (1 / p)
        ≤ ∑ j : Fin (ℓ + 1), (eLpNorm (T j) (ENNReal.ofReal p) Pn).toReal := htr
      _ = ∑ j : Fin (ℓ + 1), (∫ x, |T j x| ^ p ∂Pn) ^ (1 / p) :=
          Finset.sum_congr rfl fun j _ ↦ hnorm_eq (T j) (hT_meas j)
      _ ≤ ∑ j : Fin (ℓ + 1), C₀ * rateTerm j := Finset.sum_le_sum fun j _ ↦ hT_lp_bound j
      _ = C₀ * ∑ j : Fin (ℓ + 1), rateTerm j := (Finset.mul_sum _ _ _).symm
  let u : ℝ := uStatConcConst ℓ A B * ∑ j : Fin (ℓ + 1), rateTerm j
  have hu_eq : u = Real.exp A * (C₀ * ∑ j : Fin (ℓ + 1), rateTerm j) := by
    dsimp only [u, uStatConcConst, C₀]; ring
  have hrate_pos : 0 < ∑ j : Fin (ℓ + 1), rateTerm j :=
    Finset.sum_pos (fun j _ ↦ by dsimp only [rateTerm]; positivity) Finset.univ_nonempty
  have hC₀_pos : 0 < C₀ := by
    dsimp only [C₀]
    have hf : (0 : ℝ) < ((ℓ + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    positivity
  have hu_pos : 0 < u := mul_pos (uStatConcConst_pos ℓ hB) hrate_pos
  have hD_int_p : Integrable (fun x ↦ |D_fn x| ^ p) Pn := by
    have hnorm := hD_mem.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hp0)
      ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp0.le] at hnorm
    exact hnorm.congr (ae_of_all _ fun x ↦ by simp)
  have hmarkov : Pn.real {x | u < |D_fn x|} ≤ (∫ x, |D_fn x| ^ p ∂Pn) / u ^ p := by
    have hsub : {x | u < |D_fn x|} ⊆ {x | u ^ p ≤ |D_fn x| ^ p} := fun x hx ↦
      Real.rpow_le_rpow hu_pos.le (le_of_lt hx) hp0.le
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hu_pos p), mul_comm]
    exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (by positivity)).trans <|
      mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
        hD_int_p (u ^ p)
  have hEp_le : ∫ x, |D_fn x| ^ p ∂Pn ≤ (C₀ * ∑ j : Fin (ℓ + 1), rateTerm j) ^ p := by
    have hnn : 0 ≤ ∫ x : Fin n → α, |D_fn x| ^ p ∂Pn :=
      integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg (D_fn x)) p
    have hr := Real.rpow_le_rpow (Real.rpow_nonneg hnn _) hD_lp hp0.le
    rwa [← Real.rpow_mul hnn, one_div_mul_cancel hp0.ne', Real.rpow_one] at hr
  have hratio_le : (C₀ * ∑ j : Fin (ℓ + 1), rateTerm j) ^ p / u ^ p ≤ (n : ℝ) ^ (-A) := by
    have hR_pos : 0 < (C₀ * ∑ j : Fin (ℓ + 1), rateTerm j) ^ p :=
      Real.rpow_pos_of_pos (mul_pos hC₀_pos hrate_pos) p
    have hsimp_div : (C₀ * ∑ j : Fin (ℓ + 1), rateTerm j) ^ p / u ^ p =
        ((Real.exp A) ^ p)⁻¹ := by
      rw [hu_eq, Real.mul_rpow (Real.exp_pos A).le (mul_pos hC₀_pos hrate_pos).le,
        mul_comm ((Real.exp A) ^ p), div_mul_eq_div_div, div_self hR_pos.ne', one_div]
    rw [hsimp_div, ← Real.exp_mul, ← Real.exp_neg, Real.rpow_def_of_pos hn_pos,
      mul_comm (Real.log (n : ℝ)) (-A), neg_mul]
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hp_ge_log hA.le))
  exact hmarkov.trans ((div_le_div_of_nonneg_right hEp_le (Real.rpow_nonneg hu_pos.le p)).trans
    hratio_le)

/-- **High-Probability Concentration for Centered $U$-Statistics from Hoeffding Kernel Bounds**:
under uniform $L^\infty$ and $L^2$ bounds on every Hoeffding projection kernel `hoeffdingKernel`,
with probability at least $1 - n^{-A}$ under $\mu^{\otimes n}$ ($n \ge 2 + 2 \ell$), the centered
empirical $U$-statistic satisfies the multi-scale deviation inequality. -/
theorem uStat_concentration_of_hoeffding_bounds {ℓ d n : ℕ} {t A B : ℝ}
    (ht : t ∈ Set.Ioc 0 1) (hA : 0 < A) (hB : 0 < B) (hn : 2 + 2 * ℓ ≤ n)
    {μ : Measure α} [IsProbabilityMeasure μ] {h : (Fin (ℓ + 1) → α) → ℝ}
    (hh_sym : ProbabilityTheory.IsSymmetricKernel h) (hh_meas : Measurable h)
    (hbdd : ∃ M, ∀ y, |h y| ≤ M)
    (h_inf : ∀ j : Fin (ℓ + 1), ∀ x,
      |hoeffdingKernel μ h j.1 (Nat.lt_succ_iff.mp j.2) x| ≤
        B / t ^ ((d * j.1 : ℝ) / 2))
    (h_two : ∀ j : Fin (ℓ + 1),
      (∫ x, (hoeffdingKernel μ h j.1 (Nat.lt_succ_iff.mp j.2) x) ^ 2
        ∂(Measure.pi fun _ ↦ μ)) ^ (1 / 2 : ℝ) ≤
        B / t ^ ((d * j.1 : ℝ) / 4)) :
    1 - (n : ℝ) ^ (-A) ≤
      (Measure.pi fun _ : Fin n ↦ μ).real
        {x : Fin n → α |
          |((n.choose (ℓ + 1) : ℝ)⁻¹) * (∑ e : Fin (ℓ + 1) ↪o Fin n, h (x ∘ e)) -
            ∫ y, h y ∂(Measure.pi fun _ ↦ μ)| ≤
          uStatConcConst ℓ A B *
            ∑ j : Fin (ℓ + 1),
              ((Real.log n) ^ (((j.1 + 1 : ℕ) : ℝ) / 2) /
                  (t ^ ((d * j.1 : ℝ) / 4) * (n : ℝ) ^ (((j.1 + 1 : ℕ) : ℝ) / 2)) +
                (Real.log n) ^ (((j.1 + 2 : ℕ) : ℝ) / 2) /
                  (t ^ ((d * j.1 : ℝ) / 2) * (n : ℝ) ^ (((j.1 + 2 : ℕ) : ℝ) / 2)))} := by
  let Pn : Measure (Fin n → α) := Measure.pi fun _ ↦ μ
  let u : ℝ := uStatConcConst ℓ A B *
    ∑ j : Fin (ℓ + 1),
      ((Real.log n) ^ (((j.1 + 1 : ℕ) : ℝ) / 2) /
          (t ^ ((d * j.1 : ℝ) / 4) * (n : ℝ) ^ (((j.1 + 1 : ℕ) : ℝ) / 2)) +
        (Real.log n) ^ (((j.1 + 2 : ℕ) : ℝ) / 2) /
          (t ^ ((d * j.1 : ℝ) / 2) * (n : ℝ) ^ (((j.1 + 2 : ℕ) : ℝ) / 2)))
  let D_fn : (Fin n → α) → ℝ := fun x ↦
    ((n.choose (ℓ + 1) : ℝ)⁻¹) * (∑ e : Fin (ℓ + 1) ↪o Fin n, h (x ∘ e)) -
      ∫ y, h y ∂(Measure.pi fun _ ↦ μ)
  have hD_meas : Measurable (fun x ↦ |D_fn x|) :=
    continuous_abs.measurable.comp <|
      (measurable_const.mul (Finset.measurable_sum _ fun e _ ↦
        hh_meas.comp (measurable_pi_iff.mpr fun r ↦ measurable_pi_apply (e r)))).sub
        measurable_const
  have hgood_meas : MeasurableSet {x : Fin n → α | |D_fn x| ≤ u} :=
    measurableSet_le hD_meas measurable_const
  have hcompl : ({x : Fin n → α | |D_fn x| ≤ u})ᶜ = {x : Fin n → α | u < |D_fn x|} := by
    ext x; simp [not_le]
  have hprob := probReal_compl_eq_one_sub (μ := Pn) hgood_meas
  rw [hcompl] at hprob
  have htail := uStat_tail_of_hoeffding_bounds ht hA hB hn hh_sym hh_meas hbdd h_inf h_two
  change Pn.real {x | u < |D_fn x|} ≤ (n : ℝ) ^ (-A) at htail
  change 1 - (n : ℝ) ^ (-A) ≤ Pn.real {x | |D_fn x| ≤ u}
  linarith

end Concentration

end Papers.arxiv_2504_03427
