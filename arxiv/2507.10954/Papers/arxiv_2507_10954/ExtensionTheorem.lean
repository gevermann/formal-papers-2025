module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen-Hang Yang, "Extension of a complete
   monotonicity theorem with applications", arXiv:2507.10954, https://arxiv.org/abs/2507.10954v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_10954.Majorization
public import Papers.arxiv_2507_10954.TwoVarBase
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Probability.Moments.MGFAnalytic
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Extension of the Complete Monotonicity Theorem

This module formalizes Section 3 (and Section 1 Theorems `\label{T0}`, and Remark
`\label{R-T1}`) of Zhen-Hang Yang, *Extension of a complete monotonicity theorem with applications*
(`arXiv:2507.10954v1`):

1. **Scaled Laplace moments**: `scaledMoment` (`Φ_p(x) = F_p(x) / Γ(p - θ + 1)`),
   `scaledMoment_def`, `mathcalD_eq_mul_prod_sub_prod`, `isCompletelyMonotoneOnIoi_scaledMoment`,
   and `scaledMoment_pos`.
2. **Main extension theorem**: complete monotonicity and strict positivity/negativity
   of `x ↦ ±mathcalD_{p,q}(x; λ_n^{[θ]})` on `(0, ∞)` for `n ≥ 2` and real `n`-tuples `p ≺ q`
   under log-concavity (`theorem1_logConcave`), strict log-concavity
   (`theorem1_strictLogConcave_pos`), log-convexity (`theorem1_logConvex`), and strict
   log-convexity (`theorem1_strictLogConvex_neg`) of `t ↦ t ^ θ * f t`.
3. **Integer-tuple theorem**: `neg_one_pow_iteratedDeriv_laplaceMoment`
   (`(-1)^m F_0^{(m)}(x) = F_m(x)`), `theorem0_logConcave`, and `theorem0_logConvex`.
4. **Unconditional `λ = 1` case and asymptotic limit**: `remark_T1_one_cm`,
   `remark_T1_one_neg`, and `tendsto_lambdaTheta_atBot` (`λ_n^{[θ]} → 1` as `θ → -∞`).

## Main declarations

* `Papers.arxiv_2507_10954.scaledMoment`, `Papers.arxiv_2507_10954.scaledMoment_def`,
  `Papers.arxiv_2507_10954.mathcalD_eq_mul_prod_sub_prod`,
  `Papers.arxiv_2507_10954.isCompletelyMonotoneOnIoi_scaledMoment`,
  `Papers.arxiv_2507_10954.scaledMoment_pos`
* `Papers.arxiv_2507_10954.theorem1_logConcave`,
  `Papers.arxiv_2507_10954.theorem1_strictLogConcave_pos`,
  `Papers.arxiv_2507_10954.theorem1_logConvex`,
  `Papers.arxiv_2507_10954.theorem1_strictLogConvex_neg`
* `Papers.arxiv_2507_10954.neg_one_pow_iteratedDeriv_laplaceMoment`,
  `Papers.arxiv_2507_10954.theorem0_logConcave`,
  `Papers.arxiv_2507_10954.theorem0_logConvex`
* `Papers.arxiv_2507_10954.remark_T1_one_cm`,
  `Papers.arxiv_2507_10954.remark_T1_one_neg`,
  `Papers.arxiv_2507_10954.tendsto_lambdaTheta_atBot`,
  `Papers.arxiv_2507_10954.exists_theorem1_strictLogConcave_witness`

## Source correspondence

Read against `An_extension_of_the_complete_monotonicity_theorem.tex`
(`arXiv:2507.10954v1`):

* Section 3, `Φ_p(x)` and `Δ_{p,q}(x)` (lines 417–430): `scaledMoment`, `scaledMoment_def`,
  `mathcalD_eq_mul_prod_sub_prod`, `isCompletelyMonotoneOnIoi_scaledMoment`, `scaledMoment_pos`.
* Section 1 `\label{T1}` & Section 3 proof (lines 220–242, 405–580): `theorem1_logConcave`,
  `theorem1_strictLogConcave_pos`, `theorem1_logConvex`, `theorem1_strictLogConvex_neg`.
* Section 1 `\label{T0}` & Eq. `(\ref{Fn})` (lines 150–183):
  `neg_one_pow_iteratedDeriv_laplaceMoment`, `theorem0_logConcave`, `theorem0_logConvex`.
* Section 1 Remark `\label{R-T1}` (lines 244–264): `remark_T1_one_cm`, `remark_T1_one_neg`,
  `tendsto_lambdaTheta_atBot`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_10954

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

/-! ### Section 1: Scaled Laplace moments -/

/-- The Gamma-normalized Laplace moment `Φ_p(x) = F_p(x) / Γ(p - θ + 1)`. -/
noncomputable def scaledMoment (f : ℝ → ℝ) (theta p x : ℝ) : ℝ :=
  laplaceMoment f p x / Real.Gamma (p - theta + 1)

/-- Unfolding lemma for `scaledMoment`. -/
theorem scaledMoment_def (f : ℝ → ℝ) (theta p x : ℝ) :
    scaledMoment f theta p x = laplaceMoment f p x / Real.Gamma (p - theta + 1) := rfl

/-- Clearing the Gamma denominators expresses `mathcalD f p q (lambdaTheta p q theta) x` as
`(∏ j, Γ(p j - theta + 1)) * (∏ j, Φ_{p j}(x) - ∏ j, Φ_{q j}(x))`. -/
theorem mathcalD_eq_mul_prod_sub_prod (f : ℝ → ℝ) {n : ℕ} (p q : Fin n → ℝ) (theta x : ℝ)
    (hp : ∀ j, theta < 1 + p j) :
    mathcalD f p q (lambdaTheta p q theta) x =
      (∏ j, Real.Gamma (p j - theta + 1)) *
        ((∏ j, scaledMoment f theta (p j) x) - (∏ j, scaledMoment f theta (q j) x)) := by
  rw [mathcalD_def, mul_sub]
  congr 1
  · simp only [scaledMoment_def, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    exact (mul_div_cancel₀ _ (Real.Gamma_pos_of_pos (by linarith [hp j])).ne').symm
  · simp only [scaledMoment_def, lambdaTheta_def, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    ring

private lemma aeStronglyMeasurable_of_integrableOn_rpow_mul_exp {f : ℝ → ℝ} {p : ℝ}
    (hint : MeasureTheory.IntegrableOn
      (fun t ↦ t ^ p * f t * Real.exp (-(1 * t))) (Set.Ioi 0)) :
    MeasureTheory.AEStronglyMeasurable f (MeasureTheory.volume.restrict (Set.Ioi 0)) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (-p) * Real.exp t) (Set.Ioi 0) :=
    (ContinuousOn.rpow_const continuousOn_id fun t (ht : 0 < t) ↦ Or.inl ht.ne').mul
      Real.continuous_exp.continuousOn
  have hmul : MeasureTheory.AEStronglyMeasurable
      (fun t : ℝ ↦ (t ^ p * f t * Real.exp (-(1 * t))) * (t ^ (-p) * Real.exp t))
      (MeasureTheory.volume.restrict (Set.Ioi 0)) :=
    hint.aestronglyMeasurable.mul (hcont.aestronglyMeasurable measurableSet_Ioi)
  refine hmul.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have htp : t ^ p * t ^ (-p) = 1 := by
    rw [← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero]
  have hexp : Real.exp (-(1 * t)) * Real.exp t = 1 := by
    rw [← Real.exp_add, show -(1 * t) + t = 0 by ring, Real.exp_zero]
  calc (t ^ p * f t * Real.exp (-(1 * t))) * (t ^ (-p) * Real.exp t)
      = f t * (t ^ p * t ^ (-p)) * (Real.exp (-(1 * t)) * Real.exp t) := by ring
    _ = f t := by rw [htp, hexp, mul_one, mul_one]

/-- Complete monotonicity of `scaledMoment f theta p` on `(0, ∞)` when `f ≥ 0` on `(0, ∞)` and
`theta < 1 + p`. -/
theorem isCompletelyMonotoneOnIoi_scaledMoment {f : ℝ → ℝ} {theta p : ℝ}
    (hf : ∀ t > 0, 0 ≤ f t)
    (htheta : theta < 1 + p)
    (hint : ∀ x > 0,
      MeasureTheory.IntegrableOn (fun t ↦ t ^ p * f t * Real.exp (-(x * t))) (Set.Ioi 0)) :
    TauCeti.IsCompletelyMonotoneOnIoi (scaledMoment f theta p) := by
  have hm := aeStronglyMeasurable_of_integrableOn_rpow_mul_exp (hint 1 zero_lt_one)
  have hcm := isCompletelyMonotoneOnIoi_laplaceMoment hm hf hint
  have hinv_nonneg : 0 ≤ (Real.Gamma (p - theta + 1))⁻¹ :=
    inv_nonneg.mpr (Real.Gamma_pos_of_pos (by linarith)).le
  refine (hcm.smul hinv_nonneg).congr fun x _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, scaledMoment_def, div_eq_inv_mul]

/-- Strict positivity of `scaledMoment f theta p x` for `x > 0` when `f > 0` on `(0, ∞)` and
`theta < 1 + p`. -/
theorem scaledMoment_pos {f : ℝ → ℝ} {theta p x : ℝ}
    (hf : ∀ t > 0, 0 < f t) (htheta : theta < 1 + p) (hx : 0 < x)
    (hint : MeasureTheory.IntegrableOn (fun t ↦ t ^ p * f t * Real.exp (-(x * t))) (Set.Ioi 0)) :
    0 < scaledMoment f theta p x := by
  rw [scaledMoment_def]
  exact div_pos (laplaceMoment_pos hf hx hint) (Real.Gamma_pos_of_pos (by linarith))

/-! ### Section 2: Inductive complete monotonicity and positivity engines -/

private lemma isCompletelyMonotoneOnIoi_prod_diff_inductive
    {I : Set ℝ} (hI : Convex ℝ I) (Φ : ℝ → ℝ → ℝ) (s : ℝ)
    (hΦ : ∀ r ∈ I, TauCeti.IsCompletelyMonotoneOnIoi (Φ r))
    (hbase : ∀ {p q : Fin 2 → ℝ}, (∀ j, p j ∈ I) → (∀ j, q j ∈ I) →
      AntitoneMajorized p q →
      TauCeti.IsCompletelyMonotoneOnIoi
        (fun x ↦ s * ((∏ j, Φ (p j) x) - (∏ j, Φ (q j) x))))
    {n : ℕ} (hn : 2 ≤ n) {p q : Fin n → ℝ}
    (hpI : ∀ j, p j ∈ I) (hqI : ∀ j, q j ∈ I) (hpq : AntitoneMajorized p q) :
    TauCeti.IsCompletelyMonotoneOnIoi
      (fun x ↦ s * ((∏ j, Φ (p j) x) - (∏ j, Φ (q j) x))) := by
  refine lemma2_crit hI TauCeti.IsCompletelyMonotoneOnIoi
    (· * ·) (· + ·) (· * ·)
    (fun _ _ hf hg ↦ hf.mul hg) (fun _ _ hf hg ↦ hf.add hg) (fun _ _ hf hg ↦ hf.mul hg)
    (fun {m} p q x ↦ s * ((∏ j : Fin m, Φ (p j) x) - (∏ j : Fin m, Φ (q j) x)))
    hbase ?_ hn hpI hqI hpq
  intro m _ p q hpI' hqI' _ k hk_ge hk_le
  have hstarR_I : ∀ j : Fin m, starRight p q k j ∈ I :=
    starRight_mem_of_convex hI hqI' k hk_ge hk_le
  refine ⟨fun x ↦ ∏ j ∈ Finset.univ.erase k, Φ (starRight p q k j) x, fun x ↦ Φ (p 0) x,
    TauCeti.IsCompletelyMonotoneOnIoi.prod fun j _ ↦ hΦ _ (hstarR_I j),
    hΦ (p 0) (hpI' 0), ?_⟩
  ext x
  rw [prod_sub_prod_decomp (fun r ↦ Φ r x) p q k]
  simp only [Pi.add_apply, Pi.mul_apply]
  ring

private lemma pos_prod_diff_inductive
    {I : Set ℝ} (hI : Convex ℝ I) (Φ : ℝ → ℝ → ℝ) (s : ℝ)
    (hΦ_pos : ∀ r ∈ I, ∀ x > 0, 0 < Φ r x)
    (hnonneg : ∀ {n : ℕ}, 2 ≤ n → ∀ {p q : Fin n → ℝ},
      (∀ j, p j ∈ I) → (∀ j, q j ∈ I) → AntitoneMajorized p q →
      ∀ x > 0, 0 ≤ s * ((∏ j, Φ (p j) x) - (∏ j, Φ (q j) x)))
    (hbase : ∀ {p q : Fin 2 → ℝ}, (∀ j, p j ∈ I) → (∀ j, q j ∈ I) →
      StrictAntitoneMajorized p q →
      ∀ x > 0, 0 < s * ((∏ j, Φ (p j) x) - (∏ j, Φ (q j) x)))
    {n : ℕ} (hn : 2 ≤ n) {p q : Fin n → ℝ}
    (hpI : ∀ j, p j ∈ I) (hqI : ∀ j, q j ∈ I) (hpq : StrictAntitoneMajorized p q)
    {x : ℝ} (hx : 0 < x) :
    0 < s * ((∏ j, Φ (p j) x) - (∏ j, Φ (q j) x)) := by
  induction n, hn using Nat.le_induction with
  | base => exact hbase hpI hqI hpq x hx
  | succ m hm ih =>
    obtain ⟨k, hk_ge, hk_le, hstar, hprime⟩ := exists_lemma1_step hm hpq.1
    have hstarL_I : ∀ j : Fin m, starLeft p j ∈ I := fun j ↦ hpI j.succ
    have hstarR_I : ∀ j : Fin m, starRight p q k j ∈ I :=
      starRight_mem_of_convex hI hqI k hk_ge hk_le
    have hprimeL_I : ∀ j : Fin 2, primeLeft p q k j ∈ I :=
      primeLeft_mem_of_convex hI hpI hqI k hk_ge hk_le
    have hprimeR_I : ∀ j : Fin 2, primeRight q k j ∈ I := fun j ↦ by
      fin_cases j <;> simp [hqI k.castSucc, hqI k.succ]
    have hdecomp :
        s * ((∏ j : Fin (m + 1), Φ (p j) x) - (∏ j : Fin (m + 1), Φ (q j) x)) =
          Φ (p 0) x * (s * ((∏ j : Fin m, Φ (starLeft p j) x) -
            (∏ j : Fin m, Φ (starRight p q k j) x))) +
          (∏ j ∈ Finset.univ.erase k, Φ (starRight p q k j) x) *
            (s * ((∏ j : Fin 2, Φ (primeLeft p q k j) x) -
              (∏ j : Fin 2, Φ (primeRight q k j) x))) := by
      rw [prod_sub_prod_decomp (fun r ↦ Φ r x) p q k]
      ring
    rw [hdecomp]
    have hA_pos : 0 < Φ (p 0) x := hΦ_pos (p 0) (hpI 0) x hx
    have hB_pos : 0 < ∏ j ∈ Finset.univ.erase k, Φ (starRight p q k j) x :=
      Finset.prod_pos fun j _ ↦ hΦ_pos _ (hstarR_I j) x hx
    have hstar_nn :
        0 ≤ s * ((∏ j : Fin m, Φ (starLeft p j) x) -
          (∏ j : Fin m, Φ (starRight p q k j) x)) :=
      hnonneg hm hstarL_I hstarR_I hstar x hx
    have hprime_nn :
        0 ≤ s * ((∏ j : Fin 2, Φ (primeLeft p q k j) x) -
          (∏ j : Fin 2, Φ (primeRight q k j) x)) :=
      hnonneg le_rfl hprimeL_I hprimeR_I hprime x hx
    rcases strict_of_ne_of_lemma1 hpq.1.1 hpq.1.2.1 k hk_ge hk_le hpq.2 with
      hne_star | hne_prime
    · exact add_pos_of_pos_of_nonneg
        (mul_pos hA_pos (ih hstarL_I hstarR_I ⟨hstar, hne_star⟩))
        (mul_nonneg hB_pos.le hprime_nn)
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg hA_pos.le hstar_nn)
        (mul_pos hB_pos (hbase hprimeL_I hprimeR_I ⟨hprime, hne_prime⟩ x hx))

private lemma theta_mem_Ioi_of_antitoneMajorized {n : ℕ} (hn : 0 < n) {p q : Fin n → ℝ}
    (hpq : AntitoneMajorized p q) {theta : ℝ}
    (htheta : theta < 1 + min (p ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)
      (q ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)) :
    (∀ j, theta - 1 < p j) ∧ (∀ j, theta - 1 < q j) := by
  set last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  have hlast_le : ∀ j : Fin n, j ≤ last := fun j ↦ Fin.le_def.mpr (by simp [last]; omega)
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · have hp_le : p last ≤ p j := hpq.1 (hlast_le j)
    linarith [min_le_left (p last) (q last)]
  · have hq_le : q last ≤ q j := hpq.2.1 (hlast_le j)
    linarith [min_le_right (p last) (q last)]

private lemma theorem1_scaled_cm {f : ℝ → ℝ}
    (hf_pos : ∀ t > 0, 0 < f t)
    {I : Set ℝ} (hI : Convex ℝ I)
    (hint : ∀ p ∈ I, ∀ x > 0,
      MeasureTheory.IntegrableOn (fun t ↦ t ^ p * f t * Real.exp (-(x * t))) (Set.Ioi 0))
    {n : ℕ} (hn : 2 ≤ n) {p q : Fin n → ℝ}
    (hpI : ∀ j, p j ∈ I) (hqI : ∀ j, q j ∈ I) (hpq : AntitoneMajorized p q)
    {theta s : ℝ}
    (htheta : theta < 1 + min (p ⟨n - 1, by omega⟩) (q ⟨n - 1, by omega⟩))
    (hbase : ∀ {p' q' : Fin 2 → ℝ},
      q' 0 ≥ p' 0 ∧ p' 0 ≥ p' 1 ∧ p' 1 ≥ q' 1 ∧ p' 0 + p' 1 = q' 0 + q' 1 →
      (∀ j : Fin 2, ∀ x > 0,
        MeasureTheory.IntegrableOn
          (fun t ↦ t ^ p' j * f t * Real.exp (-(x * t))) (Set.Ioi 0)) →
      (∀ j : Fin 2, ∀ x > 0,
        MeasureTheory.IntegrableOn
          (fun t ↦ t ^ q' j * f t * Real.exp (-(x * t))) (Set.Ioi 0)) →
      theta < 1 + q' 1 →
      TauCeti.IsCompletelyMonotoneOnIoi
        (fun x ↦ s * mathcalD f p' q' (lambdaTheta p' q' theta) x)) :
    TauCeti.IsCompletelyMonotoneOnIoi
      (fun x ↦ s * mathcalD f p q (lambdaTheta p q theta) x) := by
  have hn_pos : 0 < n := by omega
  obtain ⟨hp_gt, hq_gt⟩ := theta_mem_Ioi_of_antitoneMajorized hn_pos hpq htheta
  let J : Set ℝ := I ∩ Set.Ioi (theta - 1)
  have hJ : Convex ℝ J := hI.inter (convex_Ioi (theta - 1))
  have hpJ : ∀ j, p j ∈ J := fun j ↦ ⟨hpI j, hp_gt j⟩
  have hqJ : ∀ j, q j ∈ J := fun j ↦ ⟨hqI j, hq_gt j⟩
  have hΦ_cm : ∀ r ∈ J, TauCeti.IsCompletelyMonotoneOnIoi (scaledMoment f theta r) :=
    fun r hr ↦ isCompletelyMonotoneOnIoi_scaledMoment (fun t ht ↦ (hf_pos t ht).le)
      (by linarith [Set.mem_Ioi.mp hr.2]) (hint r hr.1)
  have hbase_J : ∀ {p' q' : Fin 2 → ℝ}, (∀ j, p' j ∈ J) → (∀ j, q' j ∈ J) →
      AntitoneMajorized p' q' →
      TauCeti.IsCompletelyMonotoneOnIoi
        (fun x ↦ s * ((∏ j, scaledMoment f theta (p' j) x) -
          (∏ j, scaledMoment f theta (q' j) x))) := by
    intro p' q' hp'J hq'J hp'q'
    have hp'_lt : ∀ j : Fin 2, theta < 1 + p' j := fun j ↦ by
      linarith [Set.mem_Ioi.mp (hp'J j).2]
    have hq'1_lt : theta < 1 + q' 1 := by linarith [Set.mem_Ioi.mp (hq'J 1).2]
    have hcm2 := hbase (antitoneMajorized_fin2_iff.mp hp'q')
      (fun j ↦ hint (p' j) (hp'J j).1) (fun j ↦ hint (q' j) (hq'J j).1) hq'1_lt
    have hc_inv : 0 ≤ (∏ j : Fin 2, Real.Gamma (p' j - theta + 1))⁻¹ :=
      inv_nonneg.mpr (Finset.prod_pos fun j _ ↦
        Real.Gamma_pos_of_pos (by linarith [hp'_lt j])).le
    refine (hcm2.smul hc_inv).congr fun x _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, mathcalD_eq_mul_prod_sub_prod f p' q' theta x hp'_lt]
    have hc_ne : (∏ j : Fin 2, Real.Gamma (p' j - theta + 1)) ≠ 0 :=
      (Finset.prod_pos fun j _ ↦ Real.Gamma_pos_of_pos (by linarith [hp'_lt j])).ne'
    field_simp
  have hdelta_cm := isCompletelyMonotoneOnIoi_prod_diff_inductive
    hJ (scaledMoment f theta) s hΦ_cm hbase_J hn hpJ hqJ hpq
  have hp_lt : ∀ j, theta < 1 + p j := fun j ↦ by linarith [hp_gt j]
  have hc_nonneg : 0 ≤ ∏ j : Fin n, Real.Gamma (p j - theta + 1) :=
    (Finset.prod_pos fun j _ ↦ Real.Gamma_pos_of_pos (by linarith [hp_lt j])).le
  refine (hdelta_cm.smul hc_nonneg).congr fun x _ ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, mathcalD_eq_mul_prod_sub_prod f p q theta x hp_lt]
  ring

private lemma theorem1_scaled_pos {f : ℝ → ℝ}
    (hf_pos : ∀ t > 0, 0 < f t)
    {I : Set ℝ} (hI : Convex ℝ I)
    (hint : ∀ p ∈ I, ∀ x > 0,
      MeasureTheory.IntegrableOn (fun t ↦ t ^ p * f t * Real.exp (-(x * t))) (Set.Ioi 0))
    {n : ℕ} (hn : 2 ≤ n) {p q : Fin n → ℝ}
    (hpI : ∀ j, p j ∈ I) (hqI : ∀ j, q j ∈ I) (hpq : StrictAntitoneMajorized p q)
    {theta s : ℝ}
    (htheta : theta < 1 + min (p ⟨n - 1, by omega⟩) (q ⟨n - 1, by omega⟩))
    (hnonneg : ∀ {m : ℕ} (hm : 2 ≤ m) {p' q' : Fin m → ℝ},
      (∀ j, p' j ∈ I) → (∀ j, q' j ∈ I) → AntitoneMajorized p' q' →
      theta < 1 + min (p' ⟨m - 1, by omega⟩) (q' ⟨m - 1, by omega⟩) →
      ∀ x > 0, 0 ≤ s * mathcalD f p' q' (lambdaTheta p' q' theta) x)
    (hbase : ∀ {p' q' : Fin 2 → ℝ},
      q' 0 ≥ p' 0 ∧ p' 0 ≥ p' 1 ∧ p' 1 ≥ q' 1 ∧ p' 0 + p' 1 = q' 0 + q' 1 →
      p' ≠ q' →
      (∀ j : Fin 2, ∀ x > 0,
        MeasureTheory.IntegrableOn
          (fun t ↦ t ^ p' j * f t * Real.exp (-(x * t))) (Set.Ioi 0)) →
      (∀ j : Fin 2, ∀ x > 0,
        MeasureTheory.IntegrableOn
          (fun t ↦ t ^ q' j * f t * Real.exp (-(x * t))) (Set.Ioi 0)) →
      theta < 1 + q' 1 →
      ∀ {x : ℝ}, 0 < x → 0 < s * mathcalD f p' q' (lambdaTheta p' q' theta) x)
    {x : ℝ} (hx : 0 < x) :
    0 < s * mathcalD f p q (lambdaTheta p q theta) x := by
  have hn_pos : 0 < n := by omega
  obtain ⟨hp_gt, hq_gt⟩ := theta_mem_Ioi_of_antitoneMajorized hn_pos hpq.1 htheta
  let J : Set ℝ := I ∩ Set.Ioi (theta - 1)
  have hJ : Convex ℝ J := hI.inter (convex_Ioi (theta - 1))
  have hpJ : ∀ j, p j ∈ J := fun j ↦ ⟨hpI j, hp_gt j⟩
  have hqJ : ∀ j, q j ∈ J := fun j ↦ ⟨hqI j, hq_gt j⟩
  have hΦ_pos : ∀ r ∈ J, ∀ y > 0, 0 < scaledMoment f theta r y :=
    fun r hr y hy ↦ scaledMoment_pos hf_pos (by linarith [Set.mem_Ioi.mp hr.2]) hy
      (hint r hr.1 y hy)
  have hnn_J : ∀ {m : ℕ} (hm : 2 ≤ m) {p' q' : Fin m → ℝ},
      (∀ j, p' j ∈ J) → (∀ j, q' j ∈ J) → AntitoneMajorized p' q' →
      ∀ y > 0, 0 ≤ s * ((∏ j, scaledMoment f theta (p' j) y) -
        (∏ j, scaledMoment f theta (q' j) y)) := by
    intro m hm p' q' hp'J hq'J hp'q' y hy
    have hp'_lt : ∀ j : Fin m, theta < 1 + p' j := fun j ↦ by
      linarith [Set.mem_Ioi.mp (hp'J j).2]
    have htheta' : theta < 1 + min (p' ⟨m - 1, by omega⟩) (q' ⟨m - 1, by omega⟩) := by
      have h1 := Set.mem_Ioi.mp (hp'J ⟨m - 1, by omega⟩).2
      have h2 := Set.mem_Ioi.mp (hq'J ⟨m - 1, by omega⟩).2
      exact lt_add_of_sub_left_lt (lt_min h1 h2)
    have hD_nn := hnonneg hm (fun j ↦ (hp'J j).1) (fun j ↦ (hq'J j).1) hp'q' htheta' y hy
    rw [mathcalD_eq_mul_prod_sub_prod f p' q' theta y hp'_lt] at hD_nn
    have hc_pos : 0 < ∏ j : Fin m, Real.Gamma (p' j - theta + 1) :=
      Finset.prod_pos fun j _ ↦ Real.Gamma_pos_of_pos (by linarith [hp'_lt j])
    have hmul_nn :
        0 ≤ (∏ j : Fin m, Real.Gamma (p' j - theta + 1)) *
          (s * ((∏ j, scaledMoment f theta (p' j) y) -
            (∏ j, scaledMoment f theta (q' j) y))) := by
      linarith
    exact nonneg_of_mul_nonneg_right hmul_nn hc_pos
  have hbase_J : ∀ {p' q' : Fin 2 → ℝ}, (∀ j, p' j ∈ J) → (∀ j, q' j ∈ J) →
      StrictAntitoneMajorized p' q' →
      ∀ y > 0, 0 < s * ((∏ j, scaledMoment f theta (p' j) y) -
        (∏ j, scaledMoment f theta (q' j) y)) := by
    intro p' q' hp'J hq'J hp'q' y hy
    have hp'_lt : ∀ j : Fin 2, theta < 1 + p' j := fun j ↦ by
      linarith [Set.mem_Ioi.mp (hp'J j).2]
    have hq'1_lt : theta < 1 + q' 1 := by linarith [Set.mem_Ioi.mp (hq'J 1).2]
    have hD_pos := hbase (antitoneMajorized_fin2_iff.mp hp'q'.1) hp'q'.2
      (fun j ↦ hint (p' j) (hp'J j).1) (fun j ↦ hint (q' j) (hq'J j).1) hq'1_lt hy
    rw [mathcalD_eq_mul_prod_sub_prod f p' q' theta y hp'_lt] at hD_pos
    have hc_pos : 0 < ∏ j : Fin 2, Real.Gamma (p' j - theta + 1) :=
      Finset.prod_pos fun j _ ↦ Real.Gamma_pos_of_pos (by linarith [hp'_lt j])
    have hmul_pos :
        0 < (∏ j : Fin 2, Real.Gamma (p' j - theta + 1)) *
          (s * ((∏ j, scaledMoment f theta (p' j) y) -
            (∏ j, scaledMoment f theta (q' j) y))) := by
      linarith
    exact pos_of_mul_pos_right hmul_pos hc_pos.le
  have hdelta_pos := pos_prod_diff_inductive
    hJ (scaledMoment f theta) s hΦ_pos hnn_J hbase_J hn hpJ hqJ hpq hx
  have hp_lt : ∀ j, theta < 1 + p j := fun j ↦ by linarith [hp_gt j]
  have hc_pos : 0 < ∏ j : Fin n, Real.Gamma (p j - theta + 1) :=
    Finset.prod_pos fun j _ ↦ Real.Gamma_pos_of_pos (by linarith [hp_lt j])
  rw [mathcalD_eq_mul_prod_sub_prod f p q theta x hp_lt]
  have hmul :
      s * ((∏ j : Fin n, Real.Gamma (p j - theta + 1)) *
        ((∏ j, scaledMoment f theta (p j) x) - (∏ j, scaledMoment f theta (q j) x))) =
      (∏ j : Fin n, Real.Gamma (p j - theta + 1)) *
        (s * ((∏ j, scaledMoment f theta (p j) x) - (∏ j, scaledMoment f theta (q j) x))) := by
    ring
  rw [hmul]
  exact mul_pos hc_pos hdelta_pos

/-! ### Section 3: Extension of the Complete Monotonicity Theorem -/

/-- **Extension of the Complete Monotonicity Theorem (log-concave case)**:
for `n ≥ 2`, `p, q : Fin n → ℝ` in a convex interval `I` with `AntitoneMajorized p q`, and
`theta < 1 + min (p (n - 1)) (q (n - 1))` such that `t ↦ t ^ theta * f t` is log-concave on
`(0, ∞)`, `x ↦ mathcalD f p q (lambdaTheta p q theta) x` is completely monotone on `(0, ∞)`. -/
theorem theorem1_logConcave {f : ℝ → ℝ}
    (hf_pos : ∀ t > 0, 0 < f t)
    {I : Set ℝ} (hI : Convex ℝ I)
    (hint : ∀ p ∈ I, ∀ x > 0,
      MeasureTheory.IntegrableOn (fun t ↦ t ^ p * f t * Real.exp (-(x * t))) (Set.Ioi 0))
    {n : ℕ} (hn : 2 ≤ n) {p q : Fin n → ℝ}
    (hpI : ∀ j, p j ∈ I) (hqI : ∀ j, q j ∈ I) (hpq : AntitoneMajorized p q)
    {theta : ℝ}
    (htheta : theta < 1 + min (p ⟨n - 1, by omega⟩) (q ⟨n - 1, by omega⟩))
    (hlog : Convex.LogConcaveOn (Set.Ioi 0) (fun t ↦ t ^ theta * f t)) :
    TauCeti.IsCompletelyMonotoneOnIoi (mathcalD f p q (lambdaTheta p q theta)) := by
  have hf_meas :
      MeasureTheory.AEStronglyMeasurable f (MeasureTheory.volume.restrict (Set.Ioi 0)) :=
    aeStronglyMeasurable_of_integrableOn_rpow_mul_exp
      (hint (p ⟨0, by omega⟩) (hpI ⟨0, by omega⟩) 1 zero_lt_one)
  have hcm := theorem1_scaled_cm hf_pos hI hint hn hpI hqI hpq htheta (s := 1)
    fun hpq2 hp2 hq2 hth2 ↦ by
      simpa using base_case_logConcave hf_meas hpq2 hp2 hq2 hth2 hlog
  simpa using hcm

/-- **Extension of the Complete Monotonicity Theorem (strict log-concave case)**:
when `StrictAntitoneMajorized p q` and `t ↦ t ^ theta * f t` is strictly log-concave on
`(0, ∞)`, `x ↦ mathcalD f p q (lambdaTheta p q theta) x` is completely monotone and strictly
positive on `(0, ∞)`. -/
theorem theorem1_strictLogConcave_pos {f : ℝ → ℝ}
    (hf_pos : ∀ t > 0, 0 < f t)
    {I : Set ℝ} (hI : Convex ℝ I)
    (hint : ∀ p ∈ I, ∀ x > 0,
      MeasureTheory.IntegrableOn (fun t ↦ t ^ p * f t * Real.exp (-(x * t))) (Set.Ioi 0))
    {n : ℕ} (hn : 2 ≤ n) {p q : Fin n → ℝ}
    (hpI : ∀ j, p j ∈ I) (hqI : ∀ j, q j ∈ I) (hpq : StrictAntitoneMajorized p q)
    {theta : ℝ}
    (htheta : theta < 1 + min (p ⟨n - 1, by omega⟩) (q ⟨n - 1, by omega⟩))
    (hlog : StrictLogConcaveOnIoi (fun t ↦ t ^ theta * f t)) :
    TauCeti.IsCompletelyMonotoneOnIoi (mathcalD f p q (lambdaTheta p q theta)) ∧
      ∀ x > 0, 0 < mathcalD f p q (lambdaTheta p q theta) x := by
  have hf_meas :
      MeasureTheory.AEStronglyMeasurable f (MeasureTheory.volume.restrict (Set.Ioi 0)) :=
    aeStronglyMeasurable_of_integrableOn_rpow_mul_exp
      (hint (p ⟨0, by omega⟩) (hpI ⟨0, by omega⟩) 1 zero_lt_one)
  refine ⟨theorem1_logConcave hf_pos hI hint hn hpI hqI hpq.1 htheta
    hlog.logConcaveOn, fun x hx ↦ ?_⟩
  have hpos := theorem1_scaled_pos hf_pos hI hint hn hpI hqI hpq htheta (s := 1)
    (fun {m} hm {p' q'} hp'I hq'I hp'q' hth' y hy ↦ by
      simpa using (theorem1_logConcave hf_pos hI hint hm hp'I hq'I hp'q' hth'
        hlog.logConcaveOn).nonneg hy)
    (fun {p' q'} hpq2 hne2 hp2 hq2 hth2 {y} hy ↦ by
      simpa using base_case_strictLogConcave_pos hf_meas hpq2 hne2 hp2 hq2 hth2 hlog hy)
    hx
  simpa using hpos

/-- **Extension of the Complete Monotonicity Theorem (log-convex case)**:
for `n ≥ 2`, `p, q : Fin n → ℝ` in a convex interval `I` with `AntitoneMajorized p q`, and
`theta < 1 + min (p (n - 1)) (q (n - 1))` such that `t ↦ t ^ theta * f t` is log-convex on
`(0, ∞)`, `x ↦ -mathcalD f p q (lambdaTheta p q theta) x` is completely monotone on `(0, ∞)`. -/
theorem theorem1_logConvex {f : ℝ → ℝ}
    (hf_pos : ∀ t > 0, 0 < f t)
    {I : Set ℝ} (hI : Convex ℝ I)
    (hint : ∀ p ∈ I, ∀ x > 0,
      MeasureTheory.IntegrableOn (fun t ↦ t ^ p * f t * Real.exp (-(x * t))) (Set.Ioi 0))
    {n : ℕ} (hn : 2 ≤ n) {p q : Fin n → ℝ}
    (hpI : ∀ j, p j ∈ I) (hqI : ∀ j, q j ∈ I) (hpq : AntitoneMajorized p q)
    {theta : ℝ}
    (htheta : theta < 1 + min (p ⟨n - 1, by omega⟩) (q ⟨n - 1, by omega⟩))
    (hlog : Convex.LogConvexOn (Set.Ioi 0) (fun t ↦ t ^ theta * f t)) :
    TauCeti.IsCompletelyMonotoneOnIoi (fun x ↦ -mathcalD f p q (lambdaTheta p q theta) x) := by
  have hf_meas :
      MeasureTheory.AEStronglyMeasurable f (MeasureTheory.volume.restrict (Set.Ioi 0)) :=
    aeStronglyMeasurable_of_integrableOn_rpow_mul_exp
      (hint (p ⟨0, by omega⟩) (hpI ⟨0, by omega⟩) 1 zero_lt_one)
  have hcm := theorem1_scaled_cm hf_pos hI hint hn hpI hqI hpq htheta (s := -1)
    fun hpq2 hp2 hq2 hth2 ↦ by
      simpa using base_case_logConvex hf_meas hf_pos hpq2 hp2 hq2 hth2 hlog
  simpa using hcm

/-- **Extension of the Complete Monotonicity Theorem (strict log-convex case)**:
when `StrictAntitoneMajorized p q` and `t ↦ t ^ theta * f t` is strictly log-convex on `(0, ∞)`,
`x ↦ -mathcalD f p q (lambdaTheta p q theta) x` is completely monotone and
`mathcalD f p q (lambdaTheta p q theta) x < 0` on `(0, ∞)`. -/
theorem theorem1_strictLogConvex_neg {f : ℝ → ℝ}
    (hf_pos : ∀ t > 0, 0 < f t)
    {I : Set ℝ} (hI : Convex ℝ I)
    (hint : ∀ p ∈ I, ∀ x > 0,
      MeasureTheory.IntegrableOn (fun t ↦ t ^ p * f t * Real.exp (-(x * t))) (Set.Ioi 0))
    {n : ℕ} (hn : 2 ≤ n) {p q : Fin n → ℝ}
    (hpI : ∀ j, p j ∈ I) (hqI : ∀ j, q j ∈ I) (hpq : StrictAntitoneMajorized p q)
    {theta : ℝ}
    (htheta : theta < 1 + min (p ⟨n - 1, by omega⟩) (q ⟨n - 1, by omega⟩))
    (hlog : StrictLogConvexOnIoi (fun t ↦ t ^ theta * f t)) :
    TauCeti.IsCompletelyMonotoneOnIoi (fun x ↦ -mathcalD f p q (lambdaTheta p q theta) x) ∧
      ∀ x > 0, mathcalD f p q (lambdaTheta p q theta) x < 0 := by
  have hf_meas :
      MeasureTheory.AEStronglyMeasurable f (MeasureTheory.volume.restrict (Set.Ioi 0)) :=
    aeStronglyMeasurable_of_integrableOn_rpow_mul_exp
      (hint (p ⟨0, by omega⟩) (hpI ⟨0, by omega⟩) 1 zero_lt_one)
  refine ⟨theorem1_logConvex hf_pos hI hint hn hpI hqI hpq.1 htheta
    hlog.logConvexOn, fun x hx ↦ ?_⟩
  have hpos := theorem1_scaled_pos hf_pos hI hint hn hpI hqI hpq htheta (s := -1)
    (fun {m} hm {p' q'} hp'I hq'I hp'q' hth' y hy ↦ by
      simpa using (theorem1_logConvex hf_pos hI hint hm hp'I hq'I hp'q' hth'
        hlog.logConvexOn).nonneg hy)
    (fun {p' q'} hpq2 hne2 hp2 hq2 hth2 {y} hy ↦ by
      simpa using base_case_strictLogConvex_neg hf_meas hf_pos hpq2 hne2 hp2 hq2 hth2 hlog hy)
    hx
  simpa using hpos

/-! ### Section 4: Integer-tuple specialization and iterated derivatives -/

/-- Differentiation under the Laplace integral on `(0, ∞)`: for `m : ℕ` and `x > 0`,
`(-1) ^ m * iteratedDeriv m (laplaceMoment f 0) x = laplaceMoment f m x`. -/
theorem neg_one_pow_iteratedDeriv_laplaceMoment {f : ℝ → ℝ}
    (hf_nonneg : ∀ t > 0, 0 ≤ f t)
    (hint : ∀ x > 0,
      MeasureTheory.IntegrableOn (fun t ↦ f t * Real.exp (-(x * t))) (Set.Ioi 0))
    (m : ℕ) {x : ℝ} (hx : 0 < x) :
    (-1 : ℝ) ^ m * iteratedDeriv m (laplaceMoment f 0) x = laplaceMoment f m x := by
  have hf_meas :
      MeasureTheory.AEStronglyMeasurable f (MeasureTheory.volume.restrict (Set.Ioi 0)) :=
    aeStronglyMeasurable_of_integrableOn_rpow_mul_exp (p := 0) (by simpa using hint 1 zero_lt_one)
  let ν : Measure ℝ := (MeasureTheory.volume.restrict (Set.Ioi 0)).withDensity
    (fun t ↦ ((Real.toNNReal (f t) : ℝ≥0) : ℝ≥0∞))
  let μ : Measure ℝ≥0 := ν.map Real.toNNReal
  have hmeas_nn : AEMeasurable (fun t ↦ Real.toNNReal (f t))
      (MeasureTheory.volume.restrict (Set.Ioi 0)) := hf_meas.aemeasurable.real_toNNReal
  have hμ_int : ∀ y > 0, Integrable (fun p : ℝ≥0 ↦ Real.exp (-(y * (p : ℝ)))) μ := by
    intro y hy
    rw [integrable_map_measure (by fun_prop : Continuous fun p : ℝ≥0 ↦
        Real.exp (-(y * (p : ℝ)))).aestronglyMeasurable
      continuous_real_toNNReal.measurable.aemeasurable]
    change Integrable (fun t ↦ Real.exp (-(y * (Real.toNNReal t : ℝ)))) ν
    rw [integrable_withDensity_iff_integrable_coe_smul₀ hmeas_nn]
    exact (hint y hy).congr_fun (fun t (ht : 0 < t) ↦ by
      simp only [smul_eq_mul, Real.coe_toNNReal t ht.le,
        Real.coe_toNNReal (f t) (hf_nonneg t ht), mul_comm (f t)]) measurableSet_Ioi
  have hx_mem : x ∈ interior (integrableExpSet (fun p : ℝ≥0 ↦ -(p : ℝ)) μ) :=
    interior_mono (show Set.Ioi (0 : ℝ) ⊆ integrableExpSet (fun p : ℝ≥0 ↦ -(p : ℝ)) μ from
      fun y hy ↦ by simpa [integrableExpSet, mul_neg] using hμ_int y hy)
      (by rwa [interior_Ioi])
  have heq_mgf : ∀ y > 0, laplaceMoment f 0 y = mgf (fun p : ℝ≥0 ↦ -(p : ℝ)) μ y := by
    intro y hy
    simp only [laplaceMoment_def, mgf, mul_neg]
    rw [integral_map continuous_real_toNNReal.measurable.aemeasurable
      (by fun_prop : Continuous fun p : ℝ≥0 ↦ Real.exp (-(y * (p : ℝ)))).aestronglyMeasurable]
    change (∫ t in Set.Ioi 0, t ^ (0 : ℝ) * f t * Real.exp (-(y * t))) =
      ∫ t, Real.exp (-(y * (Real.toNNReal t : ℝ))) ∂ν
    rw [integral_withDensity_eq_integral_smul₀ hmeas_nn]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [NNReal.smul_def, Real.coe_toNNReal t ht.le, Real.coe_toNNReal (f t) (hf_nonneg t ht),
      smul_eq_mul, Real.rpow_zero, one_mul]
  have hev : laplaceMoment f 0 =ᶠ[𝓝 x] mgf (fun p : ℝ≥0 ↦ -(p : ℝ)) μ :=
    Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx) fun y hy ↦ heq_mgf y hy
  rw [hev.iteratedDeriv_eq, iteratedDeriv_mgf hx_mem m]
  simp only [mul_neg]
  have hmeas_g : AEStronglyMeasurable
      (fun p : ℝ≥0 ↦ (-(p : ℝ)) ^ m * Real.exp (-(x * (p : ℝ)))) μ := by fun_prop
  rw [integral_map continuous_real_toNNReal.measurable.aemeasurable hmeas_g]
  change (-1 : ℝ) ^ m * ∫ t, (-(Real.toNNReal t : ℝ)) ^ m *
      Real.exp (-(x * (Real.toNNReal t : ℝ))) ∂ν = laplaceMoment f m x
  rw [integral_withDensity_eq_integral_smul₀ hmeas_nn, ← integral_const_mul, laplaceMoment_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  rw [NNReal.smul_def, Real.coe_toNNReal t ht.le, Real.coe_toNNReal (f t) (hf_nonneg t ht),
    smul_eq_mul, Real.rpow_natCast]
  have hpow : (-1 : ℝ) ^ m * (-t) ^ m = t ^ m := by
    rw [← mul_pow, neg_one_mul, neg_neg]
  calc (-1 : ℝ) ^ m * (f t * ((-t) ^ m * Real.exp (-(x * t))))
      = ((-1 : ℝ) ^ m * (-t) ^ m) * f t * Real.exp (-(x * t)) := by ring
    _ = t ^ m * f t * Real.exp (-(x * t)) := by rw [hpow]

private lemma integrableOn_Ioi_rpow_of_nat {f : ℝ → ℝ}
    (hf_pos : ∀ t > 0, 0 < f t)
    (hint : ∀ k : ℕ, ∀ x > 0,
      MeasureTheory.IntegrableOn (fun t ↦ t ^ (k : ℝ) * f t * Real.exp (-(x * t))) (Set.Ioi 0))
    {r : ℝ} (hr : r ∈ Set.Ici (0 : ℝ)) {x : ℝ} (hx : 0 < x) :
    MeasureTheory.IntegrableOn (fun t ↦ t ^ r * f t * Real.exp (-(x * t))) (Set.Ioi 0) := by
  have hf_meas :
      MeasureTheory.AEStronglyMeasurable f (MeasureTheory.volume.restrict (Set.Ioi 0)) :=
    aeStronglyMeasurable_of_integrableOn_rpow_mul_exp (hint 0 1 zero_lt_one)
  have hr0 : 0 ≤ r := Set.mem_Ici.mp hr
  set k : ℕ := Nat.ceil r
  have hdom : MeasureTheory.IntegrableOn
      (fun t ↦ t ^ ((0 : ℕ) : ℝ) * f t * Real.exp (-(x * t)) +
        t ^ (k : ℝ) * f t * Real.exp (-(x * t))) (Set.Ioi 0) :=
    (hint 0 x hx).add (hint k x hx)
  refine hdom.mono'
    (((by fun_prop : Measurable fun t : ℝ ↦ t ^ r).aestronglyMeasurable.mul hf_meas).mul
      (by fun_prop : Measurable fun t : ℝ ↦ Real.exp (-(x * t))).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have hf_nn : 0 ≤ f t := (hf_pos t ht).le
  have hexp_nn : 0 ≤ Real.exp (-(x * t)) := (Real.exp_pos _).le
  have htr_nn : 0 ≤ t ^ r := Real.rpow_nonneg ht.le r
  have h0_nn : 0 ≤ t ^ ((0 : ℕ) : ℝ) * f t * Real.exp (-(x * t)) := by positivity
  have hk_nn : 0 ≤ t ^ (k : ℝ) * f t * Real.exp (-(x * t)) := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg htr_nn hf_nn) hexp_nn)]
  rcases le_or_gt t 1 with ht1 | ht1
  · have hrpow : t ^ r ≤ t ^ ((0 : ℕ) : ℝ) := by
      rw [Nat.cast_zero, Real.rpow_zero]
      exact Real.rpow_le_one ht.le ht1 hr0
    linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrpow hf_nn) hexp_nn]
  · have hrpow : t ^ r ≤ t ^ (k : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le ht1.le (Nat.le_ceil r)
    linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrpow hf_nn) hexp_nn]

/-- **Integer-tuple Complete Monotonicity Theorem (log-concave case)**:
for `n ≥ 2` and `p, q : Fin n → ℕ` with `p ≺ q`, if `theta < 1 + min (p (n - 1)) (q (n - 1))`
and `t ↦ t ^ theta * f t` is log-concave on `(0, ∞)`, then
`x ↦ mathcalD f p q (lambdaTheta p q theta) x` is completely monotone on `(0, ∞)`. -/
theorem theorem0_logConcave {f : ℝ → ℝ}
    (hf_pos : ∀ t > 0, 0 < f t)
    (hint : ∀ k : ℕ, ∀ x > 0,
      MeasureTheory.IntegrableOn
        (fun t ↦ t ^ (k : ℝ) * f t * Real.exp (-(x * t))) (Set.Ioi 0))
    {n : ℕ} (hn : 2 ≤ n) {p q : Fin n → ℕ}
    (hpq : AntitoneMajorized (fun j ↦ (p j : ℝ)) (fun j ↦ (q j : ℝ)))
    {theta : ℝ}
    (htheta :
      theta < 1 + min ((p ⟨n - 1, by omega⟩ : ℕ) : ℝ) ((q ⟨n - 1, by omega⟩ : ℕ) : ℝ))
    (hlog : Convex.LogConcaveOn (Set.Ioi 0) (fun t ↦ t ^ theta * f t)) :
    TauCeti.IsCompletelyMonotoneOnIoi
      (mathcalD f (fun j ↦ (p j : ℝ)) (fun j ↦ (q j : ℝ))
        (lambdaTheta (fun j ↦ (p j : ℝ)) (fun j ↦ (q j : ℝ)) theta)) :=
  theorem1_logConcave hf_pos (convex_Ici 0)
    (fun _ hr _ hx ↦ integrableOn_Ioi_rpow_of_nat hf_pos hint hr hx)
    hn (fun j ↦ Nat.cast_nonneg (p j)) (fun j ↦ Nat.cast_nonneg (q j)) hpq htheta hlog

/-- **Integer-tuple Complete Monotonicity Theorem (log-convex case)**:
for `n ≥ 2` and `p, q : Fin n → ℕ` with `p ≺ q`, if `theta < 1 + min (p (n - 1)) (q (n - 1))`
and `t ↦ t ^ theta * f t` is log-convex on `(0, ∞)`, then
`x ↦ -mathcalD f p q (lambdaTheta p q theta) x` is completely monotone on `(0, ∞)`. -/
theorem theorem0_logConvex {f : ℝ → ℝ}
    (hf_pos : ∀ t > 0, 0 < f t)
    (hint : ∀ k : ℕ, ∀ x > 0,
      MeasureTheory.IntegrableOn
        (fun t ↦ t ^ (k : ℝ) * f t * Real.exp (-(x * t))) (Set.Ioi 0))
    {n : ℕ} (hn : 2 ≤ n) {p q : Fin n → ℕ}
    (hpq : AntitoneMajorized (fun j ↦ (p j : ℝ)) (fun j ↦ (q j : ℝ)))
    {theta : ℝ}
    (htheta :
      theta < 1 + min ((p ⟨n - 1, by omega⟩ : ℕ) : ℝ) ((q ⟨n - 1, by omega⟩ : ℕ) : ℝ))
    (hlog : Convex.LogConvexOn (Set.Ioi 0) (fun t ↦ t ^ theta * f t)) :
    TauCeti.IsCompletelyMonotoneOnIoi
      (fun x ↦ -mathcalD f (fun j ↦ (p j : ℝ)) (fun j ↦ (q j : ℝ))
        (lambdaTheta (fun j ↦ (p j : ℝ)) (fun j ↦ (q j : ℝ)) theta) x) :=
  theorem1_logConvex hf_pos (convex_Ici 0)
    (fun _ hr _ hx ↦ integrableOn_Ioi_rpow_of_nat hf_pos hint hr hx)
    hn (fun j ↦ Nat.cast_nonneg (p j)) (fun j ↦ Nat.cast_nonneg (q j)) hpq htheta hlog

/-! ### Section 5: Unconditional `λ = 1` case and `θ → -∞` limit -/

/-- **Unconditional `λ = 1` complete monotonicity**:
for any `n ≥ 2` and `p, q : Fin n → ℝ` in a convex interval `I` with `AntitoneMajorized p q`,
`x ↦ -mathcalD f p q 1 x` is completely monotone on `(0, ∞)` without any log-convexity or
`theta` assumption on `f`. -/
theorem remark_T1_one_cm {f : ℝ → ℝ}
    (hf_pos : ∀ t > 0, 0 < f t)
    {I : Set ℝ} (hI : Convex ℝ I)
    (hint : ∀ p ∈ I, ∀ x > 0,
      MeasureTheory.IntegrableOn (fun t ↦ t ^ p * f t * Real.exp (-(x * t))) (Set.Ioi 0))
    {n : ℕ} (hn : 2 ≤ n) {p q : Fin n → ℝ}
    (hpI : ∀ j, p j ∈ I) (hqI : ∀ j, q j ∈ I) (hpq : AntitoneMajorized p q) :
    TauCeti.IsCompletelyMonotoneOnIoi (fun x ↦ -mathcalD f p q 1 x) := by
  have hf_meas :
      MeasureTheory.AEStronglyMeasurable f (MeasureTheory.volume.restrict (Set.Ioi 0)) :=
    aeStronglyMeasurable_of_integrableOn_rpow_mul_exp
      (hint (p ⟨0, by omega⟩) (hpI ⟨0, by omega⟩) 1 zero_lt_one)
  have hcm := isCompletelyMonotoneOnIoi_prod_diff_inductive
    hI (laplaceMoment f) (-1)
    (fun r hr ↦ isCompletelyMonotoneOnIoi_laplaceMoment hf_meas (fun t ht ↦ (hf_pos t ht).le)
      (hint r hr))
    (fun {p' q'} hp'I hq'I hp'q' ↦ by
      have h2 := base_case_one hf_meas hf_pos (antitoneMajorized_fin2_iff.mp hp'q')
        (fun j ↦ hint (p' j) (hp'I j)) (fun j ↦ hint (q' j) (hq'I j))
      refine h2.congr fun x _ ↦ ?_
      dsimp only
      rw [mathcalD_def]
      ring)
    hn hpI hqI hpq
  refine hcm.congr fun x _ ↦ ?_
  dsimp only
  rw [mathcalD_def]
  ring

/-- **Strict negativity for `λ = 1`**:
when `StrictAntitoneMajorized p q`, `x ↦ -mathcalD f p q 1 x` is completely monotone on `(0, ∞)`
and `mathcalD f p q 1 x < 0` for all `x > 0`. -/
theorem remark_T1_one_neg {f : ℝ → ℝ}
    (hf_pos : ∀ t > 0, 0 < f t)
    {I : Set ℝ} (hI : Convex ℝ I)
    (hint : ∀ p ∈ I, ∀ x > 0,
      MeasureTheory.IntegrableOn (fun t ↦ t ^ p * f t * Real.exp (-(x * t))) (Set.Ioi 0))
    {n : ℕ} (hn : 2 ≤ n) {p q : Fin n → ℝ}
    (hpI : ∀ j, p j ∈ I) (hqI : ∀ j, q j ∈ I) (hpq : StrictAntitoneMajorized p q) :
    TauCeti.IsCompletelyMonotoneOnIoi (fun x ↦ -mathcalD f p q 1 x) ∧
      ∀ x > 0, mathcalD f p q 1 x < 0 := by
  have hf_meas :
      MeasureTheory.AEStronglyMeasurable f (MeasureTheory.volume.restrict (Set.Ioi 0)) :=
    aeStronglyMeasurable_of_integrableOn_rpow_mul_exp
      (hint (p ⟨0, by omega⟩) (hpI ⟨0, by omega⟩) 1 zero_lt_one)
  have hcm := remark_T1_one_cm hf_pos hI hint hn hpI hqI hpq.1
  refine ⟨hcm, fun x hx ↦ ?_⟩
  have hpos := pos_prod_diff_inductive
    hI (laplaceMoment f) (-1)
    (fun r hr y hy ↦ laplaceMoment_pos hf_pos hy (hint r hr y hy))
    (fun {m} hm p' q' hp'I hq'I hp'q' y hy ↦ by
      have hnn := (remark_T1_one_cm hf_pos hI hint hm hp'I hq'I hp'q').nonneg hy
      rw [mathcalD_def] at hnn
      linarith)
    (fun {p' q'} hp'I hq'I hp'q' y hy ↦ by
      have hlt := base_case_one_neg hf_meas hf_pos (antitoneMajorized_fin2_iff.mp hp'q'.1)
        hp'q'.2 (fun j ↦ hint (p' j) (hp'I j)) (fun j ↦ hint (q' j) (hq'I j)) hy
      rw [mathcalD_def] at hlt
      linarith)
    hn hpI hqI hpq hx
  rw [mathcalD_def]
  linarith

private noncomputable def stirlingErrorReal (u : ℝ) : ℝ :=
  Real.log (Real.Gamma u) - ((u - 1 / 2) * Real.log u - u + Real.log (2 * Real.pi) / 2)

private lemma abs_stirlingErrorReal_le {u : ℝ} (hu : 0 < u) :
    |stirlingErrorReal u| ≤ 2 / u := by
  have hδ1 : (0 : ℝ) < Real.pi / 2 := half_pos Real.pi_pos
  have hδ2 : Real.pi / 2 < Real.pi := half_lt_self Real.pi_pos
  have harg : |(u : ℂ).arg| ≤ Real.pi - Real.pi / 2 := by
    rw [Complex.arg_ofReal_of_nonneg hu.le, abs_zero]
    linarith [Real.pi_pos]
  have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  have hst := TauCeti.norm_logGamma_sub_stirling_le hδ1 hδ2 harg hu0
  rw [TauCeti.logGamma_ofReal hu, ← Complex.ofReal_log hu.le, Real.cos_pi_div_two,
    sub_zero, one_pow, one_mul, Complex.norm_of_nonneg hu.le] at hst
  have hcast :
      ((Real.log (Real.Gamma u) : ℂ) -
        (((u : ℂ) - 1 / 2) * (Real.log u : ℂ) - (u : ℂ) +
          ((Real.log (2 * Real.pi) / 2 : ℝ) : ℂ))) =
        (stirlingErrorReal u : ℂ) := by
    simp only [stirlingErrorReal]
    push_cast
    ring
  rwa [hcast, Complex.norm_real, Real.norm_eq_abs] at hst

private lemma tendsto_stirlingErrorReal_shift (c : ℝ) :
    Filter.Tendsto (fun x : ℝ ↦ stirlingErrorReal (x + c)) Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have hbound : Filter.Tendsto (fun x : ℝ ↦ (2 : ℝ) / (x + c)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ c tendsto_id)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hbound
  filter_upwards [eventually_gt_atTop (-c)] with x hx
  exact abs_stirlingErrorReal_le (by linarith)

private lemma tendsto_log_one_add_div_atTop (c : ℝ) :
    Filter.Tendsto (fun x : ℝ ↦ Real.log (1 + c / x)) Filter.atTop (nhds 0) := by
  have harg : Filter.Tendsto (fun x : ℝ ↦ (1 : ℝ) + c / x) Filter.atTop (nhds (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
  simpa [Function.comp_def] using (Real.continuousAt_log (by norm_num)).tendsto.comp harg

private lemma tendsto_gamma_add_div_gamma_add_mul_rpow (a b : ℝ) :
    Filter.Tendsto (fun x : ℝ ↦ Real.Gamma (x + a) / (Real.Gamma (x + b) * x ^ (a - b)))
      Filter.atTop (nhds 1) := by
  let L : ℝ → ℝ := fun x ↦
    (x * Real.log (1 + a / x) - a) - (x * Real.log (1 + b / x) - b) +
      (a - 1 / 2) * Real.log (1 + a / x) - (b - 1 / 2) * Real.log (1 + b / x) +
      (stirlingErrorReal (x + a) - stirlingErrorReal (x + b))
  have hL : Filter.Tendsto L Filter.atTop (nhds 0) := by
    have ha1 : Filter.Tendsto (fun x : ℝ ↦ x * Real.log (1 + a / x) - a)
        Filter.atTop (nhds (a - a)) :=
      (Real.tendsto_mul_log_one_add_div_atTop a).sub_const a
    have hb1 : Filter.Tendsto (fun x : ℝ ↦ x * Real.log (1 + b / x) - b)
        Filter.atTop (nhds (b - b)) :=
      (Real.tendsto_mul_log_one_add_div_atTop b).sub_const b
    have ha2 : Filter.Tendsto (fun x : ℝ ↦ (a - 1 / 2) * Real.log (1 + a / x))
        Filter.atTop (nhds ((a - 1 / 2) * 0)) :=
      tendsto_const_nhds.mul (tendsto_log_one_add_div_atTop a)
    have hb2 : Filter.Tendsto (fun x : ℝ ↦ (b - 1 / 2) * Real.log (1 + b / x))
        Filter.atTop (nhds ((b - 1 / 2) * 0)) :=
      tendsto_const_nhds.mul (tendsto_log_one_add_div_atTop b)
    have he : Filter.Tendsto (fun x : ℝ ↦ stirlingErrorReal (x + a) - stirlingErrorReal (x + b))
        Filter.atTop (nhds (0 - 0)) :=
      (tendsto_stirlingErrorReal_shift a).sub (tendsto_stirlingErrorReal_shift b)
    have hcomb := (((ha1.sub hb1).add ha2).sub hb2).add he
    simpa [L] using hcomb
  have hexp : Filter.Tendsto (fun x : ℝ ↦ Real.exp (L x)) Filter.atTop (nhds 1) := by
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hL
  refine hexp.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 (max (-a) (-b)))] with x hx
  have hx0 : 0 < x := lt_of_le_of_lt (le_max_left _ _) hx
  have hxa : 0 < x + a := by
    have : -a < x := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hx
    linarith
  have hxb : 0 < x + b := by
    have : -b < x := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hx
    linarith
  have hlog_a : Real.log (1 + a / x) = Real.log (x + a) - Real.log x := by
    rw [show 1 + a / x = (x + a) / x by field_simp, Real.log_div hxa.ne' hx0.ne']
  have hlog_b : Real.log (1 + b / x) = Real.log (x + b) - Real.log x := by
    rw [show 1 + b / x = (x + b) / x by field_simp, Real.log_div hxb.ne' hx0.ne']
  have hL_eq : L x =
      Real.log (Real.Gamma (x + a)) - Real.log (Real.Gamma (x + b)) - (a - b) * Real.log x := by
    dsimp only [L]
    rw [hlog_a, hlog_b]
    simp only [stirlingErrorReal]
    ring
  rw [hL_eq, Real.exp_sub, Real.exp_sub, Real.exp_log (Real.Gamma_pos_of_pos hxa),
    Real.exp_log (Real.Gamma_pos_of_pos hxb), mul_comm (a - b), Real.exp_mul,
    Real.exp_log hx0, div_div]

/-- **Asymptotic limit of `lambdaTheta p q` as `theta → -∞`**:
whenever `∑ j : Fin n, p j = ∑ j : Fin n, q j`,
`Filter.Tendsto (lambdaTheta p q) Filter.atBot (nhds 1)`. -/
theorem tendsto_lambdaTheta_atBot {n : ℕ} (p q : Fin n → ℝ)
    (hsum : ∑ j : Fin n, p j = ∑ j : Fin n, q j) :
    Filter.Tendsto (lambdaTheta p q) Filter.atBot (nhds 1) := by
  let g : ℝ → ℝ := fun x ↦
    ∏ j : Fin n, Real.Gamma (x + (p j + 1)) / (Real.Gamma (x + (q j + 1)) * x ^ (p j - q j))
  have hg : Filter.Tendsto g Filter.atTop (nhds 1) := by
    have hprod : Filter.Tendsto g Filter.atTop (nhds (∏ _j : Fin n, (1 : ℝ))) :=
      tendsto_finsetProd Finset.univ fun j _ ↦ by
        simpa [add_sub_add_right_eq_sub] using
          tendsto_gamma_add_div_gamma_add_mul_rpow (p j + 1) (q j + 1)
    simpa using hprod
  have hg_eq : ∀ x > 0, g x = lambdaTheta p q (-x) := by
    intro x hx
    rw [lambdaTheta_def]
    have hrpow_prod : (∏ j : Fin n, x ^ (p j - q j)) = 1 := by
      rw [← Real.rpow_sum_of_pos hx]
      have hzero : (∑ j : Fin n, (p j - q j)) = 0 := by
        rw [Finset.sum_sub_distrib, hsum, sub_self]
      rw [hzero, Real.rpow_zero]
    calc g x
        = (∏ j : Fin n, Real.Gamma (x + (p j + 1)) /
            (Real.Gamma (x + (q j + 1)) * x ^ (p j - q j))) *
            (∏ j : Fin n, x ^ (p j - q j)) := by
          rw [hrpow_prod, mul_one]
      _ = ∏ j : Fin n, (Real.Gamma (x + (p j + 1)) /
            (Real.Gamma (x + (q j + 1)) * x ^ (p j - q j)) * x ^ (p j - q j)) := by
          rw [← Finset.prod_mul_distrib]
      _ = ∏ j : Fin n, Real.Gamma (p j - -x + 1) / Real.Gamma (q j - -x + 1) := by
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          have hxp : x ^ (p j - q j) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
          calc Real.Gamma (x + (p j + 1)) /
                (Real.Gamma (x + (q j + 1)) * x ^ (p j - q j)) * x ^ (p j - q j)
              = Real.Gamma (x + (p j + 1)) / Real.Gamma (x + (q j + 1)) *
                  (x ^ (p j - q j) / x ^ (p j - q j)) := by ring
            _ = Real.Gamma (p j - -x + 1) / Real.Gamma (q j - -x + 1) := by
                  rw [div_self hxp, mul_one]
                  congr 2 <;> ring
  have hg_neg : Filter.Tendsto (fun x : ℝ ↦ lambdaTheta p q (-x)) Filter.atTop (nhds 1) :=
    hg.congr' (eventually_atTop.mpr ⟨1, fun x hx ↦ hg_eq x (by linarith)⟩)
  simpa [Function.comp_def] using hg_neg.comp Filter.tendsto_neg_atBot_atTop

/-- Non-vacuity witness for `theorem1_strictLogConcave_pos`: for `f(t) = exp (-t)`,
`I = (0, ∞)`, `p = ![3, 2, 2]`, `q = ![4, 2, 1]`, and `theta = 1`, all hypotheses of
`theorem1_strictLogConcave_pos` hold simultaneously, giving complete monotonicity and strict
positivity of `x ↦ mathcalD f p q (lambdaTheta p q 1) x` on `(0, ∞)`. -/
theorem exists_theorem1_strictLogConcave_witness :
    ∃ (f : ℝ → ℝ) (I : Set ℝ) (p q : Fin 3 → ℝ) (theta : ℝ),
      Convex ℝ I ∧ (∀ j, p j ∈ I) ∧ (∀ j, q j ∈ I) ∧
        StrictAntitoneMajorized p q ∧
        theta < 1 + min (p ⟨2, by omega⟩) (q ⟨2, by omega⟩) ∧
        StrictLogConcaveOnIoi (fun t ↦ t ^ theta * f t) ∧
        TauCeti.IsCompletelyMonotoneOnIoi (mathcalD f p q (lambdaTheta p q theta)) ∧
        ∀ x > 0, 0 < mathcalD f p q (lambdaTheta p q theta) x := by
  let f : ℝ → ℝ := fun t ↦ Real.exp (-t)
  let I : Set ℝ := Set.Ioi 0
  let p : Fin 3 → ℝ := ![3, 2, 2]
  let q : Fin 3 → ℝ := ![4, 2, 1]
  have hf_pos : ∀ t > 0, 0 < f t := fun t _ ↦ Real.exp_pos (-t)
  have hint : ∀ r ∈ I, ∀ x > 0,
      MeasureTheory.IntegrableOn (fun t ↦ t ^ r * f t * Real.exp (-(x * t))) (Set.Ioi 0) := by
    intro r (hr : 0 < r) x hx
    refine (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := r + 1) (by linarith)
      (by linarith : 0 < x + 1)).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp only [f]
    rw [add_sub_cancel_right, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hpI : ∀ j : Fin 3, p j ∈ I := fun j ↦ by
    fin_cases j <;> simp [I, p]
  have hqI : ∀ j : Fin 3, q j ∈ I := fun j ↦ by
    fin_cases j <;> simp [I, q]
  have hpq_maj : AntitoneMajorized p q := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [p] <;> norm_num
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [q]; norm_num
    · intro k
      fin_cases k <;> (simp [Finset.sum_filter, Fin.sum_univ_three, Fin.le_def, p, q]; norm_num)
    · simp [Fin.sum_univ_three, p, q]; norm_num
  have hpq_ne : p ≠ q := fun h ↦ by
    have h0 := congr_fun h 0
    simp [p, q] at h0
  have hpq : StrictAntitoneMajorized p q := ⟨hpq_maj, hpq_ne⟩
  have htheta : (1 : ℝ) < 1 + min (p ⟨2, by omega⟩) (q ⟨2, by omega⟩) := by
    simp [p, q]
  have hlog : StrictLogConcaveOnIoi (fun t ↦ t ^ (1 : ℝ) * f t) := by
    refine strictLogConcaveOnIoi_of_deriv2_neg
      (fun t ht ↦ mul_pos (Real.rpow_pos_of_pos ht 1) (hf_pos t ht)) ?_ ?_
    · refine ContinuousOn.log ?_ fun t (ht : 0 < t) ↦
        (mul_pos (Real.rpow_pos_of_pos ht 1) (hf_pos t ht)).ne'
      exact (ContinuousOn.rpow_const continuousOn_id fun t (ht : 0 < t) ↦ Or.inl ht.ne').mul
        (by fun_prop)
    · intro t (ht : 0 < t)
      have hd1 : deriv (Real.log ∘ fun u : ℝ ↦ u ^ (1 : ℝ) * f u) =ᶠ[𝓝 t]
          (fun u : ℝ ↦ u⁻¹ - 1) := by
        filter_upwards [isOpen_Ioi.mem_nhds ht] with u (hu : 0 < u)
        have hev_u : (Real.log ∘ fun v : ℝ ↦ v ^ (1 : ℝ) * f v) =ᶠ[𝓝 u]
            (fun v : ℝ ↦ Real.log v - v) := by
          filter_upwards [isOpen_Ioi.mem_nhds hu] with v (hv : 0 < v)
          simp only [Function.comp_apply, Real.rpow_one, f]
          rw [Real.log_mul hv.ne' (Real.exp_pos (-v)).ne', Real.log_exp]
          ring
        have hdu : HasDerivAt (fun v : ℝ ↦ Real.log v - v) (u⁻¹ - 1) u :=
          (Real.hasDerivAt_log hu.ne').sub (hasDerivAt_id u)
        rw [hev_u.deriv_eq, hdu.deriv]
      have hdt : HasDerivAt (fun u : ℝ ↦ u⁻¹ - 1) (-1 / t ^ 2) t :=
        ((hasDerivAt_inv ht.ne').sub (hasDerivAt_const t (1 : ℝ))).congr_deriv (by ring)
      rw [Function.iterate_succ_apply', Function.iterate_one, hd1.deriv_eq, hdt.deriv]
      exact div_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos ht)
  obtain ⟨hcm, hpos⟩ := theorem1_strictLogConcave_pos hf_pos (convex_Ioi 0)
    hint (n := 3) (by omega) hpI hqI hpq htheta hlog
  exact ⟨f, I, p, q, 1, convex_Ioi 0, hpI, hqI, hpq, htheta, hlog, hcm, hpos⟩

end Papers.arxiv_2507_10954
