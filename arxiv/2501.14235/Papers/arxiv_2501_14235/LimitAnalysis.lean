module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleftherios N. Nikolidakis, "On a constant
   related to the Bellman function of three integral variables of the dyadic maximal operator:
   Part B", arXiv:2501.14235v1, https://arxiv.org/abs/2501.14235. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_14235.ImplicitCalculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Topology.Algebra.Order.Field

/-!
# Small-$s_1$ Asymptotics, Limit Function $F(s_2)$, and Negative Sign Analysis

This module proves that as $s_1 \to 0^+$ with fixed $s_2 \in (0, 1)$, the implicit solution
satisfies $t(s_1, s_2) \to p / (p - 1)$, $\tau(s_1, s_2) \to H_q(p / (p - 1))$, and
$\gamma(s_1, s_2) \to \gamma_0(s_2) = F(s_2)$. It proves $F(s_2) < 0$ across all
$s_2 \in (0, 1)$ by analyzing $0 < s_2 < H_q(p / (p - 1))$ via the auxiliary function `melasG` and
$H_q(p / (p - 1)) \le s_2 < 1$ via sharp algebraic estimates, together with a counterexample and
sharp repair for the inequality stated in `main.tex` line 387.

## Main declarations

* `eventually_inImplicitDomain_nhdsWithin_zero`: `(s₁, s₂) ∈ InImplicitDomain` eventually as
  $s_1 \to 0^+$.
* `tendsto_tBellman_nhdsWithin_zero`, `tendsto_bellmanTau_nhdsWithin_zero`: limits
  $t(s_1, s_2) \to p / (p - 1)$ and $\tau(s_1, s_2) \to H_q(p / (p - 1))$ as $s_1 \to 0^+$.
* `gammaLimit`, `tendsto_gammaCoeff_nhdsWithin_zero`: limit $\gamma_0 = F(s_2)$ of
  $\gamma(s_1, s_2)$ as $s_1 \to 0^+$.
* `melasG`, `melasG_eq`, `strictMonoOn_melasG`: auxiliary increasing function $G(s_2)$ from
  `eq:3p8`.
* `melasAlpha_gt_endpoint`, `gammaLimit_lt_upper`, `tendsto_gammaLimit_nhdsWithin_zero`:
  `eq:3p7` upper estimate and divergence $F(s_2) \to -\infty$ as $s_2 \to 0^+$.
* `gammaLimit_neg_of_lt_melasH`, `gammaLimit_le_of_melasH_le`, `gammaLimit_lt_uniform_of_melasH_le`,
  `gammaLimit_neg_of_melasH_le`, `gammaLimit_neg`: proof that $\gamma_0(s_2) < 0$ on $(0, 1)$.
* `line387_counterexample`: explicit counterexample ($p = 5$, $q = 2$, $s_2 = 24 / 25$) refuting
  the dropped-factor bound $\gamma_0 \le 1 - (p - 1) / (q - 1)$ in `main.tex` line 387 while
  establishing the sharp bound `gammaLimit_le_of_melasH_le`.

## Source correspondence

Corresponds to Section 2 (`sec:3`, equations `eq:3p7`, `eq:3p8`, `eq:3p9`, and lines 304–388)
of `main.tex` (`arXiv:2501.14235v1`).

## Formalization notes

At `main.tex` line 387, for $s_2 \ge H_q(p / (p - 1))$, comparing $\omega_q(s_2) \le p / (p - 1)$
in `eq:3p9` yields $\gamma_0 \le -\frac{p - q}{q - 1} \left(\frac{(p / (p - 1))^q}{s_2} - 1\right)$
(`gammaLimit_le_of_melasH_le`), rather than $1 - \frac{p - 1}{q - 1} = -\frac{p - q}{q - 1}$, which
omits the positive factor $\frac{(p / (p - 1))^q}{s_2} - 1$. The witness `line387_counterexample`
exhibits $p = 5$, $q = 2$, $s_2 = 24 / 25$ with $\gamma_0 = -193 / 96 > -3$ and corresponding
`InImplicitDomain` points.
-/

public section

namespace Papers.arxiv_2501_14235

/-! ### Limits as $s_1 \to 0^+$ -/

/-- For fixed $1 < q < p$ and $s_2 \in (0, 1)$, `(s₁, s₂)` eventually belongs to
`InImplicitDomain` as $s_1 \to 0^+$. -/
theorem eventually_inImplicitDomain_nhdsWithin_zero {p q s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₂ : s₂ ∈ Set.Ioo 0 1) :
    ∀ᶠ s₁ in nhdsWithin 0 (Set.Ioi 0), InImplicitDomain p q s₁ s₂ := by
  let δ : ℝ := min (s₂ ^ ((p - 1) / (q - 1))) (bellmanS1Zero p q s₂)
  have hδ : 0 < δ := lt_min (Real.rpow_pos_of_pos hs₂.1 _) (bellmanS1Zero_pos hq hqp hs₂)
  refine Filter.eventually_of_mem (Ioo_mem_nhdsGT hδ) fun s₁ hs₁ ↦ ?_
  exact (inImplicitDomain_iff p q s₁ s₂).mpr ⟨hq, hqp, hs₂.1, hs₂.2, hs₁.1, hs₁.2⟩

/-- For fixed $1 < q < p$ and $s_2 \in (0, 1)$, $\lim_{s_1 \to 0^+} t(s_1, s_2) = p / (p - 1)$. -/
theorem tendsto_tBellman_nhdsWithin_zero {p q s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₂ : s₂ ∈ Set.Ioo 0 1) :
    Filter.Tendsto (fun s₁ ↦ tBellman p q s₁ s₂) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (p / (p - 1))) := by
  have hp : 1 < p := hq.trans hqp
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hpq : 0 < p - q := sub_pos.mpr hqp
  have hr1 : 1 < p / (p - 1) := by
    rw [one_lt_div hp1]
    linarith
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · let t₁ : ℝ := max ((1 + p / (p - 1)) / 2) ((a + p / (p - 1)) / 2)
    have ht₁1 : 1 < t₁ := lt_max_of_lt_left (by linarith)
    have ht₁r : t₁ < p / (p - 1) := max_lt (by linarith) (by linarith)
    have hat₁ : a < t₁ := lt_max_of_lt_right (by linarith)
    have ht₁0 : 0 < t₁ := lt_trans zero_lt_one ht₁1
    have hcont : ContinuousAt (fun s₁ ↦ bellmanTauVal p q s₁ s₂ t₁) 0 := by
      have hfun : (fun s₁ ↦ bellmanTauVal p q s₁ s₂ t₁) =
          fun s₁ ↦ ((p - q) / p) * ((t₁ ^ p - s₁) / (t₁ ^ (p - q) - s₁ / s₂)) :=
        funext fun s₁ ↦ bellmanTauVal_def p q s₁ s₂ t₁
      rw [hfun]
      refine ContinuousAt.const_mul ?_ ((p - q) / p)
      refine ContinuousAt.div (continuousAt_const.sub continuousAt_id)
        (continuousAt_const.sub (continuousAt_id.div_const s₂)) ?_
      have hpow : 0 < t₁ ^ (p - q) := Real.rpow_pos_of_pos ht₁0 _
      simpa using hpow.ne'
    have hval0 : bellmanTauVal p q 0 s₂ t₁ = ((p - q) / p) * t₁ ^ q := by
      rw [bellmanTauVal_def]
      simp only [sub_zero, zero_div]
      have hpow : t₁ ^ p / t₁ ^ (p - q) = t₁ ^ q := by
        rw [div_eq_iff (Real.rpow_pos_of_pos ht₁0 _).ne', ← Real.rpow_add ht₁0]
        congr 1
        ring
      rw [hpow]
    have hval_lt : bellmanTauVal p q 0 s₂ t₁ < melasH q (p / (p - 1)) := by
      rw [hval0, melasH_endpoint_val hq hqp]
      have hq0 : 0 < q := by linarith
      have hpow_lt : t₁ ^ q < (p / (p - 1)) ^ q := Real.rpow_lt_rpow ht₁0.le ht₁r hq0
      exact mul_lt_mul_of_pos_left hpow_lt (div_pos hpq hp0)
    have hlt_ev : ∀ᶠ s₁ in nhdsWithin 0 (Set.Ioi 0),
        bellmanTauVal p q s₁ s₂ t₁ < melasH q (p / (p - 1)) :=
      (hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds hval_lt)
    have hev_dom := eventually_inImplicitDomain_nhdsWithin_zero hq hqp hs₂
    filter_upwards [hev_dom, hlt_ev] with s₁ hs₁_dom hτ_lt
    have hH1 : melasH q (p / (p - 1)) < 1 := (melasH_endpoint_mem_Ioo hq hqp).2
    have hτ_lt1 : bellmanTauVal p q s₁ s₂ t₁ < 1 := hτ_lt.trans hH1
    have ht₁_tmax : t₁ < bellmanTMax p q s₁ s₂ :=
      (bellmanTauVal_lt_one_iff hs₁_dom.inHalfDomain ht₁1.le).mp hτ_lt1
    have hτ_icc : bellmanTauVal p q s₁ s₂ t₁ ∈ Set.Icc 0 1 :=
      bellmanTauVal_mem_Icc_of_mem_Icc hs₁_dom.inHalfDomain ⟨ht₁1.le, ht₁_tmax.le⟩
    have hnonpos :
        p * (melasOmega q (bellmanTauVal p q s₁ s₂ t₁)) ^ (q - 1) -
          (p - 1) * (melasOmega q (bellmanTauVal p q s₁ s₂ t₁)) ^ q ≤ 0 := by
      by_contra hpos
      push Not at hpos
      exact hτ_lt.not_gt ((p_sub_p_sub_one_mul_melasOmega_pos hq hqp hτ_icc).mp hpos)
    have hden : 0 < t₁ ^ (p - q) - s₁ / s₂ := t_rpow_sub_s1_div_s2_pos hs₁_dom.inHalfDomain ht₁1.le
    have hlhs_nonpos : bellmanImplicitLHS p q s₁ s₂ t₁ ≤ 0 := by
      rw [bellmanImplicitLHS_def]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by linarith) hnonpos) hden.le
    have hlhs_lt : bellmanImplicitLHS p q s₁ s₂ t₁ < bellmanImplicitRHS p q s₁ s₂ :=
      lt_of_le_of_lt hlhs_nonpos (bellmanImplicitRHS_pos hs₁_dom.inHalfDomain)
    have ht₁_lt_tb : t₁ < tBellman p q s₁ s₂ :=
      (tBellman_gt_iff_lhs_lt_rhs hs₁_dom ⟨ht₁1.le, ht₁_tmax.le⟩).mpr hlhs_lt
    exact hat₁.trans ht₁_lt_tb
  · filter_upwards [eventually_inImplicitDomain_nhdsWithin_zero hq hqp hs₂] with s₁ hs₁_dom
    exact (tBellman_lt_endpoint hs₁_dom).trans hb

/-- For fixed $1 < q < p$ and $s_2 \in (0, 1)$,
$\lim_{s_1 \to 0^+} \tau(s_1, s_2) = H_q(p / (p - 1))$. -/
theorem tendsto_bellmanTau_nhdsWithin_zero {p q s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₂ : s₂ ∈ Set.Ioo 0 1) :
    Filter.Tendsto (fun s₁ ↦ bellmanTau p q s₁ s₂) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (melasH q (p / (p - 1)))) := by
  have hp : 1 < p := hq.trans hqp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hr1 : 1 < p / (p - 1) := by
    rw [one_lt_div hp1]
    linarith
  have hr0 : 0 < p / (p - 1) := lt_trans zero_lt_one hr1
  let Φ : ℝ × ℝ → ℝ := fun x ↦ ((p - q) / p) * ((x.2 ^ p - x.1) / (x.2 ^ (p - q) - x.1 / s₂))
  have hΦ_cont : ContinuousAt Φ (0, p / (p - 1)) := by
    refine ContinuousAt.const_mul ?_ ((p - q) / p)
    refine ContinuousAt.div ?_ ?_ ?_
    · exact ((Real.continuous_rpow_const (by linarith)).continuousAt.comp continuousAt_snd).sub
        continuousAt_fst
    · exact ((Real.continuous_rpow_const (by linarith)).continuousAt.comp continuousAt_snd).sub
        (continuousAt_fst.div_const s₂)
    · have hden : 0 < (p / (p - 1)) ^ (p - q) := Real.rpow_pos_of_pos hr0 _
      simpa using hden.ne'
  have hΦ_val : Φ (0, p / (p - 1)) = melasH q (p / (p - 1)) := by
    dsimp [Φ]
    simp only [sub_zero, zero_div]
    rw [melasH_endpoint_val hq hqp]
    have hpow : (p / (p - 1)) ^ p / (p / (p - 1)) ^ (p - q) = (p / (p - 1)) ^ q := by
      rw [div_eq_iff (Real.rpow_pos_of_pos hr0 _).ne', ← Real.rpow_add hr0]
      congr 1
      ring
    rw [hpow]
  have hpair : Filter.Tendsto (fun s₁ ↦ (s₁, tBellman p q s₁ s₂))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (0, p / (p - 1))) :=
    (tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id).prodMk_nhds
      (tendsto_tBellman_nhdsWithin_zero hq hqp hs₂)
  have hcomp := hΦ_cont.tendsto.comp hpair
  rw [hΦ_val] at hcomp
  have hfun : (fun s₁ ↦ bellmanTau p q s₁ s₂) = Φ ∘ fun s₁ ↦ (s₁, tBellman p q s₁ s₂) :=
    funext fun s₁ ↦ by
      rw [bellmanTau_def, bellmanTauVal_def]
      rfl
  rw [hfun]
  exact hcomp

/-- The limiting value $\gamma_0(s_2) = \lim_{s_1 \to 0^+} \gamma(s_1, s_2)$ from `eq:3p9` and
`F(s_2)` in `main.tex` line 326. -/
noncomputable def gammaLimit (p q s₂ : ℝ) : ℝ :=
  bellmanAlpha q s₂ - ((p - 1) / (q - 1)) * ((p / (p - 1)) ^ q / s₂ - 1)

/-- Definitional formula for `gammaLimit`. -/
theorem gammaLimit_def (p q s₂ : ℝ) :
    gammaLimit p q s₂ =
      bellmanAlpha q s₂ - ((p - 1) / (q - 1)) * ((p / (p - 1)) ^ q / s₂ - 1) := by
  rfl

/-- Equivalent fractional form $F(s_2) = (\omega_q(s_2)^q - \alpha) / s_2 - 1 + (p - 1) / (q - 1)$
with $\alpha = \frac{p - 1}{q - 1} (p / (p - 1))^q$ (`main.tex` line 326). -/
theorem gammaLimit_eq {p q s₂ : ℝ} (hs₂ : s₂ ≠ 0) :
    gammaLimit p q s₂ =
      ((melasOmega q s₂) ^ q - ((p - 1) / (q - 1)) * (p / (p - 1)) ^ q) / s₂ -
        1 + (p - 1) / (q - 1) := by
  rw [gammaLimit_def, bellmanAlpha_def]
  field_simp
  ring

/-- For fixed $1 < q < p$ and $s_2 \in (0, 1)$,
$\lim_{s_1 \to 0^+} \gamma(s_1, s_2) = \gamma_0(s_2)$. -/
theorem tendsto_gammaCoeff_nhdsWithin_zero {p q s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₂ : s₂ ∈ Set.Ioo 0 1) :
    Filter.Tendsto (fun s₁ ↦ gammaCoeff p q s₁ s₂) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (gammaLimit p q s₂)) := by
  have hp : 1 < p := hq.trans hqp
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hs₀_ioo : melasH q (p / (p - 1)) ∈ Set.Ioo 0 1 := melasH_endpoint_mem_Ioo hq hqp
  have hr_icc : p / (p - 1) ∈ Set.Icc 1 (q / (q - 1)) := by
    have hlt1 : 1 < p / (p - 1) := by rw [one_lt_div hp1]; linarith
    have hlt2 : p / (p - 1) < q / (q - 1) := by rw [div_lt_div_iff₀ hp1 hq1]; nlinarith
    exact ⟨hlt1.le, hlt2.le⟩
  have hω_val : melasOmega q (melasH q (p / (p - 1))) = p / (p - 1) :=
    melasOmega_melasH hq hr_icc
  have hω_cont : ContinuousAt (melasOmega q) (melasH q (p / (p - 1))) :=
    (continuousOn_melasOmega hq).continuousAt (Icc_mem_nhds hs₀_ioo.1 hs₀_ioo.2)
  have hω_lim : Filter.Tendsto (fun s₁ ↦ melasOmega q (bellmanTau p q s₁ s₂))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (p / (p - 1))) := by
    rw [← hω_val]
    exact hω_cont.tendsto.comp (tendsto_bellmanTau_nhdsWithin_zero hq hqp hs₂)
  have h1r : 1 < p / (p - 1) := by rw [one_lt_div hp1]; linarith
  have hr_sub_ne : p / (p - 1) - 1 ≠ 0 := (sub_pos.mpr h1r).ne'
  have hratio_lim : Filter.Tendsto
      (fun s₁ ↦ ((p - 1) * q * melasOmega q (bellmanTau p q s₁ s₂) - p * (q - 1)) /
        (melasOmega q (bellmanTau p q s₁ s₂) - 1))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (((p - 1) * q * (p / (p - 1)) - p * (q - 1)) / (p / (p - 1) - 1))) :=
    (((hω_lim.const_mul ((p - 1) * q)).sub_const (p * (q - 1))).div
      (hω_lim.sub_const 1) hr_sub_ne)
  have hratio_id :
      (1 / (p * (q - 1))) *
          (((p - 1) * q * (p / (p - 1)) - p * (q - 1)) / (p / (p - 1) - 1)) =
        (p - 1) / (q - 1) := by
    have hp_ne : p ≠ 0 := hp0.ne'
    have hq1_ne : q - 1 ≠ 0 := hq1.ne'
    have hp1_ne : p - 1 ≠ 0 := hp1.ne'
    field_simp
    ring
  have hr0 : 0 < p / (p - 1) := lt_trans zero_lt_one h1r
  have htq_lim : Filter.Tendsto (fun s₁ ↦ (tBellman p q s₁ s₂) ^ q / s₂ - 1)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((p / (p - 1)) ^ q / s₂ - 1)) := by
    have hpow := (ContinuousAt.rpow_const (p := q) continuousAt_id (Or.inl hr0.ne')).tendsto.comp
      (tendsto_tBellman_nhdsWithin_zero hq hqp hs₂)
    exact (hpow.div_const s₂).sub_const 1
  have hprod := (hratio_lim.const_mul (1 / (p * (q - 1)))).mul htq_lim
  rw [hratio_id] at hprod
  have hsub := hprod.const_sub (bellmanAlpha q s₂)
  have hfun : (fun s₁ ↦ gammaCoeff p q s₁ s₂) = fun s₁ ↦
      bellmanAlpha q s₂ -
        (1 / (p * (q - 1))) *
            (((p - 1) * q * melasOmega q (bellmanTau p q s₁ s₂) - p * (q - 1)) /
              (melasOmega q (bellmanTau p q s₁ s₂) - 1)) *
          ((tBellman p q s₁ s₂) ^ q / s₂ - 1) :=
    funext fun s₁ ↦ gammaCoeff_def p q s₁ s₂
  rw [hfun, gammaLimit_def]
  exact hsub

/-! ### Auxiliary function $G(s_2)$ and negativity of $F(s_2) = \gamma_0(s_2)$ -/

/-- Auxiliary function $G(s_2) = \frac{\omega_q(s_2)}{(q - 1)(\omega_q(s_2) - 1)} s_2 +
\omega_q(s_2)^q$ from `eq:3p8`. -/
noncomputable def melasG (q s₂ : ℝ) : ℝ :=
  (melasOmega q s₂ / ((q - 1) * (melasOmega q s₂ - 1))) * s₂ + (melasOmega q s₂) ^ q

/-- Definitional formula for `melasG`. -/
theorem melasG_def (q s₂ : ℝ) :
    melasG q s₂ =
      (melasOmega q s₂ / ((q - 1) * (melasOmega q s₂ - 1))) * s₂ + (melasOmega q s₂) ^ q := by
  rfl

/-- Simplified identity $G(s_2) = \omega_q(s_2)^q / ((q - 1)(\omega_q(s_2) - 1))$ on
$(0, 1)$. -/
theorem melasG_eq {q s₂ : ℝ} (hq : 1 < q) (hs₂ : s₂ ∈ Set.Ioo 0 1) :
    melasG q s₂ = (melasOmega q s₂) ^ q / ((q - 1) * (melasOmega q s₂ - 1)) := by
  let w := melasOmega q s₂
  have hw1 : 1 < w := one_lt_melasOmega hq hs₂
  have hw0 : 0 < w := lt_trans zero_lt_one hw1
  have hq1_ne : q - 1 ≠ 0 := (sub_pos.mpr hq).ne'
  have hw_sub_ne : w - 1 ≠ 0 := (sub_pos.mpr hw1).ne'
  have hs₂_eq : s₂ = q * w ^ (q - 1) - (q - 1) * w ^ q := by
    have hH := melasH_melasOmega hq (Set.Ioo_subset_Icc_self hs₂)
    rw [melasH_def] at hH
    exact hH.symm
  have hwq : w ^ q = w ^ (q - 1) * w := by
    conv_lhs => rw [show q = (q - 1) + 1 by ring]
    rw [Real.rpow_add hw0, Real.rpow_one]
  rw [melasG_def]
  change (w / ((q - 1) * (w - 1))) * s₂ + w ^ q = w ^ q / ((q - 1) * (w - 1))
  rw [hs₂_eq]
  field_simp
  rw [hwq]
  ring

/-- Strict monotonicity of $G(s_2)$ on $(0, 1)$ (`main.tex` line 349). -/
theorem strictMonoOn_melasG {q : ℝ} (hq : 1 < q) : StrictMonoOn (melasG q) (Set.Ioo 0 1) := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  let k : ℝ → ℝ := fun x ↦ x ^ q / ((q - 1) * (x - 1))
  let k' : ℝ → ℝ := fun x ↦ x ^ (q - 1) * ((q - 1) * x - q) / ((q - 1) * (x - 1) ^ 2)
  have hk_anti : StrictAntiOn k (Set.Ioo 1 (q / (q - 1))) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioo 1 (q / (q - 1))) (f' := k')
      ?_ ?_ ?_
    · refine ContinuousOn.div (Real.continuous_rpow_const hq0.le).continuousOn
        (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn ?_
      intro x hx
      exact (mul_pos hq1 (sub_pos.mpr hx.1)).ne'
    · intro x hx
      rw [interior_Ioo] at hx
      have hx0 : 0 < x := lt_trans zero_lt_one hx.1
      have hx1 : 0 < x - 1 := sub_pos.mpr hx.1
      have hnum : HasDerivAt (fun u : ℝ ↦ u ^ q) (q * x ^ (q - 1)) x :=
        Real.hasDerivAt_rpow_const (Or.inl hx0.ne')
      have hden : HasDerivAt (fun u : ℝ ↦ (q - 1) * (u - 1)) (q - 1) x := by
        simpa using ((hasDerivAt_id x).sub_const 1).const_mul (q - 1)
      have hdiv := hnum.div hden (mul_pos hq1 hx1).ne'
      have hderiv : HasDerivAt k (k' x) x := by
        convert hdiv using 1
        have hxq : x ^ q = x ^ (q - 1) * x := by
          conv_lhs => rw [show q = (q - 1) + 1 by ring]
          rw [Real.rpow_add hx0, Real.rpow_one]
        dsimp [k']
        rw [hxq]
        have hq1_ne : q - 1 ≠ 0 := hq1.ne'
        have hx1_ne : x - 1 ≠ 0 := hx1.ne'
        field_simp
        ring
      exact hderiv.hasDerivWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      have hx0 : 0 < x := lt_trans zero_lt_one hx.1
      have hx1 : 0 < x - 1 := sub_pos.mpr hx.1
      have hneg : (q - 1) * x - q < 0 := by
        have := (lt_div_iff₀' hq1).mp hx.2
        linarith
      have hnum_neg : x ^ (q - 1) * ((q - 1) * x - q) < 0 :=
        mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hx0 _) hneg
      exact div_neg_of_neg_of_pos hnum_neg (mul_pos hq1 (pow_pos hx1 2))
  intro s₁ hs₁ s₂ hs₂ hlt
  rw [melasG_eq hq hs₁, melasG_eq hq hs₂]
  have hω_lt : melasOmega q s₂ < melasOmega q s₁ :=
    strictAntiOn_melasOmega hq (Set.Ioo_subset_Icc_self hs₁) (Set.Ioo_subset_Icc_self hs₂) hlt
  exact hk_anti (melasOmega_mem_Ioo hq hs₂) (melasOmega_mem_Ioo hq hs₁) hω_lt

/-- Derivative $F'(s_2) = (-G(s_2) + \alpha) / s_2^2$ on $(0, 1)$ (`eq:3p8`). -/
theorem hasDerivAt_gammaLimit {p q s₂ : ℝ} (hq : 1 < q) (hs₂ : s₂ ∈ Set.Ioo 0 1) :
    let α := ((p - 1) / (q - 1)) * (p / (p - 1)) ^ q
    HasDerivAt (gammaLimit p q) ((-melasG q s₂ + α) / s₂ ^ 2) s₂ := by
  intro α
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hs₂0 : 0 < s₂ := hs₂.1
  let w := melasOmega q s₂
  have hw_ioo : w ∈ Set.Ioo 1 (q / (q - 1)) := melasOmega_mem_Ioo hq hs₂
  have hw0 : 0 < w := lt_trans zero_lt_one hw_ioo.1
  have hω_deriv : HasDerivAt (melasOmega q)
      (1 / (q * (q - 1) * w ^ (q - 2) * (1 - w))) s₂ :=
    hasDerivAt_melasOmega hq hs₂
  have hωq_deriv : HasDerivAt (fun u ↦ (melasOmega q u) ^ q)
      (q * w ^ (q - 1) * (1 / (q * (q - 1) * w ^ (q - 2) * (1 - w)))) s₂ := by
    convert hω_deriv.rpow_const (p := q) (Or.inl hw0.ne') using 1
    ring
  have hnum_deriv : HasDerivAt (fun u ↦ (melasOmega q u) ^ q - α)
      (q * w ^ (q - 1) * (1 / (q * (q - 1) * w ^ (q - 2) * (1 - w)))) s₂ :=
    hωq_deriv.sub_const α
  have hdiv_deriv := hnum_deriv.div (hasDerivAt_id s₂) hs₂0.ne'
  have hfull_deriv := (hdiv_deriv.sub_const 1).add_const ((p - 1) / (q - 1))
  have hev : ∀ᶠ u in nhds s₂,
      gammaLimit p q u = ((melasOmega q u) ^ q - α) / u - 1 + (p - 1) / (q - 1) := by
    refine Filter.eventually_of_mem (Ioo_mem_nhds hs₂.1 hs₂.2) fun u hu ↦ ?_
    exact gammaLimit_eq hu.1.ne'
  have hres := hfull_deriv.congr_of_eventuallyEq hev
  convert hres using 1
  have hq0_ne : q ≠ 0 := hq0.ne'
  have hq1_ne : q - 1 ≠ 0 := hq1.ne'
  have hw_ne : w ≠ 0 := hw0.ne'
  have hw1_ne : w - 1 ≠ 0 := (sub_pos.mpr hw_ioo.1).ne'
  have h1w_ne : 1 - w ≠ 0 := (sub_neg.mpr hw_ioo.1).ne
  have hs₂_ne : s₂ ≠ 0 := hs₂0.ne'
  have hpow : w ^ (q - 1) = w ^ (q - 2) * w := by
    conv_lhs => rw [show q - 1 = (q - 2) + 1 by ring]
    rw [Real.rpow_add hw0, Real.rpow_one]
  have hpow_ne : w ^ (q - 2) ≠ 0 := (Real.rpow_pos_of_pos hw0 _).ne'
  rw [melasG_def]
  change (-((w / ((q - 1) * (w - 1))) * s₂ + w ^ q) + α) / s₂ ^ 2 =
    ((q * w ^ (q - 1) * (1 / (q * (q - 1) * w ^ (q - 2) * (1 - w)))) * s₂ - (w ^ q - α) * 1) /
      s₂ ^ 2
  rw [hpow]
  field_simp
  ring

/-- Inequality $(q / (q - 1))^q < \frac{p - 1}{q - 1} (p / (p - 1))^q$ (`main.tex` line 334). -/
theorem melasAlpha_gt_endpoint {p q : ℝ} (hq : 1 < q) (hqp : q < p) :
    (q / (q - 1)) ^ q < ((p - 1) / (q - 1)) * (p / (p - 1)) ^ q := by
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hphi : melasPhi q q < melasPhi q p :=
    strictMonoOn_melasPhi hq Set.self_mem_Ici hqp.le hqp
  rw [melasPhi_eq_sub_one_mul_rpow hq, melasPhi_eq_sub_one_mul_rpow (hq.trans hqp)] at hphi
  rw [← mul_lt_mul_iff_left₀ hq1]
  have hrhs : (q - 1) * (((p - 1) / (q - 1)) * (p / (p - 1)) ^ q) =
      (p - 1) * (p / (p - 1)) ^ q := by
    rw [← mul_assoc, mul_div_cancel₀ _ hq1.ne']
  linarith

/-- Strict upper estimate (`eq:3p7`, `main.tex` line 330):
$F(s_2) < ((q / (q - 1))^q - \frac{p - 1}{q - 1} (p / (p - 1))^q) / s_2 - 1 + (p - 1) / (q - 1)$
for $1 < q$ and $s_2 \in (0, 1)$. -/
theorem gammaLimit_lt_upper {p q s₂ : ℝ} (hq : 1 < q) (hs₂ : s₂ ∈ Set.Ioo 0 1) :
    gammaLimit p q s₂ <
      ((q / (q - 1)) ^ q - ((p - 1) / (q - 1)) * (p / (p - 1)) ^ q) / s₂ -
        1 + (p - 1) / (q - 1) := by
  let α : ℝ := ((p - 1) / (q - 1)) * (p / (p - 1)) ^ q
  rw [gammaLimit_eq hs₂.1.ne']
  have hω_lt : melasOmega q s₂ < q / (q - 1) := melasOmega_lt_endpoint hq hs₂
  have hω_pos : 0 < melasOmega q s₂ := melasOmega_pos hq (Set.Ioo_subset_Icc_self hs₂)
  have hpow_lt : (melasOmega q s₂) ^ q < (q / (q - 1)) ^ q :=
    Real.rpow_lt_rpow hω_pos.le hω_lt (by linarith)
  have hdiv_lt : ((melasOmega q s₂) ^ q - α) / s₂ < ((q / (q - 1)) ^ q - α) / s₂ :=
    div_lt_div_of_pos_right (by linarith) hs₂.1
  dsimp [α] at hdiv_lt ⊢
  linarith

/-- Limit $\lim_{s_2 \to 0^+} F(s_2) = -\infty$ (`main.tex` line 341). -/
theorem tendsto_gammaLimit_nhdsWithin_zero {p q : ℝ} (hq : 1 < q) (hqp : q < p) :
    Filter.Tendsto (gammaLimit p q) (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot := by
  let α : ℝ := ((p - 1) / (q - 1)) * (p / (p - 1)) ^ q
  let c : ℝ := (q / (q - 1)) ^ q - α
  have hc : c < 0 := sub_neg.mpr (melasAlpha_gt_endpoint hq hqp)
  have hbound : ∀ᶠ s₂ in nhdsWithin 0 (Set.Ioi 0),
      gammaLimit p q s₂ ≤ c / s₂ + (-1 + (p - 1) / (q - 1)) := by
    refine Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun s₂ hs₂ ↦ ?_
    have hlt := gammaLimit_lt_upper (p := p) hq hs₂
    dsimp [c, α]
    linarith
  have hlim_div : Filter.Tendsto (fun s₂ : ℝ ↦ c / s₂) (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot := by
    simpa only [div_eq_mul_inv] using
      Filter.Tendsto.const_mul_atTop_of_neg hc tendsto_inv_nhdsGT_zero
  have hlim_rhs : Filter.Tendsto (fun s₂ : ℝ ↦ c / s₂ + (-1 + (p - 1) / (q - 1)))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot :=
    Filter.tendsto_atBot_add_const_right _ (-1 + (p - 1) / (q - 1)) hlim_div
  exact Filter.tendsto_atBot_mono' _ hbound hlim_rhs

private lemma melasG_endpoint {p q : ℝ} (hq : 1 < q) (hqp : q < p) :
    melasG q (melasH q (p / (p - 1))) = ((p - 1) / (q - 1)) * (p / (p - 1)) ^ q := by
  have hp : 1 < p := hq.trans hqp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hs₀_ioo : melasH q (p / (p - 1)) ∈ Set.Ioo 0 1 := melasH_endpoint_mem_Ioo hq hqp
  have hω_val : melasOmega q (melasH q (p / (p - 1))) = p / (p - 1) := by
    have hlt1 : 1 < p / (p - 1) := by rw [one_lt_div hp1]; linarith
    have hlt2 : p / (p - 1) < q / (q - 1) := by rw [div_lt_div_iff₀ hp1 hq1]; nlinarith
    exact melasOmega_melasH hq ⟨hlt1.le, hlt2.le⟩
  rw [melasG_eq hq hs₀_ioo, hω_val]
  have hp1_ne : p - 1 ≠ 0 := hp1.ne'
  have hq1_ne : q - 1 ≠ 0 := hq1.ne'
  field_simp
  ring

/-- Value $F(H_q(p / (p - 1))) = -q / (q - 1) < 0$ (`main.tex` line 366). -/
theorem gammaLimit_endpoint {p q : ℝ} (hq : 1 < q) (hqp : q < p) :
    gammaLimit p q (melasH q (p / (p - 1))) = -(q / (q - 1)) := by
  have hp : 1 < p := hq.trans hqp
  have hp0 : p ≠ 0 := by linarith
  have hp1 : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
  have hq1 : q - 1 ≠ 0 := (sub_pos.mpr hq).ne'
  have hpq : p - q ≠ 0 := (sub_pos.mpr hqp).ne'
  have hs₀_ioo : melasH q (p / (p - 1)) ∈ Set.Ioo 0 1 := melasH_endpoint_mem_Ioo hq hqp
  have hω_val : melasOmega q (melasH q (p / (p - 1))) = p / (p - 1) := by
    have hlt1 : 1 < p / (p - 1) := by rw [one_lt_div (sub_pos.mpr hp)]; linarith
    have hlt2 : p / (p - 1) < q / (q - 1) := by
      rw [div_lt_div_iff₀ (sub_pos.mpr hp) (sub_pos.mpr hq)]; nlinarith
    exact melasOmega_melasH hq ⟨hlt1.le, hlt2.le⟩
  rw [gammaLimit_eq hs₀_ioo.1.ne', hω_val, melasH_endpoint_val hq hqp]
  have hr_pos : 0 < p / (p - 1) := div_pos (by linarith) (sub_pos.mpr hp)
  have hpow_ne : (p / (p - 1)) ^ q ≠ 0 := (Real.rpow_pos_of_pos hr_pos _).ne'
  field_simp
  ring

/-- Negativity $\gamma_0(s_2) = F(s_2) < 0$ when $0 < s_2 < H_q(p / (p - 1))$
(`main.tex` line 368). -/
theorem gammaLimit_neg_of_lt_melasH {p q s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₂ : s₂ ∈ Set.Ioo 0 (melasH q (p / (p - 1)))) :
    gammaLimit p q s₂ < 0 := by
  let s₀ : ℝ := melasH q (p / (p - 1))
  have hs₀_ioo : s₀ ∈ Set.Ioo 0 1 := melasH_endpoint_mem_Ioo hq hqp
  let α : ℝ := ((p - 1) / (q - 1)) * (p / (p - 1)) ^ q
  have hcont : ContinuousOn (gammaLimit p q) (Set.Ioc 0 s₀) := by
    have hfun : ContinuousOn (fun u ↦ ((melasOmega q u) ^ q - α) / u - 1 + (p - 1) / (q - 1))
        (Set.Ioc 0 s₀) := by
      refine ContinuousOn.add ?_ continuousOn_const
      refine ContinuousOn.sub ?_ continuousOn_const
      refine ContinuousOn.div ?_ continuousOn_id fun u hu ↦ hu.1.ne'
      have hω_cont : ContinuousOn (melasOmega q) (Set.Ioc 0 s₀) :=
        (continuousOn_melasOmega hq).mono fun u hu ↦ ⟨hu.1.le, hu.2.trans hs₀_ioo.2.le⟩
      exact ((Real.continuous_rpow_const (by linarith)).comp_continuousOn hω_cont).sub
        continuousOn_const
    refine hfun.congr fun u hu ↦ ?_
    exact gammaLimit_eq hu.1.ne'
  have hmono : StrictMonoOn (gammaLimit p q) (Set.Ioc 0 s₀) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioc 0 s₀)
      (f' := fun u ↦ (-melasG q u + α) / u ^ 2) hcont ?_ ?_
    · intro u hu
      rw [interior_Ioc] at hu
      have hu_ioo : u ∈ Set.Ioo 0 1 := ⟨hu.1, hu.2.trans hs₀_ioo.2⟩
      exact (hasDerivAt_gammaLimit hq hu_ioo).hasDerivWithinAt
    · intro u hu
      rw [interior_Ioc] at hu
      have hu_ioo : u ∈ Set.Ioo 0 1 := ⟨hu.1, hu.2.trans hs₀_ioo.2⟩
      have hG_lt : melasG q u < melasG q s₀ :=
        strictMonoOn_melasG hq hu_ioo hs₀_ioo hu.2
      have hG_eq : melasG q s₀ = α := melasG_endpoint hq hqp
      have hnum_pos : 0 < -melasG q u + α := by linarith
      exact div_pos hnum_pos (pow_pos hu.1 2)
  have hlt : gammaLimit p q s₂ < gammaLimit p q s₀ :=
    hmono ⟨hs₂.1, hs₂.2.le⟩ ⟨hs₀_ioo.1, le_rfl⟩ hs₂.2
  have hend : gammaLimit p q s₀ = -(q / (q - 1)) := gammaLimit_endpoint hq hqp
  have hneg : -(q / (q - 1)) < 0 := neg_neg_of_pos (div_pos (by linarith) (sub_pos.mpr hq))
  linarith

/-- Sharp repaired upper bound for `main.tex` line 387: when $H_q(p / (p - 1)) \le s_2 < 1$,
$\gamma_0(s_2) \le -\frac{p - q}{q - 1} \left(\frac{(p / (p - 1))^q}{s_2} - 1\right)$. -/
theorem gammaLimit_le_of_melasH_le {p q s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₂ : s₂ ∈ Set.Ico (melasH q (p / (p - 1))) 1) :
    gammaLimit p q s₂ ≤ -((p - q) / (q - 1)) * ((p / (p - 1)) ^ q / s₂ - 1) := by
  have hs₀_ioo : melasH q (p / (p - 1)) ∈ Set.Ioo 0 1 := melasH_endpoint_mem_Ioo hq hqp
  have hs₂0 : 0 < s₂ := lt_of_lt_of_le hs₀_ioo.1 hs₂.1
  have hs₂_icc : s₂ ∈ Set.Icc 0 1 := ⟨hs₂0.le, hs₂.2.le⟩
  have hω_le : melasOmega q s₂ ≤ p / (p - 1) :=
    (melasOmega_le_endpoint_iff hq hqp hs₂_icc).mpr hs₂.1
  have hω_pos : 0 ≤ melasOmega q s₂ := (melasOmega_pos hq hs₂_icc).le
  have hpow_le : (melasOmega q s₂) ^ q ≤ (p / (p - 1)) ^ q :=
    Real.rpow_le_rpow hω_pos hω_le (by linarith)
  have hα_le : bellmanAlpha q s₂ ≤ (p / (p - 1)) ^ q / s₂ - 1 := by
    rw [bellmanAlpha_def]
    linarith [div_le_div_of_nonneg_right hpow_le hs₂0.le]
  rw [gammaLimit_def]
  have hid :
      ((p / (p - 1)) ^ q / s₂ - 1) - ((p - 1) / (q - 1)) * ((p / (p - 1)) ^ q / s₂ - 1) =
        -((p - q) / (q - 1)) * ((p / (p - 1)) ^ q / s₂ - 1) := by
    have hq1_ne : q - 1 ≠ 0 := (sub_pos.mpr hq).ne'
    field_simp
    ring
  linarith

/-- Uniform negative upper bound for `gammaLimit` when $H_q(p / (p - 1)) \le s_2 < 1$:
$\gamma_0(s_2) < -\frac{p - q}{q - 1} ((p / (p - 1))^q - 1)$. -/
theorem gammaLimit_lt_uniform_of_melasH_le {p q s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₂ : s₂ ∈ Set.Ico (melasH q (p / (p - 1))) 1) :
    gammaLimit p q s₂ < -((p - q) / (q - 1)) * ((p / (p - 1)) ^ q - 1) := by
  have hp : 1 < p := hq.trans hqp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hs₀_ioo : melasH q (p / (p - 1)) ∈ Set.Ioo 0 1 := melasH_endpoint_mem_Ioo hq hqp
  have hs₂0 : 0 < s₂ := lt_of_lt_of_le hs₀_ioo.1 hs₂.1
  have hr1 : 1 < p / (p - 1) := by rw [one_lt_div hp1]; linarith
  have hrq_pos : 0 < (p / (p - 1)) ^ q := Real.rpow_pos_of_pos (lt_trans zero_lt_one hr1) _
  have hdiv_gt : (p / (p - 1)) ^ q < (p / (p - 1)) ^ q / s₂ :=
    (lt_div_iff₀ hs₂0).mpr (by nlinarith [hs₂.2])
  have hc_neg : -((p - q) / (q - 1)) < 0 :=
    neg_neg_of_pos (div_pos (sub_pos.mpr hqp) (sub_pos.mpr hq))
  have hlt_sub : (p / (p - 1)) ^ q - 1 < (p / (p - 1)) ^ q / s₂ - 1 := by linarith
  have hmul := mul_lt_mul_of_neg_left hlt_sub hc_neg
  exact (gammaLimit_le_of_melasH_le hq hqp hs₂).trans_lt hmul

/-- Negativity $\gamma_0(s_2) < 0$ when $H_q(p / (p - 1)) \le s_2 < 1$. -/
theorem gammaLimit_neg_of_melasH_le {p q s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₂ : s₂ ∈ Set.Ico (melasH q (p / (p - 1))) 1) :
    gammaLimit p q s₂ < 0 := by
  have hp : 1 < p := hq.trans hqp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hr1 : 1 < p / (p - 1) := by rw [one_lt_div hp1]; linarith
  have hrq1 : 0 < (p / (p - 1)) ^ q - 1 := sub_pos.mpr (Real.one_lt_rpow hr1 (by linarith))
  have hc_neg : -((p - q) / (q - 1)) < 0 :=
    neg_neg_of_pos (div_pos (sub_pos.mpr hqp) (sub_pos.mpr hq))
  have hrhs_neg : -((p - q) / (q - 1)) * ((p / (p - 1)) ^ q - 1) < 0 :=
    mul_neg_of_neg_of_pos hc_neg hrq1
  exact (gammaLimit_lt_uniform_of_melasH_le hq hqp hs₂).trans hrhs_neg

/-- Negativity $\gamma_0(s_2) = \lim_{s_1 \to 0^+} \gamma(s_1, s_2) < 0$ for all
$s_2 \in (0, 1)$. -/
theorem gammaLimit_neg {p q s₂ : ℝ} (hq : 1 < q) (hqp : q < p) (hs₂ : s₂ ∈ Set.Ioo 0 1) :
    gammaLimit p q s₂ < 0 := by
  rcases lt_or_ge s₂ (melasH q (p / (p - 1))) with hlt | hle
  · exact gammaLimit_neg_of_lt_melasH hq hqp ⟨hs₂.1, hlt⟩
  · exact gammaLimit_neg_of_melasH_le hq hqp ⟨hle, hs₂.2⟩

/-- Counterexample to the inequality stated at `main.tex` line 387 (`1 - (p - 1)/(q - 1)`):
for `p = 5`, `q = 2`, `s₂ = 24 / 25 ≥ H₂(5 / 4) = 15 / 16`, we have `gammaLimit 5 2 (24 / 25) =
-(193 / 96) > -3 = 1 - (p - 1)/(q - 1)`, and `gammaCoeff 5 2 s₁ (24 / 25) > -3` on a right
neighborhood of `s₁ = 0` inside `InImplicitDomain`. -/
theorem line387_counterexample :
    let p : ℝ := 5
    let q : ℝ := 2
    let s₂ : ℝ := 24 / 25
    1 < q ∧ q < p ∧ melasH q (p / (p - 1)) ≤ s₂ ∧ s₂ < 1 ∧
      gammaLimit p q s₂ = -(193 / 96) ∧
      1 - (p - 1) / (q - 1) < gammaLimit p q s₂ ∧
      ∃ δ > 0, ∀ s₁ ∈ Set.Ioo 0 δ,
        InImplicitDomain p q s₁ s₂ ∧ 1 - (p - 1) / (q - 1) < gammaCoeff p q s₁ s₂ := by
  have hq : (1 : ℝ) < 2 := by norm_num
  have hqp : (2 : ℝ) < 5 := by norm_num
  have hH_end : melasH 2 (5 / (5 - 1)) = 15 / 16 := by
    rw [melasH_def]
    norm_num
  have hH_24 : melasH 2 (6 / 5) = 24 / 25 := by
    rw [melasH_def]
    norm_num
  have hω_24 : melasOmega 2 (24 / 25) = 6 / 5 := by
    rw [← hH_24]
    exact melasOmega_melasH hq (by norm_num : (6 / 5 : ℝ) ∈ Set.Icc 1 (2 / (2 - 1)))
  have hγ_eq : gammaLimit 5 2 (24 / 25) = -(193 / 96) := by
    rw [gammaLimit_def, bellmanAlpha_def, hω_24]
    norm_num
  have hγ_gt : 1 - (5 - 1) / (2 - 1 : ℝ) < gammaLimit 5 2 (24 / 25) := by
    rw [hγ_eq]
    norm_num
  have hs₂_ioo : (24 / 25 : ℝ) ∈ Set.Ioo 0 1 := by norm_num
  have hev_dom := eventually_inImplicitDomain_nhdsWithin_zero hq hqp hs₂_ioo
  have hev_gt : ∀ᶠ s₁ in nhdsWithin 0 (Set.Ioi 0),
      1 - (5 - 1) / (2 - 1 : ℝ) < gammaCoeff 5 2 s₁ (24 / 25) :=
    (tendsto_gammaCoeff_nhdsWithin_zero hq hqp hs₂_ioo).eventually (Ioi_mem_nhds hγ_gt)
  obtain ⟨δ, hδ, hδ_ball⟩ := (mem_nhdsGT_iff_exists_Ioo_subset.mp (hev_dom.and hev_gt))
  refine ⟨hq, hqp, by rw [hH_end]; norm_num, by norm_num, hγ_eq, hγ_gt, δ, hδ, fun s₁ hs₁ ↦ ?_⟩
  exact hδ_ball hs₁

end Papers.arxiv_2501_14235

end
