module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleftherios N. Nikolidakis, "On a constant
   related to the Bellman function of three integral variables of the dyadic maximal operator:
   Part B", arXiv:2501.14235v1, https://arxiv.org/abs/2501.14235. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_14235.MelasFunction
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Implicit Constant Domain, Auxiliary Functions, and Upper Threshold $t_{\max}$

This module develops the domain conditions `InHalfDomain` and `InImplicitDomain`, the boundary
functions $\alpha(s_2)$, $h(s_2)$, and $s_1^{(0)}(s_2)$, the auxiliary positivity function
$\lambda(t)$, the ratio $\tau(s_1, s_2, t)$, and its upper root $t_{\max}(s_1, s_2)$ where
$\tau = 1$.

## Main declarations

* `bellmanAlpha`, `bellmanH`, `bellmanS1Zero`, `InHalfDomain`, `InImplicitDomain`: boundary
  functions and domain predicates.
* `bellmanLambda`, `bellmanLambda_one_pos`, `bellmanLambda_pos`: the auxiliary expression
  $\lambda(t) = q t^p - p t^q (s_1 / s_2) + (p - q) s_1$, proved positive for $t \ge 1$ on
  `InHalfDomain`.
* `bellmanTauVal`, `hasDerivAt_bellmanTauVal_t`, `strictMonoOn_bellmanTauVal_t`,
  `hasDerivAt_bellmanTauVal_s1`: the auxiliary ratio $\tau(s_1, s_2, t)$ and its partial
  derivatives.
* `bellmanTMax`, `bellmanTMax_strictAntiOn_s1`, `continuousOn_bellmanTMax_s1`,
  `hasDerivAt_bellmanTMax_s1`: the unique threshold $t_{\max}(s_1, s_2) > 1$ satisfying
  $\tau(s_1, s_2, t_{\max}) = 1$, with continuity, strict antitone monotonicity, and derivative
  with respect to $s_1$.

## Source correspondence

Corresponds to Section 2 (`sec:3`, `eq:3p1` and the $\lambda(t)$, $\tau(s_1, s_2, t)$, and
$t_{\max}(s_1, s_2)$ estimates around lines 153–249 and 397–409) of
`main.tex` (`arXiv:2501.14235v1`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2501_14235

private lemma rpow_sub_rpow_eq {x a b : ℝ} (hx : 0 < x) :
    x ^ a = x ^ b * x ^ (a - b) := by
  conv_lhs => rw [show a = b + (a - b) by ring]
  exact Real.rpow_add hx _ _

/-! ### Domain and boundary functions -/

/-- Auxiliary boundary function $\alpha(s_2) = \omega_q(s_2)^q / s_2 - 1$. -/
public noncomputable abbrev bellmanAlpha : ℝ → ℝ → ℝ := Real.melasAlpha

/-- Definitional formula for `bellmanAlpha`. -/
theorem bellmanAlpha_def (q s₂ : ℝ) :
    bellmanAlpha q s₂ = (melasOmega q s₂) ^ q / s₂ - 1 :=
  Real.melasAlpha_def q s₂

/-- Positivity $\alpha(s_2) > 0$ for $q > 1$ and $s_2 \in (0, 1)$. -/
theorem bellmanAlpha_pos {q s₂ : ℝ} (hq : 1 < q) (hs₂ : s₂ ∈ Set.Ioo 0 1) :
    0 < bellmanAlpha q s₂ :=
  Real.melasAlpha_pos hq hs₂

/-- Auxiliary denominator $h(s_2)$ appearing in the upper bound $s_1^{(0)}$ for $s_1$. -/
noncomputable def bellmanH (p q s₂ : ℝ) : ℝ :=
  (1 / s₂ + ((p - q) / q) * bellmanAlpha q s₂) ^ p /
    (1 + (p / q) * bellmanAlpha q s₂) ^ (p - q)

/-- Definitional formula for `bellmanH`. -/
theorem bellmanH_def (p q s₂ : ℝ) :
    bellmanH p q s₂ =
      (1 / s₂ + ((p - q) / q) * bellmanAlpha q s₂) ^ p /
        (1 + (p / q) * bellmanAlpha q s₂) ^ (p - q) := by
  rfl

/-- Positivity $h(s_2) > 0$ for $1 < q < p$ and $s_2 \in (0, 1)$. -/
theorem bellmanH_pos {p q s₂ : ℝ} (hq : 1 < q) (hqp : q < p) (hs₂ : s₂ ∈ Set.Ioo 0 1) :
    0 < bellmanH p q s₂ := by
  have hs₂0 : 0 < s₂ := hs₂.1
  have hα : 0 < bellmanAlpha q s₂ := bellmanAlpha_pos hq hs₂
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := by linarith
  have hpq : 0 < p - q := sub_pos.mpr hqp
  have hnum : 0 < 1 / s₂ + ((p - q) / q) * bellmanAlpha q s₂ := by positivity
  have hden : 0 < 1 + (p / q) * bellmanAlpha q s₂ := by positivity
  rw [bellmanH_def]
  exact div_pos (Real.rpow_pos_of_pos hnum p) (Real.rpow_pos_of_pos hden (p - q))

/-- Upper threshold $s_1^{(0)} = (1 / h(s_2))^{1 / q}$ for the implicit domain. -/
noncomputable def bellmanS1Zero (p q s₂ : ℝ) : ℝ :=
  (1 / bellmanH p q s₂) ^ (1 / q)

/-- Definitional formula for `bellmanS1Zero`. -/
theorem bellmanS1Zero_def (p q s₂ : ℝ) :
    bellmanS1Zero p q s₂ = (1 / bellmanH p q s₂) ^ (1 / q) := by
  rfl

/-- Positivity $s_1^{(0)} > 0$ for $1 < q < p$ and $s_2 \in (0, 1)$. -/
theorem bellmanS1Zero_pos {p q s₂ : ℝ} (hq : 1 < q) (hqp : q < p) (hs₂ : s₂ ∈ Set.Ioo 0 1) :
    0 < bellmanS1Zero p q s₂ := by
  rw [bellmanS1Zero_def]
  exact Real.rpow_pos_of_pos (one_div_pos.mpr (bellmanH_pos hq hqp hs₂)) _

/-- The half-domain condition $1 < q < p$, $s_2 \in (0, 1)$, and
$0 < s_1 \le s_2^{(p - 1) / (q - 1)}$. -/
def InHalfDomain (p q s₁ s₂ : ℝ) : Prop :=
  1 < q ∧ q < p ∧ 0 < s₂ ∧ s₂ < 1 ∧ 0 < s₁ ∧ s₁ ≤ s₂ ^ ((p - 1) / (q - 1))

/-- Characterization of `InHalfDomain`. -/
theorem inHalfDomain_iff (p q s₁ s₂ : ℝ) :
    InHalfDomain p q s₁ s₂ ↔
      1 < q ∧ q < p ∧ 0 < s₂ ∧ s₂ < 1 ∧ 0 < s₁ ∧ s₁ ≤ s₂ ^ ((p - 1) / (q - 1)) :=
  Iff.rfl

/-- On `InHalfDomain`, $s_1 < s_2$. -/
theorem InHalfDomain.s1_lt_s2 {p q s₁ s₂ : ℝ} (h : InHalfDomain p q s₁ s₂) : s₁ < s₂ := by
  rcases h with ⟨hq, hqp, hs₂0, hs₂1, _, hs₁le⟩
  have hexp : 1 < (p - 1) / (q - 1) := by rw [one_lt_div (sub_pos.mpr hq)]; linarith
  have hpow : s₂ ^ ((p - 1) / (q - 1)) < s₂ := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt hs₂0 hs₂1 hexp
  exact lt_of_le_of_lt hs₁le hpow

/-- On `InHalfDomain`, $s_1 < 1$. -/
theorem InHalfDomain.s1_lt_one {p q s₁ s₂ : ℝ} (h : InHalfDomain p q s₁ s₂) : s₁ < 1 :=
  h.s1_lt_s2.trans h.2.2.2.1

/-- The implicit-constant domain $1 < q < p$, $s_2 \in (0, 1)$, and
$0 < s_1 < \min(s_2^{(p - 1) / (q - 1)}, s_1^{(0)})$. -/
def InImplicitDomain (p q s₁ s₂ : ℝ) : Prop :=
  1 < q ∧ q < p ∧ 0 < s₂ ∧ s₂ < 1 ∧ 0 < s₁ ∧
    s₁ < min (s₂ ^ ((p - 1) / (q - 1))) (bellmanS1Zero p q s₂)

/-- Characterization of `InImplicitDomain`. -/
theorem inImplicitDomain_iff (p q s₁ s₂ : ℝ) :
    InImplicitDomain p q s₁ s₂ ↔
      1 < q ∧ q < p ∧ 0 < s₂ ∧ s₂ < 1 ∧ 0 < s₁ ∧
        s₁ < min (s₂ ^ ((p - 1) / (q - 1))) (bellmanS1Zero p q s₂) :=
  Iff.rfl

/-- Every point in `InImplicitDomain` belongs to `InHalfDomain`. -/
theorem InImplicitDomain.inHalfDomain {p q s₁ s₂ : ℝ} (h : InImplicitDomain p q s₁ s₂) :
    InHalfDomain p q s₁ s₂ := by
  rcases h with ⟨hq, hqp, hs₂0, hs₂1, hs₁0, hs₁min⟩
  exact ⟨hq, hqp, hs₂0, hs₂1, hs₁0, (lt_min_iff.mp hs₁min).1.le⟩

/-! ### Auxiliary function $\lambda(t)$ and positivity estimates -/

/-- Auxiliary quantity $\lambda(t) = q t^p - p t^q (s_1 / s_2) + (p - q) s_1$. -/
noncomputable def bellmanLambda (p q s₁ s₂ t : ℝ) : ℝ :=
  q * t ^ p - p * t ^ q * (s₁ / s₂) + (p - q) * s₁

/-- Definitional formula for `bellmanLambda`. -/
theorem bellmanLambda_def (p q s₁ s₂ t : ℝ) :
    bellmanLambda p q s₁ s₂ t = q * t ^ p - p * t ^ q * (s₁ / s₂) + (p - q) * s₁ := by
  rfl

/-- For `InHalfDomain` and $t \ge 1$, $t^{p - q} - s_1 / s_2 > 0$. -/
theorem t_rpow_sub_s1_div_s2_pos {p q s₁ s₂ t : ℝ} (h : InHalfDomain p q s₁ s₂) (ht : 1 ≤ t) :
    0 < t ^ (p - q) - s₁ / s₂ := by
  have hpq : 0 ≤ p - q := sub_nonneg.mpr h.2.1.le
  have h1 : 1 ≤ t ^ (p - q) := Real.one_le_rpow ht hpq
  have h2 : s₁ / s₂ < 1 := (div_lt_one h.2.2.1).mpr h.s1_lt_s2
  linarith

/-- For `InHalfDomain` and $t \ge 1$, $t^p - s_1 > 0$. -/
theorem t_rpow_sub_s1_pos {p q s₁ s₂ t : ℝ} (h : InHalfDomain p q s₁ s₂) (ht : 1 ≤ t) :
    0 < t ^ p - s₁ := by
  have hp : 0 ≤ p := by linarith [h.1, h.2.1]
  have h1 : 1 ≤ t ^ p := Real.one_le_rpow ht hp
  have h2 : s₁ < 1 := h.s1_lt_one
  linarith

private lemma aux_phi_neg {p q x : ℝ} (hq : 1 < q) (hqp : q < p) (hx0 : 0 < x) (hx1 : x < 1) :
    p * x ^ ((p - q) / (p - 1)) - (p - q) * x - q < 0 := by
  let φ : ℝ → ℝ := fun u ↦ p * u ^ ((p - q) / (p - 1)) - (p - q) * u - q
  let φ' : ℝ → ℝ := fun u ↦ p * (((p - q) / (p - 1)) * u ^ ((p - q) / (p - 1) - 1)) - (p - q)
  have hp1 : 0 < p - 1 := by linarith
  have hexp_pos : 0 < (p - q) / (p - 1) := div_pos (sub_pos.mpr hqp) hp1
  have hcont : ContinuousOn φ (Set.Icc x 1) := by
    refine Continuous.continuousOn ?_
    exact ((Real.continuous_rpow_const hexp_pos.le).const_mul p).sub
      (continuous_id.const_mul (p - q)) |>.sub continuous_const
  have hmono : StrictMonoOn φ (Set.Icc x 1) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc x 1) (f' := φ') hcont ?_ ?_
    · intro u hu
      rw [interior_Icc] at hu
      have hu0 : 0 < u := lt_trans hx0 hu.1
      have hpow : HasDerivAt (fun v : ℝ ↦ v ^ ((p - q) / (p - 1)))
          (((p - q) / (p - 1)) * u ^ ((p - q) / (p - 1) - 1)) u :=
        Real.hasDerivAt_rpow_const (Or.inl hu0.ne')
      have hderiv : HasDerivAt φ (φ' u) u := by
        have hraw := ((hpow.const_mul p).sub ((hasDerivAt_id u).const_mul (p - q))).sub_const q
        convert hraw using 1
        · ext v; simp [φ]
        · simp [φ']
      exact hderiv.hasDerivWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      have hu0 : 0 < u := lt_trans hx0 hu.1
      have hfac : φ' u =
          (p - q) * ((p / (p - 1)) * u ^ (-((q - 1) / (p - 1))) - 1) := by
        have hexp : (p - q) / (p - 1) - 1 = -((q - 1) / (p - 1)) := by
          field_simp
          ring
        dsimp [φ']
        rw [hexp]
        ring
      rw [hfac]
      have hneg_exp : -((q - 1) / (p - 1)) ≤ 0 := by
        rw [neg_nonpos]
        exact div_nonneg (sub_nonneg.mpr hq.le) hp1.le
      have hu_le : 1 ≤ u ^ (-((q - 1) / (p - 1))) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu0 hu.2.le hneg_exp
      have hpdiv : 1 < p / (p - 1) := by
        rw [one_lt_div hp1]
        linarith
      have hpos_inner : 0 < (p / (p - 1)) * u ^ (-((q - 1) / (p - 1))) - 1 := by
        nlinarith
      exact mul_pos (sub_pos.mpr hqp) hpos_inner
  have h1val : φ 1 = 0 := by simp [φ]
  have hlt := hmono (Set.left_mem_Icc.mpr hx1.le) (Set.right_mem_Icc.mpr hx1.le) hx1
  simpa only [φ, h1val] using hlt

/-- Positivity $\lambda(1) > 0$ on `InHalfDomain`. -/
theorem bellmanLambda_one_pos {p q s₁ s₂ : ℝ} (h : InHalfDomain p q s₁ s₂) :
    0 < bellmanLambda p q s₁ s₂ 1 := by
  rcases h with ⟨hq, hqp, hs₂0, hs₂1, hs₁0, hs₁le⟩
  have hs₁1 : s₁ < 1 := InHalfDomain.s1_lt_one ⟨hq, hqp, hs₂0, hs₂1, hs₁0, hs₁le⟩
  have hphi := aux_phi_neg hq hqp hs₁0 hs₁1
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hp1 : 0 < p - 1 := by linarith
  have hexp_pos : 0 < (q - 1) / (p - 1) := div_pos hq1 hp1
  have hs₂_ge : s₁ ^ ((q - 1) / (p - 1)) ≤ s₂ := by
    have hpow := Real.rpow_le_rpow hs₁0.le hs₁le hexp_pos.le
    rw [← Real.rpow_mul hs₂0.le] at hpow
    have hmul : ((p - 1) / (q - 1)) * ((q - 1) / (p - 1)) = 1 := by
      field_simp
    rwa [hmul, Real.rpow_one] at hpow
  have hdiv : s₁ / s₂ ≤ s₁ / s₁ ^ ((q - 1) / (p - 1)) :=
    div_le_div_of_nonneg_left hs₁0.le (Real.rpow_pos_of_pos hs₁0 _) hs₂_ge
  have hrpow_div : s₁ / s₁ ^ ((q - 1) / (p - 1)) = s₁ ^ ((p - q) / (p - 1)) := by
    have h1 : (1 : ℝ) + -((q - 1) / (p - 1)) = (p - q) / (p - 1) := by
      field_simp
      ring
    rw [div_eq_mul_inv, ← Real.rpow_neg hs₁0.le]
    conv_lhs => arg 1; rw [← Real.rpow_one s₁]
    rw [← Real.rpow_add hs₁0, h1]
  rw [hrpow_div] at hdiv
  have hp0 : 0 < p := by linarith
  have hlt : p * (s₁ / s₂) < (p - q) * s₁ + q := by
    calc
      p * (s₁ / s₂) ≤ p * s₁ ^ ((p - q) / (p - 1)) := mul_le_mul_of_nonneg_left hdiv hp0.le
      _ < (p - q) * s₁ + q := by linarith
  rw [bellmanLambda_def]
  simp only [Real.one_rpow, mul_one]
  linarith

/-- Derivative of $t \mapsto \lambda(t)$ for $t > 0$. -/
theorem hasDerivAt_bellmanLambda_t {p q s₁ s₂ t : ℝ} (hq : 1 < q) (hqp : q < p) (ht : 0 < t) :
    HasDerivAt (bellmanLambda p q s₁ s₂)
      (p * q * t ^ (q - 1) * (t ^ (p - q) - s₁ / s₂)) t := by
  have hp : 1 < p := hq.trans hqp
  have h1 : HasDerivAt (fun u : ℝ ↦ u ^ p) (p * t ^ (p - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have h2 : HasDerivAt (fun u : ℝ ↦ u ^ q) (q * t ^ (q - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have hsub := ((h1.const_mul q).sub ((h2.const_mul p).mul_const (s₁ / s₂))).add_const
    ((p - q) * s₁)
  have hpow : t ^ (p - 1) = t ^ (q - 1) * t ^ (p - q) := by
    rw [← Real.rpow_add ht]
    ring_nf
  have hfun : bellmanLambda p q s₁ s₂ =
      fun u ↦ q * u ^ p - p * u ^ q * (s₁ / s₂) + (p - q) * s₁ :=
    funext (bellmanLambda_def p q s₁ s₂)
  rw [hfun]
  convert hsub using 1
  rw [hpow]
  ring

/-- Lower bound $\lambda(t) \ge \lambda(1)$ for $t \ge 1$ on `InHalfDomain`. -/
theorem bellmanLambda_ge_one {p q s₁ s₂ t : ℝ} (h : InHalfDomain p q s₁ s₂) (ht : 1 ≤ t) :
    bellmanLambda p q s₁ s₂ 1 ≤ bellmanLambda p q s₁ s₂ t := by
  have hq : 1 < q := h.1
  have hp : 1 < p := hq.trans h.2.1
  have hcont : ContinuousOn (bellmanLambda p q s₁ s₂) (Set.Ici 1) := by
    have hfun : bellmanLambda p q s₁ s₂ =
        fun u ↦ q * u ^ p - p * u ^ q * (s₁ / s₂) + (p - q) * s₁ :=
      funext (bellmanLambda_def p q s₁ s₂)
    rw [hfun]
    exact Continuous.continuousOn <|
      (((Real.continuous_rpow_const (by linarith)).const_mul q).sub
        (((Real.continuous_rpow_const (by linarith)).const_mul p).mul_const (s₁ / s₂))).add
        continuous_const
  have hmono : MonotoneOn (bellmanLambda p q s₁ s₂) (Set.Ici 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 1)
      (f' := fun u ↦ p * q * u ^ (q - 1) * (u ^ (p - q) - s₁ / s₂)) hcont ?_ ?_
    · intro u hu
      rw [interior_Ici] at hu
      exact (hasDerivAt_bellmanLambda_t h.1 h.2.1 (lt_trans zero_lt_one hu)).hasDerivWithinAt
    · intro u hu
      rw [interior_Ici] at hu
      have hu0 : 0 < u := lt_trans zero_lt_one hu
      have hdiff := t_rpow_sub_s1_div_s2_pos h hu.le
      have hq0 : 0 < q := by linarith [h.1]
      have hp0 : 0 < p := by linarith [h.1, h.2.1]
      exact (mul_pos (mul_pos (mul_pos hp0 hq0) (Real.rpow_pos_of_pos hu0 _)) hdiff).le
  exact hmono Set.self_mem_Ici ht ht

/-- Positivity $\lambda(t) > 0$ for $t \ge 1$ on `InHalfDomain`. -/
theorem bellmanLambda_pos {p q s₁ s₂ t : ℝ} (h : InHalfDomain p q s₁ s₂) (ht : 1 ≤ t) :
    0 < bellmanLambda p q s₁ s₂ t :=
  lt_of_lt_of_le (bellmanLambda_one_pos h) (bellmanLambda_ge_one h ht)

/-! ### Auxiliary ratio $\tau(s_1, s_2, t)$ -/

/-- The auxiliary ratio
$\tau(s_1, s_2, t) = \frac{p - q}{p} \frac{t^p - s_1}{t^{p - q} - s_1 / s_2}$. -/
noncomputable def bellmanTauVal (p q s₁ s₂ t : ℝ) : ℝ :=
  ((p - q) / p) * ((t ^ p - s₁) / (t ^ (p - q) - s₁ / s₂))

/-- Definitional formula for `bellmanTauVal`. -/
theorem bellmanTauVal_def (p q s₁ s₂ t : ℝ) :
    bellmanTauVal p q s₁ s₂ t =
      ((p - q) / p) * ((t ^ p - s₁) / (t ^ (p - q) - s₁ / s₂)) := by
  rfl

/-- On `InHalfDomain`, $\tau(s_1, s_2, 1) \in (0, 1)$. -/
theorem bellmanTauVal_one_mem_Ioo {p q s₁ s₂ : ℝ} (h : InHalfDomain p q s₁ s₂) :
    bellmanTauVal p q s₁ s₂ 1 ∈ Set.Ioo 0 1 := by
  have hp0 : 0 < p := by linarith [h.1, h.2.1]
  have hpq : 0 < p - q := sub_pos.mpr h.2.1
  have hden : 0 < (1 : ℝ) ^ (p - q) - s₁ / s₂ := t_rpow_sub_s1_div_s2_pos h le_rfl
  have hnum : 0 < (1 : ℝ) ^ p - s₁ := t_rpow_sub_s1_pos h le_rfl
  refine ⟨?_, ?_⟩
  · rw [bellmanTauVal_def]
    exact mul_pos (div_pos hpq hp0) (div_pos hnum hden)
  · rw [bellmanTauVal_def, ← sub_pos]
    have hlam : 0 < bellmanLambda p q s₁ s₂ 1 := bellmanLambda_one_pos h
    have hden' : 0 < 1 - s₁ / s₂ := by simpa only [Real.one_rpow] using hden
    have heq : 1 - ((p - q) / p) * (((1 : ℝ) ^ p - s₁) / ((1 : ℝ) ^ (p - q) - s₁ / s₂)) =
        bellmanLambda p q s₁ s₂ 1 / (p * (1 - s₁ / s₂)) := by
      rw [bellmanLambda_def]
      simp only [Real.one_rpow, mul_one]
      have hp_ne : p ≠ 0 := hp0.ne'
      have hden_ne : 1 - s₁ / s₂ ≠ 0 := hden'.ne'
      field_simp
      ring
    rw [heq]
    exact div_pos hlam (mul_pos hp0 hden')

/-- Derivative of $t \mapsto \tau(s_1, s_2, t)$ for $t \ge 1$ on `InHalfDomain`. -/
theorem hasDerivAt_bellmanTauVal_t {p q s₁ s₂ t : ℝ} (h : InHalfDomain p q s₁ s₂) (ht : 1 ≤ t) :
    HasDerivAt (bellmanTauVal p q s₁ s₂)
      (((p - q) / p) * t ^ (p - q - 1) * bellmanLambda p q s₁ s₂ t /
        (t ^ (p - q) - s₁ / s₂) ^ 2) t := by
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hden_pos : 0 < t ^ (p - q) - s₁ / s₂ := t_rpow_sub_s1_div_s2_pos h ht
  have hnum : HasDerivAt (fun u : ℝ ↦ u ^ p - s₁) (p * t ^ (p - 1)) t :=
    (Real.hasDerivAt_rpow_const (Or.inl ht0.ne')).sub_const s₁
  have hden : HasDerivAt (fun u : ℝ ↦ u ^ (p - q) - s₁ / s₂) ((p - q) * t ^ (p - q - 1)) t :=
    (Real.hasDerivAt_rpow_const (Or.inl ht0.ne')).sub_const (s₁ / s₂)
  have hdiv := (hnum.div hden hden_pos.ne').const_mul ((p - q) / p)
  have hfun : bellmanTauVal p q s₁ s₂ =
      fun u ↦ ((p - q) / p) * ((u ^ p - s₁) / (u ^ (p - q) - s₁ / s₂)) :=
    funext (bellmanTauVal_def p q s₁ s₂)
  rw [hfun]
  have hpow1 : t ^ (p - 1) = t ^ (p - q - 1) * t ^ q := by
    rw [← Real.rpow_add ht0]
    ring_nf
  have hpow2 : t ^ q * t ^ (p - q) = t ^ p := by
    rw [← Real.rpow_add ht0]
    ring_nf
  convert hdiv using 1
  rw [bellmanLambda_def, hpow1]
  have hp0 : p ≠ 0 := by linarith [h.1, h.2.1]
  have hden_ne : t ^ (p - q) - s₁ / s₂ ≠ 0 := hden_pos.ne'
  field_simp
  rw [show p * t ^ q * (t ^ (p - q) - s₁ / s₂) = p * (t ^ p - t ^ q * (s₁ / s₂)) by
    rw [mul_sub, mul_assoc, hpow2]; ring]
  ring

/-- Continuity of $t \mapsto \tau(s_1, s_2, t)$ on $[1, \infty)$ for `InHalfDomain`. -/
theorem continuousOn_bellmanTauVal_t {p q s₁ s₂ : ℝ} (h : InHalfDomain p q s₁ s₂) :
    ContinuousOn (bellmanTauVal p q s₁ s₂) (Set.Ici 1) := by
  have hp : 1 < p := h.1.trans h.2.1
  have hpq : 0 ≤ p - q := sub_nonneg.mpr h.2.1.le
  have hfun : bellmanTauVal p q s₁ s₂ =
      fun u ↦ ((p - q) / p) * ((u ^ p - s₁) / (u ^ (p - q) - s₁ / s₂)) :=
    funext (bellmanTauVal_def p q s₁ s₂)
  rw [hfun]
  refine ContinuousOn.const_mul ?_ ((p - q) / p)
  refine ContinuousOn.div ?_ ?_ ?_
  · exact ((Real.continuous_rpow_const (by linarith)).sub continuous_const).continuousOn
  · exact ((Real.continuous_rpow_const hpq).sub continuous_const).continuousOn
  · intro t ht
    exact (t_rpow_sub_s1_div_s2_pos h ht).ne'

/-- Strict monotonicity of $t \mapsto \tau(s_1, s_2, t)$ on $[1, \infty)$ for `InHalfDomain`. -/
theorem strictMonoOn_bellmanTauVal_t {p q s₁ s₂ : ℝ} (h : InHalfDomain p q s₁ s₂) :
    StrictMonoOn (bellmanTauVal p q s₁ s₂) (Set.Ici 1) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 1)
    (f' := fun t ↦ ((p - q) / p) * t ^ (p - q - 1) * bellmanLambda p q s₁ s₂ t /
      (t ^ (p - q) - s₁ / s₂) ^ 2)
    (continuousOn_bellmanTauVal_t h) ?_ ?_
  · intro t ht
    rw [interior_Ici] at ht
    exact (hasDerivAt_bellmanTauVal_t h ht.le).hasDerivWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    have ht1 : 1 ≤ t := ht.le
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
    have hp0 : 0 < p := by linarith [h.1, h.2.1]
    have hpq : 0 < p - q := sub_pos.mpr h.2.1
    have hlam : 0 < bellmanLambda p q s₁ s₂ t := bellmanLambda_pos h ht1
    have hden : 0 < t ^ (p - q) - s₁ / s₂ := t_rpow_sub_s1_div_s2_pos h ht1
    positivity

/-- At $T_1 = (1 + p / (p - q))^{1 / q}$, we have $1 < T_1$ and $\tau(s_1, s_2, T_1) > 1$
on `InHalfDomain`. -/
theorem bellmanTauVal_upper_gt_one {p q s₁ s₂ : ℝ} (h : InHalfDomain p q s₁ s₂) :
    let T₁ := (1 + p / (p - q)) ^ (1 / q)
    1 < T₁ ∧ 1 < bellmanTauVal p q s₁ s₂ T₁ := by
  intro T₁
  have hq0 : 0 < q := by linarith [h.1]
  have hp0 : 0 < p := by linarith [h.1, h.2.1]
  have hpq : 0 < p - q := sub_pos.mpr h.2.1
  have hbase : 1 < 1 + p / (p - q) := by
    linarith [div_pos hp0 hpq]
  have hT₁ : 1 < T₁ := Real.one_lt_rpow hbase (one_div_pos.mpr hq0)
  have hT₁_pos : 0 < T₁ := lt_trans zero_lt_one hT₁
  have hT₁q : T₁ ^ q = 1 + p / (p - q) := by
    dsimp [T₁]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hq0.ne', Real.rpow_one]
  have hT₁p : T₁ ^ p = T₁ ^ (p - q) * T₁ ^ q :=
    (rpow_sub_rpow_eq (a := p) (b := q) hT₁_pos).trans (mul_comm _ _)
  have hpsi : ((p - q) / p) * T₁ ^ p - T₁ ^ (p - q) = ((p - q) / p) * T₁ ^ (p - q) := by
    rw [hT₁p, hT₁q]
    have hp_ne : p ≠ 0 := hp0.ne'
    have hpq_ne : p - q ≠ 0 := hpq.ne'
    field_simp
    ring
  have hpsi_pos : 0 < ((p - q) / p) * T₁ ^ p - T₁ ^ (p - q) := by
    rw [hpsi]
    exact mul_pos (div_pos hpq hp0) (Real.rpow_pos_of_pos hT₁_pos _)
  have hcoeff_neg : ((p - q) / p - 1 / s₂) * s₁ < 0 := by
    have h1 : (p - q) / p < 1 := by
      rw [div_lt_one hp0]
      linarith
    have h2 : 1 < 1 / s₂ := (one_lt_div h.2.2.1).mpr h.2.2.2.1
    have hsub : (p - q) / p - 1 / s₂ < 0 := by linarith
    exact mul_neg_of_neg_of_pos hsub h.2.2.2.2.1
  have hden : 0 < T₁ ^ (p - q) - s₁ / s₂ := t_rpow_sub_s1_div_s2_pos h hT₁.le
  refine ⟨hT₁, ?_⟩
  rw [bellmanTauVal_def, ← sub_pos]
  have hdiff : ((p - q) / p) * ((T₁ ^ p - s₁) / (T₁ ^ (p - q) - s₁ / s₂)) - 1 =
      ((((p - q) / p) * T₁ ^ p - T₁ ^ (p - q)) - ((p - q) / p - 1 / s₂) * s₁) /
        (T₁ ^ (p - q) - s₁ / s₂) := by
    refine (eq_div_iff hden.ne').mpr ?_
    have hden_ne : T₁ ^ (p - q) - s₁ / s₂ ≠ 0 := hden.ne'
    have hs₂_ne : s₂ ≠ 0 := h.2.2.1.ne'
    rw [sub_mul, one_mul, mul_assoc ((p - q) / p), div_mul_cancel₀ _ hden_ne]
    ring
  rw [hdiff]
  exact div_pos (by linarith) hden

/-- Derivative of $s_1 \mapsto \tau(s_1, s_2, t)$ for $t \ge 1$ on `InHalfDomain`. -/
theorem hasDerivAt_bellmanTauVal_s1 {p q s₁ s₂ t : ℝ} (h : InHalfDomain p q s₁ s₂) (ht : 1 ≤ t) :
    HasDerivAt (fun u ↦ bellmanTauVal p q u s₂ t)
      (((p - q) / p) * (t ^ p / s₂ - t ^ (p - q)) / (t ^ (p - q) - s₁ / s₂) ^ 2) s₁ := by
  have hden_pos : 0 < t ^ (p - q) - s₁ / s₂ := t_rpow_sub_s1_div_s2_pos h ht
  have hnum : HasDerivAt (fun u : ℝ ↦ t ^ p - u) (-1) s₁ := by
    convert (hasDerivAt_id s₁).neg.const_add (t ^ p) using 1
    ext u
    dsimp
    ring
  have hden : HasDerivAt (fun u : ℝ ↦ t ^ (p - q) - u / s₂) (-(1 / s₂)) s₁ := by
    convert ((hasDerivAt_id s₁).div_const s₂).neg.const_add (t ^ (p - q)) using 1
    ext u
    dsimp
    ring
  have hq := (hnum.div hden hden_pos.ne').const_mul ((p - q) / p)
  have hfun : (fun u ↦ bellmanTauVal p q u s₂ t) =
      fun u ↦ ((p - q) / p) * ((t ^ p - u) / (t ^ (p - q) - u / s₂)) :=
    funext fun u ↦ bellmanTauVal_def p q u s₂ t
  rw [hfun]
  convert hq using 1
  have hp0 : p ≠ 0 := by linarith [h.1, h.2.1]
  have hs₂0 : s₂ ≠ 0 := h.2.2.1.ne'
  have hden_ne : t ^ (p - q) - s₁ / s₂ ≠ 0 := hden_pos.ne'
  field_simp
  ring

/-! ### Upper threshold $t_{\max}(s_1, s_2)$ where $\tau = 1$ -/

private lemma bellmanTMax_exists {p q s₁ s₂ : ℝ} (h : InHalfDomain p q s₁ s₂) :
    ∃ t ∈ Set.Ioc 1 ((1 + p / (p - q)) ^ (1 / q)), bellmanTauVal p q s₁ s₂ t = 1 := by
  obtain ⟨hT₁, htau_gt⟩ := bellmanTauVal_upper_gt_one h
  have htau_1 := bellmanTauVal_one_mem_Ioo h
  have hcont : ContinuousOn (bellmanTauVal p q s₁ s₂) (Set.Icc 1 ((1 + p / (p - q)) ^ (1 / q))) :=
    (continuousOn_bellmanTauVal_t h).mono Set.Icc_subset_Ici_self
  have hmem : (1 : ℝ) ∈ Set.Icc (bellmanTauVal p q s₁ s₂ 1)
      (bellmanTauVal p q s₁ s₂ ((1 + p / (p - q)) ^ (1 / q))) :=
    ⟨htau_1.2.le, htau_gt.le⟩
  obtain ⟨t, ht_icc, hteq⟩ := intermediate_value_Icc hT₁.le hcont hmem
  have ht_ne1 : t ≠ 1 := by
    intro h1
    rw [h1] at hteq
    exact htau_1.2.ne hteq
  exact ⟨t, ⟨lt_of_le_of_ne ht_icc.1 ht_ne1.symm, ht_icc.2⟩, hteq⟩

/-- Upper threshold $t_{\max}(s_1, s_2) \in (1, (1 + p / (p - q))^{1 / q})$ satisfying
$\tau(s_1, s_2, t_{\max}) = 1$ on `InHalfDomain`, extended by $0$ elsewhere. -/
noncomputable def bellmanTMax (p q s₁ s₂ : ℝ) : ℝ := by
  classical
  exact if h : InHalfDomain p q s₁ s₂ then
    Classical.choose (bellmanTMax_exists h)
  else 0

/-- Specification of `bellmanTMax` on `InHalfDomain`. -/
theorem bellmanTMax_spec {p q s₁ s₂ : ℝ} (h : InHalfDomain p q s₁ s₂) :
    bellmanTMax p q s₁ s₂ ∈ Set.Ioo 1 ((1 + p / (p - q)) ^ (1 / q)) ∧
      bellmanTauVal p q s₁ s₂ (bellmanTMax p q s₁ s₂) = 1 := by
  classical
  have hch : bellmanTMax p q s₁ s₂ = Classical.choose (bellmanTMax_exists h) := by
    rw [bellmanTMax]
    split_ifs
    rfl
  obtain ⟨ht_ioc, hteq⟩ := Classical.choose_spec (bellmanTMax_exists h)
  rw [← hch] at ht_ioc hteq
  have hne_top : bellmanTMax p q s₁ s₂ ≠ (1 + p / (p - q)) ^ (1 / q) := by
    intro htop
    rw [htop] at hteq
    exact (bellmanTauVal_upper_gt_one h).2.ne' hteq
  exact ⟨⟨ht_ioc.1, lt_of_le_of_ne ht_ioc.2 hne_top⟩, hteq⟩

/-- Lower bound $1 < t_{\max}(s_1, s_2)$ on `InHalfDomain`. -/
theorem one_lt_bellmanTMax {p q s₁ s₂ : ℝ} (h : InHalfDomain p q s₁ s₂) :
    1 < bellmanTMax p q s₁ s₂ :=
  (bellmanTMax_spec h).1.1

/-- Upper bound $t_{\max}(s_1, s_2) < (1 + p / (p - q))^{1 / q}$ on `InHalfDomain`. -/
theorem bellmanTMax_lt_bound {p q s₁ s₂ : ℝ} (h : InHalfDomain p q s₁ s₂) :
    bellmanTMax p q s₁ s₂ < (1 + p / (p - q)) ^ (1 / q) :=
  (bellmanTMax_spec h).1.2

/-- Equation $\tau(s_1, s_2, t_{\max}(s_1, s_2)) = 1$ on `InHalfDomain`. -/
@[simp, grind =]
theorem bellmanTauVal_bellmanTMax {p q s₁ s₂ : ℝ} (h : InHalfDomain p q s₁ s₂) :
    bellmanTauVal p q s₁ s₂ (bellmanTMax p q s₁ s₂) = 1 :=
  (bellmanTMax_spec h).2

/-- Uniqueness characterization of `bellmanTMax`: any $t \ge 1$ with $\tau(s_1, s_2, t) = 1$
equals $t_{\max}(s_1, s_2)$. -/
theorem bellmanTMax_eq {p q s₁ s₂ t : ℝ} (h : InHalfDomain p q s₁ s₂) (ht : 1 ≤ t)
    (heq : bellmanTauVal p q s₁ s₂ t = 1) :
    t = bellmanTMax p q s₁ s₂ :=
  (strictMonoOn_bellmanTauVal_t h).injOn ht (one_lt_bellmanTMax h).le
    (heq.trans (bellmanTauVal_bellmanTMax h).symm)

/-- Equivalence $\tau(s_1, s_2, t) < 1 \iff t < t_{\max}(s_1, s_2)$ for $t \ge 1$ on
`InHalfDomain`. -/
theorem bellmanTauVal_lt_one_iff {p q s₁ s₂ t : ℝ} (h : InHalfDomain p q s₁ s₂) (ht : 1 ≤ t) :
    bellmanTauVal p q s₁ s₂ t < 1 ↔ t < bellmanTMax p q s₁ s₂ := by
  have hm := (strictMonoOn_bellmanTauVal_t h).lt_iff_lt ht (one_lt_bellmanTMax h).le
  simpa only [bellmanTauVal_bellmanTMax h] using hm

/-- For $t \in [1, t_{\max}(s_1, s_2))$ on `InHalfDomain`, $\tau(s_1, s_2, t) \in (0, 1)$. -/
theorem bellmanTauVal_mem_Ioo_of_mem_Ico {p q s₁ s₂ t : ℝ} (h : InHalfDomain p q s₁ s₂)
    (ht : t ∈ Set.Ico 1 (bellmanTMax p q s₁ s₂)) :
    bellmanTauVal p q s₁ s₂ t ∈ Set.Ioo 0 1 := by
  have h1 : 0 < bellmanTauVal p q s₁ s₂ 1 := (bellmanTauVal_one_mem_Ioo h).1
  have hle : bellmanTauVal p q s₁ s₂ 1 ≤ bellmanTauVal p q s₁ s₂ t :=
    (strictMonoOn_bellmanTauVal_t h).monotoneOn Set.self_mem_Ici ht.1 ht.1
  exact ⟨lt_of_lt_of_le h1 hle, (bellmanTauVal_lt_one_iff h ht.1).mpr ht.2⟩

/-- For $t \in [1, t_{\max}(s_1, s_2)]$ on `InHalfDomain`, $\tau(s_1, s_2, t) \in [0, 1]$. -/
theorem bellmanTauVal_mem_Icc_of_mem_Icc {p q s₁ s₂ t : ℝ} (h : InHalfDomain p q s₁ s₂)
    (ht : t ∈ Set.Icc 1 (bellmanTMax p q s₁ s₂)) :
    bellmanTauVal p q s₁ s₂ t ∈ Set.Icc 0 1 := by
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · rw [bellmanTauVal_bellmanTMax h]
    exact ⟨zero_le_one, le_rfl⟩
  · exact Set.Ioo_subset_Icc_self (bellmanTauVal_mem_Ioo_of_mem_Ico h ⟨ht.1, hlt⟩)

/-- Auxiliary function $\psi(t) = \frac{p - q}{p} t^p - t^{p - q}$. -/
noncomputable def bellmanPsi (p q t : ℝ) : ℝ :=
  ((p - q) / p) * t ^ p - t ^ (p - q)

/-- Definitional formula for `bellmanPsi`. -/
theorem bellmanPsi_def (p q t : ℝ) :
    bellmanPsi p q t = ((p - q) / p) * t ^ p - t ^ (p - q) := by
  rfl

/-- Equivalence $\tau(s_1, s_2, t) = 1 \iff \psi(t) = ((p - q) / p - 1 / s_2) s_1$ for $t \ge 1$ on
`InHalfDomain`. -/
theorem bellmanPsi_bellmanTauVal_eq_one_iff {p q s₁ s₂ t : ℝ}
    (h : InHalfDomain p q s₁ s₂) (ht : 1 ≤ t) :
    bellmanTauVal p q s₁ s₂ t = 1 ↔ bellmanPsi p q t = ((p - q) / p - 1 / s₂) * s₁ := by
  have hden_pos : 0 < t ^ (p - q) - s₁ / s₂ := t_rpow_sub_s1_div_s2_pos h ht
  have hs₂_ne : s₂ ≠ 0 := h.2.2.1.ne'
  have hring : ((p - q) / p - 1 / s₂) * s₁ = ((p - q) / p) * s₁ - s₁ / s₂ := by ring
  rw [bellmanTauVal_def, bellmanPsi_def]
  constructor
  · intro heq
    have hmul := congrArg (· * (t ^ (p - q) - s₁ / s₂)) heq
    rw [mul_assoc, div_mul_cancel₀ _ hden_pos.ne', one_mul] at hmul
    linarith
  · intro heq
    rw [← mul_div_assoc, div_eq_one_iff_eq hden_pos.ne']
    linarith

private lemma hasDerivAt_bellmanPsi {p q t : ℝ} (hq : 1 < q) (hqp : q < p) (ht : 0 < t) :
    HasDerivAt (bellmanPsi p q) ((p - q) * t ^ (p - q - 1) * (t ^ q - 1)) t := by
  have hp : 1 < p := hq.trans hqp
  have h1 : HasDerivAt (fun u : ℝ ↦ u ^ p) (p * t ^ (p - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have h2 : HasDerivAt (fun u : ℝ ↦ u ^ (p - q)) ((p - q) * t ^ (p - q - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have hpow : t ^ (p - 1) = t ^ (p - q - 1) * t ^ q := by rw [← Real.rpow_add ht]; ring_nf
  rw [show bellmanPsi p q = fun u ↦ ((p - q) / p) * u ^ p - u ^ (p - q) from
    funext (bellmanPsi_def p q)]
  convert (h1.const_mul ((p - q) / p)).sub h2 using 1
  have hp0 : p ≠ 0 := by linarith
  rw [hpow]
  field_simp

private lemma continuousOn_bellmanPsi {p q : ℝ} (hq : 1 < q) (hqp : q < p) :
    ContinuousOn (bellmanPsi p q) (Set.Ici 1) := by
  rw [show bellmanPsi p q = fun u ↦ ((p - q) / p) * u ^ p - u ^ (p - q) from
    funext (bellmanPsi_def p q)]
  exact Continuous.continuousOn <|
    ((Real.continuous_rpow_const (by linarith)).const_mul ((p - q) / p)).sub
      (Real.continuous_rpow_const (by linarith))

/-- Strict monotonicity of $\psi(t) = \frac{p - q}{p} t^p - t^{p - q}$ on $[1, \infty)$ for
$1 < q < p$. -/
theorem strictMonoOn_bellmanPsi {p q : ℝ} (hq : 1 < q) (hqp : q < p) :
    StrictMonoOn (bellmanPsi p q) (Set.Ici 1) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 1)
    (f' := fun t ↦ (p - q) * t ^ (p - q - 1) * (t ^ q - 1))
    (continuousOn_bellmanPsi hq hqp) ?_ ?_
  · intro t ht; rw [interior_Ici] at ht
    exact (hasDerivAt_bellmanPsi hq hqp (lt_trans zero_lt_one ht)).hasDerivWithinAt
  · intro t ht; rw [interior_Ici] at ht
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    have hq0 : 0 < q := by linarith
    have hpq : 0 < p - q := sub_pos.mpr hqp
    have htq : 0 < t ^ q - 1 := sub_pos.mpr (Real.one_lt_rpow ht hq0)
    positivity

private lemma coeff_psi_neg {p q s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₂0 : 0 < s₂) (hs₂1 : s₂ < 1) :
    (p - q) / p - 1 / s₂ < 0 := by
  have hp0 : 0 < p := by linarith
  have h1 : (p - q) / p < 1 := by rw [div_lt_one hp0]; linarith
  have h2 : 1 < 1 / s₂ := (one_lt_div hs₂0).mpr hs₂1
  linarith

/-- Strict antitone monotonicity of $s_1 \mapsto t_{\max}(s_1, s_2)$ on the half-domain. -/
theorem bellmanTMax_strictAntiOn_s1 {p q s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₂0 : 0 < s₂) (hs₂1 : s₂ < 1) :
    StrictAntiOn (fun s₁ ↦ bellmanTMax p q s₁ s₂) {s₁ | InHalfDomain p q s₁ s₂} := by
  intro s₁ hs₁ s₁' hs₁' hlt
  have h1 : InHalfDomain p q s₁ s₂ := hs₁
  have h2 : InHalfDomain p q s₁' s₂ := hs₁'
  have hpsi1 := (bellmanPsi_bellmanTauVal_eq_one_iff h1 (one_lt_bellmanTMax h1).le).mp
    (bellmanTauVal_bellmanTMax h1)
  have hpsi2 := (bellmanPsi_bellmanTauVal_eq_one_iff h2 (one_lt_bellmanTMax h2).le).mp
    (bellmanTauVal_bellmanTMax h2)
  have hlt_psi : bellmanPsi p q (bellmanTMax p q s₁' s₂) <
      bellmanPsi p q (bellmanTMax p q s₁ s₂) := by
    rw [hpsi1, hpsi2]
    exact mul_lt_mul_of_neg_left hlt (coeff_psi_neg hq hqp hs₂0 hs₂1)
  exact ((strictMonoOn_bellmanPsi hq hqp).lt_iff_lt (one_lt_bellmanTMax h2).le
    (one_lt_bellmanTMax h1).le).mp hlt_psi

/-- Continuity of $s_1 \mapsto t_{\max}(s_1, s_2)$ on the half-domain. -/
theorem continuousOn_bellmanTMax_s1 {p q s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₂0 : 0 < s₂) (hs₂1 : s₂ < 1) :
    ContinuousOn (fun s₁ ↦ bellmanTMax p q s₁ s₂) {s₁ | InHalfDomain p q s₁ s₂} := by
  let T₁ := (1 + p / (p - q)) ^ (1 / q)
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := by linarith
  have hpq : 0 < p - q := sub_pos.mpr hqp
  have hT₁ : 1 < T₁ := Real.one_lt_rpow (by linarith [div_pos hp0 hpq]) (one_div_pos.mpr hq0)
  have hmono : StrictMonoOn (bellmanPsi p q) (Set.Icc 1 T₁) :=
    (strictMonoOn_bellmanPsi hq hqp).mono Set.Icc_subset_Ici_self
  have hcont_psi : ContinuousOn (bellmanPsi p q) (Set.Icc 1 T₁) :=
    (continuousOn_bellmanPsi hq hqp).mono Set.Icc_subset_Ici_self
  have hmaps : Set.MapsTo (bellmanPsi p q) (Set.Icc 1 T₁)
      (Set.Icc (bellmanPsi p q 1) (bellmanPsi p q T₁)) := fun t ht ↦
    ⟨hmono.monotoneOn (Set.left_mem_Icc.mpr hT₁.le) ht ht.1,
     hmono.monotoneOn ht (Set.right_mem_Icc.mpr hT₁.le) ht.2⟩
  let e : Set.Icc 1 T₁ ≃ Set.Icc (bellmanPsi p q 1) (bellmanPsi p q T₁) :=
    Equiv.ofBijective (fun t ↦ ⟨bellmanPsi p q t.1, hmaps t.2⟩)
      ⟨fun a b hab ↦ Subtype.ext (hmono.injOn a.2 b.2 (congrArg Subtype.val hab)),
       fun y ↦ let ⟨t, ht, hy⟩ :=
         intermediate_value_Icc hT₁.le hcont_psi y.2; ⟨⟨t, ht⟩, Subtype.ext hy⟩⟩
  have he : Continuous e := Continuous.subtype_mk
    (hcont_psi.comp_continuous continuous_subtype_val fun t ↦ t.2) _
  have : CompactSpace (Set.Icc 1 T₁) := isCompact_iff_compactSpace.mp isCompact_Icc
  let h := Continuous.homeoOfEquivCompactToT2 he
  let rhs : ℝ → ℝ := fun s₁ ↦ ((p - q) / p - 1 / s₂) * s₁
  have hrhs_mem : ∀ s₁ ∈ {s₁ | InHalfDomain p q s₁ s₂},
      rhs s₁ ∈ Set.Icc (bellmanPsi p q 1) (bellmanPsi p q T₁) := by
    intro s₁ hs₁
    have heq := (bellmanPsi_bellmanTauVal_eq_one_iff hs₁ (one_lt_bellmanTMax hs₁).le).mp
      (bellmanTauVal_bellmanTMax hs₁)
    dsimp [rhs]; rw [← heq]
    exact hmaps ⟨(one_lt_bellmanTMax hs₁).le, (bellmanTMax_lt_bound hs₁).le⟩
  let f : {s₁ | InHalfDomain p q s₁ s₂} → Set.Icc (bellmanPsi p q 1) (bellmanPsi p q T₁) :=
    fun s₁ ↦ ⟨rhs s₁.1, hrhs_mem s₁.1 s₁.2⟩
  have hf : Continuous f := Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) _
  rw [continuousOn_iff_continuous_domRestrict]
  have hsub : {s₁ | InHalfDomain p q s₁ s₂}.domRestrict (fun s₁ ↦ bellmanTMax p q s₁ s₂) =
      fun s₁ ↦ (h.symm (f s₁)).1 := by
    ext s₁
    have hs₁ := s₁.2
    have ht_icc : bellmanTMax p q s₁.1 s₂ ∈ Set.Icc 1 T₁ :=
      ⟨(one_lt_bellmanTMax hs₁).le, (bellmanTMax_lt_bound hs₁).le⟩
    have heq : h ⟨bellmanTMax p q s₁.1 s₂, ht_icc⟩ = f s₁ := by
      ext
      exact (bellmanPsi_bellmanTauVal_eq_one_iff hs₁ (one_lt_bellmanTMax hs₁).le).mp
        (bellmanTauVal_bellmanTMax hs₁)
    simpa only [Set.domRestrict_apply] using
      congrArg Subtype.val ((h.symm_apply_apply ⟨bellmanTMax p q s₁.1 s₂, ht_icc⟩).symm.trans
        (congrArg h.symm heq))
  rw [hsub]
  exact continuous_subtype_val.comp (h.symm.continuous.comp hf)

/-- Derivative of $s_1 \mapsto t_{\max}(s_1, s_2)$ on the interior
$0 < s_1 < s_2^{(p - 1) / (q - 1)}$, proved strictly negative. -/
theorem hasDerivAt_bellmanTMax_s1 {p q s₁ s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₂0 : 0 < s₂) (hs₂1 : s₂ < 1) (hs₁0 : 0 < s₁) (hs₁_lt : s₁ < s₂ ^ ((p - 1) / (q - 1))) :
    let t := bellmanTMax p q s₁ s₂
    let d := ((p - q) / p - 1 / s₂) / ((p - q) * t ^ (p - q - 1) * (t ^ q - 1))
    HasDerivAt (fun u ↦ bellmanTMax p q u s₂) d s₁ ∧ d < 0 := by
  intro t d
  have hdom : InHalfDomain p q s₁ s₂ := ⟨hq, hqp, hs₂0, hs₂1, hs₁0, hs₁_lt.le⟩
  have hc : (p - q) / p - 1 / s₂ < 0 := coeff_psi_neg hq hqp hs₂0 hs₂1
  have ht1 : 1 < t := one_lt_bellmanTMax hdom
  have hq0 : 0 < q := by linarith
  have hpq : 0 < p - q := sub_pos.mpr hqp
  have hpsi'_pos : 0 < (p - q) * t ^ (p - q - 1) * (t ^ q - 1) := by
    have ht0 : 0 < t := zero_lt_one.trans ht1
    have htq : 0 < t ^ q - 1 := sub_pos.mpr (Real.one_lt_rpow ht1 hq0)
    positivity
  have hcont : ContinuousAt (fun u ↦ bellmanTMax p q u s₂) s₁ :=
    (continuousOn_bellmanTMax_s1 hq hqp hs₂0 hs₂1).continuousAt
      (Filter.mem_of_superset (Ioo_mem_nhds hs₁0 hs₁_lt) fun _ hu ↦
        ⟨hq, hqp, hs₂0, hs₂1, hu.1, hu.2.le⟩)
  let c : ℝ := (p - q) / p - 1 / s₂
  have hf : HasDerivAt (fun z ↦ (1 / c) * bellmanPsi p q z)
      ((1 / c) * ((p - q) * t ^ (p - q - 1) * (t ^ q - 1))) t :=
    (hasDerivAt_bellmanPsi hq hqp (zero_lt_one.trans ht1)).const_mul (1 / c)
  have hf_ne : (1 / c) * ((p - q) * t ^ (p - q - 1) * (t ^ q - 1)) ≠ 0 :=
    mul_ne_zero (one_div_ne_zero hc.ne) hpsi'_pos.ne'
  have hinv : ∀ᶠ u in nhds s₁, (1 / c) * bellmanPsi p q (bellmanTMax p q u s₂) = u := by
    refine Filter.eventually_of_mem (Ioo_mem_nhds hs₁0 hs₁_lt) fun u hu ↦ ?_
    have hu_dom : InHalfDomain p q u s₂ := ⟨hq, hqp, hs₂0, hs₂1, hu.1, hu.2.le⟩
    rw [(bellmanPsi_bellmanTauVal_eq_one_iff hu_dom (one_lt_bellmanTMax hu_dom).le).mp
      (bellmanTauVal_bellmanTMax hu_dom), one_div, inv_mul_cancel_left₀ hc.ne]
  have hderiv := HasDerivAt.of_local_left_inverse hcont hf hf_ne hinv
  have hd_eq : (1 / c * ((p - q) * t ^ (p - q - 1) * (t ^ q - 1)))⁻¹ = d := by
    dsimp [d, c]; field_simp
  rw [hd_eq] at hderiv
  exact ⟨hderiv, div_neg_of_neg_of_pos hc hpsi'_pos⟩

end Papers.arxiv_2501_14235

end
