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

public import PaperLib.Analysis.Real.MelasRoot
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalities

/-!
# Melas Function $H_p$ and Its Inverse $\omega_p$

This module recalls the Melas function $H_p(z) = p z^{p - 1} - (p - 1) z^p$ and its inverse
$\omega_p : [0, 1] \to [1, p/(p - 1)]$ for $p > 1$ from `PaperLib.Analysis.Real.MelasRoot`, and
develops the mixed-exponent auxiliary estimates used for $1 < q < p$.

## Main declarations

* `melasH`: the Melas function $H_p(z) = p z^{p - 1} - (p - 1) z^p$, with `melasH_def`,
  `melasH_one`, `melasH_endpoint`, `melasH_endpoint_val`, and `melasH_endpoint_mem_Ioo`.
* `hasDerivAt_melasH`, `melasH_deriv_neg`, `strictAntiOn_melasH`, `continuousOn_melasH`,
  `mapsTo_melasH`, `surjOn_melasH`: analytic and monotonicity properties of $H_p$.
* `melasOmega`: the inverse $\omega_p = H_p^{-1} : [0, 1] \to [1, p / (p - 1)]$, with
  `melasOmega_mem_Icc`, `melasOmega_mem_Ioo`, `melasH_melasOmega`, `melasOmega_melasH`,
  `melasOmega_zero`, `melasOmega_one`, `melasOmega_pos`, `one_lt_melasOmega`,
  `melasOmega_lt_endpoint`, `melasOmega_le_endpoint`, `strictAntiOn_melasOmega`,
  `continuousOn_melasOmega`, `hasDerivAt_melasOmega`, `melasOmega_rpow_gt_self`,
  `melasOmega_lt_of_gt`, and `p_sub_p_sub_one_mul_melasOmega_pos`.
* `p_mul_rpow_sub_le_one`, `strictAntiOn_p_mul_rpow_sub`: monotonicity and upper bound for
  $p v^{q - 1} - (p - 1) v^q$ on $v \ge 1$.
* `melasPhi`, `strictMonoOn_melasPhi`, `two_lt_rpow_add_melasH`, `melasH_endpoint_rpow_ineq`,
  `melasH_curve_domain_bound`: auxiliary mixed-exponent estimates for $1 < q < p$.

## Source correspondence

Corresponds to the background definitions and auxiliary estimates for $H_p$, $\omega_p$, and
$\varphi_q$ in Sections 1 and 2 of `main.tex` (`arXiv:2501.14235`).
-/

public section

namespace Papers.arxiv_2501_14235

private lemma one_lt_div_sub_one {p : ℝ} (hp : 1 < p) : 1 < p / (p - 1) := by
  rw [one_lt_div (sub_pos.mpr hp)]
  linarith

private lemma endpoint_lt_endpoint {p q : ℝ} (hq : 1 < q) (hqp : q < p) :
    p / (p - 1) < q / (q - 1) := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma rpow_eq_rpow_sub_one_mul {x a : ℝ} (hx : 0 < x) :
    x ^ a = x ^ (a - 1) * x := by
  conv_lhs => rw [show a = (a - 1) + 1 by ring]
  rw [Real.rpow_add hx, Real.rpow_one]

private lemma hasDerivAt_p_mul_rpow_sub {p q z : ℝ} (hq : 1 < q) (hz : 0 < z) :
    HasDerivAt (fun x : ℝ ↦ p * x ^ (q - 1) - (p - 1) * x ^ q)
      (z ^ (q - 2) * (p * (q - 1) - (p - 1) * q * z)) z := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ (q - 1)) ((q - 1) * z ^ (q - 1 - 1)) z :=
    Real.hasDerivAt_rpow_const (Or.inl hz.ne')
  have h2 : HasDerivAt (fun x : ℝ ↦ x ^ q) (q * z ^ (q - 1)) z :=
    Real.hasDerivAt_rpow_const (Or.inr hq.le)
  have hpow : z ^ (q - 1) = z ^ (q - 2) * z := by
    simpa only [show q - 1 - 1 = q - 2 by ring] using rpow_eq_rpow_sub_one_mul (a := q - 1) hz
  convert (h1.const_mul p).sub (h2.const_mul (p - 1)) using 1
  rw [hpow, show q - 1 - 1 = q - 2 by ring]
  ring

/-- The Melas function $H_p(z) = p z^{p - 1} - (p - 1) z^p$. -/
public noncomputable abbrev melasH : ℝ → ℝ → ℝ := Real.melasFunc

/-- Definitional formula for `melasH`. -/
theorem melasH_def (p z : ℝ) : melasH p z = p * z ^ (p - 1) - (p - 1) * z ^ p :=
  Real.melasFunc_def p z

/-- Evaluation of $H_p$ at $z = 1$. -/
theorem melasH_one (p : ℝ) : melasH p 1 = 1 :=
  Real.melasFunc_one p

/-- Evaluation of $H_p$ at the right endpoint $z = p / (p - 1)$ for $p > 1$. -/
theorem melasH_endpoint {p : ℝ} (hp : 1 < p) : melasH p (p / (p - 1)) = 0 :=
  Real.melasFunc_conj hp

/-- Exact value of $H_q(p / (p - 1))$ when $1 < q < p$. -/
theorem melasH_endpoint_val {p q : ℝ} (hq : 1 < q) (hqp : q < p) :
    melasH q (p / (p - 1)) = ((p - q) / p) * (p / (p - 1)) ^ q := by
  have hp : 1 < p := hq.trans hqp
  have hp0 : p ≠ 0 := by linarith
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
  have hz : 0 < p / (p - 1) := div_pos (by linarith) (sub_pos.mpr hp)
  have hpow : (p / (p - 1)) ^ (q - 1) = (p / (p - 1)) ^ q * ((p - 1) / p) := by
    rw [rpow_eq_rpow_sub_one_mul (a := q) hz]
    field_simp
  rw [melasH_def, hpow]
  field_simp
  ring

/-- Global continuity of $H_p$ on $\mathbb{R}$ for $p > 1$. -/
theorem continuous_melasH {p : ℝ} (hp : 1 < p) : Continuous (melasH p) := by
  have hfun : melasH p = fun z : ℝ ↦ p * z ^ (p - 1) - (p - 1) * z ^ p :=
    funext (melasH_def p)
  rw [hfun]
  exact ((Real.continuous_rpow_const (by linarith)).const_mul p).sub
    ((Real.continuous_rpow_const (by linarith)).const_mul (p - 1))

/-- Continuity of $H_p$ on $[0, \infty)$ for $p > 1$. -/
theorem continuousOn_melasH {p : ℝ} (hp : 1 < p) : ContinuousOn (melasH p) (Set.Ici 0) :=
  Real.continuousOn_melasFunc_Ici hp

/-- Continuity of $H_p$ on $[1, p / (p - 1)]$ for $p > 1$. -/
theorem continuousOn_melasH_Icc {p : ℝ} (hp : 1 < p) :
    ContinuousOn (melasH p) (Set.Icc 1 (p / (p - 1))) :=
  (continuousOn_melasH hp).mono fun _ hz ↦ zero_le_one.trans hz.1

/-- Derivative of $H_p$ at $z > 0$. -/
theorem hasDerivAt_melasH {p z : ℝ} (hz : 0 < z) :
    HasDerivAt (melasH p) (p * (p - 1) * z ^ (p - 2) * (1 - z)) z :=
  Real.hasDerivAt_melasFunc p hz

/-- Negativity of the derivative expression of $H_p$ for $z > 1$ and $p > 1$. -/
theorem melasH_deriv_neg {p z : ℝ} (hp : 1 < p) (hz : 1 < z) :
    p * (p - 1) * z ^ (p - 2) * (1 - z) < 0 := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hz0 : 0 < z := by linarith
  have hpow : 0 < z ^ (p - 2) := Real.rpow_pos_of_pos hz0 _
  exact mul_neg_of_pos_of_neg (by positivity) (by linarith)

/-- Strict antitone monotonicity of $H_p$ on $[1, \infty)$ for $p > 1$. -/
theorem strictAntiOn_melasH_Ici {p : ℝ} (hp : 1 < p) :
    StrictAntiOn (melasH p) (Set.Ici 1) :=
  Real.strictAntiOn_melasFunc_Ici hp

/-- Strict antitone monotonicity of $H_p$ on $[1, p / (p - 1)]$ for $p > 1$. -/
theorem strictAntiOn_melasH {p : ℝ} (hp : 1 < p) :
    StrictAntiOn (melasH p) (Set.Icc 1 (p / (p - 1))) :=
  (strictAntiOn_melasH_Ici hp).mono Set.Icc_subset_Ici_self

/-- For $1 < q < p$, the value $H_q(p / (p - 1))$ lies in $(0, 1)$. -/
theorem melasH_endpoint_mem_Ioo {p q : ℝ} (hq : 1 < q) (hqp : q < p) :
    melasH q (p / (p - 1)) ∈ Set.Ioo 0 1 := by
  have hlt1 : 1 < p / (p - 1) := one_lt_div_sub_one (hq.trans hqp)
  have hlt2 : p / (p - 1) < q / (q - 1) := endpoint_lt_endpoint hq hqp
  have hanti := strictAntiOn_melasH hq
  have h1 : (1 : ℝ) ∈ Set.Icc 1 (q / (q - 1)) := ⟨le_rfl, (hlt1.trans hlt2).le⟩
  have hz : p / (p - 1) ∈ Set.Icc 1 (q / (q - 1)) := ⟨hlt1.le, hlt2.le⟩
  have hb : q / (q - 1) ∈ Set.Icc 1 (q / (q - 1)) := ⟨(one_lt_div_sub_one hq).le, le_rfl⟩
  exact ⟨by simpa only [melasH_endpoint hq] using hanti hz hb hlt2,
    by simpa only [melasH_one] using hanti h1 hz hlt1⟩

/-- $H_p$ maps $[1, p / (p - 1)]$ into $[0, 1]$ for $p > 1$. -/
theorem mapsTo_melasH {p : ℝ} (hp : 1 < p) :
    Set.MapsTo (melasH p) (Set.Icc 1 (p / (p - 1))) (Set.Icc 0 1) :=
  fun _ hz ↦ Real.melasFunc_mem_Icc hp hz

/-- $H_p$ maps $(1, p / (p - 1))$ into $(0, 1)$ for $p > 1$. -/
theorem mapsTo_melasH_Ioo {p : ℝ} (hp : 1 < p) :
    Set.MapsTo (melasH p) (Set.Ioo 1 (p / (p - 1))) (Set.Ioo 0 1) := by
  intro z hz
  have hlt : 1 < p / (p - 1) := one_lt_div_sub_one hp
  have hanti := strictAntiOn_melasH hp
  have hzcc : z ∈ Set.Icc 1 (p / (p - 1)) := Set.Ioo_subset_Icc_self hz
  have h1 : (1 : ℝ) ∈ Set.Icc 1 (p / (p - 1)) := ⟨le_rfl, hlt.le⟩
  have hb : p / (p - 1) ∈ Set.Icc 1 (p / (p - 1)) := ⟨hlt.le, le_rfl⟩
  exact ⟨by simpa only [melasH_endpoint hp] using hanti hzcc hb hz.2,
    by simpa only [melasH_one] using hanti h1 hzcc hz.1⟩

/-- $H_p$ surjects from $[1, p / (p - 1)]$ onto $[0, 1]$ for $p > 1$. -/
theorem surjOn_melasH {p : ℝ} (hp : 1 < p) :
    Set.SurjOn (melasH p) (Set.Icc 1 (p / (p - 1))) (Set.Icc 0 1) :=
  fun _ hs ↦ (Real.existsUnique_melasFunc_eq hp hs).exists

/-- $H_p$ surjects from $(1, p / (p - 1))$ onto $(0, 1)$ for $p > 1$. -/
theorem surjOn_melasH_Ioo {p : ℝ} (hp : 1 < p) :
    Set.SurjOn (melasH p) (Set.Ioo 1 (p / (p - 1))) (Set.Ioo 0 1) := by
  intro s hs
  obtain ⟨z, hz, rfl⟩ := surjOn_melasH hp (Set.Ioo_subset_Icc_self hs)
  refine ⟨z, ⟨lt_of_le_of_ne hz.1 ?_, lt_of_le_of_ne hz.2 ?_⟩, rfl⟩
  · intro h1; rw [← h1, melasH_one] at hs; exact hs.2.false
  · intro hb; rw [hb, melasH_endpoint hp] at hs; exact hs.1.false

/-- The image of $[1, p / (p - 1)]$ under $H_p$ is $[0, 1]$ for $p > 1$. -/
theorem image_melasH_Icc {p : ℝ} (hp : 1 < p) :
    melasH p '' Set.Icc 1 (p / (p - 1)) = Set.Icc 0 1 :=
  Set.Subset.antisymm (mapsTo_melasH hp).image_subset (surjOn_melasH hp)

/-- The image of $(1, p / (p - 1))$ under $H_p$ is $(0, 1)$ for $p > 1$. -/
theorem image_melasH_Ioo {p : ℝ} (hp : 1 < p) :
    melasH p '' Set.Ioo 1 (p / (p - 1)) = Set.Ioo 0 1 :=
  Set.Subset.antisymm (mapsTo_melasH_Ioo hp).image_subset (surjOn_melasH_Ioo hp)

/-- For $z > 1$ and $q > 1$, one has $H_q(z) < z^q$. -/
theorem melasH_lt_rpow {q z : ℝ} (hq : 1 < q) (hz : 1 < z) : melasH q z < z ^ q := by
  have hq0 : 0 < q := by linarith
  have hz0 : 0 < z := by linarith
  have hdiff : z ^ q - melasH q z = q * z ^ (q - 1) * (z - 1) := by
    rw [melasH_def, rpow_eq_rpow_sub_one_mul hz0]
    ring
  have hpos : 0 < q * z ^ (q - 1) * (z - 1) :=
    mul_pos (mul_pos hq0 (Real.rpow_pos_of_pos hz0 _)) (sub_pos.mpr hz)
  linarith

/-- The inverse Melas function $\omega_p = H_p^{-1} : [0, 1] \to [1, p / (p - 1)]$
for $p > 1$, extended by $0$ outside $[0, 1]$ or when $p \le 1$. -/
public noncomputable abbrev melasOmega : ℝ → ℝ → ℝ := Real.melasOmega

/-- For $p > 1$ and $s \in [0, 1]$, $\omega_p(s) \in [1, p / (p - 1)]$. -/
theorem melasOmega_mem_Icc {p s : ℝ} (hp : 1 < p) (hs : s ∈ Set.Icc 0 1) :
    melasOmega p s ∈ Set.Icc 1 (p / (p - 1)) :=
  Real.melasOmega_mem_Icc hp hs

/-- Right-inverse identity $H_p(\omega_p(s)) = s$ for $p > 1$ and $s \in [0, 1]$. -/
theorem melasH_melasOmega {p s : ℝ} (hp : 1 < p) (hs : s ∈ Set.Icc 0 1) :
    melasH p (melasOmega p s) = s :=
  Real.melasFunc_melasOmega hp hs

/-- Left-inverse identity $\omega_p(H_p(z)) = z$ for $p > 1$ and $z \in [1, p / (p - 1)]$. -/
theorem melasOmega_melasH {p z : ℝ} (hp : 1 < p) (hz : z ∈ Set.Icc 1 (p / (p - 1))) :
    melasOmega p (melasH p z) = z :=
  Real.melasOmega_melasFunc hp hz

/-- For $p > 1$ and $s \in (0, 1)$, $\omega_p(s) \in (1, p / (p - 1))$. -/
theorem melasOmega_mem_Ioo {p s : ℝ} (hp : 1 < p) (hs : s ∈ Set.Ioo 0 1) :
    melasOmega p s ∈ Set.Ioo 1 (p / (p - 1)) :=
  Real.melasOmega_mem_Ioo hp hs

/-- Evaluation of $\omega_p$ at $s = 0$ for $p > 1$. -/
theorem melasOmega_zero {p : ℝ} (hp : 1 < p) : melasOmega p 0 = p / (p - 1) :=
  Real.melasOmega_zero hp

/-- Evaluation of $\omega_p$ at $s = 1$ for $p > 1$. -/
theorem melasOmega_one {p : ℝ} (hp : 1 < p) : melasOmega p 1 = 1 :=
  Real.melasOmega_one hp

/-- Lower bound $1 \le \omega_p(s)$ for $p > 1$ and $s \in [0, 1]$. -/
theorem one_le_melasOmega {p s : ℝ} (hp : 1 < p) (hs : s ∈ Set.Icc 0 1) :
    1 ≤ melasOmega p s :=
  Real.one_le_melasOmega hp hs

/-- Positivity $\omega_p(s) > 0$ for $p > 1$ and $s \in [0, 1]$. -/
theorem melasOmega_pos {p s : ℝ} (hp : 1 < p) (hs : s ∈ Set.Icc 0 1) :
    0 < melasOmega p s :=
  zero_lt_one.trans_le (one_le_melasOmega hp hs)

/-- Strict lower bound $1 < \omega_p(s)$ for $p > 1$ and $s \in (0, 1)$. -/
theorem one_lt_melasOmega {p s : ℝ} (hp : 1 < p) (hs : s ∈ Set.Ioo 0 1) :
    1 < melasOmega p s :=
  (melasOmega_mem_Ioo hp hs).1

/-- Strict upper bound $\omega_p(s) < p / (p - 1)$ for $p > 1$ and $s \in (0, 1)$. -/
theorem melasOmega_lt_endpoint {p s : ℝ} (hp : 1 < p) (hs : s ∈ Set.Ioo 0 1) :
    melasOmega p s < p / (p - 1) :=
  (melasOmega_mem_Ioo hp hs).2

/-- Upper bound $\omega_p(s) \le p / (p - 1)$ for $p > 1$ and $s \in [0, 1]$. -/
theorem melasOmega_le_endpoint {p s : ℝ} (hp : 1 < p) (hs : s ∈ Set.Icc 0 1) :
    melasOmega p s ≤ p / (p - 1) :=
  Real.melasOmega_le_conj hp hs

/-- Strict antitone monotonicity of $\omega_p$ on $[0, 1]$ for $p > 1$. -/
theorem strictAntiOn_melasOmega {p : ℝ} (hp : 1 < p) :
    StrictAntiOn (melasOmega p) (Set.Icc 0 1) :=
  Real.strictAntiOn_melasOmega hp

/-- Continuity of $\omega_p$ on $[0, 1]$ for $p > 1$. -/
theorem continuousOn_melasOmega {p : ℝ} (hp : 1 < p) :
    ContinuousOn (melasOmega p) (Set.Icc 0 1) :=
  Real.continuousOn_melasOmega hp

/-- Derivative of $\omega_p$ at $\tau \in (0, 1)$ for $p > 1$. -/
theorem hasDerivAt_melasOmega {p τ : ℝ} (hp : 1 < p) (hτ : τ ∈ Set.Ioo 0 1) :
    HasDerivAt (melasOmega p)
      (1 / (p * (p - 1) * (melasOmega p τ) ^ (p - 2) * (1 - melasOmega p τ))) τ := by
  refine (Real.hasDerivAt_melasOmega hp hτ).congr_deriv ?_
  rw [one_div, ← inv_neg]
  congr 1
  ring

/-- For $q > 1$ and $s \in (0, 1)$, one has $s < \omega_q(s)^q$. -/
theorem melasOmega_rpow_gt_self {q s : ℝ} (hq : 1 < q) (hs : s ∈ Set.Ioo 0 1) :
    s < (melasOmega q s) ^ q := by
  have hlt := melasH_lt_rpow hq (one_lt_melasOmega hq hs)
  rwa [melasH_melasOmega hq (Set.Ioo_subset_Icc_self hs)] at hlt

private lemma melasOmega_melasH_endpoint {p q : ℝ} (hq : 1 < q) (hqp : q < p) :
    melasH q (p / (p - 1)) ∈ Set.Icc 0 1 ∧
      melasOmega q (melasH q (p / (p - 1))) = p / (p - 1) := by
  have hs0 : melasH q (p / (p - 1)) ∈ Set.Icc 0 1 :=
    Set.Ioo_subset_Icc_self (melasH_endpoint_mem_Ioo hq hqp)
  have hz0 : p / (p - 1) ∈ Set.Icc 1 (q / (q - 1)) :=
    ⟨(one_lt_div_sub_one (hq.trans hqp)).le, (endpoint_lt_endpoint hq hqp).le⟩
  exact ⟨hs0, melasOmega_melasH hq hz0⟩

/-- For $1 < q < p$ and $\tau \in [0, 1]$, $\omega_q(\tau) < p / (p - 1)$ holds if and only
if $H_q(p / (p - 1)) < \tau$. -/
theorem melasOmega_lt_endpoint_iff {p q τ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hτ : τ ∈ Set.Icc 0 1) :
    melasOmega q τ < p / (p - 1) ↔ melasH q (p / (p - 1)) < τ := by
  obtain ⟨hs0, hval⟩ := melasOmega_melasH_endpoint hq hqp
  simpa only [hval] using (strictAntiOn_melasOmega hq).lt_iff_gt hτ hs0

/-- For $1 < q < p$ and $\tau \in [0, 1]$, $\omega_q(\tau) \le p / (p - 1)$ holds if and only
if $H_q(p / (p - 1)) \le \tau$. -/
theorem melasOmega_le_endpoint_iff {p q τ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hτ : τ ∈ Set.Icc 0 1) :
    melasOmega q τ ≤ p / (p - 1) ↔ melasH q (p / (p - 1)) ≤ τ := by
  obtain ⟨hs0, hval⟩ := melasOmega_melasH_endpoint hq hqp
  simpa only [hval] using (strictAntiOn_melasOmega hq).le_iff_ge hτ hs0

/-- For $1 < q < p$ and $s \in (H_q(p / (p - 1)), 1)$, $\omega_q(s) < p / (p - 1)$. -/
theorem melasOmega_lt_of_gt {p q s : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs : s ∈ Set.Ioo (melasH q (p / (p - 1))) 1) :
    melasOmega q s < p / (p - 1) := by
  have hs0 : 0 < melasH q (p / (p - 1)) := (melasH_endpoint_mem_Ioo hq hqp).1
  exact (melasOmega_lt_endpoint_iff hq hqp ⟨(hs0.trans hs.1).le, hs.2.le⟩).mpr hs.1

/-- For $1 < q < p$ and $\tau \in [0, 1]$, $p \omega_q(\tau)^{q - 1} - (p - 1) \omega_q(\tau)^q > 0$
if and only if $H_q(p / (p - 1)) < \tau$. -/
theorem p_sub_p_sub_one_mul_melasOmega_pos {p q τ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hτ : τ ∈ Set.Icc 0 1) :
    0 < p * (melasOmega q τ) ^ (q - 1) - (p - 1) * (melasOmega q τ) ^ q ↔
      melasH q (p / (p - 1)) < τ := by
  have hp1 : 0 < p - 1 := sub_pos.mpr (hq.trans hqp)
  have hzpos : 0 < melasOmega q τ := melasOmega_pos hq hτ
  have hpow : (melasOmega q τ) ^ q = (melasOmega q τ) ^ (q - 1) * melasOmega q τ :=
    rpow_eq_rpow_sub_one_mul hzpos
  have hfac :
      p * (melasOmega q τ) ^ (q - 1) - (p - 1) * (melasOmega q τ) ^ q =
        (melasOmega q τ) ^ (q - 1) * (p - (p - 1) * melasOmega q τ) := by
    rw [hpow]
    ring
  rw [hfac, mul_pos_iff_of_pos_left (Real.rpow_pos_of_pos hzpos _), sub_pos, ← lt_div_iff₀' hp1]
  exact melasOmega_lt_endpoint_iff hq hqp hτ

/-- For $1 < q < p$ and $v \ge 1$, $p v^{q - 1} - (p - 1) v^q \le 1$. -/
theorem p_mul_rpow_sub_le_one {p q v : ℝ} (hq : 1 < q) (hqp : q < p) (hv : 1 ≤ v) :
    p * v ^ (q - 1) - (p - 1) * v ^ q ≤ 1 := by
  let g : ℝ → ℝ := fun x ↦ p * x ^ (q - 1) - (p - 1) * x ^ q
  have hanti : AntitoneOn g (Set.Ici 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 1)
      (f' := fun x ↦ x ^ (q - 2) * (p * (q - 1) - (p - 1) * q * x)) ?_ ?_ ?_
    · have hcont : Continuous g :=
        ((Real.continuous_rpow_const (by linarith)).const_mul p).sub
          ((Real.continuous_rpow_const (by linarith)).const_mul (p - 1))
      exact hcont.continuousOn
    · intro x hx
      rw [interior_Ici] at hx
      exact (hasDerivAt_p_mul_rpow_sub hq (by linarith [Set.mem_Ioi.mp hx])).hasDerivWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx1 : 1 < x := Set.mem_Ioi.mp hx
      have hx0 : 0 < x := by linarith
      have hpowpos : 0 ≤ x ^ (q - 2) := (Real.rpow_pos_of_pos hx0 _).le
      have hp1q : 0 < (p - 1) * q := by nlinarith
      have hlin : p * (q - 1) - (p - 1) * q * x ≤ 0 := by nlinarith
      exact mul_nonpos_of_nonneg_of_nonpos hpowpos hlin
  have hg1 : g 1 = 1 := by simp [g]
  calc
    p * v ^ (q - 1) - (p - 1) * v ^ q = g v := rfl
    _ ≤ g 1 := hanti Set.self_mem_Ici hv hv
    _ = 1 := hg1

/-- Strict antitone monotonicity of $v \mapsto p v^{q - 1} - (p - 1) v^q$ on $[1, \infty)$ for
$1 < q < p$. -/
theorem strictAntiOn_p_mul_rpow_sub {p q : ℝ} (hq : 1 < q) (hqp : q < p) :
    StrictAntiOn (fun v : ℝ ↦ p * v ^ (q - 1) - (p - 1) * v ^ q) (Set.Ici 1) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici 1)
    (f' := fun x ↦ x ^ (q - 2) * (p * (q - 1) - (p - 1) * q * x)) ?_ ?_ ?_
  · exact (((Real.continuous_rpow_const (by linarith)).const_mul p).sub
      ((Real.continuous_rpow_const (by linarith)).const_mul (p - 1))).continuousOn
  · intro x hx
    rw [interior_Ici] at hx
    exact (hasDerivAt_p_mul_rpow_sub hq (by linarith [Set.mem_Ioi.mp hx])).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx1 : 1 < x := Set.mem_Ioi.mp hx
    have hx0 : 0 < x := by linarith
    have hpowpos : 0 < x ^ (q - 2) := Real.rpow_pos_of_pos hx0 _
    have hp1q : 0 < (p - 1) * q := by nlinarith
    have hlin : p * (q - 1) - (p - 1) * q * x < 0 := by nlinarith
    exact mul_neg_of_pos_of_neg hpowpos hlin

/-- Auxiliary function $\varphi_q(x) = x^q / (x - 1)^{q - 1}$. -/
noncomputable def melasPhi (q x : ℝ) : ℝ :=
  x ^ q / (x - 1) ^ (q - 1)

/-- Definitional formula for `melasPhi`. -/
theorem melasPhi_def (q x : ℝ) :
    melasPhi q x = x ^ q / (x - 1) ^ (q - 1) := by
  rfl

/-- For $x > 1$, $\varphi_q(x) = (x - 1) (x / (x - 1))^q$. -/
theorem melasPhi_eq_sub_one_mul_rpow {q x : ℝ} (hx : 1 < x) :
    melasPhi q x = (x - 1) * (x / (x - 1)) ^ q := by
  have hx0 : 0 ≤ x := by linarith
  have hx1 : 0 < x - 1 := sub_pos.mpr hx
  have hpow : (x - 1) ^ q = (x - 1) ^ (q - 1) * (x - 1) := rpow_eq_rpow_sub_one_mul hx1
  rw [melasPhi_def, Real.div_rpow hx0 hx1.le, hpow]
  have hne : (x - 1) ^ (q - 1) ≠ 0 := (Real.rpow_pos_of_pos hx1 _).ne'
  have hx1_ne : x - 1 ≠ 0 := hx1.ne'
  field_simp

/-- Derivative of $\varphi_q$ at $x > 1$. -/
theorem hasDerivAt_melasPhi {q x : ℝ} (hx : 1 < x) :
    HasDerivAt (melasPhi q) (x ^ (q - 1) * (x - q) / (x - 1) ^ q) x := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x - 1 := sub_pos.mpr hx
  have hnum : HasDerivAt (fun u : ℝ ↦ u ^ q) (q * x ^ (q - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx0.ne')
  have hden : HasDerivAt (fun u : ℝ ↦ (u - 1) ^ (q - 1))
      ((q - 1) * (x - 1) ^ (q - 2)) x := by
    have hcomp := (Real.hasDerivAt_rpow_const (p := q - 1) (Or.inl hx1.ne')).comp x
      ((hasDerivAt_id x).sub_const 1)
    convert hcomp using 1
    · rfl
    · rw [mul_one, show q - 1 - 1 = q - 2 by ring]
  have hq := hnum.div hden (Real.rpow_pos_of_pos hx1 _).ne'
  have hfun : melasPhi q = fun u : ℝ ↦ u ^ q / (u - 1) ^ (q - 1) :=
    funext (melasPhi_def q)
  rw [hfun]
  convert hq using 1
  have hxp : x ^ q = x ^ (q - 1) * x := rpow_eq_rpow_sub_one_mul hx0
  have hx1p : (x - 1) ^ (q - 1) = (x - 1) ^ (q - 2) * (x - 1) :=
    by simpa only [show q - 1 - 1 = q - 2 by ring] using
      rpow_eq_rpow_sub_one_mul (a := q - 1) hx1
  have hden2 : ((x - 1) ^ (q - 1)) ^ 2 = (x - 1) ^ (q - 2) * (x - 1) ^ q := by
    rw [← Real.rpow_natCast ((x - 1) ^ (q - 1)) 2, ← Real.rpow_mul hx1.le, ← Real.rpow_add hx1]
    congr 1
    norm_num
    ring
  rw [hden2, hxp, hx1p]
  have h1 : (x - 1) ^ (q - 2) ≠ 0 := (Real.rpow_pos_of_pos hx1 _).ne'
  have h2 : (x - 1) ^ q ≠ 0 := (Real.rpow_pos_of_pos hx1 _).ne'
  field_simp
  ring

/-- Strict monotonicity of $\varphi_q$ on $[q, \infty)$ for $q > 1$. -/
theorem strictMonoOn_melasPhi {q : ℝ} (hq : 1 < q) :
    StrictMonoOn (melasPhi q) (Set.Ici q) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici q)
    (f' := fun x ↦ x ^ (q - 1) * (x - q) / (x - 1) ^ q) ?_ ?_ ?_
  · have hcont : ContinuousOn (melasPhi q) (Set.Ioi 1) := by
      have hfun : melasPhi q = fun u : ℝ ↦ u ^ q / (u - 1) ^ (q - 1) :=
        funext (melasPhi_def q)
      rw [hfun]
      refine ContinuousOn.div (Real.continuous_rpow_const (by linarith)).continuousOn
        ((Real.continuous_rpow_const (by linarith)).comp
          (continuous_id.sub continuous_const)).continuousOn ?_
      intro x hx
      exact (Real.rpow_pos_of_pos (sub_pos.mpr hx) _).ne'
    exact hcont.mono fun x hx ↦ lt_of_lt_of_le hq hx
  · intro x hx
    rw [interior_Ici] at hx
    exact (hasDerivAt_melasPhi (lt_trans hq hx)).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hxq : 0 < x - q := sub_pos.mpr hx
    have hx0 : 0 < x := by linarith
    have hx1 : 0 < x - 1 := by linarith
    positivity

/-- For $q > 1$ and $z \in (1, q / (q - 1))$, we have $2 < z^q + H_q(z)$. -/
theorem two_lt_rpow_add_melasH {q z : ℝ} (hq : 1 < q) (hz : z ∈ Set.Ioo 1 (q / (q - 1))) :
    2 < z ^ q + melasH q z := by
  let f : ℝ → ℝ := fun x ↦ x ^ q + melasH q x
  let f' : ℝ → ℝ := fun x ↦ q * x ^ (q - 2) * ((q - 1) - (q - 2) * x)
  have hmono : StrictMonoOn f (Set.Icc 1 (q / (q - 1))) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 1 (q / (q - 1))) (f' := f') ?_ ?_ ?_
    · exact ((Real.continuous_rpow_const (by linarith)).add (continuous_melasH hq)).continuousOn
    · intro x hx
      rw [interior_Icc] at hx
      have hx0 : 0 < x := lt_trans zero_lt_one hx.1
      have h1 : HasDerivAt (fun u : ℝ ↦ u ^ q) (q * x ^ (q - 1)) x :=
        Real.hasDerivAt_rpow_const (Or.inl hx0.ne')
      have h2 := hasDerivAt_melasH (p := q) hx0
      have hpow : x ^ (q - 1) = x ^ (q - 2) * x := by
        simpa only [show q - 1 - 1 = q - 2 by ring] using
          rpow_eq_rpow_sub_one_mul (a := q - 1) hx0
      convert (h1.add h2).hasDerivWithinAt using 1
      dsimp [f']
      rw [hpow]
      ring
    · intro x hx
      rw [interior_Icc] at hx
      have hx0 : 0 < x := lt_trans zero_lt_one hx.1
      have hq0 : 0 < q := by linarith
      have hq1 : 0 < q - 1 := sub_pos.mpr hq
      have hfac : 0 < q * x ^ (q - 2) := mul_pos hq0 (Real.rpow_pos_of_pos hx0 _)
      have hlin : 0 < (q - 1) - (q - 2) * x := by
        rcases le_or_gt q 2 with hq2 | hq2
        · have hnonpos : (q - 2) * x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hx0.le
          linarith
        · have hlt : (q - 2) * x < (q - 2) * (q / (q - 1)) :=
            mul_lt_mul_of_pos_left hx.2 (by linarith)
          have hid : (q - 1) - (q - 2) * (q / (q - 1)) = 1 / (q - 1) := by
            field_simp
            ring
          linarith [one_div_pos.mpr hq1]
      exact mul_pos hfac hlin
  have h1 : (1 : ℝ) ∈ Set.Icc 1 (q / (q - 1)) := ⟨le_rfl, (one_lt_div_sub_one hq).le⟩
  have hf1 : f 1 = 2 := by
    simp [f]
    ring
  simpa only [f, hf1] using hmono h1 (Set.Ioo_subset_Icc_self hz) hz.1

/-- For $1 < q < p$ and $z \in (1, q / (q - 1))$,
$z^q - H_q(z) < \frac{p - 1}{q - 1}((p / (p - 1))^q - H_q(z))$. -/
theorem melasH_endpoint_rpow_ineq {p q z : ℝ} (hq : 1 < q) (hqp : q < p)
    (hz : z ∈ Set.Ioo 1 (q / (q - 1))) :
    z ^ q - melasH q z < ((p - 1) / (q - 1)) * ((p / (p - 1)) ^ q - melasH q z) := by
  have hp : 1 < p := hq.trans hqp
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hpq : 0 < p - q := sub_pos.mpr hqp
  let r : ℝ := p / (p - 1)
  let k : ℝ → ℝ := fun x ↦ (p - 1) * r ^ q - (p - q) * melasH q x - (q - 1) * x ^ q
  let k' : ℝ → ℝ := fun x ↦ q * (q - 1) * x ^ (q - 2) * ((p - q - 1) * x - (p - q))
  have hk_cont : Continuous k :=
    (continuous_const.sub ((continuous_melasH hq).const_mul (p - q))).sub
      ((Real.continuous_rpow_const (by linarith)).const_mul (q - 1))
  have hk_deriv : ∀ x : ℝ, 0 < x → HasDerivAt k (k' x) x := by
    intro x hx0
    have h1 := (hasDerivAt_melasH (p := q) hx0).const_mul (p - q)
    have h2 := (Real.hasDerivAt_rpow_const (p := q) (Or.inl hx0.ne')).const_mul (q - 1)
    have hpow : x ^ (q - 1) = x ^ (q - 2) * x := by
      simpa only [show q - 1 - 1 = q - 2 by ring] using
        rpow_eq_rpow_sub_one_mul (a := q - 1) hx0
    convert ((h1.const_sub ((p - 1) * r ^ q)).sub h2) using 1
    dsimp [k']
    rw [hpow]
    ring
  have hphi_p : (p - 1) * r ^ q = melasPhi q p :=
    (melasPhi_eq_sub_one_mul_rpow hp).symm
  have hk_pos : 0 < k z := by
    rcases le_or_gt p (2 * q) with hp2q | hp2q
    · have hanti : StrictAntiOn k (Set.Icc 1 (q / (q - 1))) := by
        refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc 1 (q / (q - 1))) (f' := k')
          hk_cont.continuousOn ?_ ?_
        · intro x hx
          rw [interior_Icc] at hx
          exact (hk_deriv x (lt_trans zero_lt_one hx.1)).hasDerivWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          have hx0 : 0 < x := lt_trans zero_lt_one hx.1
          have hfac : 0 < q * (q - 1) * x ^ (q - 2) :=
            mul_pos (mul_pos hq0 hq1) (Real.rpow_pos_of_pos hx0 _)
          have hlin : (p - q - 1) * x - (p - q) < 0 := by
            rcases le_or_gt (p - q - 1) 0 with hneg | hpos
            · have hmul : (p - q - 1) * x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg hx0.le
              linarith
            · have hmul : (p - q - 1) * x < (p - q - 1) * (q / (q - 1)) :=
                mul_lt_mul_of_pos_left hx.2 hpos
              have hle : (p - q - 1) * (q / (q - 1)) ≤ p - q := by
                rw [mul_div_assoc', div_le_iff₀ hq1]
                nlinarith
              linarith
          exact mul_neg_of_pos_of_neg hfac hlin
      have htop : q / (q - 1) ∈ Set.Icc 1 (q / (q - 1)) := ⟨(one_lt_div_sub_one hq).le, le_rfl⟩
      have hkz : k (q / (q - 1)) < k z := hanti (Set.Ioo_subset_Icc_self hz) htop hz.2
      have hkt : k (q / (q - 1)) = melasPhi q p - melasPhi q q := by
        dsimp [k]
        rw [melasH_endpoint hq, hphi_p, melasPhi_eq_sub_one_mul_rpow hq]
        ring
      have hphi_lt : melasPhi q q < melasPhi q p :=
        strictMonoOn_melasPhi hq (Set.self_mem_Ici) hqp.le hqp
      linarith
    · have hpq1 : 0 < p - q - 1 := by linarith
      let z₀ : ℝ := (p - q) / (p - q - 1)
      have hz₀_gt1 : 1 < z₀ := by
        dsimp [z₀]
        rw [one_lt_div hpq1]
        linarith
      have hz₀_lt : z₀ < q / (q - 1) := by
        dsimp [z₀]
        rw [div_lt_div_iff₀ hpq1 hq1]
        nlinarith
      have hanti : AntitoneOn k (Set.Icc 1 z₀) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 1 z₀) (f' := k')
          hk_cont.continuousOn ?_ ?_
        · intro x hx
          rw [interior_Icc] at hx
          exact (hk_deriv x (lt_trans zero_lt_one hx.1)).hasDerivWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          have hx0 : 0 < x := lt_trans zero_lt_one hx.1
          have hfac : 0 ≤ q * (q - 1) * x ^ (q - 2) :=
            (mul_pos (mul_pos hq0 hq1) (Real.rpow_pos_of_pos hx0 _)).le
          have hlin : (p - q - 1) * x - (p - q) ≤ 0 := by
            have hmul : (p - q - 1) * x ≤ (p - q - 1) * z₀ :=
              mul_le_mul_of_nonneg_left hx.2.le hpq1.le
            have hid : (p - q - 1) * z₀ = p - q := by
              dsimp [z₀]
              field_simp [hpq1.ne']
            linarith
          exact mul_nonpos_of_nonneg_of_nonpos hfac hlin
      have hmono : MonotoneOn k (Set.Icc z₀ (q / (q - 1))) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc z₀ (q / (q - 1))) (f' := k')
          hk_cont.continuousOn ?_ ?_
        · intro x hx
          rw [interior_Icc] at hx
          exact (hk_deriv x (lt_trans zero_lt_one (lt_trans hz₀_gt1 hx.1))).hasDerivWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          have hx0 : 0 < x := lt_trans zero_lt_one (lt_trans hz₀_gt1 hx.1)
          have hfac : 0 ≤ q * (q - 1) * x ^ (q - 2) :=
            (mul_pos (mul_pos hq0 hq1) (Real.rpow_pos_of_pos hx0 _)).le
          have hlin : 0 ≤ (p - q - 1) * x - (p - q) := by
            have hmul : (p - q - 1) * z₀ ≤ (p - q - 1) * x :=
              mul_le_mul_of_nonneg_left hx.1.le hpq1.le
            have hid : (p - q - 1) * z₀ = p - q := by
              dsimp [z₀]
              field_simp [hpq1.ne']
            linarith
          exact mul_nonneg hfac hlin
      have hkz_ge : k z₀ ≤ k z := by
        rcases le_or_gt z z₀ with hle | hlt
        · exact hanti ⟨hz.1.le, hle⟩ ⟨hz₀_gt1.le, le_rfl⟩ hle
        · exact hmono ⟨le_rfl, hz₀_lt.le⟩ ⟨hlt.le, hz.2.le⟩ hlt.le
      have hz₀_pow : z₀ ^ q = z₀ ^ (q - 1) * z₀ :=
        rpow_eq_rpow_sub_one_mul (lt_trans zero_lt_one hz₀_gt1)
      have hkz₀ : k z₀ = melasPhi q p - melasPhi q (p - q) := by
        have hsub_id : (p - q) * melasH q z₀ + (q - 1) * z₀ ^ q = (p - q) * z₀ ^ (q - 1) := by
          rw [melasH_def, hz₀_pow]
          have hmul_z₀ : (p - q - 1) * z₀ = p - q := by
            dsimp [z₀]
            field_simp [hpq1.ne']
          calc
            (p - q) * (q * z₀ ^ (q - 1) - (q - 1) * (z₀ ^ (q - 1) * z₀)) +
                (q - 1) * (z₀ ^ (q - 1) * z₀)
                = z₀ ^ (q - 1) * ((p - q) * q - (q - 1) * ((p - q - 1) * z₀)) := by ring
            _ = z₀ ^ (q - 1) * ((p - q) * q - (q - 1) * (p - q)) := by rw [hmul_z₀]
            _ = (p - q) * z₀ ^ (q - 1) := by ring
        have hphi_pq : (p - q) * z₀ ^ (q - 1) = melasPhi q (p - q) := by
          rw [melasPhi_def]
          have heq : z₀ = (p - q) / (p - q - 1) := rfl
          rw [heq, Real.div_rpow hpq.le hpq1.le]
          have hpow1 : (p - q) ^ q = (p - q) ^ (q - 1) * (p - q) := rpow_eq_rpow_sub_one_mul hpq
          rw [hpow1]
          ring
        dsimp [k]
        rw [hphi_p]
        linarith
      have hphi_lt : melasPhi q (p - q) < melasPhi q p :=
        strictMonoOn_melasPhi hq (by linarith : q ≤ p - q) (by linarith : q ≤ p) (by linarith)
      linarith
  rw [div_mul_eq_mul_div, lt_div_iff₀ hq1]
  dsimp [k, r] at hk_pos
  linarith

/-- For $1 < q < p$ and $z \in (1, p / (p - 1))$, $H_p(z) < H_q(z)^{(p - 1) / (q - 1)}$. -/
theorem melasH_curve_domain_bound {p q z : ℝ} (hq : 1 < q) (hqp : q < p)
    (hz : z ∈ Set.Ioo 1 (p / (p - 1))) :
    melasH p z < (melasH q z) ^ ((p - 1) / (q - 1)) := by
  have hp : 1 < p := hq.trans hqp
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hpq : 0 < p - q := sub_pos.mpr hqp
  have hz0 : 0 < z := lt_trans zero_lt_one hz.1
  let c : ℝ := 1 - 1 / z
  have hc_pos : 0 < c := by
    dsimp [c]
    rw [sub_pos, div_lt_one hz0]
    exact hz.1
  have hc_lt : c < 1 / p := by
    dsimp [c]
    have hp_lt : (p - 1) / p < 1 / z := by
      rw [div_lt_div_iff₀ (by linarith) hz0]
      have := (lt_div_iff₀ hp1).mp hz.2
      linarith
    linarith [show 1 - (p - 1) / p = 1 / p by field_simp [show p ≠ 0 by linarith]; ring]
  have h1mc : 0 < 1 - c := by
    have : 1 - c = 1 / z := by dsimp [c]; ring
    rw [this]
    exact one_div_pos.mpr hz0
  have h1pc : 0 < 1 - p * c := by
    have hmul : p * c < p * (1 / p) := mul_lt_mul_of_pos_left hc_lt (by linarith)
    rw [mul_one_div_cancel (by linarith)] at hmul
    linarith
  have h1qc : 0 < 1 - q * c := by
    have hmul : q * c < p * c := mul_lt_mul_of_pos_right hqp hc_pos
    linarith
  have hne : 1 - p * c ≠ 1 - c := by nlinarith
  let w₁ : ℝ := (q - 1) / (p - 1)
  let w₂ : ℝ := (p - q) / (p - 1)
  have hw₁ : 0 < w₁ := div_pos hq1 hp1
  have hw₂ : 0 < w₂ := div_pos hpq hp1
  have hw : w₁ + w₂ = 1 := by
    dsimp [w₁, w₂]
    field_simp [hp1.ne']
    ring
  have hamgm : (1 - p * c) ^ w₁ * (1 - c) ^ w₂ < w₁ * (1 - p * c) + w₂ * (1 - c) :=
    (Real.geom_mean_lt_arith_mean2_weighted_iff_of_pos hw₁ hw₂ h1pc.le h1mc.le hw).mpr hne
  have harith : w₁ * (1 - p * c) + w₂ * (1 - c) = 1 - q * c := by
    dsimp [w₁, w₂]
    field_simp [hp1.ne']
    ring
  rw [harith] at hamgm
  have hHp : melasH p z = z ^ p * (1 - p * c) := by
    rw [melasH_def, rpow_eq_rpow_sub_one_mul (a := p) hz0]
    dsimp [c]
    field_simp [hz0.ne']
    ring
  have hHq : melasH q z = z ^ q * (1 - q * c) := by
    rw [melasH_def, rpow_eq_rpow_sub_one_mul (a := q) hz0]
    dsimp [c]
    field_simp [hz0.ne']
    ring
  have hpow_lhs : (melasH p z) ^ w₁ =
      (1 - p * c) ^ w₁ * (1 - c) ^ w₂ * z ^ q := by
    rw [hHp, Real.mul_rpow (Real.rpow_pos_of_pos hz0 _).le h1pc.le, ← Real.rpow_mul hz0.le]
    have h1mc_eq : (1 - c) ^ w₂ = z ^ (-w₂) := by
      have : 1 - c = z⁻¹ := by
        dsimp [c]
        field_simp [hz0.ne']
        ring
      rw [this, Real.inv_rpow hz0.le, Real.rpow_neg hz0.le]
    rw [h1mc_eq, mul_assoc ((1 - p * c) ^ w₁), ← Real.rpow_add hz0]
    have hexp : p * w₁ = -w₂ + q := by
      dsimp [w₁, w₂]
      field_simp [hp1.ne']
      ring
    rw [hexp]
    ring
  have hlt_q : (melasH p z) ^ w₁ < melasH q z := by
    rw [hpow_lhs, hHq, mul_comm (z ^ q)]
    exact mul_lt_mul_of_pos_right hamgm (Real.rpow_pos_of_pos hz0 _)
  have hHp_pos : 0 < melasH p z := by
    rw [hHp]
    exact mul_pos (Real.rpow_pos_of_pos hz0 _) h1pc
  have hexp_inv : w₁ * ((p - 1) / (q - 1)) = 1 := by
    dsimp [w₁]
    field_simp [hq1.ne', hp1.ne']
  calc
    melasH p z = ((melasH p z) ^ w₁) ^ ((p - 1) / (q - 1)) := by
      rw [← Real.rpow_mul hHp_pos.le, hexp_inv, Real.rpow_one]
    _ < (melasH q z) ^ ((p - 1) / (q - 1)) :=
      Real.rpow_lt_rpow (Real.rpow_pos_of_pos hHp_pos _).le hlt_q (div_pos hp1 hq1)

end Papers.arxiv_2501_14235

end
