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

public import Papers.arxiv_2501_14235.ImplicitConstant
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Implicit Equation, Existence, Uniqueness, and Bounds for $t(s_1, s_2)$

This module formulates the implicit equation defining $t(s_1, s_2)$ on `InImplicitDomain`,
proves endpoint estimates at $t = 1$, $t = p / (p - 1)$, and $t = t_{\max}(s_1, s_2)$,
establishes strict monotonicity of the left-hand side on the positive region, and constructs the
unique solution `tBellman` together with `bellmanTau`.

## Main declarations

* `bellmanImplicitLHS`, `bellmanImplicitRHS`, `bellmanImplicitEq`: the implicit equation
  $q(p \omega_q(\tau)^{q - 1} - (p - 1) \omega_q(\tau)^q)(t^{p - q} - s_1 / s_2)
  = (p - q) s_1 \alpha(s_2)$.
* `bellmanImplicitLHS_bellmanTMax_gt_iff`, `bellmanImplicitEq_bellmanTMax_of_eq`: exact
  threshold characterization at $t_{\max}(s_1, s_2)$ in terms of $s_1 < s_1^{(0)}$.
* `bellmanImplicitLHS_one_lt`, `bellmanImplicitLHS_endpoint_gt`,
  `bellmanImplicitLHS_strictMonoOn`: boundary comparisons and strict monotonicity.
* `tBellman`, `bellmanTau`: the unique solution $t(s_1, s_2) \in (1, \min(p / (p - 1),
  t_{\max}(s_1, s_2)))$ and associated ratio $\tau(s_1, s_2) \in (H_q(p / (p - 1)), 1)$.

## Source correspondence

Corresponds to Section 2 (`sec:3`, equation `eq:3p2` and the domain bounds around `eq:3p1`
and line 304) of `main.tex` (`arXiv:2501.14235v1`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2501_14235

private lemma rpow_eq_rpow_sub_one_mul_self {x q : ℝ} (hx : 0 < x) :
    x ^ q = x ^ (q - 1) * x := by
  conv_lhs => rw [show q = (q - 1) + 1 by ring]
  rw [Real.rpow_add hx, Real.rpow_one]

/-- Left-hand side of the implicit equation defining $t(s_1, s_2)$:
$q (p \omega_q(\tau)^{q - 1} - (p - 1) \omega_q(\tau)^q) (t^{p - q} - s_1 / s_2)$ where
$\tau = \tau(s_1, s_2, t)$. -/
noncomputable def bellmanImplicitLHS (p q s₁ s₂ t : ℝ) : ℝ :=
  let τ := bellmanTauVal p q s₁ s₂ t
  q * (p * (melasOmega q τ) ^ (q - 1) - (p - 1) * (melasOmega q τ) ^ q) *
    (t ^ (p - q) - s₁ / s₂)

/-- Definitional formula for `bellmanImplicitLHS`. -/
theorem bellmanImplicitLHS_def (p q s₁ s₂ t : ℝ) :
    bellmanImplicitLHS p q s₁ s₂ t =
      q * (p * (melasOmega q (bellmanTauVal p q s₁ s₂ t)) ^ (q - 1) -
        (p - 1) * (melasOmega q (bellmanTauVal p q s₁ s₂ t)) ^ q) *
        (t ^ (p - q) - s₁ / s₂) := by
  rfl

/-- Right-hand side $(p - q) s_1 \alpha(s_2)$ of the implicit equation defining $t(s_1, s_2)$. -/
noncomputable def bellmanImplicitRHS (p q s₁ s₂ : ℝ) : ℝ :=
  (p - q) * s₁ * bellmanAlpha q s₂

/-- Definitional formula for `bellmanImplicitRHS`. -/
theorem bellmanImplicitRHS_def (p q s₁ s₂ : ℝ) :
    bellmanImplicitRHS p q s₁ s₂ = (p - q) * s₁ * bellmanAlpha q s₂ := by
  rfl

/-- Positivity of `bellmanImplicitRHS` on `InHalfDomain`. -/
theorem bellmanImplicitRHS_pos {p q s₁ s₂ : ℝ} (h : InHalfDomain p q s₁ s₂) :
    0 < bellmanImplicitRHS p q s₁ s₂ := by
  obtain ⟨hq, hqp, hs₂0, hs₂1, hs₁0, _⟩ := (inHalfDomain_iff p q s₁ s₂).mp h
  rw [bellmanImplicitRHS_def]
  exact mul_pos (mul_pos (sub_pos.mpr hqp) hs₁0) (bellmanAlpha_pos hq ⟨hs₂0, hs₂1⟩)

/-- The implicit equation defining $t(s_1, s_2)$:
$q (p \omega_q(\tau)^{q - 1} - (p - 1) \omega_q(\tau)^q) (t^{p - q} - s_1 / s_2)
  = (p - q) s_1 \alpha(s_2)$. -/
def bellmanImplicitEq (p q s₁ s₂ t : ℝ) : Prop :=
  bellmanImplicitLHS p q s₁ s₂ t = bellmanImplicitRHS p q s₁ s₂

/-- Characterization of `bellmanImplicitEq`. -/
theorem bellmanImplicitEq_iff (p q s₁ s₂ t : ℝ) :
    bellmanImplicitEq p q s₁ s₂ t ↔
      bellmanImplicitLHS p q s₁ s₂ t = bellmanImplicitRHS p q s₁ s₂ :=
  Iff.rfl

/-- At $t_{\max}(s_1, s_2)$ on `InHalfDomain`, `bellmanImplicitLHS` simplifies to
$q (t_{\max}^{p - q} - s_1 / s_2)$. -/
theorem bellmanImplicitLHS_bellmanTMax {p q s₁ s₂ : ℝ} (h : InHalfDomain p q s₁ s₂) :
    bellmanImplicitLHS p q s₁ s₂ (bellmanTMax p q s₁ s₂) =
      q * ((bellmanTMax p q s₁ s₂) ^ (p - q) - s₁ / s₂) := by
  obtain ⟨hq, _⟩ := (inHalfDomain_iff p q s₁ s₂).mp h
  rw [bellmanImplicitLHS_def, bellmanTauVal_bellmanTMax h, melasOmega_one hq]
  simp only [Real.one_rpow, mul_one]
  ring

private lemma bellmanA_B_pos_lt {p q s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₂ : s₂ ∈ Set.Ioo 0 1) :
    let A := 1 / s₂ + ((p - q) / q) * bellmanAlpha q s₂
    let B := 1 + (p / q) * bellmanAlpha q s₂
    1 < A ∧ A < B ∧ bellmanH p q s₂ = A ^ p / B ^ (p - q) := by
  intro A B
  have hq0 : 0 < q := by linarith
  have hpq : 0 < p - q := sub_pos.mpr hqp
  have hα : 0 < bellmanAlpha q s₂ := bellmanAlpha_pos hq hs₂
  have hs₂_gt1 : 1 < 1 / s₂ := (one_lt_div hs₂.1).mpr hs₂.2
  have hA1 : 1 < A := by dsimp [A]; nlinarith [div_pos hpq hq0]
  have hω : 1 < (melasOmega q s₂) ^ q := Real.one_lt_rpow (one_lt_melasOmega hq hs₂) hq0
  have hα_gt : 1 / s₂ - 1 < bellmanAlpha q s₂ := by
    rw [bellmanAlpha_def]
    linarith [(div_lt_div_iff_of_pos_right hs₂.1).mpr hω]
  have hAB : A < B := by
    have hdiff : B - A = 1 - 1 / s₂ + bellmanAlpha q s₂ := by
      dsimp [A, B]; field_simp [hq0.ne', hs₂.1.ne']; ring
    linarith
  exact ⟨hA1, hAB, bellmanH_def p q s₂⟩

private lemma bellmanTMax_rpow_vs_bellmanS1Zero_aux {p q s₁ s₂ A B : ℝ}
    (h : InHalfDomain p q s₁ s₂)
    (hA1 : 1 < A) (hAB : A < B) (hHeq : bellmanH p q s₂ = A ^ p / B ^ (p - q)) :
    (s₁ < bellmanS1Zero p q s₂ ↔ (s₁ * A) ^ p < (s₁ * B) ^ (p - q)) ∧
      (s₁ = bellmanS1Zero p q s₂ ↔ (s₁ * A) ^ p = (s₁ * B) ^ (p - q)) := by
  obtain ⟨hq, hqp, hs₂0, hs₂1, hs₁0, _⟩ := (inHalfDomain_iff p q s₁ s₂).mp h
  have hq0 : 0 < q := by linarith
  have hA0 : 0 < A := zero_lt_one.trans hA1
  have hB0 : 0 < B := hA0.trans hAB
  have hs₁₀_pos : 0 < bellmanS1Zero p q s₂ := bellmanS1Zero_pos hq hqp ⟨hs₂0, hs₂1⟩
  have hs₁₀_pow : (bellmanS1Zero p q s₂) ^ q = B ^ (p - q) / A ^ p := by
    rw [bellmanS1Zero_def, ← Real.rpow_mul (one_div_pos.mpr (bellmanH_pos hq hqp ⟨hs₂0, hs₂1⟩)).le,
      one_div_mul_cancel hq0.ne', Real.rpow_one, hHeq, one_div_div]
  have hmulA : s₁ ^ (p - q) * (s₁ ^ q * A ^ p) = (s₁ * A) ^ p := by
    rw [Real.mul_rpow hs₁0.le hA0.le, ← mul_assoc, ← Real.rpow_add hs₁0,
      show p - q + q = p by ring]
  have hmulB : s₁ ^ (p - q) * B ^ (p - q) = (s₁ * B) ^ (p - q) :=
    (Real.mul_rpow hs₁0.le hB0.le).symm
  refine ⟨?_, ?_⟩
  · rw [← Real.rpow_lt_rpow_iff hs₁0.le hs₁₀_pos.le hq0, hs₁₀_pow,
      lt_div_iff₀ (Real.rpow_pos_of_pos hA0 p), ← hmulA, ← hmulB]
    exact (mul_lt_mul_iff_right₀ (Real.rpow_pos_of_pos hs₁0 (p - q))).symm
  · rw [← Real.rpow_left_inj hs₁0.le hs₁₀_pos.le hq0.ne', hs₁₀_pow,
      eq_div_iff (Real.rpow_pos_of_pos hA0 p).ne', ← hmulA, ← hmulB]
    exact (mul_right_inj' (Real.rpow_pos_of_pos hs₁0 (p - q)).ne').symm

private lemma bellmanTMax_rpow_vs_bellmanS1Zero {p q s₁ s₂ : ℝ} (h : InHalfDomain p q s₁ s₂) :
    let A := 1 / s₂ + ((p - q) / q) * bellmanAlpha q s₂
    (s₁ * A < (bellmanTMax p q s₁ s₂) ^ (p - q) ↔ s₁ < bellmanS1Zero p q s₂) ∧
      (s₁ * A = (bellmanTMax p q s₁ s₂) ^ (p - q) ↔ s₁ = bellmanS1Zero p q s₂) := by
  intro A
  obtain ⟨hq, hqp, hs₂0, hs₂1, hs₁0, _⟩ := (inHalfDomain_iff p q s₁ s₂).mp h
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := by linarith
  have hpq : 0 < p - q := sub_pos.mpr hqp
  let B := 1 + (p / q) * bellmanAlpha q s₂
  obtain ⟨hA1, hAB, hHeq⟩ := bellmanA_B_pos_lt hq hqp ⟨hs₂0, hs₂1⟩
  have hA0 : 0 < A := zero_lt_one.trans hA1
  have hB0 : 0 < B := hA0.trans hAB
  obtain ⟨hs₁_lt_iff, hs₁_eq_iff⟩ :=
    bellmanTMax_rpow_vs_bellmanS1Zero_aux h hA1 hAB hHeq
  have htmax1 : 1 < bellmanTMax p q s₁ s₂ := one_lt_bellmanTMax h
  have hpsi_tmax :
      bellmanPsi p q (bellmanTMax p q s₁ s₂) = ((p - q) / p) * (s₁ * B) - s₁ * A := by
    rw [(bellmanPsi_bellmanTauVal_eq_one_iff h htmax1.le).mp (bellmanTauVal_bellmanTMax h)]
    dsimp [A, B]; field_simp [hp0.ne', hq0.ne']; ring
  rcases le_or_gt (s₁ * A) 1 with hs₁A_le | hs₁A_gt
  · have ht_gt : s₁ * A < (bellmanTMax p q s₁ s₂) ^ (p - q) :=
      lt_of_le_of_lt hs₁A_le (Real.one_lt_rpow htmax1 hpq)
    have hpow_lt : (s₁ * A) ^ p < (s₁ * B) ^ (p - q) := by
      have hs₁A_pos : 0 < s₁ * A := mul_pos hs₁0 hA0
      have h1 : (s₁ * A) ^ q * A ^ (p - q) < 1 * B ^ (p - q) := by
        have hle1 : (s₁ * A) ^ q ≤ 1 := Real.rpow_le_one hs₁A_pos.le hs₁A_le hq0.le
        have hlt2 : A ^ (p - q) < B ^ (p - q) := Real.rpow_lt_rpow hA0.le hAB hpq
        nlinarith [Real.rpow_pos_of_pos hs₁A_pos q, Real.rpow_pos_of_pos hA0 (p - q)]
      have hlhs : (s₁ * A) ^ p = s₁ ^ (p - q) * ((s₁ * A) ^ q * A ^ (p - q)) := by
        rw [Real.mul_rpow hs₁0.le hA0.le, Real.mul_rpow hs₁0.le hA0.le, ← mul_assoc,
          ← mul_assoc (s₁ ^ (p - q)), ← Real.rpow_add hs₁0, show p - q + q = p by ring,
          mul_assoc (s₁ ^ p), ← Real.rpow_add hA0, show q + (p - q) = p by ring]
      have hrhs : (s₁ * B) ^ (p - q) = s₁ ^ (p - q) * (1 * B ^ (p - q)) := by
        rw [one_mul, Real.mul_rpow hs₁0.le hB0.le]
      rw [hlhs, hrhs]
      exact mul_lt_mul_of_pos_left h1 (Real.rpow_pos_of_pos hs₁0 (p - q))
    have hs₁_lt : s₁ < bellmanS1Zero p q s₂ := hs₁_lt_iff.mpr hpow_lt
    exact ⟨⟨fun _ ↦ hs₁_lt, fun _ ↦ ht_gt⟩,
      ⟨fun heq ↦ absurd heq ht_gt.ne, fun heq ↦ absurd heq hs₁_lt.ne⟩⟩
  · let t₀ : ℝ := (s₁ * A) ^ (1 / (p - q))
    have ht₀1 : 1 < t₀ := Real.one_lt_rpow hs₁A_gt (one_div_pos.mpr hpq)
    have ht₀_pow : t₀ ^ (p - q) = s₁ * A := by
      dsimp [t₀]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hpq.ne', Real.rpow_one]
    have hpsi_t₀ : bellmanPsi p q t₀ = ((p - q) / p) * (s₁ * A) ^ (p / (p - q)) - s₁ * A := by
      rw [bellmanPsi_def, ht₀_pow]; dsimp [t₀]
      rw [← Real.rpow_mul (by positivity), one_div_mul_eq_div]
    have hid : ((s₁ * A) ^ (p / (p - q))) ^ (p - q) = (s₁ * A) ^ p := by
      rw [← Real.rpow_mul (by positivity), div_mul_cancel₀ _ hpq.ne']
    have hpow_lt_iff :
        (s₁ * A) ^ (p / (p - q)) < s₁ * B ↔ (s₁ * A) ^ p < (s₁ * B) ^ (p - q) := by
      rw [← hid]
      exact (Real.rpow_lt_rpow_iff (by positivity) (by positivity) hpq).symm
    have hpow_eq_iff :
        (s₁ * A) ^ (p / (p - q)) = s₁ * B ↔ (s₁ * A) ^ p = (s₁ * B) ^ (p - q) := by
      rw [← hid]
      exact (Real.rpow_left_inj (by positivity) (by positivity) hpq.ne').symm
    have ht_lt_iff : s₁ * A < (bellmanTMax p q s₁ s₂) ^ (p - q) ↔ t₀ < bellmanTMax p q s₁ s₂ := by
      rw [← ht₀_pow]
      exact Real.rpow_lt_rpow_iff (by linarith) (by linarith) hpq
    have ht_eq_iff : s₁ * A = (bellmanTMax p q s₁ s₂) ^ (p - q) ↔ t₀ = bellmanTMax p q s₁ s₂ := by
      rw [← ht₀_pow]
      exact Real.rpow_left_inj (by linarith) (by linarith) hpq.ne'
    have hc : 0 < (p - q) / p := div_pos hpq hp0
    constructor
    · rw [ht_lt_iff, hs₁_lt_iff, ← hpow_lt_iff,
        ← (strictMonoOn_bellmanPsi hq hqp).lt_iff_lt ht₀1.le htmax1.le, hpsi_t₀, hpsi_tmax]
      exact (sub_lt_sub_iff_right (s₁ * A)).trans (mul_lt_mul_iff_right₀ hc)
    · rw [ht_eq_iff, hs₁_eq_iff, ← hpow_eq_iff,
        ← (strictMonoOn_bellmanPsi hq hqp).injOn.eq_iff ht₀1.le htmax1.le, hpsi_t₀, hpsi_tmax]
      exact sub_left_inj.trans (mul_right_inj' hc.ne')

/-- On `InHalfDomain`, `bellmanImplicitRHS < bellmanImplicitLHS ... bellmanTMax` if and only if
$s_1 < s_1^{(0)}$. -/
theorem bellmanImplicitLHS_bellmanTMax_gt_iff {p q s₁ s₂ : ℝ} (h : InHalfDomain p q s₁ s₂) :
    bellmanImplicitRHS p q s₁ s₂ < bellmanImplicitLHS p q s₁ s₂ (bellmanTMax p q s₁ s₂) ↔
      s₁ < bellmanS1Zero p q s₂ := by
  obtain ⟨hq, _⟩ := (inHalfDomain_iff p q s₁ s₂).mp h
  have hq0 : 0 < q := by linarith
  have h1 := (bellmanTMax_rpow_vs_bellmanS1Zero h).1
  rw [bellmanImplicitLHS_bellmanTMax h, bellmanImplicitRHS_def, ← h1]
  have heq : q * ((bellmanTMax p q s₁ s₂) ^ (p - q) - s₁ / s₂) - (p - q) * s₁ * bellmanAlpha q s₂ =
      q * ((bellmanTMax p q s₁ s₂) ^ (p - q) -
        s₁ * (1 / s₂ + ((p - q) / q) * bellmanAlpha q s₂)) := by
    field_simp [hq0.ne']
    ring
  rw [← sub_pos, heq, mul_pos_iff_of_pos_left hq0, sub_pos]

/-- On `InHalfDomain`, if $s_1 = s_1^{(0)}$, then `bellmanTMax` satisfies `bellmanImplicitEq`. -/
theorem bellmanImplicitEq_bellmanTMax_of_eq {p q s₁ s₂ : ℝ} (h : InHalfDomain p q s₁ s₂)
    (heq : s₁ = bellmanS1Zero p q s₂) :
    bellmanImplicitEq p q s₁ s₂ (bellmanTMax p q s₁ s₂) := by
  obtain ⟨hq, _⟩ := (inHalfDomain_iff p q s₁ s₂).mp h
  have hq0 : 0 < q := by linarith
  have h2 := (bellmanTMax_rpow_vs_bellmanS1Zero h).2.mpr heq
  rw [bellmanImplicitEq_iff, bellmanImplicitLHS_bellmanTMax h, bellmanImplicitRHS_def, ← h2]
  field_simp [hq0.ne']
  ring

private lemma one_add_mul_le_rpow_bernoulli {q x : ℝ} (hq : 1 ≤ q) (hx : 0 ≤ x) :
    1 + q * x ≤ (1 + x) ^ q := by
  let f : ℝ → ℝ := fun t ↦ (1 + t) ^ q - 1 - q * t
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (f' := fun t ↦ q * (1 + t) ^ (q - 1) - q) ?_ ?_ ?_
    · exact (((Real.continuous_rpow_const (by linarith)).comp
        (continuous_const.add continuous_id)).sub continuous_const).sub
        (continuous_id.const_mul q) |>.continuousOn
    · intro t ht
      rw [interior_Ici] at ht
      have h1t : 0 < 1 + t := by linarith [Set.mem_Ioi.mp ht]
      have hcomp := (Real.hasDerivAt_rpow_const (p := q) (Or.inl h1t.ne')).comp t
        ((hasDerivAt_id t).const_add 1)
      have hd : HasDerivAt f (q * (1 + t) ^ (q - 1) - q) t := by
        convert (hcomp.sub_const 1).sub ((hasDerivAt_id t).const_mul q) using 1
        · ext u; simp [f]
        · ring
      exact hd.hasDerivWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have h1t : 1 ≤ 1 + t := by linarith [Set.mem_Ioi.mp ht]
      have hpow : 1 ≤ (1 + t) ^ (q - 1) := Real.one_le_rpow h1t (sub_nonneg.mpr hq)
      nlinarith
  have hf0 : f 0 = 0 := by simp [f]
  have hle := hmono Set.self_mem_Ici hx hx
  dsimp [f] at hle
  linarith

/-- At $t = 1$ on `InHalfDomain`, `bellmanImplicitLHS < bellmanImplicitRHS`. -/
theorem bellmanImplicitLHS_one_lt {p q s₁ s₂ : ℝ} (h : InHalfDomain p q s₁ s₂) :
    bellmanImplicitLHS p q s₁ s₂ 1 < bellmanImplicitRHS p q s₁ s₂ := by
  have hrhs : 0 < bellmanImplicitRHS p q s₁ s₂ := bellmanImplicitRHS_pos h
  obtain ⟨hq, hqp, hs₂0, hs₂1, hs₁0, _⟩ := (inHalfDomain_iff p q s₁ s₂).mp h
  have hp : 1 < p := hq.trans hqp
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hpq : 0 < p - q := sub_pos.mpr hqp
  let τ₁ := bellmanTauVal p q s₁ s₂ 1
  have hτ₁_ioo : τ₁ ∈ Set.Ioo 0 1 := bellmanTauVal_one_mem_Ioo h
  have hτ₁_icc : τ₁ ∈ Set.Icc 0 1 := Set.Ioo_subset_Icc_self hτ₁_ioo
  rcases le_or_gt τ₁ (melasH q (p / (p - 1))) with hle | hgt
  · have hnonpos : p * (melasOmega q τ₁) ^ (q - 1) - (p - 1) * (melasOmega q τ₁) ^ q ≤ 0 := by
      by_contra hpos
      push Not at hpos
      exact hle.not_gt ((p_sub_p_sub_one_mul_melasOmega_pos hq hqp hτ₁_icc).mp hpos)
    have hden : 0 < (1 : ℝ) ^ (p - q) - s₁ / s₂ := t_rpow_sub_s1_div_s2_pos h le_rfl
    have hlhs : bellmanImplicitLHS p q s₁ s₂ 1 ≤ 0 := by
      rw [bellmanImplicitLHS_def]
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hq0.le hnonpos) hden.le
    exact lt_of_le_of_lt hlhs hrhs
  · let w := melasOmega q τ₁
    have hw1 : 1 < w := one_lt_melasOmega hq hτ₁_ioo
    have hw0 : 0 < w := lt_trans zero_lt_one hw1
    have hdiff : melasH q w - (p * w ^ (q - 1) - (p - 1) * w ^ q) =
        (p - q) * w ^ (q - 1) * (w - 1) := by
      have hwq : w ^ q = w ^ (q - 1) * w := by
        conv_lhs => rw [show q = (q - 1) + 1 by ring]
        rw [Real.rpow_add hw0, Real.rpow_one]
      rw [melasH_def, hwq]
      ring
    have hdiff_pos : 0 < (p - q) * w ^ (q - 1) * (w - 1) :=
      mul_pos (mul_pos hpq (Real.rpow_pos_of_pos hw0 _)) (sub_pos.mpr hw1)
    have hHw : melasH q w = τ₁ := melasH_melasOmega hq hτ₁_icc
    have h1 : p * w ^ (q - 1) - (p - 1) * w ^ q < τ₁ := by linarith
    have hden : 0 < (1 : ℝ) ^ (p - q) - s₁ / s₂ := t_rpow_sub_s1_div_s2_pos h le_rfl
    have hlhs_lt : bellmanImplicitLHS p q s₁ s₂ 1 < (p - q) * (q / p) * (1 - s₁) := by
      rw [bellmanImplicitLHS_def]
      have hmul := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h1 hq0) hden
      have hτ₁_mul : q * τ₁ * ((1 : ℝ) ^ (p - q) - s₁ / s₂) = (p - q) * (q / p) * (1 - s₁) := by
        dsimp [τ₁]
        rw [bellmanTauVal_def]
        simp only [Real.one_rpow]
        have hden' : 1 - s₁ / s₂ ≠ 0 := by simpa only [Real.one_rpow] using hden.ne'
        rw [show q * ((p - q) / p * ((1 - s₁) / (1 - s₁ / s₂))) * (1 - s₁ / s₂) =
            q * ((p - q) / p) * (((1 - s₁) / (1 - s₁ / s₂)) * (1 - s₁ / s₂)) by ring,
          div_mul_cancel₀ _ hden']
        ring
      linarith
    let r : ℝ := p / (p - 1)
    have hr1 : 1 < r := by
      dsimp [r]
      rw [one_lt_div hp1]
      linarith
    have hrq1 : 0 < r ^ q - 1 := sub_pos.mpr (Real.one_lt_rpow hr1 hq0)
    have hH_r : melasH q r = ((p - q) / p) * r ^ q := melasH_endpoint_val hq hqp
    have hrq_lt : r ^ q < (1 - s₁) / (1 - s₁ / s₂) := by
      have h1' : ((p - q) / p) * r ^ q < ((p - q) / p) * ((1 - s₁) / (1 - s₁ / s₂)) := by
        rw [← hH_r]
        simpa only [τ₁, bellmanTauVal_def, Real.one_rpow] using hgt
      exact (mul_lt_mul_iff_right₀ (div_pos hpq hp0)).mp h1'
    have hden' : 0 < 1 - s₁ / s₂ := by simpa only [Real.one_rpow] using hden
    have hs₁_step : 1 - s₁ < (r ^ q / (r ^ q - 1)) * s₁ * (1 / s₂ - 1) := by
      have hmul : r ^ q * (1 - s₁ / s₂) < 1 - s₁ := (lt_div_iff₀ hden').mp hrq_lt
      have h2 : (1 - s₁) * (r ^ q - 1) < r ^ q * s₁ * (1 / s₂ - 1) := by
        have hid : r ^ q * s₁ * (1 / s₂ - 1) - (1 - s₁) * (r ^ q - 1) =
            (1 - s₁) - r ^ q * (1 - s₁ / s₂) := by
          field_simp [hs₂0.ne']
          ring
        linarith
      rw [mul_assoc (r ^ q / (r ^ q - 1)), div_mul_eq_mul_div, lt_div_iff₀ hrq1]
      linarith
    have hbern : 1 + q / (p - 1) ≤ r ^ q := by
      have hreq : r = 1 + 1 / (p - 1) := by
        dsimp [r]
        field_simp [hp1.ne']
        ring
      rw [hreq]
      simpa only [mul_one_div] using one_add_mul_le_rpow_bernoulli hq.le (one_div_pos.mpr hp1).le
    have hcoef_lt : (q / p) * (r ^ q / (r ^ q - 1)) < 2 := by
      have hrq_sub : q / (p - 1) ≤ r ^ q - 1 := by linarith
      have hinv : 1 / (r ^ q - 1) ≤ (p - 1) / q := by
        rw [div_le_div_iff₀ hrq1 hq0]
        nlinarith [(div_mul_cancel₀ q hp1.ne').symm]
      have hfrac : r ^ q / (r ^ q - 1) ≤ (p + q - 1) / q := by
        have h1' : r ^ q / (r ^ q - 1) = 1 + 1 / (r ^ q - 1) := by
          field_simp [hrq1.ne']
          ring
        have h2' : 1 + (p - 1) / q = (p + q - 1) / q := by
          field_simp [hq0.ne']
          ring
        linarith
      calc
        (q / p) * (r ^ q / (r ^ q - 1)) ≤ (q / p) * ((p + q - 1) / q) :=
          mul_le_mul_of_nonneg_left hfrac (div_pos hq0 hp0).le
        _ = (p + q - 1) / p := by field_simp [hq0.ne', hp0.ne']
        _ < 2 := by rw [div_lt_iff₀ hp0]; linarith
    have hs₂_ioo : s₂ ∈ Set.Ioo 0 1 := ⟨hs₂0, hs₂1⟩
    have hz : melasOmega q s₂ ∈ Set.Ioo 1 (q / (q - 1)) := melasOmega_mem_Ioo hq hs₂_ioo
    have htwo : 2 < (melasOmega q s₂) ^ q + s₂ := by
      simpa only [melasH_melasOmega hq (Set.Ioo_subset_Icc_self hs₂_ioo)] using
        two_lt_rpow_add_melasH hq hz
    have hα_gt : 2 * (1 / s₂ - 1) < bellmanAlpha q s₂ := by
      rw [bellmanAlpha_def, show 2 * (1 / s₂ - 1) = (2 - 2 * s₂) / s₂ by
        field_simp [hs₂0.ne'], div_sub_one hs₂0.ne']
      exact div_lt_div_of_pos_right (by linarith) hs₂0
    have hs₂_pos_diff : 0 < 1 / s₂ - 1 := sub_pos.mpr ((one_lt_div hs₂0).mpr hs₂1)
    have hstep3 : (q / p) * (1 - s₁) < 2 * s₁ * (1 / s₂ - 1) := by
      calc
        (q / p) * (1 - s₁) < (q / p) * ((r ^ q / (r ^ q - 1)) * s₁ * (1 / s₂ - 1)) :=
          mul_lt_mul_of_pos_left hs₁_step (div_pos hq0 hp0)
        _ = ((q / p) * (r ^ q / (r ^ q - 1))) * (s₁ * (1 / s₂ - 1)) := by ring
        _ < 2 * (s₁ * (1 / s₂ - 1)) :=
          mul_lt_mul_of_pos_right hcoef_lt (mul_pos hs₁0 hs₂_pos_diff)
        _ = 2 * s₁ * (1 / s₂ - 1) := by ring
    have hstep4 : 2 * s₁ * (1 / s₂ - 1) < s₁ * bellmanAlpha q s₂ := by
      have : 2 * s₁ * (1 / s₂ - 1) = s₁ * (2 * (1 / s₂ - 1)) := by ring
      rw [this]
      exact mul_lt_mul_of_pos_left hα_gt hs₁0
    rw [bellmanImplicitRHS_def]
    calc
      bellmanImplicitLHS p q s₁ s₂ 1 < (p - q) * (q / p) * (1 - s₁) := hlhs_lt
      _ = (p - q) * ((q / p) * (1 - s₁)) := by ring
      _ < (p - q) * (s₁ * bellmanAlpha q s₂) := mul_lt_mul_of_pos_left (hstep3.trans hstep4) hpq
      _ = (p - q) * s₁ * bellmanAlpha q s₂ := by ring

/-- When $p / (p - 1) < t_{\max}(s_1, s_2)$ on `InHalfDomain`, we have
`bellmanImplicitRHS < bellmanImplicitLHS ... (p / (p - 1))`. -/
theorem bellmanImplicitLHS_endpoint_gt {p q s₁ s₂ : ℝ} (h : InHalfDomain p q s₁ s₂)
    (hlt : p / (p - 1) < bellmanTMax p q s₁ s₂) :
    bellmanImplicitRHS p q s₁ s₂ < bellmanImplicitLHS p q s₁ s₂ (p / (p - 1)) := by
  obtain ⟨hq, hqp, hs₂0, hs₂1, hs₁0, _⟩ := (inHalfDomain_iff p q s₁ s₂).mp h
  have hp : 1 < p := hq.trans hqp
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := by linarith
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hpq : 0 < p - q := sub_pos.mpr hqp
  let r : ℝ := p / (p - 1)
  have hr1 : 1 < r := by
    dsimp [r]
    rw [one_lt_div hp1]
    linarith
  have hr0 : 0 < r := lt_trans zero_lt_one hr1
  have hτ_lt1 : bellmanTauVal p q s₁ s₂ r < 1 :=
    (bellmanTauVal_lt_one_iff h hr1.le).mpr hlt
  have hden : 0 < r ^ (p - q) - s₁ / s₂ := t_rpow_sub_s1_div_s2_pos h hr1.le
  have hrq1 : 1 < r ^ q := Real.one_lt_rpow hr1 hq0
  have hrqs : 0 < r ^ q / s₂ - 1 := sub_pos.mpr ((one_lt_div hs₂0).mpr (hs₂1.trans hrq1))
  have hτ_diff :
      (bellmanTauVal p q s₁ s₂ r - melasH q r) * (r ^ (p - q) - s₁ / s₂) =
        ((p - q) / p) * s₁ * (r ^ q / s₂ - 1) := by
    rw [bellmanTauVal_def, melasH_endpoint_val hq hqp]
    have hrp : r ^ (p - q) * r ^ q = r ^ p := by
      rw [← Real.rpow_add hr0]
      ring_nf
    rw [sub_mul, mul_assoc ((p - q) / p), div_mul_cancel₀ _ hden.ne']
    have hmul : r ^ q * (r ^ (p - q) - s₁ / s₂) = r ^ p - r ^ q * (s₁ / s₂) := by
      rw [mul_sub, mul_comm (r ^ q) (r ^ (p - q)), hrp]
    rw [mul_assoc ((p - q) / p), hmul]
    field_simp [hs₂0.ne', hp0.ne']
    ring
  have hH_lt : melasH q r < bellmanTauVal p q s₁ s₂ r := by
    have hpos : 0 < (bellmanTauVal p q s₁ s₂ r - melasH q r) * (r ^ (p - q) - s₁ / s₂) := by
      rw [hτ_diff]
      exact mul_pos (mul_pos (div_pos hpq hp0) hs₁0) hrqs
    linarith [(mul_pos_iff_of_pos_right hden).mp hpos]
  have hH_ioo : melasH q r ∈ Set.Ioo 0 1 := melasH_endpoint_mem_Ioo hq hqp
  have hτ_ioo : bellmanTauVal p q s₁ s₂ r ∈ Set.Ioo 0 1 := ⟨hH_ioo.1.trans hH_lt, hτ_lt1⟩
  let w : ℝ := melasOmega q (bellmanTauVal p q s₁ s₂ r)
  have hw_icc : w ∈ Set.Icc 1 r := by
    have hw_ioo := melasOmega_mem_Ioo hq hτ_ioo
    have hw_lt : w < r :=
      (melasOmega_lt_endpoint_iff hq hqp (Set.Ioo_subset_Icc_self hτ_ioo)).mpr hH_lt
    exact ⟨hw_ioo.1.le, hw_lt.le⟩
  let g : ℝ → ℝ := fun x ↦ (p * x ^ (q - 1) - (p - 1) * x ^ q) -
    (p * (p - 1) / (q * (q - 1))) * (melasH q x - melasH q r)
  have hg_anti : AntitoneOn g (Set.Icc 1 r) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 1 r)
      (f' := fun x ↦ (p - q) * x ^ (q - 2) * ((p - 1) * x - p)) ?_ ?_ ?_
    · exact (((Real.continuous_rpow_const (by linarith)).const_mul p).sub
        ((Real.continuous_rpow_const (by linarith)).const_mul (p - 1))).sub
        (((continuous_melasH hq).sub continuous_const).const_mul _) |>.continuousOn
    · intro x hx
      rw [interior_Icc] at hx
      have hx0 : 0 < x := lt_trans zero_lt_one hx.1
      have h1 : HasDerivAt (fun u : ℝ ↦ u ^ (q - 1)) ((q - 1) * x ^ (q - 1 - 1)) x :=
        Real.hasDerivAt_rpow_const (Or.inl hx0.ne')
      have h2 : HasDerivAt (fun u : ℝ ↦ u ^ q) (q * x ^ (q - 1)) x :=
        Real.hasDerivAt_rpow_const (Or.inr hq.le)
      have h3 := ((hasDerivAt_melasH (p := q) hx0).sub_const (melasH q r)).const_mul
        (p * (p - 1) / (q * (q - 1)))
      have hpow : x ^ (q - 1) = x ^ (q - 2) * x := by
        conv_lhs => rw [show q - 1 = (q - 2) + 1 by ring]
        rw [Real.rpow_add hx0, Real.rpow_one]
      have hd := ((h1.const_mul p).sub (h2.const_mul (p - 1))).sub h3
      convert hd.hasDerivWithinAt using 1
      rw [show q - 1 - 1 = q - 2 by ring, hpow]
      field_simp [hq0.ne', hq1.ne']
      ring
    · intro x hx
      rw [interior_Icc] at hx
      have hx0 : 0 < x := lt_trans zero_lt_one hx.1
      have hpow : 0 ≤ x ^ (q - 2) := (Real.rpow_pos_of_pos hx0 _).le
      have hlin : (p - 1) * x - p ≤ 0 := by
        have hmul := mul_le_mul_of_nonneg_left hx.2.le hp1.le
        dsimp [r] at hmul
        rw [mul_div_cancel₀ _ hp1.ne'] at hmul
        linarith
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hpq.le hpow) hlin
  have hgr : g r = 0 := by
    dsimp [g]
    have hrq : r ^ q = r ^ (q - 1) * r := by
      conv_lhs => rw [show q = (q - 1) + 1 by ring]
      rw [Real.rpow_add hr0, Real.rpow_one]
    rw [sub_self, mul_zero, sub_zero, hrq]
    dsimp [r]
    field_simp [hp1.ne']
    ring
  have hgw : 0 ≤ g w := by
    rw [← hgr]
    exact hg_anti hw_icc ⟨hr1.le, le_rfl⟩ hw_icc.2
  have hquad_ge : (p * (p - 1) / (q * (q - 1))) * (bellmanTauVal p q s₁ s₂ r - melasH q r) ≤
      p * w ^ (q - 1) - (p - 1) * w ^ q := by
    dsimp [g] at hgw
    rw [show melasH q w = bellmanTauVal p q s₁ s₂ r from
      melasH_melasOmega hq (Set.Ioo_subset_Icc_self hτ_ioo)] at hgw
    linarith
  have hlhs_ge : (p - q) * ((p - 1) / (q - 1)) * s₁ * (r ^ q / s₂ - 1) ≤
      bellmanImplicitLHS p q s₁ s₂ r := by
    rw [bellmanImplicitLHS_def]
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hquad_ge hq0.le) hden.le
    calc
      (p - q) * ((p - 1) / (q - 1)) * s₁ * (r ^ q / s₂ - 1)
          = q * (p * (p - 1) / (q * (q - 1))) * (((p - q) / p) * s₁ * (r ^ q / s₂ - 1)) := by
            field_simp [hq0.ne', hp0.ne', hq1.ne']
      _ = q * ((p * (p - 1) / (q * (q - 1))) * (bellmanTauVal p q s₁ s₂ r - melasH q r)) *
            (r ^ (p - q) - s₁ / s₂) := by rw [← hτ_diff]; ring
      _ ≤ _ := hmul
  have hz : melasOmega q s₂ ∈ Set.Ioo 1 (q / (q - 1)) := melasOmega_mem_Ioo hq ⟨hs₂0, hs₂1⟩
  have hineq := melasH_endpoint_rpow_ineq hq hqp hz
  rw [melasH_melasOmega hq ⟨hs₂0.le, hs₂1.le⟩] at hineq
  have hα_lt : bellmanAlpha q s₂ < ((p - 1) / (q - 1)) * (r ^ q / s₂ - 1) := by
    rw [bellmanAlpha_def]
    have hdiv := div_lt_div_of_pos_right hineq hs₂0
    convert hdiv using 1
    · field_simp [hs₂0.ne']
    · dsimp [r]
      field_simp [hs₂0.ne', hq1.ne']
  rw [bellmanImplicitRHS_def]
  have hrhs_lt : (p - q) * s₁ * bellmanAlpha q s₂ <
      (p - q) * ((p - 1) / (q - 1)) * s₁ * (r ^ q / s₂ - 1) := by
    have hmul := mul_lt_mul_of_pos_left hα_lt (mul_pos hpq hs₁0)
    linarith [show (p - q) * s₁ * (((p - 1) / (q - 1)) * (r ^ q / s₂ - 1)) =
      (p - q) * ((p - 1) / (q - 1)) * s₁ * (r ^ q / s₂ - 1) by ring]
  exact lt_of_lt_of_le hrhs_lt hlhs_ge

/-- On `InHalfDomain`, `bellmanImplicitLHS` is strictly increasing on
$\{t \in [1, t_{\max}] \mid H_q(p / (p - 1)) < \tau(s_1, s_2, t)\}$. -/
theorem bellmanImplicitLHS_strictMonoOn {p q s₁ s₂ : ℝ} (h : InHalfDomain p q s₁ s₂) :
    StrictMonoOn (bellmanImplicitLHS p q s₁ s₂)
      {t ∈ Set.Icc 1 (bellmanTMax p q s₁ s₂) |
        melasH q (p / (p - 1)) < bellmanTauVal p q s₁ s₂ t} := by
  intro t₁ ht₁ t₂ ht₂ hlt
  obtain ⟨hq, hqp, _⟩ := (inHalfDomain_iff p q s₁ s₂).mp h
  have hq0 : 0 < q := by linarith
  have hpq : 0 < p - q := sub_pos.mpr hqp
  have hτ₁_icc : bellmanTauVal p q s₁ s₂ t₁ ∈ Set.Icc 0 1 :=
    bellmanTauVal_mem_Icc_of_mem_Icc h ht₁.1
  have hτ₂_icc : bellmanTauVal p q s₁ s₂ t₂ ∈ Set.Icc 0 1 :=
    bellmanTauVal_mem_Icc_of_mem_Icc h ht₂.1
  have hw₂_lt : melasOmega q (bellmanTauVal p q s₁ s₂ t₂) <
      melasOmega q (bellmanTauVal p q s₁ s₂ t₁) :=
    strictAntiOn_melasOmega hq hτ₁_icc hτ₂_icc
      (strictMonoOn_bellmanTauVal_t h ht₁.1.1 ht₂.1.1 hlt)
  have hg_lt := strictAntiOn_p_mul_rpow_sub hq hqp
    (one_le_melasOmega hq hτ₂_icc) (one_le_melasOmega hq hτ₁_icc) hw₂_lt
  have hg₁_pos := (p_sub_p_sub_one_mul_melasOmega_pos hq hqp hτ₁_icc).mpr ht₁.2
  have hden₁_pos : 0 < t₁ ^ (p - q) - s₁ / s₂ := t_rpow_sub_s1_div_s2_pos h ht₁.1.1
  have hden_lt : t₁ ^ (p - q) - s₁ / s₂ < t₂ ^ (p - q) - s₁ / s₂ := by
    linarith [Real.rpow_lt_rpow (by linarith [ht₁.1.1]) hlt hpq]
  rw [bellmanImplicitLHS_def, bellmanImplicitLHS_def]
  exact mul_lt_mul'' (mul_lt_mul_of_pos_left hg_lt hq0) hden_lt
    (mul_pos hq0 hg₁_pos).le hden₁_pos.le

private lemma continuousOn_bellmanImplicitLHS_t {p q s₁ s₂ : ℝ} (h : InHalfDomain p q s₁ s₂) :
    ContinuousOn (bellmanImplicitLHS p q s₁ s₂) (Set.Icc 1 (bellmanTMax p q s₁ s₂)) := by
  rw [show bellmanImplicitLHS p q s₁ s₂ = fun t ↦
      q * (p * (melasOmega q (bellmanTauVal p q s₁ s₂ t)) ^ (q - 1) -
        (p - 1) * (melasOmega q (bellmanTauVal p q s₁ s₂ t)) ^ q) *
        (t ^ (p - q) - s₁ / s₂) from funext (bellmanImplicitLHS_def p q s₁ s₂)]
  obtain ⟨hq, hqp, _⟩ := (inHalfDomain_iff p q s₁ s₂).mp h
  have hτ_cont : ContinuousOn (bellmanTauVal p q s₁ s₂) (Set.Icc 1 (bellmanTMax p q s₁ s₂)) :=
    (continuousOn_bellmanTauVal_t h).mono Set.Icc_subset_Ici_self
  have hω_cont : ContinuousOn (fun t ↦ melasOmega q (bellmanTauVal p q s₁ s₂ t))
      (Set.Icc 1 (bellmanTMax p q s₁ s₂)) :=
    (continuousOn_melasOmega hq).comp hτ_cont fun _ ht ↦ bellmanTauVal_mem_Icc_of_mem_Icc h ht
  have hp1 : ContinuousOn (fun t ↦ (melasOmega q (bellmanTauVal p q s₁ s₂ t)) ^ (q - 1))
      (Set.Icc 1 (bellmanTMax p q s₁ s₂)) :=
    hω_cont.rpow_const fun _ _ ↦ Or.inr (by linarith)
  have hp2 : ContinuousOn (fun t ↦ (melasOmega q (bellmanTauVal p q s₁ s₂ t)) ^ q)
      (Set.Icc 1 (bellmanTMax p q s₁ s₂)) :=
    hω_cont.rpow_const fun _ _ ↦ Or.inr (by linarith)
  have hden : ContinuousOn (fun t : ℝ ↦ t ^ (p - q) - s₁ / s₂)
      (Set.Icc 1 (bellmanTMax p q s₁ s₂)) :=
    (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (sub_nonneg.mpr hqp.le)).sub continuousOn_const
  exact (((hp1.const_mul p).sub (hp2.const_mul (p - 1))).const_mul q).mul hden

private lemma tBellman_exists {p q s₁ s₂ : ℝ} (h : InImplicitDomain p q s₁ s₂) :
    ∃ t ∈ Set.Ioo 1 (bellmanTMax p q s₁ s₂), bellmanImplicitEq p q s₁ s₂ t := by
  have hhalf := h.inHalfDomain
  have hl1 := bellmanImplicitLHS_one_lt hhalf
  obtain ⟨_, _, _, _, _, hs₁min⟩ := (inImplicitDomain_iff p q s₁ s₂).mp h
  have hltmax := (bellmanImplicitLHS_bellmanTMax_gt_iff hhalf).mpr (lt_min_iff.mp hs₁min).2
  obtain ⟨t, ht_icc, hteq⟩ := intermediate_value_Icc (one_lt_bellmanTMax hhalf).le
    (continuousOn_bellmanImplicitLHS_t hhalf) ⟨hl1.le, hltmax.le⟩
  refine ⟨t, ⟨lt_of_le_of_ne ht_icc.1 ?_, lt_of_le_of_ne ht_icc.2 ?_⟩, hteq⟩
  · rintro rfl; exact hl1.ne hteq
  · intro hmax; rw [hmax] at hteq; exact hltmax.ne' hteq

/-- The implicit Bellman constant $t(s_1, s_2) \in (1, t_{\max}(s_1, s_2))$ solving
`bellmanImplicitEq` on `InImplicitDomain`, extended by $0$ elsewhere. -/
noncomputable def tBellman (p q s₁ s₂ : ℝ) : ℝ := by
  classical
  exact if h : InImplicitDomain p q s₁ s₂ then Classical.choose (tBellman_exists h) else 0

/-- Specification of `tBellman` on `InImplicitDomain`. -/
theorem tBellman_spec {p q s₁ s₂ : ℝ} (h : InImplicitDomain p q s₁ s₂) :
    tBellman p q s₁ s₂ ∈ Set.Ioo 1 (bellmanTMax p q s₁ s₂) ∧
      bellmanImplicitEq p q s₁ s₂ (tBellman p q s₁ s₂) := by
  classical
  have hch : tBellman p q s₁ s₂ = Classical.choose (tBellman_exists h) := by
    rw [tBellman]; split_ifs; rfl
  simpa only [← hch] using Classical.choose_spec (tBellman_exists h)

/-- Lower bound $1 < t(s_1, s_2)$ on `InImplicitDomain`. -/
theorem one_lt_tBellman {p q s₁ s₂ : ℝ} (h : InImplicitDomain p q s₁ s₂) :
    1 < tBellman p q s₁ s₂ :=
  (tBellman_spec h).1.1

/-- Upper bound $t(s_1, s_2) < t_{\max}(s_1, s_2)$ on `InImplicitDomain`. -/
theorem tBellman_lt_bellmanTMax {p q s₁ s₂ : ℝ} (h : InImplicitDomain p q s₁ s₂) :
    tBellman p q s₁ s₂ < bellmanTMax p q s₁ s₂ :=
  (tBellman_spec h).1.2

/-- Equation `bellmanImplicitEq p q s₁ s₂ (tBellman p q s₁ s₂)` on `InImplicitDomain`. -/
theorem bellmanImplicitEq_tBellman {p q s₁ s₂ : ℝ} (h : InImplicitDomain p q s₁ s₂) :
    bellmanImplicitEq p q s₁ s₂ (tBellman p q s₁ s₂) :=
  (tBellman_spec h).2

private lemma bellmanTauVal_gt_endpoint_of_rhs_le_lhs {p q s₁ s₂ t : ℝ}
    (h : InHalfDomain p q s₁ s₂) (ht : t ∈ Set.Icc 1 (bellmanTMax p q s₁ s₂))
    (hle : bellmanImplicitRHS p q s₁ s₂ ≤ bellmanImplicitLHS p q s₁ s₂ t) :
    melasH q (p / (p - 1)) < bellmanTauVal p q s₁ s₂ t := by
  obtain ⟨hq, hqp, _⟩ := (inHalfDomain_iff p q s₁ s₂).mp h
  have hpos : 0 < bellmanImplicitLHS p q s₁ s₂ t := lt_of_lt_of_le (bellmanImplicitRHS_pos h) hle
  rw [bellmanImplicitLHS_def] at hpos
  have hquad := (mul_pos_iff_of_pos_left (by linarith : 0 < q)).mp
    ((mul_pos_iff_of_pos_right (t_rpow_sub_s1_div_s2_pos h ht.1)).mp hpos)
  exact (p_sub_p_sub_one_mul_melasOmega_pos hq hqp (bellmanTauVal_mem_Icc_of_mem_Icc h ht)).mp
    hquad

/-- Uniqueness characterization of `tBellman`: any $t \in [1, t_{\max}(s_1, s_2)]$ solving
`bellmanImplicitEq` equals `tBellman p q s₁ s₂`. -/
theorem tBellman_eq {p q s₁ s₂ t : ℝ} (h : InImplicitDomain p q s₁ s₂)
    (ht : t ∈ Set.Icc 1 (bellmanTMax p q s₁ s₂)) (heq : bellmanImplicitEq p q s₁ s₂ t) :
    t = tBellman p q s₁ s₂ := by
  have hhalf := h.inHalfDomain
  have ht0_mem := Set.Ioo_subset_Icc_self (tBellman_spec h).1
  have hτ_gt := bellmanTauVal_gt_endpoint_of_rhs_le_lhs hhalf ht heq.symm.le
  have hτ0_gt :=
    bellmanTauVal_gt_endpoint_of_rhs_le_lhs hhalf ht0_mem (bellmanImplicitEq_tBellman h).symm.le
  exact (bellmanImplicitLHS_strictMonoOn hhalf).injOn ⟨ht, hτ_gt⟩ ⟨ht0_mem, hτ0_gt⟩
    (heq.trans (bellmanImplicitEq_tBellman h).symm)

/-- For $t \in [1, t_{\max}(s_1, s_2)]$ on `InImplicitDomain`,
$t < t(s_1, s_2)$ if and only if `bellmanImplicitLHS p q s₁ s₂ t < bellmanImplicitRHS p q s₁ s₂`. -/
theorem tBellman_gt_iff_lhs_lt_rhs {p q s₁ s₂ t : ℝ} (h : InImplicitDomain p q s₁ s₂)
    (ht : t ∈ Set.Icc 1 (bellmanTMax p q s₁ s₂)) :
    t < tBellman p q s₁ s₂ ↔ bellmanImplicitLHS p q s₁ s₂ t < bellmanImplicitRHS p q s₁ s₂ := by
  have hhalf := h.inHalfDomain
  obtain ⟨hq, hqp, _⟩ := (inHalfDomain_iff p q s₁ s₂).mp hhalf
  have ht0_mem := Set.Ioo_subset_Icc_self (tBellman_spec h).1
  have hτ0_gt :=
    bellmanTauVal_gt_endpoint_of_rhs_le_lhs hhalf ht0_mem (bellmanImplicitEq_tBellman h).symm.le
  constructor
  · intro hlt
    rcases le_or_gt (bellmanTauVal p q s₁ s₂ t) (melasH q (p / (p - 1))) with hle | hgt
    · have hnonpos :
          p * (melasOmega q (bellmanTauVal p q s₁ s₂ t)) ^ (q - 1) -
            (p - 1) * (melasOmega q (bellmanTauVal p q s₁ s₂ t)) ^ q ≤ 0 := by
        by_contra hpos; push Not at hpos
        exact hle.not_gt ((p_sub_p_sub_one_mul_melasOmega_pos hq hqp
          (bellmanTauVal_mem_Icc_of_mem_Icc hhalf ht)).mp hpos)
      have hlhs : bellmanImplicitLHS p q s₁ s₂ t ≤ 0 := by
        rw [bellmanImplicitLHS_def]
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by linarith) hnonpos)
          (t_rpow_sub_s1_div_s2_pos hhalf ht.1).le
      exact lt_of_le_of_lt hlhs (bellmanImplicitRHS_pos hhalf)
    · rw [← bellmanImplicitEq_tBellman h]
      exact bellmanImplicitLHS_strictMonoOn hhalf ⟨ht, hgt⟩ ⟨ht0_mem, hτ0_gt⟩ hlt
  · intro hlt
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with rfl | hgt
    · rw [bellmanImplicitEq_tBellman h] at hlt; exact lt_irrefl _ hlt
    · have hτ_gt := lt_trans hτ0_gt (strictMonoOn_bellmanTauVal_t hhalf ht0_mem.1 ht.1 hgt)
      have hlhs_gt := bellmanImplicitLHS_strictMonoOn hhalf ⟨ht0_mem, hτ0_gt⟩ ⟨ht, hτ_gt⟩ hgt
      rw [bellmanImplicitEq_tBellman h] at hlhs_gt
      exact hlt.not_gt hlhs_gt

/-- For $t \in [1, t_{\max}(s_1, s_2)]$ on `InImplicitDomain`,
$t(s_1, s_2) < t$ if and only if `bellmanImplicitRHS p q s₁ s₂ < bellmanImplicitLHS p q s₁ s₂ t`. -/
theorem tBellman_lt_iff_rhs_lt_lhs {p q s₁ s₂ t : ℝ} (h : InImplicitDomain p q s₁ s₂)
    (ht : t ∈ Set.Icc 1 (bellmanTMax p q s₁ s₂)) :
    tBellman p q s₁ s₂ < t ↔ bellmanImplicitRHS p q s₁ s₂ < bellmanImplicitLHS p q s₁ s₂ t := by
  have h1 := tBellman_gt_iff_lhs_lt_rhs h ht
  constructor
  · intro hlt; by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt'
    · exact hlt.ne' (tBellman_eq h ht heq)
    · exact hlt.not_gt (h1.mpr hlt')
  · intro hlt; by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hlt'
    · rw [bellmanImplicitEq_tBellman h] at hlt; exact lt_irrefl _ hlt
    · exact hlt.not_gt (h1.mp hlt')

/-- Upper bound $t(s_1, s_2) < p / (p - 1)$ on `InImplicitDomain`. -/
theorem tBellman_lt_endpoint {p q s₁ s₂ : ℝ} (h : InImplicitDomain p q s₁ s₂) :
    tBellman p q s₁ s₂ < p / (p - 1) := by
  obtain ⟨hq, hqp, _⟩ := (inImplicitDomain_iff p q s₁ s₂).mp h
  rcases le_or_gt (bellmanTMax p q s₁ s₂) (p / (p - 1)) with hle | hgt
  · exact (tBellman_lt_bellmanTMax h).trans_le hle
  · have hr1 : 1 ≤ p / (p - 1) := by rw [one_le_div (sub_pos.mpr (hq.trans hqp))]; linarith
    exact (tBellman_lt_iff_rhs_lt_lhs h ⟨hr1, hgt.le⟩).mpr
      (bellmanImplicitLHS_endpoint_gt h.inHalfDomain hgt)

/-- The implicit ratio $\tau(s_1, s_2) = \tau(s_1, s_2, t(s_1, s_2))$. -/
noncomputable def bellmanTau (p q s₁ s₂ : ℝ) : ℝ :=
  bellmanTauVal p q s₁ s₂ (tBellman p q s₁ s₂)

/-- Definitional formula for `bellmanTau`. -/
theorem bellmanTau_def (p q s₁ s₂ : ℝ) :
    bellmanTau p q s₁ s₂ = bellmanTauVal p q s₁ s₂ (tBellman p q s₁ s₂) := by
  rfl

/-- On `InImplicitDomain`, $\tau(s_1, s_2) \in (H_q(p / (p - 1)), 1)$. -/
theorem bellmanTau_mem_Ioo {p q s₁ s₂ : ℝ} (h : InImplicitDomain p q s₁ s₂) :
    bellmanTau p q s₁ s₂ ∈ Set.Ioo (melasH q (p / (p - 1))) 1 := by
  have ht_ioo := (tBellman_spec h).1
  refine ⟨bellmanTauVal_gt_endpoint_of_rhs_le_lhs h.inHalfDomain
    (Set.Ioo_subset_Icc_self ht_ioo) (bellmanImplicitEq_tBellman h).symm.le,
    (bellmanTauVal_lt_one_iff h.inHalfDomain ht_ioo.1.le).mpr ht_ioo.2⟩

end Papers.arxiv_2501_14235

end
