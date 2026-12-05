module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleftherios N. Nikolidakis, "On a constant
   related to the Bellman function of three integral variables of the dyadic maximal operator:
   Part A", arXiv:2501.14236, https://arxiv.org/abs/2501.14236. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_14236.BellmanInverse
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Auxiliary Functions, Domain $D$, and Positivity of $\Delta_1$

This module defines the domain
$D = \{(s_1, s_2) \in \mathbb{R}^2 : 0 < s_1^{q-1} \le s_2^{p-1} < 1\}$
and the auxiliary functions $\tau$, $\Gamma$, $\Delta$, $F$, $A$, $E_1$, $\Delta_1$, and
$t_0(s_1, s_2)$ from Section 2 of `arXiv:2501.14236`, using `Real.melasOmega` and `Real.melasAlpha`
from `PaperLib.Analysis.Real.MelasRoot`. It establishes the key inequality `\eqref{eq:2p15}`,
strict monotonicity of $\tau$ in $t$, positivity of $\Delta_1$, and joint continuity as well as
partial differentiability and strict monotonicity of $t_0(s_1, s_2)$ in $s_2$.

## Main declarations

- `Papers.arxiv_2501_14236.bellmanDomain`: the domain
  $D = \{(s_1, s_2) \in \mathbb{R}^2 : 0 < s_1^{q-1} \le s_2^{p-1} < 1\}$.
- `Papers.arxiv_2501_14236.bellman_rpow_ineq`: key inequality `\eqref{eq:2p15}`.
- `Papers.arxiv_2501_14236.bellmanTau`:
  $\tau(s_1, s_2, t) = \frac{p-q}{p}\frac{t^p - s_1}{t^{p-q} - s_1/s_2}$.
- `Papers.arxiv_2501_14236.bellmanGamma`, `Papers.arxiv_2501_14236.bellmanDelta`: the two sides
  of the defining equation for $t(s_1, s_2)$ in the interior regime.
- `Papers.arxiv_2501_14236.bellmanF`, `Papers.arxiv_2501_14236.bellmanA`,
  `Papers.arxiv_2501_14236.bellmanE1`, `Papers.arxiv_2501_14236.bellmanDelta1`: auxiliary
  functions appearing in `\eqref{eq:2p9}`–`\eqref{eq:2p14}`.
- `Papers.arxiv_2501_14236.bellmanT0`: the boundary root $t_0(s_1, s_2) > 1$ satisfying
  $t_0^p - \frac{p}{p-q} t_0^{p-q} = s_1 - \frac{p}{p-q}\frac{s_1}{s_2}$, with joint continuity
  on $D$ and $\frac{\partial t_0}{\partial s_2} > 0$.
- `Papers.arxiv_2501_14236.bellmanDelta1_pos`: proof that $\Delta_1(s_1, s_2, t) > 0$.

## Source correspondence

- `main.tex` (`arXiv:2501.14236`): Section 2 (`\label{sec:2}`,
  lines 146–297), including equations `\eqref{eq:2p9}`–`\eqref{eq:2p15}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_14236

open Set Filter Topology Real

/-- The parameter domain `D = {(s₁, s₂) ∈ ℝ² : 0 < s₁, 0 < s₂, s₁^(q-1) ≤ s₂^(p-1) < 1}`. -/
def bellmanDomain (p q : ℝ) : Set (ℝ × ℝ) :=
  {s | 0 < s.1 ∧ 0 < s.2 ∧ s.1 ^ (q - 1) ≤ s.2 ^ (p - 1) ∧ s.2 ^ (p - 1) < 1}

/-- Definitional characterization of `bellmanDomain`. -/
theorem bellmanDomain_def (p q : ℝ) :
    bellmanDomain p q =
      {s | 0 < s.1 ∧ 0 < s.2 ∧ s.1 ^ (q - 1) ≤ s.2 ^ (p - 1) ∧ s.2 ^ (p - 1) < 1} := by
  rfl

/-- Coordinate characterization of membership in `bellmanDomain` for `1 < q < p`. -/
theorem mem_bellmanDomain_iff {p q s₁ s₂ : ℝ} (hq : 1 < q) (hqp : q < p) :
    (s₁, s₂) ∈ bellmanDomain p q ↔
      0 < s₁ ∧ s₁ < 1 ∧ s₁ ^ ((q - 1) / (p - 1)) ≤ s₂ ∧ s₂ < 1 := by
  have hp : 1 < p := hq.trans hqp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  rw [bellmanDomain_def]
  constructor
  · rintro ⟨hs₁0, hs₂0, h2, h3⟩
    have hs₂1 : s₂ < 1 := by
      by_contra! hge
      have : 1 ≤ s₂ ^ (p - 1) := Real.one_le_rpow hge hp1.le
      linarith
    have hrpow_le : s₁ ^ ((q - 1) / (p - 1)) ≤ s₂ := by
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hs₁0.le _) h2 (inv_pos.mpr hp1).le
      rw [← Real.rpow_mul hs₁0.le, ← Real.rpow_mul hs₂0.le,
        mul_inv_cancel₀ hp1.ne', Real.rpow_one, ← div_eq_mul_inv] at hpow
      exact hpow
    have hs₁1 : s₁ < 1 := by
      by_contra! hge
      have : 1 ≤ s₁ ^ ((q - 1) / (p - 1)) := Real.one_le_rpow hge (div_nonneg hq1.le hp1.le)
      linarith
    exact ⟨hs₁0, hs₁1, hrpow_le, hs₂1⟩
  · rintro ⟨hs₁0, _, hrpow_le, hs₂1⟩
    have hs₂0 : 0 < s₂ := (Real.rpow_pos_of_pos hs₁0 _).trans_le hrpow_le
    refine ⟨hs₁0, hs₂0, ?_, Real.rpow_lt_one hs₂0.le hs₂1 hp1⟩
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hs₁0.le _) hrpow_le hp1.le
    rw [← Real.rpow_mul hs₁0.le, div_mul_cancel₀ _ hp1.ne'] at hpow
    exact hpow

/-- First coordinate bound `s₁ ∈ (0, 1)` for `(s₁, s₂) ∈ bellmanDomain p q`. -/
theorem bellmanDomain_s₁_mem_Ioo {p q s₁ s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs : (s₁, s₂) ∈ bellmanDomain p q) : s₁ ∈ Ioo 0 1 :=
  let ⟨h1, h2, _, _⟩ := (mem_bellmanDomain_iff hq hqp).mp hs
  ⟨h1, h2⟩

/-- Second coordinate bound `s₂ ∈ (0, 1)` for `(s₁, s₂) ∈ bellmanDomain p q`. -/
theorem bellmanDomain_s₂_mem_Ioo {p q s₁ s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs : (s₁, s₂) ∈ bellmanDomain p q) : s₂ ∈ Ioo 0 1 := by
  obtain ⟨hs₁0, _, hrpow, hs₂1⟩ := (mem_bellmanDomain_iff hq hqp).mp hs
  exact ⟨(Real.rpow_pos_of_pos hs₁0 _).trans_le hrpow, hs₂1⟩

/-- Ratio bound `s₁ / s₂ ∈ (0, 1)` for `(s₁, s₂) ∈ bellmanDomain p q`. -/
theorem bellmanDomain_s₁_div_s₂_mem_Ioo {p q s₁ s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs : (s₁, s₂) ∈ bellmanDomain p q) : s₁ / s₂ ∈ Ioo 0 1 := by
  have hp : 1 < p := hq.trans hqp
  obtain ⟨hs₁0, hs₁1, hrpow, _⟩ := (mem_bellmanDomain_iff hq hqp).mp hs
  have hs₂0 : 0 < s₂ := (Real.rpow_pos_of_pos hs₁0 _).trans_le hrpow
  refine ⟨div_pos hs₁0 hs₂0, ?_⟩
  rw [div_lt_one hs₂0]
  have hexp : (q - 1) / (p - 1) < 1 := by
    rw [div_lt_one (sub_pos.mpr hp)]
    linarith
  exact (Real.rpow_lt_rpow_of_exponent_gt hs₁0 hs₁1 hexp).trans_le' (by rw [Real.rpow_one])
    |>.trans_le hrpow

/-- Key exponent inequality: for `1 < q < p` and `s₁ ∈ (0, 1)`,
`p * (s₁ / s₁ ^ ((q - 1) / (p - 1))) < q + (p - q) * s₁`. -/
theorem bellman_rpow_ineq (p q : ℝ) {s₁ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₁ : s₁ ∈ Ioo 0 1) :
    p * (s₁ / s₁ ^ ((q - 1) / (p - 1))) < q + (p - q) * s₁ := by
  have hp : 1 < p := hq.trans hqp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hpq : 0 < p - q := sub_pos.mpr hqp
  have hdiv_eq : s₁ / s₁ ^ ((q - 1) / (p - 1)) = s₁ ^ ((p - q) / (p - 1)) := by
    calc
      s₁ / s₁ ^ ((q - 1) / (p - 1)) = s₁ ^ (1 : ℝ) * s₁ ^ (-((q - 1) / (p - 1))) := by
        rw [Real.rpow_one, div_eq_mul_inv, Real.rpow_neg hs₁.1.le]
      _ = s₁ ^ (1 + -((q - 1) / (p - 1))) := (Real.rpow_add hs₁.1 _ _).symm
      _ = s₁ ^ ((p - q) / (p - 1)) := by
        congr 1
        field_simp [hp1.ne']
        ring
  rw [hdiv_eq]
  let g : ℝ → ℝ := fun x ↦ p * x ^ ((p - q) / (p - 1)) - (p - q) * x - q
  have hg_cont : ContinuousOn g (Icc s₁ 1) := by
    refine ContinuousOn.sub (ContinuousOn.sub ?_ (continuousOn_const.mul continuousOn_id))
      continuousOn_const
    exact continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
      (fun x hx ↦ Or.inl (hs₁.1.trans_le hx.1).ne'))
  have hg_mono : StrictMonoOn g (Icc s₁ 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc s₁ 1) hg_cont ?_
    intro x hx
    rw [interior_Icc] at hx
    have hx0 : 0 < x := hs₁.1.trans hx.1
    have hd1 : HasDerivAt (fun t : ℝ ↦ p * t ^ ((p - q) / (p - 1)))
        (p * (((p - q) / (p - 1)) * x ^ ((p - q) / (p - 1) - 1))) x :=
      (Real.hasDerivAt_rpow_const (Or.inl hx0.ne')).const_mul p
    have hd2 : HasDerivAt (fun t : ℝ ↦ (p - q) * t) ((p - q) * 1) x :=
      (hasDerivAt_id x).const_mul (p - q)
    have hd : HasDerivAt g
        (p * (((p - q) / (p - 1)) * x ^ ((p - q) / (p - 1) - 1)) - (p - q) * 1 - 0) x :=
      (hd1.sub hd2).sub (hasDerivAt_const x q)
    rw [hd.deriv]
    have hexp : (p - q) / (p - 1) - 1 = -((q - 1) / (p - 1)) := by
      field_simp [hp1.ne']
      ring
    rw [hexp]
    have hrpow_gt : 1 < x ^ (-((q - 1) / (p - 1))) := by
      rw [Real.rpow_neg hx0.le, one_lt_inv₀ (Real.rpow_pos_of_pos hx0 _)]
      exact Real.rpow_lt_one hx0.le hx.2 (div_pos hq1 hp1)
    have hp_gt : 1 < p / (p - 1) := one_lt_div_sub_one hp
    have hfactor : 1 < (p / (p - 1)) * x ^ (-((q - 1) / (p - 1))) := by nlinarith
    have heq : p * (((p - q) / (p - 1)) * x ^ (-((q - 1) / (p - 1)))) - (p - q) * 1 - 0 =
        (p - q) * ((p / (p - 1)) * x ^ (-((q - 1) / (p - 1))) - 1) := by ring
    rw [heq]
    exact mul_pos hpq (sub_pos.mpr hfactor)
  have hlt : g s₁ < g 1 := hg_mono ⟨le_rfl, hs₁.2.le⟩ ⟨hs₁.2.le, le_rfl⟩ hs₁.2
  have hg1 : g 1 = 0 := by simp [g]
  linarith

/-- Consequence on `bellmanDomain`: `p * (s₁ / s₂) < q + (p - q) * s₁`. -/
theorem bellman_div_lt {p q s₁ s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs : (s₁, s₂) ∈ bellmanDomain p q) :
    p * (s₁ / s₂) < q + (p - q) * s₁ := by
  have hp : 1 < p := hq.trans hqp
  obtain ⟨hs₁0, hs₁1, hrpow, _⟩ := (mem_bellmanDomain_iff hq hqp).mp hs
  have hrpow0 : 0 < s₁ ^ ((q - 1) / (p - 1)) := Real.rpow_pos_of_pos hs₁0 _
  have hdiv : s₁ / s₂ ≤ s₁ / s₁ ^ ((q - 1) / (p - 1)) :=
    div_le_div_of_nonneg_left hs₁0.le hrpow0 hrpow
  have hp0 : 0 < p := zero_lt_one.trans hp
  exact (mul_le_mul_of_nonneg_left hdiv hp0.le).trans_lt
    (bellman_rpow_ineq p q hq hqp ⟨hs₁0, hs₁1⟩)

/-- The intermediate argument `τ(s₁, s₂, t) = ((p - q) / p) * ((t^p - s₁) / (t^(p-q) - s₁/s₂))`.
-/
noncomputable def bellmanTau (p q s₁ s₂ t : ℝ) : ℝ :=
  ((p - q) / p) * ((t ^ p - s₁) / (t ^ (p - q) - s₁ / s₂))

/-- Definitional expansion of `bellmanTau`. -/
theorem bellmanTau_def (p q s₁ s₂ t : ℝ) :
    bellmanTau p q s₁ s₂ t = ((p - q) / p) * ((t ^ p - s₁) / (t ^ (p - q) - s₁ / s₂)) := by rfl

/-- The left-hand side `Γ(s₁, s₂, t)` of the defining equation for `t(s₁, s₂)`. -/
noncomputable def bellmanGamma (p q s₁ s₂ t : ℝ) : ℝ :=
  q * (p * Real.melasOmega q (bellmanTau p q s₁ s₂ t) ^ (q - 1) -
    (p - 1) * Real.melasOmega q (bellmanTau p q s₁ s₂ t) ^ q) * (t ^ (p - q) - s₁ / s₂)

/-- Definitional expansion of `bellmanGamma`. -/
theorem bellmanGamma_def (p q s₁ s₂ t : ℝ) :
    bellmanGamma p q s₁ s₂ t =
      q * (p * Real.melasOmega q (bellmanTau p q s₁ s₂ t) ^ (q - 1) -
        (p - 1) * Real.melasOmega q (bellmanTau p q s₁ s₂ t) ^ q) *
        (t ^ (p - q) - s₁ / s₂) := by rfl

/-- The right-hand side `Δ(s₁, s₂) = (p - q) * s₁ * α_q(s₂)` of the defining equation for
`t(s₁, s₂)`. -/
noncomputable def bellmanDelta (p q s₁ s₂ : ℝ) : ℝ :=
  (p - q) * s₁ * Real.melasAlpha q s₂

/-- Definitional expansion of `bellmanDelta`. -/
theorem bellmanDelta_def (p q s₁ s₂ : ℝ) :
    bellmanDelta p q s₁ s₂ = (p - q) * s₁ * Real.melasAlpha q s₂ := by rfl

/-- The auxiliary function `F(τ)` arising in the partial derivative identity. -/
noncomputable def bellmanF (p q τ : ℝ) : ℝ :=
  (τ / (1 - Real.melasOmega q τ)) * (p - (q * (p - 1) / (q - 1)) * Real.melasOmega q τ) -
    q * (p * Real.melasOmega q τ ^ (q - 1) - (p - 1) * Real.melasOmega q τ ^ q)

/-- Definitional expansion of `bellmanF`. -/
theorem bellmanF_def (p q τ : ℝ) :
    bellmanF p q τ =
      (τ / (1 - Real.melasOmega q τ)) * (p - (q * (p - 1) / (q - 1)) * Real.melasOmega q τ) -
        q * (p * Real.melasOmega q τ ^ (q - 1) - (p - 1) * Real.melasOmega q τ ^ q) := by rfl

/-- The auxiliary function `A(s₂) = s₂ * (ω_q(s₂) / ((q - 1) * (ω_q(s₂) - 1)) + ω_q(s₂)^q / s₂)`.
-/
noncomputable def bellmanA (q s₂ : ℝ) : ℝ :=
  s₂ * (Real.melasOmega q s₂ / ((q - 1) * (Real.melasOmega q s₂ - 1)) +
    Real.melasOmega q s₂ ^ q / s₂)

/-- Definitional expansion of `bellmanA`. -/
theorem bellmanA_def (q s₂ : ℝ) :
    bellmanA q s₂ =
      s₂ * (Real.melasOmega q s₂ / ((q - 1) * (Real.melasOmega q s₂ - 1)) +
        Real.melasOmega q s₂ ^ q / s₂) := by rfl

/-- The auxiliary expression `E₁(s₁, s₂, t) = p * (s₁ / s₂) * t^q - q * t^p - (p - q) * s₁`. -/
noncomputable def bellmanE1 (p q s₁ s₂ t : ℝ) : ℝ :=
  p * (s₁ / s₂) * t ^ q - q * t ^ p - (p - q) * s₁

/-- Definitional expansion of `bellmanE1`. -/
theorem bellmanE1_def (p q s₁ s₂ t : ℝ) :
    bellmanE1 p q s₁ s₂ t = p * (s₁ / s₂) * t ^ q - q * t ^ p - (p - q) * s₁ := by rfl

/-- The denominator factor `Δ₁(s₁, s₂, t)` multiplying `∂t/∂s₂` in the implicit derivative
identity. -/
noncomputable def bellmanDelta1 (p q s₁ s₂ t : ℝ) : ℝ :=
  q * (p - (p - 1) * Real.melasOmega q (bellmanTau p q s₁ s₂ t)) *
      Real.melasOmega q (bellmanTau p q s₁ s₂ t) ^ (q - 1) +
    (p - (q * (p - 1) / (q - 1)) * Real.melasOmega q (bellmanTau p q s₁ s₂ t)) *
      ((bellmanTau p q s₁ s₂ t - t ^ q) /
        (Real.melasOmega q (bellmanTau p q s₁ s₂ t) - 1))

/-- Definitional expansion of `bellmanDelta1`. -/
theorem bellmanDelta1_def (p q s₁ s₂ t : ℝ) :
    bellmanDelta1 p q s₁ s₂ t =
      q * (p - (p - 1) * Real.melasOmega q (bellmanTau p q s₁ s₂ t)) *
          Real.melasOmega q (bellmanTau p q s₁ s₂ t) ^ (q - 1) +
        (p - (q * (p - 1) / (q - 1)) * Real.melasOmega q (bellmanTau p q s₁ s₂ t)) *
          ((bellmanTau p q s₁ s₂ t - t ^ q) /
            (Real.melasOmega q (bellmanTau p q s₁ s₂ t) - 1)) := by rfl

/-- Positivity of `t ^ (p - q) - s₁ / s₂` for `(s₁, s₂) ∈ bellmanDomain p q` and `t ≥ 1`. -/
theorem bellman_den_pos {p q s₁ s₂ t : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs : (s₁, s₂) ∈ bellmanDomain p q) (ht : 1 ≤ t) :
    0 < t ^ (p - q) - s₁ / s₂ := by
  have hpq : 0 < p - q := sub_pos.mpr hqp
  have hdiv := bellmanDomain_s₁_div_s₂_mem_Ioo hq hqp hs
  have htpow : 1 ≤ t ^ (p - q) := Real.one_le_rpow ht hpq.le
  linarith [hdiv.2]

/-- Negativity `bellmanE1 p q s₁ s₂ t < 0` for all `(s₁, s₂) ∈ bellmanDomain p q` and `t ≥ 1`. -/
theorem bellmanE1_neg {p q s₁ s₂ t : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs : (s₁, s₂) ∈ bellmanDomain p q) (ht : 1 ≤ t) :
    bellmanE1 p q s₁ s₂ t < 0 := by
  have hp : 1 < p := hq.trans hqp
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hpq : 0 < p - q := sub_pos.mpr hqp
  have hdiv := bellmanDomain_s₁_div_s₂_mem_Ioo hq hqp hs
  have h1 : bellmanE1 p q s₁ s₂ 1 < 0 := by
    have hlt := bellman_div_lt hq hqp hs
    rw [bellmanE1_def, Real.one_rpow, Real.one_rpow, mul_one, mul_one]
    linarith
  rcases eq_or_lt_of_le ht with rfl | ht_gt
  · exact h1
  · let φ : ℝ → ℝ := bellmanE1 p q s₁ s₂
    have hφ_def : φ = fun x ↦ p * (s₁ / s₂) * x ^ q - q * x ^ p - (p - q) * s₁ := by
      ext x
      exact bellmanE1_def p q s₁ s₂ x
    have hφ_cont : ContinuousOn φ (Icc 1 t) := by
      rw [hφ_def]
      refine ContinuousOn.sub (ContinuousOn.sub ?_ ?_) continuousOn_const
      · exact continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
          (fun x hx ↦ Or.inl (zero_lt_one.trans_le hx.1).ne'))
      · exact continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
          (fun x hx ↦ Or.inl (zero_lt_one.trans_le hx.1).ne'))
    have hφ_anti : StrictAntiOn φ (Icc 1 t) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc 1 t) hφ_cont ?_
      intro u hu
      rw [interior_Icc] at hu
      have hu0 : 0 < u := zero_lt_one.trans hu.1
      have hd1 : HasDerivAt (fun x : ℝ ↦ p * (s₁ / s₂) * x ^ q)
          (p * (s₁ / s₂) * (q * u ^ (q - 1))) u :=
        (Real.hasDerivAt_rpow_const (Or.inl hu0.ne')).const_mul (p * (s₁ / s₂))
      have hd2 : HasDerivAt (fun x : ℝ ↦ q * x ^ p) (q * (p * u ^ (p - 1))) u :=
        (Real.hasDerivAt_rpow_const (Or.inl hu0.ne')).const_mul q
      have hd : HasDerivAt φ
          (p * (s₁ / s₂) * (q * u ^ (q - 1)) - q * (p * u ^ (p - 1)) - 0) u := by
        have hd_raw := (hd1.sub hd2).sub (hasDerivAt_const u ((p - q) * s₁))
        have hfn : ((fun x ↦ p * (s₁ / s₂) * x ^ q) - (fun x ↦ q * x ^ p)) -
            (fun _ ↦ (p - q) * s₁) = φ := by
          ext x
          exact (bellmanE1_def p q s₁ s₂ x).symm
        rwa [hfn] at hd_raw
      rw [hd.deriv]
      have hpow : u ^ (p - 1) = u ^ (q - 1) * u ^ (p - q) := by
        rw [← Real.rpow_add hu0]
        congr 1
        ring
      have hupq : 1 < u ^ (p - q) := Real.one_lt_rpow hu.1 hpq
      have hfactor : s₁ / s₂ < u ^ (p - q) := hdiv.2.trans hupq
      have hq_rpow : 0 < q * p * u ^ (q - 1) :=
        mul_pos (mul_pos hq0 hp0) (Real.rpow_pos_of_pos hu0 _)
      have heq : p * (s₁ / s₂) * (q * u ^ (q - 1)) - q * (p * u ^ (p - 1)) - 0 =
          -(q * p * u ^ (q - 1) * (u ^ (p - q) - s₁ / s₂)) := by
        rw [hpow]
        ring
      rw [heq]
      exact neg_neg_of_pos (mul_pos hq_rpow (sub_pos.mpr hfactor))
    exact (hφ_anti ⟨le_rfl, ht_gt.le⟩ ⟨ht_gt.le, le_rfl⟩ ht_gt).trans h1

/-- Derivative of `t ↦ bellmanTau p q s₁ s₂ t` for `t ≥ 1`. -/
theorem hasDerivAt_bellmanTau_t {p q s₁ s₂ t : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs : (s₁, s₂) ∈ bellmanDomain p q) (ht : 1 ≤ t) :
    HasDerivAt (bellmanTau p q s₁ s₂)
      (((p - q) / p) * (t ^ (p - q - 1) * (-bellmanE1 p q s₁ s₂ t)) /
        (t ^ (p - q) - s₁ / s₂) ^ 2) t := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hden : t ^ (p - q) - s₁ / s₂ ≠ 0 := (bellman_den_pos hq hqp hs ht).ne'
  have hd_num : HasDerivAt (fun u : ℝ ↦ u ^ p - s₁) (p * t ^ (p - 1) - 0) t :=
    (Real.hasDerivAt_rpow_const (Or.inl ht0.ne')).sub (hasDerivAt_const t s₁)
  have hd_den : HasDerivAt (fun u : ℝ ↦ u ^ (p - q) - s₁ / s₂)
      ((p - q) * t ^ (p - q - 1) - 0) t :=
    (Real.hasDerivAt_rpow_const (Or.inl ht0.ne')).sub (hasDerivAt_const t (s₁ / s₂))
  have hd := (hd_num.div hd_den hden).const_mul ((p - q) / p)
  convert hd using 1
  · ext u
    exact (bellmanTau_def p q s₁ s₂ u).symm
  have hpow1 : t ^ (p - 1) = t ^ (p - q - 1) * t ^ q := by
    rw [← Real.rpow_add ht0]
    congr 1
    ring
  have hpow2 : t ^ p = t ^ (p - q - 1) * t ^ (q + 1) := by
    rw [← Real.rpow_add ht0]
    congr 1
    ring
  have hpow3 : t ^ (p - q) = t ^ (p - q - 1) * t := by
    calc
      t ^ (p - q) = t ^ ((p - q - 1) + 1) := by congr 1; ring
      _ = t ^ (p - q - 1) * t ^ (1 : ℝ) := Real.rpow_add ht0 _ _
      _ = t ^ (p - q - 1) * t := by rw [Real.rpow_one]
  have hpow4 : t ^ (q + 1) = t ^ q * t := by
    rw [Real.rpow_add ht0, Real.rpow_one]
  rw [bellmanE1_def, hpow1, hpow2, hpow3, hpow4]
  field_simp [hden]
  ring

/-- Strict monotonicity of `t ↦ bellmanTau p q s₁ s₂ t` on `[1, +∞)`. -/
theorem strictMonoOn_bellmanTau_t {p q s₁ s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs : (s₁, s₂) ∈ bellmanDomain p q) :
    StrictMonoOn (bellmanTau p q s₁ s₂) (Ici 1) := by
  have hp : 1 < p := hq.trans hqp
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpq : 0 < p - q := sub_pos.mpr hqp
  refine strictMonoOn_of_deriv_pos (convex_Ici 1) ?_ ?_
  · intro t ht
    exact (hasDerivAt_bellmanTau_t hq hqp hs ht).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    rw [(hasDerivAt_bellmanTau_t hq hqp hs ht.le).deriv]
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hE1 : 0 < -bellmanE1 p q s₁ s₂ t := neg_pos.mpr (bellmanE1_neg hq hqp hs ht.le)
    have hden : 0 < (t ^ (p - q) - s₁ / s₂) ^ 2 := sq_pos_of_pos (bellman_den_pos hq hqp hs ht.le)
    exact div_pos (mul_pos (div_pos hpq hp0) (mul_pos (Real.rpow_pos_of_pos ht0 _) hE1)) hden

/-- At `t = 1`, `bellmanTau p q s₁ s₂ 1 ∈ (0, 1)`. -/
theorem bellmanTau_one_mem_Ioo {p q s₁ s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs : (s₁, s₂) ∈ bellmanDomain p q) :
    bellmanTau p q s₁ s₂ 1 ∈ Ioo 0 1 := by
  have hp : 1 < p := hq.trans hqp
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpq : 0 < p - q := sub_pos.mpr hqp
  have hs₁ := bellmanDomain_s₁_mem_Ioo hq hqp hs
  have hdiv := bellmanDomain_s₁_div_s₂_mem_Ioo hq hqp hs
  rw [bellmanTau_def, Real.one_rpow, Real.one_rpow]
  refine ⟨mul_pos (div_pos hpq hp0) (div_pos (sub_pos.mpr hs₁.2) (sub_pos.mpr hdiv.2)), ?_⟩
  have hlt := bellman_div_lt hq hqp hs
  rw [div_mul_div_comm, div_lt_one (mul_pos hp0 (sub_pos.mpr hdiv.2))]
  nlinarith

/-- Identity `τ - t^q = E₁(s₁, s₂, t) / (p * (t^(p-q) - s₁/s₂))`. -/
theorem bellmanTau_sub_rpow_eq {p q s₁ s₂ t : ℝ} (hp0 : p ≠ 0)
    (hden : t ^ (p - q) - s₁ / s₂ ≠ 0) (ht : 0 < t) :
    bellmanTau p q s₁ s₂ t - t ^ q =
      bellmanE1 p q s₁ s₂ t / (p * (t ^ (p - q) - s₁ / s₂)) := by
  rw [bellmanTau_def, bellmanE1_def]
  have hpow : t ^ p = t ^ q * t ^ (p - q) := by
    rw [← Real.rpow_add ht]
    congr 1
    ring
  rw [hpow]
  field_simp [hp0, hden]
  ring

/-- Expression for `bellmanDelta1` along the solution curve `Γ = Δ`. -/
theorem bellmanDelta1_eq {p q s₁ s₂ t : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs : (s₁, s₂) ∈ bellmanDomain p q) (ht : 1 ≤ t)
    (hτ : bellmanTau p q s₁ s₂ t ∈ Ioo 0 1)
    (heq : bellmanGamma p q s₁ s₂ t = bellmanDelta p q s₁ s₂) :
    bellmanDelta1 p q s₁ s₂ t =
      bellmanDelta p q s₁ s₂ / (t ^ (p - q) - s₁ / s₂) -
        ((q * (p - 1) / (q - 1)) * Real.melasOmega q (bellmanTau p q s₁ s₂ t) - p) *
          (1 / (Real.melasOmega q (bellmanTau p q s₁ s₂ t) - 1)) *
          (bellmanE1 p q s₁ s₂ t / (p * (t ^ (p - q) - s₁ / s₂))) := by
  have hp : 1 < p := hq.trans hqp
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hden : t ^ (p - q) - s₁ / s₂ ≠ 0 := (bellman_den_pos hq hqp hs ht).ne'
  have hw_sub : Real.melasOmega q (bellmanTau p q s₁ s₂ t) - 1 ≠ 0 :=
    (sub_pos.mpr (Real.melasOmega_mem_Ioo hq hτ).1).ne'
  have hfirst :
      q * (p - (p - 1) * Real.melasOmega q (bellmanTau p q s₁ s₂ t)) *
        Real.melasOmega q (bellmanTau p q s₁ s₂ t) ^ (q - 1) =
      bellmanDelta p q s₁ s₂ / (t ^ (p - q) - s₁ / s₂) := by
    rw [← heq, bellmanGamma_def]
    have hw0 : 0 < Real.melasOmega q (bellmanTau p q s₁ s₂ t) :=
      zero_lt_one.trans (Real.melasOmega_mem_Ioo hq hτ).1
    have hpow : Real.melasOmega q (bellmanTau p q s₁ s₂ t) ^ q =
        Real.melasOmega q (bellmanTau p q s₁ s₂ t) ^ (q - 1) *
          Real.melasOmega q (bellmanTau p q s₁ s₂ t) := by
      calc
        Real.melasOmega q (bellmanTau p q s₁ s₂ t) ^ q =
            Real.melasOmega q (bellmanTau p q s₁ s₂ t) ^ ((q - 1) + 1) := by congr 1; ring
        _ = Real.melasOmega q (bellmanTau p q s₁ s₂ t) ^ (q - 1) *
            Real.melasOmega q (bellmanTau p q s₁ s₂ t) ^ (1 : ℝ) := Real.rpow_add hw0 _ _
        _ = Real.melasOmega q (bellmanTau p q s₁ s₂ t) ^ (q - 1) *
            Real.melasOmega q (bellmanTau p q s₁ s₂ t) := by rw [Real.rpow_one]
    rw [hpow]
    field_simp [hden]
  rw [bellmanDelta1_def, hfirst, bellmanTau_sub_rpow_eq hp0 hden ht0]
  field_simp [hw_sub, hden, hp0]
  ring

/-- Positivity `0 < bellmanDelta1 p q s₁ s₂ t` along `Γ = Δ`. -/
theorem bellmanDelta1_pos {p q s₁ s₂ t : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs : (s₁, s₂) ∈ bellmanDomain p q) (ht : 1 ≤ t)
    (hτ : bellmanTau p q s₁ s₂ t ∈ Ioo 0 1)
    (heq : bellmanGamma p q s₁ s₂ t = bellmanDelta p q s₁ s₂) :
    0 < bellmanDelta1 p q s₁ s₂ t := by
  have hp : 1 < p := hq.trans hqp
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hpq : 0 < p - q := sub_pos.mpr hqp
  have hs₁ := bellmanDomain_s₁_mem_Ioo hq hqp hs
  have hs₂ := bellmanDomain_s₂_mem_Ioo hq hqp hs
  have hden := bellman_den_pos hq hqp hs ht
  have hw := Real.melasOmega_mem_Ioo hq hτ
  rw [bellmanDelta1_eq hq hqp hs ht hτ heq, bellmanDelta_def]
  have hterm1 : 0 < (p - q) * s₁ * Real.melasAlpha q s₂ / (t ^ (p - q) - s₁ / s₂) :=
    div_pos (mul_pos (mul_pos hpq hs₁.1) (Real.melasAlpha_pos hq hs₂)) hden
  have hcoeff : 0 <
      (q * (p - 1) / (q - 1)) * Real.melasOmega q (bellmanTau p q s₁ s₂ t) - p := by
    have h1 : q * (p - 1) / (q - 1) - p = (p - q) / (q - 1) := by
      field_simp [hq1.ne']
      ring
    have h2 : q * (p - 1) / (q - 1) < (q * (p - 1) / (q - 1)) *
        Real.melasOmega q (bellmanTau p q s₁ s₂ t) :=
      lt_mul_of_one_lt_right (div_pos (mul_pos (zero_lt_one.trans hq) (sub_pos.mpr hp)) hq1) hw.1
    linarith [div_pos hpq hq1]
  have hterm2 : 0 < ((q * (p - 1) / (q - 1)) * Real.melasOmega q (bellmanTau p q s₁ s₂ t) - p) *
      (1 / (Real.melasOmega q (bellmanTau p q s₁ s₂ t) - 1)) *
      (-(bellmanE1 p q s₁ s₂ t / (p * (t ^ (p - q) - s₁ / s₂)))) := by
    refine mul_pos (mul_pos hcoeff (one_div_pos.mpr (sub_pos.mpr hw.1))) ?_
    rw [neg_pos]
    exact div_neg_of_neg_of_pos (bellmanE1_neg hq hqp hs ht) (mul_pos hp0 hden)
  linarith

/-- The auxiliary function `ψ(u) = u^p - (p / (p - q)) * u^(p - q)` defining `t₀(s₁, s₂)`. -/
noncomputable def bellmanT0Psi (p q u : ℝ) : ℝ :=
  u ^ p - (p / (p - q)) * u ^ (p - q)

/-- Definitional expansion of `bellmanT0Psi`. -/
theorem bellmanT0Psi_def (p q u : ℝ) :
    bellmanT0Psi p q u = u ^ p - (p / (p - q)) * u ^ (p - q) := by rfl

/-- Derivative of `bellmanT0Psi p q` for `0 < u`. -/
theorem hasDerivAt_bellmanT0Psi {p q u : ℝ} (hpq : p - q ≠ 0) (hu : 0 < u) :
    HasDerivAt (bellmanT0Psi p q) (p * u ^ (p - q - 1) * (u ^ q - 1)) u := by
  have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ p) (p * u ^ (p - 1)) u :=
    Real.hasDerivAt_rpow_const (Or.inl hu.ne')
  have hd2 : HasDerivAt (fun x : ℝ ↦ (p / (p - q)) * x ^ (p - q))
      ((p / (p - q)) * ((p - q) * u ^ (p - q - 1))) u :=
    (Real.hasDerivAt_rpow_const (Or.inl hu.ne')).const_mul (p / (p - q))
  have hd := hd1.sub hd2
  have hfun : ((fun x : ℝ ↦ x ^ p) - fun x : ℝ ↦ (p / (p - q)) * x ^ (p - q)) =
      bellmanT0Psi p q := by
    ext x
    exact (bellmanT0Psi_def p q x).symm
  rw [hfun] at hd
  convert hd using 1
  have hpow1 : u ^ (p - 1) = u ^ (p - q - 1) * u ^ q := by
    rw [← Real.rpow_add hu]
    congr 1
    ring
  rw [hpow1]
  field_simp [hpq]

/-- Strict derivative of `bellmanT0Psi p q` for `0 < u`. -/
theorem hasStrictDerivAt_bellmanT0Psi {p q u : ℝ} (hpq : p - q ≠ 0) (hu : 0 < u) :
    HasStrictDerivAt (bellmanT0Psi p q) (p * u ^ (p - q - 1) * (u ^ q - 1)) u := by
  have hd1 : HasStrictDerivAt (fun x : ℝ ↦ x ^ p) (p * u ^ (p - 1)) u :=
    Real.hasStrictDerivAt_rpow_const (Or.inl hu.ne')
  have hd2 : HasStrictDerivAt (fun x : ℝ ↦ (p / (p - q)) * x ^ (p - q))
      ((p / (p - q)) * ((p - q) * u ^ (p - q - 1))) u :=
    (Real.hasStrictDerivAt_rpow_const (Or.inl hu.ne')).const_mul (p / (p - q))
  have hd := hd1.sub hd2
  have hfun : ((fun x : ℝ ↦ x ^ p) - fun x : ℝ ↦ (p / (p - q)) * x ^ (p - q)) =
      bellmanT0Psi p q := by
    ext x
    exact (bellmanT0Psi_def p q x).symm
  rw [hfun] at hd
  convert hd using 1
  have hpow1 : u ^ (p - 1) = u ^ (p - q - 1) * u ^ q := by
    rw [← Real.rpow_add hu]
    congr 1
    ring
  rw [hpow1]
  field_simp [hpq]

/-- Strict monotonicity of `bellmanT0Psi p q` on `[1, +∞)` for `1 < q < p`. -/
theorem strictMonoOn_bellmanT0Psi {p q : ℝ} (hq : 1 < q) (hqp : q < p) :
    StrictMonoOn (bellmanT0Psi p q) (Ici 1) := by
  have hp : 1 < p := hq.trans hqp
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hpq : p - q ≠ 0 := (sub_pos.mpr hqp).ne'
  refine strictMonoOn_of_deriv_pos (convex_Ici 1) ?_ ?_
  · intro u hu
    exact (hasDerivAt_bellmanT0Psi hpq (zero_lt_one.trans_le hu)).continuousAt.continuousWithinAt
  · intro u hu
    rw [interior_Ici] at hu
    have hu0 : 0 < u := zero_lt_one.trans hu
    rw [(hasDerivAt_bellmanT0Psi hpq hu0).deriv]
    exact mul_pos (mul_pos hp0 (Real.rpow_pos_of_pos hu0 _))
      (sub_pos.mpr (Real.one_lt_rpow hu hq0))

/-- The boundary root `t₀(s₁, s₂) > 1` solving `u^p - (p/(p-q)) * u^(p-q) = s₁ - (p/(p-q)) *
(s₁ / s₂)` on `[1, +∞)`. -/
noncomputable def bellmanT0 (p q s₁ s₂ : ℝ) : ℝ :=
  Function.invFunOn (bellmanT0Psi p q) (Ici 1) (s₁ - (p / (p - q)) * (s₁ / s₂))

/-- Definitional expansion of `bellmanT0`. -/
theorem bellmanT0_def (p q s₁ s₂ : ℝ) :
    bellmanT0 p q s₁ s₂ =
      Function.invFunOn (bellmanT0Psi p q) (Ici 1) (s₁ - (p / (p - q)) * (s₁ / s₂)) := by rfl

private lemma exists_bellmanT0 {p q s₁ s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs : (s₁, s₂) ∈ bellmanDomain p q) :
    ∃ u ∈ Ici (1 : ℝ), bellmanT0Psi p q u = s₁ - (p / (p - q)) * (s₁ / s₂) := by
  have hp : 1 < p := hq.trans hqp
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpq : 0 < p - q := sub_pos.mpr hqp
  set rhs := s₁ - (p / (p - q)) * (s₁ / s₂)
  have hrhs_gt : bellmanT0Psi p q 1 < rhs := by
    have hlt := bellman_div_lt hq hqp hs
    rw [bellmanT0Psi_def, Real.one_rpow, Real.one_rpow, mul_one]
    have hmul : (p - q) * (1 - p / (p - q)) < (p - q) * (s₁ - p / (p - q) * (s₁ / s₂)) := by
      have hl : (p - q) * (1 - p / (p - q)) = -q := by
        field_simp [hpq.ne']
        ring
      have hr : (p - q) * (s₁ - p / (p - q) * (s₁ / s₂)) = (p - q) * s₁ - p * (s₁ / s₂) := by
        field_simp [hpq.ne']
      rw [hl, hr]
      linarith
    exact lt_of_mul_lt_mul_left hmul hpq.le
  set M := max 2 (rhs + 2 * (p / (p - q)) + 1)
  have hM1 : 1 ≤ M := le_trans (by norm_num) (le_max_left 2 _)
  have hM0 : 0 < M := zero_lt_one.trans_le hM1
  have hM_ge : rhs + 2 * (p / (p - q)) + 1 ≤ M := le_max_right _ _
  have hMq_ge : M ≤ M ^ q := Real.self_le_rpow_of_one_le hM1 hq.le
  have hMpq : 1 ≤ M ^ (p - q) := Real.one_le_rpow hM1 hpq.le
  have hrhs_le : rhs ≤ bellmanT0Psi p q M := by
    have hMp : M ^ p = M ^ (p - q) * M ^ q := by
      rw [← Real.rpow_add hM0]
      congr 1
      ring
    have h1_psi : bellmanT0Psi p q 1 = -(q / (p - q)) := by
      rw [bellmanT0Psi_def, Real.one_rpow, Real.one_rpow, mul_one]
      field_simp [hpq.ne']
      ring
    rw [h1_psi] at hrhs_gt
    have hqpq_lt : q / (p - q) < p / (p - q) := div_lt_div_of_pos_right hqp hpq
    have hM_lower : p / (p - q) ≤ M ^ q := by
      calc
        p / (p - q) ≤ -(q / (p - q)) + 2 * (p / (p - q)) + 1 := by linarith
        _ ≤ rhs + 2 * (p / (p - q)) + 1 := by linarith
        _ ≤ M := hM_ge
        _ ≤ M ^ q := hMq_ge
    have hnonneg : 0 ≤ M ^ q - p / (p - q) := sub_nonneg.mpr hM_lower
    have hppq_pos : 0 < p / (p - q) := div_pos hp0 hpq
    calc
      rhs ≤ M ^ q - p / (p - q) := by linarith
      _ ≤ M ^ (p - q) * (M ^ q - p / (p - q)) := le_mul_of_one_le_left hnonneg hMpq
      _ = bellmanT0Psi p q M := by rw [bellmanT0Psi_def, hMp]; ring
  have hcont : ContinuousOn (bellmanT0Psi p q) (Icc 1 M) := fun u hu ↦
    (hasDerivAt_bellmanT0Psi hpq.ne' (zero_lt_one.trans_le hu.1)).continuousAt.continuousWithinAt
  obtain ⟨u, huIcc, hu_eq⟩ := intermediate_value_Icc hM1 hcont ⟨hrhs_gt.le, hrhs_le⟩
  exact ⟨u, huIcc.1, hu_eq⟩

/-- Defining equation satisfied by `bellmanT0 p q s₁ s₂` on `bellmanDomain p q`. -/
theorem bellmanT0_spec {p q s₁ s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs : (s₁, s₂) ∈ bellmanDomain p q) :
    bellmanT0 p q s₁ s₂ ^ p - (p / (p - q)) * bellmanT0 p q s₁ s₂ ^ (p - q) =
      s₁ - (p / (p - q)) * (s₁ / s₂) := by
  rw [bellmanT0_def, ← bellmanT0Psi_def]
  exact Function.invFunOn_eq (exists_bellmanT0 hq hqp hs)

/-- Lower bound `1 < bellmanT0 p q s₁ s₂` on `bellmanDomain p q`. -/
theorem bellmanT0_gt_one {p q s₁ s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs : (s₁, s₂) ∈ bellmanDomain p q) :
    1 < bellmanT0 p q s₁ s₂ := by
  have hpq : 0 < p - q := sub_pos.mpr hqp
  have hge : 1 ≤ bellmanT0 p q s₁ s₂ := by
    rw [bellmanT0_def]
    exact Function.invFunOn_mem (exists_bellmanT0 hq hqp hs)
  refine lt_of_le_of_ne hge ?_
  rintro heq
  have hspec := bellmanT0_spec hq hqp hs
  rw [← heq, Real.one_rpow, Real.one_rpow, mul_one] at hspec
  have hlt := bellman_div_lt hq hqp hs
  have hmul : (p - q) * (1 - p / (p - q)) = (p - q) * (s₁ - p / (p - q) * (s₁ / s₂)) :=
    congrArg (fun x ↦ (p - q) * x) hspec
  have hl : (p - q) * (1 - p / (p - q)) = -q := by
    field_simp [hpq.ne']
    ring
  have hr : (p - q) * (s₁ - p / (p - q) * (s₁ / s₂)) = (p - q) * s₁ - p * (s₁ / s₂) := by
    field_simp [hpq.ne']
  rw [hl, hr] at hmul
  linarith

/-- Uniqueness characterization of `bellmanT0 p q s₁ s₂` on `[1, +∞)`. -/
theorem bellmanT0_unique {p q s₁ s₂ u : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs : (s₁, s₂) ∈ bellmanDomain p q) (hu : 1 ≤ u)
    (heq : u ^ p - (p / (p - q)) * u ^ (p - q) = s₁ - (p / (p - q)) * (s₁ / s₂)) :
    u = bellmanT0 p q s₁ s₂ := by
  have hmono := (strictMonoOn_bellmanT0Psi hq hqp).injOn
  have ht0_ge : 1 ≤ bellmanT0 p q s₁ s₂ := (bellmanT0_gt_one hq hqp hs).le
  have heq' : bellmanT0Psi p q u = bellmanT0Psi p q (bellmanT0 p q s₁ s₂) := by
    rw [bellmanT0Psi_def, bellmanT0Psi_def, heq, bellmanT0_spec hq hqp hs]
  exact hmono hu ht0_ge heq'

/-- Evaluation `bellmanTau p q s₁ s₂ (bellmanT0 p q s₁ s₂) = 1`. -/
theorem bellmanTau_bellmanT0 {p q s₁ s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs : (s₁, s₂) ∈ bellmanDomain p q) :
    bellmanTau p q s₁ s₂ (bellmanT0 p q s₁ s₂) = 1 := by
  have hp : 1 < p := hq.trans hqp
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hpq : p - q ≠ 0 := (sub_pos.mpr hqp).ne'
  have ht0 := bellmanT0_gt_one hq hqp hs
  have hden : bellmanT0 p q s₁ s₂ ^ (p - q) - s₁ / s₂ ≠ 0 :=
    (bellman_den_pos hq hqp hs ht0.le).ne'
  have hspec := bellmanT0_spec hq hqp hs
  have hnum : bellmanT0 p q s₁ s₂ ^ p - s₁ =
      (p / (p - q)) * (bellmanT0 p q s₁ s₂ ^ (p - q) - s₁ / s₂) := by
    linarith
  rw [bellmanTau_def, hnum]
  field_simp [hp0, hpq, hden]

/-- Evaluation `bellmanGamma p q s₁ s₂ (bellmanT0 p q s₁ s₂) = q * (t₀^(p-q) - s₁/s₂)`. -/
theorem bellmanGamma_bellmanT0 {p q s₁ s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs : (s₁, s₂) ∈ bellmanDomain p q) :
    bellmanGamma p q s₁ s₂ (bellmanT0 p q s₁ s₂) =
      q * (bellmanT0 p q s₁ s₂ ^ (p - q) - s₁ / s₂) := by
  rw [bellmanGamma_def, bellmanTau_bellmanT0 hq hqp hs, Real.melasOmega_one hq,
    Real.one_rpow, Real.one_rpow]
  ring

/-- Joint continuity of `(s₁, s₂) ↦ bellmanT0 p q s₁ s₂` on `bellmanDomain p q`. -/
theorem continuousOn_bellmanT0 {p q : ℝ} (hq : 1 < q) (hqp : q < p) :
    ContinuousOn (fun s : ℝ × ℝ ↦ bellmanT0 p q s.1 s.2) (bellmanDomain p q) := by
  rw [Metric.continuousOn_iff]
  intro s hs ε hε
  obtain ⟨hs₁0, _, _, _⟩ := (mem_bellmanDomain_iff hq hqp).mp hs
  have hs₂0 : 0 < s.2 := (bellmanDomain_s₂_mem_Ioo hq hqp hs).1
  set t₀ := bellmanT0 p q s.1 s.2
  have ht₀_gt : 1 < t₀ := bellmanT0_gt_one hq hqp hs
  let r : ℝ × ℝ → ℝ := fun u ↦ u.1 - (p / (p - q)) * (u.1 / u.2)
  have hr_cont : ContinuousAt r s :=
    continuousAt_fst.sub
      (continuousAt_const.mul (continuousAt_fst.div continuousAt_snd hs₂0.ne'))
  set δ₀ := min ((t₀ - 1) / 2) (ε / 2)
  have hδ₀ : 0 < δ₀ := lt_min (half_pos (sub_pos.mpr ht₀_gt)) (half_pos hε)
  set a := t₀ - δ₀
  set b := t₀ + δ₀
  have ha1 : 1 < a := by
    have : δ₀ ≤ (t₀ - 1) / 2 := min_le_left _ _
    linarith
  have hab_a : a < t₀ := by linarith
  have hab_b : t₀ < b := by linarith
  have hb1 : 1 ≤ b := ht₀_gt.le.trans hab_b.le
  have hmono := strictMonoOn_bellmanT0Psi hq hqp
  have hpsi_eq : bellmanT0Psi p q t₀ = r s := by
    rw [bellmanT0Psi_def]
    exact bellmanT0_spec hq hqp hs
  have hlt_a : bellmanT0Psi p q a < r s := hpsi_eq ▸ hmono ha1.le ht₀_gt.le hab_a
  have hlt_b : r s < bellmanT0Psi p q b := hpsi_eq ▸ hmono ht₀_gt.le hb1 hab_b
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp
    (hr_cont.eventually (Ioo_mem_nhds hlt_a hlt_b))
  refine ⟨δ, hδ_pos, fun y hy hyd ↦ ?_⟩
  have hry := hball hyd
  have hty_gt : 1 < bellmanT0 p q y.1 y.2 := bellmanT0_gt_one hq hqp hy
  have hty_spec : bellmanT0Psi p q (bellmanT0 p q y.1 y.2) = r y := by
    rw [bellmanT0Psi_def]
    exact bellmanT0_spec hq hqp hy
  have ha_lt_ty : a < bellmanT0 p q y.1 y.2 := by
    by_contra! hle
    have := hmono.monotoneOn hty_gt.le ha1.le hle
    linarith [hry.1]
  have hty_lt_b : bellmanT0 p q y.1 y.2 < b := by
    by_contra! hge
    have := hmono.monotoneOn hb1 hty_gt.le hge
    linarith [hry.2]
  rw [Real.dist_eq, abs_lt]
  have : δ₀ ≤ ε / 2 := min_le_right _ _
  constructor <;> linarith

/-- Continuity of `s₂ ↦ bellmanT0 p q s₁ s₂` on `[s₁ ^ ((q - 1) / (p - 1)), 1)`. -/
theorem continuousOn_bellmanT0_s2 {p q s₁ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₁ : s₁ ∈ Ioo 0 1) :
    ContinuousOn (bellmanT0 p q s₁) (Ico (s₁ ^ ((q - 1) / (p - 1))) 1) := by
  have hmaps : MapsTo (fun s₂ : ℝ ↦ (s₁, s₂)) (Ico (s₁ ^ ((q - 1) / (p - 1))) 1)
      (bellmanDomain p q) := fun s₂ hs₂ ↦
    (mem_bellmanDomain_iff hq hqp).mpr ⟨hs₁.1, hs₁.2, hs₂.1, hs₂.2⟩
  exact (continuousOn_bellmanT0 hq hqp).comp (continuousOn_const.prodMk continuousOn_id) hmaps

/-- Partial derivative of `bellmanT0 p q s₁` with respect to `s₂` on
`(s₁ ^ ((q - 1) / (p - 1)), 1)`. -/
theorem hasDerivAt_bellmanT0_s2 {p q s₁ s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₁ : s₁ ∈ Ioo 0 1) (hs₂ : s₂ ∈ Ioo (s₁ ^ ((q - 1) / (p - 1))) 1) :
    HasDerivAt (bellmanT0 p q s₁)
      (s₁ / ((p - q) * s₂ ^ 2 * bellmanT0 p q s₁ s₂ ^ (p - q - 1) *
        (bellmanT0 p q s₁ s₂ ^ q - 1))) s₂ := by
  have hp : 1 < p := hq.trans hqp
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hpq : 0 < p - q := sub_pos.mpr hqp
  have hs₂_pos : 0 < s₂ := (Real.rpow_pos_of_pos hs₁.1 _).trans hs₂.1
  have hsD : (s₁, s₂) ∈ bellmanDomain p q :=
    (mem_bellmanDomain_iff hq hqp).mpr ⟨hs₁.1, hs₁.2, hs₂.1.le, hs₂.2⟩
  set t₀ := bellmanT0 p q s₁ s₂
  have ht₀_gt : 1 < t₀ := bellmanT0_gt_one hq hqp hsD
  have ht₀_pos : 0 < t₀ := zero_lt_one.trans ht₀_gt
  set r : ℝ → ℝ := fun y ↦ s₁ - (p / (p - q)) * (s₁ / y)
  have hr_deriv : HasDerivAt r ((p / (p - q)) * (s₁ / s₂ ^ 2)) s₂ := by
    have hd_inv : HasDerivAt (fun y : ℝ ↦ y⁻¹) (-(s₂ ^ 2)⁻¹) s₂ :=
      hasDerivAt_inv hs₂_pos.ne'
    have hd_r : HasDerivAt (fun y : ℝ ↦ s₁ - (p / (p - q)) * (s₁ * y⁻¹))
        (0 - (p / (p - q)) * (s₁ * (-(s₂ ^ 2)⁻¹))) s₂ :=
      (hasDerivAt_const s₂ s₁).sub ((hd_inv.const_mul s₁).const_mul (p / (p - q)))
    have hfun : (fun y : ℝ ↦ s₁ - (p / (p - q)) * (s₁ * y⁻¹)) = r := by
      ext y
      simp [r, div_eq_mul_inv]
    rw [hfun] at hd_r
    convert hd_r using 1
    ring
  have hpsi_deriv := hasStrictDerivAt_bellmanT0Psi hpq.ne' ht₀_pos
  set d := p * t₀ ^ (p - q - 1) * (t₀ ^ q - 1)
  have hd_pos : 0 < d :=
    mul_pos (mul_pos hp0 (Real.rpow_pos_of_pos ht₀_pos _))
      (sub_pos.mpr (Real.one_lt_rpow ht₀_gt hq0))
  have hinv := hpsi_deriv.to_localInverse hd_pos.ne'
  have hpsi_eq : bellmanT0Psi p q t₀ = r s₂ := by
    rw [bellmanT0Psi_def]
    exact bellmanT0_spec hq hqp hsD
  rw [hpsi_eq] at hinv
  have hrt_r : ∀ᶠ u in 𝓝 (r s₂),
      bellmanT0Psi p q (hpsi_deriv.localInverse (bellmanT0Psi p q) d t₀ hd_pos.ne' u) = u := by
    have hrt := hpsi_deriv.eventually_right_inverse hd_pos.ne'
    rwa [hpsi_eq] at hrt
  have hloc_gt : ∀ᶠ u in 𝓝 (r s₂),
      1 < hpsi_deriv.localInverse (bellmanT0Psi p q) d t₀ hd_pos.ne' u := by
    refine hinv.hasDerivAt.continuousAt.eventually (Ioi_mem_nhds ?_)
    have hlinv := (hpsi_deriv.eventually_left_inverse hd_pos.ne').self_of_nhds
    rw [hpsi_eq] at hlinv
    rw [hlinv]
    exact ht₀_gt
  have hev : (hpsi_deriv.localInverse (bellmanT0Psi p q) d t₀ hd_pos.ne' ∘ r) =ᶠ[𝓝 s₂]
      bellmanT0 p q s₁ := by
    filter_upwards [Ioo_mem_nhds hs₂.1 hs₂.2,
      hr_deriv.continuousAt.eventually hrt_r,
      hr_deriv.continuousAt.eventually hloc_gt] with y hyIoo hrt hgt1
    have hyD : (s₁, y) ∈ bellmanDomain p q :=
      (mem_bellmanDomain_iff hq hqp).mpr ⟨hs₁.1, hs₁.2, hyIoo.1.le, hyIoo.2⟩
    rw [bellmanT0Psi_def] at hrt
    exact bellmanT0_unique hq hqp hyD hgt1.le hrt
  have hcomp := (hinv.hasDerivAt.comp s₂ hr_deriv).congr_of_eventuallyEq hev.symm
  convert hcomp using 1
  have ht₀_rpow_ne : (t₀ ^ (p - q - 1) : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ht₀_pos _).ne'
  have ht₀_sub_ne : t₀ ^ q - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_rpow ht₀_gt hq0)).ne'
  dsimp only [d]
  field_simp [hp0.ne', hpq.ne', hs₂_pos.ne', ht₀_rpow_ne, ht₀_sub_ne]

/-- Positivity `0 < deriv (bellmanT0 p q s₁) s₂` on `(s₁ ^ ((q - 1) / (p - 1)), 1)`. -/
theorem deriv_bellmanT0_s2_pos {p q s₁ s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₁ : s₁ ∈ Ioo 0 1) (hs₂ : s₂ ∈ Ioo (s₁ ^ ((q - 1) / (p - 1))) 1) :
    0 < deriv (bellmanT0 p q s₁) s₂ := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hpq : 0 < p - q := sub_pos.mpr hqp
  have hs₂_pos : 0 < s₂ := (Real.rpow_pos_of_pos hs₁.1 _).trans hs₂.1
  have hsD : (s₁, s₂) ∈ bellmanDomain p q :=
    (mem_bellmanDomain_iff hq hqp).mpr ⟨hs₁.1, hs₁.2, hs₂.1.le, hs₂.2⟩
  have ht₀ := bellmanT0_gt_one hq hqp hsD
  have ht₀0 : 0 < bellmanT0 p q s₁ s₂ := zero_lt_one.trans ht₀
  rw [(hasDerivAt_bellmanT0_s2 hq hqp hs₁ hs₂).deriv]
  exact div_pos hs₁.1
    (mul_pos (mul_pos (mul_pos hpq (sq_pos_of_pos hs₂_pos))
      (Real.rpow_pos_of_pos ht₀0 _))
      (sub_pos.mpr (Real.one_lt_rpow ht₀ hq0)))

end Papers.arxiv_2501_14236
