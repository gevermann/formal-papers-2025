module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongwei Chen, "Probabilistic Dual Frames
   and Minimization of Dual Frame Potentials", arXiv:2502.17760,
   https://arxiv.org/abs/2502.17760, DOI: https://doi.org/10.1007/s00041-025-10227-x. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17760.Defs
public import Mathlib.MeasureTheory.Function.EssSup

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Section 2: Probabilistic Dual Frames and Characterizations

This module formalizes the Section 2 results on probabilistic dual frames from Dongwei Chen,
*Probabilistic Dual Frames and Minimization of Dual Frame Potentials* (`arXiv:2502.17760`),
proved under standard Lean axioms on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

- `isProbDualFrameWrt_tfae`: five-way equivalence characterizing probabilistic dual frames
  with respect to a coupling $\gamma \in \Gamma(\mu, \nu)$.
- `isProbDualFrameWrt_of_dense_norm_sq`: dense-subset quadratic characterization when the
  cross-frame operator is self-adjoint.
- `integral_inner_eq_finrank`, `essSup_inner_ge_finrank`, `essSup_inner_eq_finrank_iff`,
  `lintegral_abs_inner_rpow_ge`, `essSup_abs_inner_rpow_ge`, `lintegral_abs_inner_rpow_eq_iff`,
  `essSup_abs_inner_rpow_eq_iff`, `integral_abs_inner_rpow_ge`, `integral_abs_inner_rpow_eq_iff`:
  trace identity, essential-supremum bounds, and strict $p$-th moment lower bounds.
- `exists_probDualFrame_not_pushforward`: concrete probabilistic dual frame that is not of
  pushforward type under any map $M : \mathbb{R} \to \mathbb{R}$.
- `pushforwardDualPerturb`, `isPushforwardProbDualFrame_pushforwardDualPerturb`,
  `isPushforwardProbDualFrame_iff_exists_perturb`: parametrization of all pushforward-type
  probabilistic dual frames.
- `exists_tight_midpoint_of_isBesselProbMeasure`,
  `exists_tight_midpoint_of_isBesselProbMeasure_one`: midpoint completion of a Bessel
  probability measure to a tight probabilistic frame.
- `isTightProbFrame_iff_smul_pushforwardDual`: characterization of tight probabilistic frames
  via scaled pushforward duals.
- `integral_inner_pushforwardDual_eq`: trace equality for pushforward-type dual frames.
- `integrable_norm_sub_mul_norm_of_pushforward`,
  `hasProbFrameBounds_of_pushforwardDual_perturbation_of_bessel`,
  `hasProbFrameBounds_of_pushforwardDual_perturbation`: perturbation stability of probabilistic
  frames via pushforward duals.

## Source correspondence

- Lemma 2.2 (`DualFrameEquivalence`, `JFAA_25034FIN.tex:214-234`, `arXiv:2502.17760`):
  `isProbDualFrameWrt_tfae`.
- Proposition 2.3 (`denseProperty`, `JFAA_25034FIN.tex:241-247, 790-826`, `arXiv:2502.17760`):
  `isProbDualFrameWrt_of_dense_norm_sq`.
- Lemma 2.4 (`tracelemma`, `JFAA_25034FIN.tex:252-287`, `arXiv:2502.17760`):
  `integral_inner_eq_finrank`, `essSup_inner_ge_finrank`, `essSup_inner_eq_finrank_iff`,
  `lintegral_abs_inner_rpow_ge`, `lintegral_abs_inner_rpow_eq_iff`,
  `essSup_abs_inner_rpow_ge`, `essSup_abs_inner_rpow_eq_iff`,
  `integral_abs_inner_rpow_ge`, `integral_abs_inner_rpow_eq_iff`.
- Section 2 non-pushforward remark (`JFAA_25034FIN.tex:315-316`, `arXiv:2502.17760`):
  `exists_probDualFrame_not_pushforward`.
- Corollary 2.6 (`pushforwardDuals`, `JFAA_25034FIN.tex:313-323`, `arXiv:2502.17760`):
  `pushforwardDualPerturb`, `isPushforwardProbDualFrame_pushforwardDualPerturb`,
  `isPushforwardProbDualFrame_iff_exists_perturb`.
- Lemma 2.7 (`Bessel_To_Tight`, `JFAA_25034FIN.tex:328-343`, `arXiv:2502.17760`):
  `exists_tight_midpoint_of_isBesselProbMeasure`,
  `exists_tight_midpoint_of_isBesselProbMeasure_one`.
- Lemma 2.8 (`JFAA_25034FIN.tex:351-364`, `arXiv:2502.17760`):
  `isTightProbFrame_iff_smul_pushforwardDual`.
- Lemma 2.9 (`traceEquality`, `JFAA_25034FIN.tex:367-379`, `arXiv:2502.17760`):
  `integral_inner_pushforwardDual_eq`.
- Proposition 2.10 (`dualperturbation`, `JFAA_25034FIN.tex:393-399, 828-866`, `arXiv:2502.17760`):
  `integrable_norm_sub_mul_norm_of_pushforward`,
  `hasProbFrameBounds_of_pushforwardDual_perturbation_of_bessel`,
  `hasProbFrameBounds_of_pushforwardDual_perturbation`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_17760

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

section EquivalenceAndDense

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Helper evaluating the adjoint of `crossFrameOp γ` on a vector `f`. -/
private theorem adjoint_crossFrameOp_apply {μ ν : Measure E} {γ : Measure (E × E)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν : TauCeti.HasFiniteMoment 2 ν)
    (hγ : TauCeti.IsCoupling γ μ ν) (f : E) :
    (crossFrameOp γ).adjoint f = ∫ p, ⟪p.1, f⟫_ℝ • p.2 ∂γ := by
  have hint : Integrable (fun p : E × E ↦ crossRankOneOp p.2 p.1) γ := by
    have h1 := integrable_crossRankOneOp hν hμ hγ.swap
    exact (integrable_map_measure h1.aestronglyMeasurable measurable_swap.aemeasurable).mp h1
  rw [adjoint_crossFrameOp hμ hν hγ, ContinuousLinearMap.integral_apply hint f]
  simp_rw [crossRankOneOp_apply]

/-- Five-way equivalence characterizing when a probability measure $\nu \in \mathcal{P}_2(E)$
is a probabilistic dual frame of a probabilistic frame $\mu$ with respect to a coupling
$\gamma \in \Gamma(\mu, \nu)$. -/
theorem isProbDualFrameWrt_tfae {μ ν : Measure E} {γ : Measure (E × E)}
    (hμ : IsProbFrame μ) [IsProbabilityMeasure ν]
    (hν : TauCeti.HasFiniteMoment 2 ν) (hγ : TauCeti.IsCoupling γ μ ν) :
    List.TFAE
      [IsProbDualFrameWrt μ ν γ,
       ∀ f : E, f = ∫ p, ⟪p.2, f⟫_ℝ • p.1 ∂γ,
       ∀ f : E, f = ∫ p, ⟪p.1, f⟫_ℝ • p.2 ∂γ,
       ∀ f g : E, ⟪f, g⟫_ℝ = ∫ p, ⟪p.1, g⟫_ℝ * ⟪p.2, f⟫_ℝ ∂γ,
       ∀ f g : E, ⟪f, g⟫_ℝ = ∫ p, ⟪p.2, g⟫_ℝ * ⟪p.1, f⟫_ℝ ∂γ] := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hadj1 : (1 : E →L[ℝ] E).adjoint = 1 := by
    rw [← ContinuousLinearMap.star_eq_adjoint, star_one]
  have h0 : IsProbDualFrameWrt μ ν γ ↔ crossFrameOp γ = 1 := by
    rw [isProbDualFrameWrt_iff]
    exact ⟨fun h ↦ h.2.2.2.2, fun h ↦ ⟨hμ, inferInstance, hν, hγ, h⟩⟩
  have h1 : (∀ f : E, f = ∫ p, ⟪p.2, f⟫_ℝ • p.1 ∂γ) ↔ crossFrameOp γ = 1 := by
    simp_rw [← crossFrameOp_apply hμ.hasFiniteMoment hν hγ]
    exact ⟨fun h ↦ by ext f; exact (h f).symm, fun h f ↦ by simp [h]⟩
  have h2 : (∀ f : E, f = ∫ p, ⟪p.1, f⟫_ℝ • p.2 ∂γ) ↔ crossFrameOp γ = 1 := by
    simp_rw [← adjoint_crossFrameOp_apply hμ.hasFiniteMoment hν hγ]
    constructor
    · intro h
      have hadj : (crossFrameOp γ).adjoint = 1 := by ext f; exact (h f).symm
      have h2' := congrArg ContinuousLinearMap.adjoint hadj
      simpa [hadj1] using h2'
    · intro h f; simp [h, hadj1]
  have h3 : (∀ f g : E, ⟪f, g⟫_ℝ = ∫ p, ⟪p.1, g⟫_ℝ * ⟪p.2, f⟫_ℝ ∂γ) ↔ crossFrameOp γ = 1 := by
    simp_rw [← inner_crossFrameOp_right hμ.hasFiniteMoment hν hγ]
    constructor
    · intro h
      ext f
      apply ext_inner_left ℝ
      intro g
      rw [one_apply_eq_self, real_inner_comm f g]
      exact (h f g).symm
    · intro h f g
      rw [h, one_apply_eq_self, real_inner_comm]
  have h4 : (∀ f g : E, ⟪f, g⟫_ℝ = ∫ p, ⟪p.2, g⟫_ℝ * ⟪p.1, f⟫_ℝ ∂γ) ↔ crossFrameOp γ = 1 := by
    have hrw : ∀ f g : E,
        ∫ p, ⟪p.2, g⟫_ℝ * ⟪p.1, f⟫_ℝ ∂γ = ⟪f, crossFrameOp γ g⟫_ℝ := fun f g ↦ by
      rw [inner_crossFrameOp_right hμ.hasFiniteMoment hν hγ f g]
      exact integral_congr_ae (ae_of_all _ fun p ↦ mul_comm _ _)
    simp_rw [hrw]
    constructor
    · intro h
      ext g
      apply ext_inner_left ℝ
      intro f
      rw [one_apply_eq_self]
      exact (h f g).symm
    · intro h f g
      rw [h, one_apply_eq_self]
  refine List.tfae_of_forall (b := crossFrameOp γ = 1) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> assumption

/-- If the cross-frame operator of a coupling $\gamma \in \Gamma(\mu, \nu)$ is self-adjoint
and the quadratic identity $\lVert f \rVert^2 = \int \langle f, x \rangle \langle y, f \rangle
\, d\gamma(x, y)$ holds on a dense subset $D \subseteq E$, then $\nu$ is a probabilistic dual
frame of $\mu$ with respect to $\gamma$. -/
theorem isProbDualFrameWrt_of_dense_norm_sq {μ ν : Measure E} {γ : Measure (E × E)}
    (hμ : IsProbFrame μ) {D : Set E} (hD : Dense D) [IsProbabilityMeasure ν]
    (hν : TauCeti.HasFiniteMoment 2 ν) (hγ : TauCeti.IsCoupling γ μ ν)
    (hsym : IsSelfAdjoint (crossFrameOp γ))
    (hdense : ∀ f ∈ D, ‖f‖ ^ 2 = ∫ p, ⟪f, p.1⟫_ℝ * ⟪p.2, f⟫_ℝ ∂γ) :
    IsProbDualFrameWrt μ ν γ := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hquad_eq : ∀ f : E, ⟪f, crossFrameOp γ f⟫_ℝ = ∫ p, ⟪f, p.1⟫_ℝ * ⟪p.2, f⟫_ℝ ∂γ := fun f ↦ by
    rw [inner_crossFrameOp_right hμ.hasFiniteMoment hν hγ f f]
    exact integral_congr_ae (ae_of_all _ fun p ↦ by dsimp only; rw [real_inner_comm])
  have hcont1 : Continuous (fun f : E ↦ ‖f‖ ^ 2) := continuous_norm.pow 2
  have hcont2 : Continuous (fun f : E ↦ ⟪f, crossFrameOp γ f⟫_ℝ) :=
    continuous_inner.comp (continuous_id.prodMk (crossFrameOp γ).continuous)
  have hall : ∀ f : E, ‖f‖ ^ 2 = ⟪f, crossFrameOp γ f⟫_ℝ := by
    have heq := hcont1.ext_on hD hcont2 fun f hf ↦ by dsimp only; rw [hdense f hf, ← hquad_eq f]
    exact fun f ↦ congrFun heq f
  rw [isProbDualFrameWrt_iff]
  refine ⟨hμ, inferInstance, hν, hγ, ?_⟩
  ext g
  apply ext_inner_left ℝ
  intro f
  rw [one_apply_eq_self]
  have hfg := hall (f + g)
  rw [norm_add_sq_real, map_add, inner_add_left, inner_add_right, inner_add_right] at hfg
  have hsym_apply : ⟪g, crossFrameOp γ f⟫_ℝ = ⟪f, crossFrameOp γ g⟫_ℝ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, hsym.adjoint_eq, real_inner_comm]
  have hf := hall f
  have hg := hall g
  linarith

end EquivalenceAndDense

section TraceAndEssSup

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Scalar tangent-line lower bound for $t \mapsto \lvert t \rvert^p$ at $m > 0$ when $p \ge 1$. -/
private theorem tangent_le_abs_rpow {m p : ℝ} (hm : 0 < m) (hp : 1 ≤ p) (t : ℝ) :
    m ^ p + p * m ^ (p - 1) * (t - m) ≤ |t| ^ p := by
  have hp0 : 0 < p := by linarith
  have hmp1 : 0 < m ^ (p - 1) := Real.rpow_pos_of_pos hm _
  have hmp : m ^ p = m ^ (p - 1) * m := by rw [← Real.rpow_add_one hm.ne', sub_add_cancel]
  by_cases ht : t ≤ 0
  · have hfac : m ^ p + p * m ^ (p - 1) * (t - m) = m ^ (p - 1) * (p * t - (p - 1) * m) := by
      rw [hmp]; ring
    rw [hfac]
    exact (mul_nonpos_of_nonneg_of_nonpos hmp1.le (by nlinarith)).trans
      (Real.rpow_nonneg (abs_nonneg t) p)
  · push Not at ht
    rw [abs_of_pos ht]
    set u : ℝ := t / m
    have hu : 0 < u := div_pos ht hm
    have hw1 : 0 ≤ (1 : ℝ) / p := by positivity
    have hw2 : 0 ≤ 1 - (1 : ℝ) / p := by rw [sub_nonneg, div_le_one hp0]; exact hp
    have ham := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
      (Real.rpow_nonneg hu.le p) zero_le_one (by ring)
    rw [Real.one_rpow, mul_one, mul_one, ← Real.rpow_mul hu.le,
      mul_one_div_cancel hp0.ne', Real.rpow_one] at ham
    have ham' : p * u ≤ u ^ p + (p - 1) := by
      have hmul := mul_le_mul_of_nonneg_left ham hp0.le
      have hlhs : p * ((1 : ℝ) / p * u ^ p + (1 - (1 : ℝ) / p)) = u ^ p + (p - 1) := by
        field_simp [hp0.ne']
      linarith
    have hmul := mul_le_mul_of_nonneg_left ham' (Real.rpow_pos_of_pos hm p).le
    have hup : m ^ p * u ^ p = t ^ p := by
      rw [← Real.mul_rpow hm.le hu.le, mul_div_cancel₀ t hm.ne']
    have hpmu : m ^ p * (p * u) = p * m ^ (p - 1) * t := by
      rw [hmp]; dsimp only [u]; field_simp [hm.ne']
    have hsub : m ^ p * (p - 1) = p * m ^ (p - 1) * m - m ^ p := by rw [hmp]; ring
    linarith

/-- Strict equality case of the scalar tangent-line lower bound when $p > 1$ and $m > 0$. -/
private theorem tangent_eq_abs_rpow_iff {m p : ℝ} (hm : 0 < m) (hp : 1 < p) (t : ℝ) :
    |t| ^ p - (m ^ p + p * m ^ (p - 1) * (t - m)) = 0 ↔ t = m := by
  constructor
  · intro heq
    have hp0 : 0 < p := by linarith
    have hmp1 : 0 < m ^ (p - 1) := Real.rpow_pos_of_pos hm _
    have hmp : m ^ p = m ^ (p - 1) * m := by rw [← Real.rpow_add_one hm.ne', sub_add_cancel]
    by_cases ht : t ≤ 0
    · have hfac : m ^ p + p * m ^ (p - 1) * (t - m) = m ^ (p - 1) * (p * t - (p - 1) * m) := by
        rw [hmp]; ring
      have hneg : m ^ p + p * m ^ (p - 1) * (t - m) < 0 := by
        rw [hfac]; exact mul_neg_of_pos_of_neg hmp1 (by nlinarith)
      have hnn : 0 ≤ |t| ^ p := Real.rpow_nonneg (abs_nonneg t) p
      linarith
    · push Not at ht
      rw [abs_of_pos ht] at heq
      set u : ℝ := t / m
      have hu : 0 < u := div_pos ht hm
      have hw1 : 0 < (1 : ℝ) / p := by positivity
      have hw2 : 0 < 1 - (1 : ℝ) / p := by rw [sub_pos, div_lt_one hp0]; exact hp
      have hup : m ^ p * u ^ p = t ^ p := by
        rw [← Real.mul_rpow hm.le hu.le, mul_div_cancel₀ t hm.ne']
      have hpmu : m ^ p * (p * u) = p * m ^ (p - 1) * t := by
        rw [hmp]; dsimp only [u]; field_simp [hm.ne']
      have hsub : m ^ p * (p - 1) = p * m ^ (p - 1) * m - m ^ p := by rw [hmp]; ring
      have hpu_eq : p * u = u ^ p + (p - 1) := by
        have h0 : m ^ p * (u ^ p + (p - 1) - p * u) = 0 := by linarith
        rcases mul_eq_zero.mp h0 with hm0 | hdiff
        · exact absurd hm0 (Real.rpow_pos_of_pos hm p).ne'
        · linarith
      have ham_eq : (u ^ p) ^ ((1 : ℝ) / p) * (1 : ℝ) ^ (1 - (1 : ℝ) / p) =
          (1 : ℝ) / p * u ^ p + (1 - (1 : ℝ) / p) * 1 := by
        rw [Real.one_rpow, mul_one, mul_one, ← Real.rpow_mul hu.le,
          mul_one_div_cancel hp0.ne', Real.rpow_one]
        field_simp [hp0.ne']
        linarith
      have hup1 : u ^ p = 1 :=
        (Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos hw1 hw2
          (Real.rpow_nonneg hu.le p) zero_le_one (by ring)).mp ham_eq
      have hu1 : u = 1 := by
        have h := congrArg (fun x : ℝ ↦ x ^ ((1 : ℝ) / p)) hup1
        rw [← Real.rpow_mul hu.le, mul_one_div_cancel hp0.ne', Real.rpow_one,
          Real.one_rpow] at h
        exact h
      exact (div_eq_one_iff_eq hm.ne').mp hu1
  · rintro rfl
    rw [abs_of_pos hm, sub_self, mul_zero, add_zero, sub_self]

/-- For a probabilistic dual frame $\nu$ of $\mu$ with respect to $\gamma \in \Gamma(\mu, \nu)$,
the expected inner product equals the dimension of $E$. -/
theorem integral_inner_eq_finrank {μ ν : Measure E} {γ : Measure (E × E)}
    (h : IsProbDualFrameWrt μ ν γ) :
    ∫ p, ⟪p.1, p.2⟫_ℝ ∂γ = (Module.finrank ℝ E : ℝ) := by
  have : IsProbabilityMeasure μ := h.isProbFrame.isProbabilityMeasure
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_right
  rw [← trace_crossFrameOp_eq_integral_inner h.isProbFrame.hasFiniteMoment
    h.hasFiniteMoment_right h.isCoupling, h.crossFrameOp_eq_one]
  simp

/-- Helper computing the integral of the tangent linear functional around $\dim E$. -/
private theorem integral_tangent_eq {μ ν : Measure E} {γ : Measure (E × E)}
    (h : IsProbDualFrameWrt μ ν γ) (p : ℝ) :
    ∫ z, ((Module.finrank ℝ E : ℝ) ^ p +
      p * (Module.finrank ℝ E : ℝ) ^ (p - 1) * (⟪z.1, z.2⟫_ℝ - (Module.finrank ℝ E : ℝ))) ∂γ =
      (Module.finrank ℝ E : ℝ) ^ p := by
  have : IsProbabilityMeasure μ := h.isProbFrame.isProbabilityMeasure
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_right
  have : IsProbabilityMeasure γ := h.isCoupling.isProbabilityMeasure
  set m : ℝ := (Module.finrank ℝ E : ℝ)
  have hint_in := integrable_inner_of_isCoupling h.isProbFrame.hasFiniteMoment
    h.hasFiniteMoment_right h.isCoupling
  have hsub_int : Integrable (fun z : E × E ↦ ⟪z.1, z.2⟫_ℝ - m) γ :=
    hint_in.sub (integrable_const m)
  have hmul_int : Integrable (fun z : E × E ↦ p * m ^ (p - 1) * (⟪z.1, z.2⟫_ℝ - m)) γ :=
    hsub_int.const_mul (p * m ^ (p - 1))
  rw [integral_add (integrable_const (m ^ p)) hmul_int, integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_sub hint_in (integrable_const m), integral_const, probReal_univ,
    one_smul, integral_inner_eq_finrank h, sub_self, mul_zero, add_zero]

/-- The $\gamma$-essential supremum of $(x, y) \mapsto \langle x, y \rangle$ is at least
the dimension of $E$. -/
theorem essSup_inner_ge_finrank {μ ν : Measure E} {γ : Measure (E × E)}
    (h : IsProbDualFrameWrt μ ν γ) :
    ((Module.finrank ℝ E : ℝ) : EReal) ≤
      essSup (fun p : E × E ↦ (⟪p.1, p.2⟫_ℝ : EReal)) γ := by
  have : IsProbabilityMeasure μ := h.isProbFrame.isProbabilityMeasure
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_right
  have : IsProbabilityMeasure γ := h.isCoupling.isProbabilityMeasure
  set M : EReal := essSup (fun p : E × E ↦ (⟪p.1, p.2⟫_ℝ : EReal)) γ
  have hae : ∀ᵐ p ∂γ, (⟪p.1, p.2⟫_ℝ : EReal) ≤ M := ae_le_essSup
  cases hM : M using EReal.rec with
  | bot =>
    exfalso
    have hfalse : ∀ᵐ p : E × E ∂γ, False := by
      filter_upwards [hae] with p hp
      rw [hM] at hp
      exact absurd (le_antisymm hp bot_le) (EReal.coe_ne_bot _)
    have h0 : γ Set.univ = 0 := by rw [ae_iff] at hfalse; simp at hfalse
    exact one_ne_zero (measure_univ (μ := γ) ▸ h0)
  | top => exact le_top
  | coe c =>
    have hae_real : ∀ᵐ p ∂γ, ⟪p.1, p.2⟫_ℝ ≤ c := by
      filter_upwards [hae] with p hp
      rw [hM] at hp
      exact EReal.coe_le_coe_iff.mp hp
    have hint := integrable_inner_of_isCoupling h.isProbFrame.hasFiniteMoment
      h.hasFiniteMoment_right h.isCoupling
    have hle : ∫ p, ⟪p.1, p.2⟫_ℝ ∂γ ≤ ∫ _ : E × E, c ∂γ :=
      integral_mono_ae hint (integrable_const c) hae_real
    rw [integral_inner_eq_finrank h, integral_const, probReal_univ, one_smul] at hle
    exact EReal.coe_le_coe_iff.mpr hle

/-- Equality holds in the essential-supremum bound for $(x, y) \mapsto \langle x, y \rangle$
if and only if $\langle x, y \rangle = \dim E$ holds $\gamma$-almost everywhere. -/
theorem essSup_inner_eq_finrank_iff {μ ν : Measure E} {γ : Measure (E × E)}
    (h : IsProbDualFrameWrt μ ν γ) :
    essSup (fun p : E × E ↦ (⟪p.1, p.2⟫_ℝ : EReal)) γ = ((Module.finrank ℝ E : ℝ) : EReal) ↔
      ∀ᵐ p ∂γ, ⟪p.1, p.2⟫_ℝ = (Module.finrank ℝ E : ℝ) := by
  have : IsProbabilityMeasure μ := h.isProbFrame.isProbabilityMeasure
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_right
  have : IsProbabilityMeasure γ := h.isCoupling.isProbabilityMeasure
  set m : ℝ := (Module.finrank ℝ E : ℝ)
  constructor
  · intro heq
    have hae : ∀ᵐ p ∂γ, ⟪p.1, p.2⟫_ℝ ≤ m := by
      have h1 : ∀ᵐ p ∂γ, (⟪p.1, p.2⟫_ℝ : EReal) ≤ (m : EReal) := by
        rw [← heq]; exact ae_le_essSup
      filter_upwards [h1] with p hp
      exact EReal.coe_le_coe_iff.mp hp
    have hint := integrable_inner_of_isCoupling h.isProbFrame.hasFiniteMoment
      h.hasFiniteMoment_right h.isCoupling
    have hdiff_int : Integrable (fun p : E × E ↦ m - ⟪p.1, p.2⟫_ℝ) γ :=
      (integrable_const m).sub hint
    have hdiff_nn : 0 ≤ᵐ[γ] fun p : E × E ↦ m - ⟪p.1, p.2⟫_ℝ := by
      filter_upwards [hae] with p hp
      change 0 ≤ m - ⟪p.1, p.2⟫_ℝ
      linarith
    have hzero : ∫ p, (m - ⟪p.1, p.2⟫_ℝ) ∂γ = 0 := by
      rw [integral_sub (integrable_const m) hint, integral_const, probReal_univ, one_smul,
        integral_inner_eq_finrank h, sub_self]
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae hdiff_nn hdiff_int).mp hzero
    filter_upwards [hae0] with p hp
    dsimp only [Pi.zero_apply] at hp
    linarith
  · intro hae
    have hae' : (fun p : E × E ↦ (⟪p.1, p.2⟫_ℝ : EReal)) =ᵐ[γ] fun _ ↦ (m : EReal) := by
      filter_upwards [hae] with p hp
      rw [hp]
    rw [essSup_congr_ae hae', essSup_const']

/-- Bochner-integral $p$-th moment lower bound for $\lvert \langle x, y \rangle \rvert^p$
when $p \ge 1$ under integrability. -/
theorem integral_abs_inner_rpow_ge {μ ν : Measure E} {γ : Measure (E × E)}
    (h : IsProbDualFrameWrt μ ν γ) {p : ℝ} (hp : 1 ≤ p)
    (hint : Integrable (fun z : E × E ↦ |⟪z.1, z.2⟫_ℝ| ^ p) γ) :
    (Module.finrank ℝ E : ℝ) ^ p ≤ ∫ z, |⟪z.1, z.2⟫_ℝ| ^ p ∂γ := by
  have : IsProbabilityMeasure μ := h.isProbFrame.isProbabilityMeasure
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_right
  have : IsProbabilityMeasure γ := h.isCoupling.isProbabilityMeasure
  set m : ℝ := (Module.finrank ℝ E : ℝ)
  have hp0 : 0 < p := by linarith
  by_cases hm0 : m = 0
  · rw [hm0, Real.zero_rpow hp0.ne']
    exact integral_nonneg fun z ↦ Real.rpow_nonneg (abs_nonneg _) p
  · have hm : 0 < m := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hm0)
    have hint_in := integrable_inner_of_isCoupling h.isProbFrame.hasFiniteMoment
      h.hasFiniteMoment_right h.isCoupling
    have hint_lin :
        Integrable (fun z : E × E ↦ m ^ p + p * m ^ (p - 1) * (⟪z.1, z.2⟫_ℝ - m)) γ :=
      (integrable_const _).add ((hint_in.sub (integrable_const m)).const_mul _)
    have hle := integral_mono hint_lin hint fun z ↦ tangent_le_abs_rpow hm hp ⟪z.1, z.2⟫_ℝ
    rw [integral_tangent_eq h p] at hle
    exact hle

/-- Strict equality characterization for the Bochner-integral $p$-th moment lower bound
when $p > 1$ under integrability. -/
theorem integral_abs_inner_rpow_eq_iff {μ ν : Measure E} {γ : Measure (E × E)}
    (h : IsProbDualFrameWrt μ ν γ) {p : ℝ} (hp : 1 < p)
    (hint : Integrable (fun z : E × E ↦ |⟪z.1, z.2⟫_ℝ| ^ p) γ) :
    ∫ z, |⟪z.1, z.2⟫_ℝ| ^ p ∂γ = (Module.finrank ℝ E : ℝ) ^ p ↔
      ∀ᵐ z ∂γ, ⟪z.1, z.2⟫_ℝ = (Module.finrank ℝ E : ℝ) := by
  have : IsProbabilityMeasure μ := h.isProbFrame.isProbabilityMeasure
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_right
  have : IsProbabilityMeasure γ := h.isCoupling.isProbabilityMeasure
  set m : ℝ := (Module.finrank ℝ E : ℝ)
  have hp0 : 0 < p := by linarith
  constructor
  · intro heq
    by_cases hm0 : m = 0
    · have hnn : 0 ≤ᵐ[γ] fun z : E × E ↦ |⟪z.1, z.2⟫_ℝ| ^ p :=
        ae_of_all _ fun z ↦ Real.rpow_nonneg (abs_nonneg _) p
      rw [hm0, Real.zero_rpow hp0.ne'] at heq
      have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp heq
      filter_upwards [hae0] with z hz
      dsimp only [Pi.zero_apply] at hz
      have habs : |⟪z.1, z.2⟫_ℝ| = 0 := by
        by_contra hne
        exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)) p).ne' hz
      rw [hm0]
      exact abs_eq_zero.mp habs
    · have hm : 0 < m := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hm0)
      have hint_in := integrable_inner_of_isCoupling h.isProbFrame.hasFiniteMoment
        h.hasFiniteMoment_right h.isCoupling
      have hint_lin :
          Integrable (fun z : E × E ↦ m ^ p + p * m ^ (p - 1) * (⟪z.1, z.2⟫_ℝ - m)) γ :=
        (integrable_const _).add ((hint_in.sub (integrable_const m)).const_mul _)
      have hdiff_nn : 0 ≤ᵐ[γ]
          fun z : E × E ↦ |⟪z.1, z.2⟫_ℝ| ^ p - (m ^ p + p * m ^ (p - 1) * (⟪z.1, z.2⟫_ℝ - m)) :=
        ae_of_all _ fun z ↦ sub_nonneg.mpr (tangent_le_abs_rpow hm hp.le ⟪z.1, z.2⟫_ℝ)
      have hdiff_zero :
          ∫ z, (|⟪z.1, z.2⟫_ℝ| ^ p - (m ^ p + p * m ^ (p - 1) * (⟪z.1, z.2⟫_ℝ - m))) ∂γ = 0 := by
        rw [integral_sub hint hint_lin, heq, integral_tangent_eq h p, sub_self]
      have hae0 := (integral_eq_zero_iff_of_nonneg_ae hdiff_nn (hint.sub hint_lin)).mp hdiff_zero
      filter_upwards [hae0] with z hz
      dsimp only [Pi.zero_apply] at hz
      exact (tangent_eq_abs_rpow_iff hm hp ⟪z.1, z.2⟫_ℝ).mp hz
  · intro hae
    have hcongr : (fun z : E × E ↦ |⟪z.1, z.2⟫_ℝ| ^ p) =ᵐ[γ] fun _ ↦ m ^ p := by
      filter_upwards [hae] with z hz
      rw [hz, abs_of_nonneg (Nat.cast_nonneg _)]
    rw [integral_congr_ae hcongr, integral_const, probReal_univ, one_smul]

/-- Extended-nonnegative Lebesgue-integral $p$-th moment lower bound for
$\lvert \langle x, y \rangle \rvert^p$ when $p \ge 1$, requiring no extra moment assumption. -/
theorem lintegral_abs_inner_rpow_ge {μ ν : Measure E} {γ : Measure (E × E)}
    (h : IsProbDualFrameWrt μ ν γ) {p : ℝ} (hp : 1 ≤ p) :
    ENNReal.ofReal ((Module.finrank ℝ E : ℝ) ^ p) ≤
      ∫⁻ z, ENNReal.ofReal (|⟪z.1, z.2⟫_ℝ| ^ p) ∂γ := by
  by_cases htop : ∫⁻ z, ENNReal.ofReal (|⟪z.1, z.2⟫_ℝ| ^ p) ∂γ = ⊤
  · rw [htop]; exact le_top
  · have hcont : Continuous (fun z : E × E ↦ |⟪z.1, z.2⟫_ℝ| ^ p) :=
      (continuous_abs.comp (continuous_inner.comp
        (continuous_fst.prodMk continuous_snd))).rpow_const fun _ ↦ Or.inr (by linarith)
    have hfin : HasFiniteIntegral (fun z : E × E ↦ |⟪z.1, z.2⟫_ℝ| ^ p) γ := by
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z ↦ Real.rpow_nonneg (abs_nonneg _) p)]
      exact lt_top_iff_ne_top.mpr htop
    have hint : Integrable (fun z : E × E ↦ |⟪z.1, z.2⟫_ℝ| ^ p) γ :=
      ⟨hcont.aestronglyMeasurable, hfin⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun z ↦ Real.rpow_nonneg (abs_nonneg _) p)]
    exact ENNReal.ofReal_le_ofReal (integral_abs_inner_rpow_ge h hp hint)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The Lebesgue integral of $\lvert \langle x, y \rangle \rvert^p$ under a coupling probability
measure $\gamma$ is bounded above by its $\gamma$-essential supremum. -/
theorem essSup_abs_inner_rpow_ge {μ ν : Measure E} {γ : Measure (E × E)}
    (h : IsProbDualFrameWrt μ ν γ) (p : ℝ) :
    ∫⁻ z, ENNReal.ofReal (|⟪z.1, z.2⟫_ℝ| ^ p) ∂γ ≤
      essSup (fun z : E × E ↦ ENNReal.ofReal (|⟪z.1, z.2⟫_ℝ| ^ p)) γ := by
  have : IsProbabilityMeasure μ := h.isProbFrame.isProbabilityMeasure
  have : IsProbabilityMeasure γ := h.isCoupling.isProbabilityMeasure
  calc
    ∫⁻ z, ENNReal.ofReal (|⟪z.1, z.2⟫_ℝ| ^ p) ∂γ
        ≤ ∫⁻ _ : E × E, essSup (fun z : E × E ↦ ENNReal.ofReal (|⟪z.1, z.2⟫_ℝ| ^ p)) γ ∂γ :=
      lintegral_mono_ae (ENNReal.ae_le_essSup _)
    _ = essSup (fun z : E × E ↦ ENNReal.ofReal (|⟪z.1, z.2⟫_ℝ| ^ p)) γ := by
      rw [lintegral_const, measure_univ, mul_one]

/-- Strict equality characterization for the extended-nonnegative Lebesgue-integral $p$-th
moment lower bound when $p > 1$, requiring no extra moment assumption. -/
theorem lintegral_abs_inner_rpow_eq_iff {μ ν : Measure E} {γ : Measure (E × E)}
    (h : IsProbDualFrameWrt μ ν γ) {p : ℝ} (hp : 1 < p) :
    ∫⁻ z, ENNReal.ofReal (|⟪z.1, z.2⟫_ℝ| ^ p) ∂γ =
        ENNReal.ofReal ((Module.finrank ℝ E : ℝ) ^ p) ↔
      ∀ᵐ z ∂γ, ⟪z.1, z.2⟫_ℝ = (Module.finrank ℝ E : ℝ) := by
  have : IsProbabilityMeasure μ := h.isProbFrame.isProbabilityMeasure
  have : IsProbabilityMeasure γ := h.isCoupling.isProbabilityMeasure
  constructor
  · intro heq
    have hcont : Continuous (fun z : E × E ↦ |⟪z.1, z.2⟫_ℝ| ^ p) :=
      (continuous_abs.comp (continuous_inner.comp
        (continuous_fst.prodMk continuous_snd))).rpow_const fun _ ↦ Or.inr (by linarith)
    have hfin : HasFiniteIntegral (fun z : E × E ↦ |⟪z.1, z.2⟫_ℝ| ^ p) γ := by
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z ↦ Real.rpow_nonneg (abs_nonneg _) p),
        heq]
      exact ENNReal.ofReal_lt_top
    have hint : Integrable (fun z : E × E ↦ |⟪z.1, z.2⟫_ℝ| ^ p) γ :=
      ⟨hcont.aestronglyMeasurable, hfin⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun z ↦ Real.rpow_nonneg (abs_nonneg _) p)] at heq
    have hreal : ∫ z, |⟪z.1, z.2⟫_ℝ| ^ p ∂γ = (Module.finrank ℝ E : ℝ) ^ p :=
      (ENNReal.ofReal_eq_ofReal_iff
        (integral_nonneg fun z ↦ Real.rpow_nonneg (abs_nonneg _) p)
        (Real.rpow_nonneg (Nat.cast_nonneg _) p)).mp heq
    exact (integral_abs_inner_rpow_eq_iff h hp hint).mp hreal
  · intro hae
    have hcongr : (fun z : E × E ↦ ENNReal.ofReal (|⟪z.1, z.2⟫_ℝ| ^ p)) =ᵐ[γ]
        fun _ ↦ ENNReal.ofReal ((Module.finrank ℝ E : ℝ) ^ p) := by
      filter_upwards [hae] with z hz
      rw [hz, abs_of_nonneg (Nat.cast_nonneg _)]
    rw [lintegral_congr_ae hcongr, lintegral_const, measure_univ, mul_one]

/-- Strict equality characterization for the $\gamma$-essential supremum of
$\lvert \langle x, y \rangle \rvert^p$ when $p > 1$. -/
theorem essSup_abs_inner_rpow_eq_iff {μ ν : Measure E} {γ : Measure (E × E)}
    (h : IsProbDualFrameWrt μ ν γ) {p : ℝ} (hp : 1 < p) :
    essSup (fun z : E × E ↦ ENNReal.ofReal (|⟪z.1, z.2⟫_ℝ| ^ p)) γ =
        ENNReal.ofReal ((Module.finrank ℝ E : ℝ) ^ p) ↔
      ∀ᵐ z ∂γ, ⟪z.1, z.2⟫_ℝ = (Module.finrank ℝ E : ℝ) := by
  have : IsProbabilityMeasure μ := h.isProbFrame.isProbabilityMeasure
  have : IsProbabilityMeasure γ := h.isCoupling.isProbabilityMeasure
  constructor
  · intro heq
    have hle1 := lintegral_abs_inner_rpow_ge h hp.le
    have hle2 := essSup_abs_inner_rpow_ge h p
    rw [heq] at hle2
    exact (lintegral_abs_inner_rpow_eq_iff h hp).mp (le_antisymm hle2 hle1)
  · intro hae
    have hcongr : (fun z : E × E ↦ ENNReal.ofReal (|⟪z.1, z.2⟫_ℝ| ^ p)) =ᵐ[γ]
        fun _ ↦ ENNReal.ofReal ((Module.finrank ℝ E : ℝ) ^ p) := by
      filter_upwards [hae] with z hz
      rw [hz, abs_of_nonneg (Nat.cast_nonneg _)]
    rw [essSup_congr_ae hcongr, essSup_const']

end TraceAndEssSup

section NonPushforwardExample

/-- Not every probabilistic dual frame is of pushforward type: the two-point measure
$\nu = \frac{1}{2}\delta_{1/2} + \frac{1}{2}\delta_{3/2}$ is a probabilistic dual frame of
$\delta_1$ on $\mathbb{R}$ with respect to the product coupling $\delta_1 \otimes \nu$, yet no
map $M : \mathbb{R} \to \mathbb{R}$ pushes $\delta_1$ forward to $\nu$. -/
theorem exists_probDualFrame_not_pushforward :
    let μ : Measure ℝ := Measure.dirac 1
    let ν : Measure ℝ :=
      (2⁻¹ : ℝ≥0∞) • Measure.dirac ((1 : ℝ) / 2) +
        (2⁻¹ : ℝ≥0∞) • Measure.dirac ((3 : ℝ) / 2)
    IsProbDualFrameWrt μ ν (μ.prod ν) ∧ ¬ ∃ M : ℝ → ℝ, μ.map M = ν := by
  intro μ ν
  have hμ_prob : IsProbabilityMeasure μ := Measure.dirac.isProbabilityMeasure
  have hμ_mom : TauCeti.HasFiniteMoment 2 μ := TauCeti.hasFiniteMoment_dirac 2 1
  have hμ_frame : IsProbFrame μ := by
    rw [isProbFrame_iff]
    refine ⟨1, 1, ?_⟩
    rw [hasProbFrameBounds_iff]
    refine ⟨hμ_prob, hμ_mom, zero_lt_one, le_rfl, fun x ↦ ?_⟩
    simp [μ, Real.norm_eq_abs]
  have hν_prob : IsProbabilityMeasure ν := ⟨by simp [ν, ENNReal.inv_two_add_inv_two]⟩
  have hν_mom : TauCeti.HasFiniteMoment 2 ν := by
    have : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac ((3 : ℝ) / 2)) := ⟨by simp⟩
    exact ((TauCeti.hasFiniteMoment_dirac 2 ((1 : ℝ) / 2)).smul_measure (by simp)).add_measure
      ((TauCeti.hasFiniteMoment_dirac 2 ((3 : ℝ) / 2)).smul_measure (by simp))
  have hγ : TauCeti.IsCoupling (μ.prod ν) μ ν := TauCeti.isCoupling_prod μ ν
  refine ⟨?_, ?_⟩
  · rw [isProbDualFrameWrt_iff]
    refine ⟨hμ_frame, hν_prob, hν_mom, hγ, ?_⟩
    refine ContinuousLinearMap.ext fun f ↦ ?_
    apply ext_inner_left ℝ
    intro g
    rw [one_apply_eq_self, inner_crossFrameOp_right hμ_mom hν_mom hγ g f,
      integral_prod _ (integrable_inner_mul_inner_of_isCoupling hμ_mom hν_mom hγ f g)]
    simp only [μ, integral_dirac, ν]
    have hint1 : Integrable (fun y : ℝ ↦ ⟪(1 : ℝ), g⟫_ℝ * ⟪y, f⟫_ℝ)
        ((2⁻¹ : ℝ≥0∞) • Measure.dirac ((1 : ℝ) / 2)) :=
      (integrable_dirac eNorm_lt_top).smul_measure (by simp)
    have hint2 : Integrable (fun y : ℝ ↦ ⟪(1 : ℝ), g⟫_ℝ * ⟪y, f⟫_ℝ)
        ((2⁻¹ : ℝ≥0∞) • Measure.dirac ((3 : ℝ) / 2)) :=
      (integrable_dirac eNorm_lt_top).smul_measure (by simp)
    rw [integral_add_measure hint1 hint2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul, RCLike.inner_apply,
      conj_trivial]
    ring
  · rintro ⟨M, hmap⟩
    let M₀ : ℝ → ℝ := fun _ ↦ M 1
    have hM₀ : Measurable M₀ := measurable_const
    have hae : M =ᵐ[μ] M₀ := by
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (t := ({(1 : ℝ)}ᶜ : Set ℝ)) (fun x hx h1 ↦ hx ?_) (by simp [μ])
      rw [Set.mem_singleton_iff.mp h1]
    rw [Measure.map_congr hae] at hmap
    have heval := congrArg (fun ρ : Measure ℝ ↦ ρ {(1 : ℝ) / 2}) hmap
    dsimp only [μ, ν] at heval
    rw [Measure.map_apply hM₀ (measurableSet_singleton _),
      Measure.dirac_apply' (1 : ℝ) (hM₀ (measurableSet_singleton _))] at heval
    simp only [add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_apply,
      Pi.one_apply, Set.mem_singleton_iff] at heval
    have hne : ((3 : ℝ) / 2) ≠ (1 : ℝ) / 2 := by norm_num
    simp only [↓reduceIte, hne, mul_one, mul_zero, add_zero] at heval
    by_cases h : (1 : ℝ) ∈ M₀ ⁻¹' {(1 : ℝ) / 2}
    · rw [Set.indicator_of_mem h, Pi.one_apply] at heval
      have h2 : (2 : ℝ≥0∞) * 1 = (2 : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) := congrArg (2 * ·) heval
      rw [ENNReal.mul_inv_cancel (by simp) (by simp), mul_one] at h2
      norm_num at h2
    · rw [Set.indicator_of_notMem h] at heval
      exact absurd heval.symm (by simp)

end NonPushforwardExample

section PushforwardCharacterization

section PushforwardDef

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- Perturbation map producing a pushforward-type probabilistic dual frame from a measurable
function $h : E \to E$ with $h_\# \mu \in \mathcal{P}_2(E)$. -/
def pushforwardDualPerturb (μ : Measure E) (h : E → E) (x : E) : E :=
  canonicalDualOp μ x + h x - ∫ y, ⟪canonicalDualOp μ x, y⟫_ℝ • h y ∂μ

/-- Definitional equation for `pushforwardDualPerturb`. -/
theorem pushforwardDualPerturb_def (μ : Measure E) (h : E → E) (x : E) :
    pushforwardDualPerturb μ h x =
      canonicalDualOp μ x + h x - ∫ y, ⟪canonicalDualOp μ x, y⟫_ℝ • h y ∂μ := by
  rfl

end PushforwardDef

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Auxiliary lemma: if `MemLp T 2 μ` for measurable `T` on a finite measure `μ`, then
`μ.map T` has finite second moment. -/
private theorem hasFiniteMoment_two_map_of_memLp {μ : Measure E} [IsFiniteMeasure μ]
    {T : E → E} (hT : Measurable T) (hmem : MemLp T 2 μ) :
    TauCeti.HasFiniteMoment 2 (μ.map T) := by
  have : IsFiniteMeasure (μ.map T) := Measure.isFiniteMeasure_map μ T
  rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top (by simp) (by simp) (0 : E),
    lintegral_map (by fun_prop) hT]
  have hlt := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (by simp) (by simp) hmem.eLpNorm_lt_top
  simpa [edist_zero_left, eNorm_eq_nnNorm] using hlt.ne

/-- Auxiliary integrability of `y ↦ crossRankOneOp (h y) y` under finite second moments of
`μ` and `μ.map h`. -/
private theorem integrable_crossRankOneOp_swap_map {μ : Measure E} [IsFiniteMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ) {h : E → E} (hh : Measurable h)
    (hhm : TauCeti.HasFiniteMoment 2 (μ.map h)) :
    Integrable (fun y : E ↦ crossRankOneOp (h y) y) μ := by
  have : IsFiniteMeasure (μ.map h) := Measure.isFiniteMeasure_map μ h
  have h1 : Integrable (fun y : E ↦ ‖y‖ ^ 2) μ := integrable_norm_sq_of_hasFiniteMoment hμ
  have h2 : Integrable (fun y : E ↦ ‖h y‖ ^ 2) μ := by
    have hmap := integrable_norm_sq_of_hasFiniteMoment hhm
    exact (integrable_map_measure hmap.aestronglyMeasurable hh.aemeasurable).mp hmap
  have hmeas : AEStronglyMeasurable (fun y : E ↦ crossRankOneOp (h y) y) μ :=
    continuous_crossRankOneOp.comp_aestronglyMeasurable
      (hh.prodMk measurable_id).aestronglyMeasurable
  refine ((h2.add h1).div_const 2).mono' hmeas (ae_of_all _ fun y ↦ ?_)
  dsimp only [Pi.add_apply]
  have hle := norm_crossRankOneOp_le (h y) y
  nlinarith [sq_nonneg (‖h y‖ - ‖y‖)]

/-- Every measurable $h : E \to E$ with $h_\# \mu \in \mathcal{P}_2(E)$ generates a
pushforward-type probabilistic dual frame via `pushforwardDualPerturb μ h`. -/
theorem isPushforwardProbDualFrame_pushforwardDualPerturb {μ : Measure E}
    (hμ : IsProbFrame μ) {h : E → E} (hh : Measurable h)
    (hhm : TauCeti.HasFiniteMoment 2 (μ.map h)) :
    IsPushforwardProbDualFrame μ (pushforwardDualPerturb μ h) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hint_C : Integrable (fun y : E ↦ crossRankOneOp (h y) y) μ :=
    integrable_crossRankOneOp_swap_map hμ.hasFiniteMoment hh hhm
  set C : E →L[ℝ] E := ∫ y, crossRankOneOp (h y) y ∂μ
  have hC_apply : ∀ v : E, C v = ∫ y, ⟪v, y⟫_ℝ • h y ∂μ := fun v ↦ by
    rw [ContinuousLinearMap.integral_apply hint_C v]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by simp [crossRankOneOp_apply, real_inner_comm])
  have hT_eq : pushforwardDualPerturb μ h =
      fun x ↦ (canonicalDualOp μ - C ∘L canonicalDualOp μ) x + h x := by
    ext x
    rw [pushforwardDualPerturb_def, sub_apply, ContinuousLinearMap.comp_apply,
      hC_apply (canonicalDualOp μ x)]
    abel
  have hT_meas : Measurable (pushforwardDualPerturb μ h) := by
    rw [hT_eq]
    exact (canonicalDualOp μ - C ∘L canonicalDualOp μ).continuous.measurable.add hh
  have hT_mom : TauCeti.HasFiniteMoment 2 (μ.map (pushforwardDualPerturb μ h)) := by
    refine hasFiniteMoment_two_map_of_memLp hT_meas ?_
    rw [hT_eq]
    have hlin : MemLp (fun x : E ↦ (canonicalDualOp μ - C ∘L canonicalDualOp μ) x) 2 μ :=
      TauCeti.memLp_of_hasFiniteMoment_map
        (canonicalDualOp μ - C ∘L canonicalDualOp μ).continuous.measurable.aemeasurable
        (hasFiniteMoment_map_clm hμ.hasFiniteMoment _)
    exact hlin.add (TauCeti.memLp_of_hasFiniteMoment_map hh.aemeasurable hhm)
  rw [isPushforwardProbDualFrame_iff]
  refine ⟨hμ, hT_meas, hT_mom, ?_⟩
  have hγ_T : TauCeti.IsCoupling (TauCeti.graphPlan (pushforwardDualPerturb μ h) μ)
      μ (μ.map (pushforwardDualPerturb μ h)) :=
    TauCeti.isCoupling_graphPlan_map hT_meas.aemeasurable
  have : IsFiniteMeasure (μ.map (pushforwardDualPerturb μ h)) := Measure.isFiniteMeasure_map μ _
  rw [← crossFrameOp_graphPlan hT_meas.aemeasurable]
  ext f
  apply ext_inner_left ℝ
  intro g
  rw [one_apply_eq_self, inner_crossFrameOp_right hμ.hasFiniteMoment hT_mom hγ_T g f]
  have hmeas_int : AEStronglyMeasurable (fun p : E × E ↦ ⟪p.1, g⟫_ℝ * ⟪p.2, f⟫_ℝ)
      (TauCeti.graphPlan (pushforwardDualPerturb μ h) μ) :=
    ((continuous_inner.comp (continuous_fst.prodMk continuous_const)).mul
      (continuous_inner.comp (continuous_snd.prodMk continuous_const))).aestronglyMeasurable
  rw [TauCeti.integral_graphPlan hT_meas.aemeasurable hmeas_int]
  have hsplit : ∀ x : E,
      ⟪x, g⟫_ℝ * ⟪pushforwardDualPerturb μ h x, f⟫_ℝ =
        ⟪x, g⟫_ℝ * ⟪canonicalDualOp μ x, f⟫_ℝ + ⟪x, g⟫_ℝ * ⟪h x, f⟫_ℝ -
          ⟪x, g⟫_ℝ * ⟪canonicalDualOp μ x, C.adjoint f⟫_ℝ := fun x ↦ by
    rw [pushforwardDualPerturb_def, ← hC_apply (canonicalDualOp μ x),
      inner_sub_left, inner_add_left, ContinuousLinearMap.adjoint_inner_right]
    ring
  simp_rw [hsplit]
  have hint_mul : ∀ (S : E → E) (hS : Measurable S) (hSm : TauCeti.HasFiniteMoment 2 (μ.map S))
      (v : E), Integrable (fun x : E ↦ ⟪x, g⟫_ℝ * ⟪S x, v⟫_ℝ) μ := fun S hS hSm v ↦ by
    have : IsFiniteMeasure (μ.map S) := Measure.isFiniteMeasure_map μ S
    have hc := integrable_inner_mul_inner_of_isCoupling hμ.hasFiniteMoment hSm
      (TauCeti.isCoupling_graphPlan_map hS.aemeasurable) v g
    rw [TauCeti.graphPlan_def] at hc
    exact (integrable_map_measure hc.aestronglyMeasurable
      (measurable_id.prodMk hS).aemeasurable).mp hc
  have hcd_meas : Measurable (canonicalDualOp μ) := (canonicalDualOp μ).continuous.measurable
  have hcd_mom : TauCeti.HasFiniteMoment 2 (μ.map (canonicalDualOp μ)) :=
    hasFiniteMoment_map_clm hμ.hasFiniteMoment (canonicalDualOp μ)
  have h1_int := hint_mul _ hcd_meas hcd_mom f
  have h2_int := hint_mul h hh hhm f
  have h3_int := hint_mul _ hcd_meas hcd_mom (C.adjoint f)
  have h12_int : Integrable (fun x : E ↦
      ⟪x, g⟫_ℝ * ⟪canonicalDualOp μ x, f⟫_ℝ + ⟪x, g⟫_ℝ * ⟪h x, f⟫_ℝ) μ := h1_int.add h2_int
  rw [integral_sub h12_int h3_int, integral_add h1_int h2_int]
  have hcan : ∀ v : E, ∫ x, ⟪x, g⟫_ℝ * ⟪canonicalDualOp μ x, v⟫_ℝ ∂μ = ⟪g, v⟫_ℝ := fun v ↦ by
    have hcd := isProbDualFrameWrt_canonicalDual hμ
    have : IsProbabilityMeasure (canonicalDualProbFrame μ) := hcd.isProbabilityMeasure_right
    have hinner := inner_crossFrameOp_right hμ.hasFiniteMoment hcd.hasFiniteMoment_right
      hcd.isCoupling g v
    rw [hcd.crossFrameOp_eq_one, one_apply_eq_self,
      TauCeti.integral_graphPlan hcd_meas.aemeasurable
        ((continuous_inner.comp (continuous_fst.prodMk continuous_const)).mul
          (continuous_inner.comp (continuous_snd.prodMk continuous_const))).aestronglyMeasurable]
      at hinner
    exact hinner.symm
  have hterm3 : ∫ x, ⟪x, g⟫_ℝ * ⟪canonicalDualOp μ x, C.adjoint f⟫_ℝ ∂μ =
      ∫ y, ⟪y, g⟫_ℝ * ⟪h y, f⟫_ℝ ∂μ := by
    rw [hcan (C.adjoint f), ContinuousLinearMap.adjoint_inner_right, hC_apply g]
    have hint_g : Integrable (fun y : E ↦ ⟪g, y⟫_ℝ • h y) μ :=
      ((ContinuousLinearMap.apply ℝ E g).integrable_comp hint_C).congr
        (ae_of_all _ fun y ↦ by simp [crossRankOneOp_apply, real_inner_comm])
    rw [real_inner_comm, ← innerSL_apply_apply (𝕜 := ℝ) f,
      ← ContinuousLinearMap.integral_comp_comm (innerSL ℝ f) hint_g]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by simp [real_inner_comm])
  rw [hcan f, hterm3, add_sub_cancel_right]

/-- Characterization of all pushforward-type probabilistic dual frames of $\mu$ as
perturbations of the canonical dual operator. -/
theorem isPushforwardProbDualFrame_iff_exists_perturb {μ : Measure E}
    (hμ : IsProbFrame μ) {T : E → E} (hT : Measurable T) :
    IsPushforwardProbDualFrame μ T ↔
      ∃ h : E → E, Measurable h ∧ TauCeti.HasFiniteMoment 2 (μ.map h) ∧
        ∀ x : E, T x = pushforwardDualPerturb μ h x := by
  constructor
  · intro hdual
    rcases (isPushforwardProbDualFrame_iff μ T).mp hdual with ⟨_, _, hTmom, _⟩
    refine ⟨T, hT, hTmom, fun x ↦ ?_⟩
    rw [pushforwardDualPerturb_def]
    have hwrt := hdual.isProbDualFrameWrt_graphPlan
    have : IsProbabilityMeasure (μ.map T) := hwrt.isProbabilityMeasure_right
    have htfae := isProbDualFrameWrt_tfae hμ hwrt.hasFiniteMoment_right hwrt.isCoupling
    have hrec : ∀ f : E, f = ∫ p, ⟪p.1, f⟫_ℝ • p.2 ∂TauCeti.graphPlan T μ :=
      (htfae.out 1 3).mp hwrt
    have hx := hrec (canonicalDualOp μ x)
    have hmeas_smul : AEStronglyMeasurable
        (fun p : E × E ↦ ⟪p.1, canonicalDualOp μ x⟫_ℝ • p.2) (TauCeti.graphPlan T μ) :=
      ((continuous_inner.comp (continuous_fst.prodMk continuous_const)).smul
        continuous_snd).aestronglyMeasurable
    rw [TauCeti.integral_graphPlan hT.aemeasurable hmeas_smul] at hx
    have hsym : ∫ y, ⟪canonicalDualOp μ x, y⟫_ℝ • T y ∂μ = canonicalDualOp μ x := by
      have : ∫ y, ⟪canonicalDualOp μ x, y⟫_ℝ • T y ∂μ =
          ∫ y, ⟪y, canonicalDualOp μ x⟫_ℝ • T y ∂μ :=
        integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [real_inner_comm])
      rw [this, ← hx]
    rw [hsym, add_sub_cancel_left]
  · rintro ⟨h, hh, hhm, hTeq⟩
    have hfun : T = pushforwardDualPerturb μ h := funext hTeq
    rw [hfun]
    exact isPushforwardProbDualFrame_pushforwardDualPerturb hμ hh hhm

end PushforwardCharacterization

section BesselAndTight

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Existence of a tight probabilistic frame on $E$ with any prescribed positive bound $c > 0$. -/
private theorem exists_isTightProbFrame {c : ℝ} (hc : 0 < c) :
    ∃ η : Measure E, IsTightProbFrame c η := by
  by_cases hn : Module.finrank ℝ E = 0
  · have : Subsingleton E := Module.finrank_zero_iff.mp hn
    refine ⟨Measure.dirac 0, ?_⟩
    rw [isTightProbFrame_iff]
    refine ⟨Measure.dirac.isProbabilityMeasure, TauCeti.hasFiniteMoment_dirac 2 0, hc, fun x ↦ ?_⟩
    have hx : x = 0 := Subsingleton.elim x 0
    subst hx; simp
  · have hnpos : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero hn
    have : Nonempty (Fin (Module.finrank ℝ E)) := ⟨⟨0, hnpos⟩⟩
    let b := stdOrthonormalBasis ℝ E
    let Φ : Fin (Module.finrank ℝ E) → E :=
      fun i ↦ Real.sqrt (c * (Module.finrank ℝ E : ℝ)) • b i
    refine ⟨uniformProbMeasure Φ, ?_⟩
    rw [isTightProbFrame_iff_probFrameOp_eq_smul_one]
    have hmom : TauCeti.HasFiniteMoment 2 (uniformProbMeasure Φ) := by
      rw [uniformProbMeasure_def]; exact hasFiniteMoment_finiteProbMeasure 2 Φ _
    refine ⟨isProbabilityMeasure_uniformProbMeasure Φ, hmom, hc, ?_⟩
    ext x
    rw [probFrameOp_uniformProbMeasure_apply Φ x, Fintype.card_fin, smul_apply, one_apply_eq_self]
    have hterm : ∀ i : Fin (Module.finrank ℝ E),
        ⟪x, Φ i⟫_ℝ • Φ i = (c * (Module.finrank ℝ E : ℝ)) • (⟪b i, x⟫_ℝ • b i) := fun i ↦ by
      dsimp only [Φ]
      rw [inner_smul_right, smul_smul, smul_smul, real_inner_comm (b i) x]
      have hsq : Real.sqrt (c * (Module.finrank ℝ E : ℝ)) *
          Real.sqrt (c * (Module.finrank ℝ E : ℝ)) = c * (Module.finrank ℝ E : ℝ) :=
        Real.mul_self_sqrt (by positivity)
      congr 1
      calc
        Real.sqrt (c * (Module.finrank ℝ E : ℝ)) * ⟪b i, x⟫_ℝ *
            Real.sqrt (c * (Module.finrank ℝ E : ℝ))
            = (Real.sqrt (c * (Module.finrank ℝ E : ℝ)) *
                Real.sqrt (c * (Module.finrank ℝ E : ℝ))) * ⟪b i, x⟫_ℝ := by ring
        _ = c * (Module.finrank ℝ E : ℝ) * ⟪b i, x⟫_ℝ := by rw [hsq]
    simp_rw [hterm, ← Finset.smul_sum, b.sum_repr' x, smul_smul]
    congr 1
    have hn_ne : (Module.finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    field_simp [hn_ne]

/-- Every Bessel probability measure $\mu$ with bound $B > 0$ can be completed via an equal-weight
midpoint $\frac{1}{2}\mu + \frac{1}{2}\nu$ to a tight probabilistic frame with bound $k B$ for
every $k \ge \frac{1}{2}$. -/
theorem exists_tight_midpoint_of_isBesselProbMeasure {B k : ℝ} {μ : Measure E}
    (hB : IsBesselProbMeasure B μ) (hB_pos : 0 < B) (hk : 1 / 2 ≤ k) :
    ∃ ν : Measure E, IsProbabilityMeasure ν ∧ TauCeti.HasFiniteMoment 2 ν ∧
      IsTightProbFrame (k * B) ((2⁻¹ : ℝ≥0∞) • μ + (2⁻¹ : ℝ≥0∞) • ν) := by
  have : IsProbabilityMeasure μ := hB.isProbabilityMeasure
  have hk0 : 0 < k := by linarith
  have h2k : 0 < 2 * k := by linarith
  obtain ⟨η, hη⟩ := exists_isTightProbFrame (E := E) h2k
  have : IsProbabilityMeasure η := hη.isProbabilityMeasure
  set M : E →L[ℝ] E := B • (1 : E →L[ℝ] E) - (2 * k)⁻¹ • probFrameOp μ
  have hM_sa : IsSelfAdjoint M := by
    have h1 : IsSelfAdjoint (B • (1 : E →L[ℝ] E)) := by
      rw [IsSelfAdjoint, star_smul, star_trivial, star_one]
    have h2 : IsSelfAdjoint ((2 * k)⁻¹ • probFrameOp μ) := by
      rw [IsSelfAdjoint, star_smul, star_trivial, (isSelfAdjoint_probFrameOp μ).star_eq]
    exact h1.sub h2
  have hM_inner : ∀ x : E,
      ⟪x, M x⟫_ℝ = B * ‖x‖ ^ 2 - (2 * k)⁻¹ * ∫ y, ⟪x, y⟫_ℝ ^ 2 ∂μ := fun x ↦ by
    simp only [M, sub_apply, smul_apply, one_apply_eq_self, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq, inner_probFrameOp_self hB.hasFiniteMoment x]
  have hM_nonneg : 0 ≤ M := by
    have hpair := (ContinuousLinearMap.smul_one_le_and_le_smul_one_iff_formBounds hM_sa 0 B).mpr ?_
    · simpa using hpair.1
    · rw [ContinuousLinearMap.lowerFormBoundOn_iff, ContinuousLinearMap.upperFormBoundOn_iff]
      refine ⟨fun x _ ↦ ?_, fun x _ ↦ ?_⟩
      · rw [RCLike.re_to_real, real_inner_comm, hM_inner x, zero_mul]
        have hub := hB.upper_bound x
        have hinv_le : (2 * k)⁻¹ ≤ 1 := by rw [inv_le_one₀ h2k]; linarith
        have hnn : 0 ≤ ∫ y, ⟪x, y⟫_ℝ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
        nlinarith
      · rw [RCLike.re_to_real, real_inner_comm, hM_inner x]
        have hnn : 0 ≤ ∫ y, ⟪x, y⟫_ℝ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
        have hinv_nn : 0 ≤ (2 * k)⁻¹ := by positivity
        nlinarith
  set R : E →L[ℝ] E := CFC.sqrt M
  have hR_adj : R.adjoint = R := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg M)).adjoint_eq
  have hR_sq : R ∘L R = M := ContinuousLinearMap.cfcSqrt_comp_cfcSqrt hM_nonneg
  set ν : Measure E := η.map R
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff R.continuous.aemeasurable).2 inferInstance
  have hν_mom : TauCeti.HasFiniteMoment 2 ν := hasFiniteMoment_map_clm hη.hasFiniteMoment R
  refine ⟨ν, hν_prob, hν_mom, ?_⟩
  rw [isTightProbFrame_iff]
  have hmid_prob : IsProbabilityMeasure ((2⁻¹ : ℝ≥0∞) • μ + (2⁻¹ : ℝ≥0∞) • ν) :=
    ⟨by simp [ENNReal.inv_two_add_inv_two]⟩
  have hmid_mom : TauCeti.HasFiniteMoment 2 ((2⁻¹ : ℝ≥0∞) • μ + (2⁻¹ : ℝ≥0∞) • ν) := by
    have : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • ν) := ⟨by simp⟩
    exact (hB.hasFiniteMoment.smul_measure (by simp)).add_measure
      (hν_mom.smul_measure (by simp))
  refine ⟨hmid_prob, hmid_mom, mul_pos hk0 hB_pos, fun x ↦ ?_⟩
  have hint_μ : Integrable (fun y : E ↦ ⟪x, y⟫_ℝ ^ 2) ((2⁻¹ : ℝ≥0∞) • μ) :=
    (integrable_inner_sq hB.hasFiniteMoment x).smul_measure (by simp)
  have hint_ν : Integrable (fun y : E ↦ ⟪x, y⟫_ℝ ^ 2) ((2⁻¹ : ℝ≥0∞) • ν) :=
    (integrable_inner_sq hν_mom x).smul_measure (by simp)
  rw [integral_add_measure hint_μ hint_ν, integral_smul_measure, integral_smul_measure]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  have hν_int : ∫ y, ⟪x, y⟫_ℝ ^ 2 ∂ν =
      (2 * k) * (B * ‖x‖ ^ 2 - (2 * k)⁻¹ * ∫ y, ⟪x, y⟫_ℝ ^ 2 ∂μ) := by
    rw [integral_inner_sq_map_clm R x, hR_adj, hη.integral_inner_sq (R x)]
    congr 1
    calc
      ‖R x‖ ^ 2 = ⟪R x, R x⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
      _ = ⟪x, R.adjoint (R x)⟫_ℝ := (ContinuousLinearMap.adjoint_inner_right R x (R x)).symm
      _ = ⟪x, (R ∘L R) x⟫_ℝ := by rw [hR_adj, ContinuousLinearMap.comp_apply]
      _ = ⟪x, M x⟫_ℝ := by rw [hR_sq]
      _ = B * ‖x‖ ^ 2 - (2 * k)⁻¹ * ∫ y, ⟪x, y⟫_ℝ ^ 2 ∂μ := hM_inner x
  rw [hν_int]
  field_simp [h2k.ne']
  ring

/-- Specialization of the Bessel midpoint completion to $k = 1$, producing a tight
probabilistic frame $\frac{1}{2}\mu + \frac{1}{2}\nu$ with the same bound $B > 0$. -/
theorem exists_tight_midpoint_of_isBesselProbMeasure_one {B : ℝ} {μ : Measure E}
    (hB : IsBesselProbMeasure B μ) (hB_pos : 0 < B) :
    ∃ ν : Measure E, IsProbabilityMeasure ν ∧ TauCeti.HasFiniteMoment 2 ν ∧
      IsTightProbFrame B ((2⁻¹ : ℝ≥0∞) • μ + (2⁻¹ : ℝ≥0∞) • ν) := by
  simpa using exists_tight_midpoint_of_isBesselProbMeasure hB hB_pos (by norm_num : (1 : ℝ) / 2 ≤ 1)

/-- For a probabilistic frame $\mu$ and $k > 0$, $\mu$ is tight with frame bound $k^{-1}$ if
and only if $(k \cdot \mathrm{Id})_\# \mu$ is a pushforward-type probabilistic dual frame. -/
theorem isTightProbFrame_iff_smul_pushforwardDual {μ : Measure E} {k : ℝ}
    (hμ : IsProbFrame μ) (hk : 0 < k) :
    IsTightProbFrame k⁻¹ μ ↔ IsPushforwardProbDualFrame μ (fun x ↦ k • x) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hmeas : Measurable (fun x : E ↦ k • x) :=
    (continuous_const.smul continuous_id).measurable
  have hmom : TauCeti.HasFiniteMoment 2 (μ.map (fun x : E ↦ k • x)) := by
    have hfun : (fun x : E ↦ k • x) = ⇑(k • (1 : E →L[ℝ] E)) := by ext x; simp
    rw [hfun]
    exact hasFiniteMoment_map_clm hμ.hasFiniteMoment (k • (1 : E →L[ℝ] E))
  have hint_eq : ∫ x, crossRankOneOp x (k • x) ∂μ = k • probFrameOp μ := by
    have hpt : (fun x : E ↦ crossRankOneOp x (k • x)) = fun x : E ↦ k • rankOneFrameOp x := by
      ext x f
      simp [crossRankOneOp_apply, rankOneFrameOp_apply, inner_smul_left, smul_smul]
    rw [hpt, integral_smul, probFrameOp_def]
  rw [isTightProbFrame_iff_probFrameOp_eq_smul_one, isPushforwardProbDualFrame_iff, hint_eq]
  constructor
  · rintro ⟨_, _, _, hS⟩
    refine ⟨hμ, hmeas, hmom, ?_⟩
    rw [hS, smul_smul, mul_inv_cancel₀ hk.ne', one_smul]
  · rintro ⟨_, _, _, hS⟩
    refine ⟨inferInstance, hμ.hasFiniteMoment, inv_pos.mpr hk, ?_⟩
    calc
      probFrameOp μ = k⁻¹ • (k • probFrameOp μ) := by rw [inv_smul_smul₀ hk.ne']
      _ = k⁻¹ • (1 : E →L[ℝ] E) := by rw [hS]

/-- Trace equality for pushforward-type probabilistic dual frames:
$\int \langle x, T(x) \rangle \, d\mu(x) = \int \lVert S_\mu^{-1/2} x \rVert^2 \, d\mu(x)
= \dim E$. -/
theorem integral_inner_pushforwardDual_eq {μ : Measure E} {T : E → E}
    (h : IsPushforwardProbDualFrame μ T) :
    ∫ x, ⟪x, T x⟫_ℝ ∂μ = ∫ x, ‖(probFrameOp μ).invSqrt x‖ ^ 2 ∂μ ∧
      ∫ x, ‖(probFrameOp μ).invSqrt x‖ ^ 2 ∂μ = (Module.finrank ℝ E : ℝ) := by
  rcases (isPushforwardProbDualFrame_iff μ T).mp h with ⟨hμ, hTmeas, _, _⟩
  have h1 : ∫ x, ⟪x, T x⟫_ℝ ∂μ = (Module.finrank ℝ E : ℝ) := by
    have htr := integral_inner_eq_finrank h.isProbDualFrameWrt_graphPlan
    rwa [TauCeti.integral_graphPlan hTmeas.aemeasurable
      (continuous_inner.comp (continuous_fst.prodMk continuous_snd)).aestronglyMeasurable] at htr
  have h2 : ∫ x, ‖(probFrameOp μ).invSqrt x‖ ^ 2 ∂μ = (Module.finrank ℝ E : ℝ) := by
    have hcan := (isPushforwardProbDualFrame_canonicalDualOp hμ).isProbDualFrameWrt_graphPlan
    have htr := integral_inner_eq_finrank hcan
    rw [TauCeti.integral_graphPlan (canonicalDualOp μ).continuous.measurable.aemeasurable
      (continuous_inner.comp (continuous_fst.prodMk continuous_snd)).aestronglyMeasurable] at htr
    rw [← htr]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [canonicalDualOp_eq_invSqrt_comp hμ, ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_invSqrt,
      real_inner_self_eq_norm_sq]
  exact ⟨h1.trans h2.symm, h2⟩

end BesselAndTight

section Perturbation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Cauchy-Schwarz inequality for square-integrable real-valued functions on any measure space. -/
private theorem sq_integral_mul_le {α : Type*} [MeasurableSpace α] {ρ : Measure α}
    {a b : α → ℝ} (ha : Integrable (fun x ↦ a x ^ 2) ρ) (hb : Integrable (fun x ↦ b x ^ 2) ρ)
    (hab : Integrable (fun x ↦ a x * b x) ρ) :
    (∫ x, a x * b x ∂ρ) ^ 2 ≤ (∫ x, a x ^ 2 ∂ρ) * (∫ x, b x ^ 2 ∂ρ) := by
  set A : ℝ := ∫ x, a x ^ 2 ∂ρ
  set B : ℝ := ∫ x, b x ^ 2 ∂ρ
  set C : ℝ := ∫ x, a x * b x ∂ρ
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A + 2 * t * C + B := fun t ↦ by
    have h0 : 0 ≤ ∫ x, (t * a x + b x) ^ 2 ∂ρ := integral_nonneg fun x ↦ sq_nonneg _
    have hexp : (fun x ↦ (t * a x + b x) ^ 2) =
        fun x ↦ (t ^ 2 * a x ^ 2 + (2 * t) * (a x * b x)) + b x ^ 2 := by
      ext x; ring
    have ht1 : Integrable (fun x ↦ t ^ 2 * a x ^ 2) ρ := ha.const_mul (t ^ 2)
    have ht2 : Integrable (fun x ↦ (2 * t) * (a x * b x)) ρ := hab.const_mul (2 * t)
    have h12 : Integrable (fun x ↦ t ^ 2 * a x ^ 2 + (2 * t) * (a x * b x)) ρ := ht1.add ht2
    rw [hexp, integral_add h12 hb, integral_add ht1 ht2,
      integral_const_mul, integral_const_mul] at h0
    linarith
  have hA_nn : 0 ≤ A := integral_nonneg fun x ↦ sq_nonneg _
  by_cases hA0 : A = 0
  · have hC0 : C = 0 := by
      by_contra hCne
      have h1 := hquad (-(B + 1) / (2 * C))
      rw [hA0, mul_zero, zero_add] at h1
      have hcancel : 2 * (-(B + 1) / (2 * C)) * C = -(B + 1) := by field_simp [hCne]
      linarith
    rw [hC0, hA0]; norm_num
  · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
    have h1 := hquad (-C / A)
    have hsimp : (-C / A) ^ 2 * A + 2 * (-C / A) * C + B = (A * B - C ^ 2) / A := by
      field_simp [hA_pos.ne']; ring
    rw [hsimp, div_nonneg_iff] at h1
    rcases h1 with ⟨hnum, _⟩ | ⟨_, hden⟩ <;> linarith

/-- Integrability of the perturbation integrand $(x, z) \mapsto \lVert x - z \rVert
\lVert T(x) \rVert$ with respect to any coupling $\gamma \in \Gamma(\mu, \eta)$ when
$T_\# \mu$ is a pushforward dual frame and $\eta \in \mathcal{P}_2(E)$. -/
theorem integrable_norm_sub_mul_norm_of_pushforward
    {μ η : Measure E} {γ : Measure (E × E)} {T : E → E}
    (hT : IsPushforwardProbDualFrame μ T) [IsProbabilityMeasure η]
    (hη : TauCeti.HasFiniteMoment 2 η) (hγ : TauCeti.IsCoupling γ μ η) :
    Integrable (fun p : E × E ↦ ‖p.1 - p.2‖ * ‖T p.1‖) γ := by
  rcases (isPushforwardProbDualFrame_iff μ T).mp hT with ⟨hμ, hTmeas, hTmom, _⟩
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  have : IsFiniteMeasure (μ.map T) := Measure.isFiniteMeasure_map μ T
  have h1 : Integrable (fun p : E × E ↦ ‖p.1‖ ^ 2) γ :=
    hγ.integrable_comp_fst (integrable_norm_sq_of_hasFiniteMoment hμ.hasFiniteMoment)
  have h2 : Integrable (fun p : E × E ↦ ‖p.2‖ ^ 2) γ :=
    hγ.integrable_comp_snd (integrable_norm_sq_of_hasFiniteMoment hη)
  have hTsq : Integrable (fun p : E × E ↦ ‖T p.1‖ ^ 2) γ := by
    have hmap := integrable_norm_sq_of_hasFiniteMoment hTmom
    exact hγ.integrable_comp_fst
      ((integrable_map_measure hmap.aestronglyMeasurable hTmeas.aemeasurable).mp hmap)
  have hmeas : AEStronglyMeasurable (fun p : E × E ↦ ‖p.1 - p.2‖ * ‖T p.1‖) γ :=
    ((continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.mul
      (continuous_norm.measurable.comp (hTmeas.comp measurable_fst))).aestronglyMeasurable
  refine ((h1.add h2).add hTsq).mono' hmeas (ae_of_all _ fun p ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  have hmul : ‖p.1 - p.2‖ * ‖T p.1‖ ≤ (‖p.1‖ + ‖p.2‖) * ‖T p.1‖ :=
    mul_le_mul_of_nonneg_right (norm_sub_le p.1 p.2) (norm_nonneg _)
  nlinarith [sq_nonneg (‖p.1‖ - ‖T p.1‖ / 2), sq_nonneg (‖p.2‖ - ‖T p.1‖ / 2)]

/-- Perturbation stability of probabilistic frames with respect to a pushforward-type dual
frame with Bessel upper bound $B$: if $\int \lVert x - z \rVert \lVert T(x) \rVert
\, d\gamma(x, z) < 1$ for a coupling $\gamma \in \Gamma(\mu, \eta)$, then $\eta$ is a
probabilistic frame with bounds $(1 - \kappa)^2 / B$ and $M_2(\eta)$. -/
theorem hasProbFrameBounds_of_pushforwardDual_perturbation_of_bessel [Nontrivial E]
    {μ η : Measure E} {γ : Measure (E × E)} {T : E → E} {B : ℝ}
    (hT : IsPushforwardProbDualFrame μ T) [IsProbabilityMeasure η]
    (hη : TauCeti.HasFiniteMoment 2 η) (hγ : TauCeti.IsCoupling γ μ η)
    (hB : IsBesselProbMeasure B (μ.map T))
    (hκ : ∫ p : E × E, ‖p.1 - p.2‖ * ‖T p.1‖ ∂γ < 1) :
    HasProbFrameBounds
      ((1 - ∫ p : E × E, ‖p.1 - p.2‖ * ‖T p.1‖ ∂γ) ^ 2 / B)
      (secondMoment η) η := by
  rcases (isPushforwardProbDualFrame_iff μ T).mp hT with ⟨hμ, hTmeas, hTmom, _⟩
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  have : IsProbabilityMeasure (μ.map T) := hB.isProbabilityMeasure
  set κ : ℝ := ∫ p : E × E, ‖p.1 - p.2‖ * ‖T p.1‖ ∂γ
  have h1κ : 0 < 1 - κ := sub_pos.mpr hκ
  have hBpos : 0 < B := by
    by_contra hle
    have hB0 : B = 0 := le_antisymm (not_lt.mp hle) hB.bound_nonneg
    have hM2_zero : secondMoment (μ.map T) = 0 := by
      let b := stdOrthonormalBasis ℝ E
      have hsum : ∀ i : Fin (Module.finrank ℝ E),
          ∫ y, ⟪b i, y⟫_ℝ ^ 2 ∂(μ.map T) = 0 := fun i ↦ by
        have hub := hB.upper_bound (b i)
        rw [hB0, zero_mul] at hub
        exact le_antisymm hub (integral_nonneg fun _ ↦ sq_nonneg _)
      rw [secondMoment_eq_trace_probFrameOp hTmom,
        ContinuousLinearMap.trace_toLinearMap_eq_sum_inner_orthonormalBasis _ b]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [inner_probFrameOp_self hTmom (b i), hsum i]
    rw [secondMoment_def, integral_map (f := fun x : E ↦ ‖x‖ ^ 2) hTmeas.aemeasurable
      (continuous_norm.pow 2).aestronglyMeasurable] at hM2_zero
    have hint : Integrable (fun x : E ↦ ‖T x‖ ^ 2) μ := by
      have hmap := integrable_norm_sq_of_hasFiniteMoment hTmom
      exact (integrable_map_measure hmap.aestronglyMeasurable hTmeas.aemeasurable).mp hmap
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun _ ↦ sq_nonneg _) hint).mp hM2_zero
    have hT0 : ∀ᵐ x ∂μ, ⟪x, T x⟫_ℝ = 0 := by
      filter_upwards [hae0] with x hx
      dsimp only [Pi.zero_apply] at hx
      rw [norm_eq_zero.mp (sq_eq_zero_iff.mp hx), inner_zero_right]
    have htr := (integral_inner_pushforwardDual_eq hT).1.trans
      (integral_inner_pushforwardDual_eq hT).2
    rw [integral_congr_ae hT0, integral_zero] at htr
    have hfin : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
    linarith
  have h1 : Integrable (fun p : E × E ↦ ‖p.1‖ ^ 2) γ :=
    hγ.integrable_comp_fst (integrable_norm_sq_of_hasFiniteMoment hμ.hasFiniteMoment)
  have h2 : Integrable (fun p : E × E ↦ ‖p.2‖ ^ 2) γ :=
    hγ.integrable_comp_snd (integrable_norm_sq_of_hasFiniteMoment hη)
  have hTsq : Integrable (fun p : E × E ↦ ‖T p.1‖ ^ 2) γ := by
    have hmap := integrable_norm_sq_of_hasFiniteMoment hTmom
    exact hγ.integrable_comp_fst
      ((integrable_map_measure hmap.aestronglyMeasurable hTmeas.aemeasurable).mp hmap)
  have hκ_int : Integrable (fun p : E × E ↦ ‖p.1 - p.2‖ * ‖T p.1‖) γ :=
    integrable_norm_sub_mul_norm_of_pushforward hT hη hγ
  have hint_Lp2 : ∀ f : E, Integrable (fun p : E × E ↦ ⟪f, T p.1⟫_ℝ • p.2) γ := fun f ↦ by
    have hmeas : AEStronglyMeasurable (fun p : E × E ↦ ⟪f, T p.1⟫_ℝ • p.2) γ :=
      ((continuous_inner.measurable.comp
        (measurable_const.prodMk (hTmeas.comp measurable_fst))).smul
        measurable_snd).aestronglyMeasurable
    refine (((hTsq.add h2).div_const 2).const_mul ‖f‖).mono' hmeas (ae_of_all _ fun p ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [norm_smul, Real.norm_eq_abs]
    have hcs : |⟪f, T p.1⟫_ℝ| * ‖p.2‖ ≤ (‖f‖ * ‖T p.1‖) * ‖p.2‖ :=
      mul_le_mul_of_nonneg_right (abs_real_inner_le_norm f (T p.1)) (norm_nonneg _)
    nlinarith [norm_nonneg f, sq_nonneg (‖T p.1‖ - ‖p.2‖)]
  have hint_Lp1 : ∀ f : E, Integrable (fun p : E × E ↦ ⟪f, T p.1⟫_ℝ • p.1) γ := fun f ↦ by
    have hmeas : AEStronglyMeasurable (fun p : E × E ↦ ⟪f, T p.1⟫_ℝ • p.1) γ :=
      ((continuous_inner.measurable.comp
        (measurable_const.prodMk (hTmeas.comp measurable_fst))).smul
        measurable_fst).aestronglyMeasurable
    refine (((hTsq.add h1).div_const 2).const_mul ‖f‖).mono' hmeas (ae_of_all _ fun p ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [norm_smul, Real.norm_eq_abs]
    have hcs : |⟪f, T p.1⟫_ℝ| * ‖p.1‖ ≤ (‖f‖ * ‖T p.1‖) * ‖p.1‖ :=
      mul_le_mul_of_nonneg_right (abs_real_inner_le_norm f (T p.1)) (norm_nonneg _)
    nlinarith [norm_nonneg f, sq_nonneg (‖T p.1‖ - ‖p.1‖)]
  let L : E →ₗ[ℝ] E :=
    { toFun := fun f ↦ ∫ p, ⟪f, T p.1⟫_ℝ • p.2 ∂γ
      map_add' := fun f g ↦ by
        simp_rw [inner_add_left, add_smul]
        exact integral_add (hint_Lp2 f) (hint_Lp2 g)
      map_smul' := fun c f ↦ by
        simp_rw [inner_smul_left, RCLike.conj_to_real, mul_smul, RingHom.id_apply]
        exact integral_smul c _ }
  have hrec : ∀ f : E, ∫ p, ⟪f, T p.1⟫_ℝ • p.1 ∂γ = f := fun f ↦ by
    have hmeas : AEStronglyMeasurable (fun x : E ↦ ⟪f, T x⟫_ℝ • x) μ :=
      ((continuous_inner.measurable.comp (measurable_const.prodMk hTmeas)).smul
        measurable_id).aestronglyMeasurable
    rw [hγ.integral_comp_fst hmeas]
    have hwrt := hT.isProbDualFrameWrt_graphPlan
    have : IsProbabilityMeasure (μ.map T) := hwrt.isProbabilityMeasure_right
    have htfae := isProbDualFrameWrt_tfae hμ hwrt.hasFiniteMoment_right hwrt.isCoupling
    have h1all : ∀ v : E, v = ∫ p, ⟪p.2, v⟫_ℝ • p.1 ∂TauCeti.graphPlan T μ :=
      (htfae.out 1 2).mp hwrt
    have h1' := h1all f
    rw [TauCeti.integral_graphPlan (f := fun p : E × E ↦ ⟪p.2, f⟫_ℝ • p.1) hTmeas.aemeasurable
      ((continuous_inner.comp (continuous_snd.prodMk continuous_const)).smul
        continuous_fst).aestronglyMeasurable] at h1'
    have hsym : ∫ x, ⟪f, T x⟫_ℝ • x ∂μ = ∫ x, ⟪T x, f⟫_ℝ • x ∂μ :=
      integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [real_inner_comm])
    rw [hsym, ← h1']
  have hdiff_le : ∀ f : E, ‖f - L f‖ ≤ κ * ‖f‖ := fun f ↦ by
    have hsub : f - L f = ∫ p, ⟪f, T p.1⟫_ℝ • (p.1 - p.2) ∂γ := by
      dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
      nth_rw 1 [← hrec f]
      rw [← integral_sub (hint_Lp1 f) (hint_Lp2 f)]
      exact integral_congr_ae (ae_of_all _ fun p ↦ by dsimp only; rw [smul_sub])
    rw [hsub]
    calc
      ‖∫ p, ⟪f, T p.1⟫_ℝ • (p.1 - p.2) ∂γ‖
          ≤ ∫ p, ‖⟪f, T p.1⟫_ℝ • (p.1 - p.2)‖ ∂γ := norm_integral_le_integral_norm _
      _ ≤ ∫ p, ‖f‖ * (‖p.1 - p.2‖ * ‖T p.1‖) ∂γ := by
        refine integral_mono (((hint_Lp1 f).sub (hint_Lp2 f)).congr
          (ae_of_all _ fun p ↦ (smul_sub _ _ _).symm)).norm (hκ_int.const_mul ‖f‖) fun p ↦ ?_
        rw [norm_smul, Real.norm_eq_abs]
        have hcs : |⟪f, T p.1⟫_ℝ| * ‖p.1 - p.2‖ ≤ (‖f‖ * ‖T p.1‖) * ‖p.1 - p.2‖ :=
          mul_le_mul_of_nonneg_right (abs_real_inner_le_norm f (T p.1)) (norm_nonneg _)
        linarith
      _ = κ * ‖f‖ := by rw [integral_const_mul, mul_comm]
  have hL_lower : ∀ f : E, (1 - κ) * ‖f‖ ≤ ‖L f‖ := fun f ↦ by
    have h1' := hdiff_le f
    have htri := norm_sub_norm_le f (L f)
    linarith
  have hL_inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    have hle := hL_lower f
    rw [hf, norm_zero] at hle
    exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hle h1κ) (norm_nonneg f))
  let e : E ≃ₗ[ℝ] E := LinearEquiv.ofInjectiveEndo L hL_inj
  have he_symm_apply : ∀ f : E, L (e.symm f) = f := fun f ↦ by
    change e (e.symm f) = f; exact e.apply_symm_apply f
  have he_symm_norm : ∀ f : E, ‖e.symm f‖ ≤ ‖f‖ / (1 - κ) := fun f ↦ by
    have hle := hL_lower (e.symm f)
    rw [he_symm_apply f] at hle
    rw [le_div_iff₀ h1κ]
    linarith
  have hlower : ∀ f : E, ((1 - κ) ^ 2 / B) * ‖f‖ ^ 2 ≤ ∫ z, ⟪f, z⟫_ℝ ^ 2 ∂η := fun f ↦ by
    by_cases hf : f = 0
    · subst hf
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      exact integral_nonneg fun _ ↦ sq_nonneg _
    · set g : E := e.symm f
      have hinner_f : ‖f‖ ^ 2 = ∫ p, ⟪g, T p.1⟫_ℝ * ⟪f, p.2⟫_ℝ ∂γ := by
        rw [← real_inner_self_eq_norm_sq]
        nth_rw 2 [← he_symm_apply f]
        change ⟪f, ∫ p, ⟪g, T p.1⟫_ℝ • p.2 ∂γ⟫_ℝ = _
        rw [← innerSL_apply_apply (𝕜 := ℝ) f,
          ← ContinuousLinearMap.integral_comp_comm (innerSL ℝ f) (hint_Lp2 g)]
        exact integral_congr_ae (ae_of_all _ fun p ↦ by simp)
      have ha_int : Integrable (fun p : E × E ↦ ⟪g, T p.1⟫_ℝ ^ 2) γ := by
        have hmap := integrable_inner_sq hTmom g
        exact hγ.integrable_comp_fst
          ((integrable_map_measure hmap.aestronglyMeasurable hTmeas.aemeasurable).mp hmap)
      have hb_int : Integrable (fun p : E × E ↦ ⟪f, p.2⟫_ℝ ^ 2) γ :=
        hγ.integrable_comp_snd (integrable_inner_sq hη f)
      have hab_int : Integrable (fun p : E × E ↦ ⟪g, T p.1⟫_ℝ * ⟪f, p.2⟫_ℝ) γ :=
        ((innerSL ℝ f).integrable_comp (hint_Lp2 g)).congr (ae_of_all _ fun p ↦ by simp)
      have hcs := sq_integral_mul_le ha_int hb_int hab_int
      rw [← hinner_f] at hcs
      have ha_eq : ∫ p, ⟪g, T p.1⟫_ℝ ^ 2 ∂γ = ∫ y, ⟪g, y⟫_ℝ ^ 2 ∂(μ.map T) := by
        have hmeas_g : AEStronglyMeasurable (fun x : E ↦ ⟪g, T x⟫_ℝ ^ 2) μ :=
          ((continuous_inner.measurable.comp (measurable_const.prodMk hTmeas)).pow_const
            2).aestronglyMeasurable
        rw [hγ.integral_comp_fst (f := fun x : E ↦ ⟪g, T x⟫_ℝ ^ 2) hmeas_g,
          integral_map hTmeas.aemeasurable
            ((continuous_inner.comp (continuous_const.prodMk continuous_id)).pow
              2).aestronglyMeasurable]
      have hb_eq : ∫ p, ⟪f, p.2⟫_ℝ ^ 2 ∂γ = ∫ z, ⟪f, z⟫_ℝ ^ 2 ∂η :=
        hγ.integral_comp_snd (f := fun z : E ↦ ⟪f, z⟫_ℝ ^ 2)
          ((continuous_inner.comp (continuous_const.prodMk continuous_id)).pow
            2).aestronglyMeasurable
      rw [ha_eq, hb_eq] at hcs
      have hB_le : ∫ y, ⟪g, y⟫_ℝ ^ 2 ∂(μ.map T) ≤ B * (‖f‖ / (1 - κ)) ^ 2 :=
        (hB.upper_bound g).trans
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (he_symm_norm f) 2) hBpos.le)
      have hη_nn : 0 ≤ ∫ z, ⟪f, z⟫_ℝ ^ 2 ∂η := integral_nonneg fun _ ↦ sq_nonneg _
      have hcs2 : (‖f‖ ^ 2) ^ 2 ≤ B * (‖f‖ / (1 - κ)) ^ 2 * ∫ z, ⟪f, z⟫_ℝ ^ 2 ∂η :=
        hcs.trans (mul_le_mul_of_nonneg_right hB_le hη_nn)
      have hfpos : 0 < ‖f‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hf)
      have h1κsq : 0 < (1 - κ) ^ 2 := sq_pos_of_pos h1κ
      have hmul : (1 - κ) ^ 2 * ‖f‖ ^ 2 ≤ B * ∫ z, ⟪f, z⟫_ℝ ^ 2 ∂η := by
        have h1' : ‖f‖ ^ 2 * ((1 - κ) ^ 2 * ‖f‖ ^ 2) ≤
            ‖f‖ ^ 2 * (B * ∫ z, ⟪f, z⟫_ℝ ^ 2 ∂η) := by
          have hrew : B * (‖f‖ / (1 - κ)) ^ 2 * ∫ z, ⟪f, z⟫_ℝ ^ 2 ∂η =
              (‖f‖ ^ 2 * (B * ∫ z, ⟪f, z⟫_ℝ ^ 2 ∂η)) / (1 - κ) ^ 2 := by
            field_simp [h1κ.ne']
          rw [hrew, le_div_iff₀ h1κsq] at hcs2
          linarith
        exact le_of_mul_le_mul_left h1' hfpos
      rw [div_mul_eq_mul_div, div_le_iff₀ hBpos]
      linarith
  have hupper : ∀ f : E, ∫ z, ⟪f, z⟫_ℝ ^ 2 ∂η ≤ secondMoment η * ‖f‖ ^ 2 :=
    integral_inner_sq_le_secondMoment_mul hη
  rw [hasProbFrameBounds_iff]
  refine ⟨inferInstance, hη, div_pos (sq_pos_of_pos h1κ) hBpos, ?_,
    fun f ↦ ⟨hlower f, hupper f⟩⟩
  obtain ⟨f, hf⟩ := exists_ne (0 : E)
  exact le_of_mul_le_mul_right ((hlower f).trans (hupper f)) (sq_pos_of_pos (norm_pos_iff.mpr hf))

/-- Perturbation stability of probabilistic frames with respect to a pushforward-type dual
frame using the canonical Bessel bound $M_2(T_\# \mu)$. -/
theorem hasProbFrameBounds_of_pushforwardDual_perturbation [Nontrivial E]
    {μ η : Measure E} {γ : Measure (E × E)} {T : E → E}
    (hT : IsPushforwardProbDualFrame μ T) [IsProbabilityMeasure η]
    (hη : TauCeti.HasFiniteMoment 2 η) (hγ : TauCeti.IsCoupling γ μ η)
    (hκ : ∫ p : E × E, ‖p.1 - p.2‖ * ‖T p.1‖ ∂γ < 1) :
    HasProbFrameBounds
      ((1 - ∫ p : E × E, ‖p.1 - p.2‖ * ‖T p.1‖ ∂γ) ^ 2 / secondMoment (μ.map T))
      (secondMoment η) η := by
  rcases (isPushforwardProbDualFrame_iff μ T).mp hT with ⟨hμ, hTmeas, hTmom, _⟩
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have : IsProbabilityMeasure (μ.map T) :=
    (Measure.isProbabilityMeasure_map_iff hTmeas.aemeasurable).2 inferInstance
  exact hasProbFrameBounds_of_pushforwardDual_perturbation_of_bessel hT hη hγ
    (isBesselProbMeasure_secondMoment hTmom) hκ

end Perturbation

end Papers.arxiv_2502_17760
