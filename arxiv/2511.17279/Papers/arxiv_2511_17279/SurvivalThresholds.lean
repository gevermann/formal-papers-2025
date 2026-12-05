module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stéphanie M. C. Abo, Ruth E. Baker,
   "Survival and invasion dynamics in cell populations: an analytical framework for threshold
   behaviour in nonlinear age-structured models", arXiv:2511.17279 (v1),
   https://arxiv.org/abs/2511.17279. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_17279.Model
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Population Persistence, Survival Thresholds, and Equilibrium Bounds

Formalization of Section 2.2 (`sec:threshold`), Table 2 (`tab:comparison-Pc`), and Supplementary
Materials Section SM3 of Abo & Baker (`arXiv:2511.17279v1`), proven under standard Lean axioms:

- Method-of-characteristics solution `charSolution` and cohort survival probability `survivalProb`
  (Equations (2.13)–(2.14)) for the well-mixed transport-renewal PDE (Equation (2.12)).
- Steady-state survival function `steadySurvival`, steady-state age distribution `steadyAgeDist`,
  and the renewal integral threshold condition (Equations (2.15)–(2.18)).
- Analytical equilibrium upper bounds `P_c` and survival threshold equivalences across all model
  cases (Equations (2.19)–(2.23), Table 2, Sections SM3.1–SM3.3).
- Moment-sign dichotomy and large-`γ` counterexample for Case 5 showing that steady states with
  `Pbar > β / (γ + β)` can exceed `min(P_c, β / (γ + β))` (Section SM3.3).
-/

open MeasureTheory Set Filter Real
open scoped Topology

@[expose] public section

namespace Papers.arxiv_2511_17279

/-- Survival probability `S(a₀, a, t; P)` from age `a₀` to `a` starting at reference time `t`
along a trajectory with total population density `P` (Equation (2.14)). -/
noncomputable def survivalProb (c : ModelCase) (p : CaseParams) (P : ℝ → ℝ)
    (a₀ a t : ℝ) : ℝ :=
  Real.exp (-∫ a' in a₀..a,
    (deathRate c p a' (P (a' - a₀ + t)) + divisionRate c p a' (P (a' - a₀ + t))))

lemma survivalProb_def (c : ModelCase) (p : CaseParams) (P : ℝ → ℝ) (a₀ a t : ℝ) :
    survivalProb c p P a₀ a t =
      Real.exp (-∫ a' in a₀..a,
        (deathRate c p a' (P (a' - a₀ + t)) + divisionRate c p a' (P (a' - a₀ + t)))) := rfl

/-- Explicit method-of-characteristics solution `u(a, t)` of the non-spatial transport-renewal
equation (Equation (2.13)). In the `t < a` branch, cells initially at age `a - t` at time `0`
survive over `a' ∈ [a - t, a]` at elapsed time `a' - (a - t) = a' - a + t` (`t_arg = 0`). -/
noncomputable def charSolution (c : ModelCase) (p : CaseParams) (u₀ B P : ℝ → ℝ)
    (a t : ℝ) : ℝ :=
  if t < a then
    u₀ (a - t) * survivalProb c p P (a - t) a 0
  else
    B (t - a) * survivalProb c p P 0 a (t - a)

lemma charSolution_def (c : ModelCase) (p : CaseParams) (u₀ B P : ℝ → ℝ) (a t : ℝ) :
    charSolution c p u₀ B P a t =
      if t < a then
        u₀ (a - t) * survivalProb c p P (a - t) a 0
      else
        B (t - a) * survivalProb c p P 0 a (t - a) := rfl

/-- At age `a = 0` and time `t ≥ 0`, the characteristic solution recovers the boundary renewal
flux `B(t)` (Equation (2.12)). -/
theorem charSolution_zero_age (c : ModelCase) (p : CaseParams) (u₀ B P : ℝ → ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    charSolution c p u₀ B P 0 t = B t := by
  simp [charSolution, survivalProb, not_lt.mpr ht]

private lemma rateSum_continuous (c : ModelCase) (p : CaseParams) :
    Continuous (fun q : ℝ × ℝ => deathRate c p q.1 q.2 + divisionRate c p q.1 q.2) := by
  cases c <;>
    simp only [deathRate_case1, deathRate_case1b, deathRate_case2, deathRate_case3,
      deathRate_case4, deathRate_case5, divisionRate_case1, divisionRate_case1b,
      divisionRate_case2, divisionRate_case3, divisionRate_case4, divisionRate_case5] <;>
    fun_prop

/-- Directional derivative along characteristics `s ↦ (a + s, t + s)` away from the diagonal
`a = t`: `charSolution` satisfies `(∂ₜ + ∂ₐ) u = -(μ(a, P(t)) + β(a, P(t))) u` (Equation (2.12)).
-/
theorem charSolution_hasDerivAt_characteristic (c : ModelCase) (p : CaseParams)
    (u₀ B P : ℝ → ℝ) (hP : Continuous P) {a t : ℝ} (ha : a ≠ t) :
    HasDerivAt (fun s => charSolution c p u₀ B P (a + s) (t + s))
      (-(deathRate c p a (P t) + divisionRate c p a (P t)) *
        charSolution c p u₀ B P a t) 0 := by
  have hrate := rateSum_continuous c p
  rcases ha.lt_or_gt with hlt | hgt
  · have h_eq : (fun s => charSolution c p u₀ B P (a + s) (t + s)) = fun s =>
        B (t - a) * Real.exp (-∫ a' in (0 : ℝ)..(a + s),
          (deathRate c p a' (P (a' + t - a)) + divisionRate c p a' (P (a' + t - a)))) := by
      ext s
      have hnot : ¬ (t + s < a + s) := not_lt.mpr (by linarith)
      simp only [charSolution, survivalProb, hnot, ↓reduceIte]
      have hdiff : t + s - (a + s) = t - a := by ring
      rw [hdiff]
      congr 3
      refine intervalIntegral.integral_congr fun a' _ => ?_
      have harg : a' - 0 + (t - a) = a' + t - a := by ring
      rw [harg]
    rw [h_eq]
    have hnot0 : ¬ (t < a) := not_lt.mpr hlt.le
    simp only [charSolution, survivalProb, hnot0, ↓reduceIte]
    let g : ℝ → ℝ := fun a' =>
      deathRate c p a' (P (a' + t - a)) + divisionRate c p a' (P (a' + t - a))
    have hcont_g : Continuous g :=
      hrate.comp (continuous_id.prodMk (hP.comp (by fun_prop)))
    have hftc := intervalIntegral.integral_hasDerivAt_right
      (hcont_g.intervalIntegrable 0 (a + 0))
      (hcont_g.stronglyMeasurableAtFilter _ _) hcont_g.continuousAt
    have hint : HasDerivAt (fun s => ∫ a' in (0 : ℝ)..(a + s), g a') (g a) 0 := by
      simpa [Function.comp_def] using hftc.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add a)
    have hval : g a = deathRate c p a (P t) + divisionRate c p a (P t) := by
      simp only [g, show a + t - a = t by ring]
    rw [hval] at hint
    have hmain := (hint.neg.exp).const_mul (B (t - a))
    have harg0 : (fun a' : ℝ => deathRate c p a' (P (a' - 0 + (t - a))) +
        divisionRate c p a' (P (a' - 0 + (t - a)))) = g := by
      ext a'; simp only [g, show a' - 0 + (t - a) = a' + t - a by ring]
    rw [harg0]
    convert hmain using 1
    simp only [Pi.neg_apply, add_zero]; ring
  · have h_eq : (fun s => charSolution c p u₀ B P (a + s) (t + s)) = fun s =>
        u₀ (a - t) * Real.exp (-∫ a' in (a - t)..(a + s),
          (deathRate c p a' (P (a' - a + t)) + divisionRate c p a' (P (a' - a + t)))) := by
      ext s
      have hlt_s : t + s < a + s := by linarith
      simp only [charSolution, survivalProb, hlt_s, ↓reduceIte]
      have hdiff : a + s - (t + s) = a - t := by ring
      rw [hdiff]
      congr 3
      refine intervalIntegral.integral_congr fun a' _ => ?_
      have harg : a' - (a - t) + 0 = a' - a + t := by ring
      rw [harg]
    rw [h_eq]
    simp only [charSolution, survivalProb, hgt, ↓reduceIte]
    let g : ℝ → ℝ := fun a' =>
      deathRate c p a' (P (a' - a + t)) + divisionRate c p a' (P (a' - a + t))
    have hcont_g : Continuous g :=
      hrate.comp (continuous_id.prodMk (hP.comp (by fun_prop)))
    have hftc := intervalIntegral.integral_hasDerivAt_right
      (hcont_g.intervalIntegrable (a - t) (a + 0))
      (hcont_g.stronglyMeasurableAtFilter _ _) hcont_g.continuousAt
    have hint : HasDerivAt (fun s => ∫ a' in (a - t)..(a + s), g a') (g a) 0 := by
      simpa [Function.comp_def] using hftc.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add a)
    have hval : g a = deathRate c p a (P t) + divisionRate c p a (P t) := by
      simp only [g, show a - a + t = t by ring]
    rw [hval] at hint
    have hmain := (hint.neg.exp).const_mul (u₀ (a - t))
    have harg0 : (fun a' : ℝ => deathRate c p a' (P (a' - (a - t) + 0)) +
        divisionRate c p a' (P (a' - (a - t) + 0))) = g := by
      ext a'; simp only [g, show a' - (a - t) + 0 = a' - a + t by ring]
    rw [harg0]
    convert hmain using 1
    simp only [Pi.neg_apply, add_zero]; ring

/-- Steady-state survival probability `S(a, Pbar) = exp(-∫₀^a [μ(a', Pbar) + β(a', Pbar)] da')`
at equilibrium density `Pbar` (Equation (2.16)). -/
noncomputable def steadySurvival (c : ModelCase) (p : CaseParams) (Pbar a : ℝ) : ℝ :=
  Real.exp (-∫ a' in (0 : ℝ)..a, (deathRate c p a' Pbar + divisionRate c p a' Pbar))

lemma steadySurvival_def (c : ModelCase) (p : CaseParams) (Pbar a : ℝ) :
    steadySurvival c p Pbar a =
      Real.exp (-∫ a' in (0 : ℝ)..a, (deathRate c p a' Pbar + divisionRate c p a' Pbar)) := rfl

@[simp] lemma steadySurvival_zero (c : ModelCase) (p : CaseParams) (Pbar : ℝ) :
    steadySurvival c p Pbar 0 = 1 := by
  simp [steadySurvival]

/-- Steady-state age distribution `F(a) = F₀ S(a, Pbar)` (Equation (2.17)). -/
noncomputable def steadyAgeDist (c : ModelCase) (p : CaseParams) (F₀ Pbar a : ℝ) : ℝ :=
  F₀ * steadySurvival c p Pbar a

lemma steadyAgeDist_def (c : ModelCase) (p : CaseParams) (F₀ Pbar a : ℝ) :
    steadyAgeDist c p F₀ Pbar a = F₀ * steadySurvival c p Pbar a := rfl

@[simp] lemma steadyAgeDist_zero (c : ModelCase) (p : CaseParams) (F₀ Pbar : ℝ) :
    steadyAgeDist c p F₀ Pbar 0 = F₀ := by
  simp [steadyAgeDist]

/-- Steady-state ODE `F'(a) = -[μ(a, Pbar) + β(a, Pbar)] F(a)` (Equation (2.15)). -/
theorem steadyAgeDist_hasDerivAt (c : ModelCase) (p : CaseParams) (F₀ Pbar a : ℝ) :
    HasDerivAt (steadyAgeDist c p F₀ Pbar)
      (-(deathRate c p a Pbar + divisionRate c p a Pbar) * steadyAgeDist c p F₀ Pbar a) a := by
  have hcont : Continuous (fun a' : ℝ => deathRate c p a' Pbar + divisionRate c p a' Pbar) :=
    (rateSum_continuous c p).comp (continuous_id.prodMk continuous_const)
  have hftc := intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable 0 a) (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  have hmain := (hftc.neg.exp).const_mul F₀
  unfold steadyAgeDist steadySurvival
  convert hmain using 1
  simp only [Pi.neg_apply]; ring

/-- Renewal eigenvalue equation `1 = 2 ∫₀^∞ β(a, Pbar) S(a, Pbar) da` (Equation (2.18))
equivalent to the boundary condition `F₀ = 2 ∫₀^∞ β(a, Pbar) F(a) da` whenever `F₀ ≠ 0`. -/
theorem steady_renewal_iff (c : ModelCase) (p : CaseParams) {F₀ : ℝ} (hF₀ : F₀ ≠ 0)
    (Pbar : ℝ) :
    F₀ = 2 * ∫ a in Ioi (0 : ℝ), divisionRate c p a Pbar * steadyAgeDist c p F₀ Pbar a ↔
      1 = 2 * ∫ a in Ioi (0 : ℝ), divisionRate c p a Pbar * steadySurvival c p Pbar a := by
  have h_eq : (∫ a in Ioi (0 : ℝ), divisionRate c p a Pbar * steadyAgeDist c p F₀ Pbar a) =
      F₀ * ∫ a in Ioi (0 : ℝ), divisionRate c p a Pbar * steadySurvival c p Pbar a := by
    rw [← integral_const_mul]
    congr 1; ext a; simp only [steadyAgeDist]; ring
  rw [h_eq]
  constructor
  · intro h; apply mul_left_cancel₀ hF₀; linarith
  · intro h
    calc
      F₀ = F₀ * 1 := (mul_one F₀).symm
      _ = F₀ * (2 * ∫ a in Ioi (0 : ℝ),
            divisionRate c p a Pbar * steadySurvival c p Pbar a) := by rw [h]
      _ = 2 * (F₀ * ∫ a in Ioi (0 : ℝ),
            divisionRate c p a Pbar * steadySurvival c p Pbar a) := by ring

/-- Case 1 equilibrium / upper bound `P_c = 1 - μ / β` (Equation (2.19), Table 2). -/
noncomputable def upperBoundPc1 (p : CaseParams) : ℝ := 1 - p.μ / p.β

/-- Case 1b positive equilibrium `K = β / (β + μ)` (Section 5.3, Equation (5.16)). -/
noncomputable def equilibriumCase1b (p : CaseParams) : ℝ := p.β / (p.β + p.μ)

/-- Case 2 equilibrium upper bound `P_c = 1 - (μ + α) / (2β)` (Equation (2.20), Table 2). -/
noncomputable def upperBoundPc2 (p : CaseParams) : ℝ := 1 - (p.μ + p.α) / (2 * p.β)

/-- Case 3 equilibrium upper bound `P_c = 1 - (μ + α)² / (2β)` (Equation (2.21), Table 2). -/
noncomputable def upperBoundPc3 (p : CaseParams) : ℝ := 1 - (p.μ + p.α) ^ 2 / (2 * p.β)

/-- Case 4 equilibrium upper bound `P_c` (Equation (2.22), Table 2). -/
noncomputable def upperBoundPc4 (p : CaseParams) : ℝ :=
  (-(p.α * p.μ + p.β) +
    Real.sqrt ((p.α * p.μ + p.β) ^ 2 - p.μ ^ 2 * (p.α ^ 2 - 2 * p.β))) / p.μ ^ 2

/-- Case 5 equilibrium upper bound `min(P_c, β / (γ + β))` (Equation (2.23), Table 2). -/
noncomputable def upperBoundPc5 (p : CaseParams) : ℝ :=
  min (upperBoundPc4 p) (p.β / (p.γ + p.β))

/-- Positivity of `upperBoundPc1` is equivalent to the Case 1 survival condition `μ < β`. -/
theorem upperBoundPc1_pos_iff {p : CaseParams} (hβ : 0 < p.β) :
    0 < upperBoundPc1 p ↔ p.μ < p.β := by
  simp only [upperBoundPc1, sub_pos, div_lt_one hβ]

/-- Positivity of `upperBoundPc2` is equivalent to the Case 2 survival condition `μ + α < 2β`. -/
theorem upperBoundPc2_pos_iff {p : CaseParams} (hβ : 0 < p.β) :
    0 < upperBoundPc2 p ↔ p.μ + p.α < 2 * p.β := by
  simp only [upperBoundPc2, sub_pos, div_lt_one (by linarith : 0 < 2 * p.β)]

/-- Positivity of `upperBoundPc3` is equivalent to the Case 3 survival condition
`(μ + α)² < 2β`. -/
theorem upperBoundPc3_pos_iff {p : CaseParams} (hβ : 0 < p.β) :
    0 < upperBoundPc3 p ↔ (p.μ + p.α) ^ 2 < 2 * p.β := by
  simp only [upperBoundPc3, sub_pos, div_lt_one (by linarith : 0 < 2 * p.β)]

/-- Positivity of `upperBoundPc4` is equivalent to the Case 4–5 survival condition `α² < 2β`. -/
theorem upperBoundPc4_pos_iff {p : CaseParams} (hβ : 0 < p.β) (hμ : 0 < p.μ) (hα : 0 < p.α) :
    0 < upperBoundPc4 p ↔ p.α ^ 2 < 2 * p.β := by
  simp only [upperBoundPc4]
  have hμ2 : 0 < p.μ ^ 2 := sq_pos_of_pos hμ
  have hB : 0 < p.α * p.μ + p.β := by nlinarith
  set B := p.α * p.μ + p.β
  set D := B ^ 2 - p.μ ^ 2 * (p.α ^ 2 - 2 * p.β)
  have hiff : 0 < (-B + Real.sqrt D) / p.μ ^ 2 ↔ B < Real.sqrt D := by
    rw [div_pos_iff_of_pos_right hμ2]
    constructor <;> intro h <;> linarith
  rw [hiff]
  constructor
  · intro hlt
    have hsq : B ^ 2 < (Real.sqrt D) ^ 2 := by nlinarith
    have hD_pos : 0 < D := by
      by_contra hle; push Not at hle
      rw [Real.sqrt_eq_zero_of_nonpos hle] at hsq; nlinarith
    rw [Real.sq_sqrt hD_pos.le] at hsq
    have hneg : p.μ ^ 2 * (p.α ^ 2 - 2 * p.β) < 0 := by linarith
    nlinarith
  · intro hcond
    have hD_gt : B ^ 2 < D := by
      have : p.μ ^ 2 * (p.α ^ 2 - 2 * p.β) < 0 := mul_neg_of_pos_of_neg hμ2 (by linarith)
      linarith
    calc
      B = Real.sqrt (B ^ 2) := (Real.sqrt_sq hB.le).symm
      _ < Real.sqrt D := Real.sqrt_lt_sqrt (sq_nonneg B) hD_gt

/-- **Case 1 steady state (Equation (2.19), SM3.1)**: a positive equilibrium `Pbar > 0` of
`0 = -μ Pbar + β (1 - Pbar) Pbar` exists iff `μ < β`, and equals `upperBoundPc1 p`. -/
theorem case1_steady_state_eq_Pc {p : CaseParams} (hβ : 0 < p.β) :
    ((∃ Pbar : ℝ, 0 < Pbar ∧ -p.μ * Pbar + p.β * (1 - Pbar) * Pbar = 0) ↔ p.μ < p.β) ∧
    (∀ Pbar : ℝ, 0 < Pbar → -p.μ * Pbar + p.β * (1 - Pbar) * Pbar = 0 →
      Pbar = upperBoundPc1 p) := by
  have heq : ∀ Pbar : ℝ, 0 < Pbar → -p.μ * Pbar + p.β * (1 - Pbar) * Pbar = 0 →
      Pbar = upperBoundPc1 p := by
    intro Pbar hP hst
    have hfac : Pbar * (-p.μ + p.β * (1 - Pbar)) = 0 := by linarith
    have hlin : -p.μ + p.β * (1 - Pbar) = 0 := (mul_eq_zero.mp hfac).resolve_left hP.ne'
    simp only [upperBoundPc1]; field_simp; linarith
  refine ⟨⟨?_, ?_⟩, heq⟩
  · rintro ⟨Pbar, hP, hst⟩
    rw [heq Pbar hP hst] at hP
    exact (upperBoundPc1_pos_iff hβ).mp hP
  · intro hlt
    refine ⟨upperBoundPc1 p, (upperBoundPc1_pos_iff hβ).mpr hlt, ?_⟩
    simp only [upperBoundPc1]; field_simp; ring

/-- **Case 1b steady state (Section 5.3)**: for `μ > 0` and `Pbar ≤ 1`, a positive equilibrium
`Pbar > 0` of `0 = -μ Pbar² + β (1 - Pbar) Pbar` exists iff `β > 0`, and equals
`equilibriumCase1b p`. -/
theorem case1b_steady_state {p : CaseParams} (hμ : 0 < p.μ) :
    ((∃ Pbar : ℝ, 0 < Pbar ∧ Pbar ≤ 1 ∧ -p.μ * Pbar ^ 2 + p.β * (1 - Pbar) * Pbar = 0) ↔
      0 < p.β) ∧
    (∀ Pbar : ℝ, 0 < Pbar → Pbar ≤ 1 → -p.μ * Pbar ^ 2 + p.β * (1 - Pbar) * Pbar = 0 →
      Pbar = equilibriumCase1b p) := by
  have heq : ∀ Pbar : ℝ, 0 < Pbar → Pbar ≤ 1 → -p.μ * Pbar ^ 2 + p.β * (1 - Pbar) * Pbar = 0 →
      0 < p.β ∧ Pbar = equilibriumCase1b p := by
    intro Pbar hP hP1 hst
    have hfac : Pbar * (-p.μ * Pbar + p.β * (1 - Pbar)) = 0 := by linarith
    have hlin : p.β * (1 - Pbar) = p.μ * Pbar := by
      have := (mul_eq_zero.mp hfac).resolve_left hP.ne'; linarith
    have hpos : 0 < p.β * (1 - Pbar) := by nlinarith
    have h1P : 0 < 1 - Pbar := by
      by_contra hle; push Not at hle
      have : 1 - Pbar = 0 := le_antisymm hle (by linarith)
      rw [this, mul_zero] at hpos; exact lt_irrefl 0 hpos
    have hβ : 0 < p.β := pos_of_mul_pos_left hpos h1P.le
    refine ⟨hβ, ?_⟩
    simp only [equilibriumCase1b]
    have hden : p.β + p.μ ≠ 0 := by linarith
    field_simp; linarith
  refine ⟨⟨?_, ?_⟩, fun Pbar hP hP1 hst => (heq Pbar hP hP1 hst).2⟩
  · rintro ⟨Pbar, hP, hP1, hst⟩; exact (heq Pbar hP hP1 hst).1
  · intro hβ
    refine ⟨equilibriumCase1b p, ?_, ?_, ?_⟩
    · simp only [equilibriumCase1b]; exact div_pos hβ (by linarith)
    · simp only [equilibriumCase1b]; rw [div_le_one (by linarith)]; linarith
    · simp only [equilibriumCase1b]
      have hden : p.β + p.μ ≠ 0 := by linarith
      field_simp; ring

/-- **Case 2 steady-state upper bound (Equation (2.20), SM3.2)**: any positive steady-state
moment tuple `(Pbar, Cbar, I0bar)` with `I0bar ≥ 0` satisfies `Pbar ≤ upperBoundPc2 p` (strictly
when `I0bar > 0`) and `μ + α < 2β`. -/
theorem case2_steady_state_bound {p : CaseParams}
    (hβ : 0 < p.β) (hμ : 0 < p.μ) (hα : 0 < p.α)
    {Pbar Cbar I0bar : ℝ} (hP : 0 < Pbar) (hI0 : 0 ≤ I0bar)
    (h1 : 0 = -p.μ * Pbar + p.β * (1 - Pbar) * Cbar)
    (h2 : 0 = -(p.μ + p.α) * Cbar + p.β * (1 - Pbar) * (2 * Cbar - I0bar)) :
    Pbar ≤ upperBoundPc2 p ∧ (0 < I0bar → Pbar < upperBoundPc2 p) ∧ p.μ + p.α < 2 * p.β := by
  have hprod : p.β * (1 - Pbar) * Cbar = p.μ * Pbar := by linarith
  have hC : 0 < Cbar := by
    by_contra hle; push Not at hle
    have hC_ne : Cbar ≠ 0 := fun h0 => by rw [h0, mul_zero] at hprod; nlinarith
    have hC_neg : Cbar < 0 := lt_of_le_of_ne hle hC_ne
    have h1P_neg : p.β * (1 - Pbar) < 0 := by by_contra hnn; push Not at hnn; nlinarith
    have : 0 < -(p.μ + p.α) * Cbar + p.β * (1 - Pbar) * (2 * Cbar - I0bar) := by nlinarith
    linarith
  have h1P : 0 < p.β * (1 - Pbar) := by by_contra hle; push Not at hle; nlinarith
  have hle_C : (p.μ + p.α) * Cbar ≤ 2 * p.β * (1 - Pbar) * Cbar := by nlinarith
  have hle_lin : p.μ + p.α ≤ 2 * p.β * (1 - Pbar) := le_of_mul_le_mul_right hle_C hC
  have h2β : 0 < 2 * p.β := by linarith
  have hbound : Pbar ≤ upperBoundPc2 p := by
    simp only [upperBoundPc2]
    have hdiv : (p.μ + p.α) / (2 * p.β) ≤ 1 - Pbar := (div_le_iff₀ h2β).mpr (by linarith)
    linarith
  have hstrict : 0 < I0bar → Pbar < upperBoundPc2 p := by
    intro hI0_pos
    have hlt_C : (p.μ + p.α) * Cbar < 2 * p.β * (1 - Pbar) * Cbar := by nlinarith
    have hlt_lin : p.μ + p.α < 2 * p.β * (1 - Pbar) := lt_of_mul_lt_mul_right hlt_C hC.le
    simp only [upperBoundPc2]
    have hdiv : (p.μ + p.α) / (2 * p.β) < 1 - Pbar := (div_lt_iff₀ h2β).mpr (by linarith)
    linarith
  exact ⟨hbound, hstrict, (upperBoundPc2_pos_iff hβ).mp (lt_of_lt_of_le hP hbound)⟩

/-- **Case 3 steady-state upper bound (Equation (2.21), SM3.3)**: any positive steady-state
moment tuple `(Pbar, Cbar, Dbar, I1bar, I2bar)` with `I1bar, I2bar ≥ 0` satisfies
`Pbar ≤ upperBoundPc3 p` and `(μ + α)² < 2β`. -/
theorem case3_steady_state_bound {p : CaseParams}
    (hβ : 0 < p.β) (hμ : 0 < p.μ) (hα : 0 < p.α)
    {Pbar Cbar Dbar I1bar I2bar : ℝ} (hP : 0 < Pbar) (hI1 : 0 ≤ I1bar) (hI2 : 0 ≤ I2bar)
    (h1 : 0 = -p.μ * Pbar + p.β * (1 - Pbar) * Dbar)
    (h2 : 0 = -(p.μ + p.α) * Cbar + p.β * (1 - Pbar) * (2 * Dbar - I1bar))
    (h3 : 0 = -(p.μ + p.α) * Dbar + Cbar - p.β * (1 - Pbar) * I2bar) :
    Pbar ≤ upperBoundPc3 p ∧ (p.μ + p.α) ^ 2 < 2 * p.β := by
  have hprod : p.β * (1 - Pbar) * Dbar = p.μ * Pbar := by linarith
  have hD : 0 < Dbar := by
    by_contra hle; push Not at hle
    have hD_ne : Dbar ≠ 0 := fun h0 => by rw [h0, mul_zero] at hprod; nlinarith
    have hD_neg : Dbar < 0 := lt_of_le_of_ne hle hD_ne
    have h1P_neg : p.β * (1 - Pbar) < 0 := by by_contra hnn; push Not at hnn; nlinarith
    have hC_pos : 0 < Cbar := by
      have : 0 < (p.μ + p.α) * Cbar := by nlinarith
      nlinarith
    have : 0 < -(p.μ + p.α) * Dbar + Cbar - p.β * (1 - Pbar) * I2bar := by nlinarith
    linarith
  have h1P : 0 < p.β * (1 - Pbar) := by by_contra hle; push Not at hle; nlinarith
  have hDC : (p.μ + p.α) * Dbar ≤ Cbar := by nlinarith
  have hCD : (p.μ + p.α) * Cbar ≤ 2 * p.β * (1 - Pbar) * Dbar := by nlinarith
  have hsq : (p.μ + p.α) ^ 2 * Dbar ≤ 2 * p.β * (1 - Pbar) * Dbar := by nlinarith
  have hquad : (p.μ + p.α) ^ 2 ≤ 2 * p.β * (1 - Pbar) := le_of_mul_le_mul_right hsq hD
  have h2β : 0 < 2 * p.β := by linarith
  have hbound : Pbar ≤ upperBoundPc3 p := by
    simp only [upperBoundPc3]
    have hdiv : (p.μ + p.α) ^ 2 / (2 * p.β) ≤ 1 - Pbar := (div_le_iff₀ h2β).mpr (by linarith)
    linarith
  exact ⟨hbound, (upperBoundPc3_pos_iff hβ).mp (lt_of_lt_of_le hP hbound)⟩

private lemma quadratic_bound_le_upperBoundPc4 {p : CaseParams}
    (hβ : 0 < p.β) (hμ : 0 < p.μ) (hα : 0 < p.α) {Pbar : ℝ} (hP : 0 < Pbar)
    (hquad : (p.μ * Pbar + p.α) ^ 2 ≤ 2 * p.β * (1 - Pbar)) :
    Pbar ≤ upperBoundPc4 p ∧ p.α ^ 2 < 2 * p.β := by
  set B := p.α * p.μ + p.β
  set D := B ^ 2 - p.μ ^ 2 * (p.α ^ 2 - 2 * p.β)
  have hsq_le : (p.μ ^ 2 * Pbar + B) ^ 2 ≤ D := by
    have hid : (p.μ ^ 2 * Pbar + B) ^ 2 - D =
        p.μ ^ 2 * ((p.μ * Pbar + p.α) ^ 2 - 2 * p.β * (1 - Pbar)) := by simp only [B, D]; ring
    have hnonneg : 0 ≤ p.μ ^ 2 := sq_nonneg p.μ
    nlinarith
  have hlin_le : p.μ ^ 2 * Pbar + B ≤ Real.sqrt D := le_sqrt_of_sq_le hsq_le
  have hμ2 : 0 < p.μ ^ 2 := sq_pos_of_pos hμ
  have hbound : Pbar ≤ upperBoundPc4 p := by
    simp only [upperBoundPc4]; rw [le_div_iff₀ hμ2]; linarith
  exact ⟨hbound, (upperBoundPc4_pos_iff hβ hμ hα).mp (lt_of_lt_of_le hP hbound)⟩

/-- **Case 4 steady-state upper bound (Equation (2.22), SM3.3)**: any positive steady-state
moment tuple `(Pbar, Cbar, Dbar, I1bar, I2bar)` with `I1bar, I2bar ≥ 0` satisfies
`(μ Pbar + α)² ≤ 2β (1 - Pbar)`, hence `Pbar ≤ upperBoundPc4 p` and `α² < 2β`. -/
theorem case4_steady_state_bound {p : CaseParams}
    (hβ : 0 < p.β) (hμ : 0 < p.μ) (hα : 0 < p.α)
    {Pbar Cbar Dbar I1bar I2bar : ℝ} (hP : 0 < Pbar) (hI1 : 0 ≤ I1bar) (hI2 : 0 ≤ I2bar)
    (h1 : 0 = -p.μ * Pbar ^ 2 + p.β * (1 - Pbar) * Dbar)
    (h2 : 0 = -(p.μ * Pbar + p.α) * Cbar + p.β * (1 - Pbar) * (2 * Dbar - I1bar))
    (h3 : 0 = -(p.μ * Pbar + p.α) * Dbar + Cbar - p.β * (1 - Pbar) * I2bar) :
    (p.μ * Pbar + p.α) ^ 2 ≤ 2 * p.β * (1 - Pbar) ∧
      Pbar ≤ upperBoundPc4 p ∧ p.α ^ 2 < 2 * p.β := by
  have hprod : p.β * (1 - Pbar) * Dbar = p.μ * Pbar ^ 2 := by linarith
  have hμP : 0 < p.μ * Pbar + p.α := by nlinarith
  have hD : 0 < Dbar := by
    by_contra hle; push Not at hle
    have hD_ne : Dbar ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hprod; nlinarith [sq_pos_of_pos hP]
    have hD_neg : Dbar < 0 := lt_of_le_of_ne hle hD_ne
    have h1P_neg : p.β * (1 - Pbar) < 0 := by
      by_contra hnn; push Not at hnn; nlinarith [sq_pos_of_pos hP]
    have hC_pos : 0 < Cbar := by
      have : 0 < (p.μ * Pbar + p.α) * Cbar := by nlinarith
      nlinarith
    have : 0 < -(p.μ * Pbar + p.α) * Dbar + Cbar - p.β * (1 - Pbar) * I2bar := by nlinarith
    linarith
  have h1P : 0 < p.β * (1 - Pbar) := by
    by_contra hle; push Not at hle; nlinarith [sq_pos_of_pos hP]
  have hDC : (p.μ * Pbar + p.α) * Dbar ≤ Cbar := by nlinarith
  have hCD : (p.μ * Pbar + p.α) * Cbar ≤ 2 * p.β * (1 - Pbar) * Dbar := by nlinarith
  have hsq : (p.μ * Pbar + p.α) ^ 2 * Dbar ≤ 2 * p.β * (1 - Pbar) * Dbar := by nlinarith
  have hquad : (p.μ * Pbar + p.α) ^ 2 ≤ 2 * p.β * (1 - Pbar) := le_of_mul_le_mul_right hsq hD
  obtain ⟨hbound, hcond⟩ := quadratic_bound_le_upperBoundPc4 hβ hμ hα hP hquad
  exact ⟨hquad, hbound, hcond⟩

/-- **Case 5 steady-state moment dichotomy (Section SM3.3)**: when `γ Pbar ≠ β (1 - Pbar)`,
`Dbar > 0`, and `I1bar, I2bar ≥ 0`, non-negativity of `I1bar, I2bar` splits into two regimes:
either `Pbar < β / (γ + β)` with `(μ Pbar + α)² ≤ 2β (1 - Pbar)`, or `Pbar > β / (γ + β)` with
`2β (1 - Pbar) ≤ (μ Pbar + α)²`. -/
theorem case5_steady_state_dichotomy {p : CaseParams}
    (hβ : 0 < p.β) (hμ : 0 < p.μ) (hα : 0 < p.α) (hγ : 0 < p.γ)
    {Pbar Cbar Dbar I1bar I2bar : ℝ}
    (hP : 0 < Pbar) (hD : 0 < Dbar) (hI1 : 0 ≤ I1bar) (hI2 : 0 ≤ I2bar)
    (hne : p.γ * Pbar ≠ p.β * (1 - Pbar))
    (h2 : 0 = -(p.μ * Pbar + p.α) * Cbar + p.γ * Pbar * I1bar +
      p.β * (1 - Pbar) * (2 * Dbar - I1bar))
    (h3 : 0 = -(p.μ * Pbar + p.α) * Dbar + Cbar +
      p.γ * Pbar * I2bar - p.β * (1 - Pbar) * I2bar) :
    (Pbar < p.β / (p.γ + p.β) ∧ (p.μ * Pbar + p.α) ^ 2 ≤ 2 * p.β * (1 - Pbar)) ∨
      (p.β / (p.γ + p.β) < Pbar ∧ 2 * p.β * (1 - Pbar) ≤ (p.μ * Pbar + p.α) ^ 2) := by
  have hγβ : 0 < p.γ + p.β := by linarith
  have hμP : 0 < p.μ * Pbar + p.α := by nlinarith
  have hI1_eq : (p.γ * Pbar - p.β * (1 - Pbar)) * I1bar =
      (p.μ * Pbar + p.α) * Cbar - 2 * p.β * (1 - Pbar) * Dbar := by linarith
  have hI2_eq : (p.γ * Pbar - p.β * (1 - Pbar)) * I2bar =
      (p.μ * Pbar + p.α) * Dbar - Cbar := by linarith
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · left
    have hP_lt : Pbar < p.β / (p.γ + p.β) := by rw [lt_div_iff₀ hγβ]; linarith
    have h1 : (p.μ * Pbar + p.α) * Cbar ≤ 2 * p.β * (1 - Pbar) * Dbar := by nlinarith
    have h2' : (p.μ * Pbar + p.α) * Dbar ≤ Cbar := by nlinarith
    have hsq : (p.μ * Pbar + p.α) ^ 2 * Dbar ≤ 2 * p.β * (1 - Pbar) * Dbar := by nlinarith
    exact ⟨hP_lt, le_of_mul_le_mul_right hsq hD⟩
  · right
    have hP_gt : p.β / (p.γ + p.β) < Pbar := by rw [div_lt_iff₀ hγβ]; linarith
    have h1 : 2 * p.β * (1 - Pbar) * Dbar ≤ (p.μ * Pbar + p.α) * Cbar := by nlinarith
    have h2' : Cbar ≤ (p.μ * Pbar + p.α) * Dbar := by nlinarith
    have hsq : 2 * p.β * (1 - Pbar) * Dbar ≤ (p.μ * Pbar + p.α) ^ 2 * Dbar := by nlinarith
    exact ⟨hP_gt, le_of_mul_le_mul_right hsq hD⟩

/-- **Case 5 steady-state upper bound (Equation (2.23), SM3.3)**: in the regime
`Pbar < β / (γ + β)`, any positive steady-state moment tuple `(Pbar, Cbar, Dbar, I1bar, I2bar)`
with `I1bar, I2bar ≥ 0` satisfies `Pbar ≤ upperBoundPc5 p` and `α² < 2β`. -/
theorem case5_steady_state_bound {p : CaseParams}
    (hβ : 0 < p.β) (hμ : 0 < p.μ) (hα : 0 < p.α) (hγ : 0 < p.γ)
    {Pbar Cbar Dbar I1bar I2bar : ℝ}
    (hP : 0 < Pbar) (hI1 : 0 ≤ I1bar) (hI2 : 0 ≤ I2bar)
    (hreg : Pbar < p.β / (p.γ + p.β))
    (h1 : 0 = -p.μ * Pbar ^ 2 + p.γ * Pbar * Dbar + p.β * (1 - Pbar) * Dbar)
    (h2 : 0 = -(p.μ * Pbar + p.α) * Cbar + p.γ * Pbar * I1bar +
      p.β * (1 - Pbar) * (2 * Dbar - I1bar))
    (h3 : 0 = -(p.μ * Pbar + p.α) * Dbar + Cbar +
      p.γ * Pbar * I2bar - p.β * (1 - Pbar) * I2bar) :
    Pbar ≤ upperBoundPc5 p ∧ p.α ^ 2 < 2 * p.β := by
  have hγβ : 0 < p.γ + p.β := by linarith
  have hlt : p.γ * Pbar < p.β * (1 - Pbar) := by
    have := (lt_div_iff₀ hγβ).mp hreg; linarith
  have hden : 0 < p.γ * Pbar + p.β * (1 - Pbar) := by nlinarith
  have hD : 0 < Dbar := by
    have hprod : (p.γ * Pbar + p.β * (1 - Pbar)) * Dbar = p.μ * Pbar ^ 2 := by linarith
    have : 0 < p.μ * Pbar ^ 2 := mul_pos hμ (sq_pos_of_pos hP)
    nlinarith
  rcases case5_steady_state_dichotomy hβ hμ hα hγ hP hD hI1 hI2 hlt.ne h2 h3 with
    ⟨_, hquad⟩ | ⟨hgt, _⟩
  · obtain ⟨hPc4, hcond⟩ := quadratic_bound_le_upperBoundPc4 hβ hμ hα hP hquad
    exact ⟨le_min hPc4 hreg.le, hcond⟩
  · exact absurd hreg (not_lt.mpr hgt.le)

private lemma mul_exp_neg_mul_props {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun a : ℝ => a * Real.exp (-c * a)) (Ioi 0) ∧
      ∫ a in Ioi (0 : ℝ), a * Real.exp (-c * a) = 1 / c ^ 2 := by
  have hc_ne : c ≠ 0 := hc.ne'
  let g : ℝ → ℝ := fun a => -(1 + c * a) / c ^ 2 * Real.exp (-c * a)
  have hderiv : ∀ a ∈ Ici (0 : ℝ), HasDerivAt g (a * Real.exp (-c * a)) a := by
    intro a _
    have hexp : HasDerivAt (fun s => Real.exp (-c * s)) (-c * Real.exp (-c * a)) a := by
      simpa [mul_comm] using ((hasDerivAt_id a).const_mul (-c)).exp
    have hlin : HasDerivAt (fun s => -(1 + c * s) / c ^ 2) (-c / c ^ 2) a := by
      have h1 : HasDerivAt (fun s => 1 + c * s) c a := by
        simpa using ((hasDerivAt_id a).const_mul c).const_add 1
      convert h1.neg.div_const (c ^ 2) using 1
    convert hlin.mul hexp using 1
    field_simp; ring
  have htend : Tendsto g atTop (𝓝 0) := by
    have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp
      (tendsto_id.const_mul_atTop hc)
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_id.const_mul_atTop hc)
    have hcomb := (h0.const_mul (-1 / c ^ 2)).add (h1.const_mul (-1 / c ^ 2))
    simp only [mul_zero, add_zero] at hcomb
    refine hcomb.congr fun a => ?_
    simp only [g, Function.comp_apply, id_eq, pow_zero, pow_one, one_mul, neg_mul]
    field_simp; ring
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv
    (fun a ha => mul_nonneg ha.out.le (Real.exp_nonneg _)) htend, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
    (fun a ha => mul_nonneg ha.out.le (Real.exp_nonneg _)) htend]
  simp only [g, mul_zero, add_zero, Real.exp_zero, mul_one]
  ring

/-- **Case 5 large-`γ` counterexample (Section SM3.3)**: for `p = ⟨5, 200, 1, 500⟩`, all parameter
hypotheses hold (`0 < β, μ, α, γ`, `α² < 2β`, and `γ / (α e) < μ`), yet `upperBoundPc5 p = 1 / 101`
and the Intermediate Value Theorem produces a steady-state solution `Pbar ∈ (upperBoundPc5 p, 1)`
of `1 = 2 ∫₀^∞ β(a, Pbar) S(a, Pbar) da` violating `Pbar ≤ upperBoundPc5 p`. -/
theorem case5_large_gamma_counterexample :
    let p : CaseParams := ⟨5, 200, 1, 500⟩
    0 < p.β ∧ 0 < p.μ ∧ 0 < p.α ∧ 0 < p.γ ∧
      p.α ^ 2 < 2 * p.β ∧ p.γ / (p.α * Real.exp 1) < p.μ ∧
      ∃ Pbar ∈ Ioo (upperBoundPc5 p) 1,
        1 = 2 * ∫ a in Ioi (0 : ℝ),
          divisionRate .case5 p a Pbar * steadySurvival .case5 p Pbar a ∧
        ¬ (Pbar ≤ upperBoundPc5 p) := by
  intro p
  have hexp1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hγ_cond : p.γ / (p.α * Real.exp 1) < p.μ := by
    simp only [p]; rw [div_lt_iff₀ (by positivity)]; nlinarith
  have hPc5 : upperBoundPc5 p = 1 / 101 := by
    simp only [upperBoundPc5, upperBoundPc4, p]
    have hfrac : (5 : ℝ) / (500 + 5) = 1 / 101 := by norm_num
    rw [hfrac]
    refine min_eq_right ?_
    have hsq : ((200 : ℝ) ^ 2 * (1 / 101) + (1 * 200 + 5)) ^ 2 ≤
        (1 * 200 + 5) ^ 2 - 200 ^ 2 * (1 ^ 2 - 2 * 5) := by norm_num
    have hle := le_sqrt_of_sq_le hsq
    rw [le_div_iff₀ (by positivity)]; linarith
  let J : ℝ → ℝ := fun Pbar =>
    2 * ∫ a in Ioi (0 : ℝ), divisionRate .case5 p a Pbar * steadySurvival .case5 p Pbar a
  have hJ_left : 1 < J (1 / 101) := by
    have hS : ∀ a : ℝ, steadySurvival .case5 p (1 / 101) a = Real.exp (-(200 / 101) * a) := by
      intro a
      simp only [steadySurvival, deathRate_case5, divisionRate_case5, p]
      have hcongr : (∫ a' in (0 : ℝ)..a,
          ((200 - 500 * a' * Real.exp (-1 * a')) * (1 / 101) +
            5 * a' * Real.exp (-1 * a') * (1 - 1 / 101))) =
          ∫ _ in (0 : ℝ)..a, (200 / 101 : ℝ) := by
        refine intervalIntegral.integral_congr fun a' _ => ?_; ring
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
      congr 1; ring
    have hJ_eq : J (1 / 101) =
        (1000 / 101 : ℝ) * ∫ a in Ioi (0 : ℝ), a * Real.exp (-(301 / 101) * a) := by
      simp only [J]
      have hfun : (fun a => divisionRate .case5 p a (1 / 101) *
          steadySurvival .case5 p (1 / 101) a) =
          fun a => (500 / 101 : ℝ) * (a * Real.exp (-(301 / 101) * a)) := by
        ext a; rw [hS a]; simp only [divisionRate_case5, p]
        calc
          5 * a * Real.exp (-1 * a) * (1 - 1 / 101) * Real.exp (-(200 / 101) * a)
              = (500 / 101 : ℝ) * a * (Real.exp (-1 * a) * Real.exp (-(200 / 101) * a)) := by ring
          _ = (500 / 101 : ℝ) * a * Real.exp (-1 * a + -(200 / 101) * a) := by
              rw [← Real.exp_add]
          _ = (500 / 101 : ℝ) * (a * Real.exp (-(301 / 101) * a)) := by
              have hexp : -1 * a + -(200 / 101) * a = -(301 / 101) * a := by ring
              rw [hexp]; ring
      rw [hfun, integral_const_mul]; ring
    rw [hJ_eq, (mul_exp_neg_mul_props (by norm_num : (0 : ℝ) < 301 / 101)).2]
    norm_num
  have hJ_right : J 1 < 1 := by
    have h0 : J 1 = 0 := by simp [J, divisionRate_case5, p]
    linarith
  have hJ_cont : ContinuousOn J (Icc (1 / 101 : ℝ) 1) := by
    refine continuousOn_const.mul ?_
    let F : ℝ → ℝ → ℝ := fun Pbar a =>
      divisionRate .case5 p a Pbar * steadySurvival .case5 p Pbar a
    have hF_cont : Continuous (fun q : ℝ × ℝ => F q.1 q.2) := by
      have hdiv : Continuous (fun q : ℝ × ℝ => divisionRate .case5 p q.2 q.1) := by
        simp only [divisionRate_case5, p]; fun_prop
      have hsurv : Continuous (fun q : ℝ × ℝ => steadySurvival .case5 p q.1 q.2) := by
        have hint_formula : ∀ Pbar a : ℝ,
            (∫ a' in (0 : ℝ)..a, (deathRate .case5 p a' Pbar + divisionRate .case5 p a' Pbar)) =
              200 * Pbar * a + (5 * (1 - Pbar) - 500 * Pbar) *
                (1 - Real.exp (-a) * (1 + a)) := by
          intro Pbar a
          let g : ℝ → ℝ := fun x =>
            200 * Pbar * x + (5 * (1 - Pbar) - 500 * Pbar) * (1 - Real.exp (-x) * (1 + x))
          have hdg : ∀ x ∈ uIcc (0 : ℝ) a, HasDerivAt g
              (deathRate .case5 p x Pbar + divisionRate .case5 p x Pbar) x := by
            intro x _
            have hexp : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-x)) x := by
              simpa using (hasDerivAt_id x).neg.exp
            have hlin : HasDerivAt (fun s : ℝ => 1 + s) 1 x := (hasDerivAt_id x).const_add 1
            have h1 : HasDerivAt (fun s : ℝ => 200 * Pbar * s) (200 * Pbar) x := by
              simpa using (hasDerivAt_id x).const_mul (200 * Pbar)
            have h2 := ((hexp.mul hlin).const_sub 1).const_mul (5 * (1 - Pbar) - 500 * Pbar)
            convert h1.add h2 using 1
            simp only [deathRate_case5, divisionRate_case5, p]; ring
          have hcont_d : Continuous (fun x =>
              deathRate .case5 p x Pbar + divisionRate .case5 p x Pbar) :=
            (rateSum_continuous .case5 p).comp (continuous_id.prodMk continuous_const)
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdg (hcont_d.intervalIntegrable 0 a)]
          dsimp only [g]; norm_num
        have heq_s : (fun q : ℝ × ℝ => steadySurvival .case5 p q.1 q.2) = fun q =>
            Real.exp (-(200 * q.1 * q.2 + (5 * (1 - q.1) - 500 * q.1) *
              (1 - Real.exp (-q.2) * (1 + q.2)))) := by
          ext q; simp only [steadySurvival, hint_formula]
        rw [heq_s]; fun_prop
      exact hdiv.mul hsurv
    have hdom := MeasureTheory.continuous_of_dominated (μ := volume.restrict (Ioi (0 : ℝ)))
      (F := fun x : Icc (1 / 101 : ℝ) 1 => F x.1)
      (bound := fun a : ℝ => 5 * (a * Real.exp (-1 * a)))
      (fun x => (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun x => by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
        have ha0 : 0 ≤ a := ha.out.le
        have hx1 : 1 / 101 ≤ x.1 := x.2.1
        have hx2 : x.1 ≤ 1 := x.2.2
        have hrate_nonneg : ∀ a' ∈ Icc (0 : ℝ) a,
            0 ≤ deathRate .case5 p a' x.1 + divisionRate .case5 p a' x.1 := by
          intro a' ha'
          have ha'0 : 0 ≤ a' := ha'.1
          have hbound_a' : a' * Real.exp (-1 * a') ≤ (1 * Real.exp 1)⁻¹ :=
            mul_exp_neg_le zero_lt_one
          have hdeath : 0 ≤ (200 - 500 * a' * Real.exp (-1 * a')) * x.1 := by
            refine mul_nonneg ?_ (by linarith)
            have : 500 * (1 * Real.exp 1)⁻¹ ≤ 200 := by
              rw [one_mul, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]; nlinarith
            nlinarith
          simp only [deathRate_case5, divisionRate_case5, p]
          have hdiv_nn : 0 ≤ 5 * a' * Real.exp (-1 * a') * (1 - x.1) :=
            mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha'0) (Real.exp_nonneg _))
              (by linarith)
          linarith
        have hint_nonneg : 0 ≤ ∫ a' in (0 : ℝ)..a,
            (deathRate .case5 p a' x.1 + divisionRate .case5 p a' x.1) :=
          intervalIntegral.integral_nonneg ha0 hrate_nonneg
        have hS_le : steadySurvival .case5 p x.1 a ≤ 1 := by
          simp only [steadySurvival, Real.exp_le_one_iff]; linarith
        have hdiv_nn : 0 ≤ 5 * a * Real.exp (-1 * a) * (1 - x.1) :=
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha0) (Real.exp_nonneg _)) (by linarith)
        have hF_nonneg : 0 ≤ F x.1 a := by
          simp only [F, divisionRate_case5, steadySurvival, p]
          exact mul_nonneg hdiv_nn (Real.exp_nonneg _)
        rw [Real.norm_of_nonneg hF_nonneg]
        simp only [F, divisionRate_case5, p]
        have hdiv_le : 5 * a * Real.exp (-1 * a) * (1 - x.1) ≤ 5 * (a * Real.exp (-1 * a)) := by
          have hrew : 5 * a * Real.exp (-1 * a) * (1 - x.1) =
              5 * (1 - x.1) * (a * Real.exp (-1 * a)) := by ring
          rw [hrew]
          exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg ha0 (Real.exp_nonneg _))
        calc
          5 * a * Real.exp (-1 * a) * (1 - x.1) * steadySurvival .case5 p x.1 a
              ≤ 5 * a * Real.exp (-1 * a) * (1 - x.1) * 1 :=
                mul_le_mul_of_nonneg_left hS_le hdiv_nn
          _ ≤ 5 * (a * Real.exp (-1 * a)) := by linarith)
      ((mul_exp_neg_mul_props zero_lt_one).1.const_mul 5)
      (ae_of_all _ fun a => hF_cont.comp (continuous_subtype_val.prodMk continuous_const))
    exact continuousOn_iff_continuous_domRestrict.mpr hdom
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hγ_cond, ?_⟩
  rw [hPc5]
  obtain ⟨Pbar, hPbar_mem, hPbar_eq⟩ :=
    intermediate_value_Ioo' (by norm_num : (1 / 101 : ℝ) ≤ 1) hJ_cont ⟨hJ_right, hJ_left⟩
  exact ⟨Pbar, hPbar_mem, hPbar_eq.symm, not_le.mpr hPbar_mem.1⟩

end Papers.arxiv_2511_17279
