module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrico Biffis, Cristina Di Girolami,
   Salvatore Federico, Fausto Gozzi, "High risk aversion Merton's problem without transversality
   conditions", arXiv:2508.02596, https://arxiv.org/abs/2508.02596. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02596.ValueFunction

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Stationary Hamilton–Jacobi–Bellman Equation (`arXiv:2508.02596`, §3.3)

Formalizes the HJB operator, value-function calculus, closed-form constant characterization,
non-uniqueness remark, and Dynamic Programming Principle of Subsection 3.3 (`\label{sec:HJB}`):
1. Current-value Hamiltonian $\mathcal{H}_{cv}(x, p, P; c, \pi)$, supremum Hamiltonian
   $\mathcal{H}_{\max}^{\sup}(x, p, P)$ (`\eqref{maxH}`), and closed-form maximized Hamiltonian
   $\mathcal{H}_{\max}(x, p, P)$ (`\eqref{eq318b}`), together with the pointwise optimality of
   $c_{\max}(p) = p^{-1/\gamma}$ and $\pi_{\max}(p, P) = -\lambda p / (\sigma P)$ for $p > 0 > P$.
2. Real-valued power value function $V_{\mathrm{real}}(x) = a x^{1 - \gamma} / (1 - \gamma)$,
   its first and second derivatives on $(0, \infty)$, and classical $C^2$ HJB predicates
   (`SolvesHJBMerton3` for `\eqref{HJBMerton3}`, and `SolvesHJBClassical` / `IsHJBSupersolution` /
   `IsHJBSubsolution` with $v' > 0 > v''$ for `\eqref{HJB3}`).
3. Proposition 3.4 (`\label{expression a}`, `\eqref{Equa}`): algebraic uniqueness of the
   constant $a = \bigl((\rho - (1 - \gamma)(r + \lambda^2 / (2\gamma))) / \gamma\bigr)^{-\gamma}$
   among classical power solutions `powerValueReal_solvesHJB_imp_const_eq`.
4. Remark 3.5 (`\label{rm:uniq}`): non-uniqueness of solutions to `\eqref{HJBMerton3}` without
   boundary conditions ($v \equiv 0$ solves `\eqref{HJBMerton3}` while $V(x) < 0$).
5. Dynamic Programming Principle (`\eqref{DPP}`): `DynamicProgrammingPrinciple`.

## Main declarations

* `Papers.«arxiv-2508.02596».hamiltonianCV`, `Papers.«arxiv-2508.02596».hamiltonianMaxSup`,
  `Papers.«arxiv-2508.02596».hamiltonianMax`,
  `Papers.«arxiv-2508.02596».optimalConsumptionFeedback`,
  `Papers.«arxiv-2508.02596».optimalPortfolioFeedback`
* `Papers.«arxiv-2508.02596».hamiltonianCV_le_hamiltonianMax`,
  `Papers.«arxiv-2508.02596».hamiltonianMaxSup_eq_coe_hamiltonianMax`,
  `Papers.«arxiv-2508.02596».consumption_utility_sub_linear_le`
* `Papers.«arxiv-2508.02596».powerValueReal`, `Papers.«arxiv-2508.02596».valueReal`
* `Papers.«arxiv-2508.02596».SolvesHJBMerton3`,
  `Papers.«arxiv-2508.02596».SolvesHJBClassical`, `Papers.«arxiv-2508.02596».IsHJBSupersolution`,
  `Papers.«arxiv-2508.02596».IsHJBSubsolution`,
  `Papers.«arxiv-2508.02596».DynamicProgrammingPrinciple`
* `Papers.«arxiv-2508.02596».optimalValueConstant`,
  `Papers.«arxiv-2508.02596».optimalConsumptionProp`,
  `Papers.«arxiv-2508.02596».optimalPortfolioProp`,
  `Papers.«arxiv-2508.02596».powerValueReal_solvesHJB_imp_const_eq`
* `Papers.«arxiv-2508.02596».hjb_nonuniqueness_zero_solution`

## Source correspondence

* `2025-07-31_FINAL2.tex` (`arXiv:2508.02596`, Subsection 3.3):
  * Hamiltonians & maximizers (`\eqref{HJBMerton3}`–`\eqref{eq318b}`): `hamiltonianCV`,
    `hamiltonianMaxSup`, `optimalConsumptionFeedback`, `optimalPortfolioFeedback`, `hamiltonianMax`,
    `hamiltonianCV_le_hamiltonianMax`, `hamiltonianMaxSup_eq_coe_hamiltonianMax`.
  * Classical HJB (`\eqref{HJBMerton3}`, `\eqref{HJB3}`) & DPP (`\eqref{DPP}`):
    `SolvesHJBMerton3`, `SolvesHJBClassical`, `DynamicProgrammingPrinciple`.
  * Proposition 3.4 (`\label{expression a}`, `\eqref{Equa}`): `optimalValueConstant`,
    `optimalConsumptionProp`, `optimalPortfolioProp`, `powerValueReal_solvesHJB_imp_const_eq`.
  * Remark 3.5 (`\label{rm:uniq}`): `hjb_nonuniqueness_zero_solution`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2508_02596

/-! ### Current-value Hamiltonian and pointwise maximization -/

section Hamiltonian

/-- Current-value Hamiltonian
`ℋ_cv(x, p, P; c, π) = r x p + π σ λ p + (1 / 2) π^2 σ^2 P - c p + c^{1 - γ} / (1 - γ)`
for `x > 0`, `(p, P) ∈ ℝ^2`, and `(c, π) ∈ (0, ∞) × ℝ` (`\eqref{maxH}`). -/
def hamiltonianCV (r σ lam γ x p P c π : ℝ) : ℝ :=
  r * x * p + π * σ * lam * p + (1 / 2) * π ^ 2 * σ ^ 2 * P - c * p + c ^ (1 - γ) / (1 - γ)

/-- Definitional unfolding of `hamiltonianCV`. -/
theorem hamiltonianCV_def (r σ lam γ x p P c π : ℝ) :
    hamiltonianCV r σ lam γ x p P c π =
      r * x * p + π * σ * lam * p + (1 / 2) * π ^ 2 * σ ^ 2 * P - c * p +
        c ^ (1 - γ) / (1 - γ) :=
  rfl

/-- Maximizing consumption feedback `c_max(x, p, P) = p^{-1 / γ}` for `p > 0` (`\eqref{maxcpi}`). -/
def optimalConsumptionFeedback (γ p : ℝ) : ℝ :=
  p ^ (-(1 / γ))

/-- Definitional unfolding of `optimalConsumptionFeedback`. -/
theorem optimalConsumptionFeedback_def (γ p : ℝ) :
    optimalConsumptionFeedback γ p = p ^ (-(1 / γ)) :=
  rfl

/-- Strict positivity of `optimalConsumptionFeedback` when `0 < p`. -/
theorem optimalConsumptionFeedback_pos {γ p : ℝ} (hp : 0 < p) :
    0 < optimalConsumptionFeedback γ p :=
  Real.rpow_pos_of_pos hp _

/-- Maximizing portfolio feedback `π_max(x, p, P) = -λ p / (σ P)` for `p > 0`, `P < 0`
(`\eqref{maxcpi}`). -/
def optimalPortfolioFeedback (σ lam p P : ℝ) : ℝ :=
  -(lam * p / (σ * P))

/-- Definitional unfolding of `optimalPortfolioFeedback`. -/
theorem optimalPortfolioFeedback_def (σ lam p P : ℝ) :
    optimalPortfolioFeedback σ lam p P = -(lam * p / (σ * P)) :=
  rfl

/-- Maximized Hamiltonian
`ℋ_max(x, p, P) = r x p - (λ^2 / 2) (p^2 / P) + (γ / (1 - γ)) p^{(γ - 1) / γ}`
for `p > 0`, `P < 0` (`\eqref{eq318b}`). -/
def hamiltonianMax (r lam γ x p P : ℝ) : ℝ :=
  r * x * p - lam ^ 2 / 2 * (p ^ 2 / P) + γ / (1 - γ) * p ^ ((γ - 1) / γ)

/-- Definitional unfolding of `hamiltonianMax`. -/
theorem hamiltonianMax_def (r lam γ x p P : ℝ) :
    hamiltonianMax r lam γ x p P =
      r * x * p - lam ^ 2 / 2 * (p ^ 2 / P) + γ / (1 - γ) * p ^ ((γ - 1) / γ) :=
  rfl

private lemma consumption_utility_sub_linear_eq_at_opt {γ p : ℝ} (hγ : 1 < γ) (hp : 0 < p) :
    (optimalConsumptionFeedback γ p) ^ (1 - γ) / (1 - γ) -
        optimalConsumptionFeedback γ p * p =
      γ / (1 - γ) * p ^ ((γ - 1) / γ) := by
  have hγ0 : γ ≠ 0 := by linarith
  have h1γ : 1 - γ ≠ 0 := by linarith
  rw [optimalConsumptionFeedback_def]
  have h1 : (p ^ (-(1 / γ))) ^ (1 - γ) = p ^ ((γ - 1) / γ) := by
    rw [← Real.rpow_mul hp.le]
    congr 1
    field_simp [hγ0]
    ring
  have h2 : p ^ (-(1 / γ)) * p = p ^ ((γ - 1) / γ) := by
    conv_lhs => rhs; rw [← Real.rpow_one p]
    rw [← Real.rpow_add hp]
    congr 1
    field_simp [hγ0]
    ring
  rw [h1, h2]
  field_simp [h1γ]
  ring

/-- Pointwise Legendre–Fenchel inequality for CRRA utility (`γ > 1`, `p > 0`, `c > 0`):
`c^{1 - γ} / (1 - γ) - c p ≤ (γ / (1 - γ)) p^{(γ - 1) / γ}`. -/
theorem consumption_utility_sub_linear_le {γ p c : ℝ} (hγ : 1 < γ) (hp : 0 < p) (hc : 0 < c) :
    c ^ (1 - γ) / (1 - γ) - c * p ≤ γ / (1 - γ) * p ^ ((γ - 1) / γ) := by
  rw [← consumption_utility_sub_linear_eq_at_opt hγ hp]
  let c₀ : ℝ := optimalConsumptionFeedback γ p
  have hc₀ : 0 < c₀ := optimalConsumptionFeedback_pos hp
  let f : ℝ → ℝ := fun u ↦ u ^ (1 - γ) / (1 - γ) - u * p
  let f' : ℝ → ℝ := fun u ↦ u ^ (-γ) - p
  have h1γ : 1 - γ ≠ 0 := by linarith
  have hf_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt f (f' u) u := by
    intro u hu
    have hu' : 0 < u := hu
    have hpow : HasDerivAt (fun x : ℝ ↦ x ^ (1 - γ)) ((1 - γ) * u ^ (1 - γ - 1)) u :=
      Real.hasDerivAt_rpow_const (Or.inl hu'.ne')
    have hdiv : HasDerivAt (fun x : ℝ ↦ x ^ (1 - γ) / (1 - γ)) (u ^ (-γ)) u := by
      convert hpow.div_const (1 - γ) using 1
      have hexp : 1 - γ - 1 = -γ := by ring
      rw [hexp]
      field_simp [h1γ]
    have hlin : HasDerivAt (fun x : ℝ ↦ x * p) p u := by
      simpa using (hasDerivAt_id u).mul_const p
    exact hdiv.sub hlin
  change f c ≤ f c₀
  rcases le_total c c₀ with hle | hge
  · have hmono : MonotoneOn f (Ioc 0 c₀) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 c₀)
        (fun u hu ↦ (hf_deriv u hu.1).continuousAt.continuousWithinAt)
        (fun u hu ↦ ?_) (fun u hu ↦ ?_)
      · rw [interior_Ioc] at hu
        exact (hf_deriv u hu.1).differentiableAt.differentiableWithinAt
      · rw [interior_Ioc] at hu
        rw [(hf_deriv u hu.1).deriv]
        dsimp only [f']
        have hupow : p ≤ u ^ (-γ) := by
          have h1 : u ^ (-γ) ≥ c₀ ^ (-γ) :=
            Real.rpow_le_rpow_of_nonpos hu.1 hu.2.le (by linarith)
          have hc₀_pow : c₀ ^ (-γ) = p := by
            dsimp only [c₀, optimalConsumptionFeedback]
            rw [← Real.rpow_mul hp.le]
            have hexp : -(1 / γ) * (-γ) = 1 := by field_simp [show γ ≠ 0 by linarith]
            rw [hexp, Real.rpow_one]
          linarith
        linarith
    exact hmono ⟨hc, hle⟩ ⟨hc₀, le_rfl⟩ hle
  · have hanti : AntitoneOn f (Ici c₀) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici c₀)
        (fun u hu ↦ (hf_deriv u (lt_of_lt_of_le hc₀ hu)).continuousAt.continuousWithinAt)
        (fun u hu ↦ ?_) (fun u hu ↦ ?_)
      · rw [interior_Ici] at hu
        exact (hf_deriv u (hc₀.trans hu)).differentiableAt.differentiableWithinAt
      · rw [interior_Ici] at hu
        rw [(hf_deriv u (hc₀.trans hu)).deriv]
        dsimp only [f']
        have hupow : u ^ (-γ) ≤ p := by
          have h1 : u ^ (-γ) ≤ c₀ ^ (-γ) :=
            Real.rpow_le_rpow_of_nonpos hc₀ hu.le (by linarith)
          have hc₀_pow : c₀ ^ (-γ) = p := by
            dsimp only [c₀, optimalConsumptionFeedback]
            rw [← Real.rpow_mul hp.le]
            have hexp : -(1 / γ) * (-γ) = 1 := by field_simp [show γ ≠ 0 by linarith]
            rw [hexp, Real.rpow_one]
          linarith
        linarith
    exact hanti le_rfl hge hge

/-- Attaining the supremum in `\eqref{eq318b}`: for `σ > 0`, `γ > 1`, `p > 0`, `P < 0`,
`ℋ_cv(x, p, P; c_max, π_max) = ℋ_max(x, p, P)`. -/
theorem hamiltonianCV_eq_hamiltonianMax_at_feedback (r σ lam γ x p P : ℝ)
    (hσ : 0 < σ) (hγ : 1 < γ) (hp : 0 < p) (hP : P < 0) :
    hamiltonianCV r σ lam γ x p P
      (optimalConsumptionFeedback γ p) (optimalPortfolioFeedback σ lam p P) =
      hamiltonianMax r lam γ x p P := by
  rw [hamiltonianCV_def, hamiltonianMax_def]
  have hcons := consumption_utility_sub_linear_eq_at_opt hγ hp
  have hport : optimalPortfolioFeedback σ lam p P * σ * lam * p +
      (1 / 2) * optimalPortfolioFeedback σ lam p P ^ 2 * σ ^ 2 * P =
      -(lam ^ 2 / 2 * (p ^ 2 / P)) := by
    rw [optimalPortfolioFeedback_def]
    field_simp [hσ.ne', hP.ne]
    ring
  linarith

/-- Pointwise Hamiltonian maximization (`\eqref{maxH}`, `\eqref{maxcpi}`): for `σ > 0`, `γ > 1`,
`p > 0`, `P < 0`, `c > 0`, and `π ∈ ℝ`, `ℋ_cv(x, p, P; c, π) ≤ ℋ_max(x, p, P)`. -/
theorem hamiltonianCV_le_hamiltonianMax (r σ lam γ x p P c π : ℝ)
    (hσ : 0 < σ) (hγ : 1 < γ) (hp : 0 < p) (hP : P < 0) (hc : 0 < c) :
    hamiltonianCV r σ lam γ x p P c π ≤ hamiltonianMax r lam γ x p P := by
  rw [hamiltonianCV_def, hamiltonianMax_def]
  have hcons := consumption_utility_sub_linear_le hγ hp hc
  have hport : π * σ * lam * p + (1 / 2) * π ^ 2 * σ ^ 2 * P ≤
      -(lam ^ 2 / 2 * (p ^ 2 / P)) := by
    have hsq : π * σ * lam * p + (1 / 2) * π ^ 2 * σ ^ 2 * P +
        lam ^ 2 / 2 * (p ^ 2 / P) =
        (1 / 2) * σ ^ 2 * P * (π + lam * p / (σ * P)) ^ 2 := by
      field_simp [hσ.ne', hP.ne]
      ring
    have hnonpos : (1 / 2) * σ ^ 2 * P * (π + lam * p / (σ * P)) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) hP.le) (sq_nonneg _)
    linarith
  linarith

/-- Supremum-form maximized Hamiltonian `\eqref{maxH}`:
$$\mathcal{H}_{\max}^{\sup}(x, p, P) = \sup_{(c, \pi) \in (0, \infty) \times \mathbb{R}}
  \mathcal{H}_{cv}(x, p, P; c, \pi),$$
valued in `EReal` so the supremum is exact for every `(p, P) ∈ ℝ^2` without real-valued `sSup`
truncation when unbounded above. -/
def hamiltonianMaxSup (r σ lam γ x p P : ℝ) : EReal :=
  ⨆ (c : {c : ℝ // 0 < c}) (π : ℝ), (hamiltonianCV r σ lam γ x p P c.1 π : EReal)

/-- Definitional unfolding of `hamiltonianMaxSup`. -/
theorem hamiltonianMaxSup_def (r σ lam γ x p P : ℝ) :
    hamiltonianMaxSup r σ lam γ x p P =
      ⨆ (c : {c : ℝ // 0 < c}) (π : ℝ), (hamiltonianCV r σ lam γ x p P c.1 π : EReal) :=
  rfl

/-- For `σ > 0`, `γ > 1`, `p > 0`, and `P < 0`, the supremum definition `\eqref{maxH}`
(`hamiltonianMaxSup`) agrees with the closed-form formula `\eqref{eq318b}` (`hamiltonianMax`). -/
theorem hamiltonianMaxSup_eq_coe_hamiltonianMax {r σ lam γ x p P : ℝ}
    (hσ : 0 < σ) (hγ : 1 < γ) (hp : 0 < p) (hP : P < 0) :
    hamiltonianMaxSup r σ lam γ x p P = (hamiltonianMax r lam γ x p P : EReal) := by
  rw [hamiltonianMaxSup_def]
  refine le_antisymm ?_ ?_
  · exact iSup₂_le fun c π ↦ EReal.coe_le_coe_iff.mpr
      (hamiltonianCV_le_hamiltonianMax r σ lam γ x p P c.1 π hσ hγ hp hP c.2)
  · refine le_iSup₂_of_le ⟨optimalConsumptionFeedback γ p, optimalConsumptionFeedback_pos hp⟩
      (optimalPortfolioFeedback σ lam p P) ?_
    rw [hamiltonianCV_eq_hamiltonianMax_at_feedback r σ lam γ x p P hσ hγ hp hP]

/-- At `(p, P) = (0, 0)` with `γ > 1`, `hamiltonianMaxSup r σ lam γ x 0 0 = 0`, because
`c^{1 - γ} / (1 - γ) < 0` approaches `0` as `c → ∞`. -/
theorem hamiltonianMaxSup_zero_zero (r σ lam : ℝ) {γ : ℝ} (hγ : 1 < γ) (x : ℝ) :
    hamiltonianMaxSup r σ lam γ x 0 0 = 0 := by
  have h1γ : 1 - γ < 0 := by linarith
  have hγ1 : 0 < γ - 1 := by linarith
  rw [hamiltonianMaxSup_def]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun c π ↦ EReal.coe_le_coe_iff.mpr ?_
    rw [hamiltonianCV_def]
    simp only [mul_zero, zero_add, sub_zero]
    exact (div_neg_of_pos_of_neg (Real.rpow_pos_of_pos c.2 _) h1γ).le
  · by_contra hlt
    push Not at hlt
    set S : EReal := ⨆ (c : {c : ℝ // 0 < c}) (π : ℝ),
      (hamiltonianCV r σ lam γ x 0 0 c.1 π : EReal)
    have hbot : (hamiltonianCV r σ lam γ x 0 0 (1 : ℝ) 0 : EReal) ≤ S :=
      le_iSup₂_of_le ⟨1, one_pos⟩ (0 : ℝ) le_rfl
    have hne_bot : S ≠ ⊥ := ne_of_gt ((EReal.bot_lt_coe _).trans_le hbot)
    have hne_top : S ≠ ⊤ := ne_of_lt (hlt.trans (EReal.coe_lt_top 0))
    have hS_eq : (S.toReal : EReal) = S := EReal.coe_toReal hne_top hne_bot
    let y : ℝ := S.toReal
    have hy_neg : y < 0 := by
      rw [← hS_eq] at hlt
      exact EReal.coe_lt_coe_iff.mp hlt
    let c₀ : ℝ := ((-y / 2) * (γ - 1)) ^ (-(1 / (γ - 1)))
    have hbase_pos : 0 < (-y / 2) * (γ - 1) := by
      have : 0 < -y := neg_pos.mpr hy_neg
      positivity
    have hc₀_pos : 0 < c₀ := Real.rpow_pos_of_pos hbase_pos _
    have hc₀_eval : hamiltonianCV r σ lam γ x 0 0 c₀ 0 = y / 2 := by
      rw [hamiltonianCV_def]
      simp only [mul_zero, zero_add, sub_zero]
      have hpow : c₀ ^ (1 - γ) = (-y / 2) * (γ - 1) := by
        dsimp only [c₀]
        rw [← Real.rpow_mul hbase_pos.le]
        have hexp : -(1 / (γ - 1)) * (1 - γ) = 1 := by
          field_simp [hγ1.ne']
          ring
        rw [hexp, Real.rpow_one]
      rw [hpow]
      field_simp [h1γ.ne]
      ring
    have hle : (hamiltonianCV r σ lam γ x 0 0 c₀ 0 : EReal) ≤ S :=
      le_iSup₂_of_le ⟨c₀, hc₀_pos⟩ (0 : ℝ) le_rfl
    rw [hc₀_eval, ← hS_eq, EReal.coe_le_coe_iff] at hle
    change y / 2 ≤ y at hle
    linarith

end Hamiltonian

/-! ### Power-law value function derivatives and classical HJB predicate -/

section PowerCalculus

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Real-valued power ansatz `v(x) = a x^{1 - γ} / (1 - γ)` on `(0, ∞)`. -/
def powerValueReal (γ a x : ℝ) : ℝ :=
  a * x ^ (1 - γ) / (1 - γ)

/-- Definitional unfolding of `powerValueReal`. -/
theorem powerValueReal_def (γ a x : ℝ) :
    powerValueReal γ a x = a * x ^ (1 - γ) / (1 - γ) :=
  rfl

/-- Real-valued value function `V_real(x) = a x^{1 - γ} / (1 - γ)` with
`a = valueConstant ℱ W P p` (`\eqref{equa}`). -/
def valueReal (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (p : MertonParams) (x : ℝ) : ℝ :=
  powerValueReal p.γ (valueConstant ℱ W P p) x

/-- Definitional unfolding of `valueReal`. -/
theorem valueReal_def (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (p : MertonParams) (x : ℝ) :
    valueReal ℱ W P p x = powerValueReal p.γ (valueConstant ℱ W P p) x :=
  rfl

/-- Relation between `valueFunction` (valued in `EReal`) and `valueReal` on `(0, ∞)`. -/
theorem valueFunction_eq_coe_valueReal {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hWp : IsStronglyPredictable ℱ W) (p : MertonParams) {x : ℝ} (hx : 0 < x) :
    valueFunction ℱ W P p.r p.σ p.lam p.ρ p.γ x = (valueReal ℱ W P p x : EReal) :=
  valueFunction_eq_power hW hcW hWp p hx

/-- `valueReal` is strictly negative for `x > 0`. -/
theorem valueReal_neg {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hWp : IsStronglyPredictable ℱ W) (p : MertonParams) {x : ℝ} (hx : 0 < x) :
    valueReal ℱ W P p x < 0 := by
  have ha := valueConstant_pos hW hcW hWp p
  have h1γ : 1 - p.γ < 0 := by linarith [p.hγ]
  rw [valueReal_def, powerValueReal_def]
  exact div_neg_of_pos_of_neg (mul_pos ha (Real.rpow_pos_of_pos hx _)) h1γ

/-- First derivative of `powerValueReal γ a` at `x > 0` is `a x^{-γ}`. -/
theorem hasDerivAt_powerValueReal {γ a x : ℝ} (hγ : 1 < γ) (hx : 0 < x) :
    HasDerivAt (powerValueReal γ a) (a * x ^ (-γ)) x := by
  have h1γ : 1 - γ ≠ 0 := by linarith
  have hpow : HasDerivAt (fun y : ℝ ↦ y ^ (1 - γ)) ((1 - γ) * x ^ (1 - γ - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  refine ((hpow.const_mul a).div_const (1 - γ)).congr_deriv ?_
  have hexp : 1 - γ - 1 = -γ := by ring
  rw [hexp]
  field_simp [h1γ]

/-- `deriv (powerValueReal γ a) x = a x^{-γ}` for `x > 0`. -/
theorem deriv_powerValueReal {γ a x : ℝ} (hγ : 1 < γ) (hx : 0 < x) :
    deriv (powerValueReal γ a) x = a * x ^ (-γ) :=
  (hasDerivAt_powerValueReal hγ hx).deriv

/-- Second derivative of `powerValueReal γ a` at `x > 0` is `-a γ x^{-γ - 1}`. -/
theorem hasDerivAt_deriv_powerValueReal {γ a x : ℝ} (hγ : 1 < γ) (hx : 0 < x) :
    HasDerivAt (deriv (powerValueReal γ a)) (-(a * γ * x ^ (-γ - 1))) x := by
  have hpow : HasDerivAt (fun y : ℝ ↦ a * y ^ (-γ)) (a * (-γ * x ^ (-γ - 1))) x :=
    (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul a
  have heq : EqOn (deriv (powerValueReal γ a)) (fun y : ℝ ↦ a * y ^ (-γ)) (Ioi 0) :=
    fun y hy ↦ deriv_powerValueReal hγ hy
  refine (hpow.congr_of_eventuallyEq (heq.eventuallyEq_of_mem (Ioi_mem_nhds hx))).congr_deriv ?_
  ring

/-- `deriv (deriv (powerValueReal γ a)) x = -a γ x^{-γ - 1}` for `x > 0`. -/
theorem deriv_deriv_powerValueReal {γ a x : ℝ} (hγ : 1 < γ) (hx : 0 < x) :
    deriv (deriv (powerValueReal γ a)) x = -(a * γ * x ^ (-γ - 1)) :=
  (hasDerivAt_deriv_powerValueReal hγ hx).deriv

/-- `powerValueReal γ a` is `C²` on `(0, ∞)`. -/
theorem contDiffOn_powerValueReal {γ a : ℝ} (hγ : 1 < γ) :
    ContDiffOn ℝ 2 (powerValueReal γ a) (Ioi 0) := by
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun x hx ↦ (hasDerivAt_powerValueReal hγ hx).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  rw [show ((1 : ℕ) : WithTop ℕ∞) = (0 : ℕ) + 1 by rfl,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun x hx ↦
      (hasDerivAt_deriv_powerValueReal hγ hx).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  rw [Nat.cast_zero, contDiffOn_zero]
  have heq : EqOn (deriv (deriv (powerValueReal γ a)))
      (fun x : ℝ ↦ -(a * γ * x ^ (-γ - 1))) (Ioi 0) :=
    fun x hx ↦ deriv_deriv_powerValueReal hγ hx
  refine ContinuousOn.congr (fun x hx ↦ ?_) heq
  exact (((continuousAt_const (y := a * γ)).mul
    (Real.continuousAt_rpow_const x (-γ - 1) (Or.inl (ne_of_gt hx)))).neg).continuousWithinAt

/-- Evaluation of `hamiltonianMax` on `powerValueReal γ a` for `x > 0`, `γ > 1`, `a > 0`. -/
theorem hamiltonianMax_powerValueReal (r lam : ℝ) {γ a x : ℝ}
    (hγ : 1 < γ) (ha : 0 < a) (hx : 0 < x) :
    hamiltonianMax r lam γ x (deriv (powerValueReal γ a) x)
        (deriv (deriv (powerValueReal γ a)) x) =
      (r * a + lam ^ 2 * a / (2 * γ) + γ / (1 - γ) * a ^ ((γ - 1) / γ)) * x ^ (1 - γ) := by
  have hγ0 : γ ≠ 0 := by linarith
  have h1γ : 1 - γ ≠ 0 := by linarith
  rw [hamiltonianMax_def, deriv_powerValueReal hγ hx, deriv_deriv_powerValueReal hγ hx]
  have h1 : x * (a * x ^ (-γ)) = a * x ^ (1 - γ) := by
    conv_lhs => lhs; rw [← Real.rpow_one x]
    rw [mul_left_comm, ← Real.rpow_add hx]
    congr 2
  have h2 : (a * x ^ (-γ)) ^ 2 / -(a * γ * x ^ (-γ - 1)) = -(a / γ * x ^ (1 - γ)) := by
    have hpow : (x ^ (-γ)) ^ 2 / x ^ (-γ - 1) = x ^ (1 - γ) := by
      rw [← Real.rpow_natCast (x ^ (-γ)) 2, ← Real.rpow_mul hx.le,
        ← Real.rpow_sub hx]
      congr 1; ring
    calc (a * x ^ (-γ)) ^ 2 / -(a * γ * x ^ (-γ - 1))
        = -(a ^ 2 / (a * γ)) * ((x ^ (-γ)) ^ 2 / x ^ (-γ - 1)) := by ring
      _ = -(a / γ * x ^ (1 - γ)) := by
          rw [hpow]
          field_simp [ha.ne', hγ0]
  have h3 : (a * x ^ (-γ)) ^ ((γ - 1) / γ) = a ^ ((γ - 1) / γ) * x ^ (1 - γ) := by
    rw [Real.mul_rpow ha.le (Real.rpow_pos_of_pos hx _).le, ← Real.rpow_mul hx.le]
    congr 2
    field_simp [hγ0]
    ring
  calc r * x * (a * x ^ (-γ)) -
        lam ^ 2 / 2 * ((a * x ^ (-γ)) ^ 2 / -(a * γ * x ^ (-γ - 1))) +
        γ / (1 - γ) * (a * x ^ (-γ)) ^ ((γ - 1) / γ)
      = r * (x * (a * x ^ (-γ))) -
          lam ^ 2 / 2 * ((a * x ^ (-γ)) ^ 2 / -(a * γ * x ^ (-γ - 1))) +
          γ / (1 - γ) * (a * x ^ (-γ)) ^ ((γ - 1) / γ) := by ring
    _ = r * (a * x ^ (1 - γ)) - lam ^ 2 / 2 * (-(a / γ * x ^ (1 - γ))) +
          γ / (1 - γ) * (a ^ ((γ - 1) / γ) * x ^ (1 - γ)) := by
        rw [h1, h2, h3]
    _ = (r * a + lam ^ 2 * a / (2 * γ) + γ / (1 - γ) * a ^ ((γ - 1) / γ)) * x ^ (1 - γ) := by
        field_simp [hγ0, h1γ]
        ring

/-- Classical solution predicate for `\eqref{HJBMerton3}` on `(0, ∞)`: `v` is `C²` on `(0, ∞)` and
`ρ v(x) = ℋ_max^{sup}(x, v'(x), v''(x))` for every `x > 0`. -/
def SolvesHJBMerton3 (r σ lam ρ γ : ℝ) (v : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 v (Ioi 0) ∧
    ∀ x : ℝ, 0 < x →
      ((ρ * v x : ℝ) : EReal) =
        hamiltonianMaxSup r σ lam γ x (deriv v x) (deriv (deriv v) x)

/-- Classical solution predicate for the stationary HJB equation `\eqref{HJB3}` on `(0, ∞)`:
`v` is `C²` on `(0, ∞)` with `v'(x) > 0`, `v''(x) < 0`, and
`ρ v(x) = ℋ_max(x, v'(x), v''(x))` for every `x > 0`. -/
def SolvesHJBClassical (r lam ρ γ : ℝ) (v : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 v (Ioi 0) ∧
    ∀ x : ℝ, 0 < x →
      0 < deriv v x ∧ deriv (deriv v) x < 0 ∧
        ρ * v x = hamiltonianMax r lam γ x (deriv v x) (deriv (deriv v) x)

/-- Classical HJB supersolution predicate on `(0, ∞)`:
`v` is `C²` on `(0, ∞)` with `v'(x) > 0`, `v''(x) < 0`, and
`ℋ_max(x, v'(x), v''(x)) ≤ ρ v(x)` for every `x > 0`. -/
def IsHJBSupersolution (r lam ρ γ : ℝ) (v : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 v (Ioi 0) ∧
    ∀ x : ℝ, 0 < x →
      0 < deriv v x ∧ deriv (deriv v) x < 0 ∧
        hamiltonianMax r lam γ x (deriv v x) (deriv (deriv v) x) ≤ ρ * v x

/-- Classical HJB subsolution predicate on `(0, ∞)`:
`v` is `C²` on `(0, ∞)` with `v'(x) > 0`, `v''(x) < 0`, and
`ρ v(x) ≤ ℋ_max(x, v'(x), v''(x))` for every `x > 0`. -/
def IsHJBSubsolution (r lam ρ γ : ℝ) (v : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 v (Ioi 0) ∧
    ∀ x : ℝ, 0 < x →
      0 < deriv v x ∧ deriv (deriv v) x < 0 ∧
        ρ * v x ≤ hamiltonianMax r lam γ x (deriv v x) (deriv (deriv v) x)

/-- A function is a classical HJB solution if and only if it is both a supersolution and a
subsolution. -/
theorem solvesHJBClassical_iff (r lam ρ γ : ℝ) (v : ℝ → ℝ) :
    SolvesHJBClassical r lam ρ γ v ↔
      IsHJBSupersolution r lam ρ γ v ∧ IsHJBSubsolution r lam ρ γ v := by
  constructor
  · intro ⟨hc2, h⟩
    refine ⟨⟨hc2, fun x hx ↦ ?_⟩, ⟨hc2, fun x hx ↦ ?_⟩⟩
    · rcases h x hx with ⟨hp, hP, heq⟩; exact ⟨hp, hP, heq.ge⟩
    · rcases h x hx with ⟨hp, hP, heq⟩; exact ⟨hp, hP, heq.le⟩
  · intro ⟨⟨hc2, hsup⟩, ⟨_, hsub⟩⟩
    refine ⟨hc2, fun x hx ↦ ?_⟩
    rcases hsup x hx with ⟨hp, hP, h1⟩
    rcases hsub x hx with ⟨_, _, h2⟩
    exact ⟨hp, hP, le_antisymm h2 h1⟩

/-- Every classical solution of `\eqref{HJB3}` (`SolvesHJBClassical`) is a classical solution of
`\eqref{HJBMerton3}` (`SolvesHJBMerton3`) whenever `σ > 0` and `γ > 1`. -/
theorem solvesHJBMerton3_of_solvesHJBClassical {r σ lam ρ γ : ℝ} (hσ : 0 < σ) (hγ : 1 < γ)
    {v : ℝ → ℝ} (hv : SolvesHJBClassical r lam ρ γ v) :
    SolvesHJBMerton3 r σ lam ρ γ v := by
  refine ⟨hv.1, fun x hx ↦ ?_⟩
  rcases hv.2 x hx with ⟨hp, hP, heq⟩
  rw [heq, hamiltonianMaxSup_eq_coe_hamiltonianMax hσ hγ hp hP]

/-! ### Closed-form value constant (Proposition 3.4) and non-uniqueness (Remark 3.5) -/

/-- Closed-form value constant
`a = ((ρ - (1 - γ) (r + λ^2 / (2 γ))) / γ)^{-γ}`
in Proposition 3.4 (`\label{expression a}`, `\eqref{Equa}`). -/
def optimalValueConstant (p : MertonParams) : ℝ :=
  ((p.ρ - (1 - p.γ) * (p.r + p.lam ^ 2 / (2 * p.γ))) / p.γ) ^ (-p.γ)

/-- Definitional unfolding of `optimalValueConstant`. -/
theorem optimalValueConstant_def (p : MertonParams) :
    optimalValueConstant p =
      ((p.ρ - (1 - p.γ) * (p.r + p.lam ^ 2 / (2 * p.γ))) / p.γ) ^ (-p.γ) :=
  rfl

/-- Strict positivity `optimalValueConstant p > 0`. -/
theorem optimalValueConstant_pos (p : MertonParams) : 0 < optimalValueConstant p := by
  have hγ0 : 0 < p.γ := by linarith [p.hγ]
  have hnum : 0 < p.ρ - (1 - p.γ) * (p.r + p.lam ^ 2 / (2 * p.γ)) := by
    have hst : (1 - p.γ) * (p.r + p.lam ^ 2 / (2 * p.γ)) < p.ρ := p.hstanding
    linarith
  rw [optimalValueConstant_def]
  exact Real.rpow_pos_of_pos (div_pos hnum hγ0) _

/-- Optimal consumption-to-wealth ratio `c₀ = a^{-1 / γ}` in Subsection 3.4 (`\label{sub:ver}`). -/
def optimalConsumptionProp (p : MertonParams) : ℝ :=
  optimalValueConstant p ^ (-(1 / p.γ))

/-- Definitional unfolding of `optimalConsumptionProp`. -/
theorem optimalConsumptionProp_def (p : MertonParams) :
    optimalConsumptionProp p = optimalValueConstant p ^ (-(1 / p.γ)) := by
  dsimp only [optimalConsumptionProp]

/-- Closed-form expression `a^{-1 / γ} = (ρ - (1 - γ)(r + λ^2 / (2γ))) / γ` (`\eqref{Equa}`). -/
theorem optimalConsumptionProp_eq (p : MertonParams) :
    optimalConsumptionProp p =
      (p.ρ - (1 - p.γ) * (p.r + p.lam ^ 2 / (2 * p.γ))) / p.γ := by
  have hγ0 : 0 < p.γ := by linarith [p.hγ]
  have hnum : 0 < p.ρ - (1 - p.γ) * (p.r + p.lam ^ 2 / (2 * p.γ)) := by
    have hst : (1 - p.γ) * (p.r + p.lam ^ 2 / (2 * p.γ)) < p.ρ := p.hstanding
    linarith
  rw [optimalConsumptionProp_def, optimalValueConstant_def,
    ← Real.rpow_mul (div_pos hnum hγ0).le]
  have hexp : -p.γ * -(1 / p.γ) = 1 := by field_simp [hγ0.ne']
  rw [hexp, Real.rpow_one]

/-- Strict positivity `optimalConsumptionProp p > 0`. -/
theorem optimalConsumptionProp_pos (p : MertonParams) : 0 < optimalConsumptionProp p := by
  rw [optimalConsumptionProp_def]
  exact Real.rpow_pos_of_pos (optimalValueConstant_pos p) _

/-- Optimal risky-asset allocation-to-wealth ratio `π₀ = λ / (σ γ)` in Subsection 3.4. -/
def optimalPortfolioProp (p : MertonParams) : ℝ :=
  p.lam / (p.σ * p.γ)

/-- Definitional unfolding of `optimalPortfolioProp`. -/
theorem optimalPortfolioProp_def (p : MertonParams) :
    optimalPortfolioProp p = p.lam / (p.σ * p.γ) := by
  dsimp only [optimalPortfolioProp]

/-- **Proposition 3.4 (`\label{expression a}`, `\eqref{Equa}`)**: any positive constant `a > 0`
for which `powerValueReal p.γ a` solves `\eqref{HJB3}` classically equals
`optimalValueConstant p`. -/
theorem powerValueReal_solvesHJB_imp_const_eq (p : MertonParams) {a : ℝ} (ha : 0 < a)
    (hsol : SolvesHJBClassical p.r p.lam p.ρ p.γ (powerValueReal p.γ a)) :
    a = optimalValueConstant p := by
  have hγ0 : 0 < p.γ := by linarith [p.hγ]
  have h1γ : 1 - p.γ ≠ 0 := by linarith [p.hγ]
  have h1 := (hsol.2 1 zero_lt_one).2.2
  rw [powerValueReal_def, Real.one_rpow, mul_one,
    hamiltonianMax_powerValueReal p.r p.lam p.hγ ha zero_lt_one,
    Real.one_rpow, mul_one] at h1
  have h2 : p.ρ / (1 - p.γ) =
      p.r + p.lam ^ 2 / (2 * p.γ) + p.γ / (1 - p.γ) * a ^ (-(1 / p.γ)) := by
    have hdiv := congrArg (· / a) h1
    have ha_pow : a ^ ((p.γ - 1) / p.γ) / a = a ^ (-(1 / p.γ)) := by
      conv_lhs => rhs; rw [← Real.rpow_one a]
      rw [← Real.rpow_sub ha]
      congr 1
      field_simp [hγ0.ne']
      ring
    have hterm : p.γ / (1 - p.γ) * a ^ ((p.γ - 1) / p.γ) / a =
        p.γ / (1 - p.γ) * a ^ (-(1 / p.γ)) := by
      rw [mul_div_assoc, ha_pow]
    calc p.ρ / (1 - p.γ) = p.ρ * (a / (1 - p.γ)) / a := by field_simp [ha.ne', h1γ]
      _ = (p.r * a + p.lam ^ 2 * a / (2 * p.γ) +
            p.γ / (1 - p.γ) * a ^ ((p.γ - 1) / p.γ)) / a := hdiv
      _ = p.r + p.lam ^ 2 / (2 * p.γ) + p.γ / (1 - p.γ) * a ^ (-(1 / p.γ)) := by
          rw [add_div, add_div, hterm]
          field_simp [ha.ne', hγ0.ne', h1γ]
  have h3 : a ^ (-(1 / p.γ)) =
      (p.ρ - (1 - p.γ) * (p.r + p.lam ^ 2 / (2 * p.γ))) / p.γ := by
    have hmul := congrArg (· * ((1 - p.γ) / p.γ)) h2
    have h4 : a ^ (-(1 / p.γ)) =
        (p.ρ / (1 - p.γ) - (p.r + p.lam ^ 2 / (2 * p.γ))) * ((1 - p.γ) / p.γ) := by
      field_simp [hγ0.ne', h1γ] at hmul ⊢
      linarith
    rw [h4]
    field_simp [hγ0.ne', h1γ]
  calc a = (a ^ (-(1 / p.γ))) ^ (-p.γ) := by
        rw [← Real.rpow_mul ha.le]
        have hexp : -(1 / p.γ) * (-p.γ) = 1 := by field_simp [hγ0.ne']
        rw [hexp, Real.rpow_one]
    _ = optimalValueConstant p := by
        rw [h3, optimalValueConstant_def]

/-- **Remark 3.5 (`\label{rm:uniq}`)**: without boundary conditions, the HJB equation
`\eqref{HJBMerton3}` (`SolvesHJBMerton3`) admits the trivial solution `v ≡ 0`, whereas
`valueReal x < 0` (in particular `valueReal x ≠ 0`) everywhere on `(0, ∞)` (by Proposition 3.2,
non-triviality). -/
theorem hjb_nonuniqueness_zero_solution {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hWp : IsStronglyPredictable ℱ W) (p : MertonParams) :
    SolvesHJBMerton3 p.r p.σ p.lam p.ρ p.γ (0 : ℝ → ℝ) ∧
      (∀ x : ℝ, 0 < x → valueReal ℱ W P p x ≠ 0) := by
  refine ⟨⟨contDiffOn_const, fun x _ ↦ ?_⟩, fun x hx ↦ (valueReal_neg hW hcW hWp p hx).ne⟩
  have hd1 : deriv (0 : ℝ → ℝ) x = 0 := by simp
  have hd2 : deriv (deriv (0 : ℝ → ℝ)) x = 0 := by
    change deriv (fun y : ℝ ↦ deriv (fun _ : ℝ ↦ (0 : ℝ)) y) x = 0
    simp
  rw [hd1, hd2, Pi.zero_apply, mul_zero, EReal.coe_zero,
    hamiltonianMaxSup_zero_zero p.r p.σ p.lam p.hγ x]

/-- Non-zero constant functions do not solve `\eqref{HJBMerton3}` when `ρ ≠ 0`. -/
theorem not_solvesHJBMerton3_const (r σ lam : ℝ) {ρ γ C : ℝ} (hγ : 1 < γ) (hρ : ρ ≠ 0)
    (hC : C ≠ 0) :
    ¬ SolvesHJBMerton3 r σ lam ρ γ (fun _ ↦ C) := by
  intro hsol
  have h1 := hsol.2 1 zero_lt_one
  have hd1 : deriv (fun _ : ℝ ↦ C) 1 = 0 := by simp
  have hd2 : deriv (deriv (fun _ : ℝ ↦ C)) 1 = 0 := by
    change deriv (fun y : ℝ ↦ deriv (fun _ : ℝ ↦ C) y) 1 = 0
    simp
  rw [hd1, hd2, hamiltonianMaxSup_zero_zero r σ lam hγ 1, ← EReal.coe_zero,
    EReal.coe_eq_coe_iff] at h1
  exact absurd h1 (mul_ne_zero hρ hC)

end PowerCalculus

/-- **Dynamic Programming Principle (`\eqref{DPP}`)**: for every initial wealth `x > 0`, finite
horizon bound `h > 0`, and family of bounded `𝔽`-stopping times `τ(c, π, X) ≤ h`, the value
function satisfies
$$V(x) = \sup_{(c, \pi) \in \mathcal{A}(x)} \mathbb{E}\!\left[
  \int_0^{\tau} e^{-\rho s} \frac{c_s^{1 - \gamma}}{1 - \gamma}\,ds + e^{-\rho \tau} V(X_\tau)
\right],$$
written in extended-real disutility (`ℝ≥0∞`) form (`valueDisutility`). -/
def DynamicProgrammingPrinciple {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (p : MertonParams) : Prop :=
  ∀ {x : ℝ}, 0 < x → ∀ {h : ℝ≥0}, 0 < h →
    ∀ (τ : (ℝ≥0 → Ω → ℝ) → (ℝ≥0 → Ω → ℝ) → (ℝ≥0 → Ω → ℝ) → Ω → WithTop ℝ≥0),
      (∀ c π X, IsLocL1Control ℱ P c → IsLocL2Control ℱ P π →
        IsWealthProcess ℱ W P p.r p.σ p.lam x c π X → (∀ᵐ ω ∂P, ∀ t, 0 ≤ X t ω) →
        IsStoppingTime ℱ (τ c π X) ∧ ∀ ω, τ c π X ω ≤ (h : WithTop ℝ≥0)) →
      valueDisutility ℱ W P p.r p.σ p.lam p.ρ p.γ x =
        ⨅ (c : ℝ≥0 → Ω → ℝ) (π : ℝ≥0 → Ω → ℝ) (X : ℝ≥0 → Ω → ℝ)
          (_ : IsLocL1Control ℱ P c) (_ : IsLocL2Control ℱ P π)
          (_ : IsWealthProcess ℱ W P p.r p.σ p.lam x c π X)
          (_ : ∀ᵐ ω ∂P, ∀ t, 0 ≤ X t ω),
          ∫⁻ ω,
            ((∫⁻ s in stoppingHorizonSet (τ c π X ω),
              ENNReal.ofReal (Real.exp (-p.ρ * (s : ℝ))) * crraNegDisutility p.γ (c s ω)
              ∂nnvolume) +
            ENNReal.ofReal (Real.exp (-p.ρ * ((τ c π X ω).untopA : ℝ))) *
              valueDisutility ℱ W P p.r p.σ p.lam p.ρ p.γ
                (stoppedValue X (τ c π X) ω)) ∂P

end Papers.arxiv_2508_02596
