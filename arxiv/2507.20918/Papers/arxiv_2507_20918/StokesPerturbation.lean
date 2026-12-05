module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sultan Aitzhan, Benjamin F. Akers, David M.
   Ambrose, "Coherent Structures in Flame Fronts", arXiv:2507.20918,
   https://arxiv.org/abs/2507.20918. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Bifurcation.BifurcationDirection
public import Papers.arxiv_2507_20918.SecondDerivative

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Small-Amplitude Stokes Expansion, Lyapunov–Schmidt Solvability, and Nonlinear Kernel Modes

Formalizes the small-amplitude Stokes / Lyapunov–Schmidt perturbation expansions and leading-order
periodic mode characterization in Section 4 (`\label{computationSection}`) of Sultan Aitzhan,
Benjamin F. Akers, and David M. Ambrose, *Coherent Structures in Flame Fronts*
(`Traveling_Flames-arxiv.tex`, `arXiv:2507.20918v1`):
1. **Second-order Stokes expansion (`\eqref{PertExp}`)**: trigonometric reduction
   (`stokes_rhs_trig_eq`), unique solution `(-(1 / 96) • sinMode 2, 1 / 4, 0)` in
   `sinCoeffOdd 1 θ₂ = 0` with classical profile `-(1 / 96) sin(2 σ)`
   (`stokes_second_order_linear_iff`, `existsUnique_stokes_second_order_linear`,
   `evalReal_stokes_second_order_profile`), and rigorous Crandall–Rabinowitz second-order Taylor
   jet along the smooth bifurcating branch of `linModelMap` at `α₀ = 5` (`α'(0) = 0`,
   `crandallRabinowitzCorrector = (-(1 / 48) • sinMode 2, 1 / 2)`, and quadratic Taylor
   coefficient `(-(1 / 96) • sinMode 2, 1 / 4)`).
2. **Order-$O(\epsilon^n)$ Lyapunov–Schmidt solvability (`\eqref{OnCorrection}`)**: unique
   solvability for every `Gₙ : L2Even` and `k₀ ≥ 1` (`α₀ = 4 k₀² + 1`) with
   `βₙ = -cosCoeffEven 0 Gₙ` and `α_{n-1} = cosCoeffEven k₀ Gₙ / k₀`
   (`existsUnique_onCorrection_linear`, `existsUnique_onCorrection_linear_five`).
3. **Nonlinear-velocity leading-order $H^3_{\mathrm{odd}}$ kernel**: nonzero $2\pi$-periodic odd
   solutions exist iff `α₀ = flameAlpha0 k₀` for some `k₀ ≥ 1`
   (`exists_ne_zero_h3Odd_nonlinLeading_iff`, `nonlinLeading_eq_zero_iff_mem_span_sinMode`).

All declarations reside in `namespace Papers.arxiv_2507_20918` and rely only on standard Lean
axioms.

## Main declarations

- **Order-$O(\epsilon^n)$ Lyapunov–Schmidt solvability**: `existsUnique_onCorrection_linear`,
  `existsUnique_onCorrection_linear_five`.
- **Direct $O(\epsilon^2)$ Stokes problem & Crandall–Rabinowitz jet**: `stokes_rhs_trig_eq`,
  `stokes_second_order_linear_iff`, `existsUnique_stokes_second_order_linear`,
  `evalReal_stokes_second_order_profile`, `isCrandallRabinowitzAt_linShiftedOp_five`,
  `ker_cosCoeffEven_one_eq_range_spatialFDeriv_linShiftedOp_five`,
  `fderiv_fderiv_linShiftedOp_five_mem_range`, `deriv_crandallRabinowitzParam_linShiftedOp_five`,
  `crandallRabinowitzCorrector_linShiftedOp_five`,
  `iteratedDeriv_two_crandallRabinowitzState_linShiftedOp_five`, `linStokesBranchParam`,
  `linStokesBranchState`, `linStokesBranchSpeed`, `exists_linStokesBranch_solves`,
  `stokes_taylor_jet_linStokesBranch`.
- **Nonlinear leading-order $H^3_{\mathrm{odd}}$ dispersion**:
  `exists_ne_zero_h3Odd_nonlinLeading_iff`, `nonlinLeading_eq_zero_iff_mem_span_sinMode`.

## Source correspondence

- `Traveling_Flames-arxiv.tex` (`arXiv:2507.20918v1`):
  - Section 4, Linear Velocity Model (`\eqref{StandingLinModel}`, `\eqref{PertExp}`,
    `\eqref{OnCorrection}`, lines 503–538).
  - Section 4, Nonlinear Velocity Model (`\eqref{StandingNonLinModel}`, lines 597–609).
-/

public section

noncomputable section

open Bifurcation Filter Set Topology
open scoped ContDiff Real

namespace Papers.arxiv_2507_20918

/-! ### 1. Order-$O(\epsilon^n)$ Lyapunov–Schmidt Solvability (`\eqref{OnCorrection}`) -/

section OnCorrection

/-- Order-$O(\epsilon^n)$ Lyapunov–Schmidt solvability for the linear-velocity flame operator at
integer wavenumber `k₀ ≥ 1` (`α₀ = 4 k₀² + 1`, `θ₁ = sinMode k₀`): for every even forcing
`Gₙ : L2Even`, there exists a unique triple `(θₙ, βₙ, αₙ_prev) : H3Odd × ℝ × ℝ` with
`sinCoeffOdd k₀ θₙ = 0` solving
`(α₀ - 1) • derivH3OddToL2 θₙ + (4 : ℝ) • deriv3H3Odd θₙ =
  constL2Even βₙ - αₙ_prev • derivH3OddToL2 (sinMode k₀) + Gₙ`;
moreover every solution satisfies `βₙ = -cosCoeffEven 0 Gₙ` (zero mean of the right-hand side) and
`αₙ_prev = cosCoeffEven k₀ Gₙ / k₀` (orthogonality of the right-hand side to `cos(k₀ σ)`). -/
theorem existsUnique_onCorrection_linear {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (Gₙ : L2Even) :
    let α₀ : ℝ := 4 * (k₀ : ℝ) ^ 2 + 1
    (∃! p : H3Odd × ℝ × ℝ,
      sinCoeffOdd k₀ p.1 = 0 ∧
        (α₀ - 1) • derivH3OddToL2 p.1 + (4 : ℝ) • deriv3H3Odd p.1 =
          constL2Even p.2.1 - p.2.2 • derivH3OddToL2 (sinMode k₀) + Gₙ) ∧
    ∀ θₙ : H3Odd, ∀ βₙ αₙ_prev : ℝ,
      (α₀ - 1) • derivH3OddToL2 θₙ + (4 : ℝ) • deriv3H3Odd θₙ =
        constL2Even βₙ - αₙ_prev • derivH3OddToL2 (sinMode k₀) + Gₙ →
      βₙ = -cosCoeffEven 0 Gₙ ∧
        αₙ_prev = cosCoeffEven k₀ Gₙ / (k₀ : ℝ) ∧
        cosCoeffEven 0 (constL2Even βₙ - αₙ_prev • derivH3OddToL2 (sinMode k₀) + Gₙ) = 0 ∧
        cosCoeffEven k₀ (constL2Even βₙ - αₙ_prev • derivH3OddToL2 (sinMode k₀) + Gₙ) = 0 := by
  intro α₀
  have hroot : α₀ - 1 = 4 * (k₀ : ℝ) ^ 2 := by simp [α₀]
  have hc₃ : (4 : ℝ) ≠ 0 := by norm_num
  have hk0_ne : (k₀ : ℝ) ≠ 0 := by exact_mod_cast (by omega : k₀ ≠ 0)
  have hk0_nat_ne : k₀ ≠ 0 := by omega
  have hparams : ∀ θₙ : H3Odd, ∀ βₙ αₙ_prev : ℝ,
      (α₀ - 1) • derivH3OddToL2 θₙ + (4 : ℝ) • deriv3H3Odd θₙ =
        constL2Even βₙ - αₙ_prev • derivH3OddToL2 (sinMode k₀) + Gₙ →
      βₙ = -cosCoeffEven 0 Gₙ ∧
        αₙ_prev = cosCoeffEven k₀ Gₙ / (k₀ : ℝ) ∧
        cosCoeffEven 0 (constL2Even βₙ - αₙ_prev • derivH3OddToL2 (sinMode k₀) + Gₙ) = 0 ∧
        cosCoeffEven k₀ (constL2Even βₙ - αₙ_prev • derivH3OddToL2 (sinMode k₀) + Gₙ) = 0 := by
    intro θₙ βₙ αₙ_prev heq
    have hmean0 :
        cosCoeffEven 0 (constL2Even βₙ - αₙ_prev • derivH3OddToL2 (sinMode k₀) + Gₙ) = 0 := by
      rw [← heq, map_add, map_smul, map_smul, cosCoeffEven_derivH3OddToL2,
        cosCoeffEven_deriv3H3Odd]
      simp
    have horth :
        cosCoeffEven k₀ (constL2Even βₙ - αₙ_prev • derivH3OddToL2 (sinMode k₀) + Gₙ) = 0 := by
      rw [← heq, map_add, map_smul, map_smul, cosCoeffEven_derivH3OddToL2,
        cosCoeffEven_deriv3H3Odd, hroot]
      simp only [smul_eq_mul]; ring
    have hβ : βₙ = -cosCoeffEven 0 Gₙ := by
      have hm := hmean0
      rw [map_add, map_sub, map_smul, cosCoeffEven_constL2Even, cosCoeffEven_derivH3OddToL2] at hm
      simp only [↓reduceIte, Nat.cast_zero, zero_mul, smul_eq_mul, mul_zero, sub_zero] at hm
      linarith
    have hα : αₙ_prev = cosCoeffEven k₀ Gₙ / (k₀ : ℝ) := by
      have ho := horth
      rw [map_add, map_sub, map_smul, cosCoeffEven_constL2Even, derivH3OddToL2_sinMode,
        map_smul, cosCoeffEven_cosMode] at ho
      simp only [hk0_nat_ne, ↓reduceIte, smul_eq_mul, mul_one, zero_sub] at ho
      exact (eq_div_iff hk0_ne).mpr (by linarith)
    exact ⟨hβ, hα, hmean0, horth⟩
  refine ⟨?_, hparams⟩
  let α_sol : ℝ := cosCoeffEven k₀ Gₙ / (k₀ : ℝ)
  let R : L2Even := Gₙ - α_sol • derivH3OddToL2 (sinMode k₀)
  have hR_ker : cosCoeffEven k₀ R = 0 := by
    simp only [R, α_sol, map_sub, map_smul, derivH3OddToL2_sinMode, cosCoeffEven_cosMode,
      ↓reduceIte, smul_eq_mul, mul_one]
    rw [div_mul_cancel₀ _ hk0_ne, sub_self]
  have hR_ran : R ∈ (flameLinearOp (α₀ - 1) 4).range := by
    rw [range_flameLinearOp_eq_ker hk₀ hc₃ hroot]; exact hR_ker
  obtain ⟨⟨v, γ⟩, hvγ⟩ := hR_ran
  change flameLinearOp (α₀ - 1) 4 (v, γ) = R at hvγ
  let θ_sol : H3Odd := v - sinCoeffOdd k₀ v • sinMode k₀
  have hθ_compl : sinCoeffOdd k₀ θ_sol = 0 := by
    simp [θ_sol, map_sub, map_smul, sinCoeffOdd_sinMode k₀ hk₀]
  have hL_sol : flameLinearOp (α₀ - 1) 4 (θ_sol, γ) = R := by
    have hdiff : (v, γ) - (θ_sol, γ) = sinCoeffOdd k₀ v • (sinMode k₀, (0 : ℝ)) := by
      ext <;> simp [θ_sol]
    have hker_mem : (v, γ) - (θ_sol, γ) ∈ (flameLinearOp (α₀ - 1) 4).ker := by
      rw [ker_flameLinearOp_eq_span hk₀ hc₃ hroot, hdiff]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    have h0 : flameLinearOp (α₀ - 1) 4 ((v, γ) - (θ_sol, γ)) = 0 := hker_mem
    rw [map_sub, hvγ, sub_eq_zero] at h0
    exact h0.symm
  have heq_sol :
      (α₀ - 1) • derivH3OddToL2 θ_sol + (4 : ℝ) • deriv3H3Odd θ_sol =
        constL2Even γ - α_sol • derivH3OddToL2 (sinMode k₀) + Gₙ := by
    have h1 := congrArg (· + constL2Even γ) hL_sol
    simp only [flameLinearOp_apply, sub_add_cancel, R] at h1
    rw [h1]; abel
  refine ⟨(θ_sol, γ, α_sol), ⟨hθ_compl, heq_sol⟩, ?_⟩
  rintro ⟨θ', β', α'⟩ ⟨hθ'_compl, heq'⟩
  dsimp only at hθ'_compl heq'
  have hα' : α' = α_sol := (hparams θ' β' α' heq').2.1
  subst hα'
  have hL' : flameLinearOp (α₀ - 1) 4 (θ', β') = R := by
    rw [flameLinearOp_apply, heq']; simp only [R]; abel
  have hdiff_ker : (θ', β') - (θ_sol, γ) ∈ (flameLinearOp (α₀ - 1) 4).ker := by
    change flameLinearOp (α₀ - 1) 4 ((θ', β') - (θ_sol, γ)) = 0
    rw [map_sub, hL', hL_sol, sub_self]
  rw [ker_flameLinearOp_eq_span hk₀ hc₃ hroot] at hdiff_ker
  have hdiff_compl : (θ', β') - (θ_sol, γ) ∈ flameDomCompl k₀ := by
    rw [mem_flameDomCompl_iff]
    change sinCoeffOdd k₀ (θ' - θ_sol) = 0
    rw [map_sub, hθ'_compl, hθ_compl, sub_self]
  have hzero := Submodule.disjoint_def.mp (isCompl_span_sinMode_flameDomCompl hk₀).disjoint
    ((θ', β') - (θ_sol, γ)) hdiff_ker hdiff_compl
  obtain ⟨hθ_eq, hβ_eq⟩ := Prod.mk.inj (sub_eq_zero.mp hzero)
  exact Prod.ext hθ_eq (Prod.ext hβ_eq rfl)

/-- Specialization of `existsUnique_onCorrection_linear` to the fundamental mode `k₀ = 1`
(`α₀ = 5`, `θ₁ = sinMode 1`), with `βₙ = -cosCoeffEven 0 Gₙ` and `αₙ_prev = cosCoeffEven 1 Gₙ`. -/
theorem existsUnique_onCorrection_linear_five (Gₙ : L2Even) :
    (∃! p : H3Odd × ℝ × ℝ,
      sinCoeffOdd 1 p.1 = 0 ∧
        (4 : ℝ) • derivH3OddToL2 p.1 + (4 : ℝ) • deriv3H3Odd p.1 =
          constL2Even p.2.1 - p.2.2 • derivH3OddToL2 (sinMode 1) + Gₙ) ∧
    ∀ θₙ : H3Odd, ∀ βₙ αₙ_prev : ℝ,
      (4 : ℝ) • derivH3OddToL2 θₙ + (4 : ℝ) • deriv3H3Odd θₙ =
        constL2Even βₙ - αₙ_prev • derivH3OddToL2 (sinMode 1) + Gₙ →
      βₙ = -cosCoeffEven 0 Gₙ ∧
        αₙ_prev = cosCoeffEven 1 Gₙ ∧
        cosCoeffEven 0 (constL2Even βₙ - αₙ_prev • derivH3OddToL2 (sinMode 1) + Gₙ) = 0 ∧
        cosCoeffEven 1 (constL2Even βₙ - αₙ_prev • derivH3OddToL2 (sinMode 1) + Gₙ) = 0 := by
  have h := existsUnique_onCorrection_linear (k₀ := 1) le_rfl Gₙ
  dsimp only at h
  have h4 : (4 * ((1 : ℕ) : ℝ) ^ 2 + 1 - 1 : ℝ) = 4 := by norm_num
  have h1 : ((1 : ℕ) : ℝ) = 1 := Nat.cast_one
  rw [h4, h1] at h
  simpa only [div_one] using h

end OnCorrection

/-! ### 2. Small-Amplitude $O(\epsilon^2)$ Stokes Expansion & Crandall–Rabinowitz Jet -/

section SecondOrderStokes

/-- Pointwise trigonometric double-angle identity for the $O(\epsilon^2)$ Stokes right-hand side:
`β₂ - (1 / 2) sin²(σ) - α₁ cos(σ) = β₂ - 1 / 4 + (1 / 4) cos(2 σ) - α₁ cos(σ)`. -/
theorem stokes_rhs_trig_eq (β₂ α₁ σ : ℝ) :
    β₂ - (1 / 2) * Real.sin σ ^ 2 - α₁ * Real.cos σ =
      β₂ - 1 / 4 + (1 / 4) * Real.cos (2 * σ) - α₁ * Real.cos σ := by
  rw [Real.cos_two_mul, Real.sin_sq]; ring

/-- Complete characterization of the second-order Stokes perturbation equation for the
linear-velocity model at `k₀ = 1` (`α₀ = 5`, `θ₁ = sinMode 1`) in `sinCoeffOdd 1 θ₂ = 0`:
`(θ₂, β₂, α₁) = (-(1 / 96) • sinMode 2, 1 / 4, 0)`. -/
theorem stokes_second_order_linear_iff {θ₂ : H3Odd} {β₂ α₁ : ℝ} :
    (sinCoeffOdd 1 θ₂ = 0 ∧
      (4 : ℝ) • derivH3OddToL2 θ₂ + (4 : ℝ) • deriv3H3Odd θ₂ =
        constL2Even (β₂ - 1 / 4) + (1 / 4 : ℝ) • cosMode 2 -
          α₁ • derivH3OddToL2 (sinMode 1)) ↔
      (θ₂, β₂, α₁) = (-(1 / 96 : ℝ) • sinMode 2, 1 / 4, 0) := by
  let G₂ : L2Even := constL2Even (-1 / 4) + (1 / 4 : ℝ) • cosMode 2
  have hrhs : ∀ β α : ℝ,
      constL2Even (β - 1 / 4) + (1 / 4 : ℝ) • cosMode 2 - α • derivH3OddToL2 (sinMode 1) =
        constL2Even β - α • derivH3OddToL2 (sinMode 1) + G₂ := fun β α ↦ by
    have hc : constL2Even (β - 1 / 4) = constL2Even β + constL2Even (-1 / 4) := by
      rw [← map_add]; congr 1; ring
    rw [hc]; simp only [G₂]; abel
  have hsol : sinCoeffOdd 1 (-(1 / 96 : ℝ) • sinMode 2) = 0 ∧
      (4 : ℝ) • derivH3OddToL2 (-(1 / 96 : ℝ) • sinMode 2) +
        (4 : ℝ) • deriv3H3Odd (-(1 / 96 : ℝ) • sinMode 2) =
        constL2Even ((1 / 4 : ℝ) - 1 / 4) + (1 / 4 : ℝ) • cosMode 2 -
          (0 : ℝ) • derivH3OddToL2 (sinMode 1) := by
    refine ⟨?_, ?_⟩
    · rw [map_smul, sinCoeffOdd_sinMode 1 (by norm_num : 1 ≤ 2)]; norm_num
    · rw [map_smul, derivH3OddToL2_sinMode, map_smul, deriv3H3Odd_sinMode]
      simp only [Nat.cast_ofNat, smul_smul, sub_self, map_zero, zero_add, zero_smul, sub_zero,
        ← add_smul]
      congr 1; norm_num
  constructor
  · intro h
    obtain ⟨p₀, _, huniq⟩ := (existsUnique_onCorrection_linear_five G₂).1
    have h1 : (θ₂, β₂, α₁) = p₀ := huniq (θ₂, β₂, α₁) ⟨h.1, by rw [← hrhs]; exact h.2⟩
    have h2 : (-(1 / 96 : ℝ) • sinMode 2, (1 / 4 : ℝ), (0 : ℝ)) = p₀ :=
      huniq (-(1 / 96 : ℝ) • sinMode 2, 1 / 4, 0) ⟨hsol.1, by rw [← hrhs]; exact hsol.2⟩
    exact h1.trans h2.symm
  · intro h
    obtain ⟨h1, h23⟩ := Prod.mk.inj h
    obtain ⟨h2, h3⟩ := Prod.mk.inj h23
    subst h1 h2 h3; exact hsol

/-- Unique solvability of the second-order Stokes equation for the linear-velocity model at
`k₀ = 1` (`α₀ = 5`, `θ₁ = sinMode 1`) in `sinCoeffOdd 1 θ₂ = 0`. -/
theorem existsUnique_stokes_second_order_linear :
    ∃! p : H3Odd × ℝ × ℝ,
      sinCoeffOdd 1 p.1 = 0 ∧
        (4 : ℝ) • derivH3OddToL2 p.1 + (4 : ℝ) • deriv3H3Odd p.1 =
          constL2Even (p.2.1 - 1 / 4) + (1 / 4 : ℝ) • cosMode 2 -
            p.2.2 • derivH3OddToL2 (sinMode 1) :=
  ⟨(-(1 / 96 : ℝ) • sinMode 2, 1 / 4, 0), stokes_second_order_linear_iff.mpr rfl,
    fun ⟨_, _, _⟩ h ↦ stokes_second_order_linear_iff.mp h⟩

/-- Classical pointwise evaluation of the second-order Stokes tangent-angle profile
`-(1 / 96) • sinMode 2` on `ℝ`. -/
theorem evalReal_stokes_second_order_profile (σ : ℝ) :
    evalReal (-(1 / 96 : ℝ) • sinMode 2) σ = -(1 / 96) * Real.sin (2 * σ) := by
  simp only [map_smul, ContinuousMap.smul_apply, evalReal_sinMode, Nat.cast_ofNat, smul_eq_mul,
    neg_mul]

/-- At wavenumber `k₀ = 1`, `linShiftedOp` satisfies `IsCrandallRabinowitzAt` at `α₀ = 5` along
`(sinMode 1, 0)`. -/
theorem isCrandallRabinowitzAt_linShiftedOp_five :
    IsCrandallRabinowitzAt linShiftedOp 5 (sinMode 1, 0) := by
  have h := isCrandallRabinowitzAt_linShiftedOp (k₀ := 1) le_rfl
  have h5 : (4 * ((1 : ℕ) : ℝ) ^ 2 + 1 : ℝ) = 5 := by norm_num
  rwa [h5] at h

/-- At `α₀ = 5` (`k₀ = 1`), the range of `spatialFDeriv linShiftedOp 0 5` equals the kernel of
`cosCoeffEven 1`. -/
theorem ker_cosCoeffEven_one_eq_range_spatialFDeriv_linShiftedOp_five :
    LinearMap.ker (cosCoeffEven 1 : L2Even →ₗ[ℝ] ℝ) =
      (spatialFDeriv (𝕜 := ℝ) linShiftedOp 0 5).range := by
  rw [spatialFDeriv_linShiftedOp 5]
  exact (range_flameLinearOp_eq_ker (k₀ := 1) le_rfl (by norm_num) (by norm_num)).symm

/-- At `α₀ = 5` (`k₀ = 1`), the spatial quadratic form of `linShiftedOp` along `(sinMode 1, 0)`
lies in the range of `spatialFDeriv linShiftedOp 0 5`. -/
theorem fderiv_fderiv_linShiftedOp_five_mem_range :
    fderiv ℝ (fderiv ℝ linShiftedOp) (5, (0, 0)) (0, (sinMode 1, 0)) (0, (sinMode 1, 0)) ∈
      (spatialFDeriv (𝕜 := ℝ) linShiftedOp 0 5).range := by
  rw [← ker_cosCoeffEven_one_eq_range_spatialFDeriv_linShiftedOp_five]
  change cosCoeffEven 1
    (fderiv ℝ (fderiv ℝ linShiftedOp) (5, (0, 0)) (0, (sinMode 1, 0)) (0, (sinMode 1, 0))) = 0
  rw [fderiv_fderiv_linShiftedOp_zero_sinMode_one, map_sub, map_smul, cosCoeffEven_constL2Even,
    cosCoeffEven_cosMode]
  norm_num

/-- First-order bifurcation direction `α'(0) = 0` (`α₁ = 0`) for `linShiftedOp` at `α₀ = 5`
(`k₀ = 1`) over `flameDomCompl 1`. -/
theorem deriv_crandallRabinowitzParam_linShiftedOp_five {k : ℕ∞} (hk : 1 ≤ k) :
    _root_.deriv
      (Bifurcation.crandallRabinowitzParam (isOpen_univ.prod isOpen_flameOpenDomain)
        ⟨trivial, zero_zero_mem_flameOpenDomain⟩ hk
        (contDiffOn_linShiftedOp.of_le (WithTop.coe_le_coe.mpr le_top))
        isCrandallRabinowitzAt_linShiftedOp_five (isClosed_flameDomCompl 1)
        (isCompl_span_sinMode_flameDomCompl le_rfl)) 0 = 0 := by
  rw [Bifurcation.deriv_crandallRabinowitzParam_zero (isOpen_univ.prod isOpen_flameOpenDomain)
    ⟨trivial, zero_zero_mem_flameOpenDomain⟩ hk
    (contDiffOn_linShiftedOp.of_le (WithTop.coe_le_coe.mpr le_top))
    isCrandallRabinowitzAt_linShiftedOp_five (isClosed_flameDomCompl 1)
    (isCompl_span_sinMode_flameDomCompl le_rfl)
    ker_cosCoeffEven_one_eq_range_spatialFDeriv_linShiftedOp_five]
  have hnum : cosCoeffEven 1
      (fderiv ℝ (fderiv ℝ linShiftedOp) (5, 0) (0, (sinMode 1, 0)) (0, (sinMode 1, 0))) = 0 := by
    change fderiv ℝ (fderiv ℝ linShiftedOp) (5, (0, 0)) (0, (sinMode 1, 0))
      (0, (sinMode 1, 0)) ∈ LinearMap.ker (cosCoeffEven 1 : L2Even →ₗ[ℝ] ℝ)
    rw [ker_cosCoeffEven_one_eq_range_spatialFDeriv_linShiftedOp_five]
    exact fderiv_fderiv_linShiftedOp_five_mem_range
  rw [hnum, neg_zero, zero_div]

/-- Exact Crandall–Rabinowitz quadratic corrector `w₂ ∈ flameDomCompl 1` of `linShiftedOp` at
`α₀ = 5` (`k₀ = 1`): `w₂ = (-(1 / 48) • sinMode 2, 1 / 2)`. -/
theorem crandallRabinowitzCorrector_linShiftedOp_five :
    Bifurcation.crandallRabinowitzCorrector isCrandallRabinowitzAt_linShiftedOp_five
      (isClosed_flameDomCompl 1) (isCompl_span_sinMode_flameDomCompl le_rfl)
      fderiv_fderiv_linShiftedOp_five_mem_range =
    (-(1 / 48 : ℝ) • sinMode 2, (1 / 2 : ℝ)) := by
  refine (Bifurcation.crandallRabinowitzCorrector_unique isCrandallRabinowitzAt_linShiftedOp_five
    (isClosed_flameDomCompl 1) (isCompl_span_sinMode_flameDomCompl le_rfl)
    fderiv_fderiv_linShiftedOp_five_mem_range ?_ ?_).symm
  · rw [mem_flameDomCompl_iff]; dsimp only
    rw [map_smul, sinCoeffOdd_sinMode 1 (by norm_num : 1 ≤ 2)]; norm_num
  · rw [spatialFDeriv_linShiftedOp 5, flameLinearOp_apply,
      show (0 : H3Odd × ℝ) = (0, 0) from rfl, fderiv_fderiv_linShiftedOp_zero_sinMode_one,
      map_smul, derivH3OddToL2_sinMode, map_smul, deriv3H3Odd_sinMode]
    simp only [Nat.cast_ofNat, smul_smul, ← add_smul]
    have hc : ((5 - 1) * (-(1 / 48) * 2) + 4 * (-(1 / 48) * -2 ^ 3) : ℝ) = 1 / 2 := by norm_num
    rw [hc]; abel

/-- Exact second derivative `x''(0) = (-(1 / 48) • sinMode 2, 1 / 2)` of the Crandall–Rabinowitz
state curve of `linShiftedOp` at `α₀ = 5` (`k₀ = 1`) over `flameDomCompl 1`. -/
theorem iteratedDeriv_two_crandallRabinowitzState_linShiftedOp_five {k : ℕ∞} (hk : 2 ≤ k) :
    iteratedDeriv 2
      (Bifurcation.crandallRabinowitzState (isOpen_univ.prod isOpen_flameOpenDomain)
        ⟨trivial, zero_zero_mem_flameOpenDomain⟩ (one_le_two.trans hk)
        (contDiffOn_linShiftedOp.of_le (WithTop.coe_le_coe.mpr le_top))
        isCrandallRabinowitzAt_linShiftedOp_five (isClosed_flameDomCompl 1)
        (isCompl_span_sinMode_flameDomCompl le_rfl)) 0 =
    (-(1 / 48 : ℝ) • sinMode 2, (1 / 2 : ℝ)) := by
  rw [Bifurcation.iteratedDeriv_two_crandallRabinowitzState_zero
    (isOpen_univ.prod isOpen_flameOpenDomain) ⟨trivial, zero_zero_mem_flameOpenDomain⟩ hk
    (contDiffOn_linShiftedOp.of_le (WithTop.coe_le_coe.mpr le_top))
    isCrandallRabinowitzAt_linShiftedOp_five (isClosed_flameDomCompl 1)
    (isCompl_span_sinMode_flameDomCompl le_rfl) fderiv_fderiv_linShiftedOp_five_mem_range,
    crandallRabinowitzCorrector_linShiftedOp_five]

/-- Canonical `C^∞` Crandall–Rabinowitz bifurcating parameter curve `s ↦ α(s)` of `linShiftedOp`
at `α₀ = 5` (`k₀ = 1`) over `flameDomCompl 1`. -/
def linStokesBranchParam : ℝ → ℝ :=
  Bifurcation.crandallRabinowitzParam (isOpen_univ.prod isOpen_flameOpenDomain)
    ⟨trivial, zero_zero_mem_flameOpenDomain⟩ (le_top : (1 : ℕ∞) ≤ ⊤)
    (contDiffOn_linShiftedOp.of_le (WithTop.coe_le_coe.mpr le_top))
    isCrandallRabinowitzAt_linShiftedOp_five (isClosed_flameDomCompl 1)
    (isCompl_span_sinMode_flameDomCompl le_rfl)

/-- Definitional unfolding of `linStokesBranchParam`. -/
theorem linStokesBranchParam_def :
    linStokesBranchParam =
      Bifurcation.crandallRabinowitzParam (isOpen_univ.prod isOpen_flameOpenDomain)
        ⟨trivial, zero_zero_mem_flameOpenDomain⟩ (le_top : (1 : ℕ∞) ≤ ⊤)
        (contDiffOn_linShiftedOp.of_le (WithTop.coe_le_coe.mpr le_top))
        isCrandallRabinowitzAt_linShiftedOp_five (isClosed_flameDomCompl 1)
        (isCompl_span_sinMode_flameDomCompl le_rfl) := by rfl

/-- At amplitude `s = 0`, `linStokesBranchParam 0 = 5`. -/
@[simp, grind =]
theorem linStokesBranchParam_zero : linStokesBranchParam 0 = 5 := by
  rw [linStokesBranchParam_def]; exact Bifurcation.crandallRabinowitzParam_zero _ _ _ _ _ _ _

/-- Canonical `C^∞` Crandall–Rabinowitz bifurcating state curve `s ↦ (θ(s), γ(s))` of
`linShiftedOp` at `α₀ = 5` (`k₀ = 1`) over `flameDomCompl 1`. -/
def linStokesBranchState : ℝ → H3Odd × ℝ :=
  Bifurcation.crandallRabinowitzState (isOpen_univ.prod isOpen_flameOpenDomain)
    ⟨trivial, zero_zero_mem_flameOpenDomain⟩ (le_top : (1 : ℕ∞) ≤ ⊤)
    (contDiffOn_linShiftedOp.of_le (WithTop.coe_le_coe.mpr le_top))
    isCrandallRabinowitzAt_linShiftedOp_five (isClosed_flameDomCompl 1)
    (isCompl_span_sinMode_flameDomCompl le_rfl)

/-- Definitional unfolding of `linStokesBranchState`. -/
theorem linStokesBranchState_def :
    linStokesBranchState =
      Bifurcation.crandallRabinowitzState (isOpen_univ.prod isOpen_flameOpenDomain)
        ⟨trivial, zero_zero_mem_flameOpenDomain⟩ (le_top : (1 : ℕ∞) ≤ ⊤)
        (contDiffOn_linShiftedOp.of_le (WithTop.coe_le_coe.mpr le_top))
        isCrandallRabinowitzAt_linShiftedOp_five (isClosed_flameDomCompl 1)
        (isCompl_span_sinMode_flameDomCompl le_rfl) := by rfl

/-- At amplitude `s = 0`, `linStokesBranchState 0 = (0, 0)`. -/
@[simp, grind =]
theorem linStokesBranchState_zero : linStokesBranchState 0 = (0, 0) := by
  rw [linStokesBranchState_def]; exact Bifurcation.crandallRabinowitzState_zero _ _ _ _ _ _ _

/-- Traveling-wave speed curve `β(s) = 1 + (linStokesBranchState s).2` along the fundamental
`k₀ = 1` bifurcating branch of `linModelMap`. -/
def linStokesBranchSpeed (s : ℝ) : ℝ := 1 + (linStokesBranchState s).2

/-- Definitional unfolding of `linStokesBranchSpeed`. -/
theorem linStokesBranchSpeed_def (s : ℝ) :
    linStokesBranchSpeed s = 1 + (linStokesBranchState s).2 := by rfl

/-- At amplitude `s = 0`, `linStokesBranchSpeed 0 = 1`. -/
@[simp, grind =]
theorem linStokesBranchSpeed_zero : linStokesBranchSpeed 0 = 1 := by
  simp [linStokesBranchSpeed_def]

/-- Smooth local bifurcation properties of `(linStokesBranchParam, linStokesBranchState,
linStokesBranchSpeed)` as genuine solutions of `linModelMap α(s) (θ(s), β(s)) = 0` in
`flameOpenDomain`. -/
theorem exists_linStokesBranch_solves :
    ∃ ε > (0 : ℝ),
      ContDiffOn ℝ (⊤ : ℕ∞) linStokesBranchParam (Ioo (-ε) ε) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) linStokesBranchState (Ioo (-ε) ε) ∧
      (∀ s ∈ Ioo (-ε) ε, s ≠ 0 → (linStokesBranchState s).1 ≠ 0 ∨ linStokesBranchSpeed s ≠ 1) ∧
      (∀ s ∈ Ioo (-ε) ε,
        ((linStokesBranchState s).1, linStokesBranchSpeed s) ∈ flameOpenDomain ∧
          linModelMap (linStokesBranchParam s)
            ((linStokesBranchState s).1, linStokesBranchSpeed s) = 0) := by
  obtain ⟨ε, hε, W, -, -, hWU, hμ_cd, -, -, hx_cd, -, -, hx_ne, hbr, -⟩ :=
    Bifurcation.exists_crandallRabinowitz_open_nhds (isOpen_univ.prod isOpen_flameOpenDomain)
      ⟨trivial, zero_zero_mem_flameOpenDomain⟩ (le_top : (1 : ℕ∞) ≤ ⊤)
      (contDiffOn_linShiftedOp.of_le (WithTop.coe_le_coe.mpr le_top))
      isCrandallRabinowitzAt_linShiftedOp_five (isClosed_flameDomCompl 1)
      (isCompl_span_sinMode_flameDomCompl le_rfl)
  rw [← linStokesBranchParam_def] at hμ_cd hbr
  rw [← linStokesBranchState_def] at hx_cd hx_ne hbr
  refine ⟨ε, hε, hμ_cd, hx_cd, fun s hs hne ↦ ?_, fun s hs ↦ ?_⟩
  · by_contra h0; push Not at h0
    have hγ0 : (linStokesBranchState s).2 = 0 := by
      have hb := h0.2; rw [linStokesBranchSpeed_def] at hb; linarith
    exact hx_ne s hs hne (Prod.ext h0.1 hγ0)
  · obtain ⟨hW, hF0⟩ := hbr s hs
    have hdom : linStokesBranchState s ∈ flameOpenDomain := (hWU hW).2
    rw [mem_flameOpenDomain_iff] at hdom ⊢
    exact ⟨hdom, by rw [linStokesBranchSpeed_def]; exact hF0⟩

private lemma iteratedDeriv_two_clm_comp {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {g : ℝ → E} (hg : ContDiffAt ℝ 2 g 0) :
    iteratedDeriv 2 (fun s ↦ L (g s)) 0 = L (iteratedDeriv 2 g 0) := by
  have hev : _root_.deriv (fun s ↦ L (g s)) =ᶠ[𝓝 0] fun s ↦ L (_root_.deriv g s) := by
    filter_upwards [((hg.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by simp)).mono
      fun _ hs ↦ hs.differentiableAt one_ne_zero] with s hs
    exact (L.hasFDerivAt.comp_hasDerivAt s hs.hasDerivAt).deriv
  have hd_dg : DifferentiableAt ℝ (_root_.deriv g) 0 := by
    rw [show _root_.deriv g = fun s ↦ fderiv ℝ g s 1 from
      funext fun _ ↦ fderiv_apply_one_eq_deriv.symm]
    exact ((hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      one_ne_zero
  have hd2 : _root_.deriv (fun s ↦ L (_root_.deriv g s)) 0 =
      L (_root_.deriv (_root_.deriv g) 0) :=
    (L.hasFDerivAt.comp_hasDerivAt 0 hd_dg.hasDerivAt).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, hd2,
    iteratedDeriv_succ, iteratedDeriv_one]

/-- Complete first- and second-order Crandall–Rabinowitz Stokes Taylor jet along the smooth
`k₀ = 1` bifurcating branch of `linModelMap`:
`α(0) = 5`, `α'(0) = 0`, `(θ(0), γ(0)) = (0, 0)`, `(θ, γ)'(0) = (sinMode 1, 0)`,
`(1 / 2) • (θ, γ)''(0) = (-(1 / 96) • sinMode 2, 1 / 4)`, and for `β(s) = 1 + γ(s)`:
`β(0) = 1`, `β'(0) = 0`, and `(1 / 2) * β''(0) = 1 / 4`. -/
theorem stokes_taylor_jet_linStokesBranch :
    linStokesBranchParam 0 = 5 ∧
      _root_.deriv linStokesBranchParam 0 = 0 ∧
      linStokesBranchState 0 = (0, 0) ∧
      _root_.deriv linStokesBranchState 0 = (sinMode 1, 0) ∧
      iteratedDeriv 2 linStokesBranchState 0 = (-(1 / 48 : ℝ) • sinMode 2, (1 / 2 : ℝ)) ∧
      (1 / 2 : ℝ) • iteratedDeriv 2 linStokesBranchState 0 =
        (-(1 / 96 : ℝ) • sinMode 2, (1 / 4 : ℝ)) ∧
      (1 / 2 : ℝ) • iteratedDeriv 2 (fun s ↦ (linStokesBranchState s).1) 0 =
        -(1 / 96 : ℝ) • sinMode 2 ∧
      linStokesBranchSpeed 0 = 1 ∧
      _root_.deriv linStokesBranchSpeed 0 = 0 ∧
      (1 / 2 : ℝ) * iteratedDeriv 2 linStokesBranchSpeed 0 = 1 / 4 := by
  obtain ⟨ε, hε, W, -, -, -, -, -, -, hx_cd, hx_hd, hx_d, -, -, -⟩ :=
    Bifurcation.exists_crandallRabinowitz_open_nhds (isOpen_univ.prod isOpen_flameOpenDomain)
      ⟨trivial, zero_zero_mem_flameOpenDomain⟩ (le_top : (1 : ℕ∞) ≤ ⊤)
      (contDiffOn_linShiftedOp.of_le (WithTop.coe_le_coe.mpr le_top))
      isCrandallRabinowitzAt_linShiftedOp_five (isClosed_flameDomCompl 1)
      (isCompl_span_sinMode_flameDomCompl le_rfl)
  rw [← linStokesBranchState_def] at hx_cd hx_hd hx_d
  have hx_at2 : ContDiffAt ℝ 2 linStokesBranchState 0 :=
    (hx_cd.contDiffAt (isOpen_Ioo.mem_nhds ⟨neg_neg_of_pos hε, hε⟩)).of_le (by norm_num)
  have hpd0 : _root_.deriv linStokesBranchParam 0 = 0 := by
    rw [linStokesBranchParam_def]; exact deriv_crandallRabinowitzParam_linShiftedOp_five le_top
  have hxd2 : iteratedDeriv 2 linStokesBranchState 0 =
      (-(1 / 48 : ℝ) • sinMode 2, (1 / 2 : ℝ)) := by
    rw [linStokesBranchState_def]
    exact iteratedDeriv_two_crandallRabinowitzState_linShiftedOp_five (k := ⊤) le_top
  have hquad_pair :
      (1 / 2 : ℝ) • iteratedDeriv 2 linStokesBranchState 0 =
        (-(1 / 96 : ℝ) • sinMode 2, (1 / 4 : ℝ)) := by
    rw [hxd2, Prod.smul_mk, smul_smul, smul_eq_mul]; norm_num
  have hθ2 :
      (1 / 2 : ℝ) • iteratedDeriv 2 (fun s ↦ (linStokesBranchState s).1) 0 =
        -(1 / 96 : ℝ) • sinMode 2 := by
    have hf := iteratedDeriv_two_clm_comp (ContinuousLinearMap.fst ℝ H3Odd ℝ) hx_at2
    change (1 / 2 : ℝ) •
      iteratedDeriv 2 (fun s ↦ ContinuousLinearMap.fst ℝ H3Odd ℝ (linStokesBranchState s)) 0 = _
    rw [hf, hxd2]; simp only [ContinuousLinearMap.coe_fst', smul_smul]; norm_num
  have hβd0 : _root_.deriv linStokesBranchSpeed 0 = 0 := by
    have hγ_hd : HasDerivAt (fun s ↦ (linStokesBranchState s).2) 0 0 := by
      simpa [Function.comp_def] using
        (ContinuousLinearMap.snd ℝ H3Odd ℝ).hasFDerivAt.comp_hasDerivAt 0 hx_hd
    rw [funext linStokesBranchSpeed_def]
    simpa using ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add hγ_hd).deriv
  have hβd2 : (1 / 2 : ℝ) * iteratedDeriv 2 linStokesBranchSpeed 0 = 1 / 4 := by
    have hγ_d2 : iteratedDeriv 2 (fun s ↦ (linStokesBranchState s).2) 0 = 1 / 2 := by
      have hs := iteratedDeriv_two_clm_comp (ContinuousLinearMap.snd ℝ H3Odd ℝ) hx_at2
      change iteratedDeriv 2
        (fun s ↦ ContinuousLinearMap.snd ℝ H3Odd ℝ (linStokesBranchState s)) 0 = _
      rw [hs, hxd2]; rfl
    have hev_d : _root_.deriv linStokesBranchSpeed =ᶠ[𝓝 0]
        _root_.deriv (fun s ↦ (linStokesBranchState s).2) :=
      Eventually.of_forall fun s ↦ by rw [funext linStokesBranchSpeed_def, deriv_const_add]
    rw [iteratedDeriv_succ, iteratedDeriv_one] at hγ_d2
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev_d.deriv_eq, hγ_d2]; norm_num
  exact ⟨linStokesBranchParam_zero, hpd0, linStokesBranchState_zero, hx_d, hxd2, hquad_pair, hθ2,
    linStokesBranchSpeed_zero, hβd0, hβd2⟩

end SecondOrderStokes

/-! ### 3. Nonlinear-Velocity Leading-Order $H^3_{\mathrm{odd}}$ Kernel Characterization -/

section NonlinearLeadingOrder

/-- A real parameter `α₀` admits a nonzero $2\pi$-periodic odd solution `θ₁ : H3Odd` to the
nonlinear leading-order equation `(α₀ - 1) θ_{1,σ} + α₀² (α₀ + 3) θ_{1,σσσ} = 0` if and only if
`α₀ = flameAlpha0 k₀` for some integer wavenumber `k₀ ≥ 1`. -/
theorem exists_ne_zero_h3Odd_nonlinLeading_iff (α₀ : ℝ) :
    (∃ θ₁ : H3Odd,
      θ₁ ≠ 0 ∧ (α₀ - 1) • derivH3OddToL2 θ₁ + (α₀ ^ 2 * (α₀ + 3)) • deriv3H3Odd θ₁ = 0) ↔
      ∃ k₀ : ℕ, 1 ≤ k₀ ∧ α₀ = flameAlpha0 k₀ := by
  constructor
  · rintro ⟨θ₁, hθ₁_ne, heq⟩
    have hnot_all : ¬ ∀ k : ℕ, sinCoeffOdd k θ₁ = 0 :=
      fun hall ↦ hθ₁_ne (eq_zero_of_forall_sinCoeffOdd_eq_zero hall)
    push Not at hnot_all
    obtain ⟨k₀, hk₀_coeff⟩ := hnot_all
    have hk₀ : 1 ≤ k₀ := by
      rcases Nat.eq_zero_or_pos k₀ with rfl | hpos
      · exact absurd (sinCoeffOdd_zero θ₁) hk₀_coeff
      · exact hpos
    have hcos := congrArg (cosCoeffEven k₀) heq
    rw [map_add, map_smul, map_smul, cosCoeffEven_derivH3OddToL2, cosCoeffEven_deriv3H3Odd,
      map_zero] at hcos
    simp only [smul_eq_mul] at hcos
    have hfac :
        (α₀ - 1) * ((k₀ : ℝ) * sinCoeffOdd k₀ θ₁) +
          α₀ ^ 2 * (α₀ + 3) * (-((k₀ : ℝ) ^ 3) * sinCoeffOdd k₀ θ₁) =
        (k₀ : ℝ) * flameCubicEval k₀ α₀ * sinCoeffOdd k₀ θ₁ := by
      rw [flameCubicEval_def]; ring
    rw [hfac] at hcos
    have hk₀_ne : (k₀ : ℝ) ≠ 0 := by exact_mod_cast (by omega : k₀ ≠ 0)
    have hcub0 : flameCubicEval k₀ α₀ = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hcos).resolve_right hk₀_coeff)).resolve_left hk₀_ne
    exact ⟨k₀, hk₀, flameAlpha0_unique hk₀ hcub0⟩
  · rintro ⟨k₀, hk₀, rfl⟩
    refine ⟨sinMode k₀, sinMode_ne_zero hk₀, ?_⟩
    rw [derivH3OddToL2_sinMode, deriv3H3Odd_sinMode, smul_smul, smul_smul, ← add_smul]
    have hcoeff :
        (flameAlpha0 k₀ - 1) * (k₀ : ℝ) +
          (flameAlpha0 k₀ ^ 2 * (flameAlpha0 k₀ + 3)) * -(k₀ : ℝ) ^ 3 =
        (k₀ : ℝ) * flameCubicEval k₀ (flameAlpha0 k₀) := by
      rw [flameCubicEval_def]; ring
    rw [hcoeff, flameCubicEval_flameAlpha0 hk₀, mul_zero, zero_smul]

/-- At the critical parameter `α₀ = flameAlpha0 k₀` (`k₀ ≥ 1`), the solution space in `H3Odd` of
the nonlinear leading-order equation `(α₀ - 1) θ_{1,σ} + α₀² (α₀ + 3) θ_{1,σσσ} = 0` is spanned
by `sinMode k₀`. -/
theorem nonlinLeading_eq_zero_iff_mem_span_sinMode {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (θ₁ : H3Odd) :
    let α₀ := flameAlpha0 k₀
    (α₀ - 1) • derivH3OddToL2 θ₁ + (α₀ ^ 2 * (α₀ + 3)) • deriv3H3Odd θ₁ = 0 ↔
      θ₁ ∈ Submodule.span ℝ {sinMode k₀} := by
  intro α₀
  have hlt : α₀ < -3 := flameAlpha0_lt_neg_three hk₀
  have hc₃ : α₀ ^ 2 * (α₀ + 3) ≠ 0 := mul_ne_zero (pow_ne_zero 2 (by linarith)) (by linarith)
  have hroot : α₀ - 1 = (α₀ ^ 2 * (α₀ + 3)) * (k₀ : ℝ) ^ 2 := by
    have hq := flameCubicEval_flameAlpha0 hk₀; rw [flameCubicEval_def] at hq; linarith
  have hL :
      (α₀ - 1) • derivH3OddToL2 θ₁ + (α₀ ^ 2 * (α₀ + 3)) • deriv3H3Odd θ₁ =
        flameLinearOp (α₀ - 1) (α₀ ^ 2 * (α₀ + 3)) (θ₁, 0) := by
    simp [flameLinearOp_apply]
  rw [hL]
  change (θ₁, (0 : ℝ)) ∈ (flameLinearOp (α₀ - 1) (α₀ ^ 2 * (α₀ + 3))).ker ↔ _
  rw [ker_flameLinearOp_eq_span hk₀ hc₃ hroot, Submodule.mem_span_singleton,
    Submodule.mem_span_singleton]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, congrArg Prod.fst ha⟩, fun ⟨a, h⟩ ↦ ⟨a, by subst h; simp⟩⟩

end NonlinearLeadingOrder

end Papers.arxiv_2507_20918

end
