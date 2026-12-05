module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Binqiang Xie, Yueyang Feng, Ying Zhang,
   "The stability of current vortex sheets with transverse magnetic field", arXiv:2504.18303,
   https://arxiv.org/abs/2504.18303v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_18303.CompactTangentialSolutions

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# Section 2–3 Counterexamples for Omitted $\\bar{C}_B^2$ Factor and Printed Typos

This module constructs concrete, smooth, compactly-supported-in-tangential-variables / exponentially
decaying classical solutions on genuine polytropic rectilinear current-vortex-sheet configurations
(`γ_gas = 2`, `ρ₀ = 1`, `v₁⁺ = 4`, `B₂⁺ = B₂⁻ = 1`, giving sound speed squared $c^2 = 2$ and
magneto-acoustic speed squared $\\bar{C}_B^2 = 3 \\neq 1$, and `B₂⁺ = 2` for
$\\hat{h} = \\hat{B}_2$),
satisfying the bulk linearized wave equations, jump conditions, and decay conditions, that witness
four discrepancies in Sections 2–3 of Binqiang Xie, Yueyang Feng, and Ying Zhang, *"The stability of
current vortex sheets with transverse magnetic field"*, `arXiv:2504.18303v1`, under standard
Lean axioms:

1. `exists_spacetime_counterexample_printed_3_9_and_4_14`: explicit space-time solution of
   `(3.5*)`–`(3.6*)` with `(3.7*)`–`(3.8*)` decay where the repaired equation `(3.9*)` with
   $\\bar{C}_B^2 = 3$ holds identically, while the literal printed `(3.9*)`, `(4.14)`, and
   `(3.155)` without $\\bar{C}_B^2$ fail at $(\\delta, \\eta) = (0, 0)$.
2. `exists_fourier_counterexample_h_eq_B2`: the exact Section 3 solution on a polytropic
   rectilinear configuration with $\\dot{B}_2^+ = 2 \\neq 1$ satisfying `(4.2*)` identically,
   whereas the prose claim $\\hat{h} = \\hat{B}_2$ (line 850) fails at $y = 1$ for
   $(\\delta, \\eta) = (0, 0)$ (contrasted with $\\hat{B}_2^\\pm = \\dot{B}_2^\\pm \\hat{h}^\\pm$).
3. `exists_spacetime_counterexample_partial2_jump`: explicit smooth 2D $x_2$-independent solution
   of `(3.5*)`–`(3.6*)` where the literal $\\partial_2 \\tilde{h}$ printed in `(3.6*)` line 667 (and
   $\\partial_2 \\hat{h}$ in `(4.2*)` line 846) vanishes identically, violating the interface jump
   equality while the intended normal derivative $\\partial_3 \\tilde{h}$ satisfies it.
4. `exists_forcingW_counterexample_unreflected_lower`: explicit smooth lower half-space forcing
   profile $\\hat{\\mathcal{K}}^-$ satisfying `(3.7*)` decay on which the unreflected lower-line
   integral in `(3.10*)` (line 688, $\\hat{\\mathcal{K}}^-(·, y)$) disagrees with the reflected
   integral in `(3.16)` (line 944, $\\hat{\\mathcal{K}}^-(·, -y)$).

## Main declarations

- `exists_spacetime_counterexample_printed_3_9_and_4_14`
- `exists_fourier_counterexample_h_eq_B2`
- `exists_spacetime_counterexample_partial2_jump`
- `exists_forcingW_counterexample_unreflected_lower`

## Source correspondence

All references are to `main.tex` (`arXiv:2504.18303v1`):
- Subsection 2.1 (`(3.6*)` line 667, `(3.9*)` line 684, `(3.10*)` line 688)
- Section 3 (`(4.2*)` line 846, prose line 850, `(4.14)` line 940, `(3.16)` line 944, `(3.155)`
  line 950)
-/

public section

noncomputable section

namespace Papers.arxiv_2504_18303

open Complex Filter MeasureTheory Set Topology

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ### 1. Polytropic Speed Identities and Counterexample Solution Family -/
private lemma cfg_c_sq (B₂val : ℝ) :
    (RectilinearConfig.ofPolytropic 2 1 4 B₂val B₂val (by norm_num) zero_lt_one rfl).c ^ 2 = 2 := by
  change soundSpeed (fun r ↦ r ^ (2 : ℝ)) 1 ^ 2 = 2
  rw [soundSpeed_sq_eq_logSoundSpeedSq (by norm_num) zero_lt_one]
  simp

private lemma cfg3_CB_sq :
    (RectilinearConfig.ofPolytropic 2 1 4 1 1 (by norm_num) zero_lt_one
      rfl).magnetoAcousticSpeed ^ 2 = 3 := by
  let cfg := RectilinearConfig.ofPolytropic 2 1 4 1 1 (by norm_num) zero_lt_one rfl
  rw [cfg.magnetoAcousticSpeed_sq, RectilinearConfig.magnetoAcousticSpeedSq_def,
    RectilinearConfig.alfvenSpeedSq_def, cfg_c_sq 1]
  simp [cfg]; norm_num


private lemma exp_decay_tendsto_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun y : ℝ ↦ Real.exp (-a * y)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha))

private lemma deriv_const_mul_real (c : ℝ) (u : ℝ → ℝ) (r : ℝ) :
    deriv (fun s ↦ c * u s) r = c * deriv u r := by
  by_cases hc : c = 0
  · subst hc; simp
  · by_cases hu : DifferentiableAt ℝ u r
    · exact (hu.hasDerivAt.const_mul c).deriv
    · have hcu : ¬ DifferentiableAt ℝ (fun s ↦ c * u s) r := fun h ↦
        hu (by simpa [inv_mul_cancel_left₀ hc] using h.const_mul c⁻¹)
      rw [deriv_zero_of_not_differentiableAt hcu, deriv_zero_of_not_differentiableAt hu, mul_zero]

private structure CounterexamplePackage where
  cfg : RectilinearConfig
  f₀ : ℝ → ℝ → ℝ
  h₀Pos : ℝ → ℝ → ℝ → ℝ
  h₀Neg : ℝ → ℝ → ℝ → ℝ
  B₂₀Pos : ℝ → ℝ → ℝ → ℝ
  B₂₀Neg : ℝ → ℝ → ℝ → ℝ
  K₀Pos : ℝ → ℝ → ℝ → ℝ
  K₀Neg : ℝ → ℝ → ℝ → ℝ
  x₁_nz : ℝ
  S₀_nz : deriv (f₀ 0) x₁_nz ≠ 0
  fHat_nz : tangentialFourier2D (fun t x₁ ↦ (f₀ t x₁ : ℂ)) 0 0 ≠ 0
  hf₀_reg : TangentialFourierReg f₀
  hHP_reg : NormalParametricFourierReg h₀Pos Set.univ
  hHN_reg : NormalParametricFourierReg h₀Neg Set.univ
  hBP_reg : NormalParametricFourierReg B₂₀Pos Set.univ
  hBN_reg : NormalParametricFourierReg B₂₀Neg Set.univ
  hFront : ∀ t, SatisfiesDampedFrontEq2D cfg 1 (liftFront1D f₀) t
    (liftScalar2D h₀Pos) (liftScalar2D h₀Neg) (liftScalar2D B₂₀Pos) (liftScalar2D B₂₀Neg)
  hWJ : IsDampedWaveJump2D cfg 1 Set.univ (liftFront1D f₀)
    (liftScalar2D h₀Pos) (liftScalar2D h₀Neg) (liftScalar2D B₂₀Pos) (liftScalar2D B₂₀Neg)
    (liftScalar2D K₀Pos) (liftScalar2D K₀Neg)
  hdecay : ∀ δ η,
    Tendsto (fun y : ℝ ↦ tangentialFourier2D (fun t x₁ ↦ (h₀Pos t x₁ y : ℂ)) δ η) atTop (𝓝 0) ∧
    Tendsto (fun y : ℝ ↦ tangentialFourier2D (fun t x₁ ↦ (h₀Neg t x₁ (-y) : ℂ)) δ η) atTop (𝓝 0) ∧
    Tendsto (fun y : ℝ ↦ tangentialFourier2D (fun t x₁ ↦ (K₀Pos t x₁ y : ℂ)) δ η) atTop (𝓝 0) ∧
    Tendsto (fun y : ℝ ↦ tangentialFourier2D (fun t x₁ ↦ (K₀Neg t x₁ (-y) : ℂ)) δ η) atTop (𝓝 0)
  h21 : ∀ (δ η : ℝ),
    let τ : ℂ := (1 : ℂ) + I * (δ : ℂ)
    let fHat : ℂ := tangentialFourier2D (fun t x₁ ↦ (f₀ t x₁ : ℂ)) δ η
    let KHatPos : ℝ → ℂ := fun y ↦ tangentialFourier2D (fun t x₁ ↦ (K₀Pos t x₁ y : ℂ)) δ η
    let KHatNeg : ℝ → ℂ := fun y ↦ tangentialFourier2D (fun t x₁ ↦ (K₀Neg t x₁ y : ℂ)) δ η
    frontSymbol cfg τ η * fHat + (cfg.magnetoAcousticSpeed : ℂ) ^ 2 *
      ((muPlus cfg τ η * muMinus cfg τ η) / (muPlus cfg τ η + muMinus cfg τ η)) *
      normalModeForcingW cfg τ η KHatPos KHatNeg = 0
  h414 : ∀ (δ η : ℝ),
    let τ : ℂ := (1 : ℂ) + I * (δ : ℂ)
    let fHat : ℂ := tangentialFourier2D (fun t x₁ ↦ (f₀ t x₁ : ℂ)) δ η
    let hHatPos : ℝ → ℂ := fun y ↦ tangentialFourier2D (fun t x₁ ↦ (h₀Pos t x₁ y : ℂ)) δ η
    let hHatNeg : ℝ → ℂ := fun y ↦ tangentialFourier2D (fun t x₁ ↦ (h₀Neg t x₁ y : ℂ)) δ η
    let KHatPos : ℝ → ℂ := fun y ↦ tangentialFourier2D (fun t x₁ ↦ (K₀Pos t x₁ y : ℂ)) δ η
    let KHatNeg : ℝ → ℂ := fun y ↦ tangentialFourier2D (fun t x₁ ↦ (K₀Neg t x₁ y : ℂ)) δ η
    (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * deriv hHatPos 0 +
      (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * deriv hHatNeg 0 =
      -4 * I * τ * (η : ℂ) * fHat * (cfg.v₁Pos : ℂ) *
          ((muPlus cfg τ η - muMinus cfg τ η) / (muPlus cfg τ η + muMinus cfg τ η)) +
        2 * (cfg.magnetoAcousticSpeed : ℂ) ^ 2 *
          ((muPlus cfg τ η * muMinus cfg τ η) / (muPlus cfg τ η + muMinus cfg τ η)) *
          normalModeForcingW cfg τ η KHatPos KHatNeg
  h42 : ∀ (δ η : ℝ),
    IsFourierWaveJump cfg ((1 : ℂ) + I * (δ : ℂ)) η
      (tangentialFourier2D (fun t x₁ ↦ (f₀ t x₁ : ℂ)) δ η)
      (fun y ↦ tangentialFourier2D (fun t x₁ ↦ (h₀Pos t x₁ y : ℂ)) δ η)
      (fun y ↦ tangentialFourier2D (fun t x₁ ↦ (h₀Neg t x₁ y : ℂ)) δ η)
      (fun y ↦ tangentialFourier2D (fun t x₁ ↦ (B₂₀Pos t x₁ y : ℂ)) δ η)
      (fun y ↦ tangentialFourier2D (fun t x₁ ↦ (B₂₀Neg t x₁ y : ℂ)) δ η)
      (fun y ↦ tangentialFourier2D (fun t x₁ ↦ (K₀Pos t x₁ y : ℂ)) δ η)
      (fun y ↦ tangentialFourier2D (fun t x₁ ↦ (K₀Neg t x₁ y : ℂ)) δ η)
  hhPos_eval_one : tangentialFourier2D (fun t x₁ ↦ (h₀Pos t x₁ 1 : ℂ)) 0 0 ≠ 0
  hBP_eval_one : tangentialFourier2D (fun t x₁ ↦ (B₂₀Pos t x₁ 1 : ℂ)) 0 0 =
    (cfg.B₂Pos : ℂ) * tangentialFourier2D (fun t x₁ ↦ (h₀Pos t x₁ 1 : ℂ)) 0 0
  hBP_rel : ∀ δ η y, tangentialFourier2D (fun t x₁ ↦ (B₂₀Pos t x₁ y : ℂ)) δ η =
    (cfg.B₂Pos : ℂ) * tangentialFourier2D (fun t x₁ ↦ (h₀Pos t x₁ y : ℂ)) δ η
  hS₀_damped_nz : dampedTimeOp 1 (fun s y' ↦ tangentialPartial 0 (liftFront1D f₀ s) y')
    0 (vec2 x₁_nz 0) ≠ 0
  hf₀_x_reg : TangentialFourierReg (fun t x₁ ↦ deriv (f₀ t) x₁)
  hHP_conv : ∀ y > (0 : ℝ), TangentialConvectiveReg (fun t x₁ ↦ h₀Pos t x₁ y)
  hBP_conv : ∀ y > (0 : ℝ), TangentialConvectiveReg (fun t x₁ ↦ B₂₀Pos t x₁ y)
  hHN_conv : ∀ x₃ < (0 : ℝ), TangentialConvectiveReg (fun t x₁ ↦ h₀Neg t x₁ x₃)
  hBN_conv : ∀ x₃ < (0 : ℝ), TangentialConvectiveReg (fun t x₁ ↦ B₂₀Neg t x₁ x₃)
  hHP3 : ∀ y > (0 : ℝ), ContDiff ℝ 3 (Function.uncurry fun t x₁ ↦ h₀Pos t x₁ y)
  hBP3 : ∀ y > (0 : ℝ), ContDiff ℝ 3 (Function.uncurry fun t x₁ ↦ B₂₀Pos t x₁ y)
  hHN3 : ∀ x₃ < (0 : ℝ), ContDiff ℝ 3 (Function.uncurry fun t x₁ ↦ h₀Neg t x₁ x₃)
  hBN3 : ∀ x₃ < (0 : ℝ), ContDiff ℝ 3 (Function.uncurry fun t x₁ ↦ B₂₀Neg t x₁ x₃)
  hKP_meas : ∀ y, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K₀Pos p.1 p.2 y) volume
  hKN_meas : ∀ y, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K₀Neg p.1 p.2 y) volume
  hKP_cont : ∀ p : ℝ × ℝ, Continuous (K₀Pos p.1 p.2)
  hKN_cont : ∀ p : ℝ × ℝ, Continuous (K₀Neg p.1 p.2)
  hKP_bound : ∀ y : ℝ, ∃ s ∈ 𝓝 y, ∃ bound : ℝ × ℝ → ℝ,
    Integrable bound volume ∧ ∀ p : ℝ × ℝ, ∀ z ∈ s, ‖K₀Pos p.1 p.2 z‖ ≤ bound p
  hKN_bound : ∀ y : ℝ, ∃ s ∈ 𝓝 y, ∃ bound : ℝ × ℝ → ℝ,
    Integrable bound volume ∧ ∀ p : ℝ × ℝ, ∀ z ∈ s, ‖K₀Neg p.1 p.2 z‖ ≤ bound p
  hhP_c2 : ∀ δ η, ContDiff ℝ 2
    fun y ↦ tangentialFourier2D (fun t x₁ ↦ (h₀Pos t x₁ y : ℂ)) δ η
  hhN_c2 : ∀ δ η, ContDiff ℝ 2
    fun y ↦ tangentialFourier2D (fun t x₁ ↦ (h₀Neg t x₁ y : ℂ)) δ η
  hBP_c2 : ∀ δ η, ContDiff ℝ 2
    fun y ↦ tangentialFourier2D (fun t x₁ ↦ (B₂₀Pos t x₁ y : ℂ)) δ η
  hBN_c2 : ∀ δ η, ContDiff ℝ 2
    fun y ↦ tangentialFourier2D (fun t x₁ ↦ (B₂₀Neg t x₁ y : ℂ)) δ η
  hKP_c : ∀ δ η, Continuous fun y ↦ tangentialFourier2D (fun t x₁ ↦ (K₀Pos t x₁ y : ℂ)) δ η
  hKN_c : ∀ δ η, Continuous fun y ↦ tangentialFourier2D (fun t x₁ ↦ (K₀Neg t x₁ y : ℂ)) δ η
  hFront4 : ∀ (δ η : ℝ),
    SatisfiesFourierFrontEq cfg ((1 : ℂ) + I * (δ : ℂ)) η
      (tangentialFourier2D (fun t x₁ ↦ (f₀ t x₁ : ℂ)) δ η)
      (fun y ↦ tangentialFourier2D (fun t x₁ ↦ (h₀Pos t x₁ y : ℂ)) δ η)
      (fun y ↦ tangentialFourier2D (fun t x₁ ↦ (h₀Neg t x₁ y : ℂ)) δ η)
      (fun y ↦ tangentialFourier2D (fun t x₁ ↦ (B₂₀Pos t x₁ y : ℂ)) δ η)
      (fun y ↦ tangentialFourier2D (fun t x₁ ↦ (B₂₀Neg t x₁ y : ℂ)) δ η)
  hBP_eq_mul : ∀ t x₁ y, B₂₀Pos t x₁ y = cfg.B₂Pos * h₀Pos t x₁ y
  hBN_eq_mul : ∀ t x₁ z, B₂₀Neg t x₁ z = cfg.B₂Neg * h₀Neg t x₁ z

private lemma build_counterexample_package (B₂val : ℝ) :
    Nonempty { p : CounterexamplePackage //
      p.cfg = RectilinearConfig.ofPolytropic 2 1 4 B₂val B₂val (by norm_num) zero_lt_one rfl } := by
  obtain ⟨b, hb_smooth, _, hb_one, hb_supp, _, hb2_nz, xStar, hxStar_nz⟩ :=
    exists_compactSupport_unitBump_pair
  let cfg := RectilinearConfig.ofPolytropic 2 1 4 B₂val B₂val (by norm_num) zero_lt_one rfl
  let CBsq : ℝ := cfg.magnetoAcousticSpeed ^ 2
  have hCBsq_pos : 0 < CBsq := sq_pos_of_pos cfg.magnetoAcousticSpeed_pos
  have hCBsq_eq : CBsq = cfg.c ^ 2 + cfg.B₂Pos ^ 2 / cfg.ρ₀ := by
    dsimp only [CBsq]
    rw [cfg.magnetoAcousticSpeed_sq, RectilinearConfig.magnetoAcousticSpeedSq_def,
      RectilinearConfig.alfvenSpeedSq_def]
  have hCBsq_eq_neg : CBsq = cfg.c ^ 2 + cfg.B₂Neg ^ 2 / cfg.ρ₀ := by
    rw [hCBsq_eq, ← cfg.B₂Neg_sq_eq]
  let f₀ : ℝ → ℝ → ℝ := fun t x₁ ↦ b t * b x₁
  have hf_smooth : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry f₀) :=
    (hb_smooth.comp contDiff_fst).mul (hb_smooth.comp contDiff_snd)
  have hf_supp : ∀ t x₁, |t| > 2 ∨ |x₁| > 2 → f₀ t x₁ = 0 := by
    intro t x₁ h
    rcases h with ht | hx <;> simp [f₀, hb_supp _ ‹_›]
  have hfx_smooth : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry fun t x₁ ↦ deriv (f₀ t) x₁) :=
    contDiff_infty_deriv_x hf_smooth
  have hfx_supp : ∀ t x₁, |t| > 2 ∨ |x₁| > 2 → deriv (f₀ t) x₁ = 0 :=
    deriv_x_zero_outside_box hf_supp
  let f_tt : ℝ → ℝ → ℝ := fun t x₁ ↦ dampedTimeOp 1 (dampedTimeOp 1 (liftFront1D f₀)) t (vec2 x₁ 0)
  have hftt_smooth : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry f_tt) :=
    contDiff_dampedTimeOp_iter2_liftFront1D 1 hf_smooth
  have hftt_supp : ∀ t x₁, |t| > 2 ∨ |x₁| > 2 → f_tt t x₁ = 0 :=
    dampedTimeOp_iter2_liftFront1D_zero_outside 1 hf_supp
  let f_xx : ℝ → ℝ → ℝ := fun t x₁ ↦
    tangentialPartial 0 (tangentialPartial 0 (liftFront1D f₀ t)) (vec2 x₁ 0)
  have hfxx_eq : f_xx = fun t x₁ ↦ deriv (deriv (f₀ t)) x₁ := by
    ext t x₁
    have htp : tangentialPartial 0 (liftFront1D f₀ t) = fun y' ↦ deriv (f₀ t) (y' 0) :=
      funext fun y' ↦ tangentialPartial_zero_liftFront1D f₀ t y'
    have hfn : (fun s ↦ tangentialPartial 0 (liftFront1D f₀ t)
        (vec2 x₁ 0 + s • EuclideanSpace.single 0 1)) = fun s ↦ deriv (f₀ t) (x₁ + s) := by
      ext s; rw [htp]; simp
    dsimp only [f_xx]; rw [tangentialPartial_def, hfn, deriv_comp_const_add, add_zero]
  have hfxx_smooth : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry f_xx) := by
    rw [show Function.uncurry f_xx = Function.uncurry (fun t x₁ ↦ deriv (deriv (f₀ t)) x₁) from by
      ext ⟨t, x₁⟩; simp [hfxx_eq]]
    exact contDiff_infty_deriv_x hfx_smooth
  have hfxx_supp : ∀ t x₁, |t| > 2 ∨ |x₁| > 2 → f_xx t x₁ = 0 := fun t x₁ h ↦ by
    rw [hfxx_eq]; exact deriv_x_zero_outside_box hfx_supp t x₁ h
  let R₀ : ℝ → ℝ → ℝ := fun t x₁ ↦ f_tt t x₁ + cfg.v₁Pos ^ 2 * f_xx t x₁
  have hR_smooth : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry R₀) :=
    hftt_smooth.add (contDiff_const.mul hfxx_smooth)
  have hR_supp : ∀ t x₁, |t| > 2 ∨ |x₁| > 2 → R₀ t x₁ = 0 := fun t x₁ h ↦ by
    simp [R₀, hftt_supp t x₁ h, hfxx_supp t x₁ h]
  let S₀ : ℝ → ℝ → ℝ := fun t x₁ ↦
    dampedTimeOp 1 (fun s y' ↦ tangentialPartial 0 (liftFront1D f₀ s) y') t (vec2 x₁ 0)
  have hS_eq : S₀ = fun t x₁ ↦
      dampedTimeOp 1 (liftFront1D fun s r ↦ deriv (f₀ s) r) t (vec2 x₁ 0) := by
    ext t x₁
    simp only [S₀, dampedTimeOp_apply, liftFront1D_apply, tangentialPartial_zero_liftFront1D,
      vec2_zero]
  have hS_smooth : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry S₀) := by
    rw [show Function.uncurry S₀ = Function.uncurry
        (fun t x₁ ↦ dampedTimeOp 1 (liftFront1D fun s r ↦ deriv (f₀ s) r) t (vec2 x₁ 0)) from by
      ext ⟨t, x₁⟩; simp [hS_eq]]
    exact contDiff_dampedTimeOp_liftFront1D 1 hfx_smooth
  have hS_supp : ∀ t x₁, |t| > 2 ∨ |x₁| > 2 → S₀ t x₁ = 0 := fun t x₁ h ↦ by
    rw [hS_eq]; exact dampedTimeOp_liftFront1D_zero_outside 1 hfx_supp t x₁ h
  let AP : ℝ → ℝ → ℝ := fun t x₁ ↦ (-R₀ t x₁ - 2 * cfg.v₁Pos * S₀ t x₁) / CBsq
  let AN : ℝ → ℝ → ℝ := fun t x₁ ↦ (-R₀ t x₁ + 2 * cfg.v₁Pos * S₀ t x₁) / CBsq
  have hAP_smooth : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry AP) :=
    (hR_smooth.neg.sub (contDiff_const.mul hS_smooth)).div_const CBsq
  have hAN_smooth : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry AN) :=
    (hR_smooth.neg.add (contDiff_const.mul hS_smooth)).div_const CBsq
  have hAP_supp : ∀ t x₁, |t| > 2 ∨ |x₁| > 2 → AP t x₁ = 0 := fun t x₁ h ↦ by
    simp [AP, hR_supp t x₁ h, hS_supp t x₁ h]
  have hAN_supp : ∀ t x₁, |t| > 2 ∨ |x₁| > 2 → AN t x₁ = 0 := fun t x₁ h ↦ by
    simp [AN, hR_supp t x₁ h, hS_supp t x₁ h]
  let ψP : ℝ → ℝ := fun y ↦ Real.exp (-y) - Real.exp (-2 * y)
  let ψN : ℝ → ℝ := fun z ↦ Real.exp z - Real.exp (2 * z)
  have hψP_smooth : ContDiff ℝ (⊤ : ℕ∞) ψP :=
    (contDiff_id.neg.exp).sub ((contDiff_const.mul contDiff_id).exp)
  have hψN_smooth : ContDiff ℝ (⊤ : ℕ∞) ψN :=
    contDiff_id.exp.sub ((contDiff_const.mul contDiff_id).exp)
  have hψP_zero : ψP 0 = 0 := by simp [ψP]
  have hψN_zero : ψN 0 = 0 := by simp [ψN]
  have hψP_one : ψP 1 ≠ 0 := by
    dsimp only [ψP]
    intro h0
    have heq : Real.exp (-1) = Real.exp (-2 * 1) := sub_eq_zero.mp h0
    linarith [Real.exp_injective heq]
  have hψP_deriv : ∀ y, deriv ψP y = -Real.exp (-y) + 2 * Real.exp (-2 * y) := fun y ↦ by
    have hd1 : HasDerivAt (fun z ↦ Real.exp (-z)) (-Real.exp (-y)) y := by
      simpa using (hasDerivAt_id y).neg.exp
    have hd2 : HasDerivAt (fun z ↦ Real.exp (-2 * z)) (-2 * Real.exp (-2 * y)) y := by
      simpa [mul_comm] using ((hasDerivAt_id y).const_mul (-2)).exp
    exact (hd1.sub hd2).deriv.trans (by ring)
  have hψN_deriv : ∀ z, deriv ψN z = Real.exp z - 2 * Real.exp (2 * z) := fun z ↦ by
    have hd1 : HasDerivAt (fun w ↦ Real.exp w) (Real.exp z) z := Real.hasDerivAt_exp z
    have hd2 : HasDerivAt (fun w ↦ Real.exp (2 * w)) (2 * Real.exp (2 * z)) z := by
      simpa [mul_comm] using ((hasDerivAt_id z).const_mul 2).exp
    exact (hd1.sub hd2).deriv
  have hψP_d0 : deriv ψP 0 = 1 := by rw [hψP_deriv]; simp; norm_num
  have hψN_d0 : deriv ψN 0 = -1 := by rw [hψN_deriv]; simp; norm_num
  have hψP_dderiv : ∀ y, deriv (deriv ψP) y = Real.exp (-y) - 4 * Real.exp (-2 * y) := fun y ↦ by
    rw [show deriv ψP = fun z ↦ -Real.exp (-z) + 2 * Real.exp (-2 * z) from funext hψP_deriv]
    have hd1 : HasDerivAt (fun z : ℝ ↦ -Real.exp (-z)) (Real.exp (-y)) y := by
      have h0 : HasDerivAt (fun z : ℝ ↦ -z) (-1) y := (hasDerivAt_id y).neg
      have h1 : HasDerivAt (fun z : ℝ ↦ -(Real.exp (-z))) (-(Real.exp (-y) * (-1))) y :=
        h0.exp.neg
      exact h1.congr_deriv (by ring)
    have hd2 : HasDerivAt (fun z ↦ 2 * Real.exp (-2 * z)) (-4 * Real.exp (-2 * y)) y := by
      have h0 : HasDerivAt (fun z : ℝ ↦ -2 * z) (-2) y := by
        simpa using (hasDerivAt_id y).const_mul (-2)
      have h1 : HasDerivAt (fun z : ℝ ↦ 2 * Real.exp (-2 * z))
          (2 * (Real.exp (-2 * y) * (-2))) y :=
        h0.exp.const_mul 2
      exact h1.congr_deriv (by ring)
    exact (hd1.add hd2).deriv.trans (by ring)
  have hψN_dderiv : ∀ z, deriv (deriv ψN) z = Real.exp z - 4 * Real.exp (2 * z) := fun z ↦ by
    rw [show deriv ψN = fun w ↦ Real.exp w - 2 * Real.exp (2 * w) from funext hψN_deriv]
    have hd1 : HasDerivAt (fun w ↦ Real.exp w) (Real.exp z) z := Real.hasDerivAt_exp z
    have hd2 : HasDerivAt (fun w ↦ 2 * Real.exp (2 * w)) (4 * Real.exp (2 * z)) z := by
      have h0 : HasDerivAt (fun w : ℝ ↦ 2 * w) 2 z := by
        simpa using (hasDerivAt_id z).const_mul 2
      have h1 : HasDerivAt (fun w : ℝ ↦ 2 * Real.exp (2 * w))
          (2 * (Real.exp (2 * z) * 2)) z :=
        h0.exp.const_mul 2
      exact h1.congr_deriv (by ring)
    exact (hd1.sub hd2).deriv
  let h₀Pos : ℝ → ℝ → ℝ → ℝ := fun t x₁ y ↦ AP t x₁ * ψP y
  let h₀Neg : ℝ → ℝ → ℝ → ℝ := fun t x₁ z ↦ (-AN t x₁) * ψN z
  let B₂₀Pos : ℝ → ℝ → ℝ → ℝ := fun t x₁ y ↦ (cfg.B₂Pos * AP t x₁) * ψP y
  let B₂₀Neg : ℝ → ℝ → ℝ → ℝ := fun t x₁ z ↦ (-(cfg.B₂Neg * AN t x₁)) * ψN z
  let CP : ℝ → ℝ → ℝ := fun t x₁ ↦
    dampedConvectiveOp 1 cfg.v₁Pos
      (dampedConvectiveOp 1 cfg.v₁Pos (liftScalar2D fun s r _ ↦ AP s r)) t (vec3 x₁ 0 0) -
      CBsq * deriv (deriv (AP t)) x₁
  let DP : ℝ → ℝ → ℝ := fun t x₁ ↦ -CBsq * AP t x₁
  let CN : ℝ → ℝ → ℝ := fun t x₁ ↦
    dampedConvectiveOp 1 cfg.v₁Neg
      (dampedConvectiveOp 1 cfg.v₁Neg (liftScalar2D fun s r _ ↦ -AN s r)) t (vec3 x₁ 0 0) -
      CBsq * deriv (deriv fun r ↦ -AN t r) x₁
  let DN : ℝ → ℝ → ℝ := fun t x₁ ↦ -CBsq * (-AN t x₁)
  let K₀Pos : ℝ → ℝ → ℝ → ℝ := fun t x₁ y ↦ CP t x₁ * ψP y + DP t x₁ * deriv (deriv ψP) y
  let K₀Neg : ℝ → ℝ → ℝ → ℝ := fun t x₁ z ↦ CN t x₁ * ψN z + DN t x₁ * deriv (deriv ψN) z
  have hCP_smooth : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry CP) := by
    have h1 := contDiff_infty_dampedConvective_const (γ := 1) (v₁ := cfg.v₁Pos) hAP_smooth
    have h2 : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry fun t x₁ ↦
        CBsq * deriv (deriv (AP t)) x₁) :=
      contDiff_const.mul (contDiff_infty_deriv_x (contDiff_infty_deriv_x hAP_smooth))
    exact h1.sub h2
  have hCN_smooth : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry CN) := by
    have hneg_smooth : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry fun s r ↦ -AN s r) := by
      change ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × ℝ ↦ -Function.uncurry AN p
      exact hAN_smooth.neg
    have h1 := contDiff_infty_dampedConvective_const (γ := 1) (v₁ := cfg.v₁Neg) hneg_smooth
    have h2 : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry fun t x₁ ↦
        CBsq * deriv (deriv fun r ↦ -AN t r) x₁) :=
      contDiff_const.mul (contDiff_infty_deriv_x (contDiff_infty_deriv_x hneg_smooth))
    exact h1.sub h2
  have hCP_supp : ∀ t x₁, |t| > 2 ∨ |x₁| > 2 → CP t x₁ = 0 := fun t x₁ h ↦ by
    dsimp only [CP]
    rw [dampedConvective_const_zero_outside hAP_supp t x₁ h,
      deriv_x_zero_outside_box (deriv_x_zero_outside_box hAP_supp) t x₁ h]
    ring
  have hCN_supp : ∀ t x₁, |t| > 2 ∨ |x₁| > 2 → CN t x₁ = 0 := fun t x₁ h ↦ by
    have hQ_supp : ∀ s r, |s| > 2 ∨ |r| > 2 → -AN s r = 0 := fun s r hs ↦ by
      simp [hAN_supp s r hs]
    dsimp only [CN]
    rw [dampedConvective_const_zero_outside hQ_supp t x₁ h,
      deriv_x_zero_outside_box (deriv_x_zero_outside_box hQ_supp) t x₁ h]
    ring
  have hf₀_reg : TangentialFourierReg f₀ :=
    hasCompactSupport_tangentialFourierReg (hf_smooth.of_le (by simp)) hf_supp
  have hf₀_x_reg : TangentialFourierReg (fun t x₁ ↦ deriv (f₀ t) x₁) :=
    hasCompactSupport_tangentialFourierReg (hfx_smooth.of_le (by simp)) hfx_supp
  have hHP_reg : NormalParametricFourierReg h₀Pos Set.univ :=
    compactSupport2d_normalParametricFourierReg (R := 2) hψP_smooth
      (hAP_smooth.of_le (by simp)) hAP_supp
  have hHN_reg : NormalParametricFourierReg h₀Neg Set.univ :=
    compactSupport2d_normalParametricFourierReg (R := 2) hψN_smooth (hAN_smooth.neg.of_le (by simp))
      fun t x₁ h ↦ by simp [hAN_supp t x₁ h]
  have hBP_reg : NormalParametricFourierReg B₂₀Pos Set.univ :=
    compactSupport2d_normalParametricFourierReg (R := 2) hψP_smooth
      ((contDiff_const.mul hAP_smooth).of_le (by simp))
      fun t x₁ h ↦ by simp [hAP_supp t x₁ h]
  have hBN_reg : NormalParametricFourierReg B₂₀Neg Set.univ :=
    compactSupport2d_normalParametricFourierReg (R := 2) hψN_smooth
      (((contDiff_const.mul hAN_smooth).neg).of_le (by simp))
      fun t x₁ h ↦ by simp [hAN_supp t x₁ h]
  have hHP_conv : ∀ y > (0 : ℝ), TangentialConvectiveReg (fun t x₁ ↦ h₀Pos t x₁ y) :=
    fun y _ ↦ hasCompactSupport_tangentialConvectiveReg (R := 2)
      ((hAP_smooth.mul contDiff_const).of_le (by simp))
      fun t x₁ h ↦ by simp [h₀Pos, hAP_supp t x₁ h]
  have hBP_conv : ∀ y > (0 : ℝ), TangentialConvectiveReg (fun t x₁ ↦ B₂₀Pos t x₁ y) :=
    fun y _ ↦ hasCompactSupport_tangentialConvectiveReg (R := 2)
      (((contDiff_const.mul hAP_smooth).mul contDiff_const).of_le (by simp))
      fun t x₁ h ↦ by simp [B₂₀Pos, hAP_supp t x₁ h]
  have hHN_conv : ∀ x₃ < (0 : ℝ), TangentialConvectiveReg (fun t x₁ ↦ h₀Neg t x₁ x₃) :=
    fun x₃ _ ↦ hasCompactSupport_tangentialConvectiveReg (R := 2)
      ((hAN_smooth.neg.mul contDiff_const).of_le (by simp))
      fun t x₁ h ↦ by simp [h₀Neg, hAN_supp t x₁ h]
  have hBN_conv : ∀ x₃ < (0 : ℝ), TangentialConvectiveReg (fun t x₁ ↦ B₂₀Neg t x₁ x₃) :=
    fun x₃ _ ↦ hasCompactSupport_tangentialConvectiveReg (R := 2)
      ((((contDiff_const.mul hAN_smooth).neg).mul contDiff_const).of_le (by simp))
      fun t x₁ h ↦ by simp [B₂₀Neg, hAN_supp t x₁ h]
  have hHP3 : ∀ y > (0 : ℝ), ContDiff ℝ 3 (Function.uncurry fun t x₁ ↦ h₀Pos t x₁ y) :=
    fun y _ ↦ (hAP_smooth.mul contDiff_const).of_le (by simp)
  have hBP3 : ∀ y > (0 : ℝ), ContDiff ℝ 3 (Function.uncurry fun t x₁ ↦ B₂₀Pos t x₁ y) :=
    fun y _ ↦ ((contDiff_const.mul hAP_smooth).mul contDiff_const).of_le (by simp)
  have hHN3 : ∀ x₃ < (0 : ℝ), ContDiff ℝ 3 (Function.uncurry fun t x₁ ↦ h₀Neg t x₁ x₃) :=
    fun x₃ _ ↦ (hAN_smooth.neg.mul contDiff_const).of_le (by simp)
  have hBN3 : ∀ x₃ < (0 : ℝ), ContDiff ℝ 3 (Function.uncurry fun t x₁ ↦ B₂₀Neg t x₁ x₃) :=
    fun x₃ _ ↦ (((contDiff_const.mul hAN_smooth).neg).mul contDiff_const).of_le (by simp)
  have hdψP_smooth : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv ψP)) :=
    (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hψP_smooth).2).2
  have hdψN_smooth : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv ψN)) :=
    (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hψN_smooth).2).2
  have hK₀Pos_reg : ∀ y, TangentialFourierReg (fun t x₁ ↦ K₀Pos t x₁ y) := fun y ↦
    hasCompactSupport_tangentialFourierReg (R := 2)
      (((hCP_smooth.mul contDiff_const).add ((contDiff_const.mul hAP_smooth).mul
        contDiff_const)).of_le (by simp))
      fun t x₁ h ↦ by simp [K₀Pos, DP, hCP_supp t x₁ h, hAP_supp t x₁ h]
  have hK₀Neg_reg : ∀ y, TangentialFourierReg (fun t x₁ ↦ K₀Neg t x₁ y) := fun y ↦
    hasCompactSupport_tangentialFourierReg (R := 2)
      (((hCN_smooth.mul contDiff_const).add ((contDiff_const.mul hAN_smooth.neg).mul
        contDiff_const)).of_le (by simp))
      fun t x₁ h ↦ by simp [K₀Neg, DN, hCN_supp t x₁ h, hAN_supp t x₁ h]
  have hKP_meas : ∀ y, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K₀Pos p.1 p.2 y) volume := fun y ↦
    (hK₀Pos_reg y).contDiff2.continuous.aestronglyMeasurable
  have hKN_meas : ∀ y, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K₀Neg p.1 p.2 y) volume := fun y ↦
    (hK₀Neg_reg y).contDiff2.continuous.aestronglyMeasurable
  have hKP_cont : ∀ p : ℝ × ℝ, Continuous (K₀Pos p.1 p.2) := fun p ↦
    (continuous_const.mul hψP_smooth.continuous).add
      (continuous_const.mul hdψP_smooth.continuous)
  have hKN_cont : ∀ p : ℝ × ℝ, Continuous (K₀Neg p.1 p.2) := fun p ↦
    (continuous_const.mul hψN_smooth.continuous).add
      (continuous_const.mul hdψN_smooth.continuous)
  have hCP_int : Integrable (fun p : ℝ × ℝ ↦ CP p.1 p.2) volume :=
    hCP_smooth.continuous.integrable_of_hasCompactSupport (boundedSupport_zero_outside_box hCP_supp)
  have hCN_int : Integrable (fun p : ℝ × ℝ ↦ CN p.1 p.2) volume :=
    hCN_smooth.continuous.integrable_of_hasCompactSupport (boundedSupport_zero_outside_box hCN_supp)
  have hAP_int : Integrable (fun p : ℝ × ℝ ↦ AP p.1 p.2) volume :=
    hAP_smooth.continuous.integrable_of_hasCompactSupport (boundedSupport_zero_outside_box hAP_supp)
  have hAN_int : Integrable (fun p : ℝ × ℝ ↦ AN p.1 p.2) volume :=
    hAN_smooth.continuous.integrable_of_hasCompactSupport (boundedSupport_zero_outside_box hAN_supp)
  have hDP_int : Integrable (fun p : ℝ × ℝ ↦ DP p.1 p.2) volume := hAP_int.const_mul (-CBsq)
  have hDN_int : Integrable (fun p : ℝ × ℝ ↦ DN p.1 p.2) volume :=
    (hAN_int.neg).const_mul (-CBsq)
  have hK_local_bound : ∀ {C D : ℝ → ℝ → ℝ} {ψ dψ : ℝ → ℝ},
      Integrable (fun p : ℝ × ℝ ↦ C p.1 p.2) volume →
      Integrable (fun p : ℝ × ℝ ↦ D p.1 p.2) volume →
      Continuous ψ → Continuous dψ →
      ∀ y : ℝ, ∃ s ∈ 𝓝 y, ∃ bound : ℝ × ℝ → ℝ, Integrable bound volume ∧
        ∀ p : ℝ × ℝ, ∀ z ∈ s, ‖C p.1 p.2 * ψ z + D p.1 p.2 * dψ z‖ ≤ bound p := by
    intro C D ψ dψ hCi hDi hψc hdψc y
    obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.continuous_iff.mp hψc y 1 zero_lt_one
    obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.continuous_iff.mp hdψc y 1 zero_lt_one
    refine ⟨Metric.ball y (min δ₁ δ₂), Metric.ball_mem_nhds y (lt_min hδ₁ hδ₂),
      fun p ↦ |C p.1 p.2| * (|ψ y| + 1) + |D p.1 p.2| * (|dψ y| + 1),
      (hCi.abs.mul_const _).add (hDi.abs.mul_const _), fun p z hz ↦ ?_⟩
    have hz₁ : dist z y < δ₁ := (Metric.ball_subset_ball (min_le_left _ _) hz)
    have hz₂ : dist z y < δ₂ := (Metric.ball_subset_ball (min_le_right _ _) hz)
    have hbd₁ : |ψ z| ≤ |ψ y| + 1 := by
      have hd := h₁ z hz₁; rw [Real.dist_eq] at hd
      linarith [abs_sub_abs_le_abs_sub (ψ z) (ψ y)]
    have hbd₂ : |dψ z| ≤ |dψ y| + 1 := by
      have hd := h₂ z hz₂; rw [Real.dist_eq] at hd
      linarith [abs_sub_abs_le_abs_sub (dψ z) (dψ y)]
    rw [Real.norm_eq_abs]
    calc |C p.1 p.2 * ψ z + D p.1 p.2 * dψ z|
        ≤ |C p.1 p.2 * ψ z| + |D p.1 p.2 * dψ z| := abs_add_le _ _
      _ = |C p.1 p.2| * |ψ z| + |D p.1 p.2| * |dψ z| := by rw [abs_mul, abs_mul]
      _ ≤ |C p.1 p.2| * (|ψ y| + 1) + |D p.1 p.2| * (|dψ y| + 1) :=
          add_le_add (mul_le_mul_of_nonneg_left hbd₁ (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hbd₂ (abs_nonneg _))
  have hKP_bound : ∀ y : ℝ, ∃ s ∈ 𝓝 y, ∃ bound : ℝ × ℝ → ℝ,
      Integrable bound volume ∧ ∀ p : ℝ × ℝ, ∀ z ∈ s, ‖K₀Pos p.1 p.2 z‖ ≤ bound p :=
    hK_local_bound hCP_int hDP_int hψP_smooth.continuous hdψP_smooth.continuous
  have hKN_bound : ∀ y : ℝ, ∃ s ∈ 𝓝 y, ∃ bound : ℝ × ℝ → ℝ,
      Integrable bound volume ∧ ∀ p : ℝ × ℝ, ∀ z ∈ s, ‖K₀Neg p.1 p.2 z‖ ≤ bound p :=
    hK_local_bound hCN_int hDN_int hψN_smooth.continuous hdψN_smooth.continuous
  have hdz_hP : ∀ t x₁, deriv (h₀Pos t x₁) 0 = AP t x₁ := fun t x₁ ↦ by
    have hd := ((hψP_smooth.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiable
      one_ne_zero 0).hasDerivAt.const_mul (AP t x₁)
    rw [show deriv (h₀Pos t x₁) 0 = deriv (fun y ↦ AP t x₁ * ψP y) 0 from rfl, hd.deriv,
      hψP_d0, mul_one]
  have hdz_hN : ∀ t x₁, deriv (h₀Neg t x₁) 0 = AN t x₁ := fun t x₁ ↦ by
    have hd := ((hψN_smooth.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiable
      one_ne_zero 0).hasDerivAt.const_mul (-AN t x₁)
    rw [show deriv (h₀Neg t x₁) 0 = deriv (fun z ↦ -AN t x₁ * ψN z) 0 from rfl, hd.deriv,
      hψN_d0]; ring
  have hdz_BP : ∀ t x₁, deriv (B₂₀Pos t x₁) 0 = cfg.B₂Pos * AP t x₁ := fun t x₁ ↦ by
    have hd := ((hψP_smooth.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiable
      one_ne_zero 0).hasDerivAt.const_mul (cfg.B₂Pos * AP t x₁)
    rw [show deriv (B₂₀Pos t x₁) 0 = deriv (fun y ↦ (cfg.B₂Pos * AP t x₁) * ψP y) 0 from rfl,
      hd.deriv, hψP_d0, mul_one]
  have hdz_BN : ∀ t x₁, deriv (B₂₀Neg t x₁) 0 = cfg.B₂Neg * AN t x₁ := fun t x₁ ↦ by
    have hd := ((hψN_smooth.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiable
      one_ne_zero 0).hasDerivAt.const_mul (-(cfg.B₂Neg * AN t x₁))
    rw [show deriv (B₂₀Neg t x₁) 0 =
      deriv (fun z ↦ -(cfg.B₂Neg * AN t x₁) * ψN z) 0 from rfl, hd.deriv, hψN_d0]; ring
  have hFront : ∀ t, SatisfiesDampedFrontEq2D cfg 1 (liftFront1D f₀) t
      (liftScalar2D h₀Pos) (liftScalar2D h₀Neg) (liftScalar2D B₂₀Pos) (liftScalar2D B₂₀Neg) := by
    intro t
    rw [satisfiesDampedFrontEq2D_iff]
    intro x hx
    rw [mem_flatInterface] at hx
    rw [partialDeriv3_liftScalar2D, partialDeriv3_liftScalar2D, partialDeriv3_liftScalar2D,
      partialDeriv3_liftScalar2D, hx, hdz_hP, hdz_hN, hdz_BP, hdz_BN]
    dsimp only
    have hcoefP : cfg.c ^ 2 + cfg.B₂Pos / cfg.ρ₀ * cfg.B₂Pos = CBsq := by
      rw [hCBsq_eq]; ring
    have hcoefN : cfg.c ^ 2 + cfg.B₂Neg / cfg.ρ₀ * cfg.B₂Neg = CBsq := by
      rw [hCBsq_eq_neg]; ring
    have hR_eq : dampedTimeOp 1 (dampedTimeOp 1 (liftFront1D f₀)) t (tangentialProj x) +
        cfg.v₁Pos ^ 2 * tangentialPartial 0 (tangentialPartial 0 (liftFront1D f₀ t))
          (tangentialProj x) = R₀ t (x 0) := by
      have htt_eq : dampedTimeOp 1 (dampedTimeOp 1 (liftFront1D f₀)) t (tangentialProj x) =
          f_tt t (x 0) := by
        have h2 : (fun s ↦ dampedTimeOp 1 (liftFront1D f₀) s (tangentialProj x)) =
            fun s ↦ dampedTimeOp 1 (liftFront1D f₀) s (vec2 (x 0) 0) := by
          ext s; simp [dampedTimeOp_apply, liftFront1D_apply]
        dsimp only [f_tt]
        rw [dampedTimeOp_apply, dampedTimeOp_apply 1 _ t (vec2 (x 0) 0),
          dampedTimeOp_apply 1 (liftFront1D f₀) t (tangentialProj x),
          dampedTimeOp_apply 1 (liftFront1D f₀) t (vec2 (x 0) 0), h2]
        simp
      have hxx_eq : tangentialPartial 0 (tangentialPartial 0 (liftFront1D f₀ t))
          (tangentialProj x) = f_xx t (x 0) := by
        have htp : tangentialPartial 0 (liftFront1D f₀ t) = fun y' ↦ deriv (f₀ t) (y' 0) :=
          funext fun y' ↦ tangentialPartial_zero_liftFront1D f₀ t y'
        have hfn : (fun s ↦ tangentialPartial 0 (liftFront1D f₀ t)
            (tangentialProj x + s • EuclideanSpace.single 0 1)) =
            fun s ↦ deriv (f₀ t) (x 0 + s) := by
          ext s; rw [htp]; simp
        have hfn2 : (fun s ↦ tangentialPartial 0 (liftFront1D f₀ t)
            (vec2 (x 0) 0 + s • EuclideanSpace.single 0 1)) =
            fun s ↦ deriv (f₀ t) (x 0 + s) := by
          ext s; rw [htp]; simp
        dsimp only [f_xx]
        rw [tangentialPartial_def, tangentialPartial_def 0 _ (vec2 (x 0) 0), hfn, hfn2]
      rw [htt_eq, hxx_eq]
    have halg : (1 / 2 : ℝ) * cfg.c ^ 2 * (AP t (x 0) + AN t (x 0)) +
        (1 / 2 : ℝ) * (cfg.B₂Pos / cfg.ρ₀ * (cfg.B₂Pos * AP t (x 0)) +
          cfg.B₂Neg / cfg.ρ₀ * (cfg.B₂Neg * AN t (x 0))) =
        (1 / 2 : ℝ) * (CBsq * AP t (x 0) + CBsq * AN t (x 0)) := by
      calc (1 / 2 : ℝ) * cfg.c ^ 2 * (AP t (x 0) + AN t (x 0)) +
            (1 / 2 : ℝ) * (cfg.B₂Pos / cfg.ρ₀ * (cfg.B₂Pos * AP t (x 0)) +
              cfg.B₂Neg / cfg.ρ₀ * (cfg.B₂Neg * AN t (x 0)))
          = (1 / 2 : ℝ) * ((cfg.c ^ 2 + cfg.B₂Pos / cfg.ρ₀ * cfg.B₂Pos) * AP t (x 0) +
              (cfg.c ^ 2 + cfg.B₂Neg / cfg.ρ₀ * cfg.B₂Neg) * AN t (x 0)) := by ring
        _ = (1 / 2 : ℝ) * (CBsq * AP t (x 0) + CBsq * AN t (x 0)) := by rw [hcoefP, hcoefN]
    rw [add_assoc, hR_eq, halg]
    dsimp only [AP, AN]
    field_simp [hCBsq_pos.ne']
    ring
  have hbulk : ∀ (v₁ B₂ : ℝ) (Q C D : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry Q) → ContDiff ℝ (⊤ : ℕ∞) ψ →
      (∀ t x₁, C t x₁ = dampedConvectiveOp 1 v₁ (dampedConvectiveOp 1 v₁
        (liftScalar2D fun s r _ ↦ Q s r)) t (vec3 x₁ 0 0) - CBsq * deriv (deriv (Q t)) x₁) →
      (∀ t x₁, D t x₁ = -CBsq * Q t x₁) →
      cfg.c ^ 2 + (B₂ / cfg.ρ₀) * B₂ = CBsq →
      ∀ (t : ℝ) (x : E3),
        let hF := liftScalar2D fun s r z ↦ Q s r * ψ z
        let BF := liftScalar2D fun s r z ↦ (B₂ * Q s r) * ψ z
        let KF := liftScalar2D fun s r z ↦ C s r * ψ z + D s r * deriv (deriv ψ) z
        dampedConvectiveOp 1 v₁ (dampedConvectiveOp 1 v₁ hF) t x -
          cfg.c ^ 2 * spatialLaplacian_xz (hF t) x -
          (B₂ / cfg.ρ₀) * spatialLaplacian_xz (BF t) x = KF t x ∧
        dampedConvectiveOp 1 v₁ (dampedConvectiveOp 1 v₁ BF) t x -
          B₂ * dampedConvectiveOp 1 v₁ (dampedConvectiveOp 1 v₁ hF) t x = 0 := by
    intro v₁ B₂ Q C D ψ hQ_sm hψ_sm hC_def hD_def hcoef t x hF BF KF
    have hind : ∀ s y, dampedConvectiveOp 1 v₁ hF s y =
        dampedConvectiveOp 1 v₁ hF s (vec3 (y 0) 0 (y 2)) := fun s y ↦ by
      simp [dampedConvectiveOp_apply, linearConvectiveOp_apply, hF, liftScalar2D_apply,
        partialDeriv_zero_liftScalar2D]
    have hdc_h : dampedConvectiveOp 1 v₁ (dampedConvectiveOp 1 v₁ hF) t x =
        dampedConvectiveOp 1 v₁ (dampedConvectiveOp 1 v₁
          (liftScalar2D fun s r _ ↦ Q s r)) t (vec3 (x 0) 0 0) * ψ (x 2) := by
      have hind2 : dampedConvectiveOp 1 v₁ (dampedConvectiveOp 1 v₁ hF) t x =
          dampedConvectiveOp 1 v₁ (dampedConvectiveOp 1 v₁ hF) t (vec3 (x 0) 0 (x 2)) := by
        have h1 : deriv (fun s ↦ dampedConvectiveOp 1 v₁ hF s x) t =
            deriv (fun s ↦ dampedConvectiveOp 1 v₁ hF s (vec3 (x 0) 0 (x 2))) t := by
          congr 1; ext s; exact hind s x
        have h2 : partialDeriv 0 (dampedConvectiveOp 1 v₁ hF t) x =
            partialDeriv 0 (dampedConvectiveOp 1 v₁ hF t) (vec3 (x 0) 0 (x 2)) := by
          rw [partialDeriv_def, partialDeriv_def]
          congr 1; ext s
          rw [hind t (x + s • EuclideanSpace.single 0 1),
            hind t (vec3 (x 0) 0 (x 2) + s • EuclideanSpace.single 0 1)]
          simp
        rw [dampedConvectiveOp_apply, linearConvectiveOp_apply, smul_eq_mul, h1, h2, hind t x,
          dampedConvectiveOp_apply 1 v₁ (dampedConvectiveOp 1 v₁ hF) t (vec3 (x 0) 0 (x 2)),
          linearConvectiveOp_apply, smul_eq_mul]
      rw [hind2]
      exact product_dampedConvectiveOp_iter2 1 v₁ Q ψ (hQ_sm.of_le (by simp)) t (x 0) (x 2)
    have hdc_B : dampedConvectiveOp 1 v₁ (dampedConvectiveOp 1 v₁ BF) t x =
        B₂ * dampedConvectiveOp 1 v₁ (dampedConvectiveOp 1 v₁ hF) t x := by
      have hB_eq : (BF : ℝ → E3 → ℝ) = fun s y ↦ B₂ * hF s y := by
        ext s y; simp [BF, hF, liftScalar2D_apply, mul_assoc]
      rw [hB_eq, dampedConvectiveOp_iter2_const_mul]
    have hlap_h : spatialLaplacian_xz (hF t) x =
        deriv (deriv (Q t)) (x 0) * ψ (x 2) + Q t (x 0) * deriv (deriv ψ) (x 2) := by
      have hlap_ind : spatialLaplacian_xz (hF t) x =
          spatialLaplacian_xz (hF t) (vec3 (x 0) 0 (x 2)) := by
        have hp0_eq : ∀ y : E3, partialDeriv 0 (hF t) y =
            partialDeriv 0 (hF t) (vec3 (y 0) 0 (y 2)) := fun y ↦ by
          simp [hF, partialDeriv_zero_liftScalar2D]
        have hp2_eq : ∀ y : E3, partialDeriv 2 (hF t) y =
            partialDeriv 2 (hF t) (vec3 (y 0) 0 (y 2)) := fun y ↦ by
          simp [hF, partialDeriv_two_liftScalar2D]
        rw [spatialLaplacian_xz_apply, spatialLaplacian_xz_apply, partialDeriv_def,
          partialDeriv_def, partialDeriv_def, partialDeriv_def]
        congr 1
        · congr 1; ext s
          rw [hp0_eq (x + s • EuclideanSpace.single 0 1),
            hp0_eq (vec3 (x 0) 0 (x 2) + s • EuclideanSpace.single 0 1)]
          simp
        · congr 1; ext s
          rw [hp2_eq (x + s • EuclideanSpace.single 2 1),
            hp2_eq (vec3 (x 0) 0 (x 2) + s • EuclideanSpace.single 2 1)]
          simp
      rw [hlap_ind]
      exact product_spatialLaplacian_xz Q ψ (hQ_sm.of_le (by simp))
        (hψ_sm.of_le (by simp)) t (x 0) (x 2)
    have hlap_B : spatialLaplacian_xz (BF t) x = B₂ * spatialLaplacian_xz (hF t) x := by
      have hB_eq : BF t = fun y ↦ B₂ * hF t y := by
        ext y; simp [BF, hF, liftScalar2D_apply, mul_assoc]
      have h0 : partialDeriv 0 (fun y ↦ B₂ * hF t y) = fun y ↦ B₂ * partialDeriv 0 (hF t) y :=
        funext fun y ↦ by
          rw [partialDeriv_def, partialDeriv_def]
          exact deriv_const_mul_real B₂ _ 0
      have h2 : partialDeriv 2 (fun y ↦ B₂ * hF t y) = fun y ↦ B₂ * partialDeriv 2 (hF t) y :=
        funext fun y ↦ by
          rw [partialDeriv_def, partialDeriv_def]
          exact deriv_const_mul_real B₂ _ 0
      rw [hB_eq, spatialLaplacian_xz_apply, spatialLaplacian_xz_apply, h0, h2,
        partialDeriv_def, partialDeriv_def, partialDeriv_def, partialDeriv_def,
        deriv_const_mul_real, deriv_const_mul_real]
      ring
    refine ⟨?_, ?_⟩
    · rw [hdc_h, hlap_B, hlap_h]
      simp only [KF, liftScalar2D_apply]
      rw [hC_def t (x 0), hD_def t (x 0)]
      linear_combination (-(deriv (deriv (Q t)) (x 0) * ψ (x 2) +
        Q t (x 0) * deriv (deriv ψ) (x 2))) * hcoef
    · rw [hdc_B, sub_self]
  have hWJ : IsDampedWaveJump2D cfg 1 Set.univ (liftFront1D f₀)
      (liftScalar2D h₀Pos) (liftScalar2D h₀Neg) (liftScalar2D B₂₀Pos) (liftScalar2D B₂₀Neg)
      (liftScalar2D K₀Pos) (liftScalar2D K₀Neg) := by
    rw [isDampedWaveJump2D_iff]
    refine ⟨fun t _ x _ ↦ ?_, fun t _ x _ ↦ ?_, fun t _ x hx ↦ ?_⟩
    · exact hbulk cfg.v₁Pos cfg.B₂Pos AP CP DP ψP hAP_smooth hψP_smooth
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (by rw [hCBsq_eq]; ring) t x
    · have hAN_neg_sm : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry fun s r ↦ -AN s r) := by
        change ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × ℝ ↦ -Function.uncurry AN p
        exact hAN_smooth.neg
      have h := hbulk cfg.v₁Neg cfg.B₂Neg (fun s r ↦ -AN s r) CN DN ψN hAN_neg_sm hψN_smooth
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (by rw [hCBsq_eq_neg]; ring) t x
      simpa [h₀Neg, B₂₀Neg, K₀Neg, mul_assoc] using h
    · rw [mem_flatInterface] at hx
      rw [interfaceJump_apply, interfaceJump_apply, partialDeriv3_liftScalar2D,
        partialDeriv3_liftScalar2D, partialDeriv3_liftScalar2D, partialDeriv3_liftScalar2D]
      constructor
      · simp only [liftScalar2D_apply, h₀Pos, h₀Neg, B₂₀Pos, B₂₀Neg]
        rw [hx, hψP_zero, hψN_zero]
        ring
      · rw [hx, hdz_hP, hdz_hN, hdz_BP, hdz_BN]
        have hproj : (tangentialProj x) 0 = x 0 := by simp
        have hS_at : dampedTimeOp 1 (fun s y' ↦ tangentialPartial 0 (liftFront1D f₀ s) y') t
            (tangentialProj x) = S₀ t (x 0) := by
          have h1 : (fun s ↦ tangentialPartial 0 (liftFront1D f₀ s) (tangentialProj x)) =
              fun s ↦ deriv (f₀ s) (x 0) := by
            ext s; simp [tangentialPartial_zero_liftFront1D]
          rw [dampedTimeOp_apply, h1]
          simp [S₀, dampedTimeOp_apply, tangentialPartial_zero_liftFront1D]
        rw [hS_at]
        have hcoefP : cfg.c ^ 2 + cfg.ρ₀⁻¹ * cfg.B₂Pos * cfg.B₂Pos = CBsq := by
          rw [hCBsq_eq]; ring
        have hcoefN : cfg.c ^ 2 + cfg.ρ₀⁻¹ * cfg.B₂Neg * cfg.B₂Neg = CBsq := by
          rw [hCBsq_eq_neg]; ring
        have halg : (cfg.c ^ 2 * AP t (x 0) + cfg.ρ₀⁻¹ * cfg.B₂Pos * (cfg.B₂Pos * AP t (x 0))) -
            (cfg.c ^ 2 * AN t (x 0) + cfg.ρ₀⁻¹ * cfg.B₂Neg * (cfg.B₂Neg * AN t (x 0))) =
            CBsq * AP t (x 0) - CBsq * AN t (x 0) := by
          calc (cfg.c ^ 2 * AP t (x 0) + cfg.ρ₀⁻¹ * cfg.B₂Pos * (cfg.B₂Pos * AP t (x 0))) -
                (cfg.c ^ 2 * AN t (x 0) + cfg.ρ₀⁻¹ * cfg.B₂Neg * (cfg.B₂Neg * AN t (x 0)))
              = (cfg.c ^ 2 + cfg.ρ₀⁻¹ * cfg.B₂Pos * cfg.B₂Pos) * AP t (x 0) -
                  (cfg.c ^ 2 + cfg.ρ₀⁻¹ * cfg.B₂Neg * cfg.B₂Neg) * AN t (x 0) := by ring
            _ = CBsq * AP t (x 0) - CBsq * AN t (x 0) := by rw [hcoefP, hcoefN]
        rw [halg]
        dsimp only [AP, AN]
        field_simp [hCBsq_pos.ne']
        ring
  have hdecay : ∀ δ η,
      Tendsto (fun y : ℝ ↦ tangentialFourier2D (fun t x₁ ↦ (h₀Pos t x₁ y : ℂ)) δ η) atTop (𝓝 0) ∧
      Tendsto (fun y : ℝ ↦ tangentialFourier2D (fun t x₁ ↦ (h₀Neg t x₁ (-y) : ℂ)) δ η)
        atTop (𝓝 0) ∧
      Tendsto (fun y : ℝ ↦ tangentialFourier2D (fun t x₁ ↦ (K₀Pos t x₁ y : ℂ)) δ η) atTop (𝓝 0) ∧
      Tendsto (fun y : ℝ ↦ tangentialFourier2D (fun t x₁ ↦ (K₀Neg t x₁ (-y) : ℂ)) δ η)
        atTop (𝓝 0) := by
    intro δ η
    have hψP_lim : Tendsto ψP atTop (𝓝 0) := by
      have heq : ψP = fun y : ℝ ↦ Real.exp (-1 * y) - Real.exp (-2 * y) := by
        ext y; simp [ψP]
      rw [heq]
      simpa using (exp_decay_tendsto_atTop zero_lt_one).sub
        (exp_decay_tendsto_atTop (zero_lt_two : (0 : ℝ) < 2))
    have hdψP_lim : Tendsto (deriv (deriv ψP)) atTop (𝓝 0) := by
      rw [show deriv (deriv ψP) = fun y ↦ Real.exp (-1 * y) - 4 * Real.exp (-2 * y) from
        funext fun y ↦ by rw [hψP_dderiv y]; simp]
      simpa using (exp_decay_tendsto_atTop zero_lt_one).sub
        ((exp_decay_tendsto_atTop (zero_lt_two : (0 : ℝ) < 2)).const_mul 4)
    have hψN_lim : Tendsto (fun y ↦ ψN (-y)) atTop (𝓝 0) := by
      have heq : (fun y ↦ ψN (-y)) = ψP := funext fun y ↦ by simp [ψN, ψP]
      rw [heq]; exact hψP_lim
    have hdψN_lim : Tendsto (fun y ↦ deriv (deriv ψN) (-y)) atTop (𝓝 0) := by
      have heq : (fun y ↦ deriv (deriv ψN) (-y)) =
          fun y ↦ Real.exp (-1 * y) - 4 * Real.exp (-2 * y) :=
        funext fun y ↦ by rw [hψN_dderiv (-y)]; simp
      rw [heq]
      simpa using (exp_decay_tendsto_atTop zero_lt_one).sub
        ((exp_decay_tendsto_atTop (zero_lt_two : (0 : ℝ) < 2)).const_mul 4)
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp_rw [show ∀ y, tangentialFourier2D (fun t x₁ ↦ (h₀Pos t x₁ y : ℂ)) δ η =
        (ψP y : ℂ) * tangentialFourier2D (fun t x₁ ↦ (AP t x₁ : ℂ)) δ η from
        fun y ↦ product_tangentialFourier2D AP ψP hAP_int δ η y]
      simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hψP_lim).mul_const _
    · have hhN_eq : ∀ y, tangentialFourier2D (fun t x₁ ↦ (h₀Neg t x₁ (-y) : ℂ)) δ η =
          (ψN (-y) : ℂ) * tangentialFourier2D (fun t x₁ ↦ ((-AN t x₁ : ℝ) : ℂ)) δ η :=
        fun y ↦ product_tangentialFourier2D (fun s r ↦ -AN s r) ψN hAN_int.neg δ η (-y)
      simp_rw [hhN_eq]
      simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hψN_lim).mul_const _
    · have hK_eq : ∀ y, tangentialFourier2D (fun t x₁ ↦ (K₀Pos t x₁ y : ℂ)) δ η =
          (ψP y : ℂ) * tangentialFourier2D (fun t x₁ ↦ (CP t x₁ : ℂ)) δ η +
            ((deriv (deriv ψP) y : ℝ) : ℂ) *
              tangentialFourier2D (fun t x₁ ↦ (DP t x₁ : ℂ)) δ η := by
        intro y
        have h1 : (fun t x₁ ↦ (K₀Pos t x₁ y : ℂ)) = fun t x₁ ↦
            ((ψP y * CP t x₁ + deriv (deriv ψP) y * DP t x₁ : ℝ) : ℂ) := by
          ext t x₁; simp [K₀Pos]; ring
        rw [h1, tangentialFourier2D_linear_comb (ψP y) (deriv (deriv ψP) y) hCP_int hDP_int δ η]
      simp_rw [hK_eq]
      simpa using ((Complex.continuous_ofReal.continuousAt.tendsto.comp hψP_lim).mul_const _).add
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp hdψP_lim).mul_const _)
    · have hK_eq : ∀ y, tangentialFourier2D (fun t x₁ ↦ (K₀Neg t x₁ (-y) : ℂ)) δ η =
          (ψN (-y) : ℂ) * tangentialFourier2D (fun t x₁ ↦ (CN t x₁ : ℂ)) δ η +
            ((deriv (deriv ψN) (-y) : ℝ) : ℂ) *
              tangentialFourier2D (fun t x₁ ↦ (DN t x₁ : ℂ)) δ η := by
        intro y
        have h1 : (fun t x₁ ↦ (K₀Neg t x₁ (-y) : ℂ)) = fun t x₁ ↦
            ((ψN (-y) * CN t x₁ + deriv (deriv ψN) (-y) * DN t x₁ : ℝ) : ℂ) := by
          ext t x₁; simp [K₀Neg]; ring
        rw [h1, tangentialFourier2D_linear_comb (ψN (-y)) (deriv (deriv ψN) (-y))
          hCN_int hDN_int δ η]
      simp_rw [hK_eq]
      simpa using ((Complex.continuous_ofReal.continuousAt.tendsto.comp hψN_lim).mul_const _).add
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp hdψN_lim).mul_const _)
  have hhP_c2 : ∀ δ η, ContDiff ℝ 2 fun y ↦
      tangentialFourier2D (fun t x₁ ↦ (h₀Pos t x₁ y : ℂ)) δ η := fun δ η ↦ by
    have heq : (fun y ↦ tangentialFourier2D (fun t x₁ ↦ (h₀Pos t x₁ y : ℂ)) δ η) =
        fun y ↦ (ψP y : ℂ) * tangentialFourier2D (fun t x₁ ↦ (AP t x₁ : ℂ)) δ η :=
      funext fun y ↦ product_tangentialFourier2D AP ψP hAP_int δ η y
    rw [heq]
    exact (Complex.ofRealCLM.contDiff.comp (hψP_smooth.of_le (by simp))).mul contDiff_const
  have hhN_c2 : ∀ δ η, ContDiff ℝ 2 fun y ↦
      tangentialFourier2D (fun t x₁ ↦ (h₀Neg t x₁ y : ℂ)) δ η := fun δ η ↦ by
    have heq : (fun y ↦ tangentialFourier2D (fun t x₁ ↦ (h₀Neg t x₁ y : ℂ)) δ η) =
        fun y ↦ (ψN y : ℂ) * tangentialFourier2D (fun t x₁ ↦ ((-AN t x₁ : ℝ) : ℂ)) δ η :=
      funext fun y ↦ product_tangentialFourier2D (fun s r ↦ -AN s r) ψN hAN_int.neg δ η y
    rw [heq]
    exact (Complex.ofRealCLM.contDiff.comp (hψN_smooth.of_le (by simp))).mul contDiff_const
  have hKP_c : ∀ δ η, Continuous fun y ↦
      tangentialFourier2D (fun t x₁ ↦ (K₀Pos t x₁ y : ℂ)) δ η := fun δ η ↦ by
    have hK_eq : (fun y ↦ tangentialFourier2D (fun t x₁ ↦ (K₀Pos t x₁ y : ℂ)) δ η) =
        fun y ↦ (ψP y : ℂ) * tangentialFourier2D (fun t x₁ ↦ (CP t x₁ : ℂ)) δ η +
          ((deriv (deriv ψP) y : ℝ) : ℂ) *
            tangentialFourier2D (fun t x₁ ↦ (DP t x₁ : ℂ)) δ η := by
      ext y
      have h1 : (fun t x₁ ↦ (K₀Pos t x₁ y : ℂ)) = fun t x₁ ↦
          ((ψP y * CP t x₁ + deriv (deriv ψP) y * DP t x₁ : ℝ) : ℂ) := by
        ext t x₁; simp [K₀Pos]; ring
      rw [h1, tangentialFourier2D_linear_comb (ψP y) (deriv (deriv ψP) y) hCP_int hDP_int δ η]
    rw [hK_eq]
    exact ((Complex.continuous_ofReal.comp hψP_smooth.continuous).mul continuous_const).add
      ((Complex.continuous_ofReal.comp hdψP_smooth.continuous).mul continuous_const)
  have hKN_c : ∀ δ η, Continuous fun y ↦
      tangentialFourier2D (fun t x₁ ↦ (K₀Neg t x₁ y : ℂ)) δ η := fun δ η ↦ by
    have hK_eq : (fun y ↦ tangentialFourier2D (fun t x₁ ↦ (K₀Neg t x₁ y : ℂ)) δ η) =
        fun y ↦ (ψN y : ℂ) * tangentialFourier2D (fun t x₁ ↦ (CN t x₁ : ℂ)) δ η +
          ((deriv (deriv ψN) y : ℝ) : ℂ) *
            tangentialFourier2D (fun t x₁ ↦ (DN t x₁ : ℂ)) δ η := by
      ext y
      have h1 : (fun t x₁ ↦ (K₀Neg t x₁ y : ℂ)) = fun t x₁ ↦
          ((ψN y * CN t x₁ + deriv (deriv ψN) y * DN t x₁ : ℝ) : ℂ) := by
        ext t x₁; simp [K₀Neg]; ring
      rw [h1, tangentialFourier2D_linear_comb (ψN y) (deriv (deriv ψN) y) hCN_int hDN_int δ η]
    rw [hK_eq]
    exact ((Complex.continuous_ofReal.comp hψN_smooth.continuous).mul continuous_const).add
      ((Complex.continuous_ofReal.comp hdψN_smooth.continuous).mul continuous_const)
  have h42 : ∀ (δ η : ℝ),
      IsFourierWaveJump cfg ((1 : ℂ) + I * (δ : ℂ)) η
        (tangentialFourier2D (fun t x₁ ↦ (f₀ t x₁ : ℂ)) δ η)
        (fun y ↦ tangentialFourier2D (fun t x₁ ↦ (h₀Pos t x₁ y : ℂ)) δ η)
        (fun y ↦ tangentialFourier2D (fun t x₁ ↦ (h₀Neg t x₁ y : ℂ)) δ η)
        (fun y ↦ tangentialFourier2D (fun t x₁ ↦ (B₂₀Pos t x₁ y : ℂ)) δ η)
        (fun y ↦ tangentialFourier2D (fun t x₁ ↦ (B₂₀Neg t x₁ y : ℂ)) δ η)
        (fun y ↦ tangentialFourier2D (fun t x₁ ↦ (K₀Pos t x₁ y : ℂ)) δ η)
        (fun y ↦ tangentialFourier2D (fun t x₁ ↦ (K₀Neg t x₁ y : ℂ)) δ η) := fun δ η ↦
    fourierWaveJump_of_damped cfg 1 hf₀_reg hf₀_x_reg hHP_reg hHN_reg hBP_reg hBN_reg
      hHP_conv hBP_conv hHN_conv hBN_conv hHP3 hBP3 hHN3 hBN3 hWJ δ η
  have hBP_c2 : ∀ δ η, ContDiff ℝ 2 fun y ↦
      tangentialFourier2D (fun t x₁ ↦ (B₂₀Pos t x₁ y : ℂ)) δ η := fun δ η ↦ by
    have heq : (fun y ↦ tangentialFourier2D (fun t x₁ ↦ (B₂₀Pos t x₁ y : ℂ)) δ η) =
        fun y ↦ (cfg.B₂Pos : ℂ) * tangentialFourier2D (fun t x₁ ↦ (h₀Pos t x₁ y : ℂ)) δ η := by
      ext y
      have hfn : (fun t x₁ ↦ (B₂₀Pos t x₁ y : ℂ)) =
          fun t x₁ ↦ ((cfg.B₂Pos * h₀Pos t x₁ y : ℝ) : ℂ) := by
        ext t x₁; simp [B₂₀Pos, h₀Pos]; ring
      rw [hfn, tangentialFourier2D_const_mul cfg.B₂Pos (hHP_reg.tanReg y (Set.mem_univ y)).int_u]
    rw [heq]; exact contDiff_const.mul (hhP_c2 δ η)
  have hBN_c2 : ∀ δ η, ContDiff ℝ 2 fun y ↦
      tangentialFourier2D (fun t x₁ ↦ (B₂₀Neg t x₁ y : ℂ)) δ η := fun δ η ↦ by
    have heq : (fun y ↦ tangentialFourier2D (fun t x₁ ↦ (B₂₀Neg t x₁ y : ℂ)) δ η) =
        fun y ↦ (cfg.B₂Neg : ℂ) * tangentialFourier2D (fun t x₁ ↦ (h₀Neg t x₁ y : ℂ)) δ η := by
      ext y
      have hfn : (fun t x₁ ↦ (B₂₀Neg t x₁ y : ℂ)) =
          fun t x₁ ↦ ((cfg.B₂Neg * h₀Neg t x₁ y : ℝ) : ℂ) := by
        ext t x₁; simp [B₂₀Neg, h₀Neg]; ring
      rw [hfn, tangentialFourier2D_const_mul cfg.B₂Neg (hHN_reg.tanReg y (Set.mem_univ y)).int_u]
    rw [heq]; exact contDiff_const.mul (hhN_c2 δ η)
  have h21 : ∀ (δ η : ℝ),
      let τ : ℂ := (1 : ℂ) + I * (δ : ℂ)
      let fHat : ℂ := tangentialFourier2D (fun t x₁ ↦ (f₀ t x₁ : ℂ)) δ η
      let KHatPos : ℝ → ℂ := fun y ↦ tangentialFourier2D (fun t x₁ ↦ (K₀Pos t x₁ y : ℂ)) δ η
      let KHatNeg : ℝ → ℂ := fun y ↦ tangentialFourier2D (fun t x₁ ↦ (K₀Neg t x₁ y : ℂ)) δ η
      frontSymbol cfg τ η * fHat + (cfg.magnetoAcousticSpeed : ℂ) ^ 2 *
        ((muPlus cfg τ η * muMinus cfg τ η) / (muPlus cfg τ η + muMinus cfg τ η)) *
        normalModeForcingW cfg τ η KHatPos KHatNeg = 0 := fun δ η ↦
    (spacetime_theorem2_1 cfg zero_lt_one hf₀_reg hf₀_x_reg hHP_reg hHN_reg hBP_reg hBN_reg
      hHP_conv hBP_conv hHN_conv hBN_conv hHP3 hBP3 hHN3 hBN3 hKP_meas hKN_meas hKP_cont hKN_cont
      hKP_bound hKN_bound hFront hWJ δ η
      (hdecay δ η).1 (hdecay δ η).2.1 (hdecay δ η).2.2.1 (hdecay δ η).2.2.2).2
  have hFront4 : ∀ (δ η : ℝ),
      SatisfiesFourierFrontEq cfg ((1 : ℂ) + I * (δ : ℂ)) η
        (tangentialFourier2D (fun t x₁ ↦ (f₀ t x₁ : ℂ)) δ η)
        (fun y ↦ tangentialFourier2D (fun t x₁ ↦ (h₀Pos t x₁ y : ℂ)) δ η)
        (fun y ↦ tangentialFourier2D (fun t x₁ ↦ (h₀Neg t x₁ y : ℂ)) δ η)
        (fun y ↦ tangentialFourier2D (fun t x₁ ↦ (B₂₀Pos t x₁ y : ℂ)) δ η)
        (fun y ↦ tangentialFourier2D (fun t x₁ ↦ (B₂₀Neg t x₁ y : ℂ)) δ η) := fun δ η ↦
    fourierFrontEq_of_damped cfg 1 hf₀_reg hHP_reg hHN_reg hBP_reg hBN_reg hFront δ η
  have h414 : ∀ (δ η : ℝ),
      let τ : ℂ := (1 : ℂ) + I * (δ : ℂ)
      let fHat : ℂ := tangentialFourier2D (fun t x₁ ↦ (f₀ t x₁ : ℂ)) δ η
      let hHatPos : ℝ → ℂ := fun y ↦ tangentialFourier2D (fun t x₁ ↦ (h₀Pos t x₁ y : ℂ)) δ η
      let hHatNeg : ℝ → ℂ := fun y ↦ tangentialFourier2D (fun t x₁ ↦ (h₀Neg t x₁ y : ℂ)) δ η
      let KHatPos : ℝ → ℂ := fun y ↦ tangentialFourier2D (fun t x₁ ↦ (K₀Pos t x₁ y : ℂ)) δ η
      let KHatNeg : ℝ → ℂ := fun y ↦ tangentialFourier2D (fun t x₁ ↦ (K₀Neg t x₁ y : ℂ)) δ η
      (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * deriv hHatPos 0 +
        (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * deriv hHatNeg 0 =
        -4 * I * τ * (η : ℂ) * fHat * (cfg.v₁Pos : ℂ) *
            ((muPlus cfg τ η - muMinus cfg τ η) / (muPlus cfg τ η + muMinus cfg τ η)) +
          2 * (cfg.magnetoAcousticSpeed : ℂ) ^ 2 *
            ((muPlus cfg τ η * muMinus cfg τ η) / (muPlus cfg τ η + muMinus cfg τ η)) *
            normalModeForcingW cfg τ η KHatPos KHatNeg := by
    intro δ η
    have hτ : 0 < ((1 : ℂ) + I * (δ : ℂ)).re := by simp
    obtain ⟨_, hRedJump⟩ := reducedFourier_of_fourierWaveJump cfg hτ
      ((hhP_c2 δ η).of_le one_le_two) ((hhN_c2 δ η).of_le one_le_two)
      ((hBP_c2 δ η).of_le one_le_two) ((hBN_c2 δ η).of_le one_le_two) (hFront4 δ η) (h42 δ η)
    have hSys := satisfiesBoundarySystem413_of_reducedHelmholtzJump cfg hτ
      (hhP_c2 δ η) (hhN_c2 δ η) (hKP_c δ η) (hKN_c δ η) hRedJump
      (hdecay δ η).1 (hdecay δ η).2.1 (hdecay δ η).2.2.1 (hdecay δ η).2.2.2
    exact boundarySystem413_normal_deriv_sum cfg hτ hSys
  have hfHat_nz : tangentialFourier2D (fun t x₁ ↦ (f₀ t x₁ : ℂ)) 0 0 ≠ 0 := by
    simpa [tangentialFourier2D_apply, f₀] using hb2_nz
  have hS_00_zero : tangentialFourier2D (fun t x₁ ↦ (S₀ t x₁ : ℂ)) 0 0 = 0 := by
    have h := tangentialFourier2D_dampedTimeOp_deriv_x 1 hf₀_reg hf₀_x_reg 0 0
    simpa [S₀] using h
  have hR_00_eq : tangentialFourier2D (fun t x₁ ↦ (R₀ t x₁ : ℂ)) 0 0 =
      tangentialFourier2D (fun t x₁ ↦ (f₀ t x₁ : ℂ)) 0 0 := by
    have h1 := tangentialFourier2D_dampedTimeOp_iter2 1 hf₀_reg 0 0
    have h2 := tangentialFourier2D_tangentialPartial0_iter2 hf₀_reg 0 0
    have hftt_int : Integrable (fun p : ℝ × ℝ ↦ f_tt p.1 p.2) volume :=
      hftt_smooth.continuous.integrable_of_hasCompactSupport
        (boundedSupport_zero_outside_box hftt_supp)
    have hfxx_int : Integrable (fun p : ℝ × ℝ ↦ f_xx p.1 p.2) volume :=
      hfxx_smooth.continuous.integrable_of_hasCompactSupport
        (boundedSupport_zero_outside_box hfxx_supp)
    rw [show tangentialFourier2D (fun t x₁ ↦ (R₀ t x₁ : ℂ)) 0 0 =
        tangentialFourier2D (fun t x₁ ↦ ((1 * f_tt t x₁ + cfg.v₁Pos ^ 2 * f_xx t x₁ : ℝ) : ℂ))
          0 0 from by congr 1; ext t x₁; simp [R₀]]
    rw [tangentialFourier2D_linear_comb 1 (cfg.v₁Pos ^ 2) hftt_int hfxx_int 0 0]
    change (1 : ℂ) * tangentialFourier2D (fun t x₁ ↦
        ((dampedTimeOp 1 (dampedTimeOp 1 (liftFront1D f₀)) t (vec2 x₁ 0) : ℝ) : ℂ)) 0 0 +
      ((cfg.v₁Pos ^ 2 : ℝ) : ℂ) * tangentialFourier2D (fun t x₁ ↦
        ((tangentialPartial 0 (tangentialPartial 0 (liftFront1D f₀ t))
          (vec2 x₁ 0) : ℝ) : ℂ)) 0 0 = _
    rw [h1, h2]
    simp
  have hAP_00 : tangentialFourier2D (fun t x₁ ↦ (AP t x₁ : ℂ)) 0 0 =
      -(CBsq : ℂ)⁻¹ * tangentialFourier2D (fun t x₁ ↦ (f₀ t x₁ : ℂ)) 0 0 := by
    have heq : (fun t x₁ ↦ (AP t x₁ : ℂ)) = fun t x₁ ↦
        ((-CBsq⁻¹ * R₀ t x₁ + (-2 * cfg.v₁Pos / CBsq) * S₀ t x₁ : ℝ) : ℂ) := by
      ext t x₁; simp [AP]; ring
    have hR_int : Integrable (fun p : ℝ × ℝ ↦ R₀ p.1 p.2) volume :=
      hR_smooth.continuous.integrable_of_hasCompactSupport (boundedSupport_zero_outside_box hR_supp)
    have hS_int : Integrable (fun p : ℝ × ℝ ↦ S₀ p.1 p.2) volume :=
      hS_smooth.continuous.integrable_of_hasCompactSupport (boundedSupport_zero_outside_box hS_supp)
    rw [heq, tangentialFourier2D_linear_comb (-CBsq⁻¹) (-2 * cfg.v₁Pos / CBsq) hR_int hS_int 0 0,
      hR_00_eq, hS_00_zero, mul_zero, add_zero]
    push_cast; ring
  have hhPos_eval_one : tangentialFourier2D (fun t x₁ ↦ (h₀Pos t x₁ 1 : ℂ)) 0 0 ≠ 0 := by
    rw [product_tangentialFourier2D AP ψP hAP_int 0 0 1, hAP_00]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hψP_one)
      (mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (Complex.ofReal_ne_zero.mpr hCBsq_pos.ne')))
        hfHat_nz)
  have hBP_rel : ∀ δ η y, tangentialFourier2D (fun t x₁ ↦ (B₂₀Pos t x₁ y : ℂ)) δ η =
      (cfg.B₂Pos : ℂ) * tangentialFourier2D (fun t x₁ ↦ (h₀Pos t x₁ y : ℂ)) δ η := by
    intro δ η y
    have hfn : (fun t x₁ ↦ (B₂₀Pos t x₁ y : ℂ)) =
        fun t x₁ ↦ ((cfg.B₂Pos * h₀Pos t x₁ y : ℝ) : ℂ) := by
      ext t x₁; simp [B₂₀Pos, h₀Pos]; ring
    rw [hfn, tangentialFourier2D_const_mul cfg.B₂Pos (hHP_reg.tanReg y (Set.mem_univ y)).int_u]
  have hBP_eval_one : tangentialFourier2D (fun t x₁ ↦ (B₂₀Pos t x₁ 1 : ℂ)) 0 0 =
      (cfg.B₂Pos : ℂ) * tangentialFourier2D (fun t x₁ ↦ (h₀Pos t x₁ 1 : ℂ)) 0 0 :=
    hBP_rel 0 0 1
  have hS₀_nz : deriv (f₀ 0) xStar ≠ 0 := by
    have heq : (f₀ 0) = b := funext fun x₁ ↦ by
      simp [f₀, hb_one 0 (by simp)]
    rw [heq]; exact hxStar_nz
  have hS₀_damped_nz : dampedTimeOp 1 (fun s y' ↦ tangentialPartial 0 (liftFront1D f₀ s) y')
      0 (vec2 xStar 0) ≠ 0 := by
    rw [dampedTimeOp_apply, tangentialPartial_zero_liftFront1D, vec2_zero, one_mul]
    have hconst : (fun s : ℝ ↦ tangentialPartial 0 (liftFront1D f₀ s) (vec2 xStar 0)) =ᶠ[𝓝 0]
        fun _ ↦ deriv b xStar := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with s hs
      have hsb : |s| ≤ 1 := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
        exact hs.le
      have hfs : f₀ s = b := funext fun r ↦ by simp [f₀, hb_one s hsb]
      rw [tangentialPartial_zero_liftFront1D, vec2_zero, hfs]
    rw [hconst.deriv_eq, deriv_const, add_zero]
    have hf0_eq : f₀ 0 = b := funext fun r ↦ by simp [f₀, hb_one 0 (by simp)]
    rw [hf0_eq]
    exact hxStar_nz
  exact ⟨⟨{
    cfg := cfg
    f₀ := f₀
    h₀Pos := h₀Pos
    h₀Neg := h₀Neg
    B₂₀Pos := B₂₀Pos
    B₂₀Neg := B₂₀Neg
    K₀Pos := K₀Pos
    K₀Neg := K₀Neg
    x₁_nz := xStar
    S₀_nz := hS₀_nz
    fHat_nz := hfHat_nz
    hf₀_reg := hf₀_reg
    hHP_reg := hHP_reg
    hHN_reg := hHN_reg
    hBP_reg := hBP_reg
    hBN_reg := hBN_reg
    hFront := hFront
    hWJ := hWJ
    hdecay := hdecay
    h21 := h21
    h414 := h414
    h42 := h42
    hhPos_eval_one := hhPos_eval_one
    hBP_eval_one := hBP_eval_one
    hBP_rel := hBP_rel
    hS₀_damped_nz := hS₀_damped_nz
    hf₀_x_reg := hf₀_x_reg
    hHP_conv := hHP_conv
    hBP_conv := hBP_conv
    hHN_conv := hHN_conv
    hBN_conv := hBN_conv
    hHP3 := hHP3
    hBP3 := hBP3
    hHN3 := hHN3
    hBN3 := hBN3
    hKP_meas := hKP_meas
    hKN_meas := hKN_meas
    hKP_cont := hKP_cont
    hKN_cont := hKN_cont
    hKP_bound := hKP_bound
    hKN_bound := hKN_bound
    hhP_c2 := hhP_c2
    hhN_c2 := hhN_c2
    hBP_c2 := hBP_c2
    hBN_c2 := hBN_c2
    hKP_c := hKP_c
    hKN_c := hKN_c
    hFront4 := hFront4
    hBP_eq_mul := fun t x₁ y ↦ by simp [B₂₀Pos, h₀Pos]; ring
    hBN_eq_mul := fun t x₁ z ↦ by simp [B₂₀Neg, h₀Neg]; ring }, rfl⟩⟩

/-! ### 2. Exact Section 2–3 Counterexamples -/

/-- **Counterexample 1 — Omitted $\bar{C}_B^2$ factor in `(3.9*)`, `(4.14)`, and `(3.155)`**:
on the genuine polytropic current-vortex-sheet configuration
`cfg = RectilinearConfig.ofPolytropic 2 1 4 1 1` ($\gamma_{\mathrm{gas}} = 2$, $\dot{\rho} = 1$,
$\dot{v}_1^+ = 4$, $\dot{B}_2^\pm = 1$, giving $c^2 = 2$ and $\bar{C}_B^2 = 3 \neq 1$), we
construct an explicit smooth compactly-supported-in-$(t, x_1)$, exponentially decaying-in-$x_3$
space-time solution `(f₀, h₀±, B₂₀±, K₀±)` of `(3.5*)`, `(3.6*)`, and `(3.7*)`–`(3.8*)` at
$\gamma = 1$ with $\hat{f}(0, 0) \neq 0$ such that:
1. the repaired equation `(3.9*)` retaining $\bar{C}_B^2$ holds for all $(\delta, \eta)$, whereas
2. at $(\delta, \eta) = (0, 0)$ ($\tau = 1$), both the literal printed `(3.9*)` / `(3.155)`
   without $\bar{C}_B^2$ and the literal printed `(4.14)` without $\bar{C}_B^2$ fail. -/
theorem exists_spacetime_counterexample_printed_3_9_and_4_14 :
    ∃ (cfg : RectilinearConfig) (f₀ : ℝ → ℝ → ℝ)
      (h₀Pos h₀Neg B₂₀Pos B₂₀Neg K₀Pos K₀Neg : ℝ → ℝ → ℝ → ℝ),
      cfg.magnetoAcousticSpeed ^ 2 = 3 ∧
      TangentialFourierReg f₀ ∧
      NormalParametricFourierReg h₀Pos Set.univ ∧
      NormalParametricFourierReg h₀Neg Set.univ ∧
      NormalParametricFourierReg B₂₀Pos Set.univ ∧
      NormalParametricFourierReg B₂₀Neg Set.univ ∧
      (∀ t, SatisfiesDampedFrontEq2D cfg 1 (liftFront1D f₀) t
        (liftScalar2D h₀Pos) (liftScalar2D h₀Neg)
        (liftScalar2D B₂₀Pos) (liftScalar2D B₂₀Neg)) ∧
      IsDampedWaveJump2D cfg 1 Set.univ (liftFront1D f₀)
        (liftScalar2D h₀Pos) (liftScalar2D h₀Neg)
        (liftScalar2D B₂₀Pos) (liftScalar2D B₂₀Neg)
        (liftScalar2D K₀Pos) (liftScalar2D K₀Neg) ∧
      (∀ δ η, Tendsto (fun y : ℝ ↦ tangentialFourier2D (fun t x₁ ↦ (h₀Pos t x₁ y : ℂ)) δ η)
          atTop (𝓝 0) ∧
        Tendsto (fun y : ℝ ↦ tangentialFourier2D (fun t x₁ ↦ (h₀Neg t x₁ (-y) : ℂ)) δ η)
          atTop (𝓝 0) ∧
        Tendsto (fun y : ℝ ↦ tangentialFourier2D (fun t x₁ ↦ (K₀Pos t x₁ y : ℂ)) δ η)
          atTop (𝓝 0) ∧
        Tendsto (fun y : ℝ ↦ tangentialFourier2D (fun t x₁ ↦ (K₀Neg t x₁ (-y) : ℂ)) δ η)
          atTop (𝓝 0)) ∧
      (∀ (δ η : ℝ),
        let τ : ℂ := (1 : ℂ) + I * (δ : ℂ)
        let fHat : ℂ := tangentialFourier2D (fun t x₁ ↦ (f₀ t x₁ : ℂ)) δ η
        let KHatPos : ℝ → ℂ := fun y ↦ tangentialFourier2D (fun t x₁ ↦ (K₀Pos t x₁ y : ℂ)) δ η
        let KHatNeg : ℝ → ℂ := fun y ↦ tangentialFourier2D (fun t x₁ ↦ (K₀Neg t x₁ y : ℂ)) δ η
        frontSymbol cfg τ η * fHat + (cfg.magnetoAcousticSpeed : ℂ) ^ 2 *
          ((muPlus cfg τ η * muMinus cfg τ η) / (muPlus cfg τ η + muMinus cfg τ η)) *
          normalModeForcingW cfg τ η KHatPos KHatNeg = 0) ∧
      (let τ : ℂ := 1
       let η : ℝ := 0
       let fHat := tangentialFourier2D (fun t x₁ ↦ (f₀ t x₁ : ℂ)) 0 0
       let hHatPos := fun y ↦ tangentialFourier2D (fun t x₁ ↦ (h₀Pos t x₁ y : ℂ)) 0 0
       let hHatNeg := fun y ↦ tangentialFourier2D (fun t x₁ ↦ (h₀Neg t x₁ y : ℂ)) 0 0
       let KHatPos := fun y ↦ tangentialFourier2D (fun t x₁ ↦ (K₀Pos t x₁ y : ℂ)) 0 0
       let KHatNeg := fun y ↦ tangentialFourier2D (fun t x₁ ↦ (K₀Neg t x₁ y : ℂ)) 0 0
       frontSymbol cfg τ η * fHat +
           ((muPlus cfg τ η * muMinus cfg τ η) / (muPlus cfg τ η + muMinus cfg τ η)) *
           normalModeForcingW cfg τ η KHatPos KHatNeg ≠ 0 ∧
         (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * deriv hHatPos 0 +
             (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * deriv hHatNeg 0 ≠
           -4 * I * τ * (η : ℂ) * fHat * (cfg.v₁Pos : ℂ) *
               ((muPlus cfg τ η - muMinus cfg τ η) / (muPlus cfg τ η + muMinus cfg τ η)) +
             2 * ((muPlus cfg τ η * muMinus cfg τ η) / (muPlus cfg τ η + muMinus cfg τ η)) *
               normalModeForcingW cfg τ η KHatPos KHatNeg) := by
  obtain ⟨⟨p, hcfg⟩⟩ := build_counterexample_package 1
  have hCB3 : p.cfg.magnetoAcousticSpeed ^ 2 = 3 := by rw [hcfg, cfg3_CB_sq]
  refine ⟨p.cfg, p.f₀, p.h₀Pos, p.h₀Neg, p.B₂₀Pos, p.B₂₀Neg, p.K₀Pos, p.K₀Neg,
    hCB3, p.hf₀_reg, p.hHP_reg, p.hHN_reg, p.hBP_reg, p.hBN_reg,
    p.hFront, p.hWJ, p.hdecay, p.h21, ?_⟩
  have hrep := p.h21 0 0
  have h414 := p.h414 0 0
  dsimp only at hrep h414 ⊢
  have hre : (0 : ℝ) ≤ (1 : ℂ).re := by simp
  have hfs0 : frontSymbol p.cfg 1 0 = 1 := by
    rw [frontSymbol_eta_zero p.cfg hre, one_pow]
  simp only [Complex.ofReal_zero, mul_zero, add_zero] at hrep h414
  rw [hfs0, one_mul] at hrep ⊢
  have hCB3C : (p.cfg.magnetoAcousticSpeed : ℂ) ^ 2 = 3 := by exact_mod_cast hCB3
  rw [hCB3C] at hrep h414 ⊢
  let Wterm : ℂ := ((muPlus p.cfg 1 0 * muMinus p.cfg 1 0) /
      (muPlus p.cfg 1 0 + muMinus p.cfg 1 0)) *
    normalModeForcingW p.cfg 1 0
      (fun y ↦ tangentialFourier2D (fun t x₁ ↦ (p.K₀Pos t x₁ y : ℂ)) 0 0)
      (fun y ↦ tangentialFourier2D (fun t x₁ ↦ (p.K₀Neg t x₁ y : ℂ)) 0 0)
  have hW_eq : (3 : ℂ) * Wterm = -tangentialFourier2D (fun t x₁ ↦ (p.f₀ t x₁ : ℂ)) 0 0 := by
    have hrep' : tangentialFourier2D (fun t x₁ ↦ (p.f₀ t x₁ : ℂ)) 0 0 +
        (3 : ℂ) * Wterm = 0 := by
      simpa [Wterm, mul_assoc] using hrep
    linear_combination hrep'
  refine ⟨?_, ?_⟩
  · intro h0
    have h0' : tangentialFourier2D (fun t x₁ ↦ (p.f₀ t x₁ : ℂ)) 0 0 + Wterm = 0 := by
      simpa [Wterm, mul_assoc] using h0
    have hmul : (2 : ℂ) * tangentialFourier2D (fun t x₁ ↦ (p.f₀ t x₁ : ℂ)) 0 0 = 0 := by
      linear_combination 3 * h0' - hW_eq
    exact p.fHat_nz ((mul_eq_zero.mp hmul).resolve_left (by norm_num))
  · intro h0
    have h414' : 3 * deriv (fun y ↦ tangentialFourier2D (fun t x₁ ↦ (p.h₀Pos t x₁ y : ℂ)) 0 0) 0 +
        3 * deriv (fun y ↦ tangentialFourier2D (fun t x₁ ↦ (p.h₀Neg t x₁ y : ℂ)) 0 0) 0 =
        (6 : ℂ) * Wterm := by
      have hrhs : (0 : ℂ) + 2 * (3 : ℂ) * ((muPlus p.cfg 1 0 * muMinus p.cfg 1 0) /
          (muPlus p.cfg 1 0 + muMinus p.cfg 1 0)) *
          normalModeForcingW p.cfg 1 0
            (fun y ↦ tangentialFourier2D (fun t x₁ ↦ (p.K₀Pos t x₁ y : ℂ)) 0 0)
            (fun y ↦ tangentialFourier2D (fun t x₁ ↦ (p.K₀Neg t x₁ y : ℂ)) 0 0) =
          (6 : ℂ) * Wterm := by
        dsimp only [Wterm]; ring
      have h' : 3 * deriv (fun y ↦ tangentialFourier2D (fun t x₁ ↦ (p.h₀Pos t x₁ y : ℂ)) 0 0) 0 +
          3 * deriv (fun y ↦ tangentialFourier2D (fun t x₁ ↦ (p.h₀Neg t x₁ y : ℂ)) 0 0) 0 =
          0 + 2 * (3 : ℂ) * ((muPlus p.cfg 1 0 * muMinus p.cfg 1 0) /
          (muPlus p.cfg 1 0 + muMinus p.cfg 1 0)) *
          normalModeForcingW p.cfg 1 0
            (fun y ↦ tangentialFourier2D (fun t x₁ ↦ (p.K₀Pos t x₁ y : ℂ)) 0 0)
            (fun y ↦ tangentialFourier2D (fun t x₁ ↦ (p.K₀Neg t x₁ y : ℂ)) 0 0) := by
        simpa only [zero_mul] using h414
      exact h'.trans hrhs
    have h0' : 3 * deriv (fun y ↦ tangentialFourier2D (fun t x₁ ↦ (p.h₀Pos t x₁ y : ℂ)) 0 0) 0 +
        3 * deriv (fun y ↦ tangentialFourier2D (fun t x₁ ↦ (p.h₀Neg t x₁ y : ℂ)) 0 0) 0 =
        2 * Wterm := by
      have hstep : 3 * deriv (fun y ↦ tangentialFourier2D (fun t x₁ ↦ (p.h₀Pos t x₁ y : ℂ)) 0 0) 0 +
          3 * deriv (fun y ↦ tangentialFourier2D (fun t x₁ ↦ (p.h₀Neg t x₁ y : ℂ)) 0 0) 0 =
          0 + 2 * ((muPlus p.cfg 1 0 * muMinus p.cfg 1 0) /
          (muPlus p.cfg 1 0 + muMinus p.cfg 1 0)) *
          normalModeForcingW p.cfg 1 0
            (fun y ↦ tangentialFourier2D (fun t x₁ ↦ (p.K₀Pos t x₁ y : ℂ)) 0 0)
            (fun y ↦ tangentialFourier2D (fun t x₁ ↦ (p.K₀Neg t x₁ y : ℂ)) 0 0) := by
        have hz : -4 * I * 1 * ((0 : ℝ) : ℂ) *
            tangentialFourier2D (fun t x₁ ↦ (p.f₀ t x₁ : ℂ)) 0 0 * (p.cfg.v₁Pos : ℂ) *
            ((muPlus p.cfg 1 0 - muMinus p.cfg 1 0) /
              (muPlus p.cfg 1 0 + muMinus p.cfg 1 0)) = 0 := by simp
        rwa [hz] at h0
      have hrhs : (0 : ℂ) + 2 * ((muPlus p.cfg 1 0 * muMinus p.cfg 1 0) /
          (muPlus p.cfg 1 0 + muMinus p.cfg 1 0)) *
          normalModeForcingW p.cfg 1 0
            (fun y ↦ tangentialFourier2D (fun t x₁ ↦ (p.K₀Pos t x₁ y : ℂ)) 0 0)
            (fun y ↦ tangentialFourier2D (fun t x₁ ↦ (p.K₀Neg t x₁ y : ℂ)) 0 0) =
          2 * Wterm := by
        dsimp only [Wterm]; ring
      exact hstep.trans hrhs
    have heq2 : (4 : ℂ) * Wterm = 0 := by
      have hsub : (6 : ℂ) * Wterm - 2 * Wterm = 0 := by linear_combination h0' - h414'
      linear_combination hsub
    have hW0 : Wterm = 0 := (mul_eq_zero.mp heq2).resolve_left (by norm_num)
    rw [hW0, mul_zero] at hW_eq
    exact p.fHat_nz (neg_eq_zero.mp hW_eq.symm)

/-- **Counterexample 2 — Prose intermediate claim $\hat{h} = \hat{B}_2$ (Section 3, line 850)**:
on the polytropic configuration with $\dot{B}_2^+ = 2 \neq 1$, we exhibit an explicit tangential
Fourier solution of `(4.2*)` (`IsFourierWaveJump`) at $\tau = 1, \eta = 0$ whose bulk profiles
satisfy $\hat{B}_2^+ = 2 \hat{h}^+$ and $\hat{B}_2^+(1) \neq \hat{h}^+(1)$ (in contrast to
$\hat{h} = \hat{B}_2$). -/
theorem exists_fourier_counterexample_h_eq_B2 :
    ∃ (cfg : RectilinearConfig) (fHat : ℂ)
      (hHatPos hHatNeg B₂HatPos B₂HatNeg KHatPos KHatNeg : ℝ → ℂ),
      cfg.B₂Pos = 2 ∧
      ContDiff ℝ 2 hHatPos ∧ ContDiff ℝ 2 hHatNeg ∧
      ContDiff ℝ 2 B₂HatPos ∧ ContDiff ℝ 2 B₂HatNeg ∧
      Continuous KHatPos ∧ Continuous KHatNeg ∧
      SatisfiesFourierFrontEq cfg 1 0 fHat hHatPos hHatNeg B₂HatPos B₂HatNeg ∧
      IsFourierWaveJump cfg 1 0 fHat hHatPos hHatNeg B₂HatPos B₂HatNeg KHatPos KHatNeg ∧
      Tendsto hHatPos atTop (𝓝 0) ∧
      Tendsto (fun y : ℝ ↦ hHatNeg (-y)) atTop (𝓝 0) ∧
      Tendsto KHatPos atTop (𝓝 0) ∧
      Tendsto (fun y : ℝ ↦ KHatNeg (-y)) atTop (𝓝 0) ∧
      (∀ y, B₂HatPos y = (cfg.B₂Pos : ℂ) * hHatPos y) ∧
      hHatPos 1 ≠ B₂HatPos 1 := by
  obtain ⟨⟨p, hcfg⟩⟩ := build_counterexample_package 2
  have hB2 : p.cfg.B₂Pos = 2 := by rw [hcfg]; rfl
  refine ⟨p.cfg, tangentialFourier2D (fun t x₁ ↦ (p.f₀ t x₁ : ℂ)) 0 0,
    (fun y ↦ tangentialFourier2D (fun t x₁ ↦ (p.h₀Pos t x₁ y : ℂ)) 0 0),
    (fun y ↦ tangentialFourier2D (fun t x₁ ↦ (p.h₀Neg t x₁ y : ℂ)) 0 0),
    (fun y ↦ tangentialFourier2D (fun t x₁ ↦ (p.B₂₀Pos t x₁ y : ℂ)) 0 0),
    (fun y ↦ tangentialFourier2D (fun t x₁ ↦ (p.B₂₀Neg t x₁ y : ℂ)) 0 0),
    (fun y ↦ tangentialFourier2D (fun t x₁ ↦ (p.K₀Pos t x₁ y : ℂ)) 0 0),
    (fun y ↦ tangentialFourier2D (fun t x₁ ↦ (p.K₀Neg t x₁ y : ℂ)) 0 0),
    hB2, p.hhP_c2 0 0, p.hhN_c2 0 0, p.hBP_c2 0 0, p.hBN_c2 0 0,
    p.hKP_c 0 0, p.hKN_c 0 0,
    by simpa using p.hFront4 0 0, by simpa using p.h42 0 0,
    (p.hdecay 0 0).1, (p.hdecay 0 0).2.1, (p.hdecay 0 0).2.2.1, (p.hdecay 0 0).2.2.2,
    fun y ↦ p.hBP_rel 0 0 y, ?_⟩
  dsimp only
  rw [p.hBP_eval_one, hB2]
  intro heq
  have hB2C : ((2 : ℝ) : ℂ) = 2 := by norm_num
  rw [hB2C] at heq
  have hmul : tangentialFourier2D (fun t x₁ ↦ (p.h₀Pos t x₁ 1 : ℂ)) 0 0 = 0 := by
    linear_combination -heq
  exact p.hhPos_eval_one hmul

/-- **Counterexample 3 — Literal $\partial_2 \tilde{h}$ subscript in `(3.6*)` and `(4.2*)`**:
on a smooth $x_2$-independent, compactly supported in $(t, x_1)$, decaying-in-$x_3$ classical
solution of `(3.5*)`–`(3.6*)` with nonzero transverse magnetic field $\dot{B}_2^\pm = 1$,
evaluating the literal printed fourth jump condition `[c² ∂₂ h̃ + ρ₀⁻¹ B₂ ∂₃ B̃₂]` violates
the jump equality while the intended normal-derivative jump
`[c² ∂₃ h̃ + ρ₀⁻¹ B₂ ∂₃ B̃₂] = -4 v₁⁺ (γ + ∂_t) ∂₁ f̃` holds identically (and is strictly
nonzero at $(0, x_{1,\star}, 0, 0)$). -/
theorem exists_spacetime_counterexample_partial2_jump :
    ∃ (cfg : RectilinearConfig) (f₀ : ℝ → ℝ → ℝ)
      (h₀Pos h₀Neg B₂₀Pos B₂₀Neg K₀Pos K₀Neg : ℝ → ℝ → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)),
      cfg.B₂Pos ≠ 0 ∧ cfg.B₂Neg ≠ 0 ∧
      x ∈ flatInterface ∧
      TangentialFourierReg f₀ ∧
      TangentialFourierReg (fun t x₁ ↦ deriv (f₀ t) x₁) ∧
      NormalParametricFourierReg h₀Pos Set.univ ∧
      NormalParametricFourierReg h₀Neg Set.univ ∧
      NormalParametricFourierReg B₂₀Pos Set.univ ∧
      NormalParametricFourierReg B₂₀Neg Set.univ ∧
      (∀ y > (0 : ℝ), TangentialConvectiveReg (fun t x₁ ↦ h₀Pos t x₁ y)) ∧
      (∀ y > (0 : ℝ), TangentialConvectiveReg (fun t x₁ ↦ B₂₀Pos t x₁ y)) ∧
      (∀ x₃ < (0 : ℝ), TangentialConvectiveReg (fun t x₁ ↦ h₀Neg t x₁ x₃)) ∧
      (∀ x₃ < (0 : ℝ), TangentialConvectiveReg (fun t x₁ ↦ B₂₀Neg t x₁ x₃)) ∧
      (∀ y > (0 : ℝ), ContDiff ℝ 3 (Function.uncurry fun t x₁ ↦ h₀Pos t x₁ y)) ∧
      (∀ y > (0 : ℝ), ContDiff ℝ 3 (Function.uncurry fun t x₁ ↦ B₂₀Pos t x₁ y)) ∧
      (∀ x₃ < (0 : ℝ), ContDiff ℝ 3 (Function.uncurry fun t x₁ ↦ h₀Neg t x₁ x₃)) ∧
      (∀ x₃ < (0 : ℝ), ContDiff ℝ 3 (Function.uncurry fun t x₁ ↦ B₂₀Neg t x₁ x₃)) ∧
      (∀ y, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K₀Pos p.1 p.2 y) volume) ∧
      (∀ y, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K₀Neg p.1 p.2 y) volume) ∧
      (∀ p : ℝ × ℝ, Continuous (K₀Pos p.1 p.2)) ∧
      (∀ p : ℝ × ℝ, Continuous (K₀Neg p.1 p.2)) ∧
      (∀ y : ℝ, ∃ s ∈ 𝓝 y, ∃ bound : ℝ × ℝ → ℝ,
        Integrable bound volume ∧ ∀ p : ℝ × ℝ, ∀ z ∈ s, ‖K₀Pos p.1 p.2 z‖ ≤ bound p) ∧
      (∀ y : ℝ, ∃ s ∈ 𝓝 y, ∃ bound : ℝ × ℝ → ℝ,
        Integrable bound volume ∧ ∀ p : ℝ × ℝ, ∀ z ∈ s, ‖K₀Neg p.1 p.2 z‖ ≤ bound p) ∧
      (∀ t, SatisfiesDampedFrontEq2D cfg 1 (liftFront1D f₀) t
        (liftScalar2D h₀Pos) (liftScalar2D h₀Neg)
        (liftScalar2D B₂₀Pos) (liftScalar2D B₂₀Neg)) ∧
      IsDampedWaveJump2D cfg 1 Set.univ (liftFront1D f₀)
        (liftScalar2D h₀Pos) (liftScalar2D h₀Neg)
        (liftScalar2D B₂₀Pos) (liftScalar2D B₂₀Neg)
        (liftScalar2D K₀Pos) (liftScalar2D K₀Neg) ∧
      (∀ δ η, Tendsto (fun y : ℝ ↦ tangentialFourier2D (fun t x₁ ↦ (h₀Pos t x₁ y : ℂ)) δ η)
          atTop (𝓝 0) ∧
        Tendsto (fun y : ℝ ↦ tangentialFourier2D (fun t x₁ ↦ (h₀Neg t x₁ (-y) : ℂ)) δ η)
          atTop (𝓝 0) ∧
        Tendsto (fun y : ℝ ↦ tangentialFourier2D (fun t x₁ ↦ (K₀Pos t x₁ y : ℂ)) δ η)
          atTop (𝓝 0) ∧
        Tendsto (fun y : ℝ ↦ tangentialFourier2D (fun t x₁ ↦ (K₀Neg t x₁ (-y) : ℂ)) δ η)
          atTop (𝓝 0)) ∧
      interfaceJump
          (cfg.c ^ 2 * partialDeriv 1 (liftScalar2D h₀Pos 0) x +
            cfg.ρ₀⁻¹ * cfg.B₂Pos * partialDeriv3 (liftScalar2D B₂₀Pos 0) x)
          (cfg.c ^ 2 * partialDeriv 1 (liftScalar2D h₀Neg 0) x +
            cfg.ρ₀⁻¹ * cfg.B₂Neg * partialDeriv3 (liftScalar2D B₂₀Neg 0) x) ≠
        -4 * cfg.v₁Pos *
          dampedTimeOp 1 (fun s y' ↦ tangentialPartial 0 (liftFront1D f₀ s) y') 0
            (tangentialProj x) := by
  obtain ⟨⟨p, hcfg⟩⟩ := build_counterexample_package 1
  let x : EuclideanSpace ℝ (Fin 3) := vec3 p.x₁_nz 0 0
  have hx_mem : x ∈ flatInterface := by simp [mem_flatInterface, x]
  have hp1_pos : partialDeriv 1 (liftScalar2D p.h₀Pos 0) x = 0 :=
    partialDeriv_one_of_isX2IndependentScalar (isX2IndependentScalar_liftScalar2D p.h₀Pos) 0 x
  have hp1_neg : partialDeriv 1 (liftScalar2D p.h₀Neg 0) x = 0 :=
    partialDeriv_one_of_isX2IndependentScalar (isX2IndependentScalar_liftScalar2D p.h₀Neg) 0 x
  have hB2_pos : p.cfg.B₂Pos = 1 := by rw [hcfg]; rfl
  have hB2_neg : p.cfg.B₂Neg = 1 := by rw [hcfg]; rfl
  have hrho : p.cfg.ρ₀ = 1 := by rw [hcfg]; rfl
  have hcsq : p.cfg.c ^ 2 = 2 := by rw [hcfg]; exact cfg_c_sq 1
  have hv1_pos : p.cfg.v₁Pos = 4 := by rw [hcfg]; rfl
  refine ⟨p.cfg, p.f₀, p.h₀Pos, p.h₀Neg, p.B₂₀Pos, p.B₂₀Neg, p.K₀Pos, p.K₀Neg, x,
    by simp [hB2_pos], by simp [hB2_neg], hx_mem,
    p.hf₀_reg, p.hf₀_x_reg, p.hHP_reg, p.hHN_reg, p.hBP_reg, p.hBN_reg,
    p.hHP_conv, p.hBP_conv, p.hHN_conv, p.hBN_conv, p.hHP3, p.hBP3, p.hHN3, p.hBN3,
    p.hKP_meas, p.hKN_meas, p.hKP_cont, p.hKN_cont, p.hKP_bound, p.hKN_bound,
    p.hFront, p.hWJ, p.hdecay, ?_⟩
  have hBP3_eq : partialDeriv3 (liftScalar2D p.B₂₀Pos 0) x =
      p.cfg.B₂Pos * partialDeriv3 (liftScalar2D p.h₀Pos 0) x := by
    rw [partialDeriv3_def, partialDeriv3_def, partialDeriv_def, partialDeriv_def]
    have hfun : (fun s : ℝ ↦ liftScalar2D p.B₂₀Pos 0 (x + s • EuclideanSpace.single 2 1)) =
        fun s : ℝ ↦ p.cfg.B₂Pos *
          liftScalar2D p.h₀Pos 0 (x + s • EuclideanSpace.single 2 1) := by
      ext s; simp [liftScalar2D_apply, p.hBP_eq_mul]
    rw [hfun, deriv_const_mul_real]
  have hBN3_eq : partialDeriv3 (liftScalar2D p.B₂₀Neg 0) x =
      p.cfg.B₂Neg * partialDeriv3 (liftScalar2D p.h₀Neg 0) x := by
    rw [partialDeriv3_def, partialDeriv3_def, partialDeriv_def, partialDeriv_def]
    have hfun : (fun s : ℝ ↦ liftScalar2D p.B₂₀Neg 0 (x + s • EuclideanSpace.single 2 1)) =
        fun s : ℝ ↦ p.cfg.B₂Neg *
          liftScalar2D p.h₀Neg 0 (x + s • EuclideanSpace.single 2 1) := by
      ext s; simp [liftScalar2D_apply, p.hBN_eq_mul]
    rw [hfun, deriv_const_mul_real]
  have htrue := (((isDampedWaveJump2D_iff _ _ _ _ _ _ _ _ _ _).mp p.hWJ).2.2
    0 (Set.mem_univ 0) x hx_mem).2
  rw [interfaceJump_apply, hBP3_eq, hBN3_eq, hB2_pos, hB2_neg, hrho, hcsq, hv1_pos] at htrue
  intro hlit
  rw [interfaceJump_apply, hp1_pos, hp1_neg, hBP3_eq, hBN3_eq,
    hB2_pos, hB2_neg, hrho, hcsq, hv1_pos] at hlit
  simp only [mul_zero, zero_add, inv_one, one_mul] at htrue hlit
  have hproj : tangentialProj x = vec2 p.x₁_nz 0 := by
    ext i; fin_cases i <;> simp [x]
  rw [hproj] at htrue hlit
  have hmul : (-4 * 4 : ℝ) *
      dampedTimeOp 1 (fun s y' ↦ tangentialPartial 0 (liftFront1D p.f₀ s) y') 0
        (vec2 p.x₁_nz 0) = 0 := by
    linear_combination (htrue - 3 * hlit) / 2
  exact p.hS₀_damped_nz ((mul_eq_zero.mp hmul).resolve_left (by norm_num))

/-- **Counterexample 4 — Unreflected lower-line argument in `(3.10*)` (Section 2, line 688)**:
for the smooth lower half-space forcing `KHatNeg z := ((Real.exp (-(z - 1) ^ 2) : ℝ) : ℂ)`
satisfying the `(3.7*)` asymptotic decay condition `KHatNeg (-y) → 0` as `y → +∞`, the
unreflected `(3.10*)` lower integral $\int_0^\infty e^{-\mu^- y} \hat{\mathcal{K}}^-(y)\,dy$
is strictly greater than the reflected `(3.16)` integral
$\int_0^\infty e^{-\mu^- y} \hat{\mathcal{K}}^-(-y)\,dy$ at $(\tau, \eta) = (1, 0)$, so the
unreflected `(3.10*)` formula disagrees with `normalModeForcingW`. -/
theorem exists_forcingW_counterexample_unreflected_lower :
    ∃ (cfg : RectilinearConfig) (KHatPos KHatNeg : ℝ → ℂ),
      Continuous KHatPos ∧ Continuous KHatNeg ∧
      Tendsto KHatPos atTop (𝓝 0) ∧
      Tendsto (fun y : ℝ ↦ KHatNeg (-y)) atTop (𝓝 0) ∧
      Tendsto KHatNeg atTop (𝓝 0) ∧
      (muPlus cfg 1 0 * (cfg.magnetoAcousticSpeed : ℂ) ^ 2)⁻¹ *
          (∫ y in Ioi (0 : ℝ), Complex.exp (-muPlus cfg 1 0 * (y : ℂ)) * KHatPos y) -
        (muMinus cfg 1 0 * (cfg.magnetoAcousticSpeed : ℂ) ^ 2)⁻¹ *
          (∫ y in Ioi (0 : ℝ), Complex.exp (-muMinus cfg 1 0 * (y : ℂ)) * KHatNeg y) ≠
      normalModeForcingW cfg 1 0 KHatPos KHatNeg := by
  let cfg := RectilinearConfig.ofPolytropic 2 1 4 1 1 (by norm_num) zero_lt_one rfl
  let KHatPos : ℝ → ℂ := fun _ ↦ 0
  let φ : ℝ → ℝ := fun z ↦ Real.exp (-(z - 1) ^ 2)
  let KHatNeg : ℝ → ℂ := fun z ↦ (φ z : ℂ)
  have hφ_cont : Continuous φ := by fun_prop
  have hKN_cont : Continuous KHatNeg := Complex.continuous_ofReal.comp hφ_cont
  have hsq_top : Tendsto (fun z : ℝ ↦ -(z - 1) ^ 2) atTop atBot := by
    have h1 : Tendsto (fun z : ℝ ↦ z - 1) atTop atTop :=
      tendsto_id.atTop_add tendsto_const_nhds
    have h2 : Tendsto (fun w : ℝ ↦ w ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
    exact tendsto_neg_atTop_atBot.comp (h2.comp h1)
  have hsq_neg : Tendsto (fun y : ℝ ↦ -((-y) - 1) ^ 2) atTop atBot := by
    have h1 : Tendsto (fun y : ℝ ↦ y + 1) atTop atTop :=
      tendsto_id.atTop_add tendsto_const_nhds
    have h2 : Tendsto (fun w : ℝ ↦ w ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
    have h3 : Tendsto (fun y : ℝ ↦ -((y + 1) ^ 2)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (h2.comp h1)
    have heq : (fun y : ℝ ↦ -((-y) - 1) ^ 2) = fun y : ℝ ↦ -((y + 1) ^ 2) :=
      funext fun y ↦ by ring
    rwa [heq]
  have hKN_top : Tendsto KHatNeg atTop (𝓝 0) := by
    have hreal : Tendsto (fun z : ℝ ↦ Real.exp (-(z - 1) ^ 2)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hsq_top
    have hcomp : Tendsto (fun z : ℝ ↦ ((Real.exp (-(z - 1) ^ 2) : ℝ) : ℂ)) atTop
        (𝓝 ((0 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
    simpa [KHatNeg, φ] using hcomp
  have hKN_bot : Tendsto (fun y : ℝ ↦ KHatNeg (-y)) atTop (𝓝 0) := by
    have hreal : Tendsto (fun y : ℝ ↦ Real.exp (-((-y) - 1) ^ 2)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hsq_neg
    have hcomp : Tendsto (fun y : ℝ ↦ ((Real.exp (-((-y) - 1) ^ 2) : ℝ) : ℂ)) atTop
        (𝓝 ((0 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
    simpa [KHatNeg, φ] using hcomp
  refine ⟨cfg, KHatPos, KHatNeg, continuous_const, hKN_cont, tendsto_const_nhds,
    hKN_bot, hKN_top, ?_⟩
  have hμ : muMinus cfg 1 0 = ((cfg.magnetoAcousticSpeed⁻¹ : ℝ) : ℂ) := by
    rw [muMinus_eta_zero cfg (by simp), one_div, Complex.ofReal_inv]
  let a : ℝ := cfg.magnetoAcousticSpeed⁻¹
  have ha_pos : 0 < a := inv_pos.mpr cfg.magnetoAcousticSpeed_pos
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
  have hCB_ne : (cfg.magnetoAcousticSpeed : ℂ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr cfg.magnetoAcousticSpeed_pos.ne')
  have hcoef_ne : ((a : ℂ) * (cfg.magnetoAcousticSpeed : ℂ) ^ 2)⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero ha_ne hCB_ne)
  let diffR : ℝ → ℝ := fun y ↦ Real.exp (-a * y) * (φ y - φ (-y))
  have hexp_int : IntegrableOn (fun y : ℝ ↦ Real.exp (-a * y)) (Ioi (0 : ℝ)) volume :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha_pos) 0
  have hφ_int_pos : IntegrableOn (fun y : ℝ ↦ Real.exp (-a * y) * φ y) (Ioi (0 : ℝ)) volume := by
    have hbdd : ∀ y : ℝ, ‖Real.exp (-a * y) * φ y‖ ≤ Real.exp (-a * y) := fun y ↦ by
      have hp1 : |φ y| ≤ 1 := by
        rw [abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (by nlinarith)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      nlinarith [Real.exp_pos (-a * y)]
    exact Integrable.mono' hexp_int ((Continuous.aestronglyMeasurable (by fun_prop)).restrict)
      (.of_forall hbdd)
  have hφ_int_neg :
      IntegrableOn (fun y : ℝ ↦ Real.exp (-a * y) * φ (-y)) (Ioi (0 : ℝ)) volume := by
    have hbdd : ∀ y : ℝ, ‖Real.exp (-a * y) * φ (-y)‖ ≤ Real.exp (-a * y) := fun y ↦ by
      have hp2 : |φ (-y)| ≤ 1 := by
        rw [abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (by nlinarith)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      nlinarith [Real.exp_pos (-a * y)]
    exact Integrable.mono' hexp_int ((Continuous.aestronglyMeasurable (by fun_prop)).restrict)
      (.of_forall hbdd)
  have hdiffR_int : IntegrableOn diffR (Ioi (0 : ℝ)) volume := by
    have heq : diffR = fun y ↦ Real.exp (-a * y) * φ y - Real.exp (-a * y) * φ (-y) := by
      ext y; simp [diffR, mul_sub]
    rw [heq]
    exact hφ_int_pos.sub hφ_int_neg
  have hdiffR_pos_on : ∀ y ∈ Ioi (0 : ℝ), 0 < diffR y := fun y hy ↦ by
    have hy_pos : 0 < y := hy
    have hexp_lt : φ (-y) < φ y := by
      dsimp only [φ]
      apply Real.exp_lt_exp.mpr
      linarith [hy_pos]
    exact mul_pos (Real.exp_pos (-a * y)) (sub_pos.mpr hexp_lt)
  have hdiffR_nonneg : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] diffR := by
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
    exact .of_forall fun y hy ↦ (hdiffR_pos_on y hy).le
  have hdiffR_support_pos :
      0 < volume (Function.support diffR ∩ Ioi (0 : ℝ)) := by
    have hsub : Ioi (0 : ℝ) ⊆ Function.support diffR ∩ Ioi (0 : ℝ) := fun y hy ↦
      ⟨Function.mem_support.mpr (hdiffR_pos_on y hy).ne', hy⟩
    have hvol : volume (Ioi (0 : ℝ)) = ⊤ := by simp
    exact lt_of_lt_of_le (by simp [hvol]) (measure_mono hsub)
  have hdiffR_int_pos : 0 < ∫ y in Ioi (0 : ℝ), diffR y :=
    (setIntegral_pos_iff_support_of_nonneg_ae hdiffR_nonneg hdiffR_int).mpr hdiffR_support_pos
  have hdiffR_ne : (∫ y in Ioi (0 : ℝ), diffR y) ≠ 0 := hdiffR_int_pos.ne'
  rw [normalModeForcingW_apply]
  have hpos_zero : (∫ y in Ioi (0 : ℝ), Complex.exp (-muPlus cfg 1 0 * (y : ℂ)) * KHatPos y) =
      0 := by
    simp [KHatPos]
  rw [hpos_zero, mul_zero, zero_sub, hμ]
  intro heq
  have heq_neg :
      -((muMinus cfg 1 0 * (cfg.magnetoAcousticSpeed : ℂ) ^ 2)⁻¹ *
          ∫ y in Ioi (0 : ℝ), Complex.exp (-muMinus cfg 1 0 * (y : ℂ)) * KHatNeg y) =
      -((muMinus cfg 1 0 * (cfg.magnetoAcousticSpeed : ℂ) ^ 2)⁻¹ *
          ∫ y in Ioi (0 : ℝ), Complex.exp (-muMinus cfg 1 0 * (y : ℂ)) * KHatNeg (-y)) := by
    simpa [hμ] using heq
  have heq_pos_side :
      ((a : ℂ) * (cfg.magnetoAcousticSpeed : ℂ) ^ 2)⁻¹ *
          ∫ y in Ioi (0 : ℝ), Complex.exp (-((a : ℂ) * (y : ℂ))) * (φ y : ℂ) =
      ((a : ℂ) * (cfg.magnetoAcousticSpeed : ℂ) ^ 2)⁻¹ *
          ∫ y in Ioi (0 : ℝ), Complex.exp (-((a : ℂ) * (y : ℂ))) * (φ (-y) : ℂ) := by
    have h1 := neg_inj.mp heq_neg
    simpa [hμ, a, KHatNeg, neg_mul] using h1
  have heq' : (∫ y in Ioi (0 : ℝ), Complex.exp (-((a : ℂ) * (y : ℂ))) * (φ y : ℂ)) =
      (∫ y in Ioi (0 : ℝ), Complex.exp (-((a : ℂ) * (y : ℂ))) * (φ (-y) : ℂ)) :=
    mul_left_cancel₀ hcoef_ne heq_pos_side
  have heq_pos_real :
      (∫ y in Ioi (0 : ℝ), Complex.exp (-((a : ℂ) * (y : ℂ))) * (φ y : ℂ)) =
      ((∫ y in Ioi (0 : ℝ), Real.exp (-a * y) * φ y : ℝ) : ℂ) := by
    have hfun : (fun y : ℝ ↦ Complex.exp (-((a : ℂ) * (y : ℂ))) * (φ y : ℂ)) =
        fun y : ℝ ↦ ((Real.exp (-a * y) * φ y : ℝ) : ℂ) := by
      ext y
      have he : Complex.exp (-((a : ℂ) * (y : ℂ))) = ((Real.exp (-a * y) : ℝ) : ℂ) := by
        rw [show -((a : ℂ) * (y : ℂ)) = ((-a * y : ℝ) : ℂ) from by push_cast; ring,
          Complex.ofReal_exp]
      rw [he, ← Complex.ofReal_mul]
    rw [hfun, integral_complex_ofReal]
  have heq_neg_real :
      (∫ y in Ioi (0 : ℝ), Complex.exp (-((a : ℂ) * (y : ℂ))) * (φ (-y) : ℂ)) =
      ((∫ y in Ioi (0 : ℝ), Real.exp (-a * y) * φ (-y) : ℝ) : ℂ) := by
    have hfun : (fun y : ℝ ↦ Complex.exp (-((a : ℂ) * (y : ℂ))) * (φ (-y) : ℂ)) =
        fun y : ℝ ↦ ((Real.exp (-a * y) * φ (-y) : ℝ) : ℂ) := by
      ext y
      have he : Complex.exp (-((a : ℂ) * (y : ℂ))) = ((Real.exp (-a * y) : ℝ) : ℂ) := by
        rw [show -((a : ℂ) * (y : ℂ)) = ((-a * y : ℝ) : ℂ) from by push_cast; ring,
          Complex.ofReal_exp]
      rw [he, ← Complex.ofReal_mul]
    rw [hfun, integral_complex_ofReal]
  rw [heq_pos_real, heq_neg_real] at heq'
  have hreal_eq : (∫ y in Ioi (0 : ℝ), Real.exp (-a * y) * φ y) =
      ∫ y in Ioi (0 : ℝ), Real.exp (-a * y) * φ (-y) := Complex.ofReal_injective heq'
  have hsub_zero : (∫ y in Ioi (0 : ℝ), diffR y) = 0 := by
    have hdiff_eq : diffR = fun y ↦ Real.exp (-a * y) * φ y - Real.exp (-a * y) * φ (-y) := by
      ext y; simp [diffR, mul_sub]
    rw [hdiff_eq, integral_sub hφ_int_pos hφ_int_neg, hreal_eq, sub_self]
  exact hdiffR_ne hsub_zero

end Papers.arxiv_2504_18303
