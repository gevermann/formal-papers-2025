module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. W. Burby, D. A. Kaltsas, P. J. Morrison,
   E. Tassi, G. N. Throumoulopoulos, "Hamiltonian formulation of the quasineutral Vlasov-Poisson
   system", arXiv:2506.21415 (v2), https://arxiv.org/abs/2506.21415. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_21415.QNVPHamiltonian

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.Module.Basic

/-!
# Hamilton's Equations and Hamiltonian Formulation of the QNVP System

This module completes Section III (`manuscript.tex:333-335, 412-429`) of `arXiv:2506.21415v2`,
under standard Lean axioms:

1. **Hamilton's equations on $\Sigma$** (`manuscript.tex:412-427`):
   `qnvpBracketCovec_density_hamiltonian`, `qnvpBracketCovec_momentum_hamiltonian`, and
   `qnvpBracketCovec_kinetic_hamiltonian`.
2. **Proposition 2 (Hamiltonian formulation on $\Sigma$)** (`hamiltonian_formulation_proposition`,
   `manuscript.tex:333-335`): equivalence between `IsQNVPSolution` and the slow-manifold
   Hamiltonian pairing identity $\{F, \mathcal{H}_\Sigma\}_\Sigma =
   \langle (\dot{n}_0, \dot{\bm{\pi}}, \dot{\varrho}), \delta F\rangle$.
3. **Non-vacuity witness**: `nonvacuity_propositions_1_and_2` exhibiting concrete non-trivial
   parameters simultaneously satisfying all hypotheses of Propositions 1 and 2 with
   `qnvpBracketCovec ≠ 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_21415

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace

/-! ### 4. Hamilton's Equations and Proposition 2 (`hamiltonian_formulation_proposition`) -/

private lemma velPartial_half_n0_norm_sq (n₀ : ℝ) (i : Fin 2) (z : Torus2) (ξ : Vec2) :
    velPartial i (fun (_ : Torus2) (η : Vec2) ↦ 2⁻¹ * n₀ * ‖η‖ ^ 2) z ξ = n₀ * ξ i := by
  rw [velPartial_def, show (fun s : ℝ ↦ 2⁻¹ * n₀ * ‖ξ + s • EuclideanSpace.single i (1 : ℝ)‖ ^ 2) =
      fun s : ℝ ↦ 2⁻¹ * n₀ * (‖ξ‖ ^ 2 + 2 * ξ i * s + s ^ 2) from funext fun s ↦ by
    congr 1; rw [norm_sq_vec2_eq, norm_sq_vec2_eq]; fin_cases i <;> simp <;> ring]
  have ha : HasDerivAt (fun s : ℝ ↦ 2 * ξ i * s) (2 * ξ i) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * ξ i)
  have hb : HasDerivAt (fun s : ℝ ↦ s ^ 2) 0 0 := by simpa using hasDerivAt_pow 2 (0 : ℝ)
  simpa [mul_assoc] using (((hasDerivAt_const (0 : ℝ) (‖ξ‖ ^ 2)).fun_add ha).fun_add hb
    |>.const_mul (2⁻¹ * n₀)).deriv.trans (by ring)

private lemma phaseSpatialGrad_half_n0_norm_sq (n₀ : ℝ) :
    phaseSpatialGrad (fun (_ : Torus2) (ξ : Vec2) ↦ 2⁻¹ * n₀ * ‖ξ‖ ^ 2) = 0 := by
  ext z ξ i; simp [phaseSpatialGrad_apply, phaseSpatialPartial_def]

private lemma phaseSpatialGrad_zero' : phaseSpatialGrad (0 : PhaseFn) = 0 := by
  ext z ξ i; simp [phaseSpatialGrad_apply, phaseSpatialPartial_def]

private lemma velGrad_zero' : velGrad (0 : PhaseFn) = 0 := by
  ext z ξ i; simp [velGrad_apply, velPartial_def]

private lemma velVecMoment_zero' (ϱ : PhaseFn) : velVecMoment (0 : PhaseVec) ϱ = 0 := by
  ext z i; simp [velVecMoment_apply]

private lemma velStressMat_zero' (ϱ : PhaseFn) :
    (fun z : Torus2 ↦ Matrix.of fun i j : Fin 2 ↦
      velMoment (fun w ξ ↦ velPartial i (0 : PhaseFn) w ξ * ξ j) ϱ z) = 0 := by
  ext z i j; simp [velMoment_def]

private lemma velStressMat_half_n0_norm_sq (n₀ : ℝ) (ϱ : PhaseFn) :
    (fun z : Torus2 ↦ Matrix.of fun i j : Fin 2 ↦
      velMoment (fun w ξ ↦ velPartial i (fun _ η ↦ 2⁻¹ * n₀ * ‖η‖ ^ 2) w ξ * ξ j) ϱ z) =
      fun z ↦ n₀ • velSecondMoment ϱ z := by
  ext z i j; simp only [Matrix.of_apply, velMoment_def, velPartial_half_n0_norm_sq,
    Matrix.smul_apply, smul_eq_mul, velSecondMoment_apply]
  rw [show (fun ξ ↦ n₀ * ξ i * ξ j * ϱ z ξ) = fun ξ ↦ n₀ * (ξ i * ξ j * ϱ z ξ) from
    funext fun ξ ↦ by ring, integral_const_mul]

/-- Density component of Hamilton's equations on $\Sigma$ (`manuscript.tex:414`): testing with
$F = \int \psi_0 n_0\,d\bm{q}$ yields $\{F, \mathcal{H}_\Sigma\}_\Sigma = 0$, recovering
$\partial_t n_0 = 0$ (`qn_cont`). -/
theorem qnvpBracketCovec_density_hamiltonian (ε : ℝ) (B : Torus2 → ℝ) (ψ₀ n₀ : ℝ)
    (vField : Torus2 → Vec2) (ϱ : PhaseFn) :
    qnvpBracketCovec ε B ((fun _ ↦ ψ₀, (0 : Torus2 → Vec2)), (0 : PhaseFn))
      (qnvpHamiltonianCovec n₀ vField ϱ) n₀ vField ϱ = 0 := by
  simp [qnvpBracketCovec_def, velGrad_def, phaseSpatialGrad_def, velPartial_def,
    velVecMoment_def, torusTensorDiv_def, velMoment_def]

/-- Momentum component of Hamilton's equations on $\Sigma$ (`manuscript.tex:416-420`): testing with
a smooth divergence-free vector field $\bm{w}$ yields $\{F, \mathcal{H}_\Sigma\}_\Sigma =
\int \bm{w} \cdot (\Pi(B\mathbb{J}\bm{\pi}) - \epsilon\Pi(\partial_{\bm{q}}\cdot\bm{T}))\,
d\bm{q}$, recovering `qn_vorticity`. -/
theorem qnvpBracketCovec_momentum_hamiltonian (ε : ℝ) {B : Torus2 → ℝ} (hB : IsSmoothTorus B)
    {n₀ : ℝ} (hn₀ : n₀ ≠ 0) {vField : Torus2 → Vec2} (hv : IsSmoothTorusVec vField)
    (hv_div : ∀ z, torusDiv vField z = 0) {ϱ : PhaseFn} (hϱ : IsSchwartzPhase ϱ)
    {wField : Torus2 → Vec2} (hw : IsSmoothTorusVec wField)
    (hw_div : ∀ z, torusDiv wField z = 0) :
    qnvpBracketCovec ε B ((0, wField), 0) (qnvpHamiltonianCovec n₀ vField ϱ) n₀ vField ϱ =
      ∫ z, ⟪wField z, lerayProj (fun y ↦ B y • rotJ (vField y)) z -
        ε • lerayProj (torusTensorDiv (fluidStressTensor (fun _ ↦ n₀) vField ϱ)) z⟫_ℝ
        ∂torusMeasure := by
  let Ω₀ : Torus2 → ℝ := fluidVorticity (fun _ ↦ n₀) vField
  have hΩ₀ := (isSmoothTorus_const n₀).fluidVorticity (fun _ ↦ hn₀) hv
  have hT1_pt : (fun z ↦ (B z - ε * Ω₀ z) * ⟪wField z, rotJ (n₀⁻¹ • vField z)⟫_ℝ * n₀) =
      fun z ↦ ⟪wField z, B z • rotJ (vField z)⟫_ℝ - ε * ⟪wField z, Ω₀ z • rotJ (vField z)⟫_ℝ :=
    funext fun z ↦ by
      rw [map_smul, inner_smul_right, inner_smul_right, inner_smul_right]
      have : (B z - ε * Ω₀ z) * (n₀⁻¹ * ⟪wField z, rotJ (vField z)⟫_ℝ) * n₀ =
          (B z - ε * Ω₀ z) * (n₀⁻¹ * n₀) * ⟪wField z, rotJ (vField z)⟫_ℝ := by ring
      rw [this, inv_mul_cancel₀ hn₀, mul_one]; ring
  have hBrot_sm := IsSmoothTorusVec.smul_fun hB hv.rotJ
  have hΩrot_sm := IsSmoothTorusVec.smul_fun hΩ₀ hv.rotJ
  have hvel2_sm := (IsSmoothTorusMat.smul_fun (isSmoothTorus_const n₀)
    hϱ.isSmoothTorusMat_velSecondMoment).torusTensorDiv
  have hdyad_sm :=
    (IsSmoothTorusMat.smul_fun (isSmoothTorus_const n₀⁻¹) (hv.dyad hv)).torusTensorDiv
  have hstress_sm :=
    (isSmoothTorusMat_fluidStressTensor (isSmoothTorus_const n₀) (fun _ ↦ hn₀) hv hϱ).torusTensorDiv
  have hΩ_to_dyad : (∫ z, ⟪wField z, Ω₀ z • rotJ (vField z)⟫_ℝ ∂torusMeasure) =
      ∫ z, ⟪wField z, torusTensorDiv (fun y ↦ n₀⁻¹ • dyad (vField y) (vField y)) z⟫_ℝ
        ∂torusMeasure := by
    have hgrad_sm : IsSmoothTorus (fun y ↦ (2⁻¹ * n₀⁻¹) * ‖vField y‖ ^ 2) := by
      have heq : (fun y ↦ (2⁻¹ * n₀⁻¹) * ‖vField y‖ ^ 2) =
          fun y ↦ (2⁻¹ * n₀⁻¹) * ⟪vField y, vField y⟫_ℝ :=
        funext fun y ↦ by rw [real_inner_self_eq_norm_sq]
      rw [heq]; exact (hv.inner_fun hv).const_mul (2⁻¹ * n₀⁻¹)
    rw [show (fun z ↦ ⟪wField z, torusTensorDiv (fun y ↦ n₀⁻¹ • dyad (vField y) (vField y)) z⟫_ℝ) =
        fun z ↦ ⟪torusGrad (fun y ↦ (2⁻¹ * n₀⁻¹) * ‖vField y‖ ^ 2) z, wField z⟫_ℝ +
          ⟪wField z, Ω₀ z • rotJ (vField z)⟫_ℝ from funext fun z ↦ by
        rw [torusTensorDiv_dyad_divFree hn₀ hv hv_div z, inner_add_right, torusGrad_const_mul,
          real_inner_comm (wField z)],
      integral_add (hgrad_sm.torusGrad.inner_fun hw).integrable (hw.inner_fun hΩrot_sm).integrable,
      integral_torusGrad_inner_eq_zero_of_divFree hgrad_sm hw hw_div, zero_add]
  have hleray1 : (∫ z, ⟪wField z, B z • rotJ (vField z)⟫_ℝ ∂torusMeasure) =
      ∫ z, ⟪wField z, lerayProj (fun y ↦ B y • rotJ (vField y)) z⟫_ℝ ∂torusMeasure := by
    rw [show (fun z ↦ ⟪wField z, B z • rotJ (vField z)⟫_ℝ) =
          fun z ↦ ⟪B z • rotJ (vField z), wField z⟫_ℝ from
        funext fun z ↦ real_inner_comm _ _,
      show (fun z ↦ ⟪wField z, lerayProj (fun y ↦ B y • rotJ (vField y)) z⟫_ℝ) =
          fun z ↦ ⟪lerayProj (fun y ↦ B y • rotJ (vField y)) z, wField z⟫_ℝ from
        funext fun z ↦ real_inner_comm _ _]
    exact (integral_inner_lerayProj_of_divFree hBrot_sm hw hw_div).symm
  have hleray2 : (∫ z, ⟪wField z, torusTensorDiv (fluidStressTensor (fun _ ↦ n₀) vField ϱ) z⟫_ℝ
        ∂torusMeasure) =
      ∫ z, ⟪wField z, lerayProj (torusTensorDiv (fluidStressTensor (fun _ ↦ n₀) vField ϱ)) z⟫_ℝ
        ∂torusMeasure := by
    rw [show (fun z ↦
            ⟪wField z, torusTensorDiv (fluidStressTensor (fun _ ↦ n₀) vField ϱ) z⟫_ℝ) =
          fun z ↦
            ⟪torusTensorDiv (fluidStressTensor (fun _ ↦ n₀) vField ϱ) z, wField z⟫_ℝ from
        funext fun z ↦ real_inner_comm _ _,
      show (fun z ↦ ⟪wField z,
            lerayProj (torusTensorDiv (fluidStressTensor (fun _ ↦ n₀) vField ϱ)) z⟫_ℝ) =
          fun z ↦ ⟪lerayProj (torusTensorDiv (fluidStressTensor (fun _ ↦ n₀) vField ϱ)) z,
            wField z⟫_ℝ from
        funext fun z ↦ real_inner_comm _ _]
    exact (integral_inner_lerayProj_of_divFree hstress_sm hw hw_div).symm
  have h0_mul : (fun w ξ ↦ n₀⁻¹ * (0 : PhaseFn) w ξ) = 0 := by ext; simp
  have htd0 : torusTensorDiv (0 : Torus2 → Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
    ext z j; simp [torusTensorDiv_apply]
  rw [qnvpBracketCovec_def, qnvpHamiltonianCovec_def]; dsimp only
  rw [velStressMat_half_n0_norm_sq, phaseSpatialGrad_half_n0_norm_sq, h0_mul, velGrad_zero',
    phaseSpatialGrad_zero', velStressMat_zero', velVecMoment_zero', htd0]
  simp only [Pi.zero_apply, zero_mul, integral_zero, inner_zero_left, inner_zero_right, sub_zero,
    mul_zero, add_zero]
  change (∫ z, (B z - ε * Ω₀ z) * ⟪wField z, rotJ (n₀⁻¹ • vField z)⟫_ℝ * n₀ ∂torusMeasure) -
      (ε * ∫ z, ⟪wField z, torusTensorDiv (fun w ↦ n₀ • velSecondMoment ϱ w) z⟫_ℝ ∂torusMeasure) =
    _
  rw [hT1_pt, integral_sub (hw.inner_fun hBrot_sm).integrable
      ((hw.inner_fun hΩrot_sm).const_mul ε).integrable, integral_const_mul, hΩ_to_dyad]
  have hrhs_eq : (∫ z, ⟪wField z, lerayProj (fun y ↦ B y • rotJ (vField y)) z -
        ε • lerayProj (torusTensorDiv (fluidStressTensor (fun _ ↦ n₀) vField ϱ)) z⟫_ℝ
        ∂torusMeasure) =
      (∫ z, ⟪wField z, lerayProj (fun y ↦ B y • rotJ (vField y)) z⟫_ℝ ∂torusMeasure) -
        ε * ∫ z, ⟪wField z, lerayProj (torusTensorDiv (fluidStressTensor (fun _ ↦ n₀) vField ϱ))
          z⟫_ℝ ∂torusMeasure := by
    simp_rw [inner_sub_right, inner_smul_right]
    rw [integral_sub (hw.inner_fun hBrot_sm.lerayProj).integrable
        ((hw.inner_fun hstress_sm.lerayProj).const_mul ε).integrable, integral_const_mul]
  have hstress_add : (∫ z, ⟪wField z, torusTensorDiv (fluidStressTensor (fun _ ↦ n₀) vField ϱ) z⟫_ℝ
        ∂torusMeasure) =
      (∫ z, ⟪wField z, torusTensorDiv (fun y ↦ n₀⁻¹ • dyad (vField y) (vField y)) z⟫_ℝ
        ∂torusMeasure) +
      ∫ z, ⟪wField z, torusTensorDiv (fun y ↦ n₀ • velSecondMoment ϱ y) z⟫_ℝ ∂torusMeasure := by
    simp_rw [torusTensorDiv_fluidStressTensor (isSmoothTorus_const n₀) (fun _ ↦ hn₀) hv hϱ,
      inner_add_right]
    exact integral_add (hw.inner_fun hdyad_sm).integrable (hw.inner_fun hvel2_sm).integrable
  rw [hleray1, hrhs_eq, ← hleray2, hstress_add]; ring

private lemma velDiv_add {F G : PhaseVec} (hF : ∀ i, IsSmoothPhase (fun z ξ ↦ F z ξ i))
    (hG : ∀ i, IsSmoothPhase (fun z ξ ↦ G z ξ i)) (z : Torus2) (ξ : Vec2) :
    velDiv (fun w η ↦ F w η + G w η) z ξ = velDiv F z ξ + velDiv G z ξ := by
  simp only [velDiv_def, PiLp.add_apply, velPartial_add (hF 0) (hG 0), velPartial_add (hF 1) (hG 1)]
  ring

private lemma velDiv_const_smul (c : ℝ) (F : PhaseVec) (z : Torus2) (ξ : Vec2) :
    velDiv (fun w η ↦ c • F w η) z ξ = c * velDiv F z ξ := by
  have hc : ∀ i : Fin 2, velPartial i (fun w η ↦ c * F w η i) z ξ =
      c * velPartial i (fun w η ↦ F w η i) z ξ := fun i ↦ by simp [velPartial_def]
  simp only [velDiv_def, PiLp.smul_apply, smul_eq_mul, hc]; ring

private lemma velDiv_neg (F : PhaseVec) (z : Torus2) (ξ : Vec2) :
    velDiv (fun w η ↦ -F w η) z ξ = -velDiv F z ξ := by
  rw [show (fun w η ↦ -F w η) = fun w η ↦ (-1 : ℝ) • F w η from by ext w η i; simp,
    velDiv_const_smul]; ring

private lemma integral_phase_inner_phaseSpatialGrad_eq {G : PhaseVec}
    (hG : ∀ i : Fin 2, IsSchwartzPhase (fun w η ↦ G w η i))
    {χ : PhaseFn} (hχ : IsPolyGrowthPhase χ) :
    (∫ z, ∫ ξ, ⟪phaseSpatialGrad χ z ξ, G z ξ⟫_ℝ ∂volume ∂torusMeasure) =
      -∫ z, ∫ ξ, χ z ξ * phaseSpatialDiv G z ξ ∂volume ∂torusMeasure := by
  have hi_comp : ∀ i : Fin 2, (∫ z, ∫ ξ, phaseSpatialPartial i χ z ξ * G z ξ i
      ∂volume ∂torusMeasure) =
      -∫ z, ∫ ξ, χ z ξ * phaseSpatialPartial i (fun w η ↦ G w η i) z ξ
        ∂volume ∂torusMeasure := fun i ↦ by
    rw [integral_torus_vel_comm ((hχ.phaseSpatialPartial i).mul_isSchwartzPhase (hG i)),
      integral_torus_vel_comm (hχ.mul_isSchwartzPhase ((hG i).phaseSpatialPartial i)),
      ← integral_neg]
    congr 1; ext ξ; simp only [phaseSpatialPartial_def]
    exact integral_torusPartial_mul (hχ.isSmoothPhase.smooth_spatial ξ)
      ((hG i).isSmoothPhase.smooth_spatial ξ) i
  have hL0 := (hχ.phaseSpatialPartial 0).mul_isSchwartzPhase (hG 0)
  have hL1 := (hχ.phaseSpatialPartial 1).mul_isSchwartzPhase (hG 1)
  have hR0 := hχ.mul_isSchwartzPhase ((hG 0).phaseSpatialPartial 0)
  have hR1 := hχ.mul_isSchwartzPhase ((hG 1).phaseSpatialPartial 1)
  simp_rw [show ∀ z ξ, ⟪phaseSpatialGrad χ z ξ, G z ξ⟫_ℝ =
      phaseSpatialPartial 0 χ z ξ * G z ξ 0 + phaseSpatialPartial 1 χ z ξ * G z ξ 1 from
    fun z ξ ↦ by simp [inner_vec2_eq],
    fun z ↦ integral_add (hL0.integrable_vel z) (hL1.integrable_vel z)]
  simp_rw [show ∀ z ξ, χ z ξ * phaseSpatialDiv G z ξ =
      χ z ξ * phaseSpatialPartial 0 (fun w η ↦ G w η 0) z ξ +
        χ z ξ * phaseSpatialPartial 1 (fun w η ↦ G w η 1) z ξ from
    fun z ξ ↦ by simp [phaseSpatialDiv_def, torusDiv_def, phaseSpatialPartial_def]; ring,
    fun z ↦ integral_add (hR0.integrable_vel z) (hR1.integrable_vel z)]
  rw [integral_add hL0.isSmoothTorus_integral.integrable hL1.isSmoothTorus_integral.integrable,
    integral_add hR0.isSmoothTorus_integral.integrable hR1.isSmoothTorus_integral.integrable,
    hi_comp 0, hi_comp 1]; ring

private lemma integral_vel_inner_velGrad_mul_eq {V : PhaseVec}
    (hV : ∀ i : Fin 2, IsPolyGrowthPhase (fun w η ↦ V w η i))
    {χ ϱ : PhaseFn} (hχ : IsPolyGrowthPhase χ) (hϱ : IsSchwartzPhase ϱ) :
    (∫ z, ∫ ξ, ⟪velGrad χ z ξ, V z ξ⟫_ℝ * ϱ z ξ ∂volume ∂torusMeasure) =
      -∫ z, ∫ ξ, χ z ξ * velDiv (fun w η ↦ ϱ w η • V w η) z ξ ∂volume ∂torusMeasure := by
  have hV0 := (hV 0).mul_isSchwartzPhase hϱ
  have hV1 := (hV 1).mul_isSchwartzPhase hϱ
  have hpt : ∀ z : Torus2, (∫ ξ, ⟪velGrad χ z ξ, V z ξ⟫_ℝ * ϱ z ξ) =
      -∫ ξ, χ z ξ * velDiv (fun w η ↦ ϱ w η • V w η) z ξ := fun z ↦ by
    rw [show (fun ξ ↦ ⟪velGrad χ z ξ, V z ξ⟫_ℝ * ϱ z ξ) = fun ξ ↦
        velPartial 0 χ z ξ * (V z ξ 0 * ϱ z ξ) + velPartial 1 χ z ξ * (V z ξ 1 * ϱ z ξ) from by
        ext ξ; simp [inner_vec2_eq]; ring,
      integral_add ((hχ.velPartial 0).mul_isSchwartzPhase hV0 |>.integrable_vel z)
        ((hχ.velPartial 1).mul_isSchwartzPhase hV1 |>.integrable_vel z),
      show (fun ξ ↦ χ z ξ * velDiv (fun w η ↦ ϱ w η • V w η) z ξ) = fun ξ ↦
        χ z ξ * velPartial 0 (fun w η ↦ V w η 0 * ϱ w η) z ξ +
          χ z ξ * velPartial 1 (fun w η ↦ V w η 1 * ϱ w η) z ξ from by
        ext ξ; simp only [velDiv_def, PiLp.smul_apply, smul_eq_mul]
        rw [show (fun w η ↦ ϱ w η * V w η 0) = fun w η ↦ V w η 0 * ϱ w η from
            funext₂ fun _ _ ↦ by ring,
          show (fun w η ↦ ϱ w η * V w η 1) = fun w η ↦ V w η 1 * ϱ w η from
            funext₂ fun _ _ ↦ by ring]; ring,
      integral_add (hχ.mul_isSchwartzPhase (hV0.velPartial 0) |>.integrable_vel z)
        (hχ.mul_isSchwartzPhase (hV1.velPartial 1) |>.integrable_vel z),
      integral_velPartial_mul hχ hV0 0 z, integral_velPartial_mul hχ hV1 1 z]; ring
  simp_rw [hpt, integral_neg]

private lemma integral_torus_inner_torusTensorDiv_velMoment_eq {X : Torus2 → Vec2}
    (hX : IsSmoothTorusVec X) {χ ϱ : PhaseFn} (hχ : IsPolyGrowthPhase χ)
    (hϱ : IsSchwartzPhase ϱ) :
    (∫ z, ⟪X z, torusTensorDiv (fun w ↦ Matrix.of fun i j ↦
        velMoment (fun y ξ ↦ velPartial i χ y ξ * ξ j) ϱ w) z⟫_ℝ ∂torusMeasure) =
      ∫ z, ∫ ξ, χ z ξ * velDiv (fun w η ↦
        ϱ w η • torusGrad (fun y ↦ ⟪η, X y⟫_ℝ) w) z ξ ∂volume ∂torusMeasure := by
  have hS : IsSmoothTorusMat (fun w ↦ Matrix.of fun i j ↦
      velMoment (fun y ξ ↦ velPartial i χ y ξ * ξ j) ϱ w) :=
    (isSmoothTorusMat_iff _).mpr fun i j ↦
      (((hχ.velPartial i).mul (isPolyGrowthPhase_velCoord j)).isSmoothTorus_velMoment hϱ)
  rw [integral_torusTensorDiv_inner hX hS]
  have hXs := (isSmoothTorusVec_iff X).mp hX
  have hpt_z : ∀ z : Torus2,
      -(∑ i : Fin 2, ∑ j : Fin 2, torusPartial i (fun w ↦ X w j) z *
          velMoment (fun y ξ ↦ velPartial i χ y ξ * ξ j) ϱ z) =
        ∫ ξ, χ z ξ * velDiv (fun w η ↦ ϱ w η • torusGrad (fun y ↦ ⟪η, X y⟫_ℝ) w) z ξ := fun z ↦ by
    have hgrad_eq : ∀ (i : Fin 2) (w : Torus2) (η : Vec2),
        torusGrad (fun y ↦ ⟪η, X y⟫_ℝ) w i =
          η 0 * torusPartial i (fun y ↦ X y 0) w + η 1 * torusPartial i (fun y ↦ X y 1) w :=
      fun i w η ↦ by
        rw [torusGrad_apply, show (fun y ↦ ⟪η, X y⟫_ℝ) = fun y ↦ η 0 * X y 0 + η 1 * X y 1 from
            funext fun y ↦ inner_vec2_eq η (X y),
          torusPartial_add ((hXs 0).const_mul (η 0)) ((hXs 1).const_mul (η 1)),
          torusPartial_const_mul, torusPartial_const_mul]
    have hvd_eq : ∀ ξ : Vec2, velDiv (fun w η ↦ ϱ w η • torusGrad (fun y ↦ ⟪η, X y⟫_ℝ) w) z ξ =
        ∑ i : Fin 2, ∑ j : Fin 2, torusPartial i (fun w ↦ X w j) z *
          velPartial i (fun w η ↦ η j * ϱ w η) z ξ := fun ξ ↦ by
      have hi : ∀ i : Fin 2, velPartial i (fun w η ↦
            ϱ w η * torusGrad (fun y ↦ ⟪η, X y⟫_ℝ) w i) z ξ =
          ∑ j : Fin 2, torusPartial i (fun w ↦ X w j) z *
            velPartial i (fun w η ↦ η j * ϱ w η) z ξ := fun i ↦ by
        rw [show (fun w η ↦ ϱ w η * torusGrad (fun y ↦ ⟪η, X y⟫_ℝ) w i) = fun w η ↦
              torusPartial i (fun y ↦ X y 0) w * (η 0 * ϱ w η) +
                torusPartial i (fun y ↦ X y 1) w * (η 1 * ϱ w η) from by
            ext w η; rw [hgrad_eq]; ring,
          velPartial_add
            ((((hXs 0).torusPartial i).isPolyGrowthPhase_spatial.isSmoothPhase).mul
              ((isPolyGrowthPhase_velCoord 0).mul_isSchwartzPhase hϱ).isSmoothPhase)
            ((((hXs 1).torusPartial i).isPolyGrowthPhase_spatial.isSmoothPhase).mul
              ((isPolyGrowthPhase_velCoord 1).mul_isSchwartzPhase hϱ).isSmoothPhase),
          velPartial_spatial_mul, velPartial_spatial_mul, Fin.sum_univ_two]
      simp only [velDiv_def, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_two, hi 0, hi 1]
    have hibp : ∀ i j : Fin 2,
        -(torusPartial i (fun w ↦ X w j) z * velMoment (fun y ξ ↦ velPartial i χ y ξ * ξ j) ϱ z) =
          ∫ ξ, χ z ξ * (torusPartial i (fun w ↦ X w j) z *
            velPartial i (fun w η ↦ η j * ϱ w η) z ξ) := fun i j ↦ by
      have hvel :=
        integral_velPartial_mul hχ ((isPolyGrowthPhase_velCoord j).mul_isSchwartzPhase hϱ) i z
      rw [velMoment_def, show (fun ξ ↦ velPartial i χ z ξ * (ξ j * ϱ z ξ)) =
          fun ξ ↦ (velPartial i χ z ξ * ξ j) * ϱ z ξ from funext fun ξ ↦ by ring] at *
      rw [show (∫ ξ, χ z ξ * (torusPartial i (fun w ↦ X w j) z *
            velPartial i (fun w η ↦ η j * ϱ w η) z ξ)) =
          torusPartial i (fun w ↦ X w j) z *
            ∫ ξ, χ z ξ * velPartial i (fun w η ↦ η j * ϱ w η) z ξ from by
        rw [← integral_const_mul]; congr 1; ext ξ; ring, hvel]; ring
    have hsum_s : ∀ i j : Fin 2, IsSchwartzPhase (fun w ξ ↦ χ w ξ *
        (torusPartial i (fun y ↦ X y j) w * velPartial i (fun y η ↦ η j * ϱ y η) w ξ)) :=
      fun i j ↦ hχ.mul_isSchwartzPhase ((((hXs j).torusPartial i).mul_isSchwartzPhase
        (((isPolyGrowthPhase_velCoord j).mul_isSchwartzPhase hϱ).velPartial i)))
    simp_rw [hvd_eq]
    rw [show (fun ξ ↦ χ z ξ * ∑ i : Fin 2, ∑ j : Fin 2,
          torusPartial i (fun w ↦ X w j) z * velPartial i (fun w η ↦ η j * ϱ w η) z ξ) =
        fun ξ ↦ (χ z ξ * (torusPartial 0 (fun w ↦ X w 0) z *
            velPartial 0 (fun w η ↦ η 0 * ϱ w η) z ξ) +
          χ z ξ * (torusPartial 0 (fun w ↦ X w 1) z *
            velPartial 0 (fun w η ↦ η 1 * ϱ w η) z ξ)) +
        (χ z ξ * (torusPartial 1 (fun w ↦ X w 0) z *
            velPartial 1 (fun w η ↦ η 0 * ϱ w η) z ξ) +
          χ z ξ * (torusPartial 1 (fun w ↦ X w 1) z *
            velPartial 1 (fun w η ↦ η 1 * ϱ w η) z ξ)) from funext fun ξ ↦ by
        simp only [Fin.sum_univ_two]; ring,
      integral_add (((hsum_s 0 0).add (hsum_s 0 1)).integrable_vel z)
        (((hsum_s 1 0).add (hsum_s 1 1)).integrable_vel z),
      integral_add ((hsum_s 0 0).integrable_vel z) ((hsum_s 0 1).integrable_vel z),
      integral_add ((hsum_s 1 0).integrable_vel z) ((hsum_s 1 1).integrable_vel z)]
    simp only [Fin.sum_univ_two, ← hibp 0 0, ← hibp 0 1, ← hibp 1 0, ← hibp 1 1]; ring
  rw [← integral_neg]; congr 1; exact funext hpt_z

private lemma isSchwartzPhase_inner_vec {W G : PhaseVec}
    (hW : ∀ i : Fin 2, IsPolyGrowthPhase (fun z ξ ↦ W z ξ i))
    (hG : ∀ i : Fin 2, IsSchwartzPhase (fun z ξ ↦ G z ξ i)) :
    IsSchwartzPhase (fun z ξ ↦ ⟪W z ξ, G z ξ⟫_ℝ) := by
  rw [show (fun z ξ ↦ ⟪W z ξ, G z ξ⟫_ℝ) = fun z ξ ↦ W z ξ 0 * G z ξ 0 + W z ξ 1 * G z ξ 1 from by
    ext z ξ; exact inner_vec2_eq _ _]
  exact ((hW 0).mul_isSchwartzPhase (hG 0)).add ((hW 1).mul_isSchwartzPhase (hG 1))

private lemma isSchwartzPhase_velDiv_smul {ϱ : PhaseFn} (hϱ : IsSchwartzPhase ϱ)
    {V : PhaseVec} (hV : ∀ i : Fin 2, IsPolyGrowthPhase (fun w η ↦ V w η i)) :
    IsSchwartzPhase (velDiv (fun w η ↦ ϱ w η • V w η)) := by
  rw [show velDiv (fun w η ↦ ϱ w η • V w η) = fun z ξ ↦
      velPartial 0 (fun w η ↦ V w η 0 * ϱ w η) z ξ +
      velPartial 1 (fun w η ↦ V w η 1 * ϱ w η) z ξ from by
    ext z ξ; simp [velDiv_def, mul_comm]]
  exact (((hV 0).mul_isSchwartzPhase hϱ).velPartial 0).add
    (((hV 1).mul_isSchwartzPhase hϱ).velPartial 1)

private lemma isSchwartzPhase_qnKineticSpatialFlux_comp (ε n₀ : ℝ) {vField : Torus2 → Vec2}
    (hv : IsSmoothTorusVec vField) {ϱ : PhaseFn} (hϱ : IsSchwartzPhase ϱ) (i : Fin 2) :
    IsSchwartzPhase (fun w η ↦ qnKineticSpatialFlux ε n₀ vField ϱ w η i) := by
  rw [show (fun w η ↦ qnKineticSpatialFlux ε n₀ vField ϱ w η i) = fun w η ↦
      (ε * (n₀⁻¹ * vField w i - velMeanVec ϱ w i)) * ϱ w η + ε * (η i * ϱ w η) from by
    ext w η; simp [qnKineticSpatialFlux_def]; ring]
  exact (((((hv.const_smul n₀⁻¹ |> (isSmoothTorusVec_iff _).mp) i).sub_fun
      ((hϱ.isSmoothTorusVec_velMeanVec |> (isSmoothTorusVec_iff _).mp) i)).const_mul ε)
      |>.mul_isSchwartzPhase hϱ).add
    (((isPolyGrowthPhase_velCoord i).mul_isSchwartzPhase hϱ).const_mul ε)

private lemma isPolyGrowthPhase_vecAdvect_vel {X : Torus2 → Vec2} (hX : IsSmoothTorusVec X)
    (i : Fin 2) : IsPolyGrowthPhase (fun w η ↦ vecAdvect (fun _ ↦ η) X w i) := by
  have hXs := (isSmoothTorusVec_iff X).mp hX
  rw [show (fun w η ↦ vecAdvect (fun _ ↦ η) X w i) = fun w η ↦
      η 0 * torusPartial 0 (fun y ↦ X y i) w + η 1 * torusPartial 1 (fun y ↦ X y i) w from by
    ext w η; simp [vecAdvect_apply]]
  exact ((isPolyGrowthPhase_velCoord 0).mul ((hXs i).torusPartial 0).isPolyGrowthPhase_spatial).add
    ((isPolyGrowthPhase_velCoord 1).mul ((hXs i).torusPartial 1).isPolyGrowthPhase_spatial)

private lemma isPolyGrowthPhase_torusGrad_inner_vel {X : Torus2 → Vec2} (hX : IsSmoothTorusVec X)
    (i : Fin 2) : IsPolyGrowthPhase (fun w η ↦ torusGrad (fun y ↦ ⟪η, X y⟫_ℝ) w i) := by
  have hXs := (isSmoothTorusVec_iff X).mp hX
  rw [show (fun w η ↦ torusGrad (fun y ↦ ⟪η, X y⟫_ℝ) w i) = fun w η ↦
      η 0 * torusPartial i (fun y ↦ X y 0) w + η 1 * torusPartial i (fun y ↦ X y 1) w from by
    ext w η
    rw [torusGrad_apply, show (fun y ↦ ⟪η, X y⟫_ℝ) = fun y ↦ η 0 * X y 0 + η 1 * X y 1 from
        funext fun y ↦ inner_vec2_eq η (X y),
      torusPartial_add ((hXs 0).const_mul (η 0)) ((hXs 1).const_mul (η 1)),
      torusPartial_const_mul, torusPartial_const_mul]]
  exact ((isPolyGrowthPhase_velCoord 0).mul ((hXs 0).torusPartial i).isPolyGrowthPhase_spatial).add
    ((isPolyGrowthPhase_velCoord 1).mul ((hXs 1).torusPartial i).isPolyGrowthPhase_spatial)

private lemma isSchwartzPhase_qnKineticVelFlux_comp (ε : ℝ) {B : Torus2 → ℝ} (hB : IsSmoothTorus B)
    {n₀ : ℝ} (hn₀ : n₀ ≠ 0) {vField : Torus2 → Vec2} (hv : IsSmoothTorusVec vField)
    {ϱ : PhaseFn} (hϱ : IsSchwartzPhase ϱ) (i : Fin 2) :
    IsSchwartzPhase (fun w η ↦ qnKineticVelFlux ε B n₀ vField ϱ w η i) := by
  let Ω₀ : Torus2 → ℝ := fluidVorticity (fun _ ↦ n₀) vField
  have hΩ₀ := (isSmoothTorus_const n₀).fluidVorticity (fun _ ↦ hn₀) hv
  have hmean_sm := hϱ.isSmoothTorusVec_velMeanVec
  have hsec_sm := hϱ.isSmoothTorusMat_velSecondMoment.torusTensorDiv
  have hrot_pg : ∀ j : Fin 2, IsPolyGrowthPhase (fun (_ : Torus2) (η : Vec2) ↦ rotJ η j) :=
    fun j ↦ by fin_cases j <;> [simpa [rotJ_apply_zero] using (isPolyGrowthPhase_velCoord 1).neg;
      simpa [rotJ_apply_one] using isPolyGrowthPhase_velCoord 0]
  have hs := (isSmoothTorusVec_iff _).mp ((hsec_sm.const_smul ε).sub
    (IsSmoothTorusVec.smul_fun (hB.sub_fun (hΩ₀.const_mul ε)) hmean_sm.rotJ))
  have ha := isPolyGrowthPhase_vecAdvect_vel (hv.const_smul n₀⁻¹) i
  have hc := isPolyGrowthPhase_torusGrad_inner_vel hmean_sm i
  rw [show (fun w η ↦ qnKineticVelFlux ε B n₀ vField ϱ w η i) = fun w η ↦
      (((ε • torusTensorDiv (velSecondMoment ϱ) w -
        (B w - ε * Ω₀ w) • rotJ (velMeanVec ϱ w)) i) +
      ((-ε) * vecAdvect (fun _ ↦ η) (fun y ↦ n₀⁻¹ • vField y) w i +
        B w * rotJ η i + ε * torusGrad (fun y ↦ ⟪η, velMeanVec ϱ y⟫_ℝ) w i)) * ϱ w η from by
    ext w η; simp [qnKineticVelFlux_def, Ω₀]; ring]
  exact ((hs i).isPolyGrowthPhase_spatial.add (((ha.const_mul (-ε)).add
    (hB.isPolyGrowthPhase_spatial.mul (hrot_pg i))).add (hc.const_mul ε))).mul_isSchwartzPhase hϱ

private lemma integral_inner_phaseSpatialGrad_eq_fubini {χ ϱ : PhaseFn}
    (hχ : IsPolyGrowthPhase χ) (hϱ : IsSchwartzPhase ϱ) (F : Torus2 → Vec2) :
    (∫ z, ⟪F z, velVecMoment (phaseSpatialGrad χ) ϱ z⟫_ℝ ∂torusMeasure) =
      ∫ z, ∫ ξ, ⟪phaseSpatialGrad χ z ξ, F z⟫_ℝ * ϱ z ξ ∂volume ∂torusMeasure := by
  congr 1; ext z
  rw [show (fun ξ ↦ ⟪phaseSpatialGrad χ z ξ, F z⟫_ℝ * ϱ z ξ) = fun ξ ↦
      F z 0 * (phaseSpatialPartial 0 χ z ξ * ϱ z ξ) +
        F z 1 * (phaseSpatialPartial 1 χ z ξ * ϱ z ξ) from by ext ξ; simp [inner_vec2_eq]; ring,
    integral_add
      (((hχ.phaseSpatialPartial 0).mul_isSchwartzPhase hϱ).integrable_vel z |>.const_mul _)
      (((hχ.phaseSpatialPartial 1).mul_isSchwartzPhase hϱ).integrable_vel z |>.const_mul _),
    integral_const_mul, integral_const_mul, inner_vec2_eq, velVecMoment_apply,
    velVecMoment_apply]; simp [phaseSpatialGrad_apply]

private lemma integral_velVecMoment_velGrad_inner_eq_fubini {χ ϱ : PhaseFn}
    (hχ : IsPolyGrowthPhase χ) (hϱ : IsSchwartzPhase ϱ) (F : Torus2 → Vec2) :
    (∫ z, ⟪velVecMoment (velGrad χ) ϱ z, F z⟫_ℝ ∂torusMeasure) =
      ∫ z, ∫ ξ, ⟪velGrad χ z ξ, F z⟫_ℝ * ϱ z ξ ∂volume ∂torusMeasure := by
  congr 1; ext z
  rw [show (fun ξ ↦ ⟪velGrad χ z ξ, F z⟫_ℝ * ϱ z ξ) = fun ξ ↦
      F z 0 * (velPartial 0 χ z ξ * ϱ z ξ) + F z 1 * (velPartial 1 χ z ξ * ϱ z ξ) from by
      ext ξ; simp [inner_vec2_eq]; ring,
    integral_add (((hχ.velPartial 0).mul_isSchwartzPhase hϱ).integrable_vel z |>.const_mul _)
      (((hχ.velPartial 1).mul_isSchwartzPhase hϱ).integrable_vel z |>.const_mul _),
    integral_const_mul, integral_const_mul, inner_vec2_eq, velVecMoment_apply,
    velVecMoment_apply]; simp [velGrad_apply]; ring

private lemma isSchwartzPhase_phaseSpatialDiv_qnKineticSpatialFlux (ε n₀ : ℝ)
    {vField : Torus2 → Vec2} (hv : IsSmoothTorusVec vField) {ϱ : PhaseFn}
    (hϱ : IsSchwartzPhase ϱ) :
    IsSchwartzPhase (phaseSpatialDiv (qnKineticSpatialFlux ε n₀ vField ϱ)) := by
  have hfl := isSchwartzPhase_qnKineticSpatialFlux_comp ε n₀ hv hϱ
  rw [show phaseSpatialDiv (qnKineticSpatialFlux ε n₀ vField ϱ) = fun z ξ ↦
      phaseSpatialPartial 0 (fun w η ↦ qnKineticSpatialFlux ε n₀ vField ϱ w η 0) z ξ +
      phaseSpatialPartial 1 (fun w η ↦ qnKineticSpatialFlux ε n₀ vField ϱ w η 1) z ξ from by
    ext z ξ; simp [phaseSpatialDiv_def, torusDiv_def, phaseSpatialPartial_def]]
  exact ((hfl 0).phaseSpatialPartial 0).add ((hfl 1).phaseSpatialPartial 1)

private lemma isSchwartzPhase_velDiv_qnKineticVelFlux (ε : ℝ) {B : Torus2 → ℝ}
    (hB : IsSmoothTorus B) {n₀ : ℝ} (hn₀ : n₀ ≠ 0) {vField : Torus2 → Vec2}
    (hv : IsSmoothTorusVec vField) {ϱ : PhaseFn} (hϱ : IsSchwartzPhase ϱ) :
    IsSchwartzPhase (velDiv (qnKineticVelFlux ε B n₀ vField ϱ)) := by
  have hfl := isSchwartzPhase_qnKineticVelFlux_comp ε hB hn₀ hv hϱ
  rw [show velDiv (qnKineticVelFlux ε B n₀ vField ϱ) = fun z ξ ↦
      velPartial 0 (fun w η ↦ qnKineticVelFlux ε B n₀ vField ϱ w η 0) z ξ +
      velPartial 1 (fun w η ↦ qnKineticVelFlux ε B n₀ vField ϱ w η 1) z ξ from by
    ext z ξ; simp [velDiv_def]]
  exact ((hfl 0).velPartial 0).add ((hfl 1).velPartial 1)

private lemma isSchwartzPhase_inner_poly_smooth {W : PhaseVec}
    (hW : ∀ i : Fin 2, IsPolyGrowthPhase (fun z ξ ↦ W z ξ i)) {F : Torus2 → Vec2}
    (hF : IsSmoothTorusVec F) {ϱ : PhaseFn} (hϱ : IsSchwartzPhase ϱ) :
    IsSchwartzPhase (fun z ξ ↦ ⟪W z ξ, F z⟫_ℝ * ϱ z ξ) := by
  have hFc := (isSmoothTorusVec_iff F).mp hF
  rw [show (fun z ξ ↦ ⟪W z ξ, F z⟫_ℝ * ϱ z ξ) =
      fun z ξ ↦ W z ξ 0 * (F z 0 * ϱ z ξ) + W z ξ 1 * (F z 1 * ϱ z ξ) from by
    ext z ξ; simp [inner_vec2_eq]; ring]
  exact ((hW 0).mul_isSchwartzPhase ((hFc 0).mul_isSchwartzPhase hϱ)).add
    ((hW 1).mul_isSchwartzPhase ((hFc 1).mul_isSchwartzPhase hϱ))

/-- Kinetic component of Hamilton's equations on $\Sigma$ (`manuscript.tex:422-427`): testing
with a polynomial-growth phase-space observable $\chi$ yields $\{F, \mathcal{H}_\Sigma\}_\Sigma =
\int\int \chi\,(-(\partial_{\bm{q}}\cdot \bm{J}_q^{\mathrm{QN}} +
\partial_{\bm{\xi}}\cdot \bm{J}_\xi^{\mathrm{QN}}))\,d\bm{\xi}\,d\bm{q}$, recovering `qn_kinetic`.
-/
theorem qnvpBracketCovec_kinetic_hamiltonian (ε : ℝ) {B : Torus2 → ℝ} (hB : IsSmoothTorus B)
    {n₀ : ℝ} (hn₀ : n₀ ≠ 0) {vField : Torus2 → Vec2} (hv : IsSmoothTorusVec vField)
    {ϱ : PhaseFn} (hϱ : IsSchwartzPhase ϱ) {χ : PhaseFn} (hχ : IsPolyGrowthPhase χ) :
    qnvpBracketCovec ε B ((0, 0), χ) (qnvpHamiltonianCovec n₀ vField ϱ) n₀ vField ϱ =
      ∫ z, ∫ ξ, χ z ξ * (-(phaseSpatialDiv (qnKineticSpatialFlux ε n₀ vField ϱ) z ξ +
        velDiv (qnKineticVelFlux ε B n₀ vField ϱ) z ξ)) ∂volume ∂torusMeasure := by
  let Ω₀ : Torus2 → ℝ := fluidVorticity (fun _ ↦ n₀) vField
  have hΩ₀ := (isSmoothTorus_const n₀).fluidVorticity (fun _ ↦ hn₀) hv
  have hmean_sm := hϱ.isSmoothTorusVec_velMeanVec
  have hsec_sm := hϱ.isSmoothTorusMat_velSecondMoment.torusTensorDiv
  have hgrad_hG : ∀ z ξ, velGrad (fun w η ↦ n₀⁻¹ * (2⁻¹ * n₀ * ‖η‖ ^ 2)) z ξ = ξ := fun z ξ ↦ by
    ext i
    rw [velGrad_apply, show (fun w η ↦ n₀⁻¹ * (2⁻¹ * n₀ * ‖η‖ ^ 2)) =
        fun (_ : Torus2) (η : Vec2) ↦ 2⁻¹ * 1 * ‖η‖ ^ 2 from by ext w η; field_simp [hn₀],
      velPartial_half_n0_norm_sq 1 i z ξ, one_mul]
  have hYG : velVecMoment (velGrad (fun w η ↦ n₀⁻¹ * (2⁻¹ * n₀ * ‖η‖ ^ 2))) ϱ =
      velMeanVec ϱ := funext fun z ↦ by ext i; simp [velVecMoment_apply, hgrad_hG, velMeanVec_apply]
  have hYF : velVecMoment (velGrad (fun w η ↦ n₀⁻¹ * χ w η)) ϱ =
      fun z ↦ n₀⁻¹ • velVecMoment (velGrad χ) ϱ z := funext fun z ↦ by
    ext i; simp only [velVecMoment_apply, velGrad_apply, PiLp.smul_apply, smul_eq_mul,
      velPartial_spatial_mul]
    rw [show (fun ξ ↦ n₀⁻¹ * velPartial i χ z ξ * ϱ z ξ) =
        fun ξ ↦ n₀⁻¹ * (velPartial i χ z ξ * ϱ z ξ) from funext fun ξ ↦ by ring,
      integral_const_mul]
  have hQF : velVecMoment (phaseSpatialGrad (fun w η ↦ n₀⁻¹ * χ w η)) ϱ =
      fun z ↦ n₀⁻¹ • velVecMoment (phaseSpatialGrad χ) ϱ z := funext fun z ↦ by
    ext i; simp only [velVecMoment_apply, phaseSpatialGrad_apply, PiLp.smul_apply, smul_eq_mul,
      phaseSpatialPartial_def, torusPartial_const_mul]
    rw [show (fun ξ ↦ n₀⁻¹ * torusPartial i (fun w ↦ χ w ξ) z * ϱ z ξ) =
        fun ξ ↦ n₀⁻¹ * (torusPartial i (fun w ↦ χ w ξ) z * ϱ z ξ) from funext fun ξ ↦ by ring,
      integral_const_mul]
  have hflux_sp_sch := isSchwartzPhase_qnKineticSpatialFlux_comp ε n₀ hv hϱ
  have hT_sp_eq :
      (ε * ∫ z, ⟪n₀⁻¹ • vField z, velVecMoment (phaseSpatialGrad χ) ϱ z⟫_ℝ ∂torusMeasure) +
      (ε * ∫ z, ∫ ξ, ⟪phaseSpatialGrad χ z ξ, ξ⟫_ℝ * ϱ z ξ ∂volume ∂torusMeasure) -
      (ε * ∫ z, ⟪velVecMoment (phaseSpatialGrad χ) ϱ z, velMeanVec ϱ z⟫_ℝ ∂torusMeasure) =
      -∫ z, ∫ ξ, χ z ξ * phaseSpatialDiv (qnKineticSpatialFlux ε n₀ vField ϱ) z ξ
        ∂volume ∂torusMeasure := by
    have hpg_sp : ∀ i : Fin 2, IsPolyGrowthPhase (fun z ξ ↦ phaseSpatialGrad χ z ξ i) :=
      fun i ↦ by simpa only [phaseSpatialGrad_apply] using hχ.phaseSpatialPartial i
    have hsA := isSchwartzPhase_inner_poly_smooth hpg_sp (hv.const_smul n₀⁻¹) hϱ
    have hsB : IsSchwartzPhase (fun z ξ ↦ ⟪phaseSpatialGrad χ z ξ, ξ⟫_ℝ * ϱ z ξ) := by
      rw [show (fun z ξ ↦ ⟪phaseSpatialGrad χ z ξ, ξ⟫_ℝ * ϱ z ξ) =
          fun z ξ ↦ phaseSpatialGrad χ z ξ 0 * (ξ 0 * ϱ z ξ) +
            phaseSpatialGrad χ z ξ 1 * (ξ 1 * ϱ z ξ) from
        funext₂ fun z ξ ↦ by simp only [inner_vec2_eq]; ring]
      exact ((hpg_sp 0).mul_isSchwartzPhase
          ((isPolyGrowthPhase_velCoord 0).mul_isSchwartzPhase hϱ)).add
        ((hpg_sp 1).mul_isSchwartzPhase ((isPolyGrowthPhase_velCoord 1).mul_isSchwartzPhase hϱ))
    have hsC := isSchwartzPhase_inner_poly_smooth hpg_sp hmean_sm hϱ
    have hcomm : (∫ z, ⟪velVecMoment (phaseSpatialGrad χ) ϱ z, velMeanVec ϱ z⟫_ℝ ∂torusMeasure) =
        ∫ z, ⟪velMeanVec ϱ z, velVecMoment (phaseSpatialGrad χ) ϱ z⟫_ℝ ∂torusMeasure := by
      congr 1; ext z; exact real_inner_comm _ _
    rw [integral_inner_phaseSpatialGrad_eq_fubini hχ hϱ, hcomm,
      integral_inner_phaseSpatialGrad_eq_fubini hχ hϱ,
      ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hsA.isSmoothTorus_integral.const_mul ε).integrable
        (hsB.isSmoothTorus_integral.const_mul ε).integrable,
      ← integral_sub ((hsA.isSmoothTorus_integral.const_mul ε).add_fun
        (hsB.isSmoothTorus_integral.const_mul ε)).integrable
        (hsC.isSmoothTorus_integral.const_mul ε).integrable,
      show (∫ z, ((ε * ∫ ξ, ⟪phaseSpatialGrad χ z ξ, n₀⁻¹ • vField z⟫_ℝ * ϱ z ξ) +
          (ε * ∫ ξ, ⟪phaseSpatialGrad χ z ξ, ξ⟫_ℝ * ϱ z ξ) -
          (ε * ∫ ξ, ⟪phaseSpatialGrad χ z ξ, velMeanVec ϱ z⟫_ℝ * ϱ z ξ)) ∂torusMeasure) =
          ∫ z, ∫ ξ, ⟪phaseSpatialGrad χ z ξ, qnKineticSpatialFlux ε n₀ vField ϱ z ξ⟫_ℝ
            ∂volume ∂torusMeasure from by
        congr 1; ext z
        rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
          ← integral_add ((hsA.integrable_vel z).const_mul ε)
            ((hsB.integrable_vel z).const_mul ε),
          ← integral_sub (((hsA.const_mul ε).add (hsB.const_mul ε)).integrable_vel z)
            ((hsC.integrable_vel z).const_mul ε)]
        congr 1; ext ξ
        simp only [qnKineticSpatialFlux_def, inner_smul_right, inner_sub_right, inner_add_right]
        ring,
      integral_phase_inner_phaseSpatialGrad_eq hflux_sp_sch hχ]
  let V₁ : PhaseVec := fun z ξ ↦
    ε • torusTensorDiv (velSecondMoment ϱ) z +
      (B z - ε * Ω₀ z) • rotJ ξ - (B z - ε * Ω₀ z) • rotJ (velMeanVec ϱ z)
  have hrot_pg : ∀ i : Fin 2, IsPolyGrowthPhase (fun (_ : Torus2) (η : Vec2) ↦ rotJ η i) :=
    fun i ↦ by fin_cases i <;> [simpa [rotJ_apply_zero] using (isPolyGrowthPhase_velCoord 1).neg;
      simpa [rotJ_apply_one] using isPolyGrowthPhase_velCoord 0]
  have hV₁ : ∀ i : Fin 2, IsPolyGrowthPhase (fun w η ↦ V₁ w η i) := fun i ↦ by
    have hs := (isSmoothTorusVec_iff _).mp ((hsec_sm.const_smul ε).sub
      (IsSmoothTorusVec.smul_fun (hB.sub_fun (hΩ₀.const_mul ε)) hmean_sm.rotJ))
    rw [show (fun w η ↦ V₁ w η i) = fun w η ↦ (ε • torusTensorDiv (velSecondMoment ϱ) w -
        (B w - ε * Ω₀ w) • rotJ (velMeanVec ϱ w)) i + (B w - ε * Ω₀ w) * rotJ η i from by
      ext w η; simp [V₁]; ring]
    exact (hs i).isPolyGrowthPhase_spatial.add
      ((hB.sub_fun (hΩ₀.const_mul ε)).isPolyGrowthPhase_spatial.mul (hrot_pg i))
  have hT_vel1 :
      (ε * ∫ z, ⟪velVecMoment (velGrad χ) ϱ z, torusTensorDiv (velSecondMoment ϱ) z⟫_ℝ
        ∂torusMeasure) +
      (∫ z, ∫ ξ, (B z - ε * Ω₀ z) * ⟪velGrad χ z ξ, rotJ ξ⟫_ℝ * ϱ z ξ ∂volume ∂torusMeasure) -
      (∫ z, (B z - ε * Ω₀ z) * ⟪velVecMoment (velGrad χ) ϱ z, rotJ (velMeanVec ϱ z)⟫_ℝ
        ∂torusMeasure) =
      -∫ z, ∫ ξ, χ z ξ * velDiv (fun w η ↦ ϱ w η • V₁ w η) z ξ ∂volume ∂torusMeasure := by
    have hpg_vel : ∀ i : Fin 2, IsPolyGrowthPhase (fun z ξ ↦ velGrad χ z ξ i) :=
      fun i ↦ by simpa only [velGrad_apply] using hχ.velPartial i
    have hs1 := isSchwartzPhase_inner_poly_smooth hpg_vel (hsec_sm.const_smul ε) hϱ
    have hs2 : IsSchwartzPhase
        (fun z ξ ↦ ⟪velGrad χ z ξ, (B z - ε * Ω₀ z) • rotJ ξ⟫_ℝ * ϱ z ξ) := by
      rw [show (fun z ξ ↦ ⟪velGrad χ z ξ, (B z - ε * Ω₀ z) • rotJ ξ⟫_ℝ * ϱ z ξ) =
          fun z ξ ↦ velGrad χ z ξ 0 * (((B z - ε * Ω₀ z) * rotJ ξ 0) * ϱ z ξ) +
            velGrad χ z ξ 1 * (((B z - ε * Ω₀ z) * rotJ ξ 1) * ϱ z ξ) from
        funext₂ fun z ξ ↦ by simp only [inner_vec2_eq, PiLp.smul_apply, smul_eq_mul]; ring]
      exact ((hpg_vel 0).mul_isSchwartzPhase
        (((hB.sub_fun (hΩ₀.const_mul ε)).isPolyGrowthPhase_spatial.mul
          (hrot_pg 0)).mul_isSchwartzPhase hϱ)).add
        ((hpg_vel 1).mul_isSchwartzPhase
          (((hB.sub_fun (hΩ₀.const_mul ε)).isPolyGrowthPhase_spatial.mul
            (hrot_pg 1)).mul_isSchwartzPhase hϱ))
    have hs3 := isSchwartzPhase_inner_poly_smooth hpg_vel
      (IsSmoothTorusVec.smul_fun (hB.sub_fun (hΩ₀.const_mul ε)) hmean_sm.rotJ) hϱ
    have hI1 : (ε * ∫ z, ⟪velVecMoment (velGrad χ) ϱ z, torusTensorDiv (velSecondMoment ϱ) z⟫_ℝ
        ∂torusMeasure) = ∫ z, ∫ ξ, ⟪velGrad χ z ξ, ε • torusTensorDiv (velSecondMoment ϱ) z⟫_ℝ *
        ϱ z ξ ∂volume ∂torusMeasure := by
      rw [integral_velVecMoment_velGrad_inner_eq_fubini hχ hϱ, ← integral_const_mul]
      congr 1; ext z; rw [← integral_const_mul]; congr 1; ext ξ; rw [inner_smul_right]; ring
    have hI2 : (∫ z, ∫ ξ, (B z - ε * Ω₀ z) * ⟪velGrad χ z ξ, rotJ ξ⟫_ℝ * ϱ z ξ
        ∂volume ∂torusMeasure) = ∫ z, ∫ ξ, ⟪velGrad χ z ξ, (B z - ε * Ω₀ z) • rotJ ξ⟫_ℝ * ϱ z ξ
        ∂volume ∂torusMeasure := by
      congr 1; ext z; congr 1; ext ξ; rw [inner_smul_right]
    have hI3 : (∫ z, (B z - ε * Ω₀ z) * ⟪velVecMoment (velGrad χ) ϱ z, rotJ (velMeanVec ϱ z)⟫_ℝ
        ∂torusMeasure) = ∫ z, ∫ ξ, ⟪velGrad χ z ξ, (B z - ε * Ω₀ z) • rotJ (velMeanVec ϱ z)⟫_ℝ *
        ϱ z ξ ∂volume ∂torusMeasure := by
      rw [show (fun z ↦ (B z - ε * Ω₀ z) *
          ⟪velVecMoment (velGrad χ) ϱ z, rotJ (velMeanVec ϱ z)⟫_ℝ) =
        fun z ↦ ⟪velVecMoment (velGrad χ) ϱ z, (B z - ε * Ω₀ z) • rotJ (velMeanVec ϱ z)⟫_ℝ from
          funext fun z ↦ by rw [inner_smul_right],
        integral_velVecMoment_velGrad_inner_eq_fubini hχ hϱ]
    rw [hI1, hI2, hI3,
      ← integral_add hs1.isSmoothTorus_integral.integrable hs2.isSmoothTorus_integral.integrable,
      ← integral_sub (hs1.isSmoothTorus_integral.add_fun hs2.isSmoothTorus_integral).integrable
        hs3.isSmoothTorus_integral.integrable,
      show (∫ z, ((∫ ξ, ⟪velGrad χ z ξ, ε • torusTensorDiv (velSecondMoment ϱ) z⟫_ℝ * ϱ z ξ) +
          (∫ ξ, ⟪velGrad χ z ξ, (B z - ε * Ω₀ z) • rotJ ξ⟫_ℝ * ϱ z ξ) -
          (∫ ξ, ⟪velGrad χ z ξ, (B z - ε * Ω₀ z) • rotJ (velMeanVec ϱ z)⟫_ℝ * ϱ z ξ))
          ∂torusMeasure) =
          ∫ z, ∫ ξ, ⟪velGrad χ z ξ, V₁ z ξ⟫_ℝ * ϱ z ξ ∂volume ∂torusMeasure from by
        congr 1; ext z
        rw [← integral_add (hs1.integrable_vel z) (hs2.integrable_vel z),
          ← integral_sub ((hs1.add hs2).integrable_vel z) (hs3.integrable_vel z)]
        congr 1; ext ξ; simp only [V₁, inner_add_right, inner_sub_right]; ring,
      integral_vel_inner_velGrad_mul_eq hV₁ hχ hϱ]
  let V₂ : PhaseVec := fun w η ↦
    -ε • vecAdvect (fun _ ↦ η) (fun y ↦ n₀⁻¹ • vField y) w +
      (ε * Ω₀ w) • rotJ η + ε • torusGrad (fun y ↦ ⟪η, velMeanVec ϱ y⟫_ℝ) w
  have hT_vel2 :
      (ε * ∫ z, ⟪n₀⁻¹ • vField z - velMeanVec ϱ z, torusTensorDiv (fun w ↦ Matrix.of fun i j ↦
          velMoment (fun y ξ ↦ velPartial i χ y ξ * ξ j) ϱ w) z⟫_ℝ ∂torusMeasure) =
      -∫ z, ∫ ξ, χ z ξ * velDiv (fun w η ↦ ϱ w η • V₂ w η) z ξ ∂volume ∂torusMeasure := by
    rw [integral_torus_inner_torusTensorDiv_velMoment_eq ((hv.const_smul n₀⁻¹).sub hmean_sm) hχ hϱ]
    have hgrad_pt : ∀ w η,
        ε • torusGrad (fun y ↦ ⟪η, n₀⁻¹ • vField y - velMeanVec ϱ y⟫_ℝ) w = -(V₂ w η) := by
      intro w η
      rw [show (fun y ↦ ⟪η, n₀⁻¹ • vField y - velMeanVec ϱ y⟫_ℝ) =
          fun y ↦ ⟪η, n₀⁻¹ • vField y⟫_ℝ - ⟪η, velMeanVec ϱ y⟫_ℝ from
          funext fun y ↦ inner_sub_right _ _ _,
        torusGrad_sub ((isSmoothTorusVec_const η).inner_fun (hv.const_smul n₀⁻¹))
          ((isSmoothTorusVec_const η).inner_fun hmean_sm) w,
        grad_inner_eq_vecAdvect_sub_vorticity hn₀ hv η w]
      ext i; simp [V₂, Ω₀]; ring
    have hsm_fl : (fun w η ↦ ε • (ϱ w η •
          torusGrad (fun y ↦ ⟪η, n₀⁻¹ • vField y - velMeanVec ϱ y⟫_ℝ) w)) =
        fun w η ↦ -(ϱ w η • V₂ w η) := by
      ext w η i
      have h := congrArg (fun v : Vec2 ↦ v i) (hgrad_pt w η)
      simp only [PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul] at h ⊢
      linarith [congrArg (fun x ↦ ϱ w η * x) h]
    rw [← integral_const_mul, ← integral_neg]
    congr 1; ext z; rw [← integral_const_mul, ← integral_neg]
    congr 1; ext ξ
    have hvd := velDiv_const_smul ε
      (fun w η ↦ ϱ w η • torusGrad (fun y ↦ ⟪η, n₀⁻¹ • vField y - velMeanVec ϱ y⟫_ℝ) w) z ξ
    rw [hsm_fl, velDiv_neg] at hvd
    rw [← mul_neg, hvd]; ring
  have hV₂ : ∀ i : Fin 2, IsPolyGrowthPhase (fun w η ↦ V₂ w η i) := fun i ↦ by
    have ha := isPolyGrowthPhase_vecAdvect_vel (hv.const_smul n₀⁻¹) i
    have hc := isPolyGrowthPhase_torusGrad_inner_vel hmean_sm i
    rw [show (fun w η ↦ V₂ w η i) = fun w η ↦
        -ε * vecAdvect (fun _ ↦ η) (fun y ↦ n₀⁻¹ • vField y) w i +
          (ε * Ω₀ w) * rotJ η i + ε * torusGrad (fun y ↦ ⟪η, velMeanVec ϱ y⟫_ℝ) w i from by
      ext w η; simp [V₂]]
    exact ((ha.const_mul (-ε)).add
      ((hΩ₀.const_mul ε).isPolyGrowthPhase_spatial.mul (hrot_pg i))).add (hc.const_mul ε)
  have hflux_vel_eq : qnKineticVelFlux ε B n₀ vField ϱ = fun w η ↦ ϱ w η • (V₁ w η + V₂ w η) := by
    ext w η i; simp only [V₁, V₂, qnKineticVelFlux_def, Ω₀, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul]; ring
  have hS_sp :=
    hχ.mul_isSchwartzPhase (isSchwartzPhase_phaseSpatialDiv_qnKineticSpatialFlux ε n₀ hv hϱ)
  have hS_v1 := hχ.mul_isSchwartzPhase (isSchwartzPhase_velDiv_smul hϱ hV₁)
  have hS_v2 := hχ.mul_isSchwartzPhase (isSchwartzPhase_velDiv_smul hϱ hV₂)
  have hS_vel : IsSchwartzPhase
      (fun z ξ ↦ χ z ξ * velDiv (qnKineticVelFlux ε B n₀ vField ϱ) z ξ) := by
    rw [hflux_vel_eq]
    exact hχ.mul_isSchwartzPhase (isSchwartzPhase_velDiv_smul hϱ fun i ↦ (hV₁ i).add (hV₂ i))
  have hbr_eq : qnvpBracketCovec ε B ((0, 0), χ) (qnvpHamiltonianCovec n₀ vField ϱ) n₀ vField ϱ =
      ((ε * ∫ z, ⟪n₀⁻¹ • vField z, velVecMoment (phaseSpatialGrad χ) ϱ z⟫_ℝ ∂torusMeasure) +
        (ε * ∫ z, ∫ ξ, ⟪phaseSpatialGrad χ z ξ, ξ⟫_ℝ * ϱ z ξ ∂volume ∂torusMeasure) -
        (ε * ∫ z, ⟪velVecMoment (phaseSpatialGrad χ) ϱ z, velMeanVec ϱ z⟫_ℝ ∂torusMeasure)) +
      ((ε * ∫ z, ⟪velVecMoment (velGrad χ) ϱ z, torusTensorDiv (velSecondMoment ϱ) z⟫_ℝ
          ∂torusMeasure) +
        (∫ z, ∫ ξ, (B z - ε * Ω₀ z) * ⟪velGrad χ z ξ, rotJ ξ⟫_ℝ * ϱ z ξ
          ∂volume ∂torusMeasure) -
        (∫ z, (B z - ε * Ω₀ z) * ⟪velVecMoment (velGrad χ) ϱ z, rotJ (velMeanVec ϱ z)⟫_ℝ
          ∂torusMeasure)) +
      (ε * ∫ z, ⟪n₀⁻¹ • vField z - velMeanVec ϱ z, torusTensorDiv (fun w ↦ Matrix.of fun i j ↦
          velMoment (fun y ξ ↦ velPartial i χ y ξ * ξ j) ϱ w) z⟫_ℝ ∂torusMeasure) := by
    have hsp_chi : ∀ z ξ, phaseSpatialGrad (fun w η ↦ n₀⁻¹ * χ w η) z ξ =
        n₀⁻¹ • phaseSpatialGrad χ z ξ := fun z ξ ↦ by
      ext i; simp [phaseSpatialGrad_apply, phaseSpatialPartial_def, torusPartial_const_mul]
    have hvel_chi : ∀ z ξ, velGrad (fun w η ↦ n₀⁻¹ * χ w η) z ξ =
        n₀⁻¹ • velGrad χ z ξ := fun z ξ ↦ by ext i; simp [velGrad_apply, velPartial_def]
    have h2 : (∫ z, (-⟪n₀⁻¹ • velVecMoment (velGrad χ) ϱ z,
          torusTensorDiv (fun w ↦ n₀ • velSecondMoment ϱ w) z⟫_ℝ -
          ⟪n₀⁻¹ • vField z - velMeanVec ϱ z, torusTensorDiv (fun w ↦ Matrix.of fun i j ↦
            velMoment (fun y ξ ↦ velPartial i χ y ξ * ξ j) ϱ w) z⟫_ℝ) ∂torusMeasure) =
        -(∫ z, ⟪velVecMoment (velGrad χ) ϱ z,
            torusTensorDiv (velSecondMoment ϱ) z⟫_ℝ ∂torusMeasure) -
          ∫ z, ⟪n₀⁻¹ • vField z - velMeanVec ϱ z, torusTensorDiv (fun w ↦ Matrix.of fun i j ↦
            velMoment (fun y ξ ↦ velPartial i χ y ξ * ξ j) ϱ w) z⟫_ℝ ∂torusMeasure := by
      have hp1 : (fun z ↦ -⟪n₀⁻¹ • velVecMoment (velGrad χ) ϱ z,
            torusTensorDiv (fun w ↦ n₀ • velSecondMoment ϱ w) z⟫_ℝ) =
          fun z ↦ -⟪velVecMoment (velGrad χ) ϱ z,
            torusTensorDiv (velSecondMoment ϱ) z⟫_ℝ := funext fun z ↦ by
        rw [torusTensorDiv_const_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
        have : -(n₀⁻¹ * (n₀ * ⟪velVecMoment (velGrad χ) ϱ z,
            torusTensorDiv (velSecondMoment ϱ) z⟫_ℝ)) = -((n₀⁻¹ * n₀) *
            ⟪velVecMoment (velGrad χ) ϱ z, torusTensorDiv (velSecondMoment ϱ) z⟫_ℝ) := by ring
        rw [this, inv_mul_cancel₀ hn₀, one_mul]
      have hS_sm : IsSmoothTorusMat (fun w ↦ Matrix.of fun i j ↦
          velMoment (fun y ξ ↦ velPartial i χ y ξ * ξ j) ϱ w) :=
        (isSmoothTorusMat_iff _).mpr fun i j ↦
          (((hχ.velPartial i).mul (isPolyGrowthPhase_velCoord j)).isSmoothTorus_velMoment hϱ)
      have hvel_sm : IsSmoothTorusVec (velVecMoment (velGrad χ) ϱ) :=
        hϱ.isSmoothTorusVec_velVecMoment fun i ↦ by
          simpa only [velGrad_apply] using hχ.velPartial i
      rw [show (fun z ↦ -⟪n₀⁻¹ • velVecMoment (velGrad χ) ϱ z,
            torusTensorDiv (fun w ↦ n₀ • velSecondMoment ϱ w) z⟫_ℝ -
            ⟪n₀⁻¹ • vField z - velMeanVec ϱ z, torusTensorDiv (fun w ↦ Matrix.of fun i j ↦
              velMoment (fun y ξ ↦ velPartial i χ y ξ * ξ j) ϱ w) z⟫_ℝ) =
          fun z ↦ -⟪velVecMoment (velGrad χ) ϱ z,
              torusTensorDiv (velSecondMoment ϱ) z⟫_ℝ -
            ⟪n₀⁻¹ • vField z - velMeanVec ϱ z, torusTensorDiv (fun w ↦ Matrix.of fun i j ↦
              velMoment (fun y ξ ↦ velPartial i χ y ξ * ξ j) ϱ w) z⟫_ℝ from
          funext fun z ↦ by rw [congr_fun hp1 z],
        integral_sub (hvel_sm.inner_fun hsec_sm).neg_fun.integrable
          (((hv.const_smul n₀⁻¹).sub hmean_sm).inner_fun hS_sm.torusTensorDiv).integrable,
        integral_neg]
    have h3 : (∫ z, ∫ ξ, ⟪n₀⁻¹ • phaseSpatialGrad χ z ξ, ξ⟫_ℝ * (n₀ * ϱ z ξ)
          ∂volume ∂torusMeasure) =
        ∫ z, ∫ ξ, ⟪phaseSpatialGrad χ z ξ, ξ⟫_ℝ * ϱ z ξ ∂volume ∂torusMeasure := by
      congr 1; ext z; congr 1; ext ξ; rw [inner_smul_left, RCLike.conj_to_real]; field_simp [hn₀]
    have h4 : (∫ z, ∫ ξ, (B z - ε * Ω₀ z) * ⟪n₀⁻¹ • velGrad χ z ξ, rotJ ξ⟫_ℝ * (n₀ * ϱ z ξ)
          ∂volume ∂torusMeasure) =
        ∫ z, ∫ ξ, (B z - ε * Ω₀ z) * ⟪velGrad χ z ξ, rotJ ξ⟫_ℝ * ϱ z ξ
          ∂volume ∂torusMeasure := by
      congr 1; ext z; congr 1; ext ξ; rw [inner_smul_left, RCLike.conj_to_real]; field_simp [hn₀]
    have h5 : (∫ z, ⟪n₀⁻¹ • velVecMoment (phaseSpatialGrad χ) ϱ z, velMeanVec ϱ z⟫_ℝ * n₀
          ∂torusMeasure) =
        ∫ z, ⟪velVecMoment (phaseSpatialGrad χ) ϱ z, velMeanVec ϱ z⟫_ℝ ∂torusMeasure := by
      congr 1; ext z; rw [inner_smul_left, RCLike.conj_to_real]; field_simp [hn₀]
    have h6 : (∫ z, (B z - ε * Ω₀ z) *
          ⟪n₀⁻¹ • velVecMoment (velGrad χ) ϱ z, rotJ (velMeanVec ϱ z)⟫_ℝ * n₀ ∂torusMeasure) =
        ∫ z, (B z - ε * Ω₀ z) * ⟪velVecMoment (velGrad χ) ϱ z, rotJ (velMeanVec ϱ z)⟫_ℝ
          ∂torusMeasure := by
      congr 1; ext z; rw [inner_smul_left, RCLike.conj_to_real]; field_simp [hn₀]
    have hG2_sp : phaseSpatialGrad (fun w ξ ↦ n₀⁻¹ * (2⁻¹ * n₀ * ‖ξ‖ ^ 2)) = 0 := by
      ext z ξ i; simp [phaseSpatialGrad_apply, phaseSpatialPartial_def]
    rw [qnvpBracketCovec_def]; dsimp only
    rw [qnvpHamiltonianCovec_def]; dsimp only
    rw [velStressMat_half_n0_norm_sq, hYG, hYF, hQF, phaseSpatialGrad_half_n0_norm_sq, hG2_sp,
      velVecMoment_zero']
    simp_rw [hsp_chi, hvel_chi, hgrad_hG]
    simp only [Pi.zero_apply, inner_zero_left, inner_neg_left, zero_sub, sub_zero, mul_zero,
      integral_zero, zero_mul]
    rw [show (∫ z, (-⟪n₀⁻¹ • vField z, velVecMoment (phaseSpatialGrad χ) ϱ z⟫_ℝ) ∂torusMeasure) =
        -∫ z, ⟪n₀⁻¹ • vField z, velVecMoment (phaseSpatialGrad χ) ϱ z⟫_ℝ ∂torusMeasure from
        integral_neg _,
      h2, h3, h4, h5, h6]; ring
  rw [hbr_eq, hT_sp_eq, hT_vel1, hT_vel2]
  have hs1 : ∀ i, IsSchwartzPhase (fun w η ↦ (ϱ w η • V₁ w η) i) := fun i ↦ by
    rw [show (fun w η ↦ (ϱ w η • V₁ w η) i) = fun w η ↦ V₁ w η i * ϱ w η from
      funext₂ fun _ _ ↦ by simp [mul_comm]]; exact (hV₁ i).mul_isSchwartzPhase hϱ
  have hs2 : ∀ i, IsSchwartzPhase (fun w η ↦ (ϱ w η • V₂ w η) i) := fun i ↦ by
    rw [show (fun w η ↦ (ϱ w η • V₂ w η) i) = fun w η ↦ V₂ w η i * ϱ w η from
      funext₂ fun _ _ ↦ by simp [mul_comm]]; exact (hV₂ i).mul_isSchwartzPhase hϱ
  have hsum_vel : (-∫ z, ∫ ξ, χ z ξ * velDiv (fun w η ↦ ϱ w η • V₁ w η) z ξ ∂volume ∂torusMeasure) +
      (-∫ z, ∫ ξ, χ z ξ * velDiv (fun w η ↦ ϱ w η • V₂ w η) z ξ ∂volume ∂torusMeasure) =
      -∫ z, ∫ ξ, χ z ξ * velDiv (qnKineticVelFlux ε B n₀ vField ϱ) z ξ
        ∂volume ∂torusMeasure := by
    rw [← neg_add, ← integral_add hS_v1.isSmoothTorus_integral.integrable
        hS_v2.isSmoothTorus_integral.integrable]
    congr 1; congr 1; ext z
    rw [← integral_add (hS_v1.integrable_vel z) (hS_v2.integrable_vel z)]
    congr 1; ext ξ
    have hpt_add : velDiv (qnKineticVelFlux ε B n₀ vField ϱ) z ξ =
        velDiv (fun w η ↦ ϱ w η • V₁ w η) z ξ + velDiv (fun w η ↦ ϱ w η • V₂ w η) z ξ := by
      rw [show qnKineticVelFlux ε B n₀ vField ϱ = fun w η ↦ ϱ w η • V₁ w η + ϱ w η • V₂ w η from
        by ext w η i; simp [hflux_vel_eq, smul_add]]
      exact velDiv_add (fun i ↦ (hs1 i).isSmoothPhase) (fun i ↦ (hs2 i).isSmoothPhase) z ξ
    rw [← mul_add, ← hpt_add]
  rw [add_assoc, hsum_vel, ← neg_add,
    ← integral_add hS_sp.isSmoothTorus_integral.integrable hS_vel.isSmoothTorus_integral.integrable,
    ← integral_neg]
  congr 1; ext z
  rw [← integral_add (hS_sp.integrable_vel z) (hS_vel.integrable_vel z), ← integral_neg]
  congr 1; ext ξ; ring

private lemma qnvpBracketCovec_split_left (ε : ℝ) {B : Torus2 → ℝ} (_hB : IsSmoothTorus B)
    {n₀ : ℝ} (_hn₀ : n₀ ≠ 0) {vField : Torus2 → Vec2} (hv : IsSmoothTorusVec vField)
    {ϱ : PhaseFn} (hϱ : IsSchwartzPhase ϱ) {δF : SemidirectAlg} (hδF : IsRegularCovec δF) :
    qnvpBracketCovec ε B δF (qnvpHamiltonianCovec n₀ vField ϱ) n₀ vField ϱ =
      qnvpBracketCovec ε B ((0, δF.1.2), 0) (qnvpHamiltonianCovec n₀ vField ϱ) n₀ vField ϱ +
        qnvpBracketCovec ε B ((0, 0), δF.2) (qnvpHamiltonianCovec n₀ vField ϱ) n₀ vField ϱ := by
  have hδF_r := (isRegularCovec_iff δF).mp hδF
  have hG1_sm : IsSmoothTorusVec (fun z ↦ n₀⁻¹ • vField z) := hv.const_smul n₀⁻¹
  have hG2_pg : IsPolyGrowthPhase (fun (_ : Torus2) (η : Vec2) ↦ 2⁻¹ * n₀ * ‖η‖ ^ 2) := by
    rw [show (fun (_ : Torus2) (η : Vec2) ↦ 2⁻¹ * n₀ * ‖η‖ ^ 2) = fun _ η ↦ (2⁻¹ * n₀) * ‖η‖ ^ 2
      from by ext z η; ring]
    exact isPolyGrowthPhase_norm_sq.const_mul (2⁻¹ * n₀)
  let SG : Torus2 → Matrix (Fin 2) (Fin 2) ℝ := fun z ↦
    Matrix.of fun i j ↦ velMoment (fun w ξ ↦ velPartial i (fun _ η ↦ 2⁻¹ * n₀ * ‖η‖ ^ 2) w ξ *
      ξ j) ϱ z
  let SF : Torus2 → Matrix (Fin 2) (Fin 2) ℝ := fun z ↦
    Matrix.of fun i j ↦ velMoment (fun w ξ ↦ velPartial i δF.2 w ξ * ξ j) ϱ z
  let YF := velVecMoment (velGrad (fun w ξ ↦ n₀⁻¹ * δF.2 w ξ)) ϱ
  let YG := velVecMoment (velGrad (fun w ξ ↦ n₀⁻¹ * (2⁻¹ * n₀ * ‖ξ‖ ^ 2))) ϱ
  let QF := velVecMoment (phaseSpatialGrad δF.2) ϱ
  let QG := velVecMoment (phaseSpatialGrad (fun _ η ↦ 2⁻¹ * n₀ * ‖η‖ ^ 2)) ϱ
  have hSG_sm : IsSmoothTorusVec (torusTensorDiv SG) :=
    ((isSmoothTorusMat_iff _).mpr fun i j ↦ (((hG2_pg.velPartial i).mul
      (isPolyGrowthPhase_velCoord j)).isSmoothTorus_velMoment hϱ)).torusTensorDiv
  have hYF_sm : IsSmoothTorusVec YF := hϱ.isSmoothTorusVec_velVecMoment fun i ↦ by
    simpa only [velGrad_apply] using (hδF_r.2.2.const_mul n₀⁻¹).velPartial i
  have hQF_sm : IsSmoothTorusVec QF := hϱ.isSmoothTorusVec_velVecMoment fun i ↦ by
    simpa only [phaseSpatialGrad_apply] using hδF_r.2.2.phaseSpatialPartial i
  have hQG_sm : IsSmoothTorusVec QG := hϱ.isSmoothTorusVec_velVecMoment fun i ↦ by
    simpa only [phaseSpatialGrad_apply] using hG2_pg.phaseSpatialPartial i
  have hSF_sm : IsSmoothTorusVec (torusTensorDiv SF) :=
    ((isSmoothTorusMat_iff _).mpr fun i j ↦ (((hδF_r.2.2.velPartial i).mul
      (isPolyGrowthPhase_velCoord j)).isSmoothTorus_velMoment hϱ)).torusTensorDiv
  have hYG_sm : IsSmoothTorusVec YG := hϱ.isSmoothTorusVec_velVecMoment fun i ↦ by
    simpa only [velGrad_apply] using (hG2_pg.const_mul n₀⁻¹).velPartial i
  have ht2 : (∫ z, (⟪δF.1.2 z, QG z⟫_ℝ - ⟪n₀⁻¹ • vField z, QF z⟫_ℝ) ∂torusMeasure) =
      (∫ z, ⟪δF.1.2 z, QG z⟫_ℝ ∂torusMeasure) +
      ∫ z, -⟪n₀⁻¹ • vField z, QF z⟫_ℝ ∂torusMeasure := by
    simp_rw [sub_eq_add_neg]
    exact integral_add (hδF_r.2.1.inner_fun hQG_sm).integrable
      (hG1_sm.inner_fun hQF_sm).neg_fun.integrable
  have ht3 : (∫ z, (⟪δF.1.2 z - YF z, torusTensorDiv SG z⟫_ℝ -
        ⟪n₀⁻¹ • vField z - YG z, torusTensorDiv SF z⟫_ℝ) ∂torusMeasure) =
      (∫ z, ⟪δF.1.2 z, torusTensorDiv SG z⟫_ℝ ∂torusMeasure) +
      ∫ z, (-⟪YF z, torusTensorDiv SG z⟫_ℝ -
        ⟪n₀⁻¹ • vField z - YG z, torusTensorDiv SF z⟫_ℝ) ∂torusMeasure := by
    simp_rw [inner_sub_left, show ∀ a b c : ℝ, a - b - c = a + (-b - c) from fun _ _ _ ↦ by ring]
    exact integral_add (hδF_r.2.1.inner_fun hSG_sm).integrable
      ((((hYF_sm.inner_fun hSG_sm).neg_fun).sub_fun
        ((hG1_sm.inner_fun hSF_sm).sub_fun (hYG_sm.inner_fun hSF_sm))).integrable)
  have h0_mul : (fun w ξ ↦ n₀⁻¹ * (0 : PhaseFn) w ξ) = 0 := by ext; simp
  have htd0 : torusTensorDiv (0 : Torus2 → Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
    ext z j; simp [torusTensorDiv_apply]
  rw [qnvpBracketCovec_def, qnvpBracketCovec_def, qnvpBracketCovec_def]
  dsimp only; rw [qnvpHamiltonianCovec_def]; dsimp only
  change _ - ε * (∫ z, (⟪δF.1.2 z, QG z⟫_ℝ - ⟪n₀⁻¹ • vField z, QF z⟫_ℝ) ∂torusMeasure) -
      ε * (∫ z, (⟪δF.1.2 z - YF z, torusTensorDiv SG z⟫_ℝ -
        ⟪n₀⁻¹ • vField z - YG z, torusTensorDiv SF z⟫_ℝ) ∂torusMeasure) + _ + _ - _ - _ =
    (_ - ε * (∫ z, (⟪δF.1.2 z, QG z⟫_ℝ -
        ⟪n₀⁻¹ • vField z, velVecMoment (phaseSpatialGrad 0) ϱ z⟫_ℝ) ∂torusMeasure) -
      ε * (∫ z, (⟪δF.1.2 z - velVecMoment (velGrad (fun w ξ ↦ n₀⁻¹ * (0 : PhaseFn) w ξ)) ϱ z,
          torusTensorDiv SG z⟫_ℝ -
        ⟪n₀⁻¹ • vField z - YG z, torusTensorDiv (fun z ↦ Matrix.of fun i j ↦
          velMoment (fun w ξ ↦ velPartial i (0 : PhaseFn) w ξ * ξ j) ϱ z) z⟫_ℝ) ∂torusMeasure) +
      _ + _ - _ - _) +
    (_ - ε * (∫ z, (⟪(0 : Vec2), QG z⟫_ℝ - ⟪n₀⁻¹ • vField z, QF z⟫_ℝ) ∂torusMeasure) -
      ε * (∫ z, (⟪(0 : Vec2) - YF z, torusTensorDiv SG z⟫_ℝ -
        ⟪n₀⁻¹ • vField z - YG z, torusTensorDiv SF z⟫_ℝ) ∂torusMeasure) + _ + _ - _ - _)
  rw [ht2, ht3, h0_mul, phaseSpatialGrad_zero', velGrad_zero', velStressMat_zero',
    velVecMoment_zero', htd0]
  simp only [Pi.zero_apply, inner_zero_left, inner_zero_right, inner_neg_left, sub_zero, zero_sub,
    mul_zero, integral_zero, zero_mul]
  ring

/-- **Proposition 2 (Hamiltonian formulation on $\Sigma$)** (`manuscript.tex:333-335`):
for smooth curves $(n_0(t), \bm{\pi}(t), \varrho(t)) \in \Sigma$ with regular time derivatives
in $T\Sigma$, $(n_0, \bm{\pi}, \varrho)$ solves the magnetized planar QNVP system (`IsQNVPSolution`)
if and only if $\langle (\dot n_0, \dot{\bm{\pi}}, \dot\varrho), \delta F\rangle =
\{F, \mathcal{H}_\Sigma\}_\Sigma$ for every regular slow-manifold covector $\delta F \in
T_\sigma^*\Sigma$. -/
theorem hamiltonian_formulation_proposition (ε : ℝ) {B : Torus2 → ℝ} (hB : IsSmoothTorus B)
    {n₀ : ℝ → ℝ} (hn₀ : ∀ t, n₀ t ≠ 0)
    {vField : ℝ → Torus2 → Vec2} (hv : ∀ t, IsSmoothTorusVec (vField t))
    (hv_div : ∀ t z, torusDiv (vField t) z = 0)
    {ϱ : ℝ → PhaseFn} (hϱ : ∀ t, IsSchwartzPhase (ϱ t))
    (hv_dt : ∀ t, IsSmoothTorusVec (fun z ↦ deriv (fun s ↦ vField s z) t))
    (hv_dt_div : ∀ t z, torusDiv (fun z ↦ deriv (fun s ↦ vField s z) t) z = 0)
    (hϱ_dt : ∀ t, IsSchwartzPhase (fun z ξ ↦ deriv (fun s ↦ ϱ s z ξ) t)) :
    IsQNVPSolution ε B n₀ vField ϱ ↔
      ∀ t (δF : SemidirectAlg), IsRegularCovec δF → IsSlowManifoldCovec δF →
        sStarPairing (fun _ ↦ deriv n₀ t, fun z ↦ deriv (fun s ↦ vField s z) t,
            fun z ξ ↦ deriv (fun s ↦ ϱ s z ξ) t) δF =
          qnvpBracketCovec ε B δF (qnvpHamiltonianCovec (n₀ t) (vField t) (ϱ t))
            (n₀ t) (vField t) (ϱ t) := by
  have hvort_sm : ∀ t, IsSmoothTorusVec (qnVorticityResidual ε B n₀ vField ϱ t) := fun t ↦ by
    have hs1 := (isSmoothTorusMat_fluidStressTensor (isSmoothTorus_const (n₀ t)) (fun _ ↦ hn₀ t)
      (hv t) (hϱ t)).torusTensorDiv
    have hs2 := IsSmoothTorusVec.smul_fun hB (hv t).rotJ
    rw [show qnVorticityResidual ε B n₀ vField ϱ t = fun z ↦ deriv (fun s ↦ vField s z) t +
        ε • lerayProj (torusTensorDiv (fluidStressTensor (fun _ ↦ n₀ t) (vField t) (ϱ t))) z -
        lerayProj (fun w ↦ B w • rotJ (vField t w)) z from
      funext fun z ↦ qnVorticityResidual_def _ _ _ _ _ _ z]
    exact ((hv_dt t).add (hs1.lerayProj.const_smul ε)).sub hs2.lerayProj
  have hvort_div : ∀ t z, torusDiv (qnVorticityResidual ε B n₀ vField ϱ t) z = 0 := fun t z ↦ by
    have hs1 := (isSmoothTorusMat_fluidStressTensor (isSmoothTorus_const (n₀ t)) (fun _ ↦ hn₀ t)
      (hv t) (hϱ t)).torusTensorDiv
    have hs2 := IsSmoothTorusVec.smul_fun hB (hv t).rotJ
    rw [show qnVorticityResidual ε B n₀ vField ϱ t = fun z ↦ deriv (fun s ↦ vField s z) t +
        ε • lerayProj (torusTensorDiv (fluidStressTensor (fun _ ↦ n₀ t) (vField t) (ϱ t))) z -
        lerayProj (fun w ↦ B w • rotJ (vField t w)) z from
      funext fun z ↦ qnVorticityResidual_def _ _ _ _ _ _ z,
      torusDiv_sub ((hv_dt t).add (hs1.lerayProj.const_smul ε)) hs2.lerayProj z,
      torusDiv_add (hv_dt t) (hs1.lerayProj.const_smul ε) z, torusDiv_const_smul,
      hv_dt_div t z, torusDiv_lerayProj hs1 z, torusDiv_lerayProj hs2 z]; ring
  have hkin_sch : ∀ t, IsSchwartzPhase (qnKineticResidual ε B n₀ vField ϱ t) := fun t ↦ by
    rw [show qnKineticResidual ε B n₀ vField ϱ t = fun z ξ ↦ deriv (fun s ↦ ϱ s z ξ) t +
        phaseSpatialDiv (qnKineticSpatialFlux ε (n₀ t) (vField t) (ϱ t)) z ξ +
        velDiv (qnKineticVelFlux ε B (n₀ t) (vField t) (ϱ t)) z ξ from
      funext₂ fun z ξ ↦ qnKineticResidual_def _ _ _ _ _ _ z ξ]
    exact ((hϱ_dt t).add (isSchwartzPhase_phaseSpatialDiv_qnKineticSpatialFlux ε (n₀ t) (hv t)
      (hϱ t))).add (isSchwartzPhase_velDiv_qnKineticVelFlux ε hB (hn₀ t) (hv t) (hϱ t))
  constructor
  · intro hsol t δF hδF hδF_cov
    rcases (isQNVPSolution_iff _ _ _ _ _).mp hsol with ⟨hcont, _, hvort, hkin⟩
    have hδF_r := (isRegularCovec_iff δF).mp hδF
    have hδF_c := (isSlowManifoldCovec_iff δF).mp hδF_cov
    have hdt_v : ∀ z, deriv (fun s ↦ vField s z) t =
        lerayProj (fun w ↦ B w • rotJ (vField t w)) z -
          ε • lerayProj (torusTensorDiv (fluidStressTensor (fun _ ↦ n₀ t) (vField t) (ϱ t))) z :=
      fun z ↦ by
        have hvz := hvort t z; rw [qnVorticityResidual_def] at hvz
        exact eq_of_sub_eq_zero (by rw [← hvz]; abel)
    have hdt_ϱ : ∀ z ξ, deriv (fun s ↦ ϱ s z ξ) t =
        -(phaseSpatialDiv (qnKineticSpatialFlux ε (n₀ t) (vField t) (ϱ t)) z ξ +
          velDiv (qnKineticVelFlux ε B (n₀ t) (vField t) (ϱ t)) z ξ) := fun z ξ ↦ by
      have hkz := hkin t z ξ; rw [qnKineticResidual_def] at hkz; linarith
    have hdn₀ : deriv n₀ t = 0 := by simpa [qnContResidual_def] using hcont t
    rw [sStarPairing_def]; simp only [hdn₀, mul_zero, integral_zero, zero_add]
    simp_rw [hdt_v, hdt_ϱ]
    rw [← qnvpBracketCovec_momentum_hamiltonian ε hB (hn₀ t) (hv t) (hv_div t) (hϱ t)
        hδF_r.2.1 hδF_c.2,
      ← qnvpBracketCovec_kinetic_hamiltonian ε hB (hn₀ t) (hv t) (hϱ t) hδF_r.2.2,
      ← qnvpBracketCovec_split_left ε hB (hn₀ t) (hv t) (hϱ t) hδF]
  · intro hbr
    refine (isQNVPSolution_iff _ _ _ _ _).mpr ⟨fun t ↦ ?_, hv_div, fun t z ↦ ?_, fun t z ξ ↦ ?_⟩
    · have hreg : IsRegularCovec ((fun _ ↦ (1 : ℝ), (0 : Torus2 → Vec2)), (0 : PhaseFn)) :=
        (isRegularCovec_iff _).mpr ⟨isSmoothTorus_const 1, isSmoothTorusVec_const 0,
          isPolyGrowthPhase_zero⟩
      have hcov : IsSlowManifoldCovec ((fun _ ↦ (1 : ℝ), (0 : Torus2 → Vec2)), (0 : PhaseFn)) :=
        (isSlowManifoldCovec_iff _).mpr ⟨fun z ↦ congr_fun (torusGrad_const 1) z,
          fun z ↦ congr_fun (torusDiv_const 0) z⟩
      have heq := hbr t _ hreg hcov
      rw [qnvpBracketCovec_density_hamiltonian, sStarPairing_def] at heq
      simp only [one_mul, Pi.zero_apply, inner_zero_left, integral_zero, zero_mul, add_zero,
        integral_torusMeasure_const] at heq
      rw [qnContResidual_def]; exact (mul_eq_zero.mp heq).resolve_left (by positivity)
    · refine eq_zero_of_divFree_integral_inner_eq_zero (hvort_sm t) (hvort_div t) (fun w hw hw_div ↦
        ?_) z
      have hreg : IsRegularCovec (((0 : Torus2 → ℝ), w), (0 : PhaseFn)) :=
        (isRegularCovec_iff _).mpr ⟨isSmoothTorus_const 0, hw, isPolyGrowthPhase_zero⟩
      have hcov : IsSlowManifoldCovec (((0 : Torus2 → ℝ), w), (0 : PhaseFn)) :=
        (isSlowManifoldCovec_iff _).mpr ⟨fun y ↦ congr_fun (torusGrad_const 0) y, hw_div⟩
      have heq := hbr t _ hreg hcov
      rw [qnvpBracketCovec_momentum_hamiltonian ε hB (hn₀ t) (hv t) (hv_div t) (hϱ t) hw hw_div,
        sStarPairing_def] at heq
      simp only [Pi.zero_apply, zero_mul, integral_zero, zero_add, add_zero] at heq
      have hs1 := ((isSmoothTorusMat_fluidStressTensor (isSmoothTorus_const (n₀ t)) (fun _ ↦ hn₀ t)
        (hv t) (hϱ t)).torusTensorDiv).lerayProj.const_smul ε
      have hs2 := (IsSmoothTorusVec.smul_fun hB (hv t).rotJ).lerayProj
      simp_rw [show ∀ y, ⟪qnVorticityResidual ε B n₀ vField ϱ t y, w y⟫_ℝ =
          ⟪deriv (fun s ↦ vField s y) t, w y⟫_ℝ -
          ⟪lerayProj (fun x ↦ B x • rotJ (vField t x)) y -
            ε • lerayProj (torusTensorDiv (fluidStressTensor (fun _ ↦ n₀ t) (vField t) (ϱ t))) y,
            w y⟫_ℝ from fun y ↦ by rw [qnVorticityResidual_def, ← inner_sub_left]; congr 1; abel]
      have hcomm_dt : (∫ y, ⟪deriv (fun s ↦ vField s y) t, w y⟫_ℝ ∂torusMeasure) =
          ∫ y, ⟪w y, deriv (fun s ↦ vField s y) t⟫_ℝ ∂torusMeasure := by
        congr 1; ext y; exact real_inner_comm _ _
      rw [integral_sub ((hv_dt t).inner_fun hw).integrable ((hs2.sub hs1).inner_fun hw).integrable,
        hcomm_dt,
        show (∫ y, ⟪lerayProj (fun x ↦ B x • rotJ (vField t x)) y -
            ε • lerayProj (torusTensorDiv (fluidStressTensor (fun _ ↦ n₀ t) (vField t) (ϱ t))) y,
            w y⟫_ℝ ∂torusMeasure) =
          ∫ y, ⟪w y, lerayProj (fun x ↦ B x • rotJ (vField t x)) y -
            ε • lerayProj (torusTensorDiv (fluidStressTensor (fun _ ↦ n₀ t) (vField t) (ϱ t))) y⟫_ℝ
            ∂torusMeasure from by congr 1; ext y; exact real_inner_comm _ _]
      linarith
    · refine eq_zero_of_phase_integral_mul_eq_zero (hkin_sch t).isPolyGrowthPhase (fun δϱ hδϱ ↦
        ?_) z ξ
      have hreg : IsRegularCovec (((0 : Torus2 → ℝ), (0 : Torus2 → Vec2)), δϱ) :=
        (isRegularCovec_iff _).mpr ⟨isSmoothTorus_const 0, isSmoothTorusVec_const 0,
          hδϱ.isPolyGrowthPhase⟩
      have hcov : IsSlowManifoldCovec (((0 : Torus2 → ℝ), (0 : Torus2 → Vec2)), δϱ) :=
        (isSlowManifoldCovec_iff _).mpr ⟨fun y ↦ congr_fun (torusGrad_const 0) y,
          fun y ↦ congr_fun (torusDiv_const 0) y⟩
      have heq := hbr t _ hreg hcov
      rw [qnvpBracketCovec_kinetic_hamiltonian ε hB (hn₀ t) (hv t) (hϱ t) hδϱ.isPolyGrowthPhase,
        sStarPairing_def] at heq
      simp only [Pi.zero_apply, zero_mul, integral_zero, inner_zero_left, add_zero, zero_add] at heq
      have hS1 := hδϱ.isPolyGrowthPhase.mul_isSchwartzPhase (hϱ_dt t)
      have hS2 := hδϱ.isPolyGrowthPhase.mul_isSchwartzPhase
        ((isSchwartzPhase_phaseSpatialDiv_qnKineticSpatialFlux ε (n₀ t) (hv t) (hϱ t)).add
          (isSchwartzPhase_velDiv_qnKineticVelFlux ε hB (hn₀ t) (hv t) (hϱ t))).neg
      simp_rw [show ∀ y η, qnKineticResidual ε B n₀ vField ϱ t y η * δϱ y η =
          δϱ y η * deriv (fun s ↦ ϱ s y η) t -
            δϱ y η * (-(phaseSpatialDiv (qnKineticSpatialFlux ε (n₀ t) (vField t) (ϱ t)) y η +
              velDiv (qnKineticVelFlux ε B (n₀ t) (vField t) (ϱ t)) y η)) from
        fun y η ↦ by simp only [qnKineticResidual_def]; ring,
        fun y ↦ integral_sub (hS1.integrable_vel y) (hS2.integrable_vel y)]
      rw [integral_sub hS1.isSmoothTorus_integral.integrable hS2.isSmoothTorus_integral.integrable]
      linarith

/-! ### 5. Unconditional Non-Degenerate Non-Vacuity Witness -/

/-- Unconditional non-degenerate witness showing that all hypotheses of Propositions 1 and 2
are jointly satisfiable on concrete non-trivial data $(\epsilon = 1, \Lambda = 1, B(\bm{q}) =
2 + \cos q_0 > 0, n_0 = 2, \bm{\pi}(\bm{q}) = (\cos q_1, \cos q_0), \varrho = M_{1,\bm{0},1})$
with `{F, G}_Σ ≠ 0`. -/
theorem nonvacuity_propositions_1_and_2 :
    let ε : ℝ := 1
    let Λ : ℝ := 1
    let B : Torus2 → ℝ := fun z ↦ 2 + cosCoord 0 z
    let n₀ : ℝ := 2
    let vField : Torus2 → Vec2 := fun z ↦ vec2Mk (cosCoord 1 z) (cosCoord 0 z)
    let ϱ : PhaseFn := unitMaxwellian
    let δF : SemidirectAlg := ((0, fun _ ↦ vec2Mk 1 0), 0)
    let δG : SemidirectAlg := ((0, fun _ ↦ vec2Mk 0 1), 0)
    ε ≠ 0 ∧ Λ ≠ 0 ∧ n₀ ≠ 0 ∧
      IsSmoothTorus B ∧ (∀ z, 0 < B z) ∧ (∃ z₁ z₂, B z₁ ≠ B z₂) ∧
      IsSmoothTorusVec vField ∧ (∀ z, torusDiv vField z = 0) ∧ (∃ z, vField z ≠ 0) ∧
      IsSchwartzPhase ϱ ∧ (∀ z ξ, 0 < ϱ z ξ) ∧
      IsOnSlowManifold (fun _ ↦ n₀, vField, ϱ) ∧
      IsRegularCovec δF ∧ IsSlowManifoldCovec δF ∧
      IsRegularCovec δG ∧ IsSlowManifoldCovec δG ∧
      HasSlowManifoldFuncDeriv (fun σ ↦ qnvpHamiltonian σ.1 σ.2.1 σ.2.2) n₀ vField ϱ
        (qnvpHamiltonianCovec n₀ vField ϱ) ∧
      centeredBracketCovec ε B (slowManifoldCovecExtension ε B n₀ vField ϱ δF)
        (slowManifoldCovecExtension ε B n₀ vField ϱ δG) (fun _ ↦ n₀, vField, ϱ) =
        qnvpBracketCovec ε B δF δG n₀ vField ϱ ∧
      qnvpBracketCovec ε B δF δG n₀ vField ϱ ≠ 0 ∧
      IsQNVPSolution ε B (fun _ ↦ 1) (fun _ _ ↦ 0) (fun _ ↦ ϱ) ∧
      (∀ t (δH : SemidirectAlg), IsRegularCovec δH → IsSlowManifoldCovec δH →
        sStarPairing (fun _ ↦ deriv (fun _ : ℝ ↦ (1 : ℝ)) t,
          fun _ ↦ deriv (fun _ : ℝ ↦ (0 : Vec2)) t,
          fun z ξ ↦ deriv (fun _ : ℝ ↦ ϱ z ξ) t) δH =
          qnvpBracketCovec ε B δH (qnvpHamiltonianCovec 1 0 ϱ) 1 0 ϱ) := by
  intro ε Λ B n₀ vField ϱ δF δG
  have hB_sm : IsSmoothTorus B := (isSmoothTorus_const 2).add_fun (isSmoothTorus_cosCoord 0)
  have hB_pos : ∀ z, 0 < B z := fun z ↦ by
    obtain ⟨q, rfl⟩ := toTorus2_surjective z
    have hc := Real.neg_one_le_cos (q 0); simp only [B, cosCoord_toTorus2]; linarith
  have hB_nc : ∃ z₁ z₂, B z₁ ≠ B z₂ := by
    refine ⟨toTorus2 (vec2Mk 0 0), toTorus2 (vec2Mk Real.pi 0), ?_⟩
    dsimp only [B]; rw [cosCoord_toTorus2, cosCoord_toTorus2]; norm_num
  have hv_nz : ∃ z, vField z ≠ 0 := ⟨toTorus2 (vec2Mk 0 0), fun h ↦ by
    have h0 := congrArg (fun v : Vec2 ↦ v 0) h
    dsimp only [vField] at h0
    rw [vec2Mk_zero_apply, cosCoord_toTorus2, vec2Mk_one_apply, Real.cos_zero] at h0
    simp at h0⟩
  have hϱ_sch : IsSchwartzPhase ϱ := isSchwartzPhase_unitMaxwellian
  have hOn : IsOnSlowManifold (fun _ ↦ n₀, vField, ϱ) :=
    (isOnSlowManifold_iff _).mpr ⟨fun z ↦ congr_fun (torusGrad_const n₀) z, torusDiv_cosSwap⟩
  have hδF_r : IsRegularCovec δF :=
    (isRegularCovec_iff _).mpr ⟨isSmoothTorus_const 0, isSmoothTorusVec_const _,
      isPolyGrowthPhase_zero⟩
  have hδG_r : IsRegularCovec δG :=
    (isRegularCovec_iff _).mpr ⟨isSmoothTorus_const 0, isSmoothTorusVec_const _,
      isPolyGrowthPhase_zero⟩
  have hδF_c : IsSlowManifoldCovec δF :=
    (isSlowManifoldCovec_iff _).mpr ⟨fun z ↦ congr_fun (torusGrad_const 0) z,
      fun z ↦ congr_fun (torusDiv_const _) z⟩
  have hδG_c : IsSlowManifoldCovec δG :=
    (isSlowManifoldCovec_iff _).mpr ⟨fun z ↦ congr_fun (torusGrad_const 0) z,
      fun z ↦ congr_fun (torusDiv_const _) z⟩
  have hbr_nz : qnvpBracketCovec ε B δF δG n₀ vField ϱ ≠ 0 := by
    have hrot_inner : ⟪vec2Mk 1 0, rotJ (vec2Mk 0 1)⟫_ℝ = -1 := by
      simp [inner_vec2_eq, rotJ_apply_zero, rotJ_apply_one]
    have hint_cos : ∫ z, cosCoord 0 z ∂torusMeasure = 0 := by
      rw [show cosCoord 0 = fun z ↦ -torusLaplacian (cosCoord 0) z from
          funext fun z ↦ by rw [torusLaplacian_cosCoord, neg_neg],
        integral_neg, integral_torusLaplacian_eq_zero (isSmoothTorus_cosCoord 0), neg_zero]
    have hint_Ω : ∫ z, fluidVorticity (fun _ ↦ n₀) vField z ∂torusMeasure = 0 := by
      rw [show fluidVorticity (fun _ ↦ n₀) vField = fun z ↦
          torusPartial 0 (fun w ↦ n₀⁻¹ * cosCoord 0 w) z -
          torusPartial 1 (fun w ↦ n₀⁻¹ * cosCoord 1 w) z from funext fun z ↦ by
        rw [fluidVorticity_def, torusVorticity_eq_curl]; simp [vField],
        integral_sub ((isSmoothTorus_cosCoord 0).const_mul _ |>.torusPartial 0).integrable
          ((isSmoothTorus_cosCoord 1).const_mul _ |>.torusPartial 1).integrable,
        integral_torusPartial_eq_zero ((isSmoothTorus_cosCoord 0).const_mul _) 0,
        integral_torusPartial_eq_zero ((isSmoothTorus_cosCoord 1).const_mul _) 1, sub_zero]
    have hΩ_sm := (isSmoothTorus_const n₀).fluidVorticity (fun _ ↦ by norm_num [n₀])
      isSmoothTorusVec_cosSwap
    have hval : qnvpBracketCovec ε B δF δG n₀ vField ϱ = -4 * (2 * Real.pi) ^ 2 := by
      have h0_mul : (fun w ξ ↦ n₀⁻¹ * (0 : PhaseFn) w ξ) = 0 := by ext; simp
      have htd0 : torusTensorDiv (0 : Torus2 → Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
        ext z j; simp [torusTensorDiv_apply]
      rw [qnvpBracketCovec_def]; dsimp only [δF, δG]
      rw [h0_mul, phaseSpatialGrad_zero', velGrad_zero', velStressMat_zero',
        velVecMoment_zero', htd0, hrot_inner]
      simp only [Pi.zero_apply, inner_zero_right, map_zero, sub_zero, add_zero,
        mul_zero, zero_mul, integral_zero]
      rw [show (fun z ↦ (B z - ε * fluidVorticity (fun _ ↦ n₀) vField z) * (-1) * n₀) =
          fun z ↦ -2 * ((2 + cosCoord 0 z) - fluidVorticity (fun _ ↦ n₀) vField z) from
          funext fun z ↦ by simp [ε, n₀, B]; ring,
        integral_const_mul,
        integral_sub ((isSmoothTorus_const 2).add_fun (isSmoothTorus_cosCoord 0)).integrable
          hΩ_sm.integrable,
        integral_add (isSmoothTorus_const 2).integrable (isSmoothTorus_cosCoord 0).integrable,
        integral_torusMeasure_const, hint_cos, hint_Ω]; ring
    rw [hval]; exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (by positivity))
  have hsol := isQNVPSolution_unitMaxwellian_equilibrium ε B
  have hdt_ϱ0 : ∀ t, IsSchwartzPhase (fun z ξ ↦ deriv (fun _ : ℝ ↦ ϱ z ξ) t) := fun t ↦ by
    rw [show (fun z ξ ↦ deriv (fun _ : ℝ ↦ ϱ z ξ) t) = (0 : PhaseFn) from
      funext₂ fun z ξ ↦ deriv_const t (ϱ z ξ)]
    exact isSchwartzPhase_zero
  have hprop2 := (hamiltonian_formulation_proposition ε hB_sm (fun _ ↦ one_ne_zero)
    (fun _ ↦ isSmoothTorusVec_const 0) (fun _ z ↦ congr_fun (torusDiv_const 0) z)
    (fun _ ↦ hϱ_sch) (fun _ ↦ by simpa using isSmoothTorusVec_const 0)
    (fun _ z ↦ by simp [torusDiv_const]) hdt_ϱ0).mp hsol
  have hn0_ne : n₀ ≠ 0 := by norm_num [n₀]
  have hext := qnvpBracketCovec_eq_centeredBracketCovec_extension ε hB_sm hn0_ne
    isSmoothTorusVec_cosSwap hϱ_sch hδF_r hδG_r hδF_c hδG_c
  exact ⟨one_ne_zero, one_ne_zero, hn0_ne, hB_sm, hB_pos, hB_nc, isSmoothTorusVec_cosSwap,
    torusDiv_cosSwap, hv_nz, hϱ_sch, unitMaxwellian_pos, hOn, hδF_r, hδF_c, hδG_r, hδG_c,
    hasSlowManifoldFuncDeriv_qnvpHamiltonian hn0_ne isSmoothTorusVec_cosSwap
      torusDiv_cosSwap hϱ_sch,
    hext, hbr_nz, hsol, hprop2⟩

end Papers.arxiv_2506_21415
