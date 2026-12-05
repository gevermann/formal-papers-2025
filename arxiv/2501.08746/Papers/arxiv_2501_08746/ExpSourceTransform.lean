module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julieta Bollati, Ernesto A. Borrego
   Rodriguez, Adriana C. Briozzo, Colin Rogers, "A class of moving boundary problems with an
   exponential source term", arXiv:2501.08746v1, https://arxiv.org/abs/2501.08746v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08746.CalculusHelpers
public import Papers.arxiv_2501_08746.ExpSourceDefs
public import Papers.arxiv_2501_08746.ReciprocalTransform
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Exponential-Source Transformation `(P_3) ↔ (P_4)` and Parametric Solutions (`arXiv:2501.08746`)

Formalizes Theorems 2.9, 2.10, and 2.11 of Section 2.1 (`main.tex:416-569`) of `arXiv:2501.08746`
under standard Lean axioms: coordinate/differential identities `(11)`–`(15)`, the equivalence
`(P_3) ↔ (P_4)` (`theorem_2_9_theo_3_4`, `theorem_2_10_P4_to_P3`), printed `(13d)` analysis
(`theorem_2_9_theo_3_4_printed`, `theorem_2_9_printed_P4_4_false_of_sigma_ne_two`),
parametric hodograph solutions (`theorem_2_11_parametric_sol`), and the non-vacuity
witnesses (`exists_problemP1_to_problemP4_solution`, `exists_problemP4_to_problemP3_solution`).
-/

public section
noncomputable section
open MeasureTheory Filter Set Real intervalIntegral
open scoped Topology Interval
namespace Papers.arxiv_2501_08746

/-! ### 1. Coordinate, Boundary, and Differential Identities `(11)`–`(15)` -/

/-- Algebraic identity `1 + m * expSourceCoordX m y = exp(m * y)` for `m ≠ 0`. -/
theorem one_add_mul_expSourceCoordX {m : ℝ} (hm : m ≠ 0) (y : ℝ) :
    1 + m * expSourceCoordX m y = Real.exp (m * y) := by
  rw [expSourceCoordX_apply]; field_simp [hm]; ring

private theorem exp_bdryY {m : ℝ} {X : ℝ → ℝ} {τ : ℝ} (hm : m ≠ 0) (hpos : 0 < 1 + m * X τ) :
    Real.exp (m * expSourceBoundaryY m X τ) = 1 + m * X τ := by
  rw [expSourceBoundaryY_apply, mul_div_cancel₀ _ hm, Real.exp_log hpos]
private theorem coordX_bdryY {m : ℝ} (hm : m ≠ 0) {X : ℝ → ℝ} {t : ℝ} (hpos : 0 < 1 + m * X t) :
    expSourceCoordX m (expSourceBoundaryY m X t) = X t := by
  rw [expSourceCoordX_apply, exp_bdryY hm hpos]; field_simp [hm]; ring
private theorem θ_eq_exp_mul {m : ℝ} (hm : m ≠ 0) (Ψ : ℝ → ℝ → ℝ) (y t : ℝ) :
    expSourceTransformTheta m Ψ y t = Real.exp (m * y) * Ψ (expSourceCoordX m y) t := by
  rw [expSourceTransformTheta_apply, one_add_mul_expSourceCoordX hm]
private theorem hd_coordX {m : ℝ} (hm : m ≠ 0) (y : ℝ) :
    HasDerivAt (expSourceCoordX m) (Real.exp (m * y)) y := by
  rw [expSourceCoordX_def]; convert ((((hasDerivAt_id' y).const_mul m).exp).sub_const 1).div_const
    m using 1; simp only [mul_one]; exact (mul_div_cancel_right₀ _ hm).symm
private theorem hd_coordY {m : ℝ} (hm : m ≠ 0) {x : ℝ} (hx : 0 < 1 + m * x) :
    HasDerivAt (expSourceCoordY m) (1 / (1 + m * x)) x := by
  rw [expSourceCoordY_def]; convert ((by simpa using ((hasDerivAt_id' x).const_mul m).const_add 1
    : HasDerivAt (fun ξ ↦ 1 + m * ξ) m x).log hx.ne').div_const m using 1; field_simp [hm, hx.ne']

/-- Left-right inversion `expSourceCoordX m (expSourceCoordY m x) = x` when `1 + m * x > 0`. -/
theorem expSourceCoordX_expSourceCoordY {m x : ℝ} (hm : m ≠ 0) (hx : 0 < 1 + m * x) :
    expSourceCoordX m (expSourceCoordY m x) = x := by
  rw [expSourceCoordX_apply, expSourceCoordY_apply, mul_div_cancel₀ _ hm, Real.exp_log hx]
  field_simp [hm]; ring

/-- Global inversion `expSourceCoordY m (expSourceCoordX m y) = y` for `m ≠ 0`. -/
theorem expSourceCoordY_expSourceCoordX {m : ℝ} (hm : m ≠ 0) (y : ℝ) :
    expSourceCoordY m (expSourceCoordX m y) = y := by
  rw [expSourceCoordY_apply, one_add_mul_expSourceCoordX hm, Real.log_exp,
    mul_div_cancel_left₀ _ hm]

/-- Strict monotonicity of `x ↦ expSourceCoordY m x` on `{x | 0 < 1 + m * x}` for `m > 0`. -/
theorem expSourceCoordY_strictMono {m x₁ x₂ : ℝ} (hm : 0 < m)
    (hx₁ : 0 < 1 + m * x₁) (hlt : x₁ < x₂) : expSourceCoordY m x₁ < expSourceCoordY m x₂ := by
  rw [expSourceCoordY_apply, expSourceCoordY_apply]
  exact div_lt_div_of_pos_right (Real.log_lt_log hx₁ (by nlinarith)) hm

/-- Strict monotonicity of `y ↦ expSourceCoordX m y` on `ℝ` for `m > 0`. -/
theorem expSourceCoordX_strictMono {m : ℝ} (hm : 0 < m) : StrictMono (expSourceCoordX m) :=
  fun _ _ hy ↦ by rw [expSourceCoordX_apply, expSourceCoordX_apply]; gcongr

/-- Pointwise boundary inversion
`inverseExpSourceBoundaryX m (expSourceBoundaryY m X) t = X t`. -/
theorem inverseExpSourceBoundaryX_expSourceBoundaryY {m : ℝ} {X : ℝ → ℝ} {t : ℝ}
    (hm : m ≠ 0) (hpos : 0 < 1 + m * X t) :
    inverseExpSourceBoundaryX m (expSourceBoundaryY m X) t = X t := by
  rw [inverseExpSourceBoundaryX_apply, exp_bdryY hm hpos]; field_simp [hm]; ring

/-- Pointwise boundary inversion
`expSourceBoundaryY m (inverseExpSourceBoundaryX m Y) t = Y t`. -/
theorem expSourceBoundaryY_inverseExpSourceBoundaryX {m : ℝ} {Y : ℝ → ℝ} {t : ℝ} (hm : m ≠ 0) :
    expSourceBoundaryY m (inverseExpSourceBoundaryX m Y) t = Y t := by
  rw [expSourceBoundaryY_apply, inverseExpSourceBoundaryX_apply, ← expSourceCoordX_apply,
    one_add_mul_expSourceCoordX hm, Real.log_exp, mul_div_cancel_left₀ _ hm]

private theorem coordY_invBdryX {m : ℝ} (hm : m ≠ 0) (Y : ℝ → ℝ) (t : ℝ) :
    expSourceCoordY m (inverseExpSourceBoundaryX m Y t) = Y t := by
  rw [expSourceCoordY_apply, ← expSourceBoundaryY_apply m _ t,
    expSourceBoundaryY_inverseExpSourceBoundaryX hm]
private theorem invPsi_eq {m : ℝ} (hm : m ≠ 0) (θ : ℝ → ℝ → ℝ) {x t : ℝ} (hx : 0 < 1 + m * x) :
    inverseExpSourcePsi m θ x t = (1 + m * x)⁻¹ * θ (expSourceCoordY m x) t := by
  rw [inverseExpSourcePsi_apply, show -m * expSourceCoordY m x = -(m * expSourceCoordY m x)
    by ring, Real.exp_neg, expSourceCoordY_apply, mul_div_cancel₀ _ hm, Real.exp_log hx]

/-- Identity (14) (`\label{XsobrePsi}`, `main.tex:462-464`):
`x / Ψ(x, t) = exp(m * y) * (exp(m * y) - 1) / (m * θ(y, t))`. -/
theorem expSourceTransform_ratio_x_div_Psi {m : ℝ} (hm : m ≠ 0) (Ψ : ℝ → ℝ → ℝ) (y t : ℝ)
    (hΨ : Ψ (expSourceCoordX m y) t ≠ 0) :
    expSourceCoordX m y / Ψ (expSourceCoordX m y) t =
      Real.exp (m * y) * (Real.exp (m * y) - 1) / (m * expSourceTransformTheta m Ψ y t) := by
  have hΨ' := hΨ
  rw [expSourceCoordX_apply] at hΨ'
  rw [θ_eq_exp_mul hm, expSourceCoordX_apply]
  field_simp [hm, Real.exp_ne_zero _, hΨ']

private theorem hd_θy {m : ℝ} (hm : m ≠ 0) (Ψ : ℝ → ℝ → ℝ) (y t : ℝ)
    (hΨd : DifferentiableAt ℝ (fun ξ ↦ Ψ ξ t) (expSourceCoordX m y)) :
    HasDerivAt (fun η ↦ expSourceTransformTheta m Ψ η t) (m * expSourceTransformTheta m Ψ y t +
      (Real.exp (m * y)) ^ 2 * partialSpace Ψ (expSourceCoordX m y) t) y :=
  (((by simpa [mul_comm] using ((hasDerivAt_id y).const_mul m).exp : HasDerivAt (fun η ↦
    Real.exp (m * η)) (m * Real.exp (m * y)) y).mul ((hasDerivAt_partialSpace hΨd).comp y
    (hd_coordX hm y))).congr_of_eventuallyEq (Filter.Eventually.of_forall fun η ↦
    θ_eq_exp_mul hm Ψ η t)).congr_deriv
    (by dsimp only [Function.comp_def]; rw [θ_eq_exp_mul hm]; ring)

/-- Identity (15) (`\label{PsixsobrePsi3}`, `main.tex:466-468`):
`Ψ_x(x, t) / Ψ(x, t)^3 = exp(m * y) * (θ_y(y, t) - m * θ(y, t)) / θ(y, t)^3`. -/
theorem expSourceTransform_Psix_div_Psi_cube {m : ℝ} (hm : m ≠ 0) (Ψ : ℝ → ℝ → ℝ) (y t : ℝ)
    (hΨ_diff : DifferentiableAt ℝ (fun ξ ↦ Ψ ξ t) (expSourceCoordX m y))
    (hΨ : Ψ (expSourceCoordX m y) t ≠ 0) :
    partialSpace Ψ (expSourceCoordX m y) t / (Ψ (expSourceCoordX m y) t) ^ 3 =
      Real.exp (m * y) * (partialSpace (expSourceTransformTheta m Ψ) y t -
        m * expSourceTransformTheta m Ψ y t) / (expSourceTransformTheta m Ψ y t) ^ 3 := by
  have hθy := (hd_θy hm Ψ y t hΨ_diff).deriv; rw [← partialSpace_apply] at hθy
  rw [hθy, θ_eq_exp_mul hm]
  field_simp [pow_ne_zero 3 (Real.exp_ne_zero (m * y)), pow_ne_zero 3 hΨ]; ring

/-- Time derivative `θ_t(y, t) = exp(m * y) * Ψ_t(x, t)` (`main.tex:450`). -/
theorem partialTime_expSourceTransformTheta {m : ℝ} (hm : m ≠ 0) (Ψ : ℝ → ℝ → ℝ) (y t : ℝ) :
    partialTime (expSourceTransformTheta m Ψ) y t =
      Real.exp (m * y) * partialTime Ψ (expSourceCoordX m y) t := by
  rw [partialTime_apply, partialTime_apply, (funext fun _ ↦ θ_eq_exp_mul hm .. :
    (fun τ ↦ expSourceTransformTheta m Ψ y τ) = _), deriv_const_mul_field]

private theorem ps_inv_eq {f : ℝ → ℝ → ℝ} {x t : ℝ} (hd : DifferentiableAt ℝ (fun ξ ↦ f ξ t) x)
    (hne : f x t ≠ 0) :
    partialSpace (fun ξ τ ↦ (f ξ τ)⁻¹) x t = -(partialSpace f x t / f x t ^ 2) := by
  rw [partialSpace_apply, partialSpace_apply]; convert (hd.hasDerivAt.inv hne).deriv using 1; ring
private theorem ps2_neg_inv (f : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialSpace2 (fun ξ τ ↦ -(f ξ τ)⁻¹) x t = -partialSpace2 (fun ξ τ ↦ (f ξ τ)⁻¹) x t := by
  rw [partialSpace2_apply, partialSpace2_apply, show deriv (fun ξ ↦ -(f ξ t)⁻¹) =
    fun ξ ↦ -deriv (fun η ↦ (f η t)⁻¹) ξ from funext fun _ ↦ deriv.neg]; exact deriv.neg
private theorem ps_inv_θ {m : ℝ} (hm : m ≠ 0) (Ψ : ℝ → ℝ → ℝ) (y t : ℝ)
    (hΨd : DifferentiableAt ℝ (fun ξ ↦ Ψ ξ t) (expSourceCoordX m y))
    (hΨne : Ψ (expSourceCoordX m y) t ≠ 0) :
    partialSpace (fun η τ ↦ (expSourceTransformTheta m Ψ η τ)⁻¹) y t =
      -m * (expSourceTransformTheta m Ψ y t)⁻¹ +
        partialSpace (fun ξ τ ↦ (Ψ ξ τ)⁻¹) (expSourceCoordX m y) t := by
  have hθy : deriv (fun η ↦ (expSourceTransformTheta m Ψ η t)⁻¹) y = _ := ((hd_θy hm Ψ y t
    hΨd).inv (by rw [θ_eq_exp_mul hm]; exact mul_ne_zero (Real.exp_ne_zero _) hΨne)).deriv
  rw [partialSpace_apply, hθy, ps_inv_eq hΨd hΨne, θ_eq_exp_mul hm]
  field_simp [Real.exp_ne_zero (m * y), hΨne]; ring
private theorem hd_ps_inv_θ {m : ℝ} (hm : m ≠ 0) (Ψ : ℝ → ℝ → ℝ) (y t : ℝ)
    (hΨ_nhds : ∀ᶠ ξ in 𝓝 (expSourceCoordX m y), DifferentiableAt ℝ (fun ξ' ↦ Ψ ξ' t) ξ ∧
      Ψ ξ t ≠ 0) (hΨ_inv_d : DifferentiableAt ℝ (fun ξ ↦ partialSpace (fun η τ ↦ (Ψ η τ)⁻¹) ξ t)
      (expSourceCoordX m y)) :
    HasDerivAt (fun η ↦ partialSpace (fun η' τ ↦ (expSourceTransformTheta m Ψ η' τ)⁻¹) η t)
      (-m * partialSpace (fun η' τ ↦ (expSourceTransformTheta m Ψ η' τ)⁻¹) y t +
        Real.exp (m * y) * partialSpace2 (fun ξ τ ↦ (Ψ ξ τ)⁻¹) (expSourceCoordX m y) t) y := by
  have hnhds := (hd_coordX hm y).continuousAt.tendsto.eventually hΨ_nhds
  rcases hnhds.self_of_nhds with ⟨hd0, hne0⟩
  have hθ_inv := hasDerivAt_partialSpace (u := fun η τ ↦ (expSourceTransformTheta m Ψ η τ)⁻¹)
    ((hd_θy hm Ψ y t hd0).inv ((θ_eq_exp_mul hm Ψ y t).symm ▸
      mul_ne_zero (Real.exp_ne_zero _) hne0)).differentiableAt
  refine (((hθ_inv.const_mul (-m)).add ((hasDerivAt_partialSpace2 hΨ_inv_d).comp y
    (hd_coordX hm y))).congr_of_eventuallyEq (hnhds.mono fun η ⟨hd, hne⟩ ↦
      ps_inv_θ hm Ψ η t hd hne)).congr_deriv (by ring)

/-- Exponential-source PDE (13a) (`\label{P4-1}`, `main.tex:427, 450-457`) derived from (8a). -/
theorem expSource_pde_P4_1 {σ m : ℝ} (hm : m ≠ 0) (Ψ : ℝ → ℝ → ℝ) (y t : ℝ)
    (hΨ_nhds : ∀ᶠ ξ in 𝓝 (expSourceCoordX m y),
      DifferentiableAt ℝ (fun ξ' ↦ Ψ ξ' t) ξ ∧ Ψ ξ t ≠ 0)
    (hΨ_inv_diff : DifferentiableAt ℝ (fun ξ ↦ partialSpace (fun η τ ↦ (Ψ η τ)⁻¹) ξ t)
      (expSourceCoordX m y))
    (h8a : partialTime Ψ (expSourceCoordX m y) t =
      partialSpace2 (fun ξ τ ↦ -(Ψ ξ τ)⁻¹) (expSourceCoordX m y) t + σ) :
    partialTime (expSourceTransformTheta m Ψ) y t =
      -partialSpace2 (fun η τ ↦ (expSourceTransformTheta m Ψ η τ)⁻¹) y t -
        m * partialSpace (fun η τ ↦ (expSourceTransformTheta m Ψ η τ)⁻¹) y t +
        σ * Real.exp (m * y) := by
  have hθyy := (hd_ps_inv_θ hm Ψ y t hΨ_nhds hΨ_inv_diff).deriv
  rw [← partialSpace_apply, partialSpace_partialSpace] at hθyy
  rw [partialTime_expSourceTransformTheta hm, h8a, ps2_neg_inv, hθyy]; ring

/-! ### 2. Theorem 2.9 (`(P_3) → (P_4)`), Printed Equivalence, and `(13d)` Disproof -/

private theorem ii_congr {f g : ℝ → ℝ} {a b : ℝ} (hf : IntervalIntegrable f volume a b)
    (h : ∀ τ ∈ Ι a b, f τ = g τ) : IntervalIntegrable g volume a b :=
  hf.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr (Filter.Eventually.of_forall h))
private theorem int_congr {f g : ℝ → ℝ} {a b : ℝ} (h : ∀ τ ∈ Ι a b, f τ = g τ) :
    ∫ τ in a..b, f τ = ∫ τ in a..b, g τ :=
  intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall h)
private theorem coordY_mono {m x₁ x₂ : ℝ} (hm : 0 < m) (hx₁ : 0 < 1 + m * x₁) (hle : x₁ ≤ x₂) :
    expSourceCoordY m x₁ ≤ expSourceCoordY m x₂ :=
  hle.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun h ↦ (expSourceCoordY_strictMono hm hx₁ h).le
private theorem reg_θ {m : ℝ} (hm : 0 < m) {Ψ : ℝ → ℝ → ℝ} {X₀ X₁ : ℝ → ℝ}
    (hX_lt : ∀ t, 0 < t → X₀ t < X₁ t) (hX0_dom : ∀ t, 0 < t → 0 < 1 + m * X₀ t)
    (hΨ_reg : IsClassicalReciprocalRegOn Ψ (reciprocalDomain X₀ X₁)) :
    IsClassicalReciprocalRegOn (expSourceTransformTheta m Ψ)
      (reciprocalDomain (expSourceBoundaryY m X₀) (expSourceBoundaryY m X₁)) := by
  rcases isClassicalReciprocalRegOn_iff.mp hΨ_reg with ⟨hΨ_c, hΨx_c, hΨt_c, hΨi_c, hΨ_d⟩
  let Y₀ := expSourceBoundaryY m X₀; let Y₁ := expSourceBoundaryY m X₁
  let θ := expSourceTransformTheta m Ψ
  let φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (expSourceCoordX m p.1, p.2)
  have hφ_c : Continuous φ := ((continuous_iff_continuousAt.mpr fun y ↦
    (hd_coordX hm.ne' y).continuousAt).comp continuous_fst).prodMk continuous_snd
  have hφ_m : MapsTo φ (reciprocalDomain Y₀ Y₁) (reciprocalDomain X₀ X₁) := fun ⟨y, t⟩ hp ↦
    let ⟨ht, hy0, hy1⟩ := mem_reciprocalDomain_iff.mp hp
    mem_reciprocalDomain_iff.mpr ⟨ht, (coordX_bdryY (X := X₀) hm.ne' (hX0_dom t ht)) ▸
      expSourceCoordX_strictMono hm hy0, (coordX_bdryY (X := X₁) hm.ne'
      (by nlinarith [hX_lt t ht, hX0_dom t ht])) ▸ expSourceCoordX_strictMono hm hy1⟩
  have hΨ_nhds {p : ℝ × ℝ} (hp : p ∈ reciprocalDomain Y₀ Y₁) : ∀ᶠ ξ in 𝓝 (expSourceCoordX m p.1),
      DifferentiableAt ℝ (fun ξ' ↦ Ψ ξ' p.2) ξ ∧ Ψ ξ p.2 ≠ 0 :=
    let hpX := mem_reciprocalDomain_iff.mp (hφ_m hp)
    Filter.Eventually.mono (isOpen_Ioo.mem_nhds ⟨hpX.2.1, hpX.2.2⟩) fun ξ hξ ↦
      let hq := hΨ_d (ξ, p.2) (mem_reciprocalDomain_iff.mpr ⟨hpX.1, hξ.1, hξ.2⟩); ⟨hq.2.1, hq.1⟩
  have hexp : Continuous (fun p : ℝ × ℝ ↦ Real.exp (m * p.1)) := by fun_prop
  have hθ_c : ContinuousOn (Function.uncurry θ) (reciprocalDomain Y₀ Y₁) := (hexp.continuousOn.mul
    (hΨ_c.comp hφ_c.continuousOn hφ_m)).congr fun p _ ↦ θ_eq_exp_mul hm.ne' Ψ p.1 p.2
  have hθy_c : ContinuousOn (Function.uncurry (partialSpace θ)) (reciprocalDomain Y₀ Y₁) :=
    (((continuousOn_const (c := m)).mul hθ_c).add ((hexp.pow 2).continuousOn.mul
      (hΨx_c.comp hφ_c.continuousOn hφ_m))).congr fun p hp ↦ by
      rw [Function.uncurry_apply_pair, partialSpace_apply,
        (hd_θy hm.ne' Ψ p.1 p.2 (hΨ_d (φ p) (hφ_m hp)).2.1).deriv]; rfl
  have hθ_pt : ∀ p ∈ reciprocalDomain Y₀ Y₁, θ p.1 p.2 ≠ 0 ∧ DifferentiableAt ℝ (fun η ↦ θ η p.2)
      p.1 ∧ DifferentiableAt ℝ (fun τ ↦ θ p.1 τ) p.2 ∧ DifferentiableAt ℝ (fun η ↦ partialSpace
      (fun η' τ ↦ (θ η' τ)⁻¹) η p.2) p.1 := fun p hp ↦
    let hq := hΨ_d (φ p) (hφ_m hp)
    ⟨by dsimp [θ]; rw [θ_eq_exp_mul hm.ne']; exact mul_ne_zero (Real.exp_ne_zero _) hq.1,
      (hd_θy hm.ne' Ψ p.1 p.2 hq.2.1).differentiableAt, (hq.2.2.1.const_mul
      _).congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ θ_eq_exp_mul hm.ne' Ψ p.1 τ),
      (hd_ps_inv_θ hm.ne' Ψ p.1 p.2 (hΨ_nhds hp) hq.2.2.2).differentiableAt⟩
  refine isClassicalReciprocalRegOn_iff.mpr ⟨hθ_c, hθy_c, (hexp.continuousOn.mul (hΨt_c.comp
      hφ_c.continuousOn hφ_m)).congr fun p _ ↦ partialTime_expSourceTransformTheta hm.ne' Ψ p.1
      p.2, (((continuousOn_const (c := -m)).mul ((hθy_c.div (hθ_c.pow 2) fun p hp ↦ pow_ne_zero 2
      (hθ_pt p hp).1).neg)).add (hexp.continuousOn.mul (hΨi_c.comp hφ_c.continuousOn
      hφ_m))).congr fun p hp ↦ by
      rw [Function.uncurry_apply_pair, ← partialSpace_partialSpace, partialSpace_apply,
        (hd_ps_inv_θ hm.ne' Ψ p.1 p.2 (hΨ_nhds hp) (hΨ_d (φ p) (hφ_m hp)).2.2.2).deriv,
        ps_inv_eq (hθ_pt p hp).2.1 (hθ_pt p hp).1]; rfl, hθ_pt⟩
private theorem bdry_comb_eq {σ m : ℝ} (hm : m ≠ 0) (X : ℝ → ℝ) (Ψ : ℝ → ℝ → ℝ)
    (τ c₁ c₂ : ℝ) (hpos : 0 < 1 + m * X τ) (hΨd : DifferentiableAt ℝ (fun ξ ↦ Ψ ξ τ) (X τ))
    (hΨne : Ψ (X τ) τ ≠ 0) :
    let y := expSourceBoundaryY m X τ; let θ := expSourceTransformTheta m Ψ
    Real.exp (m * y) * (σ * (Real.exp (m * y) - 1) / (m * θ y τ) * c₁ + c₂ *
      ((partialSpace θ y τ - m * θ y τ) / (θ y τ) ^ 3)) =
    σ * X τ / Ψ (X τ) τ * c₁ + c₂ * (partialSpace Ψ (X τ) τ / (Ψ (X τ) τ) ^ 3) := by
  dsimp only; have hx := (coordX_bdryY hm hpos).symm
  rw [show σ * X τ / Ψ (X τ) τ = σ * (X τ / Ψ (X τ) τ) by ring, hx,
    expSourceTransform_ratio_x_div_Psi hm _ _ _ (hx ▸ hΨne),
    expSourceTransform_Psix_div_Psi_cube hm _ _ _ (hx ▸ hΨd) (hx ▸ hΨne)]; ring
private theorem log_int_eq {σ m : ℝ} (hm : m ≠ 0) (X : ℝ → ℝ) (Ψ : ℝ → ℝ → ℝ) (τ : ℝ)
    (hpos : 0 < 1 + m * X τ) : let y := expSourceBoundaryY m X τ
    σ ^ 2 * (Real.exp (m * y) - 1) ^ 2 / (4 * m ^ 2) -
      σ * Real.exp (m * y) / (2 * expSourceTransformTheta m Ψ y τ) =
    (σ ^ 2 / 4) * (X τ) ^ 2 - (σ / 2) * (1 / Ψ (X τ) τ) := by
  dsimp only; rw [θ_eq_exp_mul hm, coordX_bdryY hm hpos]; congr 1
  · rw [exp_bdryY hm hpos]; field_simp [hm]; ring
  · rw [mul_comm σ, mul_left_comm 2, mul_div_mul_left _ _ (Real.exp_ne_zero _)]; ring
private theorem p3_to_p4_core {σ m : ℝ} {L w_m rhsLog : ℝ → ℝ} {Ψ : ℝ → ℝ → ℝ} {X₀ X₁ : ℝ → ℝ}
    (hm : 0 < m) (hp3 : IsProblemP3Core 0 0 σ L w_m rhsLog Ψ X₀ X₁)
    (hX0_dom : ∀ t, 0 < t → 0 < 1 + m * X₀ t) : IsProblemP4Core 0 0 σ m L w_m rhsLog
      (expSourceTransformTheta m Ψ) (expSourceBoundaryY m X₀) (expSourceBoundaryY m X₁) := by
  rcases isProblemP3Core_iff.mp hp3 with ⟨hX_lt, hΨ_ne, hΨ_reg, hΨ_bdry, h8a, h8b, h8c, h8d, h8e⟩
  have hΨ_reg' := isClassicalReciprocalRegOn_iff.mp hΨ_reg
  let Y₀ := expSourceBoundaryY m X₀; let Y₁ := expSourceBoundaryY m X₁
  let θ := expSourceTransformTheta m Ψ; have hm_ne := hm.ne'
  have hX1_dom (t : ℝ) (ht : 0 < t) : 0 < 1 + m * X₁ t := by nlinarith [hX_lt t ht, hX0_dom t ht]
  refine isProblemP4Core_iff.mpr ⟨fun t ht ↦ by
      simp only [expSourceBoundaryY_apply, ← expSourceCoordY_apply]
      exact expSourceCoordY_strictMono hm (hX0_dom t ht) (hX_lt t ht),
    fun y t ht hy0 hy1 ↦ by
      rw [θ_eq_exp_mul hm_ne]; exact mul_ne_zero (Real.exp_ne_zero _) (hΨ_ne _ t ht
        ((coordX_bdryY hm_ne (hX0_dom t ht)) ▸ (expSourceCoordX_strictMono hm).monotone hy0)
        ((coordX_bdryY hm_ne (hX1_dom t ht)) ▸ (expSourceCoordX_strictMono hm).monotone hy1)),
    reg_θ hm hX_lt hX0_dom hΨ_reg, fun t ht ↦ ⟨(hd_θy hm_ne Ψ (Y₀ t) t ((coordX_bdryY hm_ne
      (hX0_dom t ht)).symm ▸ (hΨ_bdry t ht).1)).differentiableAt, (hd_θy hm_ne Ψ (Y₁ t) t
      ((coordX_bdryY hm_ne (hX1_dom t ht)).symm ▸ (hΨ_bdry t ht).2)).differentiableAt⟩,
    fun y t ht hy0 hy1 ↦ by
      have hx0 := (coordX_bdryY hm_ne (hX0_dom t ht)) ▸ expSourceCoordX_strictMono hm hy0
      have hx1 := (coordX_bdryY hm_ne (hX1_dom t ht)) ▸ expSourceCoordX_strictMono hm hy1
      refine expSource_pde_P4_1 hm_ne Ψ y t (Filter.Eventually.mono (isOpen_Ioo.mem_nhds
        ⟨hx0, hx1⟩) fun ξ hξ ↦
          let hq := hΨ_reg'.2.2.2.2 (ξ, t) (mem_reciprocalDomain_iff.mpr ⟨ht, hξ.1, hξ.2⟩)
          ⟨hq.2.1, hq.1⟩)
        (hΨ_reg'.2.2.2.2 (expSourceCoordX m y, t)
          (mem_reciprocalDomain_iff.mpr ⟨ht, hx0, hx1⟩)).2.2.2 (h8a _ t ht hx0 hx1),
    fun t ht ↦ by
      have h_ae (τ : ℝ) (hτ : τ ∈ Ι (0 : ℝ) t) := by
        have hτ_pos : 0 < τ := (uIoc_of_le ht.le ▸ hτ).1
        simpa only [neg_one_mul, ← sub_eq_add_neg] using bdry_comb_eq (σ := σ) hm_ne X₁ Ψ τ
          (w_m τ / (2 * L τ) - 1) (-1) (hX1_dom τ hτ_pos) (hΨ_bdry τ hτ_pos).2
          (hΨ_ne (X₁ τ) τ hτ_pos (hX_lt τ hτ_pos).le le_rfl)
      have hI1 : 0 + expSourceIntegralI1 σ m L w_m θ Y₁ t = X₁ t := by
        rw [zero_add, expSourceIntegralI1_apply, int_congr h_ae]; linarith [(h8b t ht).2]
      exact ⟨ii_congr (h8b t ht).1 fun τ hτ ↦ (h_ae τ hτ).symm,
        hI1 ▸ hX1_dom t ht, hI1 ▸ expSourceBoundaryY_apply ..⟩,
    fun t ht ↦ by
      rw [θ_eq_exp_mul hm_ne, coordX_bdryY hm_ne (hX1_dom t ht), h8c t ht,
        exp_bdryY hm_ne (hX1_dom t ht), show σ * (1 + m * X₁ t - 1) ^ 2 / (2 * m ^ 2) =
          σ * X₁ t ^ 2 / 2 by field_simp [hm_ne]; ring],
    fun t ht ↦ have h_ae (τ : ℝ) (hτ : τ ∈ Ι (0 : ℝ) t) :=
        log_int_eq (σ := σ) hm_ne X₀ Ψ τ (hX0_dom τ (uIoc_of_le ht.le ▸ hτ).1)
      ⟨ii_congr (h8d t ht).1 fun τ hτ ↦ (h_ae τ hτ).symm, (int_congr h_ae).trans (h8d t ht).2⟩,
    fun t ht ↦ by
      have h_ae (τ : ℝ) (hτ : τ ∈ Ι (0 : ℝ) t) := by
        have hτ_pos : 0 < τ := (uIoc_of_le ht.le ▸ hτ).1
        have h := bdry_comb_eq (σ := σ) hm_ne X₀ Ψ τ 1 1 (hX0_dom τ hτ_pos)
          (hΨ_bdry τ hτ_pos).1 (hΨ_ne (X₀ τ) τ hτ_pos le_rfl (hX_lt τ hτ_pos).le)
        simp only [mul_one, one_mul] at h
        exact h.trans (by ring : _ = -(-partialSpace Ψ (X₀ τ) τ / (Ψ (X₀ τ) τ) ^ 3 -
          σ * X₀ τ / Ψ (X₀ τ) τ))
      have hI0 : 0 + expSourceIntegralI0 σ m θ Y₀ t = X₀ t := by
        rw [zero_add, expSourceIntegralI0_apply, int_congr h_ae, intervalIntegral.integral_neg,
          neg_neg]; linarith [(h8e t ht).2]
      exact ⟨ii_congr (h8e t ht).1.neg fun τ hτ ↦ (h_ae τ hτ).symm,
        hI0 ▸ hX0_dom t ht, hI0 ▸ expSourceBoundaryY_apply ..⟩⟩

/-- **Theorem 2.9** (`\label{theo_3-4}`, `main.tex:416-484`): maps `(Ψ, X₀, X₁)` solving `(P_3)`
with `1 + m * X₀(t) > 0` to `(expSourceTransformTheta m Ψ, expSourceBoundaryY m X₀, ...)`
solving `(P_4)`. -/
theorem theorem_2_9_theo_3_4 {σ m : ℝ} {L v w_m : ℝ → ℝ} {Ψ : ℝ → ℝ → ℝ} {X₀ X₁ : ℝ → ℝ}
    (hm : 0 < m) (hp3 : IsProblemP3Solution σ L v w_m Ψ X₀ X₁)
    (hX0_dom : ∀ t, 0 < t → 0 < 1 + m * X₀ t) :
    IsProblemP4Solution σ m L v w_m (expSourceTransformTheta m Ψ)
      (expSourceBoundaryY m X₀) (expSourceBoundaryY m X₁) :=
  isProblemP4Solution_iff.mpr (p3_to_p4_core hm (isProblemP3Solution_iff.mp hp3) hX0_dom)

/-- Equivalence of `IsProblemP4PrintedSolution` and `IsProblemP4Solution` when `σ = 2`. -/
theorem isProblemP4PrintedSolution_iff_isProblemP4Solution_of_sigma_eq_two
    (m : ℝ) (L v w_m : ℝ → ℝ) (θ : ℝ → ℝ → ℝ) (Y₀ Y₁ : ℝ → ℝ) :
    IsProblemP4PrintedSolution 2 m L v w_m θ Y₀ Y₁ ↔ IsProblemP4Solution 2 m L v w_m θ Y₀ Y₁ := by
  rw [isProblemP4PrintedSolution_iff, isProblemP4Solution_iff, isProblemP4Core_iff,
    isProblemP4Core_iff]; simp only [show ∀ t, Real.log (2 * v t / (2 * w_m 0)) =
      Real.log (v t / w_m 0) from fun t ↦ by congr 1; exact mul_div_mul_left _ _ two_ne_zero]

/-- Printed variant of Theorem 2.9 mapping `IsProblemP3PrintedSolution` to
`IsProblemP4PrintedSolution`. -/
theorem theorem_2_9_theo_3_4_printed {σ m : ℝ} {L v w_m : ℝ → ℝ} {Ψ : ℝ → ℝ → ℝ} {X₀ X₁ : ℝ → ℝ}
    (hm : 0 < m) (hp3 : IsProblemP3PrintedSolution σ L v w_m Ψ X₀ X₁)
    (hX0_dom : ∀ t, 0 < t → 0 < 1 + m * X₀ t) :
    IsProblemP4PrintedSolution σ m L v w_m (expSourceTransformTheta m Ψ)
      (expSourceBoundaryY m X₀) (expSourceBoundaryY m X₁) := isProblemP4PrintedSolution_iff.mpr
  (p3_to_p4_core hm (isProblemP3PrintedSolution_iff.mp hp3) hX0_dom)

/-- Disproof for printed `2 / σ` in (13d) (`\label{P4-4}`, `main.tex:430`):
no solution of `(P_4)` satisfies `IsProblemP4PrintedSolution` for `0 < σ ≠ 2` and `w_m(0) > 0`. -/
theorem theorem_2_9_printed_P4_4_false_of_sigma_ne_two
    {σ m : ℝ} {L v w_m : ℝ → ℝ} {θ : ℝ → ℝ → ℝ} {Y₀ Y₁ : ℝ → ℝ}
    (hadm : IsAdmissibleStefanCoeffs L v w_m) (hwm0 : 0 < w_m 0) (hσ_pos : 0 < σ)
    (hσ_ne_two : σ ≠ 2) (hp4 : IsProblemP4Solution σ m L v w_m θ Y₀ Y₁) :
    ¬ IsProblemP4PrintedSolution σ m L v w_m θ Y₀ Y₁ := fun hprinted ↦ by
  rcases isProblemP4Core_iff.mp (isProblemP4Solution_iff.mp hp4) with ⟨_, _, _, _, _, _, _, h4, _⟩
  rcases isProblemP4Core_iff.mp (isProblemP4PrintedSolution_iff.mp hprinted) with
    ⟨_, _, _, _, _, _, _, hpr, _⟩
  have hv1_pos : 0 < v 1 := hadm.v_pos zero_lt_one
  have hr := Real.log_injOn_pos (mem_Ioi.mpr (div_pos hv1_pos hwm0))
    (mem_Ioi.mpr (div_pos (mul_pos zero_lt_two hv1_pos) (mul_pos hσ_pos hwm0)))
    (by rw [← (h4 1 zero_lt_one).2, (hpr 1 zero_lt_one).2])
  apply hσ_ne_two; field_simp [hv1_pos.ne', hwm0.ne', hσ_pos.ne'] at hr; linarith

/-- Public non-vacuity witness for `theorem_2_9_printed_P4_4_false_of_sigma_ne_two` and
`theorem_2_9_theo_3_4` at `σ = 1`, `m = 1`. -/
theorem theorem_2_9_printed_P4_4_hypotheses_inhabited :
    ∃ (σ m : ℝ) (L v w_m : ℝ → ℝ) (θ : ℝ → ℝ → ℝ) (Y₀ Y₁ : ℝ → ℝ),
      IsAdmissibleStefanCoeffs L v w_m ∧ 0 < w_m 0 ∧ 0 < σ ∧ σ ≠ 2 ∧ 0 < m ∧
      IsProblemP4Solution σ m L v w_m θ Y₀ Y₁ ∧
      ¬ IsProblemP4PrintedSolution σ m L v w_m θ Y₀ Y₁ := by
  obtain ⟨hadm, hwm0, hp3⟩ := isProblemP3Solution_quadInv_model
  have hp4 := theorem_2_9_theo_3_4 (m := 1) zero_lt_one hp3 fun _ _ ↦ by norm_num
  exact ⟨1, 1, _, _, _, _, _, _, hadm, hwm0, zero_lt_one, by norm_num, zero_lt_one, hp4,
    theorem_2_9_printed_P4_4_false_of_sigma_ne_two hadm hwm0 zero_lt_one (by norm_num) hp4⟩

/-! ### 3. Theorem 2.10: Inverse Transformation `(P_4) → (P_3)` (`main.tex:494-545`) -/

private theorem hd_invPsi {m : ℝ} (hm : m ≠ 0) (θ : ℝ → ℝ → ℝ) {x t : ℝ} (hx : 0 < 1 + m * x)
    (hθd : DifferentiableAt ℝ (fun η ↦ θ η t) (expSourceCoordY m x)) :
    HasDerivAt (fun ξ ↦ inverseExpSourcePsi m θ ξ t) ((partialSpace θ (expSourceCoordY m x) t -
      m * θ (expSourceCoordY m x) t) / (1 + m * x) ^ 2) x := by
  have h1 : HasDerivAt (fun ξ ↦ (1 + m * ξ)⁻¹) (-m / (1 + m * x) ^ 2) x :=
    (((by simpa using ((hasDerivAt_id' x).const_mul m).const_add 1 : HasDerivAt
      (fun ξ ↦ 1 + m * ξ) m x).inv hx.ne').congr_deriv (by ring))
  refine ((h1.mul ((hasDerivAt_partialSpace hθd).comp x (hd_coordY hm hx))).congr_of_eventuallyEq
    (Filter.Eventually.mono ((isOpen_lt continuous_const (continuous_const.add
      (continuous_const.mul continuous_id))).mem_nhds hx) fun ξ hξ ↦ invPsi_eq hm θ
      hξ)).congr_deriv (by dsimp only [Function.comp_def]; field_simp [hx.ne']; ring)
private theorem ps_inv_invPsi {m : ℝ} (hm : m ≠ 0) (θ : ℝ → ℝ → ℝ) {x t : ℝ}
    (hx : 0 < 1 + m * x) (hθd : DifferentiableAt ℝ (fun η ↦ θ η t) (expSourceCoordY m x))
    (hθ_ne : θ (expSourceCoordY m x) t ≠ 0) :
    partialSpace (fun ξ τ ↦ (inverseExpSourcePsi m θ ξ τ)⁻¹) x t =
      m * (θ (expSourceCoordY m x) t)⁻¹ +
        partialSpace (fun η τ ↦ (θ η τ)⁻¹) (expSourceCoordY m x) t := by
  have h_inv : deriv (fun ξ ↦ (inverseExpSourcePsi m θ ξ t)⁻¹) x = _ := ((hd_invPsi hm θ hx hθd).inv
    (by rw [invPsi_eq hm θ hx]; exact mul_ne_zero (inv_ne_zero hx.ne') hθ_ne)).deriv
  rw [partialSpace_apply, h_inv, ps_inv_eq hθd hθ_ne, invPsi_eq hm θ hx]
  field_simp [hx.ne', hθ_ne]; ring
private theorem hd_ps_inv_invPsi {m : ℝ} (hm : m ≠ 0) (θ : ℝ → ℝ → ℝ) {x t : ℝ}
    (hx : 0 < 1 + m * x) (hθ_nhds : ∀ᶠ ξ in 𝓝 x, 0 < 1 + m * ξ ∧
      DifferentiableAt ℝ (fun η ↦ θ η t) (expSourceCoordY m ξ) ∧ θ (expSourceCoordY m ξ) t ≠ 0)
    (hθ_inv_diff : DifferentiableAt ℝ (fun η ↦ partialSpace (fun η' τ ↦ (θ η' τ)⁻¹) η t)
      (expSourceCoordY m x)) :
    HasDerivAt (fun ξ ↦ partialSpace (fun ξ' τ ↦ (inverseExpSourcePsi m θ ξ' τ)⁻¹) ξ t)
      ((1 + m * x)⁻¹ * (m * partialSpace (fun η' τ ↦ (θ η' τ)⁻¹) (expSourceCoordY m x) t +
        partialSpace2 (fun η' τ ↦ (θ η' τ)⁻¹) (expSourceCoordY m x) t)) x := by
  rcases hθ_nhds.self_of_nhds with ⟨_, hθ_d0, hθ_ne0⟩
  have hd := hasDerivAt_partialSpace (u := fun η τ ↦ (θ η τ)⁻¹)
    (hθ_d0.hasDerivAt.inv hθ_ne0).differentiableAt
  refine ((((hd.comp x (hd_coordY hm hx)).const_mul m).add ((hasDerivAt_partialSpace2
    hθ_inv_diff).comp x (hd_coordY hm hx))).congr_of_eventuallyEq (hθ_nhds.mono fun ξ
      ⟨hξ, hξd, hξne⟩ ↦ ps_inv_invPsi hm θ hξ hξd hξne)).congr_deriv (by ring)
private theorem reg_invPsi {m : ℝ} (hm : 0 < m) {θ : ℝ → ℝ → ℝ} {Y₀ Y₁ : ℝ → ℝ}
    (hθ_reg : IsClassicalReciprocalRegOn θ (reciprocalDomain Y₀ Y₁)) :
    IsClassicalReciprocalRegOn (inverseExpSourcePsi m θ)
      (reciprocalDomain (inverseExpSourceBoundaryX m Y₀) (inverseExpSourceBoundaryX m Y₁)) := by
  rcases isClassicalReciprocalRegOn_iff.mp hθ_reg with ⟨hθ_c, hθy_c, hθt_c, hθi_c, hθ_d⟩
  let X₀ := inverseExpSourceBoundaryX m Y₀; let X₁ := inverseExpSourceBoundaryX m Y₁
  let Ψ := inverseExpSourcePsi m θ; have hm_ne := hm.ne'
  have hX0_dom (t : ℝ) : 0 < 1 + m * X₀ t := by
    dsimp [X₀]; rw [inverseExpSourceBoundaryX_apply, mul_div_cancel₀ _ hm_ne]
    linarith [Real.exp_pos (m * Y₀ t)]
  have hdom_pos {p : ℝ × ℝ} (hp : p ∈ reciprocalDomain X₀ X₁) : 0 < 1 + m * p.1 := by
    nlinarith [hX0_dom p.2, (mem_reciprocalDomain_iff.mp hp).2.1]
  let ψ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (expSourceCoordY m p.1, p.2)
  have hg_c : ContinuousOn (fun p : ℝ × ℝ ↦ 1 + m * p.1) (reciprocalDomain X₀ X₁) :=
    continuousOn_const.add (continuousOn_const.mul continuousOn_fst)
  have hψ_c : ContinuousOn ψ (reciprocalDomain X₀ X₁) := ContinuousOn.prodMk (fun p hp ↦
    (hd_coordY hm_ne (hdom_pos hp)).continuousAt.comp_continuousWithinAt
      continuousAt_fst.continuousWithinAt) continuousOn_snd
  have hψ_m : MapsTo ψ (reciprocalDomain X₀ X₁) (reciprocalDomain Y₀ Y₁) := fun ⟨x, t⟩ hp ↦
    let ⟨ht, hx0, hx1⟩ := mem_reciprocalDomain_iff.mp hp
    mem_reciprocalDomain_iff.mpr ⟨ht, (coordY_invBdryX hm_ne Y₀ t) ▸
      expSourceCoordY_strictMono hm (hX0_dom t) hx0, (coordY_invBdryX hm_ne Y₁ t) ▸
      expSourceCoordY_strictMono hm (hdom_pos hp) hx1⟩
  have hθ_nhds {p : ℝ × ℝ} (hp : p ∈ reciprocalDomain X₀ X₁) : ∀ᶠ ξ in 𝓝 p.1, 0 < 1 + m * ξ ∧
      DifferentiableAt ℝ (fun η ↦ θ η p.2) (expSourceCoordY m ξ) ∧
        θ (expSourceCoordY m ξ) p.2 ≠ 0 :=
    let hpM := mem_reciprocalDomain_iff.mp hp
    Filter.Eventually.mono (isOpen_Ioo.mem_nhds ⟨hpM.2.1, hpM.2.2⟩) fun ξ hξ ↦
      let hm' : (ξ, p.2) ∈ reciprocalDomain X₀ X₁ :=
        mem_reciprocalDomain_iff.mpr ⟨hpM.1, hξ.1, hξ.2⟩
      let hq := hθ_d (ψ (ξ, p.2)) (hψ_m hm'); ⟨hdom_pos hm', hq.2.1, hq.1⟩
  have hg_inv := hg_c.inv₀ fun p hp ↦ (hdom_pos hp).ne'
  have hc := hθ_c.comp hψ_c hψ_m; have hcy := hθy_c.comp hψ_c hψ_m
  refine isClassicalReciprocalRegOn_iff.mpr ⟨(hg_inv.mul hc).congr fun p hp ↦ by
      rw [Function.uncurry_apply_pair]; exact invPsi_eq hm_ne θ (hdom_pos hp),
    ((hcy.sub ((continuousOn_const (c := m)).mul hc)).div (hg_c.pow 2) fun p hp ↦
      pow_ne_zero 2 (hdom_pos hp).ne').congr fun p hp ↦ by
      rw [Function.uncurry_apply_pair, partialSpace_apply,
        (hd_invPsi hm_ne θ (hdom_pos hp) (hθ_d (ψ p) (hψ_m hp)).2.1).deriv]; rfl,
    (hg_inv.mul (hθt_c.comp hψ_c hψ_m)).congr fun p hp ↦ by
      rw [Function.uncurry_apply_pair, partialTime_apply, (funext fun τ ↦ invPsi_eq hm_ne θ
        (hdom_pos hp) : (fun τ ↦ Ψ p.1 τ) = _), deriv_const_mul_field, ← partialTime_apply]; rfl,
    (hg_inv.mul (((continuousOn_const (c := m)).mul ((hcy.div (hc.pow 2) fun p hp ↦ pow_ne_zero 2
        (hθ_d (ψ p) (hψ_m hp)).1).neg)).add (hθi_c.comp hψ_c hψ_m))).congr fun p hp ↦ by
      have hq := hθ_d (ψ p) (hψ_m hp); rw [Function.uncurry_apply_pair, ← partialSpace_partialSpace,
        partialSpace_apply, (hd_ps_inv_invPsi hm_ne θ (hdom_pos hp) (hθ_nhds hp) hq.2.2.2).deriv,
        ps_inv_eq hq.2.1 hq.1]; rfl,
    fun p hp ↦ let hq := hθ_d (ψ p) (hψ_m hp)
      ⟨(invPsi_eq hm_ne θ (hdom_pos hp)).symm ▸ mul_ne_zero (inv_ne_zero (hdom_pos hp).ne') hq.1,
        (hd_invPsi hm_ne θ (hdom_pos hp) hq.2.1).differentiableAt,
        (hq.2.2.1.const_mul (1 + m * p.1)⁻¹).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun τ ↦ invPsi_eq hm_ne θ (t := τ) (hdom_pos hp)),
        (hd_ps_inv_invPsi hm_ne θ (hdom_pos hp) (hθ_nhds hp) hq.2.2.2).differentiableAt⟩⟩

/-- **Theorem 2.10** (`main.tex:494-545`): maps `(θ, Y₀, Y₁)` solving `(P_4)` directly to
`(inverseExpSourcePsi m θ, inverseExpSourceBoundaryX m Y₀, inverseExpSourceBoundaryX m Y₁)`
solving `(P_3)`. -/
theorem theorem_2_10_P4_to_P3 {σ m : ℝ} {L v w_m : ℝ → ℝ} {θ : ℝ → ℝ → ℝ} {Y₀ Y₁ : ℝ → ℝ}
    (hm : 0 < m) (hp4 : IsProblemP4Solution σ m L v w_m θ Y₀ Y₁) :
    IsProblemP3Solution σ L v w_m (inverseExpSourcePsi m θ)
      (inverseExpSourceBoundaryX m Y₀) (inverseExpSourceBoundaryX m Y₁) := by
  rcases isProblemP4Core_iff.mp (isProblemP4Solution_iff.mp hp4) with
    ⟨hY_lt, hθ_ne, hθ_reg, hθ_bdry, h13a, h13b, h13c, h13d, h13e⟩
  have hθ_reg' := isClassicalReciprocalRegOn_iff.mp hθ_reg
  let X₀ := inverseExpSourceBoundaryX m Y₀; let X₁ := inverseExpSourceBoundaryX m Y₁
  let Ψ := inverseExpSourcePsi m θ; have hm_ne := hm.ne'
  have hX_dom (Y : ℝ → ℝ) (t : ℝ) : 0 < 1 + m * inverseExpSourceBoundaryX m Y t := by
    rw [inverseExpSourceBoundaryX_apply, mul_div_cancel₀ _ hm_ne]
    linarith [Real.exp_pos (m * Y t)]
  have hcoordX (Y : ℝ → ℝ) (t : ℝ) : expSourceCoordX m (Y t) = inverseExpSourceBoundaryX m Y t :=
    (coordY_invBdryX hm_ne Y t) ▸ expSourceCoordX_expSourceCoordY hm_ne (hX_dom Y t)
  have hθ_eq : expSourceTransformTheta m Ψ = θ := by
    ext y t; dsimp [Ψ]; rw [θ_eq_exp_mul hm_ne, inverseExpSourcePsi_apply,
      expSourceCoordY_expSourceCoordX hm_ne, ← mul_assoc, ← Real.exp_add]; simp
  have hΨ_bdry (t : ℝ) (ht : 0 < t) : DifferentiableAt ℝ (fun ξ ↦ Ψ ξ t) (X₀ t) ∧
      DifferentiableAt ℝ (fun ξ ↦ Ψ ξ t) (X₁ t) :=
    ⟨(hd_invPsi hm_ne θ (hX_dom Y₀ t) ((coordY_invBdryX hm_ne Y₀ t).symm ▸
      (hθ_bdry t ht).1)).differentiableAt, (hd_invPsi hm_ne θ (hX_dom Y₁ t)
      ((coordY_invBdryX hm_ne Y₁ t).symm ▸ (hθ_bdry t ht).2)).differentiableAt⟩
  have hy_lt {ξ t : ℝ} (h0 : X₀ t < ξ) (h1 : ξ < X₁ t) :
      0 < 1 + m * ξ ∧ Y₀ t < expSourceCoordY m ξ ∧ expSourceCoordY m ξ < Y₁ t :=
    let hx : 0 < 1 + m * ξ := by nlinarith [hX_dom Y₀ t]
    ⟨hx, (coordY_invBdryX hm_ne Y₀ t) ▸ expSourceCoordY_strictMono hm (hX_dom Y₀ t) h0,
      (coordY_invBdryX hm_ne Y₁ t) ▸ expSourceCoordY_strictMono hm hx h1⟩
  have hX_lt : ∀ t, 0 < t → X₀ t < X₁ t := fun t ht ↦ by
    dsimp only [X₀, X₁]; rw [← hcoordX Y₀ t, ← hcoordX Y₁ t]
    exact expSourceCoordX_strictMono hm (hY_lt t ht)
  have hΨ_ne : ∀ x t, 0 < t → X₀ t ≤ x → x ≤ X₁ t → Ψ x t ≠ 0 :=
    fun x t ht hx0 hx1 ↦ by
      have hx_pos : 0 < 1 + m * x := by nlinarith [hX_dom Y₀ t]
      dsimp only [Ψ]; rw [invPsi_eq hm_ne θ hx_pos]
      exact mul_ne_zero (inv_ne_zero hx_pos.ne') (hθ_ne _ t ht
        ((coordY_invBdryX hm_ne Y₀ t) ▸ coordY_mono hm (hX_dom Y₀ t) hx0)
        ((coordY_invBdryX hm_ne Y₁ t) ▸ coordY_mono hm hx_pos hx1))
  rw [isProblemP3Solution_iff, isProblemP3Core_iff]
  refine ⟨hX_lt, hΨ_ne,
    reg_invPsi hm hθ_reg, hΨ_bdry,
    fun x t ht hx0 hx1 ↦ by
      obtain ⟨hx_pos, hy0, hy1⟩ := hy_lt hx0 hx1
      have hθ_nhds := Filter.Eventually.mono (isOpen_Ioo.mem_nhds ⟨hx0, hx1⟩) fun ξ hξ ↦
        let ⟨hξ_pos, hξ0, hξ1⟩ := hy_lt hξ.1 hξ.2
        let hq := hθ_reg'.2.2.2.2 (expSourceCoordY m ξ, t)
          (mem_reciprocalDomain_iff.mpr ⟨ht, hξ0, hξ1⟩); And.intro hξ_pos (And.intro hq.2.1 hq.1)
      have hΨ_t : partialTime Ψ x t = (1 + m * x)⁻¹ * partialTime θ (expSourceCoordY m x) t := by
        rw [partialTime_apply, partialTime_apply, (funext fun τ ↦ invPsi_eq hm_ne θ hx_pos :
          (fun τ ↦ Ψ x τ) = _), deriv_const_mul_field]
      have hΨ_xx := (hd_ps_inv_invPsi hm_ne θ hx_pos hθ_nhds (hθ_reg'.2.2.2.2
        (expSourceCoordY m x, t) (mem_reciprocalDomain_iff.mpr ⟨ht, hy0, hy1⟩)).2.2.2).deriv
      rw [← partialSpace_apply, partialSpace_partialSpace] at hΨ_xx
      rw [hΨ_t, h13a _ t ht hy0 hy1, show Real.exp (m * expSourceCoordY m x) = 1 + m * x by
        rw [expSourceCoordY_apply, mul_div_cancel₀ _ hm_ne, Real.exp_log hx_pos], ps2_neg_inv,
        hΨ_xx]; field_simp [hx_pos.ne']; ring,
    fun t ht ↦ by
      have h_ae (τ : ℝ) (hτ : τ ∈ Ι (0 : ℝ) t) := by
        have hτ_pos : 0 < τ := (uIoc_of_le ht.le ▸ hτ).1
        have h := (bdry_comb_eq (σ := σ) hm_ne X₁ Ψ τ (w_m τ / (2 * L τ) - 1) (-1)
          (hX_dom Y₁ τ) (hΨ_bdry τ hτ_pos).2
          (hΨ_ne (X₁ τ) τ hτ_pos (hX_lt τ hτ_pos).le le_rfl)).symm
        simp only [neg_one_mul, ← sub_eq_add_neg] at h
        rwa [hθ_eq, expSourceBoundaryY_inverseExpSourceBoundaryX hm_ne] at h
      exact ⟨ii_congr (h13b t ht).1 fun τ hτ ↦ (h_ae τ hτ).symm, by
        rw [zero_add, int_congr h_ae, ← hcoordX Y₁ t, (h13b t ht).2.2, ← expSourceCoordY_apply,
          expSourceCoordX_expSourceCoordY hm_ne (h13b t ht).2.1, zero_add,
          expSourceIntegralI1_apply]⟩,
    fun t ht ↦ by
      have hbc := h13c t ht
      rw [← hθ_eq, θ_eq_exp_mul hm_ne, hcoordX, show σ * (Real.exp (m * Y₁ t) - 1) ^ 2 /
        (2 * m ^ 2) = σ * ((Real.exp (m * Y₁ t) - 1) / m) ^ 2 / 2 by field_simp [hm_ne],
        ← inverseExpSourceBoundaryX_apply] at hbc
      exact mul_left_cancel₀ (Real.exp_ne_zero (m * Y₁ t)) hbc,
    fun t ht ↦ by
      have h_ae (τ : ℝ) (_ : τ ∈ Ι (0 : ℝ) t) := by
        have h := (log_int_eq (σ := σ) hm_ne X₀ Ψ τ (hX_dom Y₀ τ)).symm
        rwa [hθ_eq, expSourceBoundaryY_inverseExpSourceBoundaryX hm_ne] at h
      exact ⟨ii_congr (h13d t ht).1 fun τ hτ ↦ (h_ae τ hτ).symm,
        by rw [int_congr h_ae]; exact (h13d t ht).2⟩,
    fun t ht ↦ by
      have h_ae (τ : ℝ) (hτ : τ ∈ Ι (0 : ℝ) t) := by
        have hτ_pos : 0 < τ := (uIoc_of_le ht.le ▸ hτ).1
        have h := bdry_comb_eq (σ := σ) hm_ne X₀ Ψ τ 1 1 (hX_dom Y₀ τ)
          (hΨ_bdry τ hτ_pos).1 (hΨ_ne (X₀ τ) τ hτ_pos le_rfl (hX_lt τ hτ_pos).le)
        simp only [mul_one, one_mul] at h
        rw [hθ_eq, expSourceBoundaryY_inverseExpSourceBoundaryX hm_ne] at h
        exact neg_eq_iff_eq_neg.mp (h.trans (by ring : _ =
          -(-partialSpace Ψ (X₀ τ) τ / (Ψ (X₀ τ) τ) ^ 3 - σ * X₀ τ / Ψ (X₀ τ) τ))).symm
      exact ⟨ii_congr (h13e t ht).1.neg fun τ hτ ↦ (h_ae τ hτ).symm, by
        rw [zero_add, int_congr h_ae, intervalIntegral.integral_neg, ← hcoordX Y₀ t,
          (h13e t ht).2.2, ← expSourceCoordY_apply,
          expSourceCoordX_expSourceCoordY hm_ne (h13e t ht).2.1, zero_add,
          expSourceIntegralI0_apply]⟩⟩

/-! ### 4. Theorem 2.11: Parametric Solutions and Hodograph Inverse (`main.tex:547-569`) -/

/-- Identity (17) (`\label{sol_2}`, `main.tex:554`): `parametricYFromW` equals the logarithmic
coordinate transform `expSourceCoordY m` composed with `coleHopfTransform σ w`. -/
theorem parametricYFromW_eq_expSourceCoordY_coleHopf (σ m : ℝ) (w : ℝ → ℝ → ℝ) (z t : ℝ) :
    parametricYFromW σ m w z t = expSourceCoordY m (coleHopfTransform σ w z t) := by
  rw [parametricYFromW_apply, expSourceCoordY_apply, coleHopfTransform_apply, show 1 - 2 * m *
    partialSpace w z t / (σ * w z t) = 1 + m * (-(2 / σ) * (partialSpace w z t / w z t))
    by ring]; ring

/-- First identity of (18) (`\label{sol_3}`, `main.tex:556`): `parametricY0FromW` equals
`expSourceBoundaryY m (reciprocalBoundaryX0 (coleHopfTransform σ w))`. -/
theorem parametricY0FromW_eq_expSourceBoundaryY (σ m : ℝ) (w : ℝ → ℝ → ℝ) (t : ℝ) :
    parametricY0FromW σ m w t =
      expSourceBoundaryY m (reciprocalBoundaryX0 (coleHopfTransform σ w)) t := by
  rw [parametricY0FromW_apply, expSourceBoundaryY_apply, reciprocalBoundaryX0_apply,
    ← expSourceCoordY_apply, parametricYFromW_eq_expSourceCoordY_coleHopf]

/-- Second identity of (18) (`\label{sol_3}`, `main.tex:556`): `parametricY1FromW` equals
`expSourceBoundaryY m (reciprocalBoundaryX1 (coleHopfTransform σ w) s)`. -/
theorem parametricY1FromW_eq_expSourceBoundaryY (σ m : ℝ) (w : ℝ → ℝ → ℝ) (s : ℝ → ℝ) (t : ℝ) :
    parametricY1FromW σ m w s t =
      expSourceBoundaryY m (reciprocalBoundaryX1 (coleHopfTransform σ w) s) t := by
  rw [parametricY1FromW_apply, expSourceBoundaryY_apply, reciprocalBoundaryX1_apply,
    ← expSourceCoordY_apply, parametricYFromW_eq_expSourceCoordY_coleHopf]

/-- Parametric reciprocal formula (`main.tex:561`):
`parametricPsiFromW σ w z t = (partialSpace (coleHopfTransform σ w) z t)⁻¹`. -/
theorem parametricPsiFromW_eq_inv_partialSpace_coleHopf {σ : ℝ} {w : ℝ → ℝ → ℝ} {z t : ℝ}
    (hσ : σ ≠ 0) (hw : w z t ≠ 0) (hd1 : DifferentiableAt ℝ (fun ξ ↦ w ξ t) z)
    (hd2 : DifferentiableAt ℝ (fun ξ ↦ partialSpace w ξ t) z) :
    parametricPsiFromW σ w z t = (partialSpace (coleHopfTransform σ w) z t)⁻¹ := by
  rw [parametricPsiFromW_apply, coleHopfTransform_partialSpace σ w z t hw hd1 hd2]; field_simp [hσ,
    hw]

/-- Identity (16) (`\label{sol_1}`, `main.tex:550`): evaluating
`expSourceTransformTheta m Ψ` at `y = parametricYFromW σ m w z t` yields
`parametricThetaFromW σ m w z t`. -/
theorem parametricThetaFromW_eq_expSourceTransformTheta {σ m : ℝ} {w Ψ : ℝ → ℝ → ℝ} {z t : ℝ}
    (hσ : σ ≠ 0) (hm : m ≠ 0) (hw : w z t ≠ 0) (hlog_pos : 0 < 1 + m * coleHopfTransform σ w z t)
    (hΨ : Ψ (coleHopfTransform σ w z t) t = parametricPsiFromW σ w z t) :
    parametricThetaFromW σ m w z t =
      expSourceTransformTheta m Ψ (parametricYFromW σ m w z t) t := by
  rw [parametricYFromW_eq_expSourceCoordY_coleHopf, θ_eq_exp_mul hm,
    expSourceCoordX_expSourceCoordY hm hlog_pos, hΨ, expSourceCoordY_apply, mul_div_cancel₀ _ hm,
    Real.exp_log hlog_pos, coleHopfTransform_apply, parametricPsiFromW_apply,
    parametricThetaFromW_apply]; field_simp [hσ, hw]; ring

/-- Implicit hodograph spatial inverse `z(x, t)` of `z ↦ coleHopfTransform σ w z t` on a
monotone domain covering `[0, s(t)]` (`main.tex:564`). -/
def hodographZFromW (σ : ℝ) (w : ℝ → ℝ → ℝ) (s : ℝ → ℝ) (x t : ℝ) : ℝ :=
  Classical.epsilon (fun z ↦ coleHopfTransform σ w z t = x ∧
    ContinuousOn (fun ξ ↦ coleHopfTransform σ w ξ t) (uIcc 0 z ∪ uIcc z (s t)) ∧
    ∀ ξ ∈ uIcc 0 z ∪ uIcc z (s t), DifferentiableAt ℝ (fun η ↦ coleHopfTransform σ w η t) ξ ∧
      0 < partialSpace (coleHopfTransform σ w) ξ t)
theorem hodographZFromW_def (σ : ℝ) (w : ℝ → ℝ → ℝ) (s : ℝ → ℝ) :
    hodographZFromW σ w s = fun x t ↦ Classical.epsilon (fun z ↦ coleHopfTransform σ w z t = x ∧
      ContinuousOn (fun ξ ↦ coleHopfTransform σ w ξ t) (uIcc 0 z ∪ uIcc z (s t)) ∧
      ∀ ξ ∈ uIcc 0 z ∪ uIcc z (s t), DifferentiableAt ℝ (fun η ↦ coleHopfTransform σ w η t) ξ ∧
        0 < partialSpace (coleHopfTransform σ w) ξ t) := by rfl
theorem hodographZFromW_apply (σ : ℝ) (w : ℝ → ℝ → ℝ) (s : ℝ → ℝ) (x t : ℝ) :
    hodographZFromW σ w s x t = Classical.epsilon (fun z ↦ coleHopfTransform σ w z t = x ∧
      ContinuousOn (fun ξ ↦ coleHopfTransform σ w ξ t) (uIcc 0 z ∪ uIcc z (s t)) ∧
      ∀ ξ ∈ uIcc 0 z ∪ uIcc z (s t), DifferentiableAt ℝ (fun η ↦ coleHopfTransform σ w η t) ξ ∧
        0 < partialSpace (coleHopfTransform σ w) ξ t) := by rfl

/-- Reciprocal field `Ψ(x, t)` induced by the Cole-Hopf hodograph inverse `z(x, t)` via
`parametricPsiFromW σ w (z(x, t)) t` (`main.tex:561`). -/
def hodographPsiFromW (σ : ℝ) (w : ℝ → ℝ → ℝ) (s : ℝ → ℝ) (x t : ℝ) : ℝ :=
  parametricPsiFromW σ w (hodographZFromW σ w s x t) t
theorem hodographPsiFromW_def (σ : ℝ) (w : ℝ → ℝ → ℝ) (s : ℝ → ℝ) : hodographPsiFromW σ w s =
    fun x t ↦ parametricPsiFromW σ w (hodographZFromW σ w s x t) t := by rfl
theorem hodographPsiFromW_apply (σ : ℝ) (w : ℝ → ℝ → ℝ) (s : ℝ → ℝ) (x t : ℝ) :
    hodographPsiFromW σ w s x t = parametricPsiFromW σ w (hodographZFromW σ w s x t) t := by rfl
private def zCond (σ : ℝ) (w : ℝ → ℝ → ℝ) (s : ℝ → ℝ) (x t z : ℝ) : Prop :=
  coleHopfTransform σ w z t = x ∧
    ContinuousOn (fun ξ ↦ coleHopfTransform σ w ξ t) (uIcc 0 z ∪ uIcc z (s t)) ∧
    ∀ ξ ∈ uIcc 0 z ∪ uIcc z (s t), DifferentiableAt ℝ (fun η ↦ coleHopfTransform σ w η t) ξ ∧
      0 < partialSpace (coleHopfTransform σ w) ξ t
private theorem z_unique {σ : ℝ} {w : ℝ → ℝ → ℝ} {s : ℝ → ℝ} {t x z₁ z₂ : ℝ}
    (h1 : zCond σ w s x t z₁) (h2 : zCond σ w s x t z₂) : z₁ = z₂ := by
  let f := fun ξ ↦ coleHopfTransform σ w ξ t
  have hm {z : ℝ} (hz : zCond σ w s x t z) : StrictMonoOn f (uIcc 0 z) :=
    strictMonoOn_of_deriv_pos (convex_uIcc 0 z) (hz.2.1.mono subset_union_left) fun ξ hξ ↦ by
      rw [← partialSpace_apply]; exact (hz.2.2 ξ (Or.inl (interior_subset hξ))).2
  have h_imp {a b : ℝ} (hab : a < b) (ha : StrictMonoOn f (uIcc 0 a))
      (hb : StrictMonoOn f (uIcc 0 b)) : f a < f b := (le_or_gt b 0).elim
    (fun hb0 ↦ ha right_mem_uIcc (mem_uIcc.mpr (Or.inr ⟨hab.le, hb0⟩)) hab)
    fun hb0 ↦ (lt_or_ge a 0).elim (fun ha0 ↦ (ha right_mem_uIcc left_mem_uIcc ha0).trans
      (hb left_mem_uIcc right_mem_uIcc hb0))
    fun ha0 ↦ hb (mem_uIcc.mpr (Or.inl ⟨ha0, hab.le⟩)) right_mem_uIcc hab
  exact (lt_trichotomy z₁ z₂).elim (fun h ↦ absurd (h1.1.trans h2.1.symm)
    (h_imp h (hm h1) (hm h2)).ne) fun h ↦ h.elim id fun h ↦ absurd (h2.1.trans h1.1.symm)
      (h_imp h (hm h2) (hm h1)).ne
private theorem z_spec_Icc {σ : ℝ} {w : ℝ → ℝ → ℝ} {s : ℝ → ℝ} {t a b x : ℝ}
    (ha : a ≤ 0) (hs : 0 ≤ s t) (hb : s t ≤ b)
    (hx_c : ContinuousOn (fun ξ ↦ coleHopfTransform σ w ξ t) (Icc a b))
    (hx_d : ∀ ξ ∈ Icc a b, DifferentiableAt ℝ (fun η ↦ coleHopfTransform σ w η t) ξ ∧
      0 < partialSpace (coleHopfTransform σ w) ξ t)
    (hx : x ∈ Icc (coleHopfTransform σ w a t) (coleHopfTransform σ w b t)) :
    hodographZFromW σ w s x t ∈ Icc a b ∧
      coleHopfTransform σ w (hodographZFromW σ w s x t) t = x := by
  obtain ⟨z, hz_mem, hz_eq⟩ := intermediate_value_Icc (ha.trans (hs.trans hb)) hx_c hx
  have hsub : uIcc 0 z ∪ uIcc z (s t) ⊆ Icc a b := union_subset
    (uIcc_subset_Icc ⟨ha, hs.trans hb⟩ hz_mem) (uIcc_subset_Icc hz_mem ⟨ha.trans hs, hb⟩)
  have h2 : zCond σ w s x t z := ⟨hz_eq, hx_c.mono hsub, fun ξ hξ ↦ hx_d ξ (hsub hξ)⟩
  rw [show hodographZFromW σ w s x t = z from hodographZFromW_apply .. ▸
    z_unique (Classical.epsilon_spec ⟨z, h2⟩) h2]; exact ⟨hz_mem, hz_eq⟩
private theorem z_coleHopf_eq {σ : ℝ} {w : ℝ → ℝ → ℝ} {s : ℝ → ℝ} {t a b z : ℝ}
    (ha : a ≤ 0) (hs : 0 ≤ s t) (hb : s t ≤ b) (hz : z ∈ Icc a b)
    (hx_c : ContinuousOn (fun ξ ↦ coleHopfTransform σ w ξ t) (Icc a b))
    (hx_d : ∀ ξ ∈ Icc a b, DifferentiableAt ℝ (fun η ↦ coleHopfTransform σ w η t) ξ ∧
      0 < partialSpace (coleHopfTransform σ w) ξ t) :
    hodographZFromW σ w s (coleHopfTransform σ w z t) t = z :=
  have hm : StrictMonoOn (fun ξ ↦ coleHopfTransform σ w ξ t) (Icc a b) :=
    strictMonoOn_of_deriv_pos (convex_Icc a b) hx_c fun ξ hξ ↦
      partialSpace_apply .. ▸ (hx_d ξ (interior_subset hξ)).2
  let ⟨hmem, heq⟩ := z_spec_Icc ha hs hb hx_c hx_d
    ⟨hm.monotoneOn (left_mem_Icc.mpr (ha.trans (hs.trans hb))) hz hz.1,
      hm.monotoneOn hz (right_mem_Icc.mpr (ha.trans (hs.trans hb))) hz.2⟩; hm.injOn hmem hz heq
private theorem cd_dir {u g : ℝ → ℝ → ℝ} {p : ℝ × ℝ} {n : ℕ} {v : ℝ × ℝ}
    (hu : ContDiffAt ℝ (n + 1 : ℕ) (Function.uncurry u) p) (hg : ∀ q, DifferentiableAt ℝ
      (Function.uncurry u) q → g q.1 q.2 = fderiv ℝ (Function.uncurry u) q v) :
    ContDiffAt ℝ n (Function.uncurry g) p := ((hu.fderiv_right (by norm_cast)).clm_apply
  contDiffAt_const : ContDiffAt ℝ n (fun q : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry u) q v) p
  ).congr_of_eventuallyEq ((hu.eventually (by simp)).mono fun q hq ↦
    hg q (hq.differentiableAt (by simp)))
private theorem cd_x {u : ℝ → ℝ → ℝ} {p : ℝ × ℝ} {n : ℕ} (hu : ContDiffAt ℝ (n + 1 : ℕ)
    (Function.uncurry u) p) : ContDiffAt ℝ n (Function.uncurry (partialSpace u)) p :=
  cd_dir hu fun q hq ↦ by rw [partialSpace_apply]; exact (hq.hasFDerivAt.comp_hasDerivAt q.1
    ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))).deriv
private theorem cd_t {u : ℝ → ℝ → ℝ} {p : ℝ × ℝ} {n : ℕ} (hu : ContDiffAt ℝ (n + 1 : ℕ)
    (Function.uncurry u) p) : ContDiffAt ℝ n (Function.uncurry (partialTime u)) p :=
  cd_dir hu fun q hq ↦ by rw [partialTime_apply]; exact (hq.hasFDerivAt.comp_hasDerivAt q.2
    ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))).deriv
private theorem cd_xx {u : ℝ → ℝ → ℝ} {p : ℝ × ℝ} {n : ℕ} (hu : ContDiffAt ℝ (n + 2 : ℕ)
    (Function.uncurry u) p) : ContDiffAt ℝ n (Function.uncurry (partialSpace2 u)) p :=
  (cd_x (n := n) (cd_x (n := n + 1) hu)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun ⟨z, t⟩ ↦ (partialSpace_partialSpace u z t).symm)
private theorem cd_xxx {u : ℝ → ℝ → ℝ} {p : ℝ × ℝ} {n : ℕ} (hu : ContDiffAt ℝ (n + 3 : ℕ)
    (Function.uncurry u) p) : ContDiffAt ℝ n (Function.uncurry (partialSpace3 u)) p :=
  (cd_x (n := n) (cd_xx (n := n + 1) hu)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun ⟨z, t⟩ ↦ (partialSpace_partialSpace2 u z t).symm)
private theorem cd2_ch {σ : ℝ} {w : ℝ → ℝ → ℝ} {p : ℝ × ℝ}
    (hw : ContDiffAt ℝ 3 (Function.uncurry w) p) (hw_ne : w p.1 p.2 ≠ 0) :
    ContDiffAt ℝ 2 (Function.uncurry (coleHopfTransform σ w)) p := by
  have hfn : Function.uncurry (coleHopfTransform σ w) =
      fun q ↦ -(2 / σ) • (Function.uncurry (partialSpace w) q / Function.uncurry w q) :=
    funext fun ⟨z, t⟩ ↦ by simp [coleHopfTransform_apply, smul_eq_mul]
  rw [hfn]; exact ((cd_x (n := 2) hw).div (hw.of_le (by norm_num)) hw_ne).const_smul (-(2 / σ))
private theorem diff_x {u : ℝ → ℝ → ℝ} {z t : ℝ} (hu : DifferentiableAt ℝ (Function.uncurry u)
    (z, t)) : DifferentiableAt ℝ (fun ξ ↦ u ξ t) z :=
  hu.comp (f := fun ξ ↦ (ξ, t)) z (differentiableAt_id.prodMk (differentiableAt_const t))
private theorem diff_x_cd {u : ℝ → ℝ → ℝ} {z t : ℝ} {n : ℕ} (hu : ContDiffAt ℝ (n + 1 : ℕ)
    (Function.uncurry u) (z, t)) : DifferentiableAt ℝ (fun ξ ↦ u ξ t) z :=
  diff_x (hu.differentiableAt (by simp))
private theorem cont_x {u : ℝ → ℝ → ℝ} {z t : ℝ} (hu : ContinuousAt (Function.uncurry u) (z, t)) :
    ContinuousAt (fun ξ ↦ u ξ t) z :=
  hu.comp (f := fun ξ ↦ (ξ, t)) ((continuousAt_id' z).prodMk continuousAt_const)
private theorem cont_t {u : ℝ → ℝ → ℝ} {z t : ℝ} (hu : ContinuousAt (Function.uncurry u) (z, t)) :
    ContinuousAt (fun τ ↦ u z τ) t :=
  hu.comp (f := fun τ ↦ (z, τ)) (continuousAt_const.prodMk (continuousAt_id' t))
private theorem cont_pair {u : ℝ → ℝ → ℝ} {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hu : ContinuousAt (Function.uncurry u) (f q, q.2)) (hf : ContinuousAt f q) :
    ContinuousAt (fun p : ℝ × ℝ ↦ u (f p) p.2) q :=
  hu.comp (f := fun p : ℝ × ℝ ↦ (f p, p.2)) (hf.prodMk continuousAt_snd)
private theorem cont_delta {f : ℝ → ℝ} {t₀ η : ℝ} (hf : ContinuousAt f t₀) (hη : 0 < η) :
    ∃ δ > 0, ∀ {τ}, |τ - t₀| < δ → |f τ - f t₀| < η :=
  let ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp hf η hη
  ⟨δ, hδ, fun hτ ↦ by rw [← Real.dist_eq]; exact h (by rwa [Real.dist_eq])⟩
private theorem diff_xx_ch {σ : ℝ} {w : ℝ → ℝ → ℝ} {z t : ℝ}
    (hw : ContDiffAt ℝ 3 (Function.uncurry w) (z, t)) (hw_ne : w z t ≠ 0)
    (hd_wzzz : DifferentiableAt ℝ (fun ξ ↦ partialSpace3 w ξ t) z) :
    DifferentiableAt ℝ (fun ξ ↦ partialSpace2 (coleHopfTransform σ w) ξ t) z :=
  have h3 := ((continuousAt_id' z).prodMk continuousAt_const).tendsto.eventually
    (hw.eventually (by simp))
  have hd_w := diff_x_cd hw; have hd_wz := diff_x_cd (cd_x (n := 2) hw)
  have hd_wzz := diff_x_cd (cd_xx (n := 1) hw)
  ((((hd_wzzz.div hd_w hw_ne).sub (((hd_wz.const_mul 3).mul hd_wzz).div (hd_w.pow 2)
    (pow_ne_zero 2 hw_ne))).add (((hd_wz.pow 3).const_mul 2).div (hd_w.pow 3)
      (pow_ne_zero 3 hw_ne))).const_mul _).congr_of_eventuallyEq
    ((h3.and ((h3.and ((cont_x hw.continuousAt).eventually_ne hw_ne)).mono fun ξ ⟨hξ3, hξne⟩ ↦
      ⟨hξne, diff_x_cd hξ3, diff_x_cd (cd_x (n := 2) hξ3)⟩).eventually_nhds).mono
      fun ξ ⟨hξ3, hξ⟩ ↦
        coleHopfTransform_partialSpace2 σ w ξ t hξ (diff_x_cd (cd_xx (n := 1) hξ3)))
private theorem ch_open_c2 {σ : ℝ} {w : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hw_c3 : ∀ p ∈ closedMovingSlice s, ContDiffAt ℝ 3 (Function.uncurry w) p)
    (hw_pos : ∀ p ∈ closedMovingSlice s, 0 < w p.1 p.2) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ closedMovingSlice s ⊆ U ∧
      ∀ q ∈ U, ContDiffAt ℝ 3 (Function.uncurry w) q ∧ w q.1 q.2 ≠ 0 ∧
        ContDiffAt ℝ 2 (Function.uncurry (coleHopfTransform σ w)) q :=
  ⟨interior {q : ℝ × ℝ | ContDiffAt ℝ 3 (Function.uncurry w) q ∧ w q.1 q.2 ≠ 0}, isOpen_interior,
    fun p hp ↦ mem_interior_iff_mem_nhds.mpr (Filter.inter_mem ((hw_c3 p hp).eventually (by simp))
      ((hw_c3 p hp).continuousAt.eventually_ne (hw_pos p hp).ne')),
    fun _ hq ↦ ⟨(interior_subset hq).1, (interior_subset hq).2,
      cd2_ch (interior_subset hq).1 (interior_subset hq).2⟩⟩
private theorem box_props {σ : ℝ} {w : ℝ → ℝ → ℝ} {s : ℝ → ℝ} {U : Set (ℝ × ℝ)} {t₀ : ℝ}
    (hσ : 0 < σ) (ht₀ : 0 < t₀) (hs_pos : ∀ τ, 0 < τ → 0 < s τ) (hs_cont : ContinuousAt s t₀)
    (hU_open : IsOpen U) (hU_sub : closedMovingSlice s ⊆ U) (hU_props : ∀ q ∈ U, ContDiffAt ℝ 3
      (Function.uncurry w) q ∧ w q.1 q.2 ≠ 0 ∧ ContDiffAt ℝ 2 (Function.uncurry
      (coleHopfTransform σ w)) q) (hxz_pos : ∀ p ∈ closedMovingSlice s,
      0 < partialSpace (coleHopfTransform σ w) p.1 p.2) :
    let x := coleHopfTransform σ w; let Ψ := hodographPsiFromW σ w s
    let z := hodographZFromW σ w s
    ∃ W : Set (ℝ × ℝ), IsOpen W ∧ Icc (x 0 t₀) (x (s t₀) t₀) ×ˢ {t₀} ⊆ W ∧
      ∀ q ∈ W, DifferentiableAt ℝ (Function.uncurry Ψ) q ∧ partialSpace Ψ q.1 q.2 =
        -partialSpace2 x (z q.1 q.2) q.2 / (partialSpace x (z q.1 q.2) q.2) ^ 3 ∧ ContinuousAt
        (Function.uncurry (partialSpace Ψ)) q ∧ ContinuousAt (Function.uncurry (partialTime Ψ)) q
        ∧ DifferentiableAt ℝ (fun ξ ↦ z ξ q.2) q.1 ∧ (x 0 q.2 < q.1 → q.1 < x (s q.2) q.2 →
        0 < q.2 → (z q.1 q.2, q.2) ∈ movingDomain s) ∧
        Ψ q.1 q.2 = (partialSpace x (z q.1 q.2) q.2)⁻¹ := by
  intro x Ψ z
  let U₁ := (U ∩ Prod.snd ⁻¹' Ioi 0) ∩ (fun q : ℝ × ℝ ↦ partialSpace x q.1 q.2) ⁻¹' Ioi 0
  have hU₁_open : IsOpen U₁ := ContinuousOn.isOpen_inter_preimage (fun q hq ↦
    (cd_x (n := 1) (hU_props q hq.1).2.2).continuousAt.continuousWithinAt)
    (hU_open.inter (continuous_snd.isOpen_preimage _ isOpen_Ioi)) isOpen_Ioi
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := ((isCompact_Icc (a := 0) (b := s t₀)).prod
    (isCompact_singleton (x := t₀))).exists_thickening_subset_open hU₁_open fun ⟨ζ, τ⟩ h ↦ by
    rcases mem_singleton_iff.mp h.2 with rfl
    have hm := mem_closedMovingSlice_iff.mpr ⟨ht₀, h.1.1, h.1.2⟩
    exact ⟨⟨hU_sub hm, ht₀⟩, hxz_pos _ hm⟩
  let a := -(δ / 2); let b := s t₀ + δ / 2
  have hab₀ : a < 0 ∧ s t₀ < b := ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  have hrect {ζ τ : ℝ} (hζ : ζ ∈ Icc a b) (hτ : |τ - t₀| < δ / 2) : (ζ, τ) ∈ U₁ := by
    refine hδ_sub (Metric.mem_thickening_iff.mpr ⟨(max 0 (min (s t₀) ζ), t₀),
      ⟨⟨le_max_left _ _, max_le (hs_pos t₀ ht₀).le (min_le_left _ _)⟩, rfl⟩, ?_⟩)
    have hdz : |ζ - max 0 (min (s t₀) ζ)| ≤ δ / 2 := by
      have hs0 := (hs_pos t₀ ht₀).le; dsimp [a, b] at hζ; simp only [min_def, max_def]
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith [hζ.1, hζ.2, hδ_pos]
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt (hdz.trans_lt (by linarith)) (hτ.trans (by linarith))
  have hx_cd {ζ τ : ℝ} (hζ : ζ ∈ Icc a b) (hτ : |τ - t₀| < δ / 2) :=
    (hU_props _ (hrect hζ hτ).1.1).2.2
  have hcd {c τ : ℝ} (hc : c ∈ Icc a b) (hτ : |τ - t₀| < δ / 2) {r : ℝ} (hr : 0 < r) :=
    cont_delta (cont_t (hx_cd hc hτ).continuousAt) hr
  have hx_mono {τ : ℝ} (hτ : |τ - t₀| < δ / 2) : StrictMonoOn (fun ζ ↦ x ζ τ) (Icc a b) :=
    strictMonoOn_of_deriv_pos (convex_Icc a b) (fun ζ hζ ↦
      (cont_x (hx_cd hζ hτ).continuousAt).continuousWithinAt) fun ζ hζ ↦ by
      rw [← partialSpace_apply]; exact (hrect (interior_subset hζ) hτ).2
  obtain ⟨ε₀, hε₀_pos, hε₀⟩ := cont_delta hs_cont (half_pos hδ_pos)
  let ε₁ := min ε₀ (min (δ / 2) (t₀ / 2))
  have ht_ok {τ : ℝ} (hτ : |τ - t₀| < ε₁) : 0 < τ ∧ 0 < s τ ∧ s τ < b ∧ |τ - t₀| < δ / 2 :=
    have hτ_pos : 0 < τ := by
      linarith [(abs_lt.mp (hτ.trans_le ((min_le_right _ _).trans (min_le_right _ _)))).1]
    ⟨hτ_pos, hs_pos τ hτ_pos, by dsimp [b]; linarith [(abs_lt.mp (hε₀ (hτ.trans_le
      (min_le_left _ _)))).2], hτ.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have ht₀_d : |t₀ - t₀| < δ / 2 := by simpa using half_pos hδ_pos
  have hab : a ≤ b := by dsimp [a, b]; linarith [hs_pos t₀ ht₀]
  let η := min (x 0 t₀ - x a t₀) (x b t₀ - x (s t₀) t₀) / 2
  have hη_pos : 0 < η := half_pos (lt_min (sub_pos.mpr (hx_mono ht₀_d ⟨le_rfl, hab⟩
    ⟨hab₀.1.le, (hs_pos t₀ ht₀).le.trans hab₀.2.le⟩ hab₀.1)) (sub_pos.mpr (hx_mono ht₀_d
      ⟨hab₀.1.le.trans (hs_pos t₀ ht₀).le, hab₀.2.le⟩ ⟨hab, le_rfl⟩ hab₀.2)))
  obtain ⟨εa, hεa_pos, hεa⟩ := hcd ⟨le_rfl, hab⟩ ht₀_d hη_pos
  obtain ⟨εb, hεb_pos, hεb⟩ := hcd ⟨hab, le_rfl⟩ ht₀_d hη_pos
  let ε₂ := min ε₁ (min εa εb)
  let W := Ioo (x 0 t₀ - η) (x (s t₀) t₀ + η) ×ˢ Ioo (t₀ - ε₂) (t₀ + ε₂)
  have hW_open : IsOpen W := isOpen_Ioo.prod isOpen_Ioo
  have hW_sub : Icc (x 0 t₀) (x (s t₀) t₀) ×ˢ {t₀} ⊆ W := fun ⟨ξ, τ⟩ ⟨hξ, hτ⟩ ↦ by
    rcases mem_singleton_iff.mp hτ with rfl
    have hε₂ :=
      lt_min (lt_min hε₀_pos (lt_min (half_pos hδ_pos) (half_pos ht₀))) (lt_min hεa_pos hεb_pos)
    exact ⟨⟨by linarith [hξ.1], by linarith [hξ.2]⟩, ⟨by linarith, by linarith⟩⟩
  have hW_mem {q : ℝ × ℝ} (hq : q ∈ W) : 0 < q.2 ∧ 0 < s q.2 ∧ s q.2 < b ∧ |q.2 - t₀| < δ / 2 ∧
      z q.1 q.2 ∈ Ioo a b ∧ (z q.1 q.2, q.2) ∈ U₁ ∧ x (z q.1 q.2) q.2 = q.1 := by
    rcases q with ⟨ξ, τ⟩
    have hτ2 : |τ - t₀| < ε₂ := abs_lt.mpr ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩
    obtain ⟨hτ_pos, hsτ_pos, hsτ_b, hτ_d⟩ := ht_ok (hτ2.trans_le (min_le_left _ _))
    have hda := (abs_lt.mp (hεa (hτ2.trans_le ((min_le_right _ _).trans (min_le_left _ _))))).2
    have hdb := (abs_lt.mp (hεb (hτ2.trans_le ((min_le_right _ _).trans (min_le_right _ _))))).1
    have h2η : 2 * η ≤ x 0 t₀ - x a t₀ ∧ 2 * η ≤ x b t₀ - x (s t₀) t₀ := by
      dsimp [η]; rw [mul_div_cancel₀ _ two_ne_zero]; exact ⟨min_le_left _ _, min_le_right _ _⟩
    obtain ⟨hz_icc, hz_eq⟩ := z_spec_Icc (x := ξ) hab₀.1.le hsτ_pos.le hsτ_b.le
      (fun ζ hζ ↦ (cont_x (hx_cd hζ hτ_d).continuousAt).continuousWithinAt)
      (fun ζ hζ ↦ ⟨diff_x_cd (n := 1) (hx_cd hζ hτ_d), (hrect hζ hτ_d).2⟩)
      ⟨by linarith [hq.1.1, hda, h2η.1], by linarith [hq.1.2, hdb, h2η.2]⟩
    exact ⟨hτ_pos, hsτ_pos, hsτ_b, hτ_d, ⟨lt_of_le_of_ne hz_icc.1 fun h ↦ by
        dsimp [z] at h; rw [← h] at hz_eq; change x a τ = ξ at hz_eq
        linarith [hq.1.1, hda, h2η.1],
      lt_of_le_of_ne hz_icc.2 fun h ↦ by
        dsimp [z] at h; rw [h] at hz_eq; change x b τ = ξ at hz_eq
        linarith [hq.1.2, hdb, h2η.2]⟩, hrect hz_icc hτ_d, hz_eq⟩
  have hz_cont : ∀ q ∈ W, ContinuousAt (Function.uncurry z) q := fun ⟨ξ₀, τ₀⟩ hq ↦ by
    obtain ⟨_, _, _, hτ_d, hz₀_ioo, _, hz₀_eq⟩ := hW_mem hq
    dsimp only at hτ_d hz₀_ioo hz₀_eq; let z₀ := z ξ₀ τ₀
    refine Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
    let e := min (ε / 2) (min (z₀ - a) (b - z₀) / 2)
    have he_pos : 0 < e :=
      lt_min (half_pos hε) (half_pos (lt_min (sub_pos.mpr hz₀_ioo.1) (sub_pos.mpr hz₀_ioo.2)))
    have he1 : e ≤ min (z₀ - a) (b - z₀) / 2 := min_le_right _ _
    have he : e ≤ ε / 2 ∧ z₀ - e ∈ Icc a b ∧ z₀ + e ∈ Icc a b := ⟨min_le_left _ _,
      ⟨by linarith [he1, min_le_left (z₀ - a) (b - z₀)], by linarith [he_pos, hz₀_ioo.2]⟩,
      ⟨by linarith [he_pos, hz₀_ioo.1], by linarith [he1, min_le_right (z₀ - a) (b - z₀)]⟩⟩
    let hc : z₀ ∈ Icc a b := ⟨hz₀_ioo.1.le, hz₀_ioo.2.le⟩
    have hx_lo : x (z₀ - e) τ₀ < ξ₀ := hz₀_eq ▸ hx_mono hτ_d he.2.1 hc (by linarith)
    have hx_hi : ξ₀ < x (z₀ + e) τ₀ := hz₀_eq ▸ hx_mono hτ_d hc he.2.2 (by linarith)
    let γ := min (ξ₀ - x (z₀ - e) τ₀) (x (z₀ + e) τ₀ - ξ₀) / 2
    have hγ_pos : 0 < γ := half_pos (lt_min (sub_pos.mpr hx_lo) (sub_pos.mpr hx_hi))
    have h2γ : 2 * γ ≤ ξ₀ - x (z₀ - e) τ₀ ∧ 2 * γ ≤ x (z₀ + e) τ₀ - ξ₀ := by
      dsimp [γ]; rw [mul_div_cancel₀ _ two_ne_zero]; exact ⟨min_le_left _ _, min_le_right _ _⟩
    obtain ⟨ra, hra_pos, hra⟩ := hcd he.2.1 hτ_d hγ_pos
    obtain ⟨rb, hrb_pos, hrb⟩ := hcd he.2.2 hτ_d hγ_pos
    obtain ⟨rW, hrW_pos, hrW⟩ := Metric.isOpen_iff.mp hW_open (ξ₀, τ₀) hq
    refine ⟨min rW (min γ (min ra rb)),
      lt_min hrW_pos (lt_min hγ_pos (lt_min hra_pos hrb_pos)), fun ⟨ξ, τ⟩ hdist ↦ ?_⟩
    obtain ⟨_, _, _, hτ'_d, hz'_ioo, _, hz'_eq⟩ := hW_mem (hrW (hdist.trans_le (min_le_left _ _)))
    dsimp only at hτ'_d hz'_ioo hz'_eq
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff] at hdist
    have hdξ := abs_lt.mp (hdist.1.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have hdτ := hdist.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hda := (abs_lt.mp (hra (hdτ.trans_le (min_le_left _ _)))).2
    have hdb := (abs_lt.mp (hrb (hdτ.trans_le (min_le_right _ _)))).1
    have h_gt : z₀ - e < z ξ τ := lt_of_not_ge fun hle ↦
      absurd (by rw [hz'_eq]; linarith [h2γ.1] : x (z₀ - e) τ < x (z ξ τ) τ)
        (not_lt.mpr ((hx_mono hτ'_d).monotoneOn ⟨hz'_ioo.1.le, hz'_ioo.2.le⟩ he.2.1 hle))
    have h_lt : z ξ τ < z₀ + e := lt_of_not_ge fun hle ↦
      absurd (by rw [hz'_eq]; linarith [h2γ.2] : x (z ξ τ) τ < x (z₀ + e) τ)
        (not_lt.mpr ((hx_mono hτ'_d).monotoneOn he.2.2 ⟨hz'_ioo.1.le, hz'_ioo.2.le⟩ hle))
    dsimp [z₀] at h_gt h_lt; simp only [Function.uncurry_apply_pair, Real.dist_eq, abs_lt]
    exact ⟨by linarith [he.1], by linarith [he.1]⟩
  have hz_deriv : ∀ q ∈ W, let z₀ := z q.1 q.2
      HasStrictFDerivAt (Function.uncurry z) ((1 / partialSpace x z₀ q.2) •
        ContinuousLinearMap.fst ℝ ℝ ℝ + (-partialTime x z₀ q.2 / partialSpace x z₀ q.2) •
        ContinuousLinearMap.snd ℝ ℝ ℝ) q ∧ HasDerivAt (fun ξ ↦ z ξ q.2)
        (1 / partialSpace x z₀ q.2) q.1 ∧ HasDerivAt (fun τ ↦ z q.1 τ)
        (-partialTime x z₀ q.2 / partialSpace x z₀ q.2) q.2 := by
    intro ⟨ξ₀, τ₀⟩ hq; obtain ⟨_, _, _, _, _, hU₁_q, hz₀_eq⟩ := hW_mem hq
    dsimp only at hU₁_q hz₀_eq; let z₀ := z ξ₀ τ₀; have hx2 := (hU_props _ hU₁_q.1.1).2.2
    have hf := (hx2.differentiableAt (by simp)).hasFDerivAt
    have hs := hx2.hasStrictFDerivAt hf (by simp)
    have hLz : fderiv ℝ (Function.uncurry x) (z₀, τ₀) (1, 0) = partialSpace x z₀ τ₀ :=
      partialSpace_apply x z₀ τ₀ ▸ (hf.comp_hasDerivAt z₀
        ((hasDerivAt_id z₀).prodMk (hasDerivAt_const z₀ τ₀))).deriv.symm
    have hLt : fderiv ℝ (Function.uncurry x) (z₀, τ₀) (0, 1) = partialTime x z₀ τ₀ :=
      partialTime_apply x z₀ τ₀ ▸ (hf.comp_hasDerivAt τ₀
        ((hasDerivAt_const τ₀ z₀).prodMk (hasDerivAt_id τ₀))).deriv.symm
    have hinv_n : ∀ᶠ p in 𝓝 (x z₀ τ₀, τ₀), x (z p.1 p.2) p.2 = p.1 :=
      hz₀_eq ▸ Filter.Eventually.mono (hW_open.mem_nhds hq) fun p hp ↦ (hW_mem hp).2.2.2.2.2.2
    have hc₀ : ContinuousAt (Function.uncurry z) (x z₀ τ₀, τ₀) := hz₀_eq.symm ▸ hz_cont _ hq
    have hz₀' : z (x z₀ τ₀) τ₀ = z₀ := by rw [hz₀_eq]
    have hres := And.intro (hasStrictFDerivAt_triangular_inv hs hLz hLt hU₁_q.2.ne' hz₀' hc₀
      hinv_n) (And.intro (hasDerivAt_triangular_inv_space hs hLz hLt hU₁_q.2.ne' hz₀' hc₀
        hinv_n) (hasDerivAt_triangular_inv_time hs hLz hLt hU₁_q.2.ne' hz₀' hc₀ hinv_n))
    dsimp [x] at hz₀_eq; rwa [hz₀_eq] at hres
  have hΨ_eq {q : ℝ × ℝ} (hq : q ∈ W) : Ψ q.1 q.2 = (partialSpace x (z q.1 q.2) q.2)⁻¹ :=
    let hp := hU_props _ (hW_mem hq).2.2.2.2.2.1.1.1
    parametricPsiFromW_eq_inv_partialSpace_coleHopf hσ.ne' hp.2.1
      (diff_x_cd (n := 2) hp.1) (diff_x_cd (n := 1) (cd_x (n := 2) hp.1))
  have hΨx_eq {q : ℝ × ℝ} (hq : q ∈ W) : partialSpace Ψ q.1 q.2 =
      -partialSpace2 x (z q.1 q.2) q.2 / (partialSpace x (z q.1 q.2) q.2) ^ 3 := by
    have hU₁_q := (hW_mem hq).2.2.2.2.2.1
    rw [partialSpace_apply, ((((hasDerivAt_partialSpace2 (diff_x_cd (n := 0) (cd_x (n := 1)
      (hU_props _ hU₁_q.1.1).2.2))).inv hU₁_q.2.ne').comp q.1 (hz_deriv q
      hq).2.1).congr_of_eventuallyEq ((((continuousAt_id' q.1).prodMk
      continuousAt_const).tendsto.eventually (hW_open.mem_nhds hq)).mono fun ξ hξ ↦
      hΨ_eq hξ)).deriv]; ring
  have hΨt_eq {q : ℝ × ℝ} (hq : q ∈ W) : partialTime Ψ q.1 q.2 = -(fderiv ℝ (Function.uncurry
      (partialSpace x)) (z q.1 q.2, q.2) (-partialTime x (z q.1 q.2) q.2 /
      partialSpace x (z q.1 q.2) q.2, 1)) / (partialSpace x (z q.1 q.2) q.2) ^ 2 := by
    have hU₁_q := (hW_mem hq).2.2.2.2.2.1
    have hd : HasDerivAt (fun τ ↦ partialSpace x (z q.1 τ) τ) _ q.2 := ((cd_x (n := 1)
      (hU_props _ hU₁_q.1.1).2.2).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      (f := fun τ ↦ (z q.1 τ, τ)) q.2 ((hz_deriv q hq).2.2.prodMk (hasDerivAt_id q.2))
    rw [partialTime_apply, ((hd.inv hU₁_q.2.ne').congr_of_eventuallyEq
      (((continuousAt_const.prodMk (continuousAt_id' q.2)).tendsto.eventually
        (hW_open.mem_nhds hq)).mono fun τ hτ ↦ hΨ_eq hτ)).deriv]
  refine ⟨W, hW_open, hW_sub, fun q hq ↦ ?_⟩
  obtain ⟨_, hsτ_pos, hsτ_b, hτ_d, hz_ioo, hU₁_q, hz_eq⟩ := hW_mem hq
  have hxz_q := hU₁_q.2; have hx_c2q := (hU_props _ hU₁_q.1.1).2.2
  have hxz1 := cd_x (n := 1) hx_c2q; have hz_c := hz_cont q hq
  have hxz_c := cont_pair hxz1.continuousAt hz_c
  refine ⟨(((hxz1.differentiableAt (by simp)).inv hxz_q.ne').comp (f := fun p : ℝ × ℝ ↦
      (z p.1 p.2, p.2)) q ((hz_deriv q hq).1.hasFDerivAt.differentiableAt.prodMk
      (differentiableAt_snd (𝕜 := ℝ)))).congr_of_eventuallyEq (Filter.Eventually.mono
      (hW_open.mem_nhds hq) fun p hp ↦ hΨ_eq hp), hΨx_eq hq, ((cont_pair (cd_xx (n := 0)
      hx_c2q).continuousAt hz_c).neg.div (hxz_c.pow 3) (pow_ne_zero 3
      hxz_q.ne')).congr_of_eventuallyEq (Filter.Eventually.mono (hW_open.mem_nhds hq) fun p hp ↦
      hΨx_eq hp), (((((hxz1.fderiv_right (m := 0) (by norm_num)).continuousAt.comp (f := fun p :
      ℝ × ℝ ↦ (Function.uncurry z p, p.2)) (hz_c.prodMk continuousAt_snd)).clm_apply (((cont_pair
      (cd_t (n := 1) hx_c2q).continuousAt hz_c).neg.div hxz_c hxz_q.ne').prodMk
      continuousAt_const)).neg).div (hxz_c.pow 2) (pow_ne_zero 2
      hxz_q.ne')).congr_of_eventuallyEq (Filter.Eventually.mono (hW_open.mem_nhds hq) fun p hp ↦
      hΨt_eq hp), (hz_deriv q hq).2.1.differentiableAt, fun hlt0 hlt1 hq2 ↦
      mem_movingDomain_iff.mpr ⟨hq2, lt_of_not_ge fun hle ↦ absurd hlt0 (not_lt.mpr (hz_eq ▸
      (hx_mono hτ_d).monotoneOn ⟨hz_ioo.1.le, hz_ioo.2.le⟩ ⟨hab₀.1.le, (hsτ_pos.trans
      hsτ_b).le⟩ hle)), lt_of_not_ge fun hle ↦ absurd hlt1 (not_lt.mpr (hz_eq ▸ (hx_mono
      hτ_d).monotoneOn ⟨(hab₀.1.trans hsτ_pos).le, hsτ_b.le⟩ ⟨hz_ioo.1.le, hz_ioo.2.le⟩
      hle))⟩, hΨ_eq hq⟩

private theorem p1_to_p4_chain {σ m : ℝ} {L v w_m : ℝ → ℝ} {w : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hσ : 0 < σ) (hm : 0 < m) (hAdm : IsAdmissibleStefanCoeffs L v w_m) (hwm0 : 0 < w_m 0)
    (hwm_cont0 : ContinuousWithinAt w_m (Ici 0) 0) (hP1 : IsProblemP1Solution L v w_m w s)
    (hs_cont0 : ContinuousWithinAt s (Ici 0) 0) (hw_cont_bt : ∀ T > 0,
      ContinuousOn (Function.uncurry w) (boundedMovingDomain s T ∪ parabolicBoundary s T))
    (hw_c3 : ∀ p ∈ closedMovingSlice s, ContDiffAt ℝ 3 (Function.uncurry w) p)
    (hd_wzzz : ∀ p ∈ movingDomain s, DifferentiableAt ℝ (fun ξ ↦ partialSpace3 w ξ p.2) p.1)
    (hxz_pos : ∀ p ∈ closedMovingSlice s, 0 < partialSpace (coleHopfTransform σ w) p.1 p.2)
    (hX0_dom : ∀ t, 0 < t → 0 < 1 + m * coleHopfTransform σ w 0 t)
    (hx00 : coleHopfTransform σ w 0 0 = 0)
    (hx_cont0 : ContinuousWithinAt (fun τ ↦ coleHopfTransform σ w 0 τ) (Ici 0) 0)
    (hx_s_cont0 : ContinuousWithinAt (fun τ ↦ coleHopfTransform σ w (s τ) τ) (Ici 0) 0)
    (hx_bound0 : ∃ δ C, 0 < δ ∧
      (∀ ξ τ, 0 < τ → τ < δ → ξ ∈ uIcc 0 (s τ) → ‖coleHopfTransform σ w ξ τ‖ ≤ C) ∧
      ∀ τ, 0 < τ → τ < δ → ‖partialSpace (coleHopfTransform σ w) 0 τ‖ ≤ C ∧
        ‖partialTime (coleHopfTransform σ w) 0 τ‖ ≤ C ∧ ‖partialSpace (coleHopfTransform σ w)
          (s τ) τ‖ ≤ C ∧ ‖partialTime (coleHopfTransform σ w) (s τ) τ‖ ≤ C ∧ ‖deriv s τ‖ ≤ C) :
    let x := coleHopfTransform σ w; let Ψ := hodographPsiFromW σ w s
    IsProblemP2Solution σ L v w_m x s ∧ IsProblemP3Solution σ L v w_m Ψ
      (reciprocalBoundaryX0 x) (reciprocalBoundaryX1 x s) ∧ IsProblemP4Solution σ m L v w_m
      (expSourceTransformTheta m Ψ) (parametricY0FromW σ m w) (parametricY1FromW σ m w s) ∧
      ∀ z t, 0 < t → 0 ≤ z → z ≤ s t → expSourceTransformTheta m Ψ
        (parametricYFromW σ m w z t) t = parametricThetaFromW σ m w z t := by
  intro x Ψ; rcases isProblemP1Solution_iff.mp hP1 with ⟨hs_pos, hs_diff, _, _, _, _, _, _⟩
  have h_sl {z t : ℝ} (ht : 0 < t) (h0 : 0 ≤ z) (h1 : z ≤ s t) : (z, t) ∈ closedMovingSlice s :=
    mem_closedMovingSlice_iff.mpr ⟨ht, h0, h1⟩
  have hspt (t : ℝ) (ht : 0 < t) := h_sl ht (hs_pos t ht).le le_rfl
  have hm_slice {p : ℝ × ℝ} (hp : p ∈ movingDomain s) : p ∈ closedMovingSlice s :=
    let h := mem_movingDomain_iff.mp hp; h_sl h.1 h.2.1.le h.2.2.le
  have hw_pos : ∀ p ∈ closedMovingSlice s, 0 < w p.1 p.2 := fun ⟨z, t⟩ hp ↦ by
    rcases mem_closedMovingSlice_iff.mp hp with ⟨ht, hz0, hzs⟩
    exact lemma_2_1_signos_pos_of_nonneg hAdm hP1 (fun τ hτ ↦ hτ.1.eq_or_lt.elim (fun h ↦ h ▸
      hs_cont0.mono Ico_subset_Ici_self) fun h ↦ (hs_diff τ h).continuousAt.continuousWithinAt)
      (hw_cont_bt (t + 1) (by linarith)) (hz0.eq_or_lt.elim (fun h ↦ Or.inr
        (mem_parabolicBoundary_iff.mpr ⟨ht.le, by linarith, Or.inl h.symm⟩)) fun h0 ↦
        hzs.eq_or_lt.elim (fun h ↦ Or.inr (mem_parabolicBoundary_iff.mpr ⟨ht.le, by linarith,
          Or.inr h⟩)) fun h1 ↦ Or.inl (mem_boundedMovingDomain_iff.mpr
          ⟨ht, by linarith, h0, h1⟩)) ht
  have hp2 := theorem_2_2_theo_1_2 hσ hAdm hP1 hs_cont0 hw_cont_bt
    (fun p hp ↦ (hw_c3 p (hm_slice hp)).of_le (by norm_num))
    (fun p hp ↦ diff_x_cd (cd_xx (n := 1) (hw_c3 p (hm_slice hp))))
    (fun p hp ↦ (cd_xxx (n := 0) (hw_c3 p (hm_slice hp))).continuousAt.continuousWithinAt)
    (fun p hp ↦ (cd_x (n := 2) (hw_c3 p hp)).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hw_c3 (s t, t) (hspt t ht)).differentiableAt (by simp))
    (fun t ht ↦ diff_x_cd (cd_x (n := 2) (hw_c3 (s t, t) (hspt t ht))))
    (fun t ht ↦ (cd_xx (n := 1) (hw_c3 (s t, t) (hspt t ht))).continuousAt.continuousWithinAt)
    (fun t ht ↦ (cd_t (n := 2) (hw_c3 (s t, t) (hspt t ht))).continuousAt.continuousWithinAt)
  obtain ⟨U, hU_open, hU_sub, hU_props⟩ := ch_open_c2 hw_c3 hw_pos
  have hbox (t₀ : ℝ) (ht₀ : 0 < t₀) :=
    box_props hσ ht₀ hs_pos (hs_diff t₀ ht₀).continuousAt hU_open hU_sub hU_props hxz_pos
  have hxc {t : ℝ} (ht : 0 < t) : ContinuousOn (fun ξ ↦ x ξ t) (Icc 0 (s t)) := fun ξ hξ ↦
    (cont_x (hU_props (ξ, t) (hU_sub (h_sl ht hξ.1 hξ.2))).2.2.continuousAt).continuousWithinAt
  have hxz_mono (z t : ℝ) (ht : 0 < t) (hz0 : 0 ≤ z) (hzs : z ≤ s t) :
      x 0 t ≤ x z t ∧ x z t ≤ x (s t) t :=
    let hm := strictMonoOn_of_deriv_pos (convex_Icc 0 (s t)) (hxc ht) fun ξ hξ ↦
      partialSpace_apply .. ▸ hxz_pos (ξ, t) (h_sl ht (interior_subset hξ).1 (interior_subset hξ).2)
    ⟨hm.monotoneOn ⟨le_rfl, (hs_pos t ht).le⟩ ⟨hz0, hzs⟩ hz0,
      hm.monotoneOn ⟨hz0, hzs⟩ ⟨(hs_pos t ht).le, le_rfl⟩ hzs⟩
  have h_z_id (z t : ℝ) (ht : 0 < t) (hz0 : 0 ≤ z) (hzs : z ≤ s t) :
      hodographZFromW σ w s (x z t) t = z := z_coleHopf_eq le_rfl (hs_pos t ht).le le_rfl
    ⟨hz0, hzs⟩ (hxc ht) fun ξ hξ ↦ ⟨diff_x_cd (n := 1)
      (hU_props (ξ, t) (hU_sub (h_sl ht hξ.1 hξ.2))).2.2, hxz_pos (ξ, t) (h_sl ht hξ.1 hξ.2)⟩
  have h_slice_eq (z t : ℝ) (ht : 0 < t) (hz0 : 0 ≤ z) (hzs : z ≤ s t) : Ψ (x z t) t =
      (partialSpace x z t)⁻¹ ∧ partialSpace Ψ (x z t) t =
        -partialSpace2 x z t / (partialSpace x z t) ^ 3 := by
    obtain ⟨W, _, hW_sub, hW_props⟩ := hbox t ht
    have hq := hW_props (x z t, t) (hW_sub ⟨hxz_mono z t ht hz0 hzs, rfl⟩)
    rw [h_z_id z t ht hz0 hzs] at hq; exact ⟨hq.2.2.2.2.2.2, hq.2.1⟩
  have hback : IsReciprocalBacklundOn σ x s Ψ := isReciprocalBacklundOn_iff.mpr
    ⟨fun z t ht hz0 hzs ↦ (h_slice_eq z t ht hz0 hzs).1 ▸
        (inv_pos.mpr (hxz_pos _ (h_sl ht hz0 hzs))).ne',
     fun z t ht hz0 hzs ↦ by rw [(h_slice_eq z t ht hz0 hzs).1, one_div, inv_inv],
     fun z t ht hz0 hzs ↦ by
      obtain ⟨hΨ0, hΨx0⟩ := h_slice_eq z t ht hz0 hzs
      have hx2 := (hU_props (z, t) (hU_sub (h_sl ht hz0 hzs))).2.2
      have h_ne : (𝓝[Ioo 0 (s t)] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
        (closure_Ioo (hs_pos t ht).ne ▸ (⟨hz0, hzs⟩ : z ∈ Icc 0 (s t)))
      have hl : Tendsto (fun ζ ↦ partialTime x ζ t) (𝓝[Ioo 0 (s t)] z) (𝓝 (partialTime x z t)) :=
        (cont_x (cd_t (n := 1) hx2).continuousAt).continuousWithinAt
      have hr : Tendsto (fun ζ ↦ partialSpace2 x ζ t - σ * x ζ t * partialSpace x ζ t)
          (𝓝[Ioo 0 (s t)] z) (𝓝 (partialSpace2 x z t - σ * x z t * partialSpace x z t)) :=
        ((cont_x (cd_xx (n := 0) hx2).continuousAt).sub ((continuousAt_const.mul (cont_x
          hx2.continuousAt)).mul (cont_x (cd_x (n := 1) hx2).continuousAt))).continuousWithinAt
      have hne : partialSpace x z t ≠ 0 := (hxz_pos (z, t) (h_sl ht hz0 hzs)).ne'
      rw [tendsto_nhds_unique hl (hr.congr' (eventually_nhdsWithin_of_forall fun ζ hζ ↦
        ((isProblemP2Solution_iff.mp hp2).2.2.2.1 ζ t ht hζ.1 hζ.2).symm)), hΨ0, hΨx0]
      simp only [inv_eq_one_div]; field_simp [hne]⟩
  have hD {p : ℝ × ℝ} (hp : p ∈ reciprocalDomain (reciprocalBoundaryX0 x)
      (reciprocalBoundaryX1 x s)) : DifferentiableAt ℝ (Function.uncurry Ψ) p ∧
      ContinuousAt (Function.uncurry (partialSpace Ψ)) p ∧
      ContinuousAt (Function.uncurry (partialTime Ψ)) p := by
    obtain ⟨hτ, h0, h1⟩ := mem_reciprocalDomain_iff.mp hp; obtain ⟨_, _, hWs, hWp⟩ := hbox p.2 hτ
    have hq := hWp p (hWs ⟨⟨(reciprocalBoundaryX0_apply .. ▸ h0).le,
      (reciprocalBoundaryX1_apply .. ▸ h1).le⟩, rfl⟩); exact ⟨hq.1, hq.2.2.1, hq.2.2.2.1⟩
  have hp3 := theorem_2_6_theo_2_3 σ L v w_m x s Ψ hσ.ne' hAdm hwm0 hwm_cont0 hp2 hs_cont0 hx00
    hback (fun z t ht hz0 hzs ↦ (h_slice_eq z t ht hz0 hzs).1 ▸
      inv_pos.mpr (hxz_pos _ (h_sl ht hz0 hzs)))
    (fun p hp ↦ (hU_props p (hU_sub (hm_slice hp))).2.2)
    (fun p hp ↦ (hU_props p (hU_sub hp)).2.2.continuousAt.continuousWithinAt)
    (fun p hp ↦ (cd_x (n := 1) (hU_props p (hU_sub hp)).2.2).continuousAt.continuousWithinAt)
    (fun t ht ↦ ⟨U, hU_open, fun p ⟨h1, h2⟩ ↦ hU_sub (h_sl (h2 ▸ ht) h1.1 (h2 ▸ h1.2)),
      fun q hq ↦ (hU_props q hq).2.2.continuousAt.continuousWithinAt,
      fun q hq ↦ (cd_t (n := 1) (hU_props q hq).2.2).continuousAt.continuousWithinAt,
      fun q hq ↦ ((hU_props q hq).2.2.differentiableAt (by simp)).comp (f := fun τ ↦ (q.1, τ))
        q.2 ((differentiableAt_const q.1).prodMk differentiableAt_id)⟩)
    (fun t ht ↦ (hU_props (s t, t) (hU_sub (hspt t ht))).2.2.differentiableAt (by simp))
    hx_cont0 hx_s_cont0 hx_bound0 (fun _ hp ↦ (hD hp).1) (fun _ hp ↦
      (hD hp).2.1.continuousWithinAt) (fun _ hp ↦ (hD hp).2.2.continuousWithinAt)
    (fun ⟨ξ, τ⟩ hp ↦ by
      obtain ⟨hτ, h0, h1⟩ := mem_reciprocalDomain_iff.mp hp
      rw [reciprocalBoundaryX0_apply] at h0; rw [reciprocalBoundaryX1_apply] at h1
      obtain ⟨_, hWo, hWs, hWp⟩ := hbox τ hτ; have hm_W : (ξ, τ) ∈ _ := hWs ⟨⟨h0.le, h1.le⟩, rfl⟩
      have hq := hWp (ξ, τ) hm_W; have hmov := hq.2.2.2.2.2.1 h0 h1 hτ
      have hwq := hU_props _ (hU_sub (hm_slice hmov))
      exact ((((diff_xx_ch (σ := σ) hwq.1 hwq.2.1 (hd_wzzz _ hmov)).comp ξ
          hq.2.2.2.2.1).neg).div (((diff_x_cd (cd_x (n := 1) hwq.2.2)).comp ξ hq.2.2.2.2.1).pow 3)
        (pow_ne_zero 3 (hxz_pos _ (hm_slice hmov)).ne')).congr_of_eventuallyEq
        ((((continuousAt_id' ξ).prodMk continuousAt_const).tendsto.eventually
          (hWo.mem_nhds hm_W)).mono fun ξ' hξ' ↦ (hWp (ξ', τ) hξ').2.1))
    (fun t ht ↦ by
      obtain ⟨_, _, hWs, hWp⟩ := hbox t ht
      have hx_le := (hxz_mono 0 t ht le_rfl (hs_pos t ht).le).2
      rw [reciprocalBoundaryX0_apply, reciprocalBoundaryX1_apply]
      exact ⟨diff_x (hWp (x 0 t, t) (hWs ⟨⟨le_rfl, hx_le⟩, rfl⟩)).1,
        diff_x (hWp (x (s t) t, t) (hWs ⟨⟨hx_le, le_rfl⟩, rfl⟩)).1⟩)
  have hp4 := theorem_2_9_theo_3_4 hm hp3 fun t ht ↦ reciprocalBoundaryX0_apply .. ▸ hX0_dom t ht
  rw [show expSourceBoundaryY m (reciprocalBoundaryX0 x) = parametricY0FromW σ m w from
      funext fun t ↦ (parametricY0FromW_eq_expSourceBoundaryY σ m w t).symm,
    show expSourceBoundaryY m (reciprocalBoundaryX1 x s) = parametricY1FromW σ m w s from
      funext fun t ↦ (parametricY1FromW_eq_expSourceBoundaryY σ m w s t).symm] at hp4
  refine ⟨hp2, hp3, hp4, fun z t ht hz0 hzs ↦ (parametricThetaFromW_eq_expSourceTransformTheta
    hσ.ne' hm.ne' (hw_pos (z, t) (h_sl ht hz0 hzs)).ne'
    (by have h0 := hX0_dom t ht; have hle := (hxz_mono z t ht hz0 hzs).1; nlinarith)
    (by dsimp [Ψ]; rw [hodographPsiFromW_apply, h_z_id z t ht hz0 hzs])).symm⟩

/-- **Theorem 2.11** (`\label{sol}`, `main.tex:547-569`): maps a classical solution `w` of `(P_1)`
to `(θ, parametricY0FromW σ m w, parametricY1FromW σ m w s)` solving `(P_4)`
with `(16)`–`(18)`. -/
theorem theorem_2_11_parametric_sol {σ m : ℝ} {L v w_m : ℝ → ℝ}
    {w : ℝ → ℝ → ℝ} {s : ℝ → ℝ} (hσ : 0 < σ) (hm : 0 < m)
    (hAdm : IsAdmissibleStefanCoeffs L v w_m) (hwm0 : 0 < w_m 0)
    (hwm_cont0 : ContinuousWithinAt w_m (Ici 0) 0) (hP1 : IsProblemP1Solution L v w_m w s)
    (hs_cont0 : ContinuousWithinAt s (Ici 0) 0) (hw_cont_bt : ∀ T > 0,
      ContinuousOn (Function.uncurry w) (boundedMovingDomain s T ∪ parabolicBoundary s T))
    (hw_c3 : ∀ p ∈ closedMovingSlice s, ContDiffAt ℝ 3 (Function.uncurry w) p)
    (hd_wzzz : ∀ p ∈ movingDomain s, DifferentiableAt ℝ (fun ξ ↦ partialSpace3 w ξ p.2) p.1)
    (hxz_pos : ∀ p ∈ closedMovingSlice s, 0 < partialSpace (coleHopfTransform σ w) p.1 p.2)
    (hX0_dom : ∀ t, 0 < t → 0 < 1 + m * coleHopfTransform σ w 0 t)
    (hx00 : coleHopfTransform σ w 0 0 = 0)
    (hx_cont0 : ContinuousWithinAt (fun τ ↦ coleHopfTransform σ w 0 τ) (Ici 0) 0)
    (hx_s_cont0 : ContinuousWithinAt (fun τ ↦ coleHopfTransform σ w (s τ) τ) (Ici 0) 0)
    (hx_bound0 : ∃ δ C, 0 < δ ∧
      (∀ ξ τ, 0 < τ → τ < δ → ξ ∈ uIcc 0 (s τ) → ‖coleHopfTransform σ w ξ τ‖ ≤ C) ∧
      ∀ τ, 0 < τ → τ < δ → ‖partialSpace (coleHopfTransform σ w) 0 τ‖ ≤ C ∧
        ‖partialTime (coleHopfTransform σ w) 0 τ‖ ≤ C ∧ ‖partialSpace (coleHopfTransform σ w)
          (s τ) τ‖ ≤ C ∧ ‖partialTime (coleHopfTransform σ w) (s τ) τ‖ ≤ C ∧ ‖deriv s τ‖ ≤ C) :
    let x := coleHopfTransform σ w; let Ψ := hodographPsiFromW σ w s
    let θ := expSourceTransformTheta m Ψ
    IsProblemP4Solution σ m L v w_m θ (parametricY0FromW σ m w) (parametricY1FromW σ m w s) ∧
    (∀ z t, 0 < t → 0 ≤ z → z ≤ s t →
      θ (parametricYFromW σ m w z t) t = parametricThetaFromW σ m w z t) ∧
    (∀ z t, parametricYFromW σ m w z t = expSourceCoordY m (x z t)) ∧
    (∀ t, parametricY0FromW σ m w t = expSourceBoundaryY m (reciprocalBoundaryX0 x) t) ∧
    (∀ t, parametricY1FromW σ m w s t = expSourceBoundaryY m (reciprocalBoundaryX1 x s) t) :=
  let ⟨_, _, hp4, h16⟩ := p1_to_p4_chain hσ hm hAdm hwm0 hwm_cont0 hP1 hs_cont0 hw_cont_bt hw_c3
    hd_wzzz hxz_pos hX0_dom hx00 hx_cont0 hx_s_cont0 hx_bound0
  ⟨hp4, h16, parametricYFromW_eq_expSourceCoordY_coleHopf σ m w,
    parametricY0FromW_eq_expSourceBoundaryY σ m w,
    parametricY1FromW_eq_expSourceBoundaryY σ m w s⟩

/-! ### 5. Simultaneous `(P_1)`–`(P_4)` Heat-Kernel Witness (`main.tex:547-569`) -/

/-- Unconditional non-vacuity witness across `(P_1)`–`(P_4)` via the shifted heat-kernel solution
`w(z, t) = (t + 1)^(-1/2) * exp(-z^2 / (4*(t+1)))` with `s(t) = t` (`σ > 0`, `m > 0`). -/
theorem exists_problemP1_to_problemP4_solution {σ m : ℝ} (hσ : 0 < σ) (hm : 0 < m) :
    ∃ (L v w_m : ℝ → ℝ) (w : ℝ → ℝ → ℝ) (s : ℝ → ℝ)
        (x Ψ : ℝ → ℝ → ℝ) (X₀ X₁ : ℝ → ℝ) (θ : ℝ → ℝ → ℝ) (Y₀ Y₁ : ℝ → ℝ),
      IsAdmissibleStefanCoeffs L v w_m ∧ 0 < w_m 0 ∧
      (∀ t, 0 < t → 0 < s t) ∧ (∀ t, 0 < t → X₀ t < X₁ t) ∧ (∀ t, 0 < t → Y₀ t < Y₁ t) ∧
      IsProblemP1Solution L v w_m w s ∧ IsProblemP2Solution σ L v w_m x s ∧
      IsProblemP3Solution σ L v w_m Ψ X₀ X₁ ∧ IsProblemP4Solution σ m L v w_m θ Y₀ Y₁ ∧
      (∀ z t, 0 < t → 0 ≤ z → z ≤ s t →
        θ (parametricYFromW σ m w z t) t = parametricThetaFromW σ m w z t) ∧
      (∀ z t, parametricYFromW σ m w z t = expSourceCoordY m (x z t)) ∧
      (∀ t, Y₀ t = expSourceBoundaryY m X₀ t) ∧ (∀ t, Y₁ t = expSourceBoundaryY m X₁ t) := by
  let w : ℝ → ℝ → ℝ := fun z t ↦ (t + 1) ^ (-(1 / 2 : ℝ)) * Real.exp (-z ^ 2 / (4 * (t + 1)))
  let s : ℝ → ℝ := fun t ↦ t
  obtain ⟨hAdm, hwm0, hP1⟩ := isProblemP1Solution_heatKernel_model
  have hw_c4 (p : ℝ × ℝ) (hp : -1 < p.2) : ContDiffAt ℝ 4 (Function.uncurry w) p :=
    ((contDiffAt_snd.add contDiffAt_const).rpow contDiffAt_const (by linarith)).mul
      ((((contDiffAt_fst.pow 2).neg).div (contDiffAt_const.mul
        (contDiffAt_snd.add contDiffAt_const)) (by linarith)).exp)
  have hx_eq (z t : ℝ) (ht : -1 < t) : coleHopfTransform σ w z t = z / (σ * (t + 1)) := by
    have hw_ne : w z t ≠ 0 :=
      mul_ne_zero (rpow_pos_of_pos (by linarith) _).ne' (Real.exp_pos _).ne'
    have hdx : HasDerivAt (fun ξ ↦ w ξ t) (-z / (2 * (t + 1)) * w z t) z := by
      convert ((((hasDerivAt_pow 2 z).neg).div_const (4 * (t + 1))).exp.const_mul
        ((t + 1) ^ (-(1 / 2 : ℝ)))) using 1; dsimp [w]; field_simp; ring
    rw [coleHopfTransform_apply, partialSpace_apply, hdx.deriv]
    field_simp [hσ.ne', hw_ne, show t + 1 ≠ 0 by linarith]
  have hxz_eq (z t : ℝ) (ht : -1 < t) :
      partialSpace (coleHopfTransform σ w) z t = 1 / (σ * (t + 1)) := by
    rw [partialSpace_apply, show (fun ξ ↦ coleHopfTransform σ w ξ t) = fun ξ ↦ ξ / (σ * (t + 1))
      from funext fun ξ ↦ hx_eq ξ t ht]; exact ((hasDerivAt_id z).div_const (σ * (t + 1))).deriv
  have hxt_eq (z t : ℝ) (ht : -1 < t) :
      partialTime (coleHopfTransform σ w) z t = -z / (σ * (t + 1) ^ 2) := by
    have hd := (((hasDerivAt_id' t).add_const 1).inv (by linarith : t + 1 ≠ 0)).const_mul (z / σ)
    rw [partialTime_apply, (hd.congr_of_eventuallyEq (Filter.Eventually.mono ((isOpen_Ioi :
      IsOpen (Ioi (-1 : ℝ))).mem_nhds ht) fun τ hτ ↦ by
      rw [hx_eq z τ hτ]; dsimp; field_simp [hσ.ne', show τ + 1 ≠ 0 by linarith])).deriv]
    field_simp [hσ.ne', show t + 1 ≠ 0 by linarith]
  have h_ioi : Ioi (-1 : ℝ) ∈ 𝓝 (0 : ℝ) := isOpen_Ioi.mem_nhds (by norm_num)
  have hle {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hab : a ≤ b) : ‖a / (σ * b)‖ ≤ max (1 / σ) 1 := by
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg ha, abs_of_pos (mul_pos hσ hb)]
    exact le_trans (by rw [div_le_div_iff₀ (mul_pos hσ hb) hσ]; nlinarith) (le_max_left _ _)
  have hxz_b {z' τ : ℝ} (hτ : 0 < τ) :
      ‖partialSpace (coleHopfTransform σ w) z' τ‖ ≤ max (1 / σ) 1 := by
    rw [hxz_eq z' τ (by linarith)]; exact hle zero_le_one (by linarith) (by linarith)
  obtain ⟨hp2, hp3, hp4, h16⟩ := p1_to_p4_chain hσ hm hAdm hwm0
    (((hw_c4 (0, 0) (by norm_num)).continuousAt.comp (f := fun t : ℝ ↦ (t, t))
      (continuousAt_id.prodMk continuousAt_id)).continuousWithinAt)
    hP1 continuousAt_id.continuousWithinAt (fun T _ p hp ↦ (hw_c4 p (by
      rcases hp with h | h
      · linarith [(mem_boundedMovingDomain_iff.mp h).1]
      · linarith [(mem_parabolicBoundary_iff.mp h).1])).continuousAt.continuousWithinAt)
    (fun p hp ↦ (hw_c4 p (by linarith [(mem_closedMovingSlice_iff.mp hp).1])).of_le (by norm_num))
    (fun p hp ↦ diff_x_cd (cd_xxx (n := 1) (hw_c4 p (by
      linarith [(mem_movingDomain_iff.mp hp).1])))) (fun p hp ↦ by
      have hp1 := (mem_closedMovingSlice_iff.mp hp).1; rw [hxz_eq p.1 p.2 (by linarith)]
      positivity)
    (fun t ht ↦ by rw [hx_eq 0 t (by linarith)]; norm_num) (by rw [hx_eq 0 0 (by norm_num)]; simp)
    (((continuousAt_const (y := (0 : ℝ))).congr (Filter.Eventually.mono h_ioi fun τ hτ ↦ by
      dsimp; rw [hx_eq 0 τ hτ, zero_div])).continuousWithinAt)
    (((continuousAt_id.div (continuousAt_const.mul (continuousAt_id.add continuousAt_const))
      (show σ * ((0 : ℝ) + 1) ≠ 0 by positivity)).congr (Filter.Eventually.mono h_ioi fun τ hτ ↦
        (hx_eq τ τ hτ).symm)).continuousWithinAt)
    ⟨1, max (1 / σ) 1, zero_lt_one, fun ξ τ hτ _ hξ ↦ by
      rw [uIcc_of_le hτ.le] at hξ; rw [hx_eq ξ τ (by linarith)]
      exact hle hξ.1 (by linarith) (by linarith [hξ.2]),
    fun τ hτ _ ↦ ⟨hxz_b hτ, by rw [hxt_eq 0 τ (by linarith)]; norm_num, hxz_b hτ, by
      rw [hxt_eq τ τ (by linarith), neg_div, norm_neg]
      exact hle hτ.le (by positivity) (by nlinarith [sq_nonneg τ]),
      by change ‖deriv id τ‖ ≤ _; simp⟩⟩
  exact ⟨_, _, _, w, s, coleHopfTransform σ w, _, _, _, _, _, _, hAdm, hwm0,
    (isProblemP1Solution_iff.mp hP1).1, (isProblemP3Core_iff.mp (isProblemP3Solution_iff.mp hp3)).1,
    (isProblemP4Core_iff.mp (isProblemP4Solution_iff.mp hp4)).1, hP1, hp2, hp3, hp4, h16,
    parametricYFromW_eq_expSourceCoordY_coleHopf σ m w,
    parametricY0FromW_eq_expSourceBoundaryY σ m w,
    parametricY1FromW_eq_expSourceBoundaryY σ m w s⟩

/-- Non-vacuity witness for `theorem_2_10_P4_to_P3` (`(P_4) → (P_3)`): for all `σ > 0` and
`m > 0`, the shifted heat-kernel `(P_4)` solution from `exists_problemP1_to_problemP4_solution`
maps via `theorem_2_10_P4_to_P3` to a solution of `(P_3)`. -/
theorem exists_problemP4_to_problemP3_solution {σ m : ℝ} (hσ : 0 < σ) (hm : 0 < m) :
    ∃ (L v w_m : ℝ → ℝ) (θ : ℝ → ℝ → ℝ) (Y₀ Y₁ : ℝ → ℝ),
      IsAdmissibleStefanCoeffs L v w_m ∧ 0 < w_m 0 ∧
      (∀ t, 0 < t → Y₀ t < Y₁ t) ∧
      IsProblemP4Solution σ m L v w_m θ Y₀ Y₁ ∧
      IsProblemP3Solution σ L v w_m (inverseExpSourcePsi m θ)
        (inverseExpSourceBoundaryX m Y₀) (inverseExpSourceBoundaryX m Y₁) := by
  obtain ⟨L, v, w_m, _, _, _, _, _, _, θ, Y₀, Y₁,
    hAdm, hwm0, _, _, hY_lt, _, _, _, hp4, _⟩ :=
    exists_problemP1_to_problemP4_solution hσ hm
  exact ⟨L, v, w_m, θ, Y₀, Y₁, hAdm, hwm0, hY_lt, hp4, theorem_2_10_P4_to_P3 hm hp4⟩

end Papers.arxiv_2501_08746
end
