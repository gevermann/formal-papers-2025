module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael López, "A note on helices in the
   Euclidean space and in the hyperbolic space", arXiv:2507.12861 (v1),
   https://arxiv.org/abs/2507.12861v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.FrenetSerret
public import PaperLib.Geometry.DifferentialGeometry.Lancret
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2507_12861.EuclideanHelices

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Euclidean.Angle.Unoriented.CrossProduct

/-!
# Munteanu–Nistor Constant-Angle Curves in Euclidean 3-Space

Formalization of the end of Section 2 (`\eqref{gg}` and Examples 1–2) of Rafael López, *"A note
on helices in the Euclidean space and in the hyperbolic space"* (`arXiv:2507.12861v1`),
analyzing unit-speed curves making a constant angle with the $z$-axis rotation Killing field
$W = -y\,\partial_x + x\,\partial_y$ without requiring $|W|$ to be constant along the curve:

* `munteanuNistorCurve`: the Munteanu–Nistor parametrization (`\eqref{gg}`),
* `munteanuNistorCurve_pi_div_two_eq_euclidRotHelix`: recovery of circular helices (`\eqref{h2}`)
  at $\omega \equiv \pi/2$,
* `munteanuNistorConeCurve` and `munteanuNistorConeCurve_properties`: Example 1 ($\omega(s) = w$),
  a curve on the cone $x^2 + y^2 = \cot^2(w)\,z^2$ that is a generalized helix with axis
  $\partial_z$ (`\tau/\kappa = \text{const}`) but not a general helix for $W$,
* `munteanuNistorSphereCurve`, `munteanuNistorSphereCurve_properties`, and
  `not_isGeneralizedHelixOn_munteanuNistorSphereCurve_pi_div_four`: Example 2 ($\omega(s) = s$),
  a spherical curve making a constant angle with $W$ that fails the Lancret relation,
* `exists_nondegenerate_munteanuNistor_examples`: unconditional non-degenerate witnesses for
  `\eqref{gg}`, Example 1, and Example 2.
-/

public section

open InnerProductGeometry Set WithLp
open scoped EuclideanSpace Matrix RealInnerProductSpace

namespace Papers.arxiv_2507_12861

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Private Algebraic & Cylindrical-Frame Helpers -/

private lemma inner_toLp_vec3 (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    ⟪(toLp 2 ![a₀, a₁, a₂] : ℝ³), toLp 2 ![b₀, b₁, b₂]⟫ = a₀ * b₀ + a₁ * b₁ + a₂ * b₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, ofLp_toLp, ofLp_toLp,
    Matrix.vec3_dotProduct]
  dsimp only [Matrix.cons_val]

private lemma norm_sq_toLp_vec3 (a₀ a₁ a₂ : ℝ) :
    ‖(toLp 2 ![a₀, a₁, a₂] : ℝ³)‖ ^ 2 = a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_toLp_vec3]; ring

private lemma hasDerivAt_vec3 {f₀ f₁ f₂ : ℝ → ℝ} {a₀ a₁ a₂ t : ℝ}
    (h₀ : HasDerivAt f₀ a₀ t) (h₁ : HasDerivAt f₁ a₁ t) (h₂ : HasDerivAt f₂ a₂ t) :
    HasDerivAt (fun s ↦ (toLp 2 ![f₀ s, f₁ s, f₂ s] : ℝ³)) (toLp 2 ![a₀, a₁, a₂]) t := by
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt,
    hasFDerivWithinAt_euclidean]
  intro i
  have hclm : PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i ∘L
      ContinuousLinearMap.toSpanSingleton ℝ (toLp 2 ![a₀, a₁, a₂] : ℝ³) =
      ContinuousLinearMap.toSpanSingleton ℝ ((![a₀, a₁, a₂] : Fin 3 → ℝ) i) := by ext; simp
  rw [hclm, ← hasDerivWithinAt_iff_hasFDerivWithinAt, hasDerivWithinAt_univ]
  fin_cases i <;> [exact h₀; exact h₁; exact h₂]

private noncomputable def cylVec (φ a b c : ℝ) : ℝ³ :=
  toLp 2 ![a * Real.cos φ - b * Real.sin φ, a * Real.sin φ + b * Real.cos φ, c]

private lemma inner_cylVec (φ a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    ⟪cylVec φ a₁ b₁ c₁, cylVec φ a₂ b₂ c₂⟫ = a₁ * a₂ + b₁ * b₂ + c₁ * c₂ := by
  dsimp [cylVec]; rw [inner_toLp_vec3]
  linear_combination (a₁ * a₂ + b₁ * b₂) * Real.cos_sq_add_sin_sq φ

private lemma norm_sq_cylVec (φ a b c : ℝ) :
    ‖cylVec φ a b c‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_cylVec]; ring

private lemma cross3_cylVec (φ a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    cross3 (cylVec φ a₁ b₁ c₁) (cylVec φ a₂ b₂ c₂) =
      cylVec φ (b₁ * c₂ - c₁ * b₂) (c₁ * a₂ - a₁ * c₂) (a₁ * b₂ - b₁ * a₂) := by
  dsimp [cylVec]; rw [cross3_def]; ext i; fin_cases i
  · dsimp only [Fin.zero_eta, Fin.isValue, ofLp_toLp, cross_apply, Matrix.cons_val]; ring
  · dsimp only [Fin.mk_one, Fin.isValue, ofLp_toLp, cross_apply, Matrix.cons_val]; ring
  · dsimp only [Fin.reduceFinMk, Fin.isValue, ofLp_toLp, cross_apply, Matrix.cons_val]
    linear_combination (a₁ * b₂ - b₁ * a₂) * Real.cos_sq_add_sin_sq φ

private lemma hasDerivAt_cylVec {φ a b c : ℝ → ℝ} {φ' a' b' c' s : ℝ}
    (hφ : HasDerivAt φ φ' s) (ha : HasDerivAt a a' s)
    (hb : HasDerivAt b b' s) (hc : HasDerivAt c c' s) :
    HasDerivAt (fun t ↦ cylVec (φ t) (a t) (b t) (c t))
      (cylVec (φ s) (a' - b s * φ') (b' + a s * φ') c') s := by
  refine hasDerivAt_vec3 ?_ ?_ hc
  · refine ((ha.mul ((Real.hasDerivAt_cos (φ s)).comp s hφ)).sub
      (hb.mul ((Real.hasDerivAt_sin (φ s)).comp s hφ))).congr_deriv ?_
    dsimp only [Function.comp_apply]; ring
  · refine ((ha.mul ((Real.hasDerivAt_sin (φ s)).comp s hφ)).add
      (hb.mul ((Real.hasDerivAt_cos (φ s)).comp s hφ))).congr_deriv ?_
    dsimp only [Function.comp_apply]; ring

private lemma deriv_cylVec_on_open {U : Set ℝ} (hU : IsOpen U) {γ : ℝ → ℝ³}
    {φ a b c φ' a' b' c' : ℝ → ℝ}
    (hγ : ∀ s ∈ U, γ s = cylVec (φ s) (a s) (b s) (c s))
    (hφ : ∀ s ∈ U, HasDerivAt φ (φ' s) s) (ha : ∀ s ∈ U, HasDerivAt a (a' s) s)
    (hb : ∀ s ∈ U, HasDerivAt b (b' s) s) (hc : ∀ s ∈ U, HasDerivAt c (c' s) s) :
    ∀ s ∈ U, deriv γ s = cylVec (φ s) (a' s - b s * φ' s) (b' s + a s * φ' s) (c' s) := by
  intro s hs
  have hev : γ =ᶠ[nhds s] fun t ↦ cylVec (φ t) (a t) (b t) (c t) :=
    Filter.eventually_of_mem (hU.mem_nhds hs) hγ
  rw [hev.deriv_eq]
  exact (hasDerivAt_cylVec (hφ s hs) (ha s hs) (hb s hs) (hc s hs)).deriv

private lemma contDiffAt_cylVec {n : WithTop ℕ∞} {φ a b c : ℝ → ℝ} {s : ℝ}
    (hφ : ContDiffAt ℝ n φ s) (ha : ContDiffAt ℝ n a s)
    (hb : ContDiffAt ℝ n b s) (hc : ContDiffAt ℝ n c s) :
    ContDiffAt ℝ n (fun t ↦ cylVec (φ t) (a t) (b t) (c t)) s := by
  refine contDiffAt_euclidean.mpr fun i ↦ ?_; fin_cases i
  · exact (ha.mul (Real.contDiff_cos.contDiffAt.comp s hφ)).sub
      (hb.mul (Real.contDiff_sin.contDiffAt.comp s hφ))
  · exact (ha.mul (Real.contDiff_sin.contDiffAt.comp s hφ)).add
      (hb.mul (Real.contDiff_cos.contDiffAt.comp s hφ))
  · exact hc

private lemma hasDerivAt_integral_on_Ioo {f : ℝ → ℝ} {a b s₀ : ℝ}
    (hs₀ : s₀ ∈ Ioo a b) (hf : ContinuousOn f (Ioo a b)) :
    ∀ s ∈ Ioo a b, HasDerivAt (fun t ↦ ∫ x in s₀..t, f x) (f s) s := fun s hs ↦
  intervalIntegral.integral_hasDerivAt_right
    ((hf.mono (ordConnected_Ioo.uIcc_subset hs₀ hs)).intervalIntegrable)
    (hf.stronglyMeasurableAtFilter isOpen_Ioo s hs)
    (hf.continuousAt (isOpen_Ioo.mem_nhds hs))

/-! ### Munteanu–Nistor Constant-Angle Curves (`\eqref{gg}`) and Examples 1–2 -/

/-- Munteanu–Nistor curve $\gamma(s) = (r(s) \cos \phi(s), r(s) \sin \phi(s), z(s))$
(`\eqref{gg}`). -/
@[expose] noncomputable def munteanuNistorCurve (r z φ : ℝ → ℝ) (s : ℝ) : ℝ³ :=
  toLp 2 ![r s * Real.cos (φ s), r s * Real.sin (φ s), z s]

/-- Definitional unfolding of `munteanuNistorCurve`. -/
lemma munteanuNistorCurve_def (r z φ : ℝ → ℝ) (s : ℝ) :
    munteanuNistorCurve r z φ s =
      toLp 2 ![r s * Real.cos (φ s), r s * Real.sin (φ s), z s] := rfl

/-- First coordinate of `munteanuNistorCurve`. -/
@[simp]
lemma munteanuNistorCurve_apply_zero (r z φ : ℝ → ℝ) (s : ℝ) :
    (munteanuNistorCurve r z φ s).ofLp 0 = r s * Real.cos (φ s) := rfl

/-- Second coordinate of `munteanuNistorCurve`. -/
@[simp]
lemma munteanuNistorCurve_apply_one (r z φ : ℝ → ℝ) (s : ℝ) :
    (munteanuNistorCurve r z φ s).ofLp 1 = r s * Real.sin (φ s) := rfl

/-- Third coordinate of `munteanuNistorCurve`. -/
@[simp]
lemma munteanuNistorCurve_apply_two (r z φ : ℝ → ℝ) (s : ℝ) :
    (munteanuNistorCurve r z φ s).ofLp 2 = z s := rfl

theorem munteanuNistorCurve_unitSpeed_and_constAngle {r z φ ω : ℝ → ℝ} {θ : ℝ} {I : Set ℝ}
    (hr_pos : ∀ s ∈ I, 0 < r s)
    (hr_deriv : ∀ s ∈ I, HasDerivAt r (Real.sin θ * Real.cos (ω s)) s)
    (hz_deriv : ∀ s ∈ I, HasDerivAt z (Real.sin θ * Real.sin (ω s)) s)
    (hφ_deriv : ∀ s ∈ I, HasDerivAt φ (Real.cos θ / r s) s) :
    ∀ s ∈ I,
      ‖deriv (munteanuNistorCurve r z φ) s‖ = 1 ∧
      ‖rotKillingZ (munteanuNistorCurve r z φ s)‖ = r s ∧
      ⟪deriv (munteanuNistorCurve r z φ) s, rotKillingZ (munteanuNistorCurve r z φ s)⟫ =
        ‖rotKillingZ (munteanuNistorCurve r z φ s)‖ * Real.cos θ := by
  intro s hs
  have hrs : r s ≠ 0 := (hr_pos s hs).ne'
  have h := hasDerivAt_cylVec (hφ_deriv s hs) (hr_deriv s hs)
    (hasDerivAt_const s (0 : ℝ)) (hz_deriv s hs)
  have h1 : (0 : ℝ) + r s * (Real.cos θ / r s) = Real.cos θ := by field_simp [hrs]; ring
  rw [zero_mul, sub_zero, h1] at h
  have hd : deriv (munteanuNistorCurve r z φ) s =
      cylVec (φ s) (Real.sin θ * Real.cos (ω s)) (Real.cos θ) (Real.sin θ * Real.sin (ω s)) := by
    have heq : munteanuNistorCurve r z φ = fun t ↦ cylVec (φ t) (r t) 0 (z t) := by
      funext t; ext i; fin_cases i <;> simp [cylVec]
    rw [heq]; exact h.deriv
  have hW : rotKillingZ (munteanuNistorCurve r z φ s) = cylVec (φ s) 0 (r s) 0 := by
    ext i; fin_cases i <;> simp [cylVec]
  have hnorm_W : ‖rotKillingZ (munteanuNistorCurve r z φ s)‖ = r s := by
    refine (sq_eq_sq₀ (norm_nonneg _) (hr_pos s hs).le).mp ?_
    rw [hW, norm_sq_cylVec]; ring
  refine ⟨?_, hnorm_W, ?_⟩
  · refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [one_pow, hd, norm_sq_cylVec]
    linear_combination Real.sin θ ^ 2 * Real.cos_sq_add_sin_sq (ω s) + Real.sin_sq_add_cos_sq θ
  · rw [hnorm_W, hd, hW, inner_cylVec]; ring

theorem munteanuNistorCurve_pi_div_two_eq_euclidRotHelix (r₀ θ s : ℝ) :
    munteanuNistorCurve (fun _ ↦ r₀) (fun t ↦ t * Real.sin θ)
      (fun t ↦ Real.cos θ / r₀ * t) s = euclidRotHelix r₀ θ s := by
  ext i; fin_cases i <;> simp

theorem munteanuNistorCurve_integral_pi_div_two (r₀ θ s : ℝ) (hr₀ : r₀ ≠ 0) :
    let r : ℝ → ℝ := fun s ↦ r₀ + Real.sin θ * ∫ _ in (0 : ℝ)..s, Real.cos (Real.pi / 2)
    let z : ℝ → ℝ := fun s ↦ Real.sin θ * ∫ _ in (0 : ℝ)..s, Real.sin (Real.pi / 2)
    let φ : ℝ → ℝ := fun s ↦ Real.cos θ * ∫ t in (0 : ℝ)..s, (r t)⁻¹
    munteanuNistorCurve r z φ s = euclidRotHelix r₀ θ s := by
  intro r z φ
  have hr_eq : r = fun _ ↦ r₀ := funext fun t ↦ by
    dsimp only [r]
    rw [Real.cos_pi_div_two, intervalIntegral.integral_zero, mul_zero, add_zero]
  have hz_eq : z s = s * Real.sin θ := by
    dsimp only [z]
    rw [Real.sin_pi_div_two, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero,
      mul_comm]
  have hφ_eq : φ s = Real.cos θ / r₀ * s := by
    dsimp only [φ]
    rw [hr_eq, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    apply mul_left_cancel₀ hr₀
    calc r₀ * (Real.cos θ * (s * r₀⁻¹))
        = Real.cos θ * s * (r₀ * r₀⁻¹) := by ring
      _ = Real.cos θ * s * 1 := by rw [mul_inv_cancel₀ hr₀]
      _ = r₀ * (Real.cos θ / r₀) * s := by rw [mul_one, mul_div_cancel₀ (Real.cos θ) hr₀]
      _ = r₀ * (Real.cos θ / r₀ * s) := by ring
  ext i; fin_cases i
  · simp [hr_eq, hφ_eq]
  · simp [hr_eq, hφ_eq]
  · simp [hz_eq]

/-- Counterexample showing that at `r₀ = 1, θ = 0, s = π / 2`, the `sin θ` frequency in the
second coordinate printed on `helix-space-for-arxiv.tex:157` fails to match `\eqref{h2}`
(`euclidRotHelix 1 0 (π / 2)`). -/
theorem erratum_gg_pi_div_two_second_coord_counterexample :
    (toLp 2 ![1 * Real.cos (Real.pi / 2 * Real.cos 0 / 1),
      1 * Real.sin (Real.pi / 2 * Real.sin 0 / 1), Real.pi / 2 * Real.sin 0] : ℝ³) ≠
      euclidRotHelix 1 0 (Real.pi / 2) := by
  intro h
  have h1 := congrArg (fun v : ℝ³ ↦ v.ofLp 1) h
  simp at h1

/-- **Section 2, Example 1 (Cone example, $\omega(s) = w$)**. -/
@[expose] noncomputable def munteanuNistorConeCurve (θ w s : ℝ) : ℝ³ :=
  munteanuNistorCurve
    (fun t ↦ t * Real.sin θ * Real.cos w)
    (fun t ↦ t * Real.sin θ * Real.sin w)
    (fun t ↦ (Real.cos θ / (Real.sin θ * Real.cos w)) * Real.log t) s

/-- Definitional unfolding of `munteanuNistorConeCurve`. -/
lemma munteanuNistorConeCurve_def (θ w s : ℝ) :
    munteanuNistorConeCurve θ w s =
      munteanuNistorCurve
        (fun t ↦ t * Real.sin θ * Real.cos w)
        (fun t ↦ t * Real.sin θ * Real.sin w)
        (fun t ↦ (Real.cos θ / (Real.sin θ * Real.cos w)) * Real.log t) s := rfl

/-- First coordinate of `munteanuNistorConeCurve`. -/
@[simp]
lemma munteanuNistorConeCurve_apply_zero (θ w s : ℝ) :
    (munteanuNistorConeCurve θ w s).ofLp 0 =
      (s * Real.sin θ * Real.cos w) *
        Real.cos ((Real.cos θ / (Real.sin θ * Real.cos w)) * Real.log s) := rfl

/-- Second coordinate of `munteanuNistorConeCurve`. -/
@[simp]
lemma munteanuNistorConeCurve_apply_one (θ w s : ℝ) :
    (munteanuNistorConeCurve θ w s).ofLp 1 =
      (s * Real.sin θ * Real.cos w) *
        Real.sin ((Real.cos θ / (Real.sin θ * Real.cos w)) * Real.log s) := rfl

/-- Third coordinate of `munteanuNistorConeCurve`. -/
@[simp]
lemma munteanuNistorConeCurve_apply_two (θ w s : ℝ) :
    (munteanuNistorConeCurve θ w s).ofLp 2 = s * Real.sin θ * Real.sin w := rfl

theorem munteanuNistorConeCurve_mem_cone (θ w s : ℝ) :
    Real.sin w ^ 2 * (((munteanuNistorConeCurve θ w s).ofLp 0) ^ 2 +
      ((munteanuNistorConeCurve θ w s).ofLp 1) ^ 2) =
      Real.cos w ^ 2 * ((munteanuNistorConeCurve θ w s).ofLp 2) ^ 2 := by
  simp only [munteanuNistorConeCurve, munteanuNistorCurve, ofLp_toLp, Matrix.cons_val]
  linear_combination (s * Real.sin θ * Real.cos w * Real.sin w) ^ 2 *
    Real.cos_sq_add_sin_sq ((Real.cos θ / (Real.sin θ * Real.cos w)) * Real.log s)

private lemma munteanuNistorConeCurve_derivs {θ w : ℝ} (hsinθ : 0 < Real.sin θ)
    (hcosw : 0 < Real.cos w) :
    let γ := munteanuNistorConeCurve θ w
    let A := Real.sin θ * Real.cos w
    let B := Real.sin θ * Real.sin w
    let c := Real.cos θ / A
    let φ : ℝ → ℝ := fun t ↦ c * Real.log t
    ContDiffOn ℝ 3 γ (Ioi 0) ∧
      (∀ s ∈ Ioi (0 : ℝ), deriv γ s = cylVec (φ s) A (Real.cos θ) B) ∧
      (∀ s ∈ Ioi (0 : ℝ), deriv (deriv γ) s =
        cylVec (φ s) (-(Real.cos θ * c / s)) (Real.cos θ / s) 0) := by
  intro γ A B c φ
  have hA : 0 < A := mul_pos hsinθ hcosw
  have hAc : A * c = Real.cos θ := by dsimp [c]; field_simp [hA.ne']
  have hφ_has : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt φ (c / s) s := fun s hs ↦ by
    simpa [div_eq_mul_inv] using (Real.hasDerivAt_log hs.ne').const_mul c
  have hcone_cyl : ∀ s ∈ Ioi (0 : ℝ),
      γ s = cylVec (φ s) (A * s) 0 (B * s) := fun s _ ↦ by
    ext i; fin_cases i <;>
      simp [γ, cylVec, munteanuNistorConeCurve, munteanuNistorCurve, A, B, φ] <;> ring
  have hcd_Ioi : ContDiffOn ℝ 3 γ (Ioi 0) := fun s hs ↦ by
    have hev := Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hs) hcone_cyl
    exact ((contDiffAt_cylVec (contDiffAt_const.mul (Real.contDiffAt_log.mpr hs.ne'))
      (contDiffAt_const.mul contDiffAt_id) contDiffAt_const
      (contDiffAt_const.mul contDiffAt_id)).congr_of_eventuallyEq hev).contDiffWithinAt
  have hd1 := deriv_cylVec_on_open isOpen_Ioi hcone_cyl hφ_has
    (fun s _ ↦ by simpa using (hasDerivAt_id s).const_mul A)
    (fun s _ ↦ hasDerivAt_const s (0 : ℝ))
    (fun s _ ↦ by simpa using (hasDerivAt_id s).const_mul B)
  have hd1' : ∀ s ∈ Ioi (0 : ℝ), deriv γ s = cylVec (φ s) A (Real.cos θ) B := fun s hs ↦ by
    rw [hd1 s hs]; congr 1
    · ring
    · rw [← hAc]; field_simp [hs.ne']; ring
  have hd2 := deriv_cylVec_on_open isOpen_Ioi hd1' hφ_has
    (fun s _ ↦ hasDerivAt_const s A)
    (fun s _ ↦ hasDerivAt_const s (Real.cos θ))
    (fun s _ ↦ hasDerivAt_const s B)
  have hd2' : ∀ s ∈ Ioi (0 : ℝ), deriv (deriv γ) s =
      cylVec (φ s) (-(Real.cos θ * c / s)) (Real.cos θ / s) 0 := fun s hs ↦ by
    rw [hd2 s hs]; congr 1
    · ring
    · rw [← hAc]; field_simp [hs.ne']; ring
  exact ⟨hcd_Ioi, hd1', hd2'⟩

/-- Properties of Example 1 (`munteanuNistorConeCurve θ w`) on $(0, \infty)$. -/
theorem munteanuNistorConeCurve_properties {θ w : ℝ} (hsinθ : 0 < Real.sin θ)
    (hcosw : 0 < Real.cos w) (hcosθ : Real.cos θ ≠ 0) :
    (∀ s ∈ Ioi (0 : ℝ),
      ‖deriv (munteanuNistorConeCurve θ w) s‖ = 1 ∧
      ⟪deriv (munteanuNistorConeCurve θ w) s, rotKillingZ (munteanuNistorConeCurve θ w s)⟫ =
        ‖rotKillingZ (munteanuNistorConeCurve θ w s)‖ * Real.cos θ) ∧
    (∀ s ∈ Ioi (0 : ℝ),
      frenetCurvature (munteanuNistorConeCurve θ w) s =
        √(4 * (Real.sin θ)⁻¹ ^ 2 - 2 * Real.cos (2 * θ) * Real.sin w ^ 2 +
          Real.cos (2 * w) - 5) / (2 * s * Real.cos w) ∧
      frenetTorsion (munteanuNistorConeCurve θ w) s = Real.cos θ * Real.tan w / s) ∧
    IsGeneralizedHelixOn (munteanuNistorConeCurve θ w) (Ioi 0) ∧
    ¬ IsGeneralHelixForFieldOn (munteanuNistorConeCurve θ w) rotKillingZ (Ioi 0) θ := by
  let A : ℝ := Real.sin θ * Real.cos w
  let B : ℝ := Real.sin θ * Real.sin w
  let c : ℝ := Real.cos θ / A
  have hA : 0 < A := mul_pos hsinθ hcosw
  have hAc : A * c = Real.cos θ := by dsimp [c]; field_simp [hA.ne']
  have hAB : A ^ 2 + B ^ 2 = Real.sin θ ^ 2 := by
    dsimp [A, B]; linear_combination Real.sin θ ^ 2 * Real.cos_sq_add_sin_sq w
  let φ : ℝ → ℝ := fun t ↦ c * Real.log t
  have hφ_has : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt φ (c / s) s := fun s hs ↦ by
    simpa [div_eq_mul_inv] using (Real.hasDerivAt_log hs.ne').const_mul c
  obtain ⟨hcd_Ioi, hd1', hd2'⟩ := munteanuNistorConeCurve_derivs hsinθ hcosw
  have hd3 := deriv_cylVec_on_open isOpen_Ioi hd2' hφ_has
    (fun s hs ↦ ((hasDerivAt_const s (Real.cos θ * c)).div (hasDerivAt_id s) hs.ne').neg)
    (fun s hs ↦ (hasDerivAt_const s (Real.cos θ)).div (hasDerivAt_id s) hs.ne')
    (fun s _ ↦ hasDerivAt_const s (0 : ℝ))
  have hang_all : ∀ s ∈ Ioi (0 : ℝ),
      ‖deriv (munteanuNistorConeCurve θ w) s‖ = 1 ∧
      ⟪deriv (munteanuNistorConeCurve θ w) s, rotKillingZ (munteanuNistorConeCurve θ w s)⟫ =
        ‖rotKillingZ (munteanuNistorConeCurve θ w s)‖ * Real.cos θ := fun s hs ↦ by
    have hW : rotKillingZ (munteanuNistorConeCurve θ w s) = cylVec (φ s) 0 (A * s) 0 := by
      ext i; fin_cases i <;> simp [cylVec, munteanuNistorConeCurve, munteanuNistorCurve,
        rotKillingZ_def, A, φ] <;> ring
    have hWn : ‖rotKillingZ (munteanuNistorConeCurve θ w s)‖ = A * s := by
      refine (sq_eq_sq₀ (norm_nonneg _) (mul_pos hA hs).le).mp ?_
      rw [hW, norm_sq_cylVec]; ring
    refine ⟨?_, ?_⟩
    · refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [one_pow, hd1' s hs, norm_sq_cylVec]
      linear_combination hAB + Real.sin_sq_add_cos_sq θ
    · rw [hWn, hd1' s hs, hW, inner_cylVec]; ring
  have hκτ : ∀ s ∈ Ioi (0 : ℝ),
      frenetCurvature (munteanuNistorConeCurve θ w) s =
        √(4 * (Real.sin θ)⁻¹ ^ 2 - 2 * Real.cos (2 * θ) * Real.sin w ^ 2 +
          Real.cos (2 * w) - 5) / (2 * s * Real.cos w) ∧
      frenetTorsion (munteanuNistorConeCurve θ w) s = Real.cos θ * Real.tan w / s := by
    intro s hs
    have hs_pos : 0 < s := hs
    have h1c2 : A ^ 2 * (1 + c ^ 2) = Real.sin θ ^ 2 * Real.cos w ^ 2 + Real.cos θ ^ 2 := by
      have h1 : A ^ 2 * (1 + c ^ 2) = A ^ 2 + (A * c) ^ 2 := by ring
      rw [h1, hAc]; dsimp [A]; ring
    have hrad_sq : Real.sin θ ^ 2 * (4 * (Real.sin θ)⁻¹ ^ 2 -
        2 * Real.cos (2 * θ) * Real.sin w ^ 2 + Real.cos (2 * w) - 5) =
        (2 * Real.cos θ) ^ 2 * (Real.sin θ ^ 2 * Real.cos w ^ 2 + Real.cos θ ^ 2) := by
      rw [Real.cos_two_mul, Real.cos_two_mul]
      have hsin_inv : Real.sin θ ^ 2 * (Real.sin θ)⁻¹ ^ 2 = 1 := by field_simp [hsinθ.ne']
      have hw : Real.sin w ^ 2 = 1 - Real.cos w ^ 2 := by linarith [Real.sin_sq_add_cos_sq w]
      have hth : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
      rw [hw]
      calc Real.sin θ ^ 2 * (4 * (Real.sin θ)⁻¹ ^ 2 -
            2 * (2 * Real.cos θ ^ 2 - 1) * (1 - Real.cos w ^ 2) + (2 * Real.cos w ^ 2 - 1) - 5)
          = 4 * (Real.sin θ ^ 2 * (Real.sin θ)⁻¹ ^ 2) +
              Real.sin θ ^ 2 * (-2 * (2 * Real.cos θ ^ 2 - 1) * (1 - Real.cos w ^ 2) +
                (2 * Real.cos w ^ 2 - 1) - 5) := by ring
        _ = (2 * Real.cos θ) ^ 2 * (Real.sin θ ^ 2 * Real.cos w ^ 2 + Real.cos θ ^ 2) := by
              rw [hsin_inv, hth]; ring
    have hrad_nonneg : 0 ≤ 4 * (Real.sin θ)⁻¹ ^ 2 -
        2 * Real.cos (2 * θ) * Real.sin w ^ 2 + Real.cos (2 * w) - 5 :=
      nonneg_of_mul_nonneg_right (hrad_sq ▸ by positivity) (sq_pos_of_ne_zero hsinθ.ne')
    have hκ_eq : frenetCurvature (munteanuNistorConeCurve θ w) s =
        √(4 * (Real.sin θ)⁻¹ ^ 2 - 2 * Real.cos (2 * θ) * Real.sin w ^ 2 +
          Real.cos (2 * w) - 5) / (2 * s * Real.cos w) := by
      rw [frenetCurvature_of_unitSpeed
        ((hcd_Ioi.of_le (by norm_num)).contDiffAt (isOpen_Ioi.mem_nhds hs))
        (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hs) fun _ ht ↦ (hang_all _ ht).1)]
      refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [div_pow, Real.sq_sqrt hrad_nonneg, hd2' s hs, norm_sq_cylVec]
      have h2 : (-(Real.cos θ * c / s)) ^ 2 + (Real.cos θ / s) ^ 2 + 0 ^ 2 =
          (Real.cos θ ^ 2 * (A ^ 2 * (1 + c ^ 2))) / (s ^ 2 * A ^ 2) := by
        field_simp [hs_pos.ne', hA.ne']; ring
      rw [h2, h1c2, div_eq_div_iff (by positivity) (by positivity)]
      dsimp [A]; linear_combination -Real.cos w ^ 2 * s ^ 2 * hrad_sq
    refine ⟨hκ_eq, ?_⟩
    have hreg : deriv (munteanuNistorConeCurve θ w) s ≠ 0 := by
      rw [← norm_ne_zero_iff, (hang_all s hs).1]; exact one_ne_zero
    let W : ℝ³ := toLp 2 (ofLp (deriv (munteanuNistorConeCurve θ w) s) ⨯₃
      ofLp (deriv (deriv (munteanuNistorConeCurve θ w)) s))
    have hW_eq : W = cylVec (φ s) (-B * (Real.cos θ / s)) (-B * (Real.cos θ * c / s))
        (A * Real.cos θ / s + Real.cos θ ^ 2 * c / s) := by
      dsimp [W]; rw [← cross3_def, hd1' s hs, hd2' s hs, cross3_cylVec]; congr 1 <;> ring
    have hW_norm_sq : ‖W‖ ^ 2 = (Real.cos θ / s) ^ 2 * (1 + c ^ 2) := by
      rw [hW_eq, norm_sq_cylVec]
      have h3 : (-B * (Real.cos θ / s)) ^ 2 + (-B * (Real.cos θ * c / s)) ^ 2 +
          (A * Real.cos θ / s + Real.cos θ ^ 2 * c / s) ^ 2 =
          (Real.cos θ / s) ^ 2 * (B ^ 2 * (1 + c ^ 2) + (A + Real.cos θ * c) ^ 2) := by ring
      have h4 : B ^ 2 * (1 + c ^ 2) + (A + Real.cos θ * c) ^ 2 = 1 + c ^ 2 := by
        apply mul_right_cancel₀ (pow_ne_zero 2 hA.ne')
        have hAc2 : A ^ 2 * (1 + c ^ 2) = A ^ 2 + Real.cos θ ^ 2 := by
          have h1 : A ^ 2 * (1 + c ^ 2) = A ^ 2 + (A * c) ^ 2 := by ring
          rw [h1, hAc]
        have hAc1 : A + Real.cos θ * c = A * (1 + c ^ 2) := by
          apply mul_right_cancel₀ hA.ne'
          calc (A + Real.cos θ * c) * A = A ^ 2 + (A * c) * Real.cos θ := by ring
            _ = A ^ 2 + Real.cos θ ^ 2 := by rw [hAc]; ring
            _ = A * (1 + c ^ 2) * A := by rw [← hAc2]; ring
        rw [hAc1]
        have hAB' : B ^ 2 * A ^ 2 + A ^ 4 = A ^ 2 * (1 - Real.cos θ ^ 2) := by
          have hBA : B ^ 2 + A ^ 2 = 1 - Real.cos θ ^ 2 := by
            linarith [hAB, Real.sin_sq_add_cos_sq θ]
          calc B ^ 2 * A ^ 2 + A ^ 4 = (B ^ 2 + A ^ 2) * A ^ 2 := by ring
            _ = (1 - Real.cos θ ^ 2) * A ^ 2 := by rw [hBA]
            _ = A ^ 2 * (1 - Real.cos θ ^ 2) := by ring
        calc (B ^ 2 * (1 + c ^ 2) + (A * (1 + c ^ 2)) ^ 2) * A ^ 2
            = (1 + c ^ 2) * (B ^ 2 * A ^ 2 + A ^ 2 * (A ^ 2 * (1 + c ^ 2))) := by ring
          _ = (1 + c ^ 2) * (B ^ 2 * A ^ 2 + A ^ 4 + A ^ 2 * Real.cos θ ^ 2) := by rw [hAc2]; ring
          _ = (1 + c ^ 2) * A ^ 2 := by rw [hAB']; ring
      rw [h3, h4]
    have hW_ne : W ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hW_norm_sq
      have hc_pos : 0 < (Real.cos θ / s) ^ 2 * (1 + c ^ 2) :=
        mul_pos (sq_pos_of_ne_zero (div_ne_zero hcosθ hs_pos.ne')) (by positivity)
      linarith
    rw [frenetTorsion_eq_inner_crossProduct_div (hcd_Ioi.contDiffAt (isOpen_Ioi.mem_nhds hs)) hreg
      ((curveNormalAccel_ne_zero_iff_crossProduct_ne_zero hreg).mpr hW_ne)]
    change ⟪W, deriv (deriv (deriv (munteanuNistorConeCurve θ w))) s⟫ / ‖W‖ ^ 2 =
      Real.cos θ * Real.tan w / s
    rw [hW_norm_sq, hW_eq, hd3 s hs, inner_cylVec, Real.tan_eq_sin_div_cos]
    dsimp [B, c, A]; field_simp [hs_pos.ne', hcosθ, hsinθ.ne', hcosw.ne']; ring
  refine ⟨hang_all, hκτ, ?_, ?_⟩
  · refine isGeneralizedHelixOn_iff.mpr ⟨transKillingZ, norm_transKillingZ, B, fun s hs ↦ ?_⟩
    rw [curveTangent_def, (hang_all s hs).1, inv_one, one_smul, hd1' s hs, transKillingZ_def,
      cylVec, inner_toLp_vec3]; ring
  · intro ⟨_, _, ⟨r₀, _, hr₀⟩, _⟩
    have h1 := hr₀ 1 zero_lt_one; have h2 := hr₀ 2 zero_lt_two
    have hn : ∀ s : ℝ, 0 < s → ‖rotKillingZ (munteanuNistorConeCurve θ w s)‖ = s * A :=
      fun s hs ↦ by
        refine (sq_eq_sq₀ (norm_nonneg _) (mul_pos hs hA).le).mp ?_
        simp only [munteanuNistorConeCurve, munteanuNistorCurve, rotKillingZ_def,
          norm_sq_toLp_vec3, Matrix.cons_val]; dsimp [A]
        linear_combination (s * Real.sin θ * Real.cos w) ^ 2 *
          Real.sin_sq_add_cos_sq (Real.cos θ / (Real.sin θ * Real.cos w) * Real.log s)
    rw [hn 1 zero_lt_one] at h1; rw [hn 2 zero_lt_two] at h2; linarith

/-- **Section 2, Example 2 (Sphere example, $\omega(s) = s$)**. -/
@[expose] noncomputable def munteanuNistorSphereCurve (θ s : ℝ) : ℝ³ :=
  munteanuNistorCurve
    (fun t ↦ Real.sin θ * Real.sin t)
    (fun t ↦ -Real.sin θ * Real.cos t)
    (fun t ↦ (Real.cos θ / Real.sin θ) * Real.log (Real.tan (t / 2))) s

/-- Definitional unfolding of `munteanuNistorSphereCurve`. -/
lemma munteanuNistorSphereCurve_def (θ s : ℝ) :
    munteanuNistorSphereCurve θ s =
      munteanuNistorCurve
        (fun t ↦ Real.sin θ * Real.sin t)
        (fun t ↦ -Real.sin θ * Real.cos t)
        (fun t ↦ (Real.cos θ / Real.sin θ) * Real.log (Real.tan (t / 2))) s := rfl

/-- First coordinate of `munteanuNistorSphereCurve`. -/
@[simp]
lemma munteanuNistorSphereCurve_apply_zero (θ s : ℝ) :
    (munteanuNistorSphereCurve θ s).ofLp 0 =
      (Real.sin θ * Real.sin s) *
        Real.cos ((Real.cos θ / Real.sin θ) * Real.log (Real.tan (s / 2))) := rfl

/-- Second coordinate of `munteanuNistorSphereCurve`. -/
@[simp]
lemma munteanuNistorSphereCurve_apply_one (θ s : ℝ) :
    (munteanuNistorSphereCurve θ s).ofLp 1 =
      (Real.sin θ * Real.sin s) *
        Real.sin ((Real.cos θ / Real.sin θ) * Real.log (Real.tan (s / 2))) := rfl

/-- Third coordinate of `munteanuNistorSphereCurve`. -/
@[simp]
lemma munteanuNistorSphereCurve_apply_two (θ s : ℝ) :
    (munteanuNistorSphereCurve θ s).ofLp 2 = -Real.sin θ * Real.cos s := rfl

theorem munteanuNistorSphereCurve_mem_sphere (θ s : ℝ) :
    ‖munteanuNistorSphereCurve θ s‖ = |Real.sin θ| := by
  refine (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp ?_
  simp only [sq_abs, munteanuNistorSphereCurve, munteanuNistorCurve, norm_sq_toLp_vec3]
  linear_combination (Real.sin θ * Real.sin s) ^ 2 *
    Real.cos_sq_add_sin_sq ((Real.cos θ / Real.sin θ) * Real.log (Real.tan (s / 2))) +
    Real.sin θ ^ 2 * Real.sin_sq_add_cos_sq s

private lemma hasDerivAt_tan_half {s : ℝ} (hs : s ∈ Ioo 0 Real.pi) :
    HasDerivAt (fun t ↦ Real.tan (t / 2)) ((1 / Real.cos (s / 2) ^ 2) * (1 / 2)) s := by
  have hch : Real.cos (s / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1, Real.pi_pos], by linarith [hs.2]⟩).ne'
  have hdiv := ((Real.hasDerivAt_sin (s / 2)).comp s
    (by simpa using (hasDerivAt_id s).div_const 2 : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) s)).div
    ((Real.hasDerivAt_cos (s / 2)).comp s
      (by simpa using (hasDerivAt_id s).div_const 2 : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) s))
    (by dsimp only [Function.comp_apply]; exact hch)
  rw [show (fun t ↦ Real.tan (t / 2)) = fun t ↦ Real.sin (t / 2) / Real.cos (t / 2) from
    funext fun t ↦ Real.tan_eq_sin_div_cos (t / 2)]
  refine hdiv.congr_deriv ?_; dsimp only [Function.comp_apply]
  field_simp [hch]; linear_combination Real.cos_sq_add_sin_sq (s / 2)

private lemma tan_half_pos {s : ℝ} (hs : s ∈ Ioo 0 Real.pi) : 0 < Real.tan (s / 2) := by
  rw [Real.tan_eq_sin_div_cos]
  exact div_pos
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [hs.1]) (by linarith [hs.2, Real.pi_pos]))
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1, Real.pi_pos], by linarith [hs.2]⟩)

private lemma contDiffOn_munteanuNistorSphereCurve (θ : ℝ) :
    ContDiffOn ℝ 3 (munteanuNistorSphereCurve θ) (Ioo 0 Real.pi) := by
  let A : ℝ := Real.sin θ
  let φ : ℝ → ℝ := fun t ↦ (Real.cos θ / Real.sin θ) * Real.log (Real.tan (t / 2))
  intro s hs
  have hch : Real.cos (s / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1, Real.pi_pos], by linarith [hs.2]⟩).ne'
  have htan_cd : ContDiffAt ℝ 3 (fun t ↦ Real.tan (t / 2)) s := by
    rw [show (fun t ↦ Real.tan (t / 2)) = fun t ↦ Real.sin (t / 2) / Real.cos (t / 2) from
      funext fun t ↦ Real.tan_eq_sin_div_cos (t / 2)]
    exact (Real.contDiff_sin.contDiffAt.comp s (contDiffAt_id.div_const 2)).div
      (Real.contDiff_cos.contDiffAt.comp s (contDiffAt_id.div_const 2)) hch
  have hev : munteanuNistorSphereCurve θ =ᶠ[nhds s]
      fun t ↦ cylVec (φ t) (A * Real.sin t) 0 (-A * Real.cos t) :=
    Filter.Eventually.of_forall fun t ↦ by
      ext i; fin_cases i <;> simp [cylVec, munteanuNistorSphereCurve, munteanuNistorCurve, A, φ]
  have hlog_cd : ContDiffAt ℝ 3 (fun t ↦ Real.log (Real.tan (t / 2))) s :=
    ContDiffAt.comp s (Real.contDiffAt_log.mpr (tan_half_pos hs).ne') htan_cd
  exact ((contDiffAt_cylVec (contDiffAt_const.mul hlog_cd)
    (contDiffAt_const.mul Real.contDiff_sin.contDiffAt) contDiffAt_const
    (contDiffAt_const.mul Real.contDiff_cos.contDiffAt)).congr_of_eventuallyEq
    hev).contDiffWithinAt

/-- Properties of Example 2 (`munteanuNistorSphereCurve θ`) on $(0, \pi)$ for $0 < \sin \theta$. -/
theorem munteanuNistorSphereCurve_properties {θ : ℝ} (hsinθ : 0 < Real.sin θ) :
    ∀ s ∈ Ioo (0 : ℝ) Real.pi,
      ‖deriv (munteanuNistorSphereCurve θ) s‖ = 1 ∧
      ⟪deriv (munteanuNistorSphereCurve θ) s, rotKillingZ (munteanuNistorSphereCurve θ s)⟫ =
        ‖rotKillingZ (munteanuNistorSphereCurve θ s)‖ * Real.cos θ ∧
      frenetCurvature (munteanuNistorSphereCurve θ) s =
        √(1 - Real.sin θ ^ 2 * Real.cos s ^ 2) / (Real.sin θ * Real.sin s) ∧
      frenetTorsion (munteanuNistorSphereCurve θ) s =
        Real.cos θ / (1 - Real.sin θ ^ 2 * Real.cos s ^ 2) := by
  let A : ℝ := Real.sin θ
  let c : ℝ := Real.cos θ / Real.sin θ
  have hAc : A * c = Real.cos θ := by dsimp [A, c]; field_simp [hsinθ.ne']
  have hsins_pos : ∀ {s : ℝ}, s ∈ Ioo 0 Real.pi → 0 < Real.sin s := fun {s} hs ↦
    Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2
  let φ : ℝ → ℝ := fun t ↦ c * Real.log (Real.tan (t / 2))
  have hφ_has : ∀ s ∈ Ioo 0 Real.pi, HasDerivAt φ (c / Real.sin s) s := fun s hs ↦ by
    have hlog :=
      ((Real.hasDerivAt_log (tan_half_pos hs).ne').comp s (hasDerivAt_tan_half hs)).const_mul c
    refine hlog.congr_deriv ?_
    rw [Real.tan_eq_sin_div_cos]
    have hsin2 : Real.sin s = 2 * Real.sin (s / 2) * Real.cos (s / 2) := by
      simpa [two_mul] using Real.sin_two_mul (s / 2)
    have hsh : Real.sin (s / 2) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [hs.1]) (by linarith [hs.2, Real.pi_pos])).ne'
    have hch : Real.cos (s / 2) ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1, Real.pi_pos], by linarith [hs.2]⟩).ne'
    rw [hsin2]; field_simp [hsh, hch]
  have hsph_cyl : ∀ s ∈ Ioo 0 Real.pi,
      munteanuNistorSphereCurve θ s = cylVec (φ s) (A * Real.sin s) 0 (-A * Real.cos s) :=
    fun s _ ↦ by
      ext i; fin_cases i <;> simp [cylVec, munteanuNistorSphereCurve, munteanuNistorCurve, A, c, φ]
  have hd1 := deriv_cylVec_on_open isOpen_Ioo hsph_cyl hφ_has
    (fun s _ ↦ (Real.hasDerivAt_sin s).const_mul A)
    (fun s _ ↦ hasDerivAt_const s (0 : ℝ))
    (fun s _ ↦ (Real.hasDerivAt_cos s).const_mul (-A))
  have hd1' : ∀ s ∈ Ioo 0 Real.pi, deriv (munteanuNistorSphereCurve θ) s =
      cylVec (φ s) (A * Real.cos s) (Real.cos θ) (A * Real.sin s) := fun s hs ↦ by
    rw [hd1 s hs]; congr 1
    · ring
    · rw [← hAc]; field_simp [(hsins_pos hs).ne']; ring
    · ring
  have hd2 := deriv_cylVec_on_open isOpen_Ioo hd1' hφ_has
    (fun s _ ↦ (Real.hasDerivAt_cos s).const_mul A)
    (fun s _ ↦ hasDerivAt_const s (Real.cos θ))
    (fun s _ ↦ (Real.hasDerivAt_sin s).const_mul A)
  have hd2' : ∀ s ∈ Ioo 0 Real.pi, deriv (deriv (munteanuNistorSphereCurve θ)) s =
      cylVec (φ s) (-(A * Real.sin s + Real.cos θ ^ 2 / (A * Real.sin s)))
        (Real.cos θ * Real.cos s / Real.sin s) (A * Real.cos s) := fun s hs ↦ by
    have hAs : A * Real.sin s ≠ 0 := mul_ne_zero hsinθ.ne' (hsins_pos hs).ne'
    rw [hd2 s hs]; congr 1
    · rw [← hAc]; field_simp [hAs]; ring
    · rw [← hAc]; field_simp [(hsins_pos hs).ne']; ring
  have ha₂ : ∀ s ∈ Ioo 0 Real.pi,
      HasDerivAt (fun t ↦ -(A * Real.sin t + Real.cos θ ^ 2 / (A * Real.sin t)))
        (-A * Real.cos s + Real.cos θ ^ 2 * Real.cos s / (A * Real.sin s ^ 2)) s := fun s hs ↦ by
    have hAs : A * Real.sin s ≠ 0 := mul_ne_zero hsinθ.ne' (hsins_pos hs).ne'
    have hinv : HasDerivAt (fun t ↦ Real.cos θ ^ 2 / (A * Real.sin t))
        (-Real.cos θ ^ 2 * Real.cos s / (A * Real.sin s ^ 2)) s := by
      have h := (((Real.hasDerivAt_sin s).const_mul A).inv hAs).const_mul (Real.cos θ ^ 2)
      refine h.congr_deriv ?_; field_simp [hAs]
    exact (((Real.hasDerivAt_sin s).const_mul A).add hinv).neg.congr_deriv (by ring)
  have hb₂ : ∀ s ∈ Ioo 0 Real.pi,
      HasDerivAt (fun t ↦ Real.cos θ * Real.cos t / Real.sin t)
        (-Real.cos θ / Real.sin s ^ 2) s := fun s hs ↦ by
    refine (((Real.hasDerivAt_cos s).const_mul (Real.cos θ)).div
      (Real.hasDerivAt_sin s) (hsins_pos hs).ne').congr_deriv ?_
    field_simp [(hsins_pos hs).ne']; linear_combination -Real.cos θ * Real.sin_sq_add_cos_sq s
  have hd3 := deriv_cylVec_on_open isOpen_Ioo hd2' hφ_has ha₂ hb₂
    (fun s _ ↦ (Real.hasDerivAt_cos s).const_mul A)
  have hA_ne : A ≠ 0 := hsinθ.ne'
  have hd3' : ∀ s ∈ Ioo 0 Real.pi,
      deriv (deriv (deriv (munteanuNistorSphereCurve θ))) s =
        cylVec (φ s) (-A * Real.cos s)
          (-(Real.cos θ * (1 + A ^ 2 * Real.sin s ^ 2) / (A ^ 2 * Real.sin s ^ 2)))
          (-A * Real.sin s) := fun s hs ↦ by
    have hss : 0 < Real.sin s := hsins_pos hs
    have hth : A ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    rw [hd3 s hs]; congr 1
    · rw [← hAc]; field_simp [hA_ne, hss.ne']; ring
    · generalize hc_def : c = c'
      have hAc' : A * c' = Real.cos θ := hc_def ▸ hAc
      have hAc_sq : A ^ 2 + (A * c') ^ 2 = 1 := by rw [hAc']; exact hth
      rw [← hAc']
      apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 hA_ne) (pow_ne_zero 2 hss.ne'))
      field_simp [hA_ne, hss.ne']
      linear_combination -c' * hAc_sq
    · ring
  have hspd : ∀ s ∈ Ioo 0 Real.pi, ‖deriv (munteanuNistorSphereCurve θ) s‖ = 1 := fun s hs ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [one_pow, hd1' s hs, norm_sq_cylVec]; dsimp [A]
    linear_combination Real.sin θ ^ 2 * Real.cos_sq_add_sin_sq s + Real.cos_sq_add_sin_sq θ
  intro s hs
  have hss : 0 < Real.sin s := hsins_pos hs
  have hAs : A * Real.sin s ≠ 0 := mul_ne_zero hA_ne hss.ne'
  have hth : A ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hrad_id : 1 - A ^ 2 * Real.cos s ^ 2 = A ^ 2 * Real.sin s ^ 2 + Real.cos θ ^ 2 := by
    linear_combination -hth - A ^ 2 * Real.sin_sq_add_cos_sq s
  have hrad_pos : 0 < 1 - A ^ 2 * Real.cos s ^ 2 := by rw [hrad_id]; positivity
  have hang_s : ⟪deriv (munteanuNistorSphereCurve θ) s,
      rotKillingZ (munteanuNistorSphereCurve θ s)⟫ =
      ‖rotKillingZ (munteanuNistorSphereCurve θ s)‖ * Real.cos θ := by
    have hW : rotKillingZ (munteanuNistorSphereCurve θ s) = cylVec (φ s) 0 (A * Real.sin s) 0 := by
      ext i; fin_cases i <;> simp [cylVec, munteanuNistorSphereCurve, munteanuNistorCurve,
        rotKillingZ_def, A, c, φ]
    have hWn : ‖rotKillingZ (munteanuNistorSphereCurve θ s)‖ = A * Real.sin s := by
      refine (sq_eq_sq₀ (norm_nonneg _) (mul_pos hsinθ hss).le).mp ?_
      rw [hW, norm_sq_cylVec]; ring
    rw [hWn, hd1' s hs, hW, inner_cylVec]; ring
  have hcd_Ioo := contDiffOn_munteanuNistorSphereCurve θ
  have hκ_eq : frenetCurvature (munteanuNistorSphereCurve θ) s =
      √(1 - Real.sin θ ^ 2 * Real.cos s ^ 2) / (Real.sin θ * Real.sin s) := by
    rw [frenetCurvature_of_unitSpeed
      ((hcd_Ioo.of_le (by norm_num)).contDiffAt (isOpen_Ioo.mem_nhds hs))
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hspd)]
    change ‖deriv (deriv (munteanuNistorSphereCurve θ)) s‖ =
      √(1 - A ^ 2 * Real.cos s ^ 2) / (A * Real.sin s)
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [div_pow, Real.sq_sqrt hrad_pos.le, hd2' s hs, norm_sq_cylVec, hrad_id]
    apply mul_right_cancel₀ (pow_ne_zero 2 hAs)
    field_simp [hA_ne, hss.ne']
    have hcs : Real.cos s ^ 2 = 1 - Real.sin s ^ 2 := by linarith [Real.sin_sq_add_cos_sq s]
    have hct : Real.cos θ ^ 2 = 1 - A ^ 2 := by linarith [hth]
    rw [hcs, hct]; ring
  refine ⟨hspd s hs, hang_s, hκ_eq, ?_⟩
  have hreg : deriv (munteanuNistorSphereCurve θ) s ≠ 0 := by
    rw [← norm_ne_zero_iff, hspd s hs]; exact one_ne_zero
  let W : ℝ³ := toLp 2 (ofLp (deriv (munteanuNistorSphereCurve θ) s) ⨯₃
    ofLp (deriv (deriv (munteanuNistorSphereCurve θ)) s))
  have hW_eq : W = cylVec (φ s) 0 (-1) (Real.cos θ / (A * Real.sin s)) := by
    dsimp [W]; rw [← cross3_def, hd1' s hs, hd2' s hs, cross3_cylVec]; congr 1
    · field_simp [hss.ne']; ring
    · field_simp [hA_ne, hss.ne']; linear_combination -hth - A ^ 2 * Real.sin_sq_add_cos_sq s
    · field_simp [hA_ne, hss.ne']
      linear_combination Real.cos θ * (hth + A ^ 2 * Real.sin_sq_add_cos_sq s)
  have hW_norm_sq : ‖W‖ ^ 2 =
      (A ^ 2 * Real.sin s ^ 2 + Real.cos θ ^ 2) / (A ^ 2 * Real.sin s ^ 2) := by
    rw [hW_eq, norm_sq_cylVec]
    simp only [div_pow, zero_pow two_ne_zero, zero_add, neg_sq, one_pow]
    rw [one_add_div (pow_ne_zero 2 hAs)]; ring
  have hW_ne : W ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero, zero_pow two_ne_zero] at hW_norm_sq
    have hpos : 0 < (A ^ 2 * Real.sin s ^ 2 + Real.cos θ ^ 2) / (A ^ 2 * Real.sin s ^ 2) := by
      positivity
    linarith
  rw [frenetTorsion_eq_inner_crossProduct_div (hcd_Ioo.contDiffAt (isOpen_Ioo.mem_nhds hs)) hreg
    ((curveNormalAccel_ne_zero_iff_crossProduct_ne_zero hreg).mpr hW_ne)]
  change ⟪W, deriv (deriv (deriv (munteanuNistorSphereCurve θ))) s⟫ / ‖W‖ ^ 2 =
    Real.cos θ / (1 - A ^ 2 * Real.cos s ^ 2)
  rw [hW_norm_sq, hrad_id, hW_eq, hd3' s hs, inner_cylVec]
  have hnum : (0 : ℝ) * (-A * Real.cos s) +
      (-1) * (-(Real.cos θ * (1 + A ^ 2 * Real.sin s ^ 2) / (A ^ 2 * Real.sin s ^ 2))) +
      (Real.cos θ / (A * Real.sin s)) * (-A * Real.sin s) =
      Real.cos θ / (A ^ 2 * Real.sin s ^ 2) := by field_simp [hAs]; ring
  rw [hnum, div_div_div_cancel_right₀ (by positivity)]

/-- Example 2 at $\theta = \pi/4$ does not satisfy the Lancret relation and hence is not a
classical generalized helix on $(0, \pi)$, even though it makes a constant angle with $W$. -/
theorem not_isGeneralizedHelixOn_munteanuNistorSphereCurve_pi_div_four :
    ¬ IsGeneralizedHelixOn (munteanuNistorSphereCurve (Real.pi / 4)) (Ioo 0 Real.pi) := by
  have hsinθ : 0 < Real.sin (Real.pi / 4) := by rw [Real.sin_pi_div_four]; positivity
  have hprop := munteanuNistorSphereCurve_properties hsinθ
  have hs1 : Real.pi / 4 ∈ Ioo (0 : ℝ) Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hs2 : Real.pi / 2 ∈ Ioo (0 : ℝ) Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hκ_pos : ∀ s ∈ Ioo (0 : ℝ) Real.pi,
      0 < frenetCurvature (munteanuNistorSphereCurve (Real.pi / 4)) s := fun s hs ↦ by
    rw [(hprop s hs).2.2.1]
    have hrad : 0 < 1 - Real.sin (Real.pi / 4) ^ 2 * Real.cos s ^ 2 := by
      have hcs : Real.cos s ^ 2 ≤ 1 := Real.cos_sq_le_one s
      rw [Real.sin_pi_div_four]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    exact div_pos (Real.sqrt_pos.mpr hrad)
      (mul_pos hsinθ (Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2))
  intro hhel
  obtain ⟨r, hr⟩ := (isGeneralizedHelixOn_Ioo_iff_torsion_div_curvature_const Real.pi_pos
    (contDiffOn_munteanuNistorSphereCurve (Real.pi / 4)) hκ_pos).mp hhel
  have heq := (hr (Real.pi / 4) hs1).trans (hr (Real.pi / 2) hs2).symm
  rw [(hprop (Real.pi / 4) hs1).2.2.1, (hprop (Real.pi / 4) hs1).2.2.2,
    (hprop (Real.pi / 2) hs2).2.2.1, (hprop (Real.pi / 2) hs2).2.2.2] at heq
  have hsq := congrArg (· ^ 2) heq
  simp only [Real.sin_pi_div_four, Real.cos_pi_div_four, Real.sin_pi_div_two, Real.cos_pi_div_two,
    div_pow, zero_pow two_ne_zero, mul_zero, sub_zero, Real.sqrt_one, mul_one,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 - 2 / 2 ^ 2 * (2 / 2 ^ 2))] at hsq
  ring_nf at hsq
  have hinv : (√(2 : ℝ))⁻¹⁻¹ = √(2 : ℝ) := inv_inv _
  have h4 : √(2 : ℝ) ^ 4 = 4 := by
    calc √(2 : ℝ) ^ 4 = (√(2 : ℝ) ^ 2) ^ 2 := by ring
      _ = 4 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  rw [hinv] at hsq; linarith

/-- Integral parametrization (`\eqref{gg}`, `helix-space-for-arxiv.tex:150-156`) of
Munteanu–Nistor constant-angle curves: for any continuous function `ω` on `(a, b)` with
`s₀ ∈ (a, b)` and `r(s) = r₀ + sin θ ∫_{s₀}^s cos(ω(t)) dt > 0`, the curve
`munteanuNistorCurve r z φ` has unit speed and makes constant angle `θ` with
`W = -y ∂_x + x ∂_y`. -/
theorem munteanuNistorCurve_integral_unitSpeed_and_constAngle
    {a b s₀ r₀ θ : ℝ} (hs₀ : s₀ ∈ Ioo a b) {ω : ℝ → ℝ} (hω : ContinuousOn ω (Ioo a b))
    (hr_pos : ∀ s ∈ Ioo a b, 0 < r₀ + Real.sin θ * ∫ t in s₀..s, Real.cos (ω t)) :
    let r : ℝ → ℝ := fun s ↦ r₀ + Real.sin θ * ∫ t in s₀..s, Real.cos (ω t)
    let z : ℝ → ℝ := fun s ↦ Real.sin θ * ∫ t in s₀..s, Real.sin (ω t)
    let φ : ℝ → ℝ := fun s ↦ Real.cos θ * ∫ t in s₀..s, (r t)⁻¹
    ∀ s ∈ Ioo a b,
      ‖deriv (munteanuNistorCurve r z φ) s‖ = 1 ∧
      ‖rotKillingZ (munteanuNistorCurve r z φ s)‖ = r s ∧
      ⟪deriv (munteanuNistorCurve r z φ) s, rotKillingZ (munteanuNistorCurve r z φ s)⟫ =
        ‖rotKillingZ (munteanuNistorCurve r z φ s)‖ * Real.cos θ := by
  intro r z φ s hs
  have hr_deriv : ∀ t ∈ Ioo a b, HasDerivAt r (Real.sin θ * Real.cos (ω t)) t := fun t ht ↦ by
    have h1 := (hasDerivAt_integral_on_Ioo hs₀ (Real.continuous_cos.comp_continuousOn hω) t
      ht).const_mul (Real.sin θ)
    exact ((hasDerivAt_const t r₀).add h1).congr_deriv (zero_add _)
  have hz_deriv : ∀ t ∈ Ioo a b, HasDerivAt z (Real.sin θ * Real.sin (ω t)) t := fun t ht ↦
    (hasDerivAt_integral_on_Ioo hs₀ (Real.continuous_sin.comp_continuousOn hω) t
      ht).const_mul (Real.sin θ)
  have hr_cont : ContinuousOn r (Ioo a b) :=
    continuousOn_of_forall_continuousAt fun t ht ↦ (hr_deriv t ht).differentiableAt.continuousAt
  have hφ_deriv : ∀ t ∈ Ioo a b, HasDerivAt φ (Real.cos θ / r t) t := fun t ht ↦ by
    have h1 := (hasDerivAt_integral_on_Ioo hs₀
      (hr_cont.inv₀ fun u hu ↦ (hr_pos u hu).ne') t ht).const_mul (Real.cos θ)
    exact h1.congr_deriv (div_eq_mul_inv (Real.cos θ) (r t)).symm
  exact munteanuNistorCurve_unitSpeed_and_constAngle hr_pos hr_deriv hz_deriv hφ_deriv s hs

/-- Example 1 (`munteanuNistorConeCurve θ w`) is not a general helix for `W = -y ∂_x + x ∂_y`
on `(0, ∞)` at any angle `θ' : ℝ`. -/
theorem not_isGeneralHelixForFieldOn_munteanuNistorConeCurve_all {θ w : ℝ}
    (hsinθ : 0 < Real.sin θ) (hcosw : 0 < Real.cos w) (θ' : ℝ) :
    ¬ IsGeneralHelixForFieldOn (munteanuNistorConeCurve θ w) rotKillingZ (Ioi 0) θ' := by
  intro ⟨_, _, ⟨r₀, _, hr₀⟩, _⟩
  have hA : 0 < Real.sin θ * Real.cos w := mul_pos hsinθ hcosw
  have hn : ∀ s : ℝ, 0 < s →
      ‖rotKillingZ (munteanuNistorConeCurve θ w s)‖ = s * (Real.sin θ * Real.cos w) :=
    fun s hs ↦ by
      refine (sq_eq_sq₀ (norm_nonneg _) (mul_pos hs hA).le).mp ?_
      simp only [munteanuNistorConeCurve, munteanuNistorCurve, rotKillingZ_def,
        norm_sq_toLp_vec3, Matrix.cons_val]
      linear_combination (s * Real.sin θ * Real.cos w) ^ 2 *
        Real.sin_sq_add_cos_sq (Real.cos θ / (Real.sin θ * Real.cos w) * Real.log s)
  have h1 := hr₀ 1 zero_lt_one
  have h2 := hr₀ 2 zero_lt_two
  rw [hn 1 zero_lt_one] at h1
  rw [hn 2 zero_lt_two] at h2
  linarith

/-- Axis characterization and Frenet decomposition for Example 1
(`helix-space-for-arxiv.tex:168`): for `φ = arccos (sin θ sin w)`, `munteanuNistorConeCurve θ w`
is a general helix for `∂_z` with angle `φ`, its principal normal `N(s)` is orthogonal to `∂_z`,
and `∂_z` decomposes in the tangent-binormal plane as `cos φ T(s) + ε sin φ B(s)` for
`ε ∈ {-1, 1}`. -/
theorem munteanuNistorConeCurve_axis_decomp {θ w : ℝ} (hsinθ : 0 < Real.sin θ)
    (hcosw : 0 < Real.cos w) (hcosθ : Real.cos θ ≠ 0) :
    let γ := munteanuNistorConeCurve θ w
    let φ := Real.arccos (Real.sin θ * Real.sin w)
    IsGeneralHelixForFieldOn γ (fun _ ↦ transKillingZ) (Ioi 0) φ ∧
      (∀ s ∈ Ioi (0 : ℝ), ⟪principalNormal γ s, transKillingZ⟫ = 0) ∧
      ∃ ε ∈ ({-1, 1} : Set ℝ), ∀ s ∈ Ioi (0 : ℝ),
        transKillingZ = Real.cos φ • curveTangent γ s + (ε * Real.sin φ) • curveBinormal γ s := by
  intro γ φ
  obtain ⟨hcd_Ioi, hd1', hd2'⟩ := munteanuNistorConeCurve_derivs hsinθ hcosw
  obtain ⟨hang_all, _, _, _⟩ := munteanuNistorConeCurve_properties hsinθ hcosw hcosθ
  let A : ℝ := Real.sin θ * Real.cos w
  let B : ℝ := Real.sin θ * Real.sin w
  let c : ℝ := Real.cos θ / A
  let ψ : ℝ → ℝ := fun t ↦ c * Real.log t
  have hA : 0 < A := mul_pos hsinθ hcosw
  have hB_sq : B ^ 2 < 1 := by
    have h1 : Real.sin w ^ 2 ≤ 1 := Real.sin_sq_le_one w
    have h2 : Real.sin θ ^ 2 < 1 := by
      nlinarith [Real.sin_sq_add_cos_sq θ, sq_pos_of_ne_zero hcosθ]
    dsimp [B]; nlinarith [sq_nonneg (Real.sin θ)]
  have hcosφ : Real.cos φ = B := Real.cos_arccos (by nlinarith) (by nlinarith)
  have hsinφ_pos : 0 < Real.sin φ := by
    rw [Real.sin_arccos]; exact Real.sqrt_pos.mpr (by linarith)
  have hT_dot : ∀ s ∈ Ioi (0 : ℝ), ⟪deriv γ s, transKillingZ⟫ = Real.cos φ := fun s hs ↦ by
    rw [hd1' s hs, transKillingZ_def, cylVec, inner_toLp_vec3, hcosφ]
    dsimp [B]; ring
  have hhel : IsGeneralHelixForFieldOn γ (fun _ ↦ transKillingZ) (Ioi 0) φ :=
    ⟨hcd_Ioi, fun s hs ↦ (hang_all s hs).1, ⟨1, zero_le_one, fun _ _ ↦ norm_transKillingZ⟩,
      fun s hs ↦ by rw [norm_transKillingZ, one_mul, hT_dot s hs]⟩
  have hκ_pos : ∀ s ∈ Ioi (0 : ℝ), 0 < frenetCurvature γ s := fun s hs ↦ by
    rw [frenetCurvature_of_unitSpeed
      ((hcd_Ioi.of_le (by norm_num)).contDiffAt (isOpen_Ioi.mem_nhds hs))
      (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hs) fun _ ht ↦ (hang_all _ ht).1)]
    refine norm_pos_iff.mpr fun h0 ↦ ?_
    have hsq : ‖deriv (deriv γ) s‖ ^ 2 = 0 := by rw [h0, norm_zero, zero_pow two_ne_zero]
    rw [hd2' s hs, norm_sq_cylVec] at hsq
    have hpos : 0 < (Real.cos θ / s) ^ 2 := sq_pos_of_ne_zero (div_ne_zero hcosθ hs.ne')
    nlinarith [sq_nonneg (-(Real.cos θ * c / s))]
  have hN_dot : ∀ s ∈ Ioi (0 : ℝ), ⟪principalNormal γ s, transKillingZ⟫ = 0 := fun s hs ↦ by
    obtain ⟨hregs, _⟩ := frenetCurvature_pos_iff.mp (hκ_pos s hs)
    have hTs := hasDerivAt_curveTangent
      ((hcd_Ioi.contDiffAt (isOpen_Ioi.mem_nhds hs)).of_le (by norm_num)) hregs
    have hin : HasDerivAt (fun q ↦ ⟪curveTangent γ q, transKillingZ⟫)
        ((‖deriv γ s‖ * frenetCurvature γ s) * ⟪principalNormal γ s, transKillingZ⟫) s := by
      simpa [real_inner_smul_left] using hTs.inner ℝ (hasDerivAt_const s transKillingZ)
    have hconst : ∀ q ∈ Ioi (0 : ℝ), ⟪curveTangent γ q, transKillingZ⟫ = Real.cos φ :=
      fun q hq ↦ by
        rw [curveTangent_def, (hang_all q hq).1, inv_one, one_smul, hT_dot q hq]
    have h0 := hin.unique ((hasDerivAt_const s (Real.cos φ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hs) hconst))
    exact (mul_eq_zero.mp h0).resolve_left
      (mul_pos (norm_pos_iff.mpr hregs) (hκ_pos s hs)).ne'
  refine ⟨hhel, hN_dot, if 0 < Real.cos θ then 1 else -1, by split_ifs <;> simp, fun s hs ↦ ?_⟩
  obtain ⟨hregs, haccs⟩ := frenetCurvature_pos_iff.mp (hκ_pos s hs)
  let b := frenetOrthonormalBasis hregs haccs
  have hT_eq : curveTangent γ s = deriv γ s := by
    rw [curveTangent_def, (hang_all s hs).1, inv_one, one_smul]
  let d : ℝ := ⟪curveBinormal γ s, transKillingZ⟫
  have hT_inner : ⟪curveTangent γ s, transKillingZ⟫ = Real.cos φ := by rw [hT_eq, hT_dot s hs]
  have hdecomp : transKillingZ =
      Real.cos φ • curveTangent γ s + d • curveBinormal γ s := by
    have hsum := (b.sum_repr' transKillingZ).symm
    rw [Fin.sum_univ_three] at hsum
    simp only [b, frenetOrthonormalBasis_zero, frenetOrthonormalBasis_one,
      frenetOrthonormalBasis_two, hN_dot s hs, zero_smul, add_zero] at hsum
    rw [hT_inner] at hsum
    exact hsum
  have hd_sq : d ^ 2 = Real.sin φ ^ 2 := by
    have h1 : ‖transKillingZ‖ ^ 2 = 1 := by rw [norm_transKillingZ, one_pow]
    rw [← real_inner_self_eq_norm_sq, hdecomp] at h1
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      inner_curveTangent_curveBinormal, inner_curveBinormal_curveTangent,
      real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, sq_abs,
      norm_curveTangent hregs, norm_curveBinormal hregs haccs,
      mul_one, mul_zero, add_zero, zero_add] at h1
    linear_combination h1 - Real.sin_sq_add_cos_sq φ
  let W : ℝ³ := toLp 2 (ofLp (deriv γ s) ⨯₃ ofLp (deriv (deriv γ) s))
  have hW_ne : W ≠ 0 := (curveNormalAccel_ne_zero_iff_crossProduct_ne_zero hregs).mp haccs
  have hW_dot : ⟪W, transKillingZ⟫ = Real.cos θ * (A + Real.cos θ * c) / s := by
    have hW_cyl : W = cylVec (ψ s) (-B * (Real.cos θ / s)) (-B * (Real.cos θ * c / s))
        (A * (Real.cos θ / s) - Real.cos θ * (-(Real.cos θ * c / s))) := by
      dsimp [W, ψ, A, B, c]
      rw [← cross3_def, hd1' s hs, hd2' s hs, cross3_cylVec]
      congr 1 <;> ring
    rw [hW_cyl, transKillingZ_def, cylVec, inner_toLp_vec3]; ring
  have hd_val : d = ‖W‖⁻¹ * (Real.cos θ * (A + Real.cos θ * c) / s) := by
    dsimp [d]; rw [curveBinormal_eq_crossProduct_deriv γ s, real_inner_smul_left]
    change ‖W‖⁻¹ * ⟪W, transKillingZ⟫ = _; rw [hW_dot]
  have hW_inv_pos : 0 < ‖W‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hW_ne)
  have hAc_pos : 0 < A + Real.cos θ * c := by
    dsimp [c]; rw [mul_div_assoc', ← sq]; positivity
  have hs_pos : 0 < s := hs
  have hd_eq : d = (if 0 < Real.cos θ then 1 else -1) * Real.sin φ := by
    split_ifs with hpos
    · rw [one_mul]
      have hd_pos : 0 < d := by rw [hd_val]; positivity
      exact (sq_eq_sq₀ hd_pos.le hsinφ_pos.le).mp hd_sq
    · have hneg_pos : 0 < -Real.cos θ := neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hpos) hcosθ)
      have hnd_pos : 0 < -d := by
        rw [hd_val]
        have heq : -(‖W‖⁻¹ * (Real.cos θ * (A + Real.cos θ * c) / s)) =
            ‖W‖⁻¹ * ((-Real.cos θ) * (A + Real.cos θ * c) / s) := by ring
        rw [heq]; positivity
      have hnd_eq : -d = Real.sin φ :=
        (sq_eq_sq₀ hnd_pos.le hsinφ_pos.le).mp (by linear_combination hd_sq)
      linarith
  rwa [hd_eq] at hdecomp

/-- Counterexample at `(θ, w, s) = (π / 4, 0, 1)` showing that the formula
`cos φ T(s) + sin φ N(s) = ∂_z` printed in Example 1 (`helix-space-for-arxiv.tex:168`) does not
hold (the axis `∂_z` lies in the `T–B` plane rather than the `T–N` plane). -/
theorem erratum_example1_axis_normal_counterexample :
    let γ := munteanuNistorConeCurve (Real.pi / 4) 0
    let φ := Real.arccos (Real.sin (Real.pi / 4) * Real.sin 0)
    Real.cos φ • curveTangent γ 1 + Real.sin φ • principalNormal γ 1 ≠ transKillingZ := by
  intro γ φ h
  have hφ : φ = Real.pi / 2 := by simp [φ]
  rw [hφ, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul, one_smul, zero_add] at h
  have hsinθ : 0 < Real.sin (Real.pi / 4) := by rw [Real.sin_pi_div_four]; positivity
  have hcosw : 0 < Real.cos 0 := by simp
  have hcosθ : Real.cos (Real.pi / 4) ≠ 0 := by rw [Real.cos_pi_div_four]; positivity
  have hN := (munteanuNistorConeCurve_axis_decomp hsinθ hcosw hcosθ).2.1 1 zero_lt_one
  rw [h, real_inner_self_eq_norm_sq, norm_transKillingZ, one_pow] at hN
  norm_num at hN

/-- Example 2 (`munteanuNistorSphereCurve θ`) fails the Lancret relation and is not a generalized
helix on `(0, π)` whenever `0 < sin θ` and `cos θ ≠ 0`. -/
theorem not_isGeneralizedHelixOn_munteanuNistorSphereCurve {θ : ℝ}
    (hsinθ : 0 < Real.sin θ) (hcosθ : Real.cos θ ≠ 0) :
    ¬ IsGeneralizedHelixOn (munteanuNistorSphereCurve θ) (Ioo 0 Real.pi) := by
  have hprop := munteanuNistorSphereCurve_properties hsinθ
  have hsinθ_lt : Real.sin θ ^ 2 < 1 := by
    nlinarith [Real.sin_sq_add_cos_sq θ, sq_pos_of_ne_zero hcosθ]
  have hκ_pos : ∀ s ∈ Ioo (0 : ℝ) Real.pi,
      0 < frenetCurvature (munteanuNistorSphereCurve θ) s := fun s hs ↦ by
    rw [(hprop s hs).2.2.1]
    have hrad : 0 < 1 - Real.sin θ ^ 2 * Real.cos s ^ 2 := by
      nlinarith [Real.cos_sq_le_one s, sq_nonneg (Real.sin θ)]
    exact div_pos (Real.sqrt_pos.mpr hrad)
      (mul_pos hsinθ (Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2))
  intro hhel
  obtain ⟨r, hr⟩ := (isGeneralizedHelixOn_Ioo_iff_torsion_div_curvature_const Real.pi_pos
    (contDiffOn_munteanuNistorSphereCurve θ) hκ_pos).mp hhel
  have hratio_sq : ∀ s ∈ Ioo (0 : ℝ) Real.pi,
      (frenetTorsion (munteanuNistorSphereCurve θ) s /
        frenetCurvature (munteanuNistorSphereCurve θ) s) ^ 2 =
        (Real.cos θ ^ 2 * Real.sin θ ^ 2) * Real.sin s ^ 2 /
          (1 - Real.sin θ ^ 2 * Real.cos s ^ 2) ^ 3 := fun s hs ↦ by
    have hrad : 0 < 1 - Real.sin θ ^ 2 * Real.cos s ^ 2 := by
      nlinarith [Real.cos_sq_le_one s, sq_nonneg (Real.sin θ)]
    rw [(hprop s hs).2.2.1, (hprop s hs).2.2.2]
    field_simp [hrad.ne', (Real.sqrt_pos.mpr hrad).ne', hsinθ.ne',
      (Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2).ne']
    exact (Real.sq_sqrt hrad.le).symm
  have hs1 : Real.pi / 4 ∈ Ioo (0 : ℝ) Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hs2 : Real.pi / 2 ∈ Ioo (0 : ℝ) Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hs3 : Real.pi / 3 ∈ Ioo (0 : ℝ) Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
  let a : ℝ := 1 - Real.sin θ ^ 2 / 2
  let b : ℝ := 1 - Real.sin θ ^ 2 / 4
  have ha_pos : 0 < a := by dsimp [a]; linarith
  have hb_pos : 0 < b := by dsimp [b]; linarith
  have hK_ne : Real.cos θ ^ 2 * Real.sin θ ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hcosθ) (pow_ne_zero 2 hsinθ.ne')
  have hcos4 : Real.cos (Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hsin4 : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hcos3 : Real.cos (Real.pi / 3) ^ 2 = 1 / 4 := by
    rw [Real.cos_pi_div_three]; norm_num
  have hsin3 : Real.sin (Real.pi / 3) ^ 2 = 3 / 4 := by
    rw [Real.sin_pi_div_three, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h12 := congrArg (· ^ 2) ((hr (Real.pi / 4) hs1).trans (hr (Real.pi / 2) hs2).symm)
  rw [hratio_sq _ hs1, hratio_sq _ hs2, hcos4, hsin4, Real.cos_pi_div_two,
    Real.sin_pi_div_two] at h12
  have ha_eq : 1 - Real.sin θ ^ 2 * (1 / 2) = a := by dsimp [a]; ring
  rw [ha_eq] at h12
  have ha3 : a ^ 3 = 1 / 2 := by field_simp [hK_ne, ha_pos.ne'] at h12; linarith
  have h32 := congrArg (· ^ 2) ((hr (Real.pi / 3) hs3).trans (hr (Real.pi / 2) hs2).symm)
  rw [hratio_sq _ hs3, hratio_sq _ hs2, hcos3, hsin3, Real.cos_pi_div_two,
    Real.sin_pi_div_two] at h32
  have hb_eq : 1 - Real.sin θ ^ 2 * (1 / 4) = b := by dsimp [b]; ring
  rw [hb_eq] at h32
  have hb3 : b ^ 3 = 3 / 4 := by field_simp [hK_ne, hb_pos.ne'] at h32; linarith
  have hab : 2 * b = a + 1 := by dsimp [a, b]; ring
  have h8 : (2 * b) ^ 3 = 6 := by linear_combination 8 * hb3
  rw [hab] at h8
  have h1 : a ^ 2 + a = 3 / 2 := by linear_combination (h8 - ha3) / 3
  have ha : a = 4 / 5 := by linear_combination (ha3 + (1 - a) * h1) * (2 / 5)
  rw [ha] at ha3; norm_num at ha3

/-- Unconditional non-degenerate witnesses for `\eqref{gg}`, Example 1 (`munteanuNistorConeCurve`),
and Example 2 (`munteanuNistorSphereCurve`):
1. The integral Munteanu–Nistor curve (`\eqref{gg}`) for $\omega(t) = t$ on $(0, 2)$ with
   $s_0 = 1$, $r_0 = 2$, and $\theta = \pi/4$ has strictly positive radius $r(s) > 0$, unit speed,
   and constant angle $\pi/4$ with $W = -y\,\partial_x + x\,\partial_y$.
2. Example 1 at $(\theta, w) = (\pi/4, \pi/4)$ lies on the cone $x^2 + y^2 = \cot^2(\pi/4)\,z^2$,
   has strictly positive curvature and nonzero torsion at $s = 1$, is a classical generalized helix
   (`IsGeneralizedHelixOn`) and general helix for $\partial_z$, and is not a general helix for $W$
   at any angle.
3. Example 2 at $\theta = \pi/4$ lies on the sphere of radius $|\sin(\pi/4)| = \sqrt{2}/2 > 0$,
   has unit speed and constant angle $\pi/4$ with $W$ on $(0, \pi)$, has strictly positive
   curvature and nonzero torsion at $s = \pi/2$, and fails the Lancret relation
   (`¬ IsGeneralizedHelixOn`). -/
theorem exists_nondegenerate_munteanuNistor_examples :
    (let r : ℝ → ℝ := fun s ↦ 2 + Real.sin (Real.pi / 4) * ∫ t in (1 : ℝ)..s, Real.cos t
     let z : ℝ → ℝ := fun s ↦ Real.sin (Real.pi / 4) * ∫ t in (1 : ℝ)..s, Real.sin t
     let φ : ℝ → ℝ := fun s ↦ Real.cos (Real.pi / 4) * ∫ t in (1 : ℝ)..s, (r t)⁻¹
     ∀ s ∈ Ioo (0 : ℝ) 2,
       0 < r s ∧
       ‖deriv (munteanuNistorCurve r z φ) s‖ = 1 ∧
       ⟪deriv (munteanuNistorCurve r z φ) s,
         rotKillingZ (munteanuNistorCurve r z φ s)⟫ =
         ‖rotKillingZ (munteanuNistorCurve r z φ s)‖ * Real.cos (Real.pi / 4)) ∧
    (let γ₁ := munteanuNistorConeCurve (Real.pi / 4) (Real.pi / 4)
     (∀ s : ℝ, Real.sin (Real.pi / 4) ^ 2 * ((γ₁ s).ofLp 0 ^ 2 + (γ₁ s).ofLp 1 ^ 2) =
       Real.cos (Real.pi / 4) ^ 2 * (γ₁ s).ofLp 2 ^ 2) ∧
     0 < frenetCurvature γ₁ 1 ∧ frenetTorsion γ₁ 1 ≠ 0 ∧
     IsGeneralizedHelixOn γ₁ (Ioi 0) ∧
     IsGeneralHelixForFieldOn γ₁ (fun _ ↦ transKillingZ) (Ioi 0)
       (Real.arccos (Real.sin (Real.pi / 4) * Real.sin (Real.pi / 4))) ∧
     ∀ θ' : ℝ, ¬ IsGeneralHelixForFieldOn γ₁ rotKillingZ (Ioi 0) θ') ∧
    (let γ₂ := munteanuNistorSphereCurve (Real.pi / 4)
     0 < |Real.sin (Real.pi / 4)| ∧
     (∀ s : ℝ, ‖γ₂ s‖ = |Real.sin (Real.pi / 4)|) ∧
     (∀ s ∈ Ioo (0 : ℝ) Real.pi,
       ‖deriv γ₂ s‖ = 1 ∧
       ⟪deriv γ₂ s, rotKillingZ (γ₂ s)⟫ = ‖rotKillingZ (γ₂ s)‖ * Real.cos (Real.pi / 4)) ∧
     0 < frenetCurvature γ₂ (Real.pi / 2) ∧ frenetTorsion γ₂ (Real.pi / 2) ≠ 0 ∧
     ¬ IsGeneralizedHelixOn γ₂ (Ioo 0 Real.pi)) := by
  have hsin : 0 < Real.sin (Real.pi / 4) := by rw [Real.sin_pi_div_four]; positivity
  have hcos : 0 < Real.cos (Real.pi / 4) := by rw [Real.cos_pi_div_four]; positivity
  have hcos_ne : Real.cos (Real.pi / 4) ≠ 0 := hcos.ne'
  refine ⟨?_, ?_, ?_⟩
  · intro r z φ s hs
    have hr_pos : ∀ t ∈ Ioo (0 : ℝ) 2, 0 < r t := fun t _ ↦ by
      dsimp only [r]
      have hint : ∫ u in (1 : ℝ)..t, Real.cos u = Real.sin t - Real.sin 1 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ Real.hasDerivAt_sin u)
          (Real.continuous_cos.intervalIntegrable 1 t)
      rw [hint, Real.sin_pi_div_four]
      have h1 : -1 ≤ Real.sin t := Real.neg_one_le_sin t
      have h2 : Real.sin 1 ≤ 1 := Real.sin_le_one 1
      have hsqrt0 : 0 ≤ √2 := Real.sqrt_nonneg 2
      have hsqrt : √2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
      nlinarith
    have hprop := munteanuNistorCurve_integral_unitSpeed_and_constAngle
      (⟨zero_lt_one, one_lt_two⟩ : (1 : ℝ) ∈ Ioo 0 2) continuous_id.continuousOn hr_pos s hs
    exact ⟨hr_pos s hs, hprop.1, hprop.2.2⟩
  · dsimp only
    have hcone := munteanuNistorConeCurve_properties hsin hcos hcos_ne
    have hκ1 : 0 < frenetCurvature (munteanuNistorConeCurve (Real.pi / 4) (Real.pi / 4)) 1 := by
      rw [(hcone.2.1 1 zero_lt_one).1]
      have h2pi : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
      have hsin_inv : (Real.sin (Real.pi / 4))⁻¹ ^ 2 = 2 := by
        rw [Real.sin_pi_div_four, inv_div, div_pow, Real.sq_sqrt zero_le_two]; norm_num
      rw [h2pi, Real.cos_pi_div_two, hsin_inv]
      have hrad : (0 : ℝ) < 4 * 2 - 2 * 0 * Real.sin (Real.pi / 4) ^ 2 + 0 - 5 := by norm_num
      exact div_pos (Real.sqrt_pos.mpr hrad) (mul_pos (mul_pos two_pos one_pos) hcos)
    have hτ1 : frenetTorsion (munteanuNistorConeCurve (Real.pi / 4) (Real.pi / 4)) 1 ≠ 0 := by
      rw [(hcone.2.1 1 zero_lt_one).2, Real.tan_pi_div_four, mul_one, div_one]
      exact hcos_ne
    exact ⟨munteanuNistorConeCurve_mem_cone (Real.pi / 4) (Real.pi / 4), hκ1, hτ1,
      hcone.2.2.1, (munteanuNistorConeCurve_axis_decomp hsin hcos hcos_ne).1,
      not_isGeneralHelixForFieldOn_munteanuNistorConeCurve_all hsin hcos⟩
  · dsimp only
    have hsph := munteanuNistorSphereCurve_properties hsin
    have hs2 : Real.pi / 2 ∈ Ioo (0 : ℝ) Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
    have hκ2 : 0 < frenetCurvature (munteanuNistorSphereCurve (Real.pi / 4)) (Real.pi / 2) := by
      rw [(hsph (Real.pi / 2) hs2).2.2.1, Real.cos_pi_div_two, Real.sin_pi_div_two]
      norm_num
    have hτ2 : frenetTorsion (munteanuNistorSphereCurve (Real.pi / 4)) (Real.pi / 2) ≠ 0 := by
      rw [(hsph (Real.pi / 2) hs2).2.2.2, Real.cos_pi_div_two]
      norm_num
    exact ⟨abs_pos.mpr hsin.ne', munteanuNistorSphereCurve_mem_sphere (Real.pi / 4),
      fun s hs ↦ ⟨(hsph s hs).1, (hsph s hs).2.1⟩, hκ2, hτ2,
      not_isGeneralizedHelixOn_munteanuNistorSphereCurve_pi_div_four⟩

end Papers.arxiv_2507_12861
