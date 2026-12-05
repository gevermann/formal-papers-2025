module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Remizov, "A Note on the Legendre
   Transformation", arXiv:2512.22943 (v3), https://arxiv.org/abs/2512.22943v3. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.PlanarCurve
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.OpenPartialHomeomorph.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Planar Curves, Regular and Singular Points, and Higher-Order Cusps

Formalization of Section 1 of Alexey Remizov, *A Note on the Legendre Transformation*
(`arXiv:2512.22943v3`, `Legendre.tex`, lines 83–127), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2512_22943.planarCurve`,
  `Papers.arxiv_2512_22943.planarSignedCurvature_planarCurve`.
- `Papers.arxiv_2512_22943.IsRegularAt`, `Papers.arxiv_2512_22943.IsSingularAt`,
  `Papers.arxiv_2512_22943.IsRegularCurve`,
  `Papers.arxiv_2512_22943.exists_local_diffeo_to_tangent_of_isRegularAt`,
  `Papers.arxiv_2512_22943.not_exists_local_diffeo_to_line_semicubicCusp`.
- `Papers.arxiv_2512_22943.HasCuspOrderAt`, `Papers.arxiv_2512_22943.IsSemicubicCuspAt`,
  `Papers.arxiv_2512_22943.hasCuspOrderAt_planarCurve_iff`,
  `Papers.arxiv_2512_22943.isSingularAt_of_hasCuspOrderAt`.

## Source correspondence

- `arXiv:2512.22943v3` (`Legendre.tex`, Section 1, lines 83–127): Eq. `\eqref{E1}` &
  `\eqref{E-9Oct2021}` (`planarCurve`, `IsRegularAt`, `IsSingularAt`,
  `exists_local_diffeo_to_tangent_of_isRegularAt`, `not_exists_local_diffeo_to_line_semicubicCusp`)
  and Example 1, Eq. `\eqref{ide-29}` & Fig. 1 `\label{pic-ide7}` (`HasCuspOrderAt`,
  `IsSemicubicCuspAt`, `isSingularAt_of_hasCuspOrderAt`). See also `CuspFormalNormalForms.lean`,
  `CuspAnalyticNormalForms.lean`, and `CuspObstruction.lean` for the formal and real-analytic
  normal forms (`n = 2, 3`) and smooth obstruction (`n ≥ 4`).

## Formalization Notes

None in Section 1.
-/

public section

noncomputable section

open Filter Topology
open scoped Asymptotics ContDiff InnerProductSpace Real

namespace Papers.arxiv_2512_22943

/-! ### Section 1: Parametrized Planar Curves and Signed Curvature Bridge -/

/-- Canonical planar curve `t ↦ !₂[φ t, ψ t]` in `EuclideanSpace ℝ (Fin 2)`. -/
def planarCurve (φ ψ : ℝ → ℝ) : ℝ → EuclideanSpace ℝ (Fin 2) :=
  fun t ↦ !₂[φ t, ψ t]

/-- Definitional unfolding of `planarCurve`. -/
theorem planarCurve_def (φ ψ : ℝ → ℝ) :
    planarCurve φ ψ = fun t ↦ !₂[φ t, ψ t] := by rfl

@[simp, grind =]
theorem planarCurve_apply_zero (φ ψ : ℝ → ℝ) (t : ℝ) : planarCurve φ ψ t 0 = φ t := by rfl

@[simp, grind =]
theorem planarCurve_apply_one (φ ψ : ℝ → ℝ) (t : ℝ) : planarCurve φ ψ t 1 = ψ t := by rfl

/-- Derivative rule for a parametrized planar curve `planarCurve φ ψ`. -/
theorem hasDerivAt_planarCurve {φ ψ : ℝ → ℝ} {φ' ψ' t : ℝ}
    (hφ : HasDerivAt φ φ' t) (hψ : HasDerivAt ψ ψ' t) :
    HasDerivAt (planarCurve φ ψ) !₂[φ', ψ'] t := by
  have hfun : planarCurve φ ψ = fun s ↦
      φ s • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        ψ s • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext s i; fin_cases i <;> simp [planarCurve_def, EuclideanSpace.basisFun_apply]
  have hval : !₂[φ', ψ'] =
      φ' • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        ψ' • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
  rw [hfun, hval]; exact (hφ.smul_const _).add (hψ.smul_const _)

/-- Differentiability of `planarCurve φ ψ` at `t` reduces to both coordinate functions. -/
theorem differentiableAt_planarCurve_iff {φ ψ : ℝ → ℝ} {t : ℝ} :
    DifferentiableAt ℝ (planarCurve φ ψ) t ↔
      DifferentiableAt ℝ φ t ∧ DifferentiableAt ℝ ψ t := by
  rw [differentiableAt_piLp (p := 2)]; simp [Fin.forall_fin_two, planarCurve_def]

/-- Velocity formula `deriv (planarCurve φ ψ) t = !₂[deriv φ t, deriv ψ t]`. -/
theorem deriv_planarCurve {φ ψ : ℝ → ℝ} {t : ℝ}
    (hφ : DifferentiableAt ℝ φ t) (hψ : DifferentiableAt ℝ ψ t) :
    deriv (planarCurve φ ψ) t = !₂[deriv φ t, deriv ψ t] :=
  (hasDerivAt_planarCurve hφ.hasDerivAt hψ.hasDerivAt).deriv

/-- `ContDiffAt` characterization for `planarCurve φ ψ`. -/
theorem contDiffAt_planarCurve_iff {φ ψ : ℝ → ℝ} {n : ℕ∞ω} {t : ℝ} :
    ContDiffAt ℝ n (planarCurve φ ψ) t ↔ ContDiffAt ℝ n φ t ∧ ContDiffAt ℝ n ψ t := by
  rw [contDiffAt_piLp (p := 2)]; simp [Fin.forall_fin_two, planarCurve_def]

/-- `ContDiffOn` characterization for `planarCurve φ ψ`. -/
theorem contDiffOn_planarCurve_iff {φ ψ : ℝ → ℝ} {n : ℕ∞ω} {s : Set ℝ} :
    ContDiffOn ℝ n (planarCurve φ ψ) s ↔ ContDiffOn ℝ n φ s ∧ ContDiffOn ℝ n ψ s := by
  rw [contDiffOn_piLp (p := 2)]; simp [Fin.forall_fin_two, planarCurve_def]

private lemma norm_fin2_sq (v : EuclideanSpace ℝ (Fin 2)) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma norm_fin2_cube (a b : ℝ) : ‖!₂[a, b]‖ ^ 3 = (a ^ 2 + b ^ 2) ^ (3 / 2 : ℝ) := by
  rw [← Real.sqrt_sq (norm_nonneg !₂[a, b]), norm_fin2_sq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num

private lemma deriv_and_second_deriv_eq_zero_of_not_ev_diff {f : ℝ → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hf' : DifferentiableAt ℝ (deriv f) t)
    (hnev : ¬ ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ f s) :
    deriv f t = 0 ∧ deriv (deriv f) t = 0 := by
  have hfreq : ∃ᶠ s in 𝓝[≠] t, deriv f s = 0 := by
    refine Filter.Frequently.mono ?_ fun _ hs ↦ deriv_zero_of_not_differentiableAt hs
    rw [Filter.Frequently, eventually_nhdsWithin_iff]; intro hev; apply hnev
    filter_upwards [hev] with s hs
    exact if hst : s = t then hst ▸ hf else by_contra (hs hst)
  have hft : deriv f t = 0 := by
    by_contra hne
    exact hfreq ((hf'.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_ne hne)
  refine ⟨hft, by_contra fun hne ↦ ?_⟩
  exact (hfreq.mono fun s hs ↦ by simp [slope_def_field, hs, hft])
    ((hasDerivAt_iff_tendsto_slope.mp hf'.hasDerivAt).eventually_ne hne)

private lemma planarCross_planarCurve_eq_zero_of_not_ev_diff {φ ψ : ℝ → ℝ} {t : ℝ}
    (hφ : DifferentiableAt ℝ φ t) (hψ : DifferentiableAt ℝ ψ t)
    (hnot : (¬ ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ φ s) ∨
      (¬ ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ ψ s)) :
    EuclideanGeometry.planarCross (deriv (planarCurve φ ψ) t)
      (deriv (deriv (planarCurve φ ψ)) t) = 0 := by
  have hfreq : ∃ᶠ s in 𝓝[≠] t, deriv (planarCurve φ ψ) s = 0 := by
    rw [Filter.Frequently, eventually_nhdsWithin_iff]; intro hev
    have hevγ : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (planarCurve φ ψ) s := by
      filter_upwards [hev] with s hs
      exact if hst : s = t then hst ▸ differentiableAt_planarCurve_iff.mpr ⟨hφ, hψ⟩
        else by_contra fun hnd ↦ hs hst (deriv_zero_of_not_differentiableAt hnd)
    rcases hnot with h | h
    · exact h (hevγ.mono fun _ hs ↦ (differentiableAt_planarCurve_iff.mp hs).1)
    · exact h (hevγ.mono fun _ hs ↦ (differentiableAt_planarCurve_iff.mp hs).2)
  by_cases hd : DifferentiableAt ℝ (deriv (planarCurve φ ψ)) t
  · have h0 : deriv (planarCurve φ ψ) t = 0 := by
      by_contra hne
      exact hfreq ((hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_ne hne)
    rw [h0, EuclideanGeometry.planarCross_zero_left]
  · rw [deriv_zero_of_not_differentiableAt hd, EuclideanGeometry.planarCross_zero_right]

/-- Signed curvature formula for a coordinate-parametrized planar curve `planarCurve φ ψ`. -/
theorem planarSignedCurvature_planarCurve {φ ψ : ℝ → ℝ} {t : ℝ}
    (hφ : DifferentiableAt ℝ φ t) (hψ : DifferentiableAt ℝ ψ t)
    (hφ' : DifferentiableAt ℝ (deriv φ) t) (hψ' : DifferentiableAt ℝ (deriv ψ) t) :
    EuclideanGeometry.planarSignedCurvature (planarCurve φ ψ) t =
      (deriv φ t * deriv (deriv ψ) t - deriv ψ t * deriv (deriv φ) t) /
        (deriv φ t ^ 2 + deriv ψ t ^ 2) ^ (3 / 2 : ℝ) := by
  by_cases hφ_ev : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ φ s
  · by_cases hψ_ev : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ ψ s
    · have hev : deriv (planarCurve φ ψ) =ᶠ[𝓝 t] planarCurve (deriv φ) (deriv ψ) := by
        filter_upwards [hφ_ev, hψ_ev] with s hφs hψs; exact deriv_planarCurve hφs hψs
      rw [EuclideanGeometry.planarSignedCurvature_def, deriv_planarCurve hφ hψ,
        hev.deriv_eq, deriv_planarCurve hφ' hψ', EuclideanGeometry.planarCross_def, norm_fin2_cube]
      simp
    · obtain ⟨h0, h1⟩ := deriv_and_second_deriv_eq_zero_of_not_ev_diff hψ hψ' hψ_ev
      rw [EuclideanGeometry.planarSignedCurvature_def,
        planarCross_planarCurve_eq_zero_of_not_ev_diff hφ hψ (Or.inr hψ_ev), zero_div, h0, h1]
      simp
  · obtain ⟨h0, h1⟩ := deriv_and_second_deriv_eq_zero_of_not_ev_diff hφ hφ' hφ_ev
    rw [EuclideanGeometry.planarSignedCurvature_def,
      planarCross_planarCurve_eq_zero_of_not_ev_diff hφ hψ (Or.inl hφ_ev), zero_div, h0, h1]
    simp

/-! ### Section 2: Regular and Singular Points, Local Straightening, and Semicubic Obstruction -/

/-- A parameter `t₀` is a regular point of `γ` if `deriv γ t₀ ≠ 0`. -/
def IsRegularAt (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t₀ : ℝ) : Prop := deriv γ t₀ ≠ 0

/-- Definitional unfolding of `IsRegularAt`. -/
theorem isRegularAt_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t₀ : ℝ) :
    IsRegularAt γ t₀ = (deriv γ t₀ ≠ 0) := by rfl

@[simp, grind =]
theorem isRegularAt_iff (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t₀ : ℝ) :
    IsRegularAt γ t₀ ↔ deriv γ t₀ ≠ 0 := by rw [isRegularAt_def]

/-- A parameter `t₀` is a singular (critical) point of `γ` if `deriv γ t₀ = 0`. -/
def IsSingularAt (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t₀ : ℝ) : Prop := deriv γ t₀ = 0

/-- Definitional unfolding of `IsSingularAt`. -/
theorem isSingularAt_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t₀ : ℝ) :
    IsSingularAt γ t₀ = (deriv γ t₀ = 0) := by rfl

@[simp, grind =]
theorem isSingularAt_iff (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t₀ : ℝ) :
    IsSingularAt γ t₀ ↔ deriv γ t₀ = 0 := by rw [isSingularAt_def]

/-- A planar curve `γ` is regular if every parameter value is a regular point. -/
def IsRegularCurve (γ : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop := ∀ t, IsRegularAt γ t

/-- Definitional unfolding of `IsRegularCurve`. -/
theorem isRegularCurve_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsRegularCurve γ = (∀ t, IsRegularAt γ t) := by rfl

@[simp, grind =]
theorem isRegularCurve_iff (γ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsRegularCurve γ ↔ ∀ t, IsRegularAt γ t := by rw [isRegularCurve_def]

theorem isRegularAt_iff_not_isSingularAt (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t₀ : ℝ) :
    IsRegularAt γ t₀ ↔ ¬ IsSingularAt γ t₀ := by rw [isRegularAt_iff, isSingularAt_iff]

theorem isRegularAt_planarCurve_iff {φ ψ : ℝ → ℝ} {t₀ : ℝ}
    (hφ : DifferentiableAt ℝ φ t₀) (hψ : DifferentiableAt ℝ ψ t₀) :
    IsRegularAt (planarCurve φ ψ) t₀ ↔ deriv φ t₀ ≠ 0 ∨ deriv ψ t₀ ≠ 0 := by
  rw [isRegularAt_iff, deriv_planarCurve hφ hψ, ne_eq, PiLp.ext_iff]
  push Not; simp [Fin.exists_fin_two]

theorem isSingularAt_planarCurve_iff {φ ψ : ℝ → ℝ} {t₀ : ℝ}
    (hφ : DifferentiableAt ℝ φ t₀) (hψ : DifferentiableAt ℝ ψ t₀) :
    IsSingularAt (planarCurve φ ψ) t₀ ↔ deriv φ t₀ = 0 ∧ deriv ψ t₀ = 0 := by
  rw [isSingularAt_iff, deriv_planarCurve hφ hψ, PiLp.ext_iff]; simp [Fin.forall_fin_two]

private noncomputable def frameEquivOfNeZero {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let n := EuclideanGeometry.rot90 v
  let nv2 : ℝ := ‖v‖ ^ 2
  have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hnv2 : nv2 ≠ 0 := pow_ne_zero 2 hnv
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun h ↦ h 0 • v + h 1 • n
      invFun := fun w ↦ !₂[⟪v, w⟫_ℝ / nv2, ⟪n, w⟫_ℝ / nv2]
      map_add' := fun a b ↦ by simp only [PiLp.add_apply, add_smul]; abel
      map_smul' := fun c a ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]
      left_inv := fun h ↦ by
        have hnn : ⟪n, n⟫_ℝ = nv2 := by rw [real_inner_self_eq_norm_sq]; simp [n, nv2]
        ext i; fin_cases i
        · change (⟪v, h 0 • v + h 1 • n⟫_ℝ) / nv2 = h 0
          rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
            EuclideanGeometry.inner_self_rot90, real_inner_self_eq_norm_sq]
          change (h 0 * nv2 + h 1 * 0) / nv2 = h 0; field_simp [hnv2]; ring
        · change (⟪n, h 0 • v + h 1 • n⟫_ℝ) / nv2 = h 1
          rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
            EuclideanGeometry.inner_rot90_self, hnn]
          field_simp [hnv2]; ring
      right_inv := fun w ↦ by
        let u : EuclideanSpace ℝ (Fin 2) := ‖v‖⁻¹ • v
        have hdec := EuclideanGeometry.eq_inner_smul_add_rot90_of_norm_eq_one
          (by simp [u, norm_smul, inv_mul_cancel₀ hnv] : ‖u‖ = 1) w
        rw [show EuclideanGeometry.rot90 u = ‖v‖⁻¹ • n from EuclideanGeometry.rot90_smul _ _]
          at hdec
        conv_rhs => rw [hdec]
        simp only [u, real_inner_smul_right, smul_smul]
        rw [real_inner_comm w v, real_inner_comm w n]; dsimp [nv2]
        congr 1 <;> congr 1 <;> field_simp [hnv] }

private lemma frameEquivOfNeZero_apply {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0)
    (h : EuclideanSpace ℝ (Fin 2)) :
    frameEquivOfNeZero hv h = h 0 • v + h 1 • EuclideanGeometry.rot90 v := by rfl

private lemma exists_local_diffeo_to_tangent_on {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t₀ : ℝ}
    {m : ℕ∞ω} (hm : 1 ≤ m) {u : Set ℝ} (hu : u ∈ 𝓝 t₀) (hγ : ContDiffOn ℝ m γ u)
    (hreg : IsRegularAt γ t₀) :
    ∃ Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)),
      γ t₀ ∈ Φ.source ∧ ContDiffOn ℝ m Φ Φ.source ∧ ContDiffOn ℝ m Φ.symm Φ.target ∧
      ∀ᶠ t in 𝓝 t₀, Φ (γ t) = γ t₀ + (t - t₀) • deriv γ t₀ := by
  set v := deriv γ t₀
  set L := frameEquivOfNeZero ((isRegularAt_iff γ t₀).mp hreg)
  set Ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ γ (t₀ + p 0) + p 1 • EuclideanGeometry.rot90 v
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  let U₀ : Set (EuclideanSpace ℝ (Fin 2)) := (fun p ↦ t₀ + p 0) ⁻¹' interior u
  have hU₀_open : IsOpen U₀ := isOpen_interior.preimage (continuous_const.add p₀.continuous)
  have h0_mem_U₀ : (0 : EuclideanSpace ℝ (Fin 2)) ∈ U₀ := by
    simp [U₀, mem_interior_iff_mem_nhds.mpr hu]
  have hΨ_on : ContDiffOn ℝ m Ψ U₀ :=
    ((hγ.mono interior_subset).comp (contDiffOn_const.add p₀.contDiff.contDiffOn)
      fun _ hp ↦ hp).add (p₁.contDiff.smul contDiff_const).contDiffOn
  have hΨ_at1 : ContDiffAt ℝ 1 Ψ 0 :=
    (hΨ_on.contDiffAt (hU₀_open.mem_nhds h0_mem_U₀)).of_le hm
  have hΨ_deriv0 : HasFDerivAt Ψ (L : EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin 2)) 0 := by
    have hγ_d : HasDerivAt γ v (t₀ + (0 : EuclideanSpace ℝ (Fin 2)) 0) := by
      simp only [PiLp.zero_apply, add_zero]
      exact (((hγ.contDiffAt hu).of_le hm).differentiableAt (by simp)).hasDerivAt
    refine ((hγ_d.hasFDerivAt.comp 0 (p₀.hasFDerivAt.const_add t₀)).add
      (p₁.smulRight (EuclideanGeometry.rot90 v)).hasFDerivAt).congr_fderiv
        (ContinuousLinearMap.ext fun h ↦ by simp [L, frameEquivOfNeZero_apply, p₀, p₁, v])
  have hinv0 : (fderiv ℝ Ψ 0).IsInvertible := ⟨L, hΨ_deriv0.fderiv.symm⟩
  have hdiff_ev : ∀ᶠ p in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)),
      DifferentiableAt ℝ Ψ p ∧ (fderiv ℝ Ψ p).IsInvertible :=
    ((hΨ_at1.eventually (by norm_num)).mono fun _ hp ↦ hp.differentiableAt (by simp)).and
      ((hΨ_at1.fderiv_right (m := 0) (by norm_num)).continuousAt.eventually hinv0.eventually_nhds)
  obtain ⟨U₁, hU₁_sub, hU₁_open, h0_mem_U₁⟩ :=
    mem_nhds_iff.mp (Filter.inter_mem (hU₀_open.mem_nhds h0_mem_U₀) hdiff_ev)
  let e₀ := hΨ_at1.toOpenPartialHomeomorph Ψ hΨ_deriv0 (by simp)
  let e := e₀.restrOpen U₁ hU₁_open
  have h0_mem_e : (0 : EuclideanSpace ℝ (Fin 2)) ∈ e.source :=
    ⟨hΨ_at1.mem_toOpenPartialHomeomorph_source hΨ_deriv0 (by simp), h0_mem_U₁⟩
  have he_on : ContDiffOn ℝ m e e.source := by
    dsimp only [e]
    rw [e₀.restrOpen_source U₁ hU₁_open]
    refine (hΨ_on.mono fun p hp ↦ ?_).congr fun _ _ ↦ rfl
    exact (hU₁_sub hp.2).1
  have he_symm_on : ContDiffOn ℝ m e.symm e.target := by
    rw [e.open_target.contDiffOn_iff]; intro y hy
    have hmem_src : e.symm y ∈ e.source := e.map_target hy
    rw [e₀.restrOpen_source U₁ hU₁_open] at hmem_src
    obtain ⟨_, hdiff_y, e_loc, he_loc⟩ := hU₁_sub hmem_src.2
    have he_fd : HasFDerivAt e (e_loc : EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin 2)) (e.symm y) := he_loc ▸ hdiff_y.hasFDerivAt
    exact e.contDiffAt_symm hy he_fd (he_on.contDiffAt (e.open_source.mem_nhds (e.map_target hy)))
  let A : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun p ↦ γ t₀ + L p, invFun := fun p ↦ L.symm (p - γ t₀),
      left_inv := fun p ↦ by simp, right_inv := fun p ↦ by simp,
      continuous_toFun := continuous_const.add L.continuous,
      continuous_invFun := L.symm.continuous.comp (continuous_id.sub continuous_const) }
  refine ⟨e.symm.trans A.toOpenPartialHomeomorph, ?_, ?_, ?_, ?_⟩
  · have hΨ0 : e 0 = γ t₀ := by simp [e, e₀, Ψ]
    change γ t₀ ∈ e.target ∩ e.symm ⁻¹' Set.univ
    rw [← hΨ0]; exact ⟨e.map_source h0_mem_e, Set.mem_univ _⟩
  · exact (contDiff_const.add L.toContinuousLinearMap.contDiff).comp_contDiffOn
      (he_symm_on.mono Set.inter_subset_left)
  · exact he_on.comp (L.symm.toContinuousLinearMap.contDiff.comp
      (contDiff_id.sub contDiff_const)).contDiffOn fun _ hz ↦ hz.2
  · have hcont_line : Continuous (fun t : ℝ ↦ !₂[t - t₀, 0]) := by
      rw [show (fun t : ℝ ↦ !₂[t - t₀, (0 : ℝ)]) =
          fun t ↦ (t - t₀) • EuclideanSpace.basisFun (Fin 2) ℝ 0 from funext fun t ↦ by
        ext i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]]
      exact (continuous_id.sub continuous_const).smul continuous_const
    have hev_mem : ∀ᶠ t in 𝓝 t₀, !₂[t - t₀, (0 : ℝ)] ∈ e.source :=
      hcont_line.continuousAt.tendsto.eventually (by
        rw [show !₂[t₀ - t₀, (0 : ℝ)] = 0 by ext i; fin_cases i <;> simp]
        exact e.open_source.mem_nhds h0_mem_e)
    filter_upwards [hev_mem] with t ht
    have hsymm : e.symm (γ t) = !₂[t - t₀, 0] := by
      rw [show γ t = e !₂[t - t₀, 0] by change γ t = Ψ !₂[t - t₀, 0]; simp [Ψ]]
      exact e.left_inv ht
    change γ t₀ + L (e.symm (γ t)) = γ t₀ + (t - t₀) • v
    dsimp [L]; rw [hsymm, frameEquivOfNeZero_apply]; simp [v]

/-- In a neighborhood of a regular point of a smooth planar curve, there exists a local `C^∞`
diffeomorphism mapping the curve onto its tangent line. -/
theorem exists_local_diffeo_to_tangent_of_isRegularAt {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {t₀ : ℝ} {u : Set ℝ} (hu : u ∈ 𝓝 t₀) (hγ : ContDiffOn ℝ ∞ γ u)
    (hreg : IsRegularAt γ t₀) :
    ∃ Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)),
      γ t₀ ∈ Φ.source ∧ ContDiffOn ℝ ∞ Φ Φ.source ∧ ContDiffOn ℝ ∞ Φ.symm Φ.target ∧
      ∀ᶠ t in 𝓝 t₀, Φ (γ t) = γ t₀ + (t - t₀) • deriv γ t₀ :=
  exists_local_diffeo_to_tangent_on (by simp) hu hγ hreg

/-- Finite-regularity version of `exists_local_diffeo_to_tangent_of_isRegularAt` requiring only
`ContDiffAt ℝ n γ t₀` for positive `n`. -/
theorem exists_local_diffeo_to_tangent_of_isRegularAt_nat {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {t₀ : ℝ} {n : ℕ} (hn : n ≠ 0) (hγ : ContDiffAt ℝ n γ t₀) (hreg : IsRegularAt γ t₀) :
    ∃ Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)),
      γ t₀ ∈ Φ.source ∧ ContDiffOn ℝ n Φ Φ.source ∧ ContDiffOn ℝ n Φ.symm Φ.target ∧
      ∀ᶠ t in 𝓝 t₀, Φ (γ t) = γ t₀ + (t - t₀) • deriv γ t₀ := by
  obtain ⟨u, hu, hγu⟩ := hγ.contDiffOn le_rfl (by simp)
  exact exists_local_diffeo_to_tangent_on (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
    hu hγu hreg

private lemma eq_zero_of_mul_pow_isLittleO {c : ℝ} {k : ℕ}
    (ho : (fun t : ℝ ↦ c * t ^ k) =o[𝓝 0] (fun t : ℝ ↦ t ^ k)) : c = 0 := by
  by_contra hne
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp (ho.bound (half_pos (abs_pos.mpr hne)))
  have hs := hr (y := r / 2) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hr_pos)]; exact half_lt_self hr_pos)
  simp only [Real.norm_eq_abs, abs_mul, abs_pow] at hs
  have hpow : 0 < |r / 2| ^ k := pow_pos (abs_pos.mpr (half_pos hr_pos).ne') k
  nlinarith [abs_pos.mpr hne]

/-- No continuous map injective near `0` and differentiable at `0` with bijective differential
maps the semicubic cusp `t ↦ (t^2, t^3)` locally into an affine line. -/
theorem not_exists_injOn_continuous_to_line_semicubicCusp :
    ¬ ∃ (Φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (U : Set (EuclideanSpace ℝ (Fin 2))) (p₀ w : EuclideanSpace ℝ (Fin 2)),
        U ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin 2)) ∧ ContinuousOn Φ U ∧ Set.InjOn Φ U ∧
        DifferentiableAt ℝ Φ 0 ∧ Function.Bijective (fderiv ℝ Φ 0) ∧ w ≠ 0 ∧
        ∀ᶠ t in 𝓝 (0 : ℝ), ∃ c : ℝ,
          Φ (planarCurve (· ^ 2) (· ^ 3) t) = p₀ + c • w := by
  rintro ⟨Φ, U, p₀, w, hU, hU_cont, hU_inj, hΦ_diff, hΦ_bij, hw, hline⟩
  set γ := planarCurve (· ^ 2) (· ^ 3)
  have hγ0 : γ 0 = 0 := by ext i; fin_cases i <;> simp [γ]
  obtain ⟨c₀, hc₀⟩ := hline.self_of_nhds; rw [hγ0] at hc₀
  have hw2 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  let c : ℝ → ℝ := fun t ↦ ⟪w, Φ (γ t) - Φ 0⟫_ℝ / ‖w‖ ^ 2
  have hc0 : c 0 = 0 := by simp [c, hγ0]
  have hline_c : ∀ᶠ t in 𝓝 (0 : ℝ), Φ (γ t) - Φ 0 = c t • w := by
    filter_upwards [hline] with t ⟨c', hc'⟩
    have hsub : Φ (γ t) - Φ 0 = (c' - c₀) • w := by rw [hc', hc₀, sub_smul]; abel
    have hc_eq : c t = c' - c₀ := by
      simp only [c, hsub, real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp [hw2]
    rw [hc_eq, hsub]
  have hγ_cont : Continuous γ := by
    rw [show γ = fun t : ℝ ↦ (t ^ 2) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        (t ^ 3) • EuclideanSpace.basisFun (Fin 2) ℝ 1 from funext fun t ↦ by
      ext i; fin_cases i <;> simp [γ, EuclideanSpace.basisFun_apply]]
    exact ((continuous_pow 2).smul continuous_const).add ((continuous_pow 3).smul continuous_const)
  have hev_t : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ U ∧ Φ (γ t) - Φ 0 = c t • w :=
    (hγ_cont.continuousAt.tendsto.eventually (by simpa [hγ0] using hU)).and hline_c
  let L := fderiv ℝ Φ 0
  let v₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  have hv₀ : v₀ ≠ 0 := fun h ↦ by
    simpa [v₀] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
  have hLv₀ : L v₀ ≠ 0 := fun h ↦ hv₀ (hΦ_bij.injective (by simpa using h))
  have hγ_O : γ =O[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ 2) := by
    refine Asymptotics.IsBigO.of_bound 2 ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with t ht
    have ht1 : |t| < 1 := by simpa [Real.dist_eq] using ht
    have ht2 : t ^ 2 ≤ 1 := by nlinarith [(abs_lt.mp ht1).1, (abs_lt.mp ht1).2]
    have hsq : ‖γ t‖ ^ 2 ≤ (2 * |t ^ 2|) ^ 2 := by
      rw [norm_fin2_sq]; dsimp [γ]; rw [planarCurve_apply_zero, planarCurve_apply_one, abs_pow]
      nlinarith [sq_nonneg t, sq_abs t, show t ^ 6 ≤ t ^ 4 by nlinarith [sq_nonneg (t ^ 2)]]
    rw [Real.norm_eq_abs]; nlinarith [norm_nonneg (γ t), abs_nonneg (t ^ 2)]
  have hcomp_o : (fun t ↦ Φ (γ t) - Φ 0 - L (γ t)) =o[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ 2) := by
    have hΦ_o : (fun x ↦ Φ x - Φ 0 - L x) =o[𝓝 0] (fun x ↦ x) := by
      simpa [sub_zero] using hΦ_diff.hasFDerivAt.isLittleO
    have htend : Tendsto γ (𝓝 (0 : ℝ)) (𝓝 0) := by rw [← hγ0]; exact hγ_cont.continuousAt.tendsto
    exact ((hΦ_o.comp_tendsto htend).congr' (Filter.Eventually.of_forall fun _ ↦ rfl)
      (Filter.Eventually.of_forall fun _ ↦ rfl)).trans_isBigO hγ_O
  have hL_diff : (fun t : ℝ ↦ L (γ t) - t ^ 2 • L v₀) =o[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ 2) := by
    have heq : (fun t : ℝ ↦ L (γ t) - t ^ 2 • L v₀) = fun t ↦ t ^ 3 • L !₂[0, 1] :=
      funext fun t ↦ by
        rw [show γ t = t ^ 2 • v₀ + t ^ 3 • !₂[0, 1] by ext i; fin_cases i <;> simp [γ, v₀],
          map_add, map_smul, map_smul, add_sub_cancel_left]
    rw [heq]
    have hconst : (fun _ : ℝ ↦ L !₂[0, 1]) =O[𝓝 (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
      Asymptotics.IsBigO.of_bound ‖L !₂[0, 1]‖ (Filter.Eventually.of_forall fun _ ↦ by simp)
    simpa only [smul_eq_mul, mul_one] using
      (Asymptotics.isLittleO_pow_pow (𝕜 := ℝ) (by decide : 2 < 3)).smul_isBigO hconst
  have hmain_o : (fun t ↦ c t • w - t ^ 2 • L v₀) =o[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ 2) :=
    (hcomp_o.add hL_diff).congr' (hline_c.mono fun t ht ↦ by dsimp only; rw [ht]; abel)
      (EventuallyEq.refl _ _)
  set nw := EuclideanGeometry.rot90 w
  have hnw_dot : ⟪nw, L v₀⟫_ℝ = 0 := by
    have ho := ((innerSL ℝ nw).isBigO_comp _ _).trans_isLittleO hmain_o
    have ho' : (fun t ↦ (-⟪nw, L v₀⟫_ℝ) * t ^ 2) =o[𝓝 0] (fun t : ℝ ↦ t ^ 2) :=
      ho.congr' (Filter.Eventually.of_forall fun t ↦ by
        dsimp only; rw [innerSL_apply_apply, inner_sub_right, real_inner_smul_right,
          real_inner_smul_right, EuclideanGeometry.inner_rot90_self, mul_zero, zero_sub]; ring)
        (EventuallyEq.refl _ _)
    linarith [eq_zero_of_mul_pow_isLittleO ho']
  let a : ℝ := ⟪w, L v₀⟫_ℝ / ‖w‖ ^ 2
  have ha_ne : a ≠ 0 := by
    have hlag := EuclideanGeometry.planarCross_sq_add_inner_sq w (L v₀)
    rw [EuclideanGeometry.planarCross_eq_inner_rot90, hnw_dot, zero_pow two_ne_zero, zero_add]
      at hlag
    have hpos : 0 < ⟪w, L v₀⟫_ℝ ^ 2 := by
      rw [hlag]; exact mul_pos (pow_pos (norm_pos_iff.mpr hw) 2) (pow_pos (norm_pos_iff.mpr hLv₀) 2)
    exact div_ne_zero (sq_pos_iff.mp hpos) hw2
  have hc_approx : (fun t ↦ c t - a * t ^ 2) =o[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ 2) :=
    ((((1 / ‖w‖ ^ 2) • innerSL ℝ w).isBigO_comp _ _).trans_isLittleO hmain_o).congr'
      (Filter.Eventually.of_forall fun t ↦ by
        dsimp only [a]; rw [smul_apply, innerSL_apply_apply, smul_eq_mul, inner_sub_right,
          real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [hw2]) (EventuallyEq.refl _ _)
  have hc_pos_nhds : ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ a * c t ∧ (t ≠ 0 → 0 < a * c t) := by
    filter_upwards [hc_approx.bound (half_pos (abs_pos.mpr ha_ne))] with t ht
    simp only [Real.norm_eq_abs, abs_pow] at ht
    have hmul : |a * c t - a ^ 2 * t ^ 2| ≤ (a ^ 2 / 2) * t ^ 2 := by
      calc |a * c t - a ^ 2 * t ^ 2| = |a| * |c t - a * t ^ 2| := by rw [← abs_mul]; ring_nf
        _ ≤ |a| * (|a| / 2 * |t| ^ 2) := mul_le_mul_of_nonneg_left ht (abs_nonneg a)
        _ = |a| ^ 2 / 2 * |t| ^ 2 := by ring
        _ = (a ^ 2 / 2) * t ^ 2 := by simp only [sq_abs]
    have hge := (abs_le.mp hmul).1
    refine ⟨by nlinarith [sq_nonneg a, sq_nonneg t], fun ht0 ↦ ?_⟩
    have := sq_pos_of_ne_zero ht0; have := sq_pos_of_ne_zero ha_ne; nlinarith
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hev_t.and hc_pos_nhds)
  let s₀ : ℝ := δ / 2
  have hs₀_pos : 0 < s₀ := half_pos hδ_pos
  have hmem : ∀ t, |t| ≤ s₀ → dist t 0 < δ := fun t ht ↦ by
    rw [Real.dist_eq, sub_zero]; exact ht.trans_lt (half_lt_self hδ_pos)
  have hc_cont : ContinuousOn c (Set.Icc (-s₀) s₀) :=
    ((continuous_const.inner (continuous_id.sub continuous_const)).continuousOn.comp
      (hU_cont.comp hγ_cont.continuousOn fun t ht ↦ (hδ (hmem t (abs_le.mpr ht))).1.1)
      (Set.mapsTo_univ _ _)).div_const _
  have hm_pos : 0 < min (a * c s₀) (a * c (-s₀)) :=
    lt_min ((hδ (hmem s₀ (by rw [abs_of_pos hs₀_pos]))).2.2 hs₀_pos.ne')
      ((hδ (hmem (-s₀) (by rw [abs_neg, abs_of_pos hs₀_pos]))).2.2 (neg_ne_zero.mpr hs₀_pos.ne'))
  obtain ⟨t₁, ht₁_mem, ht₁⟩ := intermediate_value_Icc hs₀_pos.le
    (continuousOn_const.mul (hc_cont.mono (Set.Icc_subset_Icc (by linarith) le_rfl)))
    (show min (a * c s₀) (a * c (-s₀)) ∈ Set.Icc (a * c 0) (a * c s₀) by
      rw [hc0, mul_zero]; exact ⟨hm_pos.le, min_le_left _ _⟩)
  obtain ⟨t₂, ht₂_mem, ht₂⟩ := intermediate_value_Icc' (by linarith : -s₀ ≤ 0)
    (continuousOn_const.mul (hc_cont.mono (Set.Icc_subset_Icc le_rfl (by linarith))))
    (show min (a * c s₀) (a * c (-s₀)) ∈ Set.Icc (a * c 0) (a * c (-s₀)) by
      rw [hc0, mul_zero]; exact ⟨hm_pos.le, min_le_right _ _⟩)
  dsimp at ht₁ ht₂
  have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1 fun h ↦ by
    rw [← h, hc0, mul_zero] at ht₁; linarith
  have ht₂_neg : t₂ < 0 := lt_of_le_of_ne ht₂_mem.2 fun h ↦ by
    rw [h, hc0, mul_zero] at ht₂; linarith
  have h1 := (hδ (hmem t₁ (abs_le.mpr ⟨by linarith [ht₁_mem.1], ht₁_mem.2⟩))).1
  have h2 := (hδ (hmem t₂ (abs_le.mpr ⟨ht₂_mem.1, by linarith [ht₂_mem.2]⟩))).1
  have hΦ_eq : Φ (γ t₁) = Φ (γ t₂) := by
    rw [← sub_add_cancel (Φ (γ t₁)) (Φ 0), h1.2, mul_left_cancel₀ ha_ne (ht₁.trans ht₂.symm),
      ← h2.2, sub_add_cancel]
  have hcube : t₁ ^ 3 = t₂ ^ 3 := by
    simpa [γ] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) (hU_inj h1.1 h2.1 hΦ_eq)
  have hpow_pos : 0 < t₁ ^ 3 := pow_pos ht₁_pos 3
  have hpow_neg : t₂ ^ 3 < 0 := Odd.pow_neg (by decide : Odd 3) ht₂_neg
  linarith

/-- No local homeomorphism (`OpenPartialHomeomorph`) differentiable at `0` with bijective
differential maps the semicubic cusp `t ↦ (t^2, t^3)` locally onto a line. -/
theorem not_exists_local_diffeo_to_line_semicubicCusp :
    ¬ ∃ (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
        (p₀ w : EuclideanSpace ℝ (Fin 2)),
        (0 : EuclideanSpace ℝ (Fin 2)) ∈ Φ.source ∧
        DifferentiableAt ℝ Φ 0 ∧ Function.Bijective (fderiv ℝ Φ 0) ∧ w ≠ 0 ∧
        ∀ᶠ t in 𝓝 (0 : ℝ), ∃ c : ℝ,
          Φ (planarCurve (· ^ 2) (· ^ 3) t) = p₀ + c • w := by
  rintro ⟨Φ, p₀, w, h0, hdiff, hbij, hw, hline⟩
  exact not_exists_injOn_continuous_to_line_semicubicCusp
    ⟨Φ, Φ.source, p₀, w, Φ.open_source.mem_nhds h0, Φ.continuousOn, Φ.injOn,
      hdiff, hbij, hw, hline⟩

/-- No `C^1` map with bijective differential at `0` maps the semicubic cusp `t ↦ (t^2, t^3)`
locally onto a line. -/
theorem not_exists_contDiff_diffeo_to_line_semicubicCusp :
    ¬ ∃ (Φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (p₀ w : EuclideanSpace ℝ (Fin 2)),
        ContDiffAt ℝ 1 Φ 0 ∧ Function.Bijective (fderiv ℝ Φ 0) ∧ w ≠ 0 ∧
        ∀ᶠ t in 𝓝 (0 : ℝ), ∃ c : ℝ,
          Φ (planarCurve (· ^ 2) (· ^ 3) t) = p₀ + c • w := by
  rintro ⟨Φ, p₀, w, hcd, hbij, hw, hline⟩
  let eL : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (LinearEquiv.ofBijective (fderiv ℝ Φ 0 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 2)) hbij).toContinuousLinearEquiv
  have hfd : HasFDerivAt Φ (eL : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) 0 :=
    (hcd.differentiableAt (by simp)).hasFDerivAt
  exact not_exists_local_diffeo_to_line_semicubicCusp
    ⟨hcd.toOpenPartialHomeomorph Φ hfd (by simp), p₀, w,
      hcd.mem_toOpenPartialHomeomorph_source hfd (by simp),
      hcd.differentiableAt (by simp), hbij, hw, hline⟩

/-! ### Section 3: Higher-Order Cusps -/

/-- A planar curve `γ` has a cusp of order `n` at `t₀` if near `t₀` its coordinates have the
asymptotic form `(α (t - t₀)^n + o((t - t₀)^n), β (t - t₀)^(n+1) + o((t - t₀)^(n+1)))` with
`α * β ≠ 0`. -/
def HasCuspOrderAt (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) (t₀ : ℝ) : Prop :=
  ∃ α β : ℝ, α * β ≠ 0 ∧
    (fun s ↦ γ (t₀ + s) 0 - α * s ^ n) =o[𝓝 0] (fun s ↦ s ^ n) ∧
    (fun s ↦ γ (t₀ + s) 1 - β * s ^ (n + 1)) =o[𝓝 0] (fun s ↦ s ^ (n + 1))

/-- Definitional unfolding of `HasCuspOrderAt`. -/
theorem hasCuspOrderAt_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) (t₀ : ℝ) :
    HasCuspOrderAt γ n t₀ =
      (∃ α β : ℝ, α * β ≠ 0 ∧
        (fun s ↦ γ (t₀ + s) 0 - α * s ^ n) =o[𝓝 0] (fun s ↦ s ^ n) ∧
        (fun s ↦ γ (t₀ + s) 1 - β * s ^ (n + 1)) =o[𝓝 0] (fun s ↦ s ^ (n + 1))) := by rfl

@[simp, grind =]
theorem hasCuspOrderAt_iff (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) (t₀ : ℝ) :
    HasCuspOrderAt γ n t₀ ↔
      ∃ α β : ℝ, α * β ≠ 0 ∧
        (fun s ↦ γ (t₀ + s) 0 - α * s ^ n) =o[𝓝 0] (fun s ↦ s ^ n) ∧
        (fun s ↦ γ (t₀ + s) 1 - β * s ^ (n + 1)) =o[𝓝 0] (fun s ↦ s ^ (n + 1)) := by
  rw [hasCuspOrderAt_def]

/-- A semicubic cusp (ordinary cusp) at `t₀` is a cusp of order two. -/
def IsSemicubicCuspAt (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t₀ : ℝ) : Prop :=
  HasCuspOrderAt γ 2 t₀

/-- Definitional unfolding of `IsSemicubicCuspAt`. -/
theorem isSemicubicCuspAt_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t₀ : ℝ) :
    IsSemicubicCuspAt γ t₀ = HasCuspOrderAt γ 2 t₀ := by rfl

@[simp, grind =]
theorem isSemicubicCuspAt_iff (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t₀ : ℝ) :
    IsSemicubicCuspAt γ t₀ ↔ HasCuspOrderAt γ 2 t₀ := by rw [isSemicubicCuspAt_def]

theorem hasCuspOrderAt_planarCurve_iff (φ ψ : ℝ → ℝ) (n : ℕ) (t₀ : ℝ) :
    HasCuspOrderAt (planarCurve φ ψ) n t₀ ↔
      ∃ α β : ℝ, α * β ≠ 0 ∧
        (fun s ↦ φ (t₀ + s) - α * s ^ n) =o[𝓝 0] (fun s ↦ s ^ n) ∧
        (fun s ↦ ψ (t₀ + s) - β * s ^ (n + 1)) =o[𝓝 0] (fun s ↦ s ^ (n + 1)) := by
  simp only [hasCuspOrderAt_def, planarCurve_apply_zero, planarCurve_apply_one]

private lemma deriv_eq_zero_of_sub_isLittleO {f : ℝ → ℝ} {t₀ : ℝ} {k : ℕ} (hk : 2 ≤ k)
    {α : ℝ} (hf : DifferentiableAt ℝ f t₀)
    (ho : (fun s ↦ f (t₀ + s) - α * s ^ k) =o[𝓝 0] (fun s ↦ s ^ k)) :
    deriv f t₀ = 0 := by
  have hpow_o : (fun s : ℝ ↦ s ^ k) =o[𝓝 0] (fun s : ℝ ↦ s) :=
    Asymptotics.isLittleO_pow_id (by omega)
  have hf0 : f t₀ = 0 := by
    simpa [zero_pow (by omega : k ≠ 0)] using (ho.bound one_pos).self_of_nhds
  have hshift_o : (fun s ↦ f (t₀ + s) - f t₀) =o[𝓝 0] (fun s ↦ s) := by
    simpa [hf0] using (ho.trans hpow_o).add (hpow_o.const_mul_left α)
  have hlin : HasDerivAt (fun x : ℝ ↦ t₀ + x) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add t₀
  have hd : HasDerivAt (fun s ↦ f (t₀ + s)) (deriv f t₀) 0 := by
    have h1 : HasDerivAt f (deriv f t₀) (t₀ + 0) := by simpa using hf.hasDerivAt
    have h2 : HasDerivAt (fun s ↦ f (t₀ + s)) (deriv f t₀ * 1) 0 := h1.comp 0 hlin
    simpa using h2
  have hderiv_o : (fun s ↦ (f (t₀ + s) - f t₀) - deriv f t₀ * s) =o[𝓝 0] (fun s ↦ s) := by
    simpa [mul_comm] using hd.isLittleO
  exact eq_zero_of_mul_pow_isLittleO (k := 1) (by simpa using hshift_o.sub hderiv_o)

/-- Any differentiable point with a cusp of order at least two is singular. -/
theorem isSingularAt_of_hasCuspOrderAt {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {n : ℕ} {t₀ : ℝ}
    (hn : 2 ≤ n) (hγ : DifferentiableAt ℝ γ t₀) (hcusp : HasCuspOrderAt γ n t₀) :
    IsSingularAt γ t₀ := by
  obtain ⟨α, β, -, h0, h1⟩ := (hasCuspOrderAt_iff γ n t₀).mp hcusp
  have hd0 : DifferentiableAt ℝ (fun t ↦ γ t 0) t₀ := (differentiableAt_piLp (p := 2).mp hγ) 0
  have hd1 : DifferentiableAt ℝ (fun t ↦ γ t 1) t₀ := (differentiableAt_piLp (p := 2).mp hγ) 1
  have hfun : γ = planarCurve (fun t ↦ γ t 0) (fun t ↦ γ t 1) := by
    ext t i; fin_cases i <;> rfl
  rw [isSingularAt_iff]
  conv_lhs => rw [hfun, deriv_planarCurve hd0 hd1,
    deriv_eq_zero_of_sub_isLittleO hn hd0 h0, deriv_eq_zero_of_sub_isLittleO (by omega) hd1 h1]
  ext i; fin_cases i <;> simp

end Papers.arxiv_2512_22943

end
