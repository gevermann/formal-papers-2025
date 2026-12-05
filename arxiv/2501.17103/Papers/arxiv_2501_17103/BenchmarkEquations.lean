module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Baeza, Pep Mulet, David Zorío,
   "High Order Boundary Extrapolation Technique for Finite Difference Methods on Complex Domains
   with Cartesian Meshes", arXiv:2501.17103, https://arxiv.org/abs/2501.17103v1, DOI:
   https://doi.org/10.1007/s10915-015-0043-2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.CompressibleEuler.EntropyPair
public import Papers.arxiv_2501_17103.ConservationSchemes
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Benchmark Conservation Laws, Analytical Solutions, Breaking Time, and Euler Wall Geometry

Formalization under standard Lean axioms of the benchmark conservation laws, smooth and
discontinuous analytical solutions, characteristic IBVP uniqueness, Rankine–Hugoniot jump and weak
integral conservation relations, inviscid Burgers characteristic constancy and breaking time, 1D/2D
compressible Euler bridges, admissible Riemann/shock states, and rotated solid-wall reflective flux
identities from Antonio Baeza, Pep Mulet, and David Zorío (`arXiv:2501.17103v1`,
`BMZ16a.tex`).

## Main declarations
* `smoothAdvectionSol`, `smoothAdvectionSol_pde`, `smoothAdvectionSol_unique`,
  `advectionCellCenter_mem_Ioo_iff`, `advectionAccuracyDt_scaling`.
* `discontinuousAdvectionSol`, `continuousAt_discontinuousAdvectionSol_contact`,
  `discontinuousAdvectionSol_rankineHugoniot`, `discontinuousAdvectionSol_integral_conservation`.
* `burgersFlux`, `burgers_conservative_iff_quasilinear`, `burgers_const_along_characteristic`,
  `strictMono_burgersCharMap`, `burgersBreakingTime_bounds`,
  `not_exists_classical_burgers_ge_break`.
* `consState1D`, `eulerFlux1D_consToFin`, `blastWaveIC_mem_admissible`, `consState2D`,
  `eulerFlux2D_consState2D`, `doubleMachStates_mem_admissible`, `consFromRotatedPrim_recovery`,
  `directionalEulerFlux2D_solidWall`, `consFromRotatedPrim_reflect_invariance`.

## Source correspondence
`BMZ16a.tex` (`arXiv:2501.17103v1`):
* `\label{ss:nl}` & Section 4.2 (lines 371–388, 800–821): `normalVel`–
  `consFromRotatedPrim_reflect_invariance`.
* `\label{ss:1dexperiments}` Section 5.1.1 (lines 848–892): `smoothAdvectionIC`–
  `advectionAccuracyDt_scaling`.
* Section 5.1.2 (lines 1177–1194): `discontinuousInflowBC`–
  `discontinuousAdvectionSol_integral_conservation`.
* Section 5.1.3 (lines 1222–1262): `burgersFlux`–`not_exists_classical_burgers_ge_break`.
* `\label{eq:eulereq1}`, `\label{eq:eulereq}` & Sections 5.1.4–5.2.1 (lines 1274–1386):
  `airGamma`–`doubleMachStates_mem_admissible`.

## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2501_17103.BenchmarkPDE
open CompressibleEuler Filter MeasureTheory Set
open Papers.arxiv_2501_17103.CartesianMesh Papers.arxiv_2501_17103.ConservationLaw
open scoped RealInnerProductSpace

private lemma eq_of_continuousOn_hasDerivAt_zero {φ : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hcont : ContinuousOn φ (Set.Icc 0 T)) (hderiv : ∀ s ∈ Set.Ioo 0 T, HasDerivAt φ 0 s) :
    φ T = φ 0 := by
  rcases hT.eq_or_lt with rfl | hTpos; · rfl
  obtain ⟨_, -, hc⟩ := exists_hasDerivAt_eq_slope φ (fun _ ↦ 0) hTpos hcont hderiv
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hTpos.ne'))
private lemma hasDerivAt_partial_fst {w : ℝ → ℝ → ℝ} {x t : ℝ}
    (hd : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ w p.1 p.2) (x, t)) :
    HasDerivAt (fun ξ ↦ w ξ t) (fderiv ℝ (fun p : ℝ × ℝ ↦ w p.1 p.2) (x, t) (1, 0)) x := by
  let W : ℝ × ℝ → ℝ := fun p ↦ w p.1 p.2
  simpa [W, Function.comp_def] using hd.hasFDerivAt.comp_hasDerivAt x
    (HasDerivAt.prodMk (hasDerivAt_id' x) (hasDerivAt_const x t))
private lemma hasDerivAt_ray2D {w : ℝ → ℝ → ℝ} {x₀ t₀ c s : ℝ}
    (hd : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ w p.1 p.2) (x₀ + c * s, t₀ + s)) :
    DifferentiableAt ℝ (fun ξ ↦ w ξ (t₀ + s)) (x₀ + c * s) ∧
      DifferentiableAt ℝ (fun τ ↦ w (x₀ + c * s) τ) (t₀ + s) ∧
      HasDerivAt (fun r ↦ w (x₀ + c * r) (t₀ + r))
        (c * deriv (fun ξ ↦ w ξ (t₀ + s)) (x₀ + c * s) +
          deriv (fun τ ↦ w (x₀ + c * s) τ) (t₀ + s)) s := by
  let W : ℝ × ℝ → ℝ := fun p ↦ w p.1 p.2
  have hx := hasDerivAt_partial_fst hd
  have ht : HasDerivAt (fun τ ↦ w (x₀ + c * s) τ) (fderiv ℝ W (x₀ + c * s, t₀ + s) (0, 1))
      (t₀ + s) := by
    simpa [W, Function.comp_def] using hd.hasFDerivAt.comp_hasDerivAt (t₀ + s)
      (HasDerivAt.prodMk (hasDerivAt_const _ (x₀ + c * s)) (hasDerivAt_id' _))
  have hγ : HasDerivAt (fun r ↦ w (x₀ + c * r) (t₀ + r))
      (fderiv ℝ W (x₀ + c * s, t₀ + s) (c, 1)) s := by
    simpa [W, Function.comp_def] using hd.hasFDerivAt.comp_hasDerivAt s
      (HasDerivAt.prodMk ((((hasDerivAt_id' s).const_mul c).const_add x₀).congr_deriv (mul_one c))
        ((hasDerivAt_id' s).const_add t₀))
  refine ⟨hx.differentiableAt, ht.differentiableAt, hγ.congr_deriv ?_⟩
  rw [show ((c, 1) : ℝ × ℝ) = c • (1, 0) + (0, 1) by ext <;> simp, map_add, map_smul, smul_eq_mul,
    hx.deriv, ht.deriv]
private lemma ext_fin2 {u w : EuclideanSpace ℝ (Fin 2)} (h0 : u 0 = w 0) (h1 : u 1 = w 1) :
    u = w := by ext i; fin_cases i; exacts [h0, h1]
private lemma ext_vec3 {u w : Fin 3 → ℝ} (h0 : u 0 = w 0) (h1 : u 1 = w 1) (h2 : u 2 = w 2) :
    u = w := by ext i; fin_cases i; exacts [h0, h1, h2]
private lemma ext_vec4 {u w : Fin 4 → ℝ} (h0 : u 0 = w 0) (h1 : u 1 = w 1) (h2 : u 2 = w 2)
    (h3 : u 3 = w 3) : u = w := by ext i; fin_cases i; exacts [h0, h1, h2, h3]
private lemma euclidean1_norm_sq (u : EuclideanSpace ℝ (Fin 1)) : ‖u‖ ^ 2 = u 0 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_one, Real.norm_eq_abs,
    sq_abs]
private lemma euclidean2_norm_sq (u : EuclideanSpace ℝ (Fin 2)) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]
private lemma euclidean2_inner (u w : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ u w = u 0 * w 0 + u 1 * w 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

/-! ### 1. Smooth One-Dimensional Linear Advection IBVP and Time-Step Scaling -/
section SmoothAdvection
/-- Smooth sinusoidal initial profile `1 / 4 + (1 / 2) * sin(π x)`. -/
noncomputable def smoothAdvectionIC (x : ℝ) : ℝ := 1 / 4 + (1 / 2) * Real.sin (Real.pi * x)
lemma smoothAdvectionIC_def (x : ℝ) :
    smoothAdvectionIC x = 1 / 4 + (1 / 2) * Real.sin (Real.pi * x) := by rfl
@[simp, grind =] lemma smoothAdvectionIC_apply (x : ℝ) :
    smoothAdvectionIC x = 1 / 4 + (1 / 2) * Real.sin (Real.pi * x) := by rfl
/-- Smooth left inflow boundary datum `1 / 4 - (1 / 2) * sin(π (1 + t))` at `x = -1`. -/
noncomputable def smoothAdvectionInflowBC (t : ℝ) : ℝ :=
  1 / 4 - (1 / 2) * Real.sin (Real.pi * (1 + t))
lemma smoothAdvectionInflowBC_def (t : ℝ) :
    smoothAdvectionInflowBC t = 1 / 4 - (1 / 2) * Real.sin (Real.pi * (1 + t)) := by rfl
@[simp, grind =] lemma smoothAdvectionInflowBC_apply (t : ℝ) :
    smoothAdvectionInflowBC t = 1 / 4 - (1 / 2) * Real.sin (Real.pi * (1 + t)) := by rfl
/-- Exact smooth traveling-wave solution `1 / 4 + (1 / 2) * sin(π (x - t))` of `u_t + u_x = 0`. -/
noncomputable def smoothAdvectionSol (x t : ℝ) : ℝ :=
  1 / 4 + (1 / 2) * Real.sin (Real.pi * (x - t))
lemma smoothAdvectionSol_def (x t : ℝ) :
    smoothAdvectionSol x t = 1 / 4 + (1 / 2) * Real.sin (Real.pi * (x - t)) := by rfl
@[simp, grind =] lemma smoothAdvectionSol_apply (x t : ℝ) :
    smoothAdvectionSol x t = 1 / 4 + (1 / 2) * Real.sin (Real.pi * (x - t)) := by rfl
/-- `C^∞` regularity, partial derivatives, and classical PDE `u_t + u_x = 0` for
`smoothAdvectionSol`. -/
theorem smoothAdvectionSol_pde :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ smoothAdvectionSol p.1 p.2) ∧
    ∀ x t : ℝ, HasDerivAt (fun τ ↦ smoothAdvectionSol x τ)
        (-(Real.pi / 2) * Real.cos (Real.pi * (x - t))) t ∧
      HasDerivAt (fun ξ ↦ smoothAdvectionSol ξ t)
        ((Real.pi / 2) * Real.cos (Real.pi * (x - t))) x ∧
      deriv (fun τ ↦ smoothAdvectionSol x τ) t + deriv (fun ξ ↦ smoothAdvectionSol ξ t) x = 0 := by
  refine ⟨by simp only [smoothAdvectionSol_apply]; fun_prop, fun x t ↦ ?_⟩
  have ht : HasDerivAt (fun τ ↦ smoothAdvectionSol x τ)
      (-(Real.pi / 2) * Real.cos (Real.pi * (x - t))) t := by
    simp only [smoothAdvectionSol_apply]
    have ha : HasDerivAt (fun τ : ℝ ↦ Real.pi * (x - τ)) (-Real.pi) t := by
      simpa [mul_neg, mul_one] using
        ((hasDerivAt_const t x).sub (hasDerivAt_id' t)).const_mul Real.pi
    exact ((hasDerivAt_const t (1 / 4 : ℝ)).add
      (((Real.hasDerivAt_sin _).comp t ha).const_mul (1 / 2 : ℝ))).congr_deriv (by ring)
  have hx : HasDerivAt (fun ξ ↦ smoothAdvectionSol ξ t)
      ((Real.pi / 2) * Real.cos (Real.pi * (x - t))) x := by
    simp only [smoothAdvectionSol_apply]
    have ha : HasDerivAt (fun ξ : ℝ ↦ Real.pi * (ξ - t)) Real.pi x := by
      simpa [mul_one] using ((hasDerivAt_id' x).sub_const t).const_mul Real.pi
    exact ((hasDerivAt_const x (1 / 4 : ℝ)).add
      (((Real.hasDerivAt_sin _).comp x ha).const_mul (1 / 2 : ℝ))).congr_deriv (by ring)
  exact ⟨ht, hx, by rw [ht.deriv, hx.deriv]; ring⟩
/-- Planar embedding `(x, y) ↦ smoothAdvectionSol x t` satisfies `SatisfiesConservationSystem2D`. -/
theorem satisfiesConservationSystem2D_smoothAdvection (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    SatisfiesConservationSystem2D Ω id (fun _ ↦ 0)
      (fun p ↦ fun _ : Fin 1 ↦ smoothAdvectionIC (p 0))
      (fun p t ↦ fun _ : Fin 1 ↦ smoothAdvectionSol (p 0) t) := by
  rw [satisfiesConservationSystem2D_iff]; refine ⟨fun p _ t _ ↦ ?_, fun p _ ↦ by ext; simp⟩
  rcases smoothAdvectionSol_pde.2 (p 0) t with ⟨ht0, hx0, -⟩
  have ht := hasDerivAt_pi.mpr fun _ : Fin 1 ↦ ht0
  have hx : HasDerivAt (fun x ↦ id (fun _ : Fin 1 ↦ smoothAdvectionSol (point2D x (p 1) 0) t))
      (fun _ : Fin 1 ↦ (Real.pi / 2) * Real.cos (Real.pi * (p 0 - t))) (p 0) := by
    simp only [id_eq, point2D_zero]; exact hasDerivAt_pi.mpr fun _ ↦ hx0
  have hy := hasDerivAt_const (p 1) (0 : Fin 1 → ℝ)
  exact ⟨ht.differentiableAt, hx.differentiableAt, hy.differentiableAt,
    by rw [ht.deriv, hx.deriv, hy.deriv]; ext; simp⟩
/-- At `t = 0`, `smoothAdvectionSol` matches `smoothAdvectionIC`. -/
theorem smoothAdvectionSol_zero_right (x : ℝ) :
    smoothAdvectionSol x 0 = smoothAdvectionIC x := by simp
/-- At `x = -1`, `smoothAdvectionSol (-1) t` matches `smoothAdvectionInflowBC t`. -/
theorem smoothAdvectionSol_neg_one_left (t : ℝ) :
    smoothAdvectionSol (-1) t = smoothAdvectionInflowBC t := by
  simp only [smoothAdvectionSol_apply, smoothAdvectionInflowBC_apply]
  rw [show Real.pi * (-1 - t) = -(Real.pi * (1 + t)) by ring, Real.sin_neg]; ring
/-- Characteristic uniqueness of the smooth 1D linear advection IBVP on `[-1, 1] × [0, ∞)`. -/
theorem smoothAdvectionSol_unique {w : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (fun p : ℝ × ℝ ↦ w p.1 p.2) (Set.Icc (-1) 1 ×ˢ Set.Ici 0))
    (hpde : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, ∀ t : ℝ, 0 < t →
      DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ w p.1 p.2) (x, t) ∧
        deriv (fun τ ↦ w x τ) t + deriv (fun ξ ↦ w ξ t) x = 0)
    (hic : ∀ x ∈ Set.Icc (-1 : ℝ) 1, w x 0 = smoothAdvectionIC x)
    (hbc : ∀ t : ℝ, 0 ≤ t → w (-1) t = smoothAdvectionInflowBC t)
    {x t : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (ht : 0 ≤ t) :
    w x t = smoothAdvectionSol x t := by
  have hray : ∀ {x₀ t₀ T : ℝ}, 0 ≤ T → -1 ≤ x₀ → x₀ + T ≤ 1 → 0 ≤ t₀ →
      w (x₀ + T) (t₀ + T) = w x₀ t₀ := fun {x₀ t₀ T} hT hx₀ hxT ht₀ ↦ by
    simpa using eq_of_continuousOn_hasDerivAt_zero (φ := fun s ↦ w (x₀ + s) (t₀ + s)) hT
      (hcont.comp (show Continuous fun s : ℝ ↦ (x₀ + s, t₀ + s) by fun_prop).continuousOn fun s hs ↦
        ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, Set.mem_Ici.mpr (by linarith [hs.1])⟩)
      fun s hs ↦ by
        rcases hpde (x₀ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩ (t₀ + s) (by linarith [hs.1])
          with ⟨hd, hp⟩
        simpa using ((hasDerivAt_ray2D (x₀ := x₀) (t₀ := t₀) (c := 1) (s := s)
          (by simpa using hd)).2.2).congr_deriv (by simpa using by linarith)
  by_cases hcase : t ≤ x + 1
  · have hr := hray (x₀ := x - t) (t₀ := 0) ht (by linarith) (by linarith [hx.2]) le_rfl
    rw [sub_add_cancel, zero_add] at hr; rw [hr, hic _ ⟨by linarith, by linarith [hx.2]⟩]; simp
  · push Not at hcase
    have hr := hray (x₀ := -1) (t₀ := t - (x + 1)) (T := x + 1) (by linarith [hx.1]) le_rfl
      (by linarith [hx.2]) (by linarith)
    rw [show -1 + (x + 1) = x by ring, sub_add_cancel] at hr
    rw [hr, hbc _ (by linarith), ← smoothAdvectionSol_neg_one_left, smoothAdvectionSol_apply,
      smoothAdvectionSol_apply]; congr 3; ring
/-- Uniform 1D spatial mesh width `h_x = 2 / n` on `Ω = (-1, 1)`. -/
noncomputable def advectionMeshSize (n : ℕ) : ℝ := 2 / (n : ℝ)
lemma advectionMeshSize_def (n : ℕ) : advectionMeshSize n = 2 / (n : ℝ) := by rfl
@[simp, grind =] lemma advectionMeshSize_apply (n : ℕ) : advectionMeshSize n = 2 / (n : ℝ) := by rfl
/-- Uniform 1D cell center `x_i = -1 + (i + 1 / 2) * h_x` on `Ω = (-1, 1)`. -/
noncomputable def advectionCellCenter (n : ℕ) (i : ℤ) : ℝ :=
  -1 + ((i : ℝ) + 1 / 2) * advectionMeshSize n
lemma advectionCellCenter_def (n : ℕ) (i : ℤ) :
    advectionCellCenter n i = -1 + ((i : ℝ) + 1 / 2) * advectionMeshSize n := by rfl
@[simp, grind =] lemma advectionCellCenter_apply (n : ℕ) (i : ℤ) :
    advectionCellCenter n i = -1 + ((i : ℝ) + 1 / 2) * advectionMeshSize n := by rfl
/-- For `0 < n`, `advectionCellCenter n i ∈ (-1, 1)` iff `0 ≤ i < n`. -/
theorem advectionCellCenter_mem_Ioo_iff {n : ℕ} (hn : 0 < n) (i : ℤ) :
    advectionCellCenter n i ∈ Set.Ioo (-1 : ℝ) 1 ↔ 0 ≤ i ∧ i < (n : ℤ) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hhx : (0 : ℝ) < 2 / (n : ℝ) := div_pos zero_lt_two hnR
  rw [Set.mem_Ioo, advectionCellCenter_apply, advectionMeshSize_apply]
  refine ⟨fun ⟨hl, hr⟩ ↦ ?_, fun ⟨h0, hilt⟩ ↦ ?_⟩
  · have hi1 : 0 < (i : ℝ) + 1 / 2 := pos_of_mul_pos_left (by linarith) hhx.le
    have hmul := mul_lt_mul_of_pos_right
      (show ((i : ℝ) + 1 / 2) * (2 / (n : ℝ)) < 2 by linarith) hnR
    field_simp [hnR.ne'] at hmul
    have hc0 : ((-1 : ℤ) : ℝ) < (i : ℝ) := by push_cast; linarith
    have hcn : (i : ℝ) < ((n : ℤ) : ℝ) := by rw [Int.cast_natCast]; linarith
    exact ⟨by linarith [Int.cast_lt.mp hc0], Int.cast_lt.mp hcn⟩
  · have hi0 : (0 : ℝ) ≤ (i : ℝ) := by exact_mod_cast h0
    have hin : (i : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hilt
    rw [show ((i : ℝ) + 1 / 2) * (2 / (n : ℝ)) = ((i : ℝ) + 1 / 2) * 2 / (n : ℝ) by ring]
    exact ⟨by linarith [div_pos (show (0 : ℝ) < ((i : ℝ) + 1 / 2) * 2 by linarith) hnR],
      by linarith [(div_lt_iff₀ hnR).mpr (show ((i : ℝ) + 1 / 2) * 2 < 2 * (n : ℝ) by linarith)]⟩
/-- Fifth-order accuracy time step `Δt = (2 / n) ^ (5 / 3)`. -/
noncomputable def advectionAccuracyDt (n : ℕ) : ℝ := (2 / (n : ℝ)) ^ ((5 : ℝ) / 3)
lemma advectionAccuracyDt_def (n : ℕ) :
    advectionAccuracyDt n = (2 / (n : ℝ)) ^ ((5 : ℝ) / 3) := by rfl
@[simp, grind =] lemma advectionAccuracyDt_apply (n : ℕ) :
    advectionAccuracyDt n = (2 / (n : ℝ)) ^ ((5 : ℝ) / 3) := by rfl
/-- Order-matching `(Δt)^3 = (h_x)^5`, Courant formula `Δt / h_x = (2 / n) ^ (2 / 3)`, and uniform
Courant bound `≤ 1 / 20 ^ (2 / 3)` (attained at `j = 1`) across `n = 20 * 2 ^ j` (`1 ≤ j`). -/
theorem advectionAccuracyDt_scaling {n j : ℕ} (hn : 0 < n) (hj : 1 ≤ j) :
    advectionAccuracyDt n ^ (3 : ℕ) = advectionMeshSize n ^ (5 : ℕ) ∧
    advectionAccuracyDt n / advectionMeshSize n = (2 / (n : ℝ)) ^ ((2 : ℝ) / 3) ∧
    advectionAccuracyDt (20 * 2 ^ j) / advectionMeshSize (20 * 2 ^ j) ≤
      1 / (20 : ℝ) ^ ((2 : ℝ) / 3) ∧
    advectionAccuracyDt (20 * 2 ^ 1) / advectionMeshSize (20 * 2 ^ 1) =
      1 / (20 : ℝ) ^ ((2 : ℝ) / 3) := by
  have hd : ∀ m : ℕ, 0 < m →
      advectionAccuracyDt m / advectionMeshSize m = (2 / (m : ℝ)) ^ ((2 : ℝ) / 3) := fun m hm ↦ by
    rw [advectionAccuracyDt_apply, advectionMeshSize_apply,
      ← Real.rpow_sub_one (div_pos zero_lt_two (Nat.cast_pos.mpr hm)).ne' (5 / 3)]
    congr 1; norm_num
  have h1 : (2 / ((20 * 2 ^ 1 : ℕ) : ℝ)) ^ ((2 : ℝ) / 3) = 1 / (20 : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [show (2 / ((20 * 2 ^ 1 : ℕ) : ℝ)) = 1 / 20 by norm_num,
      Real.div_rpow zero_le_one (by norm_num) ((2 : ℝ) / 3), Real.one_rpow]
  refine ⟨by rw [advectionAccuracyDt_apply, advectionMeshSize_apply, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity), show ((5 : ℝ) / 3) * (3 : ℕ) = (5 : ℕ) by norm_num,
      Real.rpow_natCast], hd n hn, ?_, (hd _ (by positivity)).trans h1⟩
  rw [hd _ (by positivity), ← h1]
  exact Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    (by exact_mod_cast Nat.mul_le_mul_left 20 (Nat.pow_le_pow_right (by norm_num) hj)))
    (by norm_num)
end SmoothAdvection

/-! ### 2. Discontinuous One-Dimensional Linear Advection Weak Solution -/
section DiscontinuousAdvection
/-- Piecewise-constant inflow boundary condition `1 / 4` for `t ≤ 1` and `-1` for `t > 1`. -/
noncomputable def discontinuousInflowBC (t : ℝ) : ℝ := if t ≤ 1 then 1 / 4 else -1
lemma discontinuousInflowBC_def (t : ℝ) :
    discontinuousInflowBC t = if t ≤ 1 then 1 / 4 else -1 := by rfl
@[simp, grind =] lemma discontinuousInflowBC_apply (t : ℝ) :
    discontinuousInflowBC t = if t ≤ 1 then 1 / 4 else -1 := by rfl
/-- Piecewise-defined weak solution of `u_t + u_x = 0` with moving shock `x = t - 2`. -/
noncomputable def discontinuousAdvectionSol (x t : ℝ) : ℝ :=
  if x < t - 2 then -1 else if x ≤ t - 1 then 1 / 4
  else 1 / 4 + (1 / 2) * Real.sin (Real.pi * (x - t))
lemma discontinuousAdvectionSol_def (x t : ℝ) :
    discontinuousAdvectionSol x t = if x < t - 2 then -1 else if x ≤ t - 1 then 1 / 4
      else 1 / 4 + (1 / 2) * Real.sin (Real.pi * (x - t)) := by rfl
@[simp, grind =] lemma discontinuousAdvectionSol_apply (x t : ℝ) :
    discontinuousAdvectionSol x t = if x < t - 2 then -1 else if x ≤ t - 1 then 1 / 4
      else 1 / 4 + (1 / 2) * Real.sin (Real.pi * (x - t)) := by rfl
/-- Initial condition on `[-1, 1]` and left inflow boundary condition for `0 ≤ t`. -/
theorem discontinuousAdvectionSol_ic_bc :
    (∀ x ∈ Set.Icc (-1 : ℝ) 1, discontinuousAdvectionSol x 0 = smoothAdvectionIC x) ∧
    (∀ t : ℝ, 0 ≤ t → discontinuousAdvectionSol (-1) t = discontinuousInflowBC t) :=
  ⟨fun x hx ↦ by
    rw [discontinuousAdvectionSol_apply, smoothAdvectionIC_apply]; split_ifs
    · linarith [hx.1]
    · obtain rfl : x = -1 := by linarith [hx.1]
      simp [Real.sin_pi]
    · rw [sub_zero],
   fun t ht ↦ by
    rw [discontinuousAdvectionSol_apply, discontinuousInflowBC_apply]
    split_ifs <;> first | rfl | linarith⟩
/-- Continuity of `x ↦ discontinuousAdvectionSol x t` across `x = t - 1` at value `1 / 4`. -/
theorem continuousAt_discontinuousAdvectionSol_contact (t : ℝ) :
    discontinuousAdvectionSol (t - 1) t = 1 / 4 ∧
      ContinuousAt (fun x ↦ discontinuousAdvectionSol x t) (t - 1) := by
  have hat : discontinuousAdvectionSol (t - 1) t = 1 / 4 := by
    rw [discontinuousAdvectionSol_apply]; split_ifs <;> linarith
  refine ⟨hat, Metric.continuousAt_iff.mpr fun ε hε ↦ ?_⟩
  have hval : (1 / 4 : ℝ) + (1 / 2) * Real.sin (Real.pi * ((t - 1) - t)) = 1 / 4 := by
    rw [show Real.pi * ((t - 1) - t) = -Real.pi by ring, Real.sin_neg, Real.sin_pi]; ring
  obtain ⟨δ, hδ, hc⟩ := Metric.continuousAt_iff.mp
    (by fun_prop : ContinuousAt (fun x ↦ 1 / 4 + (1 / 2) * Real.sin (Real.pi * (x - t))) (t - 1))
    ε hε
  refine ⟨min δ 1, lt_min hδ zero_lt_one, fun {x} hx ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hx; rw [hat, discontinuousAdvectionSol_apply]; split_ifs
  · linarith [min_le_right δ 1]
  · simp [hε]
  · simpa [hval] using hc (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [min_le_left δ 1],
      by linarith [min_le_left δ 1]⟩)
/-- Left/right limits `-1` and `1 / 4`, unit shock speed, Rankine–Hugoniot jump, and discontinuity
of `discontinuousAdvectionSol` across `x_s(t) = t - 2`. -/
theorem discontinuousAdvectionSol_rankineHugoniot (t : ℝ) :
    Tendsto (fun x ↦ discontinuousAdvectionSol x t) (nhdsWithin (t - 2) (Set.Iio (t - 2)))
      (nhds (-1)) ∧
    Tendsto (fun x ↦ discontinuousAdvectionSol x t) (nhdsWithin (t - 2) (Set.Ioi (t - 2)))
      (nhds (1 / 4)) ∧
    HasDerivAt (fun τ : ℝ ↦ τ - 2) 1 t ∧
    deriv (fun τ : ℝ ↦ τ - 2) t * ((1 / 4 : ℝ) - (-1)) = id (1 / 4 : ℝ) - id (-1) ∧
    ¬ ContinuousAt (fun x ↦ discontinuousAdvectionSol x t) (t - 2) := by
  have hL : Tendsto (fun x ↦ discontinuousAdvectionSol x t)
      (nhdsWithin (t - 2) (Set.Iio (t - 2))) (nhds (-1)) := tendsto_const_nhds.congr' <| by
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [discontinuousAdvectionSol_apply]; split_ifs <;> first | rfl | linarith [mem_Iio.mp hx]
  have hR : Tendsto (fun x ↦ discontinuousAdvectionSol x t)
      (nhdsWithin (t - 2) (Set.Ioi (t - 2))) (nhds (1 / 4)) := tendsto_const_nhds.congr' <| by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : t - 2 < t - 1))] with x hx1 hx2
    rw [discontinuousAdvectionSol_apply]
    split_ifs <;> first | rfl | linarith [mem_Ioi.mp hx1, mem_Iio.mp hx2]
  have hs := (hasDerivAt_id' t).sub_const (2 : ℝ)
  exact ⟨hL, hR, hs, by rw [hs.deriv]; norm_num, fun hc ↦ by
    linarith [tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds) hL,
      tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds) hR]⟩
/-- Classical `u_t + u_x = 0` on all three open regions off `x = t - 2` and `x = t - 1`. -/
theorem discontinuousAdvectionSol_pde_off_interfaces {x t : ℝ} (h2 : x ≠ t - 2) (h1 : x ≠ t - 1) :
    DifferentiableAt ℝ (fun τ ↦ discontinuousAdvectionSol x τ) t ∧
      DifferentiableAt ℝ (fun ξ ↦ discontinuousAdvectionSol ξ t) x ∧
      deriv (fun τ ↦ discontinuousAdvectionSol x τ) t +
        deriv (fun ξ ↦ discontinuousAdvectionSol ξ t) x = 0 := by
  suffices ∃ dt dx : ℝ, HasDerivAt (fun τ ↦ discontinuousAdvectionSol x τ) dt t ∧
      HasDerivAt (fun ξ ↦ discontinuousAdvectionSol ξ t) dx x ∧ dt + dx = 0 by
    rcases this with ⟨dt, dx, hdt, hdx, hs⟩
    exact ⟨hdt.differentiableAt, hdx.differentiableAt, by rw [hdt.deriv, hdx.deriv, hs]⟩
  rcases lt_or_gt_of_ne h2 with hlt2 | hgt2
  · exact ⟨0, 0, (hasDerivAt_const t (-1 : ℝ)).congr_of_eventuallyEq (by
        filter_upwards [Ioi_mem_nhds (by linarith : x + 2 < t)] with τ hτ
        rw [discontinuousAdvectionSol_apply]; split_ifs <;> linarith [mem_Ioi.mp hτ]),
      (hasDerivAt_const x (-1 : ℝ)).congr_of_eventuallyEq (by
        filter_upwards [Iio_mem_nhds hlt2] with ξ hξ
        rw [discontinuousAdvectionSol_apply]; split_ifs <;> linarith [mem_Iio.mp hξ]), add_zero 0⟩
  · rcases lt_or_gt_of_ne h1 with hlt1 | hgt1
    · exact ⟨0, 0, (hasDerivAt_const t (1 / 4 : ℝ)).congr_of_eventuallyEq (by
          filter_upwards [Ioo_mem_nhds (by linarith : x + 1 < t) (by linarith : t < x + 2)]
            with τ hτ
          rw [discontinuousAdvectionSol_apply]; split_ifs <;> linarith [hτ.1, hτ.2]),
        (hasDerivAt_const x (1 / 4 : ℝ)).congr_of_eventuallyEq (by
          filter_upwards [Ioo_mem_nhds hgt2 hlt1] with ξ hξ
          rw [discontinuousAdvectionSol_apply]; split_ifs <;> linarith [hξ.1, hξ.2]), add_zero 0⟩
    · rcases smoothAdvectionSol_pde.2 x t with ⟨ht0, hx0, -⟩
      exact ⟨_, _, ht0.congr_of_eventuallyEq (by
          filter_upwards [Iio_mem_nhds (by linarith : t < x + 1)] with τ hτ
          rw [discontinuousAdvectionSol_apply, smoothAdvectionSol_apply]
          split_ifs <;> linarith [mem_Iio.mp hτ]),
        hx0.congr_of_eventuallyEq (by
          filter_upwards [Ioi_mem_nhds hgt1] with ξ hξ
          rw [discontinuousAdvectionSol_apply, smoothAdvectionSol_apply]
          split_ifs <;> linarith [mem_Ioi.mp hξ]), by ring⟩
private noncomputable def discAdvProfile (ξ : ℝ) : ℝ :=
  if ξ < -2 then -1 else if ξ ≤ -1 then 1 / 4 else 1 / 4 + (1 / 2) * Real.sin (Real.pi * ξ)
private lemma discAdvSol_eq_profile (x t : ℝ) :
    discontinuousAdvectionSol x t = discAdvProfile (x - t) := by
  simp only [discontinuousAdvectionSol_apply, discAdvProfile,
    show (x < t - 2) ↔ (x - t < -2) from ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
    show (x ≤ t - 1) ↔ (x - t ≤ -1) from ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩]
private lemma intervalIntegrable_discAdvProfile (α β : ℝ) :
    IntervalIntegrable discAdvProfile volume α β :=
  (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
    (Measurable.ite measurableSet_Iio measurable_const
      (Measurable.ite measurableSet_Iic measurable_const (by fun_prop))).aestronglyMeasurable
    (Eventually.of_forall fun ξ ↦ by
      dsimp only; rw [Real.norm_eq_abs]; dsimp [discAdvProfile]; split_ifs
      · norm_num
      · norm_num
      · rcases abs_le.mp (Real.abs_sin_le_one (Real.pi * ξ)) with ⟨hl, hr⟩
        exact abs_le.mpr ⟨by linarith, by linarith⟩)
/-- Weak integral conservation balance of `discontinuousAdvectionSol` on every `[a, b] × [t₁, t₂]`,
with explicit interval integrability on all four sides. -/
theorem discontinuousAdvectionSol_integral_conservation (a b t₁ t₂ : ℝ) :
    IntervalIntegrable (fun x ↦ discontinuousAdvectionSol x t₁) volume a b ∧
    IntervalIntegrable (fun x ↦ discontinuousAdvectionSol x t₂) volume a b ∧
    IntervalIntegrable (fun t ↦ discontinuousAdvectionSol a t) volume t₁ t₂ ∧
    IntervalIntegrable (fun t ↦ discontinuousAdvectionSol b t) volume t₁ t₂ ∧
    (∫ x in a..b, discontinuousAdvectionSol x t₂) -
        (∫ x in a..b, discontinuousAdvectionSol x t₁) +
        (∫ t in t₁..t₂, (discontinuousAdvectionSol b t - discontinuousAdvectionSol a t)) = 0 := by
  simp_rw [discAdvSol_eq_profile]
  have hi_x (t : ℝ) : IntervalIntegrable (fun x ↦ discAdvProfile (x - t)) volume a b := by
    simpa using (intervalIntegrable_discAdvProfile (a - t) (b - t)).comp_sub_right t
  have hi_t (x : ℝ) : IntervalIntegrable (fun t ↦ discAdvProfile (x - t)) volume t₁ t₂ := by
    simpa using (intervalIntegrable_discAdvProfile (x - t₁) (x - t₂)).comp_sub_left x
  refine ⟨hi_x t₁, hi_x t₂, hi_t a, hi_t b, ?_⟩
  rw [intervalIntegral.integral_sub (hi_t b) (hi_t a), intervalIntegral.integral_comp_sub_right,
    intervalIntegral.integral_comp_sub_right, intervalIntegral.integral_comp_sub_left,
    intervalIntegral.integral_comp_sub_left]
  linarith [intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_discAdvProfile (a - t₂) (b - t₂))
      (intervalIntegrable_discAdvProfile (b - t₂) (b - t₁)),
    intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_discAdvProfile (a - t₂) (a - t₁))
      (intervalIntegrable_discAdvProfile (a - t₁) (b - t₁))]
end DiscontinuousAdvection

/-! ### 3. Inviscid Burgers Equation, Characteristic Constancy, and Breaking Time -/
section InviscidBurgers
/-- Quadratic inviscid Burgers flux `f(u) = u ^ 2 / 2`. -/
noncomputable def burgersFlux (u : ℝ) : ℝ := u ^ 2 / 2
lemma burgersFlux_def (u : ℝ) : burgersFlux u = u ^ 2 / 2 := by rfl
@[simp, grind =] lemma burgersFlux_apply (u : ℝ) : burgersFlux u = u ^ 2 / 2 := by rfl
/-- Equivalence of conservative Burgers `u_t + (u^2 / 2)_x = 0` and quasilinear `u_t + u u_x = 0`
at any point `(x, t)` where `u` is jointly differentiable, bundling partial differentiability. -/
theorem burgers_conservative_iff_quasilinear {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hdiff : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ u p.1 p.2) (x, t)) :
    DifferentiableAt ℝ (fun τ ↦ u x τ) t ∧ DifferentiableAt ℝ (fun ξ ↦ u ξ t) x ∧
      DifferentiableAt ℝ (fun ξ ↦ burgersFlux (u ξ t)) x ∧
      (deriv (fun τ ↦ u x τ) t + deriv (fun ξ ↦ burgersFlux (u ξ t)) x = 0 ↔
        deriv (fun τ ↦ u x τ) t + u x t * deriv (fun ξ ↦ u ξ t) x = 0) := by
  rcases hasDerivAt_ray2D (x₀ := x) (t₀ := t) (c := 0) (s := 0) (by simpa using hdiff) with
    ⟨hx, ht, -⟩
  simp only [mul_zero, add_zero] at hx ht
  have hbf : HasDerivAt burgersFlux (u x t) (u x t) := by
    rw [funext burgersFlux_apply]
    exact ((hasDerivAt_pow 2 (u x t)).div_const 2).congr_deriv (by ring)
  have hc : HasDerivAt (fun ξ ↦ burgersFlux (u ξ t)) (u x t * deriv (fun ξ ↦ u ξ t) x) x := by
    simpa [Function.comp_def] using hbf.comp x hx.hasDerivAt
  exact ⟨ht, hx, hc.differentiableAt, by rw [hc.deriv]⟩
/-- Constancy of any `C^1` classical inviscid Burgers solution along its characteristic ray
`t ↦ (x₀ + u(x₀, 0) * t, t)` on `[0, T]`. -/
theorem burgers_const_along_characteristic {u : ℝ → ℝ → ℝ} {x₀ T : ℝ}
    (hC1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ u p.1 p.2))
    (hpde : ∀ t ∈ Set.Icc 0 T,
      deriv (fun τ ↦ u (x₀ + u x₀ 0 * t) τ) t +
        deriv (fun ξ ↦ burgersFlux (u ξ t)) (x₀ + u x₀ 0 * t) = 0) :
    ∀ t ∈ Set.Icc 0 T, u (x₀ + u x₀ 0 * t) t = u x₀ 0 := by
  let W : ℝ × ℝ → ℝ := fun p ↦ u p.1 p.2
  let a : ℝ → ℝ := fun τ ↦ fderiv ℝ W (x₀ + u x₀ 0 * τ, τ) (1, 0)
  have ha_cont : Continuous a :=
    ((hC1.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp (by fun_prop)
  let E : ℝ → ℝ := fun s ↦ Real.exp (∫ τ in (0 : ℝ)..s, a τ)
  have hE_d (s : ℝ) : HasDerivAt E (E s * a s) s := (Real.hasDerivAt_exp _).comp s
    (intervalIntegral.integral_hasDerivAt_right (ha_cont.intervalIntegrable 0 s)
      (ha_cont.stronglyMeasurableAtFilter volume (nhds s)) ha_cont.continuousAt)
  let φ : ℝ → ℝ := fun s ↦ (u (x₀ + u x₀ 0 * s) s - u x₀ 0) * E s
  have hφ_cont : Continuous φ :=
    ((hC1.continuous.comp (by fun_prop : Continuous fun s ↦ (x₀ + u x₀ 0 * s, s))).sub
      continuous_const).mul (Real.continuous_exp.comp
      (intervalIntegral.continuous_primitive ha_cont.intervalIntegrable 0))
  have hφ_d : ∀ s ∈ Set.Ioo 0 T, HasDerivAt φ 0 s := fun s hs ↦ by
    have hd := hC1.differentiable one_ne_zero (x₀ + u x₀ 0 * s, s)
    have hγ := (hasDerivAt_ray2D (x₀ := x₀) (t₀ := 0) (c := u x₀ 0) (s := s)
      (by simpa using hd)).2.2
    simp only [zero_add] at hγ
    have hq := (burgers_conservative_iff_quasilinear hd).2.2.2.mp (hpde s ⟨hs.1.le, hs.2.le⟩)
    have ha_s : a s = deriv (fun ξ ↦ u ξ s) (x₀ + u x₀ 0 * s) :=
      (hasDerivAt_partial_fst hd).deriv.symm
    exact (((hγ.sub_const (u x₀ 0)).congr_deriv
      (show _ = -(u (x₀ + u x₀ 0 * s) s - u x₀ 0) * a s by rw [ha_s]; linarith)).mul
      (hE_d s)).congr_deriv (by ring)
  intro t ht
  have heq := eq_of_continuousOn_hasDerivAt_zero ht.1 hφ_cont.continuousOn
    fun s hs ↦ hφ_d s ⟨hs.1, hs.2.trans_le ht.2⟩
  rw [show φ 0 = 0 by dsimp [φ]; rw [mul_zero, add_zero, sub_self, zero_mul]] at heq
  exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right (Real.exp_pos _).ne')
/-- Derivative formula `(π / 2) * cos(π x)`, global lower bound `-(π / 2)`, and attainment at `±1`
for `smoothAdvectionIC`. -/
theorem deriv_smoothAdvectionIC_properties :
    (∀ x : ℝ, HasDerivAt smoothAdvectionIC ((Real.pi / 2) * Real.cos (Real.pi * x)) x) ∧
    (∀ x : ℝ, deriv smoothAdvectionIC x = (Real.pi / 2) * Real.cos (Real.pi * x)) ∧
    (∀ x : ℝ, -(Real.pi / 2) ≤ deriv smoothAdvectionIC x) ∧
    deriv smoothAdvectionIC 1 = -(Real.pi / 2) ∧ deriv smoothAdvectionIC (-1) = -(Real.pi / 2) := by
  have hd (x : ℝ) : HasDerivAt smoothAdvectionIC ((Real.pi / 2) * Real.cos (Real.pi * x)) x := by
    have h := (smoothAdvectionSol_pde.2 x 0).2.1
    simp only [sub_zero, smoothAdvectionSol_zero_right] at h; exact h
  have hde (x : ℝ) : deriv smoothAdvectionIC x = (Real.pi / 2) * Real.cos (Real.pi * x) :=
    (hd x).deriv
  exact ⟨hd, hde, fun x ↦ by rw [hde]; nlinarith [Real.neg_one_le_cos (Real.pi * x), Real.pi_pos],
    by rw [hde, mul_one, Real.cos_pi]; ring,
    by rw [hde, mul_neg_one, Real.cos_neg, Real.cos_pi]; ring⟩
/-- Inviscid Burgers characteristic map `X_t(x₀) = x₀ + t * smoothAdvectionIC x₀`. -/
noncomputable def burgersCharMap (t x₀ : ℝ) : ℝ := x₀ + t * smoothAdvectionIC x₀
lemma burgersCharMap_def (t x₀ : ℝ) :
    burgersCharMap t x₀ = x₀ + t * smoothAdvectionIC x₀ := by rfl
@[simp, grind =] lemma burgersCharMap_apply (t x₀ : ℝ) :
    burgersCharMap t x₀ = x₀ + t * smoothAdvectionIC x₀ := by rfl
/-- Exact shock breaking time `t_break = 2 / π` for Burgers equation with `smoothAdvectionIC`. -/
noncomputable def burgersBreakingTime : ℝ := 2 / Real.pi
lemma burgersBreakingTime_def : burgersBreakingTime = 2 / Real.pi := by rfl
private lemma hasDerivAt_burgersCharMap (t x₀ : ℝ) :
    HasDerivAt (burgersCharMap t) (1 + t * deriv smoothAdvectionIC x₀) x₀ := by
  rw [funext (burgersCharMap_apply t), deriv_smoothAdvectionIC_properties.2.1]
  exact (hasDerivAt_id' x₀).add ((deriv_smoothAdvectionIC_properties.1 x₀).const_mul t)
/-- Pre-shock regularity: for `0 ≤ t < burgersBreakingTime`, `burgersCharMap t` is differentiable
with strictly positive derivative everywhere, hence `StrictMono` and `Injective`. -/
theorem strictMono_burgersCharMap {t : ℝ} (ht0 : 0 ≤ t) (htb : t < burgersBreakingTime) :
    Differentiable ℝ (burgersCharMap t) ∧ (∀ x₀ : ℝ, 0 < deriv (burgersCharMap t) x₀) ∧
      StrictMono (burgersCharMap t) ∧ Function.Injective (burgersCharMap t) := by
  have hpos (x₀ : ℝ) : 0 < deriv (burgersCharMap t) x₀ := by
    rw [(hasDerivAt_burgersCharMap t x₀).deriv]; have hpi := Real.pi_pos
    have hm := mul_lt_mul_of_pos_right (burgersBreakingTime_def ▸ htb)
      (show 0 < Real.pi / 2 by positivity)
    rw [show 2 / Real.pi * (Real.pi / 2) = 1 by field_simp [hpi.ne']] at hm
    nlinarith [deriv_smoothAdvectionIC_properties.2.2.1 x₀]
  have hsm := strictMono_of_deriv_pos hpos
  exact ⟨fun x₀ ↦ (hasDerivAt_burgersCharMap t x₀).differentiableAt, hpos, hsm, hsm.injective⟩
/-- Vanishing Jacobian of `burgersCharMap` at `t = burgersBreakingTime` (`x₀ = ±1`, with
`X_{t_break}(-1) ∈ (-1, 1)`) and overturning for `t > burgersBreakingTime`. -/
theorem burgersCharMap_breaking_and_overturning :
    deriv (burgersCharMap burgersBreakingTime) (-1) = 0 ∧
    deriv (burgersCharMap burgersBreakingTime) 1 = 0 ∧
    burgersCharMap burgersBreakingTime (-1) ∈ Set.Ioo (-1 : ℝ) 1 ∧
    ∀ t : ℝ, burgersBreakingTime < t →
      deriv (burgersCharMap t) (-1) < 0 ∧ deriv (burgersCharMap t) 1 < 0 := by
  have hpi := Real.pi_pos
  rcases deriv_smoothAdvectionIC_properties.2.2.2 with ⟨hd1, hdm1⟩
  have hloc : burgersCharMap burgersBreakingTime (-1) ∈ Set.Ioo (-1 : ℝ) 1 := by
    rw [burgersCharMap_apply, smoothAdvectionIC_apply, mul_neg_one, Real.sin_neg, Real.sin_pi,
      burgersBreakingTime_def]; simp only [neg_zero, mul_zero, add_zero, Set.mem_Ioo]
    have hlt : 2 / Real.pi * (1 / 4) < 2 := by
      rw [show 2 / Real.pi * (1 / 4) = 1 / (2 * Real.pi) by ring]
      exact (div_lt_iff₀ (by positivity)).mpr (by linarith [Real.pi_gt_three])
    exact ⟨by linarith [show 0 < 2 / Real.pi * (1 / 4) by positivity], by linarith⟩
  refine ⟨by rw [(hasDerivAt_burgersCharMap _ (-1)).deriv, hdm1, burgersBreakingTime_def]
             field_simp [hpi.ne']; ring,
    by rw [(hasDerivAt_burgersCharMap _ 1).deriv, hd1, burgersBreakingTime_def]
       field_simp [hpi.ne']; ring, hloc, fun t ht ↦ ?_⟩
  rw [(hasDerivAt_burgersCharMap t (-1)).deriv, (hasDerivAt_burgersCharMap t 1).deriv, hdm1, hd1]
  have hm := mul_lt_mul_of_pos_right (burgersBreakingTime_def ▸ ht)
    (show 0 < Real.pi / 2 by positivity)
  rw [show 2 / Real.pi * (Real.pi / 2) = 1 by field_simp [hpi.ne']] at hm
  exact ⟨by linarith, by linarith⟩
/-- Benchmark time bounds `3 / 10 < burgersBreakingTime < 11 / 10`. -/
theorem burgersBreakingTime_bounds :
    (3 : ℝ) / 10 < burgersBreakingTime ∧ burgersBreakingTime < (11 : ℝ) / 10 := by
  rw [burgersBreakingTime_def]; have hpi := Real.pi_pos
  exact ⟨(div_lt_div_iff₀ (by norm_num) hpi).mpr (by linarith [Real.pi_lt_four]),
    (div_lt_div_iff₀ hpi (by norm_num)).mpr (by linarith [Real.pi_gt_three])⟩
/-- Gradient catastrophe: for `T ≥ burgersBreakingTime`, no globally `C^1` classical solution of
`u_t + (u^2 / 2)_x = 0` on `ℝ × [0, T]` attains initial data `smoothAdvectionIC`. -/
theorem not_exists_classical_burgers_ge_break {T : ℝ} (hT : burgersBreakingTime ≤ T) :
    ¬ ∃ u : ℝ → ℝ → ℝ, ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ u p.1 p.2) ∧
      (∀ x₀ : ℝ, u x₀ 0 = smoothAdvectionIC x₀) ∧
      (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
        deriv (fun τ ↦ u x τ) t + deriv (fun ξ ↦ burgersFlux (u ξ t)) x = 0) := by
  rintro ⟨u, hC1, hic, hpde⟩; let tb := burgersBreakingTime
  have htb0 : 0 ≤ tb := by
    rw [show tb = burgersBreakingTime from rfl, burgersBreakingTime_def]; positivity
  have hconst (x₀ : ℝ) : u (burgersCharMap tb x₀) tb = smoothAdvectionIC x₀ := by
    have heq := burgers_const_along_characteristic (x₀ := x₀) (T := tb) hC1
      (fun t ht ↦ hpde _ t ⟨ht.1, ht.2.trans hT⟩) tb ⟨htb0, le_rfl⟩
    rwa [hic x₀, show x₀ + smoothAdvectionIC x₀ * tb = burgersCharMap tb x₀ by
      rw [burgersCharMap_apply]; ring] at heq
  have hchar := hasDerivAt_burgersCharMap tb (-1)
  rw [← hchar.deriv, burgersCharMap_breaking_and_overturning.1] at hchar
  have hu_d := (hasDerivAt_partial_fst
    (hC1.differentiable one_ne_zero (burgersCharMap tb (-1), tb))).differentiableAt
  have hd_lhs : HasDerivAt (fun x₀ ↦ u (burgersCharMap tb x₀) tb) 0 (-1) := by
    simpa [Function.comp_def] using (hu_d.hasDerivAt.comp (-1) hchar).congr_deriv (mul_zero _)
  have hd_rhs := deriv_smoothAdvectionIC_properties.1 (-1)
  rw [← hd_rhs.deriv, deriv_smoothAdvectionIC_properties.2.2.2.2, ← funext hconst] at hd_rhs
  linarith [hd_lhs.unique hd_rhs, Real.pi_pos]
end InviscidBurgers

/-! ### 4. Compressible Euler Equations and Solid-Wall Reflective Boundary Geometry -/
section CompressibleEulerAndWalls
/-- Standard diatomic ideal-gas adiabatic index `γ = 7 / 5` (`1.4`). -/
noncomputable def airGamma : ℝ := 7 / 5
lemma airGamma_def : airGamma = 7 / 5 := by rfl
/-- One-dimensional conservative Euler state `(ρ, ρ v, E)` in `ℝ × EuclideanSpace ℝ (Fin 1) × ℝ`. -/
noncomputable def consState1D (ρ v E : ℝ) : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ :=
  (ρ, WithLp.toLp 2 ![ρ * v], E)
lemma consState1D_def (ρ v E : ℝ) : consState1D ρ v E = (ρ, WithLp.toLp 2 ![ρ * v], E) := by rfl
@[simp, grind =] lemma consState1D_fst (ρ v E : ℝ) : (consState1D ρ v E).1 = ρ := by rfl
@[simp, grind =] lemma consState1D_momentum_zero (ρ v E : ℝ) :
    (consState1D ρ v E).2.1 0 = ρ * v := by rfl
@[simp, grind =] lemma consState1D_energy (ρ v E : ℝ) : (consState1D ρ v E).2.2 = E := by rfl
/-- Vector coordinates `[ρ, ρ v, E]` of `consState1D` via `CompressibleEuler.consToFin`. -/
@[simp] theorem consToFin_consState1D (ρ v E : ℝ) :
    consToFin (consState1D ρ v E) = ![ρ, ρ * v, E] :=
  ext_vec3 (by simp) (by simpa using consToFin_momentum_idx (consState1D ρ v E) 0)
    (by simpa using consToFin_last_idx (consState1D ρ v E))
/-- Equation-of-state bridge for 1D Euler (`ρ ≠ 0`). -/
theorem eulerPressureOfCons_consState1D (γ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (v E : ℝ) :
    velocityOfCons (consState1D ρ v E) 0 = v ∧
      eulerPressureOfCons γ (consState1D ρ v E) = (γ - 1) * (E - (1 / 2) * ρ * v ^ 2) :=
  ⟨by rw [velocityOfCons_apply, consState1D_momentum_zero, consState1D_fst,
        mul_div_cancel_left₀ v hρ],
   by rw [eulerPressureOfCons_def, consState1D_energy, consState1D_fst, euclidean1_norm_sq,
        consState1D_momentum_zero]; field_simp [hρ]⟩
/-- Componentwise bridge from `CompressibleEuler.eulerFlux γ 0` to `![ρ * v, p + ρ * v ^ 2,
v * (E + p)]` for `ρ ≠ 0`. -/
theorem eulerFlux1D_consToFin (γ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (v E : ℝ) :
    let p := eulerPressureOfCons γ (consState1D ρ v E)
    consToFin (eulerFlux γ 0 (consState1D ρ v E)) = ![ρ * v, p + ρ * v ^ 2, v * (E + p)] := by
  intro p; refine ext_vec3
    (by rw [consToFin_zero_idx, eulerFlux_fst, consState1D_momentum_zero, Matrix.cons_val_zero])
    ?_ ?_
  · have hm := consToFin_momentum_idx (eulerFlux γ 0 (consState1D ρ v E)) 0
    change consToFin (eulerFlux γ 0 (consState1D ρ v E)) 1 = _ at hm; rw [hm, eulerFlux_momentum]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, consState1D_momentum_zero,
      consState1D_fst, PiLp.single_apply, ↓reduceIte, mul_one, Matrix.cons_val_one,
      Matrix.cons_val_zero]; field_simp [hρ]; ring
  · have hl := consToFin_last_idx (eulerFlux γ 0 (consState1D ρ v E))
    change consToFin (eulerFlux γ 0 (consState1D ρ v E)) 2 = _ at hl
    rw [hl, eulerFlux_energy, consState1D_energy, consState1D_momentum_zero, consState1D_fst]
    simp only [Matrix.cons_val]; field_simp [hρ]; ring
/-- Quiescent unit-density 1D state `consState1D 1 0 (p / (airGamma - 1))` at pressure `p`. -/
noncomputable def blastWaveState (p : ℝ) : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ :=
  consState1D 1 0 (p / (airGamma - 1))
lemma blastWaveState_def (p : ℝ) : blastWaveState p = consState1D 1 0 (p / (airGamma - 1)) := by rfl
@[simp, grind =] lemma blastWaveState_fst (p : ℝ) : (blastWaveState p).1 = 1 := by rfl
/-- Piecewise-constant Colella–Woodward blast-wave initial profile on `(0, 1)`. -/
noncomputable def blastWaveIC (x : ℝ) : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ :=
  if x < 1 / 10 then blastWaveState 1000
  else if x < 9 / 10 then blastWaveState (1 / 100) else blastWaveState 100
lemma blastWaveIC_def (x : ℝ) :
    blastWaveIC x = if x < 1 / 10 then blastWaveState 1000
      else if x < 9 / 10 then blastWaveState (1 / 100) else blastWaveState 100 := by rfl
@[simp, grind =] lemma blastWaveIC_apply (x : ℝ) :
    blastWaveIC x = if x < 1 / 10 then blastWaveState 1000
      else if x < 9 / 10 then blastWaveState (1 / 100) else blastWaveState 100 := by rfl
/-- `1 < airGamma` and admissibility/pressure recovery for `blastWaveState` and `blastWaveIC`. -/
theorem blastWaveIC_mem_admissible :
    1 < airGamma ∧ (∀ p : ℝ, 0 < p → blastWaveState p ∈ eulerAdmissibleSet 1 ∧
      eulerPressureOfCons airGamma (blastWaveState p) = p) ∧
    (∀ x : ℝ, blastWaveIC x ∈ eulerAdmissibleSet 1) := by
  have hst : ∀ p : ℝ, 0 < p → blastWaveState p ∈ eulerAdmissibleSet 1 ∧
      eulerPressureOfCons airGamma (blastWaveState p) = p := fun p hp ↦
    ⟨by rw [mem_eulerAdmissibleSet_iff, blastWaveState_def, consState1D_fst, consState1D_energy,
          euclidean1_norm_sq, consState1D_momentum_zero, airGamma_def]
        have he : p / (7 / 5 - 1) - (1 * 0) ^ 2 / (2 * 1) = (5 / 2) * p := by ring
        exact ⟨zero_lt_one, by linarith⟩,
     by rw [blastWaveState_def, (eulerPressureOfCons_consState1D airGamma one_ne_zero _ _).2,
          airGamma_def]; ring⟩
  exact ⟨by rw [airGamma_def]; norm_num, hst,
    fun x ↦ by rw [blastWaveIC_apply]; split_ifs <;> exact (hst _ (by norm_num)).1⟩
private lemma consToFin_tuple2D (a b c d : ℝ) : consToFin (a, point2D b c, d) = ![a, b, c, d] :=
  ext_vec4 (consToFin_zero_idx _)
    (by simpa [point2D_zero] using (consToFin_momentum_idx (a, point2D b c, d) 0))
    (by simpa [point2D_one] using (consToFin_momentum_idx (a, point2D b c, d) 1))
    (by simpa using (consToFin_last_idx (a, point2D b c, d)))
/-- Two-dimensional conservative Euler state `(ρ, (ρ vx, ρ vy), E)`. -/
noncomputable def consState2D (ρ vx vy E : ℝ) : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  (ρ, point2D (ρ * vx) (ρ * vy), E)
lemma consState2D_def (ρ vx vy E : ℝ) :
    consState2D ρ vx vy E = (ρ, point2D (ρ * vx) (ρ * vy), E) := by rfl
@[simp, grind =] lemma consState2D_fst (ρ vx vy E : ℝ) : (consState2D ρ vx vy E).1 = ρ := by rfl
@[simp, grind =] lemma consState2D_momentum_zero (ρ vx vy E : ℝ) :
    (consState2D ρ vx vy E).2.1 0 = ρ * vx := by rw [consState2D_def, point2D_zero]
@[simp, grind =] lemma consState2D_momentum_one (ρ vx vy E : ℝ) :
    (consState2D ρ vx vy E).2.1 1 = ρ * vy := by rw [consState2D_def, point2D_one]
@[simp, grind =] lemma consState2D_energy (ρ vx vy E : ℝ) :
    (consState2D ρ vx vy E).2.2 = E := by rfl
/-- Vector coordinates `[ρ, ρ vx, ρ vy, E]` of `consState2D` via `CompressibleEuler.consToFin`. -/
@[simp] theorem consToFin_consState2D (ρ vx vy E : ℝ) :
    consToFin (consState2D ρ vx vy E) = ![ρ, ρ * vx, ρ * vy, E] :=
  consState2D_def ρ vx vy E ▸ consToFin_tuple2D _ _ _ _
/-- Equation-of-state and velocity recovery for 2D Euler (`ρ ≠ 0`). -/
theorem eulerPressureOfCons_consState2D (γ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (vx vy E : ℝ) :
    velocityOfCons (consState2D ρ vx vy E) = point2D vx vy ∧
      eulerPressureOfCons γ (consState2D ρ vx vy E) =
        (γ - 1) * (E - (1 / 2) * ρ * (vx ^ 2 + vy ^ 2)) :=
  ⟨ext_fin2
    (by rw [velocityOfCons_apply, consState2D_momentum_zero, consState2D_fst, point2D_zero,
      mul_div_cancel_left₀ vx hρ])
    (by rw [velocityOfCons_apply, consState2D_momentum_one, consState2D_fst, point2D_one,
      mul_div_cancel_left₀ vy hρ]),
   by rw [eulerPressureOfCons_def, consState2D_energy, consState2D_fst, euclidean2_norm_sq,
        consState2D_momentum_zero, consState2D_momentum_one]; field_simp [hρ]⟩
/-- Horizontal and vertical 2D Euler fluxes `f(u)` and `g(u)` via `eulerFlux γ 0` and
`eulerFlux γ 1` (`ρ ≠ 0`). -/
theorem eulerFlux2D_consState2D (γ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (vx vy E : ℝ) :
    let U := consState2D ρ vx vy E
    let p := eulerPressureOfCons γ U
    eulerFlux γ 0 U = (ρ * vx, point2D (p + ρ * vx ^ 2) (ρ * vx * vy), vx * (E + p)) ∧
    eulerFlux γ 1 U = (ρ * vy, point2D (ρ * vx * vy) (p + ρ * vy ^ 2), vy * (E + p)) ∧
    consToFin (eulerFlux γ 0 U) = ![ρ * vx, p + ρ * vx ^ 2, ρ * vx * vy, vx * (E + p)] ∧
    consToFin (eulerFlux γ 1 U) = ![ρ * vy, ρ * vx * vy, p + ρ * vy ^ 2, vy * (E + p)] := by
  intro U p
  have h0 : eulerFlux γ 0 U = (ρ * vx, point2D (p + ρ * vx ^ 2) (ρ * vx * vy), vx * (E + p)) :=
    Prod.ext (by rw [eulerFlux_fst, consState2D_momentum_zero]) (Prod.ext (ext_fin2
      (by rw [eulerFlux_momentum]; simp only [U, p, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            consState2D_momentum_zero, consState2D_fst, PiLp.single_apply, ↓reduceIte, mul_one,
            point2D_zero]; field_simp [hρ]; ring)
      (by rw [eulerFlux_momentum]; simp only [U, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            consState2D_momentum_zero, consState2D_momentum_one, consState2D_fst, PiLp.single_apply,
            one_ne_zero, ↓reduceIte, mul_zero, add_zero, point2D_one]; field_simp [hρ]))
      (by rw [eulerFlux_energy]; dsimp only [U, p]; rw [consState2D_energy,
          consState2D_momentum_zero, consState2D_fst]; field_simp [hρ]))
  have h1 : eulerFlux γ 1 U = (ρ * vy, point2D (ρ * vx * vy) (p + ρ * vy ^ 2), vy * (E + p)) :=
    Prod.ext (by rw [eulerFlux_fst, consState2D_momentum_one]) (Prod.ext (ext_fin2
      (by rw [eulerFlux_momentum]; simp only [U, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            consState2D_momentum_zero, consState2D_momentum_one, consState2D_fst, PiLp.single_apply,
            zero_ne_one, ↓reduceIte, mul_zero, add_zero, point2D_zero]; field_simp [hρ])
      (by rw [eulerFlux_momentum]; simp only [U, p, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            consState2D_momentum_one, consState2D_fst, PiLp.single_apply, ↓reduceIte, mul_one,
            point2D_one]; field_simp [hρ]; ring))
      (by rw [eulerFlux_energy]; dsimp only [U, p]; rw [consState2D_energy,
          consState2D_momentum_one, consState2D_fst]; field_simp [hρ]))
  exact ⟨h0, h1, h0.symm ▸ consToFin_tuple2D _ _ _ _, h1.symm ▸ consToFin_tuple2D _ _ _ _⟩
/-- Post-shock Mach-10 state `(ρ, vx, vy, E) = (8, 33 / 4, 0, 1127 / 2)` for Double Mach. -/
noncomputable def doubleMachPostShock : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  consState2D 8 (33 / 4) 0 (1127 / 2)
lemma doubleMachPostShock_def : doubleMachPostShock = consState2D 8 (33 / 4) 0 (1127 / 2) := by rfl
@[simp, grind =] lemma doubleMachPostShock_fst : doubleMachPostShock.1 = 8 := by rfl
/-- Pre-shock quiescent state `(ρ, vx, vy, E) = (7 / 5, 0, 0, 5 / 2)` for Double Mach. -/
noncomputable def doubleMachPreShock : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  consState2D (7 / 5) 0 0 (5 / 2)
lemma doubleMachPreShock_def : doubleMachPreShock = consState2D (7 / 5) 0 0 (5 / 2) := by rfl
@[simp, grind =] lemma doubleMachPreShock_fst : doubleMachPreShock.1 = 7 / 5 := by rfl
/-- Admissibility and pressures (`233 / 2` and `1`) of the Double Mach Reflection states. -/
theorem doubleMachStates_mem_admissible :
    doubleMachPostShock ∈ eulerAdmissibleSet 2 ∧ doubleMachPreShock ∈ eulerAdmissibleSet 2 ∧
    eulerPressureOfCons airGamma doubleMachPostShock = 233 / 2 ∧
    eulerPressureOfCons airGamma doubleMachPreShock = 1 :=
  ⟨by rw [mem_eulerAdmissibleSet_iff, doubleMachPostShock_def, consState2D_fst, consState2D_energy,
        euclidean2_norm_sq, consState2D_momentum_zero, consState2D_momentum_one]; norm_num,
   by rw [mem_eulerAdmissibleSet_iff, doubleMachPreShock_def, consState2D_fst, consState2D_energy,
        euclidean2_norm_sq, consState2D_momentum_zero, consState2D_momentum_one]; norm_num,
   by rw [doubleMachPostShock_def, (eulerPressureOfCons_consState2D airGamma (by norm_num) _ _ _).2,
        airGamma_def]; norm_num,
   by rw [doubleMachPreShock_def, (eulerPressureOfCons_consState2D airGamma (by norm_num) _ _ _).2,
        airGamma_def]; norm_num⟩
/-- Rotated wall-normal velocity component `v^n = ⟪v, unitNormal2D cStar pWall⟫`. -/
noncomputable def normalVel (c p v : EuclideanSpace ℝ (Fin 2)) : ℝ := inner ℝ v (unitNormal2D c p)
lemma normalVel_def (c p v : EuclideanSpace ℝ (Fin 2)) :
    normalVel c p v = inner ℝ v (unitNormal2D c p) := by rfl
@[simp, grind =] lemma normalVel_apply (c p v : EuclideanSpace ℝ (Fin 2)) :
    normalVel c p v = inner ℝ v (unitNormal2D c p) := by rfl
/-- Rotated wall-tangential velocity component `v^t = ⟪v, unitTangent2D cStar pWall⟫`. -/
noncomputable def tangentVel (c p v : EuclideanSpace ℝ (Fin 2)) : ℝ := inner ℝ v (unitTangent2D c p)
lemma tangentVel_def (c p v : EuclideanSpace ℝ (Fin 2)) :
    tangentVel c p v = inner ℝ v (unitTangent2D c p) := by rfl
@[simp, grind =] lemma tangentVel_apply (c p v : EuclideanSpace ℝ (Fin 2)) :
    tangentVel c p v = inner ℝ v (unitTangent2D c p) := by rfl
/-- Cartesian velocity reconstructed from rotated components `(vn, vt)` in the boundary frame. -/
noncomputable def velFromRotated (c p : EuclideanSpace ℝ (Fin 2)) (vn vt : ℝ) :
    EuclideanSpace ℝ (Fin 2) := vt • unitTangent2D c p + vn • unitNormal2D c p
lemma velFromRotated_def (c p : EuclideanSpace ℝ (Fin 2)) (vn vt : ℝ) :
    velFromRotated c p vn vt = vt • unitTangent2D c p + vn • unitNormal2D c p := by rfl
@[simp, grind =] lemma velFromRotated_apply (c p : EuclideanSpace ℝ (Fin 2)) (vn vt : ℝ)
    (i : Fin 2) : velFromRotated c p vn vt i = vt * unitTangent2D c p i + vn * unitNormal2D c p i :=
  by rfl
/-- Conservative 2D Euler state reconstructed from rotated primitive variables `(ρ, vn, vt, p)`. -/
noncomputable def consFromRotatedPrim (γ : ℝ) (c q : EuclideanSpace ℝ (Fin 2)) (ρ vn vt p : ℝ) :
    ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  (ρ, ρ • velFromRotated c q vn vt, p / (γ - 1) + (1 / 2) * ρ * (vn ^ 2 + vt ^ 2))
lemma consFromRotatedPrim_def (γ : ℝ) (c q : EuclideanSpace ℝ (Fin 2)) (ρ vn vt p : ℝ) :
    consFromRotatedPrim γ c q ρ vn vt p =
      (ρ, ρ • velFromRotated c q vn vt, p / (γ - 1) + (1 / 2) * ρ * (vn ^ 2 + vt ^ 2)) := by rfl
@[simp, grind =] lemma consFromRotatedPrim_fst (γ : ℝ) (c q : EuclideanSpace ℝ (Fin 2))
    (ρ vn vt p : ℝ) : (consFromRotatedPrim γ c q ρ vn vt p).1 = ρ := by rfl
@[simp, grind =] lemma consFromRotatedPrim_momentum (γ : ℝ) (c q : EuclideanSpace ℝ (Fin 2))
    (ρ vn vt p : ℝ) : (consFromRotatedPrim γ c q ρ vn vt p).2.1 = ρ • velFromRotated c q vn vt :=
  by rfl
@[simp, grind =] lemma consFromRotatedPrim_energy (γ : ℝ) (c q : EuclideanSpace ℝ (Fin 2))
    (ρ vn vt p : ℝ) : (consFromRotatedPrim γ c q ρ vn vt p).2.2 =
      p / (γ - 1) + (1 / 2) * ρ * (vn ^ 2 + vt ^ 2) := by rfl
/-- Orthonormal boundary-frame bijection and squared-speed invariance (`cStar ≠ pWall`). -/
theorem velFromRotated_normalVel_tangentVel {cStar pWall : EuclideanSpace ℝ (Fin 2)}
    (hne : cStar ≠ pWall) (v : EuclideanSpace ℝ (Fin 2)) (vn vt : ℝ) :
    velFromRotated cStar pWall (normalVel cStar pWall v) (tangentVel cStar pWall v) = v ∧
    normalVel cStar pWall (velFromRotated cStar pWall vn vt) = vn ∧
    tangentVel cStar pWall (velFromRotated cStar pWall vn vt) = vt ∧
    ‖velFromRotated cStar pWall vn vt‖ ^ 2 = vn ^ 2 + vt ^ 2 := by
  have hvn : normalVel cStar pWall (velFromRotated cStar pWall vn vt) = vn := by
    rw [normalVel_apply, velFromRotated_def, inner_add_left, inner_smul_left, inner_smul_left,
      RCLike.conj_to_real, RCLike.conj_to_real, inner_unitTangent2D_unitNormal2D,
      real_inner_self_eq_norm_sq, norm_unitNormal2D hne]; ring
  have hvt : tangentVel cStar pWall (velFromRotated cStar pWall vn vt) = vt := by
    rw [tangentVel_apply, velFromRotated_def, inner_add_left, inner_smul_left, inner_smul_left,
      RCLike.conj_to_real, RCLike.conj_to_real, inner_unitNormal2D_unitTangent2D,
      real_inner_self_eq_norm_sq, norm_unitTangent2D hne]; ring
  exact ⟨by rw [velFromRotated_def, normalVel_apply, tangentVel_apply]
            exact tangent_add_normal_smul_eq hne v, hvn, hvt,
    by rw [norm_sq_eq_tangent_sq_add_normal_sq hne, ← normalVel_apply, ← tangentVel_apply, hvn, hvt,
         add_comm]⟩
/-- Recovery of velocity, kinetic energy, and pressure for `consFromRotatedPrim`. -/
theorem consFromRotatedPrim_recovery {γ : ℝ} (hγ : γ ≠ 1)
    {cStar pWall : EuclideanSpace ℝ (Fin 2)} (hne : cStar ≠ pWall) {ρ : ℝ} (hρ : ρ ≠ 0)
    (vn vt p : ℝ) :
    velocityOfCons (consFromRotatedPrim γ cStar pWall ρ vn vt p) =
      velFromRotated cStar pWall vn vt ∧
    kineticEnergyOfCons (consFromRotatedPrim γ cStar pWall ρ vn vt p) =
      (1 / 2) * ρ * (vn ^ 2 + vt ^ 2) ∧
    eulerPressureOfCons γ (consFromRotatedPrim γ cStar pWall ρ vn vt p) = p := by
  have hvel : velocityOfCons (consFromRotatedPrim γ cStar pWall ρ vn vt p) =
      velFromRotated cStar pWall vn vt := by
    rw [velocityOfCons_def, consFromRotatedPrim_fst, consFromRotatedPrim_momentum, smul_smul,
      inv_mul_cancel₀ hρ, one_smul]
  have hkin : kineticEnergyOfCons (consFromRotatedPrim γ cStar pWall ρ vn vt p) =
      (1 / 2) * ρ * (vn ^ 2 + vt ^ 2) := by
    rw [kineticEnergyOfCons_eq_half_mul_norm_velocity_sq (by simpa using hρ),
      consFromRotatedPrim_fst, hvel, (velFromRotated_normalVel_tangentVel hne 0 vn vt).2.2.2]
  refine ⟨hvel, hkin, ?_⟩
  rw [eulerPressureOfCons_eq_mul_internalEnergyOfCons, internalEnergyOfCons_def,
    consFromRotatedPrim_energy, hkin]; field_simp [sub_ne_zero.mpr hγ]; ring
/-- Directional 2D inviscid Euler flux `n_0 • f(U) + n_1 • g(U)` along `n ∈ ℝ²`. -/
noncomputable def directionalEulerFlux2D (γ : ℝ) (n : EuclideanSpace ℝ (Fin 2))
    (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  n 0 • eulerFlux γ 0 U + n 1 • eulerFlux γ 1 U
lemma directionalEulerFlux2D_def (γ : ℝ) (n : EuclideanSpace ℝ (Fin 2)) (U) :
    directionalEulerFlux2D γ n U = n 0 • eulerFlux γ 0 U + n 1 • eulerFlux γ 1 U := by rfl
@[simp, grind =] lemma directionalEulerFlux2D_apply (γ : ℝ) (n : EuclideanSpace ℝ (Fin 2)) (U) :
    directionalEulerFlux2D γ n U = n 0 • eulerFlux γ 0 U + n 1 • eulerFlux γ 1 U := by rfl
/-- Directional 2D Euler flux identity `(ρ * vn, (ρ * vn) • v + p • n, vn * (E + p))` (`ρ ≠ 0`). -/
theorem directionalEulerFlux2D_consState2D (γ : ℝ) (n : EuclideanSpace ℝ (Fin 2))
    {ρ : ℝ} (hρ : ρ ≠ 0) (vx vy E : ℝ) :
    let U := consState2D ρ vx vy E
    let v := point2D vx vy
    let vn := inner ℝ v n
    let p := eulerPressureOfCons γ U
    directionalEulerFlux2D γ n U = (ρ * vn, (ρ * vn) • v + p • n, vn * (E + p)) := by
  intro U v vn p
  have hvn : vn = vx * n 0 + vy * n 1 := by
    rw [show vn = inner ℝ v n from rfl, euclidean2_inner, point2D_zero, point2D_one]
  rcases eulerFlux2D_consState2D γ hρ vx vy E with ⟨h0, h1, -, -⟩
  rw [directionalEulerFlux2D_apply, h0, h1]
  refine Prod.ext (by change n 0 * (ρ * vx) + n 1 * (ρ * vy) = ρ * vn; rw [hvn]; ring)
    (Prod.ext (ext_fin2 ?_ ?_) (by
      change n 0 * (vx * (E + p)) + n 1 * (vy * (E + p)) = vn * (E + p); rw [hvn]; ring))
  · change n 0 * (p + ρ * vx ^ 2) + n 1 * (ρ * vx * vy) = ρ * vn * vx + p * n 0; rw [hvn]; ring
  · change n 0 * (ρ * vx * vy) + n 1 * (p + ρ * vy ^ 2) = ρ * vn * vy + p * n 1; rw [hvn]; ring
/-- Solid-wall slip boundary flux (`v^n = 0`): tangential velocity projection and pure normal
pressure flux `(0, p • unitNormal2D cStar pWall, 0)` (`![0, p * n_0, p * n_1, 0]`). -/
theorem directionalEulerFlux2D_solidWall (γ : ℝ) {cStar pWall : EuclideanSpace ℝ (Fin 2)}
    (hne : cStar ≠ pWall) {ρ vx vy : ℝ} (hρ : ρ ≠ 0) (E : ℝ)
    (hvn : normalVel cStar pWall (point2D vx vy) = 0) :
    let U := consState2D ρ vx vy E
    let n := unitNormal2D cStar pWall
    let p := eulerPressureOfCons γ U
    point2D vx vy = tangentVel cStar pWall (point2D vx vy) • unitTangent2D cStar pWall ∧
      directionalEulerFlux2D γ n U = (0, p • n, 0) ∧
      consToFin (directionalEulerFlux2D γ n U) = ![0, p * n 0, p * n 1, 0] := by
  intro U n p
  have hd := directionalEulerFlux2D_consState2D γ n hρ vx vy E
  dsimp only [U, n, p] at hd ⊢
  rw [← normalVel_apply cStar pWall (point2D vx vy), hvn, mul_zero, zero_smul, zero_add,
    zero_mul] at hd
  exact ⟨by rw [tangentVel_apply]; exact (reflective_tangent_smul_eq hne hvn).symm, hd,
    hd ▸ ext_vec4 (consToFin_zero_idx _) (consToFin_momentum_idx (0, p • n, (0 : ℝ)) 0)
      (consToFin_momentum_idx (0, p • n, (0 : ℝ)) 1) (consToFin_last_idx (0, p • n, (0 : ℝ)))⟩
/-- Ghost-state normal-velocity reflection `(vn, vt) ↦ (-vn, vt)` preserves density, kinetic,
total, and internal energy, pressure, and admissibility while negating `normalVel`. -/
theorem consFromRotatedPrim_reflect_invariance {γ : ℝ} (hγ : γ ≠ 1)
    {cStar pWall : EuclideanSpace ℝ (Fin 2)} (hne : cStar ≠ pWall) {ρ : ℝ} (hρ : ρ ≠ 0)
    (vn vt p : ℝ) :
    let U := consFromRotatedPrim γ cStar pWall ρ vn vt p
    let Urefl := consFromRotatedPrim γ cStar pWall ρ (-vn) vt p
    Urefl.1 = U.1 ∧ Urefl.2.2 = U.2.2 ∧
    kineticEnergyOfCons Urefl = kineticEnergyOfCons U ∧
    internalEnergyOfCons Urefl = internalEnergyOfCons U ∧
    eulerPressureOfCons γ Urefl = eulerPressureOfCons γ U ∧
    normalVel cStar pWall (velocityOfCons Urefl) = -vn ∧
    tangentVel cStar pWall (velocityOfCons Urefl) = vt ∧
    (U ∈ eulerAdmissibleSet 2 ↔ Urefl ∈ eulerAdmissibleSet 2) := by
  intro U Urefl
  rcases consFromRotatedPrim_recovery hγ hne hρ vn vt p with ⟨_, hkin, hpres⟩
  rcases consFromRotatedPrim_recovery hγ hne hρ (-vn) vt p with ⟨hvelR, hkinR, hpresR⟩
  rcases velFromRotated_normalVel_tangentVel hne 0 (-vn) vt with ⟨-, hvnR, hvtR, -⟩
  have henergy : Urefl.2.2 = U.2.2 := by simp only [U, Urefl, consFromRotatedPrim_energy]; ring
  have hkin_eq : kineticEnergyOfCons Urefl = kineticEnergyOfCons U := by
    dsimp only [U, Urefl]; rw [hkinR, hkin]; ring
  have hint_eq : internalEnergyOfCons Urefl = internalEnergyOfCons U := by
    rw [internalEnergyOfCons_def, internalEnergyOfCons_def, henergy, hkin_eq]
  refine ⟨rfl, henergy, hkin_eq, hint_eq, by dsimp only [U, Urefl]; rw [hpresR, hpres],
    by dsimp only [Urefl]; rw [hvelR, hvnR], by dsimp only [Urefl]; rw [hvelR, hvtR], ?_⟩
  rw [mem_eulerAdmissibleSet_iff, mem_eulerAdmissibleSet_iff, ← kineticEnergyOfCons_def,
    ← kineticEnergyOfCons_def, ← internalEnergyOfCons_def, ← internalEnergyOfCons_def, hint_eq]
  rfl
end CompressibleEulerAndWalls
end Papers.arxiv_2501_17103.BenchmarkPDE
