module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harsh Choudhary, Sven Leyffer, Dominic
   Yang, "An Alternating Direction Method of Multipliers for Topology Optimization",
   arXiv:2509.19888 (v2), https://arxiv.org/abs/2509.19888v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.BigM.IntervalIndicator
public import TauCeti.Analysis.BoundedVariation.Perimeter
public import TauCeti.Analysis.PDE.DirichletProblem

/-!
# Continuous Heat-Sink Topology Optimization Problem

This module formalizes the infinite-dimensional PDE-constrained heat-sink topology optimization
problem from Section 1 of Harsh Choudhary,
Sven Leyffer, and Dominic Yang, *"An Alternating Direction Method of Multipliers for Topology
Optimization"* (`arXiv:2509.19888v2`), together with the continuous Solid Isotropic Material with
Penalization (SIMP) conductivity law introduced in Section 2 (`k(v) = δ + (1 - δ) v^p`). The
Section 3 two-dimensional unit-square mixed Dirichlet–Neumann model geometry, Sobolev subspaces, and
non-degenerate witnesses live in `Papers.arxiv_2509_19888.UnitSquareModel`.

The continuous problem seeks a binary material distribution `w : Ω → {0, 1}` of bounded variation
satisfying a volume budget `∫_Ω w ≤ V_max` and a temperature state `u` solving the isotropic
divergence-form elliptic boundary-value problem `-∇ · (k(w) ∇u) = F` in `Ω`, with homogeneous
Dirichlet conditions `u = 0` on `∂Ω_D` and homogeneous Neumann conditions `-k(w) ∇u · n = 0` on
`∂Ω_N`, so as to minimize thermal compliance plus a total-variation regularizer:
`J(w) = ∫_Ω F u + α |Dw|(Ω)`.

## Main declarations

* **Two-material and SIMP conductivity laws**:
  * `Papers.arxiv_2509_19888.twoMaterialConductivity`: affine two-material interpolation
    `k₀ (1 - θ) + k₁ θ`, with endpoint evaluations `twoMaterialConductivity_zero` and
    `twoMaterialConductivity_one`, monotonicity `twoMaterialConductivity_mono` and
    `twoMaterialConductivity_strictMono`, convex-hull bounds `twoMaterialConductivity_mem_Icc`,
    and strict positivity `twoMaterialConductivity_pos`.
  * `Papers.arxiv_2509_19888.simpConductivity`: SIMP power-law interpolation
    `δ + (1 - δ) θ ^ p`, with endpoint evaluations `simpConductivity_zero` and
    `simpConductivity_one`, binary interpolation exactness
    `IsBinary.simpConductivity_eq_twoMaterialConductivity`, monotonicity
    `simpConductivity_monoOn_Icc` and `simpConductivity_strictMonoOn_Icc`, bounds
    `simpConductivity_mem_Icc` and `simpConductivity_pos`, and strict intermediate-density
    penalization `simpConductivity_lt_twoMaterialConductivity` alongside the binary equality
    characterization `simpConductivity_eq_twoMaterialConductivity_iff_isBinary`.
* **Bounded-variation and volume-constrained design admissibility**:
  * `Papers.arxiv_2509_19888.realTotalVariationOn` and `Papers.arxiv_2509_19888.realPerimeter`:
    real-valued distributional total variation `|Dw|(Ω)` and De Giorgi perimeter `P(s; Ω)` on an
    open domain `Ω`, related on set indicators by `realTotalVariationOn_indicator_one`.
  * `Papers.arxiv_2509_19888.IsAdmissibleBinaryDesign` and
    `Papers.arxiv_2509_19888.IsAdmissibleRelaxedDesign`: integrable BV designs satisfying
    `w(x) ∈ {0, 1}` (respectively `w(x) ∈ [0, 1]`), `∫_Ω w ≤ vMax`, and finite total variation
    `totalVariationOn μ Ω w ≠ ⊤`, with inclusion
    `IsAdmissibleBinaryDesign.isAdmissibleRelaxedDesign`, indicator characterization via finite
    perimeter `isAdmissibleBinaryDesign_indicator_one`, and convexity of the relaxed design class
    `convex_setOf_isAdmissibleRelaxedDesign`.
* **Weak mixed Dirichlet–Neumann elliptic state equation and compliance**:
  * `Papers.arxiv_2509_19888.IsWeakMixedEllipticState`: weak variational formulation of
    `-∇ · (κ ∇u) = F` in `Ω` with homogeneous Dirichlet conditions encoded by a closed trial/test
    subspace `V_D ≤ W^{1,2}(Ω)` and natural homogeneous Neumann conditions on the complementary
    boundary, bridged to `TauCeti.PDE.IsWeakSolutionDirichlet` on `W^{1,2}_0(Ω)` via
    `isWeakMixedEllipticState_w1p0Submodule_iff`.
  * `Papers.arxiv_2509_19888.existsUnique_isWeakMixedEllipticState`: Lax–Milgram existence and
    uniqueness of the weak elliptic state in `V_D` under measurable positive conductivity bounds
    and a Poincaré inequality on `V_D`, together with the `H¹` stability bound
    `IsWeakMixedEllipticState.norm_le_of_poincare` and specializations to two-material designs
    (`existsUnique_isWeakMixedEllipticState_twoMaterialConductivity`,
    `IsAdmissibleBinaryDesign.existsUnique_weakState`) and SIMP relaxed controls
    (`existsUnique_isWeakMixedEllipticState_simpConductivity`,
    `IsAdmissibleRelaxedDesign.existsUnique_weakState_simpConductivity`).
  * `Papers.arxiv_2509_19888.continuousCompliance` and
    `Papers.arxiv_2509_19888.continuousHeatSinkObj`: continuous thermal compliance `∫_Ω F u` and
    TV-regularized heat-sink objective `∫_Ω F u + α |Dw|(Ω)`, with symmetric energy-form
    compliance identity `IsWeakMixedEllipticState.continuousCompliance_eq_energyFormH1`,
    gradient-energy identity `IsWeakMixedEllipticState.continuousCompliance_eq_setIntegral_grad_sq`,
    Betti reciprocity `IsWeakMixedEllipticState.continuousCompliance_reciprocity`, and nonnegativity
    `IsWeakMixedEllipticState.continuousHeatSinkObj_nonneg`.
  * `Papers.arxiv_2509_19888.IsContinuousHeatSinkFeasible`,
    `Papers.arxiv_2509_19888.IsContinuousHeatSinkOpt`, and
    `Papers.arxiv_2509_19888.IsContinuousHeatSinkOpt.nonneg`: continuous heat-sink feasibility,
    global optimality for `\eqref{eq:original_prob}`, and objective nonnegativity under
    `0 ≤ k₀, k₁` and `0 ≤ α`.

## Source correspondence

* `sn-article.tex` (v2):
  * Section 1:
    * `\label{eq:original_prob_a}`: `realTotalVariationOn`, `continuousCompliance`,
      `continuousHeatSinkObj`, `IsWeakMixedEllipticState.continuousHeatSinkObj_eq_energy_add_tv`,
      `IsContinuousHeatSinkFeasible`, `IsContinuousHeatSinkOpt`, `IsContinuousHeatSinkOpt.nonneg`.
    * `\label{eq:original_prob_b}`, `\label{eq:original_prob_e}`:
      `IsWeakMixedEllipticState`, `isWeakMixedEllipticState_iff_setIntegral`,
      `isWeakMixedEllipticState_w1p0Submodule_iff`, `existsUnique_isWeakMixedEllipticState`.
    * `\label{eq:original_prob_d}`: `twoMaterialConductivity`,
      `existsUnique_isWeakMixedEllipticState_twoMaterialConductivity`,
      `IsAdmissibleBinaryDesign.existsUnique_weakState`.
    * `\label{eq:original_prob_f}`: `IsAdmissibleBinaryDesign`, `IsAdmissibleRelaxedDesign`,
      `isAdmissibleBinaryDesign_indicator_one`, `convex_setOf_isAdmissibleRelaxedDesign`.
  * Section 2 (SIMP conductivity law, line 246): `simpConductivity`,
    `IsBinary.simpConductivity_eq_twoMaterialConductivity`,
    `simpConductivity_lt_twoMaterialConductivity`,
    `simpConductivity_eq_twoMaterialConductivity_iff_isBinary`,
    `existsUnique_isWeakMixedEllipticState_simpConductivity`.
  * Section 3 (unit-square model problem geometry, line 342): formalized in
    `Papers.arxiv_2509_19888.UnitSquareModel`.

## Formalization notes

* Formalization note on `sn-article.tex` (v2), line 210: immediately after
  `\eqref{eq:original_prob}`, the prose reads `"where \partial\Omega_D and \partial\Omega_D denote
  Dirichlet and Neumann boundaries, respectively"`, repeating `\partial\Omega_D` in place of
  `\partial\Omega_N`, whereas equations `\eqref{eq:original_prob_c}` and
  `\eqref{eq:original_prob_e}` write `\partial\Omega_N` for the Neumann boundary and
  `\partial\Omega_D` for the Dirichlet boundary. In the weak Sobolev
  formulation below, the homogeneous Dirichlet condition on `∂Ω_D` is carried by a closed linear
  subspace `V_D ≤ W^{1,2}(Ω)` and the homogeneous Neumann condition `-k(w) ∇u · n = 0` on `∂Ω_N`
  enters naturally via vanishing of the boundary flux against test functions in `V_D`, while on
  `[0, 1]²` the geometric sets `westNorthDirichletBoundary` and `southEastNeumannBoundary` (in
  `Papers.arxiv_2509_19888.UnitSquareModel`) explicitly partition `∂((0, 1)²)` up to their two
  transition corners.
* Formalization note on `\eqref{eq:original_prob_a}`: for `{0, 1}`-valued designs `w`, the formal
  expression `∫_Ω |∇w(x)| dx` represents the distributional bounded-variation seminorm `|Dw|(Ω)`
  (equal to De Giorgi's perimeter `P(s; Ω)` when `w = χ_s`, as noted via Clason et al. on line
  190). Accordingly, `IsAdmissibleBinaryDesign` requires `TauCeti.totalVariationOn μ Ω w ≠ ⊤` and
  `IntegrableOn w Ω μ` so that both the volume integral and the real-valued total variation are
  finite without relying on extended-real truncation defaults.
-/

@[expose] public section

namespace Papers.arxiv_2509_19888

open Optimization MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix

/-! ### 1. Two-Material and SIMP Conductivity Laws -/

section Conductivity

/-- Affine two-material thermal conductivity `k(θ) = k₀ (1 - θ) + k₁ θ` interpolating between base
conductivity `k₀` at `θ = 0` and high-conductivity material `k₁` at `θ = 1`. -/
def twoMaterialConductivity (k₀ k₁ θ : ℝ) : ℝ := k₀ * (1 - θ) + k₁ * θ

theorem twoMaterialConductivity_def (k₀ k₁ θ : ℝ) :
    twoMaterialConductivity k₀ k₁ θ = k₀ * (1 - θ) + k₁ * θ := rfl

@[simp, grind =] theorem twoMaterialConductivity_zero (k₀ k₁ : ℝ) :
    twoMaterialConductivity k₀ k₁ 0 = k₀ := by simp [twoMaterialConductivity]

@[simp, grind =] theorem twoMaterialConductivity_one (k₀ k₁ : ℝ) :
    twoMaterialConductivity k₀ k₁ 1 = k₁ := by simp [twoMaterialConductivity]

/-- Affine slope-intercept form `k₀ + (k₁ - k₀) θ` of `twoMaterialConductivity`. -/
theorem twoMaterialConductivity_eq_add_mul_sub (k₀ k₁ θ : ℝ) :
    twoMaterialConductivity k₀ k₁ θ = k₀ + (k₁ - k₀) * θ := by
  rw [twoMaterialConductivity_def]; ring

@[simp, grind =] theorem twoMaterialConductivity_self (k θ : ℝ) :
    twoMaterialConductivity k k θ = k := by rw [twoMaterialConductivity_def]; ring

/-- Complementing the volume fraction `θ ↦ 1 - θ` swaps the two material conductivities. -/
theorem twoMaterialConductivity_one_sub (k₀ k₁ θ : ℝ) :
    twoMaterialConductivity k₀ k₁ (1 - θ) = twoMaterialConductivity k₁ k₀ θ := by
  rw [twoMaterialConductivity_def, twoMaterialConductivity_def]; ring

/-- When `k₀ ≤ k₁`, `twoMaterialConductivity k₀ k₁` is monotone on `ℝ`. -/
theorem twoMaterialConductivity_mono {k₀ k₁ : ℝ} (hk : k₀ ≤ k₁) :
    Monotone (twoMaterialConductivity k₀ k₁) := fun _ _ hθ ↦ by
  rw [twoMaterialConductivity_eq_add_mul_sub, twoMaterialConductivity_eq_add_mul_sub]; nlinarith

/-- When `k₀ < k₁`, `twoMaterialConductivity k₀ k₁` is strictly increasing on `ℝ`. -/
theorem twoMaterialConductivity_strictMono {k₀ k₁ : ℝ} (hk : k₀ < k₁) :
    StrictMono (twoMaterialConductivity k₀ k₁) := fun _ _ hθ ↦ by
  rw [twoMaterialConductivity_eq_add_mul_sub, twoMaterialConductivity_eq_add_mul_sub]; nlinarith

/-- When `k₁ ≤ k₀`, `twoMaterialConductivity k₀ k₁` is antitone on `ℝ`. -/
theorem twoMaterialConductivity_anti {k₀ k₁ : ℝ} (hk : k₁ ≤ k₀) :
    Antitone (twoMaterialConductivity k₀ k₁) := fun _ _ hθ ↦ by
  rw [twoMaterialConductivity_eq_add_mul_sub, twoMaterialConductivity_eq_add_mul_sub]; nlinarith

/-- On `θ ∈ [0, 1]`, `twoMaterialConductivity k₀ k₁ θ` is bounded below by `min k₀ k₁`. -/
theorem min_le_twoMaterialConductivity {k₀ k₁ θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    min k₀ k₁ ≤ twoMaterialConductivity k₀ k₁ θ := by
  have h0 : 0 ≤ 1 - θ := sub_nonneg.mpr hθ.2
  calc min k₀ k₁ = min k₀ k₁ * (1 - θ) + min k₀ k₁ * θ := by ring
    _ ≤ k₀ * (1 - θ) + k₁ * θ := add_le_add (mul_le_mul_of_nonneg_right (min_le_left k₀ k₁) h0)
        (mul_le_mul_of_nonneg_right (min_le_right k₀ k₁) hθ.1)
    _ = twoMaterialConductivity k₀ k₁ θ := rfl

/-- On `θ ∈ [0, 1]`, `twoMaterialConductivity k₀ k₁ θ` is bounded above by `max k₀ k₁`. -/
theorem twoMaterialConductivity_le_max {k₀ k₁ θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    twoMaterialConductivity k₀ k₁ θ ≤ max k₀ k₁ := by
  have h0 : 0 ≤ 1 - θ := sub_nonneg.mpr hθ.2
  calc twoMaterialConductivity k₀ k₁ θ = k₀ * (1 - θ) + k₁ * θ := rfl
    _ ≤ max k₀ k₁ * (1 - θ) + max k₀ k₁ * θ :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left k₀ k₁) h0)
          (mul_le_mul_of_nonneg_right (le_max_right k₀ k₁) hθ.1)
    _ = max k₀ k₁ := by ring

/-- For every `θ ∈ [0, 1]`, `twoMaterialConductivity k₀ k₁ θ` lies in `[min k₀ k₁, max k₀ k₁]`. -/
theorem twoMaterialConductivity_mem_Icc {k₀ k₁ θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    twoMaterialConductivity k₀ k₁ θ ∈ Icc (min k₀ k₁) (max k₀ k₁) :=
  ⟨min_le_twoMaterialConductivity hθ, twoMaterialConductivity_le_max hθ⟩

/-- When both base conductivities `k₀, k₁` are strictly positive, `twoMaterialConductivity k₀ k₁ θ`
is strictly positive for every `θ ∈ [0, 1]`. -/
theorem twoMaterialConductivity_pos {k₀ k₁ θ : ℝ} (hk₀ : 0 < k₀) (hk₁ : 0 < k₁)
    (hθ : θ ∈ Icc (0 : ℝ) 1) : 0 < twoMaterialConductivity k₀ k₁ θ :=
  (lt_min hk₀ hk₁).trans_le (min_le_twoMaterialConductivity hθ)

/-- On binary values `θ ∈ {0, 1}`, `twoMaterialConductivity k₀ k₁ θ` equals `k₀` or `k₁`. -/
theorem IsBinary.twoMaterialConductivity_eq_or {θ : ℝ} (hθ : IsBinary θ) (k₀ k₁ : ℝ) :
    twoMaterialConductivity k₀ k₁ θ = k₀ ∨ twoMaterialConductivity k₀ k₁ θ = k₁ := by
  rcases hθ with rfl | rfl <;> simp

/-- Solid Isotropic Material with Penalization (SIMP) conductivity law
`k(θ) = δ + (1 - δ) θ ^ p`, with ersatz void floor `δ` and penalization exponent `p`. -/
noncomputable def simpConductivity (δ p θ : ℝ) : ℝ := δ + (1 - δ) * θ ^ p

theorem simpConductivity_def (δ p θ : ℝ) : simpConductivity δ p θ = δ + (1 - δ) * θ ^ p := rfl

@[simp, grind =] theorem simpConductivity_zero (δ : ℝ) {p : ℝ} (hp : 0 < p) :
    simpConductivity δ p 0 = δ := by
  rw [simpConductivity_def, Real.zero_rpow hp.ne', mul_zero, add_zero]

@[simp, grind =] theorem simpConductivity_one (δ p : ℝ) : simpConductivity δ p 1 = 1 := by
  rw [simpConductivity_def, Real.one_rpow]; ring

@[simp, grind =] theorem simpConductivity_exponent_one (δ θ : ℝ) :
    simpConductivity δ 1 θ = twoMaterialConductivity δ 1 θ := by
  rw [simpConductivity_def, Real.rpow_one, twoMaterialConductivity_def]; ring

/-- On binary densities `θ ∈ {0, 1}`, SIMP conductivity with `0 < p` agrees identically with the
affine two-material interpolation between `δ` and `1`. -/
theorem IsBinary.simpConductivity_eq_twoMaterialConductivity {θ : ℝ} (hθ : IsBinary θ)
    (δ : ℝ) {p : ℝ} (hp : 0 < p) :
    simpConductivity δ p θ = twoMaterialConductivity δ 1 θ := by
  rcases hθ with rfl | rfl <;> simp [hp]

/-- When `δ ≤ 1` and `0 ≤ p`, `simpConductivity δ p` is monotone on `[0, ∞)`. -/
theorem simpConductivity_monoOn_Ici {δ p : ℝ} (hδ : δ ≤ 1) (hp : 0 ≤ p) :
    MonotoneOn (simpConductivity δ p) (Ici 0) := fun _ hθ₁ _ _ hle ↦ by
  rw [simpConductivity_def, simpConductivity_def]
  linarith [mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hθ₁ hle hp) (sub_nonneg.mpr hδ)]

/-- When `δ ≤ 1` and `0 ≤ p`, `simpConductivity δ p` is monotone on `[0, 1]`. -/
theorem simpConductivity_monoOn_Icc {δ p : ℝ} (hδ : δ ≤ 1) (hp : 0 ≤ p) :
    MonotoneOn (simpConductivity δ p) (Icc 0 1) :=
  (simpConductivity_monoOn_Ici hδ hp).mono Icc_subset_Ici_self

/-- When `δ < 1` and `0 < p`, `simpConductivity δ p` is strictly increasing on `[0, 1]`. -/
theorem simpConductivity_strictMonoOn_Icc {δ p : ℝ} (hδ : δ < 1) (hp : 0 < p) :
    StrictMonoOn (simpConductivity δ p) (Icc 0 1) := fun _ hθ₁ _ _ hlt ↦ by
  rw [simpConductivity_def, simpConductivity_def]
  linarith [mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hθ₁.1 hlt hp) (sub_pos.mpr hδ)]

/-- Lower bound `δ ≤ simpConductivity δ p θ` for `δ ≤ 1` and `0 ≤ θ`. -/
theorem le_simpConductivity {δ p θ : ℝ} (hδ : δ ≤ 1) (hθ : 0 ≤ θ) :
    δ ≤ simpConductivity δ p θ := by
  rw [simpConductivity_def]
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hδ) (Real.rpow_nonneg hθ p))

/-- Upper bound `simpConductivity δ p θ ≤ 1` for `δ ≤ 1`, `0 ≤ p`, and `θ ∈ [0, 1]`. -/
theorem simpConductivity_le_one {δ p θ : ℝ} (hδ : δ ≤ 1) (hp : 0 ≤ p)
    (hθ : θ ∈ Icc (0 : ℝ) 1) : simpConductivity δ p θ ≤ 1 :=
  (simpConductivity_monoOn_Icc hδ hp hθ ⟨zero_le_one, le_rfl⟩ hθ.2).trans_eq
    (simpConductivity_one δ p)

/-- Uniform range bound `simpConductivity δ p θ ∈ [δ, 1]` for `δ ≤ 1`, `0 ≤ p`, and
`θ ∈ [0, 1]`. -/
theorem simpConductivity_mem_Icc {δ p θ : ℝ} (hδ : δ ≤ 1) (hp : 0 ≤ p)
    (hθ : θ ∈ Icc (0 : ℝ) 1) : simpConductivity δ p θ ∈ Icc δ 1 :=
  ⟨le_simpConductivity hδ hθ.1, simpConductivity_le_one hδ hp hθ⟩

/-- Strict positivity of `simpConductivity δ p θ` on `[0, 1]` whenever `0 < δ ≤ 1`. -/
theorem simpConductivity_pos {δ p θ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hθ : 0 ≤ θ) :
    0 < simpConductivity δ p θ :=
  hδ0.trans_le (le_simpConductivity hδ1 hθ)

/-- For `δ ≤ 1`, `1 ≤ p`, and `θ ∈ [0, 1]`, the SIMP conductivity never exceeds the linear
two-material interpolation between `δ` and `1`. -/
theorem simpConductivity_le_twoMaterialConductivity {δ p θ : ℝ} (hδ : δ ≤ 1) (hp : 1 ≤ p)
    (hθ : θ ∈ Icc (0 : ℝ) 1) : simpConductivity δ p θ ≤ twoMaterialConductivity δ 1 θ := by
  rcases eq_or_lt_of_le hθ.1 with rfl | hθ_pos
  · rw [simpConductivity_zero δ (zero_lt_one.trans_le hp), twoMaterialConductivity_zero]
  · rw [← simpConductivity_exponent_one δ θ, simpConductivity_def, simpConductivity_def]
    linarith [mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hθ_pos hθ.2 hp) (sub_nonneg.mpr hδ)]

/-- Strict intermediate-density penalization of SIMP: for `δ < 1`, `1 < p`, and any strictly
fractional density `θ ∈ (0, 1)`, `simpConductivity δ p θ < twoMaterialConductivity δ 1 θ`, making
intermediate densities strictly less conductive per unit volume than binary designs. -/
theorem simpConductivity_lt_twoMaterialConductivity {δ p θ : ℝ} (hδ : δ < 1) (hp : 1 < p)
    (hθ : θ ∈ Ioo (0 : ℝ) 1) : simpConductivity δ p θ < twoMaterialConductivity δ 1 θ := by
  rw [← simpConductivity_exponent_one δ θ, simpConductivity_def, simpConductivity_def]
  linarith [mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow_of_exponent_gt hθ.1 hθ.2 hp) (sub_pos.mpr hδ)]

/-- On `θ ∈ [0, 1]`, when `δ < 1` and `1 < p`, SIMP conductivity coincides with linear
two-material conductivity if and only if `θ` is binary (`θ ∈ {0, 1}`). -/
theorem simpConductivity_eq_twoMaterialConductivity_iff_isBinary {δ p θ : ℝ}
    (hδ : δ < 1) (hp : 1 < p) (hθ : θ ∈ Icc (0 : ℝ) 1) :
    simpConductivity δ p θ = twoMaterialConductivity δ 1 θ ↔ IsBinary θ := by
  refine ⟨fun heq ↦ ?_, fun hbin ↦
    IsBinary.simpConductivity_eq_twoMaterialConductivity hbin δ (zero_lt_one.trans hp)⟩
  rw [isBinary_iff]
  by_contra hnot
  push Not at hnot
  exact (simpConductivity_lt_twoMaterialConductivity hδ hp
    ⟨lt_of_le_of_ne hθ.1 hnot.1.symm, lt_of_le_of_ne hθ.2 hnot.2⟩).ne heq

end Conductivity

/-! ### 2. Continuous Bounded-Variation and Volume-Constrained Design Admissibility -/

section DesignAdmissibility

variable {ι : Type*} [Fintype ι]

/-- Real-valued distributional total variation `|Dw|(Ω)` of `w : EuclideanSpace ℝ ι → ℝ` on an open
domain `Ω` with respect to `μ`. When `TauCeti.totalVariationOn μ Ω w ≠ ⊤`, this equals the exact
finite BV seminorm (`ofReal_realTotalVariationOn`). -/
noncomputable def realTotalVariationOn (μ : Measure (EuclideanSpace ℝ ι))
    (Ω : Opens (EuclideanSpace ℝ ι)) (w : EuclideanSpace ℝ ι → ℝ) : ℝ :=
  (TauCeti.totalVariationOn μ Ω w).toReal

theorem realTotalVariationOn_def (μ : Measure (EuclideanSpace ℝ ι))
    (Ω : Opens (EuclideanSpace ℝ ι)) (w : EuclideanSpace ℝ ι → ℝ) :
    realTotalVariationOn μ Ω w = (TauCeti.totalVariationOn μ Ω w).toReal := rfl

/-- Real-valued De Giorgi perimeter `P(s; Ω)` of a measurable region `s` inside `Ω` with respect to
`μ`. -/
noncomputable def realPerimeter (μ : Measure (EuclideanSpace ℝ ι))
    (Ω : Opens (EuclideanSpace ℝ ι)) (s : Set (EuclideanSpace ℝ ι)) : ℝ :=
  (TauCeti.perimeter μ Ω s).toReal

theorem realPerimeter_def (μ : Measure (EuclideanSpace ℝ ι))
    (Ω : Opens (EuclideanSpace ℝ ι)) (s : Set (EuclideanSpace ℝ ι)) :
    realPerimeter μ Ω s = (TauCeti.perimeter μ Ω s).toReal := rfl

@[simp] theorem realTotalVariationOn_nonneg (μ : Measure (EuclideanSpace ℝ ι))
    (Ω : Opens (EuclideanSpace ℝ ι)) (w : EuclideanSpace ℝ ι → ℝ) :
    0 ≤ realTotalVariationOn μ Ω w := ENNReal.toReal_nonneg

@[simp] theorem realPerimeter_nonneg (μ : Measure (EuclideanSpace ℝ ι))
    (Ω : Opens (EuclideanSpace ℝ ι)) (s : Set (EuclideanSpace ℝ ι)) :
    0 ≤ realPerimeter μ Ω s := ENNReal.toReal_nonneg

@[simp, grind =] theorem realTotalVariationOn_zero (μ : Measure (EuclideanSpace ℝ ι))
    (Ω : Opens (EuclideanSpace ℝ ι)) : realTotalVariationOn μ Ω 0 = 0 := by
  simp [realTotalVariationOn]

@[simp, grind =] theorem realTotalVariationOn_neg (μ : Measure (EuclideanSpace ℝ ι))
    (Ω : Opens (EuclideanSpace ℝ ι)) (w : EuclideanSpace ℝ ι → ℝ) :
    realTotalVariationOn μ Ω (-w) = realTotalVariationOn μ Ω w := by
  simp [realTotalVariationOn]

@[simp] theorem realTotalVariationOn_const (μ : Measure (EuclideanSpace ℝ ι)) [μ.IsAddHaarMeasure]
    (Ω : Opens (EuclideanSpace ℝ ι)) (c : ℝ) : realTotalVariationOn μ Ω (fun _ ↦ c) = 0 := by
  simp [realTotalVariationOn]

@[simp] theorem realTotalVariationOn_const_sub (μ : Measure (EuclideanSpace ℝ ι))
    [μ.IsAddHaarMeasure] (Ω : Opens (EuclideanSpace ℝ ι)) (c : ℝ) (w : EuclideanSpace ℝ ι → ℝ) :
    realTotalVariationOn μ Ω (fun x ↦ c - w x) = realTotalVariationOn μ Ω w := by
  simp [realTotalVariationOn]

/-- Exact round-trip identity `ENNReal.ofReal (realTotalVariationOn μ Ω w) = totalVariationOn μ Ω w`
under finite BV total variation. -/
theorem ofReal_realTotalVariationOn {μ : Measure (EuclideanSpace ℝ ι)}
    {Ω : Opens (EuclideanSpace ℝ ι)} {w : EuclideanSpace ℝ ι → ℝ}
    (hfin : TauCeti.totalVariationOn μ Ω w ≠ ⊤) :
    ENNReal.ofReal (realTotalVariationOn μ Ω w) = TauCeti.totalVariationOn μ Ω w :=
  ENNReal.ofReal_toReal hfin

/-- Exact round-trip identity `ENNReal.ofReal (realPerimeter μ Ω s) = perimeter μ Ω s` for sets of
finite perimeter in `Ω`. -/
theorem ofReal_realPerimeter {μ : Measure (EuclideanSpace ℝ ι)}
    {Ω : Opens (EuclideanSpace ℝ ι)} {s : Set (EuclideanSpace ℝ ι)}
    (hfin : TauCeti.perimeter μ Ω s ≠ ⊤) :
    ENNReal.ofReal (realPerimeter μ Ω s) = TauCeti.perimeter μ Ω s :=
  ENNReal.ofReal_toReal hfin

/-- Absolute homogeneity of `realTotalVariationOn` under scalar multiplication. -/
theorem realTotalVariationOn_smul (μ : Measure (EuclideanSpace ℝ ι))
    (Ω : Opens (EuclideanSpace ℝ ι)) (c : ℝ) (w : EuclideanSpace ℝ ι → ℝ) :
    realTotalVariationOn μ Ω (c • w) = |c| * realTotalVariationOn μ Ω w := by
  simp only [realTotalVariationOn, TauCeti.totalVariationOn_smul, ENNReal.toReal_mul,
    Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg c)]

/-- Triangle inequality for `realTotalVariationOn` when both summands have finite BV variation and
the first summand is locally integrable on `Ω`. -/
theorem realTotalVariationOn_add_le {μ : Measure (EuclideanSpace ℝ ι)}
    {Ω : Opens (EuclideanSpace ℝ ι)} {w₁ w₂ : EuclideanSpace ℝ ι → ℝ}
    (hw₁ : LocallyIntegrableOn w₁ Ω μ)
    (hfin₁ : TauCeti.totalVariationOn μ Ω w₁ ≠ ⊤)
    (hfin₂ : TauCeti.totalVariationOn μ Ω w₂ ≠ ⊤) :
    realTotalVariationOn μ Ω (w₁ + w₂) ≤
      realTotalVariationOn μ Ω w₁ + realTotalVariationOn μ Ω w₂ := by
  rw [realTotalVariationOn, realTotalVariationOn, realTotalVariationOn,
    ← ENNReal.toReal_add hfin₁ hfin₂]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin₁, hfin₂⟩)
    (TauCeti.totalVariationOn_add_le hw₁)

/-- Domain monotonicity of `realTotalVariationOn` when `w` has finite variation on the larger open
domain `Ω₂`. -/
theorem realTotalVariationOn_mono {μ : Measure (EuclideanSpace ℝ ι)}
    {Ω₁ Ω₂ : Opens (EuclideanSpace ℝ ι)} (hΩ : Ω₁ ≤ Ω₂) {w : EuclideanSpace ℝ ι → ℝ}
    (hfin : TauCeti.totalVariationOn μ Ω₂ w ≠ ⊤) :
    realTotalVariationOn μ Ω₁ w ≤ realTotalVariationOn μ Ω₂ w :=
  ENNReal.toReal_mono hfin (TauCeti.totalVariationOn_mono hΩ)

/-- The real-valued total variation of a characteristic indicator `s.indicator 1` on `Ω` equals the
real-valued De Giorgi perimeter `realPerimeter μ Ω s`. -/
@[simp, grind =] theorem realTotalVariationOn_indicator_one (μ : Measure (EuclideanSpace ℝ ι))
    (Ω : Opens (EuclideanSpace ℝ ι)) (s : Set (EuclideanSpace ℝ ι)) :
    realTotalVariationOn μ Ω (s.indicator 1) = realPerimeter μ Ω s := by
  rw [realPerimeter, TauCeti.perimeter_def, realTotalVariationOn]

/-- Admissibility of a binary topology-optimization design `w : EuclideanSpace ℝ ι → ℝ` on `Ω`:
`w` is integrable on `Ω`, binary (`w(x) ∈ {0, 1}`) throughout `Ω`, obeys the volume budget
`∫_Ω w ∂μ ≤ vMax`, and has finite bounded-variation seminorm `totalVariationOn μ Ω w ≠ ⊤`. -/
def IsAdmissibleBinaryDesign (μ : Measure (EuclideanSpace ℝ ι))
    (Ω : Opens (EuclideanSpace ℝ ι)) (vMax : ℝ) (w : EuclideanSpace ℝ ι → ℝ) : Prop :=
  IntegrableOn w Ω μ ∧ (∀ x ∈ Ω, IsBinary (w x)) ∧
    (∫ x in Ω, w x ∂μ ≤ vMax) ∧ TauCeti.totalVariationOn μ Ω w ≠ ⊤

theorem isAdmissibleBinaryDesign_def (μ : Measure (EuclideanSpace ℝ ι))
    (Ω : Opens (EuclideanSpace ℝ ι)) (vMax : ℝ) (w : EuclideanSpace ℝ ι → ℝ) :
    IsAdmissibleBinaryDesign μ Ω vMax w =
      (IntegrableOn w Ω μ ∧ (∀ x ∈ Ω, IsBinary (w x)) ∧
        (∫ x in Ω, w x ∂μ ≤ vMax) ∧ TauCeti.totalVariationOn μ Ω w ≠ ⊤) := rfl

@[simp, grind =] theorem isAdmissibleBinaryDesign_iff (μ : Measure (EuclideanSpace ℝ ι))
    (Ω : Opens (EuclideanSpace ℝ ι)) (vMax : ℝ) (w : EuclideanSpace ℝ ι → ℝ) :
    IsAdmissibleBinaryDesign μ Ω vMax w ↔
      IntegrableOn w Ω μ ∧ (∀ x ∈ Ω, IsBinary (w x)) ∧
        (∫ x in Ω, w x ∂μ ≤ vMax) ∧ TauCeti.totalVariationOn μ Ω w ≠ ⊤ := Iff.rfl

/-- Admissibility of a `[0, 1]`-relaxed BV topology-optimization design `w` on `Ω`: `w` is
integrable on `Ω`, takes values in `[0, 1]` throughout `Ω`, obeys `∫_Ω w ∂μ ≤ vMax`, and has finite
bounded-variation seminorm `totalVariationOn μ Ω w ≠ ⊤`. -/
def IsAdmissibleRelaxedDesign (μ : Measure (EuclideanSpace ℝ ι))
    (Ω : Opens (EuclideanSpace ℝ ι)) (vMax : ℝ) (w : EuclideanSpace ℝ ι → ℝ) : Prop :=
  IntegrableOn w Ω μ ∧ (∀ x ∈ Ω, w x ∈ Icc (0 : ℝ) 1) ∧
    (∫ x in Ω, w x ∂μ ≤ vMax) ∧ TauCeti.totalVariationOn μ Ω w ≠ ⊤

theorem isAdmissibleRelaxedDesign_def (μ : Measure (EuclideanSpace ℝ ι))
    (Ω : Opens (EuclideanSpace ℝ ι)) (vMax : ℝ) (w : EuclideanSpace ℝ ι → ℝ) :
    IsAdmissibleRelaxedDesign μ Ω vMax w =
      (IntegrableOn w Ω μ ∧ (∀ x ∈ Ω, w x ∈ Icc (0 : ℝ) 1) ∧
        (∫ x in Ω, w x ∂μ ≤ vMax) ∧ TauCeti.totalVariationOn μ Ω w ≠ ⊤) := rfl

@[simp, grind =] theorem isAdmissibleRelaxedDesign_iff (μ : Measure (EuclideanSpace ℝ ι))
    (Ω : Opens (EuclideanSpace ℝ ι)) (vMax : ℝ) (w : EuclideanSpace ℝ ι → ℝ) :
    IsAdmissibleRelaxedDesign μ Ω vMax w ↔
      IntegrableOn w Ω μ ∧ (∀ x ∈ Ω, w x ∈ Icc (0 : ℝ) 1) ∧
        (∫ x in Ω, w x ∂μ ≤ vMax) ∧ TauCeti.totalVariationOn μ Ω w ≠ ⊤ := Iff.rfl

/-- Every admissible binary design is an admissible `[0, 1]`-relaxed design. -/
theorem IsAdmissibleBinaryDesign.isAdmissibleRelaxedDesign {μ : Measure (EuclideanSpace ℝ ι)}
    {Ω : Opens (EuclideanSpace ℝ ι)} {vMax : ℝ} {w : EuclideanSpace ℝ ι → ℝ}
    (hw : IsAdmissibleBinaryDesign μ Ω vMax w) : IsAdmissibleRelaxedDesign μ Ω vMax w :=
  ⟨hw.1, fun x hx ↦ (hw.2.1 x hx).mem_Icc, hw.2.2.1, hw.2.2.2⟩

/-- Exact characterization: a function is an admissible binary design if and only if it is an
admissible relaxed design taking binary values on `Ω`. -/
theorem isAdmissibleBinaryDesign_iff_isAdmissibleRelaxedDesign_and_isBinary
    (μ : Measure (EuclideanSpace ℝ ι)) (Ω : Opens (EuclideanSpace ℝ ι))
    (vMax : ℝ) (w : EuclideanSpace ℝ ι → ℝ) :
    IsAdmissibleBinaryDesign μ Ω vMax w ↔
      IsAdmissibleRelaxedDesign μ Ω vMax w ∧ ∀ x ∈ Ω, IsBinary (w x) :=
  ⟨fun hw ↦ ⟨hw.isAdmissibleRelaxedDesign, hw.2.1⟩,
    fun ⟨hr, hbin⟩ ↦ ⟨hr.1, hbin, hr.2.2.1, hr.2.2.2⟩⟩

/-- Increasing the volume budget `vMax` preserves `IsAdmissibleRelaxedDesign`. -/
theorem IsAdmissibleRelaxedDesign.mono_vMax {μ : Measure (EuclideanSpace ℝ ι)}
    {Ω : Opens (EuclideanSpace ℝ ι)} {vMax₁ vMax₂ : ℝ} {w : EuclideanSpace ℝ ι → ℝ}
    (hw : IsAdmissibleRelaxedDesign μ Ω vMax₁ w) (hv : vMax₁ ≤ vMax₂) :
    IsAdmissibleRelaxedDesign μ Ω vMax₂ w :=
  ⟨hw.1, hw.2.1, hw.2.2.1.trans hv, hw.2.2.2⟩

/-- Increasing the volume budget `vMax` preserves `IsAdmissibleBinaryDesign`. -/
theorem IsAdmissibleBinaryDesign.mono_vMax {μ : Measure (EuclideanSpace ℝ ι)}
    {Ω : Opens (EuclideanSpace ℝ ι)} {vMax₁ vMax₂ : ℝ} {w : EuclideanSpace ℝ ι → ℝ}
    (hw : IsAdmissibleBinaryDesign μ Ω vMax₁ w) (hv : vMax₁ ≤ vMax₂) :
    IsAdmissibleBinaryDesign μ Ω vMax₂ w :=
  ⟨hw.1, hw.2.1, hw.2.2.1.trans hv, hw.2.2.2⟩

/-- Every admissible relaxed design has nonnegative volume integral, forcing `0 ≤ vMax`. -/
theorem IsAdmissibleRelaxedDesign.vMax_nonneg {μ : Measure (EuclideanSpace ℝ ι)}
    {Ω : Opens (EuclideanSpace ℝ ι)} {vMax : ℝ} {w : EuclideanSpace ℝ ι → ℝ}
    (hw : IsAdmissibleRelaxedDesign μ Ω vMax w) : 0 ≤ vMax :=
  (setIntegral_nonneg Ω.isOpen.measurableSet fun x hx ↦ (hw.2.1 x hx).1).trans hw.2.2.1

/-- The identically zero design `w = 0` is an admissible binary design whenever `0 ≤ vMax`. -/
theorem isAdmissibleBinaryDesign_zero (μ : Measure (EuclideanSpace ℝ ι))
    (Ω : Opens (EuclideanSpace ℝ ι)) {vMax : ℝ} (hv : 0 ≤ vMax) :
    IsAdmissibleBinaryDesign μ Ω vMax 0 :=
  ⟨integrableOn_zero, fun _ _ ↦ isBinary_zero, by simpa using hv, by simp⟩

/-- The identically zero design `w = 0` is an admissible relaxed design whenever `0 ≤ vMax`. -/
theorem isAdmissibleRelaxedDesign_zero (μ : Measure (EuclideanSpace ℝ ι))
    (Ω : Opens (EuclideanSpace ℝ ι)) {vMax : ℝ} (hv : 0 ≤ vMax) :
    IsAdmissibleRelaxedDesign μ Ω vMax 0 :=
  (isAdmissibleBinaryDesign_zero μ Ω hv).isAdmissibleRelaxedDesign

/-- On a finite-measure open domain with Haar measure, any constant density `c ∈ [0, 1]` satisfying
`c * μ.real Ω ≤ vMax` defines an admissible relaxed design with zero total variation. -/
theorem isAdmissibleRelaxedDesign_const {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ ι)} (hΩ : μ Ω ≠ ⊤) {c vMax : ℝ}
    (hc : c ∈ Icc (0 : ℝ) 1) (hvol : c * μ.real Ω ≤ vMax) :
    IsAdmissibleRelaxedDesign μ Ω vMax (fun _ ↦ c) :=
  ⟨integrableOn_const (hs := hΩ), fun _ _ ↦ hc,
    by rw [setIntegral_const, smul_eq_mul, mul_comm]; exact hvol, by simp⟩

omit [Fintype ι] in
private lemma setIntegral_indicator_one_eq_measureReal_inter (μ : Measure (EuclideanSpace ℝ ι))
    (Ω : Opens (EuclideanSpace ℝ ι)) {s : Set (EuclideanSpace ℝ ι)} (hs : MeasurableSet s) :
    ∫ x in Ω, s.indicator (1 : EuclideanSpace ℝ ι → ℝ) x ∂μ = μ.real (s ∩ Ω) := by
  rw [integral_indicator hs]
  simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one, Measure.real,
    Measure.restrict_apply hs]

/-- Characterization of indicator binary designs via De Giorgi perimeter: for a measurable set `s`
with `μ (s ∩ Ω) ≠ ⊤`, `s.indicator 1` is an admissible binary design on `Ω` if and only if
`μ.real (s ∩ Ω) ≤ vMax` and `s` has finite perimeter in `Ω` (`TauCeti.perimeter μ Ω s ≠ ⊤`). -/
theorem isAdmissibleBinaryDesign_indicator_one {μ : Measure (EuclideanSpace ℝ ι)}
    {Ω : Opens (EuclideanSpace ℝ ι)} {vMax : ℝ} {s : Set (EuclideanSpace ℝ ι)}
    (hs : MeasurableSet s) (hμs : μ (s ∩ Ω) ≠ ⊤) :
    IsAdmissibleBinaryDesign μ Ω vMax (s.indicator 1) ↔
      μ.real (s ∩ Ω) ≤ vMax ∧ TauCeti.perimeter μ Ω s ≠ ⊤ := by
  rw [isAdmissibleBinaryDesign_iff, TauCeti.perimeter_def,
    setIntegral_indicator_one_eq_measureReal_inter μ Ω hs]
  have hint : IntegrableOn (s.indicator (1 : EuclideanSpace ℝ ι → ℝ)) Ω μ := by
    rw [IntegrableOn, integrable_indicator_iff hs]
    exact integrableOn_const (hs := by rwa [Measure.restrict_apply hs])
  have hbin : ∀ x ∈ Ω, IsBinary (s.indicator (1 : EuclideanSpace ℝ ι → ℝ) x) := fun x _ ↦ by
    by_cases hx : x ∈ s <;> simp [hx]
  exact ⟨fun ⟨_, _, hvol, htv⟩ ↦ ⟨hvol, htv⟩, fun ⟨hvol, htv⟩ ↦ ⟨hint, hbin, hvol, htv⟩⟩

/-- Convexity of the `[0, 1]`-relaxed BV design set `{w | IsAdmissibleRelaxedDesign μ Ω vMax w}`. -/
theorem convex_setOf_isAdmissibleRelaxedDesign (μ : Measure (EuclideanSpace ℝ ι))
    (Ω : Opens (EuclideanSpace ℝ ι)) (vMax : ℝ) :
    Convex ℝ {w : EuclideanSpace ℝ ι → ℝ | IsAdmissibleRelaxedDesign μ Ω vMax w} := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  refine ⟨(hw₁.1.smul a).add (hw₂.1.smul b), fun x hx ↦ ?_, ?_, ?_⟩
  · exact convex_Icc (0 : ℝ) 1 (hw₁.2.1 x hx) (hw₂.2.1 x hx) ha hb hab
  · change ∫ x in Ω, (a * w₁ x + b * w₂ x) ∂μ ≤ vMax
    rw [integral_add (hw₁.1.const_mul a) (hw₂.1.const_mul b),
      integral_const_mul, integral_const_mul]
    calc a * ∫ x in Ω, w₁ x ∂μ + b * ∫ x in Ω, w₂ x ∂μ ≤ a * vMax + b * vMax :=
          add_le_add (mul_le_mul_of_nonneg_left hw₁.2.2.1 ha)
            (mul_le_mul_of_nonneg_left hw₂.2.2.1 hb)
      _ = (a + b) * vMax := by ring
      _ = vMax := by rw [hab, one_mul]
  · have hloc₁ : LocallyIntegrableOn (a • w₁) Ω μ := hw₁.1.locallyIntegrableOn.smul a
    have hfin_a : TauCeti.totalVariationOn μ Ω (a • w₁) ≠ ⊤ := by
      rw [TauCeti.totalVariationOn_smul]; exact ENNReal.mul_ne_top eNorm_ne_top hw₁.2.2.2
    have hfin_b : TauCeti.totalVariationOn μ Ω (b • w₂) ≠ ⊤ := by
      rw [TauCeti.totalVariationOn_smul]; exact ENNReal.mul_ne_top eNorm_ne_top hw₂.2.2.2
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hfin_a, hfin_b⟩)
      (TauCeti.totalVariationOn_add_le hloc₁)

end DesignAdmissibility

/-! ### 3. Weak Mixed Dirichlet–Neumann Elliptic State Equation and Compliance -/

section WeakStateAndObjective

variable {ι : Type*} [Fintype ι]

/-- Continuous thermal compliance `∫_Ω F(x) u(x) ∂μ` pairing an `L²(Ω)` heat source `F` with the
value component of a Sobolev temperature state `u ∈ W^{1,2}(Ω)`. -/
noncomputable def continuousCompliance {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ ι)} (F : Lp ℝ 2 (μ.restrict Ω))
    (u : TauCeti.W1p μ Ω 2) : ℝ :=
  ∫ x in Ω, F x * TauCeti.W1p.value u x ∂μ

theorem continuousCompliance_def {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ ι)} (F : Lp ℝ 2 (μ.restrict Ω)) (u : TauCeti.W1p μ Ω 2) :
    continuousCompliance F u = ∫ x in Ω, F x * TauCeti.W1p.value u x ∂μ := rfl

/-- Continuous TV-regularized heat-sink objective `J(u, w) = ∫_Ω F u ∂μ + α |Dw|(Ω)` combining
thermal compliance with total variation regularization on `Ω`. -/
noncomputable def continuousHeatSinkObj (μ : Measure (EuclideanSpace ℝ ι)) [μ.IsAddHaarMeasure]
    (Ω : Opens (EuclideanSpace ℝ ι)) (α : ℝ) (F : Lp ℝ 2 (μ.restrict Ω))
    (u : TauCeti.W1p μ Ω 2) (w : EuclideanSpace ℝ ι → ℝ) : ℝ :=
  continuousCompliance F u + α * realTotalVariationOn μ Ω w

theorem continuousHeatSinkObj_def (μ : Measure (EuclideanSpace ℝ ι)) [μ.IsAddHaarMeasure]
    (Ω : Opens (EuclideanSpace ℝ ι)) (α : ℝ) (F : Lp ℝ 2 (μ.restrict Ω))
    (u : TauCeti.W1p μ Ω 2) (w : EuclideanSpace ℝ ι → ℝ) :
    continuousHeatSinkObj μ Ω α F u w =
      (∫ x in Ω, F x * TauCeti.W1p.value u x ∂μ) + α * realTotalVariationOn μ Ω w := rfl

section DecidableIndex

variable [DecidableEq ι] {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure]
  {Ω : Opens (EuclideanSpace ℝ ι)}

/-- Weak variational formulation of the mixed homogeneous Dirichlet–Neumann isotropic elliptic state
equation `-∇ · (κ ∇u) = F` in `Ω`, `u = 0` on `∂Ω_D`, `-κ ∇u · n = 0` on `∂Ω_N`, posed on a linear
trial/test subspace `V_D ≤ W^{1,2}(Ω)` encoding the homogeneous Dirichlet boundary condition. -/
def IsWeakMixedEllipticState (V_D : Submodule ℝ (TauCeti.W1p μ Ω 2))
    (κ : EuclideanSpace ℝ ι → ℝ) (F : Lp ℝ 2 (μ.restrict Ω)) (u : V_D) : Prop :=
  ∀ φ : V_D,
    TauCeti.PDE.energyFormH1 (fun x ↦ κ x • (1 : Matrix ι ι ℝ)) 0 0
      (u : TauCeti.W1p μ Ω 2) (φ : TauCeti.W1p μ Ω 2) =
      ∫ x in Ω, F x * TauCeti.W1p.value (φ : TauCeti.W1p μ Ω 2) x ∂μ

theorem isWeakMixedEllipticState_def (V_D : Submodule ℝ (TauCeti.W1p μ Ω 2))
    (κ : EuclideanSpace ℝ ι → ℝ) (F : Lp ℝ 2 (μ.restrict Ω)) (u : V_D) :
    IsWeakMixedEllipticState V_D κ F u =
      ∀ φ : V_D,
        TauCeti.PDE.energyFormH1 (fun x ↦ κ x • (1 : Matrix ι ι ℝ)) 0 0
          (u : TauCeti.W1p μ Ω 2) (φ : TauCeti.W1p μ Ω 2) =
          ∫ x in Ω, F x * TauCeti.W1p.value (φ : TauCeti.W1p μ Ω 2) x ∂μ := rfl

@[simp, grind =] theorem isWeakMixedEllipticState_iff (V_D : Submodule ℝ (TauCeti.W1p μ Ω 2))
    (κ : EuclideanSpace ℝ ι → ℝ) (F : Lp ℝ 2 (μ.restrict Ω)) (u : V_D) :
    IsWeakMixedEllipticState V_D κ F u ↔
      ∀ φ : V_D,
        TauCeti.PDE.energyFormH1 (fun x ↦ κ x • (1 : Matrix ι ι ℝ)) 0 0
          (u : TauCeti.W1p μ Ω 2) (φ : TauCeti.W1p μ Ω 2) =
          ∫ x in Ω, F x * TauCeti.W1p.value (φ : TauCeti.W1p μ Ω 2) x ∂μ := Iff.rfl

/-- Explicit gradient dot-product integral formula for the isotropic conductivity energy form
`energyFormH1 (fun x ↦ κ x • 1) 0 0 u v = ∫_Ω κ(x) (∇v(x) · ∇u(x)) ∂μ`. -/
theorem energyFormH1_smul_one_zero_zero_eq_setIntegral (κ : EuclideanSpace ℝ ι → ℝ)
    (u v : TauCeti.W1p μ Ω 2) :
    TauCeti.PDE.energyFormH1 (fun x ↦ κ x • (1 : Matrix ι ι ℝ)) 0 0 u v =
      ∫ x in Ω, κ x * (TauCeti.W1p.gradient v x ⬝ᵥ TauCeti.W1p.gradient u x) ∂μ := by
  rw [TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [TauCeti.PDE.matrixBilinearForm_smul_apply, TauCeti.PDE.matrixBilinearForm_apply,
    Matrix.one_mulVec]

private lemma energyFormH1_smul_one_zero_zero_comm (κ : EuclideanSpace ℝ ι → ℝ)
    (u v : TauCeti.W1p μ Ω 2) :
    TauCeti.PDE.energyFormH1 (fun x ↦ κ x • (1 : Matrix ι ι ℝ)) 0 0 u v =
      TauCeti.PDE.energyFormH1 (fun x ↦ κ x • (1 : Matrix ι ι ℝ)) 0 0 v u :=
  TauCeti.PDE.energyFormH1_comm_of_isSymm_ae
    (Filter.Eventually.of_forall fun x ↦ Matrix.isSymm_one.smul (κ x)) u v

/-- Explicit gradient-pairing characterization of `IsWeakMixedEllipticState`:
`∫_Ω κ(x) (∇φ(x) · ∇u(x)) ∂μ = ∫_Ω F(x) φ(x) ∂μ` for every test function `φ ∈ V_D`. -/
theorem isWeakMixedEllipticState_iff_setIntegral (V_D : Submodule ℝ (TauCeti.W1p μ Ω 2))
    (κ : EuclideanSpace ℝ ι → ℝ) (F : Lp ℝ 2 (μ.restrict Ω)) (u : V_D) :
    IsWeakMixedEllipticState V_D κ F u ↔
      ∀ φ : V_D,
        ∫ x in Ω, κ x * (TauCeti.W1p.gradient (φ : TauCeti.W1p μ Ω 2) x ⬝ᵥ
            TauCeti.W1p.gradient (u : TauCeti.W1p μ Ω 2) x) ∂μ =
          ∫ x in Ω, F x * TauCeti.W1p.value (φ : TauCeti.W1p μ Ω 2) x ∂μ := by
  simp only [isWeakMixedEllipticState_iff, energyFormH1_smul_one_zero_zero_eq_setIntegral]

/-- Pure-Dirichlet specialization bridge: when `V_D = W^{1,2}_0(Ω)` (`∂Ω_N = ∅`, `∂Ω_D = ∂Ω`),
`IsWeakMixedEllipticState` is equivalent to `TauCeti.PDE.IsWeakSolutionDirichlet`. -/
theorem isWeakMixedEllipticState_w1p0Submodule_iff
    (κ : EuclideanSpace ℝ ι → ℝ) (F : Lp ℝ 2 (μ.restrict Ω)) (u : TauCeti.W1p0 μ Ω 2) :
    IsWeakMixedEllipticState (TauCeti.w1p0Submodule μ Ω 2).toSubmodule κ F u ↔
      TauCeti.PDE.IsWeakSolutionDirichlet (fun x ↦ κ x • (1 : Matrix ι ι ℝ)) 0 0 F u :=
  (TauCeti.PDE.isWeakSolutionDirichlet_iff F u).symm

/-- Symmetric compliance identity: for any weak elliptic state `u ∈ V_D`, its thermal compliance
`∫_Ω F u ∂μ` equals the symmetric internal energy `energyFormH1 (κ • 1) 0 0 u u`. -/
theorem IsWeakMixedEllipticState.continuousCompliance_eq_energyFormH1
    {V_D : Submodule ℝ (TauCeti.W1p μ Ω 2)} {κ : EuclideanSpace ℝ ι → ℝ}
    {F : Lp ℝ 2 (μ.restrict Ω)} {u : V_D} (hu : IsWeakMixedEllipticState V_D κ F u) :
    continuousCompliance F (u : TauCeti.W1p μ Ω 2) =
      TauCeti.PDE.energyFormH1 (fun x ↦ κ x • (1 : Matrix ι ι ℝ)) 0 0
        (u : TauCeti.W1p μ Ω 2) (u : TauCeti.W1p μ Ω 2) :=
  (hu u).symm

/-- Integral gradient-energy identity for compliance: any weak state `u ∈ V_D` satisfies
`∫_Ω F u ∂μ = ∫_Ω κ(x) ‖∇u(x)‖² ∂μ`. -/
theorem IsWeakMixedEllipticState.continuousCompliance_eq_setIntegral_grad_sq
    {V_D : Submodule ℝ (TauCeti.W1p μ Ω 2)} {κ : EuclideanSpace ℝ ι → ℝ}
    {F : Lp ℝ 2 (μ.restrict Ω)} {u : V_D} (hu : IsWeakMixedEllipticState V_D κ F u) :
    continuousCompliance F (u : TauCeti.W1p μ Ω 2) =
      ∫ x in Ω, κ x * ‖TauCeti.W1p.gradient (u : TauCeti.W1p μ Ω 2) x‖ ^ 2 ∂μ := by
  rw [hu.continuousCompliance_eq_energyFormH1, energyFormH1_smul_one_zero_zero_eq_setIntegral]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

/-- Betti-type reciprocity of thermal compliance: for two weak states `u₁, u₂ ∈ V_D` under the same
isotropic conductivity `κ` and loadings `F₁, F₂`, `∫_Ω F₁ u₂ ∂μ = ∫_Ω F₂ u₁ ∂μ`. -/
theorem IsWeakMixedEllipticState.continuousCompliance_reciprocity
    {V_D : Submodule ℝ (TauCeti.W1p μ Ω 2)} {κ : EuclideanSpace ℝ ι → ℝ}
    {F₁ F₂ : Lp ℝ 2 (μ.restrict Ω)} {u₁ u₂ : V_D}
    (hu₁ : IsWeakMixedEllipticState V_D κ F₁ u₁) (hu₂ : IsWeakMixedEllipticState V_D κ F₂ u₂) :
    continuousCompliance F₁ (u₂ : TauCeti.W1p μ Ω 2) =
      continuousCompliance F₂ (u₁ : TauCeti.W1p μ Ω 2) := by
  rw [continuousCompliance_def, continuousCompliance_def, ← hu₁ u₂, ← hu₂ u₁]
  exact energyFormH1_smul_one_zero_zero_comm κ _ _

/-- Nonnegativity of thermal compliance under nonnegative conductivity `κ ≥ 0` on `Ω`. -/
theorem IsWeakMixedEllipticState.continuousCompliance_nonneg
    {V_D : Submodule ℝ (TauCeti.W1p μ Ω 2)} {κ : EuclideanSpace ℝ ι → ℝ}
    {F : Lp ℝ 2 (μ.restrict Ω)} {u : V_D}
    (hκ : ∀ x ∈ Ω, 0 ≤ κ x) (hu : IsWeakMixedEllipticState V_D κ F u) :
    0 ≤ continuousCompliance F (u : TauCeti.W1p μ Ω 2) := by
  rw [hu.continuousCompliance_eq_setIntegral_grad_sq]
  exact setIntegral_nonneg Ω.isOpen.measurableSet fun x hx ↦ mul_nonneg (hκ x hx) (sq_nonneg _)

/-- Symmetric energy representation of the continuous heat-sink objective evaluated at any weak
state `u ∈ V_D`: `J(u, w) = ∫_Ω κ(x) ‖∇u(x)‖² ∂μ + α |Dw|(Ω)`. -/
theorem IsWeakMixedEllipticState.continuousHeatSinkObj_eq_energy_add_tv
    {V_D : Submodule ℝ (TauCeti.W1p μ Ω 2)} {κ : EuclideanSpace ℝ ι → ℝ}
    {F : Lp ℝ 2 (μ.restrict Ω)} {u : V_D}
    (hu : IsWeakMixedEllipticState V_D κ F u) (α : ℝ) (w : EuclideanSpace ℝ ι → ℝ) :
    continuousHeatSinkObj μ Ω α F (u : TauCeti.W1p μ Ω 2) w =
      (∫ x in Ω, κ x * ‖TauCeti.W1p.gradient (u : TauCeti.W1p μ Ω 2) x‖ ^ 2 ∂μ) +
        α * realTotalVariationOn μ Ω w := by
  rw [continuousHeatSinkObj, hu.continuousCompliance_eq_setIntegral_grad_sq]

/-- Nonnegativity of `continuousHeatSinkObj` at any weak state when `κ ≥ 0` on `Ω` and `0 ≤ α`. -/
theorem IsWeakMixedEllipticState.continuousHeatSinkObj_nonneg
    {V_D : Submodule ℝ (TauCeti.W1p μ Ω 2)} {κ : EuclideanSpace ℝ ι → ℝ}
    {F : Lp ℝ 2 (μ.restrict Ω)} {u : V_D} {α : ℝ}
    (hκ : ∀ x ∈ Ω, 0 ≤ κ x) (hα : 0 ≤ α)
    (hu : IsWeakMixedEllipticState V_D κ F u) (w : EuclideanSpace ℝ ι → ℝ) :
    0 ≤ continuousHeatSinkObj μ Ω α F (u : TauCeti.W1p μ Ω 2) w :=
  add_nonneg (hu.continuousCompliance_nonneg hκ)
    (mul_nonneg hα (realTotalVariationOn_nonneg μ Ω w))

omit [Fintype ι] [μ.IsAddHaarMeasure] in
private lemma aestronglyMeasurable_isotropicMatrix {κ : EuclideanSpace ℝ ι → ℝ}
    (hκ : AEStronglyMeasurable κ (μ.restrict Ω)) :
    AEStronglyMeasurable (fun x ↦ κ x • (1 : Matrix ι ι ℝ)) (μ.restrict Ω) :=
  (continuous_id.smul continuous_const).comp_aestronglyMeasurable hκ

private lemma uniformlyEllipticOn_of_scalar_bounds {κ : EuclideanSpace ℝ ι → ℝ} {kMin kMax : ℝ}
    (hkMin : 0 < kMin) (hκ_bounds : ∀ x ∈ Ω, kMin ≤ κ x ∧ κ x ≤ kMax) :
    TauCeti.PDE.UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ ι))
      (fun x ↦ κ x • (1 : Matrix ι ι ℝ)) kMin (max kMin kMax) :=
  TauCeti.PDE.uniformlyEllipticOn_smul_one (Ω : Set (EuclideanSpace ℝ ι)) κ hkMin
    (le_max_left kMin kMax) fun x hx ↦
      ⟨(hκ_bounds x hx).1, (hκ_bounds x hx).2.trans (le_max_right kMin kMax)⟩

/-- Quantitative `H¹` *a priori* stability estimate for any weak mixed Dirichlet–Neumann state
`u ∈ V_D` under positive conductivity lower bound `0 < kMin ≤ κ ≤ kMax` and Poincaré constant
`0 < cP` on `V_D`: `‖u‖ ≤ ((cP ^ 2 + 1) / kMin) * ‖F‖`. -/
theorem IsWeakMixedEllipticState.norm_le_of_poincare
    {V_D : Submodule ℝ (TauCeti.W1p μ Ω 2)} {κ : EuclideanSpace ℝ ι → ℝ}
    {kMin kMax cP : ℝ} (hkMin : 0 < kMin) (hκ_meas : AEStronglyMeasurable κ (μ.restrict Ω))
    (hκ_bounds : ∀ x ∈ Ω, kMin ≤ κ x ∧ κ x ≤ kMax) (hcP_pos : 0 < cP)
    (hcP : ∀ v : V_D,
      ‖TauCeti.W1p.value (v : TauCeti.W1p μ Ω 2)‖ ≤
        cP * ‖TauCeti.W1p.gradient (v : TauCeti.W1p μ Ω 2)‖)
    {F : Lp ℝ 2 (μ.restrict Ω)} {u : V_D} (hu : IsWeakMixedEllipticState V_D κ F u) :
    ‖u‖ ≤ (cP ^ 2 + 1) / kMin * ‖F‖ := by
  have hell := uniformlyEllipticOn_of_scalar_bounds hkMin hκ_bounds
  have ha := aestronglyMeasurable_isotropicMatrix hκ_meas
  have hlower : kMin / (cP ^ 2 + 1) * ‖u‖ ^ 2 ≤
      TauCeti.PDE.energyFormH1 (fun x ↦ κ x • (1 : Matrix ι ι ℝ)) 0 0
        (u : TauCeti.W1p μ Ω 2) (u : TauCeti.W1p μ Ω 2) := by
    rw [← Submodule.norm_coe]
    exact hell.div_mul_norm_sq_le_energyFormH1_self_of_zero_drift (b := 0) (gamma := 0)
      ha aestronglyMeasurable_const (fun _ _ ↦ rfl) (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl) (hcP u)
  have hrhs : ∫ x in Ω, F x * TauCeti.W1p.value (u : TauCeti.W1p μ Ω 2) x ∂μ ≤ ‖F‖ * ‖u‖ := by
    have hinner : ∫ x in Ω, F x * TauCeti.W1p.value (u : TauCeti.W1p μ Ω 2) x ∂μ =
        ⟪F, TauCeti.W1p.value (u : TauCeti.W1p μ Ω 2)⟫_ℝ := by
      rw [L2.inner_def]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
        simp [RCLike.inner_apply, mul_comm])
    rw [hinner]
    calc ⟪F, TauCeti.W1p.value (u : TauCeti.W1p μ Ω 2)⟫_ℝ
        ≤ |⟪F, TauCeti.W1p.value (u : TauCeti.W1p μ Ω 2)⟫_ℝ| := le_abs_self _
      _ ≤ ‖F‖ * ‖TauCeti.W1p.value (u : TauCeti.W1p μ Ω 2)‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖F‖ * ‖(u : TauCeti.W1p μ Ω 2)‖ :=
          mul_le_mul_of_nonneg_left (TauCeti.W1p.norm_value_le _) (norm_nonneg F)
      _ = ‖F‖ * ‖u‖ := by rw [Submodule.norm_coe]
  have hkey : kMin / (cP ^ 2 + 1) * ‖u‖ ^ 2 ≤ ‖F‖ * ‖u‖ := (hlower.trans_eq (hu u)).trans hrhs
  rcases eq_or_lt_of_le (norm_nonneg u) with hzero | hpos
  · rw [← hzero]; positivity
  · have hlin : kMin / (cP ^ 2 + 1) * ‖u‖ ≤ ‖F‖ := by nlinarith [hkey, hpos]
    have h1 : 0 < cP ^ 2 + 1 := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ h1] at hlin
    rw [div_mul_eq_mul_div, le_div_iff₀ hkMin]; linarith

/-- **Existence and uniqueness of the weak mixed Dirichlet–Neumann elliptic state.**
Let `V_D ≤ W^{1,2}(Ω)` be a closed linear subspace satisfying a Poincaré inequality
`‖u‖_{L²(Ω)} ≤ cP ‖∇u‖_{L²(Ω)}`, and let `κ` be a.e. strongly measurable on `Ω` with uniform bounds
`0 < kMin ≤ κ(x) ≤ kMax` on `Ω`. Then for every heat source `F ∈ L²(Ω)`, there exists a unique
`u ∈ V_D` solving `IsWeakMixedEllipticState V_D κ F u`. -/
theorem existsUnique_isWeakMixedEllipticState
    (V_D : Submodule ℝ (TauCeti.W1p μ Ω 2)) (hV_closed : IsClosed (V_D : Set (TauCeti.W1p μ Ω 2)))
    (hV_poincare : ∃ cP > 0, ∀ v : V_D,
      ‖TauCeti.W1p.value (v : TauCeti.W1p μ Ω 2)‖ ≤
        cP * ‖TauCeti.W1p.gradient (v : TauCeti.W1p μ Ω 2)‖)
    {κ : EuclideanSpace ℝ ι → ℝ} {kMin kMax : ℝ} (hkMin : 0 < kMin)
    (hκ_meas : AEStronglyMeasurable κ (μ.restrict Ω))
    (hκ_bounds : ∀ x ∈ Ω, kMin ≤ κ x ∧ κ x ≤ kMax) (F : Lp ℝ 2 (μ.restrict Ω)) :
    ∃! u : V_D, IsWeakMixedEllipticState V_D κ F u := by
  let _ : SeminormedAddCommGroup (TauCeti.W1p μ Ω 2) := inferInstance
  let _ : NormedSpace ℝ (TauCeti.W1p μ Ω 2) := inferInstance
  let _ : NormedAddCommGroup V_D := inferInstance
  let _ : InnerProductSpace ℝ V_D := inferInstance
  have _ : CompleteSpace V_D := hV_closed.completeSpace_coe
  obtain ⟨cP, hcP_pos, hcP⟩ := hV_poincare
  have hell := uniformlyEllipticOn_of_scalar_bounds hkMin hκ_bounds
  have ha := aestronglyMeasurable_isotropicMatrix hκ_meas
  have hcoeff := TauCeti.PDE.memLp_energyIntegrand_of_bounds (b := 0) (c := 0) (beta := 0)
    (gamma := 0) hell.upper_nonneg ha aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _x hx eta xi ↦ hell.upper_bound hx eta xi) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  let B : V_D →L[ℝ] V_D →L[ℝ] ℝ :=
    (TauCeti.PDE.energyFormH1L hcoeff).bilinearComp V_D.subtypeL V_D.subtypeL
  have hB_coer : IsCoercive B := by
    refine ⟨kMin / (cP ^ 2 + 1), by positivity, fun w ↦ ?_⟩
    change kMin / (cP ^ 2 + 1) * ‖w‖ * ‖w‖ ≤
      TauCeti.PDE.energyFormH1L hcoeff (w : TauCeti.W1p μ Ω 2) (w : TauCeti.W1p μ Ω 2)
    rw [TauCeti.PDE.energyFormH1L_apply]
    calc kMin / (cP ^ 2 + 1) * ‖w‖ * ‖w‖
        = kMin / (cP ^ 2 + 1) * ‖(w : TauCeti.W1p μ Ω 2)‖ ^ 2 := by rw [Submodule.norm_coe]; ring
      _ ≤ TauCeti.PDE.energyFormH1 (fun x ↦ κ x • (1 : Matrix ι ι ℝ)) 0 0
            (w : TauCeti.W1p μ Ω 2) (w : TauCeti.W1p μ Ω 2) :=
          hell.div_mul_norm_sq_le_energyFormH1_self_of_zero_drift (b := 0) (gamma := 0)
            ha aestronglyMeasurable_const (fun _ _ ↦ rfl) (fun _ _ ↦ by simp)
            (fun _ _ ↦ le_rfl) (hcP w)
  let ℓ : StrongDual ℝ V_D := (innerSL ℝ F).comp (TauCeti.W1p.valueL.comp V_D.subtypeL)
  have hℓ_eq : ∀ φ : V_D,
      ℓ φ = ∫ x in Ω, F x * TauCeti.W1p.value (φ : TauCeti.W1p μ Ω 2) x ∂μ := fun φ ↦ by
    simp only [ℓ, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      TauCeti.W1p.valueL_apply, innerSL_apply_apply, L2.inner_def]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      simp [RCLike.inner_apply, mul_comm])
  have hB_eq : ∀ u φ : V_D,
      B u φ = TauCeti.PDE.energyFormH1 (fun x ↦ κ x • (1 : Matrix ι ι ℝ)) 0 0
        (u : TauCeti.W1p μ Ω 2) (φ : TauCeti.W1p μ Ω 2) := fun u φ ↦ by
    simp only [B, ContinuousLinearMap.bilinearComp_apply, Submodule.subtypeL_apply,
      TauCeti.PDE.energyFormH1L_apply]
  simpa only [isWeakMixedEllipticState_iff, ← hB_eq, ← hℓ_eq] using hB_coer.existsUnique_forall_eq ℓ

/-- Specialization of `existsUnique_isWeakMixedEllipticState` to the affine two-material
conductivity `twoMaterialConductivity k₀ k₁ ∘ w` (`0 < k₀`, `0 < k₁`) for any a.e. strongly
measurable design `w` taking values in `[0, 1]` on `Ω`. -/
theorem existsUnique_isWeakMixedEllipticState_twoMaterialConductivity
    (V_D : Submodule ℝ (TauCeti.W1p μ Ω 2)) (hV_closed : IsClosed (V_D : Set (TauCeti.W1p μ Ω 2)))
    (hV_poincare : ∃ cP > 0, ∀ v : V_D,
      ‖TauCeti.W1p.value (v : TauCeti.W1p μ Ω 2)‖ ≤
        cP * ‖TauCeti.W1p.gradient (v : TauCeti.W1p μ Ω 2)‖)
    {k₀ k₁ : ℝ} (hk₀ : 0 < k₀) (hk₁ : 0 < k₁) {w : EuclideanSpace ℝ ι → ℝ}
    (hw_meas : AEStronglyMeasurable w (μ.restrict Ω)) (hw_Icc : ∀ x ∈ Ω, w x ∈ Icc (0 : ℝ) 1)
    (F : Lp ℝ 2 (μ.restrict Ω)) :
    ∃! u : V_D, IsWeakMixedEllipticState V_D (twoMaterialConductivity k₀ k₁ ∘ w) F u := by
  have hcont : Continuous (twoMaterialConductivity k₀ k₁) := by
    unfold twoMaterialConductivity; fun_prop
  exact existsUnique_isWeakMixedEllipticState V_D hV_closed hV_poincare (lt_min hk₀ hk₁)
    (hcont.comp_aestronglyMeasurable hw_meas)
    (fun x hx ↦ twoMaterialConductivity_mem_Icc (hw_Icc x hx)) F

/-- Every admissible binary design `w` with positive material conductivities `0 < k₀, k₁` induces a
unique weak mixed Dirichlet–Neumann state `u ∈ V_D`. -/
theorem IsAdmissibleBinaryDesign.existsUnique_weakState
    {vMax : ℝ} {w : EuclideanSpace ℝ ι → ℝ} (hw : IsAdmissibleBinaryDesign μ Ω vMax w)
    (V_D : Submodule ℝ (TauCeti.W1p μ Ω 2)) (hV_closed : IsClosed (V_D : Set (TauCeti.W1p μ Ω 2)))
    (hV_poincare : ∃ cP > 0, ∀ v : V_D,
      ‖TauCeti.W1p.value (v : TauCeti.W1p μ Ω 2)‖ ≤
        cP * ‖TauCeti.W1p.gradient (v : TauCeti.W1p μ Ω 2)‖)
    {k₀ k₁ : ℝ} (hk₀ : 0 < k₀) (hk₁ : 0 < k₁) (F : Lp ℝ 2 (μ.restrict Ω)) :
    ∃! u : V_D, IsWeakMixedEllipticState V_D (twoMaterialConductivity k₀ k₁ ∘ w) F u :=
  existsUnique_isWeakMixedEllipticState_twoMaterialConductivity V_D hV_closed hV_poincare
    hk₀ hk₁ hw.1.aestronglyMeasurable (fun x hx ↦ (hw.2.1 x hx).mem_Icc) F

/-- Specialization of `existsUnique_isWeakMixedEllipticState` to the SIMP conductivity law
`simpConductivity δ p ∘ v` (`0 < δ ≤ 1`, `0 < p`) for any a.e. strongly measurable relaxed density
`v` taking values in `[0, 1]` on `Ω`. -/
theorem existsUnique_isWeakMixedEllipticState_simpConductivity
    (V_D : Submodule ℝ (TauCeti.W1p μ Ω 2)) (hV_closed : IsClosed (V_D : Set (TauCeti.W1p μ Ω 2)))
    (hV_poincare : ∃ cP > 0, ∀ v : V_D,
      ‖TauCeti.W1p.value (v : TauCeti.W1p μ Ω 2)‖ ≤
        cP * ‖TauCeti.W1p.gradient (v : TauCeti.W1p μ Ω 2)‖)
    {δ p : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hp : 0 < p) {v : EuclideanSpace ℝ ι → ℝ}
    (hv_meas : AEStronglyMeasurable v (μ.restrict Ω)) (hv_Icc : ∀ x ∈ Ω, v x ∈ Icc (0 : ℝ) 1)
    (F : Lp ℝ 2 (μ.restrict Ω)) :
    ∃! u : V_D, IsWeakMixedEllipticState V_D (simpConductivity δ p ∘ v) F u := by
  have hcont : Continuous (simpConductivity δ p) :=
    continuous_const.add (continuous_const.mul (Real.continuous_rpow_const hp.le))
  exact existsUnique_isWeakMixedEllipticState V_D hV_closed hV_poincare hδ0
    (hcont.comp_aestronglyMeasurable hv_meas)
    (fun x hx ↦ simpConductivity_mem_Icc hδ1 hp.le (hv_Icc x hx)) F

/-- Every admissible relaxed design `v` with `0 < δ ≤ 1` and `0 < p` induces a unique weak mixed
Dirichlet–Neumann state `u ∈ V_D` under the SIMP conductivity law. -/
theorem IsAdmissibleRelaxedDesign.existsUnique_weakState_simpConductivity
    {vMax : ℝ} {v : EuclideanSpace ℝ ι → ℝ} (hv : IsAdmissibleRelaxedDesign μ Ω vMax v)
    (V_D : Submodule ℝ (TauCeti.W1p μ Ω 2)) (hV_closed : IsClosed (V_D : Set (TauCeti.W1p μ Ω 2)))
    (hV_poincare : ∃ cP > 0, ∀ φ : V_D,
      ‖TauCeti.W1p.value (φ : TauCeti.W1p μ Ω 2)‖ ≤
        cP * ‖TauCeti.W1p.gradient (φ : TauCeti.W1p μ Ω 2)‖)
    {δ p : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hp : 0 < p) (F : Lp ℝ 2 (μ.restrict Ω)) :
    ∃! u : V_D, IsWeakMixedEllipticState V_D (simpConductivity δ p ∘ v) F u :=
  existsUnique_isWeakMixedEllipticState_simpConductivity V_D hV_closed hV_poincare
    hδ0 hδ1 hp hv.1.aestronglyMeasurable hv.2.1 F

/-- Feasibility of a state-design pair `(u, w)` for the continuous heat-sink topology optimization
problem `\eqref{eq:original_prob}`: `w` is an admissible binary BV design and `u ∈ V_D` solves the
weak mixed Dirichlet–Neumann elliptic state equation under two-material conductivity
`twoMaterialConductivity k₀ k₁ ∘ w`. -/
def IsContinuousHeatSinkFeasible (V_D : Submodule ℝ (TauCeti.W1p μ Ω 2))
    (k₀ k₁ vMax : ℝ) (F : Lp ℝ 2 (μ.restrict Ω))
    (u : V_D) (w : EuclideanSpace ℝ ι → ℝ) : Prop :=
  IsAdmissibleBinaryDesign μ Ω vMax w ∧
    IsWeakMixedEllipticState V_D (twoMaterialConductivity k₀ k₁ ∘ w) F u

theorem isContinuousHeatSinkFeasible_def (V_D : Submodule ℝ (TauCeti.W1p μ Ω 2))
    (k₀ k₁ vMax : ℝ) (F : Lp ℝ 2 (μ.restrict Ω))
    (u : V_D) (w : EuclideanSpace ℝ ι → ℝ) :
    IsContinuousHeatSinkFeasible V_D k₀ k₁ vMax F u w =
      (IsAdmissibleBinaryDesign μ Ω vMax w ∧
        IsWeakMixedEllipticState V_D (twoMaterialConductivity k₀ k₁ ∘ w) F u) := rfl

@[simp, grind =] theorem isContinuousHeatSinkFeasible_iff
    (V_D : Submodule ℝ (TauCeti.W1p μ Ω 2)) (k₀ k₁ vMax : ℝ) (F : Lp ℝ 2 (μ.restrict Ω))
    (u : V_D) (w : EuclideanSpace ℝ ι → ℝ) :
    IsContinuousHeatSinkFeasible V_D k₀ k₁ vMax F u w ↔
      IsAdmissibleBinaryDesign μ Ω vMax w ∧
        IsWeakMixedEllipticState V_D (twoMaterialConductivity k₀ k₁ ∘ w) F u := Iff.rfl

/-- Global optimality of `(uStar, wStar)` for the continuous heat-sink topology optimization
problem `\eqref{eq:original_prob}`. -/
def IsContinuousHeatSinkOpt (V_D : Submodule ℝ (TauCeti.W1p μ Ω 2))
    (k₀ k₁ α vMax : ℝ) (F : Lp ℝ 2 (μ.restrict Ω))
    (uStar : V_D) (wStar : EuclideanSpace ℝ ι → ℝ) : Prop :=
  IsContinuousHeatSinkFeasible V_D k₀ k₁ vMax F uStar wStar ∧
    ∀ (u : V_D) (w : EuclideanSpace ℝ ι → ℝ),
      IsContinuousHeatSinkFeasible V_D k₀ k₁ vMax F u w →
        continuousHeatSinkObj μ Ω α F (uStar : TauCeti.W1p μ Ω 2) wStar ≤
          continuousHeatSinkObj μ Ω α F (u : TauCeti.W1p μ Ω 2) w

theorem isContinuousHeatSinkOpt_def (V_D : Submodule ℝ (TauCeti.W1p μ Ω 2))
    (k₀ k₁ α vMax : ℝ) (F : Lp ℝ 2 (μ.restrict Ω))
    (uStar : V_D) (wStar : EuclideanSpace ℝ ι → ℝ) :
    IsContinuousHeatSinkOpt V_D k₀ k₁ α vMax F uStar wStar =
      (IsContinuousHeatSinkFeasible V_D k₀ k₁ vMax F uStar wStar ∧
        ∀ (u : V_D) (w : EuclideanSpace ℝ ι → ℝ),
          IsContinuousHeatSinkFeasible V_D k₀ k₁ vMax F u w →
            continuousHeatSinkObj μ Ω α F (uStar : TauCeti.W1p μ Ω 2) wStar ≤
              continuousHeatSinkObj μ Ω α F (u : TauCeti.W1p μ Ω 2) w) := rfl

@[simp, grind =] theorem isContinuousHeatSinkOpt_iff
    (V_D : Submodule ℝ (TauCeti.W1p μ Ω 2)) (k₀ k₁ α vMax : ℝ) (F : Lp ℝ 2 (μ.restrict Ω))
    (uStar : V_D) (wStar : EuclideanSpace ℝ ι → ℝ) :
    IsContinuousHeatSinkOpt V_D k₀ k₁ α vMax F uStar wStar ↔
      IsContinuousHeatSinkFeasible V_D k₀ k₁ vMax F uStar wStar ∧
        ∀ (u : V_D) (w : EuclideanSpace ℝ ι → ℝ),
          IsContinuousHeatSinkFeasible V_D k₀ k₁ vMax F u w →
            continuousHeatSinkObj μ Ω α F (uStar : TauCeti.W1p μ Ω 2) wStar ≤
              continuousHeatSinkObj μ Ω α F (u : TauCeti.W1p μ Ω 2) w := Iff.rfl

/-- Nonnegativity of the continuous heat-sink objective at any globally optimal pair
`(uStar, wStar)` when `0 ≤ k₀`, `0 ≤ k₁`, and `0 ≤ α`. -/
theorem IsContinuousHeatSinkOpt.nonneg
    {V_D : Submodule ℝ (TauCeti.W1p μ Ω 2)} {k₀ k₁ α vMax : ℝ} {F : Lp ℝ 2 (μ.restrict Ω)}
    {uStar : V_D} {wStar : EuclideanSpace ℝ ι → ℝ}
    (hk₀ : 0 ≤ k₀) (hk₁ : 0 ≤ k₁) (hα : 0 ≤ α)
    (hopt : IsContinuousHeatSinkOpt V_D k₀ k₁ α vMax F uStar wStar) :
    0 ≤ continuousHeatSinkObj μ Ω α F (uStar : TauCeti.W1p μ Ω 2) wStar :=
  hopt.1.2.continuousHeatSinkObj_nonneg
    (fun x hx ↦
      (le_min hk₀ hk₁).trans (min_le_twoMaterialConductivity (hopt.1.1.2.1 x hx).mem_Icc))
    hα wStar

end DecidableIndex

end WeakStateAndObjective

end Papers.arxiv_2509_19888
