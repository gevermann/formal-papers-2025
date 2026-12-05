module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simão Correia, José Natário, Jorge Drumond
   Silva, "Elastic rigid rod in an expanding universe", arXiv:2507.21227 (v1),
   https://arxiv.org/abs/2507.21227. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2507_21227.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Characteristic Banach Space, Clamped Extensions, and Kernel Bounds

Boundary condition parameterization (`IBVP` Dirichlet vs. `IBVP2` nonlinear Robin), initial data
compatibility, the Banach space `(C⁰([τ₀, τ₁] × [0, 1]))³` with `L¹` product norm, clamped
continuous extensions to `ℝ × ℝ`, and uniform/Lipschitz bounds for the characteristic kernel and
trace integrals from Appendix B of `Expanding_rod.tex`.

## Main declarations

- `BdryCondition`, `bcoeff`, `bdryTerm`: unified Dirichlet (`IBVP`) and Robin (`IBVP2`) boundary
  terms.
- `CompatibleInitTriple`, `CompatibleInitData`: continuous and `C^2 × C^1` initial data
  compatibility on `rodInterval = [0, 1]`.
- `rodSupNorm`, `stripSupNorm`, `LocalCharSpace`, `mkCharTuple`: spatial and spacetime `L^∞`
  norms and the Banach space `(C⁰([τ₀, τ₁] × [0, 1]))³`.
- `clampIcc`, `stripClamp`, `stripExt`, `kernExt`: continuous clamped extensions and nonlinear
  source kernel `K e^{-2u}` together with continuity and Lipschitz bounds.

## Source correspondence

- `Expanding_rod.tex`, Appendix B (`\label{appendixB}`): `\eqref{norm}`, `\eqref{IBVP4}` kernel,
  and initial compatibility.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_21227

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Topology

/-! ### 1. Boundary Conditions and Initial Compatibility -/

/-- Boundary condition type: Dirichlet (`IBVP`) or nonlinear Robin (`IBVP2`) with coupling `σ`. -/
inductive BdryCondition : Type
  | dirichlet : BdryCondition
  | robin (σ : ℝ) : BdryCondition

/-- Effective boundary coefficient `0` for Dirichlet and `|σ|` for Robin `σ`. -/
def bcoeff (bc : BdryCondition) : ℝ :=
  match bc with | .dirichlet => 0 | .robin σ => |σ|

theorem bcoeff_def (bc : BdryCondition) :
    bcoeff bc = match bc with | .dirichlet => 0 | .robin σ => |σ| := by rfl

@[simp] theorem bcoeff_dirichlet : bcoeff .dirichlet = 0 := by rfl
@[simp] theorem bcoeff_robin (σ : ℝ) : bcoeff (.robin σ) = |σ| := by rfl

/-- Nonnegativity of `bcoeff bc`. -/
theorem bcoeff_nonneg (bc : BdryCondition) : 0 ≤ bcoeff bc := by
  cases bc with | dirichlet => exact le_rfl | robin σ => exact abs_nonneg σ

/-- Unified boundary reflection term in `\eqref{IBVP4}`: `-wval` for Dirichlet and
`wval - 2 * σ * sinh uval` for Robin `σ`. -/
def bdryTerm (bc : BdryCondition) (uval wval : ℝ) : ℝ :=
  match bc with | .dirichlet => -wval | .robin σ => wval - 2 * σ * Real.sinh uval

theorem bdryTerm_def (bc : BdryCondition) (uval wval : ℝ) :
    bdryTerm bc uval wval =
      match bc with
      | .dirichlet => -wval
      | .robin σ => wval - 2 * σ * Real.sinh uval := by rfl

@[simp] theorem bdryTerm_dirichlet (uval wval : ℝ) :
    bdryTerm .dirichlet uval wval = -wval := by rfl

@[simp] theorem bdryTerm_robin (σ uval wval : ℝ) :
    bdryTerm (.robin σ) uval wval = wval - 2 * σ * Real.sinh uval := by rfl

private theorem abs_sinh_le_of_abs_le {x B : ℝ} (hx : |x| ≤ B) : |Real.sinh x| ≤ Real.sinh B :=
  abs_le.mpr ⟨by linarith [Real.sinh_neg B, Real.sinh_le_sinh.mpr (abs_le.mp hx).1],
    Real.sinh_le_sinh.mpr (abs_le.mp hx).2⟩

private theorem abs_sinh_sub_sinh_le {x₁ x₂ R : ℝ} (hx₁ : |x₁| ≤ R) (hx₂ : |x₂| ≤ R) :
    |Real.sinh x₁ - Real.sinh x₂| ≤ Real.cosh R * |x₁ - x₂| := by
  have hbd : ∀ t ∈ Set.Icc (-R) R, ‖Real.cosh t‖ ≤ Real.cosh R := fun t ht ↦ by
    rw [Real.norm_of_nonneg (Real.cosh_pos t).le]
    exact Real.cosh_le_cosh.mpr ((abs_le.mpr ht).trans (le_abs_self R))
  simpa [Real.dist_eq] using (convex_Icc (-R) R).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (Real.hasDerivAt_sinh t).hasDerivWithinAt) hbd (abs_le.mp hx₂) (abs_le.mp hx₁)

private theorem abs_exp_neg_two_sub_le {x₁ x₂ R : ℝ} (hx₁ : |x₁| ≤ R) (hx₂ : |x₂| ≤ R) :
    |Real.exp (-2 * x₁) - Real.exp (-2 * x₂)| ≤ 2 * Real.exp (2 * R) * |x₁ - x₂| := by
  have hd : ∀ t ∈ Set.Icc (-R) R, HasDerivWithinAt (fun s : ℝ ↦ Real.exp (-2 * s))
      (-2 * Real.exp (-2 * t)) (Set.Icc (-R) R) t := fun t _ ↦ by
    convert ((hasDerivAt_id t).const_mul (-2 : ℝ)).exp.hasDerivWithinAt using 1
    · ext s; simp
    · simp; ring
  have hbd : ∀ t ∈ Set.Icc (-R) R, ‖-2 * Real.exp (-2 * t)‖ ≤ 2 * Real.exp (2 * R) :=
    fun t ht ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [ht.1])) zero_le_two
  simpa [Real.dist_eq] using (convex_Icc (-R) R).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd hbd (abs_le.mp hx₂) (abs_le.mp hx₁)

/-- Growth bound on the unified boundary reflection term `bdryTerm`. -/
theorem abs_bdryTerm_le (bc : BdryCondition) {uval wval B : ℝ} (hu : |uval| ≤ B) :
    |bdryTerm bc uval wval| ≤ |wval| + 2 * bcoeff bc * Real.sinh B := by
  cases bc with
  | dirichlet => simp [abs_neg]
  | robin σ =>
    rw [bdryTerm_robin, bcoeff_robin]
    calc |wval - 2 * σ * Real.sinh uval| ≤ |wval| + |2 * σ * Real.sinh uval| := abs_sub _ _
      _ = |wval| + 2 * |σ| * |Real.sinh uval| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ |wval| + 2 * |σ| * Real.sinh B := by gcongr; exact abs_sinh_le_of_abs_le hu

/-- Local Lipschitz bound on the unified boundary reflection term `bdryTerm`. -/
theorem abs_bdryTerm_sub_le (bc : BdryCondition) {u₁ u₂ w₁ w₂ R : ℝ}
    (hu₁ : |u₁| ≤ R) (hu₂ : |u₂| ≤ R) :
    |bdryTerm bc u₁ w₁ - bdryTerm bc u₂ w₂| ≤
      |w₁ - w₂| + 2 * bcoeff bc * Real.cosh R * |u₁ - u₂| := by
  cases bc with
  | dirichlet =>
    simp only [bdryTerm_dirichlet, bcoeff_dirichlet, mul_zero, zero_mul, add_zero]
    rw [show -w₁ - -w₂ = -(w₁ - w₂) by ring, abs_neg]
  | robin σ =>
    rw [bdryTerm_robin, bdryTerm_robin, bcoeff_robin,
      show (w₁ - 2 * σ * Real.sinh u₁) - (w₂ - 2 * σ * Real.sinh u₂) =
        (w₁ - w₂) - 2 * σ * (Real.sinh u₁ - Real.sinh u₂) by ring]
    calc |(w₁ - w₂) - 2 * σ * (Real.sinh u₁ - Real.sinh u₂)|
        ≤ |w₁ - w₂| + |2 * σ * (Real.sinh u₁ - Real.sinh u₂)| := abs_sub _ _
      _ = |w₁ - w₂| + 2 * |σ| * |Real.sinh u₁ - Real.sinh u₂| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ |w₁ - w₂| + 2 * |σ| * (Real.cosh R * |u₁ - u₂|) := by
          gcongr; exact abs_sinh_sub_sinh_le hu₁ hu₂
      _ = |w₁ - w₂| + 2 * |σ| * Real.cosh R * |u₁ - u₂| := by ring

/-- Continuous-level compatibility of an initial characteristic triple `(u₀, v₀, w₀)` on
`rodInterval = [0, 1]`. -/
structure CompatibleInitTriple (bc : BdryCondition) (u₀ v₀ w₀ : ℝ → ℝ) : Prop where
  /-- Continuity of `u₀` on `[0, 1]`. -/
  cont_u : ContinuousOn u₀ rodInterval
  /-- Continuity of `v₀` on `[0, 1]`. -/
  cont_v : ContinuousOn v₀ rodInterval
  /-- Continuity of `w₀` on `[0, 1]`. -/
  cont_w : ContinuousOn w₀ rodInterval
  /-- Boundary compatibility at `λ = 0` and `λ = 1`. -/
  bdry : match bc with
    | .dirichlet => u₀ 0 = 0 ∧ u₀ 1 = 0 ∧ v₀ 0 + w₀ 0 = 0 ∧ v₀ 1 + w₀ 1 = 0
    | .robin σ =>
        v₀ 0 - w₀ 0 = 2 * σ * Real.sinh (u₀ 0) ∧ w₀ 1 - v₀ 1 = 2 * σ * Real.sinh (u₀ 1)

/-- Boundary reflection identity at `λ = 0` for a compatible initial triple. -/
theorem CompatibleInitTriple.bdry_zero {bc : BdryCondition} {u₀ v₀ w₀ : ℝ → ℝ}
    (h : CompatibleInitTriple bc u₀ v₀ w₀) : bdryTerm bc (u₀ 0) (v₀ 0) = w₀ 0 := by
  have hb := h.bdry
  cases bc with
  | dirichlet => simp only [bdryTerm_dirichlet]; linarith [hb.2.2.1]
  | robin σ => simp only [bdryTerm_robin]; linarith [hb.1]

/-- Boundary reflection identity at `λ = 1` for a compatible initial triple. -/
theorem CompatibleInitTriple.bdry_one {bc : BdryCondition} {u₀ v₀ w₀ : ℝ → ℝ}
    (h : CompatibleInitTriple bc u₀ v₀ w₀) : bdryTerm bc (u₀ 1) (w₀ 1) = v₀ 1 := by
  have hb := h.bdry
  cases bc with
  | dirichlet => simp only [bdryTerm_dirichlet]; linarith [hb.2.2.2]
  | robin σ => simp only [bdryTerm_robin]; linarith [hb.2]

/-- Compatibility of `C^2 × C^1` Cauchy data `(f, g)` on `rodInterval = [0, 1]` with `bc`. -/
def CompatibleInitData (bc : BdryCondition) (f g : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 f rodInterval ∧ ContDiffOn ℝ 1 g rodInterval ∧
    match bc with
    | .dirichlet => f 0 = 0 ∧ f 1 = 0 ∧ g 0 = 0 ∧ g 1 = 0
    | .robin σ => derivWithin f rodInterval 0 = σ * Real.sinh (f 0) ∧
        derivWithin f rodInterval 1 = -σ * Real.sinh (f 1)

theorem compatibleInitData_def (bc : BdryCondition) (f g : ℝ → ℝ) :
    CompatibleInitData bc f g ↔ ContDiffOn ℝ 2 f rodInterval ∧ ContDiffOn ℝ 1 g rodInterval ∧
      match bc with
      | .dirichlet => f 0 = 0 ∧ f 1 = 0 ∧ g 0 = 0 ∧ g 1 = 0
      | .robin σ => derivWithin f rodInterval 0 = σ * Real.sinh (f 0) ∧
          derivWithin f rodInterval 1 = -σ * Real.sinh (f 1) := by exact Iff.rfl

@[simp] theorem compatibleInitData_dirichlet_iff {f g : ℝ → ℝ} :
    CompatibleInitData .dirichlet f g ↔ ContDiffOn ℝ 2 f rodInterval ∧
      ContDiffOn ℝ 1 g rodInterval ∧ f 0 = 0 ∧ f 1 = 0 ∧ g 0 = 0 ∧ g 1 = 0 := by exact Iff.rfl

@[simp] theorem compatibleInitData_robin_iff {σ : ℝ} {f g : ℝ → ℝ} :
    CompatibleInitData (.robin σ) f g ↔ ContDiffOn ℝ 2 f rodInterval ∧
      ContDiffOn ℝ 1 g rodInterval ∧ derivWithin f rodInterval 0 = σ * Real.sinh (f 0) ∧
      derivWithin f rodInterval 1 = -σ * Real.sinh (f 1) := by exact Iff.rfl

/-- Continuity of the initial displacement `f` on `[0, 1]`. -/
theorem CompatibleInitData.continuousOn_f {bc : BdryCondition} {f g : ℝ → ℝ}
    (h : CompatibleInitData bc f g) : ContinuousOn f rodInterval := h.1.continuousOn

/-- Continuity of the initial velocity `g` on `[0, 1]`. -/
theorem CompatibleInitData.continuousOn_g {bc : BdryCondition} {f g : ℝ → ℝ}
    (h : CompatibleInitData bc f g) : ContinuousOn g rodInterval := h.2.1.continuousOn

/-- Continuity of the spatial derivative `f'` on `[0, 1]`. -/
theorem CompatibleInitData.continuousOn_deriv_f {bc : BdryCondition} {f g : ℝ → ℝ}
    (h : CompatibleInitData bc f g) : ContinuousOn (derivWithin f rodInterval) rodInterval :=
  h.1.continuousOn_derivWithin uniqueDiffOn_rodInterval one_le_two

/-- Induced compatible characteristic initial triple `(f, g + f', g - f')`. -/
theorem CompatibleInitData.compatibleInitTriple {bc : BdryCondition} {f g : ℝ → ℝ}
    (h : CompatibleInitData bc f g) :
    CompatibleInitTriple bc f (fun y ↦ g y + derivWithin f rodInterval y)
      (fun y ↦ g y - derivWithin f rodInterval y) where
  cont_u := h.continuousOn_f
  cont_v := h.continuousOn_g.add h.continuousOn_deriv_f
  cont_w := h.continuousOn_g.sub h.continuousOn_deriv_f
  bdry := by
    have hb := h.2.2
    cases bc with
    | dirichlet => refine ⟨hb.1, hb.2.1, ?_, ?_⟩ <;> linarith [hb.2.2.1, hb.2.2.2]
    | robin σ => refine ⟨?_, ?_⟩ <;> linarith [hb.1, hb.2]

/-! ### 2. Spatial/Spacetime Supremum Norms and `LocalCharSpace` -/

/-- Spatial `L^∞([0, 1])` norm `sup_{λ ∈ [0, 1]} |h(λ)|`. -/
def rodSupNorm (h : ℝ → ℝ) : ℝ := sSup ((fun y ↦ |h y|) '' rodInterval)

theorem rodSupNorm_def (h : ℝ → ℝ) :
    rodSupNorm h = sSup ((fun y ↦ |h y|) '' rodInterval) := by rfl

private theorem bddAbove_abs_image_rod (h : ℝ → ℝ) (hc : ContinuousOn h rodInterval) :
    BddAbove ((fun y ↦ |h y|) '' rodInterval) :=
  (isCompact_rodInterval.image_of_continuousOn hc.abs).bddAbove

/-- Nonnegativity of `rodSupNorm`. -/
theorem rodSupNorm_nonneg (h : ℝ → ℝ) : 0 ≤ rodSupNorm h := by
  rw [rodSupNorm_def]
  by_cases hbdd : BddAbove ((fun y ↦ |h y|) '' rodInterval)
  · exact le_trans (abs_nonneg (h 0)) (le_csSup hbdd ⟨0, zero_mem_rodInterval, rfl⟩)
  · rw [Real.sSup_of_not_bddAbove hbdd]

/-- Pointwise bound `|h y| ≤ rodSupNorm h` for `y ∈ [0, 1]`. -/
theorem abs_le_rodSupNorm {h : ℝ → ℝ} (hc : ContinuousOn h rodInterval)
    {y : ℝ} (hy : y ∈ rodInterval) : |h y| ≤ rodSupNorm h := by
  rw [rodSupNorm_def]; exact le_csSup (bddAbove_abs_image_rod h hc) ⟨y, hy, rfl⟩

/-- Characterization of `rodSupNorm h ≤ M`. -/
theorem rodSupNorm_le_iff {h : ℝ → ℝ} (hc : ContinuousOn h rodInterval) {M : ℝ} :
    rodSupNorm h ≤ M ↔ ∀ y ∈ rodInterval, |h y| ≤ M := by
  rw [rodSupNorm_def, csSup_le_iff (bddAbove_abs_image_rod h hc) (rodInterval_nonempty.image _)]
  exact ⟨fun hle y hy ↦ hle |h y| ⟨y, hy, rfl⟩, fun hle _ ⟨y, hy, hyr⟩ ↦ hyr ▸ hle y hy⟩

/-- Compact spacetime strip `[τ₀, τ₁] × [0, 1]` is compact. -/
theorem isCompact_compactStrip (τ₀ τ₁ : ℝ) : IsCompact (compactStrip τ₀ τ₁) := by
  rw [compactStrip_def]; exact isCompact_Icc.prod isCompact_rodInterval

instance instCompactSpaceCompactStrip (τ₀ τ₁ : ℝ) : CompactSpace (compactStrip τ₀ τ₁) :=
  isCompact_iff_compactSpace.mp (isCompact_compactStrip τ₀ τ₁)

/-- Nonemptiness of `compactStrip τ₀ τ₁` when `τ₀ ≤ τ₁`. -/
theorem compactStrip_nonempty {τ₀ τ₁ : ℝ} (hτ : τ₀ ≤ τ₁) : (compactStrip τ₀ τ₁).Nonempty :=
  ⟨(τ₀, 0), mem_compactStrip_iff.mpr ⟨⟨le_rfl, hτ⟩, zero_mem_rodInterval⟩⟩

/-- Monotonicity of `compactStrip` under subintervals `[a, b] ⊆ [τ₀, τ₁]`. -/
theorem compactStrip_subset {τ₀ a b τ₁ : ℝ} (hτa : τ₀ ≤ a) (hbτ : b ≤ τ₁) :
    compactStrip a b ⊆ compactStrip τ₀ τ₁ := fun _ hp ↦ by
  rw [mem_compactStrip_iff] at hp ⊢; exact ⟨⟨hτa.trans hp.1.1, hp.1.2.trans hbτ⟩, hp.2⟩

/-- Spacetime `L^∞([τ₀, τ₁] × [0, 1])` norm `sup_{(τ, λ) ∈ [τ₀, τ₁] × [0, 1]} |K(τ, λ)|`. -/
def stripSupNorm (τ₀ τ₁ : ℝ) (K : ℝ × ℝ → ℝ) : ℝ :=
  sSup ((fun p ↦ |K p|) '' compactStrip τ₀ τ₁)

theorem stripSupNorm_def (τ₀ τ₁ : ℝ) (K : ℝ × ℝ → ℝ) :
    stripSupNorm τ₀ τ₁ K = sSup ((fun p ↦ |K p|) '' compactStrip τ₀ τ₁) := by rfl

private theorem bddAbove_abs_image_strip {τ₀ τ₁ : ℝ} {K : ℝ × ℝ → ℝ}
    (hK : ContinuousOn K (compactStrip τ₀ τ₁)) :
    BddAbove ((fun p ↦ |K p|) '' compactStrip τ₀ τ₁) :=
  ((isCompact_compactStrip τ₀ τ₁).image_of_continuousOn hK.abs).bddAbove

/-- Nonnegativity of `stripSupNorm`. -/
theorem stripSupNorm_nonneg (τ₀ τ₁ : ℝ) (K : ℝ × ℝ → ℝ) : 0 ≤ stripSupNorm τ₀ τ₁ K := by
  rw [stripSupNorm_def]
  by_cases hne : (compactStrip τ₀ τ₁).Nonempty
  · by_cases hbdd : BddAbove ((fun p ↦ |K p|) '' compactStrip τ₀ τ₁)
    · rcases hne with ⟨p, hp⟩; exact le_trans (abs_nonneg (K p)) (le_csSup hbdd ⟨p, hp, rfl⟩)
    · rw [Real.sSup_of_not_bddAbove hbdd]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, Real.sSup_empty]

/-- Pointwise bound `|K p| ≤ stripSupNorm τ₀ τ₁ K` on `compactStrip τ₀ τ₁`. -/
theorem abs_le_stripSupNorm {τ₀ τ₁ : ℝ} {K : ℝ × ℝ → ℝ}
    (hK : ContinuousOn K (compactStrip τ₀ τ₁)) {p : ℝ × ℝ} (hp : p ∈ compactStrip τ₀ τ₁) :
    |K p| ≤ stripSupNorm τ₀ τ₁ K := by
  rw [stripSupNorm_def]; exact le_csSup (bddAbove_abs_image_strip hK) ⟨p, hp, rfl⟩

/-- Characterization of `stripSupNorm τ₀ τ₁ K ≤ M`. -/
theorem stripSupNorm_le_iff {τ₀ τ₁ : ℝ} (hτ : τ₀ ≤ τ₁) {K : ℝ × ℝ → ℝ}
    (hK : ContinuousOn K (compactStrip τ₀ τ₁)) {M : ℝ} :
    stripSupNorm τ₀ τ₁ K ≤ M ↔ ∀ p ∈ compactStrip τ₀ τ₁, |K p| ≤ M := by
  rw [stripSupNorm_def,
    csSup_le_iff (bddAbove_abs_image_strip hK) ((compactStrip_nonempty hτ).image _)]
  exact ⟨fun hle p hp ↦ hle |K p| ⟨p, hp, rfl⟩, fun hle _ ⟨p, hp, hpr⟩ ↦ hpr ▸ hle p hp⟩

/-- Monotonicity of `stripSupNorm` on subintervals `[a, b] ⊆ [τ₀, τ₁]`. -/
theorem stripSupNorm_mono {τ₀ a b τ₁ : ℝ} (hτa : τ₀ ≤ a) (hab : a ≤ b) (hbτ : b ≤ τ₁)
    {K : ℝ × ℝ → ℝ} (hK : ContinuousOn K (compactStrip τ₀ τ₁)) :
    stripSupNorm a b K ≤ stripSupNorm τ₀ τ₁ K :=
  (stripSupNorm_le_iff hab (hK.mono (compactStrip_subset hτa hbτ))).mpr
    fun _ hp ↦ abs_le_stripSupNorm hK (compactStrip_subset hτa hbτ hp)

/-- Banach space `(C⁰([τ₀, τ₁] × [0, 1]))³` with norm `‖u‖ + ‖v‖ + ‖w‖` as in `\eqref{norm}`. -/
abbrev LocalCharSpace (τ₀ τ₁ : ℝ) : Type := PiLp 1 (fun _ : Fin 3 ↦ C(compactStrip τ₀ τ₁, ℝ))

/-- Pack a triple `(u, v, w)` into `LocalCharSpace τ₀ τ₁`. -/
def mkCharTuple {τ₀ τ₁ : ℝ} (u v w : C(compactStrip τ₀ τ₁, ℝ)) : LocalCharSpace τ₀ τ₁ :=
  WithLp.toLp 1 ![u, v, w]

theorem mkCharTuple_def {τ₀ τ₁ : ℝ} (u v w : C(compactStrip τ₀ τ₁, ℝ)) :
    mkCharTuple u v w = WithLp.toLp 1 ![u, v, w] := by rfl

@[simp] theorem mkCharTuple_zero {τ₀ τ₁ : ℝ} (u v w : C(compactStrip τ₀ τ₁, ℝ)) :
    mkCharTuple u v w 0 = u := by rfl
@[simp] theorem mkCharTuple_one {τ₀ τ₁ : ℝ} (u v w : C(compactStrip τ₀ τ₁, ℝ)) :
    mkCharTuple u v w 1 = v := by rfl
@[simp] theorem mkCharTuple_two {τ₀ τ₁ : ℝ} (u v w : C(compactStrip τ₀ τ₁, ℝ)) :
    mkCharTuple u v w 2 = w := by rfl

@[simp] theorem norm_localCharSpace {τ₀ τ₁ : ℝ} (z : LocalCharSpace τ₀ τ₁) :
    ‖z‖ = ‖z 0‖ + ‖z 1‖ + ‖z 2‖ := by rw [PiLp.norm_eq_of_L1, Fin.sum_univ_three, add_assoc]

@[simp] theorem dist_localCharSpace {τ₀ τ₁ : ℝ} (z₁ z₂ : LocalCharSpace τ₀ τ₁) :
    dist z₁ z₂ = dist (z₁ 0) (z₂ 0) + dist (z₁ 1) (z₂ 1) + dist (z₁ 2) (z₂ 2) := by
  rw [PiLp.dist_eq_of_L1, Fin.sum_univ_three, add_assoc]

/-- Completeness of any closed ball centered at `0` in `LocalCharSpace τ₀ τ₁`. -/
theorem isComplete_closedBall_localCharSpace {τ₀ τ₁ R : ℝ} :
    IsComplete (Metric.closedBall (0 : LocalCharSpace τ₀ τ₁) R) :=
  Metric.isClosed_closedBall.isComplete

/-! ### 3. Continuous Clamped Extensions and Kernel/Integral Bounds -/

/-- Clamping projection `ℝ → [a, b]` (equal to the identity on `[a, b]` when `a ≤ b`). -/
def clampIcc (a b x : ℝ) : ℝ := max a (min b x)

theorem clampIcc_def (a b x : ℝ) : clampIcc a b x = max a (min b x) := by rfl

/-- `clampIcc a b x` lies in `Set.Icc a b` whenever `a ≤ b`. -/
theorem clampIcc_mem {a b : ℝ} (hab : a ≤ b) (x : ℝ) : clampIcc a b x ∈ Set.Icc a b :=
  ⟨le_max_left a _, max_le hab (min_le_left b x)⟩

/-- `clampIcc 0 1 x` lies in `rodInterval`. -/
theorem clampIcc_mem_rodInterval (x : ℝ) : clampIcc 0 1 x ∈ rodInterval := by
  rw [rodInterval_def]; exact clampIcc_mem zero_le_one x

@[simp] theorem clampIcc_eq_self {a b x : ℝ} (hx : x ∈ Set.Icc a b) : clampIcc a b x = x := by
  rw [clampIcc_def, min_eq_right hx.2, max_eq_right hx.1]

/-- Specialization of `clampIcc_eq_self` to `rodInterval = [0, 1]`. -/
theorem clampIcc_eq_self_rod {x : ℝ} (hx : x ∈ rodInterval) : clampIcc 0 1 x = x :=
  clampIcc_eq_self (mem_rodInterval_iff.mp hx)

/-- Continuity of the clamping map `clampIcc a b`. -/
theorem continuous_clampIcc (a b : ℝ) : Continuous (clampIcc a b) :=
  continuous_const.max (continuous_const.min continuous_id)

/-- Continuous retraction `ℝ × ℝ → compactStrip τ₀ τ₁` for `τ₀ ≤ τ₁`. -/
def stripClamp (τ₀ τ₁ : ℝ) (hτ : τ₀ ≤ τ₁) (p : ℝ × ℝ) : compactStrip τ₀ τ₁ :=
  ⟨(clampIcc τ₀ τ₁ p.1, clampIcc 0 1 p.2),
    mem_compactStrip_iff.mpr ⟨clampIcc_mem hτ p.1, clampIcc_mem_rodInterval p.2⟩⟩

/-- Coordinate formula for `(stripClamp τ₀ τ₁ hτ p).1`. -/
theorem stripClamp_coe {τ₀ τ₁ : ℝ} (hτ : τ₀ ≤ τ₁) (p : ℝ × ℝ) :
    (stripClamp τ₀ τ₁ hτ p).1 = (clampIcc τ₀ τ₁ p.1, clampIcc 0 1 p.2) := by rfl

@[simp] theorem stripClamp_coe_eq_self {τ₀ τ₁ : ℝ} (hτ : τ₀ ≤ τ₁) {p : ℝ × ℝ}
    (hp : p ∈ compactStrip τ₀ τ₁) : (stripClamp τ₀ τ₁ hτ p).1 = p := by
  rw [mem_compactStrip_iff, mem_rodInterval_iff] at hp
  ext <;> simp [stripClamp_coe, clampIcc_eq_self hp.1, clampIcc_eq_self hp.2]

/-- Continuity of `stripClamp τ₀ τ₁ hτ`. -/
theorem continuous_stripClamp (τ₀ τ₁ : ℝ) (hτ : τ₀ ≤ τ₁) : Continuous (stripClamp τ₀ τ₁ hτ) :=
  (((continuous_clampIcc τ₀ τ₁).comp continuous_fst).prodMk
    ((continuous_clampIcc 0 1).comp continuous_snd)).subtype_mk _

/-- Global continuous extension of `u : C(compactStrip τ₀ τ₁, ℝ)` to `ℝ × ℝ`. -/
def stripExt {τ₀ τ₁ : ℝ} (hτ : τ₀ ≤ τ₁) (u : C(compactStrip τ₀ τ₁, ℝ)) (p : ℝ × ℝ) : ℝ :=
  u (stripClamp τ₀ τ₁ hτ p)

theorem stripExt_def {τ₀ τ₁ : ℝ} (hτ : τ₀ ≤ τ₁) (u : C(compactStrip τ₀ τ₁, ℝ)) (p : ℝ × ℝ) :
    stripExt hτ u p = u (stripClamp τ₀ τ₁ hτ p) := by rfl

@[simp] theorem stripExt_eq_apply {τ₀ τ₁ : ℝ} (hτ : τ₀ ≤ τ₁) (u : C(compactStrip τ₀ τ₁, ℝ))
    {p : ℝ × ℝ} (hp : p ∈ compactStrip τ₀ τ₁) : stripExt hτ u p = u ⟨p, hp⟩ := by
  rw [stripExt_def]; congr 1; exact Subtype.ext (stripClamp_coe_eq_self hτ hp)

/-- Continuity of the global extension `stripExt hτ u`. -/
theorem continuous_stripExt {τ₀ τ₁ : ℝ} (hτ : τ₀ ≤ τ₁) (u : C(compactStrip τ₀ τ₁, ℝ)) :
    Continuous (stripExt hτ u) := u.continuous.comp (continuous_stripClamp τ₀ τ₁ hτ)

/-- Uniform bound `|stripExt hτ u p| ≤ ‖u‖`. -/
theorem abs_stripExt_le {τ₀ τ₁ : ℝ} (hτ : τ₀ ≤ τ₁) (u : C(compactStrip τ₀ τ₁, ℝ)) (p : ℝ × ℝ) :
    |stripExt hτ u p| ≤ ‖u‖ := u.norm_coe_le_norm (stripClamp τ₀ τ₁ hτ p)

/-- Difference bound `|stripExt hτ u₁ p - stripExt hτ u₂ p| ≤ dist u₁ u₂`. -/
theorem abs_stripExt_sub_le {τ₀ τ₁ : ℝ} (hτ : τ₀ ≤ τ₁) (u₁ u₂ : C(compactStrip τ₀ τ₁, ℝ))
    (p : ℝ × ℝ) : |stripExt hτ u₁ p - stripExt hτ u₂ p| ≤ dist u₁ u₂ :=
  u₁.dist_apply_le_dist (stripClamp τ₀ τ₁ hτ p)

/-- Clamped nonlinear source kernel `K(stripClamp p) * exp(-2 * stripExt u p)` on `ℝ × ℝ`. -/
def kernExt (K : ℝ × ℝ → ℝ) {τ₀ τ₁ : ℝ} (hτ : τ₀ ≤ τ₁)
    (u : C(compactStrip τ₀ τ₁, ℝ)) (q : ℝ × ℝ) : ℝ :=
  K (stripClamp τ₀ τ₁ hτ q).1 * Real.exp (-2 * stripExt hτ u q)

/-- Definitional expansion of `kernExt`. -/
theorem kernExt_def (K : ℝ × ℝ → ℝ) {τ₀ τ₁ : ℝ} (hτ : τ₀ ≤ τ₁)
    (u : C(compactStrip τ₀ τ₁, ℝ)) (q : ℝ × ℝ) :
    kernExt K hτ u q = K (stripClamp τ₀ τ₁ hτ q).1 * Real.exp (-2 * stripExt hτ u q) := by rfl

/-- Continuity of `kernExt K hτ u` on `ℝ × ℝ`. -/
theorem continuous_kernExt {K : ℝ × ℝ → ℝ} {τ₀ τ₁ : ℝ} (hτ : τ₀ ≤ τ₁)
    (hK : ContinuousOn K (compactStrip τ₀ τ₁)) (u : C(compactStrip τ₀ τ₁, ℝ)) :
    Continuous (kernExt K hτ u) :=
  (hK.domRestrict.comp (continuous_stripClamp τ₀ τ₁ hτ)).mul
    (Real.continuous_exp.comp (continuous_const.mul (continuous_stripExt hτ u)))

/-- Uniform bound on `kernExt K hτ u` when `‖u‖ ≤ R`. -/
theorem abs_kernExt_le {K : ℝ × ℝ → ℝ} {τ₀ τ₁ R : ℝ} (hτ : τ₀ ≤ τ₁)
    (hK : ContinuousOn K (compactStrip τ₀ τ₁)) {u : C(compactStrip τ₀ τ₁, ℝ)}
    (hu : ‖u‖ ≤ R) (q : ℝ × ℝ) :
    |kernExt K hτ u q| ≤ stripSupNorm τ₀ τ₁ K * Real.exp (2 * R) := by
  rw [kernExt_def, abs_mul, abs_of_pos (Real.exp_pos _)]
  have := abs_le.mp ((abs_stripExt_le hτ u q).trans hu)
  exact mul_le_mul (abs_le_stripSupNorm hK (stripClamp τ₀ τ₁ hτ q).2)
    (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (stripSupNorm_nonneg τ₀ τ₁ K)

/-- Local Lipschitz bound on `kernExt K hτ` on the ball of radius `R`. -/
theorem abs_kernExt_sub_le {K : ℝ × ℝ → ℝ} {τ₀ τ₁ R : ℝ} (hτ : τ₀ ≤ τ₁)
    (hK : ContinuousOn K (compactStrip τ₀ τ₁)) {u₁ u₂ : C(compactStrip τ₀ τ₁, ℝ)}
    (hu₁ : ‖u₁‖ ≤ R) (hu₂ : ‖u₂‖ ≤ R) (q : ℝ × ℝ) :
    |kernExt K hτ u₁ q - kernExt K hτ u₂ q| ≤
      2 * stripSupNorm τ₀ τ₁ K * Real.exp (2 * R) * dist u₁ u₂ := by
  rw [kernExt_def, kernExt_def, ← mul_sub, abs_mul]
  have hexp := (abs_exp_neg_two_sub_le ((abs_stripExt_le hτ u₁ q).trans hu₁)
    ((abs_stripExt_le hτ u₂ q).trans hu₂)).trans (mul_le_mul_of_nonneg_left
      (abs_stripExt_sub_le hτ u₁ u₂ q) (mul_nonneg zero_le_two (Real.exp_pos _).le))
  exact (mul_le_mul (abs_le_stripSupNorm hK (stripClamp τ₀ τ₁ hτ q).2) hexp (abs_nonneg _)
    (stripSupNorm_nonneg τ₀ τ₁ K)).trans_eq (by ring)

/-- Continuity of parametric interval integrals with both endpoints varying continuously. -/
theorem continuous_parametric_intervalIntegral_two {X : Type*} [TopologicalSpace X]
    {F : X → ℝ → ℝ} (hF : Continuous F.uncurry) {a b : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) : Continuous fun x ↦ ∫ s in a x..b x, F x s := by
  have hsub : (fun x ↦ ∫ s in a x..b x, F x s) =
      fun x ↦ (∫ s in (0 : ℝ)..b x, F x s) - (∫ s in (0 : ℝ)..a x, F x s) := by
    ext x
    exact (intervalIntegral.integral_interval_sub_left
      ((hF.uncurry_left x).intervalIntegrable _ _)
      ((hF.uncurry_left x).intervalIntegrable _ _)).symm
  rw [hsub]
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hF hb).sub
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hF ha)

/-- Interval integral estimate `|∫ s in a..b, φ s| ≤ C * (τ₁ - τ₀)` when `[a, b] ⊆ [τ₀, τ₁]`. -/
theorem abs_integral_le_const_mul {φ : ℝ → ℝ} {a b τ₀ τ₁ C : ℝ}
    (_ha : τ₀ ≤ a) (hab : a ≤ b) (_hb : b ≤ τ₁) (hC : 0 ≤ C)
    (hφ : ∀ s ∈ Set.Icc a b, |φ s| ≤ C) : |∫ s in a..b, φ s| ≤ C * (τ₁ - τ₀) := by
  have h1 : ‖∫ s in a..b, φ s‖ ≤ C * |b - a| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
      rw [Real.norm_eq_abs]; rw [Set.uIoc_of_le hab] at hs; exact hφ s ⟨hs.1.le, hs.2⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) hC)

/-- Difference estimate for characteristic integrals of `kernExt` along a continuous path `γ`. -/
theorem abs_kernIntegral_sub_le {K : ℝ × ℝ → ℝ} {τ₀ τ₁ R : ℝ} (hτ : τ₀ ≤ τ₁)
    (hK : ContinuousOn K (compactStrip τ₀ τ₁)) {u₁ u₂ : C(compactStrip τ₀ τ₁, ℝ)}
    (hu₁ : ‖u₁‖ ≤ R) (hu₂ : ‖u₂‖ ≤ R) {γ : ℝ → ℝ × ℝ} (hγ : Continuous γ)
    {a b : ℝ} (ha : τ₀ ≤ a) (hab : a ≤ b) (hb : b ≤ τ₁) :
    |(∫ s in a..b, kernExt K hτ u₁ (γ s)) - (∫ s in a..b, kernExt K hτ u₂ (γ s))| ≤
      2 * stripSupNorm τ₀ τ₁ K * Real.exp (2 * R) * (τ₁ - τ₀) * dist u₁ u₂ := by
  have hint1 : IntervalIntegrable (fun s ↦ kernExt K hτ u₁ (γ s)) volume a b :=
    ((continuous_kernExt hτ hK u₁).comp hγ).intervalIntegrable a b
  have hint2 : IntervalIntegrable (fun s ↦ kernExt K hτ u₂ (γ s)) volume a b :=
    ((continuous_kernExt hτ hK u₂).comp hγ).intervalIntegrable a b
  rw [← intervalIntegral.integral_sub hint1 hint2]
  have hC : 0 ≤ 2 * stripSupNorm τ₀ τ₁ K * Real.exp (2 * R) * dist u₁ u₂ := by
    have := stripSupNorm_nonneg τ₀ τ₁ K; positivity
  exact (abs_integral_le_const_mul ha hab hb hC
    fun s _ ↦ abs_kernExt_sub_le hτ hK hu₁ hu₂ (γ s)).trans_eq (by ring)

/-- Uniform bound on `(1/2) * ∫ s in a..b, (v + w)(s, y)` when `‖v‖ + ‖w‖ ≤ R`. -/
theorem abs_half_integral_le {τ₀ τ₁ R a b : ℝ} (ha : τ₀ ≤ a) (hab : a ≤ b) (hb : b ≤ τ₁)
    (hR : 0 ≤ R) (hτ : τ₀ ≤ τ₁) {v w : C(compactStrip τ₀ τ₁, ℝ)} (hvw : ‖v‖ + ‖w‖ ≤ R)
    (y : ℝ) :
    |(1 / 2 : ℝ) * ∫ s in a..b, (stripExt hτ v (s, y) + stripExt hτ w (s, y))| ≤
      R * (τ₁ - τ₀) := by
  have hint := abs_integral_le_const_mul ha hab hb hR fun s _ ↦
    (abs_add_le _ _).trans
      ((add_le_add (abs_stripExt_le hτ v (s, y)) (abs_stripExt_le hτ w (s, y))).trans hvw)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  exact (mul_le_mul_of_nonneg_left hint (by norm_num)).trans (by nlinarith [sub_nonneg.mpr hτ])

/-- Lipschitz difference bound on `(1/2) * ∫ s in a..b, (v + w)(s, y)`. -/
theorem abs_half_integral_sub_le {τ₀ τ₁ a b : ℝ} (ha : τ₀ ≤ a) (hab : a ≤ b)
    (hb : b ≤ τ₁) (hτ : τ₀ ≤ τ₁) (v₁ v₂ w₁ w₂ : C(compactStrip τ₀ τ₁, ℝ)) (y : ℝ) :
    |(1 / 2 : ℝ) * (∫ s in a..b, (stripExt hτ v₁ (s, y) + stripExt hτ w₁ (s, y))) -
        (1 / 2 : ℝ) * (∫ s in a..b, (stripExt hτ v₂ (s, y) + stripExt hτ w₂ (s, y)))| ≤
      (τ₁ - τ₀) * (dist v₁ v₂ + dist w₁ w₂) := by
  have hline : Continuous (fun s : ℝ ↦ (s, y)) := continuous_id.prodMk continuous_const
  have hint1 : IntervalIntegrable
      (fun s ↦ stripExt hτ v₁ (s, y) + stripExt hτ w₁ (s, y)) volume a b :=
    (((continuous_stripExt hτ v₁).comp hline).add
      ((continuous_stripExt hτ w₁).comp hline)).intervalIntegrable a b
  have hint2 : IntervalIntegrable
      (fun s ↦ stripExt hτ v₂ (s, y) + stripExt hτ w₂ (s, y)) volume a b :=
    (((continuous_stripExt hτ v₂).comp hline).add
      ((continuous_stripExt hτ w₂).comp hline)).intervalIntegrable a b
  rw [← mul_sub, ← intervalIntegral.integral_sub hint1 hint2,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hint : |∫ s in a..b, ((stripExt hτ v₁ (s, y) - stripExt hτ v₂ (s, y)) +
      (stripExt hτ w₁ (s, y) - stripExt hτ w₂ (s, y)))| ≤
      (dist v₁ v₂ + dist w₁ w₂) * (τ₁ - τ₀) :=
    abs_integral_le_const_mul ha hab hb (add_nonneg dist_nonneg dist_nonneg) fun s _ ↦
      (abs_add_le _ _).trans
        (add_le_add (abs_stripExt_sub_le hτ v₁ v₂ (s, y)) (abs_stripExt_sub_le hτ w₁ w₂ (s, y)))
  have heq : ∫ s in a..b, (stripExt hτ v₁ (s, y) + stripExt hτ w₁ (s, y) -
        (stripExt hτ v₂ (s, y) + stripExt hτ w₂ (s, y))) =
      ∫ s in a..b, ((stripExt hτ v₁ (s, y) - stripExt hτ v₂ (s, y)) +
        (stripExt hτ w₁ (s, y) - stripExt hτ w₂ (s, y))) :=
    intervalIntegral.integral_congr fun s _ ↦ by ring
  rw [heq]
  exact (mul_le_mul_of_nonneg_left hint (by norm_num)).trans
    (by nlinarith [sub_nonneg.mpr hτ, dist_nonneg (x := v₁) (y := v₂),
      dist_nonneg (x := w₁) (y := w₂)])

end Papers.arxiv_2507_21227
