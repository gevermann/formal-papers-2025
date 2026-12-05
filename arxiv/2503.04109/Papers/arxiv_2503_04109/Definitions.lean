module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenzi Odani, "Repeated Eigenvalues Imply
   Nodes? A Problem of Planar Differential Equations", arXiv:2503.04109,
   https://arxiv.org/abs/2503.04109v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CompactExit
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Topology.MetricSpace.HolderNorm

import PaperLib.Analysis.ODE.PlanarStability
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Analysis.Complex.ContinuousLog.Basic
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.Topology.MetricSpace.Holder

/-!
# Planar ODE Classification, Continuous Angle Lifts, and Eigenvalue Predicates

Core definitions and angular calculus for the formalization of Kenzi Odani's preprint
*"Repeated Eigenvalues Imply Nodes? A Problem of Planar Differential Equations"*
(`arXiv:2503.04109v1`). All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_04109.E2`, `e2EquivComplex`, `e2EquivProd`, `unitDir`, `rot90CLM`:
  canonical Euclidean plane $\mathbb{R}^2$, its linear isometry onto $\mathbb{C}$, product
  equivalence, unit direction map, and quarter-turn rotation.
* `IsEquilibrium`, `IsAttractingEquilibrium`, `IsRepellingEquilibrium`, `IsAngleLiftOn`,
  `IsNode`, `IsAttractingNode`, `IsRepellingNode`, `IsFocus`, `IsAttractingFocus`,
  `IsRepellingFocus`, `IsSaddle`: equilibrium shape definitions from Section 1.
* `jacobianMatrix`, `HasEigenvalues`, `HasRealSameSignEigs`, `HasRealOppositeSignEigs`,
  `HasNonRealNonzeroReEigs`, `IsC1AlphaAt`: Jacobian eigenvalue predicates and $C^{1,\alpha}$
  regularity.
* Angle-lift existence, uniqueness modulo $2\pi\mathbb{Z}$, ODE derivative formula, linear-equiv
  and small-perturbation invariance.

## Source correspondence

- `main.tex` (`arXiv:2503.04109v1`, Section 1, lines 40–266).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix Metric Set Topology WithLp
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2503_04109

/-! ### 1. Euclidean Plane `E2`, Complex Identification, and Unit Directions -/

/-- Canonical planar Euclidean space $\mathbb{R}^2$ with the $\ell^2$ inner-product norm. -/
abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Linear isometry equivalence between `E2` and `ℂ` sending `v` to `v 0 + I * v 1`. -/
noncomputable def e2EquivComplex : E2 ≃ₗᵢ[ℝ] ℂ where
  toFun v := ⟨v 0, v 1⟩
  invFun z := WithLp.toLp 2 ![z.re, z.im]
  map_add' u v := by apply Complex.ext <;> simp
  map_smul' c v := by apply Complex.ext <;> simp
  left_inv v := by
    ext i; fin_cases i <;> rfl
  right_inv z := by apply Complex.ext <;> rfl
  norm_map' v := by
    rw [EuclideanSpace.norm_eq, Complex.norm_eq_sqrt_sq_add_sq]
    simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

@[simp]
theorem e2EquivComplex_apply_re (v : E2) : (e2EquivComplex v).re = v 0 := rfl

@[simp]
theorem e2EquivComplex_apply_im (v : E2) : (e2EquivComplex v).im = v 1 := rfl

@[simp]
theorem e2EquivComplex_symm_apply (z : ℂ) :
    e2EquivComplex.symm z = WithLp.toLp 2 ![z.re, z.im] := rfl

@[simp]
theorem e2EquivComplex_symm_apply_zero (z : ℂ) : e2EquivComplex.symm z 0 = z.re := rfl

@[simp]
theorem e2EquivComplex_symm_apply_one (z : ℂ) : e2EquivComplex.symm z 1 = z.im := rfl

/-- Continuous linear equivalence between `E2` and `ℝ × ℝ`. -/
noncomputable def e2EquivProd : E2 ≃L[ℝ] (ℝ × ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v ↦ (v 0, v 1)
      invFun := fun p ↦ WithLp.toLp 2 ![p.1, p.2]
      map_add' := fun u v ↦ by ext <;> simp
      map_smul' := fun c v ↦ by ext <;> simp
      left_inv := fun v ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

@[simp]
theorem e2EquivProd_apply (v : E2) : e2EquivProd v = (v 0, v 1) := rfl

@[simp]
theorem e2EquivProd_symm_apply (p : ℝ × ℝ) :
    e2EquivProd.symm p = WithLp.toLp 2 ![p.1, p.2] := rfl

theorem e2EquivProd_symm_apply_zero (p : ℝ × ℝ) : e2EquivProd.symm p 0 = p.1 := rfl

theorem e2EquivProd_symm_apply_one (p : ℝ × ℝ) : e2EquivProd.symm p 1 = p.2 := rfl

/-- Quarter-turn counterclockwise rotation `(x, y) ↦ (-y, x)` as a continuous linear map on `E2`.
-/
noncomputable def rot90CLM : E2 →L[ℝ] E2 :=
  (e2EquivComplex.symm.toContinuousLinearEquiv : ℂ →L[ℝ] E2).comp
    ((Complex.I • ContinuousLinearMap.id ℝ ℂ).comp
      (e2EquivComplex.toContinuousLinearEquiv : E2 →L[ℝ] ℂ))

theorem rot90CLM_def :
    rot90CLM = (e2EquivComplex.symm.toContinuousLinearEquiv : ℂ →L[ℝ] E2).comp
      ((Complex.I • ContinuousLinearMap.id ℝ ℂ).comp
        (e2EquivComplex.toContinuousLinearEquiv : E2 →L[ℝ] ℂ)) := rfl

@[simp]
theorem rot90CLM_apply_zero (v : E2) : rot90CLM v 0 = -v 1 := by
  simp [rot90CLM]

@[simp]
theorem rot90CLM_apply_one (v : E2) : rot90CLM v 1 = v 0 := by
  simp [rot90CLM]

@[simp]
theorem norm_rot90CLM (v : E2) : ‖rot90CLM v‖ = ‖v‖ := by
  rw [← e2EquivComplex.norm_map, ← e2EquivComplex.norm_map]
  have hcomp : e2EquivComplex (rot90CLM v) = Complex.I * e2EquivComplex v := by
    apply Complex.ext <;> simp [rot90CLM]
  rw [hcomp, norm_mul, Complex.norm_I, one_mul]

theorem inner_self_rot90CLM (v : E2) : inner ℝ v (rot90CLM v) = 0 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
    rot90CLM_apply_zero, rot90CLM_apply_one]
  ring

/-- Unit direction vector `‖v‖⁻¹ • v` on `E2` (equal to `0` at `v = 0`). -/
noncomputable def unitDir (v : E2) : E2 := ‖v‖⁻¹ • v

theorem unitDir_def (v : E2) : unitDir v = ‖v‖⁻¹ • v := rfl

@[simp]
theorem norm_unitDir {v : E2} (hv : v ≠ 0) : ‖unitDir v‖ = 1 :=
  norm_smul_inv_norm hv

@[simp]
theorem unitDir_neg (v : E2) : unitDir (-v) = -unitDir v := by
  simp [unitDir, norm_neg, smul_neg]

@[simp]
theorem unitDir_smul_pos {c : ℝ} (hc : 0 < c) (v : E2) : unitDir (c • v) = unitDir v := by
  rw [unitDir_def, norm_smul, Real.norm_of_nonneg hc.le, _root_.mul_inv_rev,
    smul_smul, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one, unitDir_def]

theorem e2EquivComplex_unitDir (v : E2) :
    e2EquivComplex (unitDir v) = e2EquivComplex v / (‖v‖ : ℂ) := by
  rw [unitDir_def, map_smul, Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]

theorem e2EquivComplex_unitDir_eq_exp_iff {v : E2} (hv : v ≠ 0) (θ : ℝ) :
    e2EquivComplex (unitDir v) = Complex.exp ((θ : ℂ) * Complex.I) ↔
      e2EquivComplex v = (‖v‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
  have hn : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv)
  rw [e2EquivComplex_unitDir, div_eq_iff hn, mul_comm]

theorem tendsto_unitDir_of_tendsto_div {α : Type*} {l : Filter α} {g : α → E2} {r : α → ℝ}
    {u : E2} (hr : ∀ᶠ a in l, 0 < r a)
    (h : Filter.Tendsto (fun a ↦ (r a)⁻¹ • g a) l (𝓝 u)) (hu : u ≠ 0) :
    Filter.Tendsto (fun a ↦ unitDir (g a)) l (𝓝 (unitDir u)) := by
  have hcont : ContinuousAt (fun v : E2 ↦ ‖v‖⁻¹ • v) u :=
    (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hu)).smul continuousAt_id
  have hlim : Filter.Tendsto (fun a ↦ unitDir ((r a)⁻¹ • g a)) l (𝓝 (unitDir u)) :=
    hcont.tendsto.comp h
  refine hlim.congr' ?_
  filter_upwards [hr] with a ha
  exact unitDir_smul_pos (inv_pos.mpr ha) (g a)

/-! ### 2. Equilibrium Shapes, Angle Lifts, Eigenvalues, and `C^{1,α}` Regularity -/

/-- `p` is an **equilibrium** of `f : E2 → E2` if `f p = 0`. -/
def IsEquilibrium (f : E2 → E2) (p : E2) : Prop := f p = 0

theorem isEquilibrium_def (f : E2 → E2) (p : E2) : IsEquilibrium f p = (f p = 0) := rfl

@[simp, grind =]
theorem isEquilibrium_iff {f : E2 → E2} {p : E2} : IsEquilibrium f p ↔ f p = 0 := Iff.rfl

/-- `p ∈ U` is an **attracting equilibrium** of `dx/dt = f(x)` on `U` if `f p = 0`, `p` is
Lyapunov stable in `U`, and there is a ball `B(p, r) ⊆ U` such that every trajectory starting in
`B(p, r)` exists globally in `U`, converges to `p` as `t → +∞`, and (when starting away from `p`)
never hits `p` or zeros of `f`. -/
def IsAttractingEquilibrium (f : E2 → E2) (U : Set E2) (p : E2) : Prop :=
  p ∈ U ∧ f p = 0 ∧
    (∀ ε > 0, ∃ δ > 0, ∀ T ≥ 0, ∀ x : ℝ → E2,
      ODE.IsLocalForwardODESol f U (x 0) T x → ‖x 0 - p‖ < δ →
      ∀ t ∈ Set.Icc 0 T, ‖x t - p‖ < ε) ∧
    ∃ r > 0, Metric.ball p r ⊆ U ∧
      ∀ x₀ ∈ Metric.ball p r,
        (∃ x : ℝ → E2, ODE.IsGlobalForwardODESol f U x₀ x) ∧
        ∀ x : ℝ → E2, ODE.IsGlobalForwardODESol f U x₀ x →
          Filter.Tendsto x Filter.atTop (𝓝 p) ∧
          (x₀ ≠ p → ∀ t ≥ 0, x t ≠ p ∧ f (x t) ≠ 0)

theorem isAttractingEquilibrium_def (f : E2 → E2) (U : Set E2) (p : E2) :
    IsAttractingEquilibrium f U p =
      (p ∈ U ∧ f p = 0 ∧
        (∀ ε > 0, ∃ δ > 0, ∀ T ≥ 0, ∀ x : ℝ → E2,
          ODE.IsLocalForwardODESol f U (x 0) T x → ‖x 0 - p‖ < δ →
          ∀ t ∈ Set.Icc 0 T, ‖x t - p‖ < ε) ∧
        ∃ r > 0, Metric.ball p r ⊆ U ∧
          ∀ x₀ ∈ Metric.ball p r,
            (∃ x : ℝ → E2, ODE.IsGlobalForwardODESol f U x₀ x) ∧
            ∀ x : ℝ → E2, ODE.IsGlobalForwardODESol f U x₀ x →
              Filter.Tendsto x Filter.atTop (𝓝 p) ∧
              (x₀ ≠ p → ∀ t ≥ 0, x t ≠ p ∧ f (x t) ≠ 0)) := rfl

@[simp, grind =]
theorem isAttractingEquilibrium_iff {f : E2 → E2} {U : Set E2} {p : E2} :
    IsAttractingEquilibrium f U p ↔
      p ∈ U ∧ f p = 0 ∧
        (∀ ε > 0, ∃ δ > 0, ∀ T ≥ 0, ∀ x : ℝ → E2,
          ODE.IsLocalForwardODESol f U (x 0) T x → ‖x 0 - p‖ < δ →
          ∀ t ∈ Set.Icc 0 T, ‖x t - p‖ < ε) ∧
        ∃ r > 0, Metric.ball p r ⊆ U ∧
          ∀ x₀ ∈ Metric.ball p r,
            (∃ x : ℝ → E2, ODE.IsGlobalForwardODESol f U x₀ x) ∧
            ∀ x : ℝ → E2, ODE.IsGlobalForwardODESol f U x₀ x →
              Filter.Tendsto x Filter.atTop (𝓝 p) ∧
              (x₀ ≠ p → ∀ t ≥ 0, x t ≠ p ∧ f (x t) ≠ 0) := Iff.rfl

/-- `p ∈ U` is a **repelling equilibrium** of `dx/dt = f(x)` on `U` if it is an attracting
equilibrium for the time-reversed system `dx/dt = -f(x)`. -/
def IsRepellingEquilibrium (f : E2 → E2) (U : Set E2) (p : E2) : Prop :=
  IsAttractingEquilibrium (-f) U p

theorem isRepellingEquilibrium_def (f : E2 → E2) (U : Set E2) (p : E2) :
    IsRepellingEquilibrium f U p = IsAttractingEquilibrium (-f) U p := rfl

@[simp, grind =]
theorem isRepellingEquilibrium_iff {f : E2 → E2} {U : Set E2} {p : E2} :
    IsRepellingEquilibrium f U p ↔ IsAttractingEquilibrium (-f) U p := Iff.rfl

/-- A real-valued function `θ` is a **continuous angle lift** of `γ : ℝ → E2` on `s : Set ℝ` if
`θ` is continuous on `s`, `γ` is nowhere zero on `s`, and `e2EquivComplex (unitDir (γ t))` equals
`Complex.exp (θ t * I)` for all `t ∈ s`. -/
def IsAngleLiftOn (γ : ℝ → E2) (θ : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ContinuousOn θ s ∧
    ∀ t ∈ s, γ t ≠ 0 ∧ e2EquivComplex (unitDir (γ t)) = Complex.exp ((θ t : ℂ) * Complex.I)

theorem isAngleLiftOn_def (γ : ℝ → E2) (θ : ℝ → ℝ) (s : Set ℝ) :
    IsAngleLiftOn γ θ s =
      (ContinuousOn θ s ∧
        ∀ t ∈ s, γ t ≠ 0 ∧ e2EquivComplex (unitDir (γ t)) = Complex.exp ((θ t : ℂ) * Complex.I)) :=
  rfl

@[simp, grind =]
theorem isAngleLiftOn_iff {γ : ℝ → E2} {θ : ℝ → ℝ} {s : Set ℝ} :
    IsAngleLiftOn γ θ s ↔
      ContinuousOn θ s ∧
        ∀ t ∈ s, γ t ≠ 0 ∧ e2EquivComplex (unitDir (γ t)) = Complex.exp ((θ t : ℂ) * Complex.I) :=
  Iff.rfl

theorem IsAngleLiftOn.continuousOn {γ : ℝ → E2} {θ : ℝ → ℝ} {s : Set ℝ}
    (h : IsAngleLiftOn γ θ s) : ContinuousOn θ s := h.1

theorem IsAngleLiftOn.ne_zero {γ : ℝ → E2} {θ : ℝ → ℝ} {s : Set ℝ}
    (h : IsAngleLiftOn γ θ s) {t : ℝ} (ht : t ∈ s) : γ t ≠ 0 := (h.2 t ht).1

theorem IsAngleLiftOn.exp_eq {γ : ℝ → E2} {θ : ℝ → ℝ} {s : Set ℝ}
    (h : IsAngleLiftOn γ θ s) {t : ℝ} (ht : t ∈ s) :
    e2EquivComplex (unitDir (γ t)) = Complex.exp ((θ t : ℂ) * Complex.I) := (h.2 t ht).2

theorem IsAngleLiftOn.mono {γ : ℝ → E2} {θ : ℝ → ℝ} {s s' : Set ℝ}
    (h : IsAngleLiftOn γ θ s) (hs : s' ⊆ s) : IsAngleLiftOn γ θ s' :=
  ⟨h.1.mono hs, fun t ht ↦ h.2 t (hs ht)⟩

theorem IsAngleLiftOn.neg {γ : ℝ → E2} {θ : ℝ → ℝ} {s : Set ℝ}
    (h : IsAngleLiftOn γ θ s) : IsAngleLiftOn (-γ) (fun t ↦ θ t + Real.pi) s := by
  refine ⟨h.1.add continuousOn_const, fun t ht ↦ ⟨neg_ne_zero.mpr (h.ne_zero ht), ?_⟩⟩
  simp only [Pi.neg_apply, unitDir_neg, map_neg, h.exp_eq ht, Complex.ofReal_add, add_mul,
    Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]

/-- `p` is an **attracting node** of `f` on `U` if it is an attracting equilibrium and along every
nearby non-equilibrium forward trajectory `x(t)`, the vector field direction
`unitDir (f (x t))` converges to a unit vector as `t → +∞`. -/
def IsAttractingNode (f : E2 → E2) (U : Set E2) (p : E2) : Prop :=
  IsAttractingEquilibrium f U p ∧
    ∃ r > 0, Metric.ball p r ⊆ U ∧
      ∀ x₀ ∈ Metric.ball p r, x₀ ≠ p → ∀ x : ℝ → E2,
        ODE.IsGlobalForwardODESol f U x₀ x →
          ∃ u : E2, ‖u‖ = 1 ∧
            Filter.Tendsto (fun t ↦ unitDir (f (x t))) Filter.atTop (𝓝 u)

theorem isAttractingNode_def (f : E2 → E2) (U : Set E2) (p : E2) :
    IsAttractingNode f U p =
      (IsAttractingEquilibrium f U p ∧
        ∃ r > 0, Metric.ball p r ⊆ U ∧
          ∀ x₀ ∈ Metric.ball p r, x₀ ≠ p → ∀ x : ℝ → E2,
            ODE.IsGlobalForwardODESol f U x₀ x →
              ∃ u : E2, ‖u‖ = 1 ∧
                Filter.Tendsto (fun t ↦ unitDir (f (x t))) Filter.atTop (𝓝 u)) := rfl

@[simp, grind =]
theorem isAttractingNode_iff {f : E2 → E2} {U : Set E2} {p : E2} :
    IsAttractingNode f U p ↔
      IsAttractingEquilibrium f U p ∧
        ∃ r > 0, Metric.ball p r ⊆ U ∧
          ∀ x₀ ∈ Metric.ball p r, x₀ ≠ p → ∀ x : ℝ → E2,
            ODE.IsGlobalForwardODESol f U x₀ x →
              ∃ u : E2, ‖u‖ = 1 ∧
                Filter.Tendsto (fun t ↦ unitDir (f (x t))) Filter.atTop (𝓝 u) := Iff.rfl

/-- `p` is a **repelling node** of `f` on `U` if it is an attracting node of `-f` on `U`. -/
def IsRepellingNode (f : E2 → E2) (U : Set E2) (p : E2) : Prop :=
  IsAttractingNode (-f) U p

theorem isRepellingNode_def (f : E2 → E2) (U : Set E2) (p : E2) :
    IsRepellingNode f U p = IsAttractingNode (-f) U p := rfl

@[simp, grind =]
theorem isRepellingNode_iff {f : E2 → E2} {U : Set E2} {p : E2} :
    IsRepellingNode f U p ↔ IsAttractingNode (-f) U p := Iff.rfl

/-- `p` is a **node** of `f` on `U` if it is either an attracting node or a repelling node. -/
def IsNode (f : E2 → E2) (U : Set E2) (p : E2) : Prop :=
  IsAttractingNode f U p ∨ IsRepellingNode f U p

theorem isNode_def (f : E2 → E2) (U : Set E2) (p : E2) :
    IsNode f U p = (IsAttractingNode f U p ∨ IsRepellingNode f U p) := rfl

@[simp, grind =]
theorem isNode_iff {f : E2 → E2} {U : Set E2} {p : E2} :
    IsNode f U p ↔ IsAttractingNode f U p ∨ IsRepellingNode f U p := Iff.rfl

theorem isNode_neg_iff {f : E2 → E2} {U : Set E2} {p : E2} :
    IsNode (-f) U p ↔ IsNode f U p := by
  simp only [isNode_iff, isRepellingNode_iff, neg_neg, or_comm]

/-- `p` is an **attracting focus** of `f` on `U` if it is an attracting equilibrium and along every
nearby non-equilibrium forward trajectory `x(t)`, the direction `f (x t)` admits a continuous angle
lift `θ` on `[0, ∞)` with `|θ t| → ∞` as `t → +∞`. -/
def IsAttractingFocus (f : E2 → E2) (U : Set E2) (p : E2) : Prop :=
  IsAttractingEquilibrium f U p ∧
    ∃ r > 0, Metric.ball p r ⊆ U ∧
      ∀ x₀ ∈ Metric.ball p r, x₀ ≠ p → ∀ x : ℝ → E2,
        ODE.IsGlobalForwardODESol f U x₀ x →
          ∃ θ : ℝ → ℝ, IsAngleLiftOn (fun t ↦ f (x t)) θ (Set.Ici 0) ∧
            Filter.Tendsto (fun t ↦ |θ t|) Filter.atTop Filter.atTop

theorem isAttractingFocus_def (f : E2 → E2) (U : Set E2) (p : E2) :
    IsAttractingFocus f U p =
      (IsAttractingEquilibrium f U p ∧
        ∃ r > 0, Metric.ball p r ⊆ U ∧
          ∀ x₀ ∈ Metric.ball p r, x₀ ≠ p → ∀ x : ℝ → E2,
            ODE.IsGlobalForwardODESol f U x₀ x →
              ∃ θ : ℝ → ℝ, IsAngleLiftOn (fun t ↦ f (x t)) θ (Set.Ici 0) ∧
                Filter.Tendsto (fun t ↦ |θ t|) Filter.atTop Filter.atTop) := rfl

@[simp, grind =]
theorem isAttractingFocus_iff {f : E2 → E2} {U : Set E2} {p : E2} :
    IsAttractingFocus f U p ↔
      IsAttractingEquilibrium f U p ∧
        ∃ r > 0, Metric.ball p r ⊆ U ∧
          ∀ x₀ ∈ Metric.ball p r, x₀ ≠ p → ∀ x : ℝ → E2,
            ODE.IsGlobalForwardODESol f U x₀ x →
              ∃ θ : ℝ → ℝ, IsAngleLiftOn (fun t ↦ f (x t)) θ (Set.Ici 0) ∧
                Filter.Tendsto (fun t ↦ |θ t|) Filter.atTop Filter.atTop := Iff.rfl

/-- `p` is a **repelling focus** of `f` on `U` if it is an attracting focus of `-f` on `U`. -/
def IsRepellingFocus (f : E2 → E2) (U : Set E2) (p : E2) : Prop :=
  IsAttractingFocus (-f) U p

theorem isRepellingFocus_def (f : E2 → E2) (U : Set E2) (p : E2) :
    IsRepellingFocus f U p = IsAttractingFocus (-f) U p := rfl

@[simp, grind =]
theorem isRepellingFocus_iff {f : E2 → E2} {U : Set E2} {p : E2} :
    IsRepellingFocus f U p ↔ IsAttractingFocus (-f) U p := Iff.rfl

/-- `p` is a **focus** of `f` on `U` if it is either an attracting focus or a repelling focus. -/
def IsFocus (f : E2 → E2) (U : Set E2) (p : E2) : Prop :=
  IsAttractingFocus f U p ∨ IsRepellingFocus f U p

theorem isFocus_def (f : E2 → E2) (U : Set E2) (p : E2) :
    IsFocus f U p = (IsAttractingFocus f U p ∨ IsRepellingFocus f U p) := rfl

@[simp, grind =]
theorem isFocus_iff {f : E2 → E2} {U : Set E2} {p : E2} :
    IsFocus f U p ↔ IsAttractingFocus f U p ∨ IsRepellingFocus f U p := Iff.rfl

theorem isFocus_neg_iff {f : E2 → E2} {U : Set E2} {p : E2} :
    IsFocus (-f) U p ↔ IsFocus f U p := by
  simp only [isFocus_iff, isRepellingFocus_iff, neg_neg, or_comm]

/-- `p ∈ U` is a **saddle** of `f` on `U` if `f p = 0` and there exist two incoming trajectories
`xIn₀, xIn₁` (global forward solutions of `f` in `U \ {p}` tending to `p`) and two outgoing
trajectories `xOut₀, xOut₁` (global forward solutions of `-f` in `U \ {p}` tending to `p`) whose
asymptotic directions appear in strictly alternating cyclic angular order
`α₀ < β₀ < α₁ < β₁ < α₀ + 2π`. -/
def IsSaddle (f : E2 → E2) (U : Set E2) (p : E2) : Prop :=
  p ∈ U ∧ f p = 0 ∧
    ∃ (xIn₀ xIn₁ xOut₀ xOut₁ : ℝ → E2) (α₀ β₀ α₁ β₁ : ℝ),
      α₀ < β₀ ∧ β₀ < α₁ ∧ α₁ < β₁ ∧ β₁ < α₀ + 2 * Real.pi ∧
      ODE.IsGlobalForwardODESol f U (xIn₀ 0) xIn₀ ∧
      ODE.IsGlobalForwardODESol f U (xIn₁ 0) xIn₁ ∧
      ODE.IsGlobalForwardODESol (-f) U (xOut₀ 0) xOut₀ ∧
      ODE.IsGlobalForwardODESol (-f) U (xOut₁ 0) xOut₁ ∧
      (∀ t ≥ 0, xIn₀ t ≠ p ∧ f (xIn₀ t) ≠ 0) ∧
      (∀ t ≥ 0, xIn₁ t ≠ p ∧ f (xIn₁ t) ≠ 0) ∧
      (∀ t ≥ 0, xOut₀ t ≠ p ∧ f (xOut₀ t) ≠ 0) ∧
      (∀ t ≥ 0, xOut₁ t ≠ p ∧ f (xOut₁ t) ≠ 0) ∧
      Filter.Tendsto xIn₀ Filter.atTop (𝓝 p) ∧
      Filter.Tendsto xIn₁ Filter.atTop (𝓝 p) ∧
      Filter.Tendsto xOut₀ Filter.atTop (𝓝 p) ∧
      Filter.Tendsto xOut₁ Filter.atTop (𝓝 p) ∧
      Filter.Tendsto (fun t ↦ e2EquivComplex (unitDir (xIn₀ t - p)))
        Filter.atTop (𝓝 (Complex.exp ((α₀ : ℂ) * Complex.I))) ∧
      Filter.Tendsto (fun t ↦ e2EquivComplex (unitDir (xOut₀ t - p)))
        Filter.atTop (𝓝 (Complex.exp ((β₀ : ℂ) * Complex.I))) ∧
      Filter.Tendsto (fun t ↦ e2EquivComplex (unitDir (xIn₁ t - p)))
        Filter.atTop (𝓝 (Complex.exp ((α₁ : ℂ) * Complex.I))) ∧
      Filter.Tendsto (fun t ↦ e2EquivComplex (unitDir (xOut₁ t - p)))
        Filter.atTop (𝓝 (Complex.exp ((β₁ : ℂ) * Complex.I)))

theorem isSaddle_def (f : E2 → E2) (U : Set E2) (p : E2) :
    IsSaddle f U p =
      (p ∈ U ∧ f p = 0 ∧
        ∃ (xIn₀ xIn₁ xOut₀ xOut₁ : ℝ → E2) (α₀ β₀ α₁ β₁ : ℝ),
          α₀ < β₀ ∧ β₀ < α₁ ∧ α₁ < β₁ ∧ β₁ < α₀ + 2 * Real.pi ∧
          ODE.IsGlobalForwardODESol f U (xIn₀ 0) xIn₀ ∧
          ODE.IsGlobalForwardODESol f U (xIn₁ 0) xIn₁ ∧
          ODE.IsGlobalForwardODESol (-f) U (xOut₀ 0) xOut₀ ∧
          ODE.IsGlobalForwardODESol (-f) U (xOut₁ 0) xOut₁ ∧
          (∀ t ≥ 0, xIn₀ t ≠ p ∧ f (xIn₀ t) ≠ 0) ∧
          (∀ t ≥ 0, xIn₁ t ≠ p ∧ f (xIn₁ t) ≠ 0) ∧
          (∀ t ≥ 0, xOut₀ t ≠ p ∧ f (xOut₀ t) ≠ 0) ∧
          (∀ t ≥ 0, xOut₁ t ≠ p ∧ f (xOut₁ t) ≠ 0) ∧
          Filter.Tendsto xIn₀ Filter.atTop (𝓝 p) ∧
          Filter.Tendsto xIn₁ Filter.atTop (𝓝 p) ∧
          Filter.Tendsto xOut₀ Filter.atTop (𝓝 p) ∧
          Filter.Tendsto xOut₁ Filter.atTop (𝓝 p) ∧
          Filter.Tendsto (fun t ↦ e2EquivComplex (unitDir (xIn₀ t - p)))
            Filter.atTop (𝓝 (Complex.exp ((α₀ : ℂ) * Complex.I))) ∧
          Filter.Tendsto (fun t ↦ e2EquivComplex (unitDir (xOut₀ t - p)))
            Filter.atTop (𝓝 (Complex.exp ((β₀ : ℂ) * Complex.I))) ∧
          Filter.Tendsto (fun t ↦ e2EquivComplex (unitDir (xIn₁ t - p)))
            Filter.atTop (𝓝 (Complex.exp ((α₁ : ℂ) * Complex.I))) ∧
          Filter.Tendsto (fun t ↦ e2EquivComplex (unitDir (xOut₁ t - p)))
            Filter.atTop (𝓝 (Complex.exp ((β₁ : ℂ) * Complex.I)))) := rfl

@[simp, grind =]
theorem isSaddle_iff {f : E2 → E2} {U : Set E2} {p : E2} :
    IsSaddle f U p ↔
      p ∈ U ∧ f p = 0 ∧
        ∃ (xIn₀ xIn₁ xOut₀ xOut₁ : ℝ → E2) (α₀ β₀ α₁ β₁ : ℝ),
          α₀ < β₀ ∧ β₀ < α₁ ∧ α₁ < β₁ ∧ β₁ < α₀ + 2 * Real.pi ∧
          ODE.IsGlobalForwardODESol f U (xIn₀ 0) xIn₀ ∧
          ODE.IsGlobalForwardODESol f U (xIn₁ 0) xIn₁ ∧
          ODE.IsGlobalForwardODESol (-f) U (xOut₀ 0) xOut₀ ∧
          ODE.IsGlobalForwardODESol (-f) U (xOut₁ 0) xOut₁ ∧
          (∀ t ≥ 0, xIn₀ t ≠ p ∧ f (xIn₀ t) ≠ 0) ∧
          (∀ t ≥ 0, xIn₁ t ≠ p ∧ f (xIn₁ t) ≠ 0) ∧
          (∀ t ≥ 0, xOut₀ t ≠ p ∧ f (xOut₀ t) ≠ 0) ∧
          (∀ t ≥ 0, xOut₁ t ≠ p ∧ f (xOut₁ t) ≠ 0) ∧
          Filter.Tendsto xIn₀ Filter.atTop (𝓝 p) ∧
          Filter.Tendsto xIn₁ Filter.atTop (𝓝 p) ∧
          Filter.Tendsto xOut₀ Filter.atTop (𝓝 p) ∧
          Filter.Tendsto xOut₁ Filter.atTop (𝓝 p) ∧
          Filter.Tendsto (fun t ↦ e2EquivComplex (unitDir (xIn₀ t - p)))
            Filter.atTop (𝓝 (Complex.exp ((α₀ : ℂ) * Complex.I))) ∧
          Filter.Tendsto (fun t ↦ e2EquivComplex (unitDir (xOut₀ t - p)))
            Filter.atTop (𝓝 (Complex.exp ((β₀ : ℂ) * Complex.I))) ∧
          Filter.Tendsto (fun t ↦ e2EquivComplex (unitDir (xIn₁ t - p)))
            Filter.atTop (𝓝 (Complex.exp ((α₁ : ℂ) * Complex.I))) ∧
          Filter.Tendsto (fun t ↦ e2EquivComplex (unitDir (xOut₁ t - p)))
            Filter.atTop (𝓝 (Complex.exp ((β₁ : ℂ) * Complex.I))) := Iff.rfl

theorem isSaddle_neg_iff {f : E2 → E2} {U : Set E2} {p : E2} :
    IsSaddle (-f) U p ↔ IsSaddle f U p := by
  have step : ∀ g : E2 → E2, IsSaddle g U p → IsSaddle (-g) U p := by
    rintro g ⟨hpU, hgp, xIn₀, xIn₁, xOut₀, xOut₁, α₀, β₀, α₁, β₁, h1, h2, h3, h4,
      hsI₀, hsI₁, hsO₀, hsO₁, hnI₀, hnI₁, hnO₀, hnO₁, htI₀, htI₁, htO₀, htO₁,
      haI₀, haO₀, haI₁, haO₁⟩
    refine ⟨hpU, by simp [hgp], xOut₀, xOut₁, xIn₁, xIn₀, β₀, α₁, β₁, α₀ + 2 * Real.pi,
      h2, h3, h4, by linarith, hsO₀, hsO₁, ?_, ?_,
      fun t ht ↦ ⟨(hnO₀ t ht).1, neg_ne_zero.mpr (hnO₀ t ht).2⟩,
      fun t ht ↦ ⟨(hnO₁ t ht).1, neg_ne_zero.mpr (hnO₁ t ht).2⟩,
      fun t ht ↦ ⟨(hnI₁ t ht).1, neg_ne_zero.mpr (hnI₁ t ht).2⟩,
      fun t ht ↦ ⟨(hnI₀ t ht).1, neg_ne_zero.mpr (hnI₀ t ht).2⟩,
      htO₀, htO₁, htI₁, htI₀, haO₀, haI₁, haO₁, ?_⟩
    · simpa only [neg_neg] using hsI₁
    · simpa only [neg_neg] using hsI₀
    · simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
        add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one] using haI₀
  exact ⟨fun h ↦ by simpa only [neg_neg] using step (-f) h, step f⟩

/-- The `2 × 2` real Jacobian matrix of `f : E2 → E2` at `p`. -/
noncomputable def jacobianMatrix (f : E2 → E2) (p : E2) : Matrix (Fin 2) (Fin 2) ℝ :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (fderiv ℝ f p)

theorem jacobianMatrix_def (f : E2 → E2) (p : E2) :
    jacobianMatrix f p = (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (fderiv ℝ f p) := rfl

theorem toEuclideanCLM_jacobianMatrix (f : E2 → E2) (p : E2) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (jacobianMatrix f p) = fderiv ℝ f p :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ)).apply_symm_apply _

theorem hasFDerivAt_toEuclideanCLM_jacobianMatrix {f : E2 → E2} {p : E2}
    (hf : DifferentiableAt ℝ f p) :
    HasFDerivAt f (Matrix.toEuclideanCLM (𝕜 := ℝ) (jacobianMatrix f p)) p := by
  rw [toEuclideanCLM_jacobianMatrix]
  exact hf.hasFDerivAt

theorem jacobianMatrix_neg {f : E2 → E2} {p : E2} :
    jacobianMatrix (-f) p = -jacobianMatrix f p := by
  simp only [jacobianMatrix_def, fderiv_neg, map_neg]

/-- `lam₁, lam₂ : ℂ` are the eigenvalues (counting multiplicity) of the `2 × 2` real matrix `J`.
-/
def HasEigenvalues (J : Matrix (Fin 2) (Fin 2) ℝ) (lam₁ lam₂ : ℂ) : Prop :=
  lam₁ + lam₂ = (J.trace : ℂ) ∧ lam₁ * lam₂ = (J.det : ℂ)

theorem hasEigenvalues_def (J : Matrix (Fin 2) (Fin 2) ℝ) (lam₁ lam₂ : ℂ) :
    HasEigenvalues J lam₁ lam₂ = (lam₁ + lam₂ = (J.trace : ℂ) ∧ lam₁ * lam₂ = (J.det : ℂ)) :=
  rfl

@[simp, grind =]
theorem hasEigenvalues_iff {J : Matrix (Fin 2) (Fin 2) ℝ} {lam₁ lam₂ : ℂ} :
    HasEigenvalues J lam₁ lam₂ ↔ lam₁ + lam₂ = (J.trace : ℂ) ∧ lam₁ * lam₂ = (J.det : ℂ) :=
  Iff.rfl

theorem hasEigenvalues_neg {J : Matrix (Fin 2) (Fin 2) ℝ} {lam₁ lam₂ : ℂ}
    (h : HasEigenvalues J lam₁ lam₂) : HasEigenvalues (-J) (-lam₁) (-lam₂) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.trace_neg, Complex.ofReal_neg, ← h.1]; ring
  · rw [Matrix.det_neg, Fintype.card_fin, neg_one_pow_two, one_mul, ← h.2]; ring

theorem hasEigenvalues_iff_eval_zero {J : Matrix (Fin 2) (Fin 2) ℝ} {lam₁ lam₂ : ℂ}
    (h : HasEigenvalues J lam₁ lam₂) (μ : ℂ) :
    (Matrix.charpoly (J.map Complex.ofReal)).eval μ = 0 ↔ μ = lam₁ ∨ μ = lam₂ := by
  rw [ODE.isPlanarCharRoot_iff_charpoly, ODE.isPlanarCharRoot_iff,
    ← Matrix.trace_fin_two, ← Matrix.det_fin_two,
    show μ ^ 2 - (J.trace : ℂ) * μ + (J.det : ℂ) = (μ - lam₁) * (μ - lam₂) by
      rw [← h.1, ← h.2]; ring,
    mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Two complex eigenvalues are real with the same nonzero sign. -/
def HasRealSameSignEigs (lam₁ lam₂ : ℂ) : Prop :=
  lam₁.im = 0 ∧ lam₂.im = 0 ∧ ((lam₁.re < 0 ∧ lam₂.re < 0) ∨ (0 < lam₁.re ∧ 0 < lam₂.re))

theorem hasRealSameSignEigs_def (lam₁ lam₂ : ℂ) :
    HasRealSameSignEigs lam₁ lam₂ =
      (lam₁.im = 0 ∧ lam₂.im = 0 ∧
        ((lam₁.re < 0 ∧ lam₂.re < 0) ∨ (0 < lam₁.re ∧ 0 < lam₂.re))) :=
  rfl

@[simp, grind =]
theorem hasRealSameSignEigs_iff {lam₁ lam₂ : ℂ} :
    HasRealSameSignEigs lam₁ lam₂ ↔
      lam₁.im = 0 ∧ lam₂.im = 0 ∧
        ((lam₁.re < 0 ∧ lam₂.re < 0) ∨ (0 < lam₁.re ∧ 0 < lam₂.re)) :=
  Iff.rfl

theorem hasRealSameSignEigs_neg {lam₁ lam₂ : ℂ} :
    HasRealSameSignEigs (-lam₁) (-lam₂) ↔ HasRealSameSignEigs lam₁ lam₂ := by
  simp only [hasRealSameSignEigs_iff, Complex.neg_im, neg_eq_zero, Complex.neg_re,
    neg_lt_zero, Left.neg_pos_iff]
  tauto

/-- Two complex eigenvalues are real with opposite signs. -/
def HasRealOppositeSignEigs (lam₁ lam₂ : ℂ) : Prop :=
  lam₁.im = 0 ∧ lam₂.im = 0 ∧ ((lam₁.re < 0 ∧ 0 < lam₂.re) ∨ (0 < lam₁.re ∧ lam₂.re < 0))

theorem hasRealOppositeSignEigs_def (lam₁ lam₂ : ℂ) :
    HasRealOppositeSignEigs lam₁ lam₂ =
      (lam₁.im = 0 ∧ lam₂.im = 0 ∧
        ((lam₁.re < 0 ∧ 0 < lam₂.re) ∨ (0 < lam₁.re ∧ lam₂.re < 0))) :=
  rfl

@[simp, grind =]
theorem hasRealOppositeSignEigs_iff {lam₁ lam₂ : ℂ} :
    HasRealOppositeSignEigs lam₁ lam₂ ↔
      lam₁.im = 0 ∧ lam₂.im = 0 ∧
        ((lam₁.re < 0 ∧ 0 < lam₂.re) ∨ (0 < lam₁.re ∧ lam₂.re < 0)) :=
  Iff.rfl

/-- Two complex eigenvalues are non-real with nonzero real part. -/
def HasNonRealNonzeroReEigs (lam₁ lam₂ : ℂ) : Prop :=
  lam₁.im ≠ 0 ∧ lam₂.im ≠ 0 ∧ lam₁.re ≠ 0 ∧ lam₂.re ≠ 0

theorem hasNonRealNonzeroReEigs_def (lam₁ lam₂ : ℂ) :
    HasNonRealNonzeroReEigs lam₁ lam₂ =
      (lam₁.im ≠ 0 ∧ lam₂.im ≠ 0 ∧ lam₁.re ≠ 0 ∧ lam₂.re ≠ 0) := rfl

@[simp, grind =]
theorem hasNonRealNonzeroReEigs_iff {lam₁ lam₂ : ℂ} :
    HasNonRealNonzeroReEigs lam₁ lam₂ ↔
      lam₁.im ≠ 0 ∧ lam₂.im ≠ 0 ∧ lam₁.re ≠ 0 ∧ lam₂.re ≠ 0 := Iff.rfl

theorem hasNonRealNonzeroReEigs_neg {lam₁ lam₂ : ℂ} :
    HasNonRealNonzeroReEigs (-lam₁) (-lam₂) ↔ HasNonRealNonzeroReEigs lam₁ lam₂ := by
  simp [hasNonRealNonzeroReEigs_iff]

/-- `f : E2 → E2` is of class `C^{1,α}` near `p ∈ U` if `f` is `C¹` on `U` and `fderiv ℝ f` is
`α`-Hölder continuous on some open ball `ball p r ⊆ U`. -/
def IsC1AlphaAt (f : E2 → E2) (U : Set E2) (p : E2) (α : ℝ) : Prop :=
  ContDiffOn ℝ 1 f U ∧
    ∃ r > 0, Metric.ball p r ⊆ U ∧
      ∃ C : ℝ≥0, HolderOnWith C α.toNNReal (fderiv ℝ f) (Metric.ball p r)

theorem isC1AlphaAt_def (f : E2 → E2) (U : Set E2) (p : E2) (α : ℝ) :
    IsC1AlphaAt f U p α =
      (ContDiffOn ℝ 1 f U ∧
        ∃ r > 0, Metric.ball p r ⊆ U ∧
          ∃ C : ℝ≥0, HolderOnWith C α.toNNReal (fderiv ℝ f) (Metric.ball p r)) := rfl

@[simp, grind =]
theorem isC1AlphaAt_iff {f : E2 → E2} {U : Set E2} {p : E2} {α : ℝ} :
    IsC1AlphaAt f U p α ↔
      ContDiffOn ℝ 1 f U ∧
        ∃ r > 0, Metric.ball p r ⊆ U ∧
          ∃ C : ℝ≥0, HolderOnWith C α.toNNReal (fderiv ℝ f) (Metric.ball p r) := Iff.rfl

theorem IsC1AlphaAt.neg {f : E2 → E2} {U : Set E2} {p : E2} {α : ℝ}
    (h : IsC1AlphaAt f U p α) : IsC1AlphaAt (-f) U p α := by
  rcases h with ⟨hc1, r, hr, hsub, C, hC⟩
  refine ⟨hc1.neg, r, hr, hsub, C, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
  rw [fderiv_neg, fderiv_neg, dist_neg_neg]
  exact hC.dist_le hx hy

/-! ### 3. Continuous Angle Lift Existence, Uniqueness, Derivative, and Stability -/

/-- Existence of a continuous angle lift on `Set.Ici T` for any continuous nowhere-zero planar
curve `γ : ℝ → E2`. -/
theorem exists_isAngleLiftOn_Ici {γ : ℝ → E2} {T : ℝ}
    (hcont : ContinuousOn γ (Set.Ici T)) (hne : ∀ t ∈ Set.Ici T, γ t ≠ 0) :
    ∃ θ : ℝ → ℝ, IsAngleLiftOn γ θ (Set.Ici T) := by
  let g : ℝ → ℂ := fun t ↦ e2EquivComplex (γ (max t T))
  have hg_cont : Continuous g := by
    have hmap : Continuous (fun t : ℝ ↦ max t T) := continuous_id.max continuous_const
    exact e2EquivComplex.continuous.comp
      (hcont.comp_continuous hmap fun t ↦ le_max_right t T)
  have hg_ne : (0 : ℂ) ∉ g '' Set.univ := by
    rintro ⟨t, -, ht⟩
    have h0 : γ (max t T) = 0 := e2EquivComplex.injective (by simpa [g] using ht)
    exact hne (max t T) (le_max_right t T) h0
  obtain ⟨L, hL_cont, hL_exp⟩ := Complex.exists_continuousOn_eqOn_exp_comp
    (convex_univ.isSimplyConnected Set.univ_nonempty) isOpen_univ hg_cont.continuousOn hg_ne
  refine ⟨fun t ↦ (L t).im,
    (Complex.continuous_im.comp_continuousOn hL_cont).mono (subset_univ _), fun t ht ↦ ?_⟩
  have hne_t : γ t ≠ 0 := hne t ht
  refine ⟨hne_t, ?_⟩
  have hexp : Complex.exp (L t) = e2EquivComplex (γ t) := by
    have h1 : (Complex.exp ∘ L) t = g t := hL_exp (Set.mem_univ t)
    simpa [g, max_eq_left ht] using h1
  have hnorm : ‖γ t‖ = Real.exp (L t).re := by
    rw [← e2EquivComplex.norm_map, ← hexp, Complex.norm_exp]
  rw [e2EquivComplex_unitDir, ← hexp, hnorm, Complex.ofReal_exp]
  have hsplit : Complex.exp (L t) =
      Complex.exp (L t).re * Complex.exp (((L t).im : ℂ) * Complex.I) := by
    conv_lhs => rw [← Complex.re_add_im (L t), Complex.exp_add]
  rw [hsplit, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]

/-- Any two continuous angle lifts of `γ` on `Set.Ici T` differ by a constant integer multiple of
`2 * π`. -/
theorem exists_int_eq_add_mul_two_pi_of_isAngleLiftOn_Ici {γ : ℝ → E2} {θ₁ θ₂ : ℝ → ℝ} {T : ℝ}
    (h₁ : IsAngleLiftOn γ θ₁ (Set.Ici T)) (h₂ : IsAngleLiftOn γ θ₂ (Set.Ici T)) :
    ∃ k : ℤ, ∀ t ∈ Set.Ici T, θ₂ t = θ₁ t + (k : ℝ) * (2 * Real.pi) := by
  let _ : PreconnectedSpace (Set.Ici T) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ici
  let u : Set.Ici T → ℂ := fun t ↦ ((θ₁ t.1 : ℂ) * Complex.I)
  let v : Set.Ici T → ℂ := fun t ↦ ((θ₂ t.1 : ℂ) * Complex.I)
  have hu : Continuous u :=
    (Complex.continuous_ofReal.comp
      (continuousOn_iff_continuous_domRestrict.mp h₁.continuousOn)).mul continuous_const
  have hv : Continuous v :=
    (Complex.continuous_ofReal.comp
      (continuousOn_iff_continuous_domRestrict.mp h₂.continuousOn)).mul continuous_const
  have hexp : ∀ t : Set.Ici T, Complex.exp (u t) = Complex.exp (v t) := fun t ↦ by
    simp only [u, v, ← h₁.exp_eq t.2, ← h₂.exp_eq t.2]
  obtain ⟨k, hk⟩ := TauCeti.exists_int_forall_eq_add_of_exp_eq hu hv hexp
  refine ⟨k, fun t ht ↦ ?_⟩
  have him := congrArg Complex.im (hk ⟨t, ht⟩)
  simpa [u, v, mul_assoc] using him

/-- Angular velocity formula along a differentiable curve on `(T, ∞)`: if `γ` is differentiable at
`t > T` and `θ` is a continuous angle lift of `γ` on `[T, ∞)`, then
`θ'(t) = ((e2 z).re * (e2 z').im - (e2 z).im * (e2 z').re) / ‖γ t‖ ^ 2`. -/
theorem hasDerivAt_isAngleLiftOn {γ γ' : ℝ → E2} {θ : ℝ → ℝ} {T t : ℝ}
    (hθ : IsAngleLiftOn γ θ (Set.Ici T)) (hT : T < t) (hγ : HasDerivAt γ (γ' t) t) :
    HasDerivAt θ
      (((e2EquivComplex (γ t)).re * (e2EquivComplex (γ' t)).im -
          (e2EquivComplex (γ t)).im * (e2EquivComplex (γ' t)).re) / ‖γ t‖ ^ 2) t := by
  let z : ℝ → ℂ := fun s ↦ e2EquivComplex (γ s)
  let z₀ : ℂ := z t
  let z₀' : ℂ := e2EquivComplex (γ' t)
  have hz₀_ne : z₀ ≠ 0 := by
    intro h0
    exact hθ.ne_zero hT.le (e2EquivComplex.injective (by simpa [z, z₀] using h0))
  have hz_deriv : HasDerivAt z z₀' t :=
    (e2EquivComplex.toContinuousLinearEquiv : E2 →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt t hγ
  let c : ℂ := Complex.exp ((-(Complex.arg z₀) : ℝ) * Complex.I)
  have hc_norm : ‖c‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hc_ne : c ≠ 0 := by rw [← norm_ne_zero_iff, hc_norm]; norm_num
  have hcz₀_slit : c * z₀ ∈ Complex.slitPlane := by
    have hmul : c * z₀ = (‖z₀‖ : ℂ) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z₀]
      rw [← mul_assoc, mul_comm c (‖z₀‖ : ℂ), mul_assoc, ← Complex.exp_add]
      simp
    rw [hmul]
    exact Complex.ofReal_mem_slitPlane.mpr (norm_pos_iff.mpr hz₀_ne)
  have hcont_cz : ContinuousAt (fun s ↦ c * z s) t :=
    continuousAt_const.mul hz_deriv.continuousAt
  have hopen : ∀ᶠ s in 𝓝 t, c * z s ∈ Complex.slitPlane ∧ s ∈ Set.Ioi T :=
    (hcont_cz.eventually_mem (Complex.isOpen_slitPlane.mem_nhds hcz₀_slit)).and
      (isOpen_Ioi.mem_nhds hT)
  let φ : ℝ → ℝ := fun s ↦ Complex.arg z₀ + (Complex.log (c * z s)).im
  have hφ_deriv : HasDerivAt φ ((z₀.re * z₀'.im - z₀.im * z₀'.re) / ‖γ t‖ ^ 2) t := by
    have hlog : HasDerivAt (fun s ↦ Complex.log (c * z s)) ((c * z₀') / (c * z₀)) t :=
      (hz_deriv.const_mul c).clog_real hcz₀_slit
    have him : HasDerivAt (fun s ↦ (Complex.log (c * z s)).im) (((c * z₀') / (c * z₀)).im) t :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hlog
    have hdiv : ((c * z₀') / (c * z₀)).im = (z₀.re * z₀'.im - z₀.im * z₀'.re) / ‖γ t‖ ^ 2 := by
      rw [mul_div_mul_left _ _ hc_ne, Complex.div_im]
      rw [show Complex.normSq z₀ = ‖γ t‖ ^ 2 by
        rw [Complex.normSq_eq_norm_sq, e2EquivComplex.norm_map]]
      ring
    simpa [φ, hdiv] using him.const_add (Complex.arg z₀)
  have hexp_t : Complex.exp ((θ t : ℂ) * Complex.I) =
      Complex.exp ((Complex.arg z₀ : ℂ) * Complex.I) := by
    rw [← hθ.exp_eq hT.le, e2EquivComplex_unitDir]
    have hnz : (‖γ t‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hθ.ne_zero hT.le))
    rw [div_eq_iff hnz, mul_comm, ← e2EquivComplex.norm_map]
    exact (Complex.norm_mul_exp_arg_mul_I z₀).symm
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_t
  have hk_real : θ t = Complex.arg z₀ + (k : ℝ) * (2 * Real.pi) := by
    have h := congrArg (fun w : ℂ ↦ w / Complex.I) hk
    simp only [mul_div_cancel_right₀ _ Complex.I_ne_zero] at h
    have hre := congrArg Complex.re h
    simpa [mul_assoc] using hre
  have hθ_cont : ContinuousAt θ t :=
    hθ.continuousOn.continuousAt (Ici_mem_nhds hT)
  have hclose : ∀ᶠ s in 𝓝 t, |θ s - θ t| < Real.pi :=
    (hθ_cont.sub continuousAt_const).abs.eventually (gt_mem_nhds (by simpa using Real.pi_pos))
  have hconst_ev : θ =ᶠ[𝓝 t] fun s ↦ φ s + (k : ℝ) * (2 * Real.pi) := by
    filter_upwards [hopen, hclose] with s ⟨_, hsT⟩ hs_close
    have hns : γ s ≠ 0 := hθ.ne_zero hsT.le
    have hnorm_pos : 0 < ‖γ s‖ := norm_pos_iff.mpr hns
    have hcs_eq : c * z s = (‖γ s‖ : ℂ) *
        Complex.exp (((θ s - Complex.arg z₀ - (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) := by
      have hz_eq : z s = (‖γ s‖ : ℂ) * Complex.exp ((θ s : ℂ) * Complex.I) := by
        simpa [z] using (e2EquivComplex_unitDir_eq_exp_iff hns (θ s)).mp (hθ.exp_eq hsT.le)
      have hk1 : Complex.exp ((-k : ℤ) * (2 * Real.pi * Complex.I)) = 1 :=
        Complex.exp_int_mul_two_pi_mul_I (-k)
      calc c * z s
          = (‖γ s‖ : ℂ) * (Complex.exp ((θ s : ℂ) * Complex.I) * c * 1) := by
            rw [hz_eq]; ring
        _ = (‖γ s‖ : ℂ) * (Complex.exp ((θ s : ℂ) * Complex.I) *
              Complex.exp ((-(Complex.arg z₀) : ℝ) * Complex.I) *
              Complex.exp ((-k : ℤ) * (2 * Real.pi * Complex.I))) := by
            rw [hk1, mul_one]
        _ = (‖γ s‖ : ℂ) *
              Complex.exp (((θ s - Complex.arg z₀ - (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) *
                Complex.I) := by
            rw [← Complex.exp_add, ← Complex.exp_add]
            congr 2; push_cast; ring
    have hlog_im : (Complex.log (c * z s)).im =
        θ s - Complex.arg z₀ - (k : ℝ) * (2 * Real.pi) := by
      have hsub : θ s - θ t = θ s - Complex.arg z₀ - (k : ℝ) * (2 * Real.pi) := by
        rw [hk_real]; ring
      have hmem : θ s - Complex.arg z₀ - (k : ℝ) * (2 * Real.pi) ∈ Set.Ioc (-Real.pi) Real.pi := by
        rw [← hsub]
        exact ⟨(abs_lt.mp hs_close).1, (abs_lt.mp hs_close).2.le⟩
      rw [Complex.log_im, hcs_eq, Complex.arg_real_mul _ hnorm_pos,
        Complex.exp_mul_I, Complex.arg_cos_add_sin_mul_I hmem]
    simp only [φ, hlog_im]
    ring
  exact (hφ_deriv.add_const ((k : ℝ) * (2 * Real.pi))).congr_of_eventuallyEq hconst_ev

/-- If `θ` is a continuous angle lift of `γ` on `[T, ∞)` and `θ t → θlim`, then `unitDir (γ t)`
converges to a unit vector. -/
theorem exists_unitDir_tendsto_of_isAngleLiftOn_tendsto {γ : ℝ → E2} {θ : ℝ → ℝ} {T θlim : ℝ}
    (hθ : IsAngleLiftOn γ θ (Set.Ici T)) (htend : Filter.Tendsto θ Filter.atTop (𝓝 θlim)) :
    ∃ u : E2, ‖u‖ = 1 ∧ Filter.Tendsto (fun t ↦ unitDir (γ t)) Filter.atTop (𝓝 u) := by
  let w : ℂ := Complex.exp ((θlim : ℂ) * Complex.I)
  let u : E2 := e2EquivComplex.symm w
  refine ⟨u, ?_, ?_⟩
  · rw [e2EquivComplex.symm.norm_map]; exact Complex.norm_exp_ofReal_mul_I θlim
  · have hcomp : Filter.Tendsto
        (fun t ↦ e2EquivComplex.symm (Complex.exp ((θ t : ℂ) * Complex.I))) Filter.atTop (𝓝 u) :=
      e2EquivComplex.symm.continuous.continuousAt.tendsto.comp
        ((Complex.continuous_exp.comp
          (Complex.continuous_ofReal.mul continuous_const)).tendsto θlim |>.comp htend)
    refine hcomp.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop T] with t ht
    rw [← hθ.exp_eq ht, e2EquivComplex.symm_apply_apply]

/-- If `g, h` have continuous angle lifts `θ_g, θ_h` on `[T, ∞)` and
`‖unitDir (h t) - unitDir (g t)‖ → 0`, then `θ_h t - θ_g t` remains bounded on `[T, ∞)`. -/
theorem exists_bound_sub_of_isAngleLiftOn_tendsto_unitDir_sub {g h : ℝ → E2} {θg θh : ℝ → ℝ}
    {T : ℝ} (hg : IsAngleLiftOn g θg (Set.Ici T)) (hh : IsAngleLiftOn h θh (Set.Ici T))
    (hdiff : Filter.Tendsto (fun t ↦ ‖unitDir (h t) - unitDir (g t)‖) Filter.atTop (𝓝 0)) :
    ∃ M : ℝ, ∀ t ∈ Set.Ici T, |θh t - θg t| ≤ M := by
  have hev : ∀ᶠ t in Filter.atTop, t ∈ Set.Ici T ∧ ‖unitDir (h t) - unitDir (g t)‖ < 1 :=
    (Filter.eventually_ge_atTop T).and (hdiff.eventually (gt_mem_nhds one_pos))
  obtain ⟨T₀, hT₀⟩ := hev.exists_forall_of_atTop
  have hT₀_ge : T ≤ T₀ := (hT₀ T₀ le_rfl).1
  have hslit : ∀ t ≥ T₀,
      Complex.exp (((θh t - θg t : ℝ) : ℂ) * Complex.I) ∈ Complex.slitPlane := by
    intro t ht
    have htT : t ∈ Set.Ici T := hT₀_ge.trans ht
    have heq : Complex.exp (((θh t - θg t : ℝ) : ℂ) * Complex.I) =
        1 + (e2EquivComplex (unitDir (h t)) - e2EquivComplex (unitDir (g t))) /
          e2EquivComplex (unitDir (g t)) := by
      have hv_ne : e2EquivComplex (unitDir (g t)) ≠ 0 := by
        rw [hg.exp_eq htT]; exact Complex.exp_ne_zero _
      rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, ← hh.exp_eq htT, ← hg.exp_eq htT]
      field_simp [hv_ne]
      ring
    rw [heq]
    refine Complex.mem_slitPlane_of_norm_lt_one ?_
    rw [norm_div, ← map_sub, e2EquivComplex.norm_map, e2EquivComplex.norm_map,
      norm_unitDir (hg.ne_zero htT), div_one]
    exact (hT₀ t ht).2
  have hnot_odd : ∀ t ≥ T₀, ∀ n : ℤ, θh t - θg t ≠ (2 * (n : ℝ) + 1) * Real.pi := by
    intro t ht n heq
    have hs := hslit t ht
    rw [heq, show (((2 * (n : ℝ) + 1) * Real.pi : ℝ) : ℂ) * Complex.I =
        (n : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I, one_mul] at hs
    rw [Complex.mem_slitPlane_iff] at hs
    simp only [Complex.neg_re, Complex.one_re, Left.neg_pos_iff, Complex.neg_im,
      Complex.one_im, neg_zero, ne_eq, not_true_eq_false, or_false] at hs
    linarith
  let d₀ := θh T₀ - θg T₀
  let k : ℤ := ⌊(d₀ + Real.pi) / (2 * Real.pi)⌋
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hk_lo : (2 * (k : ℝ) - 1) * Real.pi ≤ d₀ := by
    have h := (le_div_iff₀ h2pi).mp (Int.floor_le ((d₀ + Real.pi) / (2 * Real.pi)))
    linarith
  have hk_hi : d₀ < (2 * (k : ℝ) + 1) * Real.pi := by
    have h := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one ((d₀ + Real.pi) / (2 * Real.pi)))
    linarith
  have hk_gt : (2 * (k : ℝ) - 1) * Real.pi < d₀ :=
    lt_of_le_of_ne hk_lo fun heq ↦ hnot_odd T₀ le_rfl (k - 1) (by push_cast; linarith)
  have hcont_sub : ContinuousOn (fun t ↦ θh t - θg t) (Set.Ici T₀) :=
    (hh.continuousOn.sub hg.continuousOn).mono (Set.Ici_subset_Ici.mpr hT₀_ge)
  have hIoo : ∀ t ∈ Set.Ici T₀,
      θh t - θg t ∈ Set.Ioo ((2 * (k : ℝ) - 1) * Real.pi) ((2 * (k : ℝ) + 1) * Real.pi) := by
    intro t ht
    refine ⟨?_, ?_⟩
    · by_contra hle
      push Not at hle
      have : (2 * (k : ℝ) - 1) * Real.pi ∈ (fun s ↦ θh s - θg s) '' Set.Ici T₀ :=
        (isPreconnected_Ici.image _ hcont_sub).Icc_subset
          (Set.mem_image_of_mem _ ht)
          (Set.mem_image_of_mem _ (le_rfl : T₀ ∈ Set.Ici T₀)) ⟨hle, hk_gt.le⟩
      rcases this with ⟨s, hs, hseq⟩
      exact hnot_odd s hs (k - 1) (by push_cast; linarith)
    · by_contra hge
      push Not at hge
      have : (2 * (k : ℝ) + 1) * Real.pi ∈ (fun s ↦ θh s - θg s) '' Set.Ici T₀ :=
        (isPreconnected_Ici.image _ hcont_sub).Icc_subset
          (Set.mem_image_of_mem _ (le_rfl : T₀ ∈ Set.Ici T₀))
          (Set.mem_image_of_mem _ ht) ⟨hk_hi.le, hge⟩
      rcases this with ⟨s, hs, hseq⟩
      exact hnot_odd s hs k hseq
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := T) (b := T₀)).exists_bound_of_continuousOn
    ((hh.continuousOn.sub hg.continuousOn).mono (Set.Icc_subset_Ici_self))
  refine ⟨max M₀ (|(2 * (k : ℝ) - 1) * Real.pi| + |(2 * (k : ℝ) + 1) * Real.pi|), fun t ht ↦ ?_⟩
  rcases le_or_gt t T₀ with hle | hgt
  · exact (hM₀ t ⟨ht, hle⟩).trans (le_max_left _ _)
  · obtain ⟨h1, h2⟩ := hIoo t hgt.le
    refine (abs_le.mpr ⟨?_, ?_⟩).trans (le_max_right _ _)
    · linarith [neg_abs_le ((2 * (k : ℝ) - 1) * Real.pi),
        abs_nonneg ((2 * (k : ℝ) + 1) * Real.pi)]
    · linarith [le_abs_self ((2 * (k : ℝ) + 1) * Real.pi),
        abs_nonneg ((2 * (k : ℝ) - 1) * Real.pi)]

/-- Transfer of `Tendsto (fun t ↦ |θ t|) atTop atTop` between two continuous nowhere-zero curves
whose unit directions converge to each other. -/
theorem tendsto_abs_angleLift_iff_of_tendsto_unitDir_sub {g h : ℝ → E2} {θg θh : ℝ → ℝ} {T : ℝ}
    (hg : IsAngleLiftOn g θg (Set.Ici T)) (hh : IsAngleLiftOn h θh (Set.Ici T))
    (hdiff : Filter.Tendsto (fun t ↦ ‖unitDir (h t) - unitDir (g t)‖) Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun t ↦ |θg t|) Filter.atTop Filter.atTop ↔
      Filter.Tendsto (fun t ↦ |θh t|) Filter.atTop Filter.atTop := by
  obtain ⟨M, hM⟩ := exists_bound_sub_of_isAngleLiftOn_tendsto_unitDir_sub hg hh hdiff
  have transfer : ∀ (a b : ℝ → ℝ),
      (∀ t ∈ Set.Ici T, |b t - a t| ≤ M) →
      Filter.Tendsto (fun t ↦ |a t|) Filter.atTop Filter.atTop →
      Filter.Tendsto (fun t ↦ |b t|) Filter.atTop Filter.atTop := by
    intro a b hab ha
    rw [Filter.tendsto_atTop_atTop] at ha ⊢
    intro C
    obtain ⟨N, hN⟩ := ha (C + M)
    refine ⟨max T N, fun t ht ↦ ?_⟩
    have htT : t ∈ Set.Ici T := (le_max_left T N).trans ht
    have htN : N ≤ t := (le_max_right T N).trans ht
    have h1 := hN t htN
    have h2 := hab t htT
    linarith [abs_sub_abs_le_abs_sub (a t) (b t), abs_sub_comm (a t) (b t)]
  exact ⟨transfer θg θh hM, transfer θh θg fun t ht ↦ by simpa only [abs_sub_comm] using hM t ht⟩

/-- Helper: every continuous linear equivalence `P : E2 ≃L[ℝ] E2` induces a continuous angle lift
for the rotated circle `s ↦ P (e2EquivComplex.symm (exp (i s)))` on `Set.univ`. -/
theorem exists_cle_circle_angleLift (P : E2 ≃L[ℝ] E2) :
    ∃ α : ℝ → ℝ,
      IsAngleLiftOn (fun s ↦ P (e2EquivComplex.symm (Complex.exp ((s : ℂ) * Complex.I))))
        α Set.univ := by
  let S : ℝ → E2 := fun s ↦ P (e2EquivComplex.symm (Complex.exp ((s : ℂ) * Complex.I)))
  have hS_cont : Continuous S :=
    P.continuous.comp (e2EquivComplex.symm.continuous.comp
      (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)))
  have hS_ne : ∀ s, S s ≠ 0 := fun s h0 ↦ by
    have h1 : e2EquivComplex.symm (Complex.exp ((s : ℂ) * Complex.I)) = 0 :=
      P.injective (by simpa [S] using h0)
    have h2 : Complex.exp ((s : ℂ) * Complex.I) = 0 :=
      e2EquivComplex.symm.map_eq_zero_iff.mp h1
    exact Complex.exp_ne_zero _ h2
  let g : ℝ → ℂ := fun s ↦ e2EquivComplex (S s)
  have hg_ne : (0 : ℂ) ∉ g '' Set.univ := by
    rintro ⟨s, -, hs⟩
    exact hS_ne s (e2EquivComplex.injective (by simpa [g] using hs))
  obtain ⟨L, hL_cont, hL_exp⟩ := Complex.exists_continuousOn_eqOn_exp_comp
    (convex_univ.isSimplyConnected Set.univ_nonempty) isOpen_univ
    (e2EquivComplex.continuous.comp hS_cont).continuousOn hg_ne
  refine ⟨fun s ↦ (L s).im,
    (Complex.continuous_im.comp_continuousOn hL_cont).mono (subset_univ _), fun s _ ↦ ?_⟩
  refine ⟨hS_ne s, ?_⟩
  have hexp : Complex.exp (L s) = e2EquivComplex (S s) := hL_exp (Set.mem_univ s)
  have hnorm : ‖S s‖ = Real.exp (L s).re := by
    rw [← e2EquivComplex.norm_map, ← hexp, Complex.norm_exp]
  rw [e2EquivComplex_unitDir, ← hexp, hnorm, Complex.ofReal_exp]
  have hsplit : Complex.exp (L s) =
      Complex.exp (L s).re * Complex.exp (((L s).im : ℂ) * Complex.I) := by
    conv_lhs => rw [← Complex.re_add_im (L s), Complex.exp_add]
  rw [hsplit, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]

/-- Transfer of `Tendsto (fun t ↦ |θ t|) atTop atTop` under applying a continuous linear
equivalence `P : E2 ≃L[ℝ] E2` to the curve. -/
theorem tendsto_abs_angleLift_comp_cle {P : E2 ≃L[ℝ] E2} {γ : ℝ → E2} {θ ψ : ℝ → ℝ} {T : ℝ}
    (hθ : IsAngleLiftOn γ θ (Set.Ici T))
    (hψ : IsAngleLiftOn (fun t ↦ P (γ t)) ψ (Set.Ici T))
    (htend : Filter.Tendsto (fun t ↦ |θ t|) Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun t ↦ |ψ t|) Filter.atTop Filter.atTop := by
  let S : ℝ → E2 := fun s ↦ P (e2EquivComplex.symm (Complex.exp ((s : ℂ) * Complex.I)))
  let Sinv : ℝ → E2 := fun s ↦ P.symm (e2EquivComplex.symm (Complex.exp ((s : ℂ) * Complex.I)))
  have hS_ne : ∀ s, S s ≠ 0 := fun s h0 ↦ by
    have h1 : e2EquivComplex.symm (Complex.exp ((s : ℂ) * Complex.I)) = 0 :=
      P.injective (by simpa [S] using h0)
    exact Complex.exp_ne_zero _ (e2EquivComplex.symm.map_eq_zero_iff.mp h1)
  obtain ⟨α₀, hα₀⟩ := exists_cle_circle_angleLift P
  obtain ⟨β₀, hβ₀⟩ := exists_cle_circle_angleLift P.symm
  have hcomp_exp : ∀ s : ℝ, Complex.exp (((β₀ (α₀ s) : ℂ) * Complex.I)) =
      Complex.exp ((s : ℂ) * Complex.I) := by
    intro s
    have h1 := hα₀.exp_eq (Set.mem_univ s)
    have h2 := hβ₀.exp_eq (Set.mem_univ (α₀ s))
    rw [← h2]
    have hunit : unitDir (Sinv (α₀ s)) =
        e2EquivComplex.symm (Complex.exp ((s : ℂ) * Complex.I)) := by
      have hS_unit : e2EquivComplex.symm (Complex.exp ((α₀ s : ℂ) * Complex.I)) =
          unitDir (S s) := by
        rw [← h1, e2EquivComplex.symm_apply_apply]
      have hu : Sinv (α₀ s) =
          (‖S s‖⁻¹) • e2EquivComplex.symm (Complex.exp ((s : ℂ) * Complex.I)) := by
        change P.symm (e2EquivComplex.symm (Complex.exp ((α₀ s : ℂ) * Complex.I))) = _
        rw [hS_unit, unitDir_def, map_smul, P.symm_apply_apply]
      rw [hu, unitDir_smul_pos (inv_pos.mpr (norm_pos_iff.mpr (hS_ne s))),
        unitDir_def, show ‖e2EquivComplex.symm (Complex.exp ((s : ℂ) * Complex.I))‖ = 1 by
          rw [e2EquivComplex.symm.norm_map]; exact Complex.norm_exp_ofReal_mul_I s,
        inv_one, one_smul]
    rw [hunit, e2EquivComplex.apply_symm_apply]
  have hβcont : Continuous (fun s ↦ (β₀ (α₀ s) : ℂ) * Complex.I) :=
    (Complex.continuous_ofReal.comp
      ((continuousOn_univ.mp hβ₀.continuousOn).comp
        (continuousOn_univ.mp hα₀.continuousOn))).mul continuous_const
  have hidcont : Continuous (fun s : ℝ ↦ (s : ℂ) * Complex.I) :=
    Complex.continuous_ofReal.mul continuous_const
  obtain ⟨n, hn⟩ := TauCeti.exists_int_forall_eq_add_of_exp_eq hidcont hβcont
    (fun s ↦ (hcomp_exp s).symm)
  have hβeq : ∀ s : ℝ, β₀ (α₀ s) = s + (n : ℝ) * (2 * Real.pi) := fun s ↦ by
    have him := congrArg Complex.im (hn s)
    simpa [mul_assoc] using him
  have hαθ : IsAngleLiftOn (fun t ↦ P (γ t)) (fun t ↦ α₀ (θ t)) (Set.Ici T) := by
    refine ⟨(continuousOn_univ.mp hα₀.continuousOn).comp_continuousOn hθ.continuousOn,
      fun t ht ↦ ?_⟩
    have hPne : P (γ t) ≠ 0 := fun h0 ↦ hθ.ne_zero ht (P.injective (by simpa using h0))
    refine ⟨hPne, ?_⟩
    have hunit_γ : unitDir (γ t) = e2EquivComplex.symm (Complex.exp ((θ t : ℂ) * Complex.I)) := by
      rw [← hθ.exp_eq ht, e2EquivComplex.symm_apply_apply]
    have hγeq : P (γ t) = ‖γ t‖ • S (θ t) := by
      change P (γ t) = ‖γ t‖ • P (e2EquivComplex.symm (Complex.exp ((θ t : ℂ) * Complex.I)))
      rw [← hunit_γ, unitDir_def, map_smul, smul_smul,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hθ.ne_zero ht)), one_smul]
    change e2EquivComplex (unitDir (P (γ t))) = Complex.exp ((α₀ (θ t) : ℂ) * Complex.I)
    rw [hγeq, unitDir_smul_pos (norm_pos_iff.mpr (hθ.ne_zero ht))]
    exact hα₀.exp_eq (Set.mem_univ (θ t))
  obtain ⟨k, hk⟩ := exists_int_eq_add_mul_two_pi_of_isAngleLiftOn_Ici hαθ hψ
  rw [Filter.tendsto_atTop_atTop] at htend ⊢
  intro B
  let M : ℝ := B + |(k : ℝ) * (2 * Real.pi)|
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn
    ((continuousOn_univ.mp hβ₀.continuousOn).continuousOn)
  obtain ⟨N, hN⟩ := htend (C + |(n : ℝ) * (2 * Real.pi)| + 1)
  refine ⟨max T N, fun t ht ↦ ?_⟩
  have htT : t ∈ Set.Ici T := (le_max_left T N).trans ht
  have htN : N ≤ t := (le_max_right T N).trans ht
  have hθ_big := hN t htN
  have hα_big : M < |α₀ (θ t)| := by
    by_contra hle
    push Not at hle
    have hmem : α₀ (θ t) ∈ Set.Icc (-M) M := abs_le.mp hle
    have hbd := hC (α₀ (θ t)) hmem
    rw [Real.norm_eq_abs, hβeq (θ t)] at hbd
    have htri1 : |θ t| - |(n : ℝ) * (2 * Real.pi)| ≤ |θ t + (n : ℝ) * (2 * Real.pi)| :=
      sub_le_iff_le_add.mpr (by
        have := abs_add_le (θ t + (n : ℝ) * (2 * Real.pi)) (-(n : ℝ) * (2 * Real.pi))
        simpa [add_sub_cancel_right] using this)
    linarith
  have hψ_eq := hk t htT
  have htri : |α₀ (θ t)| - |(k : ℝ) * (2 * Real.pi)| ≤ |ψ t| := by
    rw [hψ_eq]
    have := abs_add_le (α₀ (θ t) + (k : ℝ) * (2 * Real.pi)) (-(k : ℝ) * (2 * Real.pi))
    simpa [sub_le_iff_le_add, add_sub_cancel_right] using this
  dsimp [M] at hα_big
  linarith

end Papers.arxiv_2503_04109

end
