module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey G. Bobkov, Friedrich Götze, "On
   Subgradients of Convex Functions and Orlicz Pseudo-Norms for Vector-Valued Functions",
   arXiv:2512.00184 (v3), https://arxiv.org/abs/2512.00184. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import PaperLib.Analysis.Convex.DirectionalDerivative
public import TauCeti.Analysis.Convex.Subdifferential

import Mathlib.Analysis.Convex.Continuous
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.SubgradientImage

/-!
# Convex Cost Functions, Subdifferentials, and Legendre–Fenchel Duality

This module sets up the foundational definitions and Section 2 results for Sergey G. Bobkov and
Friedrich Götze, *On Subgradients of Convex Functions and Orlicz Pseudo-Norms for Vector-Valued
Functions* (`arXiv:2512.00184v3`).

## Main declarations

- `Papers.arxiv_2512_00184.subdiff`: the Euclidean subdifferential $\partial L(x)$ of a finite
  convex function $L : E \to \mathbb{R}$, built on `TauCeti.subdifferential (innerₗ E)`.
- `Papers.arxiv_2512_00184.legendre`: the Legendre–Fenchel conjugate $L^*(x)$ of $L : E \to
  \mathbb{R}$, built on `TauCeti.fenchelConjugate (innerₗ E)`.
- `Papers.arxiv_2512_00184.dirDeriv` and `Papers.arxiv_2512_00184.leftDirDeriv`: right and
  left directional derivatives $L'(x, \theta)$ and $-L'(x, -\theta)$ via `TauCeti.rightDirDeriv`
  and `TauCeti.leftDirDeriv`.
- `Papers.arxiv_2512_00184.IsRadialConvexCost`: standing assumptions for Sections 5–7 ($L : E \to
  \mathbb{R}$ convex, non-negative, $L(0) = 0$, $L(x) > 0$ for $x \neq 0$).
- `Papers.arxiv_2512_00184.IsExtConvexCost` and `Papers.arxiv_2512_00184.extLegendre`: standing
  assumptions and Legendre conjugate for Sections 8–11 ($L : E \to [0, \infty]$ lower
  semi-continuous, convex, $L(0) = 0$, $L(x) > 0$ for $x \neq 0$, finite near $0$).
- `Papers.arxiv_2512_00184.norm_le_of_mem_subdiff`,
  `Papers.arxiv_2512_00184.isGreatest_inner_subdiff_eq_dirDeriv`,
  `Papers.arxiv_2512_00184.prop_2_1_legendre_ne_top`,
  `Papers.arxiv_2512_00184.prop_2_1_fenchel_young_iff`,
  `Papers.arxiv_2512_00184.prop_2_1_legendre_sup_le`, and
  `Papers.arxiv_2512_00184.subdiff_duality_iff`: Proposition 2.1, norm/conjugate bounds on
  $\partial L(x)$, support-function representation of $L'(x, \theta)$, and subdifferential duality.

## Source correspondence

- `Orlicz-norms6-Revision2.tex`, Section 2 (lines 134–268):
  - Eq. (2.1)–(2.3): `subdiff`, `norm_le_of_mem_subdiff`, `dirDeriv`,
    `isGreatest_inner_subdiff_eq_dirDeriv`.
  - Eq. (2.4): `legendre`.
  - Proposition 2.1 (Eq. (2.5)–(2.6)): `prop_2_1_legendre_ne_top`, `prop_2_1_fenchel_young_iff`,
    `prop_2_1_legendre_sup_le`, `subdiff_duality_iff`.
- `Orlicz-norms6-Revision2.tex`, Sections 5 & 8 standing assumptions (lines 561–562, 1084–1085):
  - `IsRadialConvexCost`, `IsExtConvexCost`, `extLegendre`.
-/

public section

namespace Papers.arxiv_2512_00184

open Filter Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Subdifferentials, Directional Derivatives, and Legendre–Fenchel Conjugates -/

section CoreDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Euclidean subdifferential $\partial L(x) = \{y \in E : \forall z,\, L(z) \ge L(x) +
\langle y, z - x \rangle\}$ of a finite function $L : E \to \mathbb{R}$ at $x \in E$. -/
@[expose] noncomputable def subdiff (L : E → ℝ) (x : E) : Set E :=
  TauCeti.subdifferential (innerₗ E) (fun z ↦ (L z : EReal)) x

/-- Definitional unfolding of `subdiff`. -/
lemma subdiff_def (L : E → ℝ) (x : E) :
    subdiff L x = TauCeti.subdifferential (innerₗ E) (fun z ↦ (L z : EReal)) x :=
  rfl

/-- Membership in `subdiff L x` is characterized by the Euclidean subgradient inequality. -/
@[simp, grind =]
lemma mem_subdiff_iff {L : E → ℝ} {x y : E} :
    y ∈ subdiff L x ↔ ∀ z : E, L x + ⟪z - x, y⟫ ≤ L z :=
  TauCeti.mem_subdifferential_coe_iff (innerₗ E) L

/-- The Legendre–Fenchel conjugate $L^*(x) = \sup_{y \in E} [\langle x, y \rangle - L(y)]$ of a
finite function $L : E \to \mathbb{R}$, valued in `EReal`. -/
@[expose] noncomputable def legendre (L : E → ℝ) (x : E) : EReal :=
  TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (L z : EReal)) x

/-- Definitional unfolding of `legendre`. -/
lemma legendre_def (L : E → ℝ) (x : E) :
    legendre L x = TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (L z : EReal)) x :=
  rfl

/-- The right directional derivative $L'(x, \theta) = \inf_{\varepsilon > 0}
\frac{L(x + \varepsilon \theta) - L(x)}{\varepsilon}$. -/
@[expose] noncomputable def dirDeriv (L : E → ℝ) (x θ : E) : ℝ :=
  TauCeti.rightDirDeriv L x θ

/-- Definitional unfolding of `dirDeriv`. -/
lemma dirDeriv_def (L : E → ℝ) (x θ : E) :
    dirDeriv L x θ = TauCeti.rightDirDeriv L x θ :=
  rfl

/-- The left directional derivative $-L'(x, -\theta) = \lim_{\varepsilon \uparrow 0}
\frac{L(x + \varepsilon\theta) - L(x)}{\varepsilon}$ at $x$ along $\theta$. -/
@[expose] noncomputable def leftDirDeriv (L : E → ℝ) (x θ : E) : ℝ :=
  TauCeti.leftDirDeriv L x θ

/-- Definitional unfolding of `leftDirDeriv`. -/
lemma leftDirDeriv_def (L : E → ℝ) (x θ : E) :
    leftDirDeriv L x θ = TauCeti.leftDirDeriv L x θ :=
  rfl

/-- Standing assumptions on finite convex cost functions $L : E \to \mathbb{R}$ in Sections 5–7:
$L$ is convex on $E$, non-negative, vanishes at $0$, and is strictly positive off $0$. -/
@[expose] def IsRadialConvexCost (L : E → ℝ) : Prop :=
  ConvexOn ℝ univ L ∧ (∀ x : E, 0 ≤ L x) ∧ L 0 = 0 ∧ ∀ x : E, x ≠ 0 → 0 < L x

/-- Equivalence characterization of `IsRadialConvexCost`. -/
@[grind =]
lemma isRadialConvexCost_iff {L : E → ℝ} :
    IsRadialConvexCost L ↔
      ConvexOn ℝ univ L ∧ (∀ x : E, 0 ≤ L x) ∧ L 0 = 0 ∧ ∀ x : E, x ≠ 0 → 0 < L x :=
  Iff.rfl

/-- Standing assumptions on extended-nonnegative convex cost functions $L : E \to [0, \infty]$ in
Sections 8–11: $L$ is lower semi-continuous, convex, vanishes at $0$, is strictly positive off $0$,
and is finite in some open ball around $0$. -/
@[expose] def IsExtConvexCost (L : E → ℝ≥0∞) : Prop :=
  LowerSemicontinuous L ∧
    (∀ (x y : E) (a b : ℝ≥0), a + b = 1 → L (a • x + b • y) ≤ a * L x + b * L y) ∧
    L 0 = 0 ∧
    (∀ x : E, x ≠ 0 → 0 < L x) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ ball (0 : E) δ, L x < ∞

/-- Equivalence characterization of `IsExtConvexCost`. -/
@[grind =]
lemma isExtConvexCost_iff {L : E → ℝ≥0∞} :
    IsExtConvexCost L ↔
      LowerSemicontinuous L ∧
        (∀ (x y : E) (a b : ℝ≥0), a + b = 1 → L (a • x + b • y) ≤ a * L x + b * L y) ∧
        L 0 = 0 ∧
        (∀ x : E, x ≠ 0 → 0 < L x) ∧
        ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ ball (0 : E) δ, L x < ∞ :=
  Iff.rfl

/-- The extended-nonnegative Legendre–Fenchel conjugate $L^*(x) = \sup_{y \in E}
[\langle x, y \rangle - L(y)]$ of $L : E \to [0, \infty]$. -/
@[expose] noncomputable def extLegendre (L : E → ℝ≥0∞) (x : E) : ℝ≥0∞ :=
  ⨆ y : E, ENNReal.ofReal ⟪x, y⟫ - L y

/-- Definitional unfolding of `extLegendre`. -/
lemma extLegendre_def (L : E → ℝ≥0∞) (x : E) :
    extLegendre L x = ⨆ y : E, ENNReal.ofReal ⟪x, y⟫ - L y :=
  rfl

end CoreDefs

/-! ### 2. Properties of Subdifferentials and Proposition 2.1 -/

section Section2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Fenchel–Young inequality: $\langle x, y \rangle \le L(x) + L^*(y)$ for all $x, y \in E$. -/
lemma inner_le_add_legendre (L : E → ℝ) (x y : E) :
    (⟪x, y⟫ : EReal) ≤ (L x : EReal) + legendre L y := by
  have hsub : ((⟪x, y⟫ - L x : ℝ) : EReal) ≤ legendre L y :=
    TauCeti.sub_le_fenchelConjugate (innerₗ E) (fun z ↦ (L z : EReal)) x y
  have hadd : (L x : EReal) + ((⟪x, y⟫ - L x : ℝ) : EReal) ≤ (L x : EReal) + legendre L y :=
    add_le_add_right hsub (L x : EReal)
  rw [← EReal.coe_add, add_sub_cancel] at hadd
  exact hadd

/-- The subdifferential $\partial L(x)$ is convex. -/
lemma subdiff_convex (L : E → ℝ) (x : E) : Convex ℝ (subdiff L x) :=
  TauCeti.convex_subdifferential (innerₗ E) (fun z ↦ (L z : EReal)) x

/-- The subdifferential $\partial L(x)$ is closed. -/
lemma subdiff_isClosed (L : E → ℝ) (x : E) : IsClosed (subdiff L x) := by
  refine TauCeti.isClosed_subdifferential (innerₗ E) (fun z ↦ ?_) (fun z ↦ (L z : EReal)) x
  exact (continuous_const.inner continuous_id : Continuous fun t : E ↦ ⟪z, t⟫)

/-- Bridge between Euclidean subdifferentials `subdiff L x` and `StrongDual` subdifferentials via
`InnerProductSpace.toDual ℝ E`. -/
lemma mem_subdiff_iff_toDual_mem [CompleteSpace E] (L : E → ℝ) (x y : E) :
    y ∈ subdiff L x ↔
      InnerProductSpace.toDual ℝ E y ∈
        TauCeti.subdifferential (topDualPairing ℝ E).flip (fun z ↦ (L z : EReal)) x := by
  simp only [mem_subdiff_iff, TauCeti.mem_subdifferential_coe_iff, LinearMap.flip_apply,
    topDualPairing_apply, InnerProductSpace.toDual_apply_apply, real_inner_comm]

/-- On a finite-dimensional real inner product space, every convex function $L : E \to \mathbb{R}$
is continuous everywhere. -/
lemma continuous_of_convexOn_univ [FiniteDimensional ℝ E] {L : E → ℝ}
    (hL : ConvexOn ℝ univ L) : Continuous L := by
  rw [continuousOn_univ.symm]
  simpa using hL.continuousOn_interior

/-- On a finite-dimensional real inner product space, $\partial L(x)$ is nonempty at every
$x \in E$. -/
lemma subdiff_nonempty [FiniteDimensional ℝ E] {L : E → ℝ} (hL : ConvexOn ℝ univ L) (x : E) :
    (subdiff L x).Nonempty := by
  have hcont := (continuous_of_convexOn_univ hL).continuousAt (x := x)
  have hne : (TauCeti.subdifferential (topDualPairing ℝ E).flip
      (fun z ↦ if z ∈ (univ : Set E) then (L z : EReal) else ⊤) x).Nonempty :=
    TauCeti.nonempty_subdifferential_ite hL (by simp) hcont
  obtain ⟨ℓ, hℓ⟩ := hne
  refine ⟨(InnerProductSpace.toDual ℝ E).symm ℓ, (mem_subdiff_iff_toDual_mem L x _).2 ?_⟩
  simpa using hℓ

/-- **Norm bound (2.2) on subgradients**: if $y \in \partial L(x)$ and $r > 0$, then
$\|y\| \le \frac{1}{r} \sup_{\|h\| \le r} (L(x + h) - L(x))$. -/
theorem norm_le_of_mem_subdiff [FiniteDimensional ℝ E] {L : E → ℝ} (hL : ConvexOn ℝ univ L)
    {x y : E} (hy : y ∈ subdiff L x) {r : ℝ} (hr : 0 < r) :
    ‖y‖ ≤ (1 / r) * sSup ((fun h : E ↦ L (x + h) - L x) '' closedBall 0 r) := by
  have hcont : Continuous L := continuous_of_convexOn_univ hL
  have hbdd : BddAbove ((fun h : E ↦ L (x + h) - L x) '' closedBall 0 r) :=
    ((isCompact_closedBall (0 : E) r).image (by fun_prop)).bddAbove
  rcases (norm_nonneg y).eq_or_lt with hy0 | hy_pos
  · have hmem0 : (0 : ℝ) ∈ (fun h : E ↦ L (x + h) - L x) '' closedBall 0 r :=
      ⟨0, mem_closedBall_self hr.le, by simp⟩
    have hsup0 : 0 ≤ sSup ((fun h : E ↦ L (x + h) - L x) '' closedBall 0 r) := le_csSup hbdd hmem0
    rw [← hy0]
    positivity
  · set h₀ : E := (r / ‖y‖) • y
    have hh₀_mem : h₀ ∈ closedBall (0 : E) r := by
      simp [h₀, dist_eq_norm, norm_smul, hy_pos.ne', abs_of_nonneg hr.le]
    have hsub := (mem_subdiff_iff.1 hy) (x + h₀)
    have hinner : ⟪x + h₀ - x, y⟫ = r * ‖y‖ := by
      simp only [h₀, add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp
    have hle_sup : L (x + h₀) - L x ≤ sSup ((fun h : E ↦ L (x + h) - L x) '' closedBall 0 r) :=
      le_csSup hbdd ⟨h₀, hh₀_mem, rfl⟩
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hr, mul_comm]
    linarith

/-- The subdifferential $\partial L(x)$ is compact on a finite-dimensional real inner product
space. -/
lemma subdiff_isCompact [FiniteDimensional ℝ E] {L : E → ℝ} (hL : ConvexOn ℝ univ L) (x : E) :
    IsCompact (subdiff L x) := by
  set M := sSup ((fun h : E ↦ L (x + h) - L x) '' closedBall 0 1)
  have hsub_ball : subdiff L x ⊆ closedBall (0 : E) M := by
    intro y hy
    rw [mem_closedBall, dist_zero_right]
    simpa using norm_le_of_mem_subdiff hL hy zero_lt_one
  exact (isCompact_closedBall (0 : E) M).of_isClosed_subset (subdiff_isClosed L x) hsub_ball

/-- **Moreau–Rockafellar support-function formula**: for any $x, \theta \in E$, the
directional derivative $L'(x, \theta)$ is the maximum of $\langle y, \theta \rangle$ over
$y \in \partial L(x)$. -/
theorem isGreatest_inner_subdiff_eq_dirDeriv [FiniteDimensional ℝ E] {L : E → ℝ}
    (hL : ConvexOn ℝ univ L) (x θ : E) :
    IsGreatest ((fun y : E ↦ ⟪y, θ⟫) '' subdiff L x) (dirDeriv L x θ) := by
  have hcont := (continuous_of_convexOn_univ hL).continuousAt (x := x)
  have hg := TauCeti.isGreatest_eval_subdifferential_coe hL hcont θ
  have himg : ((fun ℓ : StrongDual ℝ E ↦ ℓ θ) ''
      TauCeti.subdifferential (topDualPairing ℝ E).flip (fun z ↦ (L z : EReal)) x) =
      ((fun y : E ↦ ⟪y, θ⟫) '' subdiff L x) := by
    ext r
    simp only [mem_image]
    constructor
    · rintro ⟨ℓ, hℓ, rfl⟩
      refine ⟨(InnerProductSpace.toDual ℝ E).symm ℓ, ?_, ?_⟩
      · rw [mem_subdiff_iff_toDual_mem, LinearIsometryEquiv.apply_symm_apply]
        exact hℓ
      · simp
    · rintro ⟨y, hy, rfl⟩
      exact ⟨InnerProductSpace.toDual ℝ E y, (mem_subdiff_iff_toDual_mem L x y).1 hy, by simp⟩
  rw [← himg]
  exact hg

/-- **Proposition 2.1 (finiteness)**: if $y \in \partial L(x)$, then $L^*(y)$ is finite. -/
theorem prop_2_1_legendre_ne_top {L : E → ℝ} {x y : E} (hy : y ∈ subdiff L x) :
    legendre L y ≠ ⊤ :=
  TauCeti.fenchelConjugate_ne_top_of_mem_subdifferential (innerₗ E) hy

/-- **Proposition 2.1 (Fenchel–Young equality characterization)**:
$\langle x, y \rangle = L(x) + L^*(y) \iff y \in \partial L(x)$. -/
theorem prop_2_1_fenchel_young_iff (L : E → ℝ) (x y : E) :
    (L x : EReal) + legendre L y = (⟪x, y⟫ : EReal) ↔ y ∈ subdiff L x := by
  rw [legendre_def, subdiff_def]
  exact (@TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq
    E E _ _ _ _ (innerₗ E) (fun z ↦ (L z : EReal)) x y).symm

/-- Real-valued form of Proposition 2.1 when $y \in \partial L(x)$:
$L(x) + (L^*(y)).\mathrm{toReal} = \langle x, y \rangle$. -/
theorem prop_2_1_toReal_add_eq {L : E → ℝ} {x y : E} (hy : y ∈ subdiff L x) :
    L x + (legendre L y).toReal = ⟪x, y⟫ := by
  rw [legendre_def]
  exact TauCeti.toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential (innerₗ E) hy

/-- **Proposition 2.1 (conjugate bound on subdifferential)**: for any $r > 0$,
$\sup_{y \in \partial L(x)} (L^*(y)).\mathrm{toReal} \le \frac{\|x\|}{r}
\sup_{\|h\| \le r} (L(x + h) - L(x)) - L(x)$. -/
theorem prop_2_1_legendre_sup_le [FiniteDimensional ℝ E] {L : E → ℝ} (hL : ConvexOn ℝ univ L)
    (x : E) {r : ℝ} (hr : 0 < r) :
    sSup ((fun y : E ↦ (legendre L y).toReal) '' subdiff L x) ≤
      (‖x‖ / r) * sSup ((fun h : E ↦ L (x + h) - L x) '' closedBall 0 r) - L x := by
  have hne : ((fun y : E ↦ (legendre L y).toReal) '' subdiff L x).Nonempty :=
    (subdiff_nonempty hL x).image _
  refine csSup_le hne ?_
  rintro _ ⟨y, hy, rfl⟩
  have heq := prop_2_1_toReal_add_eq hy
  have hinner : ⟪x, y⟫ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
  have hynorm := norm_le_of_mem_subdiff hL hy hr
  have hmul : ‖x‖ * ‖y‖ ≤
      (‖x‖ / r) * sSup ((fun h : E ↦ L (x + h) - L x) '' closedBall 0 r) := by
    calc ‖x‖ * ‖y‖ ≤
          ‖x‖ * ((1 / r) * sSup ((fun h : E ↦ L (x + h) - L x) '' closedBall 0 r)) :=
          mul_le_mul_of_nonneg_left hynorm (norm_nonneg x)
      _ = (‖x‖ / r) * sSup ((fun h : E ↦ L (x + h) - L x) '' closedBall 0 r) := by ring
  linarith

/-- **Subdifferential duality** (line 263): for convex $L : E \to \mathbb{R}$,
$y \in \partial L(x) \iff x \in \partial L^*(y)$. -/
theorem subdiff_duality_iff [FiniteDimensional ℝ E] {L : E → ℝ} (hL : ConvexOn ℝ univ L)
    (x y : E) :
    y ∈ subdiff L x ↔
      x ∈ TauCeti.subdifferential (innerₗ E).flip (legendre L) y := by
  have hleg : legendre L = TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (L z : EReal)) := rfl
  rw [subdiff_def, hleg]
  refine ⟨fun hy ↦
      TauCeti.mem_subdifferential_fenchelConjugate_of_mem_subdifferential (innerₗ E) hy,
    fun hx ↦ ?_⟩
  have hbic : TauCeti.fenchelConjugate (innerₗ E).flip
      (TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (L z : EReal))) x = (L x : EReal) := by
    refine congrFun (TauCeti.fenchelConjugate_flip_fenchelConjugate_eq (B := innerₗ E)
      ?_ ?_ ?_ ?_) x
    · intro ℓ
      refine ⟨(InnerProductSpace.toDual ℝ E).symm ℓ, fun z ↦ ?_⟩
      rw [innerₗ_apply_apply, real_inner_comm]
      exact InnerProductSpace.toDual_symm_apply
    · have hepi :
          {p : E × ℝ | ((L p.1 : EReal) ≤ (p.2 : EReal))} = {p : E × ℝ | L p.1 ≤ p.2} := by
        ext p; simp
      rw [hepi]
      simpa using hL.convex_epigraph
    · exact continuous_coe_real_ereal.comp_lowerSemicontinuous
        (continuous_of_convexOn_univ hL).lowerSemicontinuous
        (fun _ _ h ↦ EReal.coe_le_coe_iff.mpr h)
    · intro z; exact EReal.coe_ne_bot _
  exact (TauCeti.mem_subdifferential_fenchelConjugate_iff (innerₗ E) hbic).1 hx

end Section2

end Papers.arxiv_2512_00184
