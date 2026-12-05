module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jintao Yu, Hongjin He, "A Triple-Bregman
   Balanced Primal-Dual Algorithm for Saddle Point Problems", arXiv:2506.07117 (v1),
   https://arxiv.org/abs/2506.07117. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2506.07117/README.md.
-/

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.FirstOrder.RelativeStrongConvexity
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Order.SaddlePoint

/-!
# Section 2 Preliminaries, Bregman Proximity Operators, and Saddle-Point Gap Functions

This module formalizes Section 2 (`\label{Sec2}`) of Jintao Yu and Hongjin He, *"A Triple-Bregman
Balanced Primal-Dual Algorithm for Saddle Point Problems"* (`arXiv:2506.07117v1`), under standard
Lean axioms. Weighted operator norms (`ContinuousLinearMap.weightedNorm`) are imported from
`PaperLib.Analysis.InnerProductSpace.WeightedProjection`, and extended-real effective domains /
subdifferentials reuse `TauCeti.Analysis.Convex.{EffectiveDomain,Subdifferential}`.

## Main declarations

- `Papers.«arxiv-2506.07117».strongConvexOn_setOf_ne_top_iff`: equivalence between extended-real
  `ϱ`-strong convexity on the canonical effective domain `{x | f x ≠ ⊤}` and `StrongConvexOn` of
  `(f ·).toReal`.
- `Papers.«arxiv-2506.07117».bregmanDivergence_add_symm_gradient`,
  `Papers.«arxiv-2506.07117».bregmanDivergence_three_point_gradient`: Riesz-gradient two-point and
  three-point Bregman distance identities.
- `Papers.«arxiv-2506.07117».nonsmoothBregmanProx_inv_gradient_variational`,
  `Papers.«arxiv-2506.07117».nonsmoothBregmanProx_inv_three_point`: `1 / λ` constrained Bregman
  proximity variational and three-point inequalities on `Optimization.nonsmoothBregmanProx`.
- `Papers.«arxiv-2506.07117».saddleLagrangian`, `Papers.«arxiv-2506.07117».primalGap`,
  `Papers.«arxiv-2506.07117».dualGap`, `Papers.«arxiv-2506.07117».primalDualGap`,
  `Papers.«arxiv-2506.07117».isSaddlePointOn_saddleLagrangian_iff_gaps_nonneg`,
  `Papers.«arxiv-2506.07117».primalDualGap_nonneg_of_isSaddlePointOn`,
  `Papers.«arxiv-2506.07117».convexOn_primalGap`, `Papers.«arxiv-2506.07117».convexOn_dualGap`,
  `Papers.«arxiv-2506.07117».convexOn_primalDualGap`: bilinearly coupled saddle-point Lagrangian,
  optimality characterization on `IsSaddlePointOn`, and partial/primal-dual gap convexity.

## Source correspondence

Read against `TBDA_0605.tex` (`arXiv:2506.07117v1`):
- `\eqref{sdp}` (`TBDA_0605.tex:135–138`): `saddleLagrangian`.
- `TBDA_0605.tex:175`: `ContinuousLinearMap.weightedNorm` (used in `SpecialCases.lean`).
- Definition 2.1 (`\label{def:lsc}`, `TBDA_0605.tex:178–191`): `TauCeti.IsProper`,
  `TauCeti.subdifferential`, `strongConvexOn_setOf_ne_top_iff`.
- Proposition 2.2 (`TBDA_0605.tex:199–205`): `bregmanDivergence_add_symm_gradient`,
  `bregmanDivergence_three_point_gradient`.
- Definition 2.3 (`\label{def:RSC}`, `TBDA_0605.tex:209–231`):
  `Optimization.IsRelativelyStronglyConvexOn`, `Optimization.nonsmoothBregmanProx`,
  `nonsmoothBregmanProx_inv_gradient_variational`, `nonsmoothBregmanProx_inv_three_point`.
- `\eqref{KKT}` (`TBDA_0605.tex:239–255`): `primalGap`, `dualGap`, `primalDualGap`,
  `isSaddlePointOn_saddleLagrangian_iff_gaps_nonneg`, `primalDualGap_nonneg_of_isSaddlePointOn`,
  `convexOn_primalGap`, `convexOn_dualGap`, `convexOn_primalDualGap`.
-/

public section

open Filter Set Optimization
open scoped Gradient InnerProductSpace Topology

namespace Papers.arxiv_2506_07117

/-! ### Section 2: Extended-real strong convexity and Bregman proximity inequalities -/

section StrongConvexEffectiveDom

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Bridge between `ϱ`-strong convexity of an extended-real proper functional `f : E → EReal` on
the canonical effective domain `{x | f x ≠ ⊤}` and `StrongConvexOn` of `(f ·).toReal`. -/
theorem strongConvexOn_setOf_ne_top_iff {f : E → EReal} (hf : TauCeti.IsProper f) {ρ : ℝ} :
    StrongConvexOn {x : E | f x ≠ ⊤} ρ (fun x ↦ (f x).toReal) ↔
      Convex ℝ {x : E | f x ≠ ⊤} ∧
        ∀ x ∈ {x : E | f x ≠ ⊤}, ∀ y ∈ {x : E | f x ≠ ⊤}, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
          f (t • x + (1 - t) • y) ≤
            ((t * (f x).toReal + (1 - t) * (f y).toReal -
              ρ / 2 * t * (1 - t) * ‖x - y‖ ^ 2 : ℝ) : EReal) := by
  constructor
  · intro hsc
    refine ⟨hsc.1, ?_⟩
    intro x hx y hy t ht
    have hmem : t • x + (1 - t) • y ∈ {x : E | f x ≠ ⊤} :=
      hsc.1 hx hy ht.1.le (sub_nonneg.mpr ht.2.le) (add_sub_cancel t 1)
    have h1 := hsc.2 hx hy ht.1.le (sub_nonneg.mpr ht.2.le) (add_sub_cancel t 1)
    simp only [smul_eq_mul] at h1
    have hphi : t * (1 - t) * (ρ / 2 * ‖x - y‖ ^ 2) = ρ / 2 * t * (1 - t) * ‖x - y‖ ^ 2 := by
      ring
    have hreal : (f (t • x + (1 - t) • y)).toReal ≤
        t * (f x).toReal + (1 - t) * (f y).toReal - ρ / 2 * t * (1 - t) * ‖x - y‖ ^ 2 := by
      linarith
    have hcoe : (((f (t • x + (1 - t) • y)).toReal : ℝ) : EReal) = f (t • x + (1 - t) • y) :=
      EReal.coe_toReal hmem (hf.ne_bot _)
    rw [← hcoe, EReal.coe_le_coe_iff]
    exact hreal
  · rintro ⟨hcvx, hineq⟩
    refine ⟨hcvx, ?_⟩
    intro x hx y hy a b ha hb hab
    have hb_eq : b = 1 - a := by linarith
    subst hb_eq
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp
    · rcases eq_or_lt_of_le hb with ha1 | hb_pos
      · have ha_one : a = 1 := by linarith
        subst ha_one
        simp
      · have ha_lt_one : a < 1 := by linarith
        have hmem : a • x + (1 - a) • y ∈ {x : E | f x ≠ ⊤} :=
          hcvx hx hy ha_pos.le hb_pos.le (add_sub_cancel a 1)
        have hstep := hineq x hx y hy a ⟨ha_pos, ha_lt_one⟩
        have hcoe : (((f (a • x + (1 - a) • y)).toReal : ℝ) : EReal) =
            f (a • x + (1 - a) • y) :=
          EReal.coe_toReal hmem (hf.ne_bot _)
        rw [← hcoe, EReal.coe_le_coe_iff] at hstep
        simp only [smul_eq_mul]
        have hphi : a * (1 - a) * (ρ / 2 * ‖x - y‖ ^ 2) =
            ρ / 2 * a * (1 - a) * ‖x - y‖ ^ 2 := by
          ring
        linarith

end StrongConvexEffectiveDom

/-! ### Bregman gradient identities and proximity operator -/

section BregmanProximalInv

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Three-point Bregman inequality for `xStar = nonsmoothBregmanProx X f φ (1 / lam) a`:
`f xStar - f x ≤ (1 / lam) * (D_φ(x, a) - D_φ(x, xStar) - D_φ(xStar, a))` for all `x ∈ X`. -/
theorem nonsmoothBregmanProx_inv_three_point {X : Set H} (hX : Convex ℝ X) {f φ : H → ℝ} {lam : ℝ}
    {a x : H} (hex : ∃ z ∈ X, IsMinOn (nonsmoothBregmanProxObj f φ (1 / lam) a) X z)
    (hf : ConvexOn ℝ X f)
    (hφ : DifferentiableAt ℝ φ (nonsmoothBregmanProx X f φ (1 / lam) a)) (hx : x ∈ X) :
    f (nonsmoothBregmanProx X f φ (1 / lam) a) - f x ≤
      (1 / lam) * (bregmanDivergence φ x a -
        bregmanDivergence φ x (nonsmoothBregmanProx X f φ (1 / lam) a) -
        bregmanDivergence φ (nonsmoothBregmanProx X f φ (1 / lam) a) a) := by
  have hxStar_mem : nonsmoothBregmanProx X f φ (1 / lam) a ∈ X :=
    nonsmoothBregmanProx_mem_of_exists hex
  have hxStar_min :
      IsMinOn (nonsmoothBregmanProxObj f φ (1 / lam) a) X
        (nonsmoothBregmanProx X f φ (1 / lam) a) :=
    isMinOn_nonsmoothBregmanProx_of_exists hex
  have hcvx0 : ConvexOn ℝ X (fun z ↦ f z - 0 * φ z) := by simpa using hf
  have h3 := nonsmoothBregmanProxObj_three_point_le hX hxStar_mem hx hxStar_min hcvx0 hφ hφ
  simpa using h3

end BregmanProximalInv

section BregmanGradientProps

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Symmetrized Bregman identity in Riesz-gradient form:
`D_φ(a, b) + D_φ(b, a) = ⟪∇ φ a - ∇ φ b, a - b⟫_ℝ`. -/
theorem bregmanDivergence_add_symm_gradient (φ : H → ℝ) (a b : H) :
    bregmanDivergence φ a b + bregmanDivergence φ b a = ⟪∇ φ a - ∇ φ b, a - b⟫_ℝ := by
  rw [bregmanDivergence_add_symm, sub_apply, ← inner_gradient_left,
    ← inner_gradient_left, inner_sub_left]

/-- Three-point Bregman identity in Riesz-gradient form:
`D_φ(x, a) - D_φ(x, b) - D_φ(b, a) = ⟪∇ φ b - ∇ φ a, x - b⟫_ℝ`. -/
theorem bregmanDivergence_three_point_gradient (φ : H → ℝ) (x a b : H) :
    bregmanDivergence φ x a - bregmanDivergence φ x b - bregmanDivergence φ b a =
      ⟪∇ φ b - ∇ φ a, x - b⟫_ℝ := by
  have h3 := bregmanDivergence_three_point φ x b a
  rw [sub_apply, ← inner_gradient_left, ← inner_gradient_left,
    ← inner_sub_left] at h3
  linarith

/-- First-order variational inequality for `xStar = nonsmoothBregmanProx X f φ (1 / lam) a`:
`f xStar - f x ≤ (1 / lam) * ⟪∇ φ xStar - ∇ φ a, x - xStar⟫_ℝ` for all `x ∈ X`. -/
theorem nonsmoothBregmanProx_inv_gradient_variational {X : Set H} (hX : Convex ℝ X) {f φ : H → ℝ}
    {lam : ℝ} {a x : H} (hex : ∃ z ∈ X, IsMinOn (nonsmoothBregmanProxObj f φ (1 / lam) a) X z)
    (hf : ConvexOn ℝ X f)
    (hφ : DifferentiableAt ℝ φ (nonsmoothBregmanProx X f φ (1 / lam) a)) (hx : x ∈ X) :
    f (nonsmoothBregmanProx X f φ (1 / lam) a) - f x ≤
      (1 / lam) * ⟪∇ φ (nonsmoothBregmanProx X f φ (1 / lam) a) - ∇ φ a,
        x - nonsmoothBregmanProx X f φ (1 / lam) a⟫_ℝ := by
  have hxStar_mem : nonsmoothBregmanProx X f φ (1 / lam) a ∈ X :=
    nonsmoothBregmanProx_mem_of_exists hex
  have hxStar_min :
      IsMinOn (nonsmoothBregmanProxObj f φ (1 / lam) a) X
        (nonsmoothBregmanProx X f φ (1 / lam) a) :=
    isMinOn_nonsmoothBregmanProx_of_exists hex
  have hcvx0 : ConvexOn ℝ X (fun z ↦ f z - 0 * φ z) := by simpa using hf
  have hvar := nonsmoothBregmanProxObj_gradient_variational_le hX hxStar_mem hx hxStar_min hcvx0
    hφ hφ
  rw [zero_mul, add_zero, inner_smul_left, RCLike.conj_to_real] at hvar
  exact hvar

end BregmanGradientProps

/-! ### Saddle-point Lagrangian and primal-dual gap functions -/

section SaddleLagrangianAndDualGap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The bilinearly coupled convex-concave Lagrangian `L(x, y) := f x + ⟪A x, y⟫_ℝ - g y`. -/
def saddleLagrangian (f : E → ℝ) (g : F → ℝ) (A : E →L[ℝ] F) (x : E) (y : F) : ℝ :=
  f x + ⟪A x, y⟫_ℝ - g y

theorem saddleLagrangian_def (f : E → ℝ) (g : F → ℝ) (A : E →L[ℝ] F) :
    saddleLagrangian f g A = fun x y ↦ f x + ⟪A x, y⟫_ℝ - g y := by
  rfl

@[simp, grind =]
theorem saddleLagrangian_apply (f : E → ℝ) (g : F → ℝ) (A : E →L[ℝ] F) (x : E) (y : F) :
    saddleLagrangian f g A x y = f x + ⟪A x, y⟫_ℝ - g y := by
  rfl

/-- Partial dual gap `D(y) := g y - g yHat + ⟪y - yHat, -(A xHat)⟫_ℝ` relative to `(xHat, yHat)`.
-/
def dualGap (g : F → ℝ) (A : E →L[ℝ] F) (xHat : E) (yHat : F) (y : F) : ℝ :=
  g y - g yHat + ⟪y - yHat, -(A xHat)⟫_ℝ

theorem dualGap_def (g : F → ℝ) (A : E →L[ℝ] F) (xHat : E) (yHat : F) :
    dualGap g A xHat yHat = fun y ↦ g y - g yHat + ⟪y - yHat, -(A xHat)⟫_ℝ := by
  rfl

@[simp, grind =]
theorem dualGap_apply (g : F → ℝ) (A : E →L[ℝ] F) (xHat : E) (yHat : F) (y : F) :
    dualGap g A xHat yHat y = g y - g yHat + ⟪y - yHat, -(A xHat)⟫_ℝ := by
  rfl

/-- Evaluating `dualGap` at the reference point `yHat` yields `0`. -/
@[grind =]
theorem dualGap_self (g : F → ℝ) (A : E →L[ℝ] F) (xHat : E) (yHat : F) :
    dualGap g A xHat yHat yHat = 0 := by
  simp [dualGap]

/-- Identity `D(y) = L(xHat, yHat) - L(xHat, y)`. -/
theorem dualGap_eq_saddleLagrangian_sub (f : E → ℝ) (g : F → ℝ) (A : E →L[ℝ] F)
    (xHat : E) (yHat : F) (y : F) :
    dualGap g A xHat yHat y =
      saddleLagrangian f g A xHat yHat - saddleLagrangian f g A xHat y := by
  rw [dualGap_apply, saddleLagrangian_apply, saddleLagrangian_apply, inner_neg_right,
    inner_sub_left, real_inner_comm (y : F), real_inner_comm (yHat : F)]
  ring

/-- Convexity of `dualGap` on `Y` when `g` is convex on `Y`. -/
theorem convexOn_dualGap {Y : Set F} {g : F → ℝ} (hg : ConvexOn ℝ Y g) (A : E →L[ℝ] F)
    (xHat : E) (yHat : F) :
    ConvexOn ℝ Y (dualGap g A xHat yHat) := by
  have hlin : ConvexOn ℝ Y (fun y : F ↦ -g yHat + ⟪y - yHat, -(A xHat)⟫_ℝ) := by
    refine ⟨hg.1, ?_⟩
    intro u _ v _ a b _ _ hab
    have hsub : a • u + b • v - yHat = a • (u - yHat) + b • (v - yHat) := by
      calc
        a • u + b • v - yHat = a • u + b • v - (a + b) • yHat := by rw [hab, one_smul]
        _ = a • (u - yHat) + b • (v - yHat) := by rw [add_smul, smul_sub, smul_sub]; abel
    simp only [smul_eq_mul]
    rw [hsub, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
      RCLike.conj_to_real]
    have : (-g yHat) = a * (-g yHat) + b * (-g yHat) := by rw [← add_mul, hab, one_mul]
    linarith
  refine (hg.add hlin).congr ?_
  intro y _
  simp only [Pi.add_apply, dualGap_apply]
  ring

end SaddleLagrangianAndDualGap

section PrimalAndPrimalDualGap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Partial primal gap `P(x) := f x - f xHat + ⟪x - xHat, A.adjoint yHat⟫_ℝ` relative to a
reference pair `(xHat, yHat)`. -/
noncomputable def primalGap (f : E → ℝ) (A : E →L[ℝ] F) (xHat : E) (yHat : F) (x : E) : ℝ :=
  f x - f xHat + ⟪x - xHat, A.adjoint yHat⟫_ℝ

theorem primalGap_def (f : E → ℝ) (A : E →L[ℝ] F) (xHat : E) (yHat : F) :
    primalGap f A xHat yHat = fun x ↦ f x - f xHat + ⟪x - xHat, A.adjoint yHat⟫_ℝ := by
  rfl

@[simp, grind =]
theorem primalGap_apply (f : E → ℝ) (A : E →L[ℝ] F) (xHat : E) (yHat : F) (x : E) :
    primalGap f A xHat yHat x = f x - f xHat + ⟪x - xHat, A.adjoint yHat⟫_ℝ := by
  rfl

/-- Evaluating `primalGap` at the reference point `xHat` yields `0`. -/
@[grind =]
theorem primalGap_self (f : E → ℝ) (A : E →L[ℝ] F) (xHat : E) (yHat : F) :
    primalGap f A xHat yHat xHat = 0 := by
  simp [primalGap]

/-- Primal-dual gap `G(x, y) := P(x) + D(y)` relative to `(xHat, yHat)`. -/
noncomputable def primalDualGap (f : E → ℝ) (g : F → ℝ) (A : E →L[ℝ] F) (xHat : E) (yHat : F)
    (x : E) (y : F) : ℝ :=
  primalGap f A xHat yHat x + dualGap g A xHat yHat y

theorem primalDualGap_def (f : E → ℝ) (g : F → ℝ) (A : E →L[ℝ] F) (xHat : E) (yHat : F) :
    primalDualGap f g A xHat yHat =
      fun x y ↦ primalGap f A xHat yHat x + dualGap g A xHat yHat y := by
  rfl

@[simp, grind =]
theorem primalDualGap_apply (f : E → ℝ) (g : F → ℝ) (A : E →L[ℝ] F) (xHat : E) (yHat : F)
    (x : E) (y : F) :
    primalDualGap f g A xHat yHat x y = primalGap f A xHat yHat x + dualGap g A xHat yHat y := by
  rfl

/-- Evaluating `primalDualGap` at `(xHat, yHat)` yields `0`. -/
@[grind =]
theorem primalDualGap_self (f : E → ℝ) (g : F → ℝ) (A : E →L[ℝ] F) (xHat : E) (yHat : F) :
    primalDualGap f g A xHat yHat xHat yHat = 0 := by
  simp [primalDualGap]

/-- Identity `P(x) = L(x, yHat) - L(xHat, yHat)`. -/
theorem primalGap_eq_saddleLagrangian_sub (f : E → ℝ) (g : F → ℝ) (A : E →L[ℝ] F)
    (xHat : E) (yHat : F) (x : E) :
    primalGap f A xHat yHat x =
      saddleLagrangian f g A x yHat - saddleLagrangian f g A xHat yHat := by
  rw [primalGap_apply, saddleLagrangian_apply, saddleLagrangian_apply,
    ContinuousLinearMap.adjoint_inner_right, map_sub, inner_sub_left]
  ring

/-- Identity `G(x, y) = L(x, yHat) - L(xHat, y)`. -/
theorem primalDualGap_eq_saddleLagrangian_sub (f : E → ℝ) (g : F → ℝ) (A : E →L[ℝ] F)
    (xHat : E) (yHat : F) (x : E) (y : F) :
    primalDualGap f g A xHat yHat x y =
      saddleLagrangian f g A x yHat - saddleLagrangian f g A xHat y := by
  rw [primalDualGap_apply, primalGap_eq_saddleLagrangian_sub f g A,
    dualGap_eq_saddleLagrangian_sub f g A]
  ring

/-- Optimality characterization: for `xHat ∈ X` and `yHat ∈ Y`, `(xHat, yHat)` is a saddle point of
`saddleLagrangian f g A` on `X × Y` if and only if `0 ≤ P(x)` for all `x ∈ X` and `0 ≤ D(y)` for
all `y ∈ Y`. -/
theorem isSaddlePointOn_saddleLagrangian_iff_gaps_nonneg {X : Set E} {Y : Set F}
    {f : E → ℝ} {g : F → ℝ} {A : E →L[ℝ] F} {xHat : E} {yHat : F}
    (hxHat : xHat ∈ X) (hyHat : yHat ∈ Y) :
    IsSaddlePointOn X Y (saddleLagrangian f g A) xHat yHat ↔
      (∀ x ∈ X, 0 ≤ primalGap f A xHat yHat x) ∧ (∀ y ∈ Y, 0 ≤ dualGap g A xHat yHat y) := by
  constructor
  · intro hsad
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · rw [primalGap_eq_saddleLagrangian_sub f g A]
      exact sub_nonneg.mpr (hsad x hx yHat hyHat)
    · rw [dualGap_eq_saddleLagrangian_sub f g A]
      exact sub_nonneg.mpr (hsad xHat hxHat y hy)
  · rintro ⟨hP, hD⟩ x hx y hy
    have h1 := hP x hx
    have h2 := hD y hy
    rw [primalGap_eq_saddleLagrangian_sub f g A] at h1
    rw [dualGap_eq_saddleLagrangian_sub f g A] at h2
    linarith

/-- Nonnegativity of `primalDualGap` on `X × Y` at a saddle point `(xHat, yHat) ∈ X × Y`. -/
theorem primalDualGap_nonneg_of_isSaddlePointOn {X : Set E} {Y : Set F}
    {f : E → ℝ} {g : F → ℝ} {A : E →L[ℝ] F} {xHat x : E} {yHat y : F}
    (hxHat : xHat ∈ X) (hyHat : yHat ∈ Y)
    (hsad : IsSaddlePointOn X Y (saddleLagrangian f g A) xHat yHat) (hx : x ∈ X) (hy : y ∈ Y) :
    0 ≤ primalDualGap f g A xHat yHat x y := by
  obtain ⟨hP, hD⟩ := (isSaddlePointOn_saddleLagrangian_iff_gaps_nonneg hxHat hyHat).mp hsad
  exact add_nonneg (hP x hx) (hD y hy)

/-- Convexity of `primalGap` on `X` when `f` is convex on `X`. -/
theorem convexOn_primalGap {X : Set E} {f : E → ℝ} (hf : ConvexOn ℝ X f) (A : E →L[ℝ] F)
    (xHat : E) (yHat : F) :
    ConvexOn ℝ X (primalGap f A xHat yHat) := by
  have hlin : ConvexOn ℝ X (fun x : E ↦ -f xHat + ⟪x - xHat, A.adjoint yHat⟫_ℝ) := by
    refine ⟨hf.1, ?_⟩
    intro x _ z _ a b _ _ hab
    have hsub : a • x + b • z - xHat = a • (x - xHat) + b • (z - xHat) := by
      calc
        a • x + b • z - xHat = a • x + b • z - (a + b) • xHat := by rw [hab, one_smul]
        _ = a • (x - xHat) + b • (z - xHat) := by rw [add_smul, smul_sub, smul_sub]; abel
    simp only [smul_eq_mul]
    rw [hsub, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
      RCLike.conj_to_real]
    have : (-f xHat) = a * (-f xHat) + b * (-f xHat) := by rw [← add_mul, hab, one_mul]
    linarith
  refine (hf.add hlin).congr ?_
  intro x _
  simp only [Pi.add_apply, primalGap_apply]
  ring

/-- Joint convexity of `(x, y) ↦ primalDualGap f g A xHat yHat x y` on `X ×ˢ Y`. -/
theorem convexOn_primalDualGap {X : Set E} {Y : Set F} {f : E → ℝ} {g : F → ℝ}
    (hf : ConvexOn ℝ X f) (hg : ConvexOn ℝ Y g) (A : E →L[ℝ] F) (xHat : E) (yHat : F) :
    ConvexOn ℝ (X ×ˢ Y) (fun p : E × F ↦ primalDualGap f g A xHat yHat p.1 p.2) := by
  have hP := convexOn_primalGap hf A xHat yHat
  have hD := convexOn_dualGap hg A xHat yHat
  refine ⟨hf.1.prod hg.1, ?_⟩
  rintro ⟨x₁, y₁⟩ ⟨hx₁, hy₁⟩ ⟨x₂, y₂⟩ ⟨hx₂, hy₂⟩ a b ha hb hab
  have h1 := hP.2 hx₁ hx₂ ha hb hab
  have h2 := hD.2 hy₁ hy₂ ha hb hab
  simp only [Prod.smul_mk, Prod.mk_add_mk, primalDualGap_apply, smul_eq_mul] at h1 h2 ⊢
  linarith

end PrimalAndPrimalDualGap

end Papers.arxiv_2506_07117
