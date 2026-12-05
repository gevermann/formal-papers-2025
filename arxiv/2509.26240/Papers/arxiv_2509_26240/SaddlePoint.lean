module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qichao Cao, Shangzhi Zeng, Jin Zhang, "A
   Single-Loop Gradient Algorithm for Pessimistic Bilevel Optimization via Smooth
   Approximation", arXiv:2509.26240, https://arxiv.org/abs/2509.26240. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Papers.arxiv_2509_26240.Basic

import PaperLib.Optimization.Minimax.DanskinEnvelope

/-!
# Saddle-Point Well-Posedness and Operator Monotonicity for Smooth PBO

Existence and uniqueness of the upper-level maximizer `y*(x)`, strong monotonicity and Lipschitz
continuity of the saddle-point operator `T_{ρ,σ}`, existence and uniqueness of the minimax saddle
point `(y*_{ρ,σ}(x), z*_{ρ,σ}(x))`, and minimax–maximin interchange for `φ_{ρ,σ}(x)` from
`arXiv:2509.26240`.

## Main declarations

- `isClosed_lowerSolSet`, `convex_lowerSolSet`, `existsUnique_upperOpt`,
  `pboValue_eq_eval_upperOpt`: Closedness and convexity of `S(x)` and existence/uniqueness of
  `y*(x)`.
- `strongConcaveOn_regPsi_y`, `strongConvexOn_regPsi_z`: Strong concavity/convexity of `ψ_{ρ,σ}`.
- `saddleOp_strongMonotone_ineq`, `isStronglyMonotoneOperatorOn_saddleOp`, `norm_saddleOp_sub_le`:
  Strong monotonicity and Lipschitz bounds for `T_{ρ,σ}`.
- `existsUnique_saddlePoint`, `isSaddlePointOn_uStar`, `smoothPhi_eq_eval_saddlePoint`,
  `smoothPhi_eq_maximin`: Saddle-point existence, uniqueness, and minimax interchange.

## Source correspondence

- `neurips_2025.tex` lines 217–222.
- `appendix.tex` lines 172, 378, 638–649.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_26240

open Set Filter Topology Optimization GameTheory
open scoped InnerProductSpace

section LowerSolSetProps

variable {E₁ E₂ : Type*}

/-- The lower-level solution set `S(x)` is closed when `Y` is closed and `f(x, ·)` is continuous
on `Y`. -/
theorem isClosed_lowerSolSet [TopologicalSpace E₂] {f : E₁ → E₂ → ℝ} {Y : Set E₂}
    (hY_cl : IsClosed Y) {x : E₁} (hcont : ContinuousOn (f x) Y) :
    IsClosed (lowerSolSet f Y x) := by
  by_cases hne : Y.Nonempty
  · obtain ⟨z₀, hz₀⟩ := hne
    have heq : lowerSolSet f Y x = ⋂ z ∈ Y, Y ∩ (f x) ⁻¹' Iic (f x z) := by
      ext y
      simp only [mem_lowerSolSet_iff, mem_iInter, mem_inter_iff, mem_preimage, mem_Iic,
        IsMinOn, IsMinFilter, eventually_principal]
      constructor
      · intro ⟨hy, hmin⟩ z _
        exact ⟨hy, hmin z (by assumption)⟩
      · intro h
        exact ⟨(h z₀ hz₀).1, fun z hz ↦ (h z hz).2⟩
    rw [heq]
    exact isClosed_biInter fun z _ ↦ hcont.preimage_isClosed_of_isClosed hY_cl isClosed_Iic
  · rw [not_nonempty_iff_eq_empty] at hne
    have hempty : lowerSolSet f Y x = ∅ := by
      ext y
      simp [hne]
    rw [hempty]
    exact isClosed_empty

/-- The lower-level solution set `S(x)` is convex when `f(x, ·)` is convex on `Y`. -/
theorem convex_lowerSolSet [AddCommMonoid E₂] [Module ℝ E₂] {f : E₁ → E₂ → ℝ} {Y : Set E₂}
    {x : E₁} (hconv : ConvexOn ℝ Y (f x)) :
    Convex ℝ (lowerSolSet f Y x) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  refine ⟨hconv.1 hy₁.1 hy₂.1 ha hb hab, fun z hz ↦ ?_⟩
  have h1 : f x y₁ ≤ f x z := hy₁.2 hz
  have h2 : f x y₂ ≤ f x z := hy₂.2 hz
  calc f x (a • y₁ + b • y₂)
      ≤ a * f x y₁ + b * f x y₂ := hconv.2 hy₁.1 hy₂.1 ha hb hab
    _ ≤ a * f x z + b * f x z := by nlinarith
    _ = f x z := by rw [← add_mul, hab, one_mul]

end LowerSolSetProps

section WellPosedness

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
variable [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]

/-- Existence and uniqueness of the upper-level maximizer `y*(x) ∈ S(x)` under Assumptions 1
and 2. -/
theorem existsUnique_upperOpt {X : Set E₁} {Y : Set E₂} {F f : E₁ → E₂ → ℝ} {L_F L_f μ : ℝ}
    (hY_cl : IsClosed Y) (hF : IsUpperPboObjective X Y F L_F μ)
    (hf : IsLowerPboObjective X Y f L_f) {x : E₁} (hx : x ∈ X) :
    ∃! y, y ∈ lowerSolSet f Y x ∧ IsMaxOn (F x) (lowerSolSet f Y x) y := by
  have hS_ne : (lowerSolSet f Y x).Nonempty := hf.sol_nonempty x hx
  have hf_cont : Continuous (f x) :=
    (continuous_uncurryLp hf.contDiff).comp
      ((WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.continuous.comp
        (continuous_const.prodMk continuous_id))
  have hF_cont : Continuous (F x) :=
    (continuous_uncurryLp hF.contDiff).comp
      ((WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.continuous.comp
        (continuous_const.prodMk continuous_id))
  have hS_cl : IsClosed (lowerSolSet f Y x) := isClosed_lowerSolSet hY_cl hf_cont.continuousOn
  have hS_conv : Convex ℝ (lowerSolSet f Y x) := convex_lowerSolSet (hf.convexOn x hx)
  have hF_sc : StrongConcaveOn (lowerSolSet f Y x) μ (F x) := by
    refine ⟨hS_conv, fun a ha b hb t s ht hs hts ↦ ?_⟩
    exact (hF.strongConcave x hx).2 (lowerSolSet_subset f Y x ha)
      (lowerSolSet_subset f Y x hb) ht hs hts
  exact Optimization.existsUnique_isMaxOn_of_strongConcaveOn hS_ne hS_cl hF_cont.continuousOn
    hF_sc hF.mu_pos

/-- Membership `upperOpt F f Y x ∈ S(x)`. -/
theorem upperOpt_mem_lowerSolSet {X : Set E₁} {Y : Set E₂} {F f : E₁ → E₂ → ℝ} {L_F L_f μ : ℝ}
    (hY_cl : IsClosed Y) (hF : IsUpperPboObjective X Y F L_F μ)
    (hf : IsLowerPboObjective X Y f L_f) {x : E₁} (hx : x ∈ X) :
    upperOpt F f Y x ∈ lowerSolSet f Y x := by
  have hex : ∃ y, y ∈ lowerSolSet f Y x ∧ IsMaxOn (F x) (lowerSolSet f Y x) y :=
    (existsUnique_upperOpt hY_cl hF hf hx).exists
  rw [upperOpt_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.choose_spec.1

/-- Membership `upperOpt F f Y x ∈ Y`. -/
theorem upperOpt_mem_Y {X : Set E₁} {Y : Set E₂} {F f : E₁ → E₂ → ℝ} {L_F L_f μ : ℝ}
    (hY_cl : IsClosed Y) (hF : IsUpperPboObjective X Y F L_F μ)
    (hf : IsLowerPboObjective X Y f L_f) {x : E₁} (hx : x ∈ X) :
    upperOpt F f Y x ∈ Y :=
  (upperOpt_mem_lowerSolSet hY_cl hF hf hx).1

/-- Optimality `IsMaxOn (F x) (S(x)) (upperOpt F f Y x)`. -/
theorem isMaxOn_upperOpt {X : Set E₁} {Y : Set E₂} {F f : E₁ → E₂ → ℝ} {L_F L_f μ : ℝ}
    (hY_cl : IsClosed Y) (hF : IsUpperPboObjective X Y F L_F μ)
    (hf : IsLowerPboObjective X Y f L_f) {x : E₁} (hx : x ∈ X) :
    IsMaxOn (F x) (lowerSolSet f Y x) (upperOpt F f Y x) := by
  have hex : ∃ y, y ∈ lowerSolSet f Y x ∧ IsMaxOn (F x) (lowerSolSet f Y x) y :=
    (existsUnique_upperOpt hY_cl hF hf hx).exists
  rw [upperOpt_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.choose_spec.2

/-- Uniqueness of `upperOpt F f Y x`: any maximizer of `F(x, ·)` on `S(x)` equals `upperOpt`. -/
theorem eq_upperOpt_of_isMaxOn {X : Set E₁} {Y : Set E₂} {F f : E₁ → E₂ → ℝ} {L_F L_f μ : ℝ}
    (hY_cl : IsClosed Y) (hF : IsUpperPboObjective X Y F L_F μ)
    (hf : IsLowerPboObjective X Y f L_f) {x : E₁} (hx : x ∈ X) {y : E₂}
    (hy : y ∈ lowerSolSet f Y x) (hmax : IsMaxOn (F x) (lowerSolSet f Y x) y) :
    y = upperOpt F f Y x :=
  (existsUnique_upperOpt hY_cl hF hf hx).unique ⟨hy, hmax⟩
    ⟨upperOpt_mem_lowerSolSet hY_cl hF hf hx, isMaxOn_upperOpt hY_cl hF hf hx⟩

/-- Evaluation of the pessimistic value function at `upperOpt`: `φ(x) = F(x, y*(x))`. -/
theorem pboValue_eq_eval_upperOpt {X : Set E₁} {Y : Set E₂} {F f : E₁ → E₂ → ℝ} {L_F L_f μ : ℝ}
    (hY_cl : IsClosed Y) (hF : IsUpperPboObjective X Y F L_F μ)
    (hf : IsLowerPboObjective X Y f L_f) {x : E₁} (hx : x ∈ X) :
    pboValue F f Y x = F x (upperOpt F f Y x) :=
  Optimization.sSup_image_eq_of_isMaxOn (upperOpt_mem_lowerSolSet hY_cl hF hf hx)
    (isMaxOn_upperOpt hY_cl hF hf hx)

/-- `F(x, y) ≤ φ(x)` for every `y ∈ S(x)`. -/
theorem eval_le_pboValue {X : Set E₁} {Y : Set E₂} {F f : E₁ → E₂ → ℝ} {L_F L_f μ : ℝ}
    (hY_cl : IsClosed Y) (hF : IsUpperPboObjective X Y F L_F μ)
    (hf : IsLowerPboObjective X Y f L_f) {x : E₁} (hx : x ∈ X) {y : E₂}
    (hy : y ∈ lowerSolSet f Y x) :
    F x y ≤ pboValue F f Y x := by
  rw [pboValue_eq_eval_upperOpt hY_cl hF hf hx]
  exact isMaxOn_upperOpt hY_cl hF hf hx hy

/-- For fixed `x ∈ X` and `z : E₂`, `y ↦ ψ_{ρ,σ}(x, y, z)` is `μ`-strongly concave on `Y`. -/
theorem strongConcaveOn_regPsi_y {X : Set E₁} {Y : Set E₂} {F f : E₁ → E₂ → ℝ} {L_F L_f μ : ℝ}
    (hF : IsUpperPboObjective X Y F L_F μ) (hf : IsLowerPboObjective X Y f L_f)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (σ : ℝ) {x : E₁} (hx : x ∈ X) (z : E₂) :
    StrongConcaveOn Y μ (fun y ↦ regPsi F f ρ σ x y z) := by
  have hY : Convex ℝ Y := (hF.strongConcave x hx).1
  rw [strongConcaveOn_iff_convex]
  have h1 : ConcaveOn ℝ Y (fun y ↦ F x y + μ / 2 * ‖y‖ ^ 2) :=
    strongConcaveOn_iff_convex.mp (hF.strongConcave x hx)
  have h2 : ConcaveOn ℝ Y (fun y ↦ -(ρ * f x y)) := ((hf.convexOn x hx).smul hρ).neg
  have h3 : ConcaveOn ℝ Y (fun _ : E₂ ↦ ρ * f x z + (σ / 2) * ‖z‖ ^ 2) :=
    concaveOn_const _ hY
  have h4 : ConcaveOn ℝ Y (fun y : E₂ ↦ -(σ * inner ℝ y z)) := by
    refine ⟨hY, fun a _ b _ t s _ _ _ ↦ ?_⟩
    simp only [smul_eq_mul, inner_add_left, real_inner_smul_left]
    linarith
  have hsum := ((h1.add h2).add h3).add h4
  have heq : (fun y ↦ regPsi F f ρ σ x y z + μ / 2 * ‖y‖ ^ 2) =
      ((fun y ↦ F x y + μ / 2 * ‖y‖ ^ 2) + (fun y ↦ -(ρ * f x y)) +
        (fun _ : E₂ ↦ ρ * f x z + (σ / 2) * ‖z‖ ^ 2) + (fun y : E₂ ↦ -(σ * inner ℝ y z))) := by
    ext y
    simp only [Pi.add_apply, regPsi_def]
    ring
  rwa [heq]

/-- For fixed `x ∈ X` and `y : E₂`, `z ↦ ψ_{ρ,σ}(x, y, z)` is `σ`-strongly convex on `Y`. -/
theorem strongConvexOn_regPsi_z {X : Set E₁} {Y : Set E₂} (F : E₁ → E₂ → ℝ) {f : E₁ → E₂ → ℝ}
    {L_f : ℝ} (hf : IsLowerPboObjective X Y f L_f) {ρ : ℝ} (hρ : 0 ≤ ρ) (σ : ℝ)
    {x : E₁} (hx : x ∈ X) (y : E₂) :
    StrongConvexOn Y σ (fun z ↦ regPsi F f ρ σ x y z) := by
  have hY : Convex ℝ Y := (hf.convexOn x hx).1
  rw [strongConvexOn_iff_convex]
  have h1 : ConvexOn ℝ Y (fun _ : E₂ ↦ F x y - ρ * f x y) := convexOn_const _ hY
  have h2 : ConvexOn ℝ Y (fun z ↦ ρ * f x z) := (hf.convexOn x hx).smul hρ
  have h3 : ConvexOn ℝ Y (fun z : E₂ ↦ -(σ * inner ℝ y z)) := by
    refine ⟨hY, fun a _ b _ t s _ _ _ ↦ ?_⟩
    simp only [smul_eq_mul, inner_add_right, real_inner_smul_right]
    linarith
  have hsum := (h1.add h2).add h3
  have heq : (fun z ↦ regPsi F f ρ σ x y z - σ / 2 * ‖z‖ ^ 2) =
      ((fun _ : E₂ ↦ F x y - ρ * f x y) + (fun z ↦ ρ * f x z) +
        (fun z : E₂ ↦ -(σ * inner ℝ y z))) := by
    ext z
    simp only [Pi.add_apply, regPsi_def]
    ring
  rwa [heq]

/-- Strong monotonicity inequality for `saddleOp` (Appendix equation `\label{T_mono}`):
`μ ‖y - y'‖² + σ ‖z - z'‖² ≤ ⟪T_{ρ,σ}(x, u) - T_{ρ,σ}(x, u'), u - u'⟫`. -/
theorem saddleOp_strongMonotone_ineq {X : Set E₁} {Y : Set E₂} {F f : E₁ → E₂ → ℝ}
    {L_F L_f μ : ℝ} (hF : IsUpperPboObjective X Y F L_F μ) (hf : IsLowerPboObjective X Y f L_f)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (σ : ℝ) {x : E₁} (hx : x ∈ X) {u v : WithLp 2 (E₂ × E₂)}
    (hu : u ∈ prodSetLp Y Y) (hv : v ∈ prodSetLp Y Y) :
    μ * ‖u.fst - v.fst‖ ^ 2 + σ * ‖u.snd - v.snd‖ ^ 2 ≤
      ⟪saddleOp F f ρ σ x u - saddleOp F f ρ σ x v, u - v⟫_ℝ := by
  have hF_mono : μ * ‖u.fst - v.fst‖ ^ 2 ≤
      ⟪-(gradY F x u.fst - gradY F x v.fst), u.fst - v.fst⟫_ℝ := by
    rw [inner_neg_left]
    exact Optimization.mul_norm_sub_sq_le_neg_inner_sub_of_strongConcaveOn
      (hF.strongConcave x hx) hv.1 hu.1 (hasFDerivAt_gradY hF.contDiff x v.fst)
      (hasFDerivAt_gradY hF.contDiff x u.fst)
  have hconc_f : StrongConcaveOn Y 0 (-(f x)) := by
    rw [Optimization.strongConcaveOn_iff_strongConvexOn_neg, neg_neg]
    exact strongConvexOn_zero.mpr (hf.convexOn x hx)
  have hf_neg_deriv : ∀ y : E₂, HasFDerivAt (-(f x)) (innerSL ℝ (-gradY f x y)) y := by
    intro y
    refine (hasFDerivAt_gradY hf.contDiff x y).neg.congr_fderiv ?_
    ext w
    simp
  have hf_mono_y : 0 ≤ ⟪gradY f x u.fst - gradY f x v.fst, u.fst - v.fst⟫_ℝ := by
    have h1 := Optimization.mul_norm_sub_sq_le_neg_inner_sub_of_strongConcaveOn
      hconc_f hv.1 hu.1 (hf_neg_deriv v.fst) (hf_neg_deriv u.fst)
    have hrew : -gradY f x u.fst - -gradY f x v.fst = -(gradY f x u.fst - gradY f x v.fst) := by
      abel
    rw [hrew, inner_neg_left, neg_neg, zero_mul] at h1
    exact h1
  have hf_mono_z : 0 ≤ ⟪gradY f x u.snd - gradY f x v.snd, u.snd - v.snd⟫_ℝ := by
    have h1 := Optimization.mul_norm_sub_sq_le_neg_inner_sub_of_strongConcaveOn
      hconc_f hv.2 hu.2 (hf_neg_deriv v.snd) (hf_neg_deriv u.snd)
    have hrew : -gradY f x u.snd - -gradY f x v.snd = -(gradY f x u.snd - gradY f x v.snd) := by
      abel
    rw [hrew, inner_neg_left, neg_neg, zero_mul] at h1
    exact h1
  rw [WithLp.prod_inner_apply]
  change μ * ‖u.fst - v.fst‖ ^ 2 + σ * ‖u.snd - v.snd‖ ^ 2 ≤
    ⟪(saddleOp F f ρ σ x u - saddleOp F f ρ σ x v).fst, (u - v).fst⟫_ℝ +
      ⟪(saddleOp F f ρ σ x u - saddleOp F f ρ σ x v).snd, (u - v).snd⟫_ℝ
  have hfst : (saddleOp F f ρ σ x u - saddleOp F f ρ σ x v).fst =
      -(gradY F x u.fst - gradY F x v.fst) +
        ρ • (gradY f x u.fst - gradY f x v.fst) + σ • (u.snd - v.snd) := by
    change (-gradY F x u.fst + ρ • gradY f x u.fst + σ • u.snd) -
      (-gradY F x v.fst + ρ • gradY f x v.fst + σ • v.snd) = _
    rw [smul_sub, smul_sub]
    abel
  have hsnd : (saddleOp F f ρ σ x u - saddleOp F f ρ σ x v).snd =
      ρ • (gradY f x u.snd - gradY f x v.snd) +
        σ • (u.snd - v.snd) - σ • (u.fst - v.fst) := by
    change (ρ • gradY f x u.snd + σ • (u.snd - u.fst)) -
      (ρ • gradY f x v.snd + σ • (v.snd - v.fst)) = _
    rw [smul_sub, smul_sub, smul_sub, smul_sub, smul_sub]
    abel
  rw [hfst, hsnd, WithLp.sub_fst, WithLp.sub_snd]
  rw [inner_add_left, inner_add_left, inner_sub_left, inner_add_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    real_inner_comm (u.fst - v.fst) (u.snd - v.snd)]
  nlinarith

/-- `saddleOp F f ρ σ x` is `min σ μ`-strongly monotone on `prodSetLp Y Y`. -/
theorem isStronglyMonotoneOperatorOn_saddleOp {X : Set E₁} {Y : Set E₂} {F f : E₁ → E₂ → ℝ}
    {L_F L_f μ : ℝ} (hF : IsUpperPboObjective X Y F L_F μ) (hf : IsLowerPboObjective X Y f L_f)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (σ : ℝ) {x : E₁} (hx : x ∈ X) :
    GameTheory.IsStronglyMonotoneOperatorOn (prodSetLp Y Y) (min σ μ) (saddleOp F f ρ σ x) := by
  intro u hu v hv
  have h := saddleOp_strongMonotone_ineq hF hf hρ σ hx hu hv
  have hsq : ‖u - v‖ ^ 2 = ‖u.fst - v.fst‖ ^ 2 + ‖u.snd - v.snd‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    rfl
  rw [hsq]
  nlinarith [min_le_left σ μ, min_le_right σ μ, sq_nonneg ‖u.fst - v.fst‖,
    sq_nonneg ‖u.snd - v.snd‖]

/-- Sharp Lipschitz constant of `saddleOp` (Appendix equation `\label{T_Lip}`):
`‖T_{ρ,σ}(x, u) - T_{ρ,σ}(x, u')‖ ≤ max (L_F + ρ L_f + σ) (ρ L_f + 2 σ) ‖u - u'‖`. -/
theorem norm_saddleOp_sub_le {X : Set E₁} {Y : Set E₂} {F f : E₁ → E₂ → ℝ}
    {L_F L_f μ : ℝ} (hF : IsUpperPboObjective X Y F L_F μ) (hf : IsLowerPboObjective X Y f L_f)
    {ρ σ : ℝ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) {x : E₁} (hx : x ∈ X) {u v : WithLp 2 (E₂ × E₂)}
    (hu : u ∈ prodSetLp Y Y) (hv : v ∈ prodSetLp Y Y) :
    ‖saddleOp F f ρ σ x u - saddleOp F f ρ σ x v‖ ≤
      max (L_F + ρ * L_f + σ) (ρ * L_f + 2 * σ) * ‖u - v‖ := by
  set a := L_F + ρ * L_f
  set b := ρ * L_f
  set M := max (a + σ) (b + 2 * σ)
  set p := ‖u.fst - v.fst‖
  set q := ‖u.snd - v.snd‖
  have hb0 : 0 ≤ b := mul_nonneg hρ hf.L_nonneg
  have hM_ge : 2 * σ ≤ M := by
    calc 2 * σ ≤ b + 2 * σ := by linarith
      _ ≤ M := le_max_right _ _
  have hM_nonneg : 0 ≤ M := by linarith
  have ha_le : a ≤ M - σ := by linarith [le_max_left (a + σ) (b + 2 * σ)]
  have hb_le : b + σ ≤ M - σ := by linarith [le_max_right (a + σ) (b + 2 * σ)]
  have hv1 : ‖(saddleOp F f ρ σ x u - saddleOp F f ρ σ x v).fst‖ ≤ a * p + σ * q := by
    have hfst : (saddleOp F f ρ σ x u - saddleOp F f ρ σ x v).fst =
        -(gradY F x u.fst - gradY F x v.fst) +
          ρ • (gradY f x u.fst - gradY f x v.fst) + σ • (u.snd - v.snd) := by
      change (-gradY F x u.fst + ρ • gradY f x u.fst + σ • u.snd) -
        (-gradY F x v.fst + ρ • gradY f x v.fst + σ • v.snd) = _
      rw [smul_sub, smul_sub]
      abel
    rw [hfst]
    have hF1 := norm_gradY_sub_le_right hF.contDiff hF.grad_lip hx hu.1 hv.1
    have hf1 := norm_gradY_sub_le_right hf.contDiff hf.grad_lip hx hu.1 hv.1
    calc ‖-(gradY F x u.fst - gradY F x v.fst) +
            ρ • (gradY f x u.fst - gradY f x v.fst) + σ • (u.snd - v.snd)‖
        ≤ ‖-(gradY F x u.fst - gradY F x v.fst) +
            ρ • (gradY f x u.fst - gradY f x v.fst)‖ + ‖σ • (u.snd - v.snd)‖ := norm_add_le _ _
      _ ≤ ‖-(gradY F x u.fst - gradY F x v.fst)‖ +
            ‖ρ • (gradY f x u.fst - gradY f x v.fst)‖ + ‖σ • (u.snd - v.snd)‖ := by
          linarith [norm_add_le (-(gradY F x u.fst - gradY F x v.fst))
            (ρ • (gradY f x u.fst - gradY f x v.fst))]
      _ = ‖gradY F x u.fst - gradY F x v.fst‖ +
            ρ * ‖gradY f x u.fst - gradY f x v.fst‖ + σ * q := by
          rw [norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg hρ, Real.norm_of_nonneg hσ]
      _ ≤ L_F * p + ρ * (L_f * p) + σ * q := by nlinarith
      _ = a * p + σ * q := by ring
  have hv2 : ‖(saddleOp F f ρ σ x u - saddleOp F f ρ σ x v).snd‖ ≤ σ * p + (b + σ) * q := by
    have hsnd : (saddleOp F f ρ σ x u - saddleOp F f ρ σ x v).snd =
        ρ • (gradY f x u.snd - gradY f x v.snd) +
          σ • (u.snd - v.snd) - σ • (u.fst - v.fst) := by
      change (ρ • gradY f x u.snd + σ • (u.snd - u.fst)) -
        (ρ • gradY f x v.snd + σ • (v.snd - v.fst)) = _
      rw [smul_sub, smul_sub, smul_sub, smul_sub, smul_sub]
      abel
    rw [hsnd]
    have hf2 := norm_gradY_sub_le_right hf.contDiff hf.grad_lip hx hu.2 hv.2
    calc ‖ρ • (gradY f x u.snd - gradY f x v.snd) +
            σ • (u.snd - v.snd) - σ • (u.fst - v.fst)‖
        ≤ ‖ρ • (gradY f x u.snd - gradY f x v.snd) + σ • (u.snd - v.snd)‖ +
            ‖σ • (u.fst - v.fst)‖ := norm_sub_le _ _
      _ ≤ ‖ρ • (gradY f x u.snd - gradY f x v.snd)‖ + ‖σ • (u.snd - v.snd)‖ +
            ‖σ • (u.fst - v.fst)‖ := by
          linarith [norm_add_le (ρ • (gradY f x u.snd - gradY f x v.snd))
            (σ • (u.snd - v.snd))]
      _ = ρ * ‖gradY f x u.snd - gradY f x v.snd‖ + σ * q + σ * p := by
          rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg hρ, Real.norm_of_nonneg hσ]
      _ ≤ ρ * (L_f * q) + σ * q + σ * p := by nlinarith
      _ = σ * p + (b + σ) * q := by ring
  have hsq : ‖saddleOp F f ρ σ x u - saddleOp F f ρ σ x v‖ ^ 2 ≤ (M * ‖u - v‖) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2]
    change ‖(saddleOp F f ρ σ x u - saddleOp F f ρ σ x v).fst‖ ^ 2 +
        ‖(saddleOp F f ρ σ x u - saddleOp F f ρ σ x v).snd‖ ^ 2 ≤ M ^ 2 * (p ^ 2 + q ^ 2)
    have h1 : ‖(saddleOp F f ρ σ x u - saddleOp F f ρ σ x v).fst‖ ^ 2 ≤
        ((M - σ) * p + σ * q) ^ 2 := by
      have hp0 : 0 ≤ p := norm_nonneg _
      have hq0 : 0 ≤ q := norm_nonneg _
      have hle : ‖(saddleOp F f ρ σ x u - saddleOp F f ρ σ x v).fst‖ ≤ (M - σ) * p + σ * q := by
        nlinarith
      nlinarith [norm_nonneg (saddleOp F f ρ σ x u - saddleOp F f ρ σ x v).fst]
    have h2 : ‖(saddleOp F f ρ σ x u - saddleOp F f ρ σ x v).snd‖ ^ 2 ≤
        (σ * p + (M - σ) * q) ^ 2 := by
      have hp0 : 0 ≤ p := norm_nonneg _
      have hq0 : 0 ≤ q := norm_nonneg _
      have hle : ‖(saddleOp F f ρ σ x u - saddleOp F f ρ σ x v).snd‖ ≤ σ * p + (M - σ) * q := by
        nlinarith
      nlinarith [norm_nonneg (saddleOp F f ρ σ x u - saddleOp F f ρ σ x v).snd]
    nlinarith [sq_nonneg (p - q), mul_nonneg hσ (show 0 ≤ M - σ by linarith)]
  nlinarith [norm_nonneg (saddleOp F f ρ σ x u - saddleOp F f ρ σ x v),
    mul_nonneg hM_nonneg (norm_nonneg (u - v))]

/-- Coarser Lipschitz bound on `saddleOp` used in Lemma B.1:
`‖T_{ρ,σ}(x, u) - T_{ρ,σ}(x, u')‖ ≤ (L_F + ρ L_f + 2 σ) ‖u - u'‖`. -/
theorem norm_saddleOp_sub_le_coarse {X : Set E₁} {Y : Set E₂} {F f : E₁ → E₂ → ℝ}
    {L_F L_f μ : ℝ} (hF : IsUpperPboObjective X Y F L_F μ) (hf : IsLowerPboObjective X Y f L_f)
    {ρ σ : ℝ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) {x : E₁} (hx : x ∈ X) {u v : WithLp 2 (E₂ × E₂)}
    (hu : u ∈ prodSetLp Y Y) (hv : v ∈ prodSetLp Y Y) :
    ‖saddleOp F f ρ σ x u - saddleOp F f ρ σ x v‖ ≤
      (L_F + ρ * L_f + 2 * σ) * ‖u - v‖ := by
  have h := norm_saddleOp_sub_le hF hf hρ hσ hx hu hv
  have hmax : max (L_F + ρ * L_f + σ) (ρ * L_f + 2 * σ) ≤ L_F + ρ * L_f + 2 * σ :=
    max_le (by linarith) (by linarith [hF.L_nonneg])
  exact h.trans (mul_le_mul_of_nonneg_right hmax (norm_nonneg _))

/-- Equivalence between saddle points of `ψ_{ρ,σ}(x, ·, ·)` on `Y × Y` and variational inequality
solutions for `saddleOp F f ρ σ x` on `prodSetLp Y Y`. -/
theorem isSaddlePointOn_regPsi_iff_vi {X : Set E₁} {Y : Set E₂} {F f : E₁ → E₂ → ℝ}
    {L_F L_f μ : ℝ} (hY_conv : Convex ℝ Y) (hF : IsUpperPboObjective X Y F L_F μ)
    (hf : IsLowerPboObjective X Y f L_f) {ρ σ : ℝ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) {x : E₁}
    (hx : x ∈ X) {u : WithLp 2 (E₂ × E₂)} (hu : u ∈ prodSetLp Y Y) :
    IsSaddlePointOn Y Y (fun z y ↦ regPsi F f ρ σ x y z) u.snd u.fst ↔
      GameTheory.IsVariationalInequalitySol (prodSetLp Y Y) (saddleOp F f ρ σ x) u := by
  have hconv : ∀ y ∈ Y, ConvexOn ℝ Y (fun z ↦ regPsi F f ρ σ x y z) := fun y _ ↦
    strongConvexOn_zero.mp ((strongConvexOn_regPsi_z F hf hρ σ hx y).mono hσ)
  have hconc : ∀ z ∈ Y, ConcaveOn ℝ Y (fun y ↦ regPsi F f ρ σ x y z) := fun z _ ↦
    strongConcaveOn_zero.mp ((strongConcaveOn_regPsi_y hF hf hρ σ hx z).mono hF.mu_pos.le)
  let gz : E₂ → E₂ → E₂ := fun z y ↦ ρ • gradY f x z + σ • (z - y)
  let gy : E₂ → E₂ → E₂ := fun z y ↦ gradY F x y - ρ • gradY f x y - σ • z
  have hdz : HasFDerivAt (fun z ↦ regPsi F f ρ σ x u.fst z) (innerSL ℝ (gz u.snd u.fst)) u.snd :=
    hasFDerivAt_regPsi_z hf.contDiff ρ σ x u.fst u.snd
  have hdy : HasFDerivAt (fun y ↦ regPsi F f ρ σ x y u.snd) (innerSL ℝ (gy u.snd u.fst)) u.fst :=
    hasFDerivAt_regPsi_y hF.contDiff hf.contDiff ρ σ x u.fst u.snd
  have hiff := Optimization.isSaddlePointOn_iff_isVariationalInequalitySol hY_conv hY_conv
    hu.2 hu.1 hconv hconc hdz hdy
  rw [hiff]
  constructor
  · intro ⟨_, hvi⟩
    refine ⟨hu, fun w hw ↦ ?_⟩
    have h := hvi (WithLp.toLp 2 (w.snd, w.fst)) ⟨hw.2, hw.1⟩
    rw [WithLp.prod_inner_apply] at h ⊢
    change 0 ≤ ⟪(Optimization.saddleGradOp gz gy (WithLp.toLp 2 (u.snd, u.fst))).fst,
        w.snd - u.snd⟫_ℝ +
      ⟪(Optimization.saddleGradOp gz gy (WithLp.toLp 2 (u.snd, u.fst))).snd,
        w.fst - u.fst⟫_ℝ at h
    change 0 ≤ ⟪(saddleOp F f ρ σ x u).fst, w.fst - u.fst⟫_ℝ +
      ⟪(saddleOp F f ρ σ x u).snd, w.snd - u.snd⟫_ℝ
    have h1 : (Optimization.saddleGradOp gz gy (WithLp.toLp 2 (u.snd, u.fst))).fst =
        ρ • gradY f x u.snd + σ • (u.snd - u.fst) := rfl
    have h2 : (Optimization.saddleGradOp gz gy (WithLp.toLp 2 (u.snd, u.fst))).snd =
        -gradY F x u.fst + ρ • gradY f x u.fst + σ • u.snd := by
      change -(gradY F x u.fst - ρ • gradY f x u.fst - σ • u.snd) = _
      abel
    rw [h1, h2] at h
    rw [saddleOp_fst, saddleOp_snd]
    linarith
  · intro ⟨_, hvi⟩
    refine ⟨⟨hu.2, hu.1⟩, fun w hw ↦ ?_⟩
    have h := hvi (WithLp.toLp 2 (w.snd, w.fst)) ⟨hw.2, hw.1⟩
    rw [WithLp.prod_inner_apply] at h ⊢
    change 0 ≤ ⟪(saddleOp F f ρ σ x u).fst, w.snd - u.fst⟫_ℝ +
      ⟪(saddleOp F f ρ σ x u).snd, w.fst - u.snd⟫_ℝ at h
    change 0 ≤ ⟪(Optimization.saddleGradOp gz gy (WithLp.toLp 2 (u.snd, u.fst))).fst,
        w.fst - u.snd⟫_ℝ +
      ⟪(Optimization.saddleGradOp gz gy (WithLp.toLp 2 (u.snd, u.fst))).snd,
        w.snd - u.fst⟫_ℝ
    have h1 : (Optimization.saddleGradOp gz gy (WithLp.toLp 2 (u.snd, u.fst))).fst =
        ρ • gradY f x u.snd + σ • (u.snd - u.fst) := rfl
    have h2 : (Optimization.saddleGradOp gz gy (WithLp.toLp 2 (u.snd, u.fst))).snd =
        -gradY F x u.fst + ρ • gradY f x u.fst + σ • u.snd := by
      change -(gradY F x u.fst - ρ • gradY f x u.fst - σ • u.snd) = _
      abel
    rw [saddleOp_fst, saddleOp_snd] at h
    rw [h1, h2]
    linarith

/-- Existence and uniqueness of the saddle point `(y*_{ρ,σ}(x), z*_{ρ,σ}(x)) ∈ Y × Y` of
`ψ_{ρ,σ}(x, y, z)` for `ρ, σ > 0` and `x ∈ X`. -/
theorem existsUnique_saddlePoint {X : Set E₁} {Y : Set E₂} {F f : E₁ → E₂ → ℝ}
    {L_F L_f μ : ℝ} (hY_cl : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hF : IsUpperPboObjective X Y F L_F μ) (hf : IsLowerPboObjective X Y f L_f)
    {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) {x : E₁} (hx : x ∈ X) :
    ∃! u : WithLp 2 (E₂ × E₂), u ∈ prodSetLp Y Y ∧
      IsSaddlePointOn Y Y (fun z y ↦ regPsi F f ρ σ x y z) u.snd u.fst := by
  have hY_ne : Y.Nonempty := (hf.sol_nonempty x hx).mono (lowerSolSet_subset f Y x)
  have hne : (prodSetLp Y Y).Nonempty := Optimization.nonempty_prodSetLp hY_ne hY_ne
  have hcomp : IsComplete (prodSetLp Y Y) :=
    Optimization.isComplete_prodSetLp hY_cl.isComplete hY_cl.isComplete
  have hconv : Convex ℝ (prodSetLp Y Y) := Optimization.convex_prodSetLp hY_conv hY_conv
  have hα : 0 < min σ μ := lt_min hσ hF.mu_pos
  have hL : min σ μ ≤ L_F + ρ * L_f + 2 * σ := by
    have h1 : min σ μ ≤ σ := min_le_left σ μ
    nlinarith [hF.L_nonneg, mul_nonneg hρ.le hf.L_nonneg]
  obtain ⟨u, hu_vi, hu_uniq⟩ :=
    GameTheory.existsUnique_isVariationalInequalitySol_of_stronglyMonotone
      hne hcomp hconv hα hL
      (isStronglyMonotoneOperatorOn_saddleOp hF hf hρ.le σ hx)
      (fun a ha b hb ↦ norm_saddleOp_sub_le_coarse hF hf hρ.le hσ.le hx ha hb)
  refine ⟨u, ⟨hu_vi.1, (isSaddlePointOn_regPsi_iff_vi hY_conv hF hf hρ.le hσ.le hx hu_vi.1).mpr
    hu_vi⟩, fun v hv ↦ hu_uniq v
    ((isSaddlePointOn_regPsi_iff_vi hY_conv hF hf hρ.le hσ.le hx hv.1).mp hv.2)⟩

/-- Membership `uStar F f Y ρ σ x ∈ prodSetLp Y Y`. -/
theorem uStar_mem {X : Set E₁} {Y : Set E₂} {F f : E₁ → E₂ → ℝ} {L_F L_f μ : ℝ}
    (hY_cl : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hF : IsUpperPboObjective X Y F L_F μ) (hf : IsLowerPboObjective X Y f L_f)
    {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) {x : E₁} (hx : x ∈ X) :
    uStar F f Y ρ σ x ∈ prodSetLp Y Y := by
  have hex := (existsUnique_saddlePoint hY_cl hY_conv hF hf hρ hσ hx).exists
  rw [uStar_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.choose_spec.1

/-- Membership `yStar F f Y ρ σ x ∈ Y`. -/
theorem yStar_mem {X : Set E₁} {Y : Set E₂} {F f : E₁ → E₂ → ℝ} {L_F L_f μ : ℝ}
    (hY_cl : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hF : IsUpperPboObjective X Y F L_F μ) (hf : IsLowerPboObjective X Y f L_f)
    {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) {x : E₁} (hx : x ∈ X) :
    yStar F f Y ρ σ x ∈ Y :=
  (uStar_mem hY_cl hY_conv hF hf hρ hσ hx).1

/-- Membership `zStar F f Y ρ σ x ∈ Y`. -/
theorem zStar_mem {X : Set E₁} {Y : Set E₂} {F f : E₁ → E₂ → ℝ} {L_F L_f μ : ℝ}
    (hY_cl : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hF : IsUpperPboObjective X Y F L_F μ) (hf : IsLowerPboObjective X Y f L_f)
    {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) {x : E₁} (hx : x ∈ X) :
    zStar F f Y ρ σ x ∈ Y :=
  (uStar_mem hY_cl hY_conv hF hf hρ hσ hx).2

/-- Saddle-point property of `(yStar, zStar)`. -/
theorem isSaddlePointOn_uStar {X : Set E₁} {Y : Set E₂} {F f : E₁ → E₂ → ℝ} {L_F L_f μ : ℝ}
    (hY_cl : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hF : IsUpperPboObjective X Y F L_F μ) (hf : IsLowerPboObjective X Y f L_f)
    {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) {x : E₁} (hx : x ∈ X) :
    IsSaddlePointOn Y Y (fun z y ↦ regPsi F f ρ σ x y z)
      (zStar F f Y ρ σ x) (yStar F f Y ρ σ x) := by
  have hex := (existsUnique_saddlePoint hY_cl hY_conv hF hf hρ hσ hx).exists
  rw [yStar_def, zStar_def, uStar_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.choose_spec.2

/-- First-order variational inequality optimality for `uStar`. -/
theorem isVariationalInequalitySol_uStar {X : Set E₁} {Y : Set E₂} {F f : E₁ → E₂ → ℝ}
    {L_F L_f μ : ℝ} (hY_cl : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hF : IsUpperPboObjective X Y F L_F μ) (hf : IsLowerPboObjective X Y f L_f)
    {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) {x : E₁} (hx : x ∈ X) :
    GameTheory.IsVariationalInequalitySol (prodSetLp Y Y) (saddleOp F f ρ σ x)
      (uStar F f Y ρ σ x) :=
  (isSaddlePointOn_regPsi_iff_vi hY_conv hF hf hρ.le hσ.le hx
    (uStar_mem hY_cl hY_conv hF hf hρ hσ hx)).mp
    (isSaddlePointOn_uStar hY_cl hY_conv hF hf hρ hσ hx)

/-- Normal-cone first-order optimality `-T_{ρ,σ}(x, u*) ∈ N_{Y×Y}(u*)`. -/
theorem neg_saddleOp_mem_normalCone {X : Set E₁} {Y : Set E₂} {F f : E₁ → E₂ → ℝ}
    {L_F L_f μ : ℝ} (hY_cl : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hF : IsUpperPboObjective X Y F L_F μ) (hf : IsLowerPboObjective X Y f L_f)
    {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) {x : E₁} (hx : x ∈ X) :
    -saddleOp F f ρ σ x (uStar F f Y ρ σ x) ∈
      Optimization.normalCone (prodSetLp Y Y) (uStar F f Y ρ σ x) := by
  have hvi := isVariationalInequalitySol_uStar hY_cl hY_conv hF hf hρ hσ hx
  rw [Optimization.mem_normalCone_iff]
  refine ⟨hvi.1, fun w hw ↦ ?_⟩
  rw [inner_neg_left]
  linarith [hvi.2 w hw]

/-- `yStar` maximizes `y ↦ ψ_{ρ,σ}(x, y, zStar)` over `Y`. -/
theorem regPsi_le_saddlePoint {X : Set E₁} {Y : Set E₂} {F f : E₁ → E₂ → ℝ} {L_F L_f μ : ℝ}
    (hY_cl : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hF : IsUpperPboObjective X Y F L_F μ) (hf : IsLowerPboObjective X Y f L_f)
    {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) {x : E₁} (hx : x ∈ X) {y : E₂} (hy : y ∈ Y) :
    regPsi F f ρ σ x y (zStar F f Y ρ σ x) ≤
      regPsi F f ρ σ x (yStar F f Y ρ σ x) (zStar F f Y ρ σ x) :=
  (isSaddlePointOn_uStar hY_cl hY_conv hF hf hρ hσ hx)
    (zStar F f Y ρ σ x) (zStar_mem hY_cl hY_conv hF hf hρ hσ hx) y hy

/-- `zStar` minimizes `z ↦ ψ_{ρ,σ}(x, yStar, z)` over `Y`. -/
theorem saddlePoint_le_regPsi {X : Set E₁} {Y : Set E₂} {F f : E₁ → E₂ → ℝ} {L_F L_f μ : ℝ}
    (hY_cl : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hF : IsUpperPboObjective X Y F L_F μ) (hf : IsLowerPboObjective X Y f L_f)
    {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) {x : E₁} (hx : x ∈ X) {z : E₂} (hz : z ∈ Y) :
    regPsi F f ρ σ x (yStar F f Y ρ σ x) (zStar F f Y ρ σ x) ≤
      regPsi F f ρ σ x (yStar F f Y ρ σ x) z :=
  (isSaddlePointOn_uStar hY_cl hY_conv hF hf hρ hσ hx)
    z hz (yStar F f Y ρ σ x) (yStar_mem hY_cl hY_conv hF hf hρ hσ hx)

/-- Boundedness above of `y ↦ ψ_{ρ,σ}(x, y, z)` on `Y`. -/
theorem bddAbove_regPsi_y {X : Set E₁} {Y : Set E₂} {F f : E₁ → E₂ → ℝ} {L_F L_f μ : ℝ}
    (hF : IsUpperPboObjective X Y F L_F μ) (hf : IsLowerPboObjective X Y f L_f)
    {ρ : ℝ} (hρ : 0 < ρ) (σ : ℝ) {x : E₁} (hx : x ∈ X) (z : E₂) :
    BddAbove ((fun y ↦ regPsi F f ρ σ x y z) '' Y) := by
  have hcont : Continuous (fun y ↦ regPsi F f ρ σ x y z) := by
    have hFc : Continuous (F x) :=
      (continuous_uncurryLp hF.contDiff).comp
        ((WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.continuous.comp
          (continuous_const.prodMk continuous_id))
    have hfc : Continuous (f x) :=
      (continuous_uncurryLp hf.contDiff).comp
        ((WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.continuous.comp
          (continuous_const.prodMk continuous_id))
    simp_rw [regPsi_def]
    fun_prop
  exact Optimization.bddAbove_image_of_strongConcaveOn hcont.continuousOn
    (strongConcaveOn_regPsi_y hF hf hρ.le σ hx z) hF.mu_pos

/-- Boundedness below of `z ↦ ψ_{ρ,σ}(x, y, z)` on `Y`. -/
theorem bddBelow_regPsi_z {X : Set E₁} {Y : Set E₂} (F : E₁ → E₂ → ℝ) {f : E₁ → E₂ → ℝ}
    {L_f : ℝ} (hf : IsLowerPboObjective X Y f L_f) {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ)
    {x : E₁} (hx : x ∈ X) (y : E₂) :
    BddBelow ((fun z ↦ regPsi F f ρ σ x y z) '' Y) := by
  have hcont : Continuous (fun z ↦ -(regPsi F f ρ σ x y z)) := by
    have hfc : Continuous (f x) :=
      (continuous_uncurryLp hf.contDiff).comp
        ((WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.continuous.comp
          (continuous_const.prodMk continuous_id))
    simp_rw [regPsi_def]
    fun_prop
  have hsc : StrongConcaveOn Y σ (fun z ↦ -(regPsi F f ρ σ x y z)) := by
    change StrongConcaveOn Y σ (-(fun z ↦ regPsi F f ρ σ x y z))
    rw [Optimization.strongConcaveOn_iff_strongConvexOn_neg, neg_neg]
    exact strongConvexOn_regPsi_z F hf hρ.le σ hx y
  obtain ⟨M, hM⟩ := Optimization.bddAbove_image_of_strongConcaveOn hcont.continuousOn hsc hσ
  refine ⟨-M, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have h := hM ⟨z, hz, rfl⟩
  dsimp only at h
  linarith

/-- Evaluation of `φ_{ρ,σ}(x)` at the unique saddle point `(y*_{ρ,σ}(x), z*_{ρ,σ}(x))`. -/
theorem smoothPhi_eq_eval_saddlePoint {X : Set E₁} {Y : Set E₂} {F f : E₁ → E₂ → ℝ}
    {L_F L_f μ : ℝ} (hY_cl : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hF : IsUpperPboObjective X Y F L_F μ) (hf : IsLowerPboObjective X Y f L_f)
    {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) {x : E₁} (hx : x ∈ X) :
    smoothPhi F f Y ρ σ x =
      regPsi F f ρ σ x (yStar F f Y ρ σ x) (zStar F f Y ρ σ x) := by
  rw [smoothPhi_def]
  exact GameTheory.minimaxValue_eq_of_isSaddlePointOn
    (zStar_mem hY_cl hY_conv hF hf hρ hσ hx)
    (yStar_mem hY_cl hY_conv hF hf hρ hσ hx)
    (isSaddlePointOn_uStar hY_cl hY_conv hF hf hρ hσ hx)
    (fun z _ ↦ bddAbove_regPsi_y hF hf hρ σ hx z)

/-- Minimax–maximin interchange for `φ_{ρ,σ}(x)`:
`min_{z ∈ Y} max_{y ∈ Y} ψ_{ρ,σ}(x, y, z) = max_{y ∈ Y} min_{z ∈ Y} ψ_{ρ,σ}(x, y, z)`. -/
theorem smoothPhi_eq_maximin {X : Set E₁} {Y : Set E₂} {F f : E₁ → E₂ → ℝ}
    {L_F L_f μ : ℝ} (hY_cl : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hF : IsUpperPboObjective X Y F L_F μ) (hf : IsLowerPboObjective X Y f L_f)
    {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) {x : E₁} (hx : x ∈ X) :
    smoothPhi F f Y ρ σ x =
      GameTheory.maximinValue Y Y (fun z y ↦ regPsi F f ρ σ x y z) := by
  rw [smoothPhi_def]
  exact (GameTheory.maximinValue_eq_minimaxValue_of_isSaddlePointOn
    (zStar_mem hY_cl hY_conv hF hf hρ hσ hx)
    (yStar_mem hY_cl hY_conv hF hf hρ hσ hx)
    (isSaddlePointOn_uStar hY_cl hY_conv hF hf hρ hσ hx)
    (fun y _ ↦ bddBelow_regPsi_z F hf hρ hσ hx y)
    (fun z _ ↦ bddAbove_regPsi_y hF hf hρ σ hx z)).symm

end WellPosedness

end Papers.arxiv_2509_26240
