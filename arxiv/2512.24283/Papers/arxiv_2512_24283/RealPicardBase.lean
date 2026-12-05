module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander I. Bufetov, Ilya I. Zavolokin,
   "On the Picard-Lindelöf Argument and the Banach-Caccioppoli Contraction Mapping Principle",
   arXiv:2512.24283, https://arxiv.org/abs/2512.24283. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Base Curve Space and Integral Operator for the Real Picard-Lindelöf Theorem

Formalization of Section 3.1 of A. I. Bufetov and I. I. Zavolokin,
*On the Picard-Lindelöf Argument and the Banach-Caccioppoli Contraction Mapping Principle*
(`arXiv:2512.24283`, `Picard-301225.tex`, lines 200–252), over a
general real Banach space `E`:

1. **Space-time parallelepiped and interval radius**: `realSpaceTimeBox`, `picardRadius`, and the
   Lipschitz/boundedness hypothesis bundle `RealPicardHyp`.
2. **Base curve space `H_0`**: `RealPicardBase` of continuous curves
   `y : [t₀ - α, t₀ + α] → E` with `y t₀ = y₀` and `‖y t - y₀‖ ≤ b`, equipped with its uniform
   `MetricSpace` and `CompleteSpace` instances.
3. **Picard integral operator `P : H_0 → H_0`**: `realPicardOp`, evaluation identities
   `realPicardOp_apply` and `realPicardOp_apply_proj`, ball confinement
   `norm_realPicardOp_sub_y₀_le`, and uniform Lipschitz bound `dist_realPicardOp_le`.

## Main declarations

- `Papers.«arxiv-2512.24283».realSpaceTimeBox`
- `Papers.«arxiv-2512.24283».picardRadius`
- `Papers.«arxiv-2512.24283».RealPicardHyp`
- `Papers.«arxiv-2512.24283».RealPicardBase`
- `Papers.«arxiv-2512.24283».realPicardOp`
- `Papers.«arxiv-2512.24283».realPicardOp_apply`
- `Papers.«arxiv-2512.24283».realPicardOp_apply_proj`
- `Papers.«arxiv-2512.24283».norm_realPicardOp_sub_y₀_le`
- `Papers.«arxiv-2512.24283».dist_realPicardOp_le`

## Source correspondence

- `Picard-301225.tex`, Section 3.1 (`\label{rem:5}`,
  `\label{Picard operator}`, lines 203–252): `realSpaceTimeBox`, `picardRadius`, `RealPicardHyp`,
  `RealPicardBase`, `realPicardOp`, `realPicardOp_apply`, `norm_realPicardOp_sub_y₀_le`,
  `dist_realPicardOp_le`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_24283

open Filter Topology

section BoxAndRadius

/-- The closed space-time parallelepiped `[t₀ - a, t₀ + a] × Metric.closedBall y₀ b`. -/
def realSpaceTimeBox {E : Type*} [NormedAddCommGroup E]
    (t₀ : ℝ) (y₀ : E) (a b : ℝ) : Set (ℝ × E) :=
  Set.Icc (t₀ - a) (t₀ + a) ×ˢ Metric.closedBall y₀ b

@[simp]
theorem realSpaceTimeBox_def {E : Type*} [NormedAddCommGroup E]
    (t₀ : ℝ) (y₀ : E) (a b : ℝ) :
    realSpaceTimeBox t₀ y₀ a b = Set.Icc (t₀ - a) (t₀ + a) ×ˢ Metric.closedBall y₀ b :=
  rfl

/-- The Picard interval half-width `min a (b / M)`. -/
noncomputable def picardRadius (a b M : ℝ) : ℝ :=
  min a (b / M)

theorem picardRadius_def (a b M : ℝ) : picardRadius a b M = min a (b / M) :=
  rfl

/-- Positivity of `picardRadius a b M` when `a, b, M > 0`. -/
theorem picardRadius_pos {a b M : ℝ} (ha : 0 < a) (hb : 0 < b) (hM : 0 < M) :
    0 < picardRadius a b M :=
  lt_min ha (div_pos hb hM)

/-- Upper bound `picardRadius a b M ≤ a`. -/
theorem picardRadius_le_left (a b M : ℝ) : picardRadius a b M ≤ a :=
  min_le_left a (b / M)

/-- Upper bound `picardRadius a b M ≤ b / M`. -/
theorem picardRadius_le_div (a b M : ℝ) : picardRadius a b M ≤ b / M :=
  min_le_right a (b / M)

/-- Product bound `picardRadius a b M * M ≤ b` for `0 < M`. -/
theorem picardRadius_mul_le {a b M : ℝ} (hM : 0 < M) : picardRadius a b M * M ≤ b :=
  (mul_le_mul_of_nonneg_right (picardRadius_le_div a b M) hM.le).trans_eq (div_mul_cancel₀ b hM.ne')

/-- Hypotheses for the real Banach-space Picard-Lindelöf setup on `realSpaceTimeBox t₀ y₀ a b`:
positivity of `a, b, M`, nonnegativity of `L`, joint continuity of `f`, spatial `L`-Lipschitz
continuity in `y`, and uniform norm bound `‖f t y‖ ≤ M`. -/
structure RealPicardHyp {E : Type*} [NormedAddCommGroup E]
    (f : ℝ → E → E) (t₀ : ℝ) (y₀ : E) (a b L M : ℝ) : Prop where
  /-- Positive time half-width `a`. -/
  a_pos : 0 < a
  /-- Positive spatial ball radius `b`. -/
  b_pos : 0 < b
  /-- Nonnegative spatial Lipschitz constant `L`. -/
  L_nonneg : 0 ≤ L
  /-- Positive uniform norm bound `M`. -/
  M_pos : 0 < M
  /-- Joint continuity of `(t, y) ↦ f t y` on the space-time parallelepiped. -/
  continuousOn : ContinuousOn (Function.uncurry f) (realSpaceTimeBox t₀ y₀ a b)
  /-- Spatial `L`-Lipschitz continuity in the second argument on `realSpaceTimeBox t₀ y₀ a b`. -/
  lipschitzOn :
    ∀ t ∈ Set.Icc (t₀ - a) (t₀ + a),
      ∀ y₁ ∈ Metric.closedBall y₀ b, ∀ y₂ ∈ Metric.closedBall y₀ b,
        ‖f t y₁ - f t y₂‖ ≤ L * ‖y₁ - y₂‖
  /-- Uniform norm bound `‖f t y‖ ≤ M` on `realSpaceTimeBox t₀ y₀ a b`. -/
  norm_le :
    ∀ t ∈ Set.Icc (t₀ - a) (t₀ + a), ∀ y ∈ Metric.closedBall y₀ b, ‖f t y‖ ≤ M

/-- Positivity of `picardRadius a b M` under `RealPicardHyp`. -/
theorem RealPicardHyp.picardRadius_pos {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E → E} {t₀ : ℝ} {y₀ : E} {a b L M : ℝ}
    (hf : RealPicardHyp f t₀ y₀ a b L M) : 0 < picardRadius a b M :=
  Papers.arxiv_2512_24283.picardRadius_pos hf.a_pos hf.b_pos hf.M_pos

end BoxAndRadius

section BaseSpace

/-- The base Banach curve space `H_0` of continuous maps
`y : [t₀ - picardRadius a b M, t₀ + picardRadius a b M] → E` satisfying `y t₀ = y₀` and
`‖y t - y₀‖ ≤ b` on the interval. -/
@[ext]
structure RealPicardBase {E : Type*} [NormedAddCommGroup E]
    (t₀ : ℝ) (y₀ : E) (a b M : ℝ) where
  /-- Underlying continuous curve on `[t₀ - picardRadius a b M, t₀ + picardRadius a b M]`. -/
  toFun : C(Set.Icc (t₀ - picardRadius a b M) (t₀ + picardRadius a b M), E)
  /-- Initial condition `y t = y₀` whenever `t.1 = t₀`. -/
  at_t₀ : ∀ t : Set.Icc (t₀ - picardRadius a b M) (t₀ + picardRadius a b M),
    t.1 = t₀ → toFun t = y₀
  /-- Confinement `‖y t - y₀‖ ≤ b` across the interval. -/
  mem_closedBall : ∀ t : Set.Icc (t₀ - picardRadius a b M) (t₀ + picardRadius a b M),
    ‖toFun t - y₀‖ ≤ b

/-- Coercion of `RealPicardBase t₀ y₀ a b M` to an underlying function on
`Set.Icc (t₀ - picardRadius a b M) (t₀ + picardRadius a b M)`. -/
instance {E : Type*} [NormedAddCommGroup E] (t₀ : ℝ) (y₀ : E) (a b M : ℝ) :
    CoeFun (RealPicardBase t₀ y₀ a b M)
      (fun _ ↦ Set.Icc (t₀ - picardRadius a b M) (t₀ + picardRadius a b M) → E) where
  coe y := y.toFun

/-- Pointwise extensionality for `RealPicardBase`. -/
@[ext]
theorem RealPicardBase.ext_apply {E : Type*} [NormedAddCommGroup E]
    {t₀ : ℝ} {y₀ : E} {a b M : ℝ} {x y : RealPicardBase t₀ y₀ a b M}
    (h : ∀ t, x t = y t) : x = y :=
  RealPicardBase.ext (DFunLike.ext x.toFun y.toFun h)

/-- Constant curve `t ↦ y₀` in `RealPicardBase t₀ y₀ a b M` when `0 ≤ b`. -/
def RealPicardBase.const {E : Type*} [NormedAddCommGroup E]
    {t₀ : ℝ} {y₀ : E} {a b M : ℝ} (hb : 0 ≤ b) : RealPicardBase t₀ y₀ a b M where
  toFun := ContinuousMap.const _ y₀
  at_t₀ _ _ := rfl
  mem_closedBall _ := by
    rw [ContinuousMap.const_apply, sub_self, norm_zero]
    exact hb

@[simp]
theorem RealPicardBase.const_apply {E : Type*} [NormedAddCommGroup E]
    {t₀ : ℝ} {y₀ : E} {a b M : ℝ} (hb : 0 ≤ b)
    (t : Set.Icc (t₀ - picardRadius a b M) (t₀ + picardRadius a b M)) :
    RealPicardBase.const (t₀ := t₀) (y₀ := y₀) (a := a) (b := b) (M := M) hb t = y₀ :=
  rfl

instance {E : Type*} [NormedAddCommGroup E] (t₀ : ℝ) (y₀ : E) (a b M : ℝ) [Fact (0 ≤ b)] :
    Inhabited (RealPicardBase t₀ y₀ a b M) :=
  ⟨RealPicardBase.const Fact.out⟩

/-- Injectivity of the forgetful map `RealPicardBase.toFun`. -/
theorem RealPicardBase.toFun_injective {E : Type*} [NormedAddCommGroup E]
    (t₀ : ℝ) (y₀ : E) (a b M : ℝ) :
    Function.Injective (@RealPicardBase.toFun E _ t₀ y₀ a b M) :=
  fun _ _ h ↦ RealPicardBase.ext h

/-- Uniform `MetricSpace` structure on `RealPicardBase t₀ y₀ a b M` induced from
`C(Set.Icc (t₀ - picardRadius a b M) (t₀ + picardRadius a b M), E)`. -/
noncomputable instance instMetricSpaceRealPicardBase {E : Type*} [NormedAddCommGroup E]
    (t₀ : ℝ) (y₀ : E) (a b M : ℝ) :
    MetricSpace (RealPicardBase t₀ y₀ a b M) :=
  MetricSpace.induced RealPicardBase.toFun
    (RealPicardBase.toFun_injective t₀ y₀ a b M) inferInstance

private lemma dist_realPicardBase_eq {E : Type*} [NormedAddCommGroup E]
    {t₀ : ℝ} {y₀ : E} {a b M : ℝ} (x y : RealPicardBase t₀ y₀ a b M) :
    dist x y = dist x.toFun y.toFun := rfl

private lemma isClosed_range_realPicardBase_toFun {E : Type*} [NormedAddCommGroup E]
    (t₀ : ℝ) (y₀ : E) (a b M : ℝ) :
    IsClosed (Set.range (@RealPicardBase.toFun E _ t₀ y₀ a b M)) := by
  have hrange : Set.range (@RealPicardBase.toFun E _ t₀ y₀ a b M) =
      (⋂ t : Set.Icc (t₀ - picardRadius a b M) (t₀ + picardRadius a b M),
        ⋂ (_ : t.1 = t₀), {g | g t = y₀}) ∩
      (⋂ t : Set.Icc (t₀ - picardRadius a b M) (t₀ + picardRadius a b M),
        {g | ‖g t - y₀‖ ≤ b}) := by
    ext g
    simp only [Set.mem_range, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨by rintro ⟨y, rfl⟩; exact ⟨y.at_t₀, y.mem_closedBall⟩,
      by rintro ⟨h1, h2⟩; exact ⟨⟨g, h1, h2⟩, rfl⟩⟩
  rw [hrange]
  refine (isClosed_iInter fun t ↦ isClosed_iInter fun _ ↦
    isClosed_singleton.preimage (continuous_eval_const t)).inter (isClosed_iInter fun t ↦ ?_)
  exact isClosed_le ((continuous_norm.comp (continuous_sub_right y₀)).comp
    (continuous_eval_const t)) continuous_const

/-- Completeness of `RealPicardBase t₀ y₀ a b M` as a closed subspace of the Banach space
`C(Set.Icc (t₀ - picardRadius a b M) (t₀ + picardRadius a b M), E)`. -/
instance instCompleteSpaceRealPicardBase {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (t₀ : ℝ) (y₀ : E) (a b M : ℝ) :
    CompleteSpace (RealPicardBase t₀ y₀ a b M) := by
  have : CompleteSpace (Set.range (@RealPicardBase.toFun E _ t₀ y₀ a b M)) :=
    (isClosed_range_realPicardBase_toFun t₀ y₀ a b M).completeSpace_coe
  let e : RealPicardBase t₀ y₀ a b M ≃ᵢ Set.range (@RealPicardBase.toFun E _ t₀ y₀ a b M) :=
    { toEquiv := Equiv.ofInjective RealPicardBase.toFun (RealPicardBase.toFun_injective t₀ y₀ a b M)
      isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl }
  exact e.completeSpace_iff.mpr inferInstance

/-- Pointwise norm difference is bounded by the uniform distance on `RealPicardBase`. -/
theorem RealPicardBase.norm_sub_le_dist {E : Type*} [NormedAddCommGroup E]
    {t₀ : ℝ} {y₀ : E} {a b M : ℝ} (x y : RealPicardBase t₀ y₀ a b M)
    (t : Set.Icc (t₀ - picardRadius a b M) (t₀ + picardRadius a b M)) :
    ‖x t - y t‖ ≤ dist x y := by
  rw [dist_realPicardBase_eq, ← dist_eq_norm]
  exact ContinuousMap.dist_apply_le_dist (f := x.toFun) (g := y.toFun) t

/-- Uniform distance bound on `RealPicardBase` from a pointwise bound `c ≥ 0`. -/
theorem RealPicardBase.dist_le_of_forall {E : Type*} [NormedAddCommGroup E]
    {t₀ : ℝ} {y₀ : E} {a b M : ℝ} {x y : RealPicardBase t₀ y₀ a b M} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ t, ‖x t - y t‖ ≤ c) : dist x y ≤ c := by
  rw [dist_realPicardBase_eq]
  exact (ContinuousMap.dist_le (f := x.toFun) (g := y.toFun) hc).mpr fun t ↦
    (dist_eq_norm _ _).trans_le (h t)

/-- Clamping projection `ℝ → [t₀ - α, t₀ + α]` for `0 < α`. -/
noncomputable def realIntervalProj (t₀ α : ℝ) (hα : 0 < α) (s : ℝ) :
    Set.Icc (t₀ - α) (t₀ + α) :=
  Set.projIcc (t₀ - α) (t₀ + α) (by linarith) s

/-- Continuity of the interval projection `realIntervalProj t₀ α hα`. -/
theorem continuous_realIntervalProj (t₀ α : ℝ) (hα : 0 < α) :
    Continuous (realIntervalProj t₀ α hα) :=
  continuous_projIcc (h := by linarith)

/-- `realIntervalProj t₀ α hα s` fixes every `s ∈ Set.uIcc t₀ u` when
`u ∈ [t₀ - α, t₀ + α]`. -/
theorem realIntervalProj_coe_of_mem_uIcc {t₀ α u s : ℝ} (hα : 0 < α)
    (hu : u ∈ Set.Icc (t₀ - α) (t₀ + α)) (hs : s ∈ Set.uIcc t₀ u) :
    (realIntervalProj t₀ α hα s).1 = s := by
  have ht₀ : t₀ ∈ Set.Icc (t₀ - α) (t₀ + α) := ⟨by linarith, by linarith⟩
  exact congrArg Subtype.val
    (Set.projIcc_of_mem (by linarith) (Set.uIcc_subset_Icc ht₀ hu hs))

/-- Every point `t ∈ [t₀ - α, t₀ + α]` satisfies `|t.1 - t₀| ≤ α`. -/
theorem abs_sub_t₀_le_radius {t₀ α : ℝ} (t : Set.Icc (t₀ - α) (t₀ + α)) :
    |t.1 - t₀| ≤ α :=
  abs_le.mpr ⟨by linarith [t.2.1], by linarith [t.2.2]⟩

/-- The projected point `(proj s, y (proj s))` lies inside `realSpaceTimeBox t₀ y₀ a b`. -/
theorem realPicardProj_mem_box {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E → E} {t₀ : ℝ} {y₀ : E} {a b L M : ℝ}
    (hf : RealPicardHyp f t₀ y₀ a b L M) (y : RealPicardBase t₀ y₀ a b M) (s : ℝ) :
    ((realIntervalProj t₀ (picardRadius a b M) hf.picardRadius_pos s).1,
      y (realIntervalProj t₀ (picardRadius a b M) hf.picardRadius_pos s)) ∈
      realSpaceTimeBox t₀ y₀ a b := by
  have hp := (realIntervalProj t₀ (picardRadius a b M) hf.picardRadius_pos s).2
  have hle := picardRadius_le_left a b M
  refine ⟨⟨by linarith [hp.1], by linarith [hp.2]⟩, ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact y.mem_closedBall _

/-- Continuity of the projected integrand `s ↦ f (proj s) (y (proj s))` on `ℝ`. -/
theorem continuous_realPicardIntegrand {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E → E} {t₀ : ℝ} {y₀ : E} {a b L M : ℝ}
    (hf : RealPicardHyp f t₀ y₀ a b L M) (y : RealPicardBase t₀ y₀ a b M) :
    Continuous (fun s : ℝ ↦
      f (realIntervalProj t₀ (picardRadius a b M) hf.picardRadius_pos s).1
        (y (realIntervalProj t₀ (picardRadius a b M) hf.picardRadius_pos s))) := by
  have hproj := continuous_realIntervalProj t₀ (picardRadius a b M) hf.picardRadius_pos
  have hpair :=
    Continuous.prodMk (continuous_subtype_val.comp hproj) (y.toFun.continuous.comp hproj)
  exact hf.continuousOn.comp_continuous hpair (realPicardProj_mem_box hf y)

/-- Pointwise integral deviation bound before packaging into `realPicardOp`. -/
theorem norm_picard_integral_sub_y₀_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E → E} {t₀ : ℝ} {y₀ : E} {a b L M : ℝ}
    (hf : RealPicardHyp f t₀ y₀ a b L M) (y : RealPicardBase t₀ y₀ a b M)
    (t : Set.Icc (t₀ - picardRadius a b M) (t₀ + picardRadius a b M)) :
    ‖(y₀ + ∫ s in t₀..t.1,
      f (realIntervalProj t₀ (picardRadius a b M) hf.picardRadius_pos s).1
        (y (realIntervalProj t₀ (picardRadius a b M) hf.picardRadius_pos s))) - y₀‖ ≤
      M * |t.1 - t₀| := by
  rw [add_sub_cancel_left]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun s _ ↦ ?_
  have hm := realPicardProj_mem_box hf y s
  exact hf.norm_le _ hm.1 _ hm.2

/-- The Picard integral operator `P : H_0 → H_0` sending `y` to
`t ↦ y₀ + ∫ s in t₀..t, f s (y (proj s))`. -/
noncomputable def realPicardOp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E → E} {t₀ : ℝ} {y₀ : E} {a b L M : ℝ}
    (hf : RealPicardHyp f t₀ y₀ a b L M) (y : RealPicardBase t₀ y₀ a b M) :
    RealPicardBase t₀ y₀ a b M where
  toFun :=
    { toFun := fun t ↦ y₀ + ∫ s in t₀..t.1,
        f (realIntervalProj t₀ (picardRadius a b M) hf.picardRadius_pos s).1
          (y (realIntervalProj t₀ (picardRadius a b M) hf.picardRadius_pos s))
      continuous_toFun := by
        have hint : ∀ u v : ℝ, IntervalIntegrable
            (fun s ↦ f (realIntervalProj t₀ (picardRadius a b M) hf.picardRadius_pos s).1
              (y (realIntervalProj t₀ (picardRadius a b M) hf.picardRadius_pos s)))
            MeasureTheory.volume u v :=
          fun u v ↦ (continuous_realPicardIntegrand hf y).intervalIntegrable u v
        exact continuous_const.add
          ((intervalIntegral.continuous_primitive hint t₀).comp continuous_subtype_val) }
  at_t₀ t ht := by
    change y₀ + ∫ s in t₀..t.1,
      f (realIntervalProj t₀ (picardRadius a b M) hf.picardRadius_pos s).1
        (y (realIntervalProj t₀ (picardRadius a b M) hf.picardRadius_pos s)) = y₀
    simp [ht]
  mem_closedBall t :=
    (norm_picard_integral_sub_y₀_le hf y t).trans
      ((mul_le_mul_of_nonneg_left (abs_sub_t₀_le_radius t) hf.M_pos.le).trans
        ((mul_comm M _).trans_le (picardRadius_mul_le hf.M_pos)))

/-- Projected evaluation formula for `realPicardOp`. -/
theorem realPicardOp_apply_proj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E → E} {t₀ : ℝ} {y₀ : E} {a b L M : ℝ}
    (hf : RealPicardHyp f t₀ y₀ a b L M) (y : RealPicardBase t₀ y₀ a b M)
    (t : Set.Icc (t₀ - picardRadius a b M) (t₀ + picardRadius a b M)) :
    (realPicardOp hf y) t = y₀ + ∫ s in t₀..t.1,
      f (realIntervalProj t₀ (picardRadius a b M) hf.picardRadius_pos s).1
        (y (realIntervalProj t₀ (picardRadius a b M) hf.picardRadius_pos s)) :=
  rfl

/-- Evaluation formula for the Picard operator `realPicardOp`. -/
theorem realPicardOp_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E → E} {t₀ : ℝ} {y₀ : E} {a b L M : ℝ}
    (hf : RealPicardHyp f t₀ y₀ a b L M) (y : RealPicardBase t₀ y₀ a b M)
    (t : Set.Icc (t₀ - picardRadius a b M) (t₀ + picardRadius a b M)) :
    (realPicardOp hf y) t = y₀ + ∫ s in t₀..t.1,
      f s (y (realIntervalProj t₀ (picardRadius a b M) hf.picardRadius_pos s)) := by
  rw [realPicardOp_apply_proj]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [realIntervalProj_coe_of_mem_uIcc hf.picardRadius_pos t.2 hs]

/-- Pointwise deviation bound `‖(realPicardOp hf y) t - y₀‖ ≤ M * |t.1 - t₀|`. -/
theorem norm_realPicardOp_sub_y₀_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E → E} {t₀ : ℝ} {y₀ : E} {a b L M : ℝ}
    (hf : RealPicardHyp f t₀ y₀ a b L M) (y : RealPicardBase t₀ y₀ a b M)
    (t : Set.Icc (t₀ - picardRadius a b M) (t₀ + picardRadius a b M)) :
    ‖(realPicardOp hf y) t - y₀‖ ≤ M * |t.1 - t₀| :=
  norm_picard_integral_sub_y₀_le hf y t

/-- Uniform Lipschitz bound `dist (realPicardOp hf x) (realPicardOp hf y) ≤ α * L * dist x y`
on the base space `H_0`. -/
theorem dist_realPicardOp_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E → E} {t₀ : ℝ} {y₀ : E} {a b L M : ℝ}
    (hf : RealPicardHyp f t₀ y₀ a b L M) (x y : RealPicardBase t₀ y₀ a b M) :
    dist (realPicardOp hf x) (realPicardOp hf y) ≤
      picardRadius a b M * L * dist x y := by
  let proj := realIntervalProj t₀ (picardRadius a b M) hf.picardRadius_pos
  have hnonneg : 0 ≤ picardRadius a b M * L * dist x y :=
    mul_nonneg (mul_nonneg hf.picardRadius_pos.le hf.L_nonneg) dist_nonneg
  refine RealPicardBase.dist_le_of_forall hnonneg fun t ↦ ?_
  have hx_int : IntervalIntegrable _ MeasureTheory.volume t₀ t.1 :=
    (continuous_realPicardIntegrand hf x).intervalIntegrable t₀ t.1
  have hy_int : IntervalIntegrable _ MeasureTheory.volume t₀ t.1 :=
    (continuous_realPicardIntegrand hf y).intervalIntegrable t₀ t.1
  rw [realPicardOp_apply_proj, realPicardOp_apply_proj, add_sub_add_left_eq_sub,
    ← intervalIntegral.integral_sub hx_int hy_int]
  have hconst : ‖∫ s in t₀..t.1, (f (proj s).1 (x (proj s)) - f (proj s).1 (y (proj s)))‖ ≤
      (L * dist x y) * |t.1 - t₀| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s _ ↦ ?_
    have hmx := realPicardProj_mem_box hf x s
    have hmy := realPicardProj_mem_box hf y s
    exact (hf.lipschitzOn _ hmx.1 _ hmx.2 _ hmy.2).trans
      (mul_le_mul_of_nonneg_left (x.norm_sub_le_dist y _) hf.L_nonneg)
  exact hconst.trans
    ((mul_le_mul_of_nonneg_left (abs_sub_t₀_le_radius t)
      (mul_nonneg hf.L_nonneg dist_nonneg)).trans_eq (by ring))

end BaseSpace

end Papers.arxiv_2512_24283
