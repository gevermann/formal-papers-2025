module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kobos, Grzegorz Lewicki, "$2$-strong
   uniqueness of a best approximation and of minimal projections in complex polytope norms and
   their duals", arXiv:2504.03542, https://arxiv.org/abs/2504.03542, DOI:
   https://doi.org/10.1016/j.jat.2025.106245. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.BanachLocalTheory.ProjectionConstant
public import PaperLib.Analysis.Normed.StrongUniqueness
public import PaperLib.Analysis.NormedSpace.Auerbach
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.LinearAlgebra.Trace

import PaperLib.Analysis.BanachLocalTheory.Auerbach
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.StrongTopology
import Mathlib.Analysis.MeanInequalities
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Section 5a: Minimal Projections, Chalmers–Metcalf Operators, and $2$-Strong Uniqueness

Formalization of Section 5a (`L694–781`, plus `L118–119`) of Kobos and Lewicki, *$2$-strong
uniqueness of a best approximation and of minimal projections in complex polytope norms and their
duals*, under standard Lean axioms.
-/

namespace Papers.arxiv_2504_03542

open Metric Module Set
open scoped ENNReal NNReal

public section

/-! ### Minimal projections and best-approximation reduction -/

section LinearProjections

variable {𝕜 X : Type*}

/-- `P : X →L[𝕜] Y` is a linear projection onto `Y` if `P y = y` for every `y : Y`. -/
def IsLinearProj [Semiring 𝕜] [AddCommMonoid X] [TopologicalSpace X]
    [Module 𝕜 X] (Y : Submodule 𝕜 X) (P : X →L[𝕜] Y) : Prop := ∀ y : Y, P y = y

/-- Definitional characterization of `IsLinearProj`. -/
theorem isLinearProj_def [Semiring 𝕜] [AddCommMonoid X]
    [TopologicalSpace X] [Module 𝕜 X] (Y : Submodule 𝕜 X) (P : X →L[𝕜] Y) :
    IsLinearProj Y P ↔ ∀ y : Y, P y = y := Iff.rfl

/-- Characterization of `IsLinearProj`. -/
@[simp]
theorem isLinearProj_iff [Semiring 𝕜] [AddCommMonoid X]
    [TopologicalSpace X] [Module 𝕜 X] {Y : Submodule 𝕜 X} {P : X →L[𝕜] Y} :
    IsLinearProj Y P ↔ ∀ y : Y, P y = y := Iff.rfl

/-- Applying a linear projection to an element of `Y` fixes it. -/
theorem IsLinearProj.apply [Semiring 𝕜] [AddCommMonoid X]
    [TopologicalSpace X] [Module 𝕜 X] {Y : Submodule 𝕜 X} {P : X →L[𝕜] Y}
    (hP : IsLinearProj Y P) (y : Y) : P y = y := hP y

/-- The subspace `ℒ_Y(X, Y) = {L : X →L[𝕜] Y | ∀ y : Y, L y = 0}` annihilating `Y`. -/
def projAnnihilator [NormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (Y : Submodule 𝕜 X) : Submodule 𝕜 (X →L[𝕜] Y) where
  carrier := {L : X →L[𝕜] Y | ∀ y : Y, L y = 0}
  add_mem' h₁ h₂ y := by simp [h₁ y, h₂ y]
  zero_mem' _ := rfl
  smul_mem' c L hL y := by simp [hL y]

/-- Membership characterization for `projAnnihilator`. -/
@[simp]
theorem mem_projAnnihilator_iff [NormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {Y : Submodule 𝕜 X} {L : X →L[𝕜] Y} : L ∈ projAnnihilator Y ↔ ∀ y : Y, L y = 0 := Iff.rfl

variable [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- `P : X →L[𝕜] Y` is minimal if `‖P‖ ≤ ‖Q‖` for every linear projection `Q : X →L[𝕜] Y`. -/
def IsMinimalProj (Y : Submodule 𝕜 X) (P : X →L[𝕜] Y) : Prop :=
  IsLinearProj Y P ∧ ∀ Q : X →L[𝕜] Y, IsLinearProj Y Q → ‖P‖ ≤ ‖Q‖

/-- Definitional characterization of `IsMinimalProj`. -/
theorem isMinimalProj_def (Y : Submodule 𝕜 X) (P : X →L[𝕜] Y) :
    IsMinimalProj Y P ↔ IsLinearProj Y P ∧ ∀ Q : X →L[𝕜] Y, IsLinearProj Y Q → ‖P‖ ≤ ‖Q‖ :=
  Iff.rfl

/-- Characterization of `IsMinimalProj` in simp-normal form. -/
@[simp]
theorem isMinimalProj_iff {Y : Submodule 𝕜 X} {P : X →L[𝕜] Y} :
    IsMinimalProj Y P ↔
      (∀ y : Y, P y = y) ∧ ∀ Q : X →L[𝕜] Y, (∀ y : Y, Q y = y) → ‖P‖ ≤ ‖Q‖ := Iff.rfl

theorem IsMinimalProj.isLinearProj {Y : Submodule 𝕜 X} {P : X →L[𝕜] Y} (hP : IsMinimalProj Y P) :
    IsLinearProj Y P := hP.1

theorem IsMinimalProj.norm_le {Y : Submodule 𝕜 X} {P : X →L[𝕜] Y} (hP : IsMinimalProj Y P)
    {Q : X →L[𝕜] Y} (hQ : IsLinearProj Y Q) : ‖P‖ ≤ ‖Q‖ := hP.2 Q hQ

/-- `P : X →L[𝕜] Y` is `α`-strongly unique with constant `r` if `1 ≤ α`, `0 < r`, and
`‖P‖ ^ α + r * ‖Q - P‖ ^ α ≤ ‖Q‖ ^ α` for every linear projection `Q : X →L[𝕜] Y`. -/
def IsStronglyUniqueMinimalProjWith (Y : Submodule 𝕜 X) (α r : ℝ) (P : X →L[𝕜] Y) : Prop :=
  IsLinearProj Y P ∧ 1 ≤ α ∧ 0 < r ∧
    ∀ Q : X →L[𝕜] Y, IsLinearProj Y Q → ‖P‖ ^ α + r * ‖Q - P‖ ^ α ≤ ‖Q‖ ^ α

/-- Definitional characterization of `IsStronglyUniqueMinimalProjWith`. -/
theorem isStronglyUniqueMinimalProjWith_def (Y : Submodule 𝕜 X) (α r : ℝ) (P : X →L[𝕜] Y) :
    IsStronglyUniqueMinimalProjWith Y α r P ↔ IsLinearProj Y P ∧ 1 ≤ α ∧ 0 < r ∧
      ∀ Q : X →L[𝕜] Y, IsLinearProj Y Q → ‖P‖ ^ α + r * ‖Q - P‖ ^ α ≤ ‖Q‖ ^ α := Iff.rfl

/-- Characterization of `IsStronglyUniqueMinimalProjWith` in simp-normal form. -/
@[simp]
theorem isStronglyUniqueMinimalProjWith_iff {Y : Submodule 𝕜 X} {α r : ℝ} {P : X →L[𝕜] Y} :
    IsStronglyUniqueMinimalProjWith Y α r P ↔ (∀ y : Y, P y = y) ∧ 1 ≤ α ∧ 0 < r ∧
      ∀ Q : X →L[𝕜] Y, (∀ y : Y, Q y = y) → ‖P‖ ^ α + r * ‖Q - P‖ ^ α ≤ ‖Q‖ ^ α := Iff.rfl

/-- `P : X →L[𝕜] Y` is an `α`-strongly unique minimal projection if some `r > 0` witnesses
`IsStronglyUniqueMinimalProjWith Y α r P`. -/
def IsStronglyUniqueMinimalProj (Y : Submodule 𝕜 X) (α : ℝ) (P : X →L[𝕜] Y) : Prop :=
  ∃ r : ℝ, IsStronglyUniqueMinimalProjWith Y α r P

/-- Definitional characterization of `IsStronglyUniqueMinimalProj`. -/
theorem isStronglyUniqueMinimalProj_def (Y : Submodule 𝕜 X) (α : ℝ) (P : X →L[𝕜] Y) :
    IsStronglyUniqueMinimalProj Y α P ↔ ∃ r : ℝ, IsStronglyUniqueMinimalProjWith Y α r P :=
  Iff.rfl

/-- Characterization of `IsStronglyUniqueMinimalProj` in simp-normal form. -/
@[simp]
theorem isStronglyUniqueMinimalProj_iff {Y : Submodule 𝕜 X} {α : ℝ} {P : X →L[𝕜] Y} :
    IsStronglyUniqueMinimalProj Y α P ↔ (∀ y : Y, P y = y) ∧ 1 ≤ α ∧ ∃ r : ℝ, 0 < r ∧
      ∀ Q : X →L[𝕜] Y, (∀ y : Y, Q y = y) → ‖P‖ ^ α + r * ‖Q - P‖ ^ α ≤ ‖Q‖ ^ α :=
  ⟨fun ⟨r, hP, hα, hr, h⟩ ↦ ⟨hP, hα, r, hr, h⟩, fun ⟨hP, hα, r, hr, h⟩ ↦ ⟨r, hP, hα, hr, h⟩⟩

theorem IsStronglyUniqueMinimalProjWith.isLinearProj {Y : Submodule 𝕜 X} {α r : ℝ}
    {P : X →L[𝕜] Y} (h : IsStronglyUniqueMinimalProjWith Y α r P) : IsLinearProj Y P := h.1

theorem IsStronglyUniqueMinimalProjWith.one_le {Y : Submodule 𝕜 X} {α r : ℝ} {P : X →L[𝕜] Y}
    (h : IsStronglyUniqueMinimalProjWith Y α r P) : 1 ≤ α := h.2.1

theorem IsStronglyUniqueMinimalProjWith.pos {Y : Submodule 𝕜 X} {α r : ℝ} {P : X →L[𝕜] Y}
    (h : IsStronglyUniqueMinimalProjWith Y α r P) : 0 < r := h.2.2.1

theorem IsStronglyUniqueMinimalProjWith.le_of_isLinearProj {Y : Submodule 𝕜 X} {α r : ℝ}
    {P : X →L[𝕜] Y} (h : IsStronglyUniqueMinimalProjWith Y α r P) {Q : X →L[𝕜] Y}
    (hQ : IsLinearProj Y Q) : ‖P‖ ^ α + r * ‖Q - P‖ ^ α ≤ ‖Q‖ ^ α := h.2.2.2 Q hQ

theorem IsStronglyUniqueMinimalProjWith.isMinimalProj {Y : Submodule 𝕜 X} {α r : ℝ}
    {P : X →L[𝕜] Y} (h : IsStronglyUniqueMinimalProjWith Y α r P) : IsMinimalProj Y P := by
  refine ⟨h.isLinearProj, fun Q hQ ↦ (Real.rpow_le_rpow_iff (norm_nonneg P) (norm_nonneg Q)
    (by linarith [h.one_le])).mp ?_⟩
  have := mul_nonneg h.pos.le (Real.rpow_nonneg (norm_nonneg (Q - P)) α)
  linarith [h.le_of_isLinearProj hQ]

theorem IsStronglyUniqueMinimalProj.isLinearProj {Y : Submodule 𝕜 X} {α : ℝ} {P : X →L[𝕜] Y}
    (h : IsStronglyUniqueMinimalProj Y α P) : IsLinearProj Y P := h.choose_spec.isLinearProj

theorem IsStronglyUniqueMinimalProj.isMinimalProj {Y : Submodule 𝕜 X} {α : ℝ} {P : X →L[𝕜] Y}
    (h : IsStronglyUniqueMinimalProj Y α P) : IsMinimalProj Y P := h.choose_spec.isMinimalProj

theorem IsStronglyUniqueMinimalProj.one_le {Y : Submodule 𝕜 X} {α : ℝ} {P : X →L[𝕜] Y}
    (h : IsStronglyUniqueMinimalProj Y α P) : 1 ≤ α := h.choose_spec.one_le

theorem IsStronglyUniqueMinimalProj.eq_of_isMinimalProj {Y : Submodule 𝕜 X} {α : ℝ}
    {P : X →L[𝕜] Y} (h : IsStronglyUniqueMinimalProj Y α P) {Q : X →L[𝕜] Y}
    (hQ : IsMinimalProj Y Q) : Q = P := by
  obtain ⟨r, h⟩ := h
  have hle := h.le_of_isLinearProj hQ.isLinearProj
  rw [le_antisymm (h.isMinimalProj.norm_le hQ.isLinearProj) (hQ.norm_le h.isLinearProj)] at hle
  have hrp0 : ‖Q - P‖ ^ α ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) h.pos
  by_contra hne
  have hpos : 0 < ‖Q - P‖ ^ α := Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr hne) _
  linarith

private lemma isLinearProj_sub_iff {Y : Submodule 𝕜 X} {P : X →L[𝕜] Y}
    (hP : IsLinearProj Y P) (L : X →L[𝕜] Y) : IsLinearProj Y (P - L) ↔ L ∈ projAnnihilator Y := by
  simp only [isLinearProj_iff, sub_apply, mem_projAnnihilator_iff]
  exact ⟨fun h y ↦ sub_eq_self.mp (hP y ▸ h y), fun h y ↦ by rw [hP y, h y, sub_zero]⟩

private lemma sub_mem_projAnnihilator {Y : Submodule 𝕜 X} {P Q : X →L[𝕜] Y}
    (hP : IsLinearProj Y P) (hQ : IsLinearProj Y Q) : P - Q ∈ projAnnihilator Y :=
  fun y ↦ by simp [hP y, hQ y]

/-- Minimal projection equivalence with best approximation by `0` in `projAnnihilator Y`. -/
theorem isMinimalProj_iff_zero_mem_metricProjSet {Y : Submodule 𝕜 X} {P : X →L[𝕜] Y} :
    IsMinimalProj Y P ↔ IsLinearProj Y P ∧
      (0 : X →L[𝕜] Y) ∈ NormedSpace.metricProjSet (projAnnihilator Y : Set (X →L[𝕜] Y)) P := by
  rw [NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le ⟨0, (projAnnihilator Y).zero_mem⟩]
  refine ⟨fun ⟨hP, hmin⟩ ↦ ⟨hP, (projAnnihilator Y).zero_mem, fun L hL ↦ ?_⟩,
    fun ⟨hP, _, hmin⟩ ↦ ⟨hP, fun Q hQ ↦ ?_⟩⟩
  · rw [sub_zero]; exact hmin (P - L) ((isLinearProj_sub_iff hP L).mpr hL)
  · simpa only [sub_zero, sub_sub_cancel] using hmin (P - Q) (sub_mem_projAnnihilator hP hQ)

/-- Uniqueness of minimal projections matches `metricProjSet (projAnnihilator Y) P = {0}`. -/
theorem unique_isMinimalProj_iff_metricProjSet_eq_singleton {Y : Submodule 𝕜 X} {P : X →L[𝕜] Y} :
    (IsMinimalProj Y P ∧ ∀ Q : X →L[𝕜] Y, IsMinimalProj Y Q → Q = P) ↔
      IsLinearProj Y P ∧
        NormedSpace.metricProjSet (projAnnihilator Y : Set (X →L[𝕜] Y)) P = {0} := by
  constructor
  · rintro ⟨hPmin, huniq⟩
    obtain ⟨hP, h0⟩ := isMinimalProj_iff_zero_mem_metricProjSet.mp hPmin
    refine ⟨hP, Set.eq_singleton_iff_unique_mem.mpr ⟨h0, fun L hL ↦ ?_⟩⟩
    rw [NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le
      ⟨0, (projAnnihilator Y).zero_mem⟩] at hL
    exact sub_eq_self.mp <| huniq (P - L) ⟨(isLinearProj_sub_iff hP L).mpr hL.1, fun Q hQ ↦ by
      simpa only [sub_sub_cancel] using hL.2 (P - Q) (sub_mem_projAnnihilator hP hQ)⟩
  · rintro ⟨hP, hset⟩
    refine ⟨isMinimalProj_iff_zero_mem_metricProjSet.mpr ⟨hP, hset ▸ Set.mem_singleton 0⟩,
      fun Q hQ ↦ ?_⟩
    have hPQ : P - Q ∈ NormedSpace.metricProjSet (projAnnihilator Y : Set (X →L[𝕜] Y)) P := by
      rw [NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le ⟨0, (projAnnihilator Y).zero_mem⟩]
      exact ⟨sub_mem_projAnnihilator hP hQ.isLinearProj, fun L hL ↦ by
        simpa only [sub_sub_cancel] using hQ.norm_le ((isLinearProj_sub_iff hP L).mpr hL)⟩
    exact (sub_eq_zero.mp (Set.mem_singleton_iff.mp (hset ▸ hPQ))).symm

/-- Equivalence between `IsStronglyUniqueMinimalProjWith` and
`NormedSpace.IsStronglyUniqueBestApproxWith`. -/
theorem isStronglyUniqueMinimalProjWith_iff_isStronglyUniqueBestApproxWith {Y : Submodule 𝕜 X}
    {α r : ℝ} {P : X →L[𝕜] Y} :
    IsStronglyUniqueMinimalProjWith Y α r P ↔ IsLinearProj Y P ∧
      NormedSpace.IsStronglyUniqueBestApproxWith α r
        (projAnnihilator Y : Set (X →L[𝕜] Y)) P 0 := by
  rw [NormedSpace.isStronglyUniqueBestApproxWith_iff]
  refine ⟨fun ⟨hP, hα, hr, hle⟩ ↦ ⟨hP, hα, hr, (projAnnihilator Y).zero_mem, fun L hL ↦ ?_⟩,
    fun ⟨hP, hα, hr, _, hle⟩ ↦ ⟨hP, hα, hr, fun Q hQ ↦ ?_⟩⟩
  · simpa [sub_zero, norm_neg] using hle (P - L) ((isLinearProj_sub_iff hP L).mpr hL)
  · simpa only [sub_zero, sub_sub_cancel, norm_sub_rev] using
      hle (P - Q) (sub_mem_projAnnihilator hP hQ)

/-- Equivalence between `IsStronglyUniqueMinimalProj` and
`NormedSpace.IsStronglyUniqueBestApprox`. -/
theorem isStronglyUniqueMinimalProj_iff_isStronglyUniqueBestApprox {Y : Submodule 𝕜 X} {α : ℝ}
    {P : X →L[𝕜] Y} :
    IsStronglyUniqueMinimalProj Y α P ↔ IsLinearProj Y P ∧
      NormedSpace.IsStronglyUniqueBestApprox α (projAnnihilator Y : Set (X →L[𝕜] Y)) P 0 :=
  ⟨fun ⟨r, hr⟩ ↦ let ⟨hP, h⟩ :=
    isStronglyUniqueMinimalProjWith_iff_isStronglyUniqueBestApproxWith.mp hr; ⟨hP, r, h⟩,
   fun ⟨hP, r, h⟩ ↦ ⟨r,
     isStronglyUniqueMinimalProjWith_iff_isStronglyUniqueBestApproxWith.mpr ⟨hP, h⟩⟩⟩

/-- Minimality of `P : X →L[𝕜] Y` is equivalent to `‖P‖ₑ = Y.relativeProjectionConstant`. -/
theorem isMinimalProj_iff_enorm_eq_relativeProjectionConstant {Y : Submodule 𝕜 X}
    {P : X →L[𝕜] Y} :
    IsMinimalProj Y P ↔ IsLinearProj Y P ∧ ‖P‖ₑ = Y.relativeProjectionConstant := by
  refine ⟨fun ⟨hP, hmin⟩ ↦ ⟨hP, le_antisymm (Submodule.le_relativeProjectionConstant_iff.mpr
      fun Q hQ ↦ by rw [← ofReal_norm, ← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hmin Q hQ))
      (Submodule.relativeProjectionConstant_le_of_retraction P hP)⟩,
    fun ⟨hP, heq⟩ ↦ ⟨hP, fun Q hQ ↦ ?_⟩⟩
  have hle : ‖P‖ₑ ≤ ‖Q‖ₑ := heq ▸ Submodule.relativeProjectionConstant_le_of_retraction Q hQ
  rw [← ofReal_norm, ← ofReal_norm] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg Q)).mp hle

/-- Every linear projection onto a nontrivial subspace `Y` has norm at least `1`. -/
theorem one_le_norm_of_isLinearProj {Y : Submodule 𝕜 X} [Nontrivial Y] {P : X →L[𝕜] Y}
    (hP : IsLinearProj Y P) : 1 ≤ ‖P‖ := by
  obtain ⟨y, hy⟩ := exists_ne (0 : Y)
  have hle : ‖y‖ ≤ ‖P‖ * ‖y‖ := by simpa [hP y] using P.le_opNorm y
  exact (le_mul_iff_one_le_left (norm_pos_iff.mpr hy)).mp hle

/-- The operator norm of any minimal projection onto `Y` equals
`Y.realRelativeProjectionConstant 𝕜`. -/
theorem norm_eq_realRelativeProjectionConstant_of_isMinimalProj {Y : Submodule 𝕜 X}
    {P : X →L[𝕜] Y} (hP : IsMinimalProj Y P) : ‖P‖ = Y.realRelativeProjectionConstant 𝕜 := by
  let Q₀ : X →L[𝕜] X := Y.subtypeL.comp P
  have hQ₀_idem : IsIdempotentElem Q₀ := ContinuousLinearMap.ext fun x ↦ by
    change ((P ((P x : X)) : Y) : X) = (P x : X); rw [hP.isLinearProj (P x)]
  have hQ₀_range : LinearMap.range Q₀.toLinearMap = Y := by
    ext x; simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, Q₀,
      ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
    exact ⟨fun ⟨z, hz⟩ ↦ hz ▸ (P z).2,
      fun hx ↦ ⟨x, congrArg Subtype.val (hP.isLinearProj ⟨x, hx⟩)⟩⟩
  have hQ₀_norm : ‖Q₀‖ = ‖P‖ := le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg P) fun x ↦ P.le_opNorm x)
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Q₀) fun x ↦ Q₀.le_opNorm x)
  refine le_antisymm ?_ (hQ₀_norm ▸
    Submodule.realRelativeProjectionConstant_le_of_isIdempotentElem hQ₀_idem hQ₀_range)
  rw [Submodule.le_realRelativeProjectionConstant_iff ⟨Q₀, hQ₀_idem, hQ₀_range⟩]
  intro Q hQ_idem hQ_range
  let P_Q : X →L[𝕜] Y := Q.codRestrict Y fun x ↦ hQ_range ▸ LinearMap.mem_range_self _ x
  have hP_Q : IsLinearProj Y P_Q := fun y ↦ Subtype.ext <| by
    obtain ⟨z, hz⟩ := (hQ_range.symm ▸ y.2 : (y : X) ∈ LinearMap.range Q.toLinearMap)
    change Q (y : X) = (y : X); rw [← hz]; exact ContinuousLinearMap.ext_iff.mp hQ_idem z
  exact (hP.norm_le hP_Q).trans <|
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Q) fun x ↦ Q.le_opNorm x

end LinearProjections

/-- Existence of a minimal projection onto any subspace of a finite-dimensional normed space over
`ℝ` or `ℂ`. -/
theorem exists_isMinimalProj_of_finiteDimensional {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X] (Y : Submodule 𝕜 X) :
    ∃ P : X →L[𝕜] Y, IsMinimalProj Y P := by
  obtain ⟨P₀, hP₀, -⟩ := Y.exists_projection_norm_le_finrank
  have : FiniteDimensional 𝕜 (X →L[𝕜] Y) := ContinuousLinearMap.finiteDimensional
  obtain ⟨L₀, hL₀⟩ := (projAnnihilator Y).isProximinal_of_finiteDimensional P₀
  refine ⟨P₀ - L₀, isMinimalProj_iff_zero_mem_metricProjSet.mpr
    ⟨(isLinearProj_sub_iff hP₀ L₀).mpr (NormedSpace.metricProjSet_subset _ _ hL₀), ?_⟩⟩
  rw [NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le ⟨0, (projAnnihilator Y).zero_mem⟩] at *
  exact ⟨(projAnnihilator Y).zero_mem, fun L hL ↦ by
    simpa [sub_zero, sub_sub] using hL₀.2 (L₀ + L) ((projAnnihilator Y).add_mem hL₀.1 hL)⟩

/-! ### Smarzewski's lemma (`lem2strong`, TeX L703–708) -/

section SmarzewskiLemma

/-- **Smarzewski's lemma (`lem2strong`)**: if `f₁, …, f_l ∈ S_{X*}` and positive weights
`α₁, …, α_l` summing to `1` satisfy `(∑ α_j • f_j) x = ‖x‖`, `(∑ α_j • f_j)|_Y = 0`, and no
nonzero `y₀ ∈ Y` is annihilated by all `f_j`, then `0` is `2`-strongly unique to `x` from `Y`. -/
theorem isStronglyUniqueBestApprox_two_of_strictConvexComb {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (Y : Submodule 𝕜 X) [FiniteDimensional 𝕜 Y]
    {l : ℕ} (f : Fin l → StrongDual 𝕜 X) (α : Fin l → ℝ) (hf : ∀ j, ‖f j‖ = 1)
    (hα_pos : ∀ j, 0 < α j) (hα_sum : ∑ j, α j = 1) {x : X}
    (hx_att : (∑ j, (α j : 𝕜) • f j) x = (‖x‖ : 𝕜))
    (hY_zero : ∀ y ∈ Y, (∑ j, (α j : 𝕜) • f j) y = 0)
    (htot : ¬ ∃ y₀ ∈ Y, y₀ ≠ 0 ∧ ∀ j, f j y₀ = 0) :
    NormedSpace.IsStronglyUniqueBestApprox 2 (Y : Set X) x 0 :=
  Y.isStronglyUniqueBestApprox_two_of_convex_combination_total f α (fun j ↦ (hf j).le) hα_pos
    hα_sum hx_att hY_zero fun y hy hfy ↦ by by_contra hy0; exact htot ⟨y, hy, hy0, hfy⟩

end SmarzewskiLemma

/-! ### Chalmers–Metcalf functionals, operators, existence, and trace formula (`L723–731`) -/

section ChalmersMetcalf

variable {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- Rank-one functional `L ↦ f (L x)` on `X →L[𝕜] Y`. -/
noncomputable def rankOneDual (x : X) (f : StrongDual 𝕜 Y) : StrongDual 𝕜 (X →L[𝕜] Y) :=
  LinearMap.mkContinuous
    { toFun := fun L ↦ f (L x), map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }
    (‖x‖ * ‖f‖) fun L ↦ by
      calc ‖f (L x)‖ ≤ ‖f‖ * ‖L x‖ := f.le_opNorm (L x)
        _ ≤ ‖f‖ * (‖L‖ * ‖x‖) := by gcongr; exact L.le_opNorm x
        _ = ‖x‖ * ‖f‖ * ‖L‖ := by ring

/-- Defining function equality for `rankOneDual`. -/
theorem rankOneDual_def (x : X) (f : StrongDual 𝕜 Y) :
    ⇑(rankOneDual x f) = fun L : X →L[𝕜] Y ↦ f (L x) := by rfl

/-- Evaluation formula for `rankOneDual`. -/
@[simp]
theorem rankOneDual_apply (x : X) (f : StrongDual 𝕜 Y) (L : X →L[𝕜] Y) :
    rankOneDual x f L = f (L x) := by rfl

/-- Operator norm upper bound for `rankOneDual`. -/
theorem norm_rankOneDual_le (x : X) (f : StrongDual 𝕜 Y) :
    ‖rankOneDual x f‖ ≤ ‖x‖ * ‖f‖ :=
  LinearMap.mkContinuous_norm_le _ (mul_nonneg (norm_nonneg x) (norm_nonneg f)) _

/-- Rank-one operator `y ↦ f y • x` from `Y` to `X`. -/
noncomputable def rankOneOp (x : X) (f : StrongDual 𝕜 Y) : Y →L[𝕜] X := f.smulRight x

/-- Definitional characterization of `rankOneOp`. -/
theorem rankOneOp_def (x : X) (f : StrongDual 𝕜 Y) : rankOneOp x f = f.smulRight x := by rfl

/-- Evaluation formula for `rankOneOp`. -/
@[simp]
theorem rankOneOp_apply (x : X) (f : StrongDual 𝕜 Y) (y : Y) :
    rankOneOp x f y = f y • x := by rfl

end ChalmersMetcalf

section ChalmersMetcalfNormed

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- Exact operator norm of `rankOneDual x f` equals `‖x‖ * ‖f‖`. -/
theorem norm_rankOneDual (x : X) (f : StrongDual 𝕜 Y) : ‖rankOneDual x f‖ = ‖x‖ * ‖f‖ := by
  refine le_antisymm (norm_rankOneDual_le x f) ?_
  by_cases hx : ‖x‖ = 0
  · rw [hx, zero_mul]; exact norm_nonneg (rankOneDual x f)
  · obtain ⟨φ, hφ_norm, hφx⟩ := exists_dual_vector 𝕜 x hx
    have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
    have hf_le : ‖f‖ ≤ ‖rankOneDual x f‖ / ‖x‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _
        (div_nonneg (norm_nonneg (rankOneDual x f)) hx_pos.le) fun y ↦ ?_
      let L : X →L[𝕜] Y := φ.smulRight y
      have hL_norm : ‖L‖ ≤ ‖y‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg y) fun z ↦
        (norm_smul _ _).trans_le <| by
          calc ‖φ z‖ * ‖y‖ ≤ (‖φ‖ * ‖z‖) * ‖y‖ := by gcongr; exact φ.le_opNorm z
            _ = ‖y‖ * ‖z‖ := by rw [hφ_norm, one_mul, mul_comm]
      have h1 : ‖x‖ * ‖f y‖ ≤ ‖rankOneDual x f‖ * ‖y‖ := by
        calc ‖x‖ * ‖f y‖ = ‖(‖x‖ : 𝕜) • f y‖ := by
              rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg x)]
          _ = ‖rankOneDual x f L‖ := by simp [L, hφx, map_smul, smul_eq_mul]
          _ ≤ ‖rankOneDual x f‖ * ‖L‖ := (rankOneDual x f).le_opNorm L
          _ ≤ ‖rankOneDual x f‖ * ‖y‖ := by gcongr
      calc ‖f y‖ = (‖x‖ * ‖f y‖) / ‖x‖ := (mul_div_cancel_left₀ _ hx_pos.ne').symm
        _ ≤ (‖rankOneDual x f‖ * ‖y‖) / ‖x‖ := div_le_div_of_nonneg_right h1 hx_pos.le
        _ = (‖rankOneDual x f‖ / ‖x‖) * ‖y‖ := by ring
    rw [mul_comm]
    exact (le_div_iff₀ hx_pos).mp hf_le

private lemma continuous_rankOneDual :
    Continuous (fun p : X × StrongDual 𝕜 Y ↦ rankOneDual p.1 p.2) := by
  let B : IsBoundedBilinearMap 𝕜 (fun p : X × StrongDual 𝕜 Y ↦ rankOneDual p.1 p.2) :=
    { add_left := fun _ _ _ ↦ by ext L; simp
      smul_left := fun _ _ _ ↦ by ext L; simp
      add_right := fun _ _ _ ↦ by ext L; simp
      smul_right := fun _ _ _ ↦ by ext L; simp
      bound := ⟨1, zero_lt_one, fun x f ↦ by simpa using norm_rankOneDual_le x f⟩ }
  exact B.continuous

end ChalmersMetcalfNormed

section ChalmersMetcalfOperator

/-- `T : Y →L[𝕜] X` is a **Chalmers–Metcalf operator** for `(Y, P)` if
`T = ∑ j, (α j : 𝕜) • rankOneOp (x j) (f j)` for a strict convex combination of unit norming
pairs `(x j, f j)` leaving `Y` invariant. -/
def IsChalmersMetcalfOperator {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (Y : Submodule 𝕜 X) (P : X →L[𝕜] Y) (T : Y →L[𝕜] X) : Prop :=
  ∃ (l : ℕ) (α : Fin l → ℝ) (x : Fin l → X) (f : Fin l → StrongDual 𝕜 Y),
    0 < l ∧ (∀ j, 0 < α j) ∧ (∑ j, α j = 1) ∧ (∀ j, ‖x j‖ = 1) ∧ (∀ j, ‖f j‖ = 1) ∧
      (∀ j, f j (P (x j)) = (‖P‖ : 𝕜)) ∧
      T = ∑ j, (α j : 𝕜) • rankOneOp (x j) (f j) ∧ ∀ y : Y, (T y : X) ∈ Y

/-- Definitional characterization of `IsChalmersMetcalfOperator`. -/
theorem isChalmersMetcalfOperator_def {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (Y : Submodule 𝕜 X) (P : X →L[𝕜] Y) (T : Y →L[𝕜] X) :
    IsChalmersMetcalfOperator Y P T ↔
      ∃ (l : ℕ) (α : Fin l → ℝ) (x : Fin l → X) (f : Fin l → StrongDual 𝕜 Y),
        0 < l ∧ (∀ j, 0 < α j) ∧ (∑ j, α j = 1) ∧ (∀ j, ‖x j‖ = 1) ∧ (∀ j, ‖f j‖ = 1) ∧
          (∀ j, f j (P (x j)) = (‖P‖ : 𝕜)) ∧
          T = ∑ j, (α j : 𝕜) • rankOneOp (x j) (f j) ∧ ∀ y : Y, (T y : X) ∈ Y := Iff.rfl

/-- Characterization of `IsChalmersMetcalfOperator`. -/
@[simp]
theorem isChalmersMetcalfOperator_iff {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {Y : Submodule 𝕜 X} {P : X →L[𝕜] Y} {T : Y →L[𝕜] X} :
    IsChalmersMetcalfOperator Y P T ↔
      ∃ (l : ℕ) (α : Fin l → ℝ) (x : Fin l → X) (f : Fin l → StrongDual 𝕜 Y),
        0 < l ∧ (∀ j, 0 < α j) ∧ (∑ j, α j = 1) ∧ (∀ j, ‖x j‖ = 1) ∧ (∀ j, ‖f j‖ = 1) ∧
          (∀ j, f j (P (x j)) = (‖P‖ : 𝕜)) ∧
          T = ∑ j, (α j : 𝕜) • rankOneOp (x j) (f j) ∧ ∀ y : Y, (T y : X) ∈ Y := Iff.rfl

/-- Every Chalmers–Metcalf operator leaves `Y` invariant. -/
theorem IsChalmersMetcalfOperator.invariant {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {Y : Submodule 𝕜 X} {P : X →L[𝕜] Y} {T : Y →L[𝕜] X}
    (hT : IsChalmersMetcalfOperator Y P T) (y : Y) : (T y : X) ∈ Y :=
  let ⟨_, _, _, _, _, _, _, _, _, _, _, hinv⟩ := hT; hinv y

private lemma surjective_inclusionInDoubleDual_of_finiteDimensional {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] :
    Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E) := by
  intro Φ
  obtain ⟨x, hx⟩ := (Module.evalEquiv 𝕜 E).surjective (Φ.toLinearMap.comp
    (LinearMap.toContinuousLinearMap : Module.Dual 𝕜 E ≃ₗ[𝕜] StrongDual 𝕜 E).toLinearMap)
  refine ⟨x, ContinuousLinearMap.ext fun f ↦ ?_⟩
  have heq : LinearMap.toContinuousLinearMap (f : E →ₗ[𝕜] 𝕜) = f :=
    ContinuousLinearMap.ext fun _ ↦ rfl
  have h := LinearMap.congr_fun hx f.toLinearMap
  change f x = Φ (LinearMap.toContinuousLinearMap (f : E →ₗ[𝕜] 𝕜)) at h
  rw [heq] at h
  exact h

/-- **Existence of Chalmers–Metcalf functional and operator**: for a finite-dimensional normed
space `X` over `ℝ` or `ℂ`, a nontrivial subspace `Y`, and a minimal projection `P : X →L[𝕜] Y`,
there exists a Chalmers–Metcalf operator `T : Y →L[𝕜] X`. -/
theorem exists_chalmersMetcalfOperator {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X]
    (Y : Submodule 𝕜 X) [Nontrivial Y] {P : X →L[𝕜] Y} (hP : IsMinimalProj Y P) :
    ∃ T : Y →L[𝕜] X, IsChalmersMetcalfOperator Y P T := by
  classical
  have : ProperSpace X := FiniteDimensional.proper_rclike 𝕜 X
  have : FiniteDimensional 𝕜 (StrongDual 𝕜 Y) :=
    (LinearMap.toContinuousLinearMap : Module.Dual 𝕜 Y ≃ₗ[𝕜] StrongDual 𝕜 Y).finiteDimensional
  have : ProperSpace (StrongDual 𝕜 Y) := FiniteDimensional.proper_rclike 𝕜 _
  have : FiniteDimensional 𝕜 (X →L[𝕜] Y) := ContinuousLinearMap.finiteDimensional
  have : FiniteDimensional 𝕜 (StrongDual 𝕜 (X →L[𝕜] Y)) := (LinearMap.toContinuousLinearMap :
    Module.Dual 𝕜 (X →L[𝕜] Y) ≃ₗ[𝕜] StrongDual 𝕜 (X →L[𝕜] Y)).finiteDimensional
  have : IsScalarTower ℝ 𝕜 (StrongDual 𝕜 (X →L[𝕜] Y)) := ⟨fun r c f ↦ by ext L; simp⟩
  have : ContinuousSMul ℝ (StrongDual 𝕜 (X →L[𝕜] Y)) := IsScalarTower.continuousSMul 𝕜
  have : FiniteDimensional ℝ (StrongDual 𝕜 (X →L[𝕜] Y)) := FiniteDimensional.trans ℝ 𝕜 _
  obtain ⟨-, h0_mem⟩ := isMinimalProj_iff_zero_mem_metricProjSet.mp hP
  obtain ⟨F, hF_le, hF_ann, hFP⟩ := ((projAnnihilator Y).mem_metricProjSet_iff_exists_norm_le_one
    P (projAnnihilator Y).zero_mem).mp h0_mem
  rw [sub_zero] at hFP
  let S₀ : Set (StrongDual 𝕜 (X →L[𝕜] Y)) := (fun p : X × StrongDual 𝕜 Y ↦ rankOneDual p.1 p.2) ''
    (sphere (0 : X) 1 ×ˢ sphere (0 : StrongDual 𝕜 Y) 1)
  have hK_comp : IsCompact (convexHull ℝ S₀) := (((isCompact_sphere (0 : X) 1).prod
    (isCompact_sphere (0 : StrongDual 𝕜 Y) 1)).image continuous_rankOneDual).convexHull
  have h0_mem_K : (0 : StrongDual 𝕜 (X →L[𝕜] Y)) ∈ convexHull ℝ S₀ := by
    obtain ⟨y₀, hy₀⟩ := exists_ne (0 : Y)
    have hy_pos : 0 < ‖(y₀ : X)‖ := norm_pos_iff.mpr fun h0 ↦ hy₀ (Subtype.ext h0)
    let x₀ : X := ((‖(y₀ : X)‖⁻¹ : ℝ) : 𝕜) • (y₀ : X)
    have hx₀ : x₀ ∈ sphere (0 : X) 1 := by
      rw [mem_sphere_zero_iff_norm]; simp [x₀, norm_smul, inv_mul_cancel₀ hy_pos.ne']
    obtain ⟨f₀, hf₀, -⟩ := exists_dual_vector' 𝕜 y₀
    have hf₀_sph : f₀ ∈ sphere (0 : StrongDual 𝕜 Y) 1 := mem_sphere_zero_iff_norm.mpr hf₀
    have hsum : (1 / 2 : ℝ) • rankOneDual x₀ f₀ + (1 / 2 : ℝ) • rankOneDual (-x₀) f₀ = 0 := by
      have hneg : rankOneDual (-x₀) f₀ = -rankOneDual x₀ f₀ := by ext L; simp [map_neg]
      rw [hneg, smul_neg, ← sub_eq_add_neg, sub_self]
    exact hsum ▸ (convex_convexHull ℝ S₀)
      (subset_convexHull ℝ S₀ ⟨(x₀, f₀), ⟨hx₀, hf₀_sph⟩, rfl⟩)
      (subset_convexHull ℝ S₀
        ⟨(-x₀, f₀), ⟨by simpa [mem_sphere_zero_iff_norm] using hx₀, hf₀_sph⟩, rfl⟩)
      (by positivity) (by positivity) (by norm_num)
  have hF_mem : F ∈ convexHull ℝ S₀ := by
    by_contra hF_not
    obtain ⟨Ψ, u, hΨF, hΨK⟩ := RCLike.geometric_hahn_banach_point_closed (𝕜 := 𝕜)
      (E := StrongDual 𝕜 (X →L[𝕜] Y)) (convex_convexHull ℝ S₀) hK_comp.isClosed hF_not
    obtain ⟨L₀, rfl⟩ :=
      surjective_inclusionInDoubleDual_of_finiteDimensional (𝕜 := 𝕜) (E := X →L[𝕜] Y) Ψ
    have hu_neg : u < 0 := by simpa using hΨK 0 h0_mem_K
    have hL₀_le : ‖L₀‖ ≤ -u :=
      ContinuousLinearMap.opNorm_le_of_unit_norm (by linarith) fun x hx ↦ by
        obtain ⟨f, hf, hfx⟩ := exists_dual_vector' 𝕜 (L₀ x)
        have hG_lt := hΨK (rankOneDual (-x) f) (subset_convexHull ℝ S₀ ⟨(-x, f),
          ⟨by simpa [mem_sphere_zero_iff_norm] using hx, mem_sphere_zero_iff_norm.mpr hf⟩, rfl⟩)
        have hG_val : NormedSpace.inclusionInDoubleDual 𝕜 (X →L[𝕜] Y) L₀
            (rankOneDual (-x) f) = -(‖L₀ x‖ : 𝕜) := by
          simp [NormedSpace.inclusionInDoubleDual, map_neg, hfx]
        rw [hG_val, map_neg, RCLike.ofReal_re] at hG_lt; linarith
    have hre : RCLike.re (F L₀) < u := by simpa [NormedSpace.inclusionInDoubleDual] using hΨF
    have hle_norm : -RCLike.re (F L₀) ≤ ‖F L₀‖ := by
      simpa [map_neg] using RCLike.re_le_norm (-(F L₀))
    linarith [(F.le_opNorm L₀).trans (mul_le_of_le_one_left (norm_nonneg L₀) hF_le)]
  obtain ⟨ι, _, z, w, hzS, -, hw_pos, hw_sum, hF_eq⟩ :=
    eq_pos_convex_span_of_mem_convexHull hF_mem
  have hne : Nonempty ι := by by_contra h_empty; simp [not_nonempty_iff.mp h_empty] at hw_sum
  choose p hp_sph hpz using fun i ↦ hzS (Set.mem_range_self i)
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let l := Fintype.card ι
  let α : Fin l → ℝ := fun j ↦ w (e j)
  let x : Fin l → X := fun j ↦ (p (e j)).1
  let f : Fin l → StrongDual 𝕜 Y := fun j ↦ (p (e j)).2
  have hl_pos : 0 < l := Fintype.card_pos
  have hα_pos : ∀ j, 0 < α j := fun j ↦ hw_pos (e j)
  have hα_sum : ∑ j, α j = 1 := by
    simpa [α] using (Fintype.sum_equiv e (fun j ↦ w (e j)) w fun _ ↦ rfl).trans hw_sum
  have hx_norm : ∀ j, ‖x j‖ = 1 := fun j ↦ mem_sphere_zero_iff_norm.mp (hp_sph (e j)).1
  have hf_norm : ∀ j, ‖f j‖ = 1 := fun j ↦ mem_sphere_zero_iff_norm.mp (hp_sph (e j)).2
  have hF_sum : F = ∑ j, (α j : 𝕜) • rankOneDual (x j) (f j) := by
    rw [← hF_eq, ← Fintype.sum_equiv e (fun j ↦ w (e j) • z (e j)) (fun i ↦ w i • z i)
      fun _ ↦ rfl]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hpz (e j), ← algebraMap_smul 𝕜 (w (e j)) (rankOneDual (x j) (f j))]
  have hre_le : ∀ j, RCLike.re (f j (P (x j))) ≤ ‖P‖ := fun j ↦
    (RCLike.re_le_norm _).trans <| ((f j).le_opNorm _).trans <| by
      rw [hf_norm j, one_mul]; simpa [hx_norm j] using P.le_opNorm (x j)
  have hFP_re : ∑ j, α j * RCLike.re (f j (P (x j))) = ‖P‖ := by
    have h := congrArg RCLike.re hFP
    rw [hF_sum] at h
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      rankOneDual_apply, smul_eq_mul, map_sum, RCLike.re_ofReal_mul, RCLike.ofReal_re] at h
    exact h
  have hsum_diff : ∑ j, α j * (‖P‖ - RCLike.re (f j (P (x j)))) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hα_sum, one_mul, hFP_re,
      sub_self]
  have hnorming : ∀ j, f j (P (x j)) = (‖P‖ : 𝕜) := fun j ↦ by
    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (hα_pos i).le (sub_nonneg.mpr (hre_le i))).mp hsum_diff j (Finset.mem_univ j)
    have hre_eq : RCLike.re (f j (P (x j))) = ‖P‖ :=
      (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (hα_pos j).ne')).symm
    have hsq : ‖f j (P (x j))‖ ^ 2 ≤ ‖P‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (by
      calc ‖f j (P (x j))‖ ≤ ‖f j‖ * ‖P (x j)‖ := (f j).le_opNorm _
        _ ≤ 1 * (‖P‖ * ‖x j‖) := by rw [hf_norm j]; gcongr; exact P.le_opNorm (x j)
        _ = ‖P‖ := by rw [hx_norm j, mul_one, one_mul]) 2
    rw [RCLike.norm_sq_eq_def, hre_eq] at hsq
    have him0 : RCLike.im (f j (P (x j))) = 0 := by
      set imv := RCLike.im (f j (P (x j)))
      exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg imv))
    rw [← RCLike.re_add_im (f j (P (x j))), hre_eq, him0, RCLike.ofReal_zero, zero_mul, add_zero]
  let T : Y →L[𝕜] X := ∑ j, (α j : 𝕜) • rankOneOp (x j) (f j)
  refine ⟨T, l, α, x, f, hl_pos, hα_pos, hα_sum, hx_norm, hf_norm, hnorming, rfl, fun y ↦ ?_⟩
  obtain ⟨y₀, hy₀_mem, hy₀_dist⟩ := Y.isProximinal_of_finiteDimensional (T y : X)
  obtain ⟨g, -, hg_ann, hgy⟩ := (Y.mem_metricProjSet_iff_exists_norm_le_one (T y : X) hy₀_mem).mp
    (NormedSpace.mem_metricProjSet_iff.mpr ⟨hy₀_mem, hy₀_dist⟩)
  let L : X →L[𝕜] Y := g.smulRight y
  have hg_Ty : g (T y : X) = 0 := by
    have hFL0 : F L = 0 := hF_ann L fun z ↦ by simp [L, hg_ann z.1 z.2]
    rw [hF_sum, sum_apply] at hFL0
    have hterm : ∀ j, ((α j : 𝕜) • rankOneDual (x j) (f j)) L =
        g (((α j : 𝕜) • rankOneOp (x j) (f j)) y : X) := fun j ↦ by
      simp only [FunLike.coe_smul, Pi.smul_apply, rankOneDual_apply, rankOneOp_apply, L,
        ContinuousLinearMap.smulRight_apply, smul_eq_mul, map_smul]
      ring
    simp_rw [hterm] at hFL0
    simpa only [T, sum_apply, Submodule.coe_sum, map_sum] using hFL0
  have hnorm0 : (‖(T y : X) - y₀‖ : 𝕜) = 0 := by
    rw [← hgy, map_sub, hg_Ty, hg_ann y₀ hy₀_mem, sub_zero]
  exact (sub_eq_zero.mp (norm_eq_zero.mp (RCLike.ofReal_eq_zero.mp hnorm0))) ▸ hy₀_mem

/-- **Trace formula (`L729`)**: for `P : X →L[𝕜] Y` with `IsLinearProj Y P` and a Chalmers–Metcalf
operator `T : Y →L[𝕜] X`, `LinearMap.trace 𝕜 Y (T|_Y) = (‖P‖ : 𝕜)`. -/
theorem trace_eq_norm_of_isChalmersMetcalfOperator {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {Y : Submodule 𝕜 X} [FiniteDimensional 𝕜 Y]
    {P : X →L[𝕜] Y} (hP : IsLinearProj Y P) {T : Y →L[𝕜] X}
    (hT : IsChalmersMetcalfOperator Y P T) :
    LinearMap.trace 𝕜 Y (LinearMap.codRestrict Y T.toLinearMap hT.invariant) = (‖P‖ : 𝕜) := by
  have hT_inv : ∀ y : Y, (T y : X) ∈ Y := IsChalmersMetcalfOperator.invariant hT
  set T_Y : Y →ₗ[𝕜] Y := LinearMap.codRestrict Y T.toLinearMap hT_inv
  obtain ⟨_, α, x, f, _, _, hα_sum, _, _, hnorming, hT_eq, _⟩ := hT
  have hT_Y : T_Y = ∑ j, (α j : 𝕜) • ((f j).toLinearMap.smulRight (P (x j))) := by
    ext1 y; apply Subtype.ext
    have hTy_eq := congrArg (fun z : Y ↦ (z : X)) (hP.apply ⟨(T y : X), hT_inv y⟩)
    change (P (T y : X) : X) = (T y : X) at hTy_eq
    change (T y : X) = _
    rw [← hTy_eq, hT_eq]
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      rankOneOp_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
      ContinuousLinearMap.coe_coe, map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul]
  change LinearMap.trace 𝕜 Y T_Y = (‖P‖ : 𝕜)
  rw [hT_Y, map_sum]
  calc ∑ j, LinearMap.trace 𝕜 Y ((α j : 𝕜) • ((f j).toLinearMap.smulRight (P (x j))))
      = ∑ j, (α j : 𝕜) * f j (P (x j)) := Finset.sum_congr rfl fun j _ ↦ by
        rw [map_smul, LinearMap.trace_smulRight, smul_eq_mul]; rfl
    _ = ∑ j, (α j : 𝕜) * (‖P‖ : 𝕜) := Finset.sum_congr rfl fun j _ ↦ by rw [hnorming j]
    _ = (∑ j, (α j : 𝕜)) * (‖P‖ : 𝕜) := (Finset.sum_mul _ _ _).symm
    _ = (‖P‖ : 𝕜) := by rw [← map_sum (algebraMap ℝ 𝕜), hα_sum, map_one, one_mul]

end ChalmersMetcalfOperator

/-! ### Hyperplane criterion (`lemproj`), `twrcompl`, and `example1dim` (`L736–781`) -/

section HyperplaneAndOdyniec

private lemma trace_comp_projAnnihilator_eq_zero {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {Y : Submodule 𝕜 X} [FiniteDimensional 𝕜 Y]
    {l : ℕ} (α : Fin l → ℝ) (x : Fin l → X) (f : Fin l → StrongDual 𝕜 Y)
    (hinv : ∀ y : Y, ((∑ j, (α j : 𝕜) • rankOneOp (x j) (f j)) y : X) ∈ Y)
    {L : X →L[𝕜] Y} (hL : L ∈ projAnnihilator Y) :
    (∑ j, (α j : 𝕜) • rankOneDual (x j) (f j)) L = 0 := by
  let T : Y →L[𝕜] X := ∑ j, (α j : 𝕜) • rankOneOp (x j) (f j)
  let M : Y →ₗ[𝕜] Y := L.toLinearMap.comp T.toLinearMap
  have hM0 : M = 0 := by ext1 y; change L (T y : X) = 0; exact hL ⟨T y, hinv y⟩
  have hM_sum : M = ∑ j, (α j : 𝕜) • ((f j).toLinearMap.smulRight (L (x j))) := by
    ext1 y; simp [M, T, map_sum, map_smul]
  have htr := congrArg (LinearMap.trace 𝕜 Y) hM_sum
  rw [hM0, map_zero, map_sum] at htr
  have hsum : ∑ j, (α j : 𝕜) * f j (L (x j)) = 0 := by
    symm
    calc 0 = ∑ j, LinearMap.trace 𝕜 Y ((α j : 𝕜) • ((f j).toLinearMap.smulRight (L (x j)))) := htr
      _ = ∑ j, (α j : 𝕜) * f j (L (x j)) := Finset.sum_congr rfl fun j _ ↦ by
        rw [map_smul, LinearMap.trace_smulRight, smul_eq_mul]; rfl
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    rankOneDual_apply, smul_eq_mul]
  exact hsum

/-- **Hyperplane criterion (`lemproj`, TeX L736–743)**: for a hyperplane `Y ⊆ X`
(`finrank X = finrank Y + 1`) with `1 < ‖P‖` for a minimal projection `P : X →L[𝕜] Y` and a
Chalmers–Metcalf representation `(α, x, f)` of `(Y, P)`, if no nonzero `y₀ : Y` is annihilated by
every `f j`, then `P` is a `2`-strongly unique minimal projection. -/
theorem lemproj {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [FiniteDimensional 𝕜 X] {Y : Submodule 𝕜 X}
    (hcodim : Module.finrank 𝕜 X = Module.finrank 𝕜 Y + 1)
    {P : X →L[𝕜] Y} (hP : IsMinimalProj Y P) (hP_gt : 1 < ‖P‖)
    {l : ℕ} (α : Fin l → ℝ) (x : Fin l → X) (f : Fin l → StrongDual 𝕜 Y)
    (hα_pos : ∀ j, 0 < α j) (hα_sum : ∑ j, α j = 1)
    (hx : ∀ j, ‖x j‖ = 1) (hf : ∀ j, ‖f j‖ = 1)
    (hnorming : ∀ j, f j (P (x j)) = (‖P‖ : 𝕜))
    (hinv : ∀ y : Y, ((∑ j, (α j : 𝕜) • rankOneOp (x j) (f j)) y : X) ∈ Y)
    (htot : ¬ ∃ y₀ : Y, y₀ ≠ 0 ∧ ∀ j, f j y₀ = 0) :
    IsStronglyUniqueMinimalProj Y 2 P := by
  have : FiniteDimensional 𝕜 (X →L[𝕜] Y) := ContinuousLinearMap.finiteDimensional
  rw [isStronglyUniqueMinimalProj_iff_isStronglyUniqueBestApprox]
  refine ⟨hP.isLinearProj, ?_⟩
  let g : Fin l → StrongDual 𝕜 (X →L[𝕜] Y) := fun j ↦ rankOneDual (x j) (f j)
  have hg_norm : ∀ j, ‖g j‖ = 1 := fun j ↦ by rw [norm_rankOneDual, hx j, hf j, mul_one]
  have hP_att : (∑ j, (α j : 𝕜) • g j) P = (‖P‖ : 𝕜) := by
    simp only [g, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      rankOneDual_apply, smul_eq_mul, hnorming]
    rw [← Finset.sum_mul, ← map_sum (algebraMap ℝ 𝕜), hα_sum, map_one, one_mul]
  refine isStronglyUniqueBestApprox_two_of_strictConvexComb (projAnnihilator Y) g α hg_norm
    hα_pos hα_sum hP_att
    (fun L hL ↦ by simpa [g] using trace_comp_projAnnihilator_eq_zero α x f hinv hL) ?_
  rintro ⟨L, hL_ann, hL_ne, hL_zero⟩
  have hx_not_mem : ∀ j, x j ∉ Y := fun j hx_mem ↦ by
    have hP_xj : P (x j) = ⟨x j, hx_mem⟩ := hP.isLinearProj ⟨x j, hx_mem⟩
    have h1 : ‖P‖ ≤ 1 := by
      calc ‖P‖ = ‖(‖P‖ : 𝕜)‖ := by rw [RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg P)]
        _ = ‖f j (P (x j))‖ := by rw [hnorming j]
        _ ≤ ‖f j‖ * ‖P (x j)‖ := (f j).le_opNorm _
        _ = 1 * ‖x j‖ := by rw [hf j, hP_xj]; rfl
        _ = 1 := by rw [one_mul, hx j]
    linarith
  have hker_le : Y ≤ LinearMap.ker L.toLinearMap := fun z hz ↦ by simpa using hL_ann ⟨z, hz⟩
  have hrange_ne_bot : LinearMap.range L.toLinearMap ≠ ⊥ := fun hbot ↦ hL_ne <| by
    ext1 z; have hz := LinearMap.mem_range_self L.toLinearMap z
    rwa [hbot, Submodule.mem_bot] at hz
  have hrange_one : Module.finrank 𝕜 (LinearMap.range L.toLinearMap) = 1 := by
    have hsum := LinearMap.finrank_range_add_finrank_ker L.toLinearMap
    have hle := Submodule.finrank_mono hker_le
    have hpos :=
      Module.finrank_pos_iff (R := 𝕜).mpr (Submodule.nontrivial_iff_ne_bot.mpr hrange_ne_bot)
    omega
  obtain ⟨y₀, hy₀_mem, hy₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hrange_ne_bot
  have hspan_eq : Submodule.span 𝕜 ({y₀} : Set Y) = LinearMap.range L.toLinearMap :=
    Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hy₀_mem))
      (by rw [finrank_span_singleton (K := 𝕜) hy₀_ne, hrange_one])
  have hL_xj_ne : ∀ j, L (x j) ≠ 0 := fun j h0 ↦ by
    have hlt : Y < Y ⊔ Submodule.span 𝕜 ({x j} : Set X) :=
      lt_of_le_of_ne le_sup_left fun heq ↦ hx_not_mem j <| by
        rw [heq]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    have hfin_lt := Submodule.finrank_lt_finrank_of_lt hlt
    have h1 := Submodule.finrank_mono (sup_le hker_le
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h0)))
    have h2 := Submodule.finrank_le (LinearMap.ker L.toLinearMap)
    have hsum := LinearMap.finrank_range_add_finrank_ker L.toLinearMap
    omega
  refine htot ⟨y₀, hy₀_ne, fun j ↦ ?_⟩
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp
    (hspan_eq.symm ▸ LinearMap.mem_range_self L.toLinearMap (x j))
  have ha0 : a ≠ 0 := by rintro rfl; exact hL_xj_ne j (by simpa using ha.symm)
  have hfj : f j (L.toLinearMap (x j)) = 0 := hL_zero j
  rw [← ha, map_smul, smul_eq_mul] at hfj
  exact (mul_eq_zero.mp hfj).resolve_left ha0

/-- Injectivity specialization of `lemproj`. -/
theorem lemproj_of_injective {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [FiniteDimensional 𝕜 X] {Y : Submodule 𝕜 X}
    (hcodim : Module.finrank 𝕜 X = Module.finrank 𝕜 Y + 1)
    {P : X →L[𝕜] Y} (hP : IsMinimalProj Y P) (hP_gt : 1 < ‖P‖)
    {l : ℕ} (α : Fin l → ℝ) (x : Fin l → X) (f : Fin l → StrongDual 𝕜 Y)
    (hα_pos : ∀ j, 0 < α j) (hα_sum : ∑ j, α j = 1)
    (hx : ∀ j, ‖x j‖ = 1) (hf : ∀ j, ‖f j‖ = 1)
    (hnorming : ∀ j, f j (P (x j)) = (‖P‖ : 𝕜))
    {T : Y →L[𝕜] X} (hT : T = ∑ j, (α j : 𝕜) • rankOneOp (x j) (f j))
    (hinv : ∀ y : Y, (T y : X) ∈ Y) (hinj : Function.Injective T) :
    IsStronglyUniqueMinimalProj Y 2 P := by
  refine lemproj hcodim hP hP_gt α x f hα_pos hα_sum hx hf hnorming (hT ▸ hinv) ?_
  rintro ⟨y₀, hy₀_ne, hf0⟩
  exact hy₀_ne (hinj (by rw [map_zero, hT]; simp [hf0]))

/-- **Complex/real Odyniec-type theorem (`twrcompl`, TeX L748–766)**: for a `2`-dimensional
subspace `Y` of a `3`-dimensional normed space `X` over `ℝ` or `ℂ` with
`1 < Y.relativeProjectionConstant`, every minimal projection onto `Y` is `2`-strongly unique. -/
theorem twrcompl {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [FiniteDimensional 𝕜 X] {Y : Submodule 𝕜 X}
    (hdimX : Module.finrank 𝕜 X = 3) (hdimY : Module.finrank 𝕜 Y = 2)
    (hlam : (1 : ℝ≥0∞) < Y.relativeProjectionConstant)
    {P : X →L[𝕜] Y} (hP : IsMinimalProj Y P) : IsStronglyUniqueMinimalProj Y 2 P := by
  have : Nontrivial Y := Module.finrank_pos_iff (R := 𝕜).mp (by omega)
  have hP_gt : 1 < ‖P‖ := by
    have heq := (isMinimalProj_iff_enorm_eq_relativeProjectionConstant.mp hP).2
    rw [← heq, ← ofReal_norm] at hlam; exact ENNReal.one_lt_ofReal.mp hlam
  obtain ⟨T, l, α, x, f, hl_pos, hα_pos, hα_sum, hx_norm, hf_norm, hnorming, hT_eq, hinv⟩ :=
    exists_chalmersMetcalfOperator Y hP
  have hCM : IsChalmersMetcalfOperator Y P T :=
    ⟨l, α, x, f, hl_pos, hα_pos, hα_sum, hx_norm, hf_norm, hnorming, hT_eq, hinv⟩
  refine lemproj (by omega) hP hP_gt α x f hα_pos hα_sum hx_norm hf_norm hnorming
    (hT_eq ▸ hinv) ?_
  rintro ⟨y₀, hy₀_ne, hy₀_zero⟩
  let j₀ : Fin l := ⟨0, hl_pos⟩
  have hfin_dual : Module.finrank 𝕜 (StrongDual 𝕜 Y) = 2 := by
    have heq := LinearEquiv.finrank_eq
      (LinearMap.toContinuousLinearMap : Module.Dual 𝕜 Y ≃ₗ[𝕜] StrongDual 𝕜 Y)
    rw [← heq, Subspace.dual_finrank_eq, hdimY]
  let ev₀ : StrongDual 𝕜 Y →ₗ[𝕜] 𝕜 :=
    { toFun := fun φ ↦ φ y₀, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hev₀_ne : ev₀ ≠ 0 := fun h0 ↦ by
    obtain ⟨φ, -, hφy⟩ := exists_dual_vector' 𝕜 y₀
    have : ‖y₀‖ = 0 := RCLike.ofReal_eq_zero.mp (hφy.symm.trans (LinearMap.congr_fun h0 φ))
    exact hy₀_ne (norm_eq_zero.mp this)
  have hrange_top : LinearMap.range ev₀ = ⊤ := by
    obtain ⟨φ, hφ⟩ : ∃ φ, ev₀ φ ≠ 0 := by by_contra! h; exact hev₀_ne (LinearMap.ext h)
    rw [Submodule.eq_top_iff']
    exact fun c ↦ ⟨(c / ev₀ φ) • φ, by simp [map_smul, smul_eq_mul, div_mul_cancel₀ _ hφ]⟩
  have hker_one : Module.finrank 𝕜 (LinearMap.ker ev₀) = 1 := by
    have hsum := LinearMap.finrank_range_add_finrank_ker ev₀
    rw [hrange_top, finrank_top, Module.finrank_self 𝕜, hfin_dual] at hsum; omega
  have hfj₀_ne : f j₀ ≠ 0 := fun h0 ↦ by
    have := hf_norm j₀; rw [h0, norm_zero] at this; norm_num at this
  have hker_mem : ∀ j, f j ∈ LinearMap.ker ev₀ := fun j ↦ hy₀_zero j
  have hspan : Submodule.span 𝕜 ({f j₀} : Set (StrongDual 𝕜 Y)) = LinearMap.ker ev₀ :=
    Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hker_mem j₀)))
      (by rw [finrank_span_singleton (K := 𝕜) hfj₀_ne, hker_one])
  have ha_ex : ∀ j, ∃ a : 𝕜, ‖a‖ = 1 ∧ f j = a • f j₀ := fun j ↦ by
    have hmem : f j ∈ Submodule.span 𝕜 ({f j₀} : Set (StrongDual 𝕜 Y)) := hspan ▸ hker_mem j
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
    have hn := hf_norm j; rw [← ha, norm_smul, hf_norm j₀, mul_one] at hn; exact ⟨a, hn, ha.symm⟩
  choose a ha_norm ha_eq using ha_ex
  let w : X := ∑ j, ((α j : 𝕜) * a j) • x j
  have hTy_eq : ∀ y : Y, (T y : X) = f j₀ y • w := fun y ↦ by
    rw [hT_eq]
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      rankOneOp_apply]
    calc ∑ j, ((α j : 𝕜) • (f j y • x j)) =
          ∑ j, ((α j : 𝕜) * (a j * f j₀ y)) • x j := Finset.sum_congr rfl fun j _ ↦ by
            rw [ha_eq j, smul_apply, smul_eq_mul, smul_smul]
      _ = f j₀ y • ∑ j, ((α j : 𝕜) * a j) • x j := by
          rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul]; ring_nf
  obtain ⟨y, hy⟩ := ContinuousLinearMap.exists_ne_zero hfj₀_ne
  have hy₁ : f j₀ ((f j₀ y)⁻¹ • y) = 1 := by simp [map_smul, smul_eq_mul, inv_mul_cancel₀ hy]
  have hw_mem : w ∈ Y := by
    have := hinv ((f j₀ y)⁻¹ • y); rwa [hTy_eq _, hy₁, one_smul] at this
  let wY : Y := ⟨w, hw_mem⟩
  have hT_Y_rank1 : LinearMap.codRestrict Y T.toLinearMap hCM.invariant =
      (f j₀).toLinearMap.smulRight wY := by ext1 z; exact Subtype.ext (hTy_eq z)
  have hfw : f j₀ wY = (‖P‖ : 𝕜) := by
    have htr1 := trace_eq_norm_of_isChalmersMetcalfOperator hP.isLinearProj hCM
    rwa [hT_Y_rank1, LinearMap.trace_smulRight] at htr1
  have hP_le1 : ‖P‖ ≤ 1 := by
    calc ‖P‖ = ‖(‖P‖ : 𝕜)‖ := by rw [RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg P)]
      _ = ‖f j₀ wY‖ := by rw [hfw]
      _ ≤ ‖f j₀‖ * ‖wY‖ := (f j₀).le_opNorm wY
      _ = ‖w‖ := by rw [hf_norm j₀, one_mul]; rfl
      _ ≤ ∑ j, ‖((α j : 𝕜) * a j) • x j‖ := norm_sum_le _ _
      _ = ∑ j, α j := Finset.sum_congr rfl fun j _ ↦ by
        rw [norm_smul, norm_mul, RCLike.norm_ofReal, abs_of_pos (hα_pos j), ha_norm j,
          hx_norm j, mul_one, mul_one]
      _ = 1 := hα_sum
  linarith

/-- Existence and uniqueness of the `2`-strongly unique minimal projection under `twrcompl`. -/
theorem twrcompl_exists_unique {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [FiniteDimensional 𝕜 X] {Y : Submodule 𝕜 X}
    (hdimX : Module.finrank 𝕜 X = 3) (hdimY : Module.finrank 𝕜 Y = 2)
    (hlam : (1 : ℝ≥0∞) < Y.relativeProjectionConstant) :
    ∃! P : X →L[𝕜] Y, IsMinimalProj Y P ∧ IsStronglyUniqueMinimalProj Y 2 P := by
  obtain ⟨P, hP⟩ := exists_isMinimalProj_of_finiteDimensional Y
  have hsu := twrcompl hdimX hdimY hlam hP
  exact ⟨P, ⟨hP, hsu⟩, fun Q ⟨hQ, _⟩ ↦ hsu.eq_of_isMinimalProj hQ⟩

end HyperplaneAndOdyniec

/-! ### Rank-one projections and the `ℓ_p^n` (`1 < p < 2`) example (`example1dim`, `L770–781`) -/

section OneDimExample

section GeneralRankOne

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Rank-one operator `x ↦ (f x / f y) • ⟨y, _⟩` onto `span 𝕜 {y}` along `ker f`. -/
noncomputable def projAlongVec (y : X) (f : StrongDual 𝕜 X) :
    X →L[𝕜] Submodule.span 𝕜 ({y} : Set X) :=
  ((f y)⁻¹ • f).smulRight ⟨y, Submodule.mem_span_singleton_self y⟩

/-- Defining formula for `projAlongVec`. -/
theorem projAlongVec_def (y : X) (f : StrongDual 𝕜 X) :
    projAlongVec y f = ((f y)⁻¹ • f).smulRight ⟨y, Submodule.mem_span_singleton_self y⟩ := by rfl

/-- Evaluation formula for `projAlongVec`. -/
@[simp]
theorem projAlongVec_apply (y : X) (f : StrongDual 𝕜 X) (x : X) :
    (projAlongVec y f x : X) = (f x / f y) • y := by
  change ((f y)⁻¹ * f x) • y = (f x / f y) • y; rw [div_eq_inv_mul]

/-- Whenever `f y ≠ 0`, `projAlongVec y f` is a linear projection onto `span 𝕜 {y}`. -/
theorem isLinearProj_projAlongVec {y : X} {f : StrongDual 𝕜 X} (hfy : f y ≠ 0) :
    IsLinearProj (Submodule.span 𝕜 ({y} : Set X)) (projAlongVec y f) := fun z ↦ by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp z.2
  exact Subtype.ext <| by rw [projAlongVec_apply, ← hc, map_smul, smul_eq_mul,
    mul_div_cancel_right₀ _ hfy]

private lemma opNorm_eq_div_of_norm_apply {E F : Type*} [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (A : E →L[𝕜] F) (g : StrongDual 𝕜 E) {c : ℝ} (hc : 0 < c)
    (h_app : ∀ x, ‖A x‖ = ‖g x‖ / c) : ‖A‖ = ‖g‖ / c :=
  le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (norm_nonneg g) hc.le) fun x ↦ by
      rw [h_app]; exact (div_le_div_of_nonneg_right (g.le_opNorm x) hc.le).trans_eq (by ring))
    ((div_le_iff₀ hc).mpr <|
      ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg A) hc.le) fun x ↦ by
        have h1 : ‖g x‖ / c ≤ ‖A‖ * ‖x‖ := (h_app x).symm ▸ A.le_opNorm x
        calc ‖g x‖ = (‖g x‖ / c) * c := (div_mul_cancel₀ _ hc.ne').symm
          _ ≤ (‖A‖ * ‖x‖) * c := by gcongr
          _ = ‖A‖ * c * ‖x‖ := by ring)

/-- Norm formula `‖projAlongVec y f‖ = ‖f‖ / ‖f y‖` (`L772`). -/
theorem norm_projAlongVec {y : X} (hy : ‖y‖ = 1) {f : StrongDual 𝕜 X} (hfy : f y ≠ 0) :
    ‖projAlongVec y f‖ = ‖f‖ / ‖f y‖ :=
  opNorm_eq_div_of_norm_apply (projAlongVec y f) f (norm_pos_iff.mpr hfy) fun x ↦ by
    change ‖(projAlongVec y f x : X)‖ = _
    rw [projAlongVec_apply, norm_smul, hy, mul_one, norm_div]

/-- Difference norm formula `‖projAlongVec y f - projAlongVec y f₀‖ = ‖f - f y • f₀‖ / ‖f y‖`
(`L772`). -/
theorem norm_projAlongVec_sub {y : X} (hy : ‖y‖ = 1) {f₀ f : StrongDual 𝕜 X}
    (hf₀ : f₀ y = 1) (hfy : f y ≠ 0) :
    ‖projAlongVec y f - projAlongVec y f₀‖ = ‖f - f y • f₀‖ / ‖f y‖ :=
  opNorm_eq_div_of_norm_apply (projAlongVec y f - projAlongVec y f₀) (f - f y • f₀)
    (norm_pos_iff.mpr hfy) fun x ↦ by
      change ‖((projAlongVec y f - projAlongVec y f₀) x : X)‖ = _
      rw [sub_apply, Submodule.coe_sub, projAlongVec_apply, projAlongVec_apply, hf₀, div_one,
        ← sub_smul, norm_smul, hy, mul_one]
      have heq : f x / f y - f₀ x = (f - f y • f₀) x / f y := by
        simp only [sub_apply, smul_apply, smul_eq_mul]; field_simp [hfy]
      rw [heq, norm_div]

/-- Every continuous linear projection onto `span 𝕜 {y}` (`‖y‖ = 1`) has the form
`projAlongVec y f` with `f y = 1`. -/
theorem exists_eq_projAlongVec_of_isLinearProj {y : X} (hy : ‖y‖ = 1)
    {Q : X →L[𝕜] Submodule.span 𝕜 ({y} : Set X)}
    (hQ : IsLinearProj (Submodule.span 𝕜 ({y} : Set X)) Q) :
    ∃ f : StrongDual 𝕜 X, f y = 1 ∧ Q = projAlongVec y f := by
  obtain ⟨g, -, hgy⟩ := exists_dual_vector 𝕜 y (by rw [hy]; exact one_ne_zero)
  rw [hy, RCLike.ofReal_one] at hgy
  let Y := Submodule.span 𝕜 ({y} : Set X)
  let yY : Y := ⟨y, Submodule.mem_span_singleton_self y⟩
  let f : StrongDual 𝕜 X := g.comp (Y.subtypeL.comp Q)
  have hfy : f y = 1 := by change g (Q yY : X) = 1; rw [hQ yY]; exact hgy
  refine ⟨f, hfy, ?_⟩
  ext1 x
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (Q x).2
  have hfx : f x = c := by change g (Q x : X) = c; rw [← hc, map_smul, smul_eq_mul, hgy, mul_one]
  exact Subtype.ext <| by rw [projAlongVec_apply, hfx, hfy, div_one, hc]

/-- If `‖f₀‖ = 1` and `f₀ y = 1` with `‖y‖ = 1`, then `projAlongVec y f₀` is a minimal projection
of norm `1` onto `span 𝕜 {y}`. -/
theorem isMinimalProj_projAlongVec_of_norm_eq_one {y : X} (hy : ‖y‖ = 1)
    {f₀ : StrongDual 𝕜 X} (hf₀_norm : ‖f₀‖ = 1) (hf₀_y : f₀ y = 1) :
    IsMinimalProj (Submodule.span 𝕜 ({y} : Set X)) (projAlongVec y f₀) := by
  have hfy : f₀ y ≠ 0 := by rw [hf₀_y]; exact one_ne_zero
  refine ⟨isLinearProj_projAlongVec hfy, fun Q hQ ↦ ?_⟩
  have hn : ‖projAlongVec y f₀‖ = 1 := by
    rw [norm_projAlongVec hy hfy, hf₀_norm, hf₀_y, norm_one, div_one]
  have hy_ne : y ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hy; norm_num at hy
  have : Nontrivial (Submodule.span 𝕜 ({y} : Set X)) :=
    ⟨⟨⟨y, Submodule.mem_span_singleton_self y⟩, 0, fun h ↦ hy_ne (congrArg Subtype.val h)⟩⟩
  exact hn.le.trans (one_le_norm_of_isLinearProj hQ)

/-- Equivalence for `IsStronglyUniqueMinimalProjWith` of `projAlongVec y f₀` (`L773–775`). -/
theorem isStronglyUniqueMinimalProjWith_projAlongVec_iff {y : X} (hy : ‖y‖ = 1)
    {f₀ : StrongDual 𝕜 X} (hf₀ : f₀ y = 1) (α r : ℝ) :
    IsStronglyUniqueMinimalProjWith (Submodule.span 𝕜 ({y} : Set X)) α r (projAlongVec y f₀) ↔
      1 ≤ α ∧ 0 < r ∧ ∀ f : StrongDual 𝕜 X, f y ≠ 0 →
        ‖f₀‖ ^ α * ‖f y‖ ^ α + r * ‖f - f y • f₀‖ ^ α ≤ ‖f‖ ^ α := by
  have hfy0 : f₀ y ≠ 0 := by rw [hf₀]; exact one_ne_zero
  have hP0_norm : ‖projAlongVec y f₀‖ = ‖f₀‖ := by
    rw [norm_projAlongVec hy hfy0, hf₀, norm_one, div_one]
  rw [isStronglyUniqueMinimalProjWith_def]
  refine ⟨fun ⟨_, hα, hr, hle⟩ ↦ ⟨hα, hr, fun f hfy ↦ ?_⟩, fun ⟨hα, hr, hle⟩ ↦
    ⟨isLinearProj_projAlongVec hfy0, hα, hr, fun Q hQ ↦ ?_⟩⟩
  · have hQ := hle (projAlongVec y f) (isLinearProj_projAlongVec hfy)
    rw [hP0_norm, norm_projAlongVec hy hfy, norm_projAlongVec_sub hy hf₀ hfy] at hQ
    have hpos : 0 < ‖f y‖ ^ α := Real.rpow_pos_of_pos (norm_pos_iff.mpr hfy) α
    have hmul := mul_le_mul_of_nonneg_right hQ hpos.le
    rwa [add_mul, mul_assoc, Real.div_rpow (norm_nonneg _) (norm_nonneg _),
      Real.div_rpow (norm_nonneg _) (norm_nonneg _),
      div_mul_cancel₀ _ hpos.ne', div_mul_cancel₀ _ hpos.ne'] at hmul
  · obtain ⟨f, hfy1, rfl⟩ := exists_eq_projAlongVec_of_isLinearProj hy hQ
    have hfy : f y ≠ 0 := by rw [hfy1]; exact one_ne_zero
    rw [hP0_norm, norm_projAlongVec hy hfy, norm_projAlongVec_sub hy hf₀ hfy]
    simpa [hfy1] using hle f hfy

end GeneralRankOne

section PiLpExample

private lemma bernoulli_rpow_le {p x : ℝ} (hp : 1 < p) (hx : 0 ≤ x) :
    1 + p * x ≤ (1 + x) ^ p := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hw₁ : 0 ≤ 1 - 1 / p := sub_nonneg.mpr ((div_le_one hp_pos).mpr hp.le)
  have hw₂ : 0 ≤ 1 / p := by positivity
  have hgm := Real.geom_mean_le_arith_mean2_weighted (p₁ := 1) (p₂ := (1 + x) ^ p)
    hw₁ hw₂ zero_le_one (Real.rpow_nonneg (by linarith) p) (by ring)
  rw [Real.one_rpow, one_mul, ← Real.rpow_mul (by linarith), mul_one_div_cancel hp_pos.ne',
    Real.rpow_one] at hgm
  have hmul := mul_le_mul_of_nonneg_left hgm hp_pos.le
  have hlin : p * ((1 - 1 / p) * 1 + 1 / p * (1 + x) ^ p) = p - 1 + (1 + x) ^ p := by
    field_simp [hp_pos.ne']
  linarith

private lemma norm_basisFun_piLp {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {p : ℝ≥0∞}
    (hp_pos : 0 < p.toReal) (i : Fin n) : ‖PiLp.basisFun p 𝕜 (Fin n) i‖ = 1 := by
  rw [PiLp.norm_eq_sum hp_pos]
  have hsum : ∑ j : Fin n, ‖PiLp.basisFun p 𝕜 (Fin n) i j‖ ^ p.toReal = 1 :=
    (Finset.sum_eq_single i (fun j _ hji ↦ by simp [PiLp.basisFun_apply, hji,
      Real.zero_rpow hp_pos.ne']) (fun h ↦ absurd (Finset.mem_univ i) h)).trans
      (by simp [PiLp.basisFun_apply])
  rw [hsum, Real.one_rpow]

private lemma norm_proj_piLp {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_pos : 0 < p.toReal) (i : Fin n) :
    ‖(PiLp.proj p (fun _ : Fin n ↦ 𝕜) i : StrongDual 𝕜 (PiLp p (fun _ : Fin n ↦ 𝕜)))‖ = 1 := by
  let fᵢ : StrongDual 𝕜 (PiLp p (fun _ : Fin n ↦ 𝕜)) := PiLp.proj p (fun _ : Fin n ↦ 𝕜) i
  refine le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
      rw [one_mul]; exact PiLp.norm_apply_le z i) ?_
  have he : fᵢ (PiLp.basisFun p 𝕜 (Fin n) i) = 1 := by
    change (PiLp.basisFun p 𝕜 (Fin n) i) i = 1; rw [PiLp.basisFun_apply]; simp
  calc (1 : ℝ) = ‖fᵢ (PiLp.basisFun p 𝕜 (Fin n) i)‖ := by rw [he, norm_one]
    _ ≤ ‖fᵢ‖ * ‖PiLp.basisFun p 𝕜 (Fin n) i‖ := fᵢ.le_opNorm _
    _ = ‖fᵢ‖ := by rw [norm_basisFun_piLp hp_pos i, mul_one]

private lemma norm_proj_add_smul_le {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp₁ : 1 < p.toReal) {i₀ i₁ : Fin n} (hi : i₀ ≠ i₁) {t : ℝ} (ht : 0 < t) :
    let q := p.toReal / (p.toReal - 1)
    ‖(PiLp.proj p (fun _ : Fin n ↦ 𝕜) i₀ +
        (t : 𝕜) • PiLp.proj p (fun _ : Fin n ↦ 𝕜) i₁ :
        StrongDual 𝕜 (PiLp p (fun _ : Fin n ↦ 𝕜)))‖ ≤ (1 + t ^ q) ^ (1 / q) := by
  intro q
  let f : StrongDual 𝕜 (PiLp p (fun _ : Fin n ↦ 𝕜)) :=
    PiLp.proj p (fun _ : Fin n ↦ 𝕜) i₀ + (t : 𝕜) • PiLp.proj p (fun _ : Fin n ↦ 𝕜) i₁
  have hp_pos : 0 < p.toReal := zero_lt_one.trans hp₁
  have hq_pos : 0 < q := div_pos hp_pos (sub_pos.mpr hp₁)
  have hconj : 1 / p.toReal + 1 / q = 1 := by
    simp only [q]; field_simp [hp_pos.ne', (sub_pos.mpr hp₁).ne']; ring
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.rpow_nonneg (by positivity) _) fun z ↦ ?_
  have hfz : ‖f z‖ ≤ ‖z i₀‖ + t * ‖z i₁‖ := by
    calc ‖f z‖ = ‖z i₀ + (t : 𝕜) * z i₁‖ := rfl
      _ ≤ ‖z i₀‖ + ‖(t : 𝕜) * z i₁‖ := norm_add_le _ _
      _ = ‖z i₀‖ + t * ‖z i₁‖ := by rw [norm_mul, RCLike.norm_ofReal, abs_of_pos ht]
  let B := (1 + t ^ q) ^ (1 / q)
  have hB_pos : 0 < B := Real.rpow_pos_of_pos (by positivity) _
  have hBq : B ^ q = 1 + t ^ q := by
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hq_pos.ne', Real.rpow_one]
  let A := (‖z i₀‖ ^ p.toReal + ‖z i₁‖ ^ p.toReal) ^ (1 / p.toReal)
  by_cases hA0 : A = 0
  · have hsum0 : ‖z i₀‖ ^ p.toReal + ‖z i₁‖ ^ p.toReal = 0 := by
      by_contra hne
      have : 0 < A := Real.rpow_pos_of_pos (lt_of_le_of_ne (by positivity) (Ne.symm hne)) _
      linarith
    have hz0 : ‖z i₀‖ = 0 := (Real.rpow_eq_zero (norm_nonneg _) hp_pos.ne').mp (le_antisymm
      (by linarith [Real.rpow_nonneg (norm_nonneg (z i₁)) p.toReal])
      (Real.rpow_nonneg (norm_nonneg _) _))
    have hz1 : ‖z i₁‖ = 0 := (Real.rpow_eq_zero (norm_nonneg _) hp_pos.ne').mp (le_antisymm
      (by linarith [Real.rpow_nonneg (norm_nonneg (z i₀)) p.toReal])
      (Real.rpow_nonneg (norm_nonneg _) _))
    calc ‖f z‖ ≤ ‖z i₀‖ + t * ‖z i₁‖ := hfz
      _ = 0 := by rw [hz0, hz1, mul_zero, add_zero]
      _ ≤ B * ‖z‖ := mul_nonneg hB_pos.le (norm_nonneg z)
  · have hA_pos : 0 < A := lt_of_le_of_ne (Real.rpow_nonneg (by positivity) _) (Ne.symm hA0)
    have hAp : A ^ p.toReal = ‖z i₀‖ ^ p.toReal + ‖z i₁‖ ^ p.toReal := by
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    have hA_le_z : A ≤ ‖z‖ := by
      rw [PiLp.norm_eq_sum hp_pos]
      refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
      rw [← Finset.sum_pair (f := fun j : Fin n ↦ ‖z j‖ ^ p.toReal) hi]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun _ _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    have hm0 := Real.geom_mean_le_arith_mean2_weighted (by positivity) (by positivity)
      (by positivity) (by positivity) hconj (p₁ := ‖z i₀‖ ^ p.toReal / A ^ p.toReal)
      (p₂ := 1 / B ^ q)
    have hm1 := Real.geom_mean_le_arith_mean2_weighted (by positivity) (by positivity)
      (by positivity) (by positivity) hconj (p₁ := ‖z i₁‖ ^ p.toReal / A ^ p.toReal)
      (p₂ := t ^ q / B ^ q)
    have hl0 : (‖z i₀‖ ^ p.toReal / A ^ p.toReal) ^ (1 / p.toReal) * (1 / B ^ q) ^ (1 / q) =
        ‖z i₀‖ / A * (1 / B) := by
      rw [Real.div_rpow (by positivity) (by positivity),
        Real.div_rpow zero_le_one (by positivity), Real.one_rpow,
        ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul hA_pos.le,
        ← Real.rpow_mul hB_pos.le, mul_one_div_cancel hp_pos.ne',
        mul_one_div_cancel hq_pos.ne', Real.rpow_one, Real.rpow_one, Real.rpow_one]
    have hl1 : (‖z i₁‖ ^ p.toReal / A ^ p.toReal) ^ (1 / p.toReal) * (t ^ q / B ^ q) ^ (1 / q) =
        ‖z i₁‖ / A * (t / B) := by
      rw [Real.div_rpow (by positivity) (by positivity), Real.div_rpow (by positivity)
        (by positivity), ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul hA_pos.le,
        ← Real.rpow_mul ht.le, ← Real.rpow_mul hB_pos.le, mul_one_div_cancel hp_pos.ne',
        mul_one_div_cancel hq_pos.ne', Real.rpow_one, Real.rpow_one, Real.rpow_one, Real.rpow_one]
    rw [hl0] at hm0; rw [hl1] at hm1
    have hsum_le : ‖z i₀‖ / A * (1 / B) + ‖z i₁‖ / A * (t / B) ≤ 1 := by
      calc ‖z i₀‖ / A * (1 / B) + ‖z i₁‖ / A * (t / B)
          ≤ (1 / p.toReal * (‖z i₀‖ ^ p.toReal / A ^ p.toReal) + 1 / q * (1 / B ^ q)) +
            (1 / p.toReal * (‖z i₁‖ ^ p.toReal / A ^ p.toReal) + 1 / q * (t ^ q / B ^ q)) :=
            add_le_add hm0 hm1
        _ = 1 / p.toReal * ((‖z i₀‖ ^ p.toReal + ‖z i₁‖ ^ p.toReal) / A ^ p.toReal) +
            1 / q * ((1 + t ^ q) / B ^ q) := by ring
        _ = 1 := by
            rw [← hAp, div_self (Real.rpow_pos_of_pos hA_pos _).ne',
              ← hBq, div_self (Real.rpow_pos_of_pos hB_pos _).ne']; linarith
    have hAB : ‖z i₀‖ + t * ‖z i₁‖ ≤ A * B := (div_le_one (mul_pos hA_pos hB_pos)).mp <| by
      have hdiv : (‖z i₀‖ + t * ‖z i₁‖) / (A * B) =
          ‖z i₀‖ / A * (1 / B) + ‖z i₁‖ / A * (t / B) := by ring
      rwa [hdiv]
    calc ‖f z‖ ≤ ‖z i₀‖ + t * ‖z i₁‖ := hfz
      _ ≤ A * B := hAB
      _ ≤ ‖z‖ * B := by gcongr
      _ = B * ‖z‖ := by ring

/-- Part 2a of `example1dim` (`L776`): in `PiLp p (fun _ : Fin n ↦ 𝕜)` with `2 ≤ n` and
`1 < p < 2`, `P₀(z) = z 0 • e₀` is the unique minimal projection onto `span 𝕜 {e₀}` and has norm
`1`. -/
theorem example1dim_unique_minimalProj {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp₁ : 1 < p) (hp₂ : p < 2) :
    let i₀ : Fin n := ⟨0, by omega⟩
    let e₀ : PiLp p (fun _ : Fin n ↦ 𝕜) := PiLp.basisFun p 𝕜 (Fin n) i₀
    let Y := Submodule.span 𝕜 ({e₀} : Set (PiLp p (fun _ : Fin n ↦ 𝕜)))
    let f₀ : StrongDual 𝕜 (PiLp p (fun _ : Fin n ↦ 𝕜)) := PiLp.proj p (fun _ : Fin n ↦ 𝕜) i₀
    let P₀ := projAlongVec e₀ f₀
    IsMinimalProj Y P₀ ∧ ‖P₀‖ = 1 ∧ ∀ Q, IsMinimalProj Y Q → Q = P₀ := by
  have hp_ne_top : p ≠ ⊤ := (hp₂.trans (by norm_num)).ne
  have hp_toReal_gt : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_ne_top hp₁
  have hp_pos : 0 < p.toReal := zero_lt_one.trans hp_toReal_gt
  intro i₀ e₀ Y f₀ P₀
  have he₀_norm : ‖e₀‖ = 1 := norm_basisFun_piLp hp_pos i₀
  have hf₀_e₀ : f₀ e₀ = 1 := by change e₀ i₀ = 1; simp [e₀, PiLp.basisFun_apply]
  have hf₀_norm : ‖f₀‖ = 1 := norm_proj_piLp hp_pos i₀
  have hP₀_min : IsMinimalProj Y P₀ :=
    isMinimalProj_projAlongVec_of_norm_eq_one he₀_norm hf₀_norm hf₀_e₀
  have hP₀_norm : ‖P₀‖ = 1 := by
    rw [norm_projAlongVec he₀_norm (by rw [hf₀_e₀]; exact one_ne_zero), hf₀_norm, hf₀_e₀,
      norm_one, div_one]
  refine ⟨hP₀_min, hP₀_norm, fun Q hQ ↦ ?_⟩
  obtain ⟨f, hfe₀, rfl⟩ := exists_eq_projAlongVec_of_isLinearProj he₀_norm hQ.isLinearProj
  have hf_norm : ‖f‖ = 1 := by
    have heq := (le_antisymm (hQ.norm_le hP₀_min.isLinearProj)
      (hP₀_min.norm_le hQ.isLinearProj)).trans hP₀_norm
    rwa [norm_projAlongVec he₀_norm (by rw [hfe₀]; exact one_ne_zero), hfe₀, norm_one,
      div_one] at heq
  have hbasis : ∀ i : Fin n, i ≠ i₀ → f (PiLp.basisFun p 𝕜 (Fin n) i) = 0 := fun i hi ↦ by
    by_contra hci
    set c := f (PiLp.basisFun p 𝕜 (Fin n) i)
    have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hci
    let u : 𝕜 := (‖c‖ : 𝕜) / c
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_div, RCLike.norm_ofReal, abs_of_pos hc_pos, div_self hc_pos.ne']
    let A : ℝ := p.toReal * ‖c‖
    have hA_pos : 0 < A := mul_pos hp_pos hc_pos
    let δ : ℝ := min (1 / 2) ((A / 2) ^ (1 / (p.toReal - 1)))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by linarith) _)
    let z : PiLp p (fun _ : Fin n ↦ 𝕜) := e₀ + ((δ : 𝕜) * u) • PiLp.basisFun p 𝕜 (Fin n) i
    have hfz : f z = ((1 + δ * ‖c‖ : ℝ) : 𝕜) := by
      have hcu : u * c = (‖c‖ : 𝕜) := by simp [u, div_mul_cancel₀ _ hci]
      calc f z = 1 + (δ : 𝕜) * (u * c) := by simp [z, c, hfe₀, mul_assoc]
        _ = ((1 + δ * ‖c‖ : ℝ) : 𝕜) := by rw [hcu]; push_cast; ring
    have hz_norm : ‖z‖ = (1 + δ ^ p.toReal) ^ (1 / p.toReal) := by
      rw [PiLp.norm_eq_sum hp_pos]; congr 1
      have hadd : ∑ j ∈ ({i₀, i} : Finset (Fin n)), ‖z j‖ ^ p.toReal =
          ∑ j : Fin n, ‖z j‖ ^ p.toReal :=
        Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          have hzj0 : z j = 0 := by simp [z, e₀, PiLp.basisFun_apply, hj.1, hj.2]
          rw [hzj0, norm_zero, Real.zero_rpow hp_pos.ne']
      rw [← hadd, Finset.sum_pair hi.symm]
      have hzi₀ : ‖z i₀‖ = 1 := by simp [z, e₀, PiLp.basisFun_apply, hi]
      have hzi : ‖z i‖ = δ := by
        simp [z, e₀, PiLp.basisFun_apply, hi.symm, norm_mul, hu_norm, abs_of_pos hδ_pos]
      rw [hzi₀, hzi, Real.one_rpow]
    have hle_z : 1 + δ * ‖c‖ ≤ (1 + δ ^ p.toReal) ^ (1 / p.toReal) := by
      calc 1 + δ * ‖c‖ = ‖((1 + δ * ‖c‖ : ℝ) : 𝕜)‖ := by
            rw [RCLike.norm_ofReal, abs_of_pos (by positivity)]
        _ = ‖f z‖ := by rw [hfz]
        _ ≤ ‖f‖ * ‖z‖ := f.le_opNorm z
        _ = (1 + δ ^ p.toReal) ^ (1 / p.toReal) := by rw [hf_norm, one_mul, hz_norm]
    have hpow : (1 + δ * ‖c‖) ^ p.toReal ≤ 1 + δ ^ p.toReal := by
      have h1 := Real.rpow_le_rpow (by positivity) hle_z hp_pos.le
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hp_pos.ne', Real.rpow_one] at h1
    have hbern := bernoulli_rpow_le hp_toReal_gt (mul_nonneg hδ_pos.le hc_pos.le)
    have hsub_pos : 0 < p.toReal - 1 := sub_pos.mpr hp_toReal_gt
    have hδ_le_rpow : δ ^ (p.toReal - 1) ≤ A / 2 := by
      calc δ ^ (p.toReal - 1) ≤ ((A / 2) ^ (1 / (p.toReal - 1))) ^ (p.toReal - 1) :=
            Real.rpow_le_rpow hδ_pos.le (min_le_right _ _) hsub_pos.le
        _ = A / 2 := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hsub_pos.ne', Real.rpow_one]
    have hδ_p : δ ^ p.toReal = δ * δ ^ (p.toReal - 1) := by
      have hpe : p.toReal = 1 + (p.toReal - 1) := by ring
      conv_lhs => rw [hpe, Real.rpow_add hδ_pos, Real.rpow_one]
    have hA_δ : A * δ ≤ (A / 2) * δ := by
      have hAeq : p.toReal * (δ * ‖c‖) = A * δ := by simp only [A]; ring
      have h2 : δ ^ p.toReal ≤ (A / 2) * δ := by
        rw [hδ_p, mul_comm δ]; exact mul_le_mul_of_nonneg_right hδ_le_rpow hδ_pos.le
      linarith
    linarith [le_of_mul_le_mul_right hA_δ hδ_pos]
  have hf_eq : f = f₀ := by
    ext1 z
    have hz : z = ∑ i : Fin n, z i • PiLp.basisFun p 𝕜 (Fin n) i := by
      simpa using ((PiLp.basisFun p 𝕜 (Fin n)).sum_repr z).symm
    conv_lhs => rw [hz]
    conv_rhs => rw [hz]
    simp only [map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i = i₀
    · subst hi; rw [hfe₀, hf₀_e₀]
    · have hf₀_b : f₀ (PiLp.basisFun p 𝕜 (Fin n) i) = 0 := by
        change (PiLp.basisFun p 𝕜 (Fin n) i) i₀ = 0; simp [PiLp.basisFun_apply, Ne.symm hi]
      rw [hbasis i hi, hf₀_b]
  rw [hf_eq]

/-- Part 2b of `example1dim` (`L776–780`): in `PiLp p (fun _ : Fin n ↦ 𝕜)` with `2 ≤ n` and
`1 < p < 2`, `P₀` is NOT `α`-strongly unique for any `α < q` where `q = p / (p - 1)`. -/
theorem example1dim_not_isStronglyUniqueMinimalProj {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp₁ : 1 < p) (hp₂ : p < 2) {α : ℝ}
    (hα : α < p.toReal / (p.toReal - 1)) :
    let i₀ : Fin n := ⟨0, by omega⟩
    let e₀ : PiLp p (fun _ : Fin n ↦ 𝕜) := PiLp.basisFun p 𝕜 (Fin n) i₀
    let Y := Submodule.span 𝕜 ({e₀} : Set (PiLp p (fun _ : Fin n ↦ 𝕜)))
    let f₀ : StrongDual 𝕜 (PiLp p (fun _ : Fin n ↦ 𝕜)) := PiLp.proj p (fun _ : Fin n ↦ 𝕜) i₀
    let P₀ := projAlongVec e₀ f₀
    ¬ IsStronglyUniqueMinimalProj Y α P₀ := by
  have hp_ne_top : p ≠ ⊤ := (hp₂.trans (by norm_num)).ne
  have hp_toReal_gt : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_ne_top hp₁
  have hp_pos : 0 < p.toReal := zero_lt_one.trans hp_toReal_gt
  set q := p.toReal / (p.toReal - 1)
  have hq_pos : 0 < q := div_pos hp_pos (sub_pos.mpr hp_toReal_gt)
  intro i₀ e₀ Y f₀ P₀ hsu
  by_cases hα1 : α < 1
  · linarith [hsu.one_le]
  · push Not at hα1
    obtain ⟨r, hr_data⟩ := hsu
    have he₀_norm : ‖e₀‖ = 1 := norm_basisFun_piLp hp_pos i₀
    have hf₀_e₀ : f₀ e₀ = 1 := by change e₀ i₀ = 1; simp [e₀, PiLp.basisFun_apply]
    obtain ⟨-, hr_pos, h_ineq⟩ :=
      (isStronglyUniqueMinimalProjWith_projAlongVec_iff he₀_norm hf₀_e₀ α r).mp hr_data
    let i₁ : Fin n := ⟨1, by omega⟩
    have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
    let f₁ : StrongDual 𝕜 (PiLp p (fun _ : Fin n ↦ 𝕜)) := PiLp.proj p (fun _ : Fin n ↦ 𝕜) i₁
    have hf₁_e₀ : f₁ e₀ = 0 := by
      change e₀ i₁ = 0; simp [e₀, PiLp.basisFun_apply, hi₀₁.symm]
    have hq_sub_pos : 0 < q - α := sub_pos.mpr hα
    let t : ℝ := (r / 2) ^ (1 / (q - α))
    have ht_pos : 0 < t := Real.rpow_pos_of_pos (by linarith) _
    let f : StrongDual 𝕜 (PiLp p (fun _ : Fin n ↦ 𝕜)) := f₀ + (t : 𝕜) • f₁
    have hf_e₀ : f e₀ = 1 := by simp [f, hf₀_e₀, hf₁_e₀]
    have hf_sub : ‖f - f e₀ • f₀‖ = t := by
      rw [hf_e₀, one_smul]; dsimp only [f]
      rw [add_sub_cancel_left, norm_smul, RCLike.norm_ofReal, abs_of_pos ht_pos,
        norm_proj_piLp hp_pos i₁, mul_one]
    have h_applied := h_ineq f (by rw [hf_e₀]; exact one_ne_zero)
    rw [hf_sub, norm_proj_piLp hp_pos i₀, hf_e₀, norm_one, Real.one_rpow, mul_one] at h_applied
    have hf_pow_le : ‖f‖ ^ α ≤ 1 + t ^ q := by
      have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one hα1
      calc ‖f‖ ^ α ≤ ((1 + t ^ q) ^ (1 / q)) ^ α :=
            Real.rpow_le_rpow (norm_nonneg _) (norm_proj_add_smul_le hp_toReal_gt hi₀₁ ht_pos)
              hα_pos.le
        _ = (1 + t ^ q) ^ (α / q) := by rw [← Real.rpow_mul (by positivity), one_div_mul_eq_div]
        _ ≤ (1 + t ^ q) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le
              (by linarith [Real.rpow_pos_of_pos ht_pos q]) ((div_le_one hq_pos).mpr hα.le)
        _ = 1 + t ^ q := Real.rpow_one _
    have hrt : r * t ^ α ≤ t ^ q := by linarith
    have htq : t ^ q = t ^ (q - α) * t ^ α := by
      have hq_eq : q = (q - α) + α := by ring
      conv_lhs => rw [hq_eq, Real.rpow_add ht_pos]
    have hr_le : r ≤ t ^ (q - α) := by
      rw [htq] at hrt; exact le_of_mul_le_mul_right hrt (Real.rpow_pos_of_pos ht_pos α)
    have ht_eval : t ^ (q - α) = r / 2 := by
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hq_sub_pos.ne', Real.rpow_one]
    linarith

end PiLpExample

end OneDimExample

end

end Papers.arxiv_2504_03542
