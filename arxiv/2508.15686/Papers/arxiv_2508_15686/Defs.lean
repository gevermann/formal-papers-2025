module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renan J. S. Isneri, Josias V. Baca, Lucas
   M. Fernandes, "Norms and Non-Equivalence in Infinite-Dimensional Banach Spaces",
   arXiv:2508.15686, https://arxiv.org/abs/2508.15686. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.NormedSpace.DefiniteSeminorm
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Shared Definitions and Basic API for `arXiv:2508.15686`

Core structures, norm-induced instances, norm equivalence, `[0, 1]` extensions, and invariant
predicates for Isneri, Baca, and Fernandes (`arXiv:2508.15686`).
-/

public section

universe u

namespace Papers.arxiv_2508_15686

open scoped Topology NNReal

/-- A norm on a `𝕜`-vector space `E` compatible with its `AddCommGroup E` and `Module 𝕜 E`. -/
structure VectorNorm (𝕜 : Type*) (E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] where
  /-- The underlying real-valued norm function. -/
  toFun : E → ℝ
  /-- `‖0‖ = 0`. -/
  map_zero' : toFun 0 = 0
  /-- Subadditivity `‖u + v‖ ≤ ‖u‖ + ‖v‖`. -/
  add_le' : ∀ u v : E, toFun (u + v) ≤ toFun u + toFun v
  /-- Symmetry `‖-u‖ = ‖u‖`. -/
  neg' : ∀ u : E, toFun (-u) = toFun u
  /-- Definiteness `‖u‖ = 0 → u = 0`. -/
  eq_zero_of_map_eq_zero' : ∀ u : E, toFun u = 0 → u = 0
  /-- Homogeneity `‖c • u‖ = ‖c‖ * ‖u‖`. -/
  map_smul' : ∀ (c : 𝕜) (u : E), toFun (c • u) = ‖c‖ * toFun u

section BasicOperations

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [AddCommGroup E] [Module 𝕜 E]

instance : CoeFun (VectorNorm 𝕜 E) (fun _ ↦ E → ℝ) := ⟨VectorNorm.toFun⟩

@[ext] theorem VectorNorm.ext {ν₁ ν₂ : VectorNorm 𝕜 E} (h : ∀ u : E, ν₁ u = ν₂ u) : ν₁ = ν₂ := by
  cases ν₁; cases ν₂; congr; exact funext h

/-- Non-negativity `0 ≤ ν u` of a vector norm. -/
theorem VectorNorm.nonneg (ν : VectorNorm 𝕜 E) (u : E) : 0 ≤ ν u := by
  have h0 : ν 0 ≤ ν u + ν (-u) := by simpa [add_neg_cancel] using ν.add_le' u (-u)
  rw [ν.map_zero', ν.neg'] at h0; linarith

/-- View a `VectorNorm 𝕜 E` as a Mathlib `Seminorm 𝕜 E`. -/
@[expose] def VectorNorm.toSeminorm (ν : VectorNorm 𝕜 E) : Seminorm 𝕜 E where
  toFun := ν.toFun; map_zero' := ν.map_zero'; add_le' := ν.add_le'
  neg' := ν.neg'; smul' := ν.map_smul'

/-- Every `VectorNorm` is a point-separating (`IsDefiniteSeminorm`) seminorm. -/
theorem VectorNorm.isDefiniteSeminorm (ν : VectorNorm 𝕜 E) :
    NormedSpace.IsDefiniteSeminorm ν.toSeminorm := ⟨ν.eq_zero_of_map_eq_zero'⟩

/-- Equivalence between `VectorNorm 𝕜 E` and definite `Seminorm 𝕜 E`s. -/
@[expose] def VectorNorm.equivSeminorm :
    VectorNorm 𝕜 E ≃ { ν : Seminorm 𝕜 E // NormedSpace.IsDefiniteSeminorm ν } where
  toFun ν := ⟨ν.toSeminorm, ν.isDefiniteSeminorm⟩
  invFun s := ⟨s.1, s.1.map_zero', s.1.add_le', s.1.neg', s.2.1, s.1.smul'⟩
  left_inv ν := by cases ν; rfl
  right_inv _ := Subtype.ext (Seminorm.ext fun _ ↦ rfl)

/-- The `NormedAddCommGroup E` determined by `ν`, sharing `‹AddCommGroup E›` definitionally. -/
@[expose, instance_reducible]
def VectorNorm.toNormedAddCommGroup (ν : VectorNorm 𝕜 E) : NormedAddCommGroup E :=
  { ‹AddCommGroup E› with
    norm := ν.toFun, dist x y := ν.toFun (x - y), dist_self x := by simp [ν.map_zero']
    dist_comm x y := by rw [← neg_sub y x, ν.neg']
    dist_triangle x y z := by rw [show x - z = (x - y) + (y - z) by abel]; exact ν.add_le' _ _
    edist_dist x y := (ENNReal.ofReal_eq_coe_nnreal (ν.nonneg (x - y))).symm
    eq_of_dist_eq_zero h := sub_eq_zero.mp (ν.eq_zero_of_map_eq_zero' _ h)
    dist_eq x y := by rw [show x - y = -(-x + y) by abel, ν.neg'] }

/-- The `NormedSpace 𝕜 E` structure determined by `ν`, sharing `‹Module 𝕜 E›` definitionally. -/
@[expose, instance_reducible] def VectorNorm.toNormedSpace (ν : VectorNorm 𝕜 E) :
    @NormedSpace 𝕜 E _ ν.toNormedAddCommGroup.toSeminormedAddCommGroup :=
  let _ := ν.toNormedAddCommGroup; { ‹Module 𝕜 E› with norm_smul_le c u := (ν.map_smul' c u).le }

@[simp] theorem VectorNorm.norm_toNormedAddCommGroup (ν : VectorNorm 𝕜 E) (u : E) :
    @norm E ν.toNormedAddCommGroup.toNorm u = ν u := rfl

/-- Two norms `ν₁` and `ν₂` on `E` are equivalent if `∃ c₁ c₂ > 0, c₁ ‖u‖₁ ≤ ‖u‖₂ ≤ c₂ ‖u‖₁`. -/
def NormsEquivalent (ν₁ ν₂ : VectorNorm 𝕜 E) : Prop :=
  ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ u : E, c₁ * ν₁ u ≤ ν₂ u ∧ ν₂ u ≤ c₂ * ν₁ u
@[simp] theorem normsEquivalent_iff (ν₁ ν₂ : VectorNorm 𝕜 E) : NormsEquivalent ν₁ ν₂ ↔
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ u : E, c₁ * ν₁ u ≤ ν₂ u ∧ ν₂ u ≤ c₂ * ν₁ u := Iff.rfl

/-- Reflexivity of `NormsEquivalent`. -/
theorem normsEquivalent_refl (ν : VectorNorm 𝕜 E) : NormsEquivalent ν ν :=
  ⟨1, 1, zero_lt_one, zero_lt_one, fun _ ↦ ⟨by simp, by simp⟩⟩

/-- Symmetry of `NormsEquivalent`. -/
theorem normsEquivalent_symm {ν₁ ν₂ : VectorNorm 𝕜 E} (h : NormsEquivalent ν₁ ν₂) :
    NormsEquivalent ν₂ ν₁ := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hb⟩ := h
  exact ⟨c₂⁻¹, c₁⁻¹, inv_pos.mpr hc₂, inv_pos.mpr hc₁, fun u ↦
    ⟨(inv_mul_le_iff₀ hc₂).mpr (by linarith [hb u]),
     (le_inv_mul_iff₀ hc₁).mpr (by linarith [hb u])⟩⟩

/-- Transitivity of `NormsEquivalent`. -/
theorem normsEquivalent_trans {ν₁ ν₂ ν₃ : VectorNorm 𝕜 E}
    (h12 : NormsEquivalent ν₁ ν₂) (h23 : NormsEquivalent ν₂ ν₃) : NormsEquivalent ν₁ ν₃ := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hb12⟩ := h12; obtain ⟨d₁, d₂, hd₁, hd₂, hb23⟩ := h23
  exact ⟨c₁ * d₁, d₂ * c₂, mul_pos hc₁ hd₁, mul_pos hd₂ hc₂, fun u ↦
    ⟨by nlinarith [hb12 u, hb23 u], by nlinarith [hb12 u, hb23 u]⟩⟩

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The norm `‖u‖ := ‖T u‖_F` on `E` induced by a linear bijection `T : E ≃ₗ[𝕜] F`. -/
@[expose] def VectorNorm.induced (T : E ≃ₗ[𝕜] F) : VectorNorm 𝕜 E :=
  ⟨fun u ↦ ‖T u‖, by simp, fun u v ↦ by rw [map_add]; exact norm_add_le _ _,
    fun u ↦ by rw [map_neg, norm_neg],
    fun u hu ↦ (map_eq_zero_iff T T.injective).mp (norm_eq_zero.mp hu),
    fun c u ↦ by rw [map_smul, norm_smul]⟩
@[simp] theorem VectorNorm.induced_apply (T : E ≃ₗ[𝕜] F) (u : E) :
    VectorNorm.induced T u = ‖T u‖ := rfl

/-- The `NormedAddCommGroup E` structure induced by `T : E ≃ₗ[𝕜] F`. -/
@[expose, instance_reducible] def inducedNormedAddCommGroup (T : E ≃ₗ[𝕜] F) :
    NormedAddCommGroup E := (VectorNorm.induced T).toNormedAddCommGroup

/-- The `NormedSpace 𝕜 E` structure compatible with `inducedNormedAddCommGroup T`. -/
@[expose, instance_reducible] def inducedNormedSpace (T : E ≃ₗ[𝕜] F) :
    @NormedSpace 𝕜 E _ (inducedNormedAddCommGroup T).toSeminormedAddCommGroup :=
  (VectorNorm.induced T).toNormedSpace

end BasicOperations

section FromNormedSpace

/-- Package an existing `[NormedAddCommGroup E] [NormedSpace 𝕜 E]` as a `VectorNorm 𝕜 E`. -/
@[expose] def VectorNorm.ofNormedSpace (𝕜 : Type*) (E : Type*) [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] : VectorNorm 𝕜 E :=
  ⟨norm, norm_zero, norm_add_le, norm_neg, fun _ ↦ norm_eq_zero.mp, norm_smul⟩

/-- Separability transfers from `[NormedAddCommGroup E]` to `VectorNorm.ofNormedSpace`. -/
theorem VectorNorm.separableSpace_ofNormedSpace {𝕜 : Type*} [RCLike 𝕜] {E : Type*}
    [instE : NormedAddCommGroup E] [NormedSpace 𝕜 E] [hsep : TopologicalSpace.SeparableSpace E] :
    @TopologicalSpace.SeparableSpace E
      (VectorNorm.ofNormedSpace 𝕜 E).toNormedAddCommGroup.toUniformSpace.toTopologicalSpace := by
  rcases hsep with ⟨D, hDc, hDd⟩
  let instN := (VectorNorm.ofNormedSpace 𝕜 E).toNormedAddCommGroup
  refine @TopologicalSpace.SeparableSpace.mk E instN.toUniformSpace.toTopologicalSpace
    ⟨D, hDc, (@Metric.dense_iff E instN.toPseudoMetricSpace).mpr fun x ε hε ↦ ?_⟩
  obtain ⟨d, hdB, hdD⟩ := (@Metric.dense_iff E instE.toPseudoMetricSpace).mp hDd x ε hε
  exact ⟨d, (@dist_eq_norm E instE.toSeminormedAddCommGroup d x).symm.trans_lt hdB, hdD⟩

/-- Completeness transfers from `[NormedAddCommGroup E]` to `VectorNorm.ofNormedSpace`. -/
theorem VectorNorm.completeSpace_ofNormedSpace {𝕜 : Type*} [RCLike 𝕜] {E : Type*}
    [instE : NormedAddCommGroup E] [NormedSpace 𝕜 E] [hc : CompleteSpace E] :
    @CompleteSpace E (VectorNorm.ofNormedSpace 𝕜 E).toNormedAddCommGroup.toUniformSpace := by
  let instN := (VectorNorm.ofNormedSpace 𝕜 E).toNormedAddCommGroup
  refine @Metric.complete_of_cauchySeq_tendsto E instN.toPseudoMetricSpace fun u hu ↦ ?_
  obtain ⟨x, hx⟩ := @cauchySeq_tendsto_of_complete E ℕ instE.toUniformSpace _ hc u
    ((@Metric.cauchySeq_iff E ℕ instE.toPseudoMetricSpace _ _ u).mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := (@Metric.cauchySeq_iff E ℕ instN.toPseudoMetricSpace _ _ u).mp hu ε hε
      exact ⟨N, fun m hm n hn ↦
        (@dist_eq_norm E instE.toSeminormedAddCommGroup (u m) (u n)).trans_lt (hN m hm n hn)⟩)
  refine ⟨x, (@Metric.tendsto_nhds E ℕ instN.toPseudoMetricSpace _).mpr fun ε hε ↦ ?_⟩
  filter_upwards [(@Metric.tendsto_nhds E ℕ instE.toPseudoMetricSpace _).mp hx ε hε] with n hn
  exact (@dist_eq_norm E instE.toSeminormedAddCommGroup (u n) x).symm.trans_lt hn

end FromNormedSpace

/-- Zero-extension of a continuous function on `[0, 1]` to `ℝ`. -/
@[expose] noncomputable def extendIcc01 (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (s : ℝ) : ℝ :=
  if hs : s ∈ Set.Icc (0 : ℝ) 1 then f ⟨s, hs⟩ else 0

/-- Evaluation of `extendIcc01` on `[0, 1]`. -/
theorem extendIcc01_of_mem (f : C(Set.Icc (0 : ℝ) 1, ℝ)) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    extendIcc01 f s = f ⟨s, hs⟩ := by simp [extendIcc01, hs]

/-- Continuity of `extendIcc01 f` on `[0, 1]`. -/
theorem continuousOn_extendIcc01 (f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    ContinuousOn (extendIcc01 f) (Set.Icc 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]; convert f.continuous using 1
  ext ⟨s, hs⟩; exact extendIcc01_of_mem f hs

/-- Continuous clamping extension of `g : C([0, 1], ℝ)` to `ℝ` via `max 0 (min 1 s)`. -/
@[expose] noncomputable def clampIcc01 (g : C(Set.Icc (0 : ℝ) 1, ℝ)) (s : ℝ) : ℝ :=
  g ⟨max 0 (min 1 s), ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 s)⟩⟩

/-- Global continuity of `clampIcc01 g` on `ℝ`. -/
theorem continuous_clampIcc01 (g : C(Set.Icc (0 : ℝ) 1, ℝ)) : Continuous (clampIcc01 g) := by
  unfold clampIcc01; fun_prop

/-- Agreement of `clampIcc01` and `extendIcc01` on `[0, 1]`. -/
theorem clampIcc01_eq_extendIcc01 (g : C(Set.Icc (0 : ℝ) 1, ℝ)) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : clampIcc01 g s = extendIcc01 g s := by
  rw [extendIcc01_of_mem g hs]; unfold clampIcc01
  congr 1; ext; simp [min_eq_right hs.2, max_eq_right hs.1]

/-- The real vector space `{ f ∈ C¹([0, 1], ℝ) : f(0) = 0 }`. -/
structure C1ZeroLeft where
  /-- The underlying continuous function on `[0, 1]`. -/
  val : C(Set.Icc (0 : ℝ) 1, ℝ)
  /-- The continuous derivative of `val` on `[0, 1]`. -/
  derivFun : C(Set.Icc (0 : ℝ) 1, ℝ)
  /-- `derivFun` is the derivative of `val` within `[0, 1]`. -/
  hasDeriv : ∀ t : Set.Icc (0 : ℝ) 1,
    HasDerivWithinAt (extendIcc01 val) (derivFun t) (Set.Icc 0 1) t.1
  /-- Boundary condition `f(0) = 0`. -/
  val_zero : val ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0
@[ext] theorem C1ZeroLeft.ext {f g : C1ZeroLeft} (hval : f.val = g.val) : f = g := by
  have hderiv : f.derivFun = g.derivFun := by
    ext t; exact (uniqueDiffOn_Icc zero_lt_one t.1 t.2).eq_deriv _ (f.hasDeriv t)
      (by simpa [hval] using g.hasDeriv t)
  cases f; cases g; cases hval; cases hderiv; rfl

/-- A `VectorNorm` carrier type equipping `E` with canonical typeclass instances for `ν`. -/
structure NormedCarrier {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [AddCommGroup E] [Module 𝕜 E]
    (ν : VectorNorm 𝕜 E) where
  /-- The underlying vector in `E`. -/
  val : E

@[ext] theorem NormedCarrier.ext {𝕜 : Type*} [RCLike 𝕜] {E : Type*}
    [AddCommGroup E] [Module 𝕜 E] {ν : VectorNorm 𝕜 E} {x y : NormedCarrier ν}
    (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

instance normedCarrierAddCommGroup {𝕜 : Type*} [RCLike 𝕜] {E : Type*}
    [AddCommGroup E] [Module 𝕜 E] (ν : VectorNorm 𝕜 E) : AddCommGroup (NormedCarrier ν) :=
  let _ : Zero (NormedCarrier ν) := ⟨⟨0⟩⟩
  let _ : Add (NormedCarrier ν) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
  let _ : Neg (NormedCarrier ν) := ⟨fun x ↦ ⟨-x.val⟩⟩
  let _ : Sub (NormedCarrier ν) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
  let _ : SMul ℕ (NormedCarrier ν) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
  let _ : SMul ℤ (NormedCarrier ν) := ⟨fun z x ↦ ⟨z • x.val⟩⟩
  Function.Injective.addCommGroup NormedCarrier.val
    (fun ⟨_⟩ ⟨_⟩ h ↦ congr_arg NormedCarrier.mk h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance normedCarrierModule {𝕜 : Type*} [RCLike 𝕜] {E : Type*}
    [AddCommGroup E] [Module 𝕜 E] (ν : VectorNorm 𝕜 E) : Module 𝕜 (NormedCarrier ν) :=
  let _ : SMul 𝕜 (NormedCarrier ν) := ⟨fun c x ↦ ⟨c • x.val⟩⟩
  Function.Injective.module 𝕜
    { toFun := NormedCarrier.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun ⟨_⟩ ⟨_⟩ h ↦ congr_arg NormedCarrier.mk h)
    (fun _ _ ↦ rfl)

instance normedCarrierNormedAddCommGroup {𝕜 : Type*} [RCLike 𝕜] {E : Type*}
    [AddCommGroup E] [Module 𝕜 E] (ν : VectorNorm 𝕜 E) :
    NormedAddCommGroup (NormedCarrier ν) :=
  { normedCarrierAddCommGroup ν with
    norm := fun x ↦ ν x.val
    dist := fun x y ↦ ν (x.val - y.val)
    dist_self := fun x ↦ by simp [ν.map_zero']
    dist_comm := fun x y ↦ by rw [← neg_sub y.val x.val, ν.neg']
    dist_triangle := fun x y z ↦ by
      rw [show x.val - z.val = (x.val - y.val) + (y.val - z.val) by abel]
      exact ν.add_le' _ _
    edist_dist := fun x y ↦ (ENNReal.ofReal_eq_coe_nnreal (ν.nonneg (x.val - y.val))).symm
    eq_of_dist_eq_zero := fun {x y} h ↦ by
      cases x; cases y; congr 1; exact sub_eq_zero.mp (ν.eq_zero_of_map_eq_zero' _ h)
    dist_eq := fun x y ↦ by
      change ν (x.val - y.val) = ν (-x.val + y.val)
      rw [show x.val - y.val = -(-x.val + y.val) by abel, ν.neg'] }

instance normedCarrierNormedSpace {𝕜 : Type*} [RCLike 𝕜] {E : Type*}
    [AddCommGroup E] [Module 𝕜 E] (ν : VectorNorm 𝕜 E) :
    NormedSpace 𝕜 (NormedCarrier ν) :=
  { normedCarrierModule ν with norm_smul_le := fun c x ↦ (ν.map_smul' c x.val).le }

section InvariantProperties

/-- Property `P` is preserved under equivalent norms on `X`. -/
@[expose] def PreservedUnderEquivNorms (𝕜 : Type*) [RCLike 𝕜]
    (P : ∀ (X : Type u) [AddCommGroup X] [Module 𝕜 X], VectorNorm 𝕜 X → Prop) : Prop :=
  ∀ (X : Type u) [AddCommGroup X] [Module 𝕜 X] (ν₁ ν₂ : VectorNorm 𝕜 X),
    NormsEquivalent ν₁ ν₂ → (P X ν₁ ↔ P X ν₂)

/-- Property `P` is preserved under bijective linear isometries. -/
@[expose] def PreservedUnderLinearIsometries (𝕜 : Type*) [RCLike 𝕜]
    (P : ∀ (X : Type u) [AddCommGroup X] [Module 𝕜 X], VectorNorm 𝕜 X → Prop) : Prop :=
  ∀ (X Y : Type u) [AddCommGroup X] [Module 𝕜 X] [AddCommGroup Y] [Module 𝕜 Y]
    (ν_X : VectorNorm 𝕜 X) (ν_Y : VectorNorm 𝕜 Y) (T : X ≃ₗ[𝕜] Y),
    (∀ x : X, ν_Y (T x) = ν_X x) → P X ν_X → P Y ν_Y

/-- Property `P` is preserved under surjective metric isometries `IsometryEquiv`. -/
@[expose] def PreservedUnderIsometries (𝕜 : Type*) [RCLike 𝕜]
    (P : ∀ (X : Type u) [AddCommGroup X] [Module 𝕜 X], VectorNorm 𝕜 X → Prop) : Prop :=
  ∀ (X Y : Type u) [AddCommGroup X] [Module 𝕜 X] [AddCommGroup Y] [Module 𝕜 Y]
    (ν_X : VectorNorm 𝕜 X) (ν_Y : VectorNorm 𝕜 Y),
    Nonempty (@IsometryEquiv X Y ν_X.toNormedAddCommGroup.toPseudoEMetricSpace
      ν_Y.toNormedAddCommGroup.toPseudoEMetricSpace) → P X ν_X → P Y ν_Y

/-- Any property preserved under metric `IsometryEquiv`s is preserved under bijective linear
isometries. -/
theorem PreservedUnderIsometries.toLinear {𝕜 : Type*} [RCLike 𝕜]
    {P : ∀ (X : Type u) [AddCommGroup X] [Module 𝕜 X], VectorNorm 𝕜 X → Prop}
    (hP : PreservedUnderIsometries 𝕜 P) : PreservedUnderLinearIsometries 𝕜 P := by
  intro X Y _ _ _ _ ν_X ν_Y T hisom hPX
  let _ := ν_X.toNormedAddCommGroup.toPseudoEMetricSpace
  let _ := ν_Y.toNormedAddCommGroup.toPseudoEMetricSpace
  refine hP X Y ν_X ν_Y ⟨⟨T.toEquiv, ?_⟩⟩ hPX
  intro x₁ x₂
  simp only [Equiv.toFun_as_coe, LinearEquiv.coe_toEquiv,
    @edist_dist X ν_X.toNormedAddCommGroup.toPseudoMetricSpace,
    @edist_dist Y ν_Y.toNormedAddCommGroup.toPseudoMetricSpace,
    @dist_eq_norm X ν_X.toNormedAddCommGroup.toSeminormedAddCommGroup,
    @dist_eq_norm Y ν_Y.toNormedAddCommGroup.toSeminormedAddCommGroup,
    VectorNorm.norm_toNormedAddCommGroup, ← map_sub, hisom]

/-- A norm `ν` on `E` is reflexive if `NormedSpace.inclusionInDoubleDual` is bijective. -/
@[expose] def IsReflexiveNorm (𝕜 : Type*) [RCLike 𝕜] (E : Type*)
    [AddCommGroup E] [Module 𝕜 E] (ν : VectorNorm 𝕜 E) : Prop :=
  Function.Bijective (@NormedSpace.inclusionInDoubleDual 𝕜 _ E
    ν.toNormedAddCommGroup.toSeminormedAddCommGroup ν.toNormedSpace)

end InvariantProperties

end Papers.arxiv_2508_15686
