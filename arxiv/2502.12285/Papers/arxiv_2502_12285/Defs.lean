module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thi Lan Dinh, G. S. Matthijs Jansen, D.
   Russell Luke, "Cyclic Relaxed Douglas-Rachford Splitting for Inconsistent Nonconvex
   Feasibility", arXiv:2502.12285 (v1), https://arxiv.org/abs/2502.12285, DOI:
   https://doi.org/10.1007/s10957-026-02996-2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.BestApproximation
public import PaperLib.Optimization.MetricRegularity.LinearOpenness
public import Mathlib.Analysis.Calculus.TangentCone.Defs

import PaperLib.Optimization.VariationalAnalysis.TangentConeCalculus
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Set-Valued Projections, Normal Cones, Set Regularities, and Cyclic Relaxed Douglas--Rachford

Foundational definitions, set-valued operator compositions, affine star-projection bridges,
variational normal and contingent cone characterizations, set and operator regularity predicates,
and the two-set and cyclic relaxed Douglas--Rachford operators for inconsistent nonconvex
feasibility (`main.tex`, Sections 2 and 3).

## Main declarations

- **Set-valued mapping primitives**: `fixSet`, `IsSingleValuedAt`,
  `IsSingleValuedAt.val`, `IsSingleValuedOn`, `setComp`,
  `chainComp`, `chainSuffix`, `iterSetComp`.
- **Metric projector, reflector, and affine star-projection APIs**: `metricReflSet`,
  `metricProjSet_nonempty_of_isClosed`,
  `metricReflSet_nonempty_of_isClosed`,
  `metricProjSet_eq_singleton_of_mem`,
  `metricReflSet_eq_singleton_of_mem`, `affineStarProjection`,
  `translateStarProjection`, `metricProjSet_submodule_eq_singleton`,
  `metricProjSet_translate_submodule_eq_singleton`,
  `metricProjSet_add_singleton_submodule_eq_singleton`,
  `metricProjSet_affineSubspace_eq_singleton`,
  `metricReflSet_affineSubspace_eq_singleton`.
- **Normal cones, contingent cone `liminf`, and set regularities**:
  `proximalNormalCone`, `mem_proximalNormalCone_iff_exists_sq`,
  `limitingProximalNormalCone`, `IsEpsSuperRegularOn`,
  `IsEpsSuperRegularAt`, `IsSuperRegularAt`,
  `IsProxRegularSet`, `isBoundedUnder_ge_infDist_div`,
  `isCoboundedUnder_ge_infDist_div_of_mem`,
  `mem_posTangentConeAt_iff_liminf_infDist_div_eq_zero`,
  `HasShapiroPlusOn`, `HasShapiroPlusAt`.
- **Pointwise operator regularities, approximation, and almost fixed points**:
  `IsPointwiseAlmostNonexpansiveWith`, `IsPointwiseAlmostNonexpansive`,
  `IsSetNonexpansiveOn`, `IsPointwiseAlmostAlphaFNEWith`,
  `IsPointwiseAlmostAlphaFNE`,
  `IsPointwiseAlmostFirmlyNonexpansiveWith`, `IsSetFirmlyNonexpansiveOn`,
  `IsPointwiseApproximatedBy`, `approxFixSet`.
- **Relaxed Douglas--Rachford and cyclic operators**: `relaxedDROp`,
  `relaxedDR_linear_comb_eq`, `relaxedDR_linear_comb_eq_sub_refl`,
  `relaxedDROp_eq_linear_comb`, `reflected_relaxedDROp_eq`,
  `relaxedDROp_eq_linear_comb_of_eq_singleton`,
  `relaxedDROp_eq_sub_refl_add_proj_of_eq_singleton`,
  `relaxedDROp_zero`, `cyclicNext`, `cyclicRelaxedDROp`,
  `cyclicRelaxedDRSuffix`, `cyclicProjOp`,
  `extCyclicProjOp`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2502.12285v1`):
- Section 2 (`\label{s:notation}`, lines 298--343): `fixSet`, `IsSingleValuedAt`,
  `IsSingleValuedOn`, `setComp`, `chainComp`, `chainSuffix`, `iterSetComp`, `metricReflSet`,
  `affineStarProjection`, `translateStarProjection`, `proximalNormalCone`,
  `mem_proximalNormalCone_iff_exists_sq`, `limitingProximalNormalCone`.
- Definition 1 (`\label{definition: super-reg+}`, lines 345--375):
  `IsEpsSuperRegularOn`, `IsEpsSuperRegularAt`, `IsSuperRegularAt`, `IsProxRegularSet`.
- Equations `\eqref{e:epsqnonexp}`, `\eqref{e:paafne}`, and Remark `\label{r:single-valued}`
  (lines 387--432): `IsPointwiseAlmostNonexpansiveWith`, `IsPointwiseAlmostNonexpansive`,
  `IsSetNonexpansiveOn`, `IsPointwiseAlmostAlphaFNEWith`, `IsPointwiseAlmostAlphaFNE`,
  `IsPointwiseAlmostFirmlyNonexpansiveWith`, `IsSetFirmlyNonexpansiveOn`,
  `IsPointwiseAlmostNonexpansiveWith.isSingleValuedAt`.
- Contingent cone `liminf` formula and Shapiro$^+$ property (`\label{e:Shapiro+}`, lines 529--542):
  `isBoundedUnder_ge_infDist_div`, `isCoboundedUnder_ge_infDist_div_of_mem`,
  `mem_posTangentConeAt_iff_liminf_infDist_div_eq_zero`, `HasShapiroPlusOn`, `HasShapiroPlusAt`.
- Equations `\eqref{eq:DRl12}`, `\eqref{eq:TCDRl}`, `\eqref{eq:DRl.Ai}`, `\eqref{eq:rep.x}`,
  `\eqref{e:Gibbons}`, `\eqref{e:TR/ST}`, and Lemma `\label{lem:Tij.expression}` (lines 235--280,
  557--574, 830, 856--861, 1040--1042, 1328--1335): `relaxedDROp`, `relaxedDR_linear_comb_eq`,
  `relaxedDR_linear_comb_eq_sub_refl`, `relaxedDROp_eq_linear_comb`, `reflected_relaxedDROp_eq`,
  `relaxedDROp_eq_linear_comb_of_eq_singleton`, `relaxedDROp_eq_sub_refl_add_proj_of_eq_singleton`,
  `relaxedDROp_zero`, `cyclicNext`, `cyclicRelaxedDROp`, `cyclicRelaxedDRSuffix`, `cyclicProjOp`,
  `extCyclicProjOp`.
- Section 3.2 pointwise approximation and almost fixed points (lines 911--920, 983--989):
  `IsPointwiseApproximatedBy`, `isPointwiseApproximatedBy_iff_exists_mem_closedBall`,
  `approxFixSet`, `approxFixSet_zero_eq_fixSet`, `approxFixSet_mono`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Metric Set
open scoped InnerProductSpace Pointwise Topology

namespace Papers.arxiv_2502_12285

/-! ### Set-valued mapping primitives -/

section SetValuedPrimitives

variable {X Y Z W : Type*}

/-- Fixed-point set $\mathrm{Fix}\, T = \{x \mid x \in T(x)\}$ of a set-valued self-map `T`. -/
def fixSet (T : X → Set X) : Set X := {x | x ∈ T x}
theorem fixSet_def (T : X → Set X) : fixSet T = {x | x ∈ T x} := rfl
@[simp, grind =] theorem mem_fixSet_iff {T : X → Set X} {x : X} : x ∈ fixSet T ↔ x ∈ T x := Iff.rfl

/-- A set-valued map `T : X → Set Y` is single-valued at `y : X` if `T y` is a singleton. -/
def IsSingleValuedAt (T : X → Set Y) (y : X) : Prop := ∃ z, T y = {z}
theorem isSingleValuedAt_def (T : X → Set Y) (y : X) :
    IsSingleValuedAt T y = (∃ z, T y = {z}) := rfl
@[grind =] theorem isSingleValuedAt_iff {T : X → Set Y} {y : X} :
    IsSingleValuedAt T y ↔ ∃ z, T y = {z} := Iff.rfl
@[simp] theorem isSingleValuedAt_singleton (f : X → Y) (y : X) :
    IsSingleValuedAt (fun x ↦ {f x}) y := ⟨f y, rfl⟩

/-- The unique element of `T y` when `T` is single-valued at `y`. -/
noncomputable def IsSingleValuedAt.val {T : X → Set Y} {y : X} (h : IsSingleValuedAt T y) : Y :=
  h.choose
theorem IsSingleValuedAt.val_def {T : X → Set Y} {y : X} (h : IsSingleValuedAt T y) :
    h.val = h.choose := rfl
theorem IsSingleValuedAt.eq_singleton {T : X → Set Y} {y : X} (h : IsSingleValuedAt T y) :
    T y = {h.val} := h.choose_spec
@[simp, grind .] theorem IsSingleValuedAt.val_mem {T : X → Set Y} {y : X}
    (h : IsSingleValuedAt T y) : h.val ∈ T y := by rw [h.eq_singleton]; exact mem_singleton h.val
theorem IsSingleValuedAt.nonempty {T : X → Set Y} {y : X} (h : IsSingleValuedAt T y) :
    (T y).Nonempty := ⟨h.val, h.val_mem⟩
theorem IsSingleValuedAt.eq_val_of_mem {T : X → Set Y} {y : X} (h : IsSingleValuedAt T y)
    {z : Y} (hz : z ∈ T y) : z = h.val := by rwa [h.eq_singleton, mem_singleton_iff] at hz
theorem IsSingleValuedAt.val_eq_iff {T : X → Set Y} {y : X} (h : IsSingleValuedAt T y) {z : Y} :
    h.val = z ↔ z ∈ T y := by rw [h.eq_singleton, mem_singleton_iff, eq_comm]
theorem IsSingleValuedAt.subsingleton {T : X → Set Y} {y : X} (h : IsSingleValuedAt T y) :
    (T y).Subsingleton := by rw [h.eq_singleton]; exact subsingleton_singleton

/-- `T` is single-valued at `y` if and only if `T y` is nonempty and a subsingleton. -/
theorem isSingleValuedAt_iff_nonempty_and_subsingleton {T : X → Set Y} {y : X} :
    IsSingleValuedAt T y ↔ (T y).Nonempty ∧ (T y).Subsingleton :=
  ⟨fun h ↦ ⟨h.nonempty, h.subsingleton⟩,
    fun ⟨⟨z, hz⟩, hsub⟩ ↦ ⟨z, eq_singleton_iff_unique_mem.mpr ⟨hz, fun _ hw ↦ hsub hw hz⟩⟩⟩

/-- `T : X → Set Y` is single-valued on `U : Set X` if `T y` is a singleton for all `y ∈ U`. -/
def IsSingleValuedOn (T : X → Set Y) (U : Set X) : Prop := ∀ y ∈ U, IsSingleValuedAt T y
theorem isSingleValuedOn_def (T : X → Set Y) (U : Set X) :
    IsSingleValuedOn T U = (∀ y ∈ U, IsSingleValuedAt T y) := rfl
@[simp, grind =] theorem isSingleValuedOn_iff {T : X → Set Y} {U : Set X} :
    IsSingleValuedOn T U ↔ ∀ y ∈ U, IsSingleValuedAt T y := Iff.rfl
theorem IsSingleValuedOn.mono {T : X → Set Y} {U₁ U₂ : Set X} (h : IsSingleValuedOn T U₂)
    (hU : U₁ ⊆ U₂) : IsSingleValuedOn T U₁ := fun y hy ↦ h y (hU hy)

/-- Relational composition $(T \circ Q)(x) = \bigcup_{y \in Q(x)} T(y)$ of set-valued maps. -/
def setComp (T : Y → Set Z) (Q : X → Set Y) (x : X) : Set Z := ⋃ y ∈ Q x, T y
theorem setComp_def (T : Y → Set Z) (Q : X → Set Y) (x : X) : setComp T Q x = ⋃ y ∈ Q x, T y := rfl
@[simp, grind =] theorem mem_setComp_iff {T : Y → Set Z} {Q : X → Set Y} {x : X} {z : Z} :
    z ∈ setComp T Q x ↔ ∃ y ∈ Q x, z ∈ T y := by simp only [setComp_def, mem_iUnion, exists_prop]
theorem setComp_eq_image (T : Y → Set Z) (Q : X → Set Y) (x : X) :
    setComp T Q x = SetValuedMap.image T (Q x) := rfl

/-- Associativity of set-valued operator composition. -/
theorem setComp_assoc (R : Z → Set W) (T : Y → Set Z) (Q : X → Set Y) :
    setComp (setComp R T) Q = setComp R (setComp T Q) := by
  ext x w; simp only [mem_setComp_iff]
  exact ⟨fun ⟨y, hy, z, hz, hw⟩ ↦ ⟨z, ⟨y, hy, hz⟩, hw⟩,
    fun ⟨z, ⟨y, hy, hz⟩, hw⟩ ↦ ⟨y, hy, z, hz, hw⟩⟩

@[simp] theorem setComp_singleton_left (Q : X → Set Y) : setComp (fun y ↦ {y}) Q = Q := by
  ext x y; simp
@[simp] theorem setComp_singleton_right (T : X → Set Y) : setComp T (fun x ↦ {x}) = T := by
  ext x y; simp

/-- Set-valued image of a composite operator factors as iterated `SetValuedMap.image`. -/
theorem image_setComp (T : Y → Set Z) (Q : X → Set Y) (S : Set X) :
    SetValuedMap.image (setComp T Q) S = SetValuedMap.image T (SetValuedMap.image Q S) := by
  ext z; simp only [SetValuedMap.mem_image_iff, mem_setComp_iff]
  exact ⟨fun ⟨x, hx, y, hy, hz⟩ ↦ ⟨y, ⟨x, hx, hy⟩, hz⟩,
    fun ⟨y, ⟨x, hx, hy⟩, hz⟩ ↦ ⟨x, hx, y, hy, hz⟩⟩

theorem IsSingleValuedAt.setComp_eq {T : Y → Set Z} {Q : X → Set Y} {x : X}
    (hQ : IsSingleValuedAt Q x) : setComp T Q x = T hQ.val := by ext z; simp [hQ.eq_singleton]
theorem IsSingleValuedAt.setComp {T : Y → Set Z} {Q : X → Set Y} {x : X}
    (hQ : IsSingleValuedAt Q x) (hT : IsSingleValuedAt T hQ.val) :
    IsSingleValuedAt (setComp T Q) x := by rw [isSingleValuedAt_iff, hQ.setComp_eq]; exact hT
theorem IsSingleValuedOn.setComp {T : Y → Set Z} {Q : X → Set Y} {U : Set X} {V : Set Y}
    (hQ : IsSingleValuedOn Q U) (hT : IsSingleValuedOn T V)
    (hUV : SetValuedMap.image Q U ⊆ V) : IsSingleValuedOn (setComp T Q) U :=
  fun x hx ↦ (hQ x hx).setComp <|
    hT _ (hUV (SetValuedMap.mem_image_iff.mpr ⟨x, hx, (hQ x hx).val_mem⟩))

/-- Finite composition $F_0 \circ F_1 \circ \dots \circ F_{m-1}$ of `m` set-valued self-maps. -/
def chainComp : (m : ℕ) → (Fin m → X → Set X) → X → Set X
  | 0, _, x => {x}
  | m + 1, F, x => setComp (F 0) (chainComp m (fun i ↦ F i.succ)) x

@[simp, grind =] theorem chainComp_zero (F : Fin 0 → X → Set X) (x : X) :
    chainComp 0 F x = {x} := rfl
theorem chainComp_succ (m : ℕ) (F : Fin (m + 1) → X → Set X) (x : X) :
    chainComp (m + 1) F x = setComp (F 0) (chainComp m (fun i ↦ F i.succ)) x := rfl
theorem chainComp_one (F : Fin 1 → X → Set X) (x : X) : chainComp 1 F x = F 0 x := by
  ext y; simp [chainComp_succ]
theorem chainComp_two (F : Fin 2 → X → Set X) (x : X) :
    chainComp 2 F x = setComp (F 0) (F 1) x := by ext y; simp [chainComp_succ]
@[simp] theorem image_chainComp_zero (F : Fin 0 → X → Set X) (S : Set X) :
    SetValuedMap.image (chainComp 0 F) S = S := by ext x; simp
theorem image_chainComp_succ (m : ℕ) (F : Fin (m + 1) → X → Set X) (S : Set X) :
    SetValuedMap.image (chainComp (m + 1) F) S =
      SetValuedMap.image (F 0) (SetValuedMap.image (chainComp m (fun i ↦ F i.succ)) S) :=
  image_setComp _ _ _

/-- Trajectory characterization of membership in `chainComp m F x`. -/
theorem mem_chainComp_iff {m : ℕ} {F : Fin m → X → Set X} {x y : X} :
    y ∈ chainComp m F x ↔ ∃ z : Fin (m + 1) → X,
      z (Fin.last m) = x ∧ z 0 = y ∧ ∀ j : Fin m, z j.castSucc ∈ F j (z j.succ) := by
  induction m generalizing y with
  | zero =>
    simp only [chainComp_zero, mem_singleton_iff, Fin.last_zero]
    exact ⟨fun hy ↦ ⟨fun _ ↦ x, rfl, hy.symm, fun j ↦ Fin.elim0 j⟩,
      fun ⟨z, hzx, hzy, _⟩ ↦ hzy.symm.trans hzx⟩
  | succ m ih =>
    rw [chainComp_succ, mem_setComp_iff]
    constructor
    · rintro ⟨w, hw, hyw⟩
      obtain ⟨z', hlast, hz0, hstep⟩ := ih.mp hw
      refine ⟨Fin.cons y z', by rw [← Fin.succ_last, Fin.cons_succ, hlast], rfl, fun j ↦ ?_⟩
      refine Fin.cases ?_ (fun i ↦ ?_) j
      · simpa only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, hz0] using hyw
      · simpa only [Fin.castSucc_succ, Fin.cons_succ] using hstep i
    · rintro ⟨z, hlast, hz0, hstep⟩
      refine ⟨z 1, ih.mpr ⟨Fin.tail z, ?_, rfl, fun i ↦ ?_⟩, ?_⟩
      · simpa only [Fin.tail, Fin.succ_last] using hlast
      · simpa only [Fin.tail, Fin.castSucc_succ] using hstep i.succ
      · have h0 := hstep 0; rwa [Fin.castSucc_zero, hz0] at h0

/-- Right-splitting recursion `(F_0 ∘ ⋯ ∘ F_m) x = ((F_0 ∘ ⋯ ∘ F_{m-1}) ∘ F_m) x`. -/
theorem chainComp_snoc (m : ℕ) (F : Fin (m + 1) → X → Set X) (x : X) :
    chainComp (m + 1) F x =
      setComp (chainComp m (fun i ↦ F i.castSucc)) (F (Fin.last m)) x := by
  induction m generalizing x with
  | zero => ext y; simp [chainComp_one, Fin.last_zero]
  | succ m ih =>
    have hfun : chainComp (m + 1) (fun i ↦ F i.succ) =
        setComp (chainComp m (fun i ↦ F i.succ.castSucc)) (F (Fin.last (m + 1))) := by
      ext u y; simp_rw [ih (fun i ↦ F i.succ) u, Fin.succ_last, Fin.castSucc_succ]
    rw [chainComp_succ, hfun, ← setComp_assoc]; rfl

theorem chainComp_snoc_eq (m : ℕ) (F : Fin (m + 1) → X → Set X) :
    chainComp (m + 1) F = setComp (chainComp m (fun i ↦ F i.castSucc)) (F (Fin.last m)) :=
  funext (chainComp_snoc m F)

/-- Suffix composition $F_i \circ \dots \circ F_{m-1}$ starting at index `i : Fin (m + 1)`. -/
def chainSuffix : {m : ℕ} → (Fin m → X → Set X) → Fin (m + 1) → X → Set X
  | 0, _, _, x => {x}
  | _ + 1, F, i, x =>
    Fin.cases (setComp (F 0) (chainSuffix (fun k ↦ F k.succ) 0) x)
      (fun k ↦ chainSuffix (fun r ↦ F r.succ) k x) i

theorem chainSuffix_zero {m : ℕ} (F : Fin m → X → Set X) : chainSuffix F 0 = chainComp m F := by
  induction m with
  | zero => rfl
  | succ m ih => ext x; simp [chainSuffix, chainComp_succ, ih (fun k ↦ F k.succ)]

@[simp, grind =] theorem chainSuffix_last {m : ℕ} (F : Fin m → X → Set X) :
    chainSuffix F (Fin.last m) = fun x ↦ {x} := by
  induction m with
  | zero => rfl
  | succ m ih =>
    ext x y; rw [← Fin.succ_last]; change y ∈ chainSuffix (fun r ↦ F r.succ) (Fin.last m) x ↔ _
    rw [ih]

theorem chainSuffix_castSucc {m : ℕ} (F : Fin m → X → Set X) (j : Fin m) :
    chainSuffix F j.castSucc = setComp (F j) (chainSuffix F j.succ) := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    refine Fin.cases rfl (fun k ↦ ?_) j
    ext x y; rw [Fin.castSucc_succ]; simp only [chainSuffix, Fin.cases_succ, ih (fun r ↦ F r.succ)]

theorem mem_chainSuffix_of_trajectory {m : ℕ} {F : Fin m → X → Set X} {x : X}
    {z : Fin (m + 1) → X} (hlast : z (Fin.last m) = x)
    (hstep : ∀ j : Fin m, z j.castSucc ∈ F j (z j.succ)) (i : Fin (m + 1)) :
    z i ∈ chainSuffix F i x := by
  refine Fin.reverseInduction (by simp [hlast]) (fun j ih ↦ ?_) i
  rw [chainSuffix_castSucc, mem_setComp_iff]; exact ⟨z j.succ, ih, hstep j⟩

/-- Suffix single-valuedness along `S` when each `F j` is single-valued on the image of `S` under
`chainSuffix F j.succ`. -/
theorem IsSingleValuedOn.chainSuffix {m : ℕ} {F : Fin m → X → Set X} {S : Set X}
    (hSV : ∀ j : Fin m, IsSingleValuedOn (F j)
      (SetValuedMap.image (Papers.arxiv_2502_12285.chainSuffix F j.succ) S))
    (i : Fin (m + 1)) : IsSingleValuedOn (Papers.arxiv_2502_12285.chainSuffix F i) S := by
  refine Fin.reverseInduction (fun x _ ↦ by rw [chainSuffix_last]; exact ⟨x, rfl⟩)
    (fun j ih ↦ ?_) i
  rw [chainSuffix_castSucc]; exact ih.setComp (hSV j) Subset.rfl

/-- Full chain single-valuedness on `S` from single-valuedness along suffixes. -/
theorem IsSingleValuedOn.chainComp {m : ℕ} {F : Fin m → X → Set X} {S : Set X}
    (hSV : ∀ j : Fin m, IsSingleValuedOn (F j)
      (SetValuedMap.image (Papers.arxiv_2502_12285.chainSuffix F j.succ) S)) :
    IsSingleValuedOn (Papers.arxiv_2502_12285.chainComp m F) S := by
  rw [← chainSuffix_zero]; exact IsSingleValuedOn.chainSuffix hSV 0

/-- Singleton fiber characterization along any backward trajectory starting in `S`. -/
theorem chainSuffix_eq_singleton_of_trajectory {m : ℕ} {F : Fin m → X → Set X} {S : Set X}
    (hSV : ∀ j : Fin m, IsSingleValuedOn (F j) (SetValuedMap.image (chainSuffix F j.succ) S))
    {x : X} (hx : x ∈ S) {z : Fin (m + 1) → X} (hlast : z (Fin.last m) = x)
    (hstep : ∀ j : Fin m, z j.castSucc ∈ F j (z j.succ)) :
    (∀ i : Fin (m + 1), chainSuffix F i x = {z i}) ∧
      (∀ j : Fin m, F j (z j.succ) = {z j.castSucc}) := by
  have hmem := mem_chainSuffix_of_trajectory hlast hstep
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · have hisv := IsSingleValuedOn.chainSuffix hSV i x hx
    rw [hisv.eq_val_of_mem (hmem i), ← hisv.eq_singleton]
  · have hjsv := hSV j (z j.succ) (SetValuedMap.mem_image_iff.mpr ⟨x, hx, hmem j.succ⟩)
    rw [hjsv.eq_val_of_mem (hstep j), ← hjsv.eq_singleton]

/-- Unique backward trajectory existence under suffix single-valuedness on `S`. -/
theorem exists_unique_trajectory_of_isSingleValuedOn_chainSuffix {m : ℕ} {F : Fin m → X → Set X}
    {S : Set X} {x : X}
    (hSV : ∀ j : Fin m, IsSingleValuedOn (F j) (SetValuedMap.image (chainSuffix F j.succ) S))
    (hx : x ∈ S) :
    ∃! z : Fin (m + 1) → X, z (Fin.last m) = x ∧ ∀ j : Fin m, z j.castSucc ∈ F j (z j.succ) := by
  let z : Fin (m + 1) → X := fun i ↦ (IsSingleValuedOn.chainSuffix hSV i x hx).val
  have hlast : z (Fin.last m) = x :=
    ((IsSingleValuedOn.chainSuffix hSV (Fin.last m) x hx).eq_val_of_mem
      (by rw [chainSuffix_last]; exact mem_singleton x)).symm
  have hstep : ∀ j : Fin m, z j.castSucc ∈ F j (z j.succ) := fun j ↦ by
    have hmem : z j.castSucc ∈ chainSuffix F j.castSucc x :=
      (IsSingleValuedOn.chainSuffix hSV j.castSucc x hx).val_mem
    rwa [chainSuffix_castSucc, (IsSingleValuedOn.chainSuffix hSV j.succ x hx).setComp_eq] at hmem
  refine ⟨z, ⟨hlast, hstep⟩, fun z' ⟨hlast', hstep'⟩ ↦ funext fun i ↦ ?_⟩
  have hmem : z i ∈ chainSuffix F i x := (IsSingleValuedOn.chainSuffix hSV i x hx).val_mem
  rw [(chainSuffix_eq_singleton_of_trajectory hSV hx hlast' hstep').1 i, mem_singleton_iff] at hmem
  exact hmem.symm

/-- Iterated composition $T^n$ of a set-valued self-map `T : X → Set X`. -/
def iterSetComp (T : X → Set X) : ℕ → X → Set X
  | 0 => fun x ↦ {x}
  | n + 1 => setComp T (iterSetComp T n)

@[simp, grind =] theorem iterSetComp_zero (T : X → Set X) (x : X) : iterSetComp T 0 x = {x} := rfl
theorem iterSetComp_succ (T : X → Set X) (n : ℕ) (x : X) :
    iterSetComp T (n + 1) x = setComp T (iterSetComp T n) x := rfl
theorem iterSetComp_one (T : X → Set X) (x : X) : iterSetComp T 1 x = T x := by
  ext y; simp [iterSetComp_succ]
theorem iterSetComp_succ_right (T : X → Set X) (n : ℕ) :
    iterSetComp T (n + 1) = setComp (iterSetComp T n) T := by
  induction n with
  | zero => simp [iterSetComp]
  | succ n ih =>
    change setComp T (iterSetComp T (n + 1)) = setComp (setComp T (iterSetComp T n)) T
    rw [ih, setComp_assoc]
@[simp] theorem image_iterSetComp_zero (T : X → Set X) (S : Set X) :
    SetValuedMap.image (iterSetComp T 0) S = S := by ext x; simp
theorem image_iterSetComp_succ (T : X → Set X) (n : ℕ) (S : Set X) :
    SetValuedMap.image (iterSetComp T (n + 1)) S =
      SetValuedMap.image T (SetValuedMap.image (iterSetComp T n) S) :=
  image_setComp T (iterSetComp T n) S
theorem mem_iterSetComp_of_mem_fixSet {T : X → Set X} {x : X} (hx : x ∈ fixSet T) (n : ℕ) :
    x ∈ iterSetComp T n x := by
  induction n with
  | zero => simp
  | succ n ih => exact mem_setComp_iff.mpr ⟨x, ih, hx⟩

end SetValuedPrimitives

/-! ### Metric projector, reflector, and affine star-projection APIs -/

section MetricProjGeneral

/-- Every nonempty closed subset of a proper pseudo-metric space has nonempty metric projection
fibers everywhere. -/
theorem metricProjSet_nonempty_of_isClosed {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    {C : Set X} (hC : IsClosed C) (hne : C.Nonempty) (x : X) :
    (NormedSpace.metricProjSet C x).Nonempty := hC.isProximinal hne x

/-- In a metric space, the metric projection of any `x ∈ C` onto `C` is `{x}`. -/
theorem metricProjSet_eq_singleton_of_mem {X : Type*} [MetricSpace X] {C : Set X} {x : X}
    (hx : x ∈ C) : NormedSpace.metricProjSet C x = {x} := by
  ext y; simp only [NormedSpace.mem_metricProjSet_iff, infDist_zero_of_mem hx, dist_eq_zero,
    mem_singleton_iff]
  exact ⟨fun ⟨_, hxy⟩ ↦ hxy.symm, fun h ↦ ⟨h ▸ hx, h.symm⟩⟩

end MetricProjGeneral

section MetricReflSeminormed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Metric reflector $R_C(x) = (2 P_C - \mathrm{Id})(x) = \{2 p - x \mid p \in P_C(x)\}$. -/
def metricReflSet (C : Set E) (x : E) : Set E :=
  (fun p ↦ (2 : ℝ) • p - x) '' NormedSpace.metricProjSet C x
theorem metricReflSet_def (C : Set E) (x : E) :
    metricReflSet C x = (fun p ↦ (2 : ℝ) • p - x) '' NormedSpace.metricProjSet C x := rfl
@[simp, grind =] theorem mem_metricReflSet_iff {C : Set E} {x y : E} :
    y ∈ metricReflSet C x ↔ ∃ p ∈ NormedSpace.metricProjSet C x, y = (2 : ℝ) • p - x := by
  simp only [metricReflSet_def, mem_image, eq_comm]
theorem two_smul_sub_mem_metricReflSet {C : Set E} {x p : E}
    (hp : p ∈ NormedSpace.metricProjSet C x) : (2 : ℝ) • p - x ∈ metricReflSet C x :=
  mem_metricReflSet_iff.mpr ⟨p, hp, rfl⟩

/-- Every nonempty closed subset of a proper real seminormed space has nonempty metric reflection
fibers everywhere. -/
theorem metricReflSet_nonempty_of_isClosed [ProperSpace E] {C : Set E} (hC : IsClosed C)
    (hne : C.Nonempty) (x : E) : (metricReflSet C x).Nonempty :=
  (metricProjSet_nonempty_of_isClosed hC hne x).image _

end MetricReflSeminormed

section MetricProjTranslate

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Translation equivariance of `NormedSpace.metricProjSet` along `(· + a) '' C`. -/
theorem metricProjSet_image_add_right (C : Set E) (a x : E) :
    NormedSpace.metricProjSet ((· + a) '' C) x =
      (· + a) '' NormedSpace.metricProjSet C (x - a) := by
  have hd (z : E) : dist x (z + a) = dist (x - a) z := by simp only [dist_eq_norm]; congr 1; abel
  have hdist : infDist x ((· + a) '' C) = infDist (x - a) C := by
    rcases C.eq_empty_or_nonempty with rfl | hne
    · simp
    · refine le_antisymm ((le_infDist hne).mpr fun z hz ↦ ?_)
        ((le_infDist (hne.image _)).mpr ?_)
      · rw [← hd z]; exact infDist_le_dist_of_mem ⟨z, hz, rfl⟩
      · rintro _ ⟨z, hz, rfl⟩; rw [hd z]; exact infDist_le_dist_of_mem hz
  ext y; simp only [NormedSpace.mem_metricProjSet_iff, mem_image, hdist]
  exact ⟨fun ⟨⟨z, hzC, hza⟩, hyd⟩ ↦ ⟨z, ⟨hzC, (hd z) ▸ hza ▸ hyd⟩, hza⟩,
    fun ⟨z, ⟨hzC, hzd⟩, hza⟩ ↦ ⟨⟨z, hzC, hza⟩, hza ▸ (hd z).trans hzd⟩⟩

theorem metricProjSet_add_singleton (C : Set E) (a x : E) :
    NormedSpace.metricProjSet (C + {a}) x = (· + a) '' NormedSpace.metricProjSet C (x - a) := by
  rw [add_singleton, metricProjSet_image_add_right]

end MetricProjTranslate

section MetricReflNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In a real normed space, the metric reflection of any `x ∈ C` across `C` is `{x}`. -/
theorem metricReflSet_eq_singleton_of_mem {C : Set E} {x : E} (hx : x ∈ C) :
    metricReflSet C x = {x} := by
  rw [metricReflSet_def, metricProjSet_eq_singleton_of_mem hx, image_singleton, two_smul,
    add_sub_cancel_right]

theorem isSingleValuedAt_metricReflSet_iff {C : Set E} {x : E} :
    IsSingleValuedAt (metricReflSet C) x ↔ IsSingleValuedAt (NormedSpace.metricProjSet C) x := by
  refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun ⟨p, hp⟩ ↦
    ⟨(2 : ℝ) • p - x, by rw [metricReflSet_def, hp, image_singleton]⟩⟩
  have hne : (NormedSpace.metricProjSet C x).Nonempty :=
    image_nonempty.mp (metricReflSet_def C x ▸ hz ▸ singleton_nonempty z)
  refine isSingleValuedAt_iff_nonempty_and_subsingleton.mpr ⟨hne, fun p₁ hp₁ p₂ hp₂ ↦ ?_⟩
  have hm₁ := two_smul_sub_mem_metricReflSet hp₁
  have hm₂ := two_smul_sub_mem_metricReflSet hp₂
  rw [hz, mem_singleton_iff] at hm₁ hm₂
  exact smul_right_injective E two_ne_zero (sub_left_inj.mp (hm₁.trans hm₂.symm))

end MetricReflNormed

section AffineSubspaceBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Bundled affine projection `E →ᵃ[ℝ] E` onto a nonempty affine subspace `s` whose direction
admits `Submodule.starProjection`, sending `x` to `s.direction.starProjection (x - p₀) + p₀`. -/
noncomputable def affineStarProjection (s : AffineSubspace ℝ E) [Nonempty s]
    [s.direction.HasOrthogonalProjection] : E →ᵃ[ℝ] E where
  toFun x := (s.direction.starProjection (x - (Classical.arbitrary s : E)) : E) +
    (Classical.arbitrary s : E)
  linear := s.direction.starProjection.toLinearMap
  map_vadd' x v := by
    simp only [vadd_eq_add, ContinuousLinearMap.coe_coe]
    have hs : v + x - (Classical.arbitrary s : E) = v + (x - (Classical.arbitrary s : E)) := by
      abel
    rw [hs, map_add, add_assoc]

theorem affineStarProjection_def (s : AffineSubspace ℝ E) [Nonempty s]
    [s.direction.HasOrthogonalProjection] (x : E) :
    affineStarProjection s x =
      (s.direction.starProjection (x - (Classical.arbitrary s : E)) : E) +
        (Classical.arbitrary s : E) := rfl

@[simp] theorem affineStarProjection_linear (s : AffineSubspace ℝ E) [Nonempty s]
    [s.direction.HasOrthogonalProjection] :
    (affineStarProjection s).linear = s.direction.starProjection.toLinearMap := rfl

/-- Basepoint-independent evaluation of `affineStarProjection s` at any `p₀ ∈ s`. -/
theorem affineStarProjection_apply_of_mem {s : AffineSubspace ℝ E} [Nonempty s]
    [s.direction.HasOrthogonalProjection] {p₀ : E} (hp₀ : p₀ ∈ s) (x : E) :
    affineStarProjection s x = (s.direction.starProjection (x - p₀) : E) + p₀ := by
  let q : E := Classical.arbitrary s
  have hmem : p₀ - q ∈ s.direction := s.vsub_mem_direction hp₀ (Classical.arbitrary s).2
  have hfix : (s.direction.starProjection (p₀ - q) : E) = p₀ - q :=
    Submodule.starProjection_eq_self_iff.mpr hmem
  have hsplit : x - q = (x - p₀) + (p₀ - q) := by abel
  rw [affineStarProjection_def, hsplit, map_add, hfix]
  abel

@[simp, grind .] theorem affineStarProjection_mem (s : AffineSubspace ℝ E) [Nonempty s]
    [s.direction.HasOrthogonalProjection] (x : E) : affineStarProjection s x ∈ s := by
  rw [affineStarProjection_def, ← vadd_eq_add]
  exact AffineSubspace.vadd_mem_of_mem_direction
    (s.direction.starProjection_apply_mem _) (Classical.arbitrary s).2

@[simp, grind =] theorem affineStarProjection_eq_self_of_mem {s : AffineSubspace ℝ E} [Nonempty s]
    [s.direction.HasOrthogonalProjection] {x : E} (hx : x ∈ s) :
    affineStarProjection s x = x := by
  rw [affineStarProjection_apply_of_mem hx, sub_self, map_zero, zero_add]

/-- `affineStarProjection` is idempotent. -/
@[grind =] theorem affineStarProjection_idem (s : AffineSubspace ℝ E) [Nonempty s]
    [s.direction.HasOrthogonalProjection] (x : E) :
    affineStarProjection s (affineStarProjection s x) = affineStarProjection s x :=
  affineStarProjection_eq_self_of_mem (affineStarProjection_mem s x)

/-- Bundled affine projection `E →ᵃ[ℝ] E` onto the translated subspace `(K : Set E) + {a}`. -/
noncomputable def translateStarProjection (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    (a : E) : E →ᵃ[ℝ] E where
  toFun x := (K.starProjection (x - a) : E) + a
  linear := K.starProjection.toLinearMap
  map_vadd' x v := by
    simp only [vadd_eq_add, ContinuousLinearMap.coe_coe]
    have hs : v + x - a = v + (x - a) := by abel
    rw [hs, map_add, add_assoc]

theorem translateStarProjection_def (K : Submodule ℝ E) [K.HasOrthogonalProjection] (a x : E) :
    translateStarProjection K a x = (K.starProjection (x - a) : E) + a := rfl
@[simp, grind =] theorem translateStarProjection_apply (K : Submodule ℝ E)
    [K.HasOrthogonalProjection] (a x : E) :
    translateStarProjection K a x = (K.starProjection (x - a) : E) + a := rfl

/-- For `K : Submodule ℝ E` with `HasOrthogonalProjection`, `metricProjSet (K : Set E) x` is
`{(K.starProjection x : E)}`. -/
theorem metricProjSet_submodule_eq_singleton (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    (x : E) : NormedSpace.metricProjSet (K : Set E) x = {(K.starProjection x : E)} := by
  have hK := K.isChebyshev_of_hasOrthogonalProjection
  ext y
  rw [← NormedSpace.eq_chebyshevProj_iff hK, K.chebyshevProj_eq_starProjection hK x,
    mem_singleton_iff]

/-- Metric projection onto `(· + a) '' (K : Set E)` is `{(K.starProjection (x - a) : E) + a}`. -/
theorem metricProjSet_translate_submodule_eq_singleton (K : Submodule ℝ E)
    [K.HasOrthogonalProjection] (a x : E) :
    NormedSpace.metricProjSet ((· + a) '' (K : Set E)) x =
      {(K.starProjection (x - a) : E) + a} := by
  rw [metricProjSet_image_add_right, metricProjSet_submodule_eq_singleton, image_singleton]

/-- Metric projection onto `(K : Set E) + {a}` is `{(K.starProjection (x - a) : E) + a}`. -/
theorem metricProjSet_add_singleton_submodule_eq_singleton (K : Submodule ℝ E)
    [K.HasOrthogonalProjection] (a x : E) :
    NormedSpace.metricProjSet ((K : Set E) + {a}) x =
      {(K.starProjection (x - a) : E) + a} := by
  rw [add_singleton, metricProjSet_translate_submodule_eq_singleton]

/-- For a nonempty affine subspace `s` whose direction has `HasOrthogonalProjection`,
`NormedSpace.metricProjSet (s : Set E) x = {affineStarProjection s x}`. -/
theorem metricProjSet_affineSubspace_eq_singleton (s : AffineSubspace ℝ E) [Nonempty s]
    [s.direction.HasOrthogonalProjection] (x : E) :
    NormedSpace.metricProjSet (s : Set E) x = {affineStarProjection s x} := by
  obtain ⟨p₀, hp₀⟩ := ‹Nonempty s›
  have hset : (s : Set E) = (· + p₀) '' (s.direction : Set E) := by
    ext y; simp only [SetLike.mem_coe, mem_image]
    refine ⟨fun hy ↦ ⟨y - p₀, s.vsub_mem_direction hy hp₀, sub_add_cancel y p₀⟩, ?_⟩
    rintro ⟨v, hv, rfl⟩
    simpa only [vadd_eq_add] using AffineSubspace.vadd_mem_of_mem_direction hv hp₀
  rw [hset, metricProjSet_translate_submodule_eq_singleton, affineStarProjection_apply_of_mem hp₀]

/-- Metric reflector across an affine subspace `s` is `{(2 : ℝ) • affineStarProjection s x - x}`. -/
theorem metricReflSet_affineSubspace_eq_singleton (s : AffineSubspace ℝ E) [Nonempty s]
    [s.direction.HasOrthogonalProjection] (x : E) :
    metricReflSet (s : Set E) x = {(2 : ℝ) • affineStarProjection s x - x} := by
  rw [metricReflSet_def, metricProjSet_affineSubspace_eq_singleton, image_singleton]

end AffineSubspaceBridge

/-! ### Normal cones, contingent cone `liminf`, and set regularities -/

section NormalConesSeminormed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Proximal normal cone $N^P_\Omega(a) = \mathrm{cone}(P_\Omega^{-1}(a) - a)$ for $a \in \Omega$,
and $\emptyset$ for $a \notin \Omega$. -/
def proximalNormalCone (Ω : Set E) (a : E) : Set E :=
  {v : E | a ∈ Ω ∧ ∃ t : ℝ, 0 ≤ t ∧ ∃ p ∈ SetValuedMap.inv (NormedSpace.metricProjSet Ω) a,
    v = t • (p - a)}
theorem proximalNormalCone_def (Ω : Set E) (a : E) :
    proximalNormalCone Ω a = {v : E | a ∈ Ω ∧ ∃ t : ℝ, 0 ≤ t ∧
      ∃ p ∈ SetValuedMap.inv (NormedSpace.metricProjSet Ω) a, v = t • (p - a)} := rfl
@[simp, grind =] theorem mem_proximalNormalCone_iff {Ω : Set E} {a v : E} :
    v ∈ proximalNormalCone Ω a ↔ a ∈ Ω ∧ ∃ t : ℝ, 0 ≤ t ∧
      ∃ p ∈ SetValuedMap.inv (NormedSpace.metricProjSet Ω) a, v = t • (p - a) := Iff.rfl
theorem proximalNormalCone_of_notMem {Ω : Set E} {a : E} (ha : a ∉ Ω) :
    proximalNormalCone Ω a = ∅ := by ext v; simp [ha]
theorem zero_mem_proximalNormalCone_of_mem {Ω : Set E} {a : E} (ha : a ∈ Ω) :
    (0 : E) ∈ proximalNormalCone Ω a :=
  ⟨ha, 0, le_rfl, a, NormedSpace.self_mem_metricProjSet ha, by simp⟩
theorem smul_mem_proximalNormalCone {Ω : Set E} {a v : E} (hv : v ∈ proximalNormalCone Ω a)
    {c : ℝ} (hc : 0 ≤ c) : c • v ∈ proximalNormalCone Ω a := by
  rcases hv with ⟨ha, t, ht, p, hp, rfl⟩
  exact ⟨ha, c * t, mul_nonneg hc ht, p, hp, (mul_smul c t (p - a)).symm⟩
theorem sub_mem_proximalNormalCone_of_mem_metricProjSet {Ω : Set E} {a p : E}
    (hp : a ∈ NormedSpace.metricProjSet Ω p) : p - a ∈ proximalNormalCone Ω a :=
  ⟨hp.1, 1, zero_le_one, p, hp, (one_smul ℝ (p - a)).symm⟩

/-- Limiting proximal normal cone $N_\Omega(a)$ at `a ∈ Ω`, and `∅` for `a ∉ Ω`. -/
def limitingProximalNormalCone (Ω : Set E) (a : E) : Set E :=
  {v : E | a ∈ Ω ∧ ∃ (xseq vseq : ℕ → E), Tendsto xseq atTop (𝓝 a) ∧
    Tendsto vseq atTop (𝓝 v) ∧ ∀ n, vseq n ∈ proximalNormalCone Ω (xseq n)}
theorem limitingProximalNormalCone_def (Ω : Set E) (a : E) :
    limitingProximalNormalCone Ω a = {v : E | a ∈ Ω ∧ ∃ (xseq vseq : ℕ → E),
      Tendsto xseq atTop (𝓝 a) ∧ Tendsto vseq atTop (𝓝 v) ∧
      ∀ n, vseq n ∈ proximalNormalCone Ω (xseq n)} := rfl
@[simp, grind =] theorem mem_limitingProximalNormalCone_iff {Ω : Set E} {a v : E} :
    v ∈ limitingProximalNormalCone Ω a ↔ a ∈ Ω ∧ ∃ (xseq vseq : ℕ → E),
      Tendsto xseq atTop (𝓝 a) ∧ Tendsto vseq atTop (𝓝 v) ∧
      ∀ n, vseq n ∈ proximalNormalCone Ω (xseq n) := Iff.rfl
theorem limitingProximalNormalCone_of_notMem {Ω : Set E} {a : E} (ha : a ∉ Ω) :
    limitingProximalNormalCone Ω a = ∅ := by ext v; simp [ha]
theorem proximalNormalCone_subset_limitingProximalNormalCone (Ω : Set E) (a : E) :
    proximalNormalCone Ω a ⊆ limitingProximalNormalCone Ω a :=
  fun v hv ↦ ⟨hv.1, fun _ ↦ a, fun _ ↦ v, tendsto_const_nhds, tendsto_const_nhds, fun _ ↦ hv⟩

end NormalConesSeminormed

section ProxRegular

/-- `Ω : Set X` is prox-regular if its metric projector is single-valued on an open superset. -/
def IsProxRegularSet {X : Type*} [PseudoMetricSpace X] (Ω : Set X) : Prop :=
  ∃ U : Set X, IsOpen U ∧ Ω ⊆ U ∧ IsSingleValuedOn (NormedSpace.metricProjSet Ω) U
theorem isProxRegularSet_def {X : Type*} [PseudoMetricSpace X] (Ω : Set X) :
    IsProxRegularSet Ω =
      (∃ U : Set X, IsOpen U ∧ Ω ⊆ U ∧ IsSingleValuedOn (NormedSpace.metricProjSet Ω) U) := rfl
@[simp, grind =] theorem isProxRegularSet_iff {X : Type*} [PseudoMetricSpace X] {Ω : Set X} :
    IsProxRegularSet Ω ↔
      ∃ U : Set X, IsOpen U ∧ Ω ⊆ U ∧ IsSingleValuedOn (NormedSpace.metricProjSet Ω) U := Iff.rfl

end ProxRegular

section SuperRegularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Inner-product characterization of `a ∈ NormedSpace.metricProjSet Ω (a + v)`. -/
theorem mem_metricProjSet_add_iff_inner_le_half_sq {Ω : Set E} {a v : E} :
    a ∈ NormedSpace.metricProjSet Ω (a + v) ↔
      a ∈ Ω ∧ ∀ x ∈ Ω, ⟪v, x - a⟫_ℝ ≤ (1 / 2) * ‖x - a‖ ^ 2 := by
  constructor
  · intro ha
    have hmem := (NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le ⟨a, ha.1⟩).mp ha
    refine ⟨hmem.1, fun x hx ↦ ?_⟩
    have hle : ‖v‖ ≤ ‖v - (x - a)‖ := by
      have h1 := hmem.2 x hx; have hs : a + v - x = v - (x - a) := by abel
      rwa [add_sub_cancel_left, hs] at h1
    have hsq := pow_le_pow_left₀ (norm_nonneg v) hle 2
    rw [norm_sub_sq_real] at hsq; linarith
  · rintro ⟨ha, hinner⟩
    refine (NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le ⟨a, ha⟩).mpr ⟨ha, fun x hx ↦ ?_⟩
    have h1 := hinner x hx; have hs : a + v - x = v - (x - a) := by abel
    rw [add_sub_cancel_left, hs]
    have hsq : ‖v‖ ^ 2 ≤ ‖v - (x - a)‖ ^ 2 := by rw [norm_sub_sq_real]; linarith
    exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa only [sq] using hsq)

/-- Quadratic variational characterization of `proximalNormalCone Ω a` in an inner product space. -/
theorem mem_proximalNormalCone_iff_exists_sq {Ω : Set E} {a v : E} :
    v ∈ proximalNormalCone Ω a ↔
      a ∈ Ω ∧ ∃ σ : ℝ, 0 ≤ σ ∧ ∀ x ∈ Ω, ⟪v, x - a⟫_ℝ ≤ σ * ‖x - a‖ ^ 2 := by
  rw [mem_proximalNormalCone_iff]
  constructor
  · rintro ⟨ha, t, ht, p, hp, rfl⟩
    rw [SetValuedMap.mem_inv_iff] at hp
    have hp' : a ∈ NormedSpace.metricProjSet Ω (a + (p - a)) := by simpa [add_sub_cancel] using hp
    have hhalf := (mem_metricProjSet_add_iff_inner_le_half_sq.mp hp').2
    refine ⟨ha, t / 2, div_nonneg ht zero_le_two, fun x hx ↦ ?_⟩
    rw [inner_smul_left, RCLike.conj_to_real]
    linarith [mul_le_mul_of_nonneg_left (hhalf x hx) ht]
  · rintro ⟨ha, σ, hσ, hinner⟩
    let μ : ℝ := 2 * (σ + 1)
    have hμ : 0 < μ := by positivity
    refine ⟨ha, μ, hμ.le, a + μ⁻¹ • v, ?_, by rw [add_sub_cancel_left, smul_inv_smul₀ hμ.ne']⟩
    rw [SetValuedMap.mem_inv_iff, mem_metricProjSet_add_iff_inner_le_half_sq]
    refine ⟨ha, fun x hx ↦ ?_⟩
    rw [inner_smul_left, RCLike.conj_to_real]
    have hle : ⟪v, x - a⟫_ℝ ≤ (σ + 1) * ‖x - a‖ ^ 2 :=
      (hinner x hx).trans (by nlinarith [sq_nonneg ‖x - a‖])
    have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hμ.le)
    have hsimp : μ⁻¹ * ((σ + 1) * ‖x - a‖ ^ 2) = (1 / 2) * ‖x - a‖ ^ 2 := by dsimp [μ]; field_simp
    linarith

/-- `Ω` is `εU`-super-regular at a distance relative to `Λ` at `x₀` on open neighborhood `U`. -/
def IsEpsSuperRegularOn (Ω Λ U : Set E) (x₀ : E) (εU : ℝ) : Prop :=
  IsOpen U ∧ x₀ ∈ U ∧
    ∀ y' ∈ U ∩ Λ, ∀ y ∈ NormedSpace.metricProjSet Ω y', ∀ x, ∀ v ∈ proximalNormalCone Ω x,
      x + v ∈ U → x ∈ NormedSpace.metricProjSet Ω (x + v) →
      ⟪v - (y' - y), y - x⟫_ℝ ≤ εU * ‖v - (y' - y)‖ * ‖y - x‖
theorem isEpsSuperRegularOn_def (Ω Λ U : Set E) (x₀ : E) (εU : ℝ) :
    IsEpsSuperRegularOn Ω Λ U x₀ εU = (IsOpen U ∧ x₀ ∈ U ∧
      ∀ y' ∈ U ∩ Λ, ∀ y ∈ NormedSpace.metricProjSet Ω y', ∀ x, ∀ v ∈ proximalNormalCone Ω x,
        x + v ∈ U → x ∈ NormedSpace.metricProjSet Ω (x + v) →
        ⟪v - (y' - y), y - x⟫_ℝ ≤ εU * ‖v - (y' - y)‖ * ‖y - x‖) := rfl
@[simp, grind =] theorem isEpsSuperRegularOn_iff {Ω Λ U : Set E} {x₀ : E} {εU : ℝ} :
    IsEpsSuperRegularOn Ω Λ U x₀ εU ↔ IsOpen U ∧ x₀ ∈ U ∧
      ∀ y' ∈ U ∩ Λ, ∀ y ∈ NormedSpace.metricProjSet Ω y', ∀ x, ∀ v ∈ proximalNormalCone Ω x,
        x + v ∈ U → x ∈ NormedSpace.metricProjSet Ω (x + v) →
        ⟪v - (y' - y), y - x⟫_ℝ ≤ εU * ‖v - (y' - y)‖ * ‖y - x‖ := Iff.rfl
theorem IsEpsSuperRegularOn.mono_eps {Ω Λ U : Set E} {x₀ : E} {ε₁ ε₂ : ℝ}
    (h : IsEpsSuperRegularOn Ω Λ U x₀ ε₁) (hε : ε₁ ≤ ε₂) : IsEpsSuperRegularOn Ω Λ U x₀ ε₂ := by
  refine ⟨h.1, h.2.1, fun y' hy' y hy x v hv hxvU hxP ↦
    (h.2.2 y' hy' y hy x v hv hxvU hxP).trans ?_⟩
  simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_right hε (mul_nonneg (norm_nonneg _) (norm_nonneg _))
theorem IsEpsSuperRegularOn.mono_rel {Ω Λ₁ Λ₂ U : Set E} {x₀ : E} {εU : ℝ}
    (h : IsEpsSuperRegularOn Ω Λ₂ U x₀ εU) (hΛ : Λ₁ ⊆ Λ₂) : IsEpsSuperRegularOn Ω Λ₁ U x₀ εU :=
  ⟨h.1, h.2.1, fun y' hy' ↦ h.2.2 y' ⟨hy'.1, hΛ hy'.2⟩⟩
theorem IsEpsSuperRegularOn.inter_open {Ω Λ U W : Set E} {x₀ : E} {εU : ℝ}
    (h : IsEpsSuperRegularOn Ω Λ U x₀ εU) (hW : IsOpen W) (hxW : x₀ ∈ W) :
    IsEpsSuperRegularOn Ω Λ (U ∩ W) x₀ εU :=
  ⟨h.1.inter hW, ⟨h.2.1, hxW⟩, fun y' hy' y hy x v hv hxv hxP ↦
    h.2.2 y' ⟨hy'.1.1, hy'.2⟩ y hy x v hv hxv.1 hxP⟩

/-- `Ω` is `ε`-super-regular at a distance relative to `Λ` at `x₀`. -/
def IsEpsSuperRegularAt (Ω Λ : Set E) (x₀ : E) (ε : ℝ) : Prop :=
  ∃ U : Set E, IsEpsSuperRegularOn Ω Λ U x₀ ε
theorem isEpsSuperRegularAt_def (Ω Λ : Set E) (x₀ : E) (ε : ℝ) :
    IsEpsSuperRegularAt Ω Λ x₀ ε = (∃ U : Set E, IsEpsSuperRegularOn Ω Λ U x₀ ε) := rfl
@[simp, grind =] theorem isEpsSuperRegularAt_iff {Ω Λ : Set E} {x₀ : E} {ε : ℝ} :
    IsEpsSuperRegularAt Ω Λ x₀ ε ↔ ∃ U : Set E, IsEpsSuperRegularOn Ω Λ U x₀ ε := Iff.rfl
theorem IsEpsSuperRegularAt.mono_eps {Ω Λ : Set E} {x₀ : E} {ε₁ ε₂ : ℝ}
    (h : IsEpsSuperRegularAt Ω Λ x₀ ε₁) (hε : ε₁ ≤ ε₂) : IsEpsSuperRegularAt Ω Λ x₀ ε₂ :=
  let ⟨U, hU⟩ := h; ⟨U, hU.mono_eps hε⟩
theorem IsEpsSuperRegularAt.mono_rel {Ω Λ₁ Λ₂ : Set E} {x₀ : E} {ε : ℝ}
    (h : IsEpsSuperRegularAt Ω Λ₂ x₀ ε) (hΛ : Λ₁ ⊆ Λ₂) : IsEpsSuperRegularAt Ω Λ₁ x₀ ε :=
  let ⟨U, hU⟩ := h; ⟨U, hU.mono_rel hΛ⟩

/-- `Ω` is super-regular at a distance relative to `Λ` at `x₀`. -/
def IsSuperRegularAt (Ω Λ : Set E) (x₀ : E) : Prop := ∀ ε : ℝ, 0 < ε → IsEpsSuperRegularAt Ω Λ x₀ ε
theorem isSuperRegularAt_def (Ω Λ : Set E) (x₀ : E) :
    IsSuperRegularAt Ω Λ x₀ = (∀ ε : ℝ, 0 < ε → IsEpsSuperRegularAt Ω Λ x₀ ε) := rfl
@[simp, grind =] theorem isSuperRegularAt_iff {Ω Λ : Set E} {x₀ : E} :
    IsSuperRegularAt Ω Λ x₀ ↔ ∀ ε : ℝ, 0 < ε → IsEpsSuperRegularAt Ω Λ x₀ ε := Iff.rfl
theorem IsSuperRegularAt.mono_rel {Ω Λ₁ Λ₂ : Set E} {x₀ : E}
    (h : IsSuperRegularAt Ω Λ₂ x₀) (hΛ : Λ₁ ⊆ Λ₂) : IsSuperRegularAt Ω Λ₁ x₀ :=
  fun ε hε ↦ (h ε hε).mono_rel hΛ

end SuperRegularity

section ContingentAndShapiro

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Difference-quotient distance `h ↦ infDist (x₀ + h • v) A / h` is bounded below on `𝓝[>] 0`. -/
theorem isBoundedUnder_ge_infDist_div (A : Set E) (x₀ v : E) :
    IsBoundedUnder (· ≥ ·) (𝓝[>] (0 : ℝ)) (fun h : ℝ ↦ infDist (x₀ + h • v) A / h) := by
  refine ⟨0, eventually_map.mpr ?_⟩
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h); exact div_nonneg infDist_nonneg hh.le

theorem isBoundedUnder_le_infDist_div_of_mem {A : Set E} {x₀ : E} (hx₀ : x₀ ∈ A) (v : E) :
    IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ)) (fun h : ℝ ↦ infDist (x₀ + h • v) A / h) := by
  refine ⟨‖v‖, eventually_map.mpr ?_⟩
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  refine (div_le_iff₀ hh).mpr ?_
  calc infDist (x₀ + h • v) A ≤ dist (x₀ + h • v) x₀ := infDist_le_dist_of_mem hx₀
    _ = ‖h • v‖ := by simp [dist_eq_norm]
    _ = ‖v‖ * h := by rw [norm_smul, Real.norm_of_nonneg hh.le, mul_comm]

/-- For `x₀ ∈ A`, `h ↦ infDist (x₀ + h • v) A / h` is cobounded under `(· ≥ ·)` along `𝓝[>] 0`. -/
theorem isCoboundedUnder_ge_infDist_div_of_mem {A : Set E} {x₀ : E} (hx₀ : x₀ ∈ A) (v : E) :
    IsCoboundedUnder (· ≥ ·) (𝓝[>] (0 : ℝ)) (fun h : ℝ ↦ infDist (x₀ + h • v) A / h) := by
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨_, hb⟩ := (isBoundedUnder_le_infDist_div_of_mem hx₀ v).eventually_le
  exact IsCoboundedUnder.of_frequently_le hb.frequently

theorem liminf_infDist_div_nonneg {A : Set E} {x₀ : E} (hx₀ : x₀ ∈ A) (v : E) :
    0 ≤ liminf (fun h : ℝ ↦ infDist (x₀ + h • v) A / h) (𝓝[>] (0 : ℝ)) := by
  refine le_liminf_of_le (isCoboundedUnder_ge_infDist_div_of_mem hx₀ v) ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h); exact div_nonneg infDist_nonneg hh.le

/-- Contingent cone `liminf` characterization at `x₀ ∈ A`:
`v ∈ posTangentConeAt A x₀ ↔ liminf_{h → 0⁺} infDist (x₀ + h • v) A / h = 0`. -/
theorem mem_posTangentConeAt_iff_liminf_infDist_div_eq_zero {A : Set E} {x₀ v : E}
    (hx₀ : x₀ ∈ A) : v ∈ posTangentConeAt A x₀ ↔
      liminf (fun h : ℝ ↦ infDist (x₀ + h • v) A / h) (𝓝[>] (0 : ℝ)) = 0 := by
  rw [VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos]
  have hbdd := isBoundedUnder_ge_infDist_div A x₀ v
  have hcob := isCoboundedUnder_ge_infDist_div_of_mem hx₀ v
  constructor
  · rintro ⟨h, w, hhpos, hh0, hw, hmem⟩
    refine le_antisymm ?_ (liminf_infDist_div_nonneg hx₀ v)
    rw [liminf_le_iff hcob hbdd]; intro ε hε
    have htend_h : Tendsto h atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hh0, Eventually.of_forall hhpos⟩
    have hnorm0 : Tendsto (fun n ↦ ‖v - w n‖) atTop (𝓝 0) := by
      simpa only [sub_self, norm_zero] using ((tendsto_const_nhds (x := v)).sub hw).norm
    have hlt : ∀ᶠ n in atTop, infDist (x₀ + h n • v) A / h n < ε := by
      filter_upwards [hnorm0.eventually (Iio_mem_nhds hε)] with n hn
      have hdist : infDist (x₀ + h n • v) A ≤ ‖v - w n‖ * h n := by
        calc infDist (x₀ + h n • v) A ≤ dist (x₀ + h n • v) (x₀ + h n • w n) :=
              infDist_le_dist_of_mem (hmem n)
          _ = ‖h n • (v - w n)‖ := by rw [dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub]
          _ = ‖v - w n‖ * h n := by rw [norm_smul, Real.norm_of_nonneg (hhpos n).le, mul_comm]
      exact lt_of_le_of_lt ((div_le_iff₀ (hhpos n)).mpr hdist) hn
    by_contra hnot; rw [Filter.not_frequently] at hnot
    obtain ⟨n, hn_lt, hn_ge⟩ := (hlt.and (htend_h.eventually hnot)).exists; exact hn_ge hn_lt
  · intro hlim
    have hex : ∀ n : ℕ, ∃ h ∈ Ioo (0 : ℝ) (1 / ((n : ℝ) + 1)),
        ∃ y ∈ A, dist (x₀ + h • v) y < (1 / ((n : ℝ) + 1)) * h := fun n ↦ by
      let ε : ℝ := 1 / ((n : ℝ) + 1); have hε : 0 < ε := by positivity
      have hfreq := frequently_lt_of_liminf_lt hcob (hlim.trans_lt hε)
      obtain ⟨h, hh_lt, hh_mem⟩ := (hfreq.and_eventually (Ioo_mem_nhdsGT hε)).exists
      obtain ⟨y, hyA, hyd⟩ := (infDist_lt_iff ⟨x₀, hx₀⟩).mp ((div_lt_iff₀ hh_mem.1).mp hh_lt)
      exact ⟨h, hh_mem, y, hyA, hyd⟩
    choose h hh y hyA hyd using hex
    refine ⟨h, fun n ↦ (h n)⁻¹ • (y n - x₀), fun n ↦ (hh n).1,
      squeeze_zero (fun n ↦ (hh n).1.le) (fun n ↦ (hh n).2.le)
        tendsto_one_div_add_atTop_nhds_zero_nat, ?_, fun n ↦ ?_⟩
    · rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hsub : (h n)⁻¹ • (y n - x₀) - v = (h n)⁻¹ • (y n - (x₀ + h n • v)) := by
        conv_rhs => rw [sub_add_eq_sub_sub, smul_sub, inv_smul_smul₀ (hh n).1.ne']
      rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hh n).1.le), ← dist_eq_norm,
        dist_comm]
      exact ((inv_mul_lt_iff₀ (hh n).1).mpr (mul_comm _ (h n) ▸ hyd n)).le
    · rw [smul_inv_smul₀ (hh n).1.ne', add_sub_cancel]; exact hyA n

/-- `A` satisfies the Shapiro$^+$ property at `x₀ ∈ A` on neighborhood `V ∈ 𝓝 x₀` with rate `k`. -/
def HasShapiroPlusOn (A V : Set E) (x₀ : E) (k : ℝ) : Prop :=
  x₀ ∈ A ∧ V ∈ 𝓝 x₀ ∧ 0 < k ∧
    ∀ x ∈ V, ∀ y ∈ A ∩ V, infDist (x - y) (posTangentConeAt A y) ≤ k * ‖x - y‖
theorem hasShapiroPlusOn_def (A V : Set E) (x₀ : E) (k : ℝ) :
    HasShapiroPlusOn A V x₀ k = (x₀ ∈ A ∧ V ∈ 𝓝 x₀ ∧ 0 < k ∧
      ∀ x ∈ V, ∀ y ∈ A ∩ V, infDist (x - y) (posTangentConeAt A y) ≤ k * ‖x - y‖) := rfl
@[simp, grind =] theorem hasShapiroPlusOn_iff {A V : Set E} {x₀ : E} {k : ℝ} :
    HasShapiroPlusOn A V x₀ k ↔ x₀ ∈ A ∧ V ∈ 𝓝 x₀ ∧ 0 < k ∧
      ∀ x ∈ V, ∀ y ∈ A ∩ V, infDist (x - y) (posTangentConeAt A y) ≤ k * ‖x - y‖ := Iff.rfl
theorem HasShapiroPlusOn.mono_const {A V : Set E} {x₀ : E} {k₁ k₂ : ℝ}
    (h : HasShapiroPlusOn A V x₀ k₁) (hk : k₁ ≤ k₂) : HasShapiroPlusOn A V x₀ k₂ :=
  ⟨h.1, h.2.1, h.2.2.1.trans_le hk, fun x hx y hy ↦
    (h.2.2.2 x hx y hy).trans (mul_le_mul_of_nonneg_right hk (norm_nonneg _))⟩
theorem HasShapiroPlusOn.inter_nhds {A V W : Set E} {x₀ : E} {k : ℝ}
    (h : HasShapiroPlusOn A V x₀ k) (hW : W ∈ 𝓝 x₀) : HasShapiroPlusOn A (V ∩ W) x₀ k :=
  ⟨h.1, Filter.inter_mem h.2.1 hW, h.2.2.1, fun x hx y hy ↦ h.2.2.2 x hx.1 y ⟨hy.1, hy.2.1⟩⟩

/-- `A` satisfies the Shapiro$^+$ property at `x₀` with constant `k`. -/
def HasShapiroPlusAt (A : Set E) (x₀ : E) (k : ℝ) : Prop := ∃ V : Set E, HasShapiroPlusOn A V x₀ k
theorem hasShapiroPlusAt_def (A : Set E) (x₀ : E) (k : ℝ) :
    HasShapiroPlusAt A x₀ k = (∃ V : Set E, HasShapiroPlusOn A V x₀ k) := rfl
@[simp, grind =] theorem hasShapiroPlusAt_iff {A : Set E} {x₀ : E} {k : ℝ} :
    HasShapiroPlusAt A x₀ k ↔ ∃ V : Set E, HasShapiroPlusOn A V x₀ k := Iff.rfl
theorem HasShapiroPlusAt.mono_const {A : Set E} {x₀ : E} {k₁ k₂ : ℝ}
    (h : HasShapiroPlusAt A x₀ k₁) (hk : k₁ ≤ k₂) : HasShapiroPlusAt A x₀ k₂ :=
  let ⟨V, hV⟩ := h; ⟨V, hV.mono_const hk⟩

end ContingentAndShapiro

/-! ### Pointwise operator regularities, approximation, and almost fixed points -/

section OperatorRegularitiesSeminormed

variable {E : Type*} [SeminormedAddCommGroup E]

/-- `T` is pointwise almost nonexpansive on `D` at `y` with violation `ε`. -/
def IsPointwiseAlmostNonexpansiveWith (D : Set E) (y : E) (ε : ℝ) (T : E → Set E) : Prop :=
  ∀ x ∈ D, ∀ xPlus ∈ T x, ∀ yPlus ∈ T y, ‖xPlus - yPlus‖ ≤ √(1 + ε) * ‖x - y‖
theorem isPointwiseAlmostNonexpansiveWith_def (D : Set E) (y : E) (ε : ℝ) (T : E → Set E) :
    IsPointwiseAlmostNonexpansiveWith D y ε T =
      (∀ x ∈ D, ∀ xPlus ∈ T x, ∀ yPlus ∈ T y, ‖xPlus - yPlus‖ ≤ √(1 + ε) * ‖x - y‖) := rfl
@[simp, grind =]
theorem isPointwiseAlmostNonexpansiveWith_iff {D : Set E} {y : E} {ε : ℝ} {T : E → Set E} :
    IsPointwiseAlmostNonexpansiveWith D y ε T ↔
      ∀ x ∈ D, ∀ xPlus ∈ T x, ∀ yPlus ∈ T y, ‖xPlus - yPlus‖ ≤ √(1 + ε) * ‖x - y‖ := Iff.rfl
theorem IsPointwiseAlmostNonexpansiveWith.mono_set {D₁ D₂ : Set E} {y : E} {ε : ℝ}
    {T : E → Set E} (h : IsPointwiseAlmostNonexpansiveWith D₂ y ε T) (hD : D₁ ⊆ D₂) :
    IsPointwiseAlmostNonexpansiveWith D₁ y ε T := fun x hx ↦ h x (hD hx)
theorem IsPointwiseAlmostNonexpansiveWith.mono_eps {D : Set E} {y : E} {ε₁ ε₂ : ℝ}
    {T : E → Set E} (h : IsPointwiseAlmostNonexpansiveWith D y ε₁ T) (hε : ε₁ ≤ ε₂) :
    IsPointwiseAlmostNonexpansiveWith D y ε₂ T :=
  fun x hx xPlus hxP yPlus hyP ↦ (h x hx xPlus hxP yPlus hyP).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) (norm_nonneg _))

/-- `T` is pointwise almost nonexpansive on `D` at `y` for some `ε ∈ [0, 1)`. -/
def IsPointwiseAlmostNonexpansive (D : Set E) (y : E) (T : E → Set E) : Prop :=
  ∃ ε ∈ Ico (0 : ℝ) 1, IsPointwiseAlmostNonexpansiveWith D y ε T
theorem isPointwiseAlmostNonexpansive_def (D : Set E) (y : E) (T : E → Set E) :
    IsPointwiseAlmostNonexpansive D y T =
      (∃ ε ∈ Ico (0 : ℝ) 1, IsPointwiseAlmostNonexpansiveWith D y ε T) := rfl
@[simp, grind =] theorem isPointwiseAlmostNonexpansive_iff {D : Set E} {y : E} {T : E → Set E} :
    IsPointwiseAlmostNonexpansive D y T ↔
      ∃ ε ∈ Ico (0 : ℝ) 1, IsPointwiseAlmostNonexpansiveWith D y ε T := Iff.rfl

/-- `T` is nonexpansive on `D` (`ε = 0` at every `y ∈ D`). -/
def IsSetNonexpansiveOn (D : Set E) (T : E → Set E) : Prop :=
  ∀ y ∈ D, IsPointwiseAlmostNonexpansiveWith D y 0 T
theorem isSetNonexpansiveOn_def (D : Set E) (T : E → Set E) :
    IsSetNonexpansiveOn D T = (∀ y ∈ D, IsPointwiseAlmostNonexpansiveWith D y 0 T) := rfl
@[simp, grind =] theorem isSetNonexpansiveOn_iff {D : Set E} {T : E → Set E} :
    IsSetNonexpansiveOn D T ↔ ∀ y ∈ D, IsPointwiseAlmostNonexpansiveWith D y 0 T := Iff.rfl
theorem isSetNonexpansiveOn_iff_norm_sub_le {D : Set E} {T : E → Set E} :
    IsSetNonexpansiveOn D T ↔
      ∀ y ∈ D, ∀ x ∈ D, ∀ xPlus ∈ T x, ∀ yPlus ∈ T y, ‖xPlus - yPlus‖ ≤ ‖x - y‖ := by simp

/-- `T` is pointwise almost `α`-firmly nonexpansive on `D` at `y` with parameters `α` and `ε`. -/
def IsPointwiseAlmostAlphaFNEWith (D : Set E) (y : E) (α ε : ℝ) (T : E → Set E) : Prop :=
  ∀ x ∈ D, ∀ xPlus ∈ T x, ∀ yPlus ∈ T y,
    ‖xPlus - yPlus‖ ^ 2 ≤
      (1 + ε) * ‖x - y‖ ^ 2 - ((1 - α) / α) * ‖(xPlus - x) - (yPlus - y)‖ ^ 2
theorem isPointwiseAlmostAlphaFNEWith_def (D : Set E) (y : E) (α ε : ℝ) (T : E → Set E) :
    IsPointwiseAlmostAlphaFNEWith D y α ε T = (∀ x ∈ D, ∀ xPlus ∈ T x, ∀ yPlus ∈ T y,
      ‖xPlus - yPlus‖ ^ 2 ≤
        (1 + ε) * ‖x - y‖ ^ 2 - ((1 - α) / α) * ‖(xPlus - x) - (yPlus - y)‖ ^ 2) := rfl
@[simp, grind =]
theorem isPointwiseAlmostAlphaFNEWith_iff {D : Set E} {y : E} {α ε : ℝ} {T : E → Set E} :
    IsPointwiseAlmostAlphaFNEWith D y α ε T ↔ ∀ x ∈ D, ∀ xPlus ∈ T x, ∀ yPlus ∈ T y,
      ‖xPlus - yPlus‖ ^ 2 ≤
        (1 + ε) * ‖x - y‖ ^ 2 - ((1 - α) / α) * ‖(xPlus - x) - (yPlus - y)‖ ^ 2 := Iff.rfl
theorem IsPointwiseAlmostAlphaFNEWith.mono_set {D₁ D₂ : Set E} {y : E} {α ε : ℝ}
    {T : E → Set E} (h : IsPointwiseAlmostAlphaFNEWith D₂ y α ε T) (hD : D₁ ⊆ D₂) :
    IsPointwiseAlmostAlphaFNEWith D₁ y α ε T := fun x hx ↦ h x (hD hx)
theorem IsPointwiseAlmostAlphaFNEWith.mono_eps {D : Set E} {y : E} {α ε₁ ε₂ : ℝ}
    {T : E → Set E} (h : IsPointwiseAlmostAlphaFNEWith D y α ε₁ T) (hε : ε₁ ≤ ε₂) :
    IsPointwiseAlmostAlphaFNEWith D y α ε₂ T :=
  fun x hx xPlus hxP yPlus hyP ↦
    (h x hx xPlus hxP yPlus hyP).trans (by nlinarith [sq_nonneg ‖x - y‖])
theorem IsPointwiseAlmostAlphaFNEWith.mono_alpha {D : Set E} {y : E} {α₁ α₂ ε : ℝ}
    {T : E → Set E} (h : IsPointwiseAlmostAlphaFNEWith D y α₁ ε T) (hα₁ : 0 < α₁)
    (hα : α₁ ≤ α₂) : IsPointwiseAlmostAlphaFNEWith D y α₂ ε T := by
  have hα₂ : 0 < α₂ := hα₁.trans_le hα
  have hdiv : (1 - α₂) / α₂ ≤ (1 - α₁) / α₁ := (div_le_div_iff₀ hα₂ hα₁).mpr (by linarith)
  exact fun x hx xPlus hxP yPlus hyP ↦
    (h x hx xPlus hxP yPlus hyP).trans (by nlinarith [sq_nonneg ‖(xPlus - x) - (yPlus - y)‖])
theorem IsPointwiseAlmostAlphaFNEWith.isPointwiseAlmostNonexpansiveWith {D : Set E} {y : E}
    {α ε : ℝ} {T : E → Set E} (h : IsPointwiseAlmostAlphaFNEWith D y α ε T)
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hε : -1 ≤ ε) : IsPointwiseAlmostNonexpansiveWith D y ε T := by
  intro x hx xPlus hxP yPlus hyP
  have hcoeff : 0 ≤ (1 - α) / α := div_nonneg (sub_nonneg.mpr hα₁) hα₀.le
  have hsq : ‖xPlus - yPlus‖ ^ 2 ≤ (√(1 + ε) * ‖x - y‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    exact (h x hx xPlus hxP yPlus hyP).trans (sub_le_self _ (mul_nonneg hcoeff (sq_nonneg _)))
  exact nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    (by simpa only [sq] using hsq)

/-- `T` is pointwise almost `α`-firmly nonexpansive on `D` at `y` for some `α ∈ (0, 1)` and
`ε ∈ [0, 1)`. -/
def IsPointwiseAlmostAlphaFNE (D : Set E) (y : E) (T : E → Set E) : Prop :=
  ∃ α ∈ Ioo (0 : ℝ) 1, ∃ ε ∈ Ico (0 : ℝ) 1, IsPointwiseAlmostAlphaFNEWith D y α ε T
theorem isPointwiseAlmostAlphaFNE_def (D : Set E) (y : E) (T : E → Set E) :
    IsPointwiseAlmostAlphaFNE D y T =
      (∃ α ∈ Ioo (0 : ℝ) 1, ∃ ε ∈ Ico (0 : ℝ) 1, IsPointwiseAlmostAlphaFNEWith D y α ε T) := rfl
@[simp, grind =] theorem isPointwiseAlmostAlphaFNE_iff {D : Set E} {y : E} {T : E → Set E} :
    IsPointwiseAlmostAlphaFNE D y T ↔
      ∃ α ∈ Ioo (0 : ℝ) 1, ∃ ε ∈ Ico (0 : ℝ) 1, IsPointwiseAlmostAlphaFNEWith D y α ε T := Iff.rfl

/-- `T` is pointwise almost firmly nonexpansive on `D` at `y` with violation `ε` (`α = 1 / 2`). -/
def IsPointwiseAlmostFirmlyNonexpansiveWith (D : Set E) (y : E) (ε : ℝ) (T : E → Set E) : Prop :=
  IsPointwiseAlmostAlphaFNEWith D y (1 / 2) ε T
theorem isPointwiseAlmostFirmlyNonexpansiveWith_def (D : Set E) (y : E) (ε : ℝ) (T : E → Set E) :
    IsPointwiseAlmostFirmlyNonexpansiveWith D y ε T =
      IsPointwiseAlmostAlphaFNEWith D y (1 / 2) ε T := rfl
@[simp, grind =]
theorem isPointwiseAlmostFirmlyNonexpansiveWith_iff {D : Set E} {y : E} {ε : ℝ} {T : E → Set E} :
    IsPointwiseAlmostFirmlyNonexpansiveWith D y ε T ↔
      IsPointwiseAlmostAlphaFNEWith D y (1 / 2) ε T := Iff.rfl
theorem isPointwiseAlmostFirmlyNonexpansiveWith_iff_sq {D : Set E} {y : E} {ε : ℝ}
    {T : E → Set E} : IsPointwiseAlmostFirmlyNonexpansiveWith D y ε T ↔
      ∀ x ∈ D, ∀ xPlus ∈ T x, ∀ yPlus ∈ T y,
        ‖xPlus - yPlus‖ ^ 2 + ‖(xPlus - x) - (yPlus - y)‖ ^ 2 ≤ (1 + ε) * ‖x - y‖ ^ 2 := by
  rw [isPointwiseAlmostFirmlyNonexpansiveWith_iff, isPointwiseAlmostAlphaFNEWith_iff]
  have h12 : ((1 : ℝ) - 1 / 2) / (1 / 2) = 1 := by norm_num
  simp_rw [h12, one_mul, le_sub_iff_add_le]

/-- `T` is firmly nonexpansive on `D` (`α = 1 / 2` and `ε = 0` at every `y ∈ D`). -/
def IsSetFirmlyNonexpansiveOn (D : Set E) (T : E → Set E) : Prop :=
  ∀ y ∈ D, IsPointwiseAlmostAlphaFNEWith D y (1 / 2) 0 T
theorem isSetFirmlyNonexpansiveOn_def (D : Set E) (T : E → Set E) :
    IsSetFirmlyNonexpansiveOn D T =
      (∀ y ∈ D, IsPointwiseAlmostAlphaFNEWith D y (1 / 2) 0 T) := rfl
@[simp, grind =] theorem isSetFirmlyNonexpansiveOn_iff {D : Set E} {T : E → Set E} :
    IsSetFirmlyNonexpansiveOn D T ↔
      ∀ y ∈ D, IsPointwiseAlmostAlphaFNEWith D y (1 / 2) 0 T := Iff.rfl

/-- Pointwise operator approximation on `U` with error bound `ε`. -/
def IsPointwiseApproximatedBy (U : Set E) (ε : ℝ) (T Φ : E → Set E) : Prop :=
  ∀ x ∈ U, ∀ y ∈ T x, ∀ z ∈ Φ x, ‖y - z‖ ≤ ε
theorem isPointwiseApproximatedBy_def (U : Set E) (ε : ℝ) (T Φ : E → Set E) :
    IsPointwiseApproximatedBy U ε T Φ = (∀ x ∈ U, ∀ y ∈ T x, ∀ z ∈ Φ x, ‖y - z‖ ≤ ε) := rfl
@[simp, grind =] theorem isPointwiseApproximatedBy_iff {U : Set E} {ε : ℝ} {T Φ : E → Set E} :
    IsPointwiseApproximatedBy U ε T Φ ↔ ∀ x ∈ U, ∀ y ∈ T x, ∀ z ∈ Φ x, ‖y - z‖ ≤ ε := Iff.rfl
theorem IsPointwiseApproximatedBy.mono_set {U₁ U₂ : Set E} {ε : ℝ} {T Φ : E → Set E}
    (h : IsPointwiseApproximatedBy U₂ ε T Φ) (hU : U₁ ⊆ U₂) :
    IsPointwiseApproximatedBy U₁ ε T Φ := fun x hx ↦ h x (hU hx)
theorem IsPointwiseApproximatedBy.mono_err {U : Set E} {ε₁ ε₂ : ℝ} {T Φ : E → Set E}
    (h : IsPointwiseApproximatedBy U ε₁ T Φ) (hε : ε₁ ≤ ε₂) :
    IsPointwiseApproximatedBy U ε₂ T Φ := fun x hx y hy z hz ↦ (h x hx y hy z hz).trans hε
theorem IsPointwiseApproximatedBy.symm {U : Set E} {ε : ℝ} {T Φ : E → Set E}
    (h : IsPointwiseApproximatedBy U ε T Φ) : IsPointwiseApproximatedBy U ε Φ T :=
  fun x hx z hz y hy ↦ norm_sub_rev y z ▸ h x hx y hy z hz

end OperatorRegularitiesSeminormed

section OperatorRegularitiesNormed

variable {E : Type*} [NormedAddCommGroup E]

theorem IsPointwiseAlmostNonexpansiveWith.subsingleton {D : Set E} {y : E} {ε : ℝ} {T : E → Set E}
    (h : IsPointwiseAlmostNonexpansiveWith D y ε T) (hy : y ∈ D) : (T y).Subsingleton := by
  intro y₁ hy₁ y₂ hy₂
  have h0 : ‖y₁ - y₂‖ ≤ 0 := by simpa using h y hy y₁ hy₁ y₂ hy₂
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _)))

/-- If `T` is pointwise almost nonexpansive on `D` at `y ∈ D` and `(T y).Nonempty`, then `T` is
single-valued at `y`. -/
theorem IsPointwiseAlmostNonexpansiveWith.isSingleValuedAt {D : Set E} {y : E} {ε : ℝ}
    {T : E → Set E} (h : IsPointwiseAlmostNonexpansiveWith D y ε T) (hy : y ∈ D)
    (hne : (T y).Nonempty) : IsSingleValuedAt T y :=
  isSingleValuedAt_iff_nonempty_and_subsingleton.mpr ⟨hne, h.subsingleton hy⟩

theorem IsPointwiseAlmostNonexpansive.isSingleValuedAt {D : Set E} {y : E} {T : E → Set E}
    (h : IsPointwiseAlmostNonexpansive D y T) (hy : y ∈ D) (hne : (T y).Nonempty) :
    IsSingleValuedAt T y := let ⟨_, _, hε⟩ := h; hε.isSingleValuedAt hy hne

theorem IsPointwiseAlmostAlphaFNEWith.isSingleValuedAt {D : Set E} {y : E} {α ε : ℝ}
    {T : E → Set E} (h : IsPointwiseAlmostAlphaFNEWith D y α ε T) (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hy : y ∈ D) (hne : (T y).Nonempty) : IsSingleValuedAt T y := by
  refine isSingleValuedAt_iff_nonempty_and_subsingleton.mpr ⟨hne, fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
  have hcoeff : 0 ≤ (1 - α) / α := div_nonneg (sub_nonneg.mpr hα₁) hα₀.le
  have h0 := h y hy y₁ hy₁ y₂ hy₂
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, zero_sub] at h0
  have hle : ‖y₁ - y₂‖ ^ 2 ≤ 0 := h0.trans (neg_nonpos.mpr (mul_nonneg hcoeff (sq_nonneg _)))
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))))

theorem IsPointwiseAlmostAlphaFNE.isSingleValuedAt {D : Set E} {y : E} {T : E → Set E}
    (h : IsPointwiseAlmostAlphaFNE D y T) (hy : y ∈ D) (hne : (T y).Nonempty) :
    IsSingleValuedAt T y := let ⟨_, hα, _, _, hT⟩ := h; hT.isSingleValuedAt hα.1 hα.2.le hy hne

end OperatorRegularitiesNormed

section ApproxFixAndBall

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Set of `ε`-almost fixed points $\mathrm{Fix}_\varepsilon\, T = \{y \mid y \in T(y) +
\varepsilon \mathbb{B}\}$. -/
def approxFixSet (ε : ℝ) (T : E → Set E) : Set E :=
  {y : E | ∃ z ∈ T y, ∃ v ∈ closedBall (0 : E) 1, y = z + ε • v}
theorem approxFixSet_def (ε : ℝ) (T : E → Set E) :
    approxFixSet ε T = {y : E | ∃ z ∈ T y, ∃ v ∈ closedBall (0 : E) 1, y = z + ε • v} := rfl
@[simp, grind =] theorem mem_approxFixSet_iff {ε : ℝ} {T : E → Set E} {y : E} :
    y ∈ approxFixSet ε T ↔ ∃ z ∈ T y, ∃ v ∈ closedBall (0 : E) 1, y = z + ε • v := Iff.rfl
@[simp] theorem approxFixSet_zero_eq_fixSet (T : E → Set E) : approxFixSet 0 T = fixSet T := by
  ext y; simp only [mem_approxFixSet_iff, zero_smul, add_zero, mem_fixSet_iff]
  exact ⟨fun ⟨z, hz, _, _, hyz⟩ ↦ hyz ▸ hz,
    fun hy ↦ ⟨y, hy, 0, mem_closedBall_self zero_le_one, rfl⟩⟩
theorem fixSet_subset_approxFixSet (ε : ℝ) (T : E → Set E) : fixSet T ⊆ approxFixSet ε T :=
  fun y hy ↦ ⟨y, hy, 0, mem_closedBall_self zero_le_one, by simp⟩

/-- Monotonicity of `approxFixSet` for `0 ≤ ε₂ ≤ ε₁`. -/
theorem approxFixSet_mono {ε₁ ε₂ : ℝ} (hε₂ : 0 ≤ ε₂) (hε : ε₂ ≤ ε₁) (T : E → Set E) :
    approxFixSet ε₂ T ⊆ approxFixSet ε₁ T := by
  rintro y ⟨z, hz, v, hv, rfl⟩
  rcases eq_or_lt_of_le (hε₂.trans hε) with h0 | hε₁
  · have hε₂0 : ε₂ = 0 := le_antisymm (h0 ▸ hε) hε₂
    exact ⟨z, hz, 0, mem_closedBall_self zero_le_one, by simp [hε₂0, ← h0]⟩
  · refine ⟨z, hz, (ε₂ / ε₁) • v, ?_, by rw [smul_smul, mul_div_cancel₀ _ hε₁.ne']⟩
    rw [mem_closedBall_zero_iff] at hv ⊢
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hε₂ hε₁.le)]
    exact (mul_le_mul ((div_le_one hε₁).mpr hε) hv (norm_nonneg v) zero_le_one).trans (by norm_num)

end ApproxFixAndBall

section ApproxFixNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma norm_sub_le_iff_exists_closedBall {ε : ℝ} (hε : 0 ≤ ε) {y z : E} :
    ‖y - z‖ ≤ ε ↔ ∃ v ∈ closedBall (0 : E) 1, y = z + ε • v := by
  constructor
  · intro hle; rcases eq_or_lt_of_le hε with rfl | hpos
    · have hyz : y = z := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))
      exact ⟨0, mem_closedBall_self zero_le_one, by simp [hyz]⟩
    · refine ⟨ε⁻¹ • (y - z), ?_, by rw [smul_inv_smul₀ hpos.ne', add_sub_cancel]⟩
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
      exact (inv_mul_le_iff₀ hpos).mpr (by simpa only [mul_one] using hle)
  · rintro ⟨v, hv, rfl⟩
    rw [mem_closedBall_zero_iff] at hv
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε]
    exact mul_le_of_le_one_right hε hv

/-- Closed unit ball characterization of `IsPointwiseApproximatedBy` for `0 ≤ ε`. -/
theorem isPointwiseApproximatedBy_iff_exists_mem_closedBall {U : Set E} {ε : ℝ}
    {T Φ : E → Set E} (hε : 0 ≤ ε) : IsPointwiseApproximatedBy U ε T Φ ↔
      ∀ x ∈ U, ∀ y ∈ T x, ∀ z ∈ Φ x, ∃ v ∈ closedBall (0 : E) 1, y = z + ε • v := by
  simp_rw [isPointwiseApproximatedBy_iff, norm_sub_le_iff_exists_closedBall hε]

/-- Norm characterization of `approxFixSet ε T` for `0 ≤ ε`. -/
theorem mem_approxFixSet_iff_exists_norm_sub_le {ε : ℝ} {T : E → Set E} {y : E} (hε : 0 ≤ ε) :
    y ∈ approxFixSet ε T ↔ ∃ z ∈ T y, ‖y - z‖ ≤ ε := by
  simp_rw [mem_approxFixSet_iff, norm_sub_le_iff_exists_closedBall hε]

end ApproxFixNormed

/-! ### Relaxed Douglas--Rachford, cyclic operators, and algebraic representations -/

section RelaxedDR

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two-set coupled relaxed Douglas--Rachford operator $T_{A,B}(\lambda)$. -/
def relaxedDROp (A B : Set E) (lam : ℝ) (x : E) : Set E :=
  {w : E | ∃ p ∈ NormedSpace.metricProjSet B x,
    ∃ q ∈ NormedSpace.metricProjSet A ((2 : ℝ) • p - x),
    w = (lam / 2) • (((2 : ℝ) • q - ((2 : ℝ) • p - x)) + x) + (1 - lam) • p}
theorem relaxedDROp_def (A B : Set E) (lam : ℝ) (x : E) :
    relaxedDROp A B lam x = {w : E | ∃ p ∈ NormedSpace.metricProjSet B x,
      ∃ q ∈ NormedSpace.metricProjSet A ((2 : ℝ) • p - x),
      w = (lam / 2) • (((2 : ℝ) • q - ((2 : ℝ) • p - x)) + x) + (1 - lam) • p} := rfl
@[simp, grind =] theorem mem_relaxedDROp_iff {A B : Set E} {lam : ℝ} {x w : E} :
    w ∈ relaxedDROp A B lam x ↔ ∃ p ∈ NormedSpace.metricProjSet B x,
      ∃ q ∈ NormedSpace.metricProjSet A ((2 : ℝ) • p - x),
      w = (lam / 2) • (((2 : ℝ) • q - ((2 : ℝ) • p - x)) + x) + (1 - lam) • p := Iff.rfl

/-- Vector algebraic identity simplifying the relaxed Douglas--Rachford combination. -/
theorem relaxedDR_linear_comb_eq (lam : ℝ) (x p q : E) :
    (lam / 2) • (((2 : ℝ) • q - ((2 : ℝ) • p - x)) + x) + (1 - lam) • p =
      lam • q + (1 - 2 * lam) • p + lam • x := by
  have hinner : ((2 : ℝ) • q - ((2 : ℝ) • p - x)) + x = (2 : ℝ) • (q - p + x) := by
    simp only [two_smul]; abel
  rw [hinner, smul_smul, show (lam / 2) * 2 = lam by ring]
  simp only [sub_smul, one_smul, mul_comm (2 : ℝ) lam, mul_smul, two_smul, smul_add, smul_sub]; abel

/-- Vector algebraic identity rewriting `lam • q + (1 - 2 * lam) • p + lam • x` via `2 • p - x`. -/
theorem relaxedDR_linear_comb_eq_sub_refl (lam : ℝ) (x p q : E) :
    lam • q + (1 - 2 * lam) • p + lam • x = lam • q - lam • ((2 : ℝ) • p - x) + p := by
  simp only [sub_smul, one_smul, mul_comm (2 : ℝ) lam, mul_smul, two_smul, smul_add, smul_sub]; abel

/-- Linear-combination set representation of `relaxedDROp A B lam x`. -/
theorem relaxedDROp_eq_linear_comb (A B : Set E) (lam : ℝ) (x : E) :
    relaxedDROp A B lam x = {w : E | ∃ p ∈ NormedSpace.metricProjSet B x,
      ∃ q ∈ NormedSpace.metricProjSet A ((2 : ℝ) • p - x),
      w = lam • q + (1 - 2 * lam) • p + lam • x} := by
  ext w; simp only [mem_relaxedDROp_iff, Set.mem_ofPred_eq, relaxedDR_linear_comb_eq]

private lemma two_smul_relaxedDR_sub_eq (lam : ℝ) (x p q : E) :
    (2 : ℝ) • (lam • q + (1 - 2 * lam) • p + lam • x) - x =
      lam • ((2 : ℝ) • q - ((2 : ℝ) • p - x)) + (1 - lam) • ((2 : ℝ) • p - x) := by
  simp only [sub_smul, one_smul, mul_comm (2 : ℝ) lam, mul_smul, two_smul, smul_add, smul_sub]; abel

/-- Reflected relaxed Douglas--Rachford fiber identity `(2 T_{A,B} - Id)(x) = (λ R_A + (1 - λ) Id)
R_B x`. -/
theorem reflected_relaxedDROp_eq (A B : Set E) (lam : ℝ) (x : E) :
    {z : E | ∃ w ∈ relaxedDROp A B lam x, z = (2 : ℝ) • w - x} =
      {z : E | ∃ u ∈ metricReflSet B x, ∃ u' ∈ metricReflSet A u,
        z = lam • u' + (1 - lam) • u} := by
  ext z; simp only [Set.mem_ofPred_eq, relaxedDROp_eq_linear_comb, mem_metricReflSet_iff]
  constructor
  · rintro ⟨_, ⟨p, hp, q, hq, rfl⟩, rfl⟩
    exact ⟨(2 : ℝ) • p - x, ⟨p, hp, rfl⟩, (2 : ℝ) • q - ((2 : ℝ) • p - x), ⟨q, hq, rfl⟩,
      two_smul_relaxedDR_sub_eq lam x p q⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨lam • q + (1 - 2 * lam) • p + lam • x, ⟨p, hp, q, hq, rfl⟩,
      (two_smul_relaxedDR_sub_eq lam x p q).symm⟩

theorem image_two_smul_sub_relaxedDROp_eq (A B : Set E) (lam : ℝ) (x : E) :
    (fun w ↦ (2 : ℝ) • w - x) '' relaxedDROp A B lam x =
      {z : E | ∃ u ∈ metricReflSet B x, ∃ u' ∈ metricReflSet A u,
        z = lam • u' + (1 - lam) • u} := by
  rw [← reflected_relaxedDROp_eq]; ext z; simp [eq_comm]

/-- Single-valued representation `y = lam • q + (1 - 2 * lam) • p + lam • x` when
`relaxedDROp A B lam x = {y}`. -/
theorem relaxedDROp_eq_linear_comb_of_eq_singleton {A B : Set E} {lam : ℝ} {x y p q : E}
    (hT : relaxedDROp A B lam x = {y}) (hp : p ∈ NormedSpace.metricProjSet B x)
    (hq : q ∈ NormedSpace.metricProjSet A ((2 : ℝ) • p - x)) :
    y = lam • q + (1 - 2 * lam) • p + lam • x := by
  have hw : lam • q + (1 - 2 * lam) • p + lam • x ∈ relaxedDROp A B lam x := by
    rw [relaxedDROp_eq_linear_comb]; exact ⟨p, hp, q, hq, rfl⟩
  rw [hT, mem_singleton_iff] at hw; exact hw.symm

/-- Subtracted-reflector representation `y = lam • q - lam • ((2 : ℝ) • p - x) + p` when
`relaxedDROp A B lam x = {y}`. -/
theorem relaxedDROp_eq_sub_refl_add_proj_of_eq_singleton {A B : Set E} {lam : ℝ} {x y p q : E}
    (hT : relaxedDROp A B lam x = {y}) (hp : p ∈ NormedSpace.metricProjSet B x)
    (hq : q ∈ NormedSpace.metricProjSet A ((2 : ℝ) • p - x)) :
    y = lam • q - lam • ((2 : ℝ) • p - x) + p := by
  rw [relaxedDROp_eq_linear_comb_of_eq_singleton hT hp hq, relaxedDR_linear_comb_eq_sub_refl]

theorem IsSingleValuedAt.relaxedDROp_val_eq {A B : Set E} {lam : ℝ} {x p q : E}
    (hT : IsSingleValuedAt (relaxedDROp A B lam) x) (hp : p ∈ NormedSpace.metricProjSet B x)
    (hq : q ∈ NormedSpace.metricProjSet A ((2 : ℝ) • p - x)) :
    hT.val = lam • q + (1 - 2 * lam) • p + lam • x :=
  relaxedDROp_eq_linear_comb_of_eq_singleton hT.eq_singleton hp hq

theorem IsSingleValuedAt.relaxedDROp_val_eq_sub_refl {A B : Set E} {lam : ℝ} {x p q : E}
    (hT : IsSingleValuedAt (relaxedDROp A B lam) x) (hp : p ∈ NormedSpace.metricProjSet B x)
    (hq : q ∈ NormedSpace.metricProjSet A ((2 : ℝ) • p - x)) :
    hT.val = lam • q - lam • ((2 : ℝ) • p - x) + p :=
  relaxedDROp_eq_sub_refl_add_proj_of_eq_singleton hT.eq_singleton hp hq

theorem relaxedDROp_nonempty_of_isClosed [ProperSpace E] {A B : Set E} (hA : IsClosed A)
    (hneA : A.Nonempty) (hB : IsClosed B) (hneB : B.Nonempty) (lam : ℝ) (x : E) :
    (relaxedDROp A B lam x).Nonempty := by
  obtain ⟨p, hp⟩ := metricProjSet_nonempty_of_isClosed hB hneB x
  obtain ⟨q, hq⟩ := metricProjSet_nonempty_of_isClosed hA hneA ((2 : ℝ) • p - x)
  exact ⟨_, mem_relaxedDROp_iff.mpr ⟨p, hp, q, hq, rfl⟩⟩

/-- At `lam = 0`, `relaxedDROp A B 0 x = NormedSpace.metricProjSet B x` for closed nonempty `A`. -/
theorem relaxedDROp_zero [ProperSpace E] {A B : Set E} (hA : IsClosed A) (hneA : A.Nonempty)
    (x : E) : relaxedDROp A B 0 x = NormedSpace.metricProjSet B x := by
  ext w; rw [relaxedDROp_eq_linear_comb, Set.mem_ofPred_eq]
  refine ⟨fun ⟨p, hp, _, _, hw⟩ ↦ by simpa [hw] using hp, fun hw ↦ ?_⟩
  obtain ⟨q, hq⟩ := metricProjSet_nonempty_of_isClosed hA hneA ((2 : ℝ) • w - x)
  exact ⟨w, hw, q, hq, by simp⟩

end RelaxedDR

section RelaxedDRNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At any common point `x ∈ A` and `x ∈ B`, `relaxedDROp A B lam x = {x}`. -/
theorem relaxedDROp_eq_singleton_of_mem {A B : Set E} {x : E} (hxA : x ∈ A) (hxB : x ∈ B)
    (lam : ℝ) : relaxedDROp A B lam x = {x} := by
  have hrefl : (2 : ℝ) • x - x = x := by rw [two_smul, add_sub_cancel_right]
  rw [relaxedDROp_eq_linear_comb]; ext w
  simp only [Set.mem_ofPred_eq, metricProjSet_eq_singleton_of_mem hxB, mem_singleton_iff,
    exists_eq_left, hrefl, metricProjSet_eq_singleton_of_mem hxA]
  rw [← add_smul, ← add_smul, show lam + (1 - 2 * lam) + lam = (1 : ℝ) by ring, one_smul]

end RelaxedDRNormed

section CyclicOperators

/-- Cyclic successor `(j + 1) mod m` on `Fin m` for `0 < m`, identifying index `m` with `0`. -/
def cyclicNext {m : ℕ} (hm : 0 < m) (j : Fin m) : Fin m := ⟨(j.val + 1) % m, Nat.mod_lt _ hm⟩
theorem cyclicNext_def {m : ℕ} (hm : 0 < m) :
    cyclicNext hm = fun j ↦ ⟨(j.val + 1) % m, Nat.mod_lt _ hm⟩ := rfl
theorem cyclicNext_apply {m : ℕ} (hm : 0 < m) (j : Fin m) :
    cyclicNext hm j = ⟨(j.val + 1) % m, Nat.mod_lt _ hm⟩ := rfl
@[simp, grind =] theorem val_cyclicNext {m : ℕ} (hm : 0 < m) (j : Fin m) :
    (cyclicNext hm j).val = (j.val + 1) % m := rfl
theorem cyclicNext_of_lt {m : ℕ} (hm : 0 < m) {j : Fin m} (hj : j.val + 1 < m) :
    cyclicNext hm j = ⟨j.val + 1, hj⟩ := by ext; exact Nat.mod_eq_of_lt hj
theorem cyclicNext_of_add_one_eq {m : ℕ} (hm : 0 < m) {j : Fin m} (hj : j.val + 1 = m) :
    cyclicNext hm j = ⟨0, hm⟩ := by ext; simp [hj]

/-- Cyclic shift identity `G_0 ∘ (G_1 ∘ ⋯ ∘ G_{m-1} ∘ G_0) = (G_0 ∘ G_1 ∘ ⋯ ∘ G_{m-1}) ∘ G_0`. -/
theorem setComp_first_chainComp_cyclicNext {X : Type*} {m : ℕ} (hm : 0 < m)
    (G : Fin m → X → Set X) :
    setComp (G ⟨0, hm⟩) (chainComp m (fun j ↦ G (cyclicNext hm j))) =
      setComp (chainComp m G) (G ⟨0, hm⟩) := by
  let F : Fin (m + 1) → X → Set X := Fin.snoc G (G ⟨0, hm⟩)
  have hleft : setComp (G ⟨0, hm⟩) (chainComp m (fun j ↦ G (cyclicNext hm j))) =
      chainComp (m + 1) F := by
    ext x y; rw [chainComp_succ]
    have h0 : F 0 = G ⟨0, hm⟩ := by
      have hz : (0 : Fin (m + 1)) = (⟨0, hm⟩ : Fin m).castSucc := rfl
      dsimp only [F]; rw [hz, Fin.snoc_castSucc]
    have htail : (fun i : Fin m ↦ F i.succ) = (fun j : Fin m ↦ G (cyclicNext hm j)) := by
      funext j; dsimp only [F]
      by_cases hj : j.val + 1 < m
      · have hs : j.succ = (⟨j.val + 1, hj⟩ : Fin m).castSucc := by ext; simp
        rw [hs, Fin.snoc_castSucc, cyclicNext_of_lt hm hj]
      · have heq : j.val + 1 = m := Nat.le_antisymm j.isLt (Nat.not_lt.mp hj)
        have hs : j.succ = Fin.last m := by ext; simp [heq]
        rw [hs, Fin.snoc_last, cyclicNext_of_add_one_eq hm heq]
    rw [h0, htail]
  have hright : setComp (chainComp m G) (G ⟨0, hm⟩) = chainComp (m + 1) F := by
    rw [chainComp_snoc_eq]; simp [F, Fin.snoc_last, Fin.snoc_castSucc]
  exact hleft.trans hright.symm

/-- Cyclic projection operator $T_{CP} = P_{A_1} \circ P_{A_2} \circ \dots \circ P_{A_m}$. -/
def cyclicProjOp {X : Type*} [PseudoMetricSpace X] (m : ℕ) (A : Fin m → Set X) : X → Set X :=
  chainComp m (fun j ↦ NormedSpace.metricProjSet (A j))
theorem cyclicProjOp_def {X : Type*} [PseudoMetricSpace X] (m : ℕ) (A : Fin m → Set X) :
    cyclicProjOp m A = chainComp m (fun j ↦ NormedSpace.metricProjSet (A j)) := rfl
theorem cyclicProjOp_apply {X : Type*} [PseudoMetricSpace X] (m : ℕ) (A : Fin m → Set X)
    (x : X) : cyclicProjOp m A x = chainComp m (fun j ↦ NormedSpace.metricProjSet (A j)) x := rfl

/-- Extended cyclic projection operator $T_{\overline{CP}} = T_{CP} \circ P_{A_1}$. -/
def extCyclicProjOp {X : Type*} [PseudoMetricSpace X] {m : ℕ} (hm : 0 < m) (A : Fin m → Set X) :
    X → Set X := setComp (cyclicProjOp m A) (NormedSpace.metricProjSet (A ⟨0, hm⟩))
theorem extCyclicProjOp_def {X : Type*} [PseudoMetricSpace X] {m : ℕ} (hm : 0 < m)
    (A : Fin m → Set X) :
    extCyclicProjOp hm A = setComp (cyclicProjOp m A) (NormedSpace.metricProjSet (A ⟨0, hm⟩)) := rfl
theorem extCyclicProjOp_apply {X : Type*} [PseudoMetricSpace X] {m : ℕ} (hm : 0 < m)
    (A : Fin m → Set X) (x : X) :
    extCyclicProjOp hm A x =
      setComp (cyclicProjOp m A) (NormedSpace.metricProjSet (A ⟨0, hm⟩)) x := rfl

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Cyclic relaxed Douglas--Rachford operator $T = T_{1,2} \circ \dots \circ T_{m,1}$. -/
def cyclicRelaxedDROp {m : ℕ} (hm : 0 < m) (A : Fin m → Set E) (lam : ℝ) : E → Set E :=
  chainComp m (fun j ↦ relaxedDROp (A j) (A (cyclicNext hm j)) lam)
theorem cyclicRelaxedDROp_def {m : ℕ} (hm : 0 < m) (A : Fin m → Set E) (lam : ℝ) :
    cyclicRelaxedDROp hm A lam =
      chainComp m (fun j ↦ relaxedDROp (A j) (A (cyclicNext hm j)) lam) := rfl
theorem cyclicRelaxedDROp_apply {m : ℕ} (hm : 0 < m) (A : Fin m → Set E) (lam : ℝ) (x : E) :
    cyclicRelaxedDROp hm A lam x =
      chainComp m (fun j ↦ relaxedDROp (A j) (A (cyclicNext hm j)) lam) x := rfl
theorem mem_cyclicRelaxedDROp_iff {m : ℕ} {hm : 0 < m} {A : Fin m → Set E} {lam : ℝ} {x y : E} :
    y ∈ cyclicRelaxedDROp hm A lam x ↔ ∃ z : Fin (m + 1) → E, z (Fin.last m) = x ∧ z 0 = y ∧
      ∀ j : Fin m, z j.castSucc ∈ relaxedDROp (A j) (A (cyclicNext hm j)) lam (z j.succ) :=
  mem_chainComp_iff

/-- Suffix operator $T_{i+1,i+2} \circ \dots \circ T_{m,1}$ starting at `i : Fin (m + 1)`. -/
def cyclicRelaxedDRSuffix {m : ℕ} (hm : 0 < m) (A : Fin m → Set E) (lam : ℝ)
    (i : Fin (m + 1)) : E → Set E :=
  chainSuffix (fun j ↦ relaxedDROp (A j) (A (cyclicNext hm j)) lam) i
theorem cyclicRelaxedDRSuffix_def {m : ℕ} (hm : 0 < m) (A : Fin m → Set E) (lam : ℝ)
    (i : Fin (m + 1)) :
    cyclicRelaxedDRSuffix hm A lam i =
      chainSuffix (fun j ↦ relaxedDROp (A j) (A (cyclicNext hm j)) lam) i := rfl
@[simp, grind =]
theorem cyclicRelaxedDRSuffix_zero {m : ℕ} (hm : 0 < m) (A : Fin m → Set E) (lam : ℝ) :
    cyclicRelaxedDRSuffix hm A lam 0 = cyclicRelaxedDROp hm A lam := chainSuffix_zero _
@[simp, grind =]
theorem cyclicRelaxedDRSuffix_last {m : ℕ} (hm : 0 < m) (A : Fin m → Set E) (lam : ℝ) :
    cyclicRelaxedDRSuffix hm A lam (Fin.last m) = fun x ↦ {x} := chainSuffix_last _
theorem cyclicRelaxedDRSuffix_castSucc {m : ℕ} (hm : 0 < m) (A : Fin m → Set E) (lam : ℝ)
    (j : Fin m) :
    cyclicRelaxedDRSuffix hm A lam j.castSucc =
      setComp (relaxedDROp (A j) (A (cyclicNext hm j)) lam)
        (cyclicRelaxedDRSuffix hm A lam j.succ) := chainSuffix_castSucc _ j

theorem IsSingleValuedOn.cyclicRelaxedDRSuffix {m : ℕ} {hm : 0 < m} {A : Fin m → Set E}
    {lam : ℝ} {S : Set E}
    (hSV : ∀ j : Fin m, IsSingleValuedOn (relaxedDROp (A j) (A (cyclicNext hm j)) lam)
      (SetValuedMap.image (Papers.arxiv_2502_12285.cyclicRelaxedDRSuffix hm A lam j.succ) S))
    (i : Fin (m + 1)) :
    IsSingleValuedOn (Papers.arxiv_2502_12285.cyclicRelaxedDRSuffix hm A lam i) S :=
  IsSingleValuedOn.chainSuffix hSV i

theorem IsSingleValuedOn.cyclicRelaxedDROp {m : ℕ} {hm : 0 < m} {A : Fin m → Set E}
    {lam : ℝ} {S : Set E}
    (hSV : ∀ j : Fin m, IsSingleValuedOn (relaxedDROp (A j) (A (cyclicNext hm j)) lam)
      (SetValuedMap.image (Papers.arxiv_2502_12285.cyclicRelaxedDRSuffix hm A lam j.succ) S)) :
    IsSingleValuedOn (Papers.arxiv_2502_12285.cyclicRelaxedDROp hm A lam) S :=
  IsSingleValuedOn.chainComp hSV

/-- At `lam = 0`, `cyclicRelaxedDROp hm A 0` equals $P_{A_2} \circ \dots \circ P_{A_m} \circ
P_{A_1}$ for closed nonempty sets in a proper space. -/
theorem cyclicRelaxedDROp_zero [ProperSpace E] {m : ℕ} (hm : 0 < m) {A : Fin m → Set E}
    (hA : ∀ j, IsClosed (A j)) (hne : ∀ j, (A j).Nonempty) :
    cyclicRelaxedDROp hm A 0 =
      chainComp m (fun j ↦ NormedSpace.metricProjSet (A (cyclicNext hm j))) := by
  rw [cyclicRelaxedDROp_def]; congr 1; ext j x w; rw [relaxedDROp_zero (hA j) (hne j) x]

/-- Composing `P_{A_1}` on the left of `cyclicRelaxedDROp hm A 0` yields `extCyclicProjOp hm A`. -/
theorem setComp_metricProjSet_cyclicRelaxedDROp_zero_eq_extCyclicProjOp [ProperSpace E] {m : ℕ}
    (hm : 0 < m) {A : Fin m → Set E} (hA : ∀ j, IsClosed (A j)) (hne : ∀ j, (A j).Nonempty) :
    setComp (NormedSpace.metricProjSet (A ⟨0, hm⟩)) (cyclicRelaxedDROp hm A 0) =
      extCyclicProjOp hm A := by
  rw [cyclicRelaxedDROp_zero hm hA hne, extCyclicProjOp_def, cyclicProjOp_def]
  exact setComp_first_chainComp_cyclicNext hm (fun j ↦ NormedSpace.metricProjSet (A j))

end Seminormed

end CyclicOperators

end Papers.arxiv_2502_12285
