module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Baskov, "Isomorphic Loday functors of
   non-homeomorphic spaces", arXiv:2512.17618 (v1), https://arxiv.org/abs/2512.17618. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_17618.CylinderMobius
public import Mathlib.Topology.Homotopy.Contractible

import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Order.ProjIcc

/-!
# Topological Boundary Invariance and Automorphisms of Cylinder and Möbius Strip

This module formalizes the topological boundary invariant `IsPuncturedLocallyContractible` and
the shift and reflection self-homeomorphisms (`cylinderShift`, `cylinderFlip`, `mobiusShift`,
`mobiusFlip`) of `cylinder` and `mobiusStrip` from `CylinderMobius.lean`.

## Main definitions

- `IsPuncturedLocallyContractible`, `boundaryPoints`: a point `x : Z` lies in the topological
  boundary if every open neighborhood `U` of `x` contains an open neighborhood `V` of `x` whose
  punctured complement `V \ {x}` is contractible.
- `clampUnit`: projection `ℝ → unitInterval`.
- `cylinderShift`, `cylinderFlip`, `mobiusShift`, `mobiusFlip`: self-homeomorphisms of `cylinder`
  and `mobiusStrip` moving vertical seams and boundary components.

## Main statements

- `IsPuncturedLocallyContractible.congr`, `image_boundaryPoints`: topological invariance of
  `IsPuncturedLocallyContractible` and `boundaryPoints` under homeomorphisms.

Verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2512_17618

open scoped unitInterval

/-! ### Topological boundary invariance -/

section BoundaryInvariance

/-- A point `x : Z` is punctured locally contractible if every open neighborhood `U` of `x`
contains an open neighborhood `V` of `x` whose punctured subtype `{z : Z // z ∈ V ∧ z ≠ x}` is
contractible. -/
def IsPuncturedLocallyContractible (Z : Type*) [TopologicalSpace Z] (x : Z) : Prop :=
  ∀ U : Set Z, IsOpen U → x ∈ U →
    ∃ V : Set Z, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ ContractibleSpace {z : Z // z ∈ V ∧ z ≠ x}

/-- Definitional characterization of `IsPuncturedLocallyContractible`. -/
theorem IsPuncturedLocallyContractible_def (Z : Type*) [TopologicalSpace Z] :
    IsPuncturedLocallyContractible Z = fun x : Z ↦
      ∀ U : Set Z, IsOpen U → x ∈ U →
        ∃ V : Set Z, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ ContractibleSpace {z : Z // z ∈ V ∧ z ≠ x} := by
  rfl

/-- Unfolded characterization of `IsPuncturedLocallyContractible Z x`. -/
theorem IsPuncturedLocallyContractible_iff (Z : Type*) [TopologicalSpace Z] (x : Z) :
    IsPuncturedLocallyContractible Z x ↔
      ∀ U : Set Z, IsOpen U → x ∈ U →
        ∃ V : Set Z, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ ContractibleSpace {z : Z // z ∈ V ∧ z ≠ x} := by
  rfl

private lemma isPuncturedLocallyContractible_map {Z₁ Z₂ : Type*} [TopologicalSpace Z₁]
    [TopologicalSpace Z₂] (e : Z₁ ≃ₜ Z₂) {x : Z₁}
    (hx : IsPuncturedLocallyContractible Z₁ x) :
    IsPuncturedLocallyContractible Z₂ (e x) := by
  intro U hU heU
  obtain ⟨V₁, hV₁, hxV₁, hVU, hC⟩ := hx (e ⁻¹' U) (hU.preimage e.continuous) heU
  refine ⟨e.symm ⁻¹' V₁, hV₁.preimage e.symm.continuous, by simpa using hxV₁, ?_, ?_⟩
  · intro y hy
    simpa only [Set.mem_preimage, e.apply_symm_apply] using hVU hy
  · let φ : {z : Z₁ // z ∈ V₁ ∧ z ≠ x} ≃ₜ {z : Z₂ // z ∈ e.symm ⁻¹' V₁ ∧ z ≠ e x} :=
      { toFun := fun z ↦ ⟨e z.1, by simpa using z.2.1, e.injective.ne z.2.2⟩
        invFun := fun z ↦
          ⟨e.symm z.1, z.2.1, fun h ↦ z.2.2 ((e.apply_symm_apply z.1).symm.trans (congrArg e h))⟩
        left_inv := fun z ↦ Subtype.ext (e.symm_apply_apply z.1)
        right_inv := fun z ↦ Subtype.ext (e.apply_symm_apply z.1)
        continuous_toFun := by
          refine Continuous.subtype_mk (e.continuous.comp continuous_subtype_val) _
        continuous_invFun := by
          refine Continuous.subtype_mk (e.symm.continuous.comp continuous_subtype_val) _ }
    exact φ.symm.contractibleSpace

/-- `IsPuncturedLocallyContractible` is invariant under homeomorphisms. -/
theorem IsPuncturedLocallyContractible.congr {Z₁ Z₂ : Type*} [TopologicalSpace Z₁]
    [TopologicalSpace Z₂] (e : Z₁ ≃ₜ Z₂) (x : Z₁) :
    IsPuncturedLocallyContractible Z₂ (e x) ↔ IsPuncturedLocallyContractible Z₁ x := by
  refine ⟨fun h ↦ ?_, isPuncturedLocallyContractible_map e⟩
  simpa using isPuncturedLocallyContractible_map e.symm h

/-- The topological boundary of `Z`, defined as the set of punctured locally contractible
points. -/
def boundaryPoints (Z : Type*) [TopologicalSpace Z] : Set Z :=
  {z | IsPuncturedLocallyContractible Z z}

/-- Definitional characterization of `boundaryPoints`. -/
theorem boundaryPoints_def (Z : Type*) [TopologicalSpace Z] :
    boundaryPoints Z = {z | IsPuncturedLocallyContractible Z z} := by
  rfl

/-- Membership characterization for `boundaryPoints`. -/
@[simp]
theorem mem_boundaryPoints_iff {Z : Type*} [TopologicalSpace Z] (z : Z) :
    z ∈ boundaryPoints Z ↔ IsPuncturedLocallyContractible Z z := by
  rfl

/-- Homeomorphisms map `boundaryPoints Z₁` onto `boundaryPoints Z₂`. -/
theorem image_boundaryPoints {Z₁ Z₂ : Type*} [TopologicalSpace Z₁] [TopologicalSpace Z₂]
    (e : Z₁ ≃ₜ Z₂) : e '' boundaryPoints Z₁ = boundaryPoints Z₂ := by
  ext y
  simp only [Set.mem_image, mem_boundaryPoints_iff]
  refine ⟨?_, fun hy ↦ ⟨e.symm y, (IsPuncturedLocallyContractible.congr e (e.symm y)).mp ?_,
    e.apply_symm_apply y⟩⟩
  · rintro ⟨x, hx, rfl⟩
    exact (IsPuncturedLocallyContractible.congr e x).mpr hx
  · simpa using hy

end BoundaryInvariance

/-! ### Self-homeomorphisms of `cylinder` and `mobiusStrip` -/

section Automorphisms

/-- Clamping projection `ℝ → unitInterval`. -/
noncomputable def clampUnit (t : ℝ) : unitInterval :=
  Set.projIcc 0 1 zero_le_one t

/-- `clampUnit` is continuous. -/
@[continuity, fun_prop]
lemma continuous_clampUnit : Continuous clampUnit :=
  continuous_projIcc (h := zero_le_one)

/-- `clampUnit t` coerces to `t` whenever `0 ≤ t ≤ 1`. -/
lemma clampUnit_coe_of_mem {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (clampUnit t : ℝ) = t :=
  congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨ht0, ht1⟩)

private noncomputable def cylinderShiftFun (p : unitInterval × unitInterval) : cylinder :=
  if (p.1 : ℝ) ≤ 1 / 2 then
    cylinderMk (clampUnit ((p.1 : ℝ) + 1 / 2), p.2)
  else
    cylinderMk (clampUnit ((p.1 : ℝ) - 1 / 2), p.2)

private lemma cylinderShiftFun_le {p : unitInterval × unitInterval} (hp : (p.1 : ℝ) ≤ 1 / 2) :
    cylinderShiftFun p = cylinderMk (clampUnit ((p.1 : ℝ) + 1 / 2), p.2) :=
  ite_eq_left_iff.mpr fun h ↦ absurd hp h

private lemma cylinderShiftFun_ge {p : unitInterval × unitInterval} (hp : 1 / 2 ≤ (p.1 : ℝ)) :
    cylinderShiftFun p = cylinderMk (clampUnit ((p.1 : ℝ) - 1 / 2), p.2) := by
  rcases eq_or_lt_of_le hp with h | h
  · rw [cylinderShiftFun, ite_eq_left_iff.mpr fun hn ↦ absurd h.symm.le hn]
    have h1 : clampUnit ((p.1 : ℝ) + 1 / 2) = 1 := Subtype.ext <| by
      rw [clampUnit_coe_of_mem (by linarith [p.1.2.1]) (by linarith), Set.Icc.coe_one]
      linarith
    have h0 : clampUnit ((p.1 : ℝ) - 1 / 2) = 0 := Subtype.ext <| by
      rw [clampUnit_coe_of_mem (by linarith) (by linarith [p.1.2.2]), Set.Icc.coe_zero]
      linarith
    rw [h1, h0, cylinderMk_zero_eq_one]
  · exact ite_eq_right_iff.mpr fun hn ↦ absurd hn (not_le_of_gt h)

private lemma continuous_cylinderShiftFun : Continuous cylinderShiftFun := by
  rw [← continuousOn_univ]
  have hclosed₁ : IsClosed {p : unitInterval × unitInterval | (p.1 : ℝ) ≤ 1 / 2} :=
    isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const
  have hclosed₂ : IsClosed {p : unitInterval × unitInterval | 1 / 2 ≤ (p.1 : ℝ)} :=
    isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst)
  have huniv :
      {p : unitInterval × unitInterval | (p.1 : ℝ) ≤ 1 / 2} ∪
        {p : unitInterval × unitInterval | 1 / 2 ≤ (p.1 : ℝ)} = Set.univ := by
    ext p
    simp [le_total]
  rw [← huniv]
  refine ContinuousOn.union_of_isClosed ?_ ?_ hclosed₁ hclosed₂
  · refine ContinuousOn.congr (f := fun p ↦ cylinderMk (clampUnit ((p.1 : ℝ) + 1 / 2), p.2))
      ?_ (fun p hp ↦ cylinderShiftFun_le hp)
    fun_prop
  · refine ContinuousOn.congr (f := fun p ↦ cylinderMk (clampUnit ((p.1 : ℝ) - 1 / 2), p.2))
      ?_ (fun p hp ↦ cylinderShiftFun_ge hp)
    fun_prop

private lemma cylinderShiftFun_respects :
    ∀ p q, cylinderRel p q → cylinderShiftFun p = cylinderShiftFun q := by
  refine (forall_cylinderRel_iff cylinderShiftFun).mpr fun y ↦ ?_
  rw [cylinderShiftFun_le (by simp), cylinderShiftFun_ge (by simp; norm_num)]
  congr 2
  ext
  simp only [Set.Icc.coe_zero, Set.Icc.coe_one]
  rw [clampUnit_coe_of_mem (by norm_num) (by norm_num),
    clampUnit_coe_of_mem (by norm_num) (by norm_num)]
  norm_num

private noncomputable def cylinderShiftMap : cylinder → cylinder :=
  cylinderLift cylinderShiftFun cylinderShiftFun_respects

private lemma cylinderShiftMap_mk (p : unitInterval × unitInterval) :
    cylinderShiftMap (cylinderMk p) = cylinderShiftFun p := by
  rw [cylinderShiftMap, cylinderLift_mk]

private lemma cylinderShiftMap_involutive : Function.Involutive cylinderShiftMap := by
  intro c
  induction c using cylinder_ind with | h p =>
  rcases p with ⟨x, y⟩
  rw [cylinderShiftMap_mk]
  rcases le_total (x : ℝ) (1 / 2) with hx | hx
  · rw [cylinderShiftFun_le hx, cylinderShiftMap_mk]
    have hx1 : (clampUnit ((x : ℝ) + 1 / 2) : ℝ) = (x : ℝ) + 1 / 2 :=
      clampUnit_coe_of_mem (by linarith [x.2.1]) (by linarith)
    have hge : 1 / 2 ≤ (clampUnit ((x : ℝ) + 1 / 2) : ℝ) := by
      rw [hx1]
      linarith [x.2.1]
    rw [cylinderShiftFun_ge hge]
    have hx' : clampUnit ((clampUnit ((x : ℝ) + 1 / 2) : ℝ) - 1 / 2) = x := Subtype.ext <| by
      rw [hx1, clampUnit_coe_of_mem (by linarith [x.2.1]) (by linarith [x.2.2])]
      ring
    rw [hx']
  · rw [cylinderShiftFun_ge hx, cylinderShiftMap_mk]
    have hx1 : (clampUnit ((x : ℝ) - 1 / 2) : ℝ) = (x : ℝ) - 1 / 2 :=
      clampUnit_coe_of_mem (by linarith) (by linarith [x.2.2])
    have hle : (clampUnit ((x : ℝ) - 1 / 2) : ℝ) ≤ 1 / 2 := by
      rw [hx1]
      linarith [x.2.2]
    rw [cylinderShiftFun_le hle]
    have hx' : clampUnit ((clampUnit ((x : ℝ) - 1 / 2) : ℝ) + 1 / 2) = x := Subtype.ext <| by
      rw [hx1, clampUnit_coe_of_mem (by linarith [x.2.1]) (by linarith [x.2.2])]
      ring
    rw [hx']

/-- Half-turn shift homeomorphism on `cylinder` sending `(x, y) ↦ (x + 1/2 mod 1, y)`. -/
noncomputable def cylinderShift : cylinder ≃ₜ cylinder where
  toFun := cylinderShiftMap
  invFun := cylinderShiftMap
  left_inv := cylinderShiftMap_involutive
  right_inv := cylinderShiftMap_involutive
  continuous_toFun := continuous_cylinderLift cylinderShiftFun_respects continuous_cylinderShiftFun
  continuous_invFun := continuous_cylinderLift cylinderShiftFun_respects continuous_cylinderShiftFun

/-- Evaluating `cylinderShift` on `cylinderMk (0, y)` gives `cylinderMk (1/2, y)`. -/
theorem cylinderShift_zero (y : unitInterval) :
    cylinderShift (cylinderMk (0, y)) = cylinderMk (⟨1 / 2, by norm_num, by norm_num⟩, y) := by
  change cylinderShiftMap (cylinderMk (0, y)) = _
  rw [cylinderShiftMap_mk, cylinderShiftFun_le (by simp)]
  congr 2
  ext
  simp only [Set.Icc.coe_zero]
  rw [clampUnit_coe_of_mem (by norm_num) (by norm_num)]
  norm_num

private def cylinderFlipFun (p : unitInterval × unitInterval) : cylinder :=
  cylinderMk (p.1, unitInterval.symm p.2)

private lemma cylinderFlipFun_respects :
    ∀ p q, cylinderRel p q → cylinderFlipFun p = cylinderFlipFun q := by
  refine (forall_cylinderRel_iff cylinderFlipFun).mpr fun y ↦ ?_
  exact cylinderMk_zero_eq_one (unitInterval.symm y)

private def cylinderFlipMap : cylinder → cylinder :=
  cylinderLift cylinderFlipFun cylinderFlipFun_respects

private lemma cylinderFlipMap_involutive : Function.Involutive cylinderFlipMap := by
  intro c
  induction c using cylinder_ind with | h p =>
  simp [cylinderFlipMap, cylinderFlipFun]

/-- Vertical reflection homeomorphism `(x, y) ↦ (x, 1 - y)` on `cylinder`. -/
def cylinderFlip : cylinder ≃ₜ cylinder where
  toFun := cylinderFlipMap
  invFun := cylinderFlipMap
  left_inv := cylinderFlipMap_involutive
  right_inv := cylinderFlipMap_involutive
  continuous_toFun := by
    refine continuous_cylinderLift cylinderFlipFun_respects ?_
    unfold cylinderFlipFun
    fun_prop
  continuous_invFun := by
    refine continuous_cylinderLift cylinderFlipFun_respects ?_
    unfold cylinderFlipFun
    fun_prop

/-- Evaluating `cylinderFlip` on `cylinderMk (x, y)`. -/
@[simp, grind =]
theorem cylinderFlip_mk (x y : unitInterval) :
    cylinderFlip (cylinderMk (x, y)) = cylinderMk (x, unitInterval.symm y) := by
  change cylinderFlipMap (cylinderMk (x, y)) = _
  rw [cylinderFlipMap, cylinderLift_mk, cylinderFlipFun]

private def mobiusFlipFun (p : unitInterval × unitInterval) : mobiusStrip :=
  mobiusMk (p.1, unitInterval.symm p.2)

private lemma mobiusFlipFun_respects :
    ∀ p q, mobiusRel p q → mobiusFlipFun p = mobiusFlipFun q := by
  refine (forall_mobiusRel_iff mobiusFlipFun).mpr fun y ↦ ?_
  simp [mobiusFlipFun]

private def mobiusFlipMap : mobiusStrip → mobiusStrip :=
  mobiusLift mobiusFlipFun mobiusFlipFun_respects

private lemma mobiusFlipMap_involutive : Function.Involutive mobiusFlipMap := by
  intro m
  induction m using mobius_ind with | h p =>
  simp [mobiusFlipMap, mobiusFlipFun]

/-- Vertical reflection homeomorphism `(x, y) ↦ (x, 1 - y)` on `mobiusStrip`. -/
def mobiusFlip : mobiusStrip ≃ₜ mobiusStrip where
  toFun := mobiusFlipMap
  invFun := mobiusFlipMap
  left_inv := mobiusFlipMap_involutive
  right_inv := mobiusFlipMap_involutive
  continuous_toFun := by
    refine continuous_mobiusLift mobiusFlipFun_respects ?_
    unfold mobiusFlipFun
    fun_prop
  continuous_invFun := by
    refine continuous_mobiusLift mobiusFlipFun_respects ?_
    unfold mobiusFlipFun
    fun_prop

/-- Evaluating `mobiusFlip` on `mobiusMk (x, y)`. -/
@[simp, grind =]
theorem mobiusFlip_mk (x y : unitInterval) :
    mobiusFlip (mobiusMk (x, y)) = mobiusMk (x, unitInterval.symm y) := by
  change mobiusFlipMap (mobiusMk (x, y)) = _
  rw [mobiusFlipMap, mobiusLift_mk, mobiusFlipFun]

private noncomputable def mobiusShiftFun (p : unitInterval × unitInterval) : mobiusStrip :=
  if (p.1 : ℝ) ≤ 1 / 2 then
    mobiusMk (clampUnit ((p.1 : ℝ) + 1 / 2), p.2)
  else
    mobiusMk (clampUnit ((p.1 : ℝ) - 1 / 2), unitInterval.symm p.2)

private lemma mobiusShiftFun_le {p : unitInterval × unitInterval} (hp : (p.1 : ℝ) ≤ 1 / 2) :
    mobiusShiftFun p = mobiusMk (clampUnit ((p.1 : ℝ) + 1 / 2), p.2) :=
  ite_eq_left_iff.mpr fun h ↦ absurd hp h

private lemma mobiusShiftFun_ge {p : unitInterval × unitInterval} (hp : 1 / 2 ≤ (p.1 : ℝ)) :
    mobiusShiftFun p = mobiusMk (clampUnit ((p.1 : ℝ) - 1 / 2), unitInterval.symm p.2) := by
  rcases eq_or_lt_of_le hp with h | h
  · rw [mobiusShiftFun, ite_eq_left_iff.mpr fun hn ↦ absurd h.symm.le hn]
    have h1 : clampUnit ((p.1 : ℝ) + 1 / 2) = 1 := Subtype.ext <| by
      rw [clampUnit_coe_of_mem (by linarith [p.1.2.1]) (by linarith), Set.Icc.coe_one]
      linarith
    have h0 : clampUnit ((p.1 : ℝ) - 1 / 2) = 0 := Subtype.ext <| by
      rw [clampUnit_coe_of_mem (by linarith) (by linarith [p.1.2.2]), Set.Icc.coe_zero]
      linarith
    rw [h1, h0]
    exact (mobiusMk_eq_iff _ _).mpr
      ((mobiusRel_iff _ _).mpr (Or.inr (Or.inr ⟨rfl, rfl, by simp⟩)))
  · exact ite_eq_right_iff.mpr fun hn ↦ absurd hn (not_le_of_gt h)

private lemma continuous_mobiusShiftFun : Continuous mobiusShiftFun := by
  rw [← continuousOn_univ]
  have hclosed₁ : IsClosed {p : unitInterval × unitInterval | (p.1 : ℝ) ≤ 1 / 2} :=
    isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const
  have hclosed₂ : IsClosed {p : unitInterval × unitInterval | 1 / 2 ≤ (p.1 : ℝ)} :=
    isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst)
  have huniv :
      {p : unitInterval × unitInterval | (p.1 : ℝ) ≤ 1 / 2} ∪
        {p : unitInterval × unitInterval | 1 / 2 ≤ (p.1 : ℝ)} = Set.univ := by
    ext p
    simp [le_total]
  rw [← huniv]
  refine ContinuousOn.union_of_isClosed ?_ ?_ hclosed₁ hclosed₂
  · refine ContinuousOn.congr (f := fun p ↦ mobiusMk (clampUnit ((p.1 : ℝ) + 1 / 2), p.2))
      ?_ (fun p hp ↦ mobiusShiftFun_le hp)
    fun_prop
  · refine ContinuousOn.congr
      (f := fun p ↦ mobiusMk (clampUnit ((p.1 : ℝ) - 1 / 2), unitInterval.symm p.2))
      ?_ (fun p hp ↦ mobiusShiftFun_ge hp)
    fun_prop

private lemma mobiusShiftFun_respects :
    ∀ p q, mobiusRel p q → mobiusShiftFun p = mobiusShiftFun q := by
  refine (forall_mobiusRel_iff mobiusShiftFun).mpr fun y ↦ ?_
  rw [mobiusShiftFun_le (by simp), mobiusShiftFun_ge (by simp; norm_num),
    unitInterval.symm_symm]
  congr 2
  ext
  simp only [Set.Icc.coe_zero, Set.Icc.coe_one]
  rw [clampUnit_coe_of_mem (by norm_num) (by norm_num),
    clampUnit_coe_of_mem (by norm_num) (by norm_num)]
  norm_num

private noncomputable def mobiusShiftMap : mobiusStrip → mobiusStrip :=
  mobiusLift mobiusShiftFun mobiusShiftFun_respects

private lemma mobiusShiftMap_mk (p : unitInterval × unitInterval) :
    mobiusShiftMap (mobiusMk p) = mobiusShiftFun p := by
  rw [mobiusShiftMap, mobiusLift_mk]

private lemma mobiusShiftMap_left_inv :
    ∀ m, mobiusShiftMap (mobiusFlip (mobiusShiftMap m)) = m := by
  intro m
  induction m using mobius_ind with | h p =>
  rcases p with ⟨x, y⟩
  rw [mobiusShiftMap_mk]
  rcases le_total (x : ℝ) (1 / 2) with hx | hx
  · rw [mobiusShiftFun_le hx, mobiusFlip_mk, mobiusShiftMap_mk]
    have hx1 : (clampUnit ((x : ℝ) + 1 / 2) : ℝ) = (x : ℝ) + 1 / 2 :=
      clampUnit_coe_of_mem (by linarith [x.2.1]) (by linarith)
    have hge : 1 / 2 ≤ (clampUnit ((x : ℝ) + 1 / 2) : ℝ) := by
      rw [hx1]
      linarith [x.2.1]
    rw [mobiusShiftFun_ge hge, unitInterval.symm_symm]
    have hx' : clampUnit ((clampUnit ((x : ℝ) + 1 / 2) : ℝ) - 1 / 2) = x := Subtype.ext <| by
      rw [hx1, clampUnit_coe_of_mem (by linarith [x.2.1]) (by linarith [x.2.2])]
      ring
    rw [hx']
  · rw [mobiusShiftFun_ge hx, mobiusFlip_mk, unitInterval.symm_symm, mobiusShiftMap_mk]
    have hx1 : (clampUnit ((x : ℝ) - 1 / 2) : ℝ) = (x : ℝ) - 1 / 2 :=
      clampUnit_coe_of_mem (by linarith) (by linarith [x.2.2])
    have hle : (clampUnit ((x : ℝ) - 1 / 2) : ℝ) ≤ 1 / 2 := by
      rw [hx1]
      linarith [x.2.2]
    rw [mobiusShiftFun_le hle]
    have hx' : clampUnit ((clampUnit ((x : ℝ) - 1 / 2) : ℝ) + 1 / 2) = x := Subtype.ext <| by
      rw [hx1, clampUnit_coe_of_mem (by linarith [x.2.1]) (by linarith [x.2.2])]
      ring
    rw [hx']

private lemma mobiusShiftMap_comm_flip :
    ∀ m, mobiusShiftMap (mobiusFlip m) = mobiusFlip (mobiusShiftMap m) := by
  intro m
  induction m using mobius_ind with | h p =>
  rcases p with ⟨x, y⟩
  rw [mobiusFlip_mk, mobiusShiftMap_mk, mobiusShiftMap_mk]
  rcases le_total (x : ℝ) (1 / 2) with hx | hx
  · rw [mobiusShiftFun_le hx, mobiusShiftFun_le hx, mobiusFlip_mk]
  · rw [mobiusShiftFun_ge hx, mobiusShiftFun_ge hx, mobiusFlip_mk]

/-- Half-turn automorphism of `mobiusStrip`. -/
noncomputable def mobiusShift : mobiusStrip ≃ₜ mobiusStrip where
  toFun := mobiusShiftMap
  invFun := fun m ↦ mobiusShiftMap (mobiusFlip m)
  left_inv := mobiusShiftMap_left_inv
  right_inv := fun m ↦ by
    dsimp only
    rw [mobiusShiftMap_comm_flip, mobiusShiftMap_left_inv]
  continuous_toFun := continuous_mobiusLift mobiusShiftFun_respects continuous_mobiusShiftFun
  continuous_invFun :=
    (continuous_mobiusLift mobiusShiftFun_respects continuous_mobiusShiftFun).comp
      mobiusFlip.continuous

/-- Evaluating `mobiusShift` on `mobiusMk (0, y)` gives `mobiusMk (1/2, y)`. -/
theorem mobiusShift_zero (y : unitInterval) :
    mobiusShift (mobiusMk (0, y)) = mobiusMk (⟨1 / 2, by norm_num, by norm_num⟩, y) := by
  change mobiusShiftMap (mobiusMk (0, y)) = _
  rw [mobiusShiftMap_mk, mobiusShiftFun_le (by simp)]
  congr 2
  ext
  simp only [Set.Icc.coe_zero]
  rw [clampUnit_coe_of_mem (by norm_num) (by norm_num)]
  norm_num

/-- Evaluating `mobiusShift` on `mobiusMk (1, y)` gives `mobiusMk (1/2, 1 - y)`. -/
theorem mobiusShift_one (y : unitInterval) :
    mobiusShift (mobiusMk (1, y)) =
      mobiusMk (⟨1 / 2, by norm_num, by norm_num⟩, unitInterval.symm y) := by
  change mobiusShiftMap (mobiusMk (1, y)) = _
  rw [mobiusShiftMap_mk, mobiusShiftFun_ge (by simp; norm_num)]
  congr 2
  ext
  simp only [Set.Icc.coe_one]
  rw [clampUnit_coe_of_mem (by norm_num) (by norm_num)]
  norm_num

end Automorphisms

end Papers.arxiv_2512_17618
