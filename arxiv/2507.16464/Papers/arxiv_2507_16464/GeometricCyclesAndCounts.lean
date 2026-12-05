module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Vizvari, Gergely Kovacs, Benedek Nagy,
   Necet Deniz Turgay, "Hilbert basis in the face-centered cubic grid -- mathematical proofs",
   arXiv:2507.16464 (v1), https://arxiv.org/abs/2507.16464v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_16464.FCCGrid
public import Papers.arxiv_2507_16464.FCCTable1

import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic.FinCases

/-!
# Geometric Unit-Cube Cycles and Table 1 Cardinalities of the FCC Hilbert Basis

In Lean with standard axioms, formalizes Sections 5.3 and 6 (and the Type 1–7 and 9 cardinality
remark from Section 5.2) of Béla Vizvári, Gergely Kovács, Benedek Nagy, and Neşet Deniz Turgay,
*Hilbert basis in the face-centered cubic grid* (`arXiv:2507.16464v1`):

* Directed grid walks in the FCC grid, unit-cube containment `InUnitCube`, closed unit-cube cycles
  `IsClosedUnitCubeCycle`, the eleven explicit Figure 2–5 walks `figType1Steps`–`figType11Steps`,
  and unit-cube realizability for every element of `fccTable1Set` via `CubeSymm` transport.
* Theorem 10: exact orbit cardinalities `(3, 6, 12, 8, 24, 6, 24, 12, 8, 24,
  24)` via orbit-stabilizer decompositions of the `CubeSymm` action on `Fin 18 → ℤ`, together with
  explicit combinatorial counting bijections for all eleven geometric cases, `card_fccTable1Set :
  fccTable1Set.card = 151`, and `card_fccType179Set : fccType179Set.card = 91`.

## Main declarations

* `Papers.arxiv_2507_16464.InUnitCube`, `Papers.arxiv_2507_16464.walkPartialSum`,
  `Papers.arxiv_2507_16464.walkStepVec`, `Papers.arxiv_2507_16464.IsClosedUnitCubeCycle`
* `Papers.arxiv_2507_16464.figType1Steps`–`Papers.arxiv_2507_16464.figType11Steps`,
  `Papers.arxiv_2507_16464.figTypeSteps`,
  `Papers.arxiv_2507_16464.isClosedUnitCubeCycle_figTypeSteps`,
  `Papers.arxiv_2507_16464.walkStepVec_figTypeSteps_mem_fccTypeSet`,
  `Papers.arxiv_2507_16464.exists_isClosedUnitCubeCycle_of_mem_fccTypeSet`,
  `Papers.arxiv_2507_16464.exists_isClosedUnitCubeCycle_of_mem_fccTable1Set`
* `Papers.arxiv_2507_16464.fccTypeCard`, `Papers.arxiv_2507_16464.card_fccTypeSet`,
  `Papers.arxiv_2507_16464.card_fccType1Set`–`Papers.arxiv_2507_16464.card_fccType11Set`,
  `Papers.arxiv_2507_16464.card_fccTable1Set`, `Papers.arxiv_2507_16464.card_fccType179Set`
* `Papers.arxiv_2507_16464.AntipodalDiagPair`, `Papers.arxiv_2507_16464.OrthogonalUnitPair`,
  `Papers.arxiv_2507_16464.OrthogonalUnitDiagPair`,
  `Papers.arxiv_2507_16464.OrderedOrthogonalUnitPair`, and
  `Papers.arxiv_2507_16464.type1CountingEquiv`–`Papers.arxiv_2507_16464.type11CountingEquiv`

## Source correspondence

* Section 5.2 (line 679): `card_fccType179Set`.
* Section 5.3 (lines 774–846, Figures 2–5, –): `InUnitCube`,
  `walkPartialSum`, `walkStepVec`, `IsClosedUnitCubeCycle`, `figType1Steps`–`figType11Steps`.
* Section 5.3 (Theorem 10, , lines 850–930) and Table 1 (, lines
  359–380): `fccTypeCard`, `card_fccTypeSet`, `card_fccType1Set`–`card_fccType11Set`,
  `card_fccTable1Set`, and `type1CountingEquiv`–`type11CountingEquiv`.
* Section 6 (line 940): `exists_isClosedUnitCubeCycle_of_mem_fccTable1Set`.

## Formalization Notes

None in Section 5.3 or Theorem 10.
-/

public section

namespace Papers.arxiv_2507_16464

open scoped Matrix

/-! ### Directed Grid Walks, Unit-Cube Cycles, and Figures -/

/-- Predicate asserting that an integer grid point lies in the closed cube `[0, 2]³`, representing
the `[0, 1]³` unit cube in even-sum FCC grid coordinates. -/
def InUnitCube (p : Fin 3 → ℤ) : Prop :=
  ∀ c : Fin 3, 0 ≤ p c ∧ p c ≤ 2

lemma inUnitCube_def : InUnitCube = fun p : Fin 3 → ℤ ↦ ∀ c : Fin 3, 0 ≤ p c ∧ p c ≤ 2 := by
  rfl

@[simp, grind =]
lemma inUnitCube_iff (p : Fin 3 → ℤ) : InUnitCube p ↔ ∀ c : Fin 3, 0 ≤ p c ∧ p c ≤ 2 := by
  rfl

instance : DecidablePred InUnitCube := fun p ↦
  decidable_of_iff (∀ c : Fin 3, 0 ≤ p c ∧ p c ≤ 2) (inUnitCube_iff p).symm

/-- The origin lies inside the unit cube `[0, 2]³`. -/
theorem zero_inUnitCube : InUnitCube 0 := by
  intro c; simp

/-- Every cube corner `(if s c then 2 else 0)` belongs to `InUnitCube`. -/
lemma cubeCorner_inUnitCube (s : Fin 3 → Bool) : InUnitCube (fun c ↦ if s c then 2 else 0) := by
  intro c; dsimp; split_ifs <;> omega

/-- Every cube corner `(if s c then 2 else 0)` belongs to `fccGrid`. -/
lemma cubeCorner_mem_fccGrid (s : Fin 3 → Bool) : (fun c ↦ if s c then 2 else 0) ∈ fccGrid := by
  rw [mem_fccGrid_iff]
  refine ⟨(if s 0 then 1 else 0) + (if s 1 then 1 else 0) + (if s 2 then 1 else 0), ?_⟩
  cases s 0 <;> cases s 1 <;> cases s 2 <;> simp

private lemma actGrid_apply (g : CubeSymm) (x : Fin 3 → ℤ) (c : Fin 3) :
    g.actGrid x c = (if g.sign c then -1 else 1) * x (g.perm.symm c) := by
  rfl

/-- Transporting a point `p ∈ [0, 2]³` by `g.actGrid` shifted to the corner `g.sign` remains in
`[0, 2]³`. -/
theorem actGrid_add_cubeCorner_inUnitCube (g : CubeSymm) {p : Fin 3 → ℤ} (hp : InUnitCube p) :
    InUnitCube ((fun c ↦ if g.sign c then 2 else 0) + g.actGrid p) := by
  intro c
  have hpc := hp (g.perm.symm c)
  simp only [Pi.add_apply, actGrid_apply]
  cases g.sign c <;> simp <;> omega

/-- Partial sum vertex along a directed FCC walk starting at `start` after `m` steps. -/
def walkPartialSum (start : Fin 3 → ℤ) (steps : List (Fin 18)) (m : ℕ) : Fin 3 → ℤ :=
  start + ((steps.take m).map fccStepVec).sum

lemma walkPartialSum_def (start : Fin 3 → ℤ) (steps : List (Fin 18)) (m : ℕ) :
    walkPartialSum start steps m = start + ((steps.take m).map fccStepVec).sum := by rfl

@[simp]
lemma walkPartialSum_zero (start : Fin 3 → ℤ) (steps : List (Fin 18)) :
    walkPartialSum start steps 0 = start := by
  simp [walkPartialSum_def]

lemma walkPartialSum_of_length_le (start : Fin 3 → ℤ) (steps : List (Fin 18)) {m : ℕ}
    (hm : steps.length ≤ m) :
    walkPartialSum start steps m = start + (steps.map fccStepVec).sum := by
  rw [walkPartialSum_def, List.take_of_length_le hm]

private lemma list_sum_map_fccStepVec_mem_fccGrid (l : List (Fin 18)) :
    (l.map fccStepVec).sum ∈ fccGrid := by
  induction l with
  | nil => exact zero_mem_fccGrid
  | cons j js ih => simpa using add_mem_fccGrid (fccStepVec_mem_fccGrid j) ih

/-- Every vertex along a walk starting in `fccGrid` belongs to `fccGrid`. -/
lemma walkPartialSum_mem_fccGrid {start : Fin 3 → ℤ} (hstart : start ∈ fccGrid)
    (steps : List (Fin 18)) (m : ℕ) : walkPartialSum start steps m ∈ fccGrid := by
  rw [walkPartialSum_def]
  exact add_mem_fccGrid hstart (list_sum_map_fccStepVec_mem_fccGrid _)

private lemma list_sum_map_actGrid (g : CubeSymm) (l : List (Fin 3 → ℤ)) :
    (l.map g.actGrid).sum = g.actGrid l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [g.actGrid_add, ih]

/-- Octahedral transport of partial walk sums starting from the origin. -/
lemma walkPartialSum_map_stepPerm (start : Fin 3 → ℤ) (g : CubeSymm) (steps : List (Fin 18))
    (m : ℕ) :
    walkPartialSum start (steps.map g.stepPerm) m =
      start + g.actGrid (walkPartialSum 0 steps m) := by
  rw [walkPartialSum_def, walkPartialSum_def, zero_add, ← List.map_take]
  have hmap : ((steps.take m).map g.stepPerm).map fccStepVec =
      ((steps.take m).map fccStepVec).map g.actGrid := by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun j _ ↦ g.fccStepVec_stepPerm j
  rw [hmap, list_sum_map_actGrid]

/-- Step-multiplicity vector in `ℤ¹⁸` counting occurrences of each step index in `steps`. -/
def walkStepVec (steps : List (Fin 18)) : Fin 18 → ℤ :=
  fun j ↦ (steps.count j : ℤ)

lemma walkStepVec_def (steps : List (Fin 18)) :
    walkStepVec steps = fun j ↦ (steps.count j : ℤ) := by rfl

@[simp, grind =]
lemma walkStepVec_apply (steps : List (Fin 18)) (j : Fin 18) :
    walkStepVec steps j = (steps.count j : ℤ) := by rfl

lemma walkStepVec_nonneg (steps : List (Fin 18)) : 0 ≤ walkStepVec steps := by
  intro j; simp

/-- Multiplying the FCC step matrix by `walkStepVec steps` recovers the net displacement. -/
lemma fccMatrix_mulVec_walkStepVec (steps : List (Fin 18)) :
    fccMatrix *ᵥ walkStepVec steps = (steps.map fccStepVec).sum := by
  induction steps with
  | nil =>
    have h0 : walkStepVec [] = 0 := by ext j; simp
    rw [h0, Matrix.mulVec_zero]; rfl
  | cons a l ih =>
    have hcons : walkStepVec (a :: l) = Pi.single a 1 + walkStepVec l := by
      ext j
      rw [walkStepVec_apply, Pi.add_apply, Pi.single_apply, walkStepVec_apply, List.count_cons]
      by_cases h : a = j
      · subst h; simp; omega
      · simp [h, Ne.symm h]
    rw [hcons, Matrix.mulVec_add, ih, List.map_cons, List.sum_cons]
    congr 1
    ext c
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- Transporting a walk by `g.stepPerm` transforms its step-multiplicity vector by
`g.actStepSpace`. -/
lemma walkStepVec_map_stepPerm (g : CubeSymm) (steps : List (Fin 18)) :
    walkStepVec (steps.map g.stepPerm) = g.actStepSpace (walkStepVec steps) := by
  ext j
  simp only [walkStepVec_apply, CubeSymm.actStepSpace_apply]
  have hj : j = g.stepPerm (g.stepPerm.symm j) := (Equiv.apply_symm_apply g.stepPerm j).symm
  conv_lhs => rw [hj]
  rw [List.count_map_of_injective (hf := g.stepPerm.injective)]

/-- A nonempty directed walk in `fccGrid` starting at `start` whose net displacement is `0` and
all of whose partial vertices remain inside `[0, 2]³` and `fccGrid`. -/
def IsClosedUnitCubeCycle (start : Fin 3 → ℤ) (steps : List (Fin 18)) : Prop :=
  steps ≠ [] ∧ start ∈ fccGrid ∧ (steps.map fccStepVec).sum = 0 ∧
    ∀ m : ℕ, walkPartialSum start steps m ∈ fccGrid ∧ InUnitCube (walkPartialSum start steps m)

lemma isClosedUnitCubeCycle_def :
    IsClosedUnitCubeCycle = fun start steps ↦
      steps ≠ [] ∧ start ∈ fccGrid ∧ (steps.map fccStepVec).sum = 0 ∧
        ∀ m : ℕ, walkPartialSum start steps m ∈ fccGrid ∧
          InUnitCube (walkPartialSum start steps m) := by
  rfl

@[simp, grind =]
lemma isClosedUnitCubeCycle_iff (start : Fin 3 → ℤ) (steps : List (Fin 18)) :
    IsClosedUnitCubeCycle start steps ↔
      steps ≠ [] ∧ start ∈ fccGrid ∧ (steps.map fccStepVec).sum = 0 ∧
        ∀ m : ℕ, walkPartialSum start steps m ∈ fccGrid ∧
          InUnitCube (walkPartialSum start steps m) := by
  rfl

/-- Constructor for `IsClosedUnitCubeCycle` requiring unit-cube containment only up to
`steps.length`. -/
lemma isClosedUnitCubeCycle_of_le (start : Fin 3 → ℤ) (steps : List (Fin 18))
    (hne : steps ≠ []) (hstart : start ∈ fccGrid) (hsum : (steps.map fccStepVec).sum = 0)
    (hcube : ∀ m ≤ steps.length, InUnitCube (walkPartialSum start steps m)) :
    IsClosedUnitCubeCycle start steps := by
  refine ⟨hne, hstart, hsum, fun m ↦ ⟨walkPartialSum_mem_fccGrid hstart steps m, ?_⟩⟩
  by_cases hm : m ≤ steps.length
  · exact hcube m hm
  · rw [walkPartialSum_of_length_le start steps (le_of_not_ge hm),
      ← walkPartialSum_of_length_le start steps (le_refl _)]
    exact hcube steps.length (le_refl _)

/-- The step-multiplicity vector of any closed unit-cube cycle belongs to `fccStepSpace`. -/
theorem IsClosedUnitCubeCycle.walkStepVec_mem_fccStepSpace {start : Fin 3 → ℤ}
    {steps : List (Fin 18)} (h : IsClosedUnitCubeCycle start steps) :
    walkStepVec steps ∈ fccStepSpace := by
  rw [mem_fccStepSpace_iff]
  exact ⟨walkStepVec_nonneg steps, (fccMatrix_mulVec_walkStepVec steps).trans h.2.2.1⟩

/-- Octahedral transport maps any closed unit-cube cycle starting at the origin to a closed
unit-cube cycle starting at the cube corner `(if g.sign c then 2 else 0)`. -/
theorem IsClosedUnitCubeCycle.map_stepPerm {steps : List (Fin 18)}
    (h : IsClosedUnitCubeCycle 0 steps) (g : CubeSymm) :
    IsClosedUnitCubeCycle (fun c ↦ if g.sign c then 2 else 0) (steps.map g.stepPerm) := by
  rcases h with ⟨hne, _, hsum, hverts⟩
  refine ⟨by simpa using hne, cubeCorner_mem_fccGrid g.sign, ?_, fun m ↦ ?_⟩
  · have hmap : (steps.map g.stepPerm).map fccStepVec = (steps.map fccStepVec).map g.actGrid := by
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun j _ ↦ g.fccStepVec_stepPerm j
    rw [hmap, list_sum_map_actGrid, hsum, g.actGrid_zero]
  · refine ⟨walkPartialSum_mem_fccGrid (cubeCorner_mem_fccGrid g.sign) _ m, ?_⟩
    rw [walkPartialSum_map_stepPerm]
    exact actGrid_add_cubeCorner_inUnitCube g (hverts m).2

/-! ### Explicit Unit-Cube Walks for the Eleven Types -/

/-- Explicit unit-cube walk `[a_2, a_5]` for Type 1. -/
def figType1Steps : List (Fin 18) := [1, 4]
/-- Explicit unit-cube walk `[d_9, d_{12}]` for Type 2. -/
def figType2Steps : List (Fin 18) := [14, 17]
/-- Explicit unit-cube walk `[a_2, d_{11}, d_{12}]` for Type 3. -/
def figType3Steps : List (Fin 18) := [1, 16, 17]
/-- Explicit unit-cube walk `[d_9, d_6, d_4]` for Type 4. -/
def figType4Steps : List (Fin 18) := [14, 11, 9]
/-- Explicit unit-cube walk `[a_1, d_9, d_8, d_4]` for Type 5. -/
def figType5Steps : List (Fin 18) := [0, 14, 13, 9]
/-- Explicit unit-cube walk `[d_9, d_{10}, d_2, d_4]` for Type 6. -/
def figType6Steps : List (Fin 18) := [14, 15, 7, 9]
/-- Explicit unit-cube walk `[a_1, a_2, d_{11}, d_8, d_4]` for Type 7. -/
def figType7Steps : List (Fin 18) := [0, 1, 16, 13, 9]
/-- Explicit unit-cube walk `[a_1, a_2, d_4, d_4]` for Type 8. -/
def figType8Steps : List (Fin 18) := [0, 1, 9, 9]
/-- Explicit unit-cube walk `[a_1, a_2, a_3, d_{12}, d_8, d_4]` for Type 9. -/
def figType9Steps : List (Fin 18) := [0, 1, 2, 17, 13, 9]
/-- Explicit unit-cube walk `[a_1, d_9, d_{10}, d_4, d_4]` for Type 10. -/
def figType10Steps : List (Fin 18) := [0, 14, 15, 9, 9]
/-- Explicit unit-cube walk `[a_2, a_1, d_{11}, d_{11}, d_8, d_8]` for Type 11. -/
def figType11Steps : List (Fin 18) := [1, 0, 16, 16, 13, 13]

lemma figType1Steps_def : figType1Steps = [1, 4] := by rfl
lemma figType2Steps_def : figType2Steps = [14, 17] := by rfl
lemma figType3Steps_def : figType3Steps = [1, 16, 17] := by rfl
lemma figType4Steps_def : figType4Steps = [14, 11, 9] := by rfl
lemma figType5Steps_def : figType5Steps = [0, 14, 13, 9] := by rfl
lemma figType6Steps_def : figType6Steps = [14, 15, 7, 9] := by rfl
lemma figType7Steps_def : figType7Steps = [0, 1, 16, 13, 9] := by rfl
lemma figType8Steps_def : figType8Steps = [0, 1, 9, 9] := by rfl
lemma figType9Steps_def : figType9Steps = [0, 1, 2, 17, 13, 9] := by rfl
lemma figType10Steps_def : figType10Steps = [0, 14, 15, 9, 9] := by rfl
lemma figType11Steps_def : figType11Steps = [1, 0, 16, 16, 13, 13] := by rfl

/-- Indexed family of the eleven explicit unit-cube figure walks. -/
def figTypeSteps : Fin 11 → List (Fin 18) :=
  ![figType1Steps, figType2Steps, figType3Steps, figType4Steps, figType5Steps,
    figType6Steps, figType7Steps, figType8Steps, figType9Steps, figType10Steps,
    figType11Steps]

lemma figTypeSteps_def :
    figTypeSteps =
      ![figType1Steps, figType2Steps, figType3Steps, figType4Steps, figType5Steps,
        figType6Steps, figType7Steps, figType8Steps, figType9Steps, figType10Steps,
        figType11Steps] := by rfl

private lemma figType_cycle_of_fin {steps : List (Fin 18)} (hne : steps ≠ [])
    (hsum : (steps.map fccStepVec).sum = 0)
    (hcube : ∀ m : Fin (steps.length + 1), InUnitCube (walkPartialSum 0 steps m.1)) :
    IsClosedUnitCubeCycle 0 steps :=
  isClosedUnitCubeCycle_of_le 0 steps hne zero_mem_fccGrid hsum
    fun m hm ↦ hcube ⟨m, Nat.lt_succ_of_le hm⟩

/-- Each of the eleven explicit figure walks is a closed unit-cube cycle starting at the origin.
-/
theorem isClosedUnitCubeCycle_figTypeSteps (k : Fin 11) :
    IsClosedUnitCubeCycle 0 (figTypeSteps k) := by
  fin_cases k
  all_goals exact figType_cycle_of_fin (by decide) (by decide) (by decide)

private def figTypeSymm : Fin 11 → CubeSymm
  | ⟨0, _⟩ => ⟨Equiv.swap 0 1, ![false, false, false]⟩
  | ⟨1, _⟩ => ⟨Equiv.swap 0 2, ![false, false, false]⟩
  | ⟨2, _⟩ => ⟨Equiv.swap 0 1 * Equiv.swap 1 2, ![false, false, false]⟩
  | ⟨3, _⟩ => ⟨1, ![true, true, true]⟩
  | ⟨4, _⟩ => 1
  | ⟨5, _⟩ => ⟨Equiv.swap 0 1 * Equiv.swap 1 2, ![false, false, true]⟩
  | ⟨6, _⟩ => ⟨1, ![true, true, true]⟩
  | ⟨7, _⟩ => ⟨1, ![true, true, true]⟩
  | ⟨8, _⟩ => 1
  | ⟨9, _⟩ => ⟨1, ![false, true, false]⟩
  | ⟨10, _⟩ => ⟨1, ![false, false, true]⟩

/-- The step-multiplicity vector of each explicit figure walk belongs to its corresponding orbit
`fccTypeSet k`. -/
theorem walkStepVec_figTypeSteps_mem_fccTypeSet (k : Fin 11) :
    walkStepVec (figTypeSteps k) ∈ fccTypeSet k := by
  rw [mem_fccTypeSet_iff]
  refine ⟨figTypeSymm k, ?_⟩
  fin_cases k <;> decide

/-- Every element of `fccTypeSet k` can be realized as the step-multiplicity vector of a closed
unit-cube cycle inside `[0, 2]³`. -/
theorem exists_isClosedUnitCubeCycle_of_mem_fccTypeSet {k : Fin 11} {w : Fin 18 → ℤ}
    (hw : w ∈ fccTypeSet k) :
    ∃ start steps, IsClosedUnitCubeCycle start steps ∧ walkStepVec steps = w := by
  obtain ⟨g₁, hg₁⟩ := mem_fccTypeSet_iff.mp (walkStepVec_figTypeSteps_mem_fccTypeSet k)
  obtain ⟨g₂, hg₂⟩ := mem_fccTypeSet_iff.mp hw
  let g : CubeSymm := g₂ * g₁⁻¹
  refine ⟨fun c ↦ if g.sign c then 2 else 0, (figTypeSteps k).map g.stepPerm,
    (isClosedUnitCubeCycle_figTypeSteps k).map_stepPerm g, ?_⟩
  rw [walkStepVec_map_stepPerm, ← hg₁]
  simp only [g]
  rw [← CubeSymm.mul_actStepSpace, mul_assoc, inv_mul_cancel, mul_one, hg₂]

/-- **Unit-cube realizability**: every vector in `fccTable1Set` is realized by a closed directed
walk inside the `[0, 2]³` unit cube. -/
theorem exists_isClosedUnitCubeCycle_of_mem_fccTable1Set {w : Fin 18 → ℤ}
    (hw : w ∈ fccTable1Set) :
    ∃ start steps, IsClosedUnitCubeCycle start steps ∧ walkStepVec steps = w := by
  obtain ⟨_, hk⟩ := mem_fccTable1Set_iff.mp hw
  exact exists_isClosedUnitCubeCycle_of_mem_fccTypeSet hk

/-! ### Orbit-Stabilizer Calculations and Type Cardinalities -/

/-- The eleven type cardinalities `(3, 6, 12, 8, 24, 6, 24, 12, 8, 24, 24)`. -/
def fccTypeCard : Fin 11 → ℕ :=
  ![3, 6, 12, 8, 24, 6, 24, 12, 8, 24, 24]

lemma fccTypeCard_def : fccTypeCard = ![3, 6, 12, 8, 24, 6, 24, 12, 8, 24, 24] := by rfl

@[simp]
lemma fccTypeCard_apply (k : Fin 11) :
    fccTypeCard k = (![3, 6, 12, 8, 24, 6, 24, 12, 8, 24, 24] : Fin 11 → ℕ) k := by rfl

/-- Multiplicative action of `CubeSymm` on the 18-dimensional FCC step space. -/
local instance instCubeSymmMulAction : MulAction CubeSymm (Fin 18 → ℤ) where
  smul := CubeSymm.actStepSpace
  one_smul := CubeSymm.one_actStepSpace
  mul_smul := CubeSymm.mul_actStepSpace

private def axisOfUnit (i : Fin 6) : Fin 3 := ⟨i.1 % 3, Nat.mod_lt _ (by decide)⟩
private def signOfUnit (i : Fin 6) : Bool := decide (3 ≤ i.1)
private def unitStepIdx (c : Fin 3) (b : Bool) : Fin 6 :=
  if b then ⟨c.1 + 3, by omega⟩ else ⟨c.1, by omega⟩
private def nextAxis (c : Fin 3) : Fin 3 := ⟨(c.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩
private def thirdAxis (c₁ c₂ : Fin 3) : Fin 3 :=
  ⟨(3 - c₁.1 - c₂.1) % 3, Nat.mod_lt _ (by decide)⟩

private def sVec (c₁ : Fin 3) (b₁ : Bool) (c₂ : Fin 3) (b₂ : Bool) : Fin 3 → ℤ :=
  (if b₁ then (-1 : ℤ) else 1) • Pi.single c₁ 1 + (if b₂ then (-1 : ℤ) else 1) • Pi.single c₂ 1

private def diagStepIdx (v : Fin 3 → ℤ) : Fin 12 :=
  Fin.foldr 12 (fun j acc ↦ if fccDiagStep j = v then j else acc) 0

private lemma thirdAxis_ne {c₁ c₂ : Fin 3} (h : c₁ ≠ c₂) :
    c₁ ≠ thirdAxis c₁ c₂ ∧ c₂ ≠ thirdAxis c₁ c₂ := by
  fin_cases c₁ <;> fin_cases c₂ <;> first | exact absurd rfl h | decide

private lemma castAdd_ne_natAdd (i : Fin 6) (j : Fin 12) :
    Fin.castAdd 12 i ≠ Fin.natAdd 6 j := by
  intro h; have := congrArg Fin.val h; simp at this; omega

private lemma fccDiagStep_diagStepIdx {c₁ c₂ : Fin 3} (hc : c₁ ≠ c₂) (b₁ b₂ : Bool) :
    fccDiagStep (diagStepIdx (sVec c₁ b₁ c₂ b₂)) = sVec c₁ b₁ c₂ b₂ := by
  fin_cases c₁ <;> fin_cases c₂ <;> cases b₁ <;> cases b₂ <;>
    first | exact absurd rfl hc | decide

private lemma fccUnitStep_unitStepIdx (c : Fin 3) (b : Bool) :
    fccUnitStep (unitStepIdx c b) = (if b then (-2 : ℤ) else 2) • Pi.single c 1 := by
  fin_cases c <;> cases b <;> decide

private lemma unitStepIdx_axis_sign (i : Fin 6) :
    unitStepIdx (axisOfUnit i) (signOfUnit i) = i := by
  fin_cases i <;> decide

private lemma actGrid_single (g : CubeSymm) (c : Fin 3) (a : ℤ) :
    g.actGrid (Pi.single c a) = Pi.single (g.perm c) (if g.sign (g.perm c) then -a else a) := by
  ext c'
  simp only [actGrid_apply, Pi.single_apply]
  by_cases hc : c' = g.perm c
  · subst hc; rw [g.perm.symm_apply_apply]; cases g.sign (g.perm c) <;> simp
  · have hne : g.perm.symm c' ≠ c := fun h ↦ hc (by rw [← h, Equiv.apply_symm_apply])
    simp [hc, hne]

private lemma unitPerm_eq_iff (g : CubeSymm) (i i' : Fin 6) :
    g.unitPerm i = i' ↔ g.actGrid (fccUnitStep i) = fccUnitStep i' := by
  rw [← g.fccUnitStep_unitPerm]; exact fccUnitStep_injective.eq_iff.symm

private lemma diagPerm_eq_iff (g : CubeSymm) (j j' : Fin 12) :
    g.diagPerm j = j' ↔ g.actGrid (fccDiagStep j) = fccDiagStep j' := by
  rw [← g.fccDiagStep_diagPerm]; exact fccDiagStep_injective.eq_iff.symm

private lemma unitPerm_unitStepIdx (g : CubeSymm) (c : Fin 3) (b : Bool) :
    g.unitPerm (unitStepIdx c b) = unitStepIdx (g.perm c) (Bool.xor (g.sign (g.perm c)) b) := by
  rw [unitPerm_eq_iff, fccUnitStep_unitStepIdx, fccUnitStep_unitStepIdx, g.actGrid_smul,
    actGrid_single]
  ext c'; by_cases hc' : c' = g.perm c <;> cases b <;> cases g.sign (g.perm c) <;> simp [hc']

private lemma diagPerm_diagStepIdx (g : CubeSymm) {c₁ c₂ : Fin 3} (hc : c₁ ≠ c₂)
    (b₁ b₂ : Bool) :
    g.diagPerm (diagStepIdx (sVec c₁ b₁ c₂ b₂)) =
      diagStepIdx (sVec (g.perm c₁) (Bool.xor (g.sign (g.perm c₁)) b₁)
        (g.perm c₂) (Bool.xor (g.sign (g.perm c₂)) b₂)) := by
  rw [diagPerm_eq_iff, fccDiagStep_diagStepIdx hc,
    fccDiagStep_diagStepIdx (g.perm.injective.ne hc)]
  simp only [sVec, g.actGrid_add, g.actGrid_smul, actGrid_single]
  have hne := g.perm.injective.ne hc
  ext c'
  by_cases h1 : c' = g.perm c₁
  · subst h1; cases b₁ <;> cases b₂ <;> cases g.sign (g.perm c₁) <;>
      cases g.sign (g.perm c₂) <;> simp [hne]
  · by_cases h2 : c' = g.perm c₂
    · subst h2; cases b₁ <;> cases b₂ <;> cases g.sign (g.perm c₁) <;>
        cases g.sign (g.perm c₂) <;> simp [hne.symm]
    · cases b₁ <;> cases b₂ <;> cases g.sign (g.perm c₁) <;>
        cases g.sign (g.perm c₂) <;> simp [h1, h2]

private lemma actStepSpace_eq_self_iff_of_nonneg {w : Fin 18 → ℤ} (hw : 0 ≤ w) (g : CubeSymm) :
    g.actStepSpace w = w ↔ ∀ j : Fin 18, w j ≠ 0 → w (g.stepPerm j) = w j := by
  constructor
  · intro h j _; simpa [CubeSymm.actStepSpace_apply] using (congrFun h (g.stepPerm j)).symm
  · intro h
    let S := Finset.univ.filter (fun j : Fin 18 ↦ w j ≠ 0)
    let Sc := Finset.univ.filter (fun j : Fin 18 ↦ ¬ w j ≠ 0)
    have hsum : ∑ j ∈ S, w (g.stepPerm j) + ∑ j ∈ Sc, w (g.stepPerm j) =
        ∑ j ∈ S, w j + ∑ j ∈ Sc, w j := by
      rw [Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ w j ≠ 0)
          (fun j ↦ w (g.stepPerm j)),
        Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ w j ≠ 0) w]
      exact Equiv.sum_comp g.stepPerm w
    have hS : ∑ j ∈ S, w (g.stepPerm j) = ∑ j ∈ S, w j :=
      Finset.sum_congr rfl fun j hj ↦ h j (Finset.mem_filter.mp hj).2
    have hSc : ∑ j ∈ Sc, w j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ not_not.mp (Finset.mem_filter.mp hj).2
    rw [hS, hSc, add_zero] at hsum
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hw (g.stepPerm j)).mp
      (add_left_cancel (hsum.trans (add_zero _).symm))
    ext j; simp only [CubeSymm.actStepSpace_apply]
    have hperm : ∀ k : Fin 18, w (g.stepPerm k) = w k := fun k ↦ by
      by_cases hk : w k ≠ 0
      · exact h k hk
      · rw [hzero k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩), not_not.mp hk]
    conv_rhs => rw [← Equiv.apply_symm_apply g.stepPerm j, hperm]

private lemma actStepSpace_single_castAdd (g : CubeSymm) (i : Fin 6) (c : ℤ) :
    g.actStepSpace (Pi.single (Fin.castAdd 12 i) c) =
      Pi.single (Fin.castAdd 12 (g.unitPerm i)) c := by
  rw [g.actStepSpace_single, CubeSymm.stepPerm_castAdd_eq]

private lemma actStepSpace_single_natAdd (g : CubeSymm) (j : Fin 12) (c : ℤ) :
    g.actStepSpace (Pi.single (Fin.natAdd 6 j) c) =
      Pi.single (Fin.natAdd 6 (g.diagPerm j)) c := by
  rw [g.actStepSpace_single, CubeSymm.stepPerm_natAdd_eq]

private lemma fccTypeExample_0_eq :
    fccTypeExample 0 = Pi.single (Fin.castAdd 12 (unitStepIdx 0 false)) 1 +
      Pi.single (Fin.castAdd 12 (unitStepIdx 0 true)) 1 := by ext j; revert j; decide
private lemma fccTypeExample_1_eq :
    fccTypeExample 1 = Pi.single (Fin.natAdd 6 (0 : Fin 12)) 1 +
      Pi.single (Fin.natAdd 6 (3 : Fin 12)) 1 := by ext j; revert j; decide
private lemma fccTypeExample_2_eq :
    fccTypeExample 2 = Pi.single (Fin.castAdd 12 (unitStepIdx 0 false)) 1 +
      Pi.single (Fin.natAdd 6 (diagStepIdx (sVec 0 true 1 false))) 1 +
      Pi.single (Fin.natAdd 6 (diagStepIdx (sVec 0 true 1 true))) 1 := by ext j; revert j; decide
private lemma fccTypeExample_4_eq :
    fccTypeExample 4 = Pi.single (Fin.castAdd 12 (unitStepIdx 0 false)) 1 +
      Pi.single (Fin.natAdd 6 (diagStepIdx (sVec 0 true 1 true))) 1 +
      Pi.single (Fin.natAdd 6 (diagStepIdx (sVec 0 true 2 true))) 1 +
      Pi.single (Fin.natAdd 6 (diagStepIdx (sVec 1 false 2 false))) 1 := by
  ext j; revert j; decide
private lemma fccTypeExample_5_eq :
    fccTypeExample 5 = Pi.single (Fin.natAdd 6 (diagStepIdx (sVec 0 false 1 false))) 1 +
      Pi.single (Fin.natAdd 6 (diagStepIdx (sVec 0 false 1 true))) 1 +
      Pi.single (Fin.natAdd 6 (diagStepIdx (sVec 0 true 2 false))) 1 +
      Pi.single (Fin.natAdd 6 (diagStepIdx (sVec 0 true 2 true))) 1 := by
  ext j; revert j; decide
private lemma fccTypeExample_6_eq :
    fccTypeExample 6 = Pi.single (Fin.castAdd 12 (unitStepIdx 0 true)) 1 +
      Pi.single (Fin.castAdd 12 (unitStepIdx 1 true)) 1 +
      (Pi.single (Fin.natAdd 6 (diagStepIdx (sVec 0 false 1 false))) 1 +
      Pi.single (Fin.natAdd 6 (diagStepIdx (sVec 0 false 2 false))) 1 +
      Pi.single (Fin.natAdd 6 (diagStepIdx (sVec 1 false 2 true))) 1) := by
  ext j; revert j; decide
private lemma fccTypeExample_7_eq :
    fccTypeExample 7 = Pi.single (Fin.castAdd 12 (unitStepIdx 0 true)) 1 +
      Pi.single (Fin.castAdd 12 (unitStepIdx 1 true)) 1 +
      (2 : ℤ) • Pi.single (Fin.natAdd 6 (diagStepIdx (sVec 0 false 1 false))) 1 := by
  ext j; revert j; decide
private lemma fccTypeExample_9_eq :
    fccTypeExample 9 = Pi.single (Fin.castAdd 12 (unitStepIdx 0 false)) 1 +
      (2 : ℤ) • Pi.single (Fin.natAdd 6 (diagStepIdx (sVec 0 true 1 false))) 1 +
      Pi.single (Fin.natAdd 6 (diagStepIdx (sVec 1 true 2 false))) 1 +
      Pi.single (Fin.natAdd 6 (diagStepIdx (sVec 1 true 2 true))) 1 := by
  ext j; revert j; decide
private lemma fccTypeExample_10_eq :
    fccTypeExample 10 = Pi.single (Fin.castAdd 12 (unitStepIdx 0 false)) 1 +
      Pi.single (Fin.castAdd 12 (unitStepIdx 1 false)) 1 +
      ((2 : ℤ) • Pi.single (Fin.natAdd 6 (diagStepIdx (sVec 0 true 2 false))) 1 +
      (2 : ℤ) • Pi.single (Fin.natAdd 6 (diagStepIdx (sVec 1 true 2 true))) 1) := by
  ext j; revert j; decide

private lemma card_orbit_mul_card_stabilizer {k : Fin 11} (P : CubeSymm → Prop) [DecidablePred P]
    (hstab : ∀ g : CubeSymm, g.actStepSpace (fccTypeExample k) = fccTypeExample k ↔ P g)
    (hcardP : Fintype.card {g : CubeSymm // P g} = 48 / fccTypeCard k)
    (hdiv : fccTypeCard k * (48 / fccTypeCard k) = 48) :
    (fccTypeSet k).card = fccTypeCard k := by
  let eOrb : MulAction.orbit CubeSymm (fccTypeExample k) ≃ ↥(fccTypeSet k) :=
    ⟨fun ⟨v, hv⟩ ↦ ⟨v, mem_fccTypeSet_iff.mpr (MulAction.mem_orbit_iff.mp hv)⟩,
     fun ⟨v, hv⟩ ↦ ⟨v, MulAction.mem_orbit_iff.mpr (mem_fccTypeSet_iff.mp hv)⟩,
     fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  let eStab : MulAction.stabilizer CubeSymm (fccTypeExample k) ≃ {g : CubeSymm // P g} :=
    ⟨fun ⟨g, hg⟩ ↦ ⟨g, (hstab g).mp (MulAction.mem_stabilizer_iff.mp hg)⟩,
     fun ⟨g, hg⟩ ↦ ⟨g, MulAction.mem_stabilizer_iff.mpr ((hstab g).mpr hg)⟩,
     fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  let : Fintype (MulAction.orbit CubeSymm (fccTypeExample k)) := Fintype.ofEquiv _ eOrb.symm
  let : Fintype (MulAction.stabilizer CubeSymm (fccTypeExample k)) := Fintype.ofEquiv _ eStab.symm
  have hmul := MulAction.card_orbit_mul_card_stabilizer_eq_card_group CubeSymm (fccTypeExample k)
  rw [card_cubeSymm, Fintype.card_congr eOrb, Fintype.card_coe, Fintype.card_congr eStab,
    hcardP] at hmul
  have hpos : 0 < 48 / fccTypeCard k := by fin_cases k <;> simp [fccTypeCard_def]
  exact Nat.eq_of_mul_eq_mul_right hpos (hmul.trans hdiv.symm)

private lemma perm_fin3_cases (σ : Equiv.Perm (Fin 3)) :
    σ = 1 ∨ σ = Equiv.swap 0 1 ∨ σ = Equiv.swap 0 2 ∨ σ = Equiv.swap 1 2 ∨
      σ = Equiv.swap 0 1 * Equiv.swap 1 2 ∨ σ = Equiv.swap 1 2 * Equiv.swap 0 1 := by
  revert σ; decide

private lemma cubeSymm_eq_fin3 (g : CubeSymm) :
    g = ⟨g.perm, ![g.sign 0, g.sign 1, g.sign 2]⟩ :=
  CubeSymm.ext rfl (by ext c; fin_cases c <;> rfl)

private abbrev UnitFix (k : Fin 11) (σ : Equiv.Perm (Fin 3)) (b₀ b₁ b₂ : Bool) (i : Fin 6) :
    Prop :=
  ∃ i' : Fin 6, fccTypeExample k (Fin.castAdd 12 i') = fccTypeExample k (Fin.castAdd 12 i) ∧
    CubeSymm.actGrid ⟨σ, ![b₀, b₁, b₂]⟩ (fccUnitStep i) = fccUnitStep i'

private abbrev DiagFix (k : Fin 11) (σ : Equiv.Perm (Fin 3)) (b₀ b₁ b₂ : Bool) (j : Fin 12) :
    Prop :=
  ∃ j' : Fin 12, fccTypeExample k (Fin.natAdd 6 j') = fccTypeExample k (Fin.natAdd 6 j) ∧
    CubeSymm.actGrid ⟨σ, ![b₀, b₁, b₂]⟩ (fccDiagStep j) = fccDiagStep j'

private lemma stab_unit_actGrid {k : Fin 11} {g : CubeSymm}
    (h : g.actStepSpace (fccTypeExample k) = fccTypeExample k) (i : Fin 6) :
    UnitFix k g.perm (g.sign 0) (g.sign 1) (g.sign 2) i := by
  refine ⟨g.unitPerm i, ?_, by rw [← cubeSymm_eq_fin3 g, ← g.fccUnitStep_unitPerm]⟩
  have hj := congrFun h (Fin.castAdd 12 (g.unitPerm i))
  rw [CubeSymm.actStepSpace_apply] at hj
  conv_lhs at hj => rw [← CubeSymm.stepPerm_castAdd_eq, Equiv.symm_apply_apply]
  exact hj.symm

private lemma stab_diag_actGrid {k : Fin 11} {g : CubeSymm}
    (h : g.actStepSpace (fccTypeExample k) = fccTypeExample k) (j : Fin 12) :
    DiagFix k g.perm (g.sign 0) (g.sign 1) (g.sign 2) j := by
  refine ⟨g.diagPerm j, ?_, by rw [← cubeSymm_eq_fin3 g, ← g.fccDiagStep_diagPerm]⟩
  have hj := congrFun h (Fin.natAdd 6 (g.diagPerm j))
  rw [CubeSymm.actStepSpace_apply] at hj
  conv_lhs at hj => rw [← CubeSymm.stepPerm_natAdd_eq, Equiv.symm_apply_apply]
  exact hj.symm

private lemma actStepSpace_stab (k : Fin 11) {g : CubeSymm}
    (hu : ∀ i : Fin 6, fccTypeExample k (Fin.castAdd 12 i) ≠ 0 →
      UnitFix k g.perm (g.sign 0) (g.sign 1) (g.sign 2) i)
    (hd : ∀ j : Fin 12, fccTypeExample k (Fin.natAdd 6 j) ≠ 0 →
      DiagFix k g.perm (g.sign 0) (g.sign 1) (g.sign 2) j) :
    g.actStepSpace (fccTypeExample k) = fccTypeExample k := by
  rw [actStepSpace_eq_self_iff_of_nonneg (fccTypeExample_mem_fccStepSpace k).1]
  intro x hx
  rcases Nat.lt_or_ge x.1 6 with hlt | hge
  · have hx' : x = Fin.castAdd 12 ⟨x.1, hlt⟩ := Fin.ext rfl
    rw [hx'] at hx ⊢
    rcases hu ⟨x.1, hlt⟩ hx with ⟨i', hi', hact⟩
    rw [← cubeSymm_eq_fin3 g, ← unitPerm_eq_iff] at hact
    rw [CubeSymm.stepPerm_castAdd_eq, hact, hi']
  · have hx' : x = Fin.natAdd 6 (⟨x.1 - 6, by omega⟩ : Fin 12) := by
      ext; simp only [Fin.val_natAdd]; omega
    rw [hx'] at hx ⊢
    rcases hd ⟨x.1 - 6, by omega⟩ hx with ⟨j', hj', hact⟩
    rw [← cubeSymm_eq_fin3 g, ← diagPerm_eq_iff] at hact
    rw [CubeSymm.stepPerm_natAdd_eq, hact, hj']

private def permFin3Idx : Fin 6 → Equiv.Perm (Fin 3) :=
  ![1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
    Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1]

private def permToFin6 (σ : Equiv.Perm (Fin 3)) : Fin 6 :=
  if σ = 1 then 0 else if σ = Equiv.swap 0 1 then 1 else if σ = Equiv.swap 0 2 then 2
  else if σ = Equiv.swap 1 2 then 3 else if σ = Equiv.swap 0 1 * Equiv.swap 1 2 then 4 else 5

private lemma card_fccType_of_stab {k : Fin 11} (Q : Fin 6 × Bool × Bool × Bool → Prop)
    [DecidablePred Q]
    (hiff : ∀ p : Fin 6 × Bool × Bool × Bool,
      ((∀ i : Fin 6, fccTypeExample k (Fin.castAdd 12 i) ≠ 0 →
          UnitFix k (permFin3Idx p.1) p.2.1 p.2.2.1 p.2.2.2 i) ∧
        (∀ j : Fin 12, fccTypeExample k (Fin.natAdd 6 j) ≠ 0 →
          DiagFix k (permFin3Idx p.1) p.2.1 p.2.2.1 p.2.2.2 j)) ↔ Q p)
    (hcard : Fintype.card {p : Fin 6 × Bool × Bool × Bool // Q p} = 48 / fccTypeCard k)
    (hdiv : fccTypeCard k * (48 / fccTypeCard k) = 48) :
    (fccTypeSet k).card = fccTypeCard k := by
  let toF (g : CubeSymm) : Fin 6 × Bool × Bool × Bool :=
    (permToFin6 g.perm, g.sign 0, g.sign 1, g.sign 2)
  let invF (p : Fin 6 × Bool × Bool × Bool) : CubeSymm :=
    ⟨permFin3Idx p.1, ![p.2.1, p.2.2.1, p.2.2.2]⟩
  have hperm : ∀ g : CubeSymm, permFin3Idx (permToFin6 g.perm) = g.perm := fun g ↦ by
    rcases perm_fin3_cases g.perm with h | h | h | h | h | h <;> rw [h] <;> decide
  have hli : ∀ g : CubeSymm, invF (toF g) = g := fun g ↦
    CubeSymm.ext (hperm g) (by ext c; fin_cases c <;> rfl)
  have hri' : ∀ m : Fin 6, permToFin6 (permFin3Idx m) = m := by decide
  have hri : ∀ p : Fin 6 × Bool × Bool × Bool, toF (invF p) = p := fun ⟨m, _, _, _⟩ ↦
    Prod.ext (hri' m) rfl
  let P (g : CubeSymm) : Prop := Q (toF g)
  refine card_orbit_mul_card_stabilizer P (fun g ↦ ⟨fun h ↦ (hiff (toF g)).mp
    ⟨fun i _ ↦ ?_, fun j _ ↦ ?_⟩, fun hP ↦ ?_⟩) ?_ hdiv
  · dsimp only [toF]; simpa only [hperm g] using stab_unit_actGrid h i
  · dsimp only [toF]; simpa only [hperm g] using stab_diag_actGrid h j
  · obtain ⟨hu, hd⟩ := (hiff (toF g)).mpr hP
    dsimp only [toF] at hu hd; simp only [hperm g] at hu hd
    exact actStepSpace_stab k hu hd
  · let e : {g : CubeSymm // P g} ≃ {p : Fin 6 × Bool × Bool × Bool // Q p} :=
      ⟨fun g ↦ ⟨toF g.1, g.2⟩,
       fun p ↦ ⟨invF p.1, by dsimp only [P]; rw [hri p.1]; exact p.2⟩,
       fun g ↦ Subtype.ext (hli g.1), fun p ↦ Subtype.ext (hri p.1)⟩
    rw [Fintype.card_congr e, hcard]

private def type4StabSign (σ : Equiv.Perm (Fin 3)) : Fin 3 → Bool :=
  fun c ↦ Bool.xor (decide (σ.sign = -1)) (Bool.xor (decide (c = 1)) (decide (σ.symm c = 1)))

/-- Cardinality of the Type 1 orbit (`# = 3`). -/
theorem card_fccType1Set : fccType1Set.card = 3 := by
  rw [fccType1Set_def]
  exact card_fccType_of_stab (fun p ↦ permFin3Idx p.1 0 = 0)
    (fun ⟨m, b0, b1, b2⟩ ↦ by fin_cases m <;> revert b0 b1 b2 <;> decide) (by decide) rfl

/-- Cardinality of the Type 2 orbit (`# = 6`). -/
theorem card_fccType2Set : fccType2Set.card = 6 := by
  rw [fccType2Set_def]
  exact card_fccType_of_stab (fun p ↦ permFin3Idx p.1 2 = 2 ∧ p.2.1 = p.2.2.1)
    (fun ⟨m, b0, b1, b2⟩ ↦ by fin_cases m <;> revert b0 b1 b2 <;> decide) (by decide) rfl

/-- Cardinality of the Type 3 orbit (`# = 12`). -/
theorem card_fccType3Set : fccType3Set.card = 12 := by
  rw [fccType3Set_def]
  exact card_fccType_of_stab (fun p ↦ p.1 = 0 ∧ p.2.1 = false)
    (fun ⟨m, b0, b1, b2⟩ ↦ by fin_cases m <;> revert b0 b1 b2 <;> decide) (by decide) rfl

/-- Cardinality of the Type 4 orbit (`# = 8`). -/
theorem card_fccType4Set : fccType4Set.card = 8 := by
  rw [fccType4Set_def]
  exact card_fccType_of_stab
    (fun p ↦ ![p.2.1, p.2.2.1, p.2.2.2] = type4StabSign (permFin3Idx p.1))
    (fun ⟨m, b0, b1, b2⟩ ↦ by fin_cases m <;> revert b0 b1 b2 <;> decide) (by decide) rfl

/-- Cardinality of the Type 5 orbit (`# = 24`). -/
theorem card_fccType5Set : fccType5Set.card = 24 := by
  rw [fccType5Set_def]
  exact card_fccType_of_stab
    (fun p ↦ (p.1 = 0 ∨ p.1 = 3) ∧ p.2.1 = false ∧ p.2.2.1 = false ∧ p.2.2.2 = false)
    (fun ⟨m, b0, b1, b2⟩ ↦ by fin_cases m <;> revert b0 b1 b2 <;> decide) (by decide) rfl

/-- Cardinality of the Type 6 orbit (`# = 6`). -/
theorem card_fccType6Set : fccType6Set.card = 6 := by
  rw [fccType6Set_def]
  exact card_fccType_of_stab (fun p ↦ p.1 = if p.2.1 then 3 else 0)
    (fun ⟨m, b0, b1, b2⟩ ↦ by fin_cases m <;> revert b0 b1 b2 <;> decide) (by decide) rfl

/-- Cardinality of the Type 7 orbit (`# = 24`). -/
theorem card_fccType7Set : fccType7Set.card = 24 := by
  rw [fccType7Set_def]
  exact card_fccType_of_stab
    (fun p ↦ (p.1 = 0 ∧ p.2.1 = false ∧ p.2.2.1 = false ∧ p.2.2.2 = false) ∨
      (p.1 = 1 ∧ p.2.1 = false ∧ p.2.2.1 = false ∧ p.2.2.2 = true))
    (fun ⟨m, b0, b1, b2⟩ ↦ by fin_cases m <;> revert b0 b1 b2 <;> decide) (by decide) rfl

/-- Cardinality of the Type 8 orbit (`# = 12`). -/
theorem card_fccType8Set : fccType8Set.card = 12 := by
  rw [fccType8Set_def]
  exact card_fccType_of_stab (fun p ↦ permFin3Idx p.1 2 = 2 ∧ p.2.1 = false ∧ p.2.2.1 = false)
    (fun ⟨m, b0, b1, b2⟩ ↦ by fin_cases m <;> revert b0 b1 b2 <;> decide) (by decide) rfl

/-- Cardinality of the Type 9 orbit (`# = 8`). -/
theorem card_fccType9Set : fccType9Set.card = 8 := by
  rw [fccType9Set_def]
  exact card_fccType_of_stab (fun p ↦ p.2.1 = false ∧ p.2.2.1 = false ∧ p.2.2.2 = false)
    (fun ⟨m, b0, b1, b2⟩ ↦ by fin_cases m <;> revert b0 b1 b2 <;> decide) (by decide) rfl

/-- Cardinality of the Type 10 orbit (`# = 24`). -/
theorem card_fccType10Set : fccType10Set.card = 24 := by
  rw [fccType10Set_def]
  exact card_fccType_of_stab (fun p ↦ p.1 = 0 ∧ p.2.1 = false ∧ p.2.2.1 = false)
    (fun ⟨m, b0, b1, b2⟩ ↦ by fin_cases m <;> revert b0 b1 b2 <;> decide) (by decide) rfl

/-- Cardinality of the Type 11 orbit (`# = 24`). -/
theorem card_fccType11Set : fccType11Set.card = 24 := by
  rw [fccType11Set_def]
  exact card_fccType_of_stab
    (fun p ↦ (p.1 = 0 ∧ p.2.1 = false ∧ p.2.2.1 = false ∧ p.2.2.2 = false) ∨
      (p.1 = 1 ∧ p.2.1 = false ∧ p.2.2.1 = false ∧ p.2.2.2 = true))
    (fun ⟨m, b0, b1, b2⟩ ↦ by fin_cases m <;> revert b0 b1 b2 <;> decide) (by decide) rfl

/-- Uniform cardinality theorem for all eleven Table 1 types (`3, 6, 12, 8, 24, 6, 24, 12, 8,
24, 24`). -/
theorem card_fccTypeSet (k : Fin 11) : (fccTypeSet k).card = fccTypeCard k := by
  fin_cases k
  · simpa [fccType1Set_def] using card_fccType1Set
  · simpa [fccType2Set_def] using card_fccType2Set
  · simpa [fccType3Set_def] using card_fccType3Set
  · simpa [fccType4Set_def] using card_fccType4Set
  · simpa [fccType5Set_def] using card_fccType5Set
  · simpa [fccType6Set_def] using card_fccType6Set
  · simpa [fccType7Set_def] using card_fccType7Set
  · simpa [fccType8Set_def] using card_fccType8Set
  · simpa [fccType9Set_def] using card_fccType9Set
  · simpa [fccType10Set_def] using card_fccType10Set
  · simpa [fccType11Set_def] using card_fccType11Set

/-- Total number of minimal Hilbert basis elements across all eleven Table 1 types (`151`). -/
theorem card_fccTable1Set : fccTable1Set.card = 151 := by
  rw [fccTable1Set_def,
    Finset.card_biUnion (fun a _ b _ hab ↦ pairwise_disjoint_fccTypeSet hab)]
  simp_rw [card_fccTypeSet, fccTypeCard_def]
  decide

/-- Number of `{0, 1}`-valued minimal Hilbert basis elements in Types 1–7 and 9 (`91`). -/
theorem card_fccType179Set : fccType179Set.card = 91 := by
  have hU : fccType179Set = ({0, 1, 2, 3, 4, 5, 6, 8} : Finset (Fin 11)).biUnion fccTypeSet := by
    ext w
    simp [mem_fccType179Set_iff]
  rw [hU, Finset.card_biUnion (fun a _ b _ hab ↦ pairwise_disjoint_fccTypeSet hab)]
  simp_rw [card_fccTypeSet, fccTypeCard_def]
  decide

/-! ### Combinatorial Counting Bijections -/

/-- Canonical pairs `(fst, snd)` with `fst < snd` of antipodal diagonal steps `d_{fst} + d_{snd} =
0`. -/
@[ext]
structure AntipodalDiagPair where
  /-- Smaller diagonal step index in the antipodal pair. -/
  fst : Fin 12
  /-- Larger diagonal step index in the antipodal pair. -/
  snd : Fin 12
  /-- Ordering constraint picking a unique representative of the unordered pair. -/
  lt : fst < snd
  /-- The two diagonal steps are negatives of each other. -/
  sum_eq_zero : fccDiagStep fst + fccDiagStep snd = 0
  deriving DecidableEq

instance : Fintype AntipodalDiagPair :=
  Fintype.ofEquiv {p : Fin 12 × Fin 12 // p.1 < p.2 ∧ fccDiagStep p.1 + fccDiagStep p.2 = 0}
    ⟨fun p ↦ ⟨p.1.1, p.1.2, p.2.1, p.2.2⟩, fun x ↦ ⟨(x.fst, x.snd), x.lt, x.sum_eq_zero⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Explicit bijection between `AntipodalDiagPair` and `Fin 6`. -/
def antipodalDiagPairEquiv : AntipodalDiagPair ≃ Fin 6 where
  toFun p :=
    if p.fst = 0 then 0 else if p.fst = 1 then 1 else if p.fst = 4 then 2 else
      if p.fst = 5 then 3 else if p.fst = 8 then 4 else 5
  invFun := ![⟨0, 3, by decide, by decide⟩, ⟨1, 2, by decide, by decide⟩,
    ⟨4, 7, by decide, by decide⟩, ⟨5, 6, by decide, by decide⟩,
    ⟨8, 11, by decide, by decide⟩, ⟨9, 10, by decide, by decide⟩]
  left_inv p := by
    rcases p with ⟨a, b, hlt, hsum⟩
    ext <;> dsimp only <;> fin_cases a <;> fin_cases b <;>
      first | exact absurd hlt (by decide) | exact absurd hsum (by decide) | rfl
  right_inv k := by fin_cases k <;> decide

/-- There are exactly six antipodal diagonal step pairs. -/
theorem card_antipodalDiagPair : Fintype.card AntipodalDiagPair = 6 := by
  rw [Fintype.card_congr antipodalDiagPairEquiv, Fintype.card_fin]

/-- Canonical unordered pairs `(fst, snd)` with `fst < snd` of orthogonal unit cube steps. -/
@[ext]
structure OrthogonalUnitPair where
  /-- Smaller unit cube step index. -/
  fst : Fin 6
  /-- Larger unit cube step index. -/
  snd : Fin 6
  /-- Ordering constraint picking a unique representative of the unordered pair. -/
  lt : fst < snd
  /-- Orthogonality of the two unit cube step vectors. -/
  dot_eq_zero : dotProduct (fccUnitStep fst) (fccUnitStep snd) = 0
  deriving DecidableEq

instance : Fintype OrthogonalUnitPair :=
  Fintype.ofEquiv
    {p : Fin 6 × Fin 6 // p.1 < p.2 ∧ dotProduct (fccUnitStep p.1) (fccUnitStep p.2) = 0}
    ⟨fun p ↦ ⟨p.1.1, p.1.2, p.2.1, p.2.2⟩, fun x ↦ ⟨(x.fst, x.snd), x.lt, x.dot_eq_zero⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- There are exactly twelve unordered pairs of orthogonal unit cube steps. -/
theorem card_orthogonalUnitPair : Fintype.card OrthogonalUnitPair = 12 := by decide

/-- Pairs `(unit, diag)` consisting of a unit cube step and an orthogonal diagonal step. -/
@[ext]
structure OrthogonalUnitDiagPair where
  /-- Unit cube step index. -/
  unit : Fin 6
  /-- Diagonal step index orthogonal to `unit`. -/
  diag : Fin 12
  /-- Orthogonality of the unit step and diagonal step. -/
  dot_eq_zero : dotProduct (fccUnitStep unit) (fccDiagStep diag) = 0
  deriving DecidableEq

instance : Fintype OrthogonalUnitDiagPair :=
  Fintype.ofEquiv {p : Fin 6 × Fin 12 // dotProduct (fccUnitStep p.1) (fccDiagStep p.2) = 0}
    ⟨fun p ↦ ⟨p.1.1, p.1.2, p.2⟩, fun x ↦ ⟨(x.unit, x.diag), x.dot_eq_zero⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩

private def orthoDiagTo (i : Fin 6) (d : Fin 12) : Fin 4 :=
  let c := axisOfUnit i
  ⟨(if fccDiagStep d (nextAxis c) = -1 then 2 else 0) +
    (if fccDiagStep d (nextAxis (nextAxis c)) = -1 then 1 else 0), by split_ifs <;> omega⟩

private def orthoDiagInv (i : Fin 6) (k : Fin 4) : Fin 12 :=
  let c := axisOfUnit i
  diagStepIdx (sVec (nextAxis c) (decide (2 ≤ k.1))
    (nextAxis (nextAxis c)) (decide (k.1 % 2 = 1)))

/-- Explicit bijection `OrthogonalUnitDiagPair ≃ Fin 6 × Fin 4` (`6` unit choices times `4`
orthogonal diagonal choices). -/
def orthogonalUnitDiagPairEquiv : OrthogonalUnitDiagPair ≃ Fin 6 × Fin 4 where
  toFun p := (p.unit, orthoDiagTo p.unit p.diag)
  invFun q := ⟨q.1, orthoDiagInv q.1 q.2, by revert q; decide⟩
  left_inv p := by
    rcases p with ⟨i, d, hd⟩
    exact OrthogonalUnitDiagPair.ext rfl (by revert i d hd; decide)
  right_inv q := by rcases q with ⟨i, k⟩; exact Prod.ext rfl (by revert i k; decide)

/-- There are exactly `24` orthogonal `(unit, diag)` pairs (`6 × 4`). -/
theorem card_orthogonalUnitDiagPair : Fintype.card OrthogonalUnitDiagPair = 24 := by
  rw [Fintype.card_congr orthogonalUnitDiagPairEquiv, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]

/-- Ordered pairs `(fst, snd)` of orthogonal unit cube steps. -/
@[ext]
structure OrderedOrthogonalUnitPair where
  /-- First unit cube step index. -/
  fst : Fin 6
  /-- Second unit cube step index orthogonal to `fst`. -/
  snd : Fin 6
  /-- Orthogonality of the two unit cube step vectors. -/
  dot_eq_zero : dotProduct (fccUnitStep fst) (fccUnitStep snd) = 0
  deriving DecidableEq

instance : Fintype OrderedOrthogonalUnitPair :=
  Fintype.ofEquiv {p : Fin 6 × Fin 6 // dotProduct (fccUnitStep p.1) (fccUnitStep p.2) = 0}
    ⟨fun p ↦ ⟨p.1.1, p.1.2, p.2⟩, fun x ↦ ⟨(x.fst, x.snd), x.dot_eq_zero⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩

private def orderedUnitTo (i j : Fin 6) : Fin 4 :=
  let c₁ := nextAxis (axisOfUnit i)
  ⟨(if axisOfUnit j = c₁ then 0 else 2) + (if signOfUnit j then 1 else 0), by split_ifs <;> omega⟩

private def orderedUnitInv (i : Fin 6) (k : Fin 4) : Fin 6 :=
  let c₁ := nextAxis (axisOfUnit i)
  unitStepIdx (if k.1 < 2 then c₁ else nextAxis c₁) (decide (k.1 % 2 = 1))

/-- Explicit bijection `OrderedOrthogonalUnitPair ≃ Fin 6 × Fin 4`. -/
def orderedOrthogonalUnitPairEquiv : OrderedOrthogonalUnitPair ≃ Fin 6 × Fin 4 where
  toFun p := (p.fst, orderedUnitTo p.fst p.snd)
  invFun q := ⟨q.1, orderedUnitInv q.1 q.2, by revert q; decide⟩
  left_inv p := by
    rcases p with ⟨i, j, h⟩
    exact OrderedOrthogonalUnitPair.ext rfl (by revert i j h; decide)
  right_inv q := by rcases q with ⟨i, k⟩; exact Prod.ext rfl (by revert i k; decide)

/-- There are exactly `24` ordered pairs of orthogonal unit cube steps (`6 × 4`). -/
theorem card_orderedOrthogonalUnitPair : Fintype.card OrderedOrthogonalUnitPair = 24 := by
  rw [Fintype.card_congr orderedOrthogonalUnitPairEquiv, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]

private lemma castAdd_inj : Function.Injective (Fin.castAdd 12 : Fin 6 → Fin 18) :=
  fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)

private lemma natAdd_inj : Function.Injective (Fin.natAdd 6 : Fin 12 → Fin 18) :=
  fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)

private lemma castAdd_eq_castAdd {a b : Fin 6} : Fin.castAdd 12 a = Fin.castAdd 12 b ↔ a = b :=
  castAdd_inj.eq_iff

private lemma axisOfUnit_ne_of_dot_zero {i₁ i₂ : Fin 6}
    (h : dotProduct (fccUnitStep i₁) (fccUnitStep i₂) = 0) : axisOfUnit i₁ ≠ axisOfUnit i₂ := by
  revert i₁ i₂ h; decide

private lemma thirdAxis_nextAxis (c : Fin 3) :
    thirdAxis c (nextAxis c) = nextAxis (nextAxis c) := by
  fin_cases c <;> decide

private noncomputable def mkCubeSymm (c₀ c₁ : Fin 3) (h01 : c₀ ≠ c₁) (b₀ b₁ b₂ : Bool) :
    CubeSymm where
  perm :=
    let c₂ := thirdAxis c₀ c₁
    let f : Fin 3 → Fin 3 := ![c₀, c₁, c₂]
    have ⟨h02, h12⟩ := thirdAxis_ne h01
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨fun i j h ↦ by
      fin_cases i <;> fin_cases j <;>
        dsimp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
      all_goals first
        | rfl | exact absurd h h01 | exact absurd h h02 | exact absurd h h12
        | exact absurd h.symm h01 | exact absurd h.symm h02 | exact absurd h.symm h12, rfl⟩)
  sign c := if c = c₀ then b₀ else if c = c₁ then b₁ else b₂

private lemma mkCubeSymm_perm {c₀ c₁ : Fin 3} (h01 : c₀ ≠ c₁) (b₀ b₁ b₂ : Bool) (k : Fin 3) :
    (mkCubeSymm c₀ c₁ h01 b₀ b₁ b₂).perm k = ![c₀, c₁, thirdAxis c₀ c₁] k := by
  fin_cases k <;> rfl

private lemma mkCubeSymm_sign {c₀ c₁ : Fin 3} (h01 : c₀ ≠ c₁) (b₀ b₁ b₂ : Bool) (k : Fin 3) :
    (mkCubeSymm c₀ c₁ h01 b₀ b₁ b₂).sign (![c₀, c₁, thirdAxis c₀ c₁] k) = ![b₀, b₁, b₂] k := by
  have ⟨h02, h12⟩ := thirdAxis_ne h01
  fin_cases k <;> simp [mkCubeSymm, h01.symm, h02.symm, h12.symm]

private lemma actStepSpace_mkCubeSymm_unit {c₀ c₁ : Fin 3} {h01 : c₀ ≠ c₁} {b₀ b₁ b₂ : Bool}
    (i : Fin 3) (a : Bool) :
    (mkCubeSymm c₀ c₁ h01 b₀ b₁ b₂).actStepSpace
        (Pi.single (Fin.castAdd 12 (unitStepIdx i a)) 1) =
      Pi.single (Fin.castAdd 12 (unitStepIdx (![c₀, c₁, thirdAxis c₀ c₁] i)
        (Bool.xor (![b₀, b₁, b₂] i) a))) 1 := by
  rw [actStepSpace_single_castAdd, unitPerm_unitStepIdx, mkCubeSymm_perm, mkCubeSymm_sign]

private lemma actStepSpace_mkCubeSymm_diag {c₀ c₁ : Fin 3} {h01 : c₀ ≠ c₁} {b₀ b₁ b₂ : Bool}
    {i j : Fin 3} (hij : i ≠ j) (a₁ a₂ : Bool) :
    (mkCubeSymm c₀ c₁ h01 b₀ b₁ b₂).actStepSpace
        (Pi.single (Fin.natAdd 6 (diagStepIdx (sVec i a₁ j a₂))) 1) =
      Pi.single (Fin.natAdd 6 (diagStepIdx (sVec (![c₀, c₁, thirdAxis c₀ c₁] i)
        (Bool.xor (![b₀, b₁, b₂] i) a₁) (![c₀, c₁, thirdAxis c₀ c₁] j)
        (Bool.xor (![b₀, b₁, b₂] j) a₂)))) 1 := by
  rw [actStepSpace_single_natAdd, diagPerm_diagStepIdx _ hij, mkCubeSymm_perm, mkCubeSymm_perm,
    mkCubeSymm_sign, mkCubeSymm_sign]

private lemma unordered_pair_eq_of_vec {α : Type*} [LinearOrder α] {n : ℕ} (f : α → Fin n)
    (hf : Function.Injective f) {a₁ b₁ a₂ b₂ : α} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂)
    {r₁ r₂ : Fin n → ℤ} (hr₁ : r₁ (f a₁) = 0 ∧ r₁ (f b₁) = 0)
    (hr₂ : r₂ (f a₁) = 0 ∧ r₂ (f b₁) = 0)
    (heq : Pi.single (f a₁) (1 : ℤ) + Pi.single (f b₁) 1 + r₁ =
      Pi.single (f a₂) (1 : ℤ) + Pi.single (f b₂) 1 + r₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hne1 := ne_of_lt h₁; have v1 := congrFun heq (f a₁); have v2 := congrFun heq (f b₁)
  simp only [Pi.add_apply, Pi.single_apply, hf.eq_iff, hr₁.1, hr₁.2, hr₂.1, hr₂.2,
    add_zero] at v1 v2
  have ha : a₂ = a₁ ∨ b₂ = a₁ := by
    by_contra h; push Not at h; simp [↓reduceIte, hne1, h.1.symm, h.2.symm] at v1
  have hb : a₂ = b₁ ∨ b₂ = b₁ := by
    by_contra h; push Not at h; simp [↓reduceIte, hne1.symm, h.1.symm, h.2.symm] at v2
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact (hne1 rfl).elim
  · exact ⟨rfl, rfl⟩
  · exact (lt_asymm h₁ h₂).elim
  · exact (hne1 rfl).elim

private lemma castAdd_pair_eq {u₁ v₁ u₂ v₂ : Fin 6} (h₁ : u₁ < v₁) (h₂ : u₂ < v₂)
    {r₁ r₂ : Fin 18 → ℤ} (hr₁ : ∀ u : Fin 6, r₁ (Fin.castAdd 12 u) = 0)
    (hr₂ : ∀ u : Fin 6, r₂ (Fin.castAdd 12 u) = 0)
    (heq : Pi.single (Fin.castAdd 12 u₁) (1 : ℤ) + Pi.single (Fin.castAdd 12 v₁) 1 + r₁ =
      Pi.single (Fin.castAdd 12 u₂) (1 : ℤ) + Pi.single (Fin.castAdd 12 v₂) 1 + r₂) :
    u₁ = u₂ ∧ v₁ = v₂ :=
  unordered_pair_eq_of_vec (Fin.castAdd 12) castAdd_inj h₁ h₂ ⟨hr₁ u₁, hr₁ v₁⟩
    ⟨hr₂ u₁, hr₂ v₁⟩ heq

private lemma castAdd_coeff_inj {i₁ i₂ : Fin 6} {r₁ r₂ : Fin 18 → ℤ}
    (hr₁ : r₁ (Fin.castAdd 12 i₁) = 0) (hr₂ : r₂ (Fin.castAdd 12 i₁) = 0)
    (heq : Pi.single (Fin.castAdd 12 i₁) (1 : ℤ) + r₁ =
      Pi.single (Fin.castAdd 12 i₂) (1 : ℤ) + r₂) : i₁ = i₂ := by
  have hv := congrFun heq (Fin.castAdd 12 i₁)
  simp only [Pi.add_apply, Pi.single_apply, castAdd_eq_castAdd, ↓reduceIte, hr₁, hr₂,
    add_zero] at hv
  by_contra hne; simp [hne] at hv

private noncomputable def equivOfInjCard {α β : Type*} [Fintype α] [Fintype β] (φ : α → β)
    (hinj : Function.Injective φ) (hcard : Fintype.card α = Fintype.card β) : α ≃ β :=
  Equiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, hcard⟩)

/-- Explicit counting bijection for Type 1 (`Fin 3 ≃ fccType1Set`): the three opposite pairs of
unit cube steps along the three coordinate axes. -/
noncomputable def type1CountingEquiv : Fin 3 ≃ ↥fccType1Set :=
  let φ : Fin 3 → ↥fccType1Set := fun c ↦
    ⟨Pi.single (Fin.castAdd 12 (unitStepIdx c false)) 1 +
      Pi.single (Fin.castAdd 12 (unitStepIdx c true)) 1, by
      rw [fccType1Set_def, mem_fccTypeSet_iff]
      refine ⟨mkCubeSymm c (nextAxis c) (by fin_cases c <;> decide) false false false, ?_⟩
      rw [fccTypeExample_0_eq, CubeSymm.actStepSpace_add, actStepSpace_mkCubeSymm_unit,
        actStepSpace_mkCubeSymm_unit]; rfl⟩
  equivOfInjCard φ (fun c₁ c₂ h ↦ by
    have hv := congrFun (congrArg Subtype.val h) (Fin.castAdd 12 (unitStepIdx c₁ false))
    dsimp [φ] at hv; simp only [Pi.single_apply] at hv
    fin_cases c₁ <;> fin_cases c₂ <;> simp [unitStepIdx] at hv ⊢)
    (by rw [Fintype.card_fin, Fintype.card_coe, card_fccType1Set])

/-- Explicit counting bijection for Type 2 (`AntipodalDiagPair ≃ fccType2Set`): the six pairs of
opposite diagonal steps. -/
noncomputable def type2CountingEquiv : AntipodalDiagPair ≃ ↥fccType2Set :=
  let φ : AntipodalDiagPair → ↥fccType2Set := fun p ↦
    ⟨Pi.single (Fin.natAdd 6 p.fst) 1 + Pi.single (Fin.natAdd 6 p.snd) 1, by
      rw [fccType2Set_def, mem_fccTypeSet_iff]
      obtain ⟨g, hg⟩ := CubeSymm.exists_diagPerm_zero p.fst
      refine ⟨g, ?_⟩
      have hg3 : g.diagPerm 3 = p.snd := by
        rw [diagPerm_eq_iff, show fccDiagStep 3 = -fccDiagStep 0 from by decide,
          g.actGrid_neg, ← g.fccDiagStep_diagPerm, hg]
        exact (eq_neg_of_add_eq_zero_right p.sum_eq_zero).symm
      rw [fccTypeExample_1_eq, g.actStepSpace_add, actStepSpace_single_natAdd,
        actStepSpace_single_natAdd, hg, hg3]⟩
  equivOfInjCard φ (fun p₁ p₂ h ↦ by
    have heq := congrArg Subtype.val h; dsimp [φ] at heq
    rw [← add_zero (Pi.single (Fin.natAdd 6 p₁.fst) 1 + Pi.single (Fin.natAdd 6 p₁.snd) 1),
      ← add_zero (Pi.single (Fin.natAdd 6 p₂.fst) 1 + Pi.single (Fin.natAdd 6 p₂.snd) 1)] at heq
    have ⟨hf, hs⟩ := unordered_pair_eq_of_vec (Fin.natAdd 6) natAdd_inj p₁.lt p₂.lt
      ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ heq
    exact AntipodalDiagPair.ext hf hs)
    (by rw [card_antipodalDiagPair, Fintype.card_coe, card_fccType2Set])

private def type3Vec (i : Fin 6) (flag : Bool) : Fin 18 → ℤ :=
  let c := axisOfUnit i; let b := signOfUnit i
  let c' := if flag then nextAxis c else nextAxis (nextAxis c)
  Pi.single (Fin.castAdd 12 i) 1 +
    (Pi.single (Fin.natAdd 6 (diagStepIdx (sVec c (!b) c' false))) 1 +
    Pi.single (Fin.natAdd 6 (diagStepIdx (sVec c (!b) c' true))) 1)

private lemma type3_flag_inj (i : Fin 6) (f₁ f₂ : Bool) (h : type3Vec i f₁ = type3Vec i f₂) :
    f₁ = f₂ := by
  have hv := congrFun h (Fin.natAdd 6 (diagStepIdx (sVec (axisOfUnit i) (!signOfUnit i)
    (if f₁ then nextAxis (axisOfUnit i) else nextAxis (nextAxis (axisOfUnit i))) false)))
  clear h; revert i f₁ f₂ hv; decide

/-- Explicit counting bijection for Type 3 (`Fin 6 × Bool ≃ fccType3Set`): choosing one of the six
unit cube edges and one of its two adjacent faces to return via two diagonal steps. -/
noncomputable def type3CountingEquiv : (Fin 6 × Bool) ≃ ↥fccType3Set :=
  let φ : Fin 6 × Bool → ↥fccType3Set := fun ⟨i, flag⟩ ↦ ⟨type3Vec i flag, by
    rw [fccType3Set_def, mem_fccTypeSet_iff]
    let c := axisOfUnit i; let b := signOfUnit i
    let c' := if flag then nextAxis c else nextAxis (nextAxis c)
    refine ⟨mkCubeSymm c c' (by fin_cases i <;> cases flag <;> decide) b false false, ?_⟩
    rw [fccTypeExample_2_eq, CubeSymm.actStepSpace_add, CubeSymm.actStepSpace_add,
      actStepSpace_mkCubeSymm_unit, actStepSpace_mkCubeSymm_diag (by decide),
      actStepSpace_mkCubeSymm_diag (by decide)]
    dsimp only [c, b, c']; simp [type3Vec, unitStepIdx_axis_sign, add_assoc]⟩
  equivOfInjCard φ (fun ⟨i₁, f₁⟩ ⟨i₂, f₂⟩ h ↦ by
    have heq : type3Vec i₁ f₁ = type3Vec i₂ f₂ := congrArg Subtype.val h
    have hi : i₁ = i₂ := by
      rw [type3Vec, type3Vec] at heq
      exact castAdd_coeff_inj (by simp [castAdd_ne_natAdd]) (by simp [castAdd_ne_natAdd]) heq
    subst hi; congr 1; exact type3_flag_inj i₁ f₁ f₂ heq)
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      Fintype.card_coe, card_fccType3Set])

private noncomputable def cornerCountingEquiv {S : Finset (Fin 18 → ℤ)} {k : Fin 11}
    (hS : S = fccTypeSet k) (hcard : S.card = 8)
    (hinj : ∀ g : CubeSymm, g.perm = 1 → g.actStepSpace (fccTypeExample k) = fccTypeExample k →
      ∀ c : Fin 3, g.sign c = false) : (Fin 3 → Bool) ≃ ↥S :=
  let φ : (Fin 3 → Bool) → ↥S := fun s ↦
    ⟨(⟨1, s⟩ : CubeSymm).actStepSpace (fccTypeExample k),
      by rw [hS, mem_fccTypeSet_iff]; exact ⟨⟨1, s⟩, rfl⟩⟩
  equivOfInjCard φ (fun s₁ s₂ h ↦ by
    have hval := congrArg Subtype.val h; dsimp [φ] at hval
    have hst : ((⟨1, s₁⟩ : CubeSymm)⁻¹ * ⟨1, s₂⟩).actStepSpace (fccTypeExample k) =
        fccTypeExample k := by
      rw [CubeSymm.mul_actStepSpace, ← hval, ← CubeSymm.mul_actStepSpace,
        inv_mul_cancel, CubeSymm.one_actStepSpace]
    have hs := hinj _ (by change (1⁻¹ * 1 : Equiv.Perm (Fin 3)) = 1; simp) hst
    ext c; have hc := hs c; change Bool.xor (s₁ c) (s₂ c) = false at hc
    cases h1 : s₁ c <;> cases h2 : s₂ c <;> simp [h1, h2] at hc ⊢)
    (by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Fintype.card_coe, hcard]; decide)

private lemma type4_stab_id (b₀ b₁ b₂ : Bool)
    (h0 : DiagFix 3 1 b₀ b₁ b₂ 0) (h6 : DiagFix 3 1 b₀ b₁ b₂ 6) :
    b₀ = false ∧ b₁ = false ∧ b₂ = false := by
  revert b₀ b₁ b₂ h0 h6; decide

/-- Explicit counting bijection for Type 4 (`(Fin 3 → Bool) ≃ fccType4Set`): the eight cube
corners. -/
noncomputable def type4CountingEquiv : (Fin 3 → Bool) ≃ ↥fccType4Set :=
  cornerCountingEquiv fccType4Set_def card_fccType4Set (fun g hp h c ↦ by
    have ⟨b0, b1, b2⟩ := type4_stab_id (g.sign 0) (g.sign 1) (g.sign 2)
      (by simpa only [hp] using stab_diag_actGrid h 0)
      (by simpa only [hp] using stab_diag_actGrid h 6)
    fin_cases c <;> simp [b0, b1, b2])

private def type5Vec (unit : Fin 6) (diag : Fin 12) : Fin 18 → ℤ :=
  let c := axisOfUnit unit; let b := signOfUnit unit
  let c₁ := nextAxis c; let c₂ := nextAxis c₁
  let b₁ := decide (fccDiagStep diag c₁ = -1); let b₂ := decide (fccDiagStep diag c₂ = -1)
  Pi.single (Fin.castAdd 12 unit) 1 + (Pi.single (Fin.natAdd 6 diag) 1 +
    Pi.single (Fin.natAdd 6 (diagStepIdx (sVec c (!b) c₁ (!b₁)))) 1 +
    Pi.single (Fin.natAdd 6 (diagStepIdx (sVec c (!b) c₂ (!b₂)))) 1)

private lemma type5_diag_eq (i : Fin 6) (d : Fin 12)
    (hd : dotProduct (fccUnitStep i) (fccDiagStep d) = 0) :
    diagStepIdx (sVec (nextAxis (axisOfUnit i))
      (decide (fccDiagStep d (nextAxis (axisOfUnit i)) = -1))
      (nextAxis (nextAxis (axisOfUnit i)))
      (decide (fccDiagStep d (nextAxis (nextAxis (axisOfUnit i))) = -1))) = d := by
  revert i d hd; decide

private lemma type5_diag_inj (i : Fin 6) (d₁ d₂ : Fin 12)
    (hd₁ : dotProduct (fccUnitStep i) (fccDiagStep d₁) = 0) (h : type5Vec i d₁ = type5Vec i d₂) :
    d₁ = d₂ := by
  have hv := congrFun h (Fin.natAdd 6 d₁); clear h; revert i d₁ d₂ hd₁ hv; decide

/-- Explicit counting bijection for Type 5 (`OrthogonalUnitDiagPair ≃ fccType5Set`): choosing a
unit cube vector and an orthogonal diagonal step uniquely determines the two returning diagonal
steps. -/
noncomputable def type5CountingEquiv : OrthogonalUnitDiagPair ≃ ↥fccType5Set :=
  let φ : OrthogonalUnitDiagPair → ↥fccType5Set := fun ⟨unit, diag, hd⟩ ↦
    ⟨type5Vec unit diag, by
      rw [fccType5Set_def, mem_fccTypeSet_iff]
      let c := axisOfUnit unit; let b := signOfUnit unit
      let c₁ := nextAxis c; let c₂ := nextAxis c₁
      let b₁ := decide (fccDiagStep diag c₁ = -1); let b₂ := decide (fccDiagStep diag c₂ = -1)
      refine ⟨mkCubeSymm c c₁ (by fin_cases unit <;> decide) b b₁ b₂, ?_⟩
      have hdj : diagStepIdx (sVec c₁ b₁ c₂ b₂) = diag := type5_diag_eq unit diag hd
      rw [fccTypeExample_4_eq, CubeSymm.actStepSpace_add, CubeSymm.actStepSpace_add,
        CubeSymm.actStepSpace_add, actStepSpace_mkCubeSymm_unit,
        actStepSpace_mkCubeSymm_diag (by decide), actStepSpace_mkCubeSymm_diag (by decide),
        actStepSpace_mkCubeSymm_diag (by decide)]
      dsimp only [c, b, c₁, c₂] at hdj ⊢
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, thirdAxis_nextAxis,
        Bool.xor_false, Bool.xor_true, hdj, unitStepIdx_axis_sign]
      dsimp only [b₁, b₂]; rw [type5Vec]; abel⟩
  equivOfInjCard φ (fun ⟨i₁, d₁, hd₁⟩ ⟨i₂, d₂, hd₂⟩ h ↦ by
    have heq : type5Vec i₁ d₁ = type5Vec i₂ d₂ := congrArg Subtype.val h
    have hi : i₁ = i₂ := by
      rw [type5Vec, type5Vec] at heq
      exact castAdd_coeff_inj (by simp [castAdd_ne_natAdd]) (by simp [castAdd_ne_natAdd]) heq
    subst hi; congr 1; exact type5_diag_inj i₁ d₁ d₂ hd₁ heq)
    (by rw [card_orthogonalUnitDiagPair, Fintype.card_coe, card_fccType5Set])

private def type6Vec (i : Fin 6) : Fin 18 → ℤ :=
  let c := axisOfUnit i; let b := signOfUnit i; let c₁ := nextAxis c; let c₂ := nextAxis c₁
  Pi.single (Fin.natAdd 6 (diagStepIdx (sVec c b c₁ false))) 1 +
    Pi.single (Fin.natAdd 6 (diagStepIdx (sVec c b c₁ true))) 1 +
    Pi.single (Fin.natAdd 6 (diagStepIdx (sVec c (!b) c₂ false))) 1 +
    Pi.single (Fin.natAdd 6 (diagStepIdx (sVec c (!b) c₂ true))) 1

private lemma type6_inj_aux (i₁ i₂ : Fin 6) (h : type6Vec i₁ = type6Vec i₂) : i₁ = i₂ := by
  have hv₁ := congrFun h (Fin.natAdd 6 (diagStepIdx (sVec (axisOfUnit i₁) (signOfUnit i₁)
    (nextAxis (axisOfUnit i₁)) false)))
  have hv₂ := congrFun h (Fin.natAdd 6 (diagStepIdx (sVec (axisOfUnit i₁) (signOfUnit i₁)
    (nextAxis (axisOfUnit i₁)) true)))
  clear h; revert i₁ i₂ hv₁ hv₂; decide

/-- Explicit counting bijection for Type 6 (`Fin 6 ≃ fccType6Set`): choosing one of the six
directed edges, expressing `+a_i` on one adjacent face and `-a_i` on the other. -/
noncomputable def type6CountingEquiv : Fin 6 ≃ ↥fccType6Set :=
  let φ : Fin 6 → ↥fccType6Set := fun i ↦ ⟨type6Vec i, by
    rw [fccType6Set_def, mem_fccTypeSet_iff]
    let c := axisOfUnit i; let b := signOfUnit i
    refine ⟨mkCubeSymm c (nextAxis c) (by fin_cases i <;> decide) b false false, ?_⟩
    rw [fccTypeExample_5_eq, CubeSymm.actStepSpace_add, CubeSymm.actStepSpace_add,
      CubeSymm.actStepSpace_add, actStepSpace_mkCubeSymm_diag (by decide),
      actStepSpace_mkCubeSymm_diag (by decide), actStepSpace_mkCubeSymm_diag (by decide),
      actStepSpace_mkCubeSymm_diag (by decide)]
    dsimp only [c, b]; simp [type6Vec, thirdAxis_nextAxis]⟩
  equivOfInjCard φ (fun i₁ i₂ h ↦ type6_inj_aux i₁ i₂ (congrArg Subtype.val h))
    (by rw [Fintype.card_fin, Fintype.card_coe, card_fccType6Set])

private def type7Vec (u₁ u₂ : Fin 6) (flag : Bool) : Fin 18 → ℤ :=
  let c₁ := axisOfUnit u₁; let c₂ := axisOfUnit u₂; let c₃ := thirdAxis c₁ c₂
  let b₁ := signOfUnit u₁; let b₂ := signOfUnit u₂
  Pi.single (Fin.castAdd 12 u₁) 1 + Pi.single (Fin.castAdd 12 u₂) 1 +
    (Pi.single (Fin.natAdd 6 (diagStepIdx (sVec c₁ (!b₁) c₂ (!b₂)))) 1 +
    Pi.single (Fin.natAdd 6 (diagStepIdx (sVec c₁ (!b₁) c₃ flag))) 1 +
    Pi.single (Fin.natAdd 6 (diagStepIdx (sVec c₂ (!b₂) c₃ (!flag)))) 1)

private lemma type7_flag_inj (u₁ u₂ : Fin 6) (f₁ f₂ : Bool)
    (h12 : dotProduct (fccUnitStep u₁) (fccUnitStep u₂) = 0)
    (h : type7Vec u₁ u₂ f₁ = type7Vec u₁ u₂ f₂) : f₁ = f₂ := by
  have hv := congrFun h (Fin.natAdd 6 (diagStepIdx (sVec (axisOfUnit u₁) (!signOfUnit u₁)
    (thirdAxis (axisOfUnit u₁) (axisOfUnit u₂)) f₁)))
  clear h; revert u₁ u₂ f₁ f₂ h12 hv; decide

/-- Explicit counting bijection for Type 7 (`OrthogonalUnitPair × Bool ≃ fccType7Set`). -/
noncomputable def type7CountingEquiv : (OrthogonalUnitPair × Bool) ≃ ↥fccType7Set :=
  let φ : OrthogonalUnitPair × Bool → ↥fccType7Set := fun ⟨p, flag⟩ ↦
    ⟨type7Vec p.fst p.snd flag, by
    rw [fccType7Set_def, mem_fccTypeSet_iff]
    refine ⟨mkCubeSymm (axisOfUnit p.fst) (axisOfUnit p.snd)
      (axisOfUnit_ne_of_dot_zero p.dot_eq_zero) (!signOfUnit p.fst) (!signOfUnit p.snd) flag, ?_⟩
    rw [fccTypeExample_6_eq, CubeSymm.actStepSpace_add, CubeSymm.actStepSpace_add,
      CubeSymm.actStepSpace_add, CubeSymm.actStepSpace_add, actStepSpace_mkCubeSymm_unit,
      actStepSpace_mkCubeSymm_unit, actStepSpace_mkCubeSymm_diag (by decide),
      actStepSpace_mkCubeSymm_diag (by decide), actStepSpace_mkCubeSymm_diag (by decide)]
    simp [type7Vec, unitStepIdx_axis_sign]⟩
  equivOfInjCard φ (fun ⟨p₁, f₁⟩ ⟨p₂, f₂⟩ h ↦ by
    have heq : type7Vec p₁.fst p₁.snd f₁ = type7Vec p₂.fst p₂.snd f₂ := congrArg Subtype.val h
    have hp : p₁ = p₂ := by
      rw [type7Vec, type7Vec] at heq
      have ⟨hf, hs⟩ := castAdd_pair_eq p₁.lt p₂.lt
        (fun _ ↦ by simp [castAdd_ne_natAdd]) (fun _ ↦ by simp [castAdd_ne_natAdd]) heq
      exact OrthogonalUnitPair.ext hf hs
    subst hp; congr 1; exact type7_flag_inj p₁.fst p₁.snd f₁ f₂ p₁.dot_eq_zero heq)
    (by rw [Fintype.card_prod, card_orthogonalUnitPair, Fintype.card_bool,
      Fintype.card_coe, card_fccType7Set])

private def type8Vec (u₁ u₂ : Fin 6) : Fin 18 → ℤ :=
  let c₁ := axisOfUnit u₁; let c₂ := axisOfUnit u₂
  let b₁ := signOfUnit u₁; let b₂ := signOfUnit u₂
  Pi.single (Fin.castAdd 12 u₁) 1 + Pi.single (Fin.castAdd 12 u₂) 1 +
    (2 : ℤ) • Pi.single (Fin.natAdd 6 (diagStepIdx (sVec c₁ (!b₁) c₂ (!b₂)))) 1

/-- Explicit counting bijection for Type 8 (`OrthogonalUnitPair ≃ fccType8Set`). -/
noncomputable def type8CountingEquiv : OrthogonalUnitPair ≃ ↥fccType8Set :=
  let φ : OrthogonalUnitPair → ↥fccType8Set := fun p ↦ ⟨type8Vec p.fst p.snd, by
    rw [fccType8Set_def, mem_fccTypeSet_iff]
    refine ⟨mkCubeSymm (axisOfUnit p.fst) (axisOfUnit p.snd)
      (axisOfUnit_ne_of_dot_zero p.dot_eq_zero) (!signOfUnit p.fst) (!signOfUnit p.snd) false, ?_⟩
    rw [fccTypeExample_7_eq, CubeSymm.actStepSpace_add, CubeSymm.actStepSpace_add,
      CubeSymm.actStepSpace_smul, actStepSpace_mkCubeSymm_unit, actStepSpace_mkCubeSymm_unit,
      actStepSpace_mkCubeSymm_diag (by decide)]
    simp [type8Vec, unitStepIdx_axis_sign]⟩
  equivOfInjCard φ (fun p₁ p₂ h ↦ by
    have heq : type8Vec p₁.fst p₁.snd = type8Vec p₂.fst p₂.snd := congrArg Subtype.val h
    rw [type8Vec, type8Vec] at heq
    have ⟨hf, hs⟩ := castAdd_pair_eq p₁.lt p₂.lt
      (fun _ ↦ by simp [castAdd_ne_natAdd]) (fun _ ↦ by simp [castAdd_ne_natAdd]) heq
    exact OrthogonalUnitPair.ext hf hs)
    (by rw [card_orthogonalUnitPair, Fintype.card_coe, card_fccType8Set])

private lemma type9_stab_id (b₀ b₁ b₂ : Bool)
    (h0 : UnitFix 8 1 b₀ b₁ b₂ 0) (h1 : UnitFix 8 1 b₀ b₁ b₂ 1)
    (h2 : UnitFix 8 1 b₀ b₁ b₂ 2) : b₀ = false ∧ b₁ = false ∧ b₂ = false := by
  revert b₀ b₁ b₂ h0 h1 h2; decide

/-- Explicit counting bijection for Type 9 (`(Fin 3 → Bool) ≃ fccType9Set`): choosing one of the
eight cube corners via three orthogonal unit steps. -/
noncomputable def type9CountingEquiv : (Fin 3 → Bool) ≃ ↥fccType9Set :=
  cornerCountingEquiv fccType9Set_def card_fccType9Set (fun g hp h c ↦ by
    have ⟨b0, b1, b2⟩ := type9_stab_id (g.sign 0) (g.sign 1) (g.sign 2)
      (by simpa only [hp] using stab_unit_actGrid h 0)
      (by simpa only [hp] using stab_unit_actGrid h 1)
      (by simpa only [hp] using stab_unit_actGrid h 2)
    fin_cases c <;> simp [b0, b1, b2])

private def type10Vec (u₁ u₂ : Fin 6) : Fin 18 → ℤ :=
  let c₁ := axisOfUnit u₁; let c₂ := axisOfUnit u₂; let c₃ := thirdAxis c₁ c₂
  let b₁ := signOfUnit u₁; let b₂ := signOfUnit u₂
  Pi.single (Fin.castAdd 12 u₁) 1 +
    ((2 : ℤ) • Pi.single (Fin.natAdd 6 (diagStepIdx (sVec c₁ (!b₁) c₂ (!b₂)))) 1 +
    Pi.single (Fin.natAdd 6 (diagStepIdx (sVec c₂ b₂ c₃ false))) 1 +
    Pi.single (Fin.natAdd 6 (diagStepIdx (sVec c₂ b₂ c₃ true))) 1)

private lemma type10_snd_inj (a₁ a₂ b₂ : Fin 6)
    (ha : dotProduct (fccUnitStep a₁) (fccUnitStep a₂) = 0)
    (hb : dotProduct (fccUnitStep a₁) (fccUnitStep b₂) = 0)
    (h : type10Vec a₁ a₂ = type10Vec a₁ b₂) : a₂ = b₂ := by
  have hv := congrFun h (Fin.natAdd 6 (diagStepIdx (sVec (axisOfUnit a₁) (!signOfUnit a₁)
    (axisOfUnit a₂) (!signOfUnit a₂))))
  clear h; revert a₁ a₂ b₂ ha hb hv; decide

/-- Explicit counting bijection for Type 10 (`OrderedOrthogonalUnitPair ≃ fccType10Set`). -/
noncomputable def type10CountingEquiv : OrderedOrthogonalUnitPair ≃ ↥fccType10Set :=
  let φ : OrderedOrthogonalUnitPair → ↥fccType10Set := fun p ↦ ⟨type10Vec p.fst p.snd, by
    rw [fccType10Set_def, mem_fccTypeSet_iff]
    refine ⟨mkCubeSymm (axisOfUnit p.fst) (axisOfUnit p.snd)
      (axisOfUnit_ne_of_dot_zero p.dot_eq_zero) (signOfUnit p.fst) (!signOfUnit p.snd) false, ?_⟩
    rw [fccTypeExample_9_eq, CubeSymm.actStepSpace_add, CubeSymm.actStepSpace_add,
      CubeSymm.actStepSpace_add, CubeSymm.actStepSpace_smul, actStepSpace_mkCubeSymm_unit,
      actStepSpace_mkCubeSymm_diag (by decide), actStepSpace_mkCubeSymm_diag (by decide),
      actStepSpace_mkCubeSymm_diag (by decide)]
    simp [type10Vec, unitStepIdx_axis_sign, add_assoc]⟩
  equivOfInjCard φ (fun ⟨a₁, a₂, ha⟩ ⟨b₁, b₂, hb⟩ h ↦ by
    have heq : type10Vec a₁ a₂ = type10Vec b₁ b₂ := congrArg Subtype.val h
    have hfst : a₁ = b₁ := by
      rw [type10Vec, type10Vec] at heq
      exact castAdd_coeff_inj (by simp [castAdd_ne_natAdd]) (by simp [castAdd_ne_natAdd]) heq
    subst hfst; congr 1; exact type10_snd_inj a₁ a₂ b₂ ha hb heq)
    (by rw [card_orderedOrthogonalUnitPair, Fintype.card_coe, card_fccType10Set])

private def type11Vec (u₁ u₂ : Fin 6) (flag : Bool) : Fin 18 → ℤ :=
  let c₁ := axisOfUnit u₁; let c₂ := axisOfUnit u₂; let c₃ := thirdAxis c₁ c₂
  let b₁ := signOfUnit u₁; let b₂ := signOfUnit u₂
  Pi.single (Fin.castAdd 12 u₁) 1 + Pi.single (Fin.castAdd 12 u₂) 1 +
    ((2 : ℤ) • Pi.single (Fin.natAdd 6 (diagStepIdx (sVec c₁ (!b₁) c₃ flag))) 1 +
    (2 : ℤ) • Pi.single (Fin.natAdd 6 (diagStepIdx (sVec c₂ (!b₂) c₃ (!flag)))) 1)

private lemma type11_flag_inj (u₁ u₂ : Fin 6) (f₁ f₂ : Bool)
    (h12 : dotProduct (fccUnitStep u₁) (fccUnitStep u₂) = 0)
    (h : type11Vec u₁ u₂ f₁ = type11Vec u₁ u₂ f₂) : f₁ = f₂ := by
  have hv := congrFun h (Fin.natAdd 6 (diagStepIdx (sVec (axisOfUnit u₁) (!signOfUnit u₁)
    (thirdAxis (axisOfUnit u₁) (axisOfUnit u₂)) f₁)))
  clear h; revert u₁ u₂ f₁ f₂ h12 hv; decide

/-- Explicit counting bijection for Type 11 (`OrthogonalUnitPair × Bool ≃ fccType11Set`). -/
noncomputable def type11CountingEquiv : (OrthogonalUnitPair × Bool) ≃ ↥fccType11Set :=
  let φ : OrthogonalUnitPair × Bool → ↥fccType11Set := fun ⟨p, flag⟩ ↦
    ⟨type11Vec p.fst p.snd flag, by
      rw [fccType11Set_def, mem_fccTypeSet_iff]
      refine ⟨mkCubeSymm (axisOfUnit p.fst) (axisOfUnit p.snd)
        (axisOfUnit_ne_of_dot_zero p.dot_eq_zero) (signOfUnit p.fst) (signOfUnit p.snd) flag, ?_⟩
      rw [fccTypeExample_10_eq, CubeSymm.actStepSpace_add, CubeSymm.actStepSpace_add,
        CubeSymm.actStepSpace_add, CubeSymm.actStepSpace_smul, CubeSymm.actStepSpace_smul,
        actStepSpace_mkCubeSymm_unit, actStepSpace_mkCubeSymm_unit,
        actStepSpace_mkCubeSymm_diag (by decide), actStepSpace_mkCubeSymm_diag (by decide)]
      simp [type11Vec, unitStepIdx_axis_sign]⟩
  equivOfInjCard φ (fun ⟨p₁, f₁⟩ ⟨p₂, f₂⟩ h ↦ by
    have heq : type11Vec p₁.fst p₁.snd f₁ = type11Vec p₂.fst p₂.snd f₂ := congrArg Subtype.val h
    have hp : p₁ = p₂ := by
      rw [type11Vec, type11Vec] at heq
      have ⟨hf, hs⟩ := castAdd_pair_eq p₁.lt p₂.lt
        (fun _ ↦ by simp [castAdd_ne_natAdd]) (fun _ ↦ by simp [castAdd_ne_natAdd]) heq
      exact OrthogonalUnitPair.ext hf hs
    subst hp; congr 1; exact type11_flag_inj p₁.fst p₁.snd f₁ f₂ p₁.dot_eq_zero heq)
    (by rw [Fintype.card_prod, card_orthogonalUnitPair, Fintype.card_bool,
      Fintype.card_coe, card_fccType11Set])

end Papers.arxiv_2507_16464
