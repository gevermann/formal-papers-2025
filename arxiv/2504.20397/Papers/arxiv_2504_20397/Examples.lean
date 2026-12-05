module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Stokes, "On DR-semigroups satisfying
   the ample conditions", arXiv:2504.20397, https://arxiv.org/abs/2504.20397. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Closure
public import Mathlib.Order.UpperLower.Closure
public import Mathlib.Data.PFun
public import Papers.arxiv_2504_20397.AmpleConditions

/-!
# Examples of Partial Categories and Ample DR-Semigroups

Concrete examples from Sections 1.1 and 3.1–3.2 of Tim Stokes,
*On DR-semigroups satisfying the ample conditions* (`arXiv:2504.20397`):

1. Bounded-length quiver paths on a quiver with a loop (in particular, a 1-vertex 1-loop quiver)
   fail to be categories for every bound `n ≥ 1`.
2. Power sets equipped with intersection and a `ClosureOperator` form ample DR-semigroups that need
   not satisfy the congruence conditions.
3. Strongly order-preserving partial functions `P_SO(X)` on a preordered set `X`, with domain and
   range given by identity restrictions to down-set closures, form an ample DR-semigroup (including
   Proposition 3.1) containing the power-set closure DR-semigroup and likewise failing the
   congruence conditions in general.

## Main declarations

- `PartialCategory.not_isCategory_saturated_boundedQuiverPaths_of_loop`,
  `PartialCategory.singleLoopQuiver`,
  `PartialCategory.not_isCategory_saturated_boundedQuiverPaths_singleLoop`.
- `closureDRSemigroup`, `closureDRSemigroup_mul`, `closureDRSemigroup_dom`,
  `closureDRSemigroup_ran`, `closureDRSemigroup_mem_projections_iff`,
  `isAmple_closureDRSemigroup`, `exists_closureDRSemigroup_not_isDRCSemigroup`.
- `lowerClosureOp`, `lowerClosureOp_apply`, `mem_lowerClosureOp_iff`, `lowerClosureOp_empty`,
  `lowerClosureOp_union`.
- `IsStrongOrderPres`, `isStrongOrderPres_iff_asSubtype`, `isStrongOrderPres_comp`,
  `isStrongOrderPres_res_id`, `injOn_of_isStrongOrderPres`,
  `injective_asSubtype_of_isStrongOrderPres`.
- `StrongOrderPresPFun`, `StrongOrderPresPFun.instDRSemigroup`,
  `StrongOrderPresPFun.projectionsCommute`, `StrongOrderPresPFun.isLeftAmple`,
  `StrongOrderPresPFun.isRightAmple`, `StrongOrderPresPFun.isAmple`.
- `closureEmbedDRHom`, `closureEmbedDRHom_injective`,
  `exists_strongOrderPresPFun_not_isDRCSemigroup`.

## Source correspondence

- `DRampleRev.tex` Section 1.1 (L107):
  - Bounded-length quiver paths non-category witness:
    `PartialCategory.not_isCategory_saturated_boundedQuiverPaths_of_loop`,
    `PartialCategory.not_isCategory_saturated_boundedQuiverPaths_singleLoop`.
- `DRampleRev.tex` Section 3.1 (L263–266):
  - Closure operators on sets: `closureDRSemigroup`, `isAmple_closureDRSemigroup`,
    `exists_closureDRSemigroup_not_isDRCSemigroup`.
- `DRampleRev.tex` Section 3.2 (L267–291):
  - Down-set closure operator: `lowerClosureOp`, `lowerClosureOp_empty`, `lowerClosureOp_union`.
  - Strongly order-preserving partial functions `P_SO(X)`: `IsStrongOrderPres`,
    `injOn_of_isStrongOrderPres`, `StrongOrderPresPFun`,
    `StrongOrderPresPFun.projectionsCommute`, `StrongOrderPresPFun.isLeftAmple`.
  - Proposition 3.1: `StrongOrderPresPFun.isRightAmple`, `StrongOrderPresPFun.isAmple`.
  - Copy of the power-set example and failure of congruence conditions: `closureEmbedDRHom`,
    `closureEmbedDRHom_injective`, `exists_strongOrderPresPFun_not_isDRCSemigroup`.
-/

public section

namespace Papers.arxiv_2504_20397

universe u v

/-! ### Bounded-Length Quiver Paths Non-Category Witness (Section 1.1) -/

namespace PartialCategory

private def loopPath {V : Type u} [Quiver.{v} V] {a : V} (e : a ⟶ a) :
    ℕ → Quiver.Path a a
  | 0 => Quiver.Path.nil
  | k + 1 => (loopPath e k).cons e

private lemma loopPath_length {V : Type u} [Quiver.{v} V] {a : V} (e : a ⟶ a) (k : ℕ) :
    (loopPath e k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [loopPath, ih]

/-- If a quiver `V` has a loop `e : a ⟶ a`, then for every `n ≥ 1`, the partial category of
paths of length at most `n` is not a category: composing a length-`n` loop with a length-`1`
loop has matching range/domain `(a, a, nil)` yet leaves `boundedQuiverPaths V n`. -/
theorem not_isCategory_saturated_boundedQuiverPaths_of_loop {V : Type u} [Quiver.{v} V]
    {a : V} (e : a ⟶ a) {n : ℕ} (hn : 1 ≤ n) :
    ¬ ((quiverPathCategory V).saturatedPartialCategory
        (isSaturated_boundedQuiverPaths V n)).IsCategory := by
  intro hcat
  let P := (quiverPathCategory V).saturatedPartialCategory (isSaturated_boundedQuiverPaths V n)
  let p : boundedQuiverPaths V n :=
    ⟨⟨a, a, loopPath e n⟩, by rw [mem_boundedQuiverPaths_iff, loopPath_length]⟩
  let q : boundedQuiverPaths V n :=
    ⟨⟨a, a, loopPath e 1⟩, by rw [mem_boundedQuiverPaths_iff, loopPath_length]; exact hn⟩
  have hqcomp : (quiverPathCategory V).comp? p.1 q.1 =
      some ⟨a, a, (loopPath e n).comp (loopPath e 1)⟩ :=
    quiverPathCategory_comp?_eq_some_iff.mpr ⟨a, a, a, loopPath e n, loopPath e 1, rfl, rfl, rfl⟩
  have hrd' : (quiverPathCategory V).ran p.1 = (quiverPathCategory V).dom q.1 :=
    (quiverPathCategory V).ran_eq_dom_of_comp
      ((PartialSemigroup.comp_iff_isSome (quiverPathCategory V).toPartialSemigroup).mp
        (PartialSemigroup.comp_of_comp?_eq_some
          (P := (quiverPathCategory V).toPartialSemigroup) hqcomp))
  have hrd : P.ran p = P.dom q := by
    apply Subtype.ext
    rw [saturatedPartialCategory_ran, saturatedPartialCategory_dom]
    exact hrd'
  have hcomp : P.Comp p q := ((isCategory_iff P).mp hcat p q).mpr hrd
  rcases (PartialSemigroup.comp_iff_exists P.toPartialSemigroup).mp hcomp with ⟨r, hr⟩
  have hq : (quiverPathCategory V).comp? p.1 q.1 = some r.1 :=
    (saturatedPartialCategory_comp?_eq_some_iff (isSaturated_boundedQuiverPaths V n)).mp hr
  have hr_eq : r.1 = ⟨a, a, (loopPath e n).comp (loopPath e 1)⟩ :=
    Option.some.inj (hq.symm.trans hqcomp)
  have hlen : r.1.2.2.length ≤ n := mem_boundedQuiverPaths_iff.mp r.2
  rw [hr_eq] at hlen
  dsimp only at hlen
  rw [Quiver.Path.length_comp, loopPath_length, loopPath_length] at hlen
  omega

/-- A 1-vertex quiver (`Unit`) with a single loop edge, exposed as a plain definition rather than
an instance on `Unit`. -/
@[instance_reducible]
def singleLoopQuiver : Quiver.{0} Unit := ⟨fun _ _ ↦ Unit⟩

/-- For every `n ≥ 1`, the bounded-length paths of length at most `n` in the 1-vertex, 1-loop
quiver do not form a category. -/
theorem not_isCategory_saturated_boundedQuiverPaths_singleLoop :
    ∀ n ≥ 1, ¬ ((@quiverPathCategory Unit singleLoopQuiver).saturatedPartialCategory
      (@isSaturated_boundedQuiverPaths Unit singleLoopQuiver n)).IsCategory :=
  fun n hn ↦ @not_isCategory_saturated_boundedQuiverPaths_of_loop Unit singleLoopQuiver
    () Unit.unit n hn

/-- If a quiver `V` has a loop `e : a ⟶ a`, then for every `n ≥ 1`,
`boundedQuiverPathPartialCategory V n` is not a category. -/
theorem not_isCategory_boundedQuiverPathPartialCategory_of_loop {V : Type u} [Quiver.{v} V]
    {a : V} (e : a ⟶ a) {n : ℕ} (hn : 1 ≤ n) :
    ¬ (boundedQuiverPathPartialCategory V n).IsCategory := by
  rw [boundedQuiverPathPartialCategory_def]
  exact not_isCategory_saturated_boundedQuiverPaths_of_loop e hn

/-- For every `n ≥ 1`, `boundedQuiverPathPartialCategory` on the 1-vertex, 1-loop quiver is not
a category. -/
theorem not_isCategory_boundedQuiverPathPartialCategory_singleLoop :
    ∀ n ≥ 1, ¬ (@boundedQuiverPathPartialCategory Unit singleLoopQuiver n).IsCategory := by
  intro n hn
  rw [boundedQuiverPathPartialCategory_def]
  exact not_isCategory_saturated_boundedQuiverPaths_singleLoop n hn

end PartialCategory

/-! ### Closure Operators on Sets (Section 3.1) -/

/-- The DR-semigroup `(Set X, ∩, c, c)` determined by a closure operator `c` on subsets of `X`.
Declared `@[instance_reducible]` rather than a global `instance` on `Set X`. -/
@[instance_reducible]
def closureDRSemigroup (X : Type u) (c : ClosureOperator (Set X)) : DRSemigroup (Set X) where
  mul A B := A ∩ B
  mul_assoc := Set.inter_assoc
  dom A := c A
  ran A := c A
  dom_mul A := Set.inter_eq_right.mpr (c.le_closure A)
  mul_ran A := Set.inter_eq_left.mpr (c.le_closure A)
  ran_dom A := c.idempotent A
  dom_ran A := c.idempotent A
  dom_mul_dom_mul _ _ := Set.inter_eq_right.mpr (c.monotone Set.inter_subset_left)
  dom_mul_mul_dom _ _ := Set.inter_eq_left.mpr (c.monotone Set.inter_subset_left)
  ran_mul_ran_mul _ _ := Set.inter_eq_right.mpr (c.monotone Set.inter_subset_right)
  ran_mul_mul_ran _ _ := Set.inter_eq_left.mpr (c.monotone Set.inter_subset_right)

lemma closureDRSemigroup_mul (X : Type u) (c : ClosureOperator (Set X)) (A B : Set X) :
    @HMul.hMul (Set X) (Set X) (Set X)
      (@instHMul (Set X) (@Semigroup.toMul (Set X) (closureDRSemigroup X c).toSemigroup))
      A B = A ∩ B := by
  rfl

lemma closureDRSemigroup_dom (X : Type u) (c : ClosureOperator (Set X)) (A : Set X) :
    @DRSemigroup.dom (Set X) (closureDRSemigroup X c) A = c A := by
  rfl

lemma closureDRSemigroup_ran (X : Type u) (c : ClosureOperator (Set X)) (A : Set X) :
    @DRSemigroup.ran (Set X) (closureDRSemigroup X c) A = c A := by
  rfl

lemma closureDRSemigroup_mem_projections_iff {X : Type u} (c : ClosureOperator (Set X))
    {e : Set X} :
    e ∈ @DRSemigroup.projections (Set X) (closureDRSemigroup X c) ↔ c.IsClosed e := by
  rw [@DRSemigroup.mem_projections_iff (Set X) (closureDRSemigroup X c)]
  constructor
  · rintro ⟨A, hA⟩
    rw [closureDRSemigroup_dom] at hA
    rw [← hA]
    exact c.isClosed_closure A
  · intro he
    exact ⟨e, he.closure_eq⟩

lemma closureDRSemigroup_mem_projections_iff_closure_eq {X : Type u}
    (c : ClosureOperator (Set X)) {e : Set X} :
    e ∈ @DRSemigroup.projections (Set X) (closureDRSemigroup X c) ↔ c e = e :=
  (closureDRSemigroup_mem_projections_iff c).trans c.isClosed_iff

/-- Every closure-operator DR-semigroup `(Set X, ∩, c, c)` satisfies the ample conditions. -/
theorem isAmple_closureDRSemigroup (X : Type u) (c : ClosureOperator (Set X)) :
    @DRSemigroup.IsAmple (Set X) (closureDRSemigroup X c) := by
  let _ := closureDRSemigroup X c
  rw [DRSemigroup.isAmple_iff, DRSemigroup.isLeftAmple_iff, DRSemigroup.isRightAmple_iff]
  refine ⟨?_, ?_⟩
  · intro A e he
    have hce : c e = e := (closureDRSemigroup_mem_projections_iff_closure_eq c).mp he
    have hsub : c (A ∩ e) ⊆ e := (c.monotone Set.inter_subset_right).trans hce.le
    simp only [closureDRSemigroup_mul, closureDRSemigroup_dom]
    ext y
    exact ⟨fun ⟨hyA, hye⟩ ↦ ⟨c.le_closure _ ⟨hyA, hye⟩, hyA⟩,
      fun ⟨hyc, hyA⟩ ↦ ⟨hyA, hsub hyc⟩⟩
  · intro A e he
    have hce : c e = e := (closureDRSemigroup_mem_projections_iff_closure_eq c).mp he
    have hsub : c (e ∩ A) ⊆ e := (c.monotone Set.inter_subset_left).trans hce.le
    simp only [closureDRSemigroup_mul, closureDRSemigroup_ran]
    ext y
    exact ⟨fun ⟨hye, hyA⟩ ↦ ⟨hyA, c.le_closure _ ⟨hye, hyA⟩⟩,
      fun ⟨hyA, hyc⟩ ↦ ⟨hsub hyc, hyA⟩⟩

/-! ### Down-Set Closure Operator (Section 3.2) -/

/-- The down-set closure operator `C(T) = {y ∈ X | ∃ x ∈ T, y ≤ x}` on subsets of a preordered
set `(X, ≤)`, constructed via `lowerClosure` and its Galois insertion. -/
def lowerClosureOp (X : Type u) [Preorder X] : ClosureOperator (Set X) where
  __ := (gc_lowerClosure_coe (α := X)).closureOperator
  IsClosed := IsLowerSet
  isClosed_iff := lowerClosure_eq.symm

lemma lowerClosureOp_def (X : Type u) [Preorder X] (s : Set X) :
    lowerClosureOp X s = (lowerClosure s : Set X) := by
  rfl

lemma lowerClosureOp_apply (X : Type u) [Preorder X] (s : Set X) :
    lowerClosureOp X s = (lowerClosure s : Set X) := by
  rfl

@[simp, grind =]
lemma lowerClosureOp_isClosed_iff {X : Type u} [Preorder X] {s : Set X} :
    (lowerClosureOp X).IsClosed s ↔ IsLowerSet s := by
  rfl

@[simp, grind =]
lemma mem_lowerClosureOp_iff {X : Type u} [Preorder X] {s : Set X} {y : X} :
    y ∈ lowerClosureOp X s ↔ ∃ x ∈ s, y ≤ x := by
  rw [lowerClosureOp_apply]
  simp

@[simp, grind =]
lemma lowerClosureOp_empty (X : Type u) [Preorder X] :
    lowerClosureOp X ∅ = ∅ := by
  simp [lowerClosureOp_apply]

@[simp, grind =]
lemma lowerClosureOp_union (X : Type u) [Preorder X] (s t : Set X) :
    lowerClosureOp X (s ∪ t) = lowerClosureOp X s ∪ lowerClosureOp X t := by
  simp [lowerClosureOp_apply, LowerSet.coe_sup]

/-- On `Bool` (`false < true`) equipped with down-set closure, `closureDRSemigroup` fails the
congruence conditions: `{false} ∩ {true} = ∅` whereas `{false} ∩ C({true}) = {false}`. -/
theorem not_isDRCSemigroup_closureDRSemigroup_bool :
    ¬ @DRSemigroup.IsDRCSemigroup (Set Bool) (closureDRSemigroup Bool (lowerClosureOp Bool)) := by
  let _ := closureDRSemigroup Bool (lowerClosureOp Bool)
  intro hdrc
  have h := (DRSemigroup.isDRCSemigroup_iff.mp hdrc).1 ({false} : Set Bool) ({true} : Set Bool)
  have hlhs : false ∈ DRSemigroup.dom (({false} : Set Bool) * ({true} : Set Bool)) := by
    rw [h]
    refine (lowerClosureOp Bool).le_closure _ ⟨rfl, ?_⟩
    exact mem_lowerClosureOp_iff.mpr ⟨true, rfl, by decide⟩
  simp only [closureDRSemigroup_dom, closureDRSemigroup_mul] at hlhs
  have hempty : ({false} : Set Bool) ∩ {true} = ∅ := by ext b; cases b <;> simp
  rw [hempty, lowerClosureOp_empty] at hlhs
  exact hlhs

/-- There exist a nonempty set `X` and a closure operator `c` on `Set X` such that
`closureDRSemigroup X c` does not satisfy the congruence conditions. -/
theorem exists_closureDRSemigroup_not_isDRCSemigroup :
    ∃ (X : Type) (c : ClosureOperator (Set X)),
      Nonempty X ∧ ¬ @DRSemigroup.IsDRCSemigroup (Set X) (closureDRSemigroup X c) :=
  ⟨Bool, lowerClosureOp Bool, ⟨false⟩, not_isDRCSemigroup_closureDRSemigroup_bool⟩

/-! ### Strongly Order-Preserving Partial Functions `P_SO(X)` (Section 3.2) -/

private lemma pfun_mem_comp_iff {X : Type u} (g f : X →. X) (x z : X) :
    z ∈ PFun.comp g f x ↔ ∃ y, y ∈ f x ∧ z ∈ g y := by
  change z ∈ Part.bind (f x) g ↔ _
  exact Part.mem_bind_iff

/-- A partial function `f : X →. X` on a preordered set `(X, ≤)` is *strongly order-preserving*
if `x ≤ y ↔ f(x) ≤ f(y)` whenever `f(x)` and `f(y)` are both defined. -/
def IsStrongOrderPres {X : Type u} [Preorder X] (f : X →. X) : Prop :=
  ∀ ⦃x y fx fy : X⦄, fx ∈ f x → fy ∈ f y → (x ≤ y ↔ fx ≤ fy)

lemma isStrongOrderPres_def {X : Type u} [Preorder X] (f : X →. X) :
    IsStrongOrderPres f = (∀ ⦃x y fx fy : X⦄, fx ∈ f x → fy ∈ f y → (x ≤ y ↔ fx ≤ fy)) := by
  rfl

@[simp, grind =]
lemma isStrongOrderPres_iff {X : Type u} [Preorder X] {f : X →. X} :
    IsStrongOrderPres f ↔ ∀ ⦃x y fx fy : X⦄, fx ∈ f x → fy ∈ f y → (x ≤ y ↔ fx ≤ fy) := by
  rfl

/-- Characterization of `IsStrongOrderPres f` via `f.asSubtype : f.Dom → X`. -/
theorem isStrongOrderPres_iff_asSubtype {X : Type u} [Preorder X] {f : X →. X} :
    IsStrongOrderPres f ↔ ∀ x y : f.Dom, x ≤ y ↔ f.asSubtype x ≤ f.asSubtype y := by
  constructor
  · intro hf x y
    exact hf (Part.get_mem x.2) (Part.get_mem y.2)
  · intro h x y fx fy hfx hfy
    have hx : x ∈ f.Dom := (PFun.mem_dom f x).mpr ⟨fx, hfx⟩
    have hy : y ∈ f.Dom := (PFun.mem_dom f y).mpr ⟨fy, hfy⟩
    have hfx_eq : f.asSubtype ⟨x, hx⟩ = fx := PFun.asSubtype_eq_of_mem hfx hx
    have hfy_eq : f.asSubtype ⟨y, hy⟩ = fy := PFun.asSubtype_eq_of_mem hfy hy
    simpa [hfx_eq, hfy_eq] using h ⟨x, hx⟩ ⟨y, hy⟩

/-- Strongly order-preserving partial functions are closed under composition. -/
theorem isStrongOrderPres_comp {X : Type u} [Preorder X] {f g : X →. X}
    (hf : IsStrongOrderPres f) (hg : IsStrongOrderPres g) :
    IsStrongOrderPres (PFun.comp g f) := by
  intro x y zx zy hzx hzy
  rw [pfun_mem_comp_iff] at hzx hzy
  rcases hzx with ⟨fx, hfx, hgfx⟩
  rcases hzy with ⟨fy, hfy, hgfy⟩
  exact (hf hfx hfy).trans (hg hgfx hgfy)

/-- Every restriction of the identity map to a subset `T ⊆ X` is strongly order-preserving. -/
theorem isStrongOrderPres_res_id {X : Type u} [Preorder X] (T : Set X) :
    IsStrongOrderPres (PFun.res id T) := by
  intro x y fx fy hfx hfy
  rw [PFun.mem_res] at hfx hfy
  rw [← hfx.2, ← hfy.2]
  rfl

/-- When `(X, ≤)` is a partial order, every strongly order-preserving partial function on `X` is
injective on its domain. -/
theorem injOn_of_isStrongOrderPres {X : Type u} [PartialOrder X] {f : X →. X}
    (hf : IsStrongOrderPres f) : ∀ ⦃x y z : X⦄, z ∈ f x → z ∈ f y → x = y := by
  intro x y z hzx hzy
  exact le_antisymm ((hf hzx hzy).mpr le_rfl) ((hf hzy hzx).mpr le_rfl)

/-- When `(X, ≤)` is a partial order, `f.asSubtype` is injective for every strongly
order-preserving partial function `f`. -/
theorem injective_asSubtype_of_isStrongOrderPres {X : Type u} [PartialOrder X] {f : X →. X}
    (hf : IsStrongOrderPres f) : Function.Injective f.asSubtype := by
  intro x y hxy
  have hx : f.asSubtype x ∈ f x.1 := Part.get_mem x.2
  have hy : f.asSubtype x ∈ f y.1 := hxy ▸ Part.get_mem y.2
  exact Subtype.ext (injOn_of_isStrongOrderPres hf hx hy)

private lemma pfun_res_id_dom (X : Type u) (T : Set X) : (PFun.res id T).Dom = T := by
  ext x
  simp [PFun.mem_dom, PFun.mem_res]

private lemma pfun_res_id_ran (X : Type u) (T : Set X) : (PFun.res id T).ran = T := by
  ext y
  simp only [PFun.ran, Set.mem_ofPred_eq, PFun.mem_res, id_eq]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ ⟨y, hy, rfl⟩⟩

private lemma pfun_res_id_comp_res_id (X : Type u) (A B : Set X) :
    PFun.comp (PFun.res id B) (PFun.res id A) = PFun.res id (A ∩ B) := by
  ext x y
  rw [pfun_mem_comp_iff]
  simp only [PFun.mem_res, id_eq, Set.mem_inter_iff]
  constructor
  · rintro ⟨z, ⟨hxA, rfl⟩, hzB, rfl⟩
    exact ⟨⟨hxA, hzB⟩, rfl⟩
  · rintro ⟨⟨hxA, hxB⟩, rfl⟩
    exact ⟨x, ⟨hxA, rfl⟩, ⟨hxB, rfl⟩⟩

/-- The DR-semigroup `P_SO(X)` of strongly order-preserving partial functions on a preordered
set `(X, ≤)`. -/
@[ext] structure StrongOrderPresPFun (X : Type u) [Preorder X] where
  /-- Underlying partial function on `X`. -/
  toPFun : X →. X
  /-- Strong order-preservation property `x ≤ y ↔ f(x) ≤ f(y)`. -/
  isStrongOrderPres : IsStrongOrderPres toPFun

namespace StrongOrderPresPFun

lemma ext_mem {X : Type u} [Preorder X] {f g : StrongOrderPresPFun X}
    (h : ∀ x y : X, y ∈ f.toPFun x ↔ y ∈ g.toPFun x) : f = g :=
  StrongOrderPresPFun.ext (PFun.ext h)

private lemma dom_comp_subset {X : Type u} (f g : X →. X) :
    (PFun.comp g f).Dom ⊆ f.Dom := by
  rw [PFun.dom_comp]
  exact f.preimage_subset_dom g.Dom

private lemma ran_comp_subset {X : Type u} (f g : X →. X) :
    (PFun.comp g f).ran ⊆ g.ran := by
  rintro z ⟨x, hzx⟩
  rw [pfun_mem_comp_iff] at hzx
  rcases hzx with ⟨y, _, hzy⟩
  exact ⟨y, hzy⟩

/-- The canonical DR-semigroup structure on `P_SO(X)` with diagrammatic composition
`(f * g)(x) = g(f(x))` and `D(f) = id|_{C(dom f)}`, `R(f) = id|_{C(im f)}`. -/
instance instDRSemigroup (X : Type u) [Preorder X] : DRSemigroup (StrongOrderPresPFun X) where
  mul f g :=
    ⟨PFun.comp g.toPFun f.toPFun, isStrongOrderPres_comp f.isStrongOrderPres g.isStrongOrderPres⟩
  mul_assoc f g h := by
    apply StrongOrderPresPFun.ext
    exact (PFun.comp_assoc h.toPFun g.toPFun f.toPFun).symm
  dom f := ⟨PFun.res id (lowerClosureOp X f.toPFun.Dom), isStrongOrderPres_res_id _⟩
  ran f := ⟨PFun.res id (lowerClosureOp X f.toPFun.ran), isStrongOrderPres_res_id _⟩
  dom_mul f := by
    apply ext_mem
    intro x y
    change y ∈ PFun.comp f.toPFun (PFun.res id (lowerClosureOp X f.toPFun.Dom)) x ↔
      y ∈ f.toPFun x
    rw [pfun_mem_comp_iff]
    simp only [PFun.mem_res, id_eq]
    constructor
    · rintro ⟨z, ⟨_, rfl⟩, hyz⟩
      exact hyz
    · intro hyx
      refine ⟨x, ⟨(lowerClosureOp X).le_closure _ ?_, rfl⟩, hyx⟩
      exact (PFun.mem_dom f.toPFun x).mpr ⟨y, hyx⟩
  mul_ran f := by
    apply ext_mem
    intro x y
    change y ∈ PFun.comp (PFun.res id (lowerClosureOp X f.toPFun.ran)) f.toPFun x ↔
      y ∈ f.toPFun x
    rw [pfun_mem_comp_iff]
    simp only [PFun.mem_res, id_eq]
    constructor
    · rintro ⟨z, hzx, _, rfl⟩
      exact hzx
    · intro hyx
      exact ⟨y, hyx, (lowerClosureOp X).le_closure _ ⟨x, hyx⟩, rfl⟩
  ran_dom f := by
    apply StrongOrderPresPFun.ext
    change PFun.res id (lowerClosureOp X (PFun.res id (lowerClosureOp X f.toPFun.Dom)).ran) =
      PFun.res id (lowerClosureOp X f.toPFun.Dom)
    rw [pfun_res_id_ran, (lowerClosureOp X).idempotent]
  dom_ran f := by
    apply StrongOrderPresPFun.ext
    change PFun.res id (lowerClosureOp X (PFun.res id (lowerClosureOp X f.toPFun.ran)).Dom) =
      PFun.res id (lowerClosureOp X f.toPFun.ran)
    rw [pfun_res_id_dom, (lowerClosureOp X).idempotent]
  dom_mul_dom_mul f g := by
    apply StrongOrderPresPFun.ext
    change PFun.comp (PFun.res id (lowerClosureOp X (PFun.comp g.toPFun f.toPFun).Dom))
        (PFun.res id (lowerClosureOp X f.toPFun.Dom)) =
      PFun.res id (lowerClosureOp X (PFun.comp g.toPFun f.toPFun).Dom)
    rw [pfun_res_id_comp_res_id, Set.inter_eq_right.mpr
      ((lowerClosureOp X).monotone (dom_comp_subset f.toPFun g.toPFun))]
  dom_mul_mul_dom f g := by
    apply StrongOrderPresPFun.ext
    change PFun.comp (PFun.res id (lowerClosureOp X f.toPFun.Dom))
        (PFun.res id (lowerClosureOp X (PFun.comp g.toPFun f.toPFun).Dom)) =
      PFun.res id (lowerClosureOp X (PFun.comp g.toPFun f.toPFun).Dom)
    rw [pfun_res_id_comp_res_id, Set.inter_eq_left.mpr
      ((lowerClosureOp X).monotone (dom_comp_subset f.toPFun g.toPFun))]
  ran_mul_ran_mul f g := by
    apply StrongOrderPresPFun.ext
    change PFun.comp (PFun.res id (lowerClosureOp X (PFun.comp g.toPFun f.toPFun).ran))
        (PFun.res id (lowerClosureOp X g.toPFun.ran)) =
      PFun.res id (lowerClosureOp X (PFun.comp g.toPFun f.toPFun).ran)
    rw [pfun_res_id_comp_res_id, Set.inter_eq_right.mpr
      ((lowerClosureOp X).monotone (ran_comp_subset f.toPFun g.toPFun))]
  ran_mul_mul_ran f g := by
    apply StrongOrderPresPFun.ext
    change PFun.comp (PFun.res id (lowerClosureOp X g.toPFun.ran))
        (PFun.res id (lowerClosureOp X (PFun.comp g.toPFun f.toPFun).ran)) =
      PFun.res id (lowerClosureOp X (PFun.comp g.toPFun f.toPFun).ran)
    rw [pfun_res_id_comp_res_id, Set.inter_eq_left.mpr
      ((lowerClosureOp X).monotone (ran_comp_subset f.toPFun g.toPFun))]

section API

variable {X : Type u} [Preorder X]

@[simp, grind =]
lemma mul_toPFun (f g : StrongOrderPresPFun X) :
    (f * g).toPFun = PFun.comp g.toPFun f.toPFun := by
  rfl

@[simp, grind =]
lemma dom_toPFun (f : StrongOrderPresPFun X) :
    (DRSemigroup.dom f).toPFun = PFun.res id (lowerClosureOp X f.toPFun.Dom) := by
  rfl

@[simp, grind =]
lemma ran_toPFun (f : StrongOrderPresPFun X) :
    (DRSemigroup.ran f).toPFun = PFun.res id (lowerClosureOp X f.toPFun.ran) := by
  rfl

lemma mem_projections_iff {e : StrongOrderPresPFun X} :
    e ∈ DRSemigroup.projections (StrongOrderPresPFun X) ↔
      ∃ T : Set X, IsLowerSet T ∧ e.toPFun = PFun.res id T := by
  rw [DRSemigroup.mem_projections_iff]
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨lowerClosureOp X f.toPFun.Dom, ?_, dom_toPFun f⟩
    rw [← lowerClosureOp_isClosed_iff]
    exact (lowerClosureOp X).isClosed_closure _
  · rintro ⟨T, hT, he⟩
    refine ⟨⟨PFun.res id T, isStrongOrderPres_res_id T⟩, ?_⟩
    apply StrongOrderPresPFun.ext
    rw [dom_toPFun, he, pfun_res_id_dom,
      (lowerClosureOp_isClosed_iff.mpr hT).closure_eq]

end API

/-- Projections in `P_SO(X)` commute: `e * f = f * e` for all `e, f ∈ D(P_SO(X))`. -/
theorem projectionsCommute (X : Type u) [Preorder X] :
    DRSemigroup.ProjectionsCommute (StrongOrderPresPFun X) := by
  rw [DRSemigroup.projectionsCommute_iff]
  rintro e he f hf
  rcases mem_projections_iff.mp he with ⟨E, _, hE⟩
  rcases mem_projections_iff.mp hf with ⟨F, _, hF⟩
  apply StrongOrderPresPFun.ext
  rw [mul_toPFun, mul_toPFun, hE, hF, pfun_res_id_comp_res_id, pfun_res_id_comp_res_id,
    Set.inter_comm]

/-- `P_SO(X)` is translucent (`se = D(se)s`), i.e., satisfies the left ample condition. -/
theorem isLeftAmple (X : Type u) [Preorder X] :
    DRSemigroup.IsLeftAmple (StrongOrderPresPFun X) := by
  rw [DRSemigroup.isLeftAmple_iff]
  intro s e he
  rcases mem_projections_iff.mp he with ⟨E, hE, he_eq⟩
  apply ext_mem
  intro x z
  rw [mul_toPFun, mul_toPFun, dom_toPFun, mul_toPFun, he_eq]
  rw [pfun_mem_comp_iff, pfun_mem_comp_iff]
  simp only [PFun.mem_res, id_eq]
  constructor
  · rintro ⟨y, hys, hyE, rfl⟩
    refine ⟨x, ⟨(lowerClosureOp X).le_closure _ ?_, rfl⟩, hys⟩
    rw [PFun.mem_dom]
    refine ⟨y, ?_⟩
    rw [pfun_mem_comp_iff]
    exact ⟨y, hys, by simp [PFun.mem_res, hyE]⟩
  · rintro ⟨w, ⟨hxcl, rfl⟩, hzx⟩
    rcases mem_lowerClosureOp_iff.mp hxcl with ⟨x₁, hx₁, hxx₁⟩
    rcases (PFun.mem_dom _ x₁).mp hx₁ with ⟨z₁, hz₁⟩
    rw [pfun_mem_comp_iff] at hz₁
    rcases hz₁ with ⟨y₁, hy₁s, hy₁⟩
    rw [PFun.mem_res] at hy₁
    have hz_le : z ≤ y₁ := (s.isStrongOrderPres hzx hy₁s).mp hxx₁
    exact ⟨z, hzx, hE hz_le hy₁.1, rfl⟩

/-- `P_SO(X)` satisfies the right ample condition (`es = s R(es)`). -/
theorem isRightAmple (X : Type u) [Preorder X] :
    DRSemigroup.IsRightAmple (StrongOrderPresPFun X) := by
  rw [DRSemigroup.isRightAmple_iff]
  intro s e he
  rcases mem_projections_iff.mp he with ⟨E, hE, he_eq⟩
  apply ext_mem
  intro x z
  rw [mul_toPFun, mul_toPFun, ran_toPFun, mul_toPFun, he_eq]
  rw [pfun_mem_comp_iff, pfun_mem_comp_iff]
  simp only [PFun.mem_res, id_eq]
  constructor
  · rintro ⟨y, ⟨hxE, rfl⟩, hzy⟩
    refine ⟨z, hzy, (lowerClosureOp X).le_closure _ ?_, rfl⟩
    refine ⟨x, ?_⟩
    rw [pfun_mem_comp_iff]
    exact ⟨x, by simp [PFun.mem_res, hxE], hzy⟩
  · rintro ⟨w, hws, ⟨hzcl, rfl⟩⟩
    rcases mem_lowerClosureOp_iff.mp hzcl with ⟨y, hyran, hwy⟩
    rcases hyran with ⟨x₁, hx₁⟩
    rw [pfun_mem_comp_iff] at hx₁
    rcases hx₁ with ⟨u, hu, hyu⟩
    rw [PFun.mem_res] at hu
    rcases hu with ⟨hx₁E, rfl⟩
    have hxx₁ : x ≤ x₁ := (s.isStrongOrderPres hws hyu).mpr hwy
    exact ⟨x, ⟨hE hxx₁ hx₁E, rfl⟩, hws⟩

/-- `P_SO(X)` satisfies the ample conditions on any preordered set `(X, ≤)`. -/
theorem isAmple (X : Type u) [Preorder X] :
    DRSemigroup.IsAmple (StrongOrderPresPFun X) :=
  DRSemigroup.isAmple_iff.mpr ⟨isLeftAmple X, isRightAmple X⟩

end StrongOrderPresPFun

/-! ### Power-Set Copy Inside `P_SO(X)` and Failure of Congruence Conditions -/

/-- Canonical embedding `T ↦ id|_T` of the closure DR-semigroup `(Set X, ∩, lowerClosureOp X)`
into `P_SO(X)`. -/
def closureEmbedDRHom (X : Type u) [Preorder X] :
    @DRHom (Set X) (StrongOrderPresPFun X) (closureDRSemigroup X (lowerClosureOp X))
      (StrongOrderPresPFun.instDRSemigroup X) :=
  let _ := closureDRSemigroup X (lowerClosureOp X)
  { toFun := fun T ↦ ⟨PFun.res id T, isStrongOrderPres_res_id T⟩
    map_mul' := fun A B ↦ by
      apply StrongOrderPresPFun.ext
      change PFun.res id (A ∩ B) = PFun.comp (PFun.res id B) (PFun.res id A)
      exact (pfun_res_id_comp_res_id X A B).symm
    map_dom' := fun T ↦ by
      apply StrongOrderPresPFun.ext
      change PFun.res id (lowerClosureOp X T) =
        PFun.res id (lowerClosureOp X (PFun.res id T).Dom)
      rw [pfun_res_id_dom]
    map_ran' := fun T ↦ by
      apply StrongOrderPresPFun.ext
      change PFun.res id (lowerClosureOp X T) =
        PFun.res id (lowerClosureOp X (PFun.res id T).ran)
      rw [pfun_res_id_ran] }

@[simp, grind =]
lemma closureEmbedDRHom_apply (X : Type u) [Preorder X] (T : Set X) :
    (closureEmbedDRHom X T).toPFun = PFun.res id T := by
  rfl

/-- The DR-homomorphism `closureEmbedDRHom X` is injective. -/
theorem closureEmbedDRHom_injective (X : Type u) [Preorder X] :
    Function.Injective (closureEmbedDRHom X) := by
  intro A B hAB
  have hp : PFun.res id A = PFun.res id B := by
    have h := congrArg StrongOrderPresPFun.toPFun hAB
    simpa [closureEmbedDRHom_apply] using h
  ext x
  have hx := congrArg (fun f : X →. X ↦ x ∈ f x) hp
  simpa [PFun.mem_res] using hx

/-- `P_SO(Bool)` does not satisfy the congruence conditions since it contains an isomorphic copy
of `(Set Bool, ∩, lowerClosureOp Bool)`. -/
theorem not_isDRCSemigroup_strongOrderPresPFun_bool :
    ¬ DRSemigroup.IsDRCSemigroup (StrongOrderPresPFun Bool) := by
  let _ := closureDRSemigroup Bool (lowerClosureOp Bool)
  intro hdrc
  apply not_isDRCSemigroup_closureDRSemigroup_bool
  rw [DRSemigroup.isDRCSemigroup_iff]
  have hdrc' := DRSemigroup.isDRCSemigroup_iff.mp hdrc
  refine ⟨?_, ?_⟩
  · intro A B
    apply closureEmbedDRHom_injective Bool
    calc
      closureEmbedDRHom Bool (DRSemigroup.dom (A * B))
          = DRSemigroup.dom (closureEmbedDRHom Bool A * closureEmbedDRHom Bool B) := by
            rw [DRHom.map_dom, DRHom.map_mul]
      _ = DRSemigroup.dom (closureEmbedDRHom Bool A *
            DRSemigroup.dom (closureEmbedDRHom Bool B)) :=
          hdrc'.1 _ _
      _ = closureEmbedDRHom Bool (DRSemigroup.dom (A * DRSemigroup.dom B)) := by
            rw [← DRHom.map_dom, ← DRHom.map_mul, ← DRHom.map_dom]
  · intro A B
    apply closureEmbedDRHom_injective Bool
    calc
      closureEmbedDRHom Bool (DRSemigroup.ran (A * B))
          = DRSemigroup.ran (closureEmbedDRHom Bool A * closureEmbedDRHom Bool B) := by
            rw [DRHom.map_ran, DRHom.map_mul]
      _ = DRSemigroup.ran (DRSemigroup.ran (closureEmbedDRHom Bool A) *
            closureEmbedDRHom Bool B) :=
          hdrc'.2 _ _
      _ = closureEmbedDRHom Bool (DRSemigroup.ran (DRSemigroup.ran A * B)) := by
            rw [← DRHom.map_ran, ← DRHom.map_mul, ← DRHom.map_ran]

/-- There exists a nonempty preordered set `X` for which `P_SO(X)` does not satisfy the
congruence conditions. -/
theorem exists_strongOrderPresPFun_not_isDRCSemigroup :
    ∃ (X : Type) (_ : Preorder X),
      Nonempty X ∧ ¬ DRSemigroup.IsDRCSemigroup (StrongOrderPresPFun X) :=
  ⟨Bool, inferInstance, ⟨false⟩, not_isDRCSemigroup_strongOrderPresPFun_bool⟩

end Papers.arxiv_2504_20397
