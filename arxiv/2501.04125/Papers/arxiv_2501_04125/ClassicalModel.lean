module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vadim K. Weinstein, "$G$-systems and 4E Cognitive Science", arXiv:2501.04125 (2025-01-07, v1),
https://arxiv.org/abs/2501.04125. Original paper copyright (c) 2025 Vadim K. Weinstein, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements,
constructions, and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2501_04125.Coupling
import Mathlib.Logic.Embedding.Basic

/-!
# Classical Agent-Environment Model as Coupled $G$-Systems

This module formalizes Section 1.3 (The classical model) and Section 2.1
(*History $I$-spaces as special cases*, lines 539–564) of Vadim K. Weinstein,
*$G$-systems and 4E Cognitive Science* (`arXiv:2501.04125v1`,
`Coupling.tex`):

1. **Ambient product index decomposition**: `ClassicalIdx X' I' Y' U'` together with the
   overlapping component subsets `classicalEnvIdx` ($A = X' \sqcup Y' \sqcup U'$) and
   `classicalAgentIdx` ($B = I' \sqcup Y' \sqcup U'$) covering the ambient index type with
   overlap $Y' \sqcup U'$, plus state-packing maps `packEnvState`, `packAgentState`, and
   `packGlobalState`.
2. **Canonical $\mathbb{Z}/2\mathbb{Z}$ indicator embedding**: `indicatorZMod2` and
   `indicatorZMod2Emb : X ↪ (X → ZMod 2)`, together with `zero_notMem_range_indicatorZMod2Emb`.
3. **Restricted subsystems $H_0$, $H_1$ and transition maps $\alpha$, $\beta$**:
   `classicalH0`, `classicalH1`, `classicalAlpha`, and `classicalBeta`, showing that
   `coupleCoverMem` picks out states `(x, ι, y, u)` whenever $0 \notin Y, U$, that `H₀ * H₁`
   is closed under `addCoupleCover ... classicalAlpha classicalBeta` via the image-shift
   criterion (`isClosedUnder_addCoupleCover_of_image_shift`), and forming
   `classicalCoupleSubSystem`.
4. **Synchronous vs sequential dynamics and Condition 1 comparison**:
   - `classicalSyncStep` and `classicalCoupleSubSystem_iterate_sync`: the coupled system
     `(H₀, α) * (H₁, β)` realizes synchronous updates `(φ(ι, h(x)), f(x, π(ι)))` on the
     synchronized slice `(x, ι, h(x), π(ι))` (and after one step from any `(x, ι, y, u)`).
   - `classicalCouple_ne_classicalCoupledStep_counterexample`: over two steps from an arbitrary
     choice of initial `(y₀, u₀)`, `(H₀, α) * (H₁, β)` differs from the sequential transition
     `classicalCoupledStep` of Section 1.3.
   - `lemma2_cond1_fails_on_classical_ZMod2`: under the canonical `ZMod 2` indicator embedding
     with `|U| ≥ 2` and `|Y| ≥ 2`, Condition 1 of Lemma 2 fails on `(H₀, α)` and `(H₁, β)`, even
     though `H₀ * H₁` remains closed under `α * β` via the image-shift criterion. See
     `README.md#formalization-notes`.

## Main declarations

* `Papers.arxiv_2501_04125.ClassicalIdx`, `Papers.arxiv_2501_04125.classicalEnvIdx`,
  `Papers.arxiv_2501_04125.classicalAgentIdx`
* `Papers.arxiv_2501_04125.packEnvState`, `Papers.arxiv_2501_04125.packAgentState`,
  `Papers.arxiv_2501_04125.packGlobalState`
* `Papers.arxiv_2501_04125.indicatorZMod2`, `Papers.arxiv_2501_04125.indicatorZMod2Emb`,
  `Papers.arxiv_2501_04125.zero_notMem_range_indicatorZMod2Emb`
* `Papers.arxiv_2501_04125.classicalH0`, `Papers.arxiv_2501_04125.classicalH1`,
  `Papers.arxiv_2501_04125.classicalAlpha`, `Papers.arxiv_2501_04125.classicalBeta`,
  `Papers.arxiv_2501_04125.classicalCoupleSubSystem`
* `Papers.arxiv_2501_04125.classicalSyncStep`, `Papers.arxiv_2501_04125.classicalSyncEmbed`,
  `Papers.arxiv_2501_04125.classicalCoupleSubSystem_iterate_sync`
* `Papers.arxiv_2501_04125.lemma2_cond1_fails_on_classical_ZMod2`
* `Papers.arxiv_2501_04125.classicalCouple_ne_classicalCoupledStep_counterexample`

## Source correspondence

* `Coupling.tex` (`arXiv:2501.04125v1`):
  - Section 1.3 (The classical model, lines 263–290): `classicalCoupledStep`,
    `classicalSyncStep`, `classicalCouple_ne_classicalCoupledStep_counterexample`.
  - Section 2.1 (lines 539–564): `ClassicalIdx`, `classicalEnvIdx`, `classicalAgentIdx`,
    `indicatorZMod2Emb`, `classicalH0`, `classicalH1`, `classicalAlpha`, `classicalBeta`,
    `classicalCoupleSubSystem`, `classicalCoupleSubSystem_iterate_sync`,
    `lemma2_cond1_fails_on_classical_ZMod2`.
-/

@[expose] public section

namespace Papers.arxiv_2501_04125

/-! ### 1. Ambient Index Decomposition and State Packing -/

section IndexDecomposition

/-- Ambient disjoint-union index space `X' ⊔ I' ⊔ Y' ⊔ U'` for embedding a classical
agent-environment pair as two overlapping `$G$-systems`. -/
abbrev ClassicalIdx (X' I' Y' U' : Type*) : Type _ :=
  (X' ⊕ I') ⊕ (Y' ⊕ U')

/-- Environment index subset `A = X' ⊔ Y' ⊔ U'` inside `ClassicalIdx X' I' Y' U'`. -/
def classicalEnvIdx (X' I' Y' U' : Type*) : Set (ClassicalIdx X' I' Y' U') :=
  {z | match z with
    | Sum.inl (Sum.inl _) => True
    | Sum.inl (Sum.inr _) => False
    | Sum.inr _ => True}

/-- Agent index subset `B = I' ⊔ Y' ⊔ U'` inside `ClassicalIdx X' I' Y' U'`. -/
def classicalAgentIdx (X' I' Y' U' : Type*) : Set (ClassicalIdx X' I' Y' U') :=
  {z | match z with
    | Sum.inl (Sum.inl _) => False
    | Sum.inl (Sum.inr _) => True
    | Sum.inr _ => True}

@[simp]
theorem mem_classicalEnvIdx_inl_inl {X' I' Y' U' : Type*} (x : X') :
    (Sum.inl (Sum.inl x) : ClassicalIdx X' I' Y' U') ∈ classicalEnvIdx X' I' Y' U' :=
  trivial

@[simp]
theorem notMem_classicalEnvIdx_inl_inr {X' I' Y' U' : Type*} (ι : I') :
    (Sum.inl (Sum.inr ι) : ClassicalIdx X' I' Y' U') ∉ classicalEnvIdx X' I' Y' U' :=
  id

@[simp]
theorem mem_classicalEnvIdx_inr {X' I' Y' U' : Type*} (w : Y' ⊕ U') :
    (Sum.inr w : ClassicalIdx X' I' Y' U') ∈ classicalEnvIdx X' I' Y' U' :=
  trivial

@[simp]
theorem notMem_classicalAgentIdx_inl_inl {X' I' Y' U' : Type*} (x : X') :
    (Sum.inl (Sum.inl x) : ClassicalIdx X' I' Y' U') ∉ classicalAgentIdx X' I' Y' U' :=
  id

@[simp]
theorem mem_classicalAgentIdx_inl_inr {X' I' Y' U' : Type*} (ι : I') :
    (Sum.inl (Sum.inr ι) : ClassicalIdx X' I' Y' U') ∈ classicalAgentIdx X' I' Y' U' :=
  trivial

@[simp]
theorem mem_classicalAgentIdx_inr {X' I' Y' U' : Type*} (w : Y' ⊕ U') :
    (Sum.inr w : ClassicalIdx X' I' Y' U') ∈ classicalAgentIdx X' I' Y' U' :=
  trivial

/-- The environment and agent index subsets cover `ClassicalIdx X' I' Y' U'`. -/
theorem classicalEnvIdx_union_classicalAgentIdx (X' I' Y' U' : Type*) :
    classicalEnvIdx X' I' Y' U' ∪ classicalAgentIdx X' I' Y' U' = Set.univ := by
  ext z
  simp only [Set.mem_union, Set.mem_univ, iff_true]
  rcases z with (x | ι) | w
  · exact Or.inl trivial
  · exact Or.inr trivial
  · exact Or.inl trivial

/-- The overlap of `classicalEnvIdx` and `classicalAgentIdx` is `Set.range Sum.inr` (`Y' ⊔ U'`). -/
theorem classicalEnvIdx_inter_classicalAgentIdx (X' I' Y' U' : Type*) :
    classicalEnvIdx X' I' Y' U' ∩ classicalAgentIdx X' I' Y' U' =
      Set.range (Sum.inr : Y' ⊕ U' → ClassicalIdx X' I' Y' U') := by
  ext z
  rcases z with (x | ι) | w
  · simp
  · simp
  · simp

/-- Pack functions `(gx : X' → G)`, `(gy : Y' → G)`, `(gu : U' → G)` onto `classicalEnvIdx`. -/
def packEnvState {G X' I' Y' U' : Type*} (gx : X' → G) (gy : Y' → G) (gu : U' → G) :
    ↥(classicalEnvIdx X' I' Y' U') → G
  | ⟨Sum.inl (Sum.inl x), _⟩ => gx x
  | ⟨Sum.inl (Sum.inr _), h⟩ => False.elim h
  | ⟨Sum.inr (Sum.inl y), _⟩ => gy y
  | ⟨Sum.inr (Sum.inr u), _⟩ => gu u

/-- Pack functions `(gi : I' → G)`, `(gy : Y' → G)`, `(gu : U' → G)` onto `classicalAgentIdx`. -/
def packAgentState {G X' I' Y' U' : Type*} (gi : I' → G) (gy : Y' → G) (gu : U' → G) :
    ↥(classicalAgentIdx X' I' Y' U') → G
  | ⟨Sum.inl (Sum.inl _), h⟩ => False.elim h
  | ⟨Sum.inl (Sum.inr ι), _⟩ => gi ι
  | ⟨Sum.inr (Sum.inl y), _⟩ => gy y
  | ⟨Sum.inr (Sum.inr u), _⟩ => gu u

/-- Pack functions `(gx : X' → G)`, `(gi : I' → G)`, `(gy : Y' → G)`, `(gu : U' → G)` onto
`ClassicalIdx X' I' Y' U'`. -/
def packGlobalState {G X' I' Y' U' : Type*}
    (gx : X' → G) (gi : I' → G) (gy : Y' → G) (gu : U' → G) : ClassicalIdx X' I' Y' U' → G
  | Sum.inl (Sum.inl x) => gx x
  | Sum.inl (Sum.inr ι) => gi ι
  | Sum.inr (Sum.inl y) => gy y
  | Sum.inr (Sum.inr u) => gu u

@[simp]
theorem packEnvState_inl_inl {G X' I' Y' U' : Type*}
    (gx : X' → G) (gy : Y' → G) (gu : U' → G) (x : X') :
    packEnvState (I' := I') gx gy gu
      ⟨Sum.inl (Sum.inl x), mem_classicalEnvIdx_inl_inl x⟩ = gx x :=
  rfl

@[simp]
theorem packEnvState_inr_inl {G X' I' Y' U' : Type*}
    (gx : X' → G) (gy : Y' → G) (gu : U' → G) (y : Y') :
    packEnvState (I' := I') gx gy gu
      ⟨Sum.inr (Sum.inl y), mem_classicalEnvIdx_inr (Sum.inl y)⟩ = gy y :=
  rfl

@[simp]
theorem packEnvState_inr_inr {G X' I' Y' U' : Type*}
    (gx : X' → G) (gy : Y' → G) (gu : U' → G) (u : U') :
    packEnvState (I' := I') gx gy gu
      ⟨Sum.inr (Sum.inr u), mem_classicalEnvIdx_inr (Sum.inr u)⟩ = gu u :=
  rfl

@[simp]
theorem packAgentState_inl_inr {G X' I' Y' U' : Type*}
    (gi : I' → G) (gy : Y' → G) (gu : U' → G) (ι : I') :
    packAgentState (X' := X') gi gy gu
      ⟨Sum.inl (Sum.inr ι), mem_classicalAgentIdx_inl_inr ι⟩ = gi ι :=
  rfl

@[simp]
theorem packAgentState_inr_inl {G X' I' Y' U' : Type*}
    (gi : I' → G) (gy : Y' → G) (gu : U' → G) (y : Y') :
    packAgentState (X' := X') gi gy gu
      ⟨Sum.inr (Sum.inl y), mem_classicalAgentIdx_inr (Sum.inl y)⟩ = gy y :=
  rfl

@[simp]
theorem packAgentState_inr_inr {G X' I' Y' U' : Type*}
    (gi : I' → G) (gy : Y' → G) (gu : U' → G) (u : U') :
    packAgentState (X' := X') gi gy gu
      ⟨Sum.inr (Sum.inr u), mem_classicalAgentIdx_inr (Sum.inr u)⟩ = gu u :=
  rfl

@[simp]
theorem packGlobalState_inl_inl {G X' I' Y' U' : Type*}
    (gx : X' → G) (gi : I' → G) (gy : Y' → G) (gu : U' → G) (x : X') :
    packGlobalState gx gi gy gu (Sum.inl (Sum.inl x)) = gx x :=
  rfl

@[simp]
theorem packGlobalState_inl_inr {G X' I' Y' U' : Type*}
    (gx : X' → G) (gi : I' → G) (gy : Y' → G) (gu : U' → G) (ι : I') :
    packGlobalState gx gi gy gu (Sum.inl (Sum.inr ι)) = gi ι :=
  rfl

@[simp]
theorem packGlobalState_inr_inl {G X' I' Y' U' : Type*}
    (gx : X' → G) (gi : I' → G) (gy : Y' → G) (gu : U' → G) (y : Y') :
    packGlobalState gx gi gy gu (Sum.inr (Sum.inl y)) = gy y :=
  rfl

@[simp]
theorem packGlobalState_inr_inr {G X' I' Y' U' : Type*}
    (gx : X' → G) (gi : I' → G) (gy : Y' → G) (gu : U' → G) (u : U') :
    packGlobalState gx gi gy gu (Sum.inr (Sum.inr u)) = gu u :=
  rfl

@[simp]
theorem restrictSet_classicalEnvIdx_packGlobalState {G X' I' Y' U' : Type*}
    (gx : X' → G) (gi : I' → G) (gy : Y' → G) (gu : U' → G) :
    restrictSet (classicalEnvIdx X' I' Y' U') (packGlobalState gx gi gy gu) =
      packEnvState gx gy gu := by
  funext ⟨z, hz⟩
  rcases z with (x | ι) | (y | u)
  · rfl
  · exact False.elim hz
  · rfl
  · rfl

@[simp]
theorem restrictSet_classicalAgentIdx_packGlobalState {G X' I' Y' U' : Type*}
    (gx : X' → G) (gi : I' → G) (gy : Y' → G) (gu : U' → G) :
    restrictSet (classicalAgentIdx X' I' Y' U') (packGlobalState gx gi gy gu) =
      packAgentState gi gy gu := by
  funext ⟨z, hz⟩
  rcases z with (x | ι) | (y | u)
  · exact False.elim hz
  · rfl
  · rfl
  · rfl

/-- Injectivity of `packEnvState` in all three coordinate functions. -/
theorem packEnvState_inj {G X' I' Y' U' : Type*}
    {gx₁ gx₂ : X' → G} {gy₁ gy₂ : Y' → G} {gu₁ gu₂ : U' → G} :
    packEnvState (I' := I') gx₁ gy₁ gu₁ = packEnvState (I' := I') gx₂ gy₂ gu₂ ↔
      gx₁ = gx₂ ∧ gy₁ = gy₂ ∧ gu₁ = gu₂ := by
  constructor
  · intro h
    refine ⟨funext fun x ↦ ?_, funext fun y ↦ ?_, funext fun u ↦ ?_⟩
    · exact congrFun h ⟨Sum.inl (Sum.inl x), mem_classicalEnvIdx_inl_inl x⟩
    · exact congrFun h ⟨Sum.inr (Sum.inl y), mem_classicalEnvIdx_inr (Sum.inl y)⟩
    · exact congrFun h ⟨Sum.inr (Sum.inr u), mem_classicalEnvIdx_inr (Sum.inr u)⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-- Injectivity of `packAgentState` in all three coordinate functions. -/
theorem packAgentState_inj {G X' I' Y' U' : Type*}
    {gi₁ gi₂ : I' → G} {gy₁ gy₂ : Y' → G} {gu₁ gu₂ : U' → G} :
    packAgentState (X' := X') gi₁ gy₁ gu₁ = packAgentState (X' := X') gi₂ gy₂ gu₂ ↔
      gi₁ = gi₂ ∧ gy₁ = gy₂ ∧ gu₁ = gu₂ := by
  constructor
  · intro h
    refine ⟨funext fun ι ↦ ?_, funext fun y ↦ ?_, funext fun u ↦ ?_⟩
    · exact congrFun h ⟨Sum.inl (Sum.inr ι), mem_classicalAgentIdx_inl_inr ι⟩
    · exact congrFun h ⟨Sum.inr (Sum.inl y), mem_classicalAgentIdx_inr (Sum.inl y)⟩
    · exact congrFun h ⟨Sum.inr (Sum.inr u), mem_classicalAgentIdx_inr (Sum.inr u)⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-- Injectivity of `packGlobalState` in all four coordinate functions. -/
theorem packGlobalState_inj {G X' I' Y' U' : Type*}
    {gx₁ gx₂ : X' → G} {gi₁ gi₂ : I' → G} {gy₁ gy₂ : Y' → G} {gu₁ gu₂ : U' → G} :
    packGlobalState gx₁ gi₁ gy₁ gu₁ = packGlobalState gx₂ gi₂ gy₂ gu₂ ↔
      gx₁ = gx₂ ∧ gi₁ = gi₂ ∧ gy₁ = gy₂ ∧ gu₁ = gu₂ := by
  constructor
  · intro h
    refine ⟨funext fun x ↦ ?_, funext fun ι ↦ ?_, funext fun y ↦ ?_, funext fun u ↦ ?_⟩
    · exact congrFun h (Sum.inl (Sum.inl x))
    · exact congrFun h (Sum.inl (Sum.inr ι))
    · exact congrFun h (Sum.inr (Sum.inl y))
    · exact congrFun h (Sum.inr (Sum.inr u))
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rfl

@[simp]
theorem packEnvState_add {G X' I' Y' U' : Type*} [Add G]
    (gx₁ gx₂ : X' → G) (gy₁ gy₂ : Y' → G) (gu₁ gu₂ : U' → G) :
    packEnvState (I' := I') gx₁ gy₁ gu₁ + packEnvState (I' := I') gx₂ gy₂ gu₂ =
      packEnvState (I' := I') (gx₁ + gx₂) (gy₁ + gy₂) (gu₁ + gu₂) := by
  funext ⟨z, hz⟩
  rcases z with (x | ι) | (y | u)
  · rfl
  · exact False.elim hz
  · rfl
  · rfl

@[simp]
theorem packAgentState_add {G X' I' Y' U' : Type*} [Add G]
    (gi₁ gi₂ : I' → G) (gy₁ gy₂ : Y' → G) (gu₁ gu₂ : U' → G) :
    packAgentState (X' := X') gi₁ gy₁ gu₁ + packAgentState (X' := X') gi₂ gy₂ gu₂ =
      packAgentState (X' := X') (gi₁ + gi₂) (gy₁ + gy₂) (gu₁ + gu₂) := by
  funext ⟨z, hz⟩
  rcases z with (x | ι) | (y | u)
  · exact False.elim hz
  · rfl
  · rfl
  · rfl

@[simp]
theorem extendZero_classicalEnvIdx_packAgentState {G X' I' Y' U' : Type*} [Zero G]
    (gi : I' → G) (gy : Y' → G) (gu : U' → G) :
    extendZero (classicalEnvIdx X' I' Y' U') (packAgentState (X' := X') gi gy gu) =
      packEnvState (I' := I') 0 gy gu := by
  funext ⟨z, hz⟩
  rcases z with (x | ι) | (y | u)
  · have hnot : (Sum.inl (Sum.inl x) : ClassicalIdx X' I' Y' U') ∉
        classicalAgentIdx X' I' Y' U' :=
      notMem_classicalAgentIdx_inl_inl x
    rw [extendZero_of_notMem _ _ hnot]
    rfl
  · exact False.elim hz
  · have hmem : (Sum.inr (Sum.inl y) : ClassicalIdx X' I' Y' U') ∈
        classicalAgentIdx X' I' Y' U' :=
      mem_classicalAgentIdx_inr (Sum.inl y)
    rw [extendZero_of_mem _ _ hmem]
    rfl
  · have hmem : (Sum.inr (Sum.inr u) : ClassicalIdx X' I' Y' U') ∈
        classicalAgentIdx X' I' Y' U' :=
      mem_classicalAgentIdx_inr (Sum.inr u)
    rw [extendZero_of_mem _ _ hmem]
    rfl

@[simp]
theorem extendZero_classicalAgentIdx_packEnvState {G X' I' Y' U' : Type*} [Zero G]
    (gx : X' → G) (gy : Y' → G) (gu : U' → G) :
    extendZero (classicalAgentIdx X' I' Y' U') (packEnvState (I' := I') gx gy gu) =
      packAgentState (X' := X') 0 gy gu := by
  funext ⟨z, hz⟩
  rcases z with (x | ι) | (y | u)
  · exact False.elim hz
  · have hnot : (Sum.inl (Sum.inr ι) : ClassicalIdx X' I' Y' U') ∉
        classicalEnvIdx X' I' Y' U' :=
      notMem_classicalEnvIdx_inl_inr ι
    rw [extendZero_of_notMem _ _ hnot]
    rfl
  · have hmem : (Sum.inr (Sum.inl y) : ClassicalIdx X' I' Y' U') ∈
        classicalEnvIdx X' I' Y' U' :=
      mem_classicalEnvIdx_inr (Sum.inl y)
    rw [extendZero_of_mem _ _ hmem]
    rfl
  · have hmem : (Sum.inr (Sum.inr u) : ClassicalIdx X' I' Y' U') ∈
        classicalEnvIdx X' I' Y' U' :=
      mem_classicalEnvIdx_inr (Sum.inr u)
    rw [extendZero_of_mem _ _ hmem]
    rfl

end IndexDecomposition

/-! ### 2. Canonical `ZMod 2` Indicator Embedding -/

section IndicatorEmbedding

/-- Indicator embedding `x ↦ (fun x' ↦ if x' = x then 1 else 0)` of any type `X` into
`X → ZMod 2`. -/
noncomputable def indicatorZMod2 {X : Type*} (x : X) : X → ZMod 2 := by
  classical
  exact fun x' ↦ if x' = x then 1 else 0

/-- Definitional unfolding of `indicatorZMod2`. -/
theorem indicatorZMod2_def {X : Type*} (x : X) :
    indicatorZMod2 x = by
      classical
      exact fun x' ↦ if x' = x then 1 else 0 :=
  rfl

@[simp]
theorem indicatorZMod2_apply_self {X : Type*} (x : X) :
    indicatorZMod2 x x = 1 := by
  classical
  change (if x = x then (1 : ZMod 2) else 0) = 1
  simp

@[simp]
theorem indicatorZMod2_apply_of_ne {X : Type*} {x x' : X} (h : x' ≠ x) :
    indicatorZMod2 x x' = 0 := by
  classical
  change (if x' = x then (1 : ZMod 2) else 0) = 0
  simp [h]

/-- `indicatorZMod2` is injective on any type `X`. -/
theorem indicatorZMod2_injective {X : Type*} :
    Function.Injective (indicatorZMod2 : X → X → ZMod 2) := by
  intro x₁ x₂ h
  have h1 : indicatorZMod2 x₂ x₁ = 1 := by
    rw [← h]
    exact indicatorZMod2_apply_self x₁
  by_contra hne
  rw [indicatorZMod2_apply_of_ne hne] at h1
  exact absurd h1 (by decide)

/-- Bundled canonical embedding `X ↪ (X → ZMod 2)`. -/
noncomputable def indicatorZMod2Emb (X : Type*) : X ↪ (X → ZMod 2) where
  toFun := indicatorZMod2
  inj' := indicatorZMod2_injective

@[simp]
theorem indicatorZMod2Emb_apply {X : Type*} (x : X) :
    indicatorZMod2Emb X x = indicatorZMod2 x :=
  rfl

/-- The zero function `0 : X → ZMod 2` is never in the range of `indicatorZMod2Emb X`. -/
theorem zero_notMem_range_indicatorZMod2Emb (X : Type*) :
    (0 : X → ZMod 2) ∉ Set.range (indicatorZMod2Emb X) := by
  rintro ⟨x, hx⟩
  have h1 : (0 : ZMod 2) = 1 := by
    change (0 : X → ZMod 2) x = 1
    rw [← hx]
    exact indicatorZMod2_apply_self x
  exact absurd h1 (by decide)

end IndicatorEmbedding

/-! ### 3. Embedded Subsets `H₀`, `H₁` and Coupled Classical Subsystem -/

section EmbeddedClassical

variable {G X I U Y Y' U' : Type*}

/-- Environment admissible state set `H₀ := X × Y × Û ⊆ G^(X' ⊔ Y' ⊔ U')`. -/
def classicalH0 [Zero G] {X' : Type*} (eX : X ↪ (X' → G)) (eY : Y ↪ (Y' → G))
    (eU : U ↪ (U' → G)) (I' : Type*) : Set (↥(classicalEnvIdx X' I' Y' U') → G) :=
  {h | ∃ (x : X) (y : Y) (gu : U' → G),
    gu ∈ insert (0 : U' → G) (Set.range eU) ∧ h = packEnvState (eX x) (eY y) gu}

/-- Agent admissible state set `H₁ := I × Ŷ × U ⊆ G^(I' ⊔ Y' ⊔ U')`. -/
def classicalH1 [Zero G] {I' : Type*} (eI : I ↪ (I' → G)) (eY : Y ↪ (Y' → G))
    (eU : U ↪ (U' → G)) (X' : Type*) : Set (↥(classicalAgentIdx X' I' Y' U') → G) :=
  {h | ∃ (ι : I) (gy : Y' → G) (u : U),
    gy ∈ insert (0 : Y' → G) (Set.range eY) ∧ h = packAgentState (eI ι) gy (eU u)}

/-- Definitional unfolding of `classicalH0`. -/
theorem classicalH0_def [Zero G] {X' : Type*} (eX : X ↪ (X' → G)) (eY : Y ↪ (Y' → G))
    (eU : U ↪ (U' → G)) (I' : Type*) :
    classicalH0 eX eY eU I' =
      {h | ∃ (x : X) (y : Y) (gu : U' → G),
        gu ∈ insert (0 : U' → G) (Set.range eU) ∧ h = packEnvState (eX x) (eY y) gu} :=
  rfl

/-- Definitional unfolding of `classicalH1`. -/
theorem classicalH1_def [Zero G] {I' : Type*} (eI : I ↪ (I' → G)) (eY : Y ↪ (Y' → G))
    (eU : U ↪ (U' → G)) (X' : Type*) :
    classicalH1 eI eY eU X' =
      {h | ∃ (ι : I) (gy : Y' → G) (u : U),
        gy ∈ insert (0 : Y' → G) (Set.range eY) ∧ h = packAgentState (eI ι) gy (eU u)} :=
  rfl

@[simp]
theorem packEnvState_mem_classicalH0_of_mem [Zero G] {X' I' : Type*}
    (eX : X ↪ (X' → G)) (eY : Y ↪ (Y' → G)) (eU : U ↪ (U' → G))
    (x : X) (y : Y) {gu : U' → G} (hgu : gu ∈ insert (0 : U' → G) (Set.range eU)) :
    packEnvState (I' := I') (eX x) (eY y) gu ∈ classicalH0 eX eY eU I' :=
  ⟨x, y, gu, hgu, rfl⟩

@[simp]
theorem packAgentState_mem_classicalH1_of_mem [Zero G] {X' I' : Type*}
    (eI : I ↪ (I' → G)) (eY : Y ↪ (Y' → G)) (eU : U ↪ (U' → G))
    (ι : I) {gy : Y' → G} (hgy : gy ∈ insert (0 : Y' → G) (Set.range eY)) (u : U) :
    packAgentState (X' := X') (eI ι) gy (eU u) ∈ classicalH1 eI eY eU X' :=
  ⟨ι, gy, u, hgy, rfl⟩

/-- A global state belongs to `coupleCoverMem classicalEnvIdx classicalAgentIdx H₀ H₁` iff it is
`packGlobalState (eX x) (eI ι) (eY y) (eU u)` for some `(x, ι, y, u)`. -/
theorem mem_coupleCoverMem_classical_iff [Zero G] {X' I' : Type*}
    (eX : X ↪ (X' → G)) (eI : I ↪ (I' → G)) (eY : Y ↪ (Y' → G)) (eU : U ↪ (U' → G))
    (g : ClassicalIdx X' I' Y' U' → G) :
    g ∈ coupleCoverMem (classicalEnvIdx X' I' Y' U') (classicalAgentIdx X' I' Y' U')
      (classicalH0 eX eY eU I') (classicalH1 eI eY eU X') ↔
      ∃ (x : X) (ι : I) (y : Y) (u : U), g = packGlobalState (eX x) (eI ι) (eY y) (eU u) := by
  rw [mem_coupleCoverMem_iff, classicalH0_def, classicalH1_def]
  constructor
  · rintro ⟨⟨x, y, gu, _, hg0⟩, ⟨ι, gy, u, _, hg1⟩⟩
    refine ⟨x, ι, y, u, ?_⟩
    funext z
    rcases z with (x' | ι') | (y' | u')
    · exact congrFun hg0 ⟨Sum.inl (Sum.inl x'), mem_classicalEnvIdx_inl_inl x'⟩
    · exact congrFun hg1 ⟨Sum.inl (Sum.inr ι'), mem_classicalAgentIdx_inl_inr ι'⟩
    · exact congrFun hg0 ⟨Sum.inr (Sum.inl y'), mem_classicalEnvIdx_inr (Sum.inl y')⟩
    · exact congrFun hg1 ⟨Sum.inr (Sum.inr u'), mem_classicalAgentIdx_inr (Sum.inr u')⟩
  · rintro ⟨x, ι, y, u, rfl⟩
    refine ⟨⟨x, y, eU u, Or.inr ⟨u, rfl⟩, ?_⟩, ⟨ι, eY y, u, Or.inr ⟨y, rfl⟩, ?_⟩⟩
    · exact restrictSet_classicalEnvIdx_packGlobalState (eX x) (eI ι) (eY y) (eU u)
    · exact restrictSet_classicalAgentIdx_packGlobalState (eX x) (eI ι) (eY y) (eU u)

/-- A `packGlobalState (eX x) (eI ι) (eY y) (eU u)` always belongs to `H₀ * H₁`. -/
theorem packGlobalState_mem_coupleCoverMem [Zero G] {X' I' : Type*}
    (eX : X ↪ (X' → G)) (eI : I ↪ (I' → G)) (eY : Y ↪ (Y' → G)) (eU : U ↪ (U' → G))
    (x : X) (ι : I) (y : Y) (u : U) :
    packGlobalState (eX x) (eI ι) (eY y) (eU u) ∈
      coupleCoverMem (classicalEnvIdx X' I' Y' U') (classicalAgentIdx X' I' Y' U')
        (classicalH0 eX eY eU I') (classicalH1 eI eY eU X') := by
  rw [mem_coupleCoverMem_iff, restrictSet_classicalEnvIdx_packGlobalState,
    restrictSet_classicalAgentIdx_packGlobalState]
  exact ⟨packEnvState_mem_classicalH0_of_mem eX eY eU x y (Or.inr ⟨u, rfl⟩),
    packAgentState_mem_classicalH1_of_mem eI eY eU ι (Or.inr ⟨y, rfl⟩) u⟩

/-- Environment `$G$-system` `α` representing `env : ClassicalEnv X U Y` on `A = X' ⊔ Y' ⊔ U'`.
On `packEnvState (eX x) (eY y) (eU u)` it outputs `(f(x, u), h(f(x, u)), 0)`; on `0` in `U'`
(when `0 ∉ Set.range eU`) it keeps `x` (`(x, h(x), 0)`) so `H₀` is invariant under `α`. -/
noncomputable def classicalAlpha [Zero G] {X' : Type*} (env : ClassicalEnv X U Y)
    (eX : X ↪ (X' → G)) (eY : Y ↪ (Y' → G)) (eU : U ↪ (U' → G)) (I' : Type*) :
    GSystem G ↥(classicalEnvIdx X' I' Y' U') where
  step h := by
    classical
    exact if hh : h ∈ classicalH0 eX eY eU I' then
      let x := hh.choose
      let gu := hh.choose_spec.choose_spec.choose
      if hgu : ∃ u : U, eU u = gu then
        let x' := env.transition x hgu.choose
        packEnvState (eX x') (eY (env.sensor x')) 0
      else
        packEnvState (eX x) (eY (env.sensor x)) 0
    else
      0

/-- Agent `$G$-system` `β` representing `ag : ClassicalAgent I U Y` on `B = I' ⊔ Y' ⊔ U'`.
On `packAgentState (eI ι) (eY y) (eU u)` it outputs `(φ(ι, y), 0, π(φ(ι, y)))`; on `0` in `Y'`
(when `0 ∉ Set.range eY`) it keeps `ι` (`(ι, 0, π(ι))`) so `H₁` is invariant under `β`. -/
noncomputable def classicalBeta [Zero G] {I' : Type*} (ag : ClassicalAgent I U Y)
    (eI : I ↪ (I' → G)) (eY : Y ↪ (Y' → G)) (eU : U ↪ (U' → G)) (X' : Type*) :
    GSystem G ↥(classicalAgentIdx X' I' Y' U') where
  step h := by
    classical
    exact if hh : h ∈ classicalH1 eI eY eU X' then
      let ι := hh.choose
      let gy := hh.choose_spec.choose
      if hgy : ∃ y : Y, eY y = gy then
        let ι' := ag.internal ι hgy.choose
        packAgentState (eI ι') 0 (eU (ag.policy ι'))
      else
        packAgentState (eI ι) 0 (eU (ag.policy ι))
    else
      0

/-- Unfolding `classicalAlpha.step` on any state `packEnvState (eX x) (eY y) (eU u)`. -/
@[simp]
theorem classicalAlpha_step_pack [Zero G] {X' I' : Type*} (env : ClassicalEnv X U Y)
    (eX : X ↪ (X' → G)) (eY : Y ↪ (Y' → G)) (eU : U ↪ (U' → G))
    (x : X) (y : Y) (u : U) :
    (classicalAlpha env eX eY eU I').step (packEnvState (eX x) (eY y) (eU u)) =
      packEnvState (eX (env.transition x u)) (eY (env.sensor (env.transition x u))) 0 := by
  classical
  have hh : packEnvState (I' := I') (eX x) (eY y) (eU u) ∈ classicalH0 eX eY eU I' :=
    packEnvState_mem_classicalH0_of_mem eX eY eU x y (Or.inr ⟨u, rfl⟩)
  change (if hmem : packEnvState (I' := I') (eX x) (eY y) (eU u) ∈ classicalH0 eX eY eU I' then
    let x₀ := hmem.choose
    let gu₀ := hmem.choose_spec.choose_spec.choose
    if hgu : ∃ u₀ : U, eU u₀ = gu₀ then
      let x' := env.transition x₀ hgu.choose
      packEnvState (eX x') (eY (env.sensor x')) 0
    else
      packEnvState (eX x₀) (eY (env.sensor x₀)) 0
    else 0) = _
  rw [dite_eq_left_of_eq_true (eq_true hh)]
  have hspec := hh.choose_spec.choose_spec.choose_spec
  rcases packEnvState_inj.mp hspec.2.symm with ⟨hx, _, hgu_eq⟩
  have hgu : ∃ u₀ : U, eU u₀ = hh.choose_spec.choose_spec.choose := ⟨u, hgu_eq.symm⟩
  rw [dite_eq_left_of_eq_true (eq_true hgu)]
  have hx' : hh.choose = x := eX.injective hx
  have hu' : hgu.choose = u := eU.injective (hgu.choose_spec.trans hgu_eq)
  have htr : env.transition hh.choose hgu.choose = env.transition x u :=
    congrArg₂ env.transition hx' hu'
  dsimp only
  rw [htr]

/-- Unfolding `classicalAlpha.step` on `(x, y, 0)` when `0 ∉ Set.range eU`. -/
@[simp]
theorem classicalAlpha_step_pack_zero [Zero G] {X' I' : Type*} (env : ClassicalEnv X U Y)
    (eX : X ↪ (X' → G)) (eY : Y ↪ (Y' → G)) (eU : U ↪ (U' → G))
    (hU0 : (0 : U' → G) ∉ Set.range eU) (x : X) (y : Y) :
    (classicalAlpha env eX eY eU I').step (packEnvState (eX x) (eY y) 0) =
      packEnvState (eX x) (eY (env.sensor x)) 0 := by
  classical
  have hh : packEnvState (I' := I') (eX x) (eY y) 0 ∈ classicalH0 eX eY eU I' :=
    packEnvState_mem_classicalH0_of_mem eX eY eU x y (Or.inl rfl)
  change (if hmem : packEnvState (I' := I') (eX x) (eY y) 0 ∈ classicalH0 eX eY eU I' then
    let x₀ := hmem.choose
    let gu₀ := hmem.choose_spec.choose_spec.choose
    if hgu : ∃ u₀ : U, eU u₀ = gu₀ then
      let x' := env.transition x₀ hgu.choose
      packEnvState (eX x') (eY (env.sensor x')) 0
    else
      packEnvState (eX x₀) (eY (env.sensor x₀)) 0
    else 0) = _
  rw [dite_eq_left_of_eq_true (eq_true hh)]
  have hspec := hh.choose_spec.choose_spec.choose_spec
  rcases packEnvState_inj.mp hspec.2.symm with ⟨hx, _, hgu_eq⟩
  have hnot : ¬ ∃ u₀ : U, eU u₀ = hh.choose_spec.choose_spec.choose := by
    rintro ⟨u₀, hu₀⟩
    exact hU0 ⟨u₀, hu₀.trans hgu_eq⟩
  rw [dite_eq_right_of_eq_false (eq_false hnot)]
  have hx' : hh.choose = x := eX.injective hx
  rw [hx']

/-- Unfolding `classicalBeta.step` on any state `packAgentState (eI ι) (eY y) (eU u)`. -/
@[simp]
theorem classicalBeta_step_pack [Zero G] {X' I' : Type*} (ag : ClassicalAgent I U Y)
    (eI : I ↪ (I' → G)) (eY : Y ↪ (Y' → G)) (eU : U ↪ (U' → G))
    (ι : I) (y : Y) (u : U) :
    (classicalBeta ag eI eY eU X').step (packAgentState (eI ι) (eY y) (eU u)) =
      packAgentState (eI (ag.internal ι y)) 0 (eU (ag.policy (ag.internal ι y))) := by
  classical
  have hh : packAgentState (X' := X') (eI ι) (eY y) (eU u) ∈ classicalH1 eI eY eU X' :=
    packAgentState_mem_classicalH1_of_mem eI eY eU ι (Or.inr ⟨y, rfl⟩) u
  change (if hmem : packAgentState (X' := X') (eI ι) (eY y) (eU u) ∈ classicalH1 eI eY eU X' then
    let ι₀ := hmem.choose
    let gy₀ := hmem.choose_spec.choose
    if hgy : ∃ y₀ : Y, eY y₀ = gy₀ then
      let ι' := ag.internal ι₀ hgy.choose
      packAgentState (eI ι') 0 (eU (ag.policy ι'))
    else
      packAgentState (eI ι₀) 0 (eU (ag.policy ι₀))
    else 0) = _
  rw [dite_eq_left_of_eq_true (eq_true hh)]
  have hspec := hh.choose_spec.choose_spec.choose_spec
  rcases packAgentState_inj.mp hspec.2.symm with ⟨hι, hgy_eq, _⟩
  have hgy : ∃ y₀ : Y, eY y₀ = hh.choose_spec.choose := ⟨y, hgy_eq.symm⟩
  rw [dite_eq_left_of_eq_true (eq_true hgy)]
  have hι' : hh.choose = ι := eI.injective hι
  have hy' : hgy.choose = y := eY.injective (hgy.choose_spec.trans hgy_eq)
  have hint : ag.internal hh.choose hgy.choose = ag.internal ι y :=
    congrArg₂ ag.internal hι' hy'
  dsimp only
  rw [hint]

/-- Unfolding `classicalBeta.step` on `(ι, 0, u)` when `0 ∉ Set.range eY`. -/
@[simp]
theorem classicalBeta_step_pack_zero [Zero G] {X' I' : Type*} (ag : ClassicalAgent I U Y)
    (eI : I ↪ (I' → G)) (eY : Y ↪ (Y' → G)) (eU : U ↪ (U' → G))
    (hY0 : (0 : Y' → G) ∉ Set.range eY) (ι : I) (u : U) :
    (classicalBeta ag eI eY eU X').step (packAgentState (eI ι) 0 (eU u)) =
      packAgentState (eI ι) 0 (eU (ag.policy ι)) := by
  classical
  have hh : packAgentState (X' := X') (eI ι) 0 (eU u) ∈ classicalH1 eI eY eU X' :=
    packAgentState_mem_classicalH1_of_mem eI eY eU ι (Or.inl rfl) u
  change (if hmem : packAgentState (X' := X') (eI ι) 0 (eU u) ∈ classicalH1 eI eY eU X' then
    let ι₀ := hmem.choose
    let gy₀ := hmem.choose_spec.choose
    if hgy : ∃ y₀ : Y, eY y₀ = gy₀ then
      let ι' := ag.internal ι₀ hgy.choose
      packAgentState (eI ι') 0 (eU (ag.policy ι'))
    else
      packAgentState (eI ι₀) 0 (eU (ag.policy ι₀))
    else 0) = _
  rw [dite_eq_left_of_eq_true (eq_true hh)]
  have hspec := hh.choose_spec.choose_spec.choose_spec
  rcases packAgentState_inj.mp hspec.2.symm with ⟨hι, hgy_eq, _⟩
  have hnot : ¬ ∃ y₀ : Y, eY y₀ = hh.choose_spec.choose := by
    rintro ⟨y₀, hy₀⟩
    exact hY0 ⟨y₀, hy₀.trans hgy_eq⟩
  rw [dite_eq_right_of_eq_false (eq_false hnot)]
  have hι' : hh.choose = ι := eI.injective hι
  rw [hι']

/-- Every output of `classicalAlpha` on `H₀` has the form `packEnvState (eX x') (eY (h x')) 0`. -/
theorem classicalAlpha_step_of_mem [Zero G] {X' I' : Type*} (env : ClassicalEnv X U Y)
    (eX : X ↪ (X' → G)) (eY : Y ↪ (Y' → G)) (eU : U ↪ (U' → G))
    {h : ↥(classicalEnvIdx X' I' Y' U') → G} (hh : h ∈ classicalH0 eX eY eU I') :
    ∃ x' : X, (classicalAlpha env eX eY eU I').step h =
      packEnvState (eX x') (eY (env.sensor x')) 0 := by
  classical
  change ∃ x' : X, (if hmem : h ∈ classicalH0 eX eY eU I' then
    let x₀ := hmem.choose
    let gu₀ := hmem.choose_spec.choose_spec.choose
    if hgu : ∃ u₀ : U, eU u₀ = gu₀ then
      let x₁ := env.transition x₀ hgu.choose
      packEnvState (eX x₁) (eY (env.sensor x₁)) 0
    else
      packEnvState (eX x₀) (eY (env.sensor x₀)) 0
    else 0) = packEnvState (eX x') (eY (env.sensor x')) 0
  rw [dite_eq_left_of_eq_true (eq_true hh)]
  by_cases hgu : ∃ u₀ : U, eU u₀ = hh.choose_spec.choose_spec.choose
  · rw [dite_eq_left_of_eq_true (eq_true hgu)]
    exact ⟨env.transition hh.choose hgu.choose, rfl⟩
  · rw [dite_eq_right_of_eq_false (eq_false hgu)]
    exact ⟨hh.choose, rfl⟩

/-- Every output of `classicalBeta` on `H₁` has the form `packAgentState (eI ι') 0 (eU (π ι'))`. -/
theorem classicalBeta_step_of_mem [Zero G] {X' I' : Type*} (ag : ClassicalAgent I U Y)
    (eI : I ↪ (I' → G)) (eY : Y ↪ (Y' → G)) (eU : U ↪ (U' → G))
    {h : ↥(classicalAgentIdx X' I' Y' U') → G} (hh : h ∈ classicalH1 eI eY eU X') :
    ∃ ι' : I, (classicalBeta ag eI eY eU X').step h =
      packAgentState (eI ι') 0 (eU (ag.policy ι')) := by
  classical
  change ∃ ι' : I, (if hmem : h ∈ classicalH1 eI eY eU X' then
    let ι₀ := hmem.choose
    let gy₀ := hmem.choose_spec.choose
    if hgy : ∃ y₀ : Y, eY y₀ = gy₀ then
      let ι₁ := ag.internal ι₀ hgy.choose
      packAgentState (eI ι₁) 0 (eU (ag.policy ι₁))
    else
      packAgentState (eI ι₀) 0 (eU (ag.policy ι₀))
    else 0) = packAgentState (eI ι') 0 (eU (ag.policy ι'))
  rw [dite_eq_left_of_eq_true (eq_true hh)]
  by_cases hgy : ∃ y₀ : Y, eY y₀ = hh.choose_spec.choose
  · rw [dite_eq_left_of_eq_true (eq_true hgy)]
    exact ⟨ag.internal hh.choose hgy.choose, rfl⟩
  · rw [dite_eq_right_of_eq_false (eq_false hgy)]
    exact ⟨hh.choose, rfl⟩

/-- `H₀` is closed under `classicalAlpha`. -/
theorem isClosedUnder_classicalAlpha [Zero G] {X' I' : Type*} (env : ClassicalEnv X U Y)
    (eX : X ↪ (X' → G)) (eY : Y ↪ (Y' → G)) (eU : U ↪ (U' → G)) :
    IsClosedUnder (classicalAlpha env eX eY eU I').step (classicalH0 eX eY eU I') := by
  rw [isClosedUnder_iff_forall]
  intro h hh
  rcases classicalAlpha_step_of_mem env eX eY eU hh with ⟨x', hx'⟩
  rw [hx']
  exact packEnvState_mem_classicalH0_of_mem eX eY eU x' (env.sensor x') (Or.inl rfl)

/-- `H₁` is closed under `classicalBeta`. -/
theorem isClosedUnder_classicalBeta [Zero G] {X' I' : Type*} (ag : ClassicalAgent I U Y)
    (eI : I ↪ (I' → G)) (eY : Y ↪ (Y' → G)) (eU : U ↪ (U' → G)) :
    IsClosedUnder (classicalBeta ag eI eY eU X').step (classicalH1 eI eY eU X') := by
  rw [isClosedUnder_iff_forall]
  intro h hh
  rcases classicalBeta_step_of_mem ag eI eY eU hh with ⟨ι', hι'⟩
  rw [hι']
  exact packAgentState_mem_classicalH1_of_mem eI eY eU ι' (Or.inl rfl) (ag.policy ι')

/-- For all `h ∈ H₀` and `h' ∈ H₁`, `α(h) + β(h')|_A ∈ H₀` over any `AddZeroClass G`,
so the image-shift closure criterion holds directly on `(H₀, α)` and `(H₁, β)`. -/
theorem classicalAlpha_add_extendZero_classicalBeta_mem [AddZeroClass G] {X' I' : Type*}
    (env : ClassicalEnv X U Y) (ag : ClassicalAgent I U Y)
    (eX : X ↪ (X' → G)) (eI : I ↪ (I' → G)) (eY : Y ↪ (Y' → G)) (eU : U ↪ (U' → G))
    {h : ↥(classicalEnvIdx X' I' Y' U') → G} (hh : h ∈ classicalH0 eX eY eU I')
    {h' : ↥(classicalAgentIdx X' I' Y' U') → G} (hh' : h' ∈ classicalH1 eI eY eU X') :
    (classicalAlpha env eX eY eU I').step h +
      extendZero (classicalEnvIdx X' I' Y' U') ((classicalBeta ag eI eY eU X').step h') ∈
        classicalH0 eX eY eU I' := by
  rcases classicalAlpha_step_of_mem env eX eY eU hh with ⟨x', hx'⟩
  rcases classicalBeta_step_of_mem ag eI eY eU hh' with ⟨ι', hι'⟩
  rw [hx', hι', extendZero_classicalEnvIdx_packAgentState, packEnvState_add,
    add_zero, add_zero, zero_add]
  exact packEnvState_mem_classicalH0_of_mem eX eY eU x' (env.sensor x')
    (Or.inr ⟨ag.policy ι', rfl⟩)

/-- For all `h ∈ H₀` and `h' ∈ H₁`, `α(h)|_B + β(h') ∈ H₁` over any `AddZeroClass G`. -/
theorem extendZero_classicalAlpha_add_classicalBeta_mem [AddZeroClass G] {X' I' : Type*}
    (env : ClassicalEnv X U Y) (ag : ClassicalAgent I U Y)
    (eX : X ↪ (X' → G)) (eI : I ↪ (I' → G)) (eY : Y ↪ (Y' → G)) (eU : U ↪ (U' → G))
    {h : ↥(classicalEnvIdx X' I' Y' U') → G} (hh : h ∈ classicalH0 eX eY eU I')
    {h' : ↥(classicalAgentIdx X' I' Y' U') → G} (hh' : h' ∈ classicalH1 eI eY eU X') :
    extendZero (classicalAgentIdx X' I' Y' U') ((classicalAlpha env eX eY eU I').step h) +
      (classicalBeta ag eI eY eU X').step h' ∈
        classicalH1 eI eY eU X' := by
  rcases classicalAlpha_step_of_mem env eX eY eU hh with ⟨x', hx'⟩
  rcases classicalBeta_step_of_mem ag eI eY eU hh' with ⟨ι', hι'⟩
  rw [hx', hι', extendZero_classicalAgentIdx_packEnvState, packAgentState_add,
    zero_add, add_zero, zero_add]
  exact packAgentState_mem_classicalH1_of_mem eI eY eU ι'
    (Or.inr ⟨env.sensor x', rfl⟩) (ag.policy ι')

/-- The coupled classical state subset `H₀ * H₁` is closed under `α * β` over any
`AddZeroClass G`. -/
theorem isClosedUnder_classicalCouple [AddZeroClass G] {X' I' : Type*}
    (env : ClassicalEnv X U Y) (ag : ClassicalAgent I U Y)
    (eX : X ↪ (X' → G)) (eI : I ↪ (I' → G)) (eY : Y ↪ (Y' → G)) (eU : U ↪ (U' → G)) :
    IsClosedUnder
      (addCoupleCover (classicalEnvIdx X' I' Y' U') (classicalAgentIdx X' I' Y' U')
        (classicalEnvIdx_union_classicalAgentIdx X' I' Y' U')
        (classicalAlpha env eX eY eU I') (classicalBeta ag eI eY eU X')).step
      (coupleCoverMem (classicalEnvIdx X' I' Y' U') (classicalAgentIdx X' I' Y' U')
        (classicalH0 eX eY eU I') (classicalH1 eI eY eU X')) :=
  isClosedUnder_addCoupleCover_of_image_shift
    (classicalEnvIdx X' I' Y' U') (classicalAgentIdx X' I' Y' U')
    (classicalEnvIdx_union_classicalAgentIdx X' I' Y' U')
    (classicalAlpha env eX eY eU I') (classicalBeta ag eI eY eU X')
    (fun _ hh _ hh' ↦ classicalAlpha_add_extendZero_classicalBeta_mem env ag eX eI eY eU hh hh')
    (fun _ hh _ hh' ↦ extendZero_classicalAlpha_add_classicalBeta_mem env ag eX eI eY eU hh hh')

/-- Restricted coupled `SubGSystem` `(H₀, α) * (H₁, β)` inside `ClassicalIdx X' I' Y' U' → G`. -/
noncomputable def classicalCoupleSubSystem [AddZeroClass G] {X' I' : Type*}
    (env : ClassicalEnv X U Y) (ag : ClassicalAgent I U Y)
    (eX : X ↪ (X' → G)) (eI : I ↪ (I' → G)) (eY : Y ↪ (Y' → G)) (eU : U ↪ (U' → G)) :
    SubGSystem G (ClassicalIdx X' I' Y' U') :=
  SubGSystem.addCoupleCoverOfImageShift
    (classicalEnvIdx X' I' Y' U') (classicalAgentIdx X' I' Y' U')
    (classicalEnvIdx_union_classicalAgentIdx X' I' Y' U')
    (classicalAlpha env eX eY eU I') (classicalBeta ag eI eY eU X')
    (fun _ hh _ hh' ↦ classicalAlpha_add_extendZero_classicalBeta_mem env ag eX eI eY eU hh hh')
    (fun _ hh _ hh' ↦ extendZero_classicalAlpha_add_classicalBeta_mem env ag eX eI eY eU hh hh')

/-- Definitional unfolding of `classicalCoupleSubSystem`. -/
theorem classicalCoupleSubSystem_def [AddZeroClass G] {X' I' : Type*}
    (env : ClassicalEnv X U Y) (ag : ClassicalAgent I U Y)
    (eX : X ↪ (X' → G)) (eI : I ↪ (I' → G)) (eY : Y ↪ (Y' → G)) (eU : U ↪ (U' → G)) :
    classicalCoupleSubSystem env ag eX eI eY eU =
      SubGSystem.addCoupleCoverOfImageShift
        (classicalEnvIdx X' I' Y' U') (classicalAgentIdx X' I' Y' U')
        (classicalEnvIdx_union_classicalAgentIdx X' I' Y' U')
        (classicalAlpha env eX eY eU I') (classicalBeta ag eI eY eU X')
        (fun _ hh _ hh' ↦
          classicalAlpha_add_extendZero_classicalBeta_mem env ag eX eI eY eU hh hh')
        (fun _ hh _ hh' ↦
          extendZero_classicalAlpha_add_classicalBeta_mem env ag eX eI eY eU hh hh') :=
  rfl

@[simp]
theorem classicalCoupleSubSystem_carrier [AddZeroClass G] {X' I' : Type*}
    (env : ClassicalEnv X U Y) (ag : ClassicalAgent I U Y)
    (eX : X ↪ (X' → G)) (eI : I ↪ (I' → G)) (eY : Y ↪ (Y' → G)) (eU : U ↪ (U' → G)) :
    (classicalCoupleSubSystem env ag eX eI eY eU).carrier =
      coupleCoverMem (classicalEnvIdx X' I' Y' U') (classicalAgentIdx X' I' Y' U')
        (classicalH0 eX eY eU I') (classicalH1 eI eY eU X') :=
  rfl

@[simp]
theorem coe_classicalCoupleSubSystem_step [AddZeroClass G] {X' I' : Type*}
    (env : ClassicalEnv X U Y) (ag : ClassicalAgent I U Y)
    (eX : X ↪ (X' → G)) (eI : I ↪ (I' → G)) (eY : Y ↪ (Y' → G)) (eU : U ↪ (U' → G))
    (x : (classicalCoupleSubSystem env ag eX eI eY eU).carrier) :
    ((classicalCoupleSubSystem env ag eX eI eY eU).step x : ClassicalIdx X' I' Y' U' → G) =
      (addCoupleCover (classicalEnvIdx X' I' Y' U') (classicalAgentIdx X' I' Y' U')
        (classicalEnvIdx_union_classicalAgentIdx X' I' Y' U')
        (classicalAlpha env eX eY eU I') (classicalBeta ag eI eY eU X')).step x.1 :=
  rfl

/-- Canonical `ZMod 2` instantiation of `classicalCoupleSubSystem` requiring no external
embedding hypotheses on `X, I, U, Y`. -/
noncomputable def classicalCoupleSubSystemZMod2
    (env : ClassicalEnv X U Y) (ag : ClassicalAgent I U Y) :
    SubGSystem (ZMod 2) (ClassicalIdx X I Y U) :=
  classicalCoupleSubSystem env ag
    (indicatorZMod2Emb X) (indicatorZMod2Emb I) (indicatorZMod2Emb Y) (indicatorZMod2Emb U)

/-- Definitional unfolding of `classicalCoupleSubSystemZMod2`. -/
theorem classicalCoupleSubSystemZMod2_def
    (env : ClassicalEnv X U Y) (ag : ClassicalAgent I U Y) :
    classicalCoupleSubSystemZMod2 env ag =
      classicalCoupleSubSystem env ag
        (indicatorZMod2Emb X) (indicatorZMod2Emb I) (indicatorZMod2Emb Y) (indicatorZMod2Emb U) :=
  rfl

@[simp]
theorem classicalCoupleSubSystemZMod2_carrier
    (env : ClassicalEnv X U Y) (ag : ClassicalAgent I U Y) :
    (classicalCoupleSubSystemZMod2 env ag).carrier =
      coupleCoverMem (classicalEnvIdx X I Y U) (classicalAgentIdx X I Y U)
        (classicalH0 (indicatorZMod2Emb X) (indicatorZMod2Emb Y) (indicatorZMod2Emb U) I)
        (classicalH1 (indicatorZMod2Emb I) (indicatorZMod2Emb Y) (indicatorZMod2Emb U) X) :=
  rfl

@[simp]
theorem coe_classicalCoupleSubSystemZMod2_step
    (env : ClassicalEnv X U Y) (ag : ClassicalAgent I U Y)
    (x : (classicalCoupleSubSystemZMod2 env ag).carrier) :
    ((classicalCoupleSubSystemZMod2 env ag).step x : ClassicalIdx X I Y U → ZMod 2) =
      (addCoupleCover (classicalEnvIdx X I Y U) (classicalAgentIdx X I Y U)
        (classicalEnvIdx_union_classicalAgentIdx X I Y U)
        (classicalAlpha env (indicatorZMod2Emb X) (indicatorZMod2Emb Y) (indicatorZMod2Emb U) I)
        (classicalBeta ag (indicatorZMod2Emb I) (indicatorZMod2Emb Y) (indicatorZMod2Emb U) X)).step
        x.1 :=
  rfl

end EmbeddedClassical

/-! ### 4. Synchronous Dynamics Equivalence and Section 2.1 Comparison -/

section SyncAndComparison

variable {G X I U Y X' I' Y' U' : Type*}

/-- Pointwise evaluation of `(α * β)` on a packed classical state `(x, ι, y, u)`. -/
theorem classicalCouple_step_packGlobalState [AddZeroClass G]
    (env : ClassicalEnv X U Y) (ag : ClassicalAgent I U Y)
    (eX : X ↪ (X' → G)) (eI : I ↪ (I' → G)) (eY : Y ↪ (Y' → G)) (eU : U ↪ (U' → G))
    (x : X) (ι : I) (y : Y) (u : U) :
    (addCoupleCover (classicalEnvIdx X' I' Y' U') (classicalAgentIdx X' I' Y' U')
      (classicalEnvIdx_union_classicalAgentIdx X' I' Y' U')
      (classicalAlpha env eX eY eU I') (classicalBeta ag eI eY eU X')).step
        (packGlobalState (eX x) (eI ι) (eY y) (eU u)) =
      packGlobalState (eX (env.transition x u)) (eI (ag.internal ι y))
        (eY (env.sensor (env.transition x u))) (eU (ag.policy (ag.internal ι y))) := by
  apply funext
  intro z
  rcases z with (x' | ι') | (y' | u')
  · have hz : (Sum.inl (Sum.inl x') : ClassicalIdx X' I' Y' U') ∈
        classicalEnvIdx X' I' Y' U' \ classicalAgentIdx X' I' Y' U' :=
      ⟨mem_classicalEnvIdx_inl_inl x', notMem_classicalAgentIdx_inl_inl x'⟩
    rw [addCoupleCover_apply_of_mem_sdiff _ _ _ _ _ _ hz,
      restrictSet_classicalEnvIdx_packGlobalState, classicalAlpha_step_pack]
    rfl
  · have hz : (Sum.inl (Sum.inr ι') : ClassicalIdx X' I' Y' U') ∈
        classicalAgentIdx X' I' Y' U' \ classicalEnvIdx X' I' Y' U' :=
      ⟨mem_classicalAgentIdx_inl_inr ι', notMem_classicalEnvIdx_inl_inr ι'⟩
    rw [addCoupleCover_apply_of_mem_sdiff_right _ _ _ _ _ _ hz,
      restrictSet_classicalAgentIdx_packGlobalState, classicalBeta_step_pack]
    rfl
  · have hz : (Sum.inr (Sum.inl y') : ClassicalIdx X' I' Y' U') ∈
        classicalEnvIdx X' I' Y' U' ∩ classicalAgentIdx X' I' Y' U' :=
      ⟨mem_classicalEnvIdx_inr (Sum.inl y'), mem_classicalAgentIdx_inr (Sum.inl y')⟩
    rw [addCoupleCover_apply_of_mem_inter _ _ _ _ _ _ hz,
      restrictSet_classicalEnvIdx_packGlobalState, restrictSet_classicalAgentIdx_packGlobalState,
      classicalAlpha_step_pack, classicalBeta_step_pack]
    simp only [packEnvState_inr_inl, packAgentState_inr_inl, Pi.zero_apply, add_zero,
      packGlobalState_inr_inl]
  · have hz : (Sum.inr (Sum.inr u') : ClassicalIdx X' I' Y' U') ∈
        classicalEnvIdx X' I' Y' U' ∩ classicalAgentIdx X' I' Y' U' :=
      ⟨mem_classicalEnvIdx_inr (Sum.inr u'), mem_classicalAgentIdx_inr (Sum.inr u')⟩
    rw [addCoupleCover_apply_of_mem_inter _ _ _ _ _ _ hz,
      restrictSet_classicalEnvIdx_packGlobalState, restrictSet_classicalAgentIdx_packGlobalState,
      classicalAlpha_step_pack, classicalBeta_step_pack]
    simp only [packEnvState_inr_inr, packAgentState_inr_inr, Pi.zero_apply, zero_add,
      packGlobalState_inr_inr]

/-- Synchronous agent-environment transition `I × X → I × X`:
from `(ι, x)`, update the internal state using the *current* sensor reading `env.sensor x` and
the external state using `ag.policy ι`. -/
def classicalSyncStep (env : ClassicalEnv X U Y) (ag : ClassicalAgent I U Y) :
    I × X → I × X
  | (ι, x) => (ag.internal ι (env.sensor x), env.transition x (ag.policy ι))

/-- Definitional unfolding of `classicalSyncStep`. -/
theorem classicalSyncStep_def (env : ClassicalEnv X U Y) (ag : ClassicalAgent I U Y)
    (ι : I) (x : X) :
    classicalSyncStep env ag (ι, x) =
      (ag.internal ι (env.sensor x), env.transition x (ag.policy ι)) :=
  rfl

@[simp]
theorem classicalSyncStep_fst (env : ClassicalEnv X U Y) (ag : ClassicalAgent I U Y) (p : I × X) :
    (classicalSyncStep env ag p).1 = ag.internal p.1 (env.sensor p.2) :=
  rfl

@[simp]
theorem classicalSyncStep_snd (env : ClassicalEnv X U Y) (ag : ClassicalAgent I U Y) (p : I × X) :
    (classicalSyncStep env ag p).2 = env.transition p.2 (ag.policy p.1) :=
  rfl

/-- Canonical embedding of `(ι, x) : I × X` into the synchronized slice
`{(x, ι, h(x), π(ι))}` of `classicalCoupleSubSystem`. -/
def classicalSyncEmbed [AddZeroClass G]
    (env : ClassicalEnv X U Y) (ag : ClassicalAgent I U Y)
    (eX : X ↪ (X' → G)) (eI : I ↪ (I' → G)) (eY : Y ↪ (Y' → G)) (eU : U ↪ (U' → G))
    (p : I × X) : (classicalCoupleSubSystem env ag eX eI eY eU).carrier :=
  ⟨packGlobalState (eX p.2) (eI p.1) (eY (env.sensor p.2)) (eU (ag.policy p.1)),
    packGlobalState_mem_coupleCoverMem eX eI eY eU p.2 p.1 (env.sensor p.2) (ag.policy p.1)⟩

/-- Definitional unfolding of `classicalSyncEmbed`. -/
theorem classicalSyncEmbed_def [AddZeroClass G]
    (env : ClassicalEnv X U Y) (ag : ClassicalAgent I U Y)
    (eX : X ↪ (X' → G)) (eI : I ↪ (I' → G)) (eY : Y ↪ (Y' → G)) (eU : U ↪ (U' → G))
    (p : I × X) :
    (classicalSyncEmbed env ag eX eI eY eU p : ClassicalIdx X' I' Y' U' → G) =
      packGlobalState (eX p.2) (eI p.1) (eY (env.sensor p.2)) (eU (ag.policy p.1)) :=
  rfl

/-- `classicalSyncEmbed` is injective on `I × X`. -/
theorem classicalSyncEmbed_injective [AddZeroClass G]
    (env : ClassicalEnv X U Y) (ag : ClassicalAgent I U Y)
    (eX : X ↪ (X' → G)) (eI : I ↪ (I' → G)) (eY : Y ↪ (Y' → G)) (eU : U ↪ (U' → G)) :
    Function.Injective (classicalSyncEmbed env ag eX eI eY eU) := by
  intro ⟨ι₁, x₁⟩ ⟨ι₂, x₂⟩ h
  have hval := congrArg Subtype.val h
  rcases packGlobalState_inj.mp hval with ⟨hx, hι, _, _⟩
  exact Prod.ext (eI.injective hι) (eX.injective hx)

/-- One step of `classicalCoupleSubSystem` from any packed state `(x, ι, y, u)` lands in the
synchronized slice `classicalSyncEmbed`. -/
theorem classicalCoupleSubSystem_step_mem_syncSlice [AddZeroClass G]
    (env : ClassicalEnv X U Y) (ag : ClassicalAgent I U Y)
    (eX : X ↪ (X' → G)) (eI : I ↪ (I' → G)) (eY : Y ↪ (Y' → G)) (eU : U ↪ (U' → G))
    (x : X) (ι : I) (y : Y) (u : U) :
    (classicalCoupleSubSystem env ag eX eI eY eU).step
      ⟨packGlobalState (eX x) (eI ι) (eY y) (eU u),
        packGlobalState_mem_coupleCoverMem eX eI eY eU x ι y u⟩ =
      classicalSyncEmbed env ag eX eI eY eU (ag.internal ι y, env.transition x u) := by
  apply Subtype.ext
  rw [coe_classicalCoupleSubSystem_step, classicalCouple_step_packGlobalState,
    classicalSyncEmbed_def]

/-- Exact one-step equivariance of `classicalCoupleSubSystem` with `classicalSyncStep` on the
synchronized slice. -/
theorem classicalCoupleSubSystem_step_sync [AddZeroClass G]
    (env : ClassicalEnv X U Y) (ag : ClassicalAgent I U Y)
    (eX : X ↪ (X' → G)) (eI : I ↪ (I' → G)) (eY : Y ↪ (Y' → G)) (eU : U ↪ (U' → G))
    (p : I × X) :
    (classicalCoupleSubSystem env ag eX eI eY eU).step
      (classicalSyncEmbed env ag eX eI eY eU p) =
        classicalSyncEmbed env ag eX eI eY eU (classicalSyncStep env ag p) :=
  classicalCoupleSubSystem_step_mem_syncSlice env ag eX eI eY eU
    p.2 p.1 (env.sensor p.2) (ag.policy p.1)

/-- Multi-step equivariance: iterating `classicalCoupleSubSystem.step` on the synchronized slice
is conjugated to iterating `classicalSyncStep env ag`. -/
theorem classicalCoupleSubSystem_iterate_sync [AddZeroClass G]
    (env : ClassicalEnv X U Y) (ag : ClassicalAgent I U Y)
    (eX : X ↪ (X' → G)) (eI : I ↪ (I' → G)) (eY : Y ↪ (Y' → G)) (eU : U ↪ (U' → G))
    (n : ℕ) (p : I × X) :
    ((classicalCoupleSubSystem env ag eX eI eY eU).step^[n])
      (classicalSyncEmbed env ag eX eI eY eU p) =
        classicalSyncEmbed env ag eX eI eY eU ((classicalSyncStep env ag)^[n] p) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
        classicalCoupleSubSystem_step_sync, ih]

/-- Under the canonical `ZMod 2` indicator embedding on `Bool` (`|U| = 2`, `|Y| = 2`), both
mutual shift-closure hypotheses (`H₀` closed under `+ β(h')|_A` and `H₁` closed under
`+ α(h)|_B`) fail for `(classicalH0, classicalAlpha)` and `(classicalH1, classicalBeta)`, even
though `H₀ * H₁` remains closed under `α * β` (`isClosedUnder_classicalCouple`). -/
theorem lemma2_cond1_fails_on_classical_ZMod2 :
    ∃ (env : ClassicalEnv Bool Bool Bool) (ag : ClassicalAgent Bool Bool Bool),
      (¬ ∀ h' ∈ classicalH1 (indicatorZMod2Emb Bool) (indicatorZMod2Emb Bool)
          (indicatorZMod2Emb Bool) Bool,
        IsClosedUnder
          (fun h ↦ h + extendZero (classicalEnvIdx Bool Bool Bool Bool)
            ((classicalBeta ag (indicatorZMod2Emb Bool) (indicatorZMod2Emb Bool)
              (indicatorZMod2Emb Bool) Bool).step h'))
          (classicalH0 (indicatorZMod2Emb Bool) (indicatorZMod2Emb Bool)
            (indicatorZMod2Emb Bool) Bool)) ∧
      (¬ ∀ h ∈ classicalH0 (indicatorZMod2Emb Bool) (indicatorZMod2Emb Bool)
          (indicatorZMod2Emb Bool) Bool,
        IsClosedUnder
          (fun h' ↦ h' + extendZero (classicalAgentIdx Bool Bool Bool Bool)
            ((classicalAlpha env (indicatorZMod2Emb Bool) (indicatorZMod2Emb Bool)
              (indicatorZMod2Emb Bool) Bool).step h))
          (classicalH1 (indicatorZMod2Emb Bool) (indicatorZMod2Emb Bool)
            (indicatorZMod2Emb Bool) Bool)) ∧
      IsClosedUnder
        (addCoupleCover (classicalEnvIdx Bool Bool Bool Bool)
          (classicalAgentIdx Bool Bool Bool Bool)
          (classicalEnvIdx_union_classicalAgentIdx Bool Bool Bool Bool)
          (classicalAlpha env (indicatorZMod2Emb Bool) (indicatorZMod2Emb Bool)
            (indicatorZMod2Emb Bool) Bool)
          (classicalBeta ag (indicatorZMod2Emb Bool) (indicatorZMod2Emb Bool)
            (indicatorZMod2Emb Bool) Bool)).step
        (coupleCoverMem (classicalEnvIdx Bool Bool Bool Bool)
          (classicalAgentIdx Bool Bool Bool Bool)
          (classicalH0 (indicatorZMod2Emb Bool) (indicatorZMod2Emb Bool)
            (indicatorZMod2Emb Bool) Bool)
          (classicalH1 (indicatorZMod2Emb Bool) (indicatorZMod2Emb Bool)
            (indicatorZMod2Emb Bool) Bool)) := by
  let e := indicatorZMod2Emb Bool
  let env : ClassicalEnv Bool Bool Bool := ⟨fun _ _ ↦ true, fun x ↦ x⟩
  let ag : ClassicalAgent Bool Bool Bool := ⟨fun _ _ ↦ true, fun _ ↦ true⟩
  refine ⟨env, ag, ?_, ?_, isClosedUnder_classicalCouple env ag e e e e⟩
  · intro hcond
    let h : ↥(classicalEnvIdx Bool Bool Bool Bool) → ZMod 2 :=
      packEnvState (e false) (e false) (e false)
    let h' : ↥(classicalAgentIdx Bool Bool Bool Bool) → ZMod 2 :=
      packAgentState (e false) (e false) (e false)
    have hh : h ∈ classicalH0 e e e Bool :=
      packEnvState_mem_classicalH0_of_mem e e e false false (Or.inr ⟨false, rfl⟩)
    have hh' : h' ∈ classicalH1 e e e Bool :=
      packAgentState_mem_classicalH1_of_mem e e e false (Or.inr ⟨false, rfl⟩) false
    have hsum := (isClosedUnder_iff_forall _ _).mp (hcond h' hh') h hh
    rcases hsum with ⟨x₀, y₀, gu₀, hgu₀, hEq⟩
    have hval_false :
        (h + extendZero (classicalEnvIdx Bool Bool Bool Bool)
          ((classicalBeta ag e e e Bool).step h'))
          ⟨Sum.inr (Sum.inr false), mem_classicalEnvIdx_inr (Sum.inr false)⟩ = 1 := by
      dsimp only [h, h']
      rw [classicalBeta_step_pack, extendZero_classicalEnvIdx_packAgentState, packEnvState_add,
        packEnvState_inr_inr, Pi.add_apply]
      change e false false + e true false = 1
      simp [e]
    have hval_true :
        (h + extendZero (classicalEnvIdx Bool Bool Bool Bool)
          ((classicalBeta ag e e e Bool).step h'))
          ⟨Sum.inr (Sum.inr true), mem_classicalEnvIdx_inr (Sum.inr true)⟩ = 1 := by
      dsimp only [h, h']
      rw [classicalBeta_step_pack, extendZero_classicalEnvIdx_packAgentState, packEnvState_add,
        packEnvState_inr_inr, Pi.add_apply]
      change e false true + e true true = 1
      simp [e]
    rw [hEq, packEnvState_inr_inr] at hval_false hval_true
    rcases hgu₀ with rfl | ⟨u₀, rfl⟩
    · exact absurd hval_false (by decide)
    · cases u₀
      · rw [indicatorZMod2Emb_apply, indicatorZMod2_apply_of_ne (by decide)] at hval_true
        exact absurd hval_true (by decide)
      · rw [indicatorZMod2Emb_apply, indicatorZMod2_apply_of_ne (by decide)] at hval_false
        exact absurd hval_false (by decide)
  · intro hcond
    let h : ↥(classicalEnvIdx Bool Bool Bool Bool) → ZMod 2 :=
      packEnvState (e false) (e false) (e false)
    let h' : ↥(classicalAgentIdx Bool Bool Bool Bool) → ZMod 2 :=
      packAgentState (e false) (e false) (e false)
    have hh : h ∈ classicalH0 e e e Bool :=
      packEnvState_mem_classicalH0_of_mem e e e false false (Or.inr ⟨false, rfl⟩)
    have hh' : h' ∈ classicalH1 e e e Bool :=
      packAgentState_mem_classicalH1_of_mem e e e false (Or.inr ⟨false, rfl⟩) false
    have hsum := (isClosedUnder_iff_forall _ _).mp (hcond h hh) h' hh'
    rcases hsum with ⟨ι₀, gy₀, u₀, hgy₀, hEq⟩
    have hval_false :
        (h' + extendZero (classicalAgentIdx Bool Bool Bool Bool)
          ((classicalAlpha env e e e Bool).step h))
          ⟨Sum.inr (Sum.inl false), mem_classicalAgentIdx_inr (Sum.inl false)⟩ = 1 := by
      dsimp only [h, h']
      rw [classicalAlpha_step_pack, extendZero_classicalAgentIdx_packEnvState, packAgentState_add,
        packAgentState_inr_inl, Pi.add_apply]
      change e false false + e true false = 1
      simp [e]
    have hval_true :
        (h' + extendZero (classicalAgentIdx Bool Bool Bool Bool)
          ((classicalAlpha env e e e Bool).step h))
          ⟨Sum.inr (Sum.inl true), mem_classicalAgentIdx_inr (Sum.inl true)⟩ = 1 := by
      dsimp only [h, h']
      rw [classicalAlpha_step_pack, extendZero_classicalAgentIdx_packEnvState, packAgentState_add,
        packAgentState_inr_inl, Pi.add_apply]
      change e false true + e true true = 1
      simp [e]
    rw [hEq, packAgentState_inr_inl] at hval_false hval_true
    rcases hgy₀ with rfl | ⟨y₀, rfl⟩
    · exact absurd hval_false (by decide)
    · cases y₀
      · rw [indicatorZMod2Emb_apply, indicatorZMod2_apply_of_ne (by decide)] at hval_true
        exact absurd hval_true (by decide)
      · rw [indicatorZMod2Emb_apply, indicatorZMod2_apply_of_ne (by decide)] at hval_false
        exact absurd hval_false (by decide)

/-- Under the canonical `ZMod 2` embedding on `Bool`, `classicalCoupleSubSystemZMod2` differs from
sequential `classicalCoupledStep`, both in one step on the synchronized slice and across two steps
from *any* choice of initial `(y₀, u₀)`. -/
theorem classicalCouple_ne_classicalCoupledStep_counterexample :
    ∃ (env : ClassicalEnv Bool Bool Bool) (ag : ClassicalAgent Bool Bool Bool)
      (ι₀ x₀ : Bool),
      ((classicalCoupleSubSystemZMod2 env ag).step
          (classicalSyncEmbed env ag (indicatorZMod2Emb Bool) (indicatorZMod2Emb Bool)
            (indicatorZMod2Emb Bool) (indicatorZMod2Emb Bool) (ι₀, x₀)) :
          ClassicalIdx Bool Bool Bool Bool → ZMod 2) ≠
        (classicalSyncEmbed env ag (indicatorZMod2Emb Bool) (indicatorZMod2Emb Bool)
          (indicatorZMod2Emb Bool) (indicatorZMod2Emb Bool)
          (classicalCoupledStep env ag (ι₀, x₀)) :
          ClassicalIdx Bool Bool Bool Bool → ZMod 2) ∧
      ∀ (y₀ u₀ : Bool),
        let init : (classicalCoupleSubSystemZMod2 env ag).carrier :=
          ⟨packGlobalState (indicatorZMod2Emb Bool x₀) (indicatorZMod2Emb Bool ι₀)
            (indicatorZMod2Emb Bool y₀) (indicatorZMod2Emb Bool u₀),
            packGlobalState_mem_coupleCoverMem (indicatorZMod2Emb Bool) (indicatorZMod2Emb Bool)
              (indicatorZMod2Emb Bool) (indicatorZMod2Emb Bool) x₀ ι₀ y₀ u₀⟩
        let seq2 := (classicalCoupledStep env ag)^[2] (ι₀, x₀)
        (((classicalCoupleSubSystemZMod2 env ag).step^[2]) init :
            ClassicalIdx Bool Bool Bool Bool → ZMod 2) (Sum.inl (Sum.inr seq2.1)) ≠
          indicatorZMod2Emb Bool seq2.1 (seq2.1) := by
  let env : ClassicalEnv Bool Bool Bool := ⟨fun x _ ↦ !x, fun x ↦ x⟩
  let ag : ClassicalAgent Bool Bool Bool := ⟨fun _ y ↦ y, fun ι ↦ ι⟩
  refine ⟨env, ag, false, false, ?_, ?_⟩
  · intro hEq
    have hstep := classicalCoupleSubSystem_step_sync env ag
      (indicatorZMod2Emb Bool) (indicatorZMod2Emb Bool)
      (indicatorZMod2Emb Bool) (indicatorZMod2Emb Bool) (false, false)
    change ((classicalCoupleSubSystem env ag (indicatorZMod2Emb Bool) (indicatorZMod2Emb Bool)
      (indicatorZMod2Emb Bool) (indicatorZMod2Emb Bool)).step _ :
        ClassicalIdx Bool Bool Bool Bool → ZMod 2) = _ at hEq
    rw [hstep] at hEq
    have hinj := classicalSyncEmbed_injective env ag
      (indicatorZMod2Emb Bool) (indicatorZMod2Emb Bool)
      (indicatorZMod2Emb Bool) (indicatorZMod2Emb Bool) (Subtype.ext hEq)
    have hfst := congrArg Prod.fst hinj
    simp [env, ag] at hfst
  · intro y₀ u₀
    let e := indicatorZMod2Emb Bool
    let init : (classicalCoupleSubSystemZMod2 env ag).carrier :=
      ⟨packGlobalState (e false) (e false) (e y₀) (e u₀),
        packGlobalState_mem_coupleCoverMem e e e e false false y₀ u₀⟩
    let s₁ : (classicalCoupleSubSystemZMod2 env ag).carrier :=
      classicalSyncEmbed env ag e e e e (y₀, true)
    have h1 : (classicalCoupleSubSystemZMod2 env ag).step init = s₁ := by
      apply Subtype.ext
      rw [coe_classicalCoupleSubSystemZMod2_step, classicalCouple_step_packGlobalState,
        classicalSyncEmbed_def]
      simp only [env, ag, Bool.not_false]
      rfl
    have h2 : ((classicalCoupleSubSystemZMod2 env ag).step^[2]) init =
        classicalSyncEmbed env ag e e e e (true, false) := by
      rw [Function.iterate_succ_apply, Function.iterate_one, h1]
      apply Subtype.ext
      rw [coe_classicalCoupleSubSystemZMod2_step]
      dsimp only [s₁]
      rw [classicalSyncEmbed_def, classicalCouple_step_packGlobalState, classicalSyncEmbed_def]
      simp only [env, ag]
      rfl
    have hseq2 : (classicalCoupledStep env ag)^[2] (false, false) = (false, false) := by
      simp [Function.iterate_succ_apply, env, ag]
    dsimp only
    rw [h2, hseq2, classicalSyncEmbed_def]
    simp only [packGlobalState_inl_inr, e, indicatorZMod2Emb_apply,
      indicatorZMod2_apply_of_ne (by decide : (false : Bool) ≠ true), indicatorZMod2_apply_self]
    decide

end SyncAndComparison

end Papers.arxiv_2501_04125
