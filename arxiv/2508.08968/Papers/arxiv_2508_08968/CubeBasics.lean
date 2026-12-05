module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Niepel, "Parseval-type identities
   for Gowers uniformity norms in finite abelian groups", arXiv:2508.08968,
   https://arxiv.org/abs/2508.08968. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.Finset.Powerset

/-!
# Higher-Degree Cubes in Abelian Groups

Formalization of the first half of Section 2 ("Higher Degree Cubes") of Martin Niepel's
*Parseval-type identities for Gowers uniformity norms in finite abelian groups*
(`arXiv:2508.08968`): binary cubes, coordinate and subset projections/inclusions, face
restrictions, complementary pullbacks, boundary operators, order-independence, Gray-code alternating
sums, higher-degree cube subgroups $\mathcal{P}^{A,l}(G)$, explicit degrees `-1`/`0`/`1`, and cube
symmetries.

## Main declarations

* `cubeWeight`, `projCoord`, `projCompl`, `faceIncl`, `cubeSplitEquiv`, `projSub`, `projSubCompl`,
  `faceSubIncl`, `cubeSplitSubEquiv`, `faceRestrict`, `faceSubRestrict`, `pullbackCompl`,
  `pullbackSubCompl`: binary cube weights, projections, face inclusions, and cube maps.
* `boundaryCoord`, `boundaryCoord_comm`, `boundarySub`, `boundarySub_apply_gray`,
  `boundarySub_union`, `iteratedBoundary`, `iteratedBoundary_eq_boundarySub`:
  coordinate and subset boundary operators, order-independence, and Gray-code alternating sums.
* `higherDegreeCube`, `higherDegreeCubeFin`, `mem_higherDegreeCube_iff_forall_lt`,
  `higherDegreeCube_mono`, `mem_higherDegreeCube_zero_iff`, `mem_higherDegreeCube_one_iff`,
  `permCubeEquiv`, `higherDegreeCubeCongr`, `flipCubeEquiv`, `swapCoordEquiv`:
  higher-degree cube filtration, degree `-1`/`0`/`1` characterizations, and
  $S_A \ltimes (\mathbb{Z}/2\mathbb{Z})^A$ cube symmetries.

## Source correspondence

* `main.tex` (`\label{sec:HDC}`, Section 2):
  * Cube projections and inclusions: `cubeWeight`, `projCoord`, `projCompl`, `faceIncl`,
    `projSub`, `projSubCompl`, `faceSubIncl`, `cubeSplitEquiv`, `cubeSplitSubEquiv`.
  * Boundary operators and eq. `\eqref{gray}`: `boundaryCoord`, `boundaryCoord_comm`,
    `boundarySub`, `boundarySub_apply_gray`, `iteratedBoundary`,
    `iteratedBoundary_eq_boundarySub`.
  * Definition `\ref{def:HDcubes}`, Example 2.2, symmetries, and filtration `\eqref{Pfilter}`:
    `higherDegreeCube`, `higherDegreeCubeFin`, `mem_higherDegreeCube_neg_one_iff`,
    `mem_higherDegreeCube_zero_iff`, `mem_higherDegreeCube_one_iff`, `higherDegreeCubeCongr`,
    `flipCubeEquiv_mem_higherDegreeCube_iff`, `swapCoordEquiv_mem_higherDegreeCube_iff`,
    `higherDegreeCube_mono`.

## Formalization Notes

None.
-/

public section

open Finset
open scoped BigOperators

namespace Papers.arxiv_2508_08968

/-! ### Private Algebraic and Combinatorial Helpers -/

section Helpers

private lemma negOnePow_zsmul_zero_add {G : Type*} [AddCommGroup G] (a b : ℕ) (x : G) :
    (-1 : ℤ) ^ a • ((-1 : ℤ) ^ (a + b) • x) = (-1 : ℤ) ^ b • x := by
  rw [← mul_zsmul, ← pow_add, show a + (a + b) = 2 * a + b by omega, pow_add, pow_mul]
  simp

private lemma negOnePow_zsmul_add_one {G : Type*} [AddCommGroup G] (a : ℕ) (x : G) :
    (-1 : ℤ) ^ (a + 1) • x = -((-1 : ℤ) ^ a • x) := by
  rw [pow_succ, mul_zsmul, neg_one_zsmul, zsmul_neg]

private lemma negOnePow_zsmul_eq_zero_iff {G : Type*} [AddCommGroup G] (a : ℕ) (x : G) :
    (-1 : ℤ) ^ a • x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact zsmul_zero _⟩
  have h' := congrArg ((-1 : ℤ) ^ a • ·) h
  simpa using (negOnePow_zsmul_zero_add a 0 x).symm.trans (by simpa using h')

private lemma zsmul_sum_int {ι G : Type*} (s : Finset ι) (c : ℤ) (f : ι → G)
    [AddCommGroup G] : c • ∑ i ∈ s, f i = ∑ i ∈ s, c • f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, zsmul_add, ih, Finset.sum_insert hi]

private lemma negOnePow_sum_nat {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    (-1 : ℤ) ^ (∑ i ∈ s, f i) = ∏ i ∈ s, (-1 : ℤ) ^ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, pow_add, ih, Finset.prod_insert hi]

private def finsetSplitEquiv {A : Type*} [DecidableEq A] (B : Finset A) :
    A ≃ ↥B ⊕ {a : A // a ∉ B} where
  toFun a := if h : a ∈ B then Sum.inl ⟨a, h⟩ else Sum.inr ⟨a, h⟩
  invFun s := s.elim Subtype.val Subtype.val
  left_inv a := by by_cases h : a ∈ B <;> simp [h]
  right_inv s := by rcases s with ⟨a, ha⟩ | ⟨a, ha⟩ <;> simp [ha]

end Helpers

/-! ### Binary Cubes, Weights, Projections, and Face Inclusions -/

section CubeCombinatorics

/-- The Hamming weight $|\omega| = \#\{a \in A \mid \omega(a) = \mathrm{true}\}$. -/
@[expose] def cubeWeight {A : Type*} [Fintype A] (ω : A → Bool) : ℕ :=
  #{a : A | ω a = true}

/-- Definitional unfolding of `cubeWeight`. -/
lemma cubeWeight_def {A : Type*} [Fintype A] (ω : A → Bool) :
    cubeWeight ω = #{a : A | ω a = true} := rfl

/-- Sum formula for `cubeWeight`. -/
lemma cubeWeight_eq_sum {A : Type*} [Fintype A] (ω : A → Bool) :
    cubeWeight ω = ∑ a : A, if ω a then 1 else 0 := by
  rw [cubeWeight_def, Finset.card_filter]

/-- The all-`false` cube vertex has weight $0$. -/
@[simp, grind =] lemma cubeWeight_false (A : Type*) [Fintype A] :
    cubeWeight (fun _ : A ↦ false) = 0 := by simp [cubeWeight]

/-- The all-`true` cube vertex has weight $|A|$. -/
@[simp, grind =] lemma cubeWeight_true (A : Type*) [Fintype A] :
    cubeWeight (fun _ : A ↦ true) = Fintype.card A := by simp [cubeWeight]

/-- Any vertex of an empty binary cube has weight $0$. -/
@[simp] lemma cubeWeight_of_isEmpty {A : Type*} [Fintype A] [IsEmpty A] (ω : A → Bool) :
    cubeWeight ω = 0 := by simp [cubeWeight]

/-- The weight of a cube vertex is bounded by $|A|$. -/
lemma cubeWeight_le_card {A : Type*} [Fintype A] (ω : A → Bool) :
    cubeWeight ω ≤ Fintype.card A := by
  simpa [cubeWeight] using Finset.card_filter_le (Finset.univ : Finset A) (fun a ↦ ω a = true)

/-- A binary cube vertex has weight $0$ iff it is identically `false`. -/
@[simp, grind =] lemma cubeWeight_eq_zero_iff {A : Type*} [Fintype A] (ω : A → Bool) :
    cubeWeight ω = 0 ↔ ω = fun _ ↦ false := by
  simp [cubeWeight, Finset.filter_eq_empty_iff, funext_iff]

/-- Precomposing by an equivalence preserves `cubeWeight`. -/
lemma cubeWeight_comp_equiv {A A' : Type*} [Fintype A] [Fintype A']
    (e : A' ≃ A) (ω : A → Bool) : cubeWeight (ω ∘ e) = cubeWeight ω := by
  rw [cubeWeight_eq_sum, cubeWeight_eq_sum]
  exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)

/-- Coordinate projection $\pi_i : \{0,1\}^A \to \{0,1\}$. -/
@[expose] def projCoord {A : Type*} (i : A) (ω : A → Bool) : Bool := ω i

/-- Definitional unfolding of `projCoord`. -/
lemma projCoord_def {A : Type*} (i : A) (ω : A → Bool) : projCoord i ω = ω i := rfl

/-- Evaluation of `projCoord`. -/
@[simp, grind =] lemma projCoord_apply {A : Type*} (i : A) (ω : A → Bool) :
    projCoord i ω = ω i := rfl

/-- Complementary projection $\bar{\pi}_i : \{0,1\}^A \to \{0,1\}^{A \setminus \{i\}}$. -/
@[expose] def projCompl {A : Type*} (i : A) (ω : A → Bool) : {a : A // a ≠ i} → Bool :=
  fun a ↦ ω a.1

/-- Definitional unfolding of `projCompl`. -/
lemma projCompl_def {A : Type*} (i : A) (ω : A → Bool) :
    projCompl i ω = fun a ↦ ω a.1 := rfl

/-- Evaluation of `projCompl`. -/
@[simp, grind =] lemma projCompl_apply {A : Type*} (i : A) (ω : A → Bool)
    (a : {a : A // a ≠ i}) : projCompl i ω a = ω a.1 := rfl

/-- Face inclusion $s_i^b : \{0,1\}^{A \setminus \{i\}} \to \{0,1\}^A$. -/
@[expose] def faceIncl {A : Type*} [DecidableEq A] (i : A) (b : Bool)
    (ω' : {a : A // a ≠ i} → Bool) : A → Bool :=
  fun a ↦ if h : a = i then b else ω' ⟨a, h⟩

/-- Definitional unfolding of `faceIncl`. -/
lemma faceIncl_def {A : Type*} [DecidableEq A] (i : A) (b : Bool)
    (ω' : {a : A // a ≠ i} → Bool) :
    faceIncl i b ω' = fun a ↦ if h : a = i then b else ω' ⟨a, h⟩ := rfl

/-- Evaluating `faceIncl i b ω'` at $i$ returns $b$. -/
@[simp, grind =] lemma faceIncl_self {A : Type*} [DecidableEq A] (i : A) (b : Bool)
    (ω' : {a : A // a ≠ i} → Bool) : faceIncl i b ω' i = b := by simp [faceIncl]

/-- Evaluating `faceIncl i b ω'` at $a \ne i$ returns $\omega'(\langle a, h\rangle)$. -/
@[simp, grind =] lemma faceIncl_of_ne {A : Type*} [DecidableEq A] (i : A) (b : Bool)
    (ω' : {a : A // a ≠ i} → Bool) {a : A} (h : a ≠ i) :
    faceIncl i b ω' a = ω' ⟨a, h⟩ := by simp [faceIncl, h]

/-- Left-inverse law $\bar{\pi}_i \circ s_i^b = \mathrm{id}$. -/
@[simp, grind =] lemma projCompl_faceIncl {A : Type*} [DecidableEq A] (i : A) (b : Bool)
    (ω' : {a : A // a ≠ i} → Bool) : projCompl i (faceIncl i b ω') = ω' := by
  ext ⟨a, ha⟩; simp [ha]

/-- Coordinate evaluation $\pi_i(s_i^b(\omega')) = b$. -/
@[grind =] lemma projCoord_faceIncl {A : Type*} [DecidableEq A] (i : A) (b : Bool)
    (ω' : {a : A // a ≠ i} → Bool) : projCoord i (faceIncl i b ω') = b := by
  simp

/-- Reconstruction of $\omega$ from $(\bar{\pi}_i(\omega), \pi_i(\omega))$. -/
@[simp, grind =] lemma faceIncl_projCoord_projCompl {A : Type*} [DecidableEq A] (i : A)
    (ω : A → Bool) : faceIncl i (ω i) (projCompl i ω) = ω := by
  ext a; by_cases ha : a = i <;> simp [ha]

/-- Each face inclusion $s_i^b$ is injective. -/
lemma faceIncl_injective {A : Type*} [DecidableEq A] (i : A) (b : Bool) :
    Function.Injective (faceIncl i b) := fun _ _ h ↦ by
  have h' := congrArg (projCompl i) h; simpa using h'

/-- The image of $s_i^b$ is the fiber $\pi_i^{-1}(b)$. -/
lemma range_faceIncl {A : Type*} [DecidableEq A] (i : A) (b : Bool) :
    Set.range (faceIncl i b) = {ω : A → Bool | ω i = b} := by
  ext ω; refine ⟨fun ⟨ω', h⟩ ↦ h ▸ faceIncl_self i b ω', fun h ↦ ⟨projCompl i ω, ?_⟩⟩
  rw [← h]; exact faceIncl_projCoord_projCompl i ω

/-- Equivalence $\{0,1\}^A \simeq \{0,1\}^{A \setminus \{i\}} \times \{0,1\}$. -/
@[expose] def cubeSplitEquiv {A : Type*} [DecidableEq A] (i : A) :
    (A → Bool) ≃ ({a : A // a ≠ i} → Bool) × Bool where
  toFun ω := (projCompl i ω, ω i)
  invFun p := faceIncl i p.2 p.1
  left_inv ω := faceIncl_projCoord_projCompl i ω
  right_inv p := Prod.ext (projCompl_faceIncl i p.2 p.1) (faceIncl_self i p.2 p.1)

/-- Forward evaluation of `cubeSplitEquiv`. -/
@[simp, grind =] lemma cubeSplitEquiv_apply {A : Type*} [DecidableEq A] (i : A) (ω : A → Bool) :
    cubeSplitEquiv i ω = (projCompl i ω, ω i) := rfl

/-- Inverse evaluation of `cubeSplitEquiv`. -/
@[simp, grind =] lemma cubeSplitEquiv_symm_apply {A : Type*} [DecidableEq A] (i : A)
    (p : ({a : A // a ≠ i} → Bool) × Bool) :
    (cubeSplitEquiv i).symm p = faceIncl i p.2 p.1 := rfl

/-- Weight decomposition under `faceIncl`. -/
@[simp, grind =] lemma cubeWeight_faceIncl {A : Type*} [Fintype A] [DecidableEq A] (i : A)
    (b : Bool) (ω' : {a : A // a ≠ i} → Bool) :
    cubeWeight (faceIncl i b ω') = cubeWeight ω' + if b then 1 else 0 := by
  rw [cubeWeight_eq_sum, cubeWeight_eq_sum]
  have hsum := Fintype.sum_equiv (Equiv.optionSubtypeNe i)
    (fun o : Option {a : A // a ≠ i} ↦ if faceIncl i b ω' (Equiv.optionSubtypeNe i o) then 1 else 0)
    (fun a : A ↦ if faceIncl i b ω' a then 1 else 0) (fun _ ↦ rfl)
  rw [← hsum, Fintype.sum_option]
  simp only [Equiv.optionSubtypeNe_none, Equiv.optionSubtypeNe_some, faceIncl_self]
  rw [add_comm]
  exact congrArg (· + if b then 1 else 0) (Finset.sum_congr rfl fun a _ ↦ by simp [a.2])

/-- Weight of `faceIncl i false ω'`. -/
@[grind =] lemma cubeWeight_faceIncl_false {A : Type*} [Fintype A] [DecidableEq A] (i : A)
    (ω' : {a : A // a ≠ i} → Bool) : cubeWeight (faceIncl i false ω') = cubeWeight ω' := by simp

/-- Weight of `faceIncl i true ω'`. -/
@[grind =] lemma cubeWeight_faceIncl_true {A : Type*} [Fintype A] [DecidableEq A] (i : A)
    (ω' : {a : A // a ≠ i} → Bool) :
    cubeWeight (faceIncl i true ω') = cubeWeight ω' + 1 := by simp

/-- Weight comparison for `projCompl`. -/
lemma cubeWeight_projCompl_le {A : Type*} [Fintype A] [DecidableEq A] (i : A) (ω : A → Bool) :
    cubeWeight (projCompl i ω) ≤ cubeWeight ω := by
  have h := cubeWeight_faceIncl i (ω i) (projCompl i ω)
  rw [faceIncl_projCoord_projCompl] at h; omega

/-- Subset projection $\pi_B : \{0,1\}^A \to \{0,1\}^B$. -/
@[expose] def projSub {A : Type*} (B : Finset A) (ω : A → Bool) : B → Bool := fun b ↦ ω b.1

/-- Definitional unfolding of `projSub`. -/
lemma projSub_def {A : Type*} (B : Finset A) (ω : A → Bool) :
    projSub B ω = fun b ↦ ω b.1 := rfl

/-- Evaluation of `projSub`. -/
@[simp, grind =] lemma projSub_apply {A : Type*} (B : Finset A) (ω : A → Bool) (b : B) :
    projSub B ω b = ω b.1 := rfl

/-- Complementary subset projection $\bar{\pi}_B : \{0,1\}^A \to \{0,1\}^{A \setminus B}$. -/
@[expose] def projSubCompl {A : Type*} (B : Finset A) (ω : A → Bool) :
    {a : A // a ∉ B} → Bool := fun a ↦ ω a.1

/-- Definitional unfolding of `projSubCompl`. -/
lemma projSubCompl_def {A : Type*} (B : Finset A) (ω : A → Bool) :
    projSubCompl B ω = fun a ↦ ω a.1 := rfl

/-- Evaluation of `projSubCompl`. -/
@[simp, grind =] lemma projSubCompl_apply {A : Type*} (B : Finset A) (ω : A → Bool)
    (a : {a : A // a ∉ B}) : projSubCompl B ω a = ω a.1 := rfl

/-- Subset face inclusion $s_B^{\omega_B} : \{0,1\}^{A \setminus B} \to \{0,1\}^A$. -/
@[expose] def faceSubIncl {A : Type*} [DecidableEq A] (B : Finset A) (ωB : B → Bool)
    (ω' : {a : A // a ∉ B} → Bool) : A → Bool :=
  fun a ↦ if h : a ∈ B then ωB ⟨a, h⟩ else ω' ⟨a, h⟩

/-- Definitional unfolding of `faceSubIncl`. -/
lemma faceSubIncl_def {A : Type*} [DecidableEq A] (B : Finset A) (ωB : B → Bool)
    (ω' : {a : A // a ∉ B} → Bool) :
    faceSubIncl B ωB ω' = fun a ↦ if h : a ∈ B then ωB ⟨a, h⟩ else ω' ⟨a, h⟩ := rfl

/-- Evaluating `faceSubIncl` on $a \in B$. -/
@[simp, grind =] lemma faceSubIncl_of_mem {A : Type*} [DecidableEq A] (B : Finset A)
    (ωB : B → Bool) (ω' : {a : A // a ∉ B} → Bool) {a : A} (ha : a ∈ B) :
    faceSubIncl B ωB ω' a = ωB ⟨a, ha⟩ := by simp [faceSubIncl, ha]

/-- Evaluating `faceSubIncl` on $a \notin B$. -/
@[simp, grind =] lemma faceSubIncl_of_notMem {A : Type*} [DecidableEq A] (B : Finset A)
    (ωB : B → Bool) (ω' : {a : A // a ∉ B} → Bool) {a : A} (ha : a ∉ B) :
    faceSubIncl B ωB ω' a = ω' ⟨a, ha⟩ := by simp [faceSubIncl, ha]

/-- Left-inverse law $\bar{\pi}_B \circ s_B^{\omega_B} = \mathrm{id}$. -/
@[simp, grind =] lemma projSubCompl_faceSubIncl {A : Type*} [DecidableEq A] (B : Finset A)
    (ωB : B → Bool) (ω' : {a : A // a ∉ B} → Bool) :
    projSubCompl B (faceSubIncl B ωB ω') = ω' := by ext ⟨a, ha⟩; simp [projSubCompl, ha]

/-- Coordinate evaluation $\pi_B(s_B^{\omega_B}(\omega')) = \omega_B$. -/
@[simp, grind =] lemma projSub_faceSubIncl {A : Type*} [DecidableEq A] (B : Finset A)
    (ωB : B → Bool) (ω' : {a : A // a ∉ B} → Bool) :
    projSub B (faceSubIncl B ωB ω') = ωB := by ext ⟨b, hb⟩; simp [projSub, hb]

/-- Reconstruction of $\omega$ from $(\bar{\pi}_B(\omega), \pi_B(\omega))$. -/
@[simp, grind =] lemma faceSubIncl_projSub_projSubCompl {A : Type*} [DecidableEq A] (B : Finset A)
    (ω : A → Bool) : faceSubIncl B (projSub B ω) (projSubCompl B ω) = ω := by
  ext a; by_cases ha : a ∈ B <;> simp [projSub, projSubCompl, ha]

/-- Each subset face inclusion $s_B^{\omega_B}$ is injective. -/
lemma faceSubIncl_injective {A : Type*} [DecidableEq A] (B : Finset A) (ωB : B → Bool) :
    Function.Injective (faceSubIncl B ωB) := fun _ _ h ↦ by
  have h' := congrArg (projSubCompl B) h; simpa using h'

/-- The image of $s_B^{\omega_B}$ is the fiber $\pi_B^{-1}(\omega_B)$. -/
lemma range_faceSubIncl {A : Type*} [DecidableEq A] (B : Finset A) (ωB : B → Bool) :
    Set.range (faceSubIncl B ωB) = {ω : A → Bool | projSub B ω = ωB} := by
  ext ω; refine ⟨fun ⟨ω', h⟩ ↦ h ▸ projSub_faceSubIncl B ωB ω', fun h ↦ ⟨projSubCompl B ω, ?_⟩⟩
  rw [← h]; exact faceSubIncl_projSub_projSubCompl B ω

/-- Equivalence $\{0,1\}^A \simeq \{0,1\}^{A \setminus B} \times \{0,1\}^B$. -/
@[expose] def cubeSplitSubEquiv {A : Type*} [DecidableEq A] (B : Finset A) :
    (A → Bool) ≃ ({a : A // a ∉ B} → Bool) × (B → Bool) where
  toFun ω := (projSubCompl B ω, projSub B ω)
  invFun p := faceSubIncl B p.2 p.1
  left_inv ω := faceSubIncl_projSub_projSubCompl B ω
  right_inv p := Prod.ext (projSubCompl_faceSubIncl B p.2 p.1) (projSub_faceSubIncl B p.2 p.1)

/-- Forward evaluation of `cubeSplitSubEquiv`. -/
@[simp, grind =] lemma cubeSplitSubEquiv_apply {A : Type*} [DecidableEq A] (B : Finset A)
    (ω : A → Bool) : cubeSplitSubEquiv B ω = (projSubCompl B ω, projSub B ω) := rfl

/-- Inverse evaluation of `cubeSplitSubEquiv`. -/
@[simp, grind =] lemma cubeSplitSubEquiv_symm_apply {A : Type*} [DecidableEq A] (B : Finset A)
    (p : ({a : A // a ∉ B} → Bool) × (B → Bool)) :
    (cubeSplitSubEquiv B).symm p = faceSubIncl B p.2 p.1 := rfl

/-- Weight decomposition under `faceSubIncl`. -/
@[simp, grind =] lemma cubeWeight_faceSubIncl {A : Type*} [Fintype A] [DecidableEq A]
    (B : Finset A) (ωB : B → Bool) (ω' : {a : A // a ∉ B} → Bool) :
    cubeWeight (faceSubIncl B ωB ω') = cubeWeight ω' + cubeWeight ωB := by
  rw [cubeWeight_eq_sum, cubeWeight_eq_sum, cubeWeight_eq_sum]
  have hsum := Fintype.sum_equiv (finsetSplitEquiv B).symm
    (fun s ↦ if faceSubIncl B ωB ω' ((finsetSplitEquiv B).symm s) then 1 else 0)
    (fun a ↦ if faceSubIncl B ωB ω' a then 1 else 0) (fun _ ↦ rfl)
  rw [← hsum, Fintype.sum_sum_type, add_comm]
  congr 1
  · exact Finset.sum_congr rfl fun a _ ↦ by simp [finsetSplitEquiv, a.2]
  · exact Finset.sum_congr rfl fun b _ ↦ by simp [finsetSplitEquiv, b.2]

end CubeCombinatorics

/-! ### Face Restrictions and Pullback Homomorphisms -/

section CubeMaps

variable {A : Type*} {G : Type*} [AddCommGroup G]

/-- Single-coordinate face restriction $C_{s_i^b}(p) = p \circ s_i^b$. -/
@[expose] def faceRestrict [DecidableEq A] (i : A) (b : Bool) :
    ((A → Bool) → G) →+ (({a : A // a ≠ i} → Bool) → G) where
  toFun p ω' := p (faceIncl i b ω')
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Definitional unfolding of `faceRestrict`. -/
lemma faceRestrict_def [DecidableEq A] (i : A) (b : Bool) :
    faceRestrict (G := G) i b =
      { toFun := fun p ω' ↦ p (faceIncl i b ω'), map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :=
  rfl

/-- Evaluation of `faceRestrict`. -/
@[simp, grind =] lemma faceRestrict_apply [DecidableEq A] (i : A) (b : Bool) (p : (A → Bool) → G)
    (ω' : {a : A // a ≠ i} → Bool) : faceRestrict i b p ω' = p (faceIncl i b ω') := rfl

/-- Subset face restriction $C_{s_B^{\omega_B}}(p) = p \circ s_B^{\omega_B}$. -/
@[expose] def faceSubRestrict [DecidableEq A] (B : Finset A) (ωB : B → Bool) :
    ((A → Bool) → G) →+ (({a : A // a ∉ B} → Bool) → G) where
  toFun p ω' := p (faceSubIncl B ωB ω')
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Definitional unfolding of `faceSubRestrict`. -/
lemma faceSubRestrict_def [DecidableEq A] (B : Finset A) (ωB : B → Bool) :
    faceSubRestrict (G := G) B ωB =
      { toFun := fun p ω' ↦ p (faceSubIncl B ωB ω')
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl } := rfl

/-- Evaluation of `faceSubRestrict`. -/
@[simp, grind =] lemma faceSubRestrict_apply [DecidableEq A] (B : Finset A) (ωB : B → Bool)
    (p : (A → Bool) → G) (ω' : {a : A // a ∉ B} → Bool) :
    faceSubRestrict B ωB p ω' = p (faceSubIncl B ωB ω') := rfl

/-- Single-coordinate complementary pullback $\bar{\pi}_i^*(q) = q \circ \bar{\pi}_i$. -/
@[expose] def pullbackCompl (i : A) : (({a : A // a ≠ i} → Bool) → G) →+ ((A → Bool) → G) where
  toFun q ω := q (projCompl i ω)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Definitional unfolding of `pullbackCompl`. -/
lemma pullbackCompl_def (i : A) :
    pullbackCompl (G := G) i =
      { toFun := fun q ω ↦ q (projCompl i ω), map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :=
  rfl

/-- Evaluation of `pullbackCompl`. -/
@[simp, grind =] lemma pullbackCompl_apply (i : A) (q : ({a : A // a ≠ i} → Bool) → G)
    (ω : A → Bool) : pullbackCompl i q ω = q (projCompl i ω) := rfl

/-- `faceRestrict i b` is a left inverse of `pullbackCompl i`. -/
@[simp, grind =] lemma faceRestrict_pullbackCompl [DecidableEq A] (i : A) (b : Bool)
    (q : ({a : A // a ≠ i} → Bool) → G) : faceRestrict i b (pullbackCompl i q) = q := by
  ext ω'; simp

/-- `pullbackCompl i` is injective. -/
lemma pullbackCompl_injective (i : A) : Function.Injective (pullbackCompl (G := G) i) := by
  classical
  intro q₁ q₂ h; have h' := congrArg (faceRestrict i false) h; simpa using h'

/-- Subset complementary pullback $\bar{\pi}_B^*(q) = q \circ \bar{\pi}_B$. -/
@[expose] def pullbackSubCompl (B : Finset A) :
    (({a : A // a ∉ B} → Bool) → G) →+ ((A → Bool) → G) where
  toFun q ω := q (projSubCompl B ω)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Definitional unfolding of `pullbackSubCompl`. -/
lemma pullbackSubCompl_def (B : Finset A) :
    pullbackSubCompl (G := G) B =
      { toFun := fun q ω ↦ q (projSubCompl B ω), map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :=
  rfl

/-- Evaluation of `pullbackSubCompl`. -/
@[simp, grind =] lemma pullbackSubCompl_apply (B : Finset A) (q : ({a : A // a ∉ B} → Bool) → G)
    (ω : A → Bool) : pullbackSubCompl B q ω = q (projSubCompl B ω) := rfl

/-- `faceSubRestrict B ωB` is a left inverse of `pullbackSubCompl B`. -/
@[simp, grind =] lemma faceSubRestrict_pullbackSubCompl [DecidableEq A] (B : Finset A)
    (ωB : B → Bool) (q : ({a : A // a ∉ B} → Bool) → G) :
    faceSubRestrict B ωB (pullbackSubCompl B q) = q := by ext ω'; simp

/-- `pullbackSubCompl B` is injective. -/
lemma pullbackSubCompl_injective (B : Finset A) :
    Function.Injective (pullbackSubCompl (G := G) B) := by
  classical
  intro q₁ q₂ h
  have h' := congrArg (faceSubRestrict B (fun _ ↦ false)) h
  simpa using h'

end CubeMaps

/-! ### Boundary Operators, Commutation, Composition Order, and Gray Code Formula -/

section BoundaryOperators

variable {A : Type*} [DecidableEq A] {G : Type*} [AddCommGroup G]

/-- Equivalence identifying $(A \setminus \{i\}) \setminus \{j\}$ with
$(A \setminus \{j\}) \setminus \{i\}$. -/
@[expose] def complSwapEquiv (i j : A) (hij : i ≠ j) :
    {x : {a : A // a ≠ i} // x ≠ ⟨j, hij.symm⟩} ≃
      {x : {a : A // a ≠ j} // x ≠ ⟨i, hij⟩} where
  toFun x := ⟨⟨x.1.1, fun h ↦ x.2 (Subtype.ext h)⟩, fun h ↦ x.1.2 (Subtype.ext_iff.mp h)⟩
  invFun y := ⟨⟨y.1.1, fun h ↦ y.2 (Subtype.ext h)⟩, fun h ↦ y.1.2 (Subtype.ext_iff.mp h)⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [DecidableEq A] in
/-- Forward evaluation of `complSwapEquiv`. -/
@[simp, grind =] lemma complSwapEquiv_apply (i j : A) (hij : i ≠ j)
    (x : {x : {a : A // a ≠ i} // x ≠ ⟨j, hij.symm⟩}) :
    (complSwapEquiv i j hij x).1.1 = x.1.1 := rfl

omit [DecidableEq A] in
/-- Inverse evaluation of `complSwapEquiv`. -/
@[simp, grind =] lemma complSwapEquiv_symm_apply (i j : A) (hij : i ≠ j)
    (y : {x : {a : A // a ≠ j} // x ≠ ⟨i, hij⟩}) :
    ((complSwapEquiv i j hij).symm y).1.1 = y.1.1 := rfl

/-- Equivalence identifying $A \setminus \{i\}$ as a subtype complement with $A \setminus \{i\}$
as a `Finset` complement. -/
@[expose] def singletonComplEquiv (i : A) :
    {a : A // a ∉ ({i} : Finset A)} ≃ {a : A // a ≠ i} where
  toFun x := ⟨x.1, by simpa using x.2⟩
  invFun y := ⟨y.1, by simpa using y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [DecidableEq A] in
/-- Forward evaluation of `singletonComplEquiv`. -/
@[simp, grind =] lemma singletonComplEquiv_apply (i : A)
    (x : {a : A // a ∉ ({i} : Finset A)}) :
    (singletonComplEquiv i x).1 = x.1 := rfl

omit [DecidableEq A] in
/-- Inverse evaluation of `singletonComplEquiv`. -/
@[simp, grind =] lemma singletonComplEquiv_symm_apply (i : A)
    (y : {a : A // a ≠ i}) :
    ((singletonComplEquiv i).symm y).1 = y.1 := rfl

/-- Equivalence identifying $A \setminus (\{i\} \cup B)$ with $(A \setminus B) \setminus \{i\}$
for $i \notin B$. -/
@[expose] def insertComplEquiv (B : Finset A) {i : A} (hi : i ∉ B) :
    {a : A // a ∉ insert i B} ≃ {x : {a : A // a ∉ B} // x ≠ ⟨i, hi⟩} where
  toFun a :=
    ⟨⟨a.1, fun h ↦ a.2 (Finset.mem_insert_of_mem h)⟩,
      fun h ↦ a.2 (by rw [Subtype.ext_iff.mp h]; exact Finset.mem_insert_self i B)⟩
  invFun x :=
    ⟨x.1.1, fun h ↦ (Finset.mem_insert.mp h).elim (fun h1 ↦ x.2 (Subtype.ext h1)) x.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward evaluation of `insertComplEquiv`. -/
@[simp, grind =] lemma insertComplEquiv_apply (B : Finset A) {i : A} (hi : i ∉ B)
    (a : {a : A // a ∉ insert i B}) :
    (insertComplEquiv B hi a).1.1 = a.1 := rfl

/-- Inverse evaluation of `insertComplEquiv`. -/
@[simp, grind =] lemma insertComplEquiv_symm_apply (B : Finset A) {i : A} (hi : i ∉ B)
    (x : {x : {a : A // a ∉ B} // x ≠ ⟨i, hi⟩}) :
    ((insertComplEquiv B hi).symm x).1 = x.1.1 := rfl

/-- Equivalence identifying $A \setminus (B \cup C)$ with $(A \setminus B) \setminus C'$. -/
@[expose] def unionComplEquiv (B C : Finset A) :
    {a : A // a ∉ B ∪ C} ≃ {x : {a : A // a ∉ B} // x ∉ C.subtype (· ∉ B)} where
  toFun a :=
    ⟨⟨a.1, fun h ↦ a.2 (Finset.mem_union_left C h)⟩, by
      intro h
      rw [Finset.mem_subtype] at h
      exact a.2 (Finset.mem_union_right B h)⟩
  invFun x :=
    ⟨x.1.1, fun h ↦ (Finset.mem_union.mp h).elim x.1.2 (fun hc ↦ x.2 (by
      rw [Finset.mem_subtype]
      exact hc))⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward evaluation of `unionComplEquiv`. -/
@[simp, grind =] lemma unionComplEquiv_apply (B C : Finset A)
    (a : {a : A // a ∉ B ∪ C}) :
    (unionComplEquiv B C a).1.1 = a.1 := rfl

/-- Inverse evaluation of `unionComplEquiv`. -/
@[simp, grind =] lemma unionComplEquiv_symm_apply (B C : Finset A)
    (x : {x : {a : A // a ∉ B} // x ∉ C.subtype (· ∉ B)}) :
    ((unionComplEquiv B C).symm x).1 = x.1.1 := rfl

/-- Single-coordinate boundary operator $\delta_i(p) = p \circ s_i^0 - p \circ s_i^1$. -/
@[expose] def boundaryCoord (i : A) :
    ((A → Bool) → G) →+ (({a : A // a ≠ i} → Bool) → G) :=
  faceRestrict i false - faceRestrict i true

/-- Definitional unfolding of `boundaryCoord`. -/
lemma boundaryCoord_def (i : A) :
    boundaryCoord (G := G) i = faceRestrict i false - faceRestrict i true := rfl

/-- Evaluation of `boundaryCoord`. -/
@[simp, grind =] lemma boundaryCoord_apply (i : A) (p : (A → Bool) → G)
    (ω' : {a : A // a ≠ i} → Bool) :
    boundaryCoord i p ω' = p (faceIncl i false ω') - p (faceIncl i true ω') := rfl

/-- Recovering $p \circ s_i^0$ from $p \circ s_i^1$ and $\delta_i p$. -/
lemma faceRestrict_false_eq_true_add_boundaryCoord (i : A) (p : (A → Bool) → G) :
    faceRestrict i false p = faceRestrict i true p + boundaryCoord i p := by
  ext ω'; simp [add_sub_cancel]

/-- Recovering $p \circ s_i^1$ from $p \circ s_i^0$ and $\delta_i p$. -/
lemma faceRestrict_true_eq_false_sub_boundaryCoord (i : A) (p : (A → Bool) → G) :
    faceRestrict i true p = faceRestrict i false p - boundaryCoord i p := by
  ext ω'; simp [sub_sub_cancel]

/-- Pullback along $\bar{\pi}_i$ lies in $\ker \delta_i$. -/
@[simp, grind =] lemma boundaryCoord_pullbackCompl (i : A) (q : ({a : A // a ≠ i} → Bool) → G) :
    boundaryCoord i (pullbackCompl i q) = 0 := by ext ω'; simp

/-- Characterization of $\ker \delta_i$ as $\mathrm{im}(\bar{\pi}_i^*)$. -/
lemma mem_ker_boundaryCoord_iff (i : A) (p : (A → Bool) → G) :
    p ∈ (boundaryCoord (G := G) i).ker ↔ ∃ q, pullbackCompl i q = p := by
  refine ⟨fun hp ↦ ⟨faceRestrict i true p, ?_⟩, fun ⟨q, hq⟩ ↦ hq ▸ boundaryCoord_pullbackCompl i q⟩
  ext ω
  have hδ : p (faceIncl i false (projCompl i ω)) = p (faceIncl i true (projCompl i ω)) :=
    sub_eq_zero.mp (congrFun hp (projCompl i ω))
  cases hω : ω i
  · have hrec : ω = faceIncl i false (projCompl i ω) :=
      hω ▸ (faceIncl_projCoord_projCompl i ω).symm
    conv_rhs => rw [hrec]
    simpa using hδ.symm
  · have hrec : ω = faceIncl i true (projCompl i ω) :=
      hω ▸ (faceIncl_projCoord_projCompl i ω).symm
    conv_rhs => rw [hrec]
    simp

/-- Commutativity $\delta_i' \circ \delta_j = \delta_j' \circ \delta_i$ for $i \ne j$. -/
lemma boundaryCoord_comm {i j : A} (hij : i ≠ j) (p : (A → Bool) → G)
    (ω'' : {x : {a : A // a ≠ j} // x ≠ ⟨i, hij⟩} → Bool) :
    boundaryCoord ⟨i, hij⟩ (boundaryCoord j p) ω'' =
      boundaryCoord ⟨j, hij.symm⟩ (boundaryCoord i p) (ω'' ∘ complSwapEquiv i j hij) := by
  have heq : ∀ (bi bj : Bool),
      faceIncl j bj (faceIncl ⟨i, hij⟩ bi ω'') =
        faceIncl i bi (faceIncl ⟨j, hij.symm⟩ bj (ω'' ∘ complSwapEquiv i j hij)) := by
    intro bi bj; ext a
    by_cases hai : a = i
    · subst hai; simp [hij]
    · by_cases haj : a = j
      · subst haj; simp [hai, complSwapEquiv]
      · simp [hai, haj, complSwapEquiv]
  simp only [boundaryCoord_apply, heq]
  rw [sub_sub_sub_comm]

/-- Subset boundary operator $\delta_B : G^{\{0,1\}^A} \to G^{\{0,1\}^{A \setminus B}}$. -/
@[expose] def boundarySub (B : Finset A) :
    ((A → Bool) → G) →+ (({a : A // a ∉ B} → Bool) → G) where
  toFun p ω' := ∑ ωB : B → Bool, (-1 : ℤ) ^ cubeWeight ωB • p (faceSubIncl B ωB ω')
  map_zero' := by ext ω'; simp
  map_add' p q := by ext ω'; simp only [Pi.add_apply, zsmul_add, Finset.sum_add_distrib]

/-- Definitional unfolding of `boundarySub`. -/
lemma boundarySub_def (B : Finset A) (p : (A → Bool) → G) :
    boundarySub B p = fun ω' ↦
      ∑ ωB : B → Bool, (-1 : ℤ) ^ cubeWeight ωB • p (faceSubIncl B ωB ω') := rfl

/-- Evaluation of `boundarySub`. -/
@[simp, grind =] lemma boundarySub_apply (B : Finset A) (p : (A → Bool) → G)
    (ω' : {a : A // a ∉ B} → Bool) :
    boundarySub B p ω' =
      ∑ ωB : B → Bool, (-1 : ℤ) ^ cubeWeight ωB • p (faceSubIncl B ωB ω') := rfl

/-- Gray code alternating-sum formula for $\delta_B$ (eq. `\eqref{gray}`). -/
lemma boundarySub_apply_gray [Fintype A] (B : Finset A) (p : (A → Bool) → G)
    (ω' : {a : A // a ∉ B} → Bool) :
    boundarySub B p ω' =
      (-1 : ℤ) ^ cubeWeight ω' •
        ∑ ωB : B → Bool,
          (-1 : ℤ) ^ (cubeWeight ω' + cubeWeight ωB) • p (faceSubIncl B ωB ω') := by
  rw [boundarySub_apply, zsmul_sum_int]
  refine Finset.sum_congr rfl fun ωB _ ↦ ?_
  exact (negOnePow_zsmul_zero_add (cubeWeight ω') (cubeWeight ωB) _).symm

/-- For $B = \emptyset$, $\delta_\emptyset$ is the canonical identification
$G^{\{0,1\}^A} \simeq G^{\{0,1\}^{A \setminus \emptyset}}$. -/
@[grind =] lemma boundarySub_empty (p : (A → Bool) → G)
    (ω' : {a : A // a ∉ (∅ : Finset A)} → Bool) :
    boundarySub (∅ : Finset A) p ω' = p (fun a ↦ ω' ⟨a, Finset.notMem_empty a⟩) := by
  rw [boundarySub_apply]
  have : Unique ((∅ : Finset A) → Bool) :=
    ⟨⟨fun b ↦ False.elim (Finset.notMem_empty b.1 b.2)⟩,
      fun _ ↦ funext fun b ↦ False.elim (Finset.notMem_empty b.1 b.2)⟩
  rw [Fintype.sum_unique]
  have hwt : cubeWeight (default : (∅ : Finset A) → Bool) = 0 := cubeWeight_of_isEmpty _
  change (-1 : ℤ) ^ cubeWeight (default : (∅ : Finset A) → Bool) •
    p (faceSubIncl ∅ (default : (∅ : Finset A) → Bool) ω') = p fun a ↦ ω' ⟨a, _⟩
  rw [hwt, pow_zero, one_zsmul]
  exact congrArg p (funext fun a ↦ by simp)

/-- For a singleton $B = \{i\}$, $\delta_{\{i\}}$ agrees with $\delta_i$. -/
lemma boundarySub_singleton (i : A) (p : (A → Bool) → G)
    (ω' : {a : A // a ∉ ({i} : Finset A)} → Bool) :
    boundarySub ({i} : Finset A) p ω' = boundaryCoord i p (ω' ∘ (singletonComplEquiv i).symm) := by
  rw [boundarySub_apply, boundaryCoord_apply]
  let e : (({i} : Finset A) → Bool) ≃ Bool :=
    { toFun := fun f ↦ f ⟨i, Finset.mem_singleton_self i⟩
      invFun := fun b _ ↦ b
      left_inv := fun f ↦ funext fun ⟨a, ha⟩ ↦ by obtain rfl := Finset.mem_singleton.mp ha; rfl
      right_inv := fun _ ↦ rfl }
  have hsum := Fintype.sum_equiv e.symm
    (fun b ↦ (-1 : ℤ) ^ cubeWeight (e.symm b) • p (faceSubIncl {i} (e.symm b) ω'))
    (fun ωB ↦ (-1 : ℤ) ^ cubeWeight ωB • p (faceSubIncl {i} ωB ω')) (fun _ ↦ rfl)
  rw [← hsum, Fintype.sum_bool]
  have hinc : ∀ b : Bool, faceSubIncl ({i} : Finset A) (e.symm b) ω' =
      faceIncl i b (ω' ∘ (singletonComplEquiv i).symm) := fun b ↦ funext fun a ↦ by
    by_cases ha : a = i
    · subst ha; simp [e]
    · simp [ha, singletonComplEquiv]
  rw [hinc true, hinc false, show cubeWeight (e.symm true) = 1 by simp [e],
    show cubeWeight (e.symm false) = 0 by simp [e], pow_one, pow_zero, neg_one_zsmul, one_zsmul,
    add_comm, ← sub_eq_add_neg]

private def insertSplitBoolEquiv (B : Finset A) {i : A}
    (hi : i ∉ B) : (↥(insert i B) → Bool) ≃ (↥B → Bool) × Bool where
  toFun ω := (fun b ↦ ω ⟨b.1, Finset.mem_insert_of_mem b.2⟩, ω ⟨i, Finset.mem_insert_self i B⟩)
  invFun p b :=
    if h : b.1 = i then p.2 else p.1 ⟨b.1, (Finset.mem_insert.mp b.2).resolve_left h⟩
  left_inv ω := funext fun ⟨a, ha⟩ ↦ by
    dsimp only
    by_cases h : a = i
    · subst h; simp
    · simp [h]
  right_inv p := Prod.ext
    (funext fun ⟨b, hb⟩ ↦ by dsimp only; simp [ne_of_mem_of_not_mem hb hi])
    (by dsimp only; simp)

private lemma cubeWeight_insertSplitBoolEquiv_symm
    (B : Finset A) {i : A} (hi : i ∉ B) (ωB : B → Bool) (b : Bool) :
    cubeWeight ((insertSplitBoolEquiv B hi).symm (ωB, b)) =
      cubeWeight ωB + if b then 1 else 0 := by
  rw [cubeWeight_eq_sum, cubeWeight_eq_sum]
  let hsplit : ↥(insert i B) ≃ Unit ⊕ ↥B :=
    { toFun := fun x ↦
        if hx : x.1 = i then Sum.inl ()
        else Sum.inr ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩
      invFun := Sum.elim (fun _ ↦ ⟨i, Finset.mem_insert_self i B⟩)
        (fun x ↦ ⟨x.1, Finset.mem_insert_of_mem x.2⟩)
      left_inv := fun ⟨a, ha⟩ ↦ by
        dsimp only
        by_cases h : a = i
        · subst h; simp
        · simp [h]
      right_inv := fun s ↦ by
        rcases s with ⟨⟩ | ⟨x, hx⟩
        · simp
        · simp [ne_of_mem_of_not_mem hx hi] }
  have hsum := Fintype.sum_equiv hsplit
    (fun x ↦ if (insertSplitBoolEquiv B hi).symm (ωB, b) x then 1 else 0)
    (fun s ↦ if (insertSplitBoolEquiv B hi).symm (ωB, b) (hsplit.symm s) then 1 else 0)
    (fun x ↦ by simp)
  rw [hsum, Fintype.sum_sum_type, Fintype.sum_unique, add_comm]
  congr 1
  · exact Finset.sum_congr rfl fun ⟨x, hx⟩ _ ↦ by
      simp [hsplit, insertSplitBoolEquiv, ne_of_mem_of_not_mem hx hi]
  · simp [hsplit, insertSplitBoolEquiv]

private lemma faceSubIncl_insertSplitBoolEquiv_symm
    (B : Finset A) {i : A} (hi : i ∉ B) (ωB : B → Bool) (b : Bool)
    (ω' : {a : A // a ∉ insert i B} → Bool) :
    faceSubIncl (insert i B) ((insertSplitBoolEquiv B hi).symm (ωB, b)) ω' =
      faceSubIncl B ωB (faceIncl ⟨i, hi⟩ b (ω' ∘ (insertComplEquiv B hi).symm)) := by
  ext a
  by_cases hai : a = i
  · subst hai
    simp [hi, insertSplitBoolEquiv]
  · by_cases haB : a ∈ B
    · simp [haB, hai, insertSplitBoolEquiv]
    · have haIns : a ∉ insert i B := by simp [hai, haB]
      simp [haB, hai, haIns, insertComplEquiv]

/-- Inductive insertion law $\delta_{\{i\} \cup B} = \delta_i' \circ \delta_B$ for $i \notin B$. -/
lemma boundarySub_insert {B : Finset A} {i : A} (hi : i ∉ B) (p : (A → Bool) → G)
    (ω' : {a : A // a ∉ insert i B} → Bool) :
    boundarySub (insert i B) p ω' =
      boundaryCoord ⟨i, hi⟩ (boundarySub B p) (ω' ∘ (insertComplEquiv B hi).symm) := by
  rw [boundarySub_apply, boundaryCoord_apply, boundarySub_apply, boundarySub_apply]
  have hsum := Fintype.sum_equiv (insertSplitBoolEquiv B hi).symm
    (fun q : (B → Bool) × Bool ↦
      (-1 : ℤ) ^ cubeWeight ((insertSplitBoolEquiv B hi).symm q) •
        p (faceSubIncl (insert i B) ((insertSplitBoolEquiv B hi).symm q) ω'))
    (fun ωIB ↦ (-1 : ℤ) ^ cubeWeight ωIB • p (faceSubIncl (insert i B) ωIB ω')) (fun _ ↦ rfl)
  rw [← hsum, Fintype.sum_prod_type]
  have hpair : ∀ ωB : B → Bool,
      ∑ b : Bool, (-1 : ℤ) ^ cubeWeight ((insertSplitBoolEquiv B hi).symm (ωB, b)) •
          p (faceSubIncl (insert i B) ((insertSplitBoolEquiv B hi).symm (ωB, b)) ω') =
        (-1 : ℤ) ^ cubeWeight ωB •
          (p (faceSubIncl B ωB (faceIncl ⟨i, hi⟩ false (ω' ∘ (insertComplEquiv B hi).symm))) -
           p (faceSubIncl B ωB (faceIncl ⟨i, hi⟩ true (ω' ∘ (insertComplEquiv B hi).symm)))) := by
    intro ωB
    rw [Fintype.sum_bool, cubeWeight_insertSplitBoolEquiv_symm B hi ωB true,
      cubeWeight_insertSplitBoolEquiv_symm B hi ωB false,
      faceSubIncl_insertSplitBoolEquiv_symm B hi ωB true ω',
      faceSubIncl_insertSplitBoolEquiv_symm B hi ωB false ω']
    simp only [↓reduceIte, Bool.false_eq_true, add_zero, negOnePow_zsmul_add_one]
    rw [add_comm, ← sub_eq_add_neg, zsmul_sub]
  simp_rw [hpair, zsmul_sub, Finset.sum_sub_distrib]

private def unionSplitBoolEquiv (B C : Finset A) :
    (↥(B ∪ C) → Bool) ≃ (↥B → Bool) × (↥(C.subtype (· ∉ B)) → Bool) where
  toFun ω :=
    (fun b ↦ ω ⟨b.1, Finset.mem_union_left C b.2⟩,
      fun c ↦ ω ⟨c.1.1, Finset.mem_union_right B (Finset.mem_subtype.mp c.2)⟩)
  invFun p x :=
    if hx : x.1 ∈ B then p.1 ⟨x.1, hx⟩
    else p.2 ⟨⟨x.1, hx⟩, Finset.mem_subtype.mpr ((Finset.mem_union.mp x.2).resolve_left hx)⟩
  left_inv ω := funext fun ⟨a, ha⟩ ↦ by by_cases h : a ∈ B <;> simp [h]
  right_inv p := Prod.ext
    (funext fun ⟨b, hb⟩ ↦ by simp [hb])
    (funext fun ⟨⟨c, hc⟩, _⟩ ↦ by simp [hc])

private lemma cubeWeight_unionSplitBoolEquiv_symm (B C : Finset A)
    (ωB : B → Bool) (ωC : C.subtype (· ∉ B) → Bool) :
    cubeWeight ((unionSplitBoolEquiv B C).symm (ωB, ωC)) = cubeWeight ωB + cubeWeight ωC := by
  rw [cubeWeight_eq_sum, cubeWeight_eq_sum, cubeWeight_eq_sum]
  let hsplit : ↥(B ∪ C) ≃ ↥B ⊕ ↥(C.subtype (· ∉ B)) :=
    { toFun := fun x ↦
        if hx : x.1 ∈ B then Sum.inl ⟨x.1, hx⟩
        else Sum.inr ⟨⟨x.1, hx⟩,
          Finset.mem_subtype.mpr ((Finset.mem_union.mp x.2).resolve_left hx)⟩
      invFun := Sum.elim (fun b ↦ ⟨b.1, Finset.mem_union_left C b.2⟩)
        (fun c ↦ ⟨c.1.1, Finset.mem_union_right B (Finset.mem_subtype.mp c.2)⟩)
      left_inv := fun ⟨a, ha⟩ ↦ by by_cases h : a ∈ B <;> simp [h]
      right_inv := fun s ↦ by
        rcases s with ⟨b, hb⟩ | ⟨⟨c, hc⟩, _⟩
        · simp [hb]
        · simp [hc] }
  have hsum := Fintype.sum_equiv hsplit
    (fun x ↦ if (unionSplitBoolEquiv B C).symm (ωB, ωC) x then 1 else 0)
    (fun s ↦ if (unionSplitBoolEquiv B C).symm (ωB, ωC) (hsplit.symm s) then 1 else 0)
    (fun x ↦ by simp)
  rw [hsum, Fintype.sum_sum_type]
  congr 1
  · exact Finset.sum_congr rfl fun ⟨b, hb⟩ _ ↦ by simp [hsplit, unionSplitBoolEquiv, hb]
  · exact Finset.sum_congr rfl fun ⟨⟨c, hc⟩, _⟩ _ ↦ by simp [hsplit, unionSplitBoolEquiv, hc]

private lemma faceSubIncl_unionSplitBoolEquiv_symm (B C : Finset A)
    (ωB : B → Bool) (ωC : C.subtype (· ∉ B) → Bool)
    (ω'' : {a : A // a ∉ B ∪ C} → Bool) :
    faceSubIncl (B ∪ C) ((unionSplitBoolEquiv B C).symm (ωB, ωC)) ω'' =
      faceSubIncl B ωB
        (faceSubIncl (C.subtype (· ∉ B)) ωC (ω'' ∘ (unionComplEquiv B C).symm)) := by
  ext a
  by_cases haB : a ∈ B
  · simp [Finset.mem_union_left C haB, unionSplitBoolEquiv, haB]
  · by_cases haC : a ∈ C
    · simp [Finset.mem_union_right B haC, haB, haC, unionSplitBoolEquiv]
    · have haBC : a ∉ B ∪ C := by simp [haB, haC]
      simp [haBC, haB, haC, unionComplEquiv]

/-- Union composition law $\delta_{B \cup C} = \delta_{C \setminus B}' \circ \delta_B$. -/
lemma boundarySub_union (B C : Finset A) (p : (A → Bool) → G)
    (ω'' : {a : A // a ∉ B ∪ C} → Bool) :
    boundarySub (B ∪ C) p ω'' =
      boundarySub (C.subtype (· ∉ B)) (boundarySub B p) (ω'' ∘ (unionComplEquiv B C).symm) := by
  rw [boundarySub_apply, boundarySub_apply]
  have hsum := Fintype.sum_equiv (unionSplitBoolEquiv B C).symm
    (fun q : (B → Bool) × (C.subtype (· ∉ B) → Bool) ↦
      (-1 : ℤ) ^ cubeWeight ((unionSplitBoolEquiv B C).symm q) •
        p (faceSubIncl (B ∪ C) ((unionSplitBoolEquiv B C).symm q) ω''))
    (fun ωBC ↦ (-1 : ℤ) ^ cubeWeight ωBC • p (faceSubIncl (B ∪ C) ωBC ω'')) (fun _ ↦ rfl)
  rw [← hsum, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ωC _ ↦ ?_
  rw [boundarySub_apply, zsmul_sum_int]
  refine Finset.sum_congr rfl fun ωB _ ↦ ?_
  rw [cubeWeight_unionSplitBoolEquiv_symm B C ωB ωC,
    faceSubIncl_unionSplitBoolEquiv_symm B C ωB ωC ω'',
    add_comm (cubeWeight ωB) (cubeWeight ωC), pow_add, mul_zsmul]

private lemma boundarySub_congr_set
    {S T : Finset A} (hST : S = T) (p : (A → Bool) → G) (ω'' : {a : A // a ∉ T} → Bool) :
    boundarySub T p ω'' = boundarySub S p (fun x ↦ ω'' ⟨x.1, hST ▸ x.2⟩) := by
  subst hST; rfl

/-- Monotonicity of vanishing under subset boundaries: if $\delta_B p = 0$ and $B \subseteq B'$,
then $\delta_{B'} p = 0$. -/
lemma boundarySub_eq_zero_of_subset {B B' : Finset A} (hsub : B ⊆ B') {p : (A → Bool) → G}
    (hp : boundarySub B p = 0) : boundarySub B' p = 0 := by
  ext ω''
  have hunion : B ∪ (B' \ B) = B' := Finset.union_sdiff_of_subset hsub
  have heq := boundarySub_union B (B' \ B) p
    (fun x ↦ ω'' ⟨x.1, fun hx ↦ x.2 ((Finset.ext_iff.mp hunion x.1).mpr hx)⟩)
  rw [hp, map_zero, Pi.zero_apply] at heq
  change boundarySub B' p ω'' = 0
  rw [boundarySub_congr_set hunion p ω'']
  exact heq

/-- Restriction of a complementary cube vertex along `i :: t`. -/
@[expose] def consComplRestrict (i : A) (t : List A)
    (hi : i ∉ t.toFinset) (ω' : {a : A // a ∉ (i :: t).toFinset} → Bool) :
    {x : {a : A // a ∉ t.toFinset} // x ≠ ⟨i, hi⟩} → Bool :=
  fun x ↦ ω' ⟨x.1.1, fun hx ↦ by
    have hx' : x.1.1 = i ∨ x.1.1 ∈ t := List.mem_cons.mp (List.mem_toFinset.mp hx)
    rcases hx' with hxi | hxt
    · exact x.2 (Subtype.ext hxi)
    · exact x.1.2 (List.mem_toFinset.mpr hxt)⟩

/-- Iterated coordinate boundary operator $\delta_{i_k}^{(k-1)} \circ \dots \circ \delta_{i_1}$
along a duplicate-free list. -/
@[expose] def iteratedBoundary :
    ∀ (l : List A), l.Nodup → ((A → Bool) → G) →+ (({a : A // a ∉ l.toFinset} → Bool) → G)
  | [], _ =>
    { toFun := fun p ω' ↦ p (fun a ↦ ω' ⟨a, by simp⟩)
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  | i :: t, hl =>
    let ht : t.Nodup := (List.nodup_cons.mp hl).2
    let hi : i ∉ t.toFinset := by
      simpa [List.mem_toFinset] using (List.nodup_cons.mp hl).1
    { toFun := fun p ω' ↦
        boundaryCoord ⟨i, hi⟩ (iteratedBoundary t ht p) (consComplRestrict i t hi ω')
      map_zero' := by ext ω'; simp
      map_add' := fun p q ↦ by ext ω'; simp [sub_add_sub_comm] }

/-- Evaluation of `iteratedBoundary []`. -/
lemma iteratedBoundary_nil (hl : ([] : List A).Nodup) (p : (A → Bool) → G)
    (ω' : {a : A // a ∉ ([] : List A).toFinset} → Bool) :
    iteratedBoundary ([] : List A) hl p ω' = p (fun a ↦ ω' ⟨a, by simp⟩) :=
  rfl

/-- Evaluation of `iteratedBoundary (i :: t)`. -/
lemma iteratedBoundary_cons {i : A} {t : List A} (hl : (i :: t).Nodup) (p : (A → Bool) → G)
    (ω' : {a : A // a ∉ (i :: t).toFinset} → Bool) :
    iteratedBoundary (i :: t) hl p ω' =
      boundaryCoord ⟨i, by simpa [List.mem_toFinset] using (List.nodup_cons.mp hl).1⟩
        (iteratedBoundary t (List.nodup_cons.mp hl).2 p)
        (consComplRestrict i t
          (by simpa [List.mem_toFinset] using (List.nodup_cons.mp hl).1) ω') := rfl

/-- Order-independence of iterated boundary operators: for every duplicate-free list `l`,
`iteratedBoundary l hl` equals `boundarySub l.toFinset`. -/
theorem iteratedBoundary_eq_boundarySub :
    ∀ (l : List A) (hl : l.Nodup) (p : (A → Bool) → G)
      (ω' : {a : A // a ∉ l.toFinset} → Bool),
      iteratedBoundary l hl p ω' = boundarySub l.toFinset p ω'
  | [], _, p, ω' => by
    have h0 := boundarySub_empty p (fun x ↦ ω' ⟨x.1, by simp⟩)
    rw [iteratedBoundary_nil]
    rw [boundarySub_congr_set (List.toFinset_nil : ([] : List A).toFinset = ∅).symm p ω']
    exact h0.symm
  | i :: t, hl, p, ω' => by
    have ht : t.Nodup := (List.nodup_cons.mp hl).2
    have hi : i ∉ t.toFinset := by
      simpa [List.mem_toFinset] using (List.nodup_cons.mp hl).1
    have ih : iteratedBoundary t ht p = boundarySub t.toFinset p :=
      funext (iteratedBoundary_eq_boundarySub t ht p)
    rw [iteratedBoundary_cons, ih]
    have hins := boundarySub_insert hi p
      (fun x ↦ ω' ⟨x.1, by simpa [List.toFinset_cons] using x.2⟩)
    have hcomp : consComplRestrict i t hi ω' =
        ((fun x : {a : A // a ∉ insert i t.toFinset} ↦
          ω' ⟨x.1, by simpa [List.toFinset_cons] using x.2⟩) ∘
          (insertComplEquiv t.toFinset hi).symm) := rfl
    change boundaryCoord ⟨i, hi⟩ (boundarySub t.toFinset p) (consComplRestrict i t hi ω') =
      boundarySub (i :: t).toFinset p ω'
    rw [hcomp, ← hins]
    exact (boundarySub_congr_set
      (List.toFinset_cons : (i :: t).toFinset = insert i t.toFinset).symm p ω').symm

end BoundaryOperators

/-! ### Higher-Degree Cube Subgroups, Example 2.2, Symmetries, and Filtration -/

section HigherDegreeCubeDefs

variable (A : Type*) [Fintype A] [DecidableEq A] (l : ℤ) (G : Type*) [AddCommGroup G]

/-- The subgroup $\mathcal{P}^{A,l}(G) \le G^{\{0,1\}^A}$ of $A$-labeled degree-$l$ cubes in $G$. -/
@[expose] def higherDegreeCube : AddSubgroup ((A → Bool) → G) :=
  if l < -1 then ⊥
  else if l < Fintype.card A then
    ⨅ (B : Finset A) (_ : (B.card : ℤ) = l + 1), (boundarySub B).ker
  else ⊤

/-- Definitional unfolding of `higherDegreeCube`. -/
lemma higherDegreeCube_def :
    higherDegreeCube A l G =
      if l < -1 then ⊥
      else if l < Fintype.card A then
        ⨅ (B : Finset A) (_ : (B.card : ℤ) = l + 1), (boundarySub B).ker
      else ⊤ := rfl

end HigherDegreeCubeDefs

/-- Specialization $\mathcal{P}^{d,l}(G) = \mathcal{P}^{\mathrm{Fin}\, d, l}(G)$. -/
abbrev higherDegreeCubeFin (d : ℕ) (l : ℤ) (G : Type*) [AddCommGroup G] :
    AddSubgroup ((Fin d → Bool) → G) :=
  higherDegreeCube (Fin d) l G

section HigherDegreeCubeProps

variable {A : Type*} [Fintype A] [DecidableEq A] {G : Type*} [AddCommGroup G]

/-- Universal membership criterion for $\mathcal{P}^{A,l}(G)$ valid for all $l \in \mathbb{Z}$. -/
theorem mem_higherDegreeCube_iff_forall_lt {l : ℤ} (p : (A → Bool) → G) :
    p ∈ higherDegreeCube A l G ↔ ∀ B : Finset A, l < (B.card : ℤ) → boundarySub B p = 0 := by
  rw [higherDegreeCube_def]
  split_ifs with hl₁ hl₂
  · rw [AddSubgroup.mem_bot]
    refine ⟨fun hp B _ ↦ by subst hp; simp, fun h ↦ funext fun ω ↦ ?_⟩
    have h0 := congrFun (h ∅ (by simp only [Finset.card_empty, Nat.cast_zero]; omega))
      (fun a ↦ ω a.1)
    rw [boundarySub_empty] at h0
    exact h0
  · simp only [AddSubgroup.mem_iInf, AddMonoidHom.mem_ker]
    refine ⟨fun h B' hB' ↦ ?_, fun h B hB ↦ h B (by omega)⟩
    obtain ⟨B, hBB', hcard⟩ := Finset.exists_subset_card_eq (by omega : (l + 1).toNat ≤ B'.card)
    exact boundarySub_eq_zero_of_subset hBB' (h B (by omega))
  · simp only [AddSubgroup.mem_top, true_iff]
    intro B hB
    have hle : B.card ≤ Fintype.card A := Finset.card_le_univ B
    omega

/-- Intersection formula for $\mathcal{P}^{A,l}(G)$ in the range $-1 \le l < |A|$. -/
lemma higherDegreeCube_eq_iInf_ker {l : ℤ} (hl₁ : -1 ≤ l) (hl₂ : l < Fintype.card A) :
    higherDegreeCube A l G =
      ⨅ (B : Finset A) (_ : (B.card : ℤ) = l + 1), (boundarySub (G := G) B).ker := by
  rw [higherDegreeCube_def]
  have h1 : ¬ l < -1 := by omega
  simp [h1, hl₂]

/-- For $l \le -1$, $\mathcal{P}^{A,l}(G) = \{0\}$. -/
@[simp] lemma higherDegreeCube_of_le_neg_one {l : ℤ} (hl : l ≤ -1) :
    higherDegreeCube A l G = ⊥ := by
  ext p; rw [mem_higherDegreeCube_iff_forall_lt, AddSubgroup.mem_bot]
  refine ⟨fun h ↦ funext fun ω ↦ ?_, fun hp B _ ↦ by subst hp; simp⟩
  have h0 := congrFun (h ∅ (by simp only [Finset.card_empty, Nat.cast_zero]; omega))
    (fun a ↦ ω a.1)
  rw [boundarySub_empty] at h0
  exact h0

/-- Degree $-1$ cubes consist solely of the zero cube: $\mathcal{P}^{A,-1}(G) = \{0\}$. -/
lemma higherDegreeCube_neg_one : higherDegreeCube A (-1) G = ⊥ :=
  higherDegreeCube_of_le_neg_one le_rfl

/-- For $l \ge |A|$, $\mathcal{P}^{A,l}(G) = G^{\{0,1\}^A}$. -/
@[simp] lemma higherDegreeCube_top_of_card_le {l : ℤ} (hl : (Fintype.card A : ℤ) ≤ l) :
    higherDegreeCube A l G = ⊤ := by
  ext p
  rw [mem_higherDegreeCube_iff_forall_lt]
  refine ⟨fun _ ↦ AddSubgroup.mem_top p, fun _ B hB ↦ ?_⟩
  have hle : B.card ≤ Fintype.card A := Finset.card_le_univ B
  omega

/-- The filtration $\mathcal{P}^{A,l_1}(G) \le \mathcal{P}^{A,l_2}(G)$ for $l_1 \le l_2$. -/
lemma higherDegreeCube_mono {l₁ l₂ : ℤ} (hl : l₁ ≤ l₂) :
    higherDegreeCube A l₁ G ≤ higherDegreeCube A l₂ G := fun p hp ↦ by
  rw [mem_higherDegreeCube_iff_forall_lt] at hp ⊢
  exact fun B hB ↦ hp B (lt_of_le_of_lt hl hB)

end HigherDegreeCubeProps

/-! ### Example 2.2: Explicit Characterizations for Degrees `-1`, `0`, `1` -/

section Examples

variable {A : Type*} [Fintype A] [DecidableEq A] {G : Type*} [AddCommGroup G]

/-- Degree $-1$ cubes are uniquely zero. -/
lemma mem_higherDegreeCube_neg_one_iff (p : (A → Bool) → G) :
    p ∈ higherDegreeCube A (-1) G ↔ p = 0 := by simp

private lemma indicator_cube_eq_const_of_deg_zero {p : (A → Bool) → G}
    (hp : p ∈ higherDegreeCube A 0 G) :
    ∀ s : Finset A, p (fun a ↦ decide (a ∈ s)) = p (fun _ ↦ false) := by
  rw [mem_higherDegreeCube_iff_forall_lt] at hp
  intro s
  induction s using Finset.induction_on with
  | empty => exact congrArg p (funext fun a ↦ by simp)
  | @insert i s hi ih =>
    let ω' : {a : A // a ∉ ({i} : Finset A)} → Bool := fun a ↦ decide (a.1 ∈ s)
    have hδ := congrFun (hp {i} (by simp)) ω'
    rw [boundarySub_singleton i p ω', boundaryCoord_apply, Pi.zero_apply, sub_eq_zero] at hδ
    have h1 : faceIncl i true (ω' ∘ (singletonComplEquiv i).symm) =
        fun a ↦ decide (a ∈ insert i s) := funext fun a ↦ by
      by_cases ha : a = i
      · subst ha; simp
      · simp [ha, ω']
        rfl
    have h0 : faceIncl i false (ω' ∘ (singletonComplEquiv i).symm) =
        fun a ↦ decide (a ∈ s) := funext fun a ↦ by
      by_cases ha : a = i
      · subst ha; simp [hi]
      · simp [ha, ω']
        rfl
    rw [h1, h0] at hδ
    rw [← hδ, ih]

/-- Degree $0$ cubes are precisely constant maps $\{0,1\}^A \to G$. -/
theorem mem_higherDegreeCube_zero_iff (p : (A → Bool) → G) :
    p ∈ higherDegreeCube A 0 G ↔ ∃ x : G, p = fun _ ↦ x := by
  constructor
  · intro hp
    refine ⟨p (fun _ ↦ false), funext fun ω ↦ ?_⟩
    have hω : ω = fun a ↦ decide (a ∈ Finset.univ.filter fun a ↦ ω a = true) :=
      funext fun a ↦ by simp
    conv_lhs => rw [hω]
    exact indicator_cube_eq_const_of_deg_zero hp _
  · rintro ⟨x, rfl⟩
    rw [mem_higherDegreeCube_iff_forall_lt]
    intro B hB
    obtain ⟨i, hiB⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
    ext ω'
    rw [boundarySub_apply]
    let e := cubeSplitEquiv (⟨i, hiB⟩ : B)
    have hsum := Fintype.sum_equiv e.symm
      (fun q ↦ (-1 : ℤ) ^ cubeWeight (e.symm q) • x)
      (fun ωB ↦ (-1 : ℤ) ^ cubeWeight ωB • x) (fun _ ↦ rfl)
    rw [← hsum, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun ωB' _ ↦ ?_
    rw [Fintype.sum_bool]
    simp [e, negOnePow_zsmul_add_one]

/-- Explicit $1$-dimensional specialization: $\mathcal{P}^{1,0}(G)$ consists of diagonal pairs
$(x, x)$. -/
lemma higherDegreeCube_fin_one_zero_iff (p : (Fin 1 → Bool) → G) :
    p ∈ higherDegreeCubeFin 1 0 G ↔ p (fun _ ↦ false) = p (fun _ ↦ true) := by
  rw [mem_higherDegreeCube_zero_iff]
  refine ⟨fun ⟨x, hx⟩ ↦ by subst hx; rfl, fun h ↦ ⟨p (fun _ ↦ false), funext fun ω ↦ ?_⟩⟩
  cases h0 : ω 0
  · exact congrArg p (funext fun i ↦ by rw [Fin.eq_zero i]; exact h0)
  · rw [h]; exact congrArg p (funext fun i ↦ by rw [Fin.eq_zero i]; exact h0)

omit [Fintype A] in
private lemma pair_faceIncl_indicator {i j : A} (hij : i ≠ j)
    (s : Finset A) (hi : i ∉ s) (hj : j ∉ s) (bi bj : Bool) :
    let hi_nins : i ∉ ({j} : Finset A) := by simpa using hij
    let ω' : {a : A // a ∉ insert i ({j} : Finset A)} → Bool := fun a ↦ decide (a.1 ∈ s)
    let ω'' := ω' ∘ (insertComplEquiv {j} hi_nins).symm
    faceIncl j bj ((faceIncl ⟨i, hi_nins⟩ bi ω'') ∘ (singletonComplEquiv j).symm) =
      fun a ↦ decide (a ∈ (if bi then insert i s else s) ∪ (if bj then {j} else ∅)) := by
  intro hi_nins ω' ω''
  ext a
  by_cases haj : a = j
  · subst haj; cases bi <;> cases bj <;> simp [hj, hij.symm]
  · by_cases hai : a = i
    · have h1 : faceIncl j bj ((faceIncl ⟨i, hi_nins⟩ bi ω'') ∘ (singletonComplEquiv j).symm) a =
          bi := by
        rw [faceIncl_of_ne j bj _ haj, Function.comp_apply]
        have hsub : (singletonComplEquiv j).symm ⟨a, haj⟩ = ⟨i, hi_nins⟩ :=
          Subtype.ext hai
        rw [hsub, faceIncl_self]
      rw [h1]
      subst hai
      cases bi <;> cases bj <;> simp [hi, hij]
    · have hne : (singletonComplEquiv j).symm ⟨a, haj⟩ ≠ ⟨i, hi_nins⟩ := fun h ↦
        hai (congrArg Subtype.val h)
      have h1 : faceIncl j bj ((faceIncl ⟨i, hi_nins⟩ bi ω'') ∘ (singletonComplEquiv j).symm) a =
          decide (a ∈ s) := by
        rw [faceIncl_of_ne j bj _ haj, Function.comp_apply,
          faceIncl_of_ne (⟨i, hi_nins⟩ : {a : A // a ∉ ({j} : Finset A)}) bi ω'' hne]
        rfl
      rw [h1]
      cases bi <;> cases bj <;> simp [haj, hai]

private lemma deg_one_diff_invariant {p : (A → Bool) → G} (hp : p ∈ higherDegreeCube A 1 G)
    {i j : A} (hij : i ≠ j) {s : Finset A} (hi : i ∉ s) (hj : j ∉ s) :
    p (fun a ↦ decide (a ∈ insert i (insert j s))) - p (fun a ↦ decide (a ∈ insert j s)) =
      p (fun a ↦ decide (a ∈ insert i s)) - p (fun a ↦ decide (a ∈ s)) := by
  rw [mem_higherDegreeCube_iff_forall_lt] at hp
  have hi_nins : i ∉ ({j} : Finset A) := by simpa using hij
  let ω' : {a : A // a ∉ insert i ({j} : Finset A)} → Bool := fun a ↦ decide (a.1 ∈ s)
  have h0 := congrFun (hp {i, j} (by rw [Finset.card_pair hij]; omega)) ω'
  change boundarySub (insert i ({j} : Finset A)) p ω' = 0 at h0
  rw [boundarySub_insert hi_nins p ω', boundaryCoord_apply] at h0
  set ω'' := ω' ∘ (insertComplEquiv {j} hi_nins).symm
  rw [boundarySub_singleton j p (faceIncl ⟨i, hi_nins⟩ false ω''),
    boundarySub_singleton j p (faceIncl ⟨i, hi_nins⟩ true ω''),
    boundaryCoord_apply, boundaryCoord_apply] at h0
  rw [pair_faceIncl_indicator hij s hi hj false false,
    pair_faceIncl_indicator hij s hi hj false true,
    pair_faceIncl_indicator hij s hi hj true false,
    pair_faceIncl_indicator hij s hi hj true true] at h0
  have heq : ∀ (t : Finset A), t ∪ {j} = insert j t := fun t ↦ by ext a; simp
  simp only [Bool.false_eq_true, ↓reduceIte, Finset.union_empty, heq] at h0
  change (p (fun a ↦ decide (a ∈ s)) - p (fun a ↦ decide (a ∈ insert j s))) -
    (p (fun a ↦ decide (a ∈ insert i s)) - p (fun a ↦ decide (a ∈ insert j (insert i s)))) = 0
    at h0
  rw [Finset.insert_comm j i s, sub_eq_zero, sub_eq_sub_iff_add_eq_add] at h0
  rw [sub_eq_sub_iff_add_eq_add]
  calc
    p (fun a ↦ decide (a ∈ insert i (insert j s))) + p (fun a ↦ decide (a ∈ s))
      = p (fun a ↦ decide (a ∈ s)) + p (fun a ↦ decide (a ∈ insert i (insert j s))) := add_comm _ _
    _ = p (fun a ↦ decide (a ∈ insert i s)) + p (fun a ↦ decide (a ∈ insert j s)) := h0

private lemma deg_one_diff_eq_single {p : (A → Bool) → G} (hp : p ∈ higherDegreeCube A 1 G)
    (i : A) (s : Finset A) (hi : i ∉ s) :
    p (fun a ↦ decide (a ∈ insert i s)) - p (fun a ↦ decide (a ∈ s)) =
      p (fun a ↦ decide (a = i)) - p (fun _ ↦ false) := by
  induction s using Finset.induction_on with
  | empty =>
    have h1 : (fun a ↦ decide (a ∈ insert i (∅ : Finset A))) = fun a ↦ decide (a = i) :=
      funext fun a ↦ by simp
    have h0 : (fun a ↦ decide (a ∈ (∅ : Finset A))) = fun _ ↦ false :=
      funext fun a ↦ by simp
    rw [h1, h0]
  | @insert j s hj ih =>
    have hij : i ≠ j := fun h ↦ hi (h ▸ Finset.mem_insert_self j s)
    have his : i ∉ s := fun h ↦ hi (Finset.mem_insert_of_mem h)
    rw [deg_one_diff_invariant hp hij his hj, ih his]

/-- Degree $1$ cubes are precisely affine-linear maps (parallelepipeds) on $\{0,1\}^A$. -/
theorem mem_higherDegreeCube_one_iff (p : (A → Bool) → G) :
    p ∈ higherDegreeCube A 1 G ↔
      ∃ (x : G) (h : A → G),
        ∀ ω : A → Bool, p ω = x + ∑ a ∈ Finset.univ.filter (fun a ↦ ω a = true), h a := by
  constructor
  · intro hp
    let x := p (fun _ ↦ false)
    let h : A → G := fun i ↦ p (fun a ↦ decide (a = i)) - x
    refine ⟨x, h, fun ω ↦ ?_⟩
    have hω : ω = fun a ↦ decide (a ∈ Finset.univ.filter fun a ↦ ω a = true) :=
      funext fun a ↦ by simp
    conv_lhs => rw [hω]
    induction (Finset.univ.filter fun a ↦ ω a = true) using Finset.induction_on with
    | empty => simp [x]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, ← add_assoc, add_comm x (h i), add_assoc, ← ih]
      have hd := deg_one_diff_eq_single hp i s hi
      change p (fun a ↦ decide (a ∈ insert i s)) - p (fun a ↦ decide (a ∈ s)) = h i at hd
      exact eq_add_of_sub_eq hd
  · rintro ⟨x, h, hp⟩
    have hpeq : p = fun ω ↦ x + ∑ a : A, if ω a then h a else 0 :=
      funext fun ω ↦ by rw [hp ω, Finset.sum_filter]
    rw [hpeq, mem_higherDegreeCube_iff_forall_lt]
    intro B hB
    obtain ⟨i, hiB, j, hjB, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < B.card)
    have hsub : ({i, j} : Finset A) ⊆ B := Finset.insert_subset_iff.mpr
      ⟨hiB, Finset.singleton_subset_iff.mpr hjB⟩
    apply boundarySub_eq_zero_of_subset hsub
    have hi_nins : i ∉ ({j} : Finset A) := by simpa using hij
    ext ω'
    have hins_eq : insert i ({j} : Finset A) = {i, j} := rfl
    have h0 := boundarySub_insert hi_nins (fun ω ↦ x + ∑ a : A, if ω a then h a else 0)
      (fun a ↦ ω' ⟨a.1, by simpa [hins_eq] using a.2⟩)
    rw [boundaryCoord_apply] at h0
    set ω'' := (fun a : {a : A // a ∉ insert i ({j} : Finset A)} ↦
      ω' ⟨a.1, by simpa [hins_eq] using a.2⟩) ∘ (insertComplEquiv {j} hi_nins).symm
    rw [boundarySub_singleton j _ (faceIncl ⟨i, hi_nins⟩ false ω''),
      boundarySub_singleton j _ (faceIncl ⟨i, hi_nins⟩ true ω''),
      boundaryCoord_apply, boundaryCoord_apply] at h0
    have hterm : ∀ a : A,
        (let f (bi bj : Bool) :=
          if faceIncl j bj ((faceIncl ⟨i, hi_nins⟩ bi ω'') ∘ (singletonComplEquiv j).symm) a
          then h a else 0
         (f false false - f false true) - (f true false - f true true) = 0) := fun a ↦ by
      dsimp only
      by_cases haj : a = j
      · subst haj; simp
      · by_cases hai : a = i
        · have heval : ∀ bi bj : Bool,
              faceIncl j bj ((faceIncl ⟨i, hi_nins⟩ bi ω'') ∘ (singletonComplEquiv j).symm) a =
                bi := fun bi bj ↦ by
            rw [faceIncl_of_ne j bj _ haj, Function.comp_apply,
              show (singletonComplEquiv j).symm ⟨a, haj⟩ = ⟨i, hi_nins⟩ from Subtype.ext hai,
              faceIncl_self]
          simp [heval]
        · have hne : (singletonComplEquiv j).symm ⟨a, haj⟩ ≠ ⟨i, hi_nins⟩ := fun h ↦
            hai (congrArg Subtype.val h)
          have heval : ∀ bi bj : Bool,
              faceIncl j bj ((faceIncl ⟨i, hi_nins⟩ bi ω'') ∘ (singletonComplEquiv j).symm) a =
                ω'' ⟨(singletonComplEquiv j).symm ⟨a, haj⟩, hne⟩ := fun bi bj ↦ by
            rw [faceIncl_of_ne j bj _ haj, Function.comp_apply,
              faceIncl_of_ne (⟨i, hi_nins⟩ : {a : A // a ∉ ({j} : Finset A)}) bi ω'' hne]
          simp [heval]
    simp only [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib] at h0
    rw [Finset.sum_eq_zero fun a _ ↦ hterm a] at h0
    change boundarySub {i, j} (fun ω ↦ x + ∑ a : A, if ω a then h a else 0) ω' = 0
    rw [boundarySub_congr_set hins_eq _ ω']
    exact h0

/-- Equivalent sum form of `mem_higherDegreeCube_one_iff`. -/
lemma mem_higherDegreeCube_one_iff_sum (p : (A → Bool) → G) :
    p ∈ higherDegreeCube A 1 G ↔
      ∃ (x : G) (h : A → G), ∀ ω : A → Bool, p ω = x + ∑ a : A, if ω a then h a else 0 := by
  rw [mem_higherDegreeCube_one_iff]; simp only [Finset.sum_filter]

end Examples

/-! ### Cube Symmetries $S_A \ltimes (\mathbb{Z}/2\mathbb{Z})^A$ -/

section Symmetries

variable {A A' : Type*} {G : Type*} [AddCommGroup G]

/-- Coordinate permutation equivalence on $A$-cubes induced by $e : A \simeq A'$. -/
@[expose] def permCubeEquiv (e : A ≃ A') : ((A → Bool) → G) ≃+ ((A' → Bool) → G) where
  toFun p ω' := p (ω' ∘ e)
  invFun q ω := q (ω ∘ e.symm)
  left_inv p := funext fun ω ↦ congrArg p (funext fun a ↦ by simp)
  right_inv q := funext fun ω' ↦ congrArg q (funext fun a' ↦ by simp)
  map_add' _ _ := rfl

/-- Evaluation of `permCubeEquiv`. -/
@[simp, grind =] lemma permCubeEquiv_apply (e : A ≃ A') (p : (A → Bool) → G) (ω' : A' → Bool) :
    permCubeEquiv e p ω' = p (ω' ∘ e) := rfl

/-- Inverse evaluation of `permCubeEquiv`. -/
@[simp, grind =] lemma permCubeEquiv_symm_apply (e : A ≃ A') (q : (A' → Bool) → G) (ω : A → Bool) :
    (permCubeEquiv e).symm q ω = q (ω ∘ e.symm) := rfl

private lemma boundarySub_permCubeEquiv [DecidableEq A] [DecidableEq A'] (e : A ≃ A')
    (B' : Finset A') (p : (A → Bool) → G) (ω'' : {a' : A' // a' ∉ B'} → Bool) :
    let B : Finset A := B'.map e.symm.toEmbedding
    let eCompl : {a : A // a ∉ B} ≃ {a' : A' // a' ∉ B'} :=
      { toFun := fun x ↦ ⟨e x.1, fun h ↦ x.2 (Finset.mem_map.mpr ⟨e x.1, h, by simp⟩)⟩
        invFun := fun y ↦ ⟨e.symm y.1, fun h ↦ by
          obtain ⟨b', hb', hb⟩ := Finset.mem_map.mp h
          exact y.2 (by simpa [e.symm.injective hb] using hb')⟩
        left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
    boundarySub B' (permCubeEquiv e p) ω'' = boundarySub B p (ω'' ∘ eCompl) := by
  intro B eCompl
  rw [boundarySub_apply, boundarySub_apply]
  let eB : B' ≃ B :=
    { toFun := fun b' ↦ ⟨e.symm b'.1, Finset.mem_map.mpr ⟨b'.1, b'.2, rfl⟩⟩
      invFun := fun b ↦ ⟨e b.1, by
        obtain ⟨b', hb', hb⟩ := Finset.mem_map.mp b.2
        simpa [← hb] using hb'⟩
      left_inv := fun b' ↦ Subtype.ext (e.apply_symm_apply b'.1)
      right_inv := fun b ↦ Subtype.ext (e.symm_apply_apply b.1) }
  let eFun : (B' → Bool) ≃ (B → Bool) := Equiv.piCongrLeft' (fun _ ↦ Bool) eB
  refine Fintype.sum_equiv eFun _ _ fun ωB' ↦ ?_
  have hw : cubeWeight (eFun ωB') = cubeWeight ωB' :=
    cubeWeight_comp_equiv eB.symm ωB'
  rw [hw, permCubeEquiv_apply]
  refine congrArg ((-1 : ℤ) ^ cubeWeight ωB' • p ·) (funext fun a ↦ ?_)
  by_cases ha : a ∈ B
  · have ha' : e a ∈ B' := (eB.symm ⟨a, ha⟩).2
    simp [ha, ha', eFun, eB]
  · have ha' : e a ∉ B' := (eCompl ⟨a, ha⟩).2
    simp [ha, ha', eCompl]

private lemma permCubeEquiv_mem_higherDegreeCube_dir [Fintype A] [DecidableEq A] [Fintype A']
    [DecidableEq A'] (e : A ≃ A') (l : ℤ) (p : (A → Bool) → G)
    (hp : p ∈ higherDegreeCube A l G) :
    permCubeEquiv e p ∈ higherDegreeCube A' l G := by
  rw [mem_higherDegreeCube_iff_forall_lt] at hp ⊢
  intro B' hB'
  ext ω''
  rw [boundarySub_permCubeEquiv e B' p ω'', hp (B'.map e.symm.toEmbedding) (by simpa using hB')]
  rfl

/-- Invariance of $\mathcal{P}^{A,l}(G)$ under coordinate relabeling $e : A \simeq A'$. -/
lemma permCubeEquiv_mem_higherDegreeCube_iff [Fintype A] [DecidableEq A] [Fintype A']
    [DecidableEq A'] (e : A ≃ A') (l : ℤ) (p : (A → Bool) → G) :
    permCubeEquiv e p ∈ higherDegreeCube A' l G ↔ p ∈ higherDegreeCube A l G := by
  refine ⟨fun h ↦ ?_, permCubeEquiv_mem_higherDegreeCube_dir e l p⟩
  have h' := permCubeEquiv_mem_higherDegreeCube_dir e.symm l (permCubeEquiv e p) h
  rwa [show permCubeEquiv e.symm (permCubeEquiv e p) = p from
    (permCubeEquiv e).symm_apply_apply p] at h'

/-- Bundled additive equivalence $\mathcal{P}^{A,l}(G) \simeq_+ \mathcal{P}^{A',l}(G)$ induced by
$e : A \simeq A'$. -/
def higherDegreeCubeCongr [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
    (e : A ≃ A') (l : ℤ) : higherDegreeCube A l G ≃+ higherDegreeCube A' l G where
  toFun p := ⟨permCubeEquiv e p.1, (permCubeEquiv_mem_higherDegreeCube_iff e l p.1).mpr p.2⟩
  invFun q :=
    ⟨(permCubeEquiv e).symm q.1, (permCubeEquiv_mem_higherDegreeCube_iff e.symm l q.1).mpr q.2⟩
  left_inv p := Subtype.ext ((permCubeEquiv e).symm_apply_apply p.1)
  right_inv q := Subtype.ext ((permCubeEquiv e).apply_symm_apply q.1)
  map_add' _ _ := rfl

/-- Coordinate-reflection equivalence on $A$-cubes induced by $\sigma \in \{0,1\}^A$. -/
@[expose] def flipCubeEquiv (σ : A → Bool) : ((A → Bool) → G) ≃+ ((A → Bool) → G) where
  toFun p ω := p (fun a ↦ xor (σ a) (ω a))
  invFun p ω := p (fun a ↦ xor (σ a) (ω a))
  left_inv p := funext fun ω ↦ congrArg p (funext fun a ↦ by
    dsimp only; cases σ a <;> cases ω a <;> rfl)
  right_inv p := funext fun ω ↦ congrArg p (funext fun a ↦ by
    dsimp only; cases σ a <;> cases ω a <;> rfl)
  map_add' _ _ := rfl

/-- Evaluation of `flipCubeEquiv`. -/
@[simp, grind =] lemma flipCubeEquiv_apply (σ : A → Bool) (p : (A → Bool) → G) (ω : A → Bool) :
    flipCubeEquiv σ p ω = p (fun a ↦ xor (σ a) (ω a)) := rfl

/-- Inverse of `flipCubeEquiv σ` is itself. -/
@[simp, grind =] lemma flipCubeEquiv_symm (σ : A → Bool) :
    (flipCubeEquiv (G := G) σ).symm = flipCubeEquiv σ := rfl

private lemma negOnePow_cubeWeight_xor (B : Finset A) (σ : A → Bool)
    (ωB : B → Bool) :
    (-1 : ℤ) ^ cubeWeight (fun b : B ↦ xor (σ b.1) (ωB b)) =
      (-1 : ℤ) ^ #{b : B | σ b.1 = true} * (-1 : ℤ) ^ cubeWeight ωB := by
  classical
  have hcard : ∀ f : B → Bool, (-1 : ℤ) ^ cubeWeight f =
      ∏ b : B, (-1 : ℤ) ^ (if f b then 1 else 0) := fun f ↦ by
    rw [cubeWeight_eq_sum, negOnePow_sum_nat]
  rw [hcard, hcard, Finset.card_filter, negOnePow_sum_nat, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  cases σ b.1 <;> cases ωB b <;> rfl

/-- Transformation law of $\delta_B$ under coordinate reflection `flipCubeEquiv σ`. -/
lemma boundarySub_flipCubeEquiv [DecidableEq A] (σ : A → Bool) (B : Finset A) (p : (A → Bool) → G)
    (ω' : {a : A // a ∉ B} → Bool) :
    boundarySub B (flipCubeEquiv σ p) ω' =
      (-1 : ℤ) ^ #{b : B | σ b.1 = true} •
        boundarySub B p (fun a ↦ xor (σ a.1) (ω' a)) := by
  rw [boundarySub_apply, boundarySub_apply, zsmul_sum_int]
  let eB : (B → Bool) ≃ (B → Bool) :=
    { toFun := fun ωB b ↦ xor (σ b.1) (ωB b)
      invFun := fun ωB b ↦ xor (σ b.1) (ωB b)
      left_inv := fun ωB ↦ funext fun b ↦ by
        dsimp only; cases σ b.1 <;> cases ωB b <;> rfl
      right_inv := fun ωB ↦ funext fun b ↦ by
        dsimp only; cases σ b.1 <;> cases ωB b <;> rfl }
  refine Fintype.sum_equiv eB _ _ fun ωB ↦ ?_
  have hinc : (fun a ↦ xor (σ a) (faceSubIncl B ωB ω' a)) =
      faceSubIncl B (eB ωB) (fun a ↦ xor (σ a.1) (ω' a)) := funext fun a ↦ by
    by_cases ha : a ∈ B <;> simp [ha, eB]
  rw [flipCubeEquiv_apply, hinc, ← mul_zsmul]
  have hpow : (-1 : ℤ) ^ cubeWeight ωB =
      (-1 : ℤ) ^ #{b : B | σ b.1 = true} * (-1 : ℤ) ^ cubeWeight (eB ωB) := by
    have h1 := negOnePow_cubeWeight_xor B σ (eB ωB)
    have hback : (fun b : B ↦ xor (σ b.1) (eB ωB b)) = ωB := funext fun b ↦ by
      change xor (σ b.1) (xor (σ b.1) (ωB b)) = ωB b
      cases σ b.1 <;> cases ωB b <;> rfl
    simpa [hback] using h1
  rw [hpow]

/-- Invariance of $\mathcal{P}^{A,l}(G)$ under coordinate reflections
$(\mathbb{Z}/2\mathbb{Z})^A$. -/
lemma flipCubeEquiv_mem_higherDegreeCube_iff [Fintype A] [DecidableEq A] (σ : A → Bool) (l : ℤ)
    (p : (A → Bool) → G) :
    flipCubeEquiv σ p ∈ higherDegreeCube A l G ↔ p ∈ higherDegreeCube A l G := by
  rw [mem_higherDegreeCube_iff_forall_lt, mem_higherDegreeCube_iff_forall_lt]
  refine forall₂_congr fun B _ ↦ ⟨fun h ↦ funext fun ω' ↦ ?_, fun h ↦ funext fun ω' ↦ ?_⟩
  · have h0 := congrFun h (fun a ↦ xor (σ a.1) (ω' a))
    rw [boundarySub_flipCubeEquiv] at h0
    have heq : (fun a : {a : A // a ∉ B} ↦ xor (σ a.1) (xor (σ a.1) (ω' a))) = ω' :=
      funext fun a ↦ by cases σ a.1 <;> cases ω' a <;> rfl
    rw [heq, Pi.zero_apply, negOnePow_zsmul_eq_zero_iff] at h0
    exact h0
  · rw [boundarySub_flipCubeEquiv, h, Pi.zero_apply, zsmul_zero]; rfl

/-- Semidirect cube symmetry $S_A \ltimes (\mathbb{Z}/2\mathbb{Z})^A$ on $A$-cubes. -/
@[expose] def cubeSymmEquiv (e : A ≃ A) (σ : A → Bool) :
    ((A → Bool) → G) ≃+ ((A → Bool) → G) :=
  (permCubeEquiv e).trans (flipCubeEquiv σ)

/-- Invariance of $\mathcal{P}^{A,l}(G)$ under $S_A \ltimes (\mathbb{Z}/2\mathbb{Z})^A$. -/
lemma cubeSymmEquiv_mem_higherDegreeCube_iff [Fintype A] [DecidableEq A] (e : A ≃ A)
    (σ : A → Bool) (l : ℤ) (p : (A → Bool) → G) :
    cubeSymmEquiv e σ p ∈ higherDegreeCube A l G ↔ p ∈ higherDegreeCube A l G := by
  simp [cubeSymmEquiv, flipCubeEquiv_mem_higherDegreeCube_iff,
    permCubeEquiv_mem_higherDegreeCube_iff]

/-- Single-coordinate reflection $(p_{0_i}, p_{1_i}) \mapsto (p_{1_i}, p_{0_i})$. -/
@[expose] def swapCoordEquiv [DecidableEq A] (i : A) :
    ((A → Bool) → G) ≃+ ((A → Bool) → G) :=
  flipCubeEquiv (fun a ↦ decide (a = i))

/-- Evaluating `swapCoordEquiv i` on `faceIncl i false ω'` yields `faceIncl i true ω'`. -/
@[simp, grind =] lemma swapCoordEquiv_faceIncl_false [DecidableEq A] (i : A)
    (p : (A → Bool) → G) (ω' : {a : A // a ≠ i} → Bool) :
    swapCoordEquiv i p (faceIncl i false ω') = p (faceIncl i true ω') := by
  refine congrArg p (funext fun a ↦ ?_)
  by_cases ha : a = i
  · subst ha; simp
  · simp [ha]

/-- Evaluating `swapCoordEquiv i` on `faceIncl i true ω'` yields `faceIncl i false ω'`. -/
@[simp, grind =] lemma swapCoordEquiv_faceIncl_true [DecidableEq A] (i : A)
    (p : (A → Bool) → G) (ω' : {a : A // a ≠ i} → Bool) :
    swapCoordEquiv i p (faceIncl i true ω') = p (faceIncl i false ω') := by
  refine congrArg p (funext fun a ↦ ?_)
  by_cases ha : a = i
  · subst ha; simp
  · simp [ha]

/-- Invariance of $\mathcal{P}^{A,l}(G)$ under coordinate swap `swapCoordEquiv i`. -/
lemma swapCoordEquiv_mem_higherDegreeCube_iff [Fintype A] [DecidableEq A] (i : A) (l : ℤ)
    (p : (A → Bool) → G) :
    swapCoordEquiv i p ∈ higherDegreeCube A l G ↔ p ∈ higherDegreeCube A l G :=
  flipCubeEquiv_mem_higherDegreeCube_iff _ l p

/-- Bundled involution on $\mathcal{P}^{A,l}(G)$ swapping the $0_i$ and $1_i$ faces. -/
def swapCoordCubeEquiv [Fintype A] [DecidableEq A] (i : A) (l : ℤ) :
    higherDegreeCube A l G ≃+ higherDegreeCube A l G where
  toFun p := ⟨swapCoordEquiv i p.1, (swapCoordEquiv_mem_higherDegreeCube_iff i l p.1).mpr p.2⟩
  invFun p := ⟨swapCoordEquiv i p.1, (swapCoordEquiv_mem_higherDegreeCube_iff i l p.1).mpr p.2⟩
  left_inv p := Subtype.ext ((flipCubeEquiv _).left_inv p.1)
  right_inv p := Subtype.ext ((flipCubeEquiv _).right_inv p.1)
  map_add' _ _ := rfl

end Symmetries

end Papers.arxiv_2508_08968
