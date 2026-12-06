module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivek S Borkar, S Sowmya, Raghavendra
   Tripathi, "Small noise limits of Markov chains and the PageRank", arXiv:2503.05137,
   https://arxiv.org/abs/2503.05137v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_05137.ClosedClasses

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Nat.Find

/-!
# Markov Chain Tree Polynomial Expansion for Singularly Perturbed Chains

This module formalizes the rooted in-arborescence decomposition, leading-order polynomial
expansion, and zero-noise limit via the Markov Chain Tree Theorem for singularly perturbed finite
stochastic matrices $P_\varepsilon = (1 - \varepsilon) P + \varepsilon Q$ without transient states:

1. **Class index and inter-class exit vertices**: `classIdx`, `mem_classes_classIdx`,
   `classIdx_eq_of_mem`, `exitVertices`, `mem_exitVertices`, `card_exitVertices_ge`,
   `arborescenceWeight_perturbed_le_pow`.
2. **Combinatorial bijection for minimal-exit in-arborescences**: `MinimalExitArb` and
   `minimalExitArbEquiv` decompose each minimal-exit in-arborescence rooted at $v \in C_{k_0}$
   into a class-level skeleton in-arborescence rooted at $k_0$, an internal in-arborescence on
   $C_{k_0}$ rooted at $v$, and for each $\ell \neq k_0$ a unique exit vertex $x_\ell \in C_\ell$,
   an internal in-arborescence on $C_\ell$ rooted at $x_\ell$, and a target state in $C_{p(\ell)}$.
3. **Leading-order polynomial expansion and Markov chain tree limit**: `aggMatrixNoT`,
   `leadingArbCoeff`, `sum_minimalExitArb_leadingWeight`, `treeWeightSum_perturbed_expansion`, and
   `tendsto_stationary_via_treeWeightSum`.

## Main declarations

* `classIdx`, `mem_classes_classIdx`, `classIdx_eq_of_mem`, `exitVertices`, `mem_exitVertices`,
  `card_exitVertices_ge`, `arborescenceWeight_perturbed_le_pow`.
* `MinimalExitArb`, `MinimalExitArb.mem_rootClass_of_mem`,
  `MinimalExitArb.existsUnique_exit_of_ne`, `MinimalExitArb.restrictNonRoot`,
  `MinimalExitArb.isInArborescence_restrictNonRoot`, `MinimalExitArb.restrictRoot`,
  `MinimalExitArb.isInArborescence_restrictRoot`, `MinimalExitArb.classMap`,
  `MinimalExitArb.isInArborescence_classMap`, `minimalExitArbEquiv`.
* `aggMatrixNoT`, `leadingArbCoeff`, `sum_minimalExitArb_leadingWeight`,
  `treeWeightSum_perturbed_expansion`, `tendsto_stationary_via_treeWeightSum`.

## Source correspondence

Corresponds to `main-2.tex` (Proposition 3.1 in Section 3 and Proposition 4.1 in Section 4)
in the regime without transient states.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix Topology
open Filter Finset ProbabilityTheory

namespace Papers.arxiv_2503_05137

section Helpers

private lemma prod_le_pow_card_of_nonneg {ι : Type*} (s : Finset ι) (g : ι → ℝ) (c : ℝ)
    (hnn : ∀ x ∈ s, 0 ≤ g x) (hle : ∀ x ∈ s, g x ≤ c) : ∏ x ∈ s, g x ≤ c ^ s.card := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx, pow_succ']
    exact mul_le_mul (hle x (Finset.mem_insert_self x s))
      (ih (fun y hy ↦ hnn y (Finset.mem_insert_of_mem hy))
        (fun y hy ↦ hle y (Finset.mem_insert_of_mem hy)))
      (Finset.prod_nonneg fun y hy ↦ hnn y (Finset.mem_insert_of_mem hy))
      (le_trans (hnn x (Finset.mem_insert_self x s)) (hle x (Finset.mem_insert_self x s)))

private lemma prod_le_one_of_nonneg {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    (hnn : ∀ x ∈ s, 0 ≤ g x) (hle : ∀ x ∈ s, g x ≤ 1) : ∏ x ∈ s, g x ≤ 1 := by
  simpa using prod_le_pow_card_of_nonneg s g 1 hnn hle

private lemma card_fin_ne {m : ℕ} (k₀ : Fin m) : Fintype.card {ℓ : Fin m // ℓ ≠ k₀} = m - 1 := by
  rw [Fintype.card_subtype, show Finset.univ.filter (fun ℓ : Fin m ↦ ℓ ≠ k₀) =
    Finset.univ.erase k₀ by ext ℓ; simp [Finset.mem_erase],
    Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_fin]

private lemma prod_fin_ne_eq_erase {m : ℕ} (k₀ : Fin m) (g : Fin m → ℝ) :
    (∏ ℓ : {ℓ : Fin m // ℓ ≠ k₀}, g ℓ.1) = ∏ ℓ ∈ Finset.univ.erase k₀, g ℓ := by
  rw [show (Finset.univ.erase k₀ : Finset (Fin m)) =
    Finset.univ.filter (fun ℓ : Fin m ↦ ℓ ≠ k₀) by ext ℓ; simp [Finset.mem_erase]]
  exact (Finset.prod_subtype (Finset.univ.filter (fun ℓ : Fin m ↦ ℓ ≠ k₀))
    (p := fun ℓ : Fin m ↦ ℓ ≠ k₀) (fun _ ↦ by simp) g).symm

private lemma sum_subtype_eq_sum_filter' {α : Type*} [Fintype α]
    (p : α → Prop) [DecidablePred p] [Fintype {x : α // p x}] (g : α → ℝ) :
    (∑ x : {x : α // p x}, g x.1) = ∑ x ∈ Finset.univ.filter p, g x :=
  (Finset.sum_subtype (Finset.univ.filter p) (p := p) (fun _ ↦ by simp) g).symm

private lemma subtype_heq_of_val_eq {α : Type*} {P Q : α → Prop}
    (hPQ : ∀ a, P a ↔ Q a) {x : {a // P a}} {y : {a // Q a}} (hxy : x.1 = y.1) : HEq x y := by
  rcases x with ⟨a, ha⟩; rcases y with ⟨b, hb⟩; dsimp only at hxy; subst hxy
  obtain rfl : P = Q := funext fun z ↦ propext (hPQ z); rfl

private lemma minimalExitArbTarget_ext {m : ℕ} (k₀ : Fin m) (C : Fin m → Type*) {v₀ : C k₀}
    {p₁ p₂ : {p : Fin m → Fin m // Matrix.IsInArborescence k₀ p}}
    {h₁ h₂ : {h₀ : C k₀ → C k₀ // Matrix.IsInArborescence v₀ h₀}}
    {r₁ : ∀ ℓ : {ℓ : Fin m // ℓ ≠ k₀},
      Σ x : C ℓ.1, {h : C ℓ.1 → C ℓ.1 // Matrix.IsInArborescence x h} × C (p₁.1 ℓ.1)}
    {r₂ : ∀ ℓ : {ℓ : Fin m // ℓ ≠ k₀},
      Σ x : C ℓ.1, {h : C ℓ.1 → C ℓ.1 // Matrix.IsInArborescence x h} × C (p₂.1 ℓ.1)}
    (hp : p₁.1 = p₂.1) (hh : h₁.1 = h₂.1) (hx : ∀ ℓ, (r₁ ℓ).1 = (r₂ ℓ).1)
    (hr : ∀ ℓ, HEq (r₁ ℓ).2.1.1 (r₂ ℓ).2.1.1) (hy : ∀ ℓ, HEq (r₁ ℓ).2.2 (r₂ ℓ).2.2) :
    (⟨p₁, h₁, r₁⟩ : (p : {p : Fin m → Fin m // Matrix.IsInArborescence k₀ p}) ×
      {h₀ : C k₀ → C k₀ // Matrix.IsInArborescence v₀ h₀} ×
      (∀ ℓ : {ℓ : Fin m // ℓ ≠ k₀},
        Σ x : C ℓ.1, {h : C ℓ.1 → C ℓ.1 // Matrix.IsInArborescence x h} × C (p.1 ℓ.1))) =
      ⟨p₂, h₂, r₂⟩ := by
  rcases p₁ with ⟨p₁, hp₁⟩; rcases p₂ with ⟨p₂, hp₂⟩; dsimp only at hp; subst hp
  rcases h₁ with ⟨h₁, hh₁⟩; rcases h₂ with ⟨h₂, hh₂⟩; dsimp only at hh; subst hh
  obtain rfl : r₁ = r₂ := funext fun ℓ ↦ by
    rcases h₁' : r₁ ℓ with ⟨x₁, ⟨u₁, hu₁⟩, y₁⟩; rcases h₂' : r₂ ℓ with ⟨x₂, ⟨u₂, hu₂⟩, y₂⟩
    have hxℓ := hx ℓ; rw [h₁', h₂'] at hxℓ; dsimp only at hxℓ; subst hxℓ
    have hrℓ := hr ℓ; rw [h₁', h₂'] at hrℓ; dsimp only at hrℓ; obtain rfl := eq_of_heq hrℓ
    have hyℓ := hy ℓ; rw [h₁', h₂'] at hyℓ; dsimp only at hyℓ; obtain rfl := eq_of_heq hyℓ
    rfl
  rfl

private lemma exists_step_out_of_iter {S : Type*} {C : Set S} {f : S → S} {y : S} (hy : y ∈ C)
    {k : ℕ} (hk : f^[k] y ∉ C) : ∃ x ∈ C, f x ∉ C := by
  induction k with
  | zero => exact absurd hy hk
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at hk
    by_cases hfk : f^[k] y ∈ C
    · exact ⟨f^[k] y, hfk, hk⟩
    · exact ih hfk

private lemma iterate_subtype_eq_of_not_hit {S : Type*} {C : Set S} {x₀ : C} {h : C → C}
    {g : S → S} (hstep : ∀ y : C, y ≠ x₀ → (h y).1 = g y.1) {y : C} {m : ℕ}
    (hmin : ∀ s < m, h^[s] y ≠ x₀) : ∀ s ≤ m, (h^[s] y).1 = g^[s] y.1 := fun s hs ↦ by
  induction s with
  | zero => rfl
  | succ s ih =>
    have hlt : s < m := Nat.lt_of_succ_le hs
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      hstep (h^[s] y) (hmin s hlt), ih hlt.le]

private lemma stochastic_entry_le_one {S : Type*} [Fintype S] {M : Matrix S S ℝ}
    (hM : IsStochasticMatrix M) (x y : S) : M x y ≤ 1 := by
  rw [← hM.row_sum x]; exact Finset.single_le_sum (fun z _ ↦ hM.nonneg x z) (Finset.mem_univ y)

end Helpers

section ExitVertices

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The unique closed communicating class index `k : Fin D.m` containing `x : S` when
`D.transientSet = ∅`. -/
noncomputable def classIdx {P : Matrix S S ℝ} (D : ClosedClassDecomposition P)
    (hnoT : D.transientSet = ∅) (x : S) : Fin D.m :=
  (by
    by_contra hnot; push Not at hnot
    have hxT : x ∈ D.transientSet := (D.mem_transientSet_iff x).mpr hnot
    rw [hnoT] at hxT; exact hxT : ∃ k : Fin D.m, x ∈ D.classes k).choose

/-- Every state `x : S` belongs to `D.classes (classIdx D hnoT x)`. -/
theorem mem_classes_classIdx {P : Matrix S S ℝ} (D : ClosedClassDecomposition P)
    (hnoT : D.transientSet = ∅) (x : S) : x ∈ D.classes (classIdx D hnoT x) :=
  (by
    by_contra hnot; push Not at hnot
    have hxT : x ∈ D.transientSet := (D.mem_transientSet_iff x).mpr hnot
    rw [hnoT] at hxT; exact hxT : ∃ k : Fin D.m, x ∈ D.classes k).choose_spec

/-- Uniqueness characterization of `classIdx`: if `x ∈ D.classes k`, then
`classIdx D hnoT x = k`. -/
theorem classIdx_eq_of_mem {P : Matrix S S ℝ} (D : ClosedClassDecomposition P)
    (hnoT : D.transientSet = ∅) {x : S} {k : Fin D.m} (hx : x ∈ D.classes k) :
    classIdx D hnoT x = k := D.mem_unique (mem_classes_classIdx D hnoT x) hx

/-- The finite set of non-root vertices `x ≠ v` whose image `f x` exits
`D.classes (classIdx D hnoT x)`. -/
noncomputable def exitVertices {P : Matrix S S ℝ} (D : ClosedClassDecomposition P)
    (hnoT : D.transientSet = ∅) (v : S) (f : S → S) : Finset S := by
  classical
  exact Finset.univ.filter (fun x ↦ x ≠ v ∧ f x ∉ D.classes (classIdx D hnoT x))

/-- Definitional equality for `exitVertices`. -/
theorem exitVertices_def {P : Matrix S S ℝ} (D : ClosedClassDecomposition P)
    (hnoT : D.transientSet = ∅) (v : S) (f : S → S) :
    exitVertices D hnoT v f =
      let _ := Classical.decPred (fun x ↦ x ≠ v ∧ f x ∉ D.classes (classIdx D hnoT x))
      Finset.univ.filter (fun x ↦ x ≠ v ∧ f x ∉ D.classes (classIdx D hnoT x)) := by
  classical
  unfold exitVertices; congr 1

/-- Membership characterization for `exitVertices`. -/
@[simp, grind =]
theorem mem_exitVertices {P : Matrix S S ℝ} (D : ClosedClassDecomposition P)
    (hnoT : D.transientSet = ∅) (v : S) (f : S → S) (x : S) :
    x ∈ exitVertices D hnoT v f ↔ x ≠ v ∧ f x ∉ D.classes (classIdx D hnoT x) := by
  classical
  unfold exitVertices; simp

private lemma exists_exit_of_ne {P : Matrix S S ℝ} (D : ClosedClassDecomposition P)
    {k₀ : Fin D.m} {v : S} (hv : v ∈ D.classes k₀)
    {f : S → S} (hf : Matrix.IsInArborescence v f) {ℓ : Fin D.m} (hℓ : ℓ ≠ k₀) :
    ∃ x ∈ D.classes ℓ, f x ∉ D.classes ℓ := by
  obtain ⟨y, hy⟩ := (D.isClosedClass ℓ).nonempty
  obtain ⟨k, hk⟩ := ((Matrix.isInArborescence_iff v f).mp hf).2 y
  exact exists_step_out_of_iter hy (hk ▸ fun hv' ↦ hℓ (D.mem_unique hv' hv))

/-- Every in-arborescence rooted at `v ∈ D.classes k₀` has at least `D.m - 1` inter-class exit
vertices. -/
theorem card_exitVertices_ge {P : Matrix S S ℝ} (D : ClosedClassDecomposition P)
    (hnoT : D.transientSet = ∅) {k₀ : Fin D.m} {v : S} (hv : v ∈ D.classes k₀)
    {f : S → S} (hf : Matrix.IsInArborescence v f) :
    D.m - 1 ≤ (exitVertices D hnoT v f).card := by
  classical
  have hex : ∀ ℓ : {ℓ : Fin D.m // ℓ ≠ k₀},
      ∃ x : exitVertices D hnoT v f, classIdx D hnoT x.1 = ℓ.1 := by
    rintro ⟨ℓ, hℓ⟩
    obtain ⟨x, hx_mem, hx_exit⟩ := exists_exit_of_ne D hv hf hℓ
    refine ⟨⟨x, (mem_exitVertices D hnoT v f x).mpr
      ⟨fun hxv ↦ hℓ (D.mem_unique hx_mem (hxv ▸ hv)), ?_⟩⟩, classIdx_eq_of_mem D hnoT hx_mem⟩
    rwa [classIdx_eq_of_mem D hnoT hx_mem]
  let g : {ℓ : Fin D.m // ℓ ≠ k₀} → exitVertices D hnoT v f := fun ℓ ↦ (hex ℓ).choose
  have hcard := Fintype.card_le_of_injective g fun ℓ₁ ℓ₂ h12 ↦
    Subtype.ext (((hex ℓ₁).choose_spec.symm.trans
      (congrArg (fun u ↦ classIdx D hnoT u.1) h12)).trans (hex ℓ₂).choose_spec)
  rwa [Fintype.card_coe, card_fin_ne k₀] at hcard

omit [DecidableEq S] in
/-- Convex perturbation `(1 - ε) • P + ε • Q` of two row-stochastic matrices is row-stochastic
for `ε ∈ [0, 1]`. -/
theorem isStochasticMatrix_perturbed {P Q : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (hQ : IsStochasticMatrix Q)
    {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    IsStochasticMatrix ((1 - ε) • P + ε • Q) := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hε.2) (hP.nonneg x y))
      (mul_nonneg hε.1 (hQ.nonneg x y))
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hP.row_sum x, hQ.row_sum x]; ring

private lemma perturbed_exit_entry_eq {P Q : Matrix S S ℝ}
    (D : ClosedClassDecomposition P) (hnoT : D.transientSet = ∅)
    (v : S) (f : S → S) (ε : ℝ) {x : S} (hx : x ∈ exitVertices D hnoT v f) :
    ((1 - ε) • P + ε • Q) x (f x) = ε * Q x (f x) := by
  have hx' := (mem_exitVertices D hnoT v f x).mp hx
  have hclosed := (isClosedClass_iff P (D.classes (classIdx D hnoT x))).mp
    (D.isClosedClass (classIdx D hnoT x))
  simp [hclosed.2 x (mem_classes_classIdx D hnoT x) (f x) hx'.2]

/-- For `ε ∈ [0, 1]`, the perturbed in-arborescence weight is nonnegative and bounded above by
`ε ^ (exitVertices D hnoT v f).card`. -/
theorem arborescenceWeight_perturbed_le_pow {P Q : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (hQ : IsStochasticMatrix Q)
    (D : ClosedClassDecomposition P) (hnoT : D.transientSet = ∅)
    {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) {v : S} {f : S → S}
    (_hf : Matrix.IsInArborescence v f) :
    0 ≤ Matrix.arborescenceWeight ((1 - ε) • P + ε • Q) v f ∧
      Matrix.arborescenceWeight ((1 - ε) • P + ε • Q) v f ≤
        ε ^ (exitVertices D hnoT v f).card := by
  let Pε := (1 - ε) • P + ε • Q
  have hPε : IsStochasticMatrix Pε := isStochasticMatrix_perturbed hP hQ hε
  refine ⟨Matrix.arborescenceWeight_nonneg hPε.nonneg v f, ?_⟩
  have hsub : exitVertices D hnoT v f ⊆ Finset.univ.erase v := fun x hx ↦
    Finset.mem_erase.mpr ⟨((mem_exitVertices D hnoT v f x).mp hx).1, Finset.mem_univ x⟩
  rw [Matrix.arborescenceWeight_def, ← Finset.prod_sdiff hsub]
  have hnon_le : ∏ x ∈ Finset.univ.erase v \ exitVertices D hnoT v f, Pε x (f x) ≤ 1 :=
    prod_le_one_of_nonneg _ (fun x ↦ Pε x (f x))
      (fun x _ ↦ hPε.nonneg x (f x)) (fun x _ ↦ stochastic_entry_le_one hPε x (f x))
  have hexit_le : ∏ x ∈ exitVertices D hnoT v f, Pε x (f x) ≤
      ε ^ (exitVertices D hnoT v f).card :=
    prod_le_pow_card_of_nonneg _ (fun x ↦ Pε x (f x)) ε
      (fun x _ ↦ hPε.nonneg x (f x)) fun x hx ↦ by
        dsimp only [Pε]; rw [perturbed_exit_entry_eq D hnoT v f ε hx]
        exact (mul_le_mul_of_nonneg_left (stochastic_entry_le_one hQ x (f x)) hε.1).trans
          (mul_one ε).le
  calc (∏ x ∈ Finset.univ.erase v \ exitVertices D hnoT v f, Pε x (f x)) *
        (∏ x ∈ exitVertices D hnoT v f, Pε x (f x))
      ≤ 1 * (∏ x ∈ exitVertices D hnoT v f, Pε x (f x)) :=
        mul_le_mul_of_nonneg_right hnon_le
          (Finset.prod_nonneg fun x _ ↦ hPε.nonneg x (f x))
    _ = ∏ x ∈ exitVertices D hnoT v f, Pε x (f x) := one_mul _
    _ ≤ ε ^ (exitVertices D hnoT v f).card := hexit_le

end ExitVertices

section MinimalExitArborescence

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The subtype of in-arborescences rooted at `v` achieving the minimal inter-class exit count
`D.m - 1`. -/
abbrev MinimalExitArb {P : Matrix S S ℝ} (D : ClosedClassDecomposition P)
    (hnoT : D.transientSet = ∅) (v : S) : Type _ :=
  {f : S → S // Matrix.IsInArborescence v f ∧ (exitVertices D hnoT v f).card = D.m - 1}

noncomputable instance instFintypeMinimalExitArb {P : Matrix S S ℝ}
    (D : ClosedClassDecomposition P) (hnoT : D.transientSet = ∅) (v : S) :
    Fintype (MinimalExitArb D hnoT v) := by
  classical
  exact Subtype.fintype _

/-- Underlying functional graph of a `MinimalExitArb`. -/
theorem MinimalExitArb.isInArborescence {P : Matrix S S ℝ} {D : ClosedClassDecomposition P}
    {hnoT : D.transientSet = ∅} {v : S} (f : MinimalExitArb D hnoT v) :
    Matrix.IsInArborescence v f.1 := f.2.1

/-- Exit vertex cardinality of a `MinimalExitArb`. -/
theorem MinimalExitArb.card_exitVertices {P : Matrix S S ℝ} {D : ClosedClassDecomposition P}
    {hnoT : D.transientSet = ∅} {v : S} (f : MinimalExitArb D hnoT v) :
    (exitVertices D hnoT v f.1).card = D.m - 1 := f.2.2

private noncomputable def classExitFinset {P : Matrix S S ℝ} (D : ClosedClassDecomposition P)
    (hnoT : D.transientSet = ∅) (v : S) (f : S → S) (ℓ : Fin D.m) : Finset S := by
  classical
  exact (exitVertices D hnoT v f).filter (fun x ↦ classIdx D hnoT x = ℓ)

private lemma mem_classExitFinset {P : Matrix S S ℝ} (D : ClosedClassDecomposition P)
    (hnoT : D.transientSet = ∅) (v : S) (f : S → S) (ℓ : Fin D.m) (x : S) :
    x ∈ classExitFinset D hnoT v f ℓ ↔
      x ∈ exitVertices D hnoT v f ∧ classIdx D hnoT x = ℓ := by
  classical
  unfold classExitFinset; simp

private lemma exitVertices_eq_biUnion_classExitFinset {P : Matrix S S ℝ}
    (D : ClosedClassDecomposition P) (hnoT : D.transientSet = ∅) (v : S) (f : S → S) :
    exitVertices D hnoT v f =
      (Finset.univ : Finset (Fin D.m)).biUnion (classExitFinset D hnoT v f) := by
  ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_classExitFinset]
  exact ⟨fun hx ↦ ⟨classIdx D hnoT x, hx, rfl⟩, fun ⟨_, hx, _⟩ ↦ hx⟩

private lemma pairwiseDisjoint_classExitFinset {P : Matrix S S ℝ}
    (D : ClosedClassDecomposition P) (hnoT : D.transientSet = ∅) (v : S) (f : S → S) :
    Set.PairwiseDisjoint (Finset.univ : Finset (Fin D.m)) (classExitFinset D hnoT v f) := by
  intro i _ j _ hij; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
  intro x hxi hxj; rw [mem_classExitFinset] at hxi hxj; exact hij (hxi.2.symm.trans hxj.2)

private lemma card_classExitFinset_props {P : Matrix S S ℝ}
    {D : ClosedClassDecomposition P} {hnoT : D.transientSet = ∅}
    {k₀ : Fin D.m} {v : S} (hv : v ∈ D.classes k₀) (f : MinimalExitArb D hnoT v) :
    (classExitFinset D hnoT v f.1 k₀).card = 0 ∧
      ∀ ℓ : Fin D.m, ℓ ≠ k₀ → (classExitFinset D hnoT v f.1 ℓ).card = 1 := by
  have hm_pos : 1 ≤ D.m := D.m_pos
  have hsum_card : (classExitFinset D hnoT v f.1 k₀).card +
      ∑ ℓ ∈ Finset.univ.erase k₀, (classExitFinset D hnoT v f.1 ℓ).card = D.m - 1 := by
    rw [Finset.add_sum_erase Finset.univ (fun ℓ ↦ (classExitFinset D hnoT v f.1 ℓ).card)
        (Finset.mem_univ k₀),
      ← Finset.card_biUnion (pairwiseDisjoint_classExitFinset D hnoT v f.1),
      ← exitVertices_eq_biUnion_classExitFinset D hnoT v f.1, f.2.2]
  have hge_one : ∀ ℓ ∈ Finset.univ.erase k₀, 1 ≤ (classExitFinset D hnoT v f.1 ℓ).card :=
    fun ℓ hℓ ↦ by
      obtain ⟨x, hx_mem, hx_exit⟩ := exists_exit_of_ne D hv f.2.1 (Finset.ne_of_mem_erase hℓ)
      refine Finset.card_pos.mpr ⟨x, (mem_classExitFinset D hnoT v f.1 ℓ x).mpr
        ⟨(mem_exitVertices D hnoT v f.1 x).mpr
          ⟨fun hxv ↦ (Finset.ne_of_mem_erase hℓ) (D.mem_unique hx_mem (hxv ▸ hv)), ?_⟩,
          classIdx_eq_of_mem D hnoT hx_mem⟩⟩
      rwa [classIdx_eq_of_mem D hnoT hx_mem]
  have hcard_erase : (Finset.univ.erase k₀).card = D.m - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_fin]
  have hsum_ge : D.m - 1 ≤ ∑ ℓ ∈ Finset.univ.erase k₀, (classExitFinset D hnoT v f.1 ℓ).card :=
    le_trans (by simp [hcard_erase]) (Finset.sum_le_sum hge_one)
  refine ⟨by omega, fun ℓ hℓ ↦ ?_⟩
  have hmem : ℓ ∈ Finset.univ.erase k₀ := Finset.mem_erase.mpr ⟨hℓ, Finset.mem_univ ℓ⟩
  have hsplit := Finset.add_sum_erase (Finset.univ.erase k₀)
    (fun j ↦ (classExitFinset D hnoT v f.1 j).card) hmem
  have hrest_ge : D.m - 2 ≤
      ∑ j ∈ (Finset.univ.erase k₀).erase ℓ, (classExitFinset D hnoT v f.1 j).card :=
    le_trans (by simp [Finset.card_erase_of_mem hmem, hcard_erase, Nat.sub_sub])
      (Finset.sum_le_sum fun j hj ↦ hge_one j (Finset.erase_subset ℓ _ hj))
  have h1 := hge_one ℓ hmem; omega

/-- For a minimal-exit in-arborescence rooted at `v ∈ D.classes k₀`, no vertex in `D.classes k₀`
exits `D.classes k₀`. -/
theorem MinimalExitArb.mem_rootClass_of_mem {P : Matrix S S ℝ}
    {D : ClosedClassDecomposition P} {hnoT : D.transientSet = ∅}
    {k₀ : Fin D.m} {v : S} (hv : v ∈ D.classes k₀)
    (f : MinimalExitArb D hnoT v) {x : S} (hx : x ∈ D.classes k₀) : f.1 x ∈ D.classes k₀ := by
  by_cases hxv : x = v
  · rw [hxv, ((Matrix.isInArborescence_iff v f.1).mp f.isInArborescence).1]; exact hv
  · by_contra hnot
    have hxE : x ∈ classExitFinset D hnoT v f.1 k₀ := by
      rw [mem_classExitFinset, mem_exitVertices]
      refine ⟨⟨hxv, ?_⟩, classIdx_eq_of_mem D hnoT hx⟩; rwa [classIdx_eq_of_mem D hnoT hx]
    rw [Finset.card_eq_zero.mp (card_classExitFinset_props hv f).1] at hxE
    exact Finset.notMem_empty x hxE

/-- For a minimal-exit in-arborescence rooted at `v ∈ D.classes k₀` and each `ℓ ≠ k₀`, there is
a unique vertex in `D.classes ℓ` whose image leaves `D.classes ℓ`. -/
theorem MinimalExitArb.existsUnique_exit_of_ne {P : Matrix S S ℝ}
    {D : ClosedClassDecomposition P} {hnoT : D.transientSet = ∅}
    {k₀ : Fin D.m} {v : S} (hv : v ∈ D.classes k₀)
    (f : MinimalExitArb D hnoT v) {ℓ : Fin D.m} (hℓ : ℓ ≠ k₀) :
    ∃! x : D.classes ℓ, f.1 x.1 ∉ D.classes ℓ := by
  obtain ⟨x₀, hx₀_eq⟩ := Finset.card_eq_one.mp ((card_classExitFinset_props hv f).2 ℓ hℓ)
  have hx₀_mem_E : x₀ ∈ classExitFinset D hnoT v f.1 ℓ := hx₀_eq ▸ Finset.mem_singleton_self x₀
  rw [mem_classExitFinset, mem_exitVertices] at hx₀_mem_E
  refine ⟨⟨x₀, hx₀_mem_E.2 ▸ mem_classes_classIdx D hnoT x₀⟩, hx₀_mem_E.2 ▸ hx₀_mem_E.1.2,
    fun y _ ↦ ?_⟩
  have hy_E : y.1 ∈ classExitFinset D hnoT v f.1 ℓ := by
    rw [mem_classExitFinset, mem_exitVertices]
    refine ⟨⟨fun hyv ↦ hℓ (D.mem_unique y.2 (hyv ▸ hv)), ?_⟩, classIdx_eq_of_mem D hnoT y.2⟩
    rwa [classIdx_eq_of_mem D hnoT y.2]
  exact Subtype.ext (Finset.mem_singleton.mp (hx₀_eq ▸ hy_E))

/-- The unique vertex in `D.classes ℓ` (`ℓ ≠ k₀`) whose image under `f` leaves `D.classes ℓ`. -/
noncomputable def MinimalExitArb.exitVertex {P : Matrix S S ℝ}
    {D : ClosedClassDecomposition P} {hnoT : D.transientSet = ∅} {k₀ : Fin D.m} {v : S}
    (hv : v ∈ D.classes k₀) (f : MinimalExitArb D hnoT v) {ℓ : Fin D.m} (hℓ : ℓ ≠ k₀) :
    D.classes ℓ := (f.existsUnique_exit_of_ne hv hℓ).choose

/-- The unique exit vertex of `f` in `D.classes ℓ` (`ℓ ≠ k₀`) leaves `D.classes ℓ`. -/
theorem MinimalExitArb.exitVertex_notMem {P : Matrix S S ℝ}
    {D : ClosedClassDecomposition P} {hnoT : D.transientSet = ∅} {k₀ : Fin D.m} {v : S}
    (hv : v ∈ D.classes k₀) (f : MinimalExitArb D hnoT v) {ℓ : Fin D.m} (hℓ : ℓ ≠ k₀) :
    f.1 (f.exitVertex hv hℓ).1 ∉ D.classes ℓ := (f.existsUnique_exit_of_ne hv hℓ).choose_spec.1

/-- Every vertex in `D.classes ℓ` (`ℓ ≠ k₀`) distinct from `f.exitVertex hv hℓ` stays in
`D.classes ℓ`. -/
theorem MinimalExitArb.mem_of_ne_exitVertex {P : Matrix S S ℝ}
    {D : ClosedClassDecomposition P} {hnoT : D.transientSet = ∅} {k₀ : Fin D.m} {v : S}
    (hv : v ∈ D.classes k₀) (f : MinimalExitArb D hnoT v) {ℓ : Fin D.m} (hℓ : ℓ ≠ k₀)
    {y : D.classes ℓ} (hy : y ≠ f.exitVertex hv hℓ) : f.1 y.1 ∈ D.classes ℓ :=
  by_contra fun hnot ↦ hy ((f.existsUnique_exit_of_ne hv hℓ).choose_spec.2 y hnot)

/-- Uniqueness characterization of `f.exitVertex hv hℓ`. -/
theorem MinimalExitArb.eq_exitVertex_of_notMem {P : Matrix S S ℝ}
    {D : ClosedClassDecomposition P} {hnoT : D.transientSet = ∅} {k₀ : Fin D.m} {v : S}
    (hv : v ∈ D.classes k₀) (f : MinimalExitArb D hnoT v) {ℓ : Fin D.m} (hℓ : ℓ ≠ k₀)
    {y : D.classes ℓ} (hy : f.1 y.1 ∉ D.classes ℓ) : y = f.exitVertex hv hℓ :=
  (f.existsUnique_exit_of_ne hv hℓ).choose_spec.2 y hy

/-- Updating `f` on `D.classes ℓ` (`ℓ ≠ k₀`) by redirecting its unique exit vertex to itself. -/
noncomputable def MinimalExitArb.restrictNonRoot {P : Matrix S S ℝ}
    {D : ClosedClassDecomposition P} {hnoT : D.transientSet = ∅} {k₀ : Fin D.m} {v : S}
    (hv : v ∈ D.classes k₀) (f : MinimalExitArb D hnoT v) {ℓ : Fin D.m} (hℓ : ℓ ≠ k₀) :
    D.classes ℓ → D.classes ℓ := by
  classical
  let x₀ := f.exitVertex hv hℓ
  exact fun y ↦ if hy : y = x₀ then x₀ else ⟨f.1 y.1, f.mem_of_ne_exitVertex hv hℓ hy⟩

private lemma restrictNonRoot_apply_ne {P : Matrix S S ℝ}
    {D : ClosedClassDecomposition P} {hnoT : D.transientSet = ∅} {k₀ : Fin D.m} {v : S}
    (hv : v ∈ D.classes k₀) (f : MinimalExitArb D hnoT v) {ℓ : Fin D.m} (hℓ : ℓ ≠ k₀)
    {y : D.classes ℓ} (hy : y ≠ f.exitVertex hv hℓ) :
    (f.restrictNonRoot hv hℓ y).1 = f.1 y.1 := by
  classical
  unfold MinimalExitArb.restrictNonRoot; simp [hy]

private lemma restrictNonRoot_apply_root {P : Matrix S S ℝ}
    {D : ClosedClassDecomposition P} {hnoT : D.transientSet = ∅} {k₀ : Fin D.m} {v : S}
    (hv : v ∈ D.classes k₀) (f : MinimalExitArb D hnoT v) {ℓ : Fin D.m} (hℓ : ℓ ≠ k₀) :
    f.restrictNonRoot hv hℓ (f.exitVertex hv hℓ) = f.exitVertex hv hℓ := by
  classical
  unfold MinimalExitArb.restrictNonRoot; exact dite_eq_left_of_eq_true (eq_true rfl)

/-- Updating `f` on `D.classes ℓ` (`ℓ ≠ k₀`) at its unique exit vertex yields an in-arborescence
on `D.classes ℓ`. -/
theorem MinimalExitArb.isInArborescence_restrictNonRoot {P : Matrix S S ℝ}
    {D : ClosedClassDecomposition P} {hnoT : D.transientSet = ∅} {k₀ : Fin D.m} {v : S}
    (hv : v ∈ D.classes k₀) (f : MinimalExitArb D hnoT v) {ℓ : Fin D.m} (hℓ : ℓ ≠ k₀) :
    Matrix.IsInArborescence (f.exitVertex hv hℓ) (f.restrictNonRoot hv hℓ) := by
  classical
  let x₀ := f.exitVertex hv hℓ; let h := f.restrictNonRoot hv hℓ
  refine (Matrix.isInArborescence_iff x₀ h).mpr ⟨restrictNonRoot_apply_root hv f hℓ, fun y ↦ ?_⟩
  obtain ⟨n, hn⟩ := ((Matrix.isInArborescence_iff v f.1).mp f.isInArborescence).2 y.1
  have hex_out : ∃ t : ℕ, f.1^[t] y.1 ∉ D.classes ℓ :=
    ⟨n, fun hmem ↦ hℓ (D.mem_unique (hn ▸ hmem) hv)⟩
  let t := Nat.find hex_out
  have ht_pos : 0 < t := Nat.pos_of_ne_zero fun ht0 ↦ by
    have h := Nat.find_spec hex_out; change f.1^[t] y.1 ∉ D.classes ℓ at h
    rw [ht0] at h; exact h y.2
  set m := t - 1
  have hm_mem : f.1^[m] y.1 ∈ D.classes ℓ :=
    by_contra fun hnot ↦ Nat.find_min hex_out (by omega) hnot
  have hm_eq : (⟨f.1^[m] y.1, hm_mem⟩ : D.classes ℓ) = x₀ :=
    f.eq_exitVertex_of_notMem hv hℓ (by
      rw [← Function.iterate_succ_apply' f.1 m y.1, Nat.succ_eq_add_one, show m + 1 = t by omega]
      exact Nat.find_spec hex_out)
  have hiter : ∀ s ≤ m, (h^[s] y).1 = f.1^[s] y.1 := fun s hs ↦ by
    induction s with
    | zero => rfl
    | succ s ih =>
      have hlt : s < m := Nat.lt_of_succ_le hs
      have hs_mem : f.1^[s + 1] y.1 ∈ D.classes ℓ :=
        by_contra fun hnot ↦ Nat.find_min hex_out (by omega) hnot
      have hne : h^[s] y ≠ x₀ := fun heq ↦ by
        have h1 : (h^[s] y).1 = x₀.1 := congrArg Subtype.val heq
        rw [ih hlt.le] at h1
        have hexit := f.exitVertex_notMem hv hℓ
        rw [← h1, ← Function.iterate_succ_apply' f.1 s y.1, Nat.succ_eq_add_one] at hexit
        exact hexit hs_mem
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        restrictNonRoot_apply_ne hv f hℓ hne, ih hlt.le]
  exact ⟨m, Subtype.ext ((hiter m le_rfl).trans (congrArg Subtype.val hm_eq))⟩

/-- Restricting a minimal-exit in-arborescence `f` rooted at `v ∈ D.classes k₀` to
`D.classes k₀`. -/
def MinimalExitArb.restrictRoot {P : Matrix S S ℝ}
    {D : ClosedClassDecomposition P} {hnoT : D.transientSet = ∅} {k₀ : Fin D.m} {v : S}
    (hv : v ∈ D.classes k₀) (f : MinimalExitArb D hnoT v) : D.classes k₀ → D.classes k₀ :=
  fun y ↦ ⟨f.1 y.1, f.mem_rootClass_of_mem hv y.2⟩

/-- Restricting `f` to `D.classes k₀` yields an in-arborescence rooted at `⟨v, hv⟩`. -/
theorem MinimalExitArb.isInArborescence_restrictRoot {P : Matrix S S ℝ}
    {D : ClosedClassDecomposition P} {hnoT : D.transientSet = ∅} {k₀ : Fin D.m} {v : S}
    (hv : v ∈ D.classes k₀) (f : MinimalExitArb D hnoT v) :
    Matrix.IsInArborescence ⟨v, hv⟩ (f.restrictRoot hv) := by
  have hf := (Matrix.isInArborescence_iff v f.1).mp f.isInArborescence
  refine (Matrix.isInArborescence_iff ⟨v, hv⟩ (f.restrictRoot hv)).mpr
    ⟨Subtype.ext (by change f.1 v = v; exact hf.1), fun y ↦ ?_⟩
  obtain ⟨n, hn⟩ := hf.2 y.1
  exact ⟨n, Subtype.ext ((Nat.rec rfl (fun k (ih : ((f.restrictRoot hv)^[k] y).1 = f.1^[k] y.1) ↦ by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact congrArg f.1 ih) n :
    ((f.restrictRoot hv)^[n] y).1 = f.1^[n] y.1).trans hn)⟩

/-- Induced class-level skeleton map `p : Fin D.m → Fin D.m` for a minimal-exit
in-arborescence `f`. -/
noncomputable def MinimalExitArb.classMap {P : Matrix S S ℝ}
    {D : ClosedClassDecomposition P} {hnoT : D.transientSet = ∅} {k₀ : Fin D.m} {v : S}
    (hv : v ∈ D.classes k₀) (f : MinimalExitArb D hnoT v) : Fin D.m → Fin D.m :=
  fun ℓ ↦ if hℓ : ℓ = k₀ then k₀ else classIdx D hnoT (f.1 (f.exitVertex hv hℓ).1)

/-- The induced class-level map `f.classMap hv` is an in-arborescence rooted at `k₀`. -/
theorem MinimalExitArb.isInArborescence_classMap {P : Matrix S S ℝ}
    {D : ClosedClassDecomposition P} {hnoT : D.transientSet = ∅} {k₀ : Fin D.m} {v : S}
    (hv : v ∈ D.classes k₀) (f : MinimalExitArb D hnoT v) :
    Matrix.IsInArborescence k₀ (f.classMap hv) := by
  classical
  let p := f.classMap hv
  refine (Matrix.isInArborescence_iff k₀ p).mpr
    ⟨by dsimp [p, MinimalExitArb.classMap]; exact dite_eq_left_of_eq_true (eq_true rfl), fun ℓ ↦ ?_⟩
  have hreach_aux : ∀ N : ℕ, ∀ z : S, f.1^[N] z = v →
      ∃ step : ℕ, p^[step] (classIdx D hnoT z) = k₀ := fun N ↦ by
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro z hNz; set j := classIdx D hnoT z
      by_cases hj : j = k₀
      · exact ⟨0, hj⟩
      · have hz : z ∈ D.classes j := mem_classes_classIdx D hnoT z
        let x₀ := f.exitVertex hv hj; let h_j := f.restrictNonRoot hv hj
        have hex : ∃ k : ℕ, h_j^[k] ⟨z, hz⟩ = x₀ :=
          ((Matrix.isInArborescence_iff x₀ h_j).mp (f.isInArborescence_restrictNonRoot hv hj)).2
            ⟨z, hz⟩
        let m₀ := Nat.find hex
        have hiter := iterate_subtype_eq_of_not_hit
          (fun y hy ↦ restrictNonRoot_apply_ne hv f hj hy) (fun s hs ↦ Nat.find_min hex hs)
        have hm₀_lt : m₀ < N := by_contra fun hle ↦
          hj (D.mem_unique (by rw [← hNz, ← hiter N (by omega)]; exact (h_j^[N] ⟨z, hz⟩).2) hv)
        obtain ⟨step, hstep⟩ := ih (N - (m₀ + 1)) (by omega) (f.1 x₀.1) (by
          rw [← (hiter m₀ le_rfl).symm.trans (congrArg Subtype.val (Nat.find_spec hex)),
            ← Function.iterate_succ_apply' f.1 m₀ z, Nat.succ_eq_add_one,
            ← Function.iterate_add_apply, show N - (m₀ + 1) + (m₀ + 1) = N by omega, hNz])
        exact ⟨step + 1, by
          rw [Function.iterate_succ_apply,
            (by dsimp [p, MinimalExitArb.classMap]; exact dite_eq_right_of_eq_false (eq_false hj) :
              p j = classIdx D hnoT (f.1 x₀.1)), hstep]⟩
  obtain ⟨z, hz⟩ := (D.isClosedClass ℓ).nonempty
  obtain ⟨N, hNz⟩ := ((Matrix.isInArborescence_iff v f.1).mp f.isInArborescence).2 z
  simpa [classIdx_eq_of_mem D hnoT hz] using hreach_aux N z hNz

/-- Target state in `D.classes (f.classMap hv ℓ)` of the unique exit vertex from
`D.classes ℓ`. -/
noncomputable def MinimalExitArb.exitTarget {P : Matrix S S ℝ}
    {D : ClosedClassDecomposition P} {hnoT : D.transientSet = ∅} {k₀ : Fin D.m} {v : S}
    (hv : v ∈ D.classes k₀) (f : MinimalExitArb D hnoT v) {ℓ : Fin D.m} (hℓ : ℓ ≠ k₀) :
    D.classes (f.classMap hv ℓ) :=
  ⟨f.1 (f.exitVertex hv hℓ).1, by
    rw [(by dsimp [MinimalExitArb.classMap]; exact dite_eq_right_of_eq_false (eq_false hℓ) :
      f.classMap hv ℓ = classIdx D hnoT (f.1 (f.exitVertex hv hℓ).1))]
    exact mem_classes_classIdx D hnoT (f.1 (f.exitVertex hv hℓ).1)⟩

/-- Component data on non-root closed classes used to assemble a minimal-exit in-arborescence. -/
abbrev NonRootArbData {P : Matrix S S ℝ} (D : ClosedClassDecomposition P)
    (k₀ : Fin D.m) (p : Fin D.m → Fin D.m) : Type _ :=
  ∀ ℓ : {ℓ : Fin D.m // ℓ ≠ k₀},
    Σ _x : D.classes ℓ.1, (D.classes ℓ.1 → D.classes ℓ.1) × D.classes (p ℓ.1)

/-- Pointwise assembly of a global map from root-class and non-root-class arborescence data given a
class membership witness. -/
noncomputable def assembleArbFunAux {P : Matrix S S ℝ}
    (D : ClosedClassDecomposition P) (k₀ : Fin D.m) (p : Fin D.m → Fin D.m)
    (h₀ : D.classes k₀ → D.classes k₀) (rest : NonRootArbData D k₀ p)
    (z : S) (ℓ : Fin D.m) (hz : z ∈ D.classes ℓ) : S := by
  classical
  exact if hℓ : ℓ = k₀ then (h₀ ⟨z, hℓ ▸ hz⟩).1
  else if (⟨z, hz⟩ : D.classes ℓ) = (rest ⟨ℓ, hℓ⟩).1 then (rest ⟨ℓ, hℓ⟩).2.2.1
  else ((rest ⟨ℓ, hℓ⟩).2.1 ⟨z, hz⟩).1

private lemma assembleArbFunAux_congr {P : Matrix S S ℝ} (D : ClosedClassDecomposition P)
    (k₀ : Fin D.m) (p : Fin D.m → Fin D.m) (h₀ : D.classes k₀ → D.classes k₀)
    (rest : NonRootArbData D k₀ p) (z : S) {a b : Fin D.m} (hab : a = b)
    (ha : z ∈ D.classes a) (hb : z ∈ D.classes b) :
    assembleArbFunAux D k₀ p h₀ rest z a ha = assembleArbFunAux D k₀ p h₀ rest z b hb := by
  subst hab; rfl

/-- Assembled global map on `S` induced by root-class and non-root-class arborescence data. -/
noncomputable def assembleArbFun {P : Matrix S S ℝ} (D : ClosedClassDecomposition P)
    (hnoT : D.transientSet = ∅) (k₀ : Fin D.m) (p : Fin D.m → Fin D.m)
    (h₀ : D.classes k₀ → D.classes k₀) (rest : NonRootArbData D k₀ p) (z : S) : S :=
  assembleArbFunAux D k₀ p h₀ rest z (classIdx D hnoT z) (mem_classes_classIdx D hnoT z)

private lemma assembleArbFun_of_mem_root {P : Matrix S S ℝ} (D : ClosedClassDecomposition P)
    (hnoT : D.transientSet = ∅) (k₀ : Fin D.m) (p : Fin D.m → Fin D.m)
    (h₀ : D.classes k₀ → D.classes k₀) (rest : NonRootArbData D k₀ p)
    {z : S} (hz : z ∈ D.classes k₀) :
    assembleArbFun D hnoT k₀ p h₀ rest z = (h₀ ⟨z, hz⟩).1 := by
  classical
  unfold assembleArbFun
  rw [assembleArbFunAux_congr D k₀ p h₀ rest z (classIdx_eq_of_mem D hnoT hz) _ hz]
  unfold assembleArbFunAux; exact dite_eq_left_of_eq_true (eq_true rfl)

private lemma assembleArbFun_of_mem_ne {P : Matrix S S ℝ} (D : ClosedClassDecomposition P)
    (hnoT : D.transientSet = ∅) (k₀ : Fin D.m) (p : Fin D.m → Fin D.m)
    (h₀ : D.classes k₀ → D.classes k₀) (rest : NonRootArbData D k₀ p)
    {ℓ : Fin D.m} (hℓ : ℓ ≠ k₀) {z : S} (hz : z ∈ D.classes ℓ) :
    assembleArbFun D hnoT k₀ p h₀ rest z =
      if (⟨z, hz⟩ : D.classes ℓ) = (rest ⟨ℓ, hℓ⟩).1 then (rest ⟨ℓ, hℓ⟩).2.2.1
      else ((rest ⟨ℓ, hℓ⟩).2.1 ⟨z, hz⟩).1 := by
  classical
  unfold assembleArbFun
  rw [assembleArbFunAux_congr D k₀ p h₀ rest z (classIdx_eq_of_mem D hnoT hz) _ hz]
  unfold assembleArbFunAux; rw [dite_eq_right_of_eq_false (eq_false hℓ)]

private lemma exitVertices_assembleArbFun {P : Matrix S S ℝ} (D : ClosedClassDecomposition P)
    (hnoT : D.transientSet = ∅) {k₀ : Fin D.m} {v : S} (hv : v ∈ D.classes k₀)
    (p : {p : Fin D.m → Fin D.m // Matrix.IsInArborescence k₀ p})
    (h₀ : D.classes k₀ → D.classes k₀) (rest : NonRootArbData D k₀ p.1) :
    exitVertices D hnoT v (assembleArbFun D hnoT k₀ p.1 h₀ rest) =
      (Finset.univ : Finset {ℓ : Fin D.m // ℓ ≠ k₀}).image (fun ℓ ↦ (rest ℓ).1.1) := by
  classical
  let f := assembleArbFun D hnoT k₀ p.1 h₀ rest
  ext z; rw [mem_exitVertices, Finset.mem_image]
  constructor
  · rintro ⟨_, hfz⟩; change f z ∉ D.classes (classIdx D hnoT z) at hfz
    set ℓ := classIdx D hnoT z; have hz : z ∈ D.classes ℓ := mem_classes_classIdx D hnoT z
    by_cases hℓ : ℓ = k₀
    · exfalso; have hz0 : z ∈ D.classes k₀ := hℓ ▸ hz
      have hfz0 : f z = (h₀ ⟨z, hz0⟩).1 := assembleArbFun_of_mem_root D hnoT k₀ p.1 h₀ rest hz0
      rw [hfz0] at hfz; exact hfz (hℓ ▸ (h₀ ⟨z, hz0⟩).2)
    · refine ⟨⟨ℓ, hℓ⟩, Finset.mem_univ _, ?_⟩
      by_contra hne
      have hfz_eq : f z = ((rest ⟨ℓ, hℓ⟩).2.1 ⟨z, hz⟩).1 := by
        dsimp only [f]; rw [assembleArbFun_of_mem_ne D hnoT k₀ p.1 h₀ rest hℓ hz,
          ite_eq_right_iff.mpr fun h ↦ absurd h (fun h' ↦ hne (congrArg Subtype.val h').symm)]
      rw [hfz_eq] at hfz; exact hfz ((rest ⟨ℓ, hℓ⟩).2.1 ⟨z, hz⟩).2
  · rintro ⟨⟨ℓ, hℓ⟩, _, rfl⟩
    have hx_mem : (rest ⟨ℓ, hℓ⟩).1.1 ∈ D.classes ℓ := (rest ⟨ℓ, hℓ⟩).1.2
    refine ⟨fun hxv ↦ hℓ (D.mem_unique hx_mem (hxv ▸ hv)), ?_⟩
    rw [classIdx_eq_of_mem D hnoT hx_mem,
      assembleArbFun_of_mem_ne D hnoT k₀ p.1 h₀ rest hℓ hx_mem,
      ite_eq_left_iff.mpr fun h ↦ absurd (Subtype.ext rfl) h]
    exact fun hmem ↦ (Matrix.IsInArborescence.ne_self_of_ne p.2 hℓ)
      (D.mem_unique (rest ⟨ℓ, hℓ⟩).2.2.2 hmem)

/-- Assembling a class-level skeleton arborescence and internal closed-class arborescences yields a
minimal-exit in-arborescence on `S`. -/
lemma assembleArbFun_spec {P : Matrix S S ℝ} (D : ClosedClassDecomposition P)
    (hnoT : D.transientSet = ∅) {k₀ : Fin D.m} {v : S} (hv : v ∈ D.classes k₀)
    (p : {p : Fin D.m → Fin D.m // Matrix.IsInArborescence k₀ p})
    (h₀ : {h₀ : D.classes k₀ → D.classes k₀ // Matrix.IsInArborescence ⟨v, hv⟩ h₀})
    (rest : ∀ ℓ : {ℓ : Fin D.m // ℓ ≠ k₀},
      Σ x : D.classes ℓ.1,
        {h : D.classes ℓ.1 → D.classes ℓ.1 // Matrix.IsInArborescence x h} × D.classes (p.1 ℓ.1)) :
    Matrix.IsInArborescence v
      (assembleArbFun D hnoT k₀ p.1 h₀.1
        (fun ℓ ↦ ⟨(rest ℓ).1, (rest ℓ).2.1.1, (rest ℓ).2.2⟩)) ∧
      (exitVertices D hnoT v
        (assembleArbFun D hnoT k₀ p.1 h₀.1
          (fun ℓ ↦ ⟨(rest ℓ).1, (rest ℓ).2.1.1, (rest ℓ).2.2⟩))).card = D.m - 1 := by
  classical
  let rest' : NonRootArbData D k₀ p.1 := fun ℓ ↦ ⟨(rest ℓ).1, (rest ℓ).2.1.1, (rest ℓ).2.2⟩
  let f := assembleArbFun D hnoT k₀ p.1 h₀.1 rest'
  have hreach_root : ∀ z : S, z ∈ D.classes k₀ → ∃ n : ℕ, f^[n] z = v := fun z hz ↦ by
    have hiter : ∀ n : ℕ, ((h₀.1)^[n] ⟨z, hz⟩).1 = f^[n] z := fun n ↦
      Nat.rec rfl (fun k ih ↦ by
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        have h_eq := assembleArbFun_of_mem_root D hnoT k₀ p.1 h₀.1 rest' ((h₀.1)^[k] ⟨z, hz⟩).2
        change (h₀.1 ((h₀.1)^[k] ⟨z, hz⟩)).1 = f (f^[k] z); rw [← ih, ← h_eq]) n
    obtain ⟨n, hn⟩ := ((Matrix.isInArborescence_iff ⟨v, hv⟩ h₀.1).mp h₀.2).2 ⟨z, hz⟩
    exact ⟨n, (hiter n).symm.trans (congrArg Subtype.val hn)⟩
  have hreach_steps : ∀ step : ℕ, ∀ z : S,
      p.1^[step] (classIdx D hnoT z) = k₀ → ∃ n : ℕ, f^[n] z = v := fun step ↦ by
    induction step with
    | zero =>
      intro z hz; rw [Function.iterate_zero_apply] at hz
      exact hreach_root z (hz ▸ mem_classes_classIdx D hnoT z)
    | succ step ih =>
      intro z hstep; set ℓ := classIdx D hnoT z
      by_cases hℓ : ℓ = k₀
      · exact hreach_root z (hℓ ▸ mem_classes_classIdx D hnoT z)
      · have hz : z ∈ D.classes ℓ := mem_classes_classIdx D hnoT z
        let ℓ' : {j : Fin D.m // j ≠ k₀} := ⟨ℓ, hℓ⟩
        let x₀ := (rest ℓ').1; let h_ℓ := (rest ℓ').2.1.1
        have hh_step : ∀ y : D.classes ℓ, y ≠ x₀ → (h_ℓ y).1 = f y.1 := fun y hy ↦ by
          dsimp only [f]; rw [assembleArbFun_of_mem_ne D hnoT k₀ p.1 h₀.1 rest' hℓ y.2]
          exact (ite_eq_right_iff.mpr fun h ↦ absurd h hy).symm
        have hex : ∃ m : ℕ, h_ℓ^[m] ⟨z, hz⟩ = x₀ :=
          ((Matrix.isInArborescence_iff x₀ h_ℓ).mp (rest ℓ').2.1.2).2 ⟨z, hz⟩
        let m₀ := Nat.find hex
        have hiter := iterate_subtype_eq_of_not_hit hh_step (fun s hs ↦ Nat.find_min hex hs)
        have hfx₀ : f x₀.1 = (rest ℓ').2.2.1 := by
          dsimp only [f]; rw [assembleArbFun_of_mem_ne D hnoT k₀ p.1 h₀.1 rest' hℓ x₀.2]
          exact ite_eq_left_iff.mpr fun h ↦ absurd (Subtype.ext rfl) h
        obtain ⟨n', hn'⟩ := ih (rest ℓ').2.2.1 (by
          rw [classIdx_eq_of_mem D hnoT (rest ℓ').2.2.2, ← Function.iterate_succ_apply]
          exact hstep)
        exact ⟨n' + (m₀ + 1), by
          rw [Function.iterate_add_apply, Function.iterate_succ_apply' f m₀ z,
            (hiter m₀ le_rfl).symm.trans (congrArg Subtype.val (Nat.find_spec hex)), hfx₀, hn']⟩
  refine ⟨(Matrix.isInArborescence_iff v f).mpr ⟨?_, fun z ↦ ?_⟩, ?_⟩
  · dsimp only [f]; rw [assembleArbFun_of_mem_root D hnoT k₀ p.1 h₀.1 rest' hv]
    exact congrArg Subtype.val ((Matrix.isInArborescence_iff ⟨v, hv⟩ h₀.1).mp h₀.2).1
  · obtain ⟨step, hstep⟩ := ((Matrix.isInArborescence_iff k₀ p.1).mp p.2).2 (classIdx D hnoT z)
    exact hreach_steps step z hstep
  · rw [exitVertices_assembleArbFun D hnoT hv p h₀.1 rest',
      Finset.card_image_of_injective Finset.univ (fun ℓ₁ ℓ₂ h12 ↦
        Subtype.ext (D.mem_unique (rest' ℓ₁).1.2 (by rw [h12]; exact (rest' ℓ₂).1.2))),
      Finset.card_univ, card_fin_ne k₀]

/-- Explicit combinatorial equivalence between minimal-exit in-arborescences rooted at
`v ∈ D.classes k₀` and tuples consisting of a class-level skeleton in-arborescence rooted at `k₀`,
an internal in-arborescence on `D.classes k₀` rooted at `v`, and for each `ℓ ≠ k₀` an exit vertex
`x_ℓ ∈ D.classes ℓ`, an internal in-arborescence on `D.classes ℓ` rooted at `x_ℓ`, and a target
state in `D.classes (p ℓ)`. -/
noncomputable def minimalExitArbEquiv {P : Matrix S S ℝ}
    (D : ClosedClassDecomposition P) (hnoT : D.transientSet = ∅)
    {k₀ : Fin D.m} {v : S} (hv : v ∈ D.classes k₀) :
    MinimalExitArb D hnoT v ≃
      (p : {p : Fin D.m → Fin D.m // Matrix.IsInArborescence k₀ p}) ×
        {h₀ : D.classes k₀ → D.classes k₀ // Matrix.IsInArborescence ⟨v, hv⟩ h₀} ×
        (∀ ℓ : {ℓ : Fin D.m // ℓ ≠ k₀},
          Σ x : D.classes ℓ.1,
            {h : D.classes ℓ.1 → D.classes ℓ.1 // Matrix.IsInArborescence x h} ×
            D.classes (p.1 ℓ.1)) where
  toFun f :=
    ⟨⟨f.classMap hv, f.isInArborescence_classMap hv⟩,
      ⟨f.restrictRoot hv, f.isInArborescence_restrictRoot hv⟩,
      fun ℓ ↦ ⟨f.exitVertex hv ℓ.2,
        ⟨f.restrictNonRoot hv ℓ.2, f.isInArborescence_restrictNonRoot hv ℓ.2⟩,
        MinimalExitArb.exitTarget hv f ℓ.2⟩⟩
  invFun
    | ⟨p, h₀, rest⟩ =>
      ⟨assembleArbFun D hnoT k₀ p.1 h₀.1
        (fun ℓ ↦ ⟨(rest ℓ).1, (rest ℓ).2.1.1, (rest ℓ).2.2⟩),
        assembleArbFun_spec D hnoT hv p h₀ rest⟩
  left_inv f := by
    classical
    apply Subtype.ext; ext z; dsimp only
    set ℓ := classIdx D hnoT z; have hz : z ∈ D.classes ℓ := mem_classes_classIdx D hnoT z
    by_cases hℓ : ℓ = k₀
    · rw [assembleArbFun_of_mem_root D hnoT k₀ _ _ _ (hℓ ▸ hz)]; rfl
    · rw [assembleArbFun_of_mem_ne D hnoT k₀ _ _ _ hℓ hz]; dsimp only
      split_ifs with hxz
      · exact (congrArg (fun u : D.classes ℓ ↦ f.1 u.1) hxz).symm
      · exact restrictNonRoot_apply_ne hv f hℓ hxz
  right_inv := by
    classical
    rintro ⟨⟨p, hp⟩, ⟨h₀, hh₀⟩, rest⟩
    let rest' : NonRootArbData D k₀ p := fun ℓ ↦ ⟨(rest ℓ).1, (rest ℓ).2.1.1, (rest ℓ).2.2⟩
    let fFun := assembleArbFun D hnoT k₀ p h₀ rest'
    let f : MinimalExitArb D hnoT v :=
      ⟨fFun, assembleArbFun_spec D hnoT hv ⟨p, hp⟩ ⟨h₀, hh₀⟩ rest⟩
    have hf_exit : ∀ ℓ : {ℓ : Fin D.m // ℓ ≠ k₀}, fFun (rest ℓ).1.1 = (rest ℓ).2.2.1 := fun ℓ ↦ by
      dsimp only [fFun]; rw [assembleArbFun_of_mem_ne D hnoT k₀ p h₀ rest' ℓ.2 (rest ℓ).1.2]
      exact ite_eq_left_iff.mpr fun h ↦ absurd (Subtype.ext rfl) h
    have hexit_eq : ∀ ℓ : {ℓ : Fin D.m // ℓ ≠ k₀}, f.exitVertex hv ℓ.2 = (rest ℓ).1 := fun ℓ ↦ by
      symm; refine f.eq_exitVertex_of_notMem hv ℓ.2 (fun hmem ↦ ?_)
      change fFun (rest ℓ).1.1 ∈ D.classes ℓ.1 at hmem; rw [hf_exit ℓ] at hmem
      exact Matrix.IsInArborescence.ne_self_of_ne hp ℓ.2 (D.mem_unique (rest ℓ).2.2.2 hmem)
    have hp_eq : f.classMap hv = p := funext fun ℓ ↦ by
      by_cases hℓ : ℓ = k₀
      · rw [hℓ, (by dsimp [MinimalExitArb.classMap]; exact dite_eq_left_of_eq_true (eq_true rfl) :
          f.classMap hv k₀ = k₀), ((Matrix.isInArborescence_iff k₀ p).mp hp).1]
      · rw [(by dsimp [MinimalExitArb.classMap]; exact dite_eq_right_of_eq_false (eq_false hℓ) :
          f.classMap hv ℓ = classIdx D hnoT (f.1 (f.exitVertex hv hℓ).1)), hexit_eq ⟨ℓ, hℓ⟩]
        change classIdx D hnoT (fFun (rest ⟨ℓ, hℓ⟩).1.1) = p ℓ
        rw [hf_exit ⟨ℓ, hℓ⟩]; exact classIdx_eq_of_mem D hnoT (rest ⟨ℓ, hℓ⟩).2.2.2
    refine minimalExitArbTarget_ext k₀ (fun i ↦ D.classes i) hp_eq
      (funext fun y ↦ Subtype.ext (assembleArbFun_of_mem_root D hnoT k₀ p h₀ rest' y.2))
      hexit_eq ?_ ?_
    · intro ℓ; refine heq_of_eq ?_; ext z
      by_cases hzx : z = f.exitVertex hv ℓ.2
      · rw [hzx, (by rw [hexit_eq ℓ]; exact ((Matrix.isInArborescence_iff (rest ℓ).1
          (rest ℓ).2.1.1).mp (rest ℓ).2.1.2).1 :
          (rest ℓ).2.1.1 (f.exitVertex hv ℓ.2) = f.exitVertex hv ℓ.2)]
        exact congrArg Subtype.val (restrictNonRoot_apply_root hv f ℓ.2)
      · rw [restrictNonRoot_apply_ne hv f ℓ.2 hzx]
        change fFun z.1 = ((rest ℓ).2.1.1 z).1; dsimp only [fFun]
        rw [assembleArbFun_of_mem_ne D hnoT k₀ p h₀ rest' ℓ.2 z.2]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h (hexit_eq ℓ ▸ hzx)
    · intro ℓ
      refine subtype_heq_of_val_eq (fun a ↦ ?_) ?_
      · change a ∈ D.classes (f.classMap hv ℓ.1) ↔ a ∈ D.classes (p ℓ.1)
        rw [congrFun hp_eq ℓ.1]
      · change f.1 (f.exitVertex hv ℓ.2).1 = (rest ℓ).2.2.1; rw [hexit_eq ℓ]; exact hf_exit ℓ

end MinimalExitArborescence

section PolynomialExpansionAndLimit

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Stationary-weighted aggregated transition matrix across closed communicating classes when
there are no transient states. -/
noncomputable def aggMatrixNoT (P : Matrix S S ℝ)
    (D : ClosedClassDecomposition P) (Q : Matrix S S ℝ) : Matrix (Fin D.m) (Fin D.m) ℝ := by
  classical
  exact Matrix.of fun i j ↦
    ∑ x ∈ Finset.univ.filter (· ∈ D.classes i),
      classStationary P (D.classes i) x * ∑ y ∈ Finset.univ.filter (· ∈ D.classes j), Q x y

/-- Definitional equality for `aggMatrixNoT`. -/
theorem aggMatrixNoT_def (P : Matrix S S ℝ) (D : ClosedClassDecomposition P) (Q : Matrix S S ℝ) :
    aggMatrixNoT P D Q =
      let _ := Classical.decPred (fun _ : S ↦ True)
      Matrix.of fun i j ↦
        (let _ := Classical.decPred (· ∈ D.classes i)
         ∑ x ∈ Finset.univ.filter (· ∈ D.classes i),
           classStationary P (D.classes i) x *
             (let _ := Classical.decPred (· ∈ D.classes j)
              ∑ y ∈ Finset.univ.filter (· ∈ D.classes j), Q x y)) := by
  classical
  unfold aggMatrixNoT; congr 1

/-- Entrywise evaluation of `aggMatrixNoT`. -/
@[simp, grind =]
theorem aggMatrixNoT_apply (P : Matrix S S ℝ)
    (D : ClosedClassDecomposition P) (Q : Matrix S S ℝ) (i j : Fin D.m) :
    aggMatrixNoT P D Q i j =
      (let _ := Classical.decPred (· ∈ D.classes i)
       ∑ x ∈ Finset.univ.filter (· ∈ D.classes i),
         classStationary P (D.classes i) x *
           (let _ := Classical.decPred (· ∈ D.classes j)
            ∑ y ∈ Finset.univ.filter (· ∈ D.classes j), Q x y)) := by
  classical
  unfold aggMatrixNoT; rfl

private lemma aggMatrixNoT_apply_subtype (P : Matrix S S ℝ)
    (D : ClosedClassDecomposition P) (Q : Matrix S S ℝ) (i j : Fin D.m)
    [Fintype (D.classes i)] [Fintype (D.classes j)] :
    aggMatrixNoT P D Q i j =
      ∑ x : D.classes i, classStationary P (D.classes i) x.1 * ∑ y : D.classes j, Q x.1 y.1 := by
  classical
  rw [aggMatrixNoT_apply, ← sum_subtype_eq_sum_filter' (fun x ↦ x ∈ D.classes i)]
  exact Finset.sum_congr rfl fun x _ ↦
    by rw [← sum_subtype_eq_sum_filter' (fun y ↦ y ∈ D.classes j)]

private noncomputable def classTreeTotal (P : Matrix S S ℝ)
    (D : ClosedClassDecomposition P) (k : Fin D.m) : ℝ := by
  classical
  exact ∑ u : D.classes k, (classRestriction P (D.classes k)).treeWeightSum u

private lemma classTreeTotal_eq {P : Matrix S S ℝ} (D : ClosedClassDecomposition P) (k : Fin D.m)
    [Fintype (D.classes k)] [DecidableEq (D.classes k)] :
    classTreeTotal P D k =
      ∑ u : D.classes k, (classRestriction P (D.classes k)).treeWeightSum u := by
  classical
  unfold classTreeTotal; convert rfl

private lemma classTreeTotal_pos {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (D : ClosedClassDecomposition P) (k : Fin D.m) :
    0 < classTreeTotal P D k := by
  classical
  rw [classTreeTotal_eq]; obtain ⟨u₀, hu₀⟩ := (D.isClosedClass k).nonempty
  exact Finset.sum_pos'
    (fun u _ ↦ Matrix.treeWeightSum_nonneg
      ((D.isClosedClass k).isStochasticMatrix_classRestriction hP).nonneg u)
    ⟨⟨u₀, hu₀⟩, Finset.mem_univ _, Matrix.treeWeightSum_pos_of_isIrreducible
      ((D.isClosedClass k).isIrreducible_classRestriction hP) ⟨u₀, hu₀⟩⟩

/-- Leading-order polynomial coefficient of `((1 - ε) • P + ε • Q).treeWeightSum v.1` for
`v : D.classes k₀`. -/
noncomputable def leadingArbCoeff (P : Matrix S S ℝ)
    (D : ClosedClassDecomposition P) (Q : Matrix S S ℝ)
    (k₀ : Fin D.m) (v : D.classes k₀) : ℝ := by
  classical
  exact (classRestriction P (D.classes k₀)).treeWeightSum v *
    (∏ ℓ ∈ Finset.univ.erase k₀,
      ∑ u : D.classes ℓ, (classRestriction P (D.classes ℓ)).treeWeightSum u) *
    (aggMatrixNoT P D Q).treeWeightSum k₀

/-- Definitional equality for `leadingArbCoeff`. -/
theorem leadingArbCoeff_def (P : Matrix S S ℝ)
    (D : ClosedClassDecomposition P) (Q : Matrix S S ℝ) (k₀ : Fin D.m) (v : D.classes k₀) :
    leadingArbCoeff P D Q k₀ v =
      let _ := Classical.decPred (· ∈ D.classes k₀)
      (classRestriction P (D.classes k₀)).treeWeightSum v *
        (∏ ℓ ∈ Finset.univ.erase k₀,
          let _ := Classical.decPred (· ∈ D.classes ℓ)
          ∑ u : D.classes ℓ, (classRestriction P (D.classes ℓ)).treeWeightSum u) *
        (aggMatrixNoT P D Q).treeWeightSum k₀ := by
  classical
  unfold leadingArbCoeff; congr 1

private lemma leadingArbCoeff_eq_classTreeTotal
    (P : Matrix S S ℝ) (D : ClosedClassDecomposition P) (Q : Matrix S S ℝ)
    (k₀ : Fin D.m) [Fintype (D.classes k₀)] [DecidableEq (D.classes k₀)] (v : D.classes k₀) :
    leadingArbCoeff P D Q k₀ v = (classRestriction P (D.classes k₀)).treeWeightSum v *
      (∏ ℓ ∈ Finset.univ.erase k₀, classTreeTotal P D ℓ) *
      (aggMatrixNoT P D Q).treeWeightSum k₀ := by
  classical
  rw [leadingArbCoeff_def, Finset.prod_congr rfl fun ℓ _ ↦ (classTreeTotal_eq D ℓ).symm]
  convert rfl

private lemma prod_nonExit_and_exit_assemble
    {P : Matrix S S ℝ} (D : ClosedClassDecomposition P) (hnoT : D.transientSet = ∅)
    (Q : Matrix S S ℝ) {k₀ : Fin D.m} (v : D.classes k₀)
    [∀ k : Fin D.m, Fintype (D.classes k)] [∀ k : Fin D.m, DecidableEq (D.classes k)]
    (p : {p : Fin D.m → Fin D.m // Matrix.IsInArborescence k₀ p})
    (h₀ : {h₀ : D.classes k₀ → D.classes k₀ // Matrix.IsInArborescence v h₀})
    (rest : ∀ ℓ : {ℓ : Fin D.m // ℓ ≠ k₀},
      Σ x : D.classes ℓ.1,
        {h : D.classes ℓ.1 → D.classes ℓ.1 // Matrix.IsInArborescence x h} × D.classes (p.1 ℓ.1)) :
    (∏ x ∈ Finset.univ.erase v.1 \
        exitVertices D hnoT v.1 ((minimalExitArbEquiv D hnoT v.2).symm ⟨p, h₀, rest⟩).1,
      P x (((minimalExitArbEquiv D hnoT v.2).symm ⟨p, h₀, rest⟩).1 x)) *
    (∏ x ∈ exitVertices D hnoT v.1 ((minimalExitArbEquiv D hnoT v.2).symm ⟨p, h₀, rest⟩).1,
      Q x (((minimalExitArbEquiv D hnoT v.2).symm ⟨p, h₀, rest⟩).1 x)) =
      Matrix.arborescenceWeight (classRestriction P (D.classes k₀)) v h₀.1 *
        ∏ ℓ : {ℓ : Fin D.m // ℓ ≠ k₀},
          Matrix.arborescenceWeight (classRestriction P (D.classes ℓ.1))
            (rest ℓ).1 (rest ℓ).2.1.1 * Q (rest ℓ).1.1 (rest ℓ).2.2.1 := by
  let rest' : NonRootArbData D k₀ p.1 := fun ℓ ↦ ⟨(rest ℓ).1, (rest ℓ).2.1.1, (rest ℓ).2.2⟩
  let fFun := assembleArbFun D hnoT k₀ p.1 h₀.1 rest'
  change (∏ x ∈ Finset.univ.erase v.1 \ exitVertices D hnoT v.1 fFun, P x (fFun x)) *
      (∏ x ∈ exitVertices D hnoT v.1 fFun, Q x (fFun x)) = _
  have hexit_eq : exitVertices D hnoT v.1 fFun =
      (Finset.univ : Finset {ℓ : Fin D.m // ℓ ≠ k₀}).image (fun ℓ ↦ (rest ℓ).1.1) :=
    exitVertices_assembleArbFun D hnoT v.2 p h₀.1 rest'
  have hinj : Function.Injective (fun ℓ : {ℓ : Fin D.m // ℓ ≠ k₀} ↦ (rest ℓ).1.1) := by
    intro ℓ₁ ℓ₂ h12; dsimp only at h12
    exact Subtype.ext (D.mem_unique (rest ℓ₁).1.2 (by rw [h12]; exact (rest ℓ₂).1.2))
  have hprod_exit : ∏ x ∈ exitVertices D hnoT v.1 fFun, Q x (fFun x) =
      ∏ ℓ : {ℓ : Fin D.m // ℓ ≠ k₀}, Q (rest ℓ).1.1 (rest ℓ).2.2.1 := by
    rw [hexit_eq, Finset.prod_image (fun ℓ₁ _ ℓ₂ _ h ↦ hinj h)]
    refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
    dsimp only [fFun]; rw [assembleArbFun_of_mem_ne D hnoT k₀ p.1 h₀.1 rest' ℓ.2 (rest ℓ).1.2]
    split_ifs with h <;> first | rfl | exact absurd (Subtype.ext rfl) h
  let s₀ : Finset S := (Finset.univ.erase v).map (Function.Embedding.subtype (· ∈ D.classes k₀))
  let s : {ℓ : Fin D.m // ℓ ≠ k₀} → Finset S := fun ℓ ↦
    (Finset.univ.erase (rest ℓ).1).map (Function.Embedding.subtype (· ∈ D.classes ℓ.1))
  have hs_disj : Set.PairwiseDisjoint (Finset.univ : Finset {ℓ : Fin D.m // ℓ ≠ k₀}) s := by
    intro ℓ₁ _ ℓ₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; rintro x hx₁ hx₂
    obtain ⟨u₁, _, rfl⟩ := Finset.mem_map.mp hx₁; obtain ⟨u₂, _, hu₂⟩ := Finset.mem_map.mp hx₂
    change u₂.1 = u₁.1 at hu₂
    exact hne (Subtype.ext (D.mem_unique u₁.2 (by rw [← hu₂]; exact u₂.2)))
  have hs₀_disj : Disjoint s₀ ((Finset.univ : Finset {ℓ : Fin D.m // ℓ ≠ k₀}).biUnion s) := by
    rw [Finset.disjoint_left]; rintro x hx₀ hxs
    obtain ⟨u₀, _, rfl⟩ := Finset.mem_map.mp hx₀; obtain ⟨ℓ, _, hxℓ⟩ := Finset.mem_biUnion.mp hxs
    obtain ⟨uℓ, _, huℓ⟩ := Finset.mem_map.mp hxℓ
    change uℓ.1 = u₀.1 at huℓ; exact ℓ.2 (D.mem_unique (by rw [← huℓ]; exact uℓ.2) u₀.2)
  have hpart : Finset.univ.erase v.1 \ exitVertices D hnoT v.1 fFun =
      s₀ ∪ (Finset.univ : Finset {ℓ : Fin D.m // ℓ ≠ k₀}).biUnion s := by
    rw [hexit_eq]; ext x
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image,
      not_exists, true_and, Finset.mem_union, Finset.mem_biUnion, Finset.mem_map,
      Function.Embedding.coe_subtype, s₀, s]
    constructor
    · rintro ⟨hxv, hx_not⟩
      set ℓ := classIdx D hnoT x; have hx_mem : x ∈ D.classes ℓ := mem_classes_classIdx D hnoT x
      by_cases hℓ : ℓ = k₀
      · subst hℓ; exact Or.inl ⟨⟨x, hx_mem⟩, fun h ↦ hxv (congrArg Subtype.val h), rfl⟩
      · exact Or.inr ⟨⟨ℓ, hℓ⟩, ⟨x, hx_mem⟩,
          fun h ↦ hx_not ⟨ℓ, hℓ⟩ (congrArg Subtype.val h).symm, rfl⟩
    · rintro (⟨⟨u, hu⟩, huv, rfl⟩ | ⟨⟨ℓ, hℓ⟩, ⟨u, hu⟩, hu_ne, rfl⟩)
      · refine ⟨fun h ↦ huv (Subtype.ext h), fun j heq ↦ ?_⟩
        have h' : (rest j).1.1 = u := heq
        exact j.2 (D.mem_unique (rest j).1.2 (by rw [h']; exact hu))
      · refine ⟨fun h ↦ hℓ (D.mem_unique hu (by rw [show u = v.1 from h]; exact v.2)),
          fun j heq ↦ ?_⟩
        have h' : (rest j).1.1 = u := heq
        have hjℓ : j = ⟨ℓ, hℓ⟩ := Subtype.ext (D.mem_unique (rest j).1.2 (by rw [h']; exact hu))
        rw [hjℓ] at h'; exact hu_ne (Subtype.ext h'.symm)
  have hprod_s₀ : ∏ x ∈ s₀, P x (fFun x) =
      Matrix.arborescenceWeight (classRestriction P (D.classes k₀)) v h₀.1 := by
    rw [Finset.prod_map, Matrix.arborescenceWeight_def]
    exact Finset.prod_congr rfl fun u _ ↦ by
      simp only [Function.Embedding.coe_subtype, classRestriction_apply]
      dsimp only [fFun]; rw [assembleArbFun_of_mem_root D hnoT k₀ p.1 h₀.1 rest' u.2]
  have hprod_s : ∀ ℓ : {ℓ : Fin D.m // ℓ ≠ k₀},
      ∏ x ∈ s ℓ, P x (fFun x) =
        Matrix.arborescenceWeight (classRestriction P (D.classes ℓ.1))
          (rest ℓ).1 (rest ℓ).2.1.1 := fun ℓ ↦ by
    rw [Finset.prod_map, Matrix.arborescenceWeight_def]
    refine Finset.prod_congr rfl fun u hu ↦ ?_
    simp only [Function.Embedding.coe_subtype, classRestriction_apply]
    dsimp only [fFun]; rw [assembleArbFun_of_mem_ne D hnoT k₀ p.1 h₀.1 rest' ℓ.2 u.2]
    split_ifs with h <;> first | exact absurd h (Finset.ne_of_mem_erase hu) | rfl
  rw [hpart, Finset.prod_union hs₀_disj, Finset.prod_biUnion hs_disj, hprod_s₀]
  simp_rw [hprod_s]; rw [hprod_exit, mul_assoc, ← Finset.prod_mul_distrib]

/-- Exact combinatorial identity expressing the sum of leading-order weights over all minimal-exit
in-arborescences rooted at `v : D.classes k₀` as `leadingArbCoeff P D Q k₀ v`. -/
theorem sum_minimalExitArb_leadingWeight {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (D : ClosedClassDecomposition P) (hnoT : D.transientSet = ∅)
    (Q : Matrix S S ℝ) (k₀ : Fin D.m) (v : D.classes k₀) :
    ∑ f : MinimalExitArb D hnoT v.1,
      (∏ x ∈ Finset.univ.erase v.1 \ exitVertices D hnoT v.1 f.1, P x (f.1 x)) *
        (∏ x ∈ exitVertices D hnoT v.1 f.1, Q x (f.1 x)) =
      leadingArbCoeff P D Q k₀ v := by
  classical
  let e := minimalExitArbEquiv D hnoT v.2
  let Skel := {p : Fin D.m → Fin D.m // Matrix.IsInArborescence k₀ p}
  let H₀ := {h₀ : D.classes k₀ → D.classes k₀ // Matrix.IsInArborescence v h₀}
  let Rest (p : Fin D.m → Fin D.m) := ∀ ℓ : {ℓ : Fin D.m // ℓ ≠ k₀},
    Σ x : D.classes ℓ.1,
      {h : D.classes ℓ.1 → D.classes ℓ.1 // Matrix.IsInArborescence x h} × D.classes (p ℓ.1)
  let wFun : MinimalExitArb D hnoT v.1 → ℝ := fun f ↦
    (∏ x ∈ Finset.univ.erase v.1 \ exitVertices D hnoT v.1 f.1, P x (f.1 x)) *
      (∏ x ∈ exitVertices D hnoT v.1 f.1, Q x (f.1 x))
  change ∑ f : MinimalExitArb D hnoT v.1, wFun f = _
  rw [← Equiv.sum_comp e.symm wFun, Fintype.sum_sigma]
  have hinner_p : ∀ p : Skel, ∑ q : H₀ × Rest p.1, wFun (e.symm ⟨p, q⟩) =
      (classRestriction P (D.classes k₀)).treeWeightSum v *
        (∏ ℓ ∈ Finset.univ.erase k₀, classTreeTotal P D ℓ) *
        Matrix.arborescenceWeight (aggMatrixNoT P D Q) k₀ p.1 := fun p ↦ by
    rw [Fintype.sum_prod_type]
    have hcongr : ∀ h₀ : H₀, ∑ rest : Rest p.1, wFun (e.symm ⟨p, h₀, rest⟩) =
        Matrix.arborescenceWeight (classRestriction P (D.classes k₀)) v h₀.1 *
          ∑ rest : Rest p.1, ∏ ℓ : {ℓ : Fin D.m // ℓ ≠ k₀},
            Matrix.arborescenceWeight (classRestriction P (D.classes ℓ.1))
              (rest ℓ).1 (rest ℓ).2.1.1 * Q (rest ℓ).1.1 (rest ℓ).2.2.1 := fun h₀ ↦ by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun rest _ ↦ prod_nonExit_and_exit_assemble D hnoT Q v p h₀ rest
    rw [Finset.sum_congr rfl fun h₀ _ ↦ hcongr h₀, ← Finset.sum_mul,
      show ∑ h₀ : H₀, Matrix.arborescenceWeight (classRestriction P (D.classes k₀)) v h₀.1 =
        (classRestriction P (D.classes k₀)).treeWeightSum v by rw [Matrix.treeWeightSum_def]]
    have hpi_sum : ∑ rest : Rest p.1, ∏ ℓ : {ℓ : Fin D.m // ℓ ≠ k₀},
          Matrix.arborescenceWeight (classRestriction P (D.classes ℓ.1))
            (rest ℓ).1 (rest ℓ).2.1.1 * Q (rest ℓ).1.1 (rest ℓ).2.2.1 =
        ∏ ℓ : {ℓ : Fin D.m // ℓ ≠ k₀},
          classTreeTotal P D ℓ.1 * aggMatrixNoT P D Q ℓ.1 (p.1 ℓ.1) := by
      rw [(Fintype.prod_sum (fun (ℓ : {ℓ : Fin D.m // ℓ ≠ k₀})
        (r : Σ x : D.classes ℓ.1,
          {h : D.classes ℓ.1 → D.classes ℓ.1 // Matrix.IsInArborescence x h} ×
          D.classes (p.1 ℓ.1)) ↦
        Matrix.arborescenceWeight (classRestriction P (D.classes ℓ.1)) r.1 r.2.1.1 *
          Q r.1.1 r.2.2.1)).symm]
      refine Finset.prod_congr rfl fun ℓ _ ↦ ?_; rw [Fintype.sum_sigma]
      have hx_sum : ∀ x : D.classes ℓ.1,
          ∑ hy : {h : D.classes ℓ.1 → D.classes ℓ.1 // Matrix.IsInArborescence x h} ×
              D.classes (p.1 ℓ.1),
            Matrix.arborescenceWeight (classRestriction P (D.classes ℓ.1)) x hy.1.1 *
              Q x.1 hy.2.1 =
          classTreeTotal P D ℓ.1 *
            (classStationary P (D.classes ℓ.1) x.1 * ∑ y : D.classes (p.1 ℓ.1), Q x.1 y.1) := by
        intro x; rw [Fintype.sum_prod_type]; dsimp only
        rw [Finset.sum_congr rfl fun h _ ↦ (Finset.mul_sum _ _ _).symm, ← Finset.sum_mul,
          show ∑ h : {h : D.classes ℓ.1 → D.classes ℓ.1 // Matrix.IsInArborescence x h},
            Matrix.arborescenceWeight (classRestriction P (D.classes ℓ.1)) x h.1 =
            (classRestriction P (D.classes ℓ.1)).treeWeightSum x by rw [Matrix.treeWeightSum_def]]
        have hstat := classStationary_eq_treeWeightSum_div hP (D.isClosedClass ℓ.1) x
        rw [← classTreeTotal_eq D ℓ.1] at hstat
        have htot_ne : classTreeTotal P D ℓ.1 ≠ 0 := (classTreeTotal_pos hP D ℓ.1).ne'
        rw [show (classRestriction P (D.classes ℓ.1)).treeWeightSum x =
            classTreeTotal P D ℓ.1 * classStationary P (D.classes ℓ.1) x.1 by
          field_simp [htot_ne] at hstat ⊢; linarith, mul_assoc]
      rw [Finset.sum_congr rfl fun x _ ↦ hx_sum x, ← Finset.mul_sum, aggMatrixNoT_apply_subtype]
    rw [hpi_sum, Finset.prod_mul_distrib, prod_fin_ne_eq_erase k₀ (classTreeTotal P D),
      prod_fin_ne_eq_erase k₀ (fun ℓ ↦ aggMatrixNoT P D Q ℓ (p.1 ℓ)),
      ← Matrix.arborescenceWeight_def, mul_assoc]
  rw [Finset.sum_congr rfl fun p _ ↦ hinner_p p, ← Finset.mul_sum,
    show ∑ p : Skel, Matrix.arborescenceWeight (aggMatrixNoT P D Q) k₀ p.1 =
      (aggMatrixNoT P D Q).treeWeightSum k₀ by rw [Matrix.treeWeightSum_def],
    leadingArbCoeff_eq_classTreeTotal]

omit [Fintype S] [DecidableEq S] in
private lemma abs_prod_convex_sub_pow_mul_le {s : Finset S} {a b : S → ℝ}
    (ha : ∀ x ∈ s, a x ∈ Set.Icc (0 : ℝ) 1) (hb : ∀ x ∈ s, b x ∈ Set.Icc (0 : ℝ) 1)
    {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    |∏ x ∈ s, ((1 - ε) * a x + ε * b x) - (1 - ε) ^ s.card * ∏ x ∈ s, a x| ≤
      (s.card : ℝ) * ε := by
  classical
  have h1ε : 0 ≤ 1 - ε := sub_nonneg.mpr hε.2; have h1ε_le : 1 - ε ≤ 1 := sub_le_self 1 hε.1
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    have hax := ha x (Finset.mem_insert_self x s); have hbx := hb x (Finset.mem_insert_self x s)
    have ha_s : ∀ y ∈ s, a y ∈ Set.Icc (0 : ℝ) 1 := fun y hy ↦ ha y (Finset.mem_insert_of_mem hy)
    have hb_s : ∀ y ∈ s, b y ∈ Set.Icc (0 : ℝ) 1 := fun y hy ↦ hb y (Finset.mem_insert_of_mem hy)
    have ih' := ih ha_s hb_s
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.card_insert_of_notMem hx, pow_succ']
    set u := (1 - ε) * a x + ε * b x; set w := (1 - ε) * a x
    set P := ∏ y ∈ s, ((1 - ε) * a y + ε * b y); set Q := (1 - ε) ^ s.card * ∏ y ∈ s, a y
    have hu_nn : 0 ≤ u := add_nonneg (mul_nonneg h1ε hax.1) (mul_nonneg hε.1 hbx.1)
    have hu_le : u ≤ 1 := (add_le_add (mul_le_mul_of_nonneg_left hax.2 h1ε)
      (mul_le_mul_of_nonneg_left hbx.2 hε.1)).trans (by ring_nf; rfl)
    have hQ_nn : 0 ≤ Q := mul_nonneg (pow_nonneg h1ε s.card)
      (Finset.prod_nonneg fun y hy ↦ (ha_s y hy).1)
    have hQ_le : Q ≤ 1 := (mul_le_mul (pow_le_one₀ h1ε h1ε_le)
      (prod_le_one_of_nonneg s a (fun y hy ↦ (ha_s y hy).1) (fun y hy ↦ (ha_s y hy).2))
      (Finset.prod_nonneg fun y hy ↦ (ha_s y hy).1) zero_le_one).trans (one_mul 1).le
    have huw_le : |u - w| ≤ ε := by
      rw [show u - w = ε * b x by ring, abs_of_nonneg (mul_nonneg hε.1 hbx.1)]
      exact (mul_le_mul_of_nonneg_left hbx.2 hε.1).trans (mul_one ε).le
    rw [show u * P - (1 - ε) * (1 - ε) ^ s.card * (a x * ∏ y ∈ s, a y) =
      u * (P - Q) + (u - w) * Q by dsimp [u, w, P, Q]; ring]
    calc |u * (P - Q) + (u - w) * Q| ≤ |u * (P - Q)| + |(u - w) * Q| := abs_add_le _ _
      _ = |u| * |P - Q| + |u - w| * |Q| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * ((s.card : ℝ) * ε) + ε * 1 := add_le_add
          (mul_le_mul (abs_le.mpr ⟨by linarith, hu_le⟩) ih' (abs_nonneg _) zero_le_one)
          (mul_le_mul huw_le (abs_le.mpr ⟨by linarith, hQ_le⟩) (abs_nonneg _) hε.1)
      _ = ((s.card + 1 : ℕ) : ℝ) * ε := by push_cast; ring

private lemma card_classes_le_card {P : Matrix S S ℝ}
    (D : ClosedClassDecomposition P) : D.m ≤ Fintype.card S := by
  let g : Fin D.m → S := fun k ↦ (D.isClosedClass k).nonempty.some
  have hg_inj : Function.Injective g := fun i j hij ↦ by
    have hmem : g i ∈ D.classes j := by rw [hij]; exact (D.isClosedClass j).nonempty.some_mem
    exact D.mem_unique (D.isClosedClass i).nonempty.some_mem hmem
  simpa using Fintype.card_le_of_injective g hg_inj

private lemma arborescenceWeight_minimalExit_expansion
    {P Q : Matrix S S ℝ} (hP : IsStochasticMatrix P) (hQ : IsStochasticMatrix Q)
    (D : ClosedClassDecomposition P) (hnoT : D.transientSet = ∅)
    {v : S} (f : MinimalExitArb D hnoT v) {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    |Matrix.arborescenceWeight ((1 - ε) • P + ε • Q) v f.1 -
      ε ^ (D.m - 1) * (1 - ε) ^ (Fintype.card S - D.m) *
        ((∏ x ∈ Finset.univ.erase v \ exitVertices D hnoT v f.1, P x (f.1 x)) *
          (∏ x ∈ exitVertices D hnoT v f.1, Q x (f.1 x)))| ≤
      (Fintype.card S : ℝ) * ε ^ D.m := by
  let Pε := (1 - ε) • P + ε • Q; let E := exitVertices D hnoT v f.1
  let NE := Finset.univ.erase v \ E
  have hsub : E ⊆ Finset.univ.erase v := fun x hx ↦
    Finset.mem_erase.mpr ⟨((mem_exitVertices D hnoT v f.1 x).mp hx).1, Finset.mem_univ x⟩
  have hwt : Matrix.arborescenceWeight Pε v f.1 =
      ε ^ (D.m - 1) * (∏ x ∈ E, Q x (f.1 x)) * (∏ x ∈ NE, Pε x (f.1 x)) := by
    rw [Matrix.arborescenceWeight_def, ← Finset.prod_sdiff hsub,
      show ∏ x ∈ E, Pε x (f.1 x) = ε ^ (D.m - 1) * ∏ x ∈ E, Q x (f.1 x) by
        rw [Finset.prod_congr rfl fun x hx ↦ perturbed_exit_entry_eq D hnoT v f.1 ε hx,
          Finset.prod_mul_distrib, Finset.prod_const, f.card_exitVertices]]
    ring
  have hNE_card : NE.card = Fintype.card S - D.m := by
    have hm_pos : 1 ≤ D.m := D.m_pos; have hm_le : D.m ≤ Fintype.card S := card_classes_le_card D
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ, f.card_exitVertices]; omega
  have hNE_bound := abs_prod_convex_sub_pow_mul_le (s := NE)
    (a := fun x ↦ P x (f.1 x)) (b := fun x ↦ Q x (f.1 x))
    (fun x _ ↦ ⟨hP.nonneg x (f.1 x), stochastic_entry_le_one hP x (f.1 x)⟩)
    (fun x _ ↦ ⟨hQ.nonneg x (f.1 x), stochastic_entry_le_one hQ x (f.1 x)⟩) hε
  change |∏ x ∈ NE, Pε x (f.1 x) - (1 - ε) ^ NE.card * ∏ x ∈ NE, P x (f.1 x)| ≤
    (NE.card : ℝ) * ε at hNE_bound
  have hNE_le_card : (NE.card : ℝ) ≤ (Fintype.card S : ℝ) := by
    exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans
      (Finset.card_erase_le.trans Finset.card_univ.le)
  have hQ_nn : 0 ≤ ∏ x ∈ E, Q x (f.1 x) := Finset.prod_nonneg fun x _ ↦ hQ.nonneg x (f.1 x)
  have hQ_le : ∏ x ∈ E, Q x (f.1 x) ≤ 1 := prod_le_one_of_nonneg E (fun x ↦ Q x (f.1 x))
    (fun x _ ↦ hQ.nonneg x (f.1 x)) (fun x _ ↦ stochastic_entry_le_one hQ x (f.1 x))
  rw [show Matrix.arborescenceWeight Pε v f.1 -
      ε ^ (D.m - 1) * (1 - ε) ^ (Fintype.card S - D.m) *
        ((∏ x ∈ NE, P x (f.1 x)) * (∏ x ∈ E, Q x (f.1 x))) =
      ε ^ (D.m - 1) * (∏ x ∈ E, Q x (f.1 x)) *
        (∏ x ∈ NE, Pε x (f.1 x) - (1 - ε) ^ NE.card * ∏ x ∈ NE, P x (f.1 x)) by
      rw [hwt, hNE_card]; ring,
    abs_mul, abs_of_nonneg (mul_nonneg (pow_nonneg hε.1 _) hQ_nn)]
  have hpow_eq : ε ^ (D.m - 1) * ε = ε ^ D.m := by
    have hm_pos : 1 ≤ D.m := D.m_pos; rw [← pow_succ, show D.m - 1 + 1 = D.m by omega]
  calc ε ^ (D.m - 1) * (∏ x ∈ E, Q x (f.1 x)) *
        |∏ x ∈ NE, Pε x (f.1 x) - (1 - ε) ^ NE.card * ∏ x ∈ NE, P x (f.1 x)|
      ≤ ε ^ (D.m - 1) * 1 * ((NE.card : ℝ) * ε) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hQ_le (pow_nonneg hε.1 _)) hNE_bound
          (abs_nonneg _) (mul_nonneg (pow_nonneg hε.1 _) zero_le_one)
    _ = (NE.card : ℝ) * ε ^ D.m := by rw [← hpow_eq]; ring
    _ ≤ (Fintype.card S : ℝ) * ε ^ D.m := mul_le_mul_of_nonneg_right hNE_le_card (pow_nonneg hε.1 _)

/-- Leading-order polynomial expansion of `((1 - ε) • P + ε • Q).treeWeightSum v.1` with
explicit $O(\varepsilon^{D.m})$ remainder bound uniform in `ε ∈ [0, 1]`. -/
theorem treeWeightSum_perturbed_expansion {P Q : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (hQ : IsStochasticMatrix Q)
    (D : ClosedClassDecomposition P) (hnoT : D.transientSet = ∅)
    (k₀ : Fin D.m) (v : D.classes k₀) :
    ∃ B : ℝ, ∀ ε ∈ Set.Icc (0 : ℝ) 1,
      |((1 - ε) • P + ε • Q).treeWeightSum v.1 -
        ε ^ (D.m - 1) * (1 - ε) ^ (Fintype.card S - D.m) * leadingArbCoeff P D Q k₀ v| ≤
        B * ε ^ D.m := by
  classical
  let Arb := {f : S → S // Matrix.IsInArborescence v.1 f}
  refine ⟨(Fintype.card Arb : ℝ) * (Fintype.card S + 1 : ℝ), fun ε hε ↦ ?_⟩
  let Pε := (1 - ε) • P + ε • Q; let scale := ε ^ (D.m - 1) * (1 - ε) ^ (Fintype.card S - D.m)
  let leadFn : Arb → ℝ := fun f ↦
    if (exitVertices D hnoT v.1 f.1).card = D.m - 1 then
      scale *
        ((∏ x ∈ Finset.univ.erase v.1 \ exitVertices D hnoT v.1 f.1, P x (f.1 x)) *
          (∏ x ∈ exitVertices D hnoT v.1 f.1, Q x (f.1 x)))
    else 0
  have hsum_lead : ∑ f : Arb, leadFn f = scale * leadingArbCoeff P D Q k₀ v := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun f : Arb ↦ (exitVertices D hnoT v.1 f.1).card = D.m - 1) leadFn]
    have hsecond : ∑ f ∈ Finset.univ.filter
        (fun f : Arb ↦ ¬ (exitVertices D hnoT v.1 f.1).card = D.m - 1), leadFn f = 0 :=
      Finset.sum_eq_zero fun f hf ↦ by simp [leadFn, (Finset.mem_filter.mp hf).2]
    have hfirst : ∑ f ∈ Finset.univ.filter
        (fun f : Arb ↦ (exitVertices D hnoT v.1 f.1).card = D.m - 1), leadFn f =
        ∑ f : MinimalExitArb D hnoT v.1, scale *
          ((∏ x ∈ Finset.univ.erase v.1 \ exitVertices D hnoT v.1 f.1, P x (f.1 x)) *
            (∏ x ∈ exitVertices D hnoT v.1 f.1, Q x (f.1 x))) := by
      rw [← sum_subtype_eq_sum_filter'
        (fun f : Arb ↦ (exitVertices D hnoT v.1 f.1).card = D.m - 1) leadFn]
      refine (Fintype.sum_equiv
        { toFun := fun f : MinimalExitArb D hnoT v.1 ↦
            (⟨⟨f.1, f.2.1⟩, f.2.2⟩ : {f : Arb // (exitVertices D hnoT v.1 f.1).card = D.m - 1}),
          invFun := fun f ↦ ⟨f.1.1, f.1.2, f.2⟩,
          left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
        _ _ fun f ↦ ?_).symm
      dsimp only [leadFn]; split_ifs with h
      · rfl
      · exact absurd f.card_exitVertices h
    rw [hfirst, hsecond, add_zero, ← Finset.mul_sum,
      sum_minimalExitArb_leadingWeight hP D hnoT Q k₀ v]
  rw [Matrix.treeWeightSum_def, ← hsum_lead, ← Finset.sum_sub_distrib]
  have hterm : ∀ f : Arb,
      |Matrix.arborescenceWeight Pε v.1 f.1 - leadFn f| ≤ (Fintype.card S + 1 : ℝ) * ε ^ D.m := by
    intro f
    by_cases hcard : (exitVertices D hnoT v.1 f.1).card = D.m - 1
    · have hexp := arborescenceWeight_minimalExit_expansion hP hQ D hnoT
        (⟨f.1, f.2, hcard⟩ : MinimalExitArb D hnoT v.1) hε
      dsimp only [leadFn]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hcard h]
      exact hexp.trans (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hε.1 _))
    · dsimp only [leadFn]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcard, sub_zero]
      obtain ⟨hnn, hle⟩ := arborescenceWeight_perturbed_le_pow hP hQ D hnoT hε f.2
      rw [abs_of_nonneg hnn]
      have hpow : ε ^ (exitVertices D hnoT v.1 f.1).card ≤ ε ^ D.m :=
        pow_le_pow_of_le_one hε.1 hε.2 (by have := card_exitVertices_ge D hnoT v.2 f.2; omega)
      exact hle.trans (hpow.trans
        (le_mul_of_one_le_left (pow_nonneg hε.1 D.m) (by linarith)))
  calc |∑ f : Arb, (Matrix.arborescenceWeight Pε v.1 f.1 - leadFn f)|
      ≤ ∑ f : Arb, |Matrix.arborescenceWeight Pε v.1 f.1 - leadFn f| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _f : Arb, (Fintype.card S + 1 : ℝ) * ε ^ D.m := Finset.sum_le_sum fun f _ ↦ hterm f
    _ = (Fintype.card Arb : ℝ) * (Fintype.card S + 1 : ℝ) * ε ^ D.m := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

private lemma pairwiseDisjoint_classFilter {P : Matrix S S ℝ} (D : ClosedClassDecomposition P)
    [∀ k : Fin D.m, DecidablePred (· ∈ D.classes k)] :
    Set.PairwiseDisjoint (Finset.univ : Finset (Fin D.m))
      (fun k ↦ Finset.univ.filter (· ∈ D.classes k)) := by
  intro a _ b _ hab; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x hxa hxb
  exact hab (D.mem_unique (Finset.mem_filter.mp hxa).2 (Finset.mem_filter.mp hxb).2)

private lemma biUnion_classFilter_eq_univ
    {P : Matrix S S ℝ} (D : ClosedClassDecomposition P) (hnoT : D.transientSet = ∅)
    [∀ k : Fin D.m, DecidablePred (· ∈ D.classes k)] :
    (Finset.univ : Finset (Fin D.m)).biUnion
      (fun k ↦ Finset.univ.filter (· ∈ D.classes k)) = Finset.univ := by
  ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
  exact ⟨classIdx D hnoT x, mem_classes_classIdx D hnoT x⟩

private lemma isStochasticMatrix_aggMatrixNoT {P Q : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (hQ : IsStochasticMatrix Q)
    (D : ClosedClassDecomposition P) (hnoT : D.transientSet = ∅) :
    IsStochasticMatrix (aggMatrixNoT P D Q) := by
  classical
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [aggMatrixNoT_apply]
    exact Finset.sum_nonneg fun x _ ↦ mul_nonneg
      ((isProbDist_classStationary hP (D.isClosedClass i)).nonneg x)
      (Finset.sum_nonneg fun y _ ↦ hQ.nonneg x y)
  · simp_rw [aggMatrixNoT_apply]; rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun x _ ↦ by
      rw [← Finset.mul_sum, ← Finset.sum_biUnion (pairwiseDisjoint_classFilter D),
        biUnion_classFilter_eq_univ D hnoT, hQ.row_sum x, mul_one]]
    exact sum_classStationary_mem_eq_one hP (D.isClosedClass i)

private lemma pow_apply_le_of_entrywise_le {A B : Matrix S S ℝ}
    (hA : ∀ x y, 0 ≤ A x y) (hAB : ∀ x y, A x y ≤ B x y) (n : ℕ) (x y : S) :
    0 ≤ (A ^ n) x y ∧ (A ^ n) x y ≤ (B ^ n) x y := by
  induction n generalizing x y with
  | zero => rw [pow_zero, pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ n ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    refine ⟨Finset.sum_nonneg fun z _ ↦ mul_nonneg (ih x z).1 (hA z y),
      Finset.sum_le_sum fun z _ ↦
        mul_le_mul (ih x z).2 (hAB z y) (hA z y) (le_trans (ih x z).1 (ih x z).2)⟩

private lemma pow_perturbed_pos_of_pow_pos {P Q : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (hQ : IsStochasticMatrix Q)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {n : ℕ} {x y : S}
    (hpos : 0 < (P ^ n) x y) : 0 < (((1 - ε) • P + ε • Q) ^ n) x y := by
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε.2
  have hpow_le := (pow_apply_le_of_entrywise_le (A := (1 - ε) • P) (B := (1 - ε) • P + ε • Q)
    (fun a b ↦ mul_nonneg h1ε.le (hP.nonneg a b)) (fun a b ↦ by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, le_add_iff_nonneg_right]
      exact mul_nonneg hε.1.le (hQ.nonneg a b)) n x y).2
  rw [smul_pow, Matrix.smul_apply, smul_eq_mul] at hpow_le
  exact lt_of_lt_of_le (mul_pos (pow_pos h1ε n) hpos) hpow_le

private lemma isIrreducible_perturbed_of_aggMatrixNoT
    {P Q : Matrix S S ℝ} (hP : IsStochasticMatrix P) (hQ : IsStochasticMatrix Q)
    (D : ClosedClassDecomposition P) (hnoT : D.transientSet = ∅)
    (hIrrΓ : (aggMatrixNoT P D Q).IsIrreducible)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) : ((1 - ε) • P + ε • Q).IsIrreducible := by
  classical
  let Pε := (1 - ε) • P + ε • Q
  have hPε : IsStochasticMatrix Pε :=
    isStochasticMatrix_perturbed hP hQ (Set.Ioo_subset_Icc_self hε)
  rw [Matrix.isIrreducible_iff_exists_pow_pos hPε.nonneg]
  have hwithin : ∀ k : Fin D.m, ∀ x ∈ D.classes k, ∀ y ∈ D.classes k,
      ∃ n : ℕ, 1 ≤ n ∧ 0 < (Pε ^ n) x y := fun k x hx y hy ↦ by
    have hIrr_k := (D.isClosedClass k).isIrreducible_classRestriction hP
    rw [Matrix.isIrreducible_iff_exists_pow_pos
      ((D.isClosedClass k).isStochasticMatrix_classRestriction hP).nonneg] at hIrr_k
    obtain ⟨n, hn, hpos⟩ := hIrr_k ⟨x, hx⟩ ⟨y, hy⟩
    rw [(D.isClosedClass k).pow_classRestriction_apply n hx hy] at hpos
    exact ⟨n, hn, pow_perturbed_pos_of_pow_pos hP hQ hε hpos⟩
  have hedge : ∀ k l : Fin D.m, 0 < aggMatrixNoT P D Q k l →
      ∃ x ∈ D.classes k, ∃ y ∈ D.classes l, 0 < Pε x y := fun k l hpos ↦ by
    rw [aggMatrixNoT_apply] at hpos
    obtain ⟨x, hx, hxpos⟩ := (Finset.sum_pos_iff_of_nonneg fun z _ ↦ mul_nonneg
      ((isProbDist_classStationary hP (D.isClosedClass k)).nonneg z)
      (Finset.sum_nonneg fun w _ ↦ hQ.nonneg z w)).mp hpos
    obtain ⟨y, hy, hypos⟩ := (Finset.sum_pos_iff_of_nonneg fun w _ ↦ hQ.nonneg x w).mp
      (lt_of_le_of_ne (Finset.sum_nonneg fun y _ ↦ hQ.nonneg x y)
        fun h ↦ by rw [← h, mul_zero] at hxpos; exact lt_irrefl 0 hxpos)
    exact ⟨x, (Finset.mem_filter.mp hx).2, y, (Finset.mem_filter.mp hy).2,
      (mul_pos hε.1 hypos).trans_le
        (le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hε.2.le) (hP.nonneg x y)))⟩
  have hbetween : ∀ m : ℕ, ∀ k l : Fin D.m, 0 < (aggMatrixNoT P D Q ^ m) k l →
      ∀ a ∈ D.classes k, ∀ b ∈ D.classes l, ∃ n : ℕ, 1 ≤ n ∧ 0 < (Pε ^ n) a b := fun m ↦ by
    induction m with
    | zero =>
      intro k l hpos a ha b hb
      obtain rfl : k = l := by_contra fun hne ↦ by
        rw [pow_zero, Matrix.one_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne] at hpos
        exact lt_irrefl 0 hpos
      exact hwithin k a ha b hb
    | succ m ih =>
      intro k l hpos a ha b hb; rw [pow_succ, Matrix.mul_apply] at hpos
      obtain ⟨r, _, hrpos⟩ := (Finset.sum_pos_iff_of_nonneg fun z _ ↦
        mul_nonneg (Matrix.pow_apply_nonneg hIrrΓ.nonneg m k z) (hIrrΓ.nonneg z l)).mp hpos
      obtain ⟨x, hx, y, hy, hPεxy⟩ := hedge r l (lt_of_le_of_ne (hIrrΓ.nonneg r l)
        fun h ↦ by rw [← h, mul_zero] at hrpos; exact lt_irrefl 0 hrpos)
      obtain ⟨n₁, _, hPεax⟩ := ih k r (lt_of_le_of_ne (Matrix.pow_apply_nonneg hIrrΓ.nonneg m k r)
        fun h ↦ by rw [← h, zero_mul] at hrpos; exact lt_irrefl 0 hrpos) a ha x hx
      obtain ⟨n₂, _, hPεyb⟩ := hwithin l y hy b hb
      exact ⟨n₁ + 1 + n₂, by omega, Matrix.pow_apply_add_pos_of_pos hPε.nonneg
        (Matrix.pow_apply_add_pos_of_pos hPε.nonneg hPεax (by simpa using hPεxy)) hPεyb⟩
  intro a b
  obtain ⟨m, _, hm⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hIrrΓ.nonneg).mp hIrrΓ
    (classIdx D hnoT a) (classIdx D hnoT b)
  exact hbetween m (classIdx D hnoT a) (classIdx D hnoT b) hm
    a (mem_classes_classIdx D hnoT a) b (mem_classes_classIdx D hnoT b)

private lemma sum_treeWeightSum_eq_classes
    {P : Matrix S S ℝ} (D : ClosedClassDecomposition P) (hnoT : D.transientSet = ∅)
    [∀ k : Fin D.m, Fintype (D.classes k)] (M : Matrix S S ℝ) :
    ∑ x : S, M.treeWeightSum x = ∑ k : Fin D.m, ∑ u : D.classes k, M.treeWeightSum u.1 := by
  classical
  simp_rw [fun k ↦ sum_subtype_eq_sum_filter' (fun x ↦ x ∈ D.classes k) M.treeWeightSum]
  rw [← Finset.sum_biUnion (pairwiseDisjoint_classFilter D), biUnion_classFilter_eq_univ D hnoT]

omit [Fintype S] [DecidableEq S] in
private lemma tendsto_div_one_sub_pow_zero (B : ℝ) (d : ℕ) :
    Tendsto (fun ε : ℝ ↦ B * ε / (1 - ε) ^ d) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  have hcont : ContinuousAt (fun ε : ℝ ↦ B * ε / (1 - ε) ^ d) 0 :=
    ContinuousAt.div (continuousAt_const.mul continuousAt_id)
      ((continuousAt_const.sub continuousAt_id).pow d) (by simp)
  exact (by simpa using hcont.tendsto :
    Tendsto (fun ε : ℝ ↦ B * ε / (1 - ε) ^ d) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds

/-- Zero-noise limit of the stationary distribution of `(1 - ε) • P + ε • Q` as `ε → 0⁺` via
the Markov Chain Tree Theorem and the leading-order polynomial expansion. -/
theorem tendsto_stationary_via_treeWeightSum {P Q : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (hQ : IsStochasticMatrix Q)
    (D : ClosedClassDecomposition P) (hnoT : D.transientSet = ∅)
    (hIrrΓ : (aggMatrixNoT P D Q).IsIrreducible)
    (π_ε : ℝ → S → ℝ)
    (hstat_ε : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, IsStationaryMeasure ((1 - ε) • P + ε • Q) (π_ε ε))
    (hprob_ε : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, IsProbDist (π_ε ε))
    (π_Γ : Fin D.m → ℝ)
    (hstat_Γ : IsStationaryMeasure (aggMatrixNoT P D Q) π_Γ)
    (hprob_Γ : IsProbDist π_Γ)
    (k₀ : Fin D.m) (v : D.classes k₀) :
    Tendsto (fun ε ↦ π_ε ε v.1) (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (classStationary P (D.classes k₀) v.1 * π_Γ k₀)) := by
  classical
  set N := Fintype.card S; let Pε : ℝ → Matrix S S ℝ := fun ε ↦ (1 - ε) • P + ε • Q
  let num : ℝ := leadingArbCoeff P D Q k₀ v
  let den : ℝ := ∑ k : Fin D.m, ∑ u : D.classes k, leadingArbCoeff P D Q k u
  have hden_eq : den = (∏ ℓ : Fin D.m, classTreeTotal P D ℓ) *
      ∑ k : Fin D.m, (aggMatrixNoT P D Q).treeWeightSum k := by
    have hinner : ∀ k : Fin D.m, ∑ u : D.classes k, leadingArbCoeff P D Q k u =
        (∏ ℓ : Fin D.m, classTreeTotal P D ℓ) * (aggMatrixNoT P D Q).treeWeightSum k := fun k ↦ by
      simp_rw [leadingArbCoeff_eq_classTreeTotal, ← Finset.sum_mul, ← classTreeTotal_eq D k]
      rw [Finset.mul_prod_erase Finset.univ (classTreeTotal P D) (Finset.mem_univ k)]
    simp_rw [den, hinner, ← Finset.mul_sum]
  have hagg_sum_pos : 0 < ∑ k : Fin D.m, (aggMatrixNoT P D Q).treeWeightSum k :=
    Finset.sum_pos' (fun k _ ↦ Matrix.treeWeightSum_nonneg hIrrΓ.nonneg k)
      ⟨k₀, Finset.mem_univ k₀, Matrix.treeWeightSum_pos_of_isIrreducible hIrrΓ k₀⟩
  have hden_pos : 0 < den :=
    hden_eq ▸ mul_pos (Finset.prod_pos fun ℓ _ ↦ classTreeTotal_pos hP D ℓ) hagg_sum_pos
  have hratio : num / den = classStationary P (D.classes k₀) v.1 * π_Γ k₀ := by
    have herase_ne : ∏ ℓ ∈ Finset.univ.erase k₀, classTreeTotal P D ℓ ≠ 0 :=
      (Finset.prod_pos fun ℓ _ ↦ classTreeTotal_pos hP D ℓ).ne'
    rw [show num = (classRestriction P (D.classes k₀)).treeWeightSum v *
        (∏ ℓ ∈ Finset.univ.erase k₀, classTreeTotal P D ℓ) *
        (aggMatrixNoT P D Q).treeWeightSum k₀ from leadingArbCoeff_eq_classTreeTotal P D Q k₀ v,
      show den = classTreeTotal P D k₀ * (∏ ℓ ∈ Finset.univ.erase k₀, classTreeTotal P D ℓ) *
        ∑ k : Fin D.m, (aggMatrixNoT P D Q).treeWeightSum k by
        rw [hden_eq, Finset.mul_prod_erase Finset.univ (classTreeTotal P D) (Finset.mem_univ k₀)],
      mul_right_comm ((classRestriction P (D.classes k₀)).treeWeightSum v),
      mul_right_comm (classTreeTotal P D k₀),
      mul_div_mul_right _ _ herase_ne, ← div_mul_div_comm, classTreeTotal_eq D k₀,
      ← classStationary_eq_treeWeightSum_div hP (D.isClosedClass k₀) v,
      ← markovChainTree_stationary_eq (isStochasticMatrix_aggMatrixNoT hP hQ D hnoT)
        hIrrΓ hstat_Γ hprob_Γ k₀]
  obtain ⟨B₀, hB₀⟩ := treeWeightSum_perturbed_expansion hP hQ D hnoT k₀ v
  have hB_each : ∀ p : Σ k : Fin D.m, D.classes k, ∃ B : ℝ, ∀ ε ∈ Set.Icc (0 : ℝ) 1,
      |(Pε ε).treeWeightSum p.2.1 -
        ε ^ (D.m - 1) * (1 - ε) ^ (N - D.m) * leadingArbCoeff P D Q p.1 p.2| ≤ B * ε ^ D.m :=
    fun ⟨k, u⟩ ↦ treeWeightSum_perturbed_expansion hP hQ D hnoT k u
  let Bfn : (Σ k : Fin D.m, D.classes k) → ℝ := fun p ↦ (hB_each p).choose
  let B : ℝ := max (max B₀ (∑ p : Σ k : Fin D.m, D.classes k, Bfn p)) 0
  let scale : ℝ → ℝ := fun ε ↦ ε ^ (D.m - 1) * (1 - ε) ^ (N - D.m)
  have hden_bound : ∀ ε ∈ Set.Icc (0 : ℝ) 1,
      |(∑ x : S, (Pε ε).treeWeightSum x) - scale ε * den| ≤ B * ε ^ D.m := fun ε hε ↦ by
    rw [sum_treeWeightSum_eq_classes D hnoT (Pε ε),
      show (∑ k : Fin D.m, ∑ u : D.classes k, (Pε ε).treeWeightSum u.1) - scale ε * den =
        ∑ p : Σ k : Fin D.m, D.classes k,
          ((Pε ε).treeWeightSum p.2.1 - scale ε * leadingArbCoeff P D Q p.1 p.2) by
        rw [← Fintype.sum_sigma (fun p : Σ k : Fin D.m, D.classes k ↦ (Pε ε).treeWeightSum p.2.1),
          ← (by rw [Fintype.sum_sigma]; simp_rw [den, ← Finset.mul_sum] :
            ∑ p : Σ k : Fin D.m, D.classes k, scale ε * leadingArbCoeff P D Q p.1 p.2 =
              scale ε * den), Finset.sum_sub_distrib]]
    calc |∑ p : Σ k : Fin D.m, D.classes k,
          ((Pε ε).treeWeightSum p.2.1 - scale ε * leadingArbCoeff P D Q p.1 p.2)|
        ≤ ∑ p : Σ k : Fin D.m, D.classes k,
            |(Pε ε).treeWeightSum p.2.1 - scale ε * leadingArbCoeff P D Q p.1 p.2| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p : Σ k : Fin D.m, D.classes k, Bfn p * ε ^ D.m :=
          Finset.sum_le_sum fun p _ ↦ (hB_each p).choose_spec ε hε
      _ = (∑ p : Σ k : Fin D.m, D.classes k, Bfn p) * ε ^ D.m :=
          (Finset.sum_mul Finset.univ Bfn (ε ^ D.m)).symm
      _ ≤ B * ε ^ D.m := mul_le_mul_of_nonneg_right
          (le_trans (le_max_right B₀ _) (le_max_left _ 0)) (pow_nonneg hε.1 _)
  let R₁ : ℝ → ℝ := fun ε ↦ ((Pε ε).treeWeightSum v.1 - scale ε * num) / scale ε
  let R₂ : ℝ → ℝ := fun ε ↦ ((∑ x : S, (Pε ε).treeWeightSum x) - scale ε * den) / scale ε
  have hscale_pos : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, 0 < scale ε := fun ε hε ↦
    mul_pos (pow_pos hε.1 _) (pow_pos (sub_pos.mpr hε.2) _)
  have hR_lim : ∀ (numTerm : ℝ → ℝ) (c : ℝ),
      (∀ ε ∈ Set.Icc (0 : ℝ) 1, |numTerm ε - scale ε * c| ≤ B * ε ^ D.m) →
      Tendsto (fun ε ↦ (numTerm ε - scale ε * c) / scale ε)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := fun numTerm c hbound ↦ by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) := Ioo_mem_nhdsGT zero_lt_one
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_div_one_sub_pow_zero B (N - D.m)) (eventually_of_mem hmem fun ε _ ↦ abs_nonneg _)
      (eventually_of_mem hmem fun ε hε ↦ ?_)
    have hsc := hscale_pos ε hε; dsimp only [Function.comp_apply]; rw [abs_div, abs_of_pos hsc]
    have hm_pos : 1 ≤ D.m := D.m_pos
    rw [← (by
      dsimp only [scale]
      rw [show ε ^ D.m = ε ^ (D.m - 1) * ε by rw [← pow_succ, show D.m - 1 + 1 = D.m by omega]]
      have hε_ne : ε ^ (D.m - 1) ≠ 0 := (pow_pos hε.1 _).ne'
      have h1ε_ne : (1 - ε) ^ (N - D.m) ≠ 0 := (pow_pos (sub_pos.mpr hε.2) _).ne'
      field_simp [hε_ne, h1ε_ne] : B * ε ^ D.m / scale ε = B * ε / (1 - ε) ^ (N - D.m))]
    exact div_le_div_of_nonneg_right (hbound ε (Set.Ioo_subset_Icc_self hε)) hsc.le
  have hR₁ : Tendsto R₁ (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
    hR_lim (fun ε ↦ (Pε ε).treeWeightSum v.1) num fun ε hε ↦ (hB₀ ε hε).trans
      (mul_le_mul_of_nonneg_right (le_trans (le_max_left B₀ _) (le_max_left _ 0))
        (pow_nonneg hε.1 _))
  have hR₂ : Tendsto R₂ (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
    hR_lim (fun ε ↦ ∑ x : S, (Pε ε).treeWeightSum x) den hden_bound
  have heq : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), (num + R₁ ε) / (den + R₂ ε) = π_ε ε v.1 :=
    eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun ε hε ↦ by
      rw [markovChainTree_stationary_eq
        (isStochasticMatrix_perturbed hP hQ (Set.Ioo_subset_Icc_self hε))
        (isIrreducible_perturbed_of_aggMatrixNoT hP hQ D hnoT hIrrΓ hε)
        (hstat_ε ε hε) (hprob_ε ε hε) v.1]
      have hsc_ne : scale ε ≠ 0 := (hscale_pos ε hε).ne'; dsimp only [R₁, R₂]
      rw [show num + ((Pε ε).treeWeightSum v.1 - scale ε * num) / scale ε =
          (Pε ε).treeWeightSum v.1 / scale ε by field_simp [hsc_ne]; ring,
        show den + ((∑ x : S, (Pε ε).treeWeightSum x) - scale ε * den) / scale ε =
          (∑ x : S, (Pε ε).treeWeightSum x) / scale ε by field_simp [hsc_ne]; ring,
        div_div_div_cancel_right₀ hsc_ne]
  rw [← hratio]
  exact ((by simpa using tendsto_const_nhds.add hR₁ : Tendsto (fun ε ↦ num + R₁ ε) _ (𝓝 num)).div
    (by simpa using tendsto_const_nhds.add hR₂ : Tendsto (fun ε ↦ den + R₂ ε) _ (𝓝 den))
    hden_pos.ne').congr' heq

end PolynomialExpansionAndLimit

attribute [nolint defsWithUnderscore] classIdx exitVertices MinimalExitArb
  instFintypeMinimalExitArb MinimalExitArb.exitVertex MinimalExitArb.restrictNonRoot
  MinimalExitArb.restrictRoot MinimalExitArb.classMap MinimalExitArb.exitTarget
  NonRootArbData assembleArbFunAux assembleArbFun minimalExitArbEquiv aggMatrixNoT
  leadingArbCoeff

end Papers.arxiv_2503_05137
