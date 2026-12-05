module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Blake Dvarishkis, Josephine Reynes, Lucas
   J. Rusnak, "Oriented hypergraphs and generalizing the Harary-Sachs theorem to integer
   matrices", arXiv:2506.12271, https://arxiv.org/abs/2506.12271. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_12271.TotalMinorPoly

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.GroupTheory.Perm.Sign

/-!
# Edge-Monic Contributors and the Cancellation Theorem

Formalizes Section 2.2 (`OHMonic.tex`, lines 328–398) of `arXiv:2506.12271` under standard Lean
axioms: Lemma `\label{l:TECEM}`, fixed-point-free sign-reversing swap involutions and Theorem
`\label{t:contcancel}`, and Total-Minor Polynomial Theorem v2.

## Main declarations

- `Contributor.tailClass`, `Contributor.headClass`, `Contributor.forall_isEdgeMonic_tailClass_iff`,
  `Contributor.forall_isEdgeMonic_headClass_iff`.
- `ReducedContributor.tailClass`, `ReducedContributor.headClass`,
  `ReducedContributor.forall_isEdgeMonic_tailClass_iff`,
  `ReducedContributor.forall_isEdgeMonic_headClass_iff`.
- `ZeroLoadedReduced.tailClass`, `ZeroLoadedReduced.forall_isEdgeMonic_tailClass_iff`,
  `ZeroLoadedReduced.isNonzero_of_tailEquiv`.
- `Contributor.swapTailSteps`, `Contributor.swapHeadSteps`, `ReducedContributor.swapTailSteps`,
  `ReducedContributor.swapHeadSteps`, `ZeroLoadedReduced.swapTailSteps`.
- `Contributor.sum_csgn_eq_zero_of_nonEdgeMonic_tailClass`,
  `Contributor.sum_csgn_eq_zero_of_nonEdgeMonic_headClass`,
  `ReducedContributor.sum_csgn_eq_zero_of_nonEdgeMonic_tailClass`,
  `ReducedContributor.sum_csgn_eq_zero_of_nonEdgeMonic_headClass`,
  `ZeroLoadedReduced.sum_csgn_eq_zero_of_nonEdgeMonic_tailClass`,
  `ZeroLoadedReduced.sum_csgn_eq_zero_of_nonEdgeMonic_nonzero_tailClass`.
- `ReducedContributor.sum_csgn_not_isEdgeMonic_eq_zero`, `sum_csgn_edgeMonic_eq_sum_csgn`,
  `totalMinorPoly_eq_sum_edgeMonic`, `ZeroLoadedReduced.sum_csgn_nonzero_not_isEdgeMonic_eq_zero`,
  `totalMinorPoly_eq_sum_zeroLoaded_edgeMonic`.

## Source correspondence

Corresponds to `OHMonic.tex` (`arXiv:2506.12271`), Section 2.2:
- `\label{l:TECEM}` (`OHMonic.tex` lines 333–336): `Contributor.forall_isEdgeMonic_tailClass_iff`,
  `Contributor.forall_isEdgeMonic_headClass_iff`,
  `ReducedContributor.forall_isEdgeMonic_tailClass_iff`,
  `ReducedContributor.forall_isEdgeMonic_headClass_iff`,
  `ZeroLoadedReduced.forall_isEdgeMonic_tailClass_iff`.
- `\label{t:contcancel}` (`OHMonic.tex` lines 343–358): `Contributor.swapTailSteps`,
  `Contributor.swapHeadSteps`, `ReducedContributor.swapTailSteps`,
  `ReducedContributor.swapHeadSteps`, `ZeroLoadedReduced.swapTailSteps`, and all six
  `sum_csgn_eq_zero_of_nonEdgeMonic_*` cancellation theorems.
- `\label{t:Main2}` (`OHMonic.tex` lines 364–398): `totalMinorPoly_eq_sum_edgeMonic`,
  `totalMinorPoly_eq_sum_zeroLoaded_edgeMonic`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2506_12271
open scoped Finset
variable {V E I : Type*}

/-! ### Equivalence Relations, Classes, and Lemma `l:TECEM` -/

private theorem isEdgeMonic_of_headEquiv_aux {V α β E I : Type*}
    {G : SignedIncidenceHypergraph V E I}
    {s₁ s₂ : α → G.P1Map} {e₁ e₂ : α ≃ β}
    (h : ∀ w, (s₁ (e₁.symm w)).headInc = (s₂ (e₂.symm w)).headInc)
    (hs₁ : Function.Injective fun v ↦ (s₁ v).edge) :
    Function.Injective fun v ↦ (s₂ v).edge := fun v₁ v₂ heq ↦ by
  have h1 : (s₁ (e₁.symm (e₂ v₁))).edge = (s₁ (e₁.symm (e₂ v₂))).edge := by
    simp only [SignedIncidenceHypergraph.P1Map.edge_eq_attach_headInc, h (e₂ v₁), h (e₂ v₂),
      e₂.symm_apply_apply]
    exact (s₂ v₁).edge_eq_attach_headInc.symm.trans (heq.trans (s₂ v₂).edge_eq_attach_headInc)
  exact e₂.injective (e₁.symm.injective (hs₁ h1))

private theorem class_eq_of_equiv {α : Type*} {R : α → α → Prop} {cls : α → Finset α}
    (hmem : ∀ a b, b ∈ cls a ↔ R a b) (hsymm : ∀ {a b}, R a b → R b a)
    (htrans : ∀ {a b c}, R a b → R b c → R a c) {a b : α} (h : R a b) : cls a = cls b := by
  ext x; simp only [hmem]; exact ⟨fun h' ↦ htrans (hsymm h) h', fun h' ↦ htrans h h'⟩

private theorem forall_in_class_aux {α : Type*} {R : α → α → Prop} {Q : α → Prop}
    {cls : α → Finset α} (hmem : ∀ a b, b ∈ cls a ↔ R a b) (hrefl : ∀ a, R a a)
    (hsymm : ∀ {a b}, R a b → R b a) (htrans : ∀ {a b c}, R a b → R b c → R a c)
    (hinv : ∀ {a b}, R a b → Q a → Q b) (c₀ : α) : (∀ c ∈ cls c₀, Q c) ↔ ∃ c ∈ cls c₀, Q c :=
  ⟨fun h ↦ ⟨c₀, (hmem _ _).mpr (hrefl c₀), h c₀ ((hmem _ _).mpr (hrefl c₀))⟩,
    fun ⟨_, h1, hq⟩ _ h2 ↦ hinv (htrans (hsymm ((hmem _ _).mp h1)) ((hmem _ _).mp h2)) hq⟩

namespace Contributor
section Equiv
variable {G : SignedIncidenceHypergraph V E I}
/-- Reflexivity of `Contributor.TailEquiv`. -/
@[refl] theorem tailEquiv_refl (c : Contributor G) : c.TailEquiv c := fun _ ↦ rfl
/-- Symmetry of `Contributor.TailEquiv`. -/
@[symm] theorem tailEquiv_symm {c₁ c₂ : Contributor G} (h : c₁.TailEquiv c₂) :
    c₂.TailEquiv c₁ := fun v ↦ (h v).symm
/-- Transitivity of `Contributor.TailEquiv`. -/
@[trans] theorem tailEquiv_trans {c₁ c₂ c₃ : Contributor G} (h₁ : c₁.TailEquiv c₂)
    (h₂ : c₂.TailEquiv c₃) : c₁.TailEquiv c₃ := fun v ↦ (h₁ v).trans (h₂ v)
/-- Reflexivity of `Contributor.HeadEquiv`. -/
@[refl] theorem headEquiv_refl (c : Contributor G) : c.HeadEquiv c := fun _ ↦ rfl
/-- Symmetry of `Contributor.HeadEquiv`. -/
@[symm] theorem headEquiv_symm {c₁ c₂ : Contributor G} (h : c₁.HeadEquiv c₂) :
    c₂.HeadEquiv c₁ := fun w ↦ (h w).symm
/-- Transitivity of `Contributor.HeadEquiv`. -/
@[trans] theorem headEquiv_trans {c₁ c₂ c₃ : Contributor G} (h₁ : c₁.HeadEquiv c₂)
    (h₂ : c₂.HeadEquiv c₃) : c₁.HeadEquiv c₃ := fun w ↦ (h₁ w).trans (h₂ w)
/-- Edge-monicness is invariant along tail-equivalence classes of contributors. -/
theorem isEdgeMonic_of_tailEquiv {c₁ c₂ : Contributor G} (h : c₁.TailEquiv c₂)
    (hc₁ : c₁.IsEdgeMonic) : c₂.IsEdgeMonic := fun v₁ v₂ heq ↦
  hc₁ (by simpa only [SignedIncidenceHypergraph.P1Map.edge_def, h v₁, h v₂] using heq)
/-- Tail-equivalent contributors share the same `IsEdgeMonic` truth value. -/
theorem isEdgeMonic_iff_of_tailEquiv {c₁ c₂ : Contributor G} (h : c₁.TailEquiv c₂) :
    c₁.IsEdgeMonic ↔ c₂.IsEdgeMonic :=
  ⟨isEdgeMonic_of_tailEquiv h, isEdgeMonic_of_tailEquiv (tailEquiv_symm h)⟩
/-- Edge-monicness is invariant along head-equivalence classes of contributors. -/
theorem isEdgeMonic_of_headEquiv {c₁ c₂ : Contributor G} (h : c₁.HeadEquiv c₂)
    (hc₁ : c₁.IsEdgeMonic) : c₂.IsEdgeMonic :=
  isEdgeMonic_of_headEquiv_aux (e₁ := c₁.perm) (e₂ := c₂.perm) h hc₁
/-- Head-equivalent contributors share the same `IsEdgeMonic` truth value. -/
theorem isEdgeMonic_iff_of_headEquiv {c₁ c₂ : Contributor G} (h : c₁.HeadEquiv c₂) :
    c₁.IsEdgeMonic ↔ c₂.IsEdgeMonic :=
  ⟨isEdgeMonic_of_headEquiv h, isEdgeMonic_of_headEquiv (headEquiv_symm h)⟩
end Equiv

section Classes
variable [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq E] [DecidableEq I]
  {G : SignedIncidenceHypergraph V E I}
/-- Tail-equivalence class of `c : Contributor G`. -/
@[expose] noncomputable def tailClass (c : Contributor G) : Finset (Contributor G) :=
  Finset.univ.filter c.TailEquiv
theorem tailClass_def (c : Contributor G) : c.tailClass = Finset.univ.filter c.TailEquiv := rfl
@[simp, grind =] theorem mem_tailClass (c c' : Contributor G) :
    c' ∈ c.tailClass ↔ c.TailEquiv c' := by simp [tailClass_def]
/-- Head-equivalence class of `c : Contributor G`. -/
@[expose] noncomputable def headClass (c : Contributor G) : Finset (Contributor G) :=
  Finset.univ.filter c.HeadEquiv
theorem headClass_def (c : Contributor G) : c.headClass = Finset.univ.filter c.HeadEquiv := rfl
@[simp, grind =] theorem mem_headClass (c c' : Contributor G) :
    c' ∈ c.headClass ↔ c.HeadEquiv c' := by simp [headClass_def]
/-- Every member of `c₀.tailClass` is edge-monic iff at least one member is. -/
theorem forall_isEdgeMonic_tailClass_iff (c₀ : Contributor G) :
    (∀ c ∈ c₀.tailClass, c.IsEdgeMonic) ↔ (∃ c ∈ c₀.tailClass, c.IsEdgeMonic) :=
  forall_in_class_aux mem_tailClass tailEquiv_refl tailEquiv_symm tailEquiv_trans
    isEdgeMonic_of_tailEquiv c₀
/-- Every member of `c₀.headClass` is edge-monic iff at least one member is. -/
theorem forall_isEdgeMonic_headClass_iff (c₀ : Contributor G) :
    (∀ c ∈ c₀.headClass, c.IsEdgeMonic) ↔ (∃ c ∈ c₀.headClass, c.IsEdgeMonic) :=
  forall_in_class_aux mem_headClass headEquiv_refl headEquiv_symm headEquiv_trans
    isEdgeMonic_of_headEquiv c₀
end Classes
end Contributor

namespace ReducedContributor
section Equiv
variable [DecidableEq V] {G : SignedIncidenceHypergraph V E I} {S : MinorSpec V}
/-- Reflexivity of `ReducedContributor.TailEquiv`. -/
@[refl] theorem tailEquiv_refl (c : ReducedContributor G S) : c.TailEquiv c := fun _ ↦ rfl
/-- Symmetry of `ReducedContributor.TailEquiv`. -/
@[symm] theorem tailEquiv_symm {c₁ c₂ : ReducedContributor G S} (h : c₁.TailEquiv c₂) :
    c₂.TailEquiv c₁ := fun v ↦ (h v).symm
/-- Transitivity of `ReducedContributor.TailEquiv`. -/
@[trans] theorem tailEquiv_trans {c₁ c₂ c₃ : ReducedContributor G S} (h₁ : c₁.TailEquiv c₂)
    (h₂ : c₂.TailEquiv c₃) : c₁.TailEquiv c₃ := fun v ↦ (h₁ v).trans (h₂ v)
/-- Reflexivity of `ReducedContributor.HeadEquiv`. -/
@[refl] theorem headEquiv_refl (c : ReducedContributor G S) : c.HeadEquiv c := fun _ ↦ rfl
/-- Symmetry of `ReducedContributor.HeadEquiv`. -/
@[symm] theorem headEquiv_symm {c₁ c₂ : ReducedContributor G S} (h : c₁.HeadEquiv c₂) :
    c₂.HeadEquiv c₁ := fun w ↦ (h w).symm
/-- Transitivity of `ReducedContributor.HeadEquiv`. -/
@[trans] theorem headEquiv_trans {c₁ c₂ c₃ : ReducedContributor G S} (h₁ : c₁.HeadEquiv c₂)
    (h₂ : c₂.HeadEquiv c₃) : c₁.HeadEquiv c₃ := fun w ↦ (h₁ w).trans (h₂ w)
/-- Edge-monicness is invariant along tail-equivalence classes of reduced contributors. -/
theorem isEdgeMonic_of_tailEquiv {c₁ c₂ : ReducedContributor G S} (h : c₁.TailEquiv c₂)
    (hc₁ : c₁.IsEdgeMonic) : c₂.IsEdgeMonic := fun v₁ v₂ heq ↦
  hc₁ (by simpa only [SignedIncidenceHypergraph.P1Map.edge_def, h v₁, h v₂] using heq)
/-- Tail-equivalent reduced contributors share the same `IsEdgeMonic` truth value. -/
theorem isEdgeMonic_iff_of_tailEquiv {c₁ c₂ : ReducedContributor G S} (h : c₁.TailEquiv c₂) :
    c₁.IsEdgeMonic ↔ c₂.IsEdgeMonic :=
  ⟨isEdgeMonic_of_tailEquiv h, isEdgeMonic_of_tailEquiv (tailEquiv_symm h)⟩
/-- Edge-monicness is invariant along head-equivalence classes of reduced contributors. -/
theorem isEdgeMonic_of_headEquiv {c₁ c₂ : ReducedContributor G S} (h : c₁.HeadEquiv c₂)
    (hc₁ : c₁.IsEdgeMonic) : c₂.IsEdgeMonic :=
  isEdgeMonic_of_headEquiv_aux (e₁ := c₁.headEquiv) (e₂ := c₂.headEquiv) h hc₁
/-- Head-equivalent reduced contributors share the same `IsEdgeMonic` truth value. -/
theorem isEdgeMonic_iff_of_headEquiv {c₁ c₂ : ReducedContributor G S} (h : c₁.HeadEquiv c₂) :
    c₁.IsEdgeMonic ↔ c₂.IsEdgeMonic :=
  ⟨isEdgeMonic_of_headEquiv h, isEdgeMonic_of_headEquiv (headEquiv_symm h)⟩
end Equiv

section Classes
variable [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq E] [DecidableEq I]
  {G : SignedIncidenceHypergraph V E I} {S : MinorSpec V}
/-- Tail-equivalence class of `c : ReducedContributor G S`. -/
@[expose] noncomputable def tailClass (c : ReducedContributor G S) :
    Finset (ReducedContributor G S) := Finset.univ.filter c.TailEquiv
theorem tailClass_def (c : ReducedContributor G S) :
    c.tailClass = Finset.univ.filter c.TailEquiv := rfl
@[simp, grind =] theorem mem_tailClass (c c' : ReducedContributor G S) :
    c' ∈ c.tailClass ↔ c.TailEquiv c' := by simp [tailClass_def]
/-- Tail-equivalent reduced contributors have equal `tailClass`es. -/
theorem tailClass_eq_of_tailEquiv {c₁ c₂ : ReducedContributor G S} (h : c₁.TailEquiv c₂) :
    c₁.tailClass = c₂.tailClass :=
  class_eq_of_equiv mem_tailClass tailEquiv_symm tailEquiv_trans h
/-- Head-equivalence class of `c : ReducedContributor G S`. -/
@[expose] noncomputable def headClass (c : ReducedContributor G S) :
    Finset (ReducedContributor G S) := Finset.univ.filter c.HeadEquiv
theorem headClass_def (c : ReducedContributor G S) :
    c.headClass = Finset.univ.filter c.HeadEquiv := rfl
@[simp, grind =] theorem mem_headClass (c c' : ReducedContributor G S) :
    c' ∈ c.headClass ↔ c.HeadEquiv c' := by simp [headClass_def]
/-- Every member of `c₀.tailClass` is edge-monic iff at least one member is. -/
theorem forall_isEdgeMonic_tailClass_iff (c₀ : ReducedContributor G S) :
    (∀ c ∈ c₀.tailClass, c.IsEdgeMonic) ↔ (∃ c ∈ c₀.tailClass, c.IsEdgeMonic) :=
  forall_in_class_aux mem_tailClass tailEquiv_refl tailEquiv_symm tailEquiv_trans
    isEdgeMonic_of_tailEquiv c₀
/-- Every member of `c₀.headClass` is edge-monic iff at least one member is. -/
theorem forall_isEdgeMonic_headClass_iff (c₀ : ReducedContributor G S) :
    (∀ c ∈ c₀.headClass, c.IsEdgeMonic) ↔ (∃ c ∈ c₀.headClass, c.IsEdgeMonic) :=
  forall_in_class_aux mem_headClass headEquiv_refl headEquiv_symm headEquiv_trans
    isEdgeMonic_of_headEquiv c₀
end Classes
end ReducedContributor

namespace ZeroLoadedReduced
section Equiv
variable [DecidableEq V] {G : SignedIncidenceHypergraph V E I} {S : MinorSpec V}
/-- Reflexivity of `ZeroLoadedReduced.TailEquiv`. -/
@[refl] theorem tailEquiv_refl (c : ZeroLoadedReduced G S) : c.TailEquiv c :=
  c.toReduced.tailEquiv_refl
/-- Symmetry of `ZeroLoadedReduced.TailEquiv`. -/
@[symm] theorem tailEquiv_symm {c₁ c₂ : ZeroLoadedReduced G S} (h : c₁.TailEquiv c₂) :
    c₂.TailEquiv c₁ := ReducedContributor.tailEquiv_symm h
/-- Transitivity of `ZeroLoadedReduced.TailEquiv`. -/
@[trans] theorem tailEquiv_trans {c₁ c₂ c₃ : ZeroLoadedReduced G S} (h₁ : c₁.TailEquiv c₂)
    (h₂ : c₂.TailEquiv c₃) : c₁.TailEquiv c₃ := ReducedContributor.tailEquiv_trans h₁ h₂

/-- `TailEquiv` preserves `IsNonzero` on `ZeroLoadedReduced G S`. -/
theorem isNonzero_of_tailEquiv {c₁ c₂ : ZeroLoadedReduced G S} (h : c₁.TailEquiv c₂)
    (hc₁ : c₁.IsNonzero) : c₂.IsNonzero := by
  rw [isNonzero_iff_exists_inl] at hc₁ ⊢; intro v; obtain ⟨i, _, hi, _⟩ := hc₁ v
  have ht : (c₂.toReduced.step v).tailInc = Sum.inl i := (h v).symm.trans hi
  cases hh : (c₂.toReduced.step v).headInc with
  | inl j => exact ⟨i, j, ht, rfl⟩
  | inr x => rcases x with ⟨_, _, _⟩
             have ha := (c₂.toReduced.step v).attach_eq; rw [ht, hh] at ha; simp at ha

/-- Edge-monicness is invariant along tail-equivalence classes of zero-loaded contributors. -/
theorem isEdgeMonic_of_tailEquiv {c₁ c₂ : ZeroLoadedReduced G S} (h : c₁.TailEquiv c₂)
    (hc₁ : c₁.IsEdgeMonic) : c₂.IsEdgeMonic := ReducedContributor.isEdgeMonic_of_tailEquiv h hc₁
/-- Edge-monicness is invariant along head-equivalence classes of zero-loaded contributors. -/
theorem isEdgeMonic_of_headEquiv {c₁ c₂ : ZeroLoadedReduced G S} (h : c₁.HeadEquiv c₂)
    (hc₁ : c₁.IsEdgeMonic) : c₂.IsEdgeMonic := ReducedContributor.isEdgeMonic_of_headEquiv h hc₁
end Equiv

section Classes
variable [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq E] [DecidableEq I]
  {G : SignedIncidenceHypergraph V E I} {S : MinorSpec V}
/-- Tail-equivalence class of `c : ZeroLoadedReduced G S`. -/
@[expose] noncomputable def tailClass (c : ZeroLoadedReduced G S) :
    Finset (ZeroLoadedReduced G S) := Finset.univ.filter c.TailEquiv
theorem tailClass_def (c : ZeroLoadedReduced G S) :
    c.tailClass = Finset.univ.filter c.TailEquiv := rfl
@[simp, grind =] theorem mem_tailClass (c c' : ZeroLoadedReduced G S) :
    c' ∈ c.tailClass ↔ c.TailEquiv c' := by simp [tailClass_def]
/-- Tail-equivalent zero-loaded contributors have equal `tailClass`es. -/
theorem tailClass_eq_of_tailEquiv {c₁ c₂ : ZeroLoadedReduced G S} (h : c₁.TailEquiv c₂) :
    c₁.tailClass = c₂.tailClass :=
  class_eq_of_equiv mem_tailClass tailEquiv_symm tailEquiv_trans h
/-- Every member of `c₀.tailClass` is edge-monic iff at least one member is. -/
theorem forall_isEdgeMonic_tailClass_iff (c₀ : ZeroLoadedReduced G S) :
    (∀ c ∈ c₀.tailClass, c.IsEdgeMonic) ↔ (∃ c ∈ c₀.tailClass, c.IsEdgeMonic) :=
  forall_in_class_aux mem_tailClass tailEquiv_refl tailEquiv_symm tailEquiv_trans
    isEdgeMonic_of_tailEquiv c₀
end Classes
end ZeroLoadedReduced

/-! ### Cycle-Count Parity Under Transpositions -/

section CycleParity
variable [Fintype V] [DecidableEq V]
/-- Right multiplication by a transposition flips `(-1) ^ evenCycleCount π`. -/
theorem neg_one_pow_evenCycleCount_mul_swap (π : Equiv.Perm V) {a b : V} (hab : a ≠ b) :
    (-1 : ℤ) ^ evenCycleCount (π * Equiv.swap a b) = -((-1 : ℤ) ^ evenCycleCount π) := by
  rw [neg_one_pow_evenCycleCount, neg_one_pow_evenCycleCount, Equiv.Perm.sign_mul,
    Equiv.Perm.sign_swap hab]; simp
/-- Left multiplication by a transposition flips `(-1) ^ evenCycleCount π`. -/
theorem neg_one_pow_evenCycleCount_swap_mul (π : Equiv.Perm V) {a b : V} (hab : a ≠ b) :
    (-1 : ℤ) ^ evenCycleCount (Equiv.swap a b * π) = -((-1 : ℤ) ^ evenCycleCount π) := by
  rw [neg_one_pow_evenCycleCount, neg_one_pow_evenCycleCount, Equiv.Perm.sign_mul,
    Equiv.Perm.sign_swap hab]; simp
/-- Right multiplication by a transposition merging two fixed points increases `evenCycleCount`
by `1`. -/
theorem evenCycleCount_mul_swap_of_fix (π : Equiv.Perm V) {a b : V} (hab : a ≠ b)
    (ha : π a = a) (hb : π b = b) :
    evenCycleCount (π * Equiv.swap a b) = evenCycleCount π + 1 := by
  have hdisj : π.Disjoint (Equiv.swap a b) := fun x ↦
    if hxa : x = a then Or.inl (hxa ▸ ha) else if hxb : x = b then Or.inl (hxb ▸ hb)
    else Or.inr (Equiv.swap_apply_of_ne_of_ne hxa hxb)
  rw [evenCycleCount_mul_of_disjoint hdisj]; congr 1
  rw [evenCycleCount_def, (Equiv.Perm.isCycle_swap hab).cycleFactorsFinset_eq_singleton,
    Finset.filter_singleton, Equiv.Perm.card_support_swap hab, ite_eq_left (by decide),
    Finset.card_singleton]
end CycleParity

/-! ### Sign-Reversing Swap Involutions -/

private def swapStep {G : SignedIncidenceHypergraph V E I} (m₁ m₂ : G.P1Map)
    (h : m₁.edge = m₂.edge) : G.P1Map :=
  ⟨m₁.tailInc, m₂.headInc, m₁.edge_def.symm.trans (h.trans m₂.edge_eq_attach_headInc)⟩

private def swapStepAt {G : SignedIncidenceHypergraph V E I} {α : Type*} [DecidableEq α]
    (step : α → G.P1Map) (v₁ v₂ : α) (h : (step v₁).edge = (step v₂).edge) (v : α) : G.P1Map :=
  if v = v₁ then swapStep (step v₁) (step v₂) h
  else if v = v₂ then swapStep (step v₂) (step v₁) h.symm else step v

@[simp] private theorem swapStepAt_tailInc {G : SignedIncidenceHypergraph V E I} {α : Type*}
    [DecidableEq α] (step : α → G.P1Map) (v₁ v₂ : α) (h : (step v₁).edge = (step v₂).edge)
    (v : α) : (swapStepAt step v₁ v₂ h v).tailInc = (step v).tailInc := by
  dsimp only [swapStepAt]; split_ifs with h1 h2 <;> [rw [h1]; rw [h2]; skip] <;> rfl

@[simp] private theorem swapStepAt_headInc {G : SignedIncidenceHypergraph V E I} {α : Type*}
    [DecidableEq α] (step : α → G.P1Map) (v₁ v₂ : α) (h : (step v₁).edge = (step v₂).edge)
    (v : α) : (swapStepAt step v₁ v₂ h v).headInc = (step (Equiv.swap v₁ v₂ v)).headInc := by
  dsimp only [swapStepAt]; split_ifs with h1 h2
  · rw [h1, Equiv.swap_apply_left]; rfl
  · rw [h2, Equiv.swap_apply_right]; rfl
  · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

private theorem prod_stepSign_swapStepAt {α : Type*} [Fintype α] [DecidableEq α]
    {G : SignedIncidenceHypergraph V E I} (step : α → G.P1Map) (v₁ v₂ : α)
    (hedge : (step v₁).edge = (step v₂).edge) :
    (∏ v : α, ((swapStepAt step v₁ v₂ hedge v).stepSign : ℤ)) =
      ∏ v : α, ((step v).stepSign : ℤ) := by
  simp only [SignedIncidenceHypergraph.P1Map.coe_stepSign, swapStepAt_tailInc, swapStepAt_headInc]
  simp_rw [← neg_mul, Finset.prod_mul_distrib]
  congr 1; exact Equiv.prod_comp (Equiv.swap v₁ v₂) fun v ↦ (G.sign (step v).headInc : ℤ)

private theorem equiv_trans_swap_symm {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (w₁ w₂ : β) :
    (Equiv.swap (e.symm w₁) (e.symm w₂)).trans e = e.trans (Equiv.swap w₁ w₂) := by
  ext x; dsimp only [Equiv.trans_apply]
  by_cases h1 : x = e.symm w₁; · subst h1; simp
  · by_cases h2 : x = e.symm w₂; · subst h2; simp
    · simp [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne
        (fun h ↦ h1 (e.eq_symm_apply.mpr h)) (fun h ↦ h2 (e.eq_symm_apply.mpr h))]

private theorem swap_symm_swap_symm {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e₁ e₂ : α ≃ β) (w₁ w₂ : β) (he : e₂ = e₁.trans (Equiv.swap w₁ w₂)) (v : α) :
    Equiv.swap (e₁.symm w₁) (e₁.symm w₂) (Equiv.swap (e₂.symm w₁) (e₂.symm w₂) v) = v := by
  subst he; simp [Equiv.swap_comm]

namespace Contributor
variable [DecidableEq V] {G : SignedIncidenceHypergraph V E I}
section TailSwap
variable (v₁ v₂ : V) (c : Contributor G) (hedge : (c.step v₁).edge = (c.step v₂).edge)
/-- Swaps `headInc` of `c : Contributor G` at `v₁` and `v₂` sharing the same hyperedge. -/
def swapTailSteps : Contributor G where
  step := swapStepAt c.step v₁ v₂ hedge
  tail_port v := by
    simp only [SignedIncidenceHypergraph.P1Map.tailVertex_def,
      swapStepAt_tailInc]; exact c.tail_port v
  bijective_head := by
    convert c.perm.bijective.comp (Equiv.swap v₁ v₂).bijective using 1
    funext v; rw [SignedIncidenceHypergraph.P1Map.headVertex_def, swapStepAt_headInc]; rfl
@[simp, grind =] theorem swapTailSteps_tailInc (v : V) :
    ((c.swapTailSteps v₁ v₂ hedge).step v).tailInc = (c.step v).tailInc :=
  swapStepAt_tailInc c.step v₁ v₂ hedge v
@[simp, grind =] theorem swapTailSteps_headInc (v : V) :
    ((c.swapTailSteps v₁ v₂ hedge).step v).headInc = (c.step (Equiv.swap v₁ v₂ v)).headInc :=
  swapStepAt_headInc c.step v₁ v₂ hedge v
/-- `swapTailSteps` stays inside the same tail-equivalence class. -/
theorem tailEquiv_swapTailSteps : c.TailEquiv (c.swapTailSteps v₁ v₂ hedge) :=
  fun v ↦ (swapTailSteps_tailInc v₁ v₂ c hedge v).symm
@[simp, grind =] theorem swapTailSteps_perm :
    (c.swapTailSteps v₁ v₂ hedge).perm = c.perm * Equiv.swap v₁ v₂ := by
  ext v; simp [perm_apply, SignedIncidenceHypergraph.P1Map.headVertex_def]
@[simp, grind =] theorem swapTailSteps_swapTailSteps (hedge' :
    ((c.swapTailSteps v₁ v₂ hedge).step v₁).edge = ((c.swapTailSteps v₁ v₂ hedge).step v₂).edge) :
    (c.swapTailSteps v₁ v₂ hedge).swapTailSteps v₁ v₂ hedge' = c := by
  apply Contributor.ext; funext v; apply SignedIncidenceHypergraph.P1Map.ext <;> simp
end TailSwap
/-- `swapTailSteps` has no fixed points when `v₁ ≠ v₂`. -/
theorem swapTailSteps_ne {v₁ v₂ : V} (hne : v₁ ≠ v₂) (c : Contributor G)
    (hedge : (c.step v₁).edge = (c.step v₂).edge) : c.swapTailSteps v₁ v₂ hedge ≠ c := fun h ↦
  hne (c.perm.injective (by
    simpa [Equiv.Perm.mul_apply] using (congrArg (fun x ↦ x.perm v₁) h).symm))
/-- `swapTailSteps` reverses `csgn` when `v₁ ≠ v₂`. -/
@[grind =] theorem csgn_swapTailSteps [Fintype V] [DecidableEq I] {v₁ v₂ : V}
    (hne : v₁ ≠ v₂) (c : Contributor G) (hedge : (c.step v₁).edge = (c.step v₂).edge) :
    (c.swapTailSteps v₁ v₂ hedge).csgn = -c.csgn := by
  rw [csgn_eq_perm_sign_mul_prod, csgn_eq_perm_sign_mul_prod, swapTailSteps_perm,
    Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hne]
  change _ * ∏ v : V, ((swapStepAt c.step v₁ v₂ hedge v).stepSign : ℤ) = _
  rw [prod_stepSign_swapStepAt]; simp

section HeadSwap
variable (w₁ w₂ : V) (c : Contributor G)
  (hedge : (c.step (c.perm.symm w₁)).edge = (c.step (c.perm.symm w₂)).edge)
/-- Swaps `tailInc` at the preimages of `w₁` and `w₂` in `Contributor G`. -/
@[expose] noncomputable def swapHeadSteps : Contributor G :=
  c.swapTailSteps (c.perm.symm w₁) (c.perm.symm w₂) hedge
theorem swapHeadSteps_def :
    c.swapHeadSteps w₁ w₂ hedge = c.swapTailSteps (c.perm.symm w₁) (c.perm.symm w₂) hedge := rfl
@[simp, grind =] theorem swapHeadSteps_perm :
    (c.swapHeadSteps w₁ w₂ hedge).perm = Equiv.swap w₁ w₂ * c.perm := by
  rw [swapHeadSteps_def, swapTailSteps_perm]
  exact Equiv.Perm.ext fun x ↦ Equiv.congr_fun (equiv_trans_swap_symm c.perm w₁ w₂) x
/-- Inverse permutation of `swapHeadSteps`. -/
@[grind =] theorem swapHeadSteps_perm_symm :
    (c.swapHeadSteps w₁ w₂ hedge).perm.symm = c.perm.symm * Equiv.swap w₁ w₂ := by
  ext w; rw [Equiv.symm_apply_eq, Equiv.Perm.mul_apply, swapHeadSteps_perm,
    Equiv.Perm.mul_apply, c.perm.apply_symm_apply, Equiv.swap_apply_self]
/-- `swapHeadSteps` stays inside the same head-equivalence class. -/
theorem headEquiv_swapHeadSteps : c.HeadEquiv (c.swapHeadSteps w₁ w₂ hedge) := fun w ↦ by
  rw [swapHeadSteps_perm_symm, Equiv.Perm.mul_apply, swapHeadSteps_def, swapTailSteps_headInc]
  congr 2; apply c.perm.injective
  simpa using (Equiv.congr_fun (equiv_trans_swap_symm c.perm w₁ w₂)
    (c.perm.symm (Equiv.swap w₁ w₂ w))).symm
@[simp, grind =] theorem swapHeadSteps_swapHeadSteps (hedge' :
    ((c.swapHeadSteps w₁ w₂ hedge).step ((c.swapHeadSteps w₁ w₂ hedge).perm.symm w₁)).edge =
    ((c.swapHeadSteps w₁ w₂ hedge).step ((c.swapHeadSteps w₁ w₂ hedge).perm.symm w₂)).edge) :
    (c.swapHeadSteps w₁ w₂ hedge).swapHeadSteps w₁ w₂ hedge' = c := by
  have hp := swapHeadSteps_perm w₁ w₂ c hedge; rw [swapHeadSteps_def] at hp
  apply Contributor.ext; funext v; apply SignedIncidenceHypergraph.P1Map.ext
  · simp only [swapHeadSteps_def, swapTailSteps_tailInc]
  · rw [swapHeadSteps_def, swapTailSteps_headInc, swapHeadSteps_def, swapTailSteps_headInc,
      swap_symm_swap_symm c.perm _ w₁ w₂ hp]
end HeadSwap
/-- `swapHeadSteps` has no fixed points when `w₁ ≠ w₂`. -/
theorem swapHeadSteps_ne {w₁ w₂ : V} (hne : w₁ ≠ w₂) (c : Contributor G)
    (hedge : (c.step (c.perm.symm w₁)).edge = (c.step (c.perm.symm w₂)).edge) :
    c.swapHeadSteps w₁ w₂ hedge ≠ c := swapTailSteps_ne (c.perm.symm.injective.ne hne) c hedge
/-- `swapHeadSteps` reverses `csgn` when `w₁ ≠ w₂`. -/
@[grind =] theorem csgn_swapHeadSteps [Fintype V] [DecidableEq I] {w₁ w₂ : V}
    (hne : w₁ ≠ w₂) (c : Contributor G)
    (hedge : (c.step (c.perm.symm w₁)).edge = (c.step (c.perm.symm w₂)).edge) :
    (c.swapHeadSteps w₁ w₂ hedge).csgn = -c.csgn :=
  csgn_swapTailSteps (c.perm.symm.injective.ne hne) c hedge
end Contributor

namespace ReducedContributor
variable [DecidableEq V] {G : SignedIncidenceHypergraph V E I} {S : MinorSpec V}
section TailSwap
variable (v₁ v₂ : {v : V // v ∉ S.rowSet}) (c : ReducedContributor G S)
  (hedge : (c.step v₁).edge = (c.step v₂).edge)
/-- Swaps `headInc` of `c : ReducedContributor G S` at `v₁` and `v₂`. -/
def swapTailSteps : ReducedContributor G S where
  step := swapStepAt c.step v₁ v₂ hedge
  tail_port v := by
    simp only [SignedIncidenceHypergraph.P1Map.tailVertex_def,
      swapStepAt_tailInc]; exact c.tail_port v
  head_notMem v := by
    rw [SignedIncidenceHypergraph.P1Map.headVertex_def, swapStepAt_headInc]; exact c.head_notMem _
  bijective_head := by
    convert c.headEquiv.bijective.comp (Equiv.swap v₁ v₂).bijective using 1
    funext v; ext; simp [headEquiv_apply, SignedIncidenceHypergraph.P1Map.headVertex_def]
@[simp, grind =] theorem swapTailSteps_tailInc (v : {v : V // v ∉ S.rowSet}) :
    ((c.swapTailSteps v₁ v₂ hedge).step v).tailInc = (c.step v).tailInc :=
  swapStepAt_tailInc c.step v₁ v₂ hedge v
@[simp, grind =] theorem swapTailSteps_headInc (v : {v : V // v ∉ S.rowSet}) :
    ((c.swapTailSteps v₁ v₂ hedge).step v).headInc = (c.step (Equiv.swap v₁ v₂ v)).headInc :=
  swapStepAt_headInc c.step v₁ v₂ hedge v
/-- `swapTailSteps` stays inside the same reduced tail-equivalence class. -/
theorem tailEquiv_swapTailSteps : c.TailEquiv (c.swapTailSteps v₁ v₂ hedge) :=
  fun v ↦ (swapTailSteps_tailInc v₁ v₂ c hedge v).symm
@[simp, grind =] theorem swapTailSteps_headEquiv :
    (c.swapTailSteps v₁ v₂ hedge).headEquiv = (Equiv.swap v₁ v₂).trans c.headEquiv := by
  ext v; simp [headEquiv_apply, SignedIncidenceHypergraph.P1Map.headVertex_def]
@[simp, grind =] theorem swapTailSteps_unreducedPerm :
    (c.swapTailSteps v₁ v₂ hedge).unreducedPerm = c.unreducedPerm * Equiv.swap v₁.1 v₂.1 := by
  ext v; rw [Equiv.Perm.mul_apply]
  by_cases hv : v ∈ S.rowSet
  · rw [Equiv.swap_apply_of_ne_of_ne (fun h : v = v₁.1 ↦ v₁.2 (h ▸ hv))
        (fun h : v = v₂.1 ↦ v₂.2 (h ▸ hv)),
      unreducedPerm_apply_of_mem _ hv, unreducedPerm_apply_of_mem _ hv]
  · have hsub : (Equiv.swap v₁ v₂ ⟨v, hv⟩).1 = Equiv.swap v₁.1 v₂.1 v := by
      simp only [Equiv.swap_apply_def, Subtype.ext_iff]; split_ifs <;> rfl
    have hnot : Equiv.swap v₁.1 v₂.1 v ∉ S.rowSet := hsub ▸ (Equiv.swap v₁ v₂ ⟨v, hv⟩).2
    rw [unreducedPerm_apply_of_notMem _ hv, unreducedPerm_apply_of_notMem _ hnot,
      ← headEquiv_apply, swapTailSteps_headEquiv, Equiv.trans_apply, headEquiv_apply,
      show Equiv.swap v₁ v₂ ⟨v, hv⟩ = ⟨Equiv.swap v₁.1 v₂.1 v, hnot⟩ from Subtype.ext hsub]
@[simp, grind =] theorem swapTailSteps_swapTailSteps (hedge' :
    ((c.swapTailSteps v₁ v₂ hedge).step v₁).edge = ((c.swapTailSteps v₁ v₂ hedge).step v₂).edge) :
    (c.swapTailSteps v₁ v₂ hedge).swapTailSteps v₁ v₂ hedge' = c := by
  apply ReducedContributor.ext; funext v; apply SignedIncidenceHypergraph.P1Map.ext <;> simp
end TailSwap
/-- `swapTailSteps` has no fixed points on `ReducedContributor G S` when `v₁ ≠ v₂`. -/
theorem swapTailSteps_ne {v₁ v₂ : {v : V // v ∉ S.rowSet}} (hne : v₁ ≠ v₂)
    (c : ReducedContributor G S) (hedge : (c.step v₁).edge = (c.step v₂).edge) :
    c.swapTailSteps v₁ v₂ hedge ≠ c := fun h ↦
  hne (Subtype.ext (c.unreducedPerm.injective (by
    simpa [Equiv.Perm.mul_apply] using (congrArg (fun x ↦ x.unreducedPerm v₁.1) h).symm)))
@[simp, grind =] theorem csgn_swapTailSteps [Fintype V] [DecidableEq I]
    {v₁ v₂ : {v : V // v ∉ S.rowSet}} (hne : v₁ ≠ v₂) (c : ReducedContributor G S)
    (hedge : (c.step v₁).edge = (c.step v₂).edge) :
    (c.swapTailSteps v₁ v₂ hedge).csgn = -c.csgn := by
  rw [csgn_eq_perm_sign_mul_prod, csgn_eq_perm_sign_mul_prod, swapTailSteps_unreducedPerm,
    Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (Subtype.coe_ne_coe.mpr hne)]
  change _ * ∏ v : {v : V // v ∉ S.rowSet}, ((swapStepAt c.step v₁ v₂ hedge v).stepSign : ℤ) = _
  rw [prod_stepSign_swapStepAt]; simp

section HeadSwap
variable (w₁ w₂ : {w : V // w ∉ S.colSet}) (c : ReducedContributor G S)
  (hedge : (c.step (c.headEquiv.symm w₁)).edge = (c.step (c.headEquiv.symm w₂)).edge)
/-- Swaps `tailInc` at the preimages of `w₁` and `w₂` in `ReducedContributor G S`. -/
@[expose] noncomputable def swapHeadSteps : ReducedContributor G S :=
  c.swapTailSteps (c.headEquiv.symm w₁) (c.headEquiv.symm w₂) hedge
theorem swapHeadSteps_def : c.swapHeadSteps w₁ w₂ hedge =
    c.swapTailSteps (c.headEquiv.symm w₁) (c.headEquiv.symm w₂) hedge := rfl
@[simp, grind =] theorem swapHeadSteps_headEquiv :
    (c.swapHeadSteps w₁ w₂ hedge).headEquiv = c.headEquiv.trans (Equiv.swap w₁ w₂) := by
  rw [swapHeadSteps_def, swapTailSteps_headEquiv, equiv_trans_swap_symm]
/-- Inverse active head bijection of `swapHeadSteps`. -/
@[grind =] theorem swapHeadSteps_headEquiv_symm :
    (c.swapHeadSteps w₁ w₂ hedge).headEquiv.symm = (Equiv.swap w₁ w₂).trans c.headEquiv.symm :=
  by rw [swapHeadSteps_headEquiv]; rfl
/-- `swapHeadSteps` stays inside the same reduced head-equivalence class. -/
theorem headEquiv_swapHeadSteps : c.HeadEquiv (c.swapHeadSteps w₁ w₂ hedge) := fun w ↦ by
  rw [swapHeadSteps_headEquiv_symm, Equiv.trans_apply, swapHeadSteps_def, swapTailSteps_headInc]
  congr 2; apply c.headEquiv.injective
  simpa using (Equiv.congr_fun (equiv_trans_swap_symm c.headEquiv w₁ w₂)
    (c.headEquiv.symm (Equiv.swap w₁ w₂ w))).symm
@[simp, grind =] theorem swapHeadSteps_swapHeadSteps (hedge' :
    ((c.swapHeadSteps w₁ w₂ hedge).step ((c.swapHeadSteps w₁ w₂ hedge).headEquiv.symm w₁)).edge =
    ((c.swapHeadSteps w₁ w₂ hedge).step
      ((c.swapHeadSteps w₁ w₂ hedge).headEquiv.symm w₂)).edge) :
    (c.swapHeadSteps w₁ w₂ hedge).swapHeadSteps w₁ w₂ hedge' = c := by
  apply ReducedContributor.ext; funext v; apply SignedIncidenceHypergraph.P1Map.ext <;>
    simp [swapHeadSteps_def, Equiv.swap_comm]
end HeadSwap
/-- `swapHeadSteps` has no fixed points on `ReducedContributor G S` when `w₁ ≠ w₂`. -/
theorem swapHeadSteps_ne {w₁ w₂ : {w : V // w ∉ S.colSet}} (hne : w₁ ≠ w₂)
    (c : ReducedContributor G S)
    (hedge : (c.step (c.headEquiv.symm w₁)).edge = (c.step (c.headEquiv.symm w₂)).edge) :
    c.swapHeadSteps w₁ w₂ hedge ≠ c :=
  swapTailSteps_ne (c.headEquiv.symm.injective.ne hne) c hedge
@[simp, grind =] theorem csgn_swapHeadSteps [Fintype V] [DecidableEq I]
    {w₁ w₂ : {w : V // w ∉ S.colSet}} (hne : w₁ ≠ w₂) (c : ReducedContributor G S)
    (hedge : (c.step (c.headEquiv.symm w₁)).edge = (c.step (c.headEquiv.symm w₂)).edge) :
    (c.swapHeadSteps w₁ w₂ hedge).csgn = -c.csgn :=
  csgn_swapTailSteps (c.headEquiv.symm.injective.ne hne) c hedge
end ReducedContributor

namespace ZeroLoadedReduced
variable [DecidableEq V] {G : SignedIncidenceHypergraph V E I} {S : MinorSpec V}
section TailSwap
variable (v₁ v₂ : {v : V // v ∉ S.rowSet}) (c : ZeroLoadedReduced G S)
  (hedge : (c.toReduced.step v₁).edge = (c.toReduced.step v₂).edge)
/-- Swaps `headInc` of `c : ZeroLoadedReduced G S` at `v₁` and `v₂`. -/
@[expose] def swapTailSteps : ZeroLoadedReduced G S := ⟨c.toReduced.swapTailSteps v₁ v₂ hedge⟩
theorem swapTailSteps_def :
    c.swapTailSteps v₁ v₂ hedge = ⟨c.toReduced.swapTailSteps v₁ v₂ hedge⟩ := rfl
/-- `swapTailSteps` stays inside the same zero-loaded tail-equivalence class. -/
theorem tailEquiv_swapTailSteps : c.TailEquiv (c.swapTailSteps v₁ v₂ hedge) :=
  ReducedContributor.tailEquiv_swapTailSteps v₁ v₂ c.toReduced hedge
@[simp, grind =] theorem swapTailSteps_swapTailSteps (hedge' :
    ((c.swapTailSteps v₁ v₂ hedge).toReduced.step v₁).edge =
    ((c.swapTailSteps v₁ v₂ hedge).toReduced.step v₂).edge) :
    (c.swapTailSteps v₁ v₂ hedge).swapTailSteps v₁ v₂ hedge' = c :=
  ZeroLoadedReduced.ext (ReducedContributor.swapTailSteps_swapTailSteps v₁ v₂ c.toReduced hedge
    (by simpa [swapTailSteps_def] using hedge'))
end TailSwap
/-- `swapTailSteps` preserves `IsNonzero` on `ZeroLoadedReduced G S`. -/
theorem isNonzero_swapTailSteps (v₁ v₂ : {v : V // v ∉ S.rowSet}) {c : ZeroLoadedReduced G S}
    (hedge : (c.toReduced.step v₁).edge = (c.toReduced.step v₂).edge) (hc : c.IsNonzero) :
    (c.swapTailSteps v₁ v₂ hedge).IsNonzero :=
  isNonzero_of_tailEquiv (c.tailEquiv_swapTailSteps v₁ v₂ hedge) hc
/-- `swapTailSteps` has no fixed points on `ZeroLoadedReduced G S` when `v₁ ≠ v₂`. -/
theorem swapTailSteps_ne {v₁ v₂ : {v : V // v ∉ S.rowSet}} (hne : v₁ ≠ v₂)
    (c : ZeroLoadedReduced G S)
    (hedge : (c.toReduced.step v₁).edge = (c.toReduced.step v₂).edge) :
    c.swapTailSteps v₁ v₂ hedge ≠ c := fun h ↦
  ReducedContributor.swapTailSteps_ne hne c.toReduced hedge (congrArg toReduced h)
@[simp, grind =] theorem csgn_swapTailSteps [Fintype V] [DecidableEq I]
    {v₁ v₂ : {v : V // v ∉ S.rowSet}} (hne : v₁ ≠ v₂) (c : ZeroLoadedReduced G S)
    (hedge : (c.toReduced.step v₁).edge = (c.toReduced.step v₂).edge) :
    (c.swapTailSteps v₁ v₂ hedge).csgn = -c.csgn := by
  simpa only [csgn_def, swapTailSteps_def] using ReducedContributor.csgn_swapTailSteps hne _ _
end ZeroLoadedReduced

/-! ### Cancellation Theorem `t:contcancel` -/

private theorem sum_equivClass_aux {α C E : Type*} (cls : C → Finset C) (R : C → C → Prop)
    (hmem : ∀ c₁ c₂, c₂ ∈ cls c₁ ↔ R c₁ c₂) (htrans : ∀ {a b c}, R a b → R b c → R a c)
    (c₀ : C) (edge : C → α → E) (csgn : C → ℤ)
    (step : ∀ c, ∀ a₁ a₂ : α, edge c a₁ = edge c a₂ → C)
    (hstepR : ∀ c a₁ a₂ h, R c (step c a₁ a₂ h))
    (hinv : ∀ c a₁ a₂ h h', step (step c a₁ a₂ h) a₁ a₂ h' = c)
    (hneg : ∀ c a₁ a₂ h, a₁ ≠ a₂ → csgn (step c a₁ a₂ h) = -csgn c)
    (heq : ∀ c, R c₀ c → ∀ a, edge c a = edge c₀ a) (hnot : ¬ Function.Injective (edge c₀)) :
    ∑ c ∈ cls c₀, csgn c = 0 := by
  rw [Function.Injective] at hnot; push Not at hnot; obtain ⟨a₁, a₂, hedge₀, hne⟩ := hnot
  have hstep : ∀ c ∈ cls c₀, edge c a₁ = edge c a₂ := fun c hc ↦
    (heq c ((hmem _ _).mp hc) a₁).trans (hedge₀.trans (heq c ((hmem _ _).mp hc) a₂).symm)
  have hm : ∀ (c) (hc : c ∈ cls c₀), step c a₁ a₂ (hstep c hc) ∈ cls c₀ := fun c hc ↦
    (hmem _ _).mpr (htrans ((hmem _ _).mp hc) (hstepR c a₁ a₂ _))
  have hsum : ∑ c ∈ cls c₀, csgn c = ∑ c ∈ cls c₀, (-csgn c) := Finset.sum_bij'
    (fun c hc ↦ step c a₁ a₂ (hstep c hc)) (fun c hc ↦ step c a₁ a₂ (hstep c hc)) hm hm
    (fun c _ ↦ hinv c a₁ a₂ _ _) (fun c _ ↦ hinv c a₁ a₂ _ _)
    (fun c _ ↦ by rw [hneg c a₁ a₂ _ hne, neg_neg])
  rw [Finset.sum_neg_distrib] at hsum; omega

private theorem sum_tailClass_aux {α C : Type*} {G : SignedIncidenceHypergraph V E I}
    (cls : C → Finset C) (R : C → C → Prop) (hmem : ∀ c₁ c₂, c₂ ∈ cls c₁ ↔ R c₁ c₂)
    (htrans : ∀ {a b c}, R a b → R b c → R a c) (stepMap : C → α → G.P1Map) (csgn : C → ℤ)
    (swap : ∀ c a₁ a₂, (stepMap c a₁).edge = (stepMap c a₂).edge → C)
    (hswapR : ∀ c a₁ a₂ h, R c (swap c a₁ a₂ h))
    (hinv : ∀ c a₁ a₂ h h', swap (swap c a₁ a₂ h) a₁ a₂ h' = c)
    (hneg : ∀ c a₁ a₂ h, a₁ ≠ a₂ → csgn (swap c a₁ a₂ h) = -csgn c)
    (htail : ∀ {c₁ c₂}, R c₁ c₂ → ∀ v, (stepMap c₁ v).tailInc = (stepMap c₂ v).tailInc)
    (c₀ : C) (hnot : ¬ Function.Injective fun v ↦ (stepMap c₀ v).edge) :
    ∑ c ∈ cls c₀, csgn c = 0 :=
  sum_equivClass_aux cls R hmem htrans c₀ (fun c v ↦ (stepMap c v).edge) csgn swap hswapR hinv
    hneg (fun _ h v ↦ by simp only [SignedIncidenceHypergraph.P1Map.edge_def, ← htail h v]) hnot

section Cancellation
variable [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq E] [DecidableEq I]
  {G : SignedIncidenceHypergraph V E I} {S : MinorSpec V}

/-- Non-edge-monic tail-equivalence classes sum to `0` under `csgn` (unreduced). -/
theorem Contributor.sum_csgn_eq_zero_of_nonEdgeMonic_tailClass {c₀ : Contributor G}
    (hnot : ¬ c₀.IsEdgeMonic) : ∑ c ∈ c₀.tailClass, c.csgn = 0 :=
  sum_tailClass_aux tailClass TailEquiv mem_tailClass tailEquiv_trans Contributor.step csgn
    (fun c ↦ c.swapTailSteps) (fun c ↦ c.tailEquiv_swapTailSteps)
    (fun _ _ _ _ _ ↦ swapTailSteps_swapTailSteps _ _ _ _ _)
    (fun c _ _ _ hne ↦ csgn_swapTailSteps hne c _) (fun h ↦ h) c₀ hnot

/-- Non-edge-monic head-equivalence classes sum to `0` under `csgn` (unreduced). -/
theorem Contributor.sum_csgn_eq_zero_of_nonEdgeMonic_headClass {c₀ : Contributor G}
    (hnot : ¬ c₀.IsEdgeMonic) : ∑ c ∈ c₀.headClass, c.csgn = 0 :=
  sum_equivClass_aux headClass HeadEquiv mem_headClass headEquiv_trans c₀
    (fun c w ↦ (c.step (c.perm.symm w)).edge) csgn (fun c ↦ c.swapHeadSteps)
    (fun c ↦ c.headEquiv_swapHeadSteps) (fun _ _ _ _ _ ↦ swapHeadSteps_swapHeadSteps _ _ _ _ _)
    (fun c _ _ _ hne ↦ csgn_swapHeadSteps hne c _)
    (fun _ h w ↦ by simp only [SignedIncidenceHypergraph.P1Map.edge_eq_attach_headInc, h w])
    fun hinj ↦ hnot fun v₁ v₂ heq ↦ c₀.perm.injective (hinj (by simpa using heq))

/-- Non-edge-monic tail-equivalence classes sum to `0` under `csgn` (reduced). -/
theorem ReducedContributor.sum_csgn_eq_zero_of_nonEdgeMonic_tailClass
    {c₀ : ReducedContributor G S} (hnot : ¬ c₀.IsEdgeMonic) : ∑ c ∈ c₀.tailClass, c.csgn = 0 :=
  sum_tailClass_aux tailClass TailEquiv mem_tailClass tailEquiv_trans ReducedContributor.step csgn
    (fun c ↦ c.swapTailSteps) (fun c ↦ c.tailEquiv_swapTailSteps)
    (fun _ _ _ _ _ ↦ swapTailSteps_swapTailSteps _ _ _ _ _)
    (fun c _ _ _ hne ↦ csgn_swapTailSteps hne c _) (fun h ↦ h) c₀ hnot

/-- Non-edge-monic head-equivalence classes sum to `0` under `csgn` (reduced). -/
theorem ReducedContributor.sum_csgn_eq_zero_of_nonEdgeMonic_headClass
    {c₀ : ReducedContributor G S} (hnot : ¬ c₀.IsEdgeMonic) : ∑ c ∈ c₀.headClass, c.csgn = 0 :=
  sum_equivClass_aux headClass HeadEquiv mem_headClass headEquiv_trans c₀
    (fun c w ↦ (c.step (c.headEquiv.symm w)).edge) csgn (fun c ↦ c.swapHeadSteps)
    (fun c ↦ c.headEquiv_swapHeadSteps) (fun _ _ _ _ _ ↦ swapHeadSteps_swapHeadSteps _ _ _ _ _)
    (fun c _ _ _ hne ↦ csgn_swapHeadSteps hne c _)
    (fun _ h w ↦ by simp only [SignedIncidenceHypergraph.P1Map.edge_eq_attach_headInc, h w])
    fun hinj ↦ hnot fun v₁ v₂ heq ↦ c₀.headEquiv.injective (hinj (by simpa using heq))

/-- Non-edge-monic tail-equivalence classes sum to `0` under `csgn` (zero-loaded). -/
theorem ZeroLoadedReduced.sum_csgn_eq_zero_of_nonEdgeMonic_tailClass
    {c₀ : ZeroLoadedReduced G S} (hnot : ¬ c₀.IsEdgeMonic) : ∑ c ∈ c₀.tailClass, c.csgn = 0 :=
  sum_tailClass_aux tailClass TailEquiv mem_tailClass tailEquiv_trans (fun c ↦ c.toReduced.step)
    csgn (fun c ↦ c.swapTailSteps) (fun c ↦ c.tailEquiv_swapTailSteps)
    (fun _ _ _ _ _ ↦ swapTailSteps_swapTailSteps _ _ _ _ _)
    (fun c _ _ _ hne ↦ csgn_swapTailSteps hne c _) (fun h ↦ h) c₀ hnot

/-- Nonzero members of a non-edge-monic zero-loaded tail-equivalence class sum to `0` under
`csgn`. -/
theorem ZeroLoadedReduced.sum_csgn_eq_zero_of_nonEdgeMonic_nonzero_tailClass
    {c₀ : ZeroLoadedReduced G S} (hnot : ¬ c₀.IsEdgeMonic) :
    ∑ c ∈ c₀.tailClass.filter IsNonzero, c.csgn = 0 := by
  by_cases hnz : c₀.IsNonzero
  · rw [Finset.filter_true_of_mem fun c hc ↦
      isNonzero_of_tailEquiv ((mem_tailClass _ _).mp hc) hnz]
    exact sum_csgn_eq_zero_of_nonEdgeMonic_tailClass hnot
  · rw [Finset.filter_false_of_mem fun c hc hcz ↦
      hnz (isNonzero_of_tailEquiv (tailEquiv_symm ((mem_tailClass _ _).mp hc)) hcz),
      Finset.sum_empty]
end Cancellation

/-! ### Total-Minor Polynomial Theorem v2 (`t:Main2`) -/

private theorem sum_eq_zero_of_partition {α : Type*} (s : Finset α) (cl : α → Finset α)
    (f : α → ℤ) (hself : ∀ a ∈ s, a ∈ cl a) (hsub : ∀ a ∈ s, ∀ b ∈ cl a, b ∈ s)
    (heq : ∀ a ∈ s, ∀ b ∈ s, (∃ x, x ∈ cl a ∧ x ∈ cl b) → cl a = cl b)
    (hzero : ∀ a ∈ s, ∑ b ∈ cl a, f b = 0) : ∑ a ∈ s, f a = 0 := by
  classical
  have hbi : (s.image cl).biUnion id = s := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_image, id_eq]
    exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, hx⟩ ↦ hsub a ha x hx, fun hx ↦ ⟨cl x, ⟨x, hx, rfl⟩, hself x hx⟩⟩
  have hdisj : ((s.image cl : Finset (Finset α)) : Set (Finset α)).PairwiseDisjoint id := by
    intro A hA B hB hne
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hA)
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hB)
    exact Finset.disjoint_left.mpr fun x hxa hxb ↦ hne (heq a ha b hb ⟨x, hxa, hxb⟩)
  rw [← hbi, Finset.sum_biUnion hdisj]
  exact Finset.sum_eq_zero fun A hA ↦ let ⟨a, ha, h⟩ := Finset.mem_image.mp hA; h ▸ hzero a ha

section Main2
variable [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq E] [DecidableEq I]

/-- Grouping non-edge-monic reduced contributors into tail-equivalence classes yields `0`. -/
theorem ReducedContributor.sum_csgn_not_isEdgeMonic_eq_zero (G : SignedIncidenceHypergraph V E I)
    (S : MinorSpec V) : (∑ c : ReducedContributor G S with ¬ c.IsEdgeMonic, c.csgn) = 0 :=
  sum_eq_zero_of_partition
    (Finset.univ.filter fun c : ReducedContributor G S ↦ ¬ c.IsEdgeMonic) tailClass csgn
    (fun c _ ↦ (mem_tailClass _ _).mpr c.tailEquiv_refl)
    (fun _ hc _ hc' ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hm ↦
      (Finset.mem_filter.mp hc).2
        (isEdgeMonic_of_tailEquiv (tailEquiv_symm ((mem_tailClass _ _).mp hc')) hm)⟩)
    (fun _ _ _ _ ⟨_, hc₁, hc₂⟩ ↦ tailClass_eq_of_tailEquiv (tailEquiv_trans
      ((mem_tailClass _ _).mp hc₁) (tailEquiv_symm ((mem_tailClass _ _).mp hc₂))))
    (fun _ hc ↦ sum_csgn_eq_zero_of_nonEdgeMonic_tailClass (Finset.mem_filter.mp hc).2)

/-- The edge-monic `csgn` sum equals the full reduced-contributor `csgn` sum for every `S`. -/
theorem sum_csgn_edgeMonic_eq_sum_csgn (G : SignedIncidenceHypergraph V E I) (S : MinorSpec V) :
    (∑ c : ReducedContributor G S with c.IsEdgeMonic, c.csgn) =
      ∑ c : ReducedContributor G S, c.csgn := by
  have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun c : ReducedContributor G S ↦ c.IsEdgeMonic) (fun c ↦ c.csgn)
  rwa [ReducedContributor.sum_csgn_not_isEdgeMonic_eq_zero G S, add_zero] at hpart

/-- **Total-Minor Polynomial Theorem (edge-monic reduced form)**: `det(X - L_G)` sums `c.csgn`
solely over edge-monic reduced contributors in `ReducedContributor G S`. -/
theorem totalMinorPoly_eq_sum_edgeMonic [Fintype E] (G : SignedIncidenceHypergraph V E I) :
    totalMinorPoly G.laplacian = ∑ S : MinorSpec V,
      MvPolynomial.C (∑ c : ReducedContributor G S with c.IsEdgeMonic, c.csgn) *
        ∏ p ∈ S.pairs, MvPolynomial.X p := by
  rw [totalMinorPoly_eq_sum_reducedContributors]
  exact Finset.sum_congr rfl fun S _ ↦ by rw [sum_csgn_edgeMonic_eq_sum_csgn]

/-- Grouping nonzero non-edge-monic zero-loaded contributors into tail classes yields `0`. -/
theorem ZeroLoadedReduced.sum_csgn_nonzero_not_isEdgeMonic_eq_zero
    (G : SignedIncidenceHypergraph V E I) (S : MinorSpec V) :
    (∑ c : ZeroLoadedReduced G S with c.IsNonzero ∧ ¬ c.IsEdgeMonic, c.csgn) = 0 :=
  sum_eq_zero_of_partition
    (Finset.univ.filter fun c : ZeroLoadedReduced G S ↦ c.IsNonzero ∧ ¬ c.IsEdgeMonic)
    (fun c ↦ c.tailClass.filter IsNonzero) csgn
    (fun c hc ↦ Finset.mem_filter.mpr ⟨(mem_tailClass _ _).mpr c.tailEquiv_refl,
      (Finset.mem_filter.mp hc).2.1⟩)
    (fun _ hc _ hc' ↦ by
      rw [Finset.mem_filter, mem_tailClass] at hc'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc'.2, fun hm ↦
        (Finset.mem_filter.mp hc).2.2 (isEdgeMonic_of_tailEquiv (tailEquiv_symm hc'.1) hm)⟩)
    (fun _ _ _ _ ⟨_, hc₁, hc₂⟩ ↦ by
      rw [Finset.mem_filter, mem_tailClass] at hc₁ hc₂
      rw [tailClass_eq_of_tailEquiv (tailEquiv_trans hc₁.1 (tailEquiv_symm hc₂.1))])
    (fun _ hc ↦
      sum_csgn_eq_zero_of_nonEdgeMonic_nonzero_tailClass (Finset.mem_filter.mp hc).2.2)

/-- **Total-Minor Polynomial Theorem (edge-monic zero-loaded form)**: `det(X - L_G)` sums
`c.csgn` over nonzero edge-monic reduced contributors in `zeroLoading G`. -/
theorem totalMinorPoly_eq_sum_zeroLoaded_edgeMonic [Fintype E] (G : SignedIncidenceHypergraph V E I)
    :
    totalMinorPoly G.laplacian = ∑ S : MinorSpec V,
      MvPolynomial.C (∑ c : {c : ZeroLoadedReduced G S // c.IsNonzero ∧ c.1.IsEdgeMonic},
        c.1.csgn) * ∏ p ∈ S.pairs, MvPolynomial.X p := by
  rw [totalMinorPoly_eq_sum_edgeMonic]; refine Finset.sum_congr rfl fun S _ ↦ ?_; congr 2; symm
  exact Finset.sum_bij (fun c _ ↦ nonzeroReducedEquiv G S ⟨c.1, c.2.1⟩)
    (fun c _ ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (nonzeroReducedEquiv_isEdgeMonic G S ⟨c.1, c.2.1⟩).mpr c.2.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext (congrArg
      (fun x : {x : ZeroLoadedReduced G S // x.IsNonzero} ↦ x.1)
      ((nonzeroReducedEquiv G S).injective h)))
    (fun c hc ↦ ⟨⟨_, ((nonzeroReducedEquiv G S).symm c).2, (nonzeroReducedEquiv_isEdgeMonic G S
        _).mp (by simpa using (Finset.mem_filter.mp hc).2)⟩,
      Finset.mem_univ _, (nonzeroReducedEquiv G S).apply_symm_apply c⟩)
    (fun c _ ↦ (ZeroLoadedReduced.csgn_nonzeroReducedEquiv G S ⟨c.1, c.2.1⟩).symm)
end Main2

end Papers.arxiv_2506_12271
