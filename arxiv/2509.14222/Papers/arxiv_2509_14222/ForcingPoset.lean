module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juvenal Murwanashyaka,
   "Friedman's $\mathsf{WD}$ is not parameter-free sequential", arXiv:2509.14222,
   https://arxiv.org/abs/2509.14222. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Forcing.Basic
public import Papers.arxiv_2509_14222.Theories

import Mathlib.Data.Finset.Card
import Mathlib.Logic.Equiv.List

/-!
# Universe `V^\star`, Family `\mathcal{X}`, and the Forcing Partial Order `\mathbb{P}`

This module formalizes the underlying universe $V^\star = \{\mathsf{c}_k \mid k \in \mathbb{Z}\}$
(`VStar`), the family $\mathcal{X}$ of subsets of $V^\star$ having finite symmetric difference
with $X_0 = \{\mathsf{c}_k \mid k \ge 0\}$ (`XFamily`), the bijection criterion for modeling
$\mathsf{WD} + \mathsf{EXT} + \mathsf{BU} + \mathsf{BI}$ (`firstBasicLemma`), the forcing
partial order $\mathbb{P}$ (`ForcingCond`) ordered by extension (`τ ≤ σ` iff `σ` restricts `τ`),
and the countable dense families $\mathcal{T}$ (`tFamily`) and $\mathcal{S}$ (`sFamily`)
ensuring that any generic filter produces a bijection $V^\star \simeq \mathcal{X}$
(`secondBasicLemma_bijection`).

## Main declarations

- `Papers.arxiv_2509_14222.VStar`, `Papers.arxiv_2509_14222.c`,
  `Papers.arxiv_2509_14222.xZero`: the countable universe indexed by `ℤ` and the base set of
  nonnegative indices.
- `Papers.arxiv_2509_14222.IsInXFamily`, `Papers.arxiv_2509_14222.XFamily`: subsets of
  `VStar` finitely differing from `xZero`, closed under adjunction, deletion, union, and
  intersection, and countable (`countable_xFamily`).
- `Papers.arxiv_2509_14222.memStar`, `Papers.arxiv_2509_14222.firstBasicLemma`: any bijection
  `VStar → XFamily` yields a model of `wdExtBuBiTheory`.
- `Papers.arxiv_2509_14222.ForcingCond`, `Papers.arxiv_2509_14222.ForcingCond.extendSingle`:
  conditions in $\mathbb{P}$ and single-point extensions.
- `Papers.arxiv_2509_14222.tSet`, `tFamily`, `sSet`, `sFamily`,
  `Papers.arxiv_2509_14222.secondBasicLemma_countable_dense`,
  `Papers.arxiv_2509_14222.unionStarEquiv`,
  `Papers.arxiv_2509_14222.secondBasicLemma_bijection`: density and countability of
  $\mathcal{T}$ and $\mathcal{S}$ and extraction of the generic bijection.
-/

@[expose] public section

namespace Papers.arxiv_2509_14222

open FirstOrder FirstOrder.Language

section UniverseAndFamily

/-- Elements of the forcing model universe `V^\star = {c_k : k ∈ ℤ}`. -/
@[ext]
structure VStar where
  /-- Integer index `k` of the element `c_k`. -/
  idx : ℤ
  deriving DecidableEq

/-- Canonical constant `c_k` in `VStar` indexed by `k : ℤ`. -/
def c (k : ℤ) : VStar := ⟨k⟩

@[simp]
theorem c_idx (k : ℤ) : (c k).idx = k := rfl

@[simp]
theorem c_eta (u : VStar) : c u.idx = u := rfl

@[simp]
theorem c_inj {k l : ℤ} : c k = c l ↔ k = l :=
  ⟨fun h ↦ congrArg VStar.idx h, congrArg c⟩

/-- Canonical bijection `VStar ≃ ℤ`. -/
def vStarEquivInt : VStar ≃ ℤ where
  toFun := VStar.idx
  invFun := c
  left_inv _ := rfl
  right_inv _ := rfl

instance instNonemptyVStar : Nonempty VStar := ⟨c 0⟩

instance instCountableVStar : Countable VStar :=
  Countable.of_equiv ℤ vStarEquivInt.symm

instance instInfiniteVStar : Infinite VStar :=
  Infinite.of_injective c fun _ _ h ↦ c_inj.mp h

/-- The base set `X₀ = {c_k : k ≥ 0}` of nonnegative-index elements. -/
def xZero : Set VStar := {u | 0 ≤ u.idx}

@[simp, grind =]
theorem mem_xZero_iff (u : VStar) : u ∈ xZero ↔ 0 ≤ u.idx := Iff.rfl

/-- `xZero` is infinite. -/
theorem infinite_xZero : xZero.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ c (n : ℤ)) ?_ fun n ↦ ?_
  · intro m n h; simpa using h
  · simp

/-- The complement `xZeroᶜ` is infinite. -/
theorem infinite_compl_xZero : xZeroᶜ.Infinite := by
  refine Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ ↦ c (-((n : ℤ) + 1))) ?_ fun n ↦ ?_
  · intro m n h
    have heq := congrArg VStar.idx h
    dsimp only [c_idx] at heq
    omega
  · simp only [Set.mem_compl_iff, mem_xZero_iff, c_idx]
    omega

/-- Predicate characterizing sets in `\mathcal{X}`: subsets `X ⊆ VStar` whose symmetric
difference with `xZero` is finite. -/
def IsInXFamily (X : Set VStar) : Prop := (symmDiff X xZero).Finite

theorem isInXFamily_def (X : Set VStar) : IsInXFamily X = (symmDiff X xZero).Finite := rfl

/-- Characterization of `IsInXFamily X` via finiteness of `X \ xZero` and `xZero \ X`. -/
theorem isInXFamily_iff {X : Set VStar} :
    IsInXFamily X ↔ (X \ xZero).Finite ∧ (xZero \ X).Finite := by
  rw [isInXFamily_def, Set.symmDiff_def, Set.finite_union]

/-- The family `\mathcal{X}` of subsets of `VStar` differing from `xZero` by finitely many
elements. -/
@[ext]
structure XFamily where
  /-- Underlying subset of `VStar`. -/
  carrier : Set VStar
  /-- Finiteness of the symmetric difference with `xZero`. -/
  isInXFamily : IsInXFamily carrier

instance instSetLikeXFamily : SetLike XFamily VStar where
  coe := XFamily.carrier
  coe_injective _ _ h := XFamily.ext h

@[simp]
theorem mem_mk_xFamily {X : Set VStar} (hX : IsInXFamily X) (u : VStar) :
    u ∈ (⟨X, hX⟩ : XFamily) ↔ u ∈ X :=
  Iff.rfl

@[simp]
theorem coe_mk_xFamily {X : Set VStar} (hX : IsInXFamily X) :
    ((⟨X, hX⟩ : XFamily) : Set VStar) = X :=
  rfl

/-- Base element `xZero` viewed in `XFamily`. -/
def xZeroMem : XFamily :=
  ⟨xZero, by simp [IsInXFamily]⟩

@[simp]
theorem coe_xZeroMem : (xZeroMem : Set VStar) = xZero := rfl

/-- Any two elements of `XFamily` have finite symmetric difference. -/
theorem symmDiff_finite_xFamily (X Y : XFamily) :
    (symmDiff (X : Set VStar) (Y : Set VStar)).Finite := by
  have hsub : symmDiff (X : Set VStar) (Y : Set VStar) ⊆
      symmDiff (X : Set VStar) xZero ∪ symmDiff (Y : Set VStar) xZero := by
    intro u hu
    simp only [Set.mem_symmDiff, Set.mem_union] at hu ⊢
    rcases hu with ⟨hX, hY⟩ | ⟨hY, hX⟩ <;> by_cases h0 : u ∈ xZero <;> simp_all
  exact (X.isInXFamily.union Y.isInXFamily).subset hsub

/-- Any two elements of `XFamily` have finite difference `X \ Y`. -/
theorem sdiff_finite_xFamily (X Y : XFamily) :
    ((X : Set VStar) \ (Y : Set VStar)).Finite :=
  (symmDiff_finite_xFamily X Y).subset fun _ h ↦ Or.inl h

/-- Every element of `XFamily` is infinite. -/
theorem infinite_xFamily (X : XFamily) : (X : Set VStar).Infinite := by
  have hsub : xZero \ (xZero \ (X : Set VStar)) ⊆ (X : Set VStar) := by
    intro u ⟨hu0, hnu⟩
    by_contra huX
    exact hnu ⟨hu0, huX⟩
  exact (infinite_xZero.sdiff (isInXFamily_iff.mp X.isInXFamily).2).mono hsub

/-- Every element of `XFamily` has infinite complement in `VStar`. -/
theorem infinite_compl_xFamily (X : XFamily) : (X : Set VStar)ᶜ.Infinite := by
  have hsub : xZeroᶜ \ ((X : Set VStar) \ xZero) ⊆ (X : Set VStar)ᶜ := by
    intro u ⟨hu0, hnu⟩ huX
    exact hnu ⟨huX, hu0⟩
  exact (infinite_compl_xZero.sdiff (isInXFamily_iff.mp X.isInXFamily).1).mono hsub

/-- Adjunction `insert a X` in `XFamily`. -/
def insertX (a : VStar) (X : XFamily) : XFamily :=
  ⟨insert a (X : Set VStar), by
    rw [isInXFamily_iff]
    refine ⟨?_, ?_⟩
    · have hsub : insert a (X : Set VStar) \ xZero ⊆ insert a ((X : Set VStar) \ xZero) := by
        intro u hu; rcases hu with ⟨rfl | hu, hn⟩ <;> [exact Or.inl rfl; exact Or.inr ⟨hu, hn⟩]
      exact ((isInXFamily_iff.mp X.isInXFamily).1.insert a).subset hsub
    · exact (isInXFamily_iff.mp X.isInXFamily).2.subset
        (Set.sdiff_subset_sdiff_right (Set.subset_insert a _))⟩

@[simp]
theorem coe_insertX (a : VStar) (X : XFamily) :
    (insertX a X : Set VStar) = insert a (X : Set VStar) := rfl

/-- Deletion `X \ {a}` in `XFamily`. -/
def eraseX (X : XFamily) (a : VStar) : XFamily :=
  ⟨(X : Set VStar) \ {a}, by
    rw [isInXFamily_iff]
    refine ⟨?_, ?_⟩
    · exact (isInXFamily_iff.mp X.isInXFamily).1.subset
        (Set.sdiff_subset_sdiff_left Set.sdiff_subset)
    · have hsub : xZero \ ((X : Set VStar) \ {a}) ⊆ insert a (xZero \ (X : Set VStar)) := by
        intro u ⟨hu0, hnu⟩
        by_cases hua : u = a
        · exact Or.inl hua
        · exact Or.inr ⟨hu0, fun huX ↦ hnu ⟨huX, hua⟩⟩
      exact ((isInXFamily_iff.mp X.isInXFamily).2.insert a).subset hsub⟩

@[simp]
theorem coe_eraseX (X : XFamily) (a : VStar) :
    (eraseX X a : Set VStar) = (X : Set VStar) \ {a} := rfl

/-- Binary union `X ∪ Y` in `XFamily`. -/
def unionX (X Y : XFamily) : XFamily :=
  ⟨(X : Set VStar) ∪ (Y : Set VStar), by
    rw [isInXFamily_iff]
    refine ⟨?_, ?_⟩
    · rw [Set.union_sdiff_distrib]
      exact (isInXFamily_iff.mp X.isInXFamily).1.union (isInXFamily_iff.mp Y.isInXFamily).1
    · exact (isInXFamily_iff.mp X.isInXFamily).2.subset
        (Set.sdiff_subset_sdiff_right Set.subset_union_left)⟩

@[simp]
theorem coe_unionX (X Y : XFamily) :
    (unionX X Y : Set VStar) = (X : Set VStar) ∪ (Y : Set VStar) := rfl

/-- Binary intersection `X ∩ Y` in `XFamily`. -/
def interX (X Y : XFamily) : XFamily :=
  ⟨(X : Set VStar) ∩ (Y : Set VStar), by
    rw [isInXFamily_iff]
    refine ⟨?_, ?_⟩
    · exact (isInXFamily_iff.mp X.isInXFamily).1.subset
        (Set.sdiff_subset_sdiff_left Set.inter_subset_left)
    · rw [Set.sdiff_inter]
      exact (isInXFamily_iff.mp X.isInXFamily).2.union (isInXFamily_iff.mp Y.isInXFamily).2⟩

@[simp]
theorem coe_interX (X Y : XFamily) :
    (interX X Y : Set VStar) = (X : Set VStar) ∩ (Y : Set VStar) := rfl

/-- Finite modification `(X \ A) ∪ B` in `XFamily`. -/
def editX (X : XFamily) (A B : Finset VStar) : XFamily :=
  ⟨((X : Set VStar) \ (A : Set VStar)) ∪ (B : Set VStar), by
    rw [isInXFamily_iff]
    refine ⟨?_, ?_⟩
    · rw [Set.union_sdiff_distrib]
      exact ((isInXFamily_iff.mp X.isInXFamily).1.subset
        (Set.sdiff_subset_sdiff_left Set.sdiff_subset)).union (B.finite_toSet.sdiff)
    · have hsub : xZero \ (((X : Set VStar) \ (A : Set VStar)) ∪ (B : Set VStar)) ⊆
          (xZero \ (X : Set VStar)) ∪ (A : Set VStar) := by
        intro u ⟨hu0, hnu⟩
        by_cases huA : u ∈ (A : Set VStar)
        · exact Or.inr huA
        · exact Or.inl ⟨hu0, fun huX ↦ hnu (Or.inl ⟨huX, huA⟩)⟩
      exact ((isInXFamily_iff.mp X.isInXFamily).2.union A.finite_toSet).subset hsub⟩

@[simp]
theorem coe_editX (X : XFamily) (A B : Finset VStar) :
    (editX X A B : Set VStar) = ((X : Set VStar) \ (A : Set VStar)) ∪ (B : Set VStar) := rfl

/-- The family `\mathcal{X}` is countable. -/
instance instCountableXFamily : Countable XFamily := by
  classical
  let f : XFamily → Finset VStar := fun X ↦ X.isInXFamily.toFinset
  refine Function.Injective.countable (f := f) fun X Y hXY ↦ ?_
  have hs : symmDiff (X : Set VStar) xZero = symmDiff (Y : Set VStar) xZero := by
    change symmDiff X.carrier xZero = symmDiff Y.carrier xZero
    rw [← Set.Finite.coe_toFinset X.isInXFamily, ← Set.Finite.coe_toFinset Y.isInXFamily]
    exact congrArg (fun s : Finset VStar ↦ (s : Set VStar)) hXY
  refine SetLike.coe_injective (Set.ext fun u ↦ ?_)
  have hu := Set.ext_iff.mp hs u
  by_cases h0 : u ∈ xZero <;> simp_all [Set.mem_symmDiff]

end UniverseAndFamily

section FirstBasicLemma

/-- Membership relation `u ∈^\star v` induced by a map `star : VStar → XFamily`. -/
def memStar (star : VStar → XFamily) (u v : VStar) : Prop :=
  u ∈ (star v : Set VStar)

@[simp, grind =]
theorem memStar_iff (star : VStar → XFamily) (u v : VStar) :
    memStar star u v ↔ u ∈ (star v : Set VStar) :=
  Iff.rfl

/-- Any bijection `star : VStar → XFamily` turns `(VStar, ∈^\star)` into a model of
`wdExtBuBiTheory`. -/
theorem firstBasicLemma {star : VStar → XFamily} (hbij : Function.Bijective star) :
    @Theory.Model Language.setTheory VStar (relStructure (memStar star)) wdExtBuBiTheory := by
  let _ : Language.setTheory.Structure VStar := relStructure (memStar star)
  rw [model_wdExtBuBiTheory_iff, realize_as2Sentence_iff, realize_dSentence_iff,
    realize_extSentence_iff, realize_buSentence_iff, realize_biSentence_iff]
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x y hxy ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · obtain ⟨z, hz⟩ := hbij.2 (insertX y (star x))
    refine ⟨z, fun u ↦ ?_⟩
    simp [relMap_relStructure, hz, or_comm]
  · obtain ⟨z, hz⟩ := hbij.2 (eraseX (star x) y)
    refine ⟨z, fun u ↦ ?_⟩
    simp [relMap_relStructure, hz]
  · refine hbij.1 (SetLike.coe_injective (Set.ext fun u ↦ ?_))
    simpa [relMap_relStructure] using hxy u
  · obtain ⟨z, hz⟩ := hbij.2 (unionX (star x) (star y))
    refine ⟨z, fun u ↦ ?_⟩
    simp [relMap_relStructure, hz]
  · obtain ⟨z, hz⟩ := hbij.2 (interX (star x) (star y))
    refine ⟨z, fun u ↦ ?_⟩
    simp [relMap_relStructure, hz]

end FirstBasicLemma

section ForcingPartialOrder

/-- Conditions in the forcing partial order $\mathbb{P}$: partial one-to-one maps
`σ : VStar ⇀ XFamily` such that `u ∈ σ(u)` on `dom(σ)`, while `(⋂ σ[dom(σ)]) \ dom(σ)` and
`V^\star \ ⋃ σ[dom(σ)]` are both infinite. -/
@[ext]
structure ForcingCond where
  /-- Partial assignment `VStar → Option XFamily`. -/
  toFun : VStar → Option XFamily
  /-- Injectivity on the domain of definition. -/
  injOn_dom : ∀ ⦃u₁ u₂ : VStar⦄ ⦃X : XFamily⦄,
    toFun u₁ = some X → toFun u₂ = some X → u₁ = u₂
  /-- Self-membership `u ∈ σ(u)` on the domain. -/
  self_mem : ∀ ⦃u : VStar⦄ ⦃X : XFamily⦄, toFun u = some X → u ∈ (X : Set VStar)
  /-- `(⋂ σ[dom(σ)]) \ dom(σ)` is infinite. -/
  infinite_inter_diff_dom :
    ({x : VStar | ∀ ⦃u : VStar⦄ ⦃X : XFamily⦄, toFun u = some X → x ∈ (X : Set VStar)} \
      {u : VStar | (toFun u).isSome}).Infinite
  /-- `V^\star \ ⋃ σ[dom(σ)]` is infinite. -/
  infinite_compl_union :
    ({x : VStar | ∃ (u : VStar) (X : XFamily), toFun u = some X ∧ x ∈ (X : Set VStar)}ᶜ).Infinite

namespace ForcingCond

/-- Domain of definition of a forcing condition `σ`. -/
def dom (σ : ForcingCond) : Set VStar := {u | (σ.toFun u).isSome}

@[simp, grind =]
theorem mem_dom_iff {σ : ForcingCond} {u : VStar} :
    u ∈ σ.dom ↔ ∃ X : XFamily, σ.toFun u = some X := by
  simp [dom, Option.isSome_iff_exists]

/-- Common intersection `⋂ σ[dom(σ)]` of all images of `σ`. -/
def interImages (σ : ForcingCond) : Set VStar :=
  {x | ∀ ⦃u : VStar⦄ ⦃X : XFamily⦄, σ.toFun u = some X → x ∈ (X : Set VStar)}

@[simp, grind =]
theorem mem_interImages_iff {σ : ForcingCond} {x : VStar} :
    x ∈ σ.interImages ↔ ∀ ⦃u : VStar⦄ ⦃X : XFamily⦄, σ.toFun u = some X → x ∈ (X : Set VStar) :=
  Iff.rfl

/-- Union `⋃ σ[dom(σ)]` of all images of `σ`. -/
def unionImages (σ : ForcingCond) : Set VStar :=
  {x | ∃ (u : VStar) (X : XFamily), σ.toFun u = some X ∧ x ∈ (X : Set VStar)}

@[simp, grind =]
theorem mem_unionImages_iff {σ : ForcingCond} {x : VStar} :
    x ∈ σ.unionImages ↔ ∃ (u : VStar) (X : XFamily), σ.toFun u = some X ∧ x ∈ (X : Set VStar) :=
  Iff.rfl

/-- If `σ.dom` is nonempty, `σ.interImages ⊆ σ.unionImages`. -/
theorem interImages_subset_unionImages {σ : ForcingCond} (h : σ.dom.Nonempty) :
    σ.interImages ⊆ σ.unionImages := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨X, hX⟩ := mem_dom_iff.mp hu
  exact fun x hx ↦ ⟨u, X, hX, hx hX⟩

/-- Every element in `σ.dom` lies in `σ.unionImages`. -/
theorem dom_subset_unionImages (σ : ForcingCond) : σ.dom ⊆ σ.unionImages := by
  intro u hu
  obtain ⟨X, hX⟩ := mem_dom_iff.mp hu
  exact ⟨u, X, hX, σ.self_mem hX⟩

/-- `(σ.interImages \ σ.dom)` is infinite. -/
theorem infinite_interImages_sdiff_dom (σ : ForcingCond) :
    (σ.interImages \ σ.dom).Infinite :=
  σ.infinite_inter_diff_dom

/-- `σ.unionImagesᶜ` is infinite. -/
theorem infinite_compl_unionImages (σ : ForcingCond) :
    σ.unionImagesᶜ.Infinite :=
  σ.infinite_compl_union

/-- Forcing order on `ForcingCond`: `τ ≤ σ` iff `τ` extends `σ` (`σ ⊆ τ`). -/
instance instPartialOrderForcingCond : PartialOrder ForcingCond where
  le τ σ := ∀ ⦃u : VStar⦄ ⦃X : XFamily⦄, σ.toFun u = some X → τ.toFun u = some X
  le_refl _ _ _ h := h
  le_trans _ _ _ h₁ h₂ _ _ h := h₁ (h₂ h)
  le_antisymm σ τ hστ hτσ := by
    refine ForcingCond.ext (funext fun u ↦ ?_)
    cases hσ : σ.toFun u with
    | none =>
      cases hτ : τ.toFun u with
      | none => rfl
      | some X => exact absurd (hστ hτ) (by simp [hσ])
    | some X => exact (hτσ hσ).symm

@[grind =]
theorem le_iff {τ σ : ForcingCond} :
    τ ≤ σ ↔ ∀ ⦃u : VStar⦄ ⦃X : XFamily⦄, σ.toFun u = some X → τ.toFun u = some X :=
  Iff.rfl

theorem dom_mono {τ σ : ForcingCond} (hle : τ ≤ σ) : σ.dom ⊆ τ.dom := by
  intro u hu
  obtain ⟨X, hX⟩ := mem_dom_iff.mp hu
  exact mem_dom_iff.mpr ⟨X, hle hX⟩

/-- Top (weakest) condition in `ForcingCond` given by the empty partial map. -/
instance instOrderTopForcingCond : OrderTop ForcingCond where
  top :=
    { toFun := fun _ ↦ none
      injOn_dom := fun _ _ _ h ↦ by simp at h
      self_mem := fun _ _ h ↦ by simp at h
      infinite_inter_diff_dom := by
        have heq :
            ({x : VStar | ∀ ⦃u : VStar⦄ ⦃X : XFamily⦄,
                (none : Option XFamily) = some X → x ∈ (X : Set VStar)} \
              {u : VStar | (none : Option XFamily).isSome}) = Set.univ := by
          ext x; simp
        simpa [heq] using Set.infinite_univ
      infinite_compl_union := by
        have heq :
            ({x : VStar | ∃ (u : VStar) (X : XFamily),
                (none : Option XFamily) = some X ∧ x ∈ (X : Set VStar)}ᶜ) = Set.univ := by
          ext x; simp
        simpa [heq] using Set.infinite_univ }
  le_top _ _ _ h := by simp at h

@[simp]
theorem top_toFun (u : VStar) : (⊤ : ForcingCond).toFun u = none := rfl

instance instNonemptyForcingCond : Nonempty ForcingCond := ⟨⊤⟩

/-- Extends a forcing condition `σ` at a single fresh point `u₀ ∉ σ.dom` with a fresh set
`X₀ : XFamily` satisfying `u₀ ∈ X₀`. -/
noncomputable def extendSingle (σ : ForcingCond) {u₀ : VStar} {X₀ : XFamily}
    (hu₀ : u₀ ∉ σ.dom) (hmem : u₀ ∈ (X₀ : Set VStar))
    (hnot : ∀ v : VStar, σ.toFun v ≠ some X₀) : ForcingCond := by
  classical
  refine
    { toFun := fun v ↦ if v = u₀ then some X₀ else σ.toFun v
      injOn_dom := ?_
      self_mem := ?_
      infinite_inter_diff_dom := ?_
      infinite_compl_union := ?_ }
  · intro v₁ v₂ X h₁ h₂
    by_cases hv₁ : v₁ = u₀ <;> by_cases hv₂ : v₂ = u₀
    · exact hv₁.trans hv₂.symm
    · simp only [hv₁, ↓reduceIte, hv₂, Option.some.injEq] at h₁ h₂
      subst h₁
      exact absurd h₂ (hnot v₂)
    · simp only [hv₁, ↓reduceIte, hv₂, Option.some.injEq] at h₁ h₂
      subst h₂
      exact absurd h₁ (hnot v₁)
    · simp only [hv₁, ↓reduceIte, hv₂] at h₁ h₂
      exact σ.injOn_dom h₁ h₂
  · intro v X hv
    by_cases hvu : v = u₀
    · subst hvu; simp only [↓reduceIte, Option.some.injEq] at hv; exact hv ▸ hmem
    · simp only [hvu, ↓reduceIte] at hv; exact σ.self_mem hv
  · by_cases hdom : σ.dom.Nonempty
    · obtain ⟨v₀, hv₀⟩ := hdom
      obtain ⟨Y₀, hY₀⟩ := mem_dom_iff.mp hv₀
      have hfin : (insert u₀ ((Y₀ : Set VStar) \ (X₀ : Set VStar))).Finite :=
        (sdiff_finite_xFamily Y₀ X₀).insert u₀
      have hsub : (σ.interImages \ σ.dom) \ insert u₀ ((Y₀ : Set VStar) \ (X₀ : Set VStar)) ⊆
          {x : VStar | ∀ ⦃u : VStar⦄ ⦃X : XFamily⦄,
            (if u = u₀ then some X₀ else σ.toFun u) = some X → x ∈ (X : Set VStar)} \
          {u : VStar | (if u = u₀ then some X₀ else σ.toFun u).isSome} := by
        rintro x ⟨⟨hx_inter, hx_ndom⟩, hx_nfin⟩
        refine ⟨fun u X huX ↦ ?_, fun hsome ↦ ?_⟩
        · by_cases hu : u = u₀
          · simp only [hu, ↓reduceIte, Option.some.injEq] at huX
            subst huX
            by_contra hxX₀
            exact hx_nfin (Or.inr ⟨hx_inter hY₀, hxX₀⟩)
          · simp only [hu, ↓reduceIte] at huX
            exact hx_inter huX
        · simp only [Set.mem_ofPred_eq] at hsome
          split_ifs at hsome with hu
          · exact hx_nfin (Or.inl hu)
          · exact hx_ndom (by simp [dom, hsome])
      exact (σ.infinite_interImages_sdiff_dom.sdiff hfin).mono hsub
    · rw [Set.not_nonempty_iff_eq_empty] at hdom
      have hsub : (X₀ : Set VStar) \ {u₀} ⊆
          {x : VStar | ∀ ⦃u : VStar⦄ ⦃X : XFamily⦄,
            (if u = u₀ then some X₀ else σ.toFun u) = some X → x ∈ (X : Set VStar)} \
          {u : VStar | (if u = u₀ then some X₀ else σ.toFun u).isSome} := by
        rintro x ⟨hxX₀, hxu⟩
        refine ⟨fun u X huX ↦ ?_, fun hsome ↦ ?_⟩
        · by_cases hu : u = u₀
          · simp only [hu, ↓reduceIte, Option.some.injEq] at huX
            exact huX ▸ hxX₀
          · simp only [hu, ↓reduceIte] at huX
            have hmem_dom : u ∈ σ.dom := mem_dom_iff.mpr ⟨X, huX⟩
            simp [hdom] at hmem_dom
        · simp only [Set.mem_ofPred_eq] at hsome
          split_ifs at hsome with hu
          · exact hxu hu
          · have hmem_dom : x ∈ σ.dom := by simp [dom, hsome]
            simp [hdom] at hmem_dom
      exact ((infinite_xFamily X₀).sdiff (Set.finite_singleton u₀)).mono hsub
  · by_cases hdom : σ.dom.Nonempty
    · obtain ⟨v₀, hv₀⟩ := hdom
      obtain ⟨Y₀, hY₀⟩ := mem_dom_iff.mp hv₀
      have hfin : ((X₀ : Set VStar) \ (Y₀ : Set VStar)).Finite :=
        sdiff_finite_xFamily X₀ Y₀
      have hsub : σ.unionImagesᶜ \ ((X₀ : Set VStar) \ (Y₀ : Set VStar)) ⊆
          ({x : VStar | ∃ (u : VStar) (X : XFamily),
            (if u = u₀ then some X₀ else σ.toFun u) = some X ∧ x ∈ (X : Set VStar)}ᶜ) := by
        rintro x ⟨hx_compl, hx_ndiff⟩ ⟨u, X, huX, hxX⟩
        by_cases hu : u = u₀
        · simp only [hu, ↓reduceIte, Option.some.injEq] at huX
          subst huX
          by_cases hxY₀ : x ∈ (Y₀ : Set VStar)
          · exact hx_compl ⟨v₀, Y₀, hY₀, hxY₀⟩
          · exact hx_ndiff ⟨hxX, hxY₀⟩
        · simp only [hu, ↓reduceIte] at huX
          exact hx_compl ⟨u, X, huX, hxX⟩
      exact (σ.infinite_compl_unionImages.sdiff hfin).mono hsub
    · rw [Set.not_nonempty_iff_eq_empty] at hdom
      have hsub : (X₀ : Set VStar)ᶜ ⊆
          ({x : VStar | ∃ (u : VStar) (X : XFamily),
            (if u = u₀ then some X₀ else σ.toFun u) = some X ∧ x ∈ (X : Set VStar)}ᶜ) := by
        rintro x hx ⟨u, X, huX, hxX⟩
        by_cases hu : u = u₀
        · simp only [hu, ↓reduceIte, Option.some.injEq] at huX
          exact hx (huX ▸ hxX)
        · simp only [hu, ↓reduceIte] at huX
          have hmem_dom : u ∈ σ.dom := mem_dom_iff.mpr ⟨X, huX⟩
          simp [hdom] at hmem_dom
      exact (infinite_compl_xFamily X₀).mono hsub

theorem extendSingle_le (σ : ForcingCond) {u₀ : VStar} {X₀ : XFamily}
    (hu₀ : u₀ ∉ σ.dom) (hmem : u₀ ∈ (X₀ : Set VStar))
    (hnot : ∀ v : VStar, σ.toFun v ≠ some X₀) :
    σ.extendSingle hu₀ hmem hnot ≤ σ := by
  intro v X hvX
  have hne : v ≠ u₀ := fun h ↦ hu₀ (h ▸ mem_dom_iff.mpr ⟨X, hvX⟩)
  change (if v = u₀ then some X₀ else σ.toFun v) = some X
  simp [hne, hvX]

@[simp]
theorem extendSingle_apply_self (σ : ForcingCond) {u₀ : VStar} {X₀ : XFamily}
    (hu₀ : u₀ ∉ σ.dom) (hmem : u₀ ∈ (X₀ : Set VStar))
    (hnot : ∀ v : VStar, σ.toFun v ≠ some X₀) :
    (σ.extendSingle hu₀ hmem hnot).toFun u₀ = some X₀ := by
  change (if u₀ = u₀ then some X₀ else σ.toFun u₀) = some X₀
  simp

@[simp]
theorem extendSingle_apply_of_ne (σ : ForcingCond) {u₀ v : VStar} {X₀ : XFamily}
    (hu₀ : u₀ ∉ σ.dom) (hmem : u₀ ∈ (X₀ : Set VStar))
    (hnot : ∀ w : VStar, σ.toFun w ≠ some X₀) (hv : v ≠ u₀) :
    (σ.extendSingle hu₀ hmem hnot).toFun v = σ.toFun v := by
  change (if v = u₀ then some X₀ else σ.toFun v) = σ.toFun v
  simp [hv]

@[simp]
theorem top_dom : (⊤ : ForcingCond).dom = ∅ := by
  ext u
  simp [dom]

theorem mem_dom_extendSingle_iff (σ : ForcingCond) {u₀ v : VStar} {X₀ : XFamily}
    (hu₀ : u₀ ∉ σ.dom) (hmem : u₀ ∈ (X₀ : Set VStar))
    (hnot : ∀ w : VStar, σ.toFun w ≠ some X₀) :
    v ∈ (σ.extendSingle hu₀ hmem hnot).dom ↔ v = u₀ ∨ v ∈ σ.dom := by
  simp only [mem_dom_iff]
  by_cases hv : v = u₀
  · subst hv
    simp
  · simp [hv]

end ForcingCond

end ForcingPartialOrder

section DenseFamiliesTS

/-- Dense set `T_k = {σ ∈ ℙ : c_k ∈ dom(σ)}` ensuring totality of `(·)^\star`. -/
def tSet (k : ℤ) : Set ForcingCond :=
  {σ | c k ∈ σ.dom}

@[simp, grind =]
theorem mem_tSet_iff {k : ℤ} {σ : ForcingCond} : σ ∈ tSet k ↔ c k ∈ σ.dom :=
  Iff.rfl

/-- Family `\mathcal{T} = {T_k : k ∈ ℤ}`. -/
def tFamily : Set (Set ForcingCond) :=
  Set.range tSet

/-- Each `T_k` is dense in `ForcingCond`. -/
theorem isDense_tSet (k : ℤ) : Forcing.IsDense (tSet k) := by
  intro σ
  by_cases hmem : c k ∈ σ.dom
  · exact ⟨σ, le_rfl, hmem⟩
  · obtain ⟨w, hw⟩ := σ.infinite_compl_unionImages.nonempty
    let X₀ : XFamily := insertX (c k) (insertX w xZeroMem)
    have hnot : ∀ v : VStar, σ.toFun v ≠ some X₀ := fun v hv ↦
      hw ⟨v, X₀, hv, by simp [X₀]⟩
    refine ⟨σ.extendSingle hmem (by simp [X₀]) hnot,
      σ.extendSingle_le hmem _ hnot, ?_⟩
    rw [mem_tSet_iff, ForcingCond.mem_dom_iff]
    exact ⟨X₀, σ.extendSingle_apply_self hmem _ hnot⟩

/-- Dense set `S_X = {σ ∈ ℙ : ∃ k ∈ ℤ, σ(c_k) = X}` ensuring surjectivity of `(·)^\star`. -/
def sSet (X : XFamily) : Set ForcingCond :=
  {σ | ∃ k : ℤ, σ.toFun (c k) = some X}

@[simp, grind =]
theorem mem_sSet_iff {X : XFamily} {σ : ForcingCond} :
    σ ∈ sSet X ↔ ∃ k : ℤ, σ.toFun (c k) = some X :=
  Iff.rfl

/-- Family `\mathcal{S} = {S_X : X ∈ \mathcal{X}}`. -/
def sFamily : Set (Set ForcingCond) :=
  Set.range sSet

/-- Each `S_X` is dense in `ForcingCond`. -/
theorem isDense_sSet (X : XFamily) : Forcing.IsDense (sSet X) := by
  intro σ
  by_cases hex : ∃ k : ℤ, σ.toFun (c k) = some X
  · exact ⟨σ, le_rfl, hex⟩
  · have hnot : ∀ v : VStar, σ.toFun v ≠ some X := fun v hv ↦ hex ⟨v.idx, by simpa using hv⟩
    have hne : ((X : Set VStar) ∩ (σ.interImages \ σ.dom)).Nonempty := by
      by_cases hdom : σ.dom.Nonempty
      · obtain ⟨v₀, hv₀⟩ := hdom
        obtain ⟨Y₀, hY₀⟩ := ForcingCond.mem_dom_iff.mp hv₀
        have hinf : ((σ.interImages \ σ.dom) \ ((Y₀ : Set VStar) \ (X : Set VStar))).Infinite :=
          σ.infinite_interImages_sdiff_dom.sdiff (sdiff_finite_xFamily Y₀ X)
        obtain ⟨x, hx_inter, hx_ndiff⟩ := hinf.nonempty
        have hxX : x ∈ (X : Set VStar) := by
          by_contra hxnX
          exact hx_ndiff ⟨hx_inter.1 hY₀, hxnX⟩
        exact ⟨x, hxX, hx_inter⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hdom
        obtain ⟨x, hx⟩ := (infinite_xFamily X).nonempty
        refine ⟨x, hx, ?_, by simp [hdom]⟩
        intro u Y huY
        have hu_dom : u ∈ σ.dom := ForcingCond.mem_dom_iff.mpr ⟨Y, huY⟩
        simp [hdom] at hu_dom
    obtain ⟨x, hxX, hx_inter, hx_ndom⟩ := hne
    refine ⟨σ.extendSingle hx_ndom hxX hnot,
      σ.extendSingle_le hx_ndom hxX hnot, ?_⟩
    rw [mem_sSet_iff]
    exact ⟨x.idx, by simp⟩

/-- `tFamily` is countable. -/
theorem countable_tFamily : tFamily.Countable :=
  Set.countable_range tSet

/-- `sFamily` is countable. -/
theorem countable_sFamily : sFamily.Countable :=
  Set.countable_range sSet

/-- Summary of countability and density for `tFamily` and `sFamily`. -/
theorem secondBasicLemma_countable_dense :
    tFamily.Countable ∧ (∀ D ∈ tFamily, Forcing.IsDense D) ∧
      sFamily.Countable ∧ (∀ D ∈ sFamily, Forcing.IsDense D) := by
  refine ⟨countable_tFamily, ?_, countable_sFamily, ?_⟩
  · rintro _ ⟨k, rfl⟩; exact isDense_tSet k
  · rintro _ ⟨X, rfl⟩; exact isDense_sSet X

/-- Any two conditions in a filter `G` assign the same image on common domain points. -/
theorem forcingCond_eq_of_mem_filter {G : Order.PFilter ForcingCond} {σ₁ σ₂ : ForcingCond}
    (h₁ : σ₁ ∈ G) (h₂ : σ₂ ∈ G) {u : VStar} {X₁ X₂ : XFamily}
    (hσ₁ : σ₁.toFun u = some X₁) (hσ₂ : σ₂.toFun u = some X₂) : X₁ = X₂ := by
  obtain ⟨τ, _, hτ₁, hτ₂⟩ := G.directed σ₁ h₁ σ₂ h₂
  have e₁ : τ.toFun u = some X₁ := hτ₁ hσ₁
  have e₂ : τ.toFun u = some X₂ := hτ₂ hσ₂
  exact Option.some.inj (e₁.symm.trans e₂)

/-- The bijection `⋃ G : VStar ≃ XFamily` extracted from any `𝒟`-generic filter `G` with
`tFamily ∪ sFamily ⊆ 𝒟`. -/
noncomputable def unionStarEquiv (G : Order.PFilter ForcingCond) {𝒟 : Set (Set ForcingCond)}
    (hsub : tFamily ∪ sFamily ⊆ 𝒟) (hG : G.IsGeneric 𝒟) : VStar ≃ XFamily := by
  classical
  have htot : ∀ u : VStar, ∃! X : XFamily, ∃ σ ∈ G, σ.toFun u = some X := by
    intro u
    obtain ⟨σ, hσT, hσG⟩ := hG (tSet u.idx) (hsub (Or.inl ⟨u.idx, rfl⟩))
    obtain ⟨X, hX⟩ := ForcingCond.mem_dom_iff.mp hσT
    refine ⟨X, ⟨σ, hσG, by simpa using hX⟩, ?_⟩
    rintro Y ⟨τ, hτG, hτ⟩
    exact (forcingCond_eq_of_mem_filter hσG hτG (by simpa using hX) hτ).symm
  let f : VStar → XFamily := fun u ↦ Classical.choose (htot u)
  have hf_spec : ∀ u X, f u = X ↔ ∃ σ ∈ G, σ.toFun u = some X := fun u X ↦ by
    constructor
    · rintro rfl
      exact (Classical.choose_spec (htot u)).1
    · intro h
      exact (Classical.choose_spec (htot u)).2 X h |>.symm
  have hbij : Function.Bijective f := by
    refine ⟨fun u₁ u₂ heq ↦ ?_, fun X ↦ ?_⟩
    · obtain ⟨σ₁, hσ₁G, hσ₁⟩ := (hf_spec u₁ (f u₁)).mp rfl
      obtain ⟨σ₂, hσ₂G, hσ₂⟩ := (hf_spec u₂ (f u₁)).mp heq.symm
      obtain ⟨τ, _, hτ₁, hτ₂⟩ := G.directed σ₁ hσ₁G σ₂ hσ₂G
      exact τ.injOn_dom (hτ₁ hσ₁) (hτ₂ hσ₂)
    · obtain ⟨σ, hσS, hσG⟩ := hG (sSet X) (hsub (Or.inr ⟨X, rfl⟩))
      obtain ⟨k, hk⟩ := hσS
      exact ⟨c k, (hf_spec (c k) X).mpr ⟨σ, hσG, hk⟩⟩
  exact Equiv.ofBijective f hbij

@[simp]
theorem unionStarEquiv_apply_iff (G : Order.PFilter ForcingCond) {𝒟 : Set (Set ForcingCond)}
    (hsub : tFamily ∪ sFamily ⊆ 𝒟) (hG : G.IsGeneric 𝒟) (u : VStar) (X : XFamily) :
    unionStarEquiv G hsub hG u = X ↔ ∃ σ ∈ G, σ.toFun u = some X := by
  classical
  change (Classical.choose _) = X ↔ _
  generalize_proofs htot
  refine ⟨fun h ↦ h ▸ (Classical.choose_spec htot).1,
    fun h ↦ (Classical.choose_spec htot).2 X h |>.symm⟩

/-- `unionStarEquiv` witnesses the bijection statement of `Lemma SecondBasicLemma`. -/
theorem secondBasicLemma_bijection (G : Order.PFilter ForcingCond) {𝒟 : Set (Set ForcingCond)}
    (hsub : tFamily ∪ sFamily ⊆ 𝒟) (hG : G.IsGeneric 𝒟) :
    Function.Bijective (unionStarEquiv G hsub hG) :=
  (unionStarEquiv G hsub hG).bijective

end DenseFamiliesTS

end Papers.arxiv_2509_14222
