module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryoma Sin'ya, Takao Yuyama,
   "Measure-Theoretic Aspects of Star-Free and Group Languages", arXiv:2506.14134,
   https://arxiv.org/abs/2506.14134. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Languages.SyntacticMonoid
public import Mathlib.Computability.MyhillNerode
import Cslib.Computability.Languages.Language
import Mathlib.Data.Set.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# Algebraic Monoid Theory and Language Helpers (arXiv:2506.14134)

This module provides the algebraic foundations and shared `Language` lattice membership helpers for
Sin'ya and Yuyama, *Measure-Theoretic Aspects of Star-Free and Group Languages*
(`arXiv:2506.14134`, Section 2):

- Shared `Language` lattice membership API reused across downstream modules (`mem_top_lang`,
  `notMem_bot_lang`, `mem_compl_lang`, `mem_inf_lang`, `mem_sup_lang`, `add_eq_sup_lang`,
  `mem_iInf_lang`, `mem_biSup_finset`, `mem_biInf_finset`, `disjoint_lang_iff`).
- Monoid recognition, division, left/right/two-sided quotients, and the syntactic monoid bridge
  (reusing `Cslib.Computability.Languages.SyntacticMonoid`).
- Green's relations (`R`, `L`, `H`, `J`), idempotent powers, aperiodicity
  (`isAperiodic_iff_isHTrivial`), and the minimal two-sided ideal (`kernel`) of a finite monoid.
-/

public section

namespace Papers.arxiv_2506_14134

open Filter Topology

/-! ### 0. Language membership helpers -/

/-- Membership in `⊤ : Language α`. -/
theorem mem_top_lang {α : Type} (w : List α) : w ∈ (⊤ : Language α) :=
  Set.mem_univ w

/-- Non-membership in `⊥ : Language α`. -/
theorem notMem_bot_lang {α : Type} (w : List α) : w ∉ (⊥ : Language α) :=
  Set.notMem_empty w

/-- Membership in the complement of a language. -/
theorem mem_compl_lang {α : Type} {L : Language α} {w : List α} : w ∈ Lᶜ ↔ w ∉ L :=
  Iff.rfl

/-- Membership in the intersection `L₁ ⊓ L₂` of two languages. -/
theorem mem_inf_lang {α : Type} {L₁ L₂ : Language α} {w : List α} :
    w ∈ L₁ ⊓ L₂ ↔ w ∈ L₁ ∧ w ∈ L₂ :=
  Iff.rfl

/-- Membership in the union `L₁ ⊔ L₂` of two languages. -/
theorem mem_sup_lang {α : Type} {L₁ L₂ : Language α} {w : List α} :
    w ∈ L₁ ⊔ L₂ ↔ w ∈ L₁ ∨ w ∈ L₂ :=
  Iff.rfl

/-- `L₁ + L₂` coincides with `L₁ ⊔ L₂` in `Language α`. -/
theorem add_eq_sup_lang {α : Type} (L₁ L₂ : Language α) : L₁ + L₂ = L₁ ⊔ L₂ := rfl

/-- Membership in an indexed intersection of languages. -/
theorem mem_iInf_lang {α : Type} {ι : Sort*} {f : ι → Language α} {w : List α} :
    (w ∈ ⨅ i, f i) ↔ ∀ i, w ∈ f i :=
  Set.mem_iInter

/-- Membership in a `Finset`-indexed union of languages. -/
theorem mem_biSup_finset {α : Type} {ι : Type*} {s : Finset ι} {f : ι → Language α}
    {w : List α} : (w ∈ ⨆ i ∈ s, f i) ↔ ∃ i ∈ s, w ∈ f i := by
  simp only [Language.mem_iSup, exists_prop]

/-- Membership in a `Finset`-indexed intersection of languages. -/
theorem mem_biInf_finset {α : Type} {ι : Type*} {s : Finset ι} {f : ι → Language α}
    {w : List α} : (w ∈ ⨅ i ∈ s, f i) ↔ ∀ i ∈ s, w ∈ f i := by
  simp only [mem_iInf_lang]

/-- Disjointness of two languages. -/
theorem disjoint_lang_iff {α : Type} {K L : Language α} :
    Disjoint K L ↔ ∀ w : List α, w ∈ K → w ∉ L :=
  Set.disjoint_left

/-! ### 1. Monoid recognition, division, and quotients -/

/-- A monoid `M` recognizes a language `L` over `α` if `L` is the preimage of a subset of `M`
under a monoid homomorphism `FreeMonoid α →* M`. -/
def Recognizes (M : Type*) [Monoid M] {α : Type} (L : Language α) : Prop :=
  ∃ (η : FreeMonoid α →* M) (P : Set M), (η ∘ FreeMonoid.ofList) ⁻¹' P = L

/-- Characterization of `Recognizes`. -/
theorem recognizes_iff {M : Type*} [Monoid M] {α : Type} {L : Language α} :
    Recognizes M L ↔ ∃ (η : FreeMonoid α →* M) (P : Set M), (η ∘ FreeMonoid.ofList) ⁻¹' P = L :=
  Iff.rfl

/-- A monoid `M` divides a monoid `N` if `M` is a homomorphic image of a submonoid of `N`. -/
def Divides (M N : Type*) [Monoid M] [Monoid N] : Prop :=
  ∃ (S : Submonoid N) (φ : S →* M), Function.Surjective φ

/-- Characterization of `Divides`. -/
theorem divides_iff {M N : Type*} [Monoid M] [Monoid N] :
    Divides M N ↔ ∃ (S : Submonoid N) (φ : S →* M), Function.Surjective φ :=
  Iff.rfl

/-- The right quotient `L v⁻¹ = {w | w ++ v ∈ L}` of a language `L` by a word `v`. -/
def rightQuotient {α : Type} (L : Language α) (v : List α) : Language α :=
  {w : List α | w ++ v ∈ L}

/-- The two-sided quotient `u⁻¹ L v⁻¹ = {w | u ++ w ++ v ∈ L}` of a language `L`. -/
def twoSidedQuotient {α : Type} (L : Language α) (u v : List α) : Language α :=
  {w : List α | u ++ w ++ v ∈ L}

/-- Membership in `rightQuotient L v`. -/
@[simp]
theorem mem_rightQuotient {α : Type} {L : Language α} {v w : List α} :
    w ∈ rightQuotient L v ↔ w ++ v ∈ L :=
  Iff.rfl

/-- Membership in `twoSidedQuotient L u v`. -/
@[simp]
theorem mem_twoSidedQuotient {α : Type} {L : Language α} {u v w : List α} :
    w ∈ twoSidedQuotient L u v ↔ u ++ w ++ v ∈ L :=
  Iff.rfl

/-- Two-sided quotient equals the right quotient of the left quotient. -/
theorem twoSidedQuotient_eq_right_left {α : Type} (L : Language α) (u v : List α) :
    twoSidedQuotient L u v = rightQuotient (L.leftQuotient u) v := by
  ext w
  simp [Language.mem_leftQuotient, List.append_assoc]

/-- Right quotient by the empty word is the identity. -/
@[simp]
theorem rightQuotient_nil {α : Type} (L : Language α) : rightQuotient L [] = L := by
  ext w
  simp

/-- Right quotient by a concatenation `u ++ v`. -/
theorem rightQuotient_append {α : Type} (L : Language α) (u v : List α) :
    rightQuotient L (u ++ v) = rightQuotient (rightQuotient L v) u := by
  ext w
  simp [List.append_assoc]

/-- Recognition by `M` is equivalent to `L = η⁻¹(η(L))` for some morphism `η`. -/
theorem recognizes_iff_image {M : Type*} [Monoid M] {α : Type} {L : Language α} :
    Recognizes M L ↔
      ∃ η : FreeMonoid α →* M,
        (η ∘ FreeMonoid.ofList) ⁻¹' ((η ∘ FreeMonoid.ofList) '' L) = L := by
  constructor
  · rintro ⟨η, P, rfl⟩
    refine ⟨η, Set.Subset.antisymm ?_ (Set.subset_preimage_image _ _)⟩
    rintro x ⟨y, hy, hxy⟩
    change (η ∘ FreeMonoid.ofList) x ∈ P
    rw [← hxy]
    exact hy
  · rintro ⟨η, hη⟩
    exact ⟨η, (η ∘ FreeMonoid.ofList) '' L, hη⟩

/-- Any recognition by `M` restricts to a surjective recognition by a submonoid of `M`. -/
theorem recognizes_of_surjective_recognizes {M : Type*} [Monoid M] {α : Type} {L : Language α}
    (h : Recognizes M L) :
    ∃ (S : Submonoid M) (η : FreeMonoid α →* S) (P : Set S),
      Function.Surjective η ∧ (η ∘ FreeMonoid.ofList) ⁻¹' P = L := by
  rcases h with ⟨η, P, rfl⟩
  refine ⟨MonoidHom.mrange η, MonoidHom.mrangeRestrict η, Subtype.val ⁻¹' P,
    MonoidHom.mrangeRestrict_surjective η, ?_⟩
  ext w
  rfl

/-- The syntactic monoid of `L` recognizes `L` via the surjective syntactic morphism. -/
theorem syntacticMonoid_recognizes {α : Type} (L : Language α) :
    (L.homSyntacticMonoid ∘ FreeMonoid.ofList) ⁻¹'
      ((L.homSyntacticMonoid ∘ FreeMonoid.ofList) '' L) = L := by
  apply Set.Subset.antisymm
  · rintro x ⟨y, hy, heq⟩
    have hmyh := Language.homSyntacticMonoid_iff_myhillCongruence.mp heq
    have h0 := hmyh [] []
    simp only [List.nil_append, List.append_nil] at h0
    exact h0.mp hy
  · exact Set.subset_preimage_image _ _

/-- The syntactic morphism `FreeMonoid α →* L.SyntacticMonoid` is surjective. -/
theorem homSyntacticMonoid_surjective {α : Type} (L : Language α) :
    Function.Surjective L.homSyntacticMonoid :=
  fun y ↦ Con.mk'_surjective y

/-- The syntactic image `P = η(L)` in `M_L` is a disjunctive subset of `M_L`. -/
theorem syntacticImage_disjunctive {α : Type} (L : Language α) :
    let P : Set L.SyntacticMonoid := (L.homSyntacticMonoid ∘ FreeMonoid.ofList) '' L
    ∀ a b : L.SyntacticMonoid,
      (∀ c d : L.SyntacticMonoid, c * a * d ∈ P ↔ c * b * d ∈ P) → a = b := by
  intro P a b h
  obtain ⟨wa, rfl⟩ := homSyntacticMonoid_surjective L a
  obtain ⟨wb, rfl⟩ := homSyntacticMonoid_surjective L b
  have hwa : wa = FreeMonoid.ofList wa.toList := rfl
  have hwb : wb = FreeMonoid.ofList wb.toList := rfl
  rw [hwa, hwb, Language.homSyntacticMonoid_iff_myhillCongruence]
  intro u v
  have huv := h (L.homSyntacticMonoid (FreeMonoid.ofList u))
    (L.homSyntacticMonoid (FreeMonoid.ofList v))
  have hmem : ∀ x : List α,
      L.homSyntacticMonoid (FreeMonoid.ofList u) * L.homSyntacticMonoid (FreeMonoid.ofList x) *
          L.homSyntacticMonoid (FreeMonoid.ofList v) ∈ P ↔
        u ++ x ++ v ∈ L := by
    intro x
    have hmul :
        L.homSyntacticMonoid (FreeMonoid.ofList u) * L.homSyntacticMonoid (FreeMonoid.ofList x) *
            L.homSyntacticMonoid (FreeMonoid.ofList v) =
          (L.homSyntacticMonoid ∘ FreeMonoid.ofList) (u ++ x ++ v) := by
      simp only [Function.comp_apply, FreeMonoid.ofList_append, map_mul]
    rw [hmul]
    have hrec := syntacticMonoid_recognizes L
    change (u ++ x ++ v) ∈ (L.homSyntacticMonoid ∘ FreeMonoid.ofList) ⁻¹' P ↔ u ++ x ++ v ∈ L
    rw [hrec]
    exact Iff.rfl
  rw [← hmem wa.toList, ← hmem wb.toList]
  exact huv

/-- A monoid `M` recognizes `L` if and only if the syntactic monoid `M_L` divides `M`. -/
theorem recognizes_iff_syntacticMonoid_divides {M : Type*} [Monoid M] {α : Type}
    {L : Language α} :
    Recognizes M L ↔ Divides L.SyntacticMonoid M := by
  constructor
  · rintro ⟨η, P, hP⟩
    refine ⟨MonoidHom.mrange η, ?_, ?_⟩
    · refine
        { toFun := fun s ↦ L.homSyntacticMonoid (Classical.choose s.property)
          map_one' := by
            have h1 : η (Classical.choose (1 : MonoidHom.mrange η).property) = 1 :=
              Classical.choose_spec (1 : MonoidHom.mrange η).property
            have hmyh : L.MyhillCongruence.eq
                (Classical.choose (1 : MonoidHom.mrange η).property).toList [] := by
              intro u v
              have hu : η (FreeMonoid.ofList (u ++
                  (Classical.choose (1 : MonoidHom.mrange η).property).toList ++ v)) =
                  η (FreeMonoid.ofList (u ++ [] ++ v)) := by
                simp only [FreeMonoid.ofList_append, map_mul]
                change η (FreeMonoid.ofList u) *
                    η (Classical.choose (1 : MonoidHom.mrange η).property) *
                    η (FreeMonoid.ofList v) =
                  η (FreeMonoid.ofList u) * η 1 * η (FreeMonoid.ofList v)
                rw [h1, map_one]
              rw [← hP]
              change η (FreeMonoid.ofList _) ∈ P ↔ η (FreeMonoid.ofList _) ∈ P
              rw [hu]
            exact (Language.homSyntacticMonoid_iff_myhillCongruence).mpr hmyh
          map_mul' := fun s t ↦ by
            have hs := Classical.choose_spec s.property
            have ht := Classical.choose_spec t.property
            have hst := Classical.choose_spec (s * t).property
            have heq : η (Classical.choose (s * t).property) =
                η (Classical.choose s.property * Classical.choose t.property) := by
              rw [map_mul, hs, ht, hst]
              rfl
            have hmyh : L.MyhillCongruence.eq
                (Classical.choose (s * t).property).toList
                ((Classical.choose s.property * Classical.choose t.property).toList) := by
              intro u v
              have hu : η (FreeMonoid.ofList
                  (u ++ (Classical.choose (s * t).property).toList ++ v)) =
                  η (FreeMonoid.ofList (u ++
                    (Classical.choose s.property * Classical.choose t.property).toList ++ v)) := by
                simp only [FreeMonoid.ofList_append, map_mul]
                change η (FreeMonoid.ofList u) * η (Classical.choose (s * t).property) *
                    η (FreeMonoid.ofList v) =
                  η (FreeMonoid.ofList u) *
                    η (Classical.choose s.property * Classical.choose t.property) *
                    η (FreeMonoid.ofList v)
                rw [heq]
              rw [← hP]
              change η (FreeMonoid.ofList _) ∈ P ↔ η (FreeMonoid.ofList _) ∈ P
              rw [hu]
            rw [← map_mul]
            exact (Language.homSyntacticMonoid_iff_myhillCongruence).mpr hmyh }
    · intro q
      obtain ⟨w, rfl⟩ := homSyntacticMonoid_surjective L q
      refine ⟨⟨η w, w, rfl⟩, ?_⟩
      change L.homSyntacticMonoid
          (Classical.choose (⟨η w, w, rfl⟩ : MonoidHom.mrange η).property) =
        L.homSyntacticMonoid w
      have hw : η (Classical.choose (⟨η w, w, rfl⟩ : MonoidHom.mrange η).property) = η w :=
        Classical.choose_spec (⟨η w, w, rfl⟩ : MonoidHom.mrange η).property
      have hmyh : L.MyhillCongruence.eq
          (Classical.choose (⟨η w, w, rfl⟩ : MonoidHom.mrange η).property).toList w.toList := by
        intro u v
        have hu : η (FreeMonoid.ofList (u ++
            (Classical.choose (⟨η w, w, rfl⟩ : MonoidHom.mrange η).property).toList ++ v)) =
            η (FreeMonoid.ofList (u ++ w.toList ++ v)) := by
          simp only [FreeMonoid.ofList_append, map_mul]
          change η (FreeMonoid.ofList u) *
              η (Classical.choose (⟨η w, w, rfl⟩ : MonoidHom.mrange η).property) *
              η (FreeMonoid.ofList v) =
            η (FreeMonoid.ofList u) * η w * η (FreeMonoid.ofList v)
          rw [hw]
        rw [← hP]
        change η (FreeMonoid.ofList _) ∈ P ↔ η (FreeMonoid.ofList _) ∈ P
        rw [hu]
      exact (Language.homSyntacticMonoid_iff_myhillCongruence).mpr hmyh
  · rintro ⟨S, φ, hφ⟩
    let liftS : FreeMonoid α →* S :=
      FreeMonoid.lift fun a ↦ Classical.choose (hφ (L.homSyntacticMonoid (FreeMonoid.of a)))
    have hcomp : φ.comp liftS = L.homSyntacticMonoid := by
      apply FreeMonoid.hom_eq
      intro a
      simp only [MonoidHom.comp_apply, liftS, FreeMonoid.lift_eval_of]
      exact Classical.choose_spec (hφ (L.homSyntacticMonoid (FreeMonoid.of a)))
    let η : FreeMonoid α →* M := S.subtype.comp liftS
    let P : Set M :=
      Subtype.val '' (φ ⁻¹' ((L.homSyntacticMonoid ∘ FreeMonoid.ofList) '' L))
    refine ⟨η, P, ?_⟩
    ext w
    have hval : η (FreeMonoid.ofList w) = (liftS (FreeMonoid.ofList w) : M) := rfl
    simp only [Set.mem_preimage, Function.comp_apply, hval, P, Set.mem_image,
      Subtype.val_injective.eq_iff, exists_eq_right]
    have hφw : φ (liftS (FreeMonoid.ofList w)) = L.homSyntacticMonoid (FreeMonoid.ofList w) :=
      DFunLike.congr_fun hcomp (FreeMonoid.ofList w)
    rw [hφw]
    have hrec := syntacticMonoid_recognizes L
    change w ∈ (L.homSyntacticMonoid ∘ FreeMonoid.ofList) ⁻¹'
      ((L.homSyntacticMonoid ∘ FreeMonoid.ofList) '' L) ↔ w ∈ L
    rw [hrec]
    exact Iff.rfl

/-- Recognition transfers along monoid division. -/
theorem recognizes_of_divides {M N : Type*} [Monoid M] [Monoid N] {α : Type} {L : Language α}
    (hrec : Recognizes M L) (hdiv : Divides M N) : Recognizes N L := by
  rw [recognizes_iff_syntacticMonoid_divides] at hrec ⊢
  rcases hrec with ⟨S₁, φ₁, hφ₁⟩
  rcases hdiv with ⟨S₂, φ₂, hφ₂⟩
  refine ⟨(S₁.comap φ₂).map S₂.subtype, ?_, ?_⟩
  · let e : (S₁.comap φ₂).map S₂.subtype →* S₁ :=
      { toFun := fun x ↦ ⟨φ₂ ⟨x.1, by
            rcases x.2 with ⟨y, _, hyx⟩
            exact hyx ▸ y.2⟩, by
            rcases x.2 with ⟨y, hy, hyx⟩
            have hsub : (⟨x.1, hyx ▸ y.2⟩ : S₂) = y := Subtype.ext hyx.symm
            rw [hsub]
            exact hy⟩
        map_one' := by
          ext
          exact map_one φ₂
        map_mul' := fun x y ↦ by
          apply Subtype.ext
          change φ₂ ⟨x.1 * y.1, _⟩ = φ₂ ⟨x.1, _⟩ * φ₂ ⟨y.1, _⟩
          rw [← map_mul]
          rfl }
    exact φ₁.comp e
  · intro q
    obtain ⟨s₁, rfl⟩ := hφ₁ q
    obtain ⟨s₂, hs₂⟩ := hφ₂ s₁.1
    refine ⟨⟨s₂.1, s₂, ?_, rfl⟩, ?_⟩
    · change φ₂ s₂ ∈ S₁
      rw [hs₂]
      exact s₁.2
    · change φ₁ ⟨φ₂ s₂, _⟩ = φ₁ s₁
      congr 1
      ext
      exact hs₂

/-- Recognizing `L` implies recognizing its complement `Lᶜ`. -/
theorem recognizes_compl {M : Type*} [Monoid M] {α : Type} {L : Language α}
    (h : Recognizes M L) : Recognizes M Lᶜ := by
  rcases h with ⟨η, P, rfl⟩
  exact ⟨η, Pᶜ, rfl⟩

/-- Recognizing `L₁` by `M₁` and `L₂` by `M₂` implies recognizing `L₁ + L₂` by `M₁ × M₂`. -/
theorem recognizes_add {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂] {α : Type} {L₁ L₂ : Language α}
    (h₁ : Recognizes M₁ L₁) (h₂ : Recognizes M₂ L₂) : Recognizes (M₁ × M₂) (L₁ + L₂) := by
  rcases h₁ with ⟨η₁, P₁, rfl⟩
  rcases h₂ with ⟨η₂, P₂, rfl⟩
  refine ⟨η₁.prod η₂, {p : M₁ × M₂ | p.1 ∈ P₁ ∨ p.2 ∈ P₂}, ?_⟩
  ext w
  rfl

/-- Recognizing `L₁` by `M₁` and `L₂` by `M₂` implies recognizing `L₁ ⊓ L₂` by `M₁ × M₂`. -/
theorem recognizes_inf {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂] {α : Type} {L₁ L₂ : Language α}
    (h₁ : Recognizes M₁ L₁) (h₂ : Recognizes M₂ L₂) : Recognizes (M₁ × M₂) (L₁ ⊓ L₂) := by
  rcases h₁ with ⟨η₁, P₁, rfl⟩
  rcases h₂ with ⟨η₂, P₂, rfl⟩
  refine ⟨η₁.prod η₂, P₁ ×ˢ P₂, ?_⟩
  ext w
  rfl

/-- Recognizing `L` by `M` implies recognizing every left quotient of `L` by `M`. -/
theorem recognizes_leftQuotient {M : Type*} [Monoid M] {α : Type} {L : Language α}
    (h : Recognizes M L) (u : List α) : Recognizes M (L.leftQuotient u) := by
  rcases h with ⟨η, P, rfl⟩
  refine ⟨η, {m : M | η (FreeMonoid.ofList u) * m ∈ P}, ?_⟩
  ext w
  change η (FreeMonoid.ofList u) * η (FreeMonoid.ofList w) ∈ P ↔
    η (FreeMonoid.ofList (u ++ w)) ∈ P
  rw [FreeMonoid.ofList_append, map_mul]

/-- Recognizing `L` by `M` implies recognizing every right quotient of `L` by `M`. -/
theorem recognizes_rightQuotient {M : Type*} [Monoid M] {α : Type} {L : Language α}
    (h : Recognizes M L) (v : List α) : Recognizes M (rightQuotient L v) := by
  rcases h with ⟨η, P, rfl⟩
  refine ⟨η, {m : M | m * η (FreeMonoid.ofList v) ∈ P}, ?_⟩
  ext w
  change η (FreeMonoid.ofList w) * η (FreeMonoid.ofList v) ∈ P ↔
    η (FreeMonoid.ofList (w ++ v)) ∈ P
  rw [FreeMonoid.ofList_append, map_mul]

/-- Any language recognized by a finite monoid is regular. -/
theorem isRegular_of_recognizes {M : Type*} [Monoid M] [Finite M] {α : Type} {L : Language α}
    (h : Recognizes M L) : L.IsRegular := by
  rcases h with ⟨η, P, rfl⟩
  exact Language.IsRegular.of_finite_monoid η P

/-- Every submonoid of a finite group is closed under inverses and hence forms a subgroup. -/
def submonoidToSubgroup {G : Type*} [Group G] [Finite G] (S : Submonoid G) : Subgroup G where
  toSubmonoid := S
  inv_mem' := by
    intro x hx
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite x)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    have hinv : x⁻¹ = x ^ m := by
      apply mul_left_cancel (a := x)
      rw [mul_inv_cancel, ← pow_succ', hpow]
    rw [hinv]
    exact S.pow_mem hx m

/-- If a finite monoid `M` divides a finite group `G`, then every element of `M` has a two-sided
inverse. -/
theorem exists_inv_of_divides_group {M G : Type*} [Monoid M] [Group G] [Finite G]
    (hdiv : Divides M G) :
    ∀ x : M, ∃ y : M, x * y = 1 ∧ y * x = 1 := by
  rcases hdiv with ⟨S, φ, hφ⟩
  let H : Subgroup G := submonoidToSubgroup S
  intro x
  obtain ⟨s, rfl⟩ := hφ x
  have hinv_mem : s.1⁻¹ ∈ S := H.inv_mem s.2
  refine ⟨φ ⟨s.1⁻¹, hinv_mem⟩, ?_, ?_⟩
  · rw [← map_mul]
    have h1 : s * ⟨s.1⁻¹, hinv_mem⟩ = 1 := by ext; exact mul_inv_cancel s.1
    rw [h1, map_one]
  · rw [← map_mul]
    have h1 : ⟨s.1⁻¹, hinv_mem⟩ * s = 1 := by ext; exact inv_mul_cancel s.1
    rw [h1, map_one]

/-- Construct a `Group` instance on a monoid `M` in which every element has a two-sided inverse. -/
@[expose, implicit_reducible]
noncomputable def groupOfExistsInv {M : Type*} [mM : Monoid M]
    (hinv : ∀ x : M, ∃ y : M, x * y = 1 ∧ y * x = 1) : Group M where
  toMonoid := mM
  inv x := Classical.choose (hinv x)
  inv_mul_cancel x := (Classical.choose_spec (hinv x)).2

/-! ### 2. Green's relations, idempotent powers, aperiodicity, and kernel -/

/-- The principal right ideal `xM = {x * t | t ∈ M}`. -/
def rightPrincipal {M : Type*} [Monoid M] (x : M) : Set M :=
  {z : M | ∃ t : M, x * t = z}

/-- The principal left ideal `Mx = {t * x | t ∈ M}`. -/
def leftPrincipal {M : Type*} [Monoid M] (x : M) : Set M :=
  {z : M | ∃ t : M, t * x = z}

/-- Green's `R`-relation on a monoid `M`: `xM = yM`. -/
def GreenR {M : Type*} [Monoid M] (x y : M) : Prop :=
  rightPrincipal x = rightPrincipal y

/-- Green's `L`-relation on a monoid `M`: `Mx = My`. -/
def GreenL {M : Type*} [Monoid M] (x y : M) : Prop :=
  leftPrincipal x = leftPrincipal y

/-- Green's `H`-relation on a monoid `M`: `xM = yM` and `Mx = My`. -/
def GreenH {M : Type*} [Monoid M] (x y : M) : Prop :=
  GreenR x y ∧ GreenL x y

/-- Green's `J`-relation on a monoid `M`: `MxM = MyM`. -/
def GreenJ {M : Type*} [Monoid M] (x y : M) : Prop :=
  {z : M | ∃ a b : M, a * x * b = z} = {z : M | ∃ a b : M, a * y * b = z}

/-- The `H`-class of an element `x` in a monoid `M`. -/
def greenHClass {M : Type*} [Monoid M] (x : M) : Set M :=
  {y : M | GreenH x y}

/-- A monoid `M` is `H`-trivial if every `H`-class is a singleton. -/
def IsHTrivial (M : Type*) [Monoid M] : Prop :=
  ∀ x y : M, GreenH x y → x = y

/-- Characterization of `IsHTrivial`. -/
theorem isHTrivial_iff {M : Type*} [Monoid M] :
    IsHTrivial M ↔ ∀ x y : M, GreenH x y → x = y :=
  Iff.rfl

/-- Membership in `rightPrincipal x`. -/
theorem mem_rightPrincipal {M : Type*} [Monoid M] {x z : M} :
    z ∈ rightPrincipal x ↔ ∃ t : M, x * t = z :=
  Iff.rfl

/-- Membership in `leftPrincipal x`. -/
theorem mem_leftPrincipal {M : Type*} [Monoid M] {x z : M} :
    z ∈ leftPrincipal x ↔ ∃ t : M, t * x = z :=
  Iff.rfl

/-- Membership in `greenHClass x`. -/
theorem mem_greenHClass {M : Type*} [Monoid M] {x y : M} :
    y ∈ greenHClass x ↔ GreenH x y :=
  Iff.rfl

/-- Characterization of `GreenH`. -/
theorem greenH_iff {M : Type*} [Monoid M] {x y : M} :
    GreenH x y ↔ GreenR x y ∧ GreenL x y :=
  Iff.rfl

/-- A monoid `M` is `J`-trivial if every `J`-class is a singleton. -/
def IsJTrivial (M : Type*) [Monoid M] : Prop :=
  ∀ x y : M, GreenJ x y → x = y

/-- Reflexivity of `GreenR`. -/
theorem greenR_refl {M : Type*} [Monoid M] (x : M) : GreenR x x := Eq.refl _

/-- Symmetry of `GreenR`. -/
theorem greenR_symm {M : Type*} [Monoid M] {x y : M} (h : GreenR x y) : GreenR y x := h.symm

/-- Transitivity of `GreenR`. -/
theorem greenR_trans {M : Type*} [Monoid M] {x y z : M} (h1 : GreenR x y) (h2 : GreenR y z) :
    GreenR x z := h1.trans h2

/-- Reflexivity of `GreenL`. -/
theorem greenL_refl {M : Type*} [Monoid M] (x : M) : GreenL x x := Eq.refl _

/-- Symmetry of `GreenL`. -/
theorem greenL_symm {M : Type*} [Monoid M] {x y : M} (h : GreenL x y) : GreenL y x := h.symm

/-- Transitivity of `GreenL`. -/
theorem greenL_trans {M : Type*} [Monoid M] {x y z : M} (h1 : GreenL x y) (h2 : GreenL y z) :
    GreenL x z := h1.trans h2

/-- Reflexivity of `GreenH`. -/
theorem greenH_refl {M : Type*} [Monoid M] (x : M) : GreenH x x := ⟨greenR_refl x, greenL_refl x⟩

/-- Symmetry of `GreenH`. -/
theorem greenH_symm {M : Type*} [Monoid M] {x y : M} (h : GreenH x y) : GreenH y x :=
  ⟨h.1.symm, h.2.symm⟩

/-- Transitivity of `GreenH`. -/
theorem greenH_trans {M : Type*} [Monoid M] {x y z : M} (h1 : GreenH x y) (h2 : GreenH y z) :
    GreenH x z := ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

/-- Every element of a finite monoid has a unique positive power which is idempotent. -/
theorem exists_unique_idempotent_pow {M : Type*} [Monoid M] [Finite M] (x : M) :
    ∃! e : M, (∃ n : ℕ, 0 < n ∧ x ^ n = e) ∧ e * e = e := by
  obtain ⟨i, j, hij, hEq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ x ^ (n + 1))
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm hEq.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  set d := j - i with hd_def
  have hd : 0 < d := Nat.sub_pos_of_lt hlt
  have hper : ∀ k : ℕ, i + 1 ≤ k → x ^ (k + d) = x ^ k := by
    intro k hk
    have hsplit : k = (i + 1) + (k - (i + 1)) := (Nat.add_sub_of_le hk).symm
    have hij' : i + 1 + d = j + 1 := by omega
    calc
      x ^ (k + d) = x ^ ((i + 1 + d) + (k - (i + 1))) := by congr 1; omega
      _ = x ^ (j + 1) * x ^ (k - (i + 1)) := by rw [hij', pow_add]
      _ = x ^ (i + 1) * x ^ (k - (i + 1)) := by rw [← hEq]
      _ = x ^ k := by rw [← pow_add, ← hsplit]
  have hper_mul : ∀ m k : ℕ, i + 1 ≤ k → x ^ (k + m * d) = x ^ k := by
    intro m
    induction m with
    | zero => intro k _; simp
    | succ m ih =>
      intro k hk
      rw [Nat.succ_mul, ← Nat.add_assoc, hper _ (by omega), ih k hk]
  set m := i + 1
  have hmd_pos : 0 < m * d := Nat.mul_pos (Nat.succ_pos i) hd
  have hmd_ge : i + 1 ≤ m * d := Nat.le_mul_of_pos_right _ hd
  refine ⟨x ^ (m * d), ⟨⟨m * d, hmd_pos, rfl⟩, ?_⟩, ?_⟩
  · rw [← pow_add, hper_mul m (m * d) hmd_ge]
  · rintro f ⟨⟨b, hb, rfl⟩, hff⟩
    have hpow_idem : ∀ (y : M), y * y = y → ∀ k : ℕ, 0 < k → y ^ k = y := by
      intro y hy k hk
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
      induction k' with
      | zero => simp
      | succ k' ih => rw [pow_succ, ih (Nat.succ_pos _), hy]
    have h1 : (x ^ (m * d)) ^ b = x ^ (m * d) :=
      hpow_idem (x ^ (m * d)) (by rw [← pow_add, hper_mul m (m * d) hmd_ge]) b hb
    have h2 : (x ^ b) ^ (m * d) = x ^ b := hpow_idem (x ^ b) hff (m * d) hmd_pos
    rw [← h2, ← pow_mul, Nat.mul_comm, pow_mul, h1]

/-- The unique idempotent power `x^ω` of an element `x` in a finite monoid. -/
noncomputable def idempotentPow {M : Type*} [Monoid M] [Finite M] (x : M) : M :=
  Classical.choose (exists_unique_idempotent_pow x).exists

/-- Specification of `idempotentPow`: it is a positive power of `x` and is idempotent. -/
theorem idempotentPow_spec {M : Type*} [Monoid M] [Finite M] (x : M) :
    (∃ n : ℕ, 0 < n ∧ x ^ n = idempotentPow x) ∧
      idempotentPow x * idempotentPow x = idempotentPow x :=
  Classical.choose_spec (exists_unique_idempotent_pow x).exists

/-- Uniqueness characterization of `idempotentPow`. -/
theorem idempotentPow_eq_of_pow_idempotent {M : Type*} [Monoid M] [Finite M] {x e : M}
    {n : ℕ} (hn : 0 < n) (hpow : x ^ n = e) (hidem : e * e = e) :
    idempotentPow x = e :=
  (exists_unique_idempotent_pow x).unique (idempotentPow_spec x) ⟨⟨n, hn, hpow⟩, hidem⟩

/-- `x^ω` commutes with `x`. -/
theorem idempotentPow_comm {M : Type*} [Monoid M] [Finite M] (x : M) :
    idempotentPow x * x = x * idempotentPow x := by
  obtain ⟨⟨n, _, hn⟩, _⟩ := idempotentPow_spec x
  rw [← hn, ← pow_succ, ← pow_succ']

/-- A finite monoid `M` is aperiodic if `x^(ω + 1) = x^ω` for all `x ∈ M`. -/
def IsAperiodic (M : Type*) [Monoid M] [Finite M] : Prop :=
  ∀ x : M, idempotentPow x * x = idempotentPow x

private theorem pow_succ_eq_of_le {M : Type*} [Monoid M] (x : M) {n : ℕ}
    (hn : x ^ (n + 1) = x ^ n) {k : ℕ} (hk : n ≤ k) : x ^ (k + 1) = x ^ k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => simpa using hn
  | succ d ih =>
    have h1 : n + (d + 1) + 1 = (n + d + 1) + 1 := by omega
    have h2 : n + (d + 1) = n + d + 1 := by omega
    rw [h1, h2, pow_succ, ih (Nat.le_add_right n d), ← pow_succ]
    exact ih (Nat.le_add_right n d)

/-- A finite monoid is aperiodic iff every element satisfies `x^(n+1) = x^n` for some `n`. -/
theorem isAperiodic_iff_exists_pow_eq_succ {M : Type*} [Monoid M] [Finite M] :
    IsAperiodic M ↔ ∀ x : M, ∃ n : ℕ, x ^ (n + 1) = x ^ n := by
  constructor
  · intro h x
    obtain ⟨⟨n, _, hn⟩, _⟩ := idempotentPow_spec x
    refine ⟨n, ?_⟩
    rw [pow_succ, hn, h x]
  · intro h x
    obtain ⟨n, hn⟩ := h x
    have hconst : ∀ k : ℕ, n ≤ k → x ^ k = x ^ n := by
      intro k hk
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
      induction d with
      | zero => simp
      | succ d ih =>
        rw [← Nat.add_assoc, pow_succ_eq_of_le x hn (Nat.le_add_right n d),
          ih (Nat.le_add_right n d)]
    set m := max n 1
    have hm_pos : 0 < m := lt_of_lt_of_le Nat.zero_lt_one (le_max_right n 1)
    have hm_ge : n ≤ m := le_max_left n 1
    have hidem : x ^ m * x ^ m = x ^ m := by
      rw [← pow_add, hconst (m + m) (by omega), hconst m hm_ge]
    rw [idempotentPow_eq_of_pow_idempotent hm_pos rfl hidem, ← pow_succ,
      pow_succ_eq_of_le x hn hm_ge]

/-- A finite monoid is aperiodic if and only if it is `H`-trivial (Preliminaries, Section 2). -/
theorem isAperiodic_iff_isHTrivial {M : Type*} [Monoid M] [Finite M] :
    IsAperiodic M ↔ IsHTrivial M := by
  constructor
  · intro hap x y ⟨hR, hL⟩
    have hy_in : y ∈ rightPrincipal x := hR.symm ▸ ⟨1, mul_one y⟩
    obtain ⟨u, hu⟩ := hy_in
    have hL_in : y ∈ leftPrincipal x := hL.symm ▸ ⟨1, one_mul y⟩
    obtain ⟨a, ha⟩ := hL_in
    have hx_inL : x ∈ leftPrincipal y := hL ▸ ⟨1, one_mul x⟩
    obtain ⟨b, hb⟩ := hx_inL
    have hshift : ∀ k : ℕ, a ^ k * x = x * u ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', mul_assoc, ih, ← mul_assoc, ha, ← hu, mul_assoc, ← pow_succ']
    obtain ⟨⟨n, _, hn⟩, _⟩ := idempotentPow_spec u
    have hau : a ^ n * x = x * idempotentPow u := by rw [hshift n, hn]
    have hau1 : a ^ (n + 1) * x = x * (idempotentPow u * u) := by
      rw [hshift (n + 1), pow_succ, hn]
    rw [hap u] at hau1
    have hba_cancel : ∀ k : ℕ, b ^ k * (a ^ k * x) = x := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        calc
          b ^ (k + 1) * (a ^ (k + 1) * x)
              = b ^ k * (b * (a * (a ^ k * x))) := by
                rw [pow_succ, pow_succ', mul_assoc, mul_assoc]
          _ = b ^ k * (b * (a * (x * u ^ k))) := by rw [hshift k]
          _ = b ^ k * (b * (y * u ^ k)) := by rw [← mul_assoc a, ha]
          _ = b ^ k * (x * u ^ k) := by rw [← mul_assoc b, hb]
          _ = b ^ k * (a ^ k * x) := by rw [← hshift k]
          _ = x := ih
    have hxy : y = b ^ n * (a ^ (n + 1) * x) := by
      calc
        y = x * u := hu.symm
        _ = (b ^ n * (a ^ n * x)) * u := by rw [hba_cancel n]
        _ = b ^ n * ((a ^ n * x) * u) := by rw [mul_assoc]
        _ = b ^ n * ((x * u ^ n) * u) := by rw [hshift n]
        _ = b ^ n * (x * u ^ (n + 1)) := by rw [mul_assoc, ← pow_succ]
        _ = b ^ n * (a ^ (n + 1) * x) := by rw [← hshift (n + 1)]
    calc
      x = b ^ n * (a ^ n * x) := (hba_cancel n).symm
      _ = b ^ n * (a ^ (n + 1) * x) := by rw [hau, ← hau1]
      _ = y := hxy.symm
  · intro htriv x
    have hR : GreenR (idempotentPow x * x) (idempotentPow x) := by
      ext z
      constructor
      · rintro ⟨t, rfl⟩
        exact ⟨x * t, by rw [mul_assoc]⟩
      · rintro ⟨t, rfl⟩
        obtain ⟨⟨n, hn, hpow⟩, hidem⟩ := idempotentPow_spec x
        obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
        refine ⟨x ^ n' * t, ?_⟩
        calc
          idempotentPow x * x * (x ^ n' * t)
              = idempotentPow x * (x * x ^ n') * t := by simp only [mul_assoc]
          _ = idempotentPow x * idempotentPow x * t := by rw [← pow_succ', hpow]
          _ = idempotentPow x * t := by rw [hidem]
    have hL : GreenL (idempotentPow x * x) (idempotentPow x) := by
      ext z
      constructor
      · rintro ⟨t, rfl⟩
        refine ⟨t * x, ?_⟩
        rw [idempotentPow_comm, mul_assoc]
      · rintro ⟨t, rfl⟩
        obtain ⟨⟨n, hn, hpow⟩, hidem⟩ := idempotentPow_spec x
        obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
        refine ⟨t * x ^ n', ?_⟩
        calc
          t * x ^ n' * (idempotentPow x * x)
              = t * (x ^ n' * x) * idempotentPow x := by
                rw [idempotentPow_comm]; simp only [mul_assoc]
          _ = t * (idempotentPow x * idempotentPow x) := by
                rw [← pow_succ, hpow, mul_assoc]
          _ = t * idempotentPow x := by rw [hidem]
    exact htriv _ _ ⟨hR, hL⟩

/-- Aperiodicity is preserved under monoid division. -/
theorem isAperiodic_of_divides {M N : Type*} [Monoid M] [Monoid N] [Finite M] [Finite N]
    (hdiv : Divides M N) (hN : IsAperiodic N) : IsAperiodic M := by
  rw [isAperiodic_iff_exists_pow_eq_succ] at hN ⊢
  rcases hdiv with ⟨S, φ, hφ⟩
  intro x
  obtain ⟨s, rfl⟩ := hφ x
  obtain ⟨n, hn⟩ := hN s.1
  refine ⟨n, ?_⟩
  have hs : s ^ (n + 1) = s ^ n := by
    ext
    simpa using hn
  rw [← map_pow, ← map_pow, hs]

/-- `H`-triviality is preserved under monoid division for finite monoids. -/
theorem isHTrivial_of_divides {M N : Type*} [Monoid M] [Monoid N] [Finite M] [Finite N]
    (hdiv : Divides M N) (hN : IsHTrivial N) : IsHTrivial M :=
  isAperiodic_iff_isHTrivial.mp (isAperiodic_of_divides hdiv (isAperiodic_iff_isHTrivial.mpr hN))

/-- The product of finite aperiodic monoids is aperiodic. -/
theorem isAperiodic_prod {M N : Type*} [Monoid M] [Monoid N] [Finite M] [Finite N]
    (hM : IsAperiodic M) (hN : IsAperiodic N) : IsAperiodic (M × N) := by
  rw [isAperiodic_iff_exists_pow_eq_succ] at hM hN ⊢
  rintro ⟨x, y⟩
  obtain ⟨m, hm⟩ := hM x
  obtain ⟨n, hn⟩ := hN y
  refine ⟨max m n, ?_⟩
  ext
  · exact pow_succ_eq_of_le x hm (le_max_left m n)
  · exact pow_succ_eq_of_le y hn (le_max_right m n)

/-- A nonempty two-sided ideal in a monoid `M`. -/
def IsTwoSidedIdeal {M : Type*} [Monoid M] (I : Set M) : Prop :=
  I.Nonempty ∧ ∀ a ∈ I, ∀ x : M, x * a ∈ I ∧ a * x ∈ I

/-- Characterization of `IsTwoSidedIdeal`. -/
theorem isTwoSidedIdeal_iff {M : Type*} [Monoid M] {I : Set M} :
    IsTwoSidedIdeal I ↔ I.Nonempty ∧ ∀ a ∈ I, ∀ x : M, x * a ∈ I ∧ a * x ∈ I :=
  Iff.rfl

/-- A nonempty right ideal in a monoid `M`. -/
def IsRightIdeal {M : Type*} [Monoid M] (R : Set M) : Prop :=
  R.Nonempty ∧ ∀ a ∈ R, ∀ x : M, a * x ∈ R

/-- A nonempty left ideal in a monoid `M`. -/
def IsLeftIdeal {M : Type*} [Monoid M] (L : Set M) : Prop :=
  L.Nonempty ∧ ∀ a ∈ L, ∀ x : M, x * a ∈ L

/-- A minimal right ideal of `M`. -/
def IsMinimalRightIdeal {M : Type*} [Monoid M] (R : Set M) : Prop :=
  IsRightIdeal R ∧ ∀ R', IsRightIdeal R' → R' ⊆ R → R' = R

/-- A minimal left ideal of `M`. -/
def IsMinimalLeftIdeal {M : Type*} [Monoid M] (L : Set M) : Prop :=
  IsLeftIdeal L ∧ ∀ L', IsLeftIdeal L' → L' ⊆ L → L' = L

/-- The kernel (unique minimal two-sided ideal) of a monoid `M`. -/
def kernel (M : Type*) [Monoid M] : Set M :=
  ⋂ (I : Set M) (_ : IsTwoSidedIdeal I), I

/-- The kernel is contained in every nonempty two-sided ideal. -/
theorem kernel_subset_of_isTwoSidedIdeal {M : Type*} [Monoid M] {I : Set M}
    (hI : IsTwoSidedIdeal I) : kernel M ⊆ I :=
  fun _ hx ↦ Set.mem_iInter₂.mp hx I hI

private theorem exists_mem_finset_twoSidedIdeals {M : Type*} [Monoid M] (F : Finset (Finset M))
    (hF : ∀ s ∈ F, IsTwoSidedIdeal (s : Set M)) :
    ∃ m : M, ∀ s ∈ F, m ∈ s := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | @insert s t hst ih =>
    obtain ⟨m, hm⟩ := ih (fun u hu ↦ hF u (Finset.mem_insert_of_mem hu))
    have hs := hF s (Finset.mem_insert_self s t)
    obtain ⟨a, ha⟩ := hs.1
    refine ⟨a * m, fun u hu ↦ ?_⟩
    rcases Finset.mem_insert.mp hu with rfl | hut
    · exact (hs.2 a ha m).2
    · exact ((hF u (Finset.mem_insert_of_mem hut)).2 m (hm u hut) a).1

/-- In any finite monoid `M`, the kernel is a nonempty two-sided ideal. -/
theorem kernel_isTwoSidedIdeal (M : Type*) [Monoid M] [Finite M] :
    IsTwoSidedIdeal (kernel M) := by
  classical
  let _ : Fintype M := Fintype.ofFinite M
  let F : Finset (Finset M) := Finset.univ.filter fun s : Finset M ↦ IsTwoSidedIdeal (s : Set M)
  obtain ⟨m, hm⟩ := exists_mem_finset_twoSidedIdeals F (fun s hs ↦ (Finset.mem_filter.mp hs).2)
  refine ⟨⟨m, ?_⟩, ?_⟩
  · refine Set.mem_iInter₂.mpr fun I hI ↦ ?_
    let s : Finset M := Set.toFinset I
    have hs_mem : s ∈ F := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simpa [s] using hI
    have hms : m ∈ s := hm s hs_mem
    simpa [s] using hms
  · intro a ha x
    refine ⟨Set.mem_iInter₂.mpr fun I hI ↦ (hI.2 a (Set.mem_iInter₂.mp ha I hI) x).1,
      Set.mem_iInter₂.mpr fun I hI ↦ (hI.2 a (Set.mem_iInter₂.mp ha I hI) x).2⟩

/-- Any nonempty two-sided ideal contained in the kernel equals the kernel. -/
theorem eq_kernel_of_isTwoSidedIdeal_subset {M : Type*} [Monoid M] {I : Set M}
    (hI : IsTwoSidedIdeal I) (hsub : I ⊆ kernel M) : I = kernel M :=
  Set.Subset.antisymm hsub (kernel_subset_of_isTwoSidedIdeal hI)

/-- For any element `m` in the kernel of `M`, `kernel M = M m M`. -/
theorem kernel_eq_twoSidedPrincipal {M : Type*} [Monoid M] [Finite M] {m : M}
    (hm : m ∈ kernel M) : kernel M = {z : M | ∃ a b : M, a * m * b = z} := by
  have hK := kernel_isTwoSidedIdeal M
  have hI : IsTwoSidedIdeal {z : M | ∃ a b : M, a * m * b = z} := by
    refine ⟨⟨m, 1, 1, by simp⟩, ?_⟩
    rintro z ⟨a, b, rfl⟩ x
    exact ⟨⟨x * a, b, by simp only [mul_assoc]⟩, ⟨a, b * x, by simp only [mul_assoc]⟩⟩
  have hsub : {z : M | ∃ a b : M, a * m * b = z} ⊆ kernel M := by
    rintro z ⟨a, b, rfl⟩
    exact (hK.2 _ (hK.2 m hm a).1 b).2
  exact (eq_kernel_of_isTwoSidedIdeal_subset hI hsub).symm

/-- Every finite monoid has a minimal right ideal contained in any given right ideal. -/
theorem exists_minimalRightIdeal_subset {M : Type*} [Monoid M] [Finite M] {R : Set M}
    (hR : IsRightIdeal R) : ∃ R₀, IsMinimalRightIdeal R₀ ∧ R₀ ⊆ R := by
  classical
  let _ : Fintype M := Fintype.ofFinite M
  let P : ℕ → Prop := fun k ↦ ∃ R₀ : Finset M, R₀.card = k ∧ IsRightIdeal (R₀ : Set M) ∧
    (R₀ : Set M) ⊆ R
  have hex : ∃ k, P k := ⟨R.toFinset.card, R.toFinset, rfl, by simpa using hR, by simp⟩
  obtain ⟨R₀, hcard, hR₀_ideal, hR₀_sub⟩ := Nat.find_spec hex
  refine ⟨(R₀ : Set M), ⟨hR₀_ideal, ?_⟩, hR₀_sub⟩
  intro R' hR' hsub
  have hfin : R'.toFinset ⊆ R₀ := fun x hx ↦ Finset.mem_coe.mp (hsub (Set.mem_toFinset.mp hx))
  have hge : R₀.card ≤ R'.toFinset.card := by
    rw [hcard]
    exact Nat.find_min' hex ⟨R'.toFinset, rfl, by simpa using hR',
      by simpa using hsub.trans hR₀_sub⟩
  have heq : R'.toFinset = R₀ := Finset.eq_of_subset_of_card_le hfin hge
  ext x
  rw [← Set.mem_toFinset, heq, Finset.mem_coe]

/-- Left multiplication preserves minimal right ideals. -/
theorem mul_minimalRightIdeal {M : Type*} [Monoid M] {R : Set M}
    (hR : IsMinimalRightIdeal R) (s : M) :
    IsMinimalRightIdeal ((s * ·) '' R) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · obtain ⟨r, hr⟩ := hR.1.1
    exact ⟨s * r, r, hr, rfl⟩
  · rintro _ ⟨r, hr, rfl⟩ x
    exact ⟨r * x, hR.1.2 r hr x, (mul_assoc s r x).symm⟩
  · intro R' hR' hsub
    let T : Set M := {r ∈ R | s * r ∈ R'}
    have hT_ideal : IsRightIdeal T := by
      refine ⟨?_, ?_⟩
      · obtain ⟨y, hy⟩ := hR'.1
        obtain ⟨r, hr, rfl⟩ := hsub hy
        exact ⟨r, hr, hy⟩
      · rintro r ⟨hr, hsr⟩ x
        refine ⟨hR.1.2 r hr x, ?_⟩
        rw [← mul_assoc]
        exact hR'.2 (s * r) hsr x
    have hTR : T = R := hR.2 T hT_ideal (fun _ h ↦ h.1)
    apply Set.Subset.antisymm hsub
    rintro _ ⟨r, hr, rfl⟩
    exact (hTR ▸ hr).2

/-- For any element `m` in the kernel of a finite monoid `M`, `mM` is a minimal right ideal. -/
theorem rightPrincipal_isMinimal_of_mem_kernel {M : Type*} [Monoid M] [Finite M] {m : M}
    (hm : m ∈ kernel M) : IsMinimalRightIdeal (rightPrincipal m) := by
  have hK := kernel_isTwoSidedIdeal M
  have hRp : IsRightIdeal (rightPrincipal m) :=
    ⟨⟨m, 1, mul_one m⟩, fun _ ⟨t, ht⟩ x ↦ ⟨t * x, by rw [← ht, mul_assoc]⟩⟩
  obtain ⟨R₀, hR₀_min, hR₀_sub⟩ := exists_minimalRightIdeal_subset hRp
  have hMR₀ : IsTwoSidedIdeal {z : M | ∃ s : M, ∃ r ∈ R₀, s * r = z} := by
    refine ⟨?_, ?_⟩
    · obtain ⟨r, hr⟩ := hR₀_min.1.1
      exact ⟨r, 1, r, hr, one_mul r⟩
    · rintro _ ⟨s, r, hr, rfl⟩ x
      exact ⟨⟨x * s, r, hr, by rw [mul_assoc]⟩,
        ⟨s, r * x, hR₀_min.1.2 r hr x, by rw [mul_assoc]⟩⟩
  have hMR₀_sub : {z : M | ∃ s : M, ∃ r ∈ R₀, s * r = z} ⊆ kernel M := by
    rintro _ ⟨s, r, hr, rfl⟩
    obtain ⟨t, rfl⟩ := hR₀_sub hr
    exact (hK.2 _ (hK.2 m hm t).2 s).1
  have hMR₀_eq : {z : M | ∃ s : M, ∃ r ∈ R₀, s * r = z} = kernel M :=
    eq_kernel_of_isTwoSidedIdeal_subset hMR₀ hMR₀_sub
  have hm_in : m ∈ {z : M | ∃ s : M, ∃ r ∈ R₀, s * r = z} := hMR₀_eq.symm ▸ hm
  obtain ⟨s, r₀, hr₀, hs⟩ := hm_in
  have hsub_sR₀ : rightPrincipal m ⊆ (s * ·) '' R₀ := by
    rintro _ ⟨t, rfl⟩
    refine ⟨r₀ * t, hR₀_min.1.2 r₀ hr₀ t, ?_⟩
    change s * (r₀ * t) = m * t
    rw [← mul_assoc, hs]
  have hsR₀_min := mul_minimalRightIdeal hR₀_min s
  have heq : rightPrincipal m = (s * ·) '' R₀ := hsR₀_min.2 _ hRp hsub_sR₀
  rw [heq]
  exact hsR₀_min

/-- Every finite monoid has a minimal left ideal contained in any given left ideal. -/
theorem exists_minimalLeftIdeal_subset {M : Type*} [Monoid M] [Finite M] {L : Set M}
    (hL : IsLeftIdeal L) : ∃ L₀, IsMinimalLeftIdeal L₀ ∧ L₀ ⊆ L := by
  classical
  let _ : Fintype M := Fintype.ofFinite M
  let P : ℕ → Prop := fun k ↦ ∃ L₀ : Finset M, L₀.card = k ∧ IsLeftIdeal (L₀ : Set M) ∧
    (L₀ : Set M) ⊆ L
  have hex : ∃ k, P k := ⟨L.toFinset.card, L.toFinset, rfl, by simpa using hL, by simp⟩
  obtain ⟨L₀, hcard, hL₀_ideal, hL₀_sub⟩ := Nat.find_spec hex
  refine ⟨(L₀ : Set M), ⟨hL₀_ideal, ?_⟩, hL₀_sub⟩
  intro L' hL' hsub
  have hfin : L'.toFinset ⊆ L₀ := fun x hx ↦ Finset.mem_coe.mp (hsub (Set.mem_toFinset.mp hx))
  have hge : L₀.card ≤ L'.toFinset.card := by
    rw [hcard]
    exact Nat.find_min' hex ⟨L'.toFinset, rfl, by simpa using hL',
      by simpa using hsub.trans hL₀_sub⟩
  have heq : L'.toFinset = L₀ := Finset.eq_of_subset_of_card_le hfin hge
  ext x
  rw [← Set.mem_toFinset, heq, Finset.mem_coe]

/-- Right multiplication preserves minimal left ideals. -/
theorem mul_minimalLeftIdeal {M : Type*} [Monoid M] {L : Set M}
    (hL : IsMinimalLeftIdeal L) (s : M) :
    IsMinimalLeftIdeal ((· * s) '' L) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · obtain ⟨r, hr⟩ := hL.1.1
    exact ⟨r * s, r, hr, rfl⟩
  · rintro _ ⟨r, hr, rfl⟩ x
    exact ⟨x * r, hL.1.2 r hr x, mul_assoc x r s⟩
  · intro L' hL' hsub
    let T : Set M := {r ∈ L | r * s ∈ L'}
    have hT_ideal : IsLeftIdeal T := by
      refine ⟨?_, ?_⟩
      · obtain ⟨y, hy⟩ := hL'.1
        obtain ⟨r, hr, rfl⟩ := hsub hy
        exact ⟨r, hr, hy⟩
      · rintro r ⟨hr, hrs⟩ x
        refine ⟨hL.1.2 r hr x, ?_⟩
        rw [mul_assoc]
        exact hL'.2 (r * s) hrs x
    have hTL : T = L := hL.2 T hT_ideal (fun _ h ↦ h.1)
    apply Set.Subset.antisymm hsub
    rintro _ ⟨r, hr, rfl⟩
    exact (hTL ▸ hr).2

/-- For any element `m` in the kernel of a finite monoid `M`, `Mm` is a minimal left ideal. -/
theorem leftPrincipal_isMinimal_of_mem_kernel {M : Type*} [Monoid M] [Finite M] {m : M}
    (hm : m ∈ kernel M) : IsMinimalLeftIdeal (leftPrincipal m) := by
  have hK := kernel_isTwoSidedIdeal M
  have hLp : IsLeftIdeal (leftPrincipal m) :=
    ⟨⟨m, 1, one_mul m⟩, fun _ ⟨t, ht⟩ x ↦ ⟨x * t, by rw [← ht, mul_assoc]⟩⟩
  obtain ⟨L₀, hL₀_min, hL₀_sub⟩ := exists_minimalLeftIdeal_subset hLp
  have hL₀M : IsTwoSidedIdeal {z : M | ∃ r ∈ L₀, ∃ s : M, r * s = z} := by
    refine ⟨?_, ?_⟩
    · obtain ⟨r, hr⟩ := hL₀_min.1.1
      exact ⟨r, r, hr, 1, mul_one r⟩
    · rintro _ ⟨r, hr, s, rfl⟩ x
      exact ⟨⟨x * r, hL₀_min.1.2 r hr x, s, by rw [mul_assoc]⟩,
        ⟨r, hr, s * x, by rw [mul_assoc]⟩⟩
  have hL₀M_sub : {z : M | ∃ r ∈ L₀, ∃ s : M, r * s = z} ⊆ kernel M := by
    rintro _ ⟨r, hr, s, rfl⟩
    obtain ⟨t, rfl⟩ := hL₀_sub hr
    exact (hK.2 _ (hK.2 m hm t).1 s).2
  have hL₀M_eq : {z : M | ∃ r ∈ L₀, ∃ s : M, r * s = z} = kernel M :=
    eq_kernel_of_isTwoSidedIdeal_subset hL₀M hL₀M_sub
  have hm_in : m ∈ {z : M | ∃ r ∈ L₀, ∃ s : M, r * s = z} := hL₀M_eq.symm ▸ hm
  obtain ⟨r₀, hr₀, s, hs⟩ := hm_in
  have hsub_L₀s : leftPrincipal m ⊆ (· * s) '' L₀ := by
    rintro _ ⟨t, rfl⟩
    refine ⟨t * r₀, hL₀_min.1.2 r₀ hr₀ t, ?_⟩
    change t * r₀ * s = t * m
    rw [mul_assoc, hs]
  have hL₀s_min := mul_minimalLeftIdeal hL₀_min s
  have heq : leftPrincipal m = (· * s) '' L₀ := hL₀s_min.2 _ hLp hsub_L₀s
  rw [heq]
  exact hL₀s_min

/-- Two minimal right ideals are either equal or disjoint. -/
theorem minimalRightIdeal_disjoint_of_ne {M : Type*} [Monoid M] {R₁ R₂ : Set M}
    (h₁ : IsMinimalRightIdeal R₁) (h₂ : IsMinimalRightIdeal R₂) (hne : R₁ ≠ R₂) :
    Disjoint R₁ R₂ := by
  rw [Set.disjoint_iff]
  intro x ⟨hx₁, hx₂⟩
  have hI : IsRightIdeal (R₁ ∩ R₂) :=
    ⟨⟨x, hx₁, hx₂⟩, fun a ⟨ha₁, ha₂⟩ t ↦ ⟨h₁.1.2 a ha₁ t, h₂.1.2 a ha₂ t⟩⟩
  have heq₁ : R₁ ∩ R₂ = R₁ := h₁.2 _ hI Set.inter_subset_left
  have heq₂ : R₁ ∩ R₂ = R₂ := h₂.2 _ hI Set.inter_subset_right
  exact hne (heq₁.symm.trans heq₂)

/-- Two minimal left ideals are either equal or disjoint. -/
theorem minimalLeftIdeal_disjoint_of_ne {M : Type*} [Monoid M] {L₁ L₂ : Set M}
    (h₁ : IsMinimalLeftIdeal L₁) (h₂ : IsMinimalLeftIdeal L₂) (hne : L₁ ≠ L₂) :
    Disjoint L₁ L₂ := by
  rw [Set.disjoint_iff]
  intro x ⟨hx₁, hx₂⟩
  have hI : IsLeftIdeal (L₁ ∩ L₂) :=
    ⟨⟨x, hx₁, hx₂⟩, fun a ⟨ha₁, ha₂⟩ t ↦ ⟨h₁.1.2 a ha₁ t, h₂.1.2 a ha₂ t⟩⟩
  have heq₁ : L₁ ∩ L₂ = L₁ := h₁.2 _ hI Set.inter_subset_left
  have heq₂ : L₁ ∩ L₂ = L₂ := h₂.2 _ hI Set.inter_subset_right
  exact hne (heq₁.symm.trans heq₂)

/-- For any element `m` in the kernel of a finite monoid `M`, `H_m = mM ∩ Mm`. -/
theorem greenHClass_eq_inter_of_mem_kernel {M : Type*} [Monoid M] [Finite M] {m : M}
    (hm : m ∈ kernel M) :
    greenHClass m = rightPrincipal m ∩ leftPrincipal m := by
  have hRmin := rightPrincipal_isMinimal_of_mem_kernel hm
  have hLmin := leftPrincipal_isMinimal_of_mem_kernel hm
  ext x
  constructor
  · rintro ⟨hR, hL⟩
    exact ⟨hR ▸ ⟨1, mul_one x⟩, hL ▸ ⟨1, one_mul x⟩⟩
  · rintro ⟨hxR, hxL⟩
    have hxRp : IsRightIdeal (rightPrincipal x) :=
      ⟨⟨x, 1, mul_one x⟩, fun _ ⟨t, ht⟩ y ↦ ⟨t * y, by rw [← ht, mul_assoc]⟩⟩
    have hxLp : IsLeftIdeal (leftPrincipal x) :=
      ⟨⟨x, 1, one_mul x⟩, fun _ ⟨t, ht⟩ y ↦ ⟨y * t, by rw [← ht, mul_assoc]⟩⟩
    have hsubR : rightPrincipal x ⊆ rightPrincipal m := by
      obtain ⟨t, rfl⟩ := hxR
      rintro _ ⟨u, rfl⟩
      exact ⟨t * u, (mul_assoc m t u).symm⟩
    have hsubL : leftPrincipal x ⊆ leftPrincipal m := by
      obtain ⟨t, rfl⟩ := hxL
      rintro _ ⟨u, rfl⟩
      exact ⟨u * t, mul_assoc u t m⟩
    exact ⟨(hRmin.2 _ hxRp hsubR).symm, (hLmin.2 _ hxLp hsubL).symm⟩

/-- Every `H`-class in the kernel is closed under multiplication. -/
theorem greenHClass_mul_mem_of_mem_kernel {M : Type*} [Monoid M] [Finite M] {m x y : M}
    (hm : m ∈ kernel M) (hx : x ∈ greenHClass m) (hy : y ∈ greenHClass m) :
    x * y ∈ greenHClass m := by
  rw [greenHClass_eq_inter_of_mem_kernel hm] at hx hy ⊢
  obtain ⟨u, rfl⟩ := hx.1
  obtain ⟨v, hv⟩ := hy.2
  refine ⟨⟨u * y, (mul_assoc m u y).symm⟩, ?_⟩
  rw [← hv]
  exact ⟨m * u * v, by simp only [mul_assoc]⟩

/-- Multiplication on both sides preserves Green's `H`-relation in the kernel. -/
theorem greenH_mul_of_mem_kernel {M : Type*} [Monoid M] [Finite M] {m n : M}
    (hm : m ∈ kernel M) (hmn : GreenH m n) (c d : M) :
    GreenH (c * m * d) (c * n * d) := by
  have hK := kernel_isTwoSidedIdeal M
  have hcmd : c * m * d ∈ kernel M := (hK.2 _ (hK.2 m hm c).1 d).2
  change c * n * d ∈ greenHClass (c * m * d)
  rw [greenHClass_eq_inter_of_mem_kernel hcmd]
  have hn_in : n ∈ rightPrincipal m ∩ leftPrincipal m :=
    (greenHClass_eq_inter_of_mem_kernel hm) ▸ hmn
  have hcmM_min : IsMinimalRightIdeal (rightPrincipal (c * m)) :=
    rightPrincipal_isMinimal_of_mem_kernel (hK.2 m hm c).1
  have hmd_min : IsMinimalLeftIdeal (leftPrincipal (m * d)) :=
    leftPrincipal_isMinimal_of_mem_kernel (hK.2 m hm d).2
  have hcmd_sub_cm : rightPrincipal (c * m * d) ⊆ rightPrincipal (c * m) := by
    rintro _ ⟨t, rfl⟩
    exact ⟨d * t, by simp only [mul_assoc]⟩
  have hcmd_eq_cm : rightPrincipal (c * m * d) = rightPrincipal (c * m) :=
    hcmM_min.2 _ (rightPrincipal_isMinimal_of_mem_kernel hcmd).1 hcmd_sub_cm
  have hcmd_sub_md : leftPrincipal (c * m * d) ⊆ leftPrincipal (m * d) := by
    rintro _ ⟨t, rfl⟩
    exact ⟨t * c, by simp only [mul_assoc]⟩
  have hcmd_eq_md : leftPrincipal (c * m * d) = leftPrincipal (m * d) :=
    hmd_min.2 _ (leftPrincipal_isMinimal_of_mem_kernel hcmd).1 hcmd_sub_md
  constructor
  · rw [hcmd_eq_cm]
    obtain ⟨u, rfl⟩ := hn_in.1
    exact ⟨u * d, by simp only [mul_assoc]⟩
  · rw [hcmd_eq_md]
    obtain ⟨v, hv⟩ := hn_in.2
    rw [← hv]
    exact ⟨c * v, by simp only [mul_assoc]⟩

/-- Key algebraic lemma for Theorem 3.5 (`thm:algsf`): for `H`-equivalent elements `m, n` in the
kernel of a finite monoid `M`, there exist `k ≥ 1` and `x ∈ M` with `m^k * x * m = n`. -/
theorem exists_pow_mul_eq_of_greenH_mem_kernel {M : Type*} [Monoid M] [Finite M] {m n : M}
    (hm : m ∈ kernel M) (hmn : GreenH m n) :
    ∃ (k : ℕ), 0 < k ∧ ∃ x : M, m ^ k * x * m = n := by
  obtain ⟨⟨k, hk_pos, hk_pow⟩, hidem⟩ := idempotentPow_spec m
  set e := idempotentPow m
  have hpow_mem : ∀ j : ℕ, 0 < j → m ^ j ∈ greenHClass m := by
    intro j hj
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
    induction j' with
    | zero =>
      change GreenH m (m ^ 1)
      rw [pow_one]
      exact greenH_refl m
    | succ j' ih =>
      rw [pow_succ]
      exact greenHClass_mul_mem_of_mem_kernel hm (ih (Nat.succ_pos _)) (greenH_refl m)
  have he_mem : e ∈ greenHClass m := hk_pow ▸ hpow_mem k hk_pos
  have hen : GreenH e n := greenH_trans (greenH_symm he_mem) hmn
  have hn_in_eM : n ∈ rightPrincipal e := hen.1.symm ▸ ⟨1, mul_one n⟩
  obtain ⟨t, rfl⟩ := hn_in_eM
  have hn_in_Mm : e * t ∈ leftPrincipal m := hmn.2.symm ▸ ⟨1, one_mul (e * t)⟩
  obtain ⟨x, hx⟩ := hn_in_Mm
  refine ⟨k, hk_pos, x, ?_⟩
  rw [hk_pow, mul_assoc, hx, ← mul_assoc, hidem]


end Papers.arxiv_2506_14134
