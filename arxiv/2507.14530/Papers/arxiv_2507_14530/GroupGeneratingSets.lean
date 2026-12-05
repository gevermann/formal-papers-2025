module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanga Bavuma, Francesco G. Russo, Stefano
   Spessato, "On the subdirect product of graph bundles", arXiv:2507.14530,
   https://arxiv.org/abs/2507.14530, DOI: https://doi.org/10.1007/s10986-026-09716-3. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_14530.GroupSubdirect
public import PaperLib.GroupTheory.GeometricGroupTheory.WordMetric

import Mathlib.GroupTheory.Perm.Sign

/-!
# Symmetric, Transversal, and Admissible Generating Sets

Formalization of symmetric, transversal, and admissible generating sets for group epimorphisms from
Yanga Bavuma, Francesco G. Russo, and Stefano Spessato, *On the subdirect product of graph bundles*
(`arXiv:2507.14530`, `main.tex`, Section 5.2, lines 1327–1351),
inside `namespace Papers.arxiv_2507_14530`.

## Main declarations

- **Symmetric, transversal, and admissible generating sets**: `IsSymmGenSet`, `isSymmGenSet_iff`,
  `IsTransversalSection`, `isTransversalSection_iff`, `IsAdmissibleGenSet`,
  `isAdmissibleGenSet_iff`, `IsAdmissibleGenSet.mem_of_conj_inv_mem`, `inducedGenSet`,
  `isSymmGenSet_inducedGenSet`, `closure_inducedGenSet_eq_top`.
- **Bridge to canonical `Group.IsSymmetricGeneratingSet`**:
  `isSymmetricGeneratingSet_of_isSymmGenSet`, `isSymmetricGeneratingSet_inducedGenSet`.
- **Existence criterion and counterexample**:
  - `exists_isTransversalSection_iff`: exact involution-lifting characterization for the existence
    of a symmetric transversal section along a surjective group homomorphism.
  - `zmod4ToZMod2`, `surjective_zmod4ToZMod2`, `isSymmGenSet_singleton_ofAdd_one_zmod2`,
    `closure_singleton_ofAdd_one_zmod2_eq_top`, `not_exists_isTransversalSection_zmod4_to_zmod2`:
    explicit counterexample on $\mathbb{Z}/4\mathbb{Z} \twoheadrightarrow \mathbb{Z}/2\mathbb{Z}$
    with $S_1 = \{1\}$.
  - `exists_nonabelian_transversalSection_witness`: non-abelian joint intended-domain
    non-vacuity witness on `Equiv.Perm (Fin 3) →* ℤˣ`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2507.14530`, lines 1327–1351):
-  (lines 1330–1340): `IsSymmGenSet`, `IsTransversalSection`,
  `IsAdmissibleGenSet`, `inducedGenSet`, `isSymmGenSet_inducedGenSet`,
  `closure_inducedGenSet_eq_top`, and bridges to `Group.IsSymmetricGeneratingSet`.

## Formalization notes

- Lines 1345–1348 (`main.tex`): the first observation claims that for every surjective group
  homomorphism $\varphi : A \to B$ and symmetric generating set $S_1$ of $B$, there exists an
  $S_1$-transversal section $\widetilde{S}_1$ of $\varphi$ (and line 1348 misprints
  $\widetilde{s}_j^{-1} = \widetilde{s}_i^{-1}$ for $\widetilde{s}_j = \widetilde{s}_i^{-1}$).
  In fact, a symmetric transversal section exists if and only if every involution $s \in S_1$
  ($s^{-1} = s$) admits a lift $a \in A$ with $\varphi(a) = s$ and $a^{-1} = a$
  (`exists_isTransversalSection_iff`). On the canonical surjection
  $\mathbb{Z}/4\mathbb{Z} \twoheadrightarrow \mathbb{Z}/2\mathbb{Z}$ with symmetric generating set
  $S_1 = \{1\}$, no symmetric transversal section exists
  (`not_exists_isTransversalSection_zmod4_to_zmod2`).
-/

@[expose] public section

namespace Papers.arxiv_2507_14530

section SymmGenSet

variable {G : Type*} [Group G]

/-- A subset `S` of a group `G` is a symmetric identity-free set if `1 ∉ S` and `S` is closed
under taking inverses. -/
def IsSymmGenSet (S : Set G) : Prop :=
  1 ∉ S ∧ ∀ s ∈ S, s⁻¹ ∈ S

@[simp, grind =]
theorem isSymmGenSet_iff (S : Set G) : IsSymmGenSet S ↔ 1 ∉ S ∧ ∀ s ∈ S, s⁻¹ ∈ S :=
  Iff.rfl

/-- An element of a symmetric identity-free set cannot be the identity `1`. -/
theorem IsSymmGenSet.one_notMem {S : Set G} (hS : IsSymmGenSet S) : 1 ∉ S :=
  hS.1

/-- A symmetric identity-free set is closed under taking inverses. -/
theorem IsSymmGenSet.inv_mem {S : Set G} (hS : IsSymmGenSet S) {s : G} (hs : s ∈ S) :
    s⁻¹ ∈ S :=
  hS.2 s hs

/-- Bridge to canonical `Group.IsSymmetricGeneratingSet`: an `IsSymmGenSet` that generates `⊤` is
a `Group.IsSymmetricGeneratingSet`. -/
theorem isSymmetricGeneratingSet_of_isSymmGenSet {S : Set G} (hS : IsSymmGenSet S)
    (hgen : Subgroup.closure S = ⊤) : Group.IsSymmetricGeneratingSet S := by
  refine ⟨Set.ext fun s ↦ ⟨fun hs ↦ ?_, fun hs ↦ hS.inv_mem hs⟩, hgen⟩
  simpa using hS.inv_mem hs

end SymmGenSet

section TransversalSection

variable {A B : Type*} [Group A] [Group B]

/-- A subset `S₁_tilde` of `A` is an `S₁`-transversal section of `φ : A →* B` if `S₁_tilde` is
symmetric (`IsSymmGenSet S₁_tilde`) and `φ` maps `S₁_tilde` bijectively onto `S₁`. -/
def IsTransversalSection (φ : A →* B) (S₁ : Set B) (S₁_tilde : Set A) : Prop :=
  IsSymmGenSet S₁_tilde ∧ Set.BijOn φ S₁_tilde S₁

@[simp, grind =]
theorem isTransversalSection_iff (φ : A →* B) (S₁ : Set B) (S₁_tilde : Set A) :
    IsTransversalSection φ S₁ S₁_tilde ↔ IsSymmGenSet S₁_tilde ∧ Set.BijOn φ S₁_tilde S₁ :=
  Iff.rfl

/-- A transversal section satisfies `IsSymmGenSet`. -/
theorem IsTransversalSection.isSymmGenSet {φ : A →* B} {S₁ : Set B} {S₁_tilde : Set A}
    (h : IsTransversalSection φ S₁ S₁_tilde) : IsSymmGenSet S₁_tilde :=
  h.1

/-- The homomorphism `φ` maps a transversal section `S₁_tilde` bijectively onto `S₁`. -/
theorem IsTransversalSection.bijOn {φ : A →* B} {S₁ : Set B} {S₁_tilde : Set A}
    (h : IsTransversalSection φ S₁ S₁_tilde) : Set.BijOn φ S₁_tilde S₁ :=
  h.2

/-- The image of a transversal section `S₁_tilde` under `φ` equals `S₁`. -/
theorem IsTransversalSection.image_eq {φ : A →* B} {S₁ : Set B} {S₁_tilde : Set A}
    (h : IsTransversalSection φ S₁ S₁_tilde) : φ '' S₁_tilde = S₁ :=
  h.2.image_eq

end TransversalSection

section AdmissibleGenSet

/-- A subset `S₀` of `A` is admissible if it is invariant under conjugation by all elements of
`A`. -/
def IsAdmissibleGenSet (A : Type*) [Group A] (S₀ : Set A) : Prop :=
  ∀ a : A, ∀ h ∈ S₀, a * h * a⁻¹ ∈ S₀

@[simp, grind =]
theorem isAdmissibleGenSet_iff {A : Type*} [Group A] (S₀ : Set A) :
    IsAdmissibleGenSet A S₀ ↔ ∀ a : A, ∀ h ∈ S₀, a * h * a⁻¹ ∈ S₀ :=
  Iff.rfl

/-- An admissible set `S₀` in `A` is closed under conjugation `a * h * a⁻¹`. -/
theorem IsAdmissibleGenSet.mem_conj {A : Type*} [Group A] {S₀ : Set A}
    (hS₀ : IsAdmissibleGenSet A S₀) (a : A) {h : A} (hh : h ∈ S₀) : a * h * a⁻¹ ∈ S₀ :=
  hS₀ a h hh

/-- An admissible set `S₀` in `A` is also closed under inverse conjugation `a⁻¹ * h * a`. -/
theorem IsAdmissibleGenSet.mem_of_conj_inv_mem {A : Type*} [Group A] {S₀ : Set A}
    (hS₀ : IsAdmissibleGenSet A S₀) (a : A) {h : A} (hh : h ∈ S₀) : a⁻¹ * h * a ∈ S₀ := by
  simpa [inv_inv] using hS₀ a⁻¹ h hh

end AdmissibleGenSet

section InducedGenSet

/-- The induced generating set `S₀ ∪ S₁_tilde` of `A`. -/
def inducedGenSet {A : Type*} (S₀ S₁_tilde : Set A) : Set A :=
  S₀ ∪ S₁_tilde

/-- Definitional unfolding of `inducedGenSet`. -/
theorem inducedGenSet_def {A : Type*} (S₀ S₁_tilde : Set A) :
    inducedGenSet S₀ S₁_tilde = S₀ ∪ S₁_tilde :=
  rfl

@[simp, grind =]
theorem mem_inducedGenSet_iff {A : Type*} (S₀ S₁_tilde : Set A) (a : A) :
    a ∈ inducedGenSet S₀ S₁_tilde ↔ a ∈ S₀ ∨ a ∈ S₁_tilde :=
  Iff.rfl

variable {A B : Type*} [Group A] [Group B]

/-- The union `inducedGenSet S₀ S₁_tilde` of a symmetric set `S₀` and a transversal section
`S₁_tilde` satisfies `IsSymmGenSet`. -/
theorem isSymmGenSet_inducedGenSet {φ : A →* B} {S₀ : Set A} {S₁ : Set B} {S₁_tilde : Set A}
    (hS₀ : IsSymmGenSet S₀) (hS₁ : IsTransversalSection φ S₁ S₁_tilde) :
    IsSymmGenSet (inducedGenSet S₀ S₁_tilde) := by
  refine ⟨?_, ?_⟩
  · rintro (h | h)
    · exact hS₀.one_notMem h
    · exact hS₁.isSymmGenSet.one_notMem h
  · rintro s (hs | hs)
    · exact Or.inl (hS₀.inv_mem hs)
    · exact Or.inr (hS₁.isSymmGenSet.inv_mem hs)

/-- If `S₀ ⊆ φ.ker`, `1 ∉ S₁`, and `S₁_tilde` maps into `S₁`, then `S₀` and `S₁_tilde` are
disjoint. -/
theorem disjoint_of_subset_ker_of_isTransversalSection {φ : A →* B} {S₀ : Set A} {S₁ : Set B}
    {S₁_tilde : Set A} (hS₀ker : S₀ ⊆ φ.ker) (h1 : 1 ∉ S₁)
    (hS₁ : IsTransversalSection φ S₁ S₁_tilde) : Disjoint S₀ S₁_tilde := by
  rw [Set.disjoint_left]
  intro a ha0 ha1
  have hker : φ a = 1 := hS₀ker ha0
  have hmem : φ a ∈ S₁ := hS₁.bijOn.mapsTo ha1
  exact h1 (hker ▸ hmem)

/-- If `S₀` generates `φ.ker`, `S₁` generates `B`, and `φ '' S₁_tilde = S₁`, then
`inducedGenSet S₀ S₁_tilde` generates `A`. -/
theorem closure_inducedGenSet_eq_top {φ : A →* B} {S₀ : Set A} {S₁ : Set B} {S₁_tilde : Set A}
    (hS₁ : Subgroup.closure S₁ = ⊤) (hS₀ : Subgroup.closure S₀ = φ.ker)
    (him : φ '' S₁_tilde = S₁) : Subgroup.closure (inducedGenSet S₀ S₁_tilde) = ⊤ := by
  rw [eq_top_iff]
  intro a _
  have ha_map : φ a ∈ (Subgroup.closure S₁_tilde).map φ := by
    rw [MonoidHom.map_closure, him, hS₁]
    exact Subgroup.mem_top _
  obtain ⟨x, hx, hxa⟩ := Subgroup.mem_map.mp ha_map
  have hker : a * x⁻¹ ∈ φ.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hxa, mul_inv_cancel]
  have hx₀ : a * x⁻¹ ∈ Subgroup.closure (inducedGenSet S₀ S₁_tilde) := by
    rw [← hS₀] at hker
    exact Subgroup.closure_mono Set.subset_union_left hker
  have hx₁ : x ∈ Subgroup.closure (inducedGenSet S₀ S₁_tilde) :=
    Subgroup.closure_mono Set.subset_union_right hx
  simpa using Subgroup.mul_mem _ hx₀ hx₁

/-- Under generating assumptions on `S₀` and `S₁`, `inducedGenSet S₀ S₁_tilde` is a
`Group.IsSymmetricGeneratingSet` of `A`. -/
theorem isSymmetricGeneratingSet_inducedGenSet {φ : A →* B} {S₀ : Set A} {S₁ : Set B}
    {S₁_tilde : Set A} (hS₀ : IsSymmGenSet S₀) (hS₀_gen : Subgroup.closure S₀ = φ.ker)
    (hS₁_gen : Subgroup.closure S₁ = ⊤) (hS₁_tilde : IsTransversalSection φ S₁ S₁_tilde) :
    Group.IsSymmetricGeneratingSet (inducedGenSet S₀ S₁_tilde) :=
  isSymmetricGeneratingSet_of_isSymmGenSet
    (isSymmGenSet_inducedGenSet hS₀ hS₁_tilde)
    (closure_inducedGenSet_eq_top hS₁_gen hS₀_gen hS₁_tilde.image_eq)

end InducedGenSet

section TransversalExistence

variable {A B : Type*} [Group A] [Group B]

private theorem exists_rep_of_set {B : Type*} [One B] (p : Set B) :
    ∃ x : B, p.Nonempty → x ∈ p := by
  classical
  by_cases hp : p.Nonempty
  · exact ⟨hp.some, fun _ ↦ hp.some_mem⟩
  · exact ⟨1, fun hne ↦ False.elim (hp hne)⟩

private noncomputable def pairRep {B : Type*} [One B] (p : Set B) : B :=
  Classical.choose (exists_rep_of_set p)

private theorem pairRep_mem {B : Type*} [One B] {p : Set B} (hp : p.Nonempty) :
    pairRep p ∈ p :=
  Classical.choose_spec (exists_rep_of_set p) hp

private theorem exists_good_lift (φ : A →* B) (S₁ : Set B)
    (hφ : Function.Surjective φ)
    (hinv : ∀ s ∈ S₁, s⁻¹ = s → ∃ a : A, φ a = s ∧ a⁻¹ = a) (b : B) :
    ∃ a : A, φ a = b ∧ (b ∈ S₁ → b⁻¹ = b → a⁻¹ = a) := by
  classical
  by_cases hb : b ∈ S₁ ∧ b⁻¹ = b
  · obtain ⟨a, ha1, ha2⟩ := hinv b hb.1 hb.2
    exact ⟨a, ha1, fun _ _ ↦ ha2⟩
  · obtain ⟨a, ha⟩ := hφ b
    exact ⟨a, ha, fun h1 h2 ↦ False.elim (hb ⟨h1, h2⟩)⟩

private noncomputable def pairLift (φ : A →* B) (S₁ : Set B)
    (hφ : Function.Surjective φ)
    (hinv : ∀ s ∈ S₁, s⁻¹ = s → ∃ a : A, φ a = s ∧ a⁻¹ = a) (p : Set B) : A :=
  Classical.choose (exists_good_lift φ S₁ hφ hinv (pairRep p))

private noncomputable def transversalLift (φ : A →* B) (S₁ : Set B)
    (hφ : Function.Surjective φ)
    (hinv : ∀ s ∈ S₁, s⁻¹ = s → ∃ a : A, φ a = s ∧ a⁻¹ = a) (s : B) : A := by
  classical
  exact if s = pairRep {s, s⁻¹} then pairLift φ S₁ hφ hinv {s, s⁻¹}
    else (pairLift φ S₁ hφ hinv {s, s⁻¹})⁻¹

private theorem transversalLift_spec (φ : A →* B) (S₁ : Set B)
    (hφ : Function.Surjective φ) (hS₁ : IsSymmGenSet S₁)
    (hinv : ∀ s ∈ S₁, s⁻¹ = s → ∃ a : A, φ a = s ∧ a⁻¹ = a) :
    (∀ s ∈ S₁, φ (transversalLift φ S₁ hφ hinv s) = s) ∧
      (∀ s ∈ S₁, transversalLift φ S₁ hφ hinv s⁻¹ = (transversalLift φ S₁ hφ hinv s)⁻¹) := by
  classical
  have pair_eq (s : B) : ({s⁻¹, (s⁻¹)⁻¹} : Set B) = {s, s⁻¹} := by
    rw [inv_inv, Set.pair_comm]
  have rep_cases (s : B) : pairRep {s, s⁻¹} = s ∨ pairRep {s, s⁻¹} = s⁻¹ := by
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using
      pairRep_mem (p := ({s, s⁻¹} : Set B)) ⟨s, Or.inl rfl⟩
  have rep_mem (s : B) (hs : s ∈ S₁) : pairRep {s, s⁻¹} ∈ S₁ := by
    rcases rep_cases s with h | h
    · rwa [h]
    · rw [h]
      exact hS₁.inv_mem hs
  have base_spec (s : B) (hs : s ∈ S₁) :
      φ (pairLift φ S₁ hφ hinv {s, s⁻¹}) = pairRep {s, s⁻¹} ∧
        ((pairRep {s, s⁻¹})⁻¹ = pairRep {s, s⁻¹} →
          (pairLift φ S₁ hφ hinv {s, s⁻¹})⁻¹ = pairLift φ S₁ hφ hinv {s, s⁻¹}) := by
    have hs_spec := Classical.choose_spec (exists_good_lift φ S₁ hφ hinv (pairRep {s, s⁻¹}))
    exact ⟨hs_spec.1, hs_spec.2 (rep_mem s hs)⟩
  constructor
  · intro s hs
    have hbase := (base_spec s hs).1
    dsimp only [transversalLift]
    split_ifs with hsb
    · rw [hbase, ← hsb]
    · have hrep : pairRep {s, s⁻¹} = s⁻¹ := (rep_cases s).resolve_left (Ne.symm hsb)
      rw [map_inv, hbase, hrep, inv_inv]
  · intro s hs
    have hbase := base_spec s hs
    dsimp only [transversalLift]
    rw [pair_eq s]
    by_cases hinv_b : (pairRep {s, s⁻¹})⁻¹ = pairRep {s, s⁻¹}
    · have hbase_inv := hbase.2 hinv_b
      split_ifs <;> simp [hbase_inv]
    · split_ifs with h1 h2 h3
      · exact False.elim <| hinv_b <| by
          calc
            (pairRep {s, s⁻¹})⁻¹ = s⁻¹ := by rw [← h2]
            _ = pairRep {s, s⁻¹} := h1
      · exact (inv_inv _).symm
      · rfl
      · exfalso
        rcases rep_cases s with heq | heq
        · exact h3 heq.symm
        · exact h1 heq.symm

/-- A symmetric generating set `S₁` admits a symmetric transversal section along a surjective
homomorphism `φ : A →* B` if and only if every involution `s ∈ S₁` (`s⁻¹ = s`) lifts to an
involution `a ∈ A` (`φ a = s` and `a⁻¹ = a`). -/
theorem exists_isTransversalSection_iff (φ : A →* B) (hφ : Function.Surjective φ)
    {S₁ : Set B} (hS₁ : IsSymmGenSet S₁) :
    (∃ S₁_tilde : Set A, IsTransversalSection φ S₁ S₁_tilde) ↔
      ∀ s ∈ S₁, s⁻¹ = s → ∃ a : A, φ a = s ∧ a⁻¹ = a := by
  constructor
  · rintro ⟨S₁_tilde, hsymm, hbij⟩ s hs hinv
    obtain ⟨a, ha_mem, ha_eq⟩ := hbij.surjOn hs
    have ha_inv_mem : a⁻¹ ∈ S₁_tilde := hsymm.inv_mem ha_mem
    have hphi_inv : φ a⁻¹ = φ a := by
      rw [map_inv, ha_eq, hinv]
    exact ⟨a, ha_eq, hbij.injOn ha_inv_mem ha_mem hphi_inv⟩
  · intro hinv
    let f := transversalLift φ S₁ hφ hinv
    have hspec := transversalLift_spec φ S₁ hφ hS₁ hinv
    refine ⟨f '' S₁, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · rintro ⟨s, hs, hfs⟩
        have h1 : φ (f s) = 1 := by rw [hfs, map_one]
        rw [hspec.1 s hs] at h1
        exact hS₁.one_notMem (h1 ▸ hs)
      · rintro _ ⟨s, hs, rfl⟩
        exact ⟨s⁻¹, hS₁.inv_mem hs, hspec.2 s hs⟩
    · refine ⟨?_, ?_, ?_⟩
      · rintro _ ⟨s, hs, rfl⟩
        rw [hspec.1 s hs]
        exact hs
      · rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩ hfeq
        have hseq : s₁ = s₂ := by
          rw [← hspec.1 s₁ hs₁, ← hspec.1 s₂ hs₂, hfeq]
        rw [hseq]
      · intro s hs
        exact ⟨f s, Set.mem_image_of_mem f hs, hspec.1 s hs⟩

end TransversalExistence

section ZModCounterexample

/-- The canonical group homomorphism `Multiplicative (ZMod 4) →* Multiplicative (ZMod 2)`
induced by `ZMod.castHom`. -/
def zmod4ToZMod2 : Multiplicative (ZMod 4) →* Multiplicative (ZMod 2) :=
  AddMonoidHom.toMultiplicative (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom

/-- Definitional unfolding of `zmod4ToZMod2`. -/
theorem zmod4ToZMod2_def :
    zmod4ToZMod2 =
      AddMonoidHom.toMultiplicative (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom :=
  rfl

@[simp, grind =]
theorem zmod4ToZMod2_apply (x : Multiplicative (ZMod 4)) :
    zmod4ToZMod2 x = Multiplicative.ofAdd (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) x.toAdd) :=
  rfl

/-- `zmod4ToZMod2` is surjective. -/
theorem surjective_zmod4ToZMod2 : Function.Surjective zmod4ToZMod2 := by
  intro y
  obtain ⟨x, hx⟩ := ZMod.castHom_surjective (by decide : 2 ∣ 4) y.toAdd
  exact ⟨Multiplicative.ofAdd x, by simpa using congrArg Multiplicative.ofAdd hx⟩

/-- `{Multiplicative.ofAdd (1 : ZMod 2)}` is a symmetric generating set in
`Multiplicative (ZMod 2)`. -/
theorem isSymmGenSet_singleton_ofAdd_one_zmod2 :
    IsSymmGenSet ({Multiplicative.ofAdd (1 : ZMod 2)} : Set (Multiplicative (ZMod 2))) := by
  refine ⟨?_, ?_⟩
  · intro hmem
    rw [Set.mem_singleton_iff] at hmem
    have h01 : (0 : ZMod 2) = (1 : ZMod 2) := congrArg Multiplicative.toAdd hmem
    exact absurd h01 (by decide)
  · intro s hs
    rw [Set.mem_singleton_iff] at hs ⊢
    subst hs
    apply congrArg Multiplicative.ofAdd
    decide

/-- `{Multiplicative.ofAdd (1 : ZMod 2)}` generates `Multiplicative (ZMod 2)`. -/
theorem closure_singleton_ofAdd_one_zmod2_eq_top :
    Subgroup.closure ({Multiplicative.ofAdd (1 : ZMod 2)} : Set (Multiplicative (ZMod 2))) = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro x
  have hzmod2 : ∀ k : ZMod 2, k = 0 ∨ k = 1 := by decide
  rcases hzmod2 x.toAdd with h0 | h1
  · have : x = 1 := by simpa using congrArg Multiplicative.ofAdd h0
    rw [this]
    exact Subgroup.one_mem _
  · have : x = Multiplicative.ofAdd (1 : ZMod 2) := by
      simpa using congrArg Multiplicative.ofAdd h1
    rw [this]
    exact Subgroup.subset_closure (Set.mem_singleton _)

/-- Counterexample showing that a surjective group homomorphism does not always admit a
symmetric transversal section: `zmod4ToZMod2 : Multiplicative (ZMod 4) →* Multiplicative (ZMod 2)`
is surjective and `{Multiplicative.ofAdd (1 : ZMod 2)}` is a symmetric generating set of
`Multiplicative (ZMod 2)`, yet no symmetric transversal section exists. -/
theorem not_exists_isTransversalSection_zmod4_to_zmod2 :
    ¬ ∃ S₁_tilde : Set (Multiplicative (ZMod 4)),
      IsTransversalSection zmod4ToZMod2 {Multiplicative.ofAdd (1 : ZMod 2)} S₁_tilde := by
  rw [exists_isTransversalSection_iff zmod4ToZMod2 surjective_zmod4ToZMod2
    isSymmGenSet_singleton_ofAdd_one_zmod2]
  push Not
  refine ⟨Multiplicative.ofAdd (1 : ZMod 2), Set.mem_singleton _, ?_, ?_⟩
  · apply congrArg Multiplicative.ofAdd
    decide
  · intro a ha hainv
    have hadd : -a.toAdd = a.toAdd := congrArg Multiplicative.toAdd hainv
    have ha_phi : ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) a.toAdd = (1 : ZMod 2) :=
      congrArg Multiplicative.toAdd ha
    have hno : ∀ k : ZMod 4, -k = k →
        ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) k = 1 → False := by
      decide
    exact hno a.toAdd hadd ha_phi

end ZModCounterexample

section NonabelianWitness

/-- Intended-domain non-vacuity witness for transversal and admissible generating sets: on the
sign epimorphism `Equiv.Perm (Fin 3) →* ℤˣ`, the non-identity elements of the kernel form a
proper admissible symmetric generating set for `ker`, `{Equiv.swap 0 1}` forms a symmetric
`{-1}`-transversal section, and their union generates `Equiv.Perm (Fin 3)`. -/
theorem exists_nonabelian_transversalSection_witness :
    ∃ (A B : Type) (_ : Group A) (_ : Group B) (φ : A →* B)
      (S₀ : Set A) (S₁ : Set B) (S₁_tilde : Set A),
      ¬ (∀ x y : A, x * y = y * x) ∧
      Function.Surjective φ ∧
      IsSymmGenSet S₀ ∧ S₀ ⊆ φ.ker ∧ IsAdmissibleGenSet A S₀ ∧ Subgroup.closure S₀ = φ.ker ∧
      IsSymmGenSet S₁ ∧ Subgroup.closure S₁ = ⊤ ∧
      IsTransversalSection φ S₁ S₁_tilde ∧
      IsSymmGenSet (inducedGenSet S₀ S₁_tilde) ∧
      Subgroup.closure (inducedGenSet S₀ S₁_tilde) = ⊤ := by
  let φ : Equiv.Perm (Fin 3) →* ℤˣ := Equiv.Perm.sign
  let S₀ : Set (Equiv.Perm (Fin 3)) := {σ | φ σ = 1 ∧ σ ≠ 1}
  let S₁ : Set ℤˣ := {-1}
  let S₁_tilde : Set (Equiv.Perm (Fin 3)) := {Equiv.swap 0 1}
  have hnoncomm : ¬ (∀ x y : Equiv.Perm (Fin 3), x * y = y * x) := by
    intro hcomm
    have hneq : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ≠
        Equiv.swap 1 2 * Equiv.swap 0 1 := by decide
    exact hneq (hcomm _ _)
  have hsurj : Function.Surjective φ := by
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one _⟩
    · exact ⟨Equiv.swap 0 1, Equiv.Perm.sign_swap (by decide)⟩
  have hS₀_symm : IsSymmGenSet S₀ := by
    refine ⟨fun h ↦ h.2 rfl, ?_⟩
    rintro σ ⟨h1, hne⟩
    exact ⟨by simp [h1], fun hinv ↦ hne (inv_eq_one.mp hinv)⟩
  have hS₀_sub : S₀ ⊆ φ.ker := fun _ h ↦ h.1
  have hS₀_adm : IsAdmissibleGenSet (Equiv.Perm (Fin 3)) S₀ := by
    intro a σ ⟨h1, hne⟩
    refine ⟨?_, ?_⟩
    · rw [map_mul, map_mul, map_inv, h1, mul_one, mul_inv_cancel]
    · intro hconj
      apply hne
      have hmul : a * σ = a * 1 := by simpa [mul_assoc] using congrArg (· * a) hconj
      exact mul_left_cancel hmul
  have hS₀_gen : Subgroup.closure S₀ = φ.ker := by
    refine le_antisymm ((Subgroup.closure_le φ.ker).mpr hS₀_sub) ?_
    intro σ hσ
    by_cases h1 : σ = 1
    · subst h1
      exact Subgroup.one_mem _
    · exact Subgroup.subset_closure ⟨hσ, h1⟩
  have hS₁_symm : IsSymmGenSet S₁ := by
    refine ⟨?_, ?_⟩
    · intro hmem
      exact (by decide : (1 : ℤˣ) ≠ -1) hmem
    · intro s hs
      rw [Set.mem_singleton_iff] at hs ⊢
      subst hs
      decide
  have hS₁_gen : Subgroup.closure S₁ = ⊤ := by
    rw [Subgroup.eq_top_iff']
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact Subgroup.one_mem _
    · exact Subgroup.subset_closure (Set.mem_singleton _)
  have htrans : IsTransversalSection φ S₁ S₁_tilde := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
    · intro hmem
      exact (by decide : (1 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 0 1) hmem
    · intro σ hσ
      rw [Set.mem_singleton_iff] at hσ ⊢
      subst hσ
      decide
    · intro σ hσ
      rw [Set.mem_singleton_iff] at hσ
      subst hσ
      exact Equiv.Perm.sign_swap (by decide)
    · intro σ₁ h₁ σ₂ h₂ _
      rw [Set.mem_singleton_iff] at h₁ h₂
      rw [h₁, h₂]
    · intro s hs
      rw [Set.mem_singleton_iff] at hs
      subst hs
      exact ⟨Equiv.swap 0 1, Set.mem_singleton _, Equiv.Perm.sign_swap (by decide)⟩
  have hind_symm : IsSymmGenSet (inducedGenSet S₀ S₁_tilde) :=
    isSymmGenSet_inducedGenSet hS₀_symm htrans
  have hind_gen : Subgroup.closure (inducedGenSet S₀ S₁_tilde) = ⊤ :=
    closure_inducedGenSet_eq_top hS₁_gen hS₀_gen htrans.image_eq
  exact ⟨Equiv.Perm (Fin 3), ℤˣ, inferInstance, inferInstance, φ, S₀, S₁, S₁_tilde, hnoncomm,
    hsurj, hS₀_symm, hS₀_sub, hS₀_adm, hS₀_gen, hS₁_symm, hS₁_gen, htrans, hind_symm, hind_gen⟩

end NonabelianWitness

end Papers.arxiv_2507_14530
