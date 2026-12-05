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

public import Papers.arxiv_2507_14530.SubdirectBundles
public import Papers.arxiv_2507_14530.GroupGeneratingSets
public import Mathlib.Combinatorics.SimpleGraph.Cayley

/-!
# Cayley Graphs, Graph Bundles, and Invariance of Subdirect Products

Formalization of Section 5 (lines 1246–1284, 1352–1390, and 1406–1435) of Yanga Bavuma, Francesco
G. Russo, and Stefano Spessato, *On the subdirect product of graph bundles* (`arXiv:2507.14530`),
inside `namespace Papers.arxiv_2507_14530`.

## Main declarations

- **Cayley adjacency & `ZMod 4` example**: `isSymmGenSet_compl_singleton_one`,
  `closure_compl_singleton_one_eq_top`, `mulCayley_adj_iff_inv_mul_mem`,
  `mulCayley_adj_iff_exists_mul`, `addCayley_adj_iff_neg_add_mem`,
  `addCayley_adj_iff_exists_add`, `mulCayleyHomWeakHom`, `addCayleyZMod4OneThreeIsoCycle4`,
  `addCayley_zmod4_one_two_three_eq_top`, `not_nonempty_iso_addCayley_zmod4`.
- **Total spaces of graph bundles as Cayley graphs**: `kerGenSet`,
  `isSymmGenSet_kerGenSet`, `closure_kerGenSet_eq_top`, `cayleyBundleProj`,
  `mulCayley_inducedGenSet_adj_of_eq`, `mulCayley_inducedGenSet_adj_of_ne`,
  `baseLiftGraph_mulCayley_inducedGenSet`, `cayleyFiberIso`,
  `isGraphBundle_mulCayley_inducedGenSet`, `isKFoldCovering_mulCayley_inducedGenSet`,
  `cayleyGraphBundle`.
- **Subdirect invariance (Equations (5.15)–(5.17), Theorem 5.9)**:
  `fiberedTransversalSection`, `isTransversalSection_fiberedTransversalSection`,
  `fiberedKernelGenSet`, `isSymmGenSet_fiberedKernelGenSet`, `fiberedKernelGenSet_subset_ker`,
  `isAdmissibleGenSet_fiberedKernelGenSet`, `closure_fiberedKernelGenSet_eq_ker`,
  `mulCayley_fiberedProduct_eq_subdirectGraph`, `cayleyFiberedProductBundleIso`,
  `bundleEquiv_mulCayley_fiberedProduct_subdirectGraph`, `mulCayleyKerFiberedProductIsoBoxProd`,
  `isGraphBundle_mulCayley_fiberedProduct`, `exists_nonabelian_cayley_subdirect_bundle_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2507.14530`), Section
 (lines 1246–1284, 1352–1390, and 1406–1435):
- Remark & Fig.  (1249–1284): `mulCayley_adj_iff_exists_mul`,
  `addCayley_adj_iff_exists_add`, `isSymmGenSet_compl_singleton_one`,
  `addCayleyZMod4OneThreeIsoCycle4`, `addCayley_zmod4_one_two_three_eq_top`,
  `not_nonempty_iso_addCayley_zmod4`.
-  (1354–1389): `kerGenSet`, `cayleyBundleProj`,
  `baseLiftGraph_mulCayley_inducedGenSet`, `cayleyFiberIso`,
  `isGraphBundle_mulCayley_inducedGenSet`, `isKFoldCovering_mulCayley_inducedGenSet`,
  `cayleyGraphBundle`.
- Equations (5.15)–(5.17), Theorem 5.9 (, 1406–1433):
  `fiberedTransversalSection`, `fiberedKernelGenSet`, `mulCayley_fiberedProduct_eq_subdirectGraph`,
  `cayleyFiberedProductBundleIso`, `isGraphBundle_mulCayley_fiberedProduct`.

## Formalization notes

See `CayleySubdirectExamples.lean` for Section 5.2 concrete examples and formalization-note
witnesses.
-/

@[expose] public section

namespace Papers.arxiv_2507_14530

open SimpleGraph

/-! ### 1. Non-Identity, Kernel, and Fibered-Product Generating Sets -/

section ComplOne
variable {G : Type*} [Group G]

/-- For every group `G`, `{1}ᶜ` is a symmetric generating set. -/
theorem isSymmGenSet_compl_singleton_one : IsSymmGenSet ({1}ᶜ : Set G) := by
  rw [isSymmGenSet_iff]; refine ⟨fun h ↦ h (Set.mem_singleton 1), fun s hs hinv ↦ hs ?_⟩
  rw [Set.mem_singleton_iff] at hinv ⊢; exact inv_eq_one.mp hinv

/-- For every group `G`, `{1}ᶜ` generates the whole group `⊤`. -/
theorem closure_compl_singleton_one_eq_top : Subgroup.closure ({1}ᶜ : Set G) = ⊤ := by
  rw [Subgroup.eq_top_iff']; intro g
  by_cases hg : g = 1
  · subst hg; exact Subgroup.one_mem _
  · exact Subgroup.subset_closure hg

end ComplOne

section KerGenSet
variable {A B : Type*} [Group A] [Group B]

/-- Restriction of a subset `S₀ ⊆ A` to the kernel subgroup `φ.ker` of `φ : A →* B`. -/
def kerGenSet (φ : A →* B) (S₀ : Set A) : Set φ.ker := {k : φ.ker | (k : A) ∈ S₀}
theorem kerGenSet_def (φ : A →* B) (S₀ : Set A) : kerGenSet φ S₀ = {k : φ.ker | (k : A) ∈ S₀} :=
  rfl
@[simp, grind =] theorem mem_kerGenSet_iff {φ : A →* B} {S₀ : Set A} {k : φ.ker} :
    k ∈ kerGenSet φ S₀ ↔ (k : A) ∈ S₀ := Iff.rfl

/-- If `S₀` is a symmetric generating set in `A`, then `kerGenSet φ S₀` is symmetric in `φ.ker`. -/
theorem isSymmGenSet_kerGenSet (φ : A →* B) {S₀ : Set A} (hS₀ : IsSymmGenSet S₀) :
    IsSymmGenSet (kerGenSet φ S₀) := by
  rw [isSymmGenSet_iff]; exact ⟨fun h ↦ hS₀.one_notMem h, fun _ hk ↦ hS₀.inv_mem hk⟩

/-- If `S₀` generates `φ.ker` in `A`, then `kerGenSet φ S₀` generates `⊤` in `φ.ker`. -/
theorem closure_kerGenSet_eq_top {φ : A →* B} {S₀ : Set A} (hS₀ : Subgroup.closure S₀ = φ.ker) :
    Subgroup.closure (kerGenSet φ S₀) = ⊤ := by
  rw [Subgroup.eq_top_iff']; intro k
  let H : Subgroup A := (Subgroup.closure (kerGenSet φ S₀)).map φ.ker.subtype
  have hle : φ.ker ≤ H := by
    rw [← hS₀, Subgroup.closure_le]; intro s hs
    exact ⟨⟨s, hS₀ ▸ Subgroup.subset_closure hs⟩, Subgroup.subset_closure hs, rfl⟩
  obtain ⟨k', hk', heq⟩ := hle k.2; rwa [← (Subtype.ext heq : k' = k)]

end KerGenSet

section FiberedGenSets
variable {A₁ A₂ B : Type*} [Group A₁] [Group A₂] [Group B]

/-- Diagonal transversal section on `fiberedProduct φ₁ φ₂` formed from `S₁_tilde₁` and
`S₁_tilde₂` (Equation (5.15)). -/
def fiberedTransversalSection (φ₁ : A₁ →* B) (φ₂ : A₂ →* B)
    (S₁_tilde₁ : Set A₁) (S₁_tilde₂ : Set A₂) : Set (fiberedProduct φ₁ φ₂) :=
  {p : fiberedProduct φ₁ φ₂ | p.1.1 ∈ S₁_tilde₁ ∧ p.1.2 ∈ S₁_tilde₂}
theorem fiberedTransversalSection_def (φ₁ : A₁ →* B) (φ₂ : A₂ →* B)
    (S₁_tilde₁ : Set A₁) (S₁_tilde₂ : Set A₂) :
    fiberedTransversalSection φ₁ φ₂ S₁_tilde₁ S₁_tilde₂ =
      {p : fiberedProduct φ₁ φ₂ | p.1.1 ∈ S₁_tilde₁ ∧ p.1.2 ∈ S₁_tilde₂} := rfl
@[simp, grind =] theorem mem_fiberedTransversalSection_iff {φ₁ : A₁ →* B} {φ₂ : A₂ →* B}
    {S₁_tilde₁ : Set A₁} {S₁_tilde₂ : Set A₂} {p : fiberedProduct φ₁ φ₂} :
    p ∈ fiberedTransversalSection φ₁ φ₂ S₁_tilde₁ S₁_tilde₂ ↔
      p.1.1 ∈ S₁_tilde₁ ∧ p.1.2 ∈ S₁_tilde₂ := Iff.rfl

/-- `fiberedTransversalSection φ₁ φ₂ S₁_tilde₁ S₁_tilde₂` is an `S₁`-transversal section of
`fiberedProductProj φ₁ φ₂`. -/
theorem isTransversalSection_fiberedTransversalSection {φ₁ : A₁ →* B} {φ₂ : A₂ →* B}
    {S₁ : Set B} {S₁_tilde₁ : Set A₁} {S₁_tilde₂ : Set A₂}
    (h₁ : IsTransversalSection φ₁ S₁ S₁_tilde₁) (h₂ : IsTransversalSection φ₂ S₁ S₁_tilde₂) :
    IsTransversalSection (fiberedProductProj φ₁ φ₂) S₁
      (fiberedTransversalSection φ₁ φ₂ S₁_tilde₁ S₁_tilde₂) := by
  rw [isTransversalSection_iff, isSymmGenSet_iff]
  refine ⟨⟨fun h ↦ h₁.isSymmGenSet.one_notMem h.1,
    fun _ hp ↦ ⟨h₁.isSymmGenSet.inv_mem hp.1, h₂.isSymmGenSet.inv_mem hp.2⟩⟩,
    fun p hp ↦ by rw [fiberedProductProj_apply]; exact h₁.bijOn.mapsTo hp.1,
    fun p hp q hq heq ↦ ?_, fun s hs ↦ ?_⟩
  · rw [fiberedProductProj_apply, fiberedProductProj_apply] at heq
    exact Subtype.ext (Prod.ext (h₁.bijOn.injOn hp.1 hq.1 heq)
      (h₂.bijOn.injOn hp.2 hq.2 (p.2.symm.trans (heq.trans q.2))))
  · obtain ⟨a₁, ha₁_mem, ha₁_eq⟩ := h₁.bijOn.surjOn hs
    obtain ⟨a₂, ha₂_mem, ha₂_eq⟩ := h₂.bijOn.surjOn hs
    exact ⟨⟨(a₁, a₂), ha₁_eq.trans ha₂_eq.symm⟩, ⟨ha₁_mem, ha₂_mem⟩,
      by simpa [fiberedProductProj_apply] using ha₁_eq⟩

/-- Kernel generating set `(S₀₁ × {1}) ∪ ({1} × S₀₂)` in `fiberedProduct φ₁ φ₂`
(Equation (5.16)). -/
def fiberedKernelGenSet {φ₁ : A₁ →* B} {φ₂ : A₂ →* B} (S₀₁ : Set A₁) (S₀₂ : Set A₂) :
    Set (fiberedProduct φ₁ φ₂) :=
  {p : fiberedProduct φ₁ φ₂ | (p.1.1 ∈ S₀₁ ∧ p.1.2 = 1) ∨ (p.1.1 = 1 ∧ p.1.2 ∈ S₀₂)}
theorem fiberedKernelGenSet_def {φ₁ : A₁ →* B} {φ₂ : A₂ →* B} (S₀₁ : Set A₁) (S₀₂ : Set A₂) :
    fiberedKernelGenSet (φ₁ := φ₁) (φ₂ := φ₂) S₀₁ S₀₂ =
      {p : fiberedProduct φ₁ φ₂ | (p.1.1 ∈ S₀₁ ∧ p.1.2 = 1) ∨ (p.1.1 = 1 ∧ p.1.2 ∈ S₀₂)} := rfl
@[simp, grind =] theorem mem_fiberedKernelGenSet_iff {φ₁ : A₁ →* B} {φ₂ : A₂ →* B}
    {S₀₁ : Set A₁} {S₀₂ : Set A₂} {p : fiberedProduct φ₁ φ₂} :
    p ∈ fiberedKernelGenSet S₀₁ S₀₂ ↔
      (p.1.1 ∈ S₀₁ ∧ p.1.2 = 1) ∨ (p.1.1 = 1 ∧ p.1.2 ∈ S₀₂) := Iff.rfl

/-- `fiberedKernelGenSet S₀₁ S₀₂` is symmetric when `S₀₁` and `S₀₂` are symmetric. -/
theorem isSymmGenSet_fiberedKernelGenSet {φ₁ : A₁ →* B} {φ₂ : A₂ →* B}
    {S₀₁ : Set A₁} {S₀₂ : Set A₂} (hS₀₁ : IsSymmGenSet S₀₁) (hS₀₂ : IsSymmGenSet S₀₂) :
    IsSymmGenSet (fiberedKernelGenSet (φ₁ := φ₁) (φ₂ := φ₂) S₀₁ S₀₂) := by
  rw [isSymmGenSet_iff]
  refine ⟨fun h ↦ h.elim (fun h1 ↦ hS₀₁.one_notMem h1.1) (fun h2 ↦ hS₀₂.one_notMem h2.2), ?_⟩
  rintro p (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact Or.inl ⟨hS₀₁.inv_mem h1, by change p.1.2⁻¹ = 1; simp [h2]⟩
  · exact Or.inr ⟨by change p.1.1⁻¹ = 1; simp [h1], hS₀₂.inv_mem h2⟩

/-- `fiberedKernelGenSet S₀₁ S₀₂` is contained in `(fiberedProductProj φ₁ φ₂).ker`. -/
theorem fiberedKernelGenSet_subset_ker {φ₁ : A₁ →* B} {φ₂ : A₂ →* B}
    (S₀₁ : Set A₁) (S₀₂ : Set A₂) :
    fiberedKernelGenSet (φ₁ := φ₁) (φ₂ := φ₂) S₀₁ S₀₂ ⊆ (fiberedProductProj φ₁ φ₂).ker := by
  rintro p (⟨_, h2⟩ | ⟨h1, _⟩) <;> refine SetLike.mem_coe.mpr (MonoidHom.mem_ker.mpr ?_)
  · rw [fiberedProductProj_apply, p.2, h2, map_one]
  · rw [fiberedProductProj_apply, h1, map_one]

/-- `fiberedKernelGenSet S₀₁ S₀₂` is admissible when `S₀₁` and `S₀₂` are admissible. -/
theorem isAdmissibleGenSet_fiberedKernelGenSet {φ₁ : A₁ →* B} {φ₂ : A₂ →* B}
    {S₀₁ : Set A₁} {S₀₂ : Set A₂}
    (hS₀₁ : IsAdmissibleGenSet A₁ S₀₁) (hS₀₂ : IsAdmissibleGenSet A₂ S₀₂) :
    IsAdmissibleGenSet (fiberedProduct φ₁ φ₂)
      (fiberedKernelGenSet (φ₁ := φ₁) (φ₂ := φ₂) S₀₁ S₀₂) := by
  rw [isAdmissibleGenSet_iff]; rintro q p (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact Or.inl ⟨hS₀₁.mem_conj q.1.1 h1, by change q.1.2 * p.1.2 * q.1.2⁻¹ = 1; simp [h2]⟩
  · exact Or.inr ⟨by change q.1.1 * p.1.1 * q.1.1⁻¹ = 1; simp [h1], hS₀₂.mem_conj q.1.2 h2⟩

/-- If `S₀₁` generates `φ₁.ker` and `S₀₂` generates `φ₂.ker`, then `fiberedKernelGenSet S₀₁ S₀₂`
generates `(fiberedProductProj φ₁ φ₂).ker`. -/
theorem closure_fiberedKernelGenSet_eq_ker {φ₁ : A₁ →* B} {φ₂ : A₂ →* B}
    {S₀₁ : Set A₁} {S₀₂ : Set A₂}
    (hS₀₁ : Subgroup.closure S₀₁ = φ₁.ker) (hS₀₂ : Subgroup.closure S₀₂ = φ₂.ker) :
    Subgroup.closure (fiberedKernelGenSet (φ₁ := φ₁) (φ₂ := φ₂) S₀₁ S₀₂) =
      (fiberedProductProj φ₁ φ₂).ker := by
  let K := Subgroup.closure (fiberedKernelGenSet (φ₁ := φ₁) (φ₂ := φ₂) S₀₁ S₀₂)
  refine le_antisymm ((Subgroup.closure_le _).mpr (fiberedKernelGenSet_subset_ker S₀₁ S₀₂)) ?_
  let inl : φ₁.ker →* fiberedProduct φ₁ φ₂ :=
    { toFun := fun x ↦ ⟨(x.1, 1), by simp [φ₁.mem_ker.mp x.2]⟩
      map_one' := rfl, map_mul' := fun _ _ ↦ Subtype.ext (Prod.ext rfl (mul_one 1).symm) }
  let inr : φ₂.ker →* fiberedProduct φ₁ φ₂ :=
    { toFun := fun y ↦ ⟨(1, y.1), by simp [φ₂.mem_ker.mp y.2]⟩
      map_one' := rfl, map_mul' := fun _ _ ↦ Subtype.ext (Prod.ext (mul_one 1).symm rfl) }
  let H₁ : Subgroup A₁ := (K.comap inl).map φ₁.ker.subtype
  let H₂ : Subgroup A₂ := (K.comap inr).map φ₂.ker.subtype
  have hle₁ : φ₁.ker ≤ H₁ := by
    rw [← hS₀₁, Subgroup.closure_le]; intro s₁ hs₁
    exact ⟨⟨s₁, hS₀₁ ▸ Subgroup.subset_closure hs₁⟩,
      Subgroup.subset_closure (Or.inl ⟨hs₁, rfl⟩), rfl⟩
  have hle₂ : φ₂.ker ≤ H₂ := by
    rw [← hS₀₂, Subgroup.closure_le]; intro s₂ hs₂
    exact ⟨⟨s₂, hS₀₂ ▸ Subgroup.subset_closure hs₂⟩,
      Subgroup.subset_closure (Or.inr ⟨rfl, hs₂⟩), rfl⟩
  intro p hp
  rw [ker_fiberedProductProj_eq_prod, mem_fiberedProductKerProd_iff] at hp
  obtain ⟨k₁, hk₁, heq₁⟩ := hle₁ (φ₁.mem_ker.mpr hp.1)
  obtain ⟨k₂, hk₂, heq₂⟩ := hle₂ (φ₂.mem_ker.mpr hp.2)
  have hp₁ : (k₁ : A₁) = p.1.1 := heq₁; have hp₂ : (k₂ : A₂) = p.1.2 := heq₂
  have hp_eq : p = inl k₁ * inr k₂ := Subtype.ext (Prod.ext
    (by change p.1.1 = k₁.1 * 1; rw [mul_one, hp₁])
    (by change p.1.2 = 1 * k₂.1; rw [one_mul, hp₂]))
  rw [hp_eq]; exact K.mul_mem hk₁ hk₂

end FiberedGenSets

/-! ### 2. Cayley Graph Adjacency API, Weak Morphisms, and `ZMod 4` Example -/

section CayleyAPI

/-- For a symmetric generating set `S` of `G`, `(mulCayley S).Adj x y ↔ x⁻¹ * y ∈ S`. -/
theorem mulCayley_adj_iff_inv_mul_mem {G : Type*} [Group G] {S : Set G}
    (hS : IsSymmGenSet S) (x y : G) : (mulCayley S).Adj x y ↔ x⁻¹ * y ∈ S := by
  rw [mulCayley_adj]
  refine ⟨fun ⟨_, h⟩ ↦ h.elim id fun h' ↦ by simpa using hS.inv_mem h', fun h ↦ ⟨?_, Or.inl h⟩⟩
  rintro rfl; exact hS.one_notMem (by simpa using h)

/-- For a symmetric generating set `S` of `G`, `(mulCayley S).Adj x y ↔ ∃ s ∈ S, x * s = y`. -/
theorem mulCayley_adj_iff_exists_mul {G : Type*} [Group G] {S : Set G}
    (hS : IsSymmGenSet S) (x y : G) : (mulCayley S).Adj x y ↔ ∃ s ∈ S, x * s = y := by
  rw [mulCayley_adj_iff_inv_mul_mem hS]
  exact ⟨fun h ↦ ⟨x⁻¹ * y, h, mul_inv_cancel_left x y⟩,
    fun ⟨s, hs, hxs⟩ ↦ by rwa [← hxs, inv_mul_cancel_left]⟩

/-- For a negation-closed set `S` with `0 ∉ S`, `(addCayley S).Adj x y ↔ -x + y ∈ S`. -/
theorem addCayley_adj_iff_neg_add_mem {G : Type*} [AddGroup G] {S : Set G}
    (h0 : (0 : G) ∉ S) (hsymm : ∀ s ∈ S, -s ∈ S) (x y : G) :
    (addCayley S).Adj x y ↔ -x + y ∈ S := by
  rw [addCayley_adj]
  refine ⟨fun ⟨_, h⟩ ↦ h.elim id fun h' ↦ by simpa [neg_add_rev] using hsymm _ h',
    fun h ↦ ⟨?_, Or.inl h⟩⟩
  rintro rfl; exact h0 (by simpa using h)

/-- For a negation-closed set `S` with `0 ∉ S`, `(addCayley S).Adj x y ↔ ∃ s ∈ S, x + s = y`. -/
theorem addCayley_adj_iff_exists_add {G : Type*} [AddGroup G] {S : Set G}
    (h0 : (0 : G) ∉ S) (hsymm : ∀ s ∈ S, -s ∈ S) (x y : G) :
    (addCayley S).Adj x y ↔ ∃ s ∈ S, x + s = y := by
  rw [addCayley_adj_iff_neg_add_mem h0 hsymm]
  exact ⟨fun h ↦ ⟨-x + y, h, add_neg_cancel_left x y⟩,
    fun ⟨s, hs, hxs⟩ ↦ by rwa [← hxs, neg_add_cancel_left]⟩

/-- A group homomorphism `φ : A →* B` sending each `s ∈ S_A` to `1` or an element of `S_B` induces
`WeakHom (mulCayley S_A) (mulCayley S_B)`. -/
def mulCayleyHomWeakHom {A B : Type*} [Group A] [Group B] (φ : A →* B)
    (S_A : Set A) (S_B : Set B) (hmap : ∀ s ∈ S_A, φ s = 1 ∨ φ s ∈ S_B) :
    WeakHom (mulCayley S_A) (mulCayley S_B) where
  toFun := φ
  map_adj_or_eq' {u v} huv := by
    rw [mulCayley_adj] at huv
    by_cases hfeq : φ u = φ v
    · exact Or.inl hfeq
    · refine Or.inr ((mulCayley_adj S_B (φ u) (φ v)).mpr ⟨hfeq, ?_⟩)
      rcases huv.2 with h1 | h2
      · rcases hmap _ h1 with hker | hmem
        · rw [map_mul, map_inv, inv_mul_eq_one] at hker; exact absurd hker hfeq
        · refine Or.inl ?_; rw [← map_inv, ← map_mul]; exact hmem
      · rcases hmap _ h2 with hker | hmem
        · rw [map_mul, map_inv, inv_mul_eq_one] at hker; exact absurd hker.symm hfeq
        · refine Or.inr ?_; rw [← map_inv, ← map_mul]; exact hmem

theorem mulCayleyHomWeakHom_def {A B : Type*} [Group A] [Group B] (φ : A →* B)
    (S_A : Set A) (S_B : Set B) (hmap : ∀ s ∈ S_A, φ s = 1 ∨ φ s ∈ S_B) (a : A) :
    mulCayleyHomWeakHom φ S_A S_B hmap a = φ a := rfl
@[simp, grind =] theorem mulCayleyHomWeakHom_apply {A B : Type*} [Group A] [Group B] (φ : A →* B)
    (S_A : Set A) (S_B : Set B) (hmap : ∀ s ∈ S_A, φ s = 1 ∨ φ s ∈ S_B) (a : A) :
    mulCayleyHomWeakHom φ S_A S_B hmap a = φ a := rfl

end CayleyAPI

section ZMod4Example

/-- Explicit graph isomorphism between `addCayley ({1, 3} : Set (ZMod 4))` and `cycleGraph 4`. -/
def addCayleyZMod4OneThreeIsoCycle4 : addCayley ({1, 3} : Set (ZMod 4)) ≃g cycleGraph 4 where
  toEquiv := (ZMod.finEquiv 4).symm.toEquiv
  map_rel_iff' {a b} := by
    rw [addCayley_adj_iff_neg_add_mem (by decide)
      (fun s hs ↦ by rcases hs with rfl | rfl <;> decide)]
    change (cycleGraph 4).Adj ((ZMod.finEquiv 4).symm a) ((ZMod.finEquiv 4).symm b) ↔
      -a + b = 1 ∨ -a + b = 3
    revert a b; decide

@[simp] theorem addCayleyZMod4OneThreeIsoCycle4_apply (a : ZMod 4) :
    addCayleyZMod4OneThreeIsoCycle4 a = (ZMod.finEquiv 4).symm a := rfl
@[simp] theorem addCayleyZMod4OneThreeIsoCycle4_symm_apply (i : Fin 4) :
    addCayleyZMod4OneThreeIsoCycle4.symm i = ZMod.finEquiv 4 i := rfl

/-- The Cayley graph of `ZMod 4` with respect to `{1, 2, 3}` is the complete graph `⊤`. -/
theorem addCayley_zmod4_one_two_three_eq_top : addCayley ({1, 2, 3} : Set (ZMod 4)) = ⊤ := by
  have heq : ({1, 2, 3} : Set (ZMod 4)) = {0}ᶜ := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_compl_iff]
    revert x; decide
  rw [heq, addCayley_compl_singleton_zero]

/-- `addCayley ({1, 3} : Set (ZMod 4))` and `addCayley ({1, 2, 3} : Set (ZMod 4))` are not
isomorphic (Figure 4). -/
theorem not_nonempty_iso_addCayley_zmod4 :
    ¬ Nonempty (addCayley ({1, 3} : Set (ZMod 4)) ≃g addCayley ({1, 2, 3} : Set (ZMod 4))) := by
  rintro ⟨Φ⟩
  have htop : ∀ x y : ZMod 4, x ≠ y → (addCayley ({1, 2, 3} : Set (ZMod 4))).Adj x y := by
    rw [addCayley_zmod4_one_two_three_eq_top]; exact fun _ _ h ↦ h
  let f := fun x : ZMod 4 ↦ addCayleyZMod4OneThreeIsoCycle4 (Φ.symm x)
  have hf : ∀ x y : ZMod 4, x ≠ y → (cycleGraph 4).Adj (f x) (f y) := fun x y h ↦
    addCayleyZMod4OneThreeIsoCycle4.map_adj_iff.mpr (Φ.symm.map_adj_iff.mpr (htop x y h))
  exact (by decide : ∀ u v w : Fin 4,
    ¬ ((cycleGraph 4).Adj u v ∧ (cycleGraph 4).Adj v w ∧ (cycleGraph 4).Adj u w))
    (f 0) (f 1) (f 2) ⟨hf 0 1 (by decide), hf 1 2 (by decide), hf 0 2 (by decide)⟩

end ZMod4Example

/-! ### 3. Total Spaces of Graph Bundles as Cayley Graphs -/

section CayleyGraphBundles
variable {A B : Type*} [Group A] [Group B]

/-- Canonical weak morphism `mulCayley (inducedGenSet S₀ S₁_tilde) → mulCayley S₁` induced by
`φ : A →* B`, collapsing `S₀ ⊆ φ.ker` and mapping `S₁_tilde` onto `S₁`. -/
def cayleyBundleProj (φ : A →* B) {S₀ S₁_tilde : Set A} {S₁ : Set B}
    (hS₀_sub : S₀ ⊆ φ.ker) (hS₁_tilde : IsTransversalSection φ S₁ S₁_tilde) :
    WeakHom (mulCayley (inducedGenSet S₀ S₁_tilde)) (mulCayley S₁) :=
  mulCayleyHomWeakHom φ (inducedGenSet S₀ S₁_tilde) S₁ fun s hs ↦
    ((mem_inducedGenSet_iff S₀ S₁_tilde s).mp hs).imp (fun h0 ↦ hS₀_sub h0)
      (fun h1 ↦ hS₁_tilde.bijOn.mapsTo h1)

theorem cayleyBundleProj_def (φ : A →* B) {S₀ S₁_tilde : Set A} {S₁ : Set B}
    (hS₀_sub : S₀ ⊆ φ.ker) (hS₁_tilde : IsTransversalSection φ S₁ S₁_tilde) (a : A) :
    cayleyBundleProj φ hS₀_sub hS₁_tilde a = φ a := rfl
@[simp, grind =] theorem cayleyBundleProj_apply (φ : A →* B) {S₀ S₁_tilde : Set A} {S₁ : Set B}
    (hS₀_sub : S₀ ⊆ φ.ker) (hS₁_tilde : IsTransversalSection φ S₁ S₁_tilde) (a : A) :
    cayleyBundleProj φ hS₀_sub hS₁_tilde a = φ a := rfl

private theorem mulCayley_inducedGenSet_adj_of_eq {φ : A →* B} {S₀ S₁_tilde : Set A} {S₁ : Set B}
    (hS₁ : IsSymmGenSet S₁) (hS₀_symm : IsSymmGenSet S₀)
    (hS₁_tilde : IsTransversalSection φ S₁ S₁_tilde) {a₁ a₂ : A} (heq : φ a₁ = φ a₂) :
    (mulCayley (inducedGenSet S₀ S₁_tilde)).Adj a₁ a₂ ↔ a₁⁻¹ * a₂ ∈ S₀ := by
  rw [mulCayley_adj_iff_inv_mul_mem (isSymmGenSet_inducedGenSet hS₀_symm hS₁_tilde),
    mem_inducedGenSet_iff]
  refine ⟨fun h ↦ h.resolve_right fun h1 ↦ ?_, Or.inl⟩
  have hmem : φ (a₁⁻¹ * a₂) ∈ S₁ := hS₁_tilde.bijOn.mapsTo h1
  rw [map_mul, map_inv, heq, inv_mul_cancel] at hmem; exact hS₁.one_notMem hmem

private theorem mulCayley_inducedGenSet_adj_of_ne {φ : A →* B} {S₀ S₁_tilde : Set A} {S₁ : Set B}
    (hS₀_symm : IsSymmGenSet S₀) (hS₀_sub : S₀ ⊆ φ.ker)
    (hS₁_tilde : IsTransversalSection φ S₁ S₁_tilde) {a₁ a₂ : A} (hne : φ a₁ ≠ φ a₂) :
    (mulCayley (inducedGenSet S₀ S₁_tilde)).Adj a₁ a₂ ↔ a₁⁻¹ * a₂ ∈ S₁_tilde := by
  rw [mulCayley_adj_iff_inv_mul_mem (isSymmGenSet_inducedGenSet hS₀_symm hS₁_tilde),
    mem_inducedGenSet_iff]
  refine ⟨fun h ↦ h.resolve_left fun h0 ↦ hne ?_, Or.inr⟩
  have hker : φ (a₁⁻¹ * a₂) = 1 := hS₀_sub h0; rwa [map_mul, map_inv, inv_mul_eq_one] at hker

/-- The horizontal lift graph `baseLiftGraph` of `mulCayley (inducedGenSet S₀ S₁_tilde)` with
respect to `cayleyBundleProj` equals `mulCayley S₁_tilde`. -/
theorem baseLiftGraph_mulCayley_inducedGenSet {φ : A →* B} {S₀ S₁_tilde : Set A} {S₁ : Set B}
    (hS₁ : IsSymmGenSet S₁) (hS₀_symm : IsSymmGenSet S₀) (hS₀_sub : S₀ ⊆ φ.ker)
    (hS₁_tilde : IsTransversalSection φ S₁ S₁_tilde) :
    baseLiftGraph (mulCayley (inducedGenSet S₀ S₁_tilde))
        (cayleyBundleProj φ hS₀_sub hS₁_tilde) = mulCayley S₁_tilde := by
  ext a₁ a₂; rw [baseLiftGraph_adj, cayleyBundleProj_apply, cayleyBundleProj_apply,
    mulCayley_adj_iff_inv_mul_mem hS₁_tilde.isSymmGenSet]
  refine ⟨fun ⟨hadj, hne⟩ ↦
    (mulCayley_inducedGenSet_adj_of_ne hS₀_symm hS₀_sub hS₁_tilde hne).mp hadj, fun h1 ↦ ?_⟩
  have hne : φ a₁ ≠ φ a₂ := fun heq ↦ by
    have hmem : φ (a₁⁻¹ * a₂) ∈ S₁ := hS₁_tilde.bijOn.mapsTo h1
    rw [map_mul, map_inv, heq, inv_mul_cancel] at hmem; exact hS₁.one_notMem hmem
  exact ⟨(mulCayley_inducedGenSet_adj_of_ne hS₀_symm hS₀_sub hS₁_tilde hne).mpr h1, hne⟩

/-- Explicit fiber isomorphism `(cayleyBundleProj φ hS₀_sub hS₁_tilde).fiberGraph b ≃g
mulCayley (kerGenSet φ S₀)` sending `y ↦ y * x⁻¹` for any `x` with `φ x = b`. -/
def cayleyFiberIso {φ : A →* B} {S₀ S₁_tilde : Set A} {S₁ : Set B}
    (hS₁ : IsSymmGenSet S₁) (hS₁_tilde : IsTransversalSection φ S₁ S₁_tilde)
    (hS₀_symm : IsSymmGenSet S₀) (hS₀_sub : S₀ ⊆ φ.ker)
    (hS₀_adm : IsAdmissibleGenSet A S₀) {b : B} (x : A) (hx : φ x = b) :
    (cayleyBundleProj φ hS₀_sub hS₁_tilde).fiberGraph b ≃g mulCayley (kerGenSet φ S₀) where
  toFun y := ⟨y.1 * x⁻¹, by
    have hy : φ y.1 = b := y.2; rw [MonoidHom.mem_ker, map_mul, map_inv, hy, hx, mul_inv_cancel]⟩
  invFun k := ⟨(k : A) * x, by
    rw [Set.mem_preimage, Set.mem_singleton_iff, cayleyBundleProj_apply, map_mul,
      φ.mem_ker.mp k.2, one_mul, hx]⟩
  left_inv y := Subtype.ext (inv_mul_cancel_right y.1 x)
  right_inv k := Subtype.ext (mul_inv_cancel_right (k : A) x)
  map_rel_iff' {y z} := by
    have hy : φ y.1 = b := y.2; have hz : φ z.1 = b := z.2
    rw [WeakHom.fiberGraph_adj,
      mulCayley_inducedGenSet_adj_of_eq hS₁ hS₀_symm hS₁_tilde (hy.trans hz.symm),
      mulCayley_adj_iff_inv_mul_mem (isSymmGenSet_kerGenSet φ hS₀_symm), mem_kerGenSet_iff]
    change (y.1 * x⁻¹)⁻¹ * (z.1 * x⁻¹) ∈ S₀ ↔ y.1⁻¹ * z.1 ∈ S₀
    have hconj : (y.1 * x⁻¹)⁻¹ * (z.1 * x⁻¹) = x * (y.1⁻¹ * z.1) * x⁻¹ := by group
    rw [hconj]; exact ⟨fun h ↦ by simpa [mul_assoc] using hS₀_adm.mem_of_conj_inv_mem x h,
      fun h ↦ hS₀_adm.mem_conj x h⟩

@[simp] theorem cayleyFiberIso_apply_coe {φ : A →* B} {S₀ S₁_tilde : Set A} {S₁ : Set B}
    (hS₁ : IsSymmGenSet S₁) (hS₁_tilde : IsTransversalSection φ S₁ S₁_tilde)
    (hS₀_symm : IsSymmGenSet S₀) (hS₀_sub : S₀ ⊆ φ.ker)
    (hS₀_adm : IsAdmissibleGenSet A S₀) {b : B} (x : A) (hx : φ x = b)
    (y : (cayleyBundleProj φ hS₀_sub hS₁_tilde) ⁻¹' {b}) :
    ((cayleyFiberIso hS₁ hS₁_tilde hS₀_symm hS₀_sub hS₀_adm x hx y : φ.ker) : A) = y.1 * x⁻¹ :=
  rfl
@[simp] theorem cayleyFiberIso_symm_apply_coe {φ : A →* B} {S₀ S₁_tilde : Set A} {S₁ : Set B}
    (hS₁ : IsSymmGenSet S₁) (hS₁_tilde : IsTransversalSection φ S₁ S₁_tilde)
    (hS₀_symm : IsSymmGenSet S₀) (hS₀_sub : S₀ ⊆ φ.ker)
    (hS₀_adm : IsAdmissibleGenSet A S₀) {b : B} (x : A) (hx : φ x = b) (k : φ.ker) :
    ((cayleyFiberIso hS₁ hS₁_tilde hS₀_symm hS₀_sub hS₀_adm x hx).symm k).1 = (k : A) * x := rfl

section MainBundleTheorem
variable {φ : A →* B} (hφ : Function.Surjective φ) {S₁ : Set B} (hS₁ : IsSymmGenSet S₁)
  {S₁_tilde : Set A} (hS₁_tilde : IsTransversalSection φ S₁ S₁_tilde)
  {S₀ : Set A} (hS₀_symm : IsSymmGenSet S₀) (hS₀_sub : S₀ ⊆ φ.ker)
  (hS₀_adm : IsAdmissibleGenSet A S₀)

include hφ hS₁ hS₀_symm hS₀_adm in
/-- **Total spaces of graph bundles as Cayley graphs**: for any
surjective homomorphism `φ : A →* B`, symmetric generating set `S₁` of `B`, `S₁`-transversal
section `S₁_tilde` of `φ`, and admissible symmetric subset `S₀ ⊆ φ.ker`, the triple
`(mulCayley (inducedGenSet S₀ S₁_tilde), cayleyBundleProj φ hS₀_sub hS₁_tilde, mulCayley S₁)`
is a `mulCayley (kerGenSet φ S₀)`-graph bundle. -/
theorem isGraphBundle_mulCayley_inducedGenSet :
    IsGraphBundle (mulCayley (kerGenSet φ S₀))
      (mulCayley (inducedGenSet S₀ S₁_tilde)) (mulCayley S₁)
      (cayleyBundleProj φ hS₀_sub hS₁_tilde) := by
  let p := cayleyBundleProj φ hS₀_sub hS₁_tilde
  have hfib : ∀ b : B, Nonempty (p.fiberGraph b ≃g mulCayley (kerGenSet φ S₀)) := fun b ↦
    let ⟨x, hx⟩ := hφ b; ⟨cayleyFiberIso hS₁ hS₁_tilde hS₀_symm hS₀_sub hS₀_adm x hx⟩
  have hadj_mul : ∀ (a : A) {s_tilde : A}, s_tilde ∈ S₁_tilde →
      (baseLiftGraph (mulCayley (inducedGenSet S₀ S₁_tilde)) p).Adj a (a * s_tilde) :=
    fun a {s_tilde} hs_mem ↦ by
      rw [baseLiftGraph_mulCayley_inducedGenSet hS₁ hS₀_symm hS₀_sub hS₁_tilde,
        mulCayley_adj_iff_inv_mul_mem hS₁_tilde.isSymmGenSet, inv_mul_cancel_left]; exact hs_mem
  have hcov : IsCovering (baseLiftGraph (mulCayley (inducedGenSet S₀ S₁_tilde)) p)
      (mulCayley S₁) p.toBaseLift := by
    rw [isCovering_iff]; refine ⟨hφ, p.preservesEdges_toBaseLift, fun x c hxc ↦ ?_⟩
    rw [WeakHom.toBaseLift_apply, cayleyBundleProj_apply, mulCayley_adj_iff_inv_mul_mem hS₁] at hxc
    obtain ⟨s_tilde, hs_mem, hs_eq⟩ := hS₁_tilde.bijOn.surjOn hxc
    have hpc : φ (x * s_tilde) = c := by rw [map_mul, hs_eq, mul_inv_cancel_left]
    refine ⟨x * s_tilde, ⟨hadj_mul x hs_mem, hpc⟩, fun z ⟨hzadj, hzc⟩ ↦ ?_⟩
    rw [baseLiftGraph_mulCayley_inducedGenSet hS₁ hS₀_symm hS₀_sub hS₁_tilde,
      mulCayley_adj_iff_inv_mul_mem hS₁_tilde.isSymmGenSet] at hzadj
    have hzc' : φ z = c := hzc
    have hst_eq := hS₁_tilde.bijOn.injOn hzadj hs_mem (by rw [map_mul, map_inv, hzc', hs_eq])
    rw [← hst_eq, mul_inv_cancel_left]
  rw [isGraphBundle_iff]; refine ⟨hφ, hfib, hcov, fun {b c} hbc x y ↦ ?_⟩
  obtain ⟨s_tilde, hs_mem, hs_eq⟩ := hS₁_tilde.bijOn.surjOn
    ((mulCayley_adj_iff_inv_mul_mem hS₁ b c).mp hbc)
  have hlift_eq : ∀ z : p.toBaseLift ⁻¹' {b}, (hcov.fiberEquivOfAdj hbc z).1 = z.1 * s_tilde :=
    fun z ↦ by
      have hzb : φ z.1 = b := z.2
      let w : p.toBaseLift ⁻¹' {c} := ⟨z.1 * s_tilde, by
        rw [Set.mem_preimage, Set.mem_singleton_iff, WeakHom.toBaseLift_apply,
          cayleyBundleProj_apply, map_mul, hzb, hs_eq, mul_inv_cancel_left]⟩
      exact congrArg Subtype.val
        ((hcov.fiberEquivOfAdj_eq_iff hbc (x := z) (y := w)).mpr (hadj_mul z.1 hs_mem))
  have hxb : φ x.1 = b := x.2; have hyb : φ y.1 = b := y.2
  have hxc : φ (x.1 * s_tilde) = c := by rw [map_mul, hxb, hs_eq, mul_inv_cancel_left]
  have hyc : φ (y.1 * s_tilde) = c := by rw [map_mul, hyb, hs_eq, mul_inv_cancel_left]
  rw [hlift_eq x, hlift_eq y,
    mulCayley_inducedGenSet_adj_of_eq hS₁ hS₀_symm hS₁_tilde (hxb.trans hyb.symm),
    mulCayley_inducedGenSet_adj_of_eq hS₁ hS₀_symm hS₁_tilde (hxc.trans hyc.symm)]
  have hconj : (x.1 * s_tilde)⁻¹ * (y.1 * s_tilde) = s_tilde⁻¹ * (x.1⁻¹ * y.1) * s_tilde := by
    group
  rw [hconj]; exact ⟨fun h ↦ hS₀_adm.mem_of_conj_inv_mem s_tilde h,
    fun h ↦ by simpa [mul_assoc] using hS₀_adm.mem_conj s_tilde h⟩

include hφ hS₁ hS₀_symm hS₀_adm in
/-- Finite-kernel specialization: when `φ.ker` is finite, the horizontal projection of
`mulCayley (inducedGenSet S₀ S₁_tilde)` onto `mulCayley S₁` is a `(Nat.card φ.ker)`-fold
covering projection. -/
theorem isKFoldCovering_mulCayley_inducedGenSet [Finite φ.ker] :
    IsKFoldCovering
      (baseLiftGraph (mulCayley (inducedGenSet S₀ S₁_tilde))
        (cayleyBundleProj φ hS₀_sub hS₁_tilde))
      (mulCayley S₁) (cayleyBundleProj φ hS₀_sub hS₁_tilde).toBaseLift (Nat.card φ.ker) :=
  (isGraphBundle_mulCayley_inducedGenSet hφ hS₁ hS₁_tilde hS₀_symm hS₀_sub
    hS₀_adm).isKFoldCovering_of_finite

/-- Bundled `mulCayley (kerGenSet φ S₀)`-graph bundle over `mulCayley S₁`. -/
def cayleyGraphBundle : GraphBundle (mulCayley S₁) (mulCayley (kerGenSet φ S₀)) where
  total := mulCayley (inducedGenSet S₀ S₁_tilde)
  proj := cayleyBundleProj φ hS₀_sub hS₁_tilde
  isGraphBundle := isGraphBundle_mulCayley_inducedGenSet hφ hS₁ hS₁_tilde hS₀_symm hS₀_sub hS₀_adm

@[simp] theorem cayleyGraphBundle_total :
    (cayleyGraphBundle hφ hS₁ hS₁_tilde hS₀_symm hS₀_sub hS₀_adm).total =
      mulCayley (inducedGenSet S₀ S₁_tilde) := rfl
@[simp] theorem cayleyGraphBundle_proj :
    (cayleyGraphBundle hφ hS₁ hS₁_tilde hS₀_symm hS₀_sub hS₀_adm).proj =
      cayleyBundleProj φ hS₀_sub hS₁_tilde := rfl

end MainBundleTheorem
end CayleyGraphBundles

/-! ### 4. Invariance of Subdirect Products under the Cayley Operator -/

section SubdirectCayleyInvariance
variable {A₁ A₂ B : Type*} [Group A₁] [Group A₂] [Group B]

section GraphAndBundleIso
variable {φ₁ : A₁ →* B} {φ₂ : A₂ →* B} {S₁ : Set B} (hS₁ : IsSymmGenSet S₁)
  {S₁_tilde₁ : Set A₁} (hS₁_tilde₁ : IsTransversalSection φ₁ S₁ S₁_tilde₁)
  {S₁_tilde₂ : Set A₂} (hS₁_tilde₂ : IsTransversalSection φ₂ S₁ S₁_tilde₂)
  {S₀₁ : Set A₁} (hS₀₁_symm : IsSymmGenSet S₀₁) (hS₀₁_sub : S₀₁ ⊆ φ₁.ker)
  {S₀₂ : Set A₂} (hS₀₂_symm : IsSymmGenSet S₀₂) (hS₀₂_sub : S₀₂ ⊆ φ₂.ker)

include hS₁ hS₀₁_symm hS₀₂_symm in
/-- **Invariance of subdirect products under the Cayley operator**: on
the fibered product `fiberedProduct φ₁ φ₂`, the Cayley graph with respect to the induced generating
set is literally equal as a `SimpleGraph` to `subdirectGraph` of the Cayley bundles of `A₁` and
`A₂`. -/
theorem mulCayley_fiberedProduct_eq_subdirectGraph :
    mulCayley (inducedGenSet (fiberedKernelGenSet (φ₁ := φ₁) (φ₂ := φ₂) S₀₁ S₀₂)
        (fiberedTransversalSection φ₁ φ₂ S₁_tilde₁ S₁_tilde₂)) =
      subdirectGraph
        (mulCayley (inducedGenSet S₀₁ S₁_tilde₁)) (cayleyBundleProj φ₁ hS₀₁_sub hS₁_tilde₁)
        (mulCayley (inducedGenSet S₀₂ S₁_tilde₂)) (cayleyBundleProj φ₂ hS₀₂_sub hS₁_tilde₂) := by
  have hsymm_fib := isSymmGenSet_inducedGenSet
    (isSymmGenSet_fiberedKernelGenSet hS₀₁_symm hS₀₂_symm)
    (isTransversalSection_fiberedTransversalSection hS₁_tilde₁ hS₁_tilde₂)
  ext u v
  let X₁ := mulCayley (inducedGenSet S₀₁ S₁_tilde₁)
  let p₁ := cayleyBundleProj φ₁ hS₀₁_sub hS₁_tilde₁
  let X₂ := mulCayley (inducedGenSet S₀₂ S₁_tilde₂)
  let p₂ := cayleyBundleProj φ₂ hS₀₂_sub hS₁_tilde₂
  let u' : {xy : A₁ × A₂ // p₁ xy.1 = p₂ xy.2} := u
  let v' : {xy : A₁ × A₂ // p₁ xy.1 = p₂ xy.2} := v
  refine Iff.trans ?_ (subdirectGraph_adj_iff_cases X₁ p₁ X₂ p₂ u' v').symm
  rw [mulCayley_adj_iff_inv_mul_mem hsymm_fib, mem_inducedGenSet_iff,
    mem_fiberedKernelGenSet_iff, mem_fiberedTransversalSection_iff]
  change ((u.1.1⁻¹ * v.1.1 ∈ S₀₁ ∧ u.1.2⁻¹ * v.1.2 = 1) ∨
      (u.1.1⁻¹ * v.1.1 = 1 ∧ u.1.2⁻¹ * v.1.2 ∈ S₀₂)) ∨
      (u.1.1⁻¹ * v.1.1 ∈ S₁_tilde₁ ∧ u.1.2⁻¹ * v.1.2 ∈ S₁_tilde₂) ↔
    (u.1.1 = v.1.1 ∧ X₂.Adj u.1.2 v.1.2) ∨ (X₁.Adj u.1.1 v.1.1 ∧ u.1.2 = v.1.2) ∨
      (X₁.Adj u.1.1 v.1.1 ∧ X₂.Adj u.1.2 v.1.2 ∧ (mulCayley S₁).Adj (φ₁ u.1.1) (φ₁ v.1.1))
  constructor
  · rintro ((⟨hs₁, heq₂⟩ | ⟨heq₁, hs₂⟩) | ⟨ht₁, ht₂⟩)
    · have h2 : u.1.2 = v.1.2 := inv_mul_eq_one.mp heq₂
      have hp1 : φ₁ u.1.1 = φ₁ v.1.1 := u.2.trans ((congrArg φ₂ h2).trans v.2.symm)
      exact Or.inr (Or.inl
        ⟨(mulCayley_inducedGenSet_adj_of_eq hS₁ hS₀₁_symm hS₁_tilde₁ hp1).mpr hs₁, h2⟩)
    · have h1 : u.1.1 = v.1.1 := inv_mul_eq_one.mp heq₁
      have hp2 : φ₂ u.1.2 = φ₂ v.1.2 := u.2.symm.trans ((congrArg φ₁ h1).trans v.2)
      exact Or.inl
        ⟨h1, (mulCayley_inducedGenSet_adj_of_eq hS₁ hS₀₂_symm hS₁_tilde₂ hp2).mpr hs₂⟩
    · have hΓ : (mulCayley S₁).Adj (φ₁ u.1.1) (φ₁ v.1.1) := by
        rw [mulCayley_adj_iff_inv_mul_mem hS₁, ← map_inv, ← map_mul]
        exact hS₁_tilde₁.bijOn.mapsTo ht₁
      have hp1 : φ₁ u.1.1 ≠ φ₁ v.1.1 := (mulCayley S₁).ne_of_adj hΓ
      have hp2 : φ₂ u.1.2 ≠ φ₂ v.1.2 := fun h ↦ hp1 (u.2.trans (h.trans v.2.symm))
      exact Or.inr (Or.inr
        ⟨(mulCayley_inducedGenSet_adj_of_ne hS₀₁_symm hS₀₁_sub hS₁_tilde₁ hp1).mpr ht₁,
         (mulCayley_inducedGenSet_adj_of_ne hS₀₂_symm hS₀₂_sub hS₁_tilde₂ hp2).mpr ht₂, hΓ⟩)
  · rintro (⟨h1, hadj₂⟩ | ⟨hadj₁, h2⟩ | ⟨hadj₁, hadj₂, hΓ⟩)
    · have hp2 : φ₂ u.1.2 = φ₂ v.1.2 := u.2.symm.trans ((congrArg φ₁ h1).trans v.2)
      exact Or.inl (Or.inr ⟨inv_mul_eq_one.mpr h1,
        (mulCayley_inducedGenSet_adj_of_eq hS₁ hS₀₂_symm hS₁_tilde₂ hp2).mp hadj₂⟩)
    · have hp1 : φ₁ u.1.1 = φ₁ v.1.1 := u.2.trans ((congrArg φ₂ h2).trans v.2.symm)
      exact Or.inl (Or.inl ⟨(mulCayley_inducedGenSet_adj_of_eq hS₁ hS₀₁_symm hS₁_tilde₁ hp1).mp
        hadj₁, inv_mul_eq_one.mpr h2⟩)
    · have hp1 : φ₁ u.1.1 ≠ φ₁ v.1.1 := (mulCayley S₁).ne_of_adj hΓ
      have hp2 : φ₂ u.1.2 ≠ φ₂ v.1.2 := fun h ↦ hp1 (u.2.trans (h.trans v.2.symm))
      exact Or.inr
        ⟨(mulCayley_inducedGenSet_adj_of_ne hS₀₁_symm hS₀₁_sub hS₁_tilde₁ hp1).mp hadj₁,
         (mulCayley_inducedGenSet_adj_of_ne hS₀₂_symm hS₀₂_sub hS₁_tilde₂ hp2).mp hadj₂⟩

/-- Explicit bundle isomorphism over `mulCayley S₁` between the Cayley bundle of
`fiberedProduct φ₁ φ₂` and `subdirectGraph` of the Cayley bundles of `A₁` and `A₂`. -/
def cayleyFiberedProductBundleIso :
    BundleIso
      (mulCayley (inducedGenSet (fiberedKernelGenSet (φ₁ := φ₁) (φ₂ := φ₂) S₀₁ S₀₂)
        (fiberedTransversalSection φ₁ φ₂ S₁_tilde₁ S₁_tilde₂)))
      (cayleyBundleProj (fiberedProductProj φ₁ φ₂)
        (fiberedKernelGenSet_subset_ker S₀₁ S₀₂)
        (isTransversalSection_fiberedTransversalSection hS₁_tilde₁ hS₁_tilde₂))
      (subdirectGraph
        (mulCayley (inducedGenSet S₀₁ S₁_tilde₁)) (cayleyBundleProj φ₁ hS₀₁_sub hS₁_tilde₁)
        (mulCayley (inducedGenSet S₀₂ S₁_tilde₂)) (cayleyBundleProj φ₂ hS₀₂_sub hS₁_tilde₂))
      (subdirectProj
        (cayleyBundleProj φ₁ hS₀₁_sub hS₁_tilde₁) (cayleyBundleProj φ₂ hS₀₂_sub hS₁_tilde₂)) where
  toIso :=
    { toFun := fun u ↦ ⟨u.1, u.2⟩, invFun := fun v ↦ ⟨v.1, v.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {u v} ↦ Iff.of_eq (congrFun (congrFun (congrArg SimpleGraph.Adj
        (mulCayley_fiberedProduct_eq_subdirectGraph hS₁ hS₁_tilde₁ hS₁_tilde₂
          hS₀₁_symm hS₀₁_sub hS₀₂_symm hS₀₂_sub).symm) u) v) }
  proj_comp _ := rfl

/-- Coordinate evaluation of `cayleyFiberedProductBundleIso`. -/
theorem cayleyFiberedProductBundleIso_apply_coe (u : fiberedProduct φ₁ φ₂) :
    (cayleyFiberedProductBundleIso hS₁ hS₁_tilde₁ hS₁_tilde₂
      hS₀₁_symm hS₀₁_sub hS₀₂_symm hS₀₂_sub u).1 = u.1 := rfl

include hS₁ hS₀₁_symm hS₀₂_symm in
/-- Bundle equivalence over `mulCayley S₁` between the Cayley bundle of `fiberedProduct φ₁ φ₂` and
`subdirectGraph` of the Cayley bundles of `A₁` and `A₂`. -/
theorem bundleEquiv_mulCayley_fiberedProduct_subdirectGraph :
    BundleEquiv
      (mulCayley (inducedGenSet (fiberedKernelGenSet (φ₁ := φ₁) (φ₂ := φ₂) S₀₁ S₀₂)
        (fiberedTransversalSection φ₁ φ₂ S₁_tilde₁ S₁_tilde₂)))
      (cayleyBundleProj (fiberedProductProj φ₁ φ₂)
        (fiberedKernelGenSet_subset_ker S₀₁ S₀₂)
        (isTransversalSection_fiberedTransversalSection hS₁_tilde₁ hS₁_tilde₂))
      (subdirectGraph
        (mulCayley (inducedGenSet S₀₁ S₁_tilde₁)) (cayleyBundleProj φ₁ hS₀₁_sub hS₁_tilde₁)
        (mulCayley (inducedGenSet S₀₂ S₁_tilde₂)) (cayleyBundleProj φ₂ hS₀₂_sub hS₁_tilde₂))
      (subdirectProj
        (cayleyBundleProj φ₁ hS₀₁_sub hS₁_tilde₁) (cayleyBundleProj φ₂ hS₀₂_sub hS₁_tilde₂)) :=
  (cayleyFiberedProductBundleIso hS₁ hS₁_tilde₁ hS₁_tilde₂
    hS₀₁_symm hS₀₁_sub hS₀₂_symm hS₀₂_sub).toBundleEquiv

end GraphAndBundleIso

/-- Canonical graph isomorphism identifying the kernel Cayley fiber of `fiberedProductProj φ₁ φ₂`
with the box product of the kernel Cayley fibers. -/
def mulCayleyKerFiberedProductIsoBoxProd {φ₁ : A₁ →* B} {φ₂ : A₂ →* B}
    {S₀₁ : Set A₁} {S₀₂ : Set A₂}
    (hS₀₁_symm : IsSymmGenSet S₀₁) (hS₀₂_symm : IsSymmGenSet S₀₂) :
    mulCayley (kerGenSet (fiberedProductProj φ₁ φ₂)
        (fiberedKernelGenSet (φ₁ := φ₁) (φ₂ := φ₂) S₀₁ S₀₂)) ≃g
      (mulCayley (kerGenSet φ₁ S₀₁) □ mulCayley (kerGenSet φ₂ S₀₂)) where
  toFun k :=
    have hk := (mem_fiberedProductKerProd_iff.mp (ker_fiberedProductProj_eq_prod φ₁ φ₂ ▸ k.2))
    (⟨k.1.1.1, φ₁.mem_ker.mpr hk.1⟩, ⟨k.1.1.2, φ₂.mem_ker.mpr hk.2⟩)
  invFun pq :=
    ⟨⟨(pq.1.1, pq.2.1), (φ₁.mem_ker.mp pq.1.2).trans (φ₂.mem_ker.mp pq.2.2).symm⟩,
      by rw [MonoidHom.mem_ker, fiberedProductProj_apply]; exact φ₁.mem_ker.mp pq.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {a b} := by
    rw [boxProd_adj,
      mulCayley_adj_iff_inv_mul_mem (isSymmGenSet_kerGenSet _
        (isSymmGenSet_fiberedKernelGenSet hS₀₁_symm hS₀₂_symm)),
      mulCayley_adj_iff_inv_mul_mem (isSymmGenSet_kerGenSet φ₁ hS₀₁_symm),
      mulCayley_adj_iff_inv_mul_mem (isSymmGenSet_kerGenSet φ₂ hS₀₂_symm),
      mem_kerGenSet_iff, mem_kerGenSet_iff, mem_kerGenSet_iff,
      mem_fiberedKernelGenSet_iff, Subtype.ext_iff, Subtype.ext_iff]
    change _ ↔
      ((a.1.1.1⁻¹ * b.1.1.1 ∈ S₀₁ ∧ a.1.1.2⁻¹ * b.1.1.2 = 1) ∨
       (a.1.1.1⁻¹ * b.1.1.1 = 1 ∧ a.1.1.2⁻¹ * b.1.1.2 ∈ S₀₂))
    simp only [inv_mul_eq_one]; tauto

/-- When `φ₁` and `φ₂` are surjective and `S₀₁`, `S₀₂` are admissible symmetric generating sets,
the Cayley graph of `fiberedProduct φ₁ φ₂` is an `(F₁ □ F₂)`-graph bundle over `mulCayley S₁`. -/
theorem isGraphBundle_mulCayley_fiberedProduct {φ₁ : A₁ →* B} {φ₂ : A₂ →* B}
    (hφ₁ : Function.Surjective φ₁) (hφ₂ : Function.Surjective φ₂)
    {S₁ : Set B} (hS₁ : IsSymmGenSet S₁)
    {S₁_tilde₁ : Set A₁} (hS₁_tilde₁ : IsTransversalSection φ₁ S₁ S₁_tilde₁)
    {S₁_tilde₂ : Set A₂} (hS₁_tilde₂ : IsTransversalSection φ₂ S₁ S₁_tilde₂)
    {S₀₁ : Set A₁} (hS₀₁_symm : IsSymmGenSet S₀₁) (hS₀₁_adm : IsAdmissibleGenSet A₁ S₀₁)
    {S₀₂ : Set A₂} (hS₀₂_symm : IsSymmGenSet S₀₂) (hS₀₂_adm : IsAdmissibleGenSet A₂ S₀₂) :
    IsGraphBundle
      (mulCayley (kerGenSet φ₁ S₀₁) □ mulCayley (kerGenSet φ₂ S₀₂))
      (mulCayley (inducedGenSet (fiberedKernelGenSet (φ₁ := φ₁) (φ₂ := φ₂) S₀₁ S₀₂)
        (fiberedTransversalSection φ₁ φ₂ S₁_tilde₁ S₁_tilde₂)))
      (mulCayley S₁)
      (cayleyBundleProj (fiberedProductProj φ₁ φ₂)
        (fiberedKernelGenSet_subset_ker S₀₁ S₀₂)
        (isTransversalSection_fiberedTransversalSection hS₁_tilde₁ hS₁_tilde₂)) :=
  (isGraphBundle_mulCayley_inducedGenSet
    (surjective_fiberedProductProj hφ₁ hφ₂) hS₁
    (isTransversalSection_fiberedTransversalSection hS₁_tilde₁ hS₁_tilde₂)
    (isSymmGenSet_fiberedKernelGenSet hS₀₁_symm hS₀₂_symm)
    (fiberedKernelGenSet_subset_ker S₀₁ S₀₂)
    (isAdmissibleGenSet_fiberedKernelGenSet hS₀₁_adm hS₀₂_adm)).congr_fiber
    (mulCayleyKerFiberedProductIsoBoxProd hS₀₁_symm hS₀₂_symm)

/-- Non-abelian intended-domain non-vacuity witness jointly realizing the hypotheses and
conclusions of `isGraphBundle_mulCayley_inducedGenSet` and
`mulCayley_fiberedProduct_eq_subdirectGraph`. -/
theorem exists_nonabelian_cayley_subdirect_bundle_witness :
    ∃ (A₁ A₂ B : Type) (_ : Group A₁) (_ : Group A₂) (_ : Group B)
      (φ₁ : A₁ →* B) (φ₂ : A₂ →* B)
      (S₁ : Set B) (S₁_tilde₁ : Set A₁) (S₁_tilde₂ : Set A₂) (S₀₁ : Set A₁) (S₀₂ : Set A₂),
      ¬ (∀ x y : A₁, x * y = y * x) ∧ Function.Surjective φ₁ ∧ Function.Surjective φ₂ ∧
      IsSymmGenSet S₁ ∧ Subgroup.closure S₁ = ⊤ ∧
      IsSymmGenSet S₀₁ ∧ IsAdmissibleGenSet A₁ S₀₁ ∧ Subgroup.closure S₀₁ = φ₁.ker ∧
      IsSymmGenSet S₀₂ ∧ IsAdmissibleGenSet A₂ S₀₂ ∧ Subgroup.closure S₀₂ = φ₂.ker ∧
      ∃ (hS₁_tilde₁ : IsTransversalSection φ₁ S₁ S₁_tilde₁)
        (hS₁_tilde₂ : IsTransversalSection φ₂ S₁ S₁_tilde₂)
        (hS₀₁_sub : S₀₁ ⊆ φ₁.ker) (hS₀₂_sub : S₀₂ ⊆ φ₂.ker),
        IsGraphBundle
          (mulCayley (kerGenSet φ₁ S₀₁) □ mulCayley (kerGenSet φ₂ S₀₂))
          (mulCayley (inducedGenSet (fiberedKernelGenSet (φ₁ := φ₁) (φ₂ := φ₂) S₀₁ S₀₂)
            (fiberedTransversalSection φ₁ φ₂ S₁_tilde₁ S₁_tilde₂)))
          (mulCayley S₁)
          (cayleyBundleProj (fiberedProductProj φ₁ φ₂)
            (fiberedKernelGenSet_subset_ker S₀₁ S₀₂)
            (isTransversalSection_fiberedTransversalSection hS₁_tilde₁ hS₁_tilde₂)) ∧
        mulCayley (inducedGenSet (fiberedKernelGenSet (φ₁ := φ₁) (φ₂ := φ₂) S₀₁ S₀₂)
            (fiberedTransversalSection φ₁ φ₂ S₁_tilde₁ S₁_tilde₂)) =
          subdirectGraph
            (mulCayley (inducedGenSet S₀₁ S₁_tilde₁)) (cayleyBundleProj φ₁ hS₀₁_sub hS₁_tilde₁)
            (mulCayley (inducedGenSet S₀₂ S₁_tilde₂))
            (cayleyBundleProj φ₂ hS₀₂_sub hS₁_tilde₂) := by
  obtain ⟨A, B, hGA, hGB, φ, S₀, S₁, S₁_tilde, hnoncomm, hsurj, hS₀_symm, hS₀_sub, hS₀_adm,
    hS₀_gen, hS₁_symm, hS₁_gen, htrans, _, _⟩ := exists_nonabelian_transversalSection_witness
  exact ⟨A, A, B, hGA, hGA, hGB, φ, φ, S₁, S₁_tilde, S₁_tilde, S₀, S₀, hnoncomm, hsurj, hsurj,
    hS₁_symm, hS₁_gen, hS₀_symm, hS₀_adm, hS₀_gen, hS₀_symm, hS₀_adm, hS₀_gen,
    htrans, htrans, hS₀_sub, hS₀_sub,
    isGraphBundle_mulCayley_fiberedProduct hsurj hsurj hS₁_symm htrans htrans
      hS₀_symm hS₀_adm hS₀_symm hS₀_adm,
    mulCayley_fiberedProduct_eq_subdirectGraph hS₁_symm htrans htrans
      hS₀_symm hS₀_sub hS₀_symm hS₀_sub⟩

end SubdirectCayleyInvariance

end Papers.arxiv_2507_14530
