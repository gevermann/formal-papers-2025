module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakob Moosbauer, Michael Poole, "Flip
   Graphs with Symmetry and New Matrix Multiplication Schemes", arXiv:2502.04514,
   https://arxiv.org/abs/2502.04514. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Papers.arxiv_2502_04514.Defs

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# Invariant Schemes, Orbits, and the `C₃` and `C₃ × ℤ₂` Subgroups

This module continues Section 2 of Jakob Moosbauer and Michael Poole,
*Flip Graphs with Symmetry and New Matrix Multiplication Schemes* (`arXiv:2502.04514`):

* Definition 2 (`main.tex:254-258`): `G`-invariant schemes (`IsGInvariant`), finite orbits
  `orbitFinset`, the orbit-stabilizer summation identity
  `sum_smul_eq_stabilizer_smul_sum_orbitFinset` (`main.tex:419-424`), sets of orbit
  representatives `IsOrbitRepresentatives` (`main.tex:260-265`), and the bundled vertex structure
  `GInvariantScheme`.
* The concrete symmetry subgroups `symC3 n K` (`C₃`) and `symC3Z2 n K` (`C₃ × ℤ₂`) with
  cardinalities `3` and `6` (for `2 ≤ n`) and explicit action formulas (`main.tex:267-274`).
-/

public section

namespace Papers.arxiv_2502_04514

open scoped Matrix

section InvariantSchemesAndOrbits

variable {n : ℕ} {K : Type*} [CommRing K]

/-- A finite set `S` of tensors (in particular a matrix multiplication scheme) is `G`-invariant
if `g · S = S` for every `g ∈ G` (Definition 2, `main.tex:254-258`). -/
def IsGInvariant (G : Subgroup (SymmetryGroup n K)) (S : Finset (MatTensor n K)) : Prop :=
  ∀ g ∈ G, ∀ t ∈ S, g • t ∈ S

theorem isGInvariant_iff (G : Subgroup (SymmetryGroup n K)) (S : Finset (MatTensor n K)) :
    IsGInvariant G S ↔ ∀ g ∈ G, ∀ t ∈ S, g • t ∈ S :=
  Iff.rfl

theorem isGInvariant_iff_image_eq [DecidableEq (MatTensor n K)]
    (G : Subgroup (SymmetryGroup n K)) (S : Finset (MatTensor n K)) :
    IsGInvariant G S ↔ ∀ g ∈ G, S.image (fun t ↦ g • t) = S := by
  constructor
  · intro hS g hg
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact hS g hg t ht
    · intro hx
      exact ⟨g⁻¹ • x, hS g⁻¹ (G.inv_mem hg) x hx, smul_inv_smul g x⟩
  · intro hS g hg t ht
    rw [← hS g hg]
    exact Finset.mem_image_of_mem _ ht

theorem isGInvariant_union {G : Subgroup (SymmetryGroup n K)} {S₁ S₂ : Finset (MatTensor n K)}
    [DecidableEq (MatTensor n K)] (h₁ : IsGInvariant G S₁) (h₂ : IsGInvariant G S₂) :
    IsGInvariant G (S₁ ∪ S₂) := by
  intro g hg t ht
  rcases Finset.mem_union.mp ht with h | h
  · exact Finset.mem_union_left _ (h₁ g hg t h)
  · exact Finset.mem_union_right _ (h₂ g hg t h)

theorem isGInvariant_sdiff {G : Subgroup (SymmetryGroup n K)} {S₁ S₂ : Finset (MatTensor n K)}
    [DecidableEq (MatTensor n K)] (h₁ : IsGInvariant G S₁) (h₂ : IsGInvariant G S₂) :
    IsGInvariant G (S₁ \ S₂) := by
  intro g hg t ht
  rw [Finset.mem_sdiff] at ht ⊢
  refine ⟨h₁ g hg t ht.1, fun hmem ↦ ht.2 ?_⟩
  simpa using h₂ g⁻¹ (G.inv_mem hg) (g • t) hmem

/-- The finite `G`-orbit `G · t` of a tensor `t` under a finite subgroup
`G ≤ SymmetryGroup n K`. -/
noncomputable def orbitFinset (G : Subgroup (SymmetryGroup n K)) [Finite G]
    (t : MatTensor n K) : Finset (MatTensor n K) := by
  classical
  have : Fintype G := Fintype.ofFinite G
  exact Finset.univ.image fun g : G ↦ (g : SymmetryGroup n K) • t

theorem mem_orbitFinset_iff {G : Subgroup (SymmetryGroup n K)} [Finite G]
    {t x : MatTensor n K} :
    x ∈ orbitFinset G t ↔ ∃ g ∈ G, g • t = x := by
  classical
  simp only [orbitFinset, Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists, exists_prop]

theorem coe_orbitFinset_eq_orbit (G : Subgroup (SymmetryGroup n K)) [Finite G]
    (t : MatTensor n K) :
    (orbitFinset G t : Set (MatTensor n K)) = MulAction.orbit G t := by
  ext x
  simp only [Finset.mem_coe, mem_orbitFinset_iff, MulAction.mem_orbit_iff, Subtype.exists,
    Subgroup.smul_def, exists_prop]

theorem mem_orbitFinset_self (G : Subgroup (SymmetryGroup n K)) [Finite G]
    (t : MatTensor n K) : t ∈ orbitFinset G t :=
  mem_orbitFinset_iff.mpr ⟨1, G.one_mem, one_smul _ _⟩

theorem isGInvariant_orbitFinset (G : Subgroup (SymmetryGroup n K)) [Finite G]
    (t : MatTensor n K) : IsGInvariant G (orbitFinset G t) := by
  intro g hg x hx
  rcases mem_orbitFinset_iff.mp hx with ⟨h, hh, rfl⟩
  exact mem_orbitFinset_iff.mpr ⟨g * h, G.mul_mem hg hh, mul_smul g h t⟩

theorem orbitFinset_eq_of_mem {G : Subgroup (SymmetryGroup n K)} [Finite G]
    {t x : MatTensor n K} (hx : x ∈ orbitFinset G t) :
    orbitFinset G x = orbitFinset G t := by
  rcases mem_orbitFinset_iff.mp hx with ⟨g, hg, rfl⟩
  ext y
  simp only [mem_orbitFinset_iff]
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact ⟨h * g, G.mul_mem hh hg, mul_smul h g t⟩
  · rintro ⟨h, hh, rfl⟩
    exact ⟨h * g⁻¹, G.mul_mem hh (G.inv_mem hg), by rw [mul_smul, inv_smul_smul]⟩

theorem orbitFinset_disjoint_of_ne {G : Subgroup (SymmetryGroup n K)} [Finite G]
    {t₁ t₂ : MatTensor n K} (h : orbitFinset G t₁ ≠ orbitFinset G t₂) :
    Disjoint (orbitFinset G t₁) (orbitFinset G t₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  apply h
  rw [← orbitFinset_eq_of_mem hx₁, orbitFinset_eq_of_mem hx₂]

theorem orbitFinset_subset_of_isGInvariant {G : Subgroup (SymmetryGroup n K)} [Finite G]
    {S : Finset (MatTensor n K)} (hS : IsGInvariant G S) {t : MatTensor n K} (ht : t ∈ S) :
    orbitFinset G t ⊆ S := by
  intro x hx
  rcases mem_orbitFinset_iff.mp hx with ⟨g, hg, rfl⟩
  exact hS g hg t ht

@[simp]
theorem orbitFinset_zero (G : Subgroup (SymmetryGroup n K)) [Finite G] :
    orbitFinset G (0 : MatTensor n K) = {0} := by
  ext x
  simp only [mem_orbitFinset_iff, smul_zero, Finset.mem_singleton]
  exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨1, G.one_mem, h.symm⟩⟩

theorem orbitFinset_card_pos (G : Subgroup (SymmetryGroup n K)) [Finite G]
    (t : MatTensor n K) : 0 < (orbitFinset G t).card :=
  Finset.card_pos.mpr ⟨t, mem_orbitFinset_self G t⟩

private lemma card_fiber_orbitFinset (G : Subgroup (SymmetryGroup n K)) [Fintype G]
    [DecidableEq (MatTensor n K)] (t : MatTensor n K) :
    ∀ x ∈ orbitFinset G t,
      (Finset.univ.filter fun g : G ↦ (g : SymmetryGroup n K) • t = x).card =
        (Finset.univ.filter fun h : G ↦ (h : SymmetryGroup n K) • t = t).card := by
  intro x hx
  rcases mem_orbitFinset_iff.mp hx with ⟨g₀, hg₀, rfl⟩
  let g₀' : G := ⟨g₀, hg₀⟩
  refine Finset.card_bij (fun g _ ↦ g₀'⁻¹ * g) ?_ ?_ ?_
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, hg]
    exact inv_smul_smul g₀ t
  · intro g₁ _ g₂ _ h
    exact mul_left_cancel h
  · intro h hh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
    refine ⟨g₀' * h, ?_, inv_mul_cancel_left g₀' h⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Subgroup.coe_mul, mul_smul, hh]

theorem orbitFinset_card_mul_stab_eq_natCard (G : Subgroup (SymmetryGroup n K)) [Fintype G]
    [DecidableEq (MatTensor n K)] (t : MatTensor n K) :
    (orbitFinset G t).card *
        (Finset.univ.filter fun h : G ↦ (h : SymmetryGroup n K) • t = t).card =
      Nat.card G := by
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  have hmaps : ∀ g ∈ (Finset.univ : Finset G),
      (g : SymmetryGroup n K) • t ∈ orbitFinset G t := by
    intro g _
    exact mem_orbitFinset_iff.mpr ⟨g.1, g.2, rfl⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  rw [Finset.sum_congr rfl (card_fiber_orbitFinset G t), Finset.sum_const, smul_eq_mul]

theorem orbitFinset_card_dvd_natCard (G : Subgroup (SymmetryGroup n K)) [Finite G]
    (t : MatTensor n K) : (orbitFinset G t).card ∣ Nat.card G := by
  classical
  have : Fintype G := Fintype.ofFinite G
  exact ⟨(Finset.univ.filter fun h : G ↦ (h : SymmetryGroup n K) • t = t).card,
    (orbitFinset_card_mul_stab_eq_natCard G t).symm⟩

/-- Orbit-stabilizer summation identity: summing `g • t` over all `g ∈ G` equals
`(|G| / |G · t|) • ∑ x ∈ G · t, x` (`main.tex:419-424`). -/
theorem sum_smul_eq_stabilizer_smul_sum_orbitFinset (G : Subgroup (SymmetryGroup n K)) [Fintype G]
    (t : MatTensor n K) :
    (∑ g : G, (g : SymmetryGroup n K) • t) =
      (Nat.card G / (orbitFinset G t).card) • ∑ x ∈ orbitFinset G t, x := by
  classical
  have hdiv : Nat.card G / (orbitFinset G t).card =
      (Finset.univ.filter fun h : G ↦ (h : SymmetryGroup n K) • t = t).card := by
    rw [← orbitFinset_card_mul_stab_eq_natCard G t,
      Nat.mul_div_cancel_left _ (orbitFinset_card_pos G t)]
  rw [hdiv]
  have hmaps : ∀ g ∈ (Finset.univ : Finset G),
      (g : SymmetryGroup n K) • t ∈ orbitFinset G t := fun g _ ↦
    mem_orbitFinset_iff.mpr ⟨g.1, g.2, rfl⟩
  calc
    ∑ g : G, (g : SymmetryGroup n K) • t
        = ∑ x ∈ orbitFinset G t,
            ∑ g ∈ Finset.univ.filter (fun g : G ↦ (g : SymmetryGroup n K) • t = x),
              (g : SymmetryGroup n K) • t :=
          (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ = ∑ x ∈ orbitFinset G t,
          (Finset.univ.filter fun h : G ↦ (h : SymmetryGroup n K) • t = t).card • x := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hconst : ∑ g ∈ Finset.univ.filter (fun g : G ↦ (g : SymmetryGroup n K) • t = x),
              (g : SymmetryGroup n K) • t =
              ∑ _g ∈ Finset.univ.filter (fun g : G ↦ (g : SymmetryGroup n K) • t = x), x :=
            Finset.sum_congr rfl fun g hg ↦ (Finset.mem_filter.mp hg).2
          rw [hconst, Finset.sum_const, card_fiber_orbitFinset G t x hx]
    _ = (Finset.univ.filter fun h : G ↦ (h : SymmetryGroup n K) • t = t).card •
          ∑ x ∈ orbitFinset G t, x :=
          (Finset.smul_sum (f := fun x : MatTensor n K ↦ x)).symm

/-- `T` is a set of representatives for the `G`-orbits in `S` (`main.tex:260-265`): `T ⊆ S`,
distinct elements of `T` lie in disjoint `G`-orbits, and `S = ⋃_{t ∈ T} G · t`. -/
def IsOrbitRepresentatives (G : Subgroup (SymmetryGroup n K)) [Finite G]
    (S T : Finset (MatTensor n K)) : Prop :=
  T ⊆ S ∧
    (∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ → Disjoint (orbitFinset G t₁) (orbitFinset G t₂)) ∧
    (∀ x, x ∈ S ↔ ∃ t ∈ T, x ∈ orbitFinset G t)

theorem isOrbitRepresentatives_iff (G : Subgroup (SymmetryGroup n K)) [Finite G]
    (S T : Finset (MatTensor n K)) :
    IsOrbitRepresentatives G S T ↔
      T ⊆ S ∧
        (∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ → Disjoint (orbitFinset G t₁) (orbitFinset G t₂)) ∧
        (∀ x, x ∈ S ↔ ∃ t ∈ T, x ∈ orbitFinset G t) :=
  Iff.rfl

theorem IsOrbitRepresentatives.subset {G : Subgroup (SymmetryGroup n K)} [Finite G]
    {S T : Finset (MatTensor n K)} (hT : IsOrbitRepresentatives G S T) : T ⊆ S :=
  hT.1

theorem IsOrbitRepresentatives.disjoint {G : Subgroup (SymmetryGroup n K)} [Finite G]
    {S T : Finset (MatTensor n K)} (hT : IsOrbitRepresentatives G S T)
    {t₁ t₂ : MatTensor n K} (ht₁ : t₁ ∈ T) (ht₂ : t₂ ∈ T) (hne : t₁ ≠ t₂) :
    Disjoint (orbitFinset G t₁) (orbitFinset G t₂) :=
  hT.2.1 t₁ ht₁ t₂ ht₂ hne

theorem IsOrbitRepresentatives.mem_iff {G : Subgroup (SymmetryGroup n K)} [Finite G]
    {S T : Finset (MatTensor n K)} (hT : IsOrbitRepresentatives G S T) (x : MatTensor n K) :
    x ∈ S ↔ ∃ t ∈ T, x ∈ orbitFinset G t :=
  hT.2.2 x

/-- Every `G`-invariant finite set of tensors admits a set of orbit representatives
(`main.tex:260-265`). -/
theorem exists_orbitRepresentatives (G : Subgroup (SymmetryGroup n K)) [Finite G]
    {S : Finset (MatTensor n K)} (hS : IsGInvariant G S) :
    ∃ T : Finset (MatTensor n K), IsOrbitRepresentatives G S T := by
  classical
  let orbits : Finset (Finset (MatTensor n K)) := S.image (orbitFinset G)
  have hne : ∀ o ∈ orbits, o.Nonempty := by
    intro o ho
    rcases Finset.mem_image.mp ho with ⟨t, _, rfl⟩
    exact ⟨t, mem_orbitFinset_self G t⟩
  choose rep hrep using fun o (ho : o ∈ orbits) ↦ hne o ho
  let T : Finset (MatTensor n K) := orbits.attach.image fun o ↦ rep o.1 o.2
  refine ⟨T, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨⟨o, ho⟩, _, rfl⟩
    rcases Finset.mem_image.mp ho with ⟨t, ht, rfl⟩
    exact orbitFinset_subset_of_isGInvariant hS ht (hrep _ ho)
  · intro t₁ ht₁ t₂ ht₂ hne₁₂
    rcases Finset.mem_image.mp ht₁ with ⟨⟨o₁, ho₁⟩, _, rfl⟩
    rcases Finset.mem_image.mp ht₂ with ⟨⟨o₂, ho₂⟩, _, rfl⟩
    have ho₁₂ : o₁ ≠ o₂ := by
      intro hEq; subst hEq; exact hne₁₂ rfl
    rcases Finset.mem_image.mp ho₁ with ⟨s₁, _, rfl⟩
    rcases Finset.mem_image.mp ho₂ with ⟨s₂, _, rfl⟩
    rw [orbitFinset_eq_of_mem (hrep _ ho₁), orbitFinset_eq_of_mem (hrep _ ho₂)]
    exact orbitFinset_disjoint_of_ne ho₁₂
  · intro x
    constructor
    · intro hx
      have ho : orbitFinset G x ∈ orbits := Finset.mem_image_of_mem _ hx
      refine ⟨rep (orbitFinset G x) ho, ?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨⟨orbitFinset G x, ho⟩, Finset.mem_attach _ _, rfl⟩
      · rw [orbitFinset_eq_of_mem (hrep _ ho)]
        exact mem_orbitFinset_self G x
    · rintro ⟨t, ht, hx⟩
      rcases Finset.mem_image.mp ht with ⟨⟨o, ho⟩, _, rfl⟩
      rcases Finset.mem_image.mp ho with ⟨s, hs, rfl⟩
      rw [orbitFinset_eq_of_mem (hrep _ ho)] at hx
      exact orbitFinset_subset_of_isGInvariant hS hs hx

end InvariantSchemesAndOrbits

/-- A bundled `G`-invariant `n × n` matrix multiplication scheme, used as the vertex type of the
flip graph with symmetry (Definition 5, `main.tex:443-459`). -/
@[ext]
structure GInvariantScheme (n : ℕ) (K : Type*) [CommRing K]
    (G : Subgroup (SymmetryGroup n K)) where
  /-- The underlying finite set of rank-one tensors. -/
  tensors : Finset (MatTensor n K)
  /-- `tensors` is an `n × n` matrix multiplication scheme. -/
  isScheme : IsMatMulScheme tensors
  /-- `tensors` is `G`-invariant. -/
  isInvariant : IsGInvariant G tensors

section ConcreteSubgroups

/-- The 3-cycle `(0 2 1) ∈ S₃` sending `A ⊗ B ⊗ C ↦ B ⊗ C ⊗ A` (`main.tex:545-546`). -/
def cyclePerm : Equiv.Perm (Fin 3) :=
  Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1

theorem cyclePerm_sign : Equiv.Perm.sign cyclePerm = 1 := by
  decide

theorem cyclePerm_pow_three : cyclePerm ^ 3 = 1 := by
  decide

theorem cyclePerm_mem_alternating : cyclePerm ∈ alternatingGroup (Fin 3) := by
  rw [Equiv.Perm.mem_alternatingGroup]
  exact cyclePerm_sign

/-- The backwards identity matrix `J_n ∈ GL(n, K)` reversing rows and columns
(`(J_n)_{i,j} = δ_{j, rev i}`, `main.tex:269-271`). -/
def revMatrix (n : ℕ) (K : Type*) [CommRing K] : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j ↦ if j = Fin.rev i then 1 else 0

@[simp]
theorem revMatrix_apply (n : ℕ) (K : Type*) [CommRing K] (i j : Fin n) :
    revMatrix n K i j = if j = Fin.rev i then 1 else 0 := by
  rfl

theorem revMatrix_mul_self (n : ℕ) (K : Type*) [CommRing K] :
    revMatrix n K * revMatrix n K = 1 := by
  ext i j
  simp only [Matrix.mul_apply, revMatrix_apply, Matrix.one_apply]
  rw [Fintype.sum_eq_single (Fin.rev i)]
  · simp [Fin.rev_rev, eq_comm]
  · intro k hk
    simp [hk]

theorem revMatrix_transpose (n : ℕ) (K : Type*) [CommRing K] :
    (revMatrix n K)ᵀ = revMatrix n K := by
  ext i j
  have hiff : j = Fin.rev i ↔ i = Fin.rev j :=
    ⟨fun h ↦ by rw [h, Fin.rev_rev], fun h ↦ by rw [h, Fin.rev_rev]⟩
  simp [revMatrix_apply, hiff]

/-- `J_n` as an element of `GL(n, K)`. -/
def revGL (n : ℕ) (K : Type*) [CommRing K] : GL (Fin n) K where
  val := revMatrix n K
  inv := revMatrix n K
  val_inv := revMatrix_mul_self n K
  inv_val := revMatrix_mul_self n K

@[simp]
theorem revGL_val (n : ℕ) (K : Type*) [CommRing K] : (revGL n K).val = revMatrix n K := by
  rfl

theorem revGL_inv (n : ℕ) (K : Type*) [CommRing K] : (revGL n K).inv = revMatrix n K := by
  rfl

@[simp]
theorem revGL_mul_self (n : ℕ) (K : Type*) [CommRing K] : revGL n K * revGL n K = 1 := by
  ext i j
  exact congrFun (congrFun (revMatrix_mul_self n K) i) j

/-- Reversing rows and columns of a matrix `A : Matrix (Fin n) (Fin n) K`. -/
def revMat {n : ℕ} {K : Type*} (A : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j ↦ A (Fin.rev i) (Fin.rev j)

@[simp]
theorem revMat_apply {n : ℕ} {K : Type*} (A : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    revMat A i j = A (Fin.rev i) (Fin.rev j) := by
  rfl

theorem revMatrix_mul_mul_revMatrix {n : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) :
    revMatrix n K * A * revMatrix n K = revMat A := by
  ext i j
  simp only [Matrix.mul_apply, revMatrix_apply, revMat_apply]
  rw [Fintype.sum_eq_single (Fin.rev j)]
  · rw [Fintype.sum_eq_single (Fin.rev i)]
    · simp [Fin.rev_rev]
    · intro k hk; simp [hk]
  · intro l hl
    have hne : j ≠ Fin.rev l := by
      intro h; apply hl; rw [h, Fin.rev_rev]
    simp [hne]

/-- The generator of the cyclic factor `C₃ ≤ SymmetryGroup n K` (`A ⊗ B ⊗ C ↦ B ⊗ C ⊗ A`). -/
def symC3Gen (n : ℕ) (K : Type*) [CommRing K] : SymmetryGroup n K :=
  SymmetryGroup.ofPerm cyclePerm

/-- The generator of the reversal factor `ℤ₂ ≤ SymmetryGroup n K` (`J_n`-conjugation in all
three factors, `main.tex:269-271`). -/
def symZ2Gen (n : ℕ) (K : Type*) [CommRing K] : SymmetryGroup n K :=
  SymmetryGroup.ofGL (revGL n K, revGL n K, revGL n K)

theorem symC3Gen_pow_three (n : ℕ) (K : Type*) [CommRing K] : (symC3Gen n K) ^ 3 = 1 := by
  rw [symC3Gen, ← map_pow, cyclePerm_pow_three, map_one]

theorem symZ2Gen_sq (n : ℕ) (K : Type*) [CommRing K] : (symZ2Gen n K) ^ 2 = 1 := by
  rw [symZ2Gen, ← map_pow]
  have h : (revGL n K, revGL n K, revGL n K) ^ 2 = 1 := by
    rw [sq]
    exact Prod.ext (revGL_mul_self n K) (Prod.ext (revGL_mul_self n K) (revGL_mul_self n K))
  rw [h, map_one]

theorem symZ2Gen_comm_ofPerm (n : ℕ) (K : Type*) [CommRing K] (π : Equiv.Perm (Fin 3)) :
    symZ2Gen n K * SymmetryGroup.ofPerm π = SymmetryGroup.ofPerm π * symZ2Gen n K := by
  ext : 1
  rw [SymmetryGroup.toSemidirect_mul, SymmetryGroup.toSemidirect_mul, symZ2Gen,
    SymmetryGroup.toSemidirect_ofGL, SymmetryGroup.toSemidirect_ofPerm]
  ext : 1
  · rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left]
    change (revGL n K, revGL n K, revGL n K) * (symConjHom n K 1) 1 =
      1 * symConjHom n K π (revGL n K, revGL n K, revGL n K)
    simp only [map_one, mul_one, one_mul]
    have hinvtr : glInvTranspose n K (revGL n K) = revGL n K := by
      ext : 1
      simp only [glInvTranspose_val, revGL_inv, revMatrix_transpose, revGL_val]
    exact (symConjHom_fixed_diag n K π (revGL n K) hinvtr).symm
  · rw [SemidirectProduct.mul_right, SemidirectProduct.mul_right]
    change (1 : Equiv.Perm (Fin 3)) * π = π * 1
    simp

theorem symC3Gen_smul_pureTensor {n : ℕ} {K : Type*} [CommRing K]
    (A B C : Matrix (Fin n) (Fin n) K) :
    symC3Gen n K • pureTensor A B C = pureTensor B C A := by
  rw [symC3Gen, ofPerm_smul_pureTensor]
  have h0 : cyclePerm⁻¹ (0 : Fin 3) = 1 := by decide
  have h1 : cyclePerm⁻¹ (1 : Fin 3) = 2 := by decide
  have h2 : cyclePerm⁻¹ (2 : Fin 3) = 0 := by decide
  dsimp only
  simp only [cyclePerm_sign, ↓reduceIte, h0, h1, h2]
  rfl

theorem symZ2Gen_smul_pureTensor {n : ℕ} {K : Type*} [CommRing K]
    (A B C : Matrix (Fin n) (Fin n) K) :
    symZ2Gen n K • pureTensor A B C = pureTensor (revMat A) (revMat B) (revMat C) := by
  rw [symZ2Gen, ofGL_smul_pureTensor]
  simp only [revGL_val, revGL_inv, revMatrix_mul_mul_revMatrix]

/-- The subgroup `C₃ ≤ SymmetryGroup n K` of cyclic factor permutations (`main.tex:267-269`). -/
def symC3 (n : ℕ) (K : Type*) [CommRing K] : Subgroup (SymmetryGroup n K) :=
  (alternatingGroup (Fin 3)).map SymmetryGroup.ofPerm

/-- The subgroup `ℤ₂ ≤ SymmetryGroup n K` generated by simultaneous row-column reversal
(`main.tex:269-271`). -/
def symZ2 (n : ℕ) (K : Type*) [CommRing K] : Subgroup (SymmetryGroup n K) :=
  Subgroup.zpowers (symZ2Gen n K)

/-- The subgroup `C₃ × ℤ₂ ≤ SymmetryGroup n K` (`main.tex:272-274`). -/
def symC3Z2 (n : ℕ) (K : Type*) [CommRing K] : Subgroup (SymmetryGroup n K) :=
  symC3 n K ⊔ symZ2 n K

theorem symC3Gen_mem_symC3 (n : ℕ) (K : Type*) [CommRing K] : symC3Gen n K ∈ symC3 n K :=
  ⟨cyclePerm, cyclePerm_mem_alternating, rfl⟩

theorem symZ2Gen_mem_symZ2 (n : ℕ) (K : Type*) [CommRing K] : symZ2Gen n K ∈ symZ2 n K :=
  Subgroup.mem_zpowers (symZ2Gen n K)

theorem symC3_le_symC3Z2 (n : ℕ) (K : Type*) [CommRing K] : symC3 n K ≤ symC3Z2 n K :=
  le_sup_left

theorem symZ2_le_symC3Z2 (n : ℕ) (K : Type*) [CommRing K] : symZ2 n K ≤ symC3Z2 n K :=
  le_sup_right

/-- Explicit enumeration of `symC3 n K` as `{1, c, c²}`. -/
theorem mem_symC3_iff {n : ℕ} {K : Type*} [CommRing K] (g : SymmetryGroup n K) :
    g ∈ symC3 n K ↔ g = 1 ∨ g = symC3Gen n K ∨ g = (symC3Gen n K) ^ 2 := by
  constructor
  · rintro ⟨π, hπ, rfl⟩
    rw [SetLike.mem_coe, Equiv.Perm.mem_alternatingGroup] at hπ
    have hcases : π = 1 ∨ π = cyclePerm ∨ π = cyclePerm ^ 2 := by
      revert π hπ
      decide
    rcases hcases with rfl | rfl | rfl
    · left; exact map_one _
    · right; left; rfl
    · right; right; rw [symC3Gen, ← map_pow]
  · rintro (rfl | rfl | rfl)
    · exact (symC3 n K).one_mem
    · exact symC3Gen_mem_symC3 n K
    · exact (symC3 n K).pow_mem (symC3Gen_mem_symC3 n K) 2

/-- Explicit enumeration of `symZ2 n K` as `{1, z}`. -/
theorem mem_symZ2_iff {n : ℕ} {K : Type*} [CommRing K] (g : SymmetryGroup n K) :
    g ∈ symZ2 n K ↔ g = 1 ∨ g = symZ2Gen n K := by
  constructor
  · rintro ⟨k, hk⟩
    dsimp only at hk
    rw [← hk]
    have h2 : (symZ2Gen n K) ^ (2 : ℤ) = 1 := by
      simpa using symZ2Gen_sq n K
    have hmod : (symZ2Gen n K) ^ k = (symZ2Gen n K) ^ (k % 2) := by
      conv_lhs => rw [← Int.emod_add_mul_ediv k 2]
      rw [zpow_add, zpow_mul, h2, one_zpow, mul_one]
    rw [hmod]
    rcases Int.emod_two_eq_zero_or_one k with h0 | h1
    · left; rw [h0, zpow_zero]
    · right; rw [h1, zpow_one]
  · rintro (rfl | rfl)
    · exact (symZ2 n K).one_mem
    · exact symZ2Gen_mem_symZ2 n K

private lemma symZ2_comm_symC3 {n : ℕ} {K : Type*} [CommRing K]
    {c z : SymmetryGroup n K} (hc : c ∈ symC3 n K) (hz : z ∈ symZ2 n K) :
    z * c = c * z := by
  rcases hc with ⟨π, _, rfl⟩
  rcases (mem_symZ2_iff z).mp hz with rfl | rfl
  · simp
  · exact symZ2Gen_comm_ofPerm n K π

/-- Explicit description of `symC3Z2 n K`: every element is a product of an element of `symC3`
and an element of `symZ2`. -/
theorem mem_symC3Z2_iff {n : ℕ} {K : Type*} [CommRing K] (g : SymmetryGroup n K) :
    g ∈ symC3Z2 n K ↔ ∃ c ∈ symC3 n K, ∃ z ∈ symZ2 n K, g = c * z := by
  let H : Subgroup (SymmetryGroup n K) :=
    { carrier := {x | ∃ c ∈ symC3 n K, ∃ z ∈ symZ2 n K, x = c * z}
      one_mem' := ⟨1, (symC3 n K).one_mem, 1, (symZ2 n K).one_mem, (mul_one 1).symm⟩
      mul_mem' := by
        rintro _ _ ⟨c₁, hc₁, z₁, hz₁, rfl⟩ ⟨c₂, hc₂, z₂, hz₂, rfl⟩
        refine ⟨c₁ * c₂, (symC3 n K).mul_mem hc₁ hc₂, z₁ * z₂, (symZ2 n K).mul_mem hz₁ hz₂, ?_⟩
        calc
          c₁ * z₁ * (c₂ * z₂) = c₁ * (z₁ * c₂) * z₂ := by group
          _ = c₁ * (c₂ * z₁) * z₂ := by rw [symZ2_comm_symC3 hc₂ hz₁]
          _ = c₁ * c₂ * (z₁ * z₂) := by group
      inv_mem' := by
        rintro _ ⟨c, hc, z, hz, rfl⟩
        have hc' := (symC3 n K).inv_mem hc
        have hz' := (symZ2 n K).inv_mem hz
        refine ⟨c⁻¹, hc', z⁻¹, hz', ?_⟩
        rw [mul_inv_rev, symZ2_comm_symC3 hc' hz'] }
  have hle : symC3Z2 n K ≤ H := sup_le
    (fun c hc ↦ ⟨c, hc, 1, (symZ2 n K).one_mem, (mul_one c).symm⟩)
    (fun z hz ↦ ⟨1, (symC3 n K).one_mem, z, hz, (one_mul z).symm⟩)
  constructor
  · exact fun hg ↦ hle hg
  · rintro ⟨c, hc, z, hz, rfl⟩
    exact (symC3Z2 n K).mul_mem (symC3_le_symC3Z2 n K hc) (symZ2_le_symC3Z2 n K hz)

instance instFiniteSymC3 {n : ℕ} {K : Type*} [CommRing K] : Finite (symC3 n K) := by
  have : Finite (alternatingGroup (Fin 3)) := inferInstance
  exact Finite.of_surjective (fun x : alternatingGroup (Fin 3) ↦
      (⟨SymmetryGroup.ofPerm x.1, ⟨x.1, x.2, rfl⟩⟩ : symC3 n K))
    fun ⟨_, π, hπ, h⟩ ↦ ⟨⟨π, hπ⟩, Subtype.ext h⟩

instance instFiniteSymZ2 {n : ℕ} {K : Type*} [CommRing K] : Finite (symZ2 n K) := by
  refine Finite.of_surjective (fun b : Bool ↦
      if b then (⟨symZ2Gen n K, symZ2Gen_mem_symZ2 n K⟩ : symZ2 n K)
      else ⟨1, (symZ2 n K).one_mem⟩) ?_
  rintro ⟨g, hg⟩
  rcases (mem_symZ2_iff g).mp hg with rfl | rfl
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

instance instFiniteSymC3Z2 {n : ℕ} {K : Type*} [CommRing K] : Finite (symC3Z2 n K) := by
  refine Finite.of_surjective (fun p : symC3 n K × symZ2 n K ↦
      (⟨p.1.1 * p.2.1, (symC3Z2 n K).mul_mem
        (symC3_le_symC3Z2 n K p.1.2) (symZ2_le_symC3Z2 n K p.2.2)⟩ : symC3Z2 n K)) ?_
  rintro ⟨g, hg⟩
  rcases (mem_symC3Z2_iff g).mp hg with ⟨c, hc, z, hz, rfl⟩
  exact ⟨(⟨c, hc⟩, ⟨z, hz⟩), rfl⟩

/-- `|symC3 n K| = 3` for every `n` and every commutative ring `K`. -/
theorem natCard_symC3 (n : ℕ) (K : Type*) [CommRing K] : Nat.card (symC3 n K) = 3 := by
  have e : alternatingGroup (Fin 3) ≃ symC3 n K :=
    Equiv.ofBijective
      (fun x ↦ ⟨SymmetryGroup.ofPerm x.1, ⟨x.1, x.2, rfl⟩⟩)
      ⟨fun x y h ↦ Subtype.ext (SymmetryGroup.ofPerm_injective (congrArg Subtype.val h)),
       fun ⟨_, π, hπ, h⟩ ↦ ⟨⟨π, hπ⟩, Subtype.ext h⟩⟩
  rw [← Nat.card_congr e, nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]
  decide

/-- For `2 ≤ n` and nontrivial `K`, `symZ2Gen n K ≠ 1`. -/
theorem symZ2Gen_ne_one (n : ℕ) (K : Type*) [CommRing K] [Nontrivial K] (hn : 2 ≤ n) :
    symZ2Gen n K ≠ 1 := by
  intro h
  have h1 := congrArg (fun g : SymmetryGroup n K ↦ g.toSemidirect.left.1.val) h
  have h2 := congrFun (congrFun h1 ⟨0, by omega⟩) ⟨n - 1, by omega⟩
  have hrev : (⟨n - 1, by omega⟩ : Fin n) = Fin.rev ⟨0, by omega⟩ := by
    ext
    simp only [Fin.val_rev]
  have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by
    intro heq
    have := congrArg Fin.val heq
    dsimp only at this
    omega
  have hlhs : (symZ2Gen n K).toSemidirect.left.1.val ⟨0, by omega⟩ ⟨n - 1, by omega⟩ = 1 := by
    rw [symZ2Gen, SymmetryGroup.toSemidirect_ofGL]
    change revMatrix n K ⟨0, by omega⟩ ⟨n - 1, by omega⟩ = 1
    simp [revMatrix_apply, hrev]
  have hrhs : (1 : SymmetryGroup n K).toSemidirect.left.1.val ⟨0, by omega⟩ ⟨n - 1, by omega⟩ =
      0 := by
    rw [SymmetryGroup.toSemidirect_one]
    change (1 : Matrix (Fin n) (Fin n) K) ⟨0, by omega⟩ ⟨n - 1, by omega⟩ = 0
    simp [hne]
  rw [hlhs, hrhs] at h2
  exact one_ne_zero h2

private lemma toSemidirect_right_ofPerm_mul_ofGL {n : ℕ} {K : Type*} [CommRing K]
    (π : Equiv.Perm (Fin 3)) (x : GLTriple n K) :
    (SymmetryGroup.ofPerm π * SymmetryGroup.ofGL x).toSemidirect.right = π := by
  rw [SymmetryGroup.toSemidirect_mul, SymmetryGroup.toSemidirect_ofPerm,
    SymmetryGroup.toSemidirect_ofGL, SemidirectProduct.mul_right]
  exact mul_one π

/-- For `2 ≤ n` and nontrivial `K`, `symC3Z2 n K` is isomorphic to `symC3 n K × symZ2 n K`
and has cardinality `6` (`main.tex:272-274`). -/
theorem natCard_symC3Z2 (n : ℕ) (K : Type*) [CommRing K] [Nontrivial K] (hn : 2 ≤ n) :
    Nat.card (symC3Z2 n K) = 6 := by
  have e : symC3 n K × symZ2 n K ≃ symC3Z2 n K :=
    Equiv.ofBijective
      (fun p ↦ ⟨p.1.1 * p.2.1, (symC3Z2 n K).mul_mem
        (symC3_le_symC3Z2 n K p.1.2) (symZ2_le_symC3Z2 n K p.2.2)⟩)
      ⟨by
        rintro ⟨⟨c₁, hc₁⟩, ⟨z₁, hz₁⟩⟩ ⟨⟨c₂, hc₂⟩, ⟨z₂, hz₂⟩⟩ h
        have hEq : c₁ * z₁ = c₂ * z₂ := congrArg Subtype.val h
        rcases hc₁ with ⟨π₁, hπ₁, rfl⟩
        rcases hc₂ with ⟨π₂, hπ₂, rfl⟩
        have hright : π₁ = π₂ := by
          have hr := congrArg (fun g : SymmetryGroup n K ↦ g.toSemidirect.right) hEq
          rcases (mem_symZ2_iff z₁).mp hz₁ with rfl | rfl <;>
            rcases (mem_symZ2_iff z₂).mp hz₂ with rfl | rfl
          · simpa using hr
          · simpa [symZ2Gen, toSemidirect_right_ofPerm_mul_ofGL] using hr
          · simpa [symZ2Gen, toSemidirect_right_ofPerm_mul_ofGL] using hr
          · simpa [symZ2Gen, toSemidirect_right_ofPerm_mul_ofGL] using hr
        subst hright
        have hz : z₁ = z₂ := mul_left_cancel hEq
        subst hz
        rfl,
       by
        rintro ⟨g, hg⟩
        rcases (mem_symC3Z2_iff g).mp hg with ⟨c, hc, z, hz, rfl⟩
        exact ⟨(⟨c, hc⟩, ⟨z, hz⟩), rfl⟩⟩
  have hz2 : Nat.card (symZ2 n K) = 2 := by
    have ez : Bool ≃ symZ2 n K :=
      Equiv.ofBijective
        (fun b ↦ if b then ⟨symZ2Gen n K, symZ2Gen_mem_symZ2 n K⟩ else ⟨1, (symZ2 n K).one_mem⟩)
        ⟨by
          intro b₁ b₂ h
          cases b₁ <;> cases b₂
          · rfl
          · exact absurd (congrArg Subtype.val h).symm (symZ2Gen_ne_one n K hn)
          · exact absurd (congrArg Subtype.val h) (symZ2Gen_ne_one n K hn)
          · rfl,
         by
          rintro ⟨g, hg⟩
          rcases (mem_symZ2_iff g).mp hg with rfl | rfl
          · exact ⟨false, rfl⟩
          · exact ⟨true, rfl⟩⟩
    rw [← Nat.card_congr ez]
    simp
  rw [← Nat.card_congr e, Nat.card_prod, natCard_symC3, hz2]

end ConcreteSubgroups

end Papers.arxiv_2502_04514

end
