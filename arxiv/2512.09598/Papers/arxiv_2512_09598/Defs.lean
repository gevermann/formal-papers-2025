module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Alweiss, Matthew Bowen, Marcin Sabok,
   "Sums, products, and exponents in two-colorings of the naturals", arXiv:2512.09598,
   https://arxiv.org/abs/2512.09598. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.CentralSet.ProductsOfSums
public import PaperLib.Combinatorics.Ramsey.Folkman
public import PaperLib.Combinatorics.Ramsey.IPPolynomialExt
public import Mathlib.Algebra.Polynomial.Eval.Subring
public import Mathlib.Data.Rat.Cast.Order

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Semigroup Notions of Size, Polynomial Shifts, and Arithmetic-Geometric Patterns on `ℕ+`

This module formalizes the foundational definitions, semigroup size characterizations, rational
and integral polynomial shift preimages, monochromatic pattern predicates, and preliminary
structural lemmas for two-colorings and finite colorings of the positive integers `ℕ+` under
standard Lean axioms:

1. **Positive-integer Hindman pair sum-product conjecture characterization**: Equivalence of
   `Combinatorics.HindmanPairSumProdConjecture` with monochromatic `{x, y, x + y, x * y}` patterns
   on `ℕ+`.
2. **Semigroup right quotients and notions of size**: Right quotient sets `rightQuotientSet S T`
   (`S / T`), characterizations of syndetic, thick, and piecewise syndetic subsets of commutative
   semigroups, complement duality and two-coloring thick/syndetic dichotomies, and the dual family
   `IsMultCentralStar` of sets intersecting every multiplicatively central subset of `ℕ+`.
3. **Piecewise syndetic, thick, and IP structural lemmas**: Dilation and shift invariance of
   additively piecewise syndetic subsets of `ℕ+`, partition regularity of piecewise syndetic and
   central sets, finite-multiplier stabilization and `IP_n*`-intersection preservation of
   multiplicatively thick sets, and additive IP structure of multiplicatively syndetic subsets of
   `ℕ+`.
4. **Polynomial van der Waerden, products of sums, and pattern predicates**: Rational and integral
   zero-constant polynomial families, rational linear shift preimages `ratShiftPreimage`, bridges
   to `Set.ratPolyShiftPreimage` and Bowen's products-of-sums theorem, and monochromatic pattern
   predicates `HasMonoSumProdProg`, `HasMonoExpProdProg`, and `HasMonoTwoPowProg`.
-/

public section

namespace Papers.arxiv_2512_09598

open scoped Pointwise

/-! ### Positive-Integer Characterization of Hindman's Pair Sum-Product Conjecture -/

/-- Positive-integer formulation of Hindman's pair sum-product conjecture: every finite coloring
of `ℕ+` admits a monochromatic configuration `{x, y, x + y, x * y}`. -/
theorem hindmanPairSumProdConjecture_iff_pnat :
    Combinatorics.HindmanPairSumProdConjecture ↔
      ∀ (κ : Type) [Finite κ] (c : ℕ+ → κ),
        ∃ (col : κ) (x y : ℕ+),
          c x = col ∧ c y = col ∧ c (x + y) = col ∧ c (x * y) = col := by
  rw [Combinatorics.hindmanPairSumProdConjecture_def]
  constructor
  · intro h κ _ c
    let cNat : ℕ → κ := fun n ↦ if hn : 0 < n then c ⟨n, hn⟩ else c 1
    obtain ⟨col, x, y, hx, hy, hcx, hcy, hcadd, hcmul⟩ := h κ cNat
    refine ⟨col, ⟨x, hx⟩, ⟨y, hy⟩, ?_, ?_, ?_, ?_⟩
    · simpa [cNat, hx] using hcx
    · simpa [cNat, hy] using hcy
    · have hxy : 0 < x + y := Nat.add_pos_left hx y
      have heq : (⟨x + y, hxy⟩ : ℕ+) = ⟨x, hx⟩ + ⟨y, hy⟩ := PNat.eq rfl
      simp only [cNat, hxy, ↓reduceDIte] at hcadd
      rwa [heq] at hcadd
    · have hxy : 0 < x * y := Nat.mul_pos hx hy
      have heq : (⟨x * y, hxy⟩ : ℕ+) = ⟨x, hx⟩ * ⟨y, hy⟩ := PNat.eq rfl
      simp only [cNat, hxy, ↓reduceDIte] at hcmul
      rwa [heq] at hcmul
  · intro h κ _ c
    obtain ⟨col, x, y, hcx, hcy, hcadd, hcmul⟩ := h κ (fun n : ℕ+ ↦ c (n : ℕ))
    exact ⟨col, (x : ℕ), (y : ℕ), x.pos, y.pos, hcx, hcy, hcadd, hcmul⟩

/-- Finite-palette `Fin r` formulation of Hindman's pair sum-product conjecture on `ℕ+`. -/
theorem hindmanPairSumProdConjecture_iff_fin_pnat :
    Combinatorics.HindmanPairSumProdConjecture ↔
      ∀ (r : ℕ) (c : ℕ+ → Fin r),
        ∃ (col : Fin r) (x y : ℕ+),
          c x = col ∧ c y = col ∧ c (x + y) = col ∧ c (x * y) = col := by
  rw [Combinatorics.hindmanPairSumProdConjecture_iff_fin]
  constructor
  · intro h r c
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · exact Fin.elim0 (c 1)
    · let cNat : ℕ → Fin r := fun n ↦ if hn : 0 < n then c ⟨n, hn⟩ else ⟨0, hr⟩
      obtain ⟨col, x, y, hx, hy, hcx, hcy, hcadd, hcmul⟩ := h r cNat
      refine ⟨col, ⟨x, hx⟩, ⟨y, hy⟩, ?_, ?_, ?_, ?_⟩
      · simpa [cNat, hx] using hcx
      · simpa [cNat, hy] using hcy
      · have hxy : 0 < x + y := Nat.add_pos_left hx y
        have heq : (⟨x + y, hxy⟩ : ℕ+) = ⟨x, hx⟩ + ⟨y, hy⟩ := PNat.eq rfl
        simp only [cNat, hxy, ↓reduceDIte] at hcadd
        rwa [heq] at hcadd
      · have hxy : 0 < x * y := Nat.mul_pos hx hy
        have heq : (⟨x * y, hxy⟩ : ℕ+) = ⟨x, hx⟩ * ⟨y, hy⟩ := PNat.eq rfl
        simp only [cNat, hxy, ↓reduceDIte] at hcmul
        rwa [heq] at hcmul
  · intro h r c
    obtain ⟨col, x, y, hcx, hcy, hcadd, hcmul⟩ := h r (fun n : ℕ+ ↦ c (n : ℕ))
    exact ⟨col, (x : ℕ), (y : ℕ), x.pos, y.pos, hcx, hcy, hcadd, hcmul⟩

/-! ### Semigroup Right Quotients, Syndeticity, Thickness, and Dual Families -/

/-- Right quotient `S / T = {g ∈ Γ | ∃ t ∈ T, g * t ∈ S}` of two subsets of a multiplicative
carrier `Γ`. -/
@[to_additive addRightQuotientSet
  /-- Additive right quotient `{g ∈ Γ | ∃ t ∈ T, g + t ∈ S}` of two subsets of an additive
  carrier `Γ`. -/]
def rightQuotientSet {Γ : Type*} [Mul Γ] (S T : Set Γ) : Set Γ :=
  {g : Γ | ∃ t ∈ T, g * t ∈ S}

/-- Definitional equation for `rightQuotientSet`. -/
@[to_additive addRightQuotientSet_def
  /-- Definitional equation for `addRightQuotientSet`. -/]
theorem rightQuotientSet_def {Γ : Type*} [Mul Γ] (S T : Set Γ) :
    rightQuotientSet S T = {g : Γ | ∃ t ∈ T, g * t ∈ S} :=
  id rfl

/-- Membership characterization for `rightQuotientSet`. -/
@[to_additive (attr := simp, grind =) mem_addRightQuotientSet_iff, simp, grind =]
theorem mem_rightQuotientSet_iff {Γ : Type*} [Mul Γ] {S T : Set Γ} {g : Γ} :
    g ∈ rightQuotientSet S T ↔ ∃ t ∈ T, g * t ∈ S := Iff.rfl

/-- Right quotient by a singleton `{t}`. -/
@[to_additive (attr := simp) addRightQuotientSet_singleton, simp]
theorem rightQuotientSet_singleton {Γ : Type*} [Mul Γ] (S : Set Γ) (t : Γ) :
    rightQuotientSet S {t} = {g : Γ | g * t ∈ S} := by
  ext g
  simp

/-- In a commutative semigroup, right quotient by `{t}` agrees with `Set.leftPreimageSet t S`. -/
@[to_additive addRightQuotientSet_singleton_eq_leftAddPreimageSet]
theorem rightQuotientSet_singleton_eq_leftPreimageSet {Γ : Type*} [CommSemigroup Γ]
    (S : Set Γ) (t : Γ) :
    rightQuotientSet S {t} = Set.leftPreimageSet t S := by
  ext g
  simp [mul_comm]

/-- In a commutative semigroup, right quotient by a finite set `F` is the union of left-translation
preimages over `t ∈ F`. -/
@[to_additive addRightQuotientSet_coe_finset_eq_biUnion]
theorem rightQuotientSet_coe_finset_eq_biUnion {Γ : Type*} [CommSemigroup Γ]
    (S : Set Γ) (F : Finset Γ) :
    rightQuotientSet S (F : Set Γ) = ⋃ t ∈ F, Set.leftPreimageSet t S := by
  ext g
  simp [mul_comm]

/-- In a commutative semigroup, a subset `S` is syndetic if and only if `rightQuotientSet S F`
covers `Γ` for some finite set `F`. -/
@[to_additive isAddSyndeticSet_iff_exists_addRightQuotientSet_eq_univ]
theorem isSyndeticSet_iff_exists_rightQuotientSet_eq_univ {Γ : Type*} [CommSemigroup Γ]
    {S : Set Γ} :
    S.IsSyndeticSet ↔ ∃ F : Finset Γ, rightQuotientSet S (F : Set Γ) = Set.univ := by
  rw [Set.isSyndeticSet_iff_iUnion_eq_univ]
  refine exists_congr fun F ↦ ?_
  rw [rightQuotientSet_coe_finset_eq_biUnion]

/-- In a nonempty commutative semigroup, a subset `T` is thick if and only if for every finite set
`F` there exists an element `t ∈ T` such that `t * f ∈ T` for all `f ∈ F`. -/
@[to_additive isAddThickSet_iff_exists_mem_add_subset]
theorem isThickSet_iff_exists_mem_mul_subset {Γ : Type*} [CommSemigroup Γ] [Nonempty Γ]
    {T : Set Γ} :
    T.IsThickSet ↔ ∀ F : Finset Γ, ∃ t ∈ T, ∀ f ∈ F, t * f ∈ T := by
  classical
  rw [Set.isThickSet_iff]
  constructor
  · intro hT F
    obtain ⟨g₀⟩ := ‹Nonempty Γ›
    let F' : Finset Γ := insert g₀ (F.image (· * g₀))
    obtain ⟨s, hs⟩ := hT F'
    refine ⟨g₀ * s, hs g₀ (Finset.mem_insert_self g₀ _), fun f hf ↦ ?_⟩
    have hmem : f * g₀ ∈ F' :=
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨f, hf, rfl⟩)
    have hfs : (f * g₀) * s ∈ T := hs (f * g₀) hmem
    rwa [mul_assoc, mul_comm f (g₀ * s)] at hfs
  · intro hT F
    obtain ⟨t, _, ht⟩ := hT F
    exact ⟨t, fun f hf ↦ by rw [mul_comm]; exact ht f hf⟩

/-- A subset `A` of a semigroup is piecewise syndetic if and only if `A = T ∩ S` for some thick set
`T` and syndetic set `S`. -/
@[to_additive isAddPiecewiseSyndeticSet_iff_exists_thick_inter_syndetic]
theorem isPiecewiseSyndeticSet_iff_exists_thick_inter_syndetic {Γ : Type*} [Semigroup Γ]
    {A : Set Γ} :
    A.IsPiecewiseSyndeticSet ↔ ∃ T S : Set Γ, T.IsThickSet ∧ S.IsSyndeticSet ∧ A = T ∩ S := by
  rw [Set.isPiecewiseSyndeticSet_iff_exists_isSyndeticSet_inter_isThickSet]
  constructor
  · rintro ⟨S, T, hS, hT, rfl⟩
    exact ⟨T, S, hT, hS, Set.inter_comm S T⟩
  · rintro ⟨T, S, hT, hS, rfl⟩
    exact ⟨S, T, hS, hT, Set.inter_comm T S⟩

/-- Structure-versus-randomness dichotomy for binary covers of a semigroup: if `R ∪ B = Set.univ`,
then either both `R` and `B` are thick, or both are syndetic, or one of them is simultaneously
thick and syndetic. -/
@[to_additive two_cover_addThick_or_addSyndetic_dichotomy]
theorem two_cover_thick_or_syndetic_dichotomy {Γ : Type*} [Semigroup Γ] {R B : Set Γ}
    (hcov : R ∪ B = Set.univ) :
    (R.IsThickSet ∧ B.IsThickSet) ∨
      (R.IsSyndeticSet ∧ B.IsSyndeticSet) ∨
      (R.IsThickSet ∧ R.IsSyndeticSet) ∨
      (B.IsThickSet ∧ B.IsSyndeticSet) := by
  have hRc_sub : Rᶜ ⊆ B := fun x hxR ↦ by
    have hx : x ∈ R ∪ B := hcov.symm ▸ Set.mem_univ x
    exact hx.resolve_left hxR
  have hBc_sub : Bᶜ ⊆ R := fun x hxB ↦ by
    have hx : x ∈ R ∪ B := hcov.symm ▸ Set.mem_univ x
    exact hx.resolve_right hxB
  by_cases hR : R.IsThickSet
  · by_cases hB : B.IsThickSet
    · exact Or.inl ⟨hR, hB⟩
    · have hR_syn : R.IsSyndeticSet :=
        Set.isSyndeticSet_iff_not_isThickSet_compl.mpr fun hRc ↦ hB (hRc.mono hRc_sub)
      exact Or.inr (Or.inr (Or.inl ⟨hR, hR_syn⟩))
  · have hB_syn : B.IsSyndeticSet :=
      Set.isSyndeticSet_iff_not_isThickSet_compl.mpr fun hBc ↦ hR (hBc.mono hBc_sub)
    by_cases hB : B.IsThickSet
    · exact Or.inr (Or.inr (Or.inr ⟨hB, hB_syn⟩))
    · have hR_syn : R.IsSyndeticSet :=
        Set.isSyndeticSet_iff_not_isThickSet_compl.mpr fun hRc ↦ hB (hRc.mono hRc_sub)
      exact Or.inr (Or.inl ⟨hR_syn, hB_syn⟩)

/-- Binary cover alternative: if `R ∪ B = Set.univ`, then either both `R` and `B` are thick, or at
least one of `R`, `B` is syndetic. -/
@[to_additive two_cover_both_addThick_or_exists_addSyndetic]
theorem two_cover_both_thick_or_exists_syndetic {Γ : Type*} [Semigroup Γ] {R B : Set Γ}
    (hcov : R ∪ B = Set.univ) :
    (R.IsThickSet ∧ B.IsThickSet) ∨ R.IsSyndeticSet ∨ B.IsSyndeticSet := by
  rcases two_cover_thick_or_syndetic_dichotomy hcov with
    hboth | ⟨hRs, _⟩ | ⟨_, hRs⟩ | ⟨_, hBs⟩
  · exact Or.inl hboth
  · exact Or.inr (Or.inl hRs)
  · exact Or.inr (Or.inl hRs)
  · exact Or.inr (Or.inr hBs)

/-- Dual property `(multiplicatively central)*` on `ℕ+`: a subset `A ⊆ ℕ+` intersects every
multiplicatively central subset `C ⊆ ℕ+`. -/
def IsMultCentralStar (A : Set ℕ+) : Prop :=
  ∀ ⦃C : Set ℕ+⦄, C.IsCentralSet → (A ∩ C).Nonempty

/-- Definitional equation for `IsMultCentralStar`. -/
theorem isMultCentralStar_def (A : Set ℕ+) :
    IsMultCentralStar A = (∀ ⦃C : Set ℕ+⦄, C.IsCentralSet → (A ∩ C).Nonempty) :=
  id rfl

/-- Unfolding equivalence for `IsMultCentralStar`. -/
@[simp, grind =]
theorem isMultCentralStar_iff {A : Set ℕ+} :
    IsMultCentralStar A ↔ ∀ ⦃C : Set ℕ+⦄, C.IsCentralSet → (A ∩ C).Nonempty := Iff.rfl

/-- Characterization of `IsMultCentralStar` via `SetFamily.dual`. -/
theorem isMultCentralStar_iff_mem_dual {A : Set ℕ+} :
    IsMultCentralStar A ↔ A ∈ SetFamily.dual {C : Set ℕ+ | C.IsCentralSet} := Iff.rfl

/-- Upward closure of `IsMultCentralStar`. -/
theorem IsMultCentralStar.mono {A B : Set ℕ+} (hA : IsMultCentralStar A) (hAB : A ⊆ B) :
    IsMultCentralStar B :=
  fun C hC ↦ (hA hC).mono (Set.inter_subset_inter_left C hAB)

/-- The universal set `Set.univ : Set ℕ+` is `(multiplicatively central)*`. -/
theorem isMultCentralStar_univ : IsMultCentralStar Set.univ := by
  intro C hC
  by_contra hemp
  rw [Set.univ_inter, Set.not_nonempty_iff_eq_empty] at hemp
  exact Set.not_isCentralSet_empty (hemp ▸ hC)

/-- Every `(multiplicatively central)*` subset of `ℕ+` is nonempty. -/
theorem IsMultCentralStar.nonempty {A : Set ℕ+} (hA : IsMultCentralStar A) : A.Nonempty := by
  obtain ⟨x, hxA, _⟩ := hA (Set.isCentralSet_univ (S := ℕ+))
  exact ⟨x, hxA⟩

/-- Every `(multiplicatively central)*` subset of `ℕ+` is multiplicatively syndetic. -/
theorem IsMultCentralStar.isSyndeticSet {A : Set ℕ+} (hA : IsMultCentralStar A) :
    A.IsSyndeticSet :=
  Set.isSyndeticSet_iff_forall_isThickSet_inter_nonempty.mpr fun _ hT ↦ hA hT.isCentralSet

/-- Intersection closure of `IsMultCentralStar` on `ℕ+`. -/
theorem IsMultCentralStar.inter {A B : Set ℕ+} (hA : IsMultCentralStar A)
    (hB : IsMultCentralStar B) : IsMultCentralStar (A ∩ B) := by
  classical
  have hup : SetFamily.IsUpward {C : Set ℕ+ | C.IsCentralSet} :=
    fun _ _ hsub hC ↦ hC.mono hsub
  have hram : SetFamily.HasRamseyProperty {C : Set ℕ+ | C.IsCentralSet} := by
    intro C₁ C₂ hC
    let f : Bool → Set ℕ+ := fun b ↦ if b then C₁ else C₂
    have hcov : C₁ ∪ C₂ ⊆ ⋃ b ∈ (Finset.univ : Finset Bool), f b := by
      rintro x (hx₁ | hx₂)
      · exact Set.mem_iUnion₂.mpr ⟨true, Finset.mem_univ _, hx₁⟩
      · exact Set.mem_iUnion₂.mpr ⟨false, Finset.mem_univ _, hx₂⟩
    obtain ⟨b, -, hb⟩ := hC.exists_mem_inter_isCentralSet hcov
    cases b
    · exact Or.inr (hb.mono Set.inter_subset_right)
    · exact Or.inl (hb.mono Set.inter_subset_right)
  exact (SetFamily.isFilter_dual_iff_hasRamseyProperty hup).mpr hram hA hB

/-! ### Dilation, Shift, Partition Regularity, Thickness, and Syndetic-IP Lemmas -/

/-- Translation preimage invariance of piecewise syndetic sets in a commutative semigroup. -/
@[to_additive IsAddPiecewiseSyndeticSet.leftAddPreimageSet
  /-- Additive shift invariance of additively piecewise syndetic sets in a commutative additive
  semigroup: if `A` is additively piecewise syndetic, then `Set.leftAddPreimageSet n A` (`A - n`)
  is additively piecewise syndetic for every `n`. -/]
theorem IsPiecewiseSyndeticSet.leftPreimageSet {Γ : Type*} [CommSemigroup Γ] {A : Set Γ}
    (hA : A.IsPiecewiseSyndeticSet) (n : Γ) :
    (Set.leftPreimageSet n A).IsPiecewiseSyndeticSet := by
  obtain ⟨G, hGne, hT⟩ := Set.isPiecewiseSyndeticSet_iff.mp hA
  refine Set.isPiecewiseSyndeticSet_iff.mpr ⟨G, hGne, ?_⟩
  have hTn : (Set.leftPreimageSet n (⋃ g ∈ G, Set.leftPreimageSet g A)).IsThickSet :=
    hT.preimage_mul_left n
  refine hTn.mono fun x hx ↦ ?_
  rw [Set.mem_leftPreimageSet_iff, Set.mem_iUnion₂] at hx
  obtain ⟨g, hgG, hgx⟩ := hx
  rw [Set.mem_leftPreimageSet_iff, mul_left_comm] at hgx
  exact Set.mem_iUnion₂.mpr
    ⟨g, hgG, Set.mem_leftPreimageSet_iff.mpr (Set.mem_leftPreimageSet_iff.mpr hgx)⟩

/-- Exact multiplicative dilation invariance of additively piecewise syndetic subsets of `ℕ+`:
`(m • A).IsAddPiecewiseSyndeticSet ↔ A.IsAddPiecewiseSyndeticSet`. -/
theorem isAddPiecewiseSyndeticSet_smul_iff (m : ℕ+) (A : Set ℕ+) :
    (m • A).IsAddPiecewiseSyndeticSet ↔ A.IsAddPiecewiseSyndeticSet := by
  classical
  constructor
  · intro hmA
    obtain ⟨G, _, hT⟩ := Set.isAddPiecewiseSyndeticSet_iff.mp hmA
    let M : ℕ := G.sup PNat.val + (m : ℕ)
    have hM_pos : 0 < M := Nat.add_pos_right _ m.pos
    let G_div : Finset ℕ+ :=
      (Finset.univ : Finset (Fin M)).image fun i ↦ (⟨i.1 + 1, Nat.succ_pos _⟩ : ℕ+)
    have hG_div_ne : G_div.Nonempty :=
      ⟨⟨1, Nat.one_pos⟩, Finset.mem_image.mpr ⟨⟨0, hM_pos⟩, Finset.mem_univ _, rfl⟩⟩
    refine Set.isAddPiecewiseSyndeticSet_iff.mpr ⟨G_div, hG_div_ne, ?_⟩
    rw [Set.isAddThickSet_iff]
    intro F
    let F' : Finset ℕ+ := F.image fun f ↦ m * (f + 1)
    obtain ⟨s, hs⟩ := Set.isAddThickSet_iff.mp hT F'
    let q_s : ℕ := (s : ℕ) / (m : ℕ)
    let r_s : ℕ := (s : ℕ) % (m : ℕ)
    have hs_div : (m : ℕ) * q_s + r_s = (s : ℕ) := Nat.div_add_mod (s : ℕ) (m : ℕ)
    have hr_lt : r_s < (m : ℕ) := Nat.mod_lt (s : ℕ) m.pos
    let s' : ℕ+ := ⟨q_s + 1, Nat.succ_pos _⟩
    refine ⟨s', fun f hfF ↦ ?_⟩
    have hmemF' : m * (f + 1) ∈ F' := Finset.mem_image.mpr ⟨f, hfF, rfl⟩
    have hmemT := hs (m * (f + 1)) hmemF'
    rw [Set.mem_iUnion₂] at hmemT
    obtain ⟨g, hgG, hgs⟩ := hmemT
    rw [Set.mem_leftAddPreimageSet_iff] at hgs
    rcases hgs with ⟨a, haA, hma⟩
    have hma_nat : (m : ℕ) * (a : ℕ) =
        ((g : ℕ) + r_s) + (m : ℕ) * ((f : ℕ) + (q_s + 1)) := by
      have hval : ((m • a : ℕ+) : ℕ) = ((g + (m * (f + 1) + s) : ℕ+) : ℕ) :=
        congrArg PNat.val hma
      change (m : ℕ) * (a : ℕ) = (g : ℕ) + ((m : ℕ) * ((f : ℕ) + 1) + (s : ℕ)) at hval
      rw [← hs_div] at hval
      linarith
    have hmod : ((g : ℕ) + r_s) % (m : ℕ) = 0 := by
      have h1 := congrArg (· % (m : ℕ)) hma_nat
      rw [Nat.mul_mod_right, Nat.add_mul_mod_self_left] at h1
      exact h1.symm
    have hdvd : (m : ℕ) * (((g : ℕ) + r_s) / (m : ℕ)) = (g : ℕ) + r_s :=
      Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
    let d_nat : ℕ := ((g : ℕ) + r_s) / (m : ℕ)
    have hd_pos : 0 < d_nat := by
      rcases Nat.eq_zero_or_pos d_nat with h0 | hpos
      · have hg_pos : 0 < (g : ℕ) := g.pos
        change (m : ℕ) * d_nat = (g : ℕ) + r_s at hdvd
        rw [h0, mul_zero] at hdvd
        omega
      · exact hpos
    have hd_le : d_nat ≤ M := by
      have hg_le : (g : ℕ) ≤ G.sup PNat.val := Finset.le_sup (f := PNat.val) hgG
      have hm_pos : 1 ≤ (m : ℕ) := m.pos
      have hmul_le : 1 * d_nat ≤ (m : ℕ) * d_nat := Nat.mul_le_mul_right d_nat hm_pos
      change (m : ℕ) * d_nat = (g : ℕ) + r_s at hdvd
      dsimp only [M]
      omega
    let d : ℕ+ := ⟨d_nat, hd_pos⟩
    have hd_mem : d ∈ G_div := by
      refine Finset.mem_image.mpr ⟨⟨d_nat - 1, by omega⟩, Finset.mem_univ _, ?_⟩
      exact PNat.eq (by change d_nat - 1 + 1 = d_nat; omega)
    have ha_eq : d + (f + s') = a := by
      apply PNat.eq
      apply Nat.eq_of_mul_eq_mul_left m.pos
      change (m : ℕ) * (d_nat + ((f : ℕ) + (q_s + 1))) = (m : ℕ) * (a : ℕ)
      rw [Nat.mul_add, hdvd, ← hma_nat]
    exact Set.mem_iUnion₂.mpr
      ⟨d, hd_mem, Set.mem_leftAddPreimageSet_iff.mpr (ha_eq.symm ▸ haA)⟩
  · intro hA
    obtain ⟨G, ⟨g₀, hg₀G⟩, hT⟩ := Set.isAddPiecewiseSyndeticSet_iff.mp hA
    let G' : Finset ℕ+ :=
      G.biUnion fun g ↦
        (Finset.univ : Finset (Fin (m : ℕ))).image fun r ↦
          m * g + ⟨r.1 + 1, Nat.succ_pos _⟩
    have hG'_ne : G'.Nonempty :=
      ⟨m * g₀ + 1, Finset.mem_biUnion.mpr ⟨g₀, hg₀G,
        Finset.mem_image.mpr ⟨⟨0, m.pos⟩, Finset.mem_univ _, rfl⟩⟩⟩
    refine Set.isAddPiecewiseSyndeticSet_iff.mpr ⟨G', hG'_ne, ?_⟩
    rw [Set.isAddThickSet_iff]
    intro F
    let qOf : ℕ+ → ℕ+ := fun u ↦ ⟨(u : ℕ) / (m : ℕ) + 1, Nat.succ_pos _⟩
    obtain ⟨s, hs⟩ := Set.isAddThickSet_iff.mp hT (F.image qOf)
    refine ⟨m * s, fun u huF ↦ ?_⟩
    have hq_mem : qOf u + s ∈ ⋃ g ∈ G, Set.leftAddPreimageSet g A :=
      hs (qOf u) (Finset.mem_image.mpr ⟨u, huF, rfl⟩)
    rw [Set.mem_iUnion₂] at hq_mem
    obtain ⟨g, hgG, hga⟩ := hq_mem
    rw [Set.mem_leftAddPreimageSet_iff] at hga
    have hrem_lt : (u : ℕ) % (m : ℕ) < (m : ℕ) := Nat.mod_lt (u : ℕ) m.pos
    let r_u : Fin (m : ℕ) := ⟨(m : ℕ) - (u : ℕ) % (m : ℕ) - 1, by omega⟩
    let h : ℕ+ := m * g + ⟨r_u.1 + 1, Nat.succ_pos _⟩
    have hh_mem : h ∈ G' := Finset.mem_biUnion.mpr
      ⟨g, hgG, Finset.mem_image.mpr ⟨r_u, Finset.mem_univ _, rfl⟩⟩
    refine Set.mem_iUnion₂.mpr ⟨h, hh_mem, Set.mem_leftAddPreimageSet_iff.mpr ?_⟩
    refine ⟨g + (qOf u + s), hga, PNat.eq ?_⟩
    have hu_div : (m : ℕ) * ((u : ℕ) / (m : ℕ)) + (u : ℕ) % (m : ℕ) = (u : ℕ) :=
      Nat.div_add_mod (u : ℕ) (m : ℕ)
    have hr_val : r_u.1 + 1 = (m : ℕ) - (u : ℕ) % (m : ℕ) := by dsimp only [r_u]; omega
    have hpad : (r_u.1 + 1) + (u : ℕ) = (m : ℕ) * ((u : ℕ) / (m : ℕ) + 1) := by
      rw [hr_val, Nat.mul_add, Nat.mul_one]
      omega
    change (m : ℕ) * ((g : ℕ) + (((u : ℕ) / (m : ℕ) + 1) + (s : ℕ))) =
      ((m : ℕ) * (g : ℕ) + (r_u.1 + 1)) + ((u : ℕ) + (m : ℕ) * (s : ℕ))
    calc
      (m : ℕ) * ((g : ℕ) + (((u : ℕ) / (m : ℕ) + 1) + (s : ℕ)))
        = (m : ℕ) * (g : ℕ) + (m : ℕ) * ((u : ℕ) / (m : ℕ) + 1) + (m : ℕ) * (s : ℕ) := by ring
      _ = (m : ℕ) * (g : ℕ) + ((r_u.1 + 1) + (u : ℕ)) + (m : ℕ) * (s : ℕ) := by rw [← hpad]
      _ = ((m : ℕ) * (g : ℕ) + (r_u.1 + 1)) + ((u : ℕ) + (m : ℕ) * (s : ℕ)) := by ring

/-- Multiplicative dilation preserves additive piecewise syndeticity on `ℕ+`. -/
theorem IsAddPiecewiseSyndeticSet.smul_pnat {A : Set ℕ+} (hA : A.IsAddPiecewiseSyndeticSet)
    (m : ℕ+) : (m • A).IsAddPiecewiseSyndeticSet :=
  (isAddPiecewiseSyndeticSet_smul_iff m A).mpr hA

/-- Dividing an additively piecewise syndetic subset `B ⊆ m • Set.univ` by `m` preserves additive
piecewise syndeticity. -/
theorem IsAddPiecewiseSyndeticSet.leftPreimageSet_of_subset_smul {m : ℕ+} {B : Set ℕ+}
    (hB : B.IsAddPiecewiseSyndeticSet) (hsub : B ⊆ m • (Set.univ : Set ℕ+)) :
    (Set.leftPreimageSet m B).IsAddPiecewiseSyndeticSet := by
  have hsmul_eq : m • Set.leftPreimageSet m B = B := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact Set.mem_leftPreimageSet_iff.mp hx
    · intro hy
      rcases hsub hy with ⟨x, -, rfl⟩
      exact ⟨x, Set.mem_leftPreimageSet_iff.mpr hy, rfl⟩
  rw [← hsmul_eq] at hB
  exact (isAddPiecewiseSyndeticSet_smul_iff m (Set.leftPreimageSet m B)).mp hB

/-- Singleton right quotient of an additively piecewise syndetic subset `B ⊆ m • Set.univ` by
`{m}` is additively piecewise syndetic. -/
theorem IsAddPiecewiseSyndeticSet.rightQuotientSet_singleton_of_subset_smul {m : ℕ+} {B : Set ℕ+}
    (hB : B.IsAddPiecewiseSyndeticSet) (hsub : B ⊆ m • (Set.univ : Set ℕ+)) :
    (rightQuotientSet B {m}).IsAddPiecewiseSyndeticSet := by
  rw [rightQuotientSet_singleton_eq_leftPreimageSet]
  exact IsAddPiecewiseSyndeticSet.leftPreimageSet_of_subset_smul hB hsub

/-- Binary partition regularity of piecewise syndetic sets in a semigroup. -/
@[to_additive IsAddPiecewiseSyndeticSet.union_or
  /-- Binary partition regularity of additively piecewise syndetic sets: if `A ⊆ C₁ ∪ C₂` and
  `A` is additively piecewise syndetic, then `A ∩ C₁` or `A ∩ C₂` is additively piecewise
  syndetic. -/]
theorem IsPiecewiseSyndeticSet.union_or {Γ : Type*} [Semigroup Γ] {A C₁ C₂ : Set Γ}
    (hA : A.IsPiecewiseSyndeticSet) (hcov : A ⊆ C₁ ∪ C₂) :
    (A ∩ C₁).IsPiecewiseSyndeticSet ∨ (A ∩ C₂).IsPiecewiseSyndeticSet := by
  let f : Bool → Set Γ := fun b ↦ if b then C₁ else C₂
  have hcov' : A ⊆ ⋃ b ∈ (Finset.univ : Finset Bool), f b := by
    intro x hx
    rcases hcov hx with hx₁ | hx₂
    · exact Set.mem_iUnion₂.mpr ⟨true, Finset.mem_univ _, hx₁⟩
    · exact Set.mem_iUnion₂.mpr ⟨false, Finset.mem_univ _, hx₂⟩
  obtain ⟨b, -, hb⟩ := hA.exists_mem_inter_isPiecewiseSyndeticSet hcov'
  cases b
  · exact Or.inr hb
  · exact Or.inl hb

/-- Finite-coloring partition regularity of `ℕ+` for additively piecewise syndetic sets: for every
coloring `c : ℕ+ → κ` into a finite palette `κ`, some color class is additively piecewise
syndetic. -/
theorem exists_color_isAddPiecewiseSyndeticSet {κ : Type*} [Finite κ] (c : ℕ+ → κ) :
    ∃ col : κ, ({n : ℕ+ | c n = col}).IsAddPiecewiseSyndeticSet := by
  classical
  cases nonempty_fintype κ
  have hcov : (Set.univ : Set ℕ+) ⊆ ⋃ col ∈ (Finset.univ : Finset κ), {n : ℕ+ | c n = col} := by
    intro n _
    exact Set.mem_iUnion₂.mpr ⟨c n, Finset.mem_univ _, rfl⟩
  obtain ⟨col, -, hps⟩ :=
    (Set.isAddPiecewiseSyndeticSet_univ (S := ℕ+)).exists_mem_inter_isAddPiecewiseSyndeticSet hcov
  rw [Set.univ_inter] at hps
  exact ⟨col, hps⟩

/-- Finite-coloring partition regularity of additively piecewise syndetic subsets of `ℕ+`: for
every additively piecewise syndetic `A ⊆ ℕ+` and coloring `c : ℕ+ → κ` into a finite palette `κ`,
there exists a color `col : κ` such that `{x ∈ A | c x = col}` is additively piecewise syndetic. -/
theorem IsAddPiecewiseSyndeticSet.exists_color_subset {κ : Type*} [Finite κ] {A : Set ℕ+}
    (hA : A.IsAddPiecewiseSyndeticSet) (c : ℕ+ → κ) :
    ∃ col : κ, ({x ∈ A | c x = col}).IsAddPiecewiseSyndeticSet := by
  classical
  cases nonempty_fintype κ
  have hcov : A ⊆ ⋃ col ∈ (Finset.univ : Finset κ), {x : ℕ+ | c x = col} := by
    intro x _
    exact Set.mem_iUnion₂.mpr ⟨c x, Finset.mem_univ _, rfl⟩
  obtain ⟨col, -, hps⟩ := hA.exists_mem_inter_isAddPiecewiseSyndeticSet hcov
  exact ⟨col, hps⟩

/-- Finite-cover partition regularity of multiplicatively central subsets of `ℕ+`: in any finite
cover of `ℕ+`, at least one piece is multiplicatively central. -/
theorem exists_mem_isCentralSet_of_cover {ι : Type*} (I : Finset ι) (S : ι → Set ℕ+)
    (hcov : (Set.univ : Set ℕ+) ⊆ ⋃ i ∈ I, S i) :
    ∃ i ∈ I, (S i).IsCentralSet := by
  obtain ⟨i, hiI, hc⟩ :=
    (Set.isCentralSet_univ (S := ℕ+)).exists_mem_inter_isCentralSet hcov
  rw [Set.univ_inter] at hc
  exact ⟨i, hiI, hc⟩

/-- Finite-multiplier stabilization of multiplicatively thick sets in a commutative semigroup:
if `T` is thick and `F` is finite, then `{t ∈ T | ∀ f ∈ F, t * f ∈ T}` is thick. -/
theorem isThickSet_stabilizer {Γ : Type*} [CommSemigroup Γ] {T : Set Γ}
    (hT : T.IsThickSet) (F : Finset Γ) :
    ({t ∈ T | ∀ f ∈ F, t * f ∈ T}).IsThickSet :=
  hT.setOf_forall_mul_mem F

/-- Intersecting a multiplicatively thick subset `T ⊆ ℕ+` with an additively `IP_r*` subset
`I ⊆ ℕ+` preserves multiplicative thickness. -/
theorem isThickSet_inter_isIPrStar {r : ℕ} {T I : Set ℕ+}
    (hT : T.IsThickSet) (hI : I.IsIPrStar r) :
    (T ∩ I).IsThickSet :=
  hT.inter_isIPrStar_pnat hI

/-- Multiplicative dilation invariance of additive IP sets in `ℕ+`: if `A ⊆ ℕ+` is an additive IP
set, then `m • A` is an additive IP set for every `m : ℕ+`. -/
theorem isIPSet_smul_pnat {A : Set ℕ+} (hA : A.IsIPSet) (m : ℕ+) : (m • A).IsIPSet := by
  obtain ⟨a, ha⟩ := Set.isIPSet_iff.mp hA
  refine Set.isIPSet_iff.mpr ⟨a.map (fun x ↦ m * x), fun y hy ↦ ?_⟩
  obtain ⟨H, hHne, hsum⟩ := Hindman.fs_pnat_iff_exists_finsetSum.mp hy
  have hsum_mul : (y : ℕ) = (m : ℕ) * ∑ t ∈ H, (a.get t : ℕ) := by
    rw [← hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rfl
  let x : ℕ+ := ⟨∑ t ∈ H, (a.get t : ℕ), Finset.sum_pos (fun t _ ↦ (a.get t).pos) hHne⟩
  have hxFS : Hindman.FS a x := Hindman.fs_pnat_iff_exists_finsetSum.mpr ⟨H, hHne, rfl⟩
  exact ⟨x, ha x hxFS, PNat.eq hsum_mul.symm⟩

/-- Every multiplicatively syndetic subset of `ℕ+` is an additive IP set. -/
theorem isIPSet_of_isSyndeticSet_pnat {S : Set ℕ+} (hS : S.IsSyndeticSet) : S.IsIPSet := by
  obtain ⟨F, hcov⟩ := Set.isSyndeticSet_iff_iUnion_eq_univ.mp hS
  have huniv_ip : (⋃ f ∈ F, Set.leftPreimageSet f S).IsIPSet := by
    rw [hcov]
    exact Set.isIPSet_univ
  obtain ⟨f, -, hf_ip⟩ :=
    Set.hasRamseyProperty_setOf_isIPSet.biUnion_finset Set.not_isIPSet_empty huniv_ip
  refine (isIPSet_smul_pnat hf_ip f).mono ?_
  rintro y ⟨x, hx, rfl⟩
  exact Set.mem_leftPreimageSet_iff.mp hx

/-! ### Polynomial Van der Waerden, Rational Linear Shifts, and Products of Sums -/

/-- A finite set `P` of rational polynomials belongs to `x ℚ[x]`, i.e., every `p ∈ P` has zero
constant term (`p.eval 0 = 0`). -/
def IsZeroConstRatPoly (P : Finset (Polynomial ℚ)) : Prop :=
  ∀ p ∈ P, p.eval 0 = 0

/-- Definitional equation for `IsZeroConstRatPoly`. -/
theorem isZeroConstRatPoly_def (P : Finset (Polynomial ℚ)) :
    IsZeroConstRatPoly P = (∀ p ∈ P, p.eval 0 = 0) :=
  id rfl

/-- Unfolding equivalence for `IsZeroConstRatPoly`. -/
@[simp, grind =]
theorem isZeroConstRatPoly_iff {P : Finset (Polynomial ℚ)} :
    IsZeroConstRatPoly P ↔ ∀ p ∈ P, p.eval 0 = 0 := Iff.rfl

/-- A finite set `P` of integer polynomials has zero constant terms (`p.eval 0 = 0` for all
`p ∈ P`). -/
def IsZeroConstIntPoly (P : Finset (Polynomial ℤ)) : Prop :=
  ∀ p ∈ P, p.eval 0 = 0

/-- Definitional equation for `IsZeroConstIntPoly`. -/
theorem isZeroConstIntPoly_def (P : Finset (Polynomial ℤ)) :
    IsZeroConstIntPoly P = (∀ p ∈ P, p.eval 0 = 0) :=
  id rfl

/-- Unfolding equivalence for `IsZeroConstIntPoly`. -/
@[simp, grind =]
theorem isZeroConstIntPoly_iff {P : Finset (Polynomial ℤ)} :
    IsZeroConstIntPoly P ↔ ∀ p ∈ P, p.eval 0 = 0 := Iff.rfl

/-- Canonical injective coefficient-cast embedding `Polynomial ℤ ↪ Polynomial ℚ`. -/
noncomputable def intToRatPolyEmbedding : Polynomial ℤ ↪ Polynomial ℚ :=
  ⟨Polynomial.map (Int.castRingHom ℚ), Polynomial.map_injective _ Int.cast_injective⟩

/-- Definitional equation for `intToRatPolyEmbedding`. -/
theorem intToRatPolyEmbedding_def :
    intToRatPolyEmbedding =
      ⟨Polynomial.map (Int.castRingHom ℚ), Polynomial.map_injective _ Int.cast_injective⟩ :=
  id rfl

/-- Application of `intToRatPolyEmbedding` maps coefficients via `Int.castRingHom ℚ`. -/
@[simp, grind =]
theorem intToRatPolyEmbedding_apply (p : Polynomial ℤ) :
    intToRatPolyEmbedding p = p.map (Int.castRingHom ℚ) :=
  id rfl

/-- Mapping a finite set of integer polynomials into `Polynomial ℚ` preserves the zero-constant
condition. -/
theorem isZeroConstRatPoly_map_intToRat_iff {P : Finset (Polynomial ℤ)} :
    IsZeroConstRatPoly (P.map intToRatPolyEmbedding) ↔ IsZeroConstIntPoly P := by
  simp only [isZeroConstRatPoly_iff, isZeroConstIntPoly_iff, Finset.mem_map,
    intToRatPolyEmbedding_apply]
  constructor
  · intro h p hp
    have hq := h (p.map (Int.castRingHom ℚ)) ⟨p, hp, rfl⟩
    have heval : (p.map (Int.castRingHom ℚ)).eval (0 : ℚ) = ((p.eval 0 : ℤ) : ℚ) := by simp
    rw [heval, Int.cast_eq_zero] at hq
    exact hq
  · rintro h _ ⟨p, hp, rfl⟩
    have heval : (p.map (Int.castRingHom ℚ)).eval (0 : ℚ) = ((p.eval 0 : ℤ) : ℚ) := by simp
    rw [heval, h p hp, Int.cast_zero]

/-- Integral polynomial shift preimage `{a ∈ ℕ+ | ∃ b ∈ A, (b : ℤ) = (a : ℤ) + p.eval (d : ℤ)}`. -/
def intPolyShiftPreimage (p : Polynomial ℤ) (d : ℕ+) (A : Set ℕ+) : Set ℕ+ :=
  {a : ℕ+ | ∃ b ∈ A, ((b : ℕ) : ℤ) = ((a : ℕ) : ℤ) + p.eval ((d : ℕ) : ℤ)}

/-- Definitional equation for `intPolyShiftPreimage`. -/
theorem intPolyShiftPreimage_def (p : Polynomial ℤ) (d : ℕ+) (A : Set ℕ+) :
    intPolyShiftPreimage p d A =
      {a : ℕ+ | ∃ b ∈ A, ((b : ℕ) : ℤ) = ((a : ℕ) : ℤ) + p.eval ((d : ℕ) : ℤ)} :=
  id rfl

/-- Membership characterization for `intPolyShiftPreimage`. -/
@[simp, grind =]
theorem mem_intPolyShiftPreimage_iff {p : Polynomial ℤ} {d a : ℕ+} {A : Set ℕ+} :
    a ∈ intPolyShiftPreimage p d A ↔
      ∃ b ∈ A, ((b : ℕ) : ℤ) = ((a : ℕ) : ℤ) + p.eval ((d : ℕ) : ℤ) := Iff.rfl

/-- `Set.ratPolyShiftPreimage` along a cast integer polynomial agrees with
`intPolyShiftPreimage`. -/
@[simp]
theorem ratPolyShiftPreimage_map_intCast (p : Polynomial ℤ) (d : ℕ+) (A : Set ℕ+) :
    Set.ratPolyShiftPreimage (p.map (Int.castRingHom ℚ)) d A = intPolyShiftPreimage p d A := by
  ext a
  simp only [Set.mem_ratPolyShiftPreimage_iff, mem_intPolyShiftPreimage_iff]
  refine exists_congr fun b ↦ and_congr_right fun _ ↦ ?_
  have heval : (p.map (Int.castRingHom ℚ)).eval ((d : ℕ) : ℚ) =
      ((p.eval ((d : ℕ) : ℤ) : ℤ) : ℚ) := by simp
  rw [heval]
  exact_mod_cast Iff.rfl

/-- Rational linear shift preimage `A - q * d = {a ∈ ℕ+ | ∃ b ∈ A, (b : ℚ) = (a : ℚ) + q * d}`. -/
def ratShiftPreimage (q : ℚ) (d : ℕ+) (A : Set ℕ+) : Set ℕ+ :=
  {a : ℕ+ | ∃ b ∈ A, ((b : ℕ) : ℚ) = ((a : ℕ) : ℚ) + q * ((d : ℕ) : ℚ)}

/-- Definitional equation for `ratShiftPreimage`. -/
theorem ratShiftPreimage_def (q : ℚ) (d : ℕ+) (A : Set ℕ+) :
    ratShiftPreimage q d A =
      {a : ℕ+ | ∃ b ∈ A, ((b : ℕ) : ℚ) = ((a : ℕ) : ℚ) + q * ((d : ℕ) : ℚ)} :=
  id rfl

/-- Membership characterization for `ratShiftPreimage`. -/
@[simp, grind =]
theorem mem_ratShiftPreimage_iff {q : ℚ} {d a : ℕ+} {A : Set ℕ+} :
    a ∈ ratShiftPreimage q d A ↔
      ∃ b ∈ A, ((b : ℕ) : ℚ) = ((a : ℕ) : ℚ) + q * ((d : ℕ) : ℚ) := Iff.rfl

/-- `ratShiftPreimage q d A` coincides with `Set.ratPolyShiftPreimage (C q * X) d A`. -/
theorem ratShiftPreimage_eq_ratPolyShiftPreimage (q : ℚ) (d : ℕ+) (A : Set ℕ+) :
    ratShiftPreimage q d A = Set.ratPolyShiftPreimage (Polynomial.C q * Polynomial.X) d A := by
  ext a
  simp [Set.mem_ratPolyShiftPreimage_iff]

/-- Zero rational shift acts as the identity on `Set ℕ+`. -/
@[simp]
theorem ratShiftPreimage_zero (d : ℕ+) (A : Set ℕ+) :
    ratShiftPreimage 0 d A = A := by
  rw [ratShiftPreimage_eq_ratPolyShiftPreimage, map_zero, zero_mul, Set.ratPolyShiftPreimage_zero]

/-- Monotonicity of `ratShiftPreimage` in the target set `A`. -/
theorem ratShiftPreimage_mono {q : ℚ} {d : ℕ+} {A B : Set ℕ+} (hAB : A ⊆ B) :
    ratShiftPreimage q d A ⊆ ratShiftPreimage q d B :=
  fun _ ⟨b, hb, heq⟩ ↦ ⟨b, hAB hb, heq⟩

/-- Monotonicity of `Set.ratPolyShiftPreimage` in the target set `A`. -/
theorem ratPolyShiftPreimage_mono {p : Polynomial ℚ} {d : ℕ+} {A B : Set ℕ+} (hAB : A ⊆ B) :
    Set.ratPolyShiftPreimage p d A ⊆ Set.ratPolyShiftPreimage p d B :=
  fun _ ⟨b, hb, heq⟩ ↦ ⟨b, hAB hb, heq⟩

/-- Scaling property for `Set.ratPolyShiftPreimage` under multiplication by `f : ℕ+`: if `a` lies
in the `(p / f)`-shift preimage of `Set.leftPreimageSet f S`, then `f * a` lies in the `p`-shift
preimage of `S`. -/
theorem mul_mem_ratPolyShiftPreimage_of_div {p : Polynomial ℚ} {f d a : ℕ+} {S : Set ℕ+}
    (h : a ∈ Set.ratPolyShiftPreimage (Polynomial.C ((f : ℕ) : ℚ)⁻¹ * p) d
      (Set.leftPreimageSet f S)) :
    f * a ∈ Set.ratPolyShiftPreimage p d S := by
  obtain ⟨z, hz, heq⟩ := Set.mem_ratPolyShiftPreimage_iff.mp h
  rw [Polynomial.eval_mul, Polynomial.eval_C] at heq
  have hf0 : ((f : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr f.pos.ne'
  refine Set.mem_ratPolyShiftPreimage_iff.mpr ⟨f * z, Set.mem_leftPreimageSet_iff.mp hz, ?_⟩
  simp only [PNat.mul_coe, Nat.cast_mul]
  calc
    ((f : ℕ) : ℚ) * ((z : ℕ) : ℚ) =
        ((f : ℕ) : ℚ) * (((a : ℕ) : ℚ) + ((f : ℕ) : ℚ)⁻¹ * p.eval ((d : ℕ) : ℚ)) := by rw [heq]
    _ = ((f : ℕ) : ℚ) * ((a : ℕ) : ℚ) + p.eval ((d : ℕ) : ℚ) := by
        rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hf0, one_mul]

/-- Scaling property for `ratShiftPreimage` under multiplication by `f : ℕ+` into `S`. -/
theorem mul_mem_ratShiftPreimage_of_div {q : ℚ} {f d a : ℕ+} {S : Set ℕ+}
    (h : a ∈ ratShiftPreimage (q / ((f : ℕ) : ℚ)) d (Set.leftPreimageSet f S)) :
    f * a ∈ ratShiftPreimage q d S := by
  obtain ⟨z, hz, heq⟩ := mem_ratShiftPreimage_iff.mp h
  have hf0 : ((f : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr f.pos.ne'
  refine mem_ratShiftPreimage_iff.mpr ⟨f * z, Set.mem_leftPreimageSet_iff.mp hz, ?_⟩
  simp only [PNat.mul_coe, Nat.cast_mul]
  calc
    ((f : ℕ) : ℚ) * ((z : ℕ) : ℚ) =
        ((f : ℕ) : ℚ) * (((a : ℕ) : ℚ) + (q / ((f : ℕ) : ℚ)) * ((d : ℕ) : ℚ)) := by rw [heq]
    _ = ((f : ℕ) : ℚ) * ((a : ℕ) : ℚ) + q * ((d : ℕ) : ℚ) := by
        field_simp

/-- Scaling property for `ratShiftPreimage` into a forward dilation `f • D`. -/
theorem mul_mem_ratShiftPreimage_smul_of_div {q : ℚ} {f d a : ℕ+} {D : Set ℕ+}
    (h : a ∈ ratShiftPreimage (q / ((f : ℕ) : ℚ)) d D) :
    f * a ∈ ratShiftPreimage q d (f • D) := by
  obtain ⟨z, hz, heq⟩ := mem_ratShiftPreimage_iff.mp h
  have hf0 : ((f : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr f.pos.ne'
  refine mem_ratShiftPreimage_iff.mpr ⟨f * z, ⟨z, hz, rfl⟩, ?_⟩
  simp only [PNat.mul_coe, Nat.cast_mul]
  calc
    ((f : ℕ) : ℚ) * ((z : ℕ) : ℚ) =
        ((f : ℕ) : ℚ) * (((a : ℕ) : ℚ) + (q / ((f : ℕ) : ℚ)) * ((d : ℕ) : ℚ)) := by rw [heq]
    _ = ((f : ℕ) : ℚ) * ((a : ℕ) : ℚ) + q * ((d : ℕ) : ℚ) := by
        field_simp

/-- Additivity of `ratShiftPreimage` steps: if `a ∈ ratShiftPreimage q₁ d₁ B` and
`B ⊆ ratShiftPreimage q₂ d₂ C` with `q₁ * d₁ + q₂ * d₂ = q * d`, then `a ∈ ratShiftPreimage q d C`.
-/
theorem mem_ratShiftPreimage_trans {q₁ q₂ q : ℚ} {d₁ d₂ d a : ℕ+} {B C : Set ℕ+}
    (h₁ : a ∈ ratShiftPreimage q₁ d₁ B) (h₂ : B ⊆ ratShiftPreimage q₂ d₂ C)
    (heq : q₁ * ((d₁ : ℕ) : ℚ) + q₂ * ((d₂ : ℕ) : ℚ) = q * ((d : ℕ) : ℚ)) :
    a ∈ ratShiftPreimage q d C := by
  obtain ⟨b, hbB, hb⟩ := mem_ratShiftPreimage_iff.mp h₁
  obtain ⟨c, hcC, hc⟩ := mem_ratShiftPreimage_iff.mp (h₂ hbB)
  refine mem_ratShiftPreimage_iff.mpr ⟨c, hcC, ?_⟩
  rw [hc, hb, add_assoc, heq]

/-- Bounded `IP_n*` rational polynomial van der Waerden theorem on additively piecewise syndetic
subsets of `ℕ+`. -/
theorem exists_isIPrStar_ratPoly_vdw {A : Set ℕ+} (hA : A.IsAddPiecewiseSyndeticSet)
    {P : Finset (Polynomial ℚ)} (hP : IsZeroConstRatPoly P) :
    ∃ n : ℕ+,
      ({d : ℕ+ |
        (A ∩ ⋂ p ∈ P, Set.ratPolyShiftPreimage p d A).IsAddPiecewiseSyndeticSet}).IsIPrStar
        (n : ℕ) :=
  hA.exists_isIPrStar_ratPolyShiftPreimage hP

/-- Finite-subset-sum formulation of the `IP_n*` rational polynomial van der Waerden theorem on
additively piecewise syndetic subsets of `ℕ+`. -/
theorem exists_finset_sum_ratPoly_vdw {A : Set ℕ+} (hA : A.IsAddPiecewiseSyndeticSet)
    {P : Finset (Polynomial ℚ)} (hP : IsZeroConstRatPoly P) :
    ∃ n : ℕ+, ∀ S : Finset ℕ+, (n : ℕ) ≤ S.card →
      ∃ (F : Finset ℕ+) (hF : F.Nonempty), F ⊆ S ∧
        (A ∩ ⋂ p ∈ P,
          Set.ratPolyShiftPreimage p (PNat.finsetSum F hF) A).IsAddPiecewiseSyndeticSet := by
  obtain ⟨n, hn⟩ := hA.exists_finset_sum_ratPolyShiftPreimage hP
  refine ⟨n, fun S hS ↦ ?_⟩
  obtain ⟨F, hF, hFS, hd⟩ := hn S hS
  exact ⟨F, hF, hFS, hd⟩

/-- Bounded `IP_n*` rational linear van der Waerden theorem for finite sets `Q : Finset ℚ` on
additively piecewise syndetic subsets of `ℕ+`. -/
theorem exists_isIPrStar_ratShiftPreimage {A : Set ℕ+} (hA : A.IsAddPiecewiseSyndeticSet)
    (Q : Finset ℚ) :
    ∃ n : ℕ+,
      ({d : ℕ+ | (A ∩ ⋂ q ∈ Q, ratShiftPreimage q d A).IsAddPiecewiseSyndeticSet}).IsIPrStar
        (n : ℕ) := by
  classical
  let P : Finset (Polynomial ℚ) := Q.image fun q ↦ Polynomial.C q * Polynomial.X
  have hP : IsZeroConstRatPoly P := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨q, -, rfl⟩
    simp
  obtain ⟨n, hn⟩ := exists_isIPrStar_ratPoly_vdw hA hP
  refine ⟨n, hn.mono fun d hd ↦ ?_⟩
  have heq : (⋂ q ∈ Q, ratShiftPreimage q d A) = ⋂ p ∈ P, Set.ratPolyShiftPreimage p d A := by
    ext a
    simp [P, ratShiftPreimage_eq_ratPolyShiftPreimage]
  simp only [Set.mem_ofPred_eq] at hd ⊢
  rwa [heq]

/-- `IP*` rational linear van der Waerden theorem for finite sets `Q : Finset ℚ` on additively
piecewise syndetic subsets of `ℕ+`. -/
theorem isIPStar_ratShiftPreimage {A : Set ℕ+} (hA : A.IsAddPiecewiseSyndeticSet) (Q : Finset ℚ) :
    ({d : ℕ+ | (A ∩ ⋂ q ∈ Q, ratShiftPreimage q d A).IsAddPiecewiseSyndeticSet}).IsIPStar := by
  obtain ⟨n, hn⟩ := exists_isIPrStar_ratShiftPreimage hA Q
  exact hn.isIPStar

/-- Products-of-sums structure theorem for multiplicatively central subsets of `ℕ+`. -/
theorem central_products_of_sums {C : Set ℕ+} (hC : C.IsCentralSet) :
    ∃ S : ℕ+ → Finset ℕ+,
      Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
      (∀ i : ℕ+, (S i).card = (i : ℕ)) ∧
      ∀ F : Finset ℕ+, F.Nonempty → (F : Set ℕ+) ⊆ ⋃ i : ℕ+, (S i : Set ℕ+) →
        ∃ (I : Finset ℕ+) (hI : ∀ i : ℕ+, i ∈ I ↔ (S i ∩ F).Nonempty),
          I.Nonempty ∧
          (⟨∏ i ∈ I, ∑ f ∈ S i ∩ F, (f : ℕ),
            Finset.prod_pos fun i hi ↦
              Finset.sum_pos (fun f _ ↦ f.2) ((hI i).mp hi)⟩ : ℕ+) ∈ C :=
  hC.exists_finset_seq_prod_inter_sum_mem

/-! ### Arithmetic-Geometric Progression Helpers and Pattern Predicates on `ℕ+` -/

/-- Positive integer `x + i * y` in `ℕ+` for `x, y : ℕ+` and `i : ℕ` (allowing `i = 0`, where the
value is `x`). -/
def pnatAddNatMul (x y : ℕ+) (i : ℕ) : ℕ+ :=
  ⟨(x : ℕ) + i * (y : ℕ), Nat.add_pos_left x.pos _⟩

/-- Definitional equation for `pnatAddNatMul`. -/
theorem pnatAddNatMul_def (x y : ℕ+) (i : ℕ) :
    pnatAddNatMul x y i = ⟨(x : ℕ) + i * (y : ℕ), Nat.add_pos_left x.pos _⟩ :=
  id rfl

/-- Coercion of `pnatAddNatMul x y i` to `ℕ`. -/
@[simp, grind =]
theorem coe_pnatAddNatMul (x y : ℕ+) (i : ℕ) :
    ((pnatAddNatMul x y i : ℕ+) : ℕ) = (x : ℕ) + i * (y : ℕ) :=
  id rfl

/-- At `i = 0`, `pnatAddNatMul x y 0 = x`. -/
@[simp, grind =]
theorem pnatAddNatMul_zero (x y : ℕ+) : pnatAddNatMul x y 0 = x := by
  apply PNat.eq
  simp

/-- At `i = 1`, `pnatAddNatMul x y 1 = x + y`. -/
@[simp]
theorem pnatAddNatMul_one (x y : ℕ+) : pnatAddNatMul x y 1 = x + y := by
  apply PNat.eq
  simp [PNat.add_coe]

/-- Evaluating `pnatAddNatMul` at `(i : ℕ)` for `i : ℕ+` yields `x + i * y`. -/
@[simp, grind =]
theorem pnatAddNatMul_coe_pnat (x y i : ℕ+) :
    pnatAddNatMul x y (i : ℕ) = x + i * y :=
  PNat.eq rfl

/-- For `0 < i`, `pnatAddNatMul x y i` equals `x + ip * y` where `ip : ℕ+ := ⟨i, hi⟩`. -/
theorem pnatAddNatMul_pos (x y : ℕ+) {i : ℕ} (hi : 0 < i) :
    let ip : ℕ+ := ⟨i, hi⟩
    pnatAddNatMul x y i = x + ip * y :=
  PNat.eq rfl

/-- Left distributivity of multiplication in `ℕ+` over `pnatAddNatMul`. -/
@[simp]
theorem mul_pnatAddNatMul (m x y : ℕ+) (i : ℕ) :
    m * pnatAddNatMul x y i = pnatAddNatMul (m * x) (m * y) i := by
  apply PNat.eq
  simp only [PNat.mul_coe, coe_pnatAddNatMul]
  ring

/-- Right distributivity of multiplication in `ℕ+` over `pnatAddNatMul`. -/
@[simp]
theorem pnatAddNatMul_mul (x y m : ℕ+) (i : ℕ) :
    pnatAddNatMul x y i * m = pnatAddNatMul (x * m) (y * m) i := by
  apply PNat.eq
  simp only [PNat.mul_coe, coe_pnatAddNatMul]
  ring

/-- Exponential identity `2 ^ (x + i * y) = 2 ^ x * (2 ^ y) ^ i` in `ℕ+`. -/
theorem two_pow_pnatAddNatMul (x y : ℕ+) (i : ℕ) :
    (2 : ℕ+) ^ (pnatAddNatMul x y i : ℕ) =
      (2 : ℕ+) ^ (x : ℕ) * ((2 : ℕ+) ^ (y : ℕ)) ^ i := by
  rw [coe_pnatAddNatMul, mul_comm i (y : ℕ), pow_add, pow_mul]

/-- Exponential identity `(2 ^ x) ^ (2 ^ y) = 2 ^ (x * 2 ^ y)` in `ℕ+`. -/
theorem two_pow_pnat_pow (x y : ℕ+) :
    ((2 : ℕ+) ^ (x : ℕ)) ^ (((2 : ℕ+) ^ (y : ℕ) : ℕ+) : ℕ) =
      (2 : ℕ+) ^ ((x * (2 : ℕ+) ^ (y : ℕ) : ℕ+) : ℕ) := by
  have hcoe : (((2 : ℕ+) ^ (y : ℕ) : ℕ+) : ℕ) = 2 ^ (y : ℕ) := by
    change PNat.coeMonoidHom ((2 : ℕ+) ^ (y : ℕ)) = 2 ^ (y : ℕ)
    rw [map_pow]
    rfl
  rw [PNat.mul_coe, hcoe, pow_mul]

/-- Natural-number linear shift membership in `ratShiftPreimage`. -/
theorem mem_ratShiftPreimage_natCast_iff {i : ℕ} {d a : ℕ+} {A : Set ℕ+} :
    a ∈ ratShiftPreimage (i : ℚ) d A ↔ pnatAddNatMul a d i ∈ A := by
  rw [mem_ratShiftPreimage_iff]
  constructor
  · rintro ⟨b, hb, heq⟩
    have hnat : (b : ℕ) = (a : ℕ) + i * (d : ℕ) := by exact_mod_cast heq
    have hbeq : pnatAddNatMul a d i = b := PNat.eq hnat.symm
    exact hbeq ▸ hb
  · intro h
    refine ⟨pnatAddNatMul a d i, h, ?_⟩
    simp [coe_pnatAddNatMul]

/-- Natural-number linear polynomial shift membership in `Set.ratPolyShiftPreimage`. -/
theorem mem_ratPolyShiftPreimage_natCast_mul_X_iff {i : ℕ} {d a : ℕ+} {A : Set ℕ+} :
    a ∈ Set.ratPolyShiftPreimage (Polynomial.C (i : ℚ) * Polynomial.X) d A ↔
      pnatAddNatMul a d i ∈ A := by
  rw [← ratShiftPreimage_eq_ratPolyShiftPreimage, mem_ratShiftPreimage_natCast_iff]

/-- Natural-number linear polynomial shift membership in `intPolyShiftPreimage`. -/
theorem mem_intPolyShiftPreimage_natCast_mul_X_iff {i : ℕ} {d a : ℕ+} {A : Set ℕ+} :
    a ∈ intPolyShiftPreimage (Polynomial.C (i : ℤ) * Polynomial.X) d A ↔
      pnatAddNatMul a d i ∈ A := by
  rw [← ratPolyShiftPreimage_map_intCast]
  have hmap : (Polynomial.C (i : ℤ) * Polynomial.X).map (Int.castRingHom ℚ) =
      Polynomial.C (i : ℚ) * Polynomial.X := by simp
  rw [hmap, mem_ratPolyShiftPreimage_natCast_mul_X_iff]

/-- Step-free rational polynomial configuration `{x, x * y, x + p(y) : p ∈ P} ⊆ S` on `ℕ+`. -/
def ContainsRatPolyStepPattern (P : Finset (Polynomial ℚ)) (S : Set ℕ+) (x y : ℕ+) : Prop :=
  x ∈ S ∧ x * y ∈ S ∧ ∀ p ∈ P, x ∈ Set.ratPolyShiftPreimage p y S

/-- Definitional equation for `ContainsRatPolyStepPattern`. -/
theorem containsRatPolyStepPattern_def (P : Finset (Polynomial ℚ)) (S : Set ℕ+) (x y : ℕ+) :
    ContainsRatPolyStepPattern P S x y =
      (x ∈ S ∧ x * y ∈ S ∧ ∀ p ∈ P, x ∈ Set.ratPolyShiftPreimage p y S) :=
  id rfl

/-- Unfolding equivalence for `ContainsRatPolyStepPattern`. -/
@[simp, grind =]
theorem containsRatPolyStepPattern_iff {P : Finset (Polynomial ℚ)} {S : Set ℕ+} {x y : ℕ+} :
    ContainsRatPolyStepPattern P S x y ↔
      x ∈ S ∧ x * y ∈ S ∧ ∀ p ∈ P, x ∈ Set.ratPolyShiftPreimage p y S := Iff.rfl

/-- Full rational polynomial configuration `{x, y, x * y, x + p(y) : p ∈ P} ⊆ S` on `ℕ+`. -/
def ContainsFullRatPolyPattern (P : Finset (Polynomial ℚ)) (S : Set ℕ+) (x y : ℕ+) : Prop :=
  x ∈ S ∧ y ∈ S ∧ x * y ∈ S ∧ ∀ p ∈ P, x ∈ Set.ratPolyShiftPreimage p y S

/-- Definitional equation for `ContainsFullRatPolyPattern`. -/
theorem containsFullRatPolyPattern_def (P : Finset (Polynomial ℚ)) (S : Set ℕ+) (x y : ℕ+) :
    ContainsFullRatPolyPattern P S x y =
      (x ∈ S ∧ y ∈ S ∧ x * y ∈ S ∧ ∀ p ∈ P, x ∈ Set.ratPolyShiftPreimage p y S) :=
  id rfl

/-- Unfolding equivalence for `ContainsFullRatPolyPattern`. -/
@[simp, grind =]
theorem containsFullRatPolyPattern_iff {P : Finset (Polynomial ℚ)} {S : Set ℕ+} {x y : ℕ+} :
    ContainsFullRatPolyPattern P S x y ↔
      x ∈ S ∧ y ∈ S ∧ x * y ∈ S ∧ ∀ p ∈ P, x ∈ Set.ratPolyShiftPreimage p y S := Iff.rfl

/-- Step-free integral polynomial configuration `{x, x * y, x + p(y) : p ∈ P} ⊆ S` on `ℕ+`. -/
def ContainsIntPolyStepPattern (P : Finset (Polynomial ℤ)) (S : Set ℕ+) (x y : ℕ+) : Prop :=
  x ∈ S ∧ x * y ∈ S ∧ ∀ p ∈ P, x ∈ intPolyShiftPreimage p y S

/-- Definitional equation for `ContainsIntPolyStepPattern`. -/
theorem containsIntPolyStepPattern_def (P : Finset (Polynomial ℤ)) (S : Set ℕ+) (x y : ℕ+) :
    ContainsIntPolyStepPattern P S x y =
      (x ∈ S ∧ x * y ∈ S ∧ ∀ p ∈ P, x ∈ intPolyShiftPreimage p y S) :=
  id rfl

/-- Unfolding equivalence for `ContainsIntPolyStepPattern`. -/
@[simp, grind =]
theorem containsIntPolyStepPattern_iff {P : Finset (Polynomial ℤ)} {S : Set ℕ+} {x y : ℕ+} :
    ContainsIntPolyStepPattern P S x y ↔
      x ∈ S ∧ x * y ∈ S ∧ ∀ p ∈ P, x ∈ intPolyShiftPreimage p y S := Iff.rfl

/-- Full integral polynomial configuration `{x, y, x * y, x + p(y) : p ∈ P} ⊆ S` on `ℕ+`. -/
def ContainsFullIntPolyPattern (P : Finset (Polynomial ℤ)) (S : Set ℕ+) (x y : ℕ+) : Prop :=
  x ∈ S ∧ y ∈ S ∧ x * y ∈ S ∧ ∀ p ∈ P, x ∈ intPolyShiftPreimage p y S

/-- Definitional equation for `ContainsFullIntPolyPattern`. -/
theorem containsFullIntPolyPattern_def (P : Finset (Polynomial ℤ)) (S : Set ℕ+) (x y : ℕ+) :
    ContainsFullIntPolyPattern P S x y =
      (x ∈ S ∧ y ∈ S ∧ x * y ∈ S ∧ ∀ p ∈ P, x ∈ intPolyShiftPreimage p y S) :=
  id rfl

/-- Unfolding equivalence for `ContainsFullIntPolyPattern`. -/
@[simp, grind =]
theorem containsFullIntPolyPattern_iff {P : Finset (Polynomial ℤ)} {S : Set ℕ+} {x y : ℕ+} :
    ContainsFullIntPolyPattern P S x y ↔
      x ∈ S ∧ y ∈ S ∧ x * y ∈ S ∧ ∀ p ∈ P, x ∈ intPolyShiftPreimage p y S := Iff.rfl

/-- Compatibility of `ContainsRatPolyStepPattern` with `intToRatPolyEmbedding`. -/
theorem containsRatPolyStepPattern_map_intToRat_iff {P : Finset (Polynomial ℤ)} {S : Set ℕ+}
    {x y : ℕ+} :
    ContainsRatPolyStepPattern (P.map intToRatPolyEmbedding) S x y ↔
      ContainsIntPolyStepPattern P S x y := by
  simp only [containsRatPolyStepPattern_iff, containsIntPolyStepPattern_iff,
    Finset.forall_mem_map, intToRatPolyEmbedding_apply, ratPolyShiftPreimage_map_intCast]

/-- Compatibility of `ContainsFullRatPolyPattern` with `intToRatPolyEmbedding`. -/
theorem containsFullRatPolyPattern_map_intToRat_iff {P : Finset (Polynomial ℤ)} {S : Set ℕ+}
    {x y : ℕ+} :
    ContainsFullRatPolyPattern (P.map intToRatPolyEmbedding) S x y ↔
      ContainsFullIntPolyPattern P S x y := by
  simp only [containsFullRatPolyPattern_iff, containsFullIntPolyPattern_iff,
    Finset.forall_mem_map, intToRatPolyEmbedding_apply, ratPolyShiftPreimage_map_intCast]

/-- Step-free power-of-two rational shift configuration `{x, x * 2^y, x + q * y : q ∈ Q} ⊆ S`
on `ℕ+`. -/
def ContainsRatExpStepPattern (Q : Finset ℚ) (S : Set ℕ+) (x y : ℕ+) : Prop :=
  x ∈ S ∧ x * (2 : ℕ+) ^ (y : ℕ) ∈ S ∧ ∀ q ∈ Q, x ∈ ratShiftPreimage q y S

/-- Definitional equation for `ContainsRatExpStepPattern`. -/
theorem containsRatExpStepPattern_def (Q : Finset ℚ) (S : Set ℕ+) (x y : ℕ+) :
    ContainsRatExpStepPattern Q S x y =
      (x ∈ S ∧ x * (2 : ℕ+) ^ (y : ℕ) ∈ S ∧ ∀ q ∈ Q, x ∈ ratShiftPreimage q y S) :=
  id rfl

/-- Unfolding equivalence for `ContainsRatExpStepPattern`. -/
@[simp, grind =]
theorem containsRatExpStepPattern_iff {Q : Finset ℚ} {S : Set ℕ+} {x y : ℕ+} :
    ContainsRatExpStepPattern Q S x y ↔
      x ∈ S ∧ x * (2 : ℕ+) ^ (y : ℕ) ∈ S ∧ ∀ q ∈ Q, x ∈ ratShiftPreimage q y S := Iff.rfl

/-- Full power-of-two rational shift configuration `{x, y, x * 2^y, x + q * y : q ∈ Q} ⊆ S`
on `ℕ+`. -/
def ContainsFullRatExpPattern (Q : Finset ℚ) (S : Set ℕ+) (x y : ℕ+) : Prop :=
  x ∈ S ∧ y ∈ S ∧ x * (2 : ℕ+) ^ (y : ℕ) ∈ S ∧ ∀ q ∈ Q, x ∈ ratShiftPreimage q y S

/-- Definitional equation for `ContainsFullRatExpPattern`. -/
theorem containsFullRatExpPattern_def (Q : Finset ℚ) (S : Set ℕ+) (x y : ℕ+) :
    ContainsFullRatExpPattern Q S x y =
      (x ∈ S ∧ y ∈ S ∧ x * (2 : ℕ+) ^ (y : ℕ) ∈ S ∧ ∀ q ∈ Q, x ∈ ratShiftPreimage q y S) :=
  id rfl

/-- Unfolding equivalence for `ContainsFullRatExpPattern`. -/
@[simp, grind =]
theorem containsFullRatExpPattern_iff {Q : Finset ℚ} {S : Set ℕ+} {x y : ℕ+} :
    ContainsFullRatExpPattern Q S x y ↔
      x ∈ S ∧ y ∈ S ∧ x * (2 : ℕ+) ^ (y : ℕ) ∈ S ∧ ∀ q ∈ Q, x ∈ ratShiftPreimage q y S := Iff.rfl

/-- Existence of a configuration `{x, y, x * y, x + i * y : i ≤ k} ⊆ S` in `S ⊆ ℕ+`. -/
def HasMonoSumProdProg (k : ℕ) (S : Set ℕ+) : Prop :=
  ∃ x y : ℕ+, x ∈ S ∧ y ∈ S ∧ x * y ∈ S ∧ ∀ i ≤ k, pnatAddNatMul x y i ∈ S

/-- Definitional equation for `HasMonoSumProdProg`. -/
theorem hasMonoSumProdProg_def (k : ℕ) (S : Set ℕ+) :
    HasMonoSumProdProg k S =
      (∃ x y : ℕ+, x ∈ S ∧ y ∈ S ∧ x * y ∈ S ∧ ∀ i ≤ k, pnatAddNatMul x y i ∈ S) :=
  id rfl

/-- Unfolding equivalence for `HasMonoSumProdProg`. -/
@[simp, grind =]
theorem hasMonoSumProdProg_iff {k : ℕ} {S : Set ℕ+} :
    HasMonoSumProdProg k S ↔
      ∃ x y : ℕ+, x ∈ S ∧ y ∈ S ∧ x * y ∈ S ∧ ∀ i ≤ k, pnatAddNatMul x y i ∈ S := Iff.rfl

/-- Positive-index characterization of `HasMonoSumProdProg`: quantifying over `0 ≤ i ≤ k` is
equivalent to quantifying over `i : ℕ+` with `(i : ℕ) ≤ k` since `x ∈ S` already covers `i = 0`. -/
theorem hasMonoSumProdProg_iff_pnat (k : ℕ) (S : Set ℕ+) :
    HasMonoSumProdProg k S ↔
      ∃ x y : ℕ+, x ∈ S ∧ y ∈ S ∧ x * y ∈ S ∧ ∀ i : ℕ+, (i : ℕ) ≤ k → x + i * y ∈ S := by
  rw [hasMonoSumProdProg_iff]
  refine exists_congr fun x ↦ exists_congr fun y ↦
    and_congr_right fun hx ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h i hi
    simpa using h (i : ℕ) hi
  · intro h i hi
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · simpa using hx
    · let ip : ℕ+ := ⟨i, hpos⟩
      have hip := h ip hi
      rwa [← pnatAddNatMul_coe_pnat x y ip] at hip

/-- Monotonicity of `HasMonoSumProdProg` in the set `S` and anti-monotonicity in `k`. -/
theorem HasMonoSumProdProg.mono {k₁ k₂ : ℕ} {S T : Set ℕ+} (hk : k₁ ≤ k₂) (hST : S ⊆ T)
    (h : HasMonoSumProdProg k₂ S) : HasMonoSumProdProg k₁ T := by
  obtain ⟨x, y, hx, hy, hxy, hprog⟩ := h
  exact ⟨x, y, hST hx, hST hy, hST hxy, fun i hi ↦ hST (hprog i (hi.trans hk))⟩

/-- Finite linear integer polynomial family `{i * X | i ≤ k}` for `HasMonoSumProdProg`. -/
noncomputable def linearIntPolyFinset (k : ℕ) : Finset (Polynomial ℤ) :=
  (Finset.range (k + 1)).map
    ⟨fun i : ℕ ↦ Polynomial.C (i : ℤ) * Polynomial.X, fun i j hij ↦ by
      have h1 := congrArg (fun p : Polynomial ℤ ↦ p.eval 1) hij
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_one,
        Int.natCast_inj] at h1
      exact h1⟩

/-- Definitional equation for `linearIntPolyFinset`. -/
theorem linearIntPolyFinset_def (k : ℕ) :
    linearIntPolyFinset k =
      (Finset.range (k + 1)).map
        ⟨fun i : ℕ ↦ Polynomial.C (i : ℤ) * Polynomial.X, fun i j hij ↦ by
          have h1 := congrArg (fun p : Polynomial ℤ ↦ p.eval 1) hij
          simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_one,
            Int.natCast_inj] at h1
          exact h1⟩ :=
  id rfl

/-- Membership in `linearIntPolyFinset k`. -/
@[simp, grind =]
theorem mem_linearIntPolyFinset_iff {k : ℕ} {p : Polynomial ℤ} :
    p ∈ linearIntPolyFinset k ↔ ∃ i ≤ k, Polynomial.C (i : ℤ) * Polynomial.X = p := by
  simp [linearIntPolyFinset_def]

/-- Every polynomial in `linearIntPolyFinset k` has zero constant term. -/
theorem isZeroConstIntPoly_linearIntPolyFinset (k : ℕ) :
    IsZeroConstIntPoly (linearIntPolyFinset k) := by
  intro p hp
  obtain ⟨i, -, rfl⟩ := mem_linearIntPolyFinset_iff.mp hp
  simp

/-- Equivalence between `ContainsFullIntPolyPattern (linearIntPolyFinset k)` and
`HasMonoSumProdProg k`. -/
theorem exists_containsFullIntPolyPattern_linear_iff (k : ℕ) (S : Set ℕ+) :
    (∃ x y : ℕ+, ContainsFullIntPolyPattern (linearIntPolyFinset k) S x y) ↔
      HasMonoSumProdProg k S := by
  simp only [containsFullIntPolyPattern_iff, mem_linearIntPolyFinset_iff, forall_exists_index,
    and_imp, hasMonoSumProdProg_iff]
  refine exists_congr fun x ↦ exists_congr fun y ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h i hi
    exact mem_intPolyShiftPreimage_natCast_mul_X_iff.mp (h _ i hi rfl)
  · rintro h _ i hi rfl
    exact mem_intPolyShiftPreimage_natCast_mul_X_iff.mpr (h i hi)

/-- Existence of a configuration `{x, y, x * 2^y, x + i * y : i ≤ k} ⊆ S` in `S ⊆ ℕ+`. -/
def HasMonoTwoPowProg (k : ℕ) (S : Set ℕ+) : Prop :=
  ∃ x y : ℕ+, x ∈ S ∧ y ∈ S ∧ x * (2 : ℕ+) ^ (y : ℕ) ∈ S ∧ ∀ i ≤ k, pnatAddNatMul x y i ∈ S

/-- Definitional equation for `HasMonoTwoPowProg`. -/
theorem hasMonoTwoPowProg_def (k : ℕ) (S : Set ℕ+) :
    HasMonoTwoPowProg k S =
      (∃ x y : ℕ+,
        x ∈ S ∧ y ∈ S ∧ x * (2 : ℕ+) ^ (y : ℕ) ∈ S ∧ ∀ i ≤ k, pnatAddNatMul x y i ∈ S) :=
  id rfl

/-- Unfolding equivalence for `HasMonoTwoPowProg`. -/
@[simp, grind =]
theorem hasMonoTwoPowProg_iff {k : ℕ} {S : Set ℕ+} :
    HasMonoTwoPowProg k S ↔
      ∃ x y : ℕ+,
        x ∈ S ∧ y ∈ S ∧ x * (2 : ℕ+) ^ (y : ℕ) ∈ S ∧ ∀ i ≤ k, pnatAddNatMul x y i ∈ S := Iff.rfl

/-- Positive-index characterization of `HasMonoTwoPowProg`. -/
theorem hasMonoTwoPowProg_iff_pnat (k : ℕ) (S : Set ℕ+) :
    HasMonoTwoPowProg k S ↔
      ∃ x y : ℕ+, x ∈ S ∧ y ∈ S ∧ x * (2 : ℕ+) ^ (y : ℕ) ∈ S ∧
        ∀ i : ℕ+, (i : ℕ) ≤ k → x + i * y ∈ S := by
  rw [hasMonoTwoPowProg_iff]
  refine exists_congr fun x ↦ exists_congr fun y ↦
    and_congr_right fun hx ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h i hi
    simpa using h (i : ℕ) hi
  · intro h i hi
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · simpa using hx
    · let ip : ℕ+ := ⟨i, hpos⟩
      have hip := h ip hi
      rwa [← pnatAddNatMul_coe_pnat x y ip] at hip

/-- Finite rational set `{0, 1, ..., k}` for `HasMonoTwoPowProg`. -/
def natRangeRatFinset (k : ℕ) : Finset ℚ :=
  (Finset.range (k + 1)).map ⟨Nat.cast, Nat.cast_injective⟩

/-- Definitional equation for `natRangeRatFinset`. -/
theorem natRangeRatFinset_def (k : ℕ) :
    natRangeRatFinset k = (Finset.range (k + 1)).map ⟨Nat.cast, Nat.cast_injective⟩ :=
  id rfl

/-- Membership in `natRangeRatFinset k`. -/
@[simp, grind =]
theorem mem_natRangeRatFinset_iff {k : ℕ} {q : ℚ} :
    q ∈ natRangeRatFinset k ↔ ∃ i ≤ k, (i : ℚ) = q := by
  simp [natRangeRatFinset_def]

/-- Equivalence between `ContainsFullRatExpPattern (natRangeRatFinset k)` and
`HasMonoTwoPowProg k`. -/
theorem exists_containsFullRatExpPattern_natRange_iff (k : ℕ) (S : Set ℕ+) :
    (∃ x y : ℕ+, ContainsFullRatExpPattern (natRangeRatFinset k) S x y) ↔
      HasMonoTwoPowProg k S := by
  simp only [containsFullRatExpPattern_iff, mem_natRangeRatFinset_iff, forall_exists_index,
    and_imp, hasMonoTwoPowProg_iff]
  refine exists_congr fun x ↦ exists_congr fun y ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h i hi
    exact mem_ratShiftPreimage_natCast_iff.mp (h _ i hi rfl)
  · rintro h _ i hi rfl
    exact mem_ratShiftPreimage_natCast_iff.mpr (h i hi)

/-- Existence of an exponential-multiplicative configuration `{x, y, x^y, x * y^i : i ≤ k} ⊆ S`
in `S ⊆ ℕ+`. -/
def HasMonoExpProdProg (k : ℕ) (S : Set ℕ+) : Prop :=
  ∃ x y : ℕ+, x ∈ S ∧ y ∈ S ∧ x ^ (y : ℕ) ∈ S ∧ ∀ i ≤ k, x * y ^ i ∈ S

/-- Definitional equation for `HasMonoExpProdProg`. -/
theorem hasMonoExpProdProg_def (k : ℕ) (S : Set ℕ+) :
    HasMonoExpProdProg k S =
      (∃ x y : ℕ+, x ∈ S ∧ y ∈ S ∧ x ^ (y : ℕ) ∈ S ∧ ∀ i ≤ k, x * y ^ i ∈ S) :=
  id rfl

/-- Unfolding equivalence for `HasMonoExpProdProg`. -/
@[simp, grind =]
theorem hasMonoExpProdProg_iff {k : ℕ} {S : Set ℕ+} :
    HasMonoExpProdProg k S ↔
      ∃ x y : ℕ+, x ∈ S ∧ y ∈ S ∧ x ^ (y : ℕ) ∈ S ∧ ∀ i ≤ k, x * y ^ i ∈ S := Iff.rfl

/-- Positive-index characterization of `HasMonoExpProdProg`: quantifying over `0 ≤ i ≤ k` is
equivalent to quantifying over `i : ℕ+` with `(i : ℕ) ≤ k` since `x * y ^ 0 = x`. -/
theorem hasMonoExpProdProg_iff_pnat (k : ℕ) (S : Set ℕ+) :
    HasMonoExpProdProg k S ↔
      ∃ x y : ℕ+, x ∈ S ∧ y ∈ S ∧ x ^ (y : ℕ) ∈ S ∧
        ∀ i : ℕ+, (i : ℕ) ≤ k → x * y ^ (i : ℕ) ∈ S := by
  rw [hasMonoExpProdProg_iff]
  refine exists_congr fun x ↦ exists_congr fun y ↦
    and_congr_right fun hx ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h i hi
    exact h (i : ℕ) hi
  · intro h i hi
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · simpa using hx
    · exact h ⟨i, hpos⟩ hi

end Papers.arxiv_2512_09598
