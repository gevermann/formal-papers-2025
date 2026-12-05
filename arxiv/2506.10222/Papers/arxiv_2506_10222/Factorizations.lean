module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sogol Cyrusian, Nathan Kaplan,
   "Ordinarization numbers of numerical semigroups", arXiv:2506.10222 (v2),
   https://arxiv.org/abs/2506.10222, DOI: https://doi.org/10.1080/00927872.2026.2615092.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.NumericalSemigroup.Ordinarization
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finsupp.Defs

import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Int.Interval

/-!
# Embedding Dimension, Frobenius Bound, Factorizations, Betti Elements, and Right-Angled Simplices

This module formalizes shared definitions and foundational lemmas from Sections 3 and 4 of Sogol
Cyrusian and Nathan Kaplan, *Ordinarization numbers of numerical semigroups* (`arXiv:2506.10222v2`):

- Embedding dimension `e(S) = |𝒢(S)|` (`embeddingDimension`),
- Proposition 3.8 (`\label{prop:Fbound}`): `F(S) ≤ 2 g(S) - 1`,
- Definition 4.2 (lines 571–577): the factorization homomorphism `φ : ℕ^e →+ ℕ`, tuple and
  intrinsic factorization sets `tupleFactorizations` and `factorizations`, multi-factorization
  elements `multiFactorizationElements`, and the smallest Betti element `smallestBettiElement`,
- Lemma 4.3 (`\label{lem_large_Betti}`, lines 580–585): when `g(S)` is strictly smaller than the
  smallest Betti element of `S`, `r(S)` equals the total number of factorizations of positive
  elements `n ∈ S` with `n ≤ g(S)`,
- Lemma 4.4 (`\label{lem_int_points}`, lines 588–596): the total number of factorizations of
  elements `n ∈ S` with `n ≤ N` equals the number of integer lattice points in the right-angled
  simplex `convexHull ℝ ({0} ∪ {(N / n_i) e_i})`.

## Main declarations

- `Papers.«arxiv-2506.10222».embeddingDimension`,
  `Papers.«arxiv-2506.10222».numericalFrobenius_le_two_mul_genus_sub_one`.
- `Papers.«arxiv-2506.10222».tupleFactorizationHom`,
  `Papers.«arxiv-2506.10222».tupleFactorizations`, `Papers.«arxiv-2506.10222».factorizationWeight`,
  `Papers.«arxiv-2506.10222».factorizations`, `Papers.«arxiv-2506.10222».tupleFactorizationsEquiv`,
  `Papers.«arxiv-2506.10222».ncard_factorizations_eq_tupleFactorizations`.
- `Papers.«arxiv-2506.10222».multiFactorizationElements`,
  `Papers.«arxiv-2506.10222».smallestBettiElement`,
  `Papers.«arxiv-2506.10222».ordinarizationNumber_eq_sum_ncard_factorizations_of_lt_smallestBetti`,
  `Papers.«arxiv-2506.10222».ordinarizationNumber_eq_ncard_biUnion_of_lt_smallestBetti`.
- `Papers.«arxiv-2506.10222».rightAngledSimplex`,
  `Papers.«arxiv-2506.10222».mem_rightAngledSimplex_iff`,
  `Papers.«arxiv-2506.10222».sum_ncard_factorizations_le_eq_ncard_rightAngledSimplex`,
  `Papers.«arxiv-2506.10222».ncard_biUnion_factorizations_le_eq_ncard_rightAngledSimplex`.

## Source correspondence

Specification file: `arXiv:2506.10222`
`Cyrusian_Kaplan_Ordinarization_Numbers_of_Numerical_Semigroups_arXiv_v2.tex`.

- `\label{prop:Fbound}` (lines 361–363): `numericalFrobenius_le_two_mul_genus_sub_one`.
- Definition 4.2 (lines 571–577): `embeddingDimension`, `tupleFactorizationHom`,
  `tupleFactorizations`, `factorizationWeight`, `factorizations`, `tupleFactorizationsEquiv`,
  `multiFactorizationElements`, `smallestBettiElement`.
- `\label{lem_large_Betti}` (lines 580–585):
  `ordinarizationNumber_eq_sum_ncard_factorizations_of_lt_smallestBetti`,
  `ordinarizationNumber_eq_ncard_biUnion_of_lt_smallestBetti`.
- `\label{lem_int_points}` (lines 588–596): `rightAngledSimplex`, `mem_rightAngledSimplex_iff`,
  `sum_ncard_factorizations_le_eq_ncard_rightAngledSimplex`,
  `ncard_biUnion_factorizations_le_eq_ncard_rightAngledSimplex`.
-/

public section

namespace Papers.arxiv_2506_10222

open AddSubmonoid Finset

/-! ### Embedding dimension and Frobenius bound -/

/-- The embedding dimension `e(S) = |𝒢(S)|` of an additive submonoid `S ≤ ℕ`. -/
noncomputable def embeddingDimension (S : AddSubmonoid ℕ) : ℕ :=
  S.minimalGenerators.ncard

/-- Definitional unfolding of `embeddingDimension`. -/
theorem embeddingDimension_def (S : AddSubmonoid ℕ) :
    embeddingDimension S = S.minimalGenerators.ncard := by rw [embeddingDimension]

@[simp]
theorem embeddingDimension_top : embeddingDimension (⊤ : AddSubmonoid ℕ) = 1 := by
  rw [embeddingDimension_def, minimalGenerators_top, Set.ncard_singleton]

/-- For every numerical semigroup `S`, `e(S) ≤ m(S)`. -/
theorem embeddingDimension_le_numericalMultiplicity {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) : embeddingDimension S ≤ S.numericalMultiplicity :=
  ncard_minimalGenerators_le_numericalMultiplicity hS

/-- Every numerical semigroup `S` of genus `g` satisfies `e(S) ≤ g + 1`. -/
theorem embeddingDimension_le_of_mem_numericalSemigroupsOfGenus {g : ℕ} {S : AddSubmonoid ℕ}
    (hS : S ∈ numericalSemigroupsOfGenus g) : embeddingDimension S ≤ g + 1 :=
  ncard_minimalGenerators_le_of_mem_numericalSemigroupsOfGenus hS

/-- Every numerical semigroup `S` satisfies `F(S) ≤ 2 g(S) - 1`. -/
theorem numericalFrobenius_le_two_mul_genus_sub_one {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) :
    S.numericalFrobenius ≤ 2 * (S.numericalGenus : ℤ) - 1 := by
  have hc : (S.numericalConductor : ℤ) ≤ 2 * (S.numericalGenus : ℤ) := by
    exact_mod_cast numericalConductor_le_two_mul_numericalGenus hS
  have hF := numericalFrobenius_add_one S
  omega

/-! ### Factorizations and Betti elements (Definition 4.2) -/

/-- The factorization homomorphism `φ : (Fin e → ℕ) →+ ℕ` sending `(a_1, …, a_e)` to
`∑ i, a_i * g_i`. -/
def tupleFactorizationHom {e : ℕ} (g : Fin e → ℕ) : (Fin e → ℕ) →+ ℕ where
  toFun a := ∑ i : Fin e, a i * g i
  map_zero' := by simp
  map_add' _ _ := by simp [add_mul, Finset.sum_add_distrib]

@[simp, grind =]
theorem tupleFactorizationHom_apply {e : ℕ} (g : Fin e → ℕ) (a : Fin e → ℕ) :
    tupleFactorizationHom g a = ∑ i : Fin e, a i * g i := by rw [tupleFactorizationHom]; rfl

/-- The set of factorizations `(a_1, …, a_e) ∈ ℕ^e` of `n` with respect to an indexed generating
tuple `g : Fin e → ℕ`. -/
def tupleFactorizations {e : ℕ} (g : Fin e → ℕ) (n : ℕ) : Set (Fin e → ℕ) :=
  {a : Fin e → ℕ | tupleFactorizationHom g a = n}

/-- Definitional unfolding of `tupleFactorizations`. -/
theorem tupleFactorizations_def {e : ℕ} (g : Fin e → ℕ) (n : ℕ) :
    tupleFactorizations g n = {a : Fin e → ℕ | ∑ i : Fin e, a i * g i = n} := by
  ext a; simp [tupleFactorizations]

@[simp, grind =]
theorem mem_tupleFactorizations_iff {e : ℕ} {g : Fin e → ℕ} {n : ℕ} {a : Fin e → ℕ} :
    a ∈ tupleFactorizations g n ↔ ∑ i : Fin e, a i * g i = n := by
  simp [tupleFactorizations]

/-- Weight homomorphism `(ℕ →₀ ℕ) →+ ℕ` sending a formal `ℕ`-combination `z` to
`∑ k ∈ z.support, z k * k`. -/
def factorizationWeight : (ℕ →₀ ℕ) →+ ℕ where
  toFun z := z.sum (fun k c ↦ c * k)
  map_zero' := Finsupp.sum_zero_index
  map_add' _ _ := Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

/-- Definitional unfolding of `factorizationWeight`. -/
theorem factorizationWeight_def (z : ℕ →₀ ℕ) :
    factorizationWeight z = z.sum (fun k c ↦ c * k) := by rw [factorizationWeight]; rfl

@[simp]
theorem factorizationWeight_zero : factorizationWeight 0 = 0 := map_zero factorizationWeight

@[simp]
theorem factorizationWeight_single (k c : ℕ) :
    factorizationWeight (Finsupp.single k c) = c * k := by
  rw [factorizationWeight_def]
  exact Finsupp.sum_single_index (zero_mul k)

theorem factorizationWeight_add (z₁ z₂ : ℕ →₀ ℕ) :
    factorizationWeight (z₁ + z₂) = factorizationWeight z₁ + factorizationWeight z₂ :=
  map_add factorizationWeight z₁ z₂

/-- The intrinsic set `𝒵(S, n)` of factorizations of `n` in `S`, represented as finitely supported
exponent vectors `z : ℕ →₀ ℕ` supported on `S.minimalGenerators` with weighted sum `n`. -/
def factorizations (S : AddSubmonoid ℕ) (n : ℕ) : Set (ℕ →₀ ℕ) :=
  {z : ℕ →₀ ℕ | (z.support : Set ℕ) ⊆ S.minimalGenerators ∧ factorizationWeight z = n}

/-- Definitional unfolding of `factorizations`. -/
theorem factorizations_def (S : AddSubmonoid ℕ) (n : ℕ) :
    factorizations S n =
      {z : ℕ →₀ ℕ | (z.support : Set ℕ) ⊆ S.minimalGenerators ∧ factorizationWeight z = n} := by
  rw [factorizations]

@[simp, grind =]
theorem mem_factorizations_iff {S : AddSubmonoid ℕ} {n : ℕ} {z : ℕ →₀ ℕ} :
    z ∈ factorizations S n ↔
      (z.support : Set ℕ) ⊆ S.minimalGenerators ∧ factorizationWeight z = n := by
  rw [factorizations]; rfl

private lemma pos_of_mem_minimalGenerators {S : AddSubmonoid ℕ} {k : ℕ}
    (hk : k ∈ S.minimalGenerators) : 0 < k :=
  ((isMinimalGenerator_iff S k).mp ((mem_minimalGenerators_iff S).mp hk)).2.1

private lemma le_weight_of_mem_support {S : AddSubmonoid ℕ} {z : ℕ →₀ ℕ}
    (hsupp : (z.support : Set ℕ) ⊆ S.minimalGenerators) (k : ℕ) :
    z k ≤ factorizationWeight z := by
  by_cases hk : k ∈ z.support
  · have hk_pos : 1 ≤ k := pos_of_mem_minimalGenerators (hsupp hk)
    have hle_sum : z k * k ≤ z.sum (fun m c ↦ c * m) :=
      Finset.single_le_sum (f := fun m ↦ z m * m) (fun _ _ ↦ Nat.zero_le _) hk
    exact (Nat.le_mul_of_pos_right (z k) hk_pos).trans hle_sum
  · rw [Finsupp.notMem_support_iff.mp hk]; exact Nat.zero_le _

/-- For every `S : AddSubmonoid ℕ` and `n : ℕ`, `factorizations S n` is finite. -/
theorem finite_factorizations (S : AddSubmonoid ℕ) (n : ℕ) : (factorizations S n).Finite := by
  classical
  let G : Finset ℕ := S.finite_minimalGenerators.toFinset
  let box : Finset (G → ℕ) := Fintype.piFinset (fun _ : G ↦ Finset.Iic n)
  let toBox : (ℕ →₀ ℕ) → (G → ℕ) := fun z x ↦ z x.1
  refine Set.Finite.of_finite_image (f := toBox) ((box : Set (G → ℕ)).toFinite.subset ?_) ?_
  · rintro _ ⟨z, ⟨hsupp, hw⟩, rfl⟩
    simp only [Finset.mem_coe, box, Fintype.mem_piFinset, Finset.mem_Iic, toBox]
    intro x; exact hw ▸ le_weight_of_mem_support hsupp x.1
  · intro z₁ ⟨hs₁, _⟩ z₂ ⟨hs₂, _⟩ hEq
    ext k
    by_cases hk : k ∈ G
    · exact congr_fun hEq ⟨k, hk⟩
    · have hk_not : k ∉ S.minimalGenerators :=
        fun hm ↦ hk (S.finite_minimalGenerators.mem_toFinset.mpr hm)
      have h1 : z₁ k = 0 := Finsupp.notMem_support_iff.mp fun h ↦ hk_not (hs₁ h)
      have h2 : z₂ k = 0 := Finsupp.notMem_support_iff.mp fun h ↦ hk_not (hs₂ h)
      rw [h1, h2]

@[simp]
theorem factorizations_zero (S : AddSubmonoid ℕ) : factorizations S 0 = {0} := by
  ext z; simp only [mem_factorizations_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hsupp, hw⟩ ↦ ?_, fun h ↦ by subst h; simp⟩
  ext k; exact Nat.eq_zero_of_le_zero (hw ▸ le_weight_of_mem_support hsupp k)

/-- If `z ∈ factorizations S n`, then `n ∈ S`. -/
theorem mem_of_mem_factorizations {S : AddSubmonoid ℕ} {n : ℕ} {z : ℕ →₀ ℕ}
    (hz : z ∈ factorizations S n) : n ∈ S := by
  obtain ⟨hsupp, rfl⟩ := hz
  rw [factorizationWeight_def, Finsupp.sum]
  refine S.sum_mem fun k hk ↦ ?_
  have hkS : k ∈ S := S.minimalGenerators_subset (hsupp hk)
  simpa only [smul_eq_mul] using S.nsmul_mem hkS (z k)

/-- If `n ∉ S`, then `factorizations S n = ∅`. -/
theorem factorizations_eq_empty_of_notMem {S : AddSubmonoid ℕ} {n : ℕ} (hn : n ∉ S) :
    factorizations S n = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ hz ↦ hn (mem_of_mem_factorizations hz)

/-- For an additive submonoid `S ≤ ℕ`, `factorizations S n` is nonempty if and only if `n ∈ S`. -/
theorem nonempty_factorizations_iff {S : AddSubmonoid ℕ} {n : ℕ} :
    (factorizations S n).Nonempty ↔ n ∈ S := by
  refine ⟨fun ⟨_, hz⟩ ↦ mem_of_mem_factorizations hz, fun hn ↦ ?_⟩
  rw [← closure_minimalGenerators S] at hn
  refine AddSubmonoid.closure_induction (fun x hx ↦ ⟨Finsupp.single x 1, ?_⟩)
    ⟨0, by simp⟩ (fun x y _ _ ⟨zx, hzx⟩ ⟨zy, hzy⟩ ↦ ⟨zx + zy, ?_⟩) hn
  · exact ⟨fun k hk ↦ (Finset.mem_singleton.mp (Finsupp.support_single_subset hk)) ▸ hx, by simp⟩
  · refine ⟨fun k hk ↦ ?_, by rw [factorizationWeight_add, hzx.2, hzy.2]⟩
    rcases Finset.mem_union.mp (Finsupp.support_add hk) with h1 | h2
    · exact hzx.1 h1
    · exact hzy.1 h2

/-- Map an indexed exponent tuple `a : Fin e → ℕ` along `g : Fin e → ℕ` to
`∑ i, single (g i) (a i)`. -/
noncomputable def tupleToFinsupp {e : ℕ} (g : Fin e → ℕ) (a : Fin e → ℕ) : ℕ →₀ ℕ :=
  ∑ i : Fin e, Finsupp.single (g i) (a i)

private lemma finsupp_finset_sum_apply {ι : Type*} (s : Finset ι) (f : ι → ℕ →₀ ℕ) (k : ℕ) :
    (∑ i ∈ s, f i) k = ∑ i ∈ s, f i k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finset.sum_insert ha]

private lemma tupleToFinsupp_apply {e : ℕ} {g : Fin e → ℕ} (hg : Function.Injective g)
    (a : Fin e → ℕ) (i : Fin e) : tupleToFinsupp g a (g i) = a i := by
  classical
  rw [tupleToFinsupp, finsupp_finset_sum_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; exact Finsupp.single_eq_of_ne (fun hEq ↦ hji (hg hEq.symm))
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma tupleToFinsupp_apply_of_notMem_range {e : ℕ} (g : Fin e → ℕ) (a : Fin e → ℕ)
    {k : ℕ} (hk : k ∉ Set.range g) : tupleToFinsupp g a k = 0 := by
  rw [tupleToFinsupp, finsupp_finset_sum_apply]
  exact Finset.sum_eq_zero fun i _ ↦ Finsupp.single_eq_of_ne (fun hEq ↦ hk ⟨i, hEq.symm⟩)

private lemma tupleToFinsupp_support_subset {e : ℕ} (g : Fin e → ℕ) (a : Fin e → ℕ) :
    ((tupleToFinsupp g a).support : Set ℕ) ⊆ Set.range g := fun k hk ↦ by
  by_contra hnot
  exact (Finsupp.mem_support_iff.mp hk) (tupleToFinsupp_apply_of_notMem_range g a hnot)

private lemma factorizationWeight_tupleToFinsupp {e : ℕ} (g : Fin e → ℕ) (a : Fin e → ℕ) :
    factorizationWeight (tupleToFinsupp g a) = ∑ i : Fin e, a i * g i := by
  simp [tupleToFinsupp, map_sum]

/-- Canonical bijection between `tupleFactorizations g n` and `factorizations S n` when
`g : Fin e → ℕ` is an injective enumeration of `S.minimalGenerators`. -/
noncomputable def tupleFactorizationsEquiv {S : AddSubmonoid ℕ} {e : ℕ} {g : Fin e → ℕ}
    (hg_inj : Function.Injective g) (hg_range : Set.range g = S.minimalGenerators) (n : ℕ) :
    tupleFactorizations g n ≃ factorizations S n where
  toFun a := ⟨tupleToFinsupp g a.1,
    hg_range ▸ tupleToFinsupp_support_subset g a.1,
    (factorizationWeight_tupleToFinsupp g a.1).trans a.2⟩
  invFun z := ⟨fun i ↦ z.1 (g i), by
    classical
    have hsub : z.1.support ⊆ Finset.univ.image g := fun k hk ↦ by
      obtain ⟨i, rfl⟩ := hg_range.symm ▸ z.2.1 hk
      exact Finset.mem_image_of_mem g (Finset.mem_univ i)
    have hsum : z.1.sum (fun k c ↦ c * k) = ∑ k ∈ Finset.univ.image g, z.1 k * k :=
      Finsupp.sum_of_support_subset z.1 hsub (fun k c ↦ c * k) (fun _ _ ↦ zero_mul _)
    rw [Finset.sum_image (fun i _ j _ hij ↦ hg_inj hij)] at hsum
    exact hsum.symm.trans z.2.2⟩
  left_inv a := Subtype.ext (funext (tupleToFinsupp_apply hg_inj a.1))
  right_inv z := Subtype.ext <| by
    ext k
    by_cases hk : k ∈ Set.range g
    · obtain ⟨i, rfl⟩ := hk; exact tupleToFinsupp_apply hg_inj _ i
    · rw [tupleToFinsupp_apply_of_notMem_range g _ hk]
      exact (Finsupp.notMem_support_iff.mp fun hmem ↦ hk (hg_range ▸ z.2.1 hmem)).symm

/-- For any injective enumeration `g : Fin e → ℕ` of `S.minimalGenerators`, `factorizations S n`
and `tupleFactorizations g n` have the same cardinality. -/
theorem ncard_factorizations_eq_tupleFactorizations {S : AddSubmonoid ℕ} {e : ℕ} {g : Fin e → ℕ}
    (hg_inj : Function.Injective g) (hg_range : Set.range g = S.minimalGenerators) (n : ℕ) :
    (factorizations S n).ncard = (tupleFactorizations g n).ncard :=
  Set.ncard_congr (fun z hz ↦ (tupleFactorizationsEquiv hg_inj hg_range n).symm ⟨z, hz⟩)
    (fun z hz ↦ ((tupleFactorizationsEquiv hg_inj hg_range n).symm ⟨z, hz⟩).2)
    (fun z₁ z₂ hz₁ hz₂ hEq ↦ by
      have hsub := (tupleFactorizationsEquiv hg_inj hg_range n).symm.injective (Subtype.ext hEq)
      exact congrArg Subtype.val hsub)
    (fun a ha ↦ ⟨(tupleFactorizationsEquiv hg_inj hg_range n ⟨a, ha⟩).1,
      (tupleFactorizationsEquiv hg_inj hg_range n ⟨a, ha⟩).2, by simp⟩)

/-- The set `{n ∈ S | 1 < |𝒵(S, n)|}` of elements of `S` having more than one factorization
(containing all Betti elements of `S` and sharing the same minimum `smallestBettiElement S`). -/
def multiFactorizationElements (S : AddSubmonoid ℕ) : Set ℕ :=
  {n ∈ (S : Set ℕ) | 1 < (factorizations S n).ncard}

/-- Definitional unfolding of `multiFactorizationElements`. -/
theorem multiFactorizationElements_def (S : AddSubmonoid ℕ) :
    multiFactorizationElements S = {n ∈ (S : Set ℕ) | 1 < (factorizations S n).ncard} := by
  rw [multiFactorizationElements]

@[simp, grind =]
theorem mem_multiFactorizationElements_iff {S : AddSubmonoid ℕ} {n : ℕ} :
    n ∈ multiFactorizationElements S ↔ n ∈ S ∧ 1 < (factorizations S n).ncard := by
  rw [multiFactorizationElements]; rfl

@[simp]
theorem multiFactorizationElements_top : multiFactorizationElements ⊤ = ∅ := by
  ext n; simp only [mem_multiFactorizationElements_iff, mem_top, true_and,
    Set.mem_empty_iff_false, iff_false, not_lt]
  have hsingle : factorizations ⊤ n = {Finsupp.single 1 n} := by
    ext z; simp only [mem_factorizations_iff, minimalGenerators_top, Set.mem_singleton_iff]
    refine ⟨fun ⟨hsupp, hw⟩ ↦ ?_, fun h ↦ ?_⟩
    · have h0 : ∀ k ≠ 1, z k = 0 := fun k hk ↦
        Finsupp.notMem_support_iff.mp fun hm ↦ hk (hsupp hm)
      have hw1 : z 1 = n := by
        have hsum := Finsupp.sum_of_support_subset z
          (fun k hk ↦ Finset.mem_singleton.mpr (hsupp hk))
          (fun k c ↦ c * k) (fun _ _ ↦ zero_mul _)
        rw [factorizationWeight_def, hsum, Finset.sum_singleton, mul_one] at hw
        exact hw
      ext k; rcases eq_or_ne k 1 with rfl | hk
      · simp [hw1]
      · rw [h0 k hk, Finsupp.single_eq_of_ne hk]
    · subst h
      refine ⟨fun k hk ↦ ?_, by simp⟩
      exact Set.mem_singleton_iff.mpr (Finset.mem_singleton.mp (Finsupp.support_single_subset hk))
  rw [hsingle, Set.ncard_singleton]

/-- Every proper numerical semigroup `S ≠ ⊤` has at least one element with multiple
factorizations. -/
theorem multiFactorizationElements_nonempty_of_ne_top {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤) :
    (multiFactorizationElements S).Nonempty := by
  have hm_gt1 : 1 < S.numericalMultiplicity := by
    have hm_pos := numericalMultiplicity_pos hS
    by_contra hle
    have hm1 : S.numericalMultiplicity = 1 := by omega
    have h1S : 1 ∈ S := hm1 ▸ numericalMultiplicity_mem hS
    exact hne (eq_top_iff.mpr fun n _ ↦ by simpa using S.nsmul_mem h1S n)
  have hm_min : S.numericalMultiplicity ∈ S.minimalGenerators := by
    rw [mem_minimalGenerators_iff S, isMinimalGenerator_iff]
    refine ⟨numericalMultiplicity_mem hS, by omega, fun a ha b hb ha0 hb0 hab ↦ ?_⟩
    have := numericalMultiplicity_le ha ha0
    have := numericalMultiplicity_le hb hb0
    omega
  have hex_other : ∃ g ∈ S.minimalGenerators, g ≠ S.numericalMultiplicity := by
    by_contra hall; push Not at hall
    have hsub : S.minimalGenerators ⊆ {S.numericalMultiplicity} := fun g hg ↦ hall g hg
    set c := S.numericalConductor
    have hc1 : S.numericalMultiplicity + 1 + c * S.numericalMultiplicity ∈
        AddSubmonoid.closure S.minimalGenerators := by
      rw [closure_minimalGenerators S]
      exact mem_of_numericalConductor_le hS
        (by have := Nat.le_mul_of_pos_right c (by omega : 0 < S.numericalMultiplicity); omega)
    have hle_cl : AddSubmonoid.closure S.minimalGenerators ≤
        AddSubmonoid.closure {S.numericalMultiplicity} := closure_mono hsub
    obtain ⟨q, hq⟩ := mem_closure_singleton.mp (hle_cl hc1)
    rw [smul_eq_mul] at hq
    have hdvd : S.numericalMultiplicity ∣
        S.numericalMultiplicity + 1 + c * S.numericalMultiplicity := ⟨q, by linarith⟩
    have hdvd1 : S.numericalMultiplicity ∣ 1 := by
      have h1 : S.numericalMultiplicity ∣ S.numericalMultiplicity + c * S.numericalMultiplicity :=
        dvd_add dvd_rfl (dvd_mul_left _ _)
      rwa [show S.numericalMultiplicity + 1 + c * S.numericalMultiplicity =
        (S.numericalMultiplicity + c * S.numericalMultiplicity) + 1 by ring,
        Nat.dvd_add_right h1] at hdvd
    have := Nat.le_of_dvd (by omega) hdvd1; omega
  obtain ⟨g, hg_min, hgm⟩ := hex_other
  set m := S.numericalMultiplicity
  let z₁ := Finsupp.single m g
  let z₂ := Finsupp.single g m
  have hz₁ : z₁ ∈ factorizations S (g * m) := ⟨fun k hk ↦ by
    have hkm := Finset.mem_singleton.mp (Finsupp.support_single_subset hk)
    exact hkm ▸ hm_min, by simp [z₁]⟩
  have hz₂ : z₂ ∈ factorizations S (g * m) := ⟨fun k hk ↦ by
    have hkg := Finset.mem_singleton.mp (Finsupp.support_single_subset hk)
    exact hkg ▸ hg_min, by simp [z₂, mul_comm]⟩
  have hz_ne : z₁ ≠ z₂ := fun hEq ↦ by
    have hval := congrArg (fun z : ℕ →₀ ℕ ↦ z g) hEq
    dsimp only [z₁, z₂] at hval
    rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hgm] at hval
    omega
  refine ⟨g * m, mem_of_mem_factorizations hz₁, ?_⟩
  have hpair : ({z₁, z₂} : Set (ℕ →₀ ℕ)) ⊆ factorizations S (g * m) := by
    rintro z (rfl | rfl); exacts [hz₁, hz₂]
  have h2 := Set.ncard_le_ncard hpair (finite_factorizations S (g * m))
  rwa [Set.ncard_pair hz_ne] at h2

/-- The smallest Betti element `min {n ∈ S | 1 < |𝒵(S, n)|}` of `S`. -/
noncomputable def smallestBettiElement (S : AddSubmonoid ℕ) : ℕ :=
  sInf (multiFactorizationElements S)

/-- Definitional unfolding of `smallestBettiElement`. -/
theorem smallestBettiElement_def (S : AddSubmonoid ℕ) :
    smallestBettiElement S = sInf (multiFactorizationElements S) := by rw [smallestBettiElement]

/-- For every proper numerical semigroup `S ≠ ⊤`,
`smallestBettiElement S ∈ multiFactorizationElements S`. -/
theorem smallestBettiElement_mem {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hne : S ≠ ⊤) : smallestBettiElement S ∈ multiFactorizationElements S :=
  Nat.sInf_mem (multiFactorizationElements_nonempty_of_ne_top hS hne)

/-- Every element `b ∈ multiFactorizationElements S` satisfies `smallestBettiElement S ≤ b`. -/
theorem smallestBettiElement_le {S : AddSubmonoid ℕ} {b : ℕ}
    (hb : b ∈ multiFactorizationElements S) : smallestBettiElement S ≤ b :=
  Nat.sInf_le hb

/-- Any element `n ∈ S` strictly smaller than `smallestBettiElement S` has a unique factorization
`|(factorizations S n)| = 1`. -/
theorem ncard_factorizations_eq_one_of_mem_of_lt_smallestBetti {S : AddSubmonoid ℕ}
    {n : ℕ} (hnS : n ∈ S) (hlt : n < smallestBettiElement S) :
    (factorizations S n).ncard = 1 := by
  obtain ⟨z, hz⟩ := nonempty_factorizations_iff.mpr hnS
  have hpos : 1 ≤ (factorizations S n).ncard :=
    Set.ncard_pos (finite_factorizations S n) |>.mpr ⟨z, hz⟩
  have hnot_betti : n ∉ multiFactorizationElements S :=
    fun hb ↦ not_le_of_gt hlt (smallestBettiElement_le hb)
  rw [mem_multiFactorizationElements_iff, not_and_or] at hnot_betti
  rcases hnot_betti with hnotS | hle1
  · exact absurd hnS hnotS
  · omega

/-! ### Lemma 4.3 (`\label{lem_large_Betti}`) -/

/-- If `g(S) < smallestBettiElement S` for a numerical semigroup `S`, then `r(S)` equals the sum
`∑ n ∈ [1, g(S)], |𝒵(S, n)|` of factorization counts over `[1, g(S)]`. -/
theorem ordinarizationNumber_eq_sum_ncard_factorizations_of_lt_smallestBetti {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (hbetti : S.numericalGenus < smallestBettiElement S) :
    S.ordinarizationNumber =
      ∑ n ∈ Finset.Icc 1 S.numericalGenus, (factorizations S n).ncard := by
  classical
  rw [ordinarizationNumber_eq_ncard hS]
  have hinter : (S : Set ℕ) ∩ Set.Icc 1 S.numericalGenus =
      ((Finset.Icc 1 S.numericalGenus).filter (fun n ↦ n ∈ S) : Set ℕ) := by
    ext n; simp [Set.mem_inter_iff, and_comm]
  rw [hinter, Set.ncard_coe_finset, Finset.card_filter]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [Finset.mem_Icc] at hn
  by_cases hnS : n ∈ S
  · simp [hnS, ncard_factorizations_eq_one_of_mem_of_lt_smallestBetti hnS
      (lt_of_le_of_lt hn.2 hbetti)]
  · simp [hnS, factorizations_eq_empty_of_notMem hnS]

private lemma ncard_biUnion_factorizations (S : AddSubmonoid ℕ) (I : Finset ℕ) :
    (⋃ n ∈ (I : Set ℕ), factorizations S n).ncard =
      ∑ n ∈ I, (factorizations S n).ncard := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfin_union : (⋃ n ∈ (s : Set ℕ), factorizations S n).Finite :=
      s.finite_toSet.biUnion fun n _ ↦ finite_factorizations S n
    have hdisj : Disjoint (factorizations S a) (⋃ n ∈ (s : Set ℕ), factorizations S n) :=
      Set.disjoint_left.mpr fun z hza hzs ↦ by
        obtain ⟨n, hns, hzn⟩ := Set.mem_iUnion₂.mp hzs
        exact ha (hza.2.symm.trans hzn.2 ▸ hns)
    rw [Finset.coe_insert, Set.biUnion_insert,
      Set.ncard_union_eq hdisj (finite_factorizations S a) hfin_union,
      Finset.sum_insert ha, ih]

/-- If `g(S) < smallestBettiElement S` for a numerical semigroup `S`, then `r(S)` equals the
cardinality `|⋃ n ∈ [1, g(S)], 𝒵(S, n)|` of all factorizations of positive elements `n ≤ g(S)`. -/
theorem ordinarizationNumber_eq_ncard_biUnion_of_lt_smallestBetti
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hbetti : S.numericalGenus < smallestBettiElement S) :
    S.ordinarizationNumber =
      (⋃ n ∈ Set.Icc 1 S.numericalGenus, factorizations S n).ncard := by
  rw [ordinarizationNumber_eq_sum_ncard_factorizations_of_lt_smallestBetti hS hbetti,
    ← Finset.coe_Icc, ncard_biUnion_factorizations]

/-! ### Lemma 4.4 (`\label{lem_int_points}`): right-angled simplices -/

/-- The right-angled simplex in `ℝ^e` with vertices
`0, (N / g_1) e_1, …, (N / g_e) e_e`, defined as their `ℝ`-convex hull. -/
noncomputable def rightAngledSimplex {e : ℕ} (g : Fin e → ℕ) (N : ℝ) : Set (Fin e → ℝ) :=
  convexHull ℝ (insert 0 (Set.range fun i : Fin e ↦ Pi.single i (N / (g i : ℝ))))

/-- Definitional unfolding of `rightAngledSimplex`. -/
theorem rightAngledSimplex_def {e : ℕ} (g : Fin e → ℕ) (N : ℝ) :
    rightAngledSimplex g N =
      convexHull ℝ (insert 0 (Set.range fun i : Fin e ↦ Pi.single i (N / (g i : ℝ)))) := by
  rw [rightAngledSimplex]

/-- Half-space characterization of `rightAngledSimplex g N` when `g_i > 0` and `0 ≤ N`. -/
theorem mem_rightAngledSimplex_iff {e : ℕ} {g : Fin e → ℕ} (hg : ∀ i, 0 < g i) {N : ℝ}
    (hN : 0 ≤ N) {x : Fin e → ℝ} :
    x ∈ rightAngledSimplex g N ↔
      (∀ i : Fin e, 0 ≤ x i) ∧ ∑ i : Fin e, (g i : ℝ) * x i ≤ N := by
  classical
  rw [rightAngledSimplex_def]
  set H : Set (Fin e → ℝ) := {y | (∀ i, 0 ≤ y i) ∧ ∑ i, (g i : ℝ) * y i ≤ N}
  have hH_conv : Convex ℝ H := fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ by
    refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hy₁.1 i)) (mul_nonneg hb (hy₂.1 i)), ?_⟩
    calc ∑ i, (g i : ℝ) * (a • y₁ + b • y₂) i
      _ = a * (∑ i, (g i : ℝ) * y₁ i) + b * (∑ i, (g i : ℝ) * y₂ i) := by
          simp [Pi.add_apply, Pi.smul_apply, mul_add, mul_left_comm, Finset.mul_sum,
            Finset.sum_add_distrib]
      _ ≤ a * N + b * N := add_le_add (mul_le_mul_of_nonneg_left hy₁.2 ha)
          (mul_le_mul_of_nonneg_left hy₂.2 hb)
      _ = N := by rw [← add_mul, hab, one_mul]
  have hverts_sub : insert (0 : Fin e → ℝ)
      (Set.range fun i : Fin e ↦ Pi.single i (N / (g i : ℝ))) ⊆ H := by
    rintro v (rfl | ⟨i, rfl⟩)
    · exact ⟨fun _ ↦ le_rfl, by simp [hN]⟩
    · have hgi_pos : (0 : ℝ) < (g i : ℝ) := Nat.cast_pos.mpr (hg i)
      refine ⟨fun j ↦ ?_, ?_⟩
      · rcases eq_or_ne j i with rfl | hji
        · simp [div_nonneg hN hgi_pos.le]
        · simp [Pi.single_eq_of_ne hji]
      · rw [Finset.sum_eq_single i]
        · simp [mul_div_cancel₀ N hgi_pos.ne']
        · intro j _ hji; simp [Pi.single_eq_of_ne hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
  constructor
  · exact fun hx ↦ convexHull_min hverts_sub hH_conv hx
  · rintro ⟨hx_nn, hx_sum⟩
    rcases eq_or_lt_of_le hN with rfl | hN_pos
    · have hx0 : x = 0 := by
        ext i
        simp only [Pi.zero_apply]
        refine le_antisymm ?_ (hx_nn i)
        have hgi_pos : (0 : ℝ) < (g i : ℝ) := Nat.cast_pos.mpr (hg i)
        have hle_i : (g i : ℝ) * x i ≤ ∑ j, (g j : ℝ) * x j :=
          Finset.single_le_sum (fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (hx_nn j))
            (Finset.mem_univ i)
        nlinarith [hle_i.trans hx_sum]
      rw [hx0]; exact subset_convexHull ℝ _ (Set.mem_insert 0 _)
    · let v : Option (Fin e) → (Fin e → ℝ)
        | none => 0
        | some i => Pi.single i (N / (g i : ℝ))
      let w : Option (Fin e) → ℝ
        | none => 1 - (∑ i : Fin e, (g i : ℝ) * x i) / N
        | some i => ((g i : ℝ) * x i) / N
      have hw_nn : ∀ o ∈ (Finset.univ : Finset (Option (Fin e))), 0 ≤ w o := by
        rintro (_ | i) _
        · exact sub_nonneg.mpr ((div_le_one hN_pos).mpr hx_sum)
        · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hx_nn i)) hN_pos.le
      have hw_sum : ∑ o ∈ (Finset.univ : Finset (Option (Fin e))), w o = 1 := by
        rw [Fintype.sum_option]
        simp only [w, div_eq_mul_inv, ← Finset.sum_mul]
        ring
      have hv_mem : ∀ o ∈ (Finset.univ : Finset (Option (Fin e))),
          v o ∈ insert (0 : Fin e → ℝ)
            (Set.range fun i : Fin e ↦ Pi.single i (N / (g i : ℝ))) := by
        rintro (_ | i) _
        · exact Set.mem_insert 0 _
        · exact Set.mem_insert_of_mem 0 ⟨i, rfl⟩
      have hcomb : Finset.univ.centerMass w v = x := by
        rw [Finset.centerMass_eq_of_sum_1 _ _ hw_sum]
        ext j
        rw [Finset.sum_apply, Fintype.sum_option]
        simp only [v, w, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, mul_zero, zero_add]
        rw [Finset.sum_eq_single j]
        · have hgj_ne : (g j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hg j).ne'
          simp only [Pi.single_eq_same]
          field_simp [hN_pos.ne', hgj_ne]
        · intro i _ hij; simp [Pi.single_eq_of_ne hij.symm]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      exact hcomb ▸ Finset.centerMass_mem_convexHull Finset.univ hw_nn
        (by rw [hw_sum]; exact one_pos) hv_mem

/-- For an additive submonoid `S ≤ ℕ` whose minimal generating set is enumerated injectively by
`g : Fin e → ℕ`, the sum `∑ n ≤ N, |𝒵(S, n)|` equals the number of integer lattice points in
`rightAngledSimplex g N`. -/
theorem sum_ncard_factorizations_le_eq_ncard_rightAngledSimplex {S : AddSubmonoid ℕ} {e : ℕ}
    {g : Fin e → ℕ} (hg_inj : Function.Injective g) (hg_range : Set.range g = S.minimalGenerators)
    (N : ℕ) :
    (∑ n ∈ Finset.Iic N, (factorizations S n).ncard) =
      {z : Fin e → ℤ | (fun i ↦ (z i : ℝ)) ∈ rightAngledSimplex g (N : ℝ)}.ncard := by
  classical
  have hg_pos : ∀ i : Fin e, 0 < g i := fun i ↦
    pos_of_mem_minimalGenerators (hg_range ▸ Set.mem_range_self i)
  have hsum_tuple : ∑ n ∈ Finset.Iic N, (factorizations S n).ncard =
      {a : Fin e → ℕ | ∑ i : Fin e, a i * g i ≤ N}.ncard := by
    simp_rw [ncard_factorizations_eq_tupleFactorizations hg_inj hg_range]
    let box : Finset (Fin e → ℕ) := Fintype.piFinset (fun _ : Fin e ↦ Finset.Iic N)
    have hA_eq : {a : Fin e → ℕ | ∑ i : Fin e, a i * g i ≤ N} =
        ((box.filter fun a ↦ ∑ i, a i * g i ≤ N) : Set (Fin e → ℕ)) := by
      ext a; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, box,
        Fintype.mem_piFinset, Finset.mem_Iic]
      refine ⟨fun hle ↦ ⟨fun i ↦ ?_, hle⟩, fun h ↦ h.2⟩
      exact (Nat.le_mul_of_pos_right (a i) (hg_pos i)).trans
        ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hle)
    have hfib : ∀ n ∈ Finset.Iic N, (tupleFactorizations g n).ncard =
        ((box.filter fun a ↦ ∑ i, a i * g i ≤ N).filter
          (fun a ↦ ∑ i, a i * g i = n)).card := fun n hn ↦ by
      rw [Finset.mem_Iic] at hn
      have hsub : tupleFactorizations g n =
          (((box.filter fun a ↦ ∑ i, a i * g i ≤ N).filter
            (fun a ↦ ∑ i, a i * g i = n)) : Set (Fin e → ℕ)) := by
        ext a; simp only [mem_tupleFactorizations_iff, Finset.mem_coe, Finset.mem_filter, box,
          Fintype.mem_piFinset, Finset.mem_Iic]
        refine ⟨fun heq ↦ ⟨⟨fun i ↦ ?_, heq.le.trans hn⟩, heq⟩, fun h ↦ h.2⟩
        exact (Nat.le_mul_of_pos_right (a i) (hg_pos i)).trans
          ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans
            (heq.le.trans hn))
      rw [hsub, Set.ncard_coe_finset]
    rw [hA_eq, Set.ncard_coe_finset, Finset.sum_congr rfl hfib,
      Finset.card_eq_sum_card_fiberwise fun a ha ↦
        Finset.mem_Iic.mpr (Finset.mem_filter.mp ha).2]
  rw [hsum_tuple]
  refine Set.ncard_congr (fun a _ i ↦ (a i : ℤ))
    (fun a ha ↦ ?_)
    (fun a₁ a₂ _ _ hEq ↦ funext fun i ↦ Int.ofNat.inj (congr_fun hEq i))
    (fun z hz ↦ ?_)
  · rw [Set.mem_ofPred_eq, mem_rightAngledSimplex_iff hg_pos (Nat.cast_nonneg N)]
    refine ⟨fun i ↦ by positivity, ?_⟩
    have ha' : (∑ i : Fin e, (g i : ℝ) * (a i : ℝ)) ≤ (N : ℝ) := by
      have : (∑ i : Fin e, a i * g i : ℕ) ≤ N := ha
      simpa [mul_comm] using (Nat.cast_le (α := ℝ)).mpr this
    simpa using ha'
  · rw [Set.mem_ofPred_eq, mem_rightAngledSimplex_iff hg_pos (Nat.cast_nonneg N)] at hz
    have hz_nn : ∀ i : Fin e, 0 ≤ z i := fun i ↦ by exact_mod_cast hz.1 i
    refine ⟨fun i ↦ (z i).toNat, ?_, funext fun i ↦ Int.toNat_of_nonneg (hz_nn i)⟩
    have hcast : ((∑ i : Fin e, (z i).toNat * g i : ℕ) : ℝ) ≤ (N : ℝ) := by
      calc ((∑ i : Fin e, (z i).toNat * g i : ℕ) : ℝ)
        _ = ∑ i : Fin e, (g i : ℝ) * ((z i : ℤ) : ℝ) := by
            push_cast
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hi : (((z i).toNat : ℤ) : ℝ) = ((z i : ℤ) : ℝ) := by
              rw [Int.toNat_of_nonneg (hz_nn i)]
            rw [mul_comm, ← hi]; norm_cast
        _ ≤ (N : ℝ) := hz.2
    exact Nat.cast_le.mp hcast

/-- For an additive submonoid `S ≤ ℕ` whose minimal generating set is enumerated injectively by
`g : Fin e → ℕ`, the cardinality `|⋃ n ≤ N, 𝒵(S, n)|` equals the number of integer lattice points
in `rightAngledSimplex g N`. -/
theorem ncard_biUnion_factorizations_le_eq_ncard_rightAngledSimplex {S : AddSubmonoid ℕ} {e : ℕ}
    {g : Fin e → ℕ} (hg_inj : Function.Injective g) (hg_range : Set.range g = S.minimalGenerators)
    (N : ℕ) :
    (⋃ n ∈ Set.Iic N, factorizations S n).ncard =
      {z : Fin e → ℤ | (fun i ↦ (z i : ℝ)) ∈ rightAngledSimplex g (N : ℝ)}.ncard := by
  rw [← Finset.coe_Iic, ncard_biUnion_factorizations,
    sum_ncard_factorizations_le_eq_ncard_rightAngledSimplex hg_inj hg_range N]

end Papers.arxiv_2506_10222
