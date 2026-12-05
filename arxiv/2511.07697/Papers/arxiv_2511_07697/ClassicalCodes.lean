module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Petit, Geertrui Van de Voorde,
   "On certain blocking sets and the minimum weight of the code of generalised polygons",
   arXiv:2511.07697 (v1), https://arxiv.org/abs/2511.07697v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_07697.LeviEquivalences
public import PaperLib.LinearAlgebra.LinearSet.BlockingSet
public import PaperLib.Combinatorics.Configuration.Tactical
public import Papers.arxiv_2511_07697.BagchiSastry

import Mathlib.Algebra.CharP.CharAndCard
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# Classical Coding Theory and Blocking-Set Background

Formalization of Section 1.2.2–1.2.4 of `arXiv:2511.07697v1`, proved completely under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), re-exporting
`BagchiSastryDual.lean` (`bagchiSastry_dual_minDist`) and `BagchiSastry.lean`
(`bagchiSastry_primal_minDist`):

- Bagchi–Sastry dual and primal minimum distance theorems (`\label{BS}`, via
  `BagchiSastryDual.lean` and `BagchiSastry.lean`).
- Bose–Burton equality characterization: `boseBurton_equality_iff`.
- Assmus–Key minimum distance and minimum-weight codeword characterization for
  finite projective planes (`assmusKey_projectivePlane`) and projective spaces `PG(k, q)`
  (`assmusKey_projectiveSpace`).
- Minimum distance of codes of weak generalised polygons fully embedded in `PG(k, q)`:
  `minDist_polygonCode_of_fullEmbedding`.

## Main declarations

- `Papers.arxiv_2511_07697.bagchiSastry_dual_minDist` (via `BagchiSastryDual.lean`)
- `Papers.arxiv_2511_07697.bagchiSastry_primal_minDist` (via `BagchiSastry.lean`)
- `Papers.arxiv_2511_07697.boseBurton_equality_iff`
- `Papers.arxiv_2511_07697.assmusKey_projectivePlane`
- `Papers.arxiv_2511_07697.assmusKey_projectiveSpace`
- `Papers.arxiv_2511_07697.minDist_polygonCode_of_fullEmbedding`

## Source correspondence

- `main.tex` (`arXiv:2511.07697v1`):
  - Theorem `\label{BS}` (lines 210–217): `BagchiSastryDual.lean`, `BagchiSastry.lean`.
  - Theorem `\label{AK}` (lines 245–247): `assmusKey_projectivePlane`,
    `assmusKey_projectiveSpace`.
  - Corollary `\label{cor:embedded}` (lines 257–259): `minDist_polygonCode_of_fullEmbedding`.
  - Theorem `\label{BoseBurton}` (lines 274–276): `boseBurton_equality_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_07697

open Configuration

/-! ### Section 1: Bose–Burton Equality Characterization -/

section BoseBurtonEquality

open scoped LinearAlgebra.Projectivization

private lemma qSum_two (q : ℕ) : Projectivization.qSum q 2 = q + 1 := by
  rw [Projectivization.qSum_succ, Projectivization.qSum_one, pow_one, add_comm]

private lemma mem_linearProjectionDomain_mkQ_of_ne {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {r x : ℙ K V} (hxr : x ≠ r) :
    x ∈ Projectivization.linearProjectionDomain r.submodule.mkQ := by
  induction x using Projectivization.ind with | h v hv =>
  rw [Projectivization.mk_mem_linearProjectionDomain_iff]
  intro hv0
  have hv_ker : v ∈ r.submodule := by rwa [← Submodule.ker_mkQ r.submodule, LinearMap.mem_ker]
  have hle : (Projectivization.mk K v hv).submodule ≤ r.submodule := by
    rw [Projectivization.submodule_mk]
    exact (Submodule.span_singleton_le_iff_mem _ _).mpr hv_ker
  have heq := Projectivization.submodule_injective
    (Submodule.eq_of_le_of_finrank_eq hle
      (by rw [(Projectivization.mk K v hv).finrank_submodule, r.finrank_submodule]))
  exact hxr heq

private lemma pullback_hyperplane_from_quotient {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (hV : 3 ≤ Module.finrank K V) (r : ℙ K V)
    [Nonempty (ℙ K (V ⧸ r.submodule))] {S : Set (ℙ K V)} (hrS : r ∉ S)
    (H' : Projectivization.Subspace K (V ⧸ r.submodule))
    (hH'_dim : Module.finrank K H'.submodule = Module.finrank K (V ⧸ r.submodule) - 1)
    (hH'_disj : Disjoint (H' : Set (ℙ K (V ⧸ r.submodule)))
      (Projectivization.linearProjection r.submodule.mkQ '' S)) :
    ∃ H : Projectivization.Subspace K V,
      Module.finrank K H.submodule = Module.finrank K V - 1 ∧
      r ∈ H ∧ Disjoint (H : Set (ℙ K V)) S := by
  let π : V →ₗ[K] (V ⧸ r.submodule) := r.submodule.mkQ
  have hQ_dim : Module.finrank K (V ⧸ r.submodule) = Module.finrank K V - 1 := by
    have hq := Submodule.finrank_quotient_add_finrank r.submodule
    rw [r.finrank_submodule] at hq
    omega
  have hker : LinearMap.ker π = r.submodule := Submodule.ker_mkQ r.submodule
  have hsurj : Function.Surjective π := Submodule.mkQ_surjective r.submodule
  let Hsub : Submodule K V := H'.submodule.comap π
  let H : Projectivization.Subspace K V := Hsub.projectivization
  have hker_le : LinearMap.ker π ≤ Hsub := fun x hx ↦ by
    change π x ∈ H'.submodule
    rw [LinearMap.mem_ker.mp hx]
    exact H'.submodule.zero_mem
  have hHsub_dim : Module.finrank K Hsub = Module.finrank K V - 1 := by
    let πres : Hsub →ₗ[K] H'.submodule := π.restrict fun x hx ↦ hx
    have hπres_surj : Function.Surjective πres := by
      rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := hsurj y
      exact ⟨⟨x, hy⟩, rfl⟩
    have hπres_range : LinearMap.range πres = ⊤ := LinearMap.range_eq_top.mpr hπres_surj
    have hker_dim : Module.finrank K (LinearMap.ker πres) = 1 := by
      have heq : LinearMap.ker πres ≃ₗ[K] r.submodule :=
        { toFun := fun ⟨x, hx⟩ ↦ ⟨x.1, by
            rw [← hker, LinearMap.mem_ker]
            exact congrArg Subtype.val (LinearMap.mem_ker.mp hx)⟩
          invFun := fun ⟨x, hx⟩ ↦ ⟨⟨x, hker_le (hker.symm ▸ hx)⟩, by
            rw [← hker, LinearMap.mem_ker] at hx
            exact LinearMap.mem_ker.mpr (Subtype.ext hx)⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      rw [heq.finrank_eq, r.finrank_submodule]
    have hrn := LinearMap.finrank_range_add_finrank_ker πres
    rw [hπres_range, finrank_top, hH'_dim, hQ_dim, hker_dim] at hrn
    omega
  have hH_sub_eq : H.submodule = Hsub :=
    Projectivization.Subspace.submodule.apply_symm_apply Hsub
  have hrH : r ∈ H :=
    (Submodule.mem_projectivization_iff_submodule_le Hsub r).mpr (hker ▸ hker_le)
  have hH_disj : Disjoint (H : Set (ℙ K V)) S := by
    rw [Set.disjoint_left]
    intro x hxH hxS
    have hxr : x ≠ r := fun h ↦ hrS (h ▸ hxS)
    have hx_dom : x ∈ Projectivization.linearProjectionDomain π :=
      mem_linearProjectionDomain_mkQ_of_ne hxr
    have hx'_mem : Projectivization.linearProjection π x ∈ H' := by
      induction x using Projectivization.ind with | h v hv =>
      have hvπ : π v ≠ 0 := (Projectivization.mk_mem_linearProjectionDomain_iff π hv).mp hx_dom
      rw [Projectivization.linearProjection_mk π hv hvπ]
      have hv_Hsub : v ∈ Hsub :=
        (Submodule.mem_projectivization_iff_submodule_le Hsub _).mp hxH
          (by rw [Projectivization.submodule_mk]; exact Submodule.mem_span_singleton_self v)
      exact (Projectivization.Subspace.mem_submodule_iff H' hvπ).mp hv_Hsub
    exact Set.disjoint_left.mp hH'_disj hx'_mem ⟨x, hxS, rfl⟩
  exact ⟨H, by rw [hH_sub_eq, hHsub_dim], hrH, hH_disj⟩

private lemma exists_hyperplane_avoiding_proj_of_ncard_lt {K V : Type*} [Field K] [Finite K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (hV : 3 ≤ Module.finrank K V)
    (r : ℙ K V) {S : Set (ℙ K V)} (hrS : r ∉ S) (hS : S.ncard < Nat.card K + 1) :
    ∃ H : Projectivization.Subspace K V,
      Module.finrank K H.submodule = Module.finrank K V - 1 ∧
      r ∈ H ∧ Disjoint (H : Set (ℙ K V)) S := by
  classical
  let π : V →ₗ[K] (V ⧸ r.submodule) := r.submodule.mkQ
  have hQ_dim : Module.finrank K (V ⧸ r.submodule) = Module.finrank K V - 1 := by
    have hq := Submodule.finrank_quotient_add_finrank r.submodule
    rw [r.finrank_submodule] at hq
    omega
  have hQ_nt : Nontrivial (V ⧸ r.submodule) :=
    Module.nontrivial_of_finrank_pos (R := K) (by omega : 0 < Module.finrank K (V ⧸ r.submodule))
  have : Nonempty (ℙ K (V ⧸ r.submodule)) := inferInstance
  have hfin_V : Finite V := Module.finite_of_finite K
  have hfin_PV : Finite (ℙ K V) := inferInstance
  let S' : Set (ℙ K (V ⧸ r.submodule)) := Projectivization.linearProjection π '' S
  have hS'_card : S'.ncard <
      Projectivization.qSum (Nat.card K)
        (Module.finrank K (V ⧸ r.submodule) - (Module.finrank K (V ⧸ r.submodule) - 1) + 1) := by
    have himg : S'.ncard ≤ S.ncard := Set.ncard_image_le (Set.toFinite S)
    have hsub :
        Module.finrank K (V ⧸ r.submodule) - (Module.finrank K (V ⧸ r.submodule) - 1) + 1 =
          2 := by
      omega
    rw [hsub, qSum_two]
    exact lt_of_le_of_lt himg hS
  obtain ⟨H', hH'_dim, hH'_disj⟩ := Projectivization.exists_disjoint_subspace_of_ncard_lt_qSum
    (K := K) (V := V ⧸ r.submodule) (k := Module.finrank K (V ⧸ r.submodule) - 1) (B := S')
    (by omega) (by omega) hS'_card
  exact pullback_hyperplane_from_quotient hV r hrS H' hH'_dim hH'_disj

private lemma exists_hyperplane_through_avoiding_of_ncard_lt_same_proj {K V : Type*}
    [Field K] [Finite K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (hV : 3 ≤ Module.finrank K V) {a b r : ℙ K V} (hab : a ≠ b)
    (hr : r ∈ Projectivization.joinLine a b) {B : Set (ℙ K V)} (haB : a ∈ B) (hbB : b ∈ B)
    (hrB : r ∉ B) (hB : B.ncard ≤ Nat.card K + 1) :
    ∃ H : Projectivization.Subspace K V,
      Module.finrank K H.submodule = Module.finrank K V - 1 ∧
      Disjoint (H : Set (ℙ K V)) B := by
  classical
  let π : V →ₗ[K] (V ⧸ r.submodule) := r.submodule.mkQ
  have hQ_dim : Module.finrank K (V ⧸ r.submodule) = Module.finrank K V - 1 := by
    have hq := Submodule.finrank_quotient_add_finrank r.submodule
    rw [r.finrank_submodule] at hq
    omega
  have hQ_nt : Nontrivial (V ⧸ r.submodule) :=
    Module.nontrivial_of_finrank_pos (R := K) (by omega : 0 < Module.finrank K (V ⧸ r.submodule))
  have : Nonempty (ℙ K (V ⧸ r.submodule)) := inferInstance
  have hfin_V : Finite V := Module.finite_of_finite K
  have hfin_PV : Finite (ℙ K V) := inferInstance
  have hker : LinearMap.ker π = r.submodule := Submodule.ker_mkQ r.submodule
  have hdom : ∀ x ∈ B, x ∈ Projectivization.linearProjectionDomain π := fun x hx ↦
    mem_linearProjectionDomain_mkQ_of_ne (fun h ↦ hrB (h ▸ hx))
  have har : a ≠ r := fun h ↦ hrB (h ▸ haB)
  have hbr : b ≠ r := fun h ↦ hrB (h ▸ hbB)
  have hsame : Projectivization.linearProjection π a = Projectivization.linearProjection π b := by
    rw [Projectivization.linearProjection_eq_iff_submodule_sup_eq (hdom a haB) (hdom b hbB), hker]
    have hL_eq : ∀ {x : ℙ K V}, x ∈ Projectivization.joinLine a b → x ≠ r →
        x.submodule ⊔ r.submodule = (Projectivization.joinLine a b).submodule := by
      intro x hx hxr
      have hjoin_eq : Projectivization.joinLine r x = Projectivization.joinLine a b :=
        (Projectivization.eq_joinLine_of_mem_linePencil
          (Projectivization.mem_linePencil_iff.mpr
            ⟨hr, Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr hab⟩)
          hx hxr).symm
      rw [← hjoin_eq, Projectivization.submodule_joinLine, sup_comm]
    rw [hL_eq (Projectivization.mem_joinLine_left a b) har,
      hL_eq (Projectivization.mem_joinLine_right a b) hbr]
  let B' : Set (ℙ K (V ⧸ r.submodule)) := Projectivization.linearProjection π '' B
  have hB'_eq : B' = Projectivization.linearProjection π '' (B \ {b}) := by
    ext q; simp only [B', Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, hxB, rfl⟩
      by_cases hxb : x = b
      · subst hxb; exact ⟨a, ⟨haB, hab⟩, hsame⟩
      · exact ⟨x, ⟨hxB, hxb⟩, rfl⟩
    · rintro ⟨x, ⟨hxB, _⟩, rfl⟩
      exact ⟨x, hxB, rfl⟩
  have hB'_card : B'.ncard <
      Projectivization.qSum (Nat.card K)
        (Module.finrank K (V ⧸ r.submodule) - (Module.finrank K (V ⧸ r.submodule) - 1) + 1) := by
    have hsub :
        Module.finrank K (V ⧸ r.submodule) - (Module.finrank K (V ⧸ r.submodule) - 1) + 1 =
          2 := by
      omega
    rw [hsub, qSum_two, hB'_eq]
    have hle1 : (Projectivization.linearProjection π '' (B \ {b})).ncard ≤ (B \ {b}).ncard :=
      Set.ncard_image_le (Set.toFinite _)
    have hle2 : (B \ {b}).ncard = B.ncard - 1 := by
      rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hbB), Set.ncard_singleton]
    have hpos : 1 ≤ B.ncard := (Set.ncard_pos (Set.toFinite B)).mpr ⟨b, hbB⟩
    omega
  obtain ⟨H', hH'_dim, hH'_disj⟩ := Projectivization.exists_disjoint_subspace_of_ncard_lt_qSum
    (K := K) (V := V ⧸ r.submodule) (k := Module.finrank K (V ⧸ r.submodule) - 1) (B := B')
    (by omega) (by omega) hB'_card
  obtain ⟨H, hH_dim, _, hH_disj⟩ :=
    pullback_hyperplane_from_quotient hV r hrB H' hH'_dim hH'_disj
  exact ⟨H, hH_dim, hH_disj⟩

/-- **Bose–Burton Theorem (`\label{BoseBurton}`, `main.tex` lines 274–276)**:
A set `B` of points of `PG(k, q) = ℙ K V` (`2 ≤ Module.finrank K V`) blocking all hyperplanes has
cardinality at least `Nat.card K + 1` (the size of a line), with equality if and only if `B` is
the point set of a projective line. -/
theorem boseBurton_equality_iff {K V : Type*} [Field K] [Finite K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (hV : 2 ≤ Module.finrank K V)
    {B : Set (ℙ K V)} (hB : Projectivization.IsBlockingSet (Module.finrank K V - 1) B) :
    Nat.card K + 1 ≤ B.ncard ∧
      (B.ncard = Nat.card K + 1 ↔ ∃ L : ProjectiveLine K V, B = (L.val : Set (ℙ K V))) := by
  have hfin_V : Finite V := Module.finite_of_finite K
  have hfin_PV : Finite (ℙ K V) := inferInstance
  have hbound : Nat.card K + 1 ≤ B.ncard := by
    have hbb := Projectivization.bose_burton_card_le (K := K) (V := V)
      (k := Module.finrank K V - 1) (B := B) (by omega) (by omega) hB
    have hsub : Module.finrank K V - (Module.finrank K V - 1) + 1 = 2 := by omega
    rwa [hsub, qSum_two] at hbb
  refine ⟨hbound, ⟨fun hcard ↦ ?_, ?_⟩⟩
  · by_cases hdim2 : Module.finrank K V = 2
    · have hk1 : Module.finrank K V - 1 = 1 := by omega
      have hBuniv : B = Set.univ := Projectivization.isBlockingSet_one_iff.mp (hk1 ▸ hB)
      refine ⟨⟨⊤, ?_⟩, ?_⟩
      · rw [Projectivization.Subspace.submodule.map_top, finrank_top, hdim2]
      · rw [hBuniv, Projectivization.Subspace.coe_top]
    · have hV3 : 3 ≤ Module.finrank K V := by omega
      have h2_le : 2 ≤ B.ncard := by have := Finite.one_lt_card (α := K); omega
      obtain ⟨a, b, haB, hbB, hab⟩ := (Set.one_lt_ncard_iff (Set.toFinite B)).mp (by omega)
      let Lsub : Projectivization.Subspace K V := Projectivization.joinLine a b
      have hL_dim : Module.finrank K Lsub.submodule = 2 :=
        Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr hab
      have hL_sub : (Lsub : Set (ℙ K V)) ⊆ B := by
        intro r hrL
        by_contra hrB
        obtain ⟨H, hH_dim, hH_disj⟩ :=
          exists_hyperplane_through_avoiding_of_ncard_lt_same_proj hV3 hab hrL haB hbB hrB
            hcard.le
        obtain ⟨x, hxH, hxB⟩ := (Projectivization.isBlockingSet_iff.mp hB) H hH_dim
        exact Set.disjoint_left.mp hH_disj hxH hxB
      have hL_card : (Lsub : Set (ℙ K V)).ncard = Nat.card K + 1 := by
        rw [Projectivization.ncard_subspace_eq_qSum, hL_dim, qSum_two]
      exact ⟨⟨Lsub, hL_dim⟩, (Set.eq_of_subset_of_ncard_le hL_sub
        (by rw [hcard, hL_card]) (Set.toFinite B)).symm⟩
  · rintro ⟨L, rfl⟩
    rw [Projectivization.ncard_subspace_eq_qSum, L.finrank_eq_two, qSum_two]

end BoseBurtonEquality

/-! ### Section 2: Assmus–Key Theorem and Full Embeddings
-/

section AssmusKeyAndEmbeddings

open scoped LinearAlgebra.Projectivization

private lemma lineIndicator_dotProduct_setIndicator {F P L : Type*} [CommSemiring F] [Fintype P]
    [Membership P L] (l : L) (S : Set P) :
    lineIndicator F P l ⬝ᵥ setIndicator F S =
      (({p : P | p ∈ l} ∩ S).ncard : F) := by
  classical
  let fs : Finset P := Finset.univ.filter fun p : P ↦ p ∈ l ∧ p ∈ S
  have hfs_coe : (fs : Set P) = {p : P | p ∈ l} ∩ S := by
    ext p; simp [fs]
  have hterm : ∀ p : P, lineIndicator F P l p * setIndicator F S p =
      if p ∈ fs then (1 : F) else 0 := fun p ↦ by
    by_cases hpl : p ∈ l <;> by_cases hpS : p ∈ S
    · have hpfs : p ∈ fs := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpl, hpS⟩
      rw [lineIndicator_apply_of_mem hpl, setIndicator_apply_of_mem hpS, mul_one]
      exact (ite_eq_left_iff.mpr fun hnot ↦ (hnot hpfs).elim).symm
    · have hpfs : p ∉ fs := fun h ↦ hpS (Finset.mem_filter.mp h).2.2
      rw [lineIndicator_apply_of_mem hpl, setIndicator_apply_of_notMem hpS, mul_zero]
      exact (ite_eq_right_iff.mpr fun h ↦ (hpfs h).elim).symm
    · have hpfs : p ∉ fs := fun h ↦ hpl (Finset.mem_filter.mp h).2.1
      rw [lineIndicator_apply_of_notMem hpl, setIndicator_apply_of_mem hpS, zero_mul]
      exact (ite_eq_right_iff.mpr fun h ↦ (hpfs h).elim).symm
    · have hpfs : p ∉ fs := fun h ↦ hpl (Finset.mem_filter.mp h).2.1
      rw [lineIndicator_apply_of_notMem hpl, setIndicator_apply_of_notMem hpS, zero_mul]
      exact (ite_eq_right_iff.mpr fun h ↦ (hpfs h).elim).symm
  rw [dotProduct]
  simp_rw [hterm]
  rw [Finset.sum_boole]
  have hfs_eq : (fs.card : F) = ({p : P | p ∈ l} ∩ S).ncard := by
    rw [← Set.ncard_coe_finset, hfs_coe]
  simpa using hfs_eq

private lemma lineIndicator_dotProduct_lineIndicator {F P L : Type*} [CommSemiring F] [Fintype P]
    [Membership P L] (l₁ l₂ : L) :
    lineIndicator F P l₁ ⬝ᵥ lineIndicator F P l₂ =
      (({p : P | p ∈ l₁} ∩ {p : P | p ∈ l₂}).ncard : F) := by
  classical
  rw [lineIndicator_def l₂]
  exact lineIndicator_dotProduct_setIndicator l₁ {p : P | p ∈ l₂}

private lemma polygonCode_dotProduct_eq_smul_of_unit {F P L : Type*} [CommRing F] [Fintype P]
    [Membership P L] {c : P → F} (hc : c ∈ polygonCode F P L) :
    ∃ κ : F, ∀ f : P → F, (∀ l : L, lineIndicator F P l ⬝ᵥ f = 1) → c ⬝ᵥ f = κ := by
  rw [polygonCode_def] at hc
  induction hc using Submodule.span_induction with
  | mem _ hgen =>
    obtain ⟨l₀, rfl⟩ := hgen
    exact ⟨1, fun f hf ↦ hf l₀⟩
  | zero =>
    exact ⟨0, fun _ _ ↦ zero_dotProduct _⟩
  | add _ _ _ _ ih₁ ih₂ =>
    obtain ⟨κ₁, h₁⟩ := ih₁
    obtain ⟨κ₂, h₂⟩ := ih₂
    exact ⟨κ₁ + κ₂, fun f hf ↦ by rw [add_dotProduct, h₁ f hf, h₂ f hf]⟩
  | smul a _ _ ih =>
    obtain ⟨κ₁, h₁⟩ := ih
    exact ⟨a * κ₁, fun f hf ↦ by rw [smul_dotProduct, smul_eq_mul, h₁ f hf]⟩

private lemma dotProduct_setIndicator_singleton {F P : Type*} [CommSemiring F] [Fintype P]
    (c : P → F) {S : Set P} {x : P} (hinter : S ∩ Function.support c = {x}) :
    c ⬝ᵥ setIndicator F S = c x := by
  classical
  have hsum : ∀ p : P, p ≠ x → c p * setIndicator F S p = 0 := fun p hpx ↦ by
    by_cases hpS : p ∈ S
    · have hp_not : p ∉ Function.support c := fun hpc ↦ by
        have hmem : p ∈ S ∩ Function.support c := ⟨hpS, hpc⟩
        rw [hinter, Set.mem_singleton_iff] at hmem
        exact hpx hmem
      rw [Function.notMem_support.mp hp_not, zero_mul]
    · rw [setIndicator_apply_of_notMem hpS, mul_zero]
  rw [dotProduct, Finset.sum_eq_single x (fun p _ hpx ↦ hsum p hpx)
    (fun h ↦ (h (Finset.mem_univ x)).elim)]
  have hxS : x ∈ S := by
    have : x ∈ S ∩ Function.support c := hinter.symm ▸ Set.mem_singleton x
    exact this.1
  rw [setIndicator_apply_of_mem hxS, mul_one]

private lemma lineIndicator_ne_zero_of_nonempty {F P L : Type*} [Semiring F] [NeZero (1 : F)]
    [Membership P L] {l : L} {p : P} (hp : p ∈ l) : lineIndicator F P l ≠ 0 := fun h ↦ by
  have := congrFun h p
  rw [lineIndicator_apply_of_mem hp, Pi.zero_apply] at this
  exact one_ne_zero this

private lemma hammingNorm_lineIndicator {F P L : Type*} [Membership P L] [Fintype P] [Zero F]
    [One F] [NeZero (1 : F)] [DecidableEq F] (l : L) :
    hammingNorm (lineIndicator F P l) = {p : P | p ∈ l}.ncard := by
  rw [← ncard_support_eq_hammingNorm, support_lineIndicator]

private lemma eq_smul_lineIndicator_of_support_eq {F P L : Type*} [Field F] [Fintype P]
    [Membership P L] [DecidableEq F] {c : P → F} {l : L} {a : P} (ha : a ∈ l)
    (hc : c ∈ polygonCode F P L) (hsup : Function.support c = {p : P | p ∈ l})
    (hmin : ∀ d ∈ polygonCode F P L, d ≠ 0 → {p : P | p ∈ l}.ncard ≤ hammingNorm d) :
    ∃ (lam : F), lam ≠ 0 ∧ c = lam • lineIndicator F P l := by
  classical
  let lam : F := c a
  have hlam : lam ≠ 0 := by
    rw [← Function.mem_support, hsup]
    exact ha
  refine ⟨lam, hlam, ?_⟩
  let d : P → F := c - lam • lineIndicator F P l
  have hline_mem : lineIndicator F P l ∈ polygonCode F P L := lineIndicator_mem_polygonCode l
  have hd_mem : d ∈ polygonCode F P L :=
    (polygonCode F P L).sub_mem hc ((polygonCode F P L).smul_mem lam hline_mem)
  have hd_sub : Function.support d ⊆ {p : P | p ∈ l} \ {a} := by
    intro p hp
    rw [Function.mem_support] at hp
    change c p - lam * lineIndicator F P l p ≠ 0 at hp
    rw [sub_ne_zero] at hp
    have hpc : c p ≠ 0 := by
      intro hc0
      have hpl : p ∉ l := fun hmem ↦ by
        have hp_sup : p ∈ Function.support c := hsup.symm ▸ hmem
        exact hp_sup hc0
      rw [hc0, lineIndicator_apply_of_notMem hpl, mul_zero] at hp
      exact hp rfl
    have hpl : p ∈ l := by
      have hp_sup : p ∈ Function.support c := Function.mem_support.mpr hpc
      rwa [hsup] at hp_sup
    refine ⟨hpl, fun hpa ↦ ?_⟩
    subst hpa
    rw [lineIndicator_apply_of_mem ha, mul_one] at hp
    exact hp rfl
  have hd_zero : d = 0 := by
    by_contra hd0
    have hge := hmin d hd_mem hd0
    have hlt : ({p : P | p ∈ l} \ {a}).ncard < {p : P | p ∈ l}.ncard := by
      rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr ha), Set.ncard_singleton]
      have hpos : 0 < {p : P | p ∈ l}.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨a, ha⟩
      omega
    have hle : hammingNorm d ≤ ({p : P | p ∈ l} \ {a}).ncard := by
      rw [← ncard_support_eq_hammingNorm]
      exact Set.ncard_le_ncard hd_sub (Set.toFinite _)
    omega
  exact sub_eq_zero.mp hd_zero

private lemma projectiveLine_dotProduct_hyperplane_eq_one {K V : Type*} [Field K] [Finite K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype (ℙ K V)]
    (p : ℕ) (hq_mod : (Nat.card K : ZMod p) = 0)
    (L : ProjectiveLine K V) (H : Projectivization.Subspace K V)
    (hH : Module.finrank K H.submodule = Module.finrank K V - 1) :
    lineIndicator (ZMod p) (ℙ K V) L ⬝ᵥ setIndicator (ZMod p) (H : Set (ℙ K V)) = 1 := by
  classical
  rw [lineIndicator_dotProduct_setIndicator]
  have hL_set : {pt : ℙ K V | pt ∈ L} = (L.val : Set (ℙ K V)) := rfl
  rw [hL_set]
  by_cases hsub : L.val ≤ H
  · have hinter : (L.val : Set (ℙ K V)) ∩ (H : Set (ℙ K V)) = (L.val : Set (ℙ K V)) :=
      Set.inter_eq_left.mpr hsub
    rw [hinter, Projectivization.ncard_subspace_eq_qSum, L.finrank_eq_two, qSum_two,
      Nat.cast_add, hq_mod, zero_add, Nat.cast_one]
  · have hL2 := L.finrank_eq_two
    have hinf_lt : Module.finrank K (L.val ⊓ H).submodule < 2 := by
      have hinf_le_L : L.val ⊓ H ≤ L.val := fun _ h ↦ h.1
      have hinf_le_H : L.val ⊓ H ≤ H := fun _ h ↦ h.2
      have hle : (L.val ⊓ H).submodule ≤ L.val.submodule :=
        Projectivization.Subspace.submodule.monotone hinf_le_L
      have hlt : (L.val ⊓ H).submodule < L.val.submodule := lt_of_le_of_ne hle fun heq ↦ by
        apply hsub
        have hinf_eq : L.val ⊓ H = L.val := Projectivization.Subspace.submodule.injective heq
        exact hinf_eq ▸ hinf_le_H
      have := Submodule.finrank_lt_finrank_of_lt hlt
      omega
    have hV2 : 2 ≤ Module.finrank K V := by
      rw [← hL2]; exact Submodule.finrank_le _
    have hne_inter : ((L.val : Set (ℙ K V)) ∩ (H : Set (ℙ K V))).Nonempty :=
      Projectivization.Subspace.nonempty_inter_of_finrank_lt_add (by omega)
    have hinf_pos : 0 < Module.finrank K (L.val ⊓ H).submodule := by
      obtain ⟨pt, hptL, hptH⟩ := hne_inter
      have hmem : pt ∈ L.val ⊓ H := Projectivization.Subspace.mem_inf_iff.mpr ⟨hptL, hptH⟩
      have hle : pt.submodule ≤ (L.val ⊓ H).submodule := by
        induction pt using Projectivization.ind with | h v hv =>
        rw [Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
        exact (Projectivization.Subspace.mem_submodule_iff (L.val ⊓ H) hv).mpr hmem
      have hfr := Submodule.finrank_mono hle
      rw [pt.finrank_submodule] at hfr
      omega
    have hinf_eq1 : Module.finrank K (L.val ⊓ H).submodule = 1 := by omega
    rw [← Projectivization.Subspace.coe_inf, Projectivization.ncard_subspace_eq_qSum,
      hinf_eq1, Projectivization.qSum_one, Nat.cast_one]

private lemma exists_projectiveLine {K V : Type*} [Field K] [Finite K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (hV : 2 ≤ Module.finrank K V) :
    Nonempty (ProjectiveLine K V) := by
  have hfin_V : Finite V := Module.finite_of_finite K
  have hfin_PV : Finite (ℙ K V) := inferInstance
  have hcard : 1 < (Set.univ : Set (ℙ K V)).ncard := by
    rw [Projectivization.ncard_univ_eq_qSum]
    have hq1 : 1 < Nat.card K := Finite.one_lt_card
    have hle : Projectivization.qSum (Nat.card K) 2 ≤
        Projectivization.qSum (Nat.card K) (Module.finrank K V) :=
      (Projectivization.qSum_strictMono (by omega)).monotone hV
    rw [qSum_two] at hle
    omega
  obtain ⟨a, b, _, _, hab⟩ := (Set.one_lt_ncard_iff (Set.toFinite _)).mp hcard
  exact ⟨⟨Projectivization.joinLine a b,
    Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr hab⟩⟩

private lemma plane_kappa_ne_zero {P L : Type*} [Membership P L] [Fintype P]
    [ProjectivePlane P L] {p : ℕ} {c : P → ZMod p} (hc0 : c ≠ 0) {κ : ZMod p}
    (hcl : ∀ l : L, c ⬝ᵥ lineIndicator (ZMod p) P l = κ)
    (hline_through_card : ∀ x : P, {l : L | x ∈ l}.ncard = ProjectivePlane.order P L + 1)
    (hle : hammingNorm c ≤ ProjectivePlane.order P L + 1) : κ ≠ 0 := by
  classical
  intro hκ0
  obtain ⟨x, hcx⟩ : ∃ x : P, c x ≠ 0 := by
    by_contra h; push Not at h; exact hc0 (funext h)
  let ℓx := {l : L | x ∈ l}
  have hex_other : ∀ l ∈ ℓx, ∃ y : P, y ∈ l ∧ y ≠ x ∧ y ∈ Function.support c := by
    intro l hxl
    by_contra hnone; push Not at hnone
    have hinter : {pt : P | pt ∈ l} ∩ Function.support c = {x} := by
      ext y
      refine ⟨fun ⟨hyl, hyc⟩ ↦ ?_, fun hy ↦ ?_⟩
      · by_contra hyx
        exact hnone y hyl hyx hyc
      · rw [Set.mem_singleton_iff.mp hy]
        exact ⟨hxl, hcx⟩
    have hdot := dotProduct_setIndicator_singleton c hinter
    rw [← lineIndicator_def l, hcl l, hκ0] at hdot
    exact hcx hdot.symm
  let f : ↥ℓx → P := fun l ↦ Classical.choose (hex_other l.1 l.2)
  have hf_spec : ∀ l : ↥ℓx, f l ∈ l.1 ∧ f l ≠ x ∧ f l ∈ Function.support c := fun l ↦
    Classical.choose_spec (hex_other l.1 l.2)
  have hf_inj : Function.Injective f := by
    intro l₁ l₂ heq
    by_contra hne
    have hlne : l₁.1 ≠ l₂.1 := fun h ↦ hne (Subtype.ext h)
    have h1 := (hf_spec l₁).1
    have h2 : f l₁ ∈ l₂.1 := heq ▸ (hf_spec l₂).1
    have hp_eq := (Nondegenerate.eq_or_eq (P := P) (L := L) l₁.2 h1 l₂.2 h2).resolve_right hlne
    exact (hf_spec l₁).2.1 hp_eq.symm
  have hcard_range : (Set.range f).ncard = ProjectivePlane.order P L + 1 := by
    rw [Set.ncard_range_of_injective hf_inj, Nat.card_coe_set_eq, hline_through_card x]
  have hle_sdiff : ProjectivePlane.order P L + 1 ≤ (Function.support c \ {x}).ncard := by
    rw [← hcard_range]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro _ ⟨l, rfl⟩
    exact ⟨(hf_spec l).2.2, (hf_spec l).2.1⟩
  rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr (Function.mem_support.mpr hcx)),
    Set.ncard_singleton, ncard_support_eq_hammingNorm] at hle_sdiff
  have hpos : 1 ≤ hammingNorm c := Nat.succ_le_of_lt (hammingNorm_pos_iff.mpr hc0)
  omega

private lemma plane_secant_line_subset_support {P L : Type*} [Membership P L]
    [Fintype P] [Finite L] [ProjectivePlane P L] {p : ℕ} {c : P → ZMod p}
    (hblock : ∀ l : L, ∃ pt ∈ l, pt ∈ Function.support c)
    (hline_through_card : ∀ x : P, {l : L | x ∈ l}.ncard = ProjectivePlane.order P L + 1)
    {a b : P} (ha : a ∈ Function.support c) (hb : b ∈ Function.support c) (hab : a ≠ b)
    (hle : hammingNorm c ≤ ProjectivePlane.order P L + 1) :
    {pt : P | pt ∈ HasLines.mkLine (L := L) hab} ⊆ Function.support c := by
  classical
  let l₀ := HasLines.mkLine (L := L) hab
  have hal₀ : a ∈ l₀ := (HasLines.mkLine_ax hab).1
  have hbl₀ : b ∈ l₀ := (HasLines.mkLine_ax hab).2
  by_contra hl_not
  rw [Set.not_subset] at hl_not
  obtain ⟨r, hrl₀, hr_not⟩ := hl_not
  let ℓr := {m : L | r ∈ m ∧ m ≠ l₀}
  have hℓr_card : ℓr.ncard = ProjectivePlane.order P L := by
    have heq : ℓr = {m : L | r ∈ m} \ {l₀} := rfl
    have htot : {m : L | r ∈ m}.ncard = ProjectivePlane.order P L + 1 := hline_through_card r
    have hsub_rl : ({l₀} : Set L) ⊆ {m : L | r ∈ m} := Set.singleton_subset_iff.mpr hrl₀
    rw [heq, Set.ncard_sdiff hsub_rl, Set.ncard_singleton, htot]
    omega
  let f : ↥ℓr → P := fun m ↦ Classical.choose (hblock m.1)
  have hf_spec : ∀ m : ↥ℓr, f m ∈ m.1 ∧ f m ∈ Function.support c := fun m ↦
    Classical.choose_spec (hblock m.1)
  have hf_not_l₀ : ∀ m : ↥ℓr, f m ∉ l₀ := fun m hfml₀ ↦ by
    have hfr : f m ≠ r := fun h ↦ hr_not (h ▸ (hf_spec m).2)
    exact m.2.2 ((Nondegenerate.eq_or_eq (P := P) (L := L)
      (hf_spec m).1 m.2.1 hfml₀ hrl₀).resolve_left hfr)
  have hf_inj : Function.Injective f := by
    intro m₁ m₂ heq
    by_contra hne
    have hlne : m₁.1 ≠ m₂.1 := fun h ↦ hne (Subtype.ext h)
    have hfr : f m₁ ≠ r := fun h ↦ hr_not (h ▸ (hf_spec m₁).2)
    have h2 : f m₁ ∈ m₂.1 := heq ▸ (hf_spec m₂).1
    exact hfr ((Nondegenerate.eq_or_eq (P := P) (L := L)
      (hf_spec m₁).1 m₁.2.1 h2 m₂.2.1).resolve_right hlne)
  have hcard1 : ProjectivePlane.order P L ≤ (Function.support c \ {pt : P | pt ∈ l₀}).ncard := by
    have hrg : (Set.range f).ncard = ProjectivePlane.order P L := by
      rw [Set.ncard_range_of_injective hf_inj, Nat.card_coe_set_eq, hℓr_card]
    rw [← hrg]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro _ ⟨m, rfl⟩
    exact ⟨(hf_spec m).2, hf_not_l₀ m⟩
  have hcard2 : 2 ≤ (Function.support c ∩ {pt : P | pt ∈ l₀}).ncard := by
    rw [← Set.ncard_pair hab]
    exact Set.ncard_le_ncard (Set.pair_subset ⟨ha, hal₀⟩ ⟨hb, hbl₀⟩) (Set.toFinite _)
  have hdisj : Disjoint (Function.support c \ {pt : P | pt ∈ l₀})
      (Function.support c ∩ {pt : P | pt ∈ l₀}) :=
    Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₁.2 hx₂.2
  have hpart := Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
  rw [Set.sdiff_union_inter, ncard_support_eq_hammingNorm] at hpart
  omega

/-- **Assmus–Key Theorem for Projective Planes (`\label{AK}`, `main.tex` lines 245–247)**:
Let `(P, L)` be a finite projective plane of order `q = ProjectivePlane.order P L` and `p` a prime
dividing `q`. Then the `𝔽_p`-code `polygonCode (ZMod p) P L` has minimum distance `q + 1`, and
every minimum-weight codeword is a nonzero scalar multiple of a line incidence vector. -/
theorem assmusKey_projectivePlane {P L : Type*} [Membership P L] [Fintype P] [Finite L]
    [ProjectivePlane P L] (p : ℕ) [Fact p.Prime]
    (hpq : p ∣ ProjectivePlane.order P L) :
    let q := ProjectivePlane.order P L
    (polygonCode (ZMod p) P L : Set (P → ZMod p)).hammingMinDist = q + 1 ∧
      ∀ c ∈ polygonCode (ZMod p) P L, hammingNorm c = q + 1 →
        ∃ (lam : ZMod p) (l : L), lam ≠ 0 ∧ c = lam • lineIndicator (ZMod p) P l := by
  classical
  dsimp only
  set q := ProjectivePlane.order P L
  have hq_gt : 1 < q := ProjectivePlane.one_lt_order (P := P) L
  have hq_mod : (q : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff q p).mpr hpq
  have hline_card : ∀ l : L, {pt : P | pt ∈ l}.ncard = q + 1 := fun l ↦ by
    rw [← Nat.card_coe_set_eq]
    exact ProjectivePlane.pointCount_eq P l
  have hline_through_card : ∀ x : P, {l : L | x ∈ l}.ncard = q + 1 := fun x ↦ by
    rw [← Nat.card_coe_set_eq]
    exact ProjectivePlane.lineCount_eq L x
  have hdot_one : ∀ l₁ l₂ : L,
      lineIndicator (ZMod p) P l₁ ⬝ᵥ lineIndicator (ZMod p) P l₂ = 1 := by
    intro l₁ l₂
    rw [lineIndicator_dotProduct_lineIndicator]
    by_cases hl : l₁ = l₂
    · subst hl
      rw [Set.inter_self, hline_card l₁, Nat.cast_add, hq_mod, zero_add, Nat.cast_one]
    · obtain ⟨pt, hpt, huniq⟩ := HasPoints.existsUnique_point (P := P) (L := L) l₁ l₂ hl
      have hinter : {x : P | x ∈ l₁} ∩ {x : P | x ∈ l₂} = {pt} := by
        ext x; exact ⟨fun hx ↦ huniq x hx, fun hx ↦ hx ▸ hpt⟩
      rw [hinter, Set.ncard_singleton, Nat.cast_one]
  have hge_all : ∀ c ∈ polygonCode (ZMod p) P L, c ≠ 0 → q + 1 ≤ hammingNorm c := by
    intro c hc hc0
    obtain ⟨κ, hκ⟩ := polygonCode_dotProduct_eq_smul_of_unit hc
    have hcl : ∀ l : L, c ⬝ᵥ lineIndicator (ZMod p) P l = κ := fun l ↦
      hκ (lineIndicator (ZMod p) P l) (fun m ↦ hdot_one m l)
    by_contra hlt
    have hκ0 : κ ≠ 0 :=
      plane_kappa_ne_zero hc0 hcl hline_through_card (by omega)
    have hblock : ∀ l : L, ∃ pt ∈ l, pt ∈ Function.support c := by
      intro l
      by_contra hnone; push Not at hnone
      have h0 : c ⬝ᵥ lineIndicator (ZMod p) P l = 0 := by
        rw [dotProduct]
        refine Finset.sum_eq_zero fun pt _ ↦ ?_
        by_cases hpl : pt ∈ l
        · have hcp0 : c pt = 0 := by
            by_contra hne
            exact hnone pt hpl (Function.mem_support.mpr hne)
          rw [hcp0, zero_mul]
        · rw [lineIndicator_apply_of_notMem hpl, mul_zero]
      exact hκ0 ((hcl l).symm.trans h0)
    have htwo : ∃ a b : P, a ∈ Function.support c ∧ b ∈ Function.support c ∧ a ≠ b := by
      by_cases h1 : (Function.support c).ncard ≤ 1
      · obtain ⟨x, hx⟩ : ∃ x : P, x ∈ Function.support c := by
          by_contra h; push Not at h
          exact hc0 (funext fun y ↦ Classical.byContradiction fun hy ↦ h y hy)
        have hsup_eq : Function.support c = {x} :=
          Set.eq_singleton_iff_unique_mem.mpr ⟨hx, fun y hy ↦ by
            by_contra hyx
            have h2 : 2 ≤ (Function.support c).ncard := by
              rw [← Set.ncard_pair hyx]
              exact Set.ncard_le_ncard (Set.pair_subset hy hx) (Set.toFinite _)
            omega⟩
        obtain ⟨l, hxl⟩ := Nondegenerate.exists_line (P := P) (L := L) x
        obtain ⟨pt, hptl, hptc⟩ := hblock l
        rw [hsup_eq, Set.mem_singleton_iff] at hptc
        exact False.elim (hxl (hptc ▸ hptl))
      · exact (Set.one_lt_ncard_iff (Set.toFinite _)).mp (by omega)
    obtain ⟨a, b, ha, hb, hab⟩ := htwo
    have hl_sub := plane_secant_line_subset_support hblock hline_through_card ha hb hab
      (by omega)
    have hge : q + 1 ≤ hammingNorm c := by
      rw [← hline_card (HasLines.mkLine hab), ← ncard_support_eq_hammingNorm]
      exact Set.ncard_le_ncard hl_sub (Set.toFinite _)
    omega
  obtain ⟨_, p₂, _, _, l₀, _, _, _, _, hl₀_mem, -⟩ := @ProjectivePlane.exists_config P L _ _
  have hl₀_ne : lineIndicator (ZMod p) P l₀ ≠ 0 := lineIndicator_ne_zero_of_nonempty hl₀_mem
  have hcode_ne : polygonCode (ZMod p) P L ≠ ⊥ := fun hbot ↦ by
    have := lineIndicator_mem_polygonCode (F := ZMod p) (P := P) l₀
    rw [hbot, Submodule.mem_bot] at this
    exact hl₀_ne this
  have hmin : (polygonCode (ZMod p) P L : Set (P → ZMod p)).hammingMinDist = q + 1 := by
    refine le_antisymm ?_ ?_
    · have hle := Set.hammingMinDist_le_hammingNorm
        (polygonCode (ZMod p) P L).zero_mem (lineIndicator_mem_polygonCode l₀) hl₀_ne
      rwa [hammingNorm_lineIndicator, hline_card l₀] at hle
    · exact (Set.le_hammingMinDist_iff_hammingNorm
        (E := (polygonCode (ZMod p) P L).toAddSubgroup)
        (fun h ↦ hcode_ne (Submodule.ext fun x ↦ by simpa using SetLike.ext_iff.mp h x))).mpr
        hge_all
  refine ⟨hmin, fun c hc hwt ↦ ?_⟩
  obtain ⟨κ, hκ⟩ := polygonCode_dotProduct_eq_smul_of_unit hc
  have hcl : ∀ l : L, c ⬝ᵥ lineIndicator (ZMod p) P l = κ := fun l ↦
    hκ (lineIndicator (ZMod p) P l) (fun m ↦ hdot_one m l)
  have hc0 : c ≠ 0 := fun h0 ↦ by
    rw [h0, hammingNorm_zero] at hwt; omega
  have hκ0 : κ ≠ 0 := plane_kappa_ne_zero hc0 hcl hline_through_card hwt.le
  have hblock : ∀ l : L, ∃ pt ∈ l, pt ∈ Function.support c := by
    intro l
    by_contra hnone; push Not at hnone
    have h0 : c ⬝ᵥ lineIndicator (ZMod p) P l = 0 := by
      rw [dotProduct]
      refine Finset.sum_eq_zero fun pt _ ↦ ?_
      by_cases hpl : pt ∈ l
      · have hcp0 : c pt = 0 := by
          by_contra hne
          exact hnone pt hpl (Function.mem_support.mpr hne)
        rw [hcp0, zero_mul]
      · rw [lineIndicator_apply_of_notMem hpl, mul_zero]
    exact hκ0 ((hcl l).symm.trans h0)
  have htwo : ∃ a b : P, a ∈ Function.support c ∧ b ∈ Function.support c ∧ a ≠ b :=
    (Set.one_lt_ncard_iff (Set.toFinite _)).mp (by
      rw [ncard_support_eq_hammingNorm, hwt]; omega)
  obtain ⟨a, b, ha, hb, hab⟩ := htwo
  let l := HasLines.mkLine (L := L) hab
  have hal : a ∈ l := (HasLines.mkLine_ax hab).1
  have hl_sub := plane_secant_line_subset_support hblock hline_through_card ha hb hab hwt.le
  have hsup_eq : Function.support c = {pt : P | pt ∈ l} :=
    (Set.eq_of_subset_of_ncard_le hl_sub (by
      rw [ncard_support_eq_hammingNorm, hwt, hline_card l]) (Set.toFinite _)).symm
  obtain ⟨lam, hlam, hc_eq⟩ := eq_smul_lineIndicator_of_support_eq hal hc hsup_eq
    (fun d hd hd0 ↦ by rw [hline_card l]; exact hge_all d hd hd0)
  exact ⟨lam, l, hlam, hc_eq⟩

private lemma pg_kappa_ne_zero {K V : Type*} [Field K] [Finite K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (hV3 : 3 ≤ Module.finrank K V) [Fintype (ℙ K V)]
    {p : ℕ} {c : ℙ K V → ZMod p} (hc0 : c ≠ 0) {κ : ZMod p}
    (hκ_eq : ∀ H : Projectivization.Subspace K V,
      Module.finrank K H.submodule = Module.finrank K V - 1 →
      c ⬝ᵥ setIndicator (ZMod p) (H : Set (ℙ K V)) = κ)
    (hle : hammingNorm c ≤ Nat.card K + 1) : κ ≠ 0 := by
  classical
  intro hκ0
  obtain ⟨x, hcx⟩ : ∃ x : ℙ K V, c x ≠ 0 := by
    by_contra h; push Not at h; exact hc0 (funext h)
  let S : Set (ℙ K V) := Function.support c \ {x}
  have hS_lt : S.ncard < Nat.card K + 1 := by
    rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr (Function.mem_support.mpr hcx)),
      Set.ncard_singleton, ncard_support_eq_hammingNorm]
    have hpos : 1 ≤ hammingNorm c := Nat.succ_le_of_lt (hammingNorm_pos_iff.mpr hc0)
    omega
  obtain ⟨H, hH_dim, hxH, hH_disj⟩ := exists_hyperplane_avoiding_proj_of_ncard_lt
    hV3 x (fun h ↦ Set.notMem_of_mem_sdiff h rfl) hS_lt
  have hinter : (H : Set (ℙ K V)) ∩ Function.support c = {x} := by
    ext y
    refine ⟨fun ⟨hyH, hyc⟩ ↦ ?_, fun hy ↦ ?_⟩
    · rw [Set.mem_singleton_iff]
      by_contra hyx
      exact Set.disjoint_left.mp hH_disj hyH ⟨hyc, hyx⟩
    · rw [Set.mem_singleton_iff.mp hy]
      exact ⟨hxH, hcx⟩
  have hdot := dotProduct_setIndicator_singleton c hinter
  rw [hκ_eq H hH_dim, hκ0] at hdot
  exact hcx hdot.symm

private lemma pg_blocking_of_kappa_ne_zero {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Fintype (ℙ K V)] {p : ℕ} {c : ℙ K V → ZMod p}
    {κ : ZMod p} (hκ0 : κ ≠ 0)
    (hκ_eq : ∀ H : Projectivization.Subspace K V,
      Module.finrank K H.submodule = Module.finrank K V - 1 →
      c ⬝ᵥ setIndicator (ZMod p) (H : Set (ℙ K V)) = κ) :
    Projectivization.IsBlockingSet (Module.finrank K V - 1) (Function.support c) := by
  intro H hH
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hdot0 : c ⬝ᵥ setIndicator (ZMod p) (H : Set (ℙ K V)) = 0 := by
    rw [dotProduct]
    refine Finset.sum_eq_zero fun pt _ ↦ ?_
    by_cases hptH : pt ∈ (H : Set (ℙ K V))
    · have hpt_not : pt ∉ Function.support c := fun hptc ↦ by
        have hmem : pt ∈ (H : Set (ℙ K V)) ∩ Function.support c := ⟨hptH, hptc⟩
        rw [hempty] at hmem
        exact hmem
      rw [Function.notMem_support.mp hpt_not, zero_mul]
    · rw [setIndicator_apply_of_notMem hptH, mul_zero]
  exact hκ0 ((hκ_eq H hH).symm.trans hdot0)

/-- **Assmus–Key Theorem for Projective Spaces (`\label{AK}`, `main.tex` lines 245–247)**:
Let `K` be a finite field of characteristic `p` (`p ∣ Nat.card K`), `V` a finite-dimensional
`K`-vector space with `2 ≤ Module.finrank K V`, and `q = Nat.card K`. Then
`polygonCode (ZMod p) (ℙ K V) (ProjectiveLine K V)` has minimum distance `q + 1`, and every
minimum-weight codeword is a nonzero scalar multiple of a line incidence vector. -/
theorem assmusKey_projectiveSpace {K V : Type*} [Field K] [Finite K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (hV : 2 ≤ Module.finrank K V)
    (p : ℕ) [Fact p.Prime] (hpK : p ∣ Nat.card K)
    [Fintype (ℙ K V)] :
    let q := Nat.card K
    (polygonCode (ZMod p) (ℙ K V) (ProjectiveLine K V) :
        Set (ℙ K V → ZMod p)).hammingMinDist = q + 1 ∧
      ∀ c ∈ polygonCode (ZMod p) (ℙ K V) (ProjectiveLine K V), hammingNorm c = q + 1 →
        ∃ (lam : ZMod p) (L : ProjectiveLine K V), lam ≠ 0 ∧
          c = lam • lineIndicator (ZMod p) (ℙ K V) L := by
  classical
  dsimp only
  set q := Nat.card K
  have hq_gt : 1 < q := Finite.one_lt_card
  have hq_mod : (q : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff q p).mpr hpK
  have hline_card : ∀ L : ProjectiveLine K V, {pt : ℙ K V | pt ∈ L}.ncard = q + 1 := fun L ↦ by
    change (L.val : Set (ℙ K V)).ncard = q + 1
    rw [Projectivization.ncard_subspace_eq_qSum, L.finrank_eq_two, qSum_two]
  have hge_all : ∀ c ∈ polygonCode (ZMod p) (ℙ K V) (ProjectiveLine K V),
      c ≠ 0 → q + 1 ≤ hammingNorm c := by
    intro c hc hc0
    by_cases hdim2 : Module.finrank K V = 2
    · let Ltop : ProjectiveLine K V :=
        ⟨⊤, by rw [Projectivization.Subspace.submodule.map_top, finrank_top, hdim2]⟩
      have hL_eq : ∀ L : ProjectiveLine K V, L = Ltop := fun L ↦ by
        apply ProjectiveLine.ext
        apply Projectivization.Subspace.submodule.injective
        rw [Projectivization.Subspace.submodule.map_top]
        exact Submodule.eq_top_of_finrank_eq (L.finrank_eq_two.trans hdim2.symm)
      have hspan : c ∈ Submodule.span (ZMod p)
          ({lineIndicator (ZMod p) (ℙ K V) Ltop} : Set (ℙ K V → ZMod p)) := by
        rw [polygonCode_def] at hc
        have hrange : Set.range (lineIndicator (ZMod p) (ℙ K V) (L := ProjectiveLine K V)) =
            {lineIndicator (ZMod p) (ℙ K V) Ltop} := by
          ext f; constructor
          · rintro ⟨L, rfl⟩; rw [hL_eq L]; exact Set.mem_singleton _
          · intro hf; rw [Set.mem_singleton_iff.mp hf]; exact ⟨Ltop, rfl⟩
        rwa [hrange] at hc
      obtain ⟨lam, rfl⟩ := Submodule.mem_span_singleton.mp hspan
      have hlam : lam ≠ 0 := by
        rintro rfl; exact hc0 (zero_smul _ _)
      have hreg : ∀ pt : ℙ K V, IsSMulRegular (ZMod p) lam := fun _ ↦
        mul_right_injective₀ hlam
      rw [hammingNorm_smul hreg, hammingNorm_lineIndicator, hline_card Ltop]
    · have hV3 : 3 ≤ Module.finrank K V := by omega
      obtain ⟨κ, hκ⟩ := polygonCode_dotProduct_eq_smul_of_unit hc
      have hκ_eq : ∀ H : Projectivization.Subspace K V,
          Module.finrank K H.submodule = Module.finrank K V - 1 →
          c ⬝ᵥ setIndicator (ZMod p) (H : Set (ℙ K V)) = κ := fun H hH ↦
        hκ (setIndicator (ZMod p) (H : Set (ℙ K V)))
          (fun L ↦ projectiveLine_dotProduct_hyperplane_eq_one p hq_mod L H hH)
      by_contra hlt
      have hκ0 : κ ≠ 0 := pg_kappa_ne_zero hV3 hc0 hκ_eq (by omega)
      have hblock := pg_blocking_of_kappa_ne_zero hκ0 hκ_eq
      have hbb := (boseBurton_equality_iff hV hblock).1
      rw [ncard_support_eq_hammingNorm] at hbb
      omega
  obtain ⟨L₀⟩ := exists_projectiveLine hV
  have hL₀_pt : ∃ x : ℙ K V, x ∈ L₀ := by
    have hpos : 0 < ({pt : ℙ K V | pt ∈ L₀}).ncard := by
      rw [hline_card L₀]; omega
    exact (Set.ncard_pos (Set.toFinite _)).mp hpos
  obtain ⟨x₀, hx₀⟩ := hL₀_pt
  have hL₀_ne : lineIndicator (ZMod p) (ℙ K V) L₀ ≠ 0 :=
    lineIndicator_ne_zero_of_nonempty hx₀
  have hcode_ne : polygonCode (ZMod p) (ℙ K V) (ProjectiveLine K V) ≠ ⊥ := fun hbot ↦ by
    have := lineIndicator_mem_polygonCode (F := ZMod p) (P := ℙ K V) L₀
    rw [hbot, Submodule.mem_bot] at this
    exact hL₀_ne this
  have hmin :
      (polygonCode (ZMod p) (ℙ K V) (ProjectiveLine K V) :
        Set (ℙ K V → ZMod p)).hammingMinDist = q + 1 := by
    refine le_antisymm ?_ ?_
    · have hle := Set.hammingMinDist_le_hammingNorm
        (polygonCode (ZMod p) (ℙ K V) (ProjectiveLine K V)).zero_mem
        (lineIndicator_mem_polygonCode L₀) hL₀_ne
      rwa [hammingNorm_lineIndicator, hline_card L₀] at hle
    · exact (Set.le_hammingMinDist_iff_hammingNorm
        (E := (polygonCode (ZMod p) (ℙ K V) (ProjectiveLine K V)).toAddSubgroup)
        (fun h ↦ hcode_ne (Submodule.ext fun x ↦ by simpa using SetLike.ext_iff.mp h x))).mpr
        hge_all
  refine ⟨hmin, fun c hc hwt ↦ ?_⟩
  by_cases hdim2 : Module.finrank K V = 2
  · let Ltop : ProjectiveLine K V :=
      ⟨⊤, by rw [Projectivization.Subspace.submodule.map_top, finrank_top, hdim2]⟩
    have hL_eq : ∀ L : ProjectiveLine K V, L = Ltop := fun L ↦ by
      apply ProjectiveLine.ext
      apply Projectivization.Subspace.submodule.injective
      rw [Projectivization.Subspace.submodule.map_top]
      exact Submodule.eq_top_of_finrank_eq (L.finrank_eq_two.trans hdim2.symm)
    have hspan : c ∈ Submodule.span (ZMod p)
        ({lineIndicator (ZMod p) (ℙ K V) Ltop} : Set (ℙ K V → ZMod p)) := by
      rw [polygonCode_def] at hc
      have hrange : Set.range (lineIndicator (ZMod p) (ℙ K V) (L := ProjectiveLine K V)) =
          {lineIndicator (ZMod p) (ℙ K V) Ltop} := by
        ext f; constructor
        · rintro ⟨L, rfl⟩; rw [hL_eq L]; exact Set.mem_singleton _
        · intro hf; rw [Set.mem_singleton_iff.mp hf]; exact ⟨Ltop, rfl⟩
      rwa [hrange] at hc
    obtain ⟨lam, rfl⟩ := Submodule.mem_span_singleton.mp hspan
    have hlam : lam ≠ 0 := by
      rintro rfl
      rw [zero_smul, hammingNorm_zero] at hwt
      omega
    exact ⟨lam, Ltop, hlam, rfl⟩
  · have hV3 : 3 ≤ Module.finrank K V := by omega
    obtain ⟨κ, hκ⟩ := polygonCode_dotProduct_eq_smul_of_unit hc
    have hκ_eq : ∀ H : Projectivization.Subspace K V,
        Module.finrank K H.submodule = Module.finrank K V - 1 →
        c ⬝ᵥ setIndicator (ZMod p) (H : Set (ℙ K V)) = κ := fun H hH ↦
      hκ (setIndicator (ZMod p) (H : Set (ℙ K V)))
        (fun L ↦ projectiveLine_dotProduct_hyperplane_eq_one p hq_mod L H hH)
    have hc0 : c ≠ 0 := fun h0 ↦ by rw [h0, hammingNorm_zero] at hwt; omega
    have hκ0 : κ ≠ 0 := pg_kappa_ne_zero hV3 hc0 hκ_eq hwt.le
    have hblock := pg_blocking_of_kappa_ne_zero hκ0 hκ_eq
    have hcard_c : (Function.support c).ncard = q + 1 := by
      rw [ncard_support_eq_hammingNorm, hwt]
    obtain ⟨L, hL_eq⟩ := (boseBurton_equality_iff hV hblock).2.mp hcard_c
    have hL_pt : ∃ x : ℙ K V, x ∈ L := by
      have hpos : 0 < ({pt : ℙ K V | pt ∈ L}).ncard := by rw [hline_card L]; omega
      exact (Set.ncard_pos (Set.toFinite _)).mp hpos
    obtain ⟨a, haL⟩ := hL_pt
    obtain ⟨lam, hlam, hc_eq⟩ := eq_smul_lineIndicator_of_support_eq haL hc hL_eq
      (fun d hd hd0 ↦ by rw [hline_card L]; exact hge_all d hd hd0)
    exact ⟨lam, L, hlam, hc_eq⟩

/-- **Corollary `\label{cor:embedded}` (`main.tex` lines 257–259)**:
Let `(P, L)` be a finite weak generalised `n`-gon fully embedded into `PG(k, q) = ℙ K V` over a
finite field `K` (`q = Nat.card K`, `2 ≤ Module.finrank K V`, `p ∣ q` for prime `p`). Then the
`𝔽_p`-code `polygonCode (ZMod p) P L` has minimum distance `q + 1`. -/
theorem minDist_polygonCode_of_fullEmbedding {P L : Type*} [Membership P L] [Fintype P]
    {n : ℕ} [hW : IsWeakGeneralizedPolygon P L n]
    {K V : Type*} [Field K] [Finite K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (hV : 2 ≤ Module.finrank K V) (p : ℕ) [Fact p.Prime] (hpK : p ∣ Nat.card K)
    (emb : FullEmbedding P L (ℙ K V) (ProjectiveLine K V)) :
    (polygonCode (ZMod p) P L : Set (P → ZMod p)).hammingMinDist = Nat.card K + 1 := by
  classical
  have hfin_V : Finite V := Module.finite_of_finite K
  have hfin_PV : Finite (ℙ K V) := inferInstance
  cases nonempty_fintype (ℙ K V)
  let extFun : (P → ZMod p) → (ℙ K V → ZMod p) := fun f ↦
    Function.extend emb.pointMap f (0 : ℙ K V → ZMod p)
  have hext_at : ∀ (f : P → ZMod p) (a : P), extFun f (emb.pointMap a) = f a := fun f a ↦
    emb.pointMap.injective.extend_apply f (0 : ℙ K V → ZMod p) a
  have hext_not_range : ∀ (f : P → ZMod p) {pt : ℙ K V},
      pt ∉ Set.range emb.pointMap → extFun f pt = 0 := fun f _ hpt ↦
    Function.extend_apply' f (0 : ℙ K V → ZMod p) _ hpt
  let extMap : (P → ZMod p) →ₗ[ZMod p] (ℙ K V → ZMod p) :=
    { toFun := extFun
      map_add' := fun f g ↦ by
        ext pt
        by_cases h : ∃ a : P, emb.pointMap a = pt
        · obtain ⟨a, rfl⟩ := h
          simp only [Pi.add_apply, hext_at]
        · have hnot : pt ∉ Set.range emb.pointMap := h
          simp only [Pi.add_apply, hext_not_range _ hnot, add_zero]
      map_smul' := fun r f ↦ by
        ext pt
        by_cases h : ∃ a : P, emb.pointMap a = pt
        · obtain ⟨a, rfl⟩ := h
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, hext_at]
        · have hnot : pt ∉ Set.range emb.pointMap := h
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, hext_not_range _ hnot,
            mul_zero] }
  have hext_inj : Function.Injective extMap := fun f g hfg ↦ by
    ext a
    have ha := congrFun hfg (emb.pointMap a)
    change extFun f (emb.pointMap a) = extFun g (emb.pointMap a) at ha
    rwa [hext_at f a, hext_at g a] at ha
  have hext_line : ∀ l : L,
      extMap (lineIndicator (ZMod p) P l) =
        lineIndicator (ZMod p) (ℙ K V) (emb.lineMap l) := by
    intro l
    ext pt
    change extFun (lineIndicator (ZMod p) P l) pt = _
    by_cases h : ∃ a : P, emb.pointMap a = pt
    · obtain ⟨a, rfl⟩ := h
      rw [hext_at]
      by_cases hal : a ∈ l
      · rw [lineIndicator_apply_of_mem hal, lineIndicator_apply_of_mem (emb.mem_iff.mpr hal)]
      · have hnot : emb.pointMap a ∉ emb.lineMap l := fun hmem ↦ hal (emb.mem_iff.mp hmem)
        rw [lineIndicator_apply_of_notMem hal, lineIndicator_apply_of_notMem hnot]
    · have hnot_range : pt ∉ Set.range emb.pointMap := h
      have hptl : pt ∉ emb.lineMap l := fun hmem ↦ h (emb.full hmem)
      rw [hext_not_range _ hnot_range, lineIndicator_apply_of_notMem hptl]
  have hext_code : ∀ c ∈ polygonCode (ZMod p) P L,
      extMap c ∈ polygonCode (ZMod p) (ℙ K V) (ProjectiveLine K V) := by
    intro c hc
    rw [polygonCode_def] at hc
    induction hc using Submodule.span_induction with
    | mem _ hgen =>
      obtain ⟨l, rfl⟩ := hgen
      rw [hext_line l]
      exact lineIndicator_mem_polygonCode _
    | zero =>
      rw [map_zero]
      exact (polygonCode (ZMod p) (ℙ K V) (ProjectiveLine K V)).zero_mem
    | add _ _ _ _ ih₁ ih₂ =>
      rw [map_add]
      exact (polygonCode (ZMod p) (ℙ K V) (ProjectiveLine K V)).add_mem ih₁ ih₂
    | smul r _ _ ih =>
      rw [map_smul]
      exact (polygonCode (ZMod p) (ℙ K V) (ProjectiveLine K V)).smul_mem r ih
  have hext_norm : ∀ f : P → ZMod p, hammingNorm (extMap f) = hammingNorm f := by
    intro f
    have hsup : Function.support (extMap f) = emb.pointMap '' Function.support f := by
      ext pt
      simp only [Function.mem_support, Set.mem_image]
      constructor
      · intro hne
        by_cases h : ∃ a : P, emb.pointMap a = pt
        · obtain ⟨a, rfl⟩ := h
          change extFun f (emb.pointMap a) ≠ 0 at hne
          rw [hext_at] at hne
          exact ⟨a, hne, rfl⟩
        · have hnot_range : pt ∉ Set.range emb.pointMap := h
          change extFun f pt ≠ 0 at hne
          rw [hext_not_range _ hnot_range] at hne
          exact (hne rfl).elim
      · rintro ⟨a, ha, rfl⟩
        change extFun f (emb.pointMap a) ≠ 0
        rw [hext_at]
        exact ha
    rw [← ncard_support_eq_hammingNorm, ← ncard_support_eq_hammingNorm, hsup,
      Set.ncard_image_of_injective _ emb.pointMap.injective]
  have hline_card : ∀ l : L, {a : P | a ∈ l}.ncard = Nat.card K + 1 := fun l ↦ by
    have himg : emb.pointMap '' {a : P | a ∈ l} = {pt : ℙ K V | pt ∈ emb.lineMap l} := by
      ext pt; constructor
      · rintro ⟨a, hal, rfl⟩; exact emb.mem_iff.mpr hal
      · intro hpt; obtain ⟨a, rfl⟩ := emb.full hpt; exact ⟨a, emb.mem_iff.mp hpt, rfl⟩
    rw [← Set.ncard_image_of_injective _ emb.pointMap.injective, himg]
    change ((emb.lineMap l).val : Set (ℙ K V)).ncard = Nat.card K + 1
    rw [Projectivization.ncard_subspace_eq_qSum, (emb.lineMap l).finrank_eq_two, qSum_two]
  obtain ⟨l₀⟩ := hW.nonempty_lines
  obtain ⟨p₀, _, hp₀l₀, -⟩ := hW.two_le_pointsOn l₀
  have hl₀_ne : lineIndicator (ZMod p) P l₀ ≠ 0 := lineIndicator_ne_zero_of_nonempty hp₀l₀
  have hcode_ne : polygonCode (ZMod p) P L ≠ ⊥ := fun hbot ↦ by
    have := lineIndicator_mem_polygonCode (F := ZMod p) (P := P) l₀
    rw [hbot, Submodule.mem_bot] at this
    exact hl₀_ne this
  have hmin_amb := (assmusKey_projectiveSpace hV p hpK).1
  refine le_antisymm ?_ ?_
  · have hle := Set.hammingMinDist_le_hammingNorm
      (polygonCode (ZMod p) P L).zero_mem (lineIndicator_mem_polygonCode l₀) hl₀_ne
    rwa [hammingNorm_lineIndicator, hline_card l₀] at hle
  · refine (Set.le_hammingMinDist_iff_hammingNorm
        (E := (polygonCode (ZMod p) P L).toAddSubgroup)
        (fun h ↦ hcode_ne (Submodule.ext fun x ↦ by simpa using SetLike.ext_iff.mp h x))).mpr
        fun c hc hc0 ↦ ?_
    have hext_ne : extMap c ≠ 0 := fun h ↦ hc0 (hext_inj (h.trans (map_zero extMap).symm))
    have hle := Set.hammingMinDist_le_hammingNorm
      (polygonCode (ZMod p) (ℙ K V) (ProjectiveLine K V)).zero_mem (hext_code c hc) hext_ne
    rw [hmin_amb, hext_norm] at hle
    exact hle

end AssmusKeyAndEmbeddings

end Papers.arxiv_2511_07697
