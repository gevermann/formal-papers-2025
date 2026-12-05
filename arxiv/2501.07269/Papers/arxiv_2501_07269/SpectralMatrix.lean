module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Petr, Pavel Turek, "The wreath matrix",
   arXiv:2501.07269, https://arxiv.org/abs/2501.07269. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_07269.CountingLambda
public import PaperLib.Combinatorics.Hypergraph.Baranyai
public import PaperLib.Combinatorics.SpectralGraph.SpectralSDP

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Baranyai's Theorem and the Delsarte–Hoffman Bound

This module formalizes Section 1 and Section 2
(`\label{thm:DelsarteHoffman}`, lines 189–209 and 217) of Jan Petr and Pavel Turek,
*The wreath matrix* (`arXiv:2501.07269`), laying the spectral foundation for `\label{prop:tfae}` in
`SpectralTfae`.

## Main declarations

* `baranyai_oneFactorization_completeUniform`: Baranyai's theorem.
* `baranyai_of_wreathConjectureAt_of_dvd`: Remark `\label{re:k divides n}`, deriving a
  1-factorization of `completeUniform (ZMod n) k` directly from `WreathConjectureAt n k` when
  `k ∣ n`, and `wreathConjectureAt_of_dvd` via Baranyai's theorem.
* `IsPseudoadjacency`, `isPseudoadjacency_eigenvalues₀_last_lt_zero`,
  `delsarteHoffman_bound`, `delsarteHoffman_eq_iff`: Theorem `\label{thm:DelsarteHoffman}` with
  its exact equality characterization.
* `pseudoWreathMatrix_isPseudoadjacency`: `\widetilde{M} = M(n, k) - (n / \gcd(n, k)) I` is a
  pseudoadjacency matrix of `wreathGraph n k` whenever `1 < k`, `k < n - 1`, and `2 * k ≠ n`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2501.07269`), Section 1
(`\label{re:k divides n}`, lines 135–137) and Section 2 (`\label{thm:DelsarteHoffman}`,
lines 189–209, 217).

## Formalization Notes

None in this module. (The boundary failure of `\label{prop:tfae}` at `2 * k = n` and `k = n - 1` is
handled in `SpectralTfae` and documented in `README.md#formalization-notes`.)
-/

public section

open scoped BigOperators Finset Matrix

namespace Papers.arxiv_2501_07269

/-! ### 1. Baranyai's Theorem and Remark `re:k divides n` -/

/-- **Baranyai's theorem** (`thm:hypergraphdecomposition`): whenever `1 ≤ r` and
`r ∣ Fintype.card V`, the complete `r`-uniform hypergraph admits a 1-factorization. -/
theorem baranyai_oneFactorization_completeUniform {V : Type*} [Fintype V] {r : ℕ}
    (hr : 1 ≤ r) (hdvd : r ∣ Fintype.card V) :
    ∃ (M : ℕ) (P : Fin M → Finset (Set V)),
      M * (Fintype.card V / r) = (Fintype.card V).choose r ∧
      (∀ j, (P j : Set (Set V)) ⊆ (Hypergraph.completeUniform V r).edgeSet) ∧
      (∀ j, (P j).card = Fintype.card V / r) ∧
      (∀ j, (P j : Set (Set V)).PairwiseDisjoint id) ∧
      (∀ j, ⋃₀ (P j : Set (Set V)) = Set.univ) ∧
      Pairwise (Function.onFun Disjoint P) ∧
      (⋃ j : Fin M, (P j : Set (Set V))) =
        (Hypergraph.completeUniform V r).edgeSet :=
  Hypergraph.exists_oneFactorization_completeUniform hr hdvd

private lemma natCast_inj_one_le {n x y : ℕ} (hx : 1 ≤ x) (hxn : x ≤ n)
    (hy : 1 ≤ y) (hyn : y ≤ n) (hEq : (x : ZMod n) = (y : ZMod n)) : x = y := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hz : ((y - x : ℕ) : ZMod n) = 0 := by rw [Nat.cast_sub hlt.le, hEq, sub_self]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) ((ZMod.natCast_eq_zero_iff _ n).mp hz)
  · have hz : ((x - y : ℕ) : ZMod n) = 0 := by rw [Nat.cast_sub hgt.le, hEq, sub_self]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) ((ZMod.natCast_eq_zero_iff _ n).mp hz)

/-- If a finite union of `Finset`s has cardinality equal to the sum of their cardinalities,
the family is pairwise disjoint. -/
theorem pairwiseDisjoint_of_card_biUnion_eq_sum_card {ι α : Type*} [DecidableEq α]
    {s : Finset ι} {f : ι → Finset α} (heq : #(s.biUnion f) = ∑ x ∈ s, #(f x)) :
    (s : Set ι).PairwiseDisjoint f := by
  classical
  intro x hx y hy hxy
  rw [Function.onFun, Finset.disjoint_left]
  by_contra hnd
  push Not at hnd
  obtain ⟨a, ha, hb⟩ := hnd
  have hinter_pos : 0 < #(f x ∩ f y) := Finset.card_pos.mpr ⟨a, Finset.mem_inter.mpr ⟨ha, hb⟩⟩
  have hunion_lt : #(f x ∪ f y) < #(f x) + #(f y) := by
    have := Finset.card_union_add_card_inter (f x) (f y)
    omega
  let t : Finset ι := s \ {x, y}
  have hs_eq : s = {x, y} ∪ t := by
    ext z
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_sdiff, t]
    by_cases hzx : z = x <;> by_cases hzy : z = y
    · subst hzx; simp [Finset.mem_coe.mp hx]
    · subst hzx; simp [Finset.mem_coe.mp hx]
    · subst hzy; simp [Finset.mem_coe.mp hy]
    · simp [hzx, hzy]
  have hbi_sub : s.biUnion f ⊆ (f x ∪ f y) ∪ t.biUnion f := by
    intro u hu
    obtain ⟨z, hz, huz⟩ := Finset.mem_biUnion.mp hu
    by_cases hzx : z = x
    · subst hzx; exact Finset.mem_union_left _ (Finset.mem_union_left _ huz)
    · by_cases hzy : z = y
      · subst hzy; exact Finset.mem_union_left _ (Finset.mem_union_right _ huz)
      · exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨z, Finset.mem_sdiff.mpr ⟨hz, by simp [hzx, hzy]⟩, huz⟩)
  have hle1 : #(s.biUnion f) ≤ #(f x ∪ f y) + #(t.biUnion f) :=
    (Finset.card_le_card hbi_sub).trans (Finset.card_union_le _ _)
  have hle2 : #(t.biUnion f) ≤ ∑ z ∈ t, #(f z) := Finset.card_biUnion_le
  have hsum_split : ∑ z ∈ s, #(f z) = #(f x) + #(f y) + ∑ z ∈ t, #(f z) := by
    have hdisj : Disjoint {x, y} t := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      exact (Finset.mem_sdiff.mp hz2).2 hz1
    conv_lhs => rw [hs_eq]
    rw [Finset.sum_union hdisj, Finset.sum_pair hxy]
  omega

/-- **Remark `re:k divides n`** (`main.tex:135-137`): when `k ∣ n`, a wreath decomposition
`Finset.WreathConjectureAt n k` immediately produces a 1-factorization of the complete
`k`-uniform hypergraph on `ZMod n`. -/
theorem baranyai_of_wreathConjectureAt_of_dvd {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hdvd : k ∣ n) (hW : Finset.WreathConjectureAt n k) :
    ∃ (M : ℕ) (P : Fin M → Finset (Set (ZMod n))),
      M * (n / k) = n.choose k ∧
      (∀ j, (P j : Set (Set (ZMod n))) ⊆ (Hypergraph.completeUniform (ZMod n) k).edgeSet) ∧
      (∀ j, (P j).card = n / k) ∧
      (∀ j, (P j : Set (Set (ZMod n))).PairwiseDisjoint id) ∧
      (∀ j, ⋃₀ (P j : Set (Set (ZMod n))) = Set.univ) ∧
      Pairwise (Function.onFun Disjoint P) ∧
      (⋃ j : Fin M, (P j : Set (Set (ZMod n)))) =
        (Hypergraph.completeUniform (ZMod n) k).edgeSet := by
  classical
  obtain ⟨𝒟, h𝒟⟩ := hW
  let e : Fin 𝒟.card ≃ {ℱ : Finset (Finset (ZMod n)) // ℱ ∈ 𝒟} :=
    (Finset.equivFin 𝒟).symm
  let w : Fin 𝒟.card → Wreath n k := fun j ↦ ⟨(e j).1, h𝒟.1 _ (e j).2⟩
  let P : Fin 𝒟.card → Finset (Set (ZMod n)) := fun j ↦
    (e j).1.image fun S : Finset (ZMod n) ↦ (S : Set (ZMod n))
  have himg_inj : Function.Injective (fun S : Finset (ZMod n) ↦ (S : Set (ZMod n))) :=
    Finset.coe_injective
  have hgcd : Nat.gcd n k = k := Nat.gcd_eq_right hdvd
  have hP_card : ∀ j : Fin 𝒟.card, (P j).card = n / k := fun j ↦ by
    rw [Finset.card_image_of_injective _ himg_inj]
    simpa [w, hgcd] using card_wreath_val hk1 hkn (w j)
  have hM_mul : 𝒟.card * (n / k) = n.choose k := by
    have hmul := h𝒟.card_mul_eq_choose hk1 hkn
    rwa [hgcd] at hmul
  have hP_edge : ∀ j : Fin 𝒟.card,
      (P j : Set (Set (ZMod n))) ⊆ (Hypergraph.completeUniform (ZMod n) k).edgeSet := by
    intro j E hE
    simp only [Finset.mem_coe, Finset.mem_image, P] at hE
    obtain ⟨S, hS, rfl⟩ := hE
    rw [Hypergraph.mem_completeUniform_edgeSet_iff]
    exact ⟨S.finite_toSet, by
      rw [Set.ncard_coe_finset]
      exact card_mem_wreath_val (ℱ := w j) hkn hS⟩
  have hP_univ : ∀ j : Fin 𝒟.card, ⋃₀ (P j : Set (Set (ZMod n))) = Set.univ := by
    intro j
    refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
    obtain ⟨π, hπ⟩ := (w j).isWreath
    let y : ZMod n := π⁻¹ x
    let u : ZMod (n / k) := (blockEquiv n k hdvd y).1
    have hy : y ∈ gBlock n k u := (blockEquiv_fst_eq_iff hdvd y u).mp rfl
    let B : Finset (ZMod n) := (gBlock n k u).map π.toEmbedding
    have hB_mem : B ∈ (e j).1 := by
      have hB' : B ∈ Finset.wreath n k π := by
        rw [Finset.mem_wreath_iff_exists_cyclicShiftBlock]
        refine ⟨(u.val : ZMod n), ?_⟩
        dsimp only [B]
        rw [gBlock_def]
      rw [show (e j).1 = (w j).val from rfl, hπ]
      exact hB'
    have hxB : x ∈ B := Finset.mem_map.mpr ⟨y, hy, by simp [y]⟩
    exact ⟨(B : Set (ZMod n)), Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨B, hB_mem, rfl⟩), hxB⟩
  have hP_pd : ∀ j : Fin 𝒟.card, (P j : Set (Set (ZMod n))).PairwiseDisjoint id := by
    intro j
    have hbi_eq : (e j).1.biUnion id = Finset.univ := by
      ext x
      simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
      have hx : x ∈ ⋃₀ (P j : Set (Set (ZMod n))) := by rw [hP_univ j]; trivial
      obtain ⟨E, hE, hxE⟩ := Set.mem_sUnion.mp hx
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hE)
      exact ⟨S, hS, hxE⟩
    have hcard_sum : #((e j).1.biUnion id) = ∑ S ∈ (e j).1, #(id S) := by
      rw [hbi_eq, Finset.card_univ, ZMod.card]
      have hconst : ∑ S ∈ (e j).1, #(id S) = #(e j).1 * k := by
        simp only [id_eq]
        rw [Finset.sum_congr rfl fun S hS ↦ card_mem_wreath_val (ℱ := w j) hkn hS,
          Finset.sum_const, smul_eq_mul]
      have hcard_j : #(e j).1 = n / k := by
        simpa [w, hgcd] using card_wreath_val hk1 hkn (w j)
      rw [hconst, hcard_j, Nat.div_mul_cancel hdvd]
    have hpd := pairwiseDisjoint_of_card_biUnion_eq_sum_card hcard_sum
    intro E₁ hE₁ E₂ hE₂ hne
    obtain ⟨S₁, hS₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hE₁)
    obtain ⟨S₂, hS₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hE₂)
    have hSne : S₁ ≠ S₂ := fun h ↦ hne (congrArg (fun S : Finset (ZMod n) ↦ (S : Set (ZMod n))) h)
    exact Finset.disjoint_coe.mpr (hpd hS₁ hS₂ hSne)
  have hPair : Pairwise (Function.onFun Disjoint P) := by
    intro i j hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro E hEi hEj
    simp only [Finset.mem_image, P] at hEi hEj
    obtain ⟨S, hSi, rfl⟩ := hEi
    obtain ⟨T, hTj, hST⟩ := hEj
    have hEq : S = T := Finset.coe_injective hST.symm
    subst hEq
    have hne : (e i).1 ≠ (e j).1 := fun h ↦ hij (e.injective (Subtype.ext h))
    exact (Finset.disjoint_left.mp (h𝒟.2.1 (e i).2 (e j).2 hne)) hSi hTj
  have hUnion : (⋃ j : Fin 𝒟.card, (P j : Set (Set (ZMod n)))) =
      (Hypergraph.completeUniform (ZMod n) k).edgeSet := by
    ext E
    simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_image, P,
      Hypergraph.mem_completeUniform_edgeSet_iff]
    constructor
    · rintro ⟨j, S, hS, rfl⟩
      exact ⟨S.finite_toSet, by
        rw [Set.ncard_coe_finset]
        exact card_mem_wreath_val (ℱ := w j) hkn hS⟩
    · rintro ⟨-, hcard⟩
      let S : Finset (ZMod n) := E.toFinset
      have hScard : S.card = k := by
        simpa [S] using (Set.ncard_eq_toFinset_card E (Set.toFinite E)).symm.trans hcard
      have hSmem : S ∈ (Finset.univ : Finset (ZMod n)).powersetCard k :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩
      rw [← h𝒟.2.2, Finset.mem_biUnion] at hSmem
      obtain ⟨ℱ, hℱ, hSℱ⟩ := hSmem
      refine ⟨e.symm ⟨ℱ, hℱ⟩, S, ?_, ?_⟩
      · simpa using hSℱ
      · simp [S]
  exact ⟨𝒟.card, P, hM_mul, hP_edge, hP_card, hP_pd, hP_univ, hPair, hUnion⟩

/-- When `1 ≤ k ≤ n` and `k ∣ n`, every 1-factor of `completeUniform (ZMod n) k` is a wreath,
so `Finset.WreathConjectureAt n k` holds unconditionally by Baranyai's theorem. -/
theorem wreathConjectureAt_of_dvd {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hdvd : k ∣ n) : Finset.WreathConjectureAt n k := by
  classical
  obtain ⟨M, P, -, hP_edge, hP_card, hP_pd, hP_univ, hPair, hUnion⟩ :=
    Hypergraph.exists_oneFactorization_completeUniform (V := ZMod n) hk1 (by simpa using hdvd)
  have hm_pos : 0 < n / k := div_pos_of_dvd hdvd
  let zFin : Fin n ≃ Fin (n / k) × Fin k :=
    (finCongr (Nat.div_mul_cancel hdvd).symm).trans finProdFinEquiv.symm
  have hP_isWreath : ∀ j : Fin M,
      Finset.IsWreath n k ((P j).image fun E : Set (ZMod n) ↦ E.toFinset) := fun j ↦ by
    let F : Finset (Finset (ZMod n)) := (P j).image fun E : Set (ZMod n) ↦ E.toFinset
    have hF_card : F.card = n / k := by
      rw [Finset.card_image_of_injOn]
      · simpa [ZMod.card] using hP_card j
      · intro E₁ _ E₂ _ hEq
        simpa using congrArg (fun S : Finset (ZMod n) ↦ (S : Set (ZMod n))) hEq
    let eqF : Fin (n / k) ≃ F := (Finset.equivFinOfCardEq hF_card).symm
    have hblk_card : ∀ i : Fin (n / k), (eqF i).1.card = k := fun i ↦ by
      obtain ⟨E, hE, hES⟩ := Finset.mem_image.mp (eqF i).2
      have hE_edge := hP_edge j (Finset.mem_coe.mpr hE)
      rw [Hypergraph.mem_completeUniform_edgeSet_iff] at hE_edge
      rw [← hES]
      exact (Set.ncard_eq_toFinset_card' E).symm.trans hE_edge.2
    have hdisj : ∀ i₁ i₂ : Fin (n / k), i₁ ≠ i₂ → Disjoint (eqF i₁).1 (eqF i₂).1 := by
      intro i₁ i₂ hne
      obtain ⟨E₁, hE₁, hES₁⟩ := Finset.mem_image.mp (eqF i₁).2
      obtain ⟨E₂, hE₂, hES₂⟩ := Finset.mem_image.mp (eqF i₂).2
      have hEne : E₁ ≠ E₂ := fun h ↦ hne <| eqF.injective <| Subtype.ext <| by
        rw [← hES₁, ← hES₂, h]
      rw [← hES₁, ← hES₂, Finset.disjoint_left]
      intro x hx1 hx2
      rw [Set.mem_toFinset] at hx1 hx2
      exact Set.disjoint_left.mp
        (hP_pd j (Finset.mem_coe.mpr hE₁) (Finset.mem_coe.mpr hE₂) hEne) hx1 hx2
    let blkEquiv : ∀ i : Fin (n / k), Fin k ≃ (eqF i).1 := fun i ↦
      (Finset.equivFinOfCardEq (hblk_card i)).symm
    let prodEquiv : Fin (n / k) × Fin k ≃ ZMod n :=
      { toFun := fun p ↦ (blkEquiv p.1 p.2).1
        invFun := fun z ↦ by
          have hz : z ∈ ⋃₀ (P j : Set (Set (ZMod n))) := by rw [hP_univ j]; trivial
          let E := Classical.choose hz
          have hE : E ∈ P j ∧ z ∈ E := Classical.choose_spec hz
          let S : F := ⟨E.toFinset, Finset.mem_image.mpr ⟨E, hE.1, rfl⟩⟩
          exact (eqF.symm S, (blkEquiv (eqF.symm S)).symm ⟨z, by
            simpa [S] using hE.2⟩)
        left_inv := fun ⟨i, t⟩ ↦ by
          dsimp only
          generalize_proofs hz
          have hE := Classical.choose_spec hz
          let E := Classical.choose hz
          let S : F := ⟨E.toFinset, Finset.mem_image.mpr ⟨E, hE.1, rfl⟩⟩
          have hi : eqF.symm S = i := by
            by_contra hne
            have hdsj := hdisj (eqF.symm S) i hne
            have hEqS : S = eqF (eqF.symm S) := (eqF.apply_symm_apply S).symm
            have hmemS : (blkEquiv i t).1 ∈ S.1 := by simpa [S] using hE.2
            rw [hEqS] at hmemS
            exact Finset.disjoint_left.mp hdsj hmemS (blkEquiv i t).2
          refine Prod.ext hi ?_
          rw [Equiv.symm_apply_eq]
          exact Subtype.ext (congrArg (fun q ↦ (blkEquiv q t).1) hi.symm)
        right_inv := fun z ↦ by
          dsimp only
          generalize_proofs hz
          simp }
    let zmodToFin : ZMod n ≃ Fin n :=
      { toFun := fun y ↦ ⟨y.val, ZMod.val_lt y⟩
        invFun := fun m ↦ (m.1 : ZMod n)
        left_inv := ZMod.natCast_zmod_val
        right_inv := fun m ↦ Fin.ext (ZMod.val_natCast_of_lt m.2) }
    let π : Equiv.Perm (ZMod n) :=
      (Equiv.subRight (1 : ZMod n)).trans (zmodToFin.trans (zFin.trans prodEquiv))
    refine ⟨π, ?_⟩
    symm
    rw [Finset.wreath_eq_image_cyclicShiftBlock]
    refine Finset.eq_of_subset_of_card_le (fun S hS ↦ ?_) ?_
    · rw [Finset.mem_image] at hS
      obtain ⟨i, _, rfl⟩ := hS
      let i0 : Fin (n / k) := ⟨i.val % (n / k), Nat.mod_lt _ hm_pos⟩
      have hmod_n : (i : ZMod n) * (k : ZMod n) = (i0.1 : ZMod n) * (k : ZMod n) := by
        have hdiv : i.val % (n / k) + (n / k) * (i.val / (n / k)) = i.val :=
          Nat.mod_add_div i.val (n / k)
        have hmul : (i.val % (n / k)) * k + n * (i.val / (n / k)) = i.val * k := by
          calc
            (i.val % (n / k)) * k + n * (i.val / (n / k))
                = (i.val % (n / k)) * k + (n / k * k) * (i.val / (n / k)) := by
                  rw [Nat.div_mul_cancel hdvd]
            _ = (i.val % (n / k) + (n / k) * (i.val / (n / k))) * k := by ring
            _ = i.val * k := by rw [hdiv]
        have hcast := congrArg (fun m : ℕ ↦ (m : ZMod n)) hmul
        push_cast at hcast
        rw [ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val] at hcast
        exact hcast.symm
      have heq : (Finset.cyclicShiftBlock n k ((i : ZMod n) * (k : ZMod n))).map
          π.toEmbedding = (eqF i0).1 := by
        rw [hmod_n]
        ext z
        simp only [Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨x, hx, rfl⟩
          rw [Finset.mem_cyclicShiftBlock] at hx
          obtain ⟨t, ⟨ht1, htk⟩, rfl⟩ := hx
          let a := t - 1
          have ha : a < k := by omega
          have hik_lt : i0.1 * k + a < n := by
            calc
              i0.1 * k + a < i0.1 * k + k := Nat.add_lt_add_left ha _
              _ = (i0.1 + 1) * k := by ring
              _ ≤ (n / k) * k := Nat.mul_le_mul_right k i0.2
              _ = n := Nat.div_mul_cancel hdvd
          have hsub : (i0.1 : ZMod n) * (k : ZMod n) + (t : ZMod n) - 1 =
              ((i0.1 * k + a : ℕ) : ZMod n) := by
            have : t = a + 1 := (Nat.sub_add_cancel ht1).symm
            rw [this]; push_cast; ring
          have hzfin : zFin (zmodToFin ((i0.1 : ZMod n) * (k : ZMod n) + (t : ZMod n) - 1)) =
              (i0, ⟨a, ha⟩) := by
            have hval_eq : (zmodToFin ((i0.1 : ZMod n) * (k : ZMod n) + (t : ZMod n) - 1)).1 =
                i0.1 * k + a := by
              change ((i0.1 : ZMod n) * (k : ZMod n) + (t : ZMod n) - 1).val = i0.1 * k + a
              rw [hsub, ZMod.val_natCast_of_lt hik_lt]
            apply Prod.ext <;> apply Fin.ext
            · simp only [zFin, Equiv.trans_apply, finCongr_apply, finProdFinEquiv_symm_apply,
                Fin.divNat, Fin.val_cast, hval_eq]
              rw [Nat.mul_comm i0.1 k, Nat.mul_add_div hk1, Nat.div_eq_of_lt ha, add_zero]
            · simp only [zFin, Equiv.trans_apply, finCongr_apply, finProdFinEquiv_symm_apply,
                Fin.modNat, Fin.val_cast, hval_eq]
              rw [Nat.mul_comm i0.1 k, Nat.mul_add_mod, Nat.mod_eq_of_lt ha]
          change prodEquiv (zFin (zmodToFin _)) ∈ (eqF i0).1
          simp only [Equiv.subRight_apply]
          rw [hzfin]
          exact (blkEquiv i0 ⟨a, ha⟩).2
        · intro hz
          obtain ⟨⟨a, ha⟩, ht⟩ := (blkEquiv i0).surjective ⟨z, hz⟩
          let t := a + 1
          have hik_lt : i0.1 * k + a < n := by
            calc
              i0.1 * k + a < i0.1 * k + k := Nat.add_lt_add_left ha _
              _ = (i0.1 + 1) * k := by ring
              _ ≤ (n / k) * k := Nat.mul_le_mul_right k i0.2
              _ = n := Nat.div_mul_cancel hdvd
          let x : ZMod n := (i0.1 : ZMod n) * (k : ZMod n) + (t : ZMod n)
          refine ⟨x, Finset.mem_cyclicShiftBlock.mpr ⟨t, ⟨by omega, by omega⟩, rfl⟩, ?_⟩
          have hsub : x - 1 = ((i0.1 * k + a : ℕ) : ZMod n) := by
            simp only [x, t]; push_cast; ring
          have hzfin : zFin (zmodToFin (x - 1)) = (i0, ⟨a, ha⟩) := by
            have hval_eq : (zmodToFin (x - 1)).1 = i0.1 * k + a := by
              change (x - 1).val = i0.1 * k + a
              rw [hsub, ZMod.val_natCast_of_lt hik_lt]
            apply Prod.ext <;> apply Fin.ext
            · simp only [zFin, Equiv.trans_apply, finCongr_apply, finProdFinEquiv_symm_apply,
                Fin.divNat, Fin.val_cast, hval_eq]
              rw [Nat.mul_comm i0.1 k, Nat.mul_add_div hk1, Nat.div_eq_of_lt ha, add_zero]
            · simp only [zFin, Equiv.trans_apply, finCongr_apply, finProdFinEquiv_symm_apply,
                Fin.modNat, Fin.val_cast, hval_eq]
              rw [Nat.mul_comm i0.1 k, Nat.mul_add_mod, Nat.mod_eq_of_lt ha]
          change prodEquiv (zFin (zmodToFin (Equiv.subRight (1 : ZMod n) x))) = z
          simp only [Equiv.subRight_apply]
          rw [hzfin]
          exact congrArg Subtype.val ht
      rw [heq]
      exact (eqF i0).2
    · have hgcd : Nat.gcd n k = k := Nat.gcd_eq_right hdvd
      rw [← Finset.wreath_eq_image_cyclicShiftBlock, Finset.card_wreath hk1 hkn π, hgcd, hF_card]
  refine ⟨(Finset.univ : Finset (Fin M)).image
      (fun j ↦ (P j).image fun E : Set (ZMod n) ↦ E.toFinset), ?_, ?_, ?_⟩
  · intro ℱ hℱ
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hℱ
    exact hP_isWreath j
  · intro ℱ₁ h₁ ℱ₂ h₂ hne
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h₂
    have hij : i ≠ j := fun h ↦ hne (by rw [h])
    rw [Function.onFun, Finset.disjoint_left]
    intro S hSi hSj
    obtain ⟨E₁, hE₁, hES₁⟩ := Finset.mem_image.mp hSi
    obtain ⟨E₂, hE₂, hES₂⟩ := Finset.mem_image.mp hSj
    have hEeq : E₁ = E₂ := by
      have := hES₁.trans hES₂.symm
      simpa using congrArg (fun T : Finset (ZMod n) ↦ (T : Set (ZMod n))) this
    subst hEeq
    exact Finset.disjoint_left.mp (hPair hij) hE₁ hE₂
  · ext S
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_powersetCard, Finset.subset_univ, id_eq]
    constructor
    · rintro ⟨ℱ, ⟨j, rfl⟩, hSℱ⟩
      obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hSℱ
      have hE_edge := hP_edge j (Finset.mem_coe.mpr hE)
      rw [Hypergraph.mem_completeUniform_edgeSet_iff] at hE_edge
      exact (Set.ncard_eq_toFinset_card' E).symm.trans hE_edge.2
    · intro hScard
      have hE_edge : (S : Set (ZMod n)) ∈ (Hypergraph.completeUniform (ZMod n) k).edgeSet := by
        rw [Hypergraph.mem_completeUniform_edgeSet_iff]
        exact ⟨S.finite_toSet, by rw [Set.ncard_coe_finset, hScard]⟩
      rw [← hUnion, Set.mem_iUnion] at hE_edge
      obtain ⟨j, hj⟩ := hE_edge
      exact ⟨(P j).image fun E : Set (ZMod n) ↦ E.toFinset, ⟨j, rfl⟩,
        Finset.mem_image.mpr ⟨(S : Set (ZMod n)), Finset.mem_coe.mp hj, by simp⟩⟩

/-! ### 2. Pseudoadjacency Matrices and Delsarte–Hoffman Bound -/

/-- A pseudoadjacency matrix of a simple graph `G` (`main.tex:189-194`): symmetric, zero on all
non-edges (including the diagonal), with equal positive row sums `lam₁`. -/
structure IsPseudoadjacency {V : Type*} [Fintype V] (G : SimpleGraph V) (M : Matrix V V ℝ) :
    Prop where
  isSymm : M.IsSymm
  zero_of_not_adj : ∀ u v, ¬ G.Adj u v → M u v = 0
  exists_pos_rowSum : ∃ lam₁ : ℝ, 0 < lam₁ ∧ ∀ u, ∑ v : V, M u v = lam₁

theorem isPseudoadjacency_def {V : Type*} [Fintype V] (G : SimpleGraph V) (M : Matrix V V ℝ) :
    IsPseudoadjacency G M ↔
      M.IsSymm ∧ (∀ u v, ¬ G.Adj u v → M u v = 0) ∧
        ∃ lam₁ : ℝ, 0 < lam₁ ∧ ∀ u, ∑ v : V, M u v = lam₁ :=
  ⟨fun h ↦ ⟨h.isSymm, h.zero_of_not_adj, h.exists_pos_rowSum⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

private lemma mulVec_eq_smul_of_dotProduct_eq_last {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {M : Matrix V V ℝ} (hM : M.IsSymm) (y : V → ℝ)
    (heq : y ⬝ᵥ (M *ᵥ y) =
      hM.isHermitian.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ *
        (y ⬝ᵥ y)) :
    M *ᵥ y =
      hM.isHermitian.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ •
        y := by
  let lmin :=
    hM.isHermitian.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let P : Matrix V V ℝ := M - lmin • (1 : Matrix V V ℝ)
  have hPsym : P.IsSymm := hM.sub (Matrix.isSymm_one.smul lmin)
  have hPnonneg : ∀ x : V → ℝ, 0 ≤ x ⬝ᵥ (P *ᵥ x) := fun x ↦ by
    have hray := SimpleGraph.eigenvalues₀_last_le_dotProduct_mulVec hM x
    change lmin * (x ⬝ᵥ x) ≤ x ⬝ᵥ (M *ᵥ x) at hray
    have hPx : x ⬝ᵥ (P *ᵥ x) = x ⬝ᵥ (M *ᵥ x) - lmin * (x ⬝ᵥ x) := by
      simp [P, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul]
    linarith
  have hPy0 : y ⬝ᵥ (P *ᵥ y) = 0 := by
    have hPy : y ⬝ᵥ (P *ᵥ y) = y ⬝ᵥ (M *ᵥ y) - lmin * (y ⬝ᵥ y) := by
      simp [P, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul]
    linarith
  let z : V → ℝ := P *ᵥ y
  let a : ℝ := z ⬝ᵥ (P *ᵥ z)
  let b : ℝ := z ⬝ᵥ z
  have ha : 0 ≤ a := hPnonneg z
  have hb : 0 ≤ b := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hyPz : y ⬝ᵥ (P *ᵥ z) = b := by
    have hs : y ⬝ᵥ (P *ᵥ z) = (y ᵥ* P) ⬝ᵥ z := Matrix.dotProduct_mulVec y P z
    have hsym_vec : y ᵥ* P = P *ᵥ y := by
      simpa [Matrix.vecMul_transpose, hPsym.eq] using (Matrix.mulVec_transpose P y).symm
    rw [hs, hsym_vec]
  have hquad : ∀ t : ℝ, 0 ≤ 2 * t * b + t ^ 2 * a := fun t ↦ by
    have hq := hPnonneg (y + t • z)
    have hmul : P *ᵥ (y + t • z) = z + t • (P *ᵥ z) := by
      simp [z, Matrix.mulVec_add, Matrix.mulVec_smul]
    rw [hmul] at hq
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hyPz] at hq
    have hPy0' : y ⬝ᵥ z = 0 := hPy0
    have hzP : z ⬝ᵥ z = b := rfl
    have hzPz : z ⬝ᵥ (P *ᵥ z) = a := rfl
    linarith
  have hb0 : b = 0 := by
    by_contra hbnz
    have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hbnz)
    have hq1 := hquad (-b / (a + 1))
    have ha1 : 0 < a + 1 := by linarith
    have hval : 2 * (-b / (a + 1)) * b + (-b / (a + 1)) ^ 2 * a =
        -(b ^ 2 * (a + 2) / (a + 1) ^ 2) := by field_simp; ring
    rw [hval] at hq1
    have hpos_val : 0 < b ^ 2 * (a + 2) / (a + 1) ^ 2 := by positivity
    linarith
  have hz0 : z = 0 := by
    ext v
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
      (by simpa [b, dotProduct, sq] using hb0) v (Finset.mem_univ v))
  have hP0 : M *ᵥ y - lmin • y = 0 := by
    simpa [z, P, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using hz0
  exact sub_eq_zero.mp hP0

/-- The smallest eigenvalue of a pseudoadjacency matrix `M` with positive row sum is negative. -/
theorem isPseudoadjacency_eigenvalues₀_last_lt_zero {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} {M : Matrix V V ℝ} (hM : IsPseudoadjacency G M)
    {lam₁ : ℝ} (hlam₁ : 0 < lam₁) (hrow : ∀ u, ∑ v : V, M u v = lam₁) :
    hM.isSymm.isHermitian.eigenvalues₀
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ < 0 := by
  have htrace : M.trace = 0 := by
    simp only [Matrix.trace, Matrix.diag]
    exact Finset.sum_eq_zero fun u _ ↦ hM.zero_of_not_adj u u (G.loopless.irrefl u)
  have hMne : M ≠ 0 := fun h0 ↦ by
    obtain ⟨u₀⟩ := ‹Nonempty V›
    have hr := hrow u₀
    simp [h0] at hr
    linarith
  exact SimpleGraph.eigenvalues₀_last_lt_zero_of_trace_eq_zero hM.isSymm htrace hMne

private lemma delsarteHoffman_aux {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} {M : Matrix V V ℝ} (hM : IsPseudoadjacency G M)
    {lam₁ : ℝ} (hlam₁ : 0 < lam₁) (hrow : ∀ u, ∑ v : V, M u v = lam₁)
    {S : Finset V} (hS : G.IsIndepSet (S : Set V)) :
    let lmin :=
      hM.isSymm.isHermitian.eigenvalues₀
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    let ind : V → ℝ := fun v ↦ if v ∈ S then 1 else 0
    let f : V → ℝ := fun _ ↦ 1
    let y : V → ℝ := ind - ((S.card : ℝ) / (Fintype.card V : ℝ)) • f
    lmin < 0 ∧
      0 < lam₁ - lmin ∧
      y ⬝ᵥ y = (S.card : ℝ) * ((Fintype.card V : ℝ) - (S.card : ℝ)) / (Fintype.card V : ℝ) ∧
      y ⬝ᵥ (M *ᵥ y) = -lam₁ * (S.card : ℝ) ^ 2 / (Fintype.card V : ℝ) := by
  intro lmin ind f y
  have hlmin_neg : lmin < 0 := isPseudoadjacency_eigenvalues₀_last_lt_zero hM hlam₁ hrow
  have hden_pos : 0 < lam₁ - lmin := by linarith
  have hN_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hN_ne : (Fintype.card V : ℝ) ≠ 0 := hN_pos.ne'
  have hind_dot : ind ⬝ᵥ ind = (S.card : ℝ) := by
    simp [dotProduct, ind]
  have hf_dot : f ⬝ᵥ f = (Fintype.card V : ℝ) := by simp [dotProduct, f]
  have hind_f : ind ⬝ᵥ f = (S.card : ℝ) := by simp [dotProduct, ind, f]
  have hf_ind : f ⬝ᵥ ind = (S.card : ℝ) := by rw [dotProduct_comm, hind_f]
  have hMf : M *ᵥ f = lam₁ • f := by
    ext u
    simp [Matrix.mulVec, dotProduct, f, hrow u]
  have hy_f : y ⬝ᵥ f = 0 := by
    simp only [y, sub_dotProduct, smul_dotProduct, smul_eq_mul, hind_f, hf_dot]
    field_simp
    ring
  have hf_y : f ⬝ᵥ y = 0 := by rw [dotProduct_comm, hy_f]
  have hind_My : ind ⬝ᵥ (M *ᵥ ind) = 0 := by
    simp only [dotProduct, Matrix.mulVec, ind]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    by_cases hu : u ∈ S
    · rw [ite_eq_left hu, one_mul]
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      by_cases hv : v ∈ S
      · by_cases huv : u = v
        · subst huv; rw [hM.zero_of_not_adj u u (G.loopless.irrefl u), zero_mul]
        · rw [hM.zero_of_not_adj u v (hS hu hv huv), zero_mul]
      · simp [hv]
    · simp [hu]
  have hyy : y ⬝ᵥ y =
      (S.card : ℝ) * ((Fintype.card V : ℝ) - (S.card : ℝ)) / (Fintype.card V : ℝ) := by
    simp only [y, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hind_dot, hind_f, hf_ind, hf_dot]
    field_simp
    ring
  have hyMy : y ⬝ᵥ (M *ᵥ y) = -lam₁ * (S.card : ℝ) ^ 2 / (Fintype.card V : ℝ) := by
    have hind_eq : ind = y + ((S.card : ℝ) / (Fintype.card V : ℝ)) • f := by ext v; simp [y]
    have hsplit : ind ⬝ᵥ (M *ᵥ ind) =
        y ⬝ᵥ (M *ᵥ y) +
          ((S.card : ℝ) / (Fintype.card V : ℝ)) * (y ⬝ᵥ (M *ᵥ f)) +
          ((S.card : ℝ) / (Fintype.card V : ℝ)) * (f ⬝ᵥ (M *ᵥ y)) +
          ((S.card : ℝ) / (Fintype.card V : ℝ)) ^ 2 * (f ⬝ᵥ (M *ᵥ f)) := by
      conv_lhs => rw [hind_eq]
      simp only [add_dotProduct, Matrix.mulVec_add, dotProduct_add, smul_dotProduct,
        Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
      ring
    have hyMf : y ⬝ᵥ (M *ᵥ f) = 0 := by rw [hMf, dotProduct_smul, hy_f, smul_zero]
    have hfMy : f ⬝ᵥ (M *ᵥ y) = 0 := by
      have hs : f ⬝ᵥ (M *ᵥ y) = (f ᵥ* M) ⬝ᵥ y := Matrix.dotProduct_mulVec f M y
      have hsym : f ᵥ* M = M *ᵥ f := by
        simpa [Matrix.vecMul_transpose, hM.isSymm.eq] using (Matrix.mulVec_transpose M f).symm
      rw [hs, hsym, hMf, smul_dotProduct, hf_y, smul_zero]
    have hfMf : f ⬝ᵥ (M *ᵥ f) = lam₁ * (Fintype.card V : ℝ) := by
      rw [hMf, dotProduct_smul, smul_eq_mul, hf_dot, mul_comm]
    rw [hind_My, hyMf, hfMy, hfMf] at hsplit
    have hlin : y ⬝ᵥ (M *ᵥ y) =
        -(((S.card : ℝ) / (Fintype.card V : ℝ)) ^ 2 * (lam₁ * (Fintype.card V : ℝ))) := by
      linarith
    rw [hlin, div_pow, div_mul_eq_mul_div, ← neg_div,
      div_eq_div_iff (pow_ne_zero 2 hN_ne) hN_ne]
    ring
  exact ⟨hlmin_neg, hden_pos, hyy, hyMy⟩

/-- **Theorem `thm:DelsarteHoffman`** (`main.tex:197-209`, upper bound): every independent set `S`
in `G` satisfies `|S| ≤ (-λ_min) / (λ₁ - λ_min) * |V|`. -/
theorem delsarteHoffman_bound {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} {M : Matrix V V ℝ} (hM : IsPseudoadjacency G M)
    {lam₁ : ℝ} (hlam₁ : 0 < lam₁) (hrow : ∀ u, ∑ v : V, M u v = lam₁)
    {S : Finset V} (hS : G.IsIndepSet (S : Set V)) :
    (S.card : ℝ) ≤
      (-(hM.isSymm.isHermitian.eigenvalues₀ ⟨Fintype.card V - 1,
          Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) /
        (lam₁ - hM.isSymm.isHermitian.eigenvalues₀ ⟨Fintype.card V - 1,
          Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)) *
        (Fintype.card V : ℝ) := by
  let lmin :=
    hM.isSymm.isHermitian.eigenvalues₀
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let y : V → ℝ := (fun v ↦ if v ∈ S then 1 else 0) -
    ((S.card : ℝ) / (Fintype.card V : ℝ)) • (fun _ ↦ 1)
  obtain ⟨hlmin_neg, hden_pos, hyy, hyMy⟩ := delsarteHoffman_aux hM hlam₁ hrow hS
  have hray := SimpleGraph.eigenvalues₀_last_le_dotProduct_mulVec hM.isSymm y
  change lmin * (y ⬝ᵥ y) ≤ y ⬝ᵥ (M *ᵥ y) at hray
  rw [hyy, hyMy] at hray
  have hN_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hmul : lmin * ((S.card : ℝ) * ((Fintype.card V : ℝ) - (S.card : ℝ))) ≤
      -lam₁ * (S.card : ℝ) ^ 2 := by
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right hN_pos] at hray
    linarith
  have hdiff : (S.card : ℝ) * ((lam₁ - lmin) * (S.card : ℝ) + lmin * (Fintype.card V : ℝ)) ≤ 0 := by
    linarith
  by_cases hS0 : S.card = 0
  · rw [hS0, Nat.cast_zero]
    have hlmin_pos : 0 < -lmin := neg_pos.mpr hlmin_neg
    positivity
  · have hSpos : (0 : ℝ) < S.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS0)
    have hfac : (lam₁ - lmin) * (S.card : ℝ) + lmin * (Fintype.card V : ℝ) ≤ 0 :=
      nonpos_of_mul_nonpos_right hdiff hSpos
    rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
    linarith

/-- **Theorem `thm:DelsarteHoffman`** (`main.tex:204-209`, equality case): equality holds iff
`1_S - (|S| / |V|) • 1` is a `λ_min`-eigenvector of `M` (nonzero with `M *ᵥ y = λ_min • y`). -/
theorem delsarteHoffman_eq_iff {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} {M : Matrix V V ℝ} (hM : IsPseudoadjacency G M)
    {lam₁ : ℝ} (hlam₁ : 0 < lam₁) (hrow : ∀ u, ∑ v : V, M u v = lam₁)
    {S : Finset V} (hS : G.IsIndepSet (S : Set V)) :
    let lmin :=
      hM.isSymm.isHermitian.eigenvalues₀
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    let y : V → ℝ := (fun v ↦ if v ∈ S then 1 else 0) -
      ((S.card : ℝ) / (Fintype.card V : ℝ)) • (fun _ ↦ 1)
    ((S.card : ℝ) = (-lmin / (lam₁ - lmin)) * (Fintype.card V : ℝ) ↔
      y ≠ 0 ∧ M *ᵥ y = lmin • y) := by
  intro lmin y
  obtain ⟨hlmin_neg, hden_pos, hyy, hyMy⟩ := delsarteHoffman_aux hM hlam₁ hrow hS
  have hlmin_pos : 0 < -lmin := neg_pos.mpr hlmin_neg
  have hN_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hN_ne : (Fintype.card V : ℝ) ≠ 0 := hN_pos.ne'
  constructor
  · intro heq
    have hSpos : (0 : ℝ) < S.card := by
      rw [heq]
      positivity
    have hSlt : (S.card : ℝ) < Fintype.card V := by
      have hratio : -lmin / (lam₁ - lmin) < 1 := (div_lt_one hden_pos).mpr (by linarith)
      rw [heq]
      nlinarith
    have hyy_pos : 0 < y ⬝ᵥ y := by
      rw [hyy]
      have hsub : 0 < (Fintype.card V : ℝ) - (S.card : ℝ) := by linarith
      positivity
    have hyne : y ≠ 0 := fun hy0 ↦ by rw [hy0, dotProduct_zero] at hyy_pos; linarith
    have heq_mul : (S.card : ℝ) * (lam₁ - lmin) = -lmin * (Fintype.card V : ℝ) := by
      rw [div_mul_eq_mul_div, eq_div_iff hden_pos.ne'] at heq
      exact heq
    have h1 : lmin * ((S.card : ℝ) * ((Fintype.card V : ℝ) - (S.card : ℝ))) =
        -lam₁ * (S.card : ℝ) ^ 2 := by nlinarith [heq_mul]
    have hray_eq : y ⬝ᵥ (M *ᵥ y) = lmin * (y ⬝ᵥ y) := by
      rw [hyy, hyMy, ← mul_div_assoc, div_eq_div_iff hN_ne hN_ne]
      nlinarith [h1, hN_pos]
    exact ⟨hyne, mulVec_eq_smul_of_dotProduct_eq_last hM.isSymm y hray_eq⟩
  · rintro ⟨hyne, heig⟩
    have hyy_pos : 0 < y ⬝ᵥ y := by
      by_contra! hle
      have h0 : y ⬝ᵥ y = 0 := le_antisymm hle (by
        simp only [dotProduct, ← sq]
        exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      exact hyne (funext fun v ↦ sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
          (by simpa [dotProduct, sq] using h0) v (Finset.mem_univ v)))
    have hray_eq : y ⬝ᵥ (M *ᵥ y) = lmin * (y ⬝ᵥ y) := by
      rw [heig, dotProduct_smul, smul_eq_mul]
    rw [hyy, hyMy, ← mul_div_assoc, div_eq_div_iff hN_ne hN_ne] at hray_eq
    have hS0 : S.card ≠ 0 := fun hs ↦ by
      rw [hyy, hs, Nat.cast_zero, zero_mul, zero_div] at hyy_pos
      linarith
    have hSpos : (0 : ℝ) < S.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS0)
    have hmul :
        (S.card : ℝ) * ((lam₁ - lmin) * (S.card : ℝ) + lmin * (Fintype.card V : ℝ)) = 0 := by
      nlinarith
    have hlin : (lam₁ - lmin) * (S.card : ℝ) + lmin * (Fintype.card V : ℝ) = 0 :=
      (mul_eq_zero.mp hmul).resolve_left hSpos.ne'
    rw [div_mul_eq_mul_div, eq_div_iff hden_pos.ne']
    linarith

/-! ### 3. Pseudoadjacency of `pseudoWreathMatrix` for `1 < k < n - 1`, `2 * k ≠ n` -/

private lemma wreathGraph_adj_of_two_le_two_mul_lt {n r : ℕ} [NeZero n]
    (hr2 : 2 ≤ r) (h2r : 2 * r < n) :
    ∃ ℱ₁ ℱ₂ : Wreath n r, (wreathGraph n r).Adj ℱ₁ ℱ₂ := by
  let π : Equiv.Perm (ZMod n) := Equiv.swap ((r + 2 : ℕ) : ZMod n) ((2 * r + 1 : ℕ) : ZMod n)
  let B : Finset (ZMod n) := Finset.cyclicShiftBlock n r (r : ZMod n)
  have hB_mem : B ∈ (wreathId n r).val := by
    rw [wreathId_val, Finset.mem_wreath_iff_exists_cyclicShiftBlock]
    refine ⟨1, ?_⟩
    have hmap1 : ∀ S : Finset (ZMod n), S.map (1 : Equiv.Perm (ZMod n)).toEmbedding = S := by
      intro S; ext x; simp only [Finset.mem_map_equiv]; rfl
    rw [hmap1, one_mul]
  refine ⟨wreathId n r, π • wreathId n r, wreathGraph_adj.mpr ⟨?_, ?_⟩⟩
  · intro hEq
    have hD_mem : B.map π.toEmbedding ∈ (wreathId n r).val := by
      rw [hEq]
      exact (map_mem_smul_wreath_iff π (wreathId n r) B).mpr hB_mem
    rw [wreathId_val, Finset.mem_wreath_iff_exists_cyclicShiftBlock] at hD_mem
    obtain ⟨i, hi_eq⟩ := hD_mem
    have hmap1 : ∀ S : Finset (ZMod n), S.map (1 : Equiv.Perm (ZMod n)).toEmbedding = S := by
      intro S; ext x; simp only [Finset.mem_map_equiv]; rfl
    rw [hmap1] at hi_eq
    let D := B.map π.toEmbedding
    have hi_eq' : D = Finset.cyclicShiftBlock n r (i * (r : ZMod n)) := hi_eq.symm
    have hiff_B : ∀ m : ℕ, 1 ≤ m → m ≤ n →
        ((m : ZMod n) ∈ B ↔ r + 1 ≤ m ∧ m ≤ 2 * r) := by
      intro m hm1 hmn
      rw [Finset.mem_cyclicShiftBlock]
      constructor
      · rintro ⟨t, ⟨ht1, htr⟩, hEq⟩
        have hcast : (r : ZMod n) + (t : ZMod n) = ((r + t : ℕ) : ZMod n) := by push_cast; ring
        rw [hcast] at hEq
        have heq_nat := natCast_inj_one_le (by omega) (by omega) hm1 hmn hEq
        omega
      · rintro ⟨h1, h2⟩
        refine ⟨m - r, ⟨by omega, by omega⟩, ?_⟩
        have hcast : (r : ZMod n) + ((m - r : ℕ) : ZMod n) = (m : ZMod n) := by
          rw [Nat.cast_sub (by omega)]; ring
        exact hcast
    have hr1_in : ((r + 1 : ℕ) : ZMod n) ∈ D := by
      refine Finset.mem_map.mpr ⟨((r + 1 : ℕ) : ZMod n),
        (hiff_B (r + 1) (by omega) (by omega)).mpr ⟨le_rfl, by omega⟩, ?_⟩
      have hne1 : ((r + 1 : ℕ) : ZMod n) ≠ ((r + 2 : ℕ) : ZMod n) := fun h ↦ by
        have := natCast_inj_one_le (by omega) (by omega) (by omega) (by omega) h; omega
      have hne2 : ((r + 1 : ℕ) : ZMod n) ≠ ((2 * r + 1 : ℕ) : ZMod n) := fun h ↦ by
        have := natCast_inj_one_le (by omega) (by omega) (by omega) (by omega) h; omega
      exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
    have hr1_next_out : ((r + 1 : ℕ) : ZMod n) + 1 ∉ D := by
      have heq_add : ((r + 1 : ℕ) : ZMod n) + 1 = ((r + 2 : ℕ) : ZMod n) := by
        push_cast; ring
      rw [heq_add, Finset.mem_map_equiv]
      change π.symm ((r + 2 : ℕ) : ZMod n) ∈ B → False
      rw [Equiv.symm_swap, Equiv.swap_apply_left, hiff_B (2 * r + 1) (by omega) (by omega)]
      omega
    have h2r1_in : ((2 * r + 1 : ℕ) : ZMod n) ∈ D := by
      refine Finset.mem_map.mpr ⟨((r + 2 : ℕ) : ZMod n),
        (hiff_B (r + 2) (by omega) (by omega)).mpr ⟨by omega, by omega⟩, ?_⟩
      simp [π]
    have h2r1_next_out : ((2 * r + 1 : ℕ) : ZMod n) + 1 ∉ D := by
      rw [Finset.mem_map_equiv]
      change π.symm (((2 * r + 1 : ℕ) : ZMod n) + 1) ∈ B → False
      by_cases hn_eq : n = 2 * r + 1
      · have h1 : ((2 * r + 1 : ℕ) : ZMod n) + 1 = ((1 : ℕ) : ZMod n) := by
          rw [← hn_eq, ZMod.natCast_self, zero_add, Nat.cast_one]
        have hne1 : ((1 : ℕ) : ZMod n) ≠ ((r + 2 : ℕ) : ZMod n) := fun h ↦ by
          have := natCast_inj_one_le (n := n) (x := 1) (y := r + 2)
            le_rfl (by omega) (by omega) (by omega) h
          omega
        have hne2 : ((1 : ℕ) : ZMod n) ≠ ((2 * r + 1 : ℕ) : ZMod n) := fun h ↦ by
          have := natCast_inj_one_le (n := n) (x := 1) (y := 2 * r + 1)
            le_rfl (by omega) (by omega) (by omega) h
          omega
        rw [h1, Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hne1 hne2, hiff_B 1 le_rfl (by omega)]
        omega
      · have hn_gt : 2 * r + 2 ≤ n := by omega
        have heq2 : ((2 * r + 1 : ℕ) : ZMod n) + 1 = ((2 * r + 2 : ℕ) : ZMod n) := by
          push_cast; ring
        have hne1 : ((2 * r + 2 : ℕ) : ZMod n) ≠ ((r + 2 : ℕ) : ZMod n) := fun h ↦ by
          have := natCast_inj_one_le (n := n) (by omega) hn_gt (by omega) (by omega) h
          omega
        have hne2 : ((2 * r + 2 : ℕ) : ZMod n) ≠ ((2 * r + 1 : ℕ) : ZMod n) := fun h ↦ by
          have := natCast_inj_one_le (n := n) (by omega) hn_gt (by omega) (by omega) h
          omega
        rw [heq2, Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hne1 hne2,
          hiff_B (2 * r + 2) (by omega) hn_gt]
        omega
    have hx1 := (Finset.mem_cyclicShiftBlock_and_add_one_notMem_iff (by omega : 1 ≤ r)
      (by omega : r < n) (i * (r : ZMod n)) ((r + 1 : ℕ) : ZMod n)).mp
      ⟨hi_eq' ▸ hr1_in, hi_eq' ▸ hr1_next_out⟩
    have hx2 := (Finset.mem_cyclicShiftBlock_and_add_one_notMem_iff (by omega : 1 ≤ r)
      (by omega : r < n) (i * (r : ZMod n)) ((2 * r + 1 : ℕ) : ZMod n)).mp
      ⟨hi_eq' ▸ h2r1_in, hi_eq' ▸ h2r1_next_out⟩
    have heq_pt := natCast_inj_one_le (n := n) (by omega) (by omega) (by omega) (by omega)
      (hx1.trans hx2.symm)
    omega
  · rw [Finset.not_disjoint_iff]
    let T₀ := Finset.cyclicShiftBlock n r (0 : ZMod n)
    have hT0_mem : T₀ ∈ (wreathId n r).val := by
      rw [wreathId_val, Finset.mem_wreath_iff_exists_cyclicShiftBlock]
      refine ⟨0, ?_⟩
      ext x
      simp only [Finset.mem_map_equiv]
      rw [zero_mul]
      rfl
    have hT0_fix : T₀.map π.toEmbedding = T₀ := by
      have hfix : ∀ x ∈ T₀, π x = x := fun x hx ↦ by
        rw [Finset.mem_cyclicShiftBlock] at hx
        obtain ⟨t, ⟨ht1, htr⟩, rfl⟩ := hx
        rw [zero_add]
        have hne1 : (t : ZMod n) ≠ ((r + 2 : ℕ) : ZMod n) := fun h ↦ by
          have := natCast_inj_one_le (n := n) ht1 (by omega) (by omega) (by omega) h; omega
        have hne2 : (t : ZMod n) ≠ ((2 * r + 1 : ℕ) : ZMod n) := fun h ↦ by
          have := natCast_inj_one_le (n := n) ht1 (by omega) (by omega) (by omega) h; omega
        exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
      ext z
      simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨x, hx, rfl⟩; rw [hfix x hx]; exact hx
      · intro hz; exact ⟨z, hz, hfix z hz⟩
    refine ⟨T₀, hT0_mem, ?_⟩
    rw [← hT0_fix]
    exact (map_mem_smul_wreath_iff π (wreathId n r) T₀).mpr hT0_mem

/-- Whenever `1 < k`, `k < n - 1`, and `2 * k ≠ n`, `pseudoWreathMatrix n k` is a pseudoadjacency
matrix of `wreathGraph n k` (`main.tex:217`). -/
theorem pseudoWreathMatrix_isPseudoadjacency {n k : ℕ} [NeZero n] (hk1 : 1 < k)
    (hkn : k < n - 1) (h2k : 2 * k ≠ n) :
    IsPseudoadjacency (wreathGraph n k) (pseudoWreathMatrix n k) := by
  have hmem := pseudoWreathMatrix_mem_weightedAdjSet (n := n) hk1.le (by omega)
  refine ⟨hmem.1, fun u v huv ↦ ?_, ?_⟩
  · by_cases heq : u = v
    · subst heq; exact hmem.2.1 u
    · exact hmem.2.2 u v heq huv
  · let lam₁ := (∑ ℱ' : Wreath n k, wreathMatrix n k (wreathId n k) ℱ') -
      ((n / Nat.gcd n k : ℕ) : ℝ)
    have hrow : ∀ u : Wreath n k, ∑ v : Wreath n k, pseudoWreathMatrix n k u v = lam₁ := by
      intro u
      simp only [pseudoWreathMatrix_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_sub_distrib]
      have h1 : ∑ v : Wreath n k, ((n / Nat.gcd n k : ℕ) : ℝ) *
          (1 : Matrix (Wreath n k) (Wreath n k) ℝ) u v = ((n / Nat.gcd n k : ℕ) : ℝ) := by
        rw [← Finset.mul_sum]
        simp [Matrix.one_apply]
      rw [h1, wreathMatrix_rowSum_const n k u]
    have hpos : 0 < lam₁ := by
      have hadj : ∃ ℱ₁ ℱ₂ : Wreath n k, (wreathGraph n k).Adj ℱ₁ ℱ₂ := by
        by_cases hlt : 2 * k < n
        · exact wreathGraph_adj_of_two_le_two_mul_lt hk1 hlt
        · have hgt : 2 * (n - k) < n := by omega
          have hr2 : 2 ≤ n - k := by omega
          obtain ⟨𝒢₁, 𝒢₂, hadj'⟩ := wreathGraph_adj_of_two_le_two_mul_lt hr2 hgt
          rw [wreathGraph_adj] at hadj'
          obtain ⟨π₁, hπ₁⟩ := 𝒢₁.isWreath
          obtain ⟨π₂, hπ₂⟩ := 𝒢₂.isWreath
          let ℱ₁ : Wreath n k := ⟨𝒢₁.val.image compl, ⟨π₁, by
            rw [hπ₁, Finset.image_compl_wreath (by omega), Nat.sub_sub_self (by omega)]⟩⟩
          let ℱ₂ : Wreath n k := ⟨𝒢₂.val.image compl, ⟨π₂, by
            rw [hπ₂, Finset.image_compl_wreath (by omega), Nat.sub_sub_self (by omega)]⟩⟩
          refine ⟨ℱ₁, ℱ₂, wreathGraph_adj.mpr ⟨?_, ?_⟩⟩
          · intro hEq
            apply hadj'.1
            apply Wreath.ext
            ext S
            have hmem1 : Sᶜ ∈ ℱ₁.val ↔ Sᶜ ∈ ℱ₂.val := by rw [hEq]
            simp only [ℱ₁, ℱ₂, Finset.mem_image] at hmem1
            constructor
            · intro hS
              obtain ⟨T, hT, hEqT⟩ := hmem1.mp ⟨S, hS, rfl⟩
              exact (compl_injective hEqT) ▸ hT
            · intro hS
              obtain ⟨T, hT, hEqT⟩ := hmem1.mpr ⟨S, hS, rfl⟩
              exact (compl_injective hEqT) ▸ hT
          · intro hd
            apply hadj'.2
            rw [Finset.disjoint_left] at hd ⊢
            intro S hS₁ hS₂
            exact hd (Finset.mem_image.mpr ⟨S, hS₁, rfl⟩) (Finset.mem_image.mpr ⟨S, hS₂, rfl⟩)
      obtain ⟨ℱ₁, ℱ₂, hadj'⟩ := hadj
      rw [wreathGraph_adj] at hadj'
      obtain ⟨hne, hnd⟩ := hadj'
      rw [← hrow ℱ₁]
      obtain ⟨T, hT1, hT2⟩ := Finset.not_disjoint_iff.mp hnd
      have hge1 : 1 ≤ pseudoWreathMatrix n k ℱ₁ ℱ₂ := by
        rw [pseudoWreathMatrix_apply, ite_eq_right hne]
        have hpos_card : 0 < #(ℱ₁.val ∩ ℱ₂.val) :=
          Finset.card_pos.mpr ⟨T, Finset.mem_inter.mpr ⟨hT1, hT2⟩⟩
        exact_mod_cast hpos_card
      have hle_sum : pseudoWreathMatrix n k ℱ₁ ℱ₂ ≤
          ∑ v : Wreath n k, pseudoWreathMatrix n k ℱ₁ v :=
        Finset.single_le_sum (fun v _ ↦ pseudoWreathMatrix_nonneg hk1.le (by omega) ℱ₁ v)
          (Finset.mem_univ ℱ₂)
      linarith
    exact ⟨lam₁, hpos, hrow⟩

end Papers.arxiv_2501_07269
