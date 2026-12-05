module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Muzychuk, Christian Pech, Andrew
   Woldar, "Classification of thin Jordan schemes", arXiv:2509.04068,
   https://arxiv.org/abs/2509.04068, DOI: https://doi.org/10.5802/alco.489. Original paper
   copyright (c) 2026 Mikhail Muzychuk, Christian Pech, Andrew Woldar, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Combinatorics.AssociationScheme.JordanBipartition
public import PaperLib.Combinatorics.AssociationScheme.JordanConfig
public import PaperLib.Combinatorics.AssociationScheme.Rainbow
public import PaperLib.Combinatorics.AssociationScheme.RainbowFusion
public import PaperLib.Combinatorics.AssociationScheme.RelCoherentConfig
public import PaperLib.Combinatorics.AssociationScheme.ThinCoherentConfig
public import Mathlib.Data.Matrix.Block

import Mathlib.Data.Fintype.BigOperators

/-!
# Section 3 and 3.1: Nonregular Jordan Schemes and Nonregular Thin Jordan Schemes

Formalizes Section 3 (Proposition L300) and Section 3.1 (Definition L325, Proposition L332,
Proposition L347, and Theorem L482) of Muzychuk–Pech–Woldar (*Classification of thin Jordan
schemes*, arXiv:2509.04068):

* `prop_L300`: For any nonregular Jordan scheme $(\Omega, S)$, $|S| / |\Omega| \le 3 / 2$, with
  equality if and only if all basic relations in $S$ are thin.
* `jAlg`, `prop_L332_clm1`: Block construction $\mathcal{J}(\mathcal{C}) \subseteq M_{2n}(F)$ for
  any commutative homogeneous coherent algebra $\mathcal{C}$ over a field $F$ with
  $\mathrm{char}(F) \neq 2$, plus the group specialization `jGroupRelSet G` / `jGroupAlg F G`.
* `prop_L347_clm2`: Every finite nonregular thin Jordan scheme is combinatorially isomorphic to
  `jGroupRelSet G` for some finite abelian group $G$ (and its coherent Jordan algebra is conjugate
  to `jGroupAlg F G`).
* `twoFiberGroupRelSet`, `relCoherentClosure_jGroupRelSet_eq`, and `thm_L482`: Classification and
  isomorphism criterion for nonregular thin Jordan schemes (`jGroupRelSet G ≅ jGroupRelSet H ↔
  G ≃* H`) together with the two-fiber WL-closure $\mathcal{W}$.
-/

public section

open scoped Matrix
open AssociationScheme

namespace Papers.arxiv_2509_04068

/-! ### Section 3: Rank-to-Order Bound for Nonregular Jordan Schemes (Proposition L300) -/

section RankOrderBound

private lemma exists_nonempty_of_not_isRegularRelRainbow {Ω : Type*} {S : Set (Set (Ω × Ω))}
    (hnreg : ¬ IsRegularRelRainbow S) : Nonempty Ω := by
  by_contra hemp
  rw [not_nonempty_iff] at hemp
  exact hnreg fun _ _ ↦ ⟨0, fun x ↦ hemp.elim x⟩

private lemma isThinRel_iff_ncard_eq_one_of_bipartite {Ω : Type*} [Finite Ω]
    {S : Set (Set (Ω × Ω))} (hJ : IsRelJordanScheme S) {s : Set (Ω × Ω)} (hs : s ∈ S)
    {A B : Set Ω} (hdisj : Disjoint A B) (hsub : s ⊆ A ×ˢ B) :
    IsThinRel s ↔ jordanIntersectionNumber s (relTranspose s) (fullDiagRel Ω) = 1 := by
  have hne := (IsRelJordanConfig.isRelRainbow hJ.1).nonempty hs
  have hpos : 0 < jordanIntersectionNumber s (relTranspose s) (fullDiagRel Ω) := by
    obtain ⟨⟨x, y⟩, hxy⟩ := hne
    have hxA : x ∈ A := (hsub hxy).1
    have hc : (relNbhd s x).Nonempty := ⟨y, hxy⟩
    have hnb := hJ.ncard_relNbhd_of_subset_bipartite hs hdisj hsub x
    have hpos_card : 0 < (relNbhd s x).ncard := hc.ncard_pos
    rw [hnb] at hpos_card
    simpa only [hxA, ↓reduceIte] using hpos_card
  have hsub_t : relTranspose s ⊆ B ×ˢ A := fun ⟨x, y⟩ hxy ↦ ⟨(hsub hxy).2, (hsub hxy).1⟩
  have hst : relTranspose s ∈ S := (IsRelJordanConfig.isRelRainbow hJ.1).relTranspose_mem hs
  have hcomm : jordanIntersectionNumber (relTranspose s) (relTranspose (relTranspose s))
      (fullDiagRel Ω) = jordanIntersectionNumber s (relTranspose s) (fullDiagRel Ω) := by
    rw [relTranspose_relTranspose]
    exact jordanIntersectionNumber_comm (relTranspose s) s (fullDiagRel Ω)
  rw [isThinRel_iff_ncard_le_one]
  constructor
  · intro ht
    obtain ⟨⟨x, _⟩, hxy⟩ := hne
    have h1 := (ht x).1
    rw [hJ.ncard_relNbhd_of_subset_bipartite hs hdisj hsub x] at h1
    have hxA : x ∈ A := (hsub hxy).1
    simp only [hxA, ↓reduceIte] at h1
    omega
  · intro hn x
    rw [hJ.ncard_relNbhd_of_subset_bipartite hs hdisj hsub x,
      hJ.ncard_relNbhd_of_subset_bipartite hst hdisj.symm hsub_t x, hcomm, hn]
    split_ifs <;> omega

private lemma isThinRel_iff_relValency_eq_one_of_regular {Ω : Type*} [Finite Ω] [Nonempty Ω]
    {S : Set (Set (Ω × Ω))} (hJ : IsRelJordanScheme S) {s : Set (Ω × Ω)} (hs : s ∈ S)
    (hreg : IsRegularRel s) (hreg_t : IsRegularRel (relTranspose s)) :
    IsThinRel s ↔ relValency s = 1 := by
  classical
  cases nonempty_fintype Ω
  have hne := (IsRelJordanConfig.isRelRainbow hJ.1).nonempty hs
  have hv_pos : 0 < relValency s := by
    obtain ⟨⟨x, y⟩, hxy⟩ := hne
    have hne_nb : (relNbhd s x).Nonempty := ⟨y, hxy⟩
    have h1 : 0 < (relNbhd s x).ncard := hne_nb.ncard_pos
    rwa [hreg.ncard_relNbhd_eq x] at h1
  have hcard_sum : ∀ r : Set (Ω × Ω), IsRegularRel r →
      r.ncard = relValency r * Fintype.card Ω := by
    intro r hr
    have hr_card : r.ncard = (Finset.univ.filter fun p : Ω × Ω ↦ p ∈ r).card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext p; simp
    have hprod : (Finset.univ.filter fun p : Ω × Ω ↦ p ∈ r).card =
        ∑ x : Ω, (Finset.univ.filter fun y : Ω ↦ (x, y) ∈ r).card := by
      simp_rw [Finset.card_filter, Fintype.sum_prod_type]
    have hterm : ∀ x : Ω, (Finset.univ.filter fun y : Ω ↦ (x, y) ∈ r).card = relValency r :=
      fun x ↦ by rw [card_filter_eq_ncard_relNbhd, hr.ncard_relNbhd_eq x]
    rw [hr_card, hprod, Finset.sum_congr rfl fun x _ ↦ hterm x, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, mul_comm]
  have hswap : (relTranspose s).ncard = s.ncard := by
    have hcard1 : (relTranspose s).ncard =
        (Finset.univ.filter fun p : Ω × Ω ↦ p ∈ relTranspose s).card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext p; simp
    have hcard2 : s.ncard = (Finset.univ.filter fun p : Ω × Ω ↦ p ∈ s).card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext p; simp
    rw [hcard1, hcard2]
    refine Finset.card_bij (fun p _ ↦ p.swap) (fun p hp ↦ ?_)
      (fun _ _ _ _ h ↦ Prod.swap_injective h) (fun p hp ↦ ⟨p.swap, ?_, Prod.swap_swap p⟩)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        mem_relTranspose_iff.mp (Finset.mem_filter.mp hp).2⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        mem_relTranspose_iff.mpr (by simpa using (Finset.mem_filter.mp hp).2)⟩
  have hvt : relValency (relTranspose s) = relValency s := by
    have h1 := hcard_sum (relTranspose s) hreg_t
    have h2 := hcard_sum s hreg
    rw [hswap, h2] at h1
    exact (Nat.eq_of_mul_eq_mul_right Fintype.card_pos h1).symm
  rw [isThinRel_iff_ncard_le_one]
  constructor
  · intro ht
    let x := Classical.arbitrary Ω
    have h1 := (ht x).1
    rw [hreg.ncard_relNbhd_eq x] at h1
    omega
  · intro hv x
    rw [hreg.ncard_relNbhd_eq x, hreg_t.ncard_relNbhd_eq x, hvt, hv]
    exact ⟨le_rfl, le_rfl⟩

/-- **Proposition (L300)** (`ratio`): For every nonregular Jordan scheme $(\Omega, S)$,
$|S| / |\Omega| \le 3 / 2$, with equality if and only if all basic relations in $S$ are thin. -/
theorem prop_L300 {Ω : Type*} [Finite Ω] {S : Set (Set (Ω × Ω))}
    (hJ : IsRelJordanScheme S) (hnreg : ¬ IsRegularRelRainbow S) :
    (2 * rainbowRank S ≤ 3 * Nat.card Ω ∧
      (2 * rainbowRank S = 3 * Nat.card Ω ↔ IsThinRelRainbow S)) ∧
    ((rainbowRank S : ℚ) / (Nat.card Ω : ℚ) ≤ 3 / 2 ∧
      ((rainbowRank S : ℚ) / (Nat.card Ω : ℚ) = 3 / 2 ↔ IsThinRelRainbow S)) := by
  classical
  have : Nonempty Ω := exists_nonempty_of_not_isRegularRelRainbow hnreg
  cases nonempty_fintype Ω
  obtain ⟨Ω₀, Ω₁, h0ne, _, huniv, hdisj, hcard_eq, hreg_iff, hnreg_sub⟩ :=
    hJ.exists_bipartition_of_not_isRegular hnreg
  let m : ℕ := Ω₀.ncard
  have hm_pos : 0 < m := h0ne.ncard_pos
  have hcard1 : Ω₁.ncard = m := hcard_eq.symm
  have hcard_univ : Nat.card Ω = 2 * m := by
    have hu := Set.ncard_union_add_ncard_inter Ω₀ Ω₁
    rw [huniv, hdisj.inter_eq, Set.ncard_empty, add_zero, Set.ncard_univ, ← hcard_eq] at hu
    omega
  let Sfin : Finset (Set (Ω × Ω)) := (IsRelJordanConfig.isRelRainbow hJ.1).finite.toFinset
  have hmem_Sfin : ∀ s : Set (Ω × Ω), s ∈ Sfin ↔ s ∈ S := fun s ↦
    Set.Finite.mem_toFinset _
  let Sr := Sfin.filter fun s ↦ IsRegularRel s
  let S01 := Sfin.filter fun s ↦ s ⊆ Ω₀ ×ˢ Ω₁
  let S10 := Sfin.filter fun s ↦ s ⊆ Ω₁ ×ˢ Ω₀
  have hdisj_r01 : Disjoint Sr S01 := Finset.disjoint_left.mpr fun s hr h01 ↦ by
    have hs : s ∈ S := (hmem_Sfin s).mp (Finset.mem_filter.mp hr).1
    have hsub_diag := (hreg_iff s hs).mp (Finset.mem_filter.mp hr).2
    have hsub_01 := (Finset.mem_filter.mp h01).2
    obtain ⟨⟨x, y⟩, hxy⟩ := (IsRelJordanConfig.isRelRainbow hJ.1).nonempty hs
    have hx0 : x ∈ Ω₀ := (hsub_01 hxy).1
    have hy1 : y ∈ Ω₁ := (hsub_01 hxy).2
    rcases hsub_diag hxy with ⟨_, hy0⟩ | ⟨hx1, _⟩
    · exact Set.disjoint_left.mp hdisj hy0 hy1
    · exact Set.disjoint_left.mp hdisj hx0 hx1
  have hdisj_r10 : Disjoint Sr S10 := Finset.disjoint_left.mpr fun s hr h10 ↦ by
    have hs : s ∈ S := (hmem_Sfin s).mp (Finset.mem_filter.mp hr).1
    have hsub_diag := (hreg_iff s hs).mp (Finset.mem_filter.mp hr).2
    have hsub_10 := (Finset.mem_filter.mp h10).2
    obtain ⟨⟨x, y⟩, hxy⟩ := (IsRelJordanConfig.isRelRainbow hJ.1).nonempty hs
    have hx1 : x ∈ Ω₁ := (hsub_10 hxy).1
    have hy0 : y ∈ Ω₀ := (hsub_10 hxy).2
    rcases hsub_diag hxy with ⟨hx0, _⟩ | ⟨_, hy1⟩
    · exact Set.disjoint_left.mp hdisj hx0 hx1
    · exact Set.disjoint_left.mp hdisj hy0 hy1
  have hdisj_0110 : Disjoint S01 S10 := Finset.disjoint_left.mpr fun s h01 h10 ↦ by
    have hs : s ∈ S := (hmem_Sfin s).mp (Finset.mem_filter.mp h01).1
    obtain ⟨⟨x, y⟩, hxy⟩ := (IsRelJordanConfig.isRelRainbow hJ.1).nonempty hs
    exact Set.disjoint_left.mp hdisj ((Finset.mem_filter.mp h01).2 hxy).1
      ((Finset.mem_filter.mp h10).2 hxy).1
  have hunion_S : Sfin = Sr ∪ S01 ∪ S10 := by
    ext s
    simp only [Finset.mem_union, Finset.mem_filter, Sr, S01, S10]
    constructor
    · intro hs
      have hsS : s ∈ S := (hmem_Sfin s).mp hs
      by_cases hreg : IsRegularRel s
      · exact Or.inl (Or.inl ⟨hs, hreg⟩)
      · rcases hnreg_sub s hsS hreg with h01 | h10
        · exact Or.inl (Or.inr ⟨hs, h01⟩)
        · exact Or.inr ⟨hs, h10⟩
    · rintro ((⟨hs, _⟩ | ⟨hs, _⟩) | ⟨hs, _⟩) <;> exact hs
  have hrank_split : rainbowRank S = Sr.card + S01.card + S10.card := by
    rw [rainbowRank_def, ← (IsRelJordanConfig.isRelRainbow hJ.1).finite.coe_toFinset,
      Set.ncard_coe_finset]
    change Sfin.card = Sr.card + S01.card + S10.card
    rw [hunion_S,
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_r10, hdisj_0110⟩),
      Finset.card_union_of_disjoint hdisj_r01]
  have hsum_bi : ∀ (B : Finset (Set (Ω × Ω))) (A C : Set Ω),
      (∀ s ∈ B, s ∈ S ∧ s ⊆ A ×ˢ C) →
      (∀ x y : Ω, (x, y) ∈ A ×ˢ C → ∃ s ∈ B, (x, y) ∈ s) →
      ∑ s ∈ B, s.ncard = A.ncard * C.ncard := by
    intro B A C hsub hcov
    let f : Set (Ω × Ω) → Finset (Ω × Ω) := fun s ↦ Finset.univ.filter fun p ↦ p ∈ s
    have hdisj_f : (B : Set (Set (Ω × Ω))).PairwiseDisjoint f := by
      intro s₁ hs₁ s₂ hs₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro ⟨x, y⟩ h1 h2
      exact hne ((IsRelJordanConfig.isRelRainbow hJ.1).eq_of_mem (hsub s₁ hs₁).1
        (hsub s₂ hs₂).1 (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2)
    have hbi : B.biUnion f = Finset.univ.filter fun p : Ω × Ω ↦ p ∈ A ×ˢ C := by
      ext ⟨x, y⟩
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, f]
      refine ⟨fun ⟨s, hsB, hxy⟩ ↦ (hsub s hsB).2 hxy, fun hxy ↦ ?_⟩
      obtain ⟨s, hsB, hxy_s⟩ := hcov x y hxy
      exact ⟨s, hsB, hxy_s⟩
    have hc : (B.biUnion f).card = ∑ s ∈ B, s.ncard := by
      rw [Finset.card_biUnion hdisj_f]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← Set.ncard_coe_finset]
      congr 1; ext p; simp [f]
    rw [← hc, hbi, ← Set.ncard_coe_finset]
    have heq_set : (↑(Finset.univ.filter fun p : Ω × Ω ↦ p ∈ A ×ˢ C) : Set (Ω × Ω)) = A ×ˢ C := by
      ext p; simp
    rw [heq_set, Set.ncard_prod]
  let nb : Set (Ω × Ω) → ℕ := fun s ↦ jordanIntersectionNumber s (relTranspose s) (fullDiagRel Ω)
  have hS01_sum : ∑ s ∈ S01, nb s = m := by
    have h1 := hsum_bi S01 Ω₀ Ω₁
      (fun s hs ↦ ⟨(hmem_Sfin s).mp (Finset.mem_filter.mp hs).1, (Finset.mem_filter.mp hs).2⟩)
      (fun x y ⟨hx, hy⟩ ↦ by
        let s := relAt S x y
        have hs : s ∈ S := (IsRelJordanConfig.isRelRainbow hJ.1).relAt_mem x y
        have hxy : (x, y) ∈ s := (IsRelJordanConfig.isRelRainbow hJ.1).mem_relAt x y
        have hs01 : s ∈ S01 := by
          rw [Finset.mem_filter, hmem_Sfin]
          refine ⟨hs, ?_⟩
          by_cases hreg : IsRegularRel s
          · exfalso
            rcases (hreg_iff s hs).mp hreg hxy with ⟨_, hy0⟩ | ⟨hx1, _⟩
            · exact Set.disjoint_left.mp hdisj hy0 hy
            · exact Set.disjoint_left.mp hdisj hx hx1
          · rcases hnreg_sub s hs hreg with h01 | h10
            · exact h01
            · exfalso; exact Set.disjoint_left.mp hdisj hx (h10 hxy).1
        exact ⟨s, hs01, hxy⟩)
    rw [hcard1] at h1
    have h2 : ∑ s ∈ S01, s.ncard = (∑ s ∈ S01, nb s) * m := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      exact hJ.ncard_of_subset_bipartite ((hmem_Sfin s).mp (Finset.mem_filter.mp hs).1)
        hdisj (Finset.mem_filter.mp hs).2
    rw [h2] at h1
    exact Nat.eq_of_mul_eq_mul_right hm_pos h1
  have hS10_sum : ∑ s ∈ S10, nb s = m := by
    have h1 := hsum_bi S10 Ω₁ Ω₀
      (fun s hs ↦ ⟨(hmem_Sfin s).mp (Finset.mem_filter.mp hs).1, (Finset.mem_filter.mp hs).2⟩)
      (fun x y ⟨hx, hy⟩ ↦ by
        let s := relAt S x y
        have hs : s ∈ S := (IsRelJordanConfig.isRelRainbow hJ.1).relAt_mem x y
        have hxy : (x, y) ∈ s := (IsRelJordanConfig.isRelRainbow hJ.1).mem_relAt x y
        have hs10 : s ∈ S10 := by
          rw [Finset.mem_filter, hmem_Sfin]
          refine ⟨hs, ?_⟩
          by_cases hreg : IsRegularRel s
          · exfalso
            rcases (hreg_iff s hs).mp hreg hxy with ⟨hx0, _⟩ | ⟨_, hy1⟩
            · exact Set.disjoint_left.mp hdisj hx0 hx
            · exact Set.disjoint_left.mp hdisj hy hy1
          · rcases hnreg_sub s hs hreg with h01 | h10
            · exfalso; exact Set.disjoint_left.mp hdisj (h01 hxy).1 hx
            · exact h10
        exact ⟨s, hs10, hxy⟩)
    rw [hcard1] at h1
    have h2 : ∑ s ∈ S10, s.ncard = (∑ s ∈ S10, nb s) * m := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [hJ.ncard_of_subset_bipartite ((hmem_Sfin s).mp (Finset.mem_filter.mp hs).1)
        hdisj.symm (Finset.mem_filter.mp hs).2, hcard1]
    rw [h2] at h1
    exact Nat.eq_of_mul_eq_mul_right hm_pos h1
  have hSr_sum : ∑ s ∈ Sr, relValency s = m := by
    let f : Set (Ω × Ω) → Finset (Ω × Ω) := fun s ↦ Finset.univ.filter fun p ↦ p ∈ s
    have hdisj_f : (Sr : Set (Set (Ω × Ω))).PairwiseDisjoint f := by
      intro s₁ hs₁ s₂ hs₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro ⟨x, y⟩ h1 h2
      exact hne ((IsRelJordanConfig.isRelRainbow hJ.1).eq_of_mem
        ((hmem_Sfin s₁).mp (Finset.mem_filter.mp hs₁).1)
        ((hmem_Sfin s₂).mp (Finset.mem_filter.mp hs₂).1)
        (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2)
    have hbi : Sr.biUnion f =
        Finset.univ.filter fun p : Ω × Ω ↦ p ∈ (Ω₀ ×ˢ Ω₀) ∪ (Ω₁ ×ˢ Ω₁) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, f]
      constructor
      · rintro ⟨s, hs, hxy⟩
        exact (hreg_iff s ((hmem_Sfin s).mp (Finset.mem_filter.mp hs).1)).mp
          (Finset.mem_filter.mp hs).2 hxy
      · intro hxy
        let s := relAt S x y
        have hs : s ∈ S := (IsRelJordanConfig.isRelRainbow hJ.1).relAt_mem x y
        have hp : (x, y) ∈ s := (IsRelJordanConfig.isRelRainbow hJ.1).mem_relAt x y
        have hs_reg : IsRegularRel s := (hreg_iff s hs).mpr (by
          by_contra hnot
          have hns : ¬ IsRegularRel s := fun hr ↦ hnot ((hreg_iff s hs).mp hr)
          rcases hnreg_sub s hs hns with h01 | h10
          · rcases hxy with ⟨_, hy0⟩ | ⟨hx1, _⟩
            · exact Set.disjoint_left.mp hdisj hy0 (h01 hp).2
            · exact Set.disjoint_left.mp hdisj (h01 hp).1 hx1
          · rcases hxy with ⟨hx0, _⟩ | ⟨_, hy1⟩
            · exact Set.disjoint_left.mp hdisj hx0 (h10 hp).1
            · exact Set.disjoint_left.mp hdisj (h10 hp).2 hy1)
        exact ⟨s, Finset.mem_filter.mpr ⟨(hmem_Sfin s).mpr hs, hs_reg⟩, hp⟩
    have hc1 : (Sr.biUnion f).card = ∑ s ∈ Sr, s.ncard := by
      rw [Finset.card_biUnion hdisj_f]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← Set.ncard_coe_finset]; congr 1; ext p; simp [f]
    have hc2 : (Finset.univ.filter fun p : Ω × Ω ↦ p ∈ (Ω₀ ×ˢ Ω₀) ∪ (Ω₁ ×ˢ Ω₁)).card =
        2 * m * m := by
      rw [← Set.ncard_coe_finset]
      have heq_set : (↑(Finset.univ.filter fun p : Ω × Ω ↦ p ∈ (Ω₀ ×ˢ Ω₀) ∪ (Ω₁ ×ˢ Ω₁)) :
          Set (Ω × Ω)) = (Ω₀ ×ˢ Ω₀) ∪ (Ω₁ ×ˢ Ω₁) := by ext p; simp
      rw [heq_set]
      have hdj : Disjoint (Ω₀ ×ˢ Ω₀) (Ω₁ ×ˢ Ω₁) := Set.disjoint_left.mpr fun ⟨x, _⟩ h0 h1 ↦
        Set.disjoint_left.mp hdisj h0.1 h1.1
      rw [Set.ncard_union_eq hdj, Set.ncard_prod, Set.ncard_prod, ← hcard_eq]
      change m * m + m * m = 2 * m * m
      ring
    have hsum_eq : ∑ s ∈ Sr, s.ncard = (∑ s ∈ Sr, relValency s) * (2 * m) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hs_reg : IsRegularRel s := (Finset.mem_filter.mp hs).2
      have hs_card : s.ncard = (Finset.univ.filter fun p : Ω × Ω ↦ p ∈ s).card := by
        rw [← Set.ncard_coe_finset]
        congr 1; ext p; simp
      have hprod : (Finset.univ.filter fun p : Ω × Ω ↦ p ∈ s).card =
          ∑ x : Ω, (Finset.univ.filter fun y : Ω ↦ (x, y) ∈ s).card := by
        simp_rw [Finset.card_filter, Fintype.sum_prod_type]
      have hterm : ∀ x : Ω, (Finset.univ.filter fun y : Ω ↦ (x, y) ∈ s).card = relValency s :=
        fun x ↦ by rw [card_filter_eq_ncard_relNbhd, hs_reg.ncard_relNbhd_eq x]
      rw [hs_card, hprod, Finset.sum_congr rfl fun x _ ↦ hterm x, Finset.sum_const,
        Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card, hcard_univ, mul_comm]
    have hmul : (∑ s ∈ Sr, relValency s) * (2 * m) = m * (2 * m) := by
      rw [← hsum_eq, ← hc1, hbi, hc2]
      ring
    exact Nat.eq_of_mul_eq_mul_right (by omega) hmul
  have hnb01_ge : ∀ s ∈ S01, 1 ≤ nb s := fun s hs ↦ by
    have hsS := (hmem_Sfin s).mp (Finset.mem_filter.mp hs).1
    obtain ⟨⟨x, y⟩, hxy⟩ := (IsRelJordanConfig.isRelRainbow hJ.1).nonempty hsS
    have hxA : x ∈ Ω₀ := (Finset.mem_filter.mp hs).2 hxy |>.1
    have hne_nb : (relNbhd s x).Nonempty := ⟨y, hxy⟩
    have hpos : 0 < (relNbhd s x).ncard := hne_nb.ncard_pos
    rw [hJ.ncard_relNbhd_of_subset_bipartite hsS hdisj (Finset.mem_filter.mp hs).2 x] at hpos
    dsimp only [nb]
    simp only [hxA, ↓reduceIte] at hpos
    omega
  have hnb10_ge : ∀ s ∈ S10, 1 ≤ nb s := fun s hs ↦ by
    have hsS := (hmem_Sfin s).mp (Finset.mem_filter.mp hs).1
    obtain ⟨⟨x, y⟩, hxy⟩ := (IsRelJordanConfig.isRelRainbow hJ.1).nonempty hsS
    have hxA : x ∈ Ω₁ := (Finset.mem_filter.mp hs).2 hxy |>.1
    have hne_nb : (relNbhd s x).Nonempty := ⟨y, hxy⟩
    have hpos : 0 < (relNbhd s x).ncard := hne_nb.ncard_pos
    rw [hJ.ncard_relNbhd_of_subset_bipartite hsS hdisj.symm
      (Finset.mem_filter.mp hs).2 x] at hpos
    dsimp only [nb]
    simp only [hxA, ↓reduceIte] at hpos
    omega
  have hval_ge : ∀ s ∈ Sr, 1 ≤ relValency s := fun s hs ↦ by
    have hsS := (hmem_Sfin s).mp (Finset.mem_filter.mp hs).1
    obtain ⟨⟨x, y⟩, hxy⟩ := (IsRelJordanConfig.isRelRainbow hJ.1).nonempty hsS
    have hne_nb : (relNbhd s x).Nonempty := ⟨y, hxy⟩
    have hpos : 0 < (relNbhd s x).ncard := hne_nb.ncard_pos
    rwa [(Finset.mem_filter.mp hs).2.ncard_relNbhd_eq x] at hpos
  have hS01_le : S01.card ≤ m := by
    calc S01.card = ∑ _ ∈ S01, 1 := by simp
      _ ≤ ∑ s ∈ S01, nb s := Finset.sum_le_sum hnb01_ge
      _ = m := hS01_sum
  have hS10_le : S10.card ≤ m := by
    calc S10.card = ∑ _ ∈ S10, 1 := by simp
      _ ≤ ∑ s ∈ S10, nb s := Finset.sum_le_sum hnb10_ge
      _ = m := hS10_sum
  have hSr_le : Sr.card ≤ m := by
    calc Sr.card = ∑ _ ∈ Sr, 1 := by simp
      _ ≤ ∑ s ∈ Sr, relValency s := Finset.sum_le_sum hval_ge
      _ = m := hSr_sum
  have hle_nat : 2 * rainbowRank S ≤ 3 * Nat.card Ω := by
    rw [hrank_split, hcard_univ]; omega
  have heq_iff : 2 * rainbowRank S = 3 * Nat.card Ω ↔ IsThinRelRainbow S := by
    rw [hrank_split, hcard_univ]
    have hsum_eq_iff : Sr.card = m ∧ S01.card = m ∧ S10.card = m ↔ IsThinRelRainbow S := by
      have hr : Sr.card = m ↔ ∀ s ∈ Sr, IsThinRel s := by
        calc Sr.card = m ↔ ∑ _ ∈ Sr, 1 = ∑ s ∈ Sr, relValency s := by simp [hSr_sum]
          _ ↔ ∀ s ∈ Sr, 1 = relValency s :=
              Finset.sum_eq_sum_iff_of_le (fun s hs ↦ hval_ge s hs)
          _ ↔ ∀ s ∈ Sr, IsThinRel s := by
              refine forall₂_congr fun s hs ↦ ?_
              have hsS := (hmem_Sfin s).mp (Finset.mem_filter.mp hs).1
              have hreg_s := (Finset.mem_filter.mp hs).2
              have hsub_s := (hreg_iff s hsS).mp hreg_s
              have hsub_t : relTranspose s ⊆ (Ω₀ ×ˢ Ω₀) ∪ (Ω₁ ×ˢ Ω₁) := fun ⟨x, y⟩ hxy ↦
                (hsub_s hxy).elim (fun h ↦ Or.inl ⟨h.2, h.1⟩) (fun h ↦ Or.inr ⟨h.2, h.1⟩)
              have hreg_t := (hreg_iff (relTranspose s)
                ((IsRelJordanConfig.isRelRainbow hJ.1).relTranspose_mem hsS)).mpr hsub_t
              rw [isThinRel_iff_relValency_eq_one_of_regular hJ hsS hreg_s hreg_t, eq_comm]
      have h01 : S01.card = m ↔ ∀ s ∈ S01, IsThinRel s := by
        calc S01.card = m ↔ ∑ _ ∈ S01, 1 = ∑ s ∈ S01, nb s := by simp [hS01_sum]
          _ ↔ ∀ s ∈ S01, 1 = nb s := Finset.sum_eq_sum_iff_of_le (fun s hs ↦ hnb01_ge s hs)
          _ ↔ ∀ s ∈ S01, IsThinRel s := by
              refine forall₂_congr fun s hs ↦ ?_
              have hsS := (hmem_Sfin s).mp (Finset.mem_filter.mp hs).1
              rw [isThinRel_iff_ncard_eq_one_of_bipartite hJ hsS hdisj
                (Finset.mem_filter.mp hs).2, eq_comm]
      have h10 : S10.card = m ↔ ∀ s ∈ S10, IsThinRel s := by
        calc S10.card = m ↔ ∑ _ ∈ S10, 1 = ∑ s ∈ S10, nb s := by simp [hS10_sum]
          _ ↔ ∀ s ∈ S10, 1 = nb s := Finset.sum_eq_sum_iff_of_le (fun s hs ↦ hnb10_ge s hs)
          _ ↔ ∀ s ∈ S10, IsThinRel s := by
              refine forall₂_congr fun s hs ↦ ?_
              have hsS := (hmem_Sfin s).mp (Finset.mem_filter.mp hs).1
              rw [isThinRel_iff_ncard_eq_one_of_bipartite hJ hsS hdisj.symm
                (Finset.mem_filter.mp hs).2, eq_comm]
      rw [hr, h01, h10]
      constructor
      · rintro ⟨hr', h01', h10'⟩ s hs
        have hs' : s ∈ Sr ∪ S01 ∪ S10 := by rw [← hunion_S, hmem_Sfin]; exact hs
        rcases Finset.mem_union.mp hs' with h1 | h10''
        · rcases Finset.mem_union.mp h1 with hr'' | h01''
          · exact hr' s hr''
          · exact h01' s h01''
        · exact h10' s h10''
      · intro hthin
        refine ⟨fun s hs ↦ hthin s ((hmem_Sfin s).mp (Finset.mem_filter.mp hs).1),
          fun s hs ↦ hthin s ((hmem_Sfin s).mp (Finset.mem_filter.mp hs).1),
          fun s hs ↦ hthin s ((hmem_Sfin s).mp (Finset.mem_filter.mp hs).1)⟩
    rw [← hsum_eq_iff]
    omega
  have hcard_q : (0 : ℚ) < (Nat.card Ω : ℚ) := by
    exact_mod_cast (by rw [hcard_univ]; omega : 0 < Nat.card Ω)
  refine ⟨⟨hle_nat, heq_iff⟩, ?_, ?_⟩
  · rw [div_le_div_iff₀ hcard_q (by norm_num : (0 : ℚ) < 2), mul_comm (rainbowRank S : ℚ) 2]
    exact_mod_cast hle_nat
  · rw [div_eq_div_iff (ne_of_gt hcard_q) (by norm_num : (2 : ℚ) ≠ 0)]
    have hq : (rainbowRank S : ℚ) * 2 = 3 * (Nat.card Ω : ℚ) ↔
        2 * rainbowRank S = 3 * Nat.card Ω := by
      have h1 : (rainbowRank S : ℚ) * 2 = 3 * (Nat.card Ω : ℚ) ↔
          ((2 * rainbowRank S : ℕ) : ℚ) = ((3 * Nat.card Ω : ℕ) : ℚ) := by
        push_cast; constructor <;> intro h <;> linarith
      exact h1.trans Nat.cast_inj
    exact hq.trans heq_iff

end RankOrderBound

/-! ### Block Construction `𝒥(𝒞)` and Group Specialization `𝒥(G)` (Def L325, Prop L332) -/

section BlockJordanAlg

variable {X F : Type*} [Fintype X] [DecidableEq X] [Field F] [NeZero (2 : F)]

/-- **Definition (L325)**: Given a commutative homogeneous coherent algebra $\mathcal{C} \le
M_n(F)$ over a field $F$ with $\mathrm{char}(F) \neq 2$, the block space
$\mathcal{J}(\mathcal{C}) \subseteq M_{2n}(F)$ of matrices $\begin{bsmallmatrix} A & B \\ D & A
\end{bsmallmatrix}$ with $A, B, D \in \mathcal{C}$. -/
def jAlg (C : RainbowAlgebra X F) (hCmul : ∀ A ∈ C, ∀ B ∈ C, A * B ∈ C)
    (hCcomm : ∀ A ∈ C, ∀ B ∈ C, A * B = B * A) : CoherentJordanAlgebra (X ⊕ X) F where
  toSubmodule :=
    { carrier := {M : Matrix (X ⊕ X) (X ⊕ X) F |
        ∃ A ∈ C, ∃ B ∈ C, ∃ D ∈ C, M = Matrix.fromBlocks A B D A}
      zero_mem' := ⟨0, C.zero_mem, 0, C.zero_mem, 0, C.zero_mem, Matrix.fromBlocks_zero.symm⟩
      add_mem' := by
        intro M N hM hN
        rcases hM with ⟨A₁, hA₁, B₁, hB₁, D₁, hD₁, rfl⟩
        rcases hN with ⟨A₂, hA₂, B₂, hB₂, D₂, hD₂, rfl⟩
        exact ⟨A₁ + A₂, C.add_mem hA₁ hA₂, B₁ + B₂, C.add_mem hB₁ hB₂,
          D₁ + D₂, C.add_mem hD₁ hD₂, Matrix.fromBlocks_add A₁ B₁ D₁ A₁ A₂ B₂ D₂ A₂⟩
      smul_mem' := by
        intro c M hM
        rcases hM with ⟨A, hA, B, hB, D, hD, rfl⟩
        exact ⟨c • A, C.smul_mem c hA, c • B, C.smul_mem c hB, c • D, C.smul_mem c hD,
          Matrix.fromBlocks_smul c A B D A⟩ }
  one_mem' := ⟨1, C.one_mem, 0, C.zero_mem, 0, C.zero_mem, Matrix.fromBlocks_one.symm⟩
  allOnes_mem' := by
    refine ⟨allOnes X F, C.allOnes_mem, allOnes X F, C.allOnes_mem,
      allOnes X F, C.allOnes_mem, ?_⟩
    ext (x | x) (y | y) <;> simp [allOnes_apply]
  transpose_mem' := by
    intro M hM
    rcases hM with ⟨A, hA, B, hB, D, hD, rfl⟩
    exact ⟨Aᵀ, C.transpose_mem hA, Dᵀ, C.transpose_mem hD, Bᵀ, C.transpose_mem hB,
      Matrix.fromBlocks_transpose A B D A⟩
  hadamard_mem' := by
    intro M hM N hN
    rcases hM with ⟨A₁, hA₁, B₁, hB₁, D₁, hD₁, rfl⟩
    rcases hN with ⟨A₂, hA₂, B₂, hB₂, D₂, hD₂, rfl⟩
    refine ⟨Matrix.hadamard A₁ A₂, C.hadamard_mem hA₁ hA₂,
      Matrix.hadamard B₁ B₂, C.hadamard_mem hB₁ hB₂,
      Matrix.hadamard D₁ D₂, C.hadamard_mem hD₁ hD₂, ?_⟩
    ext (x | x) (y | y) <;> simp
  jordanMul_mem' := by
    intro M hM N hN
    rcases hM with ⟨A₁, hA₁, B₁, hB₁, D₁, hD₁, rfl⟩
    rcases hN with ⟨A₂, hA₂, B₂, hB₂, D₂, hD₂, rfl⟩
    have hmul := Matrix.fromBlocks_multiply A₁ B₁ D₁ A₁ A₂ B₂ D₂ A₂
    have hmul' := Matrix.fromBlocks_multiply A₂ B₂ D₂ A₂ A₁ B₁ D₁ A₁
    have h2 : (2 : F) ≠ 0 := NeZero.ne 2
    let A' := (2 : F)⁻¹ • ((2 : F) • (A₁ * A₂) + B₁ * D₂ + B₂ * D₁)
    let B' := (2 : F)⁻¹ • (2 : F) • (A₁ * B₂ + B₁ * A₂)
    let D' := (2 : F)⁻¹ • (2 : F) • (D₁ * A₂ + A₁ * D₂)
    have hA' : A' ∈ C := C.smul_mem _ (C.add_mem (C.add_mem (C.smul_mem _ (hCmul _ hA₁ _ hA₂))
      (hCmul _ hB₁ _ hD₂)) (hCmul _ hB₂ _ hD₁))
    have hB' : B' ∈ C :=
      C.smul_mem _ (C.smul_mem _ (C.add_mem (hCmul _ hA₁ _ hB₂) (hCmul _ hB₁ _ hA₂)))
    have hD' : D' ∈ C :=
      C.smul_mem _ (C.smul_mem _ (C.add_mem (hCmul _ hD₁ _ hA₂) (hCmul _ hA₁ _ hD₂)))
    refine ⟨A', hA', B', hB', D', hD', ?_⟩
    rw [jordanMul_def, hmul, hmul', Matrix.fromBlocks_add, Matrix.fromBlocks_smul]
    congr 1
    · congr 1; rw [hCcomm A₂ hA₂ A₁ hA₁, two_smul]; abel
    · congr 1; rw [hCcomm A₂ hA₂ B₁ hB₁, hCcomm B₂ hB₂ A₁ hA₁, two_smul]; abel
    · congr 1; rw [hCcomm D₂ hD₂ A₁ hA₁, hCcomm A₂ hA₂ D₁ hD₁, two_smul]; abel
    · congr 1
      rw [hCcomm D₁ hD₁ B₂ hB₂, hCcomm D₂ hD₂ B₁ hB₁, hCcomm A₂ hA₂ A₁ hA₁, two_smul]
      abel

lemma mem_jAlg_iff (C : RainbowAlgebra X F) (hCmul : ∀ A ∈ C, ∀ B ∈ C, A * B ∈ C)
    (hCcomm : ∀ A ∈ C, ∀ B ∈ C, A * B = B * A) {M : Matrix (X ⊕ X) (X ⊕ X) F} :
    M ∈ jAlg C hCmul hCcomm ↔ ∃ A ∈ C, ∃ B ∈ C, ∃ D ∈ C, M = Matrix.fromBlocks A B D A :=
  Iff.rfl

/-- **Proposition (L332)** (`clm1`): For every commutative homogeneous coherent algebra
$\mathcal{C} \le M_n(F)$ over a field $F$ with $\mathrm{char}(F) \neq 2$, $\mathcal{J}(\mathcal{C})$
is a homogeneous coherent Jordan algebra (and over $\mathbb{C}$ or `[CharZero F]`, its standard
basis is a relational Jordan scheme). -/
theorem prop_L332_clm1 (C : RainbowAlgebra X F) (hCmul : ∀ A ∈ C, ∀ B ∈ C, A * B ∈ C)
    (hCcomm : ∀ A ∈ C, ∀ B ∈ C, A * B = B * A) (hChom : C.IsHomogeneous) :
    (jAlg C hCmul hCcomm).toRainbowAlgebra.IsHomogeneous := by
  rw [RainbowAlgebra.isHomogeneous_iff_exists_diag_eq]
  rintro _ ⟨A, hA, B, hB, D, hD, rfl⟩
  obtain ⟨c, hc⟩ := RainbowAlgebra.isHomogeneous_iff_exists_diag_eq.mp hChom A hA
  refine ⟨c, fun i ↦ ?_⟩
  rcases i with x | x <;> simp [hc x]

theorem prop_L332_clm1_isRelJordanScheme [CharZero F] [Nonempty X] (C : RainbowAlgebra X F)
    (hCmul : ∀ A ∈ C, ∀ B ∈ C, A * B ∈ C) (hCcomm : ∀ A ∈ C, ∀ B ∈ C, A * B = B * A)
    (hChom : C.IsHomogeneous) :
    IsRelJordanScheme (jAlg C hCmul hCcomm).toRainbowAlgebra.relSet := by
  refine ⟨(jAlg C hCmul hCcomm).isRelJordanConfig_relSet, ?_⟩
  exact (RainbowAlgebra.isHomogeneous_iff_isHomogeneousRelRainbow _).mp
    (prop_L332_clm1 C hCmul hCcomm hChom)

end BlockJordanAlg

/-! ### Group Specialization `𝒥(G)` and Nonregularity (L345–347) -/

section GroupJordanScheme

/-- Basic relation of the regular thin scheme $\mathcal{A}(G,G)$ on a group $G$:
$\{(x, x g) \mid x \in G\}$. -/
def groupRegularRel {G : Type*} [Mul G] (g : G) : Set (G × G) :=
  {p : G × G | p.1 * g = p.2}

/-- Basic relation set of the regular thin scheme on $G$. -/
def groupRegularRelSet (G : Type*) [Mul G] : Set (Set (G × G)) :=
  Set.range (groupRegularRel (G := G))

lemma groupRegularRelSet_def (G : Type*) [Mul G] :
    groupRegularRelSet G = Set.range (groupRegularRel (G := G)) := by rfl

lemma mem_groupRegularRelSet_iff {G : Type*} [Mul G] {s : Set (G × G)} :
    s ∈ groupRegularRelSet G ↔ ∃ g : G, groupRegularRel g = s := by rfl

@[simp] lemma mem_groupRegularRel_iff {G : Type*} [Mul G] {g x y : G} :
    (x, y) ∈ groupRegularRel g ↔ x * g = y := by rfl

lemma groupRegularRel_one {G : Type*} [Monoid G] :
    groupRegularRel (1 : G) = fullDiagRel G := by
  ext ⟨x, y⟩
  simp [mem_fullDiagRel_iff]

lemma relTranspose_groupRegularRel {G : Type*} [Group G] (g : G) :
    relTranspose (groupRegularRel g) = groupRegularRel g⁻¹ := by
  ext ⟨x, y⟩
  simp [mem_relTranspose_iff, eq_mul_inv_iff_mul_eq, eq_comm]

lemma isRelRainbow_groupRegularRelSet {G : Type*} [Group G] :
    IsRelRainbow (groupRegularRelSet G) := by
  rw [isRelRainbow_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ ⟨g, rfl⟩
    exact ⟨(1, g), by simp⟩
  · intro x y
    refine ⟨groupRegularRel (x⁻¹ * y), ⟨⟨x⁻¹ * y, rfl⟩, by simp⟩, fun s ⟨hs, hxy⟩ ↦ ?_⟩
    rcases hs with ⟨g, rfl⟩
    congr 1
    exact eq_inv_mul_iff_mul_eq.mpr hxy
  · exact ⟨{fullDiagRel G}, Set.singleton_subset_iff.mpr ⟨1, groupRegularRel_one⟩,
      Set.sUnion_singleton _⟩
  · rintro _ ⟨g, rfl⟩
    rw [relTranspose_groupRegularRel]
    exact ⟨g⁻¹, rfl⟩

/-- Diagonal basic relation of $\mathcal{J}(G)$ indexed by $g \in G$:
$\{(x_0, (x g)_0), (x_1, (x g)_1) \mid x \in G\}$. -/
def jDiagRel {G : Type*} [Mul G] (g : G) : Set ((G ⊕ G) × (G ⊕ G)) :=
  {p : (G ⊕ G) × (G ⊕ G) |
    (∃ x : G, p = (Sum.inl x, Sum.inl (x * g))) ∨
    (∃ x : G, p = (Sum.inr x, Sum.inr (x * g)))}

/-- Off-diagonal $(0,1)$-relation of $\mathcal{J}(G)$ indexed by $g \in G$:
$\{(x_0, (x g)_1) \mid x \in G\}$. -/
def jOff01Rel {G : Type*} [Mul G] (g : G) : Set ((G ⊕ G) × (G ⊕ G)) :=
  {p : (G ⊕ G) × (G ⊕ G) | ∃ x : G, p = (Sum.inl x, Sum.inr (x * g))}

/-- Off-diagonal $(1,0)$-relation of $\mathcal{J}(G)$ indexed by $g \in G$:
$\{(x_1, (x g)_0) \mid x \in G\}$. -/
def jOff10Rel {G : Type*} [Mul G] (g : G) : Set ((G ⊕ G) × (G ⊕ G)) :=
  {p : (G ⊕ G) × (G ⊕ G) | ∃ x : G, p = (Sum.inr x, Sum.inl (x * g))}

/-- Basic relation set of the nonregular thin Jordan scheme $\mathcal{J}(G)$ on $G \oplus G$. -/
def jGroupRelSet (G : Type*) [Mul G] : Set (Set ((G ⊕ G) × (G ⊕ G))) :=
  Set.range (jDiagRel (G := G)) ∪ Set.range (jOff01Rel (G := G)) ∪ Set.range (jOff10Rel (G := G))

lemma jGroupRelSet_def (G : Type*) [Mul G] :
    jGroupRelSet G =
      Set.range (jDiagRel (G := G)) ∪ Set.range (jOff01Rel (G := G)) ∪
        Set.range (jOff10Rel (G := G)) := by rfl

lemma mem_jGroupRelSet_iff {G : Type*} [Mul G] {s : Set ((G ⊕ G) × (G ⊕ G))} :
    s ∈ jGroupRelSet G ↔
      ((∃ g : G, jDiagRel g = s) ∨ (∃ g : G, jOff01Rel g = s)) ∨
        (∃ g : G, jOff10Rel g = s) := by rfl

@[simp] lemma mem_jDiagRel_inl_inl {G : Type*} [Mul G] {g x y : G} :
    (Sum.inl x, Sum.inl y) ∈ jDiagRel g ↔ x * g = y := by
  simp [jDiagRel, eq_comm]

@[simp] lemma mem_jDiagRel_inr_inr {G : Type*} [Mul G] {g x y : G} :
    (Sum.inr x, Sum.inr y) ∈ jDiagRel g ↔ x * g = y := by
  simp [jDiagRel, eq_comm]

@[simp] lemma notMem_jDiagRel_inl_inr {G : Type*} [Mul G] {g x y : G} :
    (Sum.inl x, Sum.inr y) ∉ jDiagRel g := by
  simp [jDiagRel]

@[simp] lemma notMem_jDiagRel_inr_inl {G : Type*} [Mul G] {g x y : G} :
    (Sum.inr x, Sum.inl y) ∉ jDiagRel g := by
  simp [jDiagRel]

@[simp] lemma mem_jOff01Rel_inl_inr {G : Type*} [Mul G] {g x y : G} :
    (Sum.inl x, Sum.inr y) ∈ jOff01Rel g ↔ x * g = y := by
  simp [jOff01Rel, eq_comm]

@[simp] lemma notMem_jOff01Rel_inl_inl {G : Type*} [Mul G] {g x y : G} :
    (Sum.inl x, Sum.inl y) ∉ jOff01Rel g := by
  simp [jOff01Rel]

@[simp] lemma notMem_jOff01Rel_inr_inl {G : Type*} [Mul G] {g x y : G} :
    (Sum.inr x, Sum.inl y) ∉ jOff01Rel g := by
  simp [jOff01Rel]

@[simp] lemma notMem_jOff01Rel_inr_inr {G : Type*} [Mul G] {g x y : G} :
    (Sum.inr x, Sum.inr y) ∉ jOff01Rel g := by
  simp [jOff01Rel]

@[simp] lemma mem_jOff10Rel_inr_inl {G : Type*} [Mul G] {g x y : G} :
    (Sum.inr x, Sum.inl y) ∈ jOff10Rel g ↔ x * g = y := by
  simp [jOff10Rel, eq_comm]

@[simp] lemma notMem_jOff10Rel_inl_inl {G : Type*} [Mul G] {g x y : G} :
    (Sum.inl x, Sum.inl y) ∉ jOff10Rel g := by
  simp [jOff10Rel]

@[simp] lemma notMem_jOff10Rel_inl_inr {G : Type*} [Mul G] {g x y : G} :
    (Sum.inl x, Sum.inr y) ∉ jOff10Rel g := by
  simp [jOff10Rel]

@[simp] lemma notMem_jOff10Rel_inr_inr {G : Type*} [Mul G] {g x y : G} :
    (Sum.inr x, Sum.inr y) ∉ jOff10Rel g := by
  simp [jOff10Rel]

lemma relTranspose_jDiagRel {G : Type*} [Group G] (g : G) :
    relTranspose (jDiagRel g) = jDiagRel g⁻¹ := by
  ext ⟨a | a, b | b⟩ <;> simp [mem_relTranspose_iff, eq_mul_inv_iff_mul_eq, eq_comm]

lemma relTranspose_jOff01Rel {G : Type*} [Group G] (g : G) :
    relTranspose (jOff01Rel g) = jOff10Rel g⁻¹ := by
  ext ⟨a | a, b | b⟩ <;> simp [mem_relTranspose_iff, eq_mul_inv_iff_mul_eq, eq_comm]

lemma relTranspose_jOff10Rel {G : Type*} [Group G] (g : G) :
    relTranspose (jOff10Rel g) = jOff01Rel g⁻¹ := by
  ext ⟨a | a, b | b⟩ <;> simp [mem_relTranspose_iff, eq_mul_inv_iff_mul_eq, eq_comm]

lemma jDiagRel_one {G : Type*} [Monoid G] : jDiagRel (1 : G) = fullDiagRel (G ⊕ G) := by
  ext ⟨a | a, b | b⟩ <;> simp [mem_fullDiagRel_iff]

lemma jDiagRel_injective {G : Type*} [Monoid G] : Function.Injective (jDiagRel (G := G)) := by
  intro a b h
  have ha : (Sum.inl (1 : G), Sum.inl a) ∈ jDiagRel a := by simp
  rw [h] at ha
  simpa [eq_comm] using ha

lemma jOff01Rel_injective {G : Type*} [Monoid G] : Function.Injective (jOff01Rel (G := G)) := by
  intro a b h
  have ha : (Sum.inl (1 : G), Sum.inr a) ∈ jOff01Rel a := by simp
  rw [h] at ha
  simpa [eq_comm] using ha

lemma jOff10Rel_injective {G : Type*} [Monoid G] : Function.Injective (jOff10Rel (G := G)) := by
  intro a b h
  have ha : (Sum.inr (1 : G), Sum.inl a) ∈ jOff10Rel a := by simp
  rw [h] at ha
  simpa [eq_comm] using ha

lemma isThinRel_jDiagRel {G : Type*} [Group G] (g : G) : IsThinRel (jDiagRel g) := by
  rw [isThinRel_iff]
  rintro (x | x)
  · refine ⟨?_, ?_⟩
    · have h : relNbhd (jDiagRel g) (Sum.inl x) = {Sum.inl (x * g)} := by
        ext (z | z) <;> simp [mem_relNbhd_iff, eq_comm]
      rw [h]; exact Set.subsingleton_singleton
    · have h : relNbhd (relTranspose (jDiagRel g)) (Sum.inl x) = {Sum.inl (x * g⁻¹)} := by
        ext (z | z) <;> simp [mem_relNbhd_iff, mem_relTranspose_iff, eq_mul_inv_iff_mul_eq, eq_comm]
      rw [h]; exact Set.subsingleton_singleton
  · refine ⟨?_, ?_⟩
    · have h : relNbhd (jDiagRel g) (Sum.inr x) = {Sum.inr (x * g)} := by
        ext (z | z) <;> simp [mem_relNbhd_iff, eq_comm]
      rw [h]; exact Set.subsingleton_singleton
    · have h : relNbhd (relTranspose (jDiagRel g)) (Sum.inr x) = {Sum.inr (x * g⁻¹)} := by
        ext (z | z) <;> simp [mem_relNbhd_iff, mem_relTranspose_iff, eq_mul_inv_iff_mul_eq, eq_comm]
      rw [h]; exact Set.subsingleton_singleton

lemma isThinRel_jOff01Rel {G : Type*} [Group G] (g : G) : IsThinRel (jOff01Rel g) := by
  rw [isThinRel_iff]
  rintro (x | x)
  · refine ⟨?_, ?_⟩
    · have h : relNbhd (jOff01Rel g) (Sum.inl x) = {Sum.inr (x * g)} := by
        ext (z | z) <;> simp [mem_relNbhd_iff, eq_comm]
      rw [h]; exact Set.subsingleton_singleton
    · have h : relNbhd (relTranspose (jOff01Rel g)) (Sum.inl x) = ∅ := by
        ext (z | z) <;> simp [mem_relNbhd_iff, mem_relTranspose_iff]
      rw [h]; exact Set.subsingleton_empty
  · refine ⟨?_, ?_⟩
    · have h : relNbhd (jOff01Rel g) (Sum.inr x) = ∅ := by
        ext (z | z) <;> simp [mem_relNbhd_iff]
      rw [h]; exact Set.subsingleton_empty
    · have h : relNbhd (relTranspose (jOff01Rel g)) (Sum.inr x) = {Sum.inl (x * g⁻¹)} := by
        ext (z | z) <;> simp [mem_relNbhd_iff, mem_relTranspose_iff, eq_mul_inv_iff_mul_eq, eq_comm]
      rw [h]; exact Set.subsingleton_singleton

lemma isThinRel_jOff10Rel {G : Type*} [Group G] (g : G) : IsThinRel (jOff10Rel g) := by
  rw [isThinRel_iff]
  rintro (x | x)
  · refine ⟨?_, ?_⟩
    · have h : relNbhd (jOff10Rel g) (Sum.inl x) = ∅ := by
        ext (z | z) <;> simp [mem_relNbhd_iff]
      rw [h]; exact Set.subsingleton_empty
    · have h : relNbhd (relTranspose (jOff10Rel g)) (Sum.inl x) = {Sum.inr (x * g⁻¹)} := by
        ext (z | z) <;> simp [mem_relNbhd_iff, mem_relTranspose_iff, eq_mul_inv_iff_mul_eq, eq_comm]
      rw [h]; exact Set.subsingleton_singleton
  · refine ⟨?_, ?_⟩
    · have h : relNbhd (jOff10Rel g) (Sum.inr x) = {Sum.inl (x * g)} := by
        ext (z | z) <;> simp [mem_relNbhd_iff, eq_comm]
      rw [h]; exact Set.subsingleton_singleton
    · have h : relNbhd (relTranspose (jOff10Rel g)) (Sum.inr x) = ∅ := by
        ext (z | z) <;> simp [mem_relNbhd_iff, mem_relTranspose_iff]
      rw [h]; exact Set.subsingleton_empty

lemma isRelRainbow_jGroupRelSet {G : Type*} [Group G] : IsRelRainbow (jGroupRelSet G) := by
  rw [isRelRainbow_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ ((⟨g, rfl⟩ | ⟨g, rfl⟩) | ⟨g, rfl⟩)
    · exact ⟨(Sum.inl 1, Sum.inl g), by simp⟩
    · exact ⟨(Sum.inl 1, Sum.inr g), by simp⟩
    · exact ⟨(Sum.inr 1, Sum.inl g), by simp⟩
  · rintro (x | x) (y | y)
    · refine ⟨jDiagRel (x⁻¹ * y),
        ⟨Or.inl (Or.inl ⟨x⁻¹ * y, rfl⟩), by simp⟩, fun s ⟨hs, hxy⟩ ↦ ?_⟩
      rcases hs with (⟨g, rfl⟩ | ⟨g, rfl⟩) | ⟨g, rfl⟩
      · have hg : x * g = y := mem_jDiagRel_inl_inl.mp hxy
        congr 1; exact eq_inv_mul_iff_mul_eq.mpr hg
      · exact absurd hxy (by simp)
      · exact absurd hxy (by simp)
    · refine ⟨jOff01Rel (x⁻¹ * y),
        ⟨Or.inl (Or.inr ⟨x⁻¹ * y, rfl⟩), by simp⟩, fun s ⟨hs, hxy⟩ ↦ ?_⟩
      rcases hs with (⟨g, rfl⟩ | ⟨g, rfl⟩) | ⟨g, rfl⟩
      · exact absurd hxy (by simp)
      · have hg : x * g = y := mem_jOff01Rel_inl_inr.mp hxy
        congr 1; exact eq_inv_mul_iff_mul_eq.mpr hg
      · exact absurd hxy (by simp)
    · refine ⟨jOff10Rel (x⁻¹ * y),
        ⟨Or.inr ⟨x⁻¹ * y, rfl⟩, by simp⟩, fun s ⟨hs, hxy⟩ ↦ ?_⟩
      rcases hs with (⟨g, rfl⟩ | ⟨g, rfl⟩) | ⟨g, rfl⟩
      · exact absurd hxy (by simp)
      · exact absurd hxy (by simp)
      · have hg : x * g = y := mem_jOff10Rel_inr_inl.mp hxy
        congr 1; exact eq_inv_mul_iff_mul_eq.mpr hg
    · refine ⟨jDiagRel (x⁻¹ * y),
        ⟨Or.inl (Or.inl ⟨x⁻¹ * y, rfl⟩), by simp⟩, fun s ⟨hs, hxy⟩ ↦ ?_⟩
      rcases hs with (⟨g, rfl⟩ | ⟨g, rfl⟩) | ⟨g, rfl⟩
      · have hg : x * g = y := mem_jDiagRel_inr_inr.mp hxy
        congr 1; exact eq_inv_mul_iff_mul_eq.mpr hg
      · exact absurd hxy (by simp)
      · exact absurd hxy (by simp)
  · refine ⟨{fullDiagRel (G ⊕ G)}, Set.singleton_subset_iff.mpr ?_, Set.sUnion_singleton _⟩
    exact Or.inl (Or.inl ⟨1, jDiagRel_one⟩)
  · rintro _ ((⟨g, rfl⟩ | ⟨g, rfl⟩) | ⟨g, rfl⟩)
    · rw [relTranspose_jDiagRel]; exact Or.inl (Or.inl ⟨g⁻¹, rfl⟩)
    · rw [relTranspose_jOff01Rel]; exact Or.inr ⟨g⁻¹, rfl⟩
    · rw [relTranspose_jOff10Rel]; exact Or.inl (Or.inr ⟨g⁻¹, rfl⟩)

/-- Adjacency algebra $\mathcal{A}(G, G) \le M_{|G|}(F)$ of the regular thin scheme on $G$. -/
noncomputable def groupRegularAlg (F G : Type*) [Group G] [Fintype G] [DecidableEq G] [Field F] :
    RainbowAlgebra G F :=
  rainbowAlgebra F (isRelRainbow_groupRegularRelSet (G := G))

lemma groupRegularAlg_def (F G : Type*) [Group G] [Fintype G] [DecidableEq G] [Field F] :
    groupRegularAlg F G = rainbowAlgebra F (isRelRainbow_groupRegularRelSet (G := G)) := by rfl

lemma mem_groupRegularAlg_iff {F G : Type*} [Group G] [Fintype G] [DecidableEq G] [Field F]
    (A : Matrix G G F) :
    A ∈ groupRegularAlg F G ↔ A ∈ rainbowAlgebra F (isRelRainbow_groupRegularRelSet (G := G)) := by
  rfl

private lemma relAdjMatrix_groupRegularRel_mul {F G : Type*} [Group G] [Fintype G] [Field F]
    (a b : G) :
    relAdjMatrix F (groupRegularRel a) * relAdjMatrix F (groupRegularRel b) =
      relAdjMatrix F (groupRegularRel (a * b)) := by
  classical
  ext x y
  rw [Matrix.mul_apply]
  have hsum : ∑ z : G,
      relAdjMatrix F (groupRegularRel a) x z * relAdjMatrix F (groupRegularRel b) z y =
      relAdjMatrix F (groupRegularRel a) x (x * a) *
        relAdjMatrix F (groupRegularRel b) (x * a) y := by
    refine Finset.sum_eq_single (x * a) (fun z _ hza ↦ ?_)
      (fun h ↦ False.elim (h (Finset.mem_univ _)))
    rw [relAdjMatrix_apply_of_notMem fun hm ↦ hza (mem_groupRegularRel_iff.mp hm).symm, zero_mul]
  rw [hsum, relAdjMatrix_apply_of_mem (mem_groupRegularRel_iff.mpr rfl), one_mul]
  by_cases h : x * (a * b) = y
  · rw [relAdjMatrix_apply_of_mem (by simpa [mul_assoc] using h),
      relAdjMatrix_apply_of_mem (by simpa using h)]
  · rw [relAdjMatrix_apply_of_notMem (by simpa [mul_assoc] using h),
      relAdjMatrix_apply_of_notMem (by simpa using h)]

private lemma groupRegularAlg_mul_mem {F G : Type*} [Group G] [Fintype G] [DecidableEq G] [Field F]
    (A : Matrix G G F) (hA : A ∈ groupRegularAlg F G)
    (B : Matrix G G F) (hB : B ∈ groupRegularAlg F G) :
    A * B ∈ groupRegularAlg F G := by
  rw [groupRegularAlg, mem_rainbowAlgebra_iff] at hA hB
  induction hA using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨_, ⟨a, rfl⟩, rfl⟩
    induction hB using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨_, ⟨b, rfl⟩, rfl⟩
      rw [relAdjMatrix_groupRegularRel_mul]
      exact relAdjMatrix_mem_rainbowAlgebra F _ ⟨a * b, rfl⟩
    | zero => rw [mul_zero]; exact (groupRegularAlg F G).zero_mem
    | add _ _ _ _ ih1 ih2 => rw [mul_add]; exact (groupRegularAlg F G).add_mem ih1 ih2
    | smul c _ _ ih => rw [mul_smul_comm]; exact (groupRegularAlg F G).smul_mem c ih
  | zero => rw [zero_mul]; exact (groupRegularAlg F G).zero_mem
  | add _ _ _ _ ih1 ih2 => rw [add_mul]; exact (groupRegularAlg F G).add_mem ih1 ih2
  | smul c _ _ ih => rw [smul_mul_assoc]; exact (groupRegularAlg F G).smul_mem c ih

private lemma groupRegularAlg_mul_comm {F G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    [Field F] (A : Matrix G G F) (hA : A ∈ groupRegularAlg F G)
    (B : Matrix G G F) (hB : B ∈ groupRegularAlg F G) :
    A * B = B * A := by
  rw [groupRegularAlg, mem_rainbowAlgebra_iff] at hA hB
  induction hA using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨_, ⟨a, rfl⟩, rfl⟩
    induction hB using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨_, ⟨b, rfl⟩, rfl⟩
      rw [relAdjMatrix_groupRegularRel_mul, relAdjMatrix_groupRegularRel_mul, mul_comm a b]
    | zero => simp
    | add _ _ _ _ ih1 ih2 => simp [mul_add, add_mul, ih1, ih2]
    | smul c _ _ ih => simp [ih]
  | zero => simp
  | add _ _ _ _ ih1 ih2 => simp [add_mul, mul_add, ih1, ih2]
  | smul c _ _ ih => simp [ih]

/-- The coherent Jordan algebra $\mathcal{J}(G) = \mathcal{J}(\mathcal{A}(G, G)) \le
M_{2|G|}(F)$ for a finite abelian group $G$ and field $F$ with $\mathrm{char}(F) \neq 2$. -/
noncomputable def jGroupAlg (F G : Type*) [CommGroup G] [Fintype G] [DecidableEq G] [Field F]
    [NeZero (2 : F)] : CoherentJordanAlgebra (G ⊕ G) F :=
  jAlg (groupRegularAlg F G) groupRegularAlg_mul_mem groupRegularAlg_mul_comm

private lemma fromBlocks_diag_eq_relAdjMatrix {F G : Type*} [Group G] [Field F] (g : G) :
    Matrix.fromBlocks (relAdjMatrix F (groupRegularRel g)) 0 0
      (relAdjMatrix F (groupRegularRel g)) = relAdjMatrix F (jDiagRel g) := by
  classical
  ext (x | x) (y | y) <;>
    by_cases h : x * g = y <;>
    simp [relAdjMatrix_apply_of_mem, relAdjMatrix_apply_of_notMem, h]

private lemma fromBlocks_off01_eq_relAdjMatrix {F G : Type*} [Group G] [Field F] (g : G) :
    Matrix.fromBlocks 0 (relAdjMatrix F (groupRegularRel g)) 0 0 =
      relAdjMatrix F (jOff01Rel g) := by
  classical
  ext (x | x) (y | y) <;>
    by_cases h : x * g = y <;>
    simp [relAdjMatrix_apply_of_mem, relAdjMatrix_apply_of_notMem, h]

private lemma fromBlocks_off10_eq_relAdjMatrix {F G : Type*} [Group G] [Field F] (g : G) :
    Matrix.fromBlocks 0 0 (relAdjMatrix F (groupRegularRel g)) 0 =
      relAdjMatrix F (jOff10Rel g) := by
  classical
  ext (x | x) (y | y) <;>
    by_cases h : x * g = y <;>
    simp [relAdjMatrix_apply_of_mem, relAdjMatrix_apply_of_notMem, h]

lemma toRainbowAlgebra_jGroupAlg (F G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    [Field F] [NeZero (2 : F)] :
    (jGroupAlg F G).toRainbowAlgebra =
      rainbowAlgebra F (isRelRainbow_jGroupRelSet (G := G)) := by
  have hsub : ∀ M : Matrix (G ⊕ G) (G ⊕ G) F,
      M ∈ (jGroupAlg F G).toRainbowAlgebra ↔
        M ∈ rainbowAlgebra F (isRelRainbow_jGroupRelSet (G := G)) := by
    intro M
    constructor
    · rintro ⟨A, hA, B, hB, D, hD, rfl⟩
      let R := rainbowAlgebra F (isRelRainbow_jGroupRelSet (G := G))
      have h1 : Matrix.fromBlocks A 0 0 A ∈ R := by
        rw [groupRegularAlg, mem_rainbowAlgebra_iff] at hA
        induction hA using Submodule.span_induction with
        | mem _ hx =>
          rcases hx with ⟨_, ⟨g, rfl⟩, rfl⟩
          rw [fromBlocks_diag_eq_relAdjMatrix]
          exact relAdjMatrix_mem_rainbowAlgebra F _ (Or.inl (Or.inl ⟨g, rfl⟩))
        | zero => rw [Matrix.fromBlocks_zero]; exact R.zero_mem
        | add P Q _ _ ih1 ih2 =>
          simpa [Matrix.fromBlocks_add] using R.add_mem ih1 ih2
        | smul c P _ ih =>
          simpa [Matrix.fromBlocks_smul] using R.smul_mem c ih
      have h2 : Matrix.fromBlocks 0 B 0 0 ∈ R := by
        rw [groupRegularAlg, mem_rainbowAlgebra_iff] at hB
        induction hB using Submodule.span_induction with
        | mem _ hx =>
          rcases hx with ⟨_, ⟨g, rfl⟩, rfl⟩
          rw [fromBlocks_off01_eq_relAdjMatrix]
          exact relAdjMatrix_mem_rainbowAlgebra F _ (Or.inl (Or.inr ⟨g, rfl⟩))
        | zero => rw [Matrix.fromBlocks_zero]; exact R.zero_mem
        | add P Q _ _ ih1 ih2 =>
          simpa [Matrix.fromBlocks_add] using R.add_mem ih1 ih2
        | smul c P _ ih =>
          simpa [Matrix.fromBlocks_smul] using R.smul_mem c ih
      have h3 : Matrix.fromBlocks 0 0 D 0 ∈ R := by
        rw [groupRegularAlg, mem_rainbowAlgebra_iff] at hD
        induction hD using Submodule.span_induction with
        | mem _ hx =>
          rcases hx with ⟨_, ⟨g, rfl⟩, rfl⟩
          rw [fromBlocks_off10_eq_relAdjMatrix]
          exact relAdjMatrix_mem_rainbowAlgebra F _ (Or.inr ⟨g, rfl⟩)
        | zero => rw [Matrix.fromBlocks_zero]; exact R.zero_mem
        | add P Q _ _ ih1 ih2 =>
          simpa [Matrix.fromBlocks_add] using R.add_mem ih1 ih2
        | smul c P _ ih =>
          simpa [Matrix.fromBlocks_smul] using R.smul_mem c ih
      have hdecomp : Matrix.fromBlocks A B D A =
          Matrix.fromBlocks A 0 0 A + Matrix.fromBlocks 0 B 0 0 + Matrix.fromBlocks 0 0 D 0 := by
        ext (x | x) (y | y) <;> simp
      rw [hdecomp]
      exact R.add_mem (R.add_mem h1 h2) h3
    · intro hM
      rw [mem_rainbowAlgebra_iff] at hM
      induction hM using Submodule.span_induction with
      | mem _ hs =>
        rcases hs with ⟨_, ((⟨g, rfl⟩ | ⟨g, rfl⟩) | ⟨g, rfl⟩), rfl⟩
        · rw [← fromBlocks_diag_eq_relAdjMatrix (F := F)]
          exact ⟨_, relAdjMatrix_mem_rainbowAlgebra F _ ⟨g, rfl⟩,
            _, (groupRegularAlg F G).zero_mem, _, (groupRegularAlg F G).zero_mem, rfl⟩
        · rw [← fromBlocks_off01_eq_relAdjMatrix (F := F)]
          exact ⟨_, (groupRegularAlg F G).zero_mem,
            _, relAdjMatrix_mem_rainbowAlgebra F _ ⟨g, rfl⟩,
            _, (groupRegularAlg F G).zero_mem, rfl⟩
        · rw [← fromBlocks_off10_eq_relAdjMatrix (F := F)]
          exact ⟨_, (groupRegularAlg F G).zero_mem,
            _, (groupRegularAlg F G).zero_mem,
            _, relAdjMatrix_mem_rainbowAlgebra F _ ⟨g, rfl⟩, rfl⟩
      | zero => exact (jGroupAlg F G).zero_mem
      | add _ _ _ _ ih1 ih2 => exact (jGroupAlg F G).add_mem ih1 ih2
      | smul c _ _ ih => exact (jGroupAlg F G).smul_mem c ih
  have hmod : (jGroupAlg F G).toRainbowAlgebra.toSubmodule =
      (rainbowAlgebra F (isRelRainbow_jGroupRelSet (G := G))).toSubmodule := by
    ext M; exact hsub M
  have hEq : ∀ A B : RainbowAlgebra (G ⊕ G) F, A.toSubmodule = B.toSubmodule → A = B := by
    rintro ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ h
    congr!
  exact hEq _ _ hmod

lemma relSet_jGroupAlg (F G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    [Field F] [NeZero (2 : F)] :
    (jGroupAlg F G).toRainbowAlgebra.relSet = jGroupRelSet G := by
  rw [toRainbowAlgebra_jGroupAlg, relSet_rainbowAlgebra]

/-- **Theorem (L482a)** / **Proposition (L345)**: For every finite abelian group $G$,
$\mathcal{J}(G)$ is a nonregular thin Jordan scheme. -/
theorem isThinRelJordanScheme_jGroupRelSet {G : Type*} [CommGroup G] [Finite G] :
    IsThinRelJordanScheme (jGroupRelSet G) := by
  classical
  cases nonempty_fintype G
  have hChom : (groupRegularAlg ℂ G).IsHomogeneous := by
    rw [groupRegularAlg, isHomogeneous_rainbowAlgebra_iff]
    exact ⟨1, groupRegularRel_one⟩
  have hJ := prop_L332_clm1_isRelJordanScheme (groupRegularAlg ℂ G)
    groupRegularAlg_mul_mem groupRegularAlg_mul_comm hChom
  change IsRelJordanScheme (jGroupAlg ℂ G).toRainbowAlgebra.relSet at hJ
  rw [relSet_jGroupAlg] at hJ
  refine ⟨hJ, ?_⟩
  rintro _ ((⟨g, rfl⟩ | ⟨g, rfl⟩) | ⟨g, rfl⟩)
  · exact isThinRel_jDiagRel g
  · exact isThinRel_jOff01Rel g
  · exact isThinRel_jOff10Rel g

theorem not_isRegularRelRainbow_jGroupRelSet {G : Type*} [Group G] :
    ¬ IsRegularRelRainbow (jGroupRelSet G) := by
  intro hreg
  obtain ⟨k, hk⟩ := hreg (jOff01Rel 1) (Or.inl (Or.inr ⟨1, rfl⟩))
  have h1 := hk (Sum.inl 1)
  have h2 := hk (Sum.inr 1)
  have he1 : relNbhd (jOff01Rel (1 : G)) (Sum.inl (1 : G)) = {Sum.inr (1 : G)} := by
    ext (z | z) <;> simp [mem_relNbhd_iff, eq_comm]
  have he2 : relNbhd (jOff01Rel (1 : G)) (Sum.inr (1 : G)) = ∅ := by
    ext (z | z) <;> simp [mem_relNbhd_iff]
  rw [he1, Set.ncard_singleton] at h1
  rw [he2, Set.ncard_empty] at h2
  omega

end GroupJordanScheme

end Papers.arxiv_2509_04068
