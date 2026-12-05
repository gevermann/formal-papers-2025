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

public import Papers.arxiv_2511_07697.WeightedVectors

/-!
# Shared Distance-Trace Exclusion Helpers and Unconditional `m = 2` Exclusion

Double-counting variance identities on metric point balls, shared trace-distance lemmas for
`m = 2` and `m = 3`, and the unconditional exclusion of `d = m` at `m = 2` in Theorem
`\label{main}` (`main.tex`, lines 808–839), proved completely under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2511_07697.sum_variance_pointBall`: general variance identity on symmetric
  point-ball incidence families.
- `Papers.arxiv_2511_07697.ncard_pointSphere_two`: cardinality `(t + 1) * s` of the distance-`2`
  point sphere around any point in a weak generalised `(2 * m)`-gon of order `(s, t)`.
- `Papers.arxiv_2511_07697.contradict_m_eq_two_uncond`: unconditional exclusion of `d = m = 2`
  for every field `F` satisfying `altGeomSum F s 1 ≠ 0` (including `(s : F) = 0`).
-/

public section

namespace Papers.arxiv_2511_07697

open Configuration

/-! ### Section 1: Shared Double-Counting, Line-Distance, and Weighted-Vector Helpers -/

section SharedExclusionHelpers

/-- Pairing `c` with `weightedPointVec` at `v` when all points of `c.support \ {w₀}` lie outside
the `(2 * m - 2)`-ball around `v`. -/
lemma dotProduct_weightedPointVec_eq_single {F P L : Type*} [CommRing F] [Membership P L]
    [Fintype P] {m s : ℕ} (c : P → F) (v w₀ : P) {k : ℕ} (hk : k < m)
    (hed₀ : (leviGraph P L).edist (Sum.inl v) (Sum.inl w₀) = (2 * k : ℕ))
    (hout : ∀ w ∈ c.support, w ≠ w₀ →
      w ∉ pointBall P L (2 * (m : ℤ) - 2) (Sum.inl v)) :
    c ⬝ᵥ weightedPointVec F P L m s v = c w₀ * altGeomSum F s (m - 1 - k) := by
  rw [dotProduct, Finset.sum_eq_single w₀]
  · rw [weightedPointVec_apply_of_edist_eq_two_mul hk hed₀]
  · intro w _ hne
    by_cases hcw : c w = 0
    · rw [hcw, zero_mul]
    · rw [weightedPointVec_apply_of_notMem_pointBall (hout w (Function.mem_support.mpr hcw) hne),
        mul_zero]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ w₀))

/-- Total count of `T ∩ B p` over `p : P` for a symmetric ball family `B`. -/
lemma sum_ncard_inter_pointBall {P : Type*} [Fintype P]
    {T : Set P} (B : P → Set P) {s M₁ : ℕ} (hB_symm : ∀ p z : P, z ∈ B p ↔ p ∈ B z)
    (hT_card : T.ncard = s + 1) (hB₁ : ∀ z ∈ T, (B z).ncard = M₁) :
    ∑ p : P, ((T ∩ B p).ncard : ℤ) = ((s + 1 : ℕ) : ℤ) * (M₁ : ℤ) := by
  classical
  have hterm : ∀ p : P, ((T ∩ B p).ncard : ℤ) =
      ∑ z ∈ T.toFinset, if z ∈ B p then (1 : ℤ) else 0 := fun p ↦ by
    have hcoe : T ∩ B p = ↑(T.toFinset.filter (· ∈ B p)) := by
      ext z; simp
    rw [hcoe, Set.ncard_coe_finset, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    split_ifs <;> simp
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hinner : ∀ z ∈ T.toFinset,
      (∑ p : P, if z ∈ B p then (1 : ℤ) else 0) = (M₁ : ℤ) := fun z hz ↦ by
    have hsum : (∑ p : P, if z ∈ B p then (1 : ℤ) else 0) =
        ((Finset.univ.filter (· ∈ B z)).card : ℤ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp [hB_symm p z]
    have hset : ↑(Finset.univ.filter (· ∈ B z)) = B z := by
      ext p; simp
    rw [hsum, ← Set.ncard_coe_finset, hset, hB₁ z (Set.mem_toFinset.mp hz)]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, ← Set.ncard_coe_finset,
    Set.coe_toFinset, hT_card]

/-- Second factorial moment and variance identity for a symmetric ball family `B` over `T`. -/
lemma sum_variance_pointBall {P : Type*} [Fintype P]
    {T : Set P} (B : P → Set P) {s M₁ M₂ : ℕ}
    (hB_symm : ∀ p z : P, z ∈ B p ↔ p ∈ B z) (hT_card : T.ncard = s + 1)
    (hB₁ : ∀ z ∈ T, (B z).ncard = M₁)
    (hB₂ : ∀ z₁ ∈ T, ∀ z₂ ∈ T, z₁ ≠ z₂ → (B z₁ ∩ B z₂).ncard = M₂) :
    ∑ p : P, (((T ∩ B p).ncard : ℤ) - 1) * (((s + 1 : ℕ) : ℤ) - (T ∩ B p).ncard) =
      ((s + 1 : ℕ) : ℤ) * (((s + 1 : ℕ) : ℤ) * (M₁ : ℤ) - (Nat.card P : ℤ)) -
        ((s + 1 : ℕ) : ℤ) * (s : ℤ) * (M₂ : ℤ) := by
  classical
  have hpair : ∀ p : P, ((T ∩ B p).ncard : ℤ) * (((T ∩ B p).ncard : ℤ) - 1) =
      ∑ z₁ ∈ T.toFinset, ∑ z₂ ∈ T.toFinset.erase z₁,
        if p ∈ B z₁ ∩ B z₂ then (1 : ℤ) else 0 := fun p ↦ by
    let S : Finset P := T.toFinset.filter (· ∈ B p)
    have hS_eq : T ∩ B p = ↑S := by ext z; simp [S]
    have hS_card : (T ∩ B p).ncard = S.card := by rw [hS_eq, Set.ncard_coe_finset]
    rw [hS_card]
    have hinner : ∀ z₁ ∈ T.toFinset,
        (∑ z₂ ∈ T.toFinset.erase z₁, if p ∈ B z₁ ∩ B z₂ then (1 : ℤ) else 0) =
          if z₁ ∈ S then (S.card : ℤ) - 1 else 0 := fun z₁ hz₁ ↦ by
      by_cases h1 : z₁ ∈ S
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
        have hz₁B : p ∈ B z₁ := (hB_symm p z₁).mp (Finset.mem_filter.mp h1).2
        have hsum : (∑ z₂ ∈ T.toFinset.erase z₁, if p ∈ B z₁ ∩ B z₂ then (1 : ℤ) else 0) =
            (((T.toFinset.erase z₁).filter (· ∈ B p)).card : ℤ) := by
          rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun z₂ _ ↦ ?_
          have heq : p ∈ B z₁ ∩ B z₂ ↔ z₂ ∈ B p := by
            simp [hz₁B, hB_symm p z₂]
          split_ifs with ha hb <;> simp_all
        have hfil : (T.toFinset.erase z₁).filter (· ∈ B p) = S.erase z₁ := by
          ext z₂
          simp only [Finset.mem_filter, Finset.mem_erase, S]
          tauto
        rw [hsum, hfil, Finset.card_erase_of_mem h1]
        have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨z₁, h1⟩
        omega
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1]
        have hz₁_not : ¬ p ∈ B z₁ := fun hmem ↦
          h1 (Finset.mem_filter.mpr ⟨hz₁, (hB_symm p z₁).mpr hmem⟩)
        refine Finset.sum_eq_zero fun z₂ _ ↦ ?_
        exact ite_eq_right_iff.mpr fun hmem ↦ absurd hmem.1 hz₁_not
    rw [Finset.sum_congr rfl hinner]
    have hS_sub : S ⊆ T.toFinset := Finset.filter_subset _ _
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS_sub,
      Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hsum2 : ∑ p : P, ((T ∩ B p).ncard : ℤ) * (((T ∩ B p).ncard : ℤ) - 1) =
      ((s + 1 : ℕ) : ℤ) * (s : ℤ) * (M₂ : ℤ) := by
    simp_rw [hpair]
    rw [Finset.sum_comm]
    have hswap : ∀ z₁ ∈ T.toFinset,
        (∑ p : P, ∑ z₂ ∈ T.toFinset.erase z₁,
          if p ∈ B z₁ ∩ B z₂ then (1 : ℤ) else 0) =
        ∑ z₂ ∈ T.toFinset.erase z₁, ((B z₁ ∩ B z₂).ncard : ℤ) := fun z₁ _ ↦ by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z₂ _ ↦ ?_
      have hsum : (∑ p : P, if p ∈ B z₁ ∩ B z₂ then (1 : ℤ) else 0) =
          ((Finset.univ.filter (· ∈ B z₁ ∩ B z₂)).card : ℤ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        split_ifs <;> simp
      have hset : ↑(Finset.univ.filter (· ∈ B z₁ ∩ B z₂)) = B z₁ ∩ B z₂ := by ext p; simp
      rw [hsum, ← Set.ncard_coe_finset, hset]
    rw [Finset.sum_congr rfl hswap]
    have hconst : ∀ z₁ ∈ T.toFinset,
        (∑ z₂ ∈ T.toFinset.erase z₁, ((B z₁ ∩ B z₂).ncard : ℤ)) =
          (s : ℤ) * (M₂ : ℤ) := fun z₁ hz₁ ↦ by
      have hsub : ∀ z₂ ∈ T.toFinset.erase z₁, ((B z₁ ∩ B z₂).ncard : ℤ) = (M₂ : ℤ) :=
        fun z₂ hz₂ ↦ by
          have hz_ne : z₁ ≠ z₂ := (Finset.mem_erase.mp hz₂).1.symm
          have hz₂T : z₂ ∈ T := Set.mem_toFinset.mp (Finset.erase_subset _ _ hz₂)
          rw [hB₂ z₁ (Set.mem_toFinset.mp hz₁) z₂ hz₂T hz_ne]
      rw [Finset.sum_congr rfl hsub, Finset.sum_const, nsmul_eq_mul,
        Finset.card_erase_of_mem hz₁]
      have hcardT : T.toFinset.card = s + 1 := by
        rw [← Set.ncard_coe_finset, Set.coe_toFinset, hT_card]
      rw [hcardT, Nat.add_sub_cancel]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hcardT : T.toFinset.card = s + 1 := by
      rw [← Set.ncard_coe_finset, Set.coe_toFinset, hT_card]
    rw [hcardT, mul_assoc]
  have hsum1 := sum_ncard_inter_pointBall B hB_symm hT_card hB₁
  have hsplit : ∀ p : P,
      (((T ∩ B p).ncard : ℤ) - 1) * (((s + 1 : ℕ) : ℤ) - (T ∩ B p).ncard) =
        ((s + 1 : ℕ) : ℤ) * ((T ∩ B p).ncard : ℤ) - ((s + 1 : ℕ) : ℤ) -
          ((T ∩ B p).ncard : ℤ) * (((T ∩ B p).ncard : ℤ) - 1) := fun p ↦ by ring
  simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum, hsum1, hsum2, ← Nat.card_eq_fintype_card]
  ring

/-- Distance `2` between two points in a weak generalised `(2 * m)`-gon gives a unique common
incident line and distinctness. -/
lemma existsUnique_line_of_edist_two {P L : Type*} [Membership P L] {m : ℕ}
    [hW : IsWeakGeneralizedPolygon P L (2 * m)] {p q : P}
    (hed : (leviGraph P L).edist (Sum.inl p) (Sum.inl q) = (2 : ℕ)) :
    p ≠ q ∧ ∃! l : L, p ∈ l ∧ q ∈ l := by
  have hne : p ≠ q := fun heq ↦ by
    subst heq
    simp at hed
  obtain ⟨u, hu₁, hu₂⟩ := (SimpleGraph.edist_eq_two_iff.mp (by simpa using hed)).2.2
  rw [SimpleGraph.mem_neighborSet] at hu₁ hu₂
  rcases u with r | l
  · exact False.elim (not_leviGraph_adj_inl_inl hu₁)
  · refine ⟨hne, l, ⟨leviGraph_adj_inl_inr.mp hu₁, leviGraph_adj_inl_inr.mp hu₂⟩,
      fun l' ⟨hpl', hql'⟩ ↦ ?_⟩
    exact (hW.partialLinear.eq_of_ne_point hne hpl' hql'
      (leviGraph_adj_inl_inr.mp hu₁) (leviGraph_adj_inl_inr.mp hu₂))

/-- Distinct collinear points in a weak generalised `(2 * m)`-gon have Levi-graph distance `2`. -/
lemma edist_eq_two_of_mem_line_ne {P L : Type*} [Membership P L] {m : ℕ}
    [hW : IsWeakGeneralizedPolygon P L (2 * m)] {p q : P} {l : L}
    (hp : p ∈ l) (hq : q ∈ l) (hne : p ≠ q) :
    (leviGraph P L).edist (Sum.inl p) (Sum.inl q) = (2 : ℕ) := by
  have hconn := hW.connected_leviGraph
  have hle : (leviGraph P L).edist (Sum.inl p) (Sum.inl q) ≤ (2 : ℕ) :=
    (SimpleGraph.Walk.cons (leviGraph_adj_inl_inr.mpr hp)
      (SimpleGraph.Walk.cons (leviGraph_adj_inr_inl.mpr hq) .nil)).edist_le
  obtain ⟨k, hk⟩ := even_dist_leviGraph_inl_inl (lt_of_le_of_lt hle (ENat.natCast_lt_top _))
  rw [← (hconn _ _).coe_dist_eq_edist, Nat.cast_le] at hle
  have hne0 : (leviGraph P L).dist (Sum.inl p) (Sum.inl q) ≠ 0 := fun h0 ↦
    hne (Sum.inl.inj ((hconn _ _).dist_eq_zero_iff.mp h0))
  rw [← (hconn _ _).coe_dist_eq_edist,
    show (leviGraph P L).dist (Sum.inl p) (Sum.inl q) = 2 by omega, Nat.cast_two]

/-- Any point `q ≠ p` in `pointBall P L 2 (Sum.inl p)` lies at Levi-graph distance `2` from
`p`. -/
lemma edist_eq_two_of_mem_pointBall_ne {P L : Type*} [Membership P L] {m : ℕ}
    [hW : IsWeakGeneralizedPolygon P L (2 * m)] {p q : P}
    (hq : q ∈ pointBall P L 2 (Sum.inl p)) (hne : p ≠ q) :
    (leviGraph P L).edist (Sum.inl p) (Sum.inl q) = (2 : ℕ) := by
  have hle := (mem_pointBall_iff.mp hq).2
  rw [show (2 : ℤ).toNat = 2 by decide] at hle
  obtain ⟨k, hk⟩ := even_dist_leviGraph_inl_inl (lt_of_le_of_lt hle (ENat.natCast_lt_top _))
  have hconn := hW.connected_leviGraph
  rw [← (hconn _ _).coe_dist_eq_edist, Nat.cast_le] at hle
  have hne0 : (leviGraph P L).dist (Sum.inl p) (Sum.inl q) ≠ 0 := fun h0 ↦
    hne (Sum.inl.inj ((hconn _ _).dist_eq_zero_iff.mp h0))
  rw [← (hconn _ _).coe_dist_eq_edist,
    show (leviGraph P L).dist (Sum.inl p) (Sum.inl q) = 2 by omega, Nat.cast_two]

/-- Number of lines through any point equals `t + 1` as a subtype cardinality. -/
lemma natCard_linesThrough_subtype {P L : Type*} [Membership P L] {s t : ℕ}
    [HasPolygonOrder P L s t] (z : P) :
    Nat.card {l : L // z ∈ l} = t + 1 := by
  change Nat.card ↥({l : L | z ∈ l} : Set L) = t + 1
  rw [Nat.card_coe_set_eq]
  exact HasPolygonOrder.ncard_linesThrough (s := s) (t := t) z

/-- Distinct points of a distance `2`-trace in a weak generalised `4`-gon are opposite
(`edist = 4`). -/
lemma edist_eq_four_of_mem_distTrace_two {P L : Type*} [Membership P L]
    [IsWeakGeneralizedPolygon P L (2 * 2)] {x₀ y₀ z₁ z₂ : P}
    (hopp : IsOpposite P L (2 * 2) (Sum.inl x₀) (Sum.inl y₀))
    (hz₁ : z₁ ∈ distTrace P L 2 2 (Sum.inl x₀) (Sum.inl y₀))
    (hz₂ : z₂ ∈ distTrace P L 2 2 (Sum.inl x₀) (Sum.inl y₀)) (hne : z₁ ≠ z₂) :
    (leviGraph P L).edist (Sum.inl z₁) (Sum.inl z₂) = (4 : ℕ) := by
  have hconn := IsWeakGeneralizedPolygon.connected_leviGraph (P := P) (L := L) (n := 2 * 2)
  have hdiam := IsWeakGeneralizedPolygon.ediam_leviGraph (P := P) (L := L) (n := 2 * 2)
  have hed_le : (leviGraph P L).edist (Sum.inl z₁) (Sum.inl z₂) ≤ (4 : ℕ) :=
    SimpleGraph.edist_le_ediam.trans hdiam.le
  obtain ⟨k, hk⟩ := even_dist_leviGraph_inl_inl (lt_of_le_of_lt hed_le (ENat.natCast_lt_top _))
  have hdist_le : (leviGraph P L).dist (Sum.inl z₁) (Sum.inl z₂) ≤ 4 := by
    rw [← (hconn _ _).coe_dist_eq_edist, Nat.cast_le] at hed_le
    exact hed_le
  have hne0 : (leviGraph P L).dist (Sum.inl z₁) (Sum.inl z₂) ≠ 0 := fun h0 ↦
    hne (Sum.inl.inj ((hconn _ _).dist_eq_zero_iff.mp h0))
  have hne2 : (leviGraph P L).dist (Sum.inl z₁) (Sum.inl z₂) ≠ 2 := fun h2 ↦ by
    have hed2 : (leviGraph P L).edist (Sum.inl z₁) (Sum.inl z₂) = (2 : ℕ) := by
      rw [← (hconn _ _).coe_dist_eq_edist, h2, Nat.cast_two]
    obtain ⟨_, l, ⟨hz₁l, hz₂l⟩, -⟩ := existsUnique_line_of_edist_two (m := 2) hed2
    rw [mem_distTrace_iff, mem_pointSphere_iff, mem_pointSphere_iff] at hz₁ hz₂
    have huniq_pt : ∀ v : P,
        (leviGraph P L).edist (Sum.inl v) (Sum.inl z₁) = (2 : ℕ) →
        (leviGraph P L).edist (Sum.inl v) (Sum.inl z₂) = (2 : ℕ) → v ∈ l := fun v hv₁ hv₂ ↦ by
      obtain ⟨d, hd1, hd2, hed⟩ := exists_edist_point_line_odd (m := 2) v l
      rcases (by omega : d = 1 ∨ d = 2) with rfl | rfl
      · rw [show 2 * 1 - 1 = 1 by rfl, Nat.cast_one,
          SimpleGraph.edist_eq_one_iff_adj] at hed
        exact leviGraph_adj_inl_inr.mp hed
      · obtain ⟨w, ⟨_, _, hw_other⟩, _⟩ := existsUnique_point_edist_even_of_line hd1 hd2 hed
        exfalso
        by_cases h1 : z₁ = w
        · have h2ne : z₂ ≠ w := fun h2w ↦ hne (h1.trans h2w.symm)
          rw [hw_other z₂ hz₂l h2ne] at hv₂
          have := Nat.cast_injective hv₂
          omega
        · rw [hw_other z₁ hz₁l h1] at hv₁
          have := Nat.cast_injective hv₁
          omega
    have hx₀l : x₀ ∈ l := huniq_pt x₀ (by simpa using hz₁.1.2) (by simpa using hz₂.1.2)
    have hy₀l : y₀ ∈ l := huniq_pt y₀
      (by simpa [show (2 * (2 : ℤ) - 2).toNat = 2 by decide] using hz₁.2.2)
      (by simpa [show (2 * (2 : ℤ) - 2).toNat = 2 by decide] using hz₂.2.2)
    have hed_xy : (leviGraph P L).edist (Sum.inl x₀) (Sum.inl y₀) ≤ (2 : ℕ) :=
      (SimpleGraph.Walk.cons (leviGraph_adj_inl_inr.mpr hx₀l)
        (SimpleGraph.Walk.cons (leviGraph_adj_inr_inl.mpr hy₀l) .nil)).edist_le
    rw [isOpposite_iff.mp hopp, Nat.cast_le] at hed_xy
    omega
  rw [← (hconn _ _).coe_dist_eq_edist,
    show (leviGraph P L).dist (Sum.inl z₁) (Sum.inl z₂) = 4 by omega, Nat.cast_ofNat]

/-- Cardinality of the distance-`2` point sphere around any point is `(t + 1) * s`. -/
lemma ncard_pointSphere_two {P L : Type*} [Membership P L] {m s t : ℕ}
    [hW : IsWeakGeneralizedPolygon P L (2 * m)] [HasPolygonOrder P L s t] (z : P) :
    (pointSphere P L 2 (Sum.inl z)).ncard = (t + 1) * s := by
  classical
  have : Finite P := finite_points_of_weak (P := P) (L := L) (n := 2 * m) (s := s) (t := t)
  have : Finite L := finite_lines_of_weak (P := P) (L := L) (n := 2 * m) (s := s) (t := t)
  cases nonempty_fintype P
  cases nonempty_fintype L
  let e : ↥(pointSphere P L 2 (Sum.inl z)) ≃
      Σ l : {l : L // z ∈ l}, {q : P // q ∈ l.1 ∧ q ≠ z} :=
    { toFun := fun ⟨q, hq⟩ ↦ by
        rw [mem_pointSphere_iff] at hq
        let h := existsUnique_line_of_edist_two (m := m) (by simpa using hq.2)
        exact ⟨⟨Classical.choose h.2, (Classical.choose_spec h.2).1.1⟩,
          ⟨q, (Classical.choose_spec h.2).1.2, h.1.symm⟩⟩
      invFun := fun ⟨⟨l, hzl⟩, ⟨q, hql, hqz⟩⟩ ↦
        ⟨q, (mem_pointSphere_iff).mpr ⟨by decide, by
          simpa using edist_eq_two_of_mem_line_ne (m := m) hzl hql hqz.symm⟩⟩
      left_inv := fun ⟨q, hq⟩ ↦ rfl
      right_inv := fun ⟨⟨l, hzl⟩, ⟨q, hql, hqz⟩⟩ ↦ by
        have hed : (leviGraph P L).edist (Sum.inl z) (Sum.inl q) = (2 : ℕ) :=
          edist_eq_two_of_mem_line_ne (m := m) hzl hql hqz.symm
        let h := existsUnique_line_of_edist_two (m := m) hed
        have hl_eq : Classical.choose h.2 = l :=
          ((Classical.choose_spec h.2).2 l ⟨hzl, hql⟩).symm
        apply Sigma.ext (Subtype.ext hl_eq)
        subst hl_eq
        rfl }
  rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hfib : ∀ l : {l : L // z ∈ l}, Fintype.card {q : P // q ∈ l.1 ∧ q ≠ z} = s := fun l ↦ by
    rw [← Nat.card_eq_fintype_card]
    change Nat.card ↥({q : P | q ∈ l.1 ∧ q ≠ z} : Set P) = s
    rw [Nat.card_coe_set_eq]
    have heq : {q : P | q ∈ l.1 ∧ q ≠ z} = {q : P | q ∈ l.1} \ {z} := rfl
    rw [heq, Set.ncard_sdiff (Set.singleton_subset_iff.mpr l.2), Set.ncard_singleton,
      HasPolygonOrder.ncard_pointsOn (s := s) (t := t) l.1, Nat.add_sub_cancel]
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
    natCard_linesThrough_subtype (P := P) (L := L) (s := s) (t := t) z]

end SharedExclusionHelpers

/-! ### Section 2: Unconditional Exclusion of `d = m` at `m = 2` -/

section ExclusionMEqTwo

private lemma ncard_pointBall_two {P L : Type*} [Membership P L] {m s t : ℕ}
    [hW : IsWeakGeneralizedPolygon P L (2 * m)] [HasPolygonOrder P L s t] (z : P) :
    (pointBall P L 2 (Sum.inl z)).ncard = 1 + (t + 1) * s := by
  have : Finite P := finite_points_of_weak (P := P) (L := L) (n := 2 * m) (s := s) (t := t)
  have hpart : pointBall P L 2 (Sum.inl z) = insert z (pointSphere P L 2 (Sum.inl z)) := by
    ext p
    simp only [mem_pointBall_iff, Set.mem_insert_iff, mem_pointSphere_iff]
    constructor
    · rintro ⟨_, hle⟩
      obtain ⟨k, hk⟩ := even_dist_leviGraph_inl_inl (lt_of_le_of_lt hle (ENat.natCast_lt_top _))
      have hconn := hW.connected_leviGraph
      rw [← (hconn _ _).coe_dist_eq_edist, Nat.cast_le] at hle
      rcases (by omega : (leviGraph P L).dist (Sum.inl z) (Sum.inl p) = 0 ∨
          (leviGraph P L).dist (Sum.inl z) (Sum.inl p) = 2) with h0 | h2
      · left; exact (Sum.inl.inj ((hconn _ _).dist_eq_zero_iff.mp h0)).symm
      · right; refine ⟨by decide, ?_⟩
        rw [← (hconn _ _).coe_dist_eq_edist, h2]; rfl
    · rintro (rfl | ⟨_, heq⟩)
      · exact ⟨by decide, by simp⟩
      · exact ⟨by decide, heq.le⟩
  have hz_not : z ∉ pointSphere P L 2 (Sum.inl z) := fun h ↦ by
    have hle := (mem_pointSphere_iff.mp h).2
    rw [SimpleGraph.edist_self] at hle
    exact absurd hle (by decide)
  rw [hpart, Set.ncard_insert_of_notMem hz_not (Set.toFinite _),
    ncard_pointSphere_two (m := m) (s := s) (t := t) z, add_comm]

private lemma ncard_pointBall_two_inter_of_edist_four {P L : Type*} [Membership P L] {s t : ℕ}
    [hW : IsWeakGeneralizedPolygon P L (2 * 2)] [HasPolygonOrder P L s t] {z₁ z₂ : P}
    (hed : (leviGraph P L).edist (Sum.inl z₁) (Sum.inl z₂) = (4 : ℕ)) :
    (pointBall P L 2 (Sum.inl z₁) ∩ pointBall P L 2 (Sum.inl z₂)).ncard = t + 1 := by
  classical
  have : Finite P := finite_points_of_weak (P := P) (L := L) (n := 2 * 2) (s := s) (t := t)
  have : Finite L := finite_lines_of_weak (P := P) (L := L) (n := 2 * 2) (s := s) (t := t)
  have hl_dist3 : ∀ l : L, z₁ ∈ l →
      (leviGraph P L).edist (Sum.inl z₂) (Sum.inr l) = (2 * 2 - 1 : ℕ) := fun l hzl ↦ by
    obtain ⟨d, hd1, hd2, hed_l⟩ := exists_edist_point_line_odd (m := 2) z₂ l
    rcases (by omega : d = 1 ∨ d = 2) with rfl | rfl
    · rw [show 2 * 1 - 1 = 1 by rfl, Nat.cast_one,
        SimpleGraph.edist_eq_one_iff_adj] at hed_l
      have hz₂l := leviGraph_adj_inl_inr.mp hed_l
      have hle : (leviGraph P L).edist (Sum.inl z₁) (Sum.inl z₂) ≤ (2 : ℕ) :=
        (SimpleGraph.Walk.cons (leviGraph_adj_inl_inr.mpr hzl)
          (SimpleGraph.Walk.cons (leviGraph_adj_inr_inl.mpr hz₂l) .nil)).edist_le
      rw [hed, Nat.cast_le] at hle
      omega
    · exact hed_l
  let e : ↥(pointBall P L 2 (Sum.inl z₁) ∩ pointBall P L 2 (Sum.inl z₂)) ≃ {l : L // z₁ ∈ l} :=
    { toFun := fun ⟨p, hp₁, hp₂⟩ ↦ by
        have hp_ne : z₁ ≠ p := fun heq ↦ by
          rw [← heq, mem_pointBall_iff, show (2 : ℤ).toNat = 2 by decide,
            (leviGraph P L).edist_comm, hed, Nat.cast_le] at hp₂
          omega
        let h := existsUnique_line_of_edist_two (m := 2)
          (edist_eq_two_of_mem_pointBall_ne (m := 2) hp₁ hp_ne)
        exact ⟨Classical.choose h.2, (Classical.choose_spec h.2).1.1⟩
      invFun := fun ⟨l, hzl⟩ ↦ by
        let h := existsUnique_point_edist_even_of_line (m := 2) (d := 2) (by decide) le_rfl
          (hl_dist3 l hzl)
        have hwl : Classical.choose h ∈ l := (Classical.choose_spec h).1.1
        have hw2 : (leviGraph P L).edist (Sum.inl z₂) (Sum.inl (Classical.choose h)) = (2 : ℕ) :=
          (Classical.choose_spec h).1.2.1
        have hle1 : (leviGraph P L).edist (Sum.inl z₁) (Sum.inl (Classical.choose h)) ≤ (2 : ℕ) :=
          (SimpleGraph.Walk.cons (leviGraph_adj_inl_inr.mpr hzl)
            (SimpleGraph.Walk.cons (leviGraph_adj_inr_inl.mpr hwl) .nil)).edist_le
        exact ⟨Classical.choose h,
          ⟨mem_pointBall_iff.mpr ⟨by decide, by simpa using hle1⟩,
           mem_pointBall_iff.mpr ⟨by decide, by simpa using hw2.le⟩⟩⟩
      left_inv := fun ⟨p, hp₁, hp₂⟩ ↦ by
        have hp_ne : z₁ ≠ p := fun heq ↦ by
          rw [← heq, mem_pointBall_iff, show (2 : ℤ).toNat = 2 by decide,
            (leviGraph P L).edist_comm, hed, Nat.cast_le] at hp₂
          omega
        let hl := existsUnique_line_of_edist_two (m := 2)
          (edist_eq_two_of_mem_pointBall_ne (m := 2) hp₁ hp_ne)
        let l := Classical.choose hl.2
        have hzl : z₁ ∈ l := (Classical.choose_spec hl.2).1.1
        have hpl : p ∈ l := (Classical.choose_spec hl.2).1.2
        let hw := existsUnique_point_edist_even_of_line (m := 2) (d := 2) (by decide) le_rfl
          (hl_dist3 l hzl)
        let w := Classical.choose hw
        have hw_other := (Classical.choose_spec hw).1.2.2
        apply Subtype.ext
        dsimp only
        change w = p
        by_contra hpw
        have h4 := hw_other p hpl (Ne.symm hpw)
        rw [mem_pointBall_iff, show (2 : ℤ).toNat = 2 by decide, h4, Nat.cast_le] at hp₂
        omega
      right_inv := fun ⟨l, hzl⟩ ↦ by
        let hw := existsUnique_point_edist_even_of_line (m := 2) (d := 2) (by decide) le_rfl
          (hl_dist3 l hzl)
        let w := Classical.choose hw
        have hwl : w ∈ l := (Classical.choose_spec hw).1.1
        have hw2 : (leviGraph P L).edist (Sum.inl z₂) (Sum.inl w) = (2 : ℕ) :=
          (Classical.choose_spec hw).1.2.1
        have hw_ne : z₁ ≠ w := fun heq ↦ by
          rw [← heq, (leviGraph P L).edist_comm, hed] at hw2
          have := Nat.cast_injective hw2
          omega
        have hed2 : (leviGraph P L).edist (Sum.inl z₁) (Sum.inl w) = (2 : ℕ) :=
          edist_eq_two_of_mem_line_ne (m := 2) hzl hwl hw_ne
        let hl := existsUnique_line_of_edist_two (m := 2) hed2
        apply Subtype.ext
        exact ((Classical.choose_spec hl.2).2 l ⟨hzl, hwl⟩).symm }
  rw [← Nat.card_coe_set_eq, Nat.card_congr e,
    natCard_linesThrough_subtype (P := P) (L := L) (s := s) (t := t) z₁]

/-- Unconditional exclusion of `d = m` when `m = 2` in Theorem `\label{main}`: holds for EVERY
field `F` satisfying `altGeomSum F s 1 ≠ 0` (covering both `(s : F) ≠ 0` and `(s : F) = 0`). -/
theorem contradict_m_eq_two_uncond {F P L : Type*} [Field F] [Membership P L]
    {s t : ℕ} [hT : IsThickGeneralizedPolygon P L (2 * 2)] [HasPolygonOrder P L s t]
    (hst : s ≤ t) (hF : ∀ k : ℕ, 1 ≤ k → k ≤ 1 → altGeomSum F s k ≠ 0)
    {c : P → F} (hc : c ∈ polygonCode F P L) (hT_card : c.support.ncard = s + 1)
    (htrace : IsDistTrace P L 2 2 c.support) (hX : IsXBlockingSet P L 2 c.support)
    (hodd : s < t → Odd 2) : False := by
  classical
  let hW := hT.toIsWeakGeneralizedPolygon
  let _ := hT.toIsGeneralizedPolygon
  have : Finite P := finite_points_of_weak (P := P) (L := L) (n := 2 * 2) (s := s) (t := t)
  have : Finite L := finite_lines_of_weak (P := P) (L := L) (n := 2 * 2) (s := s) (t := t)
  cases nonempty_fintype P
  cases nonempty_fintype L
  have hs2 : 2 ≤ s := HasPolygonOrder.two_le_left (P := P) (L := L) (n := 2 * 2) (s := s) (t := t)
  have hst_eq : s = t :=
    (eq_or_lt_of_le hst).resolve_right fun hlt ↦ absurd (hodd hlt) (by decide)
  have hF1 : altGeomSum F s 1 ≠ 0 := hF 1 le_rfl le_rfl
  obtain ⟨-, -, ⟨z₀, hz₀⟩, x, y, hopp, hsup_eq⟩ := isDistTrace_iff.mp htrace
  have hz₀_tr : z₀ ∈ distTrace P L 2 2 x y := hsup_eq ▸ hz₀
  have h_even_inl : ∀ w : P ⊕ L, z₀ ∈ pointSphere P L 2 w → ∃ p₀ : P, w = Sum.inl p₀ := by
    rintro (p₀ | l₀) hw
    · exact ⟨p₀, rfl⟩
    · exfalso
      rw [pointSphere_inr_eq_empty_of_even l₀ ⟨1, by decide⟩] at hw
      exact Set.notMem_empty z₀ hw
  obtain ⟨x₀, rfl⟩ := h_even_inl x (mem_distTrace_iff.mp hz₀_tr).1
  obtain ⟨y₀, rfl⟩ := h_even_inl y (by
    simpa [show (2 * (2 : ℤ) - 2 : ℤ) = 2 by decide] using (mem_distTrace_iff.mp hz₀_tr).2)
  have hed4 : ∀ z₁ ∈ c.support, ∀ z₂ ∈ c.support, z₁ ≠ z₂ →
      (leviGraph P L).edist (Sum.inl z₁) (Sum.inl z₂) = (4 : ℕ) := fun z₁ h1 z₂ h2 hne ↦
    edist_eq_four_of_mem_distTrace_two hopp (hsup_eq ▸ h1) (hsup_eq ▸ h2) hne
  have hdot_z : ∀ z ∈ c.support,
      c ⬝ᵥ weightedPointVec F P L 2 s z = c z * altGeomSum F s 1 := fun z hz ↦ by
    refine dotProduct_weightedPointVec_eq_single c z z (k := 0) (by omega) (by simp)
      fun w hw hne hwB ↦ ?_
    have h4 := hed4 z hz w hw hne.symm
    rw [mem_pointBall_iff, show (2 * ((2 : ℕ) : ℤ) - 2).toNat = 2 by decide, h4,
      Nat.cast_le] at hwB
    omega
  have hconst : ∀ z ∈ c.support, c z = c z₀ := fun z hz ↦ by
    have heq := (hdot_z z hz).symm.trans
      ((dotProduct_weightedPointVec_eq (t := t) hc z z₀).trans (hdot_z z₀ hz₀))
    exact mul_right_cancel₀ hF1 heq
  have hdot_x₀ : c ⬝ᵥ weightedPointVec F P L 2 s x₀ = ((s + 1 : ℕ) : F) * c z₀ := by
    have hsum : c ⬝ᵥ weightedPointVec F P L 2 s x₀ = ∑ _z ∈ c.support.toFinset, c z₀ := by
      rw [dotProduct,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun z : P ↦ z ∈ c.support)]
      have hzero : ∑ i ∈ Finset.univ.filter (fun z : P ↦ ¬ z ∈ c.support),
          c i * weightedPointVec F P L 2 s x₀ i = 0 :=
        Finset.sum_eq_zero fun z hz ↦ by
          simp [Function.notMem_support.mp (Finset.mem_filter.mp hz).2]
      have hfil : Finset.univ.filter (fun z : P ↦ z ∈ c.support) = c.support.toFinset := by
        ext z; simp
      rw [hzero, add_zero, hfil]
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      have hz_sup : z ∈ c.support := Set.mem_toFinset.mp hz
      have hz_sp := (mem_distTrace_iff.mp (hsup_eq ▸ hz_sup)).1
      rw [mem_pointSphere_iff, Int.toNat_natCast] at hz_sp
      rw [hconst z hz_sup,
        weightedPointVec_apply_of_edist_eq_two_mul (k := 1) (by omega) hz_sp.2,
        show 2 - 1 - 1 = 0 by rfl, altGeomSum_zero, mul_one]
    rw [hsum, Finset.sum_const, nsmul_eq_mul, ← Set.ncard_coe_finset, Set.coe_toFinset, hT_card]
  have hcmp := hdot_x₀.symm.trans
    ((dotProduct_weightedPointVec_eq (t := t) hc x₀ z₀).trans (hdot_z z₀ hz₀))
  have hcz₀ : c z₀ ≠ 0 := Function.mem_support.mp hz₀
  rw [mul_comm (c z₀)] at hcmp
  have hcoeff := mul_right_cancel₀ hcz₀ hcmp
  have hs1_nz : ((s + 1 : ℕ) : F) ≠ 0 := hcoeff ▸ hF1
  let B : P → Set P := fun p ↦ pointBall P L 2 (Sum.inl p)
  have hB_symm : ∀ p z : P, z ∈ B p ↔ p ∈ B z := fun p z ↦ by
    simp [B, mem_pointBall_iff, SimpleGraph.edist_comm]
  have hB₁ : ∀ z ∈ c.support, (B z).ncard = 1 + (t + 1) * s := fun z _ ↦
    ncard_pointBall_two (m := 2) (s := s) (t := t) z
  have hB₂ : ∀ z₁ ∈ c.support, ∀ z₂ ∈ c.support, z₁ ≠ z₂ →
      (B z₁ ∩ B z₂).ncard = t + 1 := fun z₁ h1 z₂ h2 hne ↦
    ncard_pointBall_two_inter_of_edist_four (s := s) (t := t) (hed4 z₁ h1 z₂ h2 hne)
  have hcardP : Nat.card P = (s + 1) * (1 + s * t) := by
    have hp := natCard_points_of_weak_even (P := P) (L := L) (m := 2) (s := s) (t := t)
    simpa [Finset.sum_range_succ] using hp
  have hvar := sum_variance_pointBall B hB_symm hT_card hB₁ hB₂
  have hvar0 : ∑ p : P, (((c.support ∩ B p).ncard : ℤ) - 1) *
      (((s + 1 : ℕ) : ℤ) - (c.support ∩ B p).ncard) = 0 := by
    rw [hvar, hcardP, hst_eq]
    push_cast
    ring
  have hbd : ∀ p : P, 1 ≤ (c.support ∩ B p).ncard ∧ (c.support ∩ B p).ncard ≤ s + 1 := by
    intro p
    refine ⟨?_, ?_⟩
    · obtain ⟨z, hz⟩ := isXBlockingSet_iff.mp hX p
      have hz' : z ∈ c.support ∩ B p := by
        simpa [B, show (2 * ((2 : ℕ) : ℤ) - 2 : ℤ) = 2 by decide] using hz
      exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨z, hz'⟩
    · have hle := Set.ncard_le_ncard (Set.inter_subset_left : c.support ∩ B p ⊆ c.support)
        (Set.toFinite _)
      omega
  have hnonneg : ∀ p ∈ (Finset.univ : Finset P),
      (0 : ℤ) ≤ (((c.support ∩ B p).ncard : ℤ) - 1) *
        (((s + 1 : ℕ) : ℤ) - (c.support ∩ B p).ncard) := fun p _ ↦ by
    have := hbd p
    exact mul_nonneg (by omega) (by omega)
  have hall_eq : ∀ p : P,
      (c.support ∩ B p).ncard = 1 ∨ (c.support ∩ B p).ncard = s + 1 := fun p ↦ by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hvar0 p (Finset.mem_univ p)
    rcases mul_eq_zero.mp h0 with ha | hb <;> omega
  let U : Set P := {p : P | ∀ z ∈ c.support, p ∈ B z}
  have hU_iff : ∀ p : P, p ∈ U ↔ (c.support ∩ B p).ncard = s + 1 := fun p ↦ by
    constructor
    · intro hp
      have heq : c.support ∩ B p = c.support :=
        Set.inter_eq_left.mpr fun z hz ↦ (hB_symm p z).mpr (hp z hz)
      rw [heq, hT_card]
    · intro hcard z hz
      have heq := Set.eq_of_subset_of_ncard_le
        (Set.inter_subset_left : c.support ∩ B p ⊆ c.support)
        (by rw [hcard, hT_card]) (Set.toFinite _)
      exact (hB_symm p z).mp (heq.symm ▸ hz).2
  have hU_card : U.ncard = s + 1 := by
    have hsum1 : ∑ p : P, (((c.support ∩ B p).ncard : ℤ) - 1) =
        ((s + 1 : ℕ) : ℤ) * (s : ℤ) := by
      rw [Finset.sum_sub_distrib, sum_ncard_inter_pointBall B hB_symm hT_card hB₁,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
        hcardP, hst_eq]
      push_cast; ring
    have hsumU : ∑ p : P, (((c.support ∩ B p).ncard : ℤ) - 1) = (U.ncard : ℤ) * (s : ℤ) := by
      have hterm : ∀ p : P, (((c.support ∩ B p).ncard : ℤ) - 1) =
          if p ∈ U then (s : ℤ) else 0 := fun p ↦ by
        by_cases hp : p ∈ U
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h, (hU_iff p).mp hp]; push_cast; ring
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp]
          have hne : (c.support ∩ B p).ncard ≠ s + 1 := fun hc ↦ hp ((hU_iff p).mpr hc)
          have h1 : (c.support ∩ B p).ncard = 1 := (hall_eq p).resolve_right hne
          rw [h1]; norm_num
      simp_rw [hterm]
      have hfil : ∑ p : P, (if p ∈ U then (s : ℤ) else 0) =
          ∑ _p ∈ Finset.univ.filter (· ∈ U), (s : ℤ) :=
        (Finset.sum_filter (fun p : P ↦ p ∈ U) (fun _ ↦ (s : ℤ))).symm
      have hset : ↑(Finset.univ.filter (· ∈ U)) = U := by ext p; simp
      rw [hfil, Finset.sum_const, nsmul_eq_mul, ← Set.ncard_coe_finset, hset]
    have hmul : (U.ncard : ℤ) * (s : ℤ) = ((s + 1 : ℕ) : ℤ) * (s : ℤ) := hsumU.symm.trans hsum1
    have hzs : (s : ℤ) ≠ 0 := by omega
    exact Int.ofNat.inj (mul_right_cancel₀ hzs hmul)
  have hUT_disj : Disjoint U c.support := Set.disjoint_left.mpr fun z hzU hzT ↦ by
    have hpos : 0 < (c.support \ {z}).ncard := by
      rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hzT), Set.ncard_singleton, hT_card]
      omega
    obtain ⟨z', hz'⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
    have hle := (mem_pointBall_iff.mp (hzU z' hz'.1)).2
    have h4 := hed4 z' hz'.1 z hzT hz'.2
    rw [show (2 : ℤ).toNat = 2 by decide, h4, Nat.cast_le] at hle
    omega
  have hl_T_le : ∀ l : L, ({p : P | p ∈ l} ∩ c.support).ncard ≤ 1 := fun l ↦
    (Set.ncard_le_one (Set.toFinite ({p : P | p ∈ l} ∩ c.support))).mpr fun z₁ h₁ z₂ h₂ ↦ by
      by_contra hne
      have hz₁l : z₁ ∈ l := h₁.1
      have hz₂l : z₂ ∈ l := h₂.1
      have h2 := edist_eq_two_of_mem_line_ne (m := 2) hz₁l hz₂l hne
      have h4 := hed4 z₁ h₁.2 z₂ h₂.2 hne
      rw [h2] at h4
      have := Nat.cast_injective h4
      omega
  have hl_U_le : ∀ l : L, ({p : P | p ∈ l} ∩ U).ncard ≤ 1 := fun l ↦
    (Set.ncard_le_one (Set.toFinite ({p : P | p ∈ l} ∩ U))).mpr fun p₁ h₁ p₂ h₂ ↦ by
      have hpos : 0 < (c.support \ {p : P | p ∈ l}).ncard := by
        have hdisj : Disjoint (c.support \ {p : P | p ∈ l}) (c.support ∩ {p : P | p ∈ l}) :=
          Set.disjoint_left.mpr fun _ ha hb ↦ ha.2 hb.2
        have hsum := Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
        rw [Set.sdiff_union_inter, Set.inter_comm, hT_card] at hsum
        have hle := hl_T_le l
        omega
      obtain ⟨z, hzT, hzl⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
      have hdist3 : (leviGraph P L).edist (Sum.inl z) (Sum.inr l) = (2 * 2 - 1 : ℕ) := by
        obtain ⟨d, hd1, hd2, hed⟩ := exists_edist_point_line_odd (m := 2) z l
        rcases (by omega : d = 1 ∨ d = 2) with rfl | rfl
        · rw [show 2 * 1 - 1 = 1 by rfl, Nat.cast_one, SimpleGraph.edist_eq_one_iff_adj] at hed
          exact False.elim (hzl (leviGraph_adj_inl_inr.mp hed))
        · exact hed
      obtain ⟨w, ⟨_, hw2, hw_other⟩, _⟩ :=
        existsUnique_point_edist_even_of_line (m := 2) (d := 2) (by decide) le_rfl hdist3
      have hpi2 : ∀ p ∈ {p : P | p ∈ l} ∩ U,
          (leviGraph P L).edist (Sum.inl z) (Sum.inl p) = (2 : ℕ) := fun p hp ↦
        edist_eq_two_of_mem_pointBall_ne (m := 2) (hp.2 z hzT) fun heq ↦ hzl (heq ▸ hp.1)
      have hp_eq : ∀ p ∈ {p : P | p ∈ l} ∩ U, p = w := fun p hp ↦ by
        by_contra hne
        have h4 := hw_other p hp.1 hne
        rw [hpi2 p hp] at h4
        have := Nat.cast_injective h4
        omega
      exact (hp_eq p₁ h₁).trans (hp_eq p₂ h₂).symm
  have hT_to_U : ∀ (z : P) (l : L), z ∈ c.support → z ∈ l → ∃ p ∈ U, p ∈ l := by
    intro z l hzT hzl
    have hed_zp : ∀ p : ↥U, (leviGraph P L).edist (Sum.inl z) (Sum.inl p.1) = (2 : ℕ) :=
      fun p ↦ edist_eq_two_of_mem_pointBall_ne (m := 2) (p.2 z hzT)
        fun heq ↦ Set.disjoint_left.mp hUT_disj p.2 (heq ▸ hzT)
    let f : ↥U → {l' : L // z ∈ l'} := fun p ↦
      ⟨Classical.choose (existsUnique_line_of_edist_two (m := 2) (hed_zp p)).2,
       (Classical.choose_spec (existsUnique_line_of_edist_two (m := 2) (hed_zp p)).2).1.1⟩
    have hf_mem : ∀ p : ↥U, p.1 ∈ (f p).1 := fun p ↦
      (Classical.choose_spec (existsUnique_line_of_edist_two (m := 2) (hed_zp p)).2).1.2
    have hf_inj : Function.Injective f := fun p₁ p₂ heq ↦ by
      have hsub := hl_U_le (f p₁).1
      have hp1_in : p₁.1 ∈ {q : P | q ∈ (f p₁).1} ∩ U := ⟨hf_mem p₁, p₁.2⟩
      have hp2_in : p₂.1 ∈ {q : P | q ∈ (f p₁).1} ∩ U := ⟨heq ▸ hf_mem p₂, p₂.2⟩
      have hcard_le : ({p₁.1, p₂.1} : Set P).ncard ≤ 1 :=
        (Set.ncard_le_ncard (Set.pair_subset hp1_in hp2_in) (Set.toFinite _)).trans hsub
      by_contra hne
      rw [Set.ncard_pair (fun h ↦ hne (Subtype.ext h))] at hcard_le
      omega
    have hcard_eq : Fintype.card ↥U = Fintype.card {l' : L // z ∈ l'} := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
        hU_card, natCard_linesThrough_subtype (P := P) (L := L) (s := s) (t := t) z, hst_eq]
    obtain ⟨p, hp⟩ := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard_eq⟩ |>.2
      ⟨l, hzl⟩
    have hfl : (f p).1 = l := congrArg Subtype.val hp
    exact ⟨p.1, p.2, hfl ▸ hf_mem p⟩
  have hU_to_T : ∀ (p : P) (l : L), p ∈ U → p ∈ l → ∃ z ∈ c.support, z ∈ l := by
    intro p l hpU hpl
    have hed_pz : ∀ z : ↥c.support,
        (leviGraph P L).edist (Sum.inl p) (Sum.inl z.1) = (2 : ℕ) := fun z ↦
      edist_eq_two_of_mem_pointBall_ne (m := 2) ((hB_symm p z.1).mpr (hpU z.1 z.2))
        fun heq ↦ Set.disjoint_left.mp hUT_disj (heq ▸ hpU) z.2
    let g : ↥c.support → {l' : L // p ∈ l'} := fun z ↦
      ⟨Classical.choose (existsUnique_line_of_edist_two (m := 2) (hed_pz z)).2,
       (Classical.choose_spec (existsUnique_line_of_edist_two (m := 2) (hed_pz z)).2).1.1⟩
    have hg_mem : ∀ z : ↥c.support, z.1 ∈ (g z).1 := fun z ↦
      (Classical.choose_spec (existsUnique_line_of_edist_two (m := 2) (hed_pz z)).2).1.2
    have hg_inj : Function.Injective g := fun z₁ z₂ heq ↦ by
      have hsub := hl_T_le (g z₁).1
      have hz1_in : z₁.1 ∈ {q : P | q ∈ (g z₁).1} ∩ c.support := ⟨hg_mem z₁, z₁.2⟩
      have hz2_in : z₂.1 ∈ {q : P | q ∈ (g z₁).1} ∩ c.support := ⟨heq ▸ hg_mem z₂, z₂.2⟩
      have hcard_le : ({z₁.1, z₂.1} : Set P).ncard ≤ 1 :=
        (Set.ncard_le_ncard (Set.pair_subset hz1_in hz2_in) (Set.toFinite _)).trans hsub
      by_contra hne
      rw [Set.ncard_pair (fun h ↦ hne (Subtype.ext h))] at hcard_le
      omega
    have hcard_eq : Fintype.card ↥c.support = Fintype.card {l' : L // p ∈ l'} := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
        hT_card, natCard_linesThrough_subtype (P := P) (L := L) (s := s) (t := t) p, hst_eq]
    obtain ⟨z, hz⟩ := (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, hcard_eq⟩ |>.2
      ⟨l, hpl⟩
    have hgl : (g z).1 = l := congrArg Subtype.val hz
    exact ⟨z.1, z.2, hgl ▸ hg_mem z⟩
  let u : P → F := setIndicator F U - setIndicator F c.support
  have hu_dual : u ∈ Submodule.euclideanDual (polygonCode F P L) := by
    rw [mem_euclideanDual_polygonCode_iff]
    intro l
    have hcard_eq : ({p : P | p ∈ l} ∩ U).ncard = ({p : P | p ∈ l} ∩ c.support).ncard := by
      by_cases hT_ne : ({p : P | p ∈ l} ∩ c.support).Nonempty
      · obtain ⟨z, hzl, hzT⟩ := hT_ne
        obtain ⟨p, hpU, hpl⟩ := hT_to_U z l hzT hzl
        have h1T : ({q : P | q ∈ l} ∩ c.support).ncard = 1 :=
          Nat.le_antisymm (hl_T_le l)
            ((Set.ncard_pos (Set.toFinite _)).mpr ⟨z, hzl, hzT⟩)
        have h1U : ({q : P | q ∈ l} ∩ U).ncard = 1 :=
          Nat.le_antisymm (hl_U_le l)
            ((Set.ncard_pos (Set.toFinite _)).mpr ⟨p, hpl, hpU⟩)
        rw [h1U, h1T]
      · have hU_empty : ¬ ({p : P | p ∈ l} ∩ U).Nonempty := fun ⟨p, hpl, hpU⟩ ↦ by
          obtain ⟨z, hzT, hzl⟩ := hU_to_T p l hpU hpl
          exact hT_ne ⟨z, hzl, hzT⟩
        rw [Set.not_nonempty_iff_eq_empty.mp hT_ne, Set.not_nonempty_iff_eq_empty.mp hU_empty]
    have hdot_set : ∀ S : Set P, lineIndicator F P l ⬝ᵥ setIndicator F S =
        (({p : P | p ∈ l} ∩ S).ncard : F) := fun S ↦ by
      rw [dotProduct]
      have hterm : ∀ p : P, lineIndicator F P l p * setIndicator F S p =
          if p ∈ {p : P | p ∈ l} ∩ S then (1 : F) else 0 := fun p ↦ by
        by_cases hpl : p ∈ l <;> by_cases hpS : p ∈ S
        · simp [lineIndicator_apply_of_mem hpl, setIndicator_apply_of_mem hpS, hpl, hpS]
        · simp [lineIndicator_apply_of_mem hpl, setIndicator_apply_of_notMem hpS, hpl, hpS]
        · simp [lineIndicator_apply_of_notMem hpl, setIndicator_apply_of_mem hpS, hpl, hpS]
        · simp [lineIndicator_apply_of_notMem hpl, setIndicator_apply_of_notMem hpS, hpl, hpS]
      simp_rw [hterm, Finset.sum_boole]
      have hcoe : ↑(Finset.univ.filter (· ∈ {p : P | p ∈ l} ∩ S)) = {p : P | p ∈ l} ∩ S := by
        ext p; simp
      rw [← Set.ncard_coe_finset, hcoe]
    rw [dotProduct_sub, hdot_set U, hdot_set c.support, hcard_eq, sub_self]
  have hcu0 : u ⬝ᵥ c = 0 := by
    rw [dotProduct_comm]
    exact (Submodule.mem_euclideanDual.mp hu_dual) c hc
  have hcu_val : u ⬝ᵥ c = -(((s + 1 : ℕ) : F) * c z₀) := by
    rw [dotProduct,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun z : P ↦ z ∈ c.support)]
    have hzero : ∑ i ∈ Finset.univ.filter (fun z : P ↦ ¬ z ∈ c.support), u i * c i = 0 :=
      Finset.sum_eq_zero fun z hz ↦ by
        rw [Function.notMem_support.mp (Finset.mem_filter.mp hz).2, mul_zero]
    have hfil : Finset.univ.filter (fun z : P ↦ z ∈ c.support) = c.support.toFinset := by
      ext z; simp
    rw [hzero, add_zero, hfil]
    have hterm : ∀ z ∈ c.support.toFinset, u z * c z = -c z₀ := fun z hz ↦ by
      have hzT : z ∈ c.support := Set.mem_toFinset.mp hz
      have hz_notU : z ∉ U := fun hzU ↦ Set.disjoint_left.mp hUT_disj hzU hzT
      simp [u, setIndicator_apply_of_notMem hz_notU, setIndicator_apply_of_mem hzT, hconst z hzT]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, ← Set.ncard_coe_finset,
      Set.coe_toFinset, hT_card]
    ring
  rw [hcu_val, neg_eq_zero] at hcu0
  rcases mul_eq_zero.mp hcu0 with h | h
  · exact hs1_nz h
  · exact hcz₀ h

end ExclusionMEqTwo

end Papers.arxiv_2511_07697
