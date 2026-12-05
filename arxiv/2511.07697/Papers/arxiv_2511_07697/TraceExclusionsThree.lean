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

public import Papers.arxiv_2511_07697.HexagonMetricCounts

/-!
# Unconditional Exclusion of `d = m` at `m = 3` (Generalised Hexagons)

Proves the unconditional exclusion of distance `3`-traces (`d = m = 3`) for minimum-weight
codewords of `polygonCode F P L` in Theorem `\label{main}`
(`main.tex`, lines 808–839), covering both `(s : F) ≠ 0` (via
weighted point vector pairings) and `(s : F) = 0` (via the distance-`4` ball variance identity,
establishing `s = t`, and a dual indicator `setIndicator F A + setIndicator F S₂ -
setIndicator F U`), strictly under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2511_07697.contradict_m_eq_three_of_ne_zero`: exclusion of `d = m = 3` when
  `(s : F) ≠ 0`.
- `Papers.arxiv_2511_07697.contradict_m_eq_three_of_zero`: exclusion of `d = m = 3` when
  `(s : F) = 0` and `s ≤ t`.
- `Papers.arxiv_2511_07697.contradict_m_eq_three_uncond`: unconditional exclusion of `d = m = 3`
  under the exact hypotheses of Theorem `\label{main}`.
-/

public section

namespace Papers.arxiv_2511_07697

open Configuration

section HexagonExclusionHelpers

private lemma edist_eq_six_of_mem_distTrace_three {P L : Type*} [Membership P L]
    [hW : IsWeakGeneralizedPolygon P L (2 * 3)] {L₁ L₂ : L}
    (hopp : IsOpposite P L (2 * 3) (Sum.inr L₁) (Sum.inr L₂)) {T : Set P}
    (hT_eq : T = distTrace P L 3 3 (Sum.inr L₁) (Sum.inr L₂))
    {z₁ z₂ : P} (hz₁ : z₁ ∈ T) (hz₂ : z₂ ∈ T) (hne : z₁ ≠ z₂) :
    (leviGraph P L).edist (Sum.inl z₁) (Sum.inl z₂) = (6 : ℕ) := by
  have hconn := hW.connected_leviGraph
  have hwalk3 : ∀ z ∈ T, ∃ W : (leviGraph P L).Walk (Sum.inr L₁) (Sum.inl z),
      W.IsPath ∧ W.length = 3 := fun z hz ↦ by
    have hz_sp := (mem_distTrace_iff.mp (hT_eq ▸ hz)).1
    rw [mem_pointSphere_iff, Int.toNat_natCast, ← (hconn _ _).coe_dist_eq_edist] at hz_sp
    obtain ⟨W, hWp, hWl⟩ := hconn.exists_path_of_dist (Sum.inr L₁) (Sum.inl z)
    exact ⟨W, hWp, hWl.trans (Nat.cast_injective hz_sp.2)⟩
  obtain ⟨W₁, hW₁p, hW₁l⟩ := hwalk3 z₁ hz₁
  obtain ⟨W₂, hW₂p, hW₂l⟩ := hwalk3 z₂ hz₂
  exact edist_inl_eq_six_of_walks W₁ hW₁p hW₁l W₂ hW₂p hW₂l
    (walks_disjoint_of_distTrace_three hopp (hT_eq ▸ hz₁) (hT_eq ▸ hz₂) hne W₁ hW₁l W₂ hW₂l)

private lemma distTrace_three_witness_lines {P L : Type*} [Membership P L]
    {T : Set P} (htrace : IsDistTrace P L 3 3 T) :
    ∃ (z₀ : P) (L₁ L₂ : L), z₀ ∈ T ∧
      IsOpposite P L (2 * 3) (Sum.inr L₁) (Sum.inr L₂) ∧
      T = distTrace P L 3 3 (Sum.inr L₁) (Sum.inr L₂) := by
  obtain ⟨-, -, ⟨z₀, hz₀⟩, x, y, hopp, hsup_eq⟩ := isDistTrace_iff.mp htrace
  have hz₀_tr : z₀ ∈ distTrace P L 3 3 x y := hsup_eq ▸ hz₀
  have h_odd_inr : ∀ w : P ⊕ L, z₀ ∈ pointSphere P L 3 w → ∃ l₀ : L, w = Sum.inr l₀ := by
    rintro (p₀ | l₀) hw
    · exfalso
      rw [pointSphere_eq_empty_of_odd p₀ ⟨1, by decide⟩] at hw
      exact Set.notMem_empty z₀ hw
    · exact ⟨l₀, rfl⟩
  obtain ⟨L₁, rfl⟩ := h_odd_inr x (mem_distTrace_iff.mp hz₀_tr).1
  obtain ⟨L₂, rfl⟩ := h_odd_inr y (by
    simpa [show (2 * (3 : ℤ) - 3 : ℤ) = 3 by decide] using (mem_distTrace_iff.mp hz₀_tr).2)
  exact ⟨z₀, L₁, L₂, hz₀, hopp, hsup_eq⟩

private lemma eq_of_isDistTrace_three {P L : Type*} [Membership P L] {s t : ℕ}
    [hT : IsThickGeneralizedPolygon P L (2 * 3)] [HasPolygonOrder P L s t]
    (hst : s ≤ t) {T : Set P} (hT_card : T.ncard = s + 1)
    (htrace : IsDistTrace P L 3 3 T) (hX : IsXBlockingSet P L 3 T) :
    s = t ∧ ∀ p : P,
      (T ∩ pointBall P L 4 (Sum.inl p)).ncard = 1 ∨
      (T ∩ pointBall P L 4 (Sum.inl p)).ncard = s + 1 := by
  classical
  let hW := hT.toIsWeakGeneralizedPolygon
  let _ := hT.toIsGeneralizedPolygon
  have : Finite P := finite_points_of_weak (P := P) (L := L) (n := 2 * 3) (s := s) (t := t)
  cases nonempty_fintype P
  have hs2 : 2 ≤ s :=
    HasPolygonOrder.two_le_left (P := P) (L := L) (n := 2 * 3) (s := s) (t := t)
  have ht2 : 2 ≤ t :=
    HasPolygonOrder.two_le_right (P := P) (L := L) (n := 2 * 3) (s := s) (t := t)
  obtain ⟨_, L₁, L₂, -, hopp, hT_eq⟩ := distTrace_three_witness_lines htrace
  have hed6 : ∀ z₁ ∈ T, ∀ z₂ ∈ T, z₁ ≠ z₂ →
      (leviGraph P L).edist (Sum.inl z₁) (Sum.inl z₂) = (6 : ℕ) := fun z₁ h1 z₂ h2 hne ↦
    edist_eq_six_of_mem_distTrace_three hopp hT_eq h1 h2 hne
  let B : P → Set P := fun p ↦ pointBall P L 4 (Sum.inl p)
  have hB_symm : ∀ p z : P, z ∈ B p ↔ p ∈ B z := fun p z ↦ by
    simp [B, mem_pointBall_iff, SimpleGraph.edist_comm]
  have hB₁ : ∀ z ∈ T, (B z).ncard = 1 + (t + 1) * s + (t + 1) * t * s ^ 2 := fun z _ ↦
    ncard_pointBall_four (P := P) (L := L) (s := s) (t := t) z
  have hB₂ : ∀ z₁ ∈ T, ∀ z₂ ∈ T, z₁ ≠ z₂ →
      (B z₁ ∩ B z₂).ncard = (t + 1) * (2 + (t + 1) * (s - 1)) := fun z₁ h1 z₂ h2 hne ↦
    ncard_pointBall_four_inter_of_edist_six (s := s) (t := t) (hed6 z₁ h1 z₂ h2 hne)
  have hcardP : Nat.card P = (s + 1) * (1 + s * t + (s * t) ^ 2) := by
    have hp := natCard_points_of_weak_even (P := P) (L := L) (m := 3) (s := s) (t := t)
    simpa [Finset.sum_range_succ, pow_two] using hp
  have hvar := sum_variance_pointBall B hB_symm hT_card hB₁ hB₂
  have hvar_id : ∑ p : P, (((T ∩ B p).ncard : ℤ) - 1) * (((s + 1 : ℕ) : ℤ) - (T ∩ B p).ncard) =
      -((s : ℤ) * ((s : ℤ) + 1) * (t : ℤ) * ((t : ℤ) - (s : ℤ)) * ((s : ℤ) - 1)) := by
    rw [hvar, hcardP]
    have hs_sub : ((s - 1 : ℕ) : ℤ) = (s : ℤ) - 1 := by omega
    push_cast
    rw [hs_sub]
    ring
  have hbd : ∀ p : P, 1 ≤ (T ∩ B p).ncard ∧ (T ∩ B p).ncard ≤ s + 1 := by
    intro p
    refine ⟨?_, ?_⟩
    · obtain ⟨z, hz⟩ := isXBlockingSet_iff.mp hX p
      have hz' : z ∈ T ∩ B p := by
        simpa [B, show (2 * ((3 : ℕ) : ℤ) - 2 : ℤ) = 4 by decide] using hz
      exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨z, hz'⟩
    · have hle := Set.ncard_le_ncard (Set.inter_subset_left : T ∩ B p ⊆ T) (Set.toFinite _)
      omega
  have hnonneg : ∀ p ∈ (Finset.univ : Finset P),
      (0 : ℤ) ≤ (((T ∩ B p).ncard : ℤ) - 1) * (((s + 1 : ℕ) : ℤ) - (T ∩ B p).ncard) :=
    fun p _ ↦ by
      have := hbd p
      exact mul_nonneg (by omega) (by omega)
  have hsum_ge : (0 : ℤ) ≤
      ∑ p : P, (((T ∩ B p).ncard : ℤ) - 1) * (((s + 1 : ℕ) : ℤ) - (T ∩ B p).ncard) :=
    Finset.sum_nonneg hnonneg
  have hprod_ge :
      (0 : ℤ) ≤ (s : ℤ) * ((s : ℤ) + 1) * (t : ℤ) * ((t : ℤ) - (s : ℤ)) * ((s : ℤ) - 1) := by
    refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) ?_) ?_ <;> omega
  have hsum0 :
      ∑ p : P, (((T ∩ B p).ncard : ℤ) - 1) * (((s + 1 : ℕ) : ℤ) - (T ∩ B p).ncard) = 0 :=
    le_antisymm (by linarith [hvar_id, hprod_ge]) hsum_ge
  have hprod0 :
      (s : ℤ) * ((s : ℤ) + 1) * (t : ℤ) * ((t : ℤ) - (s : ℤ)) * ((s : ℤ) - 1) = 0 := by
    linarith [hvar_id, hsum0]
  have hst_eq : s = t := by
    rcases mul_eq_zero.mp hprod0 with h1 | h5
    · rcases mul_eq_zero.mp h1 with h2 | h4
      · rcases mul_eq_zero.mp h2 with h3 | ht0
        · rcases mul_eq_zero.mp h3 with hs0 | hs1 <;> omega
        · omega
      · omega
    · omega
  refine ⟨hst_eq, fun p ↦ ?_⟩
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 p (Finset.mem_univ p)
  rcases mul_eq_zero.mp h0 with ha | hb
  · left; dsimp only [B] at ha; omega
  · right; dsimp only [B] at hb; omega

end HexagonExclusionHelpers

section MainHexagonExclusion

/-- Exclusion of `d = m = 3` when `(s : F) ≠ 0` via weighted point-vector pairings. -/
theorem contradict_m_eq_three_of_ne_zero {F P L : Type*} [Field F] [Membership P L] {s t : ℕ}
    [hT : IsThickGeneralizedPolygon P L (2 * 3)] [HasPolygonOrder P L s t]
    (hF : ∀ k : ℕ, 1 ≤ k → k ≤ 2 → altGeomSum F s k ≠ 0)
    (hs0 : (s : F) ≠ 0) {c : P → F} (hc : c ∈ polygonCode F P L)
    (htrace : IsDistTrace P L 3 3 c.support) : False := by
  classical
  let hW := hT.toIsWeakGeneralizedPolygon
  let _ := hT.toIsGeneralizedPolygon
  have _ : Finite P := finite_points_of_weak (P := P) (L := L) (n := 2 * 3) (s := s) (t := t)
  cases nonempty_fintype P
  have hconn := hW.connected_leviGraph
  have hF2 : altGeomSum F s 2 ≠ 0 := hF 2 (by decide) (by decide)
  obtain ⟨z₀, L₁, L₂, hz₀, hopp, hsup_eq⟩ := distTrace_three_witness_lines htrace
  have hwalk3 : ∀ z ∈ c.support, ∃ W : (leviGraph P L).Walk (Sum.inr L₁) (Sum.inl z),
      W.IsPath ∧ W.length = 3 := fun z hz ↦ by
    have hz_sp := (mem_distTrace_iff.mp (hsup_eq ▸ hz)).1
    rw [mem_pointSphere_iff, Int.toNat_natCast, ← (hconn _ _).coe_dist_eq_edist] at hz_sp
    obtain ⟨W, hWp, hWl⟩ := hconn.exists_path_of_dist (Sum.inr L₁) (Sum.inl z)
    exact ⟨W, hWp, hWl.trans (Nat.cast_injective hz_sp.2)⟩
  have hed6 : ∀ z₁ z₂ : P, z₁ ∈ c.support → z₂ ∈ c.support → z₁ ≠ z₂ →
      (leviGraph P L).edist (Sum.inl z₁) (Sum.inl z₂) = (6 : ℕ) := fun z₁ z₂ h1 h2 hne ↦
    edist_eq_six_of_mem_distTrace_three hopp hsup_eq h1 h2 hne
  have hdot_z : ∀ z ∈ c.support,
      c ⬝ᵥ weightedPointVec F P L 3 s z = c z * altGeomSum F s 2 := fun z hz ↦ by
    refine dotProduct_weightedPointVec_eq_single c z z (k := 0) (by omega) (by simp)
      fun w hw hne hwB ↦ ?_
    have h6 := hed6 z w hz hw hne.symm
    rw [mem_pointBall_iff, show (2 * ((3 : ℕ) : ℤ) - 2).toNat = 4 by decide, h6,
      Nat.cast_le] at hwB
    omega
  obtain ⟨W₀, _, hW₀l⟩ := hwalk3 z₀ hz₀
  have hW₀_1 : ∃ p₀ : P, W₀.getVert 1 = Sum.inl p₀ ∧ p₀ ∈ L₁ := by
    have hadj := W₀.adj_getVert_succ (by omega : 0 < W₀.length)
    rw [SimpleGraph.Walk.getVert_zero] at hadj
    rcases hv : W₀.getVert 1 with p₀ | l'
    · exact ⟨p₀, rfl, leviGraph_adj_inr_inl.mp (hv ▸ hadj)⟩
    · exact False.elim (not_leviGraph_adj_inr_inr (hv ▸ hadj))
  obtain ⟨p₀, hp₀_get, hp₀L₁⟩ := hW₀_1
  have hW₀_2 : ∃ M₀ : L, W₀.getVert 2 = Sum.inr M₀ ∧ p₀ ∈ M₀ ∧ z₀ ∈ M₀ := by
    have hadj1 := W₀.adj_getVert_succ (by omega : 1 < W₀.length)
    have hadj2 := W₀.adj_getVert_succ (by omega : 2 < W₀.length)
    rw [hp₀_get] at hadj1
    rw [show (2 + 1 : ℕ) = 3 by rfl, ← hW₀l, SimpleGraph.Walk.getVert_length] at hadj2
    rcases hv : W₀.getVert 2 with q | M₀
    · exact False.elim (not_leviGraph_adj_inl_inl (hv ▸ hadj1))
    · exact ⟨M₀, rfl, leviGraph_adj_inl_inr.mp (hv ▸ hadj1),
        leviGraph_adj_inr_inl.mp (hv ▸ hadj2)⟩
  obtain ⟨M₀, hM₀_get, hp₀M₀, hz₀M₀⟩ := hW₀_2
  have hp₀_ne_z₀ : p₀ ≠ z₀ := fun heq ↦ by
    have hed1 := SimpleGraph.edist_eq_one_iff_adj.mpr (leviGraph_adj_inr_inl.mpr (heq ▸ hp₀L₁))
    have hz := (mem_pointSphere_iff.mp (mem_distTrace_iff.mp (hsup_eq ▸ hz₀)).1).2
    rw [Int.toNat_natCast, hed1] at hz
    have := Nat.cast_injective hz
    omega
  have hs2 : 2 ≤ s :=
    HasPolygonOrder.two_le_left (P := P) (L := L) (n := 2 * 3) (s := s) (t := t)
  have hu_ex : ∃ u : P, u ∈ M₀ ∧ u ≠ p₀ ∧ u ≠ z₀ := by
    have hfinM := HasPolygonOrder.finite_pointsOn_set (s := s) (t := t) M₀
    have hcardM : {q : P | q ∈ M₀}.ncard = s + 1 :=
      HasPolygonOrder.ncard_pointsOn (s := s) (t := t) M₀
    have hsub : ({p₀, z₀} : Set P) ⊆ {q : P | q ∈ M₀} := fun q hq ↦ by
      rcases hq with rfl | rfl <;> assumption
    have hpos : 0 < ({q : P | q ∈ M₀} \ {p₀, z₀}).ncard := by
      rw [Set.ncard_sdiff hsub, Set.ncard_pair hp₀_ne_z₀, hcardM]
      omega
    obtain ⟨u, huM, hu_not⟩ := (Set.ncard_pos hfinM.sdiff).mp hpos
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hu_not
    exact ⟨u, huM, hu_not.1, hu_not.2⟩
  obtain ⟨u, huM₀, hu_ne_p₀, hu_ne_z₀⟩ := hu_ex
  have hed_u_z₀ : (leviGraph P L).edist (Sum.inl u) (Sum.inl z₀) = (2 * 1 : ℕ) :=
    by simpa using edist_eq_two_of_mem_line_ne (m := 3) huM₀ hz₀M₀ hu_ne_z₀
  let Wu : (leviGraph P L).Walk (Sum.inr L₁) (Sum.inl u) :=
    .cons (leviGraph_adj_inr_inl.mpr hp₀L₁)
      (.cons (leviGraph_adj_inl_inr.mpr hp₀M₀)
        (.cons (leviGraph_adj_inr_inl.mpr huM₀) .nil))
  have hu_dist3 : (leviGraph P L).dist (Sum.inr L₁) (Sum.inl u) = 3 := by
    have hle : (leviGraph P L).dist (Sum.inr L₁) (Sum.inl u) ≤ 3 := by
      simpa [Wu] using SimpleGraph.dist_le Wu
    have hfin : (leviGraph P L).edist (Sum.inr L₁) (Sum.inl u) < ⊤ :=
      lt_of_le_of_lt Wu.edist_le (by simp)
    obtain ⟨k, hk⟩ := odd_dist_leviGraph_inr_inl hfin
    have hne1 : (leviGraph P L).dist (Sum.inr L₁) (Sum.inl u) ≠ 1 := fun h1 ↦ by
      have hed1 : (leviGraph P L).edist (Sum.inr L₁) (Sum.inl u) = 1 := by
        rw [← (hconn _ _).coe_dist_eq_edist, h1, Nat.cast_one]
      have huL₁ : u ∈ L₁ := leviGraph_adj_inr_inl.mp (SimpleGraph.edist_eq_one_iff_adj.mp hed1)
      have hL_eq : L₁ = M₀ :=
        hW.partialLinear.eq_of_ne_point hu_ne_p₀ huL₁ hp₀L₁ huM₀ hp₀M₀
      have hed1' :=
        SimpleGraph.edist_eq_one_iff_adj.mpr (leviGraph_adj_inr_inl.mpr (hL_eq ▸ hz₀M₀))
      have hz := (mem_pointSphere_iff.mp (mem_distTrace_iff.mp (hsup_eq ▸ hz₀)).1).2
      rw [Int.toNat_natCast, hed1'] at hz
      have := Nat.cast_injective hz
      omega
    omega
  have hWu_path : Wu.IsPath := isPath_of_length_eq_dist_three Wu (by simp [Wu, hu_dist3])
  have hed_u_z : ∀ z ∈ c.support, z ≠ z₀ →
      (leviGraph P L).edist (Sum.inl u) (Sum.inl z) = (6 : ℕ) := fun z hz hzz₀ ↦ by
    obtain ⟨Wz, hWzp, hWzl⟩ := hwalk3 z hz
    have hdisj₀ := walks_disjoint_of_distTrace_three hopp (hsup_eq ▸ hz₀) (hsup_eq ▸ hz)
      hzz₀.symm W₀ hW₀l Wz hWzl
    have hu_not_Wz : Sum.inl u ∉ Wz.support := fun huWz ↦ by
      have hk_le : (Wz.takeUntil (Sum.inl u) huWz).length ≤ 3 :=
        hWzl ▸ Wz.length_takeUntil_le_length huWz
      have hle_u : 3 ≤ (Wz.takeUntil (Sum.inl u) huWz).length :=
        hu_dist3 ▸ SimpleGraph.dist_le (Wz.takeUntil (Sum.inl u) huWz)
      have hdrop0 : (Wz.dropUntil (Sum.inl u) huWz).length = 0 := by
        have hsp := congrArg SimpleGraph.Walk.length (Wz.take_spec huWz)
        rw [SimpleGraph.Walk.length_append, hWzl] at hsp
        omega
      have huz : u = z :=
        Sum.inl.inj ((Wz.dropUntil (Sum.inl u) huWz).eq_of_length_eq_zero hdrop0)
      have hed6' := hed6 z z₀ hz hz₀ hzz₀
      rw [← huz, hed_u_z₀] at hed6'
      have := Nat.cast_injective hed6'
      omega
    have hdisj_u : ∀ v, v ∈ Wu.support → v ∈ Wz.support → v = Sum.inr L₁ := by
      intro v hvWu hvWz
      simp only [Wu, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.mem_cons, List.mem_nil_iff, or_false] at hvWu
      rcases hvWu with rfl | rfl | rfl | rfl
      · rfl
      · exact hdisj₀ (Sum.inl p₀) (hp₀_get ▸ W₀.getVert_mem_support 1) hvWz
      · exact hdisj₀ (Sum.inr M₀) (hM₀_get ▸ W₀.getVert_mem_support 2) hvWz
      · exact False.elim (hu_not_Wz hvWz)
    exact edist_inl_eq_six_of_walks Wu hWu_path (by simp [Wu]) Wz hWzp hWzl hdisj_u
  have hdot_u : c ⬝ᵥ weightedPointVec F P L 3 s u = c z₀ * altGeomSum F s 1 := by
    refine dotProduct_weightedPointVec_eq_single c u z₀ (k := 1) (by omega) hed_u_z₀
      fun w hw hne hwB ↦ ?_
    have h6 := hed_u_z w hw hne
    rw [mem_pointBall_iff, show (2 * ((3 : ℕ) : ℤ) - 2).toNat = 4 by decide, h6,
      Nat.cast_le] at hwB
    omega
  have hcmp := hdot_u.symm.trans
    ((dotProduct_weightedPointVec_eq (t := t) hc u z₀).trans (hdot_z z₀ hz₀))
  have hcz₀ : c z₀ ≠ 0 := Function.mem_support.mp hz₀
  have hcoeff := mul_left_cancel₀ hcz₀ hcmp
  simp only [altGeomSum_succ, altGeomSum_zero, mul_one] at hcoeff
  have hsq0 : (s : F) ^ 2 = 0 := by
    calc (s : F) ^ 2 = (1 - (s : F) * (1 - (s : F))) - (1 - (s : F)) := by ring
      _ = 0 := sub_eq_zero.mpr hcoeff.symm
  exact hs0 (by rw [sq] at hsq0; exact mul_self_eq_zero.mp hsq0)

/-- Exclusion of `d = m = 3` when `(s : F) = 0` and `s ≤ t`, proved by deriving `s = t` from the
distance-`4` ball variance identity and constructing the dual vector `𝔦_A + 𝔦_{S₂} - 𝔦_U`. -/
theorem contradict_m_eq_three_of_zero {F P L : Type*} [Field F] [Membership P L] {s t : ℕ}
    [hT : IsThickGeneralizedPolygon P L (2 * 3)] [HasPolygonOrder P L s t]
    (hst : s ≤ t) (hF : ∀ k : ℕ, 1 ≤ k → k ≤ 2 → altGeomSum F s k ≠ 0)
    (hs0 : (s : F) = 0) {c : P → F} (hc : c ∈ polygonCode F P L)
    (hT_card : c.support.ncard = s + 1) (htrace : IsDistTrace P L 3 3 c.support)
    (hX : IsXBlockingSet P L 3 c.support) : False := by
  classical
  let hW := hT.toIsWeakGeneralizedPolygon
  let _ := hT.toIsGeneralizedPolygon
  have : Finite P := finite_points_of_weak (P := P) (L := L) (n := 2 * 3) (s := s) (t := t)
  have : Finite L := finite_lines_of_weak (P := P) (L := L) (n := 2 * 3) (s := s) (t := t)
  cases nonempty_fintype P
  cases nonempty_fintype L
  have hs2 : 2 ≤ s :=
    HasPolygonOrder.two_le_left (P := P) (L := L) (n := 2 * 3) (s := s) (t := t)
  obtain ⟨_, hall_eq⟩ := eq_of_isDistTrace_three hst hT_card htrace hX
  obtain ⟨z₀, L₁, L₂, hz₀, hopp, hsup_eq⟩ := distTrace_three_witness_lines htrace
  have hF2 : altGeomSum F s 2 ≠ 0 := hF 2 (by decide) (by decide)
  have hed6 : ∀ z₁ ∈ c.support, ∀ z₂ ∈ c.support, z₁ ≠ z₂ →
      (leviGraph P L).edist (Sum.inl z₁) (Sum.inl z₂) = (6 : ℕ) := fun z₁ h1 z₂ h2 hne ↦
    edist_eq_six_of_mem_distTrace_three hopp hsup_eq h1 h2 hne
  have hdot_z : ∀ z ∈ c.support,
      c ⬝ᵥ weightedPointVec F P L 3 s z = c z * altGeomSum F s 2 := fun z hz ↦ by
    refine dotProduct_weightedPointVec_eq_single c z z (k := 0) (by omega) (by simp)
      fun w hw hne hwB ↦ ?_
    have h6 := hed6 z hz w hw hne.symm
    rw [mem_pointBall_iff, show (2 * ((3 : ℕ) : ℤ) - 2).toNat = 4 by decide, h6,
      Nat.cast_le] at hwB
    omega
  have hconst : ∀ z ∈ c.support, c z = c z₀ := fun z hz ↦ by
    have heq := (hdot_z z hz).symm.trans
      ((dotProduct_weightedPointVec_eq (t := t) hc z z₀).trans (hdot_z z₀ hz₀))
    exact mul_right_cancel₀ hF2 heq
  have hcz₀ : c z₀ ≠ 0 := Function.mem_support.mp hz₀
  let A : Set P := c.support
  let B : P → Set P := fun p ↦ pointBall P L 4 (Sum.inl p)
  have hB_symm : ∀ p z : P, z ∈ B p ↔ p ∈ B z := fun p z ↦ by
    simp [B, mem_pointBall_iff, SimpleGraph.edist_comm]
  let S₂ : Set P := {p : P | ∃ z ∈ A, (leviGraph P L).edist (Sum.inl z) (Sum.inl p) = (2 : ℕ)}
  let U : Set P := {p : P | ∀ z ∈ A, p ∈ B z}
  have hU_iff : ∀ p : P, p ∈ U ↔ (A ∩ B p).ncard = s + 1 := fun p ↦ by
    constructor
    · intro hp
      have heq : A ∩ B p = A := Set.inter_eq_left.mpr fun z hz ↦ (hB_symm p z).mpr (hp z hz)
      rw [heq, hT_card]
    · intro hcard z hz
      have heq := Set.eq_of_subset_of_ncard_le (Set.inter_subset_left : A ∩ B p ⊆ A)
        (by rw [hcard, hT_card]) (Set.toFinite _)
      exact (hB_symm p z).mp (heq.symm ▸ hz).2
  have hAS₂_disj : Disjoint A S₂ := Set.disjoint_left.mpr fun p hpA ⟨z, hzA, hed⟩ ↦ by
    by_cases hzp : z = p
    · subst hzp; simp at hed
    · have h6 := hed6 z hzA p hpA hzp
      rw [h6] at hed
      have := Nat.cast_injective hed
      omega
  have hAU_disj : Disjoint A U := Set.disjoint_left.mpr fun p hpA hpU ↦ by
    have hpos : 0 < (A \ {p}).ncard := by
      rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hpA), Set.ncard_singleton, hT_card]
      omega
    obtain ⟨z, hzA, hzp⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
    have h6 := hed6 z hzA p hpA hzp
    have h4 := (mem_pointBall_iff.mp (hpU z hzA)).2
    rw [show (4 : ℤ).toNat = 4 by decide, h6, Nat.cast_le] at h4
    omega
  let u : P → F := setIndicator F A + setIndicator F S₂ - setIndicator F U
  have hdot_set : ∀ (l : L) (S : Set P), lineIndicator F P l ⬝ᵥ setIndicator F S =
      (({p : P | p ∈ l} ∩ S).ncard : F) := fun l S ↦ by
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
  have hu_dual : u ∈ Submodule.euclideanDual (polygonCode F P L) := by
    rw [mem_euclideanDual_polygonCode_iff]
    intro l
    rw [dotProduct_sub, dotProduct_add, hdot_set l A, hdot_set l S₂, hdot_set l U]
    by_cases hlA : ({p : P | p ∈ l} ∩ A).Nonempty
    · obtain ⟨z, hzl, hzA⟩ := hlA
      have hA_eq : {p : P | p ∈ l} ∩ A = {z} := by
        ext p
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        refine ⟨fun ⟨hpl, hpA⟩ ↦ ?_, fun h ↦ h ▸ ⟨hzl, hzA⟩⟩
        by_contra hne
        have h2 := edist_eq_two_of_mem_line_ne (m := 3) hpl hzl hne
        have h6 := hed6 p hpA z hzA hne
        rw [h2] at h6
        have := Nat.cast_injective h6
        omega
      have hS₂_eq : {p : P | p ∈ l} ∩ S₂ = {p : P | p ∈ l} \ {z} := by
        ext p
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hpl, hpS⟩
          exact ⟨hpl, fun hpz ↦ Set.disjoint_left.mp hAS₂_disj (hpz ▸ hzA) hpS⟩
        · rintro ⟨hpl, hpz⟩
          exact ⟨hpl, z, hzA, edist_eq_two_of_mem_line_ne (m := 3) hzl hpl (Ne.symm hpz)⟩
      have hS₂_card : ({p : P | p ∈ l} ∩ S₂).ncard = s := by
        rw [hS₂_eq, Set.ncard_sdiff (Set.singleton_subset_iff.mpr hzl), Set.ncard_singleton,
          HasPolygonOrder.ncard_pointsOn (s := s) (t := t) l, Nat.add_sub_cancel]
      have hposA : 0 < (A \ {z}).ncard := by
        rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hzA), Set.ncard_singleton, hT_card]
        omega
      obtain ⟨z', hz'A, hz'z⟩ := (Set.ncard_pos (Set.toFinite _)).mp hposA
      have hl5 : (leviGraph P L).edist (Sum.inl z') (Sum.inr l) = (2 * 3 - 1 : ℕ) :=
        edist_point_line_five_of_edist_six (hed6 z hzA z' hz'A (Ne.symm hz'z)) hzl
      obtain ⟨w, ⟨hwl, hw4, hw_other⟩, _⟩ :=
        existsUnique_point_edist_even_of_line (m := 3) (d := 3) (by decide) le_rfl hl5
      have hw_ne_z : w ≠ z := fun heq ↦ by
        have h6 := hed6 z' hz'A z hzA hz'z
        rw [← heq, hw4] at h6
        have := Nat.cast_injective h6
        omega
      have hw_mem_U : w ∈ U := by
        refine (hU_iff w).mpr ?_
        have hzw_ball : z ∈ B w := mem_pointBall_iff.mpr ⟨by decide, by
          simpa using (edist_eq_two_of_mem_line_ne (m := 3) hwl hzl hw_ne_z).le.trans
            (by decide : ((2 : ℕ) : ℕ∞) ≤ (4 : ℕ))⟩
        have hz'w_ball : z' ∈ B w := mem_pointBall_iff.mpr ⟨by decide, by
          simpa [SimpleGraph.edist_comm] using hw4.le⟩
        have hsub2 : ({z, z'} : Set P) ⊆ A ∩ B w :=
          Set.pair_subset ⟨hzA, hzw_ball⟩ ⟨hz'A, hz'w_ball⟩
        have hge2 : 2 ≤ (A ∩ B w).ncard := by
          have := Set.ncard_le_ncard hsub2 (Set.toFinite _)
          rwa [Set.ncard_pair (Ne.symm hz'z)] at this
        rcases hall_eq w with h1 | hs1
        · dsimp only [A, B] at hge2; omega
        · exact hs1
      have hU_eq : {p : P | p ∈ l} ∩ U = {w} := by
        ext p
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        refine ⟨fun ⟨hpl, hpU⟩ ↦ ?_, fun h ↦ h ▸ ⟨hwl, hw_mem_U⟩⟩
        by_contra hpw
        have h6 := hw_other p hpl hpw
        have h4 := (mem_pointBall_iff.mp (hpU z' hz'A)).2
        rw [show (4 : ℤ).toNat = 4 by decide, h6, Nat.cast_le] at h4
        omega
      rw [hA_eq, Set.ncard_singleton, hS₂_card, hU_eq, Set.ncard_singleton]
      simp [hs0]
    · have hz_not_mem : ∀ z ∈ A, z ∉ l := fun z hzA hzl ↦ hlA ⟨z, hzl, hzA⟩
      have hA_card : ({p : P | p ∈ l} ∩ A).ncard = 0 := by
        rw [Set.not_nonempty_iff_eq_empty.mp hlA, Set.ncard_empty]
      have hz_dist_cases : ∀ z ∈ A,
          (leviGraph P L).edist (Sum.inl z) (Sum.inr l) = (3 : ℕ) ∨
          (leviGraph P L).edist (Sum.inl z) (Sum.inr l) = (5 : ℕ) := fun z hzA ↦ by
        obtain ⟨d, hd1, hdm, hed⟩ := exists_edist_point_line_odd (m := 3) z l
        rcases (by omega : d = 1 ∨ d = 2 ∨ d = 3) with rfl | rfl | rfl
        · rw [show 2 * 1 - 1 = 1 by rfl, Nat.cast_one,
            SimpleGraph.edist_eq_one_iff_adj] at hed
          exact False.elim (hz_not_mem z hzA (leviGraph_adj_inl_inr.mp hed))
        · exact Or.inl hed
        · exact Or.inr hed
      let K₂ : Set P := {z ∈ A | (leviGraph P L).edist (Sum.inl z) (Sum.inr l) = (3 : ℕ)}
      have huniq_z_of_two : ∀ {p : P} {z₁ z₂ : P}, z₁ ∈ A → z₂ ∈ A →
          (leviGraph P L).edist (Sum.inl z₁) (Sum.inl p) = (2 : ℕ) →
          (leviGraph P L).edist (Sum.inl z₂) (Sum.inl p) = (2 : ℕ) → z₁ = z₂ := by
        intro p z₁ z₂ hz₁ hz₂ hed₁ hed₂
        by_contra hne
        have htri := (leviGraph P L).edist_triangle (u := Sum.inl z₁) (v := Sum.inl p)
          (w := Sum.inl z₂)
        rw [hed6 z₁ hz₁ z₂ hz₂ hne, hed₁, (leviGraph P L).edist_comm (u := Sum.inl p),
          hed₂] at htri
        norm_cast at htri
      let eK : ↥({p : P | p ∈ l} ∩ S₂) ≃ ↥K₂ :=
        { toFun := fun ⟨p, hpl, hpS⟩ ↦ by
            let z := Classical.choose hpS
            have hz_spec := Classical.choose_spec hpS
            have hz3 : (leviGraph P L).edist (Sum.inl z) (Sum.inr l) = (3 : ℕ) := by
              have hle : (leviGraph P L).edist (Sum.inl z) (Sum.inr l) ≤ (3 : ℕ) :=
                ((leviGraph P L).edist_triangle (v := Sum.inl p)).trans <| by
                  have hpl' : p ∈ l := hpl
                  rw [hz_spec.2,
                    SimpleGraph.edist_eq_one_iff_adj.mpr (leviGraph_adj_inl_inr.mpr hpl')]
                  norm_num
              rcases hz_dist_cases z hz_spec.1 with h3 | h5
              · exact h3
              · rw [h5, Nat.cast_le] at hle; omega
            exact ⟨z, hz_spec.1, hz3⟩
          invFun := fun ⟨z, hzA, hz3⟩ ↦ by
            let hw := existsUnique_point_edist_even_of_line (m := 3) (d := 2) (by decide)
              (by decide) hz3
            let p := Classical.choose hw
            have hp_spec := (Classical.choose_spec hw).1
            have hp2 : (leviGraph P L).edist (Sum.inl z) (Sum.inl p) = (2 : ℕ) := by
              simpa [p] using hp_spec.2.1
            exact ⟨p, hp_spec.1, z, hzA, hp2⟩
          left_inv := fun ⟨p, hpl, hpS⟩ ↦ by
            let z := Classical.choose hpS
            have hz_spec := Classical.choose_spec hpS
            have hz3 : (leviGraph P L).edist (Sum.inl z) (Sum.inr l) = (3 : ℕ) := by
              have hle : (leviGraph P L).edist (Sum.inl z) (Sum.inr l) ≤ (3 : ℕ) :=
                ((leviGraph P L).edist_triangle (v := Sum.inl p)).trans <| by
                  have hpl' : p ∈ l := hpl
                  rw [hz_spec.2,
                    SimpleGraph.edist_eq_one_iff_adj.mpr (leviGraph_adj_inl_inr.mpr hpl')]
                  norm_num
              rcases hz_dist_cases z hz_spec.1 with h3 | h5
              · exact h3
              · rw [h5, Nat.cast_le] at hle; omega
            let hw := existsUnique_point_edist_even_of_line (m := 3) (d := 2) (by decide)
              (by decide) hz3
            let p' := Classical.choose hw
            have hp'_other := (Classical.choose_spec hw).1.2.2
            apply Subtype.ext
            dsimp only
            change p' = p
            by_contra hne
            have h4 := hp'_other p hpl (Ne.symm hne)
            rw [hz_spec.2] at h4
            have := Nat.cast_injective h4
            omega
          right_inv := fun ⟨z, hzA, hz3⟩ ↦ by
            let hw := existsUnique_point_edist_even_of_line (m := 3) (d := 2) (by decide)
              (by decide) hz3
            let p := Classical.choose hw
            have hp_spec := (Classical.choose_spec hw).1
            have hp2 : (leviGraph P L).edist (Sum.inl z) (Sum.inl p) = (2 : ℕ) := by
              simpa [p] using hp_spec.2.1
            have hpS : p ∈ S₂ := ⟨z, hzA, hp2⟩
            let z' := Classical.choose hpS
            have hz'_spec := Classical.choose_spec hpS
            apply Subtype.ext
            exact huniq_z_of_two hz'_spec.1 hzA hz'_spec.2 hp2 }
      have hS₂_eq_K₂ : ({p : P | p ∈ l} ∩ S₂).ncard = K₂.ncard := by
        rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
        exact Nat.card_congr eK
      let Lf : Finset P := ({p : P | p ∈ l} : Set P).toFinset
      let Af : Finset P := A.toFinset
      have hLf_card : Lf.card = s + 1 := by
        rw [← Set.ncard_coe_finset, Set.coe_toFinset,
          HasPolygonOrder.ncard_pointsOn (s := s) (t := t) l]
      have hAf_card : Af.card = s + 1 := by
        rw [← Set.ncard_coe_finset, Set.coe_toFinset, hT_card]
      have hrow_A : ∀ z ∈ Af,
          (∑ p ∈ Lf, if p ∈ B z then (1 : ℕ) else 0) =
            1 + if z ∈ K₂ then s else 0 := fun z hz ↦ by
        have hzA : z ∈ A := Set.mem_toFinset.mp hz
        have hsum_card : (∑ p ∈ Lf, if p ∈ B z then (1 : ℕ) else 0) =
            ({p : P | p ∈ l} ∩ B z).ncard := by
          have hcoe : ↑(Lf.filter (· ∈ B z)) = {p : P | p ∈ l} ∩ B z := by
            ext p; simp [Lf]
          rw [← hcoe, Set.ncard_coe_finset, Finset.card_filter]
        rw [hsum_card]
        rcases hz_dist_cases z hzA with h3 | h5
        · have hzK : z ∈ K₂ := ⟨hzA, h3⟩
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hzK h]
          obtain ⟨w, ⟨hwl, hw2, hw_other⟩, _⟩ :=
            existsUnique_point_edist_even_of_line (m := 3) (d := 2) (by decide) (by decide) h3
          have heq : {p : P | p ∈ l} ∩ B z = {p : P | p ∈ l} := by
            refine Set.inter_eq_left.mpr fun p hpl ↦ mem_pointBall_iff.mpr ⟨by decide, ?_⟩
            by_cases hpw : p = w
            · rw [hpw, show (4 : ℤ).toNat = 4 by decide]
              exact hw2.le.trans (by norm_num)
            · rw [hw_other p hpl hpw, show (4 : ℤ).toNat = 4 by decide]
          rw [heq, HasPolygonOrder.ncard_pointsOn (s := s) (t := t) l]
          omega
        · have hzK : z ∉ K₂ := fun h ↦ by
            have := Nat.cast_injective (h.2.symm.trans h5); omega
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hzK]
          obtain ⟨w, ⟨hwl, hw4, hw_other⟩, _⟩ :=
            existsUnique_point_edist_even_of_line (m := 3) (d := 3) (by decide) le_rfl h5
          have heq : {p : P | p ∈ l} ∩ B z = {w} := by
            ext p
            simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, B,
              mem_pointBall_iff]
            constructor
            · rintro ⟨hpl, -, hle⟩
              by_contra hpw
              rw [hw_other p hpl hpw, show (4 : ℤ).toNat = 4 by decide, Nat.cast_le] at hle
              omega
            · rintro rfl
              exact ⟨hwl, by decide, by simpa using hw4.le⟩
          rw [heq, Set.ncard_singleton]
      have hcol_L : ∀ p ∈ Lf,
          (∑ z ∈ Af, if p ∈ B z then (1 : ℕ) else 0) =
            1 + if p ∈ U then s else 0 := fun p _ ↦ by
        have hsum_card : (∑ z ∈ Af, if p ∈ B z then (1 : ℕ) else 0) = (A ∩ B p).ncard := by
          have hcoe : ↑(Af.filter (· ∈ B p)) = A ∩ B p := by
            ext z; simp [Af, hB_symm p z]
          rw [← hcoe, Set.ncard_coe_finset, Finset.card_filter]
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          simp [hB_symm p z]
        rw [hsum_card]
        by_cases hpU : p ∈ U
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hpU h, (hU_iff p).mp hpU]
          omega
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpU]
          have hne : (A ∩ B p).ncard ≠ s + 1 := fun hc ↦ hpU ((hU_iff p).mpr hc)
          rw [(hall_eq p).resolve_right hne, add_zero]
      have hcomm :
          (∑ z ∈ Af, ∑ p ∈ Lf, if p ∈ B z then (1 : ℕ) else 0) =
            ∑ p ∈ Lf, ∑ z ∈ Af, if p ∈ B z then (1 : ℕ) else 0 := Finset.sum_comm
      rw [Finset.sum_congr rfl hrow_A, Finset.sum_congr rfl hcol_L,
        Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
        smul_eq_mul, smul_eq_mul, hAf_card, hLf_card] at hcomm
      have hsumK : (∑ z ∈ Af, if z ∈ K₂ then s else 0) = K₂.ncard * s := by
        have hfil : (∑ z ∈ Af, if z ∈ K₂ then s else 0) = ∑ _z ∈ Af.filter (· ∈ K₂), s :=
          (Finset.sum_filter (fun z : P ↦ z ∈ K₂) (fun _ ↦ s)).symm
        have hcoe : ↑(Af.filter (· ∈ K₂)) = K₂ := by
          ext z; simp only [Finset.mem_coe, Finset.mem_filter, Set.mem_toFinset, Af]
          exact ⟨fun h ↦ h.2, fun hz ↦ ⟨hz.1, hz⟩⟩
        rw [hfil, Finset.sum_const, smul_eq_mul, ← Set.ncard_coe_finset, hcoe]
      have hsumU : (∑ p ∈ Lf, if p ∈ U then s else 0) = ({p : P | p ∈ l} ∩ U).ncard * s := by
        have hfil : (∑ p ∈ Lf, if p ∈ U then s else 0) = ∑ _p ∈ Lf.filter (· ∈ U), s :=
          (Finset.sum_filter (fun p : P ↦ p ∈ U) (fun _ ↦ s)).symm
        have hcoe : ↑(Lf.filter (· ∈ U)) = {p : P | p ∈ l} ∩ U := by
          ext p; simp [Lf]
        rw [hfil, Finset.sum_const, smul_eq_mul, ← Set.ncard_coe_finset, hcoe]
      rw [hsumK, hsumU] at hcomm
      have hmul_eq : K₂.ncard * s = ({p : P | p ∈ l} ∩ U).ncard * s := by omega
      have hcard_eq : K₂.ncard = ({p : P | p ∈ l} ∩ U).ncard :=
        Nat.eq_of_mul_eq_mul_right (by omega : 0 < s) hmul_eq
      rw [hA_card, hS₂_eq_K₂, hcard_eq]
      simp
  have hcu0 : u ⬝ᵥ c = 0 := by
    rw [dotProduct_comm]
    exact (Submodule.mem_euclideanDual.mp hu_dual) c hc
  have hcu_val : u ⬝ᵥ c = ((s + 1 : ℕ) : F) * c z₀ := by
    rw [dotProduct, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun z : P ↦ z ∈ A)]
    have hzero : ∑ i ∈ Finset.univ.filter (fun z : P ↦ ¬ z ∈ A), u i * c i = 0 :=
      Finset.sum_eq_zero fun z hz ↦ by
        rw [Function.notMem_support.mp (Finset.mem_filter.mp hz).2, mul_zero]
    have hfil : Finset.univ.filter (fun z : P ↦ z ∈ A) = A.toFinset := by
      ext z; simp
    rw [hzero, add_zero, hfil]
    have hterm : ∀ z ∈ A.toFinset, u z * c z = c z₀ := fun z hz ↦ by
      have hzA : z ∈ A := Set.mem_toFinset.mp hz
      have hz_notS₂ : z ∉ S₂ := fun hS ↦ Set.disjoint_left.mp hAS₂_disj hzA hS
      have hz_notU : z ∉ U := fun hU ↦ Set.disjoint_left.mp hAU_disj hzA hU
      simp [u, setIndicator_apply_of_mem hzA, setIndicator_apply_of_notMem hz_notS₂,
        setIndicator_apply_of_notMem hz_notU, hconst z hzA]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, ← Set.ncard_coe_finset,
      Set.coe_toFinset, hT_card]
  rw [hcu_val, Nat.cast_add, Nat.cast_one, hs0, zero_add, one_mul] at hcu0
  exact hcz₀ hcu0

/-- Unconditional exclusion of `d = m = 3` under the exact hypotheses of Theorem `\label{main}`,
covering both `(s : F) = 0` and `(s : F) ≠ 0`. -/
theorem contradict_m_eq_three_uncond {F P L : Type*} [Field F] [Membership P L] {s t : ℕ}
    [IsThickGeneralizedPolygon P L (2 * 3)] [HasPolygonOrder P L s t]
    (hst : s ≤ t) (hF : ∀ k : ℕ, 1 ≤ k → k ≤ 2 → altGeomSum F s k ≠ 0)
    {c : P → F} (hc : c ∈ polygonCode F P L) (hT_card : c.support.ncard = s + 1)
    (htrace : IsDistTrace P L 3 3 c.support) (hX : IsXBlockingSet P L 3 c.support) : False := by
  by_cases hs0 : (s : F) = 0
  · exact contradict_m_eq_three_of_zero hst hF hs0 hc hT_card htrace hX
  · exact contradict_m_eq_three_of_ne_zero (t := t) hF hs0 hc htrace

end MainHexagonExclusion

end Papers.arxiv_2511_07697
