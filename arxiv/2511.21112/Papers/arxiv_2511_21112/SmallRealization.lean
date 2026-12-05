module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swathi Shetty, Sayinath Udupa N. V., B. R.
   Rakshith, "On Coalition Graphs and Coalition Count of Graphs", arXiv:2511.21112 (v1),
   https://arxiv.org/abs/2511.21112. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Join
public import Papers.arxiv_2511_21112.CoalitionGraph
public import Papers.arxiv_2511_21112.Defs
public import TauCeti.Combinatorics.SimpleGraph.Sum

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Sharp Small-Order Coalition Graph Realizations (Section 2)

This module formalizes the remaining sharp small-order coalition graph realizations and order-size
analyses from Section 2 (`Coalition graphs`) of Swathi Shetty, Sayinath Udupa N. V., and B. R.
Rakshith, *On Coalition Graphs and Coalition Count of Graphs* (`arXiv:2511.21112v1`), proved in
standard Lean axioms on canonical Mathlib `SimpleGraph` and `Finpartition` carriers.

## Main declarations

- **Odd-clique-plus-isolates impossibility at order `<= n + t + 1` (including `t != 0`)**:
  `Papers.arxiv_2511_21112.not_exists_card_le_odd_add_one_coalitionGraph_iso`,
  `Papers.arxiv_2511_21112.not_exists_card_five_coalitionGraph_iso_top_three_sum_bot_one`.
- **Sharp odd-clique-plus-isolates realization at order `n + t + 2`**:
  `Papers.arxiv_2511_21112.oddCliqueIsolatesGraph`,
  `Papers.arxiv_2511_21112.oddCliqueIsolatesGraph_def`,
  `Papers.arxiv_2511_21112.oddCliqueIsolatesPartition`,
  `Papers.arxiv_2511_21112.isCoalitionPartition_oddCliqueIsolatesPartition`,
  `Papers.arxiv_2511_21112.oddCliqueIsolatesGraphCoalitionGraphIso`,
  `Papers.arxiv_2511_21112.card_oddCliqueIsolatesGraph_verts`,
  `Papers.arxiv_2511_21112.card_edgeFinset_oddCliqueIsolatesGraph`.
- **Diamond-graph base-matching obstruction (`G = K_4 - e`)**:
  `Papers.arxiv_2511_21112.diamondBadMatchingH`,
  `Papers.arxiv_2511_21112.diamondBadMatchingPartition`,
  `Papers.arxiv_2511_21112.isDominatingSet_zero_four_diamondBadMatchingH`,
  `Papers.arxiv_2511_21112.not_isCoalitionPartition_diamondBadMatching`.
- **Sharp realization for non-complete `G'` (Case 2)**:
  `Papers.arxiv_2511_21112.Case2Vert`,
  `Papers.arxiv_2511_21112.case2Graph`,
  `Papers.arxiv_2511_21112.case2Partition`,
  `Papers.arxiv_2511_21112.isCoalitionPartition_case2Partition`,
  `Papers.arxiv_2511_21112.case2CoalitionGraphIso`,
  `Papers.arxiv_2511_21112.card_case2Vert`,
  `Papers.arxiv_2511_21112.card_case2Vert_filter`,
  `Papers.arxiv_2511_21112.ncard_edgeSet_case2Graph`,
  `Papers.arxiv_2511_21112.card_edgeFinset_case2Graph`.

## Source correspondence

Corresponds to Section 2 (`Coalition graphs`, lines 160--180) of `arXiv:2511.21112v1`:
- Case 1 odd-`n` impossibility (`lines 165, 177`):
  `not_exists_card_le_odd_add_one_coalitionGraph_iso` and
  `not_exists_card_five_coalitionGraph_iso_top_three_sum_bot_one`.
- Sharp Case 1 odd-`n` realization at order `n + t + 2`:
  `oddCliqueIsolatesGraph`, `oddCliqueIsolatesPartition`,
  `isCoalitionPartition_oddCliqueIsolatesPartition`, `oddCliqueIsolatesGraphCoalitionGraphIso`,
  `card_oddCliqueIsolatesGraph_verts`, and `card_edgeFinset_oddCliqueIsolatesGraph`.
- Case 2 realization (`lines 166--171, 178`):
  `diamondBadMatchingH` / `not_isCoalitionPartition_diamondBadMatching` (illustrating why the base
  matching and owner assignment must be coordinated when `G'` has one non-edge), and the
  coordinated realization `case2Graph`, `case2Partition`, `isCoalitionPartition_case2Partition`,
  `case2CoalitionGraphIso`, `card_case2Vert`, and `card_edgeFinset_case2Graph`.
-/

public section

universe u

namespace Papers.arxiv_2511_21112

/-! ### 1. Odd-Clique-Plus-Isolates Impossibility at Order at Most `n + t + 1` -/

section OddCliqueImpossibility

private lemma false_of_forall_degree_compl_eq_one {α : Type*} [Fintype α] [DecidableEq α]
    (K : SimpleGraph α) [DecidableRel K.Adj] (hodd : Fintype.card α % 2 = 1)
    (hdeg : ∀ x : α, Kᶜ.degree x = 1) : False := by
  classical
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (G := Kᶜ)
  simp_rw [hdeg, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hsum; omega

private lemma degree_compl_eq_one_of_pair_dom {α : Type*} [Fintype α] [DecidableEq α]
    (K : SimpleGraph α) [DecidableRel K.Adj]
    (hmiss : ∀ x : α, ∃ y : α, y ≠ x ∧ ¬ K.Adj x y)
    (hpair : ∀ y z : α, y ≠ z → K.IsDominatingSet ({y, z} : Set α)) (x : α) : Kᶜ.degree x = 1 := by
  classical
  have hge : 1 ≤ Kᶜ.degree x := by
    obtain ⟨y, hyx, hnadj⟩ := hmiss x
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨y, (SimpleGraph.mem_neighborFinset Kᶜ x y).mpr ⟨hyx.symm, hnadj⟩⟩
  have hle : Kᶜ.degree x ≤ 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_le_one.mpr fun y hy z hz ↦ ?_; by_contra hyz
    have hy' := (SimpleGraph.mem_neighborFinset Kᶜ x y).mp hy
    have hz' := (SimpleGraph.mem_neighborFinset Kᶜ x z).mp hz
    have hx_not : x ∉ ({y, z} : Set α) := by simp [hy'.1, hz'.1]
    obtain ⟨w, hw, hadj⟩ := (SimpleGraph.isDominatingSet_iff K {y, z}).mp (hpair y z hyz) x hx_not
    rcases hw with rfl | rfl <;> [exact hy'.2 hadj; exact hz'.2 hadj]
  omega

private lemma fin_succ_ne_self {m : ℕ} (hm : 2 ≤ m) (i : Fin m) :
    i ≠ if h : i.1 + 1 < m then ⟨i.1 + 1, h⟩ else ⟨0, by omega⟩ := by
  have hi := i.2
  split_ifs with hlt <;> intro h <;> have hv := congrArg Fin.val h <;> dsimp at hv <;> omega

/-- No graph `H` on `W` with `Fintype.card W <= (2 * k + 3) + t + 1` admits a coalition partition
whose coalition graph is isomorphic to `K_{2k + 3} ∪ t K_1`. -/
theorem not_exists_card_le_odd_add_one_coalitionGraph_iso {W : Type*} [Fintype W]
    [DecidableEq W] (k t : ℕ) (hW : Fintype.card W ≤ (2 * k + 3) + t + 1) :
    ¬ ∃ (H : SimpleGraph W) (π : Finpartition (Finset.univ : Finset W)),
        H.IsCoalitionPartition π ∧
          Nonempty (H.coalitionGraph π ≃g
            (⊤ : SimpleGraph (Fin (2 * k + 3))) ⊕g (⊥ : SimpleGraph (Fin t))) := by
  classical
  rintro ⟨H, π, hπ, ⟨e⟩⟩
  let n := 2 * k + 3
  let P : Fin n → π.parts := fun i ↦ e.symm (.inl i)
  let Q : Fin t → π.parts := fun j ↦ e.symm (.inr j)
  have hQ_dom : ∀ j : Fin t, H.IsDominatingSet ((Q j).1 : Set W) := fun j ↦ by
    by_contra hndom
    obtain ⟨B, hB, hcoal⟩ := ((H.isCoalitionPartition_iff π).mp hπ).1 (Q j).1 (Q j).2 hndom
    have hadj := e.map_adj_iff.mpr ((H.coalitionGraph_adj_iff π (Q j) ⟨B, hB⟩).mpr hcoal)
    rw [e.apply_symm_apply (.inr j)] at hadj
    cases hB_img : e ⟨B, hB⟩ <;> rw [hB_img] at hadj <;> simp at hadj
  have hQ_card : ∀ j : Fin t, (Q j).1.card = 1 :=
    fun j ↦ ((H.isCoalitionPartition_iff π).mp hπ).2 (Q j).1 (Q j).2 (hQ_dom j)
  let w : Fin t → W := fun j ↦ (Finset.card_eq_one.mp (hQ_card j)).choose
  have hw_eq : ∀ j : Fin t, (Q j).1 = {w j} :=
    fun j ↦ (Finset.card_eq_one.mp (hQ_card j)).choose_spec
  have hw_inj : Function.Injective w := fun j₁ j₂ hj ↦ Sum.inr.inj <|
    e.symm.injective (Subtype.ext (by rw [hw_eq j₁, hw_eq j₂, hj]))
  have hw_univ : ∀ j : Fin t, H.IsUniversal (w j) := fun j ↦ by
    rw [← isDominatingSet_singleton_iff_isUniversal, ← Finset.coe_singleton, ← hw_eq j]
    exact hQ_dom j
  let U : Finset W := Finset.univ.image w
  have hU_card : U.card = t := by simpa [U] using Finset.card_image_of_injective Finset.univ hw_inj
  have hU_univ : ∀ x ∈ U, H.IsUniversal x := fun x hx ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx; exact hw_univ j
  have hP_disj_U : ∀ i : Fin n, Disjoint (P i).1 U := fun i ↦
    Finset.disjoint_right.mpr fun x hxU hxP ↦ by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxU
      have hne : (P i).1 ≠ (Q j).1 := fun h ↦ by
        have := e.symm.injective (Subtype.ext h); simp at this
      exact Finset.disjoint_left.mp (π.disjoint (P i).2 (Q j).2 hne) hxP
        (by rw [hw_eq j]; exact Finset.mem_singleton_self _)
  have hP_coal : ∀ {i₁ i₂ : Fin n}, i₁ ≠ i₂ →
      H.IsCoalition ((P i₁).1 : Set W) ((P i₂).1 : Set W) := fun {i₁ i₂} hne ↦ by
    rw [← H.coalitionGraph_adj_iff π (P i₁) (P i₂)]
    exact e.symm.map_adj_iff.mpr (by simp [hne])
  have hP_nondom : ∀ i : Fin n, ¬ H.IsDominatingSet ((P i).1 : Set W) := fun i ↦
    (hP_coal (fin_succ_ne_self (by dsimp [n]; omega) i)).not_isDominatingSet_left
  let W' := {x : W // x ∉ U}
  let B : Fin n → Finset W' := fun i ↦ Finset.univ.filter fun x : W' ↦ x.1 ∈ (P i).1
  have hB_mem : ∀ (i : Fin n) (x : W'), x ∈ B i ↔ x.1 ∈ (P i).1 := fun i x ↦ by simp [B]
  have hB_nonempty : ∀ i : Fin n, (B i).Nonempty := fun i ↦ by
    obtain ⟨x, hx⟩ := π.nonempty_of_mem_parts (P i).2
    have hxU : x ∉ U := Finset.disjoint_left.mp (hP_disj_U i) hx
    exact ⟨⟨x, hxU⟩, (hB_mem i ⟨x, hxU⟩).mpr hx⟩
  have hB_disj : ∀ {i₁ i₂ : Fin n}, i₁ ≠ i₂ → Disjoint (B i₁) (B i₂) := fun {i₁ i₂} hne ↦
    Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ Finset.disjoint_left.mp (π.disjoint (P i₁).2
      (P i₂).2 (fun h ↦ hne (Sum.inl.inj (e.symm.injective (Subtype.ext h)))))
      ((hB_mem i₁ x).mp hx₁) ((hB_mem i₂ x).mp hx₂)
  have hB_cover : ∀ x : W', ∃ i : Fin n, x ∈ B i := fun x ↦ by
    let A : π.parts := ⟨π.part x.1, π.part_mem.mpr (Finset.mem_univ x.1)⟩
    cases hA : e A with
    | inl i => exact ⟨i, (hB_mem i x).mpr
        ((by rw [← e.symm_apply_apply A, hA] : A = P i) ▸ π.mem_part (Finset.mem_univ x.1))⟩
    | inr j =>
      have hxA : x.1 ∈ A.1 := π.mem_part (Finset.mem_univ x.1)
      rw [(by rw [← e.symm_apply_apply A, hA] : A = Q j), hw_eq j, Finset.mem_singleton] at hxA
      exact absurd (hxA ▸ Finset.mem_image_of_mem w (Finset.mem_univ j)) x.2
  have hW'_sum : Fintype.card W' = ∑ i : Fin n, (B i).card := by
    have huniv : (Finset.univ : Finset W') = Finset.univ.biUnion B := by
      ext x; simp only [Finset.mem_univ, Finset.mem_biUnion, true_and, true_iff]; exact hB_cover x
    rw [← Finset.card_univ, huniv, Finset.card_biUnion fun i₁ _ i₂ _ h ↦ hB_disj h]
  have hW'_add : Fintype.card W' + t = Fintype.card W := by
    have hc : Fintype.card W' = (Finset.univ \ U).card := by
      rw [Fintype.card_subtype]; congr 1; ext x; simp
    rw [hc, ← hU_card, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U), Finset.card_univ]
  have hW'_ge : n ≤ Fintype.card W' := by
    rw [hW'_sum]; calc n = ∑ _ : Fin n, 1 := by simp [n]
      _ ≤ ∑ i : Fin n, (B i).card :=
          Finset.sum_le_sum fun i _ ↦ Finset.card_pos.mpr (hB_nonempty i)
  have hW'_le : Fintype.card W' ≤ n + 1 := by omega
  let H' : SimpleGraph W' := H.induce {x : W | x ∉ U}
  have hB_nondom : ∀ i : Fin n, ¬ H'.IsDominatingSet (B i : Set W') := fun i hdom ↦ by
    apply hP_nondom i; rw [SimpleGraph.isDominatingSet_iff]; intro x hx
    obtain ⟨s₀, hs₀⟩ := hB_nonempty i
    by_cases hxU : x ∈ U
    · exact ⟨s₀.1, (hB_mem i s₀).mp hs₀, hU_univ x hxU (fun h ↦ s₀.2 (h ▸ hxU))⟩
    · have hxB : (⟨x, hxU⟩ : W') ∉ (B i : Set W') := by simpa [hB_mem i ⟨x, hxU⟩] using hx
      obtain ⟨y, hyB, hadj⟩ :=
        (SimpleGraph.isDominatingSet_iff H' (B i : Set W')).mp hdom ⟨x, hxU⟩ hxB
      exact ⟨y.1, (hB_mem i y).mp hyB, hadj⟩
  have hB_pair_dom : ∀ {i₁ i₂ : Fin n}, i₁ ≠ i₂ →
      H'.IsDominatingSet ((B i₁ : Set W') ∪ (B i₂ : Set W')) := fun {i₁ i₂} hne ↦ by
    rw [SimpleGraph.isDominatingSet_iff]; intro x hx
    have hxP : x.1 ∉ ((P i₁).1 : Set W) ∪ ((P i₂).1 : Set W) := by
      rintro (h₁ | h₂) <;> [exact hx (Or.inl ((hB_mem i₁ x).mpr h₁));
        exact hx (Or.inr ((hB_mem i₂ x).mpr h₂))]
    obtain ⟨y, hyP, hadj⟩ := (SimpleGraph.isDominatingSet_iff H _).mp
      (hP_coal hne).isDominatingSet_union x.1 hxP
    rcases hyP with hy₁ | hy₂
    · have hyU : y ∉ U := Finset.disjoint_left.mp (hP_disj_U i₁) hy₁
      exact ⟨⟨y, hyU⟩, Or.inl ((hB_mem i₁ ⟨y, hyU⟩).mpr hy₁), hadj⟩
    · have hyU : y ∉ U := Finset.disjoint_left.mp (hP_disj_U i₂) hy₂
      exact ⟨⟨y, hyU⟩, Or.inr ((hB_mem i₂ ⟨y, hyU⟩).mpr hy₂), hadj⟩
  by_cases hcard_eq : Fintype.card W' = n
  · have hB_one : ∀ i : Fin n, (B i).card = 1 := fun i ↦ by
      have hge1 : ∀ j ∈ (Finset.univ : Finset (Fin n)), 1 ≤ (B j).card :=
        fun j _ ↦ Finset.card_pos.mpr (hB_nonempty j)
      have hsum1 : ∑ j ∈ (Finset.univ : Finset (Fin n)), (B j).card =
          ∑ _ ∈ (Finset.univ : Finset (Fin n)), 1 := by
        rw [← hW'_sum, hcard_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin]; simp
      exact ((Finset.sum_eq_sum_iff_of_le hge1).mp hsum1.symm i (Finset.mem_univ i)).symm
    have hsing_eq : ∀ x : W', ∃ i : Fin n, B i = {x} := fun x ↦ by
      obtain ⟨i, hi⟩ := hB_cover x; obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (hB_one i)
      exact ⟨i, (Finset.mem_singleton.mp (hz ▸ hi)) ▸ hz⟩
    have hmiss : ∀ x : W', ∃ y : W', y ≠ x ∧ ¬ H'.Adj x y := fun x ↦ by
      obtain ⟨i, hi⟩ := hsing_eq x; have hndom := hB_nondom i
      rw [hi, Finset.coe_singleton, SimpleGraph.isDominatingSet_iff] at hndom; push Not at hndom
      obtain ⟨y, hy, hnadj⟩ := hndom
      exact ⟨y, by simpa using hy, fun hxy ↦ hnadj x rfl hxy.symm⟩
    have hpair : ∀ y z : W', y ≠ z → H'.IsDominatingSet ({y, z} : Set W') := fun y z hyz ↦ by
      obtain ⟨iy, hiy⟩ := hsing_eq y; obtain ⟨iz, hiz⟩ := hsing_eq z
      have hne_idx : iy ≠ iz := fun h ↦ hyz
        (Finset.singleton_injective (hiy.symm.trans (h ▸ hiz)))
      have hdom := hB_pair_dom hne_idx
      simp only [hiy, hiz, Finset.coe_singleton] at hdom
      rw [Set.union_singleton, Set.pair_comm] at hdom; exact hdom
    exact false_of_forall_degree_compl_eq_one H' (by rw [hcard_eq]; dsimp [n]; omega)
      (degree_compl_eq_one_of_pair_dom H' hmiss hpair)
  · have hcard_succ : Fintype.card W' = n + 1 := by omega
    have hex2 : ∃ i₀ : Fin n, 2 ≤ (B i₀).card := by
      by_contra hall; push Not at hall
      have hsum_le : ∑ i : Fin n, (B i).card ≤ n :=
        (Finset.sum_le_sum fun i _ ↦ Nat.lt_succ_iff.mp (hall i)).trans (by simp [n])
      omega
    obtain ⟨i₀, hi₀⟩ := hex2
    have hcard_er : (Finset.univ.erase i₀ : Finset (Fin n)).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
    have hge_erase : n - 1 ≤ ∑ i ∈ Finset.univ.erase i₀, (B i).card := by
      calc n - 1 = ∑ _ ∈ Finset.univ.erase i₀, 1 := by
              rw [Finset.sum_const, hcard_er, smul_eq_mul, mul_one]
        _ ≤ ∑ i ∈ Finset.univ.erase i₀, (B i).card :=
              Finset.sum_le_sum fun i _ ↦ Finset.card_pos.mpr (hB_nonempty i)
    have hsplit :=
      Finset.add_sum_erase Finset.univ (fun i : Fin n ↦ (B i).card) (Finset.mem_univ i₀)
    have hi₀_eq2 : (B i₀).card = 2 := by omega
    have hB_one_ne : ∀ {i : Fin n}, i ≠ i₀ → (B i).card = 1 := fun {i} hi ↦ by
      have h1 : ∀ j ∈ Finset.univ.erase i₀, 1 ≤ (B j).card :=
        fun j _ ↦ Finset.card_pos.mpr (hB_nonempty j)
      have hsum_er : ∑ j ∈ Finset.univ.erase i₀, (B j).card =
          ∑ _ ∈ Finset.univ.erase i₀, 1 := by
        rw [Finset.sum_const, hcard_er, smul_eq_mul, mul_one]; omega
      exact ((Finset.sum_eq_sum_iff_of_le h1).mp hsum_er.symm i
        (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)).symm
    have hndom_i₀ := hB_nondom i₀
    rw [SimpleGraph.isDominatingSet_iff] at hndom_i₀; push Not at hndom_i₀
    obtain ⟨v₀, hv₀B, hv₀_nadj⟩ := hndom_i₀; obtain ⟨j₀, hj₀⟩ := hB_cover v₀
    have hj₀i₀ : j₀ ≠ i₀ := fun h ↦ hv₀B (h ▸ hj₀)
    have hBj₀_eq : B j₀ = {v₀} := by
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (hB_one_ne hj₀i₀)
      exact (Finset.mem_singleton.mp (hz ▸ hj₀)) ▸ hz
    let T_set : Set W' := {x : W' | x ∉ B i₀ ∧ x ≠ v₀}; let T := ↥T_set; let K := H'.induce T_set
    have hT_card : Fintype.card T = 2 * k + 1 := by
      have hcompl : Fintype.card T = (Finset.univ \ insert v₀ (B i₀)).card := by
        rw [Fintype.card_subtype]; congr 1; ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
          Finset.mem_insert, not_or]
        exact ⟨fun h ↦ ⟨h.2, h.1⟩, fun h ↦ ⟨h.2, h.1⟩⟩
      have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (insert v₀ (B i₀)))
      rw [Finset.card_univ, hcard_succ, Finset.card_insert_of_notMem hv₀B, hi₀_eq2] at hadd
      dsimp [n] at hadd; omega
    have hx_sing : ∀ x : T, ∃ i : Fin n, i ≠ i₀ ∧ i ≠ j₀ ∧ B i = {x.1} := fun x ↦ by
      obtain ⟨i, hi⟩ := hB_cover x.1
      have hii₀ : i ≠ i₀ := fun h ↦ x.2.1 (h ▸ hi)
      have hij₀ : i ≠ j₀ := fun h ↦ x.2.2 (Finset.mem_singleton.mp (hBj₀_eq ▸ h ▸ hi))
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (hB_one_ne hii₀)
      exact ⟨i, hii₀, hij₀, (Finset.mem_singleton.mp (hz ▸ hi)) ▸ hz⟩
    have hx_adj_v₀ : ∀ x : T, H'.Adj v₀ x.1 := fun x ↦ by
      obtain ⟨i, hii₀, _, hi_eq⟩ := hx_sing x
      obtain ⟨q, hq, hadj⟩ := (SimpleGraph.isDominatingSet_iff H' _).mp (hB_pair_dom hii₀.symm)
        v₀ (by simp [hv₀B, hi_eq, x.2.2.symm])
      rcases hq with hqi₀ | hqi
      · exact absurd hadj (hv₀_nadj q hqi₀)
      · rw [Finset.mem_coe, hi_eq, Finset.mem_singleton] at hqi; exact hqi ▸ hadj
    have hx_adj_Bi₀ : ∀ (x : T) (z : W'), z ∈ B i₀ → H'.Adj x.1 z := fun x z hz ↦ by
      obtain ⟨i, _, hij₀, hi_eq⟩ := hx_sing x
      have hzv₀ : z ≠ v₀ := fun h ↦ hv₀B (h ▸ hz); have hzx : z ≠ x.1 := fun h ↦ x.2.1 (h ▸ hz)
      obtain ⟨q, hq, hadj⟩ := (SimpleGraph.isDominatingSet_iff H' _).mp (hB_pair_dom hij₀.symm)
        z (by simp [hBj₀_eq, hi_eq, hzv₀, hzx])
      rcases hq with hqj₀ | hqi
      · rw [Finset.mem_coe, hBj₀_eq, Finset.mem_singleton] at hqj₀
        exact absurd (hqj₀ ▸ hadj).symm (hv₀_nadj z hz)
      · rw [Finset.mem_coe, hi_eq, Finset.mem_singleton] at hqi; exact (hqi ▸ hadj).symm
    have hmiss_T : ∀ x : T, ∃ y : T, y ≠ x ∧ ¬ K.Adj x y := fun x ↦ by
      obtain ⟨i, _, _, hi_eq⟩ := hx_sing x; have hndom := hB_nondom i
      rw [hi_eq, Finset.coe_singleton, SimpleGraph.isDominatingSet_iff] at hndom; push Not at hndom
      obtain ⟨y, hy, hnadj⟩ := hndom; have hyx : y ≠ x.1 := by simpa using hy
      exact ⟨⟨y, fun hyB ↦ hnadj x.1 rfl (hx_adj_Bi₀ x y hyB).symm,
        fun hyv ↦ hnadj x.1 rfl (hyv ▸ hx_adj_v₀ x)⟩,
        fun h ↦ hyx (congrArg Subtype.val h), fun hadj ↦ hnadj x.1 rfl hadj.symm⟩
    have hpair_T : ∀ y z : T, y ≠ z → K.IsDominatingSet ({y, z} : Set T) := fun y z hyz ↦ by
      obtain ⟨iy, _, _, hiy⟩ := hx_sing y; obtain ⟨iz, _, _, hiz⟩ := hx_sing z
      have hne_idx : iy ≠ iz := fun h ↦ hyz (Subtype.ext (Finset.singleton_injective
        (hiy.symm.trans (h ▸ hiz))))
      rw [SimpleGraph.isDominatingSet_iff]; intro x hx
      have hx_not : x.1 ∉ (B iy : Set W') ∪ (B iz : Set W') := by
        rw [hiy, hiz]; rintro (hx1 | hx2)
        · exact hx (Or.inl (Subtype.ext (by simpa using hx1)))
        · exact hx (Or.inr (Subtype.ext (by simpa using hx2)))
      obtain ⟨q, hq, hadj⟩ :=
        (SimpleGraph.isDominatingSet_iff H' _).mp (hB_pair_dom hne_idx) x.1 hx_not
      rcases hq with hqy | hqz
      · rw [Finset.mem_coe, hiy, Finset.mem_singleton] at hqy
        exact ⟨y, Set.mem_insert y {z}, show H'.Adj x.1 y.1 from hqy ▸ hadj⟩
      · rw [Finset.mem_coe, hiz, Finset.mem_singleton] at hqz
        exact ⟨z, Set.mem_insert_of_mem y (Set.mem_singleton z),
          show H'.Adj x.1 z.1 from hqz ▸ hadj⟩
    exact false_of_forall_degree_compl_eq_one K (by rw [hT_card]; omega)
      (degree_compl_eq_one_of_pair_dom K hmiss_T hpair_T)

/-- In particular, for `k = 0` and `t = 1` (`G = K_3 ∪ K_1`, `n = 3` odd, `t = 1 != 0`,
order `n + t + 1 = 5`), no 5-vertex graph has a coalition partition with coalition graph
isomorphic to `K_3 ∪ K_1`. -/
theorem not_exists_card_five_coalitionGraph_iso_top_three_sum_bot_one {W : Type*} [Fintype W]
    [DecidableEq W] (hW : Fintype.card W = 5) :
    ¬ ∃ (H : SimpleGraph W) (π : Finpartition (Finset.univ : Finset W)),
        H.IsCoalitionPartition π ∧
          Nonempty (H.coalitionGraph π ≃g
            (⊤ : SimpleGraph (Fin 3)) ⊕g (⊥ : SimpleGraph (Fin 1))) :=
  not_exists_card_le_odd_add_one_coalitionGraph_iso 0 1 (by omega)

end OddCliqueImpossibility

/-! ### 2. Sharp Odd-Clique-Plus-Isolates Realization at Order `n + t + 2` -/

section OddCliqueRealization

/-- Explicit sharp realization graph
`((cocktailPartyFin k).join (SimpleGraph.cycleGraph 5)).join (⊤ : SimpleGraph (Fin t))` of order
`(2 * k + 3) + t + 2` whose 3-part `C_5` + singleton partition has coalition graph
`K_{2k + 3} ∪ t K_1`. -/
@[expose]
def oddCliqueIsolatesGraph (k t : ℕ) : SimpleGraph ((Fin (2 * k) ⊕ Fin 5) ⊕ Fin t) :=
  ((cocktailPartyFin k).join (SimpleGraph.cycleGraph 5)).join (⊤ : SimpleGraph (Fin t))

/-- Definitional unfolding of `oddCliqueIsolatesGraph`. -/
lemma oddCliqueIsolatesGraph_def (k t : ℕ) :
    oddCliqueIsolatesGraph k t =
      ((cocktailPartyFin k).join (SimpleGraph.cycleGraph 5)).join (⊤ : SimpleGraph (Fin t)) := rfl

/-- Decidable adjacency instance for `oddCliqueIsolatesGraph`. -/
scoped instance instDecidableRelOddCliqueIsolatesGraphAdj (k t : ℕ) :
    DecidableRel (oddCliqueIsolatesGraph k t).Adj :=
  SimpleGraph.instDecidableRelJoinAdj _ _

private def oddCyclePartIdx : Fin 5 → Fin 3
  | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 2

private def oddPartIdx (k t : ℕ) :
    (Fin (2 * k) ⊕ Fin 5) ⊕ Fin t → Fin (2 * k + 3) ⊕ Fin t
  | .inl (.inl u) => .inl (Fin.castAdd 3 u)
  | .inl (.inr a) => .inl (Fin.natAdd (2 * k) (oddCyclePartIdx a))
  | .inr j => .inr j

private def oddCycleRep : Fin 3 → Fin 5
  | 0 => 0 | 1 => 2 | 2 => 4

private lemma oddCyclePartIdx_rep (r : Fin 3) : oddCyclePartIdx (oddCycleRep r) = r := by
  fin_cases r <;> rfl

private def oddPartRep (k t : ℕ) :
    Fin (2 * k + 3) ⊕ Fin t → (Fin (2 * k) ⊕ Fin 5) ⊕ Fin t
  | .inl i => if hi : i.1 < 2 * k then .inl (.inl ⟨i.1, hi⟩)
    else .inl (.inr (oddCycleRep ⟨i.1 - 2 * k, by omega⟩))
  | .inr j => .inr j

private lemma oddPartIdx_rep (k t : ℕ) (p : Fin (2 * k + 3) ⊕ Fin t) :
    oddPartIdx k t (oddPartRep k t p) = p := by
  rcases p with i | j
  · dsimp [oddPartRep]; split_ifs with hi
    · simp only [oddPartIdx, Sum.inl.injEq]; ext; rfl
    · simp only [oddPartIdx, oddCyclePartIdx_rep, Sum.inl.injEq]; ext; simp; omega
  · rfl

private def oddFiber (k t : ℕ) (p : Fin (2 * k + 3) ⊕ Fin t) :
    Finset ((Fin (2 * k) ⊕ Fin 5) ⊕ Fin t) :=
  Finset.univ.filter fun x ↦ oddPartIdx k t x = p

private lemma mem_oddFiber_iff (k t : ℕ) (p : Fin (2 * k + 3) ⊕ Fin t)
    (x : (Fin (2 * k) ⊕ Fin 5) ⊕ Fin t) : x ∈ oddFiber k t p ↔ oddPartIdx k t x = p := by
  simp [oddFiber]

private lemma oddFiber_nonempty (k t : ℕ) (p : Fin (2 * k + 3) ⊕ Fin t) :
    (oddFiber k t p).Nonempty :=
  ⟨oddPartRep k t p, (mem_oddFiber_iff k t p _).mpr (oddPartIdx_rep k t p)⟩

private lemma oddFiber_injective (k t : ℕ) : Function.Injective (oddFiber k t) := fun p q hpq ↦
  (((mem_oddFiber_iff k t q _).mp (hpq ▸ (mem_oddFiber_iff k t p _).mpr
    (oddPartIdx_rep k t p))).symm.trans (oddPartIdx_rep k t p)).symm

/-- Explicit coalition partition of `oddCliqueIsolatesGraph k t` into `2 * k` singletons on
`Fin (2 * k)`, the 3-part partition `{{0, 1}, {2, 3}, {4}}` on `Fin 5`, and `t` singletons on
`Fin t`. -/
def oddCliqueIsolatesPartition (k t : ℕ) :
    Finpartition (Finset.univ : Finset ((Fin (2 * k) ⊕ Fin 5) ⊕ Fin t)) where
  parts := Finset.univ.image (oddFiber k t)
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]; intro A hA B hB hAB
    rw [Finset.mem_coe, Finset.mem_image] at hA hB
    obtain ⟨p, _, rfl⟩ := hA; obtain ⟨q, _, rfl⟩ := hB
    refine Finset.disjoint_left.mpr fun x hxp hxq ↦ hAB (congrArg (oddFiber k t) ?_)
    change x ∈ oddFiber k t p at hxp; change x ∈ oddFiber k t q at hxq
    rw [mem_oddFiber_iff] at hxp hxq; exact hxp.symm.trans hxq
  sup_parts := by ext x; simp [mem_oddFiber_iff]
  bot_notMem := by
    simp only [Finset.bot_eq_empty, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun p ↦ (oddFiber_nonempty k t p).ne_empty

private lemma mem_parts_oddCliqueIsolatesPartition_iff (k t : ℕ)
    (A : Finset ((Fin (2 * k) ⊕ Fin 5) ⊕ Fin t)) :
    A ∈ (oddCliqueIsolatesPartition k t).parts ↔ ∃ p, oddFiber k t p = A := by
  simp [oddCliqueIsolatesPartition]

private noncomputable def oddPartsEquiv (k t : ℕ) :
    Fin (2 * k + 3) ⊕ Fin t ≃ (oddCliqueIsolatesPartition k t).parts where
  toFun p := ⟨oddFiber k t p, (mem_parts_oddCliqueIsolatesPartition_iff k t _).mpr ⟨p, rfl⟩⟩
  invFun A := ((mem_parts_oddCliqueIsolatesPartition_iff k t A.1).mp A.2).choose
  left_inv p := oddFiber_injective k t
    ((mem_parts_oddCliqueIsolatesPartition_iff k t (oddFiber k t p)).mp
      ((mem_parts_oddCliqueIsolatesPartition_iff k t _).mpr ⟨p, rfl⟩)).choose_spec
  right_inv A := Subtype.ext
    ((mem_parts_oddCliqueIsolatesPartition_iff k t A.1).mp A.2).choose_spec

private lemma oddFiber_inr_eq_singleton (k t : ℕ) (j : Fin t) :
    oddFiber k t (.inr j) = {.inr j} := by
  ext x; rw [mem_oddFiber_iff, Finset.mem_singleton]
  rcases x with (u | a) | j' <;> simp [oddPartIdx, eq_comm]

private lemma oddFiber_inl_preimage_inr_eq_empty (k t : ℕ) (i : Fin (2 * k + 3)) :
    Sum.inr ⁻¹' (oddFiber k t (.inl i) : Set ((Fin (2 * k) ⊕ Fin 5) ⊕ Fin t)) = ∅ := by
  ext j; simp [mem_oddFiber_iff, oddPartIdx]

private lemma oddFiber_inl_preimage_inl_nonempty (k t : ℕ) (i : Fin (2 * k + 3)) :
    (Sum.inl ⁻¹' (oddFiber k t (.inl i) : Set ((Fin (2 * k) ⊕ Fin 5) ⊕ Fin t))).Nonempty := by
  obtain ⟨x, hx⟩ := oddFiber_nonempty k t (.inl i)
  rcases x with y | j
  · exact ⟨y, hx⟩
  · rw [mem_oddFiber_iff] at hx; simp [oddPartIdx] at hx

private lemma isDominatingSet_oddFiber_inr (k t : ℕ) (j : Fin t) :
    (oddCliqueIsolatesGraph k t).IsDominatingSet
      (oddFiber k t (.inr j) : Set ((Fin (2 * k) ⊕ Fin 5) ⊕ Fin t)) := by
  rw [oddCliqueIsolatesGraph_def, SimpleGraph.isDominatingSet_join_iff,
    oddFiber_inr_eq_singleton, Finset.coe_singleton]
  have hpre_r : Sum.inr ⁻¹' ({(Sum.inr j : (Fin (2 * k) ⊕ Fin 5) ⊕ Fin t)} :
      Set ((Fin (2 * k) ⊕ Fin 5) ⊕ Fin t)) = {j} := by ext; simp
  rw [hpre_r]; refine ⟨Or.inl ⟨j, rfl⟩, Or.inr ?_⟩
  rw [isDominatingSet_singleton_iff_isUniversal]; exact fun j' hjj' ↦ hjj'

private lemma not_isDominatingSet_cocktailParty_singleton {k : ℕ} (u : Fin (2 * k)) :
    ¬ (cocktailPartyFin k).IsDominatingSet ({u} : Set (Fin (2 * k))) := by
  rw [SimpleGraph.isDominatingSet_iff]; intro hdom
  let m : Fin (2 * k) := ⟨2 * (u.1 / 2) + (1 - u.1 % 2), by omega⟩
  have hne : m ≠ u := fun h ↦ by have hv := congrArg Fin.val h; dsimp [m] at hv; omega
  obtain ⟨y, hy, hadj⟩ := hdom m (by simpa using hne)
  rw [Set.mem_singleton_iff] at hy; subst hy
  rw [cocktailPartyFin_adj_iff] at hadj; dsimp [m] at hadj; omega

private lemma isDominatingSet_cocktailParty_pair {k : ℕ} {u v : Fin (2 * k)} (huv : u ≠ v) :
    (cocktailPartyFin k).IsDominatingSet ({u, v} : Set (Fin (2 * k))) := by
  rw [SimpleGraph.isDominatingSet_iff]; intro x hx
  have hxu : x ≠ u := fun h ↦ hx (Or.inl h); have hxv : x ≠ v := fun h ↦ hx (Or.inr h)
  by_cases hdiv : x.1 / 2 ≠ u.1 / 2
  · exact ⟨u, Or.inl rfl, (cocktailPartyFin_adj_iff x u).mpr hdiv⟩
  · push Not at hdiv; refine ⟨v, Or.inr rfl, (cocktailPartyFin_adj_iff x v).mpr fun hdiv_v ↦ ?_⟩
    have hmod_u : x.1 % 2 ≠ u.1 % 2 := fun hm ↦ hxu (by ext; omega)
    have hmod_v : x.1 % 2 ≠ v.1 % 2 := fun hm ↦ hxv (by ext; omega)
    exact huv (by ext; omega)

private lemma not_isDominatingSet_oddCycle_fiber (r : Fin 3) :
    ¬ (SimpleGraph.cycleGraph 5).IsDominatingSet
      ((Finset.univ.filter fun a : Fin 5 ↦ oddCyclePartIdx a = r : Finset (Fin 5)) :
        Set (Fin 5)) := by
  fin_cases r <;> decide

private lemma isDominatingSet_oddCycle_pair {r₁ r₂ : Fin 3} (hne : r₁ ≠ r₂) :
    (SimpleGraph.cycleGraph 5).IsDominatingSet
      (((Finset.univ.filter fun a : Fin 5 ↦ oddCyclePartIdx a = r₁) ∪
        (Finset.univ.filter fun a : Fin 5 ↦ oddCyclePartIdx a = r₂) : Finset (Fin 5)) :
        Set (Fin 5)) := by
  fin_cases r₁ <;> fin_cases r₂ <;> first | exact absurd rfl hne | decide

private lemma preimage_oddFiber_inl_lt {k t : ℕ} {i : Fin (2 * k + 3)} (hi : i.1 < 2 * k) :
    Sum.inl ⁻¹' (Sum.inl ⁻¹' (oddFiber k t (.inl i) :
      Set ((Fin (2 * k) ⊕ Fin 5) ⊕ Fin t))) = {⟨i.1, hi⟩} ∧
    Sum.inr ⁻¹' (Sum.inl ⁻¹' (oddFiber k t (.inl i) :
      Set ((Fin (2 * k) ⊕ Fin 5) ⊕ Fin t))) = ∅ := by
  refine ⟨?_, ?_⟩ <;> ext x <;>
    simp only [Set.mem_preimage, SetLike.mem_coe, mem_oddFiber_iff, oddPartIdx, Sum.inl.injEq,
      Set.mem_singleton_iff, Set.mem_empty_iff_false, Fin.ext_iff, Fin.val_castAdd,
      Fin.val_natAdd, iff_false]
  · intro h; omega

private lemma preimage_oddFiber_inl_ge {k t : ℕ} {i : Fin (2 * k + 3)} (hi : ¬ i.1 < 2 * k) :
    Sum.inl ⁻¹' (Sum.inl ⁻¹' (oddFiber k t (.inl i) :
      Set ((Fin (2 * k) ⊕ Fin 5) ⊕ Fin t))) = ∅ ∧
    Sum.inr ⁻¹' (Sum.inl ⁻¹' (oddFiber k t (.inl i) :
      Set ((Fin (2 * k) ⊕ Fin 5) ⊕ Fin t))) =
      ((Finset.univ.filter fun a : Fin 5 ↦
        oddCyclePartIdx a = ⟨i.1 - 2 * k, by omega⟩ : Finset (Fin 5)) : Set (Fin 5)) := by
  refine ⟨?_, ?_⟩ <;> ext x <;>
    simp only [Set.mem_preimage, SetLike.mem_coe, mem_oddFiber_iff, oddPartIdx, Sum.inl.injEq,
      Set.mem_empty_iff_false, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff,
      Fin.val_castAdd, Fin.val_natAdd, iff_false]
  · intro h; omega
  · omega

private lemma not_isDominatingSet_oddFiber_inl (k t : ℕ) (i : Fin (2 * k + 3)) :
    ¬ (oddCliqueIsolatesGraph k t).IsDominatingSet
      (oddFiber k t (.inl i) : Set ((Fin (2 * k) ⊕ Fin 5) ⊕ Fin t)) := by
  rw [oddCliqueIsolatesGraph_def, SimpleGraph.isDominatingSet_join_iff,
    oddFiber_inl_preimage_inr_eq_empty]
  rintro ⟨h1 | h1, _⟩
  · exact Set.not_nonempty_empty h1
  · rw [SimpleGraph.isDominatingSet_join_iff] at h1
    by_cases hi : i.1 < 2 * k
    · obtain ⟨hl, hr⟩ := preimage_oddFiber_inl_lt (t := t) hi; rw [hl, hr] at h1
      rcases h1.1 with hne | hdom
      · exact Set.not_nonempty_empty hne
      · exact not_isDominatingSet_cocktailParty_singleton ⟨i.1, hi⟩ hdom
    · obtain ⟨hl, hr⟩ := preimage_oddFiber_inl_ge (t := t) hi; rw [hl, hr] at h1
      rcases h1.2 with hne | hdom
      · exact Set.not_nonempty_empty hne
      · exact not_isDominatingSet_oddCycle_fiber ⟨i.1 - 2 * k, by omega⟩ hdom

private lemma isDominatingSet_union_oddFiber_inl {k t : ℕ} {i₁ i₂ : Fin (2 * k + 3)}
    (hne : i₁ ≠ i₂) :
    (oddCliqueIsolatesGraph k t).IsDominatingSet
      ((oddFiber k t (.inl i₁) : Set ((Fin (2 * k) ⊕ Fin 5) ⊕ Fin t)) ∪
        (oddFiber k t (.inl i₂) : Set ((Fin (2 * k) ⊕ Fin 5) ⊕ Fin t))) := by
  rw [oddCliqueIsolatesGraph_def, SimpleGraph.isDominatingSet_join_iff]
  refine ⟨Or.inr ?_, Or.inl ?_⟩
  · let S₁ : Set (Fin (2 * k) ⊕ Fin 5) :=
      Sum.inl ⁻¹' (oddFiber k t (.inl i₁) : Set ((Fin (2 * k) ⊕ Fin 5) ⊕ Fin t))
    let S₂ : Set (Fin (2 * k) ⊕ Fin 5) :=
      Sum.inl ⁻¹' (oddFiber k t (.inl i₂) : Set ((Fin (2 * k) ⊕ Fin 5) ⊕ Fin t))
    change ((cocktailPartyFin k).join (SimpleGraph.cycleGraph 5)).IsDominatingSet (S₁ ∪ S₂)
    rw [SimpleGraph.isDominatingSet_join_iff]
    by_cases h1 : i₁.1 < 2 * k <;> by_cases h2 : i₂.1 < 2 * k
    · obtain ⟨hl1, _⟩ := preimage_oddFiber_inl_lt (t := t) h1
      obtain ⟨hl2, _⟩ := preimage_oddFiber_inl_lt (t := t) h2
      have hl : Sum.inl ⁻¹' (S₁ ∪ S₂) = {⟨i₁.1, h1⟩, ⟨i₂.1, h2⟩} := by
        rw [Set.preimage_union, hl1, hl2, Set.union_singleton, Set.pair_comm]
      have hu₁₂ : (⟨i₁.1, h1⟩ : Fin (2 * k)) ≠ ⟨i₂.1, h2⟩ :=
        fun h ↦ hne (Fin.ext (congrArg (Fin.val : Fin (2 * k) → ℕ) h))
      exact ⟨Or.inr (hl ▸ isDominatingSet_cocktailParty_pair hu₁₂),
        Or.inl (hl ▸ ⟨⟨i₁.1, h1⟩, Or.inl rfl⟩)⟩
    · obtain ⟨hl1, _⟩ := preimage_oddFiber_inl_lt (t := t) h1
      obtain ⟨_, hr2⟩ := preimage_oddFiber_inl_ge (t := t) h2
      exact ⟨Or.inl ⟨oddCycleRep ⟨i₂.1 - 2 * k, by omega⟩, Or.inr (by
          change _ ∈ Sum.inr ⁻¹' S₂; rw [hr2]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, oddCyclePartIdx_rep _⟩)⟩,
        Or.inl ⟨⟨i₁.1, h1⟩, Or.inl (by change _ ∈ Sum.inl ⁻¹' S₁; rw [hl1]; rfl)⟩⟩
    · obtain ⟨_, hr1⟩ := preimage_oddFiber_inl_ge (t := t) h1
      obtain ⟨hl2, _⟩ := preimage_oddFiber_inl_lt (t := t) h2
      exact ⟨Or.inl ⟨oddCycleRep ⟨i₁.1 - 2 * k, by omega⟩, Or.inl (by
          change _ ∈ Sum.inr ⁻¹' S₁; rw [hr1]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, oddCyclePartIdx_rep _⟩)⟩,
        Or.inl ⟨⟨i₂.1, h2⟩, Or.inr (by change _ ∈ Sum.inl ⁻¹' S₂; rw [hl2]; rfl)⟩⟩
    · obtain ⟨_, hr1⟩ := preimage_oddFiber_inl_ge (t := t) h1
      obtain ⟨_, hr2⟩ := preimage_oddFiber_inl_ge (t := t) h2
      let r₁ : Fin 3 := ⟨i₁.1 - 2 * k, by omega⟩; let r₂ : Fin 3 := ⟨i₂.1 - 2 * k, by omega⟩
      have hr₁₂ : r₁ ≠ r₂ := fun h ↦ hne (Fin.ext (by
        have := congrArg Fin.val h; dsimp [r₁, r₂] at this; omega))
      have hr : Sum.inr ⁻¹' (S₁ ∪ S₂) =
          (((Finset.univ.filter fun a : Fin 5 ↦ oddCyclePartIdx a = r₁) ∪
            (Finset.univ.filter fun a : Fin 5 ↦ oddCyclePartIdx a = r₂) : Finset (Fin 5)) :
            Set (Fin 5)) := by rw [Set.preimage_union, hr1, hr2, Finset.coe_union]
      exact ⟨Or.inl (hr ▸ ⟨oddCycleRep r₁, Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, oddCyclePartIdx_rep r₁⟩)⟩),
        Or.inr (hr ▸ isDominatingSet_oddCycle_pair hr₁₂)⟩
  · obtain ⟨y, hy⟩ := oddFiber_inl_preimage_inl_nonempty k t i₁; exact ⟨y, Or.inl hy⟩

private lemma isCoalition_oddFiber_iff (k t : ℕ) (p q : Fin (2 * k + 3) ⊕ Fin t) :
    (oddCliqueIsolatesGraph k t).IsCoalition
      (oddFiber k t p : Set ((Fin (2 * k) ⊕ Fin 5) ⊕ Fin t))
      (oddFiber k t q : Set ((Fin (2 * k) ⊕ Fin 5) ⊕ Fin t)) ↔
      ((⊤ : SimpleGraph (Fin (2 * k + 3))) ⊕g (⊥ : SimpleGraph (Fin t))).Adj p q := by
  rw [SimpleGraph.isCoalition_iff]
  rcases p with i | j <;> rcases q with i' | j'
  · simp only [SimpleGraph.sum_adj_inl, SimpleGraph.top_adj]
    constructor
    · rintro ⟨hdisj, _, _, _⟩ hii'; subst hii'
      obtain ⟨x, hx⟩ := oddFiber_nonempty k t (.inl i)
      exact Set.disjoint_left.mp hdisj hx hx
    · intro hii'
      have hdisj : Disjoint (oddFiber k t (.inl i) : Set ((Fin (2 * k) ⊕ Fin 5) ⊕ Fin t))
          (oddFiber k t (.inl i')) := by
        rw [Finset.disjoint_coe]
        refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hii' ?_
        rw [mem_oddFiber_iff] at hx₁ hx₂; exact Sum.inl.inj (hx₁.symm.trans hx₂)
      exact ⟨hdisj, not_isDominatingSet_oddFiber_inl k t i,
        not_isDominatingSet_oddFiber_inl k t i', isDominatingSet_union_oddFiber_inl hii'⟩
  · simp only [SimpleGraph.sum_adj, iff_false]
    rintro ⟨_, _, hnr, _⟩; exact hnr (isDominatingSet_oddFiber_inr k t j')
  · simp only [SimpleGraph.sum_adj, iff_false]
    rintro ⟨_, hnl, _, _⟩; exact hnl (isDominatingSet_oddFiber_inr k t j)
  · simp only [SimpleGraph.sum_adj_inr, SimpleGraph.bot_adj, iff_false]
    rintro ⟨_, hnl, _, _⟩; exact hnl (isDominatingSet_oddFiber_inr k t j)

/-- `oddCliqueIsolatesPartition k t` is a coalition partition of `oddCliqueIsolatesGraph k t` for
every `k, t : ℕ`. -/
theorem isCoalitionPartition_oddCliqueIsolatesPartition (k t : ℕ) :
    (oddCliqueIsolatesGraph k t).IsCoalitionPartition (oddCliqueIsolatesPartition k t) := by
  rw [SimpleGraph.isCoalitionPartition_iff]
  refine ⟨fun A hA hnA ↦ ?_, fun A hA hdomA ↦ ?_⟩
  · obtain ⟨p, rfl⟩ := (mem_parts_oddCliqueIsolatesPartition_iff k t A).mp hA
    rcases p with i | j
    · let i' : Fin (2 * k + 3) :=
        if h : i.1 + 1 < 2 * k + 3 then ⟨i.1 + 1, h⟩ else ⟨0, by omega⟩
      refine ⟨oddFiber k t (.inl i'),
        (mem_parts_oddCliqueIsolatesPartition_iff k t _).mpr ⟨.inl i', rfl⟩, ?_⟩
      rw [isCoalition_oddFiber_iff]; simp only [SimpleGraph.sum_adj_inl, SimpleGraph.top_adj]
      exact fin_succ_ne_self (by omega) i
    · exact absurd (isDominatingSet_oddFiber_inr k t j) hnA
  · obtain ⟨p, rfl⟩ := (mem_parts_oddCliqueIsolatesPartition_iff k t A).mp hA
    rcases p with i | j
    · exact absurd hdomA (not_isDominatingSet_oddFiber_inl k t i)
    · rw [oddFiber_inr_eq_singleton, Finset.card_singleton]

/-- Explicit graph isomorphism identifying the coalition graph of `oddCliqueIsolatesGraph k t`
with respect to `oddCliqueIsolatesPartition k t` with `K_{2k + 3} ∪ t K_1`. -/
noncomputable def oddCliqueIsolatesGraphCoalitionGraphIso (k t : ℕ) :
    (oddCliqueIsolatesGraph k t).coalitionGraph (oddCliqueIsolatesPartition k t) ≃g
      (⊤ : SimpleGraph (Fin (2 * k + 3))) ⊕g (⊥ : SimpleGraph (Fin t)) :=
  ⟨(oddPartsEquiv k t).symm, by
    intro A B; obtain ⟨p, rfl⟩ := (oddPartsEquiv k t).surjective A
    obtain ⟨q, rfl⟩ := (oddPartsEquiv k t).surjective B
    simp only [Equiv.symm_apply_apply, SimpleGraph.coalitionGraph_adj_iff]
    exact (isCoalition_oddFiber_iff k t p q).symm⟩

/-- Vertex count of `oddCliqueIsolatesGraph k t`: `(2 * k + 3) + t + 2`. -/
theorem card_oddCliqueIsolatesGraph_verts (k t : ℕ) :
    Fintype.card ((Fin (2 * k) ⊕ Fin 5) ⊕ Fin t) = (2 * k + 3) + t + 2 := by
  simp only [Fintype.card_sum, Fintype.card_fin]; omega

private lemma card_edgeFinset_cocktailPartyFin_from_even (k : ℕ) :
    (cocktailPartyFin k).edgeFinset.card = (2 * k).choose 2 - k := by
  have h0 := card_edgeFinset_evenCliqueIsolatesGraph k 0
  rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset, evenCliqueIsolatesGraph_def,
    ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, SimpleGraph.card_edgeFinset_join] at h0
  simp only [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin,
    Nat.choose_zero_succ, zero_mul, mul_zero, add_zero] at h0
  exact h0

private lemma card_edgeFinset_cycleGraph_five : (SimpleGraph.cycleGraph 5).edgeFinset.card = 5 := by
  decide

/-- Exact edge count of `oddCliqueIsolatesGraph k t`:
`\binom{2k}{2} - k + 5 + 10k + t(2k + 5) + \binom{t}{2}`. -/
theorem card_edgeFinset_oddCliqueIsolatesGraph (k t : ℕ) :
    (oddCliqueIsolatesGraph k t).edgeFinset.card =
      (2 * k).choose 2 - k + 5 + 2 * k * 5 + t * (2 * k + 5) + t.choose 2 := by
  change (((cocktailPartyFin k).join (SimpleGraph.cycleGraph 5)).join
    (⊤ : SimpleGraph (Fin t))).edgeFinset.card = _
  rw [SimpleGraph.card_edgeFinset_join, SimpleGraph.card_edgeFinset_join,
    card_edgeFinset_cocktailPartyFin_from_even, card_edgeFinset_cycleGraph_five,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
  simp only [Fintype.card_sum, Fintype.card_fin]; ring

end OddCliqueRealization

/-! ### 3. Diamond-Graph Base-Matching Obstruction (`G = K_4 - e`) -/

section DiamondBadMatching

/-- Five-vertex graph on `{0, 1, 2, 3, 4}` where `{0, 1, 2, 3}` is `K_4` minus the matching
`{{0, 1}, {2, 3}}`, and vertex `4` (representing the non-edge `{2, 3}` placed into `{0, 4}`)
is adjacent only to `1`. -/
@[expose]
def diamondBadMatchingH : SimpleGraph (Fin 5) where
  Adj u v :=
    (u.1 < 4 ∧ v.1 < 4 ∧ u ≠ v ∧ u.1 / 2 ≠ v.1 / 2) ∨ (u = 4 ∧ v = 1) ∨ (u = 1 ∧ v = 4)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hu, hv, hne, hdiv⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨hv, hu, hne.symm, hdiv.symm⟩
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  loopless := ⟨fun u h ↦ by revert u h; decide⟩

@[simp, grind =]
lemma diamondBadMatchingH_adj_iff (u v : Fin 5) :
    diamondBadMatchingH.Adj u v ↔
      (u.1 < 4 ∧ v.1 < 4 ∧ u ≠ v ∧ u.1 / 2 ≠ v.1 / 2) ∨
        (u = 4 ∧ v = 1) ∨ (u = 1 ∧ v = 4) := Iff.rfl

/-- Decidable adjacency instance for `diamondBadMatchingH`. -/
scoped instance instDecidableRelDiamondBadMatchingHAdj : DecidableRel diamondBadMatchingH.Adj :=
  fun _ _ ↦ decidable_of_iff' _ (diamondBadMatchingH_adj_iff _ _)

/-- The 4-part vertex partition `{{0, 4}, {1}, {2}, {3}}` on `Fin 5` placing `4` into `{0, 4}`
when `0` is paired with `1` in the base matching. -/
def diamondBadMatchingPartition : Finpartition (Finset.univ : Finset (Fin 5)) :=
  { parts := {{0, 4}, {1}, {2}, {3}}
    supIndep := by decide, sup_parts := by decide, bot_notMem := by decide }

/-- `{0, 4}` is already a dominating set of `diamondBadMatchingH`. -/
theorem isDominatingSet_zero_four_diamondBadMatchingH :
    diamondBadMatchingH.IsDominatingSet (({0, 4} : Finset (Fin 5)) : Set (Fin 5)) := by decide

/-- Because `{0, 4}` has size `2` and already dominates `diamondBadMatchingH`,
`{{0, 4}, {1}, {2}, {3}}` is not a coalition partition of `diamondBadMatchingH`. -/
theorem not_isCoalitionPartition_diamondBadMatching :
    ¬ diamondBadMatchingH.IsCoalitionPartition diamondBadMatchingPartition := by
  rw [SimpleGraph.isCoalitionPartition_iff]; intro ⟨_, hsing⟩
  have hcard := hsing {0, 4} (by simp [diamondBadMatchingPartition])
    isDominatingSet_zero_four_diamondBadMatchingH
  revert hcard; decide

end DiamondBadMatching

/-! ### 4. Sharp Case 2 Realization for Non-Complete `G'` -/

section Case2Realization

/-- Vertex carrier `V ⊕ NonIsolatedNonEdge G` for the Case 2 realization of a finite simple graph
`G : SimpleGraph V`. -/
abbrev Case2Vert {V : Type u} (G : SimpleGraph V) : Type u :=
  V ⊕ NonIsolatedNonEdge G

/-- Finite type instance on `Case2Vert G`. -/
noncomputable scoped instance instFintypeCase2Vert {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Fintype (Case2Vert G) := inferInstance

/-- Decidable equality on `Case2Vert G`. -/
scoped instance instDecidableEqCase2Vert {V : Type u} [DecidableEq V] (G : SimpleGraph V) :
    DecidableEq (Case2Vert G) := inferInstance

private def mkNonIsolatedNonEdge {V : Type u} [DecidableEq V] {G : SimpleGraph V}
    {x y : V} (hxy : x ≠ y) (hx : ¬ G.IsIsolated x) (hy : ¬ G.IsIsolated y)
    (hnadj : ¬ G.Adj x y) : NonIsolatedNonEdge G :=
  ⟨{x, y}, Finset.card_pair hxy,
    fun _ hz ↦ (Finset.mem_insert.mp hz).elim (fun h ↦ h ▸ hx)
      (fun hz' ↦ (Finset.mem_singleton.mp hz') ▸ hy),
    fun _ hz₁ _ hz₂ ↦ by
      rcases Finset.mem_insert.mp hz₁ with rfl | hz₁' <;>
        rcases Finset.mem_insert.mp hz₂ with rfl | hz₂'
      · exact G.loopless.irrefl _
      · exact (Finset.mem_singleton.mp hz₂') ▸ hnadj
      · exact (Finset.mem_singleton.mp hz₁') ▸ fun h ↦ hnadj h.symm
      · rw [Finset.mem_singleton.mp hz₁', Finset.mem_singleton.mp hz₂']
        exact G.loopless.irrefl _⟩

/-- A graph has a non-isolated non-edge iff its induced subgraph on non-isolated vertices is not
complete. -/
lemma nonempty_nonIsolatedNonEdge_iff_ne_top {V : Type u} (G : SimpleGraph V) :
    Nonempty (NonIsolatedNonEdge G) ↔ G.induce {u : V | ¬ G.IsIsolated u} ≠ ⊤ := by
  classical
  constructor
  · rintro ⟨e⟩ heq
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by rw [e.2.1]; decide : 1 < e.1.card)
    have hadj : (G.induce {u : V | ¬ G.IsIsolated u}).Adj ⟨x, e.2.2.1 x hx⟩ ⟨y, e.2.2.1 y hy⟩ := by
      rw [heq]; exact fun h ↦ hxy (congrArg Subtype.val h)
    exact e.2.2.2 x hx y hy hadj
  · intro hne
    obtain ⟨x', y', hne', hnadj⟩ := SimpleGraph.ne_top_iff_exists_not_adj.mp hne
    exact ⟨mkNonIsolatedNonEdge (fun h ↦ hne' (Subtype.ext h)) x'.2 y'.2 hnadj⟩

private lemma three_le_card_nonIsolatedVert {V : Type u} [Fintype V] (G : SimpleGraph V)
    (hnc : Nonempty (NonIsolatedNonEdge G)) : 3 ≤ Fintype.card (NonIsolatedVert G) := by
  classical
  obtain ⟨e⟩ := hnc
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by rw [e.2.1]; decide : 1 < e.1.card)
  obtain ⟨z, hxz⟩ := G.exists_adj_iff_not_isIsolated.mpr (e.2.2.1 x hx)
  let x' : NonIsolatedVert G := ⟨x, e.2.2.1 x hx⟩
  let y' : NonIsolatedVert G := ⟨y, e.2.2.1 y hy⟩
  let z' : NonIsolatedVert G := ⟨z, hxz.not_isIsolated_right⟩
  have hx'y' : x' ≠ y' := fun h ↦ hxy (congrArg Subtype.val h)
  have hx'z' : x' ≠ z' := fun h ↦ hxz.ne' (congrArg Subtype.val h).symm
  have hy'z' : y' ≠ z' := fun h ↦
    e.2.2.2 x hx y hy (by rw [show y = z from congrArg Subtype.val h]; exact hxz)
  have hcard : ({x', y', z'} : Finset (NonIsolatedVert G)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hx'y', hx'z']), Finset.card_pair hy'z']
  rw [← hcard]; exact Finset.card_le_univ _

private structure Case2Choice {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) where
  enum : Fin (Fintype.card (NonIsolatedVert G)) ≃ NonIsolatedVert G
  owner : NonIsolatedNonEdge G → NonIsolatedVert G
  owner_notMem : ∀ e : NonIsolatedNonEdge G, (owner e).1 ∉ e.1
  exists_mate_of_universal : ∀ u : NonIsolatedVert G,
    (G.induce {v : V | ¬ G.IsIsolated v}).IsUniversal u →
    ∃ w : NonIsolatedVert G, w ≠ u ∧ (enum.symm w).1 / 2 = (enum.symm u).1 / 2
  mate_mem_of_owner_universal : ∀ u : NonIsolatedVert G,
    (G.induce {v : V | ¬ G.IsIsolated v}).IsUniversal u →
    ∀ w : NonIsolatedVert G, w ≠ u → (enum.symm w).1 / 2 = (enum.symm u).1 / 2 →
    ∀ e : NonIsolatedNonEdge G, owner e = u → w.1 ∈ e.1

private lemma mem_nonUniversal_of_mem_nonEdge {V : Type u} {G : SimpleGraph V}
    (e : NonIsolatedNonEdge G) {x : V} (hx : x ∈ e.1) :
    ¬ (G.induce {v : V | ¬ G.IsIsolated v}).IsUniversal ⟨x, e.2.2.1 x hx⟩ := by
  obtain ⟨y, hy, hyx⟩ := Finset.exists_mem_ne (by rw [e.2.1]; decide : 1 < e.1.card) x
  intro huniv
  exact e.2.2.2 x hx y hy (@huniv ⟨y, e.2.2.1 y hy⟩ (fun h ↦ hyx (congrArg Subtype.val h).symm))

private noncomputable def chooseCase2Choice {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hnc : Nonempty (NonIsolatedNonEdge G)) : Case2Choice G := by
  classical
  let n := Fintype.card (NonIsolatedVert G)
  have hn3 : 3 ≤ n := three_le_card_nonIsolatedVert G hnc
  let G' : SimpleGraph (NonIsolatedVert G) := G.induce {v : V | ¬ G.IsIsolated v}
  let R' : Finset (NonIsolatedVert G) := Finset.univ.filter fun u ↦ ¬ G'.IsUniversal u
  let U' : Finset (NonIsolatedVert G) := Finset.univ \ R'
  have hUR_card : U'.card + R'.card = n := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ R'), Finset.card_univ]
  have hR_ge2 : 2 ≤ R'.card := by
    obtain ⟨e₀⟩ := hnc
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by rw [e₀.2.1]; decide : 1 < e₀.1.card)
    let x' : NonIsolatedVert G := ⟨x, e₀.2.2.1 x hx⟩
    let y' : NonIsolatedVert G := ⟨y, e₀.2.2.1 y hy⟩
    have hsub : ({x', y'} : Finset (NonIsolatedVert G)) ⊆ R' := fun z hz ↦ by
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_nonUniversal_of_mem_nonEdge e₀ hx⟩
      · rw [Finset.mem_singleton.mp hz']
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_nonUniversal_of_mem_nonEdge e₀ hy⟩
    simpa [Finset.card_pair (fun h ↦ hxy (congrArg Subtype.val h) : x' ≠ y')] using
      Finset.card_le_card hsub
  by_cases hR3 : 3 ≤ R'.card
  · let eU : Fin U'.card ≃ U' := (Fintype.equivFinOfCardEq (Fintype.card_coe U')).symm
    let eR : Fin R'.card ≃ R' := (Fintype.equivFinOfCardEq (Fintype.card_coe R')).symm
    let eSplit : U' ⊕ R' ≃ NonIsolatedVert G :=
      { toFun := Sum.elim Subtype.val Subtype.val
        invFun := fun u ↦ if h : u ∈ U' then .inl ⟨u, h⟩ else .inr ⟨u, by simpa [U'] using h⟩
        left_inv := by
          rintro (⟨u, hu⟩ | ⟨u, hu⟩); · simp [hu]
          · have huU : u ∉ U' := fun h ↦ (Finset.mem_sdiff.mp h).2 hu; simp [huU]
        right_inv := fun u ↦ by dsimp; split_ifs <;> rfl }
    let enum : Fin n ≃ NonIsolatedVert G :=
      ((Fin.castOrderIso hUR_card).toEquiv.symm.trans finSumFinEquiv.symm).trans
        ((Equiv.sumCongr eU eR).trans eSplit)
    have h_owner_ex : ∀ e : NonIsolatedNonEdge G, ∃ u ∈ R', u.1 ∉ e.1 := fun e ↦ by
      by_contra hall; push Not at hall
      have hsub : R'.image Subtype.val ⊆ e.1 := fun x hx ↦ by
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx; exact hall u hu
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective R' Subtype.val_injective, e.2.1] at hle; omega
    let owner : NonIsolatedNonEdge G → NonIsolatedVert G := fun e ↦ (h_owner_ex e).choose
    refine ⟨enum, owner, fun e ↦ (h_owner_ex e).choose_spec.2, ?_, ?_⟩
    · intro u hu
      have huU : u ∈ U' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, by simpa [R'] using hu⟩
      let i0 : Fin U'.card := eU.symm ⟨u, huU⟩
      have hi_eq : enum.symm u = (Fin.castOrderIso hUR_card).toEquiv
          (finSumFinEquiv (.inl i0)) := by apply enum.injective; simp [enum, eSplit, huU, i0]
      have hi_lt : (enum.symm u).1 < U'.card := by rw [hi_eq]; simp [i0.2]
      let j_val := 2 * ((enum.symm u).1 / 2) + (1 - (enum.symm u).1 % 2)
      let j : Fin n := ⟨j_val, by dsimp [j_val]; omega⟩
      refine ⟨enum j, fun h ↦ ?_, by simp [j, j_val]; omega⟩
      have hv := congrArg Fin.val (enum.injective (by simpa using h) : j = enum.symm u)
      dsimp [j, j_val] at hv; omega
    · intro u hu _ _ _ e he
      have hmem : u ∈ R' := he ▸ (h_owner_ex e).choose_spec.1
      exact absurd hmem (by simpa [R'] using hu)
  · have hR2 : R'.card = 2 := by omega
    have hR_ex : ∃ p : NonIsolatedVert G × NonIsolatedVert G,
        p.1 ≠ p.2 ∧ R' = {p.1, p.2} := by
      obtain ⟨a, b, hab, hEq⟩ := Finset.card_eq_two.mp hR2; exact ⟨(a, b), hab, hEq⟩
    let x₀ := hR_ex.choose.1; let y₀ := hR_ex.choose.2
    have hx₀y₀ : x₀ ≠ y₀ := hR_ex.choose_spec.1; have hR_eq : R' = {x₀, y₀} := hR_ex.choose_spec.2
    have hx₀R : x₀ ∈ R' := by rw [hR_eq]; exact Finset.mem_insert_self x₀ {y₀}
    have hy₀R : y₀ ∈ R' := by rw [hR_eq]; simp
    have hUne : U'.Nonempty := Finset.card_pos.mp (by omega : 0 < U'.card)
    let u₀ := hUne.choose; have hu₀U : u₀ ∈ U' := hUne.choose_spec
    have hu₀R : u₀ ∉ R' := (Finset.mem_sdiff.mp hu₀U).2
    have hu₀x₀ : u₀ ≠ x₀ := fun h ↦ hu₀R (h ▸ hx₀R); have hu₀y₀ : u₀ ≠ y₀ := fun h ↦ hu₀R (h ▸ hy₀R)
    let U₀ := U'.erase u₀
    have hU₀_card : U₀.card + 1 = U'.card := Finset.card_erase_add_one hu₀U
    have h_total : 2 + (U₀.card + 1) = n := by omega
    have hu₀_notU₀ : u₀ ∉ U₀ := Finset.notMem_erase u₀ U'
    have hx₀_notU₀ : x₀ ∉ U₀ := fun h ↦ (Finset.mem_sdiff.mp (Finset.erase_subset _ _ h)).2 hx₀R
    have hy₀_notU₀ : y₀ ∉ U₀ := fun h ↦ (Finset.mem_sdiff.mp (Finset.erase_subset _ _ h)).2 hy₀R
    let eU₀ : Fin U₀.card ≃ U₀ := (Fintype.equivFinOfCardEq (Fintype.card_coe U₀)).symm
    let eBody : Fin 2 ⊕ (Fin U₀.card ⊕ Fin 1) ≃ NonIsolatedVert G :=
      { toFun := fun s ↦ match s with
          | .inl ⟨0, _⟩ => u₀ | .inl ⟨1, _⟩ => x₀
          | .inr (.inl j) => (eU₀ j).1 | .inr (.inr _) => y₀
        invFun := fun z ↦
          if z = u₀ then .inl 0 else if z = x₀ then .inl 1
          else if hz : z ∈ U₀ then .inr (.inl (eU₀.symm ⟨z, hz⟩)) else .inr (.inr 0)
        left_inv := fun s ↦ by
          rcases s with i | (j | k)
          · fin_cases i <;> simp [hu₀x₀.symm]
          · have hjU₀ : (eU₀ j).1 ∈ U₀ := (eU₀ j).2
            have h1 : (eU₀ j).1 ≠ u₀ := fun h ↦ hu₀_notU₀ (h ▸ hjU₀)
            have h2 : (eU₀ j).1 ≠ x₀ := fun h ↦ hx₀_notU₀ (h ▸ hjU₀)
            simp [h1, h2, hjU₀]
          · fin_cases k; simp [hu₀y₀.symm, hx₀y₀.symm, hy₀_notU₀]
        right_inv := fun z ↦ by
          dsimp; split_ifs with h1 h2 h3
          · exact h1.symm
          · exact h2.symm
          · exact congrArg Subtype.val (eU₀.apply_symm_apply ⟨z, h3⟩)
          · have hzR : z ∈ R' := by
              by_contra hznotR
              exact h3 (Finset.mem_erase.mpr ⟨h1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hznotR⟩⟩)
            rw [hR_eq, Finset.mem_insert, Finset.mem_singleton] at hzR
            rcases hzR with rfl | rfl <;> [exact absurd rfl h2; rfl] }
    let enum : Fin n ≃ NonIsolatedVert G :=
      ((Fin.castOrderIso h_total).toEquiv.symm.trans finSumFinEquiv.symm).trans
        ((Equiv.sumCongr (Equiv.refl (Fin 2)) finSumFinEquiv.symm).trans eBody)
    have henum_zero : enum.symm u₀ = ⟨0, by omega⟩ := by
      apply enum.injective
      have h0 : (Fin.castOrderIso h_total).symm ⟨0, by omega⟩ =
          finSumFinEquiv (.inl (0 : Fin 2)) := Fin.ext rfl
      rw [Equiv.apply_symm_apply]; dsimp [enum]; rw [h0, finSumFinEquiv.symm_apply_apply]; rfl
    have henum_one : enum.symm x₀ = ⟨1, by omega⟩ := by
      apply enum.injective
      have h1 : (Fin.castOrderIso h_total).symm ⟨1, by omega⟩ =
          finSumFinEquiv (.inl (1 : Fin 2)) := Fin.ext rfl
      rw [Equiv.apply_symm_apply]; dsimp [enum]; rw [h1, finSumFinEquiv.symm_apply_apply]; rfl
    have henum_last : enum.symm y₀ = ⟨n - 1, by omega⟩ := by
      apply enum.injective
      have hl : (Fin.castOrderIso h_total).symm ⟨n - 1, by omega⟩ =
          finSumFinEquiv (.inr (finSumFinEquiv (.inr (0 : Fin 1)))) := Fin.ext (by simp; omega)
      rw [Equiv.apply_symm_apply]; dsimp [enum]
      rw [hl, finSumFinEquiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inr,
        finSumFinEquiv.symm_apply_apply]
      rfl
    have h_e_eq_pair : ∀ e : NonIsolatedNonEdge G, x₀.1 ∈ e.1 := fun e ↦ by
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by rw [e.2.1]; decide : 1 < e.1.card)
      have ha'R : (⟨a, e.2.2.1 a ha⟩ : NonIsolatedVert G) ∈ R' :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_nonUniversal_of_mem_nonEdge e ha⟩
      have hb'R : (⟨b, e.2.2.1 b hb⟩ : NonIsolatedVert G) ∈ R' :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_nonUniversal_of_mem_nonEdge e hb⟩
      have ha'b' : (⟨a, e.2.2.1 a ha⟩ : NonIsolatedVert G) ≠ ⟨b, e.2.2.1 b hb⟩ :=
        fun h ↦ hab (congrArg Subtype.val h)
      rw [hR_eq, Finset.mem_insert, Finset.mem_singleton] at ha'R hb'R
      rcases ha'R with ha0 | ha1 <;> rcases hb'R with hb0 | hb1
      · exact absurd (ha0.trans hb0.symm) ha'b'
      · exact (congrArg Subtype.val ha0) ▸ ha
      · exact (congrArg Subtype.val hb0) ▸ hb
      · exact absurd (ha1.trans hb1.symm) ha'b'
    refine ⟨enum, fun _ ↦ u₀, fun e hu_mem ↦ hu₀R (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, mem_nonUniversal_of_mem_nonEdge e hu_mem⟩), ?_, ?_⟩
    · intro u hu
      have huU : u ∈ U' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, by simpa [R'] using hu⟩
      by_cases hu0 : u = u₀
      · subst hu0; refine ⟨x₀, hu₀x₀.symm, ?_⟩; rw [henum_zero, henum_one]; simp
      · have huy₀ : u ≠ y₀ := fun h ↦ (Finset.mem_sdiff.mp huU).2 (h ▸ hy₀R)
        have hne_last : enum.symm u ≠ enum.symm y₀ := fun h ↦ huy₀ (enum.symm.injective h)
        rw [henum_last] at hne_last
        have hi_lt_last : (enum.symm u).1 < n - 1 :=
          lt_of_le_of_ne (by omega) (fun h ↦ hne_last (Fin.ext h))
        let j_val := 2 * ((enum.symm u).1 / 2) + (1 - (enum.symm u).1 % 2)
        let j : Fin n := ⟨j_val, by dsimp [j_val]; omega⟩
        refine ⟨enum j, fun h ↦ ?_, by simp [j, j_val]; omega⟩
        have hv := congrArg Fin.val (enum.injective (by simpa using h) : j = enum.symm u)
        dsimp [j, j_val] at hv; omega
    · intro u _ w hw hwdiv e he
      subst he; rw [henum_zero] at hwdiv
      have hne0 : enum.symm w ≠ enum.symm u₀ := fun h ↦ hw (enum.symm.injective h)
      rw [henum_zero] at hne0
      have hw1 : (enum.symm w).1 = 1 := by
        have hv : (enum.symm w).1 ≠ 0 := fun h ↦ hne0 (Fin.ext h)
        dsimp at hwdiv; omega
      have hw_eq : w = x₀ := enum.symm.injective (by rw [henum_one]; exact Fin.ext hw1)
      rw [hw_eq]; exact h_e_eq_pair e

private noncomputable def case2Adj {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hnc : Nonempty (NonIsolatedNonEdge G)) : Case2Vert G → Case2Vert G → Prop
  | .inl u, .inl v =>
    u ≠ v ∧ (G.IsIsolated u ∨ G.IsIsolated v ∨
      ∃ (hu : ¬ G.IsIsolated u) (hv : ¬ G.IsIsolated v),
        let c := chooseCase2Choice G hnc
        (c.enum.symm ⟨u, hu⟩).1 / 2 ≠ (c.enum.symm ⟨v, hv⟩).1 / 2)
  | .inl z, .inr e =>
    G.IsIsolated z ∨ ∃ hz : ¬ G.IsIsolated z,
      z ∉ e.1 ∧ ⟨z, hz⟩ ≠ (chooseCase2Choice G hnc).owner e
  | .inr e, .inl z =>
    G.IsIsolated z ∨ ∃ hz : ¬ G.IsIsolated z,
      z ∉ e.1 ∧ ⟨z, hz⟩ ≠ (chooseCase2Choice G hnc).owner e
  | .inr _, .inr _ => False

/-- Explicit sharp Case 2 realization graph on `Case2Vert G = V ⊕ NonIsolatedNonEdge G` of order
`n + \overline{m}_{G'} + t` whose fiber partition has coalition graph isomorphic to `G`. -/
noncomputable def case2Graph {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hnc : Nonempty (NonIsolatedNonEdge G)) : SimpleGraph (Case2Vert G) where
  Adj := case2Adj G hnc
  symm := ⟨fun x y hxy ↦ by
    rcases x with u | e <;> rcases y with v | f
    · refine ⟨hxy.1.symm, ?_⟩
      rcases hxy.2 with hu | hv | ⟨hu, hv, hdiv⟩
      · exact Or.inr (Or.inl hu)
      · exact Or.inl hv
      · exact Or.inr (Or.inr ⟨hv, hu, hdiv.symm⟩)
    · exact hxy
    · exact hxy
    · exact hxy⟩
  loopless := ⟨fun x hx ↦ by rcases x with u | e <;> [exact hx.1 rfl; exact hx]⟩

private lemma case2Graph_adj_def {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hnc : Nonempty (NonIsolatedNonEdge G)) (x y : Case2Vert G) :
    (case2Graph G hnc).Adj x y ↔ case2Adj G hnc x y := Iff.rfl

private noncomputable def case2PartIdx {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hnc : Nonempty (NonIsolatedNonEdge G)) : Case2Vert G → V
  | .inl v => v
  | .inr e => (chooseCase2Choice G hnc).owner e |>.1

private noncomputable def case2Fiber {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hnc : Nonempty (NonIsolatedNonEdge G)) (v : V) : Finset (Case2Vert G) := by
  classical exact Finset.univ.filter fun p : Case2Vert G ↦ case2PartIdx G hnc p = v

private lemma mem_case2Fiber_iff {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hnc : Nonempty (NonIsolatedNonEdge G)) (v : V) (p : Case2Vert G) :
    p ∈ case2Fiber G hnc v ↔ case2PartIdx G hnc p = v := by
  classical simp [case2Fiber]

private lemma inl_mem_case2Fiber {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hnc : Nonempty (NonIsolatedNonEdge G)) (v : V) : Sum.inl v ∈ case2Fiber G hnc v := by
  rw [mem_case2Fiber_iff]; rfl

private lemma case2Fiber_nonempty {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hnc : Nonempty (NonIsolatedNonEdge G)) (v : V) : (case2Fiber G hnc v).Nonempty :=
  ⟨.inl v, inl_mem_case2Fiber G hnc v⟩

private lemma case2Fiber_injective {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hnc : Nonempty (NonIsolatedNonEdge G)) : Function.Injective (case2Fiber G hnc) := by
  intro u v huv; exact (mem_case2Fiber_iff G hnc v (.inl u)).mp (huv ▸ inl_mem_case2Fiber G hnc u)

private lemma case2Fiber_eq_singleton_of_isIsolated {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hnc : Nonempty (NonIsolatedNonEdge G)) {w : V} (hw : G.IsIsolated w) :
    case2Fiber G hnc w = {.inl w} := by
  ext p; rw [mem_case2Fiber_iff, Finset.mem_singleton]
  rcases p with v | e
  · simp [case2PartIdx, eq_comm]
  · simp only [case2PartIdx, reduceCtorEq, iff_false]
    intro heq; exact ((chooseCase2Choice G hnc).owner e).2 (heq ▸ hw)

/-- Explicit coalition partition `case2Partition G hnc` of `case2Graph G hnc` into the fibers of
`case2PartIdx G hnc` indexed by `V`. -/
noncomputable def case2Partition {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hnc : Nonempty (NonIsolatedNonEdge G)) :
    Finpartition (Finset.univ : Finset (Case2Vert G)) where
  parts := Finset.univ.image (case2Fiber G hnc)
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]; intro A hA B hB hAB
    rw [Finset.mem_coe, Finset.mem_image] at hA hB
    obtain ⟨u, _, rfl⟩ := hA; obtain ⟨v, _, rfl⟩ := hB
    refine Finset.disjoint_left.mpr fun p hpu hpv ↦ hAB (congrArg (case2Fiber G hnc) ?_)
    change p ∈ case2Fiber G hnc u at hpu; change p ∈ case2Fiber G hnc v at hpv
    rw [mem_case2Fiber_iff] at hpu hpv; exact hpu.symm.trans hpv
  sup_parts := by ext p; simp [mem_case2Fiber_iff]
  bot_notMem := by
    simp only [Finset.bot_eq_empty, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun v ↦ (case2Fiber_nonempty G hnc v).ne_empty

private lemma mem_parts_case2Partition_iff {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hnc : Nonempty (NonIsolatedNonEdge G)) (A : Finset (Case2Vert G)) :
    A ∈ (case2Partition G hnc).parts ↔ ∃ v : V, case2Fiber G hnc v = A := by
  simp [case2Partition]

private noncomputable def case2PartsEquiv {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hnc : Nonempty (NonIsolatedNonEdge G)) :
    V ≃ (case2Partition G hnc).parts where
  toFun v := ⟨case2Fiber G hnc v, (mem_parts_case2Partition_iff G hnc _).mpr ⟨v, rfl⟩⟩
  invFun A := ((mem_parts_case2Partition_iff G hnc A.1).mp A.2).choose
  left_inv v := case2Fiber_injective G hnc
    ((mem_parts_case2Partition_iff G hnc (case2Fiber G hnc v)).mp
      ((mem_parts_case2Partition_iff G hnc _).mpr ⟨v, rfl⟩)).choose_spec
  right_inv A := Subtype.ext ((mem_parts_case2Partition_iff G hnc A.1).mp A.2).choose_spec

private lemma isDominatingSet_case2Fiber_of_isIsolated {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hnc : Nonempty (NonIsolatedNonEdge G)) {w : V} (hw : G.IsIsolated w) :
    (case2Graph G hnc).IsDominatingSet (case2Fiber G hnc w : Set (Case2Vert G)) := by
  rw [case2Fiber_eq_singleton_of_isIsolated hnc hw, SimpleGraph.isDominatingSet_iff]; intro p hp
  have hne : p ≠ Sum.inl w := by simpa using hp
  refine ⟨.inl w, by simp, ?_⟩; rw [case2Graph_adj_def]
  rcases p with v | e
  · exact ⟨fun h ↦ hne (congrArg Sum.inl h), Or.inr (Or.inl hw)⟩
  · exact Or.inl hw

private lemma not_isDominatingSet_case2Fiber_of_not_isIsolated {V : Type u} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} (hnc : Nonempty (NonIsolatedNonEdge G))
    {u : V} (hu : ¬ G.IsIsolated u) :
    ¬ (case2Graph G hnc).IsDominatingSet (case2Fiber G hnc u : Set (Case2Vert G)) := by
  classical
  let c := chooseCase2Choice G hnc
  let G' : SimpleGraph (NonIsolatedVert G) := G.induce {v : V | ¬ G.IsIsolated v}
  let u' : NonIsolatedVert G := ⟨u, hu⟩
  by_cases huniv : G'.IsUniversal u'
  · obtain ⟨w', hw'u', hw'div⟩ := c.exists_mate_of_universal u' huniv; intro hdom
    have hw_not : (Sum.inl w'.1 : Case2Vert G) ∉ (case2Fiber G hnc u : Set (Case2Vert G)) := by
      rw [Finset.mem_coe, mem_case2Fiber_iff]; exact fun h ↦ hw'u' (Subtype.ext h)
    obtain ⟨q, hq, hadj⟩ := (SimpleGraph.isDominatingSet_iff _ _).mp hdom (.inl w'.1) hw_not
    rw [Finset.mem_coe, mem_case2Fiber_iff] at hq; rw [case2Graph_adj_def] at hadj
    rcases q with z | e
    · have hzu : z = u := hq; subst hzu
      rcases hadj.2 with hw'iso | huiso | ⟨_, _, hdiv⟩
      · exact w'.2 hw'iso
      · exact hu huiso
      · exact hdiv hw'div
    · have hw_mem := c.mate_mem_of_owner_universal u' huniv w' hw'u' hw'div e (Subtype.ext hq)
      rcases hadj with hw'iso | ⟨_, hnot, _⟩ <;> [exact w'.2 hw'iso; exact hnot hw_mem]
  · change ¬ ∀ w' : NonIsolatedVert G, u' ≠ w' → G'.Adj u' w' at huniv; push Not at huniv
    obtain ⟨z', hz'u', hnadj⟩ := huniv
    let e := mkNonIsolatedNonEdge (fun h ↦ hz'u' (Subtype.ext h)) hu z'.2 hnadj
    have hu_mem_e : u ∈ e.1 := Finset.mem_insert_self u {z'.1}
    have he_not : (Sum.inr e : Case2Vert G) ∉ (case2Fiber G hnc u : Set (Case2Vert G)) := by
      rw [Finset.mem_coe, mem_case2Fiber_iff]; intro heq
      change (c.owner e).1 = u at heq; exact c.owner_notMem e (heq ▸ hu_mem_e)
    intro hdom
    obtain ⟨q, hq, hadj⟩ := (SimpleGraph.isDominatingSet_iff _ _).mp hdom (.inr e) he_not
    rw [Finset.mem_coe, mem_case2Fiber_iff] at hq; rw [case2Graph_adj_def] at hadj
    rcases q with z | f
    · have hzu : z = u := hq; subst hzu
      rcases hadj with hiso | ⟨_, hnot, _⟩ <;> [exact hu hiso; exact hnot hu_mem_e]
    · exact hadj

private lemma isDominatingSet_union_case2Fiber_iff {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hnc : Nonempty (NonIsolatedNonEdge G)) {x y : V}
    (hx : ¬ G.IsIsolated x) (hy : ¬ G.IsIsolated y) (hxy : x ≠ y) :
    (case2Graph G hnc).IsDominatingSet
      ((case2Fiber G hnc x : Set (Case2Vert G)) ∪ (case2Fiber G hnc y : Set (Case2Vert G))) ↔
      G.Adj x y := by
  classical
  let c := chooseCase2Choice G hnc
  constructor
  · intro hdom; by_contra hnadj
    let e := mkNonIsolatedNonEdge hxy hx hy hnadj
    have hx_mem : x ∈ e.1 := Finset.mem_insert_self x {y}
    have hy_mem : y ∈ e.1 := Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
    have he_not : (Sum.inr e : Case2Vert G) ∉
        ((case2Fiber G hnc x : Set (Case2Vert G)) ∪ (case2Fiber G hnc y : Set (Case2Vert G))) := by
      rintro (hmx | hmy) <;> rw [Finset.mem_coe, mem_case2Fiber_iff] at *
      · change (c.owner e).1 = x at hmx; exact c.owner_notMem e (hmx ▸ hx_mem)
      · change (c.owner e).1 = y at hmy; exact c.owner_notMem e (hmy ▸ hy_mem)
    obtain ⟨q, hq, hadj⟩ := (SimpleGraph.isDominatingSet_iff _ _).mp hdom (.inr e) he_not
    rw [case2Graph_adj_def] at hadj
    rcases q with z | f
    · have hzx : z = x ∨ z = y := by
        rcases hq with hqx | hqy <;> rw [Finset.mem_coe, mem_case2Fiber_iff] at *
        · exact Or.inl hqx
        · exact Or.inr hqy
      rcases hzx with rfl | rfl <;> rcases hadj with hiso | ⟨_, hnot, _⟩ <;>
        first | exact hx hiso | exact hy hiso | exact hnot hx_mem | exact hnot hy_mem
    · exact hadj
  · intro hadj; rw [SimpleGraph.isDominatingSet_iff]; intro p hp
    rcases p with z | e
    · by_cases hz : G.IsIsolated z
      · refine ⟨.inl x, Or.inl (inl_mem_case2Fiber G hnc x), ?_⟩
        rw [case2Graph_adj_def]; exact ⟨fun h ↦ hx (h ▸ hz), Or.inl hz⟩
      · have hzx : z ≠ x := fun h ↦ hp (Or.inl (h ▸ inl_mem_case2Fiber G hnc x))
        have hzy : z ≠ y := fun h ↦ hp (Or.inr (h ▸ inl_mem_case2Fiber G hnc y))
        by_cases hdiv : (c.enum.symm ⟨z, hz⟩).1 / 2 ≠ (c.enum.symm ⟨x, hx⟩).1 / 2
        · exact ⟨.inl x, Or.inl (inl_mem_case2Fiber G hnc x),
            ⟨hzx, Or.inr (Or.inr ⟨hz, hx, hdiv⟩)⟩⟩
        · push Not at hdiv
          refine ⟨.inl y, Or.inr (inl_mem_case2Fiber G hnc y),
            ⟨hzy, Or.inr (Or.inr ⟨hz, hy, fun hdiv_y ↦ ?_⟩)⟩⟩
          dsimp only [c] at hdiv hdiv_y
          have hzx_mod : ((chooseCase2Choice G hnc).enum.symm ⟨z, hz⟩).1 % 2 ≠
              ((chooseCase2Choice G hnc).enum.symm ⟨x, hx⟩).1 % 2 := fun hm ↦ by
            have hidx : (chooseCase2Choice G hnc).enum.symm ⟨z, hz⟩ =
                (chooseCase2Choice G hnc).enum.symm ⟨x, hx⟩ := Fin.ext (by omega)
            exact hzx (congrArg Subtype.val ((chooseCase2Choice G hnc).enum.symm.injective hidx))
          have hzy_mod : ((chooseCase2Choice G hnc).enum.symm ⟨z, hz⟩).1 % 2 ≠
              ((chooseCase2Choice G hnc).enum.symm ⟨y, hy⟩).1 % 2 := fun hm ↦ by
            have hidx : (chooseCase2Choice G hnc).enum.symm ⟨z, hz⟩ =
                (chooseCase2Choice G hnc).enum.symm ⟨y, hy⟩ := Fin.ext (by omega)
            exact hzy (congrArg Subtype.val ((chooseCase2Choice G hnc).enum.symm.injective hidx))
          have hxy_idx : (chooseCase2Choice G hnc).enum.symm ⟨x, hx⟩ =
              (chooseCase2Choice G hnc).enum.symm ⟨y, hy⟩ := Fin.ext (by omega)
          exact hxy (congrArg Subtype.val ((chooseCase2Choice G hnc).enum.symm.injective hxy_idx))
    · have hown_x : (⟨x, hx⟩ : NonIsolatedVert G) ≠ c.owner e := fun h ↦
        hp (Or.inl ((mem_case2Fiber_iff G hnc x (.inr e)).mpr (congrArg Subtype.val h).symm))
      have hown_y : (⟨y, hy⟩ : NonIsolatedVert G) ≠ c.owner e := fun h ↦
        hp (Or.inr ((mem_case2Fiber_iff G hnc y (.inr e)).mpr (congrArg Subtype.val h).symm))
      by_cases hxe : x ∈ e.1
      · exact ⟨.inl y, Or.inr (inl_mem_case2Fiber G hnc y),
          Or.inr ⟨hy, fun hy_mem ↦ e.2.2.2 x hxe y hy_mem hadj, hown_y⟩⟩
      · exact ⟨.inl x, Or.inl (inl_mem_case2Fiber G hnc x), Or.inr ⟨hx, hxe, hown_x⟩⟩

private lemma isCoalition_case2Fiber_iff {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hnc : Nonempty (NonIsolatedNonEdge G)) (x y : V) :
    (case2Graph G hnc).IsCoalition
      (case2Fiber G hnc x : Set (Case2Vert G))
      (case2Fiber G hnc y : Set (Case2Vert G)) ↔ G.Adj x y := by
  rw [SimpleGraph.isCoalition_iff]
  constructor
  · rintro ⟨hdisj, hnx, hny, hdom⟩
    have hx : ¬ G.IsIsolated x := fun h ↦ hnx (isDominatingSet_case2Fiber_of_isIsolated hnc h)
    have hy : ¬ G.IsIsolated y := fun h ↦ hny (isDominatingSet_case2Fiber_of_isIsolated hnc h)
    have hxy : x ≠ y := fun heq ↦ by
      subst heq; exact Set.disjoint_left.mp hdisj (inl_mem_case2Fiber G hnc x)
        (inl_mem_case2Fiber G hnc x)
    exact (isDominatingSet_union_case2Fiber_iff hnc hx hy hxy).mp hdom
  · intro hadj
    have hdisj : Disjoint (case2Fiber G hnc x : Set (Case2Vert G)) (case2Fiber G hnc y) := by
      rw [Finset.disjoint_coe]; refine Finset.disjoint_left.mpr fun p hpx hpy ↦ hadj.ne ?_
      rw [mem_case2Fiber_iff] at hpx hpy; exact hpx.symm.trans hpy
    exact ⟨hdisj, not_isDominatingSet_case2Fiber_of_not_isIsolated hnc hadj.not_isIsolated_left,
      not_isDominatingSet_case2Fiber_of_not_isIsolated hnc hadj.not_isIsolated_right,
      (isDominatingSet_union_case2Fiber_iff hnc hadj.not_isIsolated_left
        hadj.not_isIsolated_right hadj.ne).mpr hadj⟩

/-- `case2Partition G hnc` is a coalition partition of `case2Graph G hnc`. -/
theorem isCoalitionPartition_case2Partition {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hnc : Nonempty (NonIsolatedNonEdge G)) :
    (case2Graph G hnc).IsCoalitionPartition (case2Partition G hnc) := by
  rw [SimpleGraph.isCoalitionPartition_iff]
  refine ⟨fun A hA hnA ↦ ?_, fun A hA hdomA ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := (mem_parts_case2Partition_iff G hnc A).mp hA
    have hu : ¬ G.IsIsolated u := fun h ↦ hnA (isDominatingSet_case2Fiber_of_isIsolated hnc h)
    obtain ⟨v, hadj⟩ := G.exists_adj_iff_not_isIsolated.mpr hu
    exact ⟨case2Fiber G hnc v, (mem_parts_case2Partition_iff G hnc _).mpr ⟨v, rfl⟩,
      (isCoalition_case2Fiber_iff hnc u v).mpr hadj⟩
  · obtain ⟨w, rfl⟩ := (mem_parts_case2Partition_iff G hnc A).mp hA
    by_cases hw : G.IsIsolated w
    · rw [case2Fiber_eq_singleton_of_isIsolated hnc hw, Finset.card_singleton]
    · exact absurd hdomA (not_isDominatingSet_case2Fiber_of_not_isIsolated hnc hw)

/-- Explicit graph isomorphism identifying the coalition graph `(case2Graph G hnc).coalitionGraph
(case2Partition G hnc)` with `G`. -/
noncomputable def case2CoalitionGraphIso {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hnc : Nonempty (NonIsolatedNonEdge G)) :
    (case2Graph G hnc).coalitionGraph (case2Partition G hnc) ≃g G :=
  ⟨(case2PartsEquiv G hnc).symm, by
    intro A B; obtain ⟨x, rfl⟩ := (case2PartsEquiv G hnc).surjective A
    obtain ⟨y, rfl⟩ := (case2PartsEquiv G hnc).surjective B
    simp only [Equiv.symm_apply_apply, SimpleGraph.coalitionGraph_adj_iff]
    exact (isCoalition_case2Fiber_iff hnc x y).symm⟩

private lemma card_isolated_eq_ncard {V : Type u} (G : SimpleGraph V)
    [Fintype {v : V // G.IsIsolated v}] :
    Fintype.card {v : V // G.IsIsolated v} = {v : V | G.IsIsolated v}.ncard := by
  change Fintype.card ↥{v : V | G.IsIsolated v} = _
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

/-- Order of `Case2Vert G`:
`Fintype.card (NonIsolatedVert G) + Fintype.card (NonIsolatedNonEdge G) +
{v : V | G.IsIsolated v}.ncard`. -/
theorem card_case2Vert {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    Fintype.card (Case2Vert G) =
      Fintype.card (NonIsolatedVert G) + Fintype.card (NonIsolatedNonEdge G) +
        {v : V | G.IsIsolated v}.ncard := by
  classical
  have hV : Fintype.card V =
      Fintype.card (NonIsolatedVert G) + Fintype.card {v : V // G.IsIsolated v} := by
    rw [Fintype.card_subtype_compl]
    have hle := Fintype.card_subtype_le (fun v : V ↦ G.IsIsolated v); omega
  rw [Fintype.card_sum, hV, card_isolated_eq_ncard]; ring

/-- Filter form of `card_case2Vert` for a decidable predicate on isolated vertices. -/
theorem card_case2Vert_filter {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidablePred G.IsIsolated] :
    Fintype.card (Case2Vert G) =
      Fintype.card (NonIsolatedVert G) + Fintype.card (NonIsolatedNonEdge G) +
        (Finset.univ.filter fun v : V ↦ G.IsIsolated v).card := by
  rw [card_case2Vert, ← Fintype.card_subtype, card_isolated_eq_ncard]

private def generalCocktailFin (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i.1 / 2 ≠ j.1 / 2
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h rfl⟩

private instance instDecidableRelGeneralCocktailFinAdj (n : ℕ) :
    DecidableRel (generalCocktailFin n).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.1 / 2 ≠ v.1 / 2))

private lemma two_mul_choose_two_loc (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd

private lemma card_edgeFinset_generalCocktailFin (n : ℕ) :
    (generalCocktailFin n).edgeFinset.card = n.choose 2 - n / 2 := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · let e : generalCocktailFin (2 * k) ≃g cocktailPartyFin k :=
      ⟨Equiv.refl _, fun {u v} ↦ (cocktailPartyFin_adj_iff u v).symm⟩
    have hmul : 2 * k / 2 = k := by omega
    rw [e.card_edgeFinset_eq, hmul, card_edgeFinset_cocktailPartyFin_from_even]
  · let e : generalCocktailFin (2 * k + 1) ≃g
        (cocktailPartyFin k).join (⊤ : SimpleGraph (Fin 1)) :=
      { toFun := fun i ↦ if hi : i.1 < 2 * k then .inl ⟨i.1, hi⟩ else .inr 0
        invFun := fun p ↦ match p with | .inl u => ⟨u.1, by omega⟩ | .inr _ => ⟨2 * k, by omega⟩
        left_inv := fun i ↦ by
          have hi_lt := i.2; dsimp; split_ifs with hi
          · ext; rfl
          · change (⟨2 * k, by omega⟩ : Fin (2 * k + 1)) = i; ext; dsimp; omega
        right_inv := fun p ↦ by
          rcases p with u | j
          · simp [u.2]
          · obtain rfl : j = 0 := Subsingleton.elim j 0; simp
        map_rel_iff' := fun {i j} ↦ by
          dsimp; split_ifs with hi hj hj'
          · exact (cocktailPartyFin_adj_iff ⟨i.1, hi⟩ ⟨j.1, hj⟩).symm
          · simp only [SimpleGraph.join_adj_inl_inr, true_iff]; change i.1 / 2 ≠ j.1 / 2; omega
          · simp only [SimpleGraph.join_adj_inr_inl, true_iff]; change i.1 / 2 ≠ j.1 / 2; omega
          · simp only [SimpleGraph.join_adj_inr, SimpleGraph.top_adj, ne_eq, not_true_eq_false]
            rw [false_iff]; change ¬ (i.1 / 2 ≠ j.1 / 2); omega }
    have hcard := e.card_edgeFinset_eq
    rw [SimpleGraph.card_edgeFinset_join, card_edgeFinset_cocktailPartyFin_from_even,
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two] at hcard
    simp only [Fintype.card_fin, mul_one] at hcard
    have h12 : Nat.choose 1 2 = 0 := rfl; have hdiv : (2 * k + 1) / 2 = k := by omega
    have hch : (2 * k + 1).choose 2 = (2 * k).choose 2 + 2 * k := by
      have h1 : 2 * (2 * k + 1).choose 2 = 2 * ((2 * k).choose 2 + 2 * k) := by
        rw [two_mul_choose_two_loc, mul_add, two_mul_choose_two_loc]
        rcases k with _ | k'
        · simp
        · zify [(by omega : 1 ≤ 2 * (k' + 1)), (by omega : 1 ≤ 2 * (k' + 1) + 1)]; ring
      omega
    have hk_le : k ≤ (2 * k).choose 2 := by
      have h1 : 2 * k ≤ 2 * (2 * k).choose 2 := by
        rw [two_mul_choose_two_loc]; rcases k with _ | k'
        · simp
        · exact Nat.le_mul_of_pos_right _ (by omega)
      omega
    rw [hdiv, hch, hcard, h12]; omega

private noncomputable def case2CoreGraph {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hnc : Nonempty (NonIsolatedNonEdge G)) :
    SimpleGraph (NonIsolatedVert G ⊕ NonIsolatedNonEdge G) where
  Adj x y :=
    let c := chooseCase2Choice G hnc
    match x, y with
    | .inl u, .inl v => (c.enum.symm u).1 / 2 ≠ (c.enum.symm v).1 / 2
    | .inl z, .inr e => z.1 ∉ e.1 ∧ z ≠ c.owner e
    | .inr e, .inl z => z.1 ∉ e.1 ∧ z ≠ c.owner e
    | .inr _, .inr _ => False
  symm := ⟨fun x y hxy ↦ by rcases x with u | e <;> rcases y with v | f <;> simp_all [ne_comm]⟩
  loopless := ⟨fun x hx ↦ by rcases x with u | e <;> [exact hx rfl; exact hx]⟩

private noncomputable def case2IsoCoreJoin {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hnc : Nonempty (NonIsolatedNonEdge G)) :
    case2Graph G hnc ≃g
      (case2CoreGraph G hnc).join (⊤ : SimpleGraph {v : V // G.IsIsolated v}) := by
  classical
  exact
    { toFun := fun p ↦ match p with
        | .inl v => if hv : G.IsIsolated v then .inr ⟨v, hv⟩ else .inl (.inl ⟨v, hv⟩)
        | .inr e => .inl (.inr e)
      invFun := fun q ↦ match q with
        | .inl (.inl u) => .inl u.1 | .inl (.inr e) => .inr e | .inr w => .inl w.1
      left_inv := fun p ↦ by rcases p with v | e <;> [dsimp; rfl]; split_ifs <;> rfl
      right_inv := fun q ↦ by
        rcases q with (u | e) | w
        · dsimp; rw [dite_eq_right (fun h ↦ absurd h u.2)]
        · rfl
        · dsimp; rw [dite_eq_left w.2]
      map_rel_iff' := fun {x y} ↦ by
        rcases x with u | e <;> rcases y with v | f
        · dsimp; split_ifs with hu hv hv'
          · simp only [SimpleGraph.join_adj_inr, SimpleGraph.top_adj, case2Graph_adj_def,
              case2Adj, ne_eq, Subtype.mk.injEq]
            exact ⟨fun h ↦ ⟨h, Or.inl hu⟩, fun h ↦ h.1⟩
          · simp only [SimpleGraph.join_adj_inr_inl, case2Graph_adj_def, case2Adj, true_iff]
            exact ⟨fun h ↦ hv (h ▸ hu), Or.inl hu⟩
          · simp only [SimpleGraph.join_adj_inl_inr, case2Graph_adj_def, case2Adj, true_iff]
            exact ⟨fun h ↦ hu (h.symm ▸ hv'), Or.inr (Or.inl hv')⟩
          · simp only [SimpleGraph.join_adj_inl, case2Graph_adj_def, case2Adj, case2CoreGraph]
            exact ⟨fun h ↦ ⟨fun heq ↦ h (by subst heq; rfl), Or.inr (Or.inr ⟨hu, hv', h⟩)⟩,
              fun ⟨_, h⟩ ↦ h.elim (fun hi ↦ absurd hi hu)
                (fun h' ↦ h'.elim (fun hi ↦ absurd hi hv') (fun ⟨_, _, hd⟩ ↦ hd))⟩
        · dsimp; split_ifs with hu
          · simp [case2Graph_adj_def, case2Adj, hu]
          · simp only [SimpleGraph.join_adj_inl, case2Graph_adj_def, case2Adj, case2CoreGraph]
            exact ⟨fun h ↦ Or.inr ⟨hu, h⟩,
              fun h ↦ h.elim (fun hi ↦ absurd hi hu) (fun ⟨_, hh⟩ ↦ hh)⟩
        · dsimp; split_ifs with hv
          · simp [case2Graph_adj_def, case2Adj, hv]
          · simp only [SimpleGraph.join_adj_inl, case2Graph_adj_def, case2Adj, case2CoreGraph]
            exact ⟨fun h ↦ Or.inr ⟨hv, h⟩,
              fun h ↦ h.elim (fun hi ↦ absurd hi hv) (fun ⟨_, hh⟩ ↦ hh)⟩
        · simp [case2Graph_adj_def, case2Adj, case2CoreGraph] }

private lemma card_edgeFinset_case2CoreGraph {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hnc : Nonempty (NonIsolatedNonEdge G))
    [DecidableRel (case2CoreGraph G hnc).Adj] :
    (case2CoreGraph G hnc).edgeFinset.card =
      (Fintype.card (NonIsolatedVert G)).choose 2 -
        Fintype.card (NonIsolatedVert G) / 2 +
        Fintype.card (NonIsolatedNonEdge G) *
          (Fintype.card (NonIsolatedVert G) - 3) := by
  classical
  let c := chooseCase2Choice G hnc
  let n := Fintype.card (NonIsolatedVert G)
  let mBar := Fintype.card (NonIsolatedNonEdge G)
  have h2 := SimpleGraph.two_mul_card_edgeFinset (G := case2CoreGraph G hnc)
  have hfilt : (Finset.univ.filter fun p : (NonIsolatedVert G ⊕ NonIsolatedNonEdge G) ×
      (NonIsolatedVert G ⊕ NonIsolatedNonEdge G) ↦ (case2CoreGraph G hnc).Adj p.1 p.2).card =
      ∑ x : NonIsolatedVert G ⊕ NonIsolatedNonEdge G,
        ∑ y : NonIsolatedVert G ⊕ NonIsolatedNonEdge G,
          if (case2CoreGraph G hnc).Adj x y then 1 else 0 := by
    rw [← Finset.univ_product_univ, Finset.card_filter, Finset.sum_product]
  rw [hfilt, Fintype.sum_sum_type] at h2
  simp_rw [Fintype.sum_sum_type, Finset.sum_add_distrib] at h2
  have h_ll : (∑ u : NonIsolatedVert G, ∑ v : NonIsolatedVert G,
      if (case2CoreGraph G hnc).Adj (.inl u) (.inl v) then 1 else 0) =
      2 * (n.choose 2 - n / 2) := by
    have h_equiv : (∑ u : NonIsolatedVert G, ∑ v : NonIsolatedVert G,
        if (case2CoreGraph G hnc).Adj (.inl u) (.inl v) then 1 else 0) =
        ∑ i : Fin n, ∑ j : Fin n, if (generalCocktailFin n).Adj i j then 1 else 0 :=
      Fintype.sum_equiv c.enum.symm _ _ fun u ↦
        Fintype.sum_equiv c.enum.symm _ _ fun v ↦ if_congr Iff.rfl rfl rfl
    rw [h_equiv, ← Finset.sum_product', ← Finset.card_filter, Finset.univ_product_univ,
      ← SimpleGraph.two_mul_card_edgeFinset, card_edgeFinset_generalCocktailFin]
  have h_rl : ∀ e : NonIsolatedNonEdge G,
      (∑ u : NonIsolatedVert G,
        if (case2CoreGraph G hnc).Adj (.inr e) (.inl u) then 1 else 0) = n - 3 := fun e ↦ by
    rw [← Finset.card_filter]
    let eVerts : Finset (NonIsolatedVert G) := Finset.univ.filter fun u ↦ u.1 ∈ e.1
    have heVerts_card : eVerts.card = 2 := by
      have himg : eVerts.image Subtype.val = e.1 := by
        ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, eVerts]
        exact ⟨fun ⟨u, hu, heq⟩ ↦ heq ▸ hu, fun hx ↦ ⟨⟨x, e.2.2.1 x hx⟩, hx, rfl⟩⟩
      rw [← Finset.card_image_of_injective eVerts Subtype.val_injective, himg, e.2.1]
    let excl : Finset (NonIsolatedVert G) := insert (c.owner e) eVerts
    have hexcl_card : excl.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [eVerts, c.owner_notMem e]), heVerts_card]
    have hcompl : (Finset.univ.filter fun u : NonIsolatedVert G ↦
        (case2CoreGraph G hnc).Adj (.inr e) (.inl u)) = Finset.univ \ excl := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_insert, eVerts, excl, not_or]
      change (u.1 ∉ e.1 ∧ u ≠ c.owner e) ↔ (u ≠ c.owner e ∧ u.1 ∉ e.1); exact and_comm
    rw [hcompl]
    have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ excl)
    rw [Finset.card_univ, hexcl_card] at hadd; omega
  have h_lr : (∑ u : NonIsolatedVert G, ∑ e : NonIsolatedNonEdge G,
      if (case2CoreGraph G hnc).Adj (.inl u) (.inr e) then 1 else 0) = mBar * (n - 3) := by
    rw [Finset.sum_comm]
    have hterm : ∀ e : NonIsolatedNonEdge G, (∑ u : NonIsolatedVert G,
        if (case2CoreGraph G hnc).Adj (.inl u) (.inr e) then 1 else 0) = n - 3 := fun e ↦ by
      simp_rw [(case2CoreGraph G hnc).adj_comm (.inl _) (.inr e)]; exact h_rl e
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul]; rfl
  have h_rl_sum : (∑ e : NonIsolatedNonEdge G, ∑ u : NonIsolatedVert G,
      if (case2CoreGraph G hnc).Adj (.inr e) (.inl u) then 1 else 0) = mBar * (n - 3) := by
    simp_rw [h_rl, Finset.sum_const, Finset.card_univ, smul_eq_mul]; rfl
  have h_rr : (∑ e : NonIsolatedNonEdge G, ∑ f : NonIsolatedNonEdge G,
      if (case2CoreGraph G hnc).Adj (.inr e) (.inr f) then 1 else 0) = 0 := by simp [case2CoreGraph]
  rw [h_ll, h_lr, h_rl_sum, h_rr] at h2; dsimp only [n, mBar] at h2; omega

/-- Exact edge-set cardinality of `case2Graph G hnc`:
`\binom{n}{2} - \lfloor n / 2 \rfloor + \overline{m}_{G'}(n - 3) + t(n + \overline{m}_{G'}) +
\binom{t}{2}`, where `n = Fintype.card (NonIsolatedVert G)`,
`mBar = Fintype.card (NonIsolatedNonEdge G)`, and `t = {v : V | G.IsIsolated v}.ncard`. -/
theorem ncard_edgeSet_case2Graph {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hnc : Nonempty (NonIsolatedNonEdge G)) :
    let n := Fintype.card (NonIsolatedVert G); let mBar := Fintype.card (NonIsolatedNonEdge G)
    let t := {v : V | G.IsIsolated v}.ncard
    (case2Graph G hnc).edgeSet.ncard =
      n.choose 2 - n / 2 + mBar * (n - 3) + t * (n + mBar) + t.choose 2 := by
  classical
  intro n mBar t; let _ : Fintype {v : V // G.IsIsolated v} := Subtype.fintype _
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
    (case2IsoCoreJoin G hnc).card_edgeFinset_eq, SimpleGraph.card_edgeFinset_join,
    card_edgeFinset_case2CoreGraph, SimpleGraph.card_edgeFinset_top_eq_card_choose_two,
    Fintype.card_sum, card_isolated_eq_ncard]
  dsimp only [n, mBar, t]; ring

/-- `edgeFinset.card` form of `ncard_edgeSet_case2Graph` under any `[DecidableRel]` instance on
`(case2Graph G hnc).Adj`. -/
theorem card_edgeFinset_case2Graph {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hnc : Nonempty (NonIsolatedNonEdge G))
    [DecidableRel (case2Graph G hnc).Adj] :
    let n := Fintype.card (NonIsolatedVert G); let mBar := Fintype.card (NonIsolatedNonEdge G)
    let t := {v : V | G.IsIsolated v}.ncard
    (case2Graph G hnc).edgeFinset.card =
      n.choose 2 - n / 2 + mBar * (n - 3) + t * (n + mBar) + t.choose 2 := by
  intro n mBar t; rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
  exact ncard_edgeSet_case2Graph G hnc

end Case2Realization

end Papers.arxiv_2511_21112
