module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Runhua Wang, Qing Ling, Hoi-To Wai, Zhi
   Tian, "Byzantine-Resilient Decentralized Online Resource Allocation", arXiv:2508.08658,
   https://arxiv.org/abs/2508.08658. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_08658.AggregationScc

/-!
# `PropertyOne` for `IOS` and `IOS(ARC)` (`arXiv:2508.08658`, Appendix A-C)

Formalizes the contraction analysis for iterative outlier scissor (`IOS`) and `IOS(ARC)` of
Appendix A-C (`\label{Definition1-IOS}` of Runhua Wang, Qing Ling, Hoi-To Wai, and Zhi Tian,
*Byzantine-Resilient Decentralized Online Resource Allocation*, `arXiv:2508.08658`), under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `iosMaxByzWeight`: maximum weight `∑_{j ∈ S} Etilde i.1 j` over `b i`-element subsets of `N_i`.
- `lemma_ios_contraction`, `lemma_ios_propertyOne`, `iosContractionConst`: base `IOS` contraction
  bound and full `PropertyOne` proof (`15 W / (1 - 3 W)`) when `W_i < 1 / 3` and
  `(N_i \ H).card ≤ b i ≤ N_i.card`.
- `lemma_iosArc_case1`: Case 1 (`‖\bar{λ}_i‖ ≤ C_i`, repaired `S_i^c \ {i}` excluding `i`)
  contraction bound matching `\label{Definition1-IOS}`.
- `iosArcContractionConst`, `lemma_iosArc_propertyOne`: repaired unconditional `PropertyOne` for
  `IOS(ARC)` valid for all `\lambda` when `W_i < 1 / 3`, `(N_i \ H).card ≤ b i ≤ N_i.card`, and
  `b i = 0 ∨ 2 * b i < N_i.card`.

## Formalization notes

- `\label{Definition1-IOS}` (`main.tex:1547-1562`) asserts `E` is doubly stochastic and invokes
  `lemma-AGG-ARC-definition1` in Case 2 (`‖\bar{λ}_i‖ > C_i`) with an unguarded
  `b_i max_{S_i} \tilde{e}` denominator that can become negative when `i` has large self-weight.
  See `ErrataAggregation.lean` and `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2508_08658

open Finset Matrix
open scoped BigOperators InnerProductSpace

/-! ### 1. Combinatorial Weight Helpers for `IOS` -/

section Helpers

private lemma fold_max_zero_nonneg {α : Type*} (s : Finset α) (f : α → ℝ) :
    0 ≤ s.fold max (0 : ℝ) f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
      rw [Finset.fold_insert ha]
      exact ih.trans (le_max_right _ _)

private lemma le_fold_max_zero {α : Type*} (s : Finset α) (f : α → ℝ) {x : α} (hx : x ∈ s) :
    f x ≤ s.fold max (0 : ℝ) f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hx (Finset.notMem_empty _)
  | insert a t ha ih =>
      rw [Finset.fold_insert ha]
      rcases Finset.mem_insert.mp hx with rfl | hxt
      · exact le_max_left _ _
      · exact (ih hxt).trans (le_max_right _ _)

private lemma sum_benignClosedNbrs_eq {V : Type*} [Fintype V] [DecidableEq V]
    {M : Type*} [AddCommMonoid M]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (Etilde : Matrix V V ℝ) (i : ↥H)
    (f : ↥H → M) (hf : ∀ j : ↥H, benignAdjMatrix G H Etilde i j = 0 → f j = 0) :
    ∑ j : ↥H, f j = ∑ j ∈ benignClosedNbrs G H i, f j :=
  (Finset.sum_subset (Finset.subset_univ (benignClosedNbrs G H i)) fun j _ hj ↦
    hf j (benignAdjMatrix_zero_of_notMem G H Etilde hj)).symm

private lemma benignAdjMatrix_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) {Etilde : Matrix V V ℝ}
    (hE : Etilde ∈ Matrix.rowStochastic ℝ V)
    (hpos : ∀ u v : V, 0 < Etilde u v ↔ G.Adj u v ∨ u = v) (i j : ↥H) :
    0 ≤ benignAdjMatrix G H Etilde i j := by
  by_cases hj : j ∈ benignClosedNbrs G H i
  · exact (benignAdjMatrix_pos_of_mem G H hE hpos hj).1.le
  · rw [benignAdjMatrix_zero_of_notMem G H Etilde hj]

private lemma benignVar_nonneg {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) {Etilde : Matrix V V ℝ}
    (hE : Etilde ∈ Matrix.rowStochastic ℝ V)
    (hpos : ∀ u v : V, 0 < Etilde u v ↔ G.Adj u v ∨ u = v)
    (i : ↥H) (lam : ↥H → EuclideanSpace ℝ (Fin d)) :
    0 ≤ ∑ j : ↥H, benignAdjMatrix G H Etilde i j *
      ‖lam j - ∑ k : ↥H, benignAdjMatrix G H Etilde i k • lam k‖ ^ 2 :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (benignAdjMatrix_nonneg G H hE hpos i j) (sq_nonneg _)

private lemma norm_sum_smul_le_mul {α : Type*} {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (s : Finset α) (w : α → ℝ) (v : α → E) (B : ℝ)
    (hw : ∀ x ∈ s, 0 ≤ w x) (hv : ∀ x ∈ s, ‖v x‖ ≤ B) :
    ‖∑ x ∈ s, w x • v x‖ ≤ (∑ x ∈ s, w x) * B := by
  calc ‖∑ x ∈ s, w x • v x‖
      ≤ ∑ x ∈ s, w x * ‖v x‖ := (norm_sum_le s _).trans (Finset.sum_le_sum fun x hx ↦ by
        rw [norm_smul, Real.norm_of_nonneg (hw x hx)])
    _ ≤ ∑ x ∈ s, w x * B := Finset.sum_le_sum fun x hx ↦
        mul_le_mul_of_nonneg_left (hv x hx) (hw x hx)
    _ = (∑ x ∈ s, w x) * B := by rw [← Finset.sum_mul]

/-- Maximum sum of `b i` neighbor weights `\sum_{j ∈ S} Etilde i.1 j` over `S ⊆ N_i` of size
`b i` (`0` if `N_i.powersetCard (b i)` is empty). -/
noncomputable def iosMaxByzWeight {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {H : Finset V} (Etilde : Matrix V V ℝ)
    (b : ↥H → ℕ) (i : ↥H) : ℝ :=
  ((G.neighborFinset i.1).powersetCard (b i)).fold max (0 : ℝ) fun S ↦ ∑ j ∈ S, Etilde i.1 j

theorem iosMaxByzWeight_def {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {H : Finset V} (Etilde : Matrix V V ℝ)
    (b : ↥H → ℕ) (i : ↥H) :
    iosMaxByzWeight G Etilde b i =
      ((G.neighborFinset i.1).powersetCard (b i)).fold max (0 : ℝ) fun S ↦
        ∑ j ∈ S, Etilde i.1 j := rfl

theorem iosMaxByzWeight_nonneg {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {H : Finset V} (Etilde : Matrix V V ℝ)
    (b : ↥H → ℕ) (i : ↥H) : 0 ≤ iosMaxByzWeight G Etilde b i :=
  fold_max_zero_nonneg _ _

theorem sum_le_iosMaxByzWeight {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {H : Finset V} {Etilde : Matrix V V ℝ}
    (hnn : ∀ u v : V, 0 ≤ Etilde u v) {b : ↥H → ℕ} {i : ↥H} {K : Finset V}
    (hK_sub : K ⊆ G.neighborFinset i.1) (hK_card : K.card ≤ b i)
    (hb_card : b i ≤ (G.neighborFinset i.1).card) :
    ∑ j ∈ K, Etilde i.1 j ≤ iosMaxByzWeight G Etilde b i := by
  classical
  let N := G.neighborFinset i.1
  have hrem : b i - K.card ≤ (N \ K).card := by
    have hcard := Finset.card_sdiff_of_subset hK_sub
    have hN : b i ≤ N.card := hb_card
    change (N \ K).card = N.card - K.card at hcard
    omega
  obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hrem
  have hdisj : Disjoint K T :=
    Finset.disjoint_left.mpr fun x hxK hxT ↦ (Finset.mem_sdiff.mp (hT_sub hxT)).2 hxK
  have hKT_sub : K ∪ T ⊆ N := Finset.union_subset hK_sub (hT_sub.trans Finset.sdiff_subset)
  have hKT_card : (K ∪ T).card = b i := by
    rw [Finset.card_union_of_disjoint hdisj, hT_card]; omega
  have hsum_le : ∑ j ∈ K, Etilde i.1 j ≤ ∑ j ∈ K ∪ T, Etilde i.1 j :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ ↦ hnn _ _
  rw [iosMaxByzWeight_def]
  exact hsum_le.trans (le_fold_max_zero (N.powersetCard (b i)) (fun S ↦ ∑ j ∈ S, Etilde i.1 j)
    (Finset.mem_powersetCard.mpr ⟨hKT_sub, hKT_card⟩))

end Helpers

/-! ### 2. Mechanics of `iosRetainedSet` and Weighted Averages -/

section IOSMechanics

private theorem iosWeightedAvg_shift {V : Type*} [DecidableEq V] {d : ℕ}
    (Etilde : Matrix V V ℝ) (i : V) (selfVal : EuclideanSpace ℝ (Fin d))
    (msg : V → EuclideanSpace ℝ (Fin d)) (S : Finset V) (c : EuclideanSpace ℝ (Fin d))
    (hw : ∑ j ∈ S, Etilde i j ≠ 0) :
    iosWeightedAvg Etilde i (selfVal - c) (fun j ↦ msg j - c) S =
      iosWeightedAvg Etilde i selfVal msg S - c := by
  rw [iosWeightedAvg_def, iosWeightedAvg_def]
  have hsplit : ∑ j ∈ S, Etilde i j • (if j = i then selfVal - c else msg j - c) =
      (∑ j ∈ S, Etilde i j • (if j = i then selfVal else msg j)) -
        (∑ j ∈ S, Etilde i j) • c := by
    rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> rw [smul_sub]
  rw [hsplit, smul_sub, ← mul_smul, inv_mul_cancel₀ hw, one_smul]

private theorem iosRetainedSet_shift {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (Etilde : Matrix V V ℝ)
    (hpos : ∀ u v : V, 0 < Etilde u v ↔ G.Adj u v ∨ u = v) (i : ↥H)
    (selfVal : EuclideanSpace ℝ (Fin d)) (msg : V → EuclideanSpace ℝ (Fin d))
    (c : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    iosRetainedSet G H Etilde i (selfVal - c) (fun j ↦ msg j - c) k =
      iosRetainedSet G H Etilde i selfVal msg k := by
  induction k with
  | zero => simp [iosRetainedSet_zero]
  | succ k ih =>
      rw [iosRetainedSet_succ, iosRetainedSet_succ, ih]
      dsimp only
      split_ifs with hne
      · set S := iosRetainedSet G H Etilde i selfVal msg k
        have hw : ∑ j ∈ S, Etilde i.1 j ≠ 0 := by
          have hiS : i.1 ∈ S := self_mem_iosRetainedSet G H Etilde i selfVal msg k
          have hpos_S : ∀ j ∈ S, 0 < Etilde i.1 j := fun j hj ↦ (hpos i.1 j).mpr (by
            rcases Finset.mem_insert.mp
              (iosRetainedSet_subset G H Etilde i selfVal msg k hj) with rfl | hN
            · exact .inr rfl
            · exact .inl ((G.mem_neighborFinset _ _).mp hN))
          have hpos_sum : 0 < ∑ j ∈ S, Etilde i.1 j :=
            Finset.sum_pos' (fun j hj ↦ (hpos_S j hj).le) ⟨i.1, hiS, hpos_S i.1 hiS⟩
          exact hpos_sum.ne'
        rw [iosWeightedAvg_shift Etilde i.1 selfVal msg S c hw]
        simp only [sub_sub_sub_cancel_right]
      · rfl

private theorem iosRetainedSet_mono {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (Etilde : Matrix V V ℝ) (i : ↥H)
    (selfVal : EuclideanSpace ℝ (Fin d)) (msg : V → EuclideanSpace ℝ (Fin d)) :
    ∀ {r s : ℕ}, r ≤ s →
      iosRetainedSet G H Etilde i selfVal msg s ⊆ iosRetainedSet G H Etilde i selfVal msg r := by
  intro r s hrs
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hrs
  induction k with
  | zero => exact Finset.Subset.rfl
  | succ k ih =>
      rw [← add_assoc, iosRetainedSet_succ]; dsimp only
      split_ifs
      · exact (Finset.erase_subset _ _).trans (ih (Nat.le_add_right r k))
      · exact ih (Nat.le_add_right r k)

private theorem iosRetainedSet_card {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (Etilde : Matrix V V ℝ) (i : ↥H)
    (selfVal : EuclideanSpace ℝ (Fin d)) (msg : V → EuclideanSpace ℝ (Fin d)) :
    ∀ k ≤ (G.neighborFinset i.1).card,
      (iosRetainedSet G H Etilde i selfVal msg k).card = (G.neighborFinset i.1).card + 1 - k := by
  intro k hk
  induction k with
  | zero =>
      rw [iosRetainedSet_zero, Finset.card_insert_of_notMem (G.notMem_neighborFinset_self i.1)]
      omega
  | succ k ih =>
      have hk' := ih (Nat.le_of_succ_le hk)
      let S := iosRetainedSet G H Etilde i selfVal msg k
      change S.card = (G.neighborFinset i.1).card + 1 - k at hk'
      have hiS : i.1 ∈ S := self_mem_iosRetainedSet G H Etilde i selfVal msg k
      have hErase : (S.erase i.1).card = S.card - 1 := Finset.card_erase_of_mem hiS
      have hne : (S.erase i.1).Nonempty := Finset.card_pos.mp (by omega)
      dsimp only [S] at hne
      rw [iosRetainedSet_succ]; dsimp only
      simp only [hne, ↓reduceDIte]
      have hmem : Classical.choose (Finset.exists_max_image
          ((iosRetainedSet G H Etilde i selfVal msg k).erase i.1)
          (fun j ↦ ‖msg j - iosWeightedAvg Etilde i.1 selfVal msg
            (iosRetainedSet G H Etilde i selfVal msg k)‖) hne) ∈ S :=
        Finset.erase_subset _ _
          (Classical.choose_spec (Finset.exists_max_image
            ((iosRetainedSet G H Etilde i selfVal msg k).erase i.1)
            (fun j ↦ ‖msg j - iosWeightedAvg Etilde i.1 selfVal msg
              (iosRetainedSet G H Etilde i selfVal msg k)‖) hne)).1
      change ((iosRetainedSet G H Etilde i selfVal msg k).erase _).card = _
      rw [Finset.card_erase_of_mem hmem]; omega

private theorem iosRetainedSet_exists_step_removed {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (Etilde : Matrix V V ℝ) (i : ↥H)
    (selfVal : EuclideanSpace ℝ (Fin d)) (msg : V → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (hk : k ≤ (G.neighborFinset i.1).card) {v : V}
    (hv_init : v ∈ insert i.1 (G.neighborFinset i.1))
    (hv_final : v ∉ iosRetainedSet G H Etilde i selfVal msg k) :
    ∃ r < k, ∃ (hne : ((iosRetainedSet G H Etilde i selfVal msg r).erase i.1).Nonempty),
      v ∈ (iosRetainedSet G H Etilde i selfVal msg r).erase i.1 ∧
      v = Classical.choose (Finset.exists_max_image
        ((iosRetainedSet G H Etilde i selfVal msg r).erase i.1)
        (fun j ↦ ‖msg j - iosWeightedAvg Etilde i.1 selfVal msg
          (iosRetainedSet G H Etilde i selfVal msg r)‖) hne) := by
  have hvi : v ≠ i.1 := fun h ↦ hv_final (h ▸ self_mem_iosRetainedSet G H Etilde i selfVal msg k)
  have hex : ∃ r < k,
      v ∈ iosRetainedSet G H Etilde i selfVal msg r ∧
      v ∉ iosRetainedSet G H Etilde i selfVal msg (r + 1) := by
    by_contra! hnot
    have hall : ∀ r ≤ k, v ∈ iosRetainedSet G H Etilde i selfVal msg r := by
      intro r hr
      induction r with
      | zero => rwa [iosRetainedSet_zero]
      | succ r ih => exact hnot r hr (ih (Nat.le_of_succ_le hr))
    exact hv_final (hall k le_rfl)
  obtain ⟨r, hrk, hv_in, hv_out⟩ := hex
  have hr_card : (iosRetainedSet G H Etilde i selfVal msg r).card =
      (G.neighborFinset i.1).card + 1 - r :=
    iosRetainedSet_card G H Etilde i selfVal msg r (Nat.le_of_lt (lt_of_lt_of_le hrk hk))
  have hiS := self_mem_iosRetainedSet G H Etilde i selfVal msg r
  have hErase := Finset.card_erase_of_mem hiS
  have hne : ((iosRetainedSet G H Etilde i selfVal msg r).erase i.1).Nonempty :=
    Finset.card_pos.mp (by omega)
  rw [iosRetainedSet_succ] at hv_out; dsimp only at hv_out
  simp only [hne, ↓reduceDIte] at hv_out
  rw [Finset.mem_erase, not_and] at hv_out
  have heq : v = Classical.choose (Finset.exists_max_image
      ((iosRetainedSet G H Etilde i selfVal msg r).erase i.1)
      (fun j ↦ ‖msg j - iosWeightedAvg Etilde i.1 selfVal msg
        (iosRetainedSet G H Etilde i selfVal msg r)‖) hne) := by
    by_contra! hne_v; exact hv_out hne_v hv_in
  exact ⟨r, hrk, hne, Finset.mem_erase.mpr ⟨hvi, hv_in⟩, heq⟩

end IOSMechanics

/-! ### 3. Base `IOS` Contraction Theorem and `PropertyOne` -/

section IOSPropertyOne

private lemma ios_retained_byz_Z_le {W M p Z wS wB s : ℝ}
    (hW_nn : 0 ≤ W) (hW_lt : W < 1 / 3) (hM_nn : 0 ≤ M)
    (hwB_nn : 0 ≤ wB) (hw_sum : wS + wB = s) (hs_ge : 1 - W ≤ s) (hwB_le : wB ≤ W)
    (hZ_le : Z ≤ M + 2 * p) (hmul : s * p ≤ wS * M + wB * Z) :
    Z ≤ ((3 - 5 * W) / (1 - 3 * W)) * M := by
  have h13W : 0 < 1 - 3 * W := by linarith
  have hp_bound : (1 - 3 * W) * p ≤ (1 - W) * M := by
    by_cases hpM : p ≤ M
    · have : 0 ≤ 2 * W * M := by positivity
      nlinarith
    · have hpm_pos : 0 ≤ p - M := by linarith
      have h1 : (1 - W) * (p - M) ≤ s * (p - M) :=
        mul_le_mul_of_nonneg_right hs_ge hpm_pos
      have h2 : s * (p - M) ≤ wB * (2 * p) := by
        have hm := mul_le_mul_of_nonneg_left hZ_le hwB_nn
        have hM_sum : wS * M + wB * M = s * M := by rw [← add_mul, hw_sum]
        linarith
      have h3 : wB * (2 * p) ≤ W * (2 * p) :=
        mul_le_mul_of_nonneg_right hwB_le (by linarith [hpm_pos, hM_nn])
      linarith
  have hp_le : p ≤ ((1 - W) / (1 - 3 * W)) * M := by
    have hdiv := div_le_div_of_nonneg_right hp_bound h13W.le
    rw [mul_comm (1 - 3 * W) p, mul_div_cancel_right₀ p h13W.ne'] at hdiv
    refine hdiv.trans_eq ?_
    ring
  calc Z ≤ M + 2 * p := hZ_le
    _ ≤ M + 2 * (((1 - W) / (1 - 3 * W)) * M) := by linarith
    _ = (1 + 2 * ((1 - W) / (1 - 3 * W))) * M := by ring
    _ = ((3 - 5 * W) / (1 - 3 * W)) * M := by
        rw [mul_div_assoc', one_add_div h13W.ne']; congr 2; ring

private lemma ios_retained_byz_final_le {W M sU u : ℝ}
    (hW_nn : 0 ≤ W) (hW_lt : W < 1 / 3) (hM_nn : 0 ≤ M) (hsU_ge : 1 - W ≤ sU)
    (hu_nn : 0 ≤ u) (hu_le : u ≤ W * M + W * M + W * (((3 - 5 * W) / (1 - 3 * W)) * M)) :
    sU⁻¹ * u ≤ (15 * W / (1 - 3 * W)) * M := by
  have h13W : 0 < 1 - 3 * W := by linarith
  have hsU_pos : 0 < sU := by linarith
  have hinv_le : sU⁻¹ ≤ 3 / 2 := by
    rw [inv_le_iff_one_le_mul₀' hsU_pos]; linarith
  have hu_le' : u ≤ ((5 - 11 * W) * W / (1 - 3 * W)) * M := by
    refine hu_le.trans_eq ?_
    rw [show W * M + W * M + W * (((3 - 5 * W) / (1 - 3 * W)) * M) =
        (2 * W + W * ((3 - 5 * W) / (1 - 3 * W))) * M by ring,
      mul_div_assoc', div_eq_mul_inv (W * (3 - 5 * W)) (1 - 3 * W),
      show 2 * W + W * (3 - 5 * W) * (1 - 3 * W)⁻¹ =
          (2 * W * (1 - 3 * W) + W * (3 - 5 * W)) * (1 - 3 * W)⁻¹ by
        rw [add_mul, mul_assoc (2 * W), mul_inv_cancel₀ h13W.ne', mul_one],
      ← div_eq_mul_inv]
    congr 2; ring
  have hu_le5 : u ≤ (5 * W / (1 - 3 * W)) * M := by
    refine hu_le'.trans ?_
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) hW_nn) h13W.le) hM_nn
  calc sU⁻¹ * u ≤ (3 / 2) * ((5 * W / (1 - 3 * W)) * M) :=
        mul_le_mul hinv_le hu_le5 hu_nn (by positivity)
    _ = ((15 / 2) * W / (1 - 3 * W)) * M := by ring
    _ ≤ (15 * W / (1 - 3 * W)) * M :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by norm_num) hW_nn) h13W.le) hM_nn

private theorem ios_norm_contraction {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (Etilde : Matrix V V ℝ)
    (b : ↥H → ℕ) (hE : Etilde ∈ Matrix.rowStochastic ℝ V)
    (hpos : ∀ u v : V, 0 < Etilde u v ↔ G.Adj u v ∨ u = v)
    (i : ↥H) (hbyz : ((G.neighborFinset i.1).filter (· ∉ H)).card ≤ b i)
    (hb_card : b i ≤ (G.neighborFinset i.1).card)
    (hW : iosMaxByzWeight G Etilde b i < 1 / 3)
    (lam : ↥H → EuclideanSpace ℝ (Fin d)) (msg : V → EuclideanSpace ℝ (Fin d))
    (hmsg : ∀ j : ↥H, G.Adj i.1 j.1 → msg j.1 = lam j) :
    let E := benignAdjMatrix G H Etilde
    let S := benignClosedNbrs G H i
    let lamBar := ∑ j : ↥H, E i j • lam j
    let W := iosMaxByzWeight G Etilde b i
    let M : ℝ := S.sup' ⟨i, self_mem_benignClosedNbrs G H i⟩ fun j ↦ ‖lam j - lamBar‖
    ‖iosAggregate G H Etilde b i (lam i) msg - lamBar‖ ≤ (15 * W / (1 - 3 * W)) * M := by
  intro E S lamBar W M
  let N := G.neighborFinset i.1
  let N0 := insert i.1 N
  let B := N.filter (· ∉ H)
  let Hnbr := N.filter (· ∈ H)
  have hE_nn := (Matrix.mem_rowStochastic_iff_sum.mp hE).1
  have hW_nn : 0 ≤ W := iosMaxByzWeight_nonneg G Etilde b i
  have h13W : 0 < 1 - 3 * W := by linarith
  have h1W : 0 < 1 - W := by linarith
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (Finset.le_sup' (fun j ↦ ‖lam j - lamBar‖)
    (self_mem_benignClosedNbrs G H i))
  let δ : ↥H → EuclideanSpace ℝ (Fin d) := fun j ↦ lam j - lamBar
  let δmsg : V → EuclideanSpace ℝ (Fin d) := fun v ↦ msg v - lamBar
  have hδ_le : ∀ j ∈ S, ‖δ j‖ ≤ M := fun j hj ↦ Finset.le_sup' (fun j ↦ ‖lam j - lamBar‖) hj
  have hδ_sum : ∑ j : ↥H, E i j • δ j = 0 := by
    have hE_row : ∑ j : ↥H, E i j = 1 := benignAdjMatrix_row_sum G H hE hpos i
    rw [show (∑ j : ↥H, E i j • δ j) =
        (∑ j : ↥H, E i j • lam j) - (∑ j : ↥H, E i j) • lamBar by
      simp_rw [δ, smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]]
    rw [hE_row, one_smul]; exact sub_self _
  have hN0_sum : ∑ v ∈ N0, Etilde i.1 v = 1 := by
    rw [← (Matrix.mem_rowStochastic_iff_sum.mp hE).2 i.1]
    refine Finset.sum_subset (Finset.subset_univ N0) fun v _ hv ↦ ?_
    simp only [N0, N, Finset.mem_insert, SimpleGraph.mem_neighborFinset, not_or] at hv
    apply le_antisymm _ (hE_nn i.1 v); by_contra! hlt
    rcases (hpos i.1 v).mp hlt with h | rfl <;> [exact hv.2 h; exact hv.1 rfl]
  let sB : ℝ := ∑ v ∈ B, Etilde i.1 v
  have hsB_le_W : sB ≤ W := sum_le_iosMaxByzWeight G hE_nn (Finset.filter_subset _ N) hbyz hb_card
  have hAH_eq : Etilde i.1 i.1 • δ i +
      ∑ v ∈ Hnbr, Etilde i.1 v • δmsg v = -sB • δ i := by
    have hlamBar_diff : ∑ j : ↥H, E i j • δ j =
        (Etilde i.1 i.1 + sB) • δ i + ∑ v ∈ Hnbr, Etilde i.1 v • δmsg v := by
      dsimp only [E]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), benignAdjMatrix_diag]
      congr 1
      rw [show ∑ j ∈ Finset.univ.erase i, benignAdjMatrix G H Etilde i j • δ j =
          ∑ j ∈ (Finset.univ.erase i).filter (fun j : ↥H ↦ G.Adj i.1 j.1),
            Etilde i.1 j.1 • δ j by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [benignAdjMatrix_offDiag G H Etilde (Finset.mem_erase.mp hj).1.symm]
        split_ifs <;> simp]
      refine Finset.sum_bij (fun j _ ↦ j.1)
        (fun j hj ↦ by
          simp only [Hnbr, N, Finset.mem_filter, Finset.mem_erase,
            SimpleGraph.mem_neighborFinset] at hj ⊢
          exact ⟨hj.2, j.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun v hv ↦ by
          simp only [Hnbr, N, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hv
          exact ⟨⟨v, hv.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
            ⟨ne_of_apply_ne Subtype.val (G.ne_of_adj hv.1).symm, Finset.mem_univ _⟩, hv.1⟩, rfl⟩)
        (fun j hj ↦ by
          dsimp only [δmsg]; rw [hmsg j (Finset.mem_filter.mp hj).2])
    rw [hδ_sum, add_smul] at hlamBar_diff
    rw [neg_smul, eq_neg_iff_add_eq_zero]
    rw [show Etilde i.1 i.1 • δ i + ∑ v ∈ Hnbr, Etilde i.1 v • δmsg v + sB • δ i =
        Etilde i.1 i.1 • δ i + sB • δ i + ∑ v ∈ Hnbr, Etilde i.1 v • δmsg v by abel]
    exact hlamBar_diff.symm
  let U := iosRetainedSet G H Etilde i (δ i) δmsg (b i)
  have hU_sub : U ⊆ N0 := iosRetainedSet_subset G H Etilde i (δ i) δmsg (b i)
  have hU_card : U.card = N.card + 1 - b i :=
    iosRetainedSet_card G H Etilde i (δ i) δmsg (b i) hb_card
  let R := N0 \ U
  have hR_sub : R ⊆ N := fun v hv ↦ by
    rcases Finset.mem_insert.mp (Finset.mem_sdiff.mp hv).1 with rfl | hvN
    · exact absurd (self_mem_iosRetainedSet G H Etilde i (δ i) δmsg (b i))
        (Finset.mem_sdiff.mp hv).2
    · exact hvN
  have hR_card : R.card = b i := by
    have hN0_card : N0.card = N.card + 1 :=
      Finset.card_insert_of_notMem (G.notMem_neighborFinset_self i.1)
    have hpart := Finset.card_sdiff_add_card_inter N0 U
    rw [Finset.inter_eq_right.mpr hU_sub, hN0_card, hU_card] at hpart
    have hb_le : b i ≤ N.card := hb_card
    change R.card + (N.card + 1 - b i) = N.card + 1 at hpart
    omega
  have hwR_le : ∑ v ∈ R, Etilde i.1 v ≤ W :=
    sum_le_iosMaxByzWeight G hE_nn hR_sub hR_card.le hb_card
  have hwU_ge : 1 - W ≤ ∑ v ∈ U, Etilde i.1 v := by
    have hpart := Finset.sum_sdiff hU_sub (f := fun v ↦ Etilde i.1 v)
    rw [hN0_sum] at hpart; change (∑ v ∈ R, Etilde i.1 v) + ∑ v ∈ U, Etilde i.1 v = 1 at hpart
    linarith
  have hwU_pos : 0 < ∑ v ∈ U, Etilde i.1 v := lt_of_lt_of_le h1W hwU_ge
  have hshift_agg : iosAggregate G H Etilde b i (lam i) msg - lamBar =
      iosWeightedAvg Etilde i.1 (δ i) δmsg U := by
    rw [iosAggregate_def]
    have hU_eq : iosRetainedSet G H Etilde i (lam i) msg (b i) = U :=
      (iosRetainedSet_shift G H Etilde hpos i (lam i) msg lamBar (b i)).symm
    have hN0_U : ∑ v ∈ U, Etilde i.1 v ≠ 0 := hwU_pos.ne'
    rw [hU_eq]
    exact (iosWeightedAvg_shift Etilde i.1 (lam i) msg U lamBar hN0_U).symm
  rw [hshift_agg]
  let Sset := insert i.1 Hnbr
  have hSset_sub : Sset ⊆ N0 := Finset.insert_subset_insert i.1 (Finset.filter_subset _ N)
  have hdisj_SB : Disjoint Sset B := Finset.disjoint_left.mpr fun v hvS hvB ↦ by
    have hvBn := Finset.mem_filter.mp hvB
    rcases Finset.mem_insert.mp hvS with rfl | hvH
    · exact hvBn.2 i.2
    · exact hvBn.2 (Finset.mem_filter.mp hvH).2
  have hN0_eq_SB : N0 = Sset ∪ B := by
    ext v; simp only [N0, Sset, B, Hnbr, Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (rfl | hvN)
      · exact Or.inl (Or.inl rfl)
      · by_cases hvH : v ∈ H
        · exact Or.inl (Or.inr ⟨hvN, hvH⟩)
        · exact Or.inr ⟨hvN, hvH⟩
    · rintro ((rfl | hvH) | hvB)
      · exact Or.inl rfl
      · exact Or.inr hvH.1
      · exact Or.inr hvB.1
  have hδ_Sset : ∀ v ∈ Sset, ‖if v = i.1 then δ i else δmsg v‖ ≤ M := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hvH
    · simpa [δ] using hδ_le i (self_mem_benignClosedNbrs G H i)
    · have hvHn := Finset.mem_filter.mp hvH
      have hadj : G.Adj i.1 v := (G.mem_neighborFinset _ _).mp hvHn.1
      have hvS : ⟨v, hvHn.2⟩ ∈ S := (mem_benignClosedNbrs G H i _).mpr (.inl hadj)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (G.ne_of_adj hadj).symm]
      simpa only [δmsg, δ, hmsg ⟨v, hvHn.2⟩ hadj] using hδ_le ⟨v, hvHn.2⟩ hvS
  have hδmsg_Hnbr : ∀ v ∈ Hnbr, (if v = i.1 then δ i else δmsg v) = δmsg v ∧ ‖δmsg v‖ ≤ M := by
    intro v hvH
    have hvHn := Finset.mem_filter.mp hvH
    have hadj : G.Adj i.1 v := (G.mem_neighborFinset _ _).mp hvHn.1
    have hne : v ≠ i.1 := (G.ne_of_adj hadj).symm
    have hvS : ⟨v, hvHn.2⟩ ∈ S := (mem_benignClosedNbrs G H i _).mpr (.inl hadj)
    refine ⟨ite_eq_right_iff.mpr fun h ↦ absurd h hne, ?_⟩
    simpa only [δmsg, δ, hmsg ⟨v, hvHn.2⟩ hadj] using hδ_le ⟨v, hvHn.2⟩ hvS
  have hδmsg_self : (if i.1 = i.1 then δ i else δmsg i.1) = δ i := by simp
  have hUH_num : ∑ v ∈ U ∩ Sset, Etilde i.1 v • (if v = i.1 then δ i else δmsg v) =
      -sB • δ i - ∑ v ∈ Sset \ U, Etilde i.1 v • (if v = i.1 then δ i else δmsg v) := by
    have hid1 : ∑ v ∈ Sset, Etilde i.1 v • (if v = i.1 then δ i else δmsg v) = -sB • δ i := by
      have hiH : i.1 ∉ Hnbr := fun h ↦ G.notMem_neighborFinset_self i.1 (Finset.mem_filter.mp h).1
      rw [Finset.sum_insert hiH, hδmsg_self]
      have hcongr : ∑ v ∈ Hnbr, Etilde i.1 v • (if v = i.1 then δ i else δmsg v) =
          ∑ v ∈ Hnbr, Etilde i.1 v • δmsg v :=
        Finset.sum_congr rfl fun v hv ↦ by rw [(hδmsg_Hnbr v hv).1]
      rw [hcongr]; exact hAH_eq
    have hsplit_S := Finset.sum_sdiff (Finset.inter_subset_right (s₁ := U) (s₂ := Sset))
      (f := fun v ↦ Etilde i.1 v • (if v = i.1 then δ i else δmsg v))
    rw [hid1, Finset.sdiff_inter_self_right] at hsplit_S
    exact eq_sub_of_add_eq' hsplit_S
  have hUS_eq_sum : ∑ v ∈ U, Etilde i.1 v • (if v = i.1 then δ i else δmsg v) =
      (∑ v ∈ U ∩ Sset, Etilde i.1 v • (if v = i.1 then δ i else δmsg v)) +
        ∑ v ∈ U ∩ B, Etilde i.1 v • δmsg v := by
    have hU_eq : U = (U ∩ Sset) ∪ (U ∩ B) := by
      ext v; simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · intro hv
        have hvN0 : v ∈ Sset ∪ B := hN0_eq_SB ▸ hU_sub hv
        rcases Finset.mem_union.mp hvN0 with hvS | hvB
        · exact Or.inl ⟨hv, hvS⟩
        · exact Or.inr ⟨hv, hvB⟩
      · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    have hdisj_U : Disjoint (U ∩ Sset) (U ∩ B) :=
      hdisj_SB.mono Finset.inter_subset_right Finset.inter_subset_right
    have hsum_U : ∑ v ∈ U, Etilde i.1 v • (if v = i.1 then δ i else δmsg v) =
        ∑ v ∈ (U ∩ Sset) ∪ (U ∩ B), Etilde i.1 v • (if v = i.1 then δ i else δmsg v) :=
      Finset.sum_congr hU_eq fun _ _ ↦ rfl
    rw [hsum_U, Finset.sum_union hdisj_U]
    congr 1; refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hvB := (Finset.mem_inter.mp hv).2
    have hvi : v ≠ i.1 := fun h ↦ by subst h; exact (Finset.mem_filter.mp hvB).2 i.2
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hvi]
  by_cases hUB : (U ∩ B).Nonempty
  · have hRH_ne : (R ∩ Hnbr).Nonempty := by
      have hB_part : B = (U ∩ B) ∪ (R ∩ B) := by
        ext v; simp only [Finset.mem_union, Finset.mem_inter, R, Finset.mem_sdiff]
        constructor
        · intro hvB
          have hvN0 : v ∈ N0 := Finset.mem_insert_of_mem (Finset.mem_filter.mp hvB).1
          by_cases hvU : v ∈ U
          · exact Or.inl ⟨hvU, hvB⟩
          · exact Or.inr ⟨⟨hvN0, hvU⟩, hvB⟩
        · rintro (⟨_, hvB⟩ | ⟨_, hvB⟩) <;> exact hvB
      have hB_disj : Disjoint (U ∩ B) (R ∩ B) := Finset.disjoint_left.mpr fun v h1 h2 ↦
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).1).2 (Finset.mem_inter.mp h1).1
      have hR_part : R = (R ∩ Hnbr) ∪ (R ∩ B) := by
        ext v; simp only [Finset.mem_union, Finset.mem_inter, Hnbr, B, Finset.mem_filter]
        constructor
        · intro hvR
          have hvN := hR_sub hvR
          by_cases hvH : v ∈ H
          · exact Or.inl ⟨hvR, hvN, hvH⟩
          · exact Or.inr ⟨hvR, hvN, hvH⟩
        · rintro (⟨hvR, _⟩ | ⟨hvR, _⟩) <;> exact hvR
      have hR_disj : Disjoint (R ∩ Hnbr) (R ∩ B) := Finset.disjoint_left.mpr fun v h1 h2 ↦
        (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2
          (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2
      have hB_card := congrArg Finset.card hB_part
      rw [Finset.card_union_of_disjoint hB_disj] at hB_card
      have hR_card' := congrArg Finset.card hR_part
      rw [Finset.card_union_of_disjoint hR_disj] at hR_card'
      have hB_le : B.card ≤ b i := hbyz
      have hUB_pos : 0 < (U ∩ B).card := Finset.card_pos.mpr hUB
      exact Finset.card_pos.mp (by omega)
    obtain ⟨vstar, hvstar⟩ := hRH_ne
    rw [Finset.mem_inter, Finset.mem_sdiff] at hvstar
    have hvstar_N0 : vstar ∈ N0 := Finset.mem_insert_of_mem (Finset.mem_filter.mp hvstar.2).1
    obtain ⟨r, hrk, hne_r, _, hvstar_eq⟩ := iosRetainedSet_exists_step_removed
      G H Etilde i (δ i) δmsg (b i) hb_card hvstar_N0 hvstar.1.2
    let Sr := iosRetainedSet G H Etilde i (δ i) δmsg r
    let μr := iosWeightedAvg Etilde i.1 (δ i) δmsg Sr
    have hU_sub_Sr : U ⊆ Sr := iosRetainedSet_mono G H Etilde i (δ i) δmsg hrk.le
    have hSr_sub_N0 : Sr ⊆ N0 := iosRetainedSet_subset G H Etilde i (δ i) δmsg r
    have hwSr_ge : 1 - W ≤ ∑ v ∈ Sr, Etilde i.1 v :=
      hwU_ge.trans (Finset.sum_le_sum_of_subset_of_nonneg hU_sub_Sr fun _ _ _ ↦ hE_nn _ _)
    have hwSr_pos : 0 < ∑ v ∈ Sr, Etilde i.1 v := lt_of_lt_of_le h1W hwSr_ge
    have hSrB_ne : (Sr ∩ B).Nonempty :=
      hUB.mono fun v hv ↦ Finset.mem_inter.mpr
        ⟨hU_sub_Sr (Finset.mem_inter.mp hv).1, (Finset.mem_inter.mp hv).2⟩
    let Z : ℝ := (Sr ∩ B).sup' hSrB_ne fun v ↦ ‖δmsg v‖
    obtain ⟨v0, hv0_mem, hv0_eq⟩ := Finset.exists_mem_eq_sup' hSrB_ne fun v ↦ ‖δmsg v‖
    have hv0_erase : v0 ∈ Sr.erase i.1 := Finset.mem_erase.mpr
      ⟨fun h ↦ by subst h; exact (Finset.mem_filter.mp (Finset.mem_inter.mp hv0_mem).2).2 i.2,
        (Finset.mem_inter.mp hv0_mem).1⟩
    have hvstar_norm : ‖δmsg vstar‖ ≤ M := (hδmsg_Hnbr vstar hvstar.2).2
    have hZ_le : Z ≤ M + 2 * ‖μr‖ := by
      have hchoose :=
        (Classical.choose_spec (Finset.exists_max_image (Sr.erase i.1) (fun j ↦ ‖δmsg j - μr‖)
          hne_r)).2 v0 hv0_erase
      rw [← hvstar_eq] at hchoose
      have h1 : Z - ‖μr‖ ≤ ‖δmsg v0 - μr‖ := by
        dsimp only [Z]; rw [hv0_eq]; exact norm_sub_norm_le _ _
      have h2 : ‖δmsg vstar - μr‖ ≤ M + ‖μr‖ :=
        (norm_sub_le _ _).trans (add_le_add hvstar_norm le_rfl)
      linarith
    let wSrS := ∑ v ∈ Sr ∩ Sset, Etilde i.1 v
    let wSrB := ∑ v ∈ Sr ∩ B, Etilde i.1 v
    have hSr_part : Sr = (Sr ∩ Sset) ∪ (Sr ∩ B) := by
      ext v; simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · intro hv
        rcases Finset.mem_union.mp (hN0_eq_SB ▸ hSr_sub_N0 hv) with hvS | hvB
        · exact Or.inl ⟨hv, hvS⟩
        · exact Or.inr ⟨hv, hvB⟩
      · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    have hSr_disj : Disjoint (Sr ∩ Sset) (Sr ∩ B) :=
      hdisj_SB.mono Finset.inter_subset_right Finset.inter_subset_right
    have hw_sum : wSrS + wSrB = ∑ v ∈ Sr, Etilde i.1 v := by
      dsimp only [wSrS, wSrB]; rw [← Finset.sum_union hSr_disj, ← hSr_part]
    have hwSrB_nn : 0 ≤ wSrB := Finset.sum_nonneg fun _ _ ↦ hE_nn _ _
    have hwSrB_le : wSrB ≤ W :=
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ ↦
        hE_nn _ _).trans hsB_le_W
    have hμr_num : ‖∑ v ∈ Sr, Etilde i.1 v • (if v = i.1 then δ i else δmsg v)‖ ≤
        wSrS * M + wSrB * Z := by
      rw [hSr_part, Finset.sum_union hSr_disj]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact norm_sum_smul_le_mul (Sr ∩ Sset) (Etilde i.1)
          (fun v ↦ if v = i.1 then δ i else δmsg v) M (fun _ _ ↦ hE_nn _ _)
          fun v hv ↦ hδ_Sset v (Finset.mem_inter.mp hv).2
      · exact norm_sum_smul_le_mul (Sr ∩ B) (Etilde i.1)
          (fun v ↦ if v = i.1 then δ i else δmsg v) Z (fun _ _ ↦ hE_nn _ _) fun v hv ↦ by
          have hvB := (Finset.mem_inter.mp hv).2
          have hvi : v ≠ i.1 := fun h ↦ by subst h; exact (Finset.mem_filter.mp hvB).2 i.2
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hvi]
          exact Finset.le_sup' (fun u ↦ ‖δmsg u‖) hv
    have hμr_mul : (∑ v ∈ Sr, Etilde i.1 v) * ‖μr‖ ≤ wSrS * M + wSrB * Z := by
      dsimp only [μr]
      rw [iosWeightedAvg_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwSr_pos.le),
        ← mul_assoc, mul_inv_cancel₀ hwSr_pos.ne', one_mul]
      exact hμr_num
    have hZ_bound : Z ≤ ((3 - 5 * W) / (1 - 3 * W)) * M :=
      ios_retained_byz_Z_le hW_nn hW hM_nn hwSrB_nn hw_sum hwSr_ge hwSrB_le hZ_le hμr_mul
    have hnum_U : ‖∑ v ∈ U, Etilde i.1 v • (if v = i.1 then δ i else δmsg v)‖ ≤
        W * M + W * M + W * (((3 - 5 * W) / (1 - 3 * W)) * M) := by
      rw [hUS_eq_sum, hUH_num]
      have h1 : ‖-sB • δ i‖ ≤ W * M := by
        rw [norm_smul, norm_neg, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ hE_nn _ _)]
        exact mul_le_mul hsB_le_W (hδ_le i (self_mem_benignClosedNbrs G H i)) (norm_nonneg _) hW_nn
      have h2 : ‖∑ v ∈ Sset \ U, Etilde i.1 v • (if v = i.1 then δ i else δmsg v)‖ ≤ W * M := by
        have hwSU_le : ∑ v ∈ Sset \ U, Etilde i.1 v ≤ W :=
          (Finset.sum_le_sum_of_subset_of_nonneg (fun v hv ↦ Finset.mem_sdiff.mpr
            ⟨hSset_sub (Finset.mem_sdiff.mp hv).1, (Finset.mem_sdiff.mp hv).2⟩)
            fun _ _ _ ↦ hE_nn _ _).trans hwR_le
        refine (norm_sum_smul_le_mul (Sset \ U) (Etilde i.1)
          (fun v ↦ if v = i.1 then δ i else δmsg v) M (fun _ _ ↦ hE_nn _ _)
          fun v hv ↦ hδ_Sset v (Finset.mem_sdiff.mp hv).1).trans
          (mul_le_mul_of_nonneg_right hwSU_le hM_nn)
      have h3 : ‖∑ v ∈ U ∩ B, Etilde i.1 v • δmsg v‖ ≤
          W * (((3 - 5 * W) / (1 - 3 * W)) * M) := by
        have hwUB_le : ∑ v ∈ U ∩ B, Etilde i.1 v ≤ W :=
          (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
            fun _ _ _ ↦ hE_nn _ _).trans hsB_le_W
        have hδUB : ∀ v ∈ U ∩ B, ‖δmsg v‖ ≤ Z := fun v hv ↦ by
          dsimp only [Z]
          exact Finset.le_sup' (fun u ↦ ‖δmsg u‖) (Finset.mem_inter.mpr
            ⟨hU_sub_Sr (Finset.mem_inter.mp hv).1, (Finset.mem_inter.mp hv).2⟩)
        have hZ_nn : 0 ≤ Z := (norm_nonneg _).trans (Finset.le_sup' (fun u ↦ ‖δmsg u‖) hv0_mem)
        exact (norm_sum_smul_le_mul (U ∩ B) (Etilde i.1) δmsg Z (fun _ _ ↦ hE_nn _ _) hδUB).trans
          (mul_le_mul hwUB_le hZ_bound hZ_nn hW_nn)
      exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h1 h2)) h3)
    rw [iosWeightedAvg_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwU_pos.le)]
    exact ios_retained_byz_final_le hW_nn hW hM_nn hwU_ge (norm_nonneg _) hnum_U
  · rw [Finset.not_nonempty_iff_eq_empty] at hUB
    have hnum_U : ‖∑ v ∈ U, Etilde i.1 v • (if v = i.1 then δ i else δmsg v)‖ ≤ W * M := by
      rw [hUS_eq_sum, hUB, Finset.sum_empty, add_zero, hUH_num]
      have hw_comb : sB + ∑ v ∈ Sset \ U, Etilde i.1 v ≤ W := by
        have hdisj : Disjoint B (Sset \ U) :=
          hdisj_SB.symm.mono_right Finset.sdiff_subset
        have hsub : B ∪ (Sset \ U) ⊆ R := Finset.union_subset
          (fun v hvB ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_filter.mp hvB).1,
            fun hvU ↦ by
              have hmem : v ∈ U ∩ B := Finset.mem_inter.mpr ⟨hvU, hvB⟩
              rw [hUB] at hmem
              exact Finset.notMem_empty v hmem⟩)
          (fun v hv ↦ Finset.mem_sdiff.mpr ⟨hSset_sub (Finset.mem_sdiff.mp hv).1,
            (Finset.mem_sdiff.mp hv).2⟩)
        calc sB + ∑ v ∈ Sset \ U, Etilde i.1 v
            = ∑ v ∈ B ∪ (Sset \ U), Etilde i.1 v := (Finset.sum_union hdisj).symm
          _ ≤ ∑ v ∈ R, Etilde i.1 v :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hE_nn _ _
          _ ≤ W := hwR_le
      have h1 : ‖-sB • δ i‖ ≤ sB * M := by
        rw [norm_smul, norm_neg, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ hE_nn _ _)]
        exact mul_le_mul_of_nonneg_left (hδ_le i (self_mem_benignClosedNbrs G H i))
          (Finset.sum_nonneg fun _ _ ↦ hE_nn _ _)
      have h2 : ‖∑ v ∈ Sset \ U, Etilde i.1 v • (if v = i.1 then δ i else δmsg v)‖ ≤
          (∑ v ∈ Sset \ U, Etilde i.1 v) * M :=
        norm_sum_smul_le_mul (Sset \ U) (Etilde i.1) (fun v ↦ if v = i.1 then δ i else δmsg v) M
          (fun _ _ ↦ hE_nn _ _) fun v hv ↦ hδ_Sset v (Finset.mem_sdiff.mp hv).1
      calc ‖-sB • δ i - ∑ v ∈ Sset \ U, Etilde i.1 v • (if v = i.1 then δ i else δmsg v)‖
          ≤ ‖-sB • δ i‖ +
              ‖∑ v ∈ Sset \ U, Etilde i.1 v • (if v = i.1 then δ i else δmsg v)‖ := norm_sub_le _ _
        _ ≤ sB * M + (∑ v ∈ Sset \ U, Etilde i.1 v) * M := add_le_add h1 h2
        _ = (sB + ∑ v ∈ Sset \ U, Etilde i.1 v) * M := by ring
        _ ≤ W * M := mul_le_mul_of_nonneg_right hw_comb hM_nn
    rw [iosWeightedAvg_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwU_pos.le)]
    have hinv_le : (∑ v ∈ U, Etilde i.1 v)⁻¹ ≤ (1 - W)⁻¹ :=
      (inv_le_inv₀ hwU_pos h1W).mpr hwU_ge
    have hmul := mul_le_mul hinv_le hnum_U (norm_nonneg _) (inv_nonneg.mpr h1W.le)
    refine hmul.trans ?_
    have hcoef : (1 - W)⁻¹ * W ≤ 15 * W / (1 - 3 * W) := by
      rw [inv_mul_eq_div]
      calc W / (1 - W)
          ≤ W / (1 - 3 * W) := div_le_div_of_nonneg_left hW_nn h13W (by linarith)
        _ ≤ (15 * W) / (1 - 3 * W) := div_le_div_of_nonneg_right (by linarith) h13W.le
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hcoef hM_nn

/-- Appendix A-C (`\label{proof-Definition1-IOS-case2-3}`): base `IOS` contraction bound
`((15 W)^2 / (emin^2 (1 - 3 W)^2))` when `W_i < 1 / 3` and `(N_i \ H).card ≤ b i ≤ N_i.card`. -/
theorem lemma_ios_contraction {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (Etilde : Matrix V V ℝ)
    (b : ↥H → ℕ) (hE : Etilde ∈ Matrix.rowStochastic ℝ V)
    (hpos : ∀ u v : V, 0 < Etilde u v ↔ G.Adj u v ∨ u = v)
    (i : ↥H) (hbyz : ((G.neighborFinset i.1).filter (· ∉ H)).card ≤ b i)
    (hb_card : b i ≤ (G.neighborFinset i.1).card)
    (hW : iosMaxByzWeight G Etilde b i < 1 / 3)
    (lam : ↥H → EuclideanSpace ℝ (Fin d)) (msg : V → EuclideanSpace ℝ (Fin d))
    (hmsg : ∀ j : ↥H, G.Adj i.1 j.1 → msg j.1 = lam j) :
    let E := benignAdjMatrix G H Etilde
    let lamBar := ∑ j : ↥H, E i j • lam j
    let W := iosMaxByzWeight G Etilde b i
    let emin := benignMinWeight G H Etilde i
    ‖iosAggregate G H Etilde b i (lam i) msg - lamBar‖ ^ 2 ≤
      ((15 * W) ^ 2 / (emin ^ 2 * (1 - 3 * W) ^ 2)) *
        ∑ j : ↥H, E i j * ‖lam j - lamBar‖ ^ 2 := by
  intro E lamBar W emin
  let S := benignClosedNbrs G H i
  have hnorm := ios_norm_contraction G H Etilde b hE hpos i hbyz hb_card hW lam msg hmsg
  let M : ℝ := S.sup' ⟨i, self_mem_benignClosedNbrs G H i⟩ fun j ↦ ‖lam j - lamBar‖
  have hW_nn : 0 ≤ W := iosMaxByzWeight_nonneg G Etilde b i
  have h13W : 0 < 1 - 3 * W := by linarith
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (Finset.le_sup' (fun j ↦ ‖lam j - lamBar‖)
    (self_mem_benignClosedNbrs G H i))
  have hemin_pos : 0 < emin := benignMinWeight_pos G H Etilde hpos i
  have hemin_le1 : emin ≤ 1 :=
    (benignMinWeight_le_benignAdjMatrix G H (Matrix.mem_rowStochastic_iff_sum.mp hE).1
      (self_mem_benignClosedNbrs G H i)).trans
      (benignAdjMatrix_pos_of_mem G H hE hpos (self_mem_benignClosedNbrs G H i)).2
  obtain ⟨j₀, hj₀S, hj₀_eq⟩ := Finset.exists_mem_eq_sup'
    ⟨i, self_mem_benignClosedNbrs G H i⟩ fun j ↦ ‖lam j - lamBar‖
  have hM_sq : M ^ 2 ≤ emin⁻¹ * ∑ j : ↥H, E i j * ‖lam j - lamBar‖ ^ 2 := by
    have h1 : E i j₀ * ‖lam j₀ - lamBar‖ ^ 2 ≤ ∑ j : ↥H, E i j * ‖lam j - lamBar‖ ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ mul_nonneg (benignAdjMatrix_nonneg G H hE hpos i j)
        (sq_nonneg ‖lam j - lamBar‖)) (Finset.mem_univ j₀)
    have hj₀_norm : M = ‖lam j₀ - lamBar‖ := hj₀_eq
    rw [← hj₀_norm] at h1
    have h2 := mul_le_mul_of_nonneg_right (benignMinWeight_le_benignAdjMatrix G H
      (Matrix.mem_rowStochastic_iff_sum.mp hE).1 hj₀S) (sq_nonneg M)
    have h3 := mul_le_mul_of_nonneg_left (h2.trans h1) (inv_nonneg.mpr hemin_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hemin_pos.ne', one_mul] at h3
  have hsq : ‖iosAggregate G H Etilde b i (lam i) msg - lamBar‖ ^ 2 ≤
      ((15 * W / (1 - 3 * W)) ^ 2 * emin⁻¹) * ∑ j : ↥H, E i j * ‖lam j - lamBar‖ ^ 2 := by
    have hp := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    rw [mul_pow] at hp
    refine hp.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hM_sq (sq_nonneg _)
  have hcoef : (15 * W / (1 - 3 * W)) ^ 2 * emin⁻¹ ≤
      (15 * W) ^ 2 / (emin ^ 2 * (1 - 3 * W) ^ 2) := by
    have he2 : emin ^ 2 ≤ emin := by nlinarith
    have heinv : emin⁻¹ ≤ (emin ^ 2)⁻¹ :=
      (inv_le_inv₀ hemin_pos (pow_pos hemin_pos 2)).mpr he2
    calc (15 * W / (1 - 3 * W)) ^ 2 * emin⁻¹
        ≤ (15 * W / (1 - 3 * W)) ^ 2 * (emin ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left heinv (sq_nonneg _)
      _ = (15 * W) ^ 2 / (emin ^ 2 * (1 - 3 * W) ^ 2) := by
          field_simp [hemin_pos.ne', h13W.ne']
  exact hsq.trans (mul_le_mul_of_nonneg_right hcoef (benignVar_nonneg G H hE hpos i lam))

/-- Global contraction constant for base `IOS` (`\label{Definition1-IOS}`). -/
noncomputable def iosContractionConst {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (Etilde : Matrix V V ℝ)
    (b : ↥H → ℕ) : ℝ :=
  (Finset.univ : Finset ↥H).fold max (0 : ℝ) fun i ↦
    let W := iosMaxByzWeight G Etilde b i
    let emin := benignMinWeight G H Etilde i
    (15 * W) ^ 2 / (emin ^ 2 * (1 - 3 * W) ^ 2)

/-- Base `IOS` satisfies `PropertyOne` when `(N_i \ H).card ≤ b i ≤ N_i.card` and
`iosMaxByzWeight G Etilde b i < 1 / 3` for all benign `i`. -/
theorem lemma_ios_propertyOne {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (Etilde : Matrix V V ℝ)
    (b : ↥H → ℕ) (hE : Etilde ∈ Matrix.rowStochastic ℝ V)
    (hpos : ∀ u v : V, 0 < Etilde u v ↔ G.Adj u v ∨ u = v)
    (hbyz : ∀ i : ↥H, ((G.neighborFinset i.1).filter (· ∉ H)).card ≤ b i)
    (hb_card : ∀ i : ↥H, b i ≤ (G.neighborFinset i.1).card)
    (hW : ∀ i : ↥H, iosMaxByzWeight G Etilde b i < 1 / 3) :
    PropertyOne (d := d) G H (iosAggregate G H Etilde b)
      (iosContractionConst G H Etilde b) (benignAdjMatrix G H Etilde) := by
  refine ⟨fold_max_zero_nonneg _ _, fun _ _ hv ↦ benignAdjMatrix_pos_of_mem G H hE hpos hv,
    fun _ _ hv ↦ benignAdjMatrix_zero_of_notMem G H Etilde hv,
    fun u ↦ benignAdjMatrix_row_sum G H hE hpos u, fun i lam msg hmsg ↦ ?_⟩
  have hcontr := lemma_ios_contraction G H Etilde b hE hpos i (hbyz i) (hb_card i) (hW i)
    lam msg fun j _ ↦ hmsg j
  have hle : (15 * iosMaxByzWeight G Etilde b i) ^ 2 /
      (benignMinWeight G H Etilde i ^ 2 * (1 - 3 * iosMaxByzWeight G Etilde b i) ^ 2) ≤
      iosContractionConst G H Etilde b :=
    le_fold_max_zero Finset.univ (fun k ↦
      let W := iosMaxByzWeight G Etilde b k
      let emin := benignMinWeight G H Etilde k
      (15 * W) ^ 2 / (emin ^ 2 * (1 - 3 * W) ^ 2)) (Finset.mem_univ i)
  exact hcontr.trans (mul_le_mul_of_nonneg_right hle (benignVar_nonneg G H hE hpos i lam))

end IOSPropertyOne

/-! ### 4. Case 1 and Repaired Unconditional `PropertyOne` for `IOS(ARC)` -/

section IOSARCPropertyOne

private theorem ios_arc_hbase {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (Etilde : Matrix V V ℝ)
    (b : ↥H → ℕ) (hE : Etilde ∈ Matrix.rowStochastic ℝ V)
    (hpos : ∀ u v : V, 0 < Etilde u v ↔ G.Adj u v ∨ u = v)
    (i : ↥H) (hbyz : ((G.neighborFinset i.1).filter (· ∉ H)).card ≤ b i)
    (hb_card : b i ≤ (G.neighborFinset i.1).card)
    (hW : iosMaxByzWeight G Etilde b i < 1 / 3)
    (lam : ↥H → EuclideanSpace ℝ (Fin d)) (msg : V → EuclideanSpace ℝ (Fin d)) :
    let E := benignAdjMatrix G H Etilde
    let S := benignClosedNbrs G H i
    let msgClip := arcClip (G.neighborFinset i.1) (b i) msg
    let y : ↥H → EuclideanSpace ℝ (Fin d) := fun j ↦ if j = i then lam i else msgClip j.1
    let W := iosMaxByzWeight G Etilde b i
    let emin := benignMinWeight G H Etilde i
    ‖iosAggregate G H Etilde b i (lam i) msgClip - ∑ j ∈ S, E i j • y j‖ ^ 2 ≤
      ((15 * W) ^ 2 / (emin ^ 2 * (1 - 3 * W) ^ 2)) *
        ∑ j ∈ S, E i j * ‖y j - ∑ k ∈ S, E i k • y k‖ ^ 2 := by
  intro E S msgClip y W emin
  have hmsg_y : ∀ j : ↥H, G.Adj i.1 j.1 → msgClip j.1 = y j := fun j hadj ↦ by
    have hne : j ≠ i := fun h ↦ G.ne_of_adj hadj (congrArg Subtype.val h).symm
    simp [y, hne]
  have hyi : y i = lam i := by simp [y]
  have hlamBar_y : ∑ j : ↥H, E i j • y j = ∑ j ∈ S, E i j • y j :=
    sum_benignClosedNbrs_eq G H Etilde i (fun j ↦ E i j • y j)
      (fun j hj ↦ by dsimp only [E]; rw [hj, zero_smul])
  have hvar_y : ∑ j : ↥H, E i j * ‖y j - ∑ k ∈ S, E i k • y k‖ ^ 2 =
      ∑ j ∈ S, E i j * ‖y j - ∑ k ∈ S, E i k • y k‖ ^ 2 :=
    sum_benignClosedNbrs_eq G H Etilde i (fun j ↦ E i j * ‖y j - ∑ k ∈ S, E i k • y k‖ ^ 2)
      (fun j hj ↦ by dsimp only [E]; rw [hj, zero_mul])
  have h := lemma_ios_contraction G H Etilde b hE hpos i hbyz hb_card hW y msgClip hmsg_y
  dsimp only at h
  rw [hyi, hlamBar_y, hvar_y] at h
  exact h

private theorem ios_arc_clipped_weight_le {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (Etilde : Matrix V V ℝ)
    (b : ↥H → ℕ) (hE : Etilde ∈ Matrix.rowStochastic ℝ V)
    (hpos : ∀ u v : V, 0 < Etilde u v ↔ G.Adj u v ∨ u = v)
    (i : ↥H) (hbyz : ((G.neighborFinset i.1).filter (· ∉ H)).card ≤ b i)
    (hb_half : b i = 0 ∨ 2 * b i < (G.neighborFinset i.1).card)
    (lam : ↥H → EuclideanSpace ℝ (Fin d)) (msg : V → EuclideanSpace ℝ (Fin d))
    (hmsg : ∀ j : ↥H, msg j.1 = lam j) :
    let E := benignAdjMatrix G H Etilde
    let C := arcThreshold (G.neighborFinset i.1) (b i) msg
    let Sc := arcClippedSet G H i C lam
    let emin := benignMinWeight G H Etilde i
    ∑ j ∈ Sc, E i j ≤ min (1 - emin) ((b i : ℝ) * benignNbrMaxWeight G H Etilde i) := by
  intro E C Sc emin
  let S := benignClosedNbrs G H i
  have hE_nn := (Matrix.mem_rowStochastic_iff_sum.mp hE).1
  have hemin_pos : 0 < emin := benignMinWeight_pos G H Etilde hpos i
  have hE_min : ∀ j ∈ S, emin ≤ E i j := fun j hj ↦ benignMinWeight_le_benignAdjMatrix G H hE_nn hj
  have hE_sum : ∑ j ∈ S, E i j = 1 := by
    rw [← benignAdjMatrix_row_sum G H hE hpos i]
    exact (sum_benignClosedNbrs_eq G H Etilde i (fun j ↦ E i j) (fun _ h ↦ h)).symm
  have hSc_sub : Sc ⊆ S := arcClippedSet_subset_benignClosedNbrs G H i C lam
  have h1 : ∑ j ∈ Sc, E i j ≤ 1 - emin := by
    rcases hb_half with h0 | hlt
    · have hcard0 : Sc.card ≤ 0 := h0 ▸ arcClippedSet_card_le G H i (b i) lam msg hmsg
      rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hcard0), Finset.sum_empty]
      have hle1 := (benignAdjMatrix_pos_of_mem G H hE hpos (self_mem_benignClosedNbrs G H i)).2
      linarith [hE_min i (self_mem_benignClosedNbrs G H i)]
    · let NH : Finset ↥H := Finset.univ.filter fun j : ↥H ↦ G.Adj i.1 j.1
      have hNH_card : (G.neighborFinset i.1).card - b i ≤ NH.card := by
        let Hnbr : Finset V := (G.neighborFinset i.1).filter (· ∈ H)
        have hbij : Hnbr.card = NH.card := Finset.card_bij (fun v hv ↦ ⟨v,
            (Finset.mem_filter.mp hv).2⟩)
          (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (G.mem_neighborFinset _ _).mp (Finset.mem_filter.mp hv).1⟩)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun j hj ↦ ⟨j.1, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr
            (Finset.mem_filter.mp hj).2, j.2⟩, rfl⟩)
        have hbyz' : ((G.neighborFinset i.1).filter (fun x ↦ ¬ x ∈ H)).card ≤ b i := by
          convert hbyz
        have hpart : Hnbr.card + ((G.neighborFinset i.1).filter (fun x ↦ ¬ x ∈ H)).card =
            (G.neighborFinset i.1).card :=
          Finset.card_filter_add_card_filter_not (s := G.neighborFinset i.1) (· ∈ H)
        omega
      have hSc_card : Sc.card ≤ b i := arcClippedSet_card_le G H i (b i) lam msg hmsg
      have hpos_rem : 0 < (NH \ Sc).card := by
        have hs1 := Finset.card_sdiff_add_card_inter NH Sc
        have hs2 : (NH ∩ Sc).card ≤ Sc.card := Finset.card_le_card Finset.inter_subset_right
        omega
      obtain ⟨k₀, hk₀⟩ := Finset.card_pos.mp hpos_rem
      rw [Finset.mem_sdiff, Finset.mem_filter] at hk₀
      have hk₀_S : k₀ ∈ S := (mem_benignClosedNbrs G H i k₀).mpr (.inl hk₀.1.2)
      have hsub_erase : Sc ⊆ S.erase k₀ := fun j hj ↦
        Finset.mem_erase.mpr ⟨fun h ↦ hk₀.2 (h ▸ hj), hSc_sub hj⟩
      calc ∑ j ∈ Sc, E i j
          ≤ ∑ j ∈ S.erase k₀, E i j := Finset.sum_le_sum_of_subset_of_nonneg hsub_erase
            fun j hj _ ↦ hemin_pos.le.trans (hE_min j (Finset.erase_subset _ _ hj))
        _ = 1 - E i k₀ := by rw [← hE_sum, Finset.sum_erase_eq_sub hk₀_S]
        _ ≤ 1 - emin := by linarith [hE_min k₀ hk₀_S]
  have h2 : ∑ j ∈ Sc, E i j ≤ (b i : ℝ) * benignNbrMaxWeight G H Etilde i := by
    have hSc_card : (Sc.card : ℝ) ≤ (b i : ℝ) := by
      exact_mod_cast arcClippedSet_card_le G H i (b i) lam msg hmsg
    calc ∑ j ∈ Sc, E i j
        ≤ ∑ _j ∈ Sc, benignNbrMaxWeight G H Etilde i := Finset.sum_le_sum fun j hj ↦ by
          have hadj := ((mem_arcClippedSet G H i j C lam).mp hj).1
          have hji : i ≠ j := fun h ↦ G.ne_of_adj hadj (congrArg Subtype.val h)
          dsimp only [E]
          rw [benignAdjMatrix_offDiag G H Etilde hji, ite_eq_left_iff.mpr fun h ↦ absurd hadj h]
          exact le_fold_max_zero _ _ (Finset.mem_filter.mpr
            ⟨(G.mem_neighborFinset _ _).mpr hadj, j.2⟩)
      _ = (Sc.card : ℝ) * benignNbrMaxWeight G H Etilde i := by simp
      _ ≤ (b i : ℝ) * benignNbrMaxWeight G H Etilde i :=
          mul_le_mul_of_nonneg_right hSc_card (fold_max_zero_nonneg _ _)
  exact le_min h1 h2

/-- Appendix A-C (`\label{Definition1-IOS}` Case 1, repaired `S_i^c \ {i}` form): when
`‖\bar{λ}_i‖ ≤ C_i`, `∑_{arcClippedSet} E i j < 1`, and `S_i^c \ {i}` excludes `i`, `IOS(ARC)`
satisfies the contraction bound matching `\label{Definition1-IOS}`. -/
theorem lemma_iosArc_case1 {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (Etilde : Matrix V V ℝ)
    (b : ↥H → ℕ) (hE : Etilde ∈ Matrix.rowStochastic ℝ V)
    (hpos : ∀ u v : V, 0 < Etilde u v ↔ G.Adj u v ∨ u = v)
    (i : ↥H) (hbyz : ((G.neighborFinset i.1).filter (· ∉ H)).card ≤ b i)
    (hb_card : b i ≤ (G.neighborFinset i.1).card)
    (hW : iosMaxByzWeight G Etilde b i < 1 / 3)
    (lam : ↥H → EuclideanSpace ℝ (Fin d)) (msg : V → EuclideanSpace ℝ (Fin d))
    (hmsg : ∀ j : ↥H, msg j.1 = lam j)
    (hs_lt : ∑ j ∈ arcClippedSet G H i (arcThreshold (G.neighborFinset i.1) (b i) msg) lam,
      benignAdjMatrix G H Etilde i j < 1)
    (hlamBar : ‖∑ j ∈ benignClosedNbrs G H i, benignAdjMatrix G H Etilde i j • lam j‖ ≤
      arcThreshold (G.neighborFinset i.1) (b i) msg) :
    let E := benignAdjMatrix G H Etilde
    let S := benignClosedNbrs G H i
    let Sc := arcClippedSet G H i (arcThreshold (G.neighborFinset i.1) (b i) msg) lam
    let lamBar := ∑ j ∈ S, E i j • lam j
    let W := iosMaxByzWeight G Etilde b i
    let emin := benignMinWeight G H Etilde i
    ‖iosArcAggregate G H Etilde b i (lam i) msg - lamBar‖ ^ 2 ≤
      ((15 * W) ^ 2 / (emin ^ 2 * (1 - 3 * W) ^ 2) +
          (∑ j ∈ Sc, E i j) / (1 - ∑ j ∈ Sc, E i j)) *
        ∑ j ∈ S, E i j * ‖lam j - lamBar‖ ^ 2 := by
  intro E S Sc lamBar W emin
  let msgClip := arcClip (G.neighborFinset i.1) (b i) msg
  have hE_nn : ∀ j ∈ S, 0 ≤ E i j := fun j hj ↦ (benignAdjMatrix_pos_of_mem G H hE hpos hj).1.le
  have hE_sum : ∑ j ∈ S, E i j = 1 := by
    rw [← benignAdjMatrix_row_sum G H hE hpos i]
    exact (sum_benignClosedNbrs_eq G H Etilde i (fun j ↦ E i j) (fun _ h ↦ h)).symm
  have hbase := ios_arc_hbase G H Etilde b hE hpos i hbyz hb_card hW lam msg
  rw [iosArcAggregate_def]
  exact lemma_agg_arc_case1 G H E (b i) i lam msg (iosAggregate G H Etilde b i (lam i) msgClip)
    ((15 * W) ^ 2 / (emin ^ 2 * (1 - 3 * W) ^ 2)) (by positivity) hmsg hE_nn hE_sum hs_lt
    hlamBar hbase

/-- Repaired global contraction constant for `IOS(ARC)` valid unconditionally for all `\lambda`. -/
noncomputable def iosArcContractionConst {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (Etilde : Matrix V V ℝ)
    (b : ↥H → ℕ) : ℝ :=
  (Finset.univ : Finset ↥H).fold max (0 : ℝ) fun i ↦
    let W := iosMaxByzWeight G Etilde b i
    let emin := benignMinWeight G H Etilde i
    let rhoTilde := (15 * W) ^ 2 / (emin ^ 2 * (1 - 3 * W) ^ 2)
    let sUb := min (1 - emin) ((b i : ℝ) * benignNbrMaxWeight G H Etilde i)
    2 * rhoTilde * (6 + 4 * sUb / emin) + 2 * sUb * (2 + 2 * sUb / emin)

/-- Repaired `IOS(ARC)` `PropertyOne` (`\label{Definition1-IOS}`): holds unconditionally for all
`\lambda` (without `‖\bar{λ}_i‖ ≤ C_i` or `E` doubly stochastic) whenever `W_i < 1 / 3`,
`(N_i \ H).card ≤ b i ≤ N_i.card`, and `b i = 0 ∨ 2 * b i < N_i.card`. -/
theorem lemma_iosArc_propertyOne {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (Etilde : Matrix V V ℝ)
    (b : ↥H → ℕ) (hE : Etilde ∈ Matrix.rowStochastic ℝ V)
    (hpos : ∀ u v : V, 0 < Etilde u v ↔ G.Adj u v ∨ u = v)
    (hbyz : ∀ i : ↥H, ((G.neighborFinset i.1).filter (· ∉ H)).card ≤ b i)
    (hb_card : ∀ i : ↥H, b i ≤ (G.neighborFinset i.1).card)
    (hb_half : ∀ i : ↥H, b i = 0 ∨ 2 * b i < (G.neighborFinset i.1).card)
    (hW : ∀ i : ↥H, iosMaxByzWeight G Etilde b i < 1 / 3) :
    PropertyOne (d := d) G H (iosArcAggregate G H Etilde b)
      (iosArcContractionConst G H Etilde b) (benignAdjMatrix G H Etilde) := by
  refine ⟨fold_max_zero_nonneg _ _, fun _ _ hv ↦ benignAdjMatrix_pos_of_mem G H hE hpos hv,
    fun _ _ hv ↦ benignAdjMatrix_zero_of_notMem G H Etilde hv,
    fun u ↦ benignAdjMatrix_row_sum G H hE hpos u, fun i lam msg hmsg ↦ ?_⟩
  let E := benignAdjMatrix G H Etilde
  let S := benignClosedNbrs G H i
  let msgClip := arcClip (G.neighborFinset i.1) (b i) msg
  let W := iosMaxByzWeight G Etilde b i
  let emin := benignMinWeight G H Etilde i
  let rhoTilde := (15 * W) ^ 2 / (emin ^ 2 * (1 - 3 * W) ^ 2)
  let sUb := min (1 - emin) ((b i : ℝ) * benignNbrMaxWeight G H Etilde i)
  have hE_nn := (Matrix.mem_rowStochastic_iff_sum.mp hE).1
  have hemin_pos : 0 < emin := benignMinWeight_pos G H Etilde hpos i
  have hE_min : ∀ j ∈ S, emin ≤ E i j := fun j hj ↦ benignMinWeight_le_benignAdjMatrix G H hE_nn hj
  have hE_sum : ∑ j ∈ S, E i j = 1 := by
    rw [← benignAdjMatrix_row_sum G H hE hpos i]
    exact (sum_benignClosedNbrs_eq G H Etilde i (fun j ↦ E i j) (fun _ h ↦ h)).symm
  have hsUb_nn : 0 ≤ sUb := by
    refine le_min ?_ (mul_nonneg (Nat.cast_nonneg _) (fold_max_zero_nonneg _ _))
    have hle1 := (benignAdjMatrix_pos_of_mem G H hE hpos (self_mem_benignClosedNbrs G H i)).2
    linarith [hE_min i (self_mem_benignClosedNbrs G H i)]
  have hs_ub := ios_arc_clipped_weight_le G H Etilde b hE hpos i (hbyz i) (hb_half i) lam msg hmsg
  have hbase := ios_arc_hbase G H Etilde b hE hpos i (hbyz i) (hb_card i) (hW i) lam msg
  have hrep := lemma_agg_arc_repaired G H E (b i) i lam msg
    (iosAggregate G H Etilde b i (lam i) msgClip) rhoTilde emin sUb (by positivity) hemin_pos
    hsUb_nn hmsg hE_min hE_sum (hbyz i) (hb_half i) hs_ub hbase
  have hlamBar_eq : ∑ j : ↥H, E i j • lam j = ∑ j ∈ S, E i j • lam j :=
    sum_benignClosedNbrs_eq G H Etilde i (fun j ↦ E i j • lam j)
      (fun j hj ↦ by dsimp only [E]; rw [hj, zero_smul])
  have hvar_eq : ∑ j : ↥H, E i j * ‖lam j - ∑ k : ↥H, E i k • lam k‖ ^ 2 =
      ∑ j ∈ S, E i j * ‖lam j - ∑ k ∈ S, E i k • lam k‖ ^ 2 := by
    rw [hlamBar_eq]
    exact sum_benignClosedNbrs_eq G H Etilde i
      (fun j ↦ E i j * ‖lam j - ∑ k ∈ S, E i k • lam k‖ ^ 2)
      (fun j hj ↦ by dsimp only [E]; rw [hj, zero_mul])
  have hle_ρ : 2 * rhoTilde * (6 + 4 * sUb / emin) + 2 * sUb * (2 + 2 * sUb / emin) ≤
      iosArcContractionConst G H Etilde b :=
    le_fold_max_zero Finset.univ (fun k ↦
      let Wk := iosMaxByzWeight G Etilde b k
      let emink := benignMinWeight G H Etilde k
      let rhoTildek := (15 * Wk) ^ 2 / (emink ^ 2 * (1 - 3 * Wk) ^ 2)
      let sUbk := min (1 - emink) ((b k : ℝ) * benignNbrMaxWeight G H Etilde k)
      2 * rhoTildek * (6 + 4 * sUbk / emink) + 2 * sUbk * (2 + 2 * sUbk / emink))
      (Finset.mem_univ i)
  have hvar_nn : 0 ≤ ∑ j ∈ S, E i j * ‖lam j - ∑ k ∈ S, E i k • lam k‖ ^ 2 :=
    Finset.sum_nonneg fun j hj ↦ mul_nonneg (hemin_pos.le.trans (hE_min j hj)) (sq_nonneg _)
  rw [iosArcAggregate_def, hvar_eq, hlamBar_eq]
  exact hrep.trans (mul_le_mul_of_nonneg_right hle_ρ hvar_nn)

end IOSARCPropertyOne

end Papers.arxiv_2508_08658
