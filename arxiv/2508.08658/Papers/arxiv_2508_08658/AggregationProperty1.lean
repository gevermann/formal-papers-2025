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

public import Papers.arxiv_2508_08658.Aggregation

/-!
# Property 1 for `CTM` (`arXiv:2508.08658`, Appendix A-C)

Formalizes the proof that coordinate-wise trimmed mean (`CTM`) satisfies `PropertyOne` in
arbitrary dimensions (`\label{Definition1-CTM}` of Runhua Wang, Qing Ling, Hoi-To Wai, and Zhi
Tian, *Byzantine-Resilient Decentralized Online Resource Allocation*, `arXiv:2508.08658`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `ctmUniformMatrix`, `ctmUniformMatrix_row_sum`, `ctmUniformMatrix_pos_of_mem`: uniform benign
  weight matrix `E` with entries `(|N_i ∩ H ∪ {i}|)⁻¹`.
- `benignClosedNbrs_card`: identity `|N_i ∩ H ∪ {i}| = |N_i| - |N_i \ H| + 1`.
- `ctmContractionConst`: contraction constant
  `max_{i ∈ H} 6 b_i (|N_i| - b_i + 1) / (|N_i| - 2 b_i + 1)^2`.
- `lemma_ctm_propertyOne`: `PropertyOne` for `ctmAggregate` (`\label{Definition1-CTM}`).
-/

@[expose] public section

namespace Papers.arxiv_2508_08658

open Finset Matrix
open scoped BigOperators InnerProductSpace

/-! ### 1. Algebraic and Combinatorial Helpers -/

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

private lemma sum_sq_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ x ∈ s, f x) ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, f x ^ 2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) f

private lemma sum_le_sum_of_card_le_of_le {α : Type*} (A C : Finset α) {g : α → ℝ}
    (hcard : A.card ≤ C.card) (hgA : ∀ a ∈ A, 0 ≤ g a) (hgC : ∀ c ∈ C, 0 ≤ g c)
    (hle : ∀ a ∈ A, ∀ c ∈ C, g a ≤ g c) :
    ∑ a ∈ A, g a ≤ ∑ c ∈ C, g c := by
  by_cases hA : A.Nonempty
  · let M : ℝ := A.sup' hA g
    obtain ⟨a₀, ha₀A, ha₀_eq⟩ := Finset.exists_mem_eq_sup' hA g
    have hM_nn : 0 ≤ M := by dsimp only [M]; rw [ha₀_eq]; exact hgA a₀ ha₀A
    calc ∑ a ∈ A, g a
        ≤ ∑ _a ∈ A, M := Finset.sum_le_sum fun a ha ↦ Finset.le_sup' g ha
      _ = (A.card : ℝ) * M := by simp
      _ ≤ (C.card : ℝ) * M := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hM_nn
      _ = ∑ _c ∈ C, M := by simp
      _ ≤ ∑ c ∈ C, g c := Finset.sum_le_sum fun c hc ↦ (le_of_eq ha₀_eq).trans (hle a₀ ha₀A c hc)
  · rw [Finset.not_nonempty_iff_eq_empty] at hA; subst hA
    simpa using Finset.sum_nonneg hgC

private lemma two_mul_norm_add_sq {E : Type*} [SeminormedAddCommGroup E] (a b : E) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have htri : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

end Helpers

/-! ### 2. `CTM` Satisfies `PropertyOne` (`\label{Definition1-CTM}`) -/

section CTMPropertyOne

/-- Uniform row-stochastic benign weight matrix `E` associated with `CTM`
(`\label{Definition1-CTM}`). -/
noncomputable def ctmUniformMatrix {V : Type*} (G : SimpleGraph V) (H : Finset V) :
    Matrix ↥H ↥H ℝ :=
  Matrix.of fun i j ↦
    @ite _ (j ∈ benignClosedNbrs G H i) (Classical.propDecidable _)
      ((benignClosedNbrs G H i).card : ℝ)⁻¹ 0

theorem ctmUniformMatrix_def {V : Type*} (G : SimpleGraph V) (H : Finset V) :
    ctmUniformMatrix G H = Matrix.of fun i j ↦
      @ite _ (j ∈ benignClosedNbrs G H i) (Classical.propDecidable _)
        ((benignClosedNbrs G H i).card : ℝ)⁻¹ 0 := rfl

theorem ctmUniformMatrix_apply_of_mem {V : Type*} (G : SimpleGraph V) (H : Finset V)
    {i j : ↥H} (hj : j ∈ benignClosedNbrs G H i) :
    ctmUniformMatrix G H i j = ((benignClosedNbrs G H i).card : ℝ)⁻¹ := by
  dsimp only [ctmUniformMatrix, Matrix.of_apply]
  split_ifs; rfl

theorem ctmUniformMatrix_apply_of_notMem {V : Type*} (G : SimpleGraph V) (H : Finset V)
    {i j : ↥H} (hj : j ∉ benignClosedNbrs G H i) :
    ctmUniformMatrix G H i j = 0 := by
  dsimp only [ctmUniformMatrix, Matrix.of_apply]
  split_ifs; rfl

theorem ctmUniformMatrix_row_sum {V : Type*} (G : SimpleGraph V) (H : Finset V)
    (i : ↥H) : ∑ j : ↥H, ctmUniformMatrix G H i j = 1 := by
  have hcard : 0 < (benignClosedNbrs G H i).card :=
    Finset.card_pos.mpr ⟨i, self_mem_benignClosedNbrs G H i⟩
  rw [← Finset.sum_subset (Finset.subset_univ (benignClosedNbrs G H i))
    fun j _ hj ↦ ctmUniformMatrix_apply_of_notMem G H hj,
    Finset.sum_congr rfl fun j hj ↦ ctmUniformMatrix_apply_of_mem G H hj,
    Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hcard.ne')]

theorem ctmUniformMatrix_pos_of_mem {V : Type*} (G : SimpleGraph V) (H : Finset V)
    {i j : ↥H} (hj : j ∈ benignClosedNbrs G H i) :
    0 < ctmUniformMatrix G H i j ∧ ctmUniformMatrix G H i j ≤ 1 := by
  have h1 : 1 ≤ (benignClosedNbrs G H i).card :=
    Finset.card_pos.mpr ⟨i, self_mem_benignClosedNbrs G H i⟩
  rw [ctmUniformMatrix_apply_of_mem G H hj]
  exact ⟨inv_pos.mpr (Nat.cast_pos.mpr h1),
    inv_le_one_of_one_le₀ (by exact_mod_cast h1)⟩

/-- Benign closed-neighborhood size `|N_i ∩ H ∪ {i}| = |N_i| - |N_i \ H| + 1`. -/
theorem benignClosedNbrs_card {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (H : Finset V) (i : ↥H) :
    (benignClosedNbrs G H i).card =
      (G.neighborFinset i.1).card - ((G.neighborFinset i.1).filter (· ∉ H)).card + 1 := by
  let S : Finset V := insert i.1 ((G.neighborFinset i.1).filter (· ∈ H))
  have hbij : (benignClosedNbrs G H i).card = S.card := by
    refine Finset.card_bij (fun j _ ↦ j.1)
      (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h) (fun v hv ↦ ?_)
    · rw [mem_benignClosedNbrs] at hj
      rcases hj with hadj | rfl
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨(G.mem_neighborFinset _ _).mpr hadj, j.2⟩)
      · exact Finset.mem_insert_self _ _
    · rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact ⟨i, self_mem_benignClosedNbrs G H i, rfl⟩
      · rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hv'
        exact ⟨⟨v, hv'.2⟩, (mem_benignClosedNbrs G H i _).mpr (.inl hv'.1), rfl⟩
  have hnot : i.1 ∉ (G.neighborFinset i.1).filter (· ∈ H) := fun h ↦
    G.notMem_neighborFinset_self i.1 (Finset.mem_filter.mp h).1
  have hpart : ((G.neighborFinset i.1).filter (· ∈ H)).card +
      ((G.neighborFinset i.1).filter (· ∉ H)).card = (G.neighborFinset i.1).card := by
    convert Finset.card_filter_add_card_filter_not (s := G.neighborFinset i.1) (· ∈ H)
  rw [hbij, Finset.card_insert_of_notMem hnot]; omega

/-- Contraction constant `max_{i ∈ H} 6 b_i (|N_i| - b_i + 1) / (|N_i| - 2 b_i + 1)^2` for
`CTM` (`\label{Definition1-CTM}`). -/
noncomputable def ctmContractionConst {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (H : Finset V) (b : ↥H → ℕ) : ℝ :=
  (Finset.univ : Finset ↥H).fold max (0 : ℝ) fun i ↦
    6 * (b i : ℝ) * (((G.neighborFinset i.1).card : ℝ) - (b i : ℝ) + 1) /
      (((G.neighborFinset i.1).card : ℝ) - 2 * (b i : ℝ) + 1) ^ 2

theorem ctmContractionConst_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (H : Finset V) (b : ↥H → ℕ) :
    ctmContractionConst G H b = (Finset.univ : Finset ↥H).fold max (0 : ℝ) fun i ↦
      6 * (b i : ℝ) * (((G.neighborFinset i.1).card : ℝ) - (b i : ℝ) + 1) /
        (((G.neighborFinset i.1).card : ℝ) - 2 * (b i : ℝ) + 1) ^ 2 := rfl

private theorem tmSortedList_pairwise_sq {V : Type*} (N : Finset V) (f : V → ℝ) :
    (tmSortedList N f).Pairwise (fun a b ↦ f a ≤ f b) := by
  refine (List.pairwise_mergeSort
    (le := fun a b ↦ @decide (f a ≤ f b) (Classical.propDecidable _))
    (fun a b c h1 h2 ↦ by
      simp only [decide_eq_true_eq] at h1 h2 ⊢; exact h1.trans h2)
    (fun a b ↦ by rcases le_total (f a) (f b) with h | h <;> simp [h]) _).imp ?_
  intro a b h; exact (@decide_eq_true_eq _ (Classical.propDecidable _)).mp h

private theorem pairwise_getElem_of_le {α : Type*} {R : α → α → Prop} {l : List α}
    (hpw : l.Pairwise R) (hR : ∀ x, R x x) {i j : ℕ} (hi : i < l.length)
    (hj : j < l.length) (hij : i ≤ j) : R l[i] l[j] :=
  (eq_or_lt_of_le hij).elim (fun heq ↦ heq ▸ hR _) (hpw.rel_getElem_of_lt hi hj)

private theorem tm_scalar_contraction {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (b : ↥H → ℕ) (i : ↥H)
    (hb_eq : b i = ((G.neighborFinset i.1).filter (· ∉ H)).card)
    (hb_half : 2 * b i ≤ (G.neighborFinset i.1).card)
    (fH : ↥H → ℝ) (f0 : V → ℝ) (hf : ∀ j : ↥H, f0 j.1 = fH j) :
    let m : ℝ := ∑ j : ↥H, ctmUniformMatrix G H i j * fH j
    (tmAggregate G H b i (fH i) f0 - m) ^ 2 ≤
      (6 * (b i : ℝ) * (((G.neighborFinset i.1).card : ℝ) - (b i : ℝ) + 1) /
        (((G.neighborFinset i.1).card : ℝ) - 2 * (b i : ℝ) + 1) ^ 2) *
        ∑ j : ↥H, ctmUniformMatrix G H i j * (fH j - m) ^ 2 := by
  classical
  let N := G.neighborFinset i.1
  let Bfin := N.filter (· ∉ H)
  let Hfin := N.filter (· ∈ H)
  have hb_eq' : b i = Bfin.card := hb_eq
  have hb_half' : 2 * b i ≤ N.card := hb_half
  let L := tmSortedList N f0
  let L1 := L.take (b i)
  let L2 := tmRetainedList N (b i) f0
  let L3 := L.drop (N.card - b i)
  have hL2_def : L2 = (L.drop (b i)).take (N.card - 2 * b i) := rfl
  have hperm : List.Perm L N.toList := List.mergeSort_perm _ _
  have hnd : L.Nodup := (N.nodup_toList).perm hperm.symm
  have hlen : L.length = N.card := by rw [hperm.length_eq, Finset.length_toList]
  have hsplit : L1 ++ L2 ++ L3 = L := by
    have hd1 : (L.drop (b i)).take (N.card - 2 * b i) ++
        (L.drop (b i)).drop (N.card - 2 * b i) = L.drop (b i) := List.take_append_drop _ _
    have hd2 : (L.drop (b i)).drop (N.card - 2 * b i) = L3 := by
      rw [List.drop_drop, show b i + (N.card - 2 * b i) = N.card - b i by omega]
    calc L1 ++ L2 ++ L3
        = L1 ++ ((L.drop (b i)).take (N.card - 2 * b i) ++ L3) := by
            rw [List.append_assoc, hL2_def]
      _ = L1 ++ L.drop (b i) := by rw [← hd2, hd1]
      _ = L := List.take_append_drop _ _
  have hnd123 : (L1 ++ L2 ++ L3).Nodup := hsplit ▸ hnd
  have hnd1 : L1.Nodup := (List.nodup_append.mp (List.nodup_append.mp hnd123).1).1
  have hnd2 : L2.Nodup := (List.nodup_append.mp (List.nodup_append.mp hnd123).1).2.1
  have hnd3 : L3.Nodup := (List.nodup_append.mp hnd123).2.1
  have hdisj12 : Disjoint L1.toFinset L2.toFinset := Finset.disjoint_left.mpr fun x h1 h2 ↦
    (List.nodup_append.mp (List.nodup_append.mp hnd123).1).2.2 x
      (List.mem_toFinset.mp h1) x (List.mem_toFinset.mp h2) rfl
  have hdisj13 : Disjoint L1.toFinset L3.toFinset := Finset.disjoint_left.mpr fun x h1 h3 ↦
    (List.nodup_append.mp hnd123).2.2 x (List.mem_append_left _ (List.mem_toFinset.mp h1)) x
      (List.mem_toFinset.mp h3) rfl
  have hdisj23 : Disjoint L2.toFinset L3.toFinset := Finset.disjoint_left.mpr fun x h2 h3 ↦
    (List.nodup_append.mp hnd123).2.2 x (List.mem_append_right _ (List.mem_toFinset.mp h2)) x
      (List.mem_toFinset.mp h3) rfl
  have hL1_sub : L1.toFinset ⊆ N := fun x hx ↦ Finset.mem_toList.mp
    (hperm.subset (List.mem_of_mem_take (List.mem_toFinset.mp hx)))
  have hL2_sub : L2.toFinset ⊆ N := fun x hx ↦ Finset.mem_toList.mp (hperm.subset (hsplit ▸
    List.mem_append_left _ (List.mem_append_right _ (List.mem_toFinset.mp hx))))
  have hL3_sub : L3.Nodup ∧ L3.toFinset ⊆ N := ⟨hnd3, fun x hx ↦ Finset.mem_toList.mp
    (hperm.subset (hsplit ▸ List.mem_append_right _ (List.mem_toFinset.mp hx)))⟩
  have hiN : i.1 ∉ N := G.notMem_neighborFinset_self i.1
  let Ufin : Finset V := insert i.1 L2.toFinset
  let Sfin : Finset V := insert i.1 Hfin
  have hU_card : Ufin.card = N.card - 2 * b i + 1 := by
    have hnot : i.1 ∉ L2.toFinset := fun h ↦ hiN (hL2_sub h)
    rw [Finset.card_insert_of_notMem hnot, List.toFinset_card_of_nodup hnd2, hL2_def,
      List.length_take, List.length_drop, hlen]; omega
  have hS_card : Sfin.card = N.card - b i + 1 := by
    have hnot : i.1 ∉ Hfin := fun h ↦ hiN (Finset.mem_filter.mp h).1
    have hpart : Hfin.card + Bfin.card = N.card := by
      dsimp only [Hfin, Bfin]
      convert Finset.card_filter_add_card_filter_not (s := N) (· ∈ H)
    rw [Finset.card_insert_of_notMem hnot]; omega
  have hL1_card : L1.toFinset.card = b i := by
    rw [List.toFinset_card_of_nodup hnd1, List.length_take, hlen]; omega
  have hL3_card : L3.toFinset.card = b i := by
    rw [List.toFinset_card_of_nodup hnd3, List.length_drop, hlen]; omega
  let m : ℝ := ∑ j : ↥H, ctmUniformMatrix G H i j * fH j
  have hm_eq : m = (Sfin.card : ℝ)⁻¹ * ∑ v ∈ Sfin, f0 v := by
    dsimp only [m]
    have hsum_s : ∑ j : ↥H, ctmUniformMatrix G H i j * fH j =
        ∑ j ∈ benignClosedNbrs G H i, ((benignClosedNbrs G H i).card : ℝ)⁻¹ * fH j := by
      rw [← Finset.sum_subset (Finset.subset_univ (benignClosedNbrs G H i))
        fun j _ hj ↦ by rw [ctmUniformMatrix_apply_of_notMem G H hj, zero_mul]]
      exact Finset.sum_congr rfl fun j hj ↦ by rw [ctmUniformMatrix_apply_of_mem G H hj]
    have hcard_S : (benignClosedNbrs G H i).card = Sfin.card := by
      rw [benignClosedNbrs_card, hS_card]; dsimp only [N]; rw [hb_eq]
    have hsum_bij : ∑ j ∈ benignClosedNbrs G H i, fH j = ∑ v ∈ Sfin, f0 v := by
      refine Finset.sum_bij (fun j _ ↦ j.1) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun v hv ↦ ?_) (fun j _ ↦ (hf j).symm)
      · rw [mem_benignClosedNbrs] at hj
        rcases hj with hadj | rfl
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
            ⟨(G.mem_neighborFinset _ _).mpr hadj, j.2⟩)
        · exact Finset.mem_insert_self _ _
      · rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact ⟨i, self_mem_benignClosedNbrs G H i, rfl⟩
        · rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hv'
          exact ⟨⟨v, hv'.2⟩, (mem_benignClosedNbrs G H i _).mpr (.inl hv'.1), rfl⟩
    rw [hsum_s, ← Finset.mul_sum, hcard_S, hsum_bij]
  have hm_zero : ∑ v ∈ Sfin, (f0 v - m) = 0 := by
    have hSc_pos : (Sfin.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by rw [hS_card]; omega)
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hm_eq]
    field_simp [hSc_pos]; ring
  have hU_len : (L2.length : ℝ) + 1 = (Ufin.card : ℝ) := by
    have hnot : i.1 ∉ L2.toFinset := fun h ↦ hiN (hL2_sub h)
    rw [Finset.card_insert_of_notMem hnot, List.toFinset_card_of_nodup hnd2, Nat.cast_add,
      Nat.cast_one, add_comm]
  have htm_diff : (Ufin.card : ℝ) * (tmAggregate G H b i (fH i) f0 - m) =
      ∑ u ∈ Ufin \ Sfin, (f0 u - m) - ∑ v ∈ Sfin \ Ufin, (f0 v - m) := by
    have hUpos : (Ufin.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by rw [hU_card]; omega)
    have hL2_sum : (L2.map f0).sum = ∑ u ∈ L2.toFinset, f0 u := by
      rw [← List.sum_toFinset _ hnd2]
    have hU_sum : fH i + (L2.map f0).sum = ∑ u ∈ Ufin, f0 u := by
      have hnot : i.1 ∉ L2.toFinset := fun h ↦ hiN (hL2_sub h)
      rw [hL2_sum, ← hf i, ← Finset.sum_insert hnot]
    have htm_eq : (Ufin.card : ℝ) * (tmAggregate G H b i (fH i) f0 - m) =
        ∑ u ∈ Ufin, (f0 u - m) := by
      rw [tmAggregate_def, show 1 + (L2.length : ℝ) = (Ufin.card : ℝ) by linarith, hU_sum,
        mul_sub, mul_div_cancel₀ _ hUpos, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [htm_eq, ← sub_zero (∑ u ∈ Ufin, (f0 u - m)), ← hm_zero,
      ← Finset.sum_sdiff (Finset.inter_subset_left (s₁ := Ufin) (s₂ := Sfin)),
      Finset.sdiff_inter_self_left,
      ← Finset.sum_sdiff (Finset.inter_subset_left (s₁ := Sfin) (s₂ := Ufin)),
      Finset.sdiff_inter_self_left, Finset.inter_comm Sfin Ufin]
    ring
  have hUS_eq : Ufin \ Sfin = L2.toFinset.filter (· ∉ H) := by
    ext x; simp only [Finset.mem_sdiff, Ufin, Sfin, Finset.mem_insert, Finset.mem_filter, Hfin]
    constructor
    · rintro ⟨rfl | hx2, hnot⟩
      · exact absurd (Or.inl rfl) hnot
      · exact ⟨hx2, fun hxH ↦ hnot (Or.inr ⟨hL2_sub hx2, hxH⟩)⟩
    · rintro ⟨hx2, hxH⟩
      refine ⟨Or.inr hx2, fun h ↦ ?_⟩
      rcases h with rfl | ⟨_, h'⟩
      · exact hxH i.2
      · exact hxH h'
  have hUS_sub_B : Ufin \ Sfin ⊆ Bfin := by
    rw [hUS_eq]; intro x hx; rw [Finset.mem_filter] at hx
    exact Finset.mem_filter.mpr ⟨hL2_sub hx.1, hx.2⟩
  have hUS_card : (Ufin \ Sfin).card ≤ b i := by
    have h1 := Finset.card_le_card hUS_sub_B
    have hB : Bfin.card = b i := hb_eq'.symm
    omega
  have hSU_card : (Sfin \ Ufin).card ≤ 2 * b i := by
    have hs1 := Finset.card_sdiff_add_card_inter Sfin Ufin
    have hs2 := Finset.card_sdiff_add_card_inter Ufin Sfin
    rw [Finset.inter_comm Sfin Ufin] at hs1; omega
  let H1 := L1.toFinset.filter (· ∈ H)
  let H3 := L3.toFinset.filter (· ∈ H)
  have hH1_sub : H1 ⊆ Sfin \ Ufin := by
    intro x hx; rw [Finset.mem_filter] at hx
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨hL1_sub hx.1, hx.2⟩), fun hxU ↦ ?_⟩
    rcases Finset.mem_insert.mp hxU with rfl | hx2
    · exact hiN (hL1_sub hx.1)
    · exact Finset.disjoint_left.mp hdisj12 hx.1 hx2
  have hH3_sub : H3 ⊆ Sfin \ Ufin := by
    intro x hx; rw [Finset.mem_filter] at hx
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨hL3_sub.2 hx.1, hx.2⟩), fun hxU ↦ ?_⟩
    rcases Finset.mem_insert.mp hxU with rfl | hx2
    · exact hiN (hL3_sub.2 hx.1)
    · exact Finset.disjoint_left.mp hdisj23 hx2 hx.1
  have hH13_disj : Disjoint H1 H3 := Finset.disjoint_left.mpr fun x h1 h3 ↦
    Finset.disjoint_left.mp hdisj13 (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h3).1
  have h1_card_le : (Ufin \ Sfin).card ≤ H1.card := by
    let B1 := L1.toFinset.filter (· ∉ H)
    have hdisjB : Disjoint B1 (Ufin \ Sfin) := Finset.disjoint_left.mpr fun x h1 h2 ↦ by
      rw [hUS_eq, Finset.mem_filter] at h2
      exact Finset.disjoint_left.mp hdisj12 (Finset.mem_filter.mp h1).1 h2.1
    have hsubB : B1 ∪ (Ufin \ Sfin) ⊆ Bfin := Finset.union_subset
      (fun x hx ↦ Finset.mem_filter.mpr ⟨hL1_sub (Finset.mem_filter.mp hx).1,
        (Finset.mem_filter.mp hx).2⟩) hUS_sub_B
    have hsumB : (B1 ∪ (Ufin \ Sfin)).card ≤ b i := by
      have h1 := (Finset.card_le_card hsubB)
      have h2 := hb_eq'.symm
      omega
    rw [Finset.card_union_of_disjoint hdisjB] at hsumB
    have hpart1 := Finset.card_filter_add_card_filter_not (s := L1.toFinset) (· ∈ H)
    rw [hL1_card] at hpart1; dsimp only [H1, B1] at hpart1 hsumB ⊢; omega
  have h3_card_le : (Ufin \ Sfin).card ≤ H3.card := by
    let B3 := L3.toFinset.filter (· ∉ H)
    have hdisjB : Disjoint B3 (Ufin \ Sfin) := Finset.disjoint_left.mpr fun x h3 h2 ↦ by
      rw [hUS_eq, Finset.mem_filter] at h2
      exact Finset.disjoint_left.mp hdisj23 h2.1 (Finset.mem_filter.mp h3).1
    have hsubB : B3 ∪ (Ufin \ Sfin) ⊆ Bfin := Finset.union_subset
      (fun x hx ↦ Finset.mem_filter.mpr ⟨hL3_sub.2 (Finset.mem_filter.mp hx).1,
        (Finset.mem_filter.mp hx).2⟩) hUS_sub_B
    have hsumB : (B3 ∪ (Ufin \ Sfin)).card ≤ b i := by
      have h1 := (Finset.card_le_card hsubB)
      have h2 := hb_eq'.symm
      omega
    rw [Finset.card_union_of_disjoint hdisjB] at hsumB
    have hpart3 := Finset.card_filter_add_card_filter_not (s := L3.toFinset) (· ∈ H)
    rw [hL3_card] at hpart3; dsimp only [H3, B3] at hpart3 hsumB ⊢; omega
  have hpw := tmSortedList_pairwise_sq N f0
  have hL1_le_L2 : ∀ a ∈ L1, ∀ c ∈ L2, f0 a ≤ f0 c := by
    intro a ha c hc
    obtain ⟨ia, hia, rfl⟩ := List.mem_iff_getElem.mp ha
    obtain ⟨ic, hic, rfl⟩ := List.mem_iff_getElem.mp hc
    simp only [L1, List.length_take] at hia
    rw [hL2_def] at hic
    simp only [List.length_take, List.length_drop] at hic
    have hia_L : ia < L.length := by rw [hlen]; omega
    have hic_L : b i + ic < L.length := by rw [hlen]; omega
    simpa [L1, hL2_def] using pairwise_getElem_of_le hpw (fun _ ↦ le_rfl) hia_L hic_L (by omega)
  have hL2_le_L3 : ∀ c ∈ L2, ∀ a ∈ L3, f0 c ≤ f0 a := by
    intro c hc a ha
    obtain ⟨ic, hic, rfl⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨ia, hia, rfl⟩ := List.mem_iff_getElem.mp ha
    rw [hL2_def] at hic
    simp only [List.length_take, List.length_drop] at hic
    simp only [L3, List.length_drop] at hia
    have hic_L : b i + ic < L.length := by rw [hlen]; omega
    have hia_L : (N.card - b i) + ia < L.length := by rw [hlen]; omega
    simpa [hL2_def, L3] using pairwise_getElem_of_le hpw (fun _ ↦ le_rfl) hic_L hia_L (by omega)
  let Ble := (Ufin \ Sfin).filter (fun u ↦ f0 u ≤ m)
  let Bgt := (Ufin \ Sfin).filter (fun u ↦ m < f0 u)
  have hBle_le : ∑ u ∈ Ble, (f0 u - m) ^ 2 ≤ ∑ h ∈ H1, (f0 h - m) ^ 2 := by
    refine sum_le_sum_of_card_le_of_le Ble H1
      ((Finset.card_filter_le _ _).trans h1_card_le) (fun _ _ ↦ sq_nonneg _)
      (fun _ _ ↦ sq_nonneg _) (fun u hu h hh ↦ ?_)
    rw [Finset.mem_filter, hUS_eq, Finset.mem_filter] at hu
    have hle := hL1_le_L2 h (List.mem_toFinset.mp (Finset.mem_filter.mp hh).1) u
      (List.mem_toFinset.mp hu.1.1)
    nlinarith [hu.2]
  have hBgt_le : ∑ u ∈ Bgt, (f0 u - m) ^ 2 ≤ ∑ h ∈ H3, (f0 h - m) ^ 2 := by
    refine sum_le_sum_of_card_le_of_le Bgt H3
      ((Finset.card_filter_le _ _).trans h3_card_le) (fun _ _ ↦ sq_nonneg _)
      (fun _ _ ↦ sq_nonneg _) (fun u hu h hh ↦ ?_)
    rw [Finset.mem_filter, hUS_eq, Finset.mem_filter] at hu
    have hle := hL2_le_L3 u (List.mem_toFinset.mp hu.1.1) h
      (List.mem_toFinset.mp (Finset.mem_filter.mp hh).1)
    nlinarith [hu.2]
  have hbyz_le_benign : ∑ u ∈ Ufin \ Sfin, (f0 u - m) ^ 2 ≤
      ∑ v ∈ Sfin \ Ufin, (f0 v - m) ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not (Ufin \ Sfin) (fun u ↦ f0 u ≤ m)]
    have hBgt_eq : (Ufin \ Sfin).filter (fun u ↦ ¬ f0 u ≤ m) = Bgt := by
      ext u; simp [Bgt, not_le]
    rw [hBgt_eq]
    calc ∑ u ∈ Ble, (f0 u - m) ^ 2 + ∑ u ∈ Bgt, (f0 u - m) ^ 2
        ≤ ∑ h ∈ H1, (f0 h - m) ^ 2 + ∑ h ∈ H3, (f0 h - m) ^ 2 := add_le_add hBle_le hBgt_le
      _ = ∑ h ∈ H1 ∪ H3, (f0 h - m) ^ 2 := (Finset.sum_union hH13_disj).symm
      _ ≤ ∑ v ∈ Sfin \ Ufin, (f0 v - m) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hH1_sub hH3_sub)
            fun _ _ _ ↦ sq_nonneg _
  have hsum_drop_le : ∑ v ∈ Sfin \ Ufin, (f0 v - m) ^ 2 ≤ ∑ v ∈ Sfin, (f0 v - m) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ ↦ sq_nonneg _
  have hmain_sq : ((Ufin.card : ℝ) * (tmAggregate G H b i (fH i) f0 - m)) ^ 2 ≤
      6 * (b i : ℝ) * ∑ v ∈ Sfin, (f0 v - m) ^ 2 := by
    rw [htm_diff, sub_eq_add_neg]
    have h1 := two_mul_norm_add_sq (∑ u ∈ Ufin \ Sfin, (f0 u - m))
      (-(∑ v ∈ Sfin \ Ufin, (f0 v - m)))
    simp only [Real.norm_eq_abs, norm_neg, sq_abs] at h1
    have hcs1 := sum_sq_le_card_mul_sum_sq (Ufin \ Sfin) (fun u ↦ f0 u - m)
    have hcs2 := sum_sq_le_card_mul_sum_sq (Sfin \ Ufin) (fun v ↦ f0 v - m)
    have hc1 : ((Ufin \ Sfin).card : ℝ) ≤ (b i : ℝ) := by exact_mod_cast hUS_card
    have hc2 : ((Sfin \ Ufin).card : ℝ) ≤ 2 * (b i : ℝ) := by exact_mod_cast hSU_card
    have hnn1 : 0 ≤ ∑ u ∈ Ufin \ Sfin, (f0 u - m) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hnn2 : 0 ≤ ∑ v ∈ Sfin \ Ufin, (f0 v - m) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hpart1 : (∑ u ∈ Ufin \ Sfin, (f0 u - m)) ^ 2 ≤
        (b i : ℝ) * ∑ v ∈ Sfin \ Ufin, (f0 v - m) ^ 2 :=
      hcs1.trans ((mul_le_mul_of_nonneg_right hc1 hnn1).trans
        (mul_le_mul_of_nonneg_left hbyz_le_benign (Nat.cast_nonneg _)))
    have hpart2 : (∑ v ∈ Sfin \ Ufin, (f0 v - m)) ^ 2 ≤
        2 * (b i : ℝ) * ∑ v ∈ Sfin \ Ufin, (f0 v - m) ^ 2 :=
      hcs2.trans (mul_le_mul_of_nonneg_right hc2 hnn2)
    have hstep1 : (∑ u ∈ Ufin \ Sfin, (f0 u - m) + -(∑ v ∈ Sfin \ Ufin, (f0 v - m))) ^ 2 ≤
        6 * (b i : ℝ) * ∑ v ∈ Sfin \ Ufin, (f0 v - m) ^ 2 := by linarith
    exact hstep1.trans (mul_le_mul_of_nonneg_left hsum_drop_le (by positivity))
  have hS_var : ∑ v ∈ Sfin, (f0 v - m) ^ 2 =
      (((G.neighborFinset i.1).card : ℝ) - (b i : ℝ) + 1) *
        ∑ j : ↥H, ctmUniformMatrix G H i j * (fH j - m) ^ 2 := by
    have hcard_S : (benignClosedNbrs G H i).card = Sfin.card := by
      rw [benignClosedNbrs_card, hS_card]; dsimp only [N]; rw [hb_eq]
    have hSc_cast : (Sfin.card : ℝ) = ((G.neighborFinset i.1).card : ℝ) - (b i : ℝ) + 1 := by
      have hsub : b i ≤ (G.neighborFinset i.1).card := by omega
      rw [hS_card, Nat.cast_add, Nat.cast_one, Nat.cast_sub hsub]
    have hsum_sq : ∑ v ∈ Sfin, (f0 v - m) ^ 2 = ∑ j ∈ benignClosedNbrs G H i, (fH j - m) ^ 2 := by
      symm
      refine Finset.sum_bij (fun j _ ↦ j.1) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun v hv ↦ ?_) (fun j _ ↦ by rw [hf j])
      · rw [mem_benignClosedNbrs] at hj
        rcases hj with hadj | rfl
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
            ⟨(G.mem_neighborFinset _ _).mpr hadj, j.2⟩)
        · exact Finset.mem_insert_self _ _
      · rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact ⟨i, self_mem_benignClosedNbrs G H i, rfl⟩
        · rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hv'
          exact ⟨⟨v, hv'.2⟩, (mem_benignClosedNbrs G H i _).mpr (.inl hv'.1), rfl⟩
    have hsum_mat : ∑ j : ↥H, ctmUniformMatrix G H i j * (fH j - m) ^ 2 =
        (Sfin.card : ℝ)⁻¹ * ∑ j ∈ benignClosedNbrs G H i, (fH j - m) ^ 2 := by
      rw [← Finset.sum_subset (Finset.subset_univ (benignClosedNbrs G H i))
        fun j _ hj ↦ by rw [ctmUniformMatrix_apply_of_notMem G H hj, zero_mul],
        Finset.sum_congr rfl fun j hj ↦ by rw [ctmUniformMatrix_apply_of_mem G H hj, hcard_S],
        ← Finset.mul_sum]
    have hSc_pos : (Sfin.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by rw [hS_card]; omega)
    rw [hsum_sq, hsum_mat, ← hSc_cast]; field_simp [hSc_pos]
  have hUc_cast : (Ufin.card : ℝ) = ((G.neighborFinset i.1).card : ℝ) - 2 * (b i : ℝ) + 1 := by
    rw [hU_card, Nat.cast_add, Nat.cast_one, Nat.cast_sub hb_half, Nat.cast_mul, Nat.cast_ofNat]
  have hUpos : (0 : ℝ) < (Ufin.card : ℝ) := Nat.cast_pos.mpr (by rw [hU_card]; omega)
  rw [hS_var] at hmain_sq
  rw [← hUc_cast]
  have hdiv := div_le_div_of_nonneg_right hmain_sq (sq_nonneg (Ufin.card : ℝ))
  rw [mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero 2 hUpos.ne')] at hdiv
  refine hdiv.trans_eq ?_; ring

/-- Appendix A-C (`\label{Definition1-CTM}`): `CTM` satisfies `PropertyOne` in arbitrary
dimensions `d` with uniform matrix `ctmUniformMatrix` and contraction constant
`ctmContractionConst` whenever `b i = (N_i \ H).card` and `2 * b i ≤ N_i.card`. -/
theorem lemma_ctm_propertyOne {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (b : ↥H → ℕ)
    (hb_eq : ∀ i : ↥H, b i = ((G.neighborFinset i.1).filter (· ∉ H)).card)
    (hb_half : ∀ i : ↥H, 2 * b i ≤ (G.neighborFinset i.1).card) :
    PropertyOne (d := d) G H (ctmAggregate G H b)
      (ctmContractionConst G H b) (ctmUniformMatrix G H) := by
  refine ⟨fold_max_zero_nonneg _ _, fun _ _ hj ↦ ctmUniformMatrix_pos_of_mem G H hj,
    fun _ _ hj ↦ ctmUniformMatrix_apply_of_notMem G H hj,
    fun i ↦ ctmUniformMatrix_row_sum G H i, fun i lam msg hmsg ↦ ?_⟩
  let E := ctmUniformMatrix G H
  let lamBar := ∑ j : ↥H, E i j • lam j
  let c : ℝ := 6 * (b i : ℝ) * (((G.neighborFinset i.1).card : ℝ) - (b i : ℝ) + 1) /
    (((G.neighborFinset i.1).card : ℝ) - 2 * (b i : ℝ) + 1) ^ 2
  have hc_le : c ≤ ctmContractionConst G H b :=
    le_fold_max_zero Finset.univ (fun k ↦
      6 * (b k : ℝ) * (((G.neighborFinset k.1).card : ℝ) - (b k : ℝ) + 1) /
        (((G.neighborFinset k.1).card : ℝ) - 2 * (b k : ℝ) + 1) ^ 2) (Finset.mem_univ i)
  have hE_nn : ∀ j : ↥H, 0 ≤ E i j := fun j ↦ by
    by_cases hj : j ∈ benignClosedNbrs G H i
    · exact (ctmUniformMatrix_pos_of_mem G H hj).1.le
    · dsimp only [E]; rw [ctmUniformMatrix_apply_of_notMem G H hj]
  have hsum_coord :
      ‖ctmAggregate G H b i (lam i) msg - lamBar‖ ^ 2 ≤
        c * ∑ j : ↥H, E i j * ‖lam j - lamBar‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hcoord : ∀ k : Fin d,
        ‖(ctmAggregate G H b i (lam i) msg - lamBar).ofLp k‖ ^ 2 ≤
          c * ∑ j : ↥H, E i j * ((lam j).ofLp k - lamBar.ofLp k) ^ 2 := fun k ↦ by
      have hm : lamBar.ofLp k = ∑ j : ↥H, E i j * (lam j).ofLp k := by
        simp [lamBar, -Finset.univ_eq_attach]
      have hsc := tm_scalar_contraction G H b i (hb_eq i) (hb_half i)
        (fun j ↦ (lam j).ofLp k) (fun v ↦ (msg v).ofLp k) (fun j ↦ by rw [hmsg j])
      rw [Real.norm_eq_abs, sq_abs]
      dsimp only [c]
      simpa [E, hm, ctmAggregate_apply, hmsg i, -Finset.univ_eq_attach] using hsc
    calc ∑ k : Fin d, ‖(ctmAggregate G H b i (lam i) msg - lamBar).ofLp k‖ ^ 2
        ≤ ∑ k : Fin d, c * ∑ j : ↥H, E i j * ((lam j).ofLp k - lamBar.ofLp k) ^ 2 :=
            Finset.sum_le_sum fun k _ ↦ hcoord k
      _ = c * ∑ j : ↥H, E i j * ‖lam j - lamBar‖ ^ 2 := by
          rw [← Finset.mul_sum]; congr 1
          have hnorm : ∀ j : ↥H, ‖lam j - lamBar‖ ^ 2 =
              ∑ k : Fin d, ((lam j).ofLp k - lamBar.ofLp k) ^ 2 := fun j ↦ by
            rw [EuclideanSpace.norm_sq_eq]
            refine Finset.sum_congr rfl fun k _ ↦ by
              simp [Real.norm_eq_abs, sq_abs]
          simp_rw [hnorm, Finset.mul_sum]
          exact Finset.sum_comm
  exact hsum_coord.trans (mul_le_mul_of_nonneg_right hc_le
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hE_nn j) (sq_nonneg _)))

end CTMPropertyOne

end Papers.arxiv_2508_08658
