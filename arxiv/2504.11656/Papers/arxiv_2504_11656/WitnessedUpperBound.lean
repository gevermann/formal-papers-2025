module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Francesco Di Braccio, Kyriakos Katsamaktsis, Jie Ma, Alexandru Malekshahian, Ziyuan Zhao,
"Leaf-to-leaf paths and cycles in degree-critical graphs", arXiv:2504.11656 (Combinatorica 46,
2026, 11; DOI: 10.1007/s00493-026-00205-2), https://arxiv.org/abs/2504.11656. Original paper
copyright (c) 2025-2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2504_11656.RestrictedPaths
public import Papers.arxiv_2504_11656.TreeConstruction
public import Papers.arxiv_2504_11656.UnrestrictedPaths

/-!
# Witnessed Path Length Upper Bounds, Short Path Theorems, and Critical Exponents

Formalizes Section 3.3, the short leaf-to-leaf path theorems of Section 1, the degree-2 necessity
remark, and the critical-exponent problems of Section 5 in Di Braccio, Katsamaktsis, Ma,
Malekshahian, and Zhao, *Leaf-to-leaf paths and cycles in degree-critical graphs*
(arXiv:2504.11656):

1. **Witnessed path length upper bound (Section 3.3)**: `witnessedDepthSeq`, ceiling formula,
   bounds in `[1, m ^ 2]`, linear identities for `a_s ± (s + 1)`, and `n`-vertex 1--3 trees where
   every leaf witnesses at most `20 * N ^ (2 / 3)` lengths in `[0, N]` for `N ≥ 1000`
   (`exists_oneThreeTree_forall_witnessedPathLengthsIn_le`,
   `exists_const_oneThreeTree_forall_witnessedPathLengthsIn_le`).
2. **Short leaf-to-leaf path theorems (Section 1)**: `thm_lots`, `thm_smalllengths`,
   `thm_smalllengths_fin`, plus degree-2 necessity (`leafToLeafPathLengths_pathGraph`,
   `pathGraph_leafToLeafPathLengthsIn_card_le_two`, `degree_two_assumption_necessary`).
3. **Critical exponents (Section 5)**: `shortPathExponentSet`, `shortPathCritExponent`,
   `two_thirds_le_shortPathCritExponent`, `shortPathCritExponent_le_one`,
   `additivePairDiffFinset`, `additiveSeqExponentSet`, `additiveSeqCritExponent`,
   `two_thirds_le_additiveSeqCritExponent`, and `additiveSeqCritExponent_le_one`.

## Source correspondence

Corresponds to `main.tex`:
- Theorem `\label{smalllengths}` (lines 173–174, 189): `thm_smalllengths`, `thm_smalllengths_fin`.
- Theorem `\label{lots}` and `\label{lots-upper-bound}` (lines 179–187, 591–635):
  `witnessedDepthSeq`, `exists_oneThreeTree_forall_witnessedPathLengthsIn_le`,
  `exists_const_oneThreeTree_forall_witnessedPathLengthsIn_le`, `thm_lots`.
- Degree-2 necessity remark (line 189): `leafToLeafPathLengths_pathGraph`,
  `pathGraph_leafToLeafPathLengthsIn_card_le_two`, `degree_two_assumption_necessary`.
- Section 5 (`\label{sec:conclud}`, lines 992–1001):
  `shortPathExponentSet`, `shortPathCritExponent`, `two_thirds_le_shortPathCritExponent`,
  `shortPathCritExponent_le_one`, `additivePairDiffFinset`, `additiveSeqExponentSet`,
  `additiveSeqCritExponent`, `two_thirds_le_additiveSeqCritExponent`,
  `additiveSeqCritExponent_le_one`.

## Formalization Notes

None (every 1--3 tree has at least `2` vertices, so even `n` in `\label{lots}`(ii) has `2 ≤ n`).
-/

public section
namespace Papers.arxiv_2504_11656
open SimpleGraph

/-! ### 1. Quadratic-Period Depth Sequence and Witnessed Path Length Upper Bound -/
section WitnessedConstruction

/-- Depth sequence `a_s = (⌊s / m⌋ + 1) * m - (s mod m)` for `s : Fin (m ^ 2)`, corresponding in
1-based indexing `i = s + 1 ∈ [1, m ^ 2]` to `⌈i / m⌉ * m - ((i - 1) mod m)`. -/
def witnessedDepthSeq (m : ℕ) (s : Fin (m ^ 2)) : ℕ := (s.val / m + 1) * m - s.val % m
theorem witnessedDepthSeq_def (m : ℕ) :
    witnessedDepthSeq m = fun s : Fin (m ^ 2) ↦ (s.val / m + 1) * m - s.val % m := by rfl
@[simp, grind =] theorem witnessedDepthSeq_apply (m : ℕ) (s : Fin (m ^ 2)) :
    witnessedDepthSeq m s = (s.val / m + 1) * m - s.val % m := by rfl
private lemma pos_of_fin_sq {m : ℕ} (s : Fin (m ^ 2)) : 0 < m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm <;> [exact (Nat.not_lt_zero _ s.isLt).elim; exact hm]

/-- Equivalence between `witnessedDepthSeq` and `⌈(i : ℝ) / m⌉₊ * m - (i - 1) % m` (`i = s + 1`). -/
theorem witnessedDepthSeq_eq_ceil_mul_sub_mod {m : ℕ} (hm : 0 < m) (s : Fin (m ^ 2)) :
    witnessedDepthSeq m s =
      Nat.ceil (((s.val + 1 : ℕ) : ℝ) / (m : ℝ)) * m - (s.val + 1 - 1) % m := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hdiv_mod : m * (s.val / m) + s.val % m = s.val := Nat.div_add_mod s.val m
  have hmod_lt : s.val % m < m := Nat.mod_lt s.val hm
  have hceil : Nat.ceil (((s.val + 1 : ℕ) : ℝ) / (m : ℝ)) = s.val / m + 1 := by
    rw [Nat.ceil_eq_iff (Nat.succ_ne_zero _)]
    refine ⟨(lt_div_iff₀ hmR).mpr ?_, (div_le_iff₀ hmR).mpr ?_⟩
    · rw [Nat.succ_sub_one]; exact_mod_cast Nat.lt_succ_of_le (Nat.div_mul_le_self s.val m)
    · exact_mod_cast (by rw [Nat.add_mul, one_mul, mul_comm _ m]; omega :
        s.val + 1 ≤ (s.val / m + 1) * m)
  rw [hceil, Nat.add_sub_cancel, witnessedDepthSeq_apply]

/-- Every term of `witnessedDepthSeq m` is at least `1`. -/
theorem one_le_witnessedDepthSeq {m : ℕ} (s : Fin (m ^ 2)) : 1 ≤ witnessedDepthSeq m s := by
  have hmod : s.val % m < m := Nat.mod_lt s.val (pos_of_fin_sq s)
  have hmul : m ≤ (s.val / m + 1) * m := Nat.le_mul_of_pos_left m (Nat.succ_pos _)
  rw [witnessedDepthSeq_apply]; omega

/-- Every term of `witnessedDepthSeq m` is at most `m ^ 2`. -/
theorem witnessedDepthSeq_le_sq {m : ℕ} (s : Fin (m ^ 2)) : witnessedDepthSeq m s ≤ m ^ 2 := by
  have hdiv : s.val / m < m := by
    rw [Nat.div_lt_iff_lt_mul (pos_of_fin_sq s)]; simpa [sq] using s.isLt
  have hmul : (s.val / m + 1) * m ≤ m ^ 2 :=
    (Nat.mul_le_mul_right m (Nat.succ_le_of_lt hdiv)).trans_eq (sq m).symm
  rw [witnessedDepthSeq_apply]; omega

/-- Exact linear identity for `a_s + (s + 1)`: it depends only on the quotient `s / m`. -/
theorem witnessedDepthSeq_add_succ {m : ℕ} (s : Fin (m ^ 2)) :
    (witnessedDepthSeq m s : ℤ) + (s.val + 1 : ℤ) =
      (2 * ((s.val / m : ℕ) : ℤ) + 1) * (m : ℤ) + 1 := by
  have hle : s.val % m ≤ (s.val / m + 1) * m :=
    (Nat.mod_lt s.val (pos_of_fin_sq s)).le.trans (Nat.le_mul_of_pos_left m (Nat.succ_pos _))
  have hdiv_mod : (m : ℤ) * ((s.val / m : ℕ) : ℤ) + ((s.val % m : ℕ) : ℤ) = (s.val : ℤ) := by
    exact_mod_cast Nat.div_add_mod s.val m
  rw [witnessedDepthSeq_apply, Nat.cast_sub hle]; push_cast at hdiv_mod ⊢; linarith

/-- Exact linear identity for `a_s - (s + 1)`: it depends only on the remainder `s mod m`. -/
theorem witnessedDepthSeq_sub_succ {m : ℕ} (s : Fin (m ^ 2)) :
    (witnessedDepthSeq m s : ℤ) - (s.val + 1 : ℤ) =
      (m : ℤ) - 2 * ((s.val % m : ℕ) : ℤ) - 1 := by
  have hle : s.val % m ≤ (s.val / m + 1) * m :=
    (Nat.mod_lt s.val (pos_of_fin_sq s)).le.trans (Nat.le_mul_of_pos_left m (Nat.succ_pos _))
  have hdiv_mod : (m : ℤ) * ((s.val / m : ℕ) : ℤ) + ((s.val % m : ℕ) : ℤ) = (s.val : ℤ) := by
    exact_mod_cast Nat.div_add_mod s.val m
  rw [witnessedDepthSeq_apply, Nat.cast_sub hle]; push_cast at hdiv_mod ⊢; linarith

private def rightBlockVals (m : ℕ) (c : ℤ) (k : ℕ) : Finset ℕ :=
  ((Finset.range m).image fun q : ℕ ↦
    c + (k * m ^ 2 : ℤ) + (2 * (q : ℤ) + 1) * (m : ℤ) + 1).image Int.toNat
private def leftBlockVals (m : ℕ) (c : ℤ) (k : ℕ) : Finset ℕ :=
  ((Finset.range m).image fun r : ℕ ↦
    c - (k * m ^ 2 : ℤ) + (m : ℤ) - 2 * (r : ℤ) - 1).image Int.toNat
private lemma card_rightBlockVals_le (m : ℕ) (c : ℤ) (k : ℕ) : (rightBlockVals m c k).card ≤ m :=
  Finset.card_image_le.trans (Finset.card_image_le.trans (by simp))
private lemma card_leftBlockVals_le (m : ℕ) (c : ℤ) (k : ℕ) : (leftBlockVals m c k).card ≤ m :=
  Finset.card_image_le.trans (Finset.card_image_le.trans (by simp))
private lemma cyclicA_witnessedDepthSeq_succ {m : ℕ} (hm2 : 0 < m ^ 2) (j : ℕ) :
    cyclicA hm2 (witnessedDepthSeq m) (j + 1) =
      witnessedDepthSeq m ⟨j % m ^ 2, Nat.mod_lt j hm2⟩ := by rw [cyclicA_def]; simp

private lemma mem_rightBlockVals_of_eq {m : ℕ} (hm2 : 0 < m ^ 2) {c : ℤ} {j d : ℕ}
    (hd : (d : ℤ) = c + (j + 1 : ℤ) + (cyclicA hm2 (witnessedDepthSeq m) (j + 1) : ℤ)) :
    d ∈ rightBlockVals m c (j / m ^ 2) := by
  let s : Fin (m ^ 2) := ⟨j % m ^ 2, Nat.mod_lt j hm2⟩
  have hj_eq : (m ^ 2 : ℤ) * ((j / m ^ 2 : ℕ) : ℤ) + (s.val : ℤ) = (j : ℤ) := by
    exact_mod_cast Nat.div_add_mod j (m ^ 2)
  have hq_lt : s.val / m < m := by
    rw [Nat.div_lt_iff_lt_mul (pos_of_fin_sq s)]; simpa [sq] using s.isLt
  have hid := witnessedDepthSeq_add_succ s
  have hd_eq : (d : ℤ) = c + (((j / m ^ 2 : ℕ) : ℤ) * (m ^ 2 : ℤ)) +
      (2 * ((s.val / m : ℕ) : ℤ) + 1) * (m : ℤ) + 1 := by
    rw [cyclicA_witnessedDepthSeq_succ hm2 j] at hd
    change (d : ℤ) = c + (j + 1 : ℤ) + (witnessedDepthSeq m s : ℤ) at hd; linarith
  refine Finset.mem_image.mpr ⟨(d : ℤ), Finset.mem_image.mpr
    ⟨s.val / m, Finset.mem_range.mpr hq_lt, ?_⟩, Int.toNat_natCast d⟩
  push_cast at hd_eq ⊢; exact hd_eq.symm

private lemma mem_leftBlockVals_of_eq {m : ℕ} (hm2 : 0 < m ^ 2) {c : ℤ} {j d : ℕ}
    (hd : (d : ℤ) = c - (j + 1 : ℤ) + (cyclicA hm2 (witnessedDepthSeq m) (j + 1) : ℤ)) :
    d ∈ leftBlockVals m c (j / m ^ 2) := by
  let s : Fin (m ^ 2) := ⟨j % m ^ 2, Nat.mod_lt j hm2⟩
  have hj_eq : (m ^ 2 : ℤ) * ((j / m ^ 2 : ℕ) : ℤ) + (s.val : ℤ) = (j : ℤ) := by
    exact_mod_cast Nat.div_add_mod j (m ^ 2)
  have hid := witnessedDepthSeq_sub_succ s
  have hd_eq : (d : ℤ) = c - (((j / m ^ 2 : ℕ) : ℤ) * (m ^ 2 : ℤ)) + (m : ℤ) -
      2 * ((s.val % m : ℕ) : ℤ) - 1 := by
    rw [cyclicA_witnessedDepthSeq_succ hm2 j] at hd
    change (d : ℤ) = c - (j + 1 : ℤ) + (witnessedDepthSeq m s : ℤ) at hd; linarith
  refine Finset.mem_image.mpr ⟨(d : ℤ), Finset.mem_image.mpr
    ⟨s.val % m, Finset.mem_range.mpr (Nat.mod_lt s.val (pos_of_fin_sq s)), ?_⟩, Int.toNat_natCast d⟩
  push_cast at hd_eq ⊢; exact hd_eq.symm

private lemma block_idx_mem_Icc {D p₀ N j : ℕ} (hD : 0 < D)
    (h1 : j + 1 ≤ p₀ + N) (h2 : p₀ ≤ j + 1 + N) :
    j / D ∈ Finset.Icc (p₀ / D - (N / D + 1)) (p₀ / D + N / D + 1) := by
  set qj := j / D; set qp := p₀ / D; set qN := N / D
  have hj_lt : j < (qj + 1) * D := (Nat.div_lt_iff_lt_mul hD).mp (Nat.lt_succ_self qj)
  have hp_lt : p₀ < (qp + 1) * D := (Nat.div_lt_iff_lt_mul hD).mp (Nat.lt_succ_self qp)
  have hN_lt : N < (qN + 1) * D := (Nat.div_lt_iff_lt_mul hD).mp (Nat.lt_succ_self qN)
  have hp_le : qp * D ≤ p₀ := Nat.div_mul_le_self p₀ D
  rw [Finset.mem_Icc]; refine ⟨?_, ?_⟩
  · by_cases hle : qp ≤ qN + 1
    · rw [Nat.sub_eq_zero_of_le hle]; exact Nat.zero_le _
    · by_contra hlt
      have hmul : (qj + 1) * D + (qN + 1) * D ≤ qp * D := by
        rw [← Nat.add_mul]; exact Nat.mul_le_mul_right D (by omega)
      omega
  · have hj_le : j < (qp + qN + 2) * D := by
      calc j < p₀ + N := by omega
        _ < (qp + 1) * D + (qN + 1) * D := by omega
        _ = (qp + qN + 2) * D := by ring
    have := (Nat.div_lt_iff_lt_mul hD).mpr hj_le; omega

private lemma card_block_Icc_le (D p₀ N : ℕ) :
    (Finset.Icc (p₀ / D - (N / D + 1)) (p₀ / D + N / D + 1)).card ≤ 2 * (N / D) + 3 := by
  set qp := p₀ / D; set qN := N / D; rw [Nat.card_Icc]; omega
private lemma mem_pair_of_or {x a b : ℕ} (h : x = a ∨ x = b) : x ∈ ({a, b} : Finset ℕ) := by
  rcases h with rfl | rfl <;> simp

private lemma card_witnessedPathLengthsIn_periodic_le {m n : ℕ} (N : ℕ) (hm2 : 0 < m ^ 2)
    (ha : ∀ s : Fin (m ^ 2), 1 ≤ witnessedDepthSeq m s) (hn : 4 ≤ n) (hne : Even n)
    (u : PeriodicTreeVert hm2 (witnessedDepthSeq m) n)
    (hu : u ∈ treeLeaves (periodicBinaryTree hm2 (witnessedDepthSeq m) n)) :
    (witnessedPathLengthsIn (periodicBinaryTree hm2 (witnessedDepthSeq m) n) u N).card ≤
      2 * m ^ 2 + 4 + (2 * (N / m ^ 2) + 3) * (2 * m) := by
  classical
  set T := periodicBinaryTree hm2 (witnessedDepthSeq m) n
  set t := truncLen hm2 (witnessedDepthSeq m) n
  set L := Nat.log 2 (lastTreeSize hm2 (witnessedDepthSeq m) n)
  set p₀ := u.spineIdx
  set B := Finset.Icc (p₀ / m ^ 2 - (N / m ^ 2 + 1)) (p₀ / m ^ 2 + N / m ^ 2 + 1)
  have hex_cover : ∃ (P_last : Finset ℕ) (S₁ S₂ : ℕ → Finset ℕ),
      P_last.card ≤ 2 ∧ (∀ k, (S₁ k).card ≤ m) ∧ (∀ k, (S₂ k).card ≤ m) ∧
      ∀ (j : Fin t) (y : Fin (subtreeSize hm2 (witnessedDepthSeq m) n (j.val + 1))),
        PeriodicTreeVert.branch j (some y) ∈ treeLeaves T → u.spineIdx ≠ j.val + 1 →
        T.dist u (.branch j (some y)) ≤ N →
        T.dist u (.branch j (some y)) ∈ P_last ∪ B.biUnion (fun k ↦ S₁ k ∪ S₂ k) := by
    have hmem_B : ∀ (j : Fin t) (y : Fin (subtreeSize hm2 (witnessedDepthSeq m) n (j.val + 1))),
        T.dist u (.branch j (some y)) ≤ N → j.val / m ^ 2 ∈ B := fun j y hd ↦ by
      apply block_idx_mem_Icc hm2
      · rcases le_total u.spineIdx (PeriodicTreeVert.branch j (some y)).spineIdx with hle | hle
        · have hsub := spineIdx_sub_le_dist_periodicBinaryTree ha hn hne hle
          change (PeriodicTreeVert.branch j (some y)).spineIdx - p₀ ≤
            T.dist u (.branch j (some y)) at hsub
          simp only [PeriodicTreeVert.spineIdx_branch] at hsub; omega
        · simp only [PeriodicTreeVert.spineIdx_branch] at hle; omega
      · rcases le_total (PeriodicTreeVert.branch j (some y)).spineIdx u.spineIdx with hle | hle
        · have hsub := spineIdx_sub_le_dist_periodicBinaryTree ha hn hne hle
          rw [SimpleGraph.dist_comm] at hsub
          change p₀ - (PeriodicTreeVert.branch j (some y)).spineIdx ≤
            T.dist u (.branch j (some y)) at hsub
          simp only [PeriodicTreeVert.spineIdx_branch] at hsub; omega
        · simp only [PeriodicTreeVert.spineIdx_branch] at hle; omega
    have hu_cases := (mem_treeLeaves_periodicBinaryTree_iff ha hn hne u).mp hu
    rcases u with _ | _ | ⟨j₀, _ | x₀⟩
    · refine ⟨{t + (L + 1), t + L}, rightBlockVals m 0, rightBlockVals m 0, Finset.card_le_two,
        card_rightBlockVals_le m 0, card_rightBlockVals_le m 0, fun j y hy _ hd ↦ ?_⟩
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt j.isLt) with hjt | hjt
      · have hdist := dist_periodicBinaryTree_spineStart_branch_leaf ha hn hne hjt hy
        exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨_, hmem_B j y hd,
          Finset.mem_union.mpr (Or.inl (mem_rightBlockVals_of_eq hm2
            (by rw [hdist]; push_cast; ring)))⟩))
      · exact Finset.mem_union.mpr (Or.inl (mem_pair_of_or
          (dist_periodicBinaryTree_spineStart_branch_last_leaf ha hn hne hjt hy)))
    · refine ⟨{(L + 1) + 1, L + 1}, leftBlockVals m (t + 1 : ℤ), leftBlockVals m (t + 1 : ℤ),
        Finset.card_le_two, card_leftBlockVals_le m _, card_leftBlockVals_le m _,
        fun j y hy _ hd ↦ ?_⟩
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt j.isLt) with hjt | hjt
      · have hdist := dist_periodicBinaryTree_branch_leaf_spineEnd ha hn hne hjt hy
        rw [SimpleGraph.dist_comm] at hdist
        exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨_, hmem_B j y hd,
          Finset.mem_union.mpr (Or.inl (mem_leftBlockVals_of_eq hm2
            (by rw [hdist, Nat.cast_add, Nat.cast_sub (le_of_lt j.isLt)]; ring)))⟩))
      · refine Finset.mem_union.mpr (Or.inl ?_); rw [SimpleGraph.dist_comm]
        exact mem_pair_of_or
          (dist_periodicBinaryTree_branch_last_leaf_spineEnd ha hn hne hjt hy)
    · exact hu_cases.elim
    · rcases lt_or_eq_of_le (Nat.succ_le_of_lt j₀.isLt) with hj₀t | hj₀t
      · let d₀ : ℕ := cyclicA hm2 (witnessedDepthSeq m) (j₀.val + 1)
        let P_last : Finset ℕ := {d₀ + (t - 1 - j₀.val) + (L + 1), d₀ + (t - 1 - j₀.val) + L}
        let cR : ℤ := (d₀ : ℤ) - (j₀.val + 1 : ℤ); let cL : ℤ := (d₀ : ℤ) + (j₀.val + 1 : ℤ)
        refine ⟨P_last, rightBlockVals m cR, leftBlockVals m cL, Finset.card_le_two,
          card_rightBlockVals_le m cR, card_leftBlockVals_le m cL, fun j y hy hne_sp hd ↦ ?_⟩
        simp only [PeriodicTreeVert.spineIdx_branch] at hne_sp
        rcases lt_or_eq_of_le (Nat.succ_le_of_lt j.isLt) with hjt | hjt
        · refine Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨_, hmem_B j y hd, ?_⟩))
          rcases lt_or_gt_of_ne (by omega : j₀.val ≠ j.val) with hlt | hgt
          · have hdist := dist_periodicBinaryTree_branch_leaf_branch_leaf ha hn hne hlt hjt hu hy
            exact Finset.mem_union.mpr (Or.inl (mem_rightBlockVals_of_eq hm2 (by
              rw [hdist, Nat.cast_add, Nat.cast_add, Nat.cast_sub hlt.le]; dsimp [cR, d₀]; ring)))
          · have hdist := dist_periodicBinaryTree_branch_leaf_branch_leaf ha hn hne hgt hj₀t hy hu
            rw [SimpleGraph.dist_comm] at hdist
            exact Finset.mem_union.mpr (Or.inr (mem_leftBlockVals_of_eq hm2 (by
              rw [hdist, Nat.cast_add, Nat.cast_add, Nat.cast_sub hgt.le]; dsimp [cL, d₀]; ring)))
        · have hlt : j₀.val < j.val := by have := j₀.isLt; omega
          have hsub_eq : j.val - j₀.val = t - 1 - j₀.val := by omega
          exact Finset.mem_union.mpr (Or.inl (mem_pair_of_or
            ((dist_periodicBinaryTree_branch_leaf_branch_last_leaf ha hn hne hlt hjt hu hy).imp
              (fun h1 ↦ by rw [h1, hsub_eq]) (fun h2 ↦ by rw [h2, hsub_eq]))))
      · let cL₁ : ℤ := (L + 1 : ℤ) + (j₀.val + 1 : ℤ); let cL₂ : ℤ := (L : ℤ) + (j₀.val + 1 : ℤ)
        refine ⟨∅, leftBlockVals m cL₁, leftBlockVals m cL₂, by simp,
          card_leftBlockVals_le m cL₁, card_leftBlockVals_le m cL₂, fun j y hy hne_sp hd ↦ ?_⟩
        simp only [PeriodicTreeVert.spineIdx_branch] at hne_sp
        have hlt : j.val < j₀.val := by have := j.isLt; omega
        refine Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨_, hmem_B j y hd, ?_⟩))
        rw [SimpleGraph.dist_comm]
        exact (dist_periodicBinaryTree_branch_leaf_branch_last_leaf
          ha hn hne hlt hj₀t hy hu).elim
          (fun h1 ↦ Finset.mem_union.mpr (Or.inl (mem_leftBlockVals_of_eq hm2 (by
            rw [h1, Nat.cast_add, Nat.cast_add, Nat.cast_sub hlt.le]; dsimp [cL₁]; ring))))
          (fun h2 ↦ Finset.mem_union.mpr (Or.inr (mem_leftBlockVals_of_eq hm2 (by
            rw [h2, Nat.cast_add, Nat.cast_add, Nat.cast_sub hlt.le]; dsimp [cL₂]; ring))))
  obtain ⟨P_last, S₁, S₂, hPlast, hS₁, hS₂, hcov⟩ := hex_cover
  set U : Finset ℕ := Finset.range (2 * m ^ 2) ∪ {T.dist u .spineStart, T.dist u .spineEnd} ∪
    P_last ∪ B.biUnion (fun k ↦ S₁ k ∪ S₂ k)
  have hsub : witnessedPathLengthsIn T u N ⊆ U := fun l hl ↦ by
    obtain ⟨hlw, hlN⟩ := mem_witnessedPathLengthsIn_iff.mp hl
    obtain ⟨-, v, hv, rfl⟩ :=
      (mem_witnessedPathLengths_iff_dist (isTree_periodicBinaryTree ha hn hne)).mp hlw
    have hv_cases := (mem_treeLeaves_periodicBinaryTree_iff ha hn hne v).mp hv
    rcases v with _ | _ | ⟨j, _ | y⟩
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
        (Finset.mem_union.mpr (Or.inr (Finset.mem_insert_self _ _))))))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
        (Finset.mem_union.mpr (Or.inr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))))
    · exact hv_cases.elim
    · by_cases hsp : u.spineIdx = j.val + 1
      · have hu_cases2 := (mem_treeLeaves_periodicBinaryTree_iff ha hn hne u).mp hu
        rcases u with _ | _ | ⟨j₀, _ | x₀⟩
        · simp at hsp
        · simp only [PeriodicTreeVert.spineIdx_spineEnd] at hsp; have := j.isLt; omega
        · exact hu_cases2.elim
        · simp only [PeriodicTreeVert.spineIdx_branch] at hsp
          have hj_eq : j₀ = j := Fin.ext (by omega); subst hj_eq
          have hd_le := dist_periodicBinaryTree_branch_some_same_le ha hn hne j₀ x₀ y
          have hcyc_le : cyclicA hm2 (witnessedDepthSeq m) (j₀.val + 1) ≤ m ^ 2 := by
            rw [cyclicA_witnessedDepthSeq_succ hm2]; exact witnessedDepthSeq_le_sq _
          have hcyc_pos : 1 ≤ cyclicA hm2 (witnessedDepthSeq m) (j₀.val + 1) :=
            one_le_cyclicA hm2 _ ha _
          exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
            (Finset.mem_union.mpr (Or.inl (Finset.mem_range.mpr (by omega)))))))
      · exact (Finset.mem_union.mp (hcov j y hv hsp hlN)).elim
          (fun hp ↦ Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hp))))
          (fun hb ↦ Finset.mem_union.mpr (Or.inr hb))
  have hbiUnion_le : (B.biUnion fun k ↦ S₁ k ∪ S₂ k).card ≤ (2 * (N / m ^ 2) + 3) * (2 * m) := by
    calc (B.biUnion fun k ↦ S₁ k ∪ S₂ k).card
        ≤ ∑ k ∈ B, (S₁ k ∪ S₂ k).card := Finset.card_biUnion_le
      _ ≤ ∑ _k ∈ B, 2 * m := Finset.sum_le_sum fun k _ ↦ by
            have := Finset.card_union_le (S₁ k) (S₂ k); have := hS₁ k; have := hS₂ k; omega
      _ = B.card * (2 * m) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (2 * (N / m ^ 2) + 3) * (2 * m) :=
            Nat.mul_le_mul_right _ (card_block_Icc_le (m ^ 2) p₀ N)
  refine (Finset.card_le_card hsub).trans ?_
  calc U.card
      ≤ (Finset.range (2 * m ^ 2) ∪ {T.dist u .spineStart, T.dist u .spineEnd} ∪ P_last).card +
          (B.biUnion fun k ↦ S₁ k ∪ S₂ k).card := Finset.card_union_le _ _
    _ ≤ ((Finset.range (2 * m ^ 2)).card +
          ({T.dist u .spineStart, T.dist u .spineEnd} : Finset ℕ).card + P_last.card) +
          (2 * (N / m ^ 2) + 3) * (2 * m) :=
        Nat.add_le_add ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_right (Finset.card_union_le _ _) _)) hbiUnion_le
    _ ≤ 2 * m ^ 2 + 4 + (2 * (N / m ^ 2) + 3) * (2 * m) := by
        rw [Finset.card_range]
        have hpair : ({T.dist u .spineStart, T.dist u .spineEnd} : Finset ℕ).card ≤ 2 :=
          Finset.card_le_two
        omega

private lemma arithmetic_witnessed_bound {N : ℕ} (hN : 1000 ≤ N) :
    let m := Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 3))
    10 ≤ m ∧ ((2 * m ^ 2 + 4 + (2 * (N / m ^ 2) + 3) * (2 * m) : ℕ) : ℝ) ≤
      20 * (N : ℝ) ^ ((2 : ℝ) / 3) := by
  set x : ℝ := (N : ℝ) ^ ((1 : ℝ) / 3); set m : ℕ := Nat.floor x
  have hNR : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := by positivity
  have hx10 : (10 : ℝ) ≤ x := by
    have h1000 : (10 : ℝ) = (1000 : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [show (1000 : ℝ) = (10 : ℝ) ^ (3 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]; norm_num
    rw [h1000]; exact Real.rpow_le_rpow (by norm_num) hNR (by norm_num)
  have hm10 : 10 ≤ m := Nat.le_floor hx10
  refine ⟨hm10, ?_⟩
  have hmR10 : (10 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm10
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hmx : (m : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxm : x < (m : ℝ) + 1 := Nat.lt_floor_add_one x
  have hx2 : x ^ 2 = (N : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hN_nn]; norm_num
  have hx3 : x ^ 3 = (N : ℝ) := by
    rw [← Real.rpow_natCast x 3, ← Real.rpow_mul hN_nn]; norm_num
  set K : ℕ := (N / m ^ 2) * m
  have hKm : (K : ℝ) * (m : ℝ) ≤ x ^ 3 := by
    rw [hx3]; exact_mod_cast (show K * m ≤ N by
      calc (N / m ^ 2) * m * m = (N / m ^ 2) * m ^ 2 := by ring
        _ ≤ N := Nat.div_mul_le_self N (m ^ 2))
  rw [show ((2 * m ^ 2 + 4 + (2 * (N / m ^ 2) + 3) * (2 * m) : ℕ) : ℝ) =
      2 * (m : ℝ) ^ 2 + 4 + 4 * (K : ℝ) + 6 * (m : ℝ) by
    rw [show 2 * m ^ 2 + 4 + (2 * (N / m ^ 2) + 3) * (2 * m) =
      2 * m ^ 2 + 4 + 4 * K + 6 * m by dsimp [K]; ring]; push_cast; ring, ← hx2]
  refine le_of_mul_le_mul_right ?_ hm_pos
  have hx_le : x ≤ (11 / 10 : ℝ) * (m : ℝ) := by linarith
  have hxm_nn : 0 ≤ x ^ 2 * (m : ℝ) := mul_nonneg (sq_nonneg x) hm_pos.le
  have h4K : 4 * ((K : ℝ) * (m : ℝ)) ≤ 5 * x ^ 2 * (m : ℝ) := by
    have : x ^ 3 ≤ (11 / 10 : ℝ) * x ^ 2 * (m : ℝ) := by have := sq_nonneg x; nlinarith
    linarith
  have hm2_le : (m : ℝ) ^ 2 ≤ x ^ 2 := by nlinarith
  have h2m : 2 * (m : ℝ) ^ 3 ≤ 2 * x ^ 2 * (m : ℝ) := by
    have := mul_le_mul_of_nonneg_right hm2_le hm_pos.le; linarith
  have h6m : (6 * (m : ℝ) + 4) * (m : ℝ) ≤ x ^ 2 * (m : ℝ) :=
    mul_le_mul_of_nonneg_right ((show 6 * (m : ℝ) + 4 ≤ (m : ℝ) ^ 2 by nlinarith).trans hm2_le)
      hm_pos.le
  have hsum : (2 * (m : ℝ) ^ 2 + 4 + 4 * (K : ℝ) + 6 * (m : ℝ)) * (m : ℝ) =
      2 * (m : ℝ) ^ 3 + 4 * ((K : ℝ) * (m : ℝ)) + (6 * (m : ℝ) + 4) * (m : ℝ) := by ring
  linarith

/-- For every `N ≥ 1000` and every even `n ≥ 2`, there exists an `n`-vertex 1--3 tree on `Fin n` in
which every leaf witnesses at most `20 * N ^ (2 / 3)` distinct leaf-to-leaf path lengths in
`[0, N]`. -/
theorem exists_oneThreeTree_forall_witnessedPathLengthsIn_le {N n : ℕ}
    (hN : 1000 ≤ N) (hn2 : 2 ≤ n) (hne : Even n) :
    ∃ (T : SimpleGraph (Fin n)) (_ : DecidableRel T.Adj), IsOneThreeTree T ∧
      ∀ u ∈ treeLeaves T,
        ((witnessedPathLengthsIn T u N).card : ℝ) ≤ 20 * (N : ℝ) ^ ((2 : ℝ) / 3) := by
  classical
  by_cases hn4 : 4 ≤ n
  · obtain ⟨hm10, harith⟩ := arithmetic_witnessed_bound hN
    set m := Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 3))
    have hm2 : 0 < m ^ 2 := Nat.pow_pos (by omega : 1 ≤ m)
    have ha : ∀ s : Fin (m ^ 2), 1 ≤ witnessedDepthSeq m s := fun s ↦ one_le_witnessedDepthSeq s
    let T₀ := periodicBinaryTree hm2 (witnessedDepthSeq m) n
    let e := Fintype.equivOfCardEq (by rw [card_periodicTreeVert hm2 _ hn4, Fintype.card_fin] :
      Fintype.card (PeriodicTreeVert hm2 (witnessedDepthSeq m) n) = Fintype.card (Fin n))
    let T : SimpleGraph (Fin n) := T₀.comap e.symm
    let iso : T₀ ≃g T := { toEquiv := e, map_rel_iff' := by intro x y; simp [T] }
    refine ⟨T, inferInstance, (iso_isOneThreeTree_iff iso).mp
      (isOneThreeTree_periodicBinaryTree ha hn4 hne), fun u hu ↦ ?_⟩
    have hu₀ : iso.symm u ∈ treeLeaves T₀ := (iso_mem_treeLeaves_iff iso).mp (by simpa using hu)
    have heq_w : witnessedPathLengthsIn T u N = witnessedPathLengthsIn T₀ (iso.symm u) N := by
      simpa using (iso_witnessedPathLengthsIn_eq iso (iso.symm u) N).symm
    rw [heq_w]
    exact (Nat.cast_le.mpr
      (card_witnessedPathLengthsIn_periodic_le N hm2 ha hn4 hne (iso.symm u) hu₀)).trans harith
  · have hn_eq : n = 2 := by obtain ⟨k, rfl⟩ := hne; omega
    subst hn_eq
    refine ⟨pathGraph 2, inferInstance, isOneThreeTree_pathGraph_two, fun u _ ↦ ?_⟩
    have hsub : witnessedPathLengthsIn (pathGraph 2) u N ⊆ Finset.range 2 := fun l hl ↦ by
      obtain ⟨-, _, -, p, hp, rfl⟩ :=
        mem_witnessedPathLengths_iff.mp (mem_witnessedPathLengthsIn_iff.mp hl).1
      simpa using hp.length_lt
    have hcard_R : ((witnessedPathLengthsIn (pathGraph 2) u N).card : ℝ) ≤ 2 := by
      exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_range 2)
    have h1_le : (1 : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 3) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
    linarith

/-- Uniform `N ≥ 1` witnessed-length upper bound: some `C > 0` bounds witnessed lengths in `[0, N]`
by `C * N ^ (2 / 3)` on some `n`-vertex 1--3 tree for every `N ≥ 1` and even `n ≥ 2`. -/
theorem exists_const_oneThreeTree_forall_witnessedPathLengthsIn_le :
    ∃ C > (0 : ℝ), ∀ (N : ℕ), 1 ≤ N → ∀ (n : ℕ), 2 ≤ n → Even n →
      ∃ (T : SimpleGraph (Fin n)) (_ : DecidableRel T.Adj), IsOneThreeTree T ∧
        ∀ u ∈ treeLeaves T,
          ((witnessedPathLengthsIn T u N).card : ℝ) ≤ C * (N : ℝ) ^ ((2 : ℝ) / 3) := by
  refine ⟨2000, by norm_num, fun N hN n hn2 hne ↦ ?_⟩
  by_cases hN1000 : 1000 ≤ N
  · obtain ⟨T, instDec, hT, hbound⟩ :=
      exists_oneThreeTree_forall_witnessedPathLengthsIn_le hN1000 hn2 hne
    refine ⟨T, instDec, hT, fun u hu ↦ (hbound u hu).trans ?_⟩
    have : (0 : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 3) := by positivity
    linarith
  · obtain ⟨T, instDec, hT, hbound⟩ :=
      exists_oneThreeTree_forall_witnessedPathLengthsIn_le (N := 1000) le_rfl hn2 hne
    refine ⟨T, instDec, hT, fun u hu ↦ ?_⟩
    have hsub : witnessedPathLengthsIn T u N ⊆ witnessedPathLengthsIn T u 1000 := fun l hl ↦ by
      rw [mem_witnessedPathLengthsIn_iff] at hl ⊢; exact ⟨hl.1, by omega⟩
    have hle1000 : ((witnessedPathLengthsIn T u N).card : ℝ) ≤
        ((witnessedPathLengthsIn T u 1000).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
    have h1000_eq : (1000 : ℝ) ^ ((2 : ℝ) / 3) = 100 := by
      rw [show (1000 : ℝ) = (10 : ℝ) ^ (3 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]; norm_num
    have h1_le : (1 : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 3) :=
      Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)
    have hb := hbound u hu; push_cast at hb; rw [h1000_eq] at hb; linarith
end WitnessedConstruction

/-! ### 2. Combined Witnessed Dichotomy and Short Path Lower Bound for 1--3 Trees -/
section MainPathTheorems

/-- Sharp `Θ(N ^ (2 / 3))` dichotomy for leaf-witnessed short path lengths: for large `N`, (i)
every finite degree-2-free tree with a path of length `≥ N / 2` has a leaf witnessing
`≥ c₁ * N ^ (2 / 3)` lengths in `[0, N]`, while (ii) for even `n ≥ 2`, some `n`-vertex 1--3 tree
has at most `c₂ * N ^ (2 / 3)` lengths in `[0, N]` witnessed by any single leaf. -/
theorem thm_lots :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (N : ℕ), N₀ ≤ N →
      (∀ {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj],
        T.IsTree → (∀ v : V, T.degree v ≠ 2) →
        (∃ u w : V, ∃ p : T.Walk u w, p.IsPath ∧ N / 2 ≤ p.length) →
        ∃ v ∈ treeLeaves T,
          c₁ * (N : ℝ) ^ ((2 : ℝ) / 3) ≤ ((witnessedPathLengthsIn T v N).card : ℝ)) ∧
      (∀ (n : ℕ), 2 ≤ n → Even n →
        ∃ (T : SimpleGraph (Fin n)) (_ : DecidableRel T.Adj), IsOneThreeTree T ∧
          ∀ u ∈ treeLeaves T,
            ((witnessedPathLengthsIn T u N).card : ℝ) ≤ c₂ * (N : ℝ) ^ ((2 : ℝ) / 3)) := by
  obtain ⟨c₁, hc₁, N₁, hlow⟩ := exists_leaf_witnessedPathLengthsIn_ge_rpow_two_thirds
  refine ⟨c₁, hc₁, 20, by norm_num, max N₁ 1000, by omega, fun N hN ↦
    ⟨fun hT hdeg hlong ↦ hlow N (le_trans (le_max_left _ _) hN) hT hdeg hlong,
      fun n hn2 hne ↦ exists_oneThreeTree_forall_witnessedPathLengthsIn_le
        (le_trans (le_max_right _ _) hN) hn2 hne⟩⟩

/-- Polynomial lower bound on short leaf-to-leaf path lengths in 1--3 trees: some `C > 0` ensures
every 1--3 tree on `≥ 2 ^ (N / 2)` vertices has `≥ C * N ^ (2 / 3)` path lengths in `[0, N]`. -/
theorem thm_smalllengths :
    ∃ C > (0 : ℝ), ∀ (N : ℕ), 1 ≤ N →
      ∀ {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj],
        IsOneThreeTree T → (2 : ℝ) ^ ((N : ℝ) / 2) ≤ (Fintype.card V : ℝ) →
        C * (N : ℝ) ^ ((2 : ℝ) / 3) ≤ ((leafToLeafPathLengthsIn T N).card : ℝ) := by
  obtain ⟨C₁, hC₁, N₀, hlow⟩ := exists_leaf_witnessedPathLengthsIn_ge_rpow_two_thirds
  set N₁ : ℕ := max (N₀ + 4) 8
  have hN₁_pos : (0 : ℝ) < (N₁ : ℝ) := by positivity
  set C : ℝ := min (C₁ / 4) ((N₁ : ℝ) ^ (-(2 : ℝ) / 3))
  refine ⟨C, lt_min (by linarith) (Real.rpow_pos_of_pos hN₁_pos _),
    fun N hN {V} _ {T} _ hT hcard ↦ ?_⟩
  by_cases hbig : N₁ ≤ N
  · set N' : ℕ := N - 4
    obtain ⟨u, w, p, hp, hplen⟩ := hT.exists_path_length_ge_logb_sub_two
    have hlog_ge : (N : ℝ) / 2 ≤ Real.logb 2 (Fintype.card V : ℝ) :=
      (Real.logb_rpow (by norm_num) (by norm_num)).symm.trans_le
        (Real.logb_le_logb_of_le (by norm_num) (by positivity) hcard)
    have hp_nat : N' / 2 ≤ p.length := by
      have hN'R : (N' : ℝ) = (N : ℝ) - 4 := by dsimp [N']; exact Nat.cast_sub (by omega)
      have h2dR : 2 * ((N' / 2 : ℕ) : ℝ) ≤ (N' : ℝ) := by exact_mod_cast Nat.mul_div_le N' 2
      exact_mod_cast (show ((N' / 2 : ℕ) : ℝ) ≤ (p.length : ℝ) by linarith)
    obtain ⟨v, _, hv_card⟩ :=
      hlow N' (by omega) hT.isTree hT.degree_ne_two ⟨u, w, p, hp, hp_nat⟩
    have hsub : witnessedPathLengthsIn T v N' ⊆ leafToLeafPathLengthsIn T N := fun l hl ↦
      mem_leafToLeafPathLengthsIn_iff.mpr
        ⟨witnessedPathLengths_subset_leafToLeafPathLengths v
          (mem_witnessedPathLengthsIn_iff.mp hl).1, by
          have := (mem_witnessedPathLengthsIn_iff.mp hl).2; omega⟩
    have hrpow_le : (N : ℝ) ^ ((2 : ℝ) / 3) ≤ 4 * (N' : ℝ) ^ ((2 : ℝ) / 3) := by
      have h8 : (8 : ℝ) ^ ((2 : ℝ) / 3) = 4 := by
        rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      calc (N : ℝ) ^ ((2 : ℝ) / 3)
          ≤ (8 * (N' : ℝ)) ^ ((2 : ℝ) / 3) := Real.rpow_le_rpow (Nat.cast_nonneg N)
              (by exact_mod_cast (by omega : N ≤ 8 * N')) (by norm_num)
        _ = 4 * (N' : ℝ) ^ ((2 : ℝ) / 3) := by
            rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg N'), h8]
    calc C * (N : ℝ) ^ ((2 : ℝ) / 3)
        ≤ (C₁ / 4) * (4 * (N' : ℝ) ^ ((2 : ℝ) / 3)) :=
          mul_le_mul (min_le_left _ _) hrpow_le (by positivity) (by linarith)
      _ = C₁ * (N' : ℝ) ^ ((2 : ℝ) / 3) := by ring
      _ ≤ ((leafToLeafPathLengthsIn T N).card : ℝ) :=
          hv_card.trans (Nat.cast_le.mpr (Finset.card_le_card hsub))
  · have h0_mem : 0 ∈ leafToLeafPathLengthsIn T N := mem_leafToLeafPathLengthsIn_iff.mpr
      ⟨zero_mem_leafToLeafPathLengths (nonempty_treeLeaves_of_isTree hT.isTree), Nat.zero_le N⟩
    have hrpow_le : (N : ℝ) ^ ((2 : ℝ) / 3) ≤ (N₁ : ℝ) ^ ((2 : ℝ) / 3) :=
      Real.rpow_le_rpow (Nat.cast_nonneg N) (by exact_mod_cast le_of_not_ge hbig) (by norm_num)
    calc C * (N : ℝ) ^ ((2 : ℝ) / 3)
        ≤ (N₁ : ℝ) ^ (-(2 : ℝ) / 3) * (N₁ : ℝ) ^ ((2 : ℝ) / 3) :=
          mul_le_mul (min_le_right _ _) hrpow_le (by positivity) (by positivity)
      _ = 1 := by rw [← Real.rpow_add hN₁_pos]; norm_num
      _ ≤ ((leafToLeafPathLengthsIn T N).card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr ⟨0, h0_mem⟩

/-- Specialization of `thm_smalllengths` to `Fin n` for even `n ≥ 2 ^ (N / 2)`. -/
theorem thm_smalllengths_fin :
    ∃ C > (0 : ℝ), ∀ (N : ℕ), 1 ≤ N → ∀ (n : ℕ), Even n → (2 : ℝ) ^ ((N : ℝ) / 2) ≤ (n : ℝ) →
      ∀ (T : SimpleGraph (Fin n)) [DecidableRel T.Adj], IsOneThreeTree T →
        C * (N : ℝ) ^ ((2 : ℝ) / 3) ≤ ((leafToLeafPathLengthsIn T N).card : ℝ) := by
  obtain ⟨C, hC, hmain⟩ := thm_smalllengths
  exact ⟨C, hC, fun N hN n _ hn T _ hT ↦ hmain N hN hT (by simpa using hn)⟩
end MainPathTheorems

/-! ### 3. Necessity of the Degree-2-Free Assumption -/
section DegreeTwoNecessity

private lemma exists_pathGraph_walk {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (hk : k < n) :
    ∃ p : (pathGraph n).Walk ⟨0, hn⟩ ⟨k, hk⟩,
      p.IsPath ∧ p.length = k ∧ ∀ z ∈ p.support, z.val ≤ k := by
  induction k with
  | zero => exact ⟨Walk.nil, Walk.IsPath.nil, rfl, fun z hz ↦ by simp at hz; simp [hz]⟩
  | succ k ih =>
      obtain ⟨q, hq, hql, hqs⟩ := ih (Nat.lt_of_succ_lt hk)
      have hadj : (pathGraph n).Adj ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ :=
        pathGraph_adj.mpr (Or.inl rfl)
      refine ⟨q.concat hadj, hq.concat (fun hm ↦ by have := hqs _ hm; dsimp at this; omega) hadj,
        by rw [Walk.length_concat, hql], fun z hz ↦ ?_⟩
      rcases List.mem_append.mp (Walk.support_concat q hadj ▸ hz) with hz | hz
      · exact (hqs z hz).trans (Nat.le_succ k)
      · rw [List.mem_singleton.mp hz]

private lemma treeLeaves_pathGraph_eq {n : ℕ} (hn : 2 ≤ n) :
    treeLeaves (pathGraph n) = {⟨0, by omega⟩, ⟨n - 1, by omega⟩} := by
  ext v; rw [mem_treeLeaves_iff, ← card_neighborFinset_eq_degree]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  by_cases hv0 : v.val = 0
  · rw [show v = ⟨0, by omega⟩ from Fin.ext hv0]
    have hsub : (pathGraph n).neighborFinset ⟨0, by omega⟩ ⊆ {⟨1, by omega⟩} := fun w hw ↦ by
      rw [mem_neighborFinset, pathGraph_adj] at hw
      simp only [Finset.mem_singleton, Fin.ext_iff]; dsimp at hw ⊢; omega
    exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ (Finset.card_le_card hsub).trans (by simp)⟩
  · by_cases hvn : v.val = n - 1
    · rw [show v = ⟨n - 1, by omega⟩ from Fin.ext hvn]
      have hsub : (pathGraph n).neighborFinset ⟨n - 1, by omega⟩ ⊆ {⟨n - 2, by omega⟩} :=
        fun w hw ↦ by
          rw [mem_neighborFinset, pathGraph_adj] at hw
          simp only [Finset.mem_singleton, Fin.ext_iff]; dsimp at hw ⊢; omega
      exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ (Finset.card_le_card hsub).trans (by simp)⟩
    · let w₁ : Fin n := ⟨v.val - 1, by omega⟩
      let w₂ : Fin n := ⟨v.val + 1, by have := v.isLt; omega⟩
      have hw12 : w₁ ≠ w₂ := fun h ↦ by have := congrArg Fin.val h; dsimp [w₁, w₂] at this; omega
      have hpair : ({w₁, w₂} : Finset (Fin n)) ⊆ (pathGraph n).neighborFinset v := fun w hw ↦ by
        rw [mem_neighborFinset, pathGraph_adj]
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact Or.inr (by dsimp [w₁]; omega)
        · rw [Finset.mem_singleton.mp hw]; exact Or.inl rfl
      have hge2 := (Finset.card_pair hw12).symm.trans_le (Finset.card_le_card hpair)
      refine ⟨fun _ ↦ by omega, fun h ↦ ?_⟩
      rcases h with h | h <;> [exact (hv0 (congrArg Fin.val h)).elim;
        exact (hvn (congrArg Fin.val h)).elim]

/-- For every `n ≥ 2`, `pathGraph n` has leaf-to-leaf path lengths `{0, n - 1}`. -/
theorem leafToLeafPathLengths_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    leafToLeafPathLengths (pathGraph n) = {0, n - 1} := by
  have hT : (pathGraph n).IsTree := isTree_pathGraph.mpr (by omega)
  obtain ⟨p, hp, hplen, -⟩ := exists_pathGraph_walk (n := n) (by omega) (n - 1) (by omega)
  have hdist_end : (pathGraph n).dist ⟨0, by omega⟩ ⟨n - 1, by omega⟩ = n - 1 := by
    rw [← hT.uniquePath_length_eq_dist, ← hT.uniquePath_eq_of_isPath hp, hplen]
  ext l; rw [mem_leafToLeafPathLengths_iff_dist hT, treeLeaves_pathGraph_eq hn]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, rfl | rfl, v, rfl | rfl, rfl⟩ <;>
      first | exact Or.inl SimpleGraph.dist_self | exact Or.inr hdist_end |
        (rw [SimpleGraph.dist_comm]; exact Or.inr hdist_end)
  · rintro (rfl | rfl)
    · exact ⟨⟨0, by omega⟩, Or.inl rfl, ⟨0, by omega⟩, Or.inl rfl, SimpleGraph.dist_self⟩
    · exact ⟨⟨0, by omega⟩, Or.inl rfl, ⟨n - 1, by omega⟩, Or.inr rfl, hdist_end⟩

/-- For `n ≥ 2` and `N : ℕ`, `pathGraph n` has at most `2` leaf-to-leaf path lengths in `[0, N]`. -/
theorem pathGraph_leafToLeafPathLengthsIn_card_le_two {n : ℕ} (hn : 2 ≤ n) (N : ℕ) :
    (leafToLeafPathLengthsIn (pathGraph n) N).card ≤ 2 := by
  refine (Finset.card_le_card (t := {0, n - 1}) fun l hl ↦ ?_).trans Finset.card_le_two
  rw [← leafToLeafPathLengths_pathGraph hn]; exact (mem_leafToLeafPathLengthsIn_iff.mp hl).1

/-- Necessity of excluding degree-`2` vertices in the witnessed-path lower bound: `pathGraph n`
(`n = max 3 (N / 2 + 1)`) is a tree with a degree-`2` vertex and a path of length `≥ N / 2` in
which every vertex witnesses at most `2` path lengths in `[0, N]`. -/
theorem degree_two_assumption_necessary (N : ℕ) :
    let n := max 3 (N / 2 + 1)
    (pathGraph n).IsTree ∧ (∃ v : Fin n, (pathGraph n).degree v = 2) ∧
      (∃ u w : Fin n, ∃ p : (pathGraph n).Walk u w, p.IsPath ∧ N / 2 ≤ p.length) ∧
      ∀ v : Fin n, (witnessedPathLengthsIn (pathGraph n) v N).card ≤ 2 := by
  set n := max 3 (N / 2 + 1); have hn3 : 3 ≤ n := le_max_left _ _
  refine ⟨isTree_pathGraph.mpr (by omega), ⟨⟨1, by omega⟩, ?_⟩, ?_, fun v ↦ ?_⟩
  · rw [← card_neighborFinset_eq_degree, show (pathGraph n).neighborFinset ⟨1, by omega⟩ =
        {⟨0, by omega⟩, ⟨2, by omega⟩} by
      ext w; rw [mem_neighborFinset, pathGraph_adj]
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; dsimp; omega,
      Finset.card_pair (by simp [Fin.ext_iff])]
  · obtain ⟨p, hp, hplen, -⟩ := exists_pathGraph_walk (n := n) (by omega) (n - 1) (by omega)
    exact ⟨⟨0, by omega⟩, ⟨n - 1, by omega⟩, p, hp, by omega⟩
  · exact (Finset.card_le_card (witnessedPathLengthsIn_subset_leafToLeafPathLengthsIn v N)).trans
      (pathGraph_leafToLeafPathLengthsIn_card_le_two (by omega) N)
end DegreeTwoNecessity

/-! ### 4. Section 5 Open Problems: Short-Path and Additive Critical Exponents -/
section CriticalExponents

/-- Set of exponents `c ∈ [0, 1]` for which some `C > 0` ensures that for every `N ≥ 1` and all
sufficiently large even `n`, every `n`-vertex 1--3 tree has `≥ C * N ^ c` lengths in `[0, N]`. -/
def shortPathExponentSet : Set ℝ :=
  {c ∈ Set.Icc (0 : ℝ) 1 | ∃ C > (0 : ℝ), ∀ (N : ℕ), 1 ≤ N → ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n →
    Even n → ∀ (T : SimpleGraph (Fin n)) [DecidableRel T.Adj], IsOneThreeTree T →
      C * (N : ℝ) ^ c ≤ ((leafToLeafPathLengthsIn T N).card : ℝ)}

theorem shortPathExponentSet_def :
    shortPathExponentSet = {c ∈ Set.Icc (0 : ℝ) 1 | ∃ C > (0 : ℝ), ∀ (N : ℕ), 1 ≤ N → ∃ n₀ : ℕ,
      ∀ (n : ℕ), n₀ ≤ n → Even n → ∀ (T : SimpleGraph (Fin n)) [DecidableRel T.Adj],
        IsOneThreeTree T → C * (N : ℝ) ^ c ≤ ((leafToLeafPathLengthsIn T N).card : ℝ)} := by rfl

@[simp, grind =] theorem mem_shortPathExponentSet_iff {c : ℝ} :
    c ∈ shortPathExponentSet ↔ c ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ C > (0 : ℝ), ∀ (N : ℕ), 1 ≤ N → ∃ n₀ : ℕ,
      ∀ (n : ℕ), n₀ ≤ n → Even n → ∀ (T : SimpleGraph (Fin n)) [DecidableRel T.Adj],
        IsOneThreeTree T → C * (N : ℝ) ^ c ≤ ((leafToLeafPathLengthsIn T N).card : ℝ) := by rfl

/-- Critical exponent `c* = sup shortPathExponentSet` for short leaf-to-leaf path lower bounds. -/
noncomputable def shortPathCritExponent : ℝ := sSup shortPathExponentSet
theorem shortPathCritExponent_def : shortPathCritExponent = sSup shortPathExponentSet := by rfl
private lemma bddAbove_shortPathExponentSet : BddAbove shortPathExponentSet :=
  ⟨1, fun _ hc ↦ hc.1.2⟩

/-- The exponent `2 / 3` belongs to `shortPathExponentSet`. -/
theorem two_thirds_mem_shortPathExponentSet : (2 : ℝ) / 3 ∈ shortPathExponentSet := by
  obtain ⟨C, hC, hmain⟩ := thm_smalllengths_fin
  exact ⟨⟨by norm_num, by norm_num⟩, C, hC, fun N hN ↦
    ⟨Nat.ceil ((2 : ℝ) ^ ((N : ℝ) / 2)), fun n hn hne T _ hT ↦
      hmain N hN n hne ((Nat.le_ceil _).trans (by exact_mod_cast hn)) T hT⟩⟩

/-- Lower bound `2 / 3 ≤ c*` on the short-path critical exponent. -/
theorem two_thirds_le_shortPathCritExponent : (2 : ℝ) / 3 ≤ shortPathCritExponent :=
  le_csSup bddAbove_shortPathExponentSet two_thirds_mem_shortPathExponentSet

/-- Upper bound `c* ≤ 1` on the short-path critical exponent. -/
theorem shortPathCritExponent_le_one : shortPathCritExponent ≤ 1 :=
  csSup_le ⟨(2 : ℝ) / 3, two_thirds_mem_shortPathExponentSet⟩ fun _ hc ↦ hc.1.2

/-- Finset of values `{a_i + a_j + (j - i) : 1 ≤ i < j ≤ n}` associated with `a : Fin n → ℕ`. -/
def additivePairDiffFinset {n : ℕ} (a : Fin n → ℕ) : Finset ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ p.1 < p.2).image
    fun p ↦ a p.1 + a p.2 + (p.2.val - p.1.val)
theorem additivePairDiffFinset_def {n : ℕ} (a : Fin n → ℕ) :
    additivePairDiffFinset a =
      ((Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ p.1 < p.2).image
        fun p ↦ a p.1 + a p.2 + (p.2.val - p.1.val) := by rfl

@[simp, grind =] theorem mem_additivePairDiffFinset_iff {n : ℕ} {a : Fin n → ℕ} {x : ℕ} :
    x ∈ additivePairDiffFinset a ↔
      ∃ i j : Fin n, i < j ∧ a i + a j + (j.val - i.val) = x := by
  simp only [additivePairDiffFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and, Prod.exists]

/-- Set of exponents `c ∈ [0, 1]` for which every sequence `a : Fin n → ℕ` bounded by `n ^ c`
(`n` sufficiently large) determines `Ω(n ^ c)` distinct values `a_i + a_j + (j - i)` (`i < j`). -/
def additiveSeqExponentSet : Set ℝ :=
  {c ∈ Set.Icc (0 : ℝ) 1 | ∃ C > (0 : ℝ), ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n → ∀ a : Fin n → ℕ,
    (∀ i : Fin n, (a i : ℝ) ≤ (n : ℝ) ^ c) →
      C * (n : ℝ) ^ c ≤ ((additivePairDiffFinset a).card : ℝ)}

theorem additiveSeqExponentSet_def :
    additiveSeqExponentSet = {c ∈ Set.Icc (0 : ℝ) 1 | ∃ C > (0 : ℝ), ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n →
      ∀ a : Fin n → ℕ, (∀ i : Fin n, (a i : ℝ) ≤ (n : ℝ) ^ c) →
        C * (n : ℝ) ^ c ≤ ((additivePairDiffFinset a).card : ℝ)} := by rfl

@[simp, grind =] theorem mem_additiveSeqExponentSet_iff {c : ℝ} :
    c ∈ additiveSeqExponentSet ↔ c ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ C > (0 : ℝ), ∃ n₀ : ℕ, ∀ (n : ℕ),
      n₀ ≤ n → ∀ a : Fin n → ℕ, (∀ i : Fin n, (a i : ℝ) ≤ (n : ℝ) ^ c) →
        C * (n : ℝ) ^ c ≤ ((additivePairDiffFinset a).card : ℝ) := by rfl

/-- Critical exponent `c' = sup additiveSeqExponentSet` for shifted pairwise sums. -/
noncomputable def additiveSeqCritExponent : ℝ := sSup additiveSeqExponentSet
theorem additiveSeqCritExponent_def :
    additiveSeqCritExponent = sSup additiveSeqExponentSet := by rfl
private lemma bddAbove_additiveSeqExponentSet : BddAbove additiveSeqExponentSet :=
  ⟨1, fun _ hc ↦ hc.1.2⟩

/-- The exponent `2 / 3` belongs to `additiveSeqExponentSet`. -/
theorem two_thirds_mem_additiveSeqExponentSet : (2 : ℝ) / 3 ∈ additiveSeqExponentSet := by
  refine ⟨⟨by norm_num, by norm_num⟩, 1 / 8, by norm_num, 64, fun n hn a ha ↦ ?_⟩
  set m : ℝ := (n : ℝ) ^ ((2 : ℝ) / 3)
  have hnR : (64 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hm16 : (16 : ℝ) ≤ m := by
    have h64 : (16 : ℝ) = (64 : ℝ) ^ ((2 : ℝ) / 3) := by
      rw [show (64 : ℝ) = (4 : ℝ) ^ (3 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
    rw [h64]; exact Real.rpow_le_rpow (by norm_num) hnR (by norm_num)
  let b : Fin n → ℝ := fun i ↦ (a i : ℝ)
  have hspread := additive_seq_card_bound b (by linarith : (1 : ℝ) / 16 ≤ m)
    fun i ↦ ⟨Nat.cast_nonneg _, ha i⟩
  have hsqrt_m : Real.sqrt m = (n : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]; norm_num
  rw [show (n : ℝ) / (4 * Real.sqrt m) = m / 4 by
    rw [hsqrt_m, div_eq_iff (by positivity)]
    have : m * (n : ℝ) ^ ((1 : ℝ) / 3) = (n : ℝ) := by
      dsimp [m]; rw [← Real.rpow_add hn_pos]; norm_num
    linarith] at hspread
  have step : ∀ (i₀ : Fin n) (f : Fin n → ℝ) (shift : ℝ),
      m / 4 ≤ ((Finset.univ.image f).card : ℝ) →
      (∀ j : Fin n, j ≠ i₀ → ∃ x ∈ additivePairDiffFinset a, (x : ℝ) = f j + shift) →
      (1 / 8 : ℝ) * m ≤ ((additivePairDiffFinset a).card : ℝ) := fun i₀ f shift hf hmem ↦ by
    have herase : (Finset.univ.image f).card ≤ ((Finset.univ.erase i₀).image f).card + 1 := by
      refine (Finset.card_le_card fun y hy ↦ ?_).trans (Finset.card_insert_le (f i₀) _)
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
      by_cases hj : j = i₀ <;> [exact hj ▸ Finset.mem_insert_self _ _;
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩, rfl⟩)]
    have hinj : ((Finset.univ.erase i₀).image f).card ≤ (additivePairDiffFinset a).card := by
      calc ((Finset.univ.erase i₀).image f).card
          = (((Finset.univ.erase i₀).image f).image (· + shift)).card :=
            (Finset.card_image_of_injective _ (add_left_injective shift)).symm
        _ ≤ ((additivePairDiffFinset a).image (Nat.cast : ℕ → ℝ)).card :=
            Finset.card_le_card fun z hz ↦ by
              obtain ⟨_, hy, rfl⟩ := Finset.mem_image.mp hz
              obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
              obtain ⟨x, hx, hx_eq⟩ := hmem j (Finset.mem_erase.mp hj).1
              exact Finset.mem_image.mpr ⟨x, hx, hx_eq⟩
        _ ≤ (additivePairDiffFinset a).card := Finset.card_image_le
    have hnat_R : ((Finset.univ.image f).card : ℝ) ≤ ((additivePairDiffFinset a).card : ℝ) + 1 := by
      exact_mod_cast herase.trans (Nat.add_le_add_right hinj 1)
    linarith
  rcases le_max_iff.mp hspread with hplus | hminus
  · let i₀ : Fin n := ⟨0, by omega⟩
    refine step i₀ (fun j ↦ b j + (j.val + 1 : ℝ)) (b i₀ - 1) hplus fun j hj ↦
      ⟨a i₀ + a j + (j.val - i₀.val), mem_additivePairDiffFinset_iff.mpr
        ⟨i₀, j, Fin.lt_def.mpr (Nat.pos_of_ne_zero fun h0 ↦ hj (Fin.ext h0)), rfl⟩,
        by simp only [b, i₀, Nat.sub_zero]; push_cast; ring⟩
  · let jl : Fin n := ⟨n - 1, by omega⟩
    refine step jl (fun i ↦ b i - (i.val + 1 : ℝ)) (b jl + (n : ℝ)) hminus fun i hi ↦ ?_
    have hlt : i < jl := Fin.lt_def.mpr (by
      have := mt Fin.ext hi; have := i.isLt; dsimp [jl] at *; omega)
    refine ⟨a i + a jl + (jl.val - i.val), mem_additivePairDiffFinset_iff.mpr ⟨i, jl, hlt, rfl⟩, ?_⟩
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub (Nat.le_of_lt hlt)]
    dsimp [b, jl]; rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring

/-- Lower bound `2 / 3 ≤ c'` on the additive sequence critical exponent. -/
theorem two_thirds_le_additiveSeqCritExponent : (2 : ℝ) / 3 ≤ additiveSeqCritExponent :=
  le_csSup bddAbove_additiveSeqExponentSet two_thirds_mem_additiveSeqExponentSet

/-- Upper bound `c' ≤ 1` on the additive sequence critical exponent. -/
theorem additiveSeqCritExponent_le_one : additiveSeqCritExponent ≤ 1 :=
  csSup_le ⟨(2 : ℝ) / 3, two_thirds_mem_additiveSeqExponentSet⟩ fun _ hc ↦ hc.1.2
end CriticalExponents
end Papers.arxiv_2504_11656
