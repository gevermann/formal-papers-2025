module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Lu, Wolfgang Steiner, Yuru Zou,
   "Hausdorff dimension of double‐base expansions and binary shifts with a hole",
   arXiv:2509.04227, https://arxiv.org/abs/2509.04227, DOI: https://doi.org/10.1112/blms.70344.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_04227.FibonacciSubst

/-!
# Fibonacci Substitution Renormalization Example (`ex3`)

This module completes the formalization of  in Lu, Steiner, and Zou
(`arXiv:2509.04227`), proving non-coincidence of shifts of `fibSeqA` and `fibSeqB`, exact cut-point
and split formulas `renormIdx_fibSeq` and `renormSplit_fibSeq`, primal and dual renormalization
substitution identities, substitution bracketing, and continuity of `holeDim q₀ q₁` at
`(fibSeqA, fibSeqB)`.

## Main declarations

* `fibSeq_shift_ne`, `renormIdx_fibSeq`, `renormSplit_fibSeq`, `renormSubst_fibSeq_w0_w1`,
  `renormSubst_fibSeq_10_lt`, `dualRenormSubst_fibSeq_eq`, `lt_dualRenormSubst_fibSeq_01`,
  `renormSubst_fibSeq_sandwich`, `continuousWithinAt_holeDim_fibSeq`.

## Source correspondence

* `uniquehd.tex` (`arXiv:2509.04227`):
  -  (lines 921--925): `fibSeq_shift_ne`, `renormIdx_fibSeq`, `renormSplit_fibSeq`,
    `renormSubst_fibSeq_w0_w1`, `renormSubst_fibSeq_10_lt`, `dualRenormSubst_fibSeq_eq`,
    `lt_dualRenormSubst_fibSeq_01`, `renormSubst_fibSeq_sandwich`,
    `continuousWithinAt_holeDim_fibSeq`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function PiNat Set SymbolicDynamics.FullShift
open scoped Topology

namespace Papers.arxiv_2509_04227

/-- No shift of `fibSeqA` equals `fibSeqB` and vice versa. -/
theorem fibSeq_shift_ne (m : ℕ) :
    shift m fibSeqA ≠ fibSeqB ∧ shift m fibSeqB ≠ fibSeqA := by
  have hc_nper : ∀ p ≥ 1, shift p (shift 2 fibSeqA) ≠ shift 2 fibSeqA := fun m hm hper ↦ by
    set c := shift 2 fibSeqA
    have hmul : ∀ q, (prefixList c (q * m)).count 1 = q * (prefixList c m).count 1 := fun q ↦ by
      induction q with
      | zero => simp
      | succ q ih =>
        have hshq : shift (q * m) c = c := by
          clear ih; induction q with
          | zero => simp
          | succ q ihq => rw [Nat.succ_mul, shift_add, ihq, hper]
        rw [Nat.succ_mul, prefixList_add, hshq, List.count_append, ih, Nat.succ_mul]
    set P := (prefixList c m).count 1
    let du : ℕ → ℤ := fun k ↦
      (m : ℤ) * ((fibSubstIter k).w0.count 1 : ℤ) - (P : ℤ) * ((fibSubstIter k).w0.length : ℤ)
    let dv : ℕ → ℤ := fun k ↦
      (m : ℤ) * ((fibSubstIter k).w1.count 1 : ℤ) - (P : ℤ) * ((fibSubstIter k).w1.length : ℤ)
    have hstep : ∀ k, dv (k + 1) = dv k + du k ∧ du (k + 1) = du k + dv (k + 1) := fun k ↦ by
      obtain ⟨hw1, hw0⟩ := fibSubstIter_words_succ k
      have hdv : dv (k + 1) = dv k + du k := by
        dsimp [du, dv]
        rw [hw1, List.count_append, List.length_append]
        push_cast; ring
      refine ⟨hdv, ?_⟩
      dsimp [du, dv]
      rw [hw0, List.count_append, List.length_append]
      push_cast; ring
    have hrec : ∀ k, du (k + 2) = 3 * du (k + 1) - du k := fun k ↦ by
      have h1 := hstep k; have h2 := hstep (k + 1); linarith
    have hdu0 : du 0 = -(P : ℤ) := by
      have hU0 : (fibSubstIter 0).w0 = [0] := rfl
      simp [du, hU0]
    have hdu1 : du 1 = (m : ℤ) - 3 * (P : ℤ) := by
      have hU1 : (fibSubstIter 1).w0 = [0, 1, 0] := rfl
      simp [du, hU1]; ring
    have hnz : ∀ k, ¬ (du k = 0 ∧ du (k + 1) = 0) := fun k ↦ by
      induction k with
      | zero => rw [hdu0, hdu1]; omega
      | succ k ih =>
        rintro ⟨h1, h2⟩
        have hr := hrec k
        have h0 : du k = 0 := by linarith
        exact ih ⟨h0, h1⟩
    have hex : ∃ k₀, (du k₀).natAbs ≤ (du (k₀ + 1)).natAbs := by
      by_contra! hdec
      have hbd : ∀ j, (du j).natAbs + j ≤ (du 0).natAbs := fun j ↦ by
        induction j with | zero => omega | succ j ih => have := hdec j; omega
      have := hbd ((du 0).natAbs + 1); omega
    obtain ⟨k₀, hk₀⟩ := hex
    have hk₀_pos : 1 ≤ (du (k₀ + 1)).natAbs := by
      by_contra h0
      have h1 : (du (k₀ + 1)).natAbs = 0 := by omega
      have h2 : (du k₀).natAbs = 0 := by omega
      exact hnz k₀ ⟨Int.natAbs_eq_zero.mp h2, Int.natAbs_eq_zero.mp h1⟩
    have hgrow : ∀ n, (du (k₀ + n)).natAbs ≤ (du (k₀ + n + 1)).natAbs ∧
        n + 1 ≤ (du (k₀ + n + 1)).natAbs := fun n ↦ by
      induction n with
      | zero => exact ⟨hk₀, hk₀_pos⟩
      | succ n ih =>
        have hr := hrec (k₀ + n)
        rw [show k₀ + n + 2 = k₀ + n + 1 + 1 from rfl] at hr
        rw [show k₀ + (n + 1) = k₀ + n + 1 by omega]
        have hx_le : (du (k₀ + n)).natAbs ≤ (du (k₀ + n + 1)).natAbs := ih.1
        have hy_ge : n + 1 ≤ (du (k₀ + n + 1)).natAbs := ih.2
        have hz_ge : 2 * (du (k₀ + n + 1)).natAbs ≤ (du (k₀ + n + 1 + 1)).natAbs := by
          have h1 : ((du (k₀ + n)).natAbs : ℤ) ≤ (du (k₀ + n + 1)).natAbs :=
            Int.ofNat_le.mpr hx_le
          rw [Int.natCast_natAbs, Int.natCast_natAbs] at h1
          have htri := abs_sub_abs_le_abs_sub (3 * du (k₀ + n + 1)) (du (k₀ + n))
          have h3 : |3 * du (k₀ + n + 1)| = 3 * |du (k₀ + n + 1)| := by
            rw [abs_mul, abs_of_pos (by norm_num)]
          have h2 : (2 : ℤ) * |du (k₀ + n + 1)| ≤ |3 * du (k₀ + n + 1) - du (k₀ + n)| := by
            linarith
          rw [← hr, ← Int.natCast_natAbs, ← Int.natCast_natAbs] at h2
          exact_mod_cast h2
        exact ⟨by omega, by omega⟩
    have hbound : ∀ k ≥ 1, (du k).natAbs ≤ m * m + 3 * m := fun k hk ↦ by
      set N := (fibSubstIter k).w0.length - 2
      have hlen_ge : 3 ≤ (fibSubstIter k).w0.length := by
        have hU1 : (fibSubstIter 1).w0.length = 3 := rfl
        exact hU1 ▸ (fibSubstIter_isPrefix hk).1.length_le
      have hprefA : (fibSubstIter k).w0 = prefixList fibSeqA 2 ++ prefixList c N := by
        rw [← (prefixList_fibSeq k).1, show (fibSubstIter k).w0.length = 2 + N by omega]
        exact prefixList_add fibSeqA 2 N
      set rem : ℕ := N % m
      have hdivN : prefixList c N =
          prefixList c (N / m * m) ++ prefixList (shift (N / m * m) c) rem := by
        conv_lhs => rw [← Nat.div_add_mod' N m]
        exact prefixList_add c (N / m * m) rem
      have hc1 : ((fibSubstIter k).w0.count 1 : ℤ) = (prefixList fibSeqA 2).count 1 +
          (N / m : ℕ) * (P : ℤ) + (prefixList (shift (N / m * m) c) rem).count 1 := by
        rw [hprefA, hdivN, List.count_append, List.count_append, hmul]; push_cast; ring
      have hc_le1 : (prefixList fibSeqA 2).count 1 ≤ 2 := List.count_le_length.trans (by simp)
      have hc_le2 : (prefixList (shift (N / m * m) c) rem).count 1 ≤ m :=
        List.count_le_length.trans (by rw [length_prefixList]; exact (Nat.mod_lt N hm).le)
      have hP_le : P ≤ m := List.count_le_length.trans (by simp)
      have hN_nat : (fibSubstIter k).w0.length = 2 + N / m * m + rem := by
        have := (Nat.div_add_mod' N m).symm; omega
      have hN_eq : ((fibSubstIter k).w0.length : ℤ) =
          2 + ((N / m : ℕ) : ℤ) * (m : ℤ) + (rem : ℤ) := by
        exact_mod_cast hN_nat
      have hdu_eq : du k = (m : ℤ) * (prefixList fibSeqA 2).count 1 +
          (m : ℤ) * (prefixList (shift (N / m * m) c) rem).count 1 -
          2 * (P : ℤ) - (P : ℤ) * (rem : ℤ) := by
        dsimp [du]; rw [hc1, hN_eq]; ring
      have hrem_le : (rem : ℤ) ≤ m := by exact_mod_cast (Nat.mod_lt N hm).le
      have hc1_le2 : ((prefixList fibSeqA 2).count 1 : ℤ) ≤ 2 := by exact_mod_cast hc_le1
      have hP_le_z : (P : ℤ) ≤ m := by exact_mod_cast hP_le
      have hc2_le_z : ((prefixList (shift (N / m * m) c) rem).count 1 : ℤ) ≤ m := by
        exact_mod_cast hc_le2
      have hm_z : (0 : ℤ) ≤ m := Int.natCast_nonneg _
      have hP_z : (0 : ℤ) ≤ P := Int.natCast_nonneg _
      have hrem_z : (0 : ℤ) ≤ rem := Int.natCast_nonneg _
      have hc1_z : (0 : ℤ) ≤ (prefixList fibSeqA 2).count 1 := Int.natCast_nonneg _
      have hc2_z : (0 : ℤ) ≤ (prefixList (shift (N / m * m) c) rem).count 1 := Int.natCast_nonneg _
      have hprod1 : (P : ℤ) * (rem : ℤ) ≤ (m : ℤ) * m := by nlinarith
      have hprod2 : (m : ℤ) * (prefixList (shift (N / m * m) c) rem).count 1 ≤ (m : ℤ) * m := by
        nlinarith
      have hmc1_le : (m : ℤ) * (prefixList fibSeqA 2).count 1 ≤ 2 * m := by nlinarith
      have hmc1_nn : 0 ≤ (m : ℤ) * (prefixList fibSeqA 2).count 1 := by positivity
      have hmc2_nn : 0 ≤ (m : ℤ) * (prefixList (shift (N / m * m) c) rem).count 1 := by
        positivity
      have hPrem_nn : 0 ≤ (P : ℤ) * (rem : ℤ) := by positivity
      set Mbd : ℕ := m * m + 3 * m
      have hMbd_z : (Mbd : ℤ) = (m : ℤ) * m + 3 * (m : ℤ) := by push_cast [Mbd]; ring
      have hdu_bounds : -(Mbd : ℤ) ≤ du k ∧ du k ≤ (Mbd : ℤ) := by
        rw [hMbd_z, hdu_eq]; constructor <;> linarith
      have hnat_z : ((du k).natAbs : ℤ) ≤ Mbd := by
        rw [Int.natCast_natAbs]; exact abs_le.mpr hdu_bounds
      exact_mod_cast hnat_z
    have hg := (hgrow (m * m + 3 * m + 2)).2
    have hb := hbound (k₀ + (m * m + 3 * m + 2) + 1) (by omega)
    omega
  rcases eq_or_ne m 0 with rfl | hm0
  · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h0 := congrFun h 0
      rw [shift_zero, fibSeq_init.1, fibSeq_init.2.2.2.2.2.2.1] at h0
      exact absurd h0 (by decide)
    · have h0 := congrFun h 0
      rw [shift_zero, fibSeq_init.1, fibSeq_init.2.2.2.2.2.2.1] at h0
      exact absurd h0 (by decide)
  · refine ⟨fun h ↦ hc_nper m (by omega) ?_, fun h ↦ hc_nper m (by omega) ?_⟩
    · have h2 := congrArg (shift 2) h
      rwa [← shift_add, Nat.add_comm m 2, shift_add, ← shift_two_fibSeqA_eq] at h2
    · have h2 := congrArg (shift 2) h
      rwa [← shift_add, Nat.add_comm m 2, shift_add, ← shift_two_fibSeqA_eq] at h2

/-- Cut-point formula $n_k = |\psi^k(0)|$ on `(fibSeqA, fibSeqB)` for all $k \ge 0$. -/
theorem renormIdx_fibSeq (k : ℕ) :
    renormIdx fibSeqA fibSeqB k = (fibSubstIter k).w0.length := by
  have ha1 : fibSeqA 1 = 1 := fibSeq_init.2.1
  have hsh_a : ∀ m ≥ 1, shift m fibSeqA ≠ fibSeqB := fun m _ ↦ (fibSeq_shift_ne m).1
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨_, hw0⟩ := fibSubstIter_words_succ k
    obtain ⟨hw1_2, hw0_2⟩ := fibSubstIter_words_succ (k + 1)
    refine renormIdx_succ_eq_of_match fibSeq_mem_admissiblePairs ha1 hsh_a
      (by rw [ih]; exact (fibSubstIter_strictMono_length (Nat.lt_succ_self k)).1) ?_ ?_ ?_
    · have hlt : (fibSubstIter (k + 1)).w0.length < (fibSubstIter (k + 2)).w0.length :=
        (fibSubstIter_strictMono_length (Nat.lt_succ_self (k + 1))).1
      have hpre : prefixList fibSeqA (fibSubstIter (k + 2)).w0.length =
          (fibSubstIter (k + 1)).w0 ++ (fibSubstIter (k + 2)).w1 :=
        (prefixList_fibSeq (k + 2)).1.trans hw0_2
      rw [eq_getElem_of_prefixList_eq hpre (by rw [← hw0_2]; exact hlt)]
      simp only [List.getElem_append_right le_rfl, Nat.sub_self]
      exact (fibSubstIter (k + 2)).getElem_word_zero 1
    · rw [ih, hw0, List.length_append, Nat.add_sub_cancel_left]
      have hlt : (fibSubstIter (k + 1)).w1.length < (fibSubstIter (k + 2)).w1.length :=
        (fibSubstIter_strictMono_length (Nat.lt_succ_self (k + 1))).2
      have hpre : prefixList fibSeqB (fibSubstIter (k + 2)).w1.length =
          (fibSubstIter (k + 1)).w1 ++ (fibSubstIter (k + 1)).w0 :=
        (prefixList_fibSeq (k + 2)).2.trans hw1_2
      rw [eq_getElem_of_prefixList_eq hpre (by rw [← hw1_2]; exact hlt)]
      simp only [List.getElem_append_right le_rfl, Nat.sub_self]
      exact (fibSubstIter (k + 1)).getElem_word_zero 0
    · intro r hr1 hr2; rw [ih] at hr1 ⊢
      have hltB : r - (fibSubstIter k).w0.length < (fibSubstIter (k + 1)).w1.length := by
        rw [hw0, List.length_append] at hr2; omega
      have hA_eq : prefixList fibSeqA (fibSubstIter (k + 1)).w0.length =
          (fibSubstIter k).w0 ++ (fibSubstIter (k + 1)).w1 :=
        (prefixList_fibSeq (k + 1)).1.trans hw0
      rw [eq_getElem_of_prefixList_eq hA_eq (by rw [← hw0]; exact hr2),
        eq_getElem_of_prefixList_eq (prefixList_fibSeq (k + 1)).2 hltB,
        List.getElem_append_right hr1]

/-- Optimal split formula $m_k = |\psi^{k-1}(0)|$ on `(fibSeqA, fibSeqB)` for all $k \ge 1$. -/
theorem renormSplit_fibSeq {k : ℕ} (hk : 1 ≤ k) :
    renormSplit fibSeqA fibSeqB k = (fibSubstIter (k - 1)).w0.length := by
  rw [renormSplit_eq_renormIdx_pred_of_diff_lt fibSeq_mem_admissiblePairs fibSeq_init.2.1
    (fun m _ ↦ (fibSeq_shift_ne m).1) hk (fun j hj ↦ ?_), renormIdx_fibSeq]
  rw [renormIdx_fibSeq, renormIdx_fibSeq, renormIdx_fibSeq, renormIdx_fibSeq]
  have h1 : (fibSubstIter (j + 1)).w0.length - (fibSubstIter j).w0.length =
      (fibSubstIter (j + 1)).w1.length := by
    rw [(fibSubstIter_words_succ j).2, List.length_append, Nat.add_sub_cancel_left]
  have h2 : (fibSubstIter k).w0.length - (fibSubstIter (k - 1)).w0.length =
      (fibSubstIter k).w1.length := by
    have hsucc : (fibSubstIter k).w0.length =
        (fibSubstIter (k - 1)).w0.length + (fibSubstIter k).w1.length := by
      have hw := (fibSubstIter_words_succ (k - 1)).2
      rw [Nat.sub_add_cancel hk] at hw; rw [hw, List.length_append]
    omega
  rw [h1, h2]; exact (fibSubstIter_strictMono_length hj).2

/-- Substitution words $\varphi_k(0) = \psi^{k-1}(0)$ and
$\varphi_k(1) = \psi^k(1) = \psi^{k-1}(10)$ for `(fibSeqA, fibSeqB)` and all $k \ge 1$. -/
theorem renormSubst_fibSeq_w0_w1 {k : ℕ} (hk : 1 ≤ k) :
    (renormSubst fibSeqA fibSeqB k).w0 = (fibSubstIter (k - 1)).w0 ∧
      (renormSubst fibSeqA fibSeqB k).w1 = (fibSubstIter k).w1 ∧
      (fibSubstIter k).w1 = (fibSubstIter (k - 1)).evalWord [1, 0] := by
  have ha1 := fibSeq_init.2.1
  have hsh_a : ∀ m ≥ 1, shift m fibSeqA ≠ fibSeqB := fun m _ ↦ (fibSeq_shift_ne m).1
  have hw0 : (renormSubst fibSeqA fibSeqB k).w0 = (fibSubstIter (k - 1)).w0 := by
    rw [renormSubst_w0 fibSeq_mem_admissiblePairs ha1 hsh_a hk, renormSplit_fibSeq hk,
      (prefixList_fibSeq (k - 1)).1]
  have hw1 : (renormSubst fibSeqA fibSeqB k).w1 = (fibSubstIter k).w1 := by
    rw [renormSubst_w1 fibSeq_mem_admissiblePairs ha1 hsh_a hk, renormSplit_fibSeq hk,
      renormIdx_fibSeq]
    have hsplit := prefixList_add fibSeqA (fibSubstIter (k - 1)).w0.length
      ((fibSubstIter k).w0.length - (fibSubstIter (k - 1)).w0.length)
    have hle := (fibSubstIter_isPrefix (by omega : k - 1 ≤ k)).1.length_le
    rw [Nat.add_sub_of_le hle, (prefixList_fibSeq k).1, (prefixList_fibSeq (k - 1)).1] at hsplit
    have hsucc : (fibSubstIter k).w0 = (fibSubstIter (k - 1)).w0 ++ (fibSubstIter k).w1 := by
      simpa [Nat.sub_add_cancel hk] using (fibSubstIter_words_succ (k - 1)).2
    exact List.append_cancel_left (hsplit.symm.trans hsucc)
  refine ⟨hw0, hw1, ?_⟩
  conv_lhs => rw [show k = (k - 1) + 1 by omega, (fibSubstIter_words_succ (k - 1)).1]
  simp [BinSubst.evalWord_cons]

private def baseFibSubst : BinSubst where
  w0 := [0]; w1 := [1, 0]; hw0 := ⟨[], rfl⟩; hw1 := ⟨[0], rfl⟩

private theorem baseFibSubst_w1 : baseFibSubst.w1 = [1, 0] := rfl

private theorem renormSubst_fibSeq_eq_comp {k : ℕ} (hk : 1 ≤ k) :
    renormSubst fibSeqA fibSeqB k = compSubst (fibSubstIter (k - 1)) baseFibSubst := by
  obtain ⟨hw0, hw1, h10⟩ := renormSubst_fibSeq_w0_w1 hk
  ext <;> simp [compSubst_w0, compSubst_w1, baseFibSubst, hw0, hw1, h10]

private theorem fibSubstIter_evalSeq_fibSeq (m : ℕ) :
    (fibSubstIter m).evalSeq fibSeqA = fibSeqA ∧ (fibSubstIter m).evalSeq fibSeqB = fibSeqB := by
  obtain ⟨hfixA, _, hfixB, _⟩ := fibSeq_fixedPoint
  rw [fibSubstIter_evalSeq, fibSubstIter_evalSeq]
  induction m with
  | zero => exact ⟨rfl, rfl⟩
  | succ m ih => simp only [Function.iterate_succ_apply', ih.1, ih.2]; exact ⟨hfixA, hfixB⟩

/-- For all $k \ge 1$, $\varphi_k((10)^\infty) = \psi^{k-1}((100)^\infty) \prec \mathbf{b}$ on
`(fibSeqA, fibSeqB)`. -/
theorem renormSubst_fibSeq_10_lt {k : ℕ} (hk : 1 ≤ k) :
    (renormSubst fibSeqA fibSeqB k).evalSeq (periodicWord [1, 0]) =
        (fibSubstIter (k - 1)).evalSeq (periodicWord [1, 0, 0]) ∧
      toLex ((renormSubst fibSeqA fibSeqB k).evalSeq (periodicWord [1, 0])) < toLex fibSeqB := by
  have heq : (renormSubst fibSeqA fibSeqB k).evalSeq (periodicWord [1, 0]) =
      (fibSubstIter (k - 1)).evalSeq (periodicWord [1, 0, 0]) := by
    rw [renormSubst_fibSeq_eq_comp hk, compSubst_evalSeq,
      baseFibSubst.evalSeq_periodicWord (by simp)]
    rfl
  refine ⟨heq, ?_⟩
  rw [heq, ← (fibSubstIter_evalSeq_fibSeq (k - 1)).2, (fibSubstIter (k - 1)).toLex_evalSeq_lt_iff]
  have hB := fibSeq_init.2.2.2.2.2.2
  refine toLex_lt_of_prefix_eq (k := 8) (fun s hs ↦ ?_) ?_
  · rw [periodicWord_apply_of_ne_nil (by simp)]
    rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [hB.1, hB.2.1, hB.2.2.1, hB.2.2.2.1, hB.2.2.2.2.1, hB.2.2.2.2.2.1,
        hB.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.1]
  · rw [periodicWord_apply_of_ne_nil (by simp), hB.2.2.2.2.2.2.2.2]; decide

/-- On `(flipSeq fibSeqB, flipSeq fibSeqA)`, $n'_k = |\psi^k(1)|$, $m'_k = |\psi^{k-1}(1)|$, and
the dual renormalization substitution $\varphi'_k$ equals $\psi^{k-1}$ for all $k \ge 1$. -/
theorem dualRenormSubst_fibSeq_eq {k : ℕ} (hk : 1 ≤ k) :
    renormIdx (flipSeq fibSeqB) (flipSeq fibSeqA) k = (fibSubstIter k).w1.length ∧
      renormSplit (flipSeq fibSeqB) (flipSeq fibSeqA) k = (fibSubstIter (k - 1)).w1.length ∧
      flipSubst (renormSubst (flipSeq fibSeqB) (flipSeq fibSeqA) k) = fibSubstIter (k - 1) := by
  set a' := flipSeq fibSeqB; set b' := flipSeq fibSeqA
  have hW' : (a', b') ∈ admissiblePairs :=
    flipSeq_mem_admissiblePairs_iff.mpr fibSeq_mem_admissiblePairs
  have ha1' : a' 1 = 1 := by
    change flipBit (fibSeqB 1) = 1
    rw [fibSeq_init.2.2.2.2.2.2.2.1]; rfl
  have hsh_a' : ∀ m ≥ 1, shift m a' ≠ b' := fun m _ h ↦ by
    exact (fibSeq_shift_ne m).2 (flipSeq_injective (by simpa [a', b'] using h))
  have hn' : ∀ j, renormIdx a' b' j = (fibSubstIter j).w1.length := fun j ↦ by
    induction j with
    | zero => rfl
    | succ j ih =>
      obtain ⟨hw1, _⟩ := fibSubstIter_words_succ j
      obtain ⟨hw1_2, _⟩ := fibSubstIter_words_succ (j + 1)
      refine renormIdx_succ_eq_of_match hW' ha1' hsh_a'
        (by rw [ih]; exact (fibSubstIter_strictMono_length (Nat.lt_succ_self j)).2) ?_ ?_ ?_
      · change flipBit (fibSeqB (fibSubstIter (j + 1)).w1.length) = 1
        have hpre : prefixList fibSeqB (fibSubstIter (j + 2)).w1.length =
            (fibSubstIter (j + 1)).w1 ++ (fibSubstIter (j + 1)).w0 :=
          (prefixList_fibSeq (j + 2)).2.trans hw1_2
        have hlt := (fibSubstIter_strictMono_length (Nat.lt_succ_self (j + 1))).2
        have hb0 : fibSeqB (fibSubstIter (j + 1)).w1.length = 0 := by
          rw [eq_getElem_of_prefixList_eq hpre (by rw [← hw1_2]; exact hlt)]
          simp only [List.getElem_append_right le_rfl, Nat.sub_self]
          exact (fibSubstIter (j + 1)).getElem_word_zero 0
        rw [hb0]; rfl
      · rw [ih, hw1, List.length_append, Nat.add_sub_cancel_left]
        change flipBit (fibSeqA (fibSubstIter j).w0.length) = 0
        have hpre : prefixList fibSeqA (fibSubstIter (j + 1)).w0.length =
            (fibSubstIter j).w0 ++ (fibSubstIter (j + 1)).w1 :=
          (prefixList_fibSeq (j + 1)).1.trans (fibSubstIter_words_succ j).2
        have hlt := (fibSubstIter_strictMono_length (Nat.lt_succ_self j)).1
        have ha1_at : fibSeqA (fibSubstIter j).w0.length = 1 := by
          rw [eq_getElem_of_prefixList_eq hpre (by rw [← (fibSubstIter_words_succ j).2]; exact hlt)]
          simp only [List.getElem_append_right le_rfl, Nat.sub_self]
          exact (fibSubstIter (j + 1)).getElem_word_zero 1
        rw [ha1_at]; rfl
      · intro r hr1 hr2; rw [ih] at hr1 ⊢
        change flipBit (fibSeqB r) = flipBit (fibSeqA (r - (fibSubstIter j).w1.length))
        congr 1
        have hltA : r - (fibSubstIter j).w1.length < (fibSubstIter j).w0.length := by
          rw [hw1, List.length_append] at hr2; omega
        have hB_eq : prefixList fibSeqB (fibSubstIter (j + 1)).w1.length =
            (fibSubstIter j).w1 ++ (fibSubstIter j).w0 := (prefixList_fibSeq (j + 1)).2.trans hw1
        rw [eq_getElem_of_prefixList_eq hB_eq (by rw [← hw1]; exact hr2),
          eq_getElem_of_prefixList_eq (prefixList_fibSeq j).1 hltA, List.getElem_append_right hr1]
  have hm' : renormSplit a' b' k = (fibSubstIter (k - 1)).w1.length := by
    rw [renormSplit_eq_renormIdx_pred_of_diff_lt hW' ha1' hsh_a' hk (fun j hj ↦ ?_), hn']
    rw [hn', hn', hn', hn']
    have h1 : (fibSubstIter (j + 1)).w1.length - (fibSubstIter j).w1.length =
        (fibSubstIter j).w0.length := by
      rw [(fibSubstIter_words_succ j).1, List.length_append, Nat.add_sub_cancel_left]
    have h2 : (fibSubstIter k).w1.length - (fibSubstIter (k - 1)).w1.length =
        (fibSubstIter (k - 1)).w0.length := by
      have hw := (fibSubstIter_words_succ (k - 1)).1
      rw [Nat.sub_add_cancel hk] at hw; rw [hw, List.length_append]; omega
    rw [h1, h2]; exact (fibSubstIter_strictMono_length (by omega)).1
  refine ⟨hn' k, hm', ?_⟩; ext
  · rw [flipSubst_w0, renormSubst_w1 hW' ha1' hsh_a' hk, hm', hn']
    have hsplit := prefixList_add fibSeqB (fibSubstIter (k - 1)).w1.length
      ((fibSubstIter k).w1.length - (fibSubstIter (k - 1)).w1.length)
    have hle := (fibSubstIter_isPrefix (by omega : k - 1 ≤ k)).2.length_le
    rw [Nat.add_sub_of_le hle, (prefixList_fibSeq k).2, (prefixList_fibSeq (k - 1)).2] at hsplit
    have hsucc : (fibSubstIter k).w1 = (fibSubstIter (k - 1)).w1 ++ (fibSubstIter (k - 1)).w0 := by
      simpa [Nat.sub_add_cancel hk] using (fibSubstIter_words_succ (k - 1)).1
    have hsuf := List.append_cancel_left (hsplit.symm.trans hsucc)
    dsimp [a']; rw [← prefixList_map_flipBit, List.map_map, hsuf]
    simp [Function.comp_def, flipBit_flipBit]
  · rw [flipSubst_w1, renormSubst_w0 hW' ha1' hsh_a' hk, hm']
    dsimp [a']; rw [← prefixList_map_flipBit, List.map_map, (prefixList_fibSeq (k - 1)).2]
    simp [Function.comp_def, flipBit_flipBit]

/-- For all $k \ge 1$, $\mathbf{a} \prec \varphi'_k((01)^\infty) = \psi^{k-1}((01)^\infty)$ on
`(fibSeqA, fibSeqB)`. -/
theorem lt_dualRenormSubst_fibSeq_01 {k : ℕ} (hk : 1 ≤ k) :
    toLex fibSeqA < toLex ((flipSubst (renormSubst (flipSeq fibSeqB) (flipSeq fibSeqA) k)).evalSeq
      (periodicWord [0, 1])) := by
  rw [(dualRenormSubst_fibSeq_eq hk).2.2]
  conv_lhs => rw [← (fibSubstIter_evalSeq_fibSeq (k - 1)).1]
  rw [(fibSubstIter (k - 1)).toLex_evalSeq_lt_iff]
  have hA := fibSeq_init
  refine toLex_lt_of_prefix_eq (k := 5) (fun s hs ↦ ?_) ?_
  · rw [periodicWord_apply_of_ne_nil (by simp)]
    rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4) with rfl | rfl | rfl | rfl | rfl <;>
      simp [hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2.1]
  · rw [hA.2.2.2.2.2.1, periodicWord_apply_of_ne_nil (by simp)]; decide

/-- Substitution bracketing $\varphi_k(0^\infty) \prec \mathbf{a} \prec \varphi_k(01^\infty)$ and
$\varphi_k(10^\infty) \prec \mathbf{b} \prec \varphi_k(1^\infty)$ for `(fibSeqA, fibSeqB)` and all
$k \ge 1$. -/
theorem renormSubst_fibSeq_sandwich {k : ℕ} (hk : 1 ≤ k) :
    let φ := renormSubst fibSeqA fibSeqB k
    toLex (φ.evalSeq zeroSeq) < toLex fibSeqA ∧
      toLex fibSeqA < toLex (φ.evalSeq (prependWord [0] oneSeq)) ∧
      toLex (φ.evalSeq (prependWord [1] zeroSeq)) < toLex fibSeqB ∧
      toLex fibSeqB < toLex (φ.evalSeq oneSeq) := by
  intro φ; have hφ := renormSubst_fibSeq_eq_comp hk
  obtain ⟨hiterA, hiterB⟩ := fibSubstIter_evalSeq_fibSeq (k - 1)
  have hI := fibSeq_init; have hB := hI.2.2.2.2.2.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [φ]
    rw [hφ, compSubst_evalSeq, ← hiterA, (fibSubstIter (k - 1)).toLex_evalSeq_lt_iff,
      baseFibSubst.evalSeq_zeroSeq]
    refine toLex_lt_of_prefix_eq (k := 1) (fun s hs ↦ ?_) ?_
    · obtain rfl : s = 0 := by omega
      rw [periodicWord_apply_of_lt (by simp [baseFibSubst]), hI.1]; rfl
    · rw [periodicWord_apply_of_ne_nil (by simp [baseFibSubst]), hI.2.1]; decide
  · dsimp only [φ]
    rw [hφ, compSubst_evalSeq]; conv_lhs => rw [← hiterA]
    rw [(fibSubstIter (k - 1)).toLex_evalSeq_lt_iff, baseFibSubst.evalSeq_prependWord,
      baseFibSubst.evalSeq_oneSeq, baseFibSubst_w1]
    refine toLex_lt_of_prefix_eq (k := 5) (fun s hs ↦ ?_) ?_
    · rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4) with rfl | rfl | rfl | rfl | rfl
      · rw [hI.1, prependWord_apply_of_lt (by simp [baseFibSubst])]; rfl
      · rw [hI.2.1, prependWord_apply_of_le (by simp [baseFibSubst]), periodicWord_10_apply]; rfl
      · rw [hI.2.2.1, prependWord_apply_of_le (by simp [baseFibSubst]), periodicWord_10_apply]; rfl
      · rw [hI.2.2.2.1, prependWord_apply_of_le (by simp [baseFibSubst]),
          periodicWord_10_apply]; rfl
      · rw [hI.2.2.2.2.1, prependWord_apply_of_le (by simp [baseFibSubst]),
          periodicWord_10_apply]; rfl
    · rw [hI.2.2.2.2.2.1, prependWord_apply_of_le (by simp [baseFibSubst]), periodicWord_10_apply]
      decide
  · dsimp only [φ]
    rw [hφ, compSubst_evalSeq, ← hiterB, (fibSubstIter (k - 1)).toLex_evalSeq_lt_iff,
      baseFibSubst.evalSeq_prependWord, baseFibSubst.evalSeq_zeroSeq]
    refine toLex_lt_of_prefix_eq (k := 3) (fun s hs ↦ ?_) ?_
    · rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2) with rfl | rfl | rfl
      · rw [prependWord_apply_of_lt (by simp [baseFibSubst]), hB.1]; rfl
      · rw [prependWord_apply_of_lt (by simp [baseFibSubst]), hB.2.1]; rfl
      · rw [prependWord_apply_of_le (by simp [baseFibSubst]),
          periodicWord_apply_of_ne_nil (by simp [baseFibSubst]), hB.2.2.1]; rfl
    · rw [prependWord_apply_of_le (by simp [baseFibSubst]),
        periodicWord_apply_of_ne_nil (by simp [baseFibSubst]), hB.2.2.2.1]; decide
  · dsimp only [φ]
    rw [hφ, compSubst_evalSeq]; conv_lhs => rw [← hiterB]
    rw [(fibSubstIter (k - 1)).toLex_evalSeq_lt_iff, baseFibSubst.evalSeq_oneSeq, baseFibSubst_w1]
    refine toLex_lt_of_prefix_eq (k := 2) (fun s hs ↦ ?_) ?_
    · rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
      · rw [hB.1, periodicWord_10_apply]; rfl
      · rw [hB.2.1, periodicWord_10_apply]; rfl
    · rw [hB.2.2.1, periodicWord_10_apply]; decide

/-- Continuity of `holeDim q₀ q₁` at `(fibSeqA, fibSeqB)` deduced via substitution bracketing. -/
theorem continuousWithinAt_holeDim_fibSeq {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁) :
    ContinuousWithinAt (fun ab : (ℕ → Fin 2) × (ℕ → Fin 2) ↦ holeDim q₀ q₁ ab.1 ab.2)
      {ab | ab.1 0 = 0 ∧ ab.2 0 = 1} (fibSeqA, fibSeqB) := by
  refine continuousWithinAt_holeDim_of_subst_sandwich hq₀ hq₁
    (fun k ↦ renormSubst fibSeqA fibSeqB (k + 1)) ?_
    (fun k ↦ renormSubst_fibSeq_sandwich (Nat.le_add_left 1 k))
  rw [not_bddAbove_iff]; intro L
  refine ⟨((renormSubst fibSeqA fibSeqB (L + 1)).evalWord [0, 1]).length, ⟨L, rfl⟩, ?_⟩
  rw [renormSubst_evalWord_01 fibSeq_mem_admissiblePairs fibSeq_init.2.1
    (fun m _ ↦ (fibSeq_shift_ne m).1) (by omega), length_prefixList, renormIdx_fibSeq]
  have := (fibSubstIter_length_bounds (L + 1)).1; omega

end Papers.arxiv_2509_04227
