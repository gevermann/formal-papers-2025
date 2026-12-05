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

public import Papers.arxiv_2509_04227.RenormExamples

/-!
# Periodic Cross-Approximation Renormalization Example (`ex2`)

This module formalizes the periodic cross-approximation example illustrating
 and  at $((011)^\infty, (10)^\infty)$ in Lu, Steiner,
and Zou (`arXiv:2509.04227`), together with the counterexample showing that the candidate dual split
$m'_k = 1$ fails admissibility for $k \ge 2$.

## Main declarations

* `ex2_mem_admissiblePairs`, `ex2_shift_ne`, `renormIdx_ex2`, `renormSplit_ex2`,
  `renormSubst_ex2_w0`, `renormSubst_ex2_w1`, `renormSubst_ex2_evalSeq_01`,
  `renormSubst_ex2_evalSeq_10`, `renormSubst_ex2_10_bounded_away`.
* `renormIdx_ex2_dual`, `renormSplit_ex2_dual`, `dualRenormSubst_ex2_w0_w1`,
  `ex2_split_one_not_mem_admissiblePairs`, `dualRenormSubst_ex2_evalSeq_01_bounded_away`,
  `dualRenormSubst_ex2_evalSeq_10`, `ex2_cross_mem_admissiblePairs`, `strictMono_ex2_left`,
  `tendsto_ex2_left`, `strictAnti_ex2_right`, `tendsto_ex2_right`,
  `continuousWithinAt_holeDim_ex2`.

## Source correspondence

* `uniquehd.tex` (`arXiv:2509.04227`):
  -  (lines 907--916): `ex2_mem_admissiblePairs`, `ex2_shift_ne`, `renormIdx_ex2`,
    `renormSplit_ex2`, `renormSubst_ex2_w0`, `renormSubst_ex2_w1`, `renormSubst_ex2_evalSeq_01`,
    `renormSubst_ex2_evalSeq_10`, `renormSubst_ex2_10_bounded_away`, `renormIdx_ex2_dual`,
    `renormSplit_ex2_dual`, `dualRenormSubst_ex2_w0_w1`, `ex2_split_one_not_mem_admissiblePairs`,
    `dualRenormSubst_ex2_evalSeq_01_bounded_away`, `dualRenormSubst_ex2_evalSeq_10`,
    `ex2_cross_mem_admissiblePairs`, `strictMono_ex2_left`, `tendsto_ex2_left`,
    `strictAnti_ex2_right`, `tendsto_ex2_right`, `continuousWithinAt_holeDim_ex2`.

## Formalization Notes

* In  (`uniquehd.tex` line 910), the dual split is printed as $m'_k = 1$ with
  $\varphi'_k(0) = (01)^k$ and $\varphi'_k(1) = 1$; for $k \ge 2$ that split fails admissibility
  (`ex2_split_one_not_mem_admissiblePairs`), whereas the unique admissible split is $m'_k = 2k - 1$
  (`renormSplit_ex2_dual`, `dualRenormSubst_ex2_w0_w1`), leaving $\varphi'_k((10)^\infty) =
  ((10)^k 1)^\infty$ unchanged and keeping $\varphi'_k((01)^\infty) = (011(01)^{k-1})^\infty$
  bounded away from the left of $(011)^\infty$.
-/

public section

noncomputable section

open Filter Function PiNat Set SymbolicDynamics.FullShift
open scoped Topology

namespace Papers.arxiv_2509_04227

/-! ### 2. Periodic Cross-Approximation Example (`(011)^∞` and `(10)^∞`) -/

private theorem shift_periodicWord_011_mod (n : ℕ) :
    (n % 3 = 0 ∧ shift n (periodicWord [0, 1, 1]) = periodicWord [0, 1, 1]) ∨
      (n % 3 = 1 ∧ shift n (periodicWord [0, 1, 1]) = periodicWord [1, 1, 0]) ∨
      (n % 3 = 2 ∧ shift n (periodicWord [0, 1, 1]) = periodicWord [1, 0, 1]) := by
  have hmul : shift (n / 3 * 3) (periodicWord [0, 1, 1]) = periodicWord [0, 1, 1] := by
    simpa using shift_mul_length_periodicWord [0, 1, 1] (n / 3)
  have hdiv : shift n (periodicWord [0, 1, 1]) = shift (n % 3) (periodicWord [0, 1, 1]) := by
    conv_lhs => rw [← Nat.div_add_mod' n 3, shift_add, hmul]
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h0 | h1 | h2
  · exact .inl ⟨h0, by rw [hdiv, h0, shift_zero]⟩
  · exact .inr (.inl ⟨h1, by rw [hdiv, h1]; exact shift_periodicWord_rot [0] [1, 1] (by simp)⟩)
  · exact .inr (.inr ⟨h2, by rw [hdiv, h2]; exact shift_periodicWord_rot [0, 1] [1] (by simp)⟩)

/-- The periodic pair $((011)^\infty, (10)^\infty)$ belongs to `admissiblePairs`. -/
theorem ex2_mem_admissiblePairs :
    (periodicWord [0, 1, 1], periodicWord [1, 0]) ∈ admissiblePairs := by
  have ha_mem :
      periodicWord [0, 1, 1] ∈ holeShift (periodicWord [0, 1, 1]) (periodicWord [1, 0]) := by
    rw [mem_holeShift_iff_le_or_le]; intro n
    rcases shift_periodicWord_011_mod n with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
    · left; rw [h]
    · right; rw [h]; refine (toLex_lt_of_prefix_eq (k := 1) (fun j hj ↦ ?_) ?_).le
      · obtain rfl : j = 0 := by omega
        rw [periodicWord_apply_of_lt (by simp), periodicWord_apply_of_lt (by simp)]; rfl
      · rw [periodicWord_apply_of_lt (by simp), periodicWord_apply_of_lt (by simp)]; decide
    · right; rw [h]; refine (toLex_lt_of_prefix_eq (k := 3) (fun j hj ↦ ?_) ?_).le
      · rw [periodicWord_apply_of_ne_nil (by simp), periodicWord_apply_of_lt (by simp; omega)]
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> rfl
      · rw [periodicWord_apply_of_ne_nil (by simp), periodicWord_apply_of_ne_nil (by simp)]; decide
  have hb_mem : periodicWord [1, 0] ∈ holeShift (periodicWord [0, 1, 1]) (periodicWord [1, 0]) := by
    rw [mem_holeShift_iff_le_or_le]; intro n
    rcases shift_periodicWord_10_even_odd n with ⟨_, h⟩ | ⟨_, h⟩
    · right; rw [h]
    · left; rw [h]; refine (toLex_lt_of_prefix_eq (k := 2) (fun j hj ↦ ?_) ?_).le
      · rw [periodicWord_apply_of_lt (by simp; omega), periodicWord_apply_of_lt (by simp; omega)]
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> rfl
      · rw [periodicWord_apply_of_ne_nil (by simp), periodicWord_apply_of_lt (by simp)]; decide
  exact ⟨rfl, rfl, ha_mem, hb_mem⟩

/-- No shift of $(011)^\infty$ equals $(10)^\infty$ and vice versa. -/
theorem ex2_shift_ne (m : ℕ) :
    shift m (periodicWord [0, 1, 1]) ≠ periodicWord [1, 0] ∧
      shift m (periodicWord [1, 0]) ≠ periodicWord [0, 1, 1] := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases shift_periodicWord_011_mod m with ⟨_, hm0⟩ | ⟨_, hm1⟩ | ⟨_, hm2⟩
    · exact zero_ne_one (congrFun (hm0.symm.trans h) 0)
    · exact one_ne_zero (congrFun (hm1.symm.trans h) 1)
    · exact one_ne_zero (congrFun (hm2.symm.trans h) 3)
  · rcases shift_periodicWord_10_even_odd m with ⟨_, he⟩ | ⟨_, ho⟩
    · exact one_ne_zero (congrFun (he.symm.trans h) 0)
    · exact zero_ne_one (congrFun (ho.symm.trans h) 2)

/-- Cut-point formula $n_k = 3k - 1$ for $((011)^\infty, (10)^\infty)$ for all $k \ge 1$. -/
theorem renormIdx_ex2 {k : ℕ} (hk : 1 ≤ k) :
    renormIdx (periodicWord [0, 1, 1]) (periodicWord [1, 0]) k = 3 * k - 1 := by
  have ha1 : periodicWord [0, 1, 1] 1 = 1 := rfl
  have hsh_a : ∀ m ≥ 1, shift m (periodicWord [0, 1, 1]) ≠ periodicWord [1, 0] :=
    fun m _ ↦ (ex2_shift_ne m).1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m with
  | zero =>
    change renormIdx (periodicWord [0, 1, 1]) (periodicWord [1, 0]) (0 + 1) = 2
    refine renormIdx_succ_eq_of_match ex2_mem_admissiblePairs ha1 hsh_a (by simp) rfl rfl
      fun r hr1 hr2 ↦ ?_
    rw [renormIdx_zero] at hr1 ⊢; obtain rfl : r = 1 := (by omega); rfl
  | succ m ih =>
    have ih' := ih (by omega)
    rw [show 1 + (m + 1) = (1 + m) + 1 by omega]
    refine renormIdx_succ_eq_of_match ex2_mem_admissiblePairs ha1 hsh_a
      (by rw [ih']; omega) ?_ ?_ ?_
    · rw [periodicWord_apply_of_ne_nil (by simp)]
      simp [show (3 * ((1 + m) + 1) - 1) % 3 = 2 by omega]
    · rw [ih', show 3 * ((1 + m) + 1) - 1 - (3 * (1 + m) - 1) = 3 by omega]; rfl
    · intro r hr1 hr2; rw [ih'] at hr1 ⊢
      rcases (by omega : r = 3 * (1 + m) - 1 ∨ r = 3 * (1 + m) ∨ r = 3 * (1 + m) + 1) with
        rfl | rfl | rfl
      · rw [Nat.sub_self, periodicWord_apply_of_ne_nil (by simp)]
        simp [show (3 * (1 + m) - 1) % 3 = 2 by omega]
      · rw [show 3 * (1 + m) - (3 * (1 + m) - 1) = 1 by omega,
          periodicWord_apply_of_ne_nil (by simp)]
        simp [show (3 * (1 + m)) % 3 = 0 by omega]
      · rw [show 3 * (1 + m) + 1 - (3 * (1 + m) - 1) = 2 by omega,
          periodicWord_apply_of_ne_nil (by simp)]; simp [show (3 * (1 + m) + 1) % 3 = 1 by omega]

private theorem prefixList_011_3k_add_2 (m : ℕ) :
    prefixList (periodicWord [0, 1, 1]) (3 * m + 2) =
      [0, 1] ++ (List.replicate m [1, 0, 1]).flatten := by
  induction m with
  | zero =>
    refine List.ext_getElem (by simp) fun s hs1 _ ↦ ?_
    rw [getElem_prefixList, periodicWord_apply_of_ne_nil (by simp)]
    rcases (by simp at hs1; omega : s = 0 ∨ s = 1) with rfl | rfl <;> rfl
  | succ m ih =>
    rw [show 3 * (m + 1) + 2 = (3 * m + 2) + 3 by ring, prefixList_add, ih, List.replicate_succ',
      List.flatten_append, List.flatten_singleton, List.append_assoc]
    congr 1
    rcases shift_periodicWord_011_mod (3 * m + 2) with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, heq⟩
    · omega
    · omega
    · rw [heq]; simpa using prefixList_periodicWord_length (u := [1, 0, 1])

private theorem prefixList_011_3k_add_2_alt (m : ℕ) :
    [0, 1] ++ (List.replicate m ([1, 0, 1] : List (Fin 2))).flatten =
      (List.replicate m [0, 1, 1]).flatten ++ [0, 1] := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ', List.flatten_append, List.flatten_singleton, ← List.append_assoc, ih,
      List.replicate_succ', List.flatten_append, List.flatten_singleton]; simp [List.append_assoc]

/-- Optimal split formula $m_k = 3k - 4$ for $((011)^\infty, (10)^\infty)$ for all $k \ge 2$. -/
theorem renormSplit_ex2 {k : ℕ} (hk : 2 ≤ k) :
    renormSplit (periodicWord [0, 1, 1]) (periodicWord [1, 0]) k = 3 * k - 4 := by
  set a := periodicWord ([0, 1, 1] : List (Fin 2))
  set b := periodicWord ([1, 0] : List (Fin 2))
  have ha1 : a 1 = 1 := rfl
  have hsh_a : ∀ m ≥ 1, shift m a ≠ b := fun m _ ↦ (ex2_shift_ne m).1
  obtain ⟨j, hjk, hmk⟩ := exists_lt_renormSplit_eq_renormIdx ex2_mem_admissiblePairs ha1 hsh_a
    (by omega : 1 ≤ k)
  rcases eq_or_lt_of_le (by omega : j ≤ k - 1) with rfl | hj_lt
  · rw [hmk, show renormIdx a b (k - 1) = 3 * (k - 1) - 1 from renormIdx_ex2 (by omega)]; omega
  · exfalso
    set nk := renormIdx a b k; have hnk : nk = 3 * k - 1 := renormIdx_ex2 (by omega)
    set nkm1 := renormIdx a b (k - 1)
    have hnkm1 : nkm1 = 3 * k - 4 := by
      have h := renormIdx_ex2 (k := k - 1) (by omega); change nkm1 = 3 * (k - 1) - 1 at h; omega
    have hle_min := renormSubst_rot_le_of_one ex2_mem_admissiblePairs ha1 hsh_a (by omega)
      (by omega : nkm1 < nk) (apply_renormIdx_eq_one ex2_mem_admissiblePairs ha1 hsh_a (k - 1))
    rw [(renormSubst a b k).evalSeq_periodicWord (by simp),
      renormSubst_evalWord_10 ex2_mem_admissiblePairs ha1 hsh_a (by omega), hmk] at hle_min
    have hsh_km1 : prefixList (shift nkm1 a) (nk - nkm1) = [1, 0, 1] := by
      rw [hnk, hnkm1, show 3 * k - 1 - (3 * k - 4) = 3 by omega]
      rcases shift_periodicWord_011_mod (3 * k - 4) with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, heq⟩
      · omega
      · omega
      · rw [show a = periodicWord [0, 1, 1] from rfl, heq]
        simpa using prefixList_periodicWord_length (u := [1, 0, 1])
    have hrot_km1 : prefixList (shift nkm1 a) (nk - nkm1) ++ prefixList a nkm1 =
        [1, 0] ++ (List.replicate (k - 1) [1, 0, 1]).flatten := by
      rw [hsh_km1, hnkm1, show 3 * k - 4 = 3 * (k - 2) + 2 by omega,
        show a = periodicWord [0, 1, 1] from rfl, prefixList_011_3k_add_2 (k - 2)]
      conv_rhs => rw [show k - 1 = 1 + (k - 2) by omega, List.replicate_add, List.flatten_append]
      rfl
    rcases eq_or_ne j 0 with rfl | hj0
    · have hsh0 : shift 1 a = periodicWord [1, 1, 0] := shift_periodicWord_rot [0] [1, 1] (by simp)
      have hlen_l1 :
          2 ≤ ([1, 0] ++ (List.replicate (k - 1) ([1, 0, 1] : List (Fin 2))).flatten).length := by
        simp [List.length_flatten, List.map_replicate, List.sum_replicate]
      have hlt : toLex (periodicWord (prefixList (shift nkm1 a) (nk - nkm1) ++
            prefixList a nkm1)) <
          toLex (periodicWord (prefixList (shift 1 a) (nk - 1) ++ prefixList a 1)) := by
        rw [hrot_km1]; refine toLex_lt_of_prefix_eq (k := 1) (fun s hs ↦ ?_) ?_
        · obtain rfl : s = 0 := by omega
          rw [periodicWord_apply_of_lt (by omega), periodicWord_apply_of_lt (by simp),
            List.getElem_append_left (by simp), List.getElem_append_left (by simp; omega),
            getElem_prefixList, hsh0, periodicWord_apply_of_lt (by simp)]; rfl
        · rw [periodicWord_apply_of_lt (by omega), periodicWord_apply_of_lt (by simp; omega),
            List.getElem_append_left (by simp), List.getElem_append_left (by simp; omega),
            getElem_prefixList, hsh0, periodicWord_apply_of_lt (by simp)]; decide
      rw [show renormIdx a b 0 = 1 from rfl] at hle_min; exact hlt.not_ge hle_min
    · have hnj : renormIdx a b j = 3 * j - 1 := renormIdx_ex2 (by omega)
      have hshj : shift (renormIdx a b j) a = periodicWord [1, 0, 1] := by
        rw [hnj]; rcases shift_periodicWord_011_mod (3 * j - 1) with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, heq⟩
        · omega
        · omega
        · exact heq
      have hlt : toLex (periodicWord (prefixList (shift nkm1 a) (nk - nkm1) ++
            prefixList a nkm1)) <
          toLex (periodicWord (prefixList (shift (renormIdx a b j) a)
            (nk - renormIdx a b j) ++ prefixList a (renormIdx a b j))) := by
        rw [hrot_km1]
        have hlen_r : 6 ≤ nk - renormIdx a b j := by rw [hnk, hnj]; omega
        have hrhs4 : ∀ s (hs : s < 4),
            (periodicWord (prefixList (shift (renormIdx a b j) a)
              (nk - renormIdx a b j) ++ prefixList a (renormIdx a b j))) s =
            ([1, 0, 1, 1] : List (Fin 2))[s]'(by simp; omega) := fun s hs ↦ by
          rw [periodicWord_apply_of_lt (by simp; omega), List.getElem_append_left (by simp; omega),
            getElem_prefixList, hshj, periodicWord_apply_of_ne_nil (by simp)]
          rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3) with rfl | rfl | rfl | rfl <;> rfl
        have hlhs4 : ∀ s (hs : s < 4),
            periodicWord ([1, 0] ++
              (List.replicate (k - 1) ([1, 0, 1] : List (Fin 2))).flatten) s =
            ([1, 0, 1, 0] : List (Fin 2))[s]'(by simp; omega) := fun s hs ↦ by
          obtain ⟨m, hm⟩ : ∃ m, k - 1 = m + 1 := ⟨k - 2, by omega⟩
          have hW : ([1, 0] ++ (List.replicate (k - 1) ([1, 0, 1] : List (Fin 2))).flatten) =
              [1, 0, 1, 0, 1] ++ (List.replicate m [1, 0, 1]).flatten := by
            rw [hm, List.replicate_succ, List.flatten_cons]; rfl
          rw [hW, periodicWord_apply_of_lt (by simp; omega),
            List.getElem_append_left (by simp; omega)]
          rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3) with rfl | rfl | rfl | rfl <;> rfl
        refine toLex_lt_of_prefix_eq (k := 3) (fun s hs ↦ ?_) ?_
        · rw [hlhs4 s (by omega), hrhs4 s (by omega)]
          rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2) with rfl | rfl | rfl <;> rfl
        · rw [hlhs4 3 (by omega), hrhs4 3 (by omega)]
          exact (by decide : (0 : Fin 2) < 1)
      exact hlt.not_ge hle_min

/-- Formula $\varphi_k(0) = 01(101)^{k-2}$ for $((011)^\infty, (10)^\infty)$ and $k \ge 2$. -/
theorem renormSubst_ex2_w0 {k : ℕ} (hk : 2 ≤ k) :
    (renormSubst (periodicWord [0, 1, 1]) (periodicWord [1, 0]) k).w0 =
      [0, 1] ++ (List.replicate (k - 2) [1, 0, 1]).flatten := by
  rw [renormSubst_w0 ex2_mem_admissiblePairs rfl (fun m _ ↦ (ex2_shift_ne m).1) (by omega),
    renormSplit_ex2 hk, show 3 * k - 4 = 3 * (k - 2) + 2 by omega, prefixList_011_3k_add_2]

/-- Formula $\varphi_k(1) = 101$ for $((011)^\infty, (10)^\infty)$ and $k \ge 2$. -/
theorem renormSubst_ex2_w1 {k : ℕ} (hk : 2 ≤ k) :
    (renormSubst (periodicWord [0, 1, 1]) (periodicWord [1, 0]) k).w1 = [1, 0, 1] := by
  rw [renormSubst_w1 ex2_mem_admissiblePairs rfl (fun m _ ↦ (ex2_shift_ne m).1) (by omega),
    renormSplit_ex2 hk, renormIdx_ex2 (by omega), show 3 * k - 1 - (3 * k - 4) = 3 by omega]
  rcases shift_periodicWord_011_mod (3 * k - 4) with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, heq⟩
  · omega
  · omega
  · rw [heq]; simpa using prefixList_periodicWord_length (u := [1, 0, 1])

/-- Formula $\varphi_k((01)^\infty) = ((011)^{k-1} 01)^\infty$ for $k \ge 2$. -/
theorem renormSubst_ex2_evalSeq_01 {k : ℕ} (hk : 2 ≤ k) :
    (renormSubst (periodicWord [0, 1, 1]) (periodicWord [1, 0]) k).evalSeq (periodicWord [0, 1]) =
      periodicWord ((List.replicate (k - 1) [0, 1, 1]).flatten ++ [0, 1]) := by
  rw [(renormSubst _ _ k).evalSeq_periodicWord (by simp),
    renormSubst_evalWord_01 ex2_mem_admissiblePairs rfl (fun m _ ↦ (ex2_shift_ne m).1) (by omega),
    renormIdx_ex2 (by omega), show 3 * k - 1 = 3 * (k - 1) + 2 by omega,
    prefixList_011_3k_add_2, prefixList_011_3k_add_2_alt]

/-- Formula $\varphi_k((10)^\infty) = (10(101)^{k-1})^\infty$ for $k \ge 2$. -/
theorem renormSubst_ex2_evalSeq_10 {k : ℕ} (hk : 2 ≤ k) :
    (renormSubst (periodicWord [0, 1, 1]) (periodicWord [1, 0]) k).evalSeq (periodicWord [1, 0]) =
      periodicWord ([1, 0] ++ (List.replicate (k - 1) [1, 0, 1]).flatten) := by
  rw [(renormSubst _ _ k).evalSeq_periodicWord (by simp), BinSubst.evalWord_cons,
    BinSubst.evalWord_cons, BinSubst.evalWord_nil, List.append_nil, BinSubst.word_one,
    BinSubst.word_zero, renormSubst_ex2_w1 hk, renormSubst_ex2_w0 hk]
  congr 1
  conv_rhs => rw [show k - 1 = 1 + (k - 2) by omega, List.replicate_add, List.flatten_append]
  rfl

/-- For every $k \ge 2$, $\varphi_k((10)^\infty)$ is uniformly bounded away from the right of
$(10)^\infty$ by $1010110^\infty$. -/
theorem renormSubst_ex2_10_bounded_away {k : ℕ} (hk : 2 ≤ k) :
    toLex (periodicWord [1, 0]) < toLex (prependWord [1, 0, 1, 0, 1, 1] zeroSeq) ∧
      toLex (prependWord [1, 0, 1, 0, 1, 1] zeroSeq) ≤
        toLex ((renormSubst (periodicWord [0, 1, 1]) (periodicWord [1, 0]) k).evalSeq
          (periodicWord [1, 0])) := by
  refine ⟨toLex_lt_of_prefix_eq (k := 5) (fun s hs ↦ ?_) ?_, ?_⟩
  · rw [periodicWord_10_apply, prependWord_apply_of_lt (by simp; omega)]
    rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4) with
      rfl | rfl | rfl | rfl | rfl <;> rfl
  · rw [periodicWord_10_apply, prependWord_apply_of_lt (by simp)]; decide
  · rw [renormSubst_ex2_evalSeq_10 hk]
    set W := [1, 0] ++ (List.replicate (k - 1) ([1, 0, 1] : List (Fin 2))).flatten
    have hpre6 : prefixList (periodicWord W) 6 = [1, 0, 1, 0, 1, 1] := by
      refine List.ext_getElem (by simp) fun s hs1 _ ↦ ?_
      have hs : s < 6 := by simpa using hs1
      rw [getElem_prefixList]
      rcases eq_or_lt_of_le hk with rfl | hk3
      · rw [show W = [1, 0, 1, 0, 1] from rfl, periodicWord_apply_of_ne_nil (by simp)]
        rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5) with
          rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      · obtain ⟨m, hm⟩ : ∃ m, k - 1 = 2 + m := ⟨k - 3, by omega⟩
        have hW : W = [1, 0, 1, 0, 1, 1, 0, 1] ++ (List.replicate m [1, 0, 1]).flatten := by
          dsimp [W]; rw [hm, List.replicate_add, List.flatten_append]; rfl
        rw [hW, periodicWord_apply_of_lt (by simp; omega),
          List.getElem_append_left (by simp; omega)]
        rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5) with
          rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    conv_rhs => rw [← prependWord_prefixList_shift (periodicWord W) 6, hpre6]
    exact (toLex_prependWord_le_iff _).mpr (toLex_zeroSeq_le _)

/-- Dual cut-point formula $n'_k = 2k + 1$ on `(flipSeq (10)^∞, flipSeq (011)^∞)` for all
$k \ge 0$. -/
theorem renormIdx_ex2_dual (k : ℕ) :
    renormIdx (flipSeq (periodicWord [1, 0])) (flipSeq (periodicWord [0, 1, 1])) k = 2 * k + 1 := by
  have hW' : (flipSeq (periodicWord [1, 0]), flipSeq (periodicWord [0, 1, 1])) ∈ admissiblePairs :=
    flipSeq_mem_admissiblePairs_iff.mpr ex2_mem_admissiblePairs
  have ha1' : flipSeq (periodicWord [1, 0]) 1 = 1 := by
    rw [flipSeq_apply, periodicWord_10_apply]; rfl
  have hsh_a' : ∀ m ≥ 1, shift m (flipSeq (periodicWord [1, 0])) ≠
      flipSeq (periodicWord [0, 1, 1]) := fun m _ h ↦ by
    rw [shift_flipSeq] at h; exact (ex2_shift_ne m).2 (flipSeq_injective h)
  induction k with
  | zero => simp
  | succ k ih =>
    refine renormIdx_succ_eq_of_match hW' ha1' hsh_a' (by rw [ih]; omega) ?_ ?_ ?_
    · rw [flipSeq_apply, periodicWord_10_apply, show (2 * (k + 1) + 1) % 2 = 1 by omega]; rfl
    · rw [ih, show 2 * (k + 1) + 1 - (2 * k + 1) = 2 by omega, flipSeq_apply,
        periodicWord_apply_of_ne_nil (by simp)]; rfl
    · intro r hr1 hr2; rw [ih] at hr1 ⊢
      rcases (by omega : r = 2 * k + 1 ∨ r = 2 * k + 2) with rfl | rfl
      · rw [Nat.sub_self, flipSeq_apply, flipSeq_apply, periodicWord_10_apply,
          periodicWord_apply_of_ne_nil (by simp), show (2 * k + 1) % 2 = 1 by omega]; rfl
      · rw [show 2 * k + 2 - (2 * k + 1) = 1 by omega, flipSeq_apply, flipSeq_apply,
          periodicWord_10_apply, periodicWord_apply_of_ne_nil (by simp),
          show (2 * k + 2) % 2 = 0 by omega]; rfl

/-- Dual optimal split formula $m'_k = 2k - 1$ on `(flipSeq (10)^∞, flipSeq (011)^∞)` for all
$k \ge 1$. -/
theorem renormSplit_ex2_dual {k : ℕ} (hk : 1 ≤ k) :
    renormSplit (flipSeq (periodicWord [1, 0])) (flipSeq (periodicWord [0, 1, 1])) k =
      2 * k - 1 := by
  set a' := flipSeq (periodicWord [1, 0]); set b' := flipSeq (periodicWord [0, 1, 1])
  have hW' : (a', b') ∈ admissiblePairs :=
    flipSeq_mem_admissiblePairs_iff.mpr ex2_mem_admissiblePairs
  have ha1' : a' 1 = 1 := by dsimp only [a']; rw [flipSeq_apply, periodicWord_10_apply]; rfl
  have hsh_a' : ∀ m ≥ 1, shift m a' ≠ b' := fun m _ h ↦ by
    dsimp only [a', b'] at h; rw [shift_flipSeq] at h
    exact (ex2_shift_ne m).2 (flipSeq_injective h)
  have ha'_eq : a' = periodicWord [0, 1] := by
    rw [show a' = flipSeq (periodicWord [1, 0]) from rfl, flipSeq_periodicWord (by simp)]; rfl
  obtain ⟨j, hjk, hmk⟩ := exists_lt_renormSplit_eq_renormIdx hW' ha1' hsh_a' hk
  rcases eq_or_lt_of_le (by omega : j ≤ k - 1) with rfl | hj_lt
  · rw [hmk, show renormIdx a' b' (k - 1) = 2 * (k - 1) + 1 from renormIdx_ex2_dual (k - 1)]; omega
  · exfalso
    set nk := renormIdx a' b' k; have hnk : nk = 2 * k + 1 := renormIdx_ex2_dual k
    set nkm1 := renormIdx a' b' (k - 1)
    have hnkm1 : nkm1 = 2 * k - 1 := by
      have h := renormIdx_ex2_dual (k - 1); change nkm1 = 2 * (k - 1) + 1 at h; omega
    have hle_min := renormSubst_rot_le_of_one hW' ha1' hsh_a' hk (by omega : nkm1 < nk)
      (apply_renormIdx_eq_one hW' ha1' hsh_a' (k - 1))
    rw [(renormSubst a' b' k).evalSeq_periodicWord (by simp),
      renormSubst_evalWord_10 hW' ha1' hsh_a' hk, hmk] at hle_min
    have hnj : renormIdx a' b' j = 2 * j + 1 := renormIdx_ex2_dual j
    have hsh_odd : ∀ r : ℕ, shift (2 * r + 1) a' = periodicWord [1, 0] := fun r ↦ by
      rw [ha'_eq, show 2 * r + 1 = r * 2 + 1 by ring, shift_add,
        show shift (r * 2) (periodicWord [0, 1]) = periodicWord [0, 1] from
          shift_mul_length_periodicWord [0, 1] r]
      exact shift_periodicWord_rot [0] [1] (by simp)
    have hlt : toLex (periodicWord (prefixList (shift nkm1 a') (nk - nkm1) ++
          prefixList a' nkm1)) <
        toLex (periodicWord (prefixList (shift (renormIdx a' b' j) a')
          (nk - renormIdx a' b' j) ++ prefixList a' (renormIdx a' b' j))) := by
      refine toLex_lt_of_prefix_eq (k := 2) (fun s hs ↦ ?_) ?_
      · rw [periodicWord_apply_of_lt (by simp; omega), periodicWord_apply_of_lt (by simp; omega),
          List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          getElem_prefixList, getElem_prefixList, hnkm1, hnj,
          show 2 * k - 1 = 2 * (k - 1) + 1 by omega, hsh_odd (k - 1), hsh_odd j]
      · rw [periodicWord_apply_of_lt (by simp; omega), periodicWord_apply_of_lt (by simp; omega),
          List.getElem_append_right (by simp; omega), List.getElem_append_left (by simp; omega),
          getElem_prefixList, getElem_prefixList,
          show 2 - (prefixList (shift nkm1 a') (nk - nkm1)).length = 0 by simp; omega,
          hnj, hsh_odd j, ha'_eq, periodicWord_apply_of_lt (by simp), periodicWord_10_apply]; decide
    exact hlt.not_ge hle_min

/-- Dual substitution words $\varphi'_k(0) = 01$ and $\varphi'_k(1) = (10)^{k-1} 1$ for
$k \ge 1$ on $((011)^\infty, (10)^\infty)$. -/
theorem dualRenormSubst_ex2_w0_w1 {k : ℕ} (hk : 1 ≤ k) :
    (flipSubst (renormSubst (flipSeq (periodicWord [1, 0]))
        (flipSeq (periodicWord [0, 1, 1])) k)).w0 = [0, 1] ∧
      (flipSubst (renormSubst (flipSeq (periodicWord [1, 0]))
        (flipSeq (periodicWord [0, 1, 1])) k)).w1 =
        (List.replicate (k - 1) [1, 0]).flatten ++ [1] := by
  set a' := flipSeq (periodicWord [1, 0]); set b' := flipSeq (periodicWord [0, 1, 1])
  have hW' : (a', b') ∈ admissiblePairs :=
    flipSeq_mem_admissiblePairs_iff.mpr ex2_mem_admissiblePairs
  have ha1' : a' 1 = 1 := by dsimp only [a']; rw [flipSeq_apply, periodicWord_10_apply]; rfl
  have hsh_a' : ∀ m ≥ 1, shift m a' ≠ b' := fun m _ h ↦ by
    dsimp only [a', b'] at h; rw [shift_flipSeq] at h
    exact (ex2_shift_ne m).2 (flipSeq_injective h)
  rw [flipSubst_w0, flipSubst_w1, renormSubst_w1 hW' ha1' hsh_a' hk,
    renormSubst_w0 hW' ha1' hsh_a' hk]
  dsimp only [a', b']
  rw [renormSplit_ex2_dual hk, renormIdx_ex2_dual, show 2 * k + 1 - (2 * k - 1) = 2 by omega]
  refine ⟨?_, ?_⟩
  · refine List.ext_getElem (by simp) fun s hs1 _ ↦ ?_
    rcases (by simp at hs1; omega : s = 0 ∨ s = 1) with rfl | rfl
    · rw [List.getElem_map, getElem_prefixList, shift_apply, add_zero, flipSeq_apply,
        flipBit_flipBit, periodicWord_10_apply, show (2 * k - 1) % 2 = 1 by omega]; rfl
    · rw [List.getElem_map, getElem_prefixList, shift_apply, show 2 * k - 1 + 1 = 2 * k by omega,
        flipSeq_apply, flipBit_flipBit, periodicWord_10_apply, show (2 * k) % 2 = 0 by omega]; rfl
  · refine List.ext_getElem (by rw [List.length_map, length_prefixList,
        replicate_10_append_1_length]; omega) fun s hs1 _ ↦ ?_
    have hs : s < 2 * (k - 1) + 1 := by simp at hs1; omega
    rw [List.getElem_map, getElem_prefixList, flipSeq_apply, flipBit_flipBit,
      periodicWord_10_apply, replicate_10_append_1_getElem (k - 1) s hs]

/-- For every $k \ge 2$, the candidate split $m' = 1$ with words $(01)^k$ and $1$ fails
admissibility: $(((01)^k 1)^\infty, (1 (01)^k)^\infty) \notin W$. -/
theorem ex2_split_one_not_mem_admissiblePairs {k : ℕ} (hk : 2 ≤ k) :
    (periodicWord ((List.replicate k [0, 1]).flatten ++ [1]),
      periodicWord ([1] ++ (List.replicate k [0, 1]).flatten)) ∉ admissiblePairs := by
  intro hW; obtain ⟨_, _, ha_mem, _⟩ := mem_admissiblePairs_iff.mp hW
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  set p := (List.replicate (m + 1) ([0, 1] : List (Fin 2))).flatten
  set u := (List.replicate (m + 2) ([0, 1] : List (Fin 2))).flatten ++ [1]
  set v := ([1] : List (Fin 2)) ++ (List.replicate (m + 2) [0, 1]).flatten
  have hu_p : u = p ++ [0, 1, 1] := by
    dsimp [u, p]; rw [show m + 2 = (m + 1) + 1 by omega, List.replicate_add, List.flatten_append]
    simp [List.append_assoc]
  have hu_rot : u = [0, 1] ++ (p ++ [1]) := by
    dsimp [u, p]; rw [List.replicate_succ, List.flatten_cons, List.append_assoc]; rfl
  have hsh2 : shift 2 (periodicWord u) = periodicWord (p ++ [1, 0, 1]) := by
    rw [hu_rot]; exact (shift_periodicWord_rot [0, 1] (p ++ [1]) (by simp)).trans
      (by rw [List.append_assoc]; rfl)
  refine ha_mem 2 ⟨?_, ?_⟩
  · rw [hsh2, hu_p]; refine toLex_lt_of_prefix_eq (k := p.length) (fun s hs ↦ ?_) ?_
    · rw [periodicWord_apply_of_lt (by simp; omega), periodicWord_apply_of_lt (by simp; omega),
        List.getElem_append_left hs, List.getElem_append_left hs]
    · rw [periodicWord_apply_of_lt (by simp), periodicWord_apply_of_lt (by simp),
        List.getElem_append_right le_rfl, List.getElem_append_right le_rfl]; simp
  · rw [hsh2]; refine toLex_lt_of_zero_one ?_ ?_
    · have hp0 : p = 0 :: 1 :: (List.replicate m [0, 1]).flatten := by
        dsimp [p]; rw [List.replicate_succ, List.flatten_cons]; rfl
      rw [hp0, List.cons_append, periodicWord_apply_of_lt (by simp)]; rfl
    · dsimp [v]; rw [periodicWord_apply_of_lt (by simp)]; rfl

private theorem append_01_replicate_10_1 (m : ℕ) :
    [0, 1] ++ ((List.replicate m ([1, 0] : List (Fin 2))).flatten ++ [1]) =
      [0, 1, 1] ++ (List.replicate m [0, 1]).flatten := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ', List.flatten_append, List.flatten_singleton, List.replicate_succ',
      List.flatten_append, List.flatten_singleton]
    have h1 : [0, 1] ++ ((List.replicate m ([1, 0] : List (Fin 2))).flatten ++ [1, 0] ++ [1]) =
        ([0, 1] ++ ((List.replicate m [1, 0]).flatten ++ [1])) ++ [0, 1] := by
      simp [List.append_assoc]
    rw [h1, ih, List.append_assoc]

/-- For every $k \ge 2$, the dual sequence $\varphi'_k((01)^\infty) = (011(01)^{k-1})^\infty$ is
uniformly bounded away from the left of $(011)^\infty$ by $0110101^\infty$. -/
theorem dualRenormSubst_ex2_evalSeq_01_bounded_away {k : ℕ} (hk : 2 ≤ k) :
    let φ' := flipSubst (renormSubst (flipSeq (periodicWord [1, 0]))
      (flipSeq (periodicWord [0, 1, 1])) k)
    φ'.evalSeq (periodicWord [0, 1]) =
        periodicWord ([0, 1, 1] ++ (List.replicate (k - 1) [0, 1]).flatten) ∧
      toLex (φ'.evalSeq (periodicWord [0, 1])) ≤
        toLex (prependWord [0, 1, 1, 0, 1, 0] oneSeq) ∧
      toLex (prependWord [0, 1, 1, 0, 1, 0] oneSeq) < toLex (periodicWord [0, 1, 1]) := by
  intro φ'; obtain ⟨hw0, hw1⟩ := dualRenormSubst_ex2_w0_w1 (by omega : 1 ≤ k)
  have hev : φ'.evalSeq (periodicWord [0, 1]) =
      periodicWord ([0, 1, 1] ++ (List.replicate (k - 1) [0, 1]).flatten) := by
    rw [φ'.evalSeq_periodicWord (by simp), BinSubst.evalWord_cons, BinSubst.evalWord_cons,
      BinSubst.evalWord_nil, List.append_nil, BinSubst.word_zero, BinSubst.word_one, hw0, hw1,
      append_01_replicate_10_1]
  refine ⟨hev, ?_, ?_⟩
  · rw [hev]; set U := [0, 1, 1] ++ (List.replicate (k - 1) ([0, 1] : List (Fin 2))).flatten
    have hpre6 : prefixList (periodicWord U) 6 = [0, 1, 1, 0, 1, 0] := by
      refine List.ext_getElem (by simp) fun s hs1 _ ↦ ?_
      have hs : s < 6 := by simpa using hs1
      rw [getElem_prefixList]
      rcases eq_or_lt_of_le hk with rfl | hk3
      · dsimp [U]
        rw [periodicWord_apply_of_ne_nil (by simp)]
        rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5) with
          rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      · obtain ⟨m, hm⟩ : ∃ m, k - 1 = 2 + m := ⟨k - 3, by omega⟩
        have hU : U = [0, 1, 1, 0, 1, 0, 1] ++ (List.replicate m [0, 1]).flatten := by
          dsimp [U]; rw [hm, List.replicate_add, List.flatten_append]; rfl
        rw [hU, periodicWord_apply_of_lt (by simp; omega),
          List.getElem_append_left (by simp; omega)]
        rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5) with
          rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    conv_lhs => rw [← prependWord_prefixList_shift (periodicWord U) 6, hpre6]
    exact (toLex_prependWord_le_iff _).mpr (le_toLex_oneSeq _)
  · refine toLex_lt_of_prefix_eq (k := 5) (fun s hs ↦ ?_) ?_
    · rw [prependWord_apply_of_lt (by simp; omega), periodicWord_apply_of_ne_nil (by simp)]
      rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4) with
        rfl | rfl | rfl | rfl | rfl <;> rfl
    · rw [prependWord_apply_of_lt (by simp), periodicWord_apply_of_ne_nil (by simp)]; decide

/-- Formula $\varphi'_k((10)^\infty) = ((10)^k 1)^\infty$ for all $k \ge 1$ on
$((011)^\infty, (10)^\infty)$. -/
theorem dualRenormSubst_ex2_evalSeq_10 {k : ℕ} (hk : 1 ≤ k) :
    (flipSubst (renormSubst (flipSeq (periodicWord [1, 0]))
      (flipSeq (periodicWord [0, 1, 1])) k)).evalSeq (periodicWord [1, 0]) =
      periodicWord ((List.replicate k [1, 0]).flatten ++ [1]) := by
  obtain ⟨hw0, hw1⟩ := dualRenormSubst_ex2_w0_w1 hk
  rw [(flipSubst _).evalSeq_periodicWord (by simp), BinSubst.evalWord_cons, BinSubst.evalWord_cons,
    BinSubst.evalWord_nil, List.append_nil, BinSubst.word_one, BinSubst.word_zero, hw1, hw0]
  congr 1
  conv_rhs => rw [show k = (k - 1) + 1 by omega, List.replicate_succ', List.flatten_append,
    List.flatten_singleton]
  simp [List.append_assoc]

/-- Cross-admissibility $(((011)^{k-1} 01)^\infty, ((10)^k 1)^\infty) \in W$ for all $k \ge 2$. -/
theorem ex2_cross_mem_admissiblePairs {k : ℕ} (hk : 2 ≤ k) :
    (periodicWord ((List.replicate (k - 1) [0, 1, 1]).flatten ++ [0, 1]),
      periodicWord ((List.replicate k [1, 0]).flatten ++ [1])) ∈ admissiblePairs := by
  set φ := renormSubst (periodicWord [0, 1, 1]) (periodicWord [1, 0]) k
  set ψ := renormSubst (flipSeq (periodicWord [1, 0])) (flipSeq (periodicWord [0, 1, 1])) k
  set φ' := flipSubst ψ
  have hW2 : (φ.evalSeq (periodicWord [0, 1]), φ.evalSeq (periodicWord [1, 0])) ∈
      admissiblePairs :=
    renormSubst_mem_admissiblePairs ex2_mem_admissiblePairs rfl (fun m _ ↦ (ex2_shift_ne m).1)
      (by omega)
  have hW1 : (φ'.evalSeq (periodicWord [0, 1]), φ'.evalSeq (periodicWord [1, 0])) ∈
      admissiblePairs := by
    have hψW := renormSubst_mem_admissiblePairs
      (flipSeq_mem_admissiblePairs_iff.mpr ex2_mem_admissiblePairs)
      (by rw [flipSeq_apply, periodicWord_10_apply]; rfl)
      (fun m _ h ↦ by rw [shift_flipSeq] at h; exact (ex2_shift_ne m).2 (flipSeq_injective h))
      (by omega : 1 ≤ k)
    have hf01 : flipSeq (periodicWord [0, 1]) = periodicWord [1, 0] := by
      rw [flipSeq_periodicWord (by simp)]; rfl
    have hf10 : flipSeq (periodicWord [1, 0]) = periodicWord [0, 1] := by
      rw [flipSeq_periodicWord (by simp)]; rfl
    rw [show φ' = flipSubst ψ from rfl, evalSeq_flipSubst, evalSeq_flipSubst, hf01, hf10]
    exact flipSeq_mem_admissiblePairs_iff.mpr hψW
  rw [← renormSubst_ex2_evalSeq_01 hk, ← dualRenormSubst_ex2_evalSeq_10 (by omega)]
  refine cross_admissiblePairs_of_le hW1 hW2 ?_ ?_
  · rcases eq_or_lt_of_le hk with rfl | hk3
    · rw [(dualRenormSubst_ex2_evalSeq_01_bounded_away le_rfl).1, renormSubst_ex2_evalSeq_01 le_rfl]
      exact le_rfl
    · refine (dualRenormSubst_ex2_evalSeq_01_bounded_away hk).2.1.trans ?_
      rw [renormSubst_ex2_evalSeq_01 hk]
      obtain ⟨m, hm⟩ : ∃ m, k - 1 = 2 + m := ⟨k - 3, by omega⟩
      rw [show (List.replicate (k - 1) ([0, 1, 1] : List (Fin 2))).flatten ++ [0, 1] =
        [0, 1, 1, 0, 1, 1] ++ ((List.replicate m [0, 1, 1]).flatten ++ [0, 1]) by
        rw [hm, List.replicate_add, List.flatten_append, List.append_assoc]; rfl]
      refine (toLex_lt_of_prefix_eq (k := 5) (fun s hs ↦ ?_) ?_).le
      · rw [prependWord_apply_of_lt (by simp; omega), periodicWord_apply_of_lt (by simp; omega),
          List.getElem_append_left (by simp; omega)]
        rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4) with
          rfl | rfl | rfl | rfl | rfl <;> rfl
      · rw [prependWord_apply_of_lt (by simp), periodicWord_apply_of_lt (by simp),
          List.getElem_append_left (by simp)]; decide
  · rcases eq_or_lt_of_le hk with rfl | hk3
    · rw [dualRenormSubst_ex2_evalSeq_10 (by omega : 1 ≤ 2), renormSubst_ex2_evalSeq_10 le_rfl]
      exact le_rfl
    · refine le_trans ?_ (renormSubst_ex2_10_bounded_away hk).2
      rw [dualRenormSubst_ex2_evalSeq_10 (by omega)]
      refine (toLex_lt_of_prefix_eq (k := 5) (fun s hs ↦ ?_) ?_).le
      · rw [periodicWord_apply_of_lt (by rw [replicate_10_append_1_length]; omega),
          replicate_10_append_1_getElem k s (by omega), prependWord_apply_of_lt (by simp; omega)]
        rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4) with
          rfl | rfl | rfl | rfl | rfl <;> rfl
      · rw [periodicWord_apply_of_lt (by rw [replicate_10_append_1_length]; omega),
          replicate_10_append_1_getElem k 5 (by omega), prependWord_apply_of_lt (by simp)]; decide

/-- Strict lexicographic increase and upper bound for $(((011)^{k-1} 01)^\infty)_{k \ge 2}$ toward
$(011)^\infty$. -/
theorem strictMono_ex2_left {k₁ k₂ : ℕ} (hk₁ : 2 ≤ k₁) (hlt : k₁ < k₂) :
    toLex (periodicWord ((List.replicate (k₁ - 1) [0, 1, 1]).flatten ++ [0, 1])) <
      toLex (periodicWord ((List.replicate (k₂ - 1) [0, 1, 1]).flatten ++ [0, 1])) ∧
      toLex (periodicWord ((List.replicate (k₁ - 1) [0, 1, 1]).flatten ++ [0, 1])) <
        toLex (periodicWord [0, 1, 1]) := by
  rw [← renormSubst_ex2_evalSeq_01 hk₁, ← renormSubst_ex2_evalSeq_01 (by omega)]
  exact ⟨strictMono_renormSubst_periodicWord_01 ex2_mem_admissiblePairs rfl
      (fun m _ ↦ (ex2_shift_ne m).1) (by omega) hlt,
    toLex_renormSubst_periodicWord_01_lt ex2_mem_admissiblePairs rfl
      (fun m _ ↦ (ex2_shift_ne m).1) (by omega)⟩

/-- Convergence $(((011)^{k-1} 01)^\infty) \to (011)^\infty$ as $k \to \infty$. -/
theorem tendsto_ex2_left :
    Tendsto (fun k ↦ periodicWord ((List.replicate (k - 1) [0, 1, 1]).flatten ++ [0, 1]))
      atTop (𝓝 (periodicWord [0, 1, 1])) := by
  refine (tendsto_renormSubst_periodicWord_01 ex2_mem_admissiblePairs rfl
    (fun m _ ↦ (ex2_shift_ne m).1)).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with k hk; exact renormSubst_ex2_evalSeq_01 hk

/-- Strict lexicographic decrease and lower bound for $(((10)^k 1)^\infty)_{k \ge 1}$ toward
$(10)^\infty$. -/
theorem strictAnti_ex2_right {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hlt : k₁ < k₂) :
    toLex (periodicWord ((List.replicate k₂ [1, 0]).flatten ++ [1])) <
      toLex (periodicWord ((List.replicate k₁ [1, 0]).flatten ++ [1])) ∧
      toLex (periodicWord [1, 0]) <
        toLex (periodicWord ((List.replicate k₁ [1, 0]).flatten ++ [1])) := by
  have h0 : ((List.replicate k₁ ([1, 0] : List (Fin 2))).flatten ++ [1])[0]'(by
      rw [replicate_10_append_1_length]; omega) = 1 := by
    simpa using replicate_10_append_1_getElem k₁ 0 (by omega)
  have hne : (List.replicate k₁ ([1, 0] : List (Fin 2))).flatten ++ [1] ≠ [] :=
    List.ne_nil_of_length_pos (by rw [replicate_10_append_1_length]; omega)
  have hget : ((List.replicate k₁ ([1, 0] : List (Fin 2))).flatten ++ [1])[
      (2 * k₁ + 1) % ((List.replicate k₁ ([1, 0] : List (Fin 2))).flatten ++ [1]).length]'(
        Nat.mod_lt _ (by rw [replicate_10_append_1_length]; omega)) = 1 := by
    refine Eq.trans ?_ h0; congr 1; rw [replicate_10_append_1_length, Nat.mod_self]
  refine ⟨toLex_lt_of_prefix_eq (k := 2 * k₁ + 1) (fun s hs ↦ ?_) ?_,
    toLex_lt_of_prefix_eq (k := 2 * k₁ + 1) (fun s hs ↦ ?_) ?_⟩
  · rw [periodicWord_apply_of_lt (by rw [replicate_10_append_1_length]; omega),
      periodicWord_apply_of_lt (by rw [replicate_10_append_1_length]; omega),
      replicate_10_append_1_getElem k₂ s (by omega), replicate_10_append_1_getElem k₁ s hs]
  · rw [periodicWord_apply_of_lt (by rw [replicate_10_append_1_length]; omega),
      replicate_10_append_1_getElem k₂ (2 * k₁ + 1) (by omega),
      periodicWord_apply_of_ne_nil hne, hget, show (2 * k₁ + 1) % 2 = 1 by omega]; decide
  · rw [periodicWord_10_apply,
      periodicWord_apply_of_lt (by rw [replicate_10_append_1_length]; exact hs),
      replicate_10_append_1_getElem k₁ s hs]
  · rw [periodicWord_10_apply, periodicWord_apply_of_ne_nil hne, hget,
      show (2 * k₁ + 1) % 2 = 1 by omega]; decide

/-- Convergence $(((10)^k 1)^\infty) \to (10)^\infty$ as $k \to \infty$. -/
theorem tendsto_ex2_right :
    Tendsto (fun k ↦ periodicWord ((List.replicate k [1, 0]).flatten ++ [1]))
      atTop (𝓝 (periodicWord [1, 0])) := by
  rw [tendsto_pi_nhds]; intro r; refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (r + 1)] with k hk
  rw [periodicWord_10_apply, periodicWord_apply_of_lt (by rw [replicate_10_append_1_length]; omega),
    replicate_10_append_1_getElem k r (by omega)]

/-- Continuity of `holeDim q₀ q₁` at $((011)^\infty, (10)^\infty)$ deduced via outer
cross-approximation in `admissiblePairs`. -/
theorem continuousWithinAt_holeDim_ex2 {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁) :
    ContinuousWithinAt (fun ab : (ℕ → Fin 2) × (ℕ → Fin 2) ↦ holeDim q₀ q₁ ab.1 ab.2)
      {ab | ab.1 0 = 0 ∧ ab.2 0 = 1} (periodicWord [0, 1, 1], periodicWord [1, 0]) := by
  refine continuousWithinAt_holeDim_of_admissible_outer hq₀ hq₁ ex2_mem_admissiblePairs
    fun U hU ↦ ?_
  rcases mem_nhds_prod_iff.mp hU with ⟨Ua, hUa, Ub, hUb, hsub⟩
  obtain ⟨k, ⟨hkA, hkB⟩, hk2⟩ :=
    (((tendsto_ex2_left.eventually hUa).and
      (tendsto_ex2_right.eventually hUb)).and (Filter.eventually_ge_atTop 2)).exists
  exact ⟨(periodicWord ((List.replicate (k - 1) [0, 1, 1]).flatten ++ [0, 1]),
      periodicWord ((List.replicate k [1, 0]).flatten ++ [1])),
    ⟨hsub ⟨hkA, hkB⟩, ex2_cross_mem_admissiblePairs hk2⟩,
    (strictMono_ex2_left hk2 (Nat.lt_succ_self k)).2,
    (strictAnti_ex2_right (by omega) (Nat.lt_succ_self k)).2⟩


end Papers.arxiv_2509_04227
