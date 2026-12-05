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

public import Papers.arxiv_2509_04227.HoleSubshift

/-!
# Periodic Reductions, Neighborhood Stability, and Substitution Decompositions for Hole Subshifts

This module establishes the deeper symbolic-dynamical decomposition and stability theory for
binary open-hole subshifts $\Omega_{\mathbf{a},\mathbf{b}}$, building on
`Papers/arxiv_2509_04227/HoleSubshift.lean` and corresponding to Sections 1--3 of Lu, Steiner,
and Zou, *Hausdorff dimension of double base expansions and binary shifts with a hole*.

## Main declarations

* `holeLang_decomp_left`, `holeLang_decomp_right`:
  unique prefix-suffix decomposition of words in $L_{\mathbf{a},\mathbf{b},n}$ via
  $Q_{\mathbf{a},\mathbf{b},k}$ and prefixes of $\mathbf{a}$ or $\mathbf{b}$.
* `holeShift_eq_periodicWord_left`,
  `holeShift_eq_periodicWord_right`,
  `leftExt_eq_or_periodicWord`,
  `rightExt_eq_or_periodicWord`: periodic reduction of open-hole endpoints
  and characterization of the extrema $\ell(\mathbf{a},\mathbf{b}), r(\mathbf{a},\mathbf{b})$.
* `eventually_holeShift_eq_leftExt`,
  `eventually_holeShift_eq_rightExt`,
  `eventually_holeShift_eq_of_notMem`: open-neighborhood stability of
  $\Omega_{\mathbf{a},\mathbf{b}}$ outside the admissible endpoint locus $W$.
* `range_evalSeq_inter_holeShift_subset`,
  `holeShift_evalSeq_zeroSeq_oneSeq_subset`,
  `holeShift_evalSeq_sdiff_subset`: decomposition of
  $\Omega_{\varphi(\mathbf{a}),\varphi(\mathbf{b})} \setminus
  \Omega_{\varphi(0^\infty),\varphi(1^\infty)}$ via binary order-preserving substitutions.
* `holeShift_periodicWord_subset_prependWord_left`,
  `holeShift_prependWord_sdiff_periodicWord_subset_left`,
  `holeShift_periodicWord_subset_prependWord_right`,
  `holeShift_prependWord_sdiff_periodicWord_subset_right`,
  `holeShift_append_chain`, `exists_prefix_holeShift_chain`:
  one-sided prefix decompositions and four-fold periodic inclusion chains.

## Source correspondence

* `uniquehd.tex`:
  - , , , :
    `holeLang_decomp_left`, `holeLang_decomp_right`.
  - , , , , :
    `holeShift_eq_periodicWord_left`, `holeShift_eq_periodicWord_right`,
    `leftExt_eq_or_periodicWord`, `rightExt_eq_or_periodicWord`,
    `eventually_holeShift_eq_leftExt`, `eventually_holeShift_eq_rightExt`,
    `eventually_holeShift_eq_of_notMem`.
  - , : `range_evalSeq_inter_holeShift_subset`,
    `holeShift_evalSeq_zeroSeq_oneSeq_subset`, `holeShift_evalSeq_sdiff_subset`,
    `holeShift_periodicWord_subset_prependWord_left`,
    `holeShift_prependWord_sdiff_periodicWord_subset_left`,
    `holeShift_periodicWord_subset_prependWord_right`,
    `holeShift_prependWord_sdiff_periodicWord_subset_right`.
  - , , :
    `holeShift_append_chain`, `exists_prefix_holeShift_chain`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function PiNat Set SymbolicDynamics.FullShift
open scoped Topology

namespace Papers.arxiv_2509_04227

private theorem fin2_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private theorem fin2_le_one (i : Fin 2) : i ≤ 1 := by
  fin_cases i <;> decide

private theorem fin2_zero_le (i : Fin 2) : 0 ≤ i := by
  fin_cases i <;> decide

private theorem toLex_lt_toLex_iff {x y : ℕ → Fin 2} :
    toLex x < toLex y ↔ ∃ k : ℕ, (∀ j < k, x j = y j) ∧ x k < y k :=
  Iff.rfl

private theorem not_toLex_lt_iff {x y : ℕ → Fin 2} : ¬ toLex x < toLex y ↔ toLex y ≤ toLex x :=
  not_lt

/-! ### 1. Unique prefix-suffix decomposition of admissible words -/

private theorem exists_suffix_eq_prefix_of_ne_one {a b : ℕ → Fin 2} (ha0 : a 0 = 0) (hb0 : b 0 = 1)
    {n : ℕ} {w : Fin n → Fin 2} (hw : w ∈ holeLang a b n) (hne1 : w ≠ fun _ ↦ 1) :
    ∃ k, ∃ _ : k < n, ∀ j : Fin (n - k), w ⟨k + j.1, by omega⟩ = a j.1 := by
  obtain ⟨x, hx_mem, hxw⟩ := hw
  have hwx : ∀ i : Fin n, x i.1 = w i := congrFun hxw
  have hex_zero : ∃ i : Fin n, w i = 0 := by
    by_contra! hall
    exact hne1 (funext fun i ↦ (fin2_eq_zero_or_one (w i)).resolve_left (hall i))
  classical
  let S0 : Finset (Fin n) := Finset.univ.filter fun i ↦ w i = 0
  have hS0 : S0.Nonempty := by
    rcases hex_zero with ⟨i₀, hi₀⟩
    exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
  obtain ⟨m, hm_mem, hm_max⟩ : ∃ m : Fin n, m ∈ S0 ∧ ∀ t ∈ S0, t ≤ m :=
    ⟨S0.max' hS0, Finset.max'_mem S0 hS0, fun t ht ↦ Finset.le_max' S0 t ht⟩
  have hwm : w m = 0 := (Finset.mem_filter.mp hm_mem).2
  have hm_gt : ∀ t : Fin n, m < t → w t = 1 := fun t hmt ↦ by
    rcases fin2_eq_zero_or_one (w t) with ht0 | ht1
    · exact absurd (hm_max t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht0⟩)) hmt.not_ge
    · exact ht1
  have hsh_le : toLex (shift m.1 x) ≤ toLex a :=
    ((mem_holeShift_iff_of_zero_one ha0 hb0).mp hx_mem).1 m.1 ((hwx m).trans hwm)
  refine ⟨m.1, m.2, fun ⟨j, hj⟩ ↦ ?_⟩
  suffices ∀ t (ht : t < n - m.1), w ⟨m.1 + t, by omega⟩ = a t from this j hj
  intro t
  induction t using Nat.strong_induction_on with
  | ind t iht =>
    intro ht
    rcases eq_or_ne t 0 with rfl | ht0
    · simpa [ha0] using hwm
    · have hwt1 : w ⟨m.1 + t, by omega⟩ = 1 := hm_gt ⟨m.1 + t, by omega⟩ (by
        change m.1 < m.1 + t; omega)
      have hpre_eq : ∀ s < t, shift m.1 x s = a s := fun s hs ↦ by
        rw [shift_apply, hwx ⟨m.1 + s, by omega⟩]
        exact iht s hs (hs.trans ht)
      have h1_le : (1 : Fin 2) ≤ a t := by
        have := Pi.apply_le_of_toLex hsh_le hpre_eq
        rwa [shift_apply, hwx ⟨m.1 + t, by omega⟩, hwt1] at this
      exact hwt1.trans (le_antisymm (fin2_le_one (a t)) h1_le).symm

private theorem prependWord_mem_holeShift_of_min_suffix {a b x : ℕ → Fin 2}
    (hW : (a, b) ∈ admissiblePairs) (hx_mem : x ∈ holeShift a b) {n k : ℕ} (hkn : k < n)
    {w : Fin n → Fin 2} (hwx : ∀ i : Fin n, x i.1 = w i)
    (hk_suf : ∀ j : Fin (n - k), w ⟨k + j.1, by omega⟩ = a j.1)
    (hk_min : ∀ j < k, ¬ ∃ _ : j < n, ∀ s : Fin (n - j), w ⟨j + s.1, by omega⟩ = a s.1)
    {z : ℕ → Fin 2} (hz : z ∈ holeShift a b) (haz : toLex a ≤ toLex z) (hzb : toLex z ≤ toLex b) :
    prependWord (List.ofFn fun i : Fin k ↦ w ⟨i.1, i.2.trans hkn⟩) z ∈ holeShift a b := by
  rw [mem_admissiblePairs_iff] at hW
  rcases hW with ⟨ha0, hb0, ha_mem, hb_mem⟩
  let wk : Fin k → Fin 2 := fun i ↦ w ⟨i.1, i.2.trans hkn⟩
  have hwk_get : ∀ t (ht : t < k), (List.ofFn wk)[t]'(by simp [ht]) = x t := fun t ht ↦ by
    rw [List.getElem_ofFn]; exact (hwx ⟨t, ht.trans hkn⟩).symm
  rw [mem_holeShift_iff_of_zero_one ha0 hb0]
  refine ⟨fun j hj0 ↦ ?_, fun j hj1 ↦ ?_⟩
  · rcases le_or_gt k j with hkj | hjk
    · have hkj' : (List.ofFn wk).length ≤ j := by simpa using hkj
      rw [shift_prependWord_of_le hkj']
      rw [prependWord_apply_of_le hkj'] at hj0
      exact ((mem_holeShift_iff_of_zero_one ha0 hb0).mp hz).1 (j - (List.ofFn wk).length) hj0
    · have hjk' : j < (List.ofFn wk).length := by simpa using hjk
      rw [prependWord_apply_of_lt hjk', hwk_get j hjk] at hj0
      rw [shift_prependWord_of_lt hjk']
      suffices toLex (prependWord ((List.ofFn wk).drop j) b) ≤ toLex a from
        (toLex_prependWord_le_iff _ |>.mpr hzb).trans this
      have hshj_le : toLex (shift j x) ≤ toLex a :=
        ((mem_holeShift_iff_of_zero_one ha0 hb0).mp hx_mem).1 j hj0
      have hdrop_len : ((List.ofFn wk).drop j).length = k - j := by simp
      have hdrop_get : ∀ t (ht : t < k - j),
          ((List.ofFn wk).drop j)[t]'(by rw [hdrop_len]; exact ht) = shift j x t := fun t ht ↦ by
        rw [List.getElem_drop, hwk_get (j + t) (by omega), shift_apply]
      by_cases hpre_a : ∀ t < k - j, shift j x t = a t
      · have hdrop_eq : (List.ofFn wk).drop j = prefixList a (k - j) :=
          List.ext_getElem (by simp) fun t ht1 _ ↦ by
            rw [hdrop_get t (by simpa using ht1), getElem_prefixList]
            exact hpre_a t (by simpa using ht1)
        have hakj_one : a (k - j) = 1 := by
          rcases fin2_eq_zero_or_one (a (k - j)) with hak0 | hak1
          · exfalso
            have hsha_le : toLex (shift (k - j) a) ≤ toLex a :=
              ((mem_holeShift_iff_of_zero_one ha0 hb0).mp ha_mem).1 (k - j) hak0
            have hshk_le : toLex (shift k x) ≤ toLex (shift (k - j) a) := by
              have h1 : shift j x = prependWord (prefixList a (k - j)) (shift k x) := by
                conv_lhs => rw [← prependWord_prefixList_shift (shift j x) (k - j)]
                have hp : prefixList (shift j x) (k - j) = prefixList a (k - j) :=
                  List.ext_getElem (by simp) fun t ht1 _ ↦ by
                    simp only [getElem_prefixList]; exact hpre_a t (by simpa using ht1)
                have hs : shift (k - j) (shift j x) = shift k x := by
                  rw [← shift_add, Nat.add_sub_of_le hjk.le]
                rw [hp, hs]
              have h2 := prependWord_prefixList_shift a (k - j)
              conv_rhs at hshj_le => rw [← h2]
              rw [h1, toLex_prependWord_le_iff] at hshj_le
              exact hshj_le
            have hxka : ∀ t < n - k, shift k x t = a t := fun t ht ↦ by
              rw [shift_apply, hwx ⟨k + t, by omega⟩]; exact hk_suf ⟨t, ht⟩
            have hmid := prefix_eq_of_toLex_le_of_prefix_eq hshk_le hsha_le hxka
            refine hk_min j hjk ⟨hjk.trans hkn, fun ⟨t, ht⟩ ↦ ?_⟩
            rcases lt_or_ge t (k - j) with htk | htk
            · rw [← hwx ⟨j + t, by omega⟩]; exact hpre_a t htk
            · have htk' : t - (k - j) < n - k := by omega
              have h1 := hmid (t - (k - j)) htk'
              rw [shift_apply, Nat.add_sub_of_le htk] at h1
              have h2 := hk_suf ⟨t - (k - j), htk'⟩
              have hidx : (⟨k + (t - (k - j)), by omega⟩ : Fin n) = ⟨j + t, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hidx] at h2
              exact h2.trans ((hxka _ htk').symm.trans h1.symm)
          · exact hak1
        have hb_le_sha : toLex b ≤ toLex (shift (k - j) a) :=
          ((mem_holeShift_iff_of_zero_one ha0 hb0).mp ha_mem).2 (k - j) hakj_one
        conv_rhs => rw [← prependWord_prefixList_shift a (k - j)]
        rw [hdrop_eq, toLex_prependWord_le_iff]
        exact hb_le_sha
      · push Not at hpre_a
        let t₀ := Nat.find hpre_a
        have ht₀ : t₀ < k - j ∧ shift j x t₀ ≠ a t₀ := Nat.find_spec hpre_a
        have ht₀_pre : ∀ s < t₀, shift j x s = a s := fun s hs ↦ by
          by_contra hne; exact Nat.find_min hpre_a hs ⟨hs.trans ht₀.1, hne⟩
        have ht₀_lt : shift j x t₀ < a t₀ :=
          lt_of_le_of_ne (Pi.apply_le_of_toLex hshj_le ht₀_pre) ht₀.2
        refine (toLex_lt_of_prefix_eq (k := t₀) (fun s hs ↦ ?_) ?_).le
        · rw [prependWord_apply_of_lt (by rw [hdrop_len]; omega), hdrop_get s (hs.trans ht₀.1)]
          exact ht₀_pre s hs
        · rw [prependWord_apply_of_lt (by rw [hdrop_len]; omega), hdrop_get t₀ ht₀.1]
          exact ht₀_lt
  · rcases le_or_gt k j with hkj | hjk
    · have hkj' : (List.ofFn wk).length ≤ j := by simpa using hkj
      rw [shift_prependWord_of_le hkj']
      rw [prependWord_apply_of_le hkj'] at hj1
      exact ((mem_holeShift_iff_of_zero_one ha0 hb0).mp hz).2 (j - (List.ofFn wk).length) hj1
    · have hjk' : j < (List.ofFn wk).length := by simpa using hjk
      rw [prependWord_apply_of_lt hjk', hwk_get j hjk] at hj1
      rw [shift_prependWord_of_lt hjk']
      suffices toLex b ≤ toLex (prependWord ((List.ofFn wk).drop j) a) from
        this.trans (toLex_prependWord_le_iff _ |>.mpr haz)
      have hb_le_shj : toLex b ≤ toLex (shift j x) :=
        ((mem_holeShift_iff_of_zero_one ha0 hb0).mp hx_mem).2 j hj1
      have hdrop_len : ((List.ofFn wk).drop j).length = k - j := by simp
      have hdrop_get : ∀ t (ht : t < k - j),
          ((List.ofFn wk).drop j)[t]'(by rw [hdrop_len]; exact ht) = shift j x t := fun t ht ↦ by
        rw [List.getElem_drop, hwk_get (j + t) (by omega), shift_apply]
      by_cases hpre_b : ∀ t < k - j, b t = shift j x t
      · have hdrop_eq : (List.ofFn wk).drop j = prefixList b (k - j) :=
          List.ext_getElem (by simp) fun t ht1 _ ↦ by
            rw [hdrop_get t (by simpa using ht1), getElem_prefixList]
            exact (hpre_b t (by simpa using ht1)).symm
        have hbkj_zero : b (k - j) = 0 := by
          have hle0 : b (k - j) ≤ shift j x (k - j) := Pi.apply_le_of_toLex hb_le_shj hpre_b
          have hxk0 : shift j x (k - j) = 0 := by
            rw [shift_apply, Nat.add_sub_of_le hjk.le, hwx ⟨k, hkn⟩]
            simpa [ha0] using hk_suf ⟨0, by omega⟩
          exact le_antisymm (hxk0 ▸ hle0) (fin2_zero_le _)
        have hshb_le : toLex (shift (k - j) b) ≤ toLex a :=
          ((mem_holeShift_iff_of_zero_one ha0 hb0).mp hb_mem).1 (k - j) hbkj_zero
        conv_lhs => rw [← prependWord_prefixList_shift b (k - j)]
        rw [hdrop_eq, toLex_prependWord_le_iff]
        exact hshb_le
      · push Not at hpre_b
        let t₀ := Nat.find hpre_b
        have ht₀ : t₀ < k - j ∧ b t₀ ≠ shift j x t₀ := Nat.find_spec hpre_b
        have ht₀_pre : ∀ s < t₀, b s = shift j x s := fun s hs ↦ by
          by_contra hne; exact Nat.find_min hpre_b hs ⟨hs.trans ht₀.1, hne⟩
        have ht₀_lt : b t₀ < shift j x t₀ :=
          lt_of_le_of_ne (Pi.apply_le_of_toLex hb_le_shj ht₀_pre) ht₀.2
        refine (toLex_lt_of_prefix_eq (k := t₀) (fun s hs ↦ ?_) ?_).le
        · rw [prependWord_apply_of_lt (by rw [hdrop_len]; omega), hdrop_get s (hs.trans ht₀.1)]
          exact ht₀_pre s hs
        · rw [prependWord_apply_of_lt (by rw [hdrop_len]; omega), hdrop_get t₀ ht₀.1]
          exact ht₀_lt

/-- **Unique prefix-suffix decomposition (left endpoint)**: for $(\mathbf{a},\mathbf{b}) \in W$
and any word $w \in L_{\mathbf{a},\mathbf{b},n} \setminus \{1^n\}$, there is a unique index
$k < n$ splitting $w$ into a prefix in $Q_{\mathbf{a},\mathbf{b},k}$ followed by the
length-$(n - k)$ prefix of $\mathbf{a}$. -/
theorem holeLang_decomp_left {a b : ℕ → Fin 2} (hW : (a, b) ∈ admissiblePairs) {n : ℕ}
    {w : Fin n → Fin 2} (hw : w ∈ holeLang a b n) (hne1 : w ≠ fun _ ↦ 1) :
    ∃! k : {k : ℕ // k < n},
      (fun i : Fin k.1 ↦ w ⟨i.1, i.2.trans k.2⟩) ∈ holeDecompSet a b k.1 ∧
        ∀ j : Fin (n - k.1), w ⟨k.1 + j.1, by omega⟩ = a j.1 := by
  have hW' := hW
  rw [mem_admissiblePairs_iff] at hW
  rcases hW with ⟨ha0, hb0, ha_mem, hb_mem⟩
  have hab_lt : toLex a < toLex b := toLex_lt_of_zero_one ha0 hb0
  obtain ⟨x, hx_mem, hxw⟩ := hw
  have hwx : ∀ i : Fin n, x i.1 = w i := congrFun hxw
  have hex_P := exists_suffix_eq_prefix_of_ne_one ha0 hb0 ⟨x, hx_mem, hxw⟩ hne1
  classical
  let k := Nat.find hex_P
  obtain ⟨hkn, hk_suf⟩ := Nat.find_spec hex_P
  have hk_min : ∀ j < k, ¬ ∃ _ : j < n, ∀ s : Fin (n - j), w ⟨j + s.1, by omega⟩ = a s.1 :=
    fun j hj ↦ Nat.find_min hex_P hj
  have hwk_Q : (fun i : Fin k ↦ w ⟨i.1, i.2.trans hkn⟩) ∈ holeDecompSet a b k :=
    ⟨⟨x, hx_mem, funext fun i ↦ hwx ⟨i.1, i.2.trans hkn⟩⟩,
      prependWord_mem_holeShift_of_min_suffix hW' hx_mem hkn hwx hk_suf hk_min ha_mem le_rfl
        hab_lt.le,
      prependWord_mem_holeShift_of_min_suffix hW' hx_mem hkn hwx hk_suf hk_min hb_mem hab_lt.le
        le_rfl⟩
  refine ⟨⟨k, hkn⟩, ⟨hwk_Q, hk_suf⟩, ?_⟩
  rintro ⟨j, hjn⟩ ⟨hwj_Q, hj_suf⟩
  apply Subtype.ext
  dsimp only at hj_suf ⊢
  rcases lt_trichotomy j k with hjk | rfl | hkj
  · exact (hk_min j hjk ⟨hjn, hj_suf⟩).elim
  · rfl
  · exfalso
    let wj : Fin j → Fin 2 := fun i ↦ w ⟨i.1, i.2.trans hjn⟩
    have hpb : prependWord (List.ofFn wj) b ∈ holeShift a b := hwj_Q.2.2
    have hkl : k < (List.ofFn wj).length := by simpa using hkj
    have hdrop_eq : (List.ofFn wj).drop k = prefixList a (j - k) :=
      List.ext_getElem (by simp) fun t ht1 _ ↦ by
        have ht : t < j - k := by simpa using ht1
        rw [List.getElem_drop, List.getElem_ofFn, getElem_prefixList]
        exact hk_suf ⟨t, by omega⟩
    have ham_zero : a (j - k) = 0 := by
      have h1 := hk_suf ⟨j - k, by omega⟩
      have h2 := hj_suf ⟨0, by omega⟩
      have hidx : (⟨k + (j - k), by omega⟩ : Fin n) = ⟨j + 0, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx, h2, ha0] at h1
      exact h1.symm
    have hsha_le : toLex (shift (j - k) a) ≤ toLex a :=
      ((mem_holeShift_iff_of_zero_one ha0 hb0).mp ha_mem).1 (j - k) ham_zero
    have ha_lt : toLex a < toLex (prependWord (prefixList a (j - k)) b) := by
      calc
        toLex a = toLex (prependWord (prefixList a (j - k)) (shift (j - k) a)) := by simp
        _ ≤ toLex (prependWord (prefixList a (j - k)) a) :=
          (toLex_prependWord_le_iff _).mpr hsha_le
        _ < toLex (prependWord (prefixList a (j - k)) b) :=
          (toLex_prependWord_lt_iff _).mpr hab_lt
    have hlt_b : toLex (prependWord (prefixList a (j - k)) b) < toLex b :=
      toLex_lt_of_prefix_eq (k := 0) (fun _ h0 ↦ (Nat.not_lt_zero _ h0).elim) (by
        rw [prependWord_apply_of_lt (by simp; omega)]
        simp [ha0, hb0])
    have hsh_eq : shift k (prependWord (List.ofFn wj) b) =
        prependWord (prefixList a (j - k)) b := by
      rw [shift_prependWord_of_lt hkl, hdrop_eq]
    exact hpb k (hsh_eq ▸ ⟨ha_lt, hlt_b⟩)

/-- **Unique prefix-suffix decomposition (right endpoint)**: for $(\mathbf{a},\mathbf{b}) \in W$
and any word $w \in L_{\mathbf{a},\mathbf{b},n} \setminus \{0^n\}$, there is a unique index
$k < n$ splitting $w$ into a prefix in $Q_{\mathbf{a},\mathbf{b},k}$ followed by the
length-$(n - k)$ prefix of $\mathbf{b}$. -/
theorem holeLang_decomp_right {a b : ℕ → Fin 2} (hW : (a, b) ∈ admissiblePairs) {n : ℕ}
    {w : Fin n → Fin 2} (hw : w ∈ holeLang a b n) (hne0 : w ≠ fun _ ↦ 0) :
    ∃! k : {k : ℕ // k < n},
      (fun i : Fin k.1 ↦ w ⟨i.1, i.2.trans k.2⟩) ∈ holeDecompSet a b k.1 ∧
        ∀ j : Fin (n - k.1), w ⟨k.1 + j.1, by omega⟩ = b j.1 := by
  have hW' : (flipSeq b, flipSeq a) ∈ admissiblePairs := flipSeq_mem_admissiblePairs_iff.mpr hW
  have hw' : flipBit ∘ w ∈ holeLang (flipSeq b) (flipSeq a) n :=
    mem_holeLang_flipSeq_iff.mpr hw
  have hne1' : flipBit ∘ w ≠ fun _ ↦ 1 := fun h ↦ hne0 <| funext fun i ↦ by
    have hi := congrFun h i
    simpa [comp_apply] using hi
  obtain ⟨k, ⟨hkQ', hksuf'⟩, huniq'⟩ := holeLang_decomp_left hW' hw' hne1'
  have hiff : ∀ m : {m : ℕ // m < n},
      ((fun i : Fin m.1 ↦ (flipBit ∘ w) ⟨i.1, i.2.trans m.2⟩) ∈
          holeDecompSet (flipSeq b) (flipSeq a) m.1 ∧
        ∀ j : Fin (n - m.1), (flipBit ∘ w) ⟨m.1 + j.1, by omega⟩ = flipSeq b j.1) ↔
      ((fun i : Fin m.1 ↦ w ⟨i.1, i.2.trans m.2⟩) ∈ holeDecompSet a b m.1 ∧
        ∀ j : Fin (n - m.1), w ⟨m.1 + j.1, by omega⟩ = b j.1) := fun m ↦ by
    have hcomp : (fun i : Fin m.1 ↦ (flipBit ∘ w) ⟨i.1, i.2.trans m.2⟩) =
        flipBit ∘ fun i : Fin m.1 ↦ w ⟨i.1, i.2.trans m.2⟩ := rfl
    rw [hcomp, mem_holeDecompSet_flipSeq_iff]
    refine and_congr_right' (forall_congr' fun j ↦ ?_)
    simp [comp_apply]
  exact ⟨k, (hiff k).mp ⟨hkQ', hksuf'⟩, fun m hm ↦ huniq' m ((hiff m).mpr hm)⟩

/-! ### 2. Periodic reductions and open-neighborhood stability -/

/-- If the $n$-shift of $\mathbf{a}$ ($n \ge 1$) falls strictly inside ${]\mathbf{a}, \mathbf{b}[}$,
then replacing $\mathbf{a}$ by the periodic sequence $(a_0 \cdots a_{n-1})^\infty$ leaves
$\Omega_{\mathbf{a},\mathbf{b}}$ unchanged. -/
theorem holeShift_eq_periodicWord_left {a b : ℕ → Fin 2} {n : ℕ} (hn : 1 ≤ n)
    (ha_lt : toLex a < toLex (shift n a)) (hlt_b : toLex (shift n a) < toLex b) :
    holeShift a b = holeShift (periodicWord (prefixList a n)) b := by
  let u := prefixList a n
  have hu : u ≠ [] := List.ne_nil_of_length_pos (by simp [u]; omega)
  have hu_lt_a : toLex (periodicWord u) < toLex a := by
    rw [toLex_periodicWord_lt_iff hu]
    conv_rhs => rw [← prependWord_prefixList_shift a n]
    exact (toLex_prependWord_lt_iff u).mpr ha_lt
  refine Subset.antisymm (fun x hx ↦ ?_) (holeShift_mono hu_lt_a.le le_rfl)
  by_contra hx_not
  simp only [mem_holeShift_iff, not_forall, not_not] at hx_not
  rcases hx_not with ⟨k₀, hk₀_gt, hk₀_lt⟩
  have hstep : ∀ y ∈ holeShift a b, toLex (periodicWord u) < toLex y → toLex y ≤ toLex a →
      prefixList y n = u ∧ toLex (periodicWord u) < toLex (shift n y) ∧
        toLex (shift n y) ≤ toLex a := by
    intro y hy hy_gt hy_le
    have hpre_eq : ∀ j < n, y j = periodicWord u j :=
      prefix_eq_of_toLex_le_of_prefix_eq hy_gt.le hy_le fun j hj ↦ by
        rw [periodicWord_apply_of_lt (by simpa [u] using hj), getElem_prefixList]
    have hy_pref : prefixList y n = u :=
      List.ext_getElem (by simp [u]) fun j hj1 _ ↦ by
        simp only [getElem_prefixList, u]
        have hj : j < n := by simpa [u] using hj1
        rw [hpre_eq j hj, periodicWord_apply_of_lt (by simpa [u] using hj), getElem_prefixList]
    have hy_split : y = prependWord u (shift n y) := by
      rw [← hy_pref, prependWord_prefixList_shift]
    have hsh_gt : toLex y < toLex (shift n y) := by
      have h1 := (toLex_periodicWord_lt_iff hu).mp hy_gt
      conv_rhs at h1 => rw [hy_split]
      exact (toLex_prependWord_lt_iff u).mp h1
    have hsh_le_sha : toLex (shift n y) ≤ toLex (shift n a) := by
      conv_lhs at hy_le => rw [hy_split]
      conv_rhs at hy_le => rw [← prependWord_prefixList_shift a n]
      exact (toLex_prependWord_le_iff u).mp hy_le
    have hsh_mem : shift n y ∈ holeShift a b := mapsTo_shift_holeShift a b n hy
    have hsh_le_a : toLex (shift n y) ≤ toLex a := by
      simpa using (mem_holeShift_iff_le_or_le.mp hsh_mem 0).resolve_right
        (not_le_of_gt (by simpa using hsh_le_sha.trans_lt hlt_b))
    exact ⟨hy_pref, hy_gt.trans hsh_gt, hsh_le_a⟩
  let y₀ := shift k₀ x
  have hy₀_mem : y₀ ∈ holeShift a b := mapsTo_shift_holeShift a b k₀ hx
  have hy₀_le : toLex y₀ ≤ toLex a :=
    (mem_holeShift_iff_le_or_le.mp hx k₀).resolve_right (not_le_of_gt hk₀_lt)
  have hiter : ∀ m : ℕ, toLex (periodicWord u) < toLex (shift (m * n) y₀) ∧
      toLex (shift (m * n) y₀) ≤ toLex a ∧ prefixList (shift (m * n) y₀) n = u := by
    intro m
    induction m with
    | zero =>
      simp only [zero_mul, shift_zero]
      exact ⟨hk₀_gt, hy₀_le, (hstep y₀ hy₀_mem hk₀_gt hy₀_le).1⟩
    | succ m ih =>
      have h1 := hstep (shift (m * n) y₀) (mapsTo_shift_holeShift a b (m * n) hy₀_mem) ih.1 ih.2.1
      have hsh : shift n (shift (m * n) y₀) = shift ((m + 1) * n) y₀ := by
        rw [← shift_add, Nat.succ_mul]
      rw [hsh] at h1
      exact ⟨h1.2.1, h1.2.2, (hstep _ (mapsTo_shift_holeShift a b _ hy₀_mem) h1.2.1 h1.2.2).1⟩
  have hy₀_eq : y₀ = periodicWord u := by
    ext j
    have hn_pos : 0 < n := by omega
    have hpref := (hiter (j / n)).2.2
    have hj_mod : j % n < (prefixList (shift (j / n * n) y₀) n).length := by
      rw [length_prefixList]; exact Nat.mod_lt j hn_pos
    have h1 : (prefixList (shift (j / n * n) y₀) n)[j % n]'hj_mod =
        u[j % n]'(by rw [length_prefixList]; exact Nat.mod_lt j hn_pos) := by
      simp [hpref]
    rw [getElem_prefixList, shift_apply, Nat.div_add_mod' j n] at h1
    rw [h1, periodicWord_apply_of_ne_nil hu]
    simp [u]
  exact hk₀_gt.ne' hy₀_eq

/-- If the $n$-shift of $\mathbf{b}$ ($n \ge 1$) falls strictly inside ${]\mathbf{a}, \mathbf{b}[}$,
then replacing $\mathbf{b}$ by the periodic sequence $(b_0 \cdots b_{n-1})^\infty$ leaves
$\Omega_{\mathbf{a},\mathbf{b}}$ unchanged. -/
theorem holeShift_eq_periodicWord_right {a b : ℕ → Fin 2} {n : ℕ} (hn : 1 ≤ n)
    (ha_lt : toLex a < toLex (shift n b)) (hlt_b : toLex (shift n b) < toLex b) :
    holeShift a b = holeShift a (periodicWord (prefixList b n)) := by
  have hn_ne : prefixList b n ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
  have h1 : toLex (flipSeq b) < toLex (shift n (flipSeq b)) := by
    rw [shift_flipSeq, toLex_flipSeq_lt_iff]; exact hlt_b
  have h2 : toLex (shift n (flipSeq b)) < toLex (flipSeq a) := by
    rw [shift_flipSeq, toLex_flipSeq_lt_iff]; exact ha_lt
  have heq := holeShift_eq_periodicWord_left hn h1 h2
  rw [← prefixList_map_flipBit, ← flipSeq_periodicWord hn_ne] at heq
  ext x
  rw [← mem_holeShift_flipSeq_iff, heq, mem_holeShift_flipSeq_iff]

private theorem leftExt_eq_of_holeShift_eq {a₁ a₂ b : ℕ → Fin 2} (hle : toLex a₁ ≤ toLex a₂)
    (hlt : toLex a₂ < toLex b) (heq : holeShift a₁ b = holeShift a₂ b) :
    leftExt a₁ b = leftExt a₂ b := by
  suffices {u ∈ holeShift a₁ b | toLex u ≤ toLex a₁} =
      {u ∈ holeShift a₂ b | toLex u ≤ toLex a₂} by rw [leftExt_def, leftExt_def, this]
  ext u
  simp only [mem_ofPred_eq, heq]
  refine ⟨fun ⟨hu, hu1⟩ ↦ ⟨hu, hu1.trans hle⟩, fun ⟨hu, hu2⟩ ↦ ⟨hu, ?_⟩⟩
  rw [← heq] at hu
  have h0 := (mem_holeShift_iff_le_or_le.mp hu 0).resolve_right
    (not_le_of_gt (by simpa using hu2.trans_lt hlt))
  simpa using h0

private theorem exists_le_leftExt_periodicWord {a₀ b : ℕ → Fin 2} {n : ℕ} (hn : 1 ≤ n)
    (hle_b : toLex (periodicWord (prefixList a₀ n)) ≤ toLex b) :
    ∃ m, 1 ≤ m ∧ m ≤ n ∧
      leftExt (periodicWord (prefixList a₀ n)) b = periodicWord (prefixList a₀ m) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    let u := prefixList a₀ n
    by_cases hmem : periodicWord u ∈ holeShift (periodicWord u) b
    · exact ⟨n, hn, le_rfl, leftExt_eq_self_iff.mpr hmem⟩
    · simp only [mem_holeShift_iff, not_forall, not_not] at hmem
      rcases hmem with ⟨k, hk_gt, hk_lt⟩
      have hn_pos : 0 < n := by omega
      let r := k % n
      have hsh_eq : shift k (periodicWord u) = shift r (periodicWord u) := by
        have hlen : u.length = n := length_prefixList a₀ n
        conv_lhs => rw [← Nat.div_add_mod' k n, ← hlen, shift_add, shift_mul_length_periodicWord,
          hlen]
      rw [hsh_eq] at hk_gt hk_lt
      have hr_pos : 1 ≤ r := by
        rcases eq_or_ne r 0 with hr0 | hr0
        · rw [hr0, shift_zero] at hk_gt; exact (lt_irrefl _ hk_gt).elim
        · omega
      have hr_lt : r < n := Nat.mod_lt k hn_pos
      have hpref_r : prefixList (periodicWord u) r = prefixList a₀ r :=
        List.ext_getElem (by simp) fun i hi1 _ ↦ by
          have hi : i < r := by simpa using hi1
          rw [getElem_prefixList, periodicWord_apply_of_lt (by simp [u]; omega),
            getElem_prefixList, getElem_prefixList]
      have heq_sh := holeShift_eq_periodicWord_left hr_pos hk_gt hk_lt
      rw [hpref_r] at heq_sh
      have hper_lt : toLex (periodicWord (prefixList a₀ r)) < toLex (periodicWord u) := by
        have hr_ne : prefixList a₀ r ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
        rw [← hpref_r, toLex_periodicWord_lt_iff (by simpa [hpref_r] using hr_ne)]
        conv_rhs => rw [← prependWord_prefixList_shift (periodicWord u) r]
        exact (toLex_prependWord_lt_iff _).mpr hk_gt
      have hl_eq : leftExt (periodicWord (prefixList a₀ r)) b = leftExt (periodicWord u) b :=
        leftExt_eq_of_holeShift_eq hper_lt.le (hk_gt.trans hk_lt) heq_sh.symm
      obtain ⟨m, hm1, hmr, hm_eq⟩ := ih r hr_lt hr_pos (hper_lt.le.trans hle_b)
      exact ⟨m, hm1, hmr.trans hr_lt.le, hl_eq.symm.trans hm_eq⟩

/-- For $\mathbf{a} \preceq \mathbf{b}$, the left extremum $\ell(\mathbf{a},\mathbf{b})$ is either
$\mathbf{a}$ itself or $(a_0 \cdots a_{n-1})^\infty$ for some $n \ge 1$. -/
theorem leftExt_eq_or_periodicWord {a b : ℕ → Fin 2} (hab : toLex a ≤ toLex b) :
    leftExt a b = a ∨ ∃ n ≥ 1, leftExt a b = periodicWord (prefixList a n) := by
  by_cases ha : a ∈ holeShift a b
  · exact .inl (leftExt_eq_self_iff.mpr ha)
  · right
    simp only [mem_holeShift_iff, not_forall, not_not] at ha
    rcases ha with ⟨n, ha_lt, hlt_b⟩
    have hn1 : 1 ≤ n := by
      rcases eq_or_ne n 0 with rfl | hn0
      · rw [shift_zero] at ha_lt; exact (lt_irrefl _ ha_lt).elim
      · omega
    have hu_ne : prefixList a n ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
    have hper_lt : toLex (periodicWord (prefixList a n)) < toLex a := by
      rw [toLex_periodicWord_lt_iff hu_ne]
      conv_rhs => rw [← prependWord_prefixList_shift a n]
      exact (toLex_prependWord_lt_iff _).mpr ha_lt
    have heq := holeShift_eq_periodicWord_left hn1 ha_lt hlt_b
    have hl_eq : leftExt (periodicWord (prefixList a n)) b = leftExt a b :=
      leftExt_eq_of_holeShift_eq hper_lt.le (ha_lt.trans hlt_b) heq.symm
    obtain ⟨m, hm1, _, hm_eq⟩ := exists_le_leftExt_periodicWord hn1 (hper_lt.le.trans hab)
    exact ⟨m, hm1, hl_eq.symm.trans hm_eq⟩

/-- For $\mathbf{a} \preceq \mathbf{b}$, the right extremum $r(\mathbf{a},\mathbf{b})$ is either
$\mathbf{b}$ itself or $(b_0 \cdots b_{n-1})^\infty$ for some $n \ge 1$. -/
theorem rightExt_eq_or_periodicWord {a b : ℕ → Fin 2} (hab : toLex a ≤ toLex b) :
    rightExt a b = b ∨ ∃ n ≥ 1, rightExt a b = periodicWord (prefixList b n) := by
  have hab' : toLex (flipSeq b) ≤ toLex (flipSeq a) := toLex_flipSeq_le_iff.mpr hab
  rcases leftExt_eq_or_periodicWord hab' with h | ⟨n, hn1, h⟩
  · left; rwa [← flipSeq_rightExt, flipSeq_inj] at h
  · right
    have hn_ne : prefixList b n ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
    rw [← flipSeq_rightExt, ← prefixList_map_flipBit, ← flipSeq_periodicWord hn_ne, flipSeq_inj]
      at h
    exact ⟨n, hn1, h⟩

private theorem isOpen_toLex_lt_continuous {X : Type*} [TopologicalSpace X]
    {f g : X → ℕ → Fin 2} (hf : Continuous f) (hg : Continuous g) :
    IsOpen {z : X | toLex (f z) < toLex (g z)} := by
  rw [isOpen_iff_forall_mem_open]
  intro z hz
  rw [mem_ofPred_eq, toLex_lt_toLex_iff] at hz
  rcases hz with ⟨k, hpre, hlt⟩
  let U := f ⁻¹' SymbolicDynamics.FullShift.cylinder (Finset.range (k + 1)) (f z) ∩
    g ⁻¹' SymbolicDynamics.FullShift.cylinder (Finset.range (k + 1)) (g z)
  refine ⟨U, ?_, (SymbolicDynamics.FullShift.isOpen_cylinder _ _).preimage hf |>.inter
    ((SymbolicDynamics.FullShift.isOpen_cylinder _ _).preimage hg),
    ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩⟩
  rintro w ⟨hwf, hwg⟩
  rw [mem_ofPred_eq, toLex_lt_toLex_iff]
  refine ⟨k, fun j hj ↦ ?_, ?_⟩
  · have hj' : j ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
    exact (hwf j hj').trans ((hpre j hj).trans (hwg j hj').symm)
  · have hk' : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
    rw [hwf k hk', hwg k hk']
    exact hlt

private theorem eventually_holeShift_periodicWord_eq_leftExt {a₀ b : ℕ → Fin 2} {n : ℕ}
    (hn : 1 ≤ n) (hlt_b : toLex (periodicWord (prefixList a₀ n)) < toLex b) :
    ∀ᶠ b' in 𝓝 b, holeShift (periodicWord (prefixList a₀ n)) b' =
      holeShift (leftExt (periodicWord (prefixList a₀ n)) b) b' := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    let u := prefixList a₀ n
    by_cases hmem : periodicWord u ∈ holeShift (periodicWord u) b
    · rw [leftExt_eq_self_iff.mpr hmem]
      exact Filter.Eventually.of_forall fun _ ↦ rfl
    · simp only [mem_holeShift_iff, not_forall, not_not] at hmem
      rcases hmem with ⟨k, hk_gt, hk_lt⟩
      have hn_pos : 0 < n := by omega
      let r := k % n
      have hsh_eq : shift k (periodicWord u) = shift r (periodicWord u) := by
        have hlen : u.length = n := length_prefixList a₀ n
        conv_lhs => rw [← Nat.div_add_mod' k n, ← hlen, shift_add, shift_mul_length_periodicWord,
          hlen]
      rw [hsh_eq] at hk_gt hk_lt
      have hr_pos : 1 ≤ r := by
        rcases eq_or_ne r 0 with hr0 | hr0
        · rw [hr0, shift_zero] at hk_gt; exact (lt_irrefl _ hk_gt).elim
        · omega
      have hr_lt : r < n := Nat.mod_lt k hn_pos
      have hpref_r : prefixList (periodicWord u) r = prefixList a₀ r :=
        List.ext_getElem (by simp) fun i hi1 _ ↦ by
          have hi : i < r := by simpa using hi1
          rw [getElem_prefixList, periodicWord_apply_of_lt (by simp [u]; omega),
            getElem_prefixList, getElem_prefixList]
      have hper_lt : toLex (periodicWord (prefixList a₀ r)) < toLex (periodicWord u) := by
        have hr_ne : prefixList a₀ r ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
        rw [← hpref_r, toLex_periodicWord_lt_iff (by simpa [hpref_r] using hr_ne)]
        conv_rhs => rw [← prependWord_prefixList_shift (periodicWord u) r]
        exact (toLex_prependWord_lt_iff _).mpr hk_gt
      have heq_b := holeShift_eq_periodicWord_left hr_pos hk_gt hk_lt
      rw [hpref_r] at heq_b
      have hl_eq : leftExt (periodicWord (prefixList a₀ r)) b = leftExt (periodicWord u) b :=
        leftExt_eq_of_holeShift_eq hper_lt.le hlt_b heq_b.symm
      have hV1 : ∀ᶠ b' in 𝓝 b, toLex (shift r (periodicWord u)) < toLex b' :=
        (isOpen_Ioi_toLex _).mem_nhds hk_lt
      filter_upwards [hV1, ih r hr_lt hr_pos (hper_lt.trans hlt_b)] with b' hb'1 hb'2
      have hstep := holeShift_eq_periodicWord_left hr_pos hk_gt hb'1
      rw [hpref_r] at hstep
      rw [hstep, hb'2, hl_eq]

/-- **Open-neighborhood stability (left endpoint)**: if $\mathbf{a} \notin
\Omega_{\mathbf{a},\mathbf{b}}$, then for all $(\mathbf{a}',\mathbf{b}')$ sufficiently close to
$(\mathbf{a},\mathbf{b})$, $\Omega_{\mathbf{a}',\mathbf{b}'} =
\Omega_{\ell(\mathbf{a},\mathbf{b}), \mathbf{b}'}$. -/
theorem eventually_holeShift_eq_leftExt {a b : ℕ → Fin 2} (ha : a ∉ holeShift a b) :
    ∀ᶠ p : (ℕ → Fin 2) × (ℕ → Fin 2) in 𝓝 (a, b),
      holeShift p.1 p.2 = holeShift (leftExt a b) p.2 := by
  simp only [mem_holeShift_iff, not_forall, not_not] at ha
  rcases ha with ⟨n, ha_lt, hlt_b⟩
  have hn1 : 1 ≤ n := by
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [shift_zero] at ha_lt; exact (lt_irrefl _ ha_lt).elim
    · omega
  have hu_ne : prefixList a n ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
  have hper_lt : toLex (periodicWord (prefixList a n)) < toLex a := by
    rw [toLex_periodicWord_lt_iff hu_ne]
    conv_rhs => rw [← prependWord_prefixList_shift a n]
    exact (toLex_prependWord_lt_iff _).mpr ha_lt
  have hl_eq : leftExt (periodicWord (prefixList a n)) b = leftExt a b :=
    leftExt_eq_of_holeShift_eq hper_lt.le (ha_lt.trans hlt_b)
      (holeShift_eq_periodicWord_left hn1 ha_lt hlt_b).symm
  have hU_cyl : ∀ᶠ p : (ℕ → Fin 2) × (ℕ → Fin 2) in 𝓝 (a, b),
      p.1 ∈ wordCylinder (prefixList a n) :=
    ((isOpen_wordCylinder (prefixList a n)).preimage continuous_fst).mem_nhds
      (mem_wordCylinder_iff.mpr fun i hi ↦ (getElem_prefixList a n i hi).symm)
  have hU_lt1 : ∀ᶠ p : (ℕ → Fin 2) × (ℕ → Fin 2) in 𝓝 (a, b),
      toLex p.1 < toLex (shift n p.1) :=
    (isOpen_toLex_lt_continuous continuous_fst ((continuous_shift n).comp continuous_fst)).mem_nhds
      ha_lt
  have hU_lt2 : ∀ᶠ p : (ℕ → Fin 2) × (ℕ → Fin 2) in 𝓝 (a, b),
      toLex (shift n p.1) < toLex p.2 :=
    (isOpen_toLex_lt_continuous ((continuous_shift n).comp continuous_fst)
      continuous_snd).mem_nhds hlt_b
  have hV : ∀ᶠ p : (ℕ → Fin 2) × (ℕ → Fin 2) in 𝓝 (a, b),
      holeShift (periodicWord (prefixList a n)) p.2 =
        holeShift (leftExt (periodicWord (prefixList a n)) b) p.2 :=
    continuous_snd.continuousAt.eventually
      (eventually_holeShift_periodicWord_eq_leftExt hn1 (hper_lt.trans (ha_lt.trans hlt_b)))
  filter_upwards [hU_cyl, hU_lt1, hU_lt2, hV] with p hp_cyl hp_lt1 hp_lt2 hp_V
  have hpref_eq : prefixList p.1 n = prefixList a n :=
    List.ext_getElem (by simp) fun i hi1 _ ↦ by
      rw [getElem_prefixList]
      exact mem_wordCylinder_iff.mp hp_cyl i (by simpa using hi1)
  rw [holeShift_eq_periodicWord_left hn1 hp_lt1 hp_lt2, hpref_eq, hp_V, hl_eq]

/-- **Open-neighborhood stability (right endpoint)**: if $\mathbf{b} \notin
\Omega_{\mathbf{a},\mathbf{b}}$, then for all $(\mathbf{a}',\mathbf{b}')$ sufficiently close to
$(\mathbf{a},\mathbf{b})$, $\Omega_{\mathbf{a}',\mathbf{b}'} =
\Omega_{\mathbf{a}', r(\mathbf{a},\mathbf{b})}$. -/
theorem eventually_holeShift_eq_rightExt {a b : ℕ → Fin 2} (hb : b ∉ holeShift a b) :
    ∀ᶠ p : (ℕ → Fin 2) × (ℕ → Fin 2) in 𝓝 (a, b),
      holeShift p.1 p.2 = holeShift p.1 (rightExt a b) := by
  have hb' : flipSeq b ∉ holeShift (flipSeq b) (flipSeq a) := by rwa [mem_holeShift_flipSeq_iff]
  let swapFlip : (ℕ → Fin 2) × (ℕ → Fin 2) → (ℕ → Fin 2) × (ℕ → Fin 2) :=
    fun p ↦ (flipSeq p.2, flipSeq p.1)
  have hcont : Continuous swapFlip :=
    (continuous_flipSeq.comp continuous_snd).prodMk (continuous_flipSeq.comp continuous_fst)
  have hev := hcont.continuousAt (x := (a, b)).eventually (eventually_holeShift_eq_leftExt hb')
  filter_upwards [hev] with p hp
  ext x
  rw [← mem_holeShift_flipSeq_iff]
  dsimp [swapFlip] at hp
  rw [hp, ← flipSeq_rightExt, mem_holeShift_flipSeq_iff]

/-- **Local constancy outside $W$**: if both $\mathbf{a} \notin \Omega_{\mathbf{a},\mathbf{b}}$ and
$\mathbf{b} \notin \Omega_{\mathbf{a},\mathbf{b}}$, then $\Omega_{\mathbf{a}',\mathbf{b}'} =
\Omega_{\mathbf{a},\mathbf{b}}$ for all $(\mathbf{a}',\mathbf{b}')$ in a neighborhood of
$(\mathbf{a},\mathbf{b})$. -/
theorem eventually_holeShift_eq_of_notMem {a b : ℕ → Fin 2} (ha : a ∉ holeShift a b)
    (hb : b ∉ holeShift a b) :
    ∀ᶠ p : (ℕ → Fin 2) × (ℕ → Fin 2) in 𝓝 (a, b),
      holeShift p.1 p.2 = holeShift a b := by
  have hab_eq : holeShift a b = holeShift (leftExt a b) b :=
    (eventually_holeShift_eq_leftExt ha).self_of_nhds
  have hb_not : b ∉ holeShift (leftExt a b) b := hab_eq ▸ hb
  have hr_eq : rightExt (leftExt a b) b = rightExt a b := by
    rw [rightExt_def, rightExt_def, hab_eq]
  have hcont : Continuous fun p : (ℕ → Fin 2) × (ℕ → Fin 2) ↦ (leftExt a b, p.2) :=
    continuous_const.prodMk continuous_snd
  have hev2 := hcont.continuousAt (x := (a, b)).eventually
    (eventually_holeShift_eq_rightExt hb_not)
  filter_upwards [eventually_holeShift_eq_leftExt ha, hev2] with p hp1 hp2
  rw [hp1, hp2, hr_eq, holeShift_leftExt_rightExt]

/-! ### 3. Substitution decompositions and periodic four-fold inclusion chains -/

/-- Every substitution image $\varphi(x)$ lying in $\Omega_{\varphi(\mathbf{a}),
\varphi(\mathbf{b})}$ comes from a sequence $x \in \Omega_{\mathbf{a},\mathbf{b}}$. -/
theorem range_evalSeq_inter_holeShift_subset (φ : BinSubst) (a b : ℕ → Fin 2) :
    range φ.evalSeq ∩ holeShift (φ.evalSeq a) (φ.evalSeq b) ⊆ φ.evalSeq '' holeShift a b := by
  rintro _ ⟨⟨x, rfl⟩, hx⟩
  refine ⟨x, fun k ⟨hk1, hk2⟩ ↦ ?_, rfl⟩
  have hsh : shift (φ.evalWord (prefixList x k)).length (φ.evalSeq x) = φ.evalSeq (shift k x) := by
    have hsplit : prependWord (prefixList x k) (shift k x) = x := prependWord_prefixList_shift x k
    conv_lhs =>
      arg 2
      rw [← hsplit, φ.evalSeq_prependWord]
    exact shift_length_prependWord _ _
  exact hx (φ.evalWord (prefixList x k)).length
    (hsh ▸ ⟨φ.toLex_evalSeq_lt_iff.mpr hk1, φ.toLex_evalSeq_lt_iff.mpr hk2⟩)

/-- For any binary order-preserving substitution $\varphi$ and endpoints $\mathbf{a}, \mathbf{b}$,
$\Omega_{\varphi(0^\infty), \varphi(1^\infty)} \subseteq
\Omega_{\varphi(\mathbf{a}), \varphi(\mathbf{b})}$. -/
theorem holeShift_evalSeq_zeroSeq_oneSeq_subset (φ : BinSubst) (a b : ℕ → Fin 2) :
    holeShift (φ.evalSeq zeroSeq) (φ.evalSeq oneSeq) ⊆
      holeShift (φ.evalSeq a) (φ.evalSeq b) :=
  holeShift_mono (φ.toLex_evalSeq_le_iff.mpr (toLex_zeroSeq_le a))
    (φ.toLex_evalSeq_le_iff.mpr (le_toLex_oneSeq b))

private theorem mem_range_evalSeq_of_mem_holeShift_extremal (φ : BinSubst) {z : ℕ → Fin 2}
    (hz : z ∈ holeShift (φ.evalSeq (prependWord [0] oneSeq)) (φ.evalSeq (prependWord [1] zeroSeq)))
    (hge : toLex (periodicWord φ.w0) ≤ toLex z) (hle : toLex z ≤ toLex (periodicWord φ.w1)) :
    z ∈ range φ.evalSeq := by
  let A₁ := φ.evalSeq (prependWord [0] oneSeq)
  let B₁ := φ.evalSeq (prependWord [1] zeroSeq)
  have hA₁ : A₁ = prependWord φ.w0 (periodicWord φ.w1) := by simp [A₁, BinSubst.evalSeq_prependWord]
  have hB₁ : B₁ = prependWord φ.w1 (periodicWord φ.w0) := by simp [B₁, BinSubst.evalSeq_prependWord]
  have hA₁0 : A₁ 0 = 0 := by
    obtain ⟨t, ht⟩ := φ.hw0
    rw [hA₁, ht, prependWord_apply_of_lt (by simp)]; rfl
  have hB₁0 : B₁ 0 = 1 := by
    obtain ⟨t, ht⟩ := φ.hw1
    rw [hB₁, ht, prependWord_apply_of_lt (by simp)]; rfl
  let Inv : (ℕ → Fin 2) → Prop := fun y ↦
    y ∈ holeShift A₁ B₁ ∧ toLex (periodicWord φ.w0) ≤ toLex y ∧ toLex y ≤ toLex (periodicWord φ.w1)
  have hstep : ∀ y, Inv y → prefixList y (φ.word (y 0)).length = φ.word (y 0) ∧
      Inv (shift (φ.word (y 0)).length y) := by
    rintro y ⟨hy_mem, hy_ge, hy_le⟩
    rcases fin2_eq_zero_or_one (y 0) with hy0 | hy1
    · have hy_le_A : toLex y ≤ toLex A₁ := by
        simpa using ((mem_holeShift_iff_of_zero_one hA₁0 hB₁0).mp hy_mem).1 0 hy0
      have hpre_eq : ∀ j < φ.w0.length, y j = periodicWord φ.w0 j :=
        prefix_eq_of_toLex_le_of_prefix_eq hy_ge hy_le_A fun j hj ↦ by
          rw [periodicWord_apply_of_lt hj, hA₁, prependWord_apply_of_lt hj]
      have hpref : prefixList y (φ.word (y 0)).length = φ.word (y 0) := by
        rw [hy0, BinSubst.word_zero]
        exact List.ext_getElem (by simp) fun j _ hj2 ↦ by
          rw [getElem_prefixList, hpre_eq j hj2, periodicWord_apply_of_lt hj2]
      have hy_split : y = prependWord φ.w0 (shift φ.w0.length y) := by
        have h1 := prependWord_prefixList_shift y (φ.word (y 0)).length
        rw [hpref, hy0, BinSubst.word_zero] at h1
        exact h1.symm
      have hsh_ge : toLex (periodicWord φ.w0) ≤ toLex (shift φ.w0.length y) := by
        conv_lhs at hy_ge => rw [← prependWord_periodicWord φ.w0]
        conv_rhs at hy_ge => rw [hy_split]
        exact (toLex_prependWord_le_iff φ.w0).mp hy_ge
      have hsh_le : toLex (shift φ.w0.length y) ≤ toLex (periodicWord φ.w1) := by
        conv_lhs at hy_le_A => rw [hy_split]
        rw [hA₁] at hy_le_A
        exact (toLex_prependWord_le_iff φ.w0).mp hy_le_A
      refine ⟨hpref, ?_⟩
      rw [hy0, BinSubst.word_zero]
      exact ⟨mapsTo_shift_holeShift A₁ B₁ φ.w0.length hy_mem, hsh_ge, hsh_le⟩
    · have hy_ge_B : toLex B₁ ≤ toLex y := by
        simpa using ((mem_holeShift_iff_of_zero_one hA₁0 hB₁0).mp hy_mem).2 0 hy1
      have hpre_eq : ∀ j < φ.w1.length, y j = B₁ j :=
        prefix_eq_of_toLex_le_of_prefix_eq hy_ge_B hy_le fun j hj ↦ by
          rw [hB₁, prependWord_apply_of_lt hj, periodicWord_apply_of_lt hj]
      have hpref : prefixList y (φ.word (y 0)).length = φ.word (y 0) := by
        rw [hy1, BinSubst.word_one]
        exact List.ext_getElem (by simp) fun j _ hj2 ↦ by
          rw [getElem_prefixList, hpre_eq j hj2, hB₁, prependWord_apply_of_lt hj2]
      have hy_split : y = prependWord φ.w1 (shift φ.w1.length y) := by
        have h1 := prependWord_prefixList_shift y (φ.word (y 0)).length
        rw [hpref, hy1, BinSubst.word_one] at h1
        exact h1.symm
      have hsh_ge : toLex (periodicWord φ.w0) ≤ toLex (shift φ.w1.length y) := by
        rw [hB₁] at hy_ge_B
        conv_rhs at hy_ge_B => rw [hy_split]
        exact (toLex_prependWord_le_iff φ.w1).mp hy_ge_B
      have hsh_le : toLex (shift φ.w1.length y) ≤ toLex (periodicWord φ.w1) := by
        conv_lhs at hy_le => rw [hy_split]
        conv_rhs at hy_le => rw [← prependWord_periodicWord φ.w1]
        exact (toLex_prependWord_le_iff φ.w1).mp hy_le
      refine ⟨hpref, ?_⟩
      rw [hy1, BinSubst.word_one]
      exact ⟨mapsTo_shift_holeShift A₁ B₁ φ.w1.length hy_mem, hsh_ge, hsh_le⟩
  let seqState : ℕ → {y : ℕ → Fin 2 // Inv y} :=
    Nat.rec ⟨z, hz, hge, hle⟩ fun _ st ↦ ⟨shift (φ.word (st.1 0)).length st.1, (hstep st.1 st.2).2⟩
  let c : ℕ → Fin 2 := fun k ↦ (seqState k).1 0
  have hdecomp : ∀ m : ℕ, z = prependWord (φ.evalWord (prefixList c m)) (seqState m).1 := by
    intro m
    induction m with
    | zero => simp [seqState]
    | succ m ih =>
      rw [prefixList_succ, φ.evalWord_append, φ.evalWord_singleton]
      have h1 : (seqState m).1 = prependWord (φ.word (c m)) (seqState (m + 1)).1 := by
        have hp := (hstep (seqState m).1 (seqState m).2).1
        have hs := prependWord_prefixList_shift (seqState m).1 (φ.word (c m)).length
        rw [hp] at hs
        exact hs.symm
      rw [ih, h1, prependWord_append]
  refine ⟨c, ?_⟩
  ext n
  have hn_lt := φ.lt_length_evalWord_prefixList_succ c n
  conv_rhs => rw [hdecomp (n + 1)]
  rw [prependWord_apply_of_lt hn_lt, φ.evalSeq_def]

/-- **Substitution decomposition**: for any binary order-preserving substitution $\varphi$ and
$\mathbf{a} \in 0\{0,1\}^\infty$, $\mathbf{b} \in 1\{0,1\}^\infty$, every sequence in
$\Omega_{\varphi(\mathbf{a}),\varphi(\mathbf{b})} \setminus
\Omega_{\varphi(0^\infty),\varphi(1^\infty)}$ is a finite word prepended to some element of
$\varphi(\Omega_{\mathbf{a},\mathbf{b}})$. -/
theorem holeShift_evalSeq_sdiff_subset (φ : BinSubst) {a b : ℕ → Fin 2} (ha0 : a 0 = 0)
    (hb0 : b 0 = 1) :
    holeShift (φ.evalSeq a) (φ.evalSeq b) \
        holeShift (φ.evalSeq zeroSeq) (φ.evalSeq oneSeq) ⊆
      ⋃ w : List (Fin 2), prependWord w '' (φ.evalSeq '' holeShift a b) := by
  intro x ⟨hx_ab, hx_not⟩
  have ha_le : toLex a ≤ toLex (prependWord [0] oneSeq) := by
    conv_lhs => rw [← prependWord_prefixList_shift a 1]
    have hp : prefixList a 1 = [0] := by simp [prefixList_succ, ha0]
    rw [hp, toLex_prependWord_le_iff]
    exact le_toLex_oneSeq (shift 1 a)
  have hb_ge : toLex (prependWord [1] zeroSeq) ≤ toLex b := by
    conv_rhs => rw [← prependWord_prefixList_shift b 1]
    have hp : prefixList b 1 = [1] := by simp [prefixList_succ, hb0]
    rw [hp, toLex_prependWord_le_iff]
    exact toLex_zeroSeq_le (shift 1 b)
  have hx_ext : x ∈ holeShift (φ.evalSeq (prependWord [0] oneSeq))
      (φ.evalSeq (prependWord [1] zeroSeq)) :=
    holeShift_mono (φ.toLex_evalSeq_le_iff.mpr ha_le) (φ.toLex_evalSeq_le_iff.mpr hb_ge) hx_ab
  rw [φ.evalSeq_zeroSeq, φ.evalSeq_oneSeq] at hx_not
  simp only [mem_holeShift_iff, not_forall, not_not] at hx_not
  rcases hx_not with ⟨n, hn_gt, hn_lt⟩
  have hsh_range : shift n x ∈ range φ.evalSeq :=
    mem_range_evalSeq_of_mem_holeShift_extremal φ (mapsTo_shift_holeShift _ _ n hx_ext)
      hn_gt.le hn_lt.le
  have hsh_img : shift n x ∈ φ.evalSeq '' holeShift a b :=
    range_evalSeq_inter_holeShift_subset φ a b
      ⟨hsh_range, mapsTo_shift_holeShift _ _ n hx_ab⟩
  exact mem_iUnion.mpr ⟨prefixList x n, shift n x, hsh_img, prependWord_prefixList_shift x n⟩

/-- For $u \in 0\{0,1\}^*$ and $\mathbf{b} \in 1\{0,1\}^\infty$,
$\Omega_{u^\infty, \mathbf{b}} \subseteq \Omega_{u\mathbf{b}, \mathbf{b}}$. -/
theorem holeShift_periodicWord_subset_prependWord_left {u : List (Fin 2)} (hu0 : ∃ t, u = 0 :: t)
    {b : ℕ → Fin 2} (hb0 : b 0 = 1) :
    holeShift (periodicWord u) b ⊆ holeShift (prependWord u b) b := by
  obtain ⟨t, rfl⟩ := hu0
  refine holeShift_mono ?_ le_rfl
  conv_lhs => rw [← prependWord_periodicWord (0 :: t)]
  exact (toLex_prependWord_le_iff _).mpr (toLex_lt_of_zero_one (by simp) hb0).le

/-- **One-sided prefix decomposition (left)**: for $u \in 0\{0,1\}^*$ and
$\mathbf{b} \in 1\{0,1\}^\infty$, every sequence in $\Omega_{u\mathbf{b}, \mathbf{b}} \setminus
\Omega_{u^\infty, \mathbf{b}}$ ends with $u\mathbf{b}$. -/
theorem holeShift_prependWord_sdiff_periodicWord_subset_left {u : List (Fin 2)}
    (hu0 : ∃ t, u = 0 :: t) {b : ℕ → Fin 2} (hb0 : b 0 = 1) :
    holeShift (prependWord u b) b \ holeShift (periodicWord u) b ⊆
      ⋃ w : List (Fin 2), {prependWord w (prependWord u b)} := by
  obtain ⟨t, rfl⟩ := hu0
  set m := (0 :: t).length
  have hu_ne : (0 :: t : List (Fin 2)) ≠ [] := List.cons_ne_nil 0 t
  have hub0 : prependWord (0 :: t) b 0 = 0 := by rw [prependWord_apply_of_lt (by simp)]; rfl
  intro x ⟨hx_ub, hx_not⟩
  simp only [mem_holeShift_iff, not_forall, not_not] at hx_not
  rcases hx_not with ⟨n, hn_gt, hn_lt⟩
  let z := shift n x
  have hz_mem : z ∈ holeShift (prependWord (0 :: t) b) b := mapsTo_shift_holeShift _ _ n hx_ub
  have hz_le : toLex z ≤ toLex (prependWord (0 :: t) b) :=
    (mem_holeShift_iff_le_or_le.mp hx_ub n).resolve_right (not_le_of_gt hn_lt)
  have hstep : ∀ y ∈ holeShift (prependWord (0 :: t) b) b,
      toLex (periodicWord (0 :: t)) < toLex y → toLex y ≤ toLex (prependWord (0 :: t) b) →
      prefixList y m = 0 :: t ∧ toLex (shift m y) ≤ toLex b ∧
        (shift m y 0 = 0 → toLex (periodicWord (0 :: t)) < toLex (shift m y) ∧
          toLex (shift m y) ≤ toLex (prependWord (0 :: t) b)) := by
    intro y hy hy_gt hy_le
    have hpre_eq : ∀ j < m, y j = periodicWord (0 :: t) j :=
      prefix_eq_of_toLex_le_of_prefix_eq hy_gt.le hy_le fun j hj ↦ by
        rw [periodicWord_apply_of_lt hj, prependWord_apply_of_lt hj]
    have hy_pref : prefixList y m = 0 :: t :=
      List.ext_getElem (by simp [m]) fun j _ hj2 ↦ by
        rw [getElem_prefixList, hpre_eq j hj2, periodicWord_apply_of_lt hj2]
    have hy_split : y = prependWord (0 :: t) (shift m y) := by
      rw [← hy_pref, prependWord_prefixList_shift]
    have hsh_le_b : toLex (shift m y) ≤ toLex b := by
      conv_lhs at hy_le => rw [hy_split]
      exact (toLex_prependWord_le_iff _).mp hy_le
    refine ⟨hy_pref, hsh_le_b, fun hsh0 ↦ ?_⟩
    have hsh_gt : toLex (periodicWord (0 :: t)) < toLex (shift m y) := by
      conv_lhs at hy_gt => rw [← prependWord_periodicWord (0 :: t)]
      conv_rhs at hy_gt => rw [hy_split]
      exact (toLex_prependWord_lt_iff _).mp hy_gt
    have hsh_mem : shift m y ∈ holeShift (prependWord (0 :: t) b) b :=
      mapsTo_shift_holeShift _ _ m hy
    have hsh_le_ub : toLex (shift m y) ≤ toLex (prependWord (0 :: t) b) := by
      simpa using ((mem_holeShift_iff_of_zero_one hub0 hb0).mp hsh_mem).1 0 hsh0
    exact ⟨hsh_gt, hsh_le_ub⟩
  have hex_one : ∃ k : ℕ, shift ((k + 1) * m) z 0 = 1 := by
    by_contra! hall0
    have hiter : ∀ k : ℕ, toLex (periodicWord (0 :: t)) < toLex (shift (k * m) z) ∧
        toLex (shift (k * m) z) ≤ toLex (prependWord (0 :: t) b) ∧
        prefixList (shift (k * m) z) m = 0 :: t := by
      intro k
      induction k with
      | zero =>
        simp only [zero_mul, shift_zero]
        exact ⟨hn_gt, hz_le, (hstep z hz_mem hn_gt hz_le).1⟩
      | succ k ih =>
        have h1 := hstep (shift (k * m) z) (mapsTo_shift_holeShift _ _ _ hz_mem) ih.1 ih.2.1
        have hsh : shift m (shift (k * m) z) = shift ((k + 1) * m) z := by
          rw [← shift_add, Nat.succ_mul]
        have h0 : shift ((k + 1) * m) z 0 = 0 :=
          (fin2_eq_zero_or_one _).resolve_right (hall0 k)
        rw [← hsh] at h0
        have h2 := h1.2.2 h0
        rw [hsh] at h2
        exact ⟨h2.1, h2.2, (hstep _ (mapsTo_shift_holeShift _ _ _ hz_mem) h2.1 h2.2).1⟩
    have hz_eq : z = periodicWord (0 :: t) := by
      ext j
      have hm_pos : 0 < m := by simp [m]
      have hpref := (hiter (j / m)).2.2
      have hj_mod : j % m < (prefixList (shift (j / m * m) z) m).length := by
        rw [length_prefixList]; exact Nat.mod_lt j hm_pos
      have h1 : (prefixList (shift (j / m * m) z) m)[j % m]'hj_mod =
          (0 :: t)[j % m]'(Nat.mod_lt j hm_pos) := by simp [hpref]
      rw [getElem_prefixList, shift_apply, Nat.div_add_mod' j m] at h1
      rw [h1, periodicWord_apply_of_ne_nil hu_ne]
    exact hn_gt.ne' hz_eq
  classical
  let k := Nat.find hex_one
  have hk_one : shift ((k + 1) * m) z 0 = 1 := Nat.find_spec hex_one
  have hk_prev : ∀ j ≤ k, toLex (periodicWord (0 :: t)) < toLex (shift (j * m) z) ∧
      toLex (shift (j * m) z) ≤ toLex (prependWord (0 :: t) b) := by
    intro j
    induction j with
    | zero => intro _; simpa using ⟨hn_gt, hz_le⟩
    | succ j ih =>
      intro hjk
      have hj_lt : j < k := Nat.lt_of_succ_le hjk
      have hj_prev := ih hj_lt.le
      have h1 := hstep (shift (j * m) z) (mapsTo_shift_holeShift _ _ _ hz_mem)
        hj_prev.1 hj_prev.2
      have hsh : shift m (shift (j * m) z) = shift ((j + 1) * m) z := by
        rw [← shift_add, Nat.succ_mul]
      have h0 : shift ((j + 1) * m) z 0 = 0 :=
        (fin2_eq_zero_or_one _).resolve_right (Nat.find_min hex_one hj_lt)
      rw [← hsh] at h0
      have h2 := h1.2.2 h0
      rwa [hsh] at h2
  have hprev_k := hk_prev k le_rfl
  have hstep_k := hstep (shift (k * m) z) (mapsTo_shift_holeShift _ _ _ hz_mem) hprev_k.1 hprev_k.2
  have hsh_k : shift m (shift (k * m) z) = shift ((k + 1) * m) z := by
    rw [← shift_add, Nat.succ_mul]
  have hzk1_le_b : toLex (shift ((k + 1) * m) z) ≤ toLex b := hsh_k ▸ hstep_k.2.1
  have hzk1_mem : shift ((k + 1) * m) z ∈ holeShift (prependWord (0 :: t) b) b :=
    mapsTo_shift_holeShift _ _ _ hz_mem
  have hb_le_zk1 : toLex b ≤ toLex (shift ((k + 1) * m) z) := by
    simpa using ((mem_holeShift_iff_of_zero_one hub0 hb0).mp hzk1_mem).2 0 hk_one
  have hzk1_eq_b : shift ((k + 1) * m) z = b :=
    toLex_inj.mp (le_antisymm hzk1_le_b hb_le_zk1)
  have hzk_eq : shift (k * m) z = prependWord (0 :: t) b := by
    conv_lhs => rw [← prependWord_prefixList_shift (shift (k * m) z) m]
    rw [hstep_k.1, hsh_k, hzk1_eq_b]
  have hx_eq : x = prependWord (prefixList x (n + k * m)) (prependWord (0 :: t) b) := by
    conv_lhs => rw [← prependWord_prefixList_shift x (n + k * m)]
    rw [shift_add, hzk_eq]
  exact mem_iUnion.mpr ⟨prefixList x (n + k * m), hx_eq⟩

/-- For $\mathbf{a} \in 0\{0,1\}^\infty$ and $v \in 1\{0,1\}^*$,
$\Omega_{\mathbf{a}, v^\infty} \subseteq \Omega_{\mathbf{a}, v\mathbf{a}}$. -/
theorem holeShift_periodicWord_subset_prependWord_right {a : ℕ → Fin 2} (ha0 : a 0 = 0)
    {v : List (Fin 2)} (hv1 : ∃ t, v = 1 :: t) :
    holeShift a (periodicWord v) ⊆ holeShift a (prependWord v a) := by
  obtain ⟨t, rfl⟩ := hv1
  refine holeShift_mono le_rfl ?_
  conv_rhs => rw [← prependWord_periodicWord (1 :: t)]
  exact (toLex_prependWord_le_iff _).mpr (toLex_lt_of_zero_one ha0 (by simp)).le

/-- **One-sided prefix decomposition (right)**: for $\mathbf{a} \in 0\{0,1\}^\infty$ and
$v \in 1\{0,1\}^*$, every sequence in $\Omega_{\mathbf{a}, v\mathbf{a}} \setminus
\Omega_{\mathbf{a}, v^\infty}$ ends with $v\mathbf{a}$. -/
theorem holeShift_prependWord_sdiff_periodicWord_subset_right {a : ℕ → Fin 2} (ha0 : a 0 = 0)
    {v : List (Fin 2)} (hv1 : ∃ t, v = 1 :: t) :
    holeShift a (prependWord v a) \ holeShift a (periodicWord v) ⊆
      ⋃ w : List (Fin 2), {prependWord w (prependWord v a)} := by
  obtain ⟨t, rfl⟩ := hv1
  have hu0 : ∃ t', (1 :: t : List (Fin 2)).map flipBit = 0 :: t' := ⟨t.map flipBit, rfl⟩
  have hfa1 : flipSeq a 0 = 1 := by simp [ha0]
  have hv_ne : (1 :: t : List (Fin 2)) ≠ [] := List.cons_ne_nil 1 t
  intro x ⟨hx_va, hx_not⟩
  have hfx_in : flipSeq x ∈ holeShift (prependWord ((1 :: t).map flipBit) (flipSeq a)) (flipSeq a) \
      holeShift (periodicWord ((1 :: t).map flipBit)) (flipSeq a) := by
    rw [← flipSeq_prependWord, ← flipSeq_periodicWord hv_ne]
    exact ⟨mem_holeShift_flipSeq_iff.mpr hx_va, fun h ↦ hx_not (mem_holeShift_flipSeq_iff.mp h)⟩
  have hmem := holeShift_prependWord_sdiff_periodicWord_subset_left hu0 hfa1 hfx_in
  rw [mem_iUnion] at hmem
  rcases hmem with ⟨w, hw⟩
  rw [mem_singleton_iff] at hw
  have hw' : x = prependWord (w.map flipBit) (prependWord (1 :: t) a) := by
    rw [← flipSeq_flipSeq x, hw, flipSeq_prependWord, flipSeq_prependWord, flipSeq_flipSeq,
      List.map_map, show flipBit ∘ flipBit = id from funext flipBit_flipBit, List.map_id]
  exact mem_iUnion.mpr ⟨w.map flipBit, hw'⟩

/-- **Four-fold periodic inclusion chain**: for $u_0 \in 0\{0,1\}^*$ and $v_0 \in 1\{0,1\}^*$,
setting $u = u_0 v_0$ and $v = v_0 u_0$ yields
$\Omega_{u_0^\infty, v_0^\infty} \subseteq \Omega_{u^\infty, v^\infty} \subseteq
\Omega_{uv^\infty, vu^\infty} \subseteq \Omega_{u_0 v_0^\infty, v_0 u_0^\infty}$. -/
theorem holeShift_append_chain {u₀ v₀ : List (Fin 2)} (hu₀ : ∃ t, u₀ = 0 :: t)
    (hv₀ : ∃ t, v₀ = 1 :: t) :
    holeShift (periodicWord u₀) (periodicWord v₀) ⊆
        holeShift (periodicWord (u₀ ++ v₀)) (periodicWord (v₀ ++ u₀)) ∧
      holeShift (periodicWord (u₀ ++ v₀)) (periodicWord (v₀ ++ u₀)) ⊆
        holeShift (prependWord (u₀ ++ v₀) (periodicWord (v₀ ++ u₀)))
          (prependWord (v₀ ++ u₀) (periodicWord (u₀ ++ v₀))) ∧
      holeShift (prependWord (u₀ ++ v₀) (periodicWord (v₀ ++ u₀)))
          (prependWord (v₀ ++ u₀) (periodicWord (u₀ ++ v₀))) ⊆
        holeShift (prependWord u₀ (periodicWord v₀)) (prependWord v₀ (periodicWord u₀)) := by
  have h_left : ∀ {p q : List (Fin 2)}, (∃ t, p = 0 :: t) → (∃ t, q = 1 :: t) →
      toLex (periodicWord p) ≤ toLex (periodicWord (p ++ q)) := by
    rintro _ _ ⟨tp, rfl⟩ ⟨tq, rfl⟩
    rw [toLex_periodicWord_le_iff (List.cons_ne_nil 0 tp)]
    conv_rhs => rw [← prependWord_periodicWord ((0 :: tp) ++ (1 :: tq)), prependWord_append]
    refine (toLex_prependWord_le_iff _).mpr (toLex_lt_of_zero_one ?_ ?_).le
    · simp
    · rw [prependWord_apply_of_lt (by simp)]; rfl
  have h_right : ∀ {p q : List (Fin 2)}, (∃ t, p = 0 :: t) → (∃ t, q = 1 :: t) →
      toLex (periodicWord (q ++ p)) ≤ toLex (periodicWord q) := by
    rintro p q hp hq
    have hp_ne : p ≠ [] := by obtain ⟨t, rfl⟩ := hp; simp
    have hq_ne : q ≠ [] := by obtain ⟨t, rfl⟩ := hq; simp
    have hqp_ne : q ++ p ≠ [] := List.append_ne_nil_of_left_ne_nil hq_ne p
    rw [← toLex_flipSeq_le_iff, flipSeq_periodicWord hq_ne, flipSeq_periodicWord hqp_ne,
      List.map_append]
    refine h_left ?_ ?_
    · obtain ⟨t, rfl⟩ := hq; exact ⟨t.map flipBit, rfl⟩
    · obtain ⟨t, rfl⟩ := hp; exact ⟨t.map flipBit, rfl⟩
  have hu_le : toLex (periodicWord u₀) ≤ toLex (periodicWord (u₀ ++ v₀)) := h_left hu₀ hv₀
  have hv_le : toLex (periodicWord (v₀ ++ u₀)) ≤ toLex (periodicWord v₀) := h_right hu₀ hv₀
  have huv_lt : toLex (periodicWord (u₀ ++ v₀)) < toLex (periodicWord (v₀ ++ u₀)) := by
    obtain ⟨tu, rfl⟩ := hu₀
    obtain ⟨tv, rfl⟩ := hv₀
    exact toLex_lt_of_zero_one
      (periodicWord_apply_of_lt (by simp : 0 < ((0 :: tu) ++ 1 :: tv).length))
      (periodicWord_apply_of_lt (by simp : 0 < ((1 :: tv) ++ 0 :: tu).length))
  have hmid1 : toLex (periodicWord (u₀ ++ v₀)) ≤
      toLex (prependWord (u₀ ++ v₀) (periodicWord (v₀ ++ u₀))) := by
    conv_lhs => rw [← prependWord_periodicWord (u₀ ++ v₀)]
    exact (toLex_prependWord_le_iff _).mpr huv_lt.le
  have hmid2 : toLex (prependWord (v₀ ++ u₀) (periodicWord (u₀ ++ v₀))) ≤
      toLex (periodicWord (v₀ ++ u₀)) := by
    conv_rhs => rw [← prependWord_periodicWord (v₀ ++ u₀)]
    exact (toLex_prependWord_le_iff _).mpr huv_lt.le
  have hout1 : toLex (prependWord (u₀ ++ v₀) (periodicWord (v₀ ++ u₀))) ≤
      toLex (prependWord u₀ (periodicWord v₀)) := by
    rw [prependWord_append]
    conv_rhs => rw [← prependWord_periodicWord v₀]
    exact (toLex_prependWord_le_iff u₀).mpr ((toLex_prependWord_le_iff v₀).mpr hv_le)
  have hout2 : toLex (prependWord v₀ (periodicWord u₀)) ≤
      toLex (prependWord (v₀ ++ u₀) (periodicWord (u₀ ++ v₀))) := by
    rw [prependWord_append]
    conv_lhs => rw [← prependWord_periodicWord u₀]
    exact (toLex_prependWord_le_iff v₀).mpr ((toLex_prependWord_le_iff u₀).mpr hu_le)
  exact ⟨holeShift_mono hu_le hv_le, holeShift_mono hmid1 hmid2, holeShift_mono hout1 hout2⟩

private theorem toLex_prependWord_periodic_le_min_prefix {u : List (Fin 2)} (hu0 : ∃ t, u = 0 :: t)
    {b : ℕ → Fin 2} (hb0 : b 0 = 1) (hb_mem : b ∈ holeShift (periodicWord u) b) :
    ∃ u' : List (Fin 2), u' <+: u ∧ (∃ t, u' = 0 :: t) ∧
      leftExt (periodicWord u) b = periodicWord u' ∧
      toLex (prependWord u b) ≤ toLex (prependWord u' b) := by
  let a := periodicWord u
  have ha0 : a 0 = 0 := by
    obtain ⟨t, rfl⟩ := hu0
    exact periodicWord_apply_of_lt (by simp : 0 < (0 :: t : List (Fin 2)).length)
  have hu_pos : 1 ≤ u.length := by obtain ⟨t, rfl⟩ := hu0; simp
  have hab : toLex a < toLex b := toLex_lt_of_zero_one ha0 hb0
  have ha_pref : prefixList a u.length = u := prefixList_periodicWord_length
  have hex_P : ∃ m, 1 ≤ m ∧ m ≤ u.length ∧ leftExt a b = periodicWord (prefixList a m) := by
    have h := exists_le_leftExt_periodicWord (a₀ := a) (b := b) hu_pos (by
      rw [ha_pref]; exact hab.le)
    rwa [ha_pref] at h
  classical
  let m₀ := Nat.find hex_P
  obtain ⟨hm₀_pos, hm₀_le, hm₀_eq⟩ := Nat.find_spec hex_P
  have hm₀_min : ∀ k < m₀, ¬ (1 ≤ k ∧ k ≤ u.length ∧ leftExt a b = periodicWord (prefixList a k)) :=
    fun k hk ↦ Nat.find_min hex_P hk
  let u' := u.take m₀
  have hu'_pref : u' <+: u := List.take_prefix m₀ u
  have hu'_len : u'.length = m₀ := List.length_take_of_le hm₀_le
  have hu'_eq_pref : u' = prefixList a m₀ :=
    List.ext_getElem (by simp [hu'_len]) fun i hi1 _ ↦ by
      have hi : i < m₀ := by simpa [hu'_len] using hi1
      rw [List.getElem_take, getElem_prefixList]
      exact (periodicWord_apply_of_lt (hi.trans_le hm₀_le)).symm
  have hu'0 : ∃ t, u' = 0 :: t := by
    obtain ⟨t, rfl⟩ := hu0
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m₀ ≠ 0)
    exact ⟨t.take k, by simp [u', hk]⟩
  refine ⟨u', hu'_pref, hu'0, hm₀_eq.trans (congrArg periodicWord hu'_eq_pref.symm), ?_⟩
  by_contra! hgt
  have hnot_between : ¬ toLex a < toLex (prependWord u' b) := by
    intro ha_lt_u'b
    have hpre_u : ∀ j < u.length, (prependWord u' b) j = periodicWord u j :=
      prefix_eq_of_toLex_le_of_prefix_eq ha_lt_u'b.le hgt.le fun j hj ↦ by
        rw [periodicWord_apply_of_lt hj, prependWord_apply_of_lt hj]
    have hsplit : prependWord u' b = prependWord u (shift (u.length - m₀) b) := by
      conv_lhs => rw [← prependWord_prefixList_shift (prependWord u' b) u.length]
      have hp : prefixList (prependWord u' b) u.length = u :=
        List.ext_getElem (by simp) fun j _ hj2 ↦ by
          rw [getElem_prefixList, hpre_u j hj2, periodicWord_apply_of_lt hj2]
      have hs : shift u.length (prependWord u' b) = shift (u.length - m₀) b := by
        rw [shift_prependWord_of_le (by rw [hu'_len]; exact hm₀_le), hu'_len]
      rw [hp, hs]
    rw [hsplit] at ha_lt_u'b hgt
    have h1 : toLex (periodicWord u) < toLex (shift (u.length - m₀) b) := by
      rw [← toLex_prependWord_lt_iff u, prependWord_periodicWord u]
      exact ha_lt_u'b
    have h2 := (toLex_prependWord_lt_iff u).mp hgt
    exact hb_mem (u.length - m₀) ⟨h1, h2⟩
  have hu'b_le_a : toLex (prependWord u' b) ≤ toLex a := not_toLex_lt_iff.mp hnot_between
  have hl_lt_u'b : toLex (leftExt a b) < toLex (prependWord u' b) := by
    rw [hm₀_eq, ← hu'_eq_pref]
    conv_lhs => rw [← prependWord_periodicWord u']
    refine (toLex_prependWord_lt_iff u').mpr (toLex_lt_of_zero_one ?_ hb0)
    obtain ⟨t, htu'⟩ := hu'0
    rw [htu']
    exact periodicWord_apply_of_lt (by simp : 0 < (0 :: t : List (Fin 2)).length)
  have hu'b_notMem : prependWord u' b ∉ holeShift a b := fun hmem ↦
    hl_lt_u'b.not_ge (le_toLex_leftExt hmem hu'b_le_a)
  simp only [mem_holeShift_iff, not_forall, not_not] at hu'b_notMem
  rcases hu'b_notMem with ⟨k, hk_gt, hk_lt⟩
  have hk_lt_m₀ : k < m₀ := by
    by_contra! hge
    have hge' : u'.length ≤ k := by rw [hu'_len]; exact hge
    rw [shift_prependWord_of_le hge'] at hk_gt hk_lt
    exact hb_mem (k - u'.length) ⟨hk_gt, hk_lt⟩
  have hk_pos : 1 ≤ k := by
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [shift_zero] at hk_gt; exact (hk_gt.not_ge hu'b_le_a).elim
    · omega
  have hk_lt_len : k < u'.length := by rwa [hu'_len]
  rw [shift_prependWord_of_lt hk_lt_len] at hk_gt hk_lt
  have hak_zero : u'[k]'hk_lt_len = 0 := by
    rcases fin2_eq_zero_or_one (u'[k]'hk_lt_len) with h0 | h1
    · exact h0
    · exfalso
      have hl_mem : periodicWord u' ∈ holeShift a b := by
        rw [hu'_eq_pref, ← hm₀_eq]; exact leftExt_mem_holeShift a b
      have hsh_l1 : shift k (periodicWord u') 0 = 1 := by
        rw [shift_apply, add_zero, periodicWord_apply_of_lt hk_lt_len, h1]
      have hb_le_shl : toLex b ≤ toLex (shift k (periodicWord u')) := by
        simpa using ((mem_holeShift_iff_of_zero_one ha0 hb0).mp hl_mem).2 k hsh_l1
      have hshl_eq : shift k (periodicWord u') = prependWord (u'.drop k) (periodicWord u') := by
        conv_lhs => rw [← prependWord_periodicWord u', shift_prependWord_of_lt hk_lt_len]
      have hshl_lt : toLex (shift k (periodicWord u')) < toLex (prependWord (u'.drop k) b) := by
        rw [hshl_eq, toLex_prependWord_lt_iff]
        obtain ⟨t, htu'⟩ := hu'0
        exact toLex_lt_of_zero_one
          (by rw [htu']; exact periodicWord_apply_of_lt (by simp)) hb0
      exact (hk_lt.trans_le hb_le_shl).not_gt hshl_lt
  have hu'_get : ∀ j (hj : j < u'.length), u'[j]'hj = a j := fun j hj ↦ by
    have hj_m : j < m₀ := by rwa [← hu'_len]
    simpa [u', List.getElem_take] using
      (periodicWord_apply_of_lt (hj_m.trans_le hm₀_le)).symm
  have hsh_u'b_le_sha : toLex (prependWord (u'.drop k) b) ≤ toLex (shift k a) := by
    have hp1 : prefixList (prependWord u' b) k = prefixList a k :=
      List.ext_getElem (by simp) fun j _ hj2 ↦ by
        have hj : j < k := by simpa using hj2
        rw [getElem_prefixList, getElem_prefixList, prependWord_apply_of_lt (hj.trans hk_lt_len)]
        exact hu'_get j (hj.trans hk_lt_len)
    have hs1 := prependWord_prefixList_shift (prependWord u' b) k
    have hs2 := prependWord_prefixList_shift a k
    rw [← hs1, ← hs2, hp1, toLex_prependWord_le_iff, shift_prependWord_of_lt hk_lt_len] at hu'b_le_a
    exact hu'b_le_a
  have hsha_lt_b : toLex (shift k a) < toLex b := by
    refine toLex_lt_of_zero_one ?_ hb0
    rw [shift_apply, add_zero]
    exact (hu'_get k hk_lt_len).symm.trans hak_zero
  have ha_lt_sha : toLex a < toLex (shift k a) := hk_gt.trans_le hsh_u'b_le_sha
  have heq_k := holeShift_eq_periodicWord_left hk_pos ha_lt_sha hsha_lt_b
  have hk_ne : prefixList a k ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
  have hper_lt : toLex (periodicWord (prefixList a k)) < toLex a := by
    rw [toLex_periodicWord_lt_iff hk_ne]
    conv_rhs => rw [← prependWord_prefixList_shift a k]
    exact (toLex_prependWord_lt_iff _).mpr ha_lt_sha
  have hl_eq_k : leftExt (periodicWord (prefixList a k)) b = leftExt a b :=
    leftExt_eq_of_holeShift_eq hper_lt.le hab heq_k.symm
  obtain ⟨m₁, hm₁_pos, hm₁_le, hm₁_eq⟩ := exists_le_leftExt_periodicWord hk_pos
    (hper_lt.le.trans hab.le)
  exact hm₀_min m₁ (hm₁_le.trans_lt hk_lt_m₀)
    ⟨hm₁_pos, hm₁_le.trans (hk_lt_m₀.le.trans hm₀_le), hl_eq_k.symm.trans hm₁_eq⟩

/-- **Prefix reduction for periodic pairs**: for $u \in 0\{0,1\}^*$ and $v \in 1\{0,1\}^*$,
there exist prefixes $\tilde{u}$ of $u$ ($\tilde{u} \in 0\{0,1\}^*$) and $\tilde{v}$ of $v$
($\tilde{v} \in 1\{0,1\}^*$) with $(\tilde{u}^\infty, \tilde{v}^\infty) \in W$ and
$\Omega_{\tilde{u}^\infty, \tilde{v}^\infty} = \Omega_{u^\infty, v^\infty} \subseteq
\Omega_{uv^\infty, vu^\infty} \subseteq
\Omega_{\tilde{u}\tilde{v}^\infty, \tilde{v}\tilde{u}^\infty}$. -/
theorem exists_prefix_holeShift_chain {u v : List (Fin 2)} (hu0 : ∃ t, u = 0 :: t)
    (hv1 : ∃ t, v = 1 :: t) :
    ∃ u' v' : List (Fin 2),
      u' <+: u ∧ v' <+: v ∧ (∃ t, u' = 0 :: t) ∧ (∃ t, v' = 1 :: t) ∧
      (periodicWord u', periodicWord v') ∈ admissiblePairs ∧
      holeShift (periodicWord u') (periodicWord v') =
        holeShift (periodicWord u) (periodicWord v) ∧
      holeShift (periodicWord u) (periodicWord v) ⊆
        holeShift (prependWord u (periodicWord v)) (prependWord v (periodicWord u)) ∧
      holeShift (prependWord u (periodicWord v)) (prependWord v (periodicWord u)) ⊆
        holeShift (prependWord u' (periodicWord v')) (prependWord v' (periodicWord u')) := by
  have ha0 : periodicWord u 0 = 0 := by
    obtain ⟨t, rfl⟩ := hu0
    exact periodicWord_apply_of_lt (by simp)
  have hb0 : periodicWord v 0 = 1 := by
    obtain ⟨t, rfl⟩ := hv1
    exact periodicWord_apply_of_lt (by simp)
  have hab : toLex (periodicWord u) < toLex (periodicWord v) := toLex_lt_of_zero_one ha0 hb0
  let b' := rightExt (periodicWord u) (periodicWord v)
  have hb'0 : b' 0 = 1 := rightExt_zero_of_one hb0
  have hb'_ge : toLex (periodicWord v) ≤ toLex b' := toLex_le_rightExt _ _
  have heq_ab' : holeShift (periodicWord u) b' = holeShift (periodicWord u) (periodicWord v) := by
    refine Subset.antisymm (holeShift_mono le_rfl hb'_ge) fun x hx ↦ ?_
    rw [mem_holeShift_iff_le_or_le]
    intro n
    rcases mem_holeShift_iff_le_or_le.mp hx n with hle | hge
    · exact .inl hle
    · exact .inr (toLex_rightExt_le (mapsTo_shift_holeShift _ _ n hx) hge)
  have hb'_mem : b' ∈ holeShift (periodicWord u) b' :=
    heq_ab'.symm ▸ rightExt_mem_holeShift (periodicWord u) (periodicWord v)
  obtain ⟨u', hu'_pref, hu'0, hl_eq', hu'_ineq⟩ :=
    toLex_prependWord_periodic_le_min_prefix hu0 hb'0 hb'_mem
  have hl_eq : leftExt (periodicWord u) (periodicWord v) = periodicWord u' := by
    have h1 : leftExt (periodicWord u) b' = leftExt (periodicWord u) (periodicWord v) := by
      rw [leftExt_def, leftExt_def, heq_ab']
    exact h1 ▸ hl_eq'
  have hu_ub' : toLex (prependWord u (periodicWord v)) ≤ toLex (prependWord u' b') :=
    ((toLex_prependWord_le_iff u).mpr hb'_ge).trans hu'_ineq
  let a' := leftExt (periodicWord u) (periodicWord v)
  have hfa'1 : flipSeq a' 0 = 1 := by simp [a', leftExt_zero_of_zero ha0]
  have hv_ne : v ≠ [] := by obtain ⟨t, rfl⟩ := hv1; simp
  have hfv0 : ∃ t, v.map flipBit = 0 :: t := by
    obtain ⟨t, rfl⟩ := hv1; exact ⟨t.map flipBit, rfl⟩
  have ha'_le : toLex a' ≤ toLex (periodicWord u) := toLex_leftExt_le _ _
  have heq_a'b : holeShift a' (periodicWord v) = holeShift (periodicWord u) (periodicWord v) := by
    refine Subset.antisymm (holeShift_mono ha'_le le_rfl) fun x hx ↦ ?_
    rw [mem_holeShift_iff_le_or_le]
    intro n
    rcases mem_holeShift_iff_le_or_le.mp hx n with hle | hge
    · exact .inl (le_toLex_leftExt (mapsTo_shift_holeShift _ _ n hx) hle)
    · exact .inr hge
  have hfa'_mem : flipSeq a' ∈ holeShift (periodicWord (v.map flipBit)) (flipSeq a') := by
    rw [← flipSeq_periodicWord hv_ne, mem_holeShift_flipSeq_iff, heq_a'b]
    exact leftExt_mem_holeShift _ _
  obtain ⟨fv', hfv'_pref, hfv'0, hfl_eq', hfv'_ineq⟩ :=
    toLex_prependWord_periodic_le_min_prefix hfv0 hfa'1 hfa'_mem
  let v' := fv'.map flipBit
  have hv'_pref : v' <+: v := by
    simpa [v', List.map_map, show flipBit ∘ flipBit = id from funext flipBit_flipBit] using
      hfv'_pref.map flipBit
  have hv'1 : ∃ t, v' = 1 :: t := by
    obtain ⟨t, hft⟩ := hfv'0
    exact ⟨t.map flipBit, by simp [v', hft]⟩
  have hfv'_ne : fv' ≠ [] := by obtain ⟨t, hft⟩ := hfv'0; simp [hft]
  have hr_eq : rightExt (periodicWord u) (periodicWord v) = periodicWord v' := by
    have h1 : leftExt (flipSeq (periodicWord v)) (flipSeq a') = periodicWord fv' := by
      rwa [← flipSeq_periodicWord hv_ne] at hfl_eq'
    have h2 : rightExt a' (periodicWord v) = periodicWord v' := by
      rw [← flipSeq_inj, flipSeq_rightExt, h1]
      have hmap_v' : flipSeq (periodicWord fv') = periodicWord v' :=
        flipSeq_periodicWord hfv'_ne
      rw [← flipSeq_inj, flipSeq_flipSeq] at hmap_v'
      exact hmap_v'
    have h3 : rightExt a' (periodicWord v) = rightExt (periodicWord u) (periodicWord v) := by
      rw [rightExt_def, rightExt_def, heq_a'b]
    exact h3.symm.trans h2
  have hv'_va : toLex (prependWord v' a') ≤ toLex (prependWord v (periodicWord u)) := by
    have h1 : toLex (prependWord v a') ≤ toLex (prependWord v (periodicWord u)) :=
      (toLex_prependWord_le_iff v).mpr ha'_le
    have h2 : toLex (prependWord v' a') ≤ toLex (prependWord v a') := by
      rw [← toLex_flipSeq_le_iff, flipSeq_prependWord, flipSeq_prependWord]
      have hmap_v' : v'.map flipBit = fv' := by
        simp [v', List.map_map, show flipBit ∘ flipBit = id from funext flipBit_flipBit]
      rw [hmap_v']
      exact hfv'_ineq
    exact h2.trans h1
  have hmid1 : toLex (periodicWord u) ≤ toLex (prependWord u (periodicWord v)) := by
    conv_lhs => rw [← prependWord_periodicWord u]
    exact (toLex_prependWord_le_iff u).mpr hab.le
  have hmid2 : toLex (prependWord v (periodicWord u)) ≤ toLex (periodicWord v) := by
    conv_rhs => rw [← prependWord_periodicWord v]
    exact (toLex_prependWord_le_iff v).mpr hab.le
  refine ⟨u', v', hu'_pref, hv'_pref, hu'0, hv'1, ?_, ?_,
    holeShift_mono hmid1 hmid2, ?_⟩
  · rw [← hl_eq, ← hr_eq]
    exact leftExt_rightExt_mem_admissiblePairs ha0 hb0
  · rw [← hl_eq, ← hr_eq, holeShift_leftExt_rightExt]
  · change toLex (prependWord u (periodicWord v)) ≤
      toLex (prependWord u' (rightExt (periodicWord u) (periodicWord v))) at hu_ub'
    change toLex (prependWord v' (leftExt (periodicWord u) (periodicWord v))) ≤
      toLex (prependWord v (periodicWord u)) at hv'_va
    rw [hr_eq] at hu_ub'
    rw [hl_eq] at hv'_va
    exact holeShift_mono hu_ub' hv'_va

end Papers.arxiv_2509_04227
