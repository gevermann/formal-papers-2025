module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Liu, "Descent sets of cyclic
   permutations in types B and D", arXiv:2508.02432, https://arxiv.org/abs/2508.02432. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2508_02432.SwapStructural

/-!
# Post-Swap Descent Analysis and Order/Swap Descent Invariants (Lemmas 3.19–3.24)

This module proves the post-swap evaluation properties for `alg1While2WithPairs` / `alg1While2`,
the boundary invariant `ForBoundaryInv`, and Lemmas 3.19–3.24 (`\label{lem:removeddescent}`
through `\label{lem:OP4}`) from Section 3.2 of Kevin Liu, *Descent sets of cyclic permutations in
types B and D* (`arXiv:2508.02432`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2508.02432».evalSigned_res_z`,
  `Papers.«arxiv-2508.02432».evalSigned_res_zpe`,
  `Papers.«arxiv-2508.02432».evalSigned_res_of_mem_later_swap`,
  `Papers.«arxiv-2508.02432».abs_sub_evalSigned_res_le_one_of_not_swapped`,
  `Papers.«arxiv-2508.02432».step_swap_of_evalSigned_res_ne`: exact post-swap one-line
  evaluation identities and bounded-perturbation lemmas.
- `Papers.«arxiv-2508.02432».rem_descent_one`: Lemma 3.19 (`\label{lem:removeddescent}`).
- `Papers.«arxiv-2508.02432».ForBoundaryInv`,
  `Papers.«arxiv-2508.02432».not_sigma_between_of_whileState`: boundary invariant and Lemma 3.20
  (`\label{lem:epsilon_orders}`).
- `Papers.«arxiv-2508.02432».evalSigned_zme_lt_zpe_of_forBoundaryInv`,
  `Papers.«arxiv-2508.02432».rem_descent_two_a`,
  `Papers.«arxiv-2508.02432».rem_descent_two_b`: Lemma 3.21 (`\label{lem:removeddescent2}`).
- `Papers.«arxiv-2508.02432».rem_descent_three_a`,
  `Papers.«arxiv-2508.02432».rem_descent_three_b`: Lemma 3.22 (`\label{lem:removeddescent3}`).
- `Papers.«arxiv-2508.02432».sp_descents_of_orderProperties`,
  `Papers.«arxiv-2508.02432».swapProperties_of_orderProperties`: Lemma 3.23 (`\label{lem:SP4}`).
- `Papers.«arxiv-2508.02432».op_descents_after_whileStep`,
  `Papers.«arxiv-2508.02432».orderProperties_after_whileStep`: Lemma 3.24 (`\label{lem:OP4}`).

## Source correspondence

- `main.tex` (`arXiv:2508.02432`), Section 3.2, lines 620–706.
-/

public section

namespace Papers.arxiv_2508_02432

section PrivateHelpers

private lemma ite_true_eq {α : Sort*} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := by split_ifs; rfl
private lemma ite_false_eq {α : Sort*} {P : Prop} [Decidable P] {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by split_ifs; rfl
private lemma mk_mem_allPositions {cs : List (List ℤ)} {i r : ℕ} (hi : i < cs.length)
    (hr : r < (cs.getD i []).length) : (i, r) ∈ allPositions cs :=
  (mem_allPositions_iff cs (i, r)).mpr ⟨hi, hr⟩
private lemma cycle_len_pos {n : ℕ} {cs : List (List ℤ)} (hcd : IsCycleDecomp n cs) {k : ℕ}
    (hk : k < cs.length) : 0 < (cs.getD k []).length := by
  rw [List.length_pos_iff, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
    Option.getD_some]; exact hcd.1 cs[k] (List.getElem_mem hk)
private lemma cycle_len_le {n : ℕ} {cs : List (List ℤ)} (hcd : IsCycleDecomp n cs) (j : ℕ) :
    (cs.getD j []).length ≤ n := by
  by_cases hj : j < cs.length
  · rw [show cs.getD j [] = cs[j] by simp [List.getD_eq_getElem?_getD, hj], ← hcd.2.2.1]
    exact List.Sublist.length_le (List.sublist_flatten_of_mem (List.getElem_mem hj))
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj)]
private lemma isLastPos_last {n : ℕ} {cs : List (List ℤ)} (hcd : IsCycleDecomp n cs) {i : ℕ}
    (hi : i < cs.length) : IsLastPos cs (i, (cs.getD i []).length - 1) :=
  ⟨mk_mem_allPositions hi (Nat.sub_lt (cycle_len_pos hcd hi) Nat.zero_lt_one),
    by dsimp; have := cycle_len_pos hcd hi; omega⟩
private lemma entryAt_last {n : ℕ} {cs : List (List ℤ)} (hcd : IsCycleDecomp n cs) {i : ℕ}
    (hi : i < cs.length) : entryAt cs (i, (cs.getD i []).length - 1) = cycleLast cs i :=
  entryAt_of_isLastPos (isLastPos_last hcd hi)
private lemma entryAt_natAbs_bds {n : ℕ} {cs : List (List ℤ)} (hcd : IsCycleDecomp n cs)
    {p : ℕ × ℕ} (hp : p ∈ allPositions cs) :
    1 ≤ (entryAt cs p).natAbs ∧ (entryAt cs p).natAbs ≤ n :=
  hcd.2.2.2 _ (by rw [← map_entryAt_allPositions]; exact List.mem_map_of_mem hp)
private lemma cycleLast_natAbs_bds {n : ℕ} {cs : List (List ℤ)} (hcd : IsCycleDecomp n cs) {i : ℕ}
    (hi : i < cs.length) : 1 ≤ (cycleLast cs i).natAbs ∧ (cycleLast cs i).natAbs ≤ n :=
  entryAt_last hcd hi ▸ entryAt_natAbs_bds hcd (isLastPos_last hcd hi).1
private lemma evalSigned_entryAt_natAbs {n : ℕ} {cs : List (List ℤ)} (hcd : IsCycleDecomp n cs)
    {p : ℕ × ℕ} (hp : p ∈ allPositions cs) :
    evalSigned (cycleDecompToSignedPerm n cs) (entryAt cs p).natAbs = nextAtPos cs p := by
  have hb := entryAt_natAbs_bds hcd hp
  rw [evalSigned_cycleDecompToSignedPerm hcd hb.1 hb.2, cycleNextVal_entryAt hcd hp]
private lemma evalSigned_cycleLast {n : ℕ} {cs : List (List ℤ)} (hcd : IsCycleDecomp n cs) {i : ℕ}
    (hi : i < cs.length) :
    evalSigned (cycleDecompToSignedPerm n cs) (cycleLast cs i).natAbs = cycleHead cs i := by
  have hp := isLastPos_last hcd hi
  rw [← entryAt_last hcd hi, evalSigned_entryAt_natAbs hcd hp.1, nextAtPos_of_isLastPos hp]
private lemma inj_pos_of_natAbs_eq' {n : ℕ} {cs : List (List ℤ)} (hcd : IsCycleDecomp n cs)
    {p₁ p₂ : ℕ × ℕ} (hp₁ : p₁ ∈ allPositions cs) (hp₂ : p₂ ∈ allPositions cs)
    (heq : (entryAt cs p₁).natAbs = (entryAt cs p₂).natAbs) : p₁ = p₂ :=
  ((List.nodup_map_iff_inj_on (nodup_allPositions cs)).mp
    (by simpa [← map_entryAt_allPositions, List.map_map] using hcd.2.1)) p₁ hp₁ p₂ hp₂ heq
private lemma evalSigned_natAbs_bds {m : ℕ} (τ : SignedPerm m) {a : ℕ} (ha1 : 1 ≤ a)
    (ham : a ≤ m) : 1 ≤ (evalSigned τ a).natAbs ∧ (evalSigned τ a).natAbs ≤ m := by
  rw [evalSigned_of_mem ha1 ham, SignedPerm.natAbs_signedVal]; exact ⟨by omega, by omega⟩
private lemma evalSigned_ne_of_ne' {m : ℕ} (τ : SignedPerm m) {a b : ℕ} (ha1 : 1 ≤ a)
    (ham : a ≤ m) (hb1 : 1 ≤ b) (hbm : b ≤ m) (hab : a ≠ b) :
    evalSigned τ a ≠ evalSigned τ b := by
  rw [evalSigned_of_mem ha1 ham, evalSigned_of_mem hb1 hbm]; intro heq
  have h := congrArg Int.natAbs heq; simp only [SignedPerm.natAbs_signedVal] at h
  have : a - 1 = b - 1 := congrArg Fin.val (τ.perm.injective (Fin.ext (Nat.succ.inj h))); omega
private def nextPos (cs : List (List ℤ)) (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.2 + 1 < (cs.getD p.1 []).length then (p.1, p.2 + 1) else (p.1, 0)
private lemma nextPos_spec {n : ℕ} {cs : List (List ℤ)} (hcd : IsCycleDecomp n cs)
    {p : ℕ × ℕ} (hp : p ∈ allPositions cs) :
    nextPos cs p ∈ allPositions cs ∧ (nextPos cs p).1 = p.1 ∧
      nextAtPos cs p = entryAt cs (nextPos cs p) := by
  have hi := ((mem_allPositions_iff cs p).mp hp).1; dsimp only [nextPos]
  rcases isLastPos_or_isNonLastPos hp with hl | hnl
  · rw [ite_false_eq (by have := hl.2; omega)]
    exact ⟨mk_mem_allPositions hi (cycle_len_pos hcd hi), rfl, nextAtPos_of_isLastPos hl⟩
  · rw [ite_true_eq hnl.2]
    exact ⟨mk_mem_allPositions hi hnl.2, rfl, nextAtPos_of_isNonLastPos hnl⟩
private lemma evalSigned_eq_entryAt_nextPos {n : ℕ} {cs : List (List ℤ)}
    (hcd : IsCycleDecomp n cs) {p : ℕ × ℕ} (hp : p ∈ allPositions cs) {a : ℕ}
    (ha : (entryAt cs p).natAbs = a) :
    evalSigned (cycleDecompToSignedPerm n cs) a = entryAt cs (nextPos cs p) := by
  rw [← ha, evalSigned_entryAt_natAbs hcd hp, (nextPos_spec hcd hp).2.2]
private lemma prev_of_nextPos_eq {n : ℕ} {cs : List (List ℤ)} (hcd : IsCycleDecomp n cs)
    {p : ℕ × ℕ} (hp : p ∈ allPositions cs) {i r : ℕ} (hnext : nextPos cs p = (i, r)) :
    p.1 = i ∧ ((r = 0 ∧ p = (i, (cs.getD i []).length - 1)) ∨
      (0 < r ∧ p = (i, r - 1) ∧ IsNonLastPos cs p)) := by
  have hi := ((mem_allPositions_iff cs p).mp hp).1; dsimp only [nextPos] at hnext
  rcases isLastPos_or_isNonLastPos hp with hl | hnl
  · rw [ite_false_eq (by have := hl.2; omega)] at hnext; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hnext
    have := hl.2; have := cycle_len_pos hcd hi; exact ⟨rfl, Or.inl ⟨rfl, Prod.ext rfl (by omega)⟩⟩
  · rw [ite_true_eq hnl.2] at hnext; obtain ⟨rfl, hr⟩ := Prod.mk.inj hnext
    exact ⟨rfl, Or.inr ⟨by omega, Prod.ext rfl (by omega), hnl⟩⟩
private lemma sign_mul_add_eps_eq {z ε : ℤ} (hz : z ≠ 0) (hε : ε = -1 ∨ ε = 1)
    (hze : 1 ≤ (z + ε).natAbs) : z.sign * ((z + ε).natAbs : ℤ) = z + ε := by
  rcases lt_or_gt_of_ne hz with h | h <;>
    [rw [Int.sign_eq_neg_one_of_neg h]; rw [Int.sign_eq_one_of_pos h]] <;>
    rcases hε with rfl | rfl <;> omega
private lemma swapAbsVal_left {ax ay : ℕ} (hax : 1 ≤ ax) (hay : 1 ≤ ay) {w : ℤ}
    (hw : w.natAbs = ax) :
    swapAbsVal ax ay w = w.sign * (ay : ℤ) ∧ (swapAbsVal ax ay w).natAbs = ay :=
  ⟨by rw [swapAbsVal_def, ite_true_eq hw], by rw [natAbs_swapAbsVal hax hay, ite_true_eq hw]⟩
private lemma swapAbsVal_right {ax ay : ℕ} (hax : 1 ≤ ax) (hay : 1 ≤ ay) {w : ℤ}
    (hne : ay ≠ ax) (hw : w.natAbs = ay) :
    swapAbsVal ax ay w = w.sign * (ax : ℤ) ∧ (swapAbsVal ax ay w).natAbs = ax :=
  ⟨by rw [swapAbsVal_def, ite_false_eq (hw.symm ▸ hne), ite_true_eq hw],
   by rw [natAbs_swapAbsVal hax hay, ite_false_eq (hw.symm ▸ hne), ite_true_eq hw]⟩
private lemma abs_sub_swapAbsVal_le_one {ax ay : ℕ} {w : ℤ}
    (hdiff : ax + 1 = ay ∨ ay + 1 = ax) : |swapAbsVal ax ay w - w| ≤ 1 := by
  rw [swapAbsVal_def]; rcases lt_trichotomy w 0 with h | rfl | h <;> split_ifs <;>
    simp_all [Int.sign_eq_neg_one_of_neg, Int.sign_eq_one_of_pos, abs_le] <;> omega
private lemma consec_of_min_bds {n : ℕ} {z ε : ℤ} (hz1 : 1 ≤ z.natAbs) (hzn : z.natAbs ≤ n)
    (hε : ε = -1 ∨ ε = 1)
    (hbds : 1 ≤ min z.natAbs (z + ε).natAbs ∧ min z.natAbs (z + ε).natAbs ≤ n - 1) :
    (1 ≤ (z + ε).natAbs ∧ (z + ε).natAbs ≤ n) ∧
      (z.natAbs + 1 = (z + ε).natAbs ∨ (z + ε).natAbs + 1 = z.natAbs) ∧
      (z + ε).natAbs ≠ z.natAbs := by
  rcases hε with rfl | rfl <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> omega
private lemma zme_bds_of_min_bds {n : ℕ} {z ε : ℤ} (hz1 : 1 ≤ z.natAbs) (hzn : z.natAbs ≤ n)
    (hε : ε = -1 ∨ ε = 1)
    (hbds : 1 ≤ min z.natAbs (z - ε).natAbs ∧ min z.natAbs (z - ε).natAbs ≤ n - 1) :
    (1 ≤ (z - ε).natAbs ∧ (z - ε).natAbs ≤ n) ∧
      (z.natAbs + 1 = (z - ε).natAbs ∨ (z - ε).natAbs + 1 = z.natAbs) ∧
      (z - ε).natAbs ≠ z.natAbs ∧ (z - ε).natAbs ≠ (z + ε).natAbs := by
  have hneg : -ε = -1 ∨ -ε = 1 := by rcases hε with rfl | rfl <;> simp
  obtain ⟨h1, h2, h3⟩ := consec_of_min_bds hz1 hzn hneg (by simpa [sub_eq_add_neg] using hbds)
  simp only [← sub_eq_add_neg] at h1 h2 h3
  refine ⟨h1, h2, h3, by rcases hε with rfl | rfl <;> omega⟩
private lemma z2e_bds_of_min_bds {n : ℕ} {z ε : ℤ}
    (hzpe1 : 1 ≤ (z + ε).natAbs) (hzpen : (z + ε).natAbs ≤ n) (hε : ε = -1 ∨ ε = 1)
    (hbds : 1 ≤ min (z + ε).natAbs (z + 2 * ε).natAbs ∧
      min (z + ε).natAbs (z + 2 * ε).natAbs ≤ n - 1) :
    (1 ≤ (z + 2 * ε).natAbs ∧ (z + 2 * ε).natAbs ≤ n) ∧
      ((z + ε).natAbs + 1 = (z + 2 * ε).natAbs ∨ (z + 2 * ε).natAbs + 1 = (z + ε).natAbs) ∧
      (z + 2 * ε).natAbs ≠ z.natAbs ∧ (z + 2 * ε).natAbs ≠ (z + ε).natAbs := by
  obtain ⟨h1, h2, h3⟩ := consec_of_min_bds hzpe1 hzpen hε
    (by simpa [two_mul, add_assoc] using hbds)
  simp only [add_assoc, ← two_mul] at h1 h2 h3
  refine ⟨h1, h2, by rcases hε with rfl | rfl <;> omega, h3⟩
private lemma sign_eq_of_abs_diff_le_one {u v : ℤ} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : |u - v| ≤ 1) : u.sign = v.sign := by
  rw [abs_le] at h; rcases lt_trichotomy u 0 with _ | rfl | _ <;>
    rcases lt_trichotomy v 0 with _ | rfl | _ <;>
    simp_all [Int.sign_eq_neg_one_of_neg, Int.sign_eq_one_of_pos] <;> omega
private lemma le_add_one_of_sign_eq {u v : ℤ} (hu : u ≠ 0) (hv : v ≠ 0) (hs : u.sign = v.sign)
    (hd : u.natAbs + 1 = v.natAbs ∨ v.natAbs + 1 = u.natAbs) : v ≤ u + 1 := by
  rcases lt_trichotomy u 0 with _ | rfl | _ <;> rcases lt_trichotomy v 0 with _ | rfl | _ <;>
    simp_all [Int.sign_eq_neg_one_of_neg, Int.sign_eq_one_of_pos] <;> omega
private lemma not_mem_desSymmDiff_pair_iff {n : ℕ} {π : SignedPerm (n + 1)} {σ : SignedPerm n}
    {a b : ℕ} (ha1 : 1 ≤ a) (han : a ≤ n) (hb1 : 1 ≤ b) (hbn : b ≤ n)
    (hdiff : a + 1 = b ∨ b + 1 = a) : min a b ∉ desSymmDiff π σ ↔
      (evalSigned π a < evalSigned π b ↔ evalSigned σ a < evalSigned σ b) := by
  rw [mem_desSymmDiff_iff, mem_descentSet_iff, mem_descentSet_iff]
  have hp_ne := evalSigned_ne_of_ne' π ha1 (by omega) hb1 (by omega) (by omega)
  have hs_ne := evalSigned_ne_of_ne' σ ha1 han hb1 hbn (by omega)
  simp only [show min a b < n by omega, show min a b < n + 1 by omega, true_and]
  rcases hdiff with rfl | rfl
  · rw [Nat.min_eq_left (Nat.le_succ a)]
    rcases lt_or_gt_of_ne hp_ne with h1 | h1 <;>
      rcases lt_or_gt_of_ne hs_ne with h2 | h2 <;> simp [h1, h2, lt_asymm]
  · rw [Nat.min_eq_right (Nat.le_succ b)]; tauto
private lemma res_props {n : ℕ} {cs : List (List ℤ)} (hcd : IsCycleDecomp n cs)
    (π : SignedPerm (n + 1)) (j fuel ax ay : ℕ) :
    let cs' := (alg1While2WithPairs n π j fuel cs ax ay).1
    IsCycleDecomp n cs' ∧ cs'.length = cs.length ∧
      (∀ i, (cs'.getD i []).length = (cs.getD i []).length) ∧
      allPositions cs' = allPositions cs :=
  ⟨isCycleDecomp_alg1While2WithPairs hcd ax ay, length_alg1While2WithPairs n π j fuel cs ax ay,
   length_getD_alg1While2WithPairs n π j fuel cs ax ay,
   allPositions_alg1While2WithPairs n π j fuel cs ax ay⟩
private lemma false_of_isLastPos_eq_isNonLastPos {n : ℕ} {cs : List (List ℤ)}
    (hcd : IsCycleDecomp n cs) {p₁ p₂ : ℕ × ℕ} (hl : IsLastPos cs p₁)
    (hnl : IsNonLastPos cs p₂) (heq : (entryAt cs p₁).natAbs = (entryAt cs p₂).natAbs) :
    False := not_isLastPos_and_isNonLastPos ⟨inj_pos_of_natAbs_eq' hcd hl.1 hnl.1 heq ▸ hl, hnl⟩
private lemma lastPos_fst_ne {n : ℕ} {cs : List (List ℤ)} (hcd : IsCycleDecomp n cs)
    {p : ℕ × ℕ} (hl : IsLastPos cs p) {i : ℕ} (hi : i < cs.length)
    (hne : (entryAt cs p).natAbs ≠ (cycleLast cs i).natAbs) : p.1 ≠ i := fun h ↦
  hne (by rw [show p = (i, (cs.getD i []).length - 1) from
    Prod.ext h (by have := hl.2; rw [h] at this; omega), entryAt_last hcd hi])

end PrivateHelpers

section PostSwapEvaluation

/-- At `t = 0`, `z` moves to `(k, r₀)` whose successor `(k, r₀ + 1)` is untouched by swaps, so
`evalSigned σ' z.natAbs = evalSigned σ ay` (`ay = |z + ε|`). -/
theorem evalSigned_res_z {n : ℕ} {π : SignedPerm (n + 1)} {initCs cs : List (List ℤ)}
    {j ay : ℕ} {swapped : Finset ℕ} (hop : OrderProperties n π initCs j cs swapped)
    (hsp : swapPred n π (cycleDecompToSignedPerm n cs) (cycleLast cs j).natAbs ay = true) :
    let z := cycleLast cs j; let cs' := alg1While2 n π j n cs z.natAbs ay
    evalSigned (cycleDecompToSignedPerm n cs') z.natAbs =
      evalSigned (cycleDecompToSignedPerm n cs) ay := by
  dsimp only [alg1While2]; set res := alg1While2WithPairs n π j n cs (cycleLast cs j).natAbs ay
  obtain ⟨hj, _, _, k, r₀, s, _, hk, hnl, hay, _, _, _, hs1, _, _, _, _, _, hswp, hunsw⟩ :=
    alg1While2WithPairs_chain hop hsp (cycle_len_le hop.isCycleDecomp j)
  obtain ⟨hcd', _, hclen', hall'⟩ := res_props hop.isCycleDecomp π j n (cycleLast cs j).natAbs ay
  have hz_bds := cycleLast_natAbs_bds hop.isCycleDecomp hj
  have hsw0 := (hswp 0 hs1).2
  simp only [Nat.sub_zero, entryAt_last hop.isCycleDecomp hj, hay] at hsw0
  have hpk : (entryAt res.1 (k, r₀)).natAbs = (cycleLast cs j).natAbs := by
    rw [hsw0, (swapAbsVal_right hz_bds.1 (hay ▸ entryAt_natAbs_bds hop.isCycleDecomp hnl.1).1
      (by have := ((swapPred_eq_true_iff _ _ _ _ _).mp hsp).1; omega) hay).2]
  have hnl' : IsNonLastPos res.1 (k, r₀) := ⟨hall' ▸ hnl.1, hclen' k ▸ hnl.2⟩
  have hunt : entryAt res.1 (k, r₀ + 1) = entryAt cs (k, r₀ + 1) := (hunsw (k, r₀ + 1)
    (mk_mem_allPositions hk hnl.2) fun _ _ ↦ ⟨fun h ↦ by have := (Prod.mk.inj h).1; omega,
      fun h ↦ by have := (Prod.mk.inj h).2; omega⟩).1
  have hev := evalSigned_entryAt_natAbs hcd' hnl'.1
  rwa [hpk, nextAtPos_of_isNonLastPos hnl', hunt, ← nextAtPos_of_isNonLastPos hnl,
    ← evalSigned_entryAt_natAbs hop.isCycleDecomp hnl.1, hay] at hev

private lemma res_last_eq_add_eps {n : ℕ} {π : SignedPerm (n + 1)} {initCs cs : List (List ℤ)}
    {j : ℕ} {swapped : Finset ℕ} {ε : ℤ} (hop : OrderProperties n π initCs j cs swapped)
    (hε : ε = -1 ∨ ε = 1) (hsp : swapPred n π (cycleDecompToSignedPerm n cs)
      (cycleLast cs j).natAbs (cycleLast cs j + ε).natAbs = true) :
    entryAt (alg1While2WithPairs n π j n cs (cycleLast cs j).natAbs
      (cycleLast cs j + ε).natAbs).1 (j, (cs.getD j []).length - 1) = cycleLast cs j + ε := by
  obtain ⟨hj, _, _, _, _, _, _, _, _, hay, _, _, _, hs1, _, _, _, _, _, hswp, _⟩ :=
    alg1While2WithPairs_chain hop hsp (cycle_len_le hop.isCycleDecomp j)
  have hz_bds := cycleLast_natAbs_bds hop.isCycleDecomp hj
  have hsw0 := (hswp 0 hs1).1
  simp only [Nat.sub_zero, entryAt_last hop.isCycleDecomp hj, hay] at hsw0
  rw [hsw0, swapAbsVal_def, ite_true_eq rfl]
  exact sign_mul_add_eps_eq (fun h0 ↦ absurd (h0 ▸ hz_bds.1) (by decide)) hε
    (consec_of_min_bds hz_bds.1 hz_bds.2 hε ((swapPred_eq_true_iff _ _ _ _ _).mp hsp).2.1).1.1

/-- After the inner `while` loop triggered at `(z, z + ε)`, `(z + ε).natAbs` moves to the end of
cycle `j`, so `σ'(|z + ε|) = cycleHead cs' j` and `|σ'(|z + ε|) - σ(|z|)| ≤ 1`. -/
theorem evalSigned_res_zpe {n : ℕ} {π : SignedPerm (n + 1)} {initCs cs : List (List ℤ)}
    {j : ℕ} {swapped : Finset ℕ} {ε : ℤ} (hop : OrderProperties n π initCs j cs swapped)
    (hε : ε = -1 ∨ ε = 1) (hsp : swapPred n π (cycleDecompToSignedPerm n cs)
      (cycleLast cs j).natAbs (cycleLast cs j + ε).natAbs = true) :
    let z := cycleLast cs j; let cs' := alg1While2 n π j n cs z.natAbs (z + ε).natAbs
    let σ := cycleDecompToSignedPerm n cs; let σ' := cycleDecompToSignedPerm n cs'
    evalSigned σ' (z + ε).natAbs = cycleHead cs' j ∧
      |evalSigned σ' (z + ε).natAbs - evalSigned σ z.natAbs| ≤ 1 := by
  dsimp only [alg1While2]
  set res := alg1While2WithPairs n π j n cs (cycleLast cs j).natAbs (cycleLast cs j + ε).natAbs
  obtain ⟨hj, _, _, k, r₀, s, _, _, _, _, _, _, _, _, hs_lj, _, hpairs, _, _, hswp, hunsw⟩ :=
    alg1While2WithPairs_chain hop hsp (cycle_len_le hop.isCycleDecomp j)
  obtain ⟨hcd', hlen', hclen', _⟩ :=
    res_props hop.isCycleDecomp π j n (cycleLast cs j).natAbs (cycleLast cs j + ε).natAbs
  have hlast := res_last_eq_add_eps hop hε hsp
  have hev_zpe : evalSigned (cycleDecompToSignedPerm n res.1) (cycleLast cs j + ε).natAbs =
      cycleHead res.1 j := by
    have h1 := evalSigned_cycleLast hcd' (hlen' ▸ hj)
    rwa [show (cycleLast res.1 j).natAbs = (cycleLast cs j + ε).natAbs by
      rw [← entryAt_last hcd' (hlen' ▸ hj), hclen', hlast]] at h1
  refine ⟨hev_zpe, ?_⟩; rw [hev_zpe, evalSigned_cycleLast hop.isCycleDecomp hj]
  set lj := (cs.getD j []).length; have hlj_pos := cycle_len_pos hop.isCycleDecomp hj
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlj_pos) with hlj1 | hlj2
  · have h1 : cycleHead cs j = cycleLast cs j := by
      rw [← entryAt_last hop.isCycleDecomp hj, show (cs.getD j []).length - 1 = 0 by omega]; rfl
    have h2 : cycleHead res.1 j = cycleLast cs j + ε := by
      rw [← hlast, show (cs.getD j []).length - 1 = 0 by omega]; rfl
    rw [h1, h2, abs_le]; rcases hε with rfl | rfl <;> omega
  · by_cases hs_eq : s = lj
    · have ht_lt : lj - 1 < s := by omega
      have h0 : (cs.getD j []).length - 1 - (lj - 1) = 0 := Nat.sub_self _
      have hswl := (hswp (lj - 1) ht_lt).1; rw [h0] at hswl
      change cycleHead res.1 j = _ at hswl; rw [hswl]
      exact abs_sub_swapAbsVal_le_one (mem_pairs_alg1While2WithPairs_bounds
        (h0 ▸ hpairs ▸ List.mem_map_of_mem (List.mem_range.mpr ht_lt))).2.2
    · have hs_lt : s < lj := lt_of_le_of_ne hs_lj hs_eq
      have hhead : cycleHead res.1 j = cycleHead cs j := (hunsw (j, 0)
        (mk_mem_allPositions hj hlj_pos) fun _ _ ↦ ⟨fun h ↦ by have := (Prod.mk.inj h).2; omega,
          fun h ↦ by have := (Prod.mk.inj h).1; omega⟩).1
      rw [hhead, sub_self, abs_zero]; norm_num

/-- Crucial `t ≥ 1` exact invariance: any entry swapped at step `1 ≤ t < s` satisfies
`evalSigned σ' a = evalSigned σ a` because step `t - 1` swapped two entries of identical sign. -/
theorem evalSigned_res_of_mem_later_swap {n : ℕ} {π : SignedPerm (n + 1)}
    {initCs cs : List (List ℤ)} {j ay : ℕ} {swapped : Finset ℕ}
    (hop : OrderProperties n π initCs j cs swapped)
    (hsp : swapPred n π (cycleDecompToSignedPerm n cs) (cycleLast cs j).natAbs ay = true)
    {k r₀ t : ℕ} (hk : k < cs.length) (hnl : IsNonLastPos cs (k, r₀))
    (hay : (entryAt cs (k, r₀)).natAbs = ay) (ht1 : 1 ≤ t)
    (ht_lt : t < (alg1While2WithPairs n π j n cs (cycleLast cs j).natAbs ay).2.length)
    {p : ℕ × ℕ} (hp : p = (j, (cs.getD j []).length - 1 - t) ∨ p = (k, r₀ - t)) :
    let cs' := alg1While2 n π j n cs (cycleLast cs j).natAbs ay
    evalSigned (cycleDecompToSignedPerm n cs') (entryAt cs p).natAbs =
      evalSigned (cycleDecompToSignedPerm n cs) (entryAt cs p).natAbs := by
  dsimp only [alg1While2]; set res := alg1While2WithPairs n π j n cs (cycleLast cs j).natAbs ay
  obtain ⟨hj, _, _, _, _, s, _, _, hnl₀, hay₀, _, _, _, _, hs_lj, hs_r0, hpairs, hcont, _,
      hswp, _⟩ := alg1While2WithPairs_chain hop hsp (cycle_len_le hop.isCycleDecomp j)
  rw [show res.2.length = s by rw [hpairs, List.length_map, List.length_range]] at ht_lt
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj
    (inj_pos_of_natAbs_eq' hop.isCycleDecomp hnl.1 hnl₀.1 (hay.trans hay₀.symm))
  have hlj_pos := cycle_len_pos hop.isCycleDecomp hj
  have hr0_lt : r₀ + 1 < (cs.getD k []).length := hnl.2
  obtain ⟨hcd', _, hclen', hall'⟩ := res_props hop.isCycleDecomp π j n (cycleLast cs j).natAbs ay
  let t' := t - 1; obtain ⟨_, _, hsgn', _⟩ := hcont t' (by omega)
  have hswp_t := hswp t ht_lt; have hswp_t' := hswp t' (by omega)
  have hpj_mem := mk_mem_allPositions hj (by omega : (cs.getD j []).length - 1 - t < _)
  have hpk_mem := mk_mem_allPositions hk (by omega : r₀ - t < _)
  have hne_at : ∀ u < s, (entryAt cs (j, (cs.getD j []).length - 1 - u)).natAbs ≠
      (entryAt cs (k, r₀ - u)).natAbs := fun u hu heq ↦ by
    have := (Prod.mk.inj (inj_pos_of_natAbs_eq' hop.isCycleDecomp
      (mk_mem_allPositions hj (by omega)) (mk_mem_allPositions hk (by omega)) heq)).1; omega
  have hstep : ∀ {pa pb : ℕ × ℕ}, IsNonLastPos cs pa → IsNonLastPos res.1 pb →
      (entryAt res.1 pb).natAbs = (entryAt cs pa).natAbs →
      entryAt res.1 (pb.1, pb.2 + 1) = entryAt cs (pa.1, pa.2 + 1) →
      evalSigned (cycleDecompToSignedPerm n res.1) (entryAt cs pa).natAbs =
        evalSigned (cycleDecompToSignedPerm n cs) (entryAt cs pa).natAbs :=
    fun hna hnb' habs hent ↦ by
      have h1 := evalSigned_entryAt_natAbs hcd' hnb'.1
      rw [habs, nextAtPos_of_isNonLastPos hnb', hent, ← nextAtPos_of_isNonLastPos hna,
        ← evalSigned_entryAt_natAbs hop.isCycleDecomp hna.1] at h1; exact h1
  have hr : r₀ - t + 1 = r₀ - t' := by dsimp [t']; omega
  have hj' : (cs.getD j []).length - 1 - t + 1 = (cs.getD j []).length - 1 - t' := by
    dsimp [t']; omega
  rcases hp with rfl | rfl
  · refine hstep ⟨hpj_mem, by dsimp; omega⟩ ⟨hall' ▸ hpk_mem, by rw [hclen']; dsimp; omega⟩
      (by rw [hswp_t.2, (swapAbsVal_right (entryAt_natAbs_bds hop.isCycleDecomp hpj_mem).1
        (entryAt_natAbs_bds hop.isCycleDecomp hpk_mem).1 (hne_at t ht_lt).symm rfl).2]) ?_
    dsimp only; rw [hr, hj', hswp_t'.2, swapAbsVal_def,
      ite_false_eq (hne_at t' (by omega)).symm, ite_true_eq rfl, ← hsgn']
    exact Int.sign_mul_natAbs _
  · refine hstep ⟨hpk_mem, by dsimp; omega⟩ ⟨hall' ▸ hpj_mem, by rw [hclen']; dsimp; omega⟩
      (by rw [hswp_t.1, (swapAbsVal_left (entryAt_natAbs_bds hop.isCycleDecomp hpj_mem).1
        (entryAt_natAbs_bds hop.isCycleDecomp hpk_mem).1 rfl).2]) ?_
    dsimp only; rw [hj', hr, hswp_t'.1, swapAbsVal_def, ite_true_eq rfl, hsgn']
    exact Int.sign_mul_natAbs _

/-- Any `a` swapped in `alg1While2WithPairs` other than `|z|` and `ay` satisfies
`evalSigned σ' a = evalSigned σ a`. -/
theorem evalSigned_res_of_mem_sw_ne {n : ℕ} {π : SignedPerm (n + 1)}
    {initCs cs : List (List ℤ)} {j ay a : ℕ} {swapped : Finset ℕ}
    (hop : OrderProperties n π initCs j cs swapped)
    (hsp : swapPred n π (cycleDecompToSignedPerm n cs) (cycleLast cs j).natAbs ay = true)
    (ha_mem : a ∈ (alg1While2WithPairs n π j n cs (cycleLast cs j).natAbs ay).2.flatMap
      fun q ↦ [q.1, q.2]) (ha_z : a ≠ (cycleLast cs j).natAbs) (ha_ay : a ≠ ay) :
    let cs' := alg1While2 n π j n cs (cycleLast cs j).natAbs ay
    evalSigned (cycleDecompToSignedPerm n cs') a =
      evalSigned (cycleDecompToSignedPerm n cs) a := by
  obtain ⟨hj, _, _, k, r₀, s, _, hk, hnl, hay, _, _, _, _, _, _, hpairs, _, _, _, _⟩ :=
    alg1While2WithPairs_chain hop hsp (cycle_len_le hop.isCycleDecomp j)
  have hs_len : (alg1While2WithPairs n π j n cs (cycleLast cs j).natAbs ay).2.length = s := by
    rw [hpairs, List.length_map, List.length_range]
  rw [hpairs, List.mem_flatMap] at ha_mem
  obtain ⟨q, hq_m, hq_i⟩ := ha_mem; obtain ⟨t, ht_r, rfl⟩ := List.mem_map.mp hq_m
  have ht1 : 1 ≤ t := Nat.pos_of_ne_zero fun ht0 ↦ by
    simp only [ht0, Nat.sub_zero, entryAt_last hop.isCycleDecomp hj, hay, List.mem_cons,
      List.not_mem_nil, or_false] at hq_i; exact hq_i.elim ha_z ha_ay
  have ht_lt := hs_len.symm ▸ List.mem_range.mp ht_r
  rcases List.mem_cons.mp hq_i with rfl | h_or
  · exact evalSigned_res_of_mem_later_swap hop hsp hk hnl hay ht1 ht_lt (Or.inl rfl)
  · rw [List.mem_singleton.mp h_or]
    exact evalSigned_res_of_mem_later_swap hop hsp hk hnl hay ht1 ht_lt (Or.inr rfl)

/-- If `a ∈ [n]` is not swapped in `alg1While2WithPairs` and `evalSigned σ' a ≠ evalSigned σ a`,
then `nextPos cs p_a` was swapped at some step `t` with the partner whose `natAbs` equals
`|(evalSigned σ' a)|`, preserving the sign of `evalSigned σ a`. -/
theorem step_swap_of_evalSigned_res_ne {n : ℕ} {π : SignedPerm (n + 1)}
    {initCs cs : List (List ℤ)} {j ay a : ℕ} {swapped : Finset ℕ}
    (hop : OrderProperties n π initCs j cs swapped)
    (hsp : swapPred n π (cycleDecompToSignedPerm n cs) (cycleLast cs j).natAbs ay = true)
    (ha1 : 1 ≤ a) (han : a ≤ n)
    (ha_not : a ∉ (alg1While2WithPairs n π j n cs (cycleLast cs j).natAbs ay).2.flatMap
      fun q ↦ [q.1, q.2]) (hne : evalSigned (cycleDecompToSignedPerm n
        (alg1While2 n π j n cs (cycleLast cs j).natAbs ay)) a ≠
      evalSigned (cycleDecompToSignedPerm n cs) a) :
    let res := alg1While2WithPairs n π j n cs (cycleLast cs j).natAbs ay
    let σ := cycleDecompToSignedPerm n cs; let σ' := cycleDecompToSignedPerm n res.1
    evalSigned σ' a = (evalSigned σ a).sign * ((evalSigned σ' a).natAbs : ℤ) ∧
      (((evalSigned σ a).natAbs, (evalSigned σ' a).natAbs) ∈ res.2 ∨
       ((evalSigned σ' a).natAbs, (evalSigned σ a).natAbs) ∈ res.2) := by
  dsimp only [alg1While2] at hne ⊢
  set res := alg1While2WithPairs n π j n cs (cycleLast cs j).natAbs ay
  set σ := cycleDecompToSignedPerm n cs; set σ' := cycleDecompToSignedPerm n res.1
  obtain ⟨hj, _, _, k, r₀, s, _, hk, hnl, _, _, _, _, _, hs_lj, hs_r0, hpairs, _, _, hswp,
      hunsw⟩ := alg1While2WithPairs_chain hop hsp (cycle_len_le hop.isCycleDecomp j)
  have hlj_pos := cycle_len_pos hop.isCycleDecomp hj
  have hr0_lt : r₀ + 1 < (cs.getD k []).length := hnl.2
  obtain ⟨hcd', _, hclen', hall'⟩ := res_props hop.isCycleDecomp π j n (cycleLast cs j).natAbs ay
  obtain ⟨pa, hpa, hpa_abs⟩ := exists_mem_allPositions_of_mem_Icc hop.isCycleDecomp ha1 han
  have hpa'_abs : (entryAt res.1 pa).natAbs = a := by
    rw [entryAt_alg1While2WithPairs_of_not_mem (hpa_abs.symm ▸ ha_not), hpa_abs]
  set qn := nextPos cs pa; have hqn_spec := nextPos_spec hop.isCycleDecomp hpa
  have hev_sig : evalSigned σ a = entryAt cs qn :=
    evalSigned_eq_entryAt_nextPos hop.isCycleDecomp hpa hpa_abs
  have hev_sig' : evalSigned σ' a = entryAt res.1 qn := by
    rw [evalSigned_eq_entryAt_nextPos hcd' (hall' ▸ hpa) hpa'_abs]; dsimp only [qn, nextPos]
    rw [hclen']
  obtain ⟨t, ht, hqn_t⟩ :
      ∃ t < s, qn = (j, (cs.getD j []).length - 1 - t) ∨ qn = (k, r₀ - t) := by
    by_contra hnot; push Not at hnot
    exact hne (by rw [hev_sig', hev_sig, (hunsw qn hqn_spec.1 hnot).1])
  set px := (j, (cs.getD j []).length - 1 - t); set py := (k, r₀ - t)
  set ax := (entryAt cs px).natAbs; set ay' := (entryAt cs py).natAbs
  have hax_bds : 1 ≤ ax ∧ ax ≤ n :=
    entryAt_natAbs_bds hop.isCycleDecomp (mk_mem_allPositions hj (by omega))
  have hay'_bds : 1 ≤ ay' ∧ ay' ≤ n :=
    entryAt_natAbs_bds hop.isCycleDecomp (mk_mem_allPositions hk (by omega))
  have hpair_mem : (ax, ay') ∈ res.2 := hpairs ▸ List.mem_map_of_mem (List.mem_range.mpr ht)
  obtain ⟨_, _, hdiff⟩ := mem_pairs_alg1While2WithPairs_bounds hpair_mem
  rcases hqn_t with hqx | hqy
  · rw [hqx] at hev_sig hev_sig'; obtain ⟨hv, ha'⟩ := swapAbsVal_left hax_bds.1 hay'_bds.1 rfl
    rw [← (hswp t ht).1, ← hev_sig'] at hv ha'; rw [← hev_sig] at hv
    exact ⟨ha' ▸ hv, Or.inl (ha' ▸ hev_sig ▸ hpair_mem)⟩
  · rw [hqy] at hev_sig hev_sig'
    obtain ⟨hv, ha'⟩ := swapAbsVal_right hax_bds.1 hay'_bds.1 (by omega) rfl
    rw [← (hswp t ht).2, ← hev_sig'] at hv ha'; rw [← hev_sig] at hv
    exact ⟨ha' ▸ hv, Or.inr (ha' ▸ hev_sig ▸ hpair_mem)⟩

/-- If `a ∈ [n]` is not swapped in `alg1While2WithPairs`, then `|σ'(a) - σ(a)| ≤ 1`. -/
theorem abs_sub_evalSigned_res_le_one_of_not_swapped {n : ℕ} {π : SignedPerm (n + 1)}
    {initCs cs : List (List ℤ)} {j ay a : ℕ} {swapped : Finset ℕ}
    (hop : OrderProperties n π initCs j cs swapped)
    (hsp : swapPred n π (cycleDecompToSignedPerm n cs) (cycleLast cs j).natAbs ay = true)
    (ha1 : 1 ≤ a) (han : a ≤ n)
    (ha_not : a ∉ (alg1While2WithPairs n π j n cs (cycleLast cs j).natAbs ay).2.flatMap
      fun q ↦ [q.1, q.2]) : let cs' := alg1While2 n π j n cs (cycleLast cs j).natAbs ay
    |evalSigned (cycleDecompToSignedPerm n cs') a -
      evalSigned (cycleDecompToSignedPerm n cs) a| ≤ 1 := by
  dsimp only [alg1While2]; set res := alg1While2WithPairs n π j n cs (cycleLast cs j).natAbs ay
  set σ := cycleDecompToSignedPerm n cs; set σ' := cycleDecompToSignedPerm n res.1
  by_cases heq : evalSigned σ' a = evalSigned σ a
  · rw [heq, sub_self, abs_zero]; norm_num
  · obtain ⟨hval, hpair⟩ := step_swap_of_evalSigned_res_ne hop hsp ha1 han ha_not heq
    have hbds : 1 ≤ (evalSigned σ a).natAbs ∧
        ((evalSigned σ a).natAbs + 1 = (evalSigned σ' a).natAbs ∨
          (evalSigned σ' a).natAbs + 1 = (evalSigned σ a).natAbs) := by
      rcases hpair with h | h <;> obtain ⟨h1, h2, hd⟩ := mem_pairs_alg1While2WithPairs_bounds h
      exacts [⟨h1.1, hd⟩, ⟨h2.1, hd.symm⟩]
    have hsig_ne : evalSigned σ a ≠ 0 :=
      fun h0 ↦ absurd (congrArg Int.natAbs h0 ▸ hbds.1) (by decide)
    change evalSigned σ' a = (evalSigned σ a).sign * ((evalSigned σ' a).natAbs : ℤ) at hval
    rw [hval]; rcases lt_or_gt_of_ne hsig_ne with h | h <;>
      [rw [Int.sign_eq_neg_one_of_neg h, abs_le]; rw [Int.sign_eq_one_of_pos h, abs_le]] <;> omega

end PostSwapEvaluation

section RemovedDescentOneAndBoundaryInv

/-- Lemma 3.19 (`\label{lem:removeddescent}`, `main.tex:623-625`): swaps in `alg1While2` remove
$\min\{|z|, |z + \epsilon|\}$ from $\mathrm{Des}_\Delta(\pi, \sigma')$. -/
theorem rem_descent_one {n : ℕ} {π : SignedPerm (n + 1)} {initCs cs : List (List ℤ)}
    {j : ℕ} {swapped : Finset ℕ} {ε : ℤ} (hop : OrderProperties n π initCs j cs swapped)
    (hε : ε = -1 ∨ ε = 1) (hsp : swapPred n π (cycleDecompToSignedPerm n cs)
      (cycleLast cs j).natAbs (cycleLast cs j + ε).natAbs = true) :
    let z := cycleLast cs j; let cs' := alg1While2 n π j n cs z.natAbs (z + ε).natAbs
    min z.natAbs (z + ε).natAbs ∉ desSymmDiff π (cycleDecompToSignedPerm n cs') := by
  dsimp only [alg1While2]; set z := cycleLast cs j; set σ := cycleDecompToSignedPerm n cs
  set σ' := cycleDecompToSignedPerm n (alg1While2WithPairs n π j n cs z.natAbs (z + ε).natAbs).1
  obtain ⟨hdiff, hbds, _⟩ := (swapPred_eq_true_iff _ _ _ _ _).mp hsp
  obtain ⟨hj, _, _, _, _, _, _, _, _, _, hpi_lt, hsig_lt, _⟩ :=
    alg1While2WithPairs_chain hop hsp (cycle_len_le hop.isCycleDecomp j)
  have hz_bds := cycleLast_natAbs_bds hop.isCycleDecomp hj
  obtain ⟨hzpe_bds, _, hne_z⟩ := consec_of_min_bds hz_bds.1 hz_bds.2 hε hbds
  have hev_z : evalSigned σ' z.natAbs = evalSigned σ (z + ε).natAbs := evalSigned_res_z hop hsp
  have hev_zpe : |evalSigned σ' (z + ε).natAbs - evalSigned σ z.natAbs| ≤ 1 :=
    (evalSigned_res_zpe hop hε hsp).2
  have hsig_lt' : evalSigned σ z.natAbs < evalSigned σ (z + ε).natAbs := hsig_lt
  have hne' : evalSigned σ' (z + ε).natAbs ≠ evalSigned σ' z.natAbs :=
    evalSigned_ne_of_ne' σ' hzpe_bds.1 hzpe_bds.2 hz_bds.1 hz_bds.2 hne_z
  rw [hev_z] at hne'; rw [abs_le] at hev_zpe
  have hsig'_lt : evalSigned σ' (z + ε).natAbs < evalSigned σ' z.natAbs := by omega
  rw [not_mem_desSymmDiff_pair_iff hz_bds.1 hz_bds.2 hzpe_bds.1 hzpe_bds.2 hdiff]
  exact ⟨fun h ↦ absurd h (lt_asymm hpi_lt), fun h ↦ absurd h (lt_asymm hsig'_lt)⟩

/-- Boundary invariant carried across the `for` loop on `cs` at iteration `j` to enable
`lem:epsilon_orders` and `lem:removeddescent2`(a):
1. last entries of cycles `≥ j` have never been swapped;
2. any `d ∈ Des_Δ(π, σ) ∩ [n - 1]` has `d, d + 1 ∉ swapped`;
3. relative order of entries in cycles `≥ j` matches `alg1InitCycles n π`. -/
structure ForBoundaryInv (n j : ℕ) (π : SignedPerm (n + 1)) (cs : List (List ℤ))
    (swapped : Finset ℕ) : Prop where
  last_not_swapped : ∀ i, j ≤ i → i < cs.length → (cycleLast cs i).natAbs ∉ swapped
  desSymmDiff_not_swapped : ∀ d, 1 ≤ d → d ≤ n - 1 →
    d ∈ desSymmDiff π (cycleDecompToSignedPerm n cs) → d ∉ swapped ∧ d + 1 ∉ swapped
  entryAt_lt_iff_init : ∀ q₁ q₂ : ℕ × ℕ, q₁ ∈ allPositions cs → q₂ ∈ allPositions cs →
    j ≤ q₁.1 → j ≤ q₂.1 →
    (entryAt cs q₁ < entryAt cs q₂ ↔
      entryAt (alg1InitCycles n π) q₁ < entryAt (alg1InitCycles n π) q₂)

theorem forBoundaryInv_iff (n j : ℕ) (π : SignedPerm (n + 1)) (cs : List (List ℤ))
    (swapped : Finset ℕ) :
    ForBoundaryInv n j π cs swapped ↔
      (∀ i, j ≤ i → i < cs.length → (cycleLast cs i).natAbs ∉ swapped) ∧
      (∀ d, 1 ≤ d → d ≤ n - 1 →
        d ∈ desSymmDiff π (cycleDecompToSignedPerm n cs) → d ∉ swapped ∧ d + 1 ∉ swapped) ∧
      (∀ q₁ q₂ : ℕ × ℕ, q₁ ∈ allPositions cs → q₂ ∈ allPositions cs →
        j ≤ q₁.1 → j ≤ q₂.1 →
        (entryAt cs q₁ < entryAt cs q₂ ↔
          entryAt (alg1InitCycles n π) q₁ < entryAt (alg1InitCycles n π) q₂)) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Base case: `ForBoundaryInv` holds for `alg1InitCycles n π` at `j = 0` with `swapped = ∅`. -/
theorem forBoundaryInv_alg1InitCycles (n : ℕ) (π : SignedPerm (n + 1)) :
    ForBoundaryInv n 0 π (alg1InitCycles n π) ∅ :=
  ⟨fun _ _ _ ↦ by simp, fun _ _ _ _ ↦ by simp, fun _ _ _ _ _ _ ↦ Iff.rfl⟩

/-- Lemma 3.20 (`\label{lem:epsilon_orders}`, `main.tex:631-651`): at any `while`-loop state `cs`
either with `(cycleLast cs j).natAbs ∉ swapped` or immediately after a previous `while` step at
iteration `j`, if `min(|z|, |z - ε|) ∈ [n - 1] \ Des_Δ(π, σ)` and `P_{π, σ}(|z|, |z + ε|) = true`,
then `σ(|z|) < σ(|z - ε|) < σ(|z + ε|)` cannot occur. -/
theorem not_sigma_between_of_whileState {n : ℕ} {π : SignedPerm (n + 1)}
    {cs : List (List ℤ)} {j : ℕ} {swapped : Finset ℕ} {ε : ℤ} (hπ : π ∈ cyclicSignedPermsPos n)
    (hε : ε = -1 ∨ ε = 1) (hop : OrderProperties n π (alg1InitCycles n π) j cs swapped)
    (hunc : UnchangedOutsideSwapped (alg1InitCycles n π) cs swapped)
    (hsp : swapPred n π (cycleDecompToSignedPerm n cs)
      (cycleLast cs j).natAbs (cycleLast cs j + ε).natAbs = true)
    (hbds : 1 ≤ min (cycleLast cs j).natAbs (cycleLast cs j - ε).natAbs ∧
      min (cycleLast cs j).natAbs (cycleLast cs j - ε).natAbs ≤ n - 1)
    (hnot_m : min (cycleLast cs j).natAbs (cycleLast cs j - ε).natAbs ∉
      desSymmDiff π (cycleDecompToSignedPerm n cs))
    (hstate : (cycleLast cs j).natAbs ∉ swapped ∨
      ∃ cs_prev swapped_prev ε₀, (ε₀ = -1 ∨ ε₀ = 1) ∧
        OrderProperties n π (alg1InitCycles n π) j cs_prev swapped_prev ∧
        SwapProperties n π j cs_prev ε₀ ∧ swapPred n π (cycleDecompToSignedPerm n cs_prev)
          (cycleLast cs_prev j).natAbs (cycleLast cs_prev j + ε₀).natAbs = true ∧
        cs = alg1While2 n π j n cs_prev
          (cycleLast cs_prev j).natAbs (cycleLast cs_prev j + ε₀).natAbs) :
    let z := cycleLast cs j; let σ := cycleDecompToSignedPerm n cs
    ¬ (evalSigned σ z.natAbs < evalSigned σ (z - ε).natAbs ∧
      evalSigned σ (z - ε).natAbs < evalSigned σ (z + ε).natAbs) := by
  dsimp only; set z := cycleLast cs j; set σ := cycleDecompToSignedPerm n cs
  rintro ⟨hlt_zm, hlt_mp⟩
  obtain ⟨hdiff_p, hbds_p, hdes_p⟩ := (swapPred_eq_true_iff _ _ _ _ _).mp hsp
  obtain ⟨hj, _, _, k', r₀', _, hjk, hk, hnl', hay', hpi_lt, _⟩ :=
    alg1While2WithPairs_chain hop hsp (cycle_len_le hop.isCycleDecomp j)
  have hz_bds := cycleLast_natAbs_bds hop.isCycleDecomp hj
  obtain ⟨hzpe_bds, _, hzpe_ne_z⟩ := consec_of_min_bds hz_bds.1 hz_bds.2 hε hbds_p
  obtain ⟨hzme_bds, hdiff_m, _, hzme_ne_zpe⟩ := zme_bds_of_min_bds hz_bds.1 hz_bds.2 hε hbds
  have hpi_zm_lt : evalSigned π z.natAbs < evalSigned π (z - ε).natAbs :=
    ((not_mem_desSymmDiff_pair_iff hz_bds.1 hz_bds.2 hzme_bds.1 hzme_bds.2 hdiff_m).mp hnot_m).mpr
      hlt_zm
  rcases hstate with hnot_sw | ⟨cs_p, sw_p, ε₀, hε₀, hop_p, hswp_p, hsp_p, hcs_eq⟩
  · have hpi_z := (evalSigned_pi_cycleLast_of_not_mem_swapped hπ hop hunc hj hnot_sw).2
    have hk_j1 : j + 1 < cs.length := Nat.lt_of_le_of_lt hjk hk
    rw [ite_true_eq (hop.length_eq ▸ hk_j1)] at hpi_z
    exact lt_asymm ((hop.op_large _ hzpe_bds.1 hzpe_bds.2 (j + 1) le_rfl hk_j1).1.mpr (le_trans
      ((hop.op_large _ hzme_bds.1 hzme_bds.2 (j + 1) le_rfl hk_j1).1.mp (hpi_z ▸ hpi_zm_lt))
      hlt_mp.le)) (hpi_z ▸ hpi_lt)
  · set z_p := cycleLast cs_p j; set σ_p := cycleDecompToSignedPerm n cs_p
    set res_p := alg1While2WithPairs n π j n cs_p z_p.natAbs (z_p + ε₀).natAbs
    have hcs_eq' : cs = res_p.1 := hcs_eq
    obtain ⟨hj_p, _, _, _, _, _, _, _, hnl_p, hay_p, _⟩ :=
      alg1While2WithPairs_chain hop_p hsp_p (cycle_len_le hop_p.isCycleDecomp j)
    obtain ⟨_, _, hclen_p, hall_p⟩ :=
      res_props hop_p.isCycleDecomp π j n z_p.natAbs (z_p + ε₀).natAbs
    have hz_eq : z = z_p + ε₀ := by
      dsimp only [z]; rw [← entryAt_last hop.isCycleDecomp hj, hcs_eq', hclen_p]
      exact res_last_eq_add_eps hop_p hε₀ hsp_p
    have hrem_p : min z_p.natAbs (z_p + ε₀).natAbs ∉ desSymmDiff π σ := by
      dsimp only [σ]; rw [hcs_eq]; exact hswp_p.sp_descents.1
    have hε_eq : ε = ε₀ := by_contra fun hne ↦ hrem_p (by
      have hzp_eq : z + ε = z_p := by rw [hz_eq]; rcases hε with rfl | rfl <;>
        rcases hε₀ with rfl | rfl <;> first | exact absurd rfl hne | ring
      rwa [← hz_eq, ← hzp_eq, min_comm])
    subst hε_eq
    have hzp_eq : z - ε = z_p := by rw [hz_eq]; ring
    have hz2_eq : z + ε = z_p + 2 * ε := by rw [hz_eq]; ring
    have hzpe_ne_zp : (z + ε).natAbs ≠ z_p.natAbs := hzp_eq ▸ hzme_ne_zpe.symm
    have hnot_des_prev : min z.natAbs (z + ε).natAbs ∉ desSymmDiff π σ_p := fun hmem_d ↦ by
      have hopd := hop_p.op_descents (min z.natAbs (z + ε).natAbs) hbds_p.1 hbds_p.2 hmem_d
      have hc : ∀ p₁, j ≤ p₁.1 → IsLastPos cs_p p₁ → ((entryAt cs_p p₁).natAbs = z.natAbs ∨
          (entryAt cs_p p₁).natAbs = (z + ε).natAbs) → False := fun p₁ _ hp₁ h ↦ h.elim
        (fun h1 ↦ false_of_isLastPos_eq_isNonLastPos hop_p.isCycleDecomp hp₁ hnl_p
          (h1.trans (hz_eq ▸ hay_p.symm)))
        (fun h2 ↦ false_of_isLastPos_eq_isNonLastPos hop.isCycleDecomp
          ⟨hcs_eq' ▸ hall_p ▸ hp₁.1, by rw [hcs_eq', hclen_p]; exact hp₁.2⟩ hnl'
          (by have := lastPos_fst_ne hop_p.isCycleDecomp hp₁ hj_p
                fun h ↦ hzpe_ne_zp (h2.symm.trans h)
              have hlg : entryAt cs p₁ = entryAt cs_p p₁ :=
                hcs_eq' ▸ (hswp_p.sp_last.1 p₁ hp₁ (by omega)).1
              rw [hlg, h2, hay']))
      rcases hdiff_p with h1 | h2 <;>
        [rw [Nat.min_eq_left (h1 ▸ Nat.le_succ _), h1] at hopd;
         rw [Nat.min_eq_right (h2 ▸ Nat.le_succ _), h2] at hopd] <;>
        exact hopd.elim (fun ⟨_, _, hj₁, hl, ha, _⟩ ↦ hc _ hj₁ hl (by omega))
          (fun ⟨_, _, hj₁, hl, ha, _⟩ ↦ hc _ hj₁ hl (by omega))
    have hsp3 := hswp_p.sp_descents.2.2.1; dsimp only [alg1While2] at hsp3
    have hnot_lt_p : ¬ evalSigned σ_p z.natAbs < evalSigned σ_p (z + ε).natAbs := fun hlt_p ↦
      ((hsp3 (by rwa [← hz_eq, ← hz2_eq])).2 (by rwa [← hz_eq, ← hz2_eq])
        (by rwa [← hz_eq, ← hz2_eq])) (by rw [← hcs_eq', ← hz_eq, ← hz2_eq]; exact hdes_p)
    have hprev_gt : evalSigned σ_p (z + ε).natAbs < evalSigned σ_p z.natAbs :=
      lt_of_le_of_ne (not_lt.mp hnot_lt_p)
        (evalSigned_ne_of_ne' σ_p hzpe_bds.1 hzpe_bds.2 hz_bds.1 hz_bds.2 hzpe_ne_z)
    have hev_zm : evalSigned σ (z - ε).natAbs = evalSigned σ_p z.natAbs := by
      change evalSigned (cycleDecompToSignedPerm n cs) (z - ε).natAbs = _
      rw [hzp_eq, hcs_eq', hz_eq]; exact evalSigned_res_z hop_p hsp_p
    by_cases hmem : (z + ε).natAbs ∈ res_p.2.flatMap fun q ↦ [q.1, q.2]
    · have heq : evalSigned σ (z + ε).natAbs = evalSigned σ_p (z + ε).natAbs := by
        change evalSigned (cycleDecompToSignedPerm n cs) (z + ε).natAbs = _
        rw [hcs_eq']; exact evalSigned_res_of_mem_sw_ne hop_p hsp_p hmem
          hzpe_ne_zp (hz_eq ▸ hzpe_ne_z)
      rw [heq, hev_zm] at hlt_mp; exact lt_asymm hlt_mp hprev_gt
    · have habs : |evalSigned σ (z + ε).natAbs - evalSigned σ_p (z + ε).natAbs| ≤ 1 := by
        change |evalSigned (cycleDecompToSignedPerm n cs) (z + ε).natAbs - _| ≤ 1
        rw [hcs_eq']; exact abs_sub_evalSigned_res_le_one_of_not_swapped
          hop_p hsp_p hzpe_bds.1 hzpe_bds.2 hmem
      rw [abs_le] at habs; omega

end RemovedDescentOneAndBoundaryInv

section RemovedDescentsTwoAndThree

/-- Auxiliary for Lemma 3.21(a): under `ForBoundaryInv` and `UnchangedOutsideSwapped`, when
`alg1ChooseEps` selects `ε` with both `pm = true` and `pp = true`, we have
`σ(|z - ε|) < σ(|z + ε|)`. -/
theorem evalSigned_zme_lt_zpe_of_forBoundaryInv {n : ℕ} {π : SignedPerm (n + 1)}
    {cs : List (List ℤ)} {j : ℕ} {swapped : Finset ℕ} (hπ : π ∈ cyclicSignedPermsPos n)
    (hop : OrderProperties n π (alg1InitCycles n π) j cs swapped)
    (hunc : UnchangedOutsideSwapped (alg1InitCycles n π) cs swapped)
    (hfb : ForBoundaryInv n j π cs swapped) (hpm : swapPred n π
      (cycleDecompToSignedPerm n cs) (cycleLast cs j).natAbs (cycleLast cs j - 1).natAbs = true)
    (hpp : swapPred n π (cycleDecompToSignedPerm n cs)
      (cycleLast cs j).natAbs (cycleLast cs j + 1).natAbs = true) :
    let z := cycleLast cs j; let σ := cycleDecompToSignedPerm n cs
    let ε := alg1ChooseEps n π cs z
    evalSigned σ (z - ε).natAbs < evalSigned σ (z + ε).natAbs := by
  dsimp only; set z := cycleLast cs j; set σ := cycleDecompToSignedPerm n cs
  set ε := alg1ChooseEps n π cs z; set initCs := alg1InitCycles n π
  have hε_eq : ε = if evalSigned π (z - 1).natAbs < evalSigned π (z + 1).natAbs then 1 else -1 :=
    by dsimp only [ε, alg1ChooseEps]; rw [hpm, hpp]; rfl
  have hpi_lt : evalSigned π (z - ε).natAbs < evalSigned π (z + ε).natAbs := by
    by_cases hlt : evalSigned π (z - 1).natAbs < evalSigned π (z + 1).natAbs
    · rw [hε_eq, ite_true_eq hlt]; exact hlt
    · rw [hε_eq, ite_false_eq hlt, sub_neg_eq_add, ← sub_eq_add_neg]
      have hzm := ((swapPred_eq_true_iff _ _ _ _ _).mp hpm).2.1
      have hzp := ((swapPred_eq_true_iff _ _ _ _ _).mp hpp).2.1
      have := evalSigned_ne_of_ne' π (a := (z + 1).natAbs) (b := (z - 1).natAbs)
        (by omega) (by omega) (by omega) (by omega) (by omega); omega
  have hε : ε = -1 ∨ ε = 1 := by rw [hε_eq]; split_ifs <;> simp
  have hsp_p : swapPred n π σ z.natAbs (z + ε).natAbs = true := by
    rcases hε with h1 | h1 <;> [simpa [h1, ← sub_eq_add_neg] using hpm; simpa [h1] using hpp]
  have hsp_m : swapPred n π σ z.natAbs (z - ε).natAbs = true := by
    rcases hε with h1 | h1 <;> [simpa [h1, sub_neg_eq_add] using hpp; simpa [h1] using hpm]
  have hsw_not : ∀ {δ : ℤ}, swapPred n π σ z.natAbs (z + δ).natAbs = true →
      (z + δ).natAbs ∉ swapped := fun {δ} hsp_δ ↦ by
    obtain ⟨hd, hbd, hdes⟩ := (swapPred_eq_true_iff _ _ _ _ _).mp hsp_δ
    have hfb_δ := hfb.desSymmDiff_not_swapped _ hbd.1 hbd.2 hdes
    rcases hd with h1 | h2
    · rw [Nat.min_eq_left (by omega : z.natAbs ≤ (z + δ).natAbs), h1] at hfb_δ; exact hfb_δ.2
    · rw [Nat.min_eq_right (by omega : (z + δ).natAbs ≤ z.natAbs)] at hfb_δ; exact hfb_δ.1
  have hsw_p := hsw_not hsp_p
  have hsw_m : (z - ε).natAbs ∉ swapped := by
    simpa [sub_eq_add_neg] using hsw_not (by simpa [sub_eq_add_neg] using hsp_m)
  obtain ⟨_, _, _, k_p, r_p, _, _, hk_p, hnl_p, hay_p, _⟩ :=
    alg1While2WithPairs_chain hop hsp_p (cycle_len_le hop.isCycleDecomp j)
  obtain ⟨_, _, _, k_m, r_m, _, _, hk_m, hnl_m, hay_m, _⟩ :=
    alg1While2WithPairs_chain hop hsp_m (cycle_len_le hop.isCycleDecomp j)
  obtain ⟨hcan, hconcat⟩ := isCanonicalCycleDecomp_alg1InitCycles hπ
  have hpi_at : ∀ {k r a : ℕ}, k < cs.length → IsNonLastPos cs (k, r) →
      (entryAt cs (k, r)).natAbs = a → a ∉ swapped →
      evalSigned π a = entryAt initCs (k, r + 1) := fun {k r a} hk hnl ha hnot ↦ by
    have hnl_i : IsNonLastPos initCs (k, r) := ⟨mk_mem_allPositions (hop.length_eq ▸ hk)
        (hop.cycle_length_eq k hk ▸ ((mem_allPositions_iff cs (k, r)).mp hnl.1).2),
      hop.cycle_length_eq k hk ▸ hnl.2⟩
    have hent := ((unchangedOutsideSwapped_iff _ _ _).mp hunc (k, r) hnl.1 (by rwa [ha])).symm
    have h := (evalSigned_concatWithMax_at_pos hcan.1 hnl_i.1).1 hnl_i
    rw [hconcat, cycleDecompToSignedPerm_singleCycleWithLastMax hπ, hent, ha] at h
    exact h.trans (by rw [← ha, ← hent, evalSigned_entryAt_natAbs hcan.1 hnl_i.1,
      nextAtPos_of_isNonLastPos hnl_i])
  have hnx : ∀ {p : ℕ × ℕ}, IsNonLastPos cs p → nextPos cs p = (p.1, p.2 + 1) :=
    fun h ↦ by dsimp [nextPos]; exact ite_true_eq h.2
  rw [evalSigned_eq_entryAt_nextPos hop.isCycleDecomp hnl_m.1 hay_m, hnx hnl_m,
    evalSigned_eq_entryAt_nextPos hop.isCycleDecomp hnl_p.1 hay_p, hnx hnl_p,
    hfb.entryAt_lt_iff_init _ _ (mk_mem_allPositions hk_m hnl_m.2)
      (mk_mem_allPositions hk_p hnl_p.2) (by dsimp; omega) (by dsimp; omega),
    ← hpi_at hk_m hnl_m hay_m hsw_m, ← hpi_at hk_p hnl_p hay_p hsw_p]; exact hpi_lt

private lemma rem_descent_two_aux {n : ℕ} {π : SignedPerm (n + 1)} {initCs cs : List (List ℤ)}
    {j : ℕ} {swapped : Finset ℕ} {ε : ℤ}
    (hop : OrderProperties n π initCs j cs swapped)
    (hsp : swapPred n π (cycleDecompToSignedPerm n cs)
      (cycleLast cs j).natAbs (cycleLast cs j + ε).natAbs = true)
    (hz_bds : 1 ≤ (cycleLast cs j).natAbs ∧ (cycleLast cs j).natAbs ≤ n)
    (hzme_bds : 1 ≤ (cycleLast cs j - ε).natAbs ∧ (cycleLast cs j - ε).natAbs ≤ n)
    (hzme_ne_z : (cycleLast cs j - ε).natAbs ≠ (cycleLast cs j).natAbs)
    (hzme_ne_zpe : (cycleLast cs j - ε).natAbs ≠ (cycleLast cs j + ε).natAbs) :
    let z := cycleLast cs j; let cs' := alg1While2 n π j n cs z.natAbs (z + ε).natAbs
    let σ := cycleDecompToSignedPerm n cs; let σ' := cycleDecompToSignedPerm n cs'
    (evalSigned σ (z - ε).natAbs < evalSigned σ (z + ε).natAbs →
      evalSigned σ' (z - ε).natAbs < evalSigned σ' z.natAbs) ∧
    (evalSigned σ (z + ε).natAbs < evalSigned σ (z - ε).natAbs →
      evalSigned σ' z.natAbs < evalSigned σ' (z - ε).natAbs) := by
  dsimp only [alg1While2]; set z := cycleLast cs j; set σ := cycleDecompToSignedPerm n cs
  set res := alg1While2WithPairs n π j n cs z.natAbs (z + ε).natAbs
  set σ' := cycleDecompToSignedPerm n res.1
  have hev_z : evalSigned σ' z.natAbs = evalSigned σ (z + ε).natAbs := evalSigned_res_z hop hsp
  have hne' := evalSigned_ne_of_ne' σ' hzme_bds.1 hzme_bds.2 hz_bds.1 hz_bds.2 hzme_ne_z
  rw [hev_z] at hne' ⊢
  by_cases hmem : (z - ε).natAbs ∈ res.2.flatMap fun q ↦ [q.1, q.2]
  · have heq : evalSigned σ' (z - ε).natAbs = evalSigned σ (z - ε).natAbs :=
      evalSigned_res_of_mem_sw_ne hop hsp hmem hzme_ne_z hzme_ne_zpe
    rw [heq]; exact ⟨id, id⟩
  · have habs : |evalSigned σ' (z - ε).natAbs - evalSigned σ (z - ε).natAbs| ≤ 1 :=
      abs_sub_evalSigned_res_le_one_of_not_swapped hop hsp hzme_bds.1 hzme_bds.2 hmem
    rw [abs_le] at habs; exact ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩

/-- Lemma 3.21(a) (`\label{lem:removeddescent2}`, `main.tex:657, 663`): if
`d₂ = min(|z|, |z - ε|) ∈ [n - 1] ∩ Des_Δ(π, σ)` and `σ(|z - ε|) < σ(|z + ε|)`, then
`d₂ ∉ Des_Δ(π, σ')`. -/
theorem rem_descent_two_a {n : ℕ} {π : SignedPerm (n + 1)} {initCs cs : List (List ℤ)}
    {j : ℕ} {swapped : Finset ℕ} {ε : ℤ}
    (hop : OrderProperties n π initCs j cs swapped) (hε : ε = -1 ∨ ε = 1) (hsp : swapPred n π
      (cycleDecompToSignedPerm n cs) (cycleLast cs j).natAbs (cycleLast cs j + ε).natAbs = true)
    (hbds : 1 ≤ min (cycleLast cs j).natAbs (cycleLast cs j - ε).natAbs ∧
      min (cycleLast cs j).natAbs (cycleLast cs j - ε).natAbs ≤ n - 1)
    (hd₂_in : min (cycleLast cs j).natAbs (cycleLast cs j - ε).natAbs ∈
      desSymmDiff π (cycleDecompToSignedPerm n cs))
    (hzm_lt_zp : evalSigned (cycleDecompToSignedPerm n cs) (cycleLast cs j - ε).natAbs <
      evalSigned (cycleDecompToSignedPerm n cs) (cycleLast cs j + ε).natAbs) :
    let z := cycleLast cs j; let cs' := alg1While2 n π j n cs z.natAbs (z + ε).natAbs
    min z.natAbs (z - ε).natAbs ∉ desSymmDiff π (cycleDecompToSignedPerm n cs') := by
  dsimp only [alg1While2]; set z := cycleLast cs j; set σ := cycleDecompToSignedPerm n cs
  have hj := (alg1While2WithPairs_chain hop hsp (cycle_len_le hop.isCycleDecomp j)).1
  have hz_bds := cycleLast_natAbs_bds hop.isCycleDecomp hj
  obtain ⟨hzme_bds, hdiff_m, hzme_ne_z, hzme_ne_zpe⟩ :=
    zme_bds_of_min_bds hz_bds.1 hz_bds.2 hε hbds
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hpi_m_lt, _⟩ := alg1While2WithPairs_chain hop
    ((swapPred_eq_true_iff _ _ _ _ _).mpr ⟨hdiff_m, hbds, hd₂_in⟩)
    (cycle_len_le hop.isCycleDecomp j)
  have hsig'_lt := (rem_descent_two_aux hop hsp hz_bds hzme_bds hzme_ne_z hzme_ne_zpe).1 hzm_lt_zp
  rw [not_mem_desSymmDiff_pair_iff hz_bds.1 hz_bds.2 hzme_bds.1 hzme_bds.2 hdiff_m]
  exact ⟨fun h ↦ absurd h (lt_asymm hpi_m_lt), fun h ↦ absurd h (lt_asymm hsig'_lt)⟩

/-- Lemma 3.21(b) (`\label{lem:removeddescent2}`, `main.tex:658, 665`): if
`d₂ = min(|z|, |z - ε|) ∈ [n - 1] \ Des_Δ(π, σ)` and `¬ (σ(|z|) < σ(|z - ε|) < σ(|z + ε|))`,
then `d₂ ∉ Des_Δ(π, σ')`. -/
theorem rem_descent_two_b {n : ℕ} {π : SignedPerm (n + 1)} {initCs cs : List (List ℤ)}
    {j : ℕ} {swapped : Finset ℕ} {ε : ℤ}
    (hop : OrderProperties n π initCs j cs swapped) (hε : ε = -1 ∨ ε = 1) (hsp : swapPred n π
      (cycleDecompToSignedPerm n cs) (cycleLast cs j).natAbs (cycleLast cs j + ε).natAbs = true)
    (hbds : 1 ≤ min (cycleLast cs j).natAbs (cycleLast cs j - ε).natAbs ∧
      min (cycleLast cs j).natAbs (cycleLast cs j - ε).natAbs ≤ n - 1)
    (hd₂_not : min (cycleLast cs j).natAbs (cycleLast cs j - ε).natAbs ∉
      desSymmDiff π (cycleDecompToSignedPerm n cs))
    (h_no_betw : ¬ (evalSigned (cycleDecompToSignedPerm n cs) (cycleLast cs j).natAbs <
        evalSigned (cycleDecompToSignedPerm n cs) (cycleLast cs j - ε).natAbs ∧
      evalSigned (cycleDecompToSignedPerm n cs) (cycleLast cs j - ε).natAbs <
        evalSigned (cycleDecompToSignedPerm n cs) (cycleLast cs j + ε).natAbs)) :
    let z := cycleLast cs j; let cs' := alg1While2 n π j n cs z.natAbs (z + ε).natAbs
    min z.natAbs (z - ε).natAbs ∉ desSymmDiff π (cycleDecompToSignedPerm n cs') := by
  dsimp only [alg1While2]; set z := cycleLast cs j; set σ := cycleDecompToSignedPerm n cs
  obtain ⟨_, hbds_p, _⟩ := (swapPred_eq_true_iff _ _ _ _ _).mp hsp
  obtain ⟨hj, _, _, _, _, _, _, _, _, _, _, hsig_lt, _⟩ :=
    alg1While2WithPairs_chain hop hsp (cycle_len_le hop.isCycleDecomp j)
  have hz_bds := cycleLast_natAbs_bds hop.isCycleDecomp hj
  have hzpe_bds := (consec_of_min_bds hz_bds.1 hz_bds.2 hε hbds_p).1
  obtain ⟨hzme_bds, hdiff_m, hzme_ne_z, hzme_ne_zpe⟩ :=
    zme_bds_of_min_bds hz_bds.1 hz_bds.2 hε hbds
  have heq_pi :=
    (not_mem_desSymmDiff_pair_iff hz_bds.1 hz_bds.2 hzme_bds.1 hzme_bds.2 hdiff_m).mp hd₂_not
  rw [not_mem_desSymmDiff_pair_iff hz_bds.1 hz_bds.2 hzme_bds.1 hzme_bds.2 hdiff_m]
  have haux := rem_descent_two_aux hop hsp hz_bds hzme_bds hzme_ne_z hzme_ne_zpe
  rcases lt_or_gt_of_ne (evalSigned_ne_of_ne' σ hzme_bds.1 hzme_bds.2 hz_bds.1 hz_bds.2
      hzme_ne_z) with hlt_mz | hgt_zm
  · have hsig'_lt := haux.1 (lt_trans hlt_mz hsig_lt)
    exact ⟨fun h ↦ absurd (heq_pi.mp h) (lt_asymm hlt_mz), fun h ↦ absurd h (lt_asymm hsig'_lt)⟩
  · have hne_mp := evalSigned_ne_of_ne' σ hzme_bds.1 hzme_bds.2 hzpe_bds.1 hzpe_bds.2 hzme_ne_zpe
    exact ⟨fun _ ↦ haux.2 (lt_of_le_of_ne (not_lt.mp fun h ↦ h_no_betw ⟨hgt_zm, h⟩) hne_mp.symm),
      fun _ ↦ heq_pi.mpr hgt_zm⟩

/-- Lemma 3.22(a) (`\label{lem:removeddescent3}`, `main.tex:671, 677`): if
`d₃ = min(|z + ε|, |z + 2ε|) ∈ [n - 1] ∩ Des_Δ(π, σ)`, then `d₃ ∉ Des_Δ(π, σ')`. -/
theorem rem_descent_three_a {n : ℕ} {π : SignedPerm (n + 1)} {initCs cs : List (List ℤ)}
    {j : ℕ} {swapped : Finset ℕ} {ε : ℤ}
    (hop : OrderProperties n π initCs j cs swapped) (hε : ε = -1 ∨ ε = 1) (hsp : swapPred n π
      (cycleDecompToSignedPerm n cs) (cycleLast cs j).natAbs (cycleLast cs j + ε).natAbs = true)
    (hbds : 1 ≤ min (cycleLast cs j + ε).natAbs (cycleLast cs j + 2 * ε).natAbs ∧
      min (cycleLast cs j + ε).natAbs (cycleLast cs j + 2 * ε).natAbs ≤ n - 1)
    (hd₃_in : min (cycleLast cs j + ε).natAbs (cycleLast cs j + 2 * ε).natAbs ∈
      desSymmDiff π (cycleDecompToSignedPerm n cs)) :
    let z := cycleLast cs j; let cs' := alg1While2 n π j n cs z.natAbs (z + ε).natAbs
    min (z + ε).natAbs (z + 2 * ε).natAbs ∉ desSymmDiff π (cycleDecompToSignedPerm n cs') := by
  dsimp only [alg1While2]; set z := cycleLast cs j
  set res := alg1While2WithPairs n π j n cs z.natAbs (z + ε).natAbs
  set σ := cycleDecompToSignedPerm n cs; set σ' := cycleDecompToSignedPerm n res.1
  obtain ⟨hcd', hlen', hclen', _⟩ := res_props hop.isCycleDecomp π j n z.natAbs (z + ε).natAbs
  obtain ⟨hj, _, _, k, _, _, _, hk, hnl, hay, _, _, _, _, _, _, _, _, _, _, hunsw⟩ :=
    alg1While2WithPairs_chain hop hsp (cycle_len_le hop.isCycleDecomp j)
  have hz_bds := cycleLast_natAbs_bds hop.isCycleDecomp hj
  have hzpe_bds := (consec_of_min_bds hz_bds.1 hz_bds.2 hε
    ((swapPred_eq_true_iff _ _ _ _ _).mp hsp).2.1).1
  obtain ⟨hz2_bds, hdiff_3, hz2_ne_z, hz2_ne_zpe⟩ :=
    z2e_bds_of_min_bds hzpe_bds.1 hzpe_bds.2 hε hbds
  have hd_cases := hop.op_descents (min (z + ε).natAbs (z + 2 * ε).natAbs) hbds.1 hbds.2 hd₃_in
  obtain ⟨p₁, p₂, hjp₁, hl₁, ha₁, hp12, hnl₂, ha₂, hpi_lt, _⟩ :
      ∃ p₁ p₂ : ℕ × ℕ, j ≤ p₁.1 ∧ IsLastPos cs p₁ ∧
        (entryAt cs p₁).natAbs = (z + 2 * ε).natAbs ∧ p₁.1 < p₂.1 ∧ IsNonLastPos cs p₂ ∧
        (entryAt cs p₂).natAbs = (z + ε).natAbs ∧
        evalSigned π (z + ε).natAbs < evalSigned π (z + 2 * ε).natAbs ∧
        evalSigned σ (z + 2 * ε).natAbs < evalSigned σ (z + ε).natAbs := by
    rcases hdiff_3 with h1 | h2
    · rw [Nat.min_eq_left (h1 ▸ Nat.le_succ _), h1] at hd_cases
      exact hd_cases.elim (fun ⟨_, _, _, hl₁, ha₁, _⟩ ↦ False.elim
        (false_of_isLastPos_eq_isNonLastPos hop.isCycleDecomp hl₁ hnl (ha₁.trans hay.symm))) id
    · rw [Nat.min_eq_right (h2 ▸ Nat.le_succ _), h2] at hd_cases
      exact hd_cases.elim id (fun ⟨_, _, _, hl₁, ha₁, _⟩ ↦ False.elim
        (false_of_isLastPos_eq_isNonLastPos hop.isCycleDecomp hl₁ hnl (ha₁.trans hay.symm)))
  have hjk₂ : j < p₁.1 := by
    have := lastPos_fst_ne hop.isCycleDecomp hl₁ hj (ha₁ ▸ hz2_ne_z); omega
  have hk_eq : p₂.1 = k :=
    congrArg Prod.fst (inj_pos_of_natAbs_eq' hop.isCycleDecomp hnl₂.1 hnl.1 (ha₂.trans hay.symm))
  have hk₂k : p₁.1 < k := hk_eq ▸ hp12
  have hk₂ := lt_trans hk₂k hk; have hk₂' : p₁.1 < res.1.length := hlen' ▸ hk₂
  have hev_z2' : evalSigned σ' (z + 2 * ε).natAbs = cycleHead cs p₁.1 := by
    have hne : ∀ r < (cs.getD p₁.1 []).length, entryAt res.1 (p₁.1, r) = entryAt cs (p₁.1, r) :=
      fun r hr ↦ (hunsw (p₁.1, r) (mk_mem_allPositions hk₂ hr) fun _ _ ↦
        ⟨fun h ↦ by cases h; omega, fun h ↦ by cases h; omega⟩).1
    rw [← ha₁, entryAt_of_isLastPos hl₁, ← show cycleLast res.1 p₁.1 = cycleLast cs p₁.1 by
      rw [← entryAt_last hcd' hk₂', ← entryAt_last hop.isCycleDecomp hk₂, hclen']
      exact hne _ (Nat.sub_lt (cycle_len_pos hop.isCycleDecomp hk₂) Nat.zero_lt_one),
      evalSigned_cycleLast hcd' hk₂']; exact hne 0 (cycle_len_pos hop.isCycleDecomp hk₂)
  have hhead_lt : evalSigned σ z.natAbs < evalSigned σ' (z + 2 * ε).natAbs := by
    rw [evalSigned_cycleLast hop.isCycleDecomp hj, hev_z2']; exact hop.op_first.1 j p₁.1 hjk₂ hk₂
  have hev_zpe : |evalSigned σ' (z + ε).natAbs - evalSigned σ z.natAbs| ≤ 1 :=
    (evalSigned_res_zpe hop hε hsp).2
  have hne' : evalSigned σ' (z + ε).natAbs ≠ evalSigned σ' (z + 2 * ε).natAbs :=
    evalSigned_ne_of_ne' σ' hzpe_bds.1 hzpe_bds.2 hz2_bds.1 hz2_bds.2 hz2_ne_zpe.symm
  rw [abs_le] at hev_zpe
  have hsig'_lt : evalSigned σ' (z + ε).natAbs < evalSigned σ' (z + 2 * ε).natAbs := by omega
  rw [not_mem_desSymmDiff_pair_iff hzpe_bds.1 hzpe_bds.2 hz2_bds.1 hz2_bds.2 hdiff_3]
  exact ⟨fun _ ↦ hsig'_lt, fun _ ↦ hpi_lt⟩

/-- Lemma 3.22(b) (`\label{lem:removeddescent3}`, `main.tex:672, 679`): if
`d₃ = min(|z + ε|, |z + 2ε|) ∈ [n - 1] \ Des_Δ(π, σ)` and `σ(|z + ε|) < σ(|z + 2ε|)`, then
`d₃ ∉ Des_Δ(π, σ')`. -/
theorem rem_descent_three_b {n : ℕ} {π : SignedPerm (n + 1)} {initCs cs : List (List ℤ)}
    {j : ℕ} {swapped : Finset ℕ} {ε : ℤ}
    (hop : OrderProperties n π initCs j cs swapped) (hε : ε = -1 ∨ ε = 1) (hsp : swapPred n π
      (cycleDecompToSignedPerm n cs) (cycleLast cs j).natAbs (cycleLast cs j + ε).natAbs = true)
    (hbds : 1 ≤ min (cycleLast cs j + ε).natAbs (cycleLast cs j + 2 * ε).natAbs ∧
      min (cycleLast cs j + ε).natAbs (cycleLast cs j + 2 * ε).natAbs ≤ n - 1)
    (hd₃_not : min (cycleLast cs j + ε).natAbs (cycleLast cs j + 2 * ε).natAbs ∉
      desSymmDiff π (cycleDecompToSignedPerm n cs))
    (hzp_lt : evalSigned (cycleDecompToSignedPerm n cs) (cycleLast cs j + ε).natAbs <
      evalSigned (cycleDecompToSignedPerm n cs) (cycleLast cs j + 2 * ε).natAbs) :
    let z := cycleLast cs j; let cs' := alg1While2 n π j n cs z.natAbs (z + ε).natAbs
    min (z + ε).natAbs (z + 2 * ε).natAbs ∉ desSymmDiff π (cycleDecompToSignedPerm n cs') := by
  dsimp only [alg1While2]; set z := cycleLast cs j
  set res := alg1While2WithPairs n π j n cs z.natAbs (z + ε).natAbs
  set σ := cycleDecompToSignedPerm n cs; set σ' := cycleDecompToSignedPerm n res.1
  obtain ⟨hdiff_p, hbds_p, _⟩ := (swapPred_eq_true_iff _ _ _ _ _).mp hsp
  obtain ⟨hj, _, _, k, r₀, s, _, hk, hnl, hay, _, hsig_lt, _, hs1, _, hs_r0, hpairs, hcont,
      _, _, _⟩ := alg1While2WithPairs_chain hop hsp (cycle_len_le hop.isCycleDecomp j)
  have hlj_pos := cycle_len_pos hop.isCycleDecomp hj
  have hr0_lt : r₀ + 1 < (cs.getD k []).length := hnl.2
  have hz_bds := cycleLast_natAbs_bds hop.isCycleDecomp hj
  have hzpe_bds := (consec_of_min_bds hz_bds.1 hz_bds.2 hε hbds_p).1
  obtain ⟨hz2_bds, hdiff_3, hz2_ne_z, hz2_ne_zpe⟩ :=
    z2e_bds_of_min_bds hzpe_bds.1 hzpe_bds.2 hε hbds
  have hpi_lt : evalSigned π (z + ε).natAbs < evalSigned π (z + 2 * ε).natAbs :=
    ((not_mem_desSymmDiff_pair_iff hzpe_bds.1 hzpe_bds.2 hz2_bds.1 hz2_bds.2 hdiff_3).mp
      hd₃_not).mpr hzp_lt
  have hsig_gap : evalSigned σ z.natAbs + 2 ≤ evalSigned σ (z + 2 * ε).natAbs := by
    have : evalSigned σ z.natAbs < evalSigned σ (z + ε).natAbs := hsig_lt; omega
  have hev_zpe : |evalSigned σ' (z + ε).natAbs - evalSigned σ z.natAbs| ≤ 1 :=
    (evalSigned_res_zpe hop hε hsp).2
  have hne' : evalSigned σ' (z + ε).natAbs ≠ evalSigned σ' (z + 2 * ε).natAbs :=
    evalSigned_ne_of_ne' σ' hzpe_bds.1 hzpe_bds.2 hz2_bds.1 hz2_bds.2 hz2_ne_zpe.symm
  rw [abs_le] at hev_zpe
  have hsig'_lt : evalSigned σ' (z + ε).natAbs < evalSigned σ' (z + 2 * ε).natAbs := by
    rcases eq_or_lt_of_le hs1 with rfl | hs2
    · have hcs'_eq : res.1 = swapEntries cs z.natAbs (z + ε).natAbs := by
        rw [fst_alg1While2WithPairs_eq_foldl, hpairs]
        simp only [List.range_one, List.map_singleton, Nat.sub_zero,
          entryAt_last hop.isCycleDecomp hj, hay, List.foldl_cons, List.foldl_nil]; rfl
      have hev_z2' : evalSigned σ' (z + 2 * ε).natAbs =
          swapAbsVal z.natAbs (z + ε).natAbs (evalSigned σ (z + 2 * ε).natAbs) := by
        dsimp only [σ', σ]
        rw [hcs'_eq, evalSigned_cycleDecompToSignedPerm_swapEntries hop.isCycleDecomp hz_bds
          hzpe_bds hz2_bds.1 hz2_bds.2, ite_false_eq hz2_ne_z, ite_false_eq hz2_ne_zpe]
      have hdiff_abs :=
        abs_sub_swapAbsVal_le_one (w := evalSigned σ (z + 2 * ε).natAbs) hdiff_p
      rw [← hev_z2', abs_le] at hdiff_abs; omega
    · have hnot_sw : (z + 2 * ε).natAbs ∉ res.2.flatMap fun q ↦ [q.1, q.2] := by
        intro hmem; rw [hpairs, List.mem_flatMap] at hmem
        obtain ⟨_, hq_m, hq_i⟩ := hmem; obtain ⟨t, ht_r, rfl⟩ := List.mem_map.mp hq_m
        have ht_lt : t < s := List.mem_range.mp ht_r
        have hz_eq_head : evalSigned σ z.natAbs = cycleHead cs j :=
          evalSigned_cycleLast hop.isCycleDecomp hj
        rcases eq_or_ne t 0 with rfl | ht0
        · simp only [Nat.sub_zero, entryAt_last hop.isCycleDecomp hj, hay, List.mem_cons,
            List.not_mem_nil, or_false] at hq_i; exact hq_i.elim hz2_ne_z hz2_ne_zpe
        · rcases List.mem_cons.mp hq_i with hj_eq | hk_eq
          · dsimp only at hj_eq
            have hsig_val : evalSigned σ (z + 2 * ε).natAbs =
                entryAt cs (j, (cs.getD j []).length - 1 - t + 1) := by
              rw [evalSigned_eq_entryAt_nextPos hop.isCycleDecomp
                (mk_mem_allPositions hj (by omega)) hj_eq.symm]
              dsimp [nextPos]; rw [ite_true_eq (by omega)]
            have := hop.op_first.2 j hj j le_rfl ((cs.getD j []).length - 1 - t + 1) (by omega)
            omega
          · have hk_eq' : (entryAt cs (k, r₀ - t)).natAbs = (z + 2 * ε).natAbs :=
              (List.mem_singleton.mp hk_eq).symm; set t' := t - 1
            have hsig_val : evalSigned σ (z + 2 * ε).natAbs = entryAt cs (k, r₀ - t') := by
              rw [evalSigned_eq_entryAt_nextPos hop.isCycleDecomp
                (mk_mem_allPositions hk (by omega)) hk_eq']
              dsimp [nextPos]; rw [ite_true_eq (by omega)]
              exact congrArg (entryAt cs) (Prod.ext rfl (by omega))
            obtain ⟨_, _, hsgn_t', _⟩ := hcont t' (by omega)
            rcases eq_or_ne t 1 with rfl | ht2
            · simp only [show t' = 0 from rfl, Nat.sub_zero,
                entryAt_last hop.isCycleDecomp hj] at hsgn_t' hsig_val
              have hek : entryAt cs (k, r₀) = z + ε := by
                rw [← Int.sign_mul_natAbs (entryAt cs (k, r₀)), ← hsgn_t', hay]
                exact sign_mul_add_eps_eq (fun h0 ↦ absurd (h0 ▸ hz_bds.1) (by decide))
                  hε hzpe_bds.1
              have hz_le_head : z ≤ cycleHead cs j := by
                dsimp only [z]; rw [← entryAt_last hop.isCycleDecomp hj]
                exact hop.op_first.2 j hj j le_rfl _ (by omega)
              rw [hsig_val, hek] at hsig_gap; rcases hε with rfl | rfl <;> omega
            · obtain ⟨hq1, hq2, hqdiff⟩ := mem_pairs_alg1While2WithPairs_bounds
                (hpairs ▸ List.mem_map_of_mem (List.mem_range.mpr (by omega : t' < s)))
              dsimp only at hq1 hq2
              have hv_le_u1 := le_add_one_of_sign_eq (fun h0 ↦ absurd (h0 ▸ hq1.1) (by decide))
                (fun h0 ↦ absurd (h0 ▸ hq2.1) (by decide)) hsgn_t' hqdiff
              have hle := le_trans hv_le_u1 (Int.add_le_add_right (hop.op_first.2 j hj j le_rfl _
                (by omega : (cs.getD j []).length - 1 - t' < (cs.getD j []).length)) 1)
              rw [← hsig_val] at hle; omega
      have habs : |evalSigned σ' (z + 2 * ε).natAbs - evalSigned σ (z + 2 * ε).natAbs| ≤ 1 :=
        abs_sub_evalSigned_res_le_one_of_not_swapped hop hsp hz2_bds.1 hz2_bds.2 hnot_sw
      rw [abs_le] at habs; omega
  rw [not_mem_desSymmDiff_pair_iff hzpe_bds.1 hzpe_bds.2 hz2_bds.1 hz2_bds.2 hdiff_3]
  exact ⟨fun _ ↦ hsig'_lt, fun _ ↦ hpi_lt⟩

end RemovedDescentsTwoAndThree

section SwapAndOrderDescents

private lemma ne_z_and_zpe_of_ne_mins {d : ℕ} {z ε : ℤ} (hε : ε = -1 ∨ ε = 1)
    (hz1 : 1 ≤ z.natAbs) (h1 : d ≠ min z.natAbs (z + ε).natAbs)
    (h2 : d ≠ min z.natAbs (z - ε).natAbs) (h3 : d ≠ min (z + ε).natAbs (z + 2 * ε).natAbs) :
    d ≠ z.natAbs ∧ d + 1 ≠ z.natAbs ∧ d ≠ (z + ε).natAbs ∧ d + 1 ≠ (z + ε).natAbs := by
  rcases hε with rfl | rfl <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

private lemma crossing_pair_impossible {n : ℕ} {π : SignedPerm (n + 1)}
    {initCs cs : List (List ℤ)} {j : ℕ} {swapped : Finset ℕ} {ε : ℤ}
    (hop : OrderProperties n π initCs j cs swapped) (hsp : swapPred n π
      (cycleDecompToSignedPerm n cs) (cycleLast cs j).natAbs (cycleLast cs j + ε).natAbs = true)
    {a b : ℕ} (ha1 : 1 ≤ a) (han : a ≤ n) (hb1 : 1 ≤ b) (hbn : b ≤ n)
    (hdiff : a + 1 = b ∨ b + 1 = a)
    (ha_z : a ≠ (cycleLast cs j).natAbs) (ha_zp : a ≠ (cycleLast cs j + ε).natAbs)
    (hb_z : b ≠ (cycleLast cs j).natAbs) (hb_zp : b ≠ (cycleLast cs j + ε).natAbs)
    (hlt_before : evalSigned (cycleDecompToSignedPerm n cs) a <
      evalSigned (cycleDecompToSignedPerm n cs) b)
    (hlt_after : evalSigned (cycleDecompToSignedPerm n
        (alg1While2 n π j n cs (cycleLast cs j).natAbs (cycleLast cs j + ε).natAbs)) b <
      evalSigned (cycleDecompToSignedPerm n
        (alg1While2 n π j n cs (cycleLast cs j).natAbs (cycleLast cs j + ε).natAbs)) a) :
    False := by
  dsimp only [alg1While2] at hlt_after
  set res := alg1While2WithPairs n π j n cs (cycleLast cs j).natAbs (cycleLast cs j + ε).natAbs
  set σ := cycleDecompToSignedPerm n cs; set σ' := cycleDecompToSignedPerm n res.1
  set sw := res.2.flatMap fun q ↦ [q.1, q.2]
  have hstep_not : ∀ {x y : ℕ}, 1 ≤ y → y ≤ n → x ≠ (cycleLast cs j).natAbs →
      x ≠ (cycleLast cs j + ε).natAbs → y ≠ (cycleLast cs j).natAbs →
      y ≠ (cycleLast cs j + ε).natAbs →
      (evalSigned σ x < evalSigned σ y ∧ evalSigned σ' y < evalSigned σ' x ∨
       evalSigned σ y < evalSigned σ x ∧ evalSigned σ' x < evalSigned σ' y) →
      x ∉ sw := fun {x y} hy1 hyn hxz hxzp hyz hyzp hord hx ↦ by
    have h1 : evalSigned σ' x = evalSigned σ x := evalSigned_res_of_mem_sw_ne hop hsp hx hxz hxzp
    by_cases hy : y ∈ sw
    · have h2 : evalSigned σ' y = evalSigned σ y :=
        evalSigned_res_of_mem_sw_ne hop hsp hy hyz hyzp
      rcases hord with h | h <;> omega
    · have h2 : |evalSigned σ' y - evalSigned σ y| ≤ 1 :=
        abs_sub_evalSigned_res_le_one_of_not_swapped hop hsp hy1 hyn hy
      rw [abs_le] at h2; rcases hord with h | h <;> omega
  have ha_not : a ∉ sw := hstep_not hb1 hbn ha_z ha_zp hb_z hb_zp (Or.inl ⟨hlt_before, hlt_after⟩)
  have hb_not : b ∉ sw := hstep_not ha1 han hb_z hb_zp ha_z ha_zp (Or.inr ⟨hlt_before, hlt_after⟩)
  have habs_a : |evalSigned σ' a - evalSigned σ a| ≤ 1 :=
    abs_sub_evalSigned_res_le_one_of_not_swapped hop hsp ha1 han ha_not
  have habs_b : |evalSigned σ' b - evalSigned σ b| ≤ 1 :=
    abs_sub_evalSigned_res_le_one_of_not_swapped hop hsp hb1 hbn hb_not
  rw [abs_le] at habs_a habs_b
  have heq_a' : evalSigned σ' a = evalSigned σ b := by omega
  have hne_a : evalSigned σ' a ≠ evalSigned σ a := by omega
  have hsig_sgn : (evalSigned σ a).sign = (evalSigned σ b).sign := sign_eq_of_abs_diff_le_one
    (fun h0 ↦ absurd (h0 ▸ (evalSigned_natAbs_bds σ ha1 han).1) (by decide))
    (fun h0 ↦ absurd (h0 ▸ (evalSigned_natAbs_bds σ hb1 hbn).1) (by decide))
    (by rw [abs_le]; omega)
  obtain ⟨_, hpair⟩ := step_swap_of_evalSigned_res_ne hop hsp ha1 han ha_not hne_a
  dsimp only [σ, σ'] at heq_a'; rw [heq_a'] at hpair
  obtain ⟨hj, _, _, k, r₀, s, hjk, hk, hnl, hay, _, _, _, _, hs_lj, hs_r0, hpairs, _, _, _, _⟩ :=
    alg1While2WithPairs_chain hop hsp (cycle_len_le hop.isCycleDecomp j)
  have hlj_pos := cycle_len_pos hop.isCycleDecomp hj
  have hr0_lt : r₀ + 1 < (cs.getD k []).length := hnl.2
  obtain ⟨k', r₀', s', _, _, hnl', hay', _, _, _, hpairs', hp_cont⟩ :=
    alg1While2_continued_swaps hop hsp
  obtain ⟨t, ht_s, ht_abs⟩ : ∃ t < s,
      ((entryAt cs (j, (cs.getD j []).length - 1 - t)).natAbs = (evalSigned σ a).natAbs ∧
       (entryAt cs (k, r₀ - t)).natAbs = (evalSigned σ b).natAbs) ∨
      ((entryAt cs (j, (cs.getD j []).length - 1 - t)).natAbs = (evalSigned σ b).natAbs ∧
       (entryAt cs (k, r₀ - t)).natAbs = (evalSigned σ a).natAbs) := by
    rcases hpair with h | h <;> obtain ⟨t, ht_r, ht_eq⟩ := List.mem_map.mp (hpairs ▸ h) <;>
      exact ⟨t, List.mem_range.mp ht_r,
        by first | exact Or.inl (Prod.mk.inj ht_eq) | exact Or.inr (Prod.mk.inj ht_eq)⟩
  obtain ⟨pa, hpa, hpa_abs⟩ := exists_mem_allPositions_of_mem_Icc hop.isCycleDecomp ha1 han
  obtain ⟨pb, hpb, hpb_abs⟩ := exists_mem_allPositions_of_mem_Icc hop.isCycleDecomp hb1 hbn
  set px := (j, (cs.getD j []).length - 1 - t); set py := (k, r₀ - t)
  have hpx_mem : px ∈ allPositions cs := mk_mem_allPositions hj (by omega)
  have hpy_mem : py ∈ allPositions cs := mk_mem_allPositions hk (by omega)
  have go : ∀ {u v : ℕ} {pu pv : ℕ × ℕ}, u + 1 = v ∨ v + 1 = u → u ∉ sw →
      u ≠ (cycleLast cs j).natAbs → (evalSigned σ u).sign = (evalSigned σ v).sign →
      pu ∈ allPositions cs → (entryAt cs pu).natAbs = u →
      pv ∈ allPositions cs → (entryAt cs pv).natAbs = v →
      (entryAt cs px).natAbs = (evalSigned σ u).natAbs →
      (entryAt cs py).natAbs = (evalSigned σ v).natAbs → False := by
    intro u v pu pv huv hu_not hu_z huv_sgn hpu hpu_abs hpv hpv_abs hx_abs hy_abs
    have hqu := nextPos_spec hop.isCycleDecomp hpu; have hqv := nextPos_spec hop.isCycleDecomp hpv
    have hev_u := evalSigned_eq_entryAt_nextPos hop.isCycleDecomp hpu hpu_abs
    have hev_v := evalSigned_eq_entryAt_nextPos hop.isCycleDecomp hpv hpv_abs
    have hnj := inj_pos_of_natAbs_eq' hop.isCycleDecomp hqu.1 hpx_mem (by rw [← hev_u, ← hx_abs])
    have hnk := inj_pos_of_natAbs_eq' hop.isCycleDecomp hqv.1 hpy_mem (by rw [← hev_v, ← hy_abs])
    have hxy_sgn : (entryAt cs px).sign = (entryAt cs py).sign := by
      rw [← hnj, ← hev_u, ← hnk, ← hev_v]; exact huv_sgn
    have hpx_pos : 0 < px.2 := by
      by_contra h0; obtain ⟨_, ⟨_, hpu_eq⟩ | ⟨_, _⟩⟩ := prev_of_nextPos_eq hop.isCycleDecomp hpu
          (hnj.trans (Prod.ext rfl (by omega) : px = (j, 0)))
      · rw [hpu_eq, entryAt_last hop.isCycleDecomp hj] at hpu_abs; exact hu_z hpu_abs.symm
      · omega
    have hpy_pos : 0 < py.2 := by
      by_contra h0; have hpy_eq : py = (k, 0) := Prod.ext rfl (by omega)
      obtain ⟨hh_pos, r, hr_lt, _, _, hmem_pair, _, hu_neg⟩ :=
        cycleHead_pos_and_partner_eq_of_mem_swaps hop hjk hk (List.mem_flatMap.mpr
          ⟨_, hpairs ▸ List.mem_map_of_mem (List.mem_range.mpr ht_s), by
            change (cycleHead cs k).natAbs ∈ [(entryAt cs px).natAbs, (entryAt cs py).natAbs]
            rw [hpy_eq]; exact List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)⟩)
      obtain ⟨u', hu_r, hu_eq⟩ := List.mem_map.mp (hpairs ▸ hmem_pair)
      have hu_r' := List.mem_range.mp hu_r; obtain ⟨hu1, hu2⟩ := Prod.mk.inj hu_eq
      have h2 := (Prod.mk.inj (inj_pos_of_natAbs_eq' hop.isCycleDecomp
        (mk_mem_allPositions hk (by omega))
        (mk_mem_allPositions hk (cycle_len_pos hop.isCycleDecomp hk)) hu2)).2
      have h1 : r₀ - t = 0 := by change py.2 = 0; rw [hpy_eq]
      have hpx_eq := inj_pos_of_natAbs_eq' hop.isCycleDecomp hpx_mem
        (mk_mem_allPositions hj hr_lt) (by rw [show u' = t by omega] at hu1; exact hu1)
      rw [Int.sign_eq_neg_one_of_neg (hpx_eq ▸ hu_neg),
        Int.sign_eq_one_of_pos (by rw [hpy_eq]; exact hh_pos)] at hxy_sgn; norm_num at hxy_sgn
    obtain ⟨_, ⟨h0, _⟩ | ⟨_, hpu_eq, _⟩⟩ := prev_of_nextPos_eq hop.isCycleDecomp hpu hnj
    · exact absurd h0 (Nat.ne_of_gt hpx_pos)
    obtain ⟨_, ⟨h0, _⟩ | ⟨_, hpv_eq, _⟩⟩ := prev_of_nextPos_eq hop.isCycleDecomp hpv hnk
    · exact absurd h0 (Nat.ne_of_gt hpy_pos)
    have hprev : ∀ {p q : ℕ × ℕ}, 0 < p.2 → q = (p.1, p.2 - 1) →
        prevAtPos cs p = entryAt cs q := fun h0 hq ↦ by
      rw [hq]; dsimp only [prevAtPos]
      rw [ite_false_eq (Nat.ne_of_gt h0), List.getD_eq_getElem?_getD]; rfl
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj
      (inj_pos_of_natAbs_eq' hop.isCycleDecomp hnl'.1 hnl.1 (hay'.trans hay.symm))
    rw [show s' = s by simpa using congrArg List.length (hpairs'.symm.trans hpairs)] at hp_cont
    have ht1_lt : t + 1 < s := by
      by_contra hge; obtain h0 | hsgn | hnot_c := (hp_cont t ht_s).mp (by omega)
      · exact Nat.ne_of_gt hpx_pos h0
      · exact hsgn hxy_sgn
      · exact hnot_c (by rwa [hprev hpx_pos hpu_eq, hprev hpy_pos hpv_eq, hpu_abs, hpv_abs])
    exact hu_not (List.mem_flatMap.mpr
      ⟨_, hpairs ▸ List.mem_map_of_mem (List.mem_range.mpr ht1_lt), by
        rw [← hpu_abs, show pu = (j, (cs.getD j []).length - 1 - (t + 1)) from
          hpu_eq.trans (Prod.ext rfl (by change (cs.getD j []).length - 1 - t - 1 = _; omega))]
        exact List.mem_cons_self⟩)
  rcases ht_abs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact go hdiff ha_not ha_z hsig_sgn hpa hpa_abs hpb hpb_abs h1 h2
  · exact go hdiff.symm hb_not hb_z hsig_sgn.symm hpb hpb_abs hpa hpa_abs h1 h2

/-- Lemma 3.23 (`\label{lem:SP4}`, `main.tex:682-688`): under `OrderProperties`, together with
the non-betweenness hypothesis (`lem:epsilon_orders`) when `d₂ ∈ [n - 1] \ Des_Δ` and the
ordering hypothesis when `d₂ ∈ [n - 1] ∩ Des_Δ`, swap property (IV) (`sp_descents`) holds for
`cs` at iteration `j` with direction `ε`. -/
theorem sp_descents_of_orderProperties {n : ℕ} {π : SignedPerm (n + 1)}
    {initCs cs : List (List ℤ)} {j : ℕ} {swapped : Finset ℕ} {ε : ℤ}
    (hop : OrderProperties n π initCs j cs swapped) (hε : ε = -1 ∨ ε = 1) (hsp : swapPred n π
      (cycleDecompToSignedPerm n cs) (cycleLast cs j).natAbs (cycleLast cs j + ε).natAbs = true)
    (h_no_betw : 1 ≤ min (cycleLast cs j).natAbs (cycleLast cs j - ε).natAbs ∧
        min (cycleLast cs j).natAbs (cycleLast cs j - ε).natAbs ≤ n - 1 →
      min (cycleLast cs j).natAbs (cycleLast cs j - ε).natAbs ∉
        desSymmDiff π (cycleDecompToSignedPerm n cs) →
      ¬ (evalSigned (cycleDecompToSignedPerm n cs) (cycleLast cs j).natAbs <
          evalSigned (cycleDecompToSignedPerm n cs) (cycleLast cs j - ε).natAbs ∧
        evalSigned (cycleDecompToSignedPerm n cs) (cycleLast cs j - ε).natAbs <
          evalSigned (cycleDecompToSignedPerm n cs) (cycleLast cs j + ε).natAbs))
    (h_zme_lt : 1 ≤ min (cycleLast cs j).natAbs (cycleLast cs j - ε).natAbs ∧
        min (cycleLast cs j).natAbs (cycleLast cs j - ε).natAbs ≤ n - 1 →
      min (cycleLast cs j).natAbs (cycleLast cs j - ε).natAbs ∈
        desSymmDiff π (cycleDecompToSignedPerm n cs) →
      evalSigned (cycleDecompToSignedPerm n cs) (cycleLast cs j - ε).natAbs <
        evalSigned (cycleDecompToSignedPerm n cs) (cycleLast cs j + ε).natAbs) :
    let z := cycleLast cs j; let cs' := alg1While2 n π j n cs z.natAbs (z + ε).natAbs
    let σ := cycleDecompToSignedPerm n cs; let σ' := cycleDecompToSignedPerm n cs'
    let d₁ := min z.natAbs (z + ε).natAbs; let d₂ := min z.natAbs (z - ε).natAbs
    let d₃ := min (z + ε).natAbs (z + 2 * ε).natAbs
    d₁ ∉ desSymmDiff π σ' ∧
    (1 ≤ d₂ ∧ d₂ ≤ n - 1 → d₂ ∉ desSymmDiff π σ') ∧
    (1 ≤ d₃ ∧ d₃ ≤ n - 1 →
      (d₃ ∈ desSymmDiff π σ → d₃ ∉ desSymmDiff π σ') ∧
      (d₃ ∉ desSymmDiff π σ →
        evalSigned σ (z + ε).natAbs < evalSigned σ (z + 2 * ε).natAbs →
        d₃ ∉ desSymmDiff π σ')) ∧
    (∀ d, 1 ≤ d → d ≤ n - 1 → d ≠ d₃ → d ∉ desSymmDiff π σ → d ∉ desSymmDiff π σ') := by
  dsimp only
  have h2 : 1 ≤ min (cycleLast cs j).natAbs (cycleLast cs j - ε).natAbs ∧
      min (cycleLast cs j).natAbs (cycleLast cs j - ε).natAbs ≤ n - 1 →
      min (cycleLast cs j).natAbs (cycleLast cs j - ε).natAbs ∉ desSymmDiff π
        (cycleDecompToSignedPerm n (alg1While2 n π j n cs
          (cycleLast cs j).natAbs (cycleLast cs j + ε).natAbs)) := fun hbds ↦ by
    by_cases hmem : min (cycleLast cs j).natAbs (cycleLast cs j - ε).natAbs ∈
        desSymmDiff π (cycleDecompToSignedPerm n cs)
    · exact rem_descent_two_a hop hε hsp hbds hmem (h_zme_lt hbds hmem)
    · exact rem_descent_two_b hop hε hsp hbds hmem (h_no_betw hbds hmem)
  refine ⟨rem_descent_one hop hε hsp, h2, fun hbds ↦
      ⟨fun hmem ↦ rem_descent_three_a hop hε hsp hbds hmem,
       fun hnot hlt ↦ rem_descent_three_b hop hε hsp hbds hnot hlt⟩,
      fun d hd1 hdn hd_ne3 hd_not hd_in' ↦ ?_⟩
  by_cases hd_eq2 : d = min (cycleLast cs j).natAbs (cycleLast cs j - ε).natAbs
  · exact h2 (hd_eq2 ▸ ⟨hd1, hdn⟩) (hd_eq2 ▸ hd_in')
  obtain ⟨_, _, hdes_p⟩ := (swapPred_eq_true_iff _ _ _ _ _).mp hsp
  have hz_bds := cycleLast_natAbs_bds hop.isCycleDecomp
    (alg1While2WithPairs_chain hop hsp (cycle_len_le hop.isCycleDecomp j)).1
  have hdisj := ne_z_and_zpe_of_ne_mins hε hz_bds.1
    (fun h ↦ hd_not (by rw [h]; exact hdes_p)) hd_eq2 hd_ne3
  have hd_lt : d < n := by omega
  have hdn1 : d < n + 1 := Nat.lt_succ_of_lt hd_lt
  have hd1_1 : 1 ≤ d + 1 := Nat.le_add_left 1 d
  have hdd1 : d ≠ d + 1 := Nat.ne_of_lt (Nat.lt_succ_self d)
  have heq_pi := (not_mem_desSymmDiff_pair_iff (a := d) (b := d + 1)
    hd1 hd_lt.le hd1_1 hd_lt (Or.inl rfl)).mp (by rwa [Nat.min_eq_left (Nat.le_succ d)])
  have hne_pi := (mem_desSymmDiff_iff π (cycleDecompToSignedPerm n
    (alg1While2 n π j n cs (cycleLast cs j).natAbs (cycleLast cs j + ε).natAbs)) d).mp hd_in'
  rw [mem_descentSet_iff, mem_descentSet_iff] at hne_pi
  simp only [hd_lt, hdn1, true_and] at hne_pi
  have hp_ne := evalSigned_ne_of_ne' π hd1 hdn1.le hd1_1 (Nat.succ_le_succ hd_lt.le) hdd1
  have hs_ne := evalSigned_ne_of_ne' (cycleDecompToSignedPerm n cs)
    hd1 hd_lt.le hd1_1 hd_lt hdd1
  have hs'_ne := evalSigned_ne_of_ne' (cycleDecompToSignedPerm n (alg1While2 n π j n cs
    (cycleLast cs j).natAbs (cycleLast cs j + ε).natAbs)) hd1 hd_lt.le hd1_1 hd_lt hdd1
  rcases lt_or_gt_of_ne hs_ne with hs | hs <;> rcases lt_or_gt_of_ne hs'_ne with hs' | hs'
  · exact (lt_asymm (heq_pi.mpr hs)) (hne_pi.mpr (lt_asymm hs'))
  · exact crossing_pair_impossible hop hsp hd1 hd_lt.le hd1_1 hd_lt (Or.inl rfl)
      hdisj.1 hdisj.2.2.1 hdisj.2.1 hdisj.2.2.2 hs hs'
  · exact crossing_pair_impossible hop hsp hd1_1 hd_lt hd1 hd_lt.le (Or.inr rfl)
      hdisj.2.1 hdisj.2.2.2 hdisj.1 hdisj.2.2.1 hs hs'
  · exact lt_asymm hs (heq_pi.mp (lt_of_le_of_ne (not_lt.mp fun h ↦ hne_pi.mp h hs') hp_ne))

/-- Lemma 3.23 bundled: `SwapProperties n π j cs ε` holds under `OrderProperties`, `hε`, `hsp`,
and the two guarded boundary assumptions `h_no_betw` (when `d₂ ∈ [n - 1] \ Des_Δ`) and `h_zme_lt`
(when `d₂ ∈ [n - 1] ∩ Des_Δ`). -/
theorem swapProperties_of_orderProperties {n : ℕ} {π : SignedPerm (n + 1)}
    {initCs cs : List (List ℤ)} {j : ℕ} {swapped : Finset ℕ} {ε : ℤ}
    (hop : OrderProperties n π initCs j cs swapped) (hε : ε = -1 ∨ ε = 1) (hsp : swapPred n π
      (cycleDecompToSignedPerm n cs) (cycleLast cs j).natAbs (cycleLast cs j + ε).natAbs = true)
    (h_no_betw : 1 ≤ min (cycleLast cs j).natAbs (cycleLast cs j - ε).natAbs ∧
        min (cycleLast cs j).natAbs (cycleLast cs j - ε).natAbs ≤ n - 1 →
      min (cycleLast cs j).natAbs (cycleLast cs j - ε).natAbs ∉
        desSymmDiff π (cycleDecompToSignedPerm n cs) →
      ¬ (evalSigned (cycleDecompToSignedPerm n cs) (cycleLast cs j).natAbs <
          evalSigned (cycleDecompToSignedPerm n cs) (cycleLast cs j - ε).natAbs ∧
        evalSigned (cycleDecompToSignedPerm n cs) (cycleLast cs j - ε).natAbs <
          evalSigned (cycleDecompToSignedPerm n cs) (cycleLast cs j + ε).natAbs))
    (h_zme_lt : 1 ≤ min (cycleLast cs j).natAbs (cycleLast cs j - ε).natAbs ∧
        min (cycleLast cs j).natAbs (cycleLast cs j - ε).natAbs ≤ n - 1 →
      min (cycleLast cs j).natAbs (cycleLast cs j - ε).natAbs ∈
        desSymmDiff π (cycleDecompToSignedPerm n cs) →
      evalSigned (cycleDecompToSignedPerm n cs) (cycleLast cs j - ε).natAbs <
        evalSigned (cycleDecompToSignedPerm n cs) (cycleLast cs j + ε).natAbs) :
    SwapProperties n π j cs ε :=
  ⟨(sp_right_and_op_relative_of_orderProperties ε hop).1,
   (sp_last_and_op_first_of_orderProperties ε hop).1,
   sp_large_of_orderProperties ε hop,
   sp_descents_of_orderProperties hop hε hsp h_no_betw h_zme_lt⟩

private lemma op_descents_transfer_of_ne_d3 {n : ℕ} {π : SignedPerm (n + 1)}
    {initCs cs : List (List ℤ)} {j : ℕ} {swapped : Finset ℕ} {ε : ℤ}
    (hop : OrderProperties n π initCs j cs swapped) (hswp : SwapProperties n π j cs ε)
    (hε : ε = -1 ∨ ε = 1) (hsp : swapPred n π (cycleDecompToSignedPerm n cs)
      (cycleLast cs j).natAbs (cycleLast cs j + ε).natAbs = true)
    {d x y : ℕ} (hdiff : x + 1 = y ∨ y + 1 = x) (hd_eq : min x y = d)
    (hd_ne1 : d ≠ min (cycleLast cs j).natAbs (cycleLast cs j + ε).natAbs)
    (hd_ne2 : d ≠ min (cycleLast cs j).natAbs (cycleLast cs j - ε).natAbs)
    {p₁ p₂ : ℕ × ℕ} (hjp₁ : j ≤ p₁.1) (hl₁ : IsLastPos cs p₁) (ha₁ : (entryAt cs p₁).natAbs = x)
    (hp12 : p₁.1 < p₂.1) (hnl₂ : IsNonLastPos cs p₂) (ha₂ : (entryAt cs p₂).natAbs = y)
    (hpi : evalSigned π y < evalSigned π x)
    (hsig : evalSigned (cycleDecompToSignedPerm n cs) x <
      evalSigned (cycleDecompToSignedPerm n cs) y) :
    let cs' := alg1While2 n π j n cs (cycleLast cs j).natAbs (cycleLast cs j + ε).natAbs
    ∃ q₁ q₂ : ℕ × ℕ, j ≤ q₁.1 ∧ IsLastPos cs' q₁ ∧ (entryAt cs' q₁).natAbs = x ∧
      q₁.1 < q₂.1 ∧ IsNonLastPos cs' q₂ ∧ (entryAt cs' q₂).natAbs = y ∧
      evalSigned π y < evalSigned π x ∧
      evalSigned (cycleDecompToSignedPerm n cs') x <
        evalSigned (cycleDecompToSignedPerm n cs') y := by
  dsimp only [alg1While2]
  set res := alg1While2WithPairs n π j n cs (cycleLast cs j).natAbs (cycleLast cs j + ε).natAbs
  have hj := (alg1While2WithPairs_chain hop hsp (cycle_len_le hop.isCycleDecomp j)).1
  have hz_bds := cycleLast_natAbs_bds hop.isCycleDecomp hj
  have hp1_ne_j : p₁.1 ≠ j := lastPos_fst_ne hop.isCycleDecomp hl₁ hj fun h ↦ by
    have hx : x = (cycleLast cs j).natAbs := ha₁.symm.trans h
    rcases hε with rfl | rfl <;> rcases hdiff with h' | h' <;> omega
  have hp2_lt : p₂.1 < cs.length := ((mem_allPositions_iff cs p₂).mp hnl₂.1).1
  have hj1 : j + 1 < cs.length := by omega
  have hhead_le_x : cycleHead cs (j + 1) ≤ evalSigned (cycleDecompToSignedPerm n cs) x := by
    rw [← ha₁, evalSigned_entryAt_natAbs hop.isCycleDecomp hl₁.1, nextAtPos_of_isLastPos hl₁]
    exact (eq_or_lt_of_le (show j + 1 ≤ p₁.1 by omega)).elim
      (fun heq ↦ heq ▸ le_rfl) (fun hlt ↦ le_of_lt (hop.op_first.1 _ _ hlt (by omega)))
  have hsp_lg1 := (hswp.sp_large p₁ hl₁.1 hj1 (ha₁ ▸ hhead_le_x)).1
  have hsp_lg2 := (hswp.sp_large p₂ hnl₂.1 hj1 (ha₂ ▸ le_trans hhead_le_x hsig.le)).1
  obtain ⟨hcd', _, hclen', hall'⟩ :=
    res_props hop.isCycleDecomp π j n (cycleLast cs j).natAbs (cycleLast cs j + ε).natAbs
  have hl₁' : IsLastPos res.1 p₁ := ⟨hall' ▸ hl₁.1, by rw [hclen']; exact hl₁.2⟩
  have hnl₂' : IsNonLastPos res.1 p₂ := ⟨hall' ▸ hnl₂.1, by rw [hclen']; exact hnl₂.2⟩
  have hq1 := nextPos_spec hop.isCycleDecomp hl₁.1
  have hq2 := nextPos_spec hop.isCycleDecomp hnl₂.1
  have hnx_eq : ∀ p, nextPos res.1 p = nextPos cs p := fun p ↦ by dsimp [nextPos]; rw [hclen']
  refine ⟨p₁, p₂, hjp₁, hl₁', by rw [hsp_lg1, ha₁], hp12, hnl₂', by rw [hsp_lg2, ha₂], hpi, ?_⟩
  rw [← ha₁, ← congrArg Int.natAbs hsp_lg1, evalSigned_entryAt_natAbs hcd' hl₁'.1,
    (nextPos_spec hcd' hl₁'.1).2.2, hnx_eq, ← ha₂, ← congrArg Int.natAbs hsp_lg2,
    evalSigned_entryAt_natAbs hcd' hnl₂'.1, (nextPos_spec hcd' hnl₂'.1).2.2, hnx_eq]
  have hiff := entryAt_alg1While2_lt_iff_of_ne_cycle (ay := (cycleLast cs j + ε).natAbs)
    hop hq1.1 hq2.1 (hq1.2.1 ▸ hp1_ne_j) (by rw [hq2.2.1]; omega)
  dsimp only [alg1While2] at hiff
  rwa [hiff, ← hq1.2.2, ← hq2.2.2, ← evalSigned_entryAt_natAbs hop.isCycleDecomp hl₁.1,
    ← evalSigned_entryAt_natAbs hop.isCycleDecomp hnl₂.1, ha₁, ha₂]

/-- Lemma 3.24 (`\label{lem:OP4}`, `main.tex:690-705`): order property (D) (`op_descents`) holds
for the post-swap decomposition `cs'` at iteration `j`. -/
theorem op_descents_after_whileStep {n : ℕ} {π : SignedPerm (n + 1)}
    {initCs cs : List (List ℤ)} {j : ℕ} {swapped : Finset ℕ} {ε : ℤ}
    (hop : OrderProperties n π initCs j cs swapped) (hswp : SwapProperties n π j cs ε)
    (hε : ε = -1 ∨ ε = 1) (hsp : swapPred n π (cycleDecompToSignedPerm n cs)
      (cycleLast cs j).natAbs (cycleLast cs j + ε).natAbs = true) :
    let z := cycleLast cs j; let cs' := alg1While2 n π j n cs z.natAbs (z + ε).natAbs
    ∀ d, 1 ≤ d → d ≤ n - 1 → d ∈ desSymmDiff π (cycleDecompToSignedPerm n cs') →
      let σ' := cycleDecompToSignedPerm n cs'
      (∃ p₁ p₂ : ℕ × ℕ, j ≤ p₁.1 ∧ IsLastPos cs' p₁ ∧ (entryAt cs' p₁).natAbs = d ∧
        p₁.1 < p₂.1 ∧ IsNonLastPos cs' p₂ ∧ (entryAt cs' p₂).natAbs = d + 1 ∧
        evalSigned π (d + 1) < evalSigned π d ∧ evalSigned σ' d < evalSigned σ' (d + 1)) ∨
      (∃ p₁ p₂ : ℕ × ℕ, j ≤ p₁.1 ∧ IsLastPos cs' p₁ ∧ (entryAt cs' p₁).natAbs = d + 1 ∧
        p₁.1 < p₂.1 ∧ IsNonLastPos cs' p₂ ∧ (entryAt cs' p₂).natAbs = d ∧
        evalSigned π d < evalSigned π (d + 1) ∧ evalSigned σ' (d + 1) < evalSigned σ' d) := by
  dsimp only [alg1While2]; set z := cycleLast cs j
  set res := alg1While2WithPairs n π j n cs z.natAbs (z + ε).natAbs
  set σ := cycleDecompToSignedPerm n cs; set σ' := cycleDecompToSignedPerm n res.1
  intro d hd1 hdn hd_in'
  obtain ⟨hsp1, hsp2, hsp3, hsp4⟩ := hswp.sp_descents
  have hd_ne1 : d ≠ min z.natAbs (z + ε).natAbs := fun h ↦ hsp1 (h ▸ hd_in')
  have hd_ne2 : d ≠ min z.natAbs (z - ε).natAbs := fun h ↦ hsp2 (h ▸ ⟨hd1, hdn⟩) (h ▸ hd_in')
  by_cases hd_eq3 : d = min (z + ε).natAbs (z + 2 * ε).natAbs
  · subst hd_eq3
    have hd_not : min (z + ε).natAbs (z + 2 * ε).natAbs ∉ desSymmDiff π σ :=
      fun h ↦ (hsp3 ⟨hd1, hdn⟩).1 h hd_in'
    have hnot_sig : ¬ evalSigned σ (z + ε).natAbs < evalSigned σ (z + 2 * ε).natAbs :=
      fun h ↦ (hsp3 ⟨hd1, hdn⟩).2 hd_not h hd_in'
    obtain ⟨hj, _, _, k, r₀, _, _, hk, hnl, hay, _, _, _, hs1, _, _, hpairs, _, _, hswp_c, _⟩ :=
      alg1While2WithPairs_chain hop hsp (cycle_len_le hop.isCycleDecomp j)
    have hz_bds := cycleLast_natAbs_bds hop.isCycleDecomp hj
    have hzpe_bds := (consec_of_min_bds hz_bds.1 hz_bds.2 hε
      ((swapPred_eq_true_iff _ _ _ _ _).mp hsp).2.1).1
    obtain ⟨hz2_bds, hdiff_3, _, hz2_ne_zpe⟩ :=
      z2e_bds_of_min_bds hzpe_bds.1 hzpe_bds.2 hε ⟨hd1, hdn⟩
    have hsig_gt : evalSigned σ (z + 2 * ε).natAbs < evalSigned σ (z + ε).natAbs :=
      lt_of_le_of_ne (not_lt.mp hnot_sig)
        (evalSigned_ne_of_ne' σ hz2_bds.1 hz2_bds.2 hzpe_bds.1 hzpe_bds.2 hz2_ne_zpe)
    have hpi_gt : evalSigned π (z + 2 * ε).natAbs < evalSigned π (z + ε).natAbs :=
      ((not_mem_desSymmDiff_pair_iff hz2_bds.1 hz2_bds.2 hzpe_bds.1 hzpe_bds.2 hdiff_3.symm).mp
        (by rw [min_comm]; exact hd_not)).mpr hsig_gt
    have hsig'_lt : evalSigned σ' (z + ε).natAbs < evalSigned σ' (z + 2 * ε).natAbs := by
      by_contra hnot
      exact (not_mem_desSymmDiff_pair_iff (π := π) (σ := σ') hzpe_bds.1 hzpe_bds.2 hz2_bds.1
        hz2_bds.2 hdiff_3).mpr ⟨fun h ↦ absurd h (lt_asymm hpi_gt), fun h ↦ absurd h hnot⟩ hd_in'
    obtain ⟨hcd', hlen', hclen', hall'⟩ :=
      res_props hop.isCycleDecomp π j n z.natAbs (z + ε).natAbs
    set p₁ := (j, (cs.getD j []).length - 1)
    have hl₁' : IsLastPos res.1 p₁ := by
      have h := isLastPos_last hcd' (hlen' ▸ hj); rwa [hclen'] at h
    have hp₁_abs : (entryAt res.1 p₁).natAbs = (z + ε).natAbs := by
      have hsw0 := (hswp_c 0 hs1).1
      simp only [Nat.sub_zero, entryAt_last hop.isCycleDecomp hj, hay] at hsw0
      dsimp only [p₁]; rw [hsw0, natAbs_swapAbsVal hz_bds.1 hzpe_bds.1, ite_true_eq rfl]
    obtain ⟨p₂, hp₂', hp₂_abs⟩ := exists_mem_allPositions_of_mem_Icc hcd' hz2_bds.1 hz2_bds.2
    obtain ⟨_, _, hmax'⟩ := sp_last_and_op_first_of_orderProperties ε hop
    have hj_lt_p2 : j < p₂.1 := by
      by_contra hle; have hq2' := nextPos_spec hcd' hp₂'
      have hle_head : evalSigned σ' (z + 2 * ε).natAbs ≤ cycleHead res.1 j := by
        rw [← hp₂_abs, evalSigned_entryAt_natAbs hcd' hp₂', hq2'.2.2]
        exact hmax' j (hlen' ▸ hj) (nextPos res.1 p₂).1 (by rw [hq2'.2.1]; omega)
          (nextPos res.1 p₂).2 ((mem_allPositions_iff res.1 (nextPos res.1 p₂)).mp hq2'.1).2
      have hev_zpe' : evalSigned σ' (z + ε).natAbs = cycleHead res.1 j :=
        (evalSigned_res_zpe hop hε hsp).1
      omega
    have hnl₂' : IsNonLastPos res.1 p₂ := by
      rcases isLastPos_or_isNonLastPos hp₂' with hl₂' | hnl₂'
      · exfalso; have hp₂_cs := hall' ▸ hp₂'
        have hl₂ : IsLastPos cs p₂ := ⟨hp₂_cs, by rw [← hclen']; exact hl₂'.2⟩
        have hsig_z2 : evalSigned σ (z + 2 * ε).natAbs = cycleHead cs p₂.1 := by
          rw [← hp₂_abs, (hswp.sp_last.1 p₂ hl₂ hj_lt_p2).1,
            evalSigned_entryAt_natAbs hop.isCycleDecomp hp₂_cs, nextAtPos_of_isLastPos hl₂]
        have hhead_le : cycleHead cs (j + 1) ≤ evalSigned σ (z + 2 * ε).natAbs := by
          rw [hsig_z2]; rcases eq_or_lt_of_le (show j + 1 ≤ p₂.1 by omega) with heq | hlt
          · rw [heq]
          · exact le_of_lt (hop.op_first.1 (j + 1) p₂.1 hlt
              ((mem_allPositions_iff cs p₂).mp hp₂_cs).1)
        exact (hswp.sp_large (k, r₀) hnl.1 (by omega) (hay ▸ le_trans hhead_le hsig_gt.le)).2
          (hpairs ▸ List.mem_flatMap.mpr
            ⟨_, List.mem_map_of_mem (List.mem_range.mpr hs1), by simp⟩)
      · exact hnl₂'
    rcases hdiff_3 with h1 | h2
    · rw [Nat.min_eq_left (h1 ▸ Nat.le_succ _)]
      exact Or.inl ⟨p₁, p₂, le_rfl, hl₁', hp₁_abs, hj_lt_p2, hnl₂', h1 ▸ hp₂_abs, h1 ▸ hpi_gt,
        h1 ▸ hsig'_lt⟩
    · rw [Nat.min_eq_right (h2 ▸ Nat.le_succ _)]
      exact Or.inr ⟨p₁, p₂, le_rfl, hl₁', h2 ▸ hp₁_abs, hj_lt_p2, hnl₂', hp₂_abs, h2 ▸ hpi_gt,
        h2 ▸ hsig'_lt⟩
  · have hd_in : d ∈ desSymmDiff π σ := by_contra fun hd_not ↦ hsp4 d hd1 hdn hd_eq3 hd_not hd_in'
    rcases hop.op_descents d hd1 hdn hd_in with
      ⟨p₁, p₂, hjp₁, hl₁, ha₁, hp12, hnl₂, ha₂, hpi, hsig⟩ |
      ⟨p₁, p₂, hjp₁, hl₁, ha₁, hp12, hnl₂, ha₂, hpi, hsig⟩ <;>
      [exact Or.inl (op_descents_transfer_of_ne_d3 hop hswp hε hsp (Or.inl rfl)
        (Nat.min_eq_left (Nat.le_succ d)) hd_ne1 hd_ne2 hjp₁ hl₁ ha₁ hp12 hnl₂ ha₂ hpi hsig);
       exact Or.inr (op_descents_transfer_of_ne_d3 hop hswp hε hsp (Or.inr rfl)
        (Nat.min_eq_right (Nat.le_succ d)) hd_ne1 hd_ne2 hjp₁ hl₁ ha₁ hp12 hnl₂ ha₂ hpi hsig)]

/-- Lemma 3.24 bundled (`\label{lem:OP4}`, `main.tex:690-705`): `OrderProperties` holds for the
post-swap cycle decomposition `cs'` at iteration `j` with updated swapped set
`swapped ∪ (res.2.flatMap fun q ↦ [q.1, q.2]).toFinset`. -/
theorem orderProperties_after_whileStep {n : ℕ} {π : SignedPerm (n + 1)}
    {initCs cs : List (List ℤ)} {j : ℕ} {swapped : Finset ℕ} {ε : ℤ}
    (hop : OrderProperties n π initCs j cs swapped) (hswp : SwapProperties n π j cs ε)
    (hε : ε = -1 ∨ ε = 1) (hsp : swapPred n π (cycleDecompToSignedPerm n cs)
      (cycleLast cs j).natAbs (cycleLast cs j + ε).natAbs = true) :
    let z := cycleLast cs j; let res := alg1While2WithPairs n π j n cs z.natAbs (z + ε).natAbs
    OrderProperties n π initCs j res.1
      (swapped ∪ (res.2.flatMap fun q ↦ [q.1, q.2]).toFinset) :=
  let h1 := sp_right_and_op_relative_of_orderProperties ε hop
  let h2 := sp_last_and_op_first_of_orderProperties ε hop
  ⟨h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2, h2.2, op_large_of_orderProperties ε hop,
    op_descents_after_whileStep hop hswp hε hsp⟩

/-- `UnchangedOutsideSwapped` is preserved across a single `while` step `alg1While2WithPairs`. -/
theorem unchangedOutsideSwapped_after_whileStep {n : ℕ} {π : SignedPerm (n + 1)}
    {initCs cs : List (List ℤ)} {j : ℕ} {swapped : Finset ℕ} {ε : ℤ}
    (hunc : UnchangedOutsideSwapped initCs cs swapped) :
    let z := cycleLast cs j; let res := alg1While2WithPairs n π j n cs z.natAbs (z + ε).natAbs
    UnchangedOutsideSwapped initCs res.1
      (swapped ∪ (res.2.flatMap fun q ↦ [q.1, q.2]).toFinset) :=
  unchangedOutsideSwapped_alg1While2WithPairs hunc

end SwapAndOrderDescents

end Papers.arxiv_2508_02432
