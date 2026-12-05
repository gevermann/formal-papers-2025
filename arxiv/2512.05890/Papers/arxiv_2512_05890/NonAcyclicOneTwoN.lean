module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kassie Archer, Aaron Geary, Robert P.
   Laudone, "Seaweed algebras with restricted part sizes", arXiv:2512.05890v3,
   https://arxiv.org/abs/2512.05890. Original paper copyright (c) 2026 Kassie Archer, Aaron Geary,
   Robert P. Laudone, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md.
-/


public import Papers.arxiv_2512_05890.NonAcyclicOneTwoNBase
import Papers.arxiv_2512_05890.RestrictedEnum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Non-Acyclic Enumeration for `{1, 2, n}` (Theorem 5.2 and Example 5.3)

Formalization of Section 5, Theorem 5.2 (`\label{thm:12n}`, `lines 1274–1317`) and Example 5.3
(`lines 1319–1352`) of Kassie Archer, Aaron Geary, and Robert P. Laudone, *Seaweed algebras with
restricted part sizes* (`arXiv:2512.05890v3`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2512_05890.rOneTwoCount_base`,
  `Papers.arxiv_2512_05890.rOneTwoCount_rec`,
  `Papers.arxiv_2512_05890.rOneTwoCount_rec_of_four_le`,
  `Papers.arxiv_2512_05890.rOneTwoGF_mul`,
  `Papers.arxiv_2512_05890.rOneTwoGF_eq`,
  `Papers.arxiv_2512_05890.meanderOneTwoNGF_eq_decomp`,
  `Papers.arxiv_2512_05890.meanderOneTwoNGF_eq`: recurrence, `R(x, y)`, and Theorem 5.2
  generating function `A_{\{1,2,n\}}(x, y)`.
- `Papers.arxiv_2512_05890.example53Meander`,
  `Papers.arxiv_2512_05890.example53Reduced`,
  `Papers.arxiv_2512_05890.example_5_3_verification`: verification of Example 5.3.
-/

public section

namespace Papers.arxiv_2512_05890

/-! ### Fast enumeration bridge and small base cases -/

private lemma filter_rOneTwoMeanders_card_eq_countP {n : ℕ} (hn : 1 ≤ n)
    (p : List ℕ → Bool) (P : Meander n → Prop) [DecidablePred P]
    (hpP : ∀ M ∈ rOneTwoMeanders n, P M ↔ p M.lower.blocks = true) :
    ((rOneTwoMeanders n).filter P).card = (compLists [1, 2] n).countP p := by
  classical
  have hnd : ([1, 2] : List ℕ).Nodup := by decide
  have hpos : ∀ x ∈ ([1, 2] : List ℕ), 0 < x := by decide
  rw [List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((compLists_nodup hnd hpos n).filter _)]
  refine Finset.card_bij (fun M _ ↦ M.lower.blocks) (fun M hM ↦ ?_)
    (fun M₁ hM₁ M₂ hM₂ heq ↦ ?_) (fun L hL ↦ ?_)
  · simp only [Finset.mem_filter, List.mem_toFinset, List.mem_filter,
      mem_compLists_iff hpos] at hM ⊢
    have hM' := mem_rOneTwoMeanders_iff.mp hM.1
    refine ⟨⟨M.lower.blocks_sum, fun x hx ↦ ?_⟩, (hpP M hM.1).mp hM.2⟩
    simpa using (hasPartsIn_iff.mp hM'.2) x hx
  · simp only [Finset.mem_filter, mem_rOneTwoMeanders_iff] at hM₁ hM₂
    exact Meander.ext ((hM₁.1.1 (by omega)).trans (hM₂.1.1 (by omega)).symm)
      (Composition.ext heq)
  · simp only [List.mem_toFinset, List.mem_filter, mem_compLists_iff hpos] at hL
    let M : Meander n := ⟨Composition.single n (by omega),
      (compOfList L fun x hx ↦ hpos x (hL.1.2 x hx)).cast hL.1.1⟩
    have hMr : M ∈ rOneTwoMeanders n := mem_rOneTwoMeanders_iff.mpr
      ⟨fun _ ↦ rfl, hasPartsIn_iff.mpr fun x hx ↦ by simpa using hL.1.2 x hx⟩
    exact ⟨M, Finset.mem_filter.mpr ⟨hMr, (hpP M hMr).mpr hL.2⟩, rfl⟩

private lemma rOneTwoCount_eq_countP {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    rOneTwoCount n k = (compLists [1, 2] n).countP fun L ↦ listPairIndex n [n] L == k := by
  classical
  rw [rOneTwoCount_def]
  exact filter_rOneTwoMeanders_card_eq_countP hn _ _ fun M hM ↦ by
    have hU : M.upper.blocks = [n] := by
      rw [(mem_rOneTwoMeanders_iff.mp hM).1 hn, Composition.single_blocks]
    rw [← listPairIndex_eq_meanderIndex M, hU]; simp

private lemma sOneTwoCount_eq_countP {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    sOneTwoCount n k = (compLists [1, 2] n).countP fun L ↦
      (L.head? == some 2) && (L.getLast? == some 1) && (listPairIndex n [n] L == k) := by
  classical
  rw [sOneTwoCount_def]
  have hf : (rOneTwoMeanders n).filter (fun M ↦
      ([2] <+: M.lower.blocks ∧ M.lower.blocks.getLast? = some 1) ∧ M.meanderIndex = k) =
      (sOneTwoMeanders n).filter (fun M ↦ M.meanderIndex = k) := by
    ext M; simp [mem_sOneTwoMeanders_iff, and_assoc]
  rw [← hf]
  refine filter_rOneTwoMeanders_card_eq_countP hn _ _ fun M hM ↦ ?_
  have hU : M.upper.blocks = [n] := by
    rw [(mem_rOneTwoMeanders_iff.mp hM).1 hn, Composition.single_blocks]
  rw [headPrefix_iff_head?, ← listPairIndex_eq_meanderIndex M, hU]; simp

private lemma rOneTwoCount_small :
    rOneTwoCount 1 1 = 1 ∧ rOneTwoCount 2 1 = 1 ∧ rOneTwoCount 2 2 = 1 := by
  rw [rOneTwoCount_eq_countP (by decide), rOneTwoCount_eq_countP (by decide),
    rOneTwoCount_eq_countP (by decide)]
  decide

private lemma sOneTwoCount_three (k : ℕ) : sOneTwoCount 3 k = if k = 1 then 1 else 0 := by
  rcases k with _ | _ | _ | _ | k
  · simp
  · rw [sOneTwoCount_eq_countP (by decide)]; decide
  · rw [sOneTwoCount_eq_countP (by decide)]; decide
  · rw [sOneTwoCount_eq_countP (by decide)]; decide
  · rw [ite_eq_right_iff.mpr (by omega)]; exact sOneTwoCount_eq_zero_of_lt (by omega)

private lemma sOneTwoCount_four (k : ℕ) : sOneTwoCount 4 k = if k = 1 then 1 else 0 := by
  rcases k with _ | _ | _ | _ | _ | k
  · simp
  · rw [sOneTwoCount_eq_countP (by decide)]; decide
  · rw [sOneTwoCount_eq_countP (by decide)]; decide
  · rw [sOneTwoCount_eq_countP (by decide)]; decide
  · rw [sOneTwoCount_eq_countP (by decide)]; decide
  · rw [ite_eq_right_iff.mpr (by omega)]; exact sOneTwoCount_eq_zero_of_lt (by omega)

private lemma sOneTwoCount_five (k : ℕ) :
    sOneTwoCount 5 k = if k = 1 ∨ k = 2 then 1 else 0 := by
  rcases k with _ | _ | _ | _ | _ | _ | k
  · simp
  · rw [sOneTwoCount_eq_countP (by decide)]; decide
  · rw [sOneTwoCount_eq_countP (by decide)]; decide
  · rw [sOneTwoCount_eq_countP (by decide)]; decide
  · rw [sOneTwoCount_eq_countP (by decide)]; decide
  · rw [sOneTwoCount_eq_countP (by decide)]; decide
  · rw [ite_eq_right_iff.mpr (by omega)]; exact sOneTwoCount_eq_zero_of_lt (by omega)

/-! ### Strip-based partition recurrences (`lines 1302–1312`) -/


private def listMid (pre suf L : List ℕ) : List ℕ :=
  (L.drop pre.length).take (L.length - pre.length - suf.length)

private lemma list_strip_eq {pre suf L : List ℕ}
    (hpre : pre <+: L) (hsuf : suf <:+ L) (hlen : pre.length + suf.length ≤ L.length) :
    L = pre ++ (listMid pre suf L ++ suf) := by
  rcases hpre with ⟨_, h1⟩
  rcases hsuf with ⟨rest, h2⟩
  have hrl : rest.length = L.length - suf.length := by
    have := congr_arg List.length h2; rw [List.length_append] at this; omega
  have ht : (L.take rest.length).take pre.length = pre := by
    rw [List.take_take, Nat.min_eq_left (by omega), ← h1, List.take_left' rfl]
  have hd : L.drop rest.length = suf := by rw [← h2, List.drop_left' rfl]
  conv_lhs =>
    rw [← List.take_append_drop rest.length L,
      ← List.take_append_drop pre.length (L.take rest.length)]
  rw [ht, List.drop_take, hd, List.append_assoc, hrl, listMid, Nat.sub_right_comm]

private lemma list_strip_mid (pre mid suf : List ℕ) :
    listMid pre suf (pre ++ (mid ++ suf)) = mid := by
  simp only [listMid, List.drop_left' rfl, List.length_append]
  rw [show pre.length + (mid.length + suf.length) - pre.length - suf.length = mid.length by omega,
    List.take_left' rfl]

private lemma mem_of_mem_listMid {pre suf L : List ℕ} {x : ℕ} (hx : x ∈ listMid pre suf L) :
    x ∈ L :=
  List.mem_of_mem_drop (List.mem_of_mem_take hx)

private lemma lastSuffix_iff_getLast? {b : ℕ} {L : List ℕ} :
    [b] <:+ L ↔ L.getLast? = some b := by
  constructor
  · rintro ⟨r, rfl⟩; exact List.getLast?_concat
  · intro h
    have hne : L ≠ [] := fun he ↦ by simp [he] at h
    rcases list_exists_snoc hne with ⟨m, c, rfl⟩
    rw [List.getLast?_concat, Option.some.injEq] at h
    exact ⟨m, by rw [h]⟩

private lemma head_last_mem_one_two {n : ℕ} (hn : 3 ≤ n) {M : Meander n}
    (hM : M ∈ rOneTwoMeanders n) :
    ([1] <+: M.lower.blocks ∨ [2] <+: M.lower.blocks) ∧
      ([1] <:+ M.lower.blocks ∨ [2] <:+ M.lower.blocks) := by
  have hmem := hasPartsIn_iff.mp (mem_rOneTwoMeanders_iff.mp hM).2
  have hlen : 2 ≤ M.lower.blocks.length :=
    length_ge_two_of_sum_ge_three hmem (by rw [M.lower.blocks_sum]; exact hn)
  rcases list_split_two_le hlen with ⟨a, mid, b, heq⟩
  have ha : a = 1 ∨ a = 2 := hasPartsIn_one_two_of_mem hmem a (by rw [heq]; simp)
  have hb : b = 1 ∨ b = 2 := hasPartsIn_one_two_of_mem hmem b (by rw [heq]; simp)
  have hhp : [a] <+: M.lower.blocks := by rw [heq]; exact ⟨mid ++ [b], rfl⟩
  have hls : [b] <:+ M.lower.blocks := by rw [heq, ← List.cons_append]; exact ⟨a :: mid, rfl⟩
  exact ⟨by rcases ha with rfl | rfl <;> [exact Or.inl hhp; exact Or.inr hhp],
    by rcases hb with rfl | rfl <;> [exact Or.inl hls; exact Or.inr hls]⟩

private lemma rOneTwo_strip_card {n : ℕ} (pre suf : List ℕ)
    (hpre12 : ∀ x ∈ pre, x ∈ ({1, 2} : Set ℕ)) (hsuf12 : ∀ x ∈ suf, x ∈ ({1, 2} : Set ℕ))
    (hpre_pos : ∀ x ∈ pre, 0 < x) (hsuf_pos : ∀ x ∈ suf, 0 < x)
    (hle : pre.sum + suf.sum ≤ n) (hn : 0 < n)
    (hlen : ∀ M ∈ rOneTwoMeanders n, pre <+: M.lower.blocks → suf <:+ M.lower.blocks →
      pre.length + suf.length ≤ M.lower.blocks.length)
    (k k' : ℕ)
    (hidx : ∀ (mid : List ℕ) (hsum : mid.sum = n - (pre.sum + suf.sum)) (hpos : ∀ x ∈ mid, 0 < x),
      (⟨Composition.single n hn,
        (compOfList (pre ++ (mid ++ suf)) (pos_wrap hpre_pos hsuf_pos hpos)).cast
          (by simp [hsum]; omega)⟩ : Meander n).meanderIndex = k ↔
      (⟨optSingleComp (n - (pre.sum + suf.sum)), (compOfList mid hpos).cast hsum⟩ :
        Meander (n - (pre.sum + suf.sum))).meanderIndex = k') :
    ((rOneTwoMeanders n).filter fun M ↦
      pre <+: M.lower.blocks ∧ suf <:+ M.lower.blocks ∧ M.meanderIndex = k).card =
      rOneTwoCount (n - (pre.sum + suf.sum)) k' := by
  classical
  rw [rOneTwoCount_def]
  have hde : ∀ M ∈ rOneTwoMeanders n, pre <+: M.lower.blocks → suf <:+ M.lower.blocks →
      M.lower.blocks = pre ++ (listMid pre suf M.lower.blocks ++ suf) := fun M hM hp hs ↦
    list_strip_eq hp hs (hlen M hM hp hs)
  refine Finset.card_bij
    (fun M hM ↦ by
      have hM' := Finset.mem_filter.mp hM
      have heq := hde M hM'.1 hM'.2.1 hM'.2.2.1
      have hsum : (listMid pre suf M.lower.blocks).sum = n - (pre.sum + suf.sum) := by
        have hs := M.lower.blocks_sum; rw [heq] at hs; simp at hs; omega
      exact ⟨optSingleComp (n - (pre.sum + suf.sum)),
        (compOfList (listMid pre suf M.lower.blocks)
          fun x hx ↦ M.lower.blocks_pos (mem_of_mem_listMid hx)).cast hsum⟩)
    (fun M hM ↦ ?_) (fun M₁ hM₁ M₂ hM₂ heq ↦ ?_) (fun M' hM' ↦ ?_)
  · rcases Finset.mem_filter.mp hM with ⟨hMr, hp, hs, hidxM⟩
    have hMr' := mem_rOneTwoMeanders_iff.mp hMr
    have heq := hde M hMr hp hs
    have hsum : (listMid pre suf M.lower.blocks).sum = n - (pre.sum + suf.sum) := by
      have hs' := M.lower.blocks_sum; rw [heq] at hs'; simp at hs'; omega
    have hMeq : M = ⟨Composition.single n hn,
        (compOfList (pre ++ (listMid pre suf M.lower.blocks ++ suf))
          (pos_wrap hpre_pos hsuf_pos fun x hx ↦
            M.lower.blocks_pos (mem_of_mem_listMid hx))).cast (by simp [hsum]; omega)⟩ :=
      Meander.ext (hMr'.1 hn) (Composition.ext (by simpa using heq))
    refine Finset.mem_filter.mpr ⟨mem_rOneTwoMeanders_iff.mpr
      ⟨fun hm ↦ by simp [optSingleComp_of_pos hm], hasPartsIn_iff.mpr fun x hx ↦
        (hasPartsIn_iff.mp hMr'.2) x (mem_of_mem_listMid hx)⟩,
      (hidx _ hsum _).mp (by rwa [← hMeq])⟩
  · rcases Finset.mem_filter.mp hM₁ with ⟨hMr₁, hp₁, hs₁, _⟩
    rcases Finset.mem_filter.mp hM₂ with ⟨hMr₂, hp₂, hs₂, _⟩
    have heq₁ := hde M₁ hMr₁ hp₁ hs₁
    have heq₂ := hde M₂ hMr₂ hp₂ hs₂
    have hmid : listMid pre suf M₁.lower.blocks = listMid pre suf M₂.lower.blocks := by
      simpa using congr_arg (fun X : Meander (n - (pre.sum + suf.sum)) ↦ X.lower.blocks) heq
    exact Meander.ext (((mem_rOneTwoMeanders_iff.mp hMr₁).1 hn).trans
      ((mem_rOneTwoMeanders_iff.mp hMr₂).1 hn).symm) (Composition.ext (by rw [heq₁, heq₂, hmid]))
  · rcases Finset.mem_filter.mp hM' with ⟨hMr', hidx'⟩
    have hsumM : (pre ++ (M'.lower.blocks ++ suf)).sum = n := by
      simp [M'.lower.blocks_sum]; omega
    let M : Meander n := ⟨Composition.single n hn,
      (compOfList (pre ++ (M'.lower.blocks ++ suf))
        (pos_wrap hpre_pos hsuf_pos fun x hx ↦ M'.lower.blocks_pos hx)).cast hsumM⟩
    have hMr : M ∈ rOneTwoMeanders n := mem_rOneTwoMeanders_iff.mpr
      ⟨fun _ ↦ rfl, hasPartsIn_iff.mpr fun x hx ↦ by
        simp only [M, Composition.cast_blocks, blocks_compOfList, List.mem_append] at hx
        rcases hx with hx | hx | hx
        · exact hpre12 x hx
        · exact (hasPartsIn_iff.mp (mem_rOneTwoMeanders_iff.mp hMr').2) x hx
        · exact hsuf12 x hx⟩
    have hMeq' : M' = ⟨optSingleComp (n - (pre.sum + suf.sum)),
        (compOfList M'.lower.blocks fun x hx ↦ M'.lower.blocks_pos hx).cast
          M'.lower.blocks_sum⟩ :=
      Meander.ext (upper_eq_optSingleComp hMr') (Composition.ext (by simp))
    refine ⟨M, Finset.mem_filter.mpr ⟨hMr, ⟨M'.lower.blocks ++ suf, rfl⟩,
      ⟨pre ++ M'.lower.blocks, by simp [M]⟩,
      (hidx M'.lower.blocks M'.lower.blocks_sum fun x hx ↦ M'.lower.blocks_pos hx).mpr
        (by rwa [← hMeq'])⟩, ?_⟩
    exact Meander.ext (upper_eq_optSingleComp hMr').symm
      (Composition.ext (by simp [M, list_strip_mid]))

private lemma length_ge_of_one_two_sum {L : List ℕ} (h12 : ∀ x ∈ L, x ∈ ({1, 2} : Set ℕ))
    {k : ℕ} (hsum : 2 * k < L.sum) : k + 1 ≤ L.length := by
  have hle : L.sum ≤ 2 * L.length := by
    clear hsum
    induction L with
    | nil => simp
    | cons a as ih =>
      have ha : a = 1 ∨ a = 2 := hasPartsIn_one_two_of_mem h12 a (by simp)
      have iha := ih (fun x hx ↦ h12 x (by simp [hx]))
      simp only [List.sum_cons, List.length_cons]
      rcases ha with rfl | rfl <;> omega
  omega

/-- Splitting recurrence for `r_{n,k}` (`n ≥ 3, k ≥ 1`). -/
theorem rOneTwoCount_split {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) :
    rOneTwoCount n k =
      rOneTwoCount (n - 2) (k - 1) +
        (if 4 ≤ n ∧ 2 ≤ k then rOneTwoCount (n - 4) (k - 2) else 0) +
        2 * sOneTwoCount n k := by
  classical
  rw [rOneTwoCount_def]
  let S := (rOneTwoMeanders n).filter fun M ↦ M.meanderIndex = k
  have h1 := (Finset.card_filter_add_card_filter_not (s := S)
    (fun M ↦ [1] <+: M.lower.blocks)).symm
  have h1a := (Finset.card_filter_add_card_filter_not
    (s := S.filter fun M ↦ [1] <+: M.lower.blocks) (fun M ↦ [1] <:+ M.lower.blocks)).symm
  have h1b := (Finset.card_filter_add_card_filter_not
    (s := S.filter fun M ↦ ¬ [1] <+: M.lower.blocks) (fun M ↦ [1] <:+ M.lower.blocks)).symm
  have h11 : ((S.filter fun M ↦ [1] <+: M.lower.blocks).filter
      fun M ↦ [1] <:+ M.lower.blocks).card = rOneTwoCount (n - 2) (k - 1) := by
    rw [show (S.filter fun M ↦ [1] <+: M.lower.blocks).filter (fun M ↦ [1] <:+ M.lower.blocks) =
        (rOneTwoMeanders n).filter (fun M ↦
          [1] <+: M.lower.blocks ∧ [1] <:+ M.lower.blocks ∧ M.meanderIndex = k)
        from by ext M; simp [S]; tauto]
    exact rOneTwo_strip_card [1] [1] (by decide) (by decide) (by decide) (by decide)
      (by simp; omega) (by omega)
      (fun M hM _ _ ↦ length_ge_two_of_sum_ge_three
        (hasPartsIn_iff.mp (mem_rOneTwoMeanders_iff.mp hM).2) (by rw [M.lower.blocks_sum]; omega))
      k (k - 1) fun mid hsum hpos ↦ by
        rw [peel_one_one_index hn mid (by simpa using hsum) hpos]; simp; omega
  have h12 : ((S.filter fun M ↦ [1] <+: M.lower.blocks).filter
      fun M ↦ ¬ [1] <:+ M.lower.blocks).card = sOneTwoCount n k := by
    rw [← rOneTwoCount_one_two_eq_sOneTwoCount]; apply congr_arg Finset.card; ext M
    simp only [Finset.mem_filter, S, ← lastSuffix_iff_getLast?]
    refine ⟨fun ⟨⟨⟨hM, hidx⟩, hp⟩, hnp⟩ ↦
        ⟨hM, hp, (head_last_mem_one_two hn hM).2.resolve_left hnp, hidx⟩,
      fun ⟨hM, hp, hs, hidx⟩ ↦ ⟨⟨⟨hM, hidx⟩, hp⟩, fun h1 ↦ by
        rw [lastSuffix_iff_getLast?] at h1 hs; rw [h1] at hs; simp at hs⟩⟩
  have h21 : ((S.filter fun M ↦ ¬ [1] <+: M.lower.blocks).filter
      fun M ↦ [1] <:+ M.lower.blocks).card = sOneTwoCount n k := by
    rw [sOneTwoCount_def]; apply congr_arg Finset.card; ext M
    simp only [Finset.mem_filter, S, mem_sOneTwoMeanders_iff, ← lastSuffix_iff_getLast?]
    refine ⟨fun ⟨⟨⟨hM, hidx⟩, hnp⟩, hs⟩ ↦
        ⟨⟨hM, (head_last_mem_one_two hn hM).1.resolve_left hnp, hs⟩, hidx⟩,
      fun ⟨⟨hM, hp, hs⟩, hidx⟩ ↦ ⟨⟨⟨hM, hidx⟩, fun h1 ↦ by
        rw [headPrefix_iff_head?] at h1 hp; rw [h1] at hp; simp at hp⟩, hs⟩⟩
  have h22 : ((S.filter fun M ↦ ¬ [1] <+: M.lower.blocks).filter
      fun M ↦ ¬ [1] <:+ M.lower.blocks).card =
      if 4 ≤ n ∧ 2 ≤ k then rOneTwoCount (n - 4) (k - 2) else 0 := by
    have hflt : (S.filter fun M ↦ ¬ [1] <+: M.lower.blocks).filter
        (fun M ↦ ¬ [1] <:+ M.lower.blocks) = (rOneTwoMeanders n).filter (fun M ↦
          [2] <+: M.lower.blocks ∧ [2] <:+ M.lower.blocks ∧ M.meanderIndex = k) := by
      ext M; simp only [Finset.mem_filter, S]
      refine ⟨fun ⟨⟨⟨hM, hidx⟩, h1⟩, h2⟩ ↦ ⟨hM, (head_last_mem_one_two hn hM).1.resolve_left h1,
          (head_last_mem_one_two hn hM).2.resolve_left h2, hidx⟩,
        fun ⟨hM, h1, h2, hidx⟩ ↦ ⟨⟨⟨hM, hidx⟩,
          fun h ↦ by rw [headPrefix_iff_head?] at h h1; rw [h] at h1; simp at h1⟩,
          fun h ↦ by rw [lastSuffix_iff_getLast?] at h h2; rw [h] at h2; simp at h2⟩⟩
    rw [hflt]
    split_ifs with hcond
    · exact rOneTwo_strip_card [2] [2] (by decide) (by decide) (by decide) (by decide)
        (by simp; omega) (by omega)
        (fun M hM _ _ ↦ length_ge_two_of_sum_ge_three
          (hasPartsIn_iff.mp (mem_rOneTwoMeanders_iff.mp hM).2) (by rw [M.lower.blocks_sum]; omega))
        k (k - 2) fun mid hsum hpos ↦ by
          rw [peel_two_two_index hcond.1 mid (by simpa using hsum) hpos]; simp; omega
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro M hM ⟨hp, hs, hidx⟩
      have hlen := length_ge_two_of_sum_ge_three
        (hasPartsIn_iff.mp (mem_rOneTwoMeanders_iff.mp hM).2) (by rw [M.lower.blocks_sum]; omega)
      have heq := list_strip_eq hp hs (by simpa using hlen)
      have hsum : 4 + (listMid [2] [2] M.lower.blocks).sum = n := by
        have hs' := M.lower.blocks_sum; rw [heq] at hs'; simp at hs'; omega
      have hn4 : 4 ≤ n := by omega
      have hpeel := peel_two_two_index hn4 (listMid [2] [2] M.lower.blocks) (by omega)
        fun x hx ↦ M.lower.blocks_pos (mem_of_mem_listMid hx)
      have hMeq : M = ⟨Composition.single n (by omega),
          (compOfList ([2] ++ (listMid [2] [2] M.lower.blocks ++ [2]))
            (pos_wrap (by decide) (by decide)
              fun x hx ↦ M.lower.blocks_pos (mem_of_mem_listMid hx))).cast (by simp; omega)⟩ :=
        Meander.ext ((mem_rOneTwoMeanders_iff.mp hM).1 (by omega)) (Composition.ext heq)
      rw [← hMeq] at hpeel; omega
  change S.card = _; omega

/-- Unguarded splitting recurrence for `r_{n,k}` (`n ≥ 4, k ≥ 2`). -/
theorem rOneTwoCount_split_of_four_le {n k : ℕ} (hn : 4 ≤ n) (hk : 2 ≤ k) :
    rOneTwoCount n k =
      rOneTwoCount (n - 2) (k - 1) + rOneTwoCount (n - 4) (k - 2) + 2 * sOneTwoCount n k := by
  rw [rOneTwoCount_split (by omega) (by omega), ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hn, hk⟩ h)]

private lemma sOneTwo_decomp_cases {n : ℕ} (hn : 6 ≤ n) {M : Meander n}
    (hM : M ∈ sOneTwoMeanders n) :
    4 ≤ M.lower.blocks.length ∧
      ([1, 1] <:+ M.lower.blocks ∨ [2, 1] <:+ M.lower.blocks) ∧
      ([2, 1] <+: M.lower.blocks ∨ [2, 2] <+: M.lower.blocks) := by
  have hMs := mem_sOneTwoMeanders_iff.mp hM
  have hmem := hasPartsIn_iff.mp (mem_rOneTwoMeanders_iff.mp hMs.1).2
  have hlen2 : 2 ≤ M.lower.blocks.length :=
    length_ge_two_of_sum_ge_three hmem (by rw [M.lower.blocks_sum]; omega)
  have h21 := list_strip_eq hMs.2.1 (lastSuffix_iff_getLast?.mpr hMs.2.2) (by simp; omega)
  set mid := listMid [2] [1] M.lower.blocks
  have hmid_sum : 3 ≤ mid.sum := by
    have hs := M.lower.blocks_sum; rw [h21] at hs; simp at hs; omega
  have hmid2 : 2 ≤ mid.length :=
    length_ge_two_of_sum_ge_three (fun x hx ↦ hmem x (mem_of_mem_listMid hx)) hmid_sum
  have hlen : 4 ≤ M.lower.blocks.length := by
    have := congr_arg List.length h21; simp at this; omega
  rcases list_split_two_le hmid2 with ⟨a₂, inner, b₁, hmid_eq⟩
  have hL : M.lower.blocks = [2, a₂] ++ (inner ++ [b₁, 1]) := by
    rw [h21, hmid_eq]; simp [List.cons_append, List.append_assoc]
  have ha₂ : a₂ = 1 ∨ a₂ = 2 := hasPartsIn_one_two_of_mem hmem a₂ (by rw [hL]; simp)
  have hb₁ : b₁ = 1 ∨ b₁ = 2 := hasPartsIn_one_two_of_mem hmem b₁ (by rw [hL]; simp)
  have hsuf : [b₁, 1] <:+ M.lower.blocks := ⟨[2, a₂] ++ inner, by rw [hL]; simp⟩
  have hpre : [2, a₂] <+: M.lower.blocks := ⟨inner ++ [b₁, 1], hL.symm⟩
  exact ⟨hlen,
    by rcases hb₁ with rfl | rfl <;> [exact Or.inl hsuf; exact Or.inr hsuf],
    by rcases ha₂ with rfl | rfl <;> [exact Or.inl hpre; exact Or.inr hpre]⟩

private lemma not_one_one_and_two_one_suffix {L : List ℕ}
    (h1 : [1, 1] <:+ L) (h2 : [2, 1] <:+ L) : False := by
  rcases h1 with ⟨r₁, hr₁⟩; rcases h2 with ⟨r₂, hr₂⟩
  have := congr_arg List.reverse (hr₁.trans hr₂.symm); simp at this

private lemma not_two_one_and_two_two_prefix {L : List ℕ}
    (h1 : [2, 1] <+: L) (h2 : [2, 2] <+: L) : False := by
  rcases h1 with ⟨r₁, hr₁⟩; rcases h2 with ⟨r₂, hr₂⟩
  have := hr₁.trans hr₂.symm; simp at this

/-- Six-step recurrence for `s_{n,k}` (`n ≥ 6, k ≥ 1`). -/
theorem sOneTwoCount_rec_six {n k : ℕ} (hn : 6 ≤ n) (hk : 1 ≤ k) :
    sOneTwoCount n k =
      rOneTwoCount (n - 4) (k - 1) + rOneTwoCount (n - 6) (k - 1) + sOneTwoCount (n - 4) k := by
  classical
  rw [sOneTwoCount_def]
  let S := (sOneTwoMeanders n).filter fun M ↦ M.meanderIndex = k
  have hs1 := (Finset.card_filter_add_card_filter_not (s := S)
    (fun M ↦ [1, 1] <:+ M.lower.blocks)).symm
  have hs2 := (Finset.card_filter_add_card_filter_not
    (s := S.filter fun M ↦ ¬ [1, 1] <:+ M.lower.blocks)
    (fun M ↦ [2, 1] <+: M.lower.blocks)).symm
  have hc1 : (S.filter fun M ↦ [1, 1] <:+ M.lower.blocks).card =
      rOneTwoCount (n - 4) (k - 1) := by
    rw [show S.filter (fun M ↦ [1, 1] <:+ M.lower.blocks) = (rOneTwoMeanders n).filter
        (fun M ↦ [2] <+: M.lower.blocks ∧ [1, 1] <:+ M.lower.blocks ∧ M.meanderIndex = k) from by
      ext M; simp only [Finset.mem_filter, S, mem_sOneTwoMeanders_iff, ← lastSuffix_iff_getLast?]
      exact ⟨fun ⟨⟨⟨hM, hp, _⟩, hidx⟩, h11⟩ ↦ ⟨hM, hp, h11, hidx⟩,
        fun ⟨hM, hp, h11, hidx⟩ ↦ ⟨⟨⟨hM, hp, List.IsSuffix.trans ⟨[1], rfl⟩ h11⟩, hidx⟩, h11⟩⟩]
    exact rOneTwo_strip_card [2] [1, 1] (by decide) (by decide) (by decide) (by decide)
      (by simp; omega) (by omega)
      (fun M hM _ _ ↦ by
        simpa using length_ge_of_one_two_sum (k := 2)
          (hasPartsIn_iff.mp (mem_rOneTwoMeanders_iff.mp hM).2) (by rw [M.lower.blocks_sum]; omega))
      k (k - 1) fun mid hsum hpos ↦ by
        rw [peel_two_one_one_index (by omega) mid (by simpa using hsum) hpos]; simp; omega
  have hc21 : ((S.filter fun M ↦ ¬ [1, 1] <:+ M.lower.blocks).filter
      fun M ↦ [2, 1] <+: M.lower.blocks).card = rOneTwoCount (n - 6) (k - 1) := by
    rw [show (S.filter fun M ↦ ¬ [1, 1] <:+ M.lower.blocks).filter
        (fun M ↦ [2, 1] <+: M.lower.blocks) = (rOneTwoMeanders n).filter
        (fun M ↦ [2, 1] <+: M.lower.blocks ∧ [2, 1] <:+ M.lower.blocks ∧ M.meanderIndex = k)
        from by
      ext M; simp only [Finset.mem_filter, S, mem_sOneTwoMeanders_iff, ← lastSuffix_iff_getLast?]
      refine ⟨fun ⟨⟨⟨⟨hM, hp, hs⟩, hidx⟩, hno⟩, h21⟩ ↦
          ⟨hM, h21, (sOneTwo_decomp_cases hn (mem_sOneTwoMeanders_iff.mpr
            ⟨hM, hp, lastSuffix_iff_getLast?.mp hs⟩)).2.1.resolve_left hno, hidx⟩,
        fun ⟨hM, h21, hs21, hidx⟩ ↦ ⟨⟨⟨⟨hM, List.IsPrefix.trans ⟨[1], rfl⟩ h21,
          List.IsSuffix.trans ⟨[2], rfl⟩ hs21⟩, hidx⟩,
          fun h11 ↦ not_one_one_and_two_one_suffix h11 hs21⟩, h21⟩⟩]
    exact rOneTwo_strip_card [2, 1] [2, 1] (by decide) (by decide) (by decide) (by decide)
      (by simp; omega) (by omega)
      (fun M hM hp hs ↦ (sOneTwo_decomp_cases hn (mem_sOneTwoMeanders_iff.mpr
        ⟨hM, List.IsPrefix.trans ⟨[1], rfl⟩ hp,
          lastSuffix_iff_getLast?.mp (List.IsSuffix.trans ⟨[2], rfl⟩ hs)⟩)).1)
      k (k - 1) fun mid hsum hpos ↦ by
        rw [peel_two_one_two_one_index hn mid (by simpa using hsum) hpos]; simp; omega
  have hc22 : ((S.filter fun M ↦ ¬ [1, 1] <:+ M.lower.blocks).filter
      fun M ↦ ¬ [2, 1] <+: M.lower.blocks).card = sOneTwoCount (n - 4) k := by
    rw [sOneTwoCount_def]
    have hflt : (S.filter fun M ↦ ¬ [1, 1] <:+ M.lower.blocks).filter
        (fun M ↦ ¬ [2, 1] <+: M.lower.blocks) = (rOneTwoMeanders n).filter (fun M ↦
          [2, 2] <+: M.lower.blocks ∧ [2, 1] <:+ M.lower.blocks ∧ M.meanderIndex = k) := by
      ext M; simp only [Finset.mem_filter, S, mem_sOneTwoMeanders_iff, ← lastSuffix_iff_getLast?]
      refine ⟨fun ⟨⟨⟨⟨hM, hp, hs⟩, hidx⟩, hno1⟩, hno2⟩ ↦ ?_,
          fun ⟨hM, h22, h21, hidx⟩ ↦ ?_⟩
      · have hd := sOneTwo_decomp_cases hn (mem_sOneTwoMeanders_iff.mpr
          ⟨hM, hp, lastSuffix_iff_getLast?.mp hs⟩)
        exact ⟨hM, hd.2.2.resolve_left hno2, hd.2.1.resolve_left hno1, hidx⟩
      · exact ⟨⟨⟨⟨hM, List.IsPrefix.trans ⟨[2], rfl⟩ h22, List.IsSuffix.trans ⟨[2], rfl⟩ h21⟩,
          hidx⟩, fun h11 ↦ not_one_one_and_two_one_suffix h11 h21⟩,
          fun h21' ↦ not_two_one_and_two_two_prefix h21' h22⟩
    rw [hflt]
    have hlen22 : ∀ M ∈ rOneTwoMeanders n, [2, 2] <+: M.lower.blocks →
        [2, 1] <:+ M.lower.blocks → 4 ≤ M.lower.blocks.length := fun M hM hp hs ↦
      (sOneTwo_decomp_cases hn (mem_sOneTwoMeanders_iff.mpr
        ⟨hM, List.IsPrefix.trans ⟨[2], rfl⟩ hp,
          lastSuffix_iff_getLast?.mp (List.IsSuffix.trans ⟨[2], rfl⟩ hs)⟩)).1
    have h7 : ∀ M ∈ rOneTwoMeanders n, [2, 2] <+: M.lower.blocks →
        [2, 1] <:+ M.lower.blocks → 7 ≤ n := fun M hM hp hs ↦ by
      have heq := list_strip_eq hp hs (by simpa using hlen22 M hM hp hs)
      have hsum := M.lower.blocks_sum; rw [heq] at hsum; simp at hsum; omega
    refine Finset.card_bij
      (fun M hM ↦ by
        have hM' := Finset.mem_filter.mp hM
        have hn7 := h7 M hM'.1 hM'.2.1 hM'.2.2.1
        have heq := list_strip_eq hM'.2.1 hM'.2.2.1
          (by simpa using hlen22 M hM'.1 hM'.2.1 hM'.2.2.1)
        have hsum : ([2] ++ (listMid [2, 2] [2, 1] M.lower.blocks ++ [1])).sum = n - 4 := by
          have hs := M.lower.blocks_sum; rw [heq] at hs; simp at hs ⊢; omega
        exact ⟨Composition.single (n - 4) (by omega),
          (compOfList ([2] ++ (listMid [2, 2] [2, 1] M.lower.blocks ++ [1]))
            (pos_wrap (by decide) (by decide) fun x hx ↦
              M.lower.blocks_pos (mem_of_mem_listMid hx))).cast hsum⟩)
      (fun M hM ↦ ?_) (fun M₁ hM₁ M₂ hM₂ heq ↦ ?_) (fun M' hM' ↦ ?_)
    · rcases Finset.mem_filter.mp hM with ⟨hMr, hp, hs, hidxM⟩
      have hMr' := mem_rOneTwoMeanders_iff.mp hMr
      have hn7 := h7 M hMr hp hs
      have heq := list_strip_eq hp hs (by simpa using hlen22 M hMr hp hs)
      have hmid_sum : (listMid [2, 2] [2, 1] M.lower.blocks).sum = n - 7 := by
        have hs' := M.lower.blocks_sum; rw [heq] at hs'; simp at hs'; omega
      have hcon := contract_two_two_two_one_index hn7 (listMid [2, 2] [2, 1] M.lower.blocks)
        hmid_sum fun x hx ↦ M.lower.blocks_pos (mem_of_mem_listMid hx)
      have hMeq : M = ⟨Composition.single n (by omega),
          (compOfList ([2, 2] ++ (listMid [2, 2] [2, 1] M.lower.blocks ++ [2, 1]))
            (pos_wrap (by decide) (by decide)
              fun x hx ↦ M.lower.blocks_pos (mem_of_mem_listMid hx))).cast
            (by simp [hmid_sum]; omega)⟩ :=
        Meander.ext (hMr'.1 (by omega)) (Composition.ext heq)
      have hidx_eq : k = (⟨Composition.single (n - 4) (by omega),
          (compOfList ([2] ++ (listMid [2, 2] [2, 1] M.lower.blocks ++ [1]))
            (pos_wrap (by decide) (by decide)
              fun x hx ↦ M.lower.blocks_pos (mem_of_mem_listMid hx))).cast
            (by simp [hmid_sum]; omega)⟩ : Meander (n - 4)).meanderIndex :=
        hidxM.symm.trans ((congr_arg Meander.meanderIndex hMeq).trans hcon)
      refine Finset.mem_filter.mpr ⟨mem_sOneTwoMeanders_iff.mpr ⟨mem_rOneTwoMeanders_iff.mpr
        ⟨fun _ ↦ rfl, hasPartsIn_iff.mpr fun x hx ↦ by
          simp only [Composition.cast_blocks, blocks_compOfList, List.mem_append,
            List.mem_singleton] at hx
          rcases hx with rfl | hx | rfl
          · simp
          · exact (hasPartsIn_iff.mp hMr'.2) x (mem_of_mem_listMid hx)
          · simp⟩,
        ⟨_, rfl⟩, lastSuffix_iff_getLast?.mp
          ⟨[2] ++ listMid [2, 2] [2, 1] M.lower.blocks,
            by rw [Composition.cast_blocks, blocks_compOfList]; simp⟩⟩, hidx_eq.symm⟩
    · rcases Finset.mem_filter.mp hM₁ with ⟨hMr₁, hp₁, hs₁, _⟩
      rcases Finset.mem_filter.mp hM₂ with ⟨hMr₂, hp₂, hs₂, _⟩
      have heq₁ := list_strip_eq hp₁ hs₁ (by simpa using hlen22 M₁ hMr₁ hp₁ hs₁)
      have heq₂ := list_strip_eq hp₂ hs₂ (by simpa using hlen22 M₂ hMr₂ hp₂ hs₂)
      have hmid : listMid [2, 2] [2, 1] M₁.lower.blocks =
          listMid [2, 2] [2, 1] M₂.lower.blocks := by
        have h' := congr_arg (fun X : Meander (n - 4) ↦ listMid [2] [1] X.lower.blocks) heq
        simp only [Composition.cast_blocks, blocks_compOfList, list_strip_mid] at h'; exact h'
      exact Meander.ext (((mem_rOneTwoMeanders_iff.mp hMr₁).1 (by omega)).trans
        ((mem_rOneTwoMeanders_iff.mp hMr₂).1 (by omega)).symm)
        (Composition.ext (by rw [heq₁, heq₂, hmid]))
    · rcases Finset.mem_filter.mp hM' with ⟨hMs', hidx'⟩
      have hMs'' := mem_sOneTwoMeanders_iff.mp hMs'
      have hMr'' := mem_rOneTwoMeanders_iff.mp hMs''.1
      have hlen2 : 2 ≤ M'.lower.blocks.length := by
        rcases hMs''.2.1 with ⟨r, hr⟩
        rcases r with _ | _
        · have hs := hMs''.2.2; rw [← hr] at hs; simp at hs
        · have := congr_arg List.length hr; simp at this ⊢; omega
      have hde' := list_strip_eq hMs''.2.1 (lastSuffix_iff_getLast?.mpr hMs''.2.2)
        (by simpa using hlen2)
      have hmid_sum : (listMid [2] [1] M'.lower.blocks).sum = n - 7 := by
        have hs := M'.lower.blocks_sum; rw [hde'] at hs; simp at hs; omega
      have hn7 : 7 ≤ n := by
        have hs := M'.lower.blocks_sum; rw [hde'] at hs; simp at hs; omega
      have hsumM : ([2, 2] ++ (listMid [2] [1] M'.lower.blocks ++ [2, 1])).sum = n := by
        simp [hmid_sum]; omega
      let M : Meander n := ⟨Composition.single n (by omega),
        (compOfList ([2, 2] ++ (listMid [2] [1] M'.lower.blocks ++ [2, 1]))
          (pos_wrap (by decide) (by decide) fun x hx ↦
            M'.lower.blocks_pos (mem_of_mem_listMid hx))).cast hsumM⟩
      have hcon := contract_two_two_two_one_index hn7 (listMid [2] [1] M'.lower.blocks) hmid_sum
        fun x hx ↦ M'.lower.blocks_pos (mem_of_mem_listMid hx)
      have hM'eq : M' = ⟨Composition.single (n - 4) (by omega),
          (compOfList ([2] ++ (listMid [2] [1] M'.lower.blocks ++ [1]))
            (pos_wrap (by decide) (by decide)
              fun x hx ↦ M'.lower.blocks_pos (mem_of_mem_listMid hx))).cast
            (by simp [hmid_sum]; omega)⟩ :=
        Meander.ext (hMr''.1 (by omega)) (Composition.ext hde')
      have hidxM : M.meanderIndex = k :=
        hcon.trans ((congr_arg Meander.meanderIndex hM'eq).symm.trans hidx')
      have hMlb : M.lower.blocks = [2, 2] ++ (listMid [2] [1] M'.lower.blocks ++ [2, 1]) := by
        change ((compOfList ([2, 2] ++ (listMid [2] [1] M'.lower.blocks ++ [2, 1])) _).cast
          hsumM).blocks = _
        rw [Composition.cast_blocks, blocks_compOfList]
      have hMr : M ∈ rOneTwoMeanders n := mem_rOneTwoMeanders_iff.mpr ⟨fun _ ↦ rfl,
        hasPartsIn_iff.mpr fun x hx ↦ by
          rw [hMlb] at hx
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with (rfl | rfl) | hx | (rfl | rfl)
          · simp
          · simp
          · exact (hasPartsIn_iff.mp hMr''.2) x (mem_of_mem_listMid hx)
          · simp
          · simp⟩
      exact ⟨M, Finset.mem_filter.mpr ⟨hMr, ⟨_, hMlb.symm⟩,
        ⟨[2, 2] ++ listMid [2] [1] M'.lower.blocks, by rw [hMlb]; simp⟩, hidxM⟩,
        Meander.ext (hMr''.1 (by omega)).symm (Composition.ext (by
          dsimp only
          rw [Composition.cast_blocks, blocks_compOfList, hMlb, list_strip_mid]
          exact hde'.symm))⟩
  change S.card = _; omega

/-! ### Deduced recurrences and base cases (`lines 1310–1312`) -/

private lemma sOneTwoCount_step {n k : ℕ} (hn : 4 ≤ n) (hk : 1 ≤ k) :
    sOneTwoCount n k = sOneTwoCount (n - 2) k + rOneTwoCount (n - 4) (k - 1) := by
  induction n using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    by_cases hn4 : n = 4
    · subst hn4; rw [sOneTwoCount_four, sOneTwoCount_eq_zero_of_lt_three (by decide)]
      simp only [Nat.sub_self, rOneTwoCount_zero_left, zero_add]
      rcases k with _ | _ | k <;> simp at hk ⊢
    · by_cases hn5 : n = 5
      · subst hn5; rw [sOneTwoCount_five, sOneTwoCount_three]
        rcases k with _ | _ | _ | k <;> simp [rOneTwoCount_small, rOneTwoCount_eq_zero_of_lt]
      · have hrec := sOneTwoCount_rec_six (by omega : 6 ≤ n) hk
        have hih := ih (n - 2) (by omega) (by omega) hk
        rw [show n - 2 - 2 = n - 4 by omega, show n - 2 - 4 = n - 6 by omega] at hih
        omega

/-- For `n ≥ 3`, `s_{n,1} = 1` (unique pattern `2 | 2 | \cdots | 1`). -/
theorem sOneTwoCount_one {n : ℕ} (hn : 3 ≤ n) : sOneTwoCount n 1 = 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn3 : n = 3
    · subst hn3; simp [sOneTwoCount_three]
    · have hs := sOneTwoCount_step (n := n) (k := 1) (by omega) le_rfl
      by_cases hn4 : n = 4
      · subst hn4
        have hs2 : sOneTwoCount (4 - 2) 1 = 0 := sOneTwoCount_eq_zero_of_lt_three (by decide)
        have hr0 : rOneTwoCount (4 - 4) 0 = 1 := by simp
        rw [hs2, hr0, zero_add] at hs; exact hs
      · have hih := ih (n - 2) (by omega) (by omega)
        have hr0 : rOneTwoCount (n - 4) 0 = 0 := rOneTwoCount_zero_right (by omega)
        rw [Nat.sub_self, hr0] at hs; omega

/-- Base values (`line 1312`): `r_{0,0} = r_{1,1} = r_{2,1} = r_{2,2} = 1` and
`r_{n,1} = 2` for `n ≥ 3`. -/
theorem rOneTwoCount_base :
    rOneTwoCount 0 0 = 1 ∧ rOneTwoCount 1 1 = 1 ∧ rOneTwoCount 2 1 = 1 ∧
      rOneTwoCount 2 2 = 1 ∧ ∀ n : ℕ, 3 ≤ n → rOneTwoCount n 1 = 2 := by
  refine ⟨by simp, rOneTwoCount_small.1, rOneTwoCount_small.2.1, rOneTwoCount_small.2.2,
    fun n hn ↦ ?_⟩
  rw [rOneTwoCount_split hn le_rfl, sOneTwoCount_one hn]
  have hr0 : rOneTwoCount (n - 2) 0 = 0 := rOneTwoCount_zero_right (by omega)
  simp [hr0]

private lemma sOneTwoCount_eq_sum {n k : ℕ} (hk : 2 ≤ k) :
    sOneTwoCount n k = ∑ j ∈ Finset.Icc 2 (n / 2), rOneTwoCount (n - 2 * j) (k - 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn4 : n < 4
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      rcases Nat.lt_or_eq_of_le (show n ≤ 3 by omega) with hn3 | rfl
      · exact sOneTwoCount_eq_zero_of_lt_three hn3
      · rw [sOneTwoCount_three, ite_eq_right_iff.mpr (by omega)]
    · rw [sOneTwoCount_step (by omega) (by omega), ih (n - 2) (by omega)]
      have hIcc : Finset.Icc 2 (n / 2) =
          insert 2 ((Finset.Icc 2 ((n - 2) / 2)).image (· + 1)) := by
        ext j; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_Icc]
        refine ⟨fun ⟨hj2, hjn⟩ ↦ ?_, fun h ↦ by rcases h with rfl | ⟨m, ⟨_, _⟩, rfl⟩ <;> omega⟩
        rcases Nat.eq_or_lt_of_le hj2 with rfl | hgt
        · exact .inl rfl
        · exact .inr ⟨j - 1, ⟨by omega, by omega⟩, by omega⟩
      rw [hIcc, Finset.sum_insert (by simp),
        Finset.sum_image (by intro a _ b _ h; dsimp at h; omega), add_comm]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show n - 2 * (j + 1) = n - 2 - 2 * j by omega]

/-- Recurrence (`line 1310`, `n ≥ 3, k ≥ 2`), with `if 4 ≤ n` guard at `n = 3`. -/
theorem rOneTwoCount_rec {n k : ℕ} (hn : 3 ≤ n) (hk : 2 ≤ k) :
    rOneTwoCount n k =
      rOneTwoCount (n - 2) (k - 1) + (if 4 ≤ n then rOneTwoCount (n - 4) (k - 2) else 0) +
        2 * ∑ j ∈ Finset.Icc 2 (n / 2), rOneTwoCount (n - 2 * j) (k - 1) := by
  rw [rOneTwoCount_split hn (by omega), sOneTwoCount_eq_sum hk]; simp [hk]

/-- Paper recurrence (`line 1310`) for `n ≥ 4, k ≥ 2`. -/
theorem rOneTwoCount_rec_of_four_le {n k : ℕ} (hn : 4 ≤ n) (hk : 2 ≤ k) :
    rOneTwoCount n k =
      rOneTwoCount (n - 2) (k - 1) + rOneTwoCount (n - 4) (k - 2) +
        2 * ∑ j ∈ Finset.Icc 2 (n / 2), rOneTwoCount (n - 2 * j) (k - 1) := by
  rw [rOneTwoCount_rec (by omega) hk, ite_eq_left_iff.mpr (fun h ↦ absurd hn h)]

/-! ### Generating functions `S(x, y)`, `R(x, y)`, and Theorem 5.2 -/

private lemma one_sub_sq_mul_sOneTwoGF :
    (1 - gfX ^ 2) * sOneTwoGF = gfX ^ 3 * gfY + gfX ^ 4 * gfY * rOneTwoGF := by
  rw [show (1 - gfX ^ 2) * sOneTwoGF = sOneTwoGF - (gfX ^ 2 * gfY ^ 0) * sOneTwoGF by ring,
    show gfX ^ 3 * gfY + gfX ^ 4 * gfY * rOneTwoGF =
      gfX ^ 3 * gfY ^ 1 + (gfX ^ 4 * gfY ^ 1) * rOneTwoGF by ring]
  apply ext_bivDeg; intro n k
  simp_rw [map_sub, map_add, coeff_sOneTwoGF, bivDeg_zero_apply, bivDeg_one_apply,
    coeff_bivDeg_gfX_pow_mul_gfY_pow_mul, coeff_sOneTwoGF, coeff_rOneTwoGF, bivDeg_zero_apply,
    bivDeg_one_apply, coeff_bivDeg_gfX_pow_mul_gfY_pow]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [show (0 : ℕ) ≠ 1 by decide]
  · by_cases hn3 : n < 3
    · have hs1 := sOneTwoCount_eq_zero_of_lt_three (k := k) hn3
      have hs2 := sOneTwoCount_eq_zero_of_lt_three (k := k) (n := n - 2) (by omega)
      simp [hs1, hs2, show n ≠ 3 by omega, show ¬ 4 ≤ n by omega]
    · by_cases hn3eq : n = 3
      · subst hn3eq; rw [sOneTwoCount_three, sOneTwoCount_eq_zero_of_lt_three (by decide)]
        rcases eq_or_ne k 1 with rfl | hne <;> simp [*]
      · have hn4 : 4 ≤ n := by omega
        have hk1 : 1 ≤ k := hk
        have hstep := sOneTwoCount_step hn4 hk1
        simp only [show 2 ≤ n by omega, show 0 ≤ k by omega, and_self, ↓reduceIte,
          show k - 0 = k by omega, show n ≠ 3 by omega, false_and, hn4, hk1, zero_add]
        have hq : (sOneTwoCount n k : ℚ) =
            sOneTwoCount (n - 2) k + rOneTwoCount (n - 4) (k - 1) := by exact_mod_cast hstep
        linarith

private lemma rOneTwoGF_rel :
    (1 - gfX ^ 2 * gfY - gfX ^ 4 * gfY ^ 2) * rOneTwoGF - 2 * sOneTwoGF =
      1 + gfX * gfY + gfX ^ 2 * gfY ^ 2 := by
  rw [show (1 - gfX ^ 2 * gfY - gfX ^ 4 * gfY ^ 2) * rOneTwoGF - 2 * sOneTwoGF =
      rOneTwoGF - (gfX ^ 2 * gfY ^ 1) * rOneTwoGF - (gfX ^ 4 * gfY ^ 2) * rOneTwoGF -
        MvPowerSeries.C 2 * sOneTwoGF by simp [map_ofNat]; ring,
    show (1 + gfX * gfY + gfX ^ 2 * gfY ^ 2 : MvPowerSeries (Fin 2) ℚ) =
      gfX ^ 0 * gfY ^ 0 + gfX ^ 1 * gfY ^ 1 + gfX ^ 2 * gfY ^ 2 by ring]
  apply ext_bivDeg; intro n k
  simp_rw [map_sub, map_add, MvPowerSeries.coeff_C_mul, coeff_rOneTwoGF, coeff_sOneTwoGF,
    bivDeg_zero_apply, bivDeg_one_apply, coeff_bivDeg_gfX_pow_mul_gfY_pow_mul,
    coeff_rOneTwoGF, bivDeg_zero_apply, bivDeg_one_apply, coeff_bivDeg_gfX_pow_mul_gfY_pow]
  by_cases hn0 : n = 0
  · subst hn0; simp [sOneTwoCount_eq_zero_of_lt_three]
  · by_cases hn1 : n = 1
    · subst hn1; simp only [sOneTwoCount_eq_zero_of_lt_three (by decide : 1 < 3)]
      rcases k with _ | _ | k
      · simp
      · simp [rOneTwoCount_base.2.1]
      · simp [rOneTwoCount_eq_zero_of_lt (by omega : 1 < k + 2)]
    · by_cases hn2 : n = 2
      · subst hn2; simp only [sOneTwoCount_eq_zero_of_lt_three (by decide : 2 < 3)]
        rcases k with _ | _ | _ | k
        · simp
        · simp [rOneTwoCount_base.2.2.1]
        · simp [rOneTwoCount_base.2.2.2.1, rOneTwoCount_eq_zero_of_lt (by decide : 0 < 1)]
        · simp [rOneTwoCount_eq_zero_of_lt (by omega : 2 < k + 3),
            rOneTwoCount_eq_zero_of_lt (by omega : 0 < k + 2)]
      · have hn3 : 3 ≤ n := by omega
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · have hr0 : rOneTwoCount n 0 = 0 := rOneTwoCount_zero_right (by omega)
          simp [hr0, show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega]
        · have hk1 : 1 ≤ k := hk
          have hsp := rOneTwoCount_split hn3 hk1
          simp only [show 2 ≤ n by omega, hk1, and_self, ↓reduceIte,
            show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega, false_and, add_zero]
          split_ifs at hsp ⊢ with hc
          · have hq : (rOneTwoCount n k : ℚ) = rOneTwoCount (n - 2) (k - 1) +
                rOneTwoCount (n - 4) (k - 2) + 2 * sOneTwoCount n k := by exact_mod_cast hsp
            linarith
          · have hq : (rOneTwoCount n k : ℚ) =
                rOneTwoCount (n - 2) (k - 1) + 2 * sOneTwoCount n k := by exact_mod_cast hsp
            linarith

/-- Polynomial equation for `R(x, y)` (`line 1314`). -/
theorem rOneTwoGF_mul :
    rOneTwoGF * (1 - gfX ^ 2 - gfX ^ 2 * gfY - gfX ^ 4 * gfY - gfX ^ 4 * gfY ^ 2 +
        gfX ^ 6 * gfY ^ 2) =
      1 + gfX * gfY - gfX ^ 2 + gfX ^ 2 * gfY ^ 2 + gfX ^ 3 * gfY - gfX ^ 4 * gfY ^ 2 := by
  have h1 := congr_arg ((1 - gfX ^ 2) * ·) rOneTwoGF_rel
  have h2 : (1 - gfX ^ 2) *
      ((1 - gfX ^ 2 * gfY - gfX ^ 4 * gfY ^ 2) * rOneTwoGF - 2 * sOneTwoGF) =
      rOneTwoGF * (1 - gfX ^ 2 - gfX ^ 2 * gfY - gfX ^ 4 * gfY - gfX ^ 4 * gfY ^ 2 +
        gfX ^ 6 * gfY ^ 2) - 2 * gfX ^ 3 * gfY := by
    calc (1 - gfX ^ 2) *
          ((1 - gfX ^ 2 * gfY - gfX ^ 4 * gfY ^ 2) * rOneTwoGF - 2 * sOneTwoGF)
        = (1 - gfX ^ 2) * (1 - gfX ^ 2 * gfY - gfX ^ 4 * gfY ^ 2) * rOneTwoGF -
            2 * ((1 - gfX ^ 2) * sOneTwoGF) := by ring
      _ = (1 - gfX ^ 2) * (1 - gfX ^ 2 * gfY - gfX ^ 4 * gfY ^ 2) * rOneTwoGF -
            2 * (gfX ^ 3 * gfY + gfX ^ 4 * gfY * rOneTwoGF) := by rw [one_sub_sq_mul_sOneTwoGF]
      _ = _ := by ring
  rw [h2] at h1; linear_combination h1

/-- Rational generating function `R(x, y)` (`line 1314`). -/
theorem rOneTwoGF_eq :
    rOneTwoGF =
      (1 + gfX * gfY - gfX ^ 2 + gfX ^ 2 * gfY ^ 2 + gfX ^ 3 * gfY - gfX ^ 4 * gfY ^ 2) *
        (1 - gfX ^ 2 - gfX ^ 2 * gfY - gfX ^ 4 * gfY - gfX ^ 4 * gfY ^ 2 +
          gfX ^ 6 * gfY ^ 2)⁻¹ :=
  (MvPowerSeries.eq_mul_inv_iff_mul_eq (by simp)).mpr rOneTwoGF_mul

private lemma comp_hasPartsIn_one_two_n_cases {n : ℕ} (hn : 3 ≤ n) {c : Composition n}
    (hc : HasPartsIn {1, 2, n} c) :
    c = Composition.single n (by omega) ∨ HasPartsIn {1, 2} c := by
  by_cases hmem : n ∈ c.blocks
  · left; ext1
    rcases List.mem_iff_append.mp hmem with ⟨l₁, l₂, heq⟩
    have hsum := c.blocks_sum; rw [heq] at hsum; simp only [List.sum_append, List.sum_cons] at hsum
    have hl₁ : l₁ = [] := by
      rcases l₁ with _ | ⟨x, _⟩; · rfl
      have : 0 < x := c.blocks_pos (by rw [heq]; simp); simp at hsum; omega
    have hl₂ : l₂ = [] := by
      rcases l₂ with _ | ⟨x, _⟩; · rfl
      have : 0 < x := c.blocks_pos (by rw [heq]; simp); simp at hsum; omega
    simp [heq, hl₁, hl₂]
  · right; rw [hasPartsIn_iff]; intro b hb
    rcases (hasPartsIn_iff.mp hc) b hb with rfl | rfl | rfl
    · simp
    · simp
    · exact absurd hb hmem

/-- Four-case decomposition (`line 1292`) for `n ≥ 3`. -/
theorem meanderOneTwoNCount_of_three_le {n k : ℕ} (hn : 3 ≤ n) :
    meanderOneTwoNCount n k =
      meanderCount {1, 2} n k + 2 * rOneTwoCount n k + (if k = n then 1 else 0) := by
  classical
  let cₙ := Composition.single n (by omega); let M₀ : Meander n := ⟨cₙ, cₙ⟩
  have hnot12 : ¬ HasPartsIn {1, 2} cₙ := fun h ↦ by
    have := (hasPartsIn_iff.mp h) n (by simp [cₙ]); simp at this; omega
  have hmono : ∀ {c : Composition n}, HasPartsIn {1, 2} c → HasPartsIn {1, 2, n} c := fun h ↦
    hasPartsIn_iff.mpr fun b hb ↦ by
      rcases (hasPartsIn_iff.mp h) b hb with rfl | rfl <;> simp
  have hcn12n : HasPartsIn {1, 2, n} cₙ := hasPartsIn_iff.mpr fun b hb ↦ by
    simp only [cₙ, Composition.single_blocks, List.mem_singleton] at hb; simp [hb]
  let S := (restrictedMeanders {1, 2, n} n).filter fun M ↦ M.meanderIndex = k
  have hsp1 := (Finset.card_filter_add_card_filter_not (s := S) (fun M ↦ M.upper = cₙ)).symm
  have hsp2 := (Finset.card_filter_add_card_filter_not
    (s := S.filter fun M ↦ M.upper = cₙ) (fun M ↦ M.lower = cₙ)).symm
  have hsp3 := (Finset.card_filter_add_card_filter_not
    (s := S.filter fun M ↦ M.upper ≠ cₙ) (fun M ↦ M.lower = cₙ)).symm
  have h11 : ((S.filter fun M ↦ M.upper = cₙ).filter fun M ↦ M.lower = cₙ).card =
      if k = n then 1 else 0 := by
    have hM0 : M₀.meanderIndex = n := meanderIndex_single_single (by omega)
    have hflt : ((S.filter fun M ↦ M.upper = cₙ).filter fun M ↦ M.lower = cₙ) =
        if k = n then {M₀} else ∅ := by
      split_ifs with hkn <;> ext M <;>
        simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, S,
          mem_restrictedMeanders_iff, Meander.hasPartsIn_iff]
      · refine ⟨fun ⟨⟨_, hU⟩, hL⟩ ↦ Meander.ext hU hL, fun h ↦ ?_⟩
        subst h; exact ⟨⟨⟨⟨hcn12n, hcn12n⟩, hM0.trans hkn.symm⟩, rfl⟩, rfl⟩
      · simp only [iff_false, not_and]; intro ⟨⟨_, hidx⟩, hU⟩ hL
        have hMeq : M = M₀ := Meander.ext hU hL; rw [hMeq, hM0] at hidx; exact hkn hidx.symm
    rw [hflt]; split_ifs <;> simp
  have h12 : ((S.filter fun M ↦ M.upper = cₙ).filter fun M ↦ M.lower ≠ cₙ).card =
      rOneTwoCount n k := by
    rw [rOneTwoCount_def]; apply congr_arg Finset.card; ext M
    simp only [Finset.mem_filter, S, mem_restrictedMeanders_iff, Meander.hasPartsIn_iff,
      mem_rOneTwoMeanders_iff]
    refine ⟨fun ⟨⟨⟨⟨_, hL⟩, hidx⟩, hU⟩, hLne⟩ ↦
        ⟨⟨fun _ ↦ hU, (comp_hasPartsIn_one_two_n_cases hn hL).resolve_left hLne⟩, hidx⟩,
      fun ⟨⟨hU, hL12⟩, hidx⟩ ↦
        ⟨⟨⟨⟨hU (by omega) ▸ hcn12n, hmono hL12⟩, hidx⟩, hU (by omega)⟩, fun h ↦ hnot12 (h ▸ hL12)⟩⟩
  have h21 : ((S.filter fun M ↦ M.upper ≠ cₙ).filter fun M ↦ M.lower = cₙ).card =
      rOneTwoCount n k := by
    rw [rOneTwoCount_def]
    refine Finset.card_bij (fun M _ ↦ M.swap) (fun M hM ↦ ?_)
      (fun _ _ _ _ h ↦ by simpa using congr_arg Meander.swap h)
      (fun M' hM' ↦ ⟨M'.swap, ?_, M'.swap_swap⟩)
    · simp only [Finset.mem_filter, S, mem_restrictedMeanders_iff, Meander.hasPartsIn_iff,
        mem_rOneTwoMeanders_iff] at hM ⊢
      rcases hM with ⟨⟨⟨⟨hU, _⟩, hidx⟩, hUne⟩, hL⟩
      exact ⟨⟨fun _ ↦ by simp [hL]; rfl,
        (comp_hasPartsIn_one_two_n_cases hn hU).resolve_left hUne⟩,
        by simpa [Meander.meanderIndex_swap] using hidx⟩
    · simp only [Finset.mem_filter, S, mem_restrictedMeanders_iff, Meander.hasPartsIn_iff,
        mem_rOneTwoMeanders_iff] at hM' ⊢
      rcases hM' with ⟨⟨hU, hL12⟩, hidx⟩; have hU' := hU (by omega)
      exact ⟨⟨⟨⟨hmono hL12, by simp [hU']⟩, by simpa [Meander.meanderIndex_swap] using hidx⟩,
        fun h ↦ hnot12 (by simpa using h ▸ hL12)⟩, by simp [hU']; rfl⟩
  have h22 : ((S.filter fun M ↦ M.upper ≠ cₙ).filter fun M ↦ M.lower ≠ cₙ).card =
      meanderCount {1, 2} n k := by
    rw [meanderCount_def]; apply congr_arg Finset.card; ext M
    simp only [Finset.mem_filter, S, mem_restrictedMeanders_iff, Meander.hasPartsIn_iff]
    refine ⟨fun ⟨⟨⟨⟨hU, hL⟩, hidx⟩, hUne⟩, hLne⟩ ↦
        ⟨⟨(comp_hasPartsIn_one_two_n_cases hn hU).resolve_left hUne,
          (comp_hasPartsIn_one_two_n_cases hn hL).resolve_left hLne⟩, hidx⟩,
      fun ⟨⟨hU12, hL12⟩, hidx⟩ ↦
        ⟨⟨⟨⟨hmono hU12, hmono hL12⟩, hidx⟩, fun h ↦ hnot12 (h ▸ hU12)⟩,
          fun h ↦ hnot12 (h ▸ hL12)⟩⟩
  rw [meanderOneTwoNCount_def, meanderCount_def]; change S.card = _
  simp only [ne_eq] at hsp1 hsp2 hsp3 h11 h12 h21 h22; omega

private noncomputable def diagThreeGF : MvPowerSeries (Fin 2) ℚ :=
  fun d ↦ if 3 ≤ d 0 ∧ d 0 = d 1 then 1 else 0

@[simp]
private lemma coeff_diagThreeGF (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d diagThreeGF = if 3 ≤ d 0 ∧ d 0 = d 1 then 1 else 0 := rfl

private lemma geom_three_eq :
    (gfX * gfY) ^ 3 * (1 - gfX * gfY)⁻¹ = diagThreeGF := by
  refine ((MvPowerSeries.eq_mul_inv_iff_mul_eq (by simp)).mpr ?_).symm
  rw [show diagThreeGF * (1 - gfX * gfY) =
      diagThreeGF - (gfX ^ 1 * gfY ^ 1) * diagThreeGF by ring,
    show (gfX * gfY) ^ 3 = gfX ^ 3 * gfY ^ 3 by ring]
  apply ext_bivDeg; intro n k
  simp only [map_sub, coeff_bivDeg_gfX_pow_mul_gfY_pow_mul, coeff_diagThreeGF,
    bivDeg_zero_apply, bivDeg_one_apply, coeff_bivDeg_gfX_pow_mul_gfY_pow]
  split_ifs <;> first | (norm_num; done) | omega

/-- Decomposition of `A_{\{1,2,n\}}(x, y)` (`line 1292`). -/
theorem meanderOneTwoNGF_eq_decomp :
    meanderOneTwoNGF =
      meanderGF {1, 2} + 2 * (rOneTwoGF - 1 - gfX * gfY - gfX ^ 2 * gfY ^ 2 - gfX ^ 2 * gfY) +
        (gfX * gfY) ^ 3 * (1 - gfX * gfY)⁻¹ := by
  rw [geom_three_eq, show meanderGF {1, 2} +
        2 * (rOneTwoGF - 1 - gfX * gfY - gfX ^ 2 * gfY ^ 2 - gfX ^ 2 * gfY) + diagThreeGF =
      meanderGF {1, 2} +
        MvPowerSeries.C 2 * (rOneTwoGF - gfX ^ 0 * gfY ^ 0 - gfX ^ 1 * gfY ^ 1 -
          gfX ^ 2 * gfY ^ 2 - gfX ^ 2 * gfY ^ 1) + diagThreeGF by simp [map_ofNat]]
  apply ext_bivDeg; intro n k
  simp only [map_add, map_sub, MvPowerSeries.coeff_C_mul, coeff_meanderOneTwoNGF, coeff_meanderGF,
    coeff_rOneTwoGF, coeff_diagThreeGF, bivDeg_zero_apply, bivDeg_one_apply,
    coeff_bivDeg_gfX_pow_mul_gfY_pow]
  by_cases hn0 : n = 0
  · subst hn0; simp [meanderOneTwoNCount_def]
  · by_cases hn1 : n = 1
    · subst hn1
      have hset : ({1, 2, 1} : Set ℕ) = {1, 2} := by ext x; simp; tauto
      simp only [meanderOneTwoNCount_def, hset]
      rcases k with _ | _ | k
      · simp
      · simp [rOneTwoCount_base.2.1]
      · simp [rOneTwoCount_eq_zero_of_lt (by omega : 1 < k + 2)]
    · by_cases hn2 : n = 2
      · subst hn2
        have hset : ({1, 2, 2} : Set ℕ) = {1, 2} := by ext x; simp
        simp only [meanderOneTwoNCount_def, hset]
        rcases k with _ | _ | _ | k
        · simp
        · simp [rOneTwoCount_base.2.2.1]
        · simp [rOneTwoCount_base.2.2.2.1]
        · simp [rOneTwoCount_eq_zero_of_lt (by omega : 2 < k + 3)]
      · have hn3 : 3 ≤ n := by omega
        rw [meanderOneTwoNCount_of_three_le hn3]
        simp only [hn0, hn1, hn2, hn3, false_and, ↓reduceIte, sub_zero, true_and]
        push_cast; simp [eq_comm]

/-- Theorem 5.2 (`\label{thm:12n}`, `line 1275`):
`A_{\{1,2,n\}}(x, y) = A_{\{1,2\}}(x, y) + \frac{3 x^3 y^3 + 2 x^3 y^2 - 2 x^2 y - 2}{1 - xy}
+ \frac{2(1 + xy - x^2 + x^2 y^2 + x^3 y - x^4 y^2)}{1 - x^2 - x^2 y - x^4 y - x^4 y^2 +
x^6 y^2}`. -/
theorem meanderOneTwoNGF_eq :
    meanderOneTwoNGF =
      meanderGF {1, 2} +
        (3 * gfX ^ 3 * gfY ^ 3 + 2 * gfX ^ 3 * gfY ^ 2 - 2 * gfX ^ 2 * gfY - 2) *
          (1 - gfX * gfY)⁻¹ +
        2 * (1 + gfX * gfY - gfX ^ 2 + gfX ^ 2 * gfY ^ 2 + gfX ^ 3 * gfY - gfX ^ 4 * gfY ^ 2) *
          (1 - gfX ^ 2 - gfX ^ 2 * gfY - gfX ^ 4 * gfY - gfX ^ 4 * gfY ^ 2 +
            gfX ^ 6 * gfY ^ 2)⁻¹ := by
  have hc : MvPowerSeries.constantCoeff (1 - gfX * gfY : MvPowerSeries (Fin 2) ℚ) ≠ 0 := by simp
  have hmid : -2 * (1 + gfX * gfY + gfX ^ 2 * gfY ^ 2 + gfX ^ 2 * gfY) +
      (gfX * gfY) ^ 3 * (1 - gfX * gfY)⁻¹ =
      (3 * gfX ^ 3 * gfY ^ 3 + 2 * gfX ^ 3 * gfY ^ 2 - 2 * gfX ^ 2 * gfY - 2) *
        (1 - gfX * gfY)⁻¹ := by
    rw [MvPowerSeries.eq_mul_inv_iff_mul_eq hc, add_mul, mul_assoc ((gfX * gfY) ^ 3),
      MvPowerSeries.inv_mul_cancel _ hc, mul_one]
    ring
  rw [meanderOneTwoNGF_eq_decomp, rOneTwoGF_eq]; linear_combination hmid

/-! ### Example 5.3 (`lines 1319–1352`) -/

/-- Meander `\frac{9}{2|1|2|1|2|1}` from Example 5.3 (`line 1320`). -/
@[expose] def example53Meander : Meander 9 where
  upper := Composition.single 9 (by decide)
  lower := compOfList [2, 1, 2, 1, 2, 1] (by decide)

/-- Reduced meander `\frac{3}{2|1}` obtained by removing the outer 6-vertex path (`line 1351`). -/
@[expose] def example53Reduced : Meander 3 where
  upper := Composition.single 3 (by decide)
  lower := compOfList [2, 1] (by decide)

/-- Verification of Example 5.3 (`lines 1319–1352`): `\frac{9}{2|1|2|1|2|1}` has `0` cycles,
`2` paths, and index `2`, while `\frac{3}{2|1}` has `0` cycles, `1` path, and index `1`. -/
theorem example_5_3_verification :
    example53Meander.cycleCount = 0 ∧ example53Meander.pathCount = 2 ∧
      example53Meander.meanderIndex = 2 ∧
      example53Reduced.cycleCount = 0 ∧ example53Reduced.pathCount = 1 ∧
      example53Reduced.meanderIndex = 1 ∧
      example53Meander.meanderIndex = example53Reduced.meanderIndex + 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first
    | (rw [Meander.cycleCount_eq_compCycleCount]; decide)
    | (rw [Meander.pathCount_eq_compPathCount]; decide)
    | (rw [Meander.meanderIndex_eq_compIndex]; decide)
    | (rw [Meander.meanderIndex_eq_compIndex, Meander.meanderIndex_eq_compIndex]; decide)

end Papers.arxiv_2512_05890
end
