module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soichiro Migita, Kyotaro Uehata, Tomohiro
   I, "On the Smallest Size of Internal Collage Systems", arXiv:2509.11602,
   https://arxiv.org/abs/2509.11602. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_11602.FactorizationTree

import Mathlib.Tactic.Linarith

/-!
# Backward Direction (`⇐`) of Lemma 4

This module constructs an internal collage system of exact size `|F| + #(Type-C) + σ(T) - 1`
from any valid reference structure `S : ValidReferenceStructure T F` (`main.tex:419-443`).

## Main results

* `Papers.arxiv_2509_11602.ics_of_validRefStructure`: given `S : ValidReferenceStructure T F`,
  produces `G : CollageSystem α` with `G.Derives T`, `G.IsInternal`, `G.icsFactorization = F`,
  `G.numTrunc = S.numTypeC`, `G.numAtomic = T.toFinset.card`, and
  `G.size = F.length + S.numTypeC + T.toFinset.card - 1`.
-/

public section

namespace Papers.arxiv_2509_11602

section BackwardDirection

variable {α : Type*}

private theorem drop_take_append {β : Type*} (F : List β) {a m b : ℕ}
    (ham : a ≤ m) (hmb : m ≤ b) :
    (F.drop a).take (m - a) ++ (F.drop m).take (b - m) = (F.drop a).take (b - a) := by
  have h1 : (F.drop a).take (m - a) ++ ((F.drop a).drop (m - a)).take (b - m) =
      (F.drop a).take ((m - a) + (b - m)) := by
    set L := F.drop a
    have hsplit : L.take ((m - a) + (b - m)) =
        (L.take ((m - a) + (b - m))).take (m - a) ++
        (L.take ((m - a) + (b - m))).drop (m - a) :=
      (List.take_append_drop (m - a) _).symm
    rw [hsplit, List.take_take, Nat.min_eq_left (Nat.le_add_right _ _), List.drop_take]
    congr 2; omega
  rw [List.drop_drop, Nat.add_sub_cancel' ham] at h1
  rw [h1]; congr 1; omega

private theorem drop_take_one {β : Type*} (F : List β) {k : ℕ} (hk : k < F.length) :
    (F.drop k).take 1 = [F[k]] := by
  have hpos : 0 < (F.drop k).length := by simp; omega
  cases hd : F.drop k with
  | nil => rw [hd] at hpos; simp at hpos
  | cons x xs =>
    have hx : x = F[k] := by
      have h0 : (F.drop k)[0]'hpos = F[k] := by simp
      rw [← h0]; simp [hd]
    simp [hx]

private theorem eq_singleton_of_length_eq_one {β : Type*} {w : List β} (h1 : w.length = 1) :
    w = [w[0]'(by omega)] := by
  apply List.ext_getElem
  · simp [h1]
  · intro j _ hj2
    have hj0 : j = 0 := by simpa using hj2
    subst hj0; rfl

private theorem agree_rep_left {rootTree l : LTree} {a b k : ℕ}
    (hnd : (LTree.rep a b l k).intSpans.Nodup)
    (hagree : ∀ p ∈ (LTree.rep a b l k).intSpans,
      p ∈ rootTree.intSpans ∧ rootTree.findInt p.1 p.2 = (LTree.rep a b l k).findInt p.1 p.2) :
    ∀ p ∈ l.intSpans, p ∈ rootTree.intSpans ∧ rootTree.findInt p.1 p.2 = l.findInt p.1 p.2 := by
  simp only [LTree.intSpans_rep, List.nodup_cons] at hnd
  intro p hp
  have h1 := hagree p (List.mem_cons_of_mem _ hp)
  have hne : ¬ (a = p.1 ∧ b = p.2) := fun ⟨h1', h2'⟩ => hnd.1 (by rwa [h1', h2'])
  refine ⟨h1.1, ?_⟩
  rw [h1.2]; simp [hne]

private theorem agree_concat_left {I₃ : Finset (ℕ × ℕ)} {rootTree l r : LTree} {a b : ℕ}
    (hwfl : l.WF I₃) (hnd : (LTree.concat a b l r).intSpans.Nodup)
    (hagree : ∀ p ∈ (LTree.concat a b l r).intSpans,
      p ∈ rootTree.intSpans ∧
      rootTree.findInt p.1 p.2 = (LTree.concat a b l r).findInt p.1 p.2) :
    ∀ p ∈ l.intSpans, p ∈ rootTree.intSpans ∧ rootTree.findInt p.1 p.2 = l.findInt p.1 p.2 := by
  simp only [LTree.intSpans_concat, List.nodup_cons, List.mem_append, List.nodup_append] at hnd
  obtain ⟨hnot_ab, hndl, _, _⟩ := hnd
  intro p hp
  have h1 := hagree p (List.mem_cons_of_mem _ (List.mem_append_left _ hp))
  have hne : ¬ (a = p.1 ∧ b = p.2) := fun ⟨h1', h2'⟩ => hnot_ab (Or.inl (by rwa [h1', h2']))
  refine ⟨h1.1, ?_⟩
  rw [h1.2]; simp only [LTree.findInt_concat, hne, ↓reduceIte]
  rcases LTree.findInt_of_wf hwfl hndl p.1 p.2 hp with ⟨_, hf, _⟩ | ⟨_, hf, _⟩ <;> simp [hf]

private theorem agree_concat_right {I₃ : Finset (ℕ × ℕ)} {rootTree l r : LTree} {a b : ℕ}
    (hwfl : l.WF I₃) (hnd : (LTree.concat a b l r).intSpans.Nodup)
    (hagree : ∀ p ∈ (LTree.concat a b l r).intSpans,
      p ∈ rootTree.intSpans ∧
      rootTree.findInt p.1 p.2 = (LTree.concat a b l r).findInt p.1 p.2) :
    ∀ p ∈ r.intSpans, p ∈ rootTree.intSpans ∧ rootTree.findInt p.1 p.2 = r.findInt p.1 p.2 := by
  simp only [LTree.intSpans_concat, List.nodup_cons, List.mem_append, List.nodup_append] at hnd
  obtain ⟨hnot_ab, _, _, hdisj⟩ := hnd
  intro p hp
  have h1 := hagree p (List.mem_cons_of_mem _ (List.mem_append_right _ hp))
  have hne : ¬ (a = p.1 ∧ b = p.2) := fun ⟨h1', h2'⟩ => hnot_ab (Or.inr (by rwa [h1', h2']))
  have hnotl : p ∉ l.intSpans := fun hpl => hdisj p hpl p hp rfl
  refine ⟨h1.1, ?_⟩
  rw [h1.2]; simp only [LTree.findInt_concat, hne, ↓reduceIte,
    LTree.findInt_none_of_not_mem hwfl p hnotl, Option.none_or]

private theorem span_lt_of_wf {I₃ : Finset (ℕ × ℕ)} {t : LTree} (hwf : t.WF I₃) :
    t.span.1 < t.span.2 := by
  cases t with
  | leaf _ => simp
  | rep _ _ _ _ => rcases hwf with ⟨h1, h2, _⟩; simp; omega
  | concat _ _ _ _ => rcases hwf with ⟨_, h1, h2, _⟩; simp; omega

private theorem span_mem_int_of_gt {t : LTree} (hgt : t.span.1 + 1 < t.span.2) :
    t.span ∈ t.intSpans := by
  cases t with
  | leaf _ => simp at hgt
  | rep _ _ _ _ => simp
  | concat _ _ _ _ => simp

private theorem span_mem_leaf_of_eq {I₃ : Finset (ℕ × ℕ)} {t : LTree} (hwf : t.WF I₃)
    (heq : t.span.2 = t.span.1 + 1) : t.span.1 ∈ t.leafIndices := by
  cases t with
  | leaf _ => simp
  | rep _ _ _ _ => rcases hwf with ⟨h1, h2, _⟩; simp at heq; omega
  | concat _ _ _ _ => rcases hwf with ⟨_, h1, h2, _⟩; simp at heq; omega

private theorem backInternal_cases [DecidableEq α] {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) {a b : ℕ} (hu_mem : NTId.internal a b ∈ backRawNTs S) :
    (a + 1 < b ∧ b ≤ F.length) ∧
    ((∃ k, ∃ hk : k < F.length, (backRootTree S).findInt a b = some (Sum.inl k) ∧
        a < k ∧ b = k + 1 ∧ 1 < F[k].length ∧
        (∃ r, S.ref ⟨k, hk⟩ = .typeB a r) ∧
        (a + 1 < k → (a, k) ∈ (backRootTree S).intSpans) ∧
        (k = a + 1 → a ∈ (backRootTree S).leafIndices)) ∨
     (∃ m, (backRootTree S).findInt a b = some (Sum.inr m) ∧
        a < m ∧ m < b ∧
        (a + 1 < m → (a, m) ∈ (backRootTree S).intSpans) ∧
        (m = a + 1 → a ∈ (backRootTree S).leafIndices) ∧
        (m + 1 < b → (m, b) ∈ (backRootTree S).intSpans) ∧
        (b = m + 1 → m ∈ (backRootTree S).leafIndices))) := by
  obtain ⟨_, hroot_wf, hroot_nd, _, hroot_int_b, _, _, _⟩ := backRootTree_spec S
  obtain ⟨_, _, hmem_int, _, _, _, _, _, _, _⟩ := backOrderedNTs_spec S
  have hab_mem : (a, b) ∈ (backRootTree S).intSpans := (hmem_int a b).mp hu_mem
  have hab_b := hroot_int_b (a, b) hab_mem
  refine ⟨⟨hab_b.2.1, hab_b.2.2⟩, ?_⟩
  rcases LTree.findInt_of_wf hroot_wf hroot_nd a b hab_mem with
    ⟨k, hfi, hak, hbk, hI₃_ab, hcov_ak, hlf_ak⟩ |
    ⟨m, hfi, ham, hmb, hcov_am, hlf_am, hcov_mb, hlf_mb⟩
  · obtain ⟨k', hlen_k', r, hrk', heq_b⟩ := (mem_backI₃_iff S a b).mp hI₃_ab
    have hk : k < F.length := by omega
    have hk_eq : k' = ⟨k, hk⟩ := Fin.ext (by dsimp only; omega)
    rw [hk_eq] at hlen_k' hrk'
    exact Or.inl ⟨k, hk, hfi, hak, hbk, hlen_k', ⟨r, hrk'⟩, hcov_ak, hlf_ak⟩
  · exact Or.inr ⟨m, hfi, ham, hmb, hcov_am, hlf_am, hcov_mb, hlf_mb⟩

private theorem backRule_acyclic [DecidableEq α] {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) (idx : Fin (backOrderedNTs S).length) :
    match backRule S idx with
    | .atomic _ => True
    | .concat y z => y < idx.1 ∧ z < idx.1
    | .rep y r => y < idx.1 ∧ 3 ≤ r
    | .trunc y _ _ => y < idx.1 := by
  obtain ⟨_, _, _, _, _, _, hroot_cov_int, _⟩ := backRootTree_spec S
  obtain ⟨_, hmem_trunc, _, _, _, _, hL_nd, hL_mem, _, hidx_lt⟩ := backOrderedNTs_spec S
  have hu_mem : (backOrderedNTs S)[idx.1] ∈ backRawNTs S := (hL_mem _).mp (List.getElem_mem idx.2)
  have hidx_self : (backOrderedNTs S).idxOf (backOrderedNTs S)[idx.1] = idx.1 :=
    idxOf_getElem_nodup hL_nd idx.1 idx.2
  cases hu : (backOrderedNTs S)[idx.1] with
  | atom a => rw [backRule_atom S hu]; trivial
  | trunc k =>
    rw [hu] at hu_mem hidx_self
    obtain ⟨hk, hlen_gt, hC⟩ := (hmem_trunc k).mp hu_mem
    have hv := S.ref_valid ⟨k, hk⟩ hlen_gt
    cases hr : S.ref ⟨k, hk⟩ with
    | typeA _ _ => rw [hr] at hC; simp at hC
    | typeB _ _ => rw [hr] at hC; simp at hC
    | typeC i j b =>
      rw [backRule_trunc S hk hu hr]; dsimp only
      rw [hr] at hv; dsimp only at hv
      have hI_mem : (i, j + 1) ∈ backSAll S :=
        mem_backSAll_of_mem_backIIdx S ((mem_backIIdx_iff S i (j + 1)).mpr
          ((refLeafIntervals_iff _ _ _ _).mpr ⟨⟨k, hk⟩, hlen_gt, by rw [hr]; exact ⟨rfl, rfl⟩⟩))
      have hnotB_ij : j + 1 = i + 1 → ∀ hi : i < F.length,
          ¬ (1 < F[i].length ∧ (S.ref ⟨i, hi⟩).isTypeB = true) := by
        rintro hje hi ⟨hleni, hBi⟩
        have hij : i = j := by omega
        subst hij
        exact S.typeB_not_mem_leaf (k := ⟨i, hi⟩) hleni hBi
          ((refLeafIntervals_iff _ _ _ _).mpr ⟨⟨k, hk⟩, hlen_gt, by rw [hr]; exact ⟨rfl, rfl⟩⟩)
      obtain ⟨ht_mem, _, ht_key, _⟩ := backResolve_spec S i (j + 1) (by omega) (by omega)
        (fun hgt => hroot_cov_int (i, j + 1) hI_mem (Nat.zero_le _) (by omega) hgt) hnotB_ij
      have hdp_pos : 0 < S.depth ⟨k, hk⟩ := by
        have := S.depth_gt ⟨k, hk⟩ hlen_gt ⟨i, by omega⟩
          (by simp [hr])
          (by simp only [hr, FactorRef.rightIdx_typeC]; exact hv.1)
        omega
      have hmd_lt : maxDepth S i (j + 1) < S.depth ⟨k, hk⟩ :=
        maxDepth_lt S hdp_pos fun t ht1 ht2 =>
          S.depth_gt ⟨k, hk⟩ hlen_gt t (by simp [hr]; omega)
            (by simp [hr]; omega)
      have hkey_lt' : ntKey S (resolveSpan S i (j + 1)) < ntKey S (.trunc k) := by
        simp only [ntKey_trunc, hk, ↓reduceDIte] at ht_key ⊢
        have hmul : (maxDepth S i (j + 1) + 1) * (F.length + 1) ≤
            S.depth ⟨k, hk⟩ * (F.length + 1) :=
          Nat.mul_le_mul_right (F.length + 1) hmd_lt
        rw [Nat.add_mul, one_mul] at hmul; omega
      rw [← hidx_self]; exact hidx_lt _ _ ht_mem hu_mem hkey_lt'
  | internal a b =>
    rw [hu] at hu_mem hidx_self
    obtain ⟨⟨_, hb_le⟩, hcases⟩ := backInternal_cases S hu_mem
    rcases hcases with
      ⟨k, hk, hfi, hak, hbk, hlen_k', ⟨r, hrk'⟩, hcov_ak, hlf_ak⟩ |
      ⟨m, hfi, ham, hmb, hcov_am, hlf_am, hcov_mb, hlf_mb⟩
    · have hv := S.ref_valid ⟨k, hk⟩ hlen_k'; rw [hrk'] at hv; dsimp only at hv
      rw [backRule_rep S hk hu hfi hrk']; dsimp only
      obtain ⟨hl_mem, _, hl_key⟩ :=
        backSub_lt S le_rfl hak (by omega) hb_le (by omega) hcov_ak hlf_ak
      exact ⟨by rw [← hidx_self]; exact hidx_lt _ _ hl_mem hu_mem hl_key, hv.2.2.1⟩
    · rw [backRule_concat S hu hfi]; dsimp only
      obtain ⟨hl_mem, _, hl_key⟩ :=
        backSub_lt S le_rfl ham (by omega) hb_le (by omega) hcov_am hlf_am
      obtain ⟨hr_mem, _, hr_key⟩ :=
        backSub_lt S (Nat.le_of_lt ham) hmb le_rfl hb_le (by omega) hcov_mb hlf_mb
      exact ⟨by rw [← hidx_self]; exact hidx_lt _ _ hl_mem hu_mem hl_key,
        by rw [← hidx_self]; exact hidx_lt _ _ hr_mem hu_mem hr_key⟩

private theorem backRule_len [DecidableEq α] {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) :
    ∀ i : ℕ, (hi : i < (backOrderedNTs S).length) →
      ruleLenAux (backRule S) i = (ntExpected T F (backOrderedNTs S)[i]).length := by
  obtain ⟨_, hmem_trunc, _, _, _, _, _, hL_mem, _, _⟩ := backOrderedNTs_spec S
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    have hu_mem : (backOrderedNTs S)[i] ∈ backRawNTs S := (hL_mem _).mp (List.getElem_mem hi)
    have hac := backRule_acyclic S ⟨i, hi⟩
    cases hu : (backOrderedNTs S)[i] with
    | atom a =>
      have hr' := backRule_atom S (idx := ⟨i, hi⟩) hu
      rw [ruleLenAux_atomic hi hr', ntExpected_atom]; rfl
    | trunc k =>
      rw [hu] at hu_mem
      obtain ⟨hk, _, hC⟩ := (hmem_trunc k).mp hu_mem
      cases hr : S.ref ⟨k, hk⟩ with
      | typeA _ _ => rw [hr] at hC; simp at hC
      | typeB _ _ => rw [hr] at hC; simp at hC
      | typeC i' j' b =>
        have hr' := backRule_trunc S (idx := ⟨i, hi⟩) hk hu hr
        rw [ruleLenAux_trunc hi hr', ntExpected_trunc, slice_factorStarts_single S.isFac hk]; omega
    | internal a b =>
      rw [hu] at hu_mem
      obtain ⟨⟨_, hb_le⟩, hcases⟩ := backInternal_cases S hu_mem
      rcases hcases with
        ⟨k, hk, hfi, hak, hbk, hlen_k', ⟨r, hrk'⟩, hcov_ak, hlf_ak⟩ |
        ⟨m, hfi, ham, hmb, hcov_am, hlf_am, hcov_mb, hlf_mb⟩
      · have hv := S.ref_valid ⟨k, hk⟩ hlen_k'; rw [hrk'] at hv; dsimp only at hv
        have hr' := backRule_rep S (idx := ⟨i, hi⟩) hk hu hfi hrk'
        rw [hr'] at hac
        obtain ⟨hl_mem, hl_exp, _⟩ :=
          backSub_lt S le_rfl hak (by omega) hb_le (by omega) hcov_ak hlf_ak
        have hylt : (backOrderedNTs S).idxOf (resolveSpan S a k) < (backOrderedNTs S).length :=
          List.idxOf_lt_length_iff.mpr ((hL_mem _).mpr hl_mem)
        rw [ruleLenAux_rep hi hr' hac.1, ih _ hac.1 hylt, List.getElem_idxOf hylt, hl_exp,
          ntExpected_internal]
        have hlen_ab : (slice T (factorStarts F a) (factorStarts F b)).length =
            factorStarts F b - factorStarts F a :=
          length_slice (by rw [← factorStarts_eq_length S.isFac le_rfl]
                           exact factorStarts_le_of_le hb_le)
        have hlen_ak : (slice T (factorStarts F a) (factorStarts F k)).length =
            factorStarts F k - factorStarts F a :=
          length_slice (by rw [← factorStarts_eq_length S.isFac le_rfl]
                           exact factorStarts_le_of_le (by omega))
        have hlen_Fk : F[k].length = (r - 1) * (factorStarts F k - factorStarts F a) := by
          rw [hv.2.2.2, length_repeatStr, hlen_ak]
        have hfb : factorStarts F b = factorStarts F k + F[k].length := by
          rw [hbk, factorStarts_succ hk]
        have hfa_le : factorStarts F a ≤ factorStarts F k := factorStarts_le_of_le (by omega)
        rw [hlen_ab, hlen_ak, hfb, hlen_Fk]
        have hrm : r * (factorStarts F k - factorStarts F a) =
            (factorStarts F k - factorStarts F a) +
            (r - 1) * (factorStarts F k - factorStarts F a) := by
          have : r = 1 + (r - 1) := by omega
          conv_lhs => rw [this]; rw [Nat.add_mul, one_mul]
        omega
      · have hr' := backRule_concat S (idx := ⟨i, hi⟩) hu hfi
        rw [hr'] at hac
        obtain ⟨hl_mem, hl_exp, _⟩ :=
          backSub_lt S le_rfl ham (by omega) hb_le (by omega) hcov_am hlf_am
        obtain ⟨hr_mem, hr_exp, _⟩ :=
          backSub_lt S (Nat.le_of_lt ham) hmb le_rfl hb_le (by omega) hcov_mb hlf_mb
        have hylt : (backOrderedNTs S).idxOf (resolveSpan S a m) < (backOrderedNTs S).length :=
          List.idxOf_lt_length_iff.mpr ((hL_mem _).mpr hl_mem)
        have hzlt : (backOrderedNTs S).idxOf (resolveSpan S m b) < (backOrderedNTs S).length :=
          List.idxOf_lt_length_iff.mpr ((hL_mem _).mpr hr_mem)
        rw [ruleLenAux_concat hi hr' hac.1 hac.2, ih _ hac.1 hylt, ih _ hac.2 hzlt,
          List.getElem_idxOf hylt, List.getElem_idxOf hzlt, hl_exp, hr_exp, ntExpected_internal]
        have hfa_le : factorStarts F a ≤ factorStarts F m := factorStarts_le_of_le (by omega)
        have hfm_le : factorStarts F m ≤ factorStarts F b := factorStarts_le_of_le (by omega)
        have hfb_le : factorStarts F b ≤ T.length := by
          rw [← factorStarts_eq_length S.isFac le_rfl]; exact factorStarts_le_of_le hb_le
        rw [length_slice (le_trans hfm_le hfb_le), length_slice hfb_le, length_slice hfb_le]; omega

private theorem backRule_truncValid [DecidableEq α] {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) (idx : Fin (backOrderedNTs S).length) :
    match backRule S idx with
    | .trunc y b e => b < e ∧ e ≤ ruleLenAux (backRule S) y
    | _ => True := by
  obtain ⟨_, hroot_wf, hroot_nd, _, hroot_int_b, _, hroot_cov_int, _⟩ := backRootTree_spec S
  obtain ⟨_, hmem_trunc, hmem_int, _, _, _, _, hL_mem, _, _⟩ := backOrderedNTs_spec S
  have hu_mem : (backOrderedNTs S)[idx.1] ∈ backRawNTs S := (hL_mem _).mp (List.getElem_mem idx.2)
  cases hu : (backOrderedNTs S)[idx.1] with
  | atom a => rw [backRule_atom S hu]; trivial
  | internal a b =>
    rw [hu] at hu_mem
    have hab_mem := (hmem_int a b).mp hu_mem
    have hab_b := hroot_int_b (a, b) hab_mem
    rcases LTree.findInt_of_wf hroot_wf hroot_nd a b hab_mem with
      ⟨k, hfi, _, hbk, hI₃_ab, _, _⟩ | ⟨m, hfi, _, _, _, _, _, _⟩
    · obtain ⟨k', _, r, hrk', heq_b⟩ := (mem_backI₃_iff S a b).mp hI₃_ab
      have hk : k < F.length := by omega
      have hk_eq : k' = ⟨k, hk⟩ := Fin.ext (by dsimp only; omega)
      rw [hk_eq] at hrk'
      rw [backRule_rep S hk hu hfi hrk']; trivial
    · rw [backRule_concat S hu hfi]; trivial
  | trunc k =>
    rw [hu] at hu_mem
    obtain ⟨hk, hlen_gt, hC⟩ := (hmem_trunc k).mp hu_mem
    have hv := S.ref_valid ⟨k, hk⟩ hlen_gt
    cases hr : S.ref ⟨k, hk⟩ with
    | typeA _ _ => rw [hr] at hC; simp at hC
    | typeB _ _ => rw [hr] at hC; simp at hC
    | typeC i j b =>
      rw [backRule_trunc S hk hu hr]; dsimp only
      rw [hr] at hv; dsimp only at hv
      have hI_mem : (i, j + 1) ∈ backSAll S :=
        mem_backSAll_of_mem_backIIdx S ((mem_backIIdx_iff S i (j + 1)).mpr
          ((refLeafIntervals_iff _ _ _ _).mpr ⟨⟨k, hk⟩, hlen_gt, by rw [hr]; exact ⟨rfl, rfl⟩⟩))
      have hnotB_ij : j + 1 = i + 1 → ∀ hi' : i < F.length,
          ¬ (1 < F[i].length ∧ (S.ref ⟨i, hi'⟩).isTypeB = true) := by
        rintro hje hi' ⟨hleni, hBi⟩
        have hij : i = j := by omega
        subst hij
        exact S.typeB_not_mem_leaf (k := ⟨i, hi'⟩) hleni hBi
          ((refLeafIntervals_iff _ _ _ _).mpr ⟨⟨k, hk⟩, hlen_gt, by rw [hr]; exact ⟨rfl, rfl⟩⟩)
      obtain ⟨ht_mem, ht_exp, _, _⟩ := backResolve_spec S i (j + 1) (by omega) (by omega)
        (fun hgt => hroot_cov_int (i, j + 1) hI_mem (Nat.zero_le _) (by omega) hgt) hnotB_ij
      have hylt : (backOrderedNTs S).idxOf (resolveSpan S i (j + 1)) < (backOrderedNTs S).length :=
        List.idxOf_lt_length_iff.mpr ((hL_mem _).mpr ht_mem)
      rw [backRule_len S _ hylt, List.getElem_idxOf hylt, ht_exp]
      have hlen_ij : (slice T (factorStarts F i) (factorStarts F (j + 1))).length =
          factorStarts F (j + 1) - factorStarts F i :=
        length_slice (by rw [← factorStarts_eq_length S.isFac le_rfl]
                         exact factorStarts_le_of_le (by omega))
      rw [hlen_ij]; exact ⟨by omega, hv.2.2.2.1⟩

private def backICS [DecidableEq α] {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) : CollageSystem α :=
  { size := (backOrderedNTs S).length
    start := ⟨(backOrderedNTs S).idxOf (resolveSpan S 0 F.length), by
      have hfac := (isFactorization_iff T F).mp S.isFac
      have hh_pos : 0 < F.length := List.length_pos_iff.mpr hfac.2.1
      obtain ⟨_, _, _, _, _, _, hroot_cov_int, _⟩ := backRootTree_spec S
      obtain ⟨_, _, _, _, _, _, _, hL_mem, _, _⟩ := backOrderedNTs_spec S
      have hroot_notB : F.length = 0 + 1 → ∀ h0 : 0 < F.length,
          ¬ (1 < F[0].length ∧ (S.ref ⟨0, h0⟩).isTypeB = true) := by
        rintro _ h0 ⟨hlen0, hB0⟩
        have hv := S.ref_valid ⟨0, h0⟩ hlen0
        cases hr : S.ref ⟨0, h0⟩ with
        | typeB _ _ => rw [hr] at hv; omega
        | typeA _ _ => rw [hr] at hB0; simp at hB0
        | typeC _ _ _ => rw [hr] at hB0; simp at hB0
      have hmem := (backResolve_spec S 0 F.length hh_pos le_rfl
        (fun hgt => hroot_cov_int (0, F.length) (zero_len_mem_backSAll S) le_rfl le_rfl hgt)
        hroot_notB).1
      exact List.idxOf_lt_length_iff.mpr ((hL_mem _).mpr hmem)⟩
    rule := backRule S
    acyclic := backRule_acyclic S
    trunc_valid := backRule_truncValid S }

private theorem backICS_expand [DecidableEq α] {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) :
    ∀ i : ℕ, (hi : i < (backICS S).size) →
      (backICS S).expand ⟨i, hi⟩ = ntExpected T F (backOrderedNTs S)[i] := by
  obtain ⟨_, _, _, _, _, _, hroot_cov_int, _⟩ := backRootTree_spec S
  obtain ⟨_, hmem_trunc, _, _, _, _, _, hL_mem, _, _⟩ := backOrderedNTs_spec S
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    have hu_mem : (backOrderedNTs S)[i] ∈ backRawNTs S := (hL_mem _).mp (List.getElem_mem hi)
    have hac := (backICS S).acyclic ⟨i, hi⟩
    cases hu : (backOrderedNTs S)[i] with
    | atom a =>
      have hr' : (backICS S).rule ⟨i, hi⟩ = .atomic a := backRule_atom S (idx := ⟨i, hi⟩) hu
      rw [(backICS S).expand_atomic hr', ntExpected_atom]
    | trunc k =>
      rw [hu] at hu_mem
      obtain ⟨hk, hlen_gt, hC⟩ := (hmem_trunc k).mp hu_mem
      have hv := S.ref_valid ⟨k, hk⟩ hlen_gt
      cases hr : S.ref ⟨k, hk⟩ with
      | typeA _ _ => rw [hr] at hC; simp at hC
      | typeB _ _ => rw [hr] at hC; simp at hC
      | typeC i' j' b =>
        rw [hr] at hv; dsimp only at hv
        have hr' : (backICS S).rule ⟨i, hi⟩ =
            .trunc ((backOrderedNTs S).idxOf (resolveSpan S i' (j' + 1))) b (b + F[k].length) :=
          backRule_trunc S (idx := ⟨i, hi⟩) hk hu hr
        rw [hr'] at hac
        have hI_mem : (i', j' + 1) ∈ backSAll S :=
          mem_backSAll_of_mem_backIIdx S ((mem_backIIdx_iff S i' (j' + 1)).mpr
            ((refLeafIntervals_iff _ _ _ _).mpr ⟨⟨k, hk⟩, hlen_gt, by rw [hr]; exact ⟨rfl, rfl⟩⟩))
        have hnotB_ij : j' + 1 = i' + 1 → ∀ hi' : i' < F.length,
            ¬ (1 < F[i'].length ∧ (S.ref ⟨i', hi'⟩).isTypeB = true) := by
          rintro hje hi' ⟨hleni, hBi⟩
          have hij : i' = j' := by omega
          subst hij
          exact S.typeB_not_mem_leaf (k := ⟨i', hi'⟩) hleni hBi
            ((refLeafIntervals_iff _ _ _ _).mpr ⟨⟨k, hk⟩, hlen_gt, by rw [hr]; exact ⟨rfl, rfl⟩⟩)
        obtain ⟨ht_mem, ht_exp, _, _⟩ := backResolve_spec S i' (j' + 1) (by omega) (by omega)
          (fun hgt => hroot_cov_int (i', j' + 1) hI_mem (Nat.zero_le _) (by omega) hgt) hnotB_ij
        have hylt : (backOrderedNTs S).idxOf (resolveSpan S i' (j' + 1)) < (backICS S).size :=
          List.idxOf_lt_length_iff.mpr ((hL_mem _).mpr ht_mem)
        rw [(backICS S).expand_trunc hr', ih _ hac hylt, List.getElem_idxOf hylt, ht_exp,
          ntExpected_trunc, slice_factorStarts_single S.isFac hk]
        exact hv.2.2.2.2.symm
    | internal a b =>
      rw [hu] at hu_mem
      obtain ⟨⟨_, hb_le⟩, hcases⟩ := backInternal_cases S hu_mem
      rcases hcases with
        ⟨k, hk, hfi, hak, hbk, hlen_k', ⟨r, hrk'⟩, hcov_ak, hlf_ak⟩ |
        ⟨m, hfi, ham, hmb, hcov_am, hlf_am, hcov_mb, hlf_mb⟩
      · have hv := S.ref_valid ⟨k, hk⟩ hlen_k'; rw [hrk'] at hv; dsimp only at hv
        have hr' : (backICS S).rule ⟨i, hi⟩ =
            .rep ((backOrderedNTs S).idxOf (resolveSpan S a k)) r :=
          backRule_rep S (idx := ⟨i, hi⟩) hk hu hfi hrk'
        rw [hr'] at hac
        obtain ⟨hl_mem, hl_exp, _⟩ :=
          backSub_lt S le_rfl hak (by omega) hb_le (by omega) hcov_ak hlf_ak
        have hylt : (backOrderedNTs S).idxOf (resolveSpan S a k) < (backICS S).size :=
          List.idxOf_lt_length_iff.mpr ((hL_mem _).mpr hl_mem)
        rw [(backICS S).expand_rep hr', ih _ hac.1 hylt, List.getElem_idxOf hylt, hl_exp,
          ntExpected_internal]
        have hr1 : r = 1 + (r - 1) := by omega
        conv_lhs => rw [hr1]
        rw [repeatStr_add, repeatStr_one, ← hv.2.2.2, ← slice_factorStarts_single S.isFac hk,
          ← hbk]
        exact slice_append_slice (factorStarts_le_of_le (by omega))
          (factorStarts_le_of_le (by omega))
      · have hr' : (backICS S).rule ⟨i, hi⟩ =
            .concat ((backOrderedNTs S).idxOf (resolveSpan S a m))
              ((backOrderedNTs S).idxOf (resolveSpan S m b)) :=
          backRule_concat S (idx := ⟨i, hi⟩) hu hfi
        rw [hr'] at hac
        obtain ⟨hl_mem, hl_exp, _⟩ :=
          backSub_lt S le_rfl ham (by omega) hb_le (by omega) hcov_am hlf_am
        obtain ⟨hr_mem, hr_exp, _⟩ :=
          backSub_lt S (Nat.le_of_lt ham) hmb le_rfl hb_le (by omega) hcov_mb hlf_mb
        have hylt : (backOrderedNTs S).idxOf (resolveSpan S a m) < (backICS S).size :=
          List.idxOf_lt_length_iff.mpr ((hL_mem _).mpr hl_mem)
        have hzlt : (backOrderedNTs S).idxOf (resolveSpan S m b) < (backICS S).size :=
          List.idxOf_lt_length_iff.mpr ((hL_mem _).mpr hr_mem)
        rw [(backICS S).expand_concat hr', ih _ hac.1 hylt, ih _ hac.2 hzlt,
          List.getElem_idxOf hylt, List.getElem_idxOf hzlt, hl_exp, hr_exp, ntExpected_internal]
        exact slice_append_slice (factorStarts_le_of_le (by omega))
          (factorStarts_le_of_le (by omega))

private theorem backICS_isInternal [DecidableEq α] {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) : (backICS S).IsInternal := by
  obtain ⟨hroot_sp, hroot_wf, hroot_nd, _, _, hroot_lf_b, _, hroot_cov_lf⟩ := backRootTree_spec S
  obtain ⟨hmem_atom, hmem_trunc, hmem_int, _, _, _, hL_nd, hL_mem, _, _⟩ := backOrderedNTs_spec S
  have htree_reach : ∀ (t : LTree), t.WF (backI₃ S) → t.intSpans.Nodup →
      (∀ p ∈ t.intSpans,
        p ∈ (backRootTree S).intSpans ∧ (backRootTree S).findInt p.1 p.2 = t.findInt p.1 p.2) →
      (∀ k ∈ t.leafIndices, k ∈ (backRootTree S).leafIndices) →
      t.span.2 ≤ F.length →
      ∀ (hr_lt : (backOrderedNTs S).idxOf (resolveSpan S t.span.1 t.span.2) < (backICS S).size),
        (∀ p ∈ t.intSpans,
          ∀ hp_lt : (backOrderedNTs S).idxOf (.internal p.1 p.2) < (backICS S).size,
          Relation.ReflTransGen (backICS S).NonTruncChild
            ⟨(backOrderedNTs S).idxOf (resolveSpan S t.span.1 t.span.2), hr_lt⟩
            ⟨(backOrderedNTs S).idxOf (.internal p.1 p.2), hp_lt⟩) ∧
        (∀ k ∈ t.leafIndices,
          ∀ hk_lt : (backOrderedNTs S).idxOf (resolveSpan S k (k + 1)) < (backICS S).size,
          Relation.ReflTransGen (backICS S).NonTruncChild
            ⟨(backOrderedNTs S).idxOf (resolveSpan S t.span.1 t.span.2), hr_lt⟩
            ⟨(backOrderedNTs S).idxOf (resolveSpan S k (k + 1)), hk_lt⟩) := by
    intro t
    induction t with
    | leaf k₀ =>
      intro _ _ _ _ _ hr_lt
      refine ⟨fun _ hp _ => by simp at hp, fun k hk _ => ?_⟩
      simp only [LTree.leafIndices_leaf, List.mem_singleton] at hk; subst hk
      simp only [LTree.span_leaf]; exact .refl
    | rep a b l k₀ ihl =>
      intro hwf hnd hagree hlf hb hr_lt
      rcases hwf with ⟨hak, hbk, hI₃_ab, hspl, hwfl⟩
      have hnd' := hnd; simp only [LTree.intSpans_rep, List.nodup_cons] at hnd'
      have hab_root := (hagree (a, b) (by simp)).1
      have hfi_root : (backRootTree S).findInt a b = some (Sum.inl k₀) := by
        rw [(hagree (a, b) (by simp)).2]; simp
      have hab_idx_lt : (backOrderedNTs S).idxOf (.internal a b) < (backICS S).size :=
        List.idxOf_lt_length_iff.mpr ((hL_mem _).mpr ((hmem_int a b).mpr hab_root))
      obtain ⟨k', hlen_k', r, hrk', heq_b⟩ := (mem_backI₃_iff S a b).mp hI₃_ab
      have hk₀ : k₀ < F.length := by simp at hb; omega
      have hk_eq : k' = ⟨k₀, hk₀⟩ := Fin.ext (by dsimp only; omega)
      rw [hk_eq] at hlen_k' hrk'
      have hrule_ab : (backICS S).rule ⟨(backOrderedNTs S).idxOf (.internal a b), hab_idx_lt⟩ =
          .rep ((backOrderedNTs S).idxOf (resolveSpan S a k₀)) r :=
        backRule_rep S hk₀ (List.getElem_idxOf hab_idx_lt) hfi_root hrk'
      have hagree_l := agree_rep_left hnd hagree
      have hlf_l : ∀ k ∈ l.leafIndices, k ∈ (backRootTree S).leafIndices := fun k hk => hlf k hk
      have hl_mem : resolveSpan S l.span.1 l.span.2 ∈ backRawNTs S :=
        (backResolve_spec S l.span.1 l.span.2 (span_lt_of_wf hwfl) (by rw [hspl]; omega)
          (fun hgt => (hagree_l l.span (span_mem_int_of_gt hgt)).1)
          (fun h1 hu => (not_mem_backI₃_iff S ⟨l.span.1, hu⟩).mp
            (hroot_lf_b _ (hlf_l _ (span_mem_leaf_of_eq hwfl h1))).2.2)).1
      have hl_lt : (backOrderedNTs S).idxOf (resolveSpan S l.span.1 l.span.2) < (backICS S).size :=
        List.idxOf_lt_length_iff.mpr ((hL_mem _).mpr hl_mem)
      obtain ⟨ihl_int, ihl_lf⟩ := ihl hwfl hnd'.2 hagree_l hlf_l (by rw [hspl]; omega) hl_lt
      have hstep : (backICS S).NonTruncChild
          ⟨(backOrderedNTs S).idxOf (.internal a b), hab_idx_lt⟩
          ⟨(backOrderedNTs S).idxOf (resolveSpan S l.span.1 l.span.2), hl_lt⟩ := by
        rw [(backICS S).nonTruncChild_rep_iff hrule_ab]; simp [hspl]
      have hfin_eq : (⟨(backOrderedNTs S).idxOf (resolveSpan S (LTree.rep a b l k₀).span.1
          (LTree.rep a b l k₀).span.2), hr_lt⟩ : Fin (backICS S).size) =
          ⟨(backOrderedNTs S).idxOf (.internal a b), hab_idx_lt⟩ := by
        apply Fin.ext; simp only [LTree.span_rep]
        rw [resolveSpan_gt S (a := a) (b := b) (by omega)]
      rw [hfin_eq]
      refine ⟨fun p hp hp_lt => ?_, fun k hk hk_lt => .head hstep (ihl_lf k hk hk_lt)⟩
      simp only [LTree.intSpans_rep, List.mem_cons] at hp
      rcases hp with rfl | hpl
      · exact .refl
      · exact .head hstep (ihl_int p hpl hp_lt)
    | concat a b l r ihl ihr =>
      intro hwf hnd hagree hlf hb hr_lt
      rcases hwf with ⟨m, ham, hmb, hspl, hspr, hwfl, hwfr⟩
      have hnd' := hnd
      simp only [LTree.intSpans_concat, List.nodup_cons, List.mem_append, List.nodup_append] at hnd'
      obtain ⟨_, hndl, hndr, _⟩ := hnd'
      have hab_root := (hagree (a, b) (by simp)).1
      have hfi_root : (backRootTree S).findInt a b = some (Sum.inr m) := by
        rw [(hagree (a, b) (by simp)).2]; simp [hspl]
      have hab_idx_lt : (backOrderedNTs S).idxOf (.internal a b) < (backICS S).size :=
        List.idxOf_lt_length_iff.mpr ((hL_mem _).mpr ((hmem_int a b).mpr hab_root))
      have hrule_ab : (backICS S).rule ⟨(backOrderedNTs S).idxOf (.internal a b), hab_idx_lt⟩ =
          .concat ((backOrderedNTs S).idxOf (resolveSpan S a m))
            ((backOrderedNTs S).idxOf (resolveSpan S m b)) :=
        backRule_concat S (List.getElem_idxOf hab_idx_lt) hfi_root
      have hagree_l := agree_concat_left hwfl hnd hagree
      have hagree_r := agree_concat_right hwfl hnd hagree
      have hlf_l : ∀ k ∈ l.leafIndices, k ∈ (backRootTree S).leafIndices :=
        fun k hk => hlf k (List.mem_append_left _ hk)
      have hlf_r : ∀ k ∈ r.leafIndices, k ∈ (backRootTree S).leafIndices :=
        fun k hk => hlf k (List.mem_append_right _ hk)
      have hl_mem : resolveSpan S l.span.1 l.span.2 ∈ backRawNTs S :=
        (backResolve_spec S l.span.1 l.span.2 (span_lt_of_wf hwfl)
          (by rw [hspl]; simp at hb; omega)
          (fun hgt => (hagree_l l.span (span_mem_int_of_gt hgt)).1)
          (fun h1 hu => (not_mem_backI₃_iff S ⟨l.span.1, hu⟩).mp
            (hroot_lf_b _ (hlf_l _ (span_mem_leaf_of_eq hwfl h1))).2.2)).1
      have hr_mem : resolveSpan S r.span.1 r.span.2 ∈ backRawNTs S :=
        (backResolve_spec S r.span.1 r.span.2 (span_lt_of_wf hwfr)
          (by rw [hspr]; simp at hb; omega)
          (fun hgt => (hagree_r r.span (span_mem_int_of_gt hgt)).1)
          (fun h1 hu => (not_mem_backI₃_iff S ⟨r.span.1, hu⟩).mp
            (hroot_lf_b _ (hlf_r _ (span_mem_leaf_of_eq hwfr h1))).2.2)).1
      have hl_lt : (backOrderedNTs S).idxOf (resolveSpan S l.span.1 l.span.2) < (backICS S).size :=
        List.idxOf_lt_length_iff.mpr ((hL_mem _).mpr hl_mem)
      have hrr_lt : (backOrderedNTs S).idxOf (resolveSpan S r.span.1 r.span.2) < (backICS S).size :=
        List.idxOf_lt_length_iff.mpr ((hL_mem _).mpr hr_mem)
      obtain ⟨ihl_int, ihl_lf⟩ :=
        ihl hwfl hndl hagree_l hlf_l (by rw [hspl]; simp at hb; omega) hl_lt
      obtain ⟨ihr_int, ihr_lf⟩ :=
        ihr hwfr hndr hagree_r hlf_r (by rw [hspr]; simp at hb; omega) hrr_lt
      have hstep_l : (backICS S).NonTruncChild
          ⟨(backOrderedNTs S).idxOf (.internal a b), hab_idx_lt⟩
          ⟨(backOrderedNTs S).idxOf (resolveSpan S l.span.1 l.span.2), hl_lt⟩ := by
        rw [(backICS S).nonTruncChild_concat_iff hrule_ab]; left; simp [hspl]
      have hstep_r : (backICS S).NonTruncChild
          ⟨(backOrderedNTs S).idxOf (.internal a b), hab_idx_lt⟩
          ⟨(backOrderedNTs S).idxOf (resolveSpan S r.span.1 r.span.2), hrr_lt⟩ := by
        rw [(backICS S).nonTruncChild_concat_iff hrule_ab]; right; simp [hspr]
      have hfin_eq : (⟨(backOrderedNTs S).idxOf (resolveSpan S (LTree.concat a b l r).span.1
          (LTree.concat a b l r).span.2), hr_lt⟩ : Fin (backICS S).size) =
          ⟨(backOrderedNTs S).idxOf (.internal a b), hab_idx_lt⟩ := by
        apply Fin.ext; simp only [LTree.span_concat]
        rw [resolveSpan_gt S (a := a) (b := b) (by omega)]
      rw [hfin_eq]
      constructor
      · intro p hp hp_lt
        simp only [LTree.intSpans_concat, List.mem_cons, List.mem_append] at hp
        rcases hp with rfl | hpl | hpr
        · exact .refl
        · exact .head hstep_l (ihl_int p hpl hp_lt)
        · exact .head hstep_r (ihr_int p hpr hp_lt)
      · intro k hk hk_lt
        simp only [LTree.leafIndices_concat, List.mem_append] at hk
        rcases hk with hkl | hkr
        · exact .head hstep_l (ihl_lf k hkl hk_lt)
        · exact .head hstep_r (ihr_lf k hkr hk_lt)
  rw [CollageSystem.isInternal_iff]
  intro x
  have hu_mem : (backOrderedNTs S)[x.1] ∈ backRawNTs S := (hL_mem _).mp (List.getElem_mem x.2)
  have hidx_self : (backOrderedNTs S).idxOf (backOrderedNTs S)[x.1] = x.1 :=
    idxOf_getElem_nodup hL_nd x.1 x.2
  have hroot_lt' : (backOrderedNTs S).idxOf (resolveSpan S (backRootTree S).span.1
      (backRootTree S).span.2) < (backICS S).size := by
    rw [hroot_sp]; exact (backICS S).start.2
  obtain ⟨hreach_int, hreach_lf⟩ := htree_reach (backRootTree S) hroot_wf hroot_nd
    (fun p hp => ⟨hp, rfl⟩) (fun _ hk => hk) (by rw [hroot_sp]) hroot_lt'
  have hstart_eq : (backICS S).start =
      ⟨(backOrderedNTs S).idxOf (resolveSpan S (backRootTree S).span.1
        (backRootTree S).span.2), hroot_lt'⟩ := by
    apply Fin.ext; simp [backICS, hroot_sp]
  rw [hstart_eq]
  cases hu : (backOrderedNTs S)[x.1] with
  | internal a b =>
    rw [hu] at hu_mem hidx_self
    have hab : (a, b) ∈ (backRootTree S).intSpans := (hmem_int a b).mp hu_mem
    have hxlt : (backOrderedNTs S).idxOf (.internal a b) < (backICS S).size := by omega
    have hxeq : (⟨(backOrderedNTs S).idxOf (.internal a b), hxlt⟩ : Fin (backICS S).size) = x :=
      Fin.ext hidx_self
    rw [← hxeq]; exact hreach_int (a, b) hab hxlt
  | trunc k =>
    rw [hu] at hu_mem hidx_self
    obtain ⟨hk, hlen_gt, hC⟩ := (hmem_trunc k).mp hu_mem
    have hnotB : ∀ a', (a', k + 1) ∉ backI₃ S := (not_mem_backI₃_iff S ⟨k, hk⟩).mpr (by
      rintro ⟨_, hB⟩
      cases hr : S.ref ⟨k, hk⟩ <;> simp [hr] at hB hC)
    have hkl : k ∈ (backRootTree S).leafIndices := hroot_cov_lf k (Nat.zero_le _) hk hnotB
    have hres_k : resolveSpan S k (k + 1) = .trunc k := by
      cases hr : S.ref ⟨k, hk⟩ with
      | typeC _ _ _ => exact resolveSpan_trunc S hk (by omega) hr
      | typeA _ _ => rw [hr] at hC; simp at hC
      | typeB _ _ => rw [hr] at hC; simp at hC
    have hxlt : (backOrderedNTs S).idxOf (resolveSpan S k (k + 1)) < (backICS S).size := by
      rw [hres_k]; omega
    have hxeq : (⟨(backOrderedNTs S).idxOf (resolveSpan S k (k + 1)), hxlt⟩ :
        Fin (backICS S).size) = x := by
      apply Fin.ext; dsimp only; rw [hres_k, hidx_self]
    rw [← hxeq]; exact hreach_lf k hkl hxlt
  | atom c =>
    rw [hu] at hu_mem hidx_self
    obtain ⟨k, hFk⟩ := exists_len_one_factor_of_mem S ((hmem_atom c).mp hu_mem)
    have hlen1 : F[k.1].length = 1 := by rw [hFk]; rfl
    have hnotB : ∀ a', (a', k.1 + 1) ∉ backI₃ S :=
      (not_mem_backI₃_iff S k).mpr (by rintro ⟨hgt, _⟩; omega)
    have hkl : k.1 ∈ (backRootTree S).leafIndices := hroot_cov_lf k.1 (Nat.zero_le _) k.2 hnotB
    have hres_k : resolveSpan S k.1 (k.1 + 1) = .atom c := by
      rw [resolveSpan_atom S k.2 hlen1]; congr 1; simp [hFk]
    have hxlt : (backOrderedNTs S).idxOf (resolveSpan S k.1 (k.1 + 1)) < (backICS S).size := by
      rw [hres_k]; omega
    have hxeq : (⟨(backOrderedNTs S).idxOf (resolveSpan S k.1 (k.1 + 1)), hxlt⟩ :
        Fin (backICS S).size) = x := by
      apply Fin.ext; dsimp only; rw [hres_k, hidx_self]
    rw [← hxeq]; exact hreach_lf k.1 hkl hxlt

private def nodeInSub {α : Type*} (t : LTree) (u : NTId α) : Prop :=
  (∃ p ∈ t.intSpans, u = .internal p.1 p.2) ∨ (∃ k ∈ t.leafIndices, u = .trunc k)

private theorem backICS_prune_ltree [DecidableEq α] {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) :
    ∀ (t : LTree), t.WF (backI₃ S) → t.intSpans.Nodup →
      (∀ p ∈ t.intSpans,
        p ∈ (backRootTree S).intSpans ∧ (backRootTree S).findInt p.1 p.2 = t.findInt p.1 p.2) →
      (∀ k ∈ t.leafIndices, k ∈ (backRootTree S).leafIndices) →
      t.span.2 ≤ F.length →
      ∀ (seen : Finset ℕ),
        (∀ u ∈ backRawNTs S, (∀ c, u ≠ .atom c) → ¬ nodeInSub t u → ntEnd u ≤ t.span.2 →
          (backOrderedNTs S).idxOf u ∈ seen) →
        (∀ u ∈ backRawNTs S, nodeInSub t u → (backOrderedNTs S).idxOf u ∉ seen) →
        let res := ParseTree.pruneAux
          ((backICS S).bptFrom ((backOrderedNTs S).idxOf (resolveSpan S t.span.1 t.span.2))) seen
        res.1.leafStrings (backICS S) = (F.drop t.span.1).take (t.span.2 - t.span.1) ∧
        seen ⊆ res.2 ∧
        (∀ u ∈ backRawNTs S, nodeInSub t u → (backOrderedNTs S).idxOf u ∈ res.2) ∧
        (∀ x ∈ res.2, x ∈ seen ∨
          ∃ u ∈ backRawNTs S, (nodeInSub t u ∨ ∃ c, u = .atom c) ∧
            x = (backOrderedNTs S).idxOf u) := by
  have hfac := (isFactorization_iff T F).mp S.isFac
  obtain ⟨_, _, _, _, _, hroot_lf_b, hroot_cov_int, _⟩ := backRootTree_spec S
  obtain ⟨hmem_atom, hmem_trunc, hmem_int, _, _, _, _, hL_mem, hidx_inj, _⟩ :=
    backOrderedNTs_spec S
  intro t
  induction t with
  | leaf k =>
    intro _ _ _ hlf hb seen hpre hfresh
    have hk : k < F.length := by simp at hb; omega
    have hnotB : ¬ (1 < F[k].length ∧ (S.ref ⟨k, hk⟩).isTypeB = true) :=
      (not_mem_backI₃_iff S ⟨k, hk⟩).mp (hroot_lf_b k (hlf k (by simp))).2.2
    have hne : F[k] ≠ [] := hfac.2.2 _ (List.getElem_mem hk)
    have hpos : 0 < F[k].length := List.length_pos_iff.mpr hne
    simp only [LTree.span_leaf, Nat.add_sub_cancel_left]
    by_cases hlen1 : F[k].length = 1
    · have hres := resolveSpan_atom S hk hlen1
      have hFk_eq : F[k] = [F[k][0]'(by omega)] := eq_singleton_of_length_eq_one hlen1
      set c := F[k][0]'(by omega)
      have hc_mem : NTId.atom c ∈ backRawNTs S := (hmem_atom c).mpr (by
        rw [← hfac.1, List.mem_flatten]
        exact ⟨F[k], List.getElem_mem hk, List.getElem_mem (by omega)⟩)
      have hxlt : (backOrderedNTs S).idxOf (.atom c) < (backICS S).size :=
        List.idxOf_lt_length_iff.mpr ((hL_mem _).mpr hc_mem)
      have hrule_c : (backICS S).rule ⟨(backOrderedNTs S).idxOf (.atom c), hxlt⟩ = .atomic c :=
        backRule_atom S (List.getElem_idxOf hxlt)
      have hnot_trunc : NTId.trunc k ∉ backRawNTs S := by
        rw [hmem_trunc]; rintro ⟨_, hgt, _⟩; omega
      rw [hres, (backICS S).bptFrom_atomic hrule_c, ParseTree.pruneAux_unary]
      split_ifs with hmem_s
      · refine ⟨?_, Finset.Subset.refl _, ?_, fun x hx => Or.inl hx⟩
        · rw [ParseTree.leafStrings_leaf, ParseTree.leafExpand_nt hxlt, backICS_expand S _ hxlt,
            List.getElem_idxOf hxlt, ntExpected_atom, drop_take_one F hk, hFk_eq]
        · intro u hu hsub
          rcases hsub with ⟨_, hp, _⟩ | ⟨k', hk', rfl⟩
          · simp at hp
          · simp only [LTree.leafIndices_leaf, List.mem_singleton] at hk'
            rw [hk'] at hu; exact False.elim (hnot_trunc hu)
      · rw [ParseTree.pruneAux_leaf]
        refine ⟨?_, Finset.subset_insert _ _, ?_, ?_⟩
        · rw [ParseTree.leafStrings_unary, ParseTree.leafStrings_leaf,
            ParseTree.leafExpand_term, drop_take_one F hk, hFk_eq]
        · intro u hu hsub
          rcases hsub with ⟨_, hp, _⟩ | ⟨k', hk', rfl⟩
          · simp at hp
          · simp only [LTree.leafIndices_leaf, List.mem_singleton] at hk'
            rw [hk'] at hu; exact False.elim (hnot_trunc hu)
        · intro x hx
          simp only [Finset.mem_insert] at hx
          rcases hx with rfl | hxs
          · exact Or.inr ⟨.atom c, hc_mem, Or.inr ⟨c, rfl⟩, rfl⟩
          · exact Or.inl hxs
    · have hlen_gt : 1 < F[k].length := by omega
      have hv := S.ref_valid ⟨k, hk⟩ hlen_gt
      cases hr : S.ref ⟨k, hk⟩ with
      | typeB _ _ => exact False.elim (hnotB ⟨hlen_gt, by simp [hr]⟩)
      | typeC i j b =>
        rw [hr] at hv; dsimp only at hv
        have hres := resolveSpan_trunc S hk hlen1 hr
        have ht_mem : NTId.trunc k ∈ backRawNTs S :=
          (hmem_trunc k).mpr ⟨hk, hlen_gt, by simp [hr]⟩
        have hxlt : (backOrderedNTs S).idxOf (.trunc k) < (backICS S).size :=
          List.idxOf_lt_length_iff.mpr ((hL_mem _).mpr ht_mem)
        have hrule_k : (backICS S).rule ⟨(backOrderedNTs S).idxOf (.trunc k), hxlt⟩ =
            .trunc ((backOrderedNTs S).idxOf (resolveSpan S i (j + 1))) b (b + F[k].length) :=
          backRule_trunc S hk (List.getElem_idxOf hxlt) hr
        have hnot_s : (backOrderedNTs S).idxOf (.trunc k) ∉ seen :=
          hfresh (.trunc k) ht_mem (Or.inr ⟨k, by simp, rfl⟩)
        have hI_mem : (i, j + 1) ∈ backSAll S :=
          mem_backSAll_of_mem_backIIdx S ((mem_backIIdx_iff S i (j + 1)).mpr
            ((refLeafIntervals_iff _ _ _ _).mpr ⟨⟨k, hk⟩, hlen_gt, by rw [hr]; exact ⟨rfl, rfl⟩⟩))
        have hnotB_ij : j + 1 = i + 1 → ∀ hi' : i < F.length,
            ¬ (1 < F[i].length ∧ (S.ref ⟨i, hi'⟩).isTypeB = true) := by
          rintro hje hi' ⟨hleni, hBi⟩
          have hij : i = j := by omega
          subst hij
          exact S.typeB_not_mem_leaf (k := ⟨i, hi'⟩) hleni hBi
            ((refLeafIntervals_iff _ _ _ _).mpr ⟨⟨k, hk⟩, hlen_gt, by rw [hr]; exact ⟨rfl, rfl⟩⟩)
        obtain ⟨hy_mem, hy_exp, _, _⟩ := backResolve_spec S i (j + 1) (by omega) (by omega)
          (fun hgt => hroot_cov_int (i, j + 1) hI_mem (Nat.zero_le _) (by omega) hgt) hnotB_ij
        have hylt : (backOrderedNTs S).idxOf (resolveSpan S i (j + 1)) < (backICS S).size :=
          List.idxOf_lt_length_iff.mpr ((hL_mem _).mpr hy_mem)
        rw [hres, (backICS S).bptFrom_trunc hrule_k, ParseTree.pruneAux_unary]
        simp only [hnot_s, ↓reduceIte]
        rw [ParseTree.pruneAux_leaf]
        refine ⟨?_, Finset.subset_insert _ _, ?_, ?_⟩
        · rw [ParseTree.leafStrings_unary, ParseTree.leafStrings_leaf,
            ParseTree.leafExpand_truncLeaf hylt, backICS_expand S _ hylt,
            List.getElem_idxOf hylt, hy_exp, ← hv.2.2.2.2, drop_take_one F hk]
        · intro u _ hsub
          rcases hsub with ⟨_, hp, _⟩ | ⟨k', hk', rfl⟩
          · simp at hp
          · simp only [LTree.leafIndices_leaf, List.mem_singleton] at hk'
            rw [hk']; exact Finset.mem_insert_self _ _
        · intro x hx
          simp only [Finset.mem_insert] at hx
          rcases hx with rfl | hxs
          · exact Or.inr ⟨.trunc k, ht_mem,
              Or.inl (Or.inr ⟨k, by simp, rfl⟩), rfl⟩
          · exact Or.inl hxs
      | typeA i j =>
        obtain ⟨hu_mem, hu_exp, _, hA_spec⟩ := backResolve_spec S k (k + 1) (Nat.lt_succ_self _)
          (by omega) (fun _ => by omega) (fun _ _ => hnotB)
        obtain ⟨_, hnot_atom, hend_le⟩ := hA_spec rfl hk hlen_gt i j hr
        set u := resolveSpan S k (k + 1)
        have hnot_sub : ¬ nodeInSub (.leaf k) u := by
          rintro (⟨_, hp, _⟩ | ⟨k', hk', heq⟩)
          · simp at hp
          · simp only [LTree.leafIndices_leaf, List.mem_singleton] at hk'
            rw [heq, hk'] at hend_le; simp at hend_le
        have hu_in_seen : (backOrderedNTs S).idxOf u ∈ seen :=
          hpre u hu_mem hnot_atom hnot_sub (by simp; omega)
        have hxlt : (backOrderedNTs S).idxOf u < (backICS S).size :=
          List.idxOf_lt_length_iff.mpr ((hL_mem _).mpr hu_mem)
        have hprune_hit : ParseTree.pruneAux ((backICS S).bptFrom ((backOrderedNTs S).idxOf u))
            seen = (.leaf (.nt ((backOrderedNTs S).idxOf u)), seen) := by
          cases hru : (backICS S).rule ⟨(backOrderedNTs S).idxOf u, hxlt⟩ with
          | atomic _ =>
            rw [(backICS S).bptFrom_atomic hru, ParseTree.pruneAux_unary]; simp [hu_in_seen]
          | concat _ _ =>
            rw [(backICS S).bptFrom_concat hru, ParseTree.pruneAux_binary]; simp [hu_in_seen]
          | rep _ _ =>
            rw [(backICS S).bptFrom_rep hru, ParseTree.pruneAux_binary]; simp [hu_in_seen]
          | trunc _ _ _ =>
            rw [(backICS S).bptFrom_trunc hru, ParseTree.pruneAux_unary]; simp [hu_in_seen]
        have hnot_trunc : NTId.trunc k ∉ backRawNTs S := by
          rw [hmem_trunc]; rintro ⟨_, _, hC⟩; simp [hr] at hC
        rw [hprune_hit]
        refine ⟨?_, Finset.Subset.refl _, ?_, fun x hx => Or.inl hx⟩
        · rw [ParseTree.leafStrings_leaf, ParseTree.leafExpand_nt hxlt, backICS_expand S _ hxlt,
            List.getElem_idxOf hxlt, hu_exp, slice_factorStarts_single S.isFac hk,
            drop_take_one F hk]
        · intro v hv hsub
          rcases hsub with ⟨_, hp, _⟩ | ⟨k', hk', rfl⟩
          · simp at hp
          · simp only [LTree.leafIndices_leaf, List.mem_singleton] at hk'
            rw [hk'] at hv; exact False.elim (hnot_trunc hv)
  | rep a b l k ihl =>
    intro hwf hnd hagree hlf hb seen hpre hfresh
    rcases hwf with ⟨hak, hbk, hI₃_ab, hspl, hwfl⟩
    have hnd' := hnd; simp only [LTree.intSpans_rep, List.nodup_cons] at hnd'
    have hab_root := (hagree (a, b) (by simp)).1
    have hfi_root : (backRootTree S).findInt a b = some (Sum.inl k) := by
      rw [(hagree (a, b) (by simp)).2]; simp
    have hab_mem : NTId.internal a b ∈ backRawNTs S := (hmem_int a b).mpr hab_root
    have hab_idx_lt : (backOrderedNTs S).idxOf (.internal a b) < (backICS S).size :=
      List.idxOf_lt_length_iff.mpr ((hL_mem _).mpr hab_mem)
    obtain ⟨k', hlen_k', r, hrk', heq_b⟩ := (mem_backI₃_iff S a b).mp hI₃_ab
    have hk : k < F.length := by simp at hb; omega
    have hk_eq : k' = ⟨k, hk⟩ := Fin.ext (by dsimp only; omega)
    rw [hk_eq] at hlen_k' hrk'
    have hv := S.ref_valid ⟨k, hk⟩ hlen_k'; rw [hrk'] at hv; dsimp only at hv
    have hrule_ab : (backICS S).rule ⟨(backOrderedNTs S).idxOf (.internal a b), hab_idx_lt⟩ =
        .rep ((backOrderedNTs S).idxOf (resolveSpan S a k)) r :=
      backRule_rep S hk (List.getElem_idxOf hab_idx_lt) hfi_root hrk'
    have hnot_s : (backOrderedNTs S).idxOf (.internal a b) ∉ seen :=
      hfresh (.internal a b) hab_mem (Or.inl ⟨(a, b), by simp, rfl⟩)
    have hagree_l := agree_rep_left hnd hagree
    have hlf_l : ∀ k' ∈ l.leafIndices, k' ∈ (backRootTree S).leafIndices := fun k' hk' => hlf k' hk'
    have hpre_l : ∀ u ∈ backRawNTs S, (∀ c, u ≠ .atom c) → ¬ nodeInSub l u →
        ntEnd u ≤ l.span.2 →
        (backOrderedNTs S).idxOf u ∈ insert ((backOrderedNTs S).idxOf (.internal a b)) seen := by
      intro u hu hna hnsl hend
      by_cases heq : u = .internal a b
      · subst heq; exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem (hpre u hu hna ?_
          (by rw [hspl] at hend; simp; omega))
        rintro (⟨p, hp, rfl⟩ | ⟨k₁, hk₁, rfl⟩)
        · simp only [LTree.intSpans_rep, List.mem_cons] at hp
          rcases hp with rfl | hpl
          · exact heq rfl
          · exact hnsl (Or.inl ⟨p, hpl, rfl⟩)
        · exact hnsl (Or.inr ⟨k₁, hk₁, rfl⟩)
    have hfresh_l : ∀ u ∈ backRawNTs S, nodeInSub l u →
        (backOrderedNTs S).idxOf u ∉ insert ((backOrderedNTs S).idxOf (.internal a b)) seen := by
      intro u hu hsub_l hmem
      simp only [Finset.mem_insert] at hmem
      rcases hmem with heq | hxs
      · have huv := hidx_inj u _ hu hab_mem heq; subst huv
        rcases hsub_l with ⟨p, hp, hEq⟩ | ⟨_, _, hEq⟩
        · injection hEq with h1 h2
          exact hnd'.1 (by rwa [← Prod.eta p, ← h1, ← h2] at hp)
        · cases hEq
      · have hsub_t : nodeInSub (.rep a b l k) u := by
          rcases hsub_l with ⟨p, hp, rfl⟩ | ⟨k₁, hk₁, rfl⟩
          · exact Or.inl ⟨p, List.mem_cons_of_mem _ hp, rfl⟩
          · exact Or.inr ⟨k₁, hk₁, rfl⟩
        exact hfresh u hu hsub_t hxs
    have ihl' := ihl hwfl hnd'.2 hagree_l hlf_l (by rw [hspl]; omega)
      (insert ((backOrderedNTs S).idxOf (.internal a b)) seen) hpre_l hfresh_l
    simp only [hspl] at ihl'
    obtain ⟨hl_str, hl_sub, hl_cov, hl_new⟩ := ihl'
    obtain ⟨hyl_mem, hyl_exp, _⟩ := backResolve_spec S a k hak (by omega)
      (fun hgt => (hagree_l (a, k) (by
        rw [← hspl]; exact span_mem_int_of_gt (by rw [hspl]; exact hgt))).1)
      (fun h1 ha' => (not_mem_backI₃_iff S ⟨a, ha'⟩).mp (hroot_lf_b a (hlf_l a (by
        have := span_mem_leaf_of_eq hwfl (by rw [hspl]; exact h1); rwa [hspl] at this))).2.2)
    have hylt : (backOrderedNTs S).idxOf (resolveSpan S a k) < (backICS S).size :=
      List.idxOf_lt_length_iff.mpr ((hL_mem _).mpr hyl_mem)
    simp only [LTree.span_rep]
    rw [resolveSpan_gt S (a := a) (b := b) (by omega), (backICS S).bptFrom_rep hrule_ab,
      ParseTree.pruneAux_binary]
    simp only [hnot_s, ↓reduceIte]
    rw [ParseTree.pruneAux_leaf]
    refine ⟨?_, le_trans (Finset.subset_insert _ _) hl_sub, ?_, ?_⟩
    · rw [ParseTree.leafStrings_binary, hl_str, ParseTree.leafStrings_leaf,
        ParseTree.leafExpand_repSuffix hylt, backICS_expand S _ hylt, List.getElem_idxOf hylt,
        hyl_exp, ← hv.2.2.2, ← drop_take_one F hk, hbk]
      simpa using drop_take_append F (a := a) (m := k) (b := k + 1)
        (Nat.le_of_lt hak) (Nat.le_succ k)
    · intro u hu hsub
      rcases hsub with ⟨p, hp, rfl⟩ | ⟨k₁, hk₁, rfl⟩
      · simp only [LTree.intSpans_rep, List.mem_cons] at hp
        rcases hp with rfl | hpl
        · exact hl_sub (Finset.mem_insert_self _ _)
        · exact hl_cov _ hu (Or.inl ⟨p, hpl, rfl⟩)
      · exact hl_cov _ hu (Or.inr ⟨k₁, hk₁, rfl⟩)
    · intro x hx
      rcases hl_new x hx with h1 | ⟨u, hu, hcond, rfl⟩
      · simp only [Finset.mem_insert] at h1
        rcases h1 with rfl | hxs
        · exact Or.inr ⟨.internal a b, hab_mem,
            Or.inl (Or.inl ⟨(a, b), by simp, rfl⟩), rfl⟩
        · exact Or.inl hxs
      · refine Or.inr ⟨u, hu, ?_, rfl⟩
        rcases hcond with (⟨p, hp, rfl⟩ | ⟨k₁, hk₁, rfl⟩) | ⟨c, rfl⟩
        · exact Or.inl (Or.inl ⟨p, List.mem_cons_of_mem _ hp, rfl⟩)
        · exact Or.inl (Or.inr ⟨k₁, hk₁, rfl⟩)
        · exact Or.inr ⟨c, rfl⟩
  | concat a b l r ihl ihr =>
    intro hwf hnd hagree hlf hb seen hpre hfresh
    rcases hwf with ⟨m, ham, hmb, hspl, hspr, hwfl, hwfr⟩
    have hnd' := hnd
    simp only [LTree.intSpans_concat, List.nodup_cons, List.mem_append, List.nodup_append] at hnd'
    obtain ⟨hnot_ab, hndl, hndr, hdisj⟩ := hnd'
    have hab_root := (hagree (a, b) (by simp)).1
    have hfi_root : (backRootTree S).findInt a b = some (Sum.inr m) := by
      rw [(hagree (a, b) (by simp)).2]; simp [hspl]
    have hab_mem : NTId.internal a b ∈ backRawNTs S := (hmem_int a b).mpr hab_root
    have hab_idx_lt : (backOrderedNTs S).idxOf (.internal a b) < (backICS S).size :=
      List.idxOf_lt_length_iff.mpr ((hL_mem _).mpr hab_mem)
    have hrule_ab : (backICS S).rule ⟨(backOrderedNTs S).idxOf (.internal a b), hab_idx_lt⟩ =
        .concat ((backOrderedNTs S).idxOf (resolveSpan S a m))
          ((backOrderedNTs S).idxOf (resolveSpan S m b)) :=
      backRule_concat S (List.getElem_idxOf hab_idx_lt) hfi_root
    have hnot_s : (backOrderedNTs S).idxOf (.internal a b) ∉ seen :=
      hfresh (.internal a b) hab_mem (Or.inl ⟨(a, b), by simp, rfl⟩)
    have hagree_l := agree_concat_left hwfl hnd hagree
    have hagree_r := agree_concat_right hwfl hnd hagree
    have hlf_l : ∀ k' ∈ l.leafIndices, k' ∈ (backRootTree S).leafIndices :=
      fun k' hk' => hlf k' (List.mem_append_left _ hk')
    have hlf_r : ∀ k' ∈ r.leafIndices, k' ∈ (backRootTree S).leafIndices :=
      fun k' hk' => hlf k' (List.mem_append_right _ hk')
    have hpre_l : ∀ u ∈ backRawNTs S, (∀ c, u ≠ .atom c) → ¬ nodeInSub l u →
        ntEnd u ≤ l.span.2 →
        (backOrderedNTs S).idxOf u ∈ insert ((backOrderedNTs S).idxOf (.internal a b)) seen := by
      intro u hu hna hnsl hend
      rw [hspl] at hend
      by_cases heq : u = .internal a b
      · subst heq; exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem (hpre u hu hna ?_ (by simp; omega))
        rintro (⟨p, hp, rfl⟩ | ⟨k₁, hk₁, rfl⟩)
        · simp only [LTree.intSpans_concat, List.mem_cons, List.mem_append] at hp
          rcases hp with rfl | hpl | hpr
          · exact heq rfl
          · exact hnsl (Or.inl ⟨p, hpl, rfl⟩)
          · have hb_r := LTree.wf_intSpans_bounds hwfr p hpr
            rw [hspr] at hb_r; simp at hend; omega
        · simp only [LTree.leafIndices_concat, List.mem_append] at hk₁
          rcases hk₁ with hkl | hkr
          · exact hnsl (Or.inr ⟨k₁, hkl, rfl⟩)
          · have hb_r := LTree.wf_leafIndices_bounds hwfr k₁ hkr
            rw [hspr] at hb_r; simp at hend; omega
    have hfresh_l : ∀ u ∈ backRawNTs S, nodeInSub l u →
        (backOrderedNTs S).idxOf u ∉ insert ((backOrderedNTs S).idxOf (.internal a b)) seen := by
      intro u hu hsub_l hmem
      simp only [Finset.mem_insert] at hmem
      rcases hmem with heq | hxs
      · have huv := hidx_inj u _ hu hab_mem heq; subst huv
        rcases hsub_l with ⟨p, hp, hEq⟩ | ⟨_, _, hEq⟩
        · injection hEq with h1 h2
          exact hnot_ab (Or.inl (by rwa [← Prod.eta p, ← h1, ← h2] at hp))
        · cases hEq
      · have hsub_t : nodeInSub (.concat a b l r) u := by
          rcases hsub_l with ⟨p, hp, rfl⟩ | ⟨k₁, hk₁, rfl⟩
          · exact Or.inl ⟨p, List.mem_cons_of_mem _ (List.mem_append_left _ hp), rfl⟩
          · exact Or.inr ⟨k₁, List.mem_append_left _ hk₁, rfl⟩
        exact hfresh u hu hsub_t hxs
    have ihl' := ihl hwfl hndl hagree_l hlf_l (by rw [hspl]; simp at hb; omega)
      (insert ((backOrderedNTs S).idxOf (.internal a b)) seen) hpre_l hfresh_l
    simp only [hspl] at ihl'
    obtain ⟨hl_str, hl_sub, hl_cov, hl_new⟩ := ihl'
    set res₁ := ParseTree.pruneAux
      ((backICS S).bptFrom ((backOrderedNTs S).idxOf (resolveSpan S a m)))
      (insert ((backOrderedNTs S).idxOf (.internal a b)) seen)
    have hpre_r : ∀ u ∈ backRawNTs S, (∀ c, u ≠ .atom c) → ¬ nodeInSub r u →
        ntEnd u ≤ r.span.2 → (backOrderedNTs S).idxOf u ∈ res₁.2 := by
      intro u hu hna hnsr hend
      rw [hspr] at hend
      by_cases heq : u = .internal a b
      · subst heq; exact hl_sub (Finset.mem_insert_self _ _)
      · by_cases hsl : nodeInSub l u
        · exact hl_cov u hu hsl
        · refine hl_sub (Finset.mem_insert_of_mem
            (hpre u hu hna ?_ (by simp only [LTree.span_concat]; exact hend)))
          rintro (⟨p, hp, rfl⟩ | ⟨k₁, hk₁, rfl⟩)
          · simp only [LTree.intSpans_concat, List.mem_cons, List.mem_append] at hp
            rcases hp with rfl | hpl | hpr
            · exact heq rfl
            · exact hsl (Or.inl ⟨p, hpl, rfl⟩)
            · exact hnsr (Or.inl ⟨p, hpr, rfl⟩)
          · simp only [LTree.leafIndices_concat, List.mem_append] at hk₁
            rcases hk₁ with hkl | hkr
            · exact hsl (Or.inr ⟨k₁, hkl, rfl⟩)
            · exact hnsr (Or.inr ⟨k₁, hkr, rfl⟩)
    have hfresh_r : ∀ u ∈ backRawNTs S, nodeInSub r u → (backOrderedNTs S).idxOf u ∉ res₁.2 := by
      intro u hu hsub_r hmem
      rcases hl_new _ hmem with h1 | ⟨v, hv, hcond, heq⟩
      · simp only [Finset.mem_insert] at h1
        rcases h1 with heq | hxs
        · have huv := hidx_inj u _ hu hab_mem heq; subst huv
          rcases hsub_r with ⟨p, hp, hEq⟩ | ⟨_, _, hEq⟩
          · injection hEq with h1 h2
            exact hnot_ab (Or.inr (by rwa [← Prod.eta p, ← h1, ← h2] at hp))
          · cases hEq
        · have hsub_t : nodeInSub (.concat a b l r) u := by
            rcases hsub_r with ⟨p, hp, rfl⟩ | ⟨k₁, hk₁, rfl⟩
            · exact Or.inl ⟨p, List.mem_cons_of_mem _ (List.mem_append_right _ hp), rfl⟩
            · exact Or.inr ⟨k₁, List.mem_append_right _ hk₁, rfl⟩
          exact hfresh u hu hsub_t hxs
      · have huv := hidx_inj u v hu hv heq; subst huv
        rcases hcond with hsub_l | ⟨c, rfl⟩
        · rcases hsub_r with ⟨p, hpr, rfl⟩ | ⟨k₁, hkr, rfl⟩
          · rcases hsub_l with ⟨q, hql, hEq⟩ | ⟨_, _, hEq⟩
            · injection hEq with h1 h2
              exact hdisj q hql p hpr (Prod.ext h1.symm h2.symm)
            · cases hEq
          · rcases hsub_l with ⟨_, _, hEq⟩ | ⟨k₂, hkl, hEq⟩
            · cases hEq
            · injection hEq with h1; subst h1
              have b1 := LTree.wf_leafIndices_bounds hwfl k₁ hkl; rw [hspl] at b1
              have b2 := LTree.wf_leafIndices_bounds hwfr k₁ hkr; rw [hspr] at b2
              omega
        · rcases hsub_r with ⟨_, _, hEq⟩ | ⟨_, _, hEq⟩ <;> cases hEq
    have ihr' := ihr hwfr hndr hagree_r hlf_r
      (by rw [hspr]; simp only [LTree.span_concat] at hb; exact hb)
      res₁.2 hpre_r hfresh_r
    simp only [hspr] at ihr'
    obtain ⟨hr_str, hr_sub, hr_cov, hr_new⟩ := ihr'
    simp only [LTree.span_concat]
    rw [resolveSpan_gt S (a := a) (b := b) (by omega), (backICS S).bptFrom_concat hrule_ab,
      ParseTree.pruneAux_binary]
    simp only [hnot_s, ↓reduceIte]
    refine ⟨?_, le_trans (le_trans (Finset.subset_insert _ _) hl_sub) hr_sub, ?_, ?_⟩
    · rw [ParseTree.leafStrings_binary]
      change res₁.1.leafStrings (backICS S) ++
        (ParseTree.pruneAux ((backICS S).bptFrom ((backOrderedNTs S).idxOf (resolveSpan S m b)))
          res₁.2).1.leafStrings (backICS S) = (F.drop a).take (b - a)
      rw [hl_str, hr_str]
      exact drop_take_append F (a := a) (m := m) (b := b) (by omega) (by omega)
    · intro u hu hsub
      rcases hsub with ⟨p, hp, rfl⟩ | ⟨k₁, hk₁, rfl⟩
      · simp only [LTree.intSpans_concat, List.mem_cons, List.mem_append] at hp
        rcases hp with rfl | hpl | hpr
        · exact hr_sub (hl_sub (Finset.mem_insert_self _ _))
        · exact hr_sub (hl_cov _ hu (Or.inl ⟨p, hpl, rfl⟩))
        · exact hr_cov _ hu (Or.inl ⟨p, hpr, rfl⟩)
      · simp only [LTree.leafIndices_concat, List.mem_append] at hk₁
        rcases hk₁ with hkl | hkr
        · exact hr_sub (hl_cov _ hu (Or.inr ⟨k₁, hkl, rfl⟩))
        · exact hr_cov _ hu (Or.inr ⟨k₁, hkr, rfl⟩)
    · intro x hx
      rcases hr_new x hx with h1 | ⟨u, hu, hcond, rfl⟩
      · rcases hl_new x h1 with h2 | ⟨u, hu, hcond, rfl⟩
        · simp only [Finset.mem_insert] at h2
          rcases h2 with rfl | hxs
          · exact Or.inr ⟨.internal a b, hab_mem,
              Or.inl (Or.inl ⟨(a, b), by simp, rfl⟩), rfl⟩
          · exact Or.inl hxs
        · refine Or.inr ⟨u, hu, ?_, rfl⟩
          rcases hcond with (⟨p, hp, rfl⟩ | ⟨k₁, hk₁, rfl⟩) | ⟨c, rfl⟩
          · exact Or.inl (Or.inl ⟨p, List.mem_cons_of_mem _ (List.mem_append_left _ hp), rfl⟩)
          · exact Or.inl (Or.inr ⟨k₁, List.mem_append_left _ hk₁, rfl⟩)
          · exact Or.inr ⟨c, rfl⟩
      · refine Or.inr ⟨u, hu, ?_, rfl⟩
        rcases hcond with (⟨p, hp, rfl⟩ | ⟨k₁, hk₁, rfl⟩) | ⟨c, rfl⟩
        · exact Or.inl (Or.inl ⟨p, List.mem_cons_of_mem _ (List.mem_append_right _ hp), rfl⟩)
        · exact Or.inl (Or.inr ⟨k₁, List.mem_append_right _ hk₁, rfl⟩)
        · exact Or.inr ⟨c, rfl⟩

private theorem backICS_factorization [DecidableEq α] {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) : (backICS S).icsFactorization = F := by
  obtain ⟨hroot_sp, hroot_wf, hroot_nd, _, _, _, _, hroot_cov_lf⟩ := backRootTree_spec S
  obtain ⟨_, hmem_trunc, hmem_int, _⟩ := backOrderedNTs_spec S
  have hpre0 : ∀ u ∈ backRawNTs S, (∀ c, u ≠ .atom c) → ¬ nodeInSub (backRootTree S) u →
      ntEnd u ≤ (backRootTree S).span.2 → (backOrderedNTs S).idxOf u ∈ (∅ : Finset ℕ) := by
    intro u hu hna hns _
    cases u with
    | atom c => exact False.elim (hna c rfl)
    | internal a b => exact False.elim (hns (Or.inl ⟨(a, b), (hmem_int a b).mp hu, rfl⟩))
    | trunc k =>
      obtain ⟨hk, _, hC⟩ := (hmem_trunc k).mp hu
      have hnotB : ∀ a', (a', k + 1) ∉ backI₃ S := (not_mem_backI₃_iff S ⟨k, hk⟩).mpr (by
        rintro ⟨_, hB⟩
        cases hr : S.ref ⟨k, hk⟩ <;> simp [hr] at hB hC)
      exact False.elim (hns (Or.inr ⟨k, hroot_cov_lf k (Nat.zero_le _) hk hnotB, rfl⟩))
  have hres0 := (backICS_prune_ltree S (backRootTree S) hroot_wf hroot_nd (fun p hp => ⟨hp, rfl⟩)
    (fun _ hk => hk) (by rw [hroot_sp]) ∅ hpre0 (fun _ _ _ => Finset.notMem_empty _)).1
  rw [hroot_sp] at hres0
  rw [(backICS S).icsFactorization_eq_leafStrings, (backICS S).grammarTree_eq_pruneAux]
  change (ParseTree.pruneAux ((backICS S).bptFrom ((backOrderedNTs S).idxOf
    (resolveSpan S 0 F.length))) ∅).1.leafStrings (backICS S) = F
  rw [hres0]; simp

/-- Direction `⇐` of Lemma 4 (`main.tex:419-443`): every valid reference structure `S` on a
factorization `F` of `T` yields an internal collage system `G` deriving `T` with
`G.icsFactorization = F`, `G.numTrunc = S.numTypeC`, `G.numAtomic = T.toFinset.card`, and
exact size `G.size = F.length + S.numTypeC + T.toFinset.card - 1`. -/
theorem ics_of_validRefStructure [DecidableEq α] {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) :
    ∃ G : CollageSystem α,
      G.Derives T ∧ G.IsInternal ∧ G.icsFactorization = F ∧
      G.numTrunc = S.numTypeC ∧ G.numAtomic = T.toFinset.card ∧
      G.size = F.length + S.numTypeC + T.toFinset.card - 1 := by
  have hfac := (isFactorization_iff T F).mp S.isFac
  have hh_pos : 0 < F.length := List.length_pos_iff.mpr hfac.2.1
  obtain ⟨_, hroot_wf, hroot_nd, _, hroot_int_b, _, hroot_cov_int, _⟩ := backRootTree_spec S
  obtain ⟨hmem_atom, hmem_trunc, hmem_int, ha_len, ht_len, hL_len, hL_nd, hL_mem, _, _⟩ :=
    backOrderedNTs_spec S
  refine ⟨backICS S, ?_, backICS_isInternal S, backICS_factorization S, ?_, ?_, hL_len⟩
  · rw [CollageSystem.derives_iff]
    have hroot_notB : F.length = 0 + 1 → ∀ h0 : 0 < F.length,
        ¬ (1 < F[0].length ∧ (S.ref ⟨0, h0⟩).isTypeB = true) := by
      rintro _ h0 ⟨hlen0, hB0⟩
      have hv := S.ref_valid ⟨0, h0⟩ hlen0
      cases hr : S.ref ⟨0, h0⟩ with
      | typeB _ _ => rw [hr] at hv; omega
      | typeA _ _ => rw [hr] at hB0; simp at hB0
      | typeC _ _ _ => rw [hr] at hB0; simp at hB0
    have hroot_exp := (backResolve_spec S 0 F.length hh_pos le_rfl
      (fun hgt => hroot_cov_int (0, F.length) (zero_len_mem_backSAll S) le_rfl le_rfl hgt)
      hroot_notB).2.1
    have hget : (backOrderedNTs S)[(backICS S).start.1]'(backICS S).start.2 =
        resolveSpan S 0 F.length := by
      exact List.getElem_idxOf (backICS S).start.2
    rw [backICS_expand S _ (backICS S).start.2, hget, hroot_exp,
      factorStarts_zero, factorStarts_eq_length S.isFac le_rfl, slice_zero_length]
  · rw [(backICS S).numTrunc_eq_card, ← ht_len,
      ← List.toFinset_card_of_nodup (backTruncNTs_nodup S)]
    refine Finset.card_bij (fun (x : Fin (backICS S).size) _ => (backOrderedNTs S)[x.1]) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hu_mem : (backOrderedNTs S)[x.1] ∈ backRawNTs S := (hL_mem _).mp (List.getElem_mem x.2)
      cases hu : (backOrderedNTs S)[x.1] with
      | atom a =>
        have hr' : (backICS S).rule x = .atomic a := backRule_atom S hu
        rw [hr'] at hx; simp at hx
      | internal a b =>
        rw [hu] at hu_mem
        have hab_mem := (hmem_int a b).mp hu_mem
        have hab_b := hroot_int_b (a, b) hab_mem
        rcases LTree.findInt_of_wf hroot_wf hroot_nd a b hab_mem with
          ⟨k, hfi, _, hbk, hI₃_ab, _, _⟩ | ⟨m, hfi, _, _, _, _, _, _⟩
        · obtain ⟨k', _, r, hrk', heq_b⟩ := (mem_backI₃_iff S a b).mp hI₃_ab
          have hk : k < F.length := by omega
          have hk_eq : k' = ⟨k, hk⟩ := Fin.ext (by dsimp only; omega)
          rw [hk_eq] at hrk'
          have hr' : (backICS S).rule x = .rep ((backOrderedNTs S).idxOf (resolveSpan S a k)) r :=
            backRule_rep S hk hu hfi hrk'
          rw [hr'] at hx; simp at hx
        · have hr' : (backICS S).rule x =
              .concat ((backOrderedNTs S).idxOf (resolveSpan S a m))
                ((backOrderedNTs S).idxOf (resolveSpan S m b)) :=
            backRule_concat S hu hfi
          rw [hr'] at hx; simp at hx
      | trunc k =>
        rw [hu] at hu_mem
        obtain ⟨hk, hlen_gt, hC⟩ := (hmem_trunc k).mp hu_mem
        rw [List.mem_toFinset, mem_backTruncNTs_iff]
        exact ⟨k, hk, hlen_gt, hC, rfl⟩
    · intro x _ y _ heq
      exact Fin.ext ((hL_nd.getElem_inj_iff (hi := x.2) (hj := y.2)).mp heq)
    · intro u hu
      rw [List.mem_toFinset, mem_backTruncNTs_iff] at hu
      obtain ⟨k, hk, hlen_gt, hC, rfl⟩ := hu
      have htm : NTId.trunc k ∈ backRawNTs S := (hmem_trunc k).mpr ⟨hk, hlen_gt, hC⟩
      have hxlt : (backOrderedNTs S).idxOf (.trunc k) < (backICS S).size :=
        List.idxOf_lt_length_iff.mpr ((hL_mem _).mpr htm)
      refine ⟨⟨(backOrderedNTs S).idxOf (.trunc k), hxlt⟩, ?_, List.getElem_idxOf hxlt⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      cases hr : S.ref ⟨k, hk⟩ with
      | typeC i j b =>
        have hr' : (backICS S).rule ⟨(backOrderedNTs S).idxOf (.trunc k), hxlt⟩ =
            .trunc ((backOrderedNTs S).idxOf (resolveSpan S i (j + 1))) b (b + F[k].length) :=
          backRule_trunc S hk (List.getElem_idxOf hxlt) hr
        rw [hr']; rfl
      | typeA _ _ => rw [hr] at hC; simp at hC
      | typeB _ _ => rw [hr] at hC; simp at hC
  · rw [(backICS S).numAtomic_eq_card, ← ha_len,
      ← List.toFinset_card_of_nodup (backAtomNTs_nodup T)]
    refine Finset.card_bij (fun (x : Fin (backICS S).size) _ => (backOrderedNTs S)[x.1]) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hu_mem : (backOrderedNTs S)[x.1] ∈ backRawNTs S := (hL_mem _).mp (List.getElem_mem x.2)
      cases hu : (backOrderedNTs S)[x.1] with
      | atom c =>
        rw [hu] at hu_mem
        rw [List.mem_toFinset, mem_backAtomNTs_iff]
        exact ⟨c, (hmem_atom c).mp hu_mem, rfl⟩
      | trunc k =>
        rw [hu] at hu_mem
        obtain ⟨hk, _, hC⟩ := (hmem_trunc k).mp hu_mem
        cases hr : S.ref ⟨k, hk⟩ with
        | typeC i j b =>
          have hr' : (backICS S).rule x =
              .trunc ((backOrderedNTs S).idxOf (resolveSpan S i (j + 1))) b (b + F[k].length) :=
            backRule_trunc S hk hu hr
          rw [hr'] at hx; simp at hx
        | typeA _ _ => rw [hr] at hC; simp at hC
        | typeB _ _ => rw [hr] at hC; simp at hC
      | internal a b =>
        rw [hu] at hu_mem
        have hab_mem := (hmem_int a b).mp hu_mem
        have hab_b := hroot_int_b (a, b) hab_mem
        rcases LTree.findInt_of_wf hroot_wf hroot_nd a b hab_mem with
          ⟨k, hfi, _, hbk, hI₃_ab, _, _⟩ | ⟨m, hfi, _, _, _, _, _, _⟩
        · obtain ⟨k', _, r, hrk', heq_b⟩ := (mem_backI₃_iff S a b).mp hI₃_ab
          have hk : k < F.length := by omega
          have hk_eq : k' = ⟨k, hk⟩ := Fin.ext (by dsimp only; omega)
          rw [hk_eq] at hrk'
          have hr' : (backICS S).rule x = .rep ((backOrderedNTs S).idxOf (resolveSpan S a k)) r :=
            backRule_rep S hk hu hfi hrk'
          rw [hr'] at hx; simp at hx
        · have hr' : (backICS S).rule x =
              .concat ((backOrderedNTs S).idxOf (resolveSpan S a m))
                ((backOrderedNTs S).idxOf (resolveSpan S m b)) :=
            backRule_concat S hu hfi
          rw [hr'] at hx; simp at hx
    · intro x _ y _ heq
      exact Fin.ext ((hL_nd.getElem_inj_iff (hi := x.2) (hj := y.2)).mp heq)
    · intro u hu
      rw [List.mem_toFinset, mem_backAtomNTs_iff] at hu
      obtain ⟨c, hc, rfl⟩ := hu
      have ham : NTId.atom c ∈ backRawNTs S := (hmem_atom c).mpr hc
      have hxlt : (backOrderedNTs S).idxOf (.atom c) < (backICS S).size :=
        List.idxOf_lt_length_iff.mpr ((hL_mem _).mpr ham)
      refine ⟨⟨(backOrderedNTs S).idxOf (.atom c), hxlt⟩, ?_, List.getElem_idxOf hxlt⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hr' : (backICS S).rule ⟨(backOrderedNTs S).idxOf (.atom c), hxlt⟩ = .atomic c :=
        backRule_atom S (List.getElem_idxOf hxlt)
      rw [hr']; rfl

end BackwardDirection

end Papers.arxiv_2509_11602
