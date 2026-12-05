module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryota Inagaki, Tanya Khovanova, Austin Luo,
   "Permutation-based Strategies for Labeled Chip-Firing on $k$-ary Trees", arXiv:2503.09577,
   https://arxiv.org/abs/2503.09577, DOI: https://doi.org/10.46298/dmtcs.16108. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09577.Defs
public import PaperLib.Combinatorics.PermutationPattern.Defs
public import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Permutation-Based Labeled Chip-Firing Strategies and Lexicographic Order

Formalization of Sections 1–3 of `Inagaki_Khovanova_Luo_dmtcs-episciences.tex`
(`arXiv:2503.09577`):

1. **Unlabeled $k$-ary tree stabilization (`thm:GlobalConfluence`, `fig:exampleunlabel`)**:
   confluence specialization to `kAryTreeDigraph k`, canonical sequence `unlabeledLayerFiringSeq`,
   exact vertex firing counts and length, and Example 1.
2. **Labeled examples (`fig:confluencebreak`, `fig:directedex`)**: confluence-breaking sequences
   reaching `(0, 2, 1, 3)` vs `(0, 1, 2, 3)` and the 4-move commutativity example.
3. **Permutation strategies (`def:maindef`, `ex:F132`, `prop:GeneralUnbundlingOperation`)**:
   legality of `permStrategy k n w`, prefix and leaf/non-leaf invariants, stability for `2 ≤ k`,
   and Example 3 (`F_{132}` on `k = 2, n = 3`).
4. **Final positions, lexicographic order, injectivity, and pattern containment (`sec:bundling`,
   `thm:LexicoGraphicOrder`)**: multinomial orbit count, second-vertex label, `B`-bijection
   examples, `lex_stablePerm_lt_iff`, `stablePerm_injective`, and `patternPerm_le_stablePerm`.

## Main declarations

- `kAryTree_count_eq_of_isStable`, `kAryTree_length_eq_of_isStable`,
  `kAryTree_unlabeledFireSeq_eq_of_isStable`, `unlabeledLayerMoves`, `unlabeledLayerFiringSeq`,
  `unlabeledLayerFiringSeq_isLegal`, `unlabeledLayerFiringSeq_run`, `kAryTree_stabilizing_eq`,
  `example1_unlabeled_binary_four`
- `ex2SeqA`, `ex2SeqB`, `example2_confluence_break`, `example4_directed_four_chips`
- `runLabeledSeq_permStrategy_prefix`, `permStrategy_isLegal`, `runLabeledSeq_permStrategy_leaf`,
  `runLabeledSeq_permStrategy_nonleaf`, `isStableLabeled_runLabeledSeq_permStrategy`, `w132`,
  `example3_F132`
- `card_image_stablePerm_symm`, `val_stablePerm_secondVertex`, `example_revComplementPerm`,
  `lex_stablePerm_lt_iff`, `example_lex_order_binary_four`, `stablePerm_injective`,
  `stablePerm_ne_iff`, `patternPerm_le_stablePerm`

## Source correspondence

- `Inagaki_Khovanova_Luo_dmtcs-episciences.tex`
  (`arXiv:2503.09577`): `\label{thm:GlobalConfluence}`, `\label{fig:exampleunlabel}` (Section 1);
  `\label{fig:confluencebreak}`, `\label{fig:directedex}` (Section 2); `\label{def:maindef}`,
  `\label{thm:LexicoGraphicOrder}` (Sections 2–3).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_09577

section SharedHelpers

private lemma list_ofFn_msbDigit_inj {k m : ℕ} :
    Function.Injective (fun idx : Fin (k ^ m) ↦ List.ofFn (msbDigit k m idx)) := by
  intro i j h; apply msbDigit_injective k m; funext p
  have hp : ∀ {l₁ l₂ : List (Fin k)} (hl₁ : p.val < l₁.length) (hl₂ : p.val < l₂.length),
      l₁ = l₂ → l₁[p.val] = l₂[p.val] := by rintro l₁ _ _ _ rfl; rfl
  have heq := hp (l₁ := List.ofFn (msbDigit k m i)) (l₂ := List.ofFn (msbDigit k m j))
    (by simp) (by simp) h
  rwa [List.getElem_ofFn, List.getElem_ofFn] at heq

private lemma exists_idx_of_length_eq {k m : ℕ} {v : List (Fin k)} (hv : v.length = m) :
    ∃ idx : Fin (k ^ m), v = List.ofFn (msbDigit k m idx) :=
  ⟨msbDigitEquiv k m (fun p ↦ v[p.val]'(by omega)),
    List.ext_getElem (by simp [hv]) fun i hi _ ↦ by simp [msbDigit_msbDigitEquiv]⟩

private lemma exists_parent_child_of_length_succ {k m : ℕ} {w : List (Fin k)}
    (hw : w.length = m + 1) :
    ∃ (idx : Fin (k ^ m)) (a : Fin k), w = List.ofFn (msbDigit k m idx) ++ [a] := by
  have hne : w ≠ [] := fun h ↦ by simp [h] at hw
  have hdl : w.dropLast.length = m := by simp [hw]
  obtain ⟨idx, hidx⟩ := exists_idx_of_length_eq hdl
  exact ⟨idx, w.getLast hne, hidx ▸ (List.dropLast_append_getLast hne).symm⟩

private lemma list_take_succ_finRange {N r : ℕ} (hr : r < N) :
    (List.finRange N).take (r + 1) = (List.finRange N).take r ++ [⟨r, hr⟩] := by
  rw [List.take_succ_eq_append_getElem (by rw [List.length_finRange]; exact hr)]; simp

private lemma exists_lt_succ_of_ne {k m r : ℕ} (hr : r < k ^ m) {w : List (Fin k)}
    (hw : w ≠ List.ofFn (msbDigit k m ⟨r, hr⟩)) :
    (∃ idx : Fin (k ^ m), idx.val < r + 1 ∧ w = List.ofFn (msbDigit k m idx)) ↔
      (∃ idx : Fin (k ^ m), idx.val < r ∧ w = List.ofFn (msbDigit k m idx)) := by
  refine ⟨fun ⟨idx, hlt, heq⟩ ↦ ?_, fun ⟨idx, hlt, heq⟩ ↦ ⟨idx, Nat.lt_succ_of_lt hlt, heq⟩⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heqr
  · exact ⟨idx, hlt', heq⟩
  · exact absurd (heq.trans (congrArg (fun x ↦ List.ofFn (msbDigit k m x)) (Fin.ext heqr))) hw

private lemma exists_child_lt_succ_of_ne {k m r : ℕ} (hr : r < k ^ m) {w : List (Fin k)}
    (hch : ¬ ∃ a : Fin k, w = List.ofFn (msbDigit k m ⟨r, hr⟩) ++ [a]) :
    (∃ idx : Fin (k ^ m), idx.val < r + 1 ∧ ∃ a : Fin k,
        w = List.ofFn (msbDigit k m idx) ++ [a]) ↔
      (∃ idx : Fin (k ^ m), idx.val < r ∧ ∃ a : Fin k,
        w = List.ofFn (msbDigit k m idx) ++ [a]) := by
  refine ⟨fun ⟨idx, hlt, a, heq⟩ ↦ ?_,
    fun ⟨idx, hlt, a, heq⟩ ↦ ⟨idx, Nat.lt_succ_of_lt hlt, a, heq⟩⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heqr
  · exact ⟨idx, hlt', a, heq⟩
  · have hid : idx = ⟨r, hr⟩ := Fin.ext heqr; subst hid; exact absurd ⟨a, heq⟩ hch

private lemma list_count_flatMap {α β : Type*} [BEq β]
    (l : List α) (g : α → List β) (x : β) :
    (l.flatMap g).count x = (l.map fun a ↦ (g a).count x).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.count_append, ih]

end SharedHelpers

/-! ### 1. Unlabeled $k$-ary Tree Stabilization and Confluence -/

section UnlabeledKAryTree

/-- Global confluence (vertex firing-count invariance) specialized to `kAryTreeDigraph k`. -/
theorem kAryTree_count_eq_of_isStable {k : ℕ} {c : List (Fin k) → ℕ}
    {L₁ L₂ : List (List (Fin k))}
    (hL₁ : (kAryTreeDigraph k).IsLegalUnlabeledFiringSeq
      (kAryTreeDigraph_outNeighborSet_finite k) c L₁)
    (hstab₁ : (kAryTreeDigraph k).IsStableUnlabeledConfig
      (kAryTreeDigraph_outNeighborSet_finite k)
      ((kAryTreeDigraph k).unlabeledFireSeq (kAryTreeDigraph_outNeighborSet_finite k) c L₁))
    (hL₂ : (kAryTreeDigraph k).IsLegalUnlabeledFiringSeq
      (kAryTreeDigraph_outNeighborSet_finite k) c L₂)
    (hstab₂ : (kAryTreeDigraph k).IsStableUnlabeledConfig
      (kAryTreeDigraph_outNeighborSet_finite k)
      ((kAryTreeDigraph k).unlabeledFireSeq (kAryTreeDigraph_outNeighborSet_finite k) c L₂))
    (v : List (Fin k)) : L₁.count v = L₂.count v :=
  hL₁.count_eq_of_isStable hstab₁ hL₂ hstab₂ v

/-- Move-count invariance specialized to `kAryTreeDigraph k`. -/
theorem kAryTree_length_eq_of_isStable {k : ℕ} {c : List (Fin k) → ℕ}
    {L₁ L₂ : List (List (Fin k))}
    (hL₁ : (kAryTreeDigraph k).IsLegalUnlabeledFiringSeq
      (kAryTreeDigraph_outNeighborSet_finite k) c L₁)
    (hstab₁ : (kAryTreeDigraph k).IsStableUnlabeledConfig
      (kAryTreeDigraph_outNeighborSet_finite k)
      ((kAryTreeDigraph k).unlabeledFireSeq (kAryTreeDigraph_outNeighborSet_finite k) c L₁))
    (hL₂ : (kAryTreeDigraph k).IsLegalUnlabeledFiringSeq
      (kAryTreeDigraph_outNeighborSet_finite k) c L₂)
    (hstab₂ : (kAryTreeDigraph k).IsStableUnlabeledConfig
      (kAryTreeDigraph_outNeighborSet_finite k)
      ((kAryTreeDigraph k).unlabeledFireSeq (kAryTreeDigraph_outNeighborSet_finite k) c L₂)) :
    L₁.length = L₂.length :=
  hL₁.length_eq_of_isStable hstab₁ hL₂ hstab₂

/-- Global confluence of stable configurations specialized to `kAryTreeDigraph k`. -/
theorem kAryTree_unlabeledFireSeq_eq_of_isStable {k : ℕ} {c : List (Fin k) → ℕ}
    {L₁ L₂ : List (List (Fin k))}
    (hL₁ : (kAryTreeDigraph k).IsLegalUnlabeledFiringSeq
      (kAryTreeDigraph_outNeighborSet_finite k) c L₁)
    (hstab₁ : (kAryTreeDigraph k).IsStableUnlabeledConfig
      (kAryTreeDigraph_outNeighborSet_finite k)
      ((kAryTreeDigraph k).unlabeledFireSeq (kAryTreeDigraph_outNeighborSet_finite k) c L₁))
    (hL₂ : (kAryTreeDigraph k).IsLegalUnlabeledFiringSeq
      (kAryTreeDigraph_outNeighborSet_finite k) c L₂)
    (hstab₂ : (kAryTreeDigraph k).IsStableUnlabeledConfig
      (kAryTreeDigraph_outNeighborSet_finite k)
      ((kAryTreeDigraph k).unlabeledFireSeq (kAryTreeDigraph_outNeighborSet_finite k) c L₂)) :
    (kAryTreeDigraph k).unlabeledFireSeq (kAryTreeDigraph_outNeighborSet_finite k) c L₁ =
      (kAryTreeDigraph k).unlabeledFireSeq (kAryTreeDigraph_outNeighborSet_finite k) c L₂ :=
  hL₁.unlabeledFireSeq_eq_of_isStable hstab₁ hL₂ hstab₂

/-- Unlabeled firing moves at layer `i` (firing each vertex of length `i` exactly
`k ^ (n - 1 - i)` times). -/
def unlabeledLayerMoves (k n : ℕ) (i : Fin n) : List (List (Fin k)) :=
  (List.finRange (k ^ i.val)).flatMap fun idx ↦
    List.replicate (k ^ (n - 1 - i.val)) (List.ofFn (msbDigit k i.val idx))

theorem unlabeledLayerMoves_def (k n : ℕ) (i : Fin n) :
    unlabeledLayerMoves k n i =
      (List.finRange (k ^ i.val)).flatMap fun idx ↦
        List.replicate (k ^ (n - 1 - i.val)) (List.ofFn (msbDigit k i.val idx)) := by
  rfl

/-- Canonical layer-by-layer unlabeled firing sequence stabilizing `unlabeledInitConfig k n`. -/
def unlabeledLayerFiringSeq (k n : ℕ) : List (List (Fin k)) :=
  (List.finRange n).flatMap (unlabeledLayerMoves k n)

theorem unlabeledLayerFiringSeq_def (k n : ℕ) :
    unlabeledLayerFiringSeq k n = (List.finRange n).flatMap (unlabeledLayerMoves k n) := by
  rfl

private lemma kAryTree_unlabeledFire_apply {k : ℕ} (c : List (Fin k) → ℕ) (u w : List (Fin k))
    (hk : k ≤ c u) :
    (kAryTreeDigraph k).unlabeledFire (kAryTreeDigraph_outNeighborSet_finite k) c u w =
      if w = u then c u - k else if ∃ a : Fin k, w = u ++ [a] then c w + 1 else c w := by
  by_cases hwu : w = u
  · subst hwu; rw [Digraph.unlabeledFire_apply_self, kAryTreeDigraph_outNeighborSet_ncard]
    classical simp
  · rw [Digraph.unlabeledFire_apply_ne _ _ c hwu]
    by_cases hadj : ∃ a : Fin k, w = u ++ [a] <;> classical simp [hwu, hadj]

private lemma kAryTree_replicate_legal_and_run {k : ℕ} (hk : 1 ≤ k) (u : List (Fin k))
    (t : ℕ) (c : List (Fin k) → ℕ) (hcu : t * k ≤ c u) :
    (kAryTreeDigraph k).IsLegalUnlabeledFiringSeq (kAryTreeDigraph_outNeighborSet_finite k) c
        (List.replicate t u) ∧
      ∀ w : List (Fin k),
        (kAryTreeDigraph k).unlabeledFireSeq (kAryTreeDigraph_outNeighborSet_finite k) c
          (List.replicate t u) w =
          if w = u then c u - t * k
          else if ∃ a : Fin k, w = u ++ [a] then c w + t else c w := by
  induction t generalizing c with
  | zero =>
    simp only [List.replicate_zero, Digraph.isLegalUnlabeledFiringSeq_nil,
      Digraph.unlabeledFireSeq_nil, Nat.zero_mul, Nat.sub_zero, add_zero, true_and]
    intro w; split_ifs with h1 <;> simp [h1]
  | succ t ih =>
    have hkc : k ≤ c u := le_trans (Nat.le_mul_of_pos_left k (Nat.succ_pos t)) hcu
    have hfire : (kAryTreeDigraph k).CanUnlabeledFire
        (kAryTreeDigraph_outNeighborSet_finite k) c u := by
      rw [Digraph.canUnlabeledFire_iff, kAryTreeDigraph_outNeighborSet_ncard]; exact ⟨hk, hkc⟩
    have hstep_self : (kAryTreeDigraph k).unlabeledFire
        (kAryTreeDigraph_outNeighborSet_finite k) c u u = c u - k := by
      rw [kAryTree_unlabeledFire_apply c u u hkc]; simp
    have hcu' : t * k ≤ (kAryTreeDigraph k).unlabeledFire
        (kAryTreeDigraph_outNeighborSet_finite k) c u u := by
      rw [hstep_self]; rw [Nat.succ_mul] at hcu; omega
    obtain ⟨hleg', hrun'⟩ := ih _ hcu'
    refine ⟨(Digraph.isLegalUnlabeledFiringSeq_cons _ _ _ _ _).mpr ⟨hfire, hleg'⟩, fun w ↦ ?_⟩
    rw [List.replicate_succ, Digraph.unlabeledFireSeq_cons, hrun']
    by_cases hwu : w = u
    · subst hwu; rw [hstep_self]; simp only [ite_true, Nat.succ_mul]; omega
    · rw [kAryTree_unlabeledFire_apply c u w hkc]
      by_cases hadj : ∃ a : Fin k, w = u ++ [a]
      · simp only [hwu, ite_false, hadj, ite_true]; omega
      · simp [hwu, hadj]

private def unlabeledStageConfig (k n m : ℕ) (v : List (Fin k)) : ℕ :=
  if v.length = m then k ^ (n - m) else 0

private lemma unlabeledLayerMoves_legal_and_run {k n : ℕ} (hk : 1 ≤ k) (i : Fin n) :
    (kAryTreeDigraph k).IsLegalUnlabeledFiringSeq (kAryTreeDigraph_outNeighborSet_finite k)
        (unlabeledStageConfig k n i.val) (unlabeledLayerMoves k n i) ∧
      (kAryTreeDigraph k).unlabeledFireSeq (kAryTreeDigraph_outNeighborSet_finite k)
        (unlabeledStageConfig k n i.val) (unlabeledLayerMoves k n i) =
        unlabeledStageConfig k n (i.val + 1) := by
  let t := k ^ (n - 1 - i.val)
  let partialCfg : ℕ → List (Fin k) → ℕ := fun r w ↦
    if w.length = i.val then
      if ∃ idx : Fin (k ^ i.val), idx.val < r ∧ w = List.ofFn (msbDigit k i.val idx) then 0
      else k ^ (n - i.val)
    else if w.length = i.val + 1 then
      if ∃ idx : Fin (k ^ i.val), idx.val < r ∧ ∃ a : Fin k,
          w = List.ofFn (msbDigit k i.val idx) ++ [a] then t else 0
    else 0
  have htake : ∀ r : ℕ, r ≤ k ^ i.val →
      (kAryTreeDigraph k).IsLegalUnlabeledFiringSeq (kAryTreeDigraph_outNeighborSet_finite k)
          (unlabeledStageConfig k n i.val)
          (((List.finRange (k ^ i.val)).take r).flatMap fun idx ↦
            List.replicate t (List.ofFn (msbDigit k i.val idx))) ∧
        (kAryTreeDigraph k).unlabeledFireSeq (kAryTreeDigraph_outNeighborSet_finite k)
          (unlabeledStageConfig k n i.val)
          (((List.finRange (k ^ i.val)).take r).flatMap fun idx ↦
            List.replicate t (List.ofFn (msbDigit k i.val idx))) = partialCfg r := by
    intro r hr; induction r with
    | zero =>
      simp only [List.take_zero, List.flatMap_nil, Digraph.isLegalUnlabeledFiringSeq_nil,
        Digraph.unlabeledFireSeq_nil, true_and]
      funext w; dsimp [partialCfg, unlabeledStageConfig]
      by_cases h1 : w.length = i.val; · simp [h1]
      · by_cases h2 : w.length = i.val + 1 <;> simp [h1, h2]
    | succ r ih =>
      have hr' : r < k ^ i.val := hr; obtain ⟨hleg_r, hrun_r⟩ := ih (Nat.le_of_lt hr')
      rw [list_take_succ_finRange hr', List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, Digraph.isLegalUnlabeledFiringSeq_append,
        Digraph.unlabeledFireSeq_append, hrun_r]
      let u := List.ofFn (msbDigit k i.val ⟨r, hr'⟩)
      have hu_len : u.length = i.val := by simp [u]
      have hnot_u : ¬ ∃ idx : Fin (k ^ i.val), idx.val < r ∧
          u = List.ofFn (msbDigit k i.val idx) := by
        rintro ⟨idx, hlt, heq⟩
        have := congrArg Fin.val (list_ofFn_msbDigit_inj heq); dsimp at this; omega
      have hcu : t * k ≤ partialCfg r u := by
        dsimp [partialCfg]; simp only [hu_len, ite_true, hnot_u, ite_false]
        rw [show n - i.val = (n - 1 - i.val) + 1 by have := i.isLt; omega, pow_succ]
      obtain ⟨hleg_u, hrun_u⟩ := kAryTree_replicate_legal_and_run hk u t (partialCfg r) hcu
      refine ⟨⟨hleg_r, hleg_u⟩, funext fun w ↦ ?_⟩
      rw [hrun_u w]
      by_cases hwu : w = u
      · subst hwu; dsimp [partialCfg]
        have hex_s : ∃ idx : Fin (k ^ i.val), idx.val < r + 1 ∧
            u = List.ofFn (msbDigit k i.val idx) := ⟨⟨r, hr'⟩, Nat.lt_succ_self r, rfl⟩
        simp only [hu_len, ite_true, hnot_u, ite_false, hex_s]
        have hexp : n - i.val = (n - 1 - i.val) + 1 := by have := i.isLt; omega
        dsimp [t]; rw [← pow_succ, ← hexp, Nat.sub_self]
      · by_cases hchild : ∃ a : Fin k, w = u ++ [a]
        · obtain ⟨a, rfl⟩ := hchild
          have hlen : (u ++ [a]).length = i.val + 1 := by simp [hu_len]
          have hne_m : (u ++ [a]).length ≠ i.val := by omega
          have hnot_c : ¬ ∃ idx : Fin (k ^ i.val), idx.val < r ∧ ∃ b : Fin k,
              u ++ [a] = List.ofFn (msbDigit k i.val idx) ++ [b] := by
            rintro ⟨idx, hlt, b, heq⟩
            have hdrop := congrArg List.dropLast heq; simp only [List.dropLast_concat] at hdrop
            have := congrArg Fin.val (list_ofFn_msbDigit_inj hdrop); dsimp at this; omega
          have hpart_r : partialCfg r (u ++ [a]) = 0 := by
            dsimp [partialCfg]; simp only [hne_m, ite_false]
            simp only [hlen, ite_true, hnot_c, ite_false]
          have hex_s : ∃ idx : Fin (k ^ i.val), idx.val < r + 1 ∧ ∃ b : Fin k,
              u ++ [a] = List.ofFn (msbDigit k i.val idx) ++ [b] :=
            ⟨⟨r, hr'⟩, Nat.lt_succ_self r, a, rfl⟩
          have hpart_s : partialCfg (r + 1) (u ++ [a]) = t := by
            dsimp [partialCfg]; simp only [hne_m, ite_false]; simp only [hlen, ite_true, hex_s]
          simp only [hwu, ite_false]
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd (⟨a, rfl⟩ : ∃ b, u ++ [a] = u ++ [b]) h),
            hpart_r, hpart_s, Nat.zero_add]
        · simp only [hwu, ite_false, hchild]; dsimp [partialCfg]
          by_cases hwm : w.length = i.val
          · simp only [hwm, ite_true, exists_lt_succ_of_ne hr' hwu]
          · simp only [hwm, ite_false]
            by_cases hwm1 : w.length = i.val + 1
            · simp only [hwm1, ite_true, exists_child_lt_succ_of_ne hr' hchild]
            · simp [hwm1]
  have hfull := htake (k ^ i.val) le_rfl
  rw [List.take_of_length_le (by simp)] at hfull; rw [unlabeledLayerMoves_def]
  refine ⟨hfull.1, hfull.2.trans (funext fun w ↦ ?_)⟩
  dsimp [partialCfg, unlabeledStageConfig]
  by_cases hwm : w.length = i.val
  · obtain ⟨idx, hidx⟩ := exists_idx_of_length_eq hwm
    have hex : ∃ idx' : Fin (k ^ i.val), idx'.val < k ^ i.val ∧
        w = List.ofFn (msbDigit k i.val idx') := ⟨idx, idx.isLt, hidx⟩
    simp only [hwm, ite_true, hex]; simp
  · simp only [hwm, ite_false]
    by_cases hwm1 : w.length = i.val + 1
    · obtain ⟨idx, a, hw_eq⟩ := exists_parent_child_of_length_succ hwm1
      have hex : ∃ idx' : Fin (k ^ i.val), idx'.val < k ^ i.val ∧ ∃ b : Fin k,
          w = List.ofFn (msbDigit k i.val idx') ++ [b] := ⟨idx, idx.isLt, a, hw_eq⟩
      simp only [hwm1, ite_true, hex]; dsimp [t]
      rw [show n - 1 - i.val = n - (i.val + 1) by omega]
    · simp [hwm1]

/-- For `1 ≤ k`, `unlabeledLayerFiringSeq k n` is a legal unlabeled firing sequence starting from
`unlabeledInitConfig k n` and reaching `unlabeledStableConfig k n`. -/
theorem unlabeledLayerFiringSeq_isLegal {k n : ℕ} (hk : 1 ≤ k) :
    (kAryTreeDigraph k).IsLegalUnlabeledFiringSeq (kAryTreeDigraph_outNeighborSet_finite k)
      (unlabeledInitConfig k n) (unlabeledLayerFiringSeq k n) ∧
    (kAryTreeDigraph k).unlabeledFireSeq (kAryTreeDigraph_outNeighborSet_finite k)
      (unlabeledInitConfig k n) (unlabeledLayerFiringSeq k n) = unlabeledStableConfig k n := by
  have htake : ∀ m : ℕ, m ≤ n →
      (kAryTreeDigraph k).IsLegalUnlabeledFiringSeq (kAryTreeDigraph_outNeighborSet_finite k)
          (unlabeledInitConfig k n)
          (((List.finRange n).take m).flatMap (unlabeledLayerMoves k n)) ∧
        (kAryTreeDigraph k).unlabeledFireSeq (kAryTreeDigraph_outNeighborSet_finite k)
          (unlabeledInitConfig k n)
          (((List.finRange n).take m).flatMap (unlabeledLayerMoves k n)) =
          unlabeledStageConfig k n m := by
    intro m hm; induction m with
    | zero =>
      simp only [List.take_zero, List.flatMap_nil, Digraph.isLegalUnlabeledFiringSeq_nil,
        Digraph.unlabeledFireSeq_nil, true_and]
      funext v; by_cases hv : v = []
      · subst hv; simp [unlabeledStageConfig]
      · simp [unlabeledStageConfig, hv,
          show v.length ≠ 0 from fun h ↦ hv (List.eq_nil_of_length_eq_zero h)]
    | succ m ih =>
      have hm' : m < n := hm; obtain ⟨hleg_m, hrun_m⟩ := ih (Nat.le_of_lt hm')
      rw [list_take_succ_finRange hm', List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, Digraph.isLegalUnlabeledFiringSeq_append,
        Digraph.unlabeledFireSeq_append, hrun_m]
      obtain ⟨hleg_i, hrun_i⟩ := unlabeledLayerMoves_legal_and_run hk (⟨m, hm'⟩ : Fin n)
      exact ⟨⟨hleg_m, hleg_i⟩, hrun_i⟩
  have hfull := htake n le_rfl
  rw [List.take_of_length_le (by simp), ← unlabeledLayerFiringSeq_def] at hfull
  refine ⟨hfull.1, hfull.2.trans (funext fun v ↦ ?_)⟩
  by_cases hv : v.length = n <;> simp [unlabeledStageConfig, hv]

/-- Executing `unlabeledLayerFiringSeq k n` from `unlabeledInitConfig k n` yields
`unlabeledStableConfig k n`. -/
theorem unlabeledLayerFiringSeq_run {k n : ℕ} (hk : 1 ≤ k) :
    (kAryTreeDigraph k).unlabeledFireSeq (kAryTreeDigraph_outNeighborSet_finite k)
      (unlabeledInitConfig k n) (unlabeledLayerFiringSeq k n) = unlabeledStableConfig k n :=
  (unlabeledLayerFiringSeq_isLegal hk).2

/-- Exact multiplicity of each vertex `v` in `unlabeledLayerFiringSeq k n`. -/
theorem unlabeledLayerFiringSeq_count (k n : ℕ) (v : List (Fin k)) :
    (unlabeledLayerFiringSeq k n).count v =
      if v.length < n then k ^ (n - 1 - v.length) else 0 := by
  rw [unlabeledLayerFiringSeq_def, list_count_flatMap]
  have hlayer : ∀ i : Fin n, (unlabeledLayerMoves k n i).count v =
      if v.length = i.val then k ^ (n - 1 - i.val) else 0 := by
    intro i; rw [unlabeledLayerMoves_def, list_count_flatMap]
    have hmap : (List.finRange (k ^ i.val)).map (fun idx ↦
        (List.replicate (k ^ (n - 1 - i.val)) (List.ofFn (msbDigit k i.val idx))).count v) =
        (List.finRange (k ^ i.val)).map (fun idx ↦
          if List.ofFn (msbDigit k i.val idx) = v then k ^ (n - 1 - i.val) else 0) :=
      List.map_congr_left fun idx _ ↦ by
        rw [List.count_replicate]
        by_cases heq : List.ofFn (msbDigit k i.val idx) = v <;> simp [heq]
    rw [hmap]
    change ∑ idx : Fin (k ^ i.val),
        (if List.ofFn (msbDigit k i.val idx) = v then k ^ (n - 1 - i.val) else 0) =
      if v.length = i.val then k ^ (n - 1 - i.val) else 0
    by_cases hv : v.length = i.val
    · obtain ⟨idx₀, hidx₀⟩ := exists_idx_of_length_eq hv
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hv h), Finset.sum_eq_single idx₀]
      · simp [← hidx₀]
      · intro j _ hj; simp [show List.ofFn (msbDigit k i.val j) ≠ v from
          fun heq ↦ hj (list_ofFn_msbDigit_inj (heq.trans hidx₀))]
      · simp
    · simp only [hv, ite_false]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [show List.ofFn (msbDigit k i.val j) ≠ v from
        fun heq ↦ hv (by have hlen := congrArg List.length heq; simp at hlen; exact hlen.symm)]
  have hmap2 : ((List.finRange n).map fun i ↦ (unlabeledLayerMoves k n i).count v).sum =
      ∑ i : Fin n, (if v.length = i.val then k ^ (n - 1 - i.val) else 0) :=
    congrArg List.sum (List.map_congr_left fun i _ ↦ hlayer i)
  rw [hmap2]
  by_cases hlt : v.length < n
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h), Finset.sum_eq_single ⟨v.length, hlt⟩]
    · simp
    · intro j _ hj; simp [show v.length ≠ j.val from fun h ↦ hj (Fin.ext h.symm)]
    · simp
  · simp only [hlt, ite_false]
    exact Finset.sum_eq_zero fun j _ ↦ by
      simp [show v.length ≠ j.val from fun h ↦ hlt (h ▸ j.isLt)]

/-- Exact total number of moves in `unlabeledLayerFiringSeq k n`. -/
theorem unlabeledLayerFiringSeq_length (k n : ℕ) :
    (unlabeledLayerFiringSeq k n).length = n * k ^ (n - 1) := by
  rw [unlabeledLayerFiringSeq_def, List.length_flatMap]
  have hlayer : ∀ i : Fin n, (unlabeledLayerMoves k n i).length = k ^ (n - 1) := fun i ↦ by
    rw [unlabeledLayerMoves_def, List.length_flatMap]
    have hmap : (List.finRange (k ^ i.val)).map (fun idx ↦
        (List.replicate (k ^ (n - 1 - i.val)) (List.ofFn (msbDigit k i.val idx))).length) =
        List.replicate (k ^ i.val) (k ^ (n - 1 - i.val)) :=
      List.ext_getElem (by simp) fun j hj _ ↦ by simp
    rw [hmap, List.sum_replicate, smul_eq_mul, ← pow_add]; congr 1; have := i.isLt; omega
  have h1 : (List.finRange n).map (fun i ↦ (unlabeledLayerMoves k n i).length) =
      List.replicate n (k ^ (n - 1)) :=
    List.ext_getElem (by simp) fun j hj _ ↦ by simp [hlayer]
  rw [h1, List.sum_replicate, smul_eq_mul]

/-- For `2 ≤ k`, every terminating legal unlabeled firing sequence from `unlabeledInitConfig k n`
stabilizes at `unlabeledStableConfig k n`, fires each vertex `v` (`v.length < n`) exactly
`k ^ (n - 1 - v.length)` times (and `0` times otherwise), and has total length
`n * k ^ (n - 1)`. -/
theorem kAryTree_stabilizing_eq {k n : ℕ} (hk : 2 ≤ k) {L : List (List (Fin k))}
    (hL : (kAryTreeDigraph k).IsLegalUnlabeledFiringSeq
      (kAryTreeDigraph_outNeighborSet_finite k) (unlabeledInitConfig k n) L)
    (hstab : (kAryTreeDigraph k).IsStableUnlabeledConfig
      (kAryTreeDigraph_outNeighborSet_finite k)
      ((kAryTreeDigraph k).unlabeledFireSeq (kAryTreeDigraph_outNeighborSet_finite k)
        (unlabeledInitConfig k n) L)) :
    (kAryTreeDigraph k).unlabeledFireSeq (kAryTreeDigraph_outNeighborSet_finite k)
        (unlabeledInitConfig k n) L = unlabeledStableConfig k n ∧
      (∀ v : List (Fin k),
        L.count v = if v.length < n then k ^ (n - 1 - v.length) else 0) ∧
      L.length = n * k ^ (n - 1) := by
  obtain ⟨hleg₀, hrun₀⟩ := unlabeledLayerFiringSeq_isLegal (n := n) (by omega : 1 ≤ k)
  have hstab₀ : (kAryTreeDigraph k).IsStableUnlabeledConfig
      (kAryTreeDigraph_outNeighborSet_finite k)
      ((kAryTreeDigraph k).unlabeledFireSeq (kAryTreeDigraph_outNeighborSet_finite k)
        (unlabeledInitConfig k n) (unlabeledLayerFiringSeq k n)) := by
    rw [hrun₀]; exact isStableUnlabeledConfig_unlabeledStableConfig hk n
  exact ⟨(kAryTree_unlabeledFireSeq_eq_of_isStable hL hstab hleg₀ hstab₀).trans hrun₀,
    fun v ↦ (kAryTree_count_eq_of_isStable hL hstab hleg₀ hstab₀ v).trans
      (unlabeledLayerFiringSeq_count k n v),
    (kAryTree_length_eq_of_isStable hL hstab hleg₀ hstab₀).trans
      (unlabeledLayerFiringSeq_length k n)⟩

/-- Example 1 (`fig:exampleunlabel`): binary tree (`k = 2, n = 2`) with `4` unlabeled chips at the
root; firing `[[]]` leaves `(2, 1, 1)` on layers 1–2, firing `[[], []]` leaves `(0, 2, 2)`, and
continuing with `[[], [0], [1]]` reaches `unlabeledStableConfig 2 2`. -/
theorem example1_unlabeled_binary_four :
    unlabeledLayerFiringSeq 2 2 = [[], [], [0], [1]] ∧
    (kAryTreeDigraph 2).IsLegalUnlabeledFiringSeq
      (kAryTreeDigraph_outNeighborSet_finite 2) (unlabeledInitConfig 2 2) [[]] ∧
    (kAryTreeDigraph 2).unlabeledFireSeq (kAryTreeDigraph_outNeighborSet_finite 2)
      (unlabeledInitConfig 2 2) [[]] =
        (fun v ↦ if v = [] then 2 else if v = [0] ∨ v = [1] then 1 else 0) ∧
    (kAryTreeDigraph 2).unlabeledFireSeq (kAryTreeDigraph_outNeighborSet_finite 2)
      (unlabeledInitConfig 2 2) [[], []] =
        (fun v ↦ if v = [0] ∨ v = [1] then 2 else 0) ∧
    (kAryTreeDigraph 2).IsLegalUnlabeledFiringSeq
      (kAryTreeDigraph_outNeighborSet_finite 2) (unlabeledInitConfig 2 2)
      ([[]] ++ [[], [0], [1]]) ∧
    (kAryTreeDigraph 2).unlabeledFireSeq (kAryTreeDigraph_outNeighborSet_finite 2)
      (unlabeledInitConfig 2 2) ([[]] ++ [[], [0], [1]]) = unlabeledStableConfig 2 2 ∧
    (kAryTreeDigraph 2).IsStableUnlabeledConfig (kAryTreeDigraph_outNeighborSet_finite 2)
      (unlabeledStableConfig 2 2) := by
  have hseq : unlabeledLayerFiringSeq 2 2 = [[], [], [0], [1]] := by
    have hm10 : msbDigit 2 1 (0 : Fin 2) = ![0] :=
      (msbDigit_eq_iff 2 1 0 ![0]).mpr <| Fin.ext (by rw [val_msbDigitEquiv]; simp)
    have hm11 : msbDigit 2 1 (1 : Fin 2) = ![1] :=
      (msbDigit_eq_iff 2 1 1 ![1]).mpr <| Fin.ext (by rw [val_msbDigitEquiv]; simp)
    simp [unlabeledLayerFiringSeq_def, unlabeledLayerMoves_def, List.finRange_succ,
      List.finRange_zero, hm10, hm11]
  have hstep1 : (kAryTreeDigraph 2).CanUnlabeledFire
      (kAryTreeDigraph_outNeighborSet_finite 2) (unlabeledInitConfig 2 2) [] := by
    rw [Digraph.canUnlabeledFire_iff, kAryTreeDigraph_outNeighborSet_ncard]; simp
  have hfire1 : (kAryTreeDigraph 2).unlabeledFire (kAryTreeDigraph_outNeighborSet_finite 2)
      (unlabeledInitConfig 2 2) [] =
      fun v ↦ if v = [] then 2 else if v = [0] ∨ v = [1] then 1 else 0 := by
    funext v; rw [kAryTree_unlabeledFire_apply _ [] v (by simp)]
    rcases eq_or_ne v [] with rfl | hv; { simp }; rcases eq_or_ne v [0] with rfl | h0; { simp }
    rcases eq_or_ne v [1] with rfl | h1; { simp }; simp [hv, h0, h1]
  have hfire2 : (kAryTreeDigraph 2).unlabeledFireSeq (kAryTreeDigraph_outNeighborSet_finite 2)
      (unlabeledInitConfig 2 2) [[], []] = fun v ↦ if v = [0] ∨ v = [1] then 2 else 0 := by
    funext v; rw [Digraph.unlabeledFireSeq_cons, hfire1, Digraph.unlabeledFireSeq_cons,
      Digraph.unlabeledFireSeq_nil, kAryTree_unlabeledFire_apply _ [] v (by simp)]
    rcases eq_or_ne v [] with rfl | hv; { simp }; rcases eq_or_ne v [0] with rfl | h0; { simp }
    rcases eq_or_ne v [1] with rfl | h1; { simp }; simp [hv, h0, h1]
  obtain ⟨hleg_full, hrun_full⟩ := unlabeledLayerFiringSeq_isLegal (n := 2) (by decide : 1 ≤ 2)
  rw [hseq] at hleg_full hrun_full
  refine ⟨hseq, (Digraph.isLegalUnlabeledFiringSeq_cons _ _ _ _ _).mpr ⟨hstep1, by simp⟩,
    by simp [hfire1], hfire2, ?_, ?_, isStableUnlabeledConfig_unlabeledStableConfig le_rfl 2⟩
  · simpa using hleg_full
  · simpa using hrun_full

end UnlabeledKAryTree

/-! ### 2. Labeled Chip-Firing Examples and Commutativity -/

section LabeledExamples

private lemma orderEmbOfFin_pair_aux {n : ℕ} {a b : Fin n} (hab : a < b)
    (h : ({a, b} : Finset (Fin n)).card = 2) :
    ({a, b} : Finset (Fin n)).orderEmbOfFin h 0 = a ∧
      ({a, b} : Finset (Fin n)).orderEmbOfFin h 1 = b := by
  let f : Fin 2 → Fin n := ![a, b]
  have hf : StrictMono f := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [f]
  have huniq := Finset.orderEmbOfFin_unique' h (f := OrderEmbedding.ofStrictMono f hf) fun x ↦ by
    fin_cases x <;> simp [f]
  exact ⟨congrArg (fun e : Fin 2 ↪o Fin n ↦ e 0) huniq.symm,
    congrArg (fun e : Fin 2 ↪o Fin n ↦ e 1) huniq.symm⟩

private lemma fireLabeled_pair_apply {n : ℕ} (cfg : LabeledConfig 2 n) (v : List (Fin 2))
    {a b : Fin (2 ^ n)} (hab : a < b) (w : List (Fin 2)) :
    fireLabeled cfg v {a, b} w =
      if w = v then cfg v \ {a, b}
      else if w = v ++ [0] then insert a (cfg (v ++ [0]))
      else if w = v ++ [1] then insert b (cfg (v ++ [1]))
      else cfg w := by
  have hcard : ({a, b} : Finset (Fin (2 ^ n))).card = 2 := Finset.card_pair (ne_of_lt hab)
  have hord := orderEmbOfFin_pair_aux hab hcard
  by_cases hwv : w = v
  · subst hwv; simp [fireLabeled_apply_self _ _ hcard]
  · by_cases hw0 : w = v ++ [0]
    · subst hw0
      have hne : v ++ [0] ≠ v := fun h ↦ by have := congrArg List.length h; simp at this
      simp [hne, fireLabeled_apply_child _ _ hcard 0, hord.1]
    · by_cases hw1 : w = v ++ [1]
      · subst hw1
        have hne : v ++ [1] ≠ v := fun h ↦ by have := congrArg List.length h; simp at this
        simp [hne, show v ++ [(1 : Fin 2)] ≠ v ++ [0] by simp,
          fireLabeled_apply_child _ _ hcard 1, hord.2]
      · simp [hwv, hw0, hw1, fireLabeled_apply_other _ _ hwv
          (fun j : Fin 2 ↦ by fin_cases j <;> assumption)]

/-- First 4-move binary labeled firing sequence in Example 2 (`fig:confluencebreak` left),
starting by firing `{0, 1}` at the root `[]`. -/
def ex2SeqA : List (List (Fin 2) × Finset (Fin 4)) :=
  [([], {0, 1}), ([], {2, 3}), ([0], {0, 2}), ([1], {1, 3})]

theorem ex2SeqA_def :
    ex2SeqA = [([], {0, 1}), ([], {2, 3}), ([0], {0, 2}), ([1], {1, 3})] := by rfl

/-- Second 4-move binary labeled firing sequence in Example 2 (`fig:confluencebreak` right) and
Example 4 (`fig:directedex`), starting by firing `{1, 2}` at the root `[]`. -/
def ex2SeqB : List (List (Fin 2) × Finset (Fin 4)) :=
  [([], {1, 2}), ([], {0, 3}), ([0], {0, 1}), ([1], {2, 3})]

theorem ex2SeqB_def :
    ex2SeqB = [([], {1, 2}), ([], {0, 3}), ([0], {0, 1}), ([1], {2, 3})] := by rfl

private lemma example2_stepA1 :
    fireLabeled (initLabeledConfig 2 2) [] {0, 1} =
      fun v ↦ if v = [] then {2, 3} else if v = [0] then {0} else if v = [1] then {1} else ∅ := by
  funext v; rw [fireLabeled_pair_apply _ _ (by decide : (0 : Fin 4) < 1)]
  simp only [List.nil_append]
  rcases eq_or_ne v [] with rfl | h0
  · simp only [initLabeledConfig_nil]; ext x; fin_cases x <;> decide
  rcases eq_or_ne v [0] with rfl | h1; { simp }
  rcases eq_or_ne v [1] with rfl | h2; { simp }; simp [h0, h1, h2]

private lemma example2_stepB1 :
    fireLabeled (initLabeledConfig 2 2) [] {1, 2} =
      fun v ↦ if v = [] then {0, 3} else if v = [0] then {1} else if v = [1] then {2} else ∅ := by
  funext v; rw [fireLabeled_pair_apply _ _ (by decide : (1 : Fin 4) < 2)]
  simp only [List.nil_append]
  rcases eq_or_ne v [] with rfl | h0
  · simp only [initLabeledConfig_nil]; ext x; fin_cases x <;> decide
  rcases eq_or_ne v [0] with rfl | h1; { simp }
  rcases eq_or_ne v [1] with rfl | h2; { simp }; simp [h0, h1, h2]

private lemma example2_stepB2 :
    fireLabeled (fireLabeled (initLabeledConfig 2 2) [] {1, 2}) [] {0, 3} =
      fun v ↦ if v = [0] then {0, 1} else if v = [1] then {2, 3} else ∅ := by
  funext v; rw [example2_stepB1, fireLabeled_pair_apply _ _ (by decide : (0 : Fin 4) < 3)]
  simp only [List.nil_append]
  rcases eq_or_ne v [] with rfl | h0; { simp }; rcases eq_or_ne v [0] with rfl | h1; { simp }
  rcases eq_or_ne v [1] with rfl | h2; { simp [Finset.pair_comm] }; simp [h0, h1, h2]

/-- Example 2 (`fig:confluencebreak`, §1.2): on `k = 2, n = 2`, firing `{0, 1}` vs `{1, 2}` at
the root yields distinct intermediate configurations and distinct stable leaf configurations
`(0, 2, 1, 3)` vs `(0, 1, 2, 3)`. -/
theorem example2_confluence_break :
    CanFireLabeled (initLabeledConfig 2 2) [] {0, 1} ∧
    CanFireLabeled (initLabeledConfig 2 2) [] {1, 2} ∧
    fireLabeled (initLabeledConfig 2 2) [] {0, 1} =
      (fun v ↦ if v = [] then {2, 3}
        else if v = [0] then {0} else if v = [1] then {1} else ∅) ∧
    fireLabeled (initLabeledConfig 2 2) [] {1, 2} =
      (fun v ↦ if v = [] then {0, 3}
        else if v = [0] then {1} else if v = [1] then {2} else ∅) ∧
    IsLegalLabeledSeq (initLabeledConfig 2 2) ex2SeqA ∧
    IsLegalLabeledSeq (initLabeledConfig 2 2) ex2SeqB ∧
    IsStableLabeled (runLabeledSeq (initLabeledConfig 2 2) ex2SeqA) ∧
    IsStableLabeled (runLabeledSeq (initLabeledConfig 2 2) ex2SeqB) ∧
    runLabeledSeq (initLabeledConfig 2 2) ex2SeqA =
      (fun v ↦ if v = [0, 0] then {0} else if v = [0, 1] then {2}
        else if v = [1, 0] then {1} else if v = [1, 1] then {3} else ∅) ∧
    runLabeledSeq (initLabeledConfig 2 2) ex2SeqB =
      (fun v ↦ if v = [0, 0] then {0} else if v = [0, 1] then {1}
        else if v = [1, 0] then {2} else if v = [1, 1] then {3} else ∅) ∧
    runLabeledSeq (initLabeledConfig 2 2) ex2SeqA ≠
      runLabeledSeq (initLabeledConfig 2 2) ex2SeqB := by
  have hA2 : fireLabeled (fireLabeled (initLabeledConfig 2 2) [] {0, 1}) [] {2, 3} =
      fun v ↦ if v = [0] then {0, 2} else if v = [1] then {1, 3} else ∅ := by
    funext v; rw [example2_stepA1, fireLabeled_pair_apply _ _ (by decide : (2 : Fin 4) < 3)]
    simp only [List.nil_append]
    rcases eq_or_ne v [] with rfl | h0; { simp }; rcases eq_or_ne v [0] with rfl | h1
    · simp [Finset.pair_comm]
    rcases eq_or_ne v [1] with rfl | h2; { simp [Finset.pair_comm] }; simp [h0, h1, h2]
  have hA3 : fireLabeled
      (fireLabeled (fireLabeled (initLabeledConfig 2 2) [] {0, 1}) [] {2, 3}) [0] {0, 2} =
      fun v ↦ if v = [1] then {1, 3}
        else if v = [0, 0] then {0} else if v = [0, 1] then {2} else ∅ := by
    funext v; rw [hA2, fireLabeled_pair_apply _ _ (by decide : (0 : Fin 4) < 2)]
    simp only [List.cons_append, List.nil_append]
    rcases eq_or_ne v [0] with rfl | h0; { simp }; rcases eq_or_ne v [1] with rfl | h1; { simp }
    rcases eq_or_ne v [0, 0] with rfl | h2; { simp }; rcases eq_or_ne v [0, 1] with rfl | h3
    · simp
    simp [h0, h1, h2, h3]
  have hA_end : runLabeledSeq (initLabeledConfig 2 2) ex2SeqA =
      fun v ↦ if v = [0, 0] then {0} else if v = [0, 1] then {2}
        else if v = [1, 0] then {1} else if v = [1, 1] then {3} else ∅ := by
    rw [ex2SeqA_def, runLabeledSeq_cons, runLabeledSeq_cons, runLabeledSeq_cons,
      runLabeledSeq_cons, runLabeledSeq_nil, hA3]
    funext v; rw [fireLabeled_pair_apply _ _ (by decide : (1 : Fin 4) < 3)]
    simp only [List.cons_append, List.nil_append]
    rcases eq_or_ne v [1] with rfl | h0; { simp }
    rcases eq_or_ne v [0, 0] with rfl | h1; { simp }
    rcases eq_or_ne v [0, 1] with rfl | h2; { simp }
    rcases eq_or_ne v [1, 0] with rfl | h3; { simp }
    rcases eq_or_ne v [1, 1] with rfl | h4; { simp }; simp [h0, h1, h2, h3, h4]
  have hB3 : fireLabeled
      (fireLabeled (fireLabeled (initLabeledConfig 2 2) [] {1, 2}) [] {0, 3}) [0] {0, 1} =
      fun v ↦ if v = [1] then {2, 3}
        else if v = [0, 0] then {0} else if v = [0, 1] then {1} else ∅ := by
    funext v; rw [example2_stepB2, fireLabeled_pair_apply _ _ (by decide : (0 : Fin 4) < 1)]
    simp only [List.cons_append, List.nil_append]
    rcases eq_or_ne v [0] with rfl | h0; { simp }; rcases eq_or_ne v [1] with rfl | h1; { simp }
    rcases eq_or_ne v [0, 0] with rfl | h2; { simp }; rcases eq_or_ne v [0, 1] with rfl | h3
    · simp
    simp [h0, h1, h2, h3]
  have hB_end : runLabeledSeq (initLabeledConfig 2 2) ex2SeqB =
      fun v ↦ if v = [0, 0] then {0} else if v = [0, 1] then {1}
        else if v = [1, 0] then {2} else if v = [1, 1] then {3} else ∅ := by
    rw [ex2SeqB_def, runLabeledSeq_cons, runLabeledSeq_cons, runLabeledSeq_cons,
      runLabeledSeq_cons, runLabeledSeq_nil, hB3]
    funext v; rw [fireLabeled_pair_apply _ _ (by decide : (2 : Fin 4) < 3)]
    simp only [List.cons_append, List.nil_append]
    rcases eq_or_ne v [1] with rfl | h0; { simp }
    rcases eq_or_ne v [0, 0] with rfl | h1; { simp }
    rcases eq_or_ne v [0, 1] with rfl | h2; { simp }
    rcases eq_or_ne v [1, 0] with rfl | h3; { simp }
    rcases eq_or_ne v [1, 1] with rfl | h4; { simp }; simp [h0, h1, h2, h3, h4]
  have hlegA : IsLegalLabeledSeq (initLabeledConfig 2 2) ex2SeqA := by
    rw [ex2SeqA_def, isLegalLabeledSeq_cons, isLegalLabeledSeq_cons, isLegalLabeledSeq_cons,
      isLegalLabeledSeq_cons, isLegalLabeledSeq_nil]
    refine ⟨?_, ?_, ?_, ?_, trivial⟩ <;> rw [canFireLabeled_iff] <;>
      first | (rw [hA3]; simp) | (rw [hA2]; simp) | (rw [example2_stepA1]; simp) | simp
  have hlegB : IsLegalLabeledSeq (initLabeledConfig 2 2) ex2SeqB := by
    rw [ex2SeqB_def, isLegalLabeledSeq_cons, isLegalLabeledSeq_cons, isLegalLabeledSeq_cons,
      isLegalLabeledSeq_cons, isLegalLabeledSeq_nil]
    refine ⟨?_, ?_, ?_, ?_, trivial⟩ <;> rw [canFireLabeled_iff] <;>
      first
        | (rw [hB3]; simp) | (rw [example2_stepB2]; simp) | (rw [example2_stepB1]; simp) | simp
  have hstabA : IsStableLabeled (runLabeledSeq (initLabeledConfig 2 2) ex2SeqA) := by
    rw [isStableLabeled_iff, hA_end]; intro v; dsimp only; split_ifs <;> simp
  have hstabB : IsStableLabeled (runLabeledSeq (initLabeledConfig 2 2) ex2SeqB) := by
    rw [isStableLabeled_iff, hB_end]; intro v; dsimp only; split_ifs <;> simp
  have hne : runLabeledSeq (initLabeledConfig 2 2) ex2SeqA ≠
      runLabeledSeq (initLabeledConfig 2 2) ex2SeqB := fun heq ↦ by
    have h01 := congrFun heq [0, 1]; rw [hA_end, hB_end] at h01; simp at h01
  refine ⟨?_, ?_, example2_stepA1, example2_stepB1, hlegA, hlegB, hstabA, hstabB,
    hA_end, hB_end, hne⟩ <;> rw [canFireLabeled_iff] <;> simp

/-- Example 4 (`fig:directedex`, §2.4): the 4-move sequence `ex2SeqB` (`{1,2}` at `[]`, `{0,3}` at
`[]`, `{0,1}` at `[0]`, `{2,3}` at `[1]`) is legal from `initLabeledConfig 2 2`, passes through
the intermediate states of Figure 4(b)–(c), commutes at the root when `{1,2}` and `{0,3}` are
swapped, and finishes with `{0}, {1}, {2}, {3}` at leaves `[0,0], [0,1], [1,0], [1,1]`. -/
theorem example4_directed_four_chips :
    IsLegalLabeledSeq (initLabeledConfig 2 2) ex2SeqB ∧
    runLabeledSeq (initLabeledConfig 2 2) [([], {1, 2})] =
      (fun v ↦ if v = [] then {0, 3}
        else if v = [0] then {1} else if v = [1] then {2} else ∅) ∧
    runLabeledSeq (initLabeledConfig 2 2) [([], {1, 2}), ([], {0, 3})] =
      (fun v ↦ if v = [0] then {0, 1} else if v = [1] then {2, 3} else ∅) ∧
    runLabeledSeq (initLabeledConfig 2 2) ex2SeqB =
      (fun v ↦ if v = [0, 0] then {0} else if v = [0, 1] then {1}
        else if v = [1, 0] then {2} else if v = [1, 1] then {3} else ∅) ∧
    runLabeledSeq (initLabeledConfig 2 2)
        [([], {0, 3}), ([], {1, 2}), ([0], {0, 1}), ([1], {2, 3})] =
      runLabeledSeq (initLabeledConfig 2 2) ex2SeqB := by
  have hcomm : fireLabeled (fireLabeled (initLabeledConfig 2 2) [] {0, 3}) [] {1, 2} =
      fireLabeled (fireLabeled (initLabeledConfig 2 2) [] {1, 2}) [] {0, 3} :=
    fireLabeled_comm_disjoint _ _ (by decide) (by decide)
  refine ⟨example2_confluence_break.2.2.2.2.2.1, ?_, ?_,
    example2_confluence_break.2.2.2.2.2.2.2.2.2.1, ?_⟩
  · simp only [runLabeledSeq_cons, runLabeledSeq_nil]; exact example2_stepB1
  · simp only [runLabeledSeq_cons, runLabeledSeq_nil]; exact example2_stepB2
  · rw [ex2SeqB_def]
    conv_lhs => rw [runLabeledSeq_cons, runLabeledSeq_cons, hcomm]
    conv_rhs => rw [runLabeledSeq_cons, runLabeledSeq_cons]

end LabeledExamples

/-! ### 3. Permutation-Based Strategies and Unbundling -/

section GeneralUnbundling

private def stageConfig (k n n' : ℕ) (hn' : n' ≤ n) (w : Equiv.Perm (Fin n))
    (v : List (Fin k)) : Finset (Fin (k ^ n)) :=
  if hv : v.length = n' then
    Finset.univ.filter fun c : Fin (k ^ n) ↦
      ∀ q : Fin n', msbDigit k n c (w ⟨q.val, lt_of_lt_of_le q.isLt hn'⟩) = v[q.val]
  else ∅

private def suffixIdx (k n m : ℕ) (hm : m < n) (w : Equiv.Perm (Fin n))
    (c : Fin (k ^ n)) : Fin (k ^ (n - 1 - m)) :=
  msbDigitEquiv k (n - 1 - m) fun p ↦ msbDigit k n c (w ⟨m + 1 + p.val, by omega⟩)

private lemma msbDigit_suffixIdx {k n m : ℕ} (hm : m < n) (w : Equiv.Perm (Fin n))
    (c : Fin (k ^ n)) (p : Fin (n - 1 - m)) :
    msbDigit k (n - 1 - m) (suffixIdx k n m hm w c) p =
      msbDigit k n c (w ⟨m + 1 + p.val, by omega⟩) := by
  simp [suffixIdx]

private lemma eq_permTupleFun_of_digits {k n : ℕ} (w : Equiv.Perm (Fin n)) (i : Fin n)
    (v : List (Fin k)) (hv : v.length = i.val) (ridx : Fin (k ^ (n - 1 - i.val)))
    (d : Fin k) (c : Fin (k ^ n))
    (hpref : ∀ q : Fin i.val, msbDigit k n c (w ⟨q.val, by omega⟩) = v[q.val])
    (hmid : msbDigit k n c (w i) = d) (hsuf : suffixIdx k n i.val i.isLt w c = ridx) :
    permTupleFun k n w i v hv (msbDigit k (n - 1 - i.val) ridx) d = c := by
  apply msbDigit_injective k n; funext pos
  obtain ⟨pos', hpos'⟩ : ∃ pos' : Fin n, w pos' = pos := ⟨w.symm pos, w.apply_symm_apply pos⟩
  rw [← hpos']
  rcases lt_trichotomy pos'.val i.val with hlt | heq | hgt
  · rw [msbDigit_permTupleFun_of_lt k n w i v hv _ d hlt]; exact (hpref ⟨pos'.val, hlt⟩).symm
  · have hpi : pos' = i := Fin.ext heq; rw [hpi, msbDigit_permTupleFun_self, hmid]
  · rw [msbDigit_permTupleFun_of_gt k n w i v hv _ d hgt]
    have hsuf_p := congrFun (congrArg (msbDigit k (n - 1 - i.val)) hsuf)
      ⟨pos'.val - (i.val + 1), by omega⟩
    rw [msbDigit_suffixIdx] at hsuf_p; rw [← hsuf_p]; congr 2; ext; dsimp; omega

private lemma mem_permTuple_iff_digits {k n : ℕ} (w : Equiv.Perm (Fin n)) (i : Fin n)
    (v : List (Fin k)) (hv : v.length = i.val)
    (ridx : Fin (k ^ (n - 1 - i.val))) (c : Fin (k ^ n)) :
    c ∈ permTuple k n w i v hv (msbDigit k (n - 1 - i.val) ridx) ↔
      (∀ q : Fin i.val, msbDigit k n c (w ⟨q.val, by omega⟩) = v[q.val]) ∧
      suffixIdx k n i.val i.isLt w c = ridx := by
  rw [mem_permTuple_iff]; constructor
  · rintro ⟨d, rfl⟩
    refine ⟨fun q ↦ msbDigit_permTupleFun_of_lt k n w i v hv _ d (q := ⟨q.val, by omega⟩) q.isLt,
      ?_⟩
    apply msbDigit_injective k (n - 1 - i.val); funext p; rw [msbDigit_suffixIdx]
    have hgt : i.val < (⟨i.val + 1 + p.val, by omega⟩ : Fin n).val := by dsimp; omega
    rw [msbDigit_permTupleFun_of_gt k n w i v hv _ d hgt]; congr 1; ext; dsimp; omega
  · rintro ⟨hpref, hsuf⟩
    exact ⟨msbDigit k n c (w i), eq_permTupleFun_of_digits w i v hv ridx _ c hpref rfl hsuf⟩

private lemma permTupleFun_eq_iff_digits {k n : ℕ} (w : Equiv.Perm (Fin n)) (i : Fin n)
    (v : List (Fin k)) (hv : v.length = i.val)
    (ridx : Fin (k ^ (n - 1 - i.val))) (j : Fin k) (c : Fin (k ^ n)) :
    permTupleFun k n w i v hv (msbDigit k (n - 1 - i.val) ridx) j = c ↔
      (∀ q : Fin (i.val + 1),
        msbDigit k n c (w ⟨q.val, Nat.lt_of_lt_of_le q.isLt i.isLt⟩) =
          (v ++ [j])[q.val]'(Nat.lt_of_lt_of_eq q.isLt (by simp [hv]))) ∧
      suffixIdx k n i.val i.isLt w c = ridx := by
  constructor
  · rintro rfl
    refine ⟨fun q ↦ ?_, ?_⟩
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp q.isLt) with hlt | heq
      · rw [List.getElem_append_left (by omega)]
        exact msbDigit_permTupleFun_of_lt k n w i v hv _ j
          (q := ⟨q.val, Nat.lt_trans hlt i.isLt⟩) hlt
      · have hq : (⟨q.val, Nat.lt_of_lt_of_le q.isLt i.isLt⟩ : Fin n) = i := Fin.ext heq
        have hget : (v ++ [j])[q.val]'(Nat.lt_of_lt_of_eq q.isLt (by simp [hv])) = j := by
          simp [hv, heq]
        rw [hq, hget, msbDigit_permTupleFun_self]
    · apply msbDigit_injective k (n - 1 - i.val); funext p; rw [msbDigit_suffixIdx]
      have hgt : i.val < (⟨i.val + 1 + p.val, by omega⟩ : Fin n).val := by dsimp; omega
      rw [msbDigit_permTupleFun_of_gt k n w i v hv _ j hgt]; congr 1; ext; dsimp; omega
  · rintro ⟨hpref, hsuf⟩
    refine eq_permTupleFun_of_digits w i v hv ridx j c (fun q ↦ ?_) ?_ hsuf
    · have hp := hpref ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩
      rwa [List.getElem_append_left (hv.symm ▸ q.isLt)] at hp
    · have hp := hpref ⟨i.val, Nat.lt_succ_self _⟩
      simpa [hv] using hp

private lemma vertexMoves_legal_and_run {k n : ℕ} (w : Equiv.Perm (Fin n)) (i : Fin n)
    (v : List (Fin k)) (hv : v.length = i.val) (cfg : LabeledConfig k n)
    (hcfg_v : cfg v = stageConfig k n i.val (Nat.le_of_lt i.isLt) w v)
    (hcfg_child : ∀ j : Fin k, cfg (v ++ [j]) = ∅) :
    let moves := (List.finRange (k ^ (n - 1 - i.val))).map fun ridx ↦
      (v, permTuple k n w i v hv (msbDigit k (n - 1 - i.val) ridx))
    IsLegalLabeledSeq cfg moves ∧ runLabeledSeq cfg moves v = ∅ ∧
      (∀ j : Fin k, runLabeledSeq cfg moves (v ++ [j]) =
        stageConfig k n (i.val + 1) i.isLt w (v ++ [j])) ∧
      (∀ u : List (Fin k), u ≠ v → (∀ j : Fin k, u ≠ v ++ [j]) →
        runLabeledSeq cfg moves u = cfg u) := by
  let N := k ^ (n - 1 - i.val)
  let partialV : ℕ → LabeledConfig k n := fun r u ↦
    if u = v then (stageConfig k n i.val (Nat.le_of_lt i.isLt) w v).filter fun c ↦
      r ≤ (suffixIdx k n i.val i.isLt w c).val
    else if ∃ j : Fin k, u = v ++ [j] then
      (stageConfig k n (i.val + 1) i.isLt w u).filter fun c ↦
        (suffixIdx k n i.val i.isLt w c).val < r
    else cfg u
  have htake : ∀ r : ℕ, r ≤ N →
      let movesR := ((List.finRange N).take r).map fun ridx ↦
        (v, permTuple k n w i v hv (msbDigit k (n - 1 - i.val) ridx))
      IsLegalLabeledSeq cfg movesR ∧
        (∀ u : List (Fin k), runLabeledSeq cfg movesR u = partialV r u) := by
    intro r hr; induction r with
    | zero =>
      simp only [List.take_zero, List.map_nil, isLegalLabeledSeq_nil, runLabeledSeq_nil, true_and]
      intro u; dsimp [partialV]
      by_cases huv : u = v; · subst huv; simp [hcfg_v]
      · simp only [huv, ite_false]
        by_cases hch : ∃ j : Fin k, u = v ++ [j]
        · obtain ⟨j, rfl⟩ := hch; simp [hcfg_child]
        · simp [hch]
    | succ r ih =>
      have hr' : r < N := hr; obtain ⟨hleg_r, hrun_r⟩ := ih (Nat.le_of_lt hr'); dsimp only
      rw [list_take_succ_finRange hr', List.map_append, List.map_cons, List.map_nil,
        isLegalLabeledSeq_append, runLabeledSeq_append]
      let ridx : Fin N := ⟨r, hr'⟩
      let T := permTuple k n w i v hv (msbDigit k (n - 1 - i.val) ridx)
      have hcan : CanFireLabeled (runLabeledSeq cfg (((List.finRange N).take r).map fun ridx ↦
          (v, permTuple k n w i v hv (msbDigit k (n - 1 - i.val) ridx)))) v T := by
        rw [canFireLabeled_iff, hrun_r v]; refine ⟨fun c hc ↦ ?_, card_permTuple k n w i v hv _⟩
        rw [mem_permTuple_iff_digits] at hc
        dsimp [partialV]; simp only [ite_true, Finset.mem_filter]
        exact ⟨by dsimp [stageConfig]; simp [hv, hc.1], by rw [hc.2]⟩
      refine ⟨⟨hleg_r, (isLegalLabeledSeq_cons _ _ _ _).mpr ⟨hcan, by simp⟩⟩, fun u ↦ ?_⟩
      rw [runLabeledSeq_cons, runLabeledSeq_nil, (funext hrun_r : _ = partialV r)]
      by_cases huv : u = v
      · rw [huv, fireLabeled_apply_self _ _ (card_permTuple k n w i v hv _)]
        dsimp [partialV]; simp only [ite_true]; ext c
        simp only [Finset.mem_sdiff, Finset.mem_filter, mem_permTuple_iff_digits, stageConfig, hv,
          dite_true, Finset.mem_univ, true_and]
        refine ⟨fun ⟨⟨hp, hge⟩, hnot⟩ ↦ ⟨hp, ?_⟩,
          fun ⟨hp, hge⟩ ↦ ⟨⟨hp, by omega⟩, fun ⟨_, hs⟩ ↦ ?_⟩⟩
        · have hne : (suffixIdx k n i.val i.isLt w c).val ≠ r := fun heq ↦ hnot ⟨hp, Fin.ext heq⟩
          omega
        · have : (suffixIdx k n i.val i.isLt w c).val = r := congrArg Fin.val hs; omega
      · by_cases hch : ∃ j : Fin k, u = v ++ [j]
        · obtain ⟨j, rfl⟩ := hch
          rw [fireLabeled_apply_child _ _ (card_permTuple k n w i v hv _) j,
            orderEmbOfFin_permTuple]
          have hne_v : v ++ [j] ≠ v := fun h ↦ by have := congrArg List.length h; simp at this
          have hex : ∃ j' : Fin k, v ++ [j] = v ++ [j'] := ⟨j, rfl⟩
          dsimp [partialV]; simp only [hne_v, ite_false, hex, ite_true]; ext c
          have hlen : (v ++ [j]).length = i.val + 1 := by simp [hv]
          simp only [Finset.mem_insert, Finset.mem_filter, stageConfig, hlen, dite_true,
            Finset.mem_univ, true_and]
          rw [eq_comm, permTupleFun_eq_iff_digits]
          refine ⟨?_, fun ⟨hp, hlt⟩ ↦ ?_⟩
          · rintro (⟨hp, hs⟩ | ⟨hp, hlt⟩)
            · exact ⟨hp, by rw [hs]; exact Nat.lt_succ_self r⟩
            · exact ⟨hp, Nat.lt_succ_of_lt hlt⟩
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
            · exact Or.inr ⟨hp, hlt'⟩
            · exact Or.inl ⟨hp, Fin.ext heq⟩
        · rw [fireLabeled_apply_other _ _ huv (fun j heq ↦ hch ⟨j, heq⟩)]
          dsimp [partialV]; simp [huv, hch]
  have hfull := htake N le_rfl; rw [List.take_of_length_le (by simp)] at hfull
  refine ⟨hfull.1, ?_, ?_, ?_⟩
  · rw [hfull.2 v]; dsimp [partialV]; simp only [ite_true]; ext c
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_le]
    intro _; exact (suffixIdx k n i.val i.isLt w c).isLt
  · intro j; rw [hfull.2 (v ++ [j])]
    have hne_v : v ++ [j] ≠ v := fun h ↦ by have := congrArg List.length h; simp at this
    have hex : ∃ j' : Fin k, v ++ [j] = v ++ [j'] := ⟨j, rfl⟩
    dsimp [partialV]; simp only [hne_v, ite_false, hex, ite_true]
    ext c; simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro _; exact (suffixIdx k n i.val i.isLt w c).isLt
  · intro u huv hne; rw [hfull.2 u]; dsimp [partialV]
    simp [huv, show ¬ ∃ j : Fin k, u = v ++ [j] from fun ⟨j, hj⟩ ↦ hne j hj]

private lemma layerMoves_legal_and_run {k n : ℕ} (w : Equiv.Perm (Fin n)) (i : Fin n) :
    IsLegalLabeledSeq (stageConfig k n i.val (Nat.le_of_lt i.isLt) w) (layerMoves k n w i) ∧
      runLabeledSeq (stageConfig k n i.val (Nat.le_of_lt i.isLt) w) (layerMoves k n w i) =
        stageConfig k n (i.val + 1) i.isLt w := by
  let cfg₀ := stageConfig k n i.val (Nat.le_of_lt i.isLt) w
  let partialL : ℕ → LabeledConfig k n := fun s u ↦
    if u.length = i.val then
      if ∃ idx : Fin (k ^ i.val), idx.val < s ∧ u = List.ofFn (msbDigit k i.val idx) then ∅
      else cfg₀ u
    else if u.length = i.val + 1 then
      if ∃ idx : Fin (k ^ i.val), idx.val < s ∧ ∃ j : Fin k,
          u = List.ofFn (msbDigit k i.val idx) ++ [j] then
        stageConfig k n (i.val + 1) i.isLt w u else ∅
    else ∅
  let moveFor : Fin (k ^ i.val) → List (List (Fin k) × Finset (Fin (k ^ n))) := fun idx ↦
    let v : List (Fin k) := List.ofFn (msbDigit k i.val idx)
    have hv : v.length = i.val := by simp [v]
    (List.finRange (k ^ (n - 1 - i.val))).map fun ridx ↦
      (v, permTuple k n w i v hv (msbDigit k (n - 1 - i.val) ridx))
  have htake : ∀ s : ℕ, s ≤ k ^ i.val →
      IsLegalLabeledSeq cfg₀ (((List.finRange (k ^ i.val)).take s).flatMap moveFor) ∧
        runLabeledSeq cfg₀ (((List.finRange (k ^ i.val)).take s).flatMap moveFor) =
          partialL s := by
    intro s hs; induction s with
    | zero =>
      simp only [List.take_zero, List.flatMap_nil, isLegalLabeledSeq_nil, runLabeledSeq_nil,
        true_and]
      funext u; dsimp [partialL]; by_cases h1 : u.length = i.val; · simp [h1]
      · by_cases h2 : u.length = i.val + 1 <;> simp [cfg₀, stageConfig, h1, h2]
    | succ s ih =>
      have hs' : s < k ^ i.val := hs; obtain ⟨hleg_s, hrun_s⟩ := ih (Nat.le_of_lt hs')
      rw [list_take_succ_finRange hs', List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, isLegalLabeledSeq_append, runLabeledSeq_append, hrun_s]
      let v := List.ofFn (msbDigit k i.val ⟨s, hs'⟩); have hv : v.length = i.val := by simp [v]
      have hnot_v : ¬ ∃ idx : Fin (k ^ i.val), idx.val < s ∧
          v = List.ofFn (msbDigit k i.val idx) := by
        rintro ⟨idx, hlt, heq⟩
        have := congrArg Fin.val (list_ofFn_msbDigit_inj heq); dsimp at this; omega
      have hcfg_v : partialL s v = cfg₀ v := by
        dsimp [partialL]; simp only [hv, ite_true, hnot_v, ite_false]
      have hcfg_ch : ∀ j : Fin k, partialL s (v ++ [j]) = ∅ := fun j ↦ by
        have hlen : (v ++ [j]).length = i.val + 1 := by simp [hv]
        have hne : (v ++ [j]).length ≠ i.val := by omega
        have hnot_c : ¬ ∃ idx : Fin (k ^ i.val), idx.val < s ∧ ∃ b : Fin k,
            v ++ [j] = List.ofFn (msbDigit k i.val idx) ++ [b] := by
          rintro ⟨idx, hlt, b, heq⟩
          have hdrop := congrArg List.dropLast heq; simp only [List.dropLast_concat] at hdrop
          have := congrArg Fin.val (list_ofFn_msbDigit_inj hdrop); dsimp at this; omega
        dsimp [partialL]; simp only [hne, ite_false]
        simp only [hlen, ite_true, hnot_c, ite_false]
      obtain ⟨hleg_v, hrun_v0, hrun_vc, hrun_vo⟩ :=
        vertexMoves_legal_and_run w i v hv (partialL s) hcfg_v hcfg_ch
      refine ⟨⟨hleg_s, hleg_v⟩, funext fun u ↦ ?_⟩
      by_cases huv : u = v
      · rw [huv, hrun_v0]; dsimp [partialL]
        have hex : ∃ idx : Fin (k ^ i.val), idx.val < s + 1 ∧
            v = List.ofFn (msbDigit k i.val idx) := ⟨⟨s, hs'⟩, Nat.lt_succ_self s, rfl⟩
        simp only [hv, ite_true, hex]
      · by_cases hch : ∃ j : Fin k, u = v ++ [j]
        · obtain ⟨j, rfl⟩ := hch; rw [hrun_vc j]
          have hlen : (v ++ [j]).length = i.val + 1 := by simp [hv]
          have hne : (v ++ [j]).length ≠ i.val := by omega
          have hex : ∃ idx : Fin (k ^ i.val), idx.val < s + 1 ∧ ∃ b : Fin k,
              v ++ [j] = List.ofFn (msbDigit k i.val idx) ++ [b] :=
            ⟨⟨s, hs'⟩, Nat.lt_succ_self s, j, rfl⟩
          dsimp [partialL]; simp only [hne, ite_false]; simp only [hlen, ite_true, hex]
        · rw [hrun_vo u huv (fun j heq ↦ hch ⟨j, heq⟩)]; dsimp [partialL]
          by_cases hum : u.length = i.val
          · simp only [hum, ite_true, exists_lt_succ_of_ne hs' huv]
          · simp only [hum, ite_false]
            by_cases hum1 : u.length = i.val + 1
            · simp only [hum1, ite_true, exists_child_lt_succ_of_ne hs' hch]
            · simp [hum1]
  have hfull := htake (k ^ i.val) le_rfl
  rw [List.take_of_length_le (by simp)] at hfull; rw [layerMoves_def]
  refine ⟨hfull.1, hfull.2.trans (funext fun u ↦ ?_)⟩
  dsimp [partialL]
  by_cases hum : u.length = i.val
  · obtain ⟨idx, hidx⟩ := exists_idx_of_length_eq hum
    have hex : ∃ idx' : Fin (k ^ i.val), idx'.val < k ^ i.val ∧
        u = List.ofFn (msbDigit k i.val idx') := ⟨idx, idx.isLt, hidx⟩
    simp only [hum, ite_true, hex]; simp [stageConfig, show u.length ≠ i.val + 1 by omega]
  · simp only [hum, ite_false]
    by_cases hum1 : u.length = i.val + 1
    · obtain ⟨idx, a, hu_eq⟩ := exists_parent_child_of_length_succ hum1
      have hex : ∃ idx' : Fin (k ^ i.val), idx'.val < k ^ i.val ∧ ∃ j : Fin k,
          u = List.ofFn (msbDigit k i.val idx') ++ [j] := ⟨idx, idx.isLt, a, hu_eq⟩
      simp only [hum1, ite_true, hex]
    · simp [hum1, stageConfig]

/-- Proposition (`prop:GeneralUnbundlingOperation`, general prefix): executing layers
`0 .. n' - 1` of `permStrategy k n w` (`n' ≤ n`) from `initLabeledConfig k n` is legal, puts all
chips `c` matching `v` on digits `w 0, ..., w (n' - 1)` onto each vertex `v` of length `n'`, and
leaves all other vertices empty. -/
theorem runLabeledSeq_permStrategy_prefix {k n n' : ℕ} (w : Equiv.Perm (Fin n)) (hn' : n' ≤ n) :
    let L := ((List.finRange n).take n').flatMap (layerMoves k n w)
    IsLegalLabeledSeq (initLabeledConfig k n) L ∧
      (∀ (v : List (Fin k)) (hv : v.length = n'),
        runLabeledSeq (initLabeledConfig k n) L v =
          Finset.univ.filter fun c : Fin (k ^ n) ↦
            ∀ q : Fin n', msbDigit k n c (w ⟨q.val, lt_of_lt_of_le q.isLt hn'⟩) = v[q.val]) ∧
      (∀ v : List (Fin k), v.length ≠ n' →
        runLabeledSeq (initLabeledConfig k n) L v = ∅) := by
  have htake : ∀ m : ℕ, (hm : m ≤ n) →
      IsLegalLabeledSeq (initLabeledConfig k n)
          (((List.finRange n).take m).flatMap (layerMoves k n w)) ∧
        runLabeledSeq (initLabeledConfig k n)
          (((List.finRange n).take m).flatMap (layerMoves k n w)) = stageConfig k n m hm w := by
    intro m hm; induction m with
    | zero =>
      simp only [List.take_zero, List.flatMap_nil, isLegalLabeledSeq_nil, runLabeledSeq_nil,
        true_and]
      funext v; by_cases hv : v = []
      · subst hv; have hlen : ([] : List (Fin k)).length = 0 := rfl; simp [stageConfig, hlen]
      · simp [stageConfig, hv,
          show v.length ≠ 0 from fun h ↦ hv (List.eq_nil_of_length_eq_zero h)]
    | succ m ih =>
      have hm' : m < n := hm; obtain ⟨hleg_m, hrun_m⟩ := ih (Nat.le_of_lt hm')
      rw [list_take_succ_finRange hm', List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, isLegalLabeledSeq_append, runLabeledSeq_append, hrun_m]
      obtain ⟨hleg_i, hrun_i⟩ := layerMoves_legal_and_run w (⟨m, hm'⟩ : Fin n)
      exact ⟨⟨hleg_m, hleg_i⟩, hrun_i⟩
  obtain ⟨hleg, hrun⟩ := htake n' hn'
  refine ⟨hleg, fun v hv ↦ ?_, fun v hv ↦ ?_⟩ <;> (rw [hrun]; simp [stageConfig, hv])

/-- Legality of the full permutation-based strategy `permStrategy k n w` from
`initLabeledConfig k n`. -/
theorem permStrategy_isLegal (k n : ℕ) (w : Equiv.Perm (Fin n)) :
    IsLegalLabeledSeq (initLabeledConfig k n) (permStrategy k n w) := by
  have h := (runLabeledSeq_permStrategy_prefix (k := k) w (le_refl n)).1
  rwa [List.take_of_length_le (by simp), ← permStrategy_def] at h

/-- Proposition (`prop:GeneralUnbundlingOperation`, leaf case): after executing
`permStrategy k n w`, each leaf `List.ofFn t` (`t : Fin n → Fin k`) holds
`{stablePerm k n w (msbDigitEquiv k n t)}`. -/
theorem runLabeledSeq_permStrategy_leaf (k n : ℕ) (w : Equiv.Perm (Fin n))
    (t : Fin n → Fin k) :
    runLabeledSeq (initLabeledConfig k n) (permStrategy k n w) (List.ofFn t) =
      {stablePerm k n w (msbDigitEquiv k n t)} := by
  have h := (runLabeledSeq_permStrategy_prefix (k := k) w (le_refl n)).2.1 (List.ofFn t) (by simp)
  rw [List.take_of_length_le (by simp), ← permStrategy_def] at h
  rw [h]; ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.getElem_ofFn,
    Finset.mem_singleton]
  refine ⟨fun hq ↦ ?_, fun hq q ↦ by subst hq; simp⟩
  apply (stablePerm k n w).symm.injective; rw [Equiv.symm_apply_apply]
  apply msbDigit_injective k n; funext q
  rw [msbDigit_stablePerm_symm, msbDigit_msbDigitEquiv]; exact hq q

/-- Proposition (`prop:GeneralUnbundlingOperation`, non-leaf case): after executing
`permStrategy k n w`, every vertex `v` of length `≠ n` holds `∅`. -/
theorem runLabeledSeq_permStrategy_nonleaf (k n : ℕ) (w : Equiv.Perm (Fin n))
    {v : List (Fin k)} (hv : v.length ≠ n) :
    runLabeledSeq (initLabeledConfig k n) (permStrategy k n w) v = ∅ := by
  have h := (runLabeledSeq_permStrategy_prefix (k := k) w (le_refl n)).2.2 v hv
  rwa [List.take_of_length_le (by simp), ← permStrategy_def] at h

/-- For `2 ≤ k`, `permStrategy k n w` reaches a stable labeled configuration. -/
theorem isStableLabeled_runLabeledSeq_permStrategy {k n : ℕ} (hk : 2 ≤ k)
    (w : Equiv.Perm (Fin n)) :
    IsStableLabeled (runLabeledSeq (initLabeledConfig k n) (permStrategy k n w)) := by
  rw [isStableLabeled_iff]; intro v
  by_cases hv : v.length = n
  · let t : Fin n → Fin k := fun q ↦ v[q.val]'(by omega)
    have hvt : v = List.ofFn t := List.ext_getElem (by simp [hv]) fun i hi _ ↦ by simp [t]
    rw [hvt, runLabeledSeq_permStrategy_leaf, Finset.card_singleton]; omega
  · rw [runLabeledSeq_permStrategy_nonleaf k n w hv, Finset.card_empty]; omega

/-- The permutation `w = 132 ∈ S_3` (`0 ↦ 0, 1 ↦ 2, 2 ↦ 1`) from Example 3 (`ex:F132`). -/
def w132 : Equiv.Perm (Fin 3) := Equiv.swap 1 2

theorem w132_def : w132 = Equiv.swap (1 : Fin 3) 2 := by rfl

private lemma msbDigit_2_3_eq {c : Fin 8} (b₀ b₁ b₂ : Fin 2)
    (hc : c.val = 4 * b₀.val + 2 * b₁.val + b₂.val) :
    msbDigit 2 3 c 0 = b₀ ∧ msbDigit 2 3 c 1 = b₁ ∧ msbDigit 2 3 c 2 = b₂ := by
  let f : Fin 3 → Fin 2 := ![b₀, b₁, b₂]
  have heq : msbDigit 2 3 c = f := (msbDigit_eq_iff 2 3 c f).mpr
    (Fin.ext (by rw [val_msbDigitEquiv, Fin.sum_univ_three]; dsimp [f]; omega)).symm
  exact ⟨congrFun heq 0, congrFun heq 1, congrFun heq 2⟩

/-- Example 3 (`ex:F132`, `fig:132strategy`): on `k = 2, n = 3` with `w = 132`,
`permStrategy 2 3 w132` is legal, matches the intermediate configurations in Figure 3(b)–(c) after
layers 1 and 2, reaches the stable configuration `(0, 2, 1, 3, 4, 6, 5, 7)` at the leaves
(Figure 3(d)), and satisfies
`(List.finRange 8).map (fun i ↦ (stablePerm 2 3 w132 i).val) = [0, 2, 1, 3, 4, 6, 5, 7]`. -/
theorem example3_F132 :
    IsLegalLabeledSeq (initLabeledConfig 2 3) (permStrategy 2 3 w132) ∧
    (let cfg1 := runLabeledSeq (initLabeledConfig 2 3)
        (((List.finRange 3).take 1).flatMap (layerMoves 2 3 w132));
      cfg1 [0] = {0, 1, 2, 3} ∧ cfg1 [1] = {4, 5, 6, 7} ∧
        ∀ v : List (Fin 2), v.length ≠ 1 → cfg1 v = ∅) ∧
    (let cfg2 := runLabeledSeq (initLabeledConfig 2 3)
        (((List.finRange 3).take 2).flatMap (layerMoves 2 3 w132));
      cfg2 [0, 0] = {0, 2} ∧ cfg2 [0, 1] = {1, 3} ∧
        cfg2 [1, 0] = {4, 6} ∧ cfg2 [1, 1] = {5, 7} ∧
        ∀ v : List (Fin 2), v.length ≠ 2 → cfg2 v = ∅) ∧
    IsStableLabeled (runLabeledSeq (initLabeledConfig 2 3) (permStrategy 2 3 w132)) ∧
    (let cfg3 := runLabeledSeq (initLabeledConfig 2 3) (permStrategy 2 3 w132);
      cfg3 [0, 0, 0] = {0} ∧ cfg3 [0, 0, 1] = {2} ∧
        cfg3 [0, 1, 0] = {1} ∧ cfg3 [0, 1, 1] = {3} ∧
        cfg3 [1, 0, 0] = {4} ∧ cfg3 [1, 0, 1] = {6} ∧
        cfg3 [1, 1, 0] = {5} ∧ cfg3 [1, 1, 1] = {7}) ∧
    (List.finRange 8).map (fun i ↦ (stablePerm 2 3 w132 i).val) = [0, 2, 1, 3, 4, 6, 5, 7] := by
  have hm : ∀ c : Fin 8, msbDigit 2 3 c 0 = ⟨c.val / 4, by omega⟩ ∧
      msbDigit 2 3 c 1 = ⟨(c.val / 2) % 2, by omega⟩ ∧
      msbDigit 2 3 c 2 = ⟨c.val % 2, by omega⟩ := fun c ↦ msbDigit_2_3_eq _ _ _ (by dsimp; omega)
  have h1 := runLabeledSeq_permStrategy_prefix (k := 2) (n := 3) w132 (n' := 1) (by decide)
  have h2 := runLabeledSeq_permStrategy_prefix (k := 2) (n := 3) w132 (n' := 2) (by decide)
  have h3 := runLabeledSeq_permStrategy_prefix (k := 2) (n := 3) w132 (n' := 3) le_rfl
  rw [List.take_of_length_le (by simp), ← permStrategy_def] at h3
  have hcfg1 : ∀ b₀ S, (∀ c, c ∈ S ↔ msbDigit 2 3 c 0 = b₀) → runLabeledSeq
      (initLabeledConfig 2 3) (((List.finRange 3).take 1).flatMap (layerMoves 2 3 w132)) [b₀] =
      S := fun b₀ S hS ↦ by
    rw [h1.2.1 [b₀] rfl]; ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.forall_fin_one, Fin.val_zero, hS]
    rfl
  have hcfg2 : ∀ b₀ b₁ S, (∀ c, c ∈ S ↔ msbDigit 2 3 c 0 = b₀ ∧ msbDigit 2 3 c 2 = b₁) →
      runLabeledSeq (initLabeledConfig 2 3)
        (((List.finRange 3).take 2).flatMap (layerMoves 2 3 w132)) [b₀, b₁] = S :=
    fun b₀ b₁ S hS ↦ by
      rw [h2.2.1 [b₀, b₁] rfl]; ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.forall_fin_two, Fin.val_zero,
        Fin.val_one, hS]; rfl
  have hcfg3 : ∀ b₀ b₁ b₂ c₀, msbDigit 2 3 c₀ 0 = b₀ → msbDigit 2 3 c₀ 2 = b₁ →
      msbDigit 2 3 c₀ 1 = b₂ →
      runLabeledSeq (initLabeledConfig 2 3) (permStrategy 2 3 w132) [b₀, b₁, b₂] = {c₀} := by
    intro b₀ b₁ b₂ c₀ h0 h1' h2'; rw [h3.2.1 [b₀, b₁, b₂] rfl]; ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.forall_fin_succ,
      Fin.forall_fin_zero, and_true, Fin.val_zero, Fin.val_succ, Finset.mem_singleton]
    refine ⟨fun ⟨hc0, hc2, hc1⟩ ↦ msbDigit_injective 2 3 (funext fun j ↦ by
      fin_cases j <;> [exact hc0.trans h0.symm; exact hc1.trans h2'.symm;
        exact hc2.trans h1'.symm]), fun h ↦ h ▸ ⟨h0, h1', h2'⟩⟩
  have hsp : ∀ i c₀ : Fin 8,
      (c₀.val / 4 = i.val / 4 ∧ c₀.val % 2 = (i.val / 2) % 2 ∧ (c₀.val / 2) % 2 = i.val % 2) →
      stablePerm 2 3 w132 i = c₀ := fun i c₀ ⟨h0, h1', h2'⟩ ↦ by
    apply msbDigit_injective 2 3; funext j; rw [msbDigit_stablePerm]
    have hsym : ∀ a b : Fin 3, w132.symm a = b → msbDigit 2 3 c₀ a = msbDigit 2 3 i b →
        msbDigit 2 3 i (w132.symm a) = msbDigit 2 3 c₀ a := fun _ _ ha hb ↦ ha ▸ hb.symm
    fin_cases j
    · exact hsym 0 0 (by rw [w132_def]; decide)
        (by rw [(hm c₀).1, (hm i).1]; exact Fin.ext h0)
    · exact hsym 1 2 (by rw [w132_def]; decide)
        (by rw [(hm c₀).2.1, (hm i).2.2]; exact Fin.ext h2')
    · exact hsym 2 1 (by rw [w132_def]; decide)
        (by rw [(hm c₀).2.2, (hm i).2.1]; exact Fin.ext h1')
  have hfr : List.finRange 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  have hperm_vals :
      (List.finRange 8).map (fun i ↦ (stablePerm 2 3 w132 i).val) = [0, 2, 1, 3, 4, 6, 5, 7] := by
    rw [hfr]; simp only [List.map_cons, List.map_nil]
    rw [hsp 0 0 (by decide), hsp 1 2 (by decide), hsp 2 1 (by decide), hsp 3 3 (by decide),
      hsp 4 4 (by decide), hsp 5 6 (by decide), hsp 6 5 (by decide), hsp 7 7 (by decide)]
    decide
  exact ⟨permStrategy_isLegal 2 3 w132,
    ⟨hcfg1 0 _ fun c ↦ by fin_cases c <;> simp [(hm _).1],
     hcfg1 1 _ fun c ↦ by fin_cases c <;> simp [(hm _).1], h1.2.2⟩,
    ⟨hcfg2 0 0 _ fun c ↦ by fin_cases c <;> simp [(hm _).1, (hm _).2.2],
     hcfg2 0 1 _ fun c ↦ by fin_cases c <;> simp [(hm _).1, (hm _).2.2],
     hcfg2 1 0 _ fun c ↦ by fin_cases c <;> simp [(hm _).1, (hm _).2.2],
     hcfg2 1 1 _ fun c ↦ by fin_cases c <;> simp [(hm _).1, (hm _).2.2], h2.2.2⟩,
    isStableLabeled_runLabeledSeq_permStrategy le_rfl w132,
    ⟨hcfg3 0 0 0 0 (hm 0).1 (hm 0).2.2 (hm 0).2.1, hcfg3 0 0 1 2 (hm 2).1 (hm 2).2.2 (hm 2).2.1,
     hcfg3 0 1 0 1 (hm 1).1 (hm 1).2.2 (hm 1).2.1, hcfg3 0 1 1 3 (hm 3).1 (hm 3).2.2 (hm 3).2.1,
     hcfg3 1 0 0 4 (hm 4).1 (hm 4).2.2 (hm 4).2.1, hcfg3 1 0 1 6 (hm 6).1 (hm 6).2.2 (hm 6).2.1,
     hcfg3 1 1 0 5 (hm 5).1 (hm 5).2.2 (hm 5).2.1, hcfg3 1 1 1 7 (hm 7).1 (hm 7).2.2 (hm 7).2.1⟩,
    hperm_vals⟩

end GeneralUnbundling

/-! ### 4. Final Positions, Lexicographic Order, Injectivity, and Pattern Containment -/

section FinalPositionsAndOrder

private def fiberStabEquiv {k n : ℕ} (a : Fin n → Fin k) :
    {g : Equiv.Perm (Fin n) // a ∘ g = a} ≃ Π d : Fin k, Equiv.Perm {i : Fin n // a i = d} where
  toFun g d :=
    { toFun := fun ⟨i, hi⟩ ↦ ⟨g.1 i, (congrFun g.2 i).trans hi⟩
      invFun := fun ⟨i, hi⟩ ↦ ⟨g.1.symm i, by
        have h := congrFun g.2 (g.1.symm i)
        simp only [Function.comp_apply, Equiv.apply_symm_apply] at h; exact h.symm.trans hi⟩
      left_inv := fun ⟨i, _⟩ ↦ Subtype.ext (g.1.symm_apply_apply i)
      right_inv := fun ⟨i, _⟩ ↦ Subtype.ext (g.1.apply_symm_apply i) }
  invFun π :=
    ⟨{ toFun := fun i ↦ (π (a i) ⟨i, rfl⟩).1
       invFun := fun i ↦ ((π (a i)).symm ⟨i, rfl⟩).1
       left_inv := fun i ↦ by
         have hpi : ∀ {d₁ d₂ : Fin k} (hd : d₁ = d₂) (x : {j // a j = d₁}),
             ((π d₁).symm x).1 = ((π d₂).symm ⟨x.1, hd ▸ x.2⟩).1 := by
           rintro d₁ _ rfl _; rfl
         dsimp only; rw [hpi (π (a i) ⟨i, rfl⟩).2 ⟨(π (a i) ⟨i, rfl⟩).1, rfl⟩]; simp
       right_inv := fun i ↦ by
         have hpi : ∀ {d₁ d₂ : Fin k} (hd : d₁ = d₂) (x : {j // a j = d₁}),
             (π d₁ x).1 = (π d₂ ⟨x.1, hd ▸ x.2⟩).1 := by
           rintro d₁ _ rfl _; rfl
         dsimp only
         rw [hpi ((π (a i)).symm ⟨i, rfl⟩).2 ⟨((π (a i)).symm ⟨i, rfl⟩).1, rfl⟩]; simp },
     funext fun i ↦ (π (a i) ⟨i, rfl⟩).2⟩
  left_inv g := Subtype.ext (Equiv.ext fun i ↦ rfl)
  right_inv π := funext fun d ↦ Equiv.ext fun ⟨i, hi⟩ ↦ Subtype.ext <| by
    have hpi : ∀ {d₁ d₂ : Fin k} (hd : d₁ = d₂) (h1 : a i = d₁) (h2 : a i = d₂),
        (π d₁ ⟨i, h1⟩).1 = (π d₂ ⟨i, h2⟩).1 := by rintro d₁ _ rfl _ _; rfl
    exact hpi hi rfl hi

/-- Proposition (Section 3, multinomial final positions): for a fixed chip `c : Fin (k ^ n)` with
base-`k` digit frequencies `freq d = #{i : Fin n | msbDigit k n c i = d}`, the number of distinct
terminal positions `(stablePerm k n w).symm c` across all `w ∈ S_n` equals the multinomial
coefficient `Nat.multinomial Finset.univ freq`. -/
theorem card_image_stablePerm_symm (k n : ℕ) (c : Fin (k ^ n)) :
    let freq : Fin k → ℕ :=
      fun d ↦ (Finset.univ.filter fun i : Fin n ↦ msbDigit k n c i = d).card
    (Finset.univ.image fun w : Equiv.Perm (Fin n) ↦ (stablePerm k n w).symm c).card =
      Nat.multinomial Finset.univ freq := by
  intro freq
  let a : Fin n → Fin k := msbDigit k n c
  let S : Finset (Fin n → Fin k) := Finset.univ.image fun w : Equiv.Perm (Fin n) ↦ a ∘ w
  have himg : (Finset.univ.image fun w : Equiv.Perm (Fin n) ↦ (stablePerm k n w).symm c).card =
      S.card := by
    rw [← Finset.card_image_of_injective _ (msbDigit_injective k n), Finset.image_image]
    exact congrArg Finset.card
      (Finset.image_congr fun w _ ↦ funext fun i ↦ msbDigit_stablePerm_symm k n w c i)
  have hstab_card : Fintype.card {g : Equiv.Perm (Fin n) // a ∘ g = a} =
      ∏ d : Fin k, Nat.factorial (freq d) := by
    rw [Fintype.card_congr (fiberStabEquiv a), Fintype.card_pi]
    exact Finset.prod_congr rfl fun d _ ↦ by rw [Fintype.card_perm, Fintype.card_subtype]
  have hfib_card : ∀ f ∈ S,
      (Finset.univ.filter fun w : Equiv.Perm (Fin n) ↦ a ∘ w = f).card =
        ∏ d : Fin k, Nat.factorial (freq d) := fun f hf ↦ by
    rcases Finset.mem_image.mp hf with ⟨w₀, _, rfl⟩
    let e : {w : Equiv.Perm (Fin n) // a ∘ w = a ∘ w₀} ≃
        {g : Equiv.Perm (Fin n) // a ∘ g = a} :=
      { toFun := fun ⟨w, hw⟩ ↦ ⟨w * w₀⁻¹, funext fun x ↦ by
          simpa [Equiv.Perm.mul_apply] using congrFun hw (w₀.symm x)⟩
        invFun := fun ⟨g, hg⟩ ↦ ⟨g * w₀, funext fun x ↦ by
          simpa [Equiv.Perm.mul_apply] using congrFun hg (w₀ x)⟩
        left_inv := fun ⟨w, _⟩ ↦ Subtype.ext (inv_mul_cancel_right w w₀)
        right_inv := fun ⟨g, _⟩ ↦ Subtype.ext (mul_inv_cancel_right g w₀) }
    rw [← Fintype.card_subtype, Fintype.card_congr e, hstab_card]
  have hsum_perm : n.factorial = S.card * ∏ d : Fin k, Nat.factorial (freq d) := by
    have h1 : (Finset.univ : Finset (Equiv.Perm (Fin n))).card = n.factorial := by
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    have hfib := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))
      (f := fun w : Equiv.Perm (Fin n) ↦ a ∘ ⇑w) (t := S) (fun w _ ↦ by simp [S])
    rwa [h1, Finset.sum_congr rfl hfib_card, Finset.sum_const, smul_eq_mul] at hfib
  have hsum_freq : ∑ d : Fin k, freq d = n := by
    rw [← Finset.card_fin n]
    exact (Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (f := a) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)).symm
  have hspec := Nat.multinomial_spec Finset.univ freq
  rw [hsum_freq, hsum_perm, mul_comm S.card _] at hspec
  exact himg.trans
    (Nat.mul_left_cancel (Finset.prod_pos fun d _ ↦ Nat.factorial_pos _) hspec).symm

/-- Example (Section 3, second vertex): for `2 ≤ k`, `1 ≤ n`, and `w ∈ S_n`, the chip landing at
the second vertex `v₂ = 1` (`0...01`) has label `k ^ (n - 1 - (w (n - 1)).val)`. -/
theorem val_stablePerm_secondVertex {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    (w : Equiv.Perm (Fin n)) :
    let v₂ : Fin (k ^ n) := ⟨1, Nat.one_lt_pow (by omega) (by omega)⟩
    (stablePerm k n w v₂).val = k ^ (n - 1 - (w ⟨n - 1, by omega⟩).val) := by
  intro v₂
  let f : Fin n → Fin k := fun i ↦ if i.val = n - 1 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hf_val : (msbDigitEquiv k n f).val = 1 := by
    rw [val_msbDigitEquiv, Finset.sum_eq_single ⟨n - 1, by omega⟩]
    · simp [f]
    · intro i _ hi; simp [f, show i.val ≠ n - 1 from fun h ↦ hi (Fin.ext h)]
    · simp
  have hv₂ : msbDigit k n v₂ = f := (msbDigit_eq_iff k n v₂ f).mpr (Fin.ext hf_val).symm
  rw [val_eq_sum_msbDigit, Finset.sum_eq_single (w ⟨n - 1, by omega⟩)]
  · rw [msbDigit_stablePerm, Equiv.symm_apply_apply, hv₂]; simp [f]
  · intro j _ hj; rw [msbDigit_stablePerm, hv₂]
    simp [f, show (w.symm j).val ≠ n - 1 from
      fun h ↦ hj ((Equiv.eq_symm_apply w).mp (Fin.ext h).symm).symm]
  · simp

/-- Explicit `B`-bijection examples and remark from Section 3 (`revComplementPerm`):
`B(1243) = 2134`, `2341 < 3214` while `B(3214) < B(2341)`, and `2341 < 4321` while
`B(2341) < B(4321)`. -/
theorem example_revComplementPerm :
    let w1243 : Equiv.Perm (Fin 4) := Equiv.swap 2 3
    let w2134 : Equiv.Perm (Fin 4) := Equiv.swap 0 1
    let w2341 : Equiv.Perm (Fin 4) :=
      { toFun := ![1, 2, 3, 0], invFun := ![3, 0, 1, 2],
        left_inv := fun i ↦ by fin_cases i <;> rfl,
        right_inv := fun i ↦ by fin_cases i <;> rfl }
    let w3214 : Equiv.Perm (Fin 4) := Equiv.swap 0 2
    let w4321 : Equiv.Perm (Fin 4) := Fin.revPerm
    revComplementPerm w1243 = w2134 ∧
    (toLex (⇑w2341) < toLex (⇑w3214) ∧
      toLex (⇑(revComplementPerm w3214)) < toLex (⇑(revComplementPerm w2341))) ∧
    (toLex (⇑w2341) < toLex (⇑w4321) ∧
      toLex (⇑(revComplementPerm w2341)) < toLex (⇑(revComplementPerm w4321))) := by
  intro w1243 w2134 w2341 w3214 w4321
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · ext i; rw [revComplementPerm_apply]; fin_cases i <;> decide
  · exact ⟨0, fun j hj ↦ (Nat.not_lt_zero _ hj).elim, by decide⟩
  · refine ⟨0, fun j hj ↦ (Nat.not_lt_zero _ hj).elim, ?_⟩
    change revComplementPerm w3214 0 < revComplementPerm w2341 0
    rw [revComplementPerm_apply, revComplementPerm_apply]; decide
  · exact ⟨0, fun j hj ↦ (Nat.not_lt_zero _ hj).elim, by decide⟩
  · refine ⟨1, fun j hj ↦ ?_, ?_⟩
    · obtain rfl : j = 0 := Fin.ext (Nat.lt_one_iff.mp hj)
      change revComplementPerm w2341 0 = revComplementPerm w4321 0
      rw [revComplementPerm_apply, revComplementPerm_apply]; decide
    · change revComplementPerm w2341 1 < revComplementPerm w4321 1
      rw [revComplementPerm_apply, revComplementPerm_apply]; decide

private lemma lex_stablePerm_lt_of_revComplement {k n : ℕ} (hk : 2 ≤ k)
    {u u' : Equiv.Perm (Fin n)}
    (hB : toLex (⇑(revComplementPerm u)) < toLex (⇑(revComplementPerm u'))) :
    toLex (⇑(stablePerm k n u)) < toLex (⇑(stablePerm k n u')) := by
  obtain ⟨i₀, hprefB, hltB⟩ :=
    (show Pi.Lex (· < ·) (· < ·) (⇑(revComplementPerm u)) (⇑(revComplementPerm u')) from hB)
  let m₀ : Fin n := Fin.rev i₀
  have hagree : ∀ m : Fin n, m₀ < m → u m = u' m := fun m hm ↦ by
    have hrev : Fin.rev m < i₀ := by
      have hm' : m₀.val < m.val := hm
      rw [Fin.lt_def, Fin.val_rev]; change (Fin.rev i₀).val < m.val at hm'
      rw [Fin.val_rev] at hm'; omega
    have heq := hprefB (Fin.rev m) hrev
    simp only [revComplementPerm_apply, Fin.rev_rev] at heq; exact Fin.rev_inj.mp heq
  have hm0_lt : u' m₀ < u m₀ := by
    simp only [revComplementPerm_apply] at hltB; exact Fin.rev_lt_rev.mp hltB
  let z : Fin k := ⟨0, by omega⟩
  let tStar : Fin n → Fin k := fun m ↦ if m = m₀ then ⟨1, by omega⟩ else z
  let vStar : Fin (k ^ n) := msbDigitEquiv k n tStar
  refine ⟨vStar, fun v hv ↦ ?_, ?_⟩
  · have hv_lex : toLex (msbDigit k n v) < toLex tStar := by
      have h := lt_iff_lex_msbDigit.mp hv
      rwa [show msbDigit k n vStar = tStar from funext fun m ↦ msbDigit_msbDigitEquiv k n tStar m]
        at h
    obtain ⟨m, hpm, hltm⟩ := (show Pi.Lex (· < ·) (· < ·) (msbDigit k n v) tStar from hv_lex)
    have hm_eq : m = m₀ := by
      by_contra hne; have h0 : tStar m = z := by simp [tStar, hne]
      rw [h0] at hltm; exact Nat.not_lt_zero _ hltm
    subst hm_eq
    have hzero : ∀ j : Fin n, j ≤ m₀ → msbDigit k n v j = z := fun j hj ↦ by
      rcases lt_or_eq_of_le hj with hlt | hjm
      · rw [hpm j hlt]; simp [tStar, ne_of_lt hlt]
      · have ht1 : (tStar m₀).val = 1 := by simp [tStar]
        have hlt1 : (msbDigit k n v m₀).val < 1 := ht1 ▸ hltm
        rw [hjm]; exact Fin.ext (by change (msbDigit k n v m₀).val = 0; omega)
    change stablePerm k n u v = stablePerm k n u' v
    apply msbDigit_injective k n; funext j; rw [msbDigit_stablePerm, msbDigit_stablePerm]
    by_cases hu : m₀ < u.symm j
    · have heq : u' (u.symm j) = j := (hagree (u.symm j) hu).symm.trans (u.apply_symm_apply j)
      rw [(Equiv.symm_apply_eq u').mpr heq.symm]
    · have hu' : u'.symm j ≤ m₀ := by
        by_contra hgt; have hgt' : m₀ < u'.symm j := not_le.mp hgt
        have heq : u (u'.symm j) = j := (hagree (u'.symm j) hgt').trans (u'.apply_symm_apply j)
        exact hu (((Equiv.symm_apply_eq u).mpr heq.symm) ▸ hgt')
      rw [hzero (u.symm j) (not_lt.mp hu), hzero (u'.symm j) hu']
  · have hval : ∀ w : Equiv.Perm (Fin n),
        (stablePerm k n w vStar).val = k ^ (n - 1 - (w m₀).val) := fun w ↦ by
      rw [val_eq_sum_msbDigit, Finset.sum_eq_single (w m₀)]
      · rw [msbDigit_stablePerm, Equiv.symm_apply_apply, msbDigit_msbDigitEquiv]; simp [tStar]
      · intro j _ hj; rw [msbDigit_stablePerm, msbDigit_msbDigitEquiv]
        simp [tStar, z,
          show w.symm j ≠ m₀ from fun h ↦ hj ((Equiv.eq_symm_apply w).mp h.symm).symm]
      · simp
    change (stablePerm k n u vStar).val < (stablePerm k n u' vStar).val
    rw [hval u, hval u']; refine Nat.pow_lt_pow_right (by omega : 1 < k) ?_
    have h1 : (u' m₀).val < (u m₀).val := hm0_lt; have h2 : (u m₀).val < n := (u m₀).isLt; omega

/-- Theorem (`thm:LexicoGraphicOrder`, §3): for `2 ≤ k` and `w, w' ∈ S_n`, the stable
configuration `stablePerm k n w` is lexicographically earlier than `stablePerm k n w'` if and only
if `revComplementPerm w` (`B(w)`) is lexicographically earlier than `revComplementPerm w'`. -/
theorem lex_stablePerm_lt_iff {k n : ℕ} (hk : 2 ≤ k) (w w' : Equiv.Perm (Fin n)) :
    toLex (⇑(stablePerm k n w)) < toLex (⇑(stablePerm k n w')) ↔
      toLex (⇑(revComplementPerm w)) < toLex (⇑(revComplementPerm w')) := by
  refine ⟨fun hS ↦ ?_, lex_stablePerm_lt_of_revComplement hk⟩
  rcases lt_trichotomy (toLex (⇑(revComplementPerm w))) (toLex (⇑(revComplementPerm w'))) with
    h | h | h
  · exact h
  · have heq : w = w' := (revComplementPerm_bijective n).injective
      (DFunLike.coe_injective ((toLex (α := Fin n → Fin n)).injective h))
    subst heq; exact absurd hS (lt_irrefl _)
  · exact absurd (hS.trans (lex_stablePerm_lt_of_revComplement hk h)) (lt_irrefl _)

private lemma msbDigit_2_4_apply (c : Fin 16) (j : Fin 4) :
    msbDigit 2 4 c j = ![⟨c.val / 8, by omega⟩, ⟨(c.val / 4) % 2, by omega⟩,
      ⟨(c.val / 2) % 2, by omega⟩, ⟨c.val % 2, by omega⟩] j := by
  let f : Fin 4 → Fin 2 := ![⟨c.val / 8, by omega⟩, ⟨(c.val / 4) % 2, by omega⟩,
    ⟨(c.val / 2) % 2, by omega⟩, ⟨c.val % 2, by omega⟩]
  exact congrFun ((msbDigit_eq_iff 2 4 c f).mpr
    (Fin.ext (by rw [val_msbDigitEquiv, Fin.sum_univ_four]; dsimp [f]; omega)).symm) j

/-- Example (Section 3, `k = 2, n = 4`): `stablePerm 2 4` for `3214` starts with `(0, 1, 8, 9)`
while for `2341` it starts with `(0, 8, 1, 9)`, matching `B(3214) < B(2341)`. -/
theorem example_lex_order_binary_four :
    let w2341 : Equiv.Perm (Fin 4) :=
      { toFun := ![1, 2, 3, 0], invFun := ![3, 0, 1, 2],
        left_inv := fun i ↦ by fin_cases i <;> rfl,
        right_inv := fun i ↦ by fin_cases i <;> rfl }
    let w3214 : Equiv.Perm (Fin 4) := Equiv.swap 0 2
    (List.finRange 4).map (fun i ↦ (stablePerm 2 4 w3214 ⟨i.val, by omega⟩).val) = [0, 1, 8, 9] ∧
    (List.finRange 4).map (fun i ↦ (stablePerm 2 4 w2341 ⟨i.val, by omega⟩).val) = [0, 8, 1, 9] ∧
    toLex (⇑(revComplementPerm w3214)) < toLex (⇑(revComplementPerm w2341)) ∧
    toLex (⇑(stablePerm 2 4 w3214)) < toLex (⇑(stablePerm 2 4 w2341)) := by
  intro w2341 w3214
  have hB := example_revComplementPerm.2.1.2
  have hS := (lex_stablePerm_lt_iff le_rfl w3214 w2341).mpr hB
  have hval : ∀ (w : Equiv.Perm (Fin 4)) (p : Fin 4 → Fin 4), (∀ j, w.symm j = p j) →
      ∀ i c₀ : Fin 16, (∀ j, msbDigit 2 4 i (p j) = msbDigit 2 4 c₀ j) →
      (stablePerm 2 4 w i).val = c₀.val := fun w p hp i c₀ h ↦ congrArg Fin.val <|
    msbDigit_injective 2 4 <| funext fun j ↦ by rw [msbDigit_stablePerm, hp j, h j]
  have hvalA := hval w3214 ![2, 1, 0, 3] (fun j ↦ by fin_cases j <;> rfl)
  have hvalB := hval w2341 ![3, 0, 1, 2] (fun j ↦ by fin_cases j <;> rfl)
  have hfr : List.finRange 4 = [0, 1, 2, 3] := by decide
  refine ⟨?_, ?_, hB, hS⟩ <;> rw [hfr] <;> simp only [List.map_cons, List.map_nil]
  · change [(stablePerm 2 4 w3214 0).val, (stablePerm 2 4 w3214 1).val,
      (stablePerm 2 4 w3214 2).val, (stablePerm 2 4 w3214 3).val] = [0, 1, 8, 9]
    rw [hvalA 0 0 (fun j ↦ by simp only [msbDigit_2_4_apply]; fin_cases j <;> rfl),
      hvalA 1 1 (fun j ↦ by simp only [msbDigit_2_4_apply]; fin_cases j <;> rfl),
      hvalA 2 8 (fun j ↦ by simp only [msbDigit_2_4_apply]; fin_cases j <;> rfl),
      hvalA 3 9 (fun j ↦ by simp only [msbDigit_2_4_apply]; fin_cases j <;> rfl)]; decide
  · change [(stablePerm 2 4 w2341 0).val, (stablePerm 2 4 w2341 1).val,
      (stablePerm 2 4 w2341 2).val, (stablePerm 2 4 w2341 3).val] = [0, 8, 1, 9]
    rw [hvalB 0 0 (fun j ↦ by simp only [msbDigit_2_4_apply]; fin_cases j <;> rfl),
      hvalB 1 8 (fun j ↦ by simp only [msbDigit_2_4_apply]; fin_cases j <;> rfl),
      hvalB 2 1 (fun j ↦ by simp only [msbDigit_2_4_apply]; fin_cases j <;> rfl),
      hvalB 3 9 (fun j ↦ by simp only [msbDigit_2_4_apply]; fin_cases j <;> rfl)]; decide

/-- Corollary (Section 3): for `2 ≤ k`, distinct permutations `w ≠ w'` produce distinct stable
configurations `stablePerm k n w ≠ stablePerm k n w'`. -/
theorem stablePerm_injective {k n : ℕ} (hk : 2 ≤ k) :
    Function.Injective (stablePerm k n) := by
  intro w w' heq; by_contra hne
  rcases lt_trichotomy (toLex (⇑(revComplementPerm w))) (toLex (⇑(revComplementPerm w'))) with
    hlt | hlex | hgt
  · have hS := (lex_stablePerm_lt_iff hk w w').mpr hlt; rw [heq] at hS; exact lt_irrefl _ hS
  · exact hne ((revComplementPerm_bijective n).injective
      (DFunLike.coe_injective ((toLex (α := Fin n → Fin n)).injective hlex)))
  · have hS := (lex_stablePerm_lt_iff hk w' w).mpr hgt; rw [heq] at hS; exact lt_irrefl _ hS

/-- Distinctness form of `stablePerm_injective`. -/
theorem stablePerm_ne_iff {k n : ℕ} (hk : 2 ≤ k) (w w' : Equiv.Perm (Fin n)) :
    stablePerm k n w ≠ stablePerm k n w' ↔ w ≠ w' :=
  (stablePerm_injective hk).ne_iff

/-- Proposition (Section 3, pattern containment): for `2 ≤ k` and `0 < n`, the permutation
pattern `w` is contained in `stablePerm k n w`, witnessed by the subsequence with `0` at digit
`w m` and `k - 1` elsewhere. -/
theorem patternPerm_le_stablePerm {k n : ℕ} (hk : 2 ≤ k) (hn : 0 < n) (w : Equiv.Perm (Fin n)) :
    PatternPerm.ofPerm hn w ≤ PatternPerm.ofPerm (by positivity) (stablePerm k n w) := by
  let z : Fin k := ⟨0, by omega⟩; let top : Fin k := ⟨k - 1, by omega⟩
  let d : Fin n → Fin n → Fin k := fun m j ↦ if j = w m then z else top
  let c : Fin n → Fin (k ^ n) := fun m ↦ msbDigitEquiv k n (d m)
  let v : Fin n → Fin (k ^ n) := fun m ↦ (stablePerm k n w).symm (c m)
  have hvc : ∀ m, stablePerm k n w (v m) = c m := fun m ↦ Equiv.apply_symm_apply _ _
  have hv_dig : ∀ m i : Fin n, msbDigit k n (v m) i = if i = m then z else top := fun m i ↦ by
    rw [msbDigit_stablePerm_symm, msbDigit_msbDigitEquiv]; dsimp [d]
    by_cases him : i = m; · subst him; simp
    · simp [him, show w i ≠ w m from fun h ↦ him (w.injective h)]
  have hv_mono : StrictMono v := fun m₁ m₂ hm ↦ by
    rw [lt_iff_lex_msbDigit]; refine ⟨m₁, fun i hi ↦ ?_, ?_⟩
    · change msbDigit k n (v m₁) i = msbDigit k n (v m₂) i
      rw [hv_dig m₁ i, hv_dig m₂ i]; simp [ne_of_lt hi, ne_of_lt (hi.trans hm)]
    · change msbDigit k n (v m₁) m₁ < msbDigit k n (v m₂) m₁
      rw [hv_dig m₁ m₁, hv_dig m₂ m₁]; simp [ne_of_lt hm, z, top]; omega
  have hc_lt : ∀ {m₁ m₂ : Fin n}, w m₁ < w m₂ → c m₁ < c m₂ := fun {m₁ m₂} hw ↦ by
    rw [lt_iff_lex_msbDigit]; refine ⟨w m₁, fun j hj ↦ ?_, ?_⟩
    · change msbDigit k n (c m₁) j = msbDigit k n (c m₂) j
      simp [c, d, ne_of_lt hj, ne_of_lt (hj.trans hw)]
    · change msbDigit k n (c m₁) (w m₁) < msbDigit k n (c m₂) (w m₁)
      simp only [c, msbDigit_msbDigitEquiv, d, ite_true, ne_of_lt hw, ite_false]
      change z.val < top.val; dsimp [z, top]; omega
  refine ⟨{ toOrderEmbedding := OrderEmbedding.ofStrictMono v hv_mono, orderIso_values := ?_ }⟩
  intro m₁ m₂; change stablePerm k n w (v m₁) < stablePerm k n w (v m₂) ↔ w m₁ < w m₂
  rw [hvc m₁, hvc m₂]; refine ⟨fun hc ↦ ?_, hc_lt⟩
  rcases lt_trichotomy (w m₁) (w m₂) with h | h | h
  · exact h
  · have hm : m₁ = m₂ := w.injective h; subst hm; exact absurd hc (lt_irrefl _)
  · exact absurd (hc.trans (hc_lt h)) (lt_irrefl _)

end FinalPositionsAndOrder

end Papers.arxiv_2503_09577
