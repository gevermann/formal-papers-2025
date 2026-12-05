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

public import Papers.arxiv_2512_05890.PrefixReplacement
public import Papers.arxiv_2512_05890.Structure
import Papers.arxiv_2512_05890.RestrictedEnum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Acyclic Part-Size Pairs `{2, 3}` and `{3, 4}` (Theorems 4.2 and 4.3)

Formalization of Theorems 4.2 and 4.3 from Section 4
(`lines 1028–1106`) of Kassie Archer, Aaron Geary, and Robert P. Laudone, *Seaweed algebras with
restricted part sizes* (`arXiv:2512.05890v3`), under standard Lean axioms.

## Main declarations

- Theorem 4.2 (`{2, 3}`, `{2c, 3c}`): `r23Count`, `indecompCount_two_three_eq_two_mul_r23Count`,
  `r23Count_rec`, `indecompCount_two_three_le_six`, `r23Count_le_six`,
  `indecompCount_two_three_rec`, `indecompMeanderGF_two_three_mul`,
  `indecompMeanderGF_two_three_eq`, `meanderGF_two_three_mul`, `meanderGF_two_three_eq`,
  `meanderGF_two_three_scale`, `meanderGF_two_three_scale_eq`.
- Theorem 4.3 (`{3, 4}`, `{3c, 4c}`): `r34Count`, `indecompCount_three_four_eq_two_mul_r34Count`,
  `r34Count_rec`, `indecompCount_three_four_le_ten`, `r34Count_le_ten`,
  `indecompCount_three_four_rec`, `indecompMeanderGF_three_four_mul`,
  `indecompMeanderGF_three_four_eq`, `meanderGF_three_four_mul`, `meanderGF_three_four_eq`,
  `meanderGF_three_four_scale`, `meanderGF_three_four_scale_eq`.
-/

public section

namespace Papers.arxiv_2512_05890

/-! ### Shared prefix, partial-sum, and swap helpers -/

private lemma partialSums_cons_one {n a : ℕ} {c : Composition n} (hc : c.blocks = [a]) :
    partialSums c = {a} := by
  ext m; simp only [mem_partialSums_iff, Finset.mem_singleton]
  have hlen : c.length = 1 := by simp [Composition.length, hc]
  exact ⟨fun ⟨i, hi⟩ ↦ by simpa [Composition.sizeUpTo, hc, show i.val = 0 by omega] using hi.symm,
    fun hm ↦ hm ▸ ⟨⟨0, by omega⟩, by simp [Composition.sizeUpTo, hc]⟩⟩
private lemma partialSums_cons_two {n a b : ℕ} {c : Composition n} (hc : c.blocks = [a, b]) :
    partialSums c = {a, a + b} := by
  ext m; simp only [mem_partialSums_iff, Finset.mem_insert, Finset.mem_singleton]
  have hlen : c.length = 2 := by simp [Composition.length, hc]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun hm ↦ ?_⟩
  · subst hi; rcases (by omega : i.val = 0 ∨ i.val = 1) with hi | hi <;>
      simp [Composition.sizeUpTo, hc, hi]
  · rcases hm with rfl | rfl <;> [exact ⟨⟨0, by omega⟩, by simp [Composition.sizeUpTo, hc]⟩;
      exact ⟨⟨1, by omega⟩, by simp [Composition.sizeUpTo, hc]⟩]
private lemma mem_partialSums_append {a b x : ℕ} (c₁ : Composition a) (c₂ : Composition b) :
    x ∈ partialSums (c₁.append c₂) ↔
      x ∈ partialSums c₁ ∨ ∃ y ∈ partialSums c₂, x = a + y := by
  have hsz : ∀ k, (c₁.append c₂).sizeUpTo k =
      if k ≤ c₁.length then c₁.sizeUpTo k else a + c₂.sizeUpTo (k - c₁.length) := fun k ↦ by
    rw [Composition.sizeUpTo, Composition.append_blocks]; split_ifs with hk
    · rw [List.take_append_of_le_length hk]; rfl
    · rw [List.take_append, List.take_of_length_le (by dsimp [Composition.length] at hk; omega),
        List.sum_append, c₁.blocks_sum]; rfl
  simp only [mem_partialSums_iff]; refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun h ↦ ?_⟩
  · rw [hsz] at hi; split_ifs at hi with hle
    · exact .inl ⟨⟨i.val, by dsimp [Composition.length] at *; omega⟩, hi⟩
    · exact .inr ⟨c₂.sizeUpTo (i.val + 1 - c₁.length), ⟨⟨i.val - c₁.length, by
        have := i.isLt; simp [Composition.length, Composition.append_blocks] at *; omega⟩,
        by congr 2; dsimp; omega⟩, hi.symm⟩
  · rcases h with ⟨i, rfl⟩ | ⟨y, ⟨j, rfl⟩, rfl⟩
    · exact ⟨⟨i.val, by simp [Composition.length, Composition.append_blocks]; omega⟩,
        by rw [hsz, ite_eq_left_iff.mpr (by dsimp; omega)]⟩
    · exact ⟨⟨c₁.length + j.val, by simp [Composition.length, Composition.append_blocks]⟩,
        by rw [hsz, ite_eq_right_iff.mpr (by dsimp; omega)]; congr 2; dsimp; omega⟩
private lemma mem_partialSums_prefix {n a : ℕ} {c : Composition n} {i : ℕ} (hi : i < c.length)
    (heq : c.sizeUpTo (i + 1) = a) : a ∈ partialSums c :=
  mem_partialSums_iff.mpr ⟨⟨i, hi⟩, heq⟩
private lemma le_of_mem_partialSums {n minP : ℕ} {J : Set ℕ} {c : Composition n}
    (hc : HasPartsIn J c) (hJ : ∀ b ∈ J, minP ≤ b) {y : ℕ} (hy : y ∈ partialSums c) :
    minP ≤ y := by
  rcases mem_partialSums_iff.mp hy with ⟨i, rfl⟩
  have h1 := c.monotone_sizeUpTo (show 1 ≤ i.val + 1 by omega)
  have h0 : 0 < c.length := Nat.zero_lt_of_lt i.isLt
  rcases hcons : c.blocks with _ | ⟨b, _⟩
  · simp [Composition.length, hcons] at h0
  · exact (hJ b ((hasPartsIn_iff.mp hc) b (hcons ▸ by simp))).trans
      ((by simp [Composition.sizeUpTo, hcons] : c.sizeUpTo 1 = b) ▸ h1)
private lemma prefix_singleton_iff_firstPart {n a : ℕ} (ha : 0 < a) (c : Composition n) :
    [a] <+: c.blocks ↔ firstPart c = a := by
  rcases h : c.blocks with _ | ⟨b, bs⟩
  · simp [firstPart_def, h, ha.ne]
  · simp only [firstPart_def, h, List.headD_cons]
    exact ⟨fun ⟨_, hl⟩ ↦ by cases hl; rfl, fun heq ↦ ⟨bs, by simp [heq]⟩⟩
private noncomputable def pairRCount (a b n k : ℕ) : ℕ := by
  classical exact ((restrictedIndecompMeanders {a, b} n).filter fun M ↦
    firstPart M.upper = b ∧ firstPart M.lower = a ∧ M.meanderIndex = k).card
private lemma pairRCount_def (a b n k : ℕ)
    [DecidablePred fun M : Meander n ↦
      firstPart M.upper = b ∧ firstPart M.lower = a ∧ M.meanderIndex = k] :
    pairRCount a b n k = ((restrictedIndecompMeanders {a, b} n).filter fun M ↦
      firstPart M.upper = b ∧ firstPart M.lower = a ∧ M.meanderIndex = k).card := by
  classical unfold pairRCount; convert rfl
private lemma shiftStart_pair_eq {a b m n n' k i₁ i₂ : ℕ} (hm0 : 0 < m) (hm : m < a)
    (L₁ M₁ L₂ M₂ : List ℕ) (hL₁ : ∀ x ∈ L₁, 0 < x) (hM₁ : ∀ x ∈ M₁, 0 < x)
    (hL₂ : ∀ x ∈ L₂, 0 < x) (hM₂ : ∀ x ∈ M₂, 0 < x) (hkm₁ : M₁.sum + m = L₁.sum)
    (hkm₂ : M₂.sum + m = L₂.sum) (hkn : L₁.sum ≤ n) (hn' : n - L₁.sum + L₂.sum = n')
    (hpL₁ : L₁.all (fun x ↦ (x == a) || (x == b)) = true)
    (hpM₁ : M₁.all (fun x ↦ (x == a) || (x == b)) = true)
    (hpL₂ : L₂.all (fun x ↦ (x == a) || (x == b)) = true)
    (hpM₂ : M₂.all (fun x ↦ (x == a) || (x == b)) = true)
    (hdisj₁ : Disjoint (partialSums (compOfList L₁ hL₁)) (partialSums (compOfList M₁ hM₁)))
    (hdisj₂ : Disjoint (partialSums (compOfList L₂ hL₂)) (partialSums (compOfList M₂ hM₂)))
    (hword : connectivityWord ⟨compOfList L₁ hL₁,
        ((compOfList M₁ hM₁).append (.ones m)).cast hkm₁⟩ m (hkm₁ ▸ Nat.le_add_left m M₁.sum) =
      connectivityWord ⟨compOfList L₂ hL₂,
        ((compOfList M₂ hM₂).append (.ones m)).cast hkm₂⟩ m (hkm₂ ▸ Nat.le_add_left m M₂.sum))
    (hi₁ : (⟨compOfList L₁ hL₁,
      ((compOfList M₁ hM₁).append (.ones m)).cast hkm₁⟩ : Meander L₁.sum).compIndex = i₁)
    (hi₂ : (⟨compOfList L₂ hL₂,
      ((compOfList M₂ hM₂).append (.ones m)).cast hkm₂⟩ : Meander L₂.sum).compIndex = i₂)
    (hab : a ≤ b) :
    ((restrictedIndecompMeanders {a, b} n).filter fun M ↦
      L₁ <+: M.upper.blocks ∧ M₁ <+: M.lower.blocks ∧ M.meanderIndex = k).card =
    ((restrictedIndecompMeanders {a, b} n').filter fun M' ↦
      L₂ <+: M'.upper.blocks ∧ M₂ <+: M'.lower.blocks ∧ M'.meanderIndex = k + i₂ - i₁).card := by
  classical
  subst hn'
  have hp : ∀ {L : List ℕ} (h : ∀ x ∈ L, 0 < x), L.all (fun x ↦ (x == a) || (x == b)) = true →
      HasPartsIn {a, b} (compOfList L h) := fun h ha ↦ by
    rw [hasPartsIn_iff, blocks_compOfList]; intro x hx; simpa using List.all_eq_true.mp ha x hx
  have hss := shiftStart_card_filter_sub_eq (J := {a, b}) (k₁ := L₁.sum) (ℓ₁ := M₁.sum)
    (k₂ := L₂.sum) (ℓ₂ := M₂.sum) (m := m) (n := n) (k := k) (lam₁ := compOfList L₁ hL₁)
    (mu₁ := compOfList M₁ hM₁) (lam₂ := compOfList L₂ hL₂) (mu₂ := compOfList M₂ hM₂)
    hkm₁ hkm₂ hkn hword (hp hL₁ hpL₁) (hp hM₁ hpM₁) (hp hL₂ hpL₂) (hp hM₂ hpM₂)
    (fun α β _ hβ ↦ by
      set N₁ : Meander (L₁.sum + (n - L₁.sum)) :=
        ⟨(compOfList L₁ hL₁).append α, ((compOfList M₁ hM₁).append β).cast (by omega)⟩
      set N₂ : Meander (L₂.sum + (n - L₁.sum)) :=
        ⟨(compOfList L₂ hL₂).append α, ((compOfList M₂ hM₂).append β).cast (by omega)⟩
      rw [Meander.isIndecomposable_def, Meander.isIndecomposable_def,
        N₁.isDecomposable_iff_exists_common_lt, N₂.isDecomposable_iff_exists_common_lt]
      simp only [show 1 ≤ L₁.sum + (n - L₁.sum) by omega, show 1 ≤ L₂.sum + (n - L₁.sum) by omega,
        true_and, N₁, N₂, partialSums_cast, mem_partialSums_append]
      have hJ : ∀ b' ∈ ({a, b} : Set ℕ), a ≤ b' := by rintro _ (rfl | rfl) <;> omega
      refine not_iff_not.mpr ⟨?_, ?_⟩ <;> rintro ⟨z, hz, hU, hL⟩ <;>
        rcases hU with hlam | ⟨x, hx, rfl⟩ <;> rcases hL with hmu | ⟨y, hy, hyz⟩
      · exact absurd hmu (Finset.disjoint_left.mp hdisj₁ hlam)
      · have := (bounds_of_mem_partialSums hlam).2; have := le_of_mem_partialSums hβ hJ hy; omega
      · have := (bounds_of_mem_partialSums hx).1; have := (bounds_of_mem_partialSums hmu).2; omega
      · exact ⟨L₂.sum + x, by omega, .inr ⟨x, hx, rfl⟩, .inr ⟨y, hy, by omega⟩⟩
      · exact absurd hmu (Finset.disjoint_left.mp hdisj₂ hlam)
      · have := (bounds_of_mem_partialSums hlam).2; have := le_of_mem_partialSums hβ hJ hy; omega
      · have := (bounds_of_mem_partialSums hx).1; have := (bounds_of_mem_partialSums hmu).2; omega
      · exact ⟨L₁.sum + x, by omega, .inr ⟨x, hx, rfl⟩, .inr ⟨y, hy, by omega⟩⟩)
  rw [show ((restrictedIndecompMeanders {a, b} n).filter fun M ↦
        L₁ <+: M.upper.blocks ∧ M₁ <+: M.lower.blocks ∧ M.meanderIndex = k) =
      ((restrictedIndecompMeanders {a, b} n).filter fun M ↦
        CompStartsWith M.upper (compOfList L₁ hL₁) ∧
        CompStartsWith M.lower (compOfList M₁ hM₁) ∧ M.meanderIndex = k) by
      ext M; simp [compStartsWith_iff], hss]
  congr 1; ext M'; simp [compStartsWith_iff, Meander.meanderIndex_eq_compIndex, hi₁, hi₂]
private lemma card_filter_prefix_firstPart {a b n k' : ℕ} (k : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hk' : ∀ i : ℕ, 1 ≤ i → (i = k' ↔ i = k)) :
    ((restrictedIndecompMeanders {a, b} n).filter fun M ↦
      [b] <+: M.upper.blocks ∧ [a] <+: M.lower.blocks ∧ M.meanderIndex = k').card =
    pairRCount a b n k := by
  classical
  rw [pairRCount_def]; congr 1; ext M
  simp only [Finset.mem_filter, mem_restrictedIndecompMeanders_iff,
    prefix_singleton_iff_firstPart hb, prefix_singleton_iff_firstPart ha]
  exact ⟨fun ⟨hM, hu, hl, hi⟩ ↦ ⟨hM, hu, hl, (hk' _ (M.one_le_meanderIndex
      ((Meander.isIndecomposable_def M).mp hM.1).1)).mp hi⟩,
    fun ⟨hM, hu, hl, hi⟩ ↦ ⟨hM, hu, hl, (hk' _ (M.one_le_meanderIndex
      ((Meander.isIndecomposable_def M).mp hM.1).1)).mpr hi⟩⟩
private lemma swap_card_filter {J : Set ℕ} {n : ℕ} (P Q : Meander n → Prop)
    [DecidablePred P] [DecidablePred Q] (hPQ : ∀ M : Meander n, P M ↔ Q M.swap) :
    ((restrictedIndecompMeanders J n).filter P).card =
      ((restrictedIndecompMeanders J n).filter Q).card := by
  refine Finset.card_bij (fun M _ ↦ M.swap) (fun M hM ↦ ?_)
    (fun _ _ _ _ h ↦ by simpa using congr_arg Meander.swap h) (fun M hM ↦ ?_)
  · simp only [Finset.mem_filter, mem_restrictedIndecompMeanders_iff,
      Meander.isIndecomposable_swap_iff, Meander.hasPartsIn_swap_iff] at hM ⊢
    exact ⟨hM.1, (hPQ M).mp hM.2⟩
  · simp only [Finset.mem_filter, mem_restrictedIndecompMeanders_iff] at hM
    refine ⟨M.swap, ?_, by simp⟩
    simp only [Finset.mem_filter, mem_restrictedIndecompMeanders_iff,
      Meander.isIndecomposable_swap_iff, Meander.hasPartsIn_swap_iff]
    exact ⟨hM.1, (hPQ M.swap).mpr (by simpa using hM.2)⟩
private lemma prefix_pair_split {a b p n : ℕ} (hab : a ≠ b) (hpn : p < n) {c : Composition n}
    (hc : HasPartsIn {a, b} c) (hp : [p] <+: c.blocks) :
    ([p, a] <+: c.blocks ∧ ¬ [p, b] <+: c.blocks) ∨
      ([p, b] <+: c.blocks ∧ ¬ [p, a] <+: c.blocks) := by
  rcases hp with ⟨rest, hrest⟩
  have hsum : p + rest.sum = n := by have := congr_arg List.sum hrest; simpa [c.blocks_sum]
  rcases rest with _ | ⟨x, rest'⟩; · simp at hsum; omega
  rcases (by simpa using (hasPartsIn_iff.mp hc) x (hrest ▸ by simp) : x = a ∨ x = b) with
    rfl | rfl <;> [refine .inl ⟨⟨rest', by simpa using hrest⟩, ?_⟩;
      refine .inr ⟨⟨rest', by simpa using hrest⟩, ?_⟩] <;>
    exact fun ⟨_, ht⟩ ↦ by
      have h := ht.trans hrest.symm
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      first | exact hab h.2.1 | exact hab h.2.1.symm
private lemma filter_upper_force_eq {a b n k : ℕ} (hab : a ≠ b) (hbn : b < n) (habn : b + a < n) :
    ((restrictedIndecompMeanders {a, b} n).filter fun M ↦
      [b] <+: M.upper.blocks ∧ [a, b] <+: M.lower.blocks ∧ M.meanderIndex = k) =
    (restrictedIndecompMeanders {a, b} n).filter fun M ↦
      [b, b] <+: M.upper.blocks ∧ [a, b] <+: M.lower.blocks ∧ M.meanderIndex = k := by
  ext M; simp only [Finset.mem_filter, mem_restrictedIndecompMeanders_iff]
  refine ⟨fun ⟨⟨hInd, hparts⟩, hu, hl, hidx⟩ ↦ ?_, fun ⟨hM, hu, hl, hidx⟩ ↦
    ⟨hM, (List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩).trans hu, hl, hidx⟩⟩
  rcases prefix_pair_split hab hbn (Meander.hasPartsIn_iff.mp hparts).1 hu with
    ⟨⟨_, hr⟩, _⟩ | ⟨hbb, _⟩
  · have h2u : b + a ∈ partialSums M.upper := mem_partialSums_prefix (i := 1)
      (by simp [Composition.length, ← hr]) (by simp [Composition.sizeUpTo, ← hr])
    rcases hl with ⟨_, hl'⟩
    have h2l : b + a ∈ partialSums M.lower := mem_partialSums_prefix (i := 1)
      (by simp [Composition.length, ← hl']) (by simp [Composition.sizeUpTo, ← hl', add_comm])
    have hm := Finset.mem_inter.mpr ⟨h2u, h2l⟩
    rw [(M.isIndecomposable_iff_inter_partialSums (by omega)).mp hInd,
      Finset.mem_singleton] at hm; omega
  · exact ⟨⟨hInd, hparts⟩, hbb, hl, hidx⟩
private lemma indecompCount_pair_eq_two_mul {a b n : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (han : a < n) (hbn : b < n) (k : ℕ) :
    indecompCount {a, b} n k = 2 * pairRCount a b n k := by
  classical
  let A := (restrictedIndecompMeanders {a, b} n).filter fun M ↦
    firstPart M.upper = b ∧ firstPart M.lower = a ∧ M.meanderIndex = k
  let B := (restrictedIndecompMeanders {a, b} n).filter fun M ↦
    firstPart M.upper = a ∧ firstPart M.lower = b ∧ M.meanderIndex = k
  have hAB : (restrictedIndecompMeanders {a, b} n).filter (·.meanderIndex = k) = A ∪ B := by
    ext M; simp only [A, B, Finset.mem_union, Finset.mem_filter,
      mem_restrictedIndecompMeanders_iff]
    refine ⟨fun ⟨⟨hInd, hparts⟩, hidx⟩ ↦ ?_, fun h ↦ h.elim
      (fun ⟨hM, _, _, hi⟩ ↦ ⟨hM, hi⟩) (fun ⟨hM, _, _, hi⟩ ↦ ⟨hM, hi⟩)⟩
    have hp := Meander.hasPartsIn_iff.mp hparts
    have hdisj := (M.isIndecomposable_iff_inter_partialSums (by omega)).mp hInd
    have hu : firstPart M.upper = a ∨ firstPart M.upper = b := by
      simpa using (hasPartsIn_iff.mp hp.1) _ (firstPart_mem_blocks M.upper (by omega))
    have hl : firstPart M.lower = a ∨ firstPart M.lower = b := by
      simpa using (hasPartsIn_iff.mp hp.2) _ (firstPart_mem_blocks M.lower (by omega))
    have h1 : ∀ {p : ℕ} {c : Composition n}, 0 < p → firstPart c = p → p ∈ partialSums c := by
      intro p c hp0 hfp; rcases (prefix_singleton_iff_firstPart hp0 c).mpr hfp with ⟨_, hr⟩
      exact mem_partialSums_prefix (i := 0) (by simp [Composition.length, ← hr])
        (by simp [Composition.sizeUpTo, ← hr])
    rcases hu with hu | hu <;> rcases hl with hl | hl
    · have hm := Finset.mem_inter.mpr ⟨h1 ha hu, h1 ha hl⟩
      rw [hdisj, Finset.mem_singleton] at hm; omega
    · exact .inr ⟨⟨hInd, hparts⟩, hu, hl, hidx⟩
    · exact .inl ⟨⟨hInd, hparts⟩, hu, hl, hidx⟩
    · have hm := Finset.mem_inter.mpr ⟨h1 hb hu, h1 hb hl⟩
      rw [hdisj, Finset.mem_singleton] at hm; omega
  have hdisjAB : Disjoint A B := by
    rw [Finset.disjoint_filter]; intro M _ hA hB; exact hab (hB.1.symm.trans hA.1)
  have hswap : A.card = B.card := swap_card_filter _ _ fun M ↦ by simp [and_left_comm]
  rw [indecompCount_def, hAB, Finset.card_union_of_disjoint hdisjAB, ← hswap, pairRCount_def]
  ring

private lemma split_filter_lower_second {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (n : ℕ) (han : a < n) (k : ℕ) :
    pairRCount a b n k =
    ((restrictedIndecompMeanders {a, b} n).filter fun M ↦
      [b] <+: M.upper.blocks ∧ [a, a] <+: M.lower.blocks ∧ M.meanderIndex = k).card +
    ((restrictedIndecompMeanders {a, b} n).filter fun M ↦
      [b] <+: M.upper.blocks ∧ [a, b] <+: M.lower.blocks ∧ M.meanderIndex = k).card := by
  classical
  let T₁ := (restrictedIndecompMeanders {a, b} n).filter fun M ↦
    [b] <+: M.upper.blocks ∧ [a, a] <+: M.lower.blocks ∧ M.meanderIndex = k
  let T₂ := (restrictedIndecompMeanders {a, b} n).filter fun M ↦
    [b] <+: M.upper.blocks ∧ [a, b] <+: M.lower.blocks ∧ M.meanderIndex = k
  have hsp : ((restrictedIndecompMeanders {a, b} n).filter fun M ↦
      firstPart M.upper = b ∧ firstPart M.lower = a ∧ M.meanderIndex = k) = T₁ ∪ T₂ := by
    ext M; simp only [T₁, T₂, Finset.mem_union, Finset.mem_filter,
      mem_restrictedIndecompMeanders_iff]
    refine ⟨fun ⟨⟨hInd, hparts⟩, hu, hl, hidx⟩ ↦ ?_, fun h ↦ h.elim
      (fun ⟨hM, hu, hl, hi⟩ ↦ ⟨hM, (prefix_singleton_iff_firstPart hb _).mp hu,
        (prefix_singleton_iff_firstPart ha _).mp
          ((List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩).trans hl), hi⟩)
      (fun ⟨hM, hu, hl, hi⟩ ↦ ⟨hM, (prefix_singleton_iff_firstPart hb _).mp hu,
        (prefix_singleton_iff_firstPart ha _).mp
          ((List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩).trans hl), hi⟩)⟩
    rcases prefix_pair_split hab han (Meander.hasPartsIn_iff.mp hparts).2
        ((prefix_singleton_iff_firstPart ha M.lower).mpr hl) with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact .inl ⟨⟨hInd, hparts⟩, (prefix_singleton_iff_firstPart hb _).mpr hu, h1, hidx⟩
    · exact .inr ⟨⟨hInd, hparts⟩, (prefix_singleton_iff_firstPart hb _).mpr hu, h2, hidx⟩
  have hdisj : Disjoint T₁ T₂ := by
    rw [Finset.disjoint_filter]; rintro M _ ⟨_, ⟨_, ht₁⟩, _⟩ ⟨_, ⟨_, ht₂⟩, _⟩
    have h := ht₁.trans ht₂.symm
    simp only [List.cons_append, List.cons.injEq] at h; exact hab h.2.1
  rw [pairRCount_def, hsp, Finset.card_union_of_disjoint hdisj]

private lemma pairCount_zero_left (a b k : ℕ) : pairRCount a b 0 k = 0 := by
  classical rw [pairRCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro M hM; exact absurd (mem_restrictedIndecompMeanders_iff.mp hM).1
    (Meander.not_isIndecomposable_zero M)
private lemma pairCount_zero_right (a b n : ℕ) : pairRCount a b n 0 = 0 := by
  classical rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact pairCount_zero_left a b 0
  · rw [pairRCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro M _ h; have := M.one_le_meanderIndex hn; omega
private lemma pairCount_eq_zero_of_lt {a b n k : ℕ} (hnk : n < k) : pairRCount a b n k = 0 := by
  classical rw [pairRCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro M _ h; have := M.meanderIndex_le; omega
private lemma pair_indecompCount_eq_enum {a b : ℕ} (hab : a ≠ b) (ha : 0 < a) (hb : 0 < b)
    (n k : ℕ) : indecompCount {a, b} n k = enumIndecompCount [a, b] n k := by
  rw [show ({a, b} : Set ℕ) = {x | x ∈ [a, b]} from by ext; simp]
  exact indecompCount_eq_enumIndecompCount
    (List.nodup_cons.mpr ⟨fun h ↦ hab (List.mem_singleton.mp h), List.nodup_singleton _⟩)
    (fun x hx ↦ by simp at hx; exact hx.elim (· ▸ ha) (· ▸ hb)) n k
private lemma pair_rCount_eq_enum {a b : ℕ} (hab : a ≠ b) (ha : 0 < a) (hb : 0 < b) (n k : ℕ) :
    pairRCount a b n k = enumIndecompFilterCount [a, b]
      (fun L₁ L₂ ↦ (L₁.headD 0 == b) && (L₂.headD 0 == a)) n k := by
  classical
  rw [pairRCount_def, show ({a, b} : Set ℕ) = {x | x ∈ [a, b]} from by ext; simp]
  simp_rw [← and_assoc]
  exact card_filter_restrictedIndecompMeanders_index_eq (parts := [a, b])
    (List.nodup_cons.mpr ⟨fun h ↦ hab (List.mem_singleton.mp h), List.nodup_singleton _⟩)
    (fun x hx ↦ by simp at hx; exact hx.elim (· ▸ ha) (· ▸ hb))
    (fun L₁ L₂ ↦ (L₁.headD 0 == b) && (L₂.headD 0 == a))
    (fun M ↦ firstPart M.upper = b ∧ firstPart M.lower = a) fun M ↦ by simp [firstPart_def]
private lemma range2_eq {α : Type*} [BEq α] [LawfulBEq α] {N K : ℕ} {f g : ℕ → ℕ → α}
    (h : (List.range N).all (fun n ↦ (List.range K).all fun k ↦ f n k == g n k) = true)
    {n k : ℕ} (hn : n < N) (hk : k < K) : f n k = g n k :=
  beq_iff_eq.mp (List.all_eq_true.mp
    (List.all_eq_true.mp h n (List.mem_range.mpr hn)) k (List.mem_range.mpr hk))
private lemma pair_scale_eq (a b : ℕ) {c : ℕ} (hc : 1 ≤ c) :
    meanderGF {a * c, b * c} = MvPowerSeries.subst
      (fun s : Fin 2 ↦ (MvPowerSeries.X s : MvPowerSeries (Fin 2) ℚ) ^ c) (meanderGF {a, b}) := by
  rw [show ({a * c, b * c} : Set ℕ) = scalePartSet c {a, b} from by ext x; simp [Nat.mul_comm],
    meanderGF_scalePartSet (by omega)]
private lemma pair_scale_subst_rw {c : ℕ} (hc : 1 ≤ c) {P Q : MvPowerSeries (Fin 2) ℚ} {a b : ℕ}
    (h : meanderGF {a, b} * Q = P) (hQ : MvPowerSeries.constantCoeff Q ≠ 0) :
    meanderGF {a * c, b * c} =
      (MvPowerSeries.substAlgHom (MvPowerSeries.HasSubst.X_pow (by omega : c ≠ 0) :
        MvPowerSeries.HasSubst
          (fun s : Fin 2 ↦ (MvPowerSeries.X s : MvPowerSeries (Fin 2) ℚ) ^ c))) P *
      (MvPowerSeries.substAlgHom (MvPowerSeries.HasSubst.X_pow (by omega : c ≠ 0) :
        MvPowerSeries.HasSubst
          (fun s : Fin 2 ↦ (MvPowerSeries.X s : MvPowerSeries (Fin 2) ℚ) ^ c)) Q)⁻¹ := by
  rw [pair_scale_eq a b hc, substPow_inv_eq (by omega) h hQ]
  simp only [MvPowerSeries.coe_substAlgHom]

/-! ### Theorem 4.2: Enumeration for `{2, 3}` and `{2c, 3c}` -/

/-- Number `r_{n,k}` of indecomposable `{2, 3}` meanders of length `n` and index `k` beginning
with `\frac{3}{2}`. -/
noncomputable def r23Count (n k : ℕ) : ℕ := pairRCount 2 3 n k
theorem r23Count_def (n k : ℕ)
    [DecidablePred fun M : Meander n ↦
      firstPart M.upper = 3 ∧ firstPart M.lower = 2 ∧ M.meanderIndex = k] :
    r23Count n k = ((restrictedIndecompMeanders {2, 3} n).filter fun M ↦
      firstPart M.upper = 3 ∧ firstPart M.lower = 2 ∧ M.meanderIndex = k).card := by
  classical exact pairRCount_def 2 3 n k
@[simp] theorem r23Count_zero_left (k : ℕ) : r23Count 0 k = 0 := pairCount_zero_left 2 3 k
@[simp] theorem r23Count_zero_right (n : ℕ) : r23Count n 0 = 0 := pairCount_zero_right 2 3 n
/-- For `k > n`, `r23Count n k = 0`. -/
theorem r23Count_eq_zero_of_lt {n k : ℕ} (hnk : n < k) : r23Count n k = 0 :=
  pairCount_eq_zero_of_lt hnk
/-- For `n ≥ 4`, `i_{n,k}^{\{2,3\}} = 2 r_{n,k}`. -/
theorem indecompCount_two_three_eq_two_mul_r23Count {n : ℕ} (hn : 4 ≤ n) (k : ℕ) :
    indecompCount {2, 3} n k = 2 * r23Count n k :=
  indecompCount_pair_eq_two_mul (by decide) (by decide) (by decide) (by omega) (by omega) k
/-- Recurrence `r_{n,k} = r_{n-1,k} + r_{n-3,k-1}` for `n ≥ 6` (`lines 1038–1052`). -/
theorem r23Count_rec {n : ℕ} (hn : 6 ≤ n) (k : ℕ) :
    r23Count n k = r23Count (n - 1) k + r23Count (n - 3) (k - 1) := by
  classical
  have hsp := split_filter_lower_second (a := 2) (b := 3)
    (by decide) (by decide) (by decide) n (by omega) k
  have hT₁ : ((restrictedIndecompMeanders {2, 3} n).filter fun M ↦
      [3] <+: M.upper.blocks ∧ [2, 2] <+: M.lower.blocks ∧ M.meanderIndex = k).card =
      r23Count (n - 1) k := by
    rw [swap_card_filter _ (fun M ↦
        [2, 2] <+: M.upper.blocks ∧ [3] <+: M.lower.blocks ∧ M.meanderIndex = k)
        (fun M ↦ by simp [and_left_comm]),
      shiftStart_pair_eq (a := 2) (b := 3) (m := 1) (n := n) (n' := n - 1) (k := k) (i₁ := 1)
        (i₂ := 1) (by decide) (by decide) [2, 2] [3] [3] [2] (by decide) (by decide) (by decide)
        (by decide) rfl rfl (by simp; omega) (by simp; omega) rfl rfl rfl rfl
        (by rw [partialSums_cons_two rfl, partialSums_cons_one rfl]; decide)
        (by rw [partialSums_cons_one rfl, partialSums_cons_one rfl]; decide)
        rfl (by decide) (by decide) (by decide),
      card_filter_prefix_firstPart k (by decide) (by decide) (fun _ _ ↦ by simp)]; rfl
  have hT₂ : ((restrictedIndecompMeanders {2, 3} n).filter fun M ↦
      [3] <+: M.upper.blocks ∧ [2, 3] <+: M.lower.blocks ∧ M.meanderIndex = k).card =
      r23Count (n - 3) (k - 1) := by
    rw [filter_upper_force_eq (by decide) (by omega) (by omega),
      shiftStart_pair_eq (a := 2) (b := 3) (m := 1) (n := n) (n' := n - 3) (k := k) (i₁ := 2)
        (i₂ := 1) (by decide) (by decide) [3, 3] [2, 3] [3] [2] (by decide) (by decide)
        (by decide) (by decide) rfl rfl (by simp; omega) (by simp; omega) rfl rfl rfl rfl
        (by rw [partialSums_cons_two rfl, partialSums_cons_two rfl]; decide)
        (by rw [partialSums_cons_one rfl, partialSums_cons_one rfl]; decide)
        rfl (by decide) (by decide) (by decide),
      card_filter_prefix_firstPart (k - 1) (by decide) (by decide) (fun _ _ ↦ by omega)]; rfl
  exact hsp.trans (by rw [hT₁, hT₂])
private def i23Formula (n k : ℕ) : ℕ :=
  if n = 2 ∧ k = 2 then 1 else if n = 3 ∧ k = 3 then 1
  else if (n = 5 ∨ n = 6) ∧ k = 1 then 2 else 0
private lemma i23_enum_check : (List.range 7).all (fun n ↦ (List.range 7).all fun k ↦
    enumIndecompCount [2, 3] n k == i23Formula n k) = true := by decide
/-- Base values of `i_{n,k}^{\{2,3\}}` for `n ≤ 6` (`lines 1053–1055`). -/
theorem indecompCount_two_three_le_six {n : ℕ} (hn : n ≤ 6) (k : ℕ) :
    indecompCount {2, 3} n k =
      if n = 2 ∧ k = 2 then 1 else if n = 3 ∧ k = 3 then 1
      else if (n = 5 ∨ n = 6) ∧ k = 1 then 2 else 0 := by
  by_cases hk : k ≤ 6
  · rw [pair_indecompCount_eq_enum (by decide) (by decide) (by decide)]
    exact range2_eq i23_enum_check (by omega) (by omega)
  · rw [indecompCount_eq_zero_of_lt (by omega)]; symm; split_ifs <;> omega
private def r23Formula (n k : ℕ) : ℕ := if (n = 5 ∨ n = 6) ∧ k = 1 then 1 else 0
private lemma r23_enum_check : (List.range 7).all (fun n ↦ (List.range 7).all fun k ↦
    enumIndecompFilterCount [2, 3] (fun L₁ L₂ ↦ (L₁.headD 0 == 3) && (L₂.headD 0 == 2)) n k ==
      r23Formula n k) = true := by decide
/-- Base values of `r_{n,k}` for `n ≤ 6`. -/
theorem r23Count_le_six {n : ℕ} (hn : n ≤ 6) (k : ℕ) :
    r23Count n k = if (n = 5 ∨ n = 6) ∧ k = 1 then 1 else 0 := by
  by_cases hk : k ≤ 6
  · rw [r23Count, pair_rCount_eq_enum (by decide) (by decide) (by decide)]
    exact range2_eq r23_enum_check (by omega) (by omega)
  · rw [r23Count_eq_zero_of_lt (by omega)]; symm; split_ifs <;> omega
/-- Recurrence `i_{n,k}^{\{2,3\}} = i_{n-1,k}^{\{2,3\}} + i_{n-3,k-1}^{\{2,3\}}` for `n > 6`
(`line 1051`). -/
theorem indecompCount_two_three_rec {n : ℕ} (hn : 7 ≤ n) (k : ℕ) :
    indecompCount {2, 3} n k =
      indecompCount {2, 3} (n - 1) k + indecompCount {2, 3} (n - 3) (k - 1) := by
  rw [indecompCount_two_three_eq_two_mul_r23Count (by omega),
    indecompCount_two_three_eq_two_mul_r23Count (by omega),
    indecompCount_two_three_eq_two_mul_r23Count (by omega), r23Count_rec (by omega) k]; ring
private lemma gf23_coeff_check : (List.range 7).all (fun n ↦ (List.range 5).all fun k ↦
    ((i23Formula n k : ℤ) - (if 1 ≤ n then i23Formula (n - 1) k else 0) -
      (if 3 ≤ n ∧ 1 ≤ k then i23Formula (n - 3) (k - 1) else 0)) ==
    ((if n = 2 ∧ k = 2 then 1 else 0) - (if n = 3 ∧ k = 2 then 1 else 0) +
      (if n = 3 ∧ k = 3 then 1 else 0) - (if n = 4 ∧ k = 3 then 1 else 0) +
      (if n = 5 ∧ k = 1 then 1 else 0) + (if n = 5 ∧ k = 1 then 1 else 0) -
      (if n = 5 ∧ k = 3 then 1 else 0) - (if n = 6 ∧ k = 4 then 1 else 0))) = true := by decide
/-- Polynomial identity `(1 - x - x^3 y) I_{\{2,3\}}(x, y) = (x^2 y^2 + x^3 y^3)(1 - x - x^3 y)
+ 2 x^5 y` (`line 1055`). -/
theorem indecompMeanderGF_two_three_mul :
    indecompMeanderGF {2, 3} * (1 - gfX - gfX ^ 3 * gfY) =
      (gfX ^ 2 * gfY ^ 2 + gfX ^ 3 * gfY ^ 3) * (1 - gfX - gfX ^ 3 * gfY) +
        2 * gfX ^ 5 * gfY := by
  rw [show indecompMeanderGF {2, 3} * (1 - gfX - gfX ^ 3 * gfY) = indecompMeanderGF {2, 3} -
      (gfX ^ 1 * gfY ^ 0) * indecompMeanderGF {2, 3} -
      (gfX ^ 3 * gfY ^ 1) * indecompMeanderGF {2, 3} by ring,
    show (gfX ^ 2 * gfY ^ 2 + gfX ^ 3 * gfY ^ 3) * (1 - gfX - gfX ^ 3 * gfY) +
      2 * gfX ^ 5 * gfY = gfX ^ 2 * gfY ^ 2 - gfX ^ 3 * gfY ^ 2 + gfX ^ 3 * gfY ^ 3 -
      gfX ^ 4 * gfY ^ 3 + gfX ^ 5 * gfY ^ 1 + gfX ^ 5 * gfY ^ 1 -
      gfX ^ 5 * gfY ^ 3 - gfX ^ 6 * gfY ^ 4 by ring]
  apply ext_bivDeg; intro n k
  simp only [map_sub, map_add, coeff_indecompMeanderGF, bivDeg_zero_apply, bivDeg_one_apply,
    coeff_bivDeg_gfX_pow_mul_gfY_pow_mul, coeff_bivDeg_gfX_pow_mul_gfY_pow, Nat.zero_le,
    and_true, Nat.sub_zero]
  by_cases hn : n ≤ 6
  · rw [indecompCount_two_three_le_six hn, indecompCount_two_three_le_six (by omega : n - 1 ≤ 6),
      indecompCount_two_three_le_six (by omega : n - 3 ≤ 6)]
    by_cases hk : k ≤ 4
    · exact_mod_cast range2_eq gf23_coeff_check (by omega) (by omega)
    · simp only [show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega,
        show k ≠ 4 by omega, show k - 1 ≠ 1 by omega, show k - 1 ≠ 2 by omega,
        show k - 1 ≠ 3 by omega, and_false, ↓reduceIte, Nat.cast_zero, ite_self, sub_zero,
        add_zero]
  · have hrec := indecompCount_two_three_rec (by omega : 7 ≤ n) k
    have hn7 : n ≠ 2 ∧ n ≠ 3 ∧ n ≠ 4 ∧ n ≠ 5 ∧ n ≠ 6 := by omega
    simp only [hn7.1, hn7.2.1, hn7.2.2.1, hn7.2.2.2.1, hn7.2.2.2.2, false_and, ↓reduceIte,
      show 1 ≤ n by omega, show 3 ≤ n by omega]
    by_cases hk : 1 ≤ k
    · simp only [hk, and_self, ↓reduceIte]
      exact_mod_cast (by omega : (indecompCount {2, 3} n k : ℤ) -
        indecompCount {2, 3} (n - 1) k - indecompCount {2, 3} (n - 3) (k - 1) = 0)
    · have hk0 : k = 0 := by omega
      subst hk0; simp
/-- Explicit bivariate generating function for indecomposable `{2, 3}` meanders (`line 1055`):
`I_{\{2,3\}}(x, y) = x^2 y^2 + x^3 y^3 + \frac{2 x^5 y}{1 - x - x^3 y}`. -/
theorem indecompMeanderGF_two_three_eq :
    indecompMeanderGF {2, 3} = gfX ^ 2 * gfY ^ 2 + gfX ^ 3 * gfY ^ 3 +
      2 * gfX ^ 5 * gfY * (1 - gfX - gfX ^ 3 * gfY)⁻¹ := by
  have hc : MvPowerSeries.constantCoeff
      (1 - gfX - gfX ^ 3 * gfY : MvPowerSeries (Fin 2) ℚ) ≠ 0 := by simp
  rw [(MvPowerSeries.eq_mul_inv_iff_mul_eq hc).mpr indecompMeanderGF_two_three_mul, add_mul,
    mul_assoc (gfX ^ 2 * gfY ^ 2 + gfX ^ 3 * gfY ^ 3), MvPowerSeries.mul_inv_cancel _ hc, mul_one]
/-- Polynomial equation for Theorem 4.2:
`A_{\{2,3\}}(x, y) ((1 - x^2 y^2 - x^3 y^3)(1 - x - x^3 y) - 2 x^5 y) = 1 - x - x^3 y`. -/
theorem meanderGF_two_three_mul :
    meanderGF {2, 3} * ((1 - gfX ^ 2 * gfY ^ 2 - gfX ^ 3 * gfY ^ 3) *
        (1 - gfX - gfX ^ 3 * gfY) - 2 * gfX ^ 5 * gfY) = 1 - gfX - gfX ^ 3 * gfY := by
  have h := meanderGF_mul_eq_of_indecomp indecompMeanderGF_two_three_mul; convert h using 2; ring
/-- Theorem 4.2 (`\label{thm: 23}`, line 1028):
`A_{\{2,3\}}(x, y) = \frac{1 - x - x^3 y}{(1 - x^2 y^2 - x^3 y^3)(1 - x - x^3 y) - 2 x^5 y}`. -/
theorem meanderGF_two_three_eq :
    meanderGF {2, 3} = (1 - gfX - gfX ^ 3 * gfY) *
      ((1 - gfX ^ 2 * gfY ^ 2 - gfX ^ 3 * gfY ^ 3) *
        (1 - gfX - gfX ^ 3 * gfY) - 2 * gfX ^ 5 * gfY)⁻¹ := by
  convert meanderGF_eq_mul_inv_of_indecomp indecompMeanderGF_two_three_mul (by simp) using 3; ring
/-- Theorem 4.2 (`\label{thm: 23}`, line 1034): for any `c ≥ 1`,
`A_{\{2c, 3c\}}(x, y) = A_{\{2, 3\}}(x^c, y^c)`. -/
theorem meanderGF_two_three_scale {c : ℕ} (hc : 1 ≤ c) :
    meanderGF {2 * c, 3 * c} = MvPowerSeries.subst
      (fun s : Fin 2 ↦ (MvPowerSeries.X s : MvPowerSeries (Fin 2) ℚ) ^ c)
      (meanderGF {2, 3}) := pair_scale_eq 2 3 hc
/-- Explicit scaled rational form for `A_{\{2c, 3c\}}(x, y)` (`c ≥ 1`). -/
theorem meanderGF_two_three_scale_eq {c : ℕ} (hc : 1 ≤ c) :
    meanderGF {2 * c, 3 * c} = (1 - gfX ^ c - gfX ^ (3 * c) * gfY ^ c) *
      ((1 - gfX ^ (2 * c) * gfY ^ (2 * c) - gfX ^ (3 * c) * gfY ^ (3 * c)) *
        (1 - gfX ^ c - gfX ^ (3 * c) * gfY ^ c) - 2 * gfX ^ (5 * c) * gfY ^ c)⁻¹ := by
  rw [pair_scale_subst_rw hc meanderGF_two_three_mul (by simp)]
  simp only [map_sub, map_mul, map_pow, map_one, map_ofNat, MvPowerSeries.substAlgHom_X,
    ← pow_mul, Nat.mul_comm c 2, Nat.mul_comm c 3, Nat.mul_comm c 5]

/-! ### Theorem 4.3: Enumeration for `{3, 4}` and `{3c, 4c}` -/

/-- Number `r_{n,k}` of indecomposable `{3, 4}` meanders of length `n` and index `k` beginning
with `\frac{4}{3}`. -/
noncomputable def r34Count (n k : ℕ) : ℕ := pairRCount 3 4 n k
theorem r34Count_def (n k : ℕ)
    [DecidablePred fun M : Meander n ↦
      firstPart M.upper = 4 ∧ firstPart M.lower = 3 ∧ M.meanderIndex = k] :
    r34Count n k = ((restrictedIndecompMeanders {3, 4} n).filter fun M ↦
      firstPart M.upper = 4 ∧ firstPart M.lower = 3 ∧ M.meanderIndex = k).card := by
  classical exact pairRCount_def 3 4 n k
@[simp] theorem r34Count_zero_left (k : ℕ) : r34Count 0 k = 0 := pairCount_zero_left 3 4 k
@[simp] theorem r34Count_zero_right (n : ℕ) : r34Count n 0 = 0 := pairCount_zero_right 3 4 n
/-- For `k > n`, `r34Count n k = 0`. -/
theorem r34Count_eq_zero_of_lt {n k : ℕ} (hnk : n < k) : r34Count n k = 0 :=
  pairCount_eq_zero_of_lt hnk
/-- For `n ≥ 5`, `i_{n,k}^{\{3,4\}} = 2 r_{n,k}`. -/
theorem indecompCount_three_four_eq_two_mul_r34Count {n : ℕ} (hn : 5 ≤ n) (k : ℕ) :
    indecompCount {3, 4} n k = 2 * r34Count n k :=
  indecompCount_pair_eq_two_mul (by decide) (by decide) (by decide) (by omega) (by omega) k
private lemma card_four_threeFour {m : ℕ} (hm : 8 ≤ m) (k : ℕ) :
    ((restrictedIndecompMeanders {3, 4} m).filter fun M ↦
      [4] <+: M.upper.blocks ∧ [3, 4] <+: M.lower.blocks ∧ M.meanderIndex = k).card =
      r34Count (m - 4) k := by
  classical
  rw [filter_upper_force_eq (by decide) (by omega) (by omega),
    shiftStart_pair_eq (a := 3) (b := 4) (m := 1) (n := m) (n' := m - 4) (k := k) (i₁ := 1)
      (i₂ := 1) (by decide) (by decide) [4, 4] [3, 4] [4] [3] (by decide) (by decide) (by decide)
      (by decide) rfl rfl hm (by simp; omega) rfl rfl rfl rfl
      (by rw [partialSums_cons_two rfl, partialSums_cons_two rfl]; decide)
      (by rw [partialSums_cons_one rfl, partialSums_cons_one rfl]; decide)
      rfl (by decide) (by decide) (by decide),
    card_filter_prefix_firstPart k (by decide) (by decide) (fun _ _ ↦ by simp)]; rfl
/-- Recurrence `r_{n,k} + r_{n-6,k} = r_{n-2,k} + r_{n-3,k-1} + r_{n-4,k}` for `n ≥ 10`
(`lines 1078–1096`). -/
theorem r34Count_rec {n : ℕ} (hn : 10 ≤ n) (k : ℕ) :
    r34Count n k + r34Count (n - 6) k =
      r34Count (n - 2) k + r34Count (n - 3) (k - 1) + r34Count (n - 4) k := by
  classical
  have hsp1 := split_filter_lower_second (a := 3) (b := 4)
    (by decide) (by decide) (by decide) n (by omega) k
  let T₂ := (restrictedIndecompMeanders {3, 4} n).filter fun M ↦
    [4, 3] <+: M.upper.blocks ∧ [3, 3] <+: M.lower.blocks ∧ M.meanderIndex = k
  let T₃ := (restrictedIndecompMeanders {3, 4} n).filter fun M ↦
    [4, 4] <+: M.upper.blocks ∧ [3, 3] <+: M.lower.blocks ∧ M.meanderIndex = k
  have hsp2 : ((restrictedIndecompMeanders {3, 4} n).filter fun M ↦
      [4] <+: M.upper.blocks ∧ [3, 3] <+: M.lower.blocks ∧ M.meanderIndex = k) = T₂ ∪ T₃ := by
    ext M
    simp only [T₂, T₃, Finset.mem_union, Finset.mem_filter, mem_restrictedIndecompMeanders_iff]
    refine ⟨fun ⟨⟨hInd, hparts⟩, hu, hl, hidx⟩ ↦ ?_, fun h ↦ h.elim
      (fun ⟨hM, hu, hl, hi⟩ ↦
        ⟨hM, (List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩).trans hu, hl, hi⟩)
      (fun ⟨hM, hu, hl, hi⟩ ↦
        ⟨hM, (List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩).trans hu, hl, hi⟩)⟩
    rcases prefix_pair_split (by decide : 3 ≠ 4) (by omega : 4 < n)
        (Meander.hasPartsIn_iff.mp hparts).1 hu with ⟨hu43, _⟩ | ⟨hu44, _⟩
    · exact .inl ⟨⟨hInd, hparts⟩, hu43, hl, hidx⟩
    · exact .inr ⟨⟨hInd, hparts⟩, hu44, hl, hidx⟩
  have hdisj23 : Disjoint T₂ T₃ := by
    rw [Finset.disjoint_filter]; rintro M _ ⟨⟨_, ht₁⟩, _⟩ ⟨⟨_, ht₂⟩, _⟩
    have h := ht₁.trans ht₂.symm; simp only [List.cons_append, List.cons.injEq] at h; omega
  have hT₁ := card_four_threeFour (m := n) (by omega) k
  have hT₂ : T₂.card = r34Count (n - 3) (k - 1) := by
    rw [show T₂.card = _ from rfl, shiftStart_pair_eq (a := 3) (b := 4) (m := 1) (n := n)
        (n' := n - 3) (k := k) (i₁ := 2) (i₂ := 1) (by decide) (by decide) [4, 3] [3, 3] [4] [3]
        (by decide) (by decide) (by decide) (by decide) rfl rfl (by simp; omega) (by simp; omega)
        rfl rfl rfl rfl
        (by rw [partialSums_cons_two rfl, partialSums_cons_two rfl]; decide)
        (by rw [partialSums_cons_one rfl, partialSums_cons_one rfl]; decide)
        rfl (by decide) (by decide) (by decide),
      card_filter_prefix_firstPart (k - 1) (by decide) (by decide) (fun _ _ ↦ by omega)]; rfl
  have hT₃ : T₃.card + r34Count (n - 6) k = r34Count (n - 2) k := by
    have hss := shiftStart_pair_eq (a := 3) (b := 4) (m := 2) (n := n) (n' := n - 2) (k := k)
      (i₁ := 2) (i₂ := 2) (by decide) (by decide) [4, 4] [3, 3] [3, 3] [4] (by decide) (by decide)
      (by decide) (by decide) rfl rfl (by simp; omega) (by simp; omega) rfl rfl rfl rfl
      (by rw [partialSums_cons_two rfl, partialSums_cons_two rfl]; decide)
      (by rw [partialSums_cons_two rfl, partialSums_cons_one rfl]; decide) (by decide)
      (by decide) (by decide) (by decide)
    have hswap : ((restrictedIndecompMeanders {3, 4} (n - 2)).filter fun M' ↦
        [3, 3] <+: M'.upper.blocks ∧ [4] <+: M'.lower.blocks ∧ M'.meanderIndex = k + 2 - 2).card =
        ((restrictedIndecompMeanders {3, 4} (n - 2)).filter fun M' ↦
          [4] <+: M'.upper.blocks ∧ [3, 3] <+: M'.lower.blocks ∧ M'.meanderIndex = k).card :=
      swap_card_filter _ _ fun M' ↦ by simp [and_left_comm]
    have hsp' := split_filter_lower_second (a := 3) (b := 4)
      (by decide) (by decide) (by decide) (n - 2) (by omega) k
    have hc4 := card_four_threeFour (m := n - 2) (by omega) k
    rw [show n - 2 - 4 = n - 6 by omega] at hc4
    change _ = pairRCount 3 4 (n - 2) k; rw [hsp', hc4, ← hswap, ← hss]
  change pairRCount 3 4 n k + _ = _; rw [hsp1, hsp2, Finset.card_union_of_disjoint hdisj23]; omega
private def i34Formula (n k : ℕ) : ℕ :=
  if n = 3 ∧ k = 3 then 1 else if n = 4 ∧ k = 4 then 1
  else if n = 7 ∧ k = 1 then 2 else if n = 10 ∧ k = 2 then 2 else 0
private lemma i34_enum_check : (List.range 11).all (fun n ↦ (List.range 11).all fun k ↦
    enumIndecompCount [3, 4] n k == i34Formula n k) = true := by decide
/-- Base values of `i_{n,k}^{\{3,4\}}` for `n ≤ 10` (`lines 1098–1100`). -/
theorem indecompCount_three_four_le_ten {n : ℕ} (hn : n ≤ 10) (k : ℕ) :
    indecompCount {3, 4} n k =
      if n = 3 ∧ k = 3 then 1 else if n = 4 ∧ k = 4 then 1
      else if n = 7 ∧ k = 1 then 2 else if n = 10 ∧ k = 2 then 2 else 0 := by
  by_cases hk : k ≤ 10
  · rw [pair_indecompCount_eq_enum (by decide) (by decide) (by decide)]
    exact range2_eq i34_enum_check (by omega) (by omega)
  · rw [indecompCount_eq_zero_of_lt (by omega)]; symm; split_ifs <;> omega
private def r34Formula (n k : ℕ) : ℕ :=
  if (n = 7 ∧ k = 1) ∨ (n = 10 ∧ k = 2) then 1 else 0
private lemma r34_enum_check : (List.range 11).all (fun n ↦ (List.range 11).all fun k ↦
    enumIndecompFilterCount [3, 4] (fun L₁ L₂ ↦ (L₁.headD 0 == 4) && (L₂.headD 0 == 3)) n k ==
      r34Formula n k) = true := by decide
/-- Base values of `r_{n,k}` for `n ≤ 10`. -/
theorem r34Count_le_ten {n : ℕ} (hn : n ≤ 10) (k : ℕ) :
    r34Count n k = if (n = 7 ∧ k = 1) ∨ (n = 10 ∧ k = 2) then 1 else 0 := by
  by_cases hk : k ≤ 10
  · rw [r34Count, pair_rCount_eq_enum (by decide) (by decide) (by decide)]
    exact range2_eq r34_enum_check (by omega) (by omega)
  · rw [r34Count_eq_zero_of_lt (by omega)]; symm; split_ifs <;> omega
/-- Recurrence `i_{n,k}^{\{3,4\}} + i_{n-6,k}^{\{3,4\}} = i_{n-2,k}^{\{3,4\}} +
i_{n-3,k-1}^{\{3,4\}} + i_{n-4,k}^{\{3,4\}}` for `n > 10` (`line 1096`). -/
theorem indecompCount_three_four_rec {n : ℕ} (hn : 11 ≤ n) (k : ℕ) :
    indecompCount {3, 4} n k + indecompCount {3, 4} (n - 6) k =
      indecompCount {3, 4} (n - 2) k + indecompCount {3, 4} (n - 3) (k - 1) +
        indecompCount {3, 4} (n - 4) k := by
  rw [indecompCount_three_four_eq_two_mul_r34Count (by omega),
    indecompCount_three_four_eq_two_mul_r34Count (by omega),
    indecompCount_three_four_eq_two_mul_r34Count (by omega),
    indecompCount_three_four_eq_two_mul_r34Count (by omega),
    indecompCount_three_four_eq_two_mul_r34Count (by omega)]
  linarith [r34Count_rec (by omega : 10 ≤ n) k]
private lemma gf34_coeff_check : (List.range 11).all (fun n ↦ (List.range 6).all fun k ↦
    ((i34Formula n k : ℤ) - (if 2 ≤ n then i34Formula (n - 2) k else 0) -
      (if 3 ≤ n ∧ 1 ≤ k then i34Formula (n - 3) (k - 1) else 0) -
      (if 4 ≤ n then i34Formula (n - 4) k else 0) +
      (if 6 ≤ n then i34Formula (n - 6) k else 0)) ==
    ((if n = 3 ∧ k = 3 then 1 else 0) + (if n = 4 ∧ k = 4 then 1 else 0) -
      (if n = 5 ∧ k = 3 then 1 else 0) - (if n = 6 ∧ k = 4 then 1 else 0) -
      (if n = 6 ∧ k = 4 then 1 else 0) + (if n = 7 ∧ k = 1 then 1 else 0) +
      (if n = 7 ∧ k = 1 then 1 else 0) - (if n = 7 ∧ k = 3 then 1 else 0) -
      (if n = 7 ∧ k = 5 then 1 else 0) - (if n = 8 ∧ k = 4 then 1 else 0) -
      (if n = 9 ∧ k = 1 then 1 else 0) - (if n = 9 ∧ k = 1 then 1 else 0) +
      (if n = 9 ∧ k = 3 then 1 else 0) + (if n = 10 ∧ k = 4 then 1 else 0))) = true := by decide
/-- Polynomial identity `(1 - x^2 - x^3 y - x^4 + x^6) I_{\{3,4\}}(x, y) =
(x^3 y^3 + x^4 y^4)(1 - x^2 - x^3 y - x^4 + x^6) + 2 x^7 y - 2 x^9 y` (`line 1100`). -/
theorem indecompMeanderGF_three_four_mul :
    indecompMeanderGF {3, 4} * (1 - gfX ^ 2 - gfX ^ 3 * gfY - gfX ^ 4 + gfX ^ 6) =
      (gfX ^ 3 * gfY ^ 3 + gfX ^ 4 * gfY ^ 4) *
          (1 - gfX ^ 2 - gfX ^ 3 * gfY - gfX ^ 4 + gfX ^ 6) +
        2 * gfX ^ 7 * gfY - 2 * gfX ^ 9 * gfY := by
  rw [show indecompMeanderGF {3, 4} * (1 - gfX ^ 2 - gfX ^ 3 * gfY - gfX ^ 4 + gfX ^ 6) =
      indecompMeanderGF {3, 4} - (gfX ^ 2 * gfY ^ 0) * indecompMeanderGF {3, 4} -
      (gfX ^ 3 * gfY ^ 1) * indecompMeanderGF {3, 4} -
      (gfX ^ 4 * gfY ^ 0) * indecompMeanderGF {3, 4} +
      (gfX ^ 6 * gfY ^ 0) * indecompMeanderGF {3, 4} by ring,
    show (gfX ^ 3 * gfY ^ 3 + gfX ^ 4 * gfY ^ 4) *
        (1 - gfX ^ 2 - gfX ^ 3 * gfY - gfX ^ 4 + gfX ^ 6) + 2 * gfX ^ 7 * gfY -
      2 * gfX ^ 9 * gfY = gfX ^ 3 * gfY ^ 3 + gfX ^ 4 * gfY ^ 4 - gfX ^ 5 * gfY ^ 3 -
      gfX ^ 6 * gfY ^ 4 - gfX ^ 6 * gfY ^ 4 + gfX ^ 7 * gfY ^ 1 + gfX ^ 7 * gfY ^ 1 -
      gfX ^ 7 * gfY ^ 3 - gfX ^ 7 * gfY ^ 5 - gfX ^ 8 * gfY ^ 4 - gfX ^ 9 * gfY ^ 1 -
      gfX ^ 9 * gfY ^ 1 + gfX ^ 9 * gfY ^ 3 + gfX ^ 10 * gfY ^ 4 by ring]
  apply ext_bivDeg; intro n k
  simp only [map_sub, map_add, coeff_indecompMeanderGF, bivDeg_zero_apply, bivDeg_one_apply,
    coeff_bivDeg_gfX_pow_mul_gfY_pow_mul, coeff_bivDeg_gfX_pow_mul_gfY_pow, Nat.zero_le,
    and_true, Nat.sub_zero]
  by_cases hn : n ≤ 10
  · rw [indecompCount_three_four_le_ten hn,
      indecompCount_three_four_le_ten (by omega : n - 2 ≤ 10),
      indecompCount_three_four_le_ten (by omega : n - 3 ≤ 10),
      indecompCount_three_four_le_ten (by omega : n - 4 ≤ 10),
      indecompCount_three_four_le_ten (by omega : n - 6 ≤ 10)]
    by_cases hk : k ≤ 5
    · exact_mod_cast range2_eq gf34_coeff_check (by omega) (by omega)
    · simp only [show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega,
        show k ≠ 4 by omega, show k ≠ 5 by omega, show k - 1 ≠ 1 by omega,
        show k - 1 ≠ 2 by omega, show k - 1 ≠ 3 by omega, show k - 1 ≠ 4 by omega,
        and_false, ↓reduceIte, Nat.cast_zero, ite_self, sub_zero, add_zero]
  · have hrec := indecompCount_three_four_rec (by omega : 11 ≤ n) k
    have hn11 : n ≠ 3 ∧ n ≠ 4 ∧ n ≠ 5 ∧ n ≠ 6 ∧ n ≠ 7 ∧ n ≠ 8 ∧ n ≠ 9 ∧ n ≠ 10 := by omega
    simp only [hn11.1, hn11.2.1, hn11.2.2.1, hn11.2.2.2.1, hn11.2.2.2.2.1, hn11.2.2.2.2.2.1,
      hn11.2.2.2.2.2.2.1, hn11.2.2.2.2.2.2.2, false_and, ↓reduceIte,
      show 2 ≤ n by omega, show 3 ≤ n by omega, show 4 ≤ n by omega, show 6 ≤ n by omega]
    by_cases hk : 1 ≤ k
    · simp only [hk, and_self, ↓reduceIte]
      exact_mod_cast (by omega : (indecompCount {3, 4} n k : ℤ) -
        indecompCount {3, 4} (n - 2) k - indecompCount {3, 4} (n - 3) (k - 1) -
        indecompCount {3, 4} (n - 4) k + indecompCount {3, 4} (n - 6) k = 0)
    · have hk0 : k = 0 := by omega
      subst hk0; simp
/-- Explicit bivariate generating function for indecomposable `{3, 4}` meanders (`line 1100`):
`I_{\{3,4\}}(x, y) = x^3 y^3 + x^4 y^4 + \frac{2 x^7 y - 2 x^9 y}{1 - x^2 - x^3 y - x^4 + x^6}`.
-/
theorem indecompMeanderGF_three_four_eq :
    indecompMeanderGF {3, 4} = gfX ^ 3 * gfY ^ 3 + gfX ^ 4 * gfY ^ 4 +
      (2 * gfX ^ 7 * gfY - 2 * gfX ^ 9 * gfY) *
        (1 - gfX ^ 2 - gfX ^ 3 * gfY - gfX ^ 4 + gfX ^ 6)⁻¹ := by
  have hc : MvPowerSeries.constantCoeff
      (1 - gfX ^ 2 - gfX ^ 3 * gfY - gfX ^ 4 + gfX ^ 6 : MvPowerSeries (Fin 2) ℚ) ≠ 0 := by simp
  rw [(MvPowerSeries.eq_mul_inv_iff_mul_eq hc).mpr indecompMeanderGF_three_four_mul,
    sub_mul, add_mul, mul_assoc (gfX ^ 3 * gfY ^ 3 + gfX ^ 4 * gfY ^ 4),
    MvPowerSeries.mul_inv_cancel _ hc, mul_one]; ring
/-- Polynomial equation for Theorem 4.3:
`A_{\{3,4\}}(x, y) ((1 - x^3 y^3 - x^4 y^4)(1 - x^2 - x^3 y - x^4 + x^6) - 2 x^7 y + 2 x^9 y) =
1 - x^2 - x^3 y - x^4 + x^6`. -/
theorem meanderGF_three_four_mul :
    meanderGF {3, 4} * ((1 - gfX ^ 3 * gfY ^ 3 - gfX ^ 4 * gfY ^ 4) *
        (1 - gfX ^ 2 - gfX ^ 3 * gfY - gfX ^ 4 + gfX ^ 6) -
        2 * gfX ^ 7 * gfY + 2 * gfX ^ 9 * gfY) =
      1 - gfX ^ 2 - gfX ^ 3 * gfY - gfX ^ 4 + gfX ^ 6 := by
  have h := meanderGF_mul_eq_of_indecomp indecompMeanderGF_three_four_mul; convert h using 2; ring
/-- Theorem 4.3 (`\label{thm: 34}`, line 1060):
`A_{\{3,4\}}(x, y) = \frac{1 - x^2 - x^3 y - x^4 + x^6}{(1 - x^3 y^3 - x^4 y^4)(1 - x^2 - x^3 y
- x^4 + x^6) - 2 x^7 y + 2 x^9 y}`. -/
theorem meanderGF_three_four_eq :
    meanderGF {3, 4} = (1 - gfX ^ 2 - gfX ^ 3 * gfY - gfX ^ 4 + gfX ^ 6) *
      ((1 - gfX ^ 3 * gfY ^ 3 - gfX ^ 4 * gfY ^ 4) *
        (1 - gfX ^ 2 - gfX ^ 3 * gfY - gfX ^ 4 + gfX ^ 6) -
        2 * gfX ^ 7 * gfY + 2 * gfX ^ 9 * gfY)⁻¹ := by
  convert meanderGF_eq_mul_inv_of_indecomp indecompMeanderGF_three_four_mul (by simp) using 3
  ring
/-- Theorem 4.3 (`\label{thm: 34}`, line 1072): for any `c ≥ 1`,
`A_{\{3c, 4c\}}(x, y) = A_{\{3, 4\}}(x^c, y^c)`. -/
theorem meanderGF_three_four_scale {c : ℕ} (hc : 1 ≤ c) :
    meanderGF {3 * c, 4 * c} = MvPowerSeries.subst
      (fun s : Fin 2 ↦ (MvPowerSeries.X s : MvPowerSeries (Fin 2) ℚ) ^ c)
      (meanderGF {3, 4}) := pair_scale_eq 3 4 hc
/-- Explicit scaled rational form for `A_{\{3c, 4c\}}(x, y)` (`c ≥ 1`). -/
theorem meanderGF_three_four_scale_eq {c : ℕ} (hc : 1 ≤ c) :
    meanderGF {3 * c, 4 * c} =
      (1 - gfX ^ (2 * c) - gfX ^ (3 * c) * gfY ^ c - gfX ^ (4 * c) + gfX ^ (6 * c)) *
      ((1 - gfX ^ (3 * c) * gfY ^ (3 * c) - gfX ^ (4 * c) * gfY ^ (4 * c)) *
        (1 - gfX ^ (2 * c) - gfX ^ (3 * c) * gfY ^ c - gfX ^ (4 * c) + gfX ^ (6 * c)) -
        2 * gfX ^ (7 * c) * gfY ^ c + 2 * gfX ^ (9 * c) * gfY ^ c)⁻¹ := by
  rw [pair_scale_subst_rw hc meanderGF_three_four_mul (by simp)]
  simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat,
    MvPowerSeries.substAlgHom_X, ← pow_mul, Nat.mul_comm c 2, Nat.mul_comm c 3,
    Nat.mul_comm c 4, Nat.mul_comm c 6, Nat.mul_comm c 7, Nat.mul_comm c 9]

end Papers.arxiv_2512_05890
end
