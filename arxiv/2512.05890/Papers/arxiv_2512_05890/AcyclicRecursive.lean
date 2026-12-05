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
public import Papers.arxiv_2512_05890.AcyclicOneJ
import Mathlib.Tactic.Linarith

/-!
# Recursive Enumeration for Acyclic Sets `{1, j}` (Lemma 3.3 and Example 3.4)

Formalization of `bMeanders`, `cMeanders`, `bCount`, `cCount`, `bTotalCount`, `cTotalCount`,
Lemma 3.3, and Example 3.4 (`lines 603–765`, formalized in
`example_3_4_verification`) of Kassie Archer, Aaron Geary, and Robert P. Laudone, *Seaweed algebras
with restricted part sizes* (`arXiv:2512.05890v3`) under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2512_05890

/-! ### Prefix-constrained sets `bMeanders`, `cMeanders` and counts -/

/-- Indecomposable `{1, j}` meanders of length `n` starting with `j` on one side and `1^ℓ` on
the other (`b_{n,k}^\ell(\{1, j\})` carrier). -/
noncomputable def bMeanders (j ℓ n : ℕ) : Finset (Meander n) := by
  classical exact if hj : 0 < j then (restrictedIndecompMeanders {1, j} n).filter fun M ↦
    (CompStartsWith M.upper (.single j hj) ∧ CompStartsWith M.lower (.ones ℓ)) ∨
    (CompStartsWith M.lower (.single j hj) ∧ CompStartsWith M.upper (.ones ℓ)) else ∅

/-- Indecomposable `{1, j}` meanders of length `n` starting with `j` on one side and `1^ℓ | j` on
the other (`c_{n,k}^\ell(\{1, j\})` carrier). -/
noncomputable def cMeanders (j ℓ n : ℕ) : Finset (Meander n) := by
  classical exact if hj : 0 < j then (restrictedIndecompMeanders {1, j} n).filter fun M ↦
    (CompStartsWith M.upper (.single j hj) ∧ CompStartsWith M.lower ((Composition.ones ℓ).append
      (.single j hj))) ∨ (CompStartsWith M.lower (.single j hj) ∧
      CompStartsWith M.upper ((Composition.ones ℓ).append (.single j hj))) else ∅

/-- Number `b_{n,k}^\ell(\{1, j\})` of meanders in `bMeanders j ℓ n` with index `k`. -/
noncomputable def bCount (j ℓ n k : ℕ) : ℕ := by
  classical exact ((bMeanders j ℓ n).filter fun M ↦ M.meanderIndex = k).card

/-- Number `c_{n,k}^\ell(\{1, j\})` of meanders in `cMeanders j ℓ n` with index `k`. -/
noncomputable def cCount (j ℓ n k : ℕ) : ℕ := by
  classical exact ((cMeanders j ℓ n).filter fun M ↦ M.meanderIndex = k).card

/-- Unindexed count `b_n^\ell(\{1, j\}) = |bMeanders j ℓ n|`. -/
noncomputable def bTotalCount (j ℓ n : ℕ) : ℕ := (bMeanders j ℓ n).card

/-- Unindexed count `c_n^\ell(\{1, j\}) = |cMeanders j ℓ n|`. -/
noncomputable def cTotalCount (j ℓ n : ℕ) : ℕ := (cMeanders j ℓ n).card

theorem bCount_def (j ℓ n k : ℕ) [DecidablePred fun M : Meander n ↦ M.meanderIndex = k] :
    bCount j ℓ n k = ((bMeanders j ℓ n).filter fun M ↦ M.meanderIndex = k).card := by
  classical unfold bCount; convert rfl

theorem cCount_def (j ℓ n k : ℕ) [DecidablePred fun M : Meander n ↦ M.meanderIndex = k] :
    cCount j ℓ n k = ((cMeanders j ℓ n).filter fun M ↦ M.meanderIndex = k).card := by
  classical unfold cCount; convert rfl

theorem bTotalCount_def (j ℓ n : ℕ) : bTotalCount j ℓ n = (bMeanders j ℓ n).card := by rfl

theorem cTotalCount_def (j ℓ n : ℕ) : cTotalCount j ℓ n = (cMeanders j ℓ n).card := by rfl

private lemma sum_le_of_prefix {n : ℕ} {L : List ℕ} {c : Composition n} (h : L <+: c.blocks) :
    L.sum ≤ n := by
  rcases h with ⟨_, hr⟩; have hs := congr_arg List.sum hr; simp [c.blocks_sum] at hs; omega

private lemma not_mem_of_not_pos {j n : ℕ} (hj : ¬ 0 < j) {P Q : Prop} {M : Meander n} :
    ¬ (M.IsIndecomposable ∧ M.HasPartsIn {1, j} ∧
      (([j] <+: M.upper.blocks ∧ P) ∨ ([j] <+: M.lower.blocks ∧ Q))) := fun ⟨_, _, h⟩ ↦
  h.elim (fun ⟨u, _⟩ ↦ hj (M.upper.blocks_pos (u.subset (by simp))))
    (fun ⟨l, _⟩ ↦ hj (M.lower.blocks_pos (l.subset (by simp))))

@[simp] theorem mem_bMeanders_iff_blocks {j ℓ n : ℕ} {M : Meander n} :
    M ∈ bMeanders j ℓ n ↔ M.IsIndecomposable ∧ M.HasPartsIn {1, j} ∧
      (([j] <+: M.upper.blocks ∧ List.replicate ℓ 1 <+: M.lower.blocks) ∨
       ([j] <+: M.lower.blocks ∧ List.replicate ℓ 1 <+: M.upper.blocks)) := by
  by_cases hj : 0 < j; · classical simp [bMeanders, hj, and_assoc]
  simpa [bMeanders, hj] using not_mem_of_not_pos hj

@[simp] theorem mem_cMeanders_iff_blocks {j ℓ n : ℕ} {M : Meander n} :
    M ∈ cMeanders j ℓ n ↔ M.IsIndecomposable ∧ M.HasPartsIn {1, j} ∧
      (([j] <+: M.upper.blocks ∧ List.replicate ℓ 1 ++ [j] <+: M.lower.blocks) ∨
       ([j] <+: M.lower.blocks ∧ List.replicate ℓ 1 ++ [j] <+: M.upper.blocks)) := by
  by_cases hj : 0 < j; · classical simp [cMeanders, hj, and_assoc]
  simpa [cMeanders, hj] using not_mem_of_not_pos hj

/-- When `n < j`, `bMeanders j ℓ n` is empty. -/
@[simp] theorem bMeanders_eq_empty_of_lt {j ℓ n : ℕ} (hnj : n < j) : bMeanders j ℓ n = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun _ hM ↦ by
    rcases (mem_bMeanders_iff_blocks.mp hM).2.2 with ⟨h, _⟩ | ⟨h, _⟩ <;>
      have := sum_le_of_prefix h <;> simp at this <;> omega

/-- When `n < j`, `bCount j ℓ n k = 0`. -/
theorem bCount_eq_zero_of_lt {j ℓ n k : ℕ} (hnj : n < j) : bCount j ℓ n k = 0 := by
  classical rw [bCount_def, bMeanders_eq_empty_of_lt hnj]; simp

/-- When `n < j`, `bTotalCount j ℓ n = 0`. -/
theorem bTotalCount_eq_zero_of_lt {j ℓ n : ℕ} (hnj : n < j) : bTotalCount j ℓ n = 0 := by
  rw [bTotalCount_def, bMeanders_eq_empty_of_lt hnj, Finset.card_empty]

/-- For `1 ≤ n`, `bCount j ℓ n 0 = 0`. -/
theorem bCount_eq_zero_of_zero {j ℓ n : ℕ} (hn : 1 ≤ n) : bCount j ℓ n 0 = 0 := by
  classical rw [bCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun M _ _ ↦ absurd (M.one_le_meanderIndex hn) (by omega)

/-- For `1 ≤ n`, `cCount j ℓ n 0 = 0`. -/
theorem cCount_eq_zero_of_zero {j ℓ n : ℕ} (hn : 1 ≤ n) : cCount j ℓ n 0 = 0 := by
  classical rw [cCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun M _ _ ↦ absurd (M.one_le_meanderIndex hn) (by omega)

/-! ### Partial-sum helpers and swap halving -/

private lemma mem_partialSums_append {a b x : ℕ} (c₁ : Composition a) (c₂ : Composition b) :
    x ∈ partialSums (c₁.append c₂) ↔ x ∈ partialSums c₁ ∨ ∃ y ∈ partialSums c₂, x = a + y := by
  have hsz (k : ℕ) : (c₁.append c₂).sizeUpTo k =
      if k ≤ c₁.length then c₁.sizeUpTo k else a + c₂.sizeUpTo (k - c₁.length) := by
    rw [Composition.sizeUpTo, Composition.append_blocks]; split_ifs with hk
    · rw [List.take_append_of_le_length hk]; rfl
    · rw [List.take_append, List.take_of_length_le (by dsimp [Composition.length] at hk; omega),
        List.sum_append, c₁.blocks_sum]; rfl
  simp only [mem_partialSums_iff]; refine ⟨fun ⟨i, hi⟩ ↦ ?_, ?_⟩
  · subst hi; rw [hsz]; split_ifs with hi
    · exact Or.inl ⟨⟨i.val, by omega⟩, rfl⟩
    · refine Or.inr ⟨_, ⟨⟨i.val - c₁.length, ?_⟩, rfl⟩, by congr 2; dsimp; omega⟩
      have := i.isLt; simp [Composition.length, Composition.append_blocks] at *; omega
  · rintro (⟨i, rfl⟩ | ⟨y, ⟨j, rfl⟩, rfl⟩)
    · exact ⟨⟨i.val, by simp [Composition.length, Composition.append_blocks]; omega⟩,
        by rw [hsz, ite_eq_left_iff.mpr (by dsimp; omega)]⟩
    · exact ⟨⟨c₁.length + j.val, by simp [Composition.length, Composition.append_blocks]⟩,
        by rw [hsz, ite_eq_right_iff.mpr (by dsimp; omega)]; congr 2; dsimp; omega⟩

private lemma partialSums_subset_of_prefix {n a : ℕ} {c : Composition n} {p : Composition a}
    (hp : CompStartsWith c p) : partialSums p ⊆ partialSums c := fun _ hx ↦ by
  rcases exists_of_compStartsWith hp with ⟨_, _, hq⟩
  rw [← hq, partialSums_cast, mem_partialSums_append]; exact Or.inl hx

private lemma isIndecomposable_prefix_swap {k₁ ℓ₁ j ℓ₂ n : ℕ} (hj : 0 < j) (hℓ₁ : ℓ₁ < k₁)
    (hkn : k₁ ≤ n) (hℓ₂ : ℓ₂ < j) (hm : k₁ - ℓ₁ = j - ℓ₂) (lam₁ : Composition k₁)
    (mu₁ : Composition ℓ₁) (α : Composition (n - k₁)) (β : Composition (n - ℓ₁))
    (hdisj : ∀ x ∈ partialSums lam₁, x < k₁ → x ∉ partialSums mu₁ ∧ x < ℓ₁) :
    (⟨lam₁.append α, (mu₁.append β).cast (by omega)⟩ :
        Meander (k₁ + (n - k₁))).IsIndecomposable ↔
      (⟨(Composition.single j hj).append α, ((Composition.ones ℓ₂).append β).cast (by omega)⟩ :
        Meander (j + (n - k₁))).IsIndecomposable := by
  rw [Meander.isIndecomposable_def, Meander.isIndecomposable_def,
    Meander.isDecomposable_iff_exists_common_lt, Meander.isDecomposable_iff_exists_common_lt]
  have hkℓ : k₁ + ℓ₂ = j + ℓ₁ := by omega
  simp only [show 1 ≤ k₁ + (n - k₁) by omega, show 1 ≤ j + (n - k₁) by omega, true_and,
    partialSums_cast, mem_partialSums_append, partialSums_single, partialSums_ones,
    Finset.mem_singleton, Finset.mem_Icc, not_iff_not]
  refine ⟨fun ⟨x, _, hU, hL⟩ ↦ ?_, fun ⟨y, _, hU, hL⟩ ↦ ?_⟩
  · rcases hL with hmu | ⟨b, hb, _⟩
    · have := bounds_of_mem_partialSums hmu; rcases hU with hlam | ⟨a, ha, _⟩
      · have := (bounds_of_mem_partialSums hlam).2
        by_cases hlt : x < k₁ <;> [exact absurd hmu (hdisj x hlam hlt).1; omega]
      · have := (bounds_of_mem_partialSums ha).1; omega
    · have := (bounds_of_mem_partialSums hb).1; rcases hU with hlam | ⟨a, ha, _⟩
      · rcases lt_or_eq_of_le (bounds_of_mem_partialSums hlam).2 with hlt | _
        · exact absurd (hdisj x hlam hlt).2 (by omega)
        · exact ⟨j, by omega, Or.inl rfl, Or.inr ⟨b, hb, Nat.add_left_cancel (by linarith)⟩⟩
      · exact ⟨j + a, by omega, Or.inr ⟨a, ha, rfl⟩,
          Or.inr ⟨b, hb, Nat.add_left_cancel (by linarith)⟩⟩
  · rcases hU with hyj | ⟨a, ha, _⟩ <;> rcases hL with ⟨_, _⟩ | ⟨b, hb, _⟩
    · omega
    · exact ⟨k₁, by omega, Or.inl (self_mem_partialSums lam₁ (by omega)),
        Or.inr ⟨b, hb, Nat.add_right_cancel (by linarith)⟩⟩
    · have := (bounds_of_mem_partialSums ha).1; omega
    · exact ⟨k₁ + a, by omega, Or.inr ⟨a, ha, rfl⟩,
        Or.inr ⟨b, hb, Nat.add_right_cancel (by linarith)⟩⟩

private lemma not_prefix_single_and_ones {j ℓ : ℕ} (hj : 2 ≤ j) (hℓ : 1 ≤ ℓ) {L₁ L₂ : List ℕ}
    (h1 : [j] <+: L₁) (h2 : List.replicate ℓ 1 <+: L₂) : L₁ ≠ L₂ := by
  rintro rfl; rw [show ℓ = (ℓ - 1) + 1 by omega, List.replicate_succ] at h2
  rcases h1 with ⟨_, ht₁⟩; rcases h2 with ⟨_, ht₂⟩
  have heq := ht₁.trans ht₂.symm; simp only [List.cons_append, List.cons.injEq] at heq; omega

private abbrev PreFilt {a b n : ℕ} (p : Composition a) (q : Composition b)
    (R : Meander n → Prop) (M : Meander n) : Prop :=
  CompStartsWith M.upper p ∧ CompStartsWith M.lower q ∧ R M

private abbrev onesJ (ℓ j : ℕ) (hj : 0 < j) : Composition (ℓ + j) :=
  (Composition.ones ℓ).append (.single j hj)

private lemma swap_filter_two_mul {a j n : ℕ} (hj : 2 ≤ j) (hj0 : 0 < j) (p : Composition a)
    (hp : ∃ ℓ ≥ 1, List.replicate ℓ 1 <+: p.blocks) (S : Finset (Meander n))
    (hS : ∀ M : Meander n, M ∈ S ↔ M ∈ restrictedIndecompMeanders {1, j} n ∧
      ((CompStartsWith M.upper (.single j hj0) ∧ CompStartsWith M.lower p) ∨
       (CompStartsWith M.lower (.single j hj0) ∧ CompStartsWith M.upper p)))
    (R : Meander n → Prop) (hR : ∀ M : Meander n, R M.swap ↔ R M) [DecidablePred R]
    [DecidablePred (PreFilt (.single j hj0) p R)] [DecidablePred (PreFilt p (.single j hj0) R)] :
    (S.filter R).card =
      2 * ((restrictedIndecompMeanders {1, j} n).filter (PreFilt (.single j hj0) p R)).card ∧
    (S.filter R).card =
      2 * ((restrictedIndecompMeanders {1, j} n).filter (PreFilt p (.single j hj0) R)).card := by
  classical
  let s := (restrictedIndecompMeanders {1, j} n).filter R
  let fP := s.filter fun M ↦ CompStartsWith M.upper (.single j hj0) ∧ CompStartsWith M.lower p
  let fQ := s.filter fun M ↦ CompStartsWith M.upper p ∧ CompStartsWith M.lower (.single j hj0)
  have hdisj : Disjoint fP fQ := Finset.disjoint_filter.mpr fun M _ ⟨hu, _⟩ ⟨hup, _⟩ ↦ by
    rcases hp with ⟨ℓ, hℓ, hrep⟩
    exact not_prefix_single_and_ones hj hℓ (by simpa using hu)
      (hrep.trans ((compStartsWith_iff _ _).mp hup)) rfl
  have hs {M : Meander n} (hM : M ∈ s) : M.swap ∈ s := by
    simp only [s, Finset.mem_filter, mem_restrictedIndecompMeanders_iff] at hM ⊢
    exact ⟨⟨(Meander.isIndecomposable_swap_iff M).mpr hM.1.1,
      Meander.hasPartsIn_swap_iff.mpr hM.1.2⟩, (hR M).mpr hM.2⟩
  have hbij : fP.card = fQ.card := Finset.card_bij (fun M _ ↦ M.swap)
    (fun M hM ↦ by simp only [fP, fQ, Finset.mem_filter] at hM ⊢; exact ⟨hs hM.1, hM.2.2, hM.2.1⟩)
    (fun _ _ _ _ h ↦ by simpa using congr_arg Meander.swap h)
    (fun M hM ↦ ⟨M.swap, by
      simp only [fP, fQ, Finset.mem_filter] at hM ⊢; exact ⟨hs hM.1, hM.2.2, hM.2.1⟩, by simp⟩)
  rw [show S.filter R = fP ∪ fQ from by ext M; simp [s, fP, fQ, hS]; tauto,
    Finset.card_union_of_disjoint hdisj]
  refine ⟨?_, ?_⟩ <;> [rw [← hbij, ← two_mul]; rw [hbij, ← two_mul]] <;>
    (congr 2; ext M; simp only [s, fP, fQ, PreFilt, Finset.mem_filter]; tauto)

private lemma bMeanders_filter_two_mul {j ℓ n : ℕ} (hj : 2 ≤ j) (hj0 : 0 < j) (hℓ : 1 ≤ ℓ)
    (R : Meander n → Prop) (hR : ∀ M : Meander n, R M.swap ↔ R M) [DecidablePred R]
    [DecidablePred (PreFilt (.single j hj0) (.ones ℓ) R)] :
    ((bMeanders j ℓ n).filter R).card = 2 * ((restrictedIndecompMeanders {1, j} n).filter
      (PreFilt (.single j hj0) (.ones ℓ) R)).card := by
  classical
  exact (swap_filter_two_mul hj hj0 (.ones ℓ) ⟨ℓ, hℓ, by simp⟩ (bMeanders j ℓ n)
    (fun M ↦ by simp [bMeanders, hj0, and_assoc]) R hR).1

private lemma cMeanders_filter_two_mul {j ℓ n : ℕ} (hj : 2 ≤ j) (hj0 : 0 < j) (hℓ : 1 ≤ ℓ)
    (R : Meander n → Prop) (hR : ∀ M : Meander n, R M.swap ↔ R M) [DecidablePred R]
    [DecidablePred (PreFilt (.single j hj0) (onesJ ℓ j hj0) R)]
    [DecidablePred (PreFilt (onesJ ℓ j hj0) (.single j hj0) R)] :
    ((cMeanders j ℓ n).filter R).card = 2 * ((restrictedIndecompMeanders {1, j} n).filter
      (PreFilt (.single j hj0) (onesJ ℓ j hj0) R)).card ∧
    ((cMeanders j ℓ n).filter R).card = 2 * ((restrictedIndecompMeanders {1, j} n).filter
      (PreFilt (onesJ ℓ j hj0) (.single j hj0) R)).card := by
  classical
  exact swap_filter_two_mul hj hj0 (onesJ ℓ j hj0)
    ⟨ℓ, hℓ, by simp [Composition.append_blocks]⟩ (cMeanders j ℓ n)
    (fun M ↦ by simp [cMeanders, hj0, and_assoc]) R hR

/-! ### Recursions 1 and 2 (`bMeanders` / `cMeanders` partitions) -/

private lemma prefix_singleton_iff_firstPart {n a : ℕ} (hn : 1 ≤ n) (c : Composition n) :
    [a] <+: c.blocks ↔ firstPart c = a := by
  rcases h : c.blocks with _ | ⟨_, _⟩ <;>
    [exact absurd ((Composition.blocks_eq_nil c).mp h) (by omega);
     simp [firstPart_def, h, List.cons_prefix_iff]]

private lemma bMeanders_one_eq_restrictedIndecomp {j n : ℕ} (hj : 2 ≤ j) (hjn : j < n) :
    bMeanders j 1 n = restrictedIndecompMeanders {1, j} n := by
  ext M; simp only [mem_bMeanders_iff_blocks, mem_restrictedIndecompMeanders_iff,
    List.replicate_one, prefix_singleton_iff_firstPart (by omega : 1 ≤ n)]
  refine ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun ⟨hInd, hparts⟩ ↦ ⟨hInd, hparts, ?_⟩⟩
  rw [Meander.hasPartsIn_iff] at hparts
  have hnot (a : ℕ) (ha : 0 < a) (han : a < n) (hau : firstPart M.upper = a)
      (hal : firstPart M.lower = a) : False := by
    have hp {c : Composition n} (hc : firstPart c = a) : a ∈ partialSums c :=
      partialSums_subset_of_prefix (p := .single a ha) (by simp [compStartsWith_iff,
        prefix_singleton_iff_firstPart (by omega : 1 ≤ n), hc]) (by simp)
    have hm := Finset.mem_inter.mpr ⟨hp hau, hp hal⟩
    rw [(M.isIndecomposable_iff_inter_partialSums (by omega)).mp hInd, Finset.mem_singleton] at hm
    omega
  have hu1 := (hasPartsIn_iff.mp hparts.1) _ (firstPart_mem_blocks M.upper (by omega))
  have hl1 := (hasPartsIn_iff.mp hparts.2) _ (firstPart_mem_blocks M.lower (by omega))
  rcases hu1 with h1 | h1 <;> rcases hl1 with h2 | h2 <;>
    first | exact (hnot 1 one_pos (by omega) h1 h2).elim | exact Or.inr ⟨h2, h1⟩ |
      exact Or.inl ⟨h1, h2⟩ | exact (hnot j (by omega) hjn h1 h2).elim

/-- Sharp-threshold Recursion 1 (first equality): for `2 ≤ j < n`,
`i_{n,k}^{\{1,j\}} = b_{n,k}^1(\{1, j\})`. -/
theorem indecompCount_one_j_eq_bCount_one {j n : ℕ} (hj : 2 ≤ j) (hjn : j < n) (k : ℕ) :
    indecompCount {1, j} n k = bCount j 1 n k := by
  classical rw [indecompCount_def, bCount_def, bMeanders_one_eq_restrictedIndecomp hj hjn]

/-- Unindexed Recursion 1 (first equality): for `2 ≤ j < n`,
`i_n^{\{1,j\}} = b_n^1(\{1, j\})`. -/
theorem indecompTotalCount_one_j_eq_bTotalCount_one {j n : ℕ} (hj : 2 ≤ j) (hjn : j < n) :
    indecompTotalCount {1, j} n = bTotalCount j 1 n := by
  rw [indecompTotalCount_def, bTotalCount_def, bMeanders_one_eq_restrictedIndecomp hj hjn]

private lemma bMeanders_split_union {j ℓ n : ℕ} (hj : 2 ≤ j) (hℓ1 : 1 ≤ ℓ) (hℓj : ℓ < j) :
    bMeanders j ℓ n = bMeanders j (ℓ + 1) n ∪ cMeanders j ℓ n ∧
      Disjoint (bMeanders j (ℓ + 1) n) (cMeanders j ℓ n) := by
  have hnext : ∀ {c₁ c₂ : Composition n}, HasPartsIn {1, j} c₂ → [j] <+: c₁.blocks →
      List.replicate ℓ 1 <+: c₂.blocks →
      List.replicate (ℓ + 1) 1 <+: c₂.blocks ∨ List.replicate ℓ 1 ++ [j] <+: c₂.blocks := by
    rintro c₁ c₂ hc₂ h1 ⟨_ | ⟨a, r'⟩, hr⟩
    · have := sum_le_of_prefix h1; have hs := congr_arg List.sum hr.symm
      simp [c₂.blocks_sum] at this hs; omega
    · rcases (hasPartsIn_iff.mp hc₂) a (hr ▸ by simp) with rfl | rfl <;>
        [exact Or.inl ⟨r', by rw [← hr, List.replicate_succ']; simp⟩; exact Or.inr ⟨r', by simpa⟩]
  refine ⟨?_, Finset.disjoint_left.mpr fun M hb hc ↦ ?_⟩
  · ext M; simp only [Finset.mem_union, mem_bMeanders_iff_blocks, mem_cMeanders_iff_blocks]
    refine ⟨fun ⟨hI, hP, h⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases h with ⟨hu, hl⟩ | ⟨hl, hu⟩
      · rcases hnext (Meander.hasPartsIn_iff.mp hP).2 hu hl with hl' | hl' <;>
          [left; right] <;> exact ⟨hI, hP, Or.inl ⟨hu, hl'⟩⟩
      · rcases hnext (Meander.hasPartsIn_iff.mp hP).1 hl hu with hu' | hu' <;>
          [left; right] <;> exact ⟨hI, hP, Or.inr ⟨hl, hu'⟩⟩
    · have hsub : List.replicate ℓ 1 <+: List.replicate (ℓ + 1) 1 :=
        ⟨[1], (List.replicate_succ' (n := ℓ) (a := 1)).symm⟩
      rcases h with ⟨hI, hP, h⟩ | ⟨hI, hP, h⟩
      · exact ⟨hI, hP, h.imp (fun ⟨u, l⟩ ↦ ⟨u, hsub.trans l⟩) (fun ⟨l, u⟩ ↦ ⟨l, hsub.trans u⟩)⟩
      · exact ⟨hI, hP, h.imp (fun ⟨u, l⟩ ↦ ⟨u, (List.prefix_append _ _).trans l⟩)
          (fun ⟨l, u⟩ ↦ ⟨l, (List.prefix_append _ _).trans u⟩)⟩
  · rw [mem_bMeanders_iff_blocks] at hb; rw [mem_cMeanders_iff_blocks] at hc
    have hc0 : ∀ {L : List ℕ}, List.replicate (ℓ + 1) 1 <+: L →
        List.replicate ℓ 1 ++ [j] <+: L → False := fun ⟨_, ht₁⟩ ⟨_, ht₂⟩ ↦ by
      rw [List.replicate_succ'] at ht₁; have := ht₁.trans ht₂.symm; simp at this; omega
    rcases hb.2.2 with ⟨hbU, hbL⟩ | ⟨hbL, hbU⟩ <;> rcases hc.2.2 with ⟨hcU, hcL⟩ | ⟨hcL, hcU⟩ <;>
      first | exact hc0 hbL hcL | exact hc0 hbU hcU |
        exact not_prefix_single_and_ones hj hℓ1 hbU ((List.prefix_append _ _).trans hcU) rfl |
        exact not_prefix_single_and_ones hj hℓ1 hbL ((List.prefix_append _ _).trans hcL) rfl

/-- Additive Recursion 2 (`bCount`): for `2 ≤ j`, `1 ≤ ℓ < j`,
`b_{n,k}^\ell(\{1, j\}) = b_{n,k}^{\ell+1}(\{1, j\}) + c_{n,k}^\ell(\{1, j\})`. -/
theorem bCount_eq_succ_add {j ℓ : ℕ} (hj : 2 ≤ j) (hℓ1 : 1 ≤ ℓ) (hℓj : ℓ < j) (n k : ℕ) :
    bCount j ℓ n k = bCount j (ℓ + 1) n k + cCount j ℓ n k := by
  classical have ⟨hun, hdisj⟩ := bMeanders_split_union (n := n) hj hℓ1 hℓj
  rw [bCount_def, bCount_def, cCount_def, hun, Finset.filter_union]
  exact Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)

/-- Sharp-threshold Recursion 2 (`bCount`): for `2 ≤ j`, `1 ≤ ℓ < j`,
`b_{n,k}^{\ell+1}(\{1, j\}) = b_{n,k}^\ell(\{1, j\}) - c_{n,k}^\ell(\{1, j\})`. -/
theorem bCount_succ_eq_sub {j ℓ : ℕ} (hj : 2 ≤ j) (hℓ1 : 1 ≤ ℓ) (hℓj : ℓ < j) (n k : ℕ) :
    bCount j (ℓ + 1) n k = bCount j ℓ n k - cCount j ℓ n k :=
  Nat.eq_sub_of_add_eq (bCount_eq_succ_add hj hℓ1 hℓj n k).symm

/-- Additive unindexed Recursion 2 (`bTotalCount`): for `2 ≤ j`, `1 ≤ ℓ < j`,
`b_n^\ell(\{1, j\}) = b_n^{\ell+1}(\{1, j\}) + c_n^\ell(\{1, j\})`. -/
theorem bTotalCount_eq_succ_add {j ℓ : ℕ} (hj : 2 ≤ j) (hℓ1 : 1 ≤ ℓ) (hℓj : ℓ < j) (n : ℕ) :
    bTotalCount j ℓ n = bTotalCount j (ℓ + 1) n + cTotalCount j ℓ n := by
  have ⟨hun, hdisj⟩ := bMeanders_split_union (n := n) hj hℓ1 hℓj
  rw [bTotalCount_def, bTotalCount_def, cTotalCount_def, hun]
  exact Finset.card_union_of_disjoint hdisj

/-- Unindexed Recursion 2 (`bTotalCount`): for `2 ≤ j`, `1 ≤ ℓ < j`,
`b_n^{\ell+1}(\{1, j\}) = b_n^\ell(\{1, j\}) - c_n^\ell(\{1, j\})`. -/
theorem bTotalCount_succ_eq_sub {j ℓ : ℕ} (hj : 2 ≤ j) (hℓ1 : 1 ≤ ℓ) (hℓj : ℓ < j) (n : ℕ) :
    bTotalCount j (ℓ + 1) n = bTotalCount j ℓ n - cTotalCount j ℓ n :=
  Nat.eq_sub_of_add_eq (bTotalCount_eq_succ_add hj hℓ1 hℓj n).symm

private lemma bMeanders_eq_empty_of_le {j ℓ n : ℕ} (hj : 1 ≤ j) (hjℓ : j ≤ ℓ) (hjn : j < n) :
    bMeanders j ℓ n = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun M hM ↦ by
  have hinter {c₁ c₂ : Composition n} (h1 : [j] <+: c₁.blocks)
      (h2 : List.replicate ℓ 1 <+: c₂.blocks) : j ∈ partialSums c₁ ∩ partialSums c₂ :=
    Finset.mem_inter.mpr ⟨partialSums_subset_of_prefix (p := .single j hj)
      (by simpa [compStartsWith_iff] using h1) (by simp), partialSums_subset_of_prefix
      (p := .ones ℓ) (by simpa [compStartsWith_iff] using h2) (by simp; omega)⟩
  rcases mem_bMeanders_iff_blocks.mp hM with ⟨hInd, _, h⟩
  have hm := h.elim (fun ⟨u, l⟩ ↦ hinter u l)
    fun ⟨l, u⟩ ↦ by rw [Finset.inter_comm]; exact hinter l u
  rw [(M.isIndecomposable_iff_inter_partialSums (by omega)).mp hInd, Finset.mem_singleton] at hm
  omega

private lemma cMeanders_eq_empty_of_le {j ℓ n : ℕ} (hj : 1 ≤ j) (hjℓ : j ≤ ℓ) (hjn : j < n) :
    cMeanders j ℓ n = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun M hM ↦ by
  rcases mem_cMeanders_iff_blocks.mp hM with ⟨hI, hP, h⟩
  exact Finset.notMem_empty M <| bMeanders_eq_empty_of_le hj hjℓ hjn ▸
    mem_bMeanders_iff_blocks.mpr ⟨hI, hP, h.imp
      (fun ⟨u, l⟩ ↦ ⟨u, (List.prefix_append _ _).trans l⟩)
      (fun ⟨l, u⟩ ↦ ⟨l, (List.prefix_append _ _).trans u⟩)⟩

private lemma telescope_add {j : ℕ} (hj : 2 ≤ j) (f g : ℕ → ℕ)
    (hstep : ∀ ℓ, 1 ≤ ℓ → ℓ < j → f ℓ = f (ℓ + 1) + g ℓ) (hfj : f j = 0) :
    f 1 = ∑ ℓ ∈ Finset.Icc 1 (j - 1), g ℓ := by
  have htel (t : ℕ) (h1 : 1 ≤ t) (ht : t ≤ j - 1) :
      f 1 = f (t + 1) + ∑ ℓ ∈ Finset.Icc 1 t, g ℓ := by
    induction t, h1 using Nat.le_induction with
    | base => simpa using hstep 1 le_rfl (by omega)
    | succ t _ ih => rw [Finset.sum_Icc_succ_top (by omega), ih (by omega),
        hstep (t + 1) (by omega) (by omega)]; omega
  have h := htel (j - 1) (by omega) le_rfl
  rwa [show j - 1 + 1 = j by omega, hfj, zero_add] at h

/-- Sharp-threshold Recursion 1 (second equality): for `2 ≤ j < n`,
`b_{n,k}^1(\{1, j\}) = \sum_{\ell=1}^{j-1} c_{n,k}^\ell(\{1, j\})`. -/
theorem bCount_one_eq_sum_cCount {j n : ℕ} (hj : 2 ≤ j) (hjn : j < n) (k : ℕ) :
    bCount j 1 n k = ∑ ℓ ∈ Finset.Icc 1 (j - 1), cCount j ℓ n k :=
  telescope_add hj _ _ (fun ℓ h1 h2 ↦ bCount_eq_succ_add hj h1 h2 n k)
    (by classical rw [bCount_def, bMeanders_eq_empty_of_le (by omega) le_rfl hjn]; simp)

/-- Unindexed Recursion 1 (second equality): for `2 ≤ j < n`,
`b_n^1(\{1, j\}) = \sum_{\ell=1}^{j-1} c_n^\ell(\{1, j\})`. -/
theorem bTotalCount_one_eq_sum_cTotalCount {j n : ℕ} (hj : 2 ≤ j) (hjn : j < n) :
    bTotalCount j 1 n = ∑ ℓ ∈ Finset.Icc 1 (j - 1), cTotalCount j ℓ n :=
  telescope_add hj _ _ (fun ℓ h1 h2 ↦ bTotalCount_eq_succ_add hj h1 h2 n)
    (by rw [bTotalCount_def, bMeanders_eq_empty_of_le (by omega) le_rfl hjn, Finset.card_empty])

/-! ### Common `P₂ = \frac{j}{1^a | 1^b}` helper and Recursion 3 (`cCount_ge_half_eq`) -/

private lemma single_ones_lowerArc {j a b : ℕ} (hj : 0 < j) (hab : a + b = j) (v : Fin j) :
    (⟨.single j hj, ((Composition.ones a).append (.ones b)).cast hab⟩ : Meander j).lowerArc v =
      v := by
  have heq : ((Composition.ones a).append (.ones b)).cast hab = .ones j :=
    Composition.ext (by simp [hab])
  rw [Meander.lowerArc_def, heq, compArcPerm_ones]; rfl

private lemma single_ones_meanderIndex {j a b : ℕ} (hj : 0 < j) (hab : a + b = j) :
    (⟨.single j hj, ((Composition.ones a).append (.ones b)).cast hab⟩ : Meander j).meanderIndex =
      (j + 1) / 2 := by
  set P : Meander j := ⟨.single j hj, ((Composition.ones a).append (.ones b)).cast hab⟩
  have h2 := two_mul_meanderIndex_of_isAcyclic <| P.isAcyclic_iff_forall_path.mpr fun C ↦
    let ⟨v, hv⟩ := C.nonempty_supp
    (P.isPathComponent_def C).mpr ⟨v, hv, Or.inr (single_ones_lowerArc hj hab v)⟩
  have hl : P.lower = .ones j := Composition.ext (by simp [P, hab])
  rw [show P.upper = .single j hj from rfl, hl, oddPartsCount_single hj, oddPartsCount_ones] at h2
  omega

private lemma single_ones_reachable_iff {j a b : ℕ} (hj : 0 < j) (hab : a + b = j) (u v : Fin j) :
    (⟨.single j hj, ((Composition.ones a).append (.ones b)).cast hab⟩ :
      Meander j).meanderGraph.Reachable u v ↔ u = v ∨ u.val + v.val + 1 = j := by
  set P : Meander j := ⟨.single j hj, ((Composition.ones a).append (.ones b)).cast hab⟩
  have hup (x : Fin j) : (P.upperArc x).val = j - 1 - x.val := by
    rw [Meander.upperArc_def, show P.upper = .single j hj from rfl, compArcPerm_single hj x,
      Fin.val_rev]; omega
  refine ⟨fun hr ↦ ?_, fun h ↦ h.elim (· ▸ .refl _) fun _ ↦
    (Fin.ext (by rw [hup u]; omega) : P.upperArc u = v) ▸ P.reachable_upperArc u⟩
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr; induction hr with
  | refl => exact Or.inl rfl
  | @tail x y _ hadj ih =>
    rcases (P.meanderGraph_adj x y).mp hadj with ⟨hne, hu | hl⟩
    · have : x.val + y.val + 1 = j := by have := congr_arg Fin.val hu; rw [hup x] at this; omega
      exact ih.elim (fun h ↦ h ▸ Or.inr this) fun _ ↦ Or.inl (Fin.ext (by omega))
    · exact absurd ((single_ones_lowerArc hj hab x).symm.trans hl) hne

private lemma listArcVal_rep1 (ℓ k : ℕ) (hk : k < ℓ) : listArcVal (List.replicate ℓ 1) k = k := by
  have h := congr_arg Fin.val (Equiv.Perm.ext_iff.mp (compArcPerm_ones ℓ) ⟨k, hk⟩)
  rwa [coe_compArcPerm_apply, Composition.ones_blocks] at h

private lemma cGeHalf_P1_spec {j ℓ : ℕ} (hj : 2 ≤ j) (hℓhalf : j / 2 ≤ ℓ) (hℓj : ℓ < j) :
    let P₁ : Meander (ℓ + j) := ⟨onesJ ℓ j (by omega),
      ((Composition.single j (by omega)).append (.ones ℓ)).cast (Nat.add_comm j ℓ)⟩
    let P₂ : Meander j := ⟨.single j (by omega),
      ((Composition.ones (j - ℓ)).append (.ones ℓ)).cast (by omega)⟩
    P₁.meanderIndex = ℓ + j % 2 ∧
    connectivityWord P₁ ℓ (by omega) = connectivityWord P₂ ℓ (by omega) := by
  intro P₁ P₂
  have hU_lt (x : Fin (ℓ + j)) (hx : x.val < ℓ) : P₁.upperArc x = x := Fin.ext <| by
    rw [Meander.upperArc_def, coe_compArcPerm_apply]
    simp [P₁, listArcVal_append, hx, listArcVal_rep1]
  have hU_ge (x : Fin (ℓ + j)) (hx : ℓ ≤ x.val) : (P₁.upperArc x).val = 2 * ℓ + j - 1 - x.val := by
    rw [Meander.upperArc_def, coe_compArcPerm_apply]
    simp [P₁, listArcVal_append, show ¬ x.val < ℓ by omega, listArcVal_cons,
      show x.val - ℓ < j by omega]; omega
  have hL_lt (x : Fin (ℓ + j)) (hx : x.val < j) : (P₁.lowerArc x).val = j - 1 - x.val := by
    rw [Meander.lowerArc_def, coe_compArcPerm_apply]; simp [P₁, hx, listArcVal_cons]
  have hL_ge (x : Fin (ℓ + j)) (hx : j ≤ x.val) : P₁.lowerArc x = x := Fin.ext <| by
    rw [Meander.lowerArc_def, coe_compArcPerm_apply]
    simp [P₁, show ¬ x.val < j by omega, listArcVal_rep1 ℓ (x.val - j) (by omega)]; omega
  have hAcyc : P₁.IsAcyclic := P₁.isAcyclic_iff_forall_path.mpr fun C ↦ by
    rcases C.nonempty_supp with ⟨x, hx⟩; rw [P₁.isPathComponent_def]
    by_cases hx1 : x.val < ℓ; · exact ⟨x, hx, Or.inl (hU_lt x hx1)⟩
    by_cases hx2 : j ≤ x.val; · exact ⟨x, hx, Or.inr (hL_ge x hx2)⟩
    have := hL_lt x (by omega)
    rcases eq_or_lt_of_le (show (P₁.lowerArc x).val ≤ ℓ by omega) with _ | hylt'
    · exact ⟨x, hx, Or.inr (Fin.ext (by omega))⟩
    · refine ⟨P₁.lowerArc x, ?_, Or.inl (hU_lt _ hylt')⟩
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx ⊢
      exact (SimpleGraph.ConnectedComponent.eq.mpr (P₁.reachable_lowerArc x).symm).trans hx
  have hidx : P₁.meanderIndex = ℓ + j % 2 := by
    have h2 := two_mul_meanderIndex_of_isAcyclic hAcyc
    change 2 * P₁.meanderIndex = oddPartsCount (onesJ ℓ j (by omega)) + oddPartsCount
      (((Composition.single j (by omega)).append (.ones ℓ)).cast (Nat.add_comm j ℓ)) at h2
    simp only [oddPartsCount_cast, oddPartsCount_append, oddPartsCount_ones,
      oddPartsCount_single (by omega : 0 < j)] at h2; omega
  have hreach_shift (u v : Fin ℓ) : P₁.meanderGraph.Reachable ⟨j + u.val, by omega⟩
      ⟨j + v.val, by omega⟩ ↔ u = v ∨ u.val + v.val + 1 + j = 2 * ℓ := by
    let Inv (w : Fin (ℓ + j)) : Prop := w.val = j + u.val ∨
      w.val + u.val + 1 = 2 * ℓ ∨ (2 * ℓ - 1 - u.val < j ∧ w.val + 2 * ℓ = j + u.val)
    have hstep (w : Fin (ℓ + j)) : Inv w → Inv (P₁.upperArc w) ∧ Inv (P₁.lowerArc w) := by
      rintro (hw1 | hw2 | ⟨hw3a, hw3b⟩)
      · exact ⟨Or.inr (Or.inl (by rw [hU_ge w (by omega)]; omega)),
          Or.inl (by rw [hL_ge w (by omega)]; exact hw1)⟩
      · exact ⟨Or.inl (by rw [hU_ge w (by omega)]; omega), if hwj : j ≤ w.val then
          Or.inr (Or.inl (by rw [hL_ge w hwj]; exact hw2)) else
          Or.inr (Or.inr ⟨by omega, by rw [hL_lt w (by omega)]; omega⟩)⟩
      · exact ⟨if hwl : w.val < ℓ then Or.inr (Or.inr ⟨hw3a, by rw [hU_lt w hwl]; exact hw3b⟩)
          else Or.inl (by rw [hU_ge w (by omega)]; omega),
          Or.inr (Or.inl (by rw [hL_lt w (by omega)]; omega))⟩
    refine ⟨fun hr ↦ ?_, fun hr ↦ hr.elim (· ▸ .refl _) fun huv ↦ ?_⟩
    · have hinv (w : Fin (ℓ + j))
          (hrw : P₁.meanderGraph.Reachable ⟨j + u.val, by omega⟩ w) : Inv w := by
        rw [SimpleGraph.reachable_iff_reflTransGen] at hrw; induction hrw with
        | refl => exact Or.inl rfl
        | @tail x y _ hadj ih => rcases (P₁.meanderGraph_adj x y).mp hadj with ⟨_, rfl | rfl⟩ <;>
            [exact (hstep x ih).1; exact (hstep x ih).2]
      rcases hinv ⟨j + v.val, by omega⟩ hr with hw | hw | ⟨_, hw⟩
      · exact Or.inl (Fin.ext (by dsimp at hw; omega))
      · exact Or.inr (by dsimp at hw; omega)
      · exfalso; dsimp at hw; have := u.isLt; have := v.isLt; omega
    · let x : Fin (ℓ + j) := ⟨j + u.val, by omega⟩; have hxval : x.val = j + u.val := rfl
      exact (Fin.ext (by rw [hU_ge x (by omega), hxval]; dsimp; omega) :
        P₁.upperArc x = ⟨j + v.val, by omega⟩) ▸ P₁.reachable_upperArc x
  refine ⟨hidx, ?_⟩; rw [connectivityWord_eq_iff (by omega) (by omega)]; intro a b
  have hs (c : Fin ℓ) : (⟨(ℓ + j) - 1 - c.val, by omega⟩ : Fin (ℓ + j)) =
      ⟨j + (⟨ℓ - 1 - c.val, by omega⟩ : Fin ℓ).val, by omega⟩ := Fin.ext (by dsimp; omega)
  rw [hs a, hs b, hreach_shift, single_ones_reachable_iff (by omega) (by omega : j - ℓ + ℓ = j)]
  simp only [Fin.ext_iff]; omega

private lemma cGeHalf_hindec {j ℓ n : ℕ} (hj : 2 ≤ j) (hℓ1 : 1 ≤ ℓ) (hℓj : ℓ < j)
    (hjn : ℓ + j ≤ n) (α : Composition (n - (ℓ + j))) (β : Composition (n - j)) :
    (⟨(onesJ ℓ j (by omega)).append α, ((Composition.single j (by omega)).append β).cast
        (by omega)⟩ : Meander ((ℓ + j) + (n - (ℓ + j)))).IsIndecomposable ↔
      (⟨(Composition.single j (by omega)).append α,
          ((Composition.ones (j - ℓ)).append β).cast (by omega)⟩ :
        Meander (j + (n - (ℓ + j)))).IsIndecomposable := by
  refine isIndecomposable_prefix_swap (by omega) (by omega) hjn (by omega) (by omega) _ _ α β ?_
  intro x hx _; simp only [mem_partialSums_append, partialSums_ones, partialSums_single,
    Finset.mem_Icc, Finset.mem_singleton, exists_eq_left] at hx ⊢
  rcases hx with ⟨_, _⟩ | rfl <;> exact ⟨by omega, by omega⟩

/-- Sharp-threshold Recursion 3 (`cCount`): for `2 ≤ j`, `j / 2 ≤ ℓ < j`, and `j + ℓ ≤ n`,
`c_{n,k}^\ell(\{1, j\}) = b_{n-\ell, k + j/2 - \ell}^{j-\ell}(\{1, j\})`. -/
theorem cCount_ge_half_eq {j ℓ n : ℕ} (hj : 2 ≤ j) (hℓhalf : j / 2 ≤ ℓ) (hℓj : ℓ < j)
    (hjn : j + ℓ ≤ n) (k : ℕ) :
    cCount j ℓ n k = bCount j (j - ℓ) (n - ℓ) (k + j / 2 - ℓ) := by
  classical
  have hj0 : 0 < j := by omega
  have hℓ1 : 1 ≤ ℓ := by omega
  have hP := cGeHalf_P1_spec hj hℓhalf hℓj
  have hidx₂ := single_ones_meanderIndex hj0 (by omega : j - ℓ + ℓ = j)
  rw [cCount_def, (cMeanders_filter_two_mul (n := n) hj hj0 hℓ1 _ (fun _ ↦ by simp)).2,
    bCount_def, show n - ℓ = n - (ℓ + j) + j by omega,
    bMeanders_filter_two_mul (n := n - (ℓ + j) + j) hj hj0 (by omega) _ (fun _ ↦ by simp)]
  congr 1
  have hss := shiftStart_card_filter_sub_eq (J := {1, j}) (k₁ := ℓ + j) (ℓ₁ := j) (k₂ := j)
    (ℓ₂ := j - ℓ) (m := ℓ) (n := n) (k := k) (lam₁ := onesJ ℓ j hj0) (mu₁ := .single j hj0)
    (lam₂ := .single j hj0) (mu₂ := .ones (j - ℓ)) (Nat.add_comm j ℓ) (by omega) (by omega)
    hP.2 (by simp [hasPartsIn_append_iff]) (by simp) (by simp) (by simp)
    fun α β _ _ ↦ cGeHalf_hindec hj hℓ1 hℓj (by omega) α β
  rw [hss]; congr 1; ext M'; simp only [PreFilt, Finset.mem_filter, hP.1, hidx₂]
  exact ⟨fun ⟨a, b, c, _⟩ ↦ ⟨a, b, c, by omega⟩, fun ⟨a, b, c, _⟩ ↦ ⟨a, b, c, by omega⟩⟩

/-- Unindexed Recursion 3 (`cTotalCount`): for `2 ≤ j`, `j / 2 ≤ ℓ < j`, and `j + ℓ ≤ n`,
`c_n^\ell(\{1, j\}) = b_{n-\ell}^{j-\ell}(\{1, j\})`. -/
theorem cTotalCount_ge_half_eq {j ℓ n : ℕ} (hj : 2 ≤ j) (hℓhalf : j / 2 ≤ ℓ) (hℓj : ℓ < j)
    (hjn : j + ℓ ≤ n) : cTotalCount j ℓ n = bTotalCount j (j - ℓ) (n - ℓ) := by
  classical
  have hj0 : 0 < j := by omega
  have hℓ1 : 1 ≤ ℓ := by omega
  rw [cTotalCount_def, ← Finset.filter_true (cMeanders j ℓ n),
    (cMeanders_filter_two_mul (n := n) hj hj0 hℓ1 _ (fun _ ↦ Iff.rfl)).2,
    bTotalCount_def, show n - ℓ = n - (ℓ + j) + j by omega,
    ← Finset.filter_true (bMeanders j (j - ℓ) (n - (ℓ + j) + j)),
    bMeanders_filter_two_mul (n := n - (ℓ + j) + j) hj hj0 (by omega) _ (fun _ ↦ Iff.rfl)]
  congr 1
  convert shiftStart_card_filter_unindexed_eq (J := {1, j}) (k₁ := ℓ + j) (ℓ₁ := j) (k₂ := j)
    (ℓ₂ := j - ℓ) (m := ℓ) (n := n) (lam₁ := onesJ ℓ j hj0) (mu₁ := .single j hj0)
    (lam₂ := .single j hj0) (mu₂ := .ones (j - ℓ)) (Nat.add_comm j ℓ) (by omega) (by omega)
    (by simp [hasPartsIn_append_iff]) (by simp) (by simp) (by simp)
    (fun α β _ _ ↦ cGeHalf_hindec hj hℓ1 hℓj (by omega) α β) using 2 <;> (ext; simp [PreFilt])

/-! ### Recursion 4 (`cCount_le_half_eq_sum`, `cTotalCount_le_half_eq_sum`) -/

private abbrev cLtLam₁ (j ℓ i : ℕ) (hj : 0 < j) (hiℓ : i ≤ ℓ) : Composition (2 * j + ℓ - i) :=
  ((Composition.single j hj).append
    ((Composition.ones (ℓ - i)).append (.single j hj))).cast (by omega)

private abbrev cLtMu₁ (j ℓ : ℕ) (hj : 0 < j) : Composition (j + ℓ) :=
  (onesJ ℓ j hj).cast (Nat.add_comm ℓ j)

private abbrev cLtP₁ (j ℓ i : ℕ) (hj : 0 < j) (hij : i ≤ j) (hiℓ : i ≤ ℓ) :
    Meander (2 * j + ℓ - i) :=
  ⟨cLtLam₁ j ℓ i hj hiℓ, ((cLtMu₁ j ℓ hj).append (.ones (j - i))).cast (by omega)⟩

private abbrev cLtP₂ (j i : ℕ) (hj : 0 < j) (hij : i ≤ j) : Meander j :=
  ⟨.single j hj, ((Composition.ones i).append (.ones (j - i))).cast (by omega)⟩

private lemma list_prefix_ones_j_of_sum_gt {j : ℕ} (hj : 2 ≤ j) :
    ∀ (ℓ : ℕ) {L : List ℕ}, (∀ b ∈ L, b = 1 ∨ b = j) → ℓ < L.sum →
      List.replicate ℓ 1 <+: L ∨ ∃ r < ℓ, List.replicate r 1 ++ [j] <+: L
  | 0, _, _, _ => Or.inl (by simp)
  | _ + 1, [], _, hsum => by simp at hsum
  | ℓ + 1, b :: _, hmem, hsum => by
    rcases hmem b (by simp) with rfl | rfl
    · simp only [List.sum_cons] at hsum
      rcases list_prefix_ones_j_of_sum_gt hj ℓ (fun x hx ↦ hmem x (List.mem_cons_of_mem 1 hx))
          (by omega) with hrep | ⟨r, hr, hpref⟩
      · exact Or.inl (by rw [List.replicate_succ]; exact List.cons_prefix_cons.mpr ⟨rfl, hrep⟩)
      · exact Or.inr ⟨r + 1, by omega, by
          rw [List.replicate_succ, List.cons_append]; exact List.cons_prefix_cons.mpr ⟨rfl, hpref⟩⟩
    · exact Or.inr ⟨0, by omega, by simp⟩

private lemma rep_append_singleton_inj {j : ℕ} (hj : 1 < j) : ∀ {r₁ r₂ : ℕ} {L : List ℕ},
    List.replicate r₁ 1 ++ [j] <+: L → List.replicate r₂ 1 ++ [j] <+: L → r₁ = r₂
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, _, ⟨_, ht₁⟩, ⟨_, ht₂⟩ | _ + 1, 0, _, ⟨_, ht₁⟩, ⟨_, ht₂⟩ => by
    have h := ht₁.trans ht₂.symm
    simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append,
      List.cons.injEq] at h; omega
  | _ + 1, _ + 1, [], h1, _ => by simp at h1
  | _ + 1, _ + 1, _ :: _, h1, h2 => by
    rw [List.replicate_succ, List.cons_append, List.cons_prefix_cons] at h1 h2
    exact congr_arg (· + 1) (rep_append_singleton_inj hj h1.2 h2.2)

private lemma cLtHalf_upper_split {j ℓ n : ℕ} (hj : 2 ≤ j) (hj0 : 0 < j) (hℓ1 : 1 ≤ ℓ)
    (hjn : j + ℓ < n) (R : Meander n → Prop) [DecidablePred (PreFilt (.single j hj0)
      (onesJ ℓ j hj0) R)] [∀ i : ℕ, DecidablePred (PreFilt ((Composition.single j hj0).append
      ((Composition.ones (ℓ - i)).append (.single j hj0))) (onesJ ℓ j hj0) R)] :
    ((restrictedIndecompMeanders {1, j} n).filter
        (PreFilt (.single j hj0) (onesJ ℓ j hj0) R)).card =
    ∑ i ∈ Finset.Icc 1 ℓ, ((restrictedIndecompMeanders {1, j} n).filter
      (PreFilt ((Composition.single j hj0).append
        ((Composition.ones (ℓ - i)).append (.single j hj0))) (onesJ ℓ j hj0) R)).card := by
  classical
  let slice (i : ℕ) : Finset (Meander n) := (restrictedIndecompMeanders {1, j} n).filter
    (PreFilt ((Composition.single j hj0).append
      ((Composition.ones (ℓ - i)).append (.single j hj0))) (onesJ ℓ j hj0) R)
  have hs_eq : (restrictedIndecompMeanders {1, j} n).filter
      (PreFilt (.single j hj0) (onesJ ℓ j hj0) R) = (Finset.Icc 1 ℓ).biUnion slice := by
    ext M; simp only [slice, PreFilt, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter,
      mem_restrictedIndecompMeanders_iff]
    refine ⟨fun ⟨⟨hInd, hparts⟩, hu, hl, hR⟩ ↦ ?_,
      fun ⟨_, _, ⟨hInd, hparts⟩, hu, hl, hR⟩ ↦ ⟨⟨hInd, hparts⟩, ?_, hl, hR⟩⟩
    · rcases (by simpa [compStartsWith_iff] using hu : [j] <+: M.upper.blocks) with ⟨rest, hr⟩
      have hsum : j + rest.sum = n := by simpa [M.upper.blocks_sum] using congr_arg List.sum hr
      have hmem : ∀ b ∈ rest, b = 1 ∨ b = j := fun b hb ↦ by
        simpa using (hasPartsIn_iff.mp (Meander.hasPartsIn_iff.mp hparts).1) b (hr ▸ by simp [hb])
      rcases list_prefix_ones_j_of_sum_gt hj ℓ hmem (by omega) with hrep | ⟨r, _, hpref⟩
      · have hpu : j + ℓ ∈ partialSums M.upper := partialSums_subset_of_prefix
          (p := (Composition.single j hj0).append (.ones ℓ)) (by
            simp only [compStartsWith_iff, Composition.append_blocks, Composition.single_blocks,
              Composition.ones_blocks, List.singleton_append]
            rw [← hr]; exact List.cons_prefix_cons.mpr ⟨rfl, hrep⟩)
          (by rw [mem_partialSums_append]; simp [hℓ1])
        have hpl : ℓ + j ∈ partialSums M.lower := partialSums_subset_of_prefix hl
          (by rw [mem_partialSums_append]; exact Or.inr ⟨j, by simp, rfl⟩)
        have hm := Finset.mem_inter.mpr ⟨hpu, by rwa [add_comm] at hpl⟩
        rw [(M.isIndecomposable_iff_inter_partialSums (by omega)).mp hInd,
          Finset.mem_singleton] at hm
        omega
      · refine ⟨ℓ - r, ⟨by omega, by omega⟩, ⟨hInd, hparts⟩, ?_, hl, hR⟩
        simp only [compStartsWith_iff, Composition.append_blocks, Composition.single_blocks,
          Composition.ones_blocks, List.singleton_append, show ℓ - (ℓ - r) = r by omega]
        rw [← hr]; exact List.cons_prefix_cons.mpr ⟨rfl, hpref⟩
    · simp only [compStartsWith_iff, Composition.append_blocks, Composition.single_blocks,
        Composition.ones_blocks] at hu ⊢
      exact (List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩).trans (by simpa using hu)
  rw [hs_eq, Finset.card_biUnion]
  intro i₁ hi₁ i₂ hi₂ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro M hm₁ hm₂
  simp only [Finset.mem_coe, Finset.mem_Icc] at hi₁ hi₂
  simp only [slice, PreFilt, Finset.mem_filter, compStartsWith_iff, Composition.append_blocks,
    Composition.single_blocks, Composition.ones_blocks] at hm₁ hm₂
  rcases hm₁.2.1 with ⟨t₁, ht₁⟩; rcases hm₂.2.1 with ⟨t₂, ht₂⟩
  have heq : List.replicate (ℓ - i₁) 1 ++ [j] ++ t₁ = List.replicate (ℓ - i₂) 1 ++ [j] ++ t₂ :=
    (List.cons_inj_right j).mp (by simpa [List.append_assoc] using ht₁.trans ht₂.symm)
  have := rep_append_singleton_inj (by omega)
    (List.prefix_append (List.replicate (ℓ - i₁) 1 ++ [j]) t₁)
    (heq ▸ List.prefix_append (List.replicate (ℓ - i₂) 1 ++ [j]) t₂)
  exact hne (by omega)

private lemma cLtHalf_hindec {j ℓ i n : ℕ} (hj : 2 ≤ j) (hi1 : 1 ≤ i) (hiℓ : i ≤ ℓ)
    (hℓj : ℓ < j) (hkn : 2 * j + ℓ - i ≤ n)
    (α : Composition (n - (2 * j + ℓ - i))) (β : Composition (n - (j + ℓ))) :
    (⟨(cLtLam₁ j ℓ i (by omega) hiℓ).append α,
        ((cLtMu₁ j ℓ (by omega)).append β).cast (by omega)⟩ :
        Meander ((2 * j + ℓ - i) + (n - (2 * j + ℓ - i)))).IsIndecomposable ↔
      (⟨(Composition.single j (by omega)).append α,
          ((Composition.ones i).append β).cast (by omega)⟩ :
        Meander (j + (n - (2 * j + ℓ - i)))).IsIndecomposable := by
  refine isIndecomposable_prefix_swap (by omega) (by omega) hkn (by omega) (by omega) _ _ α β ?_
  intro x hx _; simp only [partialSums_cast, mem_partialSums_append, partialSums_single,
    partialSums_ones, Finset.mem_singleton, Finset.mem_Icc, exists_eq_left] at hx ⊢
  rcases hx with rfl | ⟨_, ⟨_, _⟩ | rfl, rfl⟩ <;>
    [exact ⟨by rintro (⟨_, _⟩ | _) <;> omega, by omega⟩;
     exact ⟨by rintro (⟨_, _⟩ | _) <;> omega, by omega⟩; omega]

private lemma cLtHalf_P1_meanderIndex {j ℓ i : ℕ} (hAcyc : IsAcyclicSet ({1, j} : Set ℕ))
    (hi1 : 1 ≤ i) (hiℓ : i ≤ ℓ) (hℓj : ℓ ≤ j / 2) :
    (cLtP₁ j ℓ i (by omega) (by omega) hiℓ).meanderIndex = (j + 1) / 2 + j % 2 + ℓ - i := by
  set P₁ := cLtP₁ j ℓ i (by omega) (by omega) hiℓ
  have hInd : P₁.IsIndecomposable := by
    rw [Meander.isIndecomposable_iff_inter_partialSums (by omega)]; ext x
    simp only [P₁, Finset.mem_inter, Finset.mem_singleton, partialSums_cast,
      mem_partialSums_append, partialSums_single, partialSums_ones, Finset.mem_Icc]
    refine ⟨fun ⟨hxU, hxL⟩ ↦ ?_, fun h ↦ h ▸ ⟨Or.inr ⟨(ℓ - i) + j, Or.inr ⟨j, rfl, rfl⟩,
      by omega⟩, Or.inr ⟨j - i, ⟨by omega, le_rfl⟩, by omega⟩⟩⟩
    rcases hxU with hx | ⟨y, ⟨⟨hy1, hy2⟩ | ⟨z, hz, hy⟩⟩, hx⟩ <;>
      rcases hxL with (⟨hx1, hx2⟩ | ⟨w, hw, hxL⟩) | ⟨u, ⟨hu1, hu2⟩, hxL⟩ <;> omega
  have h2 := two_mul_meanderIndex_of_isAcyclic <| hAcyc.2 (2 * j + ℓ - i)
    (fun m hm ↦ by rcases hm with rfl | rfl <;> omega) P₁ (mem_restrictedIndecompMeanders_iff.mpr
      ⟨hInd, by simp [P₁, Meander.hasPartsIn_iff, hasPartsIn_append_iff]⟩)
  change 2 * P₁.meanderIndex = oddPartsCount (cLtLam₁ j ℓ i (by omega) hiℓ) +
    oddPartsCount (((cLtMu₁ j ℓ (by omega)).append (.ones (j - i))).cast (by omega)) at h2
  simp only [oddPartsCount_cast, oddPartsCount_append, oddPartsCount_single (by omega : 0 < j),
    oddPartsCount_ones] at h2; omega

private def cLtUpperFn (j ℓ i x : ℕ) : ℕ :=
  if x < j then j - 1 - x else if x < j + (ℓ - i) then x else 3 * j + 2 * ℓ - 2 * i - 1 - x

private def cLtLowerFn (j ℓ x : ℕ) : ℕ :=
  if x < ℓ then x else if x < ℓ + j then 2 * ℓ + j - 1 - x else x

private def cLtStep (j ℓ i : ℕ) (S : List ℕ) : List ℕ :=
  (S ++ S.map (cLtUpperFn j ℓ i) ++ S.map (cLtLowerFn j ℓ)).dedup

private def cLtSmallOk (j ℓ i a : ℕ) : Bool :=
  let n := 2 * j + ℓ - i
  let S := (List.range 6).foldl (fun T _ ↦ cLtStep j ℓ i T) [n - 1 - a]
  S.all (fun x ↦ S.contains (cLtUpperFn j ℓ i x) && S.contains (cLtLowerFn j ℓ x)) &&
  (List.range (j - i)).all (fun b ↦ !(S.contains (n - 1 - b)) || b == a)

private lemma cLtSmallOk_all :
    ([2, 3, 4, 5, 7] : List ℕ).all (fun j ↦
      (List.range' 1 (j / 2)).all (fun ℓ ↦
        (List.range' 1 ℓ).all (fun i ↦
          (List.range i).all (fun a ↦ cLtSmallOk j ℓ i a)))) = true := by
  decide

private lemma mem_foldl_cLtStep {j ℓ i x : ℕ} :
    ∀ (L T : List ℕ), x ∈ T → x ∈ L.foldl (fun S _ ↦ cLtStep j ℓ i S) T
  | [], _, hx => hx
  | _ :: L, T, hx => mem_foldl_cLtStep L (cLtStep j ℓ i T) (List.mem_dedup.mpr
      (List.mem_append_left _ (List.mem_append_left _ hx)))

private lemma cLtP₁_upperArc_val {j ℓ i : ℕ} (hj : 0 < j) (hij : i ≤ j) (hiℓ : i ≤ ℓ)
    (x : Fin (2 * j + ℓ - i)) :
    ((cLtP₁ j ℓ i hj hij hiℓ).upperArc x).val = cLtUpperFn j ℓ i x.val := by
  rw [Meander.upperArc_def, coe_compArcPerm_apply]
  simp only [cLtLam₁, cLtUpperFn, Composition.cast_blocks, Composition.append_blocks,
    Composition.single_blocks, Composition.ones_blocks, List.singleton_append]
  rw [listArcVal_cons]
  by_cases h1 : x.val < j
  · simp [h1]
  · simp only [h1, ↓reduceIte]; rw [listArcVal_append]
    simp only [List.sum_replicate, smul_eq_mul, mul_one]
    by_cases h2 : x.val < j + (ℓ - i)
    · rw [ite_eq_left_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega),
        listArcVal_rep1 (ℓ - i) (x.val - j) (by omega)]; omega
    · rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
        listArcVal_cons, ite_eq_left_iff.mpr (by omega)]; omega

private lemma cLtP₁_lowerArc_val {j ℓ i : ℕ} (hj : 0 < j) (hij : i ≤ j) (hiℓ : i ≤ ℓ)
    (x : Fin (2 * j + ℓ - i)) :
    ((cLtP₁ j ℓ i hj hij hiℓ).lowerArc x).val = cLtLowerFn j ℓ x.val := by
  rw [Meander.lowerArc_def, coe_compArcPerm_apply]
  simp only [cLtMu₁, onesJ, cLtLowerFn, Composition.cast_blocks, Composition.append_blocks,
    Composition.single_blocks, Composition.ones_blocks]
  rw [listArcVal_append]
  simp only [List.sum_append, List.sum_replicate, smul_eq_mul, mul_one, List.sum_singleton]
  by_cases h1 : x.val < ℓ
  · simp [h1, show x.val < ℓ + j by omega, listArcVal_append, listArcVal_rep1 ℓ x.val h1]
  · by_cases h2 : x.val < ℓ + j
    · simp [h1, h2, listArcVal_append, listArcVal_cons, show x.val - ℓ < j by omega]; omega
    · simp [h1, h2, listArcVal_rep1 (j - i) (x.val - (ℓ + j)) (by omega)]; omega

private lemma cLtP₁_reach_mem_of_closed {j ℓ i : ℕ} (hj : 0 < j) (hij : i ≤ j) (hiℓ : i ≤ ℓ)
    (S : List ℕ) (hU : ∀ x ∈ S, cLtUpperFn j ℓ i x ∈ S)
    (hL : ∀ x ∈ S, cLtLowerFn j ℓ x ∈ S)
    {u v : Fin (2 * j + ℓ - i)} (hu : u.val ∈ S)
    (hr : (cLtP₁ j ℓ i hj hij hiℓ).meanderGraph.Reachable u v) : v.val ∈ S := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => exact hu
  | @tail x y _ hadj ih =>
    rcases ((cLtP₁ j ℓ i hj hij hiℓ).meanderGraph_adj x y).mp hadj with ⟨_, rfl | rfl⟩
    · rw [cLtP₁_upperArc_val]; exact hU _ ih
    · rw [cLtP₁_lowerArc_val]; exact hL _ ih

private lemma cLtHalf_connectivityWord_five (j ℓ i : ℕ)
    (hAcyc : IsAcyclicSet ({1, j} : Set ℕ)) (hi1 : 1 ≤ i) (hiℓ : i ≤ ℓ) (hℓj : ℓ ≤ j / 2) :
    connectivityWord (cLtP₁ j ℓ i (by omega) (by omega) hiℓ) (j - i) (by omega) =
      connectivityWord (cLtP₂ j i (by omega) (by omega)) (j - i) (by omega) := by
  have hj : 2 ≤ j := by omega
  have hj0 : 0 < j := by omega
  rw [connectivityWord_eq_iff (by omega) (by omega)]
  intro a b
  rw [single_ones_reachable_iff hj0 (by omega : i + (j - i) = j)]
  set n := 2 * j + ℓ - i
  set u : Fin n := ⟨n - 1 - a.val, by omega⟩
  set v : Fin n := ⟨n - 1 - b.val, by omega⟩
  constructor
  · intro hr
    by_cases ha : i ≤ a.val
    · have hu_mem : u.val ∈ [n - 1 - a.val, j + ℓ - i + a.val] := by simp [u]
      have hU : ∀ x ∈ [n - 1 - a.val, j + ℓ - i + a.val],
          cLtUpperFn j ℓ i x ∈ [n - 1 - a.val, j + ℓ - i + a.val] := by
        intro x hx; simp only [List.mem_pair] at hx ⊢
        rcases hx with rfl | rfl
        · right; dsimp only [cLtUpperFn, n]; split_ifs <;> omega
        · left; dsimp only [cLtUpperFn, n]; split_ifs <;> omega
      have hL : ∀ x ∈ [n - 1 - a.val, j + ℓ - i + a.val],
          cLtLowerFn j ℓ x ∈ [n - 1 - a.val, j + ℓ - i + a.val] := by
        intro x hx; simp only [List.mem_pair] at hx ⊢
        rcases hx with rfl | rfl
        · left; dsimp only [cLtLowerFn, n]; split_ifs <;> omega
        · right; dsimp only [cLtLowerFn, n]; split_ifs <;> omega
      have hv_mem := cLtP₁_reach_mem_of_closed hj0 (by omega) hiℓ _ hU hL hu_mem hr
      simp only [v, List.mem_pair] at hv_mem
      rcases hv_mem with hv | hv
      · left; ext; dsimp only [n] at hv ⊢; omega
      · right; dsimp only [n] at hv ⊢; omega
    · have ha_lt : a.val < i := by omega
      have hj_mem : j ∈ ([2, 3, 4, 5, 7] : List ℕ) := by
        rcases (isAcyclicSet_pair_one_iff (by omega)).mp hAcyc with
          rfl | rfl | rfl | rfl | rfl <;> simp
      have hok : cLtSmallOk j ℓ i a.val = true := by
        have h1 := List.all_eq_true.mp cLtSmallOk_all j hj_mem
        have h2 := List.all_eq_true.mp h1 ℓ (List.mem_range'.mpr ⟨ℓ - 1, by omega, by omega⟩)
        have h3 := List.all_eq_true.mp h2 i (List.mem_range'.mpr ⟨i - 1, by omega, by omega⟩)
        exact List.all_eq_true.mp h3 a.val (List.mem_range.mpr ha_lt)
      simp only [cLtSmallOk, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', beq_iff_eq, List.mem_range] at hok
      set S := (List.range 6).foldl (fun T _ ↦ cLtStep j ℓ i T) [n - 1 - a.val]
      have hu_mem : u.val ∈ S := mem_foldl_cLtStep (List.range 6) [n - 1 - a.val] (by simp [u])
      have hv_mem := cLtP₁_reach_mem_of_closed hj0 (by omega) hiℓ S
        (fun x hx ↦ List.contains_iff_mem.mp (hok.1 x hx).1)
        (fun x hx ↦ List.contains_iff_mem.mp (hok.1 x hx).2)
        hu_mem hr
      rcases hok.2 b.val b.isLt with hnot | hba
      · exact absurd (List.contains_iff_mem.mpr hv_mem) (by simpa [v] using hnot)
      · exact Or.inl (Fin.ext (by dsimp only; omega))
  · intro hab; rcases hab with hab | hab
    · have heq : a = b := Fin.ext (by rw [Fin.ext_iff] at hab; dsimp only at hab; omega)
      subst heq; exact SimpleGraph.Reachable.refl _
    · have hup : (cLtP₁ j ℓ i hj0 (by omega) hiℓ).upperArc u = v := Fin.ext <| by
        dsimp only at hab; rw [cLtP₁_upperArc_val]
        dsimp only [u, v, n, cLtUpperFn]; split_ifs <;> omega
      exact hup ▸ (cLtP₁ j ℓ i hj0 (by omega) hiℓ).reachable_upperArc u

private lemma cLtHalf_slice_empty_of_lt {j ℓ i n : ℕ} (hj0 : 0 < j) (hkn : ¬ 2 * j + ℓ - i ≤ n)
    (hiℓ : i ≤ ℓ) (R : Meander n → Prop)
    [DecidablePred (PreFilt ((Composition.single j hj0).append
      ((Composition.ones (ℓ - i)).append (.single j hj0))) (onesJ ℓ j hj0) R)] :
    ((restrictedIndecompMeanders {1, j} n).filter (PreFilt ((Composition.single j hj0).append
      ((Composition.ones (ℓ - i)).append (.single j hj0))) (onesJ ℓ j hj0) R)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; rintro M _ ⟨hM, _⟩
  have hle := sum_le_of_prefix ((compStartsWith_iff _ _).mp hM)
  simp only [Composition.append_blocks, Composition.single_blocks, Composition.ones_blocks,
    List.sum_append, List.sum_singleton, List.sum_replicate, smul_eq_mul, mul_one] at hle; omega

/-- Sharp-threshold Recursion 4 (`cCount`): for `{1, j}` acyclic, `1 ≤ ℓ ≤ j / 2`, and
`j + ℓ < n`,
`c_{n,k}^\ell(\{1, j\}) = \sum_{i=1}^\ell b_{n-j-\ell+i, k + i - (\ell + j \% 2)}^i(\{1, j\})`. -/
theorem cCount_le_half_eq_sum {j ℓ n : ℕ} (hAcyc : IsAcyclicSet ({1, j} : Set ℕ))
    (hℓ1 : 1 ≤ ℓ) (hℓj : ℓ ≤ j / 2) (hjn : j + ℓ < n) (k : ℕ) :
    cCount j ℓ n k = ∑ i ∈ Finset.Icc 1 ℓ,
      bCount j i (n - j - ℓ + i) (k + i - (ℓ + j % 2)) := by
  classical
  have hj : 2 ≤ j := by omega
  have hj0 : 0 < j := by omega
  rw [cCount_def, (cMeanders_filter_two_mul (n := n) hj hj0 hℓ1 _ (fun _ ↦ by simp)).1,
    cLtHalf_upper_split hj hj0 hℓ1 hjn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mem_Icc] at hi
  by_cases hkn : 2 * j + ℓ - i ≤ n
  · have hword := cLtHalf_connectivityWord_five j ℓ i hAcyc hi.1 hi.2 hℓj
    have hidx₁ := cLtHalf_P1_meanderIndex hAcyc hi.1 hi.2 hℓj
    have hidx₂ := single_ones_meanderIndex hj0 (by omega : i + (j - i) = j)
    rw [bCount_def, ← show n - (2 * j + ℓ - i) + j = n - j - ℓ + i by omega,
      bMeanders_filter_two_mul (n := n - (2 * j + ℓ - i) + j) hj hj0 hi.1 _ (fun _ ↦ by simp)]
    congr 1
    have hss := shiftStart_card_filter_sub_eq (J := {1, j}) (k₁ := 2 * j + ℓ - i) (ℓ₁ := j + ℓ)
      (k₂ := j) (ℓ₂ := i) (m := j - i) (n := n) (k := k) (lam₁ := cLtLam₁ j ℓ i hj0 hi.2)
      (mu₁ := cLtMu₁ j ℓ hj0) (lam₂ := .single j hj0) (mu₂ := .ones i) (by omega) (by omega)
      hkn hword (by simp [hasPartsIn_append_iff]) (by simp [hasPartsIn_append_iff]) (by simp)
      (by simp) fun α β _ _ ↦ cLtHalf_hindec hj hi.1 hi.2 (by omega) hkn α β
    convert hss using 2
    · ext M; simp only [Finset.mem_filter, PreFilt, compStartsWith_iff, Composition.cast_blocks]
    · ext M'; simp only [Finset.mem_filter, PreFilt, hidx₁, hidx₂]
      exact ⟨fun ⟨a, b, c, _⟩ ↦ ⟨a, b, c, by omega⟩, fun ⟨a, b, c, _⟩ ↦ ⟨a, b, c, by omega⟩⟩
  · rw [bCount_eq_zero_of_lt (by omega), cLtHalf_slice_empty_of_lt hj0 hkn hi.2, mul_zero]

/-- Sharp-threshold Recursion 4 (`cCount`, strict-half corollary): for `{1, j}` acyclic,
`1 ≤ ℓ < j / 2`, and `j + ℓ < n`,
`c_{n,k}^\ell(\{1, j\}) = \sum_{i=1}^\ell b_{n-j-\ell+i, k + i - (\ell + j \% 2)}^i(\{1, j\})`. -/
theorem cCount_lt_half_eq_sum {j ℓ n : ℕ} (hAcyc : IsAcyclicSet ({1, j} : Set ℕ))
    (hℓ1 : 1 ≤ ℓ) (hℓj : ℓ < j / 2) (hjn : j + ℓ < n) (k : ℕ) :
    cCount j ℓ n k = ∑ i ∈ Finset.Icc 1 ℓ,
      bCount j i (n - j - ℓ + i) (k + i - (ℓ + j % 2)) :=
  cCount_le_half_eq_sum hAcyc hℓ1 (Nat.le_of_lt hℓj) hjn k

/-- Unindexed Recursion 4 (`cTotalCount`): for arbitrary `2 ≤ j` (no acyclicity hypothesis),
`1 ≤ ℓ ≤ j / 2`, and `j + ℓ < n`,
`c_n^\ell(\{1, j\}) = \sum_{i=1}^\ell b_{n-j-\ell+i}^i(\{1, j\})`. -/
theorem cTotalCount_le_half_eq_sum {j ℓ n : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓj : ℓ ≤ j / 2)
    (hjn : j + ℓ < n) :
    cTotalCount j ℓ n = ∑ i ∈ Finset.Icc 1 ℓ, bTotalCount j i (n - j - ℓ + i) := by
  classical
  have hj : 2 ≤ j := by omega
  have hj0 : 0 < j := by omega
  rw [cTotalCount_def, ← Finset.filter_true (cMeanders j ℓ n),
    (cMeanders_filter_two_mul (n := n) hj hj0 hℓ1 _ (fun _ ↦ Iff.rfl)).1,
    cLtHalf_upper_split hj hj0 hℓ1 hjn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mem_Icc] at hi
  by_cases hkn : 2 * j + ℓ - i ≤ n
  · rw [bTotalCount_def, ← show n - (2 * j + ℓ - i) + j = n - j - ℓ + i by omega,
      ← Finset.filter_true (bMeanders j i (n - (2 * j + ℓ - i) + j)),
      bMeanders_filter_two_mul (n := n - (2 * j + ℓ - i) + j) hj hj0 hi.1 _ (fun _ ↦ Iff.rfl)]
    congr 1
    convert shiftStart_card_filter_unindexed_eq (J := {1, j}) (k₁ := 2 * j + ℓ - i)
      (ℓ₁ := j + ℓ) (k₂ := j) (ℓ₂ := i) (m := j - i) (n := n)
      (lam₁ := cLtLam₁ j ℓ i hj0 hi.2) (mu₁ := cLtMu₁ j ℓ hj0) (lam₂ := .single j hj0)
      (mu₂ := .ones i) (by omega) (by omega) hkn (by simp [hasPartsIn_append_iff])
      (by simp [hasPartsIn_append_iff]) (by simp) (by simp)
      (fun α β _ _ ↦ cLtHalf_hindec hj hi.1 hi.2 (by omega) hkn α β) using 2 <;>
      (ext; simp [PreFilt, compStartsWith_iff])
  · rw [bTotalCount_eq_zero_of_lt (by omega), cLtHalf_slice_empty_of_lt hj0 hkn hi.2, mul_zero]

/-- Unindexed Recursion 4 (`cTotalCount`, strict-half corollary): for arbitrary `2 ≤ j` (no
acyclicity hypothesis), `1 ≤ ℓ < j / 2`, and `j + ℓ < n`,
`c_n^\ell(\{1, j\}) = \sum_{i=1}^\ell b_{n-j-\ell+i}^i(\{1, j\})`. -/
theorem cTotalCount_lt_half_eq_sum {j ℓ n : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓj : ℓ < j / 2)
    (hjn : j + ℓ < n) :
    cTotalCount j ℓ n = ∑ i ∈ Finset.Icc 1 ℓ, bTotalCount j i (n - j - ℓ + i) :=
  cTotalCount_le_half_eq_sum hℓ1 (Nat.le_of_lt hℓj) hjn

/-! ### Lemma 3.3 and Example 3.4 -/

/-- Lemma 3.3 (`\label{lem: acyclicRecursive}`, indexed form, `lines 603–615`):
for `2 ≤ j`, `2 * j + j / 2 ≤ n`, and `{1, j}` acyclic (`δ := j % 2`, holds for all `k : ℕ`,
recovering the `1 ≤ k` statement since both sides vanish at `k = 0`):
1. `i_{n,k}^{\{1,j\}} = b_{n,k}^1 = \sum_{\ell=1}^{j-1} c_{n,k}^\ell`,
2. for `1 < ℓ`, `b_{n,k}^\ell = b_{n,k}^{\ell-1} - c_{n,k}^{\ell-1}`,
3. for `(j + 1) / 2 ≤ ℓ < j`, `c_{n,k}^\ell = b_{n-\ell, k + j / 2 - \ell}^{j-\ell}`,
4. for `1 ≤ ℓ ≤ j / 2`, `c_{n,k}^\ell = \sum_{i=1}^\ell b_{n-j-\ell+i, k + i - (\ell + δ)}^i`. -/
theorem lemma_3_3_indexed {j n k : ℕ} (hj : 2 ≤ j) (hn : 2 * j + j / 2 ≤ n)
    (hAcyc : IsAcyclicSet ({1, j} : Set ℕ)) :
    (indecompCount {1, j} n k = bCount j 1 n k ∧
      bCount j 1 n k = ∑ ℓ ∈ Finset.Icc 1 (j - 1), cCount j ℓ n k) ∧
    (∀ ℓ : ℕ, 1 < ℓ → bCount j ℓ n k = bCount j (ℓ - 1) n k - cCount j (ℓ - 1) n k) ∧
    (∀ ℓ : ℕ, (j + 1) / 2 ≤ ℓ → ℓ < j →
      cCount j ℓ n k = bCount j (j - ℓ) (n - ℓ) (k + j / 2 - ℓ)) ∧
    (∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ j / 2 →
      cCount j ℓ n k = ∑ i ∈ Finset.Icc 1 ℓ,
        bCount j i (n - j - ℓ + i) (k + i - (ℓ + j % 2))) := by
  have hjn : j < n := by omega
  refine ⟨⟨indecompCount_one_j_eq_bCount_one hj hjn k, bCount_one_eq_sum_cCount hj hjn k⟩,
    fun ℓ hℓ ↦ ?_, fun ℓ h1 h2 ↦ cCount_ge_half_eq hj (by omega) h2 (by omega) k,
    fun ℓ h1 h2 ↦ cCount_le_half_eq_sum hAcyc h1 h2 (by omega) k⟩
  by_cases hℓj : ℓ ≤ j
  · simpa [show ℓ - 1 + 1 = ℓ by omega] using
      bCount_succ_eq_sub hj (by omega : 1 ≤ ℓ - 1) (by omega) n k
  · classical simp [bCount_def, cCount_def, bMeanders_eq_empty_of_le (ℓ := ℓ) (by omega)
      (by omega) hjn, bMeanders_eq_empty_of_le (ℓ := ℓ - 1) (by omega) (by omega) hjn,
      cMeanders_eq_empty_of_le (ℓ := ℓ - 1) (by omega) (by omega) hjn]

/-- Lemma 3.3 (`\label{lem: acyclicRecursive}`, unindexed form, `line 614`):
for arbitrary `2 ≤ j` (no acyclicity hypothesis) and `2 * j + j / 2 ≤ n`, the unindexed
recursions hold for `i_n^{\{1,j\}}`, `b_n^\ell`, and `c_n^\ell`. -/
theorem lemma_3_3_unindexed {j n : ℕ} (hj : 2 ≤ j) (hn : 2 * j + j / 2 ≤ n) :
    (indecompTotalCount {1, j} n = bTotalCount j 1 n ∧
      bTotalCount j 1 n = ∑ ℓ ∈ Finset.Icc 1 (j - 1), cTotalCount j ℓ n) ∧
    (∀ ℓ : ℕ, 1 < ℓ → bTotalCount j ℓ n = bTotalCount j (ℓ - 1) n - cTotalCount j (ℓ - 1) n) ∧
    (∀ ℓ : ℕ, (j + 1) / 2 ≤ ℓ → ℓ < j → cTotalCount j ℓ n = bTotalCount j (j - ℓ) (n - ℓ)) ∧
    (∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ j / 2 →
      cTotalCount j ℓ n = ∑ i ∈ Finset.Icc 1 ℓ, bTotalCount j i (n - j - ℓ + i)) := by
  have hjn : j < n := by omega
  refine ⟨⟨indecompTotalCount_one_j_eq_bTotalCount_one hj hjn,
      bTotalCount_one_eq_sum_cTotalCount hj hjn⟩,
    fun ℓ hℓ ↦ ?_, fun ℓ h1 h2 ↦ cTotalCount_ge_half_eq hj (by omega) h2 (by omega),
    fun ℓ h1 h2 ↦ cTotalCount_le_half_eq_sum h1 h2 (by omega)⟩
  by_cases hℓj : ℓ ≤ j
  · simpa [show ℓ - 1 + 1 = ℓ by omega] using
      bTotalCount_succ_eq_sub hj (by omega : 1 ≤ ℓ - 1) (by omega) n
  · simp [bTotalCount_def, cTotalCount_def, bMeanders_eq_empty_of_le (ℓ := ℓ) (by omega)
      (by omega) hjn, bMeanders_eq_empty_of_le (ℓ := ℓ - 1) (by omega) (by omega) hjn,
      cMeanders_eq_empty_of_le (ℓ := ℓ - 1) (by omega) (by omega) hjn]

/-- Verification of Example 3.4 (`lines 619–745`): for `j = 7`, `ℓ = 2`, and all `n ≥ 17`,
`c_{n, k}^2 = b_{n - 7, k - 1}^2 + b_{n - 8, k - 2}^1`, and the concrete prefix meanders
`\frac{7|7}{1|1|7|1^5}` (index `5`) and `\frac{7|1|7}{1|1|7|1^6}` (index `6`) share their
`5`- and `6`-connectivity words with `\frac{7}{1|1|1^5}` (index `4`). -/
theorem example_3_4_verification :
    let P₁₂ : Meander 14 :=
      ⟨compOfList [7, 7] (by decide), compOfList [1, 1, 7, 1, 1, 1, 1, 1] (by decide)⟩
    let P₁₁ : Meander 15 :=
      ⟨compOfList [7, 1, 7] (by decide), compOfList [1, 1, 7, 1, 1, 1, 1, 1, 1] (by decide)⟩
    let P₂ : Meander 7 :=
      ⟨compOfList [7] (by decide), compOfList [1, 1, 1, 1, 1, 1, 1] (by decide)⟩
    (∀ n : ℕ, 17 ≤ n → ∀ k : ℕ,
      cCount 7 2 n k = bCount 7 2 (n - 7) (k - 1) + bCount 7 1 (n - 8) (k - 2)) ∧
    connectivityWord P₁₂ 5 (by decide) = connectivityWord P₂ 5 (by decide) ∧
    connectivityWord P₁₁ 6 (by decide) = connectivityWord P₂ 6 (by decide) ∧
    P₁₂.meanderIndex = 5 ∧ P₁₁.meanderIndex = 6 ∧ P₂.meanderIndex = 4 := by
  intro P₁₂ P₁₁ P₂
  have hAcyc7 : IsAcyclicSet ({1, 7} : Set ℕ) :=
    (isAcyclicSet_pair_one_iff (by decide)).mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  have hi {m : ℕ} {A B : Meander m} {v : ℕ} (hu : A.upper.blocks = B.upper.blocks)
      (hl : A.lower.blocks = B.lower.blocks) (hv : B.meanderIndex = v) : A.meanderIndex = v := by
    cases Meander.ext (Composition.ext hu) (Composition.ext hl); exact hv
  refine ⟨fun n hn k ↦ ?_, by decide, by decide,
    hi (B := cLtP₁ 7 2 2 (by decide) (by decide) (by decide)) (by decide) (by decide)
      (cLtHalf_P1_meanderIndex hAcyc7 (by decide) (by decide) (by decide)),
    hi (B := cLtP₁ 7 2 1 (by decide) (by decide) (by decide)) (by decide) (by decide)
      (cLtHalf_P1_meanderIndex hAcyc7 (by decide) (by decide) (by decide)),
    hi (B := cLtP₂ 7 2 (by decide) (by decide)) (by decide) (by decide)
      (single_ones_meanderIndex (j := 7) (a := 2) (b := 5) (by decide) (by decide))⟩
  rw [cCount_le_half_eq_sum (j := 7) (ℓ := 2) (n := n) hAcyc7 (by decide) (by decide)
      (by omega), show (Finset.Icc 1 2 : Finset ℕ) = {1, 2} from by decide,
    Finset.sum_pair (by decide)]
  simp only [show n - 7 - 2 + 1 = n - 8 by omega, show n - 7 - 2 + 2 = n - 7 by omega,
    show 2 + 7 % 2 = 3 by decide, show k + 1 - 3 = k - 2 by omega,
    show k + 2 - 3 = k - 1 by omega]; ring

end Papers.arxiv_2512_05890
end
