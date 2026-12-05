module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Aram Berendsohn, "Permutation
   patterns in streams", arXiv:2507.11291, https://arxiv.org/abs/2507.11291. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11291.Reductions
import Mathlib.Tactic.Linarith

/-!
# Linear Space Lower Bounds for Non-Monotone `SequencePPM` Patterns

This module formalizes the `SequencePPM` half of Section 4 (`sec:lb-non-mon`) of Benjamin Aram
Berendsohn, *Permutation patterns in streams* (`arXiv:2507.11291`), together with the
non-monotone subpattern extraction lemma and the counterexample to literal uncomplemented
`disjFun` hardness.

## Main results

* `exists_nonMonotone_isOneStepExt`: every non-monotone pattern of length $k + 1 \ge 4$ extends a
  non-monotone pattern of length $k$ in one step.
* `isKHard_intersects_seqPpm_pat312`, `lemma_lb_non_mon_seq_3`: Lemma `p:lb-non-mon-seq-3`
  (`main.tex:509`), $\Omega(n / p)$ space for every non-monotone length-3 pattern in `SequencePPM`.
* `theorem_lb_non_mon_seq_passes`, `theorem_lb_non_mon_seq`: Theorems `p:lb-non-mon-seq-passes`
  (`main.tex:521`) and `p:lb-non-mon-seq` (`main.tex:212`).
* `not_isKHard_disj_pat4231_four`: counterexample showing literal uncomplemented
  `1-(disjFun 1)`-hardness of `4231-PPM_4` fails.
-/

public section

namespace Papers.arxiv_2507_11291

open Cslib Cslib.Streaming Cslib.Communication

/-! ### Non-monotone one-step subpattern extraction -/

/-- Compress `{x : Fin (k + 1) | x ≠ p}` order-isomorphically onto `Fin k`. -/
private def dropVal {k : ℕ} (p x : Fin (k + 1)) (hx : x ≠ p) : Fin k :=
  if hlt : x.val < p.val then ⟨x.val, by omega⟩
  else ⟨x.val - 1, by
    have hne : x.val ≠ p.val := fun e ↦ hx (Fin.ext e)
    omega⟩

private theorem dropVal_lt_iff {k : ℕ} {p x y : Fin (k + 1)} (hx : x ≠ p) (hy : y ≠ p) :
    dropVal p x hx < dropVal p y hy ↔ x < y := by
  have hnx : x.val ≠ p.val := fun e ↦ hx (Fin.ext e)
  have hny : y.val ≠ p.val := fun e ↦ hy (Fin.ext e)
  by_cases h1 : x.val < p.val <;> by_cases h2 : y.val < p.val <;>
    simp only [dropVal, h1, h2, ↓reduceDIte, Fin.lt_def] <;> omega

private theorem perm_castSucc_ne_last {k : ℕ} (π' : Equiv.Perm (Fin (k + 1))) (i : Fin k) :
    π' i.castSucc ≠ π' (Fin.last k) := fun h ↦ by
  have := congrArg Fin.val (π'.injective h)
  simp at this; omega

/-- Order-isomorphic length-`k` prefix permutation of `π' : Equiv.Perm (Fin (k + 1))`. -/
private noncomputable def prefixPerm {k : ℕ} (π' : Equiv.Perm (Fin (k + 1))) : Equiv.Perm (Fin k) :=
  let p := π' (Fin.last k)
  let f : Fin k → Fin k := fun i ↦ dropVal p (π' i.castSucc) (perm_castSucc_ne_last π' i)
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨fun i j hij ↦ by
    by_contra hne
    have hne' : π' i.castSucc ≠ π' j.castSucc := fun e ↦
      hne (Fin.castSucc_injective k (π'.injective e))
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have h1 := (dropVal_lt_iff (perm_castSucc_ne_last π' i) (perm_castSucc_ne_last π' j)).mpr hlt
      exact absurd hij (ne_of_lt h1)
    · have h1 := (dropVal_lt_iff (perm_castSucc_ne_last π' j) (perm_castSucc_ne_last π' i)).mpr hgt
      exact absurd hij (ne_of_gt h1), rfl⟩)

private theorem prefixPerm_lt_iff {k : ℕ} (π' : Equiv.Perm (Fin (k + 1))) (i j : Fin k) :
    prefixPerm π' i < prefixPerm π' j ↔ π' i.castSucc < π' j.castSucc :=
  dropVal_lt_iff (perm_castSucc_ne_last π' i) (perm_castSucc_ne_last π' j)

private theorem perm_succ_ne_zero {k : ℕ} (π' : Equiv.Perm (Fin (k + 1))) (i : Fin k) :
    π' i.succ ≠ π' 0 := fun h ↦ by
  have := congrArg Fin.val (π'.injective h)
  simp at this

/-- Order-isomorphic length-`k` suffix permutation of `π' : Equiv.Perm (Fin (k + 1))`. -/
private noncomputable def suffixPerm {k : ℕ} (π' : Equiv.Perm (Fin (k + 1))) : Equiv.Perm (Fin k) :=
  let p := π' 0
  let f : Fin k → Fin k := fun i ↦ dropVal p (π' i.succ) (perm_succ_ne_zero π' i)
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨fun i j hij ↦ by
    by_contra hne
    have hne' : π' i.succ ≠ π' j.succ := fun e ↦
      hne (Fin.succ_injective k (π'.injective e))
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have h1 := (dropVal_lt_iff (perm_succ_ne_zero π' i) (perm_succ_ne_zero π' j)).mpr hlt
      exact absurd hij (ne_of_lt h1)
    · have h1 := (dropVal_lt_iff (perm_succ_ne_zero π' j) (perm_succ_ne_zero π' i)).mpr hgt
      exact absurd hij (ne_of_gt h1), rfl⟩)

private theorem suffixPerm_lt_iff {k : ℕ} (π' : Equiv.Perm (Fin (k + 1))) (i j : Fin k) :
    suffixPerm π' i < suffixPerm π' j ↔ π' i.succ < π' j.succ :=
  dropVal_lt_iff (perm_succ_ne_zero π' i) (perm_succ_ne_zero π' j)

/-- Every non-monotone permutation `π'` of length `k + 1 ≥ 4` is a one-step extension of some
non-monotone permutation `π` of length `k` (`main.tex:525`). -/
theorem exists_nonMonotone_isOneStepExt {k : ℕ} (hk : 3 ≤ k)
    {π' : Equiv.Perm (Fin (k + 1))} (hnm : ¬ IsMonotone π') :
    ∃ π : Equiv.Perm (Fin k), ¬ IsMonotone π ∧ IsOneStepExt π π' := by
  by_cases hp : ¬ IsMonotone (prefixPerm π')
  · exact ⟨prefixPerm π', hp, isOneStepExt_iff.mpr (Or.inl (prefixPerm_lt_iff π'))⟩
  · by_cases hs : ¬ IsMonotone (suffixPerm π')
    · exact ⟨suffixPerm π', hs, isOneStepExt_iff.mpr (Or.inr (suffixPerm_lt_iff π'))⟩
    · exfalso
      push Not at hp hs
      rw [isMonotone_iff] at hp hs
      apply hnm
      rw [isMonotone_iff]
      have hne12 : π' ⟨1, by omega⟩ ≠ π' ⟨2, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val (π'.injective h)
        simp at this
      rcases lt_or_gt_of_ne hne12 with hinc | hdec
      · have hp_inc : StrictMono (prefixPerm π') := by
          rcases hp with h | h
          · exact h
          · exfalso
            have h1 := h (show (⟨1, by omega⟩ : Fin k) < ⟨2, by omega⟩ by change 1 < 2; omega)
            rw [prefixPerm_lt_iff] at h1
            exact lt_asymm hinc h1
        have hs_inc : StrictMono (suffixPerm π') := by
          rcases hs with h | h
          · exact h
          · exfalso
            have h1 := h (show (⟨0, by omega⟩ : Fin k) < ⟨1, by omega⟩ by change 0 < 1; omega)
            rw [suffixPerm_lt_iff] at h1
            exact lt_asymm hinc h1
        left
        intro a b hab
        by_cases hb : b.val < k
        · have ha : a.val < k := lt_trans hab hb
          have h1 := (prefixPerm_lt_iff π' ⟨a.val, ha⟩ ⟨b.val, hb⟩).mp
            (hp_inc (by change a.val < b.val; exact hab))
          exact h1
        · have hb_eq : b = Fin.last k := Fin.ext (by have := b.isLt; simp; omega)
          subst hb_eq
          by_cases ha0 : a.val = 0
          · have ha_eq : a = 0 := Fin.ext ha0
            subst ha_eq
            have h01 := (prefixPerm_lt_iff π' ⟨0, by omega⟩ ⟨1, by omega⟩).mp
              (hp_inc (by change 0 < 1; omega))
            have h1k := (suffixPerm_lt_iff π' ⟨0, by omega⟩ ⟨k - 1, by omega⟩).mp
              (hs_inc (by change 0 < k - 1; omega))
            have hlast : (⟨k - 1, by omega⟩ : Fin k).succ = Fin.last k := Fin.ext (by simp; omega)
            rw [hlast] at h1k
            exact h01.trans h1k
          · have ha_lt : a.val < k := by simpa [Fin.lt_def] using hab
            have h1 := (suffixPerm_lt_iff π' ⟨a.val - 1, by omega⟩ ⟨k - 1, by omega⟩).mp
              (hs_inc (by change a.val - 1 < k - 1; omega))
            have ha' : (⟨a.val - 1, by omega⟩ : Fin k).succ = a := Fin.ext (by simp; omega)
            have hb' : (⟨k - 1, by omega⟩ : Fin k).succ = Fin.last k := Fin.ext (by simp; omega)
            rwa [ha', hb'] at h1
      · have hp_dec : StrictAnti (prefixPerm π') := by
          rcases hp with h | h
          · exfalso
            have h1 := h (show (⟨1, by omega⟩ : Fin k) < ⟨2, by omega⟩ by change 1 < 2; omega)
            rw [prefixPerm_lt_iff] at h1
            exact lt_asymm hdec h1
          · exact h
        have hs_dec : StrictAnti (suffixPerm π') := by
          rcases hs with h | h
          · exfalso
            have h1 := h (show (⟨0, by omega⟩ : Fin k) < ⟨1, by omega⟩ by change 0 < 1; omega)
            rw [suffixPerm_lt_iff] at h1
            exact lt_asymm hdec h1
          · exact h
        right
        intro a b hab
        by_cases hb : b.val < k
        · have ha : a.val < k := lt_trans hab hb
          exact (prefixPerm_lt_iff π' ⟨b.val, hb⟩ ⟨a.val, ha⟩).mp
            (hp_dec (by change a.val < b.val; exact hab))
        · have hb_eq : b = Fin.last k := Fin.ext (by have := b.isLt; simp; omega)
          subst hb_eq
          by_cases ha0 : a.val = 0
          · have ha_eq : a = 0 := Fin.ext ha0
            subst ha_eq
            have h01 := (prefixPerm_lt_iff π' ⟨1, by omega⟩ ⟨0, by omega⟩).mp
              (hp_dec (by change 0 < 1; omega))
            have h1k := (suffixPerm_lt_iff π' ⟨k - 1, by omega⟩ ⟨0, by omega⟩).mp
              (hs_dec (by change 0 < k - 1; omega))
            have hlast : (⟨k - 1, by omega⟩ : Fin k).succ = Fin.last k := Fin.ext (by simp; omega)
            rw [hlast] at h1k
            exact h1k.trans h01
          · have ha_lt : a.val < k := by simpa [Fin.lt_def] using hab
            have h1 := (suffixPerm_lt_iff π' ⟨k - 1, by omega⟩ ⟨a.val - 1, by omega⟩).mp
              (hs_dec (by change a.val - 1 < k - 1; omega))
            have ha' : (⟨a.val - 1, by omega⟩ : Fin k).succ = a := Fin.ext (by simp; omega)
            have hb' : (⟨k - 1, by omega⟩ : Fin k).succ = Fin.last k := Fin.ext (by simp; omega)
            rwa [ha', hb'] at h1

/-! ### Section 4: Lower bounds for `SequencePPM` (Lemma `p:lb-non-mon-seq-3` & Theorem) -/

/-- Alice's sequence `f₁(S)` for `312-SequencePPM_{3n}` (`main.tex:514`): for each `i` with
`S i = true` in ascending order, emit `(3*i + 2, 3*i)`. -/
private def seqAlice312 (n : ℕ) (S : BitString n) : List (Fin (3 * n)) :=
  ((List.finRange n).filter S).flatMap fun i ↦
    [⟨3 * i.val + 2, by omega⟩, ⟨3 * i.val, by omega⟩]

/-- Bob's sequence `g₁(T)` for `312-SequencePPM_{3n}` (`main.tex:514`): for each `i` with
`T i = true` in descending order, emit `3*i + 1`. -/
private def seqBob312 (n : ℕ) (T : BitString n) : List (Fin (3 * n)) :=
  (((List.finRange n).filter T).reverse).map fun i ↦
    ⟨3 * i.val + 1, by omega⟩

private theorem seqAlice312_nodup (n : ℕ) (S : BitString n) : (seqAlice312 n S).Nodup := by
  have hnd : ((List.finRange n).filter S).Nodup := (List.nodup_finRange n).filter _
  rw [seqAlice312, List.nodup_flatMap]
  refine ⟨fun i _ ↦ ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true]
    exact ⟨fun h ↦ by have := congrArg Fin.val h; simp at this, not_false⟩
  · exact hnd.imp fun {a b} hab x hx1 hx2 ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2
      have hne : a.val ≠ b.val := fun h ↦ hab (Fin.ext h)
      rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;>
        have := congrArg Fin.val h <;> simp at this <;> omega

private theorem seqBob312_nodup (n : ℕ) (T : BitString n) : (seqBob312 n T).Nodup := by
  refine List.Nodup.map (f := fun i : Fin n ↦ (⟨3 * i.val + 1, by omega⟩ : Fin (3 * n)))
    (fun a b h ↦ ?_) (List.nodup_reverse.mpr ((List.nodup_finRange n).filter T))
  have := congrArg Fin.val h
  simp at this
  exact Fin.ext (by omega)

private theorem seqAlice312_bob312_isSeq (n : ℕ) (S T : BitString n) :
    IsSeqStream (3 * n) (seqAlice312 n S ++ seqBob312 n T) := by
  rw [isSeqStream_iff_nodup, List.nodup_append]
  refine ⟨seqAlice312_nodup n S, seqBob312_nodup n T, fun x hx y hy hxy ↦ ?_⟩
  simp only [seqAlice312, List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and,
    List.mem_cons, List.not_mem_nil, or_false] at hx
  simp only [seqBob312, List.mem_map, List.mem_reverse, List.mem_filter, List.mem_finRange,
    true_and] at hy
  rcases hx with ⟨a, -, rfl | rfl⟩ <;> rcases hy with ⟨b, -, rfl⟩ <;>
    have := congrArg Fin.val hxy <;> simp at this <;> omega

/-- Every decreasing pair `(a, b)` inside `seqAlice312 n S` is `(3*i + 2, 3*i)` for some `i`
with `S i = true`. -/
private theorem seqAlice312_desc_pair {n : ℕ} {S : BitString n} {p q : ℕ}
    (hp : p < (seqAlice312 n S).length) (hq : q < (seqAlice312 n S).length) (hpq : p < q)
    (hgt : (seqAlice312 n S)[q]'hq < (seqAlice312 n S)[p]'hp) :
    ∃ i : Fin n, S i = true ∧ (seqAlice312 n S)[p]'hp = ⟨3 * i.val + 2, by omega⟩ ∧
      (seqAlice312 n S)[q]'hq = ⟨3 * i.val, by omega⟩ := by
  let L := (List.finRange n).filter S
  have hL_inc : L.Pairwise (· < ·) := (List.pairwise_lt_finRange n).filter _
  let blk : Fin n → List (Fin (3 * n)) := fun i ↦
    [⟨3 * i.val + 2, by omega⟩, ⟨3 * i.val, by omega⟩]
  have hgen : ∀ (xs : List (Fin n)), xs.Pairwise (· < ·) →
      ∀ (a b : ℕ) (ha : a < (xs.flatMap blk).length) (hb : b < (xs.flatMap blk).length),
      a < b → (xs.flatMap blk)[b]'hb < (xs.flatMap blk)[a]'ha →
      ∃ i ∈ xs, (xs.flatMap blk)[a]'ha = ⟨3 * i.val + 2, by omega⟩ ∧
        (xs.flatMap blk)[b]'hb = ⟨3 * i.val, by omega⟩ := by
    intro xs hpw
    induction xs with
    | nil => intro a _ ha; simp at ha
    | cons x xs ih =>
      rw [List.pairwise_cons] at hpw
      intro a b ha hb hab hlt
      have hcons : (x :: xs).flatMap blk =
          ⟨3 * x.val + 2, by omega⟩ :: ⟨3 * x.val, by omega⟩ :: xs.flatMap blk := rfl
      rcases a with _ | _ | a' <;> rcases b with _ | _ | b'
      · omega
      · exact ⟨x, List.mem_cons_self, by simp [hcons], by simp [hcons]⟩
      · exfalso
        simp only [hcons, List.getElem_cons_zero, List.getElem_cons_succ] at ha hb hlt
        have hlt_b : b' < (xs.flatMap blk).length := by simp only [List.length_cons] at hb; omega
        have hmem : (xs.flatMap blk)[b']'hlt_b ∈ xs.flatMap blk := List.getElem_mem hlt_b
        simp only [List.mem_flatMap, blk, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with ⟨y, hy, hy_eq⟩
        have hxy : x.val < y.val := hpw.1 y hy
        rcases hy_eq with h | h <;> rw [h] at hlt <;>
          have : _ < _ := hlt <;> simp at this <;> omega
      · omega
      · omega
      · exfalso
        simp only [hcons, List.getElem_cons_zero, List.getElem_cons_succ] at ha hb hlt
        have hlt_b : b' < (xs.flatMap blk).length := by simp only [List.length_cons] at hb; omega
        have hmem : (xs.flatMap blk)[b']'hlt_b ∈ xs.flatMap blk := List.getElem_mem hlt_b
        simp only [List.mem_flatMap, blk, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with ⟨y, hy, hy_eq⟩
        have hxy : x.val < y.val := hpw.1 y hy
        rcases hy_eq with h | h <;> rw [h] at hlt <;>
          have : _ < _ := hlt <;> simp at this <;> omega
      · omega
      · omega
      · simp only [hcons, List.getElem_cons_succ] at ha hb hlt ⊢
        obtain ⟨i, hi, h1, h2⟩ := ih hpw.2 a' b'
          (by simp only [List.length_cons] at ha; omega)
          (by simp only [List.length_cons] at hb; omega) (by omega) hlt
        exact ⟨i, List.mem_cons_of_mem x hi, h1, h2⟩
  obtain ⟨i, hi, h1, h2⟩ := hgen L hL_inc p q hp hq hpq hgt
  exact ⟨i, by simpa [L] using hi, h1, h2⟩

/-- `seqBob312 n T` is strictly decreasing. -/
private theorem seqBob312_anti {n : ℕ} {T : BitString n} {p q : ℕ}
    (hp : p < (seqBob312 n T).length) (hq : q < (seqBob312 n T).length) (hpq : p < q) :
    (seqBob312 n T)[q]'hq < (seqBob312 n T)[p]'hp := by
  let L := (List.finRange n).filter T
  have hpw : L.Pairwise (· < ·) := (List.pairwise_lt_finRange n).filter _
  have hlen : L.length = (seqBob312 n T).length := by simp [seqBob312, L]
  simp only [seqBob312, List.getElem_map, List.getElem_reverse]
  have h1 : L.length - 1 - q < L.length := by omega
  have h2 : L.length - 1 - p < L.length := by omega
  have h12 : L.length - 1 - q < L.length - 1 - p := by omega
  have hlt := List.pairwise_iff_getElem.mp hpw (L.length - 1 - q) (L.length - 1 - p) h1 h2 h12
  change 3 * (L[L.length - 1 - q]'h1).val + 1 < 3 * (L[L.length - 1 - p]'h2).val + 1
  have : (L[L.length - 1 - q]'h1).val < (L[L.length - 1 - p]'h2).val := hlt
  omega

/-- Helper: `312-SequencePPM_{3n}` is `1-(intersectsFun n)`-hard (`main.tex:513`). -/
theorem isKHard_intersects_seqPpm_pat312 (n : ℕ) :
    IsKHard 1 (seqPpmProblem pat312 (3 * n)) (intersectsFun n) := by
  refine isKHard_iff.mpr ⟨fun _ S ↦ seqAlice312 n S, fun _ T ↦ seqBob312 n T, fun S T ↦ ?_⟩
  rw [interleaveStreams_one]
  have hseq := seqAlice312_bob312_isSeq n S T
  refine ⟨mem_seqPpmProblem_domain.mpr hseq, ?_⟩
  rw [mem_seqPpmProblem_yes]
  simp only [hseq, true_and, containsPattern_pat312_iff, intersectsFun_eq_true_iff]
  constructor
  · rintro ⟨i₀, i₁, i₂, h01, h12, hv12, hv20⟩
    have hi1_lt : i₁.val < (seqAlice312 n S).length := by
      by_contra hge
      push Not at hge
      have hi2_ge : (seqAlice312 n S).length ≤ i₂.val := le_trans hge (le_of_lt h12)
      have h1 : i₁.val - (seqAlice312 n S).length < (seqBob312 n T).length := by
        have := i₁.isLt; simp at this; omega
      have h2 : i₂.val - (seqAlice312 n S).length < (seqBob312 n T).length := by
        have := i₂.isLt; simp at this; omega
      have hanti := seqBob312_anti h1 h2 (by have : i₁.val < i₂.val := h12; omega)
      simp only [Fin.getElem_fin, List.getElem_append_right hge,
        List.getElem_append_right hi2_ge] at hv12
      exact lt_asymm hv12 hanti
    have hi0_lt : i₀.val < (seqAlice312 n S).length := lt_trans h01 hi1_lt
    have hv01 : (seqAlice312 n S)[i₁.val]'hi1_lt < (seqAlice312 n S)[i₀.val]'hi0_lt := by
      have hlt := lt_trans hv12 hv20
      simpa [Fin.getElem_fin, List.getElem_append_left hi0_lt,
        List.getElem_append_left hi1_lt] using hlt
    obtain ⟨a, haS, ha0, ha1⟩ := seqAlice312_desc_pair hi0_lt hi1_lt h01 hv01
    have hv2_eq : (seqAlice312 n S ++ seqBob312 n T)[i₂.val] = ⟨3 * a.val + 1, by omega⟩ := by
      simp only [Fin.getElem_fin, List.getElem_append_left hi0_lt,
        List.getElem_append_left hi1_lt, ha0, ha1] at hv12 hv20
      have h1 : 3 * a.val < ((seqAlice312 n S ++ seqBob312 n T)[i₂.val]).val := Fin.lt_def.mp hv12
      have h2 : ((seqAlice312 n S ++ seqBob312 n T)[i₂.val]).val < 3 * a.val + 2 :=
        Fin.lt_def.mp hv20
      exact Fin.ext (by change _ = 3 * a.val + 1; omega)
    have hmem2 : (⟨3 * a.val + 1, by omega⟩ : Fin (3 * n)) ∈ seqAlice312 n S ++ seqBob312 n T := by
      rw [← hv2_eq]; exact List.getElem_mem _
    rcases List.mem_append.mp hmem2 with hA | hB
    · exfalso
      simp only [seqAlice312, List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and,
        List.mem_cons, List.not_mem_nil, or_false] at hA
      rcases hA with ⟨b, -, h | h⟩ <;> have := congrArg Fin.val h <;> simp at this <;> omega
    · simp only [seqBob312, List.mem_map, List.mem_reverse, List.mem_filter, List.mem_finRange,
        true_and] at hB
      rcases hB with ⟨b, hbT, hb_eq⟩
      have hba : b = a := Fin.ext (by have := congrArg Fin.val hb_eq; simp at this; omega)
      subst hba
      exact ⟨b, haS, hbT⟩
  · rintro ⟨a, haS, haT⟩
    have hmem_B : (⟨3 * a.val + 1, by omega⟩ : Fin (3 * n)) ∈ seqBob312 n T := by
      simp only [seqBob312, List.mem_map, List.mem_reverse, List.mem_filter, List.mem_finRange,
        true_and]
      exact ⟨a, haT, rfl⟩
    obtain ⟨j₀, hj₀, j₁, hj₁, hlt01, hv0, hv1⟩ :
        ∃ j₀ : ℕ, ∃ hj₀ : j₀ < (seqAlice312 n S).length,
        ∃ j₁ : ℕ, ∃ hj₁ : j₁ < (seqAlice312 n S).length,
          j₀ < j₁ ∧
          (seqAlice312 n S)[j₀]'hj₀ = ⟨3 * a.val + 2, by omega⟩ ∧
          (seqAlice312 n S)[j₁]'hj₁ = ⟨3 * a.val, by omega⟩ := by
      have hmemL : a ∈ (List.finRange n).filter S := by simp [haS]
      obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hmemL
      let f : Fin n → List (Fin (3 * n)) := fun i ↦
        [⟨3 * i.val + 2, by omega⟩, ⟨3 * i.val, by omega⟩]
      have hseq_eq : seqAlice312 n S = l₁.flatMap f ++ (⟨3 * a.val + 2, by omega⟩ ::
          ⟨3 * a.val, by omega⟩ :: l₂.flatMap f) := by
        simp [seqAlice312, hl, f, List.flatMap_append, List.flatMap_cons]
      refine ⟨(l₁.flatMap f).length, by rw [hseq_eq]; simp,
        (l₁.flatMap f).length + 1, by rw [hseq_eq]; simp, Nat.lt_succ_self _, ?_, ?_⟩
      · simp [hseq_eq]
      · simp [hseq_eq]
    obtain ⟨j₂, hj₂, hv2⟩ := List.getElem_of_mem hmem_B
    refine ⟨⟨j₀, by simp; omega⟩, ⟨j₁, by simp; omega⟩,
      ⟨(seqAlice312 n S).length + j₂, by simp; omega⟩, hlt01,
      by change j₁ < (seqAlice312 n S).length + j₂; omega, ?_, ?_⟩
    · simp only [Fin.getElem_fin, List.getElem_append_left hj₁,
        List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, hv1, hv2]
      change 3 * a.val < 3 * a.val + 1; omega
    · simp only [Fin.getElem_fin, List.getElem_append_left hj₀,
        List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, hv0, hv2]
      change 3 * a.val + 1 < 3 * a.val + 2; omega

/-- Every non-monotone permutation of `Fin 3` is one of `pat312`, `pat132`, `pat213`, `pat231`. -/
private theorem nonMonotone_fin3_cases (π : Equiv.Perm (Fin 3)) (hnm : ¬ IsMonotone π) :
    π = pat312 ∨ π = permComplement pat312 ∨
      π = permReverse pat312 ∨ π = permComplement (permReverse pat312) := by
  have hall : ∀ σ : Equiv.Perm (Fin 3),
      σ = 1 ∨ σ = Fin.revPerm ∨ σ = pat312 ∨ σ = permComplement pat312 ∨
        σ = permReverse pat312 ∨ σ = permComplement (permReverse pat312) := by
    decide
  rcases hall π with rfl | rfl | h | h | h | h
  · exact absurd ((isMonotone_eq_iff _).mpr (Or.inl rfl)) hnm
  · exact absurd ((isMonotone_eq_iff _).mpr (Or.inr rfl)) hnm
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

/-- Every non-monotone length-3 pattern `π` makes `π-SequencePPM_{3n}`
`1-(intersectsFun n)`-hard. -/
theorem isKHard_intersects_seqPpm_of_nonMonotone_three {π : Equiv.Perm (Fin 3)}
    (hnm : ¬ IsMonotone π) (n : ℕ) :
    IsKHard 1 (seqPpmProblem π (3 * n)) (intersectsFun n) := by
  have h312 := isKHard_intersects_seqPpm_pat312 n
  rcases nonMonotone_fin3_cases π hnm with rfl | rfl | rfl | rfl
  · exact h312
  · exact isKHard_complement_seqPpm h312
  · exact isKHard_reverse_seqPpm_of_symm intersectsFun_symm h312
  · exact isKHard_complement_seqPpm (isKHard_reverse_seqPpm_of_symm intersectsFun_symm h312)

/-- Lemma `p:lb-non-mon-seq-3` (`main.tex:509`): for every non-monotone pattern $\pi$ of length
$3$, any $p$-pass $b$-bit streaming algorithm solving $\pi\text{-}\mathrm{SequencePPM}_n$ satisfies
$\lfloor n / 3 \rfloor + 1 \le 2 p b$ whenever $3 \le n$. -/
theorem lemma_lb_non_mon_seq_3 {π : Equiv.Perm (Fin 3)} (hnm : ¬ IsMonotone π)
    {n p b : ℕ} (hn : 3 ≤ n) (hp : 0 < p) (hsol : SolvableInSpace (seqPpmProblem π n) p b) :
    n / 3 + 1 ≤ 2 * p * b := by
  have hm : 0 < n / 3 := by omega
  have hhard := isKHard_mono_seqPpm (Nat.mul_div_le n 3)
    (isKHard_intersects_seqPpm_of_nonMonotone_three hnm (n / 3))
  have hlb := le_two_mul_mul_mul_of_isKHard_intersects (by decide : 0 < 1) hp hm hhard hsol
  simpa using hlb

/-- Theorem `p:lb-non-mon-seq-passes` (`main.tex:521`): for every non-monotone pattern $\pi$ of
length $k \ge 3$, $\pi\text{-}\mathrm{SequencePPM}_n$ is $1$-$\mathrm{Intersects}_m$-hard for
$m = \lfloor n / (3 \cdot 2^{k - 3}) \rfloor$, hence every $p$-pass $b$-bit algorithm satisfies
$n / (3 \cdot 2^{k - 3}) + 1 \le 2 p b$ whenever $3 \cdot 2^{k - 3} \le n$. (This strictly
strengthens the paper's $\Omega_\pi(n/p - \log n)$ statement by lifting $1$-hardness directly
without pass-boundary overhead.) -/
theorem theorem_lb_non_mon_seq_passes {k n p b : ℕ} {π : Equiv.Perm (Fin k)} (hk : 3 ≤ k)
    (hnm : ¬ IsMonotone π) (hn : 3 * 2 ^ (k - 3) ≤ n) (hp : 0 < p)
    (hsol : SolvableInSpace (seqPpmProblem π n) p b) :
    n / (3 * 2 ^ (k - 3)) + 1 ≤ 2 * p * b := by
  have hlifting : ∀ d : ℕ, ∀ (σ : Equiv.Perm (Fin (d + 3))), ¬ IsMonotone σ →
      ∀ m : ℕ, IsKHard 1 (seqPpmProblem σ (3 * 2 ^ d * m)) (intersectsFun m) := by
    intro d
    induction d with
    | zero =>
      intro σ hσ m
      simpa using isKHard_intersects_seqPpm_of_nonMonotone_three hσ m
    | succ d ih =>
      intro σ hσ m
      obtain ⟨σ₀, hσ₀, hext⟩ := exists_nonMonotone_isOneStepExt (by omega) hσ
      have hprev := ih σ₀ hσ₀ m
      have hstep := isKHard_of_isOneStepExt_seqPpm (by omega) (by decide) hext hprev
      have hmul : 2 * (3 * 2 ^ d * m) = 3 * 2 ^ (d + 1) * m := by ring
      rwa [hmul] at hstep
  obtain ⟨d, hd⟩ : ∃ d, k = d + 3 := ⟨k - 3, by omega⟩
  subst hd
  have hsub : d + 3 - 3 = d := by omega
  rw [hsub] at hn ⊢
  set m := n / (3 * 2 ^ d)
  have hm : 0 < m := Nat.div_pos hn (by positivity)
  have hle : 3 * 2 ^ d * m ≤ n := Nat.mul_div_le n (3 * 2 ^ d)
  have hhard := isKHard_mono_seqPpm hle (hlifting d π hnm m)
  have hlb := le_two_mul_mul_mul_of_isKHard_intersects (by decide : 0 < 1) hp hm hhard hsol
  simpa using hlb

/-- Theorem `p:lb-non-mon-seq` (`main.tex:212`): 1-pass $\Omega_\pi(n)$ space lower bound for every
non-monotone pattern $\pi$ of length $k \ge 3$ in `SequencePPM`. -/
theorem theorem_lb_non_mon_seq {k n b : ℕ} {π : Equiv.Perm (Fin k)} (hk : 3 ≤ k)
    (hnm : ¬ IsMonotone π) (hn : 3 * 2 ^ (k - 3) ≤ n)
    (hsol : SolvableInSpace (seqPpmProblem π n) 1 b) :
    n / (3 * 2 ^ (k - 3)) + 1 ≤ 2 * b := by
  simpa using theorem_lb_non_mon_seq_passes hk hnm hn (by decide) hsol

/-! ### Section 4.1: Counterexample to literal uncomplemented `disjFun` hardness -/

/-- Counterexample showing why Section 4's reductions target `intersectsFun` (the complement of
`disjFun`): `4231-PPM_4` is NOT `1-(disjFun 1)`-hard (`main.tex:285,301,541`). -/
theorem not_isKHard_disj_pat4231_four :
    ¬ IsKHard 1 (ppmProblem pat4231 4) (disjFun 1) := by
  intro h
  rcases isKHard_iff.mp h with ⟨f, g, hfg⟩
  have hunique : ∀ τ : List (Fin 4), IsPermStream 4 τ → ContainsPattern pat4231 τ →
      τ = [3, 1, 2, 0] := by
    intro τ hτ hpat
    have hlen : τ.length = 4 := hτ.length_eq
    rw [containsPattern_iff] at hpat
    rcases hpat with ⟨e, he⟩
    have he_id : ∀ i : Fin 4, (e i).val = i.val := by
      have hge : ∀ i : ℕ, (hi : i < 4) → i ≤ (e ⟨i, hi⟩).val := by
        intro i hi
        induction i with
        | zero => exact Nat.zero_le _
        | succ i ih =>
          have h1 := ih (by omega)
          have h2 : (e ⟨i, by omega⟩).val < (e ⟨i + 1, hi⟩).val :=
            e.strictMono (by change i < i + 1; omega)
          omega
      have hle : ∀ i : ℕ, (hi : i < 4) → (e ⟨i, hi⟩).val ≤ i := by
        intro i hi
        have hstep : ∀ d : ℕ, (hd : i + d < 4) → (e ⟨i, hi⟩).val + d ≤ (e ⟨i + d, hd⟩).val := by
          intro d hd
          induction d with
          | zero => simp
          | succ d ih =>
            have h1 := ih (by omega)
            have h2 : (e ⟨i + d, by omega⟩).val < (e ⟨i + (d + 1), hd⟩).val :=
              e.strictMono (by change i + d < i + (d + 1); omega)
            omega
        have h3 := hstep (3 - i) (by omega)
        have hlt := (e ⟨i + (3 - i), by omega⟩).isLt
        omega
      intro i
      exact le_antisymm (hle i.val i.isLt) (hge i.val i.isLt)
    have hval : ∀ i : Fin 4, τ[i.val]'(by omega) = pat4231 i := by
      intro i
      have hcard_lt : (Finset.univ.filter fun j : Fin 4 ↦
          τ[j.val]'(by omega) < τ[i.val]'(by omega)).card = (pat4231 i).val := by
        have hfilt : (Finset.univ.filter fun j : Fin 4 ↦
            τ[j.val]'(by omega) < τ[i.val]'(by omega)) =
            Finset.univ.filter fun j : Fin 4 ↦ pat4231 j < pat4231 i := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have h1 := he j i
          simp only [Fin.getElem_fin, he_id] at h1
          exact h1.symm
        rw [hfilt]
        have himg : (Finset.univ.filter fun j : Fin 4 ↦ pat4231 j < pat4231 i).image pat4231 =
            Finset.univ.filter fun x : Fin 4 ↦ x < pat4231 i := by
          ext x
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨j, hj, hx⟩ ↦ hx ▸ hj, fun hx ↦ ⟨pat4231.symm x, by simpa using hx, by simp⟩⟩
        rw [← Finset.card_image_of_injective _ pat4231.injective, himg]
        have hcard_fin : ∀ y : Fin 4, (Finset.univ.filter fun x : Fin 4 ↦ x < y).card = y.val := by
          decide
        exact hcard_fin (pat4231 i)
      have hcard_tau : (Finset.univ.filter fun j : Fin 4 ↦
          τ[j.val]'(by omega) < τ[i.val]'(by omega)).card = (τ[i.val]'(by omega)).val := by
        let φ : Fin 4 → Fin 4 := fun j ↦ τ[j.val]'(by omega)
        have hφ_inj : Function.Injective φ := by
          intro a b hab
          have hnd := isSeqStream_iff_nodup.mp hτ.isSeqStream
          have heq : (⟨a.val, by omega⟩ : Fin τ.length) = ⟨b.val, by omega⟩ :=
            (List.nodup_iff_injective_getElem.mp hnd) hab
          exact Fin.ext (congrArg (Fin.val : Fin τ.length → ℕ) heq)
        have hφ_surj : Function.Surjective φ :=
          ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, rfl⟩).2
        have himg : (Finset.univ.filter fun j : Fin 4 ↦ φ j < φ i).image φ =
            Finset.univ.filter fun x : Fin 4 ↦ x < φ i := by
          ext x
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨j, hj, rfl⟩; exact hj
          · intro hx
            obtain ⟨j, rfl⟩ := hφ_surj x
            exact ⟨j, hx, rfl⟩
        rw [← Finset.card_image_of_injective _ hφ_inj, himg]
        have hcard_fin : ∀ y : Fin 4, (Finset.univ.filter fun x : Fin 4 ↦ x < y).card = y.val := by
          decide
        exact hcard_fin (φ i)
      exact Fin.ext (hcard_tau.symm.trans hcard_lt)
    apply List.ext_getElem (by simp [hlen])
    intro i hi1 hi2
    have h1 := hval ⟨i, by omega⟩
    rw [h1]
    have hpat4 : ∀ j : Fin 4, pat4231 j = ([3, 1, 2, 0] : List (Fin 4))[j.val]'(by simp) := by
      decide
    exact hpat4 ⟨i, by omega⟩
  have hpair : ∀ S T : BitString 1,
      IsPermStream 4 (f 0 S ++ g 0 T) ∧
        (ContainsPattern pat4231 (f 0 S ++ g 0 T) ↔ disjFun 1 S T = true) := by
    intro S T
    have h1 := hfg S T
    rw [interleaveStreams_one, mem_ppmProblem_domain, mem_ppmProblem_yes] at h1
    refine ⟨h1.1, ?_⟩
    simpa [h1.1] using h1.2
  let z0 : BitString 1 := fun _ ↦ false
  let z1 : BitString 1 := fun _ ↦ true
  have hd00 : disjFun 1 z0 z0 = true := by rw [disjFun_eq_disjointness]; decide
  have hd01 : disjFun 1 z0 z1 = true := by rw [disjFun_eq_disjointness]; decide
  have hd10 : disjFun 1 z1 z0 = true := by rw [disjFun_eq_disjointness]; decide
  have hd11 : disjFun 1 z1 z1 = false := by rw [disjFun_eq_disjointness]; decide
  have heq00 : f 0 z0 ++ g 0 z0 = [3, 1, 2, 0] :=
    hunique _ (hpair z0 z0).1 ((hpair z0 z0).2.mpr hd00)
  have heq01 : f 0 z0 ++ g 0 z1 = [3, 1, 2, 0] :=
    hunique _ (hpair z0 z1).1 ((hpair z0 z1).2.mpr hd01)
  have heq10 : f 0 z1 ++ g 0 z0 = [3, 1, 2, 0] :=
    hunique _ (hpair z1 z0).1 ((hpair z1 z0).2.mpr hd10)
  have hg_eq : g 0 z1 = g 0 z0 := List.append_cancel_left (heq01.trans heq00.symm)
  have h11 : f 0 z1 ++ g 0 z1 = [3, 1, 2, 0] := by rw [hg_eq, heq10]
  have hpat11 : ContainsPattern pat4231 (f 0 z1 ++ g 0 z1) := by
    rw [h11, ← heq00]
    exact (hpair z0 z0).2.mpr hd00
  have htrue : disjFun 1 z1 z1 = true := (hpair z1 z1).2.mp hpat11
  rw [hd11] at htrue
  exact Bool.false_ne_true htrue

end Papers.arxiv_2507_11291
