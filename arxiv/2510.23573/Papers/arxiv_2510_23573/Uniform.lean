module

/- Source paper attribution (adapted work):
Kyle Celano, Abigail Ollson, Niraj Velankar, and Jun Yan,
"An Erdős–Szekeres type result for words with repeats", arXiv:2510.23573,
https://arxiv.org/abs/2510.23573 (Discrete Mathematics & Theoretical Computer Science,
vol. 28:1, Permutation Patterns 2025, DOI: 10.46298/dmtcs.16801, 2026).
Copyright © 2026 Kyle Celano, Abigail Ollson, Niraj Velankar, and Jun Yan.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
(CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted from the
source paper; no endorsement by the original authors or licensor is implied.
See README.md. -/

public import Papers.arxiv_2510_23573.Unavoidable
public import Mathlib.Order.Interval.Finset.Nat

import PaperLib.Order.Monotone.ErdosSzekeres

/-!
# Uniform `(k + 1)`-Occurrence Repeat Pattern Upper Bound (`arXiv:2510.23573`)

Formalization of the Section 4 uniform `(k + 1)`-occurrence upper bound from Celano, Ollson,
Velankar, and Yan, *An Erdős–Szekeres type result for words with repeats* (`arXiv:2510.23573`,
Section 4): for every `k ≥ 1`, any word in which at least `n ^ 6 + 1` distinct letters each occur
at least `k + 1` times (and in particular any word consisting of exactly `k + 1` occurrences of
each number in `{1, ..., n ^ 6 + 1}`) contains either an oriented uniform block-repeat pattern
`(0^{k+1}1^{k+1}⋯n^{k+1})^e` or a bimonotone pattern `(012⋯n)^{e₁}(012⋯n)^{e₂}`.

## Main declarations

- `Papers.arxiv_2510_23573.containsUniformRepeatPattern_of_card_ge`: general finite-alphabet
  upper bound over any `[LinearOrder α]` when a finite set `S` of at least `n ^ 6 + 1` letters
  each occur at least `k + 1` times in `w`.
- `Papers.arxiv_2510_23573.containsUniformRepeatPattern_of_exact_Icc`: specialization to words
  over `ℕ` consisting of exactly `k + 1` occurrences of each element of `Finset.Icc 1 (n ^ 6 + 1)`
  and `0` occurrences outside `Finset.Icc 1 (n ^ 6 + 1)`.

## Source correspondence

- `final.tex` (lines 485–491): first part of the uniform
  `(k + 1)`-occurrence proposition:
  `Papers.arxiv_2510_23573.containsUniformRepeatPattern_of_card_ge`,
  `Papers.arxiv_2510_23573.containsUniformRepeatPattern_of_exact_Icc`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_23573

open List

section UniformRepeat

private lemma block_offset_lt {x M : ℕ} (t : Fin x) {k : ℕ} (hk : k ≤ M) :
    t.val * M + k < x * M + 1 := by
  have h1 : t.val * M + k ≤ (t.val + 1) * M := by rw [Nat.add_mul, Nat.one_mul]; omega
  exact Nat.lt_succ_of_le (h1.trans (Nat.mul_le_mul_right M t.isLt))

private lemma block_strict_offset_lt {x M : ℕ} {u k : ℕ} (hu : u < x) (hk : k < M) :
    u * M + k < x * M + 1 :=
  block_offset_lt ⟨u, hu⟩ hk.le

private lemma uniform_branch {α : Type*} [LinearOrder α] {w : List α} {k n : ℕ} (hk : 1 ≤ k)
    (e₁ : WordDir) (a' : Fin (n ^ 3 + 1) ↪o Fin w.length)
    (blk' : Fin (n ^ 3 + 1) → Fin (k + 1) ↪o Fin w.length)
    (hblk0 : ∀ i, blk' i 0 = a' i)
    (hblk_val : ∀ i r, w.get (blk' i r) = w.get (a' i))
    (ha' : match e₁ with
      | .id => StrictMono (fun i ↦ w.get (a' i))
      | .rev => StrictAnti (fun i ↦ w.get (a' i))) :
    ContainsUniformRepeatPattern k n w := by
  classical
  rw [containsUniformRepeatPattern_iff]
  let kLast : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
  have hk_pos : (0 : Fin (k + 1)) < kLast := hk
  have ha'_inj : Function.Injective (fun i ↦ w.get (a' i)) := by
    cases e₁ with
    | id => exact ha'.injective
    | rev => exact ha'.injective
  have hn3 : n ^ 3 = n * n ^ 2 := by ring
  have hmul_eq : ∀ u : ℕ, (u + 1) * n ^ 2 = u * n ^ 2 + n ^ 2 := fun u ↦ by
    rw [Nat.add_mul, Nat.one_mul]
  by_cases hblk : ∃ t : Fin n, ∀ q : Fin (n ^ 2 + 1),
      a' ⟨(t.val + 1) * n ^ 2, Nat.lt_succ_of_le (hn3 ▸ Nat.mul_le_mul_right _ t.isLt)⟩ <
        blk' ⟨t.val * n ^ 2 + q.val, hn3 ▸ block_offset_lt t (Nat.le_of_lt_succ q.isLt)⟩ kLast
  · right
    rcases hblk with ⟨t, ht⟩
    let blkIdx : Fin (n ^ 2 + 1) ↪o Fin (n ^ 3 + 1) :=
      OrderEmbedding.ofStrictMono
        (fun q ↦ ⟨t.val * n ^ 2 + q.val, hn3 ▸ block_offset_lt t (Nat.le_of_lt_succ q.isLt)⟩)
        (fun _ _ hij ↦ Nat.add_lt_add_left hij _)
    have hlast : blkIdx (Fin.last (n ^ 2)) =
        ⟨(t.val + 1) * n ^ 2, Nat.lt_succ_of_le (hn3 ▸ Nat.mul_le_mul_right _ t.isLt)⟩ :=
      Fin.ext (by change t.val * n ^ 2 + n ^ 2 = (t.val + 1) * n ^ 2; rw [hmul_eq])
    cases e₁ with
    | id =>
      obtain ⟨e₂, he₂⟩ := claim_biMonotone_of_second_occ_after_sq (e₁ := .id) (blkIdx.trans a')
        (fun q ↦ blk' (blkIdx q) kLast) (fun _ _ hij ↦ ha' (blkIdx.strictMono hij))
        (fun q ↦ hblk_val (blkIdx q) kLast)
        (fun q ↦ by change a' (blkIdx (Fin.last (n ^ 2))) < _; rw [hlast]; exact ht q)
      exact ⟨.id, e₂, he₂⟩
    | rev =>
      obtain ⟨e₂, he₂⟩ := claim_biMonotone_of_second_occ_after_sq (e₁ := .rev) (blkIdx.trans a')
        (fun q ↦ blk' (blkIdx q) kLast) (fun _ _ hij ↦ ha' (blkIdx.strictMono hij))
        (fun q ↦ hblk_val (blkIdx q) kLast)
        (fun q ↦ by change a' (blkIdx (Fin.last (n ^ 2))) < _; rw [hlast]; exact ht q)
      exact ⟨.rev, e₂, he₂⟩
  · left
    push Not at hblk
    have hpick : ∀ t : Fin n, ∃ q : Fin (n ^ 2 + 1), q.val < n ^ 2 ∧
        blk' ⟨t.val * n ^ 2 + q.val, hn3 ▸ block_offset_lt t (Nat.le_of_lt_succ q.isLt)⟩ kLast <
          a' ⟨(t.val + 1) * n ^ 2, Nat.lt_succ_of_le (hn3 ▸ Nat.mul_le_mul_right _ t.isLt)⟩ := by
      intro t
      obtain ⟨q, hq⟩ := hblk t
      have hlt_last : q.val < n ^ 2 := by
        by_contra hge
        have hqeq : q.val = n ^ 2 := by omega
        have h1 : (⟨t.val * n ^ 2 + q.val,
              hn3 ▸ block_offset_lt t (Nat.le_of_lt_succ q.isLt)⟩ : Fin (n ^ 3 + 1)) =
            ⟨(t.val + 1) * n ^ 2, Nat.lt_succ_of_le (hn3 ▸ Nat.mul_le_mul_right _ t.isLt)⟩ :=
          Fin.ext (by change t.val * n ^ 2 + q.val = (t.val + 1) * n ^ 2; rw [hqeq, hmul_eq])
        have h0k : a' ⟨(t.val + 1) * n ^ 2,
              Nat.lt_succ_of_le (hn3 ▸ Nat.mul_le_mul_right _ t.isLt)⟩ <
            blk' ⟨t.val * n ^ 2 + q.val,
              hn3 ▸ block_offset_lt t (Nat.le_of_lt_succ q.isLt)⟩ kLast := by
          rw [← h1, ← hblk0]
          exact (blk' _).strictMono hk_pos
        exact not_le_of_gt h0k hq
      have hne : blk' ⟨t.val * n ^ 2 + q.val,
              hn3 ▸ block_offset_lt t (Nat.le_of_lt_succ q.isLt)⟩ kLast ≠
          a' ⟨(t.val + 1) * n ^ 2, Nat.lt_succ_of_le (hn3 ▸ Nat.mul_le_mul_right _ t.isLt)⟩ := by
        intro heq
        have hget := congrArg w.get heq
        rw [hblk_val] at hget
        have hidx := congrArg Fin.val (ha'_inj hget)
        simp only at hidx
        rw [hmul_eq] at hidx
        omega
      exact ⟨q, hlt_last, lt_of_le_of_ne hq hne⟩
    let pickQ : Fin n → Fin (n ^ 2 + 1) := fun t ↦ (hpick t).choose
    have hpick_lt : ∀ t : Fin n, (pickQ t).val < n ^ 2 := fun t ↦ (hpick t).choose_spec.1
    have hpick_pos : ∀ t : Fin n,
        blk' ⟨t.val * n ^ 2 + (pickQ t).val,
            hn3 ▸ block_offset_lt t (hpick_lt t).le⟩ kLast <
        a' ⟨(t.val + 1) * n ^ 2, Nat.lt_succ_of_le (hn3 ▸ Nat.mul_le_mul_right _ t.isLt)⟩ :=
      fun t ↦ (hpick t).choose_spec.2
    let idx : Fin (n + 1) → Fin (n ^ 3 + 1) := fun u ↦
      if hu : u.val < n then
        ⟨u.val * n ^ 2 + (pickQ ⟨u.val, hu⟩).val,
          hn3 ▸ block_strict_offset_lt hu (hpick_lt ⟨u.val, hu⟩)⟩
      else Fin.last (n ^ 3)
    have hidx_mono : StrictMono idx := by
      intro u₁ u₂ hu
      have hu₁ : u₁.val < n := by omega
      have hq₁ := hpick_lt ⟨u₁.val, hu₁⟩
      have hadd₁ := hmul_eq u₁.val
      by_cases hu₂ : u₂.val < n
      · simp only [idx, hu₁, hu₂, ↓reduceDIte]
        change u₁.val * n ^ 2 + (pickQ ⟨u₁.val, hu₁⟩).val <
            u₂.val * n ^ 2 + (pickQ ⟨u₂.val, hu₂⟩).val
        have h2 : (u₁.val + 1) * n ^ 2 ≤ u₂.val * n ^ 2 := Nat.mul_le_mul_right _ hu
        omega
      · simp only [idx, hu₁, hu₂, ↓reduceDIte]
        change u₁.val * n ^ 2 + (pickQ ⟨u₁.val, hu₁⟩).val < n ^ 3
        have h2 : (u₁.val + 1) * n ^ 2 ≤ n * n ^ 2 := Nat.mul_le_mul_right _ hu₁
        omega
    refine ⟨e₁, containsPattern_blockRepeatPattern_orient_iff.mpr
      ⟨fun u ↦ w.get (a' (idx u)), fun u r ↦ blk' (idx u) r,
        fun u ↦ (blk' (idx u)).strictMono, ?_, fun u r ↦ hblk_val (idx u) r, by
        cases e₁ with
        | id => exact fun u₁ u₂ hu ↦ ha' (hidx_mono hu)
        | rev => exact fun u₁ u₂ hu ↦ ha' (hidx_mono hu)⟩⟩
    intro u₁ u₂ hu r₁ r₂
    have hu₁ : u₁.val < n := by omega
    have hspec := hpick_pos ⟨u₁.val, hu₁⟩
    have hidx_u1 : idx u₁ = ⟨u₁.val * n ^ 2 + (pickQ ⟨u₁.val, hu₁⟩).val,
        hn3 ▸ block_strict_offset_lt hu₁ (hpick_lt ⟨u₁.val, hu₁⟩)⟩ := by
      dsimp only [idx]; simp only [hu₁, ↓reduceDIte]
    have hle_u₂ : (⟨(u₁.val + 1) * n ^ 2,
          Nat.lt_succ_of_le (hn3 ▸ Nat.mul_le_mul_right _ hu₁)⟩ : Fin (n ^ 3 + 1)) ≤
        idx u₂ := by
      by_cases hu₂ : u₂.val < n
      · simp only [idx, hu₂, ↓reduceDIte]
        change (u₁.val + 1) * n ^ 2 ≤ u₂.val * n ^ 2 + (pickQ ⟨u₂.val, hu₂⟩).val
        have hmul : (u₁.val + 1) * n ^ 2 ≤ u₂.val * n ^ 2 := Nat.mul_le_mul_right _ hu
        omega
      · simp only [idx, hu₂, ↓reduceDIte]
        change (u₁.val + 1) * n ^ 2 ≤ n ^ 3
        exact hn3 ▸ Nat.mul_le_mul_right _ hu₁
    have h1 : blk' (idx u₁) r₁ ≤ blk' (idx u₁) kLast :=
      (blk' (idx u₁)).monotone (Nat.le_of_lt_succ r₁.isLt)
    have h2 : a' (idx u₂) ≤ blk' (idx u₂) r₂ := by
      rw [← hblk0]
      exact (blk' (idx u₂)).monotone (Nat.zero_le r₂.val)
    dsimp only
    rw [hidx_u1] at h1 ⊢
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le (lt_of_lt_of_le hspec (a'.monotone hle_u₂)) h2)

/-- **Uniform `(k + 1)`-occurrence upper bound** (general finite-alphabet form): if `1 ≤ k` and a
finite set `S` of at least `n ^ 6 + 1` letters each occur at least `k + 1` times in `w`, then `w`
contains either `(0^{k+1}1^{k+1}⋯n^{k+1})^e` or `(012⋯n)^{e₁}(012⋯n)^{e₂}`. -/
theorem containsUniformRepeatPattern_of_card_ge {α : Type*} [LinearOrder α]
    {k n : ℕ} (hk : 1 ≤ k) {w : List α} {S : Finset α}
    (hcard : n ^ 6 + 1 ≤ S.card) (hcnt : ∀ x ∈ S, k + 1 ≤ w.count x) :
    ContainsUniformRepeatPattern k n w := by
  let occ : { x : α // x ∈ S } → Fin (k + 1) ↪o Fin w.length := fun x ↦
    have hx : k + 1 ≤ (w.letterPositions x.1).card := by
      rw [card_letterPositions]; exact hcnt x.1 x.2
    (Fin.castLEOrderEmb hx).trans ((w.letterPositions x.1).orderEmbOfFin rfl)
  have hocc_get : ∀ x r, w.get (occ x r) = x.1 := fun x r ↦
    mem_letterPositions.mp (Finset.orderEmbOfFin_mem (w.letterPositions x.1) rfl _)
  let fPos : { x : α // x ∈ S } → Fin w.length := fun x ↦ occ x 0
  have hfPos_inj : Function.Injective fPos := fun x₁ x₂ h ↦ by
    apply Subtype.ext; rw [← hocc_get x₁ 0, ← hocc_get x₂ 0]; exact congrArg w.get h
  let F : Finset (Fin w.length) := Finset.univ.image fPos
  have hF_card : n ^ 6 + 1 ≤ F.card := by
    rw [Finset.card_image_of_injective _ hfPos_inj, Finset.card_univ, Fintype.card_coe]
    exact hcard
  let a : Fin (n ^ 6 + 1) ↪o Fin w.length :=
    (Fin.castLEOrderEmb hF_card).trans (F.orderEmbOfFin rfl)
  have ha_mem : ∀ i : Fin (n ^ 6 + 1), w.get (a i) ∈ S := fun i ↦ by
    have hm : a i ∈ F := Finset.orderEmbOfFin_mem F rfl ((Fin.castLEOrderEmb hF_card) i)
    obtain ⟨x, -, hx⟩ := Finset.mem_image.mp hm
    rw [← hx, hocc_get x 0]; exact x.2
  have ha_fPos : ∀ i : Fin (n ^ 6 + 1), fPos ⟨w.get (a i), ha_mem i⟩ = a i := fun i ↦ by
    have hm : a i ∈ F := Finset.orderEmbOfFin_mem F rfl ((Fin.castLEOrderEmb hF_card) i)
    obtain ⟨x, -, hx⟩ := Finset.mem_image.mp hm
    have hxeq : (⟨w.get (a i), ha_mem i⟩ : { x : α // x ∈ S }) = x := by
      apply Subtype.ext; dsimp only; rw [← hx, hocc_get x 0]
    rw [hxeq, hx]
  let blk : Fin (n ^ 6 + 1) → Fin (k + 1) ↪o Fin w.length := fun i ↦
    occ ⟨w.get (a i), ha_mem i⟩
  have ha_inj : Function.Injective (fun i ↦ w.get (a i)) := fun i j hij ↦ by
    apply a.injective
    rw [← ha_fPos i, ← ha_fPos j]
    have hsub : (⟨w.get (a i), ha_mem i⟩ : { x : α // x ∈ S }) =
        ⟨w.get (a j), ha_mem j⟩ := Subtype.ext hij
    rw [hsub]
  have hle : n ^ 3 * n ^ 3 + 1 ≤ n ^ 6 + 1 := by
    have h6 : n ^ 3 * n ^ 3 = n ^ 6 := by ring
    omega
  rcases exists_strictMono_or_strictAnti_succ_of_injective_of_le hle ha_inj with
      ⟨g, hg⟩ | ⟨h, hh⟩
  · exact uniform_branch hk .id (g.trans a) (fun i ↦ blk (g i))
      (fun i ↦ ha_fPos (g i)) (fun i r ↦ hocc_get ⟨w.get (a (g i)), ha_mem (g i)⟩ r) hg
  · exact uniform_branch hk .rev (h.trans a) (fun i ↦ blk (h i))
      (fun i ↦ ha_fPos (h i)) (fun i r ↦ hocc_get ⟨w.get (a (h i)), ha_mem (h i)⟩ r) hh

/-- **Uniform `(k + 1)`-occurrence upper bound** (exact `[n ^ 6 + 1]` word form): for `1 ≤ k`,
every word over `ℕ` consisting of exactly `k + 1` occurrences of each number in
`{1, ..., n ^ 6 + 1}` contains either `(0^{k+1}1^{k+1}⋯n^{k+1})^e` or
`(012⋯n)^{e₁}(012⋯n)^{e₂}`. -/
theorem containsUniformRepeatPattern_of_exact_Icc {k n : ℕ} (hk : 1 ≤ k) {w : List ℕ}
    (hw : ∀ x : ℕ, w.count x = if x ∈ Finset.Icc 1 (n ^ 6 + 1) then k + 1 else 0) :
    ContainsUniformRepeatPattern k n w := by
  refine containsUniformRepeatPattern_of_card_ge hk (S := Finset.Icc 1 (n ^ 6 + 1)) ?_ ?_
  · rw [Nat.card_Icc]; omega
  · intro x hx
    have h := hw x
    simp only [hx, ↓reduceIte] at h
    omega

end UniformRepeat

end Papers.arxiv_2510_23573

end
