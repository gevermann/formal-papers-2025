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

public import Papers.arxiv_2510_23573.Characterizations

import PaperLib.Order.Monotone.ErdosSzekeres

/-!
# Unavoidable Repeat Pattern Upper Bounds (`arXiv:2510.23573`)

Formalization of the unavoidable repeat pattern upper bounds for Celano, Ollson, Velankar,
and Yan, *An Erdős–Szekeres type result for words with repeats* (`arXiv:2510.23573`, Sections 1
and 2, together with the asymmetric upper bound):

1. **Bimonotone block forcing**:
   `Papers.arxiv_2510_23573.claim_biMonotone_of_second_occ_after` (general asymmetric
   `r * s + 1` form) and `Papers.arxiv_2510_23573.claim_biMonotone_of_second_occ_after_sq`
   (symmetric `n ^ 2 + 1` form).
2. **Asymmetric and symmetric unavoidable repeat theorems**:
   `Papers.arxiv_2510_23573.containsAsymmetricRepeatPattern_of_repeatCount_ge` (and
   `Papers.arxiv_2510_23573.containsAsymmetricRepeatPattern_of_repeatCount_eq`), proved for all
   `k, x₁, x₂, y₁, y₂, z₁, z₂ : ℕ` (including `0`) and any linearly ordered alphabet `α`,
   specializing immediately to
   `Papers.arxiv_2510_23573.containsUnavoidableRepeatPattern_of_repeatCount_ge` (and
   `Papers.arxiv_2510_23573.containsUnavoidableRepeatPattern_of_repeatCount_eq`) for all
   `k, n : ℕ`.

## Main declarations

- `Papers.arxiv_2510_23573.claim_biMonotone_of_second_occ_after`,
  `Papers.arxiv_2510_23573.claim_biMonotone_of_second_occ_after_sq`: bimonotone pattern forcing
  when all second occurrences follow the block's last first occurrence.
- `Papers.arxiv_2510_23573.containsAsymmetricRepeatPattern_of_repeatCount_ge`,
  `Papers.arxiv_2510_23573.containsAsymmetricRepeatPattern_of_repeatCount_eq`: asymmetric
  unavoidable repeat pattern upper bound.
- `Papers.arxiv_2510_23573.containsUnavoidableRepeatPattern_of_repeatCount_ge`,
  `Papers.arxiv_2510_23573.containsUnavoidableRepeatPattern_of_repeatCount_eq`: symmetric
  unavoidable repeat pattern upper bound.

## Source correspondence

- `final.tex` (lines 164–172, 195–217, 474–481):
  - `\label{claim:main}` (lines 207–209):
    `Papers.arxiv_2510_23573.claim_biMonotone_of_second_occ_after`,
    `Papers.arxiv_2510_23573.claim_biMonotone_of_second_occ_after_sq`.
  - `\label{thm:asym}` upper bound (lines 475–481):
    `Papers.arxiv_2510_23573.containsAsymmetricRepeatPattern_of_repeatCount_ge`,
    `Papers.arxiv_2510_23573.containsAsymmetricRepeatPattern_of_repeatCount_eq` (generalized to
    all `ℕ` including `0` and arbitrary `[LinearOrder α]`).
  - `\label{prop: word with m repeats}` (lines 164–172, proved in lines 195–217):
    `Papers.arxiv_2510_23573.containsUnavoidableRepeatPattern_of_repeatCount_ge`,
    `Papers.arxiv_2510_23573.containsUnavoidableRepeatPattern_of_repeatCount_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_23573

open List

section UnavoidablePatterns

private lemma block_offset_lt {x M : ℕ} (t : Fin x) {k : ℕ} (hk : k ≤ M) :
    t.val * M + k < x * M + 1 := by
  have h1 : t.val * M + k ≤ (t.val + 1) * M := by rw [Nat.add_mul, Nat.one_mul]; omega
  exact Nat.lt_succ_of_le (h1.trans (Nat.mul_le_mul_right M t.isLt))

private lemma block_strict_offset_lt {x M : ℕ} {u k : ℕ} (hu : u < x) (hk : k < M) :
    u * M + k < x * M + 1 :=
  block_offset_lt ⟨u, hu⟩ hk.le

private lemma biMonotone_of_sub_emb {α : Type*} [LinearOrder α] {w : List α} {N m : ℕ}
    (e₁ e₂ : WordDir)
    (p₁ : Fin N ↪o Fin w.length) (q : Fin N → Fin w.length)
    (hp₁ : match e₁ with
      | .id => StrictMono (fun i ↦ w.get (p₁ i))
      | .rev => StrictAnti (fun i ↦ w.get (p₁ i)))
    (hval : ∀ i : Fin N, w.get (q i) = w.get (p₁ i))
    (hafter : ∀ i j : Fin N, p₁ i < q j)
    (hcard : (Finset.univ.image q).card = N) (hsub : Fin (m + 1) ↪o Fin N)
    (hmono₂ : match e₂ with
      | .id => StrictMono
          (fun b ↦ w.get ((hsub.trans ((Finset.univ.image q).orderEmbOfFin hcard)) b))
      | .rev => StrictAnti
          (fun b ↦ w.get ((hsub.trans ((Finset.univ.image q).orderEmbOfFin hcard)) b))) :
    w.ContainsPattern (biMonotonePattern m e₁ e₂) := by
  classical
  let S : Finset (Fin w.length) := Finset.univ.image q
  let p₂ : Fin (m + 1) ↪o Fin w.length := hsub.trans (S.orderEmbOfFin hcard)
  have hmem : ∀ b : Fin (m + 1), p₂ b ∈ S := fun b ↦ Finset.orderEmbOfFin_mem S hcard (hsub b)
  let idx : Fin (m + 1) → Fin N := fun b ↦ (Finset.mem_image.mp (hmem b)).choose
  have hidx_eq : ∀ b : Fin (m + 1), q (idx b) = p₂ b := fun b ↦
    (Finset.mem_image.mp (hmem b)).choose_spec.2
  have hp₂_inj : Function.Injective (fun b ↦ w.get (p₂ b)) := by
    cases e₂ with
    | id => exact hmono₂.injective
    | rev => exact hmono₂.injective
  have hidx_inj : Function.Injective idx := fun b₁ b₂ h ↦ by
    apply hp₂_inj; dsimp only; rw [← hidx_eq b₁, ← hidx_eq b₂, hval, hval, h]
  let I : Finset (Fin N) := Finset.univ.image idx
  have hI : I.card = m + 1 := by
    rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_fin]
  let q₁ : Fin (m + 1) ↪o Fin w.length := (I.orderEmbOfFin hI).trans p₁
  refine containsPattern_biMonotonePattern_of_image_eq q₁ p₂ (fun a b ↦ ?_) (by
      cases e₁ with
      | id => exact fun a b hab ↦ hp₁ ((I.orderEmbOfFin hI).strictMono hab)
      | rev => exact fun a b hab ↦ hp₁ ((I.orderEmbOfFin hI).strictMono hab))
    (by
      cases e₂ with
      | id => exact hmono₂
      | rev => exact hmono₂) ?_
  · rw [← hidx_eq b]
    exact hafter ((I.orderEmbOfFin hI) a) (idx b)
  · ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, rfl⟩
      have hmemI : (I.orderEmbOfFin hI) a ∈ I := Finset.orderEmbOfFin_mem I hI a
      obtain ⟨b, -, hb⟩ := Finset.mem_image.mp hmemI
      refine ⟨b, ?_⟩
      change w.get (p₂ b) = w.get (p₁ ((I.orderEmbOfFin hI) a))
      rw [← hidx_eq b, hval, hb]
    · rintro ⟨b, rfl⟩
      have hmemI : idx b ∈ I := Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩
      obtain ⟨a, ha⟩ := (Finset.range_orderEmbOfFin I hI).symm.subset hmemI
      refine ⟨a, ?_⟩
      change w.get (p₁ ((I.orderEmbOfFin hI) a)) = w.get (p₂ b)
      rw [ha, ← hidx_eq b, hval]

/-- **Bimonotone block forcing** (asymmetric form): if `r * s + 1` positions `p₁` in `w` have
values strictly monotone along `e₁` and each matching second occurrence `p₂ i` follows
`p₁ (Fin.last (r * s))`, then `w` contains `biMonotonePattern r e₁ .id` or
`biMonotonePattern s e₁ .rev`. -/
theorem claim_biMonotone_of_second_occ_after {α : Type*} [LinearOrder α]
    {w : List α} {r s : ℕ} {e₁ : WordDir}
    (p₁ : Fin (r * s + 1) ↪o Fin w.length) (p₂ : Fin (r * s + 1) → Fin w.length)
    (hp₁ : match e₁ with
      | .id => StrictMono (fun i ↦ w.get (p₁ i))
      | .rev => StrictAnti (fun i ↦ w.get (p₁ i)))
    (hval : ∀ i : Fin (r * s + 1), w.get (p₂ i) = w.get (p₁ i))
    (hafter : ∀ i : Fin (r * s + 1), p₁ (Fin.last (r * s)) < p₂ i) :
    w.ContainsPattern (biMonotonePattern r e₁ .id) ∨
      w.ContainsPattern (biMonotonePattern s e₁ .rev) := by
  have hp₁_inj : Function.Injective (fun i ↦ w.get (p₁ i)) := by
    cases e₁ with
    | id => exact hp₁.injective
    | rev => exact hp₁.injective
  have hp₂_inj : Function.Injective p₂ := fun i j hij ↦
    hp₁_inj (by dsimp only; rw [← hval i, ← hval j, hij])
  let S : Finset (Fin w.length) := Finset.univ.image p₂
  have hcard : S.card = r * s + 1 := by
    rw [Finset.card_image_of_injective _ hp₂_inj, Finset.card_fin]
  let embQ : Fin (r * s + 1) ↪o Fin w.length := S.orderEmbOfFin hcard
  have hembQ_inj : Function.Injective (fun k ↦ w.get (embQ k)) := by
    intro k₁ k₂ hk
    obtain ⟨i₁, -, hi₁⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem S hcard k₁)
    obtain ⟨i₂, -, hi₂⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem S hcard k₂)
    have heq : i₁ = i₂ := hp₁_inj (by
      dsimp only at hk ⊢; rw [← hval i₁, ← hval i₂, hi₁, hi₂, hk])
    exact embQ.injective (hi₁.symm.trans (congrArg p₂ heq |>.trans hi₂))
  have hafter' : ∀ i j : Fin (r * s + 1), p₁ i < p₂ j := fun i j ↦
    lt_of_le_of_lt (p₁.monotone (Fin.le_last i)) (hafter j)
  rcases exists_strictMono_or_strictAnti_succ_of_injective_of_le (r * s + 1).le_refl
      hembQ_inj with
      ⟨g, hg⟩ | ⟨h, hh⟩
  · cases e₁ with
    | id => exact Or.inl (biMonotone_of_sub_emb .id .id p₁ p₂ hp₁ hval hafter' hcard g hg)
    | rev => exact Or.inl (biMonotone_of_sub_emb .rev .id p₁ p₂ hp₁ hval hafter' hcard g hg)
  · cases e₁ with
    | id => exact Or.inr (biMonotone_of_sub_emb .id .rev p₁ p₂ hp₁ hval hafter' hcard h hh)
    | rev => exact Or.inr (biMonotone_of_sub_emb .rev .rev p₁ p₂ hp₁ hval hafter' hcard h hh)

/-- **Bimonotone block forcing** (symmetric form): specialization of
`claim_biMonotone_of_second_occ_after` to a block of length `n ^ 2 + 1`. -/
theorem claim_biMonotone_of_second_occ_after_sq {α : Type*} [LinearOrder α]
    {w : List α} {n : ℕ} {e₁ : WordDir}
    (p₁ : Fin (n ^ 2 + 1) ↪o Fin w.length) (p₂ : Fin (n ^ 2 + 1) → Fin w.length)
    (hp₁ : match e₁ with
      | .id => StrictMono (fun i ↦ w.get (p₁ i))
      | .rev => StrictAnti (fun i ↦ w.get (p₁ i)))
    (hval : ∀ i : Fin (n ^ 2 + 1), w.get (p₂ i) = w.get (p₁ i))
    (hafter : ∀ i : Fin (n ^ 2 + 1), p₁ (Fin.last (n ^ 2)) < p₂ i) :
    ∃ e₂ : WordDir, w.ContainsPattern (biMonotonePattern n e₁ e₂) := by
  have hsq : n ^ 2 = n * n := sq n
  let cast : Fin (n * n + 1) ≃o Fin (n ^ 2 + 1) := Fin.castOrderIso (by rw [hsq])
  have hlast : cast (Fin.last (n * n)) = Fin.last (n ^ 2) := by
    apply Fin.ext; simp [cast, hsq]
  have hafter' : ∀ i : Fin (n * n + 1), (cast.toOrderEmbedding.trans p₁) (Fin.last (n * n)) <
      p₂ (cast i) := fun i ↦ by
    change p₁ (cast (Fin.last (n * n))) < p₂ (cast i)
    rw [hlast]; exact hafter (cast i)
  have hcl : w.ContainsPattern (biMonotonePattern n e₁ .id) ∨
      w.ContainsPattern (biMonotonePattern n e₁ .rev) := by
    cases e₁ with
    | id =>
      exact claim_biMonotone_of_second_occ_after (cast.toOrderEmbedding.trans p₁)
        (fun i ↦ p₂ (cast i)) (fun _ _ hij ↦ hp₁ (cast.strictMono hij))
        (fun i ↦ hval (cast i)) hafter'
    | rev =>
      exact claim_biMonotone_of_second_occ_after (cast.toOrderEmbedding.trans p₁)
        (fun i ↦ p₂ (cast i)) (fun _ _ hij ↦ hp₁ (cast.strictMono hij))
        (fun i ↦ hval (cast i)) hafter'
  exact hcl.elim (fun h ↦ ⟨.id, h⟩) (fun h ↦ ⟨.rev, h⟩)

private lemma contains_double_or_biMonotone_of_monotone_occ
    {α : Type*} [LinearOrder α] {w : List α} (e₁ : WordDir) (x r s : ℕ)
    (a' : Fin (x * (r * s) + 1) ↪o Fin w.length) (s' : Fin (x * (r * s) + 1) → Fin w.length)
    (ha' : match e₁ with
      | .id => StrictMono (fun i ↦ w.get (a' i))
      | .rev => StrictAnti (fun i ↦ w.get (a' i)))
    (hlt : ∀ i, a' i < s' i)
    (hval : ∀ i, w.get (s' i) = w.get (a' i)) :
    w.ContainsPattern (doublePattern x e₁) ∨
      w.ContainsPattern (biMonotonePattern r e₁ .id) ∨
      w.ContainsPattern (biMonotonePattern s e₁ .rev) := by
  classical
  have hmul_eq : ∀ u : ℕ, (u + 1) * (r * s) = u * (r * s) + r * s := fun u ↦ by
    rw [Nat.add_mul, Nat.one_mul]
  by_cases hblk : ∃ t : Fin x, ∀ k : Fin (r * s + 1),
      a' ⟨(t.val + 1) * (r * s), Nat.lt_succ_of_le (Nat.mul_le_mul_right _ t.isLt)⟩ <
        s' ⟨t.val * (r * s) + k.val, block_offset_lt t (Nat.le_of_lt_succ k.isLt)⟩
  · right
    rcases hblk with ⟨t, ht⟩
    let blkIdx : Fin (r * s + 1) ↪o Fin (x * (r * s) + 1) :=
      OrderEmbedding.ofStrictMono
        (fun k ↦ ⟨t.val * (r * s) + k.val, block_offset_lt t (Nat.le_of_lt_succ k.isLt)⟩)
        (fun _ _ hij ↦ Nat.add_lt_add_left hij _)
    have hlast : blkIdx (Fin.last (r * s)) =
        ⟨(t.val + 1) * (r * s), Nat.lt_succ_of_le (Nat.mul_le_mul_right _ t.isLt)⟩ :=
      Fin.ext (by change t.val * (r * s) + r * s = (t.val + 1) * (r * s); rw [hmul_eq])
    cases e₁ with
    | id =>
      exact claim_biMonotone_of_second_occ_after (blkIdx.trans a') (fun k ↦ s' (blkIdx k))
        (fun _ _ hij ↦ ha' (blkIdx.strictMono hij)) (fun k ↦ hval (blkIdx k))
        (fun k ↦ by change a' (blkIdx (Fin.last (r * s))) < _; rw [hlast]; exact ht k)
    | rev =>
      exact claim_biMonotone_of_second_occ_after (blkIdx.trans a') (fun k ↦ s' (blkIdx k))
        (fun _ _ hij ↦ ha' (blkIdx.strictMono hij)) (fun k ↦ hval (blkIdx k))
        (fun k ↦ by change a' (blkIdx (Fin.last (r * s))) < _; rw [hlast]; exact ht k)
  · left
    push Not at hblk
    have ha'_inj : Function.Injective (fun i ↦ w.get (a' i)) := by
      cases e₁ with
      | id => exact ha'.injective
      | rev => exact ha'.injective
    have hpick : ∀ t : Fin x, ∃ k : Fin (r * s + 1),
        k.val < r * s ∧
          s' ⟨t.val * (r * s) + k.val, block_offset_lt t (Nat.le_of_lt_succ k.isLt)⟩ <
          a' ⟨(t.val + 1) * (r * s), Nat.lt_succ_of_le (Nat.mul_le_mul_right _ t.isLt)⟩ := by
      intro t
      obtain ⟨k, hk⟩ := hblk t
      have hlt_last : k.val < r * s := by
        by_contra hge
        have hkeq : k.val = r * s := by omega
        have h1 : (⟨t.val * (r * s) + k.val,
              block_offset_lt t (Nat.le_of_lt_succ k.isLt)⟩ : Fin (x * (r * s) + 1)) =
            ⟨(t.val + 1) * (r * s), Nat.lt_succ_of_le (Nat.mul_le_mul_right _ t.isLt)⟩ :=
          Fin.ext (by change t.val * (r * s) + k.val = (t.val + 1) * (r * s); rw [hkeq, hmul_eq])
        exact not_le_of_gt (h1 ▸ hlt _) hk
      have hne : s' ⟨t.val * (r * s) + k.val, block_offset_lt t (Nat.le_of_lt_succ k.isLt)⟩ ≠
          a' ⟨(t.val + 1) * (r * s), Nat.lt_succ_of_le (Nat.mul_le_mul_right _ t.isLt)⟩ := by
        intro heq
        have hget := congrArg w.get heq
        rw [hval] at hget
        have hidx := congrArg Fin.val (ha'_inj hget)
        simp only at hidx
        rw [hmul_eq] at hidx
        omega
      exact ⟨k, hlt_last, lt_of_le_of_ne hk hne⟩
    let pickK : Fin x → Fin (r * s + 1) := fun t ↦ (hpick t).choose
    have hpick_lt : ∀ t : Fin x, (pickK t).val < r * s := fun t ↦ (hpick t).choose_spec.1
    have hpick_pos : ∀ t : Fin x,
        s' ⟨t.val * (r * s) + (pickK t).val, block_offset_lt t (hpick_lt t).le⟩ <
        a' ⟨(t.val + 1) * (r * s), Nat.lt_succ_of_le (Nat.mul_le_mul_right _ t.isLt)⟩ :=
      fun t ↦ (hpick t).choose_spec.2
    let idx : Fin (x + 1) → Fin (x * (r * s) + 1) := fun u ↦
      if hu : u.val < x then
        ⟨u.val * (r * s) + (pickK ⟨u.val, hu⟩).val,
          block_strict_offset_lt hu (hpick_lt ⟨u.val, hu⟩)⟩
      else Fin.last (x * (r * s))
    have hidx_mono : StrictMono idx := by
      intro u₁ u₂ hu
      have hu₁ : u₁.val < x := by omega
      have hk₁ := hpick_lt ⟨u₁.val, hu₁⟩
      have hadd₁ := hmul_eq u₁.val
      by_cases hu₂ : u₂.val < x
      · simp only [idx, hu₁, hu₂, ↓reduceDIte]
        change u₁.val * (r * s) + (pickK ⟨u₁.val, hu₁⟩).val <
            u₂.val * (r * s) + (pickK ⟨u₂.val, hu₂⟩).val
        have h2 : (u₁.val + 1) * (r * s) ≤ u₂.val * (r * s) := Nat.mul_le_mul_right _ hu
        omega
      · simp only [idx, hu₁, hu₂, ↓reduceDIte]
        change u₁.val * (r * s) + (pickK ⟨u₁.val, hu₁⟩).val < x * (r * s)
        have h2 : (u₁.val + 1) * (r * s) ≤ x * (r * s) := Nat.mul_le_mul_right _ hu₁
        omega
    have hadj : ∀ u : Fin x, s' (idx u.castSucc) < a' (idx u.succ) := by
      intro u
      have hu : u.castSucc.val < x := u.isLt
      have hspec := hpick_pos ⟨u.val, hu⟩
      have hidx_cs : idx u.castSucc =
          ⟨u.val * (r * s) + (pickK ⟨u.val, hu⟩).val,
            block_strict_offset_lt hu (hpick_lt ⟨u.val, hu⟩)⟩ := by
        dsimp only [idx]; simp only [hu, ↓reduceDIte]; rfl
      have hle_succ : (⟨(u.val + 1) * (r * s),
            Nat.lt_succ_of_le (Nat.mul_le_mul_right _ u.isLt)⟩ : Fin (x * (r * s) + 1)) ≤
          idx u.succ := by
        by_cases hs : u.succ.val < x
        · simp only [idx, hs, ↓reduceDIte]
          change (u.val + 1) * (r * s) ≤ u.succ.val * (r * s) + (pickK ⟨u.succ.val, hs⟩).val
          simp only [Fin.val_succ]; omega
        · simp only [idx, hs, ↓reduceDIte]
          change (u.val + 1) * (r * s) ≤ x * (r * s)
          exact Nat.mul_le_mul_right _ u.isLt
      rw [hidx_cs]
      exact lt_of_lt_of_le hspec (a'.monotone hle_succ)
    exact containsPattern_doublePattern_of_adj (fun u ↦ w.get (a' (idx u)))
      (fun u ↦ a' (idx u)) (fun u ↦ s' (idx u)) (fun u ↦ hlt (idx u)) hadj
      (fun u ↦ ⟨rfl, hval (idx u)⟩) (by
        cases e₁ with
        | id => exact fun u₁ u₂ hu ↦ ha' (hidx_mono hu)
        | rev => exact fun u₁ u₂ hu ↦ ha' (hidx_mono hu))

/-- **Asymmetric unavoidable repeat patterns upper bound**: every word `w` over a linear order `α`
with at least `k * x₁ * x₂ * y₁ * y₂ * z₁ * z₂ + 1` repeats contains one of the seven
asymmetric patterns of `ContainsAsymmetricRepeatPattern k x₁ x₂ y₁ y₂ z₁ z₂`. -/
theorem containsAsymmetricRepeatPattern_of_repeatCount_ge {α : Type*} [LinearOrder α]
    {k x₁ x₂ y₁ y₂ z₁ z₂ : ℕ} {w : List α}
    (hrep : k * x₁ * x₂ * y₁ * y₂ * z₁ * z₂ + 1 ≤ w.repeatCount) :
    ContainsAsymmetricRepeatPattern k x₁ x₂ y₁ y₂ z₁ z₂ w := by
  classical
  rw [containsAsymmetricRepeatPattern_iff]
  by_cases hconst : ∃ v ∈ w, k + 2 ≤ w.count v
  · exact Or.inl (containsPattern_constPattern_succ_iff.mpr hconst)
  · right
    push Not at hconst
    have hmax : ∀ v ∈ w, w.count v ≤ k + 1 := fun v hv ↦ Nat.lt_succ_iff.mp (hconst v hv)
    let M : ℕ := (x₁ * (y₁ * y₂)) * (x₂ * (z₁ * z₂))
    have hrep' : k * M + 1 ≤ w.repeatCount := by
      have hmul : k * M = k * x₁ * x₂ * y₁ * y₂ * z₁ * z₂ := by dsimp only [M]; ring
      rwa [hmul]
    have hR := card_repeatedValues_ge_of_repeatCount_ge hrep' hmax
    let R : Finset α := w.toFinset.filter fun v ↦ 2 ≤ w.count v
    let occ : { v : α // v ∈ R } → Fin 2 ↪o Fin w.length := fun v ↦
      have hv : 2 ≤ (w.letterPositions v.1).card := by
        rw [card_letterPositions]; exact (Finset.mem_filter.mp v.2).2
      (Fin.castLEOrderEmb hv).trans ((w.letterPositions v.1).orderEmbOfFin rfl)
    have hocc_get : ∀ v r, w.get (occ v r) = v.1 := fun v r ↦
      mem_letterPositions.mp (Finset.orderEmbOfFin_mem (w.letterPositions v.1) rfl _)
    let fPos : { v : α // v ∈ R } → Fin w.length := fun v ↦ occ v 0
    have hfPos_inj : Function.Injective fPos := fun v₁ v₂ h ↦ by
      apply Subtype.ext
      rw [← hocc_get v₁ 0, ← hocc_get v₂ 0]
      exact congrArg w.get h
    let F : Finset (Fin w.length) := Finset.univ.image fPos
    have hF_card : M + 1 ≤ F.card := by
      rw [Finset.card_image_of_injective _ hfPos_inj, Finset.card_univ, Fintype.card_coe]
      exact hR
    let a : Fin (M + 1) ↪o Fin w.length :=
      (Fin.castLEOrderEmb hF_card).trans (F.orderEmbOfFin rfl)
    have ha_mem : ∀ i : Fin (M + 1), w.get (a i) ∈ R := fun i ↦ by
      have hm : a i ∈ F := Finset.orderEmbOfFin_mem F rfl ((Fin.castLEOrderEmb hF_card) i)
      obtain ⟨v, -, hv⟩ := Finset.mem_image.mp hm
      rw [← hv, hocc_get v 0]; exact v.2
    have ha_fPos : ∀ i : Fin (M + 1), fPos ⟨w.get (a i), ha_mem i⟩ = a i := fun i ↦ by
      have hm : a i ∈ F := Finset.orderEmbOfFin_mem F rfl ((Fin.castLEOrderEmb hF_card) i)
      obtain ⟨v, -, hv⟩ := Finset.mem_image.mp hm
      have hveq : (⟨w.get (a i), ha_mem i⟩ : { v : α // v ∈ R }) = v := by
        apply Subtype.ext; dsimp only; rw [← hv, hocc_get v 0]
      rw [hveq, hv]
    let sPos : Fin (M + 1) → Fin w.length := fun i ↦ occ ⟨w.get (a i), ha_mem i⟩ 1
    have hlt_as : ∀ i : Fin (M + 1), a i < sPos i := fun i ↦ by
      conv_lhs => rw [← ha_fPos i]
      exact (occ ⟨w.get (a i), ha_mem i⟩).strictMono (by decide)
    have hval_as : ∀ i : Fin (M + 1), w.get (sPos i) = w.get (a i) := fun i ↦
      hocc_get ⟨w.get (a i), ha_mem i⟩ 1
    have ha_inj : Function.Injective (fun i ↦ w.get (a i)) := fun i j hij ↦ by
      apply a.injective
      rw [← ha_fPos i, ← ha_fPos j]
      have hsub : (⟨w.get (a i), ha_mem i⟩ : { v : α // v ∈ R }) =
          ⟨w.get (a j), ha_mem j⟩ := Subtype.ext hij
      rw [hsub]
    rcases exists_strictMono_or_strictAnti_succ_of_injective_of_le (M + 1).le_refl ha_inj with
        ⟨g, hg⟩ | ⟨h, hh⟩
    · have hbr := contains_double_or_biMonotone_of_monotone_occ .id x₁ y₁ y₂ (g.trans a)
        (fun i ↦ sPos (g i)) hg (fun i ↦ hlt_as (g i)) (fun i ↦ hval_as (g i))
      rcases hbr with hd | hbi₁ | hbi₂
      · exact Or.inl hd
      · exact Or.inr (Or.inr (Or.inl hbi₁))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hbi₂)))
    · have hbr := contains_double_or_biMonotone_of_monotone_occ .rev x₂ z₁ z₂ (h.trans a)
        (fun i ↦ sPos (h i)) hh (fun i ↦ hlt_as (h i)) (fun i ↦ hval_as (h i))
      rcases hbr with hd | hbi₁ | hbi₂
      · exact Or.inr (Or.inl hd)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hbi₁))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hbi₂))))

/-- Exact repeat-count form of `containsAsymmetricRepeatPattern_of_repeatCount_ge`. -/
theorem containsAsymmetricRepeatPattern_of_repeatCount_eq {α : Type*} [LinearOrder α]
    {k x₁ x₂ y₁ y₂ z₁ z₂ : ℕ} {w : List α}
    (hrep : w.repeatCount = k * x₁ * x₂ * y₁ * y₂ * z₁ * z₂ + 1) :
    ContainsAsymmetricRepeatPattern k x₁ x₂ y₁ y₂ z₁ z₂ w :=
  containsAsymmetricRepeatPattern_of_repeatCount_ge hrep.ge

/-- **Unavoidable repeat patterns upper bound**: every word `w` over a linear order `α` with at
least `k * n ^ 6 + 1` repeats contains `0^(k+2)`, `(0011⋯nn)^e`, or
`(012⋯n)^{e₁}(012⋯n)^{e₂}`. -/
theorem containsUnavoidableRepeatPattern_of_repeatCount_ge {α : Type*} [LinearOrder α]
    {k n : ℕ} {w : List α} (hrep : k * n ^ 6 + 1 ≤ w.repeatCount) :
    ContainsUnavoidableRepeatPattern k n w := by
  have hpow : k * n ^ 6 = k * n * n * n * n * n * n := by ring
  rw [hpow] at hrep
  exact (containsAsymmetricRepeatPattern_diag_iff k n w).mp
    (containsAsymmetricRepeatPattern_of_repeatCount_ge hrep)

/-- Exact repeat-count form of `containsUnavoidableRepeatPattern_of_repeatCount_ge`. -/
theorem containsUnavoidableRepeatPattern_of_repeatCount_eq {α : Type*} [LinearOrder α]
    {k n : ℕ} {w : List α} (hrep : w.repeatCount = k * n ^ 6 + 1) :
    ContainsUnavoidableRepeatPattern k n w :=
  containsUnavoidableRepeatPattern_of_repeatCount_ge hrep.ge

end UnavoidablePatterns

end Papers.arxiv_2510_23573

end
