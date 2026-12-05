module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maryam Bajalan, Peter Boyvalenkov, "On
   irredundant orthogonal arrays", arXiv:2506.03688 (v1), https://arxiv.org/abs/2506.03688.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.SingletonBound
public import Mathlib.Tactic.TFAE

import Mathlib.Data.Fintype.EquivFin

/-!
# Orthogonal Arrays and Irredundant Orthogonal Arrays

This module formalizes Definitions 1–2, Lemmas 1–3, and Theorems 1–2 of Maryam Bajalan and
Peter Boyvalenkov, *On irredundant orthogonal arrays* (`arXiv:2506.03688v1`, Section 2), on
canonical product word spaces `ι → α` and `Set.hammingMinDist`.

## Main declarations

* `Papers.«arxiv-2506.03688».IsOA`: orthogonal array `OA(M, n, q, t)` of strength `t` and index
  `lam`.
* `Papers.«arxiv-2506.03688».IsMaximalStrengthOA`: orthogonal array whose strength parameter `t` is
  maximal.
* `Papers.«arxiv-2506.03688».IsIrredundantOA`: irredundant orthogonal array `IrOA(M, n, q, t)`
  whose `(n - t)`-column projections have pairwise distinct rows.
* `Papers.«arxiv-2506.03688».IsOA.of_le`, `Papers.«arxiv-2506.03688».IsIrredundantOA.of_le`:
  downward strength monotonicity for orthogonal arrays and irredundant orthogonal arrays.
* `Papers.«arxiv-2506.03688».IsIrredundantOA.natCard_le_pow_card_sub`,
  `Papers.«arxiv-2506.03688».IsIrredundantOA.two_mul_le_card`: cardinality upper bound
  `M ≤ q ^ (n - t)` and length bound `2 * t ≤ n`.
* `Papers.«arxiv-2506.03688».IsOA.lam_eq_one_iff_hammingMinDist_eq`: equivalence between index
  `lam = 1` and minimum Hamming distance `d = n - t + 1` (Lemma 1).
* `Papers.«arxiv-2506.03688».IsOA.isIrredundantOA_of_lam_eq_one`: every orthogonal array of index
  `lam = 1` with `2 * t ≤ n` is irredundant (Lemma 2).
* `Papers.«arxiv-2506.03688».IsOA.isIrredundantOA_iff_succ_le_hammingMinDist`: irredundancy is
  equivalent to `t + 1 ≤ d` (Lemma 3).
* `Papers.«arxiv-2506.03688».IsOA.tfae_of_card_eq_two_mul`: equivalence of irredundancy,
  `lam = 1`, and `d = t + 1` when `n = 2 * t` (Theorem 1).
* `Papers.«arxiv-2506.03688».IsMaximalStrengthOA.isIrredundantOA_iff_card_eq_two_mul`: an
  orthogonal array `OA(q ^ (n - t), n, q, t)` of maximal strength `t` is irredundant if and only if
  `n = 2 * t` (Theorem 2).
* `Papers.«arxiv-2506.03688».exists_nondegenerate_maximalStrength_irredundantOA`: non-degenerate
  joint-hypothesis witness realized by the length-`2` binary repetition code.

## Source correspondence

* `Irredundant_Orthogonal_Arrays.tex` (`arXiv:2506.03688v1`):
  * `\label{def-oa}`: `Papers.«arxiv-2506.03688».IsOA`.
  * `\label{def-irr-oa}`: `Papers.«arxiv-2506.03688».IsIrredundantOA`.
  * `\label{15}`: `Papers.«arxiv-2506.03688».IsOA.lam_eq_one_iff_hammingMinDist_eq`.
  * `\label{046}`: `Papers.«arxiv-2506.03688».IsOA.isIrredundantOA_of_lam_eq_one`.
  * `\label{1}`: `Papers.«arxiv-2506.03688».IsOA.isIrredundantOA_iff_succ_le_hammingMinDist`.
  * `\label{047}`: `Papers.«arxiv-2506.03688».IsOA.tfae_of_card_eq_two_mul`.
  * `\label{035}`:
    `Papers.«arxiv-2506.03688».IsMaximalStrengthOA.isIrredundantOA_iff_card_eq_two_mul`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_03688

open Finset Function Set

section Definitions

variable {ι α : Type*} [Fintype ι]

/-- A subset `C ⊆ ι → α` is an **orthogonal array** `OA(M, n, q, t)` of strength `t` and index
`lam` if `t ≤ Fintype.card ι` and for every choice of `t` distinct coordinates `f : Fin t ↪ ι` and
every target `t`-tuple `u : Fin t → α`, exactly `lam` codewords of `C` agree with `u` along `f`. -/
def IsOA (C : Set (ι → α)) (t lam : ℕ) : Prop :=
  t ≤ Fintype.card ι ∧
    ∀ (f : Fin t ↪ ι) (u : Fin t → α), Nat.card {c ∈ C | ∀ j, c (f j) = u j} = lam

/-- Definitional expansion of `IsOA`. -/
theorem isOA_def (C : Set (ι → α)) (t lam : ℕ) :
    IsOA C t lam =
      (t ≤ Fintype.card ι ∧
        ∀ (f : Fin t ↪ ι) (u : Fin t → α), Nat.card {c ∈ C | ∀ j, c (f j) = u j} = lam) :=
  rfl

/-- Equivalence characterization of `IsOA`. -/
@[simp, grind =]
theorem isOA_iff {C : Set (ι → α)} {t lam : ℕ} :
    IsOA C t lam ↔
      t ≤ Fintype.card ι ∧
        ∀ (f : Fin t ↪ ι) (u : Fin t → α), Nat.card {c ∈ C | ∀ j, c (f j) = u j} = lam :=
  Iff.rfl

/-- An orthogonal array `OA(M, n, q, t)` of index `lam` has **maximal strength** `t` if no
strictly larger strength `t' > t` makes `C` an orthogonal array. -/
def IsMaximalStrengthOA (C : Set (ι → α)) (t lam : ℕ) : Prop :=
  IsOA C t lam ∧ ∀ t' lam', IsOA C t' lam' → t' ≤ t

/-- Definitional expansion of `IsMaximalStrengthOA`. -/
theorem isMaximalStrengthOA_def (C : Set (ι → α)) (t lam : ℕ) :
    IsMaximalStrengthOA C t lam = (IsOA C t lam ∧ ∀ t' lam', IsOA C t' lam' → t' ≤ t) :=
  rfl

/-- Equivalence characterization of `IsMaximalStrengthOA`. -/
@[simp, grind =]
theorem isMaximalStrengthOA_iff {C : Set (ι → α)} {t lam : ℕ} :
    IsMaximalStrengthOA C t lam ↔ IsOA C t lam ∧ ∀ t' lam', IsOA C t' lam' → t' ≤ t :=
  Iff.rfl

/-- An orthogonal array `OA(M, n, q, t)` is **irredundant**, denoted `IrOA(M, n, q, t)`, if every
`(n - t)`-column projection of `C` has pairwise distinct rows. -/
def IsIrredundantOA (C : Set (ι → α)) (t lam : ℕ) : Prop :=
  IsOA C t lam ∧
    ∀ g : Fin (Fintype.card ι - t) ↪ ι, Function.Injective (fun c : C ↦ fun j ↦ c.1 (g j))

/-- Definitional expansion of `IsIrredundantOA`. -/
theorem isIrredundantOA_def (C : Set (ι → α)) (t lam : ℕ) :
    IsIrredundantOA C t lam =
      (IsOA C t lam ∧
        ∀ g : Fin (Fintype.card ι - t) ↪ ι, Function.Injective (fun c : C ↦ fun j ↦ c.1 (g j))) :=
  rfl

/-- Equivalence characterization of `IsIrredundantOA`. -/
@[simp, grind =]
theorem isIrredundantOA_iff {C : Set (ι → α)} {t lam : ℕ} :
    IsIrredundantOA C t lam ↔
      IsOA C t lam ∧
        ∀ g : Fin (Fintype.card ι - t) ↪ ι, Function.Injective (fun c : C ↦ fun j ↦ c.1 (g j)) :=
  Iff.rfl

/-- Every irredundant orthogonal array is in particular an orthogonal array. -/
theorem IsIrredundantOA.toIsOA {C : Set (ι → α)} {t lam : ℕ} (h : IsIrredundantOA C t lam) :
    IsOA C t lam :=
  h.1

/-- The strength of an orthogonal array never exceeds the block length `Fintype.card ι`. -/
theorem IsOA.le_card {C : Set (ι → α)} {t lam : ℕ} (h : IsOA C t lam) :
    t ≤ Fintype.card ι :=
  h.1

/-- Set-restriction characterization of the irredundancy condition: all `(n - t)`-column
subarrays have pairwise distinct rows if and only if coordinate restriction to every subset
`S : Set ι` of cardinality `Fintype.card ι - t` is injective on `C`. -/
theorem isIrredundantOA_iff_restrict_set {C : Set (ι → α)} {t lam : ℕ} :
    IsIrredundantOA C t lam ↔
      IsOA C t lam ∧
        ∀ S : Set ι, S.ncard = Fintype.card ι - t →
          Function.Injective (fun c : C ↦ fun i : S ↦ c.1 i) := by
  refine and_congr_right fun _ ↦ ⟨fun h S hS ↦ ?_, fun h g ↦ ?_⟩
  · have _ := Fintype.ofFinite S
    have hcard : Fintype.card S = Fintype.card ι - t := by
      rw [Set.fintypeCard_eq_ncard, hS]
    let e : Fin (Fintype.card ι - t) ≃ S := (Fintype.equivFinOfCardEq hcard).symm
    let g : Fin (Fintype.card ι - t) ↪ ι := e.toEmbedding.trans (Function.Embedding.subtype _)
    intro c₁ c₂ hEq
    exact h g (funext fun j ↦ congrFun hEq (e j))
  · let S : Set ι := Set.range g
    have hS : S.ncard = Fintype.card ι - t := by
      rw [Set.ncard_range_of_injective g.injective, Nat.card_eq_fintype_card, Fintype.card_fin]
    intro c₁ c₂ hEq
    refine h S hS (funext fun i ↦ ?_)
    obtain ⟨j, hj⟩ := i.2
    simpa [← hj] using congrFun hEq j

end Definitions

section BasicProperties

variable {ι α : Type*} [Fintype ι] [Fintype α]

/-- Total cardinality formula `M = lam * q ^ t` for an orthogonal array `OA(M, n, q, t)`. -/
theorem IsOA.natCard_eq {C : Set (ι → α)} {t lam : ℕ} (h : IsOA C t lam) :
    Nat.card C = lam * Fintype.card α ^ t := by
  classical
  let f : Fin t ↪ ι := (Fin.castLEEmb h.1).trans (Fintype.equivFin ι).symm.toEmbedding
  let proj : (ι → α) → (Fin t → α) := fun c j ↦ c (f j)
  have hpart := Finset.card_eq_sum_card_fiberwise
    (f := proj) (s := C.toFinset) (t := (Finset.univ : Finset (Fin t → α)))
    (fun _ _ ↦ Finset.mem_univ _)
  have hfiber : ∀ u ∈ (Finset.univ : Finset (Fin t → α)),
      (C.toFinset.filter fun c ↦ proj c = u).card = lam := by
    intro u _
    have hset : (C.toFinset.filter fun c ↦ proj c = u) =
        {c ∈ C | ∀ j, c (f j) = u j}.toFinset := by
      ext c
      simp [proj, funext_iff]
    rw [hset, ← Set.ncard_eq_toFinset_card', ← Nat.card_coe_set_eq]
    exact h.2 f u
  have hC_card : Nat.card C = C.toFinset.card := by
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card']
  rw [hC_card, hpart, Finset.sum_congr rfl hfiber, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, smul_eq_mul, mul_comm]

/-- Any orthogonal array with positive index `1 ≤ lam` over a nonempty alphabet is nonempty. -/
theorem IsOA.nonempty {C : Set (ι → α)} {t lam : ℕ}
    (h : IsOA C t lam) (hq : 1 ≤ Fintype.card α) (hlam : 1 ≤ lam) : C.Nonempty := by
  rw [← Set.ncard_pos (Set.toFinite C), ← Nat.card_coe_set_eq, h.natCard_eq]
  exact Nat.mul_pos hlam (pow_pos (by omega) _)

/-- Any orthogonal array with `2 ≤ Fintype.card α`, `1 ≤ lam`, and either `1 ≤ t` or `2 ≤ lam`
contains at least two distinct codewords. -/
theorem IsOA.nontrivial {C : Set (ι → α)} {t lam : ℕ}
    (h : IsOA C t lam) (hq : 2 ≤ Fintype.card α) (hlam : 1 ≤ lam)
    (htlam : 1 ≤ t ∨ 2 ≤ lam) : C.Nontrivial := by
  classical
  have hcard : 1 < C.toFinset.card := by
    rw [← Set.ncard_eq_toFinset_card', ← Nat.card_coe_set_eq, h.natCard_eq]
    rcases htlam with ht | hlam2
    · have hpow : 2 ≤ Fintype.card α ^ t := le_trans hq (Nat.le_self_pow (by omega) _)
      nlinarith
    · have hpow : 1 ≤ Fintype.card α ^ t := Nat.one_le_pow t (Fintype.card α) (by omega)
      nlinarith
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hcard
  exact ⟨x, Set.mem_toFinset.mp hx, y, Set.mem_toFinset.mp hy, hxy⟩

/-- Downward strength monotonicity: any `OA(M, n, q, t)` of index `lam` is also an
`OA(M, n, q, t₁)` of index `lam * q ^ (t - t₁)` for every `t₁ ≤ t`. -/
theorem IsOA.of_le {C : Set (ι → α)} {t t₁ lam : ℕ} (h : IsOA C t lam) (ht₁ : t₁ ≤ t) :
    IsOA C t₁ (lam * Fintype.card α ^ (t - t₁)) := by
  classical
  refine ⟨ht₁.trans h.1, fun f₁ u₁ ↦ ?_⟩
  let S₁ : Finset ι := Finset.univ.image f₁
  have hS₁ : S₁.card = t₁ := by
    rw [Finset.card_image_of_injective _ f₁.injective, Finset.card_univ, Fintype.card_fin]
  have hrem_le : t - t₁ ≤ (Finset.univ \ S₁).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hS₁]
    have := h.1
    omega
  obtain ⟨S₂, hS₂_sub, hS₂_card⟩ := Finset.exists_subset_card_eq hrem_le
  have hS₂_fcard : Fintype.card S₂ = t - t₁ := by
    rw [Fintype.card_coe]
    exact hS₂_card
  let e₂ : Fin (t - t₁) ≃ S₂ := (Fintype.equivFinOfCardEq hS₂_fcard).symm
  let f₂ : Fin (t - t₁) ↪ ι := e₂.toEmbedding.trans (Function.Embedding.subtype _)
  have hdisj : ∀ (j₁ : Fin t₁) (j₂ : Fin (t - t₁)), f₁ j₁ ≠ f₂ j₂ := by
    intro j₁ j₂ heq
    have hm₁ : f₁ j₁ ∈ S₁ := Finset.mem_image_of_mem _ (Finset.mem_univ j₁)
    have hm₂ : f₂ j₂ ∈ Finset.univ \ S₁ := hS₂_sub (e₂ j₂).2
    rw [heq] at hm₁
    exact (Finset.mem_sdiff.mp hm₂).2 hm₁
  let eIdx : Fin t₁ ⊕ Fin (t - t₁) ≃ Fin t :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le ht₁))
  let fSum : Fin t₁ ⊕ Fin (t - t₁) ↪ ι :=
    ⟨Sum.elim f₁ f₂, by
      intro a b hab
      rcases a with j₁ | j₂ <;> rcases b with k₁ | k₂
      · exact congrArg Sum.inl (f₁.injective hab)
      · exact False.elim (hdisj j₁ k₂ hab)
      · exact False.elim (hdisj k₁ j₂ hab.symm)
      · exact congrArg Sum.inr (f₂.injective hab)⟩
  let f : Fin t ↪ ι := eIdx.symm.toEmbedding.trans fSum
  let F₁ : Finset (ι → α) := C.toFinset.filter fun c ↦ ∀ j, c (f₁ j) = u₁ j
  let proj₂ : (ι → α) → (Fin (t - t₁) → α) := fun c k ↦ c (f₂ k)
  have hpart := Finset.card_eq_sum_card_fiberwise
    (f := proj₂) (s := F₁) (t := (Finset.univ : Finset (Fin (t - t₁) → α)))
    (fun _ _ ↦ Finset.mem_univ _)
  have hfiber : ∀ u₂ ∈ (Finset.univ : Finset (Fin (t - t₁) → α)),
      (F₁.filter fun c ↦ proj₂ c = u₂).card = lam := by
    intro u₂ _
    let u : Fin t → α := Sum.elim u₁ u₂ ∘ eIdx.symm
    have hset : (F₁.filter fun c ↦ proj₂ c = u₂) =
        {c ∈ C | ∀ j, c (f j) = u j}.toFinset := by
      ext c
      simp only [F₁, proj₂, Finset.mem_filter, Set.mem_toFinset, Set.mem_ofPred_eq, funext_iff]
      refine ⟨fun ⟨⟨hcC, hc₁⟩, hc₂⟩ ↦ ⟨hcC, fun j ↦ ?_⟩, fun ⟨hcC, hc⟩ ↦ ?_⟩
      · simp only [f, u, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Function.comp_apply]
        cases eIdx.symm j with
        | inl j₁ => exact hc₁ j₁
        | inr j₂ => exact hc₂ j₂
      · refine ⟨⟨hcC, fun j₁ ↦ ?_⟩, fun j₂ ↦ ?_⟩
        · have h1 := hc (eIdx (Sum.inl j₁))
          simp only [f, u, fSum, Function.Embedding.trans_apply, Equiv.symm_apply_apply,
            Function.comp_apply, Function.Embedding.coeFn_mk, Sum.elim_inl] at h1
          exact h1
        · have h2 := hc (eIdx (Sum.inr j₂))
          simp only [f, u, fSum, Function.Embedding.trans_apply, Equiv.symm_apply_apply,
            Function.comp_apply, Function.Embedding.coeFn_mk, Sum.elim_inr] at h2
          exact h2
    rw [hset, ← Set.ncard_eq_toFinset_card', ← Nat.card_coe_set_eq]
    exact h.2 f u
  have hF₁_card : Nat.card {c ∈ C | ∀ j, c (f₁ j) = u₁ j} = F₁.card := by
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card']
    congr 1
    ext c
    simp [F₁]
  rw [hF₁_card, hpart, Finset.sum_congr rfl hfiber, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, smul_eq_mul, mul_comm]

/-- Downward strength preservation for irredundant orthogonal arrays: an `IrOA(M, n, q, t)`
remains irredundant for every strength `t₁ ≤ t`. -/
theorem IsIrredundantOA.of_le {C : Set (ι → α)} {t t₁ lam : ℕ}
    (h : IsIrredundantOA C t lam) (ht₁ : t₁ ≤ t) :
    IsIrredundantOA C t₁ (lam * Fintype.card α ^ (t - t₁)) := by
  refine ⟨h.1.of_le ht₁, fun g₁ c₁ c₂ hEq ↦ ?_⟩
  have hsub : Fintype.card ι - t ≤ Fintype.card ι - t₁ := Nat.sub_le_sub_left ht₁ _
  let g : Fin (Fintype.card ι - t) ↪ ι := (Fin.castLEEmb hsub).trans g₁
  exact h.2 g (funext fun j ↦ congrFun hEq (Fin.castLE hsub j))

/-- Cardinality upper bound `M ≤ q ^ (n - t)` for any `IrOA(M, n, q, t)`. -/
theorem IsIrredundantOA.natCard_le_pow_card_sub {C : Set (ι → α)} {t lam : ℕ}
    (h : IsIrredundantOA C t lam) :
    Nat.card C ≤ Fintype.card α ^ (Fintype.card ι - t) := by
  let g : Fin (Fintype.card ι - t) ↪ ι :=
    (Fin.castLEEmb (Nat.sub_le _ _)).trans (Fintype.equivFin ι).symm.toEmbedding
  calc
    Nat.card C ≤ Nat.card (Fin (Fintype.card ι - t) → α) :=
      Nat.card_le_card_of_injective _ (h.2 g)
    _ = Fintype.card α ^ (Fintype.card ι - t) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]

/-- Parameter constraint `2 * t ≤ n` for any irredundant orthogonal array `IrOA(M, n, q, t)` with
alphabet size `2 ≤ q` and positive index `1 ≤ lam`. -/
theorem IsIrredundantOA.two_mul_le_card {C : Set (ι → α)} {t lam : ℕ}
    (h : IsIrredundantOA C t lam) (hq : 2 ≤ Fintype.card α) (hlam : 1 ≤ lam) :
    2 * t ≤ Fintype.card ι := by
  have hle : Fintype.card α ^ t ≤ Fintype.card α ^ (Fintype.card ι - t) := by
    calc
      Fintype.card α ^ t ≤ lam * Fintype.card α ^ t := Nat.le_mul_of_pos_left _ hlam
      _ = Nat.card C := h.1.natCard_eq.symm
      _ ≤ Fintype.card α ^ (Fintype.card ι - t) := h.natCard_le_pow_card_sub
  have hexp : t ≤ Fintype.card ι - t :=
    (Nat.pow_le_pow_iff_right (by omega : 1 < Fintype.card α)).mp hle
  have := h.1.le_card
  omega

end BasicProperties

section Characterizations

variable {ι α : Type*} [Fintype ι]

/-- **Lemma 1 (`\label{15}`)**: An orthogonal array `OA(M, n, q, t)` containing at least two
distinct codewords has index `lam = 1` if and only if its minimum Hamming distance is
`d = n - t + 1`. -/
theorem IsOA.lam_eq_one_iff_hammingMinDist_eq [Finite α] [DecidableEq α]
    {C : Set (ι → α)} {t lam : ℕ} (h : IsOA C t lam) (hC : C.Nontrivial) :
    lam = 1 ↔ Set.hammingMinDist C = Fintype.card ι - t + 1 := by
  classical
  have _ := Fintype.ofFinite α
  have hq : 2 ≤ Fintype.card α := by
    obtain ⟨x, _, y, _, hxy⟩ := hC
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
    exact Fintype.one_lt_card_iff.mpr ⟨x i, y i, hi⟩
  have hne_alpha : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  constructor
  · intro hlam
    have hcard : Nat.card C = Fintype.card α ^ t := by rw [h.natCard_eq, hlam, one_mul]
    have hsing := Set.natCard_le_pow_card_sub_hammingMinDist_add_one hC
    rw [hcard] at hsing
    have hle1 : t ≤ Fintype.card ι - Set.hammingMinDist C + 1 :=
      (Nat.pow_le_pow_iff_right (by omega : 1 < Fintype.card α)).mp hsing
    have hd_le_card : Set.hammingMinDist C ≤ Fintype.card ι := Set.hammingMinDist_le_card
    have hd_upper : Set.hammingMinDist C ≤ Fintype.card ι - t + 1 := by omega
    have hd_lower : Fintype.card ι - t + 1 ≤ Set.hammingMinDist C := by
      by_contra hlt
      push Not at hlt
      obtain ⟨x, hx, y, hy, hxy, hdist⟩ := Set.exists_hammingDist_eq_hammingMinDist hC
      let E : Finset ι := Finset.univ.filter fun i ↦ x i = y i
      have hE_card : t ≤ E.card := by
        have hcomp := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset ι)) (fun i ↦ x i = y i)
        rw [Finset.card_univ] at hcomp
        have hhd : (Finset.univ.filter fun i ↦ ¬ x i = y i).card = hammingDist x y := rfl
        have ht_le_n : t ≤ Fintype.card ι := h.1
        change E.card + (Finset.univ.filter fun i ↦ ¬ x i = y i).card = Fintype.card ι at hcomp
        rw [hhd, hdist] at hcomp
        omega
      obtain ⟨S, hSE, hScard⟩ := Finset.exists_subset_card_eq hE_card
      have hS_fcard : Fintype.card S = t := by
        rw [Fintype.card_coe]
        exact hScard
      let f : Fin t ↪ ι :=
        (Fintype.equivFinOfCardEq hS_fcard).symm.toEmbedding.trans (Function.Embedding.subtype _)
      let u : Fin t → α := fun j ↦ x (f j)
      have hx_mem : x ∈ {c ∈ C | ∀ j, c (f j) = u j} := ⟨hx, fun _ ↦ rfl⟩
      have hy_mem : y ∈ {c ∈ C | ∀ j, c (f j) = u j} := by
        refine ⟨hy, fun j ↦ ?_⟩
        have hfj : f j ∈ E := hSE ((Fintype.equivFinOfCardEq hS_fcard).symm j).2
        exact (Finset.mem_filter.mp hfj).2.symm
      have hgt : 1 < Nat.card {c ∈ C | ∀ j, c (f j) = u j} := by
        rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card']
        refine Finset.one_lt_card.mpr ⟨x, ?_, y, ?_, hxy⟩
        · exact Set.mem_toFinset.mpr hx_mem
        · exact Set.mem_toFinset.mpr hy_mem
      rw [h.2 f u] at hgt
      omega
    omega
  · intro hd
    have hd_eq : Set.hammingMinDist C = Fintype.card ι - t + 1 := hd
    let f : Fin t ↪ ι := (Fin.castLEEmb h.1).trans (Fintype.equivFin ι).symm.toEmbedding
    let u : Fin t → α := fun _ ↦ Classical.arbitrary α
    have hsub : Subsingleton {c ∈ C | ∀ j, c (f j) = u j} := by
      refine ⟨fun a b ↦ ?_⟩
      let S : Set ι := Set.range f
      have hSc : Sᶜ.ncard < Set.hammingMinDist C := by
        have hsum := Set.ncard_add_ncard_compl S
        have hS : S.ncard = t := by
          rw [Set.ncard_range_of_injective f.injective, Nat.card_eq_fintype_card, Fintype.card_fin]
        rw [Nat.card_eq_fintype_card, hS] at hsum
        have ht_le_n : t ≤ Fintype.card ι := h.1
        omega
      have hinj := Set.injective_restrict_of_ncard_compl_lt_hammingMinDist (C := C) hSc
      have hEq : (⟨a.1, a.2.1⟩ : C) = ⟨b.1, b.2.1⟩ := by
        refine hinj (funext fun i ↦ ?_)
        obtain ⟨j, hj⟩ := i.2
        have hval : a.1 i.1 = b.1 i.1 := by
          rw [← hj]
          exact (a.2.2 j).trans (b.2.2 j).symm
        exact hval
      exact Subtype.ext (congrArg (Subtype.val : C → ι → α) hEq)
    have hle1 : Nat.card {c ∈ C | ∀ j, c (f j) = u j} ≤ 1 := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_le_one_iff_subsingleton.mpr hsub
    rw [h.2 f u] at hle1
    have hpos : 0 < lam := by
      have hC_pos : 0 < Nat.card C := by
        rw [Nat.card_coe_set_eq, Set.ncard_pos (Set.toFinite C)]
        exact hC.nonempty
      rw [h.natCard_eq] at hC_pos
      exact Nat.pos_of_mul_pos_right hC_pos
    omega

/-- **Lemma 3 (`\label{1}`)**: An orthogonal array `OA(M, n, q, t)` containing at least two
distinct codewords is irredundant if and only if its minimum Hamming distance satisfies
`d ≥ t + 1`. -/
theorem IsOA.isIrredundantOA_iff_succ_le_hammingMinDist [DecidableEq α]
    {C : Set (ι → α)} {t lam : ℕ} (h : IsOA C t lam) (hC : C.Nontrivial) :
    IsIrredundantOA C t lam ↔ t + 1 ≤ Set.hammingMinDist C := by
  classical
  rw [isIrredundantOA_iff_restrict_set]
  refine ⟨fun ⟨_, hrest⟩ ↦ ?_, fun hd ↦ ⟨h, fun S hS ↦ ?_⟩⟩
  · by_contra hlt
    push Not at hlt
    obtain ⟨x, hx, y, hy, hxy, hdist⟩ := Set.exists_hammingDist_eq_hammingMinDist hC
    let E : Finset ι := Finset.univ.filter fun i ↦ x i = y i
    have hE_card : Fintype.card ι - t ≤ E.card := by
      have hcomp := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset ι)) (fun i ↦ x i = y i)
      rw [Finset.card_univ] at hcomp
      have hhd : (Finset.univ.filter fun i ↦ ¬ x i = y i).card = hammingDist x y := rfl
      have ht_le_n : t ≤ Fintype.card ι := h.1
      change E.card + (Finset.univ.filter fun i ↦ ¬ x i = y i).card = Fintype.card ι at hcomp
      rw [hhd, hdist] at hcomp
      omega
    obtain ⟨S, hSE, hScard⟩ := Finset.exists_subset_card_eq hE_card
    have hS : (S : Set ι).ncard = Fintype.card ι - t := by
      rwa [Set.ncard_coe_finset]
    have hEq : (⟨x, hx⟩ : C) = ⟨y, hy⟩ := by
      refine hrest (S : Set ι) hS (funext fun i ↦ ?_)
      have hi : i.1 ∈ E := hSE (Finset.mem_coe.mp i.2)
      exact (Finset.mem_filter.mp hi).2
    exact hxy (congrArg (Subtype.val : C → ι → α) hEq)
  · have hSc : Sᶜ.ncard < Set.hammingMinDist C := by
      have hsum := Set.ncard_add_ncard_compl S
      rw [Nat.card_eq_fintype_card, hS] at hsum
      have := h.1
      omega
    exact Set.injective_restrict_of_ncard_compl_lt_hammingMinDist hSc

/-- **Lemma 2 (`\label{046}`)**: Every orthogonal array `OA(M, n, q, t)` of index `lam = 1`
satisfying the length condition `2 * t ≤ n` is irredundant. -/
theorem IsOA.isIrredundantOA_of_lam_eq_one [Finite α]
    {C : Set (ι → α)} {t lam : ℕ} (h : IsOA C t lam) (hlam : lam = 1)
    (hnt : 2 * t ≤ Fintype.card ι) :
    IsIrredundantOA C t lam := by
  classical
  rcases C.subsingleton_or_nontrivial with hsub | hntC
  · refine ⟨h, fun g c₁ c₂ _ ↦ Subtype.ext (hsub c₁.2 c₂.2)⟩
  · have hd := (h.lam_eq_one_iff_hammingMinDist_eq hntC).mp hlam
    exact (h.isIrredundantOA_iff_succ_le_hammingMinDist hntC).mpr (by omega)

/-- **Theorem 1 (`\label{047}`)**: When `n = 2 * t`, for any orthogonal array `OA(M, n, q, t)`
with at least two distinct codewords, the following are equivalent:
(1) `C` is irredundant;
(2) the index of `C` is `lam = 1`;
(3) the minimum distance of `C` is `d = t + 1` (`= n - t + 1`). -/
theorem IsOA.tfae_of_card_eq_two_mul [Finite α] [DecidableEq α]
    {C : Set (ι → α)} {t lam : ℕ} (h : IsOA C t lam) (hC : C.Nontrivial)
    (hnt : Fintype.card ι = 2 * t) :
    [ IsIrredundantOA C t lam,
      lam = 1,
      Set.hammingMinDist C = t + 1 ].TFAE := by
  have _ := Fintype.ofFinite α
  have h13 : IsIrredundantOA C t lam ↔ Set.hammingMinDist C = t + 1 := by
    rw [h.isIrredundantOA_iff_succ_le_hammingMinDist hC]
    have hd_le : Set.hammingMinDist C ≤ Fintype.card ι := Set.hammingMinDist_le_card
    constructor
    · intro hge
      by_contra hne
      have hgt : t + 2 ≤ Set.hammingMinDist C := by omega
      have hq : 2 ≤ Fintype.card α := by
        obtain ⟨x, _, y, _, hxy⟩ := hC
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
        exact Fintype.one_lt_card_iff.mpr ⟨x i, y i, hi⟩
      have hpos : 1 ≤ lam := by
        have hC_pos : 0 < Nat.card C := by
          rw [Nat.card_coe_set_eq, Set.ncard_pos (Set.toFinite C)]
          exact hC.nonempty
        rw [h.natCard_eq] at hC_pos
        exact Nat.pos_of_mul_pos_right hC_pos
      have hsing := Set.natCard_le_pow_card_sub_hammingMinDist_add_one hC
      rw [h.natCard_eq] at hsing
      have hpow :
          Fintype.card α ^ t ≤ Fintype.card α ^ (Fintype.card ι - Set.hammingMinDist C + 1) :=
        (Nat.le_mul_of_pos_left _ hpos).trans hsing
      have hexp : t ≤ Fintype.card ι - Set.hammingMinDist C + 1 :=
        (Nat.pow_le_pow_iff_right (by omega : 1 < Fintype.card α)).mp hpow
      omega
    · intro heq
      omega
  have h23 : lam = 1 ↔ Set.hammingMinDist C = t + 1 := by
    rw [h.lam_eq_one_iff_hammingMinDist_eq hC, hnt]
    have : 2 * t - t + 1 = t + 1 := by omega
    rw [this]
  tfae_have 1 ↔ 3 := h13
  tfae_have 2 ↔ 3 := h23
  tfae_finish

/-- Helper for Theorem 2: if an irredundant `IrOA(q ^ (n - t), n, q, t)` attains the maximum
cardinality `M = q ^ (n - t)`, then every `(n - t)`-tuple occurs once, so `C` is also an
orthogonal array of strength `n - t` and index `1`. -/
theorem IsIrredundantOA.isOA_card_sub_one [Fintype α]
    {C : Set (ι → α)} {t lam : ℕ} (h : IsIrredundantOA C t lam)
    (hM : Nat.card C = Fintype.card α ^ (Fintype.card ι - t)) :
    IsOA C (Fintype.card ι - t) 1 := by
  classical
  refine ⟨Nat.sub_le _ _, fun g u ↦ ?_⟩
  let f : C → (Fin (Fintype.card ι - t) → α) := fun c j ↦ c.1 (g j)
  have hinj : Function.Injective f := h.2 g
  have hcard_eq : Fintype.card C = Fintype.card (Fin (Fintype.card ι - t) → α) := by
    rw [← Nat.card_eq_fintype_card, hM, Fintype.card_fun, Fintype.card_fin]
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard_eq⟩
  obtain ⟨c₀, hc₀⟩ := hbij.2 u
  rw [Nat.card_coe_set_eq, Set.ncard_eq_one.mpr ⟨c₀.1, ?_⟩]
  ext c
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun ⟨hcC, hc⟩ ↦ ?_, fun hEq ↦ hEq ▸ ⟨c₀.2, fun j ↦ congrFun hc₀ j⟩⟩
  have hfeq : f ⟨c, hcC⟩ = f c₀ := funext fun j ↦ (hc j).trans (congrFun hc₀ j).symm
  exact congrArg (Subtype.val : C → ι → α) (hinj hfeq)

/-- **Theorem 2 (`\label{035}`)**: Under the standing maximal-strength assumption (`t` is the
maximal strength of `C`, `2 ≤ q`, `1 ≤ t`), an orthogonal array `OA(q ^ (n - t), n, q, t)` is
irredundant if and only if `n = 2 * t` (in which case also `lam = 1` and `d = t + 1`). -/
theorem IsMaximalStrengthOA.isIrredundantOA_iff_card_eq_two_mul [Fintype α]
    {C : Set (ι → α)} {t lam : ℕ} (h : IsMaximalStrengthOA C t lam)
    (hq : 2 ≤ Fintype.card α) (ht : 1 ≤ t)
    (hM : Nat.card C = Fintype.card α ^ (Fintype.card ι - t)) :
    IsIrredundantOA C t lam ↔ Fintype.card ι = 2 * t := by
  classical
  have _ : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have hC : C.Nontrivial := by
    have hcard : 1 < C.toFinset.card := by
      rw [← Set.ncard_eq_toFinset_card', ← Nat.card_coe_set_eq, hM]
      rcases Nat.eq_zero_or_pos (Fintype.card ι - t) with h0 | hpos
      · have hle_t : Fintype.card ι ≤ t := by omega
        have hEq_t : Fintype.card ι = t := le_antisymm hle_t h.1.le_card
        exfalso
        have hcard1 := h.1.natCard_eq
        rw [hM, h0, pow_zero] at hcard1
        have hpow : 2 ≤ Fintype.card α ^ t := le_trans hq (Nat.le_self_pow (by omega) _)
        rcases Nat.eq_zero_or_pos lam with rfl | hlam_pos
        · simp at hcard1
        · nlinarith
      · exact lt_of_lt_of_le (by omega) (le_trans hq (Nat.le_self_pow (by omega) _))
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hcard
    exact ⟨x, Set.mem_toFinset.mp hx, y, Set.mem_toFinset.mp hy, hxy⟩
  constructor
  · intro hirr
    have hoa' : IsOA C (Fintype.card ι - t) 1 := hirr.isOA_card_sub_one hM
    have hle1 : Fintype.card ι - t ≤ t := h.2 _ _ hoa'
    have hpos_lam : 1 ≤ lam := by
      have hcard1 := h.1.natCard_eq
      rw [hM] at hcard1
      have hpos_pow : 0 < Fintype.card α ^ (Fintype.card ι - t) := pow_pos (by omega) _
      exact Nat.pos_of_mul_pos_right (hcard1 ▸ hpos_pow)
    have hle2 : 2 * t ≤ Fintype.card ι := hirr.two_mul_le_card hq hpos_lam
    omega
  · intro hnt
    have hlam : lam = 1 := by
      have hcard1 := h.1.natCard_eq
      rw [hM, hnt, show 2 * t - t = t by omega] at hcard1
      have hpos_pow : 0 < Fintype.card α ^ t := pow_pos (by omega) _
      exact Nat.eq_of_mul_eq_mul_right hpos_pow (hcard1.symm.trans (one_mul _).symm)
    exact ((h.1.tfae_of_card_eq_two_mul hC hnt).out 1 2).mpr hlam

/-- Corollary part of Theorem 2 (`\label{035}`): when `n = 2 * t` and `M = q ^ (n - t)` (`2 ≤ q`,
`1 ≤ t`), `lam = 1` and `Set.hammingMinDist C = t + 1`. -/
theorem IsOA.lam_and_hammingMinDist_of_card_eq_two_mul [Fintype α] [DecidableEq α]
    {C : Set (ι → α)} {t lam : ℕ} (h : IsOA C t lam)
    (hq : 2 ≤ Fintype.card α) (ht : 1 ≤ t)
    (hnt : Fintype.card ι = 2 * t) (hM : Nat.card C = Fintype.card α ^ (Fintype.card ι - t)) :
    lam = 1 ∧ Set.hammingMinDist C = t + 1 := by
  have hlam : lam = 1 := by
    have hcard1 := h.natCard_eq
    rw [hM, hnt, show 2 * t - t = t by omega] at hcard1
    have hpos_pow : 0 < Fintype.card α ^ t := pow_pos (by omega) _
    exact Nat.eq_of_mul_eq_mul_right hpos_pow (hcard1.symm.trans (one_mul _).symm)
  have hC : C.Nontrivial := h.nontrivial hq (by omega) (Or.inl ht)
  have hd : Set.hammingMinDist C = Fintype.card ι - t + 1 :=
    (h.lam_eq_one_iff_hammingMinDist_eq hC).mp hlam
  exact ⟨hlam, by omega⟩

/-- Non-degenerate joint-hypothesis witness: the length-`2` binary repetition code
`{fun _ ↦ false, fun _ ↦ true} ⊆ (Fin 2 → Bool)` is a nontrivial irredundant orthogonal array of
maximal strength `t = 1`, index `lam = 1`, cardinality `2 = 2 ^ (2 - 1)`, and minimum Hamming
distance `2`. -/
theorem exists_nondegenerate_maximalStrength_irredundantOA :
    ∃ (C : Set (Fin 2 → Bool)),
      C.Nontrivial ∧
        IsMaximalStrengthOA C 1 1 ∧
        IsIrredundantOA C 1 1 ∧
        Nat.card C = Fintype.card Bool ^ (Fintype.card (Fin 2) - 1) ∧
        Set.hammingMinDist C = 2 := by
  let C : Set (Fin 2 → Bool) := {fun _ ↦ false, fun _ ↦ true}
  have hC : C.Nontrivial :=
    ⟨fun _ ↦ false, Or.inl rfl, fun _ ↦ true, Or.inr rfl, fun h ↦ by simpa using congrFun h 0⟩
  have hOA : IsOA C 1 1 := by
    refine ⟨by simp, fun f u ↦ ?_⟩
    have hset : {c ∈ C | ∀ j, c (f j) = u j} = {fun _ ↦ u 0} := by
      ext c
      simp only [C, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨rfl | rfl, hc⟩
        · have hu := hc 0
          ext i
          exact hu
        · have hu := hc 0
          ext i
          exact hu
      · rintro rfl
        refine ⟨by cases u 0 <;> simp, fun j ↦ ?_⟩
        rw [Fin.eq_zero j]
    rw [hset, Nat.card_coe_set_eq, Set.ncard_singleton]
  have hM : Nat.card C = Fintype.card Bool ^ (Fintype.card (Fin 2) - 1) := by
    rw [hOA.natCard_eq]
    simp
  have hMax : IsMaximalStrengthOA C 1 1 := by
    refine ⟨hOA, fun t' lam' ht' ↦ ?_⟩
    have hcard1 := hOA.natCard_eq
    have hcard2 := ht'.natCard_eq
    have hle2 : t' ≤ 2 := by simpa using ht'.le_card
    by_contra hgt
    have ht'2 : t' = 2 := by omega
    rw [ht'2] at hcard2
    simp at hcard1 hcard2
    omega
  have hIrr : IsIrredundantOA C 1 1 := hOA.isIrredundantOA_of_lam_eq_one rfl (by simp)
  have hd : Set.hammingMinDist C = 2 := by
    have h1 := (hOA.lam_eq_one_iff_hammingMinDist_eq hC).mp rfl
    simpa using h1
  exact ⟨C, hC, hMax, hIrr, hM, hd⟩

end Characterizations

end Papers.arxiv_2506_03688
