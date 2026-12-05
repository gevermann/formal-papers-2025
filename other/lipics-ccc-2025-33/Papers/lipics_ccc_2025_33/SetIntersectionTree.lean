module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mi-Ying (Miryam) Huang, Xinyu Mao, Shuo
   Wang, Guangxu Yang, and Jiapeng Zhang, "A Min-Entropy Approach to Multi-Party Communication
   Lower Bounds", lipics-ccc-2025-33, DOI: https://doi.org/10.4230/LIPIcs.CCC.2025.33.
   Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2025_33.Defs
public import Papers.lipics_ccc_2025_33.Prelims

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algorithm 1 Decomposition Tree and Lemmas 17–18 (`lipics-ccc-2025-33`, §3.1–§3.2)

- **Algorithm 1** (`dsSetInterTree`): recursive density-restoring decomposition of an `NIHProtocol`
  on vector inputs into structured rectangles (`§3.1`), with partition, disjointness, constancy,
  and potential invariants.
- **Lemma 17** (`lemma_17_bad_rect_prob_le`): under `SetInterParams` and small protocol depth,
  the probability mass of bad leaf rectangles is at most `0.05` (`§3.2`).
- **Lemma 18** (`lemma_18_good_rect_acc_le`): on any good structured rectangle, every fixed output
  `a : Fin N` succeeds on at most `0.05` of the rectangle (`§3.2`).
-/

public section

namespace Papers.lipics_ccc_2025_33

open Finset PaperLib.CommunicationComplexity
open scoped BigOperators

/-! ### 1. Parameters and `SetInterParams` Consequences -/

/-- Blockwise density threshold `γ = 1 - 1 / (10 k ln N)` for Set Intersection (`§2`). -/
noncomputable def dsGamma (k N : ℕ) : ℝ := 1 - 1 / (10 * (k : ℝ) * Real.log N)

lemma dsGamma_lt_one {k N : ℕ} (hk : 1 ≤ k) (hN : 2 ≤ N) : dsGamma k N < 1 := by
  have hlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  dsimp only [dsGamma]
  have : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  linarith [show (0 : ℝ) < 1 / (10 * (k : ℝ) * Real.log N) by positivity]

lemma setInterParams_k_pos {k N : ℕ} {α : Fin k → ℝ} (hp : SetInterParams k N α) : 0 < k :=
  lt_of_lt_of_le (by omega) hp.hk

lemma setInterParams_rpow_alpha_ge {k N : ℕ} {α : Fin k → ℝ} (hp : SetInterParams k N α)
    (i : Fin k) : (400 : ℝ) ≤ (N : ℝ) ^ (α i) := by
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (by have := hp.hN; omega)
  have hmin : (20 : ℝ) ≤ (N : ℝ) ^
      (Finset.univ.inf' ⟨⟨0, setInterParams_k_pos hp⟩, Finset.mem_univ _⟩ α / 2) := by
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hp.hk
    linarith [hp.hk_min]
  have h20 : (20 : ℝ) ≤ (N : ℝ) ^ (α i / 2) := hmin.trans (Real.rpow_le_rpow_of_exponent_le hN1
    (div_le_div_of_nonneg_right (Finset.inf'_le α (Finset.mem_univ i)) zero_le_two))
  calc (400 : ℝ) = (20 : ℝ) ^ (2 : ℕ) := by norm_num
    _ ≤ ((N : ℝ) ^ (α i / 2)) ^ (2 : ℕ) := pow_le_pow_left₀ (by norm_num) h20 2
    _ = (N : ℝ) ^ (α i) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; ring_nf

lemma setInterParams_rpow_one_sub_alphaSup_ge {k N : ℕ} {α : Fin k → ℝ}
    (hp : SetInterParams k N α) :
    1000 * (k : ℝ) ^ 3 ≤
      (N : ℝ) ^ (1 - Finset.univ.sup' ⟨⟨0, setInterParams_k_pos hp⟩, Finset.mem_univ _⟩ α) := by
  have h10 : 10 * (k : ℝ) ≤ (N : ℝ) ^
      ((1 - Finset.univ.sup' ⟨⟨0, setInterParams_k_pos hp⟩, Finset.mem_univ _⟩ α) / 3) := by
    linarith [hp.hk_max]
  calc 1000 * (k : ℝ) ^ 3 = (10 * (k : ℝ)) ^ (3 : ℕ) := by ring
    _ ≤ ((N : ℝ) ^ ((1 - Finset.univ.sup' ⟨⟨0, setInterParams_k_pos hp⟩,
          Finset.mem_univ _⟩ α) / 3)) ^ (3 : ℕ) := pow_le_pow_left₀ (by positivity) h10 3
    _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; ring_nf

lemma setInterParams_rpow_one_sub_ge {k N : ℕ} {α : Fin k → ℝ}
    (hp : SetInterParams k N α) (i : Fin k) : 1000 * (k : ℝ) ^ 3 ≤ (N : ℝ) ^ (1 - α i) :=
  (setInterParams_rpow_one_sub_alphaSup_ge hp).trans (Real.rpow_le_rpow_of_exponent_le
    (Nat.one_le_cast.mpr (by have := hp.hN; omega))
    (sub_le_sub_left (Finset.le_sup' α (Finset.mem_univ i)) 1))

lemma setInterParams_dist1Len_le {k N : ℕ} {α : Fin k → ℝ} (hp : SetInterParams k N α)
    (i : Fin k) : (dist1Len k N α i : ℝ) ≤ (1 + 2.01 / (k : ℝ)) * (N : ℝ) ^ (1 - α i) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hp.hk
  have h1 : (1 : ℝ) ≤ (0.01 / (k : ℝ)) * (N : ℝ) ^ (1 - α i) := by
    have hcube : 100 * (k : ℝ) ≤ 1000 * (k : ℝ) ^ 3 := by
      have : (1 : ℝ) ≤ k := by linarith
      nlinarith [sq_nonneg ((k : ℝ) - 1)]
    have hk_le : 100 * (k : ℝ) ≤ (N : ℝ) ^ (1 - α i) :=
      hcube.trans (setInterParams_rpow_one_sub_ge hp i)
    rw [show (0.01 / (k : ℝ)) * (N : ℝ) ^ (1 - α i) = (N : ℝ) ^ (1 - α i) / (100 * k) by ring]
    exact (one_le_div (by positivity)).mpr hk_le
  have hceil : (dist1Len k N α i : ℝ) < (1 + 2 / (k : ℝ)) * (N : ℝ) ^ (1 - α i) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  linarith [show (1 + 2 / (k : ℝ)) * (N : ℝ) ^ (1 - α i) + (0.01 / (k : ℝ)) * (N : ℝ) ^ (1 - α i) =
    (1 + 2.01 / (k : ℝ)) * (N : ℝ) ^ (1 - α i) by ring]

lemma setInterParams_k_sq_mul_rpow_le {k N : ℕ} {α : Fin k → ℝ} (hp : SetInterParams k N α) :
    (k : ℝ) ^ 2 * (N : ℝ) ^
      (-Finset.univ.inf' ⟨⟨0, setInterParams_k_pos hp⟩, Finset.mem_univ _⟩ α) ≤ 1 / 100 := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (by have := hp.hN; omega)
  set infα := Finset.univ.inf' ⟨⟨0, setInterParams_k_pos hp⟩, Finset.mem_univ _⟩ α
  have h10 : 10 * (k : ℝ) ≤ (N : ℝ) ^ (infα / 2) := by linarith [hp.hk_min]
  have hsq : 100 * (k : ℝ) ^ 2 ≤ (N : ℝ) ^ infα := by
    calc 100 * (k : ℝ) ^ 2 = (10 * (k : ℝ)) ^ (2 : ℕ) := by ring
      _ ≤ ((N : ℝ) ^ (infα / 2)) ^ (2 : ℕ) := pow_le_pow_left₀ (by positivity) h10 2
      _ = (N : ℝ) ^ infα := by rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; ring_nf
  rw [Real.rpow_neg hN0.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hN0 infα)]
  linarith

/-! ### 2. Algorithm 1: Decomposition and Sampling Tree (§3.1) -/

private lemma subset_fixed_outside {M N : ℕ} (R_sets : Finset (Fin M → Fin N))
    (J : Finset (Fin M)) (β : Fin M → Fin N) (hfix : ∀ x ∈ R_sets, ∀ j ∉ J, x j = β j)
    {Xb : Finset (Fin M → Fin N)} (hsub : Xb ⊆ R_sets) :
    ∀ x ∈ Xb, ∀ y ∈ Xb, ∀ j ∉ J, x j = y j :=
  fun x hx y hy j hj => (hfix x (hsub hx) j hj).trans (hfix y (hsub hy) j hj).symm

private lemma isGammaDense_congr_set {M N : ℕ} {γ : ℝ}
    {J₁ J₂ : Finset (Fin M)} {X₁ X₂ : Finset (Fin M → Fin N)} (hX₁ : X₁.Nonempty)
    (hX₂ : X₂.Nonempty) (hJ : J₁ = J₂) (hX : X₁ = X₂) :
    IsBlockwiseDense N γ J₁ (flatProjPMF X₁ hX₁ J₁) ↔
      IsBlockwiseDense N γ J₂ (flatProjPMF X₂ hX₂ J₂) := by
  subst hJ; subst hX; rfl

private noncomputable def dsChildRect {k N : ℕ} [NeZero N] {M : Fin k → ℕ} {γ : ℝ}
    (R : StructuredRectangle k N M γ) (p : Fin k) (Xb : Finset (Fin (M p) → Fin N))
    (hsub : Xb ⊆ R.sets p)
    (idx : Fin (greedyDensityPartition γ (R.unfixed p) Xb).length) :
    StructuredRectangle k N M γ :=
  have hpart := isDensityRestoringPartition_greedyDensityPartition γ (R.unfixed p) Xb
    (subset_fixed_outside (R.sets p) (R.unfixed p) (R.fixedVal p) (R.fixed_outside p) hsub)
  let sets' := Function.update R.sets p ((greedyDensityPartition γ (R.unfixed p) Xb)[idx]).part
  have hne' : ∀ i, (sets' i).Nonempty := fun i => by
    by_cases hi : i = p
    · subst hi; exact show (Function.update R.sets i _ i).Nonempty from
        (Function.update_self i _ R.sets).symm ▸ hpart.part_nonempty idx
    · exact show (Function.update R.sets p _ i).Nonempty from
        (Function.update_of_ne hi _ R.sets).symm ▸ R.sets_nonempty i
  let unfixed' := Function.update R.unfixed p
    (R.unfixed p \ ((greedyDensityPartition γ (R.unfixed p) Xb)[idx]).coords)
  let fixedVal' := Function.update R.fixedVal p (fun j =>
    if j ∈ ((greedyDensityPartition γ (R.unfixed p) Xb)[idx]).coords then
      ((greedyDensityPartition γ (R.unfixed p) Xb)[idx]).assign j
    else R.fixedVal p j)
  have hfix' : ∀ i, ∀ x ∈ sets' i, ∀ j ∉ unfixed' i, x j = fixedVal' i j := fun i x hx j hj => by
    dsimp only [sets', unfixed', fixedVal'] at hx hj ⊢
    by_cases hi : i = p
    · subst hi; rw [Function.update_self] at hx hj ⊢; rw [Finset.mem_sdiff, not_and, not_not] at hj
      by_cases hjJ : j ∈ R.unfixed i
      · simp only [hj hjJ, ↓reduceIte]; exact hpart.fixed_on_coords idx x hx j (hj hjJ)
      · have hjc : j ∉ ((greedyDensityPartition γ (R.unfixed i) Xb)[idx]).coords :=
          fun h => hjJ (hpart.coords_subset idx h)
        simp only [hjc, ↓reduceIte]
        exact R.fixed_outside i x (hsub (hpart.part_subset idx hx)) j hjJ
    · rw [Function.update_of_ne hi] at hx hj ⊢; exact R.fixed_outside i x hx j hj
  have hdense' : ∀ i, IsBlockwiseDense N γ (unfixed' i)
      (flatProjPMF (sets' i) (hne' i) (unfixed' i)) := fun i => by
    by_cases hi : i = p
    · subst hi
      exact (isGammaDense_congr_set (hne' i) (hpart.part_nonempty idx)
        (by simp [unfixed']) (by simp [sets'])).mpr (hpart.dense_sdiff idx)
    · exact (isGammaDense_congr_set (hne' i) (R.sets_nonempty i)
        (by simp [unfixed', hi]) (by simp [sets', hi])).mpr (R.dense i)
  ⟨sets', hne', unfixed', fixedVal', hfix', hdense'⟩

private lemma dsChildRect_sets {k N : ℕ} [NeZero N] {M : Fin k → ℕ} {γ : ℝ}
    (R : StructuredRectangle k N M γ) (p : Fin k) (Xb : Finset (Fin (M p) → Fin N))
    (hsub : Xb ⊆ R.sets p) (idx : Fin (greedyDensityPartition γ (R.unfixed p) Xb).length) :
    (dsChildRect R p Xb hsub idx).sets =
      Function.update R.sets p ((greedyDensityPartition γ (R.unfixed p) Xb)[idx]).part := rfl

private lemma dsChildRect_unfixed {k N : ℕ} [NeZero N] {M : Fin k → ℕ} {γ : ℝ}
    (R : StructuredRectangle k N M γ) (p : Fin k) (Xb : Finset (Fin (M p) → Fin N))
    (hsub : Xb ⊆ R.sets p) (idx : Fin (greedyDensityPartition γ (R.unfixed p) Xb).length) :
    (dsChildRect R p Xb hsub idx).unfixed = Function.update R.unfixed p
      (R.unfixed p \ ((greedyDensityPartition γ (R.unfixed p) Xb)[idx]).coords) := rfl

private lemma dsChildRect_fixedVal {k N : ℕ} [NeZero N] {M : Fin k → ℕ} {γ : ℝ}
    (R : StructuredRectangle k N M γ) (p : Fin k) (Xb : Finset (Fin (M p) → Fin N))
    (hsub : Xb ⊆ R.sets p) (idx : Fin (greedyDensityPartition γ (R.unfixed p) Xb).length) :
    (dsChildRect R p Xb hsub idx).fixedVal = Function.update R.fixedVal p (fun j =>
      if j ∈ ((greedyDensityPartition γ (R.unfixed p) Xb)[idx]).coords then
        ((greedyDensityPartition γ (R.unfixed p) Xb)[idx]).assign j
      else R.fixedVal p j) := rfl

/-- Root structured rectangle `R^root` on the full space `∏ i, (Fin (M i) → Fin N)`. -/
noncomputable def rootStructuredRectangle {k N : ℕ} [NeZero N] (M : Fin k → ℕ)
    {γ : ℝ} (hγ : γ ≤ 1) : StructuredRectangle k N M γ where
  sets _ := Finset.univ
  sets_nonempty _ := Finset.univ_nonempty
  unfixed _ := Finset.univ
  fixedVal _ _ := 0
  fixed_outside := by simp
  dense _ := isGammaDense_flatProjPMF_univ hγ Finset.univ

@[simp] lemma rootStructuredRectangle_sets {k N : ℕ} [NeZero N] (M : Fin k → ℕ)
    {γ : ℝ} (hγ : γ ≤ 1) (i : Fin k) :
    (rootStructuredRectangle (N := N) M hγ).sets i = Finset.univ := by
  rw [rootStructuredRectangle]

@[simp] lemma rootStructuredRectangle_unfixed {k N : ℕ} [NeZero N] (M : Fin k → ℕ)
    {γ : ℝ} (hγ : γ ≤ 1) (i : Fin k) :
    (rootStructuredRectangle (N := N) M hγ).unfixed i = Finset.univ := by
  rw [rootStructuredRectangle]

@[simp] lemma rootStructuredRectangle_fixedSet {k N : ℕ} [NeZero N] (M : Fin k → ℕ)
    {γ : ℝ} (hγ : γ ≤ 1) (i : Fin k) :
    (rootStructuredRectangle (N := N) M hγ).fixedSet i = ∅ := by
  ext a; rw [StructuredRectangle.mem_fixedSet_iff]; simp [rootStructuredRectangle_unfixed]

/-- **Algorithm 1** (`paper.md`, lines 319–343): recursively decompose an `NIHProtocol` on
`(∀ i, Fin (M i) → Fin N)` starting from structured rectangle `R`. -/
noncomputable def dsSetInterTreeAux {k N : ℕ} [NeZero N] {M : Fin k → ℕ} (γ : ℝ)
    (P : NIHProtocol (fun i => Fin (M i) → Fin N) (Fin N))
    (R : StructuredRectangle k N M γ) : List (StructuredRectangle k N M γ) :=
  match P with
  | .output _ => [R]
  | .send p bit p0 p1 =>
      let X0 := (R.sets p).filter fun u => bit u = false
      let X1 := (R.sets p).filter fun u => bit u = true
      ((List.finRange (greedyDensityPartition γ (R.unfixed p) X0).length).flatMap fun idx =>
          dsSetInterTreeAux γ p0 (dsChildRect R p X0 (Finset.filter_subset _ _) idx)) ++
        ((List.finRange (greedyDensityPartition γ (R.unfixed p) X1).length).flatMap fun idx =>
          dsSetInterTreeAux γ p1 (dsChildRect R p X1 (Finset.filter_subset _ _) idx))

/-- Root call of **Algorithm 1** (`dsSetInterTree`) on `rootStructuredRectangle M hγ`. -/
noncomputable def dsSetInterTree {k N : ℕ} [NeZero N] {M : Fin k → ℕ} (γ : ℝ) (hγ : γ ≤ 1)
    (P : NIHProtocol (fun i => Fin (M i) → Fin N) (Fin N)) :
    List (StructuredRectangle k N M γ) :=
  dsSetInterTreeAux γ P (rootStructuredRectangle M hγ)

lemma dsSetInterTree_eq {k N : ℕ} [NeZero N] {M : Fin k → ℕ} (γ : ℝ) (hγ : γ ≤ 1)
    (P : NIHProtocol (fun i => Fin (M i) → Fin N) (Fin N)) :
    dsSetInterTree γ hγ P = dsSetInterTreeAux γ P (rootStructuredRectangle M hγ) := by
  rw [dsSetInterTree]

private lemma dsChildRect_spec {k N : ℕ} [NeZero N] {M : Fin k → ℕ} {γ : ℝ}
    (R : StructuredRectangle k N M γ) (p : Fin k) (Xb : Finset (Fin (M p) → Fin N))
    (hsub : Xb ⊆ R.sets p) (idx : Fin (greedyDensityPartition γ (R.unfixed p) Xb).length) :
    let R' := dsChildRect R p Xb hsub idx
    (∀ i, R'.sets i ⊆ R.sets i) ∧ (∀ i, R'.unfixed i ⊆ R.unfixed i) ∧
      (∀ i, ∀ j ∉ R.unfixed i, R'.fixedVal i j = R.fixedVal i j) := by
  have hpart := isDensityRestoringPartition_greedyDensityPartition γ (R.unfixed p) Xb
    (subset_fixed_outside (R.sets p) (R.unfixed p) (R.fixedVal p) (R.fixed_outside p) hsub)
  refine ⟨fun i => ?_, fun i => ?_, fun i j hj => ?_⟩
  · rw [dsChildRect_sets]; by_cases hi : i = p
    · subst hi; rw [Function.update_self]; exact (hpart.part_subset idx).trans hsub
    · rw [Function.update_of_ne hi]
  · rw [dsChildRect_unfixed]; by_cases hi : i = p
    · subst hi; rw [Function.update_self]; exact Finset.sdiff_subset
    · rw [Function.update_of_ne hi]
  · rw [dsChildRect_fixedVal]; by_cases hi : i = p
    · subst hi
      have hjc : j ∉ (greedyDensityPartition γ (R.unfixed i) Xb)[idx].coords :=
        fun h => hj (hpart.coords_subset idx h)
      rw [Function.update_self]; exact ite_eq_right_iff.mpr fun h => absurd h hjc
    · rw [Function.update_of_ne hi]

private lemma dsBranch_spec {k N : ℕ} [NeZero N] {M : Fin k → ℕ} (γ : ℝ)
    (R : StructuredRectangle k N M γ) (p : Fin k) (bit : (Fin (M p) → Fin N) → Bool)
    (b : Bool) (subP : NIHProtocol (fun i => Fin (M i) → Fin N) (Fin N))
    (ih : ∀ R', ∀ r ∈ dsSetInterTreeAux γ subP R',
      (∀ i, r.sets i ⊆ R'.sets i) ∧ (∀ i, r.unfixed i ⊆ R'.unfixed i) ∧
        (∀ i, ∀ j ∉ R'.unfixed i, r.fixedVal i j = R'.fixedVal i j) ∧
        (∃ z : Fin N, ∀ x : ∀ i, Fin (M i) → Fin N, (∀ i, x i ∈ r.sets i) → subP.run x = z))
    {r : StructuredRectangle k N M γ}
    (hr : r ∈ (List.finRange (greedyDensityPartition γ (R.unfixed p)
      ((R.sets p).filter fun u => bit u = b)).length).flatMap fun idx =>
        dsSetInterTreeAux γ subP (dsChildRect R p _ (Finset.filter_subset _ _) idx)) :
    (∀ i, r.sets i ⊆ R.sets i) ∧ (∀ i, r.unfixed i ⊆ R.unfixed i) ∧
      (∀ i, ∀ j ∉ R.unfixed i, r.fixedVal i j = R.fixedVal i j) ∧
      (∃ z : Fin N, ∀ x : ∀ i, Fin (M i) → Fin N, (∀ i, x i ∈ r.sets i) → subP.run x = z) ∧
      (∀ x : ∀ i, Fin (M i) → Fin N, (∀ i, x i ∈ r.sets i) → bit (x p) = b) := by
  rw [List.mem_flatMap] at hr; obtain ⟨idx, _, hrsub⟩ := hr
  let Xb := (R.sets p).filter fun u => bit u = b
  have hcs := dsChildRect_spec R p Xb (Finset.filter_subset _ _) idx
  obtain ⟨h1, h2, h3, ⟨z, hz⟩⟩ := ih _ r hrsub
  have hpart := greedyDensityPartition_parts γ (R.unfixed p) Xb
  refine ⟨fun i => (h1 i).trans (hcs.1 i), fun i => (h2 i).trans (hcs.2.1 i),
    fun i j hj => (h3 i j fun h => hj (hcs.2.1 i h)).trans (hcs.2.2 i j hj), ⟨z, hz⟩,
    fun x hx => ?_⟩
  have hxp := h1 p (hx p); rw [dsChildRect_sets, Function.update_self] at hxp
  exact (Finset.mem_filter.mp ((hpart.1 idx).2.1 hxp)).2

/-- Every leaf `r ∈ dsSetInterTreeAux γ P R` is a sub-rectangle of `R` on which `P.run` is
constant, whose unfixed sets lie in `R.unfixed` and whose fixed values extend `R.fixedVal`. -/
theorem dsSetInterTreeAux_spec {k N : ℕ} [NeZero N] {M : Fin k → ℕ} (γ : ℝ)
    (P : NIHProtocol (fun i => Fin (M i) → Fin N) (Fin N))
    (R : StructuredRectangle k N M γ) :
    ∀ r ∈ dsSetInterTreeAux γ P R,
      (∀ i, r.sets i ⊆ R.sets i) ∧ (∀ i, r.unfixed i ⊆ R.unfixed i) ∧
        (∀ i, ∀ j ∉ R.unfixed i, r.fixedVal i j = R.fixedVal i j) ∧
        (∃ z : Fin N, ∀ x : ∀ i, Fin (M i) → Fin N, (∀ i, x i ∈ r.sets i) → P.run x = z) := by
  induction P generalizing R with
  | output z =>
      intro r hr; rw [dsSetInterTreeAux, List.mem_singleton] at hr; subst hr
      exact ⟨fun _ => Subset.rfl, fun _ => Subset.rfl, fun _ _ _ => rfl, ⟨z, fun _ _ => rfl⟩⟩
  | send p bit p0 p1 ih0 ih1 =>
      intro r hr; dsimp only [dsSetInterTreeAux] at hr; rw [List.mem_append] at hr
      rcases hr with hr | hr
      · obtain ⟨h1, h2, h3, ⟨z, hz⟩, hbit⟩ := dsBranch_spec γ R p bit false p0 ih0 hr
        exact ⟨h1, h2, h3, ⟨z, fun x hx => by simp [NIHProtocol.run_send, hbit x hx, hz x hx]⟩⟩
      · obtain ⟨h1, h2, h3, ⟨z, hz⟩, hbit⟩ := dsBranch_spec γ R p bit true p1 ih1 hr
        exact ⟨h1, h2, h3, ⟨z, fun x hx => by simp [NIHProtocol.run_send, hbit x hx, hz x hx]⟩⟩

private lemma list_sum_map_flatMap {α β γ : Type*} [AddCommMonoid γ]
    (l : List α) (g : α → List β) (f : β → γ) :
    ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum := by
  induction l with | nil => simp | cons a l ih => simp [List.flatMap_cons, List.map_append,
    List.sum_append, ih]

private lemma list_sum_map_finRange {γ : Type*} [AddCommMonoid γ] (n : ℕ) (f : Fin n → γ) :
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
  rw [← List.ofFn_eq_map, List.sum_ofFn]

private lemma prod_update_card_eq {k : ℕ} {A : Fin k → Type*}
    (X : ∀ i, Finset (A i)) (p : Fin k) (S : Finset (A p)) :
    (∏ i : Fin k, #(Function.update X p S i)) = (#S : ℕ) * ∏ i ∈ Finset.univ.erase p, #(X i) := by
  rw [← Finset.mul_prod_erase Finset.univ (fun i => #(Function.update X p S i)) (Finset.mem_univ p),
    Function.update_self]
  exact congrArg _ (Finset.prod_congr rfl fun i hi => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)])

private lemma sum_update_sub {k : ℕ} {A : Fin k → Type*} {G : Type*} [AddCommGroup G]
    (f : ∀ i, A i → G) (g : ∀ i, A i) (p : Fin k) (y : A p) :
    (∑ i : Fin k, f i (Function.update g p y i)) - (∑ i : Fin k, f i (g i)) =
      f p y - f p (g p) := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p), Function.update_self]
  have hrest : ∑ i ∈ Finset.univ.erase p, f i (Function.update g p y i) =
      ∑ i ∈ Finset.univ.erase p, f i (g i) :=
    Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hrest]; abel

private lemma sum_piFinset_update {k : ℕ} {A : Fin k → Type*} [∀ i, DecidableEq (A i)]
    {M : Type*} [AddCommMonoid M]
    (X : ∀ i, Finset (A i)) (p : Fin k) {ι : Type*} [Fintype ι]
    (parts : ι → Finset (A p)) (hcov : Finset.univ.biUnion parts = X p)
    (hdisj : Set.PairwiseDisjoint (Set.univ : Set ι) parts) (f : (∀ i, A i) → M) :
    ∑ x ∈ Fintype.piFinset X, f x =
      ∑ j : ι, ∑ x ∈ Fintype.piFinset (Function.update X p (parts j)), f x := by
  classical
  have hpi_cov : (Finset.univ : Finset ι).biUnion
      (fun j => Fintype.piFinset (Function.update X p (parts j))) = Fintype.piFinset X := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro ⟨j, hj⟩ i; by_cases hi : i = p
      · subst hi; rw [← hcov]
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, by simpa using hj i⟩
      · simpa [Function.update_of_ne hi] using hj i
    · intro hx; obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp (hcov ▸ hx p)
      refine ⟨j, fun i => ?_⟩
      by_cases hi : i = p <;> [subst hi; skip] <;> simp [Function.update_of_ne, *]
  have hpi_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset ι) : Set ι)
      (fun j => Fintype.piFinset (Function.update X p (parts j))) := by
    intro j₁ _ j₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact Finset.disjoint_left.mp (hdisj (Set.mem_univ j₁) (Set.mem_univ j₂) hne)
      (by simpa using (Fintype.mem_piFinset.mp hx1) p)
      (by simpa using (Fintype.mem_piFinset.mp hx2) p)
  rw [← hpi_cov, Finset.sum_biUnion hpi_disj]

/-- Summing any function over the leaves of `dsSetInterTreeAux` equals summing over `R.sets`. -/
theorem dsSetInterTreeAux_sum_piFinset {k N : ℕ} [NeZero N] {M : Fin k → ℕ} (γ : ℝ)
    {A : Type*} [AddCommMonoid A] (f : (∀ i, Fin (M i) → Fin N) → A)
    (P : NIHProtocol (fun i => Fin (M i) → Fin N) (Fin N))
    (R : StructuredRectangle k N M γ) :
    ((dsSetInterTreeAux γ P R).map (fun r => ∑ x ∈ Fintype.piFinset r.sets, f x)).sum =
      ∑ x ∈ Fintype.piFinset R.sets, f x := by
  induction P generalizing R with
  | output _ => simp [dsSetInterTreeAux]
  | send p bit p0 p1 ih0 ih1 =>
      dsimp only [dsSetInterTreeAux]; rw [List.map_append, List.sum_append]
      have branch_sum : ∀ (b : Bool) (subP : NIHProtocol (fun i => Fin (M i) → Fin N) (Fin N)),
          (∀ R', ((dsSetInterTreeAux γ subP R').map
            (fun r => ∑ x ∈ Fintype.piFinset r.sets, f x)).sum =
              ∑ x ∈ Fintype.piFinset R'.sets, f x) →
          (((List.finRange (greedyDensityPartition γ (R.unfixed p)
            ((R.sets p).filter fun u => bit u = b)).length).flatMap fun idx =>
              dsSetInterTreeAux γ subP (dsChildRect R p _ (Finset.filter_subset _ _) idx)).map
            (fun r => ∑ x ∈ Fintype.piFinset r.sets, f x)).sum =
            ∑ x ∈ Fintype.piFinset (Function.update R.sets p
              ((R.sets p).filter fun u => bit u = b)), f x := by
        intro b subP ih; rw [list_sum_map_flatMap, list_sum_map_finRange]
        set Xb := (R.sets p).filter fun u => bit u = b
        have hparts := greedyDensityPartition_parts γ (R.unfixed p) Xb
        have hcov : Finset.univ.biUnion
            (fun idx : Fin (greedyDensityPartition γ (R.unfixed p) Xb).length =>
              ((greedyDensityPartition γ (R.unfixed p) Xb)[idx]).part) =
            Function.update R.sets p Xb p := by
          rw [Function.update_self]; ext x; simp [hparts.2.2.1]
        have hdisj : Set.PairwiseDisjoint
            (Set.univ : Set (Fin (greedyDensityPartition γ (R.unfixed p) Xb).length))
            (fun idx => ((greedyDensityPartition γ (R.unfixed p) Xb)[idx]).part) := by
          intro i _ j _ hij; rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
          · exact List.pairwise_iff_getElem.mp hparts.2.1 i.1 j.1 i.2 j.2 hlt
          · exact (List.pairwise_iff_getElem.mp hparts.2.1 j.1 i.1 j.2 i.2 hgt).symm
        rw [sum_piFinset_update (Function.update R.sets p Xb) p _ hcov hdisj]
        refine Finset.sum_congr rfl fun idx _ => ?_; rw [Function.update_idem, ih]; rfl
      rw [branch_sum false p0 ih0, branch_sum true p1 ih1]
      have hcov_b : Finset.univ.biUnion (fun b : Bool => (R.sets p).filter fun u => bit u = b) =
          R.sets p := by
        ext u; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
        exact ⟨fun ⟨_, hu, _⟩ => hu, fun hu => ⟨bit u, hu, rfl⟩⟩
      have hdisj_b : Set.PairwiseDisjoint (Set.univ : Set Bool)
          (fun b => (R.sets p).filter fun u => bit u = b) := by
        intro b₁ _ b₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro u h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [sum_piFinset_update R.sets p (fun b => (R.sets p).filter fun u => bit u = b)
        hcov_b hdisj_b, Fintype.sum_bool, add_comm]

/-- Leaf sizes in `dsSetInterTreeAux` partition `∏ i, #(R.sets i)`. -/
theorem dsSetInterTreeAux_sum_card {k N : ℕ} [NeZero N] {M : Fin k → ℕ} (γ : ℝ)
    (P : NIHProtocol (fun i => Fin (M i) → Fin N) (Fin N))
    (R : StructuredRectangle k N M γ) :
    ((dsSetInterTreeAux γ P R).map (fun r => ∏ i, #(r.sets i))).sum = ∏ i, #(R.sets i) := by
  simpa [Fintype.card_piFinset] using dsSetInterTreeAux_sum_piFinset γ (fun _ => (1 : ℕ)) P R

private lemma pairwise_flatMap {α β : Type*} {r : β → β → Prop} {l : List α} {f : α → List β}
    (hl : l.Pairwise fun a₁ a₂ => ∀ b₁ ∈ f a₁, ∀ b₂ ∈ f a₂, r b₁ b₂)
    (hf : ∀ a ∈ l, (f a).Pairwise r) : (l.flatMap f).Pairwise r := by
  induction l with
  | nil => simp
  | cons a l ih =>
      rw [List.pairwise_cons] at hl; rw [List.flatMap_cons, List.pairwise_append]
      refine ⟨hf a (by simp), ih hl.2 fun x hx => hf x (by simp [hx]), ?_⟩
      intro b₁ hb₁ b₂ hb₂; rw [List.mem_flatMap] at hb₂; obtain ⟨a₂, ha₂, hb₂⟩ := hb₂
      exact hl.1 a₂ ha₂ b₁ hb₁ b₂ hb₂

/-- Leaves of `dsSetInterTreeAux` have pairwise disjoint product rectangles. -/
theorem dsSetInterTreeAux_pairwise_disjoint {k N : ℕ} [NeZero N] {M : Fin k → ℕ} (γ : ℝ)
    (P : NIHProtocol (fun i => Fin (M i) → Fin N) (Fin N))
    (R : StructuredRectangle k N M γ) :
    (dsSetInterTreeAux γ P R).Pairwise fun r₁ r₂ =>
      Disjoint (Fintype.piFinset r₁.sets) (Fintype.piFinset r₂.sets) := by
  induction P generalizing R with
  | output _ => simp [dsSetInterTreeAux]
  | send p bit p0 p1 ih0 ih1 =>
      dsimp only [dsSetInterTreeAux]
      have branch_pw : ∀ (b : Bool) (subP : NIHProtocol (fun i => Fin (M i) → Fin N) (Fin N)),
          (∀ R', (dsSetInterTreeAux γ subP R').Pairwise fun r₁ r₂ =>
            Disjoint (Fintype.piFinset r₁.sets) (Fintype.piFinset r₂.sets)) →
          ((List.finRange (greedyDensityPartition γ (R.unfixed p)
            ((R.sets p).filter fun u => bit u = b)).length).flatMap fun idx =>
              dsSetInterTreeAux γ subP (dsChildRect R p _ (Finset.filter_subset _ _) idx)).Pairwise
            fun r₁ r₂ => Disjoint (Fintype.piFinset r₁.sets) (Fintype.piFinset r₂.sets) := by
        intro b subP ih
        have hparts := greedyDensityPartition_parts γ (R.unfixed p)
          ((R.sets p).filter fun u => bit u = b)
        refine pairwise_flatMap ?_ (fun idx _ => ih _)
        rw [List.pairwise_iff_getElem]; intro i j hi hj hlt
        simp only [List.length_finRange] at hi hj
        simp only [List.getElem_finRange]; intro r₁ hr₁ r₂ hr₂
        have hs₁ := (dsSetInterTreeAux_spec γ subP _ r₁ hr₁).1 p
        have hs₂ := (dsSetInterTreeAux_spec γ subP _ r₂ hr₂).1 p
        rw [dsChildRect_sets, Function.update_self] at hs₁ hs₂
        rw [Finset.disjoint_left]; intro x hx₁ hx₂
        exact Finset.disjoint_left.mp (List.pairwise_iff_getElem.mp hparts.2.1 i j hi hj hlt)
          (hs₁ ((Fintype.mem_piFinset.mp hx₁) p)) (hs₂ ((Fintype.mem_piFinset.mp hx₂) p))
      rw [List.pairwise_append]; refine ⟨branch_pw false p0 ih0, branch_pw true p1 ih1, ?_⟩
      intro r₁ hr₁ r₂ hr₂; rw [List.mem_flatMap] at hr₁ hr₂
      obtain ⟨idx₁, _, hr₁'⟩ := hr₁; obtain ⟨idx₂, _, hr₂'⟩ := hr₂
      have hs₁ := (dsSetInterTreeAux_spec γ p0 _ r₁ hr₁').1 p
      have hs₂ := (dsSetInterTreeAux_spec γ p1 _ r₂ hr₂').1 p
      rw [dsChildRect_sets, Function.update_self] at hs₁ hs₂
      have hp₁ := greedyDensityPartition_parts γ (R.unfixed p) ((R.sets p).filter fun u => bit u =
        false)
      have hp₂ := greedyDensityPartition_parts γ (R.unfixed p) ((R.sets p).filter fun u => bit u =
        true)
      rw [Finset.disjoint_left]; intro x hx₁ hx₂
      have h1 := (Finset.mem_filter.mp ((hp₁.1 idx₁).2.1 (hs₁ ((Fintype.mem_piFinset.mp hx₁) p)))).2
      have h2 := (Finset.mem_filter.mp ((hp₂.1 idx₂).2.1 (hs₂ ((Fintype.mem_piFinset.mp hx₂) p)))).2
      exact Bool.noConfusion (h1.symm.trans h2)

/-! ### 3. Potential & Lemma 17 / Lemma 18 (§3.2) -/

private lemma densityFn_flatProjPMF_congr {M N : ℕ} {J₁ J₂ : Finset (Fin M)}
    {X₁ X₂ : Finset (Fin M → Fin N)} (hX₁ : X₁.Nonempty) (hX₂ : X₂.Nonempty)
    (hJ : J₁ = J₂) (hX : X₁ = X₂) :
    densityFn N J₁ (flatProjPMF X₁ hX₁ J₁) = densityFn N J₂ (flatProjPMF X₂ hX₂ J₂) := by
  subst hJ; subst hX; rfl

private lemma densityFn_filter_eq {M N : ℕ}
    {X : Finset (Fin M → Fin N)} (hX : X.Nonempty) {J : Finset (Fin M)} {β : Fin M → Fin N}
    (hfix : ∀ x ∈ X, ∀ j ∉ J, x j = β j) {Xb : Finset (Fin M → Fin N)} (hXb : Xb.Nonempty)
    (hsub : Xb ⊆ X) :
    densityFn N J (flatProjPMF Xb hXb J) =
      densityFn N J (flatProjPMF X hX J) + Real.logb 2 ((#X : ℝ) / #Xb) := by
  have hfixX : ∀ x ∈ X, ∀ y ∈ X, ∀ j ∉ J, x j = y j :=
    fun x hx y hy j hj => (hfix x hx j hj).trans (hfix y hy j hj).symm
  rw [densityFn_eq, densityFn_eq, minEntropyDeficiency_flatProjPMF_of_fixed_compl N hXb
    (fun x hx y hy j hj => hfixX x (hsub hx) y (hsub hy) j hj),
    minEntropyDeficiency_flatProjPMF_of_fixed_compl N hX hfixX,
    Real.logb_div (Nat.cast_pos.mpr (Finset.card_pos.mpr hX)).ne'
      (Nat.cast_pos.mpr (Finset.card_pos.mpr hXb)).ne']
  ring

private lemma dsChildRect_fixedCount {k N : ℕ} [NeZero N] {M : Fin k → ℕ} {γ : ℝ}
    (R : StructuredRectangle k N M γ) (p : Fin k) (Xb : Finset (Fin (M p) → Fin N))
    (hsub : Xb ⊆ R.sets p) (idx : Fin (greedyDensityPartition γ (R.unfixed p) Xb).length) :
    (∑ i : Fin k, ((Finset.univ \ (dsChildRect R p Xb hsub idx).unfixed i).card : ℝ)) -
      (∑ i : Fin k, ((Finset.univ \ R.unfixed i).card : ℝ)) =
      (((greedyDensityPartition γ (R.unfixed p) Xb)[idx]).coords.card : ℝ) := by
  set q := (greedyDensityPartition γ (R.unfixed p) Xb)[idx]
  have hpart := isDensityRestoringPartition_greedyDensityPartition γ (R.unfixed p) Xb
    (subset_fixed_outside (R.sets p) (R.unfixed p) (R.fixedVal p) (R.fixed_outside p) hsub)
  rw [dsChildRect_unfixed, sum_update_sub (fun _ J => ((Finset.univ \ J).card : ℝ)) R.unfixed p]
  have hc1 : R.unfixed p ⊆ Finset.univ := Finset.subset_univ _
  have hc2 : q.coords ⊆ R.unfixed p := hpart.coords_subset idx
  have hcard : (Finset.univ \ (R.unfixed p \ q.coords)).card =
      (Finset.univ \ R.unfixed p).card + q.coords.card := by
    rw [Finset.card_sdiff_of_subset hc1,
      Finset.card_sdiff_of_subset (Finset.sdiff_subset.trans hc1),
      Finset.card_sdiff_of_subset hc2]
    have := Finset.card_le_card hc2; have := Finset.card_le_card hc1; omega
  rw [hcard, Nat.cast_add]; ring

/-- Potential `D(R) + (1 - γ) log₂ N * ∑ |J_i^c|` used in the proof of Lemma 17. -/
noncomputable def rectPotential {k N : ℕ} {M : Fin k → ℕ} {γ : ℝ}
    (R : StructuredRectangle k N M γ) : ℝ :=
  kSideDensity R + (1 - γ) * Real.logb 2 N * ∑ i : Fin k, ((Finset.univ \ R.unfixed i).card : ℝ)

private lemma pot_arith (kR kR' fR fR' d_new d_old c L1 L2 : ℝ)
    (hk : kR' - kR = d_new - d_old) (hf : fR' - fR = c) (hd : d_new ≤ d_old + L1 - c + L2) :
    kR' + fR' ≤ kR + fR + L1 + L2 := by linarith

private lemma dsPiece_potential_le {k N : ℕ} [NeZero N] {M : Fin k → ℕ} (γ : ℝ)
    (R : StructuredRectangle k N M γ) (p : Fin k) (Xb : Finset (Fin (M p) → Fin N))
    (hXb : Xb.Nonempty) (hsub : Xb ⊆ R.sets p)
    (idx : Fin (greedyDensityPartition γ (R.unfixed p) Xb).length)
    (subP : NIHProtocol (fun i => Fin (M i) → Fin N) (Fin N))
    (ih : ((dsSetInterTreeAux γ subP (dsChildRect R p Xb hsub idx)).map fun r =>
      (∏ i, #(r.sets i) : ℝ) * rectPotential r).sum ≤
        (∏ i, #((dsChildRect R p Xb hsub idx).sets i) : ℝ) *
          (rectPotential (dsChildRect R p Xb hsub idx) + (1 + (Real.log 2)⁻¹) * (subP.depth : ℝ))) :
    ((dsSetInterTreeAux γ subP (dsChildRect R p Xb hsub idx)).map fun r =>
      (∏ i, #(r.sets i) : ℝ) * rectPotential r).sum ≤
      (∏ i ∈ Finset.univ.erase p, (#(R.sets i) : ℝ)) *
        (#((greedyDensityPartition γ (R.unfixed p) Xb)[idx].part) : ℝ) *
        (rectPotential R + (1 + (Real.log 2)⁻¹) * (subP.depth : ℝ) +
          Real.logb 2 ((#(R.sets p) : ℝ) / #Xb) +
          Real.logb 2 ((#Xb : ℝ) / ∑ j : Fin (greedyDensityPartition γ (R.unfixed p) Xb).length
            with idx ≤ j, #((greedyDensityPartition γ (R.unfixed p) Xb)[j].part))) := by
  let R' := dsChildRect R p Xb hsub idx
  let q := (greedyDensityPartition γ (R.unfixed p) Xb)[idx]
  set restP : ℝ := ∏ i ∈ Finset.univ.erase p, (#(R.sets i) : ℝ)
  have hpart := isDensityRestoringPartition_greedyDensityPartition γ (R.unfixed p) Xb
    (subset_fixed_outside (R.sets p) (R.unfixed p) (R.fixedVal p) (R.fixed_outside p) hsub)
  have hprod' : (∏ i : Fin k, (#(R'.sets i) : ℝ)) = restP * (#q.part : ℝ) := by
    rw [dsChildRect_sets, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p),
      Function.update_self, mul_comm]
    exact congrArg (· * (#q.part : ℝ)) (Finset.prod_congr rfl fun i hi => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)])
  have hdens_Xb := densityFn_filter_eq (R.sets_nonempty p) (R.fixed_outside p) hXb hsub
  have hks : kSideDensity R' - kSideDensity R =
      densityFn N (R.unfixed p \ q.coords)
        (flatProjPMF q.part (hpart.part_nonempty idx) (R.unfixed p \ q.coords)) -
      densityFn N (R.unfixed p) (flatProjPMF (R.sets p) (R.sets_nonempty p) (R.unfixed p)) := by
    rw [kSideDensity_eq, kSideDensity_eq, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p)]
    have hrest : ∑ i ∈ Finset.univ.erase p, densityFn N (R'.unfixed i)
        (flatProjPMF (R'.sets i) (R'.sets_nonempty i) (R'.unfixed i)) =
        ∑ i ∈ Finset.univ.erase p, densityFn N (R.unfixed i)
          (flatProjPMF (R.sets i) (R.sets_nonempty i) (R.unfixed i)) :=
      Finset.sum_congr rfl fun i hi => densityFn_flatProjPMF_congr _ _
        (by rw [dsChildRect_unfixed, Function.update_of_ne (Finset.ne_of_mem_erase hi)])
        (by rw [dsChildRect_sets, Function.update_of_ne (Finset.ne_of_mem_erase hi)])
    have hpi : densityFn N (R'.unfixed p) (flatProjPMF (R'.sets p) (R'.sets_nonempty p)
        (R'.unfixed p)) = densityFn N (R.unfixed p \ q.coords)
        (flatProjPMF q.part (hpart.part_nonempty idx) (R.unfixed p \ q.coords)) :=
      densityFn_flatProjPMF_congr _ _
        (by rw [dsChildRect_unfixed, Function.update_self])
        (by rw [dsChildRect_sets, Function.update_self])
    rw [hrest, hpi]; ring
  have hdef_p' : densityFn N (R.unfixed p \ q.coords)
      (flatProjPMF q.part (hpart.part_nonempty idx) (R.unfixed p \ q.coords)) ≤
      densityFn N (R.unfixed p) (flatProjPMF (R.sets p) (R.sets_nonempty p) (R.unfixed p)) +
        Real.logb 2 ((#(R.sets p) : ℝ) / #Xb) - (1 - γ) * Real.logb 2 N * q.coords.card +
        Real.logb 2 ((#Xb : ℝ) / ∑ j : Fin (greedyDensityPartition γ (R.unfixed p) Xb).length
          with idx ≤ j, #((greedyDensityPartition γ (R.unfixed p) Xb)[j].part)) := by
    simp only [densityFn_eq] at hdens_Xb ⊢; rw [← hdens_Xb]; exact hpart.deficiency_le hXb idx
  have hf_diff : (1 - γ) * Real.logb 2 N * ∑ i, ((Finset.univ \ R'.unfixed i).card : ℝ) -
      (1 - γ) * Real.logb 2 N * ∑ i, ((Finset.univ \ R.unfixed i).card : ℝ) =
      (1 - γ) * Real.logb 2 N * (q.coords.card : ℝ) := by
    rw [← mul_sub, dsChildRect_fixedCount R p Xb hsub idx]
  have hpot' := pot_arith _ _ _ _ _ _ _ _ _ hks hf_diff hdef_p'
  rw [hprod'] at ih
  have hmul : (restP * (#q.part : ℝ)) *
      (rectPotential R' + (1 + (Real.log 2)⁻¹) * (subP.depth : ℝ)) ≤
      (restP * (#q.part : ℝ)) * (rectPotential R + (1 + (Real.log 2)⁻¹) * (subP.depth : ℝ) +
        Real.logb 2 ((#(R.sets p) : ℝ) / #Xb) +
        Real.logb 2 ((#Xb : ℝ) / ∑ j : Fin (greedyDensityPartition γ (R.unfixed p) Xb).length
          with idx ≤ j, #((greedyDensityPartition γ (R.unfixed p) Xb)[j].part))) := by
    refine mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _))
    dsimp only [rectPotential] at hpot' ⊢; linarith
  exact ih.trans hmul

private lemma sum_restP_distrib {ι : Type*} [Fintype ι] (r C : ℝ) (a b : ι → ℝ) :
    ∑ idx : ι, r * a idx * (C + b idx) =
      r * ((∑ idx : ι, a idx) * C + ∑ idx : ι, a idx * b idx) := by
  have h : ∀ idx : ι, r * a idx * (C + b idx) = r * (a idx * C) + r * (a idx * b idx) :=
    fun idx => by ring
  simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]; ring

private lemma dsBranch_potential_le {k N : ℕ} [NeZero N] {M : Fin k → ℕ} (γ : ℝ)
    (R : StructuredRectangle k N M γ) (p : Fin k) (Xb : Finset (Fin (M p) → Fin N))
    (hsub : Xb ⊆ R.sets p) (subP : NIHProtocol (fun i => Fin (M i) → Fin N) (Fin N))
    (ih : ∀ R', ((dsSetInterTreeAux γ subP R').map fun r =>
      (∏ i, #(r.sets i) : ℝ) * rectPotential r).sum ≤
        (∏ i, #(R'.sets i) : ℝ) * (rectPotential R' + (1 + (Real.log 2)⁻¹) * (subP.depth : ℝ))) :
    (((List.finRange (greedyDensityPartition γ (R.unfixed p) Xb).length).flatMap fun idx =>
        dsSetInterTreeAux γ subP (dsChildRect R p Xb hsub idx)).map fun r =>
      (∏ i, #(r.sets i) : ℝ) * rectPotential r).sum ≤
      (∏ i ∈ Finset.univ.erase p, (#(R.sets i) : ℝ)) *
        ((#Xb : ℝ) * (rectPotential R + (1 + (Real.log 2)⁻¹) * (subP.depth : ℝ) + (Real.log 2)⁻¹) +
          (#Xb : ℝ) * Real.logb 2 ((#(R.sets p) : ℝ) / #Xb)) := by
  set pieces := greedyDensityPartition γ (R.unfixed p) Xb
  set restP : ℝ := ∏ i ∈ Finset.univ.erase p, (#(R.sets i) : ℝ)
  have hrest0 : 0 ≤ restP := Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _
  by_cases hXb : Xb.Nonempty
  · have hparts := greedyDensityPartition_parts γ (R.unfixed p) Xb
    have hXb_pos : (0 : ℝ) < #Xb := Nat.cast_pos.mpr (Finset.card_pos.mpr hXb)
    rw [list_sum_map_flatMap, list_sum_map_finRange]
    have hcard_sum : (∑ idx : Fin pieces.length, (#((pieces[idx]).part) : ℝ)) = #Xb := by
      exact_mod_cast hparts.2.2.2
    let pvec : Fin pieces.length → ℝ := fun idx => (#((pieces[idx]).part) : ℝ) / #Xb
    have htail := sum_mul_logb_inv_tail_le pvec (fun _ => by positivity)
      (by dsimp only [pvec]; rw [← Finset.sum_div, hcard_sum, div_self hXb_pos.ne'])
    have htail_mul :
        (∑ idx : Fin pieces.length, (#((pieces[idx]).part) : ℝ) *
          Real.logb 2 ((#Xb : ℝ) / ∑ j : Fin pieces.length with idx ≤ j, #((pieces[j]).part))) ≤
        #Xb * (Real.log 2)⁻¹ := by
      have heq : (∑ idx : Fin pieces.length, (#((pieces[idx]).part) : ℝ) *
            Real.logb 2 ((#Xb : ℝ) / ∑ j : Fin pieces.length with idx ≤ j, #((pieces[j]).part))) =
          #Xb * ∑ idx : Fin pieces.length,
            pvec idx * Real.logb 2 (1 / ∑ j : Fin pieces.length with idx ≤ j, pvec j) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun idx _ => ?_
        have h1 : (1 / ∑ j : Fin pieces.length with idx ≤ j, pvec j) =
            (#Xb : ℝ) / ∑ j : Fin pieces.length with idx ≤ j, #((pieces[j]).part) := by
          dsimp only [pvec]; rw [← Finset.sum_div, one_div_div]; congr 1; simp
        rw [h1]; dsimp only [pvec]; field_simp [hXb_pos.ne']
      rw [heq]; exact mul_le_mul_of_nonneg_left htail hXb_pos.le
    set C0 : ℝ := rectPotential R + (1 + (Real.log 2)⁻¹) * (subP.depth : ℝ) +
      Real.logb 2 ((#(R.sets p) : ℝ) / #Xb)
    calc _ ≤ ∑ idx : Fin pieces.length, restP * (#((pieces[idx]).part) : ℝ) *
            (C0 + Real.logb 2 ((#Xb : ℝ) /
              ∑ j : Fin pieces.length with idx ≤ j, #((pieces[j]).part))) :=
          Finset.sum_le_sum fun idx _ => dsPiece_potential_le γ R p Xb hXb hsub idx subP (ih _)
      _ = restP * ((#Xb : ℝ) * C0 + ∑ idx : Fin pieces.length, (#((pieces[idx]).part) : ℝ) *
            Real.logb 2 ((#Xb : ℝ) / ∑ j : Fin pieces.length with idx ≤
              j, #((pieces[j]).part))) := by
          rw [sum_restP_distrib, hcard_sum]
      _ ≤ restP * ((#Xb : ℝ) * C0 + #Xb * (Real.log 2)⁻¹) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl htail_mul) hrest0
      _ = _ := by congr 1; dsimp only [C0]; ring
  · have hXb_empty : Xb = ∅ := Finset.not_nonempty_iff_eq_empty.mp hXb
    have hlen : (greedyDensityPartition γ (R.unfixed p) Xb).length = 0 := by
      rw [hXb_empty, greedyDensityPartition_empty, List.length_nil]
    have hcard0 : (#Xb : ℝ) = 0 := by rw [hXb_empty, Finset.card_empty, Nat.cast_zero]
    have hnil : (List.finRange (greedyDensityPartition γ (R.unfixed p) Xb).length).flatMap
        (fun idx => dsSetInterTreeAux γ subP (dsChildRect R p Xb hsub idx)) = [] :=
      List.flatMap_eq_nil_iff.mpr fun idx _ =>
        absurd (lt_of_lt_of_eq idx.isLt hlen) (Nat.not_lt_zero _)
    rw [hnil, List.map_nil, List.sum_nil, hcard0, zero_mul, zero_mul, add_zero, mul_zero]

/-- Potential inequality for `dsSetInterTreeAux`. -/
theorem dsSetInterTreeAux_potential_le {k N : ℕ} [NeZero N] {M : Fin k → ℕ}
    (γ : ℝ) (P : NIHProtocol (fun i => Fin (M i) → Fin N) (Fin N))
    (R : StructuredRectangle k N M γ) :
    ((dsSetInterTreeAux γ P R).map fun r => (∏ i, #(r.sets i) : ℝ) * rectPotential r).sum ≤
      (∏ i, #(R.sets i) : ℝ) * (rectPotential R + (1 + (Real.log 2)⁻¹) * (P.depth : ℝ)) := by
  induction P generalizing R with
  | output _ => simp [dsSetInterTreeAux]
  | send p bit p0 p1 ih0 ih1 =>
      dsimp only [dsSetInterTreeAux]; rw [List.map_append, List.sum_append]
      have h0 := dsBranch_potential_le γ R p ((R.sets p).filter fun u => bit u = false)
        (Finset.filter_subset _ _) p0 ih0
      have h1 := dsBranch_potential_le γ R p ((R.sets p).filter fun u => bit u = true)
        (Finset.filter_subset _ _) p1 ih1
      set a0 : ℝ := (#((R.sets p).filter fun u => bit u = false) : ℝ)
      set a1 : ℝ := (#((R.sets p).filter fun u => bit u = true) : ℝ)
      set restP : ℝ := ∏ i ∈ Finset.univ.erase p, (#(R.sets i) : ℝ)
      have hrest0 : 0 ≤ restP := Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _
      have ha_sum : a0 + a1 = (#(R.sets p) : ℝ) := by
        have hdisj : Disjoint ((R.sets p).filter fun u => bit u = false)
            ((R.sets p).filter fun u => bit u = true) := by
          rw [Finset.disjoint_left]; intro u hu1 hu2
          exact Bool.noConfusion
            ((Finset.mem_filter.mp hu1).2.symm.trans (Finset.mem_filter.mp hu2).2)
        have hunion : ((R.sets p).filter fun u => bit u = false) ∪
            ((R.sets p).filter fun u => bit u = true) = R.sets p := by
          ext u; simp only [Finset.mem_union, Finset.mem_filter]
          exact ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h,
            fun h => by cases hb : bit u <;> simp [h]⟩
        dsimp only [a0, a1]
        exact_mod_cast
          (Finset.card_union_of_disjoint hdisj).symm.trans (congrArg Finset.card hunion)
      have hXp_pos : (0 : ℝ) < #(R.sets p) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr (R.sets_nonempty p))
      have hbin : a0 * Real.logb 2 ((#(R.sets p) : ℝ) / a0) +
          a1 * Real.logb 2 ((#(R.sets p) : ℝ) / a1) ≤ (#(R.sets p) : ℝ) := by
        have hbin' := binary_partition_logb_le_one (by positivity) (by positivity)
          (ha_sum.symm ▸ hXp_pos)
        rw [ha_sum] at hbin'
        have hmul := mul_le_mul_of_nonneg_left hbin' hXp_pos.le
        have heq : (#(R.sets p)
          : ℝ) * (a0 / (#(R.sets p) : ℝ) * Real.logb 2 ((#(R.sets p) : ℝ) / a0) +
            a1 / (#(R.sets p) : ℝ) * Real.logb 2 ((#(R.sets p) : ℝ) / a1)) =
            a0 * Real.logb 2 ((#(R.sets p) : ℝ) / a0) +
              a1 * Real.logb 2 ((#(R.sets p) : ℝ) / a1) := by
          field_simp [hXp_pos.ne']
        linarith
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hcoef : 0 ≤ 1 + (Real.log 2)⁻¹ := by positivity
      have hp0_d : (p0.depth : ℝ) + 1 ≤ ((NIHProtocol.send p bit p0 p1).depth : ℝ) := by
        exact_mod_cast (show p0.depth + 1 ≤ max p0.depth p1.depth + 1 by omega)
      have hp1_d : (p1.depth : ℝ) + 1 ≤ ((NIHProtocol.send p bit p0 p1).depth : ℝ) := by
        exact_mod_cast (show p1.depth + 1 ≤ max p0.depth p1.depth + 1 by omega)
      have hX_prod : (∏ i, (#(R.sets i) : ℝ)) = (#(R.sets p) : ℝ) * restP := by
        rw [← Finset.mul_prod_erase Finset.univ (fun i => (#(R.sets i) : ℝ)) (Finset.mem_univ p)]
      have hA0 : a0 * (rectPotential R + (1 + (Real.log 2)⁻¹) * (p0.depth : ℝ) + (Real.log 2)⁻¹) ≤
          a0 * (rectPotential R + (1 +
            (Real.log 2)⁻¹) * ((NIHProtocol.send p bit p0 p1).depth : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_left hp0_d hcoef])
          (by positivity)
      have hA1 : a1 * (rectPotential R + (1 + (Real.log 2)⁻¹) * (p1.depth : ℝ) + (Real.log 2)⁻¹) ≤
          a1 * (rectPotential R + (1 +
            (Real.log 2)⁻¹) * ((NIHProtocol.send p bit p0 p1).depth : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_left hp1_d hcoef])
          (by positivity)
      have hstep :
          a0 * (rectPotential R + (1 + (Real.log 2)⁻¹) * (p0.depth : ℝ) + (Real.log 2)⁻¹) +
            a0 * Real.logb 2 ((#(R.sets p) : ℝ) / a0) +
          (a1 * (rectPotential R + (1 + (Real.log 2)⁻¹) * (p1.depth : ℝ) + (Real.log 2)⁻¹) +
            a1 * Real.logb 2 ((#(R.sets p) : ℝ) / a1)) ≤
          (#(R.sets p) : ℝ) * (rectPotential R + (1 + (Real.log 2)⁻¹) *
            ((NIHProtocol.send p bit p0 p1).depth : ℝ)) := by
        have hsumA : a0 * (rectPotential R + (1 +
          (Real.log 2)⁻¹) * ((NIHProtocol.send p bit p0 p1).depth : ℝ) - 1) +
            a1 * (rectPotential R + (1 +
              (Real.log 2)⁻¹) * ((NIHProtocol.send p bit p0 p1).depth : ℝ) - 1) =
            (#(R.sets p) : ℝ) * (rectPotential R + (1 + (Real.log 2)⁻¹) *
              ((NIHProtocol.send p bit p0 p1).depth : ℝ)) - (#(R.sets p) : ℝ) := by
          rw [← add_mul, ha_sum]; ring
        linarith
      calc _ ≤ restP * _ + restP * _ := add_le_add h0 h1
        _ = restP * _ := by ring
        _ ≤ restP * ((#(R.sets p) : ℝ) * (rectPotential R + (1 + (Real.log 2)⁻¹) *
              ((NIHProtocol.send p bit p0 p1).depth : ℝ))) := mul_le_mul_of_nonneg_left hstep hrest0
        _ = (∏ i, (#(R.sets i) : ℝ)) * _ := by rw [hX_prod]; ring

private lemma split_cons_arith2 (c x k y : ℝ) (hx : 0 ≤ x) (hk : 0 ≤ k) :
    c * (x * y) ≤ x * (k + c * y) := by nlinarith

/-- Expected fixed-coordinate bound on `dsSetInterTree` at `rootStructuredRectangle`. -/
theorem dsSetInterTree_expected_fixed_le {k N : ℕ} [NeZero N] {M : Fin k → ℕ}
    (hk : 1 ≤ k) (hN : 2 ≤ N) (P : NIHProtocol (fun i => Fin (M i) → Fin N) (Fin N)) :
    ((dsSetInterTree (dsGamma k N) (dsGamma_lt_one hk hN).le P).map fun r =>
      (∏ i, #(r.sets i) : ℝ) * ∑ i : Fin k, ((Finset.univ \ r.unfixed i).card : ℝ)).sum ≤
      (∏ i : Fin k, (N : ℝ) ^ M i) * (10 * (k : ℝ) * (Real.log 2 + 1) * (P.depth : ℝ)) := by
  set hγ := (dsGamma_lt_one hk hN).le
  have hpot := dsSetInterTreeAux_potential_le (dsGamma k N) P (rootStructuredRectangle M hγ)
  have hΦ0 : rectPotential (rootStructuredRectangle (N := N) M hγ) = 0 := by
    have hdens0 : ∀ i : Fin k, densityFn N ((rootStructuredRectangle (N := N) M hγ).unfixed i)
        (flatProjPMF ((rootStructuredRectangle (N := N) M hγ).sets i)
          ((rootStructuredRectangle (N := N) M hγ).sets_nonempty i)
          ((rootStructuredRectangle (N := N) M hγ).unfixed i)) = 0 := by
      intro i
      have hfix_r : ∀ x ∈ (rootStructuredRectangle (N := N) M hγ).sets i,
          ∀ y ∈ (rootStructuredRectangle (N := N) M hγ).sets i,
          ∀ j ∉ (rootStructuredRectangle (N := N) M hγ).unfixed i, x j = y j := by
        intro x _ y _ j hj; exfalso; apply hj
        rw [rootStructuredRectangle_unfixed]; exact Finset.mem_univ j
      rw [densityFn_eq, minEntropyDeficiency_flatProjPMF_of_fixed_compl N _ hfix_r,
        rootStructuredRectangle_unfixed, Finset.card_univ, Fintype.card_fin]
      have hcard : ((rootStructuredRectangle (N := N) M hγ).sets i).card = N ^ M i := by
        rw [rootStructuredRectangle_sets, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin]
      rw [hcard, Nat.cast_pow, ← Real.rpow_natCast,
        Real.logb_rpow_eq_mul_logb_of_pos (Nat.cast_pos.mpr (by omega))]
      simp
    rw [rectPotential, kSideDensity_eq, Finset.sum_congr rfl (fun i _ => hdens0 i),
      Finset.sum_const_zero, zero_add]
    have hcard0 : ∑ i : Fin k, ((Finset.univ \ (rootStructuredRectangle (N :=
      N) M hγ).unfixed i).card : ℝ) =
        0 := by simp [rootStructuredRectangle_unfixed]
    rw [hcard0, mul_zero]
  have hroot : (∏ i : Fin k, (#((rootStructuredRectangle (N := N) M hγ).sets i) : ℝ)) =
      ∏ i : Fin k, (N : ℝ) ^ M i :=
    Finset.prod_congr rfl fun i _ => by
      rw [rootStructuredRectangle_sets, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin, Nat.cast_pow]
  rw [hΦ0, zero_add, hroot] at hpot
  have hsplit : ∀ L : List (StructuredRectangle k N M (dsGamma k N)), (∀ r ∈ L, 0 ≤
    kSideDensity r) →
      (1 - dsGamma k N) * Real.logb 2 N * (L.map fun r => (∏ i, #(r.sets i) : ℝ) *
        ∑ i : Fin k, ((Finset.univ \ r.unfixed i).card : ℝ)).sum ≤
      (L.map fun r => (∏ i, #(r.sets i) : ℝ) * rectPotential r).sum := by
    intro L hL; induction L with
    | nil => simp
    | cons r L ih =>
        simp only [List.map_cons, List.sum_cons, mul_add]
        have hr0 := hL r (by simp); have hih := ih fun s hs => hL s (by simp [hs])
        have hr_nonneg : 0 ≤ (∏ i, (#(r.sets i) : ℝ)) :=
          Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _
        dsimp only [rectPotential]
        exact add_le_add (split_cons_arith2 _ _ _ _ hr_nonneg hr0) hih
  have hcomb := (hsplit _ fun r _ => by
    rw [kSideDensity_eq]; exact Finset.sum_nonneg fun i _ =>
      minEntropyDeficiency_nonneg (Fintype.card_fin N) _ _).trans hpot
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hlog2pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogNpos : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hcoef : (1 - dsGamma k N) * Real.logb 2 N = 1 / (10 * (k : ℝ) * Real.log 2) := by
    dsimp only [dsGamma]; rw [Real.logb]; field_simp [hkpos.ne', hlog2pos.ne', hlogNpos.ne']; ring
  rw [hcoef] at hcomb
  have hmul := mul_le_mul_of_nonneg_left hcomb (show 0 ≤ 10 * (k : ℝ) * Real.log 2 by positivity)
  have hlhs : 10 * (k : ℝ) * Real.log 2 * (1 / (10 * (k : ℝ) * Real.log 2) *
      ((dsSetInterTree (dsGamma k N) hγ P).map fun r => (∏ i, #(r.sets i) : ℝ) *
        ∑ i : Fin k, ((Finset.univ \ r.unfixed i).card : ℝ)).sum) =
      ((dsSetInterTree (dsGamma k N) hγ P).map fun r => (∏ i, #(r.sets i) : ℝ) *
        ∑ i : Fin k, ((Finset.univ \ r.unfixed i).card : ℝ)).sum := by
    field_simp [hkpos.ne', hlog2pos.ne']
  have hrhs : 10 * (k : ℝ) * Real.log 2 * ((∏ i : Fin k, (N : ℝ) ^ M i) *
      ((1 + (Real.log 2)⁻¹) * (P.depth : ℝ))) =
      (∏ i : Fin k, (N : ℝ) ^ M i) * (10 * (k : ℝ) * (Real.log 2 + 1) * (P.depth : ℝ)) := by
    field_simp [hlog2pos.ne']
  change (10 * (k : ℝ) * Real.log 2) * (1 / (10 * (k : ℝ) * Real.log 2) *
      ((dsSetInterTree (dsGamma k N) hγ P).map fun r => (∏ i, #(r.sets i) : ℝ) *
        ∑ i : Fin k, ((Finset.univ \ r.unfixed i).card : ℝ)).sum) ≤
      (10 * (k : ℝ) * Real.log 2) * ((∏ i : Fin k, (N : ℝ) ^ M i) *
        ((1 + (Real.log 2)⁻¹) * (P.depth : ℝ))) at hmul
  rw [hlhs, hrhs] at hmul; exact hmul

private lemma error_at_step_le {k N : ℕ} [NeZero N] (hk : 2 ≤ k) (hN : 2 ≤ N)
    {M : Fin k → ℕ} {α : Fin k → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hJ_card : ∀ i, (#(Finset.univ : Finset (Fin (M i))) : ℝ) ≤ c * (N : ℝ) ^ (1 - α i))
    (p : Fin k) (R : StructuredRectangle k N M (dsGamma k N))
    (X_p' : Finset (Fin (M p) → Fin N)) (I_p : Finset (Fin (M p))) (τ_p : Fin (M p) → Fin N) :
    (#((Fintype.piFinset (Function.update R.sets p X_p')).filter fun x =>
        ∃ a ∈ I_p.image τ_p, ∀ i, i ≠ p → ∃ j ∈ R.unfixed i, x i j = a) : ℝ) ≤
      ((∏ i, #(Function.update R.sets p X_p' i) : ℝ) * (I_p.card : ℝ)) *
        (Real.exp 1 * c ^ (k - 1) / (N : ℝ) ^ (∑ i : Fin k, α i -
          Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ α)) := by
  classical
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (by omega)
  let hit := (Fintype.piFinset (Function.update R.sets p X_p')).filter fun x =>
    ∃ a ∈ I_p.image τ_p, ∀ i, i ≠ p → ∃ j ∈ R.unfixed i, x i j = a
  have hcov : hit ⊆ (I_p.image τ_p).biUnion fun a =>
      (Fintype.piFinset (Function.update R.sets p X_p')).filter fun x =>
        ∀ i, i ≠ p → ∃ j ∈ R.unfixed i, x i j = a := by
    intro x hx; simp only [hit, Finset.mem_filter, Finset.mem_biUnion] at hx ⊢
    obtain ⟨hx1, a, ha, hh⟩ := hx; exact ⟨a, ha, hx1, hh⟩
  have hsingle : ∀ a : Fin N,
      (#((Fintype.piFinset (Function.update R.sets p X_p')).filter fun x =>
        ∀ i, i ≠ p → ∃ j ∈ R.unfixed i, x i j = a) : ℝ) ≤
      (∏ i, #(Function.update R.sets p X_p' i) : ℝ) *
        (Real.exp 1 * c ^ (k - 1) / (N : ℝ) ^ (∑ i : Fin k, α i -
          Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ α)) := by
    intro a
    let base : ∀ i : Fin k, Finset (Fin (M i) → Fin N) :=
      fun i => (R.sets i).filter fun xi => ∃ j ∈ R.unfixed i, xi j = a
    have hfilt_eq :
        (Fintype.piFinset (Function.update R.sets p X_p')).filter
            (fun x => ∀ i, i ≠ p → ∃ j ∈ R.unfixed i, x i j = a) =
          Fintype.piFinset (Function.update base p X_p') := by
      ext x; simp only [Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun ⟨hx1, hx2⟩ i => ?_, fun hx => ⟨fun i => ?_, fun i hi => ?_⟩⟩
      · by_cases hi : i = p
        · subst hi; simpa [Function.update_self] using hx1 i
        · rw [Function.update_of_ne hi]; exact Finset.mem_filter.mpr
            ⟨by simpa [Function.update_of_ne hi] using hx1 i, hx2 i hi⟩
      · by_cases hi : i = p
        · subst hi; simpa [Function.update_self] using hx i
        · have hx_i := hx i; rw [Function.update_of_ne hi] at hx_i ⊢
          exact (Finset.mem_filter.mp hx_i).1
      · have hx_i := hx i; rw [Function.update_of_ne hi] at hx_i
        exact (Finset.mem_filter.mp hx_i).2
    rw [hfilt_eq, Fintype.card_piFinset]
    dsimp only [base]
    rw [prod_update_card_eq, ← Nat.cast_prod (s := Finset.univ)
      (f := fun i => #(Function.update R.sets p X_p' i)), prod_update_card_eq,
      Nat.cast_mul, Nat.cast_mul]
    obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    subst hm
    have herase : ∀ f : Fin (m + 1) → ℝ,
        (∏ i ∈ Finset.univ.erase p, f i) = ∏ j : Fin m, f (p.succAbove j) := by
      intro f; symm
      refine Finset.prod_bij (fun (j : Fin m) _ => p.succAbove j)
        (fun j _ => Finset.mem_erase.mpr ⟨Fin.succAbove_ne p j, Finset.mem_univ _⟩)
        (fun _ _ _ _ h => Fin.succAbove_right_injective h)
        (fun i hi => by obtain ⟨j, hj⟩ :=
          Fin.exists_succAbove_eq (Finset.ne_of_mem_erase hi); exact ⟨j, Finset.mem_univ _, hj⟩)
        (fun _ _ => rfl)
    rw [Nat.cast_prod, Nat.cast_prod, herase, herase]
    have hfrac : (∏ j : Fin m, (#((R.sets (p.succAbove j)).filter fun xi =>
          ∃ t ∈ R.unfixed (p.succAbove j), xi t = a) : ℝ)) =
        (∏ j : Fin m, (#(R.sets (p.succAbove j)) : ℝ)) *
          ∏ j : Fin m, (#((R.sets (p.succAbove j)).filter fun xi =>
            ∃ t ∈ R.unfixed (p.succAbove j), xi t = a) : ℝ) / #(R.sets (p.succAbove j)) := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun j _ => ?_
      have hpos : (0 : ℝ) < #(R.sets (p.succAbove j)) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr (R.sets_nonempty _))
      field_simp [hpos.ne']
    have hL15 := lemma_15_dense_prod_inter_bound (k := m + 1) (ℓ := m) (N := N) (by omega)
      (by omega) hN (M := fun j => M (p.succAbove j)) (J := fun j => R.unfixed (p.succAbove j))
      (X := fun j => R.sets (p.succAbove j)) (fun j => R.sets_nonempty _)
      (fun j => R.dense _) hc (α := fun j => α (p.succAbove j))
      (fun j => (show (#(R.unfixed (p.succAbove j)) : ℝ) ≤
        #(Finset.univ : Finset (Fin (M (p.succAbove j)))) by
        exact_mod_cast Finset.card_le_univ _).trans (hJ_card _)) a
    have hsum_α : ∑ i : Fin (m + 1), α i -
        Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ α ≤ ∑ j : Fin m, α (p.succAbove j) := by
      rw [Fin.sum_univ_succAbove α p]; linarith [Finset.le_sup' α (Finset.mem_univ p)]
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hpow : Real.exp 1 * c ^ m / (N : ℝ) ^ (∑ j : Fin m, α (p.succAbove j)) ≤
        Real.exp 1 * c ^ m / (N : ℝ) ^ (∑ i : Fin (m + 1), α i -
          Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ α) :=
      div_le_div_of_nonneg_left (mul_nonneg (Real.exp_pos 1).le (pow_nonneg hc m))
        (Real.rpow_pos_of_pos hNpos _) (Real.rpow_le_rpow_of_exponent_le hN1 hsum_α)
    rw [hfrac, show m + 1 - 1 = m by omega]
    calc (#X_p' : ℝ) * ((∏ j : Fin m, (#(R.sets (p.succAbove j)) : ℝ)) * _)
        = ((#X_p' : ℝ) * ∏ j : Fin m, (#(R.sets (p.succAbove j)) : ℝ)) * _ := by ring
      _ ≤ ((#X_p' : ℝ) * ∏ j : Fin m, (#(R.sets (p.succAbove j)) : ℝ)) * _ :=
          mul_le_mul_of_nonneg_left (hL15.trans hpow)
            (mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _))
  calc (#hit : ℝ)
      ≤ ∑ a ∈ I_p.image τ_p, (#((Fintype.piFinset (Function.update R.sets p X_p')).filter
          fun x => ∀ i, i ≠ p → ∃ j ∈ R.unfixed i, x i j = a) : ℝ) := by
        exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ I_p.image τ_p, _ := Finset.sum_le_sum fun a _ => hsingle a
    _ = ((I_p.image τ_p).card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (I_p.card : ℝ) * _ := by gcongr; exact_mod_cast Finset.card_image_le
    _ = _ := by ring

private noncomputable def freshBadSet {k N : ℕ} {M : Fin k → ℕ}
    (L : List (StructuredRectangle k N M (dsGamma k N)))
    (R : StructuredRectangle k N M (dsGamma k N)) :
    Finset (∀ i : Fin k, Fin (M i) → Fin N) := by
  classical
  exact (Fintype.piFinset R.sets).filter fun x =>
    ∃ r ∈ L, (∀ i, x i ∈ r.sets i) ∧
      ∃ a : Fin N, (∀ i, a ∈ r.fixedSet i) ∧ (∀ i, a ∉ R.fixedSet i)

private lemma freshBadCount_branch_le {k N : ℕ} [NeZero N] (hk : 2 ≤ k) (hN : 2 ≤ N)
    {M : Fin k → ℕ} {α : Fin k → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hJ_card : ∀ i, (#(Finset.univ : Finset (Fin (M i))) : ℝ) ≤ c * (N : ℝ) ^ (1 - α i))
    (R : StructuredRectangle k N M (dsGamma k N)) (p : Fin k) (Xb : Finset (Fin (M p) → Fin N))
    (hsub : Xb ⊆ R.sets p) (subP : NIHProtocol (fun i => Fin (M i) → Fin N) (Fin N))
    (ih : ∀ R', ((freshBadSet (dsSetInterTreeAux (dsGamma k N) subP R') R').card : ℝ) ≤
      (Real.exp 1 * c ^ (k - 1) / (N : ℝ) ^ (∑ i : Fin k, α i -
        Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ α)) *
      ((dsSetInterTreeAux (dsGamma k N) subP R').map fun r =>
        (∏ i, #(r.sets i) : ℝ) * ((∑ i : Fin k, ((Finset.univ \ r.unfixed i).card : ℝ)) -
          ∑ i : Fin k, ((Finset.univ \ R'.unfixed i).card : ℝ))).sum) :
    ((freshBadSet ((List.finRange (greedyDensityPartition (dsGamma k N) (R.unfixed p) Xb).length)
      |>.flatMap fun idx => dsSetInterTreeAux (dsGamma k N) subP (dsChildRect R p Xb hsub idx))
      R).card : ℝ) ≤
      (Real.exp 1 * c ^ (k - 1) / (N : ℝ) ^ (∑ i : Fin k, α i -
        Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ α)) *
      (((List.finRange (greedyDensityPartition (dsGamma k N) (R.unfixed p) Xb).length).flatMap
        fun idx => dsSetInterTreeAux (dsGamma k N) subP (dsChildRect R p Xb hsub idx)).map
        fun r => (∏ i, #(r.sets i) : ℝ) *
          ((∑ i : Fin k, ((Finset.univ \ r.unfixed i).card : ℝ)) -
            ∑ i : Fin k, ((Finset.univ \ R.unfixed i).card : ℝ))).sum := by
  classical
  let pieces := greedyDensityPartition (dsGamma k N) (R.unfixed p) Xb
  let errF : ℝ := Real.exp 1 * c ^ (k - 1) / (N : ℝ) ^ (∑ i : Fin k, α i -
    Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ α)
  have hpart := isDensityRestoringPartition_greedyDensityPartition (dsGamma k N) (R.unfixed p) Xb
    (subset_fixed_outside (R.sets p) (R.unfixed p) (R.fixedVal p) (R.fixed_outside p) hsub)
  have hsub_u :
      freshBadSet ((List.finRange pieces.length).flatMap fun idx =>
        dsSetInterTreeAux (dsGamma k N) subP (dsChildRect R p Xb hsub idx)) R ⊆
      (Finset.univ : Finset (Fin pieces.length)).biUnion fun idx =>
        let q := pieces[idx]; let R' := dsChildRect R p Xb hsub idx
        ((Fintype.piFinset R'.sets).filter fun x =>
          ∃ a ∈ q.coords.image q.assign, ∀ i, i ≠ p → ∃ j ∈ R.unfixed i, x i j = a) ∪
        freshBadSet (dsSetInterTreeAux (dsGamma k N) subP R') R' := by
    intro x hx; simp only [freshBadSet, Finset.mem_filter, List.mem_flatMap, List.mem_finRange,
      true_and, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_union] at hx ⊢
    obtain ⟨_, r, ⟨idx, hr_mem⟩, hxr, a, ha_r, ha_not⟩ := hx
    set q := pieces[idx]; set R' := dsChildRect R p Xb hsub idx
    have hspec := dsSetInterTreeAux_spec (dsGamma k N) subP R' r hr_mem
    have hxR' : x ∈ Fintype.piFinset R'.sets := Fintype.mem_piFinset.mpr fun i => hspec.1 i (hxr i)
    refine ⟨idx, ?_⟩
    by_cases ha_Jp : a ∈ R'.fixedSet p
    · left; refine ⟨hxR', a, ?_, ?_⟩
      · rw [StructuredRectangle.mem_fixedSet_iff] at ha_Jp; obtain ⟨j, hj1, hj2⟩ := ha_Jp
        have hjJ : j ∈ R.unfixed p := by
          by_contra hjJ
          have hjc : j ∉ (greedyDensityPartition (dsGamma k N) (R.unfixed p) Xb)[idx].coords :=
            fun h => hjJ (hpart.coords_subset idx h)
          have hfv : R'.fixedVal p j = R.fixedVal p j := by
            rw [dsChildRect_fixedVal,
              Function.update_self]; exact ite_eq_right_iff.mpr fun h => absurd h hjc
          exact ha_not p ((StructuredRectangle.mem_fixedSet_iff R p a).mpr ⟨j, hjJ, hfv ▸ hj2⟩)
        have hjc : j ∈ q.coords := by
          rw [dsChildRect_unfixed, Function.update_self, Finset.mem_sdiff] at hj1; tauto
        refine Finset.mem_image.mpr ⟨j, hjc, ?_⟩
        rw [dsChildRect_fixedVal, Function.update_self] at hj2
        have hjc' : j ∈ (greedyDensityPartition (dsGamma k N) (R.unfixed p) Xb)[idx].coords := hjc
        rwa [ite_eq_left_iff.mpr fun h => absurd hjc' h] at hj2
      · intro i _
        obtain ⟨j, hj_u, hj_v⟩ := (StructuredRectangle.mem_fixedSet_iff r i a).mp (ha_r i)
        have hcs := dsChildRect_spec R p Xb hsub idx
        have hjJ : j ∈ R.unfixed i := by
          by_contra hjJ
          have hjJ' : j ∉ R'.unfixed i := fun h => hjJ (hcs.2.1 i h)
          have hfv : r.fixedVal i j = R.fixedVal i j :=
            (hspec.2.2.1 i j hjJ').trans (hcs.2.2 i j hjJ)
          exact ha_not i ((StructuredRectangle.mem_fixedSet_iff R i a).mpr ⟨j, hjJ, hfv ▸ hj_v⟩)
        exact ⟨j, hjJ, (r.fixed_outside i (x i) (hxr i) j hj_u).trans hj_v⟩
    · right; refine ⟨hxR', r, hr_mem, hxr, a, ha_r, fun i => ?_⟩
      by_cases hi : i = p
      · subst hi; exact ha_Jp
      · rw [StructuredRectangle.mem_fixedSet_iff]
        have hu : R'.unfixed i = R.unfixed i := by
          rw [dsChildRect_unfixed, Function.update_of_ne hi]
        have hv : R'.fixedVal i = R.fixedVal i := by
          rw [dsChildRect_fixedVal, Function.update_of_ne hi]
        rw [hu, hv, ← StructuredRectangle.mem_fixedSet_iff]; exact ha_not i
  have hcard_bi : (#(freshBadSet ((List.finRange pieces.length).flatMap fun idx =>
        dsSetInterTreeAux (dsGamma k N) subP (dsChildRect R p Xb hsub idx)) R) : ℝ) ≤
      ∑ idx : Fin pieces.length,
        ((#((Fintype.piFinset (dsChildRect R p Xb hsub idx).sets).filter fun x =>
          ∃ a ∈ (pieces[idx]).coords.image (pieces[idx]).assign,
            ∀ i, i ≠ p → ∃ j ∈ R.unfixed i, x i j = a) : ℝ) +
          ((freshBadSet (dsSetInterTreeAux (dsGamma k N) subP (dsChildRect R p Xb hsub idx))
            (dsChildRect R p Xb hsub idx)).card : ℝ)) := by
    have h1 : (#(freshBadSet ((List.finRange pieces.length).flatMap fun idx =>
        dsSetInterTreeAux (dsGamma k N) subP (dsChildRect R p Xb hsub idx)) R) : ℝ) ≤
        ∑ idx : Fin pieces.length, (#(
          let q := pieces[idx]; let R' := dsChildRect R p Xb hsub idx
          ((Fintype.piFinset R'.sets).filter fun x =>
            ∃ a ∈ q.coords.image q.assign, ∀ i, i ≠ p → ∃ j ∈ R.unfixed i, x i j = a) ∪
          freshBadSet (dsSetInterTreeAux (dsGamma k N) subP R') R') : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub_u).trans Finset.card_biUnion_le
    refine h1.trans (Finset.sum_le_sum fun idx _ => ?_)
    exact_mod_cast Finset.card_union_le _ _
  refine hcard_bi.trans ?_; rw [list_sum_map_flatMap, list_sum_map_finRange, Finset.mul_sum]
  refine Finset.sum_le_sum fun idx _ => ?_
  set q := pieces[idx]; set R' := dsChildRect R p Xb hsub idx
  have h1 := error_at_step_le hk hN hc hJ_card p R q.part q.coords q.assign
  rw [← dsChildRect_sets R p Xb hsub idx] at h1
  have h2 := ih R'
  have hsum_leaf : (∏ i, #(R'.sets i) : ℝ) =
      ((dsSetInterTreeAux (dsGamma k N) subP R').map fun r => (∏ i, #(r.sets i) : ℝ)).sum := by
    have hnat := (dsSetInterTreeAux_sum_card (dsGamma k N) subP R').symm
    have hcast : ∀ Lsub : List (StructuredRectangle k N M (dsGamma k N)),
        ((Lsub.map fun r => ∏ i, #(r.sets i)).sum : ℝ) =
          (Lsub.map fun r => (∏ i, #(r.sets i) : ℝ)).sum := by
      intro Lsub; induction Lsub with
      | nil => simp
      | cons r Lsub ihL => simp [List.map_cons, List.sum_cons, ihL]
    rw [← hcast, ← hnat, Nat.cast_prod]
  have hdiff := dsChildRect_fixedCount R p Xb hsub idx
  have hcombine :
      ((∏ i, #(R'.sets i) : ℝ) * (q.coords.card : ℝ)) +
        ((dsSetInterTreeAux (dsGamma k N) subP R').map fun r => (∏ i, #(r.sets i) : ℝ) *
          ((∑ i : Fin k, ((Finset.univ \ r.unfixed i).card : ℝ)) -
            ∑ i : Fin k, ((Finset.univ \ R'.unfixed i).card : ℝ))).sum =
      ((dsSetInterTreeAux (dsGamma k N) subP R').map fun r => (∏ i, #(r.sets i) : ℝ) *
        ((∑ i : Fin k, ((Finset.univ \ r.unfixed i).card : ℝ)) -
          ∑ i : Fin k, ((Finset.univ \ R.unfixed i).card : ℝ))).sum := by
    rw [hsum_leaf]
    have haux : ∀ Lsub : List (StructuredRectangle k N M (dsGamma k N)),
        (Lsub.map fun r => (∏ i, #(r.sets i) : ℝ)).sum * (q.coords.card : ℝ) +
          (Lsub.map fun r => (∏ i, #(r.sets i) : ℝ) *
            ((∑ i : Fin k, ((Finset.univ \ r.unfixed i).card : ℝ)) -
              ∑ i : Fin k, ((Finset.univ \ R'.unfixed i).card : ℝ))).sum =
        (Lsub.map fun r => (∏ i, #(r.sets i) : ℝ) *
          ((∑ i : Fin k, ((Finset.univ \ r.unfixed i).card : ℝ)) -
            ∑ i : Fin k, ((Finset.univ \ R.unfixed i).card : ℝ))).sum := by
      intro Lsub; induction Lsub with
      | nil => simp
      | cons r Lsub ihL =>
          simp only [List.map_cons, List.sum_cons]
          have hpt : (∏ i, (#(r.sets i) : ℝ)) * (q.coords.card : ℝ) + (∏ i, (#(r.sets i) : ℝ)) *
              ((∑ i : Fin k, ((Finset.univ \ r.unfixed i).card : ℝ)) -
                ∑ i : Fin k, ((Finset.univ \ R'.unfixed i).card : ℝ)) =
              (∏ i, (#(r.sets i) : ℝ)) * ((∑ i : Fin k, ((Finset.univ \ r.unfixed i).card : ℝ)) -
                ∑ i : Fin k, ((Finset.univ \ R.unfixed i).card : ℝ)) := by
            rw [← mul_add, ← hdiff]; ring
          linarith
    exact haux _
  calc _ ≤ ((∏ i, #(R'.sets i) : ℝ) * (q.coords.card : ℝ)) * errF +
          errF * ((dsSetInterTreeAux (dsGamma k N) subP R').map fun r => (∏ i, #(r.sets i) : ℝ) *
            ((∑ i : Fin k, ((Finset.univ \ r.unfixed i).card : ℝ)) -
              ∑ i : Fin k, ((Finset.univ \ R'.unfixed i).card : ℝ))).sum := add_le_add h1 h2
    _ = errF * (((∏ i, #(R'.sets i) : ℝ) * (q.coords.card : ℝ)) +
          ((dsSetInterTreeAux (dsGamma k N) subP R').map fun r => (∏ i, #(r.sets i) : ℝ) *
            ((∑ i : Fin k, ((Finset.univ \ r.unfixed i).card : ℝ)) -
              ∑ i : Fin k, ((Finset.univ \ R'.unfixed i).card : ℝ))).sum) := by ring
    _ = errF * _ := by rw [hcombine]

private lemma freshBadSet_card_le {k N : ℕ} [NeZero N] (hk : 2 ≤ k) (hN : 2 ≤ N)
    {M : Fin k → ℕ} {α : Fin k → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hJ_card : ∀ i, (#(Finset.univ : Finset (Fin (M i))) : ℝ) ≤ c * (N : ℝ) ^ (1 - α i))
    (P : NIHProtocol (fun i => Fin (M i) → Fin N) (Fin N))
    (R : StructuredRectangle k N M (dsGamma k N)) :
    ((freshBadSet (dsSetInterTreeAux (dsGamma k N) P R) R).card : ℝ) ≤
      (Real.exp 1 * c ^ (k - 1) / (N : ℝ) ^ (∑ i : Fin k, α i -
        Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ α)) *
      ((dsSetInterTreeAux (dsGamma k N) P R).map fun r => (∏ i, #(r.sets i) : ℝ) *
        ((∑ i : Fin k, ((Finset.univ \ r.unfixed i).card : ℝ)) -
          ∑ i : Fin k, ((Finset.univ \ R.unfixed i).card : ℝ))).sum := by
  classical
  induction P generalizing R with
  | output z =>
      have h0 : freshBadSet (dsSetInterTreeAux (dsGamma k N) (.output z) R) R = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
        rw [freshBadSet, Finset.mem_filter] at hx
        obtain ⟨_, r, hr, _, a, ha, hnot⟩ := hx
        rw [dsSetInterTreeAux, List.mem_singleton] at hr; subst hr
        exact hnot ⟨0, by omega⟩ (ha ⟨0, by omega⟩)
      rw [h0, Finset.card_empty, Nat.cast_zero, dsSetInterTreeAux, List.map_singleton,
        List.sum_singleton, sub_self, mul_zero, mul_zero]
  | send p bit p0 p1 ih0 ih1 =>
      have hb0 := freshBadCount_branch_le hk hN hc hJ_card R p
        ((R.sets p).filter fun u => bit u = false) (Finset.filter_subset _ _) p0 ih0
      have hb1 := freshBadCount_branch_le hk hN hc hJ_card R p
        ((R.sets p).filter fun u => bit u = true) (Finset.filter_subset _ _) p1 ih1
      have hcov :
          freshBadSet (dsSetInterTreeAux (dsGamma k N) (.send p bit p0 p1) R) R ⊆
          freshBadSet ((List.finRange _).flatMap fun idx =>
            dsSetInterTreeAux (dsGamma k N) p0 (dsChildRect R p ((R.sets p).filter fun u => bit u =
              false)
              (Finset.filter_subset _ _) idx)) R ∪
          freshBadSet ((List.finRange _).flatMap fun idx =>
            dsSetInterTreeAux (dsGamma k N) p1 (dsChildRect R p ((R.sets p).filter fun u => bit u =
              true)
              (Finset.filter_subset _ _) idx)) R := by
        intro x hx; simp only [freshBadSet, Finset.mem_filter, Finset.mem_union] at hx ⊢
        obtain ⟨hxR, r, hr, hxr, a, har, hanot⟩ := hx
        dsimp only [dsSetInterTreeAux] at hr; rw [List.mem_append] at hr
        rcases hr with hr0 | hr1
        · left; exact ⟨hxR, r, hr0, hxr, a, har, hanot⟩
        · right; exact ⟨hxR, r, hr1, hxr, a, har, hanot⟩
      have htop : (#(freshBadSet (dsSetInterTreeAux (dsGamma k N) (.send p bit p0 p1) R) R) : ℝ) ≤
          (#(freshBadSet ((List.finRange _).flatMap fun idx =>
            dsSetInterTreeAux (dsGamma k N) p0 (dsChildRect R p ((R.sets p).filter fun u => bit u =
              false)
              (Finset.filter_subset _ _) idx)) R) : ℝ) +
          (#(freshBadSet ((List.finRange _).flatMap fun idx =>
            dsSetInterTreeAux (dsGamma k N) p1 (dsChildRect R p ((R.sets p).filter fun u => bit u =
              true)
              (Finset.filter_subset _ _) idx)) R) : ℝ) := by
        exact_mod_cast (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
      refine htop.trans ((add_le_add hb0 hb1).trans_eq ?_)
      simp only [dsSetInterTreeAux, List.map_append, List.sum_append, mul_add]

/-- **Lemma 17** (`paper.md`, line 363): under `SetInterParams k N α` and `M i = dist1Len k N α i`,
if `(P.depth : ℝ) ≤ 0.0001 * (N : ℝ) ^ (∑ i, α i - sup' α) / k`, then the `dsSetInterTree`
probability of bad leaf rectangles is at most `0.05`. -/
theorem lemma_17_bad_rect_prob_le {k N : ℕ} [NeZero N] {α : Fin k → ℝ}
    (hp : SetInterParams k N α)
    (P : NIHProtocol (fun i => Fin (dist1Len k N α i) → Fin N) (Fin N))
    (hdepth : (P.depth : ℝ) ≤ 0.0001 * (N : ℝ) ^
      (∑ i : Fin k, α i -
        Finset.univ.sup' ⟨⟨0, setInterParams_k_pos hp⟩, Finset.mem_univ _⟩ α) / k) :
    ((dsSetInterTree (dsGamma k N) (dsGamma_lt_one (by have := hp.hk; omega) hp.hN).le P).map
      fun r => if r.IsBad then (∏ i, #(r.sets i) : ℝ) else 0).sum /
      (∏ i : Fin k, (N : ℝ) ^ dist1Len k N α i) ≤ 0.05 := by
  classical
  have hk2 : 2 ≤ k := hp.hk
  let M := dist1Len k N α
  let hγ := (dsGamma_lt_one (by omega : 1 ≤ k) hp.hN).le
  let R0 : StructuredRectangle k N M (dsGamma k N) := rootStructuredRectangle M hγ
  let L := dsSetInterTree (dsGamma k N) hγ P
  set c : ℝ := 1 + 2.01 / (k : ℝ)
  have hbad_eq :
      (L.map fun r => if r.IsBad then (∏ i, #(r.sets i) : ℝ) else 0).sum =
        ((freshBadSet (dsSetInterTreeAux (dsGamma k N) P R0) R0).card : ℝ) := by
    have hsum_ind := dsSetInterTreeAux_sum_piFinset (dsGamma k N)
      (fun x => if ∃ r ∈ L, r.IsBad ∧ ∀ i, x i ∈ r.sets i then (1 : ℝ) else 0) P R0
    have hrhs_eq : (∑ x ∈ Fintype.piFinset R0.sets,
        if ∃ r ∈ L, r.IsBad ∧ ∀ i, x i ∈ r.sets i then (1 : ℝ) else 0) =
        ((freshBadSet (dsSetInterTreeAux (dsGamma k N) P R0) R0).card : ℝ) := by
      rw [freshBadSet, Finset.sum_boole]
      congr 2; ext x; simp only [Finset.mem_filter, Fintype.mem_piFinset]
      refine and_congr_right fun _ => ?_
      have hfix0 : ∀ i, R0.fixedSet i = ∅ := fun i => rootStructuredRectangle_fixedSet M hγ i
      simp only [hfix0, Finset.notMem_empty, not_false_eq_true, implies_true, and_true,
        StructuredRectangle.isBad_iff, L, dsSetInterTree]
      exact exists_congr fun r => and_congr_right fun _ => and_comm
    rw [← hrhs_eq, ← hsum_ind]
    have hpw := dsSetInterTreeAux_pairwise_disjoint (dsGamma k N) P R0
    have hlist : ∀ Lsub : List (StructuredRectangle k N M (dsGamma k N)),
        (∀ r ∈ Lsub, r ∈ L) → (∀ r ∈ Lsub, ∀ r' ∈ L, r ≠ r' →
          Disjoint (Fintype.piFinset r.sets) (Fintype.piFinset r'.sets)) →
        (Lsub.map fun r => if r.IsBad then (∏ i, #(r.sets i) : ℝ) else 0).sum =
        (Lsub.map fun r => ∑ x ∈ Fintype.piFinset r.sets,
          if ∃ r' ∈ L, r'.IsBad ∧ ∀ i, x i ∈ r'.sets i then (1 : ℝ) else 0).sum := by
      intro Lsub hsub hdisj; induction Lsub with
      | nil => simp
      | cons r Lsub ih =>
          simp only [List.map_cons, List.sum_cons]
          have hr_eq : (if r.IsBad then (∏ i, #(r.sets i) : ℝ) else 0) =
              ∑ x ∈ Fintype.piFinset r.sets,
                if ∃ r' ∈ L, r'.IsBad ∧ ∀ i, x i ∈ r'.sets i then (1 : ℝ) else 0 := by
            by_cases hbad : r.IsBad
            · simp only [hbad, ↓reduceIte]
              rw [Finset.sum_congr rfl fun x hx => ite_eq_left_iff.mpr fun hnot =>
                absurd ⟨r, hsub r (by simp), hbad, Fintype.mem_piFinset.mp hx⟩ hnot]
              simp [Fintype.card_piFinset]
            · simp only [hbad, ↓reduceIte]; symm; refine Finset.sum_eq_zero fun x hx => ?_
              have hnot : ¬ ∃ r' ∈ L, r'.IsBad ∧ ∀ i, x i ∈ r'.sets i := by
                rintro ⟨r', hr', hbad', hxr'⟩
                exact Finset.disjoint_left.mp
                  (hdisj r (by simp) r' hr' fun heq => hbad (heq ▸ hbad')) hx
                  (Fintype.mem_piFinset.mpr hxr')
              simp [hnot]
          rw [hr_eq, ih (fun s hs => hsub s (by simp [hs])) (fun s hs => hdisj s (by simp [hs]))]
    refine hlist L (fun _ h => h) fun r hr r' hr' hne => ?_
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr'
    rcases lt_or_gt_of_ne (fun h : i = j => hne (by subst h; rfl)) with hlt | hgt
    · exact List.pairwise_iff_getElem.mp hpw i j hi hj hlt
    · exact (List.pairwise_iff_getElem.mp hpw j i hj hi hgt).symm
  have hfresh := freshBadSet_card_le hp.hk hp.hN (by positivity : 0 ≤ c)
    (fun i => by simpa [M] using setInterParams_dist1Len_le hp i) P R0
  have hfix0 : (∑ i : Fin k, ((Finset.univ \ R0.unfixed i).card : ℝ)) = 0 := by
    simp [R0, rootStructuredRectangle_unfixed]
  simp only [hfix0, sub_zero] at hfresh
  have hexp_fixed := dsSetInterTree_expected_fixed_le (setInterParams_k_pos hp) hp.hN P
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (setInterParams_k_pos hp)
  have hc_pow : c ^ (k - 1) ≤ Real.exp 2.01 := by
    have h1 : c ≤ Real.exp (2.01 / (k : ℝ)) := by
      dsimp only [c]; linarith [Real.add_one_le_exp (2.01 / (k : ℝ))]
    calc c ^ (k - 1) ≤ (Real.exp (2.01 / (k : ℝ))) ^ (k - 1) :=
          pow_le_pow_left₀ (by positivity) h1 _
      _ = Real.exp ((k - 1 : ℕ) * (2.01 / (k : ℝ))) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp 2.01 := Real.exp_le_exp.mpr (by
          have hle : ((k - 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k 1
          calc ((k - 1 : ℕ) : ℝ) * (2.01 / (k : ℝ)) ≤ (k : ℝ) * (2.01 / (k : ℝ)) :=
                mul_le_mul_of_nonneg_right hle (by positivity)
            _ = 2.01 := by field_simp [hkpos.ne'])
  have hexp301 : Real.exp 3.01 < 20.4 := by
    have h1 : (0.99 : ℝ) ≤ Real.exp (-0.01 : ℝ) := by linarith [Real.add_one_le_exp (-0.01 : ℝ)]
    have hexp01 : Real.exp (0.01 : ℝ) ≤ 1 / 0.99 := by
      rw [show (0.01 : ℝ) =
        -(-0.01) by ring, Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) h1
    have hcube : (Real.exp 1) ^ 3 < (2.7182818286 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)
    have hexp_3 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [show (3.01 : ℝ) = 3 + 0.01 by norm_num, Real.exp_add, hexp_3]
    nlinarith [Real.exp_pos (0.01 : ℝ)]
  have hconst_le : Real.exp 1 * c ^ (k - 1) * (10 * (Real.log 2 + 1) * 0.0001) ≤ 0.05 := by
    have hexp_comb : Real.exp 1 * c ^ (k - 1) ≤ Real.exp 3.01 := by
      calc Real.exp 1 * c ^ (k - 1) ≤ Real.exp 1 * Real.exp 2.01 :=
            mul_le_mul_of_nonneg_left hc_pow (Real.exp_pos _).le
        _ = Real.exp 3.01 := by rw [← Real.exp_add]; norm_num
    have hlog2 := Real.log_two_lt_d9
    nlinarith [Real.exp_pos 1, Real.log_pos one_lt_two]
  have hprod_pos : (0 : ℝ) < ∏ i : Fin k, (N : ℝ) ^ M i :=
    Finset.prod_pos fun i _ => pow_pos (Nat.cast_pos.mpr (by have := hp.hN; omega)) _
  have hN_pow_pos : (0 : ℝ) < (N : ℝ) ^ (∑ i : Fin k, α i -
      Finset.univ.sup' ⟨⟨0, setInterParams_k_pos hp⟩, Finset.mem_univ _⟩ α) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by have := hp.hN; omega)) _
  change (L.map fun r => if r.IsBad then (∏ i, #(r.sets i) : ℝ) else 0).sum /
      (∏ i : Fin k, (N : ℝ) ^ M i) ≤ 0.05
  rw [hbad_eq, div_le_iff₀ hprod_pos]
  calc (#(freshBadSet (dsSetInterTreeAux (dsGamma k N) P R0) R0) : ℝ)
      ≤ (Real.exp 1 * c ^ (k - 1) / (N : ℝ) ^ (∑ i : Fin k, α i -
          Finset.univ.sup' ⟨⟨0, setInterParams_k_pos hp⟩, Finset.mem_univ _⟩ α)) *
          ((∏ i : Fin k, (N : ℝ) ^ M i) * (10 * (k : ℝ) * (Real.log 2 + 1) * (P.depth : ℝ))) :=
        hfresh.trans (mul_le_mul_of_nonneg_left hexp_fixed (by positivity))
    _ ≤ (Real.exp 1 * c ^ (k - 1) / (N : ℝ) ^ (∑ i : Fin k, α i -
          Finset.univ.sup' ⟨⟨0, setInterParams_k_pos hp⟩, Finset.mem_univ _⟩ α)) *
          ((∏ i : Fin k, (N : ℝ) ^ M i) * (10 * (k : ℝ) * (Real.log 2 + 1) *
            (0.0001 * (N : ℝ) ^ (∑ i : Fin k, α i -
              Finset.univ.sup' ⟨⟨0, setInterParams_k_pos hp⟩, Finset.mem_univ _⟩ α) / k))) := by
        gcongr
    _ = (∏ i : Fin k, (N : ℝ) ^ M i) *
          (Real.exp 1 * c ^ (k - 1) * (10 * (Real.log 2 + 1) * 0.0001)) := by
        field_simp [hN_pow_pos.ne', hkpos.ne']
    _ ≤ (∏ i : Fin k, (N : ℝ) ^ M i) * 0.05 := mul_le_mul_of_nonneg_left hconst_le hprod_pos.le
    _ = 0.05 * (∏ i : Fin k, (N : ℝ) ^ M i) := by ring

/-- **Lemma 18** (`paper.md`, line 367): on any good structured rectangle `R`, for any `a : Fin N`,
the fraction of inputs in `R` hitting `a` in every coordinate is at most `0.05`. -/
theorem lemma_18_good_rect_acc_le {k N : ℕ} [NeZero N] {α : Fin k → ℝ}
    (hp : SetInterParams k N α)
    (R : StructuredRectangle k N (dist1Len k N α) (dsGamma k N))
    (hgood : R.IsGood) (a : Fin N) :
    (#((Fintype.piFinset R.sets).filter fun x =>
        setInterRel (fun i => vecToFinset (x i)) a) : ℝ) /
      (∏ i : Fin k, #(R.sets i) : ℝ) ≤ 0.05 := by
  classical
  obtain ⟨i, hi_not⟩ := (StructuredRectangle.isGood_iff_forall_not R).mp hgood a
  have hsub :
      (Fintype.piFinset R.sets).filter (fun x => setInterRel (fun j => vecToFinset (x j)) a) ⊆
      (Fintype.piFinset R.sets).filter (fun x => ∃ j ∈ R.unfixed i, x i j = a) := by
    intro x hx
    simp only [Finset.mem_filter, Fintype.mem_piFinset, setInterRel_iff,
      mem_vecToFinset] at hx ⊢
    refine ⟨hx.1, ?_⟩
    obtain ⟨j, hj⟩ := hx.2 i
    refine ⟨j, ?_, hj⟩
    by_contra hj_unfix
    exact hi_not ((StructuredRectangle.mem_fixedSet_iff R i a).mpr
      ⟨j, hj_unfix, (R.fixed_outside i (x i) (hx.1 i) j hj_unfix).symm.trans hj⟩)
  have hfilt_eq :
      (Fintype.piFinset R.sets).filter (fun x => ∃ j ∈ R.unfixed i, x i j = a) =
        Fintype.piFinset (Function.update R.sets i
          ((R.sets i).filter fun xi => ∃ j ∈ R.unfixed i, xi j = a)) := by
    ext x; simp only [Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun ⟨hx1, hx2⟩ i' => ?_, fun hx => ⟨fun i' => ?_, ?_⟩⟩
    · by_cases hi' : i' = i
      · subst hi'; simpa [Function.update_self] using ⟨hx1 i', hx2⟩
      · simpa [Function.update_of_ne hi'] using hx1 i'
    · by_cases hi' : i' = i
      · subst hi'; have :=
        hx i'; simp only [Function.update_self, Finset.mem_filter] at this; exact this.1
      · simpa [Function.update_of_ne hi'] using hx i'
    · have := hx i; simp only [Function.update_self, Finset.mem_filter] at this; exact this.2
  have hcard_le : (#((Fintype.piFinset R.sets).filter fun x =>
      setInterRel (fun j => vecToFinset (x j)) a) : ℝ) ≤
      (#((R.sets i).filter fun xi => ∃ j ∈ R.unfixed i, xi j = a) : ℝ) *
        ∏ j ∈ Finset.univ.erase i, (#(R.sets j) : ℝ) := by
    have hc := Finset.card_le_card hsub
    rw [hfilt_eq, Fintype.card_piFinset, prod_update_card_eq] at hc
    exact_mod_cast hc
  have hprod_eq : (∏ j : Fin k, (#(R.sets j) : ℝ)) =
      (#(R.sets i) : ℝ) * ∏ j ∈ Finset.univ.erase i, (#(R.sets j) : ℝ) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun j => (#(R.sets j) : ℝ)) (Finset.mem_univ i)]
  have hrest_pos : 0 < ∏ j ∈ Finset.univ.erase i, (#(R.sets j) : ℝ) :=
    Finset.prod_pos fun j _ => Nat.cast_pos.mpr (Finset.card_pos.mpr (R.sets_nonempty j))
  have hRi_pos : (0 : ℝ) < #(R.sets i) := Nat.cast_pos.mpr (Finset.card_pos.mpr (R.sets_nonempty i))
  have hdiv_le : (#((Fintype.piFinset R.sets).filter fun x =>
      setInterRel (fun j => vecToFinset (x j)) a) : ℝ) / (∏ j : Fin k, #(R.sets j) : ℝ) ≤
      (#((R.sets i).filter fun xi => ∃ j ∈ R.unfixed i, xi j = a) : ℝ) / #(R.sets i) := by
    rw [hprod_eq, div_le_div_iff₀ (mul_pos hRi_pos hrest_pos) hRi_pos]; nlinarith
  have hhit := dense_single_party_hit_le (by have := hp.hk; omega) hp.hN (R.sets_nonempty i)
    (R.dense i) a
  have hJ_le : (#(R.unfixed i) : ℝ) ≤ (1 + 2.01 / (k : ℝ)) * (N : ℝ) ^ (1 - α i) :=
    (show (#(R.unfixed i) : ℝ) ≤ dist1Len k N α i by
      exact_mod_cast (Finset.card_le_univ (R.unfixed i)).trans_eq (Fintype.card_fin _)).trans
      (setInterParams_dist1Len_le hp i)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by have := hp.hN; omega)
  have hJ_div : (#(R.unfixed i) : ℝ) / N ≤ (1 + 2.01 / (k : ℝ)) * (N : ℝ) ^ (-α i) := by
    rw [div_le_iff₀ hNpos]
    calc (#(R.unfixed i) : ℝ) ≤ (1 + 2.01 / (k : ℝ)) * (N : ℝ) ^ (1 - α i) := hJ_le
      _ = (1 + 2.01 / (k : ℝ)) * ((N : ℝ) ^ (-α i) * N) := by
          congr 1; rw [show (1 - α i : ℝ) = -α i + 1 by ring, Real.rpow_add hNpos, Real.rpow_one]
      _ = (1 + 2.01 / (k : ℝ)) * (N : ℝ) ^ (-α i) * N := by ring
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hp.hk
  have h12 : (1 + 2.01 / (k : ℝ)) ≤ 2.005 := by
    linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤
      2.01) (by norm_num : (0 : ℝ) < 2) hk2]
  have h11 : (1 + 1 / (k : ℝ)) ≤ 1.5 := by
    linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 2) hk2]
  have hN_neg : (N : ℝ) ^ (-α i) ≤ 1 / 400 := by
    rw [Real.rpow_neg hNpos.le,
      one_div]; exact inv_anti₀ (by norm_num) (setInterParams_rpow_alpha_ge hp i)
  calc _ ≤ (#((R.sets i).filter fun xi => ∃ j ∈ R.unfixed i, xi j = a) : ℝ) / #(R.sets i) := hdiv_le
    _ ≤ (#(R.unfixed i) : ℝ) / N * (1 + 1 / (k : ℝ)) := hhit
    _ ≤ (1 + 2.01 / (k : ℝ)) * (N : ℝ) ^ (-α i) * (1 + 1 / (k : ℝ)) :=
        mul_le_mul_of_nonneg_right hJ_div (by positivity)
    _ ≤ 2.005 * (1 / 400) * 1.5 := by gcongr
    _ ≤ 0.05 := by norm_num

end Papers.lipics_ccc_2025_33
