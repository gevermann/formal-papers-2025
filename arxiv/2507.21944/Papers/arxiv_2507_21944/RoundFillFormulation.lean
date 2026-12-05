module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Concepción Domínguez, Juan de Dios
   Jaime-Alcántara, "Stable formulations for the Capacitated Facility Location Problem with
   Customer Preferences", arXiv:2507.21944 (arXiv:2507.21944v1),
   https://arxiv.org/abs/2507.21944. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_21944.Defs

import PaperLib.Optimization.IntegerProgramming.RowPartitionTU
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Round-Indexed Fill-Order Relaxation and TU Integrality

Extracts the shared combinatorial and totally unimodular (TU) polyhedral machinery used
by `(CFLCP)_CC^R` and `(CHA)_PO^R` in Section 6 of Domínguez and Jaime-Alcántara (*Stable
formulations for the Capacitated Facility Location Problem with Customer Preferences*,
`arXiv:2507.21944v1`):
- Helpers: `colSum_assignIndicator`, `existsUnique_of_sum_binary_eq_one`, `sum_binary_nat`,
  `sum_binary_eq_zero_or_one`, `sum_u_le_one`, `cyclicCoalitionStable_of_no_perm`.
- Round indicators: `roundIndicator`, `roundIndicator_def`, `roundIndicator_apply`,
  `roundIndicator_binary`, `roundIndicator_sum_r`, `roundIndicator_sum_j`, `roundIndicator_r0`,
  `roundIndicator_rs`, `roundIndicator_prefFull_le`.
- Relaxation & TU integrality: `RoundPrefRelaxed`, `roundPrefRelaxed_def`, `roundPrefRelaxed_iff`,
  `exists_binary_min_roundPref_box`, `round_prefFull_contra`, `roundIndicator_roundPrefRelaxed`.

## Source correspondence

`CFLP_with_preferences-FINAL.tex`, Section 6 (`L612-662`).
## Formalization notes: None.
-/

public section

namespace Papers.arxiv_2507_21944

open Optimization
open scoped Matrix

lemma colSum_assignIndicator {I J : Type*} [Fintype I] [DecidableEq J]
    {assign : I → J} {x : I → J → ℝ} (hassign : assignIndicator assign = x) (j : J) :
    ∑ i, x i j = ((Finset.univ.filter fun i : I ↦ assign i = j).card : ℝ) := by
  rw [← hassign]; simp [assignIndicator_apply, Finset.sum_boole]

lemma existsUnique_of_sum_binary_eq_one {α : Type*} (S : Finset α) {f : α → ℝ}
    (hf : ∀ a ∈ S, IsBinary (f a)) (hsum : ∑ a ∈ S, f a = 1) :
    ∃ a ∈ S, f a = 1 ∧ ∀ b ∈ S, b ≠ a → f b = 0 := by
  classical
  obtain ⟨a, haS, ha1⟩ : ∃ a ∈ S, f a = 1 := by_contra fun h ↦ by
    push Not at h; linarith [Finset.sum_eq_zero fun a ha ↦ (hf a ha).resolve_right (h a ha)]
  refine ⟨a, haS, ha1, fun b hbS hne ↦ (hf b hbS).elim id fun hb1 ↦ False.elim ?_⟩
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (by simp [Finset.insert_subset_iff,
    haS, hbS] : ({a, b} : Finset α) ⊆ S) fun x hx _ ↦ (hf x hx).nonneg
  rw [Finset.sum_pair hne.symm, ha1, hb1] at hle; linarith

lemma sum_binary_nat {α : Type*} (S : Finset α) {f : α → ℝ}
    (hf : ∀ a ∈ S, IsBinary (f a)) : ∃ n : ℕ, (n : ℝ) = ∑ a ∈ S, f a := by
  classical
  refine ⟨∑ a ∈ S, if f a = 1 then 1 else 0, ?_⟩
  push_cast; exact Finset.sum_congr rfl fun a ha ↦ (hf a ha).elim (by simp [·]) (by simp [·])

lemma sum_binary_eq_zero_or_one {α : Type*} (S : Finset α) {f : α → ℝ}
    (hf : ∀ a ∈ S, IsBinary (f a)) (hle : ∑ a ∈ S, f a ≤ 1) :
    (∑ a ∈ S, f a) = 0 ∨ (∑ a ∈ S, f a) = 1 := by
  obtain ⟨n, hn⟩ := sum_binary_nat S hf; have h1 : n ≤ 1 := by exact_mod_cast hn.symm ▸ hle
  rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> [left; right] <;> simp [← hn]

lemma sum_u_le_one {J : Type*} [Fintype J] {u : J → Fin (Fintype.card J) → ℝ}
    (h0 : ∀ r : Fin (Fintype.card J), r.1 = 0 → ∑ j, u j r ≤ 1)
    (hs : ∀ r : Fin (Fintype.card J), 0 < r.1 → ∑ j, u j r ≤
      ∑ j, u j ⟨r.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.2⟩) :
    ∀ r : Fin (Fintype.card J), ∑ j, u j r ≤ 1 := fun ⟨k, hk⟩ ↦ by
  induction k with
  | zero => exact h0 ⟨0, hk⟩ rfl
  | succ k ih => exact (hs ⟨k + 1, hk⟩ k.succ_pos).trans (by simpa using ih (Nat.lt_of_succ_lt hk))

lemma cyclicCoalitionStable_of_no_perm {I J : Type*} [Fintype I] [DecidableEq J]
    {c : J → ℕ} {pref : I → LinearOrder J} {y : J → ℝ} {assign : I → J}
    (hcust : IsCustomerStable c pref (fun j ↦ y j = 1) assign)
    (hno : ∀ S : Finset I, S.Nonempty → ∀ γ : Equiv.Perm S,
      (∀ i : S, (pref i.1).lt (assign (γ i).1) (assign i.1)) → False) :
    IsCyclicCoalitionStable c pref (fun j ↦ y j = 1) assign := by
  classical
  refine isCyclicCoalitionStable_iff.mpr ⟨isPairwiseStable_iff.mpr ⟨hcust, fun i₁ i₂ hpair ↦ ?_⟩,
    fun S hS ↦ let ⟨_, γ, hγ⟩ := isBlockingSet_iff.mp hS
      hno S (Finset.card_pos.mp (by omega)) γ hγ⟩
  obtain ⟨-, hlt₁, hlt₂⟩ := isBlockingPair_iff.mp hpair
  refine hno {i₁, i₂} ⟨i₁, by simp⟩ (Equiv.swap ⟨i₁, by simp⟩ ⟨i₂, by simp⟩) fun ⟨i, hi⟩ ↦ ?_
  rcases Finset.mem_insert.mp hi with rfl | hi
  exacts [by simp [Equiv.swap_apply_left, hlt₁],
    by rcases Finset.mem_singleton.mp hi with rfl; simp [Equiv.swap_apply_right, hlt₂]]

section RoundInd

variable {J : Type*} [Fintype J] [DecidableEq J] (J_full : Finset J)
  (σ : J_full ≃ Fin (Fintype.card J_full))

/-- Round-indicator matrix `u j r ∈ {0, 1}` recording the fill round `σ ⟨j, hj⟩` of each
saturated plant `j ∈ J_full` and `0` outside `J_full`. -/
noncomputable def roundIndicator : J → Fin (Fintype.card J) → ℝ :=
  fun j r ↦ if h : j ∈ J_full then (if (σ ⟨j, h⟩).1 = r.1 then 1 else 0) else 0

lemma roundIndicator_def : roundIndicator J_full σ =
    fun j r ↦ if h : j ∈ J_full then (if (σ ⟨j, h⟩).1 = r.1 then 1 else 0) else 0 := by rfl

@[simp, grind =]
lemma roundIndicator_apply (j : J) (r : Fin (Fintype.card J)) :
    roundIndicator J_full σ j r =
      if h : j ∈ J_full then (if (σ ⟨j, h⟩).1 = r.1 then 1 else 0) else 0 := by rfl

lemma roundIndicator_binary (j : J) : IsBinaryVec (roundIndicator J_full σ j) := fun r ↦ by
  rw [roundIndicator_apply]; split_ifs; exacts [isBinary_one, isBinary_zero, isBinary_zero]

lemma roundIndicator_sum_r (j : J) :
    ∑ r, roundIndicator J_full σ j r = if j ∈ J_full then 1 else 0 := by
  split_ifs with hj
  · rw [Finset.sum_eq_single (Fin.castLE (Fintype.card_subtype_le _) (σ ⟨j, hj⟩)) (fun r _ hne ↦ by
      simp [hj, show (σ ⟨j, hj⟩).1 ≠ r.1 from fun h ↦ hne (Fin.ext h.symm)])
      fun hm ↦ absurd (Finset.mem_univ _) hm]; simp [hj]
  · simp [hj]

lemma roundIndicator_sum_j (r : Fin (Fintype.card J)) :
    ∑ j, roundIndicator J_full σ j r = if r.1 < Fintype.card J_full then 1 else 0 := by
  split_ifs with hr
  · rw [Finset.sum_eq_single (σ.symm ⟨r.1, hr⟩).1 (fun j _ hne ↦ by
      rw [roundIndicator_apply]; split_ifs with hj heq
      exacts [absurd (congrArg Subtype.val <| σ.injective (Fin.ext <|
        heq.trans (congrArg Fin.val (σ.apply_symm_apply ⟨r.1, hr⟩)).symm)) hne, rfl, rfl])
      fun hm ↦ absurd (Finset.mem_univ _) hm]; simp [(σ.symm ⟨r.1, hr⟩).2]
  · exact Finset.sum_eq_zero fun j _ ↦ by
      rw [roundIndicator_apply]; split_ifs with hj heq
      exacts [absurd (heq ▸ (σ ⟨j, hj⟩).2) hr, rfl, rfl]

lemma roundIndicator_r0 (r : Fin (Fintype.card J)) (_ : r.1 = 0) :
    ∑ j, roundIndicator J_full σ j r ≤ 1 := by rw [roundIndicator_sum_j]; split_ifs <;> norm_num

lemma roundIndicator_rs (r : Fin (Fintype.card J)) (_ : 0 < r.1) :
    ∑ j, roundIndicator J_full σ j r ≤ ∑ j, roundIndicator J_full σ j ⟨r.1 - 1,
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.2⟩ := by
  rw [roundIndicator_sum_j, roundIndicator_sum_j]; split_ifs with h1 h2 <;>
    [exact le_rfl; exact absurd (by dsimp at *; omega) h2; exact zero_le_one; exact le_rfl]

end RoundInd

lemma roundIndicator_prefFull_le {I J : Type*} [Fintype J] [DecidableEq J]
    (pref : I → LinearOrder J) (J_full : Finset J) (σ : J_full ≃ Fin (Fintype.card J_full))
    {y : J → ℝ} {x : I → J → ℝ} (hxbin : ∀ i, IsBinaryVec (x i)) (hopen : ∀ i j, x i j ≤ y j)
    (hy_nn : ∀ j, 0 ≤ y j) (hfull_open : ∀ j ∈ J_full, y j = 1)
    (hmono : ∀ i j (hj : j ∈ J_full) j' (hj' : j' ∈ J_full),
      x i j = 1 → (pref i).lt j' j → σ ⟨j', hj'⟩ < σ ⟨j, hj⟩) :
    ∀ i j r, x i j + ∑ r' ∈ Finset.Iio r, roundIndicator J_full σ j r' +
      (let _ := pref i; ∑ j' with j' < j, roundIndicator J_full σ j' r) ≤ 1 + y j := by
  classical
  intro i j r; let u := roundIndicator J_full σ
  have hu_nn (j' r') : 0 ≤ u j' r' := (roundIndicator_binary J_full σ j' r').nonneg
  have hsum_r : ∑ r' ∈ Finset.Iio r, u j r' ≤ y j := (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ _) fun _ _ _ ↦ hu_nn j _).trans
    (by rw [roundIndicator_sum_r]; split_ifs with hj; exacts [(hfull_open j hj).symm.le, hy_nn j])
  have hsum_j : (let _ := pref i; ∑ j' with j' < j, u j' r) ≤ 1 := by
    let _ := pref i; exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ ↦ hu_nn _ r).trans (by rw [roundIndicator_sum_j]; split_ifs <;> norm_num)
  by_contra hgt; push Not at hgt
  have hx1 : x i j = 1 := (hxbin i j).resolve_left (ne_of_gt (by linarith [hopen i j]))
  obtain ⟨r₀, hr₀, hr₀_nz⟩ : ∃ r₀ ∈ Finset.Iio r, u j r₀ ≠ 0 := by_contra fun h ↦ by
    push Not at h; linarith [hsum_j, Finset.sum_eq_zero h, hopen i j]
  obtain ⟨j', hj', hj'_nz⟩ : ∃ j' ∈ (let _ := pref i; Finset.univ.filter (· < j)), u j' r ≠ 0 :=
    by_contra fun h ↦ by push Not at h; linarith [hsum_r, Finset.sum_eq_zero h]
  simp only [u, roundIndicator_apply] at hr₀_nz hj'_nz
  split_ifs at hr₀_nz with hj_full _ <;> try exact absurd rfl hr₀_nz
  split_ifs at hj'_nz with hj'_full _ <;> try exact absurd rfl hj'_nz
  have := hmono i j hj_full j' hj'_full hx1 (Finset.mem_filter.mp hj').2
  have := Fin.lt_def.mp (Finset.mem_Iio.mp hr₀); omega

section RoundPref

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Shared LP relaxation constraints for `(y, u, x)` over round-indexed fill indicators `u` and
assignment variables `x`, parameterized by `requireRowEq` (`true` for full customer assignment in
CFLCP, `false` for partial matching in CHA). -/
def RoundPrefRelaxed (requireRowEq : Bool) (c : J → ℕ) (pref : I → LinearOrder J)
    (y : J → ℝ) (u : J → Fin (Fintype.card J) → ℝ) (x : I → J → ℝ) : Prop :=
  (∀ i j, 0 ≤ x i j ∧ x i j ≤ 1) ∧ (∀ i, if requireRowEq then ∑ j, x i j = 1 else ∑ j, x i j ≤ 1) ∧
    (∀ i j, x i j ≤ y j) ∧ (∀ j, ∑ i, x i j ≤ ((c j : ℝ) - 1) * y j + ∑ r, u j r) ∧
    (∀ j, (c j : ℝ) * ∑ r, u j r ≤ ∑ i, x i j) ∧ (∀ i j r, x i j + ∑ r' ∈ Finset.Iio r, u j r' +
      (let _ := pref i; ∑ j' with j' < j, u j' r) ≤ 1 + y j) ∧
    ∀ i j, y j - ∑ r, u j r ≤ (let _ := pref i; ∑ j' with j' ≤ j, x i j')

lemma roundPrefRelaxed_def (requireRowEq : Bool) (c : J → ℕ) (pref : I → LinearOrder J)
    (y : J → ℝ) (u : J → Fin (Fintype.card J) → ℝ) (x : I → J → ℝ) :
    RoundPrefRelaxed requireRowEq c pref y u x = ((∀ i j, 0 ≤ x i j ∧ x i j ≤ 1) ∧
      (∀ i, if requireRowEq then ∑ j, x i j = 1 else ∑ j, x i j ≤ 1) ∧ (∀ i j, x i j ≤ y j) ∧
      (∀ j, ∑ i, x i j ≤ ((c j : ℝ) - 1) * y j + ∑ r, u j r) ∧
      (∀ j, (c j : ℝ) * ∑ r, u j r ≤ ∑ i, x i j) ∧ (∀ i j r, x i j + ∑ r' ∈ Finset.Iio r,
        u j r' + (let _ := pref i; ∑ j' with j' < j, u j' r) ≤ 1 + y j) ∧
      ∀ i j, y j - ∑ r, u j r ≤ (let _ := pref i; ∑ j' with j' ≤ j, x i j')) := by rfl

@[simp, grind =]
lemma roundPrefRelaxed_iff {requireRowEq : Bool} {c : J → ℕ} {pref : I → LinearOrder J}
    {y : J → ℝ} {u : J → Fin (Fintype.card J) → ℝ} {x : I → J → ℝ} :
    RoundPrefRelaxed requireRowEq c pref y u x ↔ (∀ i j, 0 ≤ x i j ∧ x i j ≤ 1) ∧
      (∀ i, if requireRowEq then ∑ j, x i j = 1 else ∑ j, x i j ≤ 1) ∧ (∀ i j, x i j ≤ y j) ∧
      (∀ j, ∑ i, x i j ≤ ((c j : ℝ) - 1) * y j + ∑ r, u j r) ∧
      (∀ j, (c j : ℝ) * ∑ r, u j r ≤ ∑ i, x i j) ∧ (∀ i j r, x i j + ∑ r' ∈ Finset.Iio r,
        u j r' + (let _ := pref i; ∑ j' with j' < j, u j' r) ≤ 1 + y j) ∧
      ∀ i j, y j - ∑ r, u j r ≤ (let _ := pref i; ∑ j' with j' ≤ j, x i j') := Iff.rfl

/-- Total-unimodularity integrality theorem for `RoundPrefRelaxed`: for fixed binary `(y, u)`
with `∑ r, u j r ≤ y j` and `∑ j, u j r ≤ 1`, the feasible polytope in `x` reduces to a box
intersection with a row-partitioned (bipartite node-edge incidence) TU matrix, so any nonempty
relaxation attains its linear minimum at a binary matrix `x`. -/
lemma exists_binary_min_roundPref_box (requireRowEq : Bool) (c : J → ℕ)
    (pref : I → LinearOrder J) {y : J → ℝ} {u : J → Fin (Fintype.card J) → ℝ}
    (hy : IsBinaryVec y) (hu : ∀ j, IsBinaryVec (u j)) (hu_open : ∀ j, ∑ r, u j r ≤ y j)
    (hu_row : ∀ r : Fin (Fintype.card J), ∑ j, u j r ≤ 1)
    (hne : ∃ x₀ : I → J → ℝ, RoundPrefRelaxed requireRowEq c pref y u x₀) (cost : I → J → ℝ) :
    ∃ x : I → J → ℝ, (∀ i, IsBinaryVec (x i)) ∧ RoundPrefRelaxed requireRowEq c pref y u x ∧
      ∀ x' : I → J → ℝ, RoundPrefRelaxed requireRowEq c pref y u x' →
        (∑ i, ∑ j, cost i j * x i j) ≤ ∑ i, ∑ j, cost i j * x' i j := by
  classical
  choose uN huN_cast using fun j ↦ sum_binary_nat Finset.univ (fun r _ ↦ hu j r)
  have huN_le (j) : uN j ≤ 1 := by
    exact_mod_cast (huN_cast j).symm ▸ (hu_open j).trans (hy j).le_one
  let J₂ : Finset J := Finset.univ.filter fun j ↦ y j = 1 ∧ uN j = 0
  let fav (i) (hJ₂ : J₂.Nonempty) : J := let _ := pref i; J₂.min' hJ₂
  let cond (i : I) (j : J) : Prop := y j = 1 ∧
    (∀ hJ₂ : J₂.Nonempty, (pref i).le j (fav i hJ₂)) ∧ ∀ r : Fin (Fintype.card J),
      ¬ (∑ r' ∈ Finset.Iio r, u j r' = 1 ∧ (let _ := pref i; ∑ j' with j' < j, u j' r) = 1)
  let u_box : I × J → ℤ := fun e ↦ if cond e.1 e.2 then 1 else 0
  let b₁ : I ⊕ J → ℤ := Sum.elim (fun _ ↦ if requireRowEq = true ∨ J₂.Nonempty then 1 else 0)
    (fun j ↦ if uN j = 1 then (c j : ℤ) else 0)
  let b₂ : I ⊕ J → ℤ :=
    Sum.elim (fun _ ↦ 1) (fun j ↦ (if y j = 1 then (c j : ℤ) - 1 else 0) + (uN j : ℤ))
  let A₁ : Matrix I (I × J) ℤ := Matrix.of fun i e ↦ if i = e.1 then 1 else 0
  let A₂ : Matrix J (I × J) ℤ := Matrix.of fun j e ↦ if j = e.2 then 1 else 0
  let A : Matrix (I ⊕ J) (I × J) ℤ := Matrix.fromRows A₁ A₂
  have hA_TU : A.IsTotallyUnimodular := Matrix.isTotallyUnimodular_fromRows_of_colUnique
    (fun _ _ ↦ by dsimp [A₁]; split_ifs <;> norm_num)
      (fun _ _ ↦ by dsimp [A₂]; split_ifs <;> norm_num)
    (fun _ _ _ h₁ h₂ ↦ by dsimp [A₁] at h₁ h₂; split_ifs at h₁ h₂ <;> simp_all)
    (fun _ _ _ h₁ h₂ ↦ by dsimp [A₂] at h₁ h₂; split_ifs at h₁ h₂ <;> simp_all)
  have hmul_row (v : I × J → ℝ) (i : I) :
      (A.map (Int.cast : ℤ → ℝ) *ᵥ v) (Sum.inl i) = ∑ j : J, v (i, j) := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]; simp [A, A₁, apply_ite]
  have hmul_col (v : I × J → ℝ) (j : J) :
      (A.map (Int.cast : ℤ → ℝ) *ᵥ v) (Sum.inr j) = ∑ i : I, v (i, j) := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_comm]; simp [A, A₂, apply_ite]
  have hb₁_inr (j) : (b₁ (Sum.inr j) : ℝ) = (c j : ℝ) * ∑ r, u j r := by
    rw [← huN_cast j]; have := huN_le j
    rcases (by omega : uN j = 0 ∨ uN j = 1) with h0 | h1 <;> [simp [b₁, h0]; simp [b₁, h1]]
  have hb₂_inr (j) : (b₂ (Sum.inr j) : ℝ) = ((c j : ℝ) - 1) * y j + ∑ r, u j r := by
    rw [← huN_cast j]; rcases hy j with hy' | hy' <;> simp [b₂, hy']
  have hu_le1 (e : I × J) : (u_box e : ℝ) ≤ 1 := by dsimp only [u_box]; split_ifs <;> norm_num
  have hiff (v : I × J → ℝ) : RoundPrefRelaxed requireRowEq c pref y u (Function.curry v) ↔
      (fun _ : I × J ↦ ((0 : ℤ) : ℝ)) ≤ v ∧ v ≤ (fun e ↦ (u_box e : ℝ)) ∧
        (fun r ↦ (b₁ r : ℝ)) ≤ A.map (Int.cast : ℤ → ℝ) *ᵥ v ∧
        A.map (Int.cast : ℤ → ℝ) *ᵥ v ≤ (fun r ↦ (b₂ r : ℝ)) := by
    constructor
    · intro hrel
      obtain ⟨hv01, hrow, hopen, hcap0, hcap1, hprefFull, hprefEmpty⟩ :=
        roundPrefRelaxed_iff.mp hrel
      have hrow_le1 (i) : ∑ j : J, v (i, j) ≤ 1 := by
        have hr := hrow i; cases requireRowEq <;> simp_all [Function.curry]
      have hfav_ge (i) (hJ₂ : J₂.Nonempty) :
          1 ≤ (let _ := pref i; ∑ j' with j' ≤ fav i hJ₂, v (i, j')) := by
        have hm := Finset.mem_filter.mp (let _ := pref i; J₂.min'_mem hJ₂)
        have hpe := hprefEmpty i (fav i hJ₂); dsimp only [Function.curry] at hpe
        rwa [hm.2.1, ← huN_cast, hm.2.2, Nat.cast_zero, sub_zero] at hpe
      refine ⟨fun e ↦ by simpa using (hv01 e.1 e.2).1, fun e ↦ ?_, ?_, ?_⟩
      · dsimp only [u_box]; split_ifs with hcond
        · simpa using (hv01 e.1 e.2).2
        · rw [Int.cast_zero]; by_contra hgt; push Not at hgt
          have hy1 : y e.2 = 1 := (hy e.2).resolve_left fun h0 ↦ by
            have := hopen e.1 e.2; dsimp only [Function.curry] at this; linarith
          by_cases hfav : ∀ hJ₂ : J₂.Nonempty, (pref e.1).le e.2 (fav e.1 hJ₂)
          · obtain ⟨r, hr1, hr2⟩ : ∃ r, ∑ r' ∈ Finset.Iio r, u e.2 r' = 1 ∧
                (let _ := pref e.1; ∑ j' with j' < e.2, u j' r) = 1 := by_contra fun h ↦
              hcond ⟨hy1, hfav, fun r ⟨h1, h2⟩ ↦ by push Not at h; exact h r h1 h2⟩
            have hpf := hprefFull e.1 e.2 r; dsimp only [Function.curry] at hpf; linarith
          · push Not at hfav; obtain ⟨hJ₂, hnot_le⟩ := hfav; let _ := pref e.1
            have hsp := Finset.sum_filter_add_sum_filter_not Finset.univ
              (fun j' : J ↦ j' ≤ fav e.1 hJ₂) (fun j' ↦ v (e.1, j'))
            have hle : v (e.1, e.2) ≤ ∑ j' with ¬ j' ≤ fav e.1 hJ₂, v (e.1, j') :=
              Finset.single_le_sum (fun j' _ ↦ (hv01 e.1 j').1)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le_of_gt hnot_le⟩)
            linarith [hrow_le1 e.1, hfav_ge e.1 hJ₂]
      · rintro (i | j)
        · dsimp only; rw [hmul_row]; simp only [b₁, Sum.elim_inl]; split_ifs with hcase
          · rcases hcase with hreq | hJ₂
            · have hr := hrow i; simp [hreq, Function.curry] at hr; simp [hr]
            · simpa using (hfav_ge i hJ₂).trans (Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.subset_univ _) fun _ _ _ ↦ (hv01 i _).1)
          · simpa using Finset.sum_nonneg fun j _ ↦ (hv01 i j).1
        · simpa [hmul_col, hb₁_inr] using hcap1 j
      · rintro (i | j); exacts [by simpa [b₂, hmul_row] using hrow_le1 i,
          by simpa [hmul_col, hb₂_inr] using hcap0 j]
    · rintro ⟨hv0, hv_box, hlo, hhi⟩
      have hv0_pt (i j) : 0 ≤ v (i, j) := by simpa using hv0 (i, j)
      have hu_zero (i j) (hc : ¬ cond i j) : v (i, j) = 0 := le_antisymm ((hv_box (i, j)).trans (by
        dsimp only [u_box]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc, Int.cast_zero]))
        (hv0_pt i j)
      have hrow_le (i) : ∑ j : J, v (i, j) ≤ 1 := by simpa [b₂, hmul_row] using hhi (Sum.inl i)
      have hrow_ge (i) (hc : requireRowEq = true ∨ J₂.Nonempty) : 1 ≤ ∑ j : J, v (i, j) := by
        simpa [b₁, hmul_row, hc] using hlo (Sum.inl i)
      refine roundPrefRelaxed_iff.mpr ⟨fun i j ↦ ⟨hv0_pt i j, (hv_box (i, j)).trans (hu_le1 _)⟩,
        fun i ↦ ?_, fun i j ↦ ?_, fun j ↦ by simpa [hmul_col, hb₂_inr] using hhi (Sum.inr j),
        fun j ↦ by simpa [hmul_col, hb₁_inr] using hlo (Sum.inr j), fun i j r ↦ ?_, fun i j ↦ ?_⟩
      · cases requireRowEq; exacts [hrow_le i, le_antisymm (hrow_le i) (hrow_ge i (Or.inl rfl))]
      · rcases hy j with hy0 | hy1
        exacts [(hu_zero i j fun hc ↦ by linarith [hc.1]).le.trans hy0.symm.le,
          hy1 ▸ (hv_box (i, j)).trans (hu_le1 (i, j))]
      · dsimp only [Function.curry]; let _ := pref i
        have hj_le := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ
          (Finset.univ.filter (· < j))) fun _ _ _ ↦ (hu _ r).nonneg).trans (hu_row r)
        have hr_le := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (Finset.Iio r))
          fun _ _ _ ↦ (hu j _).nonneg).trans (hu_open j)
        by_cases hc : cond i j
        · rcases sum_binary_eq_zero_or_one (Finset.Iio r) (fun r' _ ↦ hu j r')
            (hr_le.trans hc.1.le) with ha0 | ha1 <;> rcases sum_binary_eq_zero_or_one
              (Finset.univ.filter (· < j)) (fun j' _ ↦ hu j' r) hj_le with hb0 | hb1 <;>
            try linarith [(hv_box (i, j)).trans (hu_le1 (i, j)), hc.1]
          exact absurd ⟨ha1, hb1⟩ (hc.2.2 r)
        · linarith [hu_zero i j hc]
      · dsimp only [Function.curry]; let _ := pref i; rcases hy j with hy0 | hy1
        · rw [hy0]; linarith [Finset.sum_nonneg (s := Finset.univ) fun r _ ↦ (hu j r).nonneg,
            Finset.sum_nonneg (s := Finset.univ.filter (· ≤ j)) fun j' _ ↦ hv0_pt i j']
        · by_cases hu0 : uN j = 0
          · have hj_mem : j ∈ J₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy1, hu0⟩
            have hsp := Finset.sum_filter_add_sum_filter_not Finset.univ
              (fun j' : J ↦ j' ≤ j) (fun j' ↦ v (i, j'))
            have h0 : ∑ j' with ¬ j' ≤ j, v (i, j') = 0 := Finset.sum_eq_zero fun j' hj' ↦
              hu_zero i j' fun hc ↦ (Finset.mem_filter.mp hj').2
                ((hc.2.1 ⟨j, hj_mem⟩).trans (J₂.min'_le j hj_mem))
            rw [hy1, ← huN_cast, hu0, Nat.cast_zero, sub_zero]; linarith [hrow_ge i (Or.inr ⟨j,
              hj_mem⟩)]
          · have := huN_le j; rw [hy1, ← huN_cast, show uN j = 1 by omega, Nat.cast_one, sub_self]
            exact Finset.sum_nonneg fun j' _ ↦ hv0_pt i j'
  obtain ⟨x₀, hx₀⟩ := hne; obtain ⟨v, hvP, hvInt, hvMin⟩ := exists_int_isMinOn_box_inter hA_TU 0
    u_box b₁ b₂ ⟨Function.uncurry x₀, (hiff (Function.uncurry x₀)).mp hx₀⟩ (Function.uncurry cost)
  refine ⟨Function.curry v, fun i j ↦ ?_, (hiff v).mpr hvP, fun x' hx' ↦ ?_⟩
  · obtain ⟨z, hz⟩ := mem_intPoints_iff.mp hvInt (i, j)
    have hz0 : 0 ≤ z := by exact_mod_cast (by simpa [← hz] using hvP.1 (i, j) : (0 : ℝ) ≤ z)
    have hz1 : z ≤ 1 := by exact_mod_cast
      (by simpa [← hz] using (hvP.2.1 (i, j)).trans (hu_le1 (i, j)) : (z : ℝ) ≤ 1)
    rcases (by omega : z = 0 ∨ z = 1) with rfl | rfl <;> [left; right] <;> simp [← hz]
  · have hobj (w : I → J → ℝ) : (∑ i, ∑ j, cost i j * w i j) = Function.uncurry cost ⬝ᵥ
        Function.uncurry w := by rw [dotProduct, Fintype.sum_prod_type]; rfl
    rw [hobj (Function.curry v), hobj x', Function.uncurry_curry]; exact hvMin ((hiff _).mp hx')

end RoundPref

/-- Cycle-elimination lemma for saturated plants in `RoundPrefRelaxed`: no nonempty subset `T` of
round-saturated plants (`∑ r, u j r = 1`) can form a directed preference step cycle where each
`j ∈ T` has an assigned customer `i` (`x i j = 1`) strictly preferring some `j' ∈ T` over `j`. -/
lemma round_prefFull_contra {I J : Type*} [Fintype J] {pref : I → LinearOrder J} {y : J → ℝ}
    {u : J → Fin (Fintype.card J) → ℝ} {x : I → J → ℝ} (hu : ∀ j, IsBinaryVec (u j))
    (hur_le : ∀ r, ∑ j, u j r ≤ 1) (hprefFull : ∀ i j r, x i j + ∑ r' ∈ Finset.Iio r, u j r' +
      (let _ := pref i; ∑ j' with j' < j, u j' r) ≤ 1 + y j) (T : Finset J) (hT_ne : T.Nonempty)
    (hT_full : ∀ j ∈ T, ∑ r, u j r = 1)
    (hT_step : ∀ j ∈ T, ∃ (i : I) (j' : J), j' ∈ T ∧ x i j = 1 ∧ y j = 1 ∧ (pref i).lt j' j) :
    False := by
  classical
  have hr_ex (j : T) : ∃ r, u j.1 r = 1 :=
    let ⟨r, _, hr1, _⟩ := existsUnique_of_sum_binary_eq_one Finset.univ
      (fun r _ ↦ hu j.1 r) (hT_full j.1 j.2); ⟨r, hr1⟩
  choose rOf hrOf using hr_ex; let R := Finset.univ.image rOf
  obtain ⟨j_star, -, hj_star_eq⟩ := Finset.mem_image.mp (Finset.min'_mem R
    (let ⟨j₀, hj₀⟩ := hT_ne; ⟨rOf ⟨j₀, hj₀⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩))
  obtain ⟨i, j', hj', hx1, hy1, hlt⟩ := hT_step j_star.1 j_star.2
  let r' := rOf ⟨j', hj'⟩; have hne_j : j' ≠ j_star.1 := @ne_of_lt J (pref i).toPreorder _ _ hlt
  have hr_ne : rOf j_star ≠ r' := fun heq ↦ by
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({j_star.1, j'} :
      Finset J)) fun j₀ _ _ ↦ (hu j₀ r').nonneg
    rw [Finset.sum_pair hne_j.symm, show u j_star.1 r' = 1 from heq ▸ hrOf j_star,
      hrOf ⟨j', hj'⟩] at hle; linarith [hur_le r']
  have hu_prev : 1 ≤ ∑ r₀ ∈ Finset.Iio r', u j_star.1 r₀ := (hrOf j_star).symm.le.trans <|
    Finset.single_le_sum (fun r₀ _ ↦ (hu j_star.1 r₀).nonneg) (Finset.mem_Iio.mpr (lt_of_le_of_ne
      (hj_star_eq.symm ▸ Finset.min'_le R r' (Finset.mem_image_of_mem rOf (Finset.mem_univ _)))
      hr_ne))
  have hu_pref : 1 ≤ (let _ := pref i; ∑ j₀ with j₀ < j_star.1, u j₀ r') := by
    let _ := pref i; exact (hrOf ⟨j', hj'⟩).symm.le.trans (Finset.single_le_sum
      (fun j₀ _ ↦ (hu j₀ r').nonneg) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
  linarith [hprefFull i j_star.1 r']

/-- Feasibility of the canonical round-indicator matrix `roundIndicator J_full σ` in
`RoundPrefRelaxed` whenever `σ` topologically orders the preference precedence relation on
saturated plants `J_full` and every unsaturated open plant covers every customer's weak upper
contour. -/
lemma roundIndicator_roundPrefRelaxed {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq J] (requireRowEq : Bool) (c : J → ℕ) (pref : I → LinearOrder J)
    {y : J → ℝ} {x : I → J → ℝ} (J_full : Finset J) (σ : J_full ≃ Fin (Fintype.card J_full))
    (hxbin : ∀ i, IsBinaryVec (x i)) (hy : IsBinaryVec y)
    (hx_row : ∀ i, if requireRowEq then ∑ j, x i j = 1 else ∑ j, x i j ≤ 1)
    (hx_open : ∀ i j, x i j ≤ y j) (hJ_open : ∀ j ∈ J_full, y j = 1)
    (hJ_eq : ∀ j, y j = 1 → (∑ i, x i j = (c j : ℝ) ↔ j ∈ J_full))
    (hJ_le : ∀ j, y j = 1 → ∑ i, x i j ≤ (c j : ℝ))
    (hmono : ∀ i j (hj : j ∈ J_full) j' (hj' : j' ∈ J_full),
      x i j = 1 → (pref i).lt j' j → σ ⟨j', hj'⟩ < σ ⟨j, hj⟩)
    (hpe_avail : ∀ i j, y j = 1 → j ∉ J_full →
      1 ≤ (let _ := pref i; ∑ j' with j' ≤ j, x i j')) :
    RoundPrefRelaxed requireRowEq c pref y (roundIndicator J_full σ) x ∧
      (∀ j, ∑ r, roundIndicator J_full σ j r ≤ y j) := by
  classical
  have hsum_u := roundIndicator_sum_r J_full σ
  refine ⟨roundPrefRelaxed_iff.mpr ⟨fun i j ↦ ⟨(hxbin i j).nonneg, (hxbin i j).le_one⟩, hx_row,
    hx_open, fun j ↦ ?_, fun j ↦ ?_, roundIndicator_prefFull_le pref J_full σ hxbin hx_open
    (fun j ↦ (hy j).nonneg) hJ_open hmono, fun i j ↦ ?_⟩, fun j ↦ by
    rw [hsum_u j]; split_ifs with hj <;> [exact (hJ_open j hj).symm.le; exact (hy j).nonneg]⟩
  · rw [hsum_u j]; rcases hy j with hy0 | hy1
    · have h0 : ∑ i, x i j = 0 := Finset.sum_eq_zero fun i _ ↦
        le_antisymm ((hx_open i j).trans hy0.le) (hxbin i j).nonneg
      rw [ite_eq_right_iff.mpr fun h' ↦ by linarith [hJ_open j h'], h0, hy0]; norm_num
    · rw [hy1, mul_one]; split_ifs with hj
      · rw [(hJ_eq j hy1).mpr hj]; linarith
      · obtain ⟨k, hk⟩ := sum_binary_nat Finset.univ fun i _ ↦ hxbin i j
        have hlt : (k : ℝ) + 1 ≤ (c j : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt (Nat.lt_of_le_of_ne
            (by exact_mod_cast hk.symm ▸ hJ_le j hy1)
            fun e ↦ hj ((hJ_eq j hy1).mp (by rw [← hk, e])))
        linarith
  · rw [hsum_u j]; split_ifs with hj
    exacts [by rw [mul_one, (hJ_eq j (hJ_open j hj)).mpr hj],
      by rw [mul_zero]; exact Finset.sum_nonneg fun i _ ↦ (hxbin i j).nonneg]
  · rw [hsum_u j]; split_ifs with hj
    · rw [hJ_open j hj, sub_self]; exact Finset.sum_nonneg fun j' _ ↦ (hxbin i j').nonneg
    · rcases hy j with hy0 | hy1
      exacts [by rw [hy0, sub_zero]; exact Finset.sum_nonneg fun j' _ ↦ (hxbin i j').nonneg,
        by rw [hy1, sub_zero]; exact hpe_avail i j hy1 hj]

end Papers.arxiv_2507_21944
