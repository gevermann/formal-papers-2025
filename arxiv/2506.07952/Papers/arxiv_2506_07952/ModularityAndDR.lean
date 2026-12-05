module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Orfanides, Tim Hoheisel, Marwa El
   Halabi, "Discrete and Continuous Difference of Submodular Minimization", arXiv:2506.07952
   (arXiv:2506.07952v1), https://arxiv.org/abs/2506.07952. Original paper copyright (c) 2025
   George Orfanides, Tim Hoheisel, Marwa El Halabi, licensed under Creative Commons Attribution
   4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_07952.Submodularity

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Topkis Modularity–Separability and Diminishing Returns (`arXiv:2506.07952`)

Topkis' characterization of modularity by coordinatewise separability and the diminishing-returns
characterizations of submodularity and strict submodularity on product domains `Set.univ.pi X`
from George Orfanides, Tim Hoheisel, and Marwa El Halabi, *Discrete and Continuous Difference of
Submodular Minimization* (`arXiv:2506.07952v1`).

## Main declarations

- **Modularity & separability**:
  `Papers.arxiv_2506_07952.isModularOn_pi_iff_const_add_separable`,
  `Papers.arxiv_2506_07952.isModularOn_pi_iff_separable`,
  `Papers.arxiv_2506_07952.isModularOn_pi_iff_separable_of_isNormalizedOn`,
  `Papers.arxiv_2506_07952.not_separable_const_fin_zero`,
  `Papers.arxiv_2506_07952.isModularOn_of_separable`.
- **Diminishing returns**:
  `Papers.arxiv_2506_07952.isSubmodularOn_pi_iff_diminishingReturns`,
  `Papers.arxiv_2506_07952.isStrictlySubmodularOn_pi_iff_diminishingReturns`.

## Source correspondence

- `preliminaries.tex` (`\label{eq:submod-antitone}`, Topkis separability & DR equivalence).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_07952

section TopkisModularity

private lemma update_update_sup_inf {n : ℕ} (u : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j)
    (a₁ a₂ b₁ b₂ : ℝ) :
    Function.update (Function.update u i a₁) j b₁ ⊔
        Function.update (Function.update u i a₂) j b₂ =
      Function.update (Function.update u i (max a₁ a₂)) j (max b₁ b₂) ∧
    Function.update (Function.update u i a₁) j b₁ ⊓
        Function.update (Function.update u i a₂) j b₂ =
      Function.update (Function.update u i (min a₁ a₂)) j (min b₁ b₂) := by
  constructor <;> ext k <;> by_cases hkj : k = j
  · simp [hkj]
  · by_cases hki : k = i
    · subst hki; simp [hij]
    · simp [hkj, hki]
  · simp [hkj]
  · by_cases hki : k = i
    · subst hki; simp [hij]
    · simp [hkj, hki]

private lemma modular_update_sub_eq {n : ℕ} {X : Fin n → Set ℝ} {F : (Fin n → ℝ) → ℝ}
    (hF : IsModularOn (Set.univ.pi X) F) {u : Fin n → ℝ} (hu : u ∈ Set.univ.pi X)
    {i j : Fin n} (hij : i ≠ j) {a s t : ℝ} (ha : a ∈ X i) (hs : s ∈ X j) (ht : t ∈ X j) :
    F (Function.update u j t) - F (Function.update u j s) =
      F (Function.update (Function.update u i a) j t) -
        F (Function.update (Function.update u i a) j s) := by
  rw [isModularOn_iff] at hF
  have hmem : ∀ (a' b' : ℝ), a' ∈ X i → b' ∈ X j →
      Function.update (Function.update u i a') j b' ∈ Set.univ.pi X := fun a' b' ha' hb' k _ ↦ by
    by_cases hkj : k = j
    · simp [hkj, hb']
    · by_cases hki : k = i
      · subst hki; simpa [hij] using ha'
      · simp [hkj, hki, hu k (Set.mem_univ k)]
  have hm₁ := hF _ (hmem (u i) t (hu i (Set.mem_univ _)) ht) _ (hmem a s ha hs)
  have hm₂ := hF _ (hmem (u i) s (hu i (Set.mem_univ _)) hs) _ (hmem a t ha ht)
  obtain ⟨hsup₁, hinf₁⟩ := update_update_sup_inf u hij (u i) a t s
  obtain ⟨hsup₂, hinf₂⟩ := update_update_sup_inf u hij (u i) a s t
  rw [hsup₁, hinf₁] at hm₁; rw [hsup₂, hinf₂] at hm₂
  have hupd : ∀ b', Function.update (Function.update u i (u i)) j b' = Function.update u j b' :=
    fun _ ↦ by simp
  rcases le_total (u i) a with hui | hai <;> rcases le_total s t with hst | hts
  · simp only [max_eq_right hui, min_eq_left hui, max_eq_left hst, min_eq_right hst, hupd] at hm₁
    linarith
  · simp only [max_eq_right hui, min_eq_left hui, max_eq_left hts, min_eq_right hts, hupd] at hm₂
    linarith
  · simp only [max_eq_left hai, min_eq_right hai, max_eq_right hst, min_eq_left hst, hupd] at hm₂
    linarith
  · simp only [max_eq_left hai, min_eq_right hai, max_eq_right hts, min_eq_left hts, hupd] at hm₁
    linarith

private lemma modular_update_sub_base {n : ℕ} {X : Fin n → Set ℝ} {F : (Fin n → ℝ) → ℝ}
    (hF : IsModularOn (Set.univ.pi X) F) {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ Set.univ.pi X)
    (j : Fin n) {s t : ℝ} (hs : s ∈ X j) (ht : t ∈ X j) :
    ∀ k : ℕ, ∀ u ∈ Set.univ.pi X, (∀ i : Fin n, k ≤ (i : ℕ) → i ≠ j → u i = x₀ i) →
      F (Function.update u j t) - F (Function.update u j s) =
        F (Function.update x₀ j t) - F (Function.update x₀ j s) := by
  intro k; induction k with
  | zero =>
    intro u _ hu_eq
    have heq : ∀ r, Function.update u j r = Function.update x₀ j r := fun r ↦ by
      ext i; by_cases hij : i = j <;> simp [hij, hu_eq i (Nat.zero_le _)]
    rw [heq t, heq s]
  | succ k ih =>
    intro u hu hu_eq; by_cases hk : k < n
    · let i₀ : Fin n := ⟨k, hk⟩
      by_cases hij : i₀ = j
      · exact ih u hu fun i hi hne ↦
          hu_eq i (lt_of_le_of_ne hi fun h ↦ hne (hij ▸ Fin.ext h.symm)) hne
      · let u' := Function.update u i₀ (x₀ i₀)
        have hu' : u' ∈ Set.univ.pi X := fun i _ ↦ by
          by_cases hii₀ : i = i₀ <;> simp [u', hii₀, hx₀ i₀ (Set.mem_univ _), hu i (Set.mem_univ _)]
        rw [modular_update_sub_eq hF hu hij (hx₀ i₀ (Set.mem_univ _)) hs ht]
        refine ih u' hu' fun i hi hne ↦ ?_
        rcases eq_or_lt_of_le hi with hki | hki
        · have hii₀ : i = i₀ := Fin.ext hki.symm; simp [u', hii₀]
        · have hii₀ : i ≠ i₀ := fun h ↦ by simp [i₀, h] at hki
          simp [u', hii₀, hu_eq i hki hne]
    · exact ih u hu fun i hi _ ↦ absurd (lt_of_le_of_lt hi i.isLt) (by omega)

/-- **Topkis modularity-separability characterization (general `n ≥ 0`)**: on a nonempty product
`Set.univ.pi X`, `F` is modular iff `F x = c + ∑ i, φ i (x i)`. -/
theorem isModularOn_pi_iff_const_add_separable {n : ℕ} {X : Fin n → Set ℝ}
    (hX : ∀ i, (X i).Nonempty) (F : (Fin n → ℝ) → ℝ) :
    IsModularOn (Set.univ.pi X) F ↔
      ∃ (c : ℝ) (φ : Fin n → ℝ → ℝ), ∀ x ∈ Set.univ.pi X, F x = c + ∑ i, φ i (x i) := by
  constructor
  · intro hF; let x₀ : Fin n → ℝ := fun i ↦ (hX i).some
    have hx₀ : x₀ ∈ Set.univ.pi X := fun i _ ↦ (hX i).some_mem
    refine ⟨F x₀, fun i t ↦ F (Function.update x₀ i t) - F x₀, fun x hx ↦ ?_⟩
    let p : ℕ → Fin n → ℝ := fun k i ↦ if (i : ℕ) < k then x i else x₀ i
    have hp_mem : ∀ k, p k ∈ Set.univ.pi X := fun k i _ ↦ by
      by_cases hik : (i : ℕ) < k <;> simp [p, hik, hx i (Set.mem_univ _), hx₀ i (Set.mem_univ _)]
    have hp0 : p 0 = x₀ := by ext i; simp [p]
    have hpn : p n = x := by ext i; simp [p, i.isLt]
    have htelesc : F x - F x₀ = ∑ k ∈ Finset.range n, (F (p (k + 1)) - F (p k)) := by
      rw [← hpn, ← hp0]; exact (Finset.sum_range_sub (fun k ↦ F (p k)) n).symm
    have hstep : ∀ k (hk : k < n),
        F (p (k + 1)) - F (p k) = F (Function.update x₀ ⟨k, hk⟩ (x ⟨k, hk⟩)) - F x₀ := by
      intro k hk; let j : Fin n := ⟨k, hk⟩
      have hp1 : p (k + 1) = Function.update (p k) j (x j) := by
        ext i; by_cases hij : i = j
        · subst hij; simp [p, j]
        · have hne : (i : ℕ) ≠ k := fun h ↦ hij (Fin.ext h)
          simp only [p, Function.update_of_ne hij]
          by_cases hik : (i : ℕ) < k <;> simp [hik, show (i : ℕ) < k + 1 ↔ (i : ℕ) < k by omega]
      have hp0' : p k = Function.update (p k) j (x₀ j) := by
        ext i; by_cases hij : i = j
        · subst hij; simp [p, j]
        · simp [Function.update_of_ne hij]
      rw [hp1]; nth_rw 2 [hp0']
      simpa only [Function.update_eq_self] using modular_update_sub_base hF hx₀ j
        (hx₀ j (Set.mem_univ _)) (hx j (Set.mem_univ _)) n (p k) (hp_mem k)
        (fun i hi _ ↦ absurd (lt_of_le_of_lt hi i.isLt) (Nat.lt_irrefl _))
    have hsum : ∑ k ∈ Finset.range n, (F (p (k + 1)) - F (p k)) =
        ∑ i : Fin n, (F (Function.update x₀ i (x i)) - F x₀) := by
      rw [Finset.sum_range]
      exact Finset.sum_congr rfl fun i _ ↦ hstep i.1 i.2
    linarith
  · rw [isModularOn_iff]; rintro ⟨c, φ, hφ⟩ x hx y hy
    rw [hφ _ ((isSublattice_pi X).supClosed hx hy), hφ _ ((isSublattice_pi X).infClosed hx hy),
      hφ _ hx, hφ _ hy]
    have hsum : ∑ i, φ i ((x ⊔ y) i) + ∑ i, φ i ((x ⊓ y) i) = ∑ i, φ i (x i) + ∑ i, φ i (y i) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases le_total (x i) (y i) with h | h
      · simp [max_eq_right h, min_eq_left h, add_comm]
      · simp [max_eq_left h, min_eq_right h]
    linarith

/-- On a nonempty product `Set.univ.pi X` with `0 < n` (`[NeZero n]`), `F` is modular iff it is
coordinatewise separable. -/
theorem isModularOn_pi_iff_separable {n : ℕ} [NeZero n] {X : Fin n → Set ℝ}
    (hX : ∀ i, (X i).Nonempty) (F : (Fin n → ℝ) → ℝ) :
    IsModularOn (Set.univ.pi X) F ↔
      ∃ φ : Fin n → ℝ → ℝ, ∀ x ∈ Set.univ.pi X, F x = ∑ i, φ i (x i) := by
  rw [isModularOn_pi_iff_const_add_separable hX]
  refine ⟨?_, fun ⟨φ, hφ⟩ ↦ ⟨0, φ, fun x hx ↦ by simpa using hφ x hx⟩⟩
  rintro ⟨c, φ, hφ⟩; refine ⟨fun i t ↦ if i = 0 then c + φ 0 t else φ i t, fun x hx ↦ ?_⟩
  rw [hφ x hx]
  have h1 := Finset.add_sum_erase Finset.univ
    (fun i : Fin n ↦ if i = 0 then c + φ 0 (x i) else φ i (x i)) (Finset.mem_univ (0 : Fin n))
  have h2 := Finset.add_sum_erase Finset.univ (fun i : Fin n ↦ φ i (x i))
    (Finset.mem_univ (0 : Fin n))
  have her : ∑ i ∈ Finset.univ.erase (0 : Fin n),
        (if i = 0 then c + φ 0 (x i) else φ i (x i)) =
      ∑ i ∈ Finset.univ.erase (0 : Fin n), φ i (x i) :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [ite_eq_right]; intro h; exact (Finset.mem_erase.mp hi).1 h
  have h0 : (if (0 : Fin n) = 0 then c + φ 0 (x 0) else φ 0 (x 0)) = c + φ 0 (x 0) := by simp
  linarith

/-- For normalized `F` on `Set.univ.pi X`, modularity is equivalent to pure separability for every
dimension `n : ℕ` (including `n = 0`). -/
theorem isModularOn_pi_iff_separable_of_isNormalizedOn {n : ℕ} {X : Fin n → Set ℝ}
    (hX : ∀ i, (X i).Nonempty) {F : (Fin n → ℝ) → ℝ}
    (hnorm : IsNormalizedOn (Set.univ.pi X) F) :
    IsModularOn (Set.univ.pi X) F ↔
      ∃ φ : Fin n → ℝ → ℝ, ∀ x ∈ Set.univ.pi X, F x = ∑ i, φ i (x i) := by
  cases n with
  | zero =>
    refine ⟨fun _ ↦ ⟨fun i _ ↦ Fin.elim0 i, fun x _ ↦ ?_⟩, fun _ ↦ isModularOn_of_subsingleton _ _⟩
    rcases (isNormalizedOn_iff _ _).mp hnorm with ⟨xMin, _, _, hF0⟩
    simp [Subsingleton.elim x xMin, hF0]
  | succ _ => exact isModularOn_pi_iff_separable hX F

/-- Witness showing `n = 0` requires `[NeZero n]` or normalization in
`isModularOn_pi_iff_separable`. -/
theorem not_separable_const_fin_zero :
    IsModularOn (Set.univ : Set (Fin 0 → ℝ)) (fun _ ↦ (1 : ℝ)) ∧
      ¬ ∃ φ : Fin 0 → ℝ → ℝ, ∀ x : Fin 0 → ℝ, (1 : ℝ) = ∑ i, φ i (x i) :=
  ⟨isModularOn_const Set.univ 1, fun ⟨φ, hφ⟩ ↦ by simpa using hφ 0⟩

/-- Any separable function `x ↦ ∑ i, r i (x i)` is modular on any set `S : Set (Fin n → ℝ)`. -/
theorem isModularOn_of_separable {n : ℕ} (S : Set (Fin n → ℝ)) (r : Fin n → ℝ → ℝ) :
    IsModularOn S (fun x ↦ ∑ i, r i (x i)) := by
  rw [isModularOn_iff]; intro x _ y _
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases le_total (x i) (y i) with hxy | hyx
  · simp [max_eq_right hxy, min_eq_left hxy, add_comm]
  · simp [max_eq_left hyx, min_eq_right hyx]

end TopkisModularity

section DiminishingReturns

private def gridPoint {n : ℕ} (x y : Fin n → ℝ) (S₁ S₂ : Finset (Fin n)) (k : Fin n) : ℝ :=
  if k ∈ S₁ then x k else if k ∈ S₂ then y k else min (x k) (y k)

private lemma gridPoint_mem_pi {n : ℕ} {X : Fin n → Set ℝ} {x y : Fin n → ℝ}
    (hx : x ∈ Set.univ.pi X) (hy : y ∈ Set.univ.pi X) (S₁ S₂ : Finset (Fin n)) :
    gridPoint x y S₁ S₂ ∈ Set.univ.pi X := fun k _ ↦ by
  by_cases hk₁ : k ∈ S₁
  · simp [gridPoint, hk₁, hx k (Set.mem_univ _)]
  · by_cases hk₂ : k ∈ S₂
    · simp [gridPoint, hk₁, hk₂, hy k (Set.mem_univ _)]
    · rcases le_total (x k) (y k) with h | h
      · simp [gridPoint, hk₁, hk₂, min_eq_left h, hx k (Set.mem_univ _)]
      · simp [gridPoint, hk₁, hk₂, min_eq_right h, hy k (Set.mem_univ _)]

private lemma gridPoint_step_left {n : ℕ} {x y : Fin n → ℝ} {S₁ S₂ : Finset (Fin n)} {i : Fin n}
    (hi₁ : i ∉ S₁) (hi₂ : i ∉ S₂) :
    gridPoint x y (insert i S₁) S₂ =
      gridPoint x y S₁ S₂ + (x i - min (x i) (y i)) • Pi.single i 1 := by
  ext k; by_cases hki : k = i <;> simp [gridPoint, hki, hi₁, hi₂]

private lemma gridPoint_step_right {n : ℕ} {x y : Fin n → ℝ} {S₁ S₂ : Finset (Fin n)} {j : Fin n}
    (hj₁ : j ∉ S₁) (hj₂ : j ∉ S₂) :
    gridPoint x y S₁ (insert j S₂) =
      gridPoint x y S₁ S₂ + (y j - min (x j) (y j)) • Pi.single j 1 := by
  ext k; by_cases hkj : k = j <;> simp [gridPoint, hkj, hj₁, hj₂]

private lemma gridPoint_corners {n : ℕ} (x y : Fin n → ℝ) :
    let A := Finset.univ.filter (fun i : Fin n ↦ y i < x i)
    let B := Finset.univ.filter (fun j : Fin n ↦ x j < y j)
    gridPoint x y A B = x ⊔ y ∧ gridPoint x y A ∅ = x ∧
      gridPoint x y ∅ B = y ∧ gridPoint x y ∅ ∅ = x ⊓ y := by
  classical
  intro A B; refine ⟨?_, ?_, ?_, ?_⟩ <;> ext k
  · by_cases h₁ : y k < x k
    · simp [gridPoint, show k ∈ A from Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁⟩,
        max_eq_left h₁.le]
    · have hkA : k ∉ A := fun h ↦ h₁ (Finset.mem_filter.mp h).2
      by_cases h₂ : x k < y k
      · simp [gridPoint, hkA, show k ∈ B from Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₂⟩,
          max_eq_right h₂.le]
      · have hkB : k ∉ B := fun h ↦ h₂ (Finset.mem_filter.mp h).2
        simp [gridPoint, hkA, hkB, le_antisymm (not_lt.mp h₁) (not_lt.mp h₂)]
  · by_cases h₁ : y k < x k
    · simp [gridPoint, show k ∈ A from Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁⟩]
    · simp [gridPoint, show k ∉ A from fun h ↦ h₁ (Finset.mem_filter.mp h).2,
        min_eq_left (not_lt.mp h₁)]
  · by_cases h₂ : x k < y k
    · simp [gridPoint, show k ∈ B from Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₂⟩]
    · simp [gridPoint, show k ∉ B from fun h ↦ h₂ (Finset.mem_filter.mp h).2,
        min_eq_right (not_lt.mp h₂)]
  · simp [gridPoint]

private lemma dr_grid_right {n : ℕ} {X : Fin n → Set ℝ} {F : (Fin n → ℝ) → ℝ} (x y : Fin n → ℝ)
    (hx : x ∈ Set.univ.pi X) (hy : y ∈ Set.univ.pi X)
    (hDR : ∀ z ∈ Set.univ.pi X, ∀ i j : Fin n, i ≠ j → ∀ a_i a_j : ℝ, 0 < a_i → 0 < a_j →
      z + a_i • Pi.single i 1 ∈ Set.univ.pi X → z + a_j • Pi.single j 1 ∈ Set.univ.pi X →
      F (z + a_i • Pi.single i 1 + a_j • Pi.single j 1) - F (z + a_j • Pi.single j 1) ≤
        F (z + a_i • Pi.single i 1) - F z)
    {A B : Finset (Fin n)} (hA : ∀ k ∈ A, y k < x k) (hB : ∀ k ∈ B, x k < y k)
    {S₁ : Finset (Fin n)} (hS₁ : S₁ ⊆ A) {i : Fin n} (hiA : i ∈ A) (hiS₁ : i ∉ S₁)
    (T₂ : Finset (Fin n)) (hT₂ : T₂ ⊆ B) :
    F (gridPoint x y (insert i S₁) T₂) - F (gridPoint x y S₁ T₂) ≤
      F (gridPoint x y (insert i S₁) ∅) - F (gridPoint x y S₁ ∅) := by
  classical
  induction T₂ using Finset.induction_on with
  | empty => exact le_rfl
  | @insert j T₂ hjT₂ ih =>
    have hT₂B := (Finset.insert_subset_iff.mp hT₂).2
    have hjB := (Finset.insert_subset_iff.mp hT₂).1
    have hij : i ≠ j := fun h ↦ by subst h; linarith [hA i hiA, hB i hjB]
    have hiT₂ : i ∉ T₂ := fun h ↦ by linarith [hA i hiA, hB i (hT₂B h)]
    have hjS₁ : j ∉ S₁ := fun h ↦ by linarith [hA j (hS₁ h), hB j hjB]
    have hai : 0 < x i - min (x i) (y i) := by rw [min_eq_right (hA i hiA).le]; linarith [hA i hiA]
    have haj : 0 < y j - min (x j) (y j) := by rw [min_eq_left (hB j hjB).le]; linarith [hB j hjB]
    have hstep := hDR (gridPoint x y S₁ T₂) (gridPoint_mem_pi hx hy S₁ T₂) i j hij _ _ hai haj
      (by rw [← gridPoint_step_left hiS₁ hiT₂]; exact gridPoint_mem_pi hx hy _ _)
      (by rw [← gridPoint_step_right hjS₁ hjT₂]; exact gridPoint_mem_pi hx hy _ _)
    have heq_ij : gridPoint x y S₁ T₂ + (x i - min (x i) (y i)) • Pi.single i 1 +
        (y j - min (x j) (y j)) • Pi.single j 1 = gridPoint x y (insert i S₁) (insert j T₂) := by
      rw [add_right_comm, ← gridPoint_step_right hjS₁ hjT₂, ← gridPoint_step_left hiS₁]
      simp [hij, hiT₂]
    rw [heq_ij, ← gridPoint_step_right hjS₁ hjT₂, ← gridPoint_step_left hiS₁ hiT₂] at hstep
    exact hstep.trans (ih hT₂B)

private lemma dr_grid_left {n : ℕ} {X : Fin n → Set ℝ} {F : (Fin n → ℝ) → ℝ} (x y : Fin n → ℝ)
    (hx : x ∈ Set.univ.pi X) (hy : y ∈ Set.univ.pi X)
    (hDR : ∀ z ∈ Set.univ.pi X, ∀ i j : Fin n, i ≠ j → ∀ a_i a_j : ℝ, 0 < a_i → 0 < a_j →
      z + a_i • Pi.single i 1 ∈ Set.univ.pi X → z + a_j • Pi.single j 1 ∈ Set.univ.pi X →
      F (z + a_i • Pi.single i 1 + a_j • Pi.single j 1) - F (z + a_j • Pi.single j 1) ≤
        F (z + a_i • Pi.single i 1) - F z)
    {A B : Finset (Fin n)} (hA : ∀ k ∈ A, y k < x k) (hB : ∀ k ∈ B, x k < y k)
    (T₁ : Finset (Fin n)) (hT₁ : T₁ ⊆ A) :
    F (gridPoint x y T₁ B) - F (gridPoint x y ∅ B) ≤
      F (gridPoint x y T₁ ∅) - F (gridPoint x y ∅ ∅) := by
  classical
  induction T₁ using Finset.induction_on with
  | empty => simp only [sub_self, le_refl]
  | @insert i T₁ hiT₁ ih =>
    have hT₁A := (Finset.insert_subset_iff.mp hT₁).2
    have hstep := dr_grid_right x y hx hy hDR hA hB hT₁A
      (Finset.insert_subset_iff.mp hT₁).1 hiT₁ B (Finset.Subset.refl B)
    linarith [ih hT₁A]

private lemma dr_sup_inf {n : ℕ} {x : Fin n → ℝ} {i j : Fin n} (hij : i ≠ j) {a_i a_j : ℝ}
    (hai : 0 < a_i) (haj : 0 < a_j) :
    let p := x + a_i • Pi.single i 1; let q := x + a_j • Pi.single j 1
    p ⊔ q = x + a_i • Pi.single i 1 + a_j • Pi.single j 1 ∧ p ⊓ q = x ∧ ¬ p ≤ q ∧ ¬ q ≤ p := by
  intro p q; refine ⟨?_, ?_, ?_, ?_⟩
  · ext k; by_cases hki : k = i
    · subst hki; simp only [p, q, Pi.sup_apply, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne hij, smul_eq_mul, mul_one, mul_zero, add_zero]
      exact max_eq_left (by linarith)
    · by_cases hkj : k = j
      · subst hkj; simp only [p, q, Pi.sup_apply, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
          Pi.single_eq_of_ne hki, smul_eq_mul, mul_zero, add_zero, mul_one]
        exact max_eq_right (by linarith)
      · simp [p, q, hki, hkj]
  · ext k; by_cases hki : k = i
    · subst hki; simp only [p, q, Pi.inf_apply, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne hij, smul_eq_mul, mul_one, mul_zero, add_zero]
      exact min_eq_right (by linarith)
    · by_cases hkj : k = j
      · subst hkj; simp only [p, q, Pi.inf_apply, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
          Pi.single_eq_of_ne hki, smul_eq_mul, mul_zero, add_zero, mul_one]
        exact min_eq_left (by linarith)
      · simp [p, q, hki, hkj]
  · intro hle; have hi := hle i; simp [p, q, hij] at hi; linarith
  · intro hle; have hj := hle j; simp [p, q, hij.symm] at hj; linarith

/-- **Diminishing-returns characterization of submodularity**: `F` is submodular on
`Set.univ.pi X` iff coordinatewise marginal increments are antitone in other coordinates. -/
theorem isSubmodularOn_pi_iff_diminishingReturns {n : ℕ} (X : Fin n → Set ℝ)
    (F : (Fin n → ℝ) → ℝ) :
    IsSubmodularOn (Set.univ.pi X) F ↔
      ∀ x ∈ Set.univ.pi X, ∀ i j : Fin n, i ≠ j → ∀ a_i a_j : ℝ, 0 < a_i → 0 < a_j →
        x + a_i • Pi.single i 1 ∈ Set.univ.pi X →
        x + a_j • Pi.single j 1 ∈ Set.univ.pi X →
        F (x + a_i • Pi.single i 1 + a_j • Pi.single j 1) - F (x + a_j • Pi.single j 1) ≤
          F (x + a_i • Pi.single i 1) - F x := by
  classical
  rw [isSubmodularOn_iff]
  constructor
  · intro hF x hx i j hij a_i a_j hai haj hxi hxj
    obtain ⟨hsup, hinf, _, _⟩ := dr_sup_inf hij hai haj
    have hm := hF _ hxi _ hxj; rw [hsup, hinf] at hm; linarith
  · intro hDR x hx y hy
    let A := Finset.univ.filter (fun i : Fin n ↦ y i < x i)
    let B := Finset.univ.filter (fun j : Fin n ↦ x j < y j)
    have hmain := dr_grid_left (A := A) (B := B) x y hx hy hDR
      (fun k hk ↦ (Finset.mem_filter.mp hk).2) (fun k hk ↦ (Finset.mem_filter.mp hk).2)
      A (Finset.Subset.refl A)
    obtain ⟨hAB, hA0, h0B, h00⟩ := gridPoint_corners x y
    rw [hAB, hA0, h0B, h00] at hmain; linarith

/-- **Diminishing-returns characterization of strict submodularity**: `F` is strictly submodular on
`Set.univ.pi X` iff coordinatewise marginal increments strictly decrease when another coordinate
increases. -/
theorem isStrictlySubmodularOn_pi_iff_diminishingReturns {n : ℕ} (X : Fin n → Set ℝ)
    (F : (Fin n → ℝ) → ℝ) :
    IsStrictlySubmodularOn (Set.univ.pi X) F ↔
      ∀ x ∈ Set.univ.pi X, ∀ i j : Fin n, i ≠ j → ∀ a_i a_j : ℝ, 0 < a_i → 0 < a_j →
        x + a_i • Pi.single i 1 ∈ Set.univ.pi X →
        x + a_j • Pi.single j 1 ∈ Set.univ.pi X →
        F (x + a_i • Pi.single i 1 + a_j • Pi.single j 1) - F (x + a_j • Pi.single j 1) <
          F (x + a_i • Pi.single i 1) - F x := by
  classical
  rw [isStrictlySubmodularOn_iff]
  constructor
  · intro hF x hx i j hij a_i a_j hai haj hxi hxj
    obtain ⟨hsup, hinf, hpq, hqp⟩ := dr_sup_inf hij hai haj
    have hm := hF _ hxi _ hxj hpq hqp; rw [hsup, hinf] at hm; linarith
  · intro hDR x hx y hy hxy hyx
    have hDRle : ∀ z ∈ Set.univ.pi X, ∀ i j : Fin n, i ≠ j → ∀ a_i a_j : ℝ, 0 < a_i → 0 < a_j →
        z + a_i • Pi.single i 1 ∈ Set.univ.pi X → z + a_j • Pi.single j 1 ∈ Set.univ.pi X →
        F (z + a_i • Pi.single i 1 + a_j • Pi.single j 1) - F (z + a_j • Pi.single j 1) ≤
          F (z + a_i • Pi.single i 1) - F z :=
      fun z hz i j hij a_i a_j hai haj hzi hzj ↦ (hDR z hz i j hij a_i a_j hai haj hzi hzj).le
    let A := Finset.univ.filter (fun i : Fin n ↦ y i < x i)
    let B := Finset.univ.filter (fun j : Fin n ↦ x j < y j)
    have hA : ∀ k ∈ A, y k < x k := fun k hk ↦ (Finset.mem_filter.mp hk).2
    have hB : ∀ k ∈ B, x k < y k := fun k hk ↦ (Finset.mem_filter.mp hk).2
    have hAne : A.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
      exact hxy fun k ↦ not_lt.mp fun hk ↦
        (Finset.notMem_empty k) (h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
    have hBne : B.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
      exact hyx fun k ↦ not_lt.mp fun hk ↦
        (Finset.notMem_empty k) (h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
    obtain ⟨i₀, hi₀A⟩ := hAne; obtain ⟨j₀, hj₀B⟩ := hBne
    have hij₀ : i₀ ≠ j₀ := fun h ↦ by subst h; linarith [hA i₀ hi₀A, hB i₀ hj₀B]
    have hi₀B : i₀ ∉ B := fun h ↦ by linarith [hA i₀ hi₀A, hB i₀ h]
    have hi₀T₂ : i₀ ∉ B.erase j₀ := fun h ↦ hi₀B (Finset.erase_subset _ _ h)
    have hj₀S₁ : j₀ ∉ A.erase i₀ := fun h ↦ by
      linarith [hA j₀ (Finset.erase_subset _ _ h), hB j₀ hj₀B]
    have hai₀ : 0 < x i₀ - min (x i₀) (y i₀) := by
      rw [min_eq_right (hA i₀ hi₀A).le]; linarith [hA i₀ hi₀A]
    have haj₀ : 0 < y j₀ - min (x j₀) (y j₀) := by
      rw [min_eq_left (hB j₀ hj₀B).le]; linarith [hB j₀ hj₀B]
    have hstrict := hDR (gridPoint x y (A.erase i₀) (B.erase j₀))
      (gridPoint_mem_pi hx hy _ _) i₀ j₀ hij₀ _ _ hai₀ haj₀
      (by rw [← gridPoint_step_left (Finset.notMem_erase _ _) hi₀T₂]
          exact gridPoint_mem_pi hx hy _ _)
      (by rw [← gridPoint_step_right hj₀S₁ (Finset.notMem_erase _ _)]
          exact gridPoint_mem_pi hx hy _ _)
    have heq_ij : gridPoint x y (A.erase i₀) (B.erase j₀) +
        (x i₀ - min (x i₀) (y i₀)) • Pi.single i₀ 1 +
        (y j₀ - min (x j₀) (y j₀)) • Pi.single j₀ 1 = gridPoint x y A B := by
      rw [add_right_comm, ← gridPoint_step_right hj₀S₁ (Finset.notMem_erase _ _),
        Finset.insert_erase hj₀B, ← gridPoint_step_left (Finset.notMem_erase _ _) hi₀B,
        Finset.insert_erase hi₀A]
    rw [heq_ij, ← gridPoint_step_right hj₀S₁ (Finset.notMem_erase _ _),
      ← gridPoint_step_left (Finset.notMem_erase _ _) hi₀T₂,
      Finset.insert_erase hi₀A, Finset.insert_erase hj₀B] at hstrict
    have htail_r := dr_grid_right x y hx hy hDRle hA hB
      (Finset.erase_subset _ _) hi₀A (Finset.notMem_erase _ _) (B.erase j₀)
      (Finset.erase_subset _ _)
    rw [Finset.insert_erase hi₀A] at htail_r
    have htail_l := dr_grid_left (A := A) (B := B) x y hx hy hDRle hA hB
      (A.erase i₀) (Finset.erase_subset _ _)
    obtain ⟨hAB, hA0, h0B, h00⟩ := gridPoint_corners x y
    rw [show gridPoint x y A B = x ⊔ y from hAB] at hstrict
    rw [show gridPoint x y A ∅ = x from hA0] at htail_r
    rw [show gridPoint x y ∅ B = y from h0B, show gridPoint x y ∅ ∅ = x ⊓ y from h00] at htail_l
    linarith

end DiminishingReturns

end Papers.arxiv_2506_07952
