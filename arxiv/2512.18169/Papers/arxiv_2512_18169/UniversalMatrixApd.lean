module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenichi Takemura, "Alternating Power
   Difference and Matrix Symmetry: Closed-Form Formulas for the First Appearance Degree $m_1$",
   arXiv:2512.18169 (v1), https://arxiv.org/abs/2512.18169. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_18169.Defs

import Mathlib.Data.Fintype.CardEmbedding

/-!
# Universal Properties and Determinantal Expansion of Matrix APD

This module formalizes the universal properties of Alternating Power Differences (APDs), their
connection to multiset Prouhet--Tarry--Escott (PTE) solutions, and the universal matrix APD
vanishing and degree-$(n-1)$ determinantal expansion theorems of Kenichi Takemura, *Alternating
Power Difference and Matrix Symmetry: Closed-Form Formulas for the First Appearance Degree $m_1$*
(`arXiv:2512.18169v1`), Sections 3, 4, and 13.2.

## Main declarations

* `Papers.arxiv_2512_18169.sum_perm_sign_eq_zero`, `Papers.arxiv_2512_18169.apd_zero`,
  `Papers.arxiv_2512_18169.apd_const`: vanishing of permutation sign sums and low-degree or
  constant APDs for $n \ge 2$.
* `Papers.arxiv_2512_18169.apd_eq_zero_iff_sum_alternating`,
  `Papers.arxiv_2512_18169.apd_eq_zero_iff_sum_alternatingGroup`,
  `Papers.arxiv_2512_18169.apd_eq_zero_iff_multiset_pow_sum_eq`,
  `Papers.arxiv_2512_18169.isMultisetPteSolution_even_odd_iff_apd_eq_zero`: alternating-group
  and multiset PTE characterizations of APD vanishing.
* `Papers.arxiv_2512_18169.apd_const_add_of_vanish`,
  `Papers.arxiv_2512_18169.apd_const_add_mul_of_vanish`,
  `Papers.arxiv_2512_18169.apd_const_sub_mul_of_vanish`: affine invariance and scaling laws
  when lower-degree APDs vanish.
* `Papers.arxiv_2512_18169.matrixApd_eq_zero_of_lt`: universal vanishing $\mathrm{APD}_m(A) = 0$
  for every $n \times n$ matrix $A$ and every $m < n - 1$.
* `Papers.arxiv_2512_18169.matrixApd_pred_eq_factorial_mul_sum_det`,
  `Papers.arxiv_2512_18169.matrixApd_pred_eq_factorial_mul_det_of_row_zero_eq_one`,
  `Papers.arxiv_2512_18169.matrixFirstAppearanceDegree_eq_pred_of_row_zero_eq_one`:
  determinantal expansion $\mathrm{APD}_{n-1}(A) = (n-1)! \sum_u \det(A^{(u)})$ and first
  appearance degree $m_1(A) = n - 1$ for matrices with an all-ones first row.
-/

public section

namespace Papers.arxiv_2512_18169

open Equiv Finset Matrix

section UniversalApd

variable {n : ℕ} {R : Type*} [CommRing R]

private theorem sum_sign_mul_eq_zero_of_swap_inv (f : Equiv.Perm (Fin n) → R) {a b : Fin n}
    (hab : a ≠ b) (hinv : ∀ σ : Equiv.Perm (Fin n), f (σ * Equiv.swap a b) = f σ) :
    ∑ σ : Equiv.Perm (Fin n), (Perm.sign σ : R) * f σ = 0 := by
  let τ : Equiv.Perm (Fin n) := Equiv.swap a b
  have hτ_sign : Perm.sign τ = -1 := Perm.sign_swap hab
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun σ : Equiv.Perm (Fin n) ↦ Perm.sign σ = 1)]
  have hbij :
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ Perm.sign σ ≠ 1),
        (Perm.sign σ : R) * f σ =
      -(∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ Perm.sign σ = 1),
        (Perm.sign σ : R) * f σ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun σ _ ↦ σ * τ) ?_ ?_ ?_ ?_
    · intro σ hσ
      rw [Finset.mem_filter] at hσ ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [map_mul, hτ_sign]
      rcases Int.units_eq_one_or (Perm.sign σ) with h1 | hm1
      · exact absurd h1 hσ.2
      · simp [hm1]
    · intro σ₁ _ σ₂ _ h
      exact mul_right_cancel h
    · intro σ hσ
      rw [Finset.mem_filter] at hσ
      refine ⟨σ * τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [map_mul, hσ.2, hτ_sign]
        decide
      · simp [τ, mul_assoc]
    · intro σ _
      rw [map_mul, hτ_sign, Units.val_mul, Units.val_neg, Units.val_one, Int.cast_mul,
        Int.cast_neg, Int.cast_one, hinv σ]
      ring
  rw [hbij, add_neg_cancel]

/-- Over $S_n$ with $n \ge 2$, the sum of permutation signs is zero. -/
theorem sum_perm_sign_eq_zero (hn : 2 ≤ n) :
    ∑ σ : Equiv.Perm (Fin n), (Perm.sign σ : R) = 0 := by
  have hab : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
    intro h
    have hval := congr_arg Fin.val h
    dsimp at hval
    omega
  have h := sum_sign_mul_eq_zero_of_swap_inv (fun _ : Equiv.Perm (Fin n) ↦ (1 : R)) hab
    (fun _ ↦ rfl)
  simpa only [mul_one] using h

/-- For $n \ge 2$, the zeroth Alternating Power Difference vanishes. -/
theorem apd_zero (hn : 2 ≤ n) (f : Equiv.Perm (Fin n) → R) : apd 0 f = 0 := by
  simp only [apd_def, pow_zero, mul_one]
  exact sum_perm_sign_eq_zero hn

/-- For $n \ge 2$, the Alternating Power Difference of any constant function vanishes. -/
theorem apd_const (hn : 2 ≤ n) (m : ℕ) (c : R) :
    apd m (fun _ : Equiv.Perm (Fin n) ↦ c) = 0 := by
  simp only [apd_def, ← Finset.sum_mul, sum_perm_sign_eq_zero hn, zero_mul]

/-- $\mathrm{APD}_m(f) = 0$ if and only if the $m$-th power sums of $f$ over even permutations
(`Perm.sign σ = 1`, i.e. $A_n$) and odd permutations (`Perm.sign σ ≠ 1`, i.e. $S_n \setminus A_n$)
coincide. -/
theorem apd_eq_zero_iff_sum_alternating (m : ℕ) (f : Equiv.Perm (Fin n) → R) :
    apd m f = 0 ↔
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ Perm.sign σ = 1), f σ ^ m =
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ Perm.sign σ ≠ 1), f σ ^ m := by
  rw [apd_def, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun σ : Equiv.Perm (Fin n) ↦ Perm.sign σ = 1)]
  have heven :
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ Perm.sign σ = 1),
        (Perm.sign σ : R) * f σ ^ m =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ Perm.sign σ = 1), f σ ^ m := by
    refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    rw [Finset.mem_filter] at hσ
    simp [hσ.2]
  have hodd :
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ Perm.sign σ ≠ 1),
        (Perm.sign σ : R) * f σ ^ m =
      -(∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ Perm.sign σ ≠ 1), f σ ^ m) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    rw [Finset.mem_filter] at hσ
    rcases Int.units_eq_one_or (Perm.sign σ) with h1 | hm1
    · exact absurd h1 hσ.2
    · simp [hm1]
  rw [heven, hodd, ← sub_eq_add_neg, sub_eq_zero]

/-- Subgroup-indexed form of `apd_eq_zero_iff_sum_alternating` directly over
`alternatingGroup (Fin n)`. -/
theorem apd_eq_zero_iff_sum_alternatingGroup (m : ℕ) (f : Equiv.Perm (Fin n) → R) :
    apd m f = 0 ↔
      ∑ σ : alternatingGroup (Fin n), f σ.1 ^ m =
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ Perm.sign σ ≠ 1), f σ ^ m := by
  rw [apd_eq_zero_iff_sum_alternating]
  have hsub :
      ∑ σ : alternatingGroup (Fin n), f σ.1 ^ m =
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ Perm.sign σ = 1), f σ ^ m := by
    refine Finset.sum_bij (fun (σ : alternatingGroup (Fin n)) _ ↦ σ.1) ?_ ?_ ?_ ?_
    · intro σ _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Perm.mem_alternatingGroup.mp σ.2⟩
    · intro σ₁ _ σ₂ _ h
      exact Subtype.ext h
    · intro σ hσ
      rw [Finset.mem_filter] at hσ
      exact ⟨⟨σ, Perm.mem_alternatingGroup.mp hσ.2⟩, Finset.mem_univ _, rfl⟩
    · intro _ _
      rfl
  rw [hsub]

/-- Multiset power-sum reformulation of $\mathrm{APD}_m(f) = 0$ on the multisets of values
$\{f(\sigma)\}_{\sigma \in A_n}$ and $\{f(\sigma)\}_{\sigma \notin A_n}$. -/
theorem apd_eq_zero_iff_multiset_pow_sum_eq (m : ℕ) (f : Equiv.Perm (Fin n) → R) :
    apd m f = 0 ↔
      (((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ Perm.sign σ = 1)).val.map
          f).map (· ^ m)).sum =
        (((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ Perm.sign σ ≠ 1)).val.map
          f).map (· ^ m)).sum := by
  rw [apd_eq_zero_iff_sum_alternating]
  simp only [Finset.sum, Multiset.map_map, Function.comp_apply]

/-- For $n \ge 2$, the multisets $\{f(\sigma)\}_{\sigma \in A_n}$ and
$\{f(\sigma)\}_{\sigma \notin A_n}$ form a multiset Prouhet--Tarry--Escott solution of degree
$m_0$ if and only if $\mathrm{APD}_m(f) = 0$ for all $1 \le m \le m_0$. -/
theorem isMultisetPteSolution_even_odd_iff_apd_eq_zero (hn : 2 ≤ n) (m₀ : ℕ)
    (f : Equiv.Perm (Fin n) → R) :
    IsMultisetPteSolution m₀
      ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ Perm.sign σ = 1)).val.map f)
      ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ Perm.sign σ ≠ 1)).val.map f) ↔
    ∀ m : ℕ, 1 ≤ m → m ≤ m₀ → apd m f = 0 := by
  have hab : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
    intro h
    have hval := congr_arg Fin.val h
    dsimp at hval
    omega
  let τ : Equiv.Perm (Fin n) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
  have hτ_sign : Perm.sign τ = -1 := Perm.sign_swap hab
  have hcard :
      ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ Perm.sign σ = 1)).val.map f).card =
      ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ Perm.sign σ ≠ 1)).val.map f).card := by
    simp only [Multiset.card_map, Finset.card_val]
    refine Finset.card_bij (fun σ _ ↦ σ * τ) ?_ ?_ ?_
    · intro σ hσ
      rw [Finset.mem_filter] at hσ ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [map_mul, hσ.2, hτ_sign]
      decide
    · intro σ₁ _ σ₂ _ h
      exact mul_right_cancel h
    · intro σ hσ
      rw [Finset.mem_filter] at hσ
      refine ⟨σ * τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [map_mul, hτ_sign]
        rcases Int.units_eq_one_or (Perm.sign σ) with h1 | hm1
        · exact absurd h1 hσ.2
        · simp [hm1]
      · simp [τ, mul_assoc]
  rw [isMultisetPteSolution_iff]
  simp only [hcard, true_and]
  exact forall₂_congr fun m _ ↦ forall_congr' fun _ ↦
    (apd_eq_zero_iff_multiset_pow_sum_eq m f).symm

/-- Adding a constant preserves `apd m g` whenever `apd k g = 0` for all $1 \le k < m$. -/
theorem apd_const_add_of_vanish (hn : 2 ≤ n) {m : ℕ} (c : R)
    {g : Equiv.Perm (Fin n) → R} (hvan : ∀ k, 1 ≤ k → k < m → apd k g = 0) :
    apd m (fun σ ↦ c + g σ) = apd m g := by
  simp only [apd_def]
  have hexp : ∀ σ : Equiv.Perm (Fin n),
      (Perm.sign σ : R) * (c + g σ) ^ m =
        ∑ k ∈ Finset.range (m + 1),
          (c ^ (m - k) * (Nat.choose m k : R)) * ((Perm.sign σ : R) * g σ ^ k) := by
    intro σ
    rw [add_comm c (g σ), add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  simp_rw [hexp]
  rw [Finset.sum_comm, Finset.sum_range_succ]
  have hlow :
      ∑ k ∈ Finset.range m, ∑ σ : Equiv.Perm (Fin n),
        (c ^ (m - k) * (Nat.choose m k : R)) * ((Perm.sign σ : R) * g σ ^ k) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [← Finset.mul_sum]
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · have h0 : ∑ σ : Equiv.Perm (Fin n), (Perm.sign σ : R) * g σ ^ 0 = apd 0 g := rfl
      rw [h0, apd_zero hn, mul_zero]
    · have hkvan : ∑ σ : Equiv.Perm (Fin n), (Perm.sign σ : R) * g σ ^ k = apd k g := rfl
      rw [hkvan, hvan k hkpos hk, mul_zero]
  rw [hlow, zero_add]
  simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, one_mul]

/-- Affine scaling `c + a * g σ` scales `apd m g` by `a ^ m` when lower APDs vanish. -/
theorem apd_const_add_mul_of_vanish (hn : 2 ≤ n) {m : ℕ} (c a : R)
    {g : Equiv.Perm (Fin n) → R} (hvan : ∀ k, 1 ≤ k → k < m → apd k g = 0) :
    apd m (fun σ ↦ c + a * g σ) = a ^ m * apd m g := by
  have hvan' : ∀ k, 1 ≤ k → k < m → apd k (fun σ ↦ a * g σ) = 0 := by
    intro k hk1 hkm
    have hmul : apd k (fun σ ↦ a * g σ) = a ^ k * apd k g := by
      simp only [apd_def, mul_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      ring
    rw [hmul, hvan k hk1 hkm, mul_zero]
  rw [apd_const_add_of_vanish hn c hvan']
  simp only [apd_def, mul_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  ring

/-- Affine difference `c - a * g σ` scales `apd m g` by `(-a) ^ m` when lower APDs vanish. -/
theorem apd_const_sub_mul_of_vanish (hn : 2 ≤ n) {m : ℕ} (c a : R)
    {g : Equiv.Perm (Fin n) → R} (hvan : ∀ k, 1 ≤ k → k < m → apd k g = 0) :
    apd m (fun σ ↦ c - a * g σ) = (-a) ^ m * apd m g := by
  have heq : (fun σ ↦ c - a * g σ) = (fun σ ↦ c + (-a) * g σ) := by
    ext σ
    ring
  rw [heq]
  exact apd_const_add_mul_of_vanish hn c (-a) hvan

private theorem exists_two_not_mem_of_card_le (S : Finset (Fin n)) (hcard : S.card + 2 ≤ n) :
    ∃ a b : Fin n, a ≠ b ∧ a ∉ S ∧ b ∉ S := by
  have hcompl : 1 < Sᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  rcases Finset.one_lt_card.mp hcompl with ⟨a, ha, b, hb, hab⟩
  exact ⟨a, b, hab, Finset.mem_compl.mp ha, Finset.mem_compl.mp hb⟩

private theorem sum_sign_mul_prod_eq_zero_of_image_card_le {m : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (r : Fin m → Fin n)
    (hcard : (Finset.univ.image r).card + 2 ≤ n) :
    ∑ σ : Equiv.Perm (Fin n), (Perm.sign σ : R) * ∏ k : Fin m, A (r k) (σ (r k)) = 0 := by
  rcases exists_two_not_mem_of_card_le (Finset.univ.image r) hcard with ⟨a, b, hab, ha, hb⟩
  refine sum_sign_mul_eq_zero_of_swap_inv
    (fun σ ↦ ∏ k : Fin m, A (r k) (σ (r k))) hab fun σ ↦ ?_
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hrk : r k ∈ Finset.univ.image r := Finset.mem_image_of_mem r (Finset.mem_univ k)
  have hne_a : r k ≠ a := fun h ↦ ha (h ▸ hrk)
  have hne_b : r k ≠ b := fun h ↦ hb (h ▸ hrk)
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne_a hne_b]

/-- **Universal low-degree vanishing**: for any $n \times n$ matrix $A$ over any commutative ring
$R$ and any degree $m < n - 1$, $\mathrm{APD}_m(A) = 0$. -/
theorem matrixApd_eq_zero_of_lt {m : ℕ} (hm : m + 1 < n) (A : Matrix (Fin n) (Fin n) R) :
    matrixApd m A = 0 := by
  rw [matrixApd_def, apd_def]
  conv_lhs =>
    arg 2
    ext σ
    rw [matrixPermFunc_eq_sum]
  have hexp : ∀ σ : Equiv.Perm (Fin n),
      (Perm.sign σ : R) * (∑ i : Fin n, A i (σ i)) ^ m =
        ∑ r : Fin m → Fin n, (Perm.sign σ : R) * ∏ k : Fin m, A (r k) (σ (r k)) := by
    intro σ
    rw [Fintype.sum_pow, Finset.mul_sum]
  conv_lhs =>
    arg 2
    ext σ
    rw [hexp σ]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  have hcard : (Finset.univ.image r).card + 2 ≤ n := by
    have hle : (Finset.univ.image r).card ≤ m := by
      simpa using Finset.card_image_le (f := r) (s := Finset.univ)
    omega
  exact sum_sign_mul_prod_eq_zero_of_image_card_le A r hcard

private theorem sum_sign_mul_prod_compl_eq_det_updateRow
    (A : Matrix (Fin n) (Fin n) R) (u : Fin n) :
    ∑ σ : Equiv.Perm (Fin n), (Perm.sign σ : R) * ∏ i ∈ Finset.univ.erase u, A i (σ i) =
      (A.updateRow u 1).det := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul]
  congr 1
  simp only [Matrix.transpose_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u), Matrix.updateRow_self,
    Pi.one_apply, one_mul]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [Matrix.updateRow_ne (Finset.ne_of_mem_erase hi)]

private theorem unique_not_mem_range_of_injective {m : ℕ} {r : Fin m → Fin (m + 1)}
    (hinj : Function.Injective r) : ∃! u : Fin (m + 1), u ∉ Set.range r := by
  have hcard : (Finset.univ.image r).card = m := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hcompl : (Finset.univ.image r)ᶜ.card = 1 := by
    rw [Finset.card_compl, hcard, Fintype.card_fin]
    omega
  rw [Finset.card_eq_one] at hcompl
  rcases hcompl with ⟨u, hu⟩
  refine ⟨u, ?_, ?_⟩
  · have hmem : u ∈ (Finset.univ.image r)ᶜ := hu ▸ Finset.mem_singleton_self u
    simp only [Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and,
      Set.mem_range, not_exists] at hmem ⊢
    exact hmem
  · intro v hv
    have hmem : v ∈ (Finset.univ.image r)ᶜ := by
      simp only [Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and,
        Set.mem_range, not_exists] at hv ⊢
      exact hv
    rw [hu, Finset.mem_singleton] at hmem
    exact hmem

private theorem card_injective_avoiding_eq_factorial (m : ℕ) (u : Fin (m + 1)) :
    (Finset.univ.filter
      (fun r : Fin m → Fin (m + 1) ↦ Function.Injective r ∧ u ∉ Set.range r)).card =
      m.factorial := by
  classical
  have hbij_card :
      (Finset.univ : Finset (Equiv.Perm (Fin m))).card =
      (Finset.univ.filter
        (fun r : Fin m → Fin (m + 1) ↦ Function.Injective r ∧ u ∉ Set.range r)).card := by
    refine Finset.card_bij (fun (π : Equiv.Perm (Fin m)) _ ↦ u.succAbove ∘ π) ?_ ?_ ?_
    · intro π _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        u.succAbove_right_injective.comp π.injective, ?_⟩
      rintro ⟨k, hk⟩
      exact Fin.succAbove_ne u (π k) hk
    · intro π₁ _ π₂ _ h
      ext k
      exact congr_arg Fin.val (u.succAbove_right_injective (congr_fun h k))
    · intro r hr
      rw [Finset.mem_filter] at hr
      have hex : ∀ k : Fin m, ∃ j : Fin m, u.succAbove j = r k := by
        intro k
        exact Fin.exists_succAbove_eq (fun h ↦ hr.2.2 ⟨k, h⟩)
      choose g hg using hex
      have hginj : Function.Injective g := by
        intro k₁ k₂ h
        apply hr.2.1
        rw [← hg k₁, ← hg k₂, h]
      refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj),
        Finset.mem_univ _, ?_⟩
      ext k
      exact congr_arg Fin.val (hg k)
  rw [← hbij_card, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

/-- **Universal degree-$(n-1)$ determinantal expansion**: for any $n \ge 1$ and any $n \times n$
matrix $A$ over a commutative ring $R$,
$\mathrm{APD}_{n-1}(A) = (n-1)! \sum_{u=0}^{n-1} \det(A^{(u)})$, where $A^{(u)}$ is obtained from
$A$ by replacing row $u$ with the all-ones vector $(1, \dots, 1)$. -/
theorem matrixApd_pred_eq_factorial_mul_sum_det (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) R) :
    matrixApd (n - 1) A =
      ((n - 1).factorial : R) * ∑ u : Fin n, (A.updateRow u 1).det := by
  classical
  rcases n with _ | m
  · omega
  rw [Nat.add_sub_cancel, matrixApd_def, apd_def]
  conv_lhs =>
    arg 2
    ext σ
    rw [matrixPermFunc_eq_sum, Fintype.sum_pow, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_filter_add_sum_filter_not Finset.univ Function.Injective]
  have hnoninj :
      ∑ r ∈ Finset.univ.filter (fun r : Fin m → Fin (m + 1) ↦ ¬ Function.Injective r),
        ∑ σ : Equiv.Perm (Fin (m + 1)),
          (Perm.sign σ : R) * ∏ k : Fin m, A (r k) (σ (r k)) = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    rw [Finset.mem_filter] at hr
    have hlt : (Finset.univ.image r).card < m := by
      have hne : (Finset.univ.image r).card ≠ (Finset.univ : Finset (Fin m)).card := by
        intro hcard
        exact hr.2 fun k₁ k₂ h ↦
          (Finset.card_image_iff.mp hcard) (Finset.mem_univ k₁) (Finset.mem_univ k₂) h
      have hle : (Finset.univ.image r).card ≤ m := by
        simpa using Finset.card_image_le (f := r) (s := Finset.univ)
      rw [Finset.card_univ, Fintype.card_fin] at hne
      omega
    exact sum_sign_mul_prod_eq_zero_of_image_card_le A r (by omega)
  rw [hnoninj, add_zero]
  have hpart :
      ∑ r ∈ Finset.univ.filter (fun r : Fin m → Fin (m + 1) ↦ Function.Injective r),
        ∑ σ : Equiv.Perm (Fin (m + 1)),
          (Perm.sign σ : R) * ∏ k : Fin m, A (r k) (σ (r k)) =
      ∑ u : Fin (m + 1),
        ∑ r ∈ Finset.univ.filter
          (fun r : Fin m → Fin (m + 1) ↦ Function.Injective r ∧ u ∉ Set.range r),
          ∑ σ : Equiv.Perm (Fin (m + 1)),
            (Perm.sign σ : R) * ∏ k : Fin m, A (r k) (σ (r k)) := by
    rw [Finset.sum_comm]
    have hpart_σ :
        ∀ σ : Equiv.Perm (Fin (m + 1)),
          ∑ r ∈ Finset.univ.filter (fun r : Fin m → Fin (m + 1) ↦ Function.Injective r),
            (Perm.sign σ : R) * ∏ k : Fin m, A (r k) (σ (r k)) =
          ∑ u : Fin (m + 1),
            ∑ r ∈ Finset.univ.filter
              (fun r : Fin m → Fin (m + 1) ↦ Function.Injective r ∧ u ∉ Set.range r),
              (Perm.sign σ : R) * ∏ k : Fin m, A (r k) (σ (r k)) := by
      intro σ
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases hinj : Function.Injective r
      · rcases unique_not_mem_range_of_injective hinj with ⟨u₀, hu₀, huniq⟩
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hinj)), Finset.sum_eq_single u₀]
        · exact (ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨hinj, hu₀⟩))).symm
        · intro u _ hne
          exact ite_eq_right_iff.mpr fun h ↦ False.elim (hne (huniq u h.2))
        · intro hu₀_mem
          exact absurd (Finset.mem_univ u₀) hu₀_mem
      · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hinj h))]
        refine (Finset.sum_eq_zero fun u _ ↦ ?_).symm
        exact ite_eq_right_iff.mpr (fun h ↦ False.elim (hinj h.1))
    simp_rw [hpart_σ]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
  rw [hpart, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hprod_eq :
      ∀ r ∈ Finset.univ.filter
        (fun r : Fin m → Fin (m + 1) ↦ Function.Injective r ∧ u ∉ Set.range r),
        ∀ σ : Equiv.Perm (Fin (m + 1)),
          ∏ k : Fin m, A (r k) (σ (r k)) =
            ∏ i ∈ Finset.univ.erase u, A i (σ i) := by
    intro r hr σ
    rw [Finset.mem_filter] at hr
    refine Finset.prod_bij (fun k _ ↦ r k) ?_ ?_ ?_ ?_
    · intro k _
      exact Finset.mem_erase.mpr ⟨fun hru ↦ hr.2.2 ⟨k, hru⟩, Finset.mem_univ _⟩
    · intro k₁ _ k₂ _ h
      exact hr.2.1 h
    · intro i hi
      rw [Finset.mem_erase] at hi
      have hcard : (Finset.univ.image r).card = m := by
        rw [Finset.card_image_of_injective _ hr.2.1, Finset.card_univ, Fintype.card_fin]
      have hsub : Finset.univ.image r ⊆ Finset.univ.erase u := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
        exact Finset.mem_erase.mpr ⟨fun hru ↦ hr.2.2 ⟨k, hru⟩, Finset.mem_univ _⟩
      have heq : Finset.univ.image r = Finset.univ.erase u :=
        Finset.eq_of_subset_of_card_le hsub (by simp [hcard])
      have hmem : i ∈ Finset.univ.image r := heq ▸ Finset.mem_erase.mpr hi
      rcases Finset.mem_image.mp hmem with ⟨k, _, rfl⟩
      exact ⟨k, Finset.mem_univ k, rfl⟩
    · intro _ _
      rfl
  have hsum_inner :
      ∑ r ∈ Finset.univ.filter
        (fun r : Fin m → Fin (m + 1) ↦ Function.Injective r ∧ u ∉ Set.range r),
        ∑ σ : Equiv.Perm (Fin (m + 1)),
          (Perm.sign σ : R) * ∏ k : Fin m, A (r k) (σ (r k)) =
      ∑ _r ∈ Finset.univ.filter
        (fun r : Fin m → Fin (m + 1) ↦ Function.Injective r ∧ u ∉ Set.range r),
        (A.updateRow u 1).det := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [← sum_sign_mul_prod_compl_eq_det_updateRow A u]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [hprod_eq r hr σ]
  rw [hsum_inner, Finset.sum_const, nsmul_eq_mul, card_injective_avoiding_eq_factorial]

/-- If row `0` of an $n \times n$ matrix $A$ ($n \ge 1$) consists entirely of $1$'s, then
$\mathrm{APD}_{n-1}(A) = (n-1)! \cdot \det(A)$. -/
theorem matrixApd_pred_eq_factorial_mul_det_of_row_zero_eq_one (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) R) (hrow : ∀ j : Fin n, A ⟨0, hn⟩ j = 1) :
    matrixApd (n - 1) A = ((n - 1).factorial : R) * A.det := by
  rw [matrixApd_pred_eq_factorial_mul_sum_det hn A]
  congr 1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [Fin.sum_univ_succ]
  have hzero : A.updateRow 0 1 = A := by
    ext i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · simpa [Matrix.updateRow_self] using (hrow j).symm
    · simp [Fin.succ_ne_zero i']
  have hrest : ∑ i : Fin m, (A.updateRow i.succ 1).det = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    refine Matrix.det_zero_of_row_eq (Fin.succ_ne_zero i).symm ?_
    ext j
    have h0 : (A.updateRow i.succ 1) 0 j = 1 := by
      rw [Matrix.updateRow_ne (Fin.succ_ne_zero i).symm]
      exact hrow j
    have hs : (A.updateRow i.succ 1) i.succ j = 1 := by
      rw [Matrix.updateRow_self, Pi.one_apply]
    rw [h0, hs]
  rw [hzero, hrest, add_zero]

/-- If $n \ge 2$, row `0` of $A$ is all $1$'s, and $(n-1)! \cdot \det(A) \neq 0$, then the first
appearance degree of $A$ is $m_1(A) = n - 1$. -/
theorem matrixFirstAppearanceDegree_eq_pred_of_row_zero_eq_one (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) R) (hrow : ∀ j : Fin n, A ⟨0, by omega⟩ j = 1)
    (hne : ((n - 1).factorial : R) * A.det ≠ 0) :
    matrixFirstAppearanceDegree A = ((n - 1 : ℕ) : WithTop ℕ) := by
  rw [matrixFirstAppearanceDegree_eq_coe_iff]
  refine ⟨by omega, ?_, fun k _ hkm ↦ matrixApd_eq_zero_of_lt (by omega) A⟩
  rw [matrixApd_pred_eq_factorial_mul_det_of_row_zero_eq_one (by omega) A hrow]
  exact hne

end UniversalApd

end Papers.arxiv_2512_18169
