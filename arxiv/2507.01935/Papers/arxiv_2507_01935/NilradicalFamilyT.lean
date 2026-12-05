module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Ladra, Andrés Pérez-Rodríguez, "A
   Frattini theory for evolution algebras", arXiv:2507.01935, https://arxiv.org/abs/2507.01935v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_01935.NilradicalBasic

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Nilradical in Family `𝒯_K`

Formalization of `lem:lem1`, `th:nilrad_dim1`, and `lem:annvsnilrad` in Section 3.0 of Manuel Ladra
and Andrés Pérez-Rodríguez, *A Frattini theory for evolution algebras*, `arXiv:2507.01935v1`.

## Main declarations

- **Derived square inside maximal nilpotent ideals (`lem:lem1`)**: `lem_lem1`.
- **Nilradical in family `𝒯_K` (`th:nilrad_dim1`)**: `tkNilradicalSubmodule`,
  `tkNilradicalSubmodule_eq_span`, `th_nilrad_dim1_ofMatrix`, `th_nilrad_dim1`,
  `finrank_quotient_nilradical_of_isFamilyT`.
- **Annihilator of `A²` (`lem:annvsnilrad`)**: `annOfSquareSubmodule`, `lem_annvsnilrad`.

## Source correspondence

- `frattini_evolution.tex` (, `arXiv:2507.01935v1`):
  -  (L279–285): `lem_lem1`.
  -  (L287–317): `tkNilradicalSubmodule`, `th_nilrad_dim1_ofMatrix`,
    `th_nilrad_dim1`, `finrank_quotient_nilradical_of_isFamilyT`.
  -  (L320–326): `annOfSquareSubmodule`, `lem_annvsnilrad`.

## Formalization Notes

None in these results.
-/

public section

namespace Papers.arxiv_2507_01935

open EvolutionAlgebra NonAssocAlgebra

/-! ### Nilradical in family `𝒯_K` (`lem:lem1`, `th:nilrad_dim1`, `lem:annvsnilrad`) -/

section FamilyTNilradical

variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

omit [IsScalarTower K A A] [SMulCommClass K A A] in
private theorem derivedSeries_two_eq_bot_of_isFamilyT [FiniteDimensional K A]
    (hT : IsFamilyT K A) : derivedSeries K A 2 = ⊥ := by
  obtain ⟨_, hsolv, _, hsq1⟩ := (isFamilyT_iff K A).mp hT
  by_contra hne
  have hle : derivedSeries K A 2 ≤ squareSubmodule K A := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, derivedSeries_succ, derivedSeries_one, mulSubmodule_le_iff]
    exact fun x _ y _ ↦ mul_mem_squareSubmodule x y
  have hfin_pos : 1 ≤ Module.finrank K (derivedSeries K A 2) :=
    Submodule.one_le_finrank_iff.mpr hne
  have heq : derivedSeries K A 2 = squareSubmodule K A :=
    Submodule.eq_of_le_of_finrank_le hle (by rw [hsq1]; omega)
  have hall : ∀ m ≥ 1, derivedSeries K A m = squareSubmodule K A := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases m with _ | m
      · exact derivedSeries_one K A
      · have h2 : mulSubmodule K (squareSubmodule K A) (squareSubmodule K A) =
            derivedSeries K A 2 := by
          rw [derivedSeries_succ, derivedSeries_one]
        rw [derivedSeries_succ, ih (by omega), h2, heq]
  obtain ⟨m, hm⟩ := hsolv
  rcases m with _ | m
  · rw [derivedSeries_zero] at hm
    have hsq_bot : squareSubmodule K A = ⊥ := le_bot_iff.mp (hm ▸ le_top)
    rw [hsq_bot, finrank_bot] at hsq1
    omega
  · rw [hall (m + 1) (by omega)] at hm
    rw [hm, finrank_bot] at hsq1
    omega

/-- In any algebra of family `𝒯_K`, the derived subalgebra `A²` is contained in every maximal
nilpotent ideal. -/
theorem lem_lem1 [FiniteDimensional K A] (hT : IsFamilyT K A) {N : Ideal K A}
    (hN : IsMaximalNilpotentIdeal K A N) : squareIdeal K A ≤ N := by
  obtain ⟨hev, _, _, hsq1⟩ := (isFamilyT_iff K A).mp hT
  by_contra hnot
  obtain ⟨ι, b, hb⟩ := hev
  have hN_le_ann : N ≤ annihilatorIdeal K A := by
    intro x hxN
    rw [← Ideal.mem_toSubmodule, toSubmodule_annihilatorIdeal,
      mem_annihilator_iff_support_subset K A b hb]
    intro i hi
    have hbi_mem : b i * b i ∈ N := by
      have hmul : b.repr x i • (b i * b i) ∈ N :=
        hb.mul_basis_eq_smul_mul_self x i ▸ N.mul_mem_right hxN (b i)
      simpa [inv_smul_smul₀ (mem_support_iff.mp hi)] using N.smul_mem (b.repr x i)⁻¹ hmul
    by_contra hbi0
    have hspan_le : Submodule.span K ({b i * b i} : Set A) ≤ squareSubmodule K A :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (mul_mem_squareSubmodule (b i) (b i)))
    have hsq_eq : Submodule.span K ({b i * b i} : Set A) = squareSubmodule K A :=
      Submodule.eq_of_le_of_finrank_eq hspan_le (by rw [finrank_span_singleton hbi0, hsq1])
    have hle : squareIdeal K A ≤ N := by
      change (squareIdeal K A).toSubmodule ≤ N.toSubmodule
      rw [squareIdeal_def, ← hsq_eq, Submodule.span_le, Set.singleton_subset_iff]
      exact hbi_mem
    exact hnot hle
  have hder2 : derivedSeries K A 2 = ⊥ := derivedSeries_two_eq_bot_of_isFamilyT hT
  have hsq_ab : ∀ x ∈ squareSubmodule K A, ∀ y ∈ squareSubmodule K A, x * y = 0 := by
    intro x hx y hy
    have hmem : x * y ∈ derivedSeries K A 2 := by
      rw [show (2 : ℕ) = 1 + 1 by rfl, derivedSeries_succ, derivedSeries_one]
      exact mul_mem_mulSubmodule hx hy
    rwa [hder2, Submodule.mem_bot] at hmem
  let M : Ideal K A := squareIdeal K A ⊔ N
  have hM_ab : ∀ x ∈ M, ∀ y ∈ M, x * y = 0 := by
    intro x hx y hy
    change x ∈ (squareIdeal K A ⊔ N).toSubmodule at hx
    change y ∈ (squareIdeal K A ⊔ N).toSubmodule at hy
    rw [Ideal.toSubmodule_sup] at hx hy
    rcases Submodule.mem_sup.mp hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    rcases Submodule.mem_sup.mp hy with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
    rw [add_mul, mul_add, mul_add]
    have h11 : x₁ * y₁ = 0 := hsq_ab x₁ (squareIdeal_def K A ▸ hx₁) y₁ (squareIdeal_def K A ▸ hy₁)
    have h12 : x₁ * y₂ = 0 := ((mem_annihilatorIdeal_iff K A).mp (hN_le_ann hy₂) x₁).2
    have h21 : x₂ * y₁ = 0 := ((mem_annihilatorIdeal_iff K A).mp (hN_le_ann hx₂) y₁).1
    have h22 : x₂ * y₂ = 0 := ((mem_annihilatorIdeal_iff K A).mp (hN_le_ann hx₂) y₂).1
    rw [h11, h12, h21, h22, add_zero, add_zero]
  have hM_nilp : NonAssocAlgebra.IsNilpotent K M := by
    refine ⟨2, by omega, ?_⟩
    rw [lowerPower_two, squareSubmodule_def, eq_bot_iff, mulSubmodule_le_iff]
    intro x _ y _
    rw [Submodule.mem_bot]
    exact Subtype.ext (hM_ab x.1 x.2 y.1 y.2)
  have hMN : M = N := ((isMaximalNilpotentIdeal_iff K A N).mp hN).2 M hM_nilp le_sup_right
  exact hnot (hMN ▸ le_sup_left)

/-- The codimension-1 nilradical submodule of `OfMatrix (tkMatrix k lam)`, defined as the kernel
of `x ↦ ∑ j : Fin k, lam (Fin.castLE hk j) * x (Fin.castLE hk j)`. -/
def tkNilradicalSubmodule {n : ℕ} (k : ℕ) (hk : k ≤ n) (lam : Fin n → K) :
    Submodule K (OfMatrix (tkMatrix k lam)) where
  carrier := {x | ∑ j : Fin k, lam (Fin.castLE hk j) * x (Fin.castLE hk j) = 0}
  add_mem' := fun {a b} ha hb ↦ by
    change ∑ j : Fin k, lam (Fin.castLE hk j) * (a + b : OfMatrix (tkMatrix k lam)) _ = 0
    simp only [ofMatrix_add_apply, mul_add, Finset.sum_add_distrib]
    rw [ha, hb, add_zero]
  zero_mem' := by
    change ∑ j : Fin k, lam (Fin.castLE hk j) * (0 : OfMatrix (tkMatrix k lam)) _ = 0
    simp [ofMatrix_zero_apply]
  smul_mem' := fun r x hx ↦ by
    change ∑ j : Fin k, lam (Fin.castLE hk j) * (r • x : OfMatrix (tkMatrix k lam)) _ = 0
    have h1 : ∀ j : Fin k,
        lam (Fin.castLE hk j) * (r • x : OfMatrix (tkMatrix k lam)) (Fin.castLE hk j) =
          r * (lam (Fin.castLE hk j) * x (Fin.castLE hk j)) := fun j ↦ by
      simp only [ofMatrix_smul_apply]; ring
    simp_rw [h1, ← Finset.mul_sum]
    rw [hx, mul_zero]

/-- Unfolding characterization of `tkNilradicalSubmodule`. -/
theorem tkNilradicalSubmodule_def {n : ℕ} (k : ℕ) (hk : k ≤ n) (lam : Fin n → K) :
    (tkNilradicalSubmodule k hk lam : Set (OfMatrix (tkMatrix k lam))) =
      {x | ∑ j : Fin k, lam (Fin.castLE hk j) * x (Fin.castLE hk j) = 0} := by
  rw [tkNilradicalSubmodule]
  rfl

@[simp, grind =] theorem mem_tkNilradicalSubmodule_iff {n : ℕ} (k : ℕ) (hk : k ≤ n)
    (lam : Fin n → K) (x : OfMatrix (tkMatrix k lam)) :
    x ∈ tkNilradicalSubmodule k hk lam ↔
      ∑ j : Fin k, lam (Fin.castLE hk j) * x (Fin.castLE hk j) = 0 := by
  rw [tkNilradicalSubmodule]
  rfl

/-- Explicit generator description of `tkNilradicalSubmodule`: it is spanned by
`{λ_j e_0 - λ_0 e_j | 1 ≤ j < k}` together with `{e_j | k ≤ j}`. -/
theorem tkNilradicalSubmodule_eq_span {n : ℕ} (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ n)
    (lam : Fin n → K) (hlam0 : lam ⟨0, by omega⟩ ≠ 0) :
    tkNilradicalSubmodule k hk lam =
      Submodule.span K
        ({v : OfMatrix (tkMatrix k lam) |
            ∃ j : Fin n, 1 ≤ j.val ∧ j.val < k ∧
              v = lam j • stdBasis (tkMatrix k lam) ⟨0, by omega⟩ -
                  lam ⟨0, by omega⟩ • stdBasis (tkMatrix k lam) j} ∪
         {v : OfMatrix (tkMatrix k lam) |
            ∃ j : Fin n, k ≤ j.val ∧ v = stdBasis (tkMatrix k lam) j}) := by
  let b := stdBasis (tkMatrix k lam)
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro x hx
    rw [mem_tkNilradicalSubmodule_iff] at hx
    have hx_eq : x =
        (∑ j : Fin n,
          if 1 ≤ j.val ∧ j.val < k then
            (-(x j / lam ⟨0, by omega⟩)) • (lam j • b ⟨0, by omega⟩ - lam ⟨0, by omega⟩ • b j)
          else 0) +
        (∑ j : Fin n, if k ≤ j.val then x j • b j else 0) := by
      funext r
      rw [ofMatrix_add_apply, ofMatrix_sum_apply, ofMatrix_sum_apply]
      by_cases hr0 : r.val = 0
      · have hr_eq : r = ⟨0, by omega⟩ := Fin.ext hr0
        rw [hr_eq]
        have hpart2 : (∑ j : Fin n, (if k ≤ j.val then x j • b j else 0) ⟨0, by omega⟩) = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          split_ifs with hj
          · have hne : (⟨0, by omega⟩ : Fin n) ≠ j := fun h ↦ by
              have := congrArg Fin.val h; dsimp at this; omega
            simp [b, stdBasis_apply, ofMatrix_smul_apply, hne]
          · rfl
        rw [hpart2, add_zero]
        have hterm : ∀ j : Fin n,
            (if 1 ≤ j.val ∧ j.val < k then
              (-(x j / lam ⟨0, by omega⟩)) • (lam j • b ⟨0, by omega⟩ - lam ⟨0, by omega⟩ • b j)
            else 0) ⟨0, by omega⟩ =
            if 1 ≤ j.val ∧ j.val < k then -(x j * lam j / lam ⟨0, by omega⟩) else 0 := fun j ↦ by
          split_ifs with hj
          · have hne : (⟨0, by omega⟩ : Fin n) ≠ j := fun h ↦ by
              have := congrArg Fin.val h; dsimp at this; omega
            simp only [ofMatrix_smul_apply, ofMatrix_sub_apply, b, stdBasis_apply, ↓reduceIte,
              hne, mul_one, mul_zero, sub_zero]
            ring
          · rfl
        simp_rw [hterm]
        have hsplit : (∑ j : Fin k, if j.val = 0 then 0 else
            lam (Fin.castLE hk j) * x (Fin.castLE hk j)) +
            lam ⟨0, by omega⟩ * x ⟨0, by omega⟩ =
            ∑ j : Fin k, lam (Fin.castLE hk j) * x (Fin.castLE hk j) := by
          have h1 : (∑ j : Fin k, if j.val = 0 then lam (Fin.castLE hk j) * x (Fin.castLE hk j)
              else 0) = lam ⟨0, by omega⟩ * x ⟨0, by omega⟩ := by
            rw [Finset.sum_eq_single ⟨0, by omega⟩]
            · simp
            · intro j _ hj; have hv : j.val ≠ 0 := fun h0 ↦ hj (Fin.ext h0); simp [hv]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [← h1, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs <;> ring
        have htail_eq : (∑ j : Fin k, if j.val = 0 then 0 else
            lam (Fin.castLE hk j) * x (Fin.castLE hk j)) =
            -(lam ⟨0, by omega⟩ * x ⟨0, by omega⟩) := by
          rw [hx] at hsplit
          exact eq_neg_of_add_eq_zero_left hsplit
        have hsum_k : (∑ j : Fin n,
            if 1 ≤ j.val ∧ j.val < k then -(x j * lam j / lam ⟨0, by omega⟩) else 0) =
            -(∑ j : Fin k, if j.val = 0 then 0 else
              lam (Fin.castLE hk j) * x (Fin.castLE hk j)) / lam ⟨0, by omega⟩ := by
          have hImg : Finset.univ.filter (fun j : Fin n ↦ 1 ≤ j.val ∧ j.val < k) =
              (Finset.univ.filter (fun j : Fin k ↦ j.val ≠ 0)).image (Fin.castLE hk) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · rintro ⟨h1, h2⟩; exact ⟨⟨j.val, h2⟩, Nat.ne_of_gt h1, by ext; rfl⟩
            · rintro ⟨i, hi, rfl⟩; exact ⟨Nat.pos_of_ne_zero hi, i.isLt⟩
          rw [← Finset.sum_filter, hImg,
            Finset.sum_image (fun a _ b' _ hab ↦ Fin.castLE_injective hk hab),
            Finset.sum_filter, neg_div, div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hj : j.val = 0
          · simp [hj]
          · simp only [hj, ne_eq, not_false_eq_true, ↓reduceIte]; ring
        rw [hsum_k, htail_eq, neg_neg, mul_div_cancel_left₀ _ hlam0]
      · by_cases hrk : r.val < k
        · have hpart2 : (∑ j : Fin n, (if k ≤ j.val then x j • b j else 0) r) = 0 := by
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            split_ifs with hj
            · have hne : r ≠ j := fun h ↦ by rw [h] at hrk; omega
              simp [b, stdBasis_apply, ofMatrix_smul_apply, hne]
            · rfl
          rw [hpart2, add_zero]
          rw [Finset.sum_eq_single r]
          · have hr1 : 1 ≤ r.val ∧ r.val < k := ⟨by omega, hrk⟩
            have hrne0 : r ≠ ⟨0, by omega⟩ := fun h ↦ hr0 (congrArg Fin.val h)
            simp only [hr1, and_self, ↓reduceIte, ofMatrix_smul_apply, ofMatrix_sub_apply, b,
              stdBasis_apply, hrne0, mul_zero, mul_one, zero_sub]
            field_simp [hlam0]
          · intro j _ hjr
            split_ifs with hj
            · have hrne0 : r ≠ ⟨0, by omega⟩ := fun h ↦ hr0 (congrArg Fin.val h)
              simp [b, stdBasis_apply, ofMatrix_smul_apply, ofMatrix_sub_apply, hrne0, hjr.symm]
            · rfl
          · intro hr; exact absurd (Finset.mem_univ r) hr
        · have hpart1 : (∑ j : Fin n, (if 1 ≤ j.val ∧ j.val < k then
              (-(x j / lam ⟨0, by omega⟩)) • (lam j • b ⟨0, by omega⟩ - lam ⟨0, by omega⟩ • b j)
              else 0) r) = 0 := by
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            split_ifs with hj
            · have hrne0 : r ≠ ⟨0, by omega⟩ := fun h ↦ hr0 (congrArg Fin.val h)
              have hrnej : r ≠ j := fun h ↦ hrk (h ▸ hj.2)
              simp [b, stdBasis_apply, ofMatrix_smul_apply, ofMatrix_sub_apply, hrne0, hrnej]
            · rfl
          rw [hpart1, zero_add]
          rw [Finset.sum_eq_single r]
          · have hrge : k ≤ r.val := Nat.le_of_not_lt hrk
            simp [hrge, b, stdBasis_apply, ofMatrix_smul_apply]
          · intro j _ hjr
            split_ifs with hj
            · simp [b, stdBasis_apply, ofMatrix_smul_apply, hjr.symm]
            · rfl
          · intro hr; exact absurd (Finset.mem_univ r) hr
    rw [hx_eq]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun j _ ↦ ?_)
      (Submodule.sum_mem _ fun j _ ↦ ?_)
    · split_ifs with hj
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨j, hj.1, hj.2, rfl⟩))
      · exact Submodule.zero_mem _
    · split_ifs with hj
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨j, hj, rfl⟩))
      · exact Submodule.zero_mem _
  · rintro v (⟨j, hj1, hjk, rfl⟩ | ⟨j, hjk, rfl⟩)
    · rw [SetLike.mem_coe, mem_tkNilradicalSubmodule_iff]
      have hterm : ∀ r : Fin k,
          lam (Fin.castLE hk r) *
            (lam j • b ⟨0, by omega⟩ - lam ⟨0, by omega⟩ • b j) (Fin.castLE hk r) =
          (if r = ⟨0, by omega⟩ then lam ⟨0, by omega⟩ * lam j else 0) -
          (if r = ⟨j.val, hjk⟩ then lam j * lam ⟨0, by omega⟩ else 0) := fun r ↦ by
        simp only [ofMatrix_sub_apply, ofMatrix_smul_apply, b, stdBasis_apply]
        by_cases h1 : r = ⟨0, by omega⟩
        · rcases h1 with rfl
          have hr : Fin.castLE hk ⟨0, by omega⟩ = ⟨0, by omega⟩ := rfl
          have hne1 : (⟨0, by omega⟩ : Fin n) ≠ j := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          have hne2 : (⟨0, by omega⟩ : Fin k) ≠ ⟨j.val, hjk⟩ := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          rw [hr]
          simp only [hne1, hne2, ↓reduceIte]; ring
        · by_cases h2 : r = ⟨j.val, hjk⟩
          · rcases h2 with rfl
            have hr : Fin.castLE hk ⟨j.val, hjk⟩ = j := Fin.ext rfl
            have hne1 : j ≠ ⟨0, by omega⟩ := fun h ↦ by
              have := congrArg Fin.val h; dsimp at this; omega
            have hne2 : (⟨j.val, hjk⟩ : Fin k) ≠ ⟨0, by omega⟩ := fun h ↦ by
              have := congrArg Fin.val h; dsimp at this; omega
            rw [hr]
            simp only [hne1, hne2, ↓reduceIte]; ring
          · have hr0 : Fin.castLE hk r ≠ ⟨0, by omega⟩ := fun h ↦
              h1 (Fin.ext (by simpa using congrArg Fin.val h))
            have hrj : Fin.castLE hk r ≠ j := fun h ↦
              h2 (Fin.ext (by simpa using congrArg Fin.val h))
            simp only [h1, h2, hr0, hrj, ↓reduceIte]; ring
      change ∑ r : Fin k, lam (Fin.castLE hk r) *
        (lam j • b ⟨0, by omega⟩ - lam ⟨0, by omega⟩ • b j) (Fin.castLE hk r) = 0
      simp_rw [hterm, Finset.sum_sub_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    · rw [SetLike.mem_coe, mem_tkNilradicalSubmodule_iff]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hne : Fin.castLE hk r ≠ j := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      simp [stdBasis_apply, hne]

private theorem tk_mul_eq_smul_u {n : ℕ} (k : ℕ) (lam : Fin n → K)
    (x y : OfMatrix (tkMatrix k lam)) :
    x * y = (∑ i : Fin n, lam i * (x i * y i)) •
      (∑ j : Fin n, if j.val < k then stdBasis (tkMatrix k lam) j else 0) := by
  let b := stdBasis (tkMatrix k lam)
  funext r
  rw [ofMatrix_smul_apply, ofMatrix_sum_apply]
  change (∑ i : Fin n, tkMatrix k lam i r * (x i * y i)) = _
  have hsum : (∑ j : Fin n, (if j.val < k then b j else 0) r) = if r.val < k then 1 else 0 := by
    rw [Finset.sum_eq_single r]
    · by_cases hr : r.val < k <;> simp [hr, b, stdBasis_apply, ofMatrix_zero_apply]
    · intro j _ hjr
      by_cases hj : j.val < k <;> simp [hj, b, stdBasis_apply, ofMatrix_zero_apply, hjr.symm]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  rw [hsum]
  by_cases hr : r.val < k
  · simp only [hr, ↓reduceIte, mul_one, tkMatrix_apply]
  · simp only [hr, ↓reduceIte, mul_zero, tkMatrix_apply, zero_mul, Finset.sum_const_zero]

private theorem tk_mul_u_eq {n : ℕ} (k : ℕ) (hk : k ≤ n) (lam : Fin n → K)
    (x : OfMatrix (tkMatrix k lam)) :
    x * (∑ j : Fin n, if j.val < k then stdBasis (tkMatrix k lam) j else 0) =
      (∑ j : Fin k, lam (Fin.castLE hk j) * x (Fin.castLE hk j)) •
        (∑ j : Fin n, if j.val < k then stdBasis (tkMatrix k lam) j else 0) := by
  let b := stdBasis (tkMatrix k lam)
  let u : OfMatrix (tkMatrix k lam) := ∑ j : Fin n, if j.val < k then b j else 0
  rw [tk_mul_eq_smul_u]
  congr 1
  have hu : ∀ i : Fin n, u i = if i.val < k then 1 else 0 := fun i ↦ by
    dsimp only [u]
    rw [ofMatrix_sum_apply, Finset.sum_eq_single i]
    · by_cases hi : i.val < k <;> simp [hi, b, stdBasis_apply, ofMatrix_zero_apply]
    · intro j _ hji
      by_cases hj : j.val < k <;> simp [hj, b, stdBasis_apply, ofMatrix_zero_apply, hji.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hterm : ∀ i : Fin n, lam i * (x i * u i) = if i.val < k then lam i * x i else 0 := fun i ↦ by
    rw [hu i]; split_ifs <;> ring
  change (∑ i : Fin n, lam i * (x i * u i)) = _
  simp_rw [hterm, ← Finset.sum_filter]
  have hImg : Finset.univ.image (Fin.castLE hk) =
    Finset.univ.filter (fun j : Fin n ↦ j.val < k) := by
    ext j
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ r.isLt, fun hj ↦ ⟨⟨j.val, hj⟩, by ext; rfl⟩⟩
  rw [← hImg, Finset.sum_image (fun a _ b' _ hab ↦ Fin.castLE_injective hk hab)]

private theorem tk_u_ne_zero {n : ℕ} (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ n) (lam : Fin n → K) :
    (∑ j : Fin n, if j.val < k then stdBasis (tkMatrix k lam) j else 0 :
      OfMatrix (tkMatrix k lam)) ≠ 0 := by
  intro hu
  have h0 : (∑ j : Fin n, if j.val < k then stdBasis (tkMatrix k lam) j else 0 :
      OfMatrix (tkMatrix k lam)) ⟨0, by omega⟩ = 0 := by
    rw [hu]; rfl
  rw [ofMatrix_sum_apply, Finset.sum_eq_single (⟨0, by omega⟩ : Fin n)] at h0
  · simp [show 0 < k by omega, stdBasis_apply] at h0
  · intro r _ hr
    by_cases hrk : r.val < k <;> simp [hrk, stdBasis_apply, ofMatrix_zero_apply, hr.symm]
  · intro hr; exact absurd (Finset.mem_univ _) hr

omit [IsScalarTower K A A] [SMulCommClass K A A] in
private theorem nilradical_toSubmodule_map {B : Type*} [NonUnitalNonAssocRing B] [Module K B]
    (e : A ≃ₙₐ[K] B) (hA : HasUniqueMaximalNilpotentIdeal K A) :
    (nilradical K A).toSubmodule.map (toLinearEquiv e).toLinearMap =
      (nilradical K B).toSubmodule := by
  rw [← nilradical_map e hA]
  ext y
  simp only [Submodule.mem_map, Ideal.mem_toSubmodule, LinearEquiv.coe_coe, toLinearEquiv_apply]
  rfl

/-- Explicit nilradical characterization on `OfMatrix (tkMatrix k lam)` when `2 ≤ k ≤ n`,
`∑_{j<k} λ_j = 0`, and `λ_j ≠ 0` for all `j < k`. -/
theorem th_nilrad_dim1_ofMatrix {n : ℕ} (k : ℕ) (hk2 : 2 ≤ k) (hk : k ≤ n) (lam : Fin n → K)
    (hsum : ∑ j : Fin k, lam (Fin.castLE hk j) = 0)
    (hpos : ∀ j : Fin k, lam (Fin.castLE hk j) ≠ 0) :
    HasUniqueMaximalNilpotentIdeal K (OfMatrix (tkMatrix k lam)) ∧
    (nilradical K (OfMatrix (tkMatrix k lam))).toSubmodule = tkNilradicalSubmodule k hk lam ∧
    Module.finrank K
      (OfMatrix (tkMatrix k lam) ⧸ (nilradical K (OfMatrix (tkMatrix k lam))).toSubmodule) = 1 := by
  let b := stdBasis (tkMatrix k lam)
  let u : OfMatrix (tkMatrix k lam) := ∑ j : Fin n, if j.val < k then b j else 0
  have hlam0 : lam ⟨0, by omega⟩ ≠ 0 := hpos ⟨0, by omega⟩
  have hT : IsFamilyT K (OfMatrix (tkMatrix k lam)) :=
    isFamilyT_ofMatrix_tkMatrix k (by omega) hk lam hsum ⟨⟨0, by omega⟩, hlam0⟩
  obtain ⟨_, _, hnotnilp, _⟩ := (isFamilyT_iff K (OfMatrix (tkMatrix k lam))).mp hT
  have hu0 : u ≠ 0 := tk_u_ne_zero k (by omega) hk lam
  have hu_mem : u ∈ tkNilradicalSubmodule k hk lam := by
    rw [mem_tkNilradicalSubmodule_iff]
    have hu_apply : ∀ j : Fin k, u (Fin.castLE hk j) = 1 := fun j ↦ by
      dsimp only [u]
      rw [ofMatrix_sum_apply, Finset.sum_eq_single (Fin.castLE hk j)]
      · simp [j.isLt, b, stdBasis_apply]
      · intro r _ hr
        by_cases hrk : r.val < k <;> simp [hrk, b, stdBasis_apply, ofMatrix_zero_apply, hr.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hu_apply, mul_one]
    exact hsum
  let N : Ideal K (OfMatrix (tkMatrix k lam)) :=
    Ideal.ofMulMem (tkNilradicalSubmodule k hk lam)
      (fun a x _ ↦ by
        rw [tk_mul_eq_smul_u]
        exact (tkNilradicalSubmodule k hk lam).smul_mem _ hu_mem)
      (fun x _ a ↦ by
        rw [tk_mul_eq_smul_u]
        exact (tkNilradicalSubmodule k hk lam).smul_mem _ hu_mem)
  have hN_sub : N.toSubmodule = tkNilradicalSubmodule k hk lam := Ideal.toSubmodule_ofMulMem _ _ _
  have hN_nilp : NonAssocAlgebra.IsNilpotent K N := by
    have hsq_u : ∀ z : N, z ∈ lowerPower K N 2 →
        z.1 ∈ Submodule.span K ({u} : Set (OfMatrix (tkMatrix k lam))) := by
      intro z hz
      rw [lowerPower_two, squareSubmodule_def] at hz
      have hsub : mulSubmodule K (⊤ : Submodule K N) ⊤ ≤
          (Submodule.span K ({u} : Set (OfMatrix (tkMatrix k lam)))).comap
            (Ideal.homToLinearMap N.subtype) := by
        rw [mulSubmodule_le_iff]
        intro a _ c _
        change a.1 * c.1 ∈ Submodule.span K ({u} : Set (OfMatrix (tkMatrix k lam)))
        rw [tk_mul_eq_smul_u]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u))
      exact hsub hz
    have hmul_zero : ∀ w z : N,
        w.1 ∈ Submodule.span K ({u} : Set (OfMatrix (tkMatrix k lam))) → w * z = 0 := by
      intro w z hw
      rcases Submodule.mem_span_singleton.mp hw with ⟨c, hc⟩
      apply Subtype.ext
      change w.1 * z.1 = 0
      rw [← hc, smul_mul_assoc, (isNaturalBasis_stdBasis _).comm u z.1, tk_mul_u_eq k hk lam z.1]
      have hzN : ∑ j : Fin k, lam (Fin.castLE hk j) * z.1 (Fin.castLE hk j) = 0 :=
        (mem_tkNilradicalSubmodule_iff k hk lam z.1).mp z.2
      rw [hzN, zero_smul, smul_zero]
    have hcomm : ∀ w z : N, w * z = z * w := fun w z ↦
      Subtype.ext ((isNaturalBasis_stdBasis _).comm w.1 z.1)
    exact isNilpotent_of_lowerPower_two_mul_eq_zero
      (fun x hx y ↦ hmul_zero x y (hsq_u x hx))
      (fun x y hy ↦ by rw [hcomm]; exact hmul_zero y x (hsq_u y hy))
  let φ : OfMatrix (tkMatrix k lam) →ₗ[K] K :=
    LinearMap.mk
      (AddHom.mk
        (fun x : OfMatrix (tkMatrix k lam) ↦
          ∑ j : Fin k, lam (Fin.castLE hk j) * x (Fin.castLE hk j))
        (fun x y ↦ by simp only [ofMatrix_add_apply, mul_add, Finset.sum_add_distrib]))
      (fun r x ↦ by
        simp only [ofMatrix_smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring)
  have hphi_surj : Function.Surjective φ := by
    intro c
    refine ⟨(c / lam ⟨0, by omega⟩) • b ⟨0, by omega⟩, ?_⟩
    change ∑ j : Fin k, lam (Fin.castLE hk j) *
      ((c / lam ⟨0, by omega⟩) • b ⟨0, by omega⟩) (Fin.castLE hk j) = c
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · have hle0 : Fin.castLE hk ⟨0, by omega⟩ = ⟨0, by omega⟩ := rfl
      simp only [ofMatrix_smul_apply, b, stdBasis_apply, hle0, ↓reduceIte, mul_one]
      field_simp [hlam0]
    · intro j _ hj
      have hne : Fin.castLE hk j ≠ ⟨0, by omega⟩ := fun h ↦
        hj (Fin.ext (by simpa using congrArg Fin.val h))
      simp [ofMatrix_smul_apply, b, stdBasis_apply, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hker : LinearMap.ker φ = tkNilradicalSubmodule k hk lam := by
    ext x
    rw [LinearMap.mem_ker, mem_tkNilradicalSubmodule_iff]
    rfl
  have hcodim :
      Module.finrank K (OfMatrix (tkMatrix k lam) ⧸ tkNilradicalSubmodule k hk lam) = 1 := by
    rw [← hker]
    have eQ : (OfMatrix (tkMatrix k lam) ⧸ LinearMap.ker φ) ≃ₗ[K] K :=
      φ.quotKerEquivOfSurjective hphi_surj
    rw [eQ.finrank_eq, Module.finrank_self]
  have : FiniteDimensional K (OfMatrix (tkMatrix k lam)) := Module.Finite.of_basis b
  have hN_max : IsMaximalNilpotentIdeal K (OfMatrix (tkMatrix k lam)) N := by
    rw [isMaximalNilpotentIdeal_iff]
    refine ⟨hN_nilp, fun J hJn hNJ ↦ ?_⟩
    by_contra hne
    have hlt : N.toSubmodule < J.toSubmodule :=
      lt_of_le_of_ne hNJ fun hEq ↦ hne (Ideal.toSubmodule_injective hEq.symm)
    have hfinN : Module.finrank K N.toSubmodule + 1 =
        Module.finrank K (OfMatrix (tkMatrix k lam)) := by
      have h := Submodule.finrank_quotient_add_finrank N.toSubmodule
      rw [hN_sub, hcodim, add_comm] at h
      exact h
    have hfinJ : Module.finrank K N.toSubmodule < Module.finrank K J.toSubmodule :=
      Submodule.finrank_lt_finrank_of_lt hlt
    have hfinJ_le : Module.finrank K J.toSubmodule ≤
        Module.finrank K (OfMatrix (tkMatrix k lam)) :=
      Submodule.finrank_le J.toSubmodule
    have hJtop : J = ⊤ := Ideal.toSubmodule_injective
      (Submodule.eq_top_of_finrank_eq (by omega))
    exact hnotnilp (isNilpotent_top_iff.mp (hJtop ▸ hJn))
  have huniq : HasUniqueMaximalNilpotentIdeal K (OfMatrix (tkMatrix k lam)) := by
    rw [hasUniqueMaximalNilpotentIdeal_iff]
    refine ⟨N, hN_max, fun M hM ↦ ?_⟩
    have hM' := (isMaximalNilpotentIdeal_iff K (OfMatrix (tkMatrix k lam)) M).mp hM
    have hM_le : M ≤ N := by
      intro x hxM
      change x ∈ tkNilradicalSubmodule k hk lam
      rw [mem_tkNilradicalSubmodule_iff]
      by_contra hphi0
      have huM : u ∈ M := by
        have hsqM : squareIdeal K (OfMatrix (tkMatrix k lam)) ≤ M := lem_lem1 hT hM
        have hb0 : b ⟨0, by omega⟩ * b ⟨0, by omega⟩ ∈
            squareIdeal K (OfMatrix (tkMatrix k lam)) :=
          mem_squareIdeal_iff.mpr (mul_mem_squareSubmodule _ _)
        have hsmul : (lam ⟨0, by omega⟩)⁻¹ • (b ⟨0, by omega⟩ * b ⟨0, by omega⟩) ∈ M :=
          M.smul_mem _ (hsqM hb0)
        rwa [stdBasis_mul_self_tkMatrix, inv_smul_smul₀ hlam0] at hsmul
      let uM : M := ⟨u, huM⟩
      let xM : M := ⟨x, hxM⟩
      have hu_rp : ∀ r ≥ 1, uM ∈ rightPower K M r := by
        intro r hr
        induction r with
        | zero => omega
        | succ r ih =>
          rcases r with _ | r
          · rw [rightPower_one]; exact Submodule.mem_top
          · rw [rightPower_succ K M (by omega)]
            have hmul : uM * xM = (φ x) • uM := by
              apply Subtype.ext
              change u * x = (φ x) • u
              rw [(isNaturalBasis_stdBasis _).comm, tk_mul_u_eq k hk lam x]
              rfl
            have hmem : (φ x) • uM ∈ mulSubmodule K (rightPower K M (r + 1)) ⊤ :=
              hmul ▸ mul_mem_mulSubmodule (ih (by omega)) Submodule.mem_top
            have hmem2 := Submodule.smul_mem _ (φ x)⁻¹ hmem
            have hsm : (φ x)⁻¹ • ((φ x) • uM) = uM :=
              Subtype.ext (inv_smul_smul₀ hphi0 u)
            exact hsm ▸ hmem2
      obtain ⟨m, hm1, hm⟩ := hM'.1.isRightNilpotent
      have hbot := hu_rp m hm1
      rw [hm, Submodule.mem_bot] at hbot
      exact hu0 (congrArg Subtype.val hbot)
    exact (hM'.2 N hN_nilp hM_le).symm
  have hnil_eq : nilradical K (OfMatrix (tkMatrix k lam)) = N :=
    nilradical_eq_of_isMaximalNilpotentIdeal huniq hN_max
  refine ⟨huniq, ?_, ?_⟩
  · rw [hnil_eq, hN_sub]
  · rw [hnil_eq, hN_sub, hcodim]

/-- **Theorem `th:nilrad_dim1`**: every finite-dimensional evolution algebra in `𝒯_K` has a unique
maximal nilpotent ideal (i.e., its nilradical exists). -/
theorem th_nilrad_dim1 [FiniteDimensional K A] (hT : IsFamilyT K A) :
    HasUniqueMaximalNilpotentIdeal K A := by
  obtain ⟨n, k, hk2, hk, lam, hsum, hpos, ⟨e⟩⟩ := prop_T_parameters hT
  exact (hasUniqueMaximalNilpotentIdeal_congr e).mpr
    (th_nilrad_dim1_ofMatrix k hk2 hk lam hsum hpos).1

/-- For every finite-dimensional algebra `A ∈ 𝒯_K`, its nilradical has codimension 1. -/
theorem finrank_quotient_nilradical_of_isFamilyT [FiniteDimensional K A] (hT : IsFamilyT K A) :
    Module.finrank K (A ⧸ (nilradical K A).toSubmodule) = 1 := by
  obtain ⟨n, k, hk2, hk, lam, hsum, hpos, ⟨e⟩⟩ := prop_T_parameters hT
  have hres := th_nilrad_dim1_ofMatrix k hk2 hk lam hsum hpos
  have hA : HasUniqueMaximalNilpotentIdeal K A := th_nilrad_dim1 hT
  have hmap : (nilradical K A).toSubmodule.map (toLinearEquiv e).toLinearMap =
      (nilradical K (OfMatrix (tkMatrix k lam))).toSubmodule :=
    nilradical_toSubmodule_map e hA
  let eQ : (A ⧸ (nilradical K A).toSubmodule) ≃ₗ[K]
      (OfMatrix (tkMatrix k lam) ⧸ (nilradical K (OfMatrix (tkMatrix k lam))).toSubmodule) :=
    LinearEquiv.ofBijective
      (Submodule.mapQ (nilradical K A).toSubmodule
        (nilradical K (OfMatrix (tkMatrix k lam))).toSubmodule (toLinearEquiv e).toLinearMap
        (by rw [← hmap]; exact Submodule.le_comap_map _ _))
      ⟨by
        rw [← LinearMap.ker_eq_bot, Submodule.ker_mapQ, eq_bot_iff]
        intro q hq
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
        rcases Submodule.mem_map.mp hq with ⟨x', hx', hxx'⟩
        rw [Submodule.mem_comap] at hx'
        have hmem : toLinearEquiv e x' ∈ (nilradical K A).toSubmodule.map
            (toLinearEquiv e).toLinearMap := by
          rw [hmap]; exact hx'
        rcases Submodule.mem_map.mp hmem with ⟨y, hy, hyx'⟩
        have hx'nil : x' ∈ (nilradical K A).toSubmodule :=
          ((toLinearEquiv e).injective hyx') ▸ hy
        have hmk0 : (nilradical K A).toSubmodule.mkQ x' = 0 :=
          (Submodule.Quotient.mk_eq_zero _).mpr hx'nil
        rw [Submodule.mem_bot, ← hxx', hmk0],
       by
        intro q
        obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
        refine ⟨Submodule.Quotient.mk (e.symm y), ?_⟩
        simp [Submodule.mapQ_apply, toLinearEquiv_apply]⟩
  rw [eQ.finrank_eq, hres.2.2]

variable (K A)

/-- The two-sided annihilator of the derived subalgebra `A²` inside `A`. -/
def annOfSquareSubmodule : Submodule K A where
  carrier := {x : A | ∀ y ∈ squareSubmodule K A, x * y = 0 ∧ y * x = 0}
  add_mem' := fun {a b} ha hb y hy ↦
    ⟨by rw [add_mul, (ha y hy).1, (hb y hy).1, add_zero],
     by rw [mul_add, (ha y hy).2, (hb y hy).2, add_zero]⟩
  zero_mem' := fun y _ ↦ ⟨zero_mul y, mul_zero y⟩
  smul_mem' := fun r x hx y hy ↦
    ⟨by rw [smul_mul_assoc, (hx y hy).1, smul_zero],
     by rw [mul_smul_comm, (hx y hy).2, smul_zero]⟩

/-- Unfolding characterization of `annOfSquareSubmodule`. -/
theorem annOfSquareSubmodule_def :
    (annOfSquareSubmodule K A : Set A) =
      {x : A | ∀ y ∈ squareSubmodule K A, x * y = 0 ∧ y * x = 0} := by
  rw [annOfSquareSubmodule]
  rfl

variable {K A}

@[simp, grind =] theorem mem_annOfSquareSubmodule_iff {x : A} :
    x ∈ annOfSquareSubmodule K A ↔ ∀ y ∈ squareSubmodule K A, x * y = 0 ∧ y * x = 0 := by
  rw [annOfSquareSubmodule]
  rfl

/-- **Corollary `lem:annvsnilrad`**: for any finite-dimensional evolution algebra `A ∈ 𝒯_K`,
the annihilator of `A²` coincides with `nilradical K A`. -/
theorem lem_annvsnilrad [FiniteDimensional K A] (hT : IsFamilyT K A) :
    annOfSquareSubmodule K A = (nilradical K A).toSubmodule := by
  obtain ⟨n, k, hk2, hk, lam, hsum, hpos, ⟨e⟩⟩ := prop_T_parameters hT
  let b := stdBasis (tkMatrix k lam)
  let u : OfMatrix (tkMatrix k lam) := ∑ j : Fin n, if j.val < k then b j else 0
  have hlam0 : lam ⟨0, by omega⟩ ≠ 0 := hpos ⟨0, by omega⟩
  have hres := th_nilrad_dim1_ofMatrix k hk2 hk lam hsum hpos
  have hu0 : u ≠ 0 := tk_u_ne_zero k (by omega) hk lam
  have hsqB : squareSubmodule K (OfMatrix (tkMatrix k lam)) =
      Submodule.span K ({u} : Set (OfMatrix (tkMatrix k lam))) := by
    rw [squareSubmodule_eq_span_mul_self (R := K) b (isNaturalBasis_stdBasis _)]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨i, rfl⟩
      change b i * b i ∈ Submodule.span K ({u} : Set (OfMatrix (tkMatrix k lam)))
      rw [stdBasis_mul_self_tkMatrix]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u))
    · rw [Set.singleton_subset_iff]
      have hmem : b ⟨0, by omega⟩ * b ⟨0, by omega⟩ ∈
          Submodule.span K (Set.range fun i ↦ b i * b i) :=
        Submodule.subset_span ⟨⟨0, by omega⟩, rfl⟩
      rw [stdBasis_mul_self_tkMatrix] at hmem
      simpa [u, inv_smul_smul₀ hlam0] using Submodule.smul_mem _ (lam ⟨0, by omega⟩)⁻¹ hmem
  have hannB : annOfSquareSubmodule K (OfMatrix (tkMatrix k lam)) =
      (nilradical K (OfMatrix (tkMatrix k lam))).toSubmodule := by
    rw [hres.2.1]
    ext x
    rw [mem_annOfSquareSubmodule_iff, mem_tkNilradicalSubmodule_iff, hsqB]
    constructor
    · intro hx
      have hxu : x * u = 0 := (hx u (Submodule.subset_span (Set.mem_singleton u))).1
      rw [tk_mul_u_eq k hk lam x] at hxu
      exact (smul_eq_zero.mp hxu).resolve_right hu0
    · intro hx y hy
      rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩
      have hxu : x * u = 0 := by rw [tk_mul_u_eq k hk lam x, hx, zero_smul]
      exact ⟨by rw [mul_smul_comm, hxu, smul_zero],
        by rw [smul_mul_assoc, (isNaturalBasis_stdBasis _).comm, hxu, smul_zero]⟩
  have hA : HasUniqueMaximalNilpotentIdeal K A := th_nilrad_dim1 hT
  have hnil_map : (nilradical K A).toSubmodule.map (toLinearEquiv e).toLinearMap =
      (nilradical K (OfMatrix (tkMatrix k lam))).toSubmodule :=
    nilradical_toSubmodule_map e hA
  have hann_map : (annOfSquareSubmodule K A).map (toLinearEquiv e).toLinearMap =
      annOfSquareSubmodule K (OfMatrix (tkMatrix k lam)) := by
    ext y
    simp only [Submodule.mem_map, mem_annOfSquareSubmodule_iff, LinearEquiv.coe_coe,
      toLinearEquiv_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩ z hz
      rw [← squareSubmodule_map e] at hz
      rcases Submodule.mem_map.mp hz with ⟨w, hw, rfl⟩
      simp only [LinearEquiv.coe_coe, toLinearEquiv_apply]
      exact ⟨by rw [← map_mul e x w, (hx w hw).1, map_zero],
        by rw [← map_mul e w x, (hx w hw).2, map_zero]⟩
    · intro hy
      refine ⟨e.symm y, fun w hw ↦ ?_, e.apply_symm_apply y⟩
      have hzw : e w ∈ squareSubmodule K (OfMatrix (tkMatrix k lam)) := by
        rw [← squareSubmodule_map e]
        exact Submodule.mem_map.mpr ⟨w, hw, rfl⟩
      have h1 := (hy (e w) hzw).1
      have h2 := (hy (e w) hzw).2
      have hinj : Function.Injective e := EquivLike.injective e
      exact ⟨hinj (by rw [map_mul e (e.symm y) w, e.apply_symm_apply, h1, map_zero]),
        hinj (by rw [map_mul e w (e.symm y), e.apply_symm_apply, h2, map_zero])⟩
  exact Submodule.map_injective_of_injective (toLinearEquiv e).injective
    (hann_map.trans (hannB.trans hnil_map.symm))

end FamilyTNilradical

end Papers.arxiv_2507_01935
