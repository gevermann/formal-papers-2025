module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohamad N. Nasser, "On extensions of the standard representation of the braid group to the Singular
Braid group", arXiv:2504.09256, https://arxiv.org/abs/2504.09256v1. Original paper copyright (c)
2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2504_09256.SingularExtensions

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Irreducibility and Unfaithfulness of Extensions of the Standard Representation

This module formalizes Section 4 of Mohamad N. Nasser, *On extensions of the standard representation
of the braid group to the Singular Braid group* (`arXiv:2504.09256v1`), establishing irreducibility
criteria and unfaithfulness for extensions `ρ'_S : SB_n →* GL_n(R)` of the standard representation
`standardBraidRep n t : B_n →* GL_n(R)`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2504_09256.IsIrreducibleMatrixRep.of_hom`,
  `Papers.arxiv_2504_09256.IsIrreducibleMatrixRep.of_subgroup`: subgroup and homomorphism
  inheritance of irreducibility (Lemma 14).
* `Papers.arxiv_2504_09256.eq_top_of_single_mem_singular`: any `SB_n`-invariant submodule of `ℂ^n`
  under an extension of `standardBraidRepComplex n 1` containing a standard basis vector equals `⊤`
  (Lemma 15).
* `Papers.arxiv_2504_09256.singularStandardScaledBraidRepComplex_isIrreducible_of_ne_one`,
  `Papers.arxiv_2504_09256.singularStandardBraidRepComplex_isIrreducible_of_ne_one`,
  `Papers.arxiv_2504_09256.singularStandardScaledBraidRepComplex_one_isIrreducible_iff`,
  `Papers.arxiv_2504_09256.singularStandardBraidRepComplex_one_isIrreducible_iff`, and
  `Papers.arxiv_2504_09256.not_singularStandardBraidRepComplex_two_isIrreducible`: necessary and
  sufficient conditions for irreducibility when `n ≥ 3` (`t ≠ 1`, or `t = 1` with `a + c ≠ u` /
  `a + c ≠ 1`), together with the `n = 2` counterexample showing `n ≥ 3` is necessary (Theorem 16).
* `Papers.arxiv_2504_09256.not_injective_of_isSingularBraidExtension_laurent` and
  `Papers.arxiv_2504_09256.map_commutator_pureSubgroup_le_ker_of_isSingularBraidExtension`:
  unfaithfulness of every extension `ρ'_S : SB_n →* GL_n(ℤ[t^{± 1}])` for all `n ≥ 3`, and
  containment of the image of `[P_n, P_n]` in `ker(ρ'_S)` (Theorem 17 and Section 4.2).

## Source correspondence

* Section 4.1, `\label{lemma0}` (lines 504–509): `IsIrreducibleMatrixRep.of_hom` and
  `IsIrreducibleMatrixRep.of_subgroup` (Lemma 14).
* Section 4.1, `\label{lemma}` (lines 511–549): `eq_top_of_single_mem_singular` (Lemma 15).
* Section 4.1, `\label{irredd}` (lines 551–631):
  `singularStandardBraidRepComplex_isIrreducible_of_ne_one`,
  `singularStandardBraidRepComplex_one_isIrreducible_iff`, and
  `not_singularStandardBraidRepComplex_two_isIrreducible` (Theorem 16).
* Section 4.2 (lines 636–640): `not_injective_of_isSingularBraidExtension_laurent` (Theorem 17)
  and `map_commutator_pureSubgroup_le_ker_of_isSingularBraidExtension`.

## Formalization Notes

* Theorem 16 (`\label{irredd}`, lines 551–585 of `main.tex`) omits
  the lower bound `n ≥ 3` when stating irreducibility of `ρ'_S : SB_n → GL_n(ℂ)`. For `n = 2`,
  choosing `α ∈ ℂ` with `α ^ 2 = t` makes `(α, 1)^T` a common eigenvector of `ρ'_S(σ_0)` and
  `ρ'_S(τ_0)`, spanning a proper nonzero `SB_2`-invariant line for every `t ∈ ℂˣ` and `a, c ∈ ℂ`
  with `a ^ 2 - t * c ^ 2 ≠ 0` (`not_singularStandardBraidRepComplex_two_isIrreducible`). Both
  parts hold for all `n ≥ 3`.
-/

public section

open Matrix
open scoped commutatorElement

namespace Papers.arxiv_2504_09256

/-! ### Subgroup Irreducibility Inheritance and Basis Generation -/

/-- **Lemma 14 (homomorphism pull-back)**: if the restriction `ρ.comp f` of a matrix group
representation `ρ : G →* GL_n(K)` along a group homomorphism `f : H →* G` is irreducible, then `ρ`
is irreducible. -/
theorem IsIrreducibleMatrixRep.of_hom {G H : Type*} [Group G] [Group H]
    {K : Type*} [Field K] {n : ℕ}
    {ρ : G →* Matrix.GeneralLinearGroup (Fin n) K} (f : H →* G)
    (hf : IsIrreducibleMatrixRep (ρ.comp f)) :
    IsIrreducibleMatrixRep ρ := by
  rw [isIrreducibleMatrixRep_iff] at hf ⊢
  refine ⟨hf.1, fun W hW ↦ hf.2 W fun h v hv ↦ ?_⟩
  simpa using hW (f h) v hv

/-- **Lemma 14 (subgroup inheritance)**: if the restriction of a matrix group representation
`ρ : G →* GL_n(K)` to a subgroup `H ≤ G` is irreducible, then `ρ` is irreducible. -/
theorem IsIrreducibleMatrixRep.of_subgroup {G : Type*} [Group G] {K : Type*} [Field K] {n : ℕ}
    {ρ : G →* Matrix.GeneralLinearGroup (Fin n) K} (H : Subgroup G)
    (hH : IsIrreducibleMatrixRep (ρ.comp H.subtype)) :
    IsIrreducibleMatrixRep ρ :=
  hH.of_hom H.subtype

/-- **Lemma 15**: if `ρ' : SB_n →* GL_n(ℂ)` extends `standardBraidRepComplex n 1` and `W ≤ ℂ^n` is
a `ρ'`-invariant submodule containing some standard basis vector `Pi.single k 1`, then `W = ⊤`. -/
theorem eq_top_of_single_mem_singular {n : ℕ}
    {ρ' : SingularBraidGroup n →* Matrix.GeneralLinearGroup (Fin n) ℂ}
    (hext : IsSingularBraidExtension (standardBraidRepComplex n 1) ρ')
    {W : Submodule ℂ (Fin n → ℂ)}
    (hinv : ∀ g : SingularBraidGroup n, ∀ v ∈ W,
      (ρ' g : Matrix (Fin n) (Fin n) ℂ).mulVec v ∈ W)
    {k : Fin n} (hk : Pi.single k (1 : ℂ) ∈ W) : W = ⊤ := by
  refine eq_top_of_single_mem (1 : ℂˣ) (fun g v hv ↦ ?_) hk
  have h1 := hinv (braidToSingularBraidGroup g) v hv
  have h2 : ρ' (braidToSingularBraidGroup g) = standardBraidRepComplex n 1 g :=
    DFunLike.congr_fun (isSingularBraidExtension_iff.mp hext) g
  rwa [h2] at h1

/-! ### Matrix-Vector Action Helpers -/

private theorem localBlockMatrix_mulVec_apply {R : Type*} [Semiring R] (n i : ℕ) (hi : i + 1 < n)
    (M : Matrix (Fin 2) (Fin 2) R) (v : Fin n → R) (a : Fin n) :
    (localBlockMatrix n i hi M *ᵥ v) a =
      if (a : ℕ) = i then
        M 0 0 * v ⟨i, Nat.lt_of_succ_lt hi⟩ + M 0 1 * v ⟨i + 1, hi⟩
      else if (a : ℕ) = i + 1 then
        M 1 0 * v ⟨i, Nat.lt_of_succ_lt hi⟩ + M 1 1 * v ⟨i + 1, hi⟩
      else v a := by
  obtain ⟨a, ha_lt⟩ := a
  simp only [Matrix.mulVec, dotProduct]
  by_cases ha0 : a = i
  · simp only [ha0, ↓reduceIte]
    subst a
    have hne : (⟨(i : ℕ) + 1, hi⟩ : Fin n) ≠ ⟨i, Nat.lt_of_succ_lt hi⟩ := by
      simp [Fin.ext_iff]
    rw [Finset.sum_eq_add ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨(i : ℕ) + 1, hi⟩ hne.symm]
    · simp
    · intro x _ hx
      have hx_not : (x : ℕ) ≠ i ∧ (x : ℕ) ≠ i + 1 :=
        ⟨fun h ↦ hx.1 (Fin.ext h), fun h ↦ hx.2 (Fin.ext h)⟩
      rw [localBlockMatrix_apply_of_not_mem_right n i hi M _ hx_not]
      simp [Ne.symm hx.1]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · simp only [ha0, ↓reduceIte]
    by_cases ha1 : a = i + 1
    · simp only [ha1, ↓reduceIte]
      subst a
      have hne : (⟨(i : ℕ) + 1, hi⟩ : Fin n) ≠ ⟨i, Nat.lt_of_succ_lt hi⟩ := by
        simp [Fin.ext_iff]
      rw [Finset.sum_eq_add ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨(i : ℕ) + 1, hi⟩ hne.symm]
      · simp
      · intro x _ hx
        have hx_not : (x : ℕ) ≠ i ∧ (x : ℕ) ≠ i + 1 :=
          ⟨fun h ↦ hx.1 (Fin.ext h), fun h ↦ hx.2 (Fin.ext h)⟩
        rw [localBlockMatrix_apply_of_not_mem_right n i hi M _ hx_not]
        simp [Ne.symm hx.2]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · simp only [ha1, ↓reduceIte]
      rw [Finset.sum_eq_single ⟨a, ha_lt⟩]
      · rw [localBlockMatrix_apply_of_not_mem n i hi M ⟨ha0, ha1⟩ ⟨a, ha_lt⟩]
        simp
      · intro x _ hx
        rw [localBlockMatrix_apply_of_not_mem n i hi M ⟨ha0, ha1⟩ x]
        simp [Ne.symm hx]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem

private theorem standardGenMatrix_mulVec_apply {R : Type*} [Semiring R] (n : ℕ) (t : R)
    (i : Fin (n - 1)) (v : Fin n → R) (a : Fin n) :
    (standardGenMatrix n t i *ᵥ v) a =
      if (a : ℕ) = i then t * v ⟨(i : ℕ) + 1, by omega⟩
      else if (a : ℕ) = i + 1 then v ⟨i, by omega⟩
      else v a := by
  rw [standardGenMatrix_def, localBlockMatrix_mulVec_apply]
  split_ifs <;> simp

private theorem singularStandardScaledGenMatrix_mulVec_apply {R : Type*} [Ring R] (n : ℕ)
    (t a c u : R) (i : Fin (n - 1)) (v : Fin n → R) (r : Fin n) :
    (singularStandardScaledGenMatrix n t a c u i *ᵥ v) r =
      if (r : ℕ) = i then
        a * v ⟨i, by omega⟩ + c * t * v ⟨(i : ℕ) + 1, by omega⟩
      else if (r : ℕ) = i + 1 then
        c * v ⟨i, by omega⟩ + a * v ⟨(i : ℕ) + 1, by omega⟩
      else u * v r := by
  obtain ⟨r, hr_lt⟩ := r
  simp only [Matrix.mulVec, dotProduct]
  by_cases hr0 : r = i
  · simp only [hr0, ↓reduceIte]
    subst hr0
    have hne : (⟨(i : ℕ) + 1, by omega⟩ : Fin n) ≠ ⟨i, by omega⟩ := by simp [Fin.ext_iff]
    rw [Finset.sum_eq_add ⟨i, by omega⟩ ⟨(i : ℕ) + 1, by omega⟩ hne.symm]
    · rw [singularStandardScaledGenMatrix_apply_self,
        singularStandardScaledGenMatrix_apply_self_succ]
    · intro x _ hx
      have hx_not : (x : ℕ) ≠ i ∧ (x : ℕ) ≠ i + 1 :=
        ⟨fun h ↦ hx.1 (Fin.ext h), fun h ↦ hx.2 (Fin.ext h)⟩
      rw [singularStandardScaledGenMatrix_apply_of_not_mem_right _ _ _ _ _ _ _ hx_not]
      simp [Ne.symm hx.1]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · simp only [hr0, ↓reduceIte]
    by_cases hr1 : r = i + 1
    · simp only [hr1, ↓reduceIte]
      subst hr1
      have hne : (⟨(i : ℕ) + 1, by omega⟩ : Fin n) ≠ ⟨i, by omega⟩ := by simp [Fin.ext_iff]
      rw [Finset.sum_eq_add ⟨i, by omega⟩ ⟨(i : ℕ) + 1, by omega⟩ hne.symm]
      · rw [singularStandardScaledGenMatrix_apply_succ_self,
          singularStandardScaledGenMatrix_apply_succ_succ]
      · intro x _ hx
        have hx_not : (x : ℕ) ≠ i ∧ (x : ℕ) ≠ i + 1 :=
          ⟨fun h ↦ hx.1 (Fin.ext h), fun h ↦ hx.2 (Fin.ext h)⟩
        rw [singularStandardScaledGenMatrix_apply_of_not_mem_right _ _ _ _ _ _ _ hx_not]
        simp [Ne.symm hx.2]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · simp only [hr1, ↓reduceIte]
      rw [Finset.sum_eq_single ⟨r, hr_lt⟩]
      · rw [singularStandardScaledGenMatrix_apply_of_not_mem _ _ _ _ _ _
          (r := ⟨r, hr_lt⟩) ⟨hr0, hr1⟩]
        simp
      · intro x _ hx
        rw [singularStandardScaledGenMatrix_apply_of_not_mem _ _ _ _ _ _
          (r := ⟨r, hr_lt⟩) ⟨hr0, hr1⟩]
        simp [Ne.symm hx]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-! ### Irreducibility of Extensions of the Standard Representation (Theorem 16) -/

/-- **Theorem 16 (part 1, general scaled form)**: for `3 ≤ n` and `t ∈ ℂˣ` with `(t : ℂ) ≠ 1`,
every scaled singular extension `singularStandardScaledBraidRep n t a c u hdet` over `ℂ` is
irreducible. -/
theorem singularStandardScaledBraidRepComplex_isIrreducible_of_ne_one {n : ℕ} (hn : 3 ≤ n)
    (t : ℂˣ) (ht : (t : ℂ) ≠ 1) (a c : ℂ) (u : ℂˣ)
    (hdet : IsUnit (a ^ 2 - (t : ℂ) * c ^ 2)) :
    IsIrreducibleMatrixRep (singularStandardScaledBraidRep n t a c u hdet) := by
  have hirred : IsIrreducibleMatrixRep
      ((singularStandardScaledBraidRep n t a c u hdet).comp braidToSingularBraidGroup) := by
    rw [isSingularBraidExtension_iff.mp
        (isSingularBraidExtension_singularStandardScaledBraidRep n t a c u hdet),
      ← standardBraidRepComplex_def]
    exact (standardBraidRepComplex_isIrreducible_iff hn t).mpr ht
  exact hirred.of_hom braidToSingularBraidGroup

/-- **Theorem 16 (part 1, unscaled local form)**: for `3 ≤ n` and `t ∈ ℂˣ` with `(t : ℂ) ≠ 1`,
every local singular extension `singularStandardBraidRep n t a c hdet` over `ℂ` is irreducible. -/
theorem singularStandardBraidRepComplex_isIrreducible_of_ne_one {n : ℕ} (hn : 3 ≤ n)
    (t : ℂˣ) (ht : (t : ℂ) ≠ 1) (a c : ℂ)
    (hdet : IsUnit (a ^ 2 - (t : ℂ) * c ^ 2)) :
    IsIrreducibleMatrixRep (singularStandardBraidRep n t a c hdet) := by
  rw [singularStandardBraidRep_def]
  exact singularStandardScaledBraidRepComplex_isIrreducible_of_ne_one hn t ht a c 1 hdet

private theorem eq_top_of_zero_one_diff_mem {n : ℕ} (hn : 3 ≤ n) (a c : ℂ) (u : ℂˣ)
    (hdet : IsUnit (a ^ 2 - ((1 : ℂˣ) : ℂ) * c ^ 2)) (hacu : a + c ≠ (u : ℂ))
    {W : Submodule ℂ (Fin n → ℂ)}
    (hinv : ∀ g : SingularBraidGroup n, ∀ v ∈ W,
      (singularStandardScaledBraidRep n (1 : ℂˣ) a c u hdet g :
        Matrix (Fin n) (Fin n) ℂ).mulVec v ∈ W)
    (hdiff : Pi.single (⟨0, by omega⟩ : Fin n) (1 : ℂ) -
      Pi.single (⟨1, by omega⟩ : Fin n) (1 : ℂ) ∈ W) :
    W = ⊤ := by
  let ρ' := singularStandardScaledBraidRep n (1 : ℂˣ) a c u hdet
  let e0 : Fin n := ⟨0, by omega⟩
  let e1 : Fin n := ⟨1, by omega⟩
  let e2 : Fin n := ⟨2, by omega⟩
  let v1 : Fin n → ℂ := Pi.single e0 1 - Pi.single e1 1
  let v2 : Fin n → ℂ :=
    (ρ' (SingularBraidGroup.sigma ⟨1, by omega⟩) : Matrix (Fin n) (Fin n) ℂ).mulVec v1
  have hv2_mem : v2 ∈ W := hinv _ v1 hdiff
  have hv2_eq : v2 = Pi.single e0 1 - Pi.single e2 1 := by
    ext r
    simp only [v2, v1, ρ', coe_singularStandardScaledBraidRep_sigma, Pi.sub_apply,
      Pi.single_apply, e0, e1, e2]
    rw [standardGenMatrix_mulVec_apply]
    simp only [Pi.sub_apply, Pi.single_apply, Fin.ext_iff]
    split_ifs <;> first | contradiction | omega | ring
  let v3 : Fin n → ℂ :=
    (ρ' (SingularBraidGroup.sigma ⟨0, by omega⟩) : Matrix (Fin n) (Fin n) ℂ).mulVec v2
  have hv3_mem : v3 ∈ W := hinv _ v2 hv2_mem
  have hv3_eq : v3 = Pi.single e1 1 - Pi.single e2 1 := by
    ext r
    dsimp only [v3]
    rw [hv2_eq]
    simp only [ρ', coe_singularStandardScaledBraidRep_sigma, Pi.sub_apply,
      Pi.single_apply, e0, e1, e2]
    rw [standardGenMatrix_mulVec_apply]
    simp only [Pi.sub_apply, Pi.single_apply, Fin.ext_iff]
    split_ifs <;> first | contradiction | omega | ring
  let v4 : Fin n → ℂ :=
    (ρ' (SingularBraidGroup.tau ⟨0, by omega⟩) : Matrix (Fin n) (Fin n) ℂ).mulVec v3
  have hv4_mem : v4 ∈ W := hinv _ v3 hv3_mem
  let v5 : Fin n → ℂ := v4 - (u : ℂ) • v3 - c • v1
  have hv5_mem : v5 ∈ W := W.sub_mem (W.sub_mem hv4_mem (W.smul_mem (u : ℂ) hv3_mem))
    (W.smul_mem c hdiff)
  have hv5_eq : v5 = (a + c - (u : ℂ)) • Pi.single e1 (1 : ℂ) := by
    ext r
    dsimp only [v5, v4, ρ']
    rw [coe_singularStandardScaledBraidRep_tau, Units.val_one]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [singularStandardScaledGenMatrix_mulVec_apply (R := ℂ), hv3_eq]
    simp only [v1, Pi.sub_apply, Pi.single_apply, e0, e1, e2, Fin.ext_iff]
    split_ifs <;> first | contradiction | omega | ring
  have hsingle : Pi.single e1 (1 : ℂ) ∈ W := by
    have hsub : a + c - (u : ℂ) ≠ 0 := sub_ne_zero.mpr hacu
    have hsmul := W.smul_mem (a + c - (u : ℂ))⁻¹ hv5_mem
    rw [hv5_eq, smul_smul, inv_mul_cancel₀ hsub, one_smul] at hsmul
    exact hsmul
  have hext : IsSingularBraidExtension (standardBraidRepComplex n 1) ρ' := by
    rw [standardBraidRepComplex_def]
    exact isSingularBraidExtension_singularStandardScaledBraidRep n (1 : ℂˣ) a c u hdet
  exact eq_top_of_single_mem_singular hext hinv hsingle

private theorem zero_one_diff_mem_of_adj_diff_mem {n : ℕ} (hn : 3 ≤ n) (a c : ℂ) (u : ℂˣ)
    (hdet : IsUnit (a ^ 2 - ((1 : ℂˣ) : ℂ) * c ^ 2))
    {W : Submodule ℂ (Fin n → ℂ)}
    (hinv : ∀ g : SingularBraidGroup n, ∀ v ∈ W,
      (singularStandardScaledBraidRep n (1 : ℂˣ) a c u hdet g :
        Matrix (Fin n) (Fin n) ℂ).mulVec v ∈ W)
    {j : ℕ} (hj : j + 1 < n)
    (hdiff : Pi.single (⟨j, Nat.lt_of_succ_lt hj⟩ : Fin n) (1 : ℂ) -
      Pi.single (⟨j + 1, hj⟩ : Fin n) (1 : ℂ) ∈ W) :
    Pi.single (⟨0, by omega⟩ : Fin n) (1 : ℂ) -
      Pi.single (⟨1, by omega⟩ : Fin n) (1 : ℂ) ∈ W := by
  let ρ' := singularStandardScaledBraidRep n (1 : ℂˣ) a c u hdet
  induction j with
  | zero => exact hdiff
  | succ m ih =>
    let w1 : Fin n → ℂ :=
      (ρ' (SingularBraidGroup.sigma ⟨m, by omega⟩) : Matrix (Fin n) (Fin n) ℂ).mulVec
        (Pi.single ⟨m + 1, Nat.lt_of_succ_lt hj⟩ 1 - Pi.single ⟨m + 2, hj⟩ 1)
    have hw1_mem : w1 ∈ W := hinv _ _ hdiff
    have hw1_eq : w1 = Pi.single ⟨m, by omega⟩ 1 - Pi.single ⟨m + 2, hj⟩ 1 := by
      ext r
      simp only [w1, ρ', coe_singularStandardScaledBraidRep_sigma]
      rw [standardGenMatrix_mulVec_apply]
      simp only [Pi.sub_apply, Pi.single_apply, Fin.ext_iff]
      split_ifs <;> first | omega | norm_num
    let w2 : Fin n → ℂ :=
      (ρ' (SingularBraidGroup.sigma ⟨m + 1, by omega⟩) : Matrix (Fin n) (Fin n) ℂ).mulVec w1
    have hw2_mem : w2 ∈ W := hinv _ _ hw1_mem
    have hw2_eq : w2 = Pi.single ⟨m, by omega⟩ 1 - Pi.single ⟨m + 1, by omega⟩ 1 := by
      ext r
      dsimp only [w2]
      rw [hw1_eq]
      simp only [ρ', coe_singularStandardScaledBraidRep_sigma]
      rw [standardGenMatrix_mulVec_apply]
      simp only [Pi.sub_apply, Pi.single_apply, Fin.ext_iff]
      split_ifs <;> first | omega | norm_num
    exact ih (by omega) (hw2_eq ▸ hw2_mem)

/-- **Theorem 16 (part 2, general scaled form)**: for `3 ≤ n` at `t = 1`, the scaled singular
extension `singularStandardScaledBraidRep n 1 a c u hdet` over `ℂ` is irreducible if and only if
`a + c ≠ (u : ℂ)`. -/
theorem singularStandardScaledBraidRepComplex_one_isIrreducible_iff {n : ℕ} (hn : 3 ≤ n)
    (a c : ℂ) (u : ℂˣ) (hdet : IsUnit (a ^ 2 - ((1 : ℂˣ) : ℂ) * c ^ 2)) :
    IsIrreducibleMatrixRep (singularStandardScaledBraidRep n (1 : ℂˣ) a c u hdet) ↔
      a + c ≠ (u : ℂ) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let ρ' := singularStandardScaledBraidRep n (1 : ℂˣ) a c u hdet
  let vOne : Fin n → ℂ := fun _ ↦ 1
  constructor
  · intro hIrred hac
    let W : Submodule ℂ (Fin n → ℂ) := Submodule.span ℂ {vOne}
    have hsigma : ∀ i : Fin (n - 1),
        (ρ' (SingularBraidGroup.sigma i) : Matrix (Fin n) (Fin n) ℂ).mulVec vOne = vOne := by
      intro i
      ext r
      simp only [ρ', coe_singularStandardScaledBraidRep_sigma, Units.val_one]
      rw [standardGenMatrix_mulVec_apply]
      split_ifs <;> simp [vOne]
    have htau : ∀ i : Fin (n - 1),
        (ρ' (SingularBraidGroup.tau i) : Matrix (Fin n) (Fin n) ℂ).mulVec vOne =
          (u : ℂ) • vOne := by
      intro i
      ext r
      simp only [ρ', coe_singularStandardScaledBraidRep_tau, Units.val_one, Pi.smul_apply,
        smul_eq_mul]
      rw [singularStandardScaledGenMatrix_mulVec_apply (R := ℂ)]
      split_ifs <;> simp [vOne, ← hac, add_comm]
    have hline : ∀ g : SingularBraidGroup n, ∃ α : ℂ,
        (ρ' g : Matrix (Fin n) (Fin n) ℂ).mulVec vOne = α • vOne := by
      intro g
      induction g using SingularBraidGroup.gen_induction_on with
      | sigma i => exact ⟨1, by rw [hsigma i, one_smul]⟩
      | tau i => exact ⟨(u : ℂ), htau i⟩
      | one => exact ⟨1, by simp⟩
      | mul b b' hb hb' =>
        rcases hb with ⟨α₁, hα₁⟩
        rcases hb' with ⟨α₂, hα₂⟩
        refine ⟨α₁ * α₂, ?_⟩
        rw [map_mul, Units.val_mul, ← Matrix.mulVec_mulVec, hα₂, Matrix.mulVec_smul, hα₁,
          smul_smul, mul_comm]
      | inv b hb =>
        rcases hb with ⟨α, hα⟩
        have hv_ne : vOne ≠ 0 := fun h ↦ by
          have h0 := congrFun h ⟨0, by omega⟩
          simp [vOne] at h0
        have hmul : (ρ' b⁻¹ : Matrix (Fin n) (Fin n) ℂ) *ᵥ
            ((ρ' b : Matrix (Fin n) (Fin n) ℂ) *ᵥ vOne) = vOne := by
          rw [Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one,
            Units.val_one, Matrix.one_mulVec]
        rw [hα, Matrix.mulVec_smul] at hmul
        have hα_ne : α ≠ 0 := by
          intro h0
          rw [h0, zero_smul] at hmul
          exact hv_ne hmul.symm
        refine ⟨α⁻¹, ?_⟩
        calc (ρ' b⁻¹ : Matrix (Fin n) (Fin n) ℂ) *ᵥ vOne
            = α⁻¹ • (α • ((ρ' b⁻¹ : Matrix (Fin n) (Fin n) ℂ) *ᵥ vOne)) := by
              rw [smul_smul, inv_mul_cancel₀ hα_ne, one_smul]
          _ = α⁻¹ • vOne := by rw [hmul]
    have hinv : ∀ g : SingularBraidGroup n, ∀ v ∈ W,
        (ρ' g : Matrix (Fin n) (Fin n) ℂ).mulVec v ∈ W := by
      intro g v hv
      rcases Submodule.mem_span_singleton.mp hv with ⟨r, rfl⟩
      rcases hline g with ⟨α, hα⟩
      rw [Matrix.mulVec_smul, hα, smul_smul]
      exact Submodule.smul_mem W (r * α) (Submodule.subset_span rfl)
    rw [isIrreducibleMatrixRep_iff] at hIrred
    rcases hIrred.2 W hinv with hbot | htop
    · have hv_mem : vOne ∈ W := Submodule.subset_span rfl
      rw [hbot, Submodule.mem_bot] at hv_mem
      have h0 := congrFun hv_mem ⟨0, by omega⟩
      simp [vOne] at h0
    · have he0 : Pi.single (⟨0, by omega⟩ : Fin n) (1 : ℂ) ∈ W := by rw [htop]; trivial
      rcases Submodule.mem_span_singleton.mp he0 with ⟨α, hα⟩
      have h0 := congrFun hα ⟨0, by omega⟩
      have h1 := congrFun hα ⟨1, by omega⟩
      simp only [vOne, Pi.smul_apply, smul_eq_mul, mul_one, Pi.single_apply, Fin.ext_iff,
        ↓reduceIte] at h0 h1
      rw [h0] at h1
      exact one_ne_zero h1
  · intro hacu
    rw [isIrreducibleMatrixRep_iff]
    refine ⟨inferInstance, fun W hinv ↦ ?_⟩
    by_cases hbot : W = ⊥
    · exact Or.inl hbot
    · right
      rw [Submodule.eq_bot_iff] at hbot
      push Not at hbot
      obtain ⟨x, hxW, hx0⟩ := hbot
      by_cases hadj : ∃ j : Fin (n - 1),
          x ⟨j, by omega⟩ ≠ x ⟨(j : ℕ) + 1, by omega⟩
      · obtain ⟨j, hj_ne⟩ := hadj
        let y : Fin n → ℂ :=
          (ρ' (SingularBraidGroup.sigma j) : Matrix (Fin n) (Fin n) ℂ).mulVec x - x
        have hyW : y ∈ W := W.sub_mem (hinv _ x hxW) hxW
        let d : ℂ := x ⟨(j : ℕ) + 1, by omega⟩ - x ⟨j, by omega⟩
        have hd_ne : d ≠ 0 := sub_ne_zero.mpr hj_ne.symm
        have hy_eq : d⁻¹ • y =
            Pi.single (⟨j, by omega⟩ : Fin n) (1 : ℂ) -
              Pi.single (⟨(j : ℕ) + 1, by omega⟩ : Fin n) (1 : ℂ) := by
          ext r
          dsimp only [y, ρ']
          rw [coe_singularStandardScaledBraidRep_sigma, Units.val_one]
          simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.single_apply, Fin.ext_iff]
          rw [standardGenMatrix_mulVec_apply]
          by_cases hr0 : (r : ℕ) = j
          · rw [show r = ⟨j, by omega⟩ from Fin.ext hr0]
            simp only [↓reduceIte]
            have hne : (j : ℕ) ≠ j + 1 := by omega
            simp only [hne, ↓reduceIte, sub_zero, one_mul]
            exact inv_mul_cancel₀ hd_ne
          · by_cases hr1 : (r : ℕ) = j + 1
            · rw [show r = ⟨(j : ℕ) + 1, by omega⟩ from Fin.ext hr1]
              have hne : (j : ℕ) + 1 ≠ j := by omega
              simp only [hne, ↓reduceIte, zero_sub]
              have hd_eq : x ⟨(j : ℕ) + 1, by omega⟩ - x ⟨j, by omega⟩ = d := rfl
              rw [← neg_sub, mul_neg, hd_eq, inv_mul_cancel₀ hd_ne]
            · simp [hr0, hr1]
        have hdiff_j : Pi.single (⟨j, by omega⟩ : Fin n) (1 : ℂ) -
            Pi.single (⟨(j : ℕ) + 1, by omega⟩ : Fin n) (1 : ℂ) ∈ W :=
          hy_eq ▸ W.smul_mem d⁻¹ hyW
        exact eq_top_of_zero_one_diff_mem hn a c u hdet hacu hinv
          (zero_one_diff_mem_of_adj_diff_mem hn a c u hdet hinv (by omega) hdiff_j)
      · push Not at hadj
        have hx_const : ∀ (m : ℕ) (hm : m < n),
            x ⟨m, hm⟩ = x ⟨0, by omega⟩ := by
          intro m hm
          induction m with
          | zero => rfl
          | succ m ih =>
            exact (hadj ⟨m, by omega⟩).symm.trans (ih (by omega))
        have hx_eq : x = x ⟨0, by omega⟩ • vOne := by
          ext r
          simp only [vOne, Pi.smul_apply, smul_eq_mul, mul_one]
          exact hx_const r r.isLt
        have hx0_ne : x ⟨0, by omega⟩ ≠ 0 := by
          intro h0
          apply hx0
          rw [hx_eq, h0, zero_smul]
        have hvOne_mem : vOne ∈ W := by
          have hsmul : (x ⟨0, by omega⟩)⁻¹ • (x ⟨0, by omega⟩ • vOne) ∈ W :=
            hx_eq ▸ W.smul_mem (x ⟨0, by omega⟩)⁻¹ hxW
          rw [smul_smul, inv_mul_cancel₀ hx0_ne, one_smul] at hsmul
          exact hsmul
        let w : Fin n → ℂ :=
          (ρ' (SingularBraidGroup.tau ⟨0, by omega⟩) : Matrix (Fin n) (Fin n) ℂ).mulVec vOne -
            (u : ℂ) • vOne
        have hw_mem : w ∈ W := W.sub_mem (hinv _ vOne hvOne_mem) (W.smul_mem (u : ℂ) hvOne_mem)
        let e0 : Fin n := ⟨0, by omega⟩
        let e1 : Fin n := ⟨1, by omega⟩
        let e2 : Fin n := ⟨2, by omega⟩
        have hw_eq : w = (a + c - (u : ℂ)) • (Pi.single e0 (1 : ℂ) + Pi.single e1 (1 : ℂ)) := by
          ext r
          dsimp only [w, ρ']
          rw [coe_singularStandardScaledBraidRep_tau, Units.val_one]
          simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Pi.single_apply,
            e0, e1, Fin.ext_iff]
          rw [singularStandardScaledGenMatrix_mulVec_apply]
          simp only [vOne]
          split_ifs <;> first | omega | ring
        have hsub : a + c - (u : ℂ) ≠ 0 := sub_ne_zero.mpr hacu
        have hsum01 : Pi.single e0 (1 : ℂ) + Pi.single e1 (1 : ℂ) ∈ W := by
          have hsmul := W.smul_mem (a + c - (u : ℂ))⁻¹ hw_mem
          rw [hw_eq, smul_smul, inv_mul_cancel₀ hsub, one_smul] at hsmul
          exact hsmul
        let w' : Fin n → ℂ :=
          (ρ' (SingularBraidGroup.sigma ⟨1, by omega⟩) : Matrix (Fin n) (Fin n) ℂ).mulVec
            (Pi.single e0 1 + Pi.single e1 1)
        have hw'_mem : w' ∈ W := hinv _ _ hsum01
        have hw'_eq : w' = Pi.single e0 (1 : ℂ) + Pi.single e2 (1 : ℂ) := by
          ext r
          dsimp only [w', ρ']
          rw [coe_singularStandardScaledBraidRep_sigma, Units.val_one,
            standardGenMatrix_mulVec_apply]
          simp only [Pi.add_apply, Pi.single_apply, e0, e1, e2, Fin.ext_iff]
          split_ifs <;> first | contradiction | omega | ring
        have hdiff12 : Pi.single (⟨1, by omega⟩ : Fin n) (1 : ℂ) -
            Pi.single (⟨1 + 1, by omega⟩ : Fin n) (1 : ℂ) ∈ W := by
          have hsub_mem := W.sub_mem hsum01 hw'_mem
          have heq : (Pi.single e0 (1 : ℂ) + Pi.single e1 (1 : ℂ)) - w' =
              Pi.single (⟨1, by omega⟩ : Fin n) (1 : ℂ) -
                Pi.single (⟨1 + 1, by omega⟩ : Fin n) (1 : ℂ) := by
            rw [hw'_eq]
            ext r
            simp [e0, e1, e2]
          rwa [heq] at hsub_mem
        exact eq_top_of_zero_one_diff_mem hn a c u hdet hacu hinv
          (zero_one_diff_mem_of_adj_diff_mem hn a c u hdet hinv (j := 1) (by omega) hdiff12)

/-- **Theorem 16 (part 2, unscaled local form)**: for `3 ≤ n` at `t = 1`, the local singular
extension `singularStandardBraidRep n 1 a c hdet` over `ℂ` is irreducible if and only if
`a + c ≠ 1`. -/
theorem singularStandardBraidRepComplex_one_isIrreducible_iff {n : ℕ} (hn : 3 ≤ n)
    (a c : ℂ) (hdet : IsUnit (a ^ 2 - ((1 : ℂˣ) : ℂ) * c ^ 2)) :
    IsIrreducibleMatrixRep (singularStandardBraidRep n (1 : ℂˣ) a c hdet) ↔ a + c ≠ 1 := by
  rw [singularStandardBraidRep_def]
  simpa using singularStandardScaledBraidRepComplex_one_isIrreducible_iff hn a c 1 hdet

/-- Counterexample for `n = 2`: for every `t ∈ ℂˣ` and every `a, c ∈ ℂ` with
`IsUnit (a ^ 2 - t * c ^ 2)`, the two-dimensional representation
`singularStandardBraidRep 2 t a c hdet : SB_2 →* GL_2(ℂ)` is reducible (spanned along the common
eigenvector `(α, 1)` where `α ^ 2 = t`). -/
theorem not_singularStandardBraidRepComplex_two_isIrreducible (t : ℂˣ) (a c : ℂ)
    (hdet : IsUnit (a ^ 2 - (t : ℂ) * c ^ 2)) :
    ¬ IsIrreducibleMatrixRep (singularStandardBraidRep 2 t a c hdet) := by
  intro hIrred
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (t : ℂ) (by norm_num : 0 < 2)
  let v₀ : Fin 2 → ℂ := fun r ↦ if r = 0 then α else 1
  let W : Submodule ℂ (Fin 2 → ℂ) := Submodule.span ℂ {v₀}
  let ρ' := singularStandardBraidRep 2 t a c hdet
  have hsigma : (ρ' (SingularBraidGroup.sigma ⟨0, Nat.zero_lt_one⟩) :
      Matrix (Fin 2) (Fin 2) ℂ).mulVec v₀ = α • v₀ := by
    ext r
    simp only [ρ', coe_singularStandardBraidRep_sigma, Pi.smul_apply, smul_eq_mul]
    rw [standardGenMatrix_mulVec_apply]
    fin_cases r <;> simp [v₀, ← hα, sq]
  have htau : (ρ' (SingularBraidGroup.tau ⟨0, Nat.zero_lt_one⟩) :
      Matrix (Fin 2) (Fin 2) ℂ).mulVec v₀ = (a + c * α) • v₀ := by
    ext r
    simp only [ρ', coe_singularStandardBraidRep_tau, singularStandardGenMatrix_def,
      Pi.smul_apply, smul_eq_mul]
    rw [localBlockMatrix_mulVec_apply]
    fin_cases r <;> simp [v₀, ← hα, sq] <;> ring
  have hline : ∀ g : SingularBraidGroup 2, ∃ μ : ℂ,
      (ρ' g : Matrix (Fin 2) (Fin 2) ℂ).mulVec v₀ = μ • v₀ := by
    intro g
    induction g using SingularBraidGroup.gen_induction_on with
    | sigma i =>
      fin_cases i
      exact ⟨α, hsigma⟩
    | tau i =>
      fin_cases i
      exact ⟨a + c * α, htau⟩
    | one => exact ⟨1, by simp⟩
    | mul b b' hb hb' =>
      rcases hb with ⟨μ₁, hμ₁⟩
      rcases hb' with ⟨μ₂, hμ₂⟩
      refine ⟨μ₁ * μ₂, ?_⟩
      rw [map_mul, Units.val_mul, ← Matrix.mulVec_mulVec, hμ₂, Matrix.mulVec_smul, hμ₁,
        smul_smul, mul_comm]
    | inv b hb =>
      rcases hb with ⟨μ, hμ⟩
      have hv0_ne : v₀ ≠ 0 := fun h ↦ by
        have h1 := congrFun h 1
        simp [v₀] at h1
      have hmul : (ρ' b⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
          ((ρ' b : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v₀) = v₀ := by
        rw [Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one,
          Units.val_one, Matrix.one_mulVec]
      rw [hμ, Matrix.mulVec_smul] at hmul
      have hμ_ne : μ ≠ 0 := by
        intro h0
        rw [h0, zero_smul] at hmul
        exact hv0_ne hmul.symm
      refine ⟨μ⁻¹, ?_⟩
      calc (ρ' b⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v₀
          = μ⁻¹ • (μ • ((ρ' b⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v₀)) := by
            rw [smul_smul, inv_mul_cancel₀ hμ_ne, one_smul]
        _ = μ⁻¹ • v₀ := by rw [hmul]
  have hinv : ∀ g : SingularBraidGroup 2, ∀ v ∈ W,
      (ρ' g : Matrix (Fin 2) (Fin 2) ℂ).mulVec v ∈ W := by
    intro g v hv
    rcases Submodule.mem_span_singleton.mp hv with ⟨r, rfl⟩
    rcases hline g with ⟨μ, hμ⟩
    rw [Matrix.mulVec_smul, hμ, smul_smul]
    exact Submodule.smul_mem W (r * μ) (Submodule.subset_span rfl)
  rw [isIrreducibleMatrixRep_iff] at hIrred
  rcases hIrred.2 W hinv with hbot | htop
  · have hv0_mem : v₀ ∈ W := Submodule.subset_span rfl
    rw [hbot, Submodule.mem_bot] at hv0_mem
    have h1 := congrFun hv0_mem 1
    simp [v₀] at h1
  · have he0 : Pi.single (0 : Fin 2) (1 : ℂ) ∈ W := by rw [htop]; trivial
    rcases Submodule.mem_span_singleton.mp he0 with ⟨μ, hμ⟩
    have h0 := congrFun hμ 0
    have h1 := congrFun hμ 1
    simp only [v₀, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Fin.ext_iff, Fin.val_zero,
      Fin.val_one, one_ne_zero, ↓reduceIte] at h0 h1
    rw [mul_one] at h1
    rw [h1, zero_mul] at h0
    exact zero_ne_one h0

/-! ### Unfaithfulness of Extensions of the Standard Representation (Theorem 17) -/

private theorem standardBraidRep_monomial {R : Type*} [CommRing R] (n : ℕ) (t : Rˣ)
    (b : TauCeti.BraidGroup n) :
    ∃ d : Fin n → R, ∀ a c : Fin n,
      (standardBraidRep n t b : Matrix (Fin n) (Fin n) R) a c =
        if a = TauCeti.BraidGroup.permHom n b c then d a else 0 := by
  induction b using TauCeti.BraidGroup.sigma_induction_on with
  | sigma i =>
    have hs0 : TauCeti.BraidGroup.strand i = ⟨i, by omega⟩ := Fin.ext (by simp)
    have hs1 : TauCeti.BraidGroup.strandSucc i = ⟨(i : ℕ) + 1, by omega⟩ := Fin.ext (by simp)
    refine ⟨fun a ↦ if (a : ℕ) = i then (t : R) else 1, fun a c ↦ ?_⟩
    rw [coe_standardBraidRep_sigma, TauCeti.BraidGroup.permHom_sigma,
      TauCeti.BraidGroup.transposition_eq_swap]
    have hent : (standardGenMatrix n (t : R) i) a c =
        ((standardGenMatrix n (t : R) i) *ᵥ Pi.single c 1) a := by
      rw [Matrix.mulVec_single_one, Matrix.col_apply]
    rw [hent, standardGenMatrix_mulVec_apply]
    simp only [Pi.single_apply, Equiv.swap_apply_def, Fin.ext_iff, hs0, hs1]
    split_ifs <;> try simp only [mul_one, mul_zero] at *
    all_goals omega
  | one =>
    exact ⟨fun _ ↦ 1, fun a c ↦ by simp [Matrix.one_apply]⟩
  | mul b₁ b₂ hb₁ hb₂ =>
    rcases hb₁ with ⟨d₁, hd₁⟩
    rcases hb₂ with ⟨d₂, hd₂⟩
    let π₁ := TauCeti.BraidGroup.permHom n b₁
    let π₂ := TauCeti.BraidGroup.permHom n b₂
    refine ⟨fun a ↦ d₁ a * d₂ (π₁⁻¹ a), fun a c ↦ ?_⟩
    rw [map_mul, Units.val_mul, Matrix.mul_apply, map_mul, Equiv.Perm.mul_apply]
    rw [Finset.sum_eq_single (π₂ c)]
    · rw [hd₁ a (π₂ c), hd₂ (π₂ c) c]
      dsimp only [π₁, π₂]
      by_cases ha : a = TauCeti.BraidGroup.permHom n b₁ (TauCeti.BraidGroup.permHom n b₂ c)
      · simp [ha]
      · simp [ha]
    · intro x _ hx
      rw [hd₂ x c, ite_eq_right hx, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  | inv b hb =>
    rcases hb with ⟨d, hd⟩
    let π := TauCeti.BraidGroup.permHom n b
    let M : Matrix (Fin n) (Fin n) R := (standardBraidRep n t b : Matrix (Fin n) (Fin n) R)
    let N : Matrix (Fin n) (Fin n) R :=
      (standardBraidRep n t b⁻¹ : Matrix (Fin n) (Fin n) R)
    have hMN : M * N = 1 := by
      rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
    have hM_entry : ∀ a c : Fin n, M a c = if a = π c then d a else 0 := hd
    refine ⟨fun a ↦ N a (π a), fun a c ↦ ?_⟩
    have hdiag : d (π a) * N a (π a) = 1 := by
      have hd0 := congrFun₂ hMN (π a) (π a)
      rw [Matrix.mul_apply, Finset.sum_eq_single a] at hd0
      · rw [hM_entry (π a) a] at hd0
        simpa [Matrix.one_apply] using hd0
      · intro x _ hxa
        rw [hM_entry (π a) x, ite_eq_right (fun h ↦ hxa (π.injective h.symm)), zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    by_cases hac : a = π⁻¹ c
    · have hc_eq : c = π a := by have := congrArg π hac; simpa using this.symm
      subst hc_eq
      change N a (π a) = if a = TauCeti.BraidGroup.permHom n b⁻¹ (π a) then N a (π a) else 0
      simp [π]
    · have hpac : π a ≠ c := fun h ↦ hac ((Equiv.eq_symm_apply π).mpr h)
      have hrow : (M * N) (π a) c = (1 : Matrix (Fin n) (Fin n) R) (π a) c := congrFun₂ hMN (π a) c
      rw [Matrix.mul_apply, Finset.sum_eq_single a] at hrow
      · rw [hM_entry (π a) a] at hrow
        simp only [↓reduceIte, Matrix.one_apply, hpac] at hrow
        have hne : a ≠ (TauCeti.BraidGroup.permHom n b⁻¹) c := by rw [map_inv]; exact hac
        rw [ite_eq_right hne]
        calc N a c = 1 * N a c := (one_mul _).symm
          _ = N a (π a) * (d (π a) * N a c) := by rw [← hdiag]; ring
          _ = 0 := by rw [hrow, mul_zero]
      · intro x _ hxa
        rw [hM_entry (π a) x, ite_eq_right (fun h ↦ hxa (π.injective h.symm)), zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem

private theorem standardBraidRep_diagonal_of_mem_pureSubgroup {R : Type*} [CommRing R] (n : ℕ)
    (t : Rˣ) {b : TauCeti.BraidGroup n} (hb : b ∈ TauCeti.BraidGroup.pureSubgroup n) :
    ∃ d : Fin n → R,
      (standardBraidRep n t b : Matrix (Fin n) (Fin n) R) = Matrix.diagonal d := by
  obtain ⟨d, hd⟩ := standardBraidRep_monomial n t b
  refine ⟨d, ?_⟩
  ext a c
  rw [hd a c, TauCeti.BraidGroup.mem_pureSubgroup.mp hb, Equiv.Perm.one_apply,
    Matrix.diagonal_apply]

/-- The commutator subgroup of the pure braid group lies in the kernel of the standard
representation `standardBraidRep n t` for every commutative ring `R` and unit `t : Rˣ`. -/
theorem commutator_pureSubgroup_le_ker_standardBraidRep {R : Type*} [CommRing R] (n : ℕ) (t : Rˣ) :
    ⁅TauCeti.BraidGroup.pureSubgroup n, TauCeti.BraidGroup.pureSubgroup n⁆ ≤
      (standardBraidRep n t).ker := by
  rw [Subgroup.commutator_le]
  intro b₁ hb₁ b₂ hb₂
  obtain ⟨d₁, hd₁⟩ := standardBraidRep_diagonal_of_mem_pureSubgroup n t hb₁
  obtain ⟨d₂, hd₂⟩ := standardBraidRep_diagonal_of_mem_pureSubgroup n t hb₂
  have hcomm : Commute (standardBraidRep n t b₁) (standardBraidRep n t b₂) := by
    apply Units.ext
    simp only [Units.val_mul, hd₁, hd₂, Matrix.diagonal_mul_diagonal]
    congr 1
    ext a
    exact mul_comm (d₁ a) (d₂ a)
  rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_commute.mpr hcomm]

private theorem burau_neg_one_sigma_mulVec_single (n : ℕ) (i : Fin (n - 1)) (k a : Fin n) :
    ((TauCeti.KnotTheory.burau n (-1 : ℤˣ) (TauCeti.BraidGroup.sigma i) :
      Matrix (Fin n) (Fin n) ℤ) *ᵥ Pi.single k 1) a =
      (Pi.single k (1 : ℤ) : Fin n → ℤ) a -
        ((if (k : ℕ) = i then (1 : ℤ) else 0) -
          if (k : ℕ) = i + 1 then (1 : ℤ) else 0) *
          ((if (a : ℕ) = i then (-1 : ℤ) else 0) -
            if (a : ℕ) = i + 1 then (1 : ℤ) else 0) := by
  have hs0 : TauCeti.BraidGroup.strand i = ⟨i, by omega⟩ := Fin.ext (by simp)
  have hs1 : TauCeti.BraidGroup.strandSucc i = ⟨(i : ℕ) + 1, by omega⟩ := Fin.ext (by simp)
  rw [TauCeti.KnotTheory.burau_sigma, TauCeti.KnotTheory.coe_burauGL,
    TauCeti.KnotTheory.burauMatrix_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    TauCeti.KnotTheory.burauRow_dotProduct, TauCeti.KnotTheory.burauCol_apply, hs0, hs1]
  simp only [Pi.single_apply, Fin.ext_iff, Units.val_neg, Units.val_one]
  split_ifs <;> omega

private theorem burau_neg_one_sigma_mulVec_single_eq (n : ℕ) (i : Fin (n - 1)) (k : Fin n) :
    (TauCeti.KnotTheory.burau n (-1 : ℤˣ) (TauCeti.BraidGroup.sigma i) :
      Matrix (Fin n) (Fin n) ℤ) *ᵥ Pi.single k 1 =
      Pi.single k 1 -
        ((if (k : ℕ) = i then (1 : ℤ) else 0) -
          if (k : ℕ) = i + 1 then (1 : ℤ) else 0) •
          (Pi.single ⟨i, by omega⟩ (-1 : ℤ) - Pi.single ⟨(i : ℕ) + 1, by omega⟩ 1) := by
  ext a
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Fin.ext_iff]
  simpa [Pi.single_apply, Fin.ext_iff] using burau_neg_one_sigma_mulVec_single n i k a

/-- **Unfaithfulness of the Standard Representation**: for every `n ≥ 3`, the standard
representation `standardBraidRepLaurent n` is not injective (the commutator `[σ_0^2, σ_1^2]` is a
nontrivial pure braid in its kernel). -/
theorem not_injective_standardBraidRepLaurent {n : ℕ} (hn : 3 ≤ n) :
    ¬ Function.Injective (standardBraidRepLaurent n) := by
  intro hinj
  rw [standardBraidRepLaurent_def] at hinj
  have h0_lt : 0 < n - 1 := by omega
  have h1_lt : 1 < n - 1 := by omega
  let s₀ : TauCeti.BraidGroup n := TauCeti.BraidGroup.sigma ⟨0, h0_lt⟩
  let s₁ : TauCeti.BraidGroup n := TauCeti.BraidGroup.sigma ⟨1, h1_lt⟩
  have hb_ker : ⁅s₀ ^ 2, s₁ ^ 2⁆ ∈ (standardBraidRep n laurentTUnit).ker :=
    commutator_pureSubgroup_le_ker_standardBraidRep n laurentTUnit
      (Subgroup.commutator_mem_commutator
        (TauCeti.BraidGroup.sigma_sq_mem_pureSubgroup ⟨0, h0_lt⟩)
        (TauCeti.BraidGroup.sigma_sq_mem_pureSubgroup ⟨1, h1_lt⟩))
  have hcomm : Commute (s₀ ^ 2) (s₁ ^ 2) :=
    commutatorElement_eq_one_iff_commute.mp
      (hinj ((MonoidHom.mem_ker.mp hb_ker).trans (map_one _).symm))
  let β := TauCeti.KnotTheory.burau n (-1 : ℤˣ)
  have hβ_comm : (β (s₀ ^ 2) : Matrix (Fin n) (Fin n) ℤ) * (β (s₁ ^ 2) : Matrix (Fin n) (Fin n) ℤ) =
      (β (s₁ ^ 2) : Matrix (Fin n) (Fin n) ℤ) * (β (s₀ ^ 2) : Matrix (Fin n) (Fin n) ℤ) := by
    simpa only [map_mul, Units.val_mul] using
      congrArg (fun g : Matrix.GeneralLinearGroup (Fin n) ℤ ↦ (g : Matrix (Fin n) (Fin n) ℤ))
        (congrArg β hcomm.eq)
  let e₀ : Fin n := ⟨0, by omega⟩
  let e₁ : Fin n := ⟨1, by omega⟩
  let e₂ : Fin n := ⟨2, by omega⟩
  have hM0_col0 : (β s₀ : Matrix (Fin n) (Fin n) ℤ) *ᵥ Pi.single e₀ 1 =
      (2 : ℤ) • Pi.single e₀ 1 + Pi.single e₁ 1 := by
    rw [burau_neg_one_sigma_mulVec_single_eq]
    simp only [e₀, e₁, eq_false (by omega : ¬ (0 : ℕ) = 0 + 1), ↓reduceIte, Pi.single_neg]
    module
  have hM0_col1 : (β s₀ : Matrix (Fin n) (Fin n) ℤ) *ᵥ Pi.single e₁ 1 =
      (-1 : ℤ) • Pi.single e₀ 1 := by
    rw [burau_neg_one_sigma_mulVec_single_eq]
    simp only [e₀, e₁, ↓reduceIte, one_ne_zero, zero_sub, neg_smul, one_smul, Pi.single_neg]
    module
  have hM0_col2 : (β s₀ : Matrix (Fin n) (Fin n) ℤ) *ᵥ Pi.single e₂ 1 = Pi.single e₂ 1 := by
    rw [burau_neg_one_sigma_mulVec_single_eq]; simp [e₂]
  have hM1_col0 : (β s₁ : Matrix (Fin n) (Fin n) ℤ) *ᵥ Pi.single e₀ 1 = Pi.single e₀ 1 := by
    rw [burau_neg_one_sigma_mulVec_single_eq]; simp [e₀]
  have hM1_col1 : (β s₁ : Matrix (Fin n) (Fin n) ℤ) *ᵥ Pi.single e₁ 1 =
      (2 : ℤ) • Pi.single e₁ 1 + Pi.single e₂ 1 := by
    rw [burau_neg_one_sigma_mulVec_single_eq]
    simp only [e₁, e₂, eq_false (by omega : ¬ (1 : ℕ) = 1 + 1), ↓reduceIte, Pi.single_neg]
    module
  have hM1_col2 : (β s₁ : Matrix (Fin n) (Fin n) ℤ) *ᵥ Pi.single e₂ 1 =
      (-1 : ℤ) • Pi.single e₁ 1 := by
    rw [burau_neg_one_sigma_mulVec_single_eq]
    simp only [e₁, e₂, eq_false (by omega : ¬ (2 : ℕ) = 1), ↓reduceIte, neg_smul, one_smul,
      Pi.single_neg]
    module
  have hvec1 : ((β (s₀ ^ 2) : Matrix (Fin n) (Fin n) ℤ) * (β (s₁ ^ 2) : Matrix (Fin n) (Fin n) ℤ))
      *ᵥ Pi.single e₁ 1 =
      2 • (2 • -1 • (2 • Pi.single e₀ 1 + Pi.single e₁ 1) + Pi.single e₂ 1) +
        -1 • -1 • (2 • Pi.single e₀ 1 + Pi.single e₁ 1) := by
    simp only [sq, map_mul, Units.val_mul, ← Matrix.mulVec_mulVec, Matrix.mulVec_add,
      Matrix.mulVec_smul, hM0_col0, hM0_col1, hM0_col2, hM1_col1, hM1_col2]; rfl
  have hvec2 : ((β (s₁ ^ 2) : Matrix (Fin n) (Fin n) ℤ) * (β (s₀ ^ 2) : Matrix (Fin n) (Fin n) ℤ))
      *ᵥ Pi.single e₁ 1 =
      -1 • (2 • Pi.single e₀ 1 + (2 • (2 • Pi.single e₁ 1 + Pi.single e₂ 1) +
        -1 • Pi.single e₁ 1)) := by
    simp only [sq, map_mul, Units.val_mul, ← Matrix.mulVec_mulVec, Matrix.mulVec_add,
      Matrix.mulVec_smul, hM0_col0, hM0_col1, hM1_col0, hM1_col1, hM1_col2]; rfl
  have hent1 := congrFun hvec1 e₀
  have hent2 := congrFun hvec2 e₀
  rw [Matrix.mulVec_single_one] at hent1 hent2
  simp only [Matrix.col_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
    e₀, e₁, e₂, Fin.ext_iff, zero_ne_one,
    eq_false (by omega : ¬ (0 : ℕ) = 2), ↓reduceIte] at hent1 hent2
  norm_num at hent1 hent2
  have hcontra := congrFun₂ hβ_comm e₀ e₁
  simp only [map_pow, Units.val_pow_eq_pow_val] at hcontra
  rw [hent1, hent2] at hcontra
  omega

/-- **Theorem 17**: for every `n ≥ 3`, every representation `ρ' : SB_n →* GL_n(ℤ[t^{± 1}])`
extending `standardBraidRepLaurent n` is unfaithful. -/
theorem not_injective_of_isSingularBraidExtension_laurent {n : ℕ} (hn : 3 ≤ n)
    {ρ' : SingularBraidGroup n →* Matrix.GeneralLinearGroup (Fin n) (LaurentPolynomial ℤ)}
    (hext : IsSingularBraidExtension (standardBraidRepLaurent n) ρ') :
    ¬ Function.Injective ρ' := by
  intro hinj
  apply not_injective_standardBraidRepLaurent hn
  rw [← isSingularBraidExtension_iff.mp hext]
  exact hinj.comp braidToSingularBraidGroup_injective

/-- **Section 4.2 kernel containment**: for every commutative ring `R`, unit `t : Rˣ`, `n : ℕ`,
and extension `ρ' : SB_n →* GL_n(R)` of `standardBraidRep n t`, the image of the commutator
subgroup `[P_n, P_n]` of the pure braid group in `SB_n` is contained in `ker(ρ')`. -/
theorem map_commutator_pureSubgroup_le_ker_of_isSingularBraidExtension
    {R : Type*} [CommRing R] {n : ℕ} {t : Rˣ}
    {ρ' : SingularBraidGroup n →* Matrix.GeneralLinearGroup (Fin n) R}
    (hext : IsSingularBraidExtension (standardBraidRep n t) ρ') :
    (⁅TauCeti.BraidGroup.pureSubgroup n, TauCeti.BraidGroup.pureSubgroup n⁆).map
      braidToSingularBraidGroup ≤ ρ'.ker := by
  rw [Subgroup.map_le_iff_le_comap]
  intro x hx
  have h := commutator_pureSubgroup_le_ker_standardBraidRep n t hx
  rw [Subgroup.mem_comap, MonoidHom.mem_ker]
  rw [MonoidHom.mem_ker] at h
  have hcomp := congrFun (congrArg DFunLike.coe (isSingularBraidExtension_iff.mp hext)) x
  dsimp only [MonoidHom.comp_apply] at hcomp
  rw [hcomp]
  exact h

end Papers.arxiv_2504_09256
