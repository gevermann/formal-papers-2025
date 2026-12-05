module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oksana Bezushchak, Iryna Kashuba,
   "Derivations of Lie Algebras of Vector Fields in Infinitely Many Variables",
   arXiv:2507.04541, https://arxiv.org/abs/2507.04541. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Algebra.Lie.Derivation.Basic
public import Papers.arxiv_2507_04541.Defs

import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# Section 5 and Section 6: Derivations of W_X(F) and Automorphism Conjectures

This module formalizes Section 5 and Section 6 of Bezushchak–Kashuba (2025),
*Derivations of Lie Algebras of Vector Fields in Infinitely Many Variables* (`arXiv:2507.04541`),
over a field `F` of characteristic zero (`[Field F] [CharZero F]`):

1. **Complementary variable-free subalgebra preservation** (`lemma12_preserves_compl_subalgebra`):
   any Lie derivation `d` of `WX F` vanishing on `WInf F` preserves the subalgebra of vector
   fields not involving `x_{i₀}` in either their coefficients or their $\partial/\partial x_{i₀}$
   component.
2. **Divisibility by powers of a variable** (`antiderivVar`, `lemma13_preserves_divisibility`):
   constructing the formal antiderivative `antiderivVar i₀ : PolyX F →ₗ[F] PolyX F` in
   characteristic zero shows that if `a (X i₀) = 0` and `X i₀ ^ k ∣ a (X j)` (`k ≥ 1`) for all
   `j ≠ i₀`, then `X i₀ ^ (k - 1)` divides every component `(d a) (X j)`.
3. **Reduction of Theorem 3** (`eq_zero_of_restrict_wInf_eq_zero`, `theo3_of_restrict_wInf_inner`):
   if every Lie derivation from `WInf F` into `WX F` is given by bracketing with an element of
   `WX F`, then every Lie derivation of `WX F` is inner.
4. **Finite-occurrence polynomial automorphisms and Section 6 conjectures** (`AutFinPolyX`,
   `conjWX`, `conjWInf`, `BezushchakKashubaWInfAutomorphismConjecture`,
   `BezushchakKashubaWXAutomorphismConjecture`): the subgroup of polynomial automorphisms in which
   each variable occurs in finitely many forward and inverse generator images, conjugation of
   derivations on `WX F` and `WInf F`, and the two open automorphism conjectures of Section 6.

All definitions and results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2507_04541.lemma12_preserves_compl_subalgebra`.
- `Papers.arxiv_2507_04541.antiderivVar`, `Papers.arxiv_2507_04541.pderiv_antiderivVar`,
  `Papers.arxiv_2507_04541.lemma13_preserves_divisibility`.
- `Papers.arxiv_2507_04541.eq_zero_of_restrict_wInf_eq_zero`,
  `Papers.arxiv_2507_04541.theo3_of_restrict_wInf_inner`.
- `Papers.arxiv_2507_04541.AutFinPolyX`, `Papers.arxiv_2507_04541.mem_autFinPolyX_iff`,
  `Papers.arxiv_2507_04541.conjWX`, `Papers.arxiv_2507_04541.conjWInf`,
  `Papers.arxiv_2507_04541.conjWX_mem_wInf_of_mem_autFinPolyX`.
- `Papers.arxiv_2507_04541.BezushchakKashubaWInfAutomorphismConjecture`,
  `Papers.arxiv_2507_04541.BezushchakKashubaWXAutomorphismConjecture`.

## Source correspondence

Formalizes Section 5 (`\label{Lemma12}`, and the reduction step of
`\label{Theo3}`, lines 615–675) and Section 6 (`\mathrm{Aut}_{\mathrm{fin}}\,\mathbb{F}[X]`
and the two Conjectures, lines 677–690) of `new_paper1-3.tex`
(`arXiv:2507.04541`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_04541

open scoped BigOperators Papers.arxiv_2507_04541

/-! ### Private Polynomial and Derivation Helpers -/

private theorem partialOp_eq_pderiv {F : Type*} [CommRing F] (i : ℕ) :
    partialOp (F := F) i = MvPolynomial.pderiv i := by
  refine wx_ext fun j ↦ ?_
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij, Ne.symm hij]

private theorem mkWX_single_apply {F : Type*} [CommRing F] (i : ℕ) (g p : PolyX F) :
    mkWX (Pi.single i g) p = g * MvPolynomial.pderiv i p := by
  classical
  rw [wx_apply]
  by_cases hi : i ∈ p.vars
  · refine (Finset.sum_eq_single i (fun j _ hj ↦ ?_) (fun h ↦ (h hi).elim)).trans ?_
    · simp [Pi.single_eq_of_ne hj]
    · simp [mul_comm]
  · rw [MvPolynomial.pderiv_eq_zero_of_notMem_vars hi, mul_zero]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
    simp [Pi.single_eq_of_ne hji]

private theorem wx_sum_apply {F : Type*} [CommRing F] {ι : Type*} (s : Finset ι)
    (f : ι → WX F) (p : PolyX F) :
    (∑ i ∈ s, f i) p = ∑ i ∈ s, f i p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem pderiv_eq_zero_iff_notMem_vars {F : Type*} [Field F] [CharZero F]
    {i : ℕ} {p : PolyX F} :
    MvPolynomial.pderiv i p = 0 ↔ i ∉ p.vars := by
  refine ⟨fun hp hi ↦ ?_, MvPolynomial.pderiv_eq_zero_of_notMem_vars⟩
  obtain ⟨d, hd, hdi⟩ := (MvPolynomial.mem_vars_iff_mem_support i).mp hi
  have hdi_ne : d i ≠ 0 := Finsupp.mem_support_iff.mp hdi
  let m : ℕ →₀ ℕ := d - Finsupp.single i 1
  have hdm : m + Finsupp.single i 1 = d := Finsupp.sub_add_single_one_cancel hdi_ne
  have hcoeff : (MvPolynomial.pderiv i p).coeff m = 0 := by simp [hp]
  rw [MvPolynomial.coeff_pderiv, hdm, ← Nat.cast_succ] at hcoeff
  have hcast : ((m i + 1 : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  exact (MvPolynomial.mem_support_iff.mp hd) ((mul_eq_zero.mp hcoeff).resolve_right hcast)

private theorem vars_smul_subset {F : Type*} [CommSemiring F] (c : F) (p : PolyX F) :
    (c • p).vars ⊆ p.vars := by
  classical
  rw [MvPolynomial.smul_eq_C_mul]
  refine (MvPolynomial.vars_mul (MvPolynomial.C c) p).trans ?_
  simp

private theorem vars_monomial_subset {F : Type*} [CommSemiring F] (m : ℕ →₀ ℕ) (c : F) :
    (MvPolynomial.monomial m c).vars ⊆ m.support := by
  by_cases hc : c = 0
  · subst hc
    simp
  · rw [MvPolynomial.vars_monomial hc]

/-! ### Section 5: Lemma 12 -/

/-- Lemma 12: If a Lie derivation `d` of `WX F` vanishes on `WInf F` and `a : WX F` has zero
`X i₀`-component and no occurrences of `X i₀` in its remaining components, then `d a` also
belongs to this subalgebra. -/
private theorem lemma12_comm_partialOp {F : Type*} [Field F]
    (d : LieDerivation F (WX F) (WX F)) (hd : ∀ x : WInf F, d (x : WX F) = 0)
    (i₀ : ℕ) (a : WX F) (ha₀ : a (MvPolynomial.X i₀) = 0)
    (ha_vars : ∀ j ≠ i₀, i₀ ∉ (a (MvPolynomial.X j)).vars) :
    ∀ j : ℕ, MvPolynomial.pderiv i₀ ((d a) (MvPolynomial.X j)) = 0 := by
  have hp₀ : partialOp (F := F) i₀ ∈ WInf F := partialOp_mem_wInf i₀
  have hcomm_p : ⁅a, partialOp (F := F) i₀⁆ = 0 := by
    refine wx_ext fun j ↦ ?_
    rw [lie_wx_X]
    have h1 : a (partialOp (F := F) i₀ (MvPolynomial.X j)) = 0 := by
      rw [partialOp_X]
      split_ifs
      · exact Derivation.map_one_eq_zero a
      · exact Derivation.map_zero a
    have h2 : partialOp (F := F) i₀ (a (MvPolynomial.X j)) = 0 := by
      rw [partialOp_eq_pderiv]
      by_cases hj : j = i₀
      · subst hj
        rw [ha₀, map_zero]
      · exact MvPolynomial.pderiv_eq_zero_of_notMem_vars (ha_vars j hj)
    rw [h1, h2, sub_zero, zero_apply]
  have hd_p : d (partialOp (F := F) i₀) = 0 := hd ⟨partialOp i₀, hp₀⟩
  have hlie_p : ⁅d a, partialOp (F := F) i₀⁆ = 0 := by
    have h0 := congrArg d hcomm_p
    rw [map_zero, d.apply_lie_eq_add, hd_p, lie_zero, zero_add] at h0
    exact h0
  intro j
  have hj := congrArg (fun D : WX F ↦ D (MvPolynomial.X j)) hlie_p
  rw [zero_apply, lie_wx_X] at hj
  have h1 : (d a) (partialOp (F := F) i₀ (MvPolynomial.X j)) = 0 := by
    rw [partialOp_X]
    split_ifs
    · exact Derivation.map_one_eq_zero (d a)
    · exact Derivation.map_zero (d a)
  rw [h1, zero_sub, neg_eq_zero, partialOp_eq_pderiv] at hj
  exact hj

/-- Lemma 12: If a Lie derivation `d` of `WX F` vanishes on `WInf F` and `a : WX F` has zero
`X i₀`-component and no occurrences of `X i₀` in its remaining components, then `d a` also
belongs to this subalgebra. -/
theorem lemma12_preserves_compl_subalgebra {F : Type*} [Field F] [CharZero F]
    (d : LieDerivation F (WX F) (WX F)) (hd : ∀ x : WInf F, d (x : WX F) = 0)
    (i₀ : ℕ) (a : WX F) (ha₀ : a (MvPolynomial.X i₀) = 0)
    (ha_vars : ∀ j ≠ i₀, i₀ ∉ (a (MvPolynomial.X j)).vars) :
    (d a) (MvPolynomial.X i₀) = 0 ∧ ∀ j ≠ i₀, i₀ ∉ ((d a) (MvPolynomial.X j)).vars := by
  have hpderiv_zero := lemma12_comm_partialOp d hd i₀ a ha₀ ha_vars
  have hvars_da : ∀ j : ℕ, i₀ ∉ ((d a) (MvPolynomial.X j)).vars :=
    fun j ↦ pderiv_eq_zero_iff_notMem_vars.mp (hpderiv_zero j)
  have he₀ : elemVec (F := F) i₀ i₀ ∈ WInf F := elemVec_mem_wInf i₀ i₀
  have hcomm_e : ⁅a, elemVec (F := F) i₀ i₀⁆ = 0 := by
    refine wx_ext fun j ↦ ?_
    rw [lie_wx_X]
    have h1 : a (elemVec (F := F) i₀ i₀ (MvPolynomial.X j)) = 0 := by
      rw [elemVec_X]
      split_ifs
      · exact ha₀
      · exact Derivation.map_zero a
    have h2 : elemVec (F := F) i₀ i₀ (a (MvPolynomial.X j)) = 0 := by
      have hderiv : MvPolynomial.pderiv i₀ (a (MvPolynomial.X j)) = 0 := by
        by_cases hj : j = i₀
        · subst hj
          rw [ha₀, map_zero]
        · exact MvPolynomial.pderiv_eq_zero_of_notMem_vars (ha_vars j hj)
      have helem : elemVec (F := F) i₀ i₀ = mkWX (Pi.single i₀ (MvPolynomial.X i₀)) := by
        refine wx_ext fun r ↦ ?_
        rw [elemVec_X, mkWX_X, Pi.single_apply]
      rw [helem, mkWX_single_apply, hderiv, mul_zero]
    rw [h1, h2, sub_zero, zero_apply]
  have hd_e : d (elemVec (F := F) i₀ i₀) = 0 := hd ⟨elemVec i₀ i₀, he₀⟩
  have hlie_e : ⁅d a, elemVec (F := F) i₀ i₀⁆ = 0 := by
    have h0 := congrArg d hcomm_e
    rw [map_zero, d.apply_lie_eq_add, hd_e, lie_zero, zero_add] at h0
    exact h0
  have hda₀ : (d a) (MvPolynomial.X i₀) = 0 := by
    have hi := congrArg (fun D : WX F ↦ D (MvPolynomial.X i₀)) hlie_e
    rw [zero_apply, lie_wx_X] at hi
    have h1 : elemVec (F := F) i₀ i₀ (MvPolynomial.X i₀) = MvPolynomial.X i₀ := by
      simp
    have h2 : elemVec (F := F) i₀ i₀ ((d a) (MvPolynomial.X i₀)) = 0 := by
      have helem : elemVec (F := F) i₀ i₀ = mkWX (Pi.single i₀ (MvPolynomial.X i₀)) := by
        refine wx_ext fun r ↦ ?_
        rw [elemVec_X, mkWX_X, Pi.single_apply]
      rw [helem, mkWX_single_apply, hpderiv_zero i₀, mul_zero]
    rw [h1, h2, sub_zero] at hi
    exact hi
  exact ⟨hda₀, fun j _ ↦ hvars_da j⟩

/-! ### Section 5: Formal Antiderivative and Lemma 13 -/

/-- The formal antiderivative `PolyX F →ₗ[F] PolyX F` with respect to the variable `X i₀`,
sending `monomial m c` to `monomial (m + single i₀ 1) (c / (m i₀ + 1))`. -/
noncomputable def antiderivVar {F : Type*} [Field F] (i₀ : ℕ) : PolyX F →ₗ[F] PolyX F :=
  (Finsupp.lsum F fun m : ℕ →₀ ℕ ↦
    (((m i₀ + 1 : ℕ) : F)⁻¹) • MvPolynomial.monomial (m + Finsupp.single i₀ 1)) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv F).toLinearMap

@[simp]
theorem antiderivVar_monomial {F : Type*} [Field F] (i₀ : ℕ) (m : ℕ →₀ ℕ) (c : F) :
    antiderivVar i₀ (MvPolynomial.monomial m c) =
      MvPolynomial.monomial (m + Finsupp.single i₀ 1) (c / ((m i₀ + 1 : ℕ) : F)) := by
  rw [antiderivVar, LinearMap.comp_apply]
  have hcoe : (AddMonoidAlgebra.coeffLinearEquiv F).toLinearMap
      (MvPolynomial.monomial m c) = Finsupp.single m c := rfl
  rw [hcoe, Finsupp.lsum_single, LinearMap.smul_apply, MvPolynomial.smul_monomial,
    smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- Formal differentiation wrt `X i₀` is a left inverse to `antiderivVar i₀` in characteristic
zero. -/
theorem pderiv_antiderivVar {F : Type*} [Field F] [CharZero F] (i₀ : ℕ) (p : PolyX F) :
    MvPolynomial.pderiv i₀ (antiderivVar i₀ p) = p := by
  induction p using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [antiderivVar_monomial, MvPolynomial.pderiv_monomial, add_tsub_cancel_right,
      Finsupp.add_apply, Finsupp.single_eq_same]
    have hne : ((m i₀ + 1 : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    rw [div_mul_cancel₀ c hne]
  | add p q hp hq =>
    simp [hp, hq]

/-- Variables appearing in `antiderivVar i₀ p` are contained in `insert i₀ p.vars`. -/
theorem vars_antiderivVar_subset {F : Type*} [Field F] (i₀ : ℕ) (p : PolyX F) :
    (antiderivVar i₀ p).vars ⊆ insert i₀ p.vars := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine (MvPolynomial.vars_sum_subset _ _).trans ?_
  rw [Finset.biUnion_subset]
  intro m hm
  rw [antiderivVar_monomial]
  refine (vars_monomial_subset _ _).trans ?_
  intro v hv
  rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply] at hv
  by_cases hvi : i₀ = v
  · subst hvi
    exact Finset.mem_insert_self i₀ p.vars
  · simp only [hvi, ↓reduceIte, add_zero] at hv
    exact Finset.mem_insert_of_mem
      (MvPolynomial.support_subset_vars_of_mem_support hm (Finsupp.mem_support_iff.mpr hv))

/-- Lemma 13: If `d` vanishes on `WInf F`, `1 ≤ k`, `a (X i₀) = 0`, and `X i₀ ^ k ∣ a (X j)`
for all `j ≠ i₀`, then `X i₀ ^ (k - 1)` divides `(d a) (X j)` for every `j : ℕ`. -/
theorem lemma13_preserves_divisibility {F : Type*} [Field F] [CharZero F]
    (d : LieDerivation F (WX F) (WX F)) (hd : ∀ x : WInf F, d (x : WX F) = 0)
    (i₀ k : ℕ) (hk : 1 ≤ k) (a : WX F) (ha₀ : a (MvPolynomial.X i₀) = 0)
    (ha_dvd : ∀ j ≠ i₀, MvPolynomial.X i₀ ^ k ∣ a (MvPolynomial.X j)) :
    ∀ j : ℕ, MvPolynomial.X i₀ ^ (k - 1) ∣ (d a) (MvPolynomial.X j) := by
  choose f' hf' using fun j : ℕ ↦
    if hj : j = i₀ then ⟨(0 : PolyX F), by simp [hj, ha₀]⟩
    else ha_dvd j hj
  let wtilde_a : WX F :=
    mkWX (fun j ↦ if j = i₀ then 0 else antiderivVar i₀ (f' j))
  let h₀ : WX F := mkWX (Pi.single i₀ (MvPolynomial.X i₀ ^ k))
  have hh₀_mem : h₀ ∈ WInf F := by
    rw [mem_wInf_iff]
    refine ⟨i₀ + 1, fun j hj ↦ ?_⟩
    have hji : j ≠ i₀ := Nat.ne_of_gt hj
    simp [h₀, Pi.single_eq_of_ne hji]
  have ha_eq : ⁅h₀, wtilde_a⁆ = a := by
    refine wx_ext fun j ↦ ?_
    rw [lie_wx_X]
    have hterm2 : wtilde_a (h₀ (MvPolynomial.X j)) = 0 := by
      by_cases hj : j = i₀
      · subst hj
        simp only [h₀, mkWX_X, Pi.single_eq_same, Derivation.leibniz_pow]
        have hw₀ : wtilde_a (MvPolynomial.X j) = 0 := by simp [wtilde_a]
        simp [hw₀]
      · simp [h₀, Pi.single_eq_of_ne hj]
    rw [hterm2, sub_zero]
    by_cases hj : j = i₀
    · subst hj
      simp [wtilde_a, ha₀]
    · have hwj : wtilde_a (MvPolynomial.X j) = antiderivVar i₀ (f' j) := by
        simp [wtilde_a, hj]
      rw [hwj, mkWX_single_apply, pderiv_antiderivVar]
      simpa [hj] using (hf' j).symm
  have hd_h₀ : d h₀ = 0 := hd ⟨h₀, hh₀_mem⟩
  have hda : d a = ⁅h₀, d wtilde_a⁆ := by
    rw [← ha_eq, d.apply_lie_eq_add, hd_h₀, zero_lie, add_zero]
  intro j
  rw [hda, lie_wx_X]
  refine dvd_sub ?_ ?_
  · rw [mkWX_single_apply]
    have hdvd : (MvPolynomial.X i₀ : PolyX F) ^ (k - 1) ∣ MvPolynomial.X i₀ ^ k := by
      refine ⟨MvPolynomial.X i₀, ?_⟩
      rw [← pow_succ, Nat.sub_add_cancel hk]
    exact dvd_mul_of_dvd_left hdvd _
  · by_cases hj : j = i₀
    · subst hj
      simp only [h₀, mkWX_X, Pi.single_eq_same, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
      refine dvd_mul_of_dvd_right ?_ _
      exact dvd_mul_right _ _
    · simp [h₀, Pi.single_eq_of_ne hj]

/-! ### Section 5: Theorem 3 Reduction Step -/

private noncomputable def coeffAtVar {F : Type*} [CommRing F]
    (i₀ k : ℕ) (p : PolyX F) : PolyX F := by
  classical
  exact ∑ m ∈ p.support with m i₀ = k,
    MvPolynomial.monomial (m - Finsupp.single i₀ k) (p.coeff m)

private noncomputable def remAtVar {F : Type*} [CommRing F]
    (i₀ l : ℕ) (p : PolyX F) : PolyX F := by
  classical
  exact ∑ m ∈ p.support with l + 1 ≤ m i₀, MvPolynomial.monomial m (p.coeff m)

private theorem notMem_vars_coeffAtVar {F : Type*} [CommRing F]
    (i₀ k : ℕ) (p : PolyX F) : i₀ ∉ (coeffAtVar i₀ k p).vars := by
  classical
  rw [coeffAtVar]
  intro hmem
  have hsum := MvPolynomial.vars_sum_subset _ _ hmem
  rw [Finset.mem_biUnion] at hsum
  obtain ⟨m, hm, hmvars⟩ := hsum
  have hm' : m i₀ = k := (Finset.mem_filter.mp hm).2
  have hsub := vars_monomial_subset (m - Finsupp.single i₀ k) (p.coeff m) hmvars
  rw [Finsupp.mem_support_iff, Finsupp.tsub_apply, Finsupp.single_eq_same, hm', Nat.sub_self]
    at hsub
  exact hsub rfl

private theorem X_pow_succ_dvd_remAtVar {F : Type*} [CommRing F]
    (i₀ l : ℕ) (p : PolyX F) : MvPolynomial.X i₀ ^ (l + 1) ∣ remAtVar i₀ l p := by
  classical
  rw [remAtVar]
  refine Finset.dvd_sum fun m hm ↦ ?_
  have hle : l + 1 ≤ m i₀ := (Finset.mem_filter.mp hm).2
  refine ⟨MvPolynomial.monomial (m - Finsupp.single i₀ (l + 1)) (p.coeff m), ?_⟩
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
  have hsup : Finsupp.single i₀ (l + 1) + (m - Finsupp.single i₀ (l + 1)) = m := by
    refine Finsupp.ext fun r ↦ ?_
    by_cases hr : r = i₀
    · subst hr
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
      omega
    · simp [Finsupp.single_eq_of_ne hr]
  rw [hsup]

private theorem sum_X_pow_mul_coeffAtVar_add_remAtVar {F : Type*} [CommRing F]
    (i₀ l : ℕ) (p : PolyX F) :
    (∑ k ∈ Finset.range (l + 1), MvPolynomial.X i₀ ^ k * coeffAtVar i₀ k p) +
      remAtVar i₀ l p = p := by
  classical
  have hterm : ∀ k : ℕ, MvPolynomial.X i₀ ^ k * coeffAtVar i₀ k p =
      ∑ m ∈ p.support with m i₀ = k, MvPolynomial.monomial m (p.coeff m) := by
    intro k
    rw [coeffAtVar, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmk : m i₀ = k := (Finset.mem_filter.mp hm).2
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
    have hsup : Finsupp.single i₀ k + (m - Finsupp.single i₀ k) = m := by
      refine Finsupp.ext fun r ↦ ?_
      by_cases hr : r = i₀
      · subst hr
        simp [hmk]
      · simp [Finsupp.single_eq_of_ne hr]
    rw [hsup]
  simp_rw [hterm, remAtVar]
  have hsplit : p.support = (p.support.filter fun m ↦ m i₀ < l + 1) ∪
      (p.support.filter fun m ↦ l + 1 ≤ m i₀) := by
    ext m
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hm
      rcases lt_or_ge (m i₀) (l + 1) with hlt | hge
      · exact Or.inl ⟨hm, hlt⟩
      · exact Or.inr ⟨hm, hge⟩
    · rintro (⟨hm, _⟩ | ⟨hm, _⟩) <;> exact hm
  have hdisj : Disjoint (p.support.filter fun m ↦ m i₀ < l + 1)
      (p.support.filter fun m ↦ l + 1 ≤ m i₀) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    have h1 := (Finset.mem_filter.mp hm1).2
    have h2 := (Finset.mem_filter.mp hm2).2
    omega
  have hrange : (∑ k ∈ Finset.range (l + 1),
      ∑ m ∈ p.support with m i₀ = k, MvPolynomial.monomial m (p.coeff m)) =
      ∑ m ∈ p.support with m i₀ < l + 1, MvPolynomial.monomial m (p.coeff m) := by
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext m
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      exact ⟨fun ⟨k, hk, hm, hmk⟩ ↦ ⟨hm, hmk ▸ hk⟩, fun ⟨hm, hlt⟩ ↦ ⟨m i₀, hlt, hm, rfl⟩⟩
    · intro k₁ _ k₂ _ hk
      change Disjoint (p.support.filter fun m ↦ m i₀ = k₁)
        (p.support.filter fun m ↦ m i₀ = k₂)
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      exact hk ((Finset.mem_filter.mp hm1).2.symm.trans (Finset.mem_filter.mp hm2).2)
  rw [hrange]
  conv_rhs => rw [p.as_sum, hsplit]
  rw [Finset.sum_union hdisj]

private theorem exists_X_pow_not_dvd_of_ne_zero {F : Type*} [CommRing F]
    (i₀ : ℕ) {p : PolyX F} (hp : p ≠ 0) :
    ∃ l : ℕ, 1 ≤ l ∧ ¬ (MvPolynomial.X i₀ ^ l ∣ p) := by
  refine ⟨p.degreeOf i₀ + 1, Nat.le_add_left 1 _, ?_⟩
  rintro ⟨q, hq⟩
  obtain ⟨m, hm⟩ := MvPolynomial.exists_coeff_ne_zero hp
  have hcoeff := congrArg (fun f : PolyX F ↦ f.coeff m) hq
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul'] at hcoeff
  by_cases hle : Finsupp.single i₀ (p.degreeOf i₀ + 1) ≤ m
  · have h1 : p.degreeOf i₀ + 1 ≤ m i₀ := Finsupp.single_le_iff.mp hle
    have h2 : m i₀ ≤ p.degreeOf i₀ := MvPolynomial.monomial_le_degreeOf i₀
      (MvPolynomial.mem_support_iff.mpr hm)
    omega
  · simp only [hle, ↓reduceIte] at hcoeff
    exact hm hcoeff

/-- If a Lie derivation `d` of `WX F` vanishes on `WInf F`, then `d = 0`. -/
theorem eq_zero_of_restrict_wInf_eq_zero {F : Type*} [Field F] [CharZero F]
    (d : LieDerivation F (WX F) (WX F)) (hd : ∀ x : WInf F, d (x : WX F) = 0) :
    d = 0 := by
  refine LieDerivation.ext fun w₀ ↦ wx_ext fun i₀ ↦ ?_
  by_contra hne
  obtain ⟨l, hl, hndvd⟩ := exists_X_pow_not_dvd_of_ne_zero i₀ hne
  let u₀ : WX F := mkWX (Pi.single i₀ (w₀ (MvPolynomial.X i₀)))
  have hu₀_mem : u₀ ∈ WInf F := by
    rw [mem_wInf_iff]
    refine ⟨i₀ + 1, fun j hj ↦ ?_⟩
    simp [u₀, Pi.single_eq_of_ne (Nat.ne_of_gt hj)]
  let w : WX F := w₀ - u₀
  have hw₀ : w (MvPolynomial.X i₀) = 0 := by
    simp [w, u₀]
  have hdw_eq : d w = d w₀ := by
    simp [w, map_sub, hd ⟨u₀, hu₀_mem⟩]
  let wk : ℕ → WX F := fun k ↦
    mkWX (fun j ↦ if j = i₀ then 0 else coeffAtVar i₀ k (w (MvPolynomial.X j)))
  let w' : WX F :=
    mkWX (fun j ↦ if j = i₀ then 0 else remAtVar i₀ l (w (MvPolynomial.X j)))
  have hw_decomp :
      w = (∑ k ∈ Finset.range (l + 1), ((MvPolynomial.X i₀ : PolyX F) ^ k) • wk k) + w' := by
    refine wx_ext fun j ↦ ?_
    rw [add_apply, wx_sum_apply]
    by_cases hj : j = i₀
    · subst hj
      simp [hw₀, wk, w']
    · simp only [smul_apply, smul_eq_mul, wk, w', mkWX_X, hj, ↓reduceIte]
      exact (sum_X_pow_mul_coeffAtVar_add_remAtVar i₀ l (w (MvPolynomial.X j))).symm
  let i₁ : ℕ := i₀ + 1
  have hi₁_ne : i₁ ≠ i₀ := Nat.succ_ne_self i₀
  have hdwk_zero : ∀ k ∈ Finset.range (l + 1),
      (d (((MvPolynomial.X i₀ : PolyX F) ^ k) • wk k)) (MvPolynomial.X i₀) = 0 := by
    intro k _
    let hkVec : WX F := mkWX (Pi.single i₁ ((MvPolynomial.X i₀ : PolyX F) ^ k))
    have hhkVec_mem : hkVec ∈ WInf F := by
      rw [mem_wInf_iff]
      refine ⟨i₁ + 1, fun j hj ↦ ?_⟩
      simp [hkVec, Pi.single_eq_of_ne (Nat.ne_of_gt hj)]
    let wtilde_k : WX F :=
      mkWX (fun j ↦ if j = i₀ then 0 else antiderivVar i₁ (wk k (MvPolynomial.X j)))
    have hbracket : ⁅hkVec, wtilde_k⁆ = ((MvPolynomial.X i₀ : PolyX F) ^ k) • wk k := by
      refine wx_ext fun j ↦ ?_
      rw [lie_wx_X, smul_apply, smul_eq_mul]
      have hterm2 : wtilde_k (hkVec (MvPolynomial.X j)) = 0 := by
        by_cases hj : j = i₁
        · subst hj
          simp only [hkVec, mkWX_X, Pi.single_eq_same, Derivation.leibniz_pow]
          have hw₀' : wtilde_k (MvPolynomial.X i₀) = 0 := by simp [wtilde_k]
          simp [hw₀']
        · simp [hkVec, Pi.single_eq_of_ne hj]
      rw [hterm2, sub_zero]
      by_cases hj : j = i₀
      · subst hj
        simp [wtilde_k, wk]
      · have hwj : wtilde_k (MvPolynomial.X j) = antiderivVar i₁ (wk k (MvPolynomial.X j)) := by
          simp [wtilde_k, hj]
        rw [hwj, mkWX_single_apply, pderiv_antiderivVar]
    have hd_hk : d hkVec = 0 := hd ⟨hkVec, hhkVec_mem⟩
    have hd_smul : d (((MvPolynomial.X i₀ : PolyX F) ^ k) • wk k) = ⁅hkVec, d wtilde_k⁆ := by
      rw [← hbracket, d.apply_lie_eq_add, hd_hk, zero_lie, add_zero]
    have hwtilde₀ : wtilde_k (MvPolynomial.X i₀) = 0 := by simp [wtilde_k]
    have hwtilde_vars : ∀ j ≠ i₀, i₀ ∉ (wtilde_k (MvPolynomial.X j)).vars := by
      intro j hj hmem
      have hsub := vars_antiderivVar_subset i₁ (wk k (MvPolynomial.X j))
      have hmem' : i₀ ∈ (antiderivVar i₁ (wk k (MvPolynomial.X j))).vars := by
        simpa [wtilde_k, hj] using hmem
      rcases Finset.mem_insert.mp (hsub hmem') with h_eq | hwk
      · exact hi₁_ne h_eq.symm
      · have hnot : i₀ ∉ (wk k (MvPolynomial.X j)).vars := by
          simpa [wk, hj] using notMem_vars_coeffAtVar i₀ k (w (MvPolynomial.X j))
        exact hnot hwk
    have hlem12 := lemma12_preserves_compl_subalgebra d hd i₀ wtilde_k hwtilde₀ hwtilde_vars
    rw [hd_smul, lie_wx_X, hlem12.1, map_zero, zero_sub, neg_eq_zero]
    have hhk_i₀ : hkVec (MvPolynomial.X i₀) = 0 := by
      simp [hkVec, Pi.single_eq_of_ne hi₁_ne.symm]
    rw [hhk_i₀, map_zero]
  have hw'₀ : w' (MvPolynomial.X i₀) = 0 := by simp [w']
  have hw'_dvd : ∀ j ≠ i₀, MvPolynomial.X i₀ ^ (l + 1) ∣ w' (MvPolynomial.X j) := by
    intro j hj
    simpa [w', hj] using X_pow_succ_dvd_remAtVar i₀ l (w (MvPolynomial.X j))
  have hlem13 := lemma13_preserves_divisibility d hd i₀ (l + 1) (Nat.le_add_left 1 l)
    w' hw'₀ hw'_dvd i₀
  have hdw_comp : (d w) (MvPolynomial.X i₀) = (d w') (MvPolynomial.X i₀) := by
    conv_lhs => rw [hw_decomp]
    rw [map_add, map_sum, add_apply, wx_sum_apply]
    rw [Finset.sum_eq_zero hdwk_zero, zero_add]
  rw [← hdw_eq, hdw_comp] at hndvd
  exact hndvd (by simpa using hlem13)

/-- If every Lie derivation from `WInf F` into `WX F` is induced by bracketing with an element of
`WX F`, then every Lie derivation of `WX F` is inner. -/
theorem theo3_of_restrict_wInf_inner {F : Type*} [Field F] [CharZero F]
    (hres : ∀ d₀ : LieDerivation F (WInf F) (WX F),
      ∃ w : WX F, ∀ x : WInf F, d₀ x = ⁅(x : WX F), w⁆)
    (d : LieDerivation F (WX F) (WX F)) :
    ∃ w : WX F, LieDerivation.inner F (WX F) (WX F) w = d := by
  let d₀ : LieDerivation F (WInf F) (WX F) :=
    { toLinearMap := (d : WX F →ₗ[F] WX F).comp (WInf F).incl.toLinearMap
      leibniz' := fun x y ↦ by
        change d ⁅(x : WX F), (y : WX F)⁆ =
          ⁅(x : WX F), d (y : WX F)⁆ - ⁅(y : WX F), d (x : WX F)⁆
        exact d.apply_lie_eq_sub (x : WX F) (y : WX F) }
  obtain ⟨w, hw⟩ := hres d₀
  refine ⟨w, ?_⟩
  let d' : LieDerivation F (WX F) (WX F) := d - LieDerivation.inner F (WX F) (WX F) w
  have hd' : ∀ x : WInf F, d' (x : WX F) = 0 := by
    intro x
    change d (x : WX F) - ⁅(x : WX F), w⁆ = 0
    rw [← hw x]
    exact sub_self _
  have hzero : d' = 0 := eq_zero_of_restrict_wInf_eq_zero d' hd'
  exact (sub_eq_zero.mp hzero).symm

/-! ### Section 6: Finite-Occurrence Automorphisms and Conjectures -/

private theorem vars_algHom_subset {F : Type*} [CommRing F]
    (φ : PolyX F →ₐ[F] PolyX F) (p : PolyX F) :
    (φ p).vars ⊆ p.vars.biUnion fun j ↦ (φ (MvPolynomial.X j)).vars := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine (MvPolynomial.vars_sum_subset _ _).trans ?_
  rw [Finset.biUnion_subset]
  intro d hd
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.algHom_C, ← MvPolynomial.C_eq_algebraMap,
    MvPolynomial.C_mul']
  refine (vars_smul_subset (p.coeff d) _).trans ?_
  rw [map_finsuppProd]
  refine (MvPolynomial.vars_prod _).trans ?_
  rw [Finset.biUnion_subset]
  intro j hj
  change MvPolynomial.vars (φ (MvPolynomial.X j ^ d j)) ⊆ _
  rw [map_pow]
  refine (MvPolynomial.vars_pow _ _).trans ?_
  exact Finset.subset_biUnion_of_mem (fun k ↦ (φ (MvPolynomial.X k)).vars)
    (MvPolynomial.support_subset_vars_of_mem_support hd hj)

/-- The subgroup $\mathrm{Aut}_{\mathrm{fin}}\,\mathbb{F}[X] \le \mathrm{Aut}\,\mathbb{F}[X]$
of polynomial automorphisms $\varphi$ such that each variable $x_m$ appears in only finitely many
of the polynomials $\varphi(x_i)$ and $\varphi^{-1}(x_i)$. -/
def AutFinPolyX (F : Type*) [Field F] : Subgroup (PolyX F ≃ₐ[F] PolyX F) where
  carrier :=
    {φ : PolyX F ≃ₐ[F] PolyX F |
      (∀ m : ℕ, {i : ℕ | m ∈ (φ (MvPolynomial.X i)).vars}.Finite) ∧
      (∀ m : ℕ, {i : ℕ | m ∈ (φ.symm (MvPolynomial.X i)).vars}.Finite)}
  one_mem' := by
    refine ⟨fun m ↦ ?_, fun m ↦ ?_⟩
    · refine (Set.finite_singleton m).subset fun i hi ↦ ?_
      simp only [Set.mem_ofPred_eq, AlgEquiv.one_apply, MvPolynomial.vars_X,
        Finset.mem_singleton] at hi
      exact hi.symm
    · refine (Set.finite_singleton m).subset fun i hi ↦ ?_
      change m ∈ ((1 : PolyX F ≃ₐ[F] PolyX F).symm (MvPolynomial.X i)).vars at hi
      have hsymm : (1 : PolyX F ≃ₐ[F] PolyX F).symm = 1 := rfl
      simp only [hsymm, AlgEquiv.one_apply, MvPolynomial.vars_X, Finset.mem_singleton] at hi
      exact hi.symm
  mul_mem' {φ ψ} hφ hψ := by
    refine ⟨fun m ↦ ?_, fun m ↦ ?_⟩
    · have hfin : (⋃ j ∈ {j : ℕ | m ∈ (φ (MvPolynomial.X j)).vars},
          {i : ℕ | j ∈ (ψ (MvPolynomial.X i)).vars}).Finite :=
        (hφ.1 m).biUnion fun j _ ↦ hψ.1 j
      refine hfin.subset fun i hi ↦ ?_
      simp only [Set.mem_ofPred_eq, AlgEquiv.mul_apply] at hi
      obtain ⟨j, hj1, hj2⟩ := Finset.mem_biUnion.mp (vars_algHom_subset φ.toAlgHom _ hi)
      exact Set.mem_iUnion₂.mpr ⟨j, hj2, hj1⟩
    · have hfin : (⋃ j ∈ {j : ℕ | m ∈ (ψ.symm (MvPolynomial.X j)).vars},
          {i : ℕ | j ∈ (φ.symm (MvPolynomial.X i)).vars}).Finite :=
        (hψ.2 m).biUnion fun j _ ↦ hφ.2 j
      refine hfin.subset fun i hi ↦ ?_
      change m ∈ ((φ * ψ).symm (MvPolynomial.X i)).vars at hi
      have hmul : (φ * ψ).symm (MvPolynomial.X i) = ψ.symm (φ.symm (MvPolynomial.X i)) := rfl
      rw [hmul] at hi
      obtain ⟨j, hj1, hj2⟩ := Finset.mem_biUnion.mp (vars_algHom_subset ψ.symm.toAlgHom _ hi)
      exact Set.mem_iUnion₂.mpr ⟨j, hj2, hj1⟩
  inv_mem' {φ} hφ := ⟨hφ.2, hφ.1⟩

@[simp]
theorem mem_autFinPolyX_iff {F : Type*} [Field F] (φ : PolyX F ≃ₐ[F] PolyX F) :
    φ ∈ AutFinPolyX F ↔
      (∀ m : ℕ, {i : ℕ | m ∈ (φ (MvPolynomial.X i)).vars}.Finite) ∧
      (∀ m : ℕ, {i : ℕ | m ∈ (φ.symm (MvPolynomial.X i)).vars}.Finite) :=
  Iff.rfl

private noncomputable def conjWXDeriv {F : Type*} [Field F]
    (φ : PolyX F ≃ₐ[F] PolyX F) (D : WX F) : WX F :=
  Derivation.mk' (φ.toLinearEquiv.conj (D : PolyX F →ₗ[F] PolyX F)) fun a b ↦ by
    change φ (D (φ.symm (a * b))) = a • φ (D (φ.symm b)) + b • φ (D (φ.symm a))
    rw [map_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_mul, map_mul, AlgEquiv.apply_symm_apply,
      AlgEquiv.apply_symm_apply]

private theorem conjWXDeriv_apply {F : Type*} [Field F]
    (φ : PolyX F ≃ₐ[F] PolyX F) (D : WX F) (p : PolyX F) :
    conjWXDeriv φ D p = φ (D (φ.symm p)) :=
  rfl

/-- Conjugation by an `F`-algebra automorphism `φ` of `PolyX F` induces a Lie algebra
automorphism of `WX F`, sending `D` to `p ↦ φ (D (φ.symm p))`. -/
noncomputable def conjWX {F : Type*} [Field F] (φ : PolyX F ≃ₐ[F] PolyX F) :
    WX F ≃ₗ⁅F⁆ WX F where
  toFun := conjWXDeriv φ
  map_add' D₁ D₂ := by
    refine wx_ext fun i ↦ ?_
    change conjWXDeriv φ (D₁ + D₂) (MvPolynomial.X i) =
      conjWXDeriv φ D₁ (MvPolynomial.X i) + conjWXDeriv φ D₂ (MvPolynomial.X i)
    simp [conjWXDeriv_apply]
  map_smul' c D := by
    refine wx_ext fun i ↦ ?_
    change conjWXDeriv φ (c • D) (MvPolynomial.X i) =
      c • conjWXDeriv φ D (MvPolynomial.X i)
    simp [conjWXDeriv_apply]
  map_lie' {D₁ D₂} := by
    refine wx_ext fun i ↦ ?_
    change conjWXDeriv φ ⁅D₁, D₂⁆ (MvPolynomial.X i) =
      ⁅conjWXDeriv φ D₁, conjWXDeriv φ D₂⁆ (MvPolynomial.X i)
    simp only [conjWXDeriv_apply, lie_wx_X]
    change φ (D₁ (D₂ (φ.symm (MvPolynomial.X i))) - D₂ (D₁ (φ.symm (MvPolynomial.X i)))) =
      φ (D₁ (φ.symm (φ (D₂ (φ.symm (MvPolynomial.X i)))))) -
        φ (D₂ (φ.symm (φ (D₁ (φ.symm (MvPolynomial.X i))))))
    simp [map_sub]
  invFun := conjWXDeriv φ.symm
  left_inv D := by
    refine wx_ext fun i ↦ ?_
    simp [conjWXDeriv_apply]
  right_inv D := by
    refine wx_ext fun i ↦ ?_
    simp [conjWXDeriv_apply]

@[simp]
theorem conjWX_apply {F : Type*} [Field F] (φ : PolyX F ≃ₐ[F] PolyX F) (D : WX F)
    (p : PolyX F) :
    conjWX φ D p = φ (D (φ.symm p)) := by
  rw [conjWX]
  rfl

@[simp]
theorem conjWX_symm {F : Type*} [Field F] (φ : PolyX F ≃ₐ[F] PolyX F) :
    (conjWX φ).symm = conjWX φ.symm := by
  refine LieEquiv.ext fun D ↦ wx_ext fun i ↦ ?_
  change conjWXDeriv φ.symm D (MvPolynomial.X i) = conjWX φ.symm D (MvPolynomial.X i)
  rw [conjWX_apply]
  rfl

theorem conjWX_toLinearMap {F : Type*} [Field F] (φ : PolyX F ≃ₐ[F] PolyX F) (D : WX F) :
    ((conjWX φ D : WX F) : PolyX F →ₗ[F] PolyX F) =
      φ.toLinearEquiv.conj (D : PolyX F →ₗ[F] PolyX F) :=
  LinearMap.ext fun p ↦ conjWX_apply φ D p

/-- Conjugation by `φ ∈ AutFinPolyX F` maps `WInf F` into `WInf F`. -/
theorem conjWX_mem_wInf_of_mem_autFinPolyX {F : Type*} [Field F]
    {φ : PolyX F ≃ₐ[F] PolyX F} (hφ : φ ∈ AutFinPolyX F) {D : WX F} (hD : D ∈ WInf F) :
    conjWX φ D ∈ WInf F := by
  classical
  obtain ⟨N, hN⟩ := mem_wInf_iff.mp hD
  have hfin := (mem_autFinPolyX_iff φ).mp hφ |>.2
  let U : Finset ℕ := (Finset.range N).biUnion fun j ↦ (hfin j).toFinset
  let K : ℕ := U.sup Nat.succ
  rw [mem_wInf_iff]
  refine ⟨K, fun i hi ↦ ?_⟩
  rw [conjWX_apply]
  have hzero : D (φ.symm (MvPolynomial.X i)) = 0 := by
    refine MvPolynomial.derivation_eq_zero_of_forall_mem_vars fun j hj ↦ ?_
    by_cases hjN : j < N
    · have hi_mem : i ∈ U := Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hjN,
        (hfin j).mem_toFinset.mpr hj⟩
      have hsucc : i.succ ≤ K := Finset.le_sup (f := Nat.succ) hi_mem
      exact (Nat.not_lt_of_ge hi (Nat.lt_of_succ_le hsucc)).elim
    · exact hN j (Nat.not_lt.mp hjN)
  rw [hzero, map_zero]

/-- Conjugation by `φ ∈ AutFinPolyX F` restricts to a Lie algebra automorphism of `WInf F`. -/
noncomputable def conjWInf {F : Type*} [Field F] (φ : AutFinPolyX F) :
    WInf F ≃ₗ⁅F⁆ WInf F where
  toFun D :=
    ⟨conjWX (φ : PolyX F ≃ₐ[F] PolyX F) (D : WX F),
      conjWX_mem_wInf_of_mem_autFinPolyX φ.2 D.2⟩
  map_add' D₁ D₂ := Subtype.ext (by simp)
  map_smul' c D := Subtype.ext (by simp)
  map_lie' {D₁ D₂} := Subtype.ext (by
    change conjWX (φ : PolyX F ≃ₐ[F] PolyX F) ⁅(D₁ : WX F), (D₂ : WX F)⁆ =
      ⁅conjWX (φ : PolyX F ≃ₐ[F] PolyX F) (D₁ : WX F),
        conjWX (φ : PolyX F ≃ₐ[F] PolyX F) (D₂ : WX F)⁆
    exact (conjWX (φ : PolyX F ≃ₐ[F] PolyX F)).map_lie (D₁ : WX F) (D₂ : WX F))
  invFun D :=
    ⟨conjWX (φ⁻¹ : PolyX F ≃ₐ[F] PolyX F) (D : WX F),
      conjWX_mem_wInf_of_mem_autFinPolyX ((AutFinPolyX F).inv_mem φ.2) D.2⟩
  left_inv D := Subtype.ext (wx_ext fun i ↦ by
    change conjWX (φ⁻¹ : PolyX F ≃ₐ[F] PolyX F)
      (conjWX (φ : PolyX F ≃ₐ[F] PolyX F) (D : WX F)) (MvPolynomial.X i) =
      (D : WX F) (MvPolynomial.X i)
    simp only [conjWX_apply]
    have hinv : (φ⁻¹ : PolyX F ≃ₐ[F] PolyX F) = (φ : PolyX F ≃ₐ[F] PolyX F).symm := rfl
    simp only [hinv, AlgEquiv.symm_symm, AlgEquiv.symm_apply_apply])
  right_inv D := Subtype.ext (wx_ext fun i ↦ by
    change conjWX (φ : PolyX F ≃ₐ[F] PolyX F)
      (conjWX (φ⁻¹ : PolyX F ≃ₐ[F] PolyX F) (D : WX F)) (MvPolynomial.X i) =
      (D : WX F) (MvPolynomial.X i)
    simp only [conjWX_apply]
    have hinv : (φ⁻¹ : PolyX F ≃ₐ[F] PolyX F) = (φ : PolyX F ≃ₐ[F] PolyX F).symm := rfl
    simp only [hinv, AlgEquiv.symm_symm, AlgEquiv.apply_symm_apply])

@[simp]
theorem conjWInf_coe {F : Type*} [Field F] (φ : AutFinPolyX F) (D : WInf F) :
    ((conjWInf φ D : WInf F) : WX F) = conjWX (φ : PolyX F ≃ₐ[F] PolyX F) (D : WX F) := by
  rw [conjWInf]
  rfl

/-- Open automorphism conjecture of Bezushchak–Kashuba (2025) for `WInf F` over a field of
characteristic zero: every Lie algebra automorphism of `WInf F` is conjugation by an element of
`AutFinPolyX F`. -/
def BezushchakKashubaWInfAutomorphismConjecture.{u} : Prop :=
  ∀ (F : Type u) [Field F] [CharZero F] (ψ : WInf F ≃ₗ⁅F⁆ WInf F),
    ∃ φ : AutFinPolyX F, conjWInf φ = ψ

/-- Definitional unfolding of `BezushchakKashubaWInfAutomorphismConjecture`. -/
theorem bezushchakKashubaWInfAutomorphismConjecture_def.{u} :
    BezushchakKashubaWInfAutomorphismConjecture.{u} ↔
      ∀ (F : Type u) [Field F] [CharZero F] (ψ : WInf F ≃ₗ⁅F⁆ WInf F),
        ∃ φ : AutFinPolyX F, conjWInf φ = ψ := by
  rw [BezushchakKashubaWInfAutomorphismConjecture]

/-- Open automorphism conjecture of Bezushchak–Kashuba (2025) for `WX F` over a field of
characteristic zero: every Lie algebra automorphism of `WX F` is conjugation by an `F`-algebra
automorphism of `PolyX F`. -/
def BezushchakKashubaWXAutomorphismConjecture.{u} : Prop :=
  ∀ (F : Type u) [Field F] [CharZero F] (ψ : WX F ≃ₗ⁅F⁆ WX F),
    ∃ φ : PolyX F ≃ₐ[F] PolyX F, conjWX φ = ψ

/-- Definitional unfolding of `BezushchakKashubaWXAutomorphismConjecture`. -/
theorem bezushchakKashubaWXAutomorphismConjecture_def.{u} :
    BezushchakKashubaWXAutomorphismConjecture.{u} ↔
      ∀ (F : Type u) [Field F] [CharZero F] (ψ : WX F ≃ₗ⁅F⁆ WX F),
        ∃ φ : PolyX F ≃ₐ[F] PolyX F, conjWX φ = ψ := by
  rw [BezushchakKashubaWXAutomorphismConjecture]

end Papers.arxiv_2507_04541

end
