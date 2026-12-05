module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tewodros Amdeberhan, Michael Griffin, Ken
   Ono, "Some topological genera and Jacobi forms", arXiv:2502.02432,
   https://arxiv.org/abs/2502.02432. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.PowerSeries.Substitution
public import Papers.arxiv_2502_02432.Defs
public import TauCeti.RingTheory.PowerSeries.Exp

import TauCeti.RingTheory.PowerSeries.Log

/-!
# Symmetric-Group Cycle Index Polynomials and Exponential Power Series

Defines symmetric-group cycle index polynomials $Z(\mathfrak{S}_k; x)$ and their generating series
over a commutative $\mathbb{Q}$-algebra, proving Pólya's generating function identity and
partition-multiplicity expansions directly via finite-product expansion.

## Source correspondence

Corresponds to Section 3.1 (equation `(3.1)`, Lemma 3.1, and Example), Section 3.2, and
Section 3.3 of `GenusJacobi_Revision.tex`. The cycle index
definitions and Pólya generating function are kept self-contained on `TauCeti` because
`PaperLib.Combinatorics.Enumerative.CycleIndex` currently depends on uncompilable upstream
files on Lean `v4.36.0`.
-/

public section
namespace Papers.arxiv_2502_02432
open Finset PowerSeries
open scoped Nat PowerSeries
noncomputable section CycleIndex

/-- Cycle index polynomial of the symmetric group $\mathfrak{S}_k$. -/
def symmCycleIndex {R : Type*} [CommRing R] [Algebra ℚ R] (k : ℕ) (x : ℕ → R) : R :=
  ∑ μ : k.Partition, algebraMap ℚ R ((TauCeti.zPart μ : ℚ)⁻¹) * (μ.parts.map x).prod
/-- Definitional formula for `symmCycleIndex`. -/
theorem symmCycleIndex_def {R : Type*} [CommRing R] [Algebra ℚ R] (k : ℕ) (x : ℕ → R) :
    symmCycleIndex k x = ∑ μ : k.Partition,
      algebraMap ℚ R ((TauCeti.zPart μ : ℚ)⁻¹) * (μ.parts.map x).prod := by rfl

/-- Generating series $\sum_{k \ge 0} Z(\mathfrak{S}_k; x) X^k \in R\llbracket X \rrbracket$. -/
def symmCycleIndexSeries {R : Type*} [CommRing R] [Algebra ℚ R] (x : ℕ → R) : R⟦X⟧ :=
  mk fun k ↦ symmCycleIndex k x
/-- Definitional formula for `symmCycleIndexSeries`. -/
theorem symmCycleIndexSeries_def {R : Type*} [CommRing R] [Algebra ℚ R] (x : ℕ → R) :
    symmCycleIndexSeries x = mk fun k ↦ symmCycleIndex k x := by rfl
/-- Coefficient extraction for `symmCycleIndexSeries`. -/
@[simp, grind =]
theorem coeff_symmCycleIndexSeries {R : Type*} [CommRing R] [Algebra ℚ R] (k : ℕ) (x : ℕ → R) :
    coeff k (symmCycleIndexSeries x) = symmCycleIndex k x := by exact coeff_mk k _

private lemma subst_exp_add {R : Type*} [CommRing R] [Algebra ℚ R] {g₁ g₂ : R⟦X⟧}
    (hg₁ : constantCoeff g₁ = 0) (hg₂ : constantCoeff g₂ = 0) :
    (exp R).subst (g₁ + g₂) = (exp R).subst g₁ * (exp R).subst g₂ := by
  have hg12 : constantCoeff (g₁ + g₂) = 0 := by rw [map_add, hg₁, hg₂, add_zero]
  rw [← logOf_inj (constantCoeff_subst_exp hg12)
      (by rw [map_mul, constantCoeff_subst_exp hg₁, constantCoeff_subst_exp hg₂, one_mul]),
    logOf_subst_exp hg12, logOf_mul (constantCoeff_subst_exp hg₁) (constantCoeff_subst_exp hg₂),
    logOf_subst_exp hg₁, logOf_subst_exp hg₂]

private lemma subst_exp_sum {ι R : Type*} [CommRing R] [Algebra ℚ R] (s : Finset ι)
    (f : ι → R⟦X⟧) (hf : ∀ i ∈ s, constantCoeff (f i) = 0) :
    (exp R).subst (∑ i ∈ s, f i) = ∏ i ∈ s, (exp R).subst (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, prod_empty,
      ← logOf_inj (constantCoeff_subst_exp (map_zero _)) (map_one _),
      logOf_subst_exp (map_zero _), logOf_one]
  | @insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha, subst_exp_add (hf a (mem_insert_self a s))
        (by rw [map_sum]; exact sum_eq_zero fun i hi ↦ hf i (mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (mem_insert_of_mem hi)]

private lemma coeff_subst_exp_C_mul_X_pow {R : Type*} [CommRing R] [Algebra ℚ R]
    {j : ℕ} (hj : j ≠ 0) (a : R) (n : ℕ) :
    coeff n ((exp R).subst (C a * X ^ j)) =
      if j ∣ n then algebraMap ℚ R (((n / j).factorial : ℚ)⁻¹) * a ^ (n / j) else 0 := by
  have hsub : (C a * X ^ j : R⟦X⟧) = (a • (X : R⟦X⟧)).subst (X ^ j : R⟦X⟧) := by
    rw [subst_smul (HasSubst.X_pow hj), subst_X (HasSubst.X_pow hj), smul_eq_C_mul]
  rw [hsub, ← subst_comp_subst_apply (HasSubst.smul_X' a) (HasSubst.X_pow hj),
    ← rescale_eq_subst, coeff_subst_X_pow hj]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, coeff_rescale, coeff_exp, one_div, mul_comm]

private lemma parts_toFinset_subset_Icc {k : ℕ} (μ : k.Partition) :
    μ.parts.toFinset ⊆ Icc 1 k := fun _ hj ↦
  mem_Icc.mpr ⟨μ.parts_pos (Multiset.mem_toFinset.mp hj),
    Nat.Partition.le_of_mem_parts (Multiset.mem_toFinset.mp hj)⟩

private lemma prod_map_multiset_eq_prod_count {M : Type*} [CommMonoid M]
    (s : Multiset ℕ) (t : Finset ℕ) (ht : s.toFinset ⊆ t) (f : ℕ → M) :
    (s.map f).prod = ∏ j ∈ t, f j ^ s.count j := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : a ∈ t := ht (Multiset.mem_toFinset.mpr (Multiset.mem_cons_self a s))
    rw [Multiset.map_cons, Multiset.prod_cons, ih fun _ hx ↦
        ht (Multiset.mem_toFinset.mpr (Multiset.mem_cons_of_mem (Multiset.mem_toFinset.mp hx))),
      ← mul_prod_erase t (fun j ↦ f j ^ s.count j) ha,
      ← mul_prod_erase t (fun j ↦ f j ^ (a ::ₘ s).count j) ha,
      Multiset.count_cons_self, pow_succ', mul_assoc]
    congr 2; exact prod_congr rfl fun j hj ↦ by rw [Multiset.count_cons_of_ne (ne_of_mem_erase hj)]

private def partToFinsupp (k : ℕ) (μ : k.Partition) : ℕ →₀ ℕ :=
  Finsupp.onFinset (Icc 1 k) (fun j ↦ j * μ.parts.count j) fun _ hj ↦
    have hmem := Multiset.count_pos.mp (Nat.pos_of_ne_zero (right_ne_zero_of_mul hj))
    mem_Icc.mpr ⟨μ.parts_pos hmem, Nat.Partition.le_of_mem_parts hmem⟩

private lemma partToFinsupp_mem_antidiag (k : ℕ) (μ : k.Partition) :
    partToFinsupp k μ ∈ (Icc 1 k).finsuppAntidiag k := by
  refine mem_finsuppAntidiag.mpr ⟨?_, Finsupp.support_onFinset_subset⟩
  calc ∑ j ∈ Icc 1 k, j * μ.parts.count j
      = ∑ j ∈ Icc 1 k, μ.parts.count j • j := sum_congr rfl fun _ _ ↦ by rw [smul_eq_mul, mul_comm]
    _ = μ.parts.sum := (sum_multiset_count_of_subset μ.parts _ (parts_toFinset_subset_Icc μ)).symm
    _ = k := μ.parts_sum

private lemma partToFinsupp_injective (k : ℕ) : Function.Injective (partToFinsupp k) := by
  intro μ₁ μ₂ h; ext j
  by_cases hj : j = 0
  · subst hj; simp only [Multiset.count_eq_zero.mpr fun h0 ↦ Nat.ne_of_gt (μ₁.parts_pos h0) rfl,
      Multiset.count_eq_zero.mpr fun h0 ↦ Nat.ne_of_gt (μ₂.parts_pos h0) rfl]
  · exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hj) (congrArg (fun f ↦ f j) h)

private lemma exists_partToFinsupp_of_dvd {k : ℕ} {l : ℕ →₀ ℕ}
    (hl : l ∈ (Icc 1 k).finsuppAntidiag k) (hdvd : ∀ j ∈ Icc 1 k, j ∣ l j) :
    ∃ μ : k.Partition, partToFinsupp k μ = l := by
  rw [mem_finsuppAntidiag] at hl
  let parts : Multiset ℕ := ∑ j ∈ Icc 1 k, Multiset.replicate (l j / j) j
  have hpos : ∀ {i : ℕ}, i ∈ parts → 0 < i := fun {i} hi ↦ by
    dsimp only [parts] at hi; rw [Multiset.mem_sum] at hi
    obtain ⟨j, hj, hij⟩ := hi; rw [Multiset.eq_of_mem_replicate hij]; exact (mem_Icc.mp hj).1
  have hsum : parts.sum = k := by
    calc parts.sum = ∑ j ∈ Icc 1 k, (Multiset.replicate (l j / j) j).sum := by
          simp only [parts, Multiset.sum_sum]
      _ = ∑ j ∈ Icc 1 k, l j := sum_congr rfl fun j hj ↦ by
          rw [Multiset.sum_replicate, smul_eq_mul, Nat.div_mul_cancel (hdvd j hj)]
      _ = k := hl.1
  refine ⟨⟨parts, hpos, hsum⟩, ?_⟩; ext j; change j * parts.count j = l j
  have hcount : parts.count j = ∑ i ∈ Icc 1 k, (Multiset.replicate (l i / i) i).count j := by
    simp only [parts, Multiset.count_sum']
  by_cases hj : j ∈ Icc 1 k
  · rw [hcount, sum_eq_single j]
    · rw [Multiset.count_replicate_self, Nat.mul_div_cancel' (hdvd j hj)]
    · intro i _ hij; rw [Multiset.count_replicate, ite_eq_right_iff.mpr fun h ↦ absurd h hij]
    · exact fun hnot ↦ absurd hj hnot
  · rw [hcount, sum_eq_zero fun i hi ↦ by
        rw [Multiset.count_replicate, ite_eq_right_iff.mpr fun (h : i = j) ↦ absurd (h ▸ hi) hj],
      mul_zero, Finsupp.notMem_support_iff.mp fun hsup ↦ hj (hl.2 hsup)]

/-- Partition-multiplicity formula for the $k$-th coefficient of
$\exp\bigl(\sum_{j \ge 1} c_j X^j\bigr)$ over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem coeff_subst_exp_mk_eq_sum_partition {R : Type*} [CommRing R] [Algebra ℚ R]
    (k : ℕ) (c : ℕ → R) :
    coeff k ((exp R).subst (mk fun j ↦ if j = 0 then 0 else c j)) =
      ∑ μ : k.Partition, ∏ j ∈ Icc 1 k,
        algebraMap ℚ R (((TauCeti.partMultiplicity μ j).factorial : ℚ)⁻¹) *
          c j ^ TauCeti.partMultiplicity μ j := by
  let g : R⟦X⟧ := mk fun j ↦ if j = 0 then 0 else c j
  let gk : R⟦X⟧ := ∑ j ∈ Icc 1 k, C (c j) * X ^ j
  have hg0 : constantCoeff g = 0 := by rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]; simp
  have hdvd : X ^ (k + 1) ∣ g - gk := by
    rw [X_pow_dvd_iff]; intro m hm; rw [map_sub, coeff_mk, map_sum]
    cases m with
    | zero =>
      simp only [↓reduceIte, zero_sub, neg_eq_zero]
      exact sum_eq_zero fun j hj ↦ by
        rw [coeff_C_mul, coeff_X_pow,
          ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Nat.ne_of_gt (mem_Icc.mp hj).1), mul_zero]
    | succ r =>
      have hmem : r + 1 ∈ Icc 1 k := mem_Icc.mpr ⟨Nat.succ_pos r, Nat.lt_succ_iff.mp hm⟩
      simp only [Nat.succ_ne_zero, ↓reduceIte]; rw [sum_eq_single (r + 1)]
      · rw [coeff_C_mul, coeff_X_pow, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one, sub_self]
      · intro j _ hj
        rw [coeff_C_mul, coeff_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hj, mul_zero]
      · exact fun hnot ↦ absurd hmem hnot
  have hcoeff_eq : coeff k ((exp R).subst g) = coeff k ((exp R).subst gk) := sub_eq_zero.mp <| by
    simpa [map_sub] using (X_pow_dvd_iff.mp
      (X_pow_dvd_subst_sub_subst hg0 hdvd (exp R))) k (Nat.lt_succ_self k)
  change coeff k ((exp R).subst g) = _
  rw [hcoeff_eq, subst_exp_sum _ _ fun j hj ↦ by simp [Nat.ne_of_gt (mem_Icc.mp hj).1], coeff_prod]
  have hsub : univ.image (partToFinsupp k) ⊆ (Icc 1 k).finsuppAntidiag k := fun _ hl ↦
    let ⟨μ, _, hμ⟩ := mem_image.mp hl; hμ ▸ partToFinsupp_mem_antidiag k μ
  rw [← sum_subset hsub, sum_image fun a _ b _ h ↦ partToFinsupp_injective k h]
  · refine sum_congr rfl fun μ _ ↦ prod_congr rfl fun j hj ↦ ?_
    have hj0 : j ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hj).1
    have hval : partToFinsupp k μ j = j * μ.parts.count j := rfl
    rw [coeff_subst_exp_C_mul_X_pow hj0, hval,
      ite_eq_left_iff.mpr fun h ↦ absurd (dvd_mul_right j _) h,
      Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hj0), TauCeti.partMultiplicity_eq_count]
  · intro l hl hnot; by_contra hne
    have hall : ∀ j ∈ Icc 1 k, j ∣ l j := fun j hj ↦ by
      by_contra hndvd; refine hne (prod_eq_zero hj ?_)
      rw [coeff_subst_exp_C_mul_X_pow (Nat.ne_of_gt (mem_Icc.mp hj).1),
        ite_eq_right_iff.mpr fun h ↦ absurd h hndvd]
    obtain ⟨μ, rfl⟩ := exists_partToFinsupp_of_dvd hl hall
    exact hnot (mem_image.mpr ⟨μ, mem_univ μ, rfl⟩)

/-- Pólya's exponential generating function identity for symmetric-group cycle index polynomials. -/
theorem symmCycleIndexSeries_eq_subst_exp {R : Type*} [CommRing R] [Algebra ℚ R] (x : ℕ → R) :
    symmCycleIndexSeries x =
      (exp R).subst (mk fun k ↦ if k = 0 then 0 else algebraMap ℚ R ((k : ℚ)⁻¹) * x k) := by
  refine PowerSeries.ext fun k ↦ ?_
  rw [coeff_symmCycleIndexSeries, symmCycleIndex_def, coeff_subst_exp_mk_eq_sum_partition]
  refine sum_congr rfl fun μ _ ↦ ?_
  have hz : TauCeti.zPart μ = ∏ j ∈ Icc 1 k,
      j ^ TauCeti.partMultiplicity μ j * (TauCeti.partMultiplicity μ j).factorial := by
    rw [TauCeti.zPart_def]
    refine prod_subset (parts_toFinset_subset_Icc μ) fun j _ hnot ↦ ?_
    rw [show TauCeti.partMultiplicity μ j = 0 from by
      rw [TauCeti.partMultiplicity_eq_count, Multiset.count_eq_zero]
      exact fun hmem ↦ hnot (Multiset.mem_toFinset.mpr hmem),
      pow_zero, Nat.factorial_zero, mul_one]
  rw [hz, prod_map_multiset_eq_prod_count μ.parts (Icc 1 k) (parts_toFinset_subset_Icc μ) x,
    Nat.cast_prod, ← prod_inv_distrib, map_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ ↦ ?_
  rw [TauCeti.partMultiplicity_eq_count, Nat.cast_mul, Nat.cast_pow, mul_inv, map_mul, mul_pow,
    ← inv_pow, map_pow]; ring

/-- Zeroth symmetric-group cycle index: $Z(\mathfrak{S}_0; x) = 1$. -/
theorem symmCycleIndex_zero {R : Type*} [CommRing R] [Algebra ℚ R] (x : ℕ → R) :
    symmCycleIndex 0 x = 1 := by
  have h := congrArg (coeff 0) (symmCycleIndexSeries_eq_subst_exp x)
  rwa [coeff_symmCycleIndexSeries, coeff_zero_eq_constantCoeff_apply,
    constantCoeff_subst_exp (by rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]; simp)] at h

/-- First symmetric-group cycle index: $Z(\mathfrak{S}_1; x) = x_1$. -/
theorem symmCycleIndex_one {R : Type*} [CommRing R] [Algebra ℚ R] (x : ℕ → R) :
    symmCycleIndex 1 x = x 1 := by
  have h := congrArg (coeff 1) (symmCycleIndexSeries_eq_subst_exp x)
  rw [coeff_symmCycleIndexSeries,
    coeff_one_subst (by rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]; simp)] at h
  simpa [coeff_exp] using h

/-- Second symmetric-group cycle index: $Z(\mathfrak{S}_2; x) = \frac{1}{2}(x_1^2 + x_2)$. -/
theorem symmCycleIndex_two {R : Type*} [CommRing R] [Algebra ℚ R] (x : ℕ → R) :
    symmCycleIndex 2 x = algebraMap ℚ R (1 / 2) * (x 1 ^ 2 + x 2) := by
  let g : R⟦X⟧ := mk fun k ↦ if k = 0 then 0 else algebraMap ℚ R ((k : ℚ)⁻¹) * x k
  rw [show symmCycleIndex 2 x = coeff 2 ((exp R).subst g) by
      simpa using congrArg (coeff 2) (symmCycleIndexSeries_eq_subst_exp x),
    coeff_subst_eq_sum_range _ (by rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]; simp)]
  simp only [g, sum_range_succ, sum_range_zero, pow_zero, pow_one, sq, coeff_one, coeff_mul,
    Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, sum_singleton, coeff_exp,
    coeff_mk, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one,
    Nat.cast_ofNat, OfNat.ofNat_ne_zero, one_ne_zero, ↓reduceIte, smul_eq_mul, zero_mul, mul_zero,
    zero_add, add_zero, div_one, map_one, one_mul, ← one_div]; ring

/-- Third symmetric-group cycle index:
$Z(\mathfrak{S}_3; x) = \frac{1}{6}(x_1^3 + 3 x_1 x_2 + 2 x_3)$. -/
theorem symmCycleIndex_three {R : Type*} [CommRing R] [Algebra ℚ R] (x : ℕ → R) :
    symmCycleIndex 3 x = algebraMap ℚ R (1 / 6) * (x 1 ^ 3 + 3 * x 1 * x 2 + 2 * x 3) := by
  let g : R⟦X⟧ := mk fun k ↦ if k = 0 then 0 else algebraMap ℚ R ((k : ℚ)⁻¹) * x k
  rw [show symmCycleIndex 3 x = coeff 3 ((exp R).subst g) by
      simpa using congrArg (coeff 3) (symmCycleIndexSeries_eq_subst_exp x),
    coeff_subst_eq_sum_range _ (by rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]; simp)]
  simp only [g, sum_range_succ, sum_range_zero, pow_zero, pow_succ, coeff_one, coeff_mul,
    Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, sum_singleton, coeff_exp,
    coeff_mk, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
    show (3 : ℕ).factorial = 6 by decide, Nat.reduceAdd, Nat.cast_one, Nat.cast_ofNat,
    OfNat.ofNat_ne_zero, one_ne_zero, ↓reduceIte, smul_eq_mul, zero_mul, mul_zero, zero_add,
    add_zero, div_one, map_one, one_mul, ← one_div]
  have h13 : algebraMap ℚ R (1 / 3) = 2 * algebraMap ℚ R (1 / 6) := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num
  have h22 : algebraMap ℚ R (1 / 2) * algebraMap ℚ R (1 / 2) * 2 = 3 * algebraMap ℚ R (1 / 6) := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_ofNat (algebraMap ℚ R) 3, ← map_mul, ← map_mul,
      ← map_mul]; norm_num
  linear_combination x 3 * h13 + x 1 * x 2 * h22

/-- Multivariate power-sum expansion of
$\prod_{i \in \sigma} \exp\bigl(\sum_{j \ge 1} c_j X_i^j T^j\bigr)$. -/
theorem coeff_prod_subst_exp_mk_C_mul_X_pow {σ R : Type*} [Fintype σ] [CommRing R] [Algebra ℚ R]
    (k : ℕ) (c : ℕ → R) :
    coeff k (∏ i : σ, (exp (MvPolynomial σ R)).subst
        (mk fun j ↦ if j = 0 then 0 else MvPolynomial.C (c j) * (MvPolynomial.X i) ^ j)) =
      ∑ μ : k.Partition, (∏ j ∈ Icc 1 k,
          algebraMap ℚ R (((TauCeti.partMultiplicity μ j).factorial : ℚ)⁻¹) *
            c j ^ TauCeti.partMultiplicity μ j) • MvPolynomial.psumPart σ R μ := by
  rw [← subst_exp_sum univ _ fun i _ ↦ by rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]; simp]
  have hsum : (∑ i : σ, mk fun j ↦
        if j = 0 then 0 else MvPolynomial.C (c j) * (MvPolynomial.X i : MvPolynomial σ R) ^ j) =
      mk fun j ↦ if j = 0 then 0 else MvPolynomial.C (c j) * MvPolynomial.psum σ R j := by
    refine PowerSeries.ext fun j ↦ ?_; rw [map_sum, coeff_mk]
    by_cases hj : j = 0 <;> simp [hj, ← mul_sum, MvPolynomial.psum]
  rw [hsum, coeff_subst_exp_mk_eq_sum_partition]
  refine sum_congr rfl fun μ _ ↦ ?_
  have hpsum : MvPolynomial.psumPart σ R μ =
      ∏ j ∈ Icc 1 k, MvPolynomial.psum σ R j ^ TauCeti.partMultiplicity μ j := by
    rw [MvPolynomial.psumPart]; simpa [TauCeti.partMultiplicity_eq_count] using
      prod_map_multiset_eq_prod_count μ.parts (Icc 1 k) (parts_toFinset_subset_Icc μ) _
  rw [MvPolynomial.smul_eq_C_mul, hpsum, map_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ ↦ ?_
  rw [map_mul, map_pow, ← MvPolynomial.algebraMap_eq,
    IsScalarTower.algebraMap_apply ℚ R (MvPolynomial σ R), MvPolynomial.algebraMap_eq, mul_pow]
  ring

end CycleIndex
end Papers.arxiv_2502_02432
end
