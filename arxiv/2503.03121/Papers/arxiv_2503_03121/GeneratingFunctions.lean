module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyunsoo Cho, Eunmi Kim, Ae Ja Yee, "The
   Littlewood decomposition via colored Frobenius partitions", arXiv:2503.03121,
   https://arxiv.org/abs/2503.03121, DOI: https://doi.org/10.1007/s11139-025-01186-4. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Overpartition.GeneratingSeries
public import PaperLib.Combinatorics.Young.CoreSeries
public import PaperLib.Combinatorics.Young.SelfConjugateHooks
public import PaperLib.NumberTheory.QSeries.JacobiTripleProduct
public import Mathlib.Algebra.Polynomial.Laurent
public import Papers.arxiv_2503_03121.LittlewoodBijection
public import Papers.arxiv_2503_03121.SelfConjugateAndDoubled
public import TauCeti.Algebra.Polynomial.Laurent.Coeff

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.PowerSeries.CoeffProd

/-!
# Generating-Function Identities for the Littlewood Decomposition

Formalizes the formal power series and Laurent-polynomial generating-function identities from
Cho, Kim, and Yee, *The Littlewood decomposition via colored Frobenius partitions*
(`arXiv:2503.03121`), under standard Lean axioms:

1. **Constant-term operator and Jacobi's triple product**: `constTermZ`, Jacobi's triple product
   identity in `(LaurentPolynomial R)⟦X⟧`, and the Frobenius-partition constant-term identity.
2. **$t$-core generating series and Section 3 identities**: `coreSeries R t`, the Littlewood
   product factorization, the zero-sum lattice theta sum on `coreWeightOfVec`, and the
   constant-term derivation.
3. **Section 4 generating functions for self-conjugate and doubled distinct partitions**:
   residue-class product factorizations and Jacobi triple product evaluations for canonical
   `Nat.Partition.selfConjugateSeries R` (via `Nat.Partition.oddDistinctsSeries R`) and
   `doubledDistinctSeries R` (via `PowerSeries.expand 2 _ (Nat.Partition.distinctsSeries R)`) for
   even and odd `t`.

All declarations live in `namespace Papers.arxiv_2503_03121`.

## Main declarations

- `constTermZ`, `coeff_constTermZ`, `constTermZ_mul_map_C`, `continuous_constTermZ`,
  `hasSum_constTermZ`, `constTermZ_tsum`.
- `jacobi_triple_product_laurent`, `jacobi_triple_product_eq_partitionSeries_mul`,
  `partitionSeries_eq_constTermZ`.
- `coreSeries`, `coreSeries_eq_pCorePowerSeries`, `partitionSeries_eq_coreSeries_mul_expand_pow`,
  `coreWeightOfVec`, `coreWeightOfVec_eq_card_coreOfCharge`, `two_mul_coreWeightOfVec_eq_sq`,
  `two_mul_coreWeightOfVec_eq_shifted`, `hasSum_coreSeries_zeroSumVec`,
  `coreSeries_eq_tsum_zeroSumVec`, `partitionSeries_eq_constTermZ_prod`,
  `prod_laurent_eq_expand_partitionSeries_pow_mul_prod_tsum`,
  `constTermZ_prod_tsum_eq_tsum_zeroSumVec`, `partitionSeries_eq_expand_pow_mul_tsum_zeroSumVec`.
- `oddDistinctsSeries_eq_prod_even`, `oddDistinctsSeries_mul_expand_pentagonalSeries_even`,
  `oddDistinctsSeries_eq_expand_partitionSeries_even`, `oddDistinctsSeries_eq_prod_odd`,
  `oddDistinctsSeries_eq_expand_partitionSeries_odd`,
  `selfConjugateSeries_eq_expand_partitionSeries_even`,
  `selfConjugateSeries_eq_expand_partitionSeries_odd`.
- `expand_two_distinctsSeries_eq_tprod`, `expand_two_distinctsSeries_eq_prod_odd`,
  `expand_two_distinctsSeries_eq_expand_partitionSeries_odd`,
  `expand_two_distinctsSeries_eq_prod_even`,
  `expand_two_distinctsSeries_eq_expand_partitionSeries_even`,
  `doubledDistinctSeries`, `doubledDistinctSeries_eq_expand_two_distinctsSeries`,
  `doubledDistinctSeries_eq_expand_partitionSeries_odd`,
  `doubledDistinctSeries_eq_expand_partitionSeries_even`.

## Source correspondence

Source file:
`Littlewood_decomposition_via_colored_Frobenius_partitions_re.tex`
(`arXiv:2503.03121`): Section 1 `\eqref{eq:Frob}`, Section 2.2 `\eqref{JTP}`, Section 3
`\eqref{bijection1}`, `\eqref{new-bijection1}`, `\eqref{char}`, `\eqref{bijection2}`, Section 4.1
generating functions for `sc(n)`, and Section 4.2 generating functions for `dd(n)`.

## Formalization Notes

None.
-/

@[expose] public section

open PowerSeries (X)
open scoped BigOperators Finset PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2503_03121

/-! ### Private power-series congruence, product-splitting, and arithmetic helpers -/

private theorem coeff_eq_of_X_pow_dvd_sub {R : Type*} [CommRing R] {f g : R⟦X⟧} {n : ℕ}
    (h : X ^ (n + 1) ∣ f - g) : f.coeff n = g.coeff n := by
  have h0 : (f - g).coeff n = 0 := PowerSeries.X_pow_dvd_iff.mp h n (Nat.lt_succ_self n)
  rw [map_sub, sub_eq_zero] at h0; exact h0

private theorem X_pow_dvd_prod_sub_prod {ι R : Type*} [CommRing R]
    (s : Finset ι) {f g : ι → R⟦X⟧} {m : ℕ} (h : ∀ i ∈ s, X ^ m ∣ f i - g i) :
    X ^ m ∣ (∏ i ∈ s, f i) - ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      show f a * ∏ i ∈ s, f i - g a * ∏ i ∈ s, g i =
        (f a - g a) * ∏ i ∈ s, f i + g a * ((∏ i ∈ s, f i) - ∏ i ∈ s, g i) by ring]
    exact dvd_add (dvd_mul_of_dvd_left (h a (Finset.mem_insert_self a s)) _)
      (dvd_mul_of_dvd_right (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)) _)

private theorem X_pow_dvd_tprod_sub_finset {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {f : ℕ → R⟦X⟧} (hf : ∀ n i, n < i → X ^ (n + 1) ∣ f i - 1)
    {n N : ℕ} (hnN : n + 1 ≤ N) :
    X ^ (n + 1) ∣ (∏' i : ℕ, f i) - ∏ i ∈ Finset.range N, f i := by
  have hp : HasProd f (PowerSeries.mk fun d ↦ (∏ i ∈ Finset.range (d + 1), f i).coeff d) :=
    PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1))
      fun d i hi ↦ hf d i (Nat.lt_of_succ_le (Nat.le_of_not_lt (Finset.mem_range.not.mp hi)))
  rw [PowerSeries.X_pow_dvd_iff]; intro d hd
  rw [map_sub, hp.tprod_eq, PowerSeries.coeff_mk, sub_eq_zero]
  refine (PowerSeries.coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one
    (Finset.range_mono (by omega : d + 1 ≤ N)) fun i hi ↦ ?_).symm
  rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hi; exact hf d i (by omega)

private theorem tprod_split_mod {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {M : ℕ} (hM : 0 < M) {f : ℕ → R⟦X⟧} (hf : ∀ n i, n < i → X ^ (n + 1) ∣ f i - 1) :
    (∏' i : ℕ, f i) = ∏ r : Fin M, ∏' k : ℕ, f (M * k + r.1) := by
  ext n
  have hL := X_pow_dvd_tprod_sub_finset hf (Nat.le_mul_of_pos_left (n + 1) hM)
  have hR : X ^ (n + 1) ∣ (∏ r : Fin M, ∏' k : ℕ, f (M * k + r.1)) -
      ∏ r : Fin M, ∏ k ∈ Finset.range (n + 1), f (M * k + r.1) :=
    X_pow_dvd_prod_sub_prod Finset.univ fun r _ ↦
      X_pow_dvd_tprod_sub_finset (fun d k hdk ↦ hf d (M * k + r.1) (by nlinarith)) le_rfl
  rw [coeff_eq_of_X_pow_dvd_sub hL, coeff_eq_of_X_pow_dvd_sub hR]
  congr 1; rw [← Finset.prod_product']
  refine Finset.prod_bij (fun i _ ↦ (⟨i % M, Nat.mod_lt i hM⟩, i / M))
    (fun i hi ↦ Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (Finset.mem_range.mp hi))⟩)
    (fun a _ b _ h ↦ by
      have h1 : a % M = b % M := congrArg (fun p : Fin M × ℕ ↦ p.1.1) h
      have h2 : a / M = b / M := congrArg Prod.snd h
      have ha := Nat.div_add_mod a M; rw [h1, h2] at ha; exact ha.symm.trans (Nat.div_add_mod b M))
    (fun ⟨r, k⟩ hk ↦ ⟨M * k + r.1, Finset.mem_range.mpr (by
      have := Finset.mem_range.mp (Finset.mem_product.mp hk).2; have := r.2; nlinarith), by
      ext
      · simp [Nat.add_mod, Nat.mul_mod_right, Nat.mod_eq_of_lt r.2]
      · simp [Nat.mul_add_div hM, Nat.div_eq_of_lt r.2]⟩)
    (fun i _ ↦ by dsimp only; rw [Nat.div_add_mod])

private theorem hasSum_of_X_pow_dvd {ι R : Type*} [CommRing R] [TopologicalSpace R]
    {g : ι → R⟦X⟧} {B : ℕ → Finset ι} (hg : ∀ n i, i ∉ B n → X ^ (n + 1) ∣ g i) :
    HasSum g (PowerSeries.mk fun n ↦ (∑ i ∈ B n, g i).coeff n) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro n
  rw [PowerSeries.coeff_mk, map_sum]
  exact hasSum_sum_of_ne_finset_zero fun i hi ↦
    PowerSeries.X_pow_dvd_iff.mp (hg n i hi) n (Nat.lt_succ_self n)

private theorem coeff_tsum_of_X_pow_dvd {ι R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {g : ι → R⟦X⟧} {B : ℕ → Finset ι} (hg : ∀ n i, i ∉ B n → X ^ (n + 1) ∣ g i)
    (n : ℕ) : (∑' i, g i).coeff n = (∑ i ∈ B n, g i).coeff n := by
  rw [(hasSum_of_X_pow_dvd hg).tsum_eq, PowerSeries.coeff_mk]

private theorem prod_tsum_eq_tsum_pi {m : ℕ} {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {g : Fin m → ℤ → R⟦X⟧} {B : ℕ → Finset ℤ}
    (hB_mono : ∀ ⦃d n⦄, d ≤ n → B d ⊆ B n) (hg : ∀ j n k, k ∉ B n → X ^ (n + 1) ∣ g j k) :
    (∏ j : Fin m, ∑' k : ℤ, g j k) = ∑' v : Fin m → ℤ, ∏ j : Fin m, g j (v j) := by
  have hpi : ∀ n (v : Fin m → ℤ), v ∉ Fintype.piFinset (fun _ : Fin m ↦ B n) →
      X ^ (n + 1) ∣ ∏ j : Fin m, g j (v j) := fun n v hv ↦ by
    rw [Fintype.mem_piFinset] at hv; push Not at hv; obtain ⟨j, hj⟩ := hv
    exact dvd_trans (hg j n (v j) hj) (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
  ext n
  have hL : X ^ (n + 1) ∣ (∏ j : Fin m, ∑' k : ℤ, g j k) - ∏ j : Fin m, ∑ k ∈ B n, g j k :=
    X_pow_dvd_prod_sub_prod Finset.univ fun j _ ↦ by
      rw [PowerSeries.X_pow_dvd_iff]; intro d hd
      rw [map_sub, coeff_tsum_of_X_pow_dvd (hg j) d, sub_eq_zero, map_sum, map_sum]
      exact Finset.sum_subset (hB_mono (Nat.le_of_lt_succ hd)) fun k _ hk ↦
        PowerSeries.X_pow_dvd_iff.mp (hg j d k hk) d (Nat.lt_succ_self d)
  rw [coeff_eq_of_X_pow_dvd_sub hL, coeff_tsum_of_X_pow_dvd hpi n, Finset.prod_univ_sum]

private theorem fin_prod_pair_even {M : Type*} [CommMonoid M] (m : ℕ) (F : Fin (2 * m) → M) :
    (∏ r : Fin (2 * m), F r) =
      ∏ j : Fin m, (F ⟨j.1, by omega⟩ * F ⟨2 * m - 1 - j.1, by omega⟩) := by
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun r : Fin (2 * m) ↦ r.1 < m),
    Finset.prod_mul_distrib]
  congr 1
  · refine Finset.prod_bij (fun r hr ↦ ⟨r.1, (Finset.mem_filter.mp hr).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ ↦ ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  · refine Finset.prod_bij
      (fun r hr ↦ ⟨2 * m - 1 - r.1, by have := (Finset.mem_filter.mp hr).2; have := r.2; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a ha b hb h ↦ by
        have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2
        have hval := congrArg Fin.val h; dsimp only at hval; exact Fin.ext (by omega))
      (fun j _ ↦ ⟨⟨2 * m - 1 - j.1, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
        Fin.ext (by dsimp only; omega)⟩)
      (fun r hr ↦ by
        have := (Finset.mem_filter.mp hr).2; congr 1; exact Fin.ext (by dsimp only; omega))

private theorem fin_prod_pair_odd_mid {M : Type*} [CommMonoid M] (m : ℕ)
    (F : Fin (2 * m + 1) → M) :
    (∏ r : Fin (2 * m + 1), F r) =
      F ⟨m, by omega⟩ * ∏ j : Fin m, (F ⟨j.1, by omega⟩ * F ⟨2 * m - j.1, by omega⟩) := by
  rw [← Finset.mul_prod_erase Finset.univ F (Finset.mem_univ ⟨m, by omega⟩)]
  congr 1
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase ⟨m, by omega⟩)
    (fun r : Fin (2 * m + 1) ↦ r.1 < m), Finset.prod_mul_distrib]
  congr 1
  · refine Finset.prod_bij (fun r hr ↦ ⟨r.1, (Finset.mem_filter.mp hr).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ ↦ ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
          Finset.mem_univ _⟩, j.2⟩, rfl⟩) (fun _ _ ↦ rfl)
  · refine Finset.prod_bij
      (fun r hr ↦ ⟨2 * m - r.1, by
        have hm := Finset.mem_filter.mp hr
        have : r.1 ≠ m := fun h ↦ (Finset.mem_erase.mp hm.1).1 (Fin.ext h)
        have := r.2; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a ha b hb h ↦ by
        have hval := congrArg Fin.val h; dsimp only at hval; exact Fin.ext (by omega))
      (fun j _ ↦ ⟨⟨2 * m - j.1, by omega⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
          Finset.mem_univ _⟩, by dsimp only; omega⟩, Fin.ext (by dsimp only; omega)⟩)
      (fun r hr ↦ by
        have hm := Finset.mem_filter.mp hr
        have : r.1 ≠ m := fun h ↦ (Finset.mem_erase.mp hm.1).1 (Fin.ext h)
        congr 1; exact Fin.ext (by dsimp only; omega))

private theorem fin_prod_pair_odd_last {M : Type*} [CommMonoid M] (m : ℕ)
    (F : Fin (2 * m + 1) → M) :
    (∏ r : Fin (2 * m + 1), F r) =
      F ⟨2 * m, by omega⟩ *
        ∏ j : Fin m, (F ⟨j.1, by omega⟩ * F ⟨2 * m - 1 - j.1, by omega⟩) := by
  rw [Fin.prod_univ_castSucc, mul_comm, fin_prod_pair_even m (fun r ↦ F r.castSucc)]; rfl

private theorem fin_prod_pair_even_two {M : Type*} [CommMonoid M] (m : ℕ)
    (F : Fin (2 * (m + 1)) → M) :
    (∏ r : Fin (2 * (m + 1)), F r) =
      (F ⟨m, by omega⟩ * F ⟨2 * m + 1, by omega⟩) *
        ∏ j : Fin m, (F ⟨j.1, by omega⟩ * F ⟨2 * m - j.1, by omega⟩) := by
  have h1 := Fin.prod_univ_castSucc (n := 2 * m + 1) F
  rw [fin_prod_pair_odd_mid m (fun r ↦ F r.castSucc)] at h1
  calc ∏ r : Fin (2 * (m + 1)), F r
      = F ⟨m, by omega⟩ * (∏ j : Fin m, (F ⟨j.1, by omega⟩ * F ⟨2 * m - j.1, by omega⟩)) *
          F ⟨2 * m + 1, by omega⟩ := h1
    _ = (F ⟨m, by omega⟩ * F ⟨2 * m + 1, by omega⟩) *
          ∏ j : Fin m, (F ⟨j.1, by omega⟩ * F ⟨2 * m - j.1, by omega⟩) := by
        rw [mul_assoc, mul_comm (∏ j : Fin m, _) (F ⟨2 * m + 1, by omega⟩), ← mul_assoc]

private theorem laurent_coeff_sum {ι R : Type*} [Semiring R] (s : Finset ι)
    (f : ι → LaurentPolynomial R) (k : ℤ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

private theorem laurent_T_pow {R : Type*} [Semiring R] (e : ℤ) (m : ℕ) :
    (LaurentPolynomial.T e : LaurentPolynomial R) ^ m = LaurentPolynomial.T (m * e) := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, ih, ← LaurentPolynomial.T_add, Nat.cast_succ]; congr 1; ring

private theorem nat_tri_succ (n : ℕ) : n * (n + 1) / 2 = n * (n - 1) / 2 + n := by
  cases n with
  | zero => rfl
  | succ n =>
    have h1 : (n + 1) * (n + 2) = (n + 1) * n + 2 * (n + 1) := by ring
    rw [Nat.add_sub_cancel, h1, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

private theorem two_mul_nat_tri (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) := by
  rcases Nat.even_or_odd n with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · rw [show (a + a) * (a + a + 1) = 2 * (a * (a + a + 1)) by ring,
      Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  · rw [show (2 * a + 1) * (2 * a + 1 + 1) = 2 * ((2 * a + 1) * (a + 1)) by ring,
      Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

private theorem negSucc_tri_ediv (m : ℕ) :
    (Int.negSucc m) * (Int.negSucc m - 1) / 2 = (((m + 1) * (m + 2) / 2 : ℕ) : ℤ) := by
  have h1 : (Int.negSucc m) * (Int.negSucc m - 1) = (((m + 1) * (m + 2) : ℕ) : ℤ) := by
    simp only [Int.negSucc_eq]; push_cast; ring
  rw [h1]; exact (Int.natCast_ediv _ 2).symm

/-! ### Constant-term operator `[z^0]` and Jacobi's triple product in `(LaurentPolynomial R)⟦X⟧` -/

/-- The constant-term operator `[z^0] : (LaurentPolynomial R)⟦X⟧ → R⟦X⟧` extracting the
`T 0`-coefficient of each `X^n`-coefficient. -/
noncomputable def constTermZ {R : Type*} [Semiring R] (F : (LaurentPolynomial R)⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (F.coeff n).coeff 0

/-- Definitional formula for `constTermZ`. -/
theorem constTermZ_def {R : Type*} [Semiring R] (F : (LaurentPolynomial R)⟦X⟧) :
    constTermZ F = PowerSeries.mk fun n ↦ (F.coeff n).coeff 0 := rfl

/-- Coefficient extraction for `constTermZ`. -/
@[simp, grind =]
theorem coeff_constTermZ {R : Type*} [Semiring R] (F : (LaurentPolynomial R)⟦X⟧) (n : ℕ) :
    (constTermZ F).coeff n = (F.coeff n).coeff 0 := PowerSeries.coeff_mk n _

/-- `constTermZ` sends `0` to `0`. -/
@[simp, grind =]
theorem constTermZ_zero {R : Type*} [Semiring R] :
    constTermZ (0 : (LaurentPolynomial R)⟦X⟧) = 0 := by ext n; simp

/-- `constTermZ` sends `1` to `1`. -/
@[simp, grind =]
theorem constTermZ_one {R : Type*} [Semiring R] :
    constTermZ (1 : (LaurentPolynomial R)⟦X⟧) = 1 := by
  ext n; rw [coeff_constTermZ, PowerSeries.coeff_one, PowerSeries.coeff_one]
  split_ifs <;> simp

/-- `constTermZ` is additive. -/
@[simp]
theorem constTermZ_add {R : Type*} [Semiring R] (F G : (LaurentPolynomial R)⟦X⟧) :
    constTermZ (F + G) = constTermZ F + constTermZ G := by ext n; simp

/-- Any `q`-only series `PowerSeries.map LaurentPolynomial.C f` pulls out of `constTermZ`. -/
theorem constTermZ_mul_map_C {R : Type*} [Semiring R] (f : R⟦X⟧)
    (G : (LaurentPolynomial R)⟦X⟧) :
    constTermZ (PowerSeries.map LaurentPolynomial.C f * G) = f * constTermZ G := by
  ext n
  rw [coeff_constTermZ, PowerSeries.coeff_mul, PowerSeries.coeff_mul, laurent_coeff_sum]
  refine Finset.sum_congr rfl fun ab _ ↦ ?_
  rw [PowerSeries.coeff_map, LaurentPolynomial.coeff_C_mul, coeff_constTermZ]

/-- `constTermZ` is a left inverse to `PowerSeries.map LaurentPolynomial.C`. -/
@[simp]
theorem constTermZ_map_C {R : Type*} [Semiring R] (f : R⟦X⟧) :
    constTermZ (PowerSeries.map LaurentPolynomial.C f) = f := by
  simpa only [mul_one, constTermZ_one] using constTermZ_mul_map_C f 1

/-- `constTermZ` is continuous under `PowerSeries.WithPiTopology` when `LaurentPolynomial R` carries
the discrete topology. -/
theorem continuous_constTermZ (R : Type*) [Semiring R] [TopologicalSpace R]
    [TopologicalSpace (LaurentPolynomial R)] [DiscreteTopology (LaurentPolynomial R)] :
    Continuous (constTermZ : (LaurentPolynomial R)⟦X⟧ → R⟦X⟧) := by
  rw [continuous_iff_continuousAt]; intro F
  rw [ContinuousAt, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]; intro n
  simp_rw [coeff_constTermZ]
  have h1 := (continuous_of_discreteTopology
    (f := fun p : LaurentPolynomial R ↦ p.coeff 0)).continuousAt (x := F.coeff n)
  exact h1.comp
    ((PowerSeries.WithPiTopology.continuous_coeff (LaurentPolynomial R) n).continuousAt (x := F))

/-- `constTermZ` preserves `HasSum` under `PowerSeries.WithPiTopology`. -/
theorem hasSum_constTermZ {ι : Type*} (R : Type*) [Semiring R] [TopologicalSpace R]
    [TopologicalSpace (LaurentPolynomial R)] [DiscreteTopology (LaurentPolynomial R)]
    {f : ι → (LaurentPolynomial R)⟦X⟧} {g : (LaurentPolynomial R)⟦X⟧} (hf : HasSum f g) :
    HasSum (fun i ↦ constTermZ (f i)) (constTermZ g) :=
  hf.map (AddMonoidHom.mk ⟨constTermZ, constTermZ_zero⟩ constTermZ_add) (continuous_constTermZ R)

/-- `constTermZ` commutes with `tsum` on summable families. -/
theorem constTermZ_tsum {ι : Type*} (R : Type*) [Semiring R] [TopologicalSpace R] [T2Space R]
    [TopologicalSpace (LaurentPolynomial R)] [DiscreteTopology (LaurentPolynomial R)]
    {f : ι → (LaurentPolynomial R)⟦X⟧} (hf : Summable f) :
    constTermZ (∑' i, f i) = ∑' i, constTermZ (f i) :=
  (hasSum_constTermZ R hf.hasSum).tsum_eq.symm

/-! #### Shifted Laurent Jacobi triple product -/

private theorem dvd_qPochhammer_sub_one {A : Type*} [CommRing A] (a q : A) (d : ℕ) :
    a ∣ QAnalogue.qPochhammer a q d - 1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [QAnalogue.qPochhammer_succ_right,
      show QAnalogue.qPochhammer a q d * (1 - a * q ^ d) - 1 =
        (QAnalogue.qPochhammer a q d - 1) - a * (QAnalogue.qPochhammer a q d * q ^ d) by ring]
    exact dvd_sub ih (dvd_mul_right a _)

private theorem dvd_qPochhammer_self_sub_self {A : Type*} [CommRing A] (q : A) {M m : ℕ}
    (hMm : M ≤ m) : q ^ (M + 1) ∣ QAnalogue.qPochhammer q q m - QAnalogue.qPochhammer q q M := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hMm
  rw [QAnalogue.qPochhammer_add, ← mul_sub_one, ← pow_succ']
  exact dvd_mul_of_dvd_right (dvd_qPochhammer_sub_one (q ^ (M + 1)) q d) _

private theorem dvd_unit_mul_qPochhammer_mul_qBinom_sub_one {A : Type*} [CommRing A] (q : A)
    {M N j : ℕ} (hMN : M ≤ N) (hMj : M ≤ j) (hMj' : M ≤ 2 * N - j) (hj : j ≤ 2 * N) :
    q ^ (M + 1) ∣ (QAnalogue.qPochhammer q q j * QAnalogue.qPochhammer q q (2 * N - j)) *
      (QAnalogue.qPochhammer q q N * QAnalogue.qBinom q (2 * N) j - 1) := by
  have hmul : (QAnalogue.qPochhammer q q j * QAnalogue.qPochhammer q q (2 * N - j)) *
        (QAnalogue.qPochhammer q q N * QAnalogue.qBinom q (2 * N) j - 1) =
      QAnalogue.qPochhammer q q N * QAnalogue.qPochhammer q q (2 * N) -
        QAnalogue.qPochhammer q q j * QAnalogue.qPochhammer q q (2 * N - j) := by
    rw [mul_sub, mul_one]; congr 1
    rw [← QAnalogue.qBinom_mul_qPochhammer_mul_qPochhammer q hj]; ring
  rw [hmul]; set P := QAnalogue.qPochhammer q q M
  rw [show QAnalogue.qPochhammer q q N * QAnalogue.qPochhammer q q (2 * N) -
      QAnalogue.qPochhammer q q j * QAnalogue.qPochhammer q q (2 * N - j) =
      (QAnalogue.qPochhammer q q N - P) * QAnalogue.qPochhammer q q (2 * N) +
      P * (QAnalogue.qPochhammer q q (2 * N) - P) -
      (QAnalogue.qPochhammer q q j - P) * QAnalogue.qPochhammer q q (2 * N - j) -
      P * (QAnalogue.qPochhammer q q (2 * N - j) - P) by ring]
  exact dvd_sub (dvd_sub (dvd_add
    (dvd_mul_of_dvd_left (dvd_qPochhammer_self_sub_self q hMN) _)
    (dvd_mul_of_dvd_right (dvd_qPochhammer_self_sub_self q (by omega : M ≤ 2 * N)) _))
    (dvd_mul_of_dvd_left (dvd_qPochhammer_self_sub_self q hMj) _))
    (dvd_mul_of_dvd_right (dvd_qPochhammer_self_sub_self q hMj') _)

private theorem jacobi_triple_product_general {A : Type*} [CommRing A] [TopologicalSpace A]
    [T2Space A] {a b : A⟦X⟧} (hq0 : PowerSeries.constantCoeff (a * b) = 0)
    (hsum_dvd : ∀ (n : ℕ) (k : ℤ), k ∉ Finset.Icc (-(n + 1 : ℤ)) n →
      X ^ (n + 1) ∣ QAnalogue.jacobiTerm a b k) :
    (∏' k : ℕ, (1 - (a * b) ^ (k + 1))) *
      (∏' k : ℕ, (1 + a * (a * b) ^ k)) *
      (∏' k : ℕ, (1 + b * (a * b) ^ k)) =
    ∑' k : ℤ, QAnalogue.jacobiTerm a b k := by
  set q : A⟦X⟧ := a * b; have hXq : X ∣ q := PowerSeries.X_dvd_iff.mpr hq0
  ext n; rw [coeff_tsum_of_X_pow_dvd hsum_dvd n]; set N : ℕ := 2 * n + 2
  have hd_add : ∀ c : A⟦X⟧,
      X ^ (n + 1) ∣ (∏' k : ℕ, (1 + c * q ^ k)) - ∏ k ∈ Finset.range N, (1 + c * q ^ k) :=
    fun c ↦ X_pow_dvd_tprod_sub_finset (fun d i hdi ↦ by
      rw [add_sub_cancel_left]
      exact dvd_mul_of_dvd_right
        ((pow_dvd_pow X (by omega : d + 1 ≤ i)).trans (pow_dvd_pow_of_dvd hXq i)) c) (by omega)
  have hd0 : X ^ (n + 1) ∣
      (∏' k : ℕ, (1 - q ^ (k + 1))) - ∏ k ∈ Finset.range N, (1 - q ^ (k + 1)) :=
    X_pow_dvd_tprod_sub_finset (fun d i hdi ↦ by
      rw [sub_sub_cancel_left]
      exact dvd_neg.mpr ((pow_dvd_pow X (by omega : d + 1 ≤ i + 1)).trans
        (pow_dvd_pow_of_dvd hXq (i + 1)))) (by omega)
  set P0 := ∏' k : ℕ, (1 - q ^ (k + 1)); set P1 := ∏' k : ℕ, (1 + a * q ^ k)
  set P2 := ∏' k : ℕ, (1 + b * q ^ k); set Q0 := ∏ k ∈ Finset.range N, (1 - q ^ (k + 1))
  set Q1 := ∏ k ∈ Finset.range N, (1 + a * q ^ k); set Q2 := ∏ k ∈ Finset.range N, (1 + b * q ^ k)
  have hd_prod : X ^ (n + 1) ∣ P0 * P1 * P2 - Q0 * Q1 * Q2 := by
    rw [show P0 * P1 * P2 - Q0 * Q1 * Q2 =
      (P0 - Q0) * (P1 * P2) + Q0 * ((P1 - Q1) * P2 + Q1 * (P2 - Q2)) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hd0 _)
      (dvd_mul_of_dvd_right
        (dvd_add (dvd_mul_of_dvd_left (hd_add a) _) (dvd_mul_of_dvd_right (hd_add b) _)) _)
  rw [coeff_eq_of_X_pow_dvd_sub hd_prod]
  have hdvd : X ^ (n + 1) ∣ Q0 * Q1 * Q2 -
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N, QAnalogue.jacobiTerm a b k := by
    have hprod_eq : Q0 * Q1 * Q2 = ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        (QAnalogue.qPochhammer q q N * QAnalogue.qBinom q (2 * N) (N + k).toNat) *
          QAnalogue.jacobiTerm a b k := by
      dsimp only [Q0, Q1, Q2]
      rw [mul_assoc, ← Finset.prod_mul_distrib, ← QAnalogue.qPochhammer_self_eq_prod_range]
      simp only [q]; rw [QAnalogue.prod_one_add_mul_one_add_eq_sum_Icc, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hprod_eq, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun k _ ↦ ?_; rw [← sub_one_mul]
    by_cases hkn : k ∈ Finset.Icc (-(n + 1 : ℤ)) n
    · set j : ℕ := (N + k).toNat
      have hdvd_X := (pow_dvd_pow_of_dvd hXq (n + 1)).trans
        (dvd_unit_mul_qPochhammer_mul_qBinom_sub_one q (j := j) (by omega : n ≤ N)
          (by rw [Finset.mem_Icc] at hkn; omega) (by rw [Finset.mem_Icc] at hkn; omega)
          (by rw [Finset.mem_Icc] at hkn; omega))
      have hcc : ∀ m : ℕ, PowerSeries.constantCoeff (QAnalogue.qPochhammer q q m) = 1 := fun m ↦ by
        rw [QAnalogue.qPochhammer_def, map_prod]; exact Finset.prod_eq_one fun i _ ↦ by simp [hq0]
      obtain ⟨u, hu⟩ : IsUnit (QAnalogue.qPochhammer q q j *
          QAnalogue.qPochhammer q q (2 * N - j)) := by
        rw [PowerSeries.isUnit_iff_constantCoeff, map_mul, hcc, hcc, mul_one]; exact isUnit_one
      rw [← hu] at hdvd_X
      exact dvd_mul_of_dvd_left (by
        simpa only [← mul_assoc, Units.inv_mul, one_mul] using
          dvd_mul_of_dvd_right hdvd_X (u⁻¹ : (A⟦X⟧)ˣ).val) _
    · exact dvd_mul_of_dvd_right (hsum_dvd n k hkn) _
  rw [coeff_eq_of_X_pow_dvd_sub hdvd, map_sum, map_sum]
  exact (Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) fun k _ hk ↦
    PowerSeries.X_pow_dvd_iff.mp (hsum_dvd n k hk) n (Nat.lt_succ_self n)).symm

private theorem shift_exp_nonneg {t r : ℕ} (hrt : r ≤ t) (k : ℤ) :
    0 ≤ (t : ℤ) * (k * (k - 1) / 2) + (r : ℤ) * k := by
  cases k with
  | ofNat m =>
    simp only [Int.ofNat_eq_natCast]
    have h0 : 0 ≤ (m : ℤ) * ((m : ℤ) - 1) := by cases m with
      | zero => simp
      | succ m => push_cast; nlinarith
    have h1 : 0 ≤ (m : ℤ) * ((m : ℤ) - 1) / 2 := Int.ediv_nonneg h0 (by decide)
    nlinarith
  | negSucc m =>
    rw [negSucc_tri_ediv m, Int.negSucc_eq]
    have htri : ((m + 1 : ℕ) : ℤ) ≤ (((m + 1) * (m + 2) / 2 : ℕ) : ℤ) :=
      Int.ofNat_le.mpr ((Nat.le_div_iff_mul_le Nat.two_pos).mpr (by nlinarith))
    push_cast at htri ⊢; nlinarith

private theorem shift_exp_gt_of_notMem_Icc {t r n : ℕ} (hr : 0 < r) (hrt : r ≤ t) {k : ℤ}
    (hk : k ∉ Finset.Icc (-(n + 1 : ℤ)) n) :
    n < ((t : ℤ) * (k * (k - 1) / 2) + (r : ℤ) * k).toNat := by
  rw [Finset.mem_Icc] at hk
  have hnonneg := shift_exp_nonneg hrt k
  suffices h : (n : ℤ) < (t : ℤ) * (k * (k - 1) / 2) + (r : ℤ) * k by omega
  rcases lt_or_ge k (-(n + 1 : ℤ)) with hneg | hge
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, k = Int.negSucc m := ⟨(-k - 1).toNat, by rw [Int.negSucc_eq]; omega⟩
    have hm_ge : n + 1 ≤ m := by rw [hm, Int.negSucc_eq] at hneg; omega
    rw [hm, negSucc_tri_ediv m, Int.negSucc_eq]
    have htri : ((m + 1 + m : ℕ) : ℤ) ≤ (((m + 1) * (m + 2) / 2 : ℕ) : ℤ) :=
      Int.ofNat_le.mpr ((Nat.le_div_iff_mul_le Nat.two_pos).mpr (by nlinarith))
    push_cast at htri ⊢; nlinarith
  · have hpos : (n : ℤ) < k := by omega
    have h1 : 0 ≤ k * (k - 1) / 2 := Int.ediv_nonneg (by nlinarith) (by decide)
    nlinarith

private theorem jacobiTerm_laurent_shift {R : Type*} [CommRing R] {t r s : ℕ}
    (hrs : r + s = t) (k : ℤ) :
    QAnalogue.jacobiTerm
      (PowerSeries.C (LaurentPolynomial.T 1 : LaurentPolynomial R) * X ^ r)
      (PowerSeries.C (LaurentPolynomial.T (-1) : LaurentPolynomial R) * X ^ s) k =
    PowerSeries.C (LaurentPolynomial.T k) *
      X ^ ((t : ℤ) * (k * (k - 1) / 2) + (r : ℤ) * k).toNat := by
  have hrt : r ≤ t := by omega
  have hcomb : ∀ a b : ℕ,
      (PowerSeries.C (LaurentPolynomial.T 1 : LaurentPolynomial R) * X ^ r) ^ a *
        (PowerSeries.C (LaurentPolynomial.T (-1) : LaurentPolynomial R) * X ^ s) ^ b =
      PowerSeries.C (LaurentPolynomial.T ((a : ℤ) - (b : ℤ))) * X ^ (r * a + s * b) := fun a b ↦ by
    rw [mul_pow, mul_pow, ← map_pow, ← map_pow, laurent_T_pow, laurent_T_pow, ← pow_mul, ← pow_mul,
      show PowerSeries.C (LaurentPolynomial.T ((a : ℤ) * 1)) * X ^ (r * a) *
        (PowerSeries.C (LaurentPolynomial.T ((b : ℤ) * (-1))) * X ^ (s * b)) =
        PowerSeries.C (LaurentPolynomial.T ((a : ℤ) * 1) * LaurentPolynomial.T ((b : ℤ) * (-1))) *
        X ^ (r * a + s * b) by rw [map_mul, pow_add]; ring, ← LaurentPolynomial.T_add]
    congr 3; ring
  cases k with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, QAnalogue.jacobiTerm_natCast, hcomb]
    have htri := nat_tri_succ m
    have hdiv : (m : ℤ) * ((m : ℤ) - 1) / 2 = ((m * (m - 1) / 2 : ℕ) : ℤ) := by
      cases m with
      | zero => rfl
      | succ m =>
        rw [Nat.add_sub_cancel, show ((m + 1 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) - 1) =
          (((m + 1) * m : ℕ) : ℤ) by push_cast; ring]
        exact (Int.natCast_ediv _ 2).symm
    congr 1
    · congr 2; omega
    · congr 1; refine Nat.cast_injective (R := ℤ) ?_
      rw [Int.toNat_of_nonneg (shift_exp_nonneg hrt m), hdiv,
        show r * (m * (m + 1) / 2) + s * (m * (m - 1) / 2) = t * (m * (m - 1) / 2) + r * m by
          rw [htri, mul_add, add_right_comm, ← add_mul, hrs, add_comm]]
      push_cast; ring
  | negSucc m =>
    rw [QAnalogue.jacobiTerm_negSucc, hcomb]
    have htri : (m + 1) * (m + 2) / 2 = m * (m + 1) / 2 + (m + 1) := by
      simpa only [Nat.add_sub_cancel, mul_comm (m + 1) m] using nat_tri_succ (m + 1)
    congr 1
    · congr 2; simp only [Int.negSucc_eq]; omega
    · congr 1; refine Nat.cast_injective (R := ℤ) ?_
      rw [Int.toNat_of_nonneg (shift_exp_nonneg hrt _), negSucc_tri_ediv m, Int.negSucc_eq]
      have hstep : r * (m * (m + 1) / 2) + s * ((m + 1) * (m + 2) / 2) + r * (m + 1) =
          t * ((m + 1) * (m + 2) / 2) := by
        calc _ = r * (m * (m + 1) / 2 + (m + 1)) + s * ((m + 1) * (m + 2) / 2) := by ring
          _ = (r + s) * ((m + 1) * (m + 2) / 2) := by rw [← htri, ← add_mul]
          _ = t * ((m + 1) * (m + 2) / 2) := by rw [hrs]
      have hstep_z : ((r * (m * (m + 1) / 2) + s * ((m + 1) * (m + 2) / 2) : ℕ) : ℤ) +
          (r : ℤ) * ((m : ℤ) + 1) = (t : ℤ) * (((m + 1) * (m + 2) / 2 : ℕ) : ℤ) := by
        exact_mod_cast hstep
      linarith

private theorem jacobi_triple_product_laurent_shift {R : Type*} [CommRing R]
    [TopologicalSpace (LaurentPolynomial R)] [T2Space (LaurentPolynomial R)]
    {t r s : ℕ} (hr : 0 < r) (hrs : r + s = t) :
    (∏' k : ℕ, (1 - (X : (LaurentPolynomial R)⟦X⟧) ^ (t * (k + 1)))) *
      (∏' k : ℕ, (1 + PowerSeries.C (LaurentPolynomial.T 1) * X ^ (t * k + r))) *
      (∏' k : ℕ, (1 + PowerSeries.C (LaurentPolynomial.T (-1)) * X ^ (t * k + s))) =
    ∑' k : ℤ, PowerSeries.C (LaurentPolynomial.T k) *
      X ^ ((t : ℤ) * (k * (k - 1) / 2) + (r : ℤ) * k).toNat := by
  have ht : 0 < t := by omega
  have hrt : r ≤ t := by omega
  set a : (LaurentPolynomial R)⟦X⟧ := PowerSeries.C (LaurentPolynomial.T 1) * X ^ r
  set b : (LaurentPolynomial R)⟦X⟧ := PowerSeries.C (LaurentPolynomial.T (-1)) * X ^ s
  have hab : a * b = X ^ t := by
    dsimp only [a, b]
    rw [show PowerSeries.C (LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial R) * X ^ r *
        (PowerSeries.C (LaurentPolynomial.T (-1)) * X ^ s) =
        PowerSeries.C (LaurentPolynomial.T 1 * LaurentPolynomial.T (-1)) * X ^ (r + s) by
      rw [map_mul, pow_add]; ring, ← LaurentPolynomial.T_add]
    simp [hrs]
  have hj := jacobi_triple_product_general (a := a) (b := b)
    (by rw [hab]; simp [Nat.ne_of_gt ht]) fun n k hk ↦ by
      rw [jacobiTerm_laurent_shift hrs]
      exact dvd_mul_of_dvd_right (pow_dvd_pow X (shift_exp_gt_of_notMem_Icc hr hrt hk)) _
  rw [hab] at hj; dsimp only [a, b] at hj
  simpa only [← pow_mul, mul_assoc, ← pow_add, add_comm r, add_comm s,
    jacobiTerm_laurent_shift hrs] using hj

private theorem tprod_one_sub_X_pow_mul_succ_eq_expand {R : Type*} [CommRing R]
    [TopologicalSpace R] [T2Space R] {t : ℕ} (ht : 0 < t) :
    (∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (t * (k + 1)))) =
      PowerSeries.expand t (Nat.ne_of_gt ht) (PowerSeries.pentagonalSeries R) :=
  ((PowerSeries.hasProd_expand_comp
    (PowerSeries.WithPiTopology.hasProd_one_sub_X_pow R) t (Nat.ne_of_gt ht)).congr_fun
    fun _ ↦ by simp [← pow_mul]).tprod_eq

private theorem expand_partitionSeries_mul_tprod_one_sub {R : Type*} [CommRing R]
    [TopologicalSpace R] [T2Space R] {t : ℕ} (ht : 0 < t) :
    PowerSeries.expand t (Nat.ne_of_gt ht) (Nat.Partition.partitionSeries R) *
      (∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (t * (k + 1)))) = 1 := by
  rw [tprod_one_sub_X_pow_mul_succ_eq_expand ht, ← map_mul,
    Nat.Partition.partitionSeries_mul_pentagonalSeries R, map_one]

/-- **Jacobi's triple product identity** in `(LaurentPolynomial R)⟦X⟧`:
`(q; q)_∞ (-z q; q)_∞ (-1/z; q)_∞ = ∑_{k ∈ ℤ} z^k q^{k(k+1)/2}`. -/
theorem jacobi_triple_product_laurent (R : Type*) [CommRing R]
    [TopologicalSpace (LaurentPolynomial R)] [T2Space (LaurentPolynomial R)] :
    (∏' k : ℕ, (1 - (X : (LaurentPolynomial R)⟦X⟧) ^ (k + 1))) *
      (∏' k : ℕ, (1 + PowerSeries.C (LaurentPolynomial.T 1) * X ^ (k + 1))) *
      (∏' k : ℕ, (1 + PowerSeries.C (LaurentPolynomial.T (-1)) * X ^ k)) =
    ∑' k : ℤ, PowerSeries.C (LaurentPolynomial.T k) * X ^ (k * (k + 1) / 2).toNat := by
  have h := jacobi_triple_product_laurent_shift (R := R) (t := 1) (r := 1) (s := 0)
    Nat.one_pos rfl
  simpa only [one_mul, add_zero] using h.trans (tsum_congr fun k ↦ by
    congr 2; simp only [Nat.cast_one, one_mul]
    rw [show k * (k + 1) = k * (k - 1) + 2 * k by ring,
      Int.add_mul_ediv_left _ _ (by decide : (2 : ℤ) ≠ 0)])

/-- **Jacobi's triple product identity** in partition-series form:
`(-z q; q)_∞ (-1/z; q)_∞ = P(q) ∑_{k ∈ ℤ} z^k q^{k(k+1)/2}`. -/
theorem jacobi_triple_product_eq_partitionSeries_mul (R : Type*) [CommRing R]
    [TopologicalSpace (LaurentPolynomial R)] [T2Space (LaurentPolynomial R)] :
    (∏' k : ℕ, (1 + PowerSeries.C (LaurentPolynomial.T 1) * X ^ (k + 1))) *
      (∏' k : ℕ, (1 + PowerSeries.C (LaurentPolynomial.T (-1)) * X ^ k)) =
    PowerSeries.map LaurentPolynomial.C (Nat.Partition.partitionSeries R) *
      ∑' k : ℤ, PowerSeries.C (LaurentPolynomial.T k) * X ^ (k * (k + 1) / 2).toNat := by
  have hinv : PowerSeries.map LaurentPolynomial.C (Nat.Partition.partitionSeries R) *
      (∏' k : ℕ, (1 - (X : (LaurentPolynomial R)⟦X⟧) ^ (k + 1))) = 1 := by
    have h1 := expand_partitionSeries_mul_tprod_one_sub (R := LaurentPolynomial R) Nat.one_pos
    have hmap : PowerSeries.map LaurentPolynomial.C (Nat.Partition.partitionSeries R) =
        Nat.Partition.partitionSeries (LaurentPolynomial R) := by
      ext n; simp [Nat.Partition.coeff_partitionSeries]
    simpa only [one_mul, PowerSeries.expand_one, AlgHom.id_apply, hmap] using h1
  have hj := congrArg (PowerSeries.map LaurentPolynomial.C (Nat.Partition.partitionSeries R) * ·)
    (jacobi_triple_product_laurent R)
  simpa only [← mul_assoc, hinv, one_mul] using hj

/-- **Frobenius-partition constant-term identity**:
`∑_{n ≥ 0} p(n) q^n = [z^0] (-z q; q)_∞ (-1/z; q)_∞`. -/
theorem partitionSeries_eq_constTermZ (R : Type*) [CommRing R]
    [TopologicalSpace (LaurentPolynomial R)] [T2Space (LaurentPolynomial R)] :
    Nat.Partition.partitionSeries R =
      constTermZ
        ((∏' k : ℕ, (1 + PowerSeries.C (LaurentPolynomial.T 1) * X ^ (k + 1))) *
          (∏' k : ℕ, (1 + PowerSeries.C (LaurentPolynomial.T (-1)) * X ^ k))) := by
  rw [jacobi_triple_product_eq_partitionSeries_mul R, constTermZ_mul_map_C]
  suffices h1 : constTermZ
      (∑' k : ℤ, PowerSeries.C (LaurentPolynomial.T k : LaurentPolynomial R) *
        X ^ (k * (k + 1) / 2).toNat) = 1 by rw [h1, mul_one]
  have hdvd : ∀ (n : ℕ) (k : ℤ), k ∉ Finset.Icc (-(n + 1 : ℤ)) n →
      X ^ (n + 1) ∣ PowerSeries.C (LaurentPolynomial.T k : LaurentPolynomial R) *
        X ^ (k * (k + 1) / 2).toNat := fun n k hk ↦ by
    have hgt := shift_exp_gt_of_notMem_Icc (t := 1) (r := 1) Nat.one_pos le_rfl hk
    rw [Nat.cast_one, one_mul, one_mul, show k * (k - 1) / 2 + k = k * (k + 1) / 2 by
      rw [show k * (k + 1) = k * (k - 1) + 2 * k by ring,
        Int.add_mul_ediv_left _ _ (by decide : (2 : ℤ) ≠ 0)]] at hgt
    exact dvd_mul_of_dvd_right (pow_dvd_pow X hgt) _
  ext n
  rw [coeff_constTermZ, coeff_tsum_of_X_pow_dvd hdvd n, map_sum, laurent_coeff_sum,
    Finset.sum_eq_single (0 : ℤ)]
  · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, PowerSeries.coeff_one]
    simp only [zero_mul, Int.zero_ediv, Int.toNat_zero, LaurentPolynomial.T_zero, one_mul]
    split_ifs <;> simp
  · intro k _ hk0
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    split_ifs <;> simp [hk0]
  · intro h0; exfalso; exact h0 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)

/-! ### Section 3 generating functions for $t$-cores and the Littlewood decomposition -/

/-- The generating series `∑_{n ≥ 0} c_t(n) X^n ∈ R⟦X⟧` of $t$-core partitions. -/
noncomputable def coreSeries (R : Type*) [Semiring R] (t : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (Nat.Partition.numPCorePartitions t n : R)

/-- Definitional formula for `coreSeries`. -/
theorem coreSeries_def (R : Type*) [Semiring R] (t : ℕ) :
    coreSeries R t = PowerSeries.mk fun n ↦ (Nat.Partition.numPCorePartitions t n : R) := rfl

/-- Coefficient extraction for `coreSeries`. -/
@[simp, grind =]
theorem coeff_coreSeries (R : Type*) [Semiring R] (t n : ℕ) :
    (coreSeries R t).coeff n = (Nat.Partition.numPCorePartitions t n : R) :=
  PowerSeries.coeff_mk n _

/-- Identification of `coreSeries R t` with `PowerSeries.pCorePowerSeries R t` for `0 < t`. -/
theorem coreSeries_eq_pCorePowerSeries (R : Type*) [CommRing R] {t : ℕ} (ht : 0 < t) :
    coreSeries R t = PowerSeries.pCorePowerSeries R t :=
  PowerSeries.powerSeriesMk_numPCorePartitions_eq_pCorePowerSeries R ht

/-- **Littlewood generating-function identity**:
`∑_{n ≥ 0} p(n) q^n = (∑_{n ≥ 0} c_t(n) q^n) * P(q^t)^t`. -/
theorem partitionSeries_eq_coreSeries_mul_expand_pow (R : Type*) [CommRing R] {t : ℕ}
    (ht : 0 < t) :
    Nat.Partition.partitionSeries R =
      coreSeries R t *
        (PowerSeries.expand t (Nat.ne_of_gt ht) (Nat.Partition.partitionSeries R)) ^ t :=
  (PowerSeries.powerSeriesMk_numPCorePartitions_mul_expand_pow R ht).symm

/-- The nonnegative weight `t * ∑ j, w_j(w_j - 1)/2 + ∑ j, j * w_j` attached to an integer vector
`w : Fin t → ℤ`, equal to `|(coreOfCharge ht w hw)|` whenever `∑ j, w j = 0`. -/
def coreWeightOfVec {t : ℕ} (w : Fin t → ℤ) : ℕ :=
  ((t : ℤ) * (∑ j : Fin t, w j * (w j - 1) / 2) + ∑ j : Fin t, (j.val : ℤ) * w j).toNat

/-- Definitional formula for `coreWeightOfVec`. -/
theorem coreWeightOfVec_def {t : ℕ} (w : Fin t → ℤ) :
    coreWeightOfVec w =
      ((t : ℤ) * (∑ j : Fin t, w j * (w j - 1) / 2) + ∑ j : Fin t, (j.val : ℤ) * w j).toNat :=
  rfl

/-- For every zero-sum vector `w : Fin t → ℤ`, `coreWeightOfVec w` equals the size of the
associated $t$-core `coreOfCharge ht w hw`. -/
theorem coreWeightOfVec_eq_card_coreOfCharge {t : ℕ} (ht : 0 < t) (w : Fin t → ℤ)
    (hw : ∑ j : Fin t, w j = 0) :
    coreWeightOfVec w = (coreOfCharge ht w hw).card := by
  rw [coreWeightOfVec_def]
  have hcard := card_coreOfCharge_int ht w hw
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hcard; rw [← hcard, Int.toNat_natCast]

/-- Garvan–Kim–Stanton quadratic-form formula for `coreWeightOfVec`:
`2 * coreWeightOfVec w = t * ∑ j, (w j)^2 + 2 * ∑ j, j * w j`. -/
theorem two_mul_coreWeightOfVec_eq_sq {t : ℕ} (ht : 0 < t) (w : Fin t → ℤ)
    (hw : ∑ j : Fin t, w j = 0) :
    2 * (coreWeightOfVec w : ℤ) =
      (t : ℤ) * (∑ j : Fin t, (w j) ^ 2) + 2 * ∑ j : Fin t, (j.val : ℤ) * w j := by
  rw [coreWeightOfVec_eq_card_coreOfCharge ht w hw]; exact two_mul_card_coreOfCharge_sq_int ht w hw

/-- Shifted-index formula for `coreWeightOfVec`:
`2 * coreWeightOfVec w = t * ∑ j, w j * (w j - 1) + 2 * ∑ j, (j + 1) * w j`. -/
theorem two_mul_coreWeightOfVec_eq_shifted {t : ℕ} (ht : 0 < t) (w : Fin t → ℤ)
    (hw : ∑ j : Fin t, w j = 0) :
    2 * (coreWeightOfVec w : ℤ) =
      (t : ℤ) * (∑ j : Fin t, w j * (w j - 1)) +
        2 * ∑ j : Fin t, ((j.val : ℤ) + 1) * w j := by
  rw [coreWeightOfVec_eq_card_coreOfCharge ht w hw]
  exact two_mul_card_coreOfCharge_shifted_int ht w hw

private theorem coreWeightOfVec_eq_sum_shift_toNat {t : ℕ} (ht : 0 < t) (w : Fin t → ℤ)
    (hw : ∑ j : Fin t, w j = 0) :
    coreWeightOfVec w =
      ∑ j : Fin t, ((t : ℤ) * (w j * (w j - 1) / 2) + ((j.val : ℤ) + 1) * w j).toNat := by
  refine Nat.cast_injective (R := ℤ) ?_
  rw [coreWeightOfVec_eq_card_coreOfCharge ht w hw, card_coreOfCharge_int ht w hw, Nat.cast_sum]
  have hcast : ∀ j : Fin t,
      (((t : ℤ) * (w j * (w j - 1) / 2) + ((j.val : ℤ) + 1) * w j).toNat : ℤ) =
        (t : ℤ) * (w j * (w j - 1) / 2) + ((j.val : ℤ) + 1) * w j := fun j ↦
    Int.toNat_of_nonneg (by
      simpa only [Nat.cast_add, Nat.cast_one] using
        shift_exp_nonneg (t := t) (r := j.val + 1) j.isLt (w j))
  simp_rw [hcast, Finset.sum_add_distrib]
  have hshift : ∑ j : Fin t, ((j.val : ℤ) + 1) * w j = ∑ j : Fin t, (j.val : ℤ) * w j := by
    rw [show ∑ j : Fin t, ((j.val : ℤ) + 1) * w j =
        (∑ j : Fin t, (j.val : ℤ) * w j) + ∑ j : Fin t, w j by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring, hw, add_zero]
  rw [hshift]

/-- Coefficientwise convergence of the zero-sum lattice sum to `coreSeries R t`. -/
theorem hasSum_coreSeries_zeroSumVec (R : Type*) [Semiring R] [TopologicalSpace R]
    {t : ℕ} (ht : 0 < t) :
    HasSum
      (fun w : {w : Fin t → ℤ // ∑ j : Fin t, w j = 0} ↦ (X : R⟦X⟧) ^ coreWeightOfVec w.1)
      (coreSeries R t) := by
  classical
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro n; rw [coeff_coreSeries]
  let e1 : {w : {w : Fin t → ℤ // ∑ j : Fin t, w j = 0} // coreWeightOfVec w.1 = n} ≃
      {μ : {μ : YoungDiagram // μ.IsCore t} // μ.1.card = n} :=
    Equiv.subtypeEquiv (coreEquivZeroSumVec ht).symm fun w ↦ by
      rw [coreEquivZeroSumVec_symm_apply, ← coreWeightOfVec_eq_card_coreOfCharge ht w.1 w.2]
  let e := e1.trans (YoungDiagram.coreCardEquivPartition t n)
  let S : Set {w : Fin t → ℤ // ∑ j : Fin t, w j = 0} := {w | coreWeightOfVec w.1 = n}
  have hfin : S.Finite := Set.finite_coe_iff.mp (Finite.of_equiv _ e.symm)
  have hcard : hfin.toFinset.card = Nat.Partition.numPCorePartitions t n := by
    have hnc : Nat.card S = Nat.Partition.numPCorePartitions t n := by
      change Nat.card {w : {w : Fin t → ℤ // ∑ j : Fin t, w j = 0} // coreWeightOfVec w.1 = n} = _
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype,
        Nat.Partition.numPCorePartitions_def]
    rw [← Set.ncard_eq_toFinset_card S hfin, ← Nat.card_coe_set_eq, hnc]
  have hsum : (∑ w ∈ hfin.toFinset, ((X : R⟦X⟧) ^ coreWeightOfVec w.1).coeff n) =
      (Nat.Partition.numPCorePartitions t n : R) := by
    have h1 : ∀ w ∈ hfin.toFinset, ((X : R⟦X⟧) ^ coreWeightOfVec w.1).coeff n = 1 := fun w hw ↦ by
      rw [show coreWeightOfVec w.1 = n from hfin.mem_toFinset.mp hw, PowerSeries.coeff_X_pow_self]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
  rw [← hsum]
  refine hasSum_sum_of_ne_finset_zero fun w hw ↦ ?_
  have hne : coreWeightOfVec w.1 ≠ n := fun h ↦ hw (hfin.mem_toFinset.mpr h)
  rw [PowerSeries.coeff_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne]

/-- **Generating series of $t$-cores as a zero-sum lattice theta series**:
`∑_{n ≥ 0} c_t(n) q^n = ∑_{w ∈ ℤ^t, ∑ w_j = 0} q^{coreWeightOfVec w}`. -/
theorem coreSeries_eq_tsum_zeroSumVec (R : Type*) [Semiring R] [TopologicalSpace R] [T2Space R]
    {t : ℕ} (ht : 0 < t) :
    coreSeries R t =
      ∑' w : {w : Fin t → ℤ // ∑ j : Fin t, w j = 0}, (X : R⟦X⟧) ^ coreWeightOfVec w.1 :=
  (hasSum_coreSeries_zeroSumVec R ht).tsum_eq.symm

/-- **Constant-term residue-class factorization** for the partition generating series:
`∑_{n ≥ 0} p(n) q^n = [z^0] ∏_{j=1}^t (-z q^j; q^t)_∞ (-q^{t-j}/z; q^t)_∞`. -/
theorem partitionSeries_eq_constTermZ_prod (R : Type*) [CommRing R]
    [TopologicalSpace (LaurentPolynomial R)] [T2Space (LaurentPolynomial R)]
    {t : ℕ} (ht : 0 < t) :
    Nat.Partition.partitionSeries R =
      constTermZ (∏ j : Fin t,
        ((∏' k : ℕ, (1 + PowerSeries.C (LaurentPolynomial.T 1) * X ^ (t * k + (j.val + 1)))) *
          (∏' k : ℕ, (1 + PowerSeries.C (LaurentPolynomial.T (-1)) *
            X ^ (t * k + (t - 1 - j.val)))))) := by
  rw [partitionSeries_eq_constTermZ R]; congr 1
  have h1 := tprod_split_mod (R := LaurentPolynomial R) ht
    (f := fun k ↦ 1 + PowerSeries.C (LaurentPolynomial.T 1) * X ^ (k + 1)) fun n i hni ↦ by
      rw [add_sub_cancel_left]; exact dvd_mul_of_dvd_right (pow_dvd_pow X (by omega)) _
  have h2 := tprod_split_mod (R := LaurentPolynomial R) ht
    (f := fun k ↦ 1 + PowerSeries.C (LaurentPolynomial.T (-1)) * X ^ k) fun n i hni ↦ by
      rw [add_sub_cancel_left]; exact dvd_mul_of_dvd_right (pow_dvd_pow X (by omega)) _
  rw [h1, h2]
  have h2' : (∏ r : Fin t, ∏' k : ℕ,
        (1 + PowerSeries.C (LaurentPolynomial.T (-1) : LaurentPolynomial R) * X ^ (t * k + r.1))) =
      ∏ j : Fin t, ∏' k : ℕ,
        (1 + PowerSeries.C (LaurentPolynomial.T (-1) : LaurentPolynomial R) *
          X ^ (t * k + (t - 1 - j.1))) :=
    Fintype.prod_equiv Fin.revPerm _ _ fun j ↦ tprod_congr fun k ↦ by
      simp only [Fin.revPerm_apply, Fin.val_rev]; congr 3; omega
  rw [h2', ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  exact congrArg (· * _) (tprod_congr fun k ↦ by rw [add_assoc])

/-- **Product-of-sums JTP evaluation** in `(LaurentPolynomial R)⟦X⟧`:
`∏_{j=1}^t (-z q^j; q^t)_∞ (-q^{t-j}/z; q^t)_∞ =
  P(q^t)^t ∏_{j=1}^t ∑_{k ∈ ℤ} z^k q^{j k + t k(k-1)/2}`. -/
theorem prod_laurent_eq_expand_partitionSeries_pow_mul_prod_tsum (R : Type*) [CommRing R]
    [TopologicalSpace (LaurentPolynomial R)] [T2Space (LaurentPolynomial R)]
    {t : ℕ} (ht : 0 < t) :
    (∏ j : Fin t,
      ((∏' k : ℕ, (1 + PowerSeries.C (LaurentPolynomial.T 1) * X ^ (t * k + (j.val + 1)))) *
        (∏' k : ℕ, (1 + PowerSeries.C (LaurentPolynomial.T (-1)) *
          X ^ (t * k + (t - 1 - j.val)))))) =
    PowerSeries.map LaurentPolynomial.C
      ((PowerSeries.expand t (Nat.ne_of_gt ht) (Nat.Partition.partitionSeries R)) ^ t) *
      ∏ j : Fin t, ∑' k : ℤ,
        PowerSeries.C (LaurentPolynomial.T k) *
          X ^ ((t : ℤ) * (k * (k - 1) / 2) + ((j.val : ℤ) + 1) * k).toNat := by
  have hmap_exp : PowerSeries.map LaurentPolynomial.C
      (PowerSeries.expand t (Nat.ne_of_gt ht) (Nat.Partition.partitionSeries R)) =
      PowerSeries.expand t (Nat.ne_of_gt ht)
        (Nat.Partition.partitionSeries (LaurentPolynomial R)) := by
    ext n; rw [PowerSeries.coeff_map, PowerSeries.coeff_expand, PowerSeries.coeff_expand]
    split_ifs <;> simp [Nat.Partition.coeff_partitionSeries]
  have hfactor : ∀ j : Fin t,
      ((∏' k : ℕ, (1 + PowerSeries.C (LaurentPolynomial.T 1 : LaurentPolynomial R) *
          X ^ (t * k + (j.val + 1)))) *
        (∏' k : ℕ, (1 + PowerSeries.C (LaurentPolynomial.T (-1) : LaurentPolynomial R) *
          X ^ (t * k + (t - 1 - j.val))))) =
      PowerSeries.map LaurentPolynomial.C
        (PowerSeries.expand t (Nat.ne_of_gt ht) (Nat.Partition.partitionSeries R)) *
        ∑' k : ℤ, PowerSeries.C (LaurentPolynomial.T k) *
          X ^ ((t : ℤ) * (k * (k - 1) / 2) + ((j.val : ℤ) + 1) * k).toNat := fun j ↦ by
    have hj := jacobi_triple_product_laurent_shift (R := R) (t := t)
      (r := j.val + 1) (s := t - 1 - j.val) (Nat.succ_pos _) (by omega)
    have hinv := expand_partitionSeries_mul_tprod_one_sub (R := LaurentPolynomial R) ht
    rw [← hmap_exp] at hinv
    have hmul := congrArg (PowerSeries.map LaurentPolynomial.C
      (PowerSeries.expand t (Nat.ne_of_gt ht) (Nat.Partition.partitionSeries R)) * ·) hj
    simpa only [← mul_assoc, hinv, one_mul, Nat.cast_add, Nat.cast_one] using hmul
  simp_rw [hfactor, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    map_pow]

/-- Taking `[z^0]` of the `t`-fold product of Laurent theta sums extracts the zero-sum lattice
theta series `∑_{w ∈ ℤ^t, ∑ w_j = 0} q^{coreWeightOfVec w}`. -/
theorem constTermZ_prod_tsum_eq_tsum_zeroSumVec (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R]
    [TopologicalSpace (LaurentPolynomial R)] [T2Space (LaurentPolynomial R)]
    {t : ℕ} (ht : 0 < t) :
    constTermZ (∏ j : Fin t, ∑' k : ℤ,
      PowerSeries.C (LaurentPolynomial.T k : LaurentPolynomial R) *
        X ^ ((t : ℤ) * (k * (k - 1) / 2) + ((j.val : ℤ) + 1) * k).toNat) =
    ∑' w : {w : Fin t → ℤ // ∑ j : Fin t, w j = 0}, (X : R⟦X⟧) ^ coreWeightOfVec w.1 := by
  let g : Fin t → ℤ → (LaurentPolynomial R)⟦X⟧ := fun j k ↦
    PowerSeries.C (LaurentPolynomial.T k) *
      X ^ ((t : ℤ) * (k * (k - 1) / 2) + ((j.val : ℤ) + 1) * k).toNat
  let B : ℕ → Finset ℤ := fun n ↦ Finset.Icc (-(n + 1 : ℤ)) n
  have hg : ∀ j n k, k ∉ B n → X ^ (n + 1) ∣ g j k := fun j n k hk ↦ by
    have hgt := shift_exp_gt_of_notMem_Icc (t := t) (r := j.val + 1) (Nat.succ_pos _) j.isLt hk
    rw [Nat.cast_add, Nat.cast_one] at hgt; exact dvd_mul_of_dvd_right (pow_dvd_pow X hgt) _
  have hpi_dvd : ∀ n (w : Fin t → ℤ), w ∉ Fintype.piFinset (fun _ : Fin t ↦ B n) →
      X ^ (n + 1) ∣ ∏ j : Fin t, g j (w j) := fun n w hw ↦ by
    rw [Fintype.mem_piFinset] at hw; push Not at hw; obtain ⟨j, hj⟩ := hw
    exact dvd_trans (hg j n (w j) hj) (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
  have hpi_prod : ∀ w : Fin t → ℤ, (∏ j : Fin t, g j (w j)) =
      PowerSeries.C (LaurentPolynomial.T (∑ j : Fin t, w j)) *
        X ^ (∑ j : Fin t, ((t : ℤ) * (w j * (w j - 1) / 2) + ((j.val : ℤ) + 1) * w j).toNat) :=
    fun w ↦ by
      simp only [g, Finset.prod_mul_distrib, ← map_prod, ← Finset.prod_pow_eq_pow_sum]
      congr 2; clear g B hg hpi_dvd
      have hT : ∀ s : Finset (Fin t),
          (∏ j ∈ s, (LaurentPolynomial.T (w j) : LaurentPolynomial R)) =
            LaurentPolynomial.T (∑ j ∈ s, w j) := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, ← LaurentPolynomial.T_add]
      exact hT Finset.univ
  let emb : ∀ n, {v : Fin t → ℤ // v ∈ (Fintype.piFinset (fun _ : Fin t ↦ B n)).filter
      (fun v : Fin t → ℤ ↦ ∑ j, v j = 0)} ↪ {w : Fin t → ℤ // ∑ j : Fin t, w j = 0} := fun _ ↦
    ⟨fun v ↦ ⟨v.1, (Finset.mem_filter.mp v.2).2⟩,
      fun _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)⟩
  have hzero_dvd : ∀ n (w : {w : Fin t → ℤ // ∑ j : Fin t, w j = 0}),
      w ∉ ((Fintype.piFinset (fun _ : Fin t ↦ B n)).filter
        (fun v : Fin t → ℤ ↦ ∑ j, v j = 0)).attach.map (emb n) →
      X ^ (n + 1) ∣ (X : R⟦X⟧) ^ coreWeightOfVec w.1 := fun n w hw ↦ by
    have hnot : w.1 ∉ Fintype.piFinset (fun _ : Fin t ↦ B n) := fun hmem ↦
      hw (Finset.mem_map.mpr
        ⟨⟨w.1, Finset.mem_filter.mpr ⟨hmem, w.2⟩⟩, Finset.mem_attach _ _, rfl⟩)
    rw [Fintype.mem_piFinset] at hnot; push Not at hnot; obtain ⟨j, hj⟩ := hnot
    have hgt := shift_exp_gt_of_notMem_Icc (t := t) (r := j.val + 1) (Nat.succ_pos _) j.isLt hj
    rw [Nat.cast_add, Nat.cast_one] at hgt
    rw [coreWeightOfVec_eq_sum_shift_toNat ht w.1 w.2]
    exact pow_dvd_pow X (le_trans hgt (Finset.single_le_sum (f := fun i : Fin t ↦
      ((t : ℤ) * (w.1 i * (w.1 i - 1) / 2) + ((i.val : ℤ) + 1) * w.1 i).toNat)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)))
  change constTermZ (∏ j : Fin t, ∑' k : ℤ, g j k) = _
  rw [prod_tsum_eq_tsum_pi (fun _ _ h ↦ Finset.Icc_subset_Icc (by omega) (by omega)) hg]
  ext n
  rw [coeff_constTermZ, coeff_tsum_of_X_pow_dvd hpi_dvd n, coeff_tsum_of_X_pow_dvd hzero_dvd n,
    map_sum, laurent_coeff_sum, map_sum, Finset.sum_map]
  simp_rw [hpi_prod, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  have hterm0 : ∀ w : Fin t → ℤ,
      ((LaurentPolynomial.T (∑ j : Fin t, w j) : LaurentPolynomial R) *
        if n = ∑ j : Fin t, ((t : ℤ) * (w j * (w j - 1) / 2) + ((j.val : ℤ) + 1) * w j).toNat
        then 1 else 0).coeff 0 =
      if ∑ j : Fin t, w j = 0 then
        if n = ∑ j : Fin t, ((t : ℤ) * (w j * (w j - 1) / 2) + ((j.val : ℤ) + 1) * w j).toNat
        then 1 else 0
      else 0 := fun w ↦ by
    split_ifs with h1 h2
    · simp [h2]
    · simp [h2]
    · simp
    · simp
  simp_rw [hterm0]; rw [← Finset.sum_filter]; symm
  exact (Finset.sum_attach _ (fun w ↦ if n = coreWeightOfVec w then (1 : R) else 0)).trans
    (Finset.sum_congr rfl fun w hw ↦ by
      rw [coreWeightOfVec_eq_sum_shift_toNat ht w (Finset.mem_filter.mp hw).2])

/-- **Combined Littlewood–Jacobi generating-function identity**:
`∑_{n ≥ 0} p(n) q^n = P(q^t)^t * ∑_{w ∈ ℤ^t, ∑ w_j = 0} q^{coreWeightOfVec w}`. -/
theorem partitionSeries_eq_expand_pow_mul_tsum_zeroSumVec (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] {t : ℕ} (ht : 0 < t) :
    Nat.Partition.partitionSeries R =
      (PowerSeries.expand t (Nat.ne_of_gt ht) (Nat.Partition.partitionSeries R)) ^ t *
        ∑' w : {w : Fin t → ℤ // ∑ j : Fin t, w j = 0}, (X : R⟦X⟧) ^ coreWeightOfVec w.1 := by
  rw [← coreSeries_eq_tsum_zeroSumVec R ht, mul_comm]
  exact partitionSeries_eq_coreSeries_mul_expand_pow R ht

/-! ### Section 4 generating functions for self-conjugate and doubled distinct partitions -/

private theorem pair_exp_ge_natAbs {t r : ℕ} (hr : 0 < r) (hrt : r < 2 * t) (k : ℤ) :
    (k.natAbs : ℤ) ≤ (r : ℤ) * k + (t : ℤ) * k * (k - 1) := by
  have hrt_z : (r : ℤ) < 2 * (t : ℤ) := by omega
  cases k with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, Int.natAbs_natCast]
    have h1 : 0 ≤ (n : ℤ) * ((n : ℤ) - 1) := by cases n with
      | zero => simp
      | succ n => push_cast; nlinarith
    nlinarith
  | negSucc n =>
    have hnat : ((Int.negSucc n).natAbs : ℤ) = (n : ℤ) + 1 := by
      rw [Int.natAbs_negSucc]; push_cast; ring
    have hge1 : (1 : ℤ) ≤ (t : ℤ) * ((n : ℤ) + 2) - (r : ℤ) := by nlinarith
    have hfac : (r : ℤ) * -((n : ℤ) + 1) + (t : ℤ) * -((n : ℤ) + 1) * (-((n : ℤ) + 1) - 1) =
        ((n : ℤ) + 1) * ((t : ℤ) * ((n : ℤ) + 2) - (r : ℤ)) := by ring
    rw [hnat, Int.negSucc_eq, hfac]; nlinarith

private theorem jacobiTerm_X_pair {R : Type*} [CommRing R] {t r : ℕ}
    (hr : 0 < r) (hrt : r < 2 * t) (k : ℤ) :
    QAnalogue.jacobiTerm ((X : R⟦X⟧) ^ r) ((X : R⟦X⟧) ^ (2 * t - r)) k =
      (X : R⟦X⟧) ^ ((r : ℤ) * k + (t : ℤ) * k * (k - 1)).toNat := by
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, QAnalogue.jacobiTerm_natCast, ← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    have heven : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
      cases n with
      | zero => rfl
      | succ n => simpa only [Nat.add_sub_cancel, mul_comm (n + 1) n] using two_mul_nat_tri n
    have hmul : r * (n * (n + 1) / 2) + (2 * t - r) * (n * (n - 1) / 2) =
        r * n + t * (n * (n - 1)) := by
      rw [nat_tri_succ n, mul_add, add_right_comm, ← add_mul, Nat.add_sub_cancel' (le_of_lt hrt),
        mul_assoc 2 t, mul_left_comm 2 t, heven, add_comm]
    rw [hmul]; refine Nat.cast_injective (R := ℤ) ?_
    rw [Int.toNat_of_nonneg (le_trans (Int.natCast_nonneg _) (pair_exp_ge_natAbs hr hrt n))]
    cases n with
    | zero => simp
    | succ n => simp only [Nat.add_sub_cancel]; push_cast; ring
  | negSucc n =>
    rw [QAnalogue.jacobiTerm_negSucc, ← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    have htri : (n + 1) * (n + 2) / 2 = n * (n + 1) / 2 + (n + 1) := by
      simpa only [Nat.add_sub_cancel, mul_comm (n + 1) n] using nat_tri_succ (n + 1)
    have hmul : r * (n * (n + 1) / 2) + (2 * t - r) * ((n + 1) * (n + 2) / 2) =
        t * ((n + 1) * (n + 2)) - r * (n + 1) := by
      have h2t : 2 * t * ((n + 1) * (n + 2) / 2) = t * ((n + 1) * (n + 2)) := by
        rw [mul_assoc 2 t, mul_left_comm 2 t, two_mul_nat_tri (n + 1)]
      have hstep : r * (n * (n + 1) / 2) + (2 * t - r) * ((n + 1) * (n + 2) / 2) + r * (n + 1) =
          t * ((n + 1) * (n + 2)) := by
        calc _ = r * (n * (n + 1) / 2 + (n + 1)) + (2 * t - r) * ((n + 1) * (n + 2) / 2) := by ring
          _ = (r + (2 * t - r)) * ((n + 1) * (n + 2) / 2) := by rw [← htri, ← add_mul]
          _ = t * ((n + 1) * (n + 2)) := by rw [Nat.add_sub_cancel' (le_of_lt hrt), h2t]
      omega
    rw [hmul]; refine Nat.cast_injective (R := ℤ) ?_
    rw [Int.toNat_of_nonneg (le_trans (Int.natCast_nonneg _) (pair_exp_ge_natAbs hr hrt _)),
      Int.negSucc_eq]
    have hle : r * (n + 1) ≤ t * ((n + 1) * (n + 2)) := by
      calc r * (n + 1) ≤ (2 * t) * (n + 1) := Nat.mul_le_mul_right _ (le_of_lt hrt)
        _ = t * (2 * (n + 1)) := by ring
        _ ≤ t * ((n + 1) * (n + 2)) := Nat.mul_le_mul_left _ (by nlinarith)
    rw [Nat.cast_sub hle]; push_cast; ring

private theorem tprod_pair_eq_expand_partitionSeries_mul_tsum {R : Type*} [CommRing R]
    [TopologicalSpace R] [T2Space R] {t r : ℕ} (ht : 0 < t) (hr : 0 < r) (hrt : r < 2 * t) :
    (∏' k : ℕ, (1 + (X : R⟦X⟧) ^ (2 * t * k + r))) *
      (∏' k : ℕ, (1 + (X : R⟦X⟧) ^ (2 * t * k + (2 * t - r)))) =
    PowerSeries.expand (2 * t) (Nat.ne_of_gt (Nat.mul_pos Nat.two_pos ht))
        (Nat.Partition.partitionSeries R) *
      ∑' k : ℤ, (X : R⟦X⟧) ^ ((r : ℤ) * k + (t : ℤ) * k * (k - 1)).toNat := by
  have h2t : 0 < 2 * t := Nat.mul_pos Nat.two_pos ht
  have hj := PowerSeries.jacobi_triple_product (R := R)
    (a := (X : R⟦X⟧) ^ r) (b := (X : R⟦X⟧) ^ (2 * t - r))
    (by simp [Nat.ne_of_gt hr]) (by simp [Nat.sub_ne_zero_of_lt hrt])
  have hab : (X : R⟦X⟧) ^ r * X ^ (2 * t - r) = X ^ (2 * t) := by
    rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hrt)]
  rw [hab] at hj
  have h1 : (fun k : ℕ ↦ (1 - ((X : R⟦X⟧) ^ (2 * t)) ^ (k + 1))) =
      fun k ↦ 1 - X ^ (2 * t * (k + 1)) := funext fun _ ↦ by rw [← pow_mul]
  have h2 : (fun k : ℕ ↦ (1 + (X : R⟦X⟧) ^ r * ((X : R⟦X⟧) ^ (2 * t)) ^ k)) =
      fun k ↦ 1 + X ^ (2 * t * k + r) := funext fun _ ↦ by
    rw [← pow_mul, ← pow_add, add_comm r]
  have h3 : (fun k : ℕ ↦ (1 + (X : R⟦X⟧) ^ (2 * t - r) * ((X : R⟦X⟧) ^ (2 * t)) ^ k)) =
      fun k ↦ 1 + X ^ (2 * t * k + (2 * t - r)) := funext fun _ ↦ by
    rw [← pow_mul, ← pow_add, add_comm (2 * t - r)]
  rw [h1, h2, h3] at hj; simp_rw [jacobiTerm_X_pair hr hrt] at hj
  have hinv := expand_partitionSeries_mul_tprod_one_sub (R := R) h2t
  have hmul := congrArg
    (PowerSeries.expand (2 * t) (Nat.ne_of_gt h2t) (Nat.Partition.partitionSeries R) * ·) hj
  simpa only [← mul_assoc, hinv, one_mul] using hmul

private theorem prod_tprod_pair_eq_expand_pow_mul_tsum {R : Type*} [CommRing R]
    [TopologicalSpace R] [T2Space R] {m t : ℕ} (r : Fin m → ℕ)
    (hr : ∀ j : Fin m, 0 < r j) (hrt : ∀ j : Fin m, r j < 2 * t) (ht : 0 < t) :
    (∏ j : Fin m,
      ((∏' k : ℕ, (1 + (X : R⟦X⟧) ^ (2 * t * k + r j))) *
        (∏' k : ℕ, (1 + (X : R⟦X⟧) ^ (2 * t * k + (2 * t - r j)))))) =
    (PowerSeries.expand (2 * t) (Nat.ne_of_gt (Nat.mul_pos Nat.two_pos ht))
        (Nat.Partition.partitionSeries R)) ^ m *
      ∑' v : Fin m → ℤ,
        (X : R⟦X⟧) ^ (∑ j : Fin m, ((r j : ℤ) * v j + (t : ℤ) * v j * (v j - 1))).toNat := by
  rw [Finset.prod_congr rfl fun j _ ↦
      tprod_pair_eq_expand_partitionSeries_mul_tsum (R := R) ht (hr j) (hrt j),
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [prod_tsum_eq_tsum_pi (R := R)
    (g := fun (j : Fin m) (k : ℤ) ↦ (X : R⟦X⟧) ^ ((r j : ℤ) * k + (t : ℤ) * k * (k - 1)).toNat)
    (B := fun n ↦ Finset.Icc (-(n : ℤ)) n)
    (fun _ _ _ ↦ Finset.Icc_subset_Icc (by omega) (by omega))
    (fun j n k hk ↦ by
      rw [Finset.mem_Icc] at hk
      have := pair_exp_ge_natAbs (hr j) (hrt j) k; exact pow_dvd_pow X (by omega))]
  refine tsum_congr fun v ↦ ?_
  rw [Finset.prod_pow_eq_pow_sum]; congr 1
  refine Nat.cast_injective (R := ℤ) ?_
  have hnonneg : ∀ j : Fin m, 0 ≤ (r j : ℤ) * v j + (t : ℤ) * v j * (v j - 1) := fun j ↦
    le_trans (Int.natCast_nonneg _) (pair_exp_ge_natAbs (hr j) (hrt j) (v j))
  rw [Nat.cast_sum, Int.toNat_of_nonneg (Finset.sum_nonneg fun j _ ↦ hnonneg j)]
  exact Finset.sum_congr rfl fun j _ ↦ Int.toNat_of_nonneg (hnonneg j)

/-! #### Section 4.1: Self-conjugate partitions (`oddDistinctsSeries`) -/

/-- **Residue-class product factorization for `sc(n)` (even `t = 2 * m`)**:
`∑_{n ≥ 0} sc(n) q^n = ∏_{j=1}^m (-q^{2j-1}; q^{4m})_∞ (-q^{4m-2j+1}; q^{4m})_∞`. -/
theorem oddDistinctsSeries_eq_prod_even (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] {m : ℕ} (hm : 0 < m) :
    Nat.Partition.oddDistinctsSeries R =
      ∏ j : Fin m,
        ((∏' k : ℕ, (1 + (X : R⟦X⟧) ^ (2 * (2 * m) * k + (2 * j.val + 1)))) *
          (∏' k : ℕ, (1 + (X : R⟦X⟧) ^ (2 * (2 * m) * k + (2 * (2 * m) - (2 * j.val + 1)))))) := by
  rw [Nat.Partition.oddDistinctsSeries_eq_tprod R,
    tprod_split_mod (R := R) (M := 2 * m) (by omega)
      (f := fun n ↦ 1 + (X : R⟦X⟧) ^ (2 * n + 1)) fun n i hni ↦ by
        rw [add_sub_cancel_left]; exact pow_dvd_pow X (by omega),
    fin_prod_pair_even m]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  congr 1
  · exact tprod_congr fun k ↦ by congr 2; ring
  · exact tprod_congr fun k ↦ by
      congr 2; dsimp only
      have : 2 * (2 * m - 1 - j.1) + 1 = 2 * (2 * m) - (2 * j.1 + 1) := by omega
      linarith

/-- **Jacobi triple product evaluation for `sc(n)` (even `t = 2 * m`)**:
`∑_{n ≥ 0} sc(n) q^n = P(q^{4m})^m ∑_{v ∈ ℤ^m} q^{∑_j ((2j+1) v_j + 2m v_j(v_j - 1))}`. -/
theorem oddDistinctsSeries_eq_expand_partitionSeries_even (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] {m : ℕ} (hm : 0 < m) :
    Nat.Partition.oddDistinctsSeries R =
      (PowerSeries.expand (4 * m) (by omega) (Nat.Partition.partitionSeries R)) ^ m *
        ∑' v : Fin m → ℤ,
          (X : R⟦X⟧) ^ (∑ j : Fin m,
            ((2 * (j.val : ℤ) + 1) * v j + (2 * m : ℤ) * v j * (v j - 1))).toNat := by
  rw [oddDistinctsSeries_eq_prod_even R hm]
  have h := prod_tprod_pair_eq_expand_pow_mul_tsum (R := R) (m := m) (t := 2 * m)
    (r := fun j ↦ 2 * j.val + 1) (fun _ ↦ by omega) (fun j ↦ by omega) (by omega)
  have h4m : (2 * (2 * m) : ℕ) = 4 * m := by ring
  simpa only [h4m, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using h

/-- **Pentagonal-series form for `sc(n)` (even `t = 2 * m`)**:
`(∑_{n ≥ 0} sc(n) q^n) * (q^{4m}; q^{4m})_∞^m =
  ∑_{v ∈ ℤ^m} q^{∑_j ((2j+1) v_j + 2m v_j(v_j - 1))}`. -/
theorem oddDistinctsSeries_mul_expand_pentagonalSeries_even (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] {m : ℕ} (hm : 0 < m) :
    Nat.Partition.oddDistinctsSeries R *
        (PowerSeries.expand (4 * m) (by omega) (PowerSeries.pentagonalSeries R)) ^ m =
      ∑' v : Fin m → ℤ,
        (X : R⟦X⟧) ^ (∑ j : Fin m,
          ((2 * (j.val : ℤ) + 1) * v j + (2 * m : ℤ) * v j * (v j - 1))).toNat := by
  rw [oddDistinctsSeries_eq_expand_partitionSeries_even R hm]
  set E1 := PowerSeries.expand (4 * m) (by omega) (Nat.Partition.partitionSeries R)
  set E2 := PowerSeries.expand (4 * m) (by omega) (PowerSeries.pentagonalSeries R)
  set S : R⟦X⟧ := ∑' v : Fin m → ℤ,
    (X : R⟦X⟧) ^ (∑ j : Fin m,
      ((2 * (j.val : ℤ) + 1) * v j + (2 * m : ℤ) * v j * (v j - 1))).toNat
  have hinv : E1 * E2 = 1 := by
    dsimp only [E1, E2]
    rw [← map_mul, Nat.Partition.partitionSeries_mul_pentagonalSeries R, map_one]
  calc E1 ^ m * S * E2 ^ m = (E1 * E2) ^ m * S := by rw [mul_pow]; ring
    _ = S := by rw [hinv, one_pow, one_mul]

/-- **Residue-class product factorization for `sc(n)` (odd `t = 2 * m + 1`)**:
`∑_{n ≥ 0} sc(n) q^n =
  (-q^t; q^{2t})_∞ ∏_{j=1}^m (-q^{2j-1}; q^{2t})_∞ (-q^{2t-2j+1}; q^{2t})_∞`. -/
theorem oddDistinctsSeries_eq_prod_odd (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] (m : ℕ) :
    Nat.Partition.oddDistinctsSeries R =
      (∏' k : ℕ, (1 + (X : R⟦X⟧) ^ (2 * (2 * m + 1) * k + (2 * m + 1)))) *
        ∏ j : Fin m,
          ((∏' k : ℕ, (1 + (X : R⟦X⟧) ^ (2 * (2 * m + 1) * k + (2 * j.val + 1)))) *
            (∏' k : ℕ, (1 + (X : R⟦X⟧) ^ (2 * (2 * m + 1) * k +
              (2 * (2 * m + 1) - (2 * j.val + 1)))))) := by
  rw [Nat.Partition.oddDistinctsSeries_eq_tprod R,
    tprod_split_mod (R := R) (M := 2 * m + 1) (Nat.succ_pos _)
      (f := fun n ↦ 1 + (X : R⟦X⟧) ^ (2 * n + 1)) fun n i hni ↦ by
        rw [add_sub_cancel_left]; exact pow_dvd_pow X (by omega),
    fin_prod_pair_odd_mid m]
  congr 1
  · exact tprod_congr fun k ↦ by congr 2; ring
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    congr 1
    · exact tprod_congr fun k ↦ by congr 2; ring
    · exact tprod_congr fun k ↦ by
        congr 2; dsimp only
        have : 2 * (2 * m - j.1) + 1 = 2 * (2 * m + 1) - (2 * j.1 + 1) := by omega
        linarith

/-- **Jacobi triple product evaluation for `sc(n)` (odd `t = 2 * m + 1`)**:
`∑_{n ≥ 0} sc(n) q^n =
  (-q^t; q^{2t})_∞ P(q^{2t})^m ∑_{v ∈ ℤ^m} q^{∑_j ((2j+1) v_j + t v_j(v_j - 1))}`. -/
theorem oddDistinctsSeries_eq_expand_partitionSeries_odd (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] (m : ℕ) :
    Nat.Partition.oddDistinctsSeries R =
      (∏' k : ℕ, (1 + (X : R⟦X⟧) ^ (2 * (2 * m + 1) * k + (2 * m + 1)))) *
        (PowerSeries.expand (2 * (2 * m + 1)) (by omega) (Nat.Partition.partitionSeries R)) ^ m *
        ∑' v : Fin m → ℤ,
          (X : R⟦X⟧) ^ (∑ j : Fin m,
            ((2 * (j.val : ℤ) + 1) * v j + ((2 * m + 1 : ℕ) : ℤ) * v j * (v j - 1))).toNat := by
  rw [oddDistinctsSeries_eq_prod_odd R m, mul_assoc]
  congr 1
  have h := prod_tprod_pair_eq_expand_pow_mul_tsum (R := R) (m := m) (t := 2 * m + 1)
    (r := fun j ↦ 2 * j.val + 1) (fun _ ↦ by omega) (fun j ↦ by omega) (Nat.succ_pos _)
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using h

/-! #### Section 4.2: Doubled distinct partitions (`expand 2 _ (distinctsSeries)`) -/

/-- Infinite product expansion `∑_{n ≥ 0} dd(n) q^n = ∏_{k ≥ 0} (1 + q^{2(k + 1)})`. -/
theorem expand_two_distinctsSeries_eq_tprod (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] :
    PowerSeries.expand 2 (NeZero.ne 2) (Nat.Partition.distinctsSeries R) =
      ∏' k : ℕ, (1 + (X : R⟦X⟧) ^ (2 * (k + 1))) :=
  ((PowerSeries.hasProd_expand_comp (Nat.Partition.hasProd_distinctsSeries R) 2
    (NeZero.ne 2)).congr_fun fun _ ↦ by simp [← pow_mul]).tprod_eq.symm

/-- **Residue-class product factorization for `dd(n)` (odd `t = 2 * m + 1`)**:
`∑_{n ≥ 0} dd(n) q^n = (-q^{2t}; q^{2t})_∞ ∏_{j=1}^m (-q^{2j}; q^{2t})_∞ (-q^{2t-2j}; q^{2t})_∞`. -/
theorem expand_two_distinctsSeries_eq_prod_odd (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] (m : ℕ) :
    PowerSeries.expand 2 (NeZero.ne 2) (Nat.Partition.distinctsSeries R) =
      (∏' k : ℕ, (1 + (X : R⟦X⟧) ^ (2 * (2 * m + 1) * (k + 1)))) *
        ∏ j : Fin m,
          ((∏' k : ℕ, (1 + (X : R⟦X⟧) ^ (2 * (2 * m + 1) * k + 2 * (j.val + 1)))) *
            (∏' k : ℕ, (1 + (X : R⟦X⟧) ^ (2 * (2 * m + 1) * k +
              (2 * (2 * m + 1) - 2 * (j.val + 1)))))) := by
  rw [expand_two_distinctsSeries_eq_tprod R,
    tprod_split_mod (R := R) (M := 2 * m + 1) (Nat.succ_pos _)
      (f := fun n ↦ 1 + (X : R⟦X⟧) ^ (2 * (n + 1))) fun n i hni ↦ by
        rw [add_sub_cancel_left]; exact pow_dvd_pow X (by omega),
    fin_prod_pair_odd_last m]
  congr 1
  · exact tprod_congr fun k ↦ by congr 2; ring
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    congr 1
    · exact tprod_congr fun k ↦ by congr 2; ring
    · exact tprod_congr fun k ↦ by
        congr 2; dsimp only
        have : 2 * (2 * m - 1 - j.1 + 1) = 2 * (2 * m + 1) - 2 * (j.1 + 1) := by omega
        linarith

/-- **Jacobi triple product evaluation for `dd(n)` (odd `t = 2 * m + 1`)**:
`∑_{n ≥ 0} dd(n) q^n =
  (-q^{2t}; q^{2t})_∞ P(q^{2t})^m ∑_{v ∈ ℤ^m} q^{∑_j (2j v_j + t v_j(v_j - 1))}`. -/
theorem expand_two_distinctsSeries_eq_expand_partitionSeries_odd (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] (m : ℕ) :
    PowerSeries.expand 2 (NeZero.ne 2) (Nat.Partition.distinctsSeries R) =
      (∏' k : ℕ, (1 + (X : R⟦X⟧) ^ (2 * (2 * m + 1) * (k + 1)))) *
        (PowerSeries.expand (2 * (2 * m + 1)) (by omega) (Nat.Partition.partitionSeries R)) ^ m *
        ∑' v : Fin m → ℤ,
          (X : R⟦X⟧) ^ (∑ j : Fin m,
            (2 * ((j.val : ℤ) + 1) * v j + ((2 * m + 1 : ℕ) : ℤ) * v j * (v j - 1))).toNat := by
  rw [expand_two_distinctsSeries_eq_prod_odd R m, mul_assoc]
  congr 1
  have h := prod_tprod_pair_eq_expand_pow_mul_tsum (R := R) (m := m) (t := 2 * m + 1)
    (r := fun j ↦ 2 * (j.val + 1)) (fun _ ↦ by omega) (fun j ↦ by omega) (Nat.succ_pos _)
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using h

/-- **Residue-class product factorization for `dd(n)` (even `t = 2 * (m + 1)`)**:
`∑_{n ≥ 0} dd(n) q^n = (-q^t; q^t)_∞ ∏_{j=1}^m (-q^{2j}; q^{2t})_∞ (-q^{2t-2j}; q^{2t})_∞`. -/
theorem expand_two_distinctsSeries_eq_prod_even (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] (m : ℕ) :
    PowerSeries.expand 2 (NeZero.ne 2) (Nat.Partition.distinctsSeries R) =
      (∏' k : ℕ, (1 + (X : R⟦X⟧) ^ (2 * (m + 1) * (k + 1)))) *
        ∏ j : Fin m,
          ((∏' k : ℕ, (1 + (X : R⟦X⟧) ^ (4 * (m + 1) * k + 2 * (j.val + 1)))) *
            (∏' k : ℕ, (1 + (X : R⟦X⟧) ^ (4 * (m + 1) * k +
              (4 * (m + 1) - 2 * (j.val + 1)))))) := by
  rw [expand_two_distinctsSeries_eq_tprod R,
    tprod_split_mod (R := R) (M := 2 * (m + 1)) (by omega)
      (f := fun n ↦ 1 + (X : R⟦X⟧) ^ (2 * (n + 1))) fun n i hni ↦ by
        rw [add_sub_cancel_left]; exact pow_dvd_pow X (by omega),
    fin_prod_pair_even_two m]
  congr 1
  · have h2 := tprod_split_mod (R := R) (M := 2) Nat.two_pos
      (f := fun k ↦ 1 + (X : R⟦X⟧) ^ (2 * (m + 1) * (k + 1))) fun n i hni ↦ by
        rw [add_sub_cancel_left]; exact pow_dvd_pow X (by nlinarith)
    rw [h2, Fin.prod_univ_two]
    congr 1
    · exact tprod_congr fun k ↦ by congr 2; simp only [Fin.val_zero]; ring
    · exact tprod_congr fun k ↦ by congr 2; simp only [Fin.val_one]; ring
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    congr 1
    · exact tprod_congr fun k ↦ by congr 2; ring
    · exact tprod_congr fun k ↦ by
        congr 2; dsimp only
        have : 2 * (2 * m - j.1 + 1) = 4 * (m + 1) - 2 * (j.1 + 1) := by omega
        linarith

/-- **Jacobi triple product evaluation for `dd(n)` (even `t = 2 * (m + 1)`)**:
`∑_{n ≥ 0} dd(n) q^n = (-q^t; q^t)_∞ P(q^{2t})^m ∑_{v ∈ ℤ^m} q^{∑_j (2j v_j + t v_j(v_j - 1))}`. -/
theorem expand_two_distinctsSeries_eq_expand_partitionSeries_even (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] (m : ℕ) :
    PowerSeries.expand 2 (NeZero.ne 2) (Nat.Partition.distinctsSeries R) =
      (∏' k : ℕ, (1 + (X : R⟦X⟧) ^ (2 * (m + 1) * (k + 1)))) *
        (PowerSeries.expand (4 * (m + 1)) (by omega) (Nat.Partition.partitionSeries R)) ^ m *
        ∑' v : Fin m → ℤ,
          (X : R⟦X⟧) ^ (∑ j : Fin m,
            (2 * ((j.val : ℤ) + 1) * v j + (2 * (m + 1) : ℤ) * v j * (v j - 1))).toNat := by
  rw [expand_two_distinctsSeries_eq_prod_even R m, mul_assoc]
  congr 1
  have h := prod_tprod_pair_eq_expand_pow_mul_tsum (R := R) (m := m) (t := 2 * (m + 1))
    (r := fun j ↦ 2 * (j.val + 1)) (fun _ ↦ by omega) (fun j ↦ by omega) (by omega)
  have h4 : (2 * (2 * (m + 1)) : ℕ) = 4 * (m + 1) := by ring
  simpa only [h4, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using h

/-! #### Explicit generating series for canonical `Nat.Partition.selfConjugateSeries` (`sc(n)`) and
`doubledDistinctCount` (`dd(n)`) -/

/-- **Self-conjugate generating function identity (even `t = 2 * m`)**:
`∑_{n ≥ 0} sc(n) q^n = P(q^{4m})^m ∑_{v ∈ ℤ^m} q^{∑_j ((2j+1) v_j + 2m v_j(v_j - 1))}`. -/
theorem selfConjugateSeries_eq_expand_partitionSeries_even (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] {m : ℕ} (hm : 0 < m) :
    Nat.Partition.selfConjugateSeries R =
      (PowerSeries.expand (4 * m) (by omega) (Nat.Partition.partitionSeries R)) ^ m *
        ∑' v : Fin m → ℤ,
          (X : R⟦X⟧) ^ (∑ j : Fin m,
            ((2 * (j.val : ℤ) + 1) * v j + (2 * m : ℤ) * v j * (v j - 1))).toNat := by
  rw [Nat.Partition.selfConjugateSeries_eq_oddDistinctsSeries]
  exact oddDistinctsSeries_eq_expand_partitionSeries_even R hm

/-- **Self-conjugate generating function identity (odd `t = 2 * m + 1`)**:
`∑_{n ≥ 0} sc(n) q^n =
  (-q^t; q^{2t})_∞ P(q^{2t})^m ∑_{v ∈ ℤ^m} q^{∑_j ((2j+1) v_j + t v_j(v_j - 1))}`. -/
theorem selfConjugateSeries_eq_expand_partitionSeries_odd (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] (m : ℕ) :
    Nat.Partition.selfConjugateSeries R =
      (∏' k : ℕ, (1 + (X : R⟦X⟧) ^ (2 * (2 * m + 1) * k + (2 * m + 1)))) *
        (PowerSeries.expand (2 * (2 * m + 1)) (by omega) (Nat.Partition.partitionSeries R)) ^ m *
        ∑' v : Fin m → ℤ,
          (X : R⟦X⟧) ^ (∑ j : Fin m,
            ((2 * (j.val : ℤ) + 1) * v j + ((2 * m + 1 : ℕ) : ℤ) * v j * (v j - 1))).toNat := by
  rw [Nat.Partition.selfConjugateSeries_eq_oddDistinctsSeries]
  exact oddDistinctsSeries_eq_expand_partitionSeries_odd R m

/-- The generating series `∑_{n ≥ 0} dd(n) X^n ∈ R⟦X⟧` of doubled distinct partitions. -/
noncomputable def doubledDistinctSeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (doubledDistinctCount n : R)

/-- Definitional formula for `doubledDistinctSeries`. -/
theorem doubledDistinctSeries_def (R : Type*) [Semiring R] :
    doubledDistinctSeries R = PowerSeries.mk fun n ↦ (doubledDistinctCount n : R) := rfl

/-- Coefficient extraction for `doubledDistinctSeries`. -/
@[simp, grind =]
theorem coeff_doubledDistinctSeries (R : Type*) [Semiring R] (n : ℕ) :
    (doubledDistinctSeries R).coeff n = (doubledDistinctCount n : R) :=
  PowerSeries.coeff_mk n _

/-- The doubled distinct partition generating series equals `expand 2 (distinctsSeries R)`. -/
theorem doubledDistinctSeries_eq_expand_two_distinctsSeries (R : Type*) [CommRing R] :
    doubledDistinctSeries R =
      PowerSeries.expand 2 (NeZero.ne 2) (Nat.Partition.distinctsSeries R) := by
  ext n
  rw [coeff_doubledDistinctSeries, PowerSeries.coeff_expand]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have hdvd : 2 ∣ 2 * k := dvd_mul_right 2 k
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hdvd h), Nat.mul_div_cancel_left k Nat.two_pos,
      Nat.Partition.coeff_distinctsSeries, doubledDistinctCount_two_mul]
  · have hndvd : ¬ 2 ∣ 2 * k + 1 := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hndvd), doubledDistinctCount_two_mul_add_one,
      Nat.cast_zero]

/-- **Doubled distinct generating function identity (odd `t = 2 * m + 1`)**:
`∑_{n ≥ 0} dd(n) q^n =
  (-q^{2t}; q^{2t})_∞ P(q^{2t})^m ∑_{v ∈ ℤ^m} q^{∑_j (2j v_j + t v_j(v_j - 1))}`. -/
theorem doubledDistinctSeries_eq_expand_partitionSeries_odd (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] (m : ℕ) :
    doubledDistinctSeries R =
      (∏' k : ℕ, (1 + (X : R⟦X⟧) ^ (2 * (2 * m + 1) * (k + 1)))) *
        (PowerSeries.expand (2 * (2 * m + 1)) (by omega) (Nat.Partition.partitionSeries R)) ^ m *
        ∑' v : Fin m → ℤ,
          (X : R⟦X⟧) ^ (∑ j : Fin m,
            (2 * ((j.val : ℤ) + 1) * v j + ((2 * m + 1 : ℕ) : ℤ) * v j * (v j - 1))).toNat := by
  rw [doubledDistinctSeries_eq_expand_two_distinctsSeries]
  exact expand_two_distinctsSeries_eq_expand_partitionSeries_odd R m

/-- **Doubled distinct generating function identity (even `t = 2 * (m + 1)`)**:
`∑_{n ≥ 0} dd(n) q^n = (-q^t; q^t)_∞ P(q^{2t})^m ∑_{v ∈ ℤ^m} q^{∑_j (2j v_j + t v_j(v_j - 1))}`. -/
theorem doubledDistinctSeries_eq_expand_partitionSeries_even (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] (m : ℕ) :
    doubledDistinctSeries R =
      (∏' k : ℕ, (1 + (X : R⟦X⟧) ^ (2 * (m + 1) * (k + 1)))) *
        (PowerSeries.expand (4 * (m + 1)) (by omega) (Nat.Partition.partitionSeries R)) ^ m *
        ∑' v : Fin m → ℤ,
          (X : R⟦X⟧) ^ (∑ j : Fin m,
            (2 * ((j.val : ℤ) + 1) * v j + (2 * (m + 1) : ℤ) * v j * (v j - 1))).toNat := by
  rw [doubledDistinctSeries_eq_expand_two_distinctsSeries]
  exact expand_two_distinctsSeries_eq_expand_partitionSeries_even R m

end Papers.arxiv_2503_03121
