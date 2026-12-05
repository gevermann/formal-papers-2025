module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Hopkins, James A. Sellers,
   "Overpartitions and Kaur, Rana, and Eyyunni's mex sequences", arXiv:2505.22588,
   https://arxiv.org/abs/2505.22588. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_22588.ParityBijections
public import PaperLib.Combinatorics.Overpartition.GeneratingSeries
public import PaperLib.Combinatorics.Enumerative.WeightedPartitionAnalytic
public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer

import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import TauCeti.Analysis.SpecialFunctions.QPochhammer
import TauCeti.RingTheory.PowerSeries.PiTopology

/-!
# Formal and Analytic Generating Functions for Mex-Sequence Partitions and Overpartitions

This module develops the formal generating series (`R⟦X⟧`) and analytic `q`-series (`‖q‖ < 1`)
identities in Sections 1–2 of Brian Hopkins and James A. Sellers, *Overpartitions and Kaur, Rana,
and Eyyunni's Mex Sequences* (`arXiv:2505.22588`).

All proofs rely only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2505_22588.mexPartitionSeries`,
  `Papers.arxiv_2505_22588.restrictedOverpartitionSeries`,
  `Papers.arxiv_2505_22588.noEvenLtSeries`,
  `Papers.arxiv_2505_22588.oddTwoColorSeries`: ordinary generating series in `R⟦X⟧`.
- `Papers.arxiv_2505_22588.restrictedOverpartitionSeries_eq_distinctsSeries_mul`,
  `Papers.arxiv_2505_22588.mexPartitionSeries_eq_restrictedOverpartitionSeries`,
  `Papers.arxiv_2505_22588.noEvenLtSeries_eq_restrictedOverpartitionSeries_of_odd`,
  `Papers.arxiv_2505_22588.oddTwoColorSeries_eq_restrictedOverpartitionSeries_of_even`:
  Cauchy-convolution factorization and series-level bijective equalities.
- `Papers.arxiv_2505_22588.distinctsSeries_eq_oddsSeries`,
  `Papers.arxiv_2505_22588.tprod_one_add_X_pow_eq_inv_tprod_one_sub_X_pow_odd`,
  `Papers.arxiv_2505_22588.partitionSeries_eq_tprod_inv`,
  `Papers.arxiv_2505_22588.overpartitionSeries_eq_tprod_inv`: Euler's `\eqref{edo}` and the
  formal `p(n)` and `\overline{p}(n)` generating functions (`L151`, `L174-177`).
- `Papers.arxiv_2505_22588.mexPartitionSeries_eq_tprod_inv`,
  `Papers.arxiv_2505_22588.mexPartitionSeries_eq_overpartition_tprod_inv`: formal power series
  versions of `Theorem \ref{thm:kre_genfn}` (`L113-117`) and the generating-function proof of
  `Theorem \ref{mexseqover}` (`L244-246`).
- `Papers.arxiv_2505_22588.mexWeight`, `Papers.arxiv_2505_22588.hasPolyWeightGrowth_mexWeight`,
  `Papers.arxiv_2505_22588.mexPartitionCount_eq_weightedPartitionCount`: weighted-partition bridge
  via `PaperLib.Combinatorics.Enumerative.WeightedPartitionAnalytic`.
- `Papers.arxiv_2505_22588.tprod_one_add_pow_eq_qPochhammerInf`,
  `Papers.arxiv_2505_22588.tprod_one_add_pow_eq_inv_qPochhammerInf`,
  `Papers.arxiv_2505_22588.summable_card_partition_mul_pow`,
  `Papers.arxiv_2505_22588.tsum_card_partition_mul_pow_eq`,
  `Papers.arxiv_2505_22588.summable_overpartitionCount_mul_pow`,
  `Papers.arxiv_2505_22588.tsum_overpartitionCount_mul_pow_eq`,
  `Papers.arxiv_2505_22588.summable_mexPartitionCount_mul_pow`,
  `Papers.arxiv_2505_22588.tsum_mexPartitionCount_mul_pow_eq`,
  `Papers.arxiv_2505_22588.tsum_mexPartitionCount_mul_pow_eq_overpartition_prod`: analytic
  infinite-product identities on `‖q‖ < 1` over complete normed fields (including `ℝ` and `ℂ`).

## Source correspondence

Source file: `HS_KaurRanaEyyunni_0526.tex` (`arXiv:2505.22588`):
- Section 1, Theorem 10 (`\label{thm:kre_genfn}`, `L113-117`): `mexPartitionSeries_eq_tprod_inv`,
  `summable_mexPartitionCount_mul_pow`, `tsum_mexPartitionCount_mul_pow_eq`,
  `tsum_real_mexPartitionCount_mul_pow_eq`.
- Section 1, Corollary 11 (`\label{needcomb}`, `L133-136`):
  `noEvenLtSeries_eq_restrictedOverpartitionSeries_of_odd`,
  `oddTwoColorSeries_eq_restrictedOverpartitionSeries_of_even`,
  `mexPartitionSeries_eq_noEvenLtSeries_of_odd`,
  `mexPartitionSeries_eq_oddTwoColorSeries_of_even`.
- Section 1, display (`L151`): `partitionSeries_eq_tprod_inv`, `overpartitionSeries_eq_tprod_inv`,
  `tsum_card_partition_mul_pow_eq`, `tsum_overpartitionCount_mul_pow_eq`.
- Section 1, Euler's identity (`\eqref{edo}`, `L174-177`): `distinctsSeries_eq_oddsSeries`,
  `tprod_one_add_X_pow_eq_inv_tprod_one_sub_X_pow_odd`,
  `tprod_one_add_pow_eq_inv_qPochhammerInf`, `qPochhammerInf_neg_eq_inv_qPochhammerInf_sq`.
- Section 2, Theorem (`\label{mexseqover}`, `L244-246`):
  `restrictedOverpartitionSeries_eq_overpartition_tprod_inv`,
  `mexPartitionSeries_eq_overpartition_tprod_inv`,
  `tsum_restrictedOverpartitionCount_mul_pow_eq`,
  `tsum_mexPartitionCount_mul_pow_eq_overpartition_prod`.

## Formalization Notes

None for the generating-function identities in this module.
-/

public section

namespace Papers.arxiv_2505_22588

open PowerSeries
open scoped Finset PowerSeries PowerSeries.WithPiTopology

/-! ### Private Convergence and Helper Lemmas -/

private theorem card_eq_one_zero (s : Finset (Nat.Partition 0)) (h : default ∈ s) : s.card = 1 := by
  rw [show s = {default} by ext p; simp [Subsingleton.elim p default, h], Finset.card_singleton]

private theorem restrictedOverpartitionCount_zero (r : ℕ) :
    restrictedOverpartitionCount r 0 = 1 := by
  rw [restrictedOverpartitionCount_def]
  refine Finset.card_eq_one.mpr ⟨(default, ∅), ?_⟩
  ext ⟨p, S⟩
  simp only [mem_restrictedOverpartitions, isRestrictedOverpartition_iff, Finset.mem_singleton,
    Prod.mk.injEq]
  constructor
  · rintro ⟨hS, _⟩
    refine ⟨Subsingleton.elim p default, Finset.eq_empty_iff_forall_notMem.mpr fun a ha ↦ ?_⟩
    have hmem := hS ha
    rw [Multiset.mem_toFinset, Nat.Partition.partition_zero_parts] at hmem
    exact Multiset.notMem_zero a hmem
  · rintro ⟨rfl, rfl⟩
    simp [Nat.Partition.partition_zero_parts]

private theorem noEvenLtCount_zero (r : ℕ) : noEvenLtCount r 0 = 1 := by
  rw [noEvenLtCount_def, card_eq_one_zero]
  simp [mem_noEvenLtPartitions, Nat.Partition.partition_zero_parts]

private theorem oddTwoColorCount_zero (r : ℕ) : oddTwoColorCount r 0 = 1 := by
  rw [oddTwoColorCount_eq_weightedPartitionCount, Combinatorics.weightedPartitionCount_zero]

private theorem hasProd_of_eventually_coeff_eq {R : Type*} [CommSemiring R] [TopologicalSpace R]
    {f : ℕ → R⟦X⟧} {g : R⟦X⟧}
    (h : ∀ d : ℕ, ∀ᶠ s : Finset ℕ in Filter.atTop, (∏ i ∈ s, f i).coeff d = g.coeff d) :
    HasProd f g := by
  rw [HasProd, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  exact fun d ↦ tendsto_nhds_of_eventually_eq (h d)

private theorem eventually_coeff_of_hasProd_discrete {R : Type*} [CommSemiring R]
    [TopologicalSpace R] [DiscreteTopology R] {f : ℕ → R⟦X⟧} {g : R⟦X⟧}
    (h : HasProd f g) (d : ℕ) :
    ∀ᶠ s : Finset ℕ in Filter.atTop, (∏ i ∈ s, f i).coeff d = g.coeff d := by
  rw [HasProd, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto] at h
  have hd := h d; rwa [nhds_discrete, Filter.tendsto_pure] at hd

private theorem eq_inv_of_mul_eq_one_powerSeries {K : Type*} [Field K] {a b : K⟦X⟧}
    (h : a * b = 1) : a = b⁻¹ := by
  have hb0 : b.constantCoeff ≠ 0 := fun hc ↦ by
    have h1 := congrArg PowerSeries.constantCoeff h
    simp [hc] at h1
  calc a = a * (b * b⁻¹) := by rw [PowerSeries.mul_inv_cancel b hb0, mul_one]
    _ = (a * b) * b⁻¹ := (mul_assoc a b _).symm
    _ = b⁻¹ := by rw [h, one_mul]

private theorem tsum_X_pow_mul_one_sub {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    [IsTopologicalRing R] {m : ℕ} (hm : m ≠ 0) :
    (∑' j : ℕ, (X : R⟦X⟧) ^ (m * j)) * (1 - X ^ m : R⟦X⟧) = 1 := by
  simp_rw [pow_mul]
  exact PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp [hm])

private theorem nonOverlined_pred_iff {r i : ℕ} :
    (r < i + 1 ∧ (i + 1) % 2 = (r + 1) % 2) ↔ ∃ n : ℕ, r + 2 * n = i := by
  constructor
  · rintro ⟨hlt, hmod⟩
    refine ⟨(i - r) / 2, ?_⟩
    omega
  · rintro ⟨n, rfl⟩
    omega

/-! ### Formal Generating Series in `R⟦X⟧` -/

section GeneratingSeries

/-- Ordinary generating series `∑_{n ≥ 0} p_r^{\mathrm{mex}}(n) X^n ∈ R⟦X⟧`. -/
noncomputable def mexPartitionSeries (r : ℕ) (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (mexPartitionCount r n : R)

theorem mexPartitionSeries_def (r : ℕ) (R : Type*) [Semiring R] :
    mexPartitionSeries r R = PowerSeries.mk fun n ↦ (mexPartitionCount r n : R) := by
  dsimp [mexPartitionSeries]

@[simp, grind =]
theorem coeff_mexPartitionSeries (r : ℕ) (R : Type*) [Semiring R] (n : ℕ) :
    (mexPartitionSeries r R).coeff n = (mexPartitionCount r n : R) := by
  dsimp [mexPartitionSeries]
  exact PowerSeries.coeff_mk n _

@[simp]
theorem constantCoeff_mexPartitionSeries (r : ℕ) (R : Type*) [Semiring R] :
    (mexPartitionSeries r R).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_mexPartitionSeries,
    mexPartitionCount_zero, Nat.cast_one]

@[simp]
theorem map_mexPartitionSeries (r : ℕ) {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) :
    PowerSeries.map f (mexPartitionSeries r R) = mexPartitionSeries r S := by
  ext n; simp

/-- Ordinary generating series `∑_{n ≥ 0} \overline{p}_r(n) X^n ∈ R⟦X⟧`. -/
noncomputable def restrictedOverpartitionSeries (r : ℕ) (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (restrictedOverpartitionCount r n : R)

theorem restrictedOverpartitionSeries_def (r : ℕ) (R : Type*) [Semiring R] :
    restrictedOverpartitionSeries r R =
      PowerSeries.mk fun n ↦ (restrictedOverpartitionCount r n : R) := by
  dsimp [restrictedOverpartitionSeries]

@[simp, grind =]
theorem coeff_restrictedOverpartitionSeries (r : ℕ) (R : Type*) [Semiring R] (n : ℕ) :
    (restrictedOverpartitionSeries r R).coeff n = (restrictedOverpartitionCount r n : R) := by
  dsimp [restrictedOverpartitionSeries]
  exact PowerSeries.coeff_mk n _

@[simp]
theorem constantCoeff_restrictedOverpartitionSeries (r : ℕ) (R : Type*) [Semiring R] :
    (restrictedOverpartitionSeries r R).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_restrictedOverpartitionSeries,
    restrictedOverpartitionCount_zero, Nat.cast_one]

@[simp]
theorem map_restrictedOverpartitionSeries (r : ℕ) {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) :
    PowerSeries.map f (restrictedOverpartitionSeries r R) = restrictedOverpartitionSeries r S := by
  ext n; simp

/-- Ordinary generating series `∑_{n ≥ 0} p_e^{>r}(n) X^n ∈ R⟦X⟧`. -/
noncomputable def noEvenLtSeries (r : ℕ) (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (noEvenLtCount r n : R)

theorem noEvenLtSeries_def (r : ℕ) (R : Type*) [Semiring R] :
    noEvenLtSeries r R = PowerSeries.mk fun n ↦ (noEvenLtCount r n : R) := by
  dsimp [noEvenLtSeries]

@[simp, grind =]
theorem coeff_noEvenLtSeries (r : ℕ) (R : Type*) [Semiring R] (n : ℕ) :
    (noEvenLtSeries r R).coeff n = (noEvenLtCount r n : R) := by
  dsimp [noEvenLtSeries]
  exact PowerSeries.coeff_mk n _

@[simp]
theorem constantCoeff_noEvenLtSeries (r : ℕ) (R : Type*) [Semiring R] :
    (noEvenLtSeries r R).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_noEvenLtSeries,
    noEvenLtCount_zero, Nat.cast_one]

@[simp]
theorem map_noEvenLtSeries (r : ℕ) {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) :
    PowerSeries.map f (noEvenLtSeries r R) = noEvenLtSeries r S := by
  ext n; simp

/-- Ordinary generating series `∑_{n ≥ 0} p_{o,2}^{>r}(n) X^n ∈ R⟦X⟧`. -/
noncomputable def oddTwoColorSeries (r : ℕ) (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (oddTwoColorCount r n : R)

theorem oddTwoColorSeries_def (r : ℕ) (R : Type*) [Semiring R] :
    oddTwoColorSeries r R = PowerSeries.mk fun n ↦ (oddTwoColorCount r n : R) := by
  dsimp [oddTwoColorSeries]

@[simp, grind =]
theorem coeff_oddTwoColorSeries (r : ℕ) (R : Type*) [Semiring R] (n : ℕ) :
    (oddTwoColorSeries r R).coeff n = (oddTwoColorCount r n : R) := by
  dsimp [oddTwoColorSeries]
  exact PowerSeries.coeff_mk n _

@[simp]
theorem constantCoeff_oddTwoColorSeries (r : ℕ) (R : Type*) [Semiring R] :
    (oddTwoColorSeries r R).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_oddTwoColorSeries,
    oddTwoColorCount_zero, Nat.cast_one]

@[simp]
theorem map_oddTwoColorSeries (r : ℕ) {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) :
    PowerSeries.map f (oddTwoColorSeries r R) = oddTwoColorSeries r S := by
  ext n; simp

/-! ### Formal Series Equalities and Cauchy Convolutions -/

/-- Antidiagonal convolution formula for `\overline{p}_r(n)` from
`restrictedOverpartitionsEquiv`. -/
theorem restrictedOverpartitionCount_eq_sum_antidiagonal (r n : ℕ) :
    restrictedOverpartitionCount r n =
      ∑ ij ∈ Finset.antidiagonal n,
        (Nat.Partition.distincts ij.1).card *
          (Nat.Partition.restricted ij.2 (fun a ↦ r < a ∧ a % 2 = (r + 1) % 2)).card := by
  rw [restrictedOverpartitionCount_def, ← Fintype.card_coe,
    Fintype.card_congr (restrictedOverpartitionsEquiv r n), Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_coe]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ (Nat.Partition.distincts k).card *
      (Nat.Partition.restricted (n - k) (fun a ↦ r < a ∧ a % 2 = (r + 1) % 2)).card) (n + 1),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦
      (Nat.Partition.distincts a).card *
        (Nat.Partition.restricted b (fun a ↦ r < a ∧ a % 2 = (r + 1) % 2)).card)]

/-- Cauchy-convolution factorization of `restrictedOverpartitionSeries r R` into distinct overlined
parts and parity-restricted non-overlined parts `> r`. -/
theorem restrictedOverpartitionSeries_eq_distinctsSeries_mul (r : ℕ) (R : Type*) [Semiring R] :
    restrictedOverpartitionSeries r R =
      Nat.Partition.distinctsSeries R *
        PowerSeries.mk fun m ↦
          ((Nat.Partition.restricted m (fun a ↦ r < a ∧ a % 2 = (r + 1) % 2)).card : R) := by
  ext n
  rw [coeff_restrictedOverpartitionSeries, PowerSeries.coeff_mul,
    restrictedOverpartitionCount_eq_sum_antidiagonal, Nat.cast_sum]
  exact Finset.sum_congr rfl fun ij _ ↦ by
    rw [Nat.cast_mul, Nat.Partition.coeff_distinctsSeries, PowerSeries.coeff_mk]

/-- Generating-series equality `mexPartitionSeries r R = restrictedOverpartitionSeries r R` for
all `r ≥ 1`. -/
theorem mexPartitionSeries_eq_restrictedOverpartitionSeries {r : ℕ} (hr : 1 ≤ r)
    (R : Type*) [Semiring R] :
    mexPartitionSeries r R = restrictedOverpartitionSeries r R := by
  ext n
  simp [restrictedOverpartitionCount_eq_mexPartitionCount hr n]

/-- Generating-series equality `noEvenLtSeries r R = restrictedOverpartitionSeries r R` for odd
`r`. -/
theorem noEvenLtSeries_eq_restrictedOverpartitionSeries_of_odd {r : ℕ} (hr : Odd r)
    (R : Type*) [Semiring R] :
    noEvenLtSeries r R = restrictedOverpartitionSeries r R := by
  ext n
  simp [restrictedOverpartitionCount_eq_noEvenLtCount_of_odd hr n]

/-- Generating-series equality `oddTwoColorSeries r R = restrictedOverpartitionSeries r R` for
even `r`. -/
theorem oddTwoColorSeries_eq_restrictedOverpartitionSeries_of_even {r : ℕ} (hr : Even r)
    (R : Type*) [Semiring R] :
    oddTwoColorSeries r R = restrictedOverpartitionSeries r R := by
  ext n
  simp [restrictedOverpartitionCount_eq_oddTwoColorCount_of_even hr n]

/-- Series-level `Proposition \ref{r1}`: `\overline{P}_1` has generating series `partitionSeries`.
-/
theorem restrictedOverpartitionSeries_one_eq_partitionSeries (R : Type*) [Semiring R] :
    restrictedOverpartitionSeries 1 R = Nat.Partition.partitionSeries R := by
  ext n
  simp [restrictedOverpartitionCount_one n]

/-- Series-level `Corollary \ref{needcomb}` (odd `r`). -/
theorem mexPartitionSeries_eq_noEvenLtSeries_of_odd {r : ℕ} (hr : Odd r)
    (R : Type*) [Semiring R] :
    mexPartitionSeries r R = noEvenLtSeries r R := by
  ext n
  simp [mexPartitionCount_eq_noEvenLtCount_of_odd hr n]

/-- Series-level `Corollary \ref{needcomb}` (even `r ≥ 1`). -/
theorem mexPartitionSeries_eq_oddTwoColorSeries_of_even {r : ℕ} (hr : Even r) (hr1 : 1 ≤ r)
    (R : Type*) [Semiring R] :
    mexPartitionSeries r R = oddTwoColorSeries r R := by
  ext n
  simp [mexPartitionCount_eq_oddTwoColorCount_of_even hr hr1 n]

end GeneratingSeries

/-! ### Formal Infinite Products: Euler's `\eqref{edo}`, `L151`, and `\ref{thm:kre_genfn}` -/

section FormalProducts

/-- Section 1 (`L174`): formal generating series identity `distinctsSeries R = oddsSeries R`. -/
theorem distinctsSeries_eq_oddsSeries (R : Type*) [Semiring R] :
    Nat.Partition.distinctsSeries R = Nat.Partition.oddsSeries R :=
  (Nat.Partition.oddsSeries_eq_distinctsSeries R).symm

/-- **Euler's identity `\eqref{edo}` (`L175-177`)** over any Hausdorff commutative ring `R`:
`(∏_{n ≥ 0} (1 + X^{n + 1})) * (∏_{n ≥ 0} (1 - X^{2n + 1})) = 1` in `R⟦X⟧`. -/
theorem tprod_one_add_X_pow_mul_tprod_one_sub_X_pow_odd (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] :
    (∏' n : ℕ, (1 + X ^ (n + 1) : R⟦X⟧)) * (∏' n : ℕ, (1 - X ^ (2 * n + 1) : R⟦X⟧)) = 1 := by
  rw [← Nat.Partition.distinctsSeries_eq_tprod R, distinctsSeries_eq_oddsSeries R,
    Nat.Partition.oddsSeries_mul_tprod_one_sub_odd R]

/-- **Euler's identity `\eqref{edo}` (`L175-177`)** in `K⟦X⟧` over a Hausdorff field `K`:
`∏_{n ≥ 0} (1 + X^{n + 1}) = (∏_{n ≥ 0} (1 - X^{2n + 1}))⁻¹`. -/
theorem tprod_one_add_X_pow_eq_inv_tprod_one_sub_X_pow_odd (K : Type*) [Field K]
    [TopologicalSpace K] [T2Space K] :
    (∏' n : ℕ, (1 + X ^ (n + 1) : K⟦X⟧)) = (∏' n : ℕ, (1 - X ^ (2 * n + 1) : K⟦X⟧))⁻¹ :=
  eq_inv_of_mul_eq_one_powerSeries (tprod_one_add_X_pow_mul_tprod_one_sub_X_pow_odd K)

/-- Section 1 (`L151`): formal generating function for `p(n)` in `K⟦X⟧`:
`partitionSeries K = (∏_{n ≥ 0} (1 - X^{n + 1}))⁻¹`. -/
theorem partitionSeries_eq_tprod_inv (K : Type*) [Field K] [TopologicalSpace K] [T2Space K] :
    Nat.Partition.partitionSeries K = (∏' n : ℕ, (1 - X ^ (n + 1) : K⟦X⟧))⁻¹ := by
  refine eq_inv_of_mul_eq_one_powerSeries ?_
  rw [PowerSeries.WithPiTopology.tprod_one_sub_X_pow,
    Nat.Partition.partitionSeries_mul_pentagonalSeries]

/-- Section 1 (`L151`): formal generating function for `\overline{p}(n)` in `K⟦X⟧`:
`overpartitionSeries K = (∏_{n ≥ 0} (1 + X^{n + 1})) * (∏_{n ≥ 0} (1 - X^{n + 1}))⁻¹`. -/
theorem overpartitionSeries_eq_tprod_inv (K : Type*) [Field K] [TopologicalSpace K] [T2Space K] :
    Nat.Partition.overpartitionSeries K =
      (∏' n : ℕ, (1 + X ^ (n + 1) : K⟦X⟧)) * (∏' n : ℕ, (1 - X ^ (n + 1) : K⟦X⟧))⁻¹ :=
  Nat.Partition.overpartitionSeries_eq_tprod_inv K

private theorem hasProd_nonOverlined_discrete (r : ℕ) (R : Type*) [CommRing R]
    [TopologicalSpace R] [DiscreteTopology R] :
    HasProd (fun n : ℕ ↦ ∑' j : ℕ, (X : R⟦X⟧) ^ ((r + 1 + 2 * n) * j))
      (PowerSeries.mk fun m ↦
        ((Nat.Partition.restricted m (fun a ↦ r < a ∧ a % 2 = (r + 1) % 2)).card : R)) := by
  have hr := Nat.Partition.hasProd_powerSeriesMk_card_restricted R
    (fun a ↦ r < a ∧ a % 2 = (r + 1) % 2)
  have hinj : Function.Injective (fun n : ℕ ↦ r + 2 * n) := fun a b h ↦ by dsimp at h; omega
  have hcomp : HasProd
      (fun n : ℕ ↦
        if r < r + 2 * n + 1 ∧ (r + 2 * n + 1) % 2 = (r + 1) % 2 then
          ∑' j : ℕ, (X : R⟦X⟧) ^ ((r + 2 * n + 1) * j)
        else 1)
      (PowerSeries.mk fun m ↦
        ((Nat.Partition.restricted m (fun a ↦ r < a ∧ a % 2 = (r + 1) % 2)).card : R)) := by
    refine (hinj.hasProd_iff fun i hi ↦ ?_).mpr hr
    have hnot : ¬ (r < i + 1 ∧ (i + 1) % 2 = (r + 1) % 2) := fun h ↦
      hi (nonOverlined_pred_iff.mp h)
    rw [ite_eq_right hnot]
  refine hcomp.congr_fun fun n ↦ ?_
  have hcond : r < r + 2 * n + 1 ∧ (r + 2 * n + 1) % 2 = (r + 1) % 2 := by omega
  rw [ite_eq_left hcond]
  congr 1; funext j; ring_nf

private theorem hasProd_one_sub_nonOverlined (r : ℕ) (R : Type*) [CommRing R]
    [TopologicalSpace R] :
    HasProd (fun n : ℕ ↦ (1 - X ^ (r + 1 + 2 * n) : R⟦X⟧))
      (PowerSeries.mk fun d ↦
        (∏ n ∈ Finset.range d, (1 - X ^ (r + 1 + 2 * n) : R⟦X⟧)).coeff d) := by
  refine hasProd_of_eventually_coeff_eq fun d ↦ ?_
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  have hp := PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one
    (g := fun n : ℕ ↦ (1 - X ^ (r + 1 + 2 * n) : R⟦X⟧)) Finset.range fun n i hi ↦ by
      have hle : n ≤ i := by simpa [Finset.mem_range] using hi
      have hsub : (1 - X ^ (r + 1 + 2 * i) : R⟦X⟧) - 1 = -(X ^ (r + 1 + 2 * i)) := by ring
      rw [hsub, dvd_neg]
      exact pow_dvd_pow (X : R⟦X⟧) (by omega)
  exact eventually_coeff_of_hasProd_discrete hp d

private theorem restricted_nonOverlined_mul_mk_eq_one (r : ℕ) (R : Type*) [CommRing R] :
    (PowerSeries.mk fun m ↦
        ((Nat.Partition.restricted m (fun a ↦ r < a ∧ a % 2 = (r + 1) % 2)).card : R)) *
      (PowerSeries.mk fun d ↦
        (∏ n ∈ Finset.range d, (1 - X ^ (r + 1 + 2 * n) : R⟦X⟧)).coeff d) = 1 := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  have hmul := (hasProd_nonOverlined_discrete r R).mul (hasProd_one_sub_nonOverlined r R)
  have hone :
      (fun n : ℕ ↦ (∑' j : ℕ, (X : R⟦X⟧) ^ ((r + 1 + 2 * n) * j)) *
        (1 - X ^ (r + 1 + 2 * n) : R⟦X⟧)) = fun _ ↦ (1 : R⟦X⟧) := by
    funext n
    exact tsum_X_pow_mul_one_sub (by omega)
  rw [hone] at hmul
  exact hmul.unique hasProd_one

private theorem restricted_nonOverlined_mul_tprod_eq_one (r : ℕ) (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] :
    (PowerSeries.mk fun m ↦
        ((Nat.Partition.restricted m (fun a ↦ r < a ∧ a % 2 = (r + 1) % 2)).card : R)) *
      (∏' n : ℕ, (1 - X ^ (r + 1 + 2 * n) : R⟦X⟧)) = 1 := by
  rw [(hasProd_one_sub_nonOverlined r R).tprod_eq]
  exact restricted_nonOverlined_mul_mk_eq_one r R

private theorem restricted_nonOverlined_eq_inv_tprod (r : ℕ) (K : Type*) [Field K]
    [TopologicalSpace K] [T2Space K] :
    (PowerSeries.mk fun m ↦
        ((Nat.Partition.restricted m (fun a ↦ r < a ∧ a % 2 = (r + 1) % 2)).card : K)) =
      (∏' n : ℕ, (1 - X ^ (r + 1 + 2 * n) : K⟦X⟧))⁻¹ :=
  eq_inv_of_mul_eq_one_powerSeries (restricted_nonOverlined_mul_tprod_eq_one r K)

/-- Formal power series identity for `\overline{P}_r(n)` in `K⟦X⟧` over a Hausdorff field `K`:
`restrictedOverpartitionSeries r K` equals
`(∏_{n ≥ 0} (1 + X^{n + 1})) * (∏_{n ≥ 0} (1 - X^{r + 1 + 2n}))⁻¹`. -/
theorem restrictedOverpartitionSeries_eq_overpartition_tprod_inv (r : ℕ) (K : Type*) [Field K]
    [TopologicalSpace K] [T2Space K] :
    restrictedOverpartitionSeries r K =
      (∏' n : ℕ, (1 + X ^ (n + 1) : K⟦X⟧)) *
        (∏' n : ℕ, (1 - X ^ (r + 1 + 2 * n) : K⟦X⟧))⁻¹ := by
  rw [restrictedOverpartitionSeries_eq_distinctsSeries_mul,
    Nat.Partition.distinctsSeries_eq_tprod, restricted_nonOverlined_eq_inv_tprod]

/-- Formal power series identity for `\overline{P}_r(n)` in terms of odd and shifted products,
combining `restrictedOverpartitionSeries_eq_overpartition_tprod_inv` with Euler's `\eqref{edo}`. -/
theorem restrictedOverpartitionSeries_eq_tprod_inv (r : ℕ) (K : Type*) [Field K]
    [TopologicalSpace K] [T2Space K] :
    restrictedOverpartitionSeries r K =
      (∏' n : ℕ, (1 - X ^ (2 * n + 1) : K⟦X⟧))⁻¹ *
        (∏' n : ℕ, (1 - X ^ (r + 1 + 2 * n) : K⟦X⟧))⁻¹ := by
  rw [restrictedOverpartitionSeries_eq_overpartition_tprod_inv,
    tprod_one_add_X_pow_eq_inv_tprod_one_sub_X_pow_odd]

/-- **Theorem `\ref{thm:kre_genfn}` (`L113-117`)**, formal power series form in `K⟦X⟧`: for
`r ≥ 1`, `mexPartitionSeries r K` equals
`(∏_{n ≥ 0} (1 - X^{2n + 1}))⁻¹ * (∏_{n ≥ 0} (1 - X^{r + 1 + 2n}))⁻¹`. -/
theorem mexPartitionSeries_eq_tprod_inv {r : ℕ} (hr : 1 ≤ r) (K : Type*) [Field K]
    [TopologicalSpace K] [T2Space K] :
    mexPartitionSeries r K =
      (∏' n : ℕ, (1 - X ^ (2 * n + 1) : K⟦X⟧))⁻¹ *
        (∏' n : ℕ, (1 - X ^ (r + 1 + 2 * n) : K⟦X⟧))⁻¹ := by
  rw [mexPartitionSeries_eq_restrictedOverpartitionSeries hr,
    restrictedOverpartitionSeries_eq_tprod_inv]

/-- **Theorem `\ref{mexseqover}` (`L244-246`)**, generating-function identity in `K⟦X⟧`:
combining Theorem 10 with Euler's identity `\eqref{edo}` shows
`mexPartitionSeries r K = (∏_{n ≥ 0} (1 + X^{n + 1})) * (∏_{n ≥ 0} (1 - X^{r + 1 + 2n}))⁻¹`. -/
theorem mexPartitionSeries_eq_overpartition_tprod_inv {r : ℕ} (hr : 1 ≤ r) (K : Type*) [Field K]
    [TopologicalSpace K] [T2Space K] :
    mexPartitionSeries r K =
      (∏' n : ℕ, (1 + X ^ (n + 1) : K⟦X⟧)) *
        (∏' n : ℕ, (1 - X ^ (r + 1 + 2 * n) : K⟦X⟧))⁻¹ := by
  rw [mexPartitionSeries_eq_tprod_inv hr, tprod_one_add_X_pow_eq_inv_tprod_one_sub_X_pow_odd]

/-- Formal infinite product for `P_e^{>r}(n)` when `r` is odd (`Corollary \ref{needcomb}`). -/
theorem noEvenLtSeries_eq_tprod_inv_of_odd {r : ℕ} (hr : Odd r) (K : Type*) [Field K]
    [TopologicalSpace K] [T2Space K] :
    noEvenLtSeries r K =
      (∏' n : ℕ, (1 - X ^ (2 * n + 1) : K⟦X⟧))⁻¹ *
        (∏' n : ℕ, (1 - X ^ (r + 1 + 2 * n) : K⟦X⟧))⁻¹ := by
  rw [noEvenLtSeries_eq_restrictedOverpartitionSeries_of_odd hr,
    restrictedOverpartitionSeries_eq_tprod_inv]

/-- Formal infinite product for `P_{o,2}^{>r}(n)` when `r` is even (`Corollary \ref{needcomb}`). -/
theorem oddTwoColorSeries_eq_tprod_inv_of_even {r : ℕ} (hr : Even r) (K : Type*) [Field K]
    [TopologicalSpace K] [T2Space K] :
    oddTwoColorSeries r K =
      (∏' n : ℕ, (1 - X ^ (2 * n + 1) : K⟦X⟧))⁻¹ *
        (∏' n : ℕ, (1 - X ^ (r + 1 + 2 * n) : K⟦X⟧))⁻¹ := by
  rw [oddTwoColorSeries_eq_restrictedOverpartitionSeries_of_even hr,
    restrictedOverpartitionSeries_eq_tprod_inv]

end FormalProducts

/-! ### Weighted Partition Bridges and Analytic Identities on `‖q‖ < 1` -/

section Analytic

private def oddPartWeight (m : ℕ) : ℕ := if Odd m then 1 else 0

private def nonOverlinedWeight (r m : ℕ) : ℕ :=
  if r < m ∧ m % 2 = (r + 1) % 2 then 1 else 0

/-- Unified color-multiplicity weight `mexWeight r` whose weighted partition counts equal
`\overline{p}_r(n)` for all `r, n` (and hence `p_r^{\mathrm{mex}}(n)` for `r ≥ 1`): odd parts get
weight `1`, and parts `> r` with parity `(r + 1) % 2` get an additional weight `1`. -/
def mexWeight (r m : ℕ) : ℕ :=
  (if Odd m then 1 else 0) + (if r < m ∧ m % 2 = (r + 1) % 2 then 1 else 0)

theorem mexWeight_def (r m : ℕ) :
    mexWeight r m =
      (if Odd m then 1 else 0) + (if r < m ∧ m % 2 = (r + 1) % 2 then 1 else 0) := by
  dsimp [mexWeight]

private theorem mexWeight_eq_add (r m : ℕ) :
    mexWeight r m = oddPartWeight m + nonOverlinedWeight r m := by
  dsimp [mexWeight, oddPartWeight, nonOverlinedWeight]

/-- When `r` is even, `mexWeight r` coincides everywhere with `oddTwoColorWeight r`. -/
theorem mexWeight_eq_oddTwoColorWeight_of_even {r : ℕ} (hr : Even r) (m : ℕ) :
    mexWeight r m = oddTwoColorWeight r m := by
  rw [mexWeight_def, oddTwoColorWeight_def]
  rw [Nat.even_iff] at hr
  by_cases ho : Odd m
  · have hm := Nat.odd_iff.mp ho
    split_ifs <;> omega
  · have hm := Nat.even_iff.mp (Nat.not_odd_iff_even.mp ho)
    split_ifs <;> omega

private theorem hasPolyWeightGrowth_oddPartWeight :
    Combinatorics.HasPolyWeightGrowth oddPartWeight :=
  ⟨1, 0, fun m _ ↦ by dsimp [oddPartWeight]; split_ifs <;> omega⟩

private theorem hasPolyWeightGrowth_nonOverlinedWeight (r : ℕ) :
    Combinatorics.HasPolyWeightGrowth (nonOverlinedWeight r) :=
  ⟨1, 0, fun m _ ↦ by dsimp [nonOverlinedWeight]; split_ifs <;> omega⟩

/-- Polynomial weight growth (`≤ 2`) of `mexWeight r`. -/
theorem hasPolyWeightGrowth_mexWeight (r : ℕ) :
    Combinatorics.HasPolyWeightGrowth (mexWeight r) :=
  ⟨2, 0, fun m _ ↦ by
    rw [mexWeight_def, pow_zero, mul_one]
    split_ifs <;> norm_num⟩

private theorem oneSubXPowUnit_inv_eq_tsum (m : ℕ) :
    (((PowerSeries.oneSubXPowUnit ℤ (m + 1) m.succ_ne_zero)⁻¹ : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧) =
      ∑' j : ℕ, (X : ℤ⟦X⟧) ^ ((m + 1) * j) := by
  let _ : TopologicalSpace ℤ := ⊥
  have _ : DiscreteTopology ℤ := ⟨rfl⟩
  have hmul := tsum_X_pow_mul_one_sub (R := ℤ) (m := m + 1) (Nat.succ_ne_zero m)
  have hu : (1 - X ^ (m + 1) : ℤ⟦X⟧) =
      ((PowerSeries.oneSubXPowUnit ℤ (m + 1) m.succ_ne_zero : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧) :=
    (PowerSeries.val_oneSubXPowUnit (R := ℤ) (m + 1) m.succ_ne_zero).symm
  symm
  calc (∑' j : ℕ, (X : ℤ⟦X⟧) ^ ((m + 1) * j))
      = (∑' j : ℕ, (X : ℤ⟦X⟧) ^ ((m + 1) * j)) *
          ((1 - X ^ (m + 1) : ℤ⟦X⟧) *
            (((PowerSeries.oneSubXPowUnit ℤ (m + 1) m.succ_ne_zero)⁻¹ : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧)) := by
          rw [hu, Units.mul_inv, mul_one]
    _ = (((PowerSeries.oneSubXPowUnit ℤ (m + 1) m.succ_ne_zero)⁻¹ : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧) := by
          rw [← mul_assoc, hmul, one_mul]

private theorem weightedPartitionSeries_oddPartWeight_eq_oddsSeries :
    PowerSeries.weightedPartitionSeries ℤ oddPartWeight = Nat.Partition.oddsSeries ℤ := by
  let _ : TopologicalSpace ℤ := ⊥
  have _ : DiscreteTopology ℤ := ⟨rfl⟩
  have h1 := PowerSeries.hasProd_weightedPartitionSeries (R := ℤ) oddPartWeight
  have h2 := Nat.Partition.hasProd_powerSeriesMk_card_restricted ℤ (¬ Even ·)
  have heq :
      (fun m : ℕ ↦
          (((PowerSeries.oneSubXPowUnit ℤ (m + 1) m.succ_ne_zero)⁻¹ ^
            oddPartWeight (m + 1) : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧)) =
        fun i : ℕ ↦ if ¬ Even (i + 1) then ∑' j : ℕ, (X : ℤ⟦X⟧) ^ ((i + 1) * j) else 1 := by
    funext m
    by_cases ho : Odd (m + 1)
    · have hne : ¬ Even (m + 1) := Nat.not_even_iff_odd.mpr ho
      have hw : oddPartWeight (m + 1) = 1 := ite_eq_left ho
      rw [ite_eq_left hne, hw, pow_one, oneSubXPowUnit_inv_eq_tsum]
    · have hev : Even (m + 1) := Nat.not_odd_iff_even.mp ho
      have hw : oddPartWeight (m + 1) = 0 := ite_eq_right ho
      rw [hw, pow_zero, Units.val_one, ite_eq_right (not_not.mpr hev)]
  rw [heq] at h1
  have huniq := h1.unique h2
  refine huniq.trans ?_
  ext n
  rw [PowerSeries.coeff_mk, Nat.Partition.coeff_oddsSeries, Nat.Partition.odds]

private theorem weightedPartitionCount_oddPartWeight (n : ℕ) :
    Combinatorics.weightedPartitionCount oddPartWeight n = (Nat.Partition.distincts n).card := by
  rw [← Nat.Partition.card_odds_eq_card_distincts]
  exact Nat.cast_injective (R := ℤ) <| by
    simpa using congrArg (PowerSeries.coeff n) weightedPartitionSeries_oddPartWeight_eq_oddsSeries

private theorem weightedPartitionSeries_nonOverlinedWeight (r : ℕ) :
    PowerSeries.weightedPartitionSeries ℤ (nonOverlinedWeight r) =
      PowerSeries.mk fun m ↦
        ((Nat.Partition.restricted m (fun a ↦ r < a ∧ a % 2 = (r + 1) % 2)).card : ℤ) := by
  let _ : TopologicalSpace ℤ := ⊥
  have _ : DiscreteTopology ℤ := ⟨rfl⟩
  have h1 := PowerSeries.hasProd_weightedPartitionSeries (R := ℤ) (nonOverlinedWeight r)
  have h2 := Nat.Partition.hasProd_powerSeriesMk_card_restricted ℤ
    (fun a ↦ r < a ∧ a % 2 = (r + 1) % 2)
  have heq :
      (fun m : ℕ ↦
          (((PowerSeries.oneSubXPowUnit ℤ (m + 1) m.succ_ne_zero)⁻¹ ^
            nonOverlinedWeight r (m + 1) : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧)) =
        fun i : ℕ ↦ if r < i + 1 ∧ (i + 1) % 2 = (r + 1) % 2 then
          ∑' j : ℕ, (X : ℤ⟦X⟧) ^ ((i + 1) * j) else 1 := by
    funext m
    by_cases hp : r < m + 1 ∧ (m + 1) % 2 = (r + 1) % 2
    · have hw : nonOverlinedWeight r (m + 1) = 1 := ite_eq_left hp
      rw [ite_eq_left hp, hw, pow_one, oneSubXPowUnit_inv_eq_tsum]
    · have hw : nonOverlinedWeight r (m + 1) = 0 := ite_eq_right hp
      rw [hw, pow_zero, Units.val_one, ite_eq_right hp]
  rw [heq] at h1
  exact h1.unique h2

private theorem weightedPartitionCount_nonOverlinedWeight (r m : ℕ) :
    Combinatorics.weightedPartitionCount (nonOverlinedWeight r) m =
      (Nat.Partition.restricted m (fun a ↦ r < a ∧ a % 2 = (r + 1) % 2)).card :=
  Nat.cast_injective (R := ℤ) <| by
    simpa using congrArg (PowerSeries.coeff m) (weightedPartitionSeries_nonOverlinedWeight r)

/-- Exact identity `Combinatorics.weightedPartitionCount (mexWeight r) n = \overline{p}_r(n)`
for all `r, n : ℕ`. -/
theorem weightedPartitionCount_mexWeight_eq (r n : ℕ) :
    Combinatorics.weightedPartitionCount (mexWeight r) n = restrictedOverpartitionCount r n := by
  rw [show mexWeight r = fun m ↦ oddPartWeight m + nonOverlinedWeight r m from
      funext (mexWeight_eq_add r),
    Combinatorics.weightedPartitionCount_add, restrictedOverpartitionCount_eq_sum_antidiagonal]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [weightedPartitionCount_oddPartWeight, weightedPartitionCount_nonOverlinedWeight]

/-- For every `r ≥ 1` and `n : ℕ`, `p_r^{\mathrm{mex}}(n)` equals
`Combinatorics.weightedPartitionCount (mexWeight r) n`. -/
theorem mexPartitionCount_eq_weightedPartitionCount {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    mexPartitionCount r n = Combinatorics.weightedPartitionCount (mexWeight r) n := by
  rw [weightedPartitionCount_mexWeight_eq, restrictedOverpartitionCount_eq_mexPartitionCount hr]

section NormedField

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]

/-- Analytic `q`-Pochhammer evaluation `∏_{n ≥ 0} (1 + q^{n + 1}) = (-q; q)_∞` for `‖q‖ < 1`. -/
theorem tprod_one_add_pow_eq_qPochhammerInf {q : 𝕜} (hq : ‖q‖ < 1) :
    (∏' n : ℕ, (1 + q ^ (n + 1))) = TauCeti.qPochhammerInf (-q) q := by
  have h := TauCeti.tprod_one_sub_pow_mul_eq hq (-1)
  simp only [mul_neg, mul_one, sub_neg_eq_add] at h
  rw [TauCeti.qPochhammerInf_def]
  simpa only [mul_neg, sub_neg_eq_add] using h

/-- Analytic `q`-Pochhammer evaluation `∏_{n ≥ 0} (1 - q^{2n + 1}) = (q; q^2)_∞` for `‖q‖ < 1`. -/
theorem tprod_one_sub_pow_odd_eq_qPochhammerInf {q : 𝕜} (hq : ‖q‖ < 1) :
    (∏' n : ℕ, (1 - q ^ (2 * n + 1))) = TauCeti.qPochhammerInf q (q ^ 2) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hexp : ∀ n : ℕ, q ^ (2 * (n + 1) + 1) = (q ^ 2) ^ (n + 1) * q := fun n ↦ by
    rw [pow_add, pow_one, pow_mul]
  have hm : Multipliable fun n : ℕ ↦ 1 - q ^ (2 * (n + 1) + 1) :=
    (TauCeti.multipliable_one_sub_pow_mul hq2 q).congr fun n ↦ by rw [hexp n]
  rw [TauCeti.qPochhammerInf_def,
    tprod_eq_zero_mul' (f := fun n : ℕ ↦ 1 - q ^ (2 * n + 1)) hm]
  simp only [mul_zero, zero_add, pow_one]
  exact congrArg ((1 - q) * ·) (tprod_congr fun n ↦ by rw [hexp n])

private theorem multipliable_one_sub_pow_add_two_mul (r : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    Multipliable fun n : ℕ ↦ 1 - q ^ (r + 1 + 2 * n) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hs : Summable fun n : ℕ ↦ ‖-(q ^ (r + 1 + 2 * n))‖ := by
    refine ((summable_geometric_of_lt_one (norm_nonneg (q ^ 2)) hq2).mul_left
      ‖q ^ (r + 1)‖).congr fun n ↦ ?_
    rw [norm_neg, pow_add q (r + 1) (2 * n), norm_mul, pow_mul, norm_pow (q ^ 2) n]
  simpa [sub_eq_add_neg] using multipliable_one_add_of_summable hs

private theorem tprod_one_sub_pow_add_two_mul_ne_zero (r : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    (∏' n : ℕ, (1 - q ^ (r + 1 + 2 * n))) ≠ 0 := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hexp : ∀ n : ℕ, q ^ (r + 1 + 2 * (n + 1)) = (q ^ 2) ^ (n + 1) * q ^ (r + 1) := fun n ↦ by
    rw [pow_add, pow_mul, mul_comm (q ^ (r + 1))]
  have hfac : (1 - q ^ (r + 1)) ≠ 0 := by
    intro h0
    have hlt : ‖q ^ (r + 1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero r)
    rw [(sub_eq_zero.mp h0).symm, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have htail : (∏' n : ℕ, (1 - (q ^ 2) ^ (n + 1) * q ^ (r + 1))) ≠ 0 := by
    refine TauCeti.tprod_one_sub_pow_mul_ne_zero hq2 fun n h0 ↦ ?_
    have heq : (q ^ 2) ^ (n + 1) * q ^ (r + 1) = 1 := (sub_eq_zero.mp h0).symm
    have hlt : ‖q ^ (r + 1 + 2 * (n + 1))‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    rw [hexp n, heq, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have hm : Multipliable fun n : ℕ ↦ 1 - q ^ (r + 1 + 2 * (n + 1)) :=
    (TauCeti.multipliable_one_sub_pow_mul hq2 (q ^ (r + 1))).congr fun n ↦ by rw [hexp n]
  rw [tprod_eq_zero_mul' (f := fun n : ℕ ↦ 1 - q ^ (r + 1 + 2 * n)) hm]
  simp only [mul_zero, add_zero]
  have hcon : (∏' n : ℕ, (1 - q ^ (r + 1 + 2 * (n + 1)))) =
      ∏' n : ℕ, (1 - (q ^ 2) ^ (n + 1) * q ^ (r + 1)) :=
    tprod_congr fun n ↦ by rw [hexp n]
  rw [hcon]
  exact mul_ne_zero hfac htail

/-- Analytic `q`-Pochhammer evaluation `∏_{n ≥ 0} (1 - q^{r + 1 + 2n}) = (q^{r + 1}; q^2)_∞`
for `‖q‖ < 1`. -/
theorem tprod_one_sub_pow_add_two_mul_eq_qPochhammerInf (r : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    (∏' n : ℕ, (1 - q ^ (r + 1 + 2 * n))) = TauCeti.qPochhammerInf (q ^ (r + 1)) (q ^ 2) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hexp : ∀ n : ℕ, q ^ (r + 1 + 2 * (n + 1)) = (q ^ 2) ^ (n + 1) * q ^ (r + 1) := fun n ↦ by
    rw [pow_add, pow_mul, mul_comm (q ^ (r + 1))]
  have hm : Multipliable fun n : ℕ ↦ 1 - q ^ (r + 1 + 2 * (n + 1)) :=
    (TauCeti.multipliable_one_sub_pow_mul hq2 (q ^ (r + 1))).congr fun n ↦ by rw [hexp n]
  rw [TauCeti.qPochhammerInf_def,
    tprod_eq_zero_mul' (f := fun n : ℕ ↦ 1 - q ^ (r + 1 + 2 * n)) hm]
  simp only [mul_zero, add_zero]
  exact congrArg ((1 - q ^ (r + 1)) * ·) (tprod_congr fun n ↦ by rw [hexp n])

/-- **Euler's analytic identity `\eqref{edo}` (`L176`)**: `(-q; q)_∞ * (q; q^2)_∞ = 1` for
`‖q‖ < 1`. -/
theorem qPochhammerInf_neg_mul_qPochhammerInf_sq {q : 𝕜} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf (-q) q * TauCeti.qPochhammerInf q (q ^ 2) = 1 := by
  rw [← tprod_one_add_pow_eq_qPochhammerInf hq, ← tprod_one_sub_pow_odd_eq_qPochhammerInf hq]
  exact TauCeti.tprod_one_add_pow_mul_tprod_one_sub_pow_odd hq

/-- **Euler's analytic identity `\eqref{edo}` (`L176`)**:
`(-q; q)_∞ = (q; q^2)_∞⁻¹` for `‖q‖ < 1`. -/
theorem qPochhammerInf_neg_eq_inv_qPochhammerInf_sq {q : 𝕜} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf (-q) q = (TauCeti.qPochhammerInf q (q ^ 2))⁻¹ :=
  eq_inv_of_mul_eq_one_left (qPochhammerInf_neg_mul_qPochhammerInf_sq hq)

/-- Analytic form of Euler's identity `\eqref{edo}` (`L176`):
`∏_{n ≥ 0} (1 + q^{n + 1}) = (q; q^2)_∞⁻¹` for `‖q‖ < 1`. -/
theorem tprod_one_add_pow_eq_inv_qPochhammerInf {q : 𝕜} (hq : ‖q‖ < 1) :
    (∏' n : ℕ, (1 + q ^ (n + 1))) = (TauCeti.qPochhammerInf q (q ^ 2))⁻¹ := by
  rw [tprod_one_add_pow_eq_qPochhammerInf hq, qPochhammerInf_neg_eq_inv_qPochhammerInf_sq hq]

/-- Summability of `∑_{n ≥ 0} p(n) q^n` for `‖q‖ < 1` (`L151`). -/
theorem summable_card_partition_mul_pow {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ (Fintype.card (Nat.Partition n) : 𝕜) * q ^ n) := by
  simpa only [Combinatorics.weightedPartitionCount_const_one] using
    Combinatorics.summable_weightedPartitionCount_mul_pow
      Combinatorics.hasPolyWeightGrowth_const_one hq

private theorem tprod_inv_one_sub_pow_eq_qPochhammerInf {q : 𝕜} (hq : ‖q‖ < 1) :
    (∏' k : ℕ, ((1 - q ^ (k + 1)) ^ (1 : ℕ))⁻¹) = (TauCeti.qPochhammerInf q q)⁻¹ := by
  have hm : Multipliable fun k : ℕ ↦ 1 - q ^ (k + 1) := by
    simpa using TauCeti.multipliable_one_sub_pow_mul hq (1 : 𝕜)
  have hinv : (∏' k : ℕ, (1 - q ^ (k + 1))⁻¹) = (∏' k : ℕ, (1 - q ^ (k + 1)))⁻¹ :=
    (hm.hasProd.inv₀ (TauCeti.tprod_one_sub_pow_ne_zero hq)).tprod_eq
  have hp : (∏' k : ℕ, (1 - q ^ (k + 1))) = TauCeti.qPochhammerInf q q := by
    rw [TauCeti.qPochhammerInf_def]
    simpa only [mul_one] using TauCeti.tprod_one_sub_pow_mul_eq hq (1 : 𝕜)
  simp_rw [pow_one, hinv, hp]

/-- Section 1 (`L151`): analytic generating function for `p(n)`:
`∑_{n ≥ 0} p(n) q^n = (q; q)_∞⁻¹` for `‖q‖ < 1`. -/
theorem tsum_card_partition_mul_pow_eq {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (Fintype.card (Nat.Partition n) : 𝕜) * q ^ n) =
      (TauCeti.qPochhammerInf q q)⁻¹ := by
  simpa only [Combinatorics.weightedPartitionCount_const_one,
    tprod_inv_one_sub_pow_eq_qPochhammerInf hq] using
    Combinatorics.tsum_weightedPartitionCount_eq_tprod
      Combinatorics.hasPolyWeightGrowth_const_one (𝕜 := 𝕜) hq

private def overpartitionWeight (m : ℕ) : ℕ := oddPartWeight m + 1

private theorem overpartitionWeight_eq (m : ℕ) : overpartitionWeight m = oddPartWeight m + 1 :=
  rfl

private theorem hasPolyWeightGrowth_overpartitionWeight :
    Combinatorics.HasPolyWeightGrowth overpartitionWeight :=
  Combinatorics.hasPolyWeightGrowth_add hasPolyWeightGrowth_oddPartWeight
    Combinatorics.hasPolyWeightGrowth_const_one

private theorem overpartitionCount_eq_weightedPartitionCount (n : ℕ) :
    Nat.Partition.overpartitionCount n =
      Combinatorics.weightedPartitionCount overpartitionWeight n := by
  rw [show overpartitionWeight = fun m ↦ oddPartWeight m + 1 from funext overpartitionWeight_eq,
    Combinatorics.weightedPartitionCount_add, Nat.Partition.overpartitionCount_eq_sum_antidiagonal]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [weightedPartitionCount_oddPartWeight, Combinatorics.weightedPartitionCount_const_one]

/-- Summability of `∑_{n ≥ 0} \overline{p}(n) q^n` for `‖q‖ < 1` (`L151`). -/
theorem summable_overpartitionCount_mul_pow {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ (Nat.Partition.overpartitionCount n : 𝕜) * q ^ n) := by
  simpa only [overpartitionCount_eq_weightedPartitionCount] using
    Combinatorics.summable_weightedPartitionCount_mul_pow
      hasPolyWeightGrowth_overpartitionWeight hq

private theorem tprod_oddPartWeight_eq {q : 𝕜} (hq : ‖q‖ < 1) :
    (∏' k : ℕ, ((1 - q ^ (k + 1)) ^ oddPartWeight (k + 1))⁻¹) =
      (TauCeti.qPochhammerInf q (q ^ 2))⁻¹ := by
  have hinj : Function.Injective (fun n : ℕ ↦ 2 * n) := fun a b h ↦ by dsimp at h; omega
  have heq :
      (∏' n : ℕ, ((1 - q ^ (2 * n + 1)) ^ oddPartWeight (2 * n + 1))⁻¹) =
        ∏' k : ℕ, ((1 - q ^ (k + 1)) ^ oddPartWeight (k + 1))⁻¹ := by
    refine hinj.tprod_eq (f := fun k : ℕ ↦ ((1 - q ^ (k + 1)) ^ oddPartWeight (k + 1))⁻¹) ?_
    intro k hk
    rw [Function.mem_mulSupport] at hk
    by_contra hnot
    apply hk
    have hodd : ¬ Odd (k + 1) := fun ⟨n, hn⟩ ↦ hnot ⟨n, by dsimp; omega⟩
    rw [oddPartWeight, ite_eq_right hodd, pow_zero, inv_one]
  rw [← heq]
  have hodd : ∀ n : ℕ, ((1 - q ^ (2 * n + 1)) ^ oddPartWeight (2 * n + 1))⁻¹ =
      (1 - q ^ (2 * n + 1))⁻¹ := fun n ↦ by
    rw [oddPartWeight, ite_eq_left ⟨n, rfl⟩, pow_one]
  simp_rw [hodd]
  have hinv : (∏' n : ℕ, (1 - q ^ (2 * n + 1))⁻¹) = (∏' n : ℕ, (1 - q ^ (2 * n + 1)))⁻¹ :=
    ((TauCeti.multipliable_one_sub_pow_odd hq).hasProd.inv₀
      (TauCeti.tprod_one_sub_pow_odd_ne_zero hq)).tprod_eq
  rw [hinv, tprod_one_sub_pow_odd_eq_qPochhammerInf hq]

/-- Section 1 (`L151`): analytic generating function for `\overline{p}(n)`:
`∑_{n ≥ 0} \overline{p}(n) q^n = (∏_{n ≥ 0} (1 + q^{n + 1})) * (q; q)_∞⁻¹` for `‖q‖ < 1`. -/
theorem tsum_overpartitionCount_mul_pow_eq {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (Nat.Partition.overpartitionCount n : 𝕜) * q ^ n) =
      (∏' n : ℕ, (1 + q ^ (n + 1))) * (TauCeti.qPochhammerInf q q)⁻¹ := by
  have htsum := Combinatorics.tsum_weightedPartitionCount_eq_tprod
    hasPolyWeightGrowth_overpartitionWeight (𝕜 := 𝕜) hq
  simp_rw [← overpartitionCount_eq_weightedPartitionCount] at htsum
  have hm1 := Combinatorics.multipliable_inv_one_sub_pow hasPolyWeightGrowth_oddPartWeight hq
  have hm2 := Combinatorics.multipliable_inv_one_sub_pow
    Combinatorics.hasPolyWeightGrowth_const_one hq
  have hsplit :
      (∏' k : ℕ, ((1 - q ^ (k + 1)) ^ overpartitionWeight (k + 1))⁻¹) =
        (∏' k : ℕ, ((1 - q ^ (k + 1)) ^ oddPartWeight (k + 1))⁻¹) *
          (∏' k : ℕ, ((1 - q ^ (k + 1)) ^ (1 : ℕ))⁻¹) := by
    rw [← hm1.tprod_mul hm2]
    refine tprod_congr fun k ↦ ?_
    rw [overpartitionWeight_eq, pow_add, mul_inv]
  rw [htsum, hsplit, tprod_oddPartWeight_eq hq, tprod_inv_one_sub_pow_eq_qPochhammerInf hq,
    tprod_one_add_pow_eq_inv_qPochhammerInf hq]

/-- Section 1 (`L151`), `q`-Pochhammer quotient form:
`∑_{n ≥ 0} \overline{p}(n) q^n = (-q; q)_∞ / (q; q)_∞` for `‖q‖ < 1`. -/
theorem tsum_overpartitionCount_mul_pow_eq_div {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (Nat.Partition.overpartitionCount n : 𝕜) * q ^ n) =
      TauCeti.qPochhammerInf (-q) q / TauCeti.qPochhammerInf q q := by
  rw [tsum_overpartitionCount_mul_pow_eq hq, tprod_one_add_pow_eq_qPochhammerInf hq, div_eq_mul_inv]

private theorem tprod_nonOverlinedWeight_eq (r : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    (∏' k : ℕ, ((1 - q ^ (k + 1)) ^ nonOverlinedWeight r (k + 1))⁻¹) =
      (TauCeti.qPochhammerInf (q ^ (r + 1)) (q ^ 2))⁻¹ := by
  have hinj : Function.Injective (fun n : ℕ ↦ r + 2 * n) := fun a b h ↦ by dsimp at h; omega
  have heq :
      (∏' n : ℕ, ((1 - q ^ (r + 2 * n + 1)) ^ nonOverlinedWeight r (r + 2 * n + 1))⁻¹) =
        ∏' k : ℕ, ((1 - q ^ (k + 1)) ^ nonOverlinedWeight r (k + 1))⁻¹ := by
    refine hinj.tprod_eq
      (f := fun k : ℕ ↦ ((1 - q ^ (k + 1)) ^ nonOverlinedWeight r (k + 1))⁻¹) fun k hk ↦ ?_
    rw [Function.mem_mulSupport] at hk
    by_contra hnot
    apply hk
    have hp : ¬ (r < k + 1 ∧ (k + 1) % 2 = (r + 1) % 2) := fun h ↦
      hnot (nonOverlined_pred_iff.mp h)
    rw [nonOverlinedWeight, ite_eq_right hp, pow_zero, inv_one]
  rw [← heq]
  have hcond : ∀ n : ℕ,
      ((1 - q ^ (r + 2 * n + 1)) ^ nonOverlinedWeight r (r + 2 * n + 1))⁻¹ =
        (1 - q ^ (r + 1 + 2 * n))⁻¹ := fun n ↦ by
    have hp : r < r + 2 * n + 1 ∧ (r + 2 * n + 1) % 2 = (r + 1) % 2 := by omega
    rw [nonOverlinedWeight, ite_eq_left hp, pow_one,
      show r + 2 * n + 1 = r + 1 + 2 * n by omega]
  simp_rw [hcond]
  have hinv : (∏' n : ℕ, (1 - q ^ (r + 1 + 2 * n))⁻¹) =
      (∏' n : ℕ, (1 - q ^ (r + 1 + 2 * n)))⁻¹ :=
    ((multipliable_one_sub_pow_add_two_mul r hq).hasProd.inv₀
      (tprod_one_sub_pow_add_two_mul_ne_zero r hq)).tprod_eq
  rw [hinv, tprod_one_sub_pow_add_two_mul_eq_qPochhammerInf r hq]

/-- Summability of `∑_{n ≥ 0} \overline{p}_r(n) q^n` for `‖q‖ < 1`. -/
theorem summable_restrictedOverpartitionCount_mul_pow (r : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ (restrictedOverpartitionCount r n : 𝕜) * q ^ n) := by
  simpa only [weightedPartitionCount_mexWeight_eq] using
    Combinatorics.summable_weightedPartitionCount_mul_pow (hasPolyWeightGrowth_mexWeight r) hq

/-- Analytic infinite product for `\overline{p}_r(n)` on `‖q‖ < 1`:
`∑_{n ≥ 0} \overline{p}_r(n) q^n = ((q; q^2)_∞ (q^{r + 1}; q^2)_∞)⁻¹`. -/
theorem tsum_restrictedOverpartitionCount_mul_pow_eq (r : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (restrictedOverpartitionCount r n : 𝕜) * q ^ n) =
      (TauCeti.qPochhammerInf q (q ^ 2) * TauCeti.qPochhammerInf (q ^ (r + 1)) (q ^ 2))⁻¹ := by
  have htsum := Combinatorics.tsum_weightedPartitionCount_eq_tprod
    (hasPolyWeightGrowth_mexWeight r) (𝕜 := 𝕜) hq
  simp_rw [weightedPartitionCount_mexWeight_eq] at htsum
  have hm1 := Combinatorics.multipliable_inv_one_sub_pow hasPolyWeightGrowth_oddPartWeight hq
  have hm2 := Combinatorics.multipliable_inv_one_sub_pow
    (hasPolyWeightGrowth_nonOverlinedWeight r) hq
  have hsplit :
      (∏' k : ℕ, ((1 - q ^ (k + 1)) ^ mexWeight r (k + 1))⁻¹) =
        (∏' k : ℕ, ((1 - q ^ (k + 1)) ^ oddPartWeight (k + 1))⁻¹) *
          (∏' k : ℕ, ((1 - q ^ (k + 1)) ^ nonOverlinedWeight r (k + 1))⁻¹) := by
    rw [← hm1.tprod_mul hm2]
    refine tprod_congr fun k ↦ ?_
    rw [mexWeight_eq_add, pow_add, mul_inv]
  rw [htsum, hsplit, tprod_oddPartWeight_eq hq, tprod_nonOverlinedWeight_eq r hq, mul_inv,
    mul_comm]

/-- Summability of `∑_{n ≥ 0} p_r^{\mathrm{mex}}(n) q^n` for `r ≥ 1` and `‖q‖ < 1`. -/
theorem summable_mexPartitionCount_mul_pow {r : ℕ} (hr : 1 ≤ r) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ (mexPartitionCount r n : 𝕜) * q ^ n) := by
  simpa only [mexPartitionCount_eq_weightedPartitionCount hr] using
    Combinatorics.summable_weightedPartitionCount_mul_pow (hasPolyWeightGrowth_mexWeight r) hq

/-- **Theorem `\ref{thm:kre_genfn}` (`L113-117`)**, analytic form over any complete normed field
`𝕜` for `r ≥ 1` and `‖q‖ < 1`:
`∑_{n ≥ 0} p_r^{\mathrm{mex}}(n) q^n = ((q; q^2)_∞ (q^{r + 1}; q^2)_∞)⁻¹`. -/
theorem tsum_mexPartitionCount_mul_pow_eq {r : ℕ} (hr : 1 ≤ r) {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (mexPartitionCount r n : 𝕜) * q ^ n) =
      (TauCeti.qPochhammerInf q (q ^ 2) * TauCeti.qPochhammerInf (q ^ (r + 1)) (q ^ 2))⁻¹ := by
  simp_rw [← restrictedOverpartitionCount_eq_mexPartitionCount hr]
  exact tsum_restrictedOverpartitionCount_mul_pow_eq r hq

/-- **Theorem `\ref{mexseqover}` (`L244-246`)**, analytic form on `‖q‖ < 1`:
`∑_{n ≥ 0} p_r^{\mathrm{mex}}(n) q^n = (∏_{n ≥ 0} (1 + q^{n + 1})) * (q^{r + 1}; q^2)_∞⁻¹`. -/
theorem tsum_mexPartitionCount_mul_pow_eq_overpartition_prod {r : ℕ} (hr : 1 ≤ r) {q : 𝕜}
    (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (mexPartitionCount r n : 𝕜) * q ^ n) =
      (∏' n : ℕ, (1 + q ^ (n + 1))) * (TauCeti.qPochhammerInf (q ^ (r + 1)) (q ^ 2))⁻¹ := by
  rw [tsum_mexPartitionCount_mul_pow_eq hr hq, mul_inv,
    ← tprod_one_add_pow_eq_inv_qPochhammerInf hq]

/-- Analytic `q`-Pochhammer quotient form of `Theorem \ref{mexseqover}` (`L245`):
`∑_{n ≥ 0} p_r^{\mathrm{mex}}(n) q^n = (-q; q)_∞ / (q^{r + 1}; q^2)_∞` for `r ≥ 1` and `‖q‖ < 1`. -/
theorem tsum_mexPartitionCount_mul_pow_eq_qPochhammerInf_div {r : ℕ} (hr : 1 ≤ r) {q : 𝕜}
    (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (mexPartitionCount r n : 𝕜) * q ^ n) =
      TauCeti.qPochhammerInf (-q) q / TauCeti.qPochhammerInf (q ^ (r + 1)) (q ^ 2) := by
  rw [tsum_mexPartitionCount_mul_pow_eq_overpartition_prod hr hq,
    tprod_one_add_pow_eq_qPochhammerInf hq, div_eq_mul_inv]

end NormedField

/-- Real-variable specialization of `Theorem \ref{thm:kre_genfn}` (`L113-117`) for `|q| < 1`. -/
theorem tsum_real_mexPartitionCount_mul_pow_eq {r : ℕ} (hr : 1 ≤ r) {q : ℝ} (hq : |q| < 1) :
    (∑' n : ℕ, (mexPartitionCount r n : ℝ) * q ^ n) =
      (TauCeti.qPochhammerInf q (q ^ 2) * TauCeti.qPochhammerInf (q ^ (r + 1)) (q ^ 2))⁻¹ :=
  tsum_mexPartitionCount_mul_pow_eq hr (by rwa [Real.norm_eq_abs])

end Analytic

end Papers.arxiv_2505_22588
