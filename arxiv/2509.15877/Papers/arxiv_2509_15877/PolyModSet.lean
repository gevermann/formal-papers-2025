module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josef Dick, Friedrich Pillichshammer, "The
   star discrepancy of a union of randomly digitally shifted Korobov polynomial lattice point
   sets depends polynomially on the dimension", arXiv:2509.15877 (v2),
   https://arxiv.org/abs/2509.15877, DOI: https://doi.org/10.1016/j.jco.2026.102032. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.HarmonicAnalysis.DyadicHaar.Basic
public import PaperLib.NumberTheory.FunctionField.LaurentInf
public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.PolynomialLattice

import Mathlib.Data.Nat.Bitwise

/-!
# Bounded-Degree Polynomial Set $G_m$, Dyadic Bijection, and Laurent Truncation $\nu_m$

This module formalizes the polynomial, measure-theoretic, and formal Laurent series foundations
over $\mathbb{Z}_2[x]$ (`Polynomial (ZMod 2)`) used for base-$2$ Korobov polynomial lattice point
sets:

1. **Discrete measurable structure and bounded-degree polynomial set $G_m$**: equips
   `Polynomial (ZMod 2)` with the scoped discrete $\sigma$-algebra so
   `ProbabilityTheory.uniformOn` applies directly to `polyModSet m`
   ($G_m = \{q \in \mathbb{Z}_2[x] : \deg(q) < m\}$), and proves expectation and integrability
   formulas under uniform sampling on $G_m$.
2. **Dyadic integer-polynomial bijection and XOR linearity**: establishes the bijection
   `finEquivPolyModSet m : Fin (2 ^ m) ≃ polyModSet m` between $\{0, \dots, 2^m - 1\}$ and $G_m$,
   proves the summation transfer `sum_polyModSet_eq_sum_range`, and proves bitwise XOR linearity
   `natToPoly_xor` of `QMC.natToPoly 2 m`.
3. **Formal Laurent truncation $\nu_m : \mathbb{Z}_2((x^{-1})) \to [0, 1)$**: defines
   `laurentTruncate m` directly on `LaurentSeries (ZMod 2)` and bridges rational functions embedded
   via `RatFunc.toLaurentInf (ZMod 2)` to `QMC.laurentCoeff` and `QMC.laurentToReal`.

## Main declarations

- `Papers.«arxiv-2509.15877».instMeasurableSpacePolyZModTwo`,
  `Papers.«arxiv-2509.15877».instMeasurableSingletonClassPolyZModTwo`,
  `Papers.«arxiv-2509.15877».measurable_of_polyZModTwo`: scoped discrete measurable structure on
  `Polynomial (ZMod 2)`.
- `Papers.«arxiv-2509.15877».polyModSet`, `Papers.«arxiv-2509.15877».mem_polyModSet_iff`,
  `Papers.«arxiv-2509.15877».mem_polyModSet_iff_natDegree_lt`,
  `Papers.«arxiv-2509.15877».card_polyModSet`, `Papers.«arxiv-2509.15877».mod_mem_polyModSet`,
  `Papers.«arxiv-2509.15877».integrable_uniformOn_polyModSet`,
  `Papers.«arxiv-2509.15877».integral_uniformOn_polyModSet`: the finite polynomial set $G_m$ and
  expectation under `ProbabilityTheory.uniformOn`.
- `Papers.«arxiv-2509.15877».polyToNat`, `Papers.«arxiv-2509.15877».finEquivPolyModSet`,
  `Papers.«arxiv-2509.15877».sum_polyModSet_eq_sum_range`,
  `Papers.«arxiv-2509.15877».digit_two_xor`, `Papers.«arxiv-2509.15877».natToPoly_xor`: dyadic
  integer-polynomial bijection and XOR linearity.
- `Papers.«arxiv-2509.15877».laurentTruncate`,
  `Papers.«arxiv-2509.15877».coeff_toLaurentInf_div_eq_laurentCoeff`,
  `Papers.«arxiv-2509.15877».laurentTruncate_toLaurentInf_div`: formal Laurent truncation $\nu_m$ on
  $\mathbb{Z}_2((x^{-1}))$ and rational-function bridge.

## Source correspondence

Anchored to Josef Dick and Friedrich Pillichshammer, *"The star discrepancy of a union of
randomly digitally shifted Korobov polynomial lattice point sets depends polynomially on the
dimension"*, `arXiv:2509.15877v2` (`Lat_Star_Dis_acc.tex`):

- Section 1.1 (`Notation`): `polyModSet`, `polyToNat`, `finEquivPolyModSet`,
  `natToPoly_xor`, `laurentTruncate`, `coeff_toLaurentInf_div_eq_laurentCoeff`,
  `laurentTruncate_toLaurentInf_div`.
- Section 2.3 (`\label{sec:main}`, Lemma 2.4 `\label{lem_EDelta}`):
  `integral_uniformOn_polyModSet`.
- Section 2.4 (`\label{sec:main2}`, Lemma 2.7 `\label{lem_Kp}`):
  `sum_polyModSet_eq_sum_range`.
-/

public section

namespace Papers.arxiv_2509_15877

open MeasureTheory ProbabilityTheory Set Polynomial
open scoped BigOperators ENNReal Polynomial

/-! ### 1. Discrete Measurable Structure on `(ZMod 2)[X]` and Polynomial Set $G_m$ -/

/-- Scoped discrete measurable-space structure on `Polynomial (ZMod 2)`, equipping the countable
polynomial ring $\mathbb{Z}_2[x]$ with all subsets measurable so finite uniform distributions
(`ProbabilityTheory.uniformOn`) apply directly without auxiliary measurable-space binders. -/
scoped instance instMeasurableSpacePolyZModTwo :
    MeasurableSpace (Polynomial (ZMod 2)) := ⊤

/-- Every singleton in `Polynomial (ZMod 2)` is measurable under the scoped discrete
$\sigma$-algebra. -/
scoped instance instMeasurableSingletonClassPolyZModTwo :
    MeasurableSingletonClass (Polynomial (ZMod 2)) :=
  ⟨fun _ ↦ trivial⟩

/-- Every function out of `Polynomial (ZMod 2)` is measurable under the scoped discrete
$\sigma$-algebra. -/
theorem measurable_of_polyZModTwo {α : Type*} [MeasurableSpace α]
    (f : Polynomial (ZMod 2) → α) : Measurable f :=
  fun _ _ ↦ trivial

/-- The finite set $G_m = \{q \in \mathbb{Z}_2[x] : \deg(q) < m\}$ of polynomials over `ZMod 2` of
degree strictly less than $m$, realized as the image of `(Fin m → ZMod 2)` under
`Polynomial.ofFn m`. For $m = 0$, $G_0 = \{0\}$. -/
noncomputable def polyModSet (m : ℕ) : Finset (Polynomial (ZMod 2)) :=
  (Finset.univ : Finset (Fin m → ZMod 2)).image (Polynomial.ofFn m)

/-- Definitional formula for `polyModSet`. -/
theorem polyModSet_def (m : ℕ) :
    polyModSet m = (Finset.univ : Finset (Fin m → ZMod 2)).image (Polynomial.ofFn m) := by
  rw [polyModSet]

/-- A polynomial $q \in \mathbb{Z}_2[x]$ belongs to `polyModSet m` if and only if
$\deg(q) < m$ in `WithBot ℕ` (including the convention $\deg(0) = \bot < m$ for all $m \ge 0$). -/
@[simp, grind =]
theorem mem_polyModSet_iff {m : ℕ} {q : Polynomial (ZMod 2)} :
    q ∈ polyModSet m ↔ q.degree < (m : WithBot ℕ) := by
  rw [polyModSet_def, Finset.mem_image]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · constructor
    · rintro ⟨v, -, rfl⟩
      have hv : v = 0 := Subsingleton.elim v 0
      rw [hv, Polynomial.ofFn_zero, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe 0
    · intro hdeg
      have hq0 : q = 0 := Polynomial.degree_eq_bot.mp (WithBot.lt_coe_bot.mp hdeg)
      exact ⟨0, Finset.mem_univ _, (Polynomial.ofFn_zero 0).trans hq0.symm⟩
  · constructor
    · rintro ⟨v, -, rfl⟩
      rcases eq_or_ne (Polynomial.ofFn m v) 0 with h0 | hne
      · rw [h0, Polynomial.degree_zero]
        exact WithBot.bot_lt_coe m
      · rw [Polynomial.degree_eq_natDegree hne, Nat.cast_lt]
        exact Polynomial.ofFn_natDegree_lt hm v
    · intro hdeg
      rcases eq_or_ne q 0 with rfl | hq
      · exact ⟨0, Finset.mem_univ _, Polynomial.ofFn_zero m⟩
      · rw [Polynomial.degree_eq_natDegree hq, Nat.cast_lt] at hdeg
        exact ⟨Polynomial.toFn m q, Finset.mem_univ _,
          Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt hdeg⟩

/-- For $m \ge 1$, membership in `polyModSet m` is equivalent to `q.natDegree < m`. -/
theorem mem_polyModSet_iff_natDegree_lt {m : ℕ} (hm : 1 ≤ m) {q : Polynomial (ZMod 2)} :
    q ∈ polyModSet m ↔ q.natDegree < m := by
  rw [mem_polyModSet_iff]
  rcases eq_or_ne q 0 with rfl | hq
  · simp only [Polynomial.degree_zero, Polynomial.natDegree_zero]
    exact ⟨fun _ ↦ by omega, fun _ ↦ WithBot.bot_lt_coe m⟩
  · rw [Polynomial.degree_eq_natDegree hq, Nat.cast_lt]

/-- The polynomial set $G_m$ has cardinality $2^m$. -/
theorem card_polyModSet (m : ℕ) : (polyModSet m).card = 2 ^ m := by
  rw [polyModSet_def, Finset.card_image_of_injective _ (Polynomial.injective_ofFn m),
    Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- The zero polynomial belongs to $G_m$ for every $m \in \mathbb{N}$. -/
theorem zero_mem_polyModSet (m : ℕ) : 0 ∈ polyModSet m := by
  rw [mem_polyModSet_iff, Polynomial.degree_zero]
  exact WithBot.bot_lt_coe m

/-- The polynomial set $G_m$ is nonempty for every $m \in \mathbb{N}$. -/
theorem polyModSet_nonempty (m : ℕ) : (polyModSet m).Nonempty :=
  ⟨0, zero_mem_polyModSet m⟩

/-- Euclidean remainder modulo any nonzero polynomial $p \in \mathbb{Z}_2[x]$ of degree $m$ lies in
`polyModSet m`. -/
theorem mod_mem_polyModSet {m : ℕ} {p : Polynomial (ZMod 2)} (hp : p ≠ 0)
    (hp_deg : p.natDegree = m) (A : Polynomial (ZMod 2)) :
    A % p ∈ polyModSet m := by
  rw [mem_polyModSet_iff, ← hp_deg, ← Polynomial.degree_eq_natDegree hp]
  exact EuclideanDomain.mod_lt A hp

/-- Restriction of the counting measure on `Polynomial (ZMod 2)` to a finite set `s` decomposes as
the finite sum of Dirac point masses over `s`. -/
private lemma count_restrict_finset_eq_sum_dirac (s : Finset (Polynomial (ZMod 2))) :
    Measure.count.restrict (s : Set (Polynomial (ZMod 2))) = ∑ r ∈ s, Measure.dirac r := by
  classical
  ext t -
  have ht : MeasurableSet t := by trivial
  have hsum_apply : (∑ r ∈ s, Measure.dirac r) t = ∑ r ∈ s, Measure.dirac r t := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s' ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]
  rw [Measure.restrict_apply ht, hsum_apply]
  have hinter : t ∩ (s : Set (Polynomial (ZMod 2))) = ((s.filter (· ∈ t)) : Set _) := by
    ext x
    simp [and_comm]
  rw [hinter, Measure.count_apply_finset, Finset.card_filter]
  simp only [Measure.dirac_apply' _ ht, Set.indicator_apply, Pi.one_apply, Nat.cast_sum,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/-- The uniform measure `ProbabilityTheory.uniformOn (polyModSet m)` is a probability measure for
every $m \in \mathbb{N}$. -/
theorem isProbabilityMeasure_uniformOn_polyModSet (m : ℕ) :
    IsProbabilityMeasure
      (ProbabilityTheory.uniformOn (polyModSet m : Set (Polynomial (ZMod 2)))) :=
  ProbabilityTheory.isProbabilityMeasure_uniformOn (polyModSet m).finite_toSet
    (Finset.coe_nonempty.mpr (polyModSet_nonempty m))

/-- Decomposition of `ProbabilityTheory.uniformOn (polyModSet m)` as $2^{-m}$ times the sum of
Dirac point masses over `polyModSet m`. -/
private lemma uniformOn_polyModSet_eq_smul_sum_dirac (m : ℕ) :
    ProbabilityTheory.uniformOn (polyModSet m : Set (Polynomial (ZMod 2))) =
      (((2 ^ m : ℕ) : ℝ≥0∞))⁻¹ • ∑ r ∈ polyModSet m, Measure.dirac r := by
  ext t -
  have ht : MeasurableSet t := by trivial
  rw [ProbabilityTheory.uniformOn, ProbabilityTheory.cond_apply (polyModSet m).measurableSet,
    Measure.count_apply_finset, card_polyModSet, smul_apply,
    ← count_restrict_finset_eq_sum_dirac, Measure.restrict_apply ht, Set.inter_comm]
  rfl

/-- Every real-valued function on `Polynomial (ZMod 2)` is integrable with respect to
`ProbabilityTheory.uniformOn (polyModSet m)`. -/
theorem integrable_uniformOn_polyModSet_self (m : ℕ) (f : Polynomial (ZMod 2) → ℝ) :
    Integrable f (ProbabilityTheory.uniformOn (polyModSet m : Set (Polynomial (ZMod 2)))) := by
  have hsum : Integrable f (∑ r ∈ polyModSet m, Measure.dirac r) :=
    integrable_finsetSum_measure.mpr fun r _ ↦
      integrable_dirac (by simp only [eNorm_lt_top])
  rw [uniformOn_polyModSet_eq_smul_sum_dirac]
  exact hsum.smul_measure (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (by positivity)))

/-- Expectation of any function $f : \mathbb{Z}_2[x] \to \mathbb{R}$ directly with respect to
`ProbabilityTheory.uniformOn (polyModSet m)`. -/
theorem integral_uniformOn_polyModSet_self (m : ℕ) (f : Polynomial (ZMod 2) → ℝ) :
    ∫ r, f r ∂(ProbabilityTheory.uniformOn (polyModSet m : Set (Polynomial (ZMod 2)))) =
      (1 / (2 : ℝ) ^ m) * ∑ r ∈ polyModSet m, f r := by
  have hmeas : Measurable f := measurable_of_polyZModTwo f
  have hdirac : ∀ r ∈ polyModSet m, Integrable f (Measure.dirac r) := fun r _ ↦
    integrable_dirac (by simp only [eNorm_lt_top])
  rw [uniformOn_polyModSet_eq_smul_sum_dirac, integral_smul_measure,
    integral_finsetSum_measure hdirac]
  simp only [integral_dirac' f _ hmeas.stronglyMeasurable, ENNReal.toReal_inv,
    Nat.cast_pow, Nat.cast_ofNat, ENNReal.toReal_pow, ENNReal.toReal_ofNat, smul_eq_mul, one_div]

/-- If $q : \Omega \to \mathbb{Z}_2[x]$ is an a.e.-measurable random polynomial with pushforward
law `ProbabilityTheory.uniformOn (polyModSet m)`, then `ω ↦ f (q ω)` is integrable for every
$f : \mathbb{Z}_2[x] \to \mathbb{R}$. -/
theorem integrable_uniformOn_polyModSet {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m : ℕ} {q : Ω → Polynomial (ZMod 2)} (hq : AEMeasurable q μ)
    (hmap :
      Measure.map q μ = ProbabilityTheory.uniformOn (polyModSet m : Set (Polynomial (ZMod 2))))
    (f : Polynomial (ZMod 2) → ℝ) :
    Integrable (fun ω ↦ f (q ω)) μ := by
  have hf : Measurable f := measurable_of_polyZModTwo f
  have hint : Integrable f (Measure.map q μ) := by
    rw [hmap]
    exact integrable_uniformOn_polyModSet_self m f
  exact (integrable_map_measure hf.aestronglyMeasurable hq).mp hint

/-- Expectation under a uniformly distributed random polynomial $q \in G_m$: if $q : \Omega \to
\mathbb{Z}_2[x]$ has law `ProbabilityTheory.uniformOn (polyModSet m)`, then
$\int_\Omega f(q(\omega)) \, \mathrm{d}\mu(\omega) = 2^{-m} \sum_{r \in G_m} f(r)$. -/
theorem integral_uniformOn_polyModSet {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m : ℕ} {q : Ω → Polynomial (ZMod 2)} (hq : AEMeasurable q μ)
    (hmap :
      Measure.map q μ = ProbabilityTheory.uniformOn (polyModSet m : Set (Polynomial (ZMod 2))))
    (f : Polynomial (ZMod 2) → ℝ) :
    ∫ ω, f (q ω) ∂μ = (1 / (2 : ℝ) ^ m) * ∑ r ∈ polyModSet m, f r := by
  have hf : Measurable f := measurable_of_polyZModTwo f
  rw [← integral_map hq hf.aestronglyMeasurable, hmap, integral_uniformOn_polyModSet_self]

/-! ### 2. Dyadic Integer-Polynomial Bijection and Bitwise XOR Linearity -/

/-- For every $m, n \in \mathbb{N}$, the base-$2$ truncated polynomial `QMC.natToPoly 2 m n`
belongs to `polyModSet m`. -/
theorem natToPoly_mem_polyModSet (m n : ℕ) : QMC.natToPoly 2 m n ∈ polyModSet m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h0 : QMC.natToPoly 2 0 n = 0 := by
      ext r
      rw [QMC.coeff_natToPoly, Polynomial.coeff_zero, ite_eq_right_iff.mpr (by omega)]
    rw [h0]
    exact zero_mem_polyModSet 0
  · exact (mem_polyModSet_iff_natDegree_lt hm).mpr (QMC.natDegree_natToPoly_lt hm)

/-- Dyadic evaluation map sending a polynomial $q(x) = \sum_i q_i x^i \in \mathbb{Z}_2[x]$ to the
non-negative integer $\sum_{i = 0}^{m - 1} q_i 2^i < 2^m$. -/
def polyToNat (m : ℕ) (q : Polynomial (ZMod 2)) : ℕ :=
  ∑ i ∈ Finset.range m, (q.coeff i).val * 2 ^ i

/-- Definitional formula for `polyToNat`. -/
theorem polyToNat_def (m : ℕ) (q : Polynomial (ZMod 2)) :
    polyToNat m q = ∑ i ∈ Finset.range m, (q.coeff i).val * 2 ^ i := by
  rw [polyToNat]

@[simp, grind =]
theorem polyToNat_zero (m : ℕ) : polyToNat m 0 = 0 := by
  simp [polyToNat_def]

/-- For every $m \in \mathbb{N}$ and $q \in \mathbb{Z}_2[x]$, `polyToNat m q < 2 ^ m`. -/
theorem polyToNat_lt (m : ℕ) (q : Polynomial (ZMod 2)) : polyToNat m q < 2 ^ m := by
  rw [polyToNat_def]
  exact QMC.sum_lt_pow_of_digits_lt (by omega : 0 < 2) fun i _ ↦ ZMod.val_lt (q.coeff i)

/-- Left inverse on $G_m$: `QMC.natToPoly 2 m (polyToNat m q) = q` for every $q \in G_m$. -/
theorem natToPoly_polyToNat {m : ℕ} {q : Polynomial (ZMod 2)} (hq : q ∈ polyModSet m) :
    QMC.natToPoly 2 m (polyToNat m q) = q := by
  ext r
  rw [QMC.coeff_natToPoly]
  split_ifs with hr
  · rw [polyToNat_def,
      QMC.digit_sum_mul_pow (by omega : 0 < 2) (fun i _ ↦ ZMod.val_lt (q.coeff i)) hr,
      ZMod.natCast_zmod_val]
  · symm
    refine Polynomial.coeff_eq_zero_of_degree_lt ?_
    exact (mem_polyModSet_iff.mp hq).trans_le (Nat.cast_le.mpr (by omega))

/-- Right inverse on $\{0, \dots, 2^m - 1\}$: `polyToNat m (QMC.natToPoly 2 m n) = n` for all
$n < 2^m$. -/
theorem polyToNat_natToPoly {m n : ℕ} (hn : n < 2 ^ m) :
    polyToNat m (QMC.natToPoly 2 m n) = n := by
  rw [polyToNat_def]
  have hcongr : ∑ i ∈ Finset.range m, ((QMC.natToPoly 2 m n).coeff i).val * 2 ^ i =
      ∑ i ∈ Finset.range m, QMC.digit 2 n i * 2 ^ i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [QMC.coeff_natToPoly, ite_eq_left_iff.mpr (fun h ↦ absurd hi h), ZMod.val_natCast,
      Nat.mod_eq_of_lt (QMC.digit_lt (by omega) n i)]
  rw [hcongr]
  exact QMC.sum_digit_mul_pow (by omega : 1 < 2) hn

/-- Canonical dyadic bijection between `Fin (2 ^ m)` ($\{0, \dots, 2^m - 1\}$) and the polynomial
set `polyModSet m` ($G_m$). -/
noncomputable def finEquivPolyModSet (m : ℕ) : Fin (2 ^ m) ≃ polyModSet m where
  toFun r := ⟨QMC.natToPoly 2 m r.1, natToPoly_mem_polyModSet m r.1⟩
  invFun q := ⟨polyToNat m q.1, polyToNat_lt m q.1⟩
  left_inv r := Fin.ext (polyToNat_natToPoly r.2)
  right_inv q := Subtype.ext (natToPoly_polyToNat q.2)

@[simp, grind =]
theorem finEquivPolyModSet_apply (m : ℕ) (r : Fin (2 ^ m)) :
    finEquivPolyModSet m r = ⟨QMC.natToPoly 2 m r.1, natToPoly_mem_polyModSet m r.1⟩ := by
  rw [finEquivPolyModSet]; rfl

@[simp, grind =]
theorem finEquivPolyModSet_symm_apply (m : ℕ) (q : polyModSet m) :
    (finEquivPolyModSet m).symm q = ⟨polyToNat m q.1, polyToNat_lt m q.1⟩ := by
  rw [finEquivPolyModSet]; rfl

/-- Summing any function over $G_m$ (`polyModSet m`) coincides with summing over integers
$r \in \{0, \dots, 2^m - 1\}$ via `QMC.natToPoly 2 m r`. -/
theorem sum_polyModSet_eq_sum_range {M : Type*} [AddCommMonoid M] (m : ℕ)
    (g : Polynomial (ZMod 2) → M) :
    ∑ q ∈ polyModSet m, g q = ∑ r ∈ Finset.range (2 ^ m), g (QMC.natToPoly 2 m r) := by
  calc ∑ q ∈ polyModSet m, g q
      = ∑ q : polyModSet m, g q.1 := (Finset.sum_coe_sort (polyModSet m) g).symm
    _ = ∑ r : Fin (2 ^ m), g (finEquivPolyModSet m r).1 :=
        ((finEquivPolyModSet m).sum_comp (fun q : polyModSet m ↦ g q.1)).symm
    _ = ∑ r : Fin (2 ^ m), g (QMC.natToPoly 2 m r.1) := by simp
    _ = ∑ r ∈ Finset.range (2 ^ m), g (QMC.natToPoly 2 m r) :=
        Fin.sum_univ_eq_sum_range (fun r ↦ g (QMC.natToPoly 2 m r)) (2 ^ m)

/-- Base-$2$ digits of `Nat.xor a b` add modulo $2$ coordinatewise. -/
theorem digit_two_xor (a b r : ℕ) :
    QMC.digit 2 (Nat.xor a b) r = (QMC.digit 2 a r + QMC.digit 2 b r) % 2 := by
  change QMC.digit 2 (a ^^^ b) r = (QMC.digit 2 a r + QMC.digit 2 b r) % 2
  rw [QMC.digit_def, QMC.digit_def, QMC.digit_def, ← Nat.shiftRight_eq_div_pow,
    ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_xor_distrib,
    Nat.xor_mod_two_eq, Nat.add_mod]

/-- Bitwise XOR of natural numbers corresponds to polynomial addition in $\mathbb{Z}_2[x]$ under
`QMC.natToPoly 2 m`. -/
theorem natToPoly_xor (m a b : ℕ) :
    QMC.natToPoly 2 m (Nat.xor a b) = QMC.natToPoly 2 m a + QMC.natToPoly 2 m b := by
  ext r
  rw [Polynomial.coeff_add, QMC.coeff_natToPoly, QMC.coeff_natToPoly, QMC.coeff_natToPoly]
  split_ifs with hr
  · rw [digit_two_xor, ZMod.natCast_mod, Nat.cast_add]
  · simp

/-! ### 3. Formal Laurent Truncation $\nu_m : \mathbb{Z}_2((x^{-1})) \to [0, 1)$ -/

/-- The formal Laurent truncation map $\nu_m : \mathbb{Z}_2((x^{-1})) \to [0, 1)$ sending a formal
Laurent series $L(x) = \sum_{\ell = w}^{-\infty} a_\ell x^\ell$ (with uniformizer $x^{-1}$, so
$a_{-\ell} = L.\mathrm{coeff}\,\ell$) to $\sum_{\ell = 1}^m a_{-\ell} 2^{-\ell}$. -/
noncomputable def laurentTruncate (m : ℕ) (L : LaurentSeries (ZMod 2)) : ℝ :=
  ∑ r ∈ Finset.range m, ((L.coeff ((r : ℤ) + 1)).val : ℝ) / (2 : ℝ) ^ (r + 1)

/-- Definitional formula for `laurentTruncate`. -/
theorem laurentTruncate_def (m : ℕ) (L : LaurentSeries (ZMod 2)) :
    laurentTruncate m L =
      ∑ r ∈ Finset.range m, ((L.coeff ((r : ℤ) + 1)).val : ℝ) / (2 : ℝ) ^ (r + 1) := by
  rw [laurentTruncate]

@[simp, grind =]
theorem laurentTruncate_zero (m : ℕ) : laurentTruncate m 0 = 0 := by
  simp [laurentTruncate_def]

/-- For every $m \in \mathbb{N}$ and $L \in \mathbb{Z}_2((x^{-1}))$,
$\nu_m(L) \in [0, 1)$. -/
theorem laurentTruncate_mem_Ico (m : ℕ) (L : LaurentSeries (ZMod 2)) :
    laurentTruncate m L ∈ Set.Ico (0 : ℝ) 1 := by
  rw [laurentTruncate_def]
  exact QMC.sum_b_adic_mem_Ico (by omega : 1 < 2)
    (fun r ↦ (L.coeff ((r : ℤ) + 1)).val) (fun r _ ↦ ZMod.val_lt _)

/-- Exact dyadic digit recovery for `laurentTruncate`: the $a$-th fractional base-$2$ digit of
$\nu_m(L)$ equals `(L.coeff (a + 1)).val` for $a < m$, and $0$ for $a \ge m$. -/
theorem realDigit_laurentTruncate (m : ℕ) (L : LaurentSeries (ZMod 2)) (a : ℕ) :
    QMC.realDigit 2 (laurentTruncate m L) a =
      if a < m then (L.coeff ((a : ℤ) + 1)).val else 0 := by
  let ξ : ℕ → ℕ := fun r ↦ if r < m then (L.coeff ((r : ℤ) + 1)).val else 0
  have hsum : laurentTruncate m L = ∑ r ∈ Finset.range m, (ξ r : ℝ) / (2 : ℝ) ^ (r + 1) := by
    rw [laurentTruncate_def]
    exact Finset.sum_congr rfl fun r hr ↦ by simp [ξ, Finset.mem_range.mp hr]
  rw [hsum]
  exact QMC.realDigit_sum_b_adic (by omega : 1 < 2) ξ
    (fun r hr ↦ by
      dsimp only [ξ]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hr h]
      exact ZMod.val_lt _)
    (fun r hr ↦ by simp [ξ, Nat.not_lt_of_ge hr]) a

/-- Adding an embedded polynomial $B \in \mathbb{Z}_2[x]$ in $\mathbb{Z}_2((x^{-1}))$ leaves the
negative-power truncation $\nu_m$ unchanged. -/
theorem laurentTruncate_add_toLaurentInf_poly (m : ℕ) (L : LaurentSeries (ZMod 2))
    (B : Polynomial (ZMod 2)) :
    laurentTruncate m
        (L + RatFunc.toLaurentInf (ZMod 2)
          (algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) B)) =
      laurentTruncate m L := by
  rw [laurentTruncate_def, laurentTruncate_def]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [HahnSeries.coeff_add, RatFunc.coeff_toLaurentInf_poly, ite_eq_right_iff.mpr (by omega),
    add_zero]

/-- Exact rational-to-Laurent coefficient bridge: for $p \neq 0$ in $\mathbb{Z}_2[x]$ and any
$\ell \ge 1$, the $\ell$-th formal Laurent coefficient at infinity of $A(x) / p(x)$ under
`RatFunc.toLaurentInf (ZMod 2)` equals `QMC.laurentCoeff p A ℓ`. -/
theorem coeff_toLaurentInf_div_eq_laurentCoeff {p A : Polynomial (ZMod 2)} (hp : p ≠ 0)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (RatFunc.toLaurentInf (ZMod 2)
        (algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) A /
          algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) p)).coeff (ℓ : ℤ) =
      QMC.laurentCoeff p A ℓ := by
  let Q := (A * Polynomial.X ^ ℓ) / p
  let R := (A * Polynomial.X ^ ℓ) % p
  have hdiv : p * Q + R = A * Polynomial.X ^ ℓ :=
    EuclideanDomain.div_add_mod (A * Polynomial.X ^ ℓ) p
  have hp_rf : algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) p ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial (ZMod 2)) (RatFunc (ZMod 2)))).mpr hp
  have hX_rf : (RatFunc.X : RatFunc (ZMod 2)) ^ ℓ ≠ 0 := pow_ne_zero ℓ RatFunc.X_ne_zero
  have hrf_eq :
      algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) A /
          algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) p =
        algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) Q * ((RatFunc.X)⁻¹ ^ ℓ) +
          algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) R /
            (algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) p * (RatFunc.X) ^ ℓ) := by
    have hmap := congrArg (algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2))) hdiv.symm
    rw [map_mul, map_pow, RatFunc.algebraMap_X, map_add, map_mul] at hmap
    rw [inv_pow]
    field_simp [hp_rf, hX_rf]
    linear_combination hmap
  rw [hrf_eq, map_add, HahnSeries.coeff_add]
  have hterm1 :
      (RatFunc.toLaurentInf (ZMod 2)
          (algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) Q * (RatFunc.X)⁻¹ ^ ℓ)).coeff
        (ℓ : ℤ) = QMC.laurentCoeff p A ℓ := by
    have hzpow : ((RatFunc.X : RatFunc (ZMod 2))⁻¹ ^ ℓ) = (RatFunc.X) ^ (-(ℓ : ℤ)) := by
      rw [zpow_neg, zpow_natCast, inv_pow]
    rw [hzpow, map_mul, RatFunc.toLaurentInf_X_zpow, neg_neg, mul_comm,
      HahnSeries.coeff_single_mul, sub_self, one_mul, RatFunc.coeff_toLaurentInf_poly,
      ite_eq_left_iff.mpr (by omega), neg_zero, Int.toNat_zero]
    exact (QMC.coeff_mul_X_pow_div hp A (show 0 < ℓ by omega)).trans (by rw [Nat.sub_zero])
  have hterm2 :
      (RatFunc.toLaurentInf (ZMod 2)
          (algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) R /
            (algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) p * RatFunc.X ^ ℓ))).coeff
        (ℓ : ℤ) = 0 := by
    rcases eq_or_ne R 0 with hR0 | hR
    · simp [hR0]
    · have hR_lt : R.natDegree < p.natDegree := by
        have hdeg : R.degree < p.degree := Polynomial.degree_mod_lt (A * Polynomial.X ^ ℓ) hp
        rwa [Polynomial.degree_eq_natDegree hR, Polynomial.degree_eq_natDegree hp,
          Nat.cast_lt] at hdeg
      have hL_R : RatFunc.toLaurentInf (ZMod 2)
          (algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) R) ≠ 0 :=
        (map_ne_zero_iff _ (RatFunc.toLaurentInf_injective (ZMod 2))).mpr
          ((map_ne_zero_iff _
            (IsFractionRing.injective (Polynomial (ZMod 2)) (RatFunc (ZMod 2)))).mpr hR)
      have hL_p : RatFunc.toLaurentInf (ZMod 2)
          (algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) p) ≠ 0 :=
        (map_ne_zero_iff _ (RatFunc.toLaurentInf_injective (ZMod 2))).mpr hp_rf
      have hL_X : RatFunc.toLaurentInf (ZMod 2) ((RatFunc.X : RatFunc (ZMod 2)) ^ ℓ) ≠ 0 :=
        (map_ne_zero_iff _ (RatFunc.toLaurentInf_injective (ZMod 2))).mpr hX_rf
      have hdeg_div : LaurentSeries.infDeg (RatFunc.toLaurentInf (ZMod 2)
          (algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) R /
            (algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) p * RatFunc.X ^ ℓ))) =
          (R.natDegree : ℤ) - ((p.natDegree : ℤ) + (ℓ : ℤ)) := by
        rw [map_div₀, map_mul, LaurentSeries.infDeg_div hL_R (mul_ne_zero hL_p hL_X),
          LaurentSeries.infDeg_mul hL_p hL_X, LaurentSeries.infDeg_toLaurentInf_poly,
          LaurentSeries.infDeg_toLaurentInf_poly, RatFunc.toLaurentInf_X_pow,
          LaurentSeries.infDeg_single one_ne_zero, neg_neg]
      rw [LaurentSeries.infDeg_def] at hdeg_div
      refine HahnSeries.coeff_eq_zero_of_lt_order ?_
      omega
  rw [hterm1, hterm2, add_zero]

/-- Applying $\nu_m$ (`laurentTruncate m`) to the formal Laurent expansion of $A(x) / p(x)$ ($p \neq
0$) recovers `QMC.laurentToReal m p A`. -/
theorem laurentTruncate_toLaurentInf_div (m : ℕ) {p : Polynomial (ZMod 2)} (hp : p ≠ 0)
    (A : Polynomial (ZMod 2)) :
    laurentTruncate m
        (RatFunc.toLaurentInf (ZMod 2)
          (algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) A /
            algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) p)) =
      QMC.laurentToReal m p A := by
  rw [laurentTruncate_def, QMC.laurentToReal_def]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hcast : ((r : ℤ) + 1) = ((r + 1 : ℕ) : ℤ) := by push_cast; rfl
  rw [hcast, coeff_toLaurentInf_div_eq_laurentCoeff hp (by omega : 1 ≤ r + 1)]
  push_cast
  rfl

end Papers.arxiv_2509_15877
