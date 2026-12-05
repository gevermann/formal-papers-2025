module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Ceccarello, Francesco Pio Monaco,
   Francesco Silvestri, "MOMENTI: Scalable Motif Mining in Multidimensional Time Series",
   arXiv:2502.14446, https://arxiv.org/abs/2502.14446, DOI:
   https://doi.org/10.14778/3748191.3748208. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.NearNeighbor.LSH
public import CslibFrontier.Probability.LocalitySensitiveHash.PStable
public import Mathlib.Analysis.InnerProductSpace.PiL2
import CslibFrontier.Foundations.Probability.Gaussian.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminaries for MOMENTI (`arXiv:2502.14446`)

This module formalizes Section 3 (`sec:ts`, `main.tex:268-480`) of Ceccarello, Monaco, and
Silvestri, *"MOMENTI: Scalable Motif Mining in Multidimensional Time Series"* (`arXiv:2502.14446`):

- Time series, subsequences, z-normalized Euclidean distance (`eq:zned`), trivial matches,
  and unidimensional motifs (`main.tex:296-327`).
- Multidimensional time series, subsequences, `d`-dimensional distance `distD` (`def:distdims`),
  minimizing dimension set `dimsD`, maximum coordinate distance `distDMax` (`eq:distdmax`) with
  tie-independence, and multidimensional top-`k` motifs (`def:dist`, `main.tex:330-392`).
- Locality Sensitive Hashing (`def:lsh`), Discretized Random Projections (`eq:drp`), exact
  Euclidean collision probability formula (`eq:eucl-collision-probability`), AND/OR amplification,
  and Datar–Immorlica–Indyk–Mirrokni exponent bounds `ρ < 1 / c` (and small-`r` converse) for
  Gaussian `p = 2` LSH, building directly on `CslibFrontier.Probability.LocalitySensitiveHash`
  and `CslibFrontier.DataStructure.NearNeighbor.LSH`.
-/

public section

namespace Papers.arxiv_2502_14446

open Cslib.Probability Cslib.DataStructure.NearNeighbor MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

/-! ### Section 3.1: Unidimensional Time Series, z-Normalized Distance, and Motifs -/

/-- A unidimensional time series of length `n` (`main.tex:296-298`). -/
abbrev TimeSeries (n : ℕ) := Fin n → ℝ

/-- The subsequence of length `w` starting at position `u` in a time series `T` of length `n`
(`main.tex:299-302`). Requires `w ≤ n` via `u : Fin (n - w + 1)`. -/
@[expose] def subseq {n : ℕ} (T : TimeSeries n) (w : ℕ) (hw : w ≤ n)
    (u : Fin (n - w + 1)) : Fin w → ℝ :=
  fun i => T ⟨u.1 + i.1, by omega⟩

/-- Coordinate evaluation of a subsequence: `subseq T w hw u i = T ⟨u + i, _⟩`. -/
theorem subseq_apply {n : ℕ} (T : TimeSeries n) (w : ℕ) (hw : w ≤ n)
    (u : Fin (n - w + 1)) (i : Fin w) :
    subseq T w hw u i = T ⟨u.1 + i.1, by omega⟩ := by
  rfl

/-- The empirical mean `μ(x) = (1 / w) ∑ i, x i` of a length-`w` subsequence. -/
noncomputable def subseqMean {w : ℕ} (x : Fin w → ℝ) : ℝ :=
  (∑ i : Fin w, x i) / w

/-- The empirical population standard deviation `σ(x) = √((1 / w) ∑ i, (x i - μ(x)) ^ 2)` of a
length-`w` subsequence. -/
noncomputable def subseqStd {w : ℕ} (x : Fin w → ℝ) : ℝ :=
  √((∑ i : Fin w, (x i - subseqMean x) ^ 2) / w)

/-- The z-normalization of a length-`w` subsequence as a vector in `EuclideanSpace ℝ (Fin w)`. -/
noncomputable def zNormalize {w : ℕ} (x : Fin w → ℝ) : EuclideanSpace ℝ (Fin w) :=
  WithLp.toLp 2 (fun i => (x i - subseqMean x) / subseqStd x)

/-- The z-normalized Euclidean distance between two length-`w` subsequences
(`main.tex:303-315`, `eq:zned`). -/
noncomputable def zNormDist {w : ℕ} (x y : Fin w → ℝ) : ℝ :=
  ‖zNormalize x - zNormalize y‖

/-- Evaluation of the empirical mean formula. -/
theorem subseqMean_eq {w : ℕ} (x : Fin w → ℝ) :
    subseqMean x = (∑ i : Fin w, x i) / w := by
  rw [subseqMean]

/-- Evaluation of the empirical standard deviation formula. -/
theorem subseqStd_eq {w : ℕ} (x : Fin w → ℝ) :
    subseqStd x = √((∑ i : Fin w, (x i - subseqMean x) ^ 2) / w) := by
  rw [subseqStd]

/-- Empirical standard deviation is nonnegative. -/
theorem subseqStd_nonneg {w : ℕ} (x : Fin w → ℝ) : 0 ≤ subseqStd x :=
  Real.sqrt_nonneg _

/-- Coordinate evaluation of `zNormalize`. -/
theorem zNormalize_apply {w : ℕ} (x : Fin w → ℝ) (i : Fin w) :
    zNormalize x i = (x i - subseqMean x) / subseqStd x := by
  rw [zNormalize]

/-- Exact agreement of `zNormDist` with Equation `eq:zned` (`main.tex:307-312`). -/
theorem zNormDist_eq_sqrt_sum {w : ℕ} (x y : Fin w → ℝ) :
    zNormDist x y =
      √(∑ i : Fin w, ((x i - subseqMean x) / subseqStd x -
        (y i - subseqMean y) / subseqStd y) ^ 2) := by
  rw [zNormDist, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs]
  change (zNormalize x i - zNormalize y i) ^ 2 = _
  rw [zNormalize_apply, zNormalize_apply]

/-- z-normalized Euclidean distance is nonnegative. -/
theorem zNormDist_nonneg {w : ℕ} (x y : Fin w → ℝ) : 0 ≤ zNormDist x y :=
  norm_nonneg _

/-- z-normalized Euclidean distance from a subsequence to itself is zero. -/
@[simp]
theorem zNormDist_self {w : ℕ} (x : Fin w → ℝ) : zNormDist x x = 0 := by
  simp [zNormDist]

/-- Symmetry of z-normalized Euclidean distance. -/
theorem zNormDist_comm {w : ℕ} (x y : Fin w → ℝ) : zNormDist x y = zNormDist y x :=
  norm_sub_rev _ _

/-- Triangle inequality for z-normalized Euclidean distance. -/
theorem zNormDist_triangle {w : ℕ} (x y z : Fin w → ℝ) :
    zNormDist x z ≤ zNormDist x y + zNormDist y z :=
  norm_sub_le_norm_sub_add_norm_sub _ _ _

/-- Positive affine transformations leave z-normalization invariant. -/
theorem zNormalize_affine {w : ℕ} (hw : 0 < w) (x : Fin w → ℝ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    zNormalize (fun i => a * x i + b) = zNormalize x := by
  have hw_pos : (0 : ℝ) < w := Nat.cast_pos.mpr hw
  have hmean : subseqMean (fun i => a * x i + b) = a * subseqMean x + b := by
    simp only [subseqMean, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hstd : subseqStd (fun i => a * x i + b) = a * subseqStd x := by
    simp only [subseqStd, hmean]
    have hsum : ∑ i : Fin w, (a * x i + b - (a * subseqMean x + b)) ^ 2 =
        a ^ 2 * ∑ i : Fin w, (x i - subseqMean x) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hsum, mul_div_assoc, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]
  ext i
  simp only [zNormalize_apply, hmean, hstd]
  have hdiff : a * x i + b - (a * subseqMean x + b) = a * (x i - subseqMean x) := by ring
  rw [hdiff, mul_div_mul_left _ _ ha.ne']

/-- Every non-constant length-`w` subsequence has z-normalized Euclidean norm `√w`. -/
theorem norm_zNormalize_eq_sqrt {w : ℕ} (hw : 0 < w) {x : Fin w → ℝ} (hσ : 0 < subseqStd x) :
    ‖zNormalize x‖ = √w := by
  have hw_pos : (0 : ℝ) < w := Nat.cast_pos.mpr hw
  have hsum_nonneg : 0 ≤ (∑ i : Fin w, (x i - subseqMean x) ^ 2) / w :=
    div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hw_pos.le
  have hsq : subseqStd x ^ 2 = (∑ i : Fin w, (x i - subseqMean x) ^ 2) / w :=
    Real.sq_sqrt hsum_nonneg
  rw [EuclideanSpace.norm_eq]
  congr 1
  have hterm : ∑ i : Fin w, ‖zNormalize x i‖ ^ 2 =
      (∑ i : Fin w, (x i - subseqMean x) ^ 2) / subseqStd x ^ 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [zNormalize_apply, Real.norm_eq_abs, sq_abs, div_pow]
  rw [hterm, hsq]
  have hpos_sum : 0 < ∑ i : Fin w, (x i - subseqMean x) ^ 2 := by
    by_contra hle
    push Not at hle
    have hzero : (∑ i : Fin w, (x i - subseqMean x) ^ 2) / w = 0 :=
      le_antisymm (div_nonpos_of_nonpos_of_nonneg hle hw_pos.le) hsum_nonneg
    have : subseqStd x = 0 := by rw [subseqStd, hzero, Real.sqrt_zero]
    linarith
  field_simp

/-- Squared z-normalized Euclidean distance expressed via the centered inner product
(equivalent to Pearson correlation, `main.tex:229`). -/
theorem zNormDist_sq_eq {w : ℕ} (hw : 0 < w) {x y : Fin w → ℝ}
    (hσx : 0 < subseqStd x) (hσy : 0 < subseqStd y) :
    zNormDist x y ^ 2 = 2 * w - 2 * ⟪zNormalize x, zNormalize y⟫ := by
  rw [zNormDist, norm_sub_sq_real, norm_zNormalize_eq_sqrt hw hσx,
    norm_zNormalize_eq_sqrt hw hσy, Real.sq_sqrt (Nat.cast_nonneg w)]
  ring

/-- A pair of subsequence indices `(u, v)` is a *trivial match* for exclusion zone `ε` when
`u = v` or `|u - v| ≤ ε` (`main.tex:323-326`). -/
def IsTrivialMatch (ε : ℝ) (u v : ℕ) : Prop :=
  u = v ∨ |(u : ℝ) - v| ≤ ε

/-- A pair of subsequence indices `(u, v)` is non-trivial when it is not a trivial match. -/
def IsNonTrivialMatch (ε : ℝ) (u v : ℕ) : Prop :=
  ¬ IsTrivialMatch ε u v

/-- Characterization of non-trivial matches. -/
theorem isNonTrivialMatch_iff (ε : ℝ) (u v : ℕ) :
    IsNonTrivialMatch ε u v ↔ u ≠ v ∧ ε < |(u : ℝ) - v| := by
  simp [IsNonTrivialMatch, IsTrivialMatch]

/-- Canonical ordered subsequence index pair `(a, b)` with `a < b`. Each unordered distinct pair
`{a, b}` has a unique canonical representative. -/
@[ext]
structure SubseqPair (n w : ℕ) where
  /-- Smaller starting index of the pair. -/
  fst : Fin (n - w + 1)
  /-- Larger starting index of the pair. -/
  snd : Fin (n - w + 1)
  /-- Strict ordering avoiding duplicate symmetric pairs. -/
  fst_lt_snd : fst < snd
deriving DecidableEq

/-- Finite enumeration of all ordered subsequence pairs `a < b`. -/
def allSubseqPairs (n w : ℕ) : Finset (SubseqPair n w) :=
  (((Finset.univ : Finset (Fin (n - w + 1))) ×ˢ Finset.univ).filter
    (fun q : Fin (n - w + 1) × Fin (n - w + 1) => q.1 < q.2)).attach.image
    fun p => ⟨p.1.1, p.1.2, by simpa using p.2⟩

/-- Every `SubseqPair n w` belongs to `allSubseqPairs n w`. -/
theorem mem_allSubseqPairs {n w : ℕ} (p : SubseqPair n w) :
    p ∈ allSubseqPairs n w := by
  simp only [allSubseqPairs, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  exact ⟨(p.fst, p.snd), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
    Finset.mem_univ _⟩, p.fst_lt_snd⟩, rfl⟩

/-- The cardinality of `allSubseqPairs n w` is `(n - w + 1).choose 2`. -/
theorem card_allSubseqPairs (n w : ℕ) :
    (allSubseqPairs n w).card = (n - w + 1).choose 2 := by
  set m := n - w + 1
  set toSet : SubseqPair n w → Finset (Fin m) := fun p => {p.fst, p.snd}
  have hinj : Function.Injective toSet := by
    intro p q h
    have hp1 : p.fst ∈ toSet q := h ▸ by simp [toSet]
    have hq1 : q.fst ∈ toSet p := h.symm ▸ by simp [toSet]
    have hp2 : p.snd ∈ toSet q := h ▸ by simp [toSet]
    simp only [toSet, Finset.mem_insert, Finset.mem_singleton] at hp1 hq1 hp2
    have hfst : p.fst = q.fst := by
      rcases hp1 with h1 | h1
      · exact h1
      · rcases hq1 with h2 | h2
        · exact h2.symm
        · exfalso
          have hlt1 : p.fst < p.snd := p.fst_lt_snd
          have hlt2 : q.fst < q.snd := q.fst_lt_snd
          omega
    have hsnd : p.snd = q.snd := by
      rcases hp2 with h1 | h1
      · exfalso
        have : p.snd = p.fst := h1.trans hfst.symm
        exact p.fst_lt_snd.ne this.symm
      · exact h1
    exact SubseqPair.ext hfst hsnd
  have himg : (allSubseqPairs n w).image toSet = (Finset.univ : Finset (Fin m)).powersetCard 2 := by
    ext s
    simp only [Finset.mem_image, Finset.mem_powersetCard, Finset.subset_univ, true_and, toSet]
    constructor
    · rintro ⟨p, -, rfl⟩
      exact Finset.card_pair p.fst_lt_snd.ne
    · intro hs
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨⟨a, b, hlt⟩, mem_allSubseqPairs _, rfl⟩
      · exact ⟨⟨b, a, hgt⟩, mem_allSubseqPairs _, Finset.pair_comm b a⟩
  rw [← Finset.card_image_of_injective (allSubseqPairs n w) hinj, himg,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- The finite set of non-trivial subsequence pairs for exclusion zone `ε`. -/
noncomputable def validPairs (n w : ℕ) (ε : ℝ) : Finset (SubseqPair n w) := by
  classical
  exact (allSubseqPairs n w).filter fun p => IsNonTrivialMatch ε p.fst.1 p.snd.1

/-- Membership characterization for `validPairs`. -/
theorem mem_validPairs_iff {n w : ℕ} {ε : ℝ} {p : SubseqPair n w} :
    p ∈ validPairs n w ε ↔ IsNonTrivialMatch ε p.fst.1 p.snd.1 := by
  classical
  simp [validPairs, mem_allSubseqPairs]

/-- The number of non-trivial subsequence pairs is at most `n.choose 2` when `1 ≤ w ≤ n`. -/
theorem card_validPairs_le_choose {n w : ℕ} (hw1 : 1 ≤ w) (hwn : w ≤ n) (ε : ℝ) :
    (validPairs n w ε).card ≤ n.choose 2 := by
  classical
  calc (validPairs n w ε).card ≤ (allSubseqPairs n w).card := Finset.card_filter_le _ _
    _ = (n - w + 1).choose 2 := card_allSubseqPairs n w
    _ ≤ n.choose 2 := Nat.choose_le_choose 2 (by omega)

/-- A unidimensional time series motif: a non-trivial pair minimizing `zNormDist`
(`main.tex:316-326`). -/
def IsUniMotif {n : ℕ} (T : TimeSeries n) (w : ℕ) (hw : w ≤ n) (ε : ℝ)
    (p : SubseqPair n w) : Prop :=
  p ∈ validPairs n w ε ∧
    ∀ q ∈ validPairs n w ε,
      zNormDist (subseq T w hw p.fst) (subseq T w hw p.snd) ≤
        zNormDist (subseq T w hw q.fst) (subseq T w hw q.snd)

/-! ### Section 3.1 (cont.): Multidimensional Time Series and `d`-Dimensional Distances -/

/-- A `D`-dimensional time series of length `n` (`main.tex:330-333`). -/
abbrev MultiTimeSeries (n D : ℕ) := Fin D → TimeSeries n

/-- A multidimensional subsequence of length `w` starting at index `u` (`main.tex:334-337`). -/
@[expose] def multiSubseq {n D : ℕ} (T : MultiTimeSeries n D) (w : ℕ) (hw : w ≤ n)
    (u : Fin (n - w + 1)) : Fin D → Fin w → ℝ :=
  fun f => subseq (T f) w hw u

/-- Per-dimension z-normalized Euclidean distance between `T_a^f` and `T_b^f`. -/
noncomputable def subseqDimDist {n D : ℕ} (T : MultiTimeSeries n D) (w : ℕ) (hw : w ≤ n)
    (a b : Fin (n - w + 1)) (f : Fin D) : ℝ :=
  zNormDist (subseq (T f) w hw a) (subseq (T f) w hw b)

/-- Nonnegativity of per-dimension subsequence distance. -/
theorem subseqDimDist_nonneg {n D : ℕ} (T : MultiTimeSeries n D) (w : ℕ) (hw : w ≤ n)
    (a b : Fin (n - w + 1)) (f : Fin D) : 0 ≤ subseqDimDist T w hw a b f :=
  zNormDist_nonneg _ _

/-- Symmetry of per-dimension subsequence distance. -/
theorem subseqDimDist_comm {n D : ℕ} (T : MultiTimeSeries n D) (w : ℕ) (hw : w ≤ n)
    (a b : Fin (n - w + 1)) (f : Fin D) :
    subseqDimDist T w hw a b f = subseqDimDist T w hw b a f :=
  zNormDist_comm _ _

/-- Per-dimension distance equals the Euclidean norm of the difference of z-normalized
subsequences. -/
theorem subseqDimDist_eq_norm {n D : ℕ} (T : MultiTimeSeries n D) (w : ℕ) (hw : w ≤ n)
    (a b : Fin (n - w + 1)) (f : Fin D) :
    subseqDimDist T w hw a b f =
      ‖zNormalize (subseq (T f) w hw a) - zNormalize (subseq (T f) w hw b)‖ := by
  rw [subseqDimDist, zNormDist]

/-- Per-dimension distance equals `zNormDist` on the `f`-th coordinate subsequences. -/
theorem subseqDimDist_eq_zNormDist {n D : ℕ} (T : MultiTimeSeries n D) (w : ℕ) (hw : w ≤ n)
    (a b : Fin (n - w + 1)) (f : Fin D) :
    subseqDimDist T w hw a b f = zNormDist (subseq (T f) w hw a) (subseq (T f) w hw b) := by
  rw [subseqDimDist]

/-- The finset of all size-`d` subsets of `Fin D`. -/
def dimSubsets (D d : ℕ) : Finset (Finset (Fin D)) :=
  (Finset.univ : Finset (Fin D)).powersetCard d

/-- Membership characterization for `dimSubsets`. -/
theorem mem_dimSubsets_iff {D d : ℕ} {F : Finset (Fin D)} :
    F ∈ dimSubsets D d ↔ F.card = d := by
  simp [dimSubsets]

/-- `dimSubsets D d` is nonempty whenever `d ≤ D`. -/
theorem dimSubsets_nonempty {D d : ℕ} (hd : d ≤ D) : (dimSubsets D d).Nonempty := by
  rw [dimSubsets, Finset.powersetCard_nonempty]
  simpa using hd

/-- The `d`-dimensional distance `dist_d(T_a, T_b) = min_{|F| = d} ∑_{f ∈ F} dist(T_a^f, T_b^f)`
(`main.tex:347-356`, `def:distdims`). -/
noncomputable def distD {n D : ℕ} (T : MultiTimeSeries n D) (w : ℕ) (hw : w ≤ n)
    (d : ℕ) (hd : d ≤ D) (a b : Fin (n - w + 1)) : ℝ :=
  ((dimSubsets D d).image fun F => ∑ f ∈ F, subseqDimDist T w hw a b f).min'
    ((dimSubsets_nonempty hd).image _)

/-- Predicate that a size-`d` subset `F` achieves the minimum `d`-dimensional distance `distD`. -/
def IsMinDimSubset {n D : ℕ} (T : MultiTimeSeries n D) (w : ℕ) (hw : w ≤ n)
    (d : ℕ) (hd : d ≤ D) (a b : Fin (n - w + 1)) (F : Finset (Fin D)) : Prop :=
  F.card = d ∧ ∑ f ∈ F, subseqDimDist T w hw a b f = distD T w hw d hd a b

/-- Characterization of `IsMinDimSubset`. -/
theorem isMinDimSubset_iff {n D : ℕ} {T : MultiTimeSeries n D} {w : ℕ} {hw : w ≤ n}
    {d : ℕ} {hd : d ≤ D} {a b : Fin (n - w + 1)} {F : Finset (Fin D)} :
    IsMinDimSubset T w hw d hd a b F ↔
      F.card = d ∧ ∑ f ∈ F, subseqDimDist T w hw a b f = distD T w hw d hd a b :=
  Iff.rfl

/-- Existence of a minimizing `d`-subset attaining `distD`. -/
theorem exists_isMinDimSubset {n D : ℕ} (T : MultiTimeSeries n D) (w : ℕ) (hw : w ≤ n)
    (d : ℕ) (hd : d ≤ D) (a b : Fin (n - w + 1)) :
    ∃ F : Finset (Fin D), IsMinDimSubset T w hw d hd a b F := by
  have hmem := Finset.min'_mem
    ((dimSubsets D d).image fun F => ∑ f ∈ F, subseqDimDist T w hw a b f)
    ((dimSubsets_nonempty hd).image _)
  obtain ⟨F, hF, hsum⟩ := Finset.mem_image.mp hmem
  exact ⟨F, mem_dimSubsets_iff.mp hF, hsum⟩

/-- A canonical minimizing `d`-subset `dims_d(T_a, T_b)` attaining `distD` (`main.tex:358-365`). -/
noncomputable def dimsD {n D : ℕ} (T : MultiTimeSeries n D) (w : ℕ) (hw : w ≤ n)
    (d : ℕ) (hd : d ≤ D) (a b : Fin (n - w + 1)) : Finset (Fin D) :=
  (exists_isMinDimSubset T w hw d hd a b).choose

/-- `dimsD` is a minimizing `d`-subset. -/
theorem dimsD_isMin {n D : ℕ} (T : MultiTimeSeries n D) (w : ℕ) (hw : w ≤ n)
    (d : ℕ) (hd : d ≤ D) (a b : Fin (n - w + 1)) :
    IsMinDimSubset T w hw d hd a b (dimsD T w hw d hd a b) :=
  (exists_isMinDimSubset T w hw d hd a b).choose_spec

/-- `dimsD` has cardinality `d`. -/
theorem dimsD_card {n D : ℕ} (T : MultiTimeSeries n D) (w : ℕ) (hw : w ≤ n)
    (d : ℕ) (hd : d ≤ D) (a b : Fin (n - w + 1)) :
    (dimsD T w hw d hd a b).card = d :=
  (dimsD_isMin T w hw d hd a b).1

/-- The sum of coordinate distances over `dimsD` equals `distD`. -/
theorem sum_dimsD_eq_distD {n D : ℕ} (T : MultiTimeSeries n D) (w : ℕ) (hw : w ≤ n)
    (d : ℕ) (hd : d ≤ D) (a b : Fin (n - w + 1)) :
    ∑ f ∈ dimsD T w hw d hd a b, subseqDimDist T w hw a b f = distD T w hw d hd a b :=
  (dimsD_isMin T w hw d hd a b).2

/-- `distD` is at most the sum over any size-`d` subset `F`. -/
theorem distD_le_sum {n D : ℕ} (T : MultiTimeSeries n D) (w : ℕ) (hw : w ≤ n)
    (d : ℕ) (hd : d ≤ D) (a b : Fin (n - w + 1)) {F : Finset (Fin D)} (hF : F.card = d) :
    distD T w hw d hd a b ≤ ∑ f ∈ F, subseqDimDist T w hw a b f :=
  Finset.min'_le _ _ (Finset.mem_image.mpr ⟨F, mem_dimSubsets_iff.mpr hF, rfl⟩)

/-- Nonnegativity of `distD`. -/
theorem distD_nonneg {n D : ℕ} (T : MultiTimeSeries n D) (w : ℕ) (hw : w ≤ n)
    (d : ℕ) (hd : d ≤ D) (a b : Fin (n - w + 1)) :
    0 ≤ distD T w hw d hd a b := by
  rw [← sum_dimsD_eq_distD T w hw d hd a b]
  exact Finset.sum_nonneg fun f _ => subseqDimDist_nonneg T w hw a b f

/-- Symmetry of `distD`. -/
theorem distD_comm {n D : ℕ} (T : MultiTimeSeries n D) (w : ℕ) (hw : w ≤ n)
    (d : ℕ) (hd : d ≤ D) (a b : Fin (n - w + 1)) :
    distD T w hw d hd a b = distD T w hw d hd b a := by
  simp only [distD]
  congr 1
  ext x
  simp only [Finset.mem_image, subseqDimDist_comm T w hw a b]

/-- The maximum coordinate distance among the `d` minimizing dimensions,
`dist_d^max(T_a, T_b) = max_{f ∈ dims_d(T_a, T_b)} dist(T_a^f, T_b^f)`
(`main.tex:367-373`, `eq:distdmax`). Requires `1 ≤ d ≤ D`. -/
noncomputable def distDMax {n D : ℕ} (T : MultiTimeSeries n D) (w : ℕ) (hw : w ≤ n)
    (d : ℕ) (hd1 : 1 ≤ d) (hd : d ≤ D) (a b : Fin (n - w + 1)) : ℝ :=
  (dimsD T w hw d hd a b).sup'
    (Finset.card_pos.mp (by rw [dimsD_card]; omega))
    (fun f => subseqDimDist T w hw a b f)

/-- Every coordinate in `dimsD` has distance at most `distDMax`. -/
theorem subseqDimDist_le_distDMax {n D : ℕ} (T : MultiTimeSeries n D) (w : ℕ) (hw : w ≤ n)
    (d : ℕ) (hd1 : 1 ≤ d) (hd : d ≤ D) (a b : Fin (n - w + 1))
    {f : Fin D} (hf : f ∈ dimsD T w hw d hd a b) :
    subseqDimDist T w hw a b f ≤ distDMax T w hw d hd1 hd a b :=
  Finset.le_sup' (fun g => subseqDimDist T w hw a b g) hf

/-- Nonnegativity of `distDMax`. -/
theorem distDMax_nonneg {n D : ℕ} (T : MultiTimeSeries n D) (w : ℕ) (hw : w ≤ n)
    (d : ℕ) (hd1 : 1 ≤ d) (hd : d ≤ D) (a b : Fin (n - w + 1)) :
    0 ≤ distDMax T w hw d hd1 hd a b := by
  have hne : (dimsD T w hw d hd a b).Nonempty :=
    Finset.card_pos.mp (by rw [dimsD_card]; omega)
  obtain ⟨f, hf⟩ := hne
  exact (subseqDimDist_nonneg T w hw a b f).trans
    (subseqDimDist_le_distDMax T w hw d hd1 hd a b hf)

/-- Every element in a minimizing `d`-subset has distance at most every element outside it. -/
private theorem isMinDimSubset_le_of_not_mem {n D : ℕ} (T : MultiTimeSeries n D) (w : ℕ)
    (hw : w ≤ n) (d : ℕ) (hd : d ≤ D) (a b : Fin (n - w + 1))
    {F : Finset (Fin D)} (hF : IsMinDimSubset T w hw d hd a b F)
    {f g : Fin D} (hf : f ∈ F) (hg : g ∉ F) :
    subseqDimDist T w hw a b f ≤ subseqDimDist T w hw a b g := by
  set c := subseqDimDist T w hw a b
  set F' := insert g (F.erase f)
  have hg_not_er : g ∉ F.erase f := fun h => hg (Finset.mem_of_mem_erase h)
  have hF_pos : 1 ≤ F.card := Finset.card_pos.mpr ⟨f, hf⟩
  have hF_eq : F.card = d := hF.1
  have hcard : F'.card = d := by
    rw [Finset.card_insert_of_notMem hg_not_er, Finset.card_erase_of_mem hf]
    omega
  have hle : distD T w hw d hd a b ≤ ∑ x ∈ F', c x := distD_le_sum T w hw d hd a b hcard
  have hsum_er : ∑ x ∈ F.erase f, c x + c f = ∑ x ∈ F, c x := Finset.sum_erase_add F c hf
  have hsum_ins : ∑ x ∈ F', c x = c g + ∑ x ∈ F.erase f, c x := Finset.sum_insert hg_not_er
  linarith [hF.2]

/-- **Tie-independence of `distDMax`**: any minimizing `d`-subset `F` has the exact same maximum
coordinate distance as `distDMax`, so `distDMax` is canonically independent of tie-breaking in
`argmin`. -/
theorem distDMax_eq_of_isMin {n D : ℕ} (T : MultiTimeSeries n D) (w : ℕ) (hw : w ≤ n)
    (d : ℕ) (hd1 : 1 ≤ d) (hd : d ≤ D) (a b : Fin (n - w + 1))
    {F : Finset (Fin D)} (hF : IsMinDimSubset T w hw d hd a b F) :
    F.sup' (Finset.card_pos.mp (by rw [hF.1]; omega)) (subseqDimDist T w hw a b) =
      distDMax T w hw d hd1 hd a b := by
  set G := dimsD T w hw d hd a b
  have hG : IsMinDimSubset T w hw d hd a b G := dimsD_isMin T w hw d hd a b
  set c := subseqDimDist T w hw a b
  have hle_dir : ∀ {A B : Finset (Fin D)}
      (hA : IsMinDimSubset T w hw d hd a b A) (hB : IsMinDimSubset T w hw d hd a b B),
      A.sup' (Finset.card_pos.mp (by rw [hA.1]; omega)) c ≤
        B.sup' (Finset.card_pos.mp (by rw [hB.1]; omega)) c := by
    intro A B hA hB
    rw [Finset.sup'_le_iff]
    intro f hf
    by_cases hfB : f ∈ B
    · exact Finset.le_sup' c hfB
    · have hsub : ∃ g ∈ B, g ∉ A := by
        by_contra hall
        push Not at hall
        have hBA : B ⊆ A := fun g hg => hall g hg
        have heq : B = A := Finset.eq_of_subset_of_card_le hBA (by rw [hA.1, hB.1])
        exact hfB (heq ▸ hf)
      obtain ⟨g, hgB, hgA⟩ := hsub
      exact (isMinDimSubset_le_of_not_mem T w hw d hd a b hA hf hgA).trans
        (Finset.le_sup' c hgB)
  exact le_antisymm (hle_dir hF hG) (hle_dir hG hF)

/-- Symmetry of `distDMax`. -/
theorem distDMax_comm {n D : ℕ} (T : MultiTimeSeries n D) (w : ℕ) (hw : w ≤ n)
    (d : ℕ) (hd1 : 1 ≤ d) (hd : d ≤ D) (a b : Fin (n - w + 1)) :
    distDMax T w hw d hd1 hd a b = distDMax T w hw d hd1 hd b a := by
  have hF : IsMinDimSubset T w hw d hd b a (dimsD T w hw d hd a b) := by
    refine ⟨dimsD_card T w hw d hd a b, ?_⟩
    simp only [subseqDimDist_comm T w hw b a, sum_dimsD_eq_distD, distD_comm]
  rw [← distDMax_eq_of_isMin T w hw d hd1 hd b a hF, distDMax]
  exact Finset.sup'_congr (Finset.card_pos.mp (by rw [dimsD_card]; omega)) rfl
    fun f _ => subseqDimDist_comm T w hw a b f

/-- For all `1 ≤ d ≤ D`, `dist_d^max(T_a, T_b) ≤ dist_d(T_a, T_b)`. -/
theorem distDMax_le_distD {n D : ℕ} (T : MultiTimeSeries n D) (w : ℕ) (hw : w ≤ n)
    (d : ℕ) (hd1 : 1 ≤ d) (hd : d ≤ D) (a b : Fin (n - w + 1)) :
    distDMax T w hw d hd1 hd a b ≤ distD T w hw d hd a b := by
  rw [distDMax, ← sum_dimsD_eq_distD T w hw d hd a b, Finset.sup'_le_iff]
  intro f hf
  exact Finset.single_le_sum (fun g _ => subseqDimDist_nonneg T w hw a b g) hf

/-- When `d = 1`, `dist_1^max(T_a, T_b) = dist_1(T_a, T_b)`. -/
theorem distDMax_eq_distD_of_one {n D : ℕ} (T : MultiTimeSeries n D) (w : ℕ) (hw : w ≤ n)
    (hd : 1 ≤ D) (a b : Fin (n - w + 1)) :
    distDMax T w hw 1 le_rfl hd a b = distD T w hw 1 hd a b := by
  rw [distDMax, ← sum_dimsD_eq_distD T w hw 1 hd a b]
  obtain ⟨f, hf⟩ := Finset.card_eq_one.mp (dimsD_card T w hw 1 hd a b)
  simp [hf]

/-- A `d`-dimensional motif: a non-trivial pair minimizing `dist_d` (`main.tex:376-387`,
`def:dist`). -/
def IsMultiMotif {n D : ℕ} (T : MultiTimeSeries n D) (w : ℕ) (hw : w ≤ n)
    (d : ℕ) (hd : d ≤ D) (ε : ℝ) (p : SubseqPair n w) : Prop :=
  p ∈ validPairs n w ε ∧
    ∀ q ∈ validPairs n w ε,
      distD T w hw d hd p.fst p.snd ≤ distD T w hw d hd q.fst q.snd

/-- Characterization of `IsMultiMotif`. -/
theorem isMultiMotif_iff {n D : ℕ} {T : MultiTimeSeries n D} {w : ℕ} {hw : w ≤ n}
    {d : ℕ} {hd : d ≤ D} {ε : ℝ} {p : SubseqPair n w} :
    IsMultiMotif T w hw d hd ε p ↔
      p ∈ validPairs n w ε ∧
        ∀ q ∈ validPairs n w ε,
          distD T w hw d hd p.fst p.snd ≤ distD T w hw d hd q.fst q.snd :=
  Iff.rfl

/-! ### Top-`k` Ordered Selection and Non-Overlapping Motifs -/

/-- Canonical tie-breaking linear order on `SubseqPair n w` induced by a real score function
`score`, breaking ties lexicographically by `(fst, snd)`. -/
def pairLE {n w : ℕ} (score : SubseqPair n w → ℝ) (p q : SubseqPair n w) : Prop :=
  score p < score q ∨
    (score p = score q ∧ (p.fst < q.fst ∨ (p.fst = q.fst ∧ p.snd ≤ q.snd)))

/-- Reflexivity of `pairLE`. -/
theorem pairLE_refl {n w : ℕ} (score : SubseqPair n w → ℝ) (p : SubseqPair n w) :
    pairLE score p p :=
  Or.inr ⟨rfl, Or.inr ⟨rfl, le_rfl⟩⟩

/-- Transitivity of `pairLE`. -/
theorem pairLE_trans {n w : ℕ} (score : SubseqPair n w → ℝ) {p q r : SubseqPair n w}
    (hpq : pairLE score p q) (hqr : pairLE score q r) : pairLE score p r := by
  rcases hpq with h1 | ⟨he1, h2⟩ <;> rcases hqr with h3 | ⟨he3, h4⟩
  · exact Or.inl (h1.trans h3)
  · exact Or.inl (h1.trans_eq he3)
  · exact Or.inl (he1.trans_lt h3)
  · refine Or.inr ⟨he1.trans he3, ?_⟩
    rcases h2 with h2 | ⟨hf2, hs2⟩ <;> rcases h4 with h4 | ⟨hf4, hs4⟩
    · exact Or.inl (h2.trans h4)
    · exact Or.inl (h2.trans_eq hf4)
    · exact Or.inl (hf2.trans_lt h4)
    · exact Or.inr ⟨hf2.trans hf4, hs2.trans hs4⟩

/-- Antisymmetry of `pairLE`. -/
theorem pairLE_antisymm {n w : ℕ} (score : SubseqPair n w → ℝ) {p q : SubseqPair n w}
    (hpq : pairLE score p q) (hqp : pairLE score q p) : p = q := by
  rcases hpq with h1 | ⟨he1, h2⟩
  · rcases hqp with h3 | ⟨he3, _⟩
    · exact absurd (h1.trans h3) (lt_irrefl _)
    · exact absurd (he3.symm ▸ h1) (lt_irrefl _)
  · rcases hqp with h3 | ⟨_, h4⟩
    · exact absurd (he1 ▸ h3) (lt_irrefl _)
    · rcases h2 with h2 | ⟨hf2, hs2⟩
      · rcases h4 with h4 | ⟨hf4, _⟩
        · exact absurd (h2.trans h4) (lt_irrefl _)
        · exact absurd (hf4.symm ▸ h2) (lt_irrefl _)
      · rcases h4 with h4 | ⟨_, hs4⟩
        · exact absurd (hf2 ▸ h4) (lt_irrefl _)
        · exact SubseqPair.ext hf2 (le_antisymm hs2 hs4)

/-- Totality of `pairLE`. -/
theorem pairLE_total {n w : ℕ} (score : SubseqPair n w → ℝ) (p q : SubseqPair n w) :
    pairLE score p q ∨ pairLE score q p := by
  rcases lt_trichotomy (score p) (score q) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lt_trichotomy p.fst q.fst with hf | hf | hf
    · exact Or.inl (Or.inr ⟨h, Or.inl hf⟩)
    · rcases le_total p.snd q.snd with hs | hs
      · exact Or.inl (Or.inr ⟨h, Or.inr ⟨hf, hs⟩⟩)
      · exact Or.inr (Or.inr ⟨h.symm, Or.inr ⟨hf.symm, hs⟩⟩)
    · exact Or.inr (Or.inr ⟨h.symm, Or.inl hf⟩)
  · exact Or.inr (Or.inl h)

/-- Score monotonicity from `pairLE`. -/
theorem score_le_of_pairLE {n w : ℕ} {score : SubseqPair n w → ℝ} {p q : SubseqPair n w}
    (h : pairLE score p q) : score p ≤ score q := by
  rcases h with h | ⟨he, _⟩
  · exact h.le
  · exact he.le

section PairOrder

local instance instIsTransPairLE {n w : ℕ} (score : SubseqPair n w → ℝ) :
    IsTrans (SubseqPair n w) (pairLE score) :=
  ⟨fun _ _ _ => pairLE_trans score⟩

local instance instAntisymmPairLE {n w : ℕ} (score : SubseqPair n w → ℝ) :
    Std.Antisymm (pairLE score) :=
  ⟨fun _ _ => pairLE_antisymm score⟩

local instance instTotalPairLE {n w : ℕ} (score : SubseqPair n w → ℝ) :
    Std.Total (pairLE score) :=
  ⟨pairLE_total score⟩

/-- The top-`k` sorted list extracted from a finite set `S` of subsequence pairs under `pairLE`. -/
noncomputable def topKList {n w : ℕ} (score : SubseqPair n w → ℝ)
    (S : Finset (SubseqPair n w)) (k : ℕ) : List (SubseqPair n w) := by
  classical
  exact (S.sort (pairLE score)).take k

/-- The top-`k` set extracted from a finite set `S` of subsequence pairs under `pairLE`. -/
noncomputable def topKSet {n w : ℕ} (score : SubseqPair n w → ℝ)
    (S : Finset (SubseqPair n w)) (k : ℕ) : Finset (SubseqPair n w) :=
  (topKList score S k).toFinset

/-- `topKList` has no duplicate entries. -/
theorem topKList_nodup {n w : ℕ} (score : SubseqPair n w → ℝ)
    (S : Finset (SubseqPair n w)) (k : ℕ) : (topKList score S k).Nodup := by
  classical
  exact (S.sort_nodup (pairLE score)).take

/-- `topKList` has length `min k S.card`. -/
theorem topKList_length {n w : ℕ} (score : SubseqPair n w → ℝ)
    (S : Finset (SubseqPair n w)) (k : ℕ) :
    (topKList score S k).length = min k S.card := by
  classical
  simp [topKList]

/-- `topKSet` has cardinality `min k S.card`. -/
theorem topKSet_card {n w : ℕ} (score : SubseqPair n w → ℝ)
    (S : Finset (SubseqPair n w)) (k : ℕ) :
    (topKSet score S k).card = min k S.card := by
  rw [topKSet, List.toFinset_card_of_nodup (topKList_nodup score S k), topKList_length]

/-- `topKSet score S k` is a subset of `S`. -/
theorem topKSet_subset {n w : ℕ} (score : SubseqPair n w → ℝ)
    (S : Finset (SubseqPair n w)) (k : ℕ) : topKSet score S k ⊆ S := by
  classical
  intro x hx
  rw [topKSet, List.mem_toFinset] at hx
  exact (S.mem_sort (pairLE score)).mp (List.mem_of_mem_take hx)

/-- Every element in `topKSet score S k` precedes every element of `S \ topKSet score S k`. -/
theorem pairLE_of_mem_topKSet_of_not_mem {n w : ℕ} (score : SubseqPair n w → ℝ)
    (S : Finset (SubseqPair n w)) (k : ℕ) {p q : SubseqPair n w}
    (hp : p ∈ topKSet score S k) (hqS : q ∈ S) (hq : q ∉ topKSet score S k) :
    pairLE score p q := by
  classical
  set L := S.sort (pairLE score)
  have hpair : L.Pairwise (pairLE score) := S.pairwise_sort (pairLE score)
  have hp_take : p ∈ L.take k := by simpa [topKSet, topKList] using hp
  have hq_not_take : q ∉ L.take k := by simpa [topKSet, topKList] using hq
  have hqL : q ∈ L := (S.mem_sort (pairLE score)).mpr hqS
  have hsplit : L = L.take k ++ L.drop k := (List.take_append_drop k L).symm
  have hq_drop : q ∈ L.drop k := by
    rw [hsplit, List.mem_append] at hqL
    exact hqL.resolve_left hq_not_take
  rw [hsplit, List.pairwise_append] at hpair
  exact hpair.2.2 p hp_take q hq_drop

/-- Key priority-queue invariant 1: any true top-`k` pair `m ∈ topKSet score U k` that has been
seen (`m ∈ S`, `S ⊆ U`) is retained in `topKSet score S k`. -/
theorem mem_topKSet_of_mem_subset {n w : ℕ} (score : SubseqPair n w → ℝ)
    {S U : Finset (SubseqPair n w)} (hSU : S ⊆ U) (k : ℕ) {m : SubseqPair n w}
    (hmU : m ∈ topKSet score U k) (hmS : m ∈ S) :
    m ∈ topKSet score S k := by
  by_contra hnot
  have hlt : ∀ q ∈ topKSet score S k, pairLE score q m ∧ q ≠ m := by
    intro q hq
    exact ⟨pairLE_of_mem_topKSet_of_not_mem score S k hq hmS hnot, fun h => hnot (h ▸ hq)⟩
  have hsub : topKSet score S k ⊆ (topKSet score U k).erase m := by
    intro q hq
    refine Finset.mem_erase.mpr ⟨(hlt q hq).2, ?_⟩
    by_contra hqU
    have hmq := pairLE_of_mem_topKSet_of_not_mem score U k hmU (hSU (topKSet_subset score S k hq))
      hqU
    exact (hlt q hq).2 (pairLE_antisymm score (hlt q hq).1 hmq)
  have hcardS : (topKSet score S k).card = k := by
    rw [topKSet_card]
    have hcard_lt : k ≤ S.card := by
      by_contra hlt_k
      push Not at hlt_k
      have heq : topKSet score S k = S := by
        apply Finset.eq_of_subset_of_card_le (topKSet_subset score S k)
        rw [topKSet_card, min_eq_right hlt_k.le]
      rw [heq] at hnot
      exact hnot hmS
    exact min_eq_left hcard_lt
  have hcardU : ((topKSet score U k).erase m).card = k - 1 := by
    rw [Finset.card_erase_of_mem hmU, topKSet_card]
    have hSU_card := Finset.card_le_card hSU
    have hcard_S : k ≤ S.card := by
      have := topKSet_card score S k
      omega
    rw [min_eq_left (by omega)]
  have hle := Finset.card_le_card hsub
  have hkpos : 1 ≤ k := by
    have : 1 ≤ (topKSet score U k).card := Finset.card_pos.mpr ⟨m, hmU⟩
    rw [topKSet_card] at this
    omega
  omega

/-- Key priority-queue invariant 2: if `m ∈ topKSet score U k` has NOT been seen (`m ∉ S`,
`S ⊆ U`) and `topKSet score S k` is full (`card = k`), then some element `q ∈ topKSet score S k`
satisfies `pairLE score m q`. -/
theorem exists_mem_topKSet_pairLE_of_not_mem {n w : ℕ} (score : SubseqPair n w → ℝ)
    {S U : Finset (SubseqPair n w)} (hSU : S ⊆ U) (k : ℕ) {m : SubseqPair n w}
    (hmU : m ∈ topKSet score U k) (hmS : m ∉ S) (hfull : (topKSet score S k).card = k) :
    ∃ q ∈ topKSet score S k, pairLE score m q := by
  by_contra hnone
  push Not at hnone
  have hsub : topKSet score S k ⊆ (topKSet score U k).erase m := by
    intro q hq
    have hqm : q ≠ m := fun h => hmS (h ▸ topKSet_subset score S k hq)
    refine Finset.mem_erase.mpr ⟨hqm, ?_⟩
    by_contra hqU
    have hmq := pairLE_of_mem_topKSet_of_not_mem score U k hmU
      (hSU (topKSet_subset score S k hq)) hqU
    exact hnone q hq hmq
  have hle := Finset.card_le_card hsub
  rw [hfull, Finset.card_erase_of_mem hmU, topKSet_card] at hle
  have hkpos : 1 ≤ k := by
    have : 1 ≤ (topKSet score U k).card := Finset.card_pos.mpr ⟨m, hmU⟩
    rw [topKSet_card] at this
    omega
  have : min k U.card ≤ k := min_le_left _ _
  omega

/-- The maximum element (`TOP.max()`) of a nonempty `topKList`, i.e., its last element. -/
noncomputable def topKMax {n w : ℕ} (score : SubseqPair n w → ℝ)
    (S : Finset (SubseqPair n w)) (k : ℕ) (h : (topKSet score S k).Nonempty) :
    SubseqPair n w :=
  (topKList score S k).getLast (by
    intro hemp
    obtain ⟨x, hx⟩ := h
    rw [topKSet, hemp] at hx
    simp at hx)

/-- `topKMax` belongs to `topKSet`. -/
theorem topKMax_mem {n w : ℕ} (score : SubseqPair n w → ℝ)
    (S : Finset (SubseqPair n w)) (k : ℕ) (h : (topKSet score S k).Nonempty) :
    topKMax score S k h ∈ topKSet score S k := by
  rw [topKSet, List.mem_toFinset]
  exact List.getLast_mem _

/-- Every element of `topKSet` precedes `topKMax` under `pairLE`. -/
theorem pairLE_topKMax {n w : ℕ} (score : SubseqPair n w → ℝ)
    (S : Finset (SubseqPair n w)) (k : ℕ) (h : (topKSet score S k).Nonempty)
    {q : SubseqPair n w} (hq : q ∈ topKSet score S k) :
    pairLE score q (topKMax score S k h) := by
  classical
  set L := topKList score S k
  have hpair : L.Pairwise (pairLE score) := (S.pairwise_sort (pairLE score)).take
  have hne : L ≠ [] := by
    intro hemp
    obtain ⟨x, hx⟩ := h
    change x ∈ L.toFinset at hx
    rw [hemp] at hx
    simp at hx
  have hqL : q ∈ L := by simpa [topKSet, L] using hq
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hqL
  have hlast : topKMax score S k h = L[L.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne)
      Nat.one_pos) := by
    simp [topKMax, L, List.getLast_eq_getElem]
  rw [hlast]
  rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hi) with heq | hlt
  · subst heq; exact pairLE_refl score _
  · exact List.pairwise_iff_getElem.mp hpair i (L.length - 1) hi
      (Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos) hlt

/-- If `m ∈ topKSet score U k` is unseen (`m ∉ S`, `S ⊆ U`) and `topKSet score S k` has `k ≥ 1`
elements, then `score m ≤ score (topKMax score S k h)`. -/
theorem score_le_topKMax_of_not_mem {n w : ℕ} (score : SubseqPair n w → ℝ)
    {S U : Finset (SubseqPair n w)} (hSU : S ⊆ U) {k : ℕ} (hk : 1 ≤ k) {m : SubseqPair n w}
    (hmU : m ∈ topKSet score U k) (hmS : m ∉ S) (hfull : (topKSet score S k).card = k) :
    score m ≤ score (topKMax score S k (Finset.card_pos.mp (by omega))) := by
  obtain ⟨q, hq, hmq⟩ := exists_mem_topKSet_pairLE_of_not_mem score hSU k hmU hmS hfull
  exact score_le_of_pairLE (pairLE_trans score hmq (pairLE_topKMax score S k _ hq))

/-- Two subsequence pairs overlap (conflict) under exclusion zone `ε` if any endpoint of one
forms a trivial match with any endpoint of the other (`main.tex:390-392`). -/
def PairsOverlap (ε : ℝ) {n w : ℕ} (p q : SubseqPair n w) : Prop :=
  IsTrivialMatch ε p.fst.1 q.fst.1 ∨ IsTrivialMatch ε p.fst.1 q.snd.1 ∨
    IsTrivialMatch ε p.snd.1 q.fst.1 ∨ IsTrivialMatch ε p.snd.1 q.snd.1

/-- Greedy non-overlapping top-`k` selection from a sorted list of candidate pairs
(`main.tex:390-392`). -/
noncomputable def greedyNonOverlappingAux (ε : ℝ) {n w : ℕ} (k : ℕ) :
    List (SubseqPair n w) → List (SubseqPair n w) → List (SubseqPair n w)
  | _, [] => []
  | acc, p :: rest => by
    classical
    exact if acc.length < k then
      if ∀ q ∈ acc, ¬ PairsOverlap ε p q then
        p :: greedyNonOverlappingAux ε k (p :: acc) rest
      else
        greedyNonOverlappingAux ε k acc rest
    else
      []

/-- The greedy non-overlapping top-`k` motif list for a set `S` of subsequence pairs. -/
noncomputable def nonOverlappingTopK {n w : ℕ} (score : SubseqPair n w → ℝ) (ε : ℝ)
    (S : Finset (SubseqPair n w)) (k : ℕ) : List (SubseqPair n w) := by
  classical
  exact greedyNonOverlappingAux ε k [] (S.sort (pairLE score))

end PairOrder

/-! ### Section 3.2: Locality Sensitive Hashing and Discretized Random Projections -/

/-- Recall of Locality Sensitive Hashing (`main.tex:411-433`, `def:lsh`) directly via
`Cslib.Probability.IsLocalitySensitive`. -/
abbrev IsLSH {X : Type*} (prob : X → X → ℝ) (dist : X → X → ℝ)
    (R c p₁ p₂ : ℝ) : Prop :=
  IsLocalitySensitive prob (fun x y => dist x y ≤ R) (fun x y => c * R ≤ dist x y) p₁ p₂

/-- Recall of the LSH exponent `ρ = log (1 / p₁) / log (1 / p₂)` (`main.tex:437`) via
`Cslib.DataStructure.NearNeighbor.rho`. -/
noncomputable abbrev lshRho (p₁ p₂ : ℝ) : ℝ :=
  Cslib.DataStructure.NearNeighbor.rho p₁ p₂

/-- Log-ratio formula `lshRho p₁ p₂ = Real.log (1 / p₁) / Real.log (1 / p₂)`. -/
theorem lshRho_eq_div_log (p₁ p₂ : ℝ) :
    lshRho p₁ p₂ = Real.log (1 / p₁) / Real.log (1 / p₂) := by
  rfl

/-- Discretized Random Projections hash function `h_{a,b}(x) = ⌊(⟨a, x⟩ + b) / r⌋`
(`main.tex:443-448`, `eq:drp`), directly recalling `Cslib.Probability.p2StableHash`. -/
noncomputable abbrev drpHash (w : ℕ) (r : ℝ) :
    (EuclideanSpace ℝ (Fin w) × ℝ) → EuclideanSpace ℝ (Fin w) → ℤ :=
  p2StableHash (E := EuclideanSpace ℝ (Fin w)) r

/-- Seed probability law for Discretized Random Projections: `a ~ N(0, I_w)` independently of
`b ~ Uniform[0, r)`. -/
@[expose] noncomputable def drpSeedLaw (w : ℕ) (r : ℝ) :
    Measure (EuclideanSpace ℝ (Fin w) × ℝ) :=
  (stdGaussian (EuclideanSpace ℝ (Fin w))).prod (uniformInterval r)

/-- For `r > 0`, `drpSeedLaw w r` is a probability measure. -/
theorem isProbabilityMeasure_drpSeedLaw (w : ℕ) {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (drpSeedLaw w r) := by
  have : IsProbabilityMeasure (uniformInterval r) := isProbabilityMeasure_uniformInterval hr
  exact Measure.prod.instIsProbabilityMeasure _ _

/-- Exact collision probability `P(R)` of Gaussian Discretized Random Projections at Euclidean
distance `R` and quantization width `r`, directly recalling `Cslib.Probability.p2StableProb`. -/
noncomputable abbrev drpCollisionProb (r R : ℝ) : ℝ :=
  p2StableProb r R

/-- Cumulative distribution function `norm(t) = Pr[Z ≤ t]` of the standard normal distribution
`N(0, 1)` (`main.tex:452-454`). -/
noncomputable def stdNormalCDF (t : ℝ) : ℝ :=
  (gaussianReal 0 1).real (Set.Iic t)

/-- Symmetry identity: for `u ≥ 0`, `(gaussianReal 0 1).real (Icc (-u) u) = 1 - 2 * Φ(-u)`. -/
theorem gaussianReal_real_Icc_eq_one_sub_two_cdf {u : ℝ} (hu : 0 ≤ u) :
    (gaussianReal 0 1).real (Set.Icc (-u) u) = 1 - 2 * stdNormalCDF (-u) := by
  set γ : Measure ℝ := gaussianReal 0 1
  have hsing : ∀ x : ℝ, γ {x} = 0 := fun x => by
    have hle := gaussianReal_le_ofReal_mul_volume (μ := 0) (v := 1) one_ne_zero {x}
    rw [Real.volume_singleton, mul_zero] at hle
    exact le_antisymm hle bot_le
  have hunion_null : ∀ (s : Set ℝ) (x : ℝ), γ (s ∪ {x}) = γ s := fun s x =>
    le_antisymm ((measure_union_le s {x}).trans_eq (by rw [hsing x, add_zero]))
      (measure_mono Set.subset_union_left)
  have hIcc_Ioc : γ.real (Set.Icc (-u) u) = γ.real (Set.Ioc (-u) u) := by
    rw [measureReal_def, measureReal_def]
    congr 1
    have hsub : Set.Icc (-u) u = Set.Ioc (-u) u ∪ {-u} := by
      ext x; simp only [Set.mem_Icc, Set.mem_Ioc, Set.mem_union, Set.mem_singleton_iff]
      constructor
      · intro ⟨h1, h2⟩
        rcases eq_or_lt_of_le h1 with rfl | hlt
        · exact Or.inr rfl
        · exact Or.inl ⟨hlt, h2⟩
      · rintro (⟨h1, h2⟩ | rfl)
        · exact ⟨h1.le, h2⟩
        · exact ⟨le_rfl, by linarith⟩
    rw [hsub, hunion_null]
  have hsymm : γ.real (Set.Ioi u) = γ.real (Set.Iic (-u)) := by
    have hmap : γ.map (fun x : ℝ => -x) = γ := gaussianReal_zero_map_neg 1
    have hpre : (fun x : ℝ => -x) ⁻¹' Set.Iio (-u) = Set.Ioi u := by
      ext x; simp [Set.mem_Ioi]
    have hIoi_Iio : γ (Set.Ioi u) = γ (Set.Iio (-u)) := by
      rw [← hmap, Measure.map_apply measurable_neg measurableSet_Iio, hpre, hmap]
    have hIic_Iio : γ (Set.Iic (-u)) = γ (Set.Iio (-u)) := by
      have hsub : Set.Iic (-u) = Set.Iio (-u) ∪ {-u} := by
        ext x; simp only [Set.mem_Iic, Set.mem_Iio, Set.mem_union, Set.mem_singleton_iff,
          le_iff_lt_or_eq]
      rw [hsub, hunion_null]
    rw [measureReal_def, measureReal_def, hIoi_Iio, hIic_Iio]
  have hpart1 : Set.Iic (-u) ∪ Set.Ioc (-u) u = Set.Iic u :=
    Set.Iic_union_Ioc_eq_Iic (by linarith)
  have hdisj1 : Disjoint (Set.Iic (-u)) (Set.Ioc (-u) u) :=
    Set.disjoint_left.mpr fun x h1 h2 => not_lt.mpr h1 h2.1
  have hpart2 : Set.Iic u ∪ Set.Ioi u = Set.univ := Set.Iic_union_Ioi
  have hdisj2 : Disjoint (Set.Iic u) (Set.Ioi u) :=
    Set.disjoint_left.mpr fun x h1 h2 => not_lt.mpr h1 h2
  have huniv : γ.real Set.univ = 1 := by simp [γ, measureReal_def]
  have hadd2 : γ.real Set.univ = γ.real (Set.Iic u) + γ.real (Set.Ioi u) := by
    rw [← hpart2, measureReal_union hdisj2 measurableSet_Ioi]
  have hadd1 : γ.real (Set.Iic u) = γ.real (Set.Iic (-u)) + γ.real (Set.Ioc (-u) u) := by
    rw [← hpart1, measureReal_union hdisj1 measurableSet_Ioc]
  rw [hIcc_Ioc, stdNormalCDF]
  linarith

/-- **Equation `eq:eucl-collision-probability` (`main.tex:450-454`)**: for `r > 0` and `R > 0`,
`drpCollisionProb r R = 1 - 2 * Φ(-r / R) - (2 / (√(2π) * (r / R))) * (1 - exp (-(r² / (2R²))))`.
-/
theorem drpCollisionProb_eq_paper_formula {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    drpCollisionProb r R =
      1 - 2 * stdNormalCDF (-(r / R)) -
        (2 / (√(2 * π) * (r / R))) * (1 - Real.exp (-(r ^ 2 / (2 * R ^ 2)))) := by
  change p2StableProb r R = _
  rw [p2StableProb_eq_sub hr hR]
  have hcdf := gaussianReal_real_Icc_eq_one_sub_two_cdf (u := r / R) (div_pos hr hR).le
  rw [← neg_div] at hcdf
  rw [hcdf, neg_div]
  have hcoeff : √(2 / π) * (R / r) = 2 / (√(2 * π) * (r / R)) := by
    rw [Real.sqrt_div zero_le_two, Real.sqrt_mul zero_le_two]
    have hsq2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
    have hpi : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
    have h2 : 0 < √2 := Real.sqrt_pos.mpr zero_lt_two
    field_simp
    nlinarith
  have hexp : -((r / R) ^ 2) / 2 = -(r ^ 2 / (2 * R ^ 2)) := by
    field_simp
  rw [hcoeff, hexp]

/-- Exact single-hash collision probability for z-normalized subsequences under `drpHash`. -/
theorem measureCollisionProb_drp_zNormalize {w : ℕ} {r : ℝ} (hr : 0 < r)
    (x y : Fin w → ℝ) :
    measureCollisionProb (drpSeedLaw w r) (drpHash w r) (zNormalize x) (zNormalize y) =
      drpCollisionProb r (zNormDist x y) :=
  measureCollisionProb_p2StableHash hr (zNormalize x) (zNormalize y)

/-- Discretized Random Projections form an `(R, cR, P(R), P(cR))`-LSH family (`main.tex:442-456`).
Directly instantiates `Cslib.Probability.isLocalitySensitive_p2StableHash`. -/
theorem drp_isLocalitySensitive (w : ℕ) {r R c : ℝ} (hr : 0 < r) (hR : 0 ≤ R) (hc : 0 ≤ c) :
    IsLSH (measureCollisionProb (drpSeedLaw w r) (drpHash w r))
      (fun u v : EuclideanSpace ℝ (Fin w) => ‖u - v‖)
      R c (drpCollisionProb r R) (drpCollisionProb r (c * R)) :=
  isLocalitySensitive_p2StableHash hr R (mul_nonneg hc hR)

/-- Composite (`K`-concatenated) DRP hashes form an `(R, cR, P(R)^K, P(cR)^K)`-LSH family
(`main.tex:463-471`). Directly instantiates `Cslib.Probability.IsLocalitySensitive.measureAnd`. -/
theorem drp_and_isLocalitySensitive (w K : ℕ) {r R c : ℝ} (hr : 0 < r) (hR : 0 ≤ R)
    (hc : 0 ≤ c) :
    IsLSH
      (measureCollisionProb (Measure.pi fun _ : Fin K => drpSeedLaw w r)
        (andHash (drpHash w r) K))
      (fun u v : EuclideanSpace ℝ (Fin w) => ‖u - v‖)
      R c (drpCollisionProb r R ^ K) (drpCollisionProb r (c * R) ^ K) := by
  have := isProbabilityMeasure_drpSeedLaw w hr
  exact (drp_isLocalitySensitive w hr hR hc).measureAnd (p2StableProb_nonneg r R) K

/-- `L` independent repetitions of `K`-concatenated DRP hashes collide with probability
`1 - (1 - P(‖u - v‖)^K)^L` (`main.tex:473-474`). Directly instantiates
`Cslib.Probability.measureOrCollisionProb_andHash`. -/
theorem drp_or_and_collisionProb (w K L : ℕ) {r : ℝ} (hr : 0 < r)
    (u v : EuclideanSpace ℝ (Fin w)) :
    measureOrCollisionProb (Measure.pi fun _ : Fin K => drpSeedLaw w r)
        (andHash (drpHash w r) K) L u v =
      1 - (1 - drpCollisionProb r ‖u - v‖ ^ K) ^ L := by
  have := isProbabilityMeasure_drpSeedLaw w hr
  rw [measureOrCollisionProb_andHash _ _ _ _ (measurableSet_p2StableHash_eq r u v),
    sCurve, drpSeedLaw, measureCollisionProb_p2StableHash hr u v]

/-! ### Elementary Analytic Bounds on `p2StableProb` and Datar–Immorlica–Indyk–Mirrokni `ρ < 1/c` -/

private theorem integrable_abs_mul_gaussianPDFReal :
    Integrable (fun z : ℝ => |z| * gaussianPDFReal 0 1 z) volume := by
  have h1 : Integrable (fun z : ℝ => z ^ (1 : ℝ) * Real.exp (-(1 / 2 : ℝ) * z ^ 2)) volume :=
    integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hdom : Integrable (fun z : ℝ => (√(2 * π))⁻¹ * |z ^ (1 : ℝ) *
      Real.exp (-(1 / 2 : ℝ) * z ^ 2)|) volume :=
    h1.abs.const_mul (√(2 * π))⁻¹
  refine hdom.mono' (continuous_abs.mul (continuous_gaussianPDFReal 0 1)).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  have hpdf_nonneg : 0 ≤ gaussianPDFReal 0 1 z := (gaussianPDFReal_pos 0 1 z one_ne_zero).le
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg z) hpdf_nonneg),
    gaussianPDFReal_def]
  simp only [sub_zero, NNReal.coe_one, mul_one, abs_mul, Real.rpow_one,
    abs_of_pos (Real.exp_pos _)]
  have hexp : -(z ^ 2) / 2 = -(1 / 2 : ℝ) * z ^ 2 := by ring
  rw [hexp]
  linarith [show |z| * ((√(2 * π))⁻¹ * Real.exp (-(1 / 2 : ℝ) * z ^ 2)) =
    (√(2 * π))⁻¹ * (|z| * Real.exp (-(1 / 2 : ℝ) * z ^ 2)) by ring]

/-- Exact first absolute moment of the standard normal distribution:
`∫ z, |z| ∂(gaussianReal 0 1) = √(2 / π)`. -/
theorem integral_abs_gaussianReal_zero_one :
    ∫ z : ℝ, |z| ∂(gaussianReal 0 1) = √(2 / π) := by
  have hpdf_nonneg : ∀ z : ℝ, 0 ≤ gaussianPDFReal 0 1 z := fun z =>
    (gaussianPDFReal_pos 0 1 z one_ne_zero).le
  have hpos_int : ∫ z in Set.Ioi (0 : ℝ), z * gaussianPDFReal 0 1 z = (√(2 * π))⁻¹ := by
    have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
        HasDerivAt (fun s : ℝ => -(√(2 * π))⁻¹ * Real.exp (-(s ^ 2) / 2))
          (x * gaussianPDFReal 0 1 x) x := fun x _ => by
      have hsq : HasDerivAt (fun s : ℝ => -(s ^ 2) / 2) (-x) x := by
        simpa [mul_comm] using ((hasDerivAt_pow 2 x).neg.div_const 2).congr_deriv (by ring)
      have h1 : HasDerivAt (fun s : ℝ => Real.exp (-(s ^ 2) / 2))
          (Real.exp (-(x ^ 2) / 2) * (-x)) x := hsq.exp
      refine (h1.const_mul (-(√(2 * π))⁻¹)).congr_deriv ?_
      simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]
      ring
    have htend : Filter.Tendsto (fun s : ℝ => -(√(2 * π))⁻¹ * Real.exp (-(s ^ 2) / 2))
        Filter.atTop (nhds 0) := by
      have hsq : Filter.Tendsto (fun s : ℝ => -(s ^ 2) / 2) Filter.atTop Filter.atBot := by
        have h1 : Filter.Tendsto (fun s : ℝ => s ^ 2) Filter.atTop Filter.atTop :=
          Filter.tendsto_pow_atTop (by decide : 2 ≠ 0)
        have h2 : Filter.Tendsto (fun s : ℝ => -(s ^ 2)) Filter.atTop Filter.atBot :=
          Filter.tendsto_neg_atTop_atBot.comp h1
        simpa [div_eq_mul_inv] using
          Filter.Tendsto.atBot_mul_const (show (0 : ℝ) < (2 : ℝ)⁻¹ by norm_num) h2
      simpa using (Real.tendsto_exp_atBot.comp hsq).const_mul (-(√(2 * π))⁻¹)
    have hint : IntegrableOn (fun x : ℝ => x * gaussianPDFReal 0 1 x) (Set.Ioi 0) volume := by
      refine integrable_abs_mul_gaussianPDFReal.integrableOn.congr_fun (fun x hx => ?_)
        measurableSet_Ioi
      dsimp only
      rw [abs_of_pos hx]
    have heval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
    simpa using heval
  have hpdf_eq : gaussianPDF 0 1 = fun z => ENNReal.ofReal (gaussianPDFReal 0 1 z) :=
    funext fun _ => rfl
  have hm_pdf : Measurable (fun z : ℝ => ENNReal.ofReal (gaussianPDFReal 0 1 z)) :=
    ENNReal.measurable_ofReal.comp (continuous_gaussianPDFReal 0 1).measurable
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, hpdf_eq,
    integral_withDensity_eq_integral_toReal_smul hm_pdf
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hpdf_nonneg _), smul_eq_mul, mul_comm (gaussianPDFReal 0 1 _)]
  have hsplit : ∫ z : ℝ, |z| * gaussianPDFReal 0 1 z =
      (∫ z in Set.Ioi (0 : ℝ), |z| * gaussianPDFReal 0 1 z) +
      (∫ z in (Set.Ioi (0 : ℝ))ᶜ, |z| * gaussianPDFReal 0 1 z) :=
    (integral_add_compl measurableSet_Ioi integrable_abs_mul_gaussianPDFReal).symm
  rw [hsplit]
  have hcompl_eq : ∫ z in (Set.Ioi (0 : ℝ))ᶜ, |z| * gaussianPDFReal 0 1 z =
      ∫ z in Set.Ioi (0 : ℝ), |z| * gaussianPDFReal 0 1 z := by
    have hIic : (Set.Ioi (0 : ℝ))ᶜ = Set.Iic 0 := Set.compl_Ioi
    rw [hIic]
    have hneg := integral_comp_neg_Ioi (c := (0 : ℝ))
      (f := fun z : ℝ => |z| * gaussianPDFReal 0 1 z)
    simp only [neg_zero, abs_neg, gaussianPDFReal_def, sub_zero, neg_sq] at hneg ⊢
    exact hneg.symm
  rw [hcompl_eq, ← two_mul]
  have hpos_congr : ∫ z in Set.Ioi (0 : ℝ), |z| * gaussianPDFReal 0 1 z =
      ∫ z in Set.Ioi (0 : ℝ), z * gaussianPDFReal 0 1 z :=
    setIntegral_congr_fun measurableSet_Ioi fun z hz => by rw [abs_of_pos hz]
  rw [hpos_congr, hpos_int]
  rw [Real.sqrt_div zero_le_two, Real.sqrt_mul zero_le_two]
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  have hpi : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  have h2p : 0 < √2 := Real.sqrt_pos.mpr zero_lt_two
  field_simp
  nlinarith

/-- Elementary global lower bound on `p2StableProb`: `1 - √(2 / π) * (c / r) ≤ p2StableProb r c`.
-/
theorem one_sub_le_p2StableProb {r c : ℝ} (hr : 0 < r) (hc : 0 ≤ c) :
    1 - √(2 / π) * (c / r) ≤ p2StableProb r c := by
  have hint_abs : Integrable (fun z : ℝ => |z|) (gaussianReal 0 1) := by
    have hpdf_eq : gaussianPDF 0 1 = fun z => ENNReal.ofReal (gaussianPDFReal 0 1 z) :=
      funext fun _ => rfl
    have hm_pdf : Measurable (fun z : ℝ => ENNReal.ofReal (gaussianPDFReal 0 1 z)) :=
      ENNReal.measurable_ofReal.comp (continuous_gaussianPDFReal 0 1).measurable
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, hpdf_eq,
      integrable_withDensity_iff hm_pdf (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have heq : (fun z : ℝ => |z| * (ENNReal.ofReal (gaussianPDFReal 0 1 z)).toReal) =
        fun z => |z| * gaussianPDFReal 0 1 z := funext fun z => by
      rw [ENNReal.toReal_ofReal (gaussianPDFReal_pos 0 1 z one_ne_zero).le]
    simpa only [smul_eq_mul, mul_comm (ENNReal.ofReal _).toReal, heq] using
      integrable_abs_mul_gaussianPDFReal
  have hint_lin : Integrable (fun z : ℝ => 1 - c * |z| / r) (gaussianReal 0 1) := by
    have heq : (fun z : ℝ => 1 - c * |z| / r) = fun z => 1 - (c / r) * |z| := funext fun z => by
      ring
    rw [heq]
    exact (integrable_const (1 : ℝ)).sub (hint_abs.const_mul (c / r))
  have hint_max : Integrable (fun z : ℝ => max (0 : ℝ) (1 - c * |z| / r)) (gaussianReal 0 1) := by
    refine Integrable.of_mem_Icc 0 1
      ((continuous_const.max (continuous_const.sub
        ((continuous_const.mul continuous_abs).div_const r))).aemeasurable)
      (ae_of_all _ fun z => ⟨le_max_left _ _,
        max_le zero_le_one (sub_le_self 1 (div_nonneg (mul_nonneg hc (abs_nonneg z)) hr.le))⟩)
  have hle : ∫ z : ℝ, (1 - c * |z| / r) ∂(gaussianReal 0 1) ≤ p2StableProb r c :=
    integral_mono hint_lin hint_max fun z => le_max_right _ _
  have hval : ∫ z : ℝ, (1 - c * |z| / r) ∂(gaussianReal 0 1) = 1 - √(2 / π) * (c / r) := by
    have heq : (fun z : ℝ => 1 - c * |z| / r) = fun z => 1 - (c / r) * |z| := funext fun z => by
      ring
    rw [heq, integral_sub (integrable_const 1) (hint_abs.const_mul (c / r)),
      integral_const, integral_const_mul, integral_abs_gaussianReal_zero_one]
    simp [mul_comm]
  linarith

/-- Elementary global upper bound on `p2StableProb`:
`p2StableProb r c ≤ 1 - √(2 / π) * (c / r) * (1 - exp (-(r / c) ^ 2 / 2))`. -/
theorem p2StableProb_le_one_sub_exp {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    p2StableProb r c ≤ 1 - √(2 / π) * (c / r) * (1 - Real.exp (-((r / c) ^ 2) / 2)) := by
  rw [p2StableProb_eq_sub hr hc]
  have h1 : (gaussianReal 0 1).real (Set.Icc (-r / c) (r / c)) ≤ 1 := measureReal_le_one
  linarith

/-- **Datar–Immorlica–Indyk–Mirrokni `ρ < 1 / c` bound** (`main.tex:455, 837`): for any
distance `R > 0` and contrast `c > 1`, Gaussian `p = 2` LSH achieves `ρ(P(R), P(cR)) < 1 / c`
for all sufficiently large quantization widths `r`. -/
theorem exists_r_lshRho_p2Stable_lt_inv {R c : ℝ} (hR : 0 < R) (hc : 1 < c) :
    ∃ r₀ > 0, ∀ r ≥ r₀, lshRho (drpCollisionProb r R) (drpCollisionProb r (c * R)) < 1 / c := by
  have hc0 : 0 < c := zero_lt_one.trans hc
  have hcm1 : 0 < c - 1 := sub_pos.mpr hc
  set K : ℝ := √(2 / π)
  have hK : 0 < K := Real.sqrt_pos.mpr (div_pos two_pos Real.pi_pos)
  set u₀ : ℝ := max 2 (max (4 * K) (128 * c / ((c - 1) * K) + 1))
  have hu₀_pos : 0 < u₀ := lt_of_lt_of_le two_pos (le_max_left _ _)
  refine ⟨u₀ * (c * R), by positivity, fun r hr => ?_⟩
  have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr
  set u : ℝ := r / (c * R)
  have hu_ge : u₀ ≤ u := (le_div_iff₀ (by positivity)).mpr hr
  have hu_ge2 : 2 ≤ u := (le_max_left _ _).trans hu_ge
  have hu_pos : 0 < u := lt_of_lt_of_le two_pos hu_ge2
  have hu_ge4K : 4 * K ≤ u := ((le_max_left _ _).trans (le_max_right _ _)).trans hu_ge
  have hu_gt_big : 128 * c / ((c - 1) * K) < u := by
    have h1 : 128 * c / ((c - 1) * K) + 1 ≤ u :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hu_ge
    linarith
  set a : ℝ := K * (R / r)
  have ha_eq : a = K / (c * u) := by
    simp only [a, u]
    field_simp
  have ha_pos : 0 < a := by positivity
  have hca_eq : c * a = K / u := by
    rw [ha_eq]
    field_simp
  have hca_le : c * a ≤ 1 / 4 := by
    rw [hca_eq, div_le_div_iff₀ hu_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  have ha_le : a ≤ 1 / 4 := by
    have : a ≤ c * a := le_mul_of_one_le_left ha_pos.le hc.le
    linarith
  -- Step 1: Lower bound on f(a) = (1 - a)^c - (1 - c * a) via MVT.
  set f : ℝ → ℝ := fun t => (1 - t) ^ c - (1 - c * t)
  have hf_deriv : ∀ t ∈ Set.Icc (0 : ℝ) a,
      HasDerivAt f (c * (1 - (1 - t) ^ (c - 1))) t := by
    intro t ht
    have h1mt : 0 < 1 - t := by linarith [ht.2]
    have hsub1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    have hpow : HasDerivAt (fun s : ℝ => (1 - s) ^ c) (c * (1 - t) ^ (c - 1) * (-1)) t :=
      (hsub1.rpow_const (Or.inl h1mt.ne')).congr_deriv (by ring)
    have hlin : HasDerivAt (fun s : ℝ => 1 - c * s) (-c) t := by
      have hcm : HasDerivAt (fun s : ℝ => c * s) c t := by
        simpa using (hasDerivAt_id t).const_mul c
      simpa using hcm.const_sub (1 : ℝ)
    exact (hpow.sub hlin).congr_deriv (by ring)
  have hf_half_nonneg : 0 ≤ f (a / 2) := by
    have hf0 : f 0 = 0 := by simp [f]
    rw [← hf0]
    have hcont : ContinuousOn f (Set.Icc 0 (a / 2)) :=
      fun t ht => (hf_deriv t ⟨ht.1, ht.2.trans (by linarith)⟩).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f _ (by linarith : (0 : ℝ) < a / 2)
      hcont (fun t ht => hf_deriv t ⟨ht.1.le, ht.2.le.trans (by linarith)⟩)
    have h1mξ_le : 1 - ξ ≤ 1 := by linarith [hξ.1]
    have h1mξ_pos : 0 ≤ 1 - ξ := by linarith [hξ.2]
    have hpow_le : (1 - ξ) ^ (c - 1) ≤ 1 := Real.rpow_le_one h1mξ_pos h1mξ_le hcm1.le
    have hder_nonneg : 0 ≤ c * (1 - (1 - ξ) ^ (c - 1)) := mul_nonneg hc0.le (sub_nonneg.mpr hpow_le)
    have hmul := (eq_div_iff (by linarith : a / 2 - 0 ≠ 0)).mp hslope
    nlinarith
  have hf_a_ge : c * (c - 1) * a ^ 2 / 8 ≤ f a := by
    have hcont : ContinuousOn f (Set.Icc (a / 2) a) := fun t ht =>
      (hf_deriv t ⟨(by linarith : (0 : ℝ) ≤ a / 2).trans ht.1, ht.2⟩).continuousAt
        |>.continuousWithinAt
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f _ (by linarith : a / 2 < a)
      hcont (fun t ht => hf_deriv t ⟨(by linarith : (0 : ℝ) ≤ a / 2).trans ht.1.le, ht.2.le⟩)
    have hξ_pos : 0 < ξ := lt_trans (by positivity) hξ.1
    have h1mξ_pos : 0 < 1 - ξ := by linarith [hξ.2]
    have h1mξ_exp : 1 - ξ ≤ Real.exp (-ξ) := Real.one_sub_le_exp_neg ξ
    have hpow_exp : (1 - ξ) ^ (c - 1) ≤ Real.exp (-((c - 1) * ξ)) := by
      calc (1 - ξ) ^ (c - 1) ≤ (Real.exp (-ξ)) ^ (c - 1) :=
            Real.rpow_le_rpow h1mξ_pos.le h1mξ_exp hcm1.le
        _ = Real.exp (-ξ * (c - 1)) := (Real.exp_mul (-ξ) (c - 1)).symm
        _ = Real.exp (-((c - 1) * ξ)) := by congr 1; ring
    have hexp_inv : Real.exp (-((c - 1) * ξ)) ≤ (1 + (c - 1) * ξ)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp ((c - 1) * ξ)])
    have h1_sub : (c - 1) * ξ / (1 + (c - 1) * ξ) ≤ 1 - (1 - ξ) ^ (c - 1) := by
      have hpos : 0 < 1 + (c - 1) * ξ := by positivity
      have hident : 1 - (1 + (c - 1) * ξ)⁻¹ = (c - 1) * ξ / (1 + (c - 1) * ξ) := by
        field_simp
        ring
      linarith [hpow_exp.trans hexp_inv]
    have hdenom_le : 1 + (c - 1) * ξ ≤ 2 := by
      have : (c - 1) * ξ ≤ c * a := by nlinarith [hξ.2]
      linarith
    have hder_lb : c * ((c - 1) * (a / 2) / 2) ≤ c * (1 - (1 - ξ) ^ (c - 1)) := by
      refine mul_le_mul_of_nonneg_left ?_ hc0.le
      calc (c - 1) * (a / 2) / 2
          ≤ (c - 1) * ξ / (1 + (c - 1) * ξ) := by
            refine div_le_div₀ (by positivity) (by nlinarith [hξ.1])
              (by positivity) hdenom_le
        _ ≤ 1 - (1 - ξ) ^ (c - 1) := h1_sub
    have hsub_eq : f a - f (a / 2) = c * (1 - (1 - ξ) ^ (c - 1)) * (a - a / 2) := by
      have := (eq_div_iff (by linarith : a - a / 2 ≠ 0)).mp hslope
      linarith
    have hdiff_lb : c * (c - 1) * a ^ 2 / 8 ≤ f a - f (a / 2) := by
      rw [hsub_eq]
      nlinarith
    linarith
  -- Step 2: Upper bound on c * a * exp(-u^2 / 2).
  have hexp_ub : Real.exp (-(u ^ 2) / 2) ≤ 16 / u ^ 4 := by
    have hhalf : u ^ 2 / 4 ≤ Real.exp (u ^ 2 / 4) :=
      (Real.add_one_le_exp (u ^ 2 / 4)).trans' (by linarith)
    have hsq : u ^ 4 / 16 ≤ Real.exp (u ^ 2 / 2) := by
      have : (u ^ 2 / 4) ^ 2 ≤ (Real.exp (u ^ 2 / 4)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hhalf 2
      have hexp2 : (Real.exp (u ^ 2 / 4)) ^ 2 = Real.exp (u ^ 2 / 2) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [hexp2] at this
      linarith [show (u ^ 2 / 4) ^ 2 = u ^ 4 / 16 by ring]
    rw [neg_div, Real.exp_neg, le_div_iff₀ (by positivity)]
    have h1 : (Real.exp (u ^ 2 / 2))⁻¹ * (u ^ 4 / 16) ≤ 1 := by
      rw [inv_mul_le_iff₀ (Real.exp_pos _), mul_one]
      exact hsq
    linarith
  have htail_lt : c * a * Real.exp (-(u ^ 2) / 2) < c * (c - 1) * a ^ 2 / 8 := by
    have hca_pos : 0 < c * a := by positivity
    have h1 : c * a * Real.exp (-(u ^ 2) / 2) ≤ c * a * (16 / u ^ 4) :=
      mul_le_mul_of_nonneg_left hexp_ub hca_pos.le
    have hu_cube : 128 * c / ((c - 1) * K) < u ^ 3 := by
      have hu1 : 1 ≤ u ^ 2 := by nlinarith
      nlinarith
    have h2 : c * a * (16 / u ^ 4) < c * (c - 1) * a ^ 2 / 8 := by
      rw [hca_eq, ha_eq]
      have hcu : 0 < c * u := by positivity
      have htarget : 128 * c < (c - 1) * K * u ^ 3 := by
        have := (div_lt_iff₀ (mul_pos hcm1 hK)).mp hu_cube
        linarith
      have hlhs : K / u * (16 / u ^ 4) = 16 * K / u ^ 5 := by ring
      have hrhs : c * (c - 1) * (K / (c * u)) ^ 2 / 8 = (c - 1) * K ^ 2 / (8 * c * u ^ 2) := by
        field_simp
      rw [hlhs, hrhs, div_lt_div_iff₀ (by positivity) (by positivity)]
      have hmul : 16 * K * (8 * c * u ^ 2) = (128 * c) * (K * u ^ 2) := by ring
      have hmul2 : (c - 1) * K ^ 2 * u ^ 5 = ((c - 1) * K * u ^ 3) * (K * u ^ 2) := by ring
      rw [hmul, hmul2]
      exact mul_lt_mul_of_pos_right htarget (by positivity)
    exact lt_of_le_of_lt h1 h2
  -- Step 3: Deduce p₂ < p₁ ^ c, hence lshRho p₁ p₂ < 1 / c.
  set p₁ : ℝ := drpCollisionProb r R
  set p₂ : ℝ := drpCollisionProb r (c * R)
  have hp₁_ge : 1 - a ≤ p₁ := one_sub_le_p2StableProb hr_pos hR.le
  have hp₂_le : p₂ ≤ 1 - c * a * (1 - Real.exp (-(u ^ 2) / 2)) := by
    have h := p2StableProb_le_one_sub_exp hr_pos (mul_pos hc0 hR)
    have hca : √(2 / π) * (c * R / r) = c * a := by simp only [a, K]; ring
    have hu_eq : r / (c * R) = u := rfl
    rw [hca, hu_eq] at h
    exact h
  have hp₂_lt : p₂ < p₁ ^ c := by
    have h1ma_nonneg : 0 ≤ 1 - a := by linarith
    have hpow_mono : (1 - a) ^ c ≤ p₁ ^ c := Real.rpow_le_rpow h1ma_nonneg hp₁_ge hc0.le
    have hstrict : 1 - c * a * (1 - Real.exp (-(u ^ 2) / 2)) < (1 - a) ^ c := by
      have : f a = (1 - a) ^ c - (1 - c * a) := rfl
      linarith
    exact lt_of_le_of_lt hp₂_le (lt_of_lt_of_le hstrict hpow_mono)
  have hp₁_pos : 0 < p₁ := p2StableProb_pos hr_pos hR.le
  have hp₂_pos : 0 < p₂ := p2StableProb_pos hr_pos (mul_pos hc0 hR).le
  have hp₂_lt_one : p₂ < 1 := by
    have h := p2StableProb_strictAnti hr_pos le_rfl (mul_pos hc0 hR)
    rwa [p2StableProb_zero] at h
  have hlog2_pos : 0 < Real.log (1 / p₂) := by
    rw [one_div, Real.log_inv]
    exact neg_pos.mpr (Real.log_neg hp₂_pos hp₂_lt_one)
  rw [lshRho, Cslib.DataStructure.NearNeighbor.rho, div_lt_div_iff₀ hlog2_pos hc0, one_mul]
  have hlog_lt : Real.log p₂ < c * Real.log p₁ := by
    rw [← Real.log_rpow hp₁_pos]
    exact Real.log_lt_log hp₂_pos hp₂_lt
  rw [one_div, one_div, Real.log_inv, Real.log_inv]
  linarith

/-- Converse for small quantization width `r`: for any `R > 0` and `c > 1`, Gaussian `p = 2` LSH
has `ρ(P(R), P(cR)) > 1 / c` when `r` is sufficiently small (showing that `ρ ≤ 1 / c` in
`main.tex:455, 837` requires an appropriately chosen quantization width `r`). -/
theorem exists_r_lshRho_p2Stable_gt_inv {R c : ℝ} (hR : 0 < R) (hc : 1 < c) :
    ∃ r > 0, 1 / c < lshRho (drpCollisionProb r R) (drpCollisionProb r (c * R)) := by
  have hc0 : 0 < c := zero_lt_one.trans hc
  have hcm1 : 0 < c - 1 := sub_pos.mpr hc
  set g1 : ℝ := gaussianPDFReal 0 1 1
  have hg1 : 0 < g1 := gaussianPDFReal_pos 0 1 1 one_ne_zero
  set B : ℝ := g1 * R ^ (c - 1) / c
  have hB : 0 < B := by positivity
  set r : ℝ := min (c * R) ((B / 2) ^ (1 / (c - 1)))
  have hr_pos : 0 < r := lt_min (mul_pos hc0 hR) (Real.rpow_pos_of_pos (by positivity) _)
  refine ⟨r, hr_pos, ?_⟩
  set p₁ : ℝ := drpCollisionProb r R
  set p₂ : ℝ := drpCollisionProb r (c * R)
  have hp₁_pos : 0 < p₁ := p2StableProb_pos hr_pos hR.le
  have hp₂_pos : 0 < p₂ := p2StableProb_pos hr_pos (mul_pos hc0 hR).le
  have hp₂_lt_one : p₂ < 1 := by
    have h := p2StableProb_strictAnti hr_pos le_rfl (mul_pos hc0 hR)
    rwa [p2StableProb_zero] at h
  -- Upper bound: p₁ ≤ r / R.
  have hp₁_le : p₁ ≤ r / R := by
    rw [show p₁ = p2StableProb r R from rfl, p2StableProb_eq_integral hr_pos hR]
    have hbd : ∀ t ∈ Set.Icc (0 : ℝ) r,
        (2 / R) * gaussianPDFReal 0 1 (t / R) * (1 - t / r) ≤ (2 / R) * (1 - t / r) := by
      intro t ht
      have h1mt : 0 ≤ 1 - t / r := sub_nonneg.mpr ((div_le_one hr_pos).mpr ht.2)
      have hpdf_le : gaussianPDFReal 0 1 (t / R) ≤ 1 := by
        have h1 := gaussianPDFReal_le 0 1 (t / R)
        have h2pi : (1 : ℝ) ≤ 2 * π * (1 : ℝ≥0) := by
          simp only [NNReal.coe_one, mul_one]; linarith [Real.pi_gt_three]
        exact h1.trans (inv_le_one_of_one_le₀ (by simpa using Real.sqrt_le_sqrt h2pi))
      have hmul : (2 / R) * gaussianPDFReal 0 1 (t / R) ≤ 2 / R :=
        mul_le_of_le_one_right (by positivity) hpdf_le
      exact mul_le_mul_of_nonneg_right hmul h1mt
    have hint1 : IntervalIntegrable
        (fun t : ℝ => (2 / R) * gaussianPDFReal 0 1 (t / R) * (1 - t / r)) volume 0 r :=
      Continuous.intervalIntegrable
        (((continuous_const.mul ((continuous_gaussianPDFReal 0 1).comp
          (continuous_id.div_const R)))).mul (continuous_const.sub (continuous_id.div_const r))) 0 r
    have hint2 : IntervalIntegrable (fun t : ℝ => (2 / R) * (1 - t / r)) volume 0 r :=
      Continuous.intervalIntegrable
        (continuous_const.mul (continuous_const.sub (continuous_id.div_const r))) 0 r
    have hle := intervalIntegral.integral_mono_on hr_pos.le hint1 hint2 hbd
    have hval : ∫ t in (0 : ℝ)..r, (2 / R) * (1 - t / r) = r / R := by
      have hd : ∀ t ∈ Set.uIcc (0 : ℝ) r,
          HasDerivAt (fun s : ℝ => (2 / R) * (s - s ^ 2 / (2 * r)))
            ((2 / R) * (1 - t / r)) t := fun t _ => by
        have h1 : HasDerivAt (fun s : ℝ => s - s ^ 2 / (2 * r)) (1 - t / r) t := by
          refine ((hasDerivAt_id t).sub (((hasDerivAt_pow 2 t).div_const (2 * r)))).congr_deriv ?_
          field_simp
          ring
        exact (h1.const_mul (2 / R)).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint2]
      field_simp
      ring
    linarith
  -- Lower bound: p₂ ≥ (g1 / (c * R)) * r.
  have hp₂_ge : g1 / (c * R) * r ≤ p₂ := by
    rw [show p₂ = p2StableProb r (c * R) from rfl, p2StableProb_eq_integral hr_pos (mul_pos hc0 hR)]
    have hr_le : r ≤ c * R := min_le_left _ _
    have hbd : ∀ t ∈ Set.Icc (0 : ℝ) r,
        (2 / (c * R)) * g1 * (1 - t / r) ≤
          (2 / (c * R)) * gaussianPDFReal 0 1 (t / (c * R)) * (1 - t / r) := by
      intro t ht
      have h1mt : 0 ≤ 1 - t / r := sub_nonneg.mpr ((div_le_one hr_pos).mpr ht.2)
      have ht_le1 : t / (c * R) ≤ 1 := (div_le_one (mul_pos hc0 hR)).mpr (ht.2.trans hr_le)
      have ht_nonneg : 0 ≤ t / (c * R) := div_nonneg ht.1 (mul_pos hc0 hR).le
      have hpdf_ge : g1 ≤ gaussianPDFReal 0 1 (t / (c * R)) := by
        simp only [g1, gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]
        gcongr
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpdf_ge (by positivity)) h1mt
    have hint1 : IntervalIntegrable (fun t : ℝ => (2 / (c * R)) * g1 * (1 - t / r)) volume 0 r :=
      Continuous.intervalIntegrable
        (continuous_const.mul (continuous_const.sub (continuous_id.div_const r))) 0 r
    have hint2 : IntervalIntegrable
        (fun t : ℝ => (2 / (c * R)) * gaussianPDFReal 0 1 (t / (c * R)) * (1 - t / r))
        volume 0 r :=
      Continuous.intervalIntegrable
        (((continuous_const.mul ((continuous_gaussianPDFReal 0 1).comp
          (continuous_id.div_const (c * R))))).mul
          (continuous_const.sub (continuous_id.div_const r))) 0 r
    have hle := intervalIntegral.integral_mono_on hr_pos.le hint1 hint2 hbd
    have hval : ∫ t in (0 : ℝ)..r, (2 / (c * R)) * g1 * (1 - t / r) = g1 / (c * R) * r := by
      have hd : ∀ t ∈ Set.uIcc (0 : ℝ) r,
          HasDerivAt (fun s : ℝ => (2 / (c * R)) * g1 * (s - s ^ 2 / (2 * r)))
            ((2 / (c * R)) * g1 * (1 - t / r)) t := fun t _ => by
        have h1 : HasDerivAt (fun s : ℝ => s - s ^ 2 / (2 * r)) (1 - t / r) t := by
          refine ((hasDerivAt_id t).sub (((hasDerivAt_pow 2 t).div_const (2 * r)))).congr_deriv ?_
          field_simp
          ring
        exact (h1.const_mul ((2 / (c * R)) * g1)).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint1]
      field_simp
      ring
    linarith
  -- Compare p₁ ^ c < p₂.
  have hr_pow : r ^ (c - 1) ≤ B / 2 := by
    have hle : r ≤ (B / 2) ^ (1 / (c - 1)) := min_le_right _ _
    calc r ^ (c - 1) ≤ ((B / 2) ^ (1 / (c - 1))) ^ (c - 1) :=
          Real.rpow_le_rpow hr_pos.le hle hcm1.le
      _ = (B / 2) ^ ((1 / (c - 1)) * (c - 1)) := (Real.rpow_mul (by positivity) _ _).symm
      _ = B / 2 := by rw [one_div_mul_cancel hcm1.ne', Real.rpow_one]
  have hp₁_pow_lt : p₁ ^ c < p₂ := by
    have hpow1 : p₁ ^ c ≤ (r / R) ^ c := Real.rpow_le_rpow hp₁_pos.le hp₁_le hc0.le
    have hpow2 : (r / R) ^ c = r * (r ^ (c - 1) / R ^ c) := by
      rw [Real.div_rpow hr_pos.le hR.le, mul_div_assoc', ← Real.rpow_one_add' hr_pos.le]
      · congr 2; ring
      · linarith
    have hpow3 : r ^ (c - 1) / R ^ c < g1 / (c * R) := by
      rw [div_lt_div_iff₀ (Real.rpow_pos_of_pos hR c) (mul_pos hc0 hR)]
      have hRc : R ^ c = R * R ^ (c - 1) := by
        rw [← Real.rpow_one_add' hR.le (by linarith)]
        congr 1; ring
      have hB_lt : r ^ (c - 1) < B := lt_of_le_of_lt hr_pow (by linarith)
      have hmul := (lt_div_iff₀ hc0).mp (show r ^ (c - 1) < g1 * R ^ (c - 1) / c from hB_lt)
      rw [hRc]
      nlinarith
    have hlt : (r / R) ^ c < g1 / (c * R) * r := by
      rw [hpow2, mul_comm (g1 / (c * R))]
      exact mul_lt_mul_of_pos_left hpow3 hr_pos
    exact lt_of_le_of_lt hpow1 (lt_of_lt_of_le hlt hp₂_ge)
  have hlog2_pos : 0 < Real.log (1 / p₂) := by
    rw [one_div, Real.log_inv]
    exact neg_pos.mpr (Real.log_neg hp₂_pos hp₂_lt_one)
  rw [lshRho, Cslib.DataStructure.NearNeighbor.rho, div_lt_div_iff₀ hc0 hlog2_pos, one_mul]
  have hlog_lt : c * Real.log p₁ < Real.log p₂ := by
    rw [← Real.log_rpow hp₁_pos]
    exact Real.log_lt_log (Real.rpow_pos_of_pos hp₁_pos c) hp₁_pow_lt
  rw [one_div, one_div, Real.log_inv, Real.log_inv]
  linarith

end Papers.arxiv_2502_14446
