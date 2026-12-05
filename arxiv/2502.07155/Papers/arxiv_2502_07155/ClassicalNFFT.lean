module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melanie Kircheis, Daniel Potts,
   "Nonequispaced fast Fourier transforms for bandlimited functions", arXiv:2502.07155,
   https://arxiv.org/abs/2502.07155. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.Fourier.Torus.Periodization

import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Classical Nonequispaced Fast Fourier Transform on the Unit Torus

This module develops the geometric, lattice, periodization, and matrix-factorization foundations
for the classical nonequispaced fast Fourier transform (NFFT) on the `d`-torus
`\mathbb{T}^d = (\mathbb{R}/\mathbb{Z})^d`, together with the non-periodic localized index sets and
coset decompositions needed for comparison with regularized Shannon sampling.

## Main declarations

* `Papers.arxiv_2502_07155.intVec`, `Papers.arxiv_2502_07155.gridPoint`,
  `Papers.arxiv_2502_07155.toTorus`, `Papers.arxiv_2502_07155.torusGridPoint`: lattice vectors,
  equispaced grid points `\boldsymbol{\ell}/L`, quotient projection `\mathbb{R}^d \to \mathbb{T}^d`,
  and character evaluation `Papers.arxiv_2502_07155.mFourier_toTorus`.
* `Papers.arxiv_2502_07155.closedCube`, `Papers.arxiv_2502_07155.halfOpenCube`: cubes
  `[-r, r]^d` and `[-r, r)^d` and `Papers.arxiv_2502_07155.halfOpenCube_ae_eq_closedCube`.
* `Papers.arxiv_2502_07155.freqIndexSet`, `Papers.arxiv_2502_07155.freqCosetEquiv`,
  `Papers.arxiv_2502_07155.nonperiodicIndexSet`: frequency cube
  `\mathcal{I}_{\boldsymbol{M}} = \mathbb{Z}^d \cap [-M/2, M/2)^d`, aliasing coset bijection, and
  non-periodic localized index set `\mathcal{J}_{\boldsymbol{L}, m}(\boldsymbol{x})`.
* `Papers.arxiv_2502_07155.trigPolyEval`, `Papers.arxiv_2502_07155.nfftMatrixA`,
  `Papers.arxiv_2502_07155.oversampledBandwidth`, `Papers.arxiv_2502_07155.periodizeReal`,
  `Papers.arxiv_2502_07155.periodicIndexSet`: trigonometric polynomial evaluation, Fourier matrix
  `\boldsymbol{A}`, oversampled bandwidth `M_\sigma`, real periodization `\tilde{\varphi}`, and
  periodic localized index set `\mathcal{I}_{\boldsymbol{L}, m}(\boldsymbol{x})`.
* `Papers.arxiv_2502_07155.nfftStep1`, `Papers.arxiv_2502_07155.nfftStep2`,
  `Papers.arxiv_2502_07155.nfftStep3`, `Papers.arxiv_2502_07155.nfftApprox`,
  `Papers.arxiv_2502_07155.nfftMatrixD`, `Papers.arxiv_2502_07155.nfftMatrixF`,
  `Papers.arxiv_2502_07155.nfftMatrixB`: classical NFFT algorithm and sparse factorization
  `\boldsymbol{B}\boldsymbol{F}\boldsymbol{D}` (`Papers.arxiv_2502_07155.nfftApprox_eq_mulVec`,
  `Papers.arxiv_2502_07155.nfftMatrixBFD_apply`).

## Source correspondence

* Section 1 (`\mathcal{I}_{\boldsymbol{M}}`, `\mathbb{T}^d`): `freqIndexSet`, `card_freqIndexSet`,
  `toTorus`, `mFourier_toTorus`, `closedCube`, `halfOpenCube`, `halfOpenCube_ae_eq_closedCube`.
* Section 2, `\eqref{eq:nfft}`, Algorithm 2.1, `\eqref{eq:matrix_D}`,
  `\eqref{eq:matrix_F}`, `\eqref{eq:matrix_B}`, `\eqref{eq:indexset_x}`, `\eqref{eq:approx_nfft}`:
  `trigPolyEval`, `nfftMatrixA`, `trigPolyEval_eq_mulVec`, `oversampledBandwidth`, `periodizeReal`,
  `nfftStep1`, `nfftStep2`, `nfftStep3`, `nfftApprox`, `nfftMatrixD`, `nfftMatrixF`, `nfftMatrixB`,
  `periodicIndexSet`, `card_periodicIndexSet_le`, `card_filter_nfftMatrixB_ne_zero_le`,
  `nfftApprox_eq_mulVec`, `nfftMatrixBFD_apply`.
* Section 4 (lines 670–678, `\eqref{eq:indexset_x_nonperiodic}`): `freqCosetEquiv`,
  `tsum_eq_sum_freqIndexSet_add_tsum_ne_zero`, `nonperiodicIndexSet`, `card_nonperiodicIndexSet_le`,
  `nonperiodicIndexSet_subset_freqIndexSet`.
* Section 5 (lines 866–868, `\eqref{eq:approx_exp_nfft}`):
  `periodicIndexSet_toTorus_eq_nonperiodicIndexSet`, `periodizeReal_toTorus_sub_eq`,
  `nfftMatrixB_toTorus_apply`, `nfftMatrixBFD_apply_sum_freqIndexSet`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2502_07155

/-! ### 1. Euclidean, Lattice, Cube, and Torus Primitives -/

/-- Embeds an integer multi-index `k : Fin d → ℤ` into `EuclideanSpace ℝ (Fin d)`. -/
def intVec {d : ℕ} (k : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ (k i : ℝ)

theorem intVec_def {d : ℕ} (k : Fin d → ℤ) : intVec k = WithLp.toLp 2 fun i ↦ (k i : ℝ) := by rfl

@[simp, grind =] theorem intVec_apply {d : ℕ} (k : Fin d → ℤ) (i : Fin d) :
    intVec k i = (k i : ℝ) := by rfl

@[simp] theorem intVec_zero (d : ℕ) : intVec (0 : Fin d → ℤ) = 0 := by ext i; simp

@[simp] theorem intVec_add {d : ℕ} (k ℓ : Fin d → ℤ) : intVec (k + ℓ) = intVec k + intVec ℓ := by
  ext i; simp

@[simp] theorem intVec_neg {d : ℕ} (k : Fin d → ℤ) : intVec (-k) = -intVec k := by ext i; simp

@[simp] theorem intVec_sub {d : ℕ} (k ℓ : Fin d → ℤ) : intVec (k - ℓ) = intVec k - intVec ℓ := by
  ext i; simp

/-- Real Euclidean inner product with an integer lattice vector. -/
@[simp] theorem inner_intVec_apply {d : ℕ} (k : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪intVec k, x⟫_ℝ = ∑ i : Fin d, (k i : ℝ) * x i := by simp [PiLp.inner_apply, mul_comm]

/-- Scaled equispaced grid point `\boldsymbol{\ell} / L` in `EuclideanSpace ℝ (Fin d)`. -/
def gridPoint {d : ℕ} (L : ℕ) (ℓ : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) := (L : ℝ)⁻¹ • intVec ℓ

theorem gridPoint_def {d : ℕ} (L : ℕ) (ℓ : Fin d → ℤ) : gridPoint L ℓ = (L : ℝ)⁻¹ • intVec ℓ := by
  rfl

@[simp, grind =] theorem gridPoint_apply {d : ℕ} (L : ℕ) (ℓ : Fin d → ℤ) (i : Fin d) :
    gridPoint L ℓ i = (ℓ i : ℝ) / (L : ℝ) := by simp [gridPoint, div_eq_inv_mul]

@[simp] theorem gridPoint_zero_right {d : ℕ} (L : ℕ) : gridPoint L (0 : Fin d → ℤ) = 0 := by
  ext i; simp

/-- Canonical quotient map from `EuclideanSpace ℝ (Fin d)` onto the `d`-dimensional unit torus
`UnitAddTorus (Fin d) = (ℝ / ℤ)^d`. -/
def toTorus {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : UnitAddTorus (Fin d) :=
  fun i ↦ (x i : UnitAddCircle)

theorem toTorus_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    toTorus x = fun i ↦ (x i : UnitAddCircle) := by rfl

@[simp, grind =] theorem toTorus_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    toTorus x i = (x i : UnitAddCircle) := by rfl

@[simp] theorem toTorus_zero (d : ℕ) : toTorus (0 : EuclideanSpace ℝ (Fin d)) = 0 := by ext i; simp

@[simp] theorem toTorus_add {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    toTorus (x + y) = toTorus x + toTorus y := by ext i; simp

@[simp] theorem toTorus_neg {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : toTorus (-x) = -toTorus x := by
  ext i; simp

@[simp] theorem toTorus_sub {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    toTorus (x - y) = toTorus x - toTorus y := by ext i; simp

/-- Every point of the `d`-dimensional unit torus lifts to `EuclideanSpace ℝ (Fin d)`. -/
theorem toTorus_surjective {d : ℕ} : Function.Surjective (toTorus (d := d)) := fun z ↦ by
  obtain ⟨y, hy⟩ := TauCeti.UnitAddTorus.surjective_coe z; exact ⟨WithLp.toLp 2 y, hy⟩

/-- Every integer lattice vector projects to `0` in `UnitAddTorus (Fin d)`. -/
@[simp] theorem toTorus_intVec {d : ℕ} (z : Fin d → ℤ) : toTorus (intVec z) = 0 := by ext i; simp

/-- Translating a point in `EuclideanSpace ℝ (Fin d)` by an integer lattice vector leaves its
projection in `UnitAddTorus (Fin d)` unchanged. -/
theorem toTorus_add_intVec {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (z : Fin d → ℤ) :
    toTorus (x + intVec z) = toTorus x := by simp

/-- Subtracting an integer lattice vector in `EuclideanSpace ℝ (Fin d)` leaves its torus
projection unchanged. -/
theorem toTorus_sub_intVec {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (z : Fin d → ℤ) :
    toTorus (x - intVec z) = toTorus x := by simp

/-- Torus differences lift to Euclidean differences. -/
theorem toTorus_sub_eq_toTorus_sub {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    toTorus x - toTorus y = toTorus (x - y) := (toTorus_sub x y).symm

/-- Two Euclidean vectors project to the same point of `UnitAddTorus (Fin d)` if and only if they
differ by an integer lattice vector. -/
theorem toTorus_eq_iff {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)} :
    toTorus x = toTorus y ↔ ∃ z : Fin d → ℤ, y = x + intVec z := by
  rw [toTorus_def, toTorus_def, TauCeti.UnitAddTorus.coe_eq_coe_iff]
  refine ⟨fun ⟨z, hz⟩ ↦ ⟨z, ?_⟩, fun ⟨z, hz⟩ ↦ ⟨z, ?_⟩⟩
  · ext i; exact congr_fun hz i
  · ext i; simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) hz

/-- Evaluating the multivariate Fourier character `UnitAddTorus.mFourier k` at `toTorus x` yields
the complex exponential `\exp(2\pi i \langle k, x \rangle)`. -/
@[simp]
theorem mFourier_toTorus {d : ℕ} (k : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    UnitAddTorus.mFourier k (toTorus x) =
      Complex.exp (2 * Real.pi * Complex.I * (⟪intVec k, x⟫_ℝ : ℂ)) := by
  rw [UnitAddTorus.mFourier]
  change (∏ i : Fin d, fourier (k i) (x i : AddCircle (1 : ℝ))) = _
  simp_rw [fourier_coe_apply, Complex.ofReal_one, div_one]
  rw [← Complex.exp_sum, inner_intVec_apply, Complex.ofReal_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  push_cast; ring

/-- Equispaced grid node `\boldsymbol{\ell} / L \pmod{\mathbb{Z}^d}` on `UnitAddTorus (Fin d)`. -/
def torusGridPoint {d : ℕ} (L : ℕ) (ℓ : Fin d → ℤ) : UnitAddTorus (Fin d) :=
  toTorus (gridPoint L ℓ)

theorem torusGridPoint_def {d : ℕ} (L : ℕ) (ℓ : Fin d → ℤ) :
    torusGridPoint L ℓ = toTorus (gridPoint L ℓ) := by rfl

@[simp, grind =] theorem torusGridPoint_apply {d : ℕ} (L : ℕ) (ℓ : Fin d → ℤ) (i : Fin d) :
    torusGridPoint L ℓ i = (((ℓ i : ℝ) / (L : ℝ) : ℝ) : UnitAddCircle) := by simp [torusGridPoint]

/-- Closed coordinate cube `[-r, r]^d` in `EuclideanSpace ℝ (Fin d)`. -/
def closedCube (d : ℕ) (r : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Set.Icc (-r) r}

theorem closedCube_def (d : ℕ) (r : ℝ) :
    closedCube d r = {x | ∀ i : Fin d, x i ∈ Set.Icc (-r) r} := by rfl

@[simp, grind =] theorem mem_closedCube_iff {d : ℕ} {r : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ closedCube d r ↔ ∀ i : Fin d, -r ≤ x i ∧ x i ≤ r := by rfl

/-- The closed cube `[-r, r]^d` is compact in `EuclideanSpace ℝ (Fin d)`. -/
theorem isCompact_closedCube (d : ℕ) (r : ℝ) : IsCompact (closedCube d r) := by
  have heq : closedCube d r = WithLp.toLp 2 '' (Set.univ.pi fun _ : Fin d ↦ Set.Icc (-r) r) := by
    ext x
    exact ⟨fun hx ↦ ⟨WithLp.ofLp x, fun i _ ↦ hx i, rfl⟩,
      fun ⟨y, hy, hxy⟩ i ↦ hxy ▸ hy i (Set.mem_univ i)⟩
  rw [heq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 fun _ : Fin d ↦ ℝ)

/-- The closed cube `[-r, r]^d` is convex in `EuclideanSpace ℝ (Fin d)`. -/
theorem convex_closedCube (d : ℕ) (r : ℝ) : Convex ℝ (closedCube d r) :=
  fun _ hx _ hy _ _ ha hb hab i ↦ convex_Icc (-r) r (hx i) (hy i) ha hb hab

/-- Half-open coordinate cube `[-r, r)^d` in `EuclideanSpace ℝ (Fin d)`. -/
def halfOpenCube (d : ℕ) (r : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Set.Ico (-r) r}

theorem halfOpenCube_def (d : ℕ) (r : ℝ) :
    halfOpenCube d r = {x | ∀ i : Fin d, x i ∈ Set.Ico (-r) r} := by rfl

@[simp, grind =] theorem mem_halfOpenCube_iff {d : ℕ} {r : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ halfOpenCube d r ↔ ∀ i : Fin d, -r ≤ x i ∧ x i < r := by rfl

/-- Every point of the half-open cube `[-r, r)^d` belongs to the closed cube `[-r, r]^d`. -/
theorem halfOpenCube_subset_closedCube (d : ℕ) (r : ℝ) : halfOpenCube d r ⊆ closedCube d r :=
  fun _ hx i ↦ Set.Ico_subset_Icc_self (hx i)

/-- The half-open cube `[-r, r)^d` and the closed cube `[-r, r]^d` agree almost everywhere with
respect to Lebesgue volume on `EuclideanSpace ℝ (Fin d)`. -/
theorem halfOpenCube_ae_eq_closedCube (d : ℕ) (r : ℝ) :
    (halfOpenCube d r : Set (EuclideanSpace ℝ (Fin d))) =ᵐ[volume] closedCube d r := by
  rw [ae_eq_set]
  refine ⟨by rw [sdiff_eq_empty.mpr (halfOpenCube_subset_closedCube d r), measure_empty], ?_⟩
  have hdiff : closedCube d r \ halfOpenCube d r ⊆
      WithLp.ofLp ⁻¹' (Set.Icc (fun _ : Fin d ↦ -r) (fun _ : Fin d ↦ r) \
        (Set.univ.pi fun _ : Fin d ↦ Set.Ico (-r) r)) :=
    fun x ⟨hxc, hxo⟩ ↦ ⟨⟨fun i ↦ (hxc i).1, fun i ↦ (hxc i).2⟩,
      fun h ↦ hxo fun i ↦ h i (Set.mem_univ i)⟩
  refine measure_mono_null hdiff ?_
  have hpi : (Set.univ.pi fun _ : Fin d ↦ Set.Ico (-r) r) =ᵐ[volume]
      Set.Icc (fun _ : Fin d ↦ -r) (fun _ : Fin d ↦ r) := Measure.univ_pi_Ico_ae_eq_Icc
  rw [(PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (measurableSet_Icc.diff (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico)).nullMeasurableSet]
  exact (ae_eq_set.mp hpi).2

/-! ### 2. Frequency Index Set `\mathcal{I}_{\boldsymbol{M}}` and Aliasing Cosets -/

private def freqInterval (M : ℕ) : Finset ℤ := Finset.Ico (-((M : ℤ) / 2)) (((M + 1 : ℕ) : ℤ) / 2)

private lemma mem_freqInterval_iff_two_mul {M : ℕ} {k : ℤ} :
    k ∈ freqInterval M ↔ -(M : ℤ) ≤ 2 * k ∧ 2 * k < (M : ℤ) := by
  simp only [freqInterval, Finset.mem_Ico]; omega

private lemma mem_freqInterval_iff_real {M : ℕ} {k : ℤ} :
    k ∈ freqInterval M ↔ -(M : ℝ) / 2 ≤ (k : ℝ) ∧ (k : ℝ) < (M : ℝ) / 2 := by
  rw [mem_freqInterval_iff_two_mul]
  have h1 : (-(M : ℤ) ≤ 2 * k) ↔ -(M : ℝ) / 2 ≤ (k : ℝ) := by
    rw [← @Int.cast_le ℝ]; push_cast; constructor <;> intro h <;> linarith
  have h2 : (2 * k < (M : ℤ)) ↔ (k : ℝ) < (M : ℝ) / 2 := by
    rw [← @Int.cast_lt ℝ]; push_cast; constructor <;> intro h <;> linarith
  exact and_congr h1 h2

private lemma card_freqInterval (M : ℕ) : (freqInterval M).card = M := by
  simp only [freqInterval, Int.card_Ico]; omega

/-- Multivariate frequency index set
`\mathcal{I}_{\boldsymbol{M}} = \mathbb{Z}^d \cap [-M/2, M/2)^d` represented as a finite set of
integer multi-indices. -/
def freqIndexSet (d M : ℕ) : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d ↦ freqInterval M

theorem freqIndexSet_def (d M : ℕ) :
    freqIndexSet d M = Fintype.piFinset fun _ : Fin d ↦
      Finset.Ico (-((M : ℤ) / 2)) (((M + 1 : ℕ) : ℤ) / 2) := by rfl

@[simp, grind =] theorem mem_freqIndexSet_iff {d M : ℕ} {k : Fin d → ℤ} :
    k ∈ freqIndexSet d M ↔
      ∀ i : Fin d, -(M : ℝ) / 2 ≤ (k i : ℝ) ∧ (k i : ℝ) < (M : ℝ) / 2 := by
  simp [freqIndexSet, mem_freqInterval_iff_real]

/-- For even bandwidth `M`, membership in `freqIndexSet d M` is characterized by integer bounds
`-(M / 2) ≤ k i < M / 2` in every coordinate. -/
theorem mem_freqIndexSet_iff_of_even {d M : ℕ} (hM : Even M) {k : Fin d → ℤ} :
    k ∈ freqIndexSet d M ↔ ∀ i : Fin d, -((M : ℤ) / 2) ≤ k i ∧ k i < (M : ℤ) / 2 := by
  obtain ⟨q, rfl⟩ := hM
  simp only [freqIndexSet, freqInterval, Fintype.mem_piFinset, Finset.mem_Ico]
  exact forall_congr' fun _ ↦ by omega

/-- The cardinality of `\mathcal{I}_{\boldsymbol{M}}` is `M^d`. -/
@[simp] theorem card_freqIndexSet (d M : ℕ) : (freqIndexSet d M).card = M ^ d := by
  simp [freqIndexSet, Fintype.card_piFinset, card_freqInterval]

/-- The frequency index sets `freqIndexSet d M` are monotone in the bandwidth `M`. -/
theorem freqIndexSet_mono {d M₁ M₂ : ℕ} (h : M₁ ≤ M₂) :
    freqIndexSet d M₁ ⊆ freqIndexSet d M₂ := by
  intro k hk
  rw [mem_freqIndexSet_iff] at hk ⊢
  have hcast : (M₁ : ℝ) ≤ (M₂ : ℝ) := Nat.cast_le.mpr h
  exact fun i ↦ ⟨by linarith [(hk i).1], by linarith [(hk i).2]⟩

/-- Every multi-index in `freqIndexSet d M` embeds into the half-open cube `[-M/2, M/2)^d`. -/
theorem intVec_mem_halfOpenCube_of_mem_freqIndexSet {d M : ℕ} {k : Fin d → ℤ}
    (hk : k ∈ freqIndexSet d M) : intVec k ∈ halfOpenCube d ((M : ℝ) / 2) := by
  rw [mem_halfOpenCube_iff]; rw [mem_freqIndexSet_iff] at hk
  exact fun i ↦ ⟨by simpa [neg_div] using (hk i).1, (hk i).2⟩

/-- Every multi-index in `freqIndexSet d M` embeds into the closed cube `[-M/2, M/2]^d`. -/
theorem intVec_mem_closedCube_of_mem_freqIndexSet {d M : ℕ} {k : Fin d → ℤ}
    (hk : k ∈ freqIndexSet d M) : intVec k ∈ closedCube d ((M : ℝ) / 2) :=
  halfOpenCube_subset_closedCube d ((M : ℝ) / 2) (intVec_mem_halfOpenCube_of_mem_freqIndexSet hk)

private def cosetRemainder (Θ : ℕ) (n : ℤ) : ℤ :=
  -((Θ : ℤ) / 2) + (n - -((Θ : ℤ) / 2)) % (Θ : ℤ)

private def cosetQuotient (Θ : ℕ) (n : ℤ) : ℤ :=
  (n - -((Θ : ℤ) / 2)) / (Θ : ℤ)

private lemma cosetRemainder_mem_freqInterval {Θ : ℕ} (hΘ : 0 < Θ) (n : ℤ) :
    cosetRemainder Θ n ∈ freqInterval Θ := by
  simp only [cosetRemainder, freqInterval, Finset.mem_Ico]
  have hΘz : (0 : ℤ) < (Θ : ℤ) := Nat.cast_pos.mpr hΘ
  have := Int.emod_nonneg (n - -((Θ : ℤ) / 2)) hΘz.ne'
  have := Int.emod_lt_of_pos (n - -((Θ : ℤ) / 2)) hΘz
  omega

private lemma cosetRemainder_add_mul_cosetQuotient {Θ : ℕ} (n : ℤ) :
    cosetRemainder Θ n + (Θ : ℤ) * cosetQuotient Θ n = n := by
  simp only [cosetRemainder, cosetQuotient]
  linarith [Int.emod_add_mul_ediv (n - -((Θ : ℤ) / 2)) (Θ : ℤ)]

private lemma cosetRemainder_eq_of_mem {Θ : ℕ} {ℓ : ℤ}
    (hℓ : ℓ ∈ freqInterval Θ) (r : ℤ) : cosetRemainder Θ (ℓ + (Θ : ℤ) * r) = ℓ := by
  simp only [freqInterval, Finset.mem_Ico] at hℓ; simp only [cosetRemainder]
  have hshift : ℓ + (Θ : ℤ) * r - -((Θ : ℤ) / 2) = (ℓ - -((Θ : ℤ) / 2)) + (Θ : ℤ) * r := by ring
  rw [hshift, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]; ring

private lemma cosetQuotient_eq_of_mem {Θ : ℕ} (hΘ : 0 < Θ) {ℓ : ℤ}
    (hℓ : ℓ ∈ freqInterval Θ) (r : ℤ) : cosetQuotient Θ (ℓ + (Θ : ℤ) * r) = r := by
  simp only [freqInterval, Finset.mem_Ico] at hℓ; simp only [cosetQuotient]
  have hΘz : (0 : ℤ) < (Θ : ℤ) := Nat.cast_pos.mpr hΘ
  have hshift : ℓ + (Θ : ℤ) * r - -((Θ : ℤ) / 2) = (ℓ - -((Θ : ℤ) / 2)) + (Θ : ℤ) * r := by ring
  rw [hshift, Int.add_mul_ediv_left _ _ hΘz.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega),
    zero_add]

/-- Aliasing coset decomposition `(\mathcal{I}_{\boldsymbol{\Theta}} \times \mathbb{Z}^d) \simeq
\mathbb{Z}^d` sending `(\boldsymbol{\ell}, \boldsymbol{r})` to
`\boldsymbol{\ell} + \Theta \boldsymbol{r}` for `0 < \Theta`. -/
def freqCosetEquiv (d : ℕ) {Θ : ℕ} (hΘ : 0 < Θ) :
    (freqIndexSet d Θ × (Fin d → ℤ)) ≃ (Fin d → ℤ) where
  toFun p i := p.1.1 i + (Θ : ℤ) * p.2 i
  invFun n := (⟨fun i ↦ cosetRemainder Θ (n i),
      Fintype.mem_piFinset.mpr fun i ↦ cosetRemainder_mem_freqInterval hΘ (n i)⟩,
    fun i ↦ cosetQuotient Θ (n i))
  left_inv := by
    rintro ⟨⟨ℓ, hℓ⟩, r⟩
    have hℓ' := Fintype.mem_piFinset.mp hℓ
    ext i
    · exact cosetRemainder_eq_of_mem (hℓ' i) (r i)
    · exact cosetQuotient_eq_of_mem hΘ (hℓ' i) (r i)
  right_inv n := funext fun i ↦ cosetRemainder_add_mul_cosetQuotient (n i)

@[simp, grind =]
theorem freqCosetEquiv_apply {d Θ : ℕ} (hΘ : 0 < Θ)
    (p : freqIndexSet d Θ × (Fin d → ℤ)) (i : Fin d) :
    freqCosetEquiv d hΘ p i = p.1.1 i + (Θ : ℤ) * p.2 i := by rfl

@[simp]
theorem freqCosetEquiv_zero_right {d Θ : ℕ} (hΘ : 0 < Θ) (k : freqIndexSet d Θ) :
    freqCosetEquiv d hΘ (k, 0) = k.1 := by ext i; simp

/-- A coset representative `(k, r)` lands in `freqIndexSet d Θ` if and only if its shift `r` is
zero. -/
theorem freqCosetEquiv_mem_freqIndexSet_iff {d Θ : ℕ} (hΘ : 0 < Θ)
    (p : freqIndexSet d Θ × (Fin d → ℤ)) :
    freqCosetEquiv d hΘ p ∈ freqIndexSet d Θ ↔ p.2 = 0 := by
  rcases p with ⟨k, r⟩
  constructor
  · intro hmem
    have heq : (freqCosetEquiv d hΘ).symm (freqCosetEquiv d hΘ (k, r)) =
        (freqCosetEquiv d hΘ).symm (freqCosetEquiv d hΘ (⟨_, hmem⟩, 0)) := by
      congr 1; ext i; simp
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at heq
    exact congr_arg Prod.snd heq
  · rintro rfl; simp

/-- Splitting an unconditionally summable series over `\mathbb{Z}^d` into its principal block
`\mathcal{I}_{\boldsymbol{\Theta}}` and nonzero `\Theta`-coset translates. -/
theorem tsum_eq_sum_freqIndexSet_add_tsum_ne_zero {d Θ : ℕ} {E : Type*}
    [NormedAddCommGroup E] [CompleteSpace E] (hΘ : 0 < Θ) {g : (Fin d → ℤ) → E}
    (hg : Summable g) :
    (∑' m : Fin d → ℤ, g m) = (∑ ℓ ∈ freqIndexSet d Θ, g ℓ) +
      ∑' r : {r : Fin d → ℤ // r ≠ 0},
        ∑ ℓ ∈ freqIndexSet d Θ, g (fun i ↦ ℓ i + (Θ : ℤ) * r.1 i) := by
  rw [← (freqCosetEquiv d hΘ).tsum_eq]
  have hg_pair : Summable (fun p : (Fin d → ℤ) × freqIndexSet d Θ ↦
      g (freqCosetEquiv d hΘ p.swap)) :=
    (Equiv.prodComm (freqIndexSet d Θ) (Fin d → ℤ)).summable_iff.mp
      ((freqCosetEquiv d hΘ).summable_iff.mpr hg)
  rw [← (Equiv.prodComm (Fin d → ℤ) (freqIndexSet d Θ)).tsum_eq]
  change (∑' c : (Fin d → ℤ) × freqIndexSet d Θ, g (freqCosetEquiv d hΘ c.swap)) = _
  rw [hg_pair.tsum_prod' fun _ ↦ (hasSum_fintype _).summable]
  simp_rw [tsum_fintype]
  let rowFn : (Fin d → ℤ) → E := fun r ↦ ∑ ℓ : freqIndexSet d Θ, g (freqCosetEquiv d hΘ (ℓ, r))
  have hg_row : Summable rowFn := summable_sum fun ℓ _ ↦ hg.comp_injective fun r₁ r₂ h ↦
    congr_arg Prod.snd ((freqCosetEquiv d hΘ).injective h)
  have hs0 : Summable (rowFn ∘ (↑) : ({0} : Set (Fin d → ℤ)) → E) := (hasSum_fintype _).summable
  have hsc : Summable (rowFn ∘ (↑) : (({0} : Set (Fin d → ℤ))ᶜ : Set (Fin d → ℤ)) → E) :=
    hg_row.comp_injective Subtype.val_injective
  change (∑' r : Fin d → ℤ, rowFn r) = _
  rw [← hs0.tsum_add_tsum_compl hsc]
  congr 1
  · rw [tsum_fintype]
    simp only [Finset.univ_unique, Unique.eq_default, Finset.sum_singleton]
    change (∑ ℓ : freqIndexSet d Θ, g (freqCosetEquiv d hΘ (ℓ, 0))) = _
    simp_rw [freqCosetEquiv_zero_right]
    rw [Finset.univ_eq_attach]
    exact Finset.sum_attach (freqIndexSet d Θ) g
  · let e : (({0} : Set (Fin d → ℤ))ᶜ : Set (Fin d → ℤ)) ≃ {r : Fin d → ℤ // r ≠ 0} :=
      Equiv.subtypeEquivRight fun r ↦ by simp
    rw [← e.tsum_eq]
    congr 1 with x
    change (∑ ℓ : freqIndexSet d Θ, g (freqCosetEquiv d hΘ (ℓ, x.1))) =
      ∑ ℓ ∈ freqIndexSet d Θ, g (fun i ↦ ℓ i + (Θ : ℤ) * x.1 i)
    rw [Finset.univ_eq_attach]
    exact Finset.sum_attach (freqIndexSet d Θ) fun ℓ ↦ g (fun i ↦ ℓ i + (Θ : ℤ) * x.1 i)

/-! ### 3. Non-Periodic Localized Index Set `\mathcal{J}_{\boldsymbol{L}, m}(\boldsymbol{x})` -/

/-- Non-periodic localized index set `\mathcal{J}_{\boldsymbol{L}, m}(\boldsymbol{x})` consisting
of integer multi-indices `\boldsymbol{\ell} \in \mathbb{Z}^d` satisfying
`-m + L x_i \le \ell_i \le m + L x_i` in every coordinate. -/
def nonperiodicIndexSet {d : ℕ} (L m : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    Finset (Fin d → ℤ) :=
  Fintype.piFinset fun i : Fin d ↦
    Finset.Icc ⌈-(m : ℝ) + (L : ℝ) * x i⌉ ⌊(m : ℝ) + (L : ℝ) * x i⌋

theorem nonperiodicIndexSet_def {d : ℕ} (L m : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    nonperiodicIndexSet L m x = Fintype.piFinset fun i : Fin d ↦
      Finset.Icc ⌈-(m : ℝ) + (L : ℝ) * x i⌉ ⌊(m : ℝ) + (L : ℝ) * x i⌋ := by rfl

@[simp, grind =]
theorem mem_nonperiodicIndexSet_iff {d L m : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    {ℓ : Fin d → ℤ} :
    ℓ ∈ nonperiodicIndexSet L m x ↔
      ∀ i : Fin d, -(m : ℝ) + (L : ℝ) * x i ≤ (ℓ i : ℝ) ∧ (ℓ i : ℝ) ≤ (m : ℝ) + (L : ℝ) * x i := by
  simp only [nonperiodicIndexSet, Fintype.mem_piFinset, Finset.mem_Icc, Int.ceil_le, Int.le_floor]

/-- For every `x`, the localized index set `nonperiodicIndexSet L m x` has at most `(2 * m + 1) ^ d`
elements. -/
theorem card_nonperiodicIndexSet_le {d L m : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    (nonperiodicIndexSet L m x).card ≤ (2 * m + 1) ^ d := by
  rw [nonperiodicIndexSet, Fintype.card_piFinset]
  have hcoord : ∀ i : Fin d,
      (Finset.Icc ⌈-(m : ℝ) + (L : ℝ) * x i⌉ ⌊(m : ℝ) + (L : ℝ) * x i⌋).card ≤ 2 * m + 1 := by
    intro i
    have ha := Int.le_ceil (-(m : ℝ) + (L : ℝ) * x i)
    have hb := Int.floor_le ((m : ℝ) + (L : ℝ) * x i)
    have hba : ⌊(m : ℝ) + (L : ℝ) * x i⌋ - ⌈-(m : ℝ) + (L : ℝ) * x i⌉ ≤ 2 * (m : ℤ) := by
      exact_mod_cast (by linarith : (⌊(m : ℝ) + (L : ℝ) * x i⌋ : ℝ) -
        (⌈-(m : ℝ) + (L : ℝ) * x i⌉ : ℝ) ≤ 2 * (m : ℝ))
    rw [Int.card_Icc]; omega
  calc
    (∏ i : Fin d, (Finset.Icc ⌈-(m : ℝ) + (L : ℝ) * x i⌉ ⌊(m : ℝ) + (L : ℝ) * x i⌋).card) ≤
        ∏ _ : Fin d, (2 * m + 1) := by gcongr with i; exact hcoord i
    _ = (2 * m + 1) ^ d := by simp

/-- Whenever `x` lies in the feasible half-open cube `[-1/2 + m/L, 1/2 - m/L)^d` for `0 < L`,
every localized index in `nonperiodicIndexSet L m x` lies in `freqIndexSet d L`. -/
theorem nonperiodicIndexSet_subset_freqIndexSet {d L m : ℕ} (hL : 0 < L)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ halfOpenCube d (1 / 2 - (m : ℝ) / (L : ℝ))) :
    nonperiodicIndexSet L m x ⊆ freqIndexSet d L := by
  intro ℓ hℓ
  rw [mem_nonperiodicIndexSet_iff] at hℓ
  rw [mem_halfOpenCube_iff] at hx
  rw [mem_freqIndexSet_iff]
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hLm : (L : ℝ) * ((m : ℝ) / (L : ℝ)) = (m : ℝ) := mul_div_cancel₀ _ hLpos.ne'
  intro i
  have hLx_lo : -(L : ℝ) / 2 + (m : ℝ) ≤ (L : ℝ) * x i := by
    linarith [mul_le_mul_of_nonneg_left (hx i).1 hLpos.le]
  have hLx_hi : (L : ℝ) * x i < (L : ℝ) / 2 - (m : ℝ) := by
    linarith [mul_lt_mul_of_pos_left (hx i).2 hLpos]
  exact ⟨by linarith [(hℓ i).1], by linarith [(hℓ i).2]⟩

/-! ### 4. Trigonometric Polynomials, Oversampling, Periodization, and Classical NFFT -/

/-- Evaluation of a `d`-variate trigonometric polynomial `\sum_{k \in \mathcal{I}_M} \hat{f}_k
e^{2\pi i k \cdot x}` at a torus node `x : UnitAddTorus (Fin d)`. -/
def trigPolyEval {d M : ℕ} (fhat : (Fin d → ℤ) → ℂ) (x : UnitAddTorus (Fin d)) : ℂ :=
  ∑ k ∈ freqIndexSet d M, fhat k * UnitAddTorus.mFourier k x

theorem trigPolyEval_def {d M : ℕ} (fhat : (Fin d → ℤ) → ℂ) (x : UnitAddTorus (Fin d)) :
    trigPolyEval (M := M) fhat x =
      ∑ k ∈ freqIndexSet d M, fhat k * UnitAddTorus.mFourier k x := by rfl

/-- Evaluating `trigPolyEval` at a lifted Euclidean point `toTorus x` writes each character as
`\exp(2\pi i \langle k, x \rangle)`. -/
theorem trigPolyEval_toTorus {d M : ℕ} (fhat : (Fin d → ℤ) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    trigPolyEval (M := M) fhat (toTorus x) =
      ∑ k ∈ freqIndexSet d M,
        fhat k * Complex.exp (2 * Real.pi * Complex.I * (⟪intVec k, x⟫_ℝ : ℂ)) := by
  simp [trigPolyEval]

/-- Nonequispaced Fourier matrix `\boldsymbol{A} \in \mathbb{C}^{N \times |\mathcal{I}_M|}` with
entries `e^{2\pi i k \cdot x_j}`. -/
def nfftMatrixA {d M N : ℕ} (x : Fin N → UnitAddTorus (Fin d)) :
    Matrix (Fin N) (freqIndexSet d M) ℂ :=
  Matrix.of fun j k ↦ UnitAddTorus.mFourier k.1 (x j)

theorem nfftMatrixA_def {d M N : ℕ} (x : Fin N → UnitAddTorus (Fin d)) :
    nfftMatrixA (M := M) x = Matrix.of fun j k ↦ UnitAddTorus.mFourier k.1 (x j) := by rfl

@[simp, grind =]
theorem nfftMatrixA_apply {d M N : ℕ} (x : Fin N → UnitAddTorus (Fin d))
    (j : Fin N) (k : freqIndexSet d M) :
    nfftMatrixA (M := M) x j k = UnitAddTorus.mFourier k.1 (x j) := by rfl

/-- Vector of trigonometric polynomial evaluations equals the matrix-vector product
`\boldsymbol{A} \hat{\boldsymbol{f}}`. -/
theorem trigPolyEval_eq_mulVec {d M N : ℕ} (x : Fin N → UnitAddTorus (Fin d))
    (fhat : (Fin d → ℤ) → ℂ) :
    (fun j ↦ trigPolyEval (M := M) fhat (x j)) =
      nfftMatrixA (M := M) x *ᵥ fun k : freqIndexSet d M ↦ fhat k.1 := by
  ext j
  rw [trigPolyEval_def, Matrix.mulVec_apply_eq_sum, Finset.univ_eq_attach,
    ← Finset.sum_attach (freqIndexSet d M)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [nfftMatrixA_apply, mul_comm]

/-- Even oversampled bandwidth `M_\sigma = 2 \lceil \lceil \sigma M \rceil / 2 \rceil`. -/
def oversampledBandwidth (σ : ℝ) (M : ℕ) : ℕ :=
  2 * ⌈(⌈σ * (M : ℝ)⌉₊ : ℝ) / 2⌉₊

theorem oversampledBandwidth_def (σ : ℝ) (M : ℕ) :
    oversampledBandwidth σ M = 2 * ⌈(⌈σ * (M : ℝ)⌉₊ : ℝ) / 2⌉₊ := by rfl

/-- The oversampled bandwidth `oversampledBandwidth σ M` is always even. -/
theorem even_oversampledBandwidth (σ : ℝ) (M : ℕ) : Even (oversampledBandwidth σ M) :=
  even_two_mul _

/-- For oversampling factor `1 ≤ σ`, `M ≤ oversampledBandwidth σ M`. -/
theorem le_oversampledBandwidth {σ : ℝ} (hσ : 1 ≤ σ) (M : ℕ) :
    M ≤ oversampledBandwidth σ M := by
  have h1 : (M : ℝ) ≤ (⌈σ * (M : ℝ)⌉₊ : ℝ) :=
    (one_mul (M : ℝ)).symm.le.trans <|
      (mul_le_mul_of_nonneg_right hσ (Nat.cast_nonneg M)).trans (Nat.le_ceil _)
  have h2 : (⌈σ * (M : ℝ)⌉₊ : ℝ) ≤ ((oversampledBandwidth σ M : ℕ) : ℝ) := by
    have hceil := Nat.le_ceil ((⌈σ * (M : ℝ)⌉₊ : ℝ) / 2)
    rw [oversampledBandwidth, Nat.cast_mul, Nat.cast_ofNat]; linarith
  exact Nat.cast_le.mp (h1.trans h2)

/-- For `1 ≤ σ` and `0 < M`, the oversampled bandwidth `oversampledBandwidth σ M` is positive. -/
theorem oversampledBandwidth_pos {σ : ℝ} {M : ℕ} (hσ : 1 ≤ σ) (hM : 0 < M) :
    0 < oversampledBandwidth σ M :=
  hM.trans_le (le_oversampledBandwidth hσ M)

/-- For `1 ≤ σ`, `freqIndexSet d M` is contained in `freqIndexSet d (oversampledBandwidth σ M)`. -/
theorem freqIndexSet_subset_oversampledBandwidth {d M : ℕ} {σ : ℝ} (hσ : 1 ≤ σ) :
    freqIndexSet d M ⊆ freqIndexSet d (oversampledBandwidth σ M) :=
  freqIndexSet_mono (le_oversampledBandwidth hσ M)

/-- `1`-periodic extension `\tilde{\varphi}(z) = \sum_{r \in \mathbb{Z}^d} \varphi(x + r)` of a
real-valued window function `\varphi : EuclideanSpace ℝ (Fin d) → ℝ` to `UnitAddTorus (Fin d)`. -/
def periodizeReal {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (z : UnitAddTorus (Fin d)) : ℝ :=
  ∑' r : Fin d → ℤ, φ (WithLp.toLp 2 fun i ↦ (AddCircle.equivIco 1 0 (z i) : ℝ) + (r i : ℝ))

theorem periodizeReal_def {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : UnitAddTorus (Fin d)) :
    periodizeReal φ z =
      ∑' r : Fin d → ℤ,
        φ (WithLp.toLp 2 fun i ↦ (AddCircle.equivIco 1 0 (z i) : ℝ) + (r i : ℝ)) := by rfl

private lemma torusRep_toTorus {d : ℕ} (z : UnitAddTorus (Fin d)) :
    toTorus (WithLp.toLp 2 fun i : Fin d ↦ (AddCircle.equivIco 1 0 (z i) : ℝ)) = z :=
  funext fun i ↦ AddCircle.coe_equivIco (p := (1 : ℝ)) (a := 0) (y := z i)

/-- Lifting `periodizeReal φ` along `toTorus` gives the sum of `\mathbb{Z}^d`-translates of `φ`. -/
@[simp]
theorem periodizeReal_toTorus {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    periodizeReal φ (toTorus x) = ∑' r : Fin d → ℤ, φ (x + intVec r) := by
  obtain ⟨m, hm⟩ := toTorus_eq_iff.mp (torusRep_toTorus (toTorus x))
  have hrep : ∀ i : Fin d, (AddCircle.equivIco 1 0 (toTorus x i) : ℝ) = x i - (m i : ℝ) := by
    intro i
    have hi := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) hm
    simp only [WithLp.ofLp_add, Pi.add_apply, intVec_apply] at hi; linarith
  rw [periodizeReal_def, ← (Equiv.subRight m).tsum_eq fun r ↦ φ (x + intVec r)]
  congr 1 with r; congr 1; ext i
  change (AddCircle.equivIco 1 0 (toTorus x i) : ℝ) + (r i : ℝ) = x i + (((r - m) i : ℤ) : ℝ)
  rw [hrep i]; simp only [Pi.sub_apply, Int.cast_sub]; ring

/-- Coercing `periodizeReal φ z` to `ℂ` agrees with `UnitAddTorus.periodize`. -/
theorem coe_periodizeReal_eq_periodize {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : UnitAddTorus (Fin d)) :
    (periodizeReal φ z : ℂ) =
      UnitAddTorus.periodize (fun y : Fin d → ℝ ↦ (φ (WithLp.toLp 2 y) : ℂ)) z := by
  obtain ⟨x, rfl⟩ := toTorus_surjective z
  rw [periodizeReal_toTorus, Complex.ofReal_tsum, toTorus_def, UnitAddTorus.periodize_coe]
  congr 1 with r

/-- `periodizeReal φ z` equals the real part of `UnitAddTorus.periodize` applied to `φ`. -/
theorem periodizeReal_eq_re_periodize {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : UnitAddTorus (Fin d)) :
    periodizeReal φ z =
      (UnitAddTorus.periodize (fun y : Fin d → ℝ ↦ (φ (WithLp.toLp 2 y) : ℂ)) z).re := by
  rw [← coe_periodizeReal_eq_periodize, Complex.ofReal_re]

/-- Periodic localized index set `\mathcal{I}_{\boldsymbol{L}, m}(\boldsymbol{x})` of grid indices
`\boldsymbol{\ell} \in \mathcal{I}_{\boldsymbol{L}}` satisfying
`-m \le L (x_i + z_i) - \ell_i \le m` for some integer shift `\boldsymbol{z} \in \mathbb{Z}^d`. -/
def periodicIndexSet {d : ℕ} (L m : ℕ) (x : UnitAddTorus (Fin d)) : Finset (Fin d → ℤ) :=
  @Finset.filter (Fin d → ℤ)
    (fun ℓ ↦ ∃ z : Fin d → ℤ, ∀ i : Fin d,
      -(m : ℝ) ≤ (L : ℝ) * ((AddCircle.equivIco 1 0 (x i) : ℝ) + (z i : ℝ)) - (ℓ i : ℝ) ∧
        (L : ℝ) * ((AddCircle.equivIco 1 0 (x i) : ℝ) + (z i : ℝ)) - (ℓ i : ℝ) ≤ (m : ℝ))
    (fun _ ↦ Classical.propDecidable _) (freqIndexSet d L)

theorem periodicIndexSet_def {d : ℕ} (L m : ℕ) (x : UnitAddTorus (Fin d)) :
    periodicIndexSet L m x =
      @Finset.filter (Fin d → ℤ)
        (fun ℓ ↦ ∃ z : Fin d → ℤ, ∀ i : Fin d,
          -(m : ℝ) ≤ (L : ℝ) * ((AddCircle.equivIco 1 0 (x i) : ℝ) + (z i : ℝ)) - (ℓ i : ℝ) ∧
            (L : ℝ) * ((AddCircle.equivIco 1 0 (x i) : ℝ) + (z i : ℝ)) - (ℓ i : ℝ) ≤ (m : ℝ))
        (fun _ ↦ Classical.propDecidable _) (freqIndexSet d L) := by rfl

/-- Every element of `periodicIndexSet L m x` lies in `freqIndexSet d L`. -/
theorem periodicIndexSet_subset_freqIndexSet {d : ℕ} (L m : ℕ) (x : UnitAddTorus (Fin d)) :
    periodicIndexSet L m x ⊆ freqIndexSet d L :=
  @Finset.filter_subset _ _ (fun _ ↦ Classical.propDecidable _) _

@[simp]
theorem mem_periodicIndexSet_toTorus_iff {d L m : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    {ℓ : Fin d → ℤ} :
    ℓ ∈ periodicIndexSet L m (toTorus x) ↔
      ℓ ∈ freqIndexSet d L ∧ ∃ z : Fin d → ℤ, ∀ i : Fin d,
        -(m : ℝ) ≤ (L : ℝ) * (x i + (z i : ℝ)) - (ℓ i : ℝ) ∧
          (L : ℝ) * (x i + (z i : ℝ)) - (ℓ i : ℝ) ≤ (m : ℝ) := by
  rw [periodicIndexSet_def, @Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _)]
  refine and_congr_right fun _ ↦ ?_
  obtain ⟨w, hw⟩ := toTorus_eq_iff.mp (torusRep_toTorus (toTorus x))
  have hrep : ∀ i : Fin d, (AddCircle.equivIco 1 0 (toTorus x i) : ℝ) = x i - (w i : ℝ) := by
    intro i
    have hi := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) hw
    simp only [WithLp.ofLp_add, Pi.add_apply, intVec_apply] at hi; linarith
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z - w, fun i ↦ ?_⟩
    have heq : (AddCircle.equivIco 1 0 (toTorus x i) : ℝ) + (z i : ℝ) = x i + ((z - w) i : ℝ) := by
      rw [hrep i]; simp only [Pi.sub_apply, Int.cast_sub]; ring
    simpa only [heq] using hz i
  · rintro ⟨z, hz⟩
    refine ⟨z + w, fun i ↦ ?_⟩
    have heq : (AddCircle.equivIco 1 0 (toTorus x i) : ℝ) + ((z + w) i : ℝ) = x i + (z i : ℝ) := by
      rw [hrep i]; simp only [Pi.add_apply, Int.cast_add]; ring
    simpa only [heq] using hz i

/-- For every torus node `x`, the periodic localized index set `periodicIndexSet L m x` contains at
most `(2 * m + 1) ^ d` elements. -/
theorem card_periodicIndexSet_le {d L m : ℕ} (x : UnitAddTorus (Fin d)) :
    (periodicIndexSet L m x).card ≤ (2 * m + 1) ^ d := by
  classical
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · exact (Finset.card_le_card (periodicIndexSet_subset_freqIndexSet 0 m x)).trans
      ((card_freqIndexSet d 0).trans_le (Nat.pow_le_pow_left (Nat.zero_le _) d))
  · obtain ⟨y, rfl⟩ := toTorus_surjective x
    have hsub : periodicIndexSet L m (toTorus y) ⊆
        (nonperiodicIndexSet L m y).image fun ℓ' ↦ ((freqCosetEquiv d hL).symm ℓ').1.1 := by
      intro ℓ hℓ
      obtain ⟨hℓ_freq, z, hz⟩ := mem_periodicIndexSet_toTorus_iff.mp hℓ
      let ℓ' : Fin d → ℤ := freqCosetEquiv d hL (⟨ℓ, hℓ_freq⟩, -z)
      refine Finset.mem_image.mpr ⟨ℓ', mem_nonperiodicIndexSet_iff.mpr fun i ↦ ?_, ?_⟩
      · obtain ⟨hlo, hhi⟩ := hz i
        have hℓ'i : (ℓ' i : ℝ) = (ℓ i : ℝ) - (L : ℝ) * (z i : ℝ) := by
          simp [ℓ', freqCosetEquiv_apply]; ring
        exact ⟨by linarith, by linarith⟩
      · change ((freqCosetEquiv d hL).symm (freqCosetEquiv d hL (⟨ℓ, hℓ_freq⟩, -z))).1.1 = ℓ
        rw [Equiv.symm_apply_apply]
    exact (Finset.card_le_card hsub).trans
      (Finset.card_image_le.trans (card_nonperiodicIndexSet_le y))

private lemma scaled_bounds_of_mem_closedCube {d L m : ℕ} (hL : 0 < L)
    {x : EuclideanSpace ℝ (Fin d)} {ℓ r : Fin d → ℤ}
    (hmem : x - gridPoint L ℓ + intVec r ∈ closedCube d ((m : ℝ) / (L : ℝ))) (i : Fin d) :
    -(m : ℝ) ≤ (L : ℝ) * (x i + (r i : ℝ)) - (ℓ i : ℝ) ∧
      (L : ℝ) * (x i + (r i : ℝ)) - (ℓ i : ℝ) ≤ (m : ℝ) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hLm : (L : ℝ) * ((m : ℝ) / (L : ℝ)) = (m : ℝ) := mul_div_cancel₀ _ hLpos.ne'
  have hℓL : (L : ℝ) * ((ℓ i : ℝ) / (L : ℝ)) = (ℓ i : ℝ) := mul_div_cancel₀ _ hLpos.ne'
  obtain ⟨hlo, hhi⟩ := mem_closedCube_iff.mp hmem i
  simp only [WithLp.ofLp_add, WithLp.ofLp_sub, Pi.add_apply, Pi.sub_apply,
    gridPoint_apply, intVec_apply] at hlo hhi
  have h1 := mul_le_mul_of_nonneg_left hlo hLpos.le
  have h2 := mul_le_mul_of_nonneg_left hhi hLpos.le
  exact ⟨by linarith, by linarith⟩

/-- If `\varphi_m` is supported in `[-m/L, m/L]^d`, then `\tilde{\varphi}_m(z - \ell/L) = 0` for
every `\ell \in \mathcal{I}_L \setminus \mathcal{I}_{L, m}(z)`. -/
theorem periodizeReal_sub_eq_zero_of_notMem_periodicIndexSet {d L m : ℕ} (hL : 0 < L)
    {φ_m : EuclideanSpace ℝ (Fin d) → ℝ}
    (hsupp : Function.support φ_m ⊆ closedCube d ((m : ℝ) / (L : ℝ)))
    {z : UnitAddTorus (Fin d)} {ℓ : Fin d → ℤ} (hℓ : ℓ ∈ freqIndexSet d L)
    (hnot : ℓ ∉ periodicIndexSet L m z) :
    periodizeReal φ_m (z - torusGridPoint L ℓ) = 0 := by
  obtain ⟨x, rfl⟩ := toTorus_surjective z
  rw [torusGridPoint_def, ← toTorus_sub, periodizeReal_toTorus]
  have hzero : ∀ r : Fin d → ℤ, φ_m (x - gridPoint L ℓ + intVec r) = 0 := fun r ↦ by
    by_contra hne
    exact hnot (mem_periodicIndexSet_toTorus_iff.mpr
      ⟨hℓ, r, scaled_bounds_of_mem_closedCube hL (hsupp hne)⟩)
  simp [hzero]

private lemma shift_eq_zero_of_halfOpenCube_of_freqIndexSet {d L m : ℕ} (hL : 0 < L)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ halfOpenCube d (1 / 2 - (m : ℝ) / (L : ℝ)))
    {ℓ : Fin d → ℤ} (hℓ : ℓ ∈ freqIndexSet d L) {z : Fin d → ℤ}
    (hz : ∀ i : Fin d, -(m : ℝ) ≤ (L : ℝ) * (x i + (z i : ℝ)) - (ℓ i : ℝ) ∧
      (L : ℝ) * (x i + (z i : ℝ)) - (ℓ i : ℝ) ≤ (m : ℝ)) : z = 0 := by
  ext i
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hLm : (L : ℝ) * ((m : ℝ) / (L : ℝ)) = (m : ℝ) := mul_div_cancel₀ _ hLpos.ne'
  obtain ⟨hxlo, hxhi⟩ := mem_halfOpenCube_iff.mp hx i
  obtain ⟨hℓlo, hℓhi⟩ := mem_freqIndexSet_iff.mp hℓ i
  obtain ⟨hzlo, hzhi⟩ := hz i
  have hLx_lo : -(L : ℝ) / 2 + (m : ℝ) ≤ (L : ℝ) * x i := by
    linarith [mul_le_mul_of_nonneg_left hxlo hLpos.le]
  have hLx_hi : (L : ℝ) * x i < (L : ℝ) / 2 - (m : ℝ) := by
    linarith [mul_lt_mul_of_pos_left hxhi hLpos]
  have hLz_hi : (L : ℝ) * (z i : ℝ) < (L : ℝ) * 1 := by linarith
  have hLz_lo : (L : ℝ) * (-1 : ℝ) < (L : ℝ) * (z i : ℝ) := by linarith
  have hz_lt : z i < 1 := by exact_mod_cast lt_of_mul_lt_mul_left hLz_hi hLpos.le
  have hz_gt : -1 < z i := by exact_mod_cast lt_of_mul_lt_mul_left hLz_lo hLpos.le
  simp only [Pi.zero_apply]; omega

/-- On the feasible half-open cube `[-1/2 + m/L, 1/2 - m/L)^d`, the periodic localized index set
`periodicIndexSet L m (toTorus x)` coincides with `nonperiodicIndexSet L m x`. -/
theorem periodicIndexSet_toTorus_eq_nonperiodicIndexSet {d L m : ℕ} (hL : 0 < L)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ halfOpenCube d (1 / 2 - (m : ℝ) / (L : ℝ))) :
    periodicIndexSet L m (toTorus x) = nonperiodicIndexSet L m x := by
  ext ℓ
  rw [mem_periodicIndexSet_toTorus_iff, mem_nonperiodicIndexSet_iff]
  constructor
  · rintro ⟨hℓ, z, hz⟩
    have hz0 := shift_eq_zero_of_halfOpenCube_of_freqIndexSet hL hx hℓ hz
    subst hz0
    intro i
    obtain ⟨hlo, hhi⟩ := hz i
    simp only [Pi.zero_apply, Int.cast_zero, add_zero] at hlo hhi
    exact ⟨by linarith, by linarith⟩
  · intro hℓ
    refine ⟨nonperiodicIndexSet_subset_freqIndexSet hL hx (mem_nonperiodicIndexSet_iff.mpr hℓ),
      0, fun i ↦ ?_⟩
    obtain ⟨hlo, hhi⟩ := hℓ i
    simp only [Pi.zero_apply, Int.cast_zero, add_zero]
    exact ⟨by linarith, by linarith⟩

/-- On the feasible half-open cube `[-1/2 + m/L, 1/2 - m/L)^d`, the periodized window evaluation
`\tilde{\varphi}_m(x - \ell/L)` reduces to the non-periodic evaluation `\varphi_m(x - \ell/L)`
for every `\ell \in \mathcal{I}_L` when `\mathrm{supp}(\varphi_m) \subseteq [-m/L, m/L]^d`. -/
theorem periodizeReal_toTorus_sub_eq {d L m : ℕ} (hL : 0 < L)
    {φ_m : EuclideanSpace ℝ (Fin d) → ℝ}
    (hsupp : Function.support φ_m ⊆ closedCube d ((m : ℝ) / (L : ℝ)))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ halfOpenCube d (1 / 2 - (m : ℝ) / (L : ℝ)))
    {ℓ : Fin d → ℤ} (hℓ : ℓ ∈ freqIndexSet d L) :
    periodizeReal φ_m (toTorus x - torusGridPoint L ℓ) = φ_m (x - gridPoint L ℓ) := by
  rw [torusGridPoint_def, ← toTorus_sub, periodizeReal_toTorus, tsum_eq_single 0]
  · simp
  · intro r hr
    by_contra hne
    exact hr (shift_eq_zero_of_halfOpenCube_of_freqIndexSet hL hx hℓ
      (scaled_bounds_of_mem_closedCube hL (hsupp hne)))

/-! ### 5. Classical NFFT Steps and Sparse Matrix Factorization -/

/-- Deconvolution step of the classical NFFT, dividing Fourier coefficients `\hat{f}_k` by window
Fourier coefficients `\hat{\varphi}(k)` on `\mathcal{I}_M` and zero-padding outside
`\mathcal{I}_M`. -/
def nfftStep1 {d : ℕ} (M : ℕ) (φhat fhat : (Fin d → ℤ) → ℂ) (k : Fin d → ℤ) : ℂ :=
  if k ∈ freqIndexSet d M then fhat k / φhat k else 0

theorem nfftStep1_def {d : ℕ} (M : ℕ) (φhat fhat : (Fin d → ℤ) → ℂ) (k : Fin d → ℤ) :
    nfftStep1 M φhat fhat k = if k ∈ freqIndexSet d M then fhat k / φhat k else 0 := by rfl

@[simp, grind =] theorem nfftStep1_of_mem {d M : ℕ} (φhat fhat : (Fin d → ℤ) → ℂ) {k : Fin d → ℤ}
    (hk : k ∈ freqIndexSet d M) : nfftStep1 M φhat fhat k = fhat k / φhat k := by
  simp [nfftStep1, hk]

@[simp, grind =] theorem nfftStep1_of_notMem {d M : ℕ} (φhat fhat : (Fin d → ℤ) → ℂ)
    {k : Fin d → ℤ} (hk : k ∉ freqIndexSet d M) : nfftStep1 M φhat fhat k = 0 := by
  simp [nfftStep1, hk]

/-- Equispaced inverse discrete Fourier transform step of the classical NFFT on grid size `L`. -/
def nfftStep2 {d : ℕ} (L M : ℕ) (ghat : (Fin d → ℤ) → ℂ) (ℓ : Fin d → ℤ) : ℂ :=
  ((freqIndexSet d L).card : ℂ)⁻¹ *
    ∑ k ∈ freqIndexSet d M,
      ghat k * Complex.exp (2 * Real.pi * Complex.I * (⟪intVec k, gridPoint L ℓ⟫_ℝ : ℂ))

theorem nfftStep2_def {d : ℕ} (L M : ℕ) (ghat : (Fin d → ℤ) → ℂ) (ℓ : Fin d → ℤ) :
    nfftStep2 L M ghat ℓ = ((freqIndexSet d L).card : ℂ)⁻¹ *
      ∑ k ∈ freqIndexSet d M,
        ghat k * Complex.exp (2 * Real.pi * Complex.I * (⟪intVec k, gridPoint L ℓ⟫_ℝ : ℂ)) := by
  rfl

/-- When `M ≤ L`, summing the zero-padded coefficients `nfftStep1 M φhat fhat` over
`freqIndexSet d M` agrees with summing over the oversampled grid `freqIndexSet d L`. -/
theorem nfftStep2_eq_sum_freqIndexSet_oversampled {d L M : ℕ} (hML : M ≤ L)
    (φhat fhat : (Fin d → ℤ) → ℂ) (ℓ : Fin d → ℤ) :
    nfftStep2 L M (nfftStep1 M φhat fhat) ℓ = ((freqIndexSet d L).card : ℂ)⁻¹ *
      ∑ k ∈ freqIndexSet d L, nfftStep1 M φhat fhat k *
        Complex.exp (2 * Real.pi * Complex.I * (⟪intVec k, gridPoint L ℓ⟫_ℝ : ℂ)) := by
  rw [nfftStep2_def]; congr 1
  exact Finset.sum_subset (freqIndexSet_mono hML) fun k _ hk ↦ by simp [hk]

/-- Localized window-convolution step of the classical NFFT at nonequispaced torus nodes `x`. -/
def nfftStep3 {d N : ℕ} (L m : ℕ) (φ_m : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin N → UnitAddTorus (Fin d)) (g : (Fin d → ℤ) → ℂ) (j : Fin N) : ℂ :=
  ∑ ℓ ∈ periodicIndexSet L m (x j), g ℓ * (periodizeReal φ_m (x j - torusGridPoint L ℓ) : ℂ)

theorem nfftStep3_def {d N : ℕ} (L m : ℕ) (φ_m : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin N → UnitAddTorus (Fin d)) (g : (Fin d → ℤ) → ℂ) (j : Fin N) :
    nfftStep3 L m φ_m x g j =
      ∑ ℓ ∈ periodicIndexSet L m (x j),
        g ℓ * (periodizeReal φ_m (x j - torusGridPoint L ℓ) : ℂ) := by rfl

/-- Approximate evaluation vector `\tilde{\boldsymbol{f}}` produced by the three-step classical
NFFT with oversampled grid size `L` and window truncation parameter `m`. -/
def nfftApprox {d N : ℕ} (L M m : ℕ) (φhat : (Fin d → ℤ) → ℂ)
    (φ_m : EuclideanSpace ℝ (Fin d) → ℝ) (x : Fin N → UnitAddTorus (Fin d))
    (fhat : (Fin d → ℤ) → ℂ) : Fin N → ℂ :=
  nfftStep3 L m φ_m x (nfftStep2 L M (nfftStep1 M φhat fhat))

theorem nfftApprox_def {d N : ℕ} (L M m : ℕ) (φhat : (Fin d → ℤ) → ℂ)
    (φ_m : EuclideanSpace ℝ (Fin d) → ℝ) (x : Fin N → UnitAddTorus (Fin d))
    (fhat : (Fin d → ℤ) → ℂ) :
    nfftApprox L M m φhat φ_m x fhat =
      nfftStep3 L m φ_m x (nfftStep2 L M (nfftStep1 M φhat fhat)) := by rfl

/-- Diagonal deconvolution matrix `\boldsymbol{D} \in \mathbb{C}^{|\mathcal{I}_M| \times
|\mathcal{I}_M|}` with diagonal entries `(|\mathcal{I}_L| \cdot \hat{\varphi}(k))^{-1}`. -/
def nfftMatrixD (d L M : ℕ) (φhat : (Fin d → ℤ) → ℂ) :
    Matrix (freqIndexSet d M) (freqIndexSet d M) ℂ :=
  Matrix.diagonal fun k ↦ (((freqIndexSet d L).card : ℂ) * φhat k.1)⁻¹

theorem nfftMatrixD_def (d L M : ℕ) (φhat : (Fin d → ℤ) → ℂ) :
    nfftMatrixD d L M φhat =
      Matrix.diagonal fun k ↦ (((freqIndexSet d L).card : ℂ) * φhat k.1)⁻¹ := by rfl

@[simp, grind =] theorem nfftMatrixD_apply_same {d L M : ℕ} (φhat : (Fin d → ℤ) → ℂ)
    (k : freqIndexSet d M) :
    nfftMatrixD d L M φhat k k = (((freqIndexSet d L).card : ℂ) * φhat k.1)⁻¹ := by
  simp [nfftMatrixD]

/-- Truncated equispaced Fourier matrix `\boldsymbol{F} \in \mathbb{C}^{|\mathcal{I}_L| \times
|\mathcal{I}_M|}` with entries `\exp(2\pi i \langle k, \ell / L \rangle)`. -/
def nfftMatrixF (d L M : ℕ) : Matrix (freqIndexSet d L) (freqIndexSet d M) ℂ :=
  Matrix.of fun ℓ k ↦
    Complex.exp (2 * Real.pi * Complex.I * (⟪intVec k.1, gridPoint L ℓ.1⟫_ℝ : ℂ))

theorem nfftMatrixF_def (d L M : ℕ) :
    nfftMatrixF d L M = Matrix.of fun ℓ k ↦
      Complex.exp (2 * Real.pi * Complex.I * (⟪intVec k.1, gridPoint L ℓ.1⟫_ℝ : ℂ)) := by rfl

@[simp, grind =] theorem nfftMatrixF_apply {d L M : ℕ} (ℓ : freqIndexSet d L)
    (k : freqIndexSet d M) : nfftMatrixF d L M ℓ k =
      Complex.exp (2 * Real.pi * Complex.I * (⟪intVec k.1, gridPoint L ℓ.1⟫_ℝ : ℂ)) := by rfl

/-- Window interpolation matrix `\boldsymbol{B} \in \mathbb{R}^{N \times |\mathcal{I}_L|}` with
entries `\tilde{\varphi}_m(x_j - \ell / L)`. -/
def nfftMatrixB {d N : ℕ} (L : ℕ) (φ_m : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin N → UnitAddTorus (Fin d)) : Matrix (Fin N) (freqIndexSet d L) ℝ :=
  Matrix.of fun j ℓ ↦ periodizeReal φ_m (x j - torusGridPoint L ℓ.1)

theorem nfftMatrixB_def {d N : ℕ} (L : ℕ) (φ_m : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin N → UnitAddTorus (Fin d)) :
    nfftMatrixB L φ_m x =
      Matrix.of fun j ℓ ↦ periodizeReal φ_m (x j - torusGridPoint L ℓ.1) := by rfl

@[simp, grind =] theorem nfftMatrixB_apply {d N : ℕ} (L : ℕ) (φ_m : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin N → UnitAddTorus (Fin d)) (j : Fin N) (ℓ : freqIndexSet d L) :
    nfftMatrixB L φ_m x j ℓ = periodizeReal φ_m (x j - torusGridPoint L ℓ.1) := by rfl

/-- When all nodes `x j` lie in `[-1/2 + m/L, 1/2 - m/L)^d` and `\mathrm{supp}(\varphi_m)
\subseteq [-m/L, m/L]^d`, the entries of `nfftMatrixB` are given directly by the non-periodic
window `\varphi_m(x_j - \ell / L)`. -/
theorem nfftMatrixB_toTorus_apply {d N L m : ℕ} (hL : 0 < L)
    {φ_m : EuclideanSpace ℝ (Fin d) → ℝ}
    (hsupp : Function.support φ_m ⊆ closedCube d ((m : ℝ) / (L : ℝ)))
    {x : Fin N → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ j : Fin N, x j ∈ halfOpenCube d (1 / 2 - (m : ℝ) / (L : ℝ)))
    (j : Fin N) (ℓ : freqIndexSet d L) :
    nfftMatrixB L φ_m (fun i ↦ toTorus (x i)) j ℓ = φ_m (x j - gridPoint L ℓ.1) :=
  periodizeReal_toTorus_sub_eq hL hsupp (hx j) ℓ.2

/-- Row sparsity of `\boldsymbol{B}`: when `0 < L` and `\mathrm{supp}(\varphi_m) \subseteq
[-m/L, m/L]^d`, every row of `nfftMatrixB L φ_m x` has at most `(2 * m + 1) ^ d` nonzero entries. -/
theorem card_filter_nfftMatrixB_ne_zero_le {d N L m : ℕ} (hL : 0 < L)
    {φ_m : EuclideanSpace ℝ (Fin d) → ℝ}
    (hsupp : Function.support φ_m ⊆ closedCube d ((m : ℝ) / (L : ℝ)))
    (x : Fin N → UnitAddTorus (Fin d)) (j : Fin N) :
    (Finset.univ.filter fun ℓ : freqIndexSet d L ↦ nfftMatrixB L φ_m x j ℓ ≠ 0).card ≤
      (2 * m + 1) ^ d := by
  let s := Finset.univ.filter fun ℓ : freqIndexSet d L ↦ nfftMatrixB L φ_m x j ℓ ≠ 0
  have hsub : s.image Subtype.val ⊆ periodicIndexSet L m (x j) := by
    intro ℓ hℓ
    obtain ⟨ℓs, hℓs, rfl⟩ := Finset.mem_image.mp hℓ
    by_contra hnot
    exact (Finset.mem_filter.mp hℓs).2
      (periodizeReal_sub_eq_zero_of_notMem_periodicIndexSet hL hsupp ℓs.2 hnot)
  exact (Finset.card_image_of_injective s Subtype.val_injective).symm.le.trans
    ((Finset.card_le_card hsub).trans (card_periodicIndexSet_le (x j)))

/-- Entrywise expansion of `\boldsymbol{B}\boldsymbol{F}\boldsymbol{D}` over the full grid
`\mathcal{I}_L`, expressing the classical NFFT approximation to `e^{2\pi i k \cdot x_j}`. -/
theorem nfftMatrixBFD_apply_sum_freqIndexSet {d N L M : ℕ}
    (φhat : (Fin d → ℤ) → ℂ) (φ_m : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin N → UnitAddTorus (Fin d)) (j : Fin N) (k : freqIndexSet d M) :
    (((nfftMatrixB L φ_m x).map Complex.ofReal * nfftMatrixF d L M *
        nfftMatrixD d L M φhat) j k) =
      (((freqIndexSet d L).card : ℂ) * φhat k.1)⁻¹ *
        ∑ ℓ ∈ freqIndexSet d L,
          Complex.exp (2 * Real.pi * Complex.I * (⟪intVec k.1, gridPoint L ℓ⟫_ℝ : ℂ)) *
            (periodizeReal φ_m (x j - torusGridPoint L ℓ) : ℂ) := by
  rw [nfftMatrixD_def, Matrix.mul_diagonal, Matrix.mul_apply,
    mul_comm _ ((((freqIndexSet d L).card : ℂ) * φhat k.1)⁻¹)]
  congr 1
  rw [Finset.univ_eq_attach, ← Finset.sum_attach (freqIndexSet d L)]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by simp [mul_comm]

/-- Entrywise expansion of `\boldsymbol{B}\boldsymbol{F}\boldsymbol{D}` over the localized index
set `periodicIndexSet L m (x j)` when `0 < L` and `\mathrm{supp}(\varphi_m) \subseteq
[-m/L, m/L]^d`. -/
theorem nfftMatrixBFD_apply {d N L M m : ℕ} (hL : 0 < L)
    (φhat : (Fin d → ℤ) → ℂ) {φ_m : EuclideanSpace ℝ (Fin d) → ℝ}
    (hsupp : Function.support φ_m ⊆ closedCube d ((m : ℝ) / (L : ℝ)))
    (x : Fin N → UnitAddTorus (Fin d)) (j : Fin N) (k : freqIndexSet d M) :
    (((nfftMatrixB L φ_m x).map Complex.ofReal * nfftMatrixF d L M *
        nfftMatrixD d L M φhat) j k) =
      ∑ ℓ ∈ periodicIndexSet L m (x j),
        Complex.exp (2 * Real.pi * Complex.I * (⟪intVec k.1, gridPoint L ℓ⟫_ℝ : ℂ)) *
          (periodizeReal φ_m (x j - torusGridPoint L ℓ) : ℂ) /
          (((freqIndexSet d L).card : ℂ) * φhat k.1) := by
  rw [nfftMatrixBFD_apply_sum_freqIndexSet]
  have hsum_eq :
      (∑ ℓ ∈ freqIndexSet d L,
          Complex.exp (2 * Real.pi * Complex.I * (⟪intVec k.1, gridPoint L ℓ⟫_ℝ : ℂ)) *
            (periodizeReal φ_m (x j - torusGridPoint L ℓ) : ℂ)) =
        ∑ ℓ ∈ periodicIndexSet L m (x j),
          Complex.exp (2 * Real.pi * Complex.I * (⟪intVec k.1, gridPoint L ℓ⟫_ℝ : ℂ)) *
            (periodizeReal φ_m (x j - torusGridPoint L ℓ) : ℂ) :=
    (Finset.sum_subset (periodicIndexSet_subset_freqIndexSet L m (x j)) fun ℓ hℓ hnot ↦ by
      rw [periodizeReal_sub_eq_zero_of_notMem_periodicIndexSet hL hsupp hℓ hnot]; simp).symm
  rw [hsum_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [div_eq_mul_inv, mul_comm]

/-- Exact equivalence between the three-step classical NFFT output `nfftApprox` and the sparse
matrix factorization `(\boldsymbol{B}\boldsymbol{F}\boldsymbol{D})\hat{\boldsymbol{f}}` when
`0 < L` and `\mathrm{supp}(\varphi_m) \subseteq [-m/L, m/L]^d`. -/
theorem nfftApprox_eq_mulVec {d N L M m : ℕ} (hL : 0 < L)
    (φhat : (Fin d → ℤ) → ℂ) {φ_m : EuclideanSpace ℝ (Fin d) → ℝ}
    (hsupp : Function.support φ_m ⊆ closedCube d ((m : ℝ) / (L : ℝ)))
    (x : Fin N → UnitAddTorus (Fin d)) (fhat : (Fin d → ℤ) → ℂ) :
    nfftApprox L M m φhat φ_m x fhat =
      ((nfftMatrixB L φ_m x).map Complex.ofReal * nfftMatrixF d L M *
          nfftMatrixD d L M φhat) *ᵥ
        fun k : freqIndexSet d M ↦ fhat k.1 := by
  ext j
  rw [nfftApprox_def, nfftStep3_def, Matrix.mulVec_apply_eq_sum]
  simp_rw [nfftMatrixBFD_apply hL φhat hsupp x j]
  rw [Finset.univ_eq_attach, Finset.sum_attach (freqIndexSet d M) (fun k ↦
    (∑ ℓ ∈ periodicIndexSet L m (x j),
      Complex.exp (2 * Real.pi * Complex.I * (⟪intVec k, gridPoint L ℓ⟫_ℝ : ℂ)) *
        (periodizeReal φ_m (x j - torusGridPoint L ℓ) : ℂ) /
        (((freqIndexSet d L).card : ℂ) * φhat k)) * fhat k)]
  simp_rw [nfftStep2_def, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [nfftStep1_of_mem φhat fhat hk, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

/-- Specialization of `nfftApprox_eq_mulVec` to the canonical even oversampled bandwidth
`oversampledBandwidth σ M` for `1 ≤ σ` and `0 < M`. -/
theorem nfftApprox_oversampledBandwidth_eq_mulVec {d N M m : ℕ} {σ : ℝ}
    (hσ : 1 ≤ σ) (hM : 0 < M) (φhat : (Fin d → ℤ) → ℂ)
    {φ_m : EuclideanSpace ℝ (Fin d) → ℝ}
    (hsupp : Function.support φ_m ⊆ closedCube d ((m : ℝ) / (oversampledBandwidth σ M : ℝ)))
    (x : Fin N → UnitAddTorus (Fin d)) (fhat : (Fin d → ℤ) → ℂ) :
    nfftApprox (oversampledBandwidth σ M) M m φhat φ_m x fhat =
      ((nfftMatrixB (oversampledBandwidth σ M) φ_m x).map Complex.ofReal *
          nfftMatrixF d (oversampledBandwidth σ M) M *
          nfftMatrixD d (oversampledBandwidth σ M) M φhat) *ᵥ
        fun k : freqIndexSet d M ↦ fhat k.1 :=
  nfftApprox_eq_mulVec (oversampledBandwidth_pos hσ hM) φhat hsupp x fhat

end Papers.arxiv_2502_07155
