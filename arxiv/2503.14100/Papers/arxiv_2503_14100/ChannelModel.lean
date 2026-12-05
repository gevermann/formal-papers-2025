module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangjun Ma, Ali Arshad Nasir, Daniel
   Benevides da Costa, "Beamfocusing and Power Allocation for AN-Based PLS in Multiuser XL-MIMO
   with Multiple Eavesdroppers", arXiv:2503.14100 (v1), https://arxiv.org/abs/2503.14100v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Downlink Near-Field XL-MIMO Notations, UPA Indexing, and Channel Model

This module formalizes the mathematical notations of Section I, the odd-dimension uniform planar
array (UPA) indexing of Section II, and the spherical-wave near-field and planar-wave far-field
channel models of Section II-A of `arXiv:2503.14100v1`, together with canonical bridges to
Mathlib's `EuclideanSpace`, `Matrix.Norms.Frobenius`, and `Matrix.kronecker`.

## Main declarations

* `Papers.arxiv_2503_14100.posPart`: positive-part operator $[x]^+ = \max(0, x)$.
* `Papers.arxiv_2503_14100.channelInner`, `Papers.arxiv_2503_14100.vecNormSq`,
  `Papers.arxiv_2503_14100.frobeniusNormSq`: complex inner product
  $\mathbf{h}_{u\mathrm{b}}^{\mathrm{H}}\mathbf{w}$, squared Euclidean 2-norm, and squared
  Frobenius norm, bridged to `dotProduct`, `EuclideanSpace`, `Matrix.Norms.Frobenius`, and
  $\mathrm{Re}\,\mathrm{tr}(\mathbf{A}^{\mathrm{H}}\mathbf{A})$.
* `Papers.arxiv_2503_14100.UPADims`, `Papers.arxiv_2503_14100.centeredIndex`: odd-dimension
  UPA parameters $(\bar{N}_{\mathrm{b}}^x, \bar{N}_{\mathrm{b}}^z)$ with
  $N_{\mathrm{b}}^\nu = 2\bar{N}_{\mathrm{b}}^\nu + 1$, $N_{\mathrm{b}} = N_{\mathrm{b}}^x
  N_{\mathrm{b}}^z$, and centered element indices
  $\bar{n}_{\mathrm{b}}^\nu \in \{-\bar{N}_{\mathrm{b}}^\nu, \dots, \bar{N}_{\mathrm{b}}^\nu\}$.
* `Papers.arxiv_2503_14100.phaseX`, `Papers.arxiv_2503_14100.fX`,
  `Papers.arxiv_2503_14100.phaseZ`, `Papers.arxiv_2503_14100.fZ`: spherical-wave near-field
  phase arguments and unit-modulus response factors along the $x$- and $z$-axes, together with
  their planar-wave far-field counterparts and Fresnel phase-difference identities.
* `Papers.arxiv_2503_14100.arrayResponseX`, `Papers.arxiv_2503_14100.arrayResponseZ`,
  `Papers.arxiv_2503_14100.arrayResponsePair`, `Papers.arxiv_2503_14100.arrayResponse`:
  near-field UPA directional and Kronecker-product array response vectors, bridged to
  `Matrix.kronecker`, together with far-field planar-wave array response vectors.
* `Papers.arxiv_2503_14100.losChannelRow`, `Papers.arxiv_2503_14100.losChannelVec`,
  `Papers.arxiv_2503_14100.multipathChannelRow`, `Papers.arxiv_2503_14100.multipathChannelVec`,
  `Papers.arxiv_2503_14100.losChannelFarFieldVec`: near-field and far-field line-of-sight (LoS)
  and multipath channels, including collinearity of same-direction far-field LoS channels.

## Source correspondence

* Section I (Notations: $[x]^+$, 2-norm, Frobenius norm, trace): `journal.tex`, lines 165–172.
* Section II (UPA dimensions & centered indices): `journal.tex`, lines 183–191, 226.
* Section II-A, Eqs. (1)–(4c) (Near-field spherical-wave channel & array responses): `journal.tex`,
  lines 194–226.

## Formalization Notes

None in the channel model declarations of this module (see `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2503_14100

open scoped Matrix ComplexConjugate Kronecker

/-! ### Positive-Part Operator, Inner Product, and Norm Bridges -/

/-- The positive-part operator $[x]^+ = \max(0, x)$ on real numbers. -/
def posPart (x : ℝ) : ℝ := max 0 x

theorem posPart_def (x : ℝ) : posPart x = max 0 x := rfl
@[simp, grind =] theorem posPart_zero : posPart 0 = 0 := by simp [posPart]
theorem posPart_nonneg (x : ℝ) : 0 ≤ posPart x := le_max_left 0 x
theorem le_posPart (x : ℝ) : x ≤ posPart x := le_max_right 0 x
theorem posPart_eq_self {x : ℝ} (hx : 0 ≤ x) : posPart x = x := max_eq_right hx
theorem posPart_eq_zero {x : ℝ} (hx : x ≤ 0) : posPart x = 0 := max_eq_left hx
theorem posPart_mono {x y : ℝ} (h : x ≤ y) : posPart x ≤ posPart y := max_le_max_left 0 h
theorem posPart_pos_iff {x : ℝ} : 0 < posPart x ↔ 0 < x := by simp [posPart]
theorem posPart_sub_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : posPart (a - b) ≤ a :=
  max_le ha (sub_le_self a hb)

/-- Inner product $\mathbf{h}_{u\mathrm{b}}^{\mathrm{H}} \mathbf{w} =
\sum_{n=1}^{N_{\mathrm{b}}} \overline{h_{u\mathrm{b}, n}}\, w_n$ between a channel vector and a
precoding vector. -/
def channelInner {Nb : ℕ} (hu w : Fin Nb → ℂ) : ℂ := ∑ n : Fin Nb, star (hu n) * w n

/-- Squared Euclidean 2-norm $\|\mathbf{v}\|^2 = \sum_{n=1}^{N_{\mathrm{b}}} |v_n|^2$ of a complex
vector. -/
noncomputable def vecNormSq {Nb : ℕ} (v : Fin Nb → ℂ) : ℝ := ∑ n : Fin Nb, ‖v n‖ ^ 2

/-- Squared Frobenius norm $\|\mathbf{A}\|_{\mathrm{F}}^2 = \sum_{i, j} |A_{i, j}|^2$ of a complex
matrix $\mathbf{A}$. -/
noncomputable def frobeniusNormSq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) : ℝ :=
  ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2

theorem channelInner_def {Nb : ℕ} (hu w : Fin Nb → ℂ) :
    channelInner hu w = ∑ n : Fin Nb, star (hu n) * w n := rfl
theorem vecNormSq_def {Nb : ℕ} (v : Fin Nb → ℂ) : vecNormSq v = ∑ n : Fin Nb, ‖v n‖ ^ 2 := rfl
theorem frobeniusNormSq_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobeniusNormSq A = ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2 := rfl

/-- `channelInner hu w` coincides with Mathlib's `dotProduct (star hu) w`. -/
theorem channelInner_eq_dotProduct {Nb : ℕ} (hu w : Fin Nb → ℂ) :
    channelInner hu w = dotProduct (star hu) w := rfl

/-- `channelInner hu w` coincides with the canonical Hilbert-space inner product
`⟪WithLp.toLp 2 hu, WithLp.toLp 2 w⟫_ℂ` on `EuclideanSpace ℂ (Fin Nb)`. -/
theorem channelInner_eq_inner {Nb : ℕ} (hu w : Fin Nb → ℂ) :
    channelInner hu w = inner ℂ (WithLp.toLp 2 hu) (WithLp.toLp 2 w) := by
  rw [channelInner_def, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp [mul_comm]

/-- `vecNormSq v` coincides with the squared Hilbert-space norm `‖WithLp.toLp 2 v‖ ^ 2` on
`EuclideanSpace ℂ (Fin Nb)`. -/
theorem vecNormSq_eq_norm_sq {Nb : ℕ} (v : Fin Nb → ℂ) :
    vecNormSq v = ‖WithLp.toLp 2 v‖ ^ 2 := by
  rw [vecNormSq_def, EuclideanSpace.norm_sq_eq]

open scoped Matrix.Norms.Frobenius in
/-- `frobeniusNormSq A` coincides with `‖A‖ ^ 2` under Mathlib's canonical Frobenius norm
`Matrix.Norms.Frobenius`. -/
theorem frobeniusNormSq_eq_norm_sq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobeniusNormSq A = ‖A‖ ^ 2 := by
  rw [frobeniusNormSq_def, Matrix.frobenius_norm_def]
  have hnonneg : 0 ≤ ∑ i : m, ∑ j : n, ‖A i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hnonneg]
  simp

@[simp, grind =] theorem vecNormSq_zero (Nb : ℕ) : vecNormSq (0 : Fin Nb → ℂ) = 0 := by
  simp [vecNormSq]
theorem vecNormSq_nonneg {Nb : ℕ} (v : Fin Nb → ℂ) : 0 ≤ vecNormSq v :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
theorem channelInner_conj_symm {Nb : ℕ} (u v : Fin Nb → ℂ) :
    star (channelInner u v) = channelInner v u := by
  unfold channelInner; rw [star_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [star_mul', star_star, mul_comm]
private theorem star_mul_self_re (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
theorem channelInner_self_re {Nb : ℕ} (v : Fin Nb → ℂ) :
    (channelInner v v).re = vecNormSq v := by
  unfold channelInner vecNormSq; rw [Complex.re_sum]
  exact Finset.sum_congr rfl fun n _ ↦ star_mul_self_re (v n)
theorem frobeniusNormSq_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    0 ≤ frobeniusNormSq A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
theorem frobeniusNormSq_eq_sum_cols {Nb K : ℕ} (W : Matrix (Fin Nb) (Fin K) ℂ) :
    frobeniusNormSq W = ∑ k : Fin K, vecNormSq (fun n ↦ W n k) := Finset.sum_comm

/-- The real part of $\mathrm{tr}(\mathbf{A}^{\mathrm{H}}\mathbf{A})$ equals the squared Frobenius
norm $\|\mathbf{A}\|_{\mathrm{F}}^2$. -/
theorem trace_conjTranspose_mul_self_re {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    (Matrix.trace (Aᴴ * A)).re = frobeniusNormSq A := by
  unfold Matrix.trace frobeniusNormSq
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Complex.re_sum]; simp_rw [Complex.re_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ star_mul_self_re (A i j)

/-! ### Odd-Dimension UPA Indexing -/

/-- Half-dimension parameters $(\bar{N}_{\mathrm{b}}^x, \bar{N}_{\mathrm{b}}^z)$ of a uniform planar
array (UPA) with odd element counts $N_{\mathrm{b}}^x = 2\bar{N}_{\mathrm{b}}^x + 1$ and
$N_{\mathrm{b}}^z = 2\bar{N}_{\mathrm{b}}^z + 1$ along the $x$- and $z$-axes. -/
@[ext]
structure UPADims where
  /-- Half-number of UPA elements $\bar{N}_{\mathrm{b}}^x$ along the $x$-axis. -/
  nBarX : ℕ
  /-- Half-number of UPA elements $\bar{N}_{\mathrm{b}}^z$ along the $z$-axis. -/
  nBarZ : ℕ
  deriving DecidableEq, Repr

namespace UPADims

/-- Number of UPA antenna elements $N_{\mathrm{b}}^x = 2\bar{N}_{\mathrm{b}}^x + 1$ along $x$. -/
def nx (d : UPADims) : ℕ := 2 * d.nBarX + 1

/-- Number of UPA antenna elements $N_{\mathrm{b}}^z = 2\bar{N}_{\mathrm{b}}^z + 1$ along $z$. -/
def nz (d : UPADims) : ℕ := 2 * d.nBarZ + 1

/-- Total number of BS UPA antenna elements $N_{\mathrm{b}} = N_{\mathrm{b}}^x N_{\mathrm{b}}^z$. -/
def nb (d : UPADims) : ℕ := d.nx * d.nz

theorem nx_def (d : UPADims) : d.nx = 2 * d.nBarX + 1 := rfl
theorem nz_def (d : UPADims) : d.nz = 2 * d.nBarZ + 1 := rfl
theorem nb_def (d : UPADims) : d.nb = d.nx * d.nz := rfl
theorem nx_pos (d : UPADims) : 0 < d.nx := Nat.succ_pos (2 * d.nBarX)
theorem nz_pos (d : UPADims) : 0 < d.nz := Nat.succ_pos (2 * d.nBarZ)
theorem nb_pos (d : UPADims) : 0 < d.nb := Nat.mul_pos d.nx_pos d.nz_pos
theorem odd_nx (d : UPADims) : Odd d.nx := ⟨d.nBarX, rfl⟩
theorem odd_nz (d : UPADims) : Odd d.nz := ⟨d.nBarZ, rfl⟩
theorem odd_nb (d : UPADims) : Odd d.nb := Odd.mul d.odd_nx d.odd_nz
instance instNeZeroNx (d : UPADims) : NeZero d.nx := ⟨Nat.ne_of_gt d.nx_pos⟩
instance instNeZeroNz (d : UPADims) : NeZero d.nz := ⟨Nat.ne_of_gt d.nz_pos⟩
instance instNeZeroNb (d : UPADims) : NeZero d.nb := ⟨Nat.ne_of_gt d.nb_pos⟩

end UPADims

export UPADims (nx_pos nz_pos nb_pos odd_nx odd_nz odd_nb)

/-- Centered integer array index
$\bar{n}_{\mathrm{b}}^\nu \in \{-\bar{N}_{\mathrm{b}}^\nu, \dots, \bar{N}_{\mathrm{b}}^\nu\}$
associated with a 0-based UPA element index $n \in \{0, \dots, 2\bar{N}_{\mathrm{b}}^\nu\}$. -/
def centeredIndex (nBar : ℕ) (n : Fin (2 * nBar + 1)) : ℤ := (n : ℤ) - (nBar : ℤ)
theorem centeredIndex_def (nBar : ℕ) (n : Fin (2 * nBar + 1)) :
    centeredIndex nBar n = (n : ℤ) - (nBar : ℤ) := rfl
theorem neg_le_centeredIndex (nBar : ℕ) (n : Fin (2 * nBar + 1)) :
    -(nBar : ℤ) ≤ centeredIndex nBar n := by unfold centeredIndex; omega
theorem centeredIndex_le (nBar : ℕ) (n : Fin (2 * nBar + 1)) :
    centeredIndex nBar n ≤ (nBar : ℤ) := by
  unfold centeredIndex; have hn : (n : ℕ) < 2 * nBar + 1 := n.isLt; omega
theorem abs_centeredIndex_le (nBar : ℕ) (n : Fin (2 * nBar + 1)) :
    |centeredIndex nBar n| ≤ (nBar : ℤ) :=
  abs_le.mpr ⟨neg_le_centeredIndex nBar n, centeredIndex_le nBar n⟩
theorem centeredIndex_injective (nBar : ℕ) : Function.Injective (centeredIndex nBar) := by
  intro a b hab; unfold centeredIndex at hab; ext; omega
@[simp, grind =] theorem centeredIndex_center (nBar : ℕ) :
    centeredIndex nBar ⟨nBar, by omega⟩ = 0 := by simp [centeredIndex]
@[simp, grind =] theorem centeredIndex_first (nBar : ℕ) :
    centeredIndex nBar 0 = -(nBar : ℤ) := by simp [centeredIndex]
@[simp, grind =] theorem centeredIndex_last (nBar : ℕ) :
    centeredIndex nBar ⟨2 * nBar, by omega⟩ = (nBar : ℤ) := by
  unfold centeredIndex; dsimp; omega
theorem centeredIndex_add_nBar_add_one (nBar : ℕ) (n : Fin (2 * nBar + 1)) :
    centeredIndex nBar n + (nBar : ℤ) + 1 = (n : ℤ) + 1 := by unfold centeredIndex; ring

/-! ### Near-Field Spherical-Wave and Far-Field Planar-Wave Array Responses -/

/-- Spherical-wave near-field phase argument along the $x$-axis for centered element index
$\bar{n}$, wavelength $\lambda$, azimuth $\theta$, elevation $\phi$, and distance $d$. -/
noncomputable def phaseX (lam theta phi dist : ℝ) (nBar : ℤ) : ℝ :=
  -(2 * Real.pi / lam) *
    ((nBar : ℝ) * (lam / 2) * Real.cos theta * Real.sin phi +
      ((nBar : ℝ) ^ 2 / (2 * dist)) * (lam ^ 2 / 4) *
        (1 - Real.cos theta ^ 2 * Real.sin phi ^ 2))

/-- Spherical-wave near-field response factor $f^x(\theta, \phi, d, \bar{n})$ along the $x$-axis. -/
noncomputable def fX (lam theta phi dist : ℝ) (nBar : ℤ) : ℂ :=
  Complex.exp ((phaseX lam theta phi dist nBar : ℂ) * Complex.I)

/-- Spherical-wave near-field phase argument along the $z$-axis for centered element index
$\bar{n}$, wavelength $\lambda$, elevation $\phi$, and distance $d$. -/
noncomputable def phaseZ (lam phi dist : ℝ) (nBar : ℤ) : ℝ :=
  -(2 * Real.pi / lam) *
    ((nBar : ℝ) * (lam / 2) * Real.cos phi +
      ((nBar : ℝ) ^ 2 / (2 * dist)) * (lam ^ 2 / 4) * Real.sin phi ^ 2)

/-- Spherical-wave near-field response factor $f^z(\phi, d, \bar{n})$ along the $z$-axis. -/
noncomputable def fZ (lam phi dist : ℝ) (nBar : ℤ) : ℂ :=
  Complex.exp ((phaseZ lam phi dist nBar : ℂ) * Complex.I)

/-- Planar-wave far-field phase argument along the $x$-axis (omitting the Fresnel distance term). -/
noncomputable def phaseXFarField (lam theta phi : ℝ) (nBar : ℤ) : ℝ :=
  -(2 * Real.pi / lam) * ((nBar : ℝ) * (lam / 2) * Real.cos theta * Real.sin phi)

/-- Planar-wave far-field response factor along the $x$-axis. -/
noncomputable def fXFarField (lam theta phi : ℝ) (nBar : ℤ) : ℂ :=
  Complex.exp ((phaseXFarField lam theta phi nBar : ℂ) * Complex.I)

/-- Planar-wave far-field phase argument along the $z$-axis (omitting the Fresnel distance term). -/
noncomputable def phaseZFarField (lam phi : ℝ) (nBar : ℤ) : ℝ :=
  -(2 * Real.pi / lam) * ((nBar : ℝ) * (lam / 2) * Real.cos phi)

/-- Planar-wave far-field response factor along the $z$-axis. -/
noncomputable def fZFarField (lam phi : ℝ) (nBar : ℤ) : ℂ :=
  Complex.exp ((phaseZFarField lam phi nBar : ℂ) * Complex.I)

@[simp, grind =] theorem phaseX_zero (lam theta phi dist : ℝ) :
    phaseX lam theta phi dist 0 = 0 := by simp [phaseX]
@[simp, grind =] theorem phaseZ_zero (lam phi dist : ℝ) : phaseZ lam phi dist 0 = 0 := by
  simp [phaseZ]
@[simp, grind =] theorem phaseXFarField_zero (lam theta phi : ℝ) :
    phaseXFarField lam theta phi 0 = 0 := by simp [phaseXFarField]
@[simp, grind =] theorem phaseZFarField_zero (lam phi : ℝ) : phaseZFarField lam phi 0 = 0 := by
  simp [phaseZFarField]
@[simp, grind =] theorem fX_zero (lam theta phi dist : ℝ) : fX lam theta phi dist 0 = 1 := by
  simp [fX]
@[simp, grind =] theorem fZ_zero (lam phi dist : ℝ) : fZ lam phi dist 0 = 1 := by simp [fZ]
@[simp, grind =] theorem fXFarField_zero (lam theta phi : ℝ) : fXFarField lam theta phi 0 = 1 := by
  simp [fXFarField]
@[simp, grind =] theorem fZFarField_zero (lam phi : ℝ) : fZFarField lam phi 0 = 1 := by
  simp [fZFarField]
@[simp, grind =] theorem norm_fX (lam theta phi dist : ℝ) (nBar : ℤ) :
    ‖fX lam theta phi dist nBar‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I (phaseX lam theta phi dist nBar)
@[simp, grind =] theorem norm_fZ (lam phi dist : ℝ) (nBar : ℤ) : ‖fZ lam phi dist nBar‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I (phaseZ lam phi dist nBar)
@[simp, grind =] theorem norm_fXFarField (lam theta phi : ℝ) (nBar : ℤ) :
    ‖fXFarField lam theta phi nBar‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I (phaseXFarField lam theta phi nBar)
@[simp, grind =] theorem norm_fZFarField (lam phi : ℝ) (nBar : ℤ) :
    ‖fZFarField lam phi nBar‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I (phaseZFarField lam phi nBar)

/-- The difference between the spherical-wave near-field phase `phaseX` and the planar-wave
far-field phase `phaseXFarField` is the quadratic Fresnel distance-dependent term. -/
theorem phaseX_sub_phaseXFarField (lam theta phi dist : ℝ) (nBar : ℤ) (hlam : lam ≠ 0) :
    phaseX lam theta phi dist nBar - phaseXFarField lam theta phi nBar =
      -(Real.pi * lam * (nBar : ℝ) ^ 2 / (4 * dist)) *
        (1 - Real.cos theta ^ 2 * Real.sin phi ^ 2) := by
  unfold phaseX phaseXFarField; field_simp [hlam]; ring

/-- The difference between the spherical-wave near-field phase `phaseZ` and the planar-wave
far-field phase `phaseZFarField` is the quadratic Fresnel distance-dependent term. -/
theorem phaseZ_sub_phaseZFarField (lam phi dist : ℝ) (nBar : ℤ) (hlam : lam ≠ 0) :
    phaseZ lam phi dist nBar - phaseZFarField lam phi nBar =
      -(Real.pi * lam * (nBar : ℝ) ^ 2 / (4 * dist)) * Real.sin phi ^ 2 := by
  unfold phaseZ phaseZFarField; field_simp [hlam]; ring

/-- UPA array response vector $\mathbf{a}_{\mathrm{b}}^x(\theta, \phi, d)$ along the $x$-axis. -/
noncomputable def arrayResponseX (dims : UPADims) (lam theta phi dist : ℝ) : Fin dims.nx → ℂ :=
  fun i ↦ fX lam theta phi dist (centeredIndex dims.nBarX i)

/-- UPA array response vector $\mathbf{a}_{\mathrm{b}}^z(\phi, d)$ along the $z$-axis. -/
noncomputable def arrayResponseZ (dims : UPADims) (lam phi dist : ℝ) : Fin dims.nz → ℂ :=
  fun i ↦ fZ lam phi dist (centeredIndex dims.nBarZ i)

/-- Two-dimensional UPA array response indexed by product pairs
$(i_x, i_z) \in \mathrm{Fin}\,N_{\mathrm{b}}^x \times \mathrm{Fin}\,N_{\mathrm{b}}^z$. -/
noncomputable def arrayResponsePair (dims : UPADims) (lam theta phi dist : ℝ) :
    Fin dims.nx × Fin dims.nz → ℂ :=
  fun p ↦ arrayResponseX dims lam theta phi dist p.1 * arrayResponseZ dims lam phi dist p.2

/-- Flattened Kronecker-product UPA array response vector
$\mathbf{a}_{\mathrm{b}}(\theta, \phi, d) =
\mathbf{a}_{\mathrm{b}}^x(\theta, \phi, d) \otimes \mathbf{a}_{\mathrm{b}}^z(\phi, d)$. -/
noncomputable def arrayResponse (dims : UPADims) (lam theta phi dist : ℝ) : Fin dims.nb → ℂ :=
  fun i ↦ arrayResponsePair dims lam theta phi dist (finProdFinEquiv.symm i)

/-- Planar-wave far-field UPA array response vector along the $x$-axis. -/
noncomputable def arrayResponseFarFieldX (dims : UPADims) (lam theta phi : ℝ) : Fin dims.nx → ℂ :=
  fun i ↦ fXFarField lam theta phi (centeredIndex dims.nBarX i)

/-- Planar-wave far-field UPA array response vector along the $z$-axis. -/
noncomputable def arrayResponseFarFieldZ (dims : UPADims) (lam phi : ℝ) : Fin dims.nz → ℂ :=
  fun i ↦ fZFarField lam phi (centeredIndex dims.nBarZ i)

/-- Flattened planar-wave far-field Kronecker-product UPA array response vector, depending only on
angular direction $(\theta, \phi)$. -/
noncomputable def arrayResponseFarField (dims : UPADims) (lam theta phi : ℝ) : Fin dims.nb → ℂ :=
  fun i ↦
    let p := finProdFinEquiv.symm i
    arrayResponseFarFieldX dims lam theta phi p.1 * arrayResponseFarFieldZ dims lam phi p.2

@[simp, grind =] theorem arrayResponseX_apply (dims : UPADims) (lam theta phi dist : ℝ)
    (i : Fin dims.nx) :
    arrayResponseX dims lam theta phi dist i =
      fX lam theta phi dist (centeredIndex dims.nBarX i) := rfl
@[simp, grind =] theorem arrayResponseZ_apply (dims : UPADims) (lam phi dist : ℝ)
    (i : Fin dims.nz) :
    arrayResponseZ dims lam phi dist i =
      fZ lam phi dist (centeredIndex dims.nBarZ i) := rfl
@[simp, grind =] theorem arrayResponsePair_apply (dims : UPADims) (lam theta phi dist : ℝ)
    (p : Fin dims.nx × Fin dims.nz) :
    arrayResponsePair dims lam theta phi dist p =
      arrayResponseX dims lam theta phi dist p.1 * arrayResponseZ dims lam phi dist p.2 := rfl
@[simp, grind =] theorem arrayResponse_apply (dims : UPADims) (lam theta phi dist : ℝ)
    (i : Fin dims.nb) :
    arrayResponse dims lam theta phi dist i =
      arrayResponsePair dims lam theta phi dist (finProdFinEquiv.symm i) := rfl

/-- `arrayResponsePair` matches the canonical Mathlib Kronecker product
`Matrix.replicateCol (Fin 1) a_x ⊗ₖ Matrix.replicateCol (Fin 1) a_z`. -/
theorem arrayResponsePair_eq_kronecker (dims : UPADims) (lam theta phi dist : ℝ)
    (p : Fin dims.nx × Fin dims.nz) :
    arrayResponsePair dims lam theta phi dist p =
      (Matrix.replicateCol (Fin 1) (arrayResponseX dims lam theta phi dist) ⊗ₖ
        Matrix.replicateCol (Fin 1) (arrayResponseZ dims lam phi dist)) p (0, 0) := rfl

theorem norm_arrayResponseX (dims : UPADims) (lam theta phi dist : ℝ)
    (i : Fin dims.nx) : ‖arrayResponseX dims lam theta phi dist i‖ = 1 := by simp [arrayResponseX]
theorem norm_arrayResponseZ (dims : UPADims) (lam phi dist : ℝ) (i : Fin dims.nz) :
    ‖arrayResponseZ dims lam phi dist i‖ = 1 := by simp [arrayResponseZ]
theorem norm_arrayResponsePair (dims : UPADims) (lam theta phi dist : ℝ)
    (p : Fin dims.nx × Fin dims.nz) :
    ‖arrayResponsePair dims lam theta phi dist p‖ = 1 := by simp [arrayResponsePair]
theorem norm_arrayResponse (dims : UPADims) (lam theta phi dist : ℝ)
    (i : Fin dims.nb) : ‖arrayResponse dims lam theta phi dist i‖ = 1 := by simp [arrayResponse]
theorem norm_arrayResponseFarField (dims : UPADims) (lam theta phi : ℝ)
    (i : Fin dims.nb) : ‖arrayResponseFarField dims lam theta phi i‖ = 1 := by
  simp [arrayResponseFarField, arrayResponseFarFieldX, arrayResponseFarFieldZ]
theorem sum_norm_sq_arrayResponseX (dims : UPADims) (lam theta phi dist : ℝ) :
    ∑ i : Fin dims.nx, ‖arrayResponseX dims lam theta phi dist i‖ ^ 2 = (dims.nx : ℝ) := by simp
theorem sum_norm_sq_arrayResponseZ (dims : UPADims) (lam phi dist : ℝ) :
    ∑ i : Fin dims.nz, ‖arrayResponseZ dims lam phi dist i‖ ^ 2 = (dims.nz : ℝ) := by simp
theorem sum_norm_sq_arrayResponse (dims : UPADims) (lam theta phi dist : ℝ) :
    ∑ i : Fin dims.nb, ‖arrayResponse dims lam theta phi dist i‖ ^ 2 = (dims.nb : ℝ) := by simp

/-! ### Line-of-Sight and Multipath Downlink Channel Vectors -/

/-- Line-of-sight (LoS) downlink channel row vector
$\beta_{u\mathrm{b}}^{1/2} e^{-\mathrm{j}\frac{2\pi}{\lambda} d_{u\mathrm{b}}}
[\mathbf{a}_{\mathrm{b}}(\theta_{u\mathrm{b}}, \phi_{u\mathrm{b}}, d_{u\mathrm{b}})]^{\mathrm{T}}$
from the BS to UE-$u$. -/
noncomputable def losChannelRow (dims : UPADims) (lam beta theta phi dist : ℝ) : Fin dims.nb → ℂ :=
  fun i ↦ (Real.sqrt beta : ℂ) *
    Complex.exp ((-((2 * Real.pi / lam) * dist) : ℝ) * Complex.I) *
    arrayResponse dims lam theta phi dist i

/-- Near-field line-of-sight (LoS) downlink channel column vector
$\mathbf{h}_{u\mathrm{b}} = (\mathbf{h}_{u\mathrm{b}}^{\mathrm{H}})^{\mathrm{H}}$ corresponding
to `losChannelRow`. -/
noncomputable def losChannelVec (dims : UPADims) (lam beta theta phi dist : ℝ) : Fin dims.nb → ℂ :=
  fun i ↦ star (losChannelRow dims lam beta theta phi dist i)

/-- Planar-wave far-field line-of-sight (LoS) downlink channel row vector. -/
noncomputable def losChannelFarFieldRow (dims : UPADims) (lam beta theta phi dist : ℝ) :
    Fin dims.nb → ℂ :=
  fun i ↦ (Real.sqrt beta : ℂ) *
    Complex.exp ((-((2 * Real.pi / lam) * dist) : ℝ) * Complex.I) *
    arrayResponseFarField dims lam theta phi i

/-- Planar-wave far-field line-of-sight (LoS) downlink channel column vector. -/
noncomputable def losChannelFarFieldVec (dims : UPADims) (lam beta theta phi dist : ℝ) :
    Fin dims.nb → ℂ :=
  fun i ↦ star (losChannelFarFieldRow dims lam beta theta phi dist i)

/-- Near-field multipath downlink channel row vector
$\mathbf{h}_{u\mathrm{b}}^{\mathrm{H}} \in \mathbb{C}^{1 \times N_{\mathrm{b}}}$ consisting of the
LoS component plus $L$ non-line-of-sight (NLoS) path contributions. -/
noncomputable def multipathChannelRow (dims : UPADims) (lam beta theta phi dist : ℝ)
    {L : ℕ} (nlosRow : Fin L → Fin dims.nb → ℂ) : Fin dims.nb → ℂ :=
  fun i ↦ losChannelRow dims lam beta theta phi dist i + ∑ l : Fin L, nlosRow l i

/-- Near-field multipath downlink channel column vector $\mathbf{h}_{u\mathrm{b}}$ corresponding to
`multipathChannelRow`. -/
noncomputable def multipathChannelVec (dims : UPADims) (lam beta theta phi dist : ℝ)
    {L : ℕ} (nlosRow : Fin L → Fin dims.nb → ℂ) : Fin dims.nb → ℂ :=
  fun i ↦ star (multipathChannelRow dims lam beta theta phi dist nlosRow i)

/-- Evaluating `channelInner` on the column vector `losChannelVec` coincides with the row-vector
product `dotProduct (losChannelRow ...) w`. -/
theorem channelInner_losChannelVec_eq_dotProduct (dims : UPADims) (lam beta theta phi dist : ℝ)
    (w : Fin dims.nb → ℂ) :
    channelInner (losChannelVec dims lam beta theta phi dist) w =
      dotProduct (losChannelRow dims lam beta theta phi dist) w := by
  unfold channelInner losChannelVec dotProduct
  exact Finset.sum_congr rfl fun i _ ↦ by rw [star_star]

/-- Evaluating `channelInner` on the column vector `multipathChannelVec` coincides with the
row-vector product `dotProduct (multipathChannelRow ...) w`. -/
theorem channelInner_multipathChannelVec_eq_dotProduct (dims : UPADims)
    (lam beta theta phi dist : ℝ) {L : ℕ} (nlosRow : Fin L → Fin dims.nb → ℂ)
    (w : Fin dims.nb → ℂ) :
    channelInner (multipathChannelVec dims lam beta theta phi dist nlosRow) w =
      dotProduct (multipathChannelRow dims lam beta theta phi dist nlosRow) w := by
  unfold channelInner multipathChannelVec dotProduct
  exact Finset.sum_congr rfl fun i _ ↦ by rw [star_star]

@[simp, grind =] theorem multipathChannelRow_zero (dims : UPADims) (lam beta theta phi dist : ℝ)
    (nlosRow : Fin 0 → Fin dims.nb → ℂ) :
    multipathChannelRow dims lam beta theta phi dist nlosRow =
      losChannelRow dims lam beta theta phi dist := by ext i; simp [multipathChannelRow]
theorem norm_losChannelRow (dims : UPADims) (lam beta theta phi dist : ℝ) (i : Fin dims.nb) :
    ‖losChannelRow dims lam beta theta phi dist i‖ = Real.sqrt beta := by
  unfold losChannelRow
  rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, norm_arrayResponse, mul_one, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg beta)]
theorem sum_norm_sq_losChannelRow (dims : UPADims) (lam beta theta phi dist : ℝ)
    (hbeta : 0 ≤ beta) :
    ∑ i : Fin dims.nb, ‖losChannelRow dims lam beta theta phi dist i‖ ^ 2 =
      beta * (dims.nb : ℝ) := by
  simp_rw [norm_losChannelRow dims lam beta theta phi dist, Real.sq_sqrt hbeta]; simp [mul_comm]
theorem vecNormSq_losChannelRow (dims : UPADims) (lam beta theta phi dist : ℝ) (hbeta : 0 ≤ beta) :
    vecNormSq (losChannelRow dims lam beta theta phi dist) = beta * (dims.nb : ℝ) :=
  sum_norm_sq_losChannelRow dims lam beta theta phi dist hbeta

/-- Collinearity of same-direction far-field planar-wave LoS channels: two UEs located in the same
angular direction $(\theta, \phi)$ at arbitrary distances $d_1, d_2$ with large-scale fading
coefficients $\beta_1 > 0$ and $\beta_2 \ge 0$ have proportional far-field channel column vectors
$\mathbf{h}_2 = c \mathbf{h}_1$ with $\|c\| = \sqrt{\beta_2 / \beta_1}$. -/
theorem losChannelFarFieldVec_collinear (dims : UPADims) (lam beta1 beta2 theta phi d1 d2 : ℝ)
    (hbeta1 : 0 < beta1) (hbeta2 : 0 ≤ beta2) :
    ∃ c : ℂ, ‖c‖ = Real.sqrt (beta2 / beta1) ∧
      ∀ i : Fin dims.nb,
        losChannelFarFieldVec dims lam beta2 theta phi d2 i =
          c * losChannelFarFieldVec dims lam beta1 theta phi d1 i := by
  let phaseDiff : ℝ := (2 * Real.pi / lam) * (d2 - d1)
  let c : ℂ := ((Real.sqrt beta2 / Real.sqrt beta1 : ℝ) : ℂ) *
    Complex.exp ((phaseDiff : ℂ) * Complex.I)
  refine ⟨c, ?_, fun i ↦ ?_⟩
  · dsimp only [c]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg beta2) (Real.sqrt_nonneg beta1)),
      Real.sqrt_div hbeta2]
  · unfold losChannelFarFieldVec losChannelFarFieldRow
    dsimp only [c, phaseDiff]
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj,
      map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
    have hsqrt1 : (Real.sqrt beta1 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hbeta1))
    have hexp :
        Complex.exp ((((2 * Real.pi / lam) * (d2 - d1) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (-(((-(2 * Real.pi / lam * d1) : ℝ) : ℂ) * Complex.I)) =
        Complex.exp (-(((-(2 * Real.pi / lam * d2) : ℝ) : ℂ) * Complex.I)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc
      (Real.sqrt beta2 : ℂ) *
          Complex.exp (-(((-(2 * Real.pi / lam * d2) : ℝ) : ℂ) * Complex.I)) *
          (starRingEnd ℂ) (arrayResponseFarField dims lam theta phi i)
        = ((Real.sqrt beta2 : ℂ) / (Real.sqrt beta1 : ℂ) * (Real.sqrt beta1 : ℂ)) *
            (Complex.exp ((((2 * Real.pi / lam) * (d2 - d1) : ℝ) : ℂ) * Complex.I) *
              Complex.exp (-(((-(2 * Real.pi / lam * d1) : ℝ) : ℂ) * Complex.I))) *
            (starRingEnd ℂ) (arrayResponseFarField dims lam theta phi i) := by
          rw [div_mul_cancel₀ _ hsqrt1, hexp]
      _ = ((Real.sqrt beta2 / Real.sqrt beta1 : ℝ) : ℂ) *
            Complex.exp ((((2 * Real.pi / lam) * (d2 - d1) : ℝ) : ℂ) * Complex.I) *
            ((Real.sqrt beta1 : ℂ) *
              Complex.exp (-(((-(2 * Real.pi / lam * d1) : ℝ) : ℂ) * Complex.I)) *
              (starRingEnd ℂ) (arrayResponseFarField dims lam theta phi i)) := by
          push_cast; ring

end Papers.arxiv_2503_14100
