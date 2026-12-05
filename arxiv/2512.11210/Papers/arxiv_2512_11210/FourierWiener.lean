module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David M. Ambrose, Milton C. Lopes Filho,
   Anna L. Mazzucato, Helena J. Nussenzveig Lopes, "Pseudomeasure distributions for
   nonseparable, nonlocal mean field games", arXiv:2512.11210 (v1),
   https://arxiv.org/abs/2512.11210v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.MetricSpace.Polish
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.Decay
import TauCeti.Analysis.Fourier.Torus.Smooth

/-!
# Torus Harmonic Analysis and Exponentially Weighted Wiener Algebras

This module develops Sections 1 and 2 of the spatial harmonic-analysis foundation for
`arXiv:2512.11210v1`: the $d$-dimensional periodic torus
$\mathbb{T}^d = (\mathbb{R} / 2\pi\mathbb{Z})^d$, normalized Haar probability measure,
Euclidean frequency norm $|k|$ and exponential lattice summability, multivariate Fourier modes
$e^{i k \cdot x}$ and Fourier coefficients, Fourier inversion, uniqueness, Hermitian synthesis,
submultiplicative weighted convolution, and the exponentially weighted Wiener Banach algebras
$B_\beta(\mathbb{T}^d)$ together with smooth and holomorphic strip regularity for $\beta > 0$.

## Main declarations

* `Papers.arxiv_2512_11210.Torus`: the spatial torus $(\mathbb{R} / 2\pi\mathbb{Z})^d$.
* `Papers.arxiv_2512_11210.torusToUnit`: coordinatewise rescaling homeomorphism onto
  `UnitAddTorus (Fin d)`.
* `Papers.arxiv_2512_11210.torusHaar`: normalized Haar probability measure on `Torus d`.
* `Papers.arxiv_2512_11210.freqNorm`: Euclidean frequency norm $|k|$ for $k \in \mathbb{Z}^d$.
* `Papers.arxiv_2512_11210.torusFourier`, `Papers.arxiv_2512_11210.torusFourierCoeff`:
  multivariate Fourier modes $e^{i k \cdot x}$ and Fourier coefficients.
* `Papers.arxiv_2512_11210.WienerSpace`: weighted Wiener spaces $B_\beta(\mathbb{T}^d)$,
  equipped with Banach space completeness and Banach algebra submultiplicativity for
  $\beta \ge 0$, monotone continuous inclusions, $C^\infty$ smoothness, and holomorphic strip
  extension `WienerSpace.differentiableOn_complexExtension_of_pos` for $\beta > 0$.

## Source correspondence

* Section `functionSpacesOperatorEstimates` of `arXiv:2512.11210v1` (torus Fourier conventions,
  definition and Banach algebra property of $B_\beta$, and analytic strip regularity for
  $\beta > 0$).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Complex Filter Topology Set
open scoped Real ENNReal NNReal ComplexConjugate ContDiff

namespace Papers.arxiv_2512_11210

/-! ### 1. Spatial Torus, Normalized Haar Measure, and Fourier Modes -/

/-- Positivity of the spatial period $2\pi$. -/
scoped instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The $d$-dimensional spatial torus $[0, 2\pi]^d$ with periodic boundary conditions,
modeled as `Fin d → AddCircle (2 * Real.pi)`. -/
abbrev Torus (d : ℕ) : Type := Fin d → AddCircle (2 * Real.pi)

/-- Coordinatewise additive equivalence from `Torus d` to `UnitAddTorus (Fin d)` dividing each
coordinate by $2\pi$. -/
def torusToUnitAddEquiv (d : ℕ) : Torus d ≃+ UnitAddTorus (Fin d) :=
  AddEquiv.piCongrRight fun _ ↦
    AddCircle.equivAddCircle (2 * Real.pi) 1 (by positivity) one_ne_zero

/-- Coordinatewise homeomorphism from `Torus d` to `UnitAddTorus (Fin d)` dividing each
coordinate by $2\pi$. -/
def torusToUnit (d : ℕ) : Torus d ≃ₜ UnitAddTorus (Fin d) :=
  Homeomorph.piCongrRight fun _ ↦
    AddCircle.homeomorphAddCircle (2 * Real.pi) 1 (by positivity) one_ne_zero

@[simp]
theorem torusToUnit_apply (d : ℕ) (x : Torus d) (i : Fin d) :
    torusToUnit d x i =
      AddCircle.homeomorphAddCircle (2 * Real.pi) 1 (by positivity) one_ne_zero (x i) := by
  rfl

@[simp]
theorem torusToUnit_symm_apply (d : ℕ) (z : UnitAddTorus (Fin d)) (i : Fin d) :
    (torusToUnit d).symm z i =
      (AddCircle.homeomorphAddCircle (2 * Real.pi) 1 (by positivity) one_ne_zero).symm (z i) := by
  rfl

private lemma torusToUnit_eq_addEquiv (d : ℕ) (x : Torus d) :
    torusToUnit d x = torusToUnitAddEquiv d x := by ext i; rfl

@[simp]
theorem torusToUnit_zero (d : ℕ) : torusToUnit d 0 = 0 := by
  rw [torusToUnit_eq_addEquiv, map_zero]

@[simp]
theorem torusToUnit_add (d : ℕ) (x y : Torus d) :
    torusToUnit d (x + y) = torusToUnit d x + torusToUnit d y := by
  simp only [torusToUnit_eq_addEquiv, map_add]

@[simp]
theorem torusToUnit_neg (d : ℕ) (x : Torus d) :
    torusToUnit d (-x) = -torusToUnit d x := by
  simp only [torusToUnit_eq_addEquiv, map_neg]

@[simp]
theorem torusToUnit_sub (d : ℕ) (x y : Torus d) :
    torusToUnit d (x - y) = torusToUnit d x - torusToUnit d y := by
  simp only [torusToUnit_eq_addEquiv, map_sub]

/-- On real coordinate lifts, `torusToUnit d` divides each coordinate by $2\pi$. -/
theorem torusToUnit_coe (d : ℕ) (y : Fin d → ℝ) :
    torusToUnit d (fun i ↦ (y i : AddCircle (2 * Real.pi))) =
      fun i ↦ ((y i / (2 * Real.pi) : ℝ) : UnitAddCircle) := by
  ext i; simp [torusToUnit_apply, div_eq_mul_inv]

/-- Normalized Haar probability measure on `Torus d`. -/
def torusHaar (d : ℕ) : Measure (Torus d) :=
  Measure.pi fun _ : Fin d ↦ (AddCircle.haarAddCircle : Measure (AddCircle (2 * Real.pi)))

/-- `torusHaar d` is a probability measure. -/
instance instIsProbabilityMeasureTorusHaar (d : ℕ) : IsProbabilityMeasure (torusHaar d) := by
  unfold torusHaar; infer_instance

/-- `torusHaar d` is translation-invariant. -/
instance instIsAddLeftInvariantTorusHaar (d : ℕ) : (torusHaar d).IsAddLeftInvariant := by
  unfold torusHaar; infer_instance

/-- `torusHaar d` is a regular Borel measure. -/
instance instRegularTorusHaar (d : ℕ) : (torusHaar d).Regular := by
  have : SecondCountableTopology (Torus d) := inferInstance
  infer_instance

/-- `torusHaar d` gives positive measure to nonempty open sets. -/
instance instIsOpenPosMeasureTorusHaar (d : ℕ) : (torusHaar d).IsOpenPosMeasure := by
  unfold torusHaar; infer_instance

private lemma measurePreserving_circleToUnit :
    MeasurePreserving
      (AddCircle.homeomorphAddCircle (2 * Real.pi) 1 (by positivity) one_ne_zero)
      (AddCircle.haarAddCircle : Measure (AddCircle (2 * Real.pi)))
      (AddCircle.haarAddCircle : Measure UnitAddCircle) := by
  set φ := AddCircle.equivAddCircle (2 * Real.pi) 1 (by positivity) one_ne_zero
  set φh := AddCircle.homeomorphAddCircle (2 * Real.pi) 1 (by positivity) one_ne_zero
  have hmeas : Measurable φh := φh.continuous.measurable
  refine ⟨hmeas, ?_⟩
  let μ : Measure UnitAddCircle :=
    Measure.map φh (AddCircle.haarAddCircle : Measure (AddCircle (2 * Real.pi)))
  have : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : μ.IsAddLeftInvariant := ⟨fun z ↦ by
    obtain ⟨x, rfl⟩ := φh.surjective z
    rw [Measure.map_map (measurable_const_add _) hmeas]
    have hcomp : ((φh x + ·) ∘ φh) = (φh ∘ (x + ·)) := funext fun y ↦ (map_add φ x y).symm
    rw [hcomp, ← Measure.map_map hmeas (measurable_const_add x), map_add_left_eq_self]⟩
  exact (Measure.addHaarMeasure_eq_iff ⊤ μ).2 (by change μ Set.univ = 1; exact measure_univ) |>.symm

/-- `torusToUnit d` is measure-preserving from `torusHaar d` to `volume` on
`UnitAddTorus (Fin d)`. -/
theorem measurePreserving_torusToUnit (d : ℕ) :
    MeasurePreserving (torusToUnit d) (torusHaar d) volume := by
  rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
  exact measurePreserving_pi _ _ fun _ ↦ measurePreserving_circleToUnit

/-- The standard product Lebesgue `volume` on `Torus d` equals $(2\pi)^d$ times `torusHaar d`. -/
theorem volume_torus_eq_smul_torusHaar (d : ℕ) :
    (volume : Measure (Torus d)) = ENNReal.ofReal ((2 * Real.pi) ^ d) • torusHaar d := by
  refine (Measure.pi_eq (μ := fun _ : Fin d ↦ (volume : Measure (AddCircle (2 * Real.pi))))
    fun s hs ↦ ?_)
  rw [smul_apply, torusHaar, Measure.pi_pi, smul_eq_mul,
    ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  have hcard : d = (Finset.univ : Finset (Fin d)).card := by simp
  nth_rw 1 [hcard]
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [AddCircle.volume_eq_smul_haarAddCircle (T := 2 * Real.pi), smul_apply, smul_eq_mul]

/-- The Euclidean frequency norm $|k| = \sqrt{\sum_{i=1}^d k_i^2}$ for $k \in \mathbb{Z}^d$. -/
def freqNorm {d : ℕ} (k : Fin d → ℤ) : ℝ :=
  ‖WithLp.toLp 2 (fun i : Fin d ↦ (k i : ℝ))‖

theorem freqNorm_def {d : ℕ} (k : Fin d → ℤ) :
    freqNorm k = ‖WithLp.toLp 2 (fun i : Fin d ↦ (k i : ℝ))‖ := by rfl

@[simp]
theorem freqNorm_zero {d : ℕ} : freqNorm (0 : Fin d → ℤ) = 0 := by
  have h0 : WithLp.toLp 2 (fun i : Fin d ↦ ((0 : Fin d → ℤ) i : ℝ)) = 0 := by ext i; simp
  rw [freqNorm, h0, norm_zero]

@[simp]
theorem freqNorm_neg {d : ℕ} (k : Fin d → ℤ) : freqNorm (-k) = freqNorm k := by
  have h : (fun i : Fin d ↦ ((-k) i : ℝ)) = -fun i : Fin d ↦ (k i : ℝ) := by ext i; simp
  rw [freqNorm, h, WithLp.toLp_neg, norm_neg, ← freqNorm]

/-- The Euclidean frequency norm is nonnegative. -/
theorem freqNorm_nonneg {d : ℕ} (k : Fin d → ℤ) : 0 ≤ freqNorm k := norm_nonneg _

/-- Triangle inequality $|k + j| \le |k| + |j|$ for the Euclidean frequency norm. -/
theorem freqNorm_add_le {d : ℕ} (k j : Fin d → ℤ) :
    freqNorm (k + j) ≤ freqNorm k + freqNorm j := by
  have h : (fun i : Fin d ↦ ((k + j) i : ℝ)) =
      (fun i : Fin d ↦ (k i : ℝ)) + fun i : Fin d ↦ (j i : ℝ) := by ext i; simp
  rw [freqNorm, h, WithLp.toLp_add]
  exact norm_add_le _ _

/-- Reverse triangle inequality in convolution form: $|k| \le |k - j| + |j|$. -/
theorem freqNorm_le_sub_add {d : ℕ} (k j : Fin d → ℤ) :
    freqNorm k ≤ freqNorm (k - j) + freqNorm j := by
  simpa only [sub_add_cancel] using freqNorm_add_le (k - j) j

/-- The square of the Euclidean frequency norm equals $\sum_{i=1}^d k_i^2$. -/
theorem freqNorm_sq {d : ℕ} (k : Fin d → ℤ) :
    freqNorm k ^ 2 = ∑ i : Fin d, (k i : ℝ) ^ 2 := by
  rw [freqNorm, EuclideanSpace.real_norm_sq_eq]

/-- Every coordinate $|k_i|$ is bounded by the Euclidean frequency norm $|k|$. -/
theorem abs_coord_le_freqNorm {d : ℕ} (k : Fin d → ℤ) (i : Fin d) :
    |(k i : ℝ)| ≤ freqNorm k := by
  rw [← sq_le_sq₀ (abs_nonneg _) (freqNorm_nonneg k), sq_abs, freqNorm_sq]
  exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (k j : ℝ)) (Finset.mem_univ i)

/-- The $\ell^\infty$ norm of $k \in \mathbb{Z}^d$ is bounded by `freqNorm k`. -/
theorem norm_le_freqNorm {d : ℕ} (k : Fin d → ℤ) : ‖k‖ ≤ freqNorm k := by
  refine (pi_norm_le_iff_of_nonneg (freqNorm_nonneg k)).2 fun i ↦ ?_
  rw [Int.norm_eq_abs, ← Int.cast_abs]
  simpa using abs_coord_le_freqNorm k i

/-- Cauchy–Schwarz bound $\sum_{i=1}^d |k_i| \le \sqrt{d}\,|k|$. -/
theorem sum_abs_coord_le {d : ℕ} (k : Fin d → ℤ) :
    ∑ i : Fin d, |(k i : ℝ)| ≤ Real.sqrt d * freqNorm k := by
  have hnonneg : 0 ≤ ∑ i : Fin d, |(k i : ℝ)| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hrhs : 0 ≤ Real.sqrt d * freqNorm k := mul_nonneg (Real.sqrt_nonneg _) (freqNorm_nonneg k)
  rw [← sq_le_sq₀ hnonneg hrhs, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), freqNorm_sq]
  simpa [sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
    (fun _ ↦ (1 : ℝ)) (fun i ↦ |(k i : ℝ)|)

/-- Every nonzero integer frequency vector satisfies $1 \le |k|$. -/
theorem one_le_freqNorm_of_ne_zero {d : ℕ} {k : Fin d → ℤ} (hk : k ≠ 0) :
    1 ≤ freqNorm k := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hk
  exact (by exact_mod_cast Int.one_le_abs hi : (1 : ℝ) ≤ |(k i : ℝ)|).trans
    (abs_coord_le_freqNorm k i)

/-- Exponential sums $\sum_{k \in \mathbb{Z}^d} (1 + |k|)^N e^{-c |k|}$ converge for all $c > 0$
and $N \in \mathbb{N}$. -/
theorem summable_one_add_freqNorm_pow_mul_exp {d : ℕ} (N : ℕ) {c : ℝ} (hc : 0 < c) :
    Summable fun k : Fin d → ℤ ↦ (1 + freqNorm k) ^ N * Real.exp (-c * freqNorm k) := by
  set M := N + d + 1
  have hC_pos : 0 < c ^ M := pow_pos hc M
  set C : ℝ := (M.factorial : ℝ) * Real.exp c / c ^ M
  have hC0 : 0 ≤ C := div_nonneg (by positivity) hC_pos.le
  have hmaj : Summable fun k : Fin d → ℤ ↦ C * ((1 + ‖k‖) ^ (d + 1))⁻¹ := by
    simpa [Fintype.card_fin] using
      (TauCeti.summable_pi_int_inv_one_add_norm_pow (d := Fin d)).mul_left C
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (pow_nonneg (by linarith [freqNorm_nonneg k]) _) (Real.exp_nonneg _))
    (fun k ↦ ?_) hmaj
  have hfk : 0 ≤ freqNorm k := freqNorm_nonneg k
  have h1fk : 0 < 1 + freqNorm k := by linarith
  have hexp_bound : (1 + freqNorm k) ^ M * Real.exp (-c * freqNorm k) ≤ C := by
    have hstep := Real.pow_div_factorial_le_exp (c * (1 + freqNorm k))
      (mul_nonneg hc.le (by linarith)) M
    rw [mul_pow, div_le_iff₀ (Nat.cast_pos.2 (Nat.factorial_pos M))] at hstep
    have hstep2 : c ^ M * ((1 + freqNorm k) ^ M * Real.exp (-c * freqNorm k)) ≤
        (M.factorial : ℝ) * Real.exp c := by
      calc c ^ M * ((1 + freqNorm k) ^ M * Real.exp (-c * freqNorm k))
          = c ^ M * (1 + freqNorm k) ^ M * Real.exp (-c * freqNorm k) := by ring
        _ ≤ Real.exp (c * (1 + freqNorm k)) * (M.factorial : ℝ) * Real.exp (-c * freqNorm k) :=
            mul_le_mul_of_nonneg_right hstep (Real.exp_nonneg _)
        _ = (M.factorial : ℝ) * (Real.exp (c * (1 + freqNorm k)) * Real.exp (-c * freqNorm k)) := by
            ring
        _ = (M.factorial : ℝ) * Real.exp c := by
            rw [← Real.exp_add]; congr 2; ring
    exact (le_div_iff₀ hC_pos).2 (by linarith)
  have hsplit : (1 + freqNorm k) ^ N * Real.exp (-c * freqNorm k) * (1 + freqNorm k) ^ (d + 1) =
      (1 + freqNorm k) ^ M * Real.exp (-c * freqNorm k) := by
    have hM : N + (d + 1) = M := by omega
    rw [mul_right_comm, ← pow_add, hM]
  calc (1 + freqNorm k) ^ N * Real.exp (-c * freqNorm k)
      = (1 + freqNorm k) ^ M * Real.exp (-c * freqNorm k) * ((1 + freqNorm k) ^ (d + 1))⁻¹ := by
        rw [← hsplit, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ h1fk.ne'), mul_one]
    _ ≤ C * ((1 + freqNorm k) ^ (d + 1))⁻¹ :=
        mul_le_mul_of_nonneg_right hexp_bound (inv_nonneg.2 (pow_nonneg h1fk.le _))
    _ ≤ C * ((1 + ‖k‖) ^ (d + 1))⁻¹ := mul_le_mul_of_nonneg_left
        (inv_anti₀ (pow_pos (by positivity) _)
          (pow_le_pow_left₀ (by positivity) (by linarith [norm_le_freqNorm k]) (d + 1))) hC0

/-- Exponential series $\sum_{k \in \mathbb{Z}^d} e^{-c |k|}$ converge for every $c > 0$. -/
theorem summable_exp_neg_mul_freqNorm {d : ℕ} {c : ℝ} (hc : 0 < c) :
    Summable fun k : Fin d → ℤ ↦ Real.exp (-c * freqNorm k) := by
  simpa using summable_one_add_freqNorm_pow_mul_exp (d := d) 0 hc

/-- The multivariate Fourier mode $e^{i k \cdot x} = \prod_{j=1}^d e^{i k_j x_j}$ on `Torus d`. -/
def torusFourier {d : ℕ} (k : Fin d → ℤ) : C(Torus d, ℂ) where
  toFun x := ∏ i : Fin d, fourier (k i) (x i)
  continuous_toFun := by fun_prop

@[simp]
theorem torusFourier_apply {d : ℕ} (k : Fin d → ℤ) (x : Torus d) :
    torusFourier k x = ∏ i : Fin d, fourier (k i) (x i) := by rfl

private lemma circleFourier_comp_toUnit (n : ℤ) (x : AddCircle (2 * Real.pi)) :
    fourier n x =
      fourier n (AddCircle.homeomorphAddCircle (2 * Real.pi) 1 (by positivity) one_ne_zero x) := by
  induction x using QuotientAddGroup.induction_on with | H y =>
  rw [AddCircle.homeomorphAddCircle_apply_mk, fourier_coe_apply, fourier_coe_apply]
  congr 1
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  push_cast; field_simp [hpi]

/-- `torusFourier k` agrees with `UnitAddTorus.mFourier k` pulled back along `torusToUnit d`. -/
theorem torusFourier_eq_mFourier_comp {d : ℕ} (k : Fin d → ℤ) (x : Torus d) :
    torusFourier k x = UnitAddTorus.mFourier k (torusToUnit d x) := by
  rw [torusFourier_apply, UnitAddTorus.mFourier]
  exact Finset.prod_congr rfl fun i _ ↦ circleFourier_comp_toUnit (k i) (x i)

private lemma mFourier_eq_torusFourier_comp_symm {d : ℕ} (k : Fin d → ℤ)
    (z : UnitAddTorus (Fin d)) :
    UnitAddTorus.mFourier k z = torusFourier k ((torusToUnit d).symm z) := by
  rw [torusFourier_eq_mFourier_comp, Homeomorph.apply_symm_apply]

/-- On real coordinate lifts, `torusFourier k` evaluates to $e^{i k \cdot y}$. -/
theorem torusFourier_coe_apply {d : ℕ} (k : Fin d → ℤ) (y : Fin d → ℝ) :
    torusFourier k (fun i ↦ (y i : AddCircle (2 * Real.pi))) =
      Complex.exp (Complex.I * ∑ i : Fin d, (k i : ℂ) * (y i : ℂ)) := by
  rw [torusFourier_eq_mFourier_comp, torusToUnit_coe, TauCeti.UnitAddTorus.mFourier_coe_apply]
  congr 1
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  push_cast; field_simp [hpi]

@[simp]
theorem torusFourier_zero {d : ℕ} : torusFourier (0 : Fin d → ℤ) = 1 := by
  ext x
  rw [torusFourier_eq_mFourier_comp, UnitAddTorus.mFourier_zero, ContinuousMap.one_apply,
    ContinuousMap.one_apply]

theorem torusFourier_eval_zero {d : ℕ} (k : Fin d → ℤ) :
    torusFourier k (0 : Torus d) = 1 := by simp [torusFourier_apply]

theorem torusFourier_neg {d : ℕ} (k : Fin d → ℤ) (x : Torus d) :
    torusFourier (-k) x = conj (torusFourier k x) := by
  simp only [torusFourier_eq_mFourier_comp, UnitAddTorus.mFourier_neg]

theorem torusFourier_add {d : ℕ} (k j : Fin d → ℤ) (x : Torus d) :
    torusFourier (k + j) x = torusFourier k x * torusFourier j x := by
  simp only [torusFourier_eq_mFourier_comp, UnitAddTorus.mFourier_add]

theorem torusFourier_apply_add {d : ℕ} (k : Fin d → ℤ) (x y : Torus d) :
    torusFourier k (x + y) = torusFourier k x * torusFourier k y := by
  simp only [torusFourier_eq_mFourier_comp, torusToUnit_add, UnitAddTorus.mFourier_apply_add]

theorem norm_torusFourier_apply {d : ℕ} (k : Fin d → ℤ) (x : Torus d) :
    ‖torusFourier k x‖ = 1 := by
  rw [torusFourier_eq_mFourier_comp, UnitAddTorus.norm_mFourier_apply]

@[simp]
theorem norm_torusFourier {d : ℕ} (k : Fin d → ℤ) : ‖torusFourier k‖ = 1 :=
  le_antisymm ((ContinuousMap.norm_le _ zero_le_one).2 fun x ↦ (norm_torusFourier_apply k x).le)
    ((by simp : (1 : ℝ) ≤ ‖torusFourier k 0‖).trans ((torusFourier k).norm_coe_le_norm 0))

/-- Complex-valued Fourier coefficient $\hat{f}_k = \int_{\mathbb{T}^d} e^{-i k \cdot x} f(x)\,dx$
with respect to `torusHaar d`. -/
def torusFourierCoeffC {d : ℕ} (f : Torus d → ℂ) (k : Fin d → ℤ) : ℂ :=
  ∫ x, torusFourier (-k) x * f x ∂(torusHaar d)

/-- Fourier coefficient $\hat{f}_k = \int_{\mathbb{T}^d} e^{-i k \cdot x} f(x)\,dx$ of a
real-valued function $f : \mathbb{T}^d \to \mathbb{R}$ with respect to `torusHaar d`. -/
def torusFourierCoeff {d : ℕ} (f : Torus d → ℝ) (k : Fin d → ℤ) : ℂ :=
  ∫ x, torusFourier (-k) x * (f x : ℂ) ∂(torusHaar d)

theorem torusFourierCoeff_def {d : ℕ} (f : Torus d → ℝ) (k : Fin d → ℤ) :
    torusFourierCoeff f k = ∫ x, torusFourier (-k) x * (f x : ℂ) ∂(torusHaar d) := by rfl

theorem torusFourierCoeff_eq_torusFourierCoeffC {d : ℕ} (f : Torus d → ℝ) (k : Fin d → ℤ) :
    torusFourierCoeff f k = torusFourierCoeffC (fun x ↦ (f x : ℂ)) k := by rfl

/-- `torusFourierCoeffC` coincides with `UnitAddTorus.mFourierCoeff` on the pushforward along
`(torusToUnit d).symm`. -/
theorem torusFourierCoeffC_eq_mFourierCoeff {d : ℕ} (f : Torus d → ℂ) (k : Fin d → ℤ) :
    torusFourierCoeffC f k = UnitAddTorus.mFourierCoeff (f ∘ (torusToUnit d).symm) k := by
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, torusFourierCoeffC]
  have hmp := measurePreserving_torusToUnit d
  have hme := (torusToUnit d).toMeasurableEquiv.measurableEmbedding
  rw [← Homeomorph.toMeasurableEquiv_coe] at hmp
  rw [← hmp.integral_comp hme
    (fun z ↦ UnitAddTorus.mFourier (-k) z • (f ∘ (torusToUnit d).symm) z)]
  congr 1 with x
  change torusFourier (-k) x * f x =
    UnitAddTorus.mFourier (-k) (torusToUnit d x) * f ((torusToUnit d).symm (torusToUnit d x))
  rw [torusFourier_eq_mFourier_comp, Homeomorph.symm_apply_apply]

theorem torusFourierCoeff_eq_mFourierCoeff {d : ℕ} (f : Torus d → ℝ) (k : Fin d → ℤ) :
    torusFourierCoeff f k =
      UnitAddTorus.mFourierCoeff (fun z ↦ (f ((torusToUnit d).symm z) : ℂ)) k :=
  torusFourierCoeffC_eq_mFourierCoeff (fun x ↦ (f x : ℂ)) k

@[simp]
theorem torusFourierCoeff_zero_fn {d : ℕ} (k : Fin d → ℤ) :
    torusFourierCoeff (0 : Torus d → ℝ) k = 0 := by simp [torusFourierCoeff]

/-- Hermitian symmetry $\hat{f}_{-k} = \overline{\hat{f}_k}$ for real-valued functions. -/
theorem torusFourierCoeff_neg_freq {d : ℕ} (f : Torus d → ℝ) (k : Fin d → ℤ) :
    torusFourierCoeff f (-k) = conj (torusFourierCoeff f k) := by
  rw [torusFourierCoeff, torusFourierCoeff, ← integral_conj]
  congr 1 with x
  rw [map_mul, ← torusFourier_neg, neg_neg, conj_ofReal]

private lemma integrable_torusFourier_mul {d : ℕ} {f : Torus d → ℝ}
    (hf : Integrable f (torusHaar d)) (k : Fin d → ℤ) :
    Integrable (fun x ↦ torusFourier (-k) x * (f x : ℂ)) (torusHaar d) :=
  (hf.ofReal : Integrable (fun x ↦ (f x : ℂ)) (torusHaar d)).bdd_mul
    (torusFourier (-k)).continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ (norm_torusFourier_apply _ x).le)

/-- Linearity of `torusFourierCoeff` under addition of integrable functions. -/
theorem torusFourierCoeff_add {d : ℕ} {f g : Torus d → ℝ}
    (hf : Integrable f (torusHaar d)) (hg : Integrable g (torusHaar d)) (k : Fin d → ℤ) :
    torusFourierCoeff (f + g) k = torusFourierCoeff f k + torusFourierCoeff g k := by
  simp only [torusFourierCoeff, Pi.add_apply, Complex.ofReal_add, mul_add]
  exact integral_add (integrable_torusFourier_mul hf k) (integrable_torusFourier_mul hg k)

@[simp]
theorem torusFourierCoeff_neg {d : ℕ} (f : Torus d → ℝ) (k : Fin d → ℤ) :
    torusFourierCoeff (-f) k = -torusFourierCoeff f k := by
  simp [torusFourierCoeff, mul_neg, integral_neg]

theorem torusFourierCoeff_sub {d : ℕ} {f g : Torus d → ℝ}
    (hf : Integrable f (torusHaar d)) (hg : Integrable g (torusHaar d)) (k : Fin d → ℤ) :
    torusFourierCoeff (f - g) k = torusFourierCoeff f k - torusFourierCoeff g k := by
  rw [sub_eq_add_neg, torusFourierCoeff_add hf hg.neg, torusFourierCoeff_neg, sub_eq_add_neg]

@[simp]
theorem torusFourierCoeff_smul {d : ℕ} (c : ℝ) (f : Torus d → ℝ) (k : Fin d → ℤ) :
    torusFourierCoeff (c • f) k = (c : ℂ) * torusFourierCoeff f k := by
  calc torusFourierCoeff (c • f) k
      = ∫ x, (c : ℂ) * (torusFourier (-k) x * (f x : ℂ)) ∂(torusHaar d) :=
        integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]; ring)
    _ = (c : ℂ) * torusFourierCoeff f k := integral_const_mul (c : ℂ) _

/-- Uniform norm bound $|\hat{f}_k| \le \|f\|_{C(\mathbb{T}^d)}$ for continuous functions. -/
theorem norm_torusFourierCoeff_le_norm {d : ℕ} (f : C(Torus d, ℝ)) (k : Fin d → ℤ) :
    ‖torusFourierCoeff f k‖ ≤ ‖f‖ := by
  rw [torusFourierCoeff_eq_mFourierCoeff]
  refine TauCeti.UnitAddTorus.norm_mFourierCoeff_le (fun z ↦ ?_) k
  simpa [Complex.norm_real] using f.norm_coe_le_norm ((torusToUnit d).symm z)

@[simp]
theorem torusFourierCoeffC_torusFourier {d : ℕ} (n k : Fin d → ℤ) :
    torusFourierCoeffC (torusFourier n) k = (Pi.single n 1 : (Fin d → ℤ) → ℂ) k := by
  rw [torusFourierCoeffC_eq_mFourierCoeff]
  have h : ((torusFourier n : Torus d → ℂ) ∘ (torusToUnit d).symm) =
      (UnitAddTorus.mFourier n : UnitAddTorus (Fin d) → ℂ) :=
    funext fun z ↦ (mFourier_eq_torusFourier_comp_symm n z).symm
  rw [h, TauCeti.UnitAddTorus.mFourierCoeff_mFourier]

/-- The Fourier coefficients of an absolutely summable trigonometric series recover $c$. -/
theorem torusFourierCoeffC_tsum {d : ℕ} {c : (Fin d → ℤ) → ℂ} (hc : Summable fun n ↦ ‖c n‖)
    (k : Fin d → ℤ) :
    torusFourierCoeffC (fun x ↦ ∑' n, c n * torusFourier n x) k = c k := by
  rw [torusFourierCoeffC_eq_mFourierCoeff]
  have h : ((fun x ↦ ∑' n, c n * torusFourier n x) ∘ (torusToUnit d).symm) =
      fun z ↦ ∑' n, c n • UnitAddTorus.mFourier n z := by
    ext z; dsimp only [Function.comp_apply]; congr 1 with n
    rw [mFourier_eq_torusFourier_comp_symm, smul_eq_mul]
  rw [h, TauCeti.UnitAddTorus.mFourierCoeff_tsum_smul_mFourier hc]

/-- Pointwise Fourier inversion for continuous complex-valued functions on `Torus d` with
summable Fourier coefficients. -/
theorem hasSum_torusFourier_seriesC_apply {d : ℕ} {f : C(Torus d, ℂ)}
    (hf : Summable fun k ↦ ‖torusFourierCoeffC f k‖) (x : Torus d) :
    HasSum (fun k ↦ torusFourierCoeffC f k * torusFourier k x) (f x) := by
  set F : C(UnitAddTorus (Fin d), ℂ) :=
    f.comp ⟨(torusToUnit d).symm, (torusToUnit d).symm.continuous⟩
  have hcoeff (k : Fin d → ℤ) : UnitAddTorus.mFourierCoeff F k = torusFourierCoeffC f k :=
    (torusFourierCoeffC_eq_mFourierCoeff f k).symm
  have hsumF : Summable (UnitAddTorus.mFourierCoeff F) :=
    Summable.of_norm (by simpa [hcoeff] using hf)
  convert UnitAddTorus.hasSum_mFourier_series_apply_of_summable hsumF (torusToUnit d x) using 1
  · ext k; rw [hcoeff, torusFourier_eq_mFourier_comp, smul_eq_mul]
  · simp [F]

/-- Pointwise Fourier inversion for continuous real-valued functions on `Torus d` with summable
Fourier coefficients. -/
theorem torusFourier_inversion {d : ℕ} {f : C(Torus d, ℝ)}
    (hf : Summable fun k ↦ ‖torusFourierCoeff f k‖) (x : Torus d) :
    (f x : ℂ) = ∑' k, torusFourierCoeff f k * torusFourier k x :=
  (hasSum_torusFourier_seriesC_apply
    (f := ⟨fun y ↦ (f y : ℂ), Complex.continuous_ofReal.comp f.continuous⟩) hf x).tsum_eq.symm

/-- Real-part form of Fourier inversion:
$f(x) = \mathrm{Re}\sum_{k \in \mathbb{Z}^d} \hat{f}_k e^{i k \cdot x}$. -/
theorem torusFourier_inversion_re {d : ℕ} {f : C(Torus d, ℝ)}
    (hf : Summable fun k ↦ ‖torusFourierCoeff f k‖) (x : Torus d) :
    f x = (∑' k, torusFourierCoeff f k * torusFourier k x).re := by
  simpa using congrArg Complex.re (torusFourier_inversion hf x)

/-- The complex linear span of `torusFourier k` ($k \in \mathbb{Z}^d$) is dense in
`C(Torus d, ℂ)`. -/
theorem span_torusFourier_closure_eq_top (d : ℕ) :
    (Submodule.span ℂ (Set.range (torusFourier (d := d)))).topologicalClosure = ⊤ := by
  let pull : C(UnitAddTorus (Fin d), ℂ) →L[ℂ] C(Torus d, ℂ) :=
    LinearMap.mkContinuous
      { toFun φ := φ.comp ⟨torusToUnit d, (torusToUnit d).continuous⟩
        map_add' _ _ := by ext x; rfl
        map_smul' _ _ := by ext x; rfl }
      1 fun φ ↦ by
        rw [one_mul]
        exact (ContinuousMap.norm_le _ (norm_nonneg φ)).2 fun x ↦ φ.norm_coe_le_norm _
  have hsurj : Function.Surjective pull := fun ψ ↦
    ⟨ψ.comp ⟨(torusToUnit d).symm, (torusToUnit d).symm.continuous⟩, by
      ext x; change ψ ((torusToUnit d).symm (torusToUnit d x)) = ψ x
      rw [Homeomorph.symm_apply_apply]⟩
  have hrange : (pull : C(UnitAddTorus (Fin d), ℂ) → C(Torus d, ℂ)) ''
      Set.range (UnitAddTorus.mFourier (d := Fin d)) =
        Set.range (torusFourier (d := d)) := by
    ext ψ; simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by rw [← hk]; ext x; exact torusFourier_eq_mFourier_comp k x⟩,
      fun ⟨k, hk⟩ ↦ ⟨k, by rw [← hk]; ext x; exact (torusFourier_eq_mFourier_comp k x).symm⟩⟩
  have hcl := hsurj.denseRange.topologicalClosure_map_submodule
    UnitAddTorus.span_mFourier_closure_eq_top
  rwa [Submodule.map_span, ContinuousLinearMap.coe_coe, hrange] at hcl

/-- Uniqueness of Fourier coefficients on `C(Torus d, ℝ)`. -/
theorem eq_of_torusFourierCoeff_eq {d : ℕ} {f g : C(Torus d, ℝ)}
    (h : torusFourierCoeff f = torusFourierCoeff g) : f = g := by
  set δ : C(Torus d, ℝ) := f - g
  have hδ_coeff : ∀ k : Fin d → ℤ, torusFourierCoeff δ k = 0 := fun k ↦ by
    change torusFourierCoeff (⇑f - ⇑g) k = 0
    rw [torusFourierCoeff_sub
      (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
      (g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)),
      congr_fun h k, sub_self]
  let L : C(Torus d, ℂ) →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun φ := ∫ x, φ x * (δ x : ℂ) ∂(torusHaar d)
        map_add' φ ψ := by
          have hint (ξ : C(Torus d, ℂ)) :
              Integrable (fun x ↦ ξ x * (δ x : ℂ)) (torusHaar d) :=
            (ξ.continuous.mul (Complex.continuous_ofReal.comp δ.continuous))
              |>.integrable_of_hasCompactSupport (.of_compactSpace _)
          simpa only [ContinuousMap.add_apply, add_mul] using integral_add (hint φ) (hint ψ)
        map_smul' c φ := by
          simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_assoc, RingHom.id_apply,
            integral_const_mul] }
      ‖δ‖ fun φ ↦ by
        refine (norm_integral_le_of_norm_le_const (C := ‖δ‖ * ‖φ‖)
          (Filter.Eventually.of_forall fun x ↦ ?_)).trans_eq (by simp [mul_comm])
        rw [norm_mul, Complex.norm_real, mul_comm]
        exact mul_le_mul (δ.norm_coe_le_norm x) (φ.norm_coe_le_norm x) (norm_nonneg _)
          (norm_nonneg _)
  have hker :
      Submodule.span ℂ (Set.range (torusFourier (d := d))) ≤ LinearMap.ker L.toLinearMap := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    have h0 := hδ_coeff (-k); rw [torusFourierCoeff_def, neg_neg] at h0; exact h0
  have htop : (LinearMap.ker L.toLinearMap : Set C(Torus d, ℂ)) = Set.univ := by
    have hcl := (isClosed_singleton.preimage L.continuous).closure_subset_iff.2 hker
    change (Submodule.span ℂ (Set.range (torusFourier (d := d)))).topologicalClosure ≤
      LinearMap.ker L.toLinearMap at hcl
    rw [span_torusFourier_closure_eq_top] at hcl
    exact Set.eq_univ_of_univ_subset hcl
  let δC : C(Torus d, ℂ) := ⟨fun x ↦ (δ x : ℂ), Complex.continuous_ofReal.comp δ.continuous⟩
  have hδC0 : L δC = 0 := by
    have : δC ∈ (LinearMap.ker L.toLinearMap : Set C(Torus d, ℂ)) := htop ▸ Set.mem_univ δC
    exact this
  have hint_sq : ∫ x, δ x ^ 2 ∂(torusHaar d) = 0 := by
    have hre := congrArg Complex.re hδC0
    change (∫ x, (δ x : ℂ) * (δ x : ℂ) ∂(torusHaar d)).re = 0 at hre
    have h1 : (fun x ↦ (δ x : ℂ) * (δ x : ℂ)) = fun x ↦ ((δ x ^ 2 : ℝ) : ℂ) := by
      ext x; push_cast; ring
    rwa [h1, integral_complex_ofReal, Complex.ofReal_re] at hre
  have hcont_sq : Continuous (fun x : Torus d ↦ δ x ^ 2) := δ.continuous.pow 2
  have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
    (hcont_sq.integrable_of_hasCompactSupport (.of_compactSpace _))).1 hint_sq
  have hfn0 : (fun x : Torus d ↦ δ x ^ 2) = 0 :=
    Measure.eq_of_ae_eq hae0 hcont_sq continuous_const
  ext x
  exact sub_eq_zero.1 (sq_eq_zero_iff.1 (congr_fun hfn0 x))

/-- Synthesis of a continuous real-valued function on `Torus d` from a summable Fourier sequence. -/
def synthesizeRealContinuous {d : ℕ} (c : (Fin d → ℤ) → ℂ)
    (hc : Summable fun k ↦ ‖c k‖) : C(Torus d, ℝ) where
  toFun x := (∑' k, c k * torusFourier k x).re
  continuous_toFun := Complex.continuous_re.comp <|
    continuous_tsum (fun k ↦ continuous_const.mul (torusFourier k).continuous) hc fun k x ↦ by
      rw [norm_mul, norm_torusFourier_apply, mul_one]

/-- Under Hermitian symmetry $c_{-k} = \overline{c_k}$, the trigonometric series is real. -/
theorem synthesizeRealContinuous_coe_eq_tsum {d : ℕ} {c : (Fin d → ℤ) → ℂ}
    (hc : Summable fun k ↦ ‖c k‖) (hconj : ∀ k, c (-k) = conj (c k)) (x : Torus d) :
    (synthesizeRealContinuous c hc x : ℂ) = ∑' k, c k * torusFourier k x := by
  have hS_conj : conj (∑' k, c k * torusFourier k x) = ∑' k, c k * torusFourier k x := by
    calc conj (∑' k, c k * torusFourier k x)
        = ∑' k, conj (c k * torusFourier k x) :=
          Complex.conjCLE.map_tsum (f := fun k ↦ c k * torusFourier k x)
      _ = ∑' k, c (-k) * torusFourier (-k) x := by
          congr 1 with k; rw [map_mul, ← hconj k, ← torusFourier_neg]
      _ = ∑' k, c k * torusFourier k x :=
          (Equiv.neg (Fin d → ℤ)).tsum_eq fun k ↦ c k * torusFourier k x
  have him : (∑' k, c k * torusFourier k x).im = 0 := Complex.conj_eq_iff_im.1 hS_conj
  change ((∑' k, c k * torusFourier k x).re : ℂ) = ∑' k, c k * torusFourier k x
  nth_rw 2 [← Complex.re_add_im (∑' k, c k * torusFourier k x)]
  rw [him]; simp

@[simp]
theorem torusFourierCoeff_synthesizeRealContinuous {d : ℕ} {c : (Fin d → ℤ) → ℂ}
    (hc : Summable fun k ↦ ‖c k‖) (hconj : ∀ k, c (-k) = conj (c k)) :
    torusFourierCoeff (synthesizeRealContinuous c hc) = c := by
  ext k
  rw [torusFourierCoeff_eq_torusFourierCoeffC,
    funext (synthesizeRealContinuous_coe_eq_tsum hc hconj), torusFourierCoeffC_tsum hc]

/-- Cauchy convolution summability for norm-summable sequences on $\mathbb{Z}^d$. -/
theorem summable_convolution_mul {d : ℕ} {a b : (Fin d → ℤ) → ℂ}
    (ha : Summable fun k ↦ ‖a k‖) (hb : Summable fun k ↦ ‖b k‖) (k : Fin d → ℤ) :
    Summable fun j ↦ a (k - j) * b j :=
  Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun j ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        (ha.le_tsum (k - j) fun _ _ ↦ norm_nonneg _) (norm_nonneg _))
    (hb.mul_left (∑' n, ‖a n‖))

private def convShiftEquiv (ι : Type*) [AddCommGroup ι] : (ι × ι) ≃ (ι × ι) where
  toFun p := (p.1 + p.2, p.2)
  invFun q := (q.1 - q.2, q.2)
  left_inv p := by ext <;> simp
  right_inv q := by ext <;> simp

private lemma summable_and_tsum_conv_abstract {ι : Type*} [AddCommGroup ι]
    {w : ι → ℝ} (hw_nonneg : ∀ k, 0 ≤ w k) (hw_submul : ∀ k j, w k ≤ w (k - j) * w j)
    {a b : ι → ℂ}
    (ha : Summable fun k ↦ w k * ‖a k‖) (hb : Summable fun k ↦ w k * ‖b k‖) :
    (Summable fun k ↦ w k * ‖∑' j, a (k - j) * b j‖) ∧
      (∑' k, w k * ‖∑' j, a (k - j) * b j‖) ≤
        (∑' k, w k * ‖a k‖) * (∑' k, w k * ‖b k‖) := by
  let u : ι → ℝ := fun k ↦ w k * ‖a k‖
  let v : ι → ℝ := fun k ↦ w k * ‖b k‖
  have hu0 : ∀ k, 0 ≤ u k := fun k ↦ mul_nonneg (hw_nonneg k) (norm_nonneg _)
  have hv0 : ∀ k, 0 ≤ v k := fun k ↦ mul_nonneg (hw_nonneg k) (norm_nonneg _)
  have hrot : Summable fun q : ι × ι ↦ u (q.1 - q.2) * v q.2 :=
    (convShiftEquiv ι).symm.summable_iff.2 (ha.mul_of_nonneg hb hu0 hv0)
  have hfiber (k : ι) : Summable fun j ↦ u (k - j) * v j :=
    hrot.comp_injective (Prod.mk_right_injective k)
  have hhas_outer := hrot.hasSum.prod_fiberwise fun k ↦ (hfiber k).hasSum
  have houter := hhas_outer.summable
  have hterm_le (k j : ι) : w k * ‖a (k - j) * b j‖ ≤ u (k - j) * v j := by
    rw [norm_mul]
    calc w k * (‖a (k - j)‖ * ‖b j‖)
        ≤ (w (k - j) * w j) * (‖a (k - j)‖ * ‖b j‖) :=
          mul_le_mul_of_nonneg_right (hw_submul k j) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = u (k - j) * v j := by dsimp only [u, v]; ring
  have hpoint (k : ι) : w k * ‖∑' j, a (k - j) * b j‖ ≤ ∑' j, u (k - j) * v j := by
    rcases (hw_nonneg k).eq_or_lt with hwk0 | hwk_pos
    · rw [← hwk0, zero_mul]; exact tsum_nonneg fun _ ↦ mul_nonneg (hu0 _) (hv0 _)
    · have hnorm_w := Summable.of_nonneg_of_le
        (fun _ ↦ mul_nonneg hwk_pos.le (norm_nonneg _)) (hterm_le k) (hfiber k)
      have hnorm : Summable fun j ↦ ‖a (k - j) * b j‖ :=
        (hnorm_w.mul_left (w k)⁻¹).congr fun j ↦ by
          rw [← mul_assoc, inv_mul_cancel₀ hwk_pos.ne', one_mul]
      calc w k * ‖∑' j, a (k - j) * b j‖
          ≤ w k * ∑' j, ‖a (k - j) * b j‖ :=
            mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hnorm) hwk_pos.le
        _ = ∑' j, w k * ‖a (k - j) * b j‖ := (hnorm.tsum_mul_left (w k)).symm
        _ ≤ ∑' j, u (k - j) * v j := hnorm_w.tsum_le_tsum (hterm_le k) (hfiber k)
  have hconv_sum :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hw_nonneg k) (norm_nonneg _)) hpoint houter
  refine ⟨hconv_sum, ?_⟩
  calc (∑' k, w k * ‖∑' j, a (k - j) * b j‖)
      ≤ ∑' k, ∑' j, u (k - j) * v j := hconv_sum.tsum_le_tsum hpoint houter
    _ = ∑' q : ι × ι, u (q.1 - q.2) * v q.2 := hhas_outer.tsum_eq
    _ = ∑' p : ι × ι, u p.1 * v p.2 :=
        (convShiftEquiv ι).symm.tsum_eq (fun p ↦ u p.1 * v p.2)
    _ = (∑' k, u k) * (∑' k, v k) :=
        (tsum_mul_tsum_of_summable_norm
          (ha.congr fun k ↦ (Real.norm_of_nonneg (hu0 k)).symm)
          (hb.congr fun k ↦ (Real.norm_of_nonneg (hv0 k)).symm)).symm

/-- Submultiplicative weighted convolution inequality on $\mathbb{Z}^d$. -/
theorem summable_and_tsum_convolution_le_of_submultiplicative {d : ℕ}
    {w : (Fin d → ℤ) → ℝ} (hw_nonneg : ∀ k, 0 ≤ w k)
    (hw_submul : ∀ k j, w k ≤ w (k - j) * w j)
    {a b : (Fin d → ℤ) → ℂ}
    (ha : Summable fun k ↦ w k * ‖a k‖) (hb : Summable fun k ↦ w k * ‖b k‖) :
    (Summable fun k ↦ w k * ‖∑' j, a (k - j) * b j‖) ∧
      (∑' k, w k * ‖∑' j, a (k - j) * b j‖) ≤
        (∑' k, w k * ‖a k‖) * (∑' k, w k * ‖b k‖) :=
  summable_and_tsum_conv_abstract hw_nonneg hw_submul ha hb

private lemma tsum_mul_tsum_mode_abstract {ι : Type*} [AddCommGroup ι]
    {a b : ι → ℂ} {φ : ι → ℂ}
    (ha : Summable fun k ↦ ‖a k‖) (hb : Summable fun k ↦ ‖b k‖)
    (hφ_norm : ∀ k, ‖φ k‖ = 1) (hφ_add : ∀ k j, φ (k + j) = φ k * φ j)
    (hconv : ∀ n, Summable fun j ↦ a (n - j) * b j) :
    (∑' n, a n * φ n) * (∑' j, b j * φ j) =
      ∑' n, (∑' j, a (n - j) * b j) * φ n := by
  have hfx : Summable fun n ↦ ‖a n * φ n‖ := by simpa [norm_mul, hφ_norm] using ha
  have hgx : Summable fun j ↦ ‖b j * φ j‖ := by simpa [norm_mul, hφ_norm] using hb
  rw [tsum_mul_tsum_of_summable_norm hfx hgx]
  have hrot : Summable fun q : ι × ι ↦ (a (q.1 - q.2) * φ (q.1 - q.2)) * (b q.2 * φ q.2) :=
    (convShiftEquiv ι).symm.summable_iff.2 (summable_mul_of_summable_norm hfx hgx)
  rw [← (convShiftEquiv ι).symm.tsum_eq (fun p ↦ (a p.1 * φ p.1) * (b p.2 * φ p.2))]
  have hident (q : ι × ι) :
      (a (q.1 - q.2) * φ (q.1 - q.2)) * (b q.2 * φ q.2) = (a (q.1 - q.2) * b q.2) * φ q.1 := by
    calc (a (q.1 - q.2) * φ (q.1 - q.2)) * (b q.2 * φ q.2)
        = (a (q.1 - q.2) * b q.2) * (φ (q.1 - q.2) * φ q.2) := by ring
      _ = (a (q.1 - q.2) * b q.2) * φ q.1 := by rw [← hφ_add, sub_add_cancel]
  calc (∑' q : ι × ι, (a (q.1 - q.2) * φ (q.1 - q.2)) * (b q.2 * φ q.2))
      = ∑' q : ι × ι, (a (q.1 - q.2) * b q.2) * φ q.1 := tsum_congr hident
    _ = ∑' n, ∑' j, (a (n - j) * b j) * φ n :=
        (hrot.congr hident).tsum_prod' fun n ↦ (hconv n).mul_right (φ n)
    _ = ∑' n, (∑' j, a (n - j) * b j) * φ n := by
        congr 1 with n; exact (hconv n).tsum_mul_right (φ n)

/-- Product-convolution formula
$\widehat{(fg)}_k = \sum_{j \in \mathbb{Z}^d} \hat{f}_{k-j} \hat{g}_j$ for continuous functions
$f, g \in C(\mathbb{T}^d, \mathbb{R})$ with summable Fourier coefficients. -/
theorem torusFourierCoeff_mul {d : ℕ} {f g : C(Torus d, ℝ)}
    (hf : Summable fun k ↦ ‖torusFourierCoeff f k‖)
    (hg : Summable fun k ↦ ‖torusFourierCoeff g k‖) (k : Fin d → ℤ) :
    torusFourierCoeff (f * g) k =
      ∑' j : Fin d → ℤ, torusFourierCoeff f (k - j) * torusFourierCoeff g j := by
  set a := torusFourierCoeff f
  set b := torusFourierCoeff g
  have hconv_unw := summable_and_tsum_convolution_le_of_submultiplicative
    (w := fun _ : Fin d → ℤ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one) (fun _ _ ↦ by norm_num)
    (by simpa using hf : Summable fun n ↦ (1 : ℝ) * ‖a n‖)
    (by simpa using hg : Summable fun n ↦ (1 : ℝ) * ‖b n‖)
  have hc_sum : Summable fun n ↦ ‖∑' j, a (n - j) * b j‖ := by simpa using hconv_unw.1
  have hfn : (fun x : Torus d ↦ ((f * g) x : ℂ)) =
      fun x : Torus d ↦ ∑' n, (∑' j, a (n - j) * b j) * torusFourier n x := by
    ext x
    rw [ContinuousMap.mul_apply, Complex.ofReal_mul, torusFourier_inversion hf x,
      torusFourier_inversion hg x]
    exact tsum_mul_tsum_mode_abstract hf hg (fun n ↦ norm_torusFourier_apply n x)
      (fun n j ↦ torusFourier_add n j x) (summable_convolution_mul hf hg)
  rw [torusFourierCoeff_eq_torusFourierCoeffC, hfn, torusFourierCoeffC_tsum hc_sum]

/-! ### 2. Weighted Wiener Algebras $B_\beta$ -/

/-- The exponentially weighted Wiener space $B_\beta(\mathbb{T}^d)$, consisting of continuous
real-valued functions $f \in C(\mathbb{T}^d, \mathbb{R})$ such that
$\sum_{k \in \mathbb{Z}^d} e^{\beta |k|} |\hat{f}_k| < \infty$. -/
structure WienerSpace (d : ℕ) (β : ℝ) where
  /-- The underlying continuous real-valued function on `Torus d`. -/
  toContinuousMap : C(Torus d, ℝ)
  /-- Summability of the $\beta$-exponentially weighted Fourier coefficients. -/
  summable_fourierCoeff :
    Summable fun k : Fin d → ℤ ↦ Real.exp (β * freqNorm k) * ‖torusFourierCoeff toContinuousMap k‖

namespace WienerSpace

variable {d : ℕ} {β : ℝ}

instance instFunLike : FunLike (WienerSpace d β) (Torus d) ℝ where
  coe f := f.toContinuousMap
  coe_injective f g h := by
    cases f; cases g; congr 1; exact DFunLike.coe_injective h

@[ext]
theorem ext {f g : WienerSpace d β} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

@[simp]
theorem coe_toContinuousMap (f : WienerSpace d β) : (f.toContinuousMap : Torus d → ℝ) = f := by
  rfl

@[simp]
theorem mk_apply (u : C(Torus d, ℝ))
    (hu : Summable fun k : Fin d → ℤ ↦ Real.exp (β * freqNorm k) * ‖torusFourierCoeff u k‖)
    (x : Torus d) : (⟨u, hu⟩ : WienerSpace d β) x = u x := by rfl

/-- Every element of $B_\beta$ is continuous on `Torus d`. -/
theorem continuous (f : WienerSpace d β) : Continuous f := f.toContinuousMap.continuous

/-- Every element of $B_\beta$ is integrable with respect to `torusHaar d`. -/
theorem integrable (f : WienerSpace d β) : Integrable f (torusHaar d) :=
  f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- Summability of `exp(β |k|) ‖torusFourierCoeff f k‖` written on `⇑f`. -/
theorem summable_exp_mul_fourierCoeff (f : WienerSpace d β) :
    Summable fun k : Fin d → ℤ ↦ Real.exp (β * freqNorm k) * ‖torusFourierCoeff f k‖ :=
  f.summable_fourierCoeff

/-- For $\beta \ge 0$, every $f \in B_\beta$ has unweighted summable Fourier coefficients. -/
theorem summable_norm_fourierCoeff (f : WienerSpace d β) (hβ : 0 ≤ β) :
    Summable fun k : Fin d → ℤ ↦ ‖torusFourierCoeff f k‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    f.summable_exp_mul_fourierCoeff
  simpa using mul_le_mul_of_nonneg_right
    (Real.one_le_exp (mul_nonneg hβ (freqNorm_nonneg k))) (norm_nonneg _)

/-- Two elements of $B_\beta$ with equal Fourier coefficients coincide. -/
theorem ext_fourierCoeff {f g : WienerSpace d β}
    (h : torusFourierCoeff f = torusFourierCoeff g) : f = g := by
  have hC : f.toContinuousMap = g.toContinuousMap := eq_of_torusFourierCoeff_eq h
  ext x; exact DFunLike.congr_fun hC x

instance instZero : Zero (WienerSpace d β) where
  zero := ⟨0, by simp [torusFourierCoeff_zero_fn]⟩

@[simp] theorem zero_apply (x : Torus d) : (0 : WienerSpace d β) x = 0 := by rfl
@[simp] theorem coe_zero : ((0 : WienerSpace d β) : Torus d → ℝ) = 0 := by rfl
@[simp] theorem toContinuousMap_zero : (0 : WienerSpace d β).toContinuousMap = 0 := by rfl

instance instAdd : Add (WienerSpace d β) where
  add f g :=
    ⟨f.toContinuousMap + g.toContinuousMap, by
      refine Summable.of_nonneg_of_le
        (fun _ ↦ mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)) (fun k ↦ ?_)
        (f.summable_exp_mul_fourierCoeff.add g.summable_exp_mul_fourierCoeff)
      change Real.exp (β * freqNorm k) * ‖torusFourierCoeff (⇑f + ⇑g) k‖ ≤ _
      rw [torusFourierCoeff_add f.integrable g.integrable k, ← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_nonneg _)⟩

@[simp] theorem add_apply (f g : WienerSpace d β) (x : Torus d) : (f + g) x = f x + g x := by rfl
@[simp] theorem coe_add (f g : WienerSpace d β) : (⇑(f + g) : Torus d → ℝ) = ⇑f + ⇑g := by rfl

instance instNeg : Neg (WienerSpace d β) where
  neg f :=
    ⟨-f.toContinuousMap, f.summable_exp_mul_fourierCoeff.congr fun k ↦ by
      change Real.exp (β * freqNorm k) * ‖torusFourierCoeff (⇑f) k‖ =
        Real.exp (β * freqNorm k) * ‖torusFourierCoeff (-⇑f) k‖
      rw [torusFourierCoeff_neg, norm_neg]⟩

@[simp] theorem neg_apply (f : WienerSpace d β) (x : Torus d) : (-f) x = -f x := by rfl
@[simp] theorem coe_neg (f : WienerSpace d β) : (⇑(-f) : Torus d → ℝ) = -⇑f := by rfl

instance instSub : Sub (WienerSpace d β) where
  sub f g := f + -g

@[simp] theorem sub_apply (f g : WienerSpace d β) (x : Torus d) : (f - g) x = f x - g x :=
  (sub_eq_add_neg (f x) (g x)).symm
@[simp] theorem coe_sub (f g : WienerSpace d β) : (⇑(f - g) : Torus d → ℝ) = ⇑f - ⇑g := by
  ext x; exact sub_apply f g x

instance instSMulReal : SMul ℝ (WienerSpace d β) where
  smul c f :=
    ⟨c • f.toContinuousMap, (f.summable_exp_mul_fourierCoeff.mul_left |c|).congr fun k ↦ by
      change |c| * (Real.exp (β * freqNorm k) * ‖torusFourierCoeff (⇑f) k‖) =
        Real.exp (β * freqNorm k) * ‖torusFourierCoeff (c • ⇑f) k‖
      rw [torusFourierCoeff_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs]; ring⟩

@[simp] theorem smul_apply (c : ℝ) (f : WienerSpace d β) (x : Torus d) : (c • f) x = c * f x := by
  rfl
@[simp] theorem coe_smul (c : ℝ) (f : WienerSpace d β) : (⇑(c • f) : Torus d → ℝ) = c • ⇑f := by
  rfl

instance instSMulNat : SMul ℕ (WienerSpace d β) where
  smul n f := (n : ℝ) • f

instance instSMulInt : SMul ℤ (WienerSpace d β) where
  smul n f := (n : ℝ) • f

instance instAddCommGroup : AddCommGroup (WienerSpace d β) :=
  DFunLike.coe_injective.addCommGroup _ coe_zero coe_add coe_neg coe_sub
    (fun f n ↦ by ext x; change (n : ℝ) * f x = n • f x; rw [nsmul_eq_mul])
    (fun f n ↦ by ext x; change (n : ℝ) * f x = n • f x; rw [zsmul_eq_mul])

instance instModule : Module ℝ (WienerSpace d β) :=
  Function.Injective.module ℝ
    { toFun := fun f : WienerSpace d β ↦ (f : Torus d → ℝ)
      map_zero' := coe_zero
      map_add' := coe_add }
    DFunLike.coe_injective coe_smul

/-- The weighted Wiener norm
$\|f\|_{B_\beta} = \sum_{k \in \mathbb{Z}^d} e^{\beta |k|} |\hat{f}_k|$. -/
instance instNorm : Norm (WienerSpace d β) where
  norm f := ∑' k : Fin d → ℤ, Real.exp (β * freqNorm k) * ‖torusFourierCoeff f k‖

theorem norm_def (f : WienerSpace d β) :
    ‖f‖ = ∑' k : Fin d → ℤ, Real.exp (β * freqNorm k) * ‖torusFourierCoeff f k‖ := by rfl

/-- Each weighted Fourier coefficient is bounded by $\|f\|_{B_\beta}$. -/
theorem exp_mul_norm_fourierCoeff_le_norm (f : WienerSpace d β) (k : Fin d → ℤ) :
    Real.exp (β * freqNorm k) * ‖torusFourierCoeff f k‖ ≤ ‖f‖ :=
  f.summable_exp_mul_fourierCoeff.le_tsum k fun _ _ ↦
    mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)

/-- Core normed-space axioms for $B_\beta$. -/
theorem normedSpaceCore : NormedSpace.Core ℝ (WienerSpace d β) where
  norm_nonneg _ := tsum_nonneg fun _ ↦ mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  norm_smul c f := by
    rw [norm_def, norm_def, Real.norm_eq_abs, ← f.summable_exp_mul_fourierCoeff.tsum_mul_left |c|]
    congr 1 with k
    rw [coe_smul, torusFourierCoeff_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs]; ring
  norm_triangle f g := by
    rw [norm_def, norm_def, norm_def,
      ← f.summable_exp_mul_fourierCoeff.tsum_add g.summable_exp_mul_fourierCoeff]
    refine (f + g).summable_exp_mul_fourierCoeff.tsum_le_tsum (fun k ↦ ?_)
      (f.summable_exp_mul_fourierCoeff.add g.summable_exp_mul_fourierCoeff)
    rw [coe_add, torusFourierCoeff_add f.integrable g.integrable k, ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_nonneg _)
  norm_eq_zero_iff f := by
    refine ⟨fun h0 ↦ ?_, fun hf ↦ by subst hf; simp [norm_def]⟩
    apply ext_fourierCoeff
    ext k
    have hle := exp_mul_norm_fourierCoeff_le_norm f k
    rw [h0] at hle
    have heq : Real.exp (β * freqNorm k) * ‖torusFourierCoeff f k‖ = 0 :=
      le_antisymm hle (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
    have hnorm0 : ‖torusFourierCoeff f k‖ = 0 :=
      (mul_eq_zero.1 heq).resolve_left (Real.exp_ne_zero _)
    rw [coe_zero, torusFourierCoeff_zero_fn]
    exact norm_eq_zero.1 hnorm0

instance instNormedAddCommGroup : NormedAddCommGroup (WienerSpace d β) := .ofCore normedSpaceCore
instance instNormedSpace : NormedSpace ℝ (WienerSpace d β) := .ofCore normedSpaceCore

/-- For $\beta \ge 0$, every Fourier coefficient satisfies $|\hat{f}_k| \le \|f\|_{B_\beta}$. -/
theorem norm_fourierCoeff_le_norm (f : WienerSpace d β) (hβ : 0 ≤ β) (k : Fin d → ℤ) :
    ‖torusFourierCoeff f k‖ ≤ ‖f‖ := by
  have h1 : ‖torusFourierCoeff f k‖ ≤ Real.exp (β * freqNorm k) * ‖torusFourierCoeff f k‖ := by
    simpa using mul_le_mul_of_nonneg_right
      (Real.one_le_exp (mul_nonneg hβ (freqNorm_nonneg k))) (norm_nonneg _)
  exact h1.trans (exp_mul_norm_fourierCoeff_le_norm f k)

/-- For $\beta \ge 0$, the uniform norm on $\mathbb{T}^d$ is bounded by $\|f\|_{B_\beta}$. -/
theorem abs_apply_le_norm (f : WienerSpace d β) (hβ : 0 ≤ β) (x : Torus d) :
    |f x| ≤ ‖f‖ := by
  have hsum := f.summable_norm_fourierCoeff hβ
  have hinv := torusFourier_inversion (f := f.toContinuousMap) hsum x
  change (f x : ℂ) = ∑' k, torusFourierCoeff f k * torusFourier k x at hinv
  have hfx : |f x| = ‖(f x : ℂ)‖ := (Complex.norm_real (f x)).symm
  rw [hfx, hinv]
  have hterm : Summable fun k ↦ ‖torusFourierCoeff f k * torusFourier k x‖ := by
    simpa [norm_mul, norm_torusFourier_apply] using hsum
  calc ‖∑' k, torusFourierCoeff f k * torusFourier k x‖
      ≤ ∑' k, ‖torusFourierCoeff f k * torusFourier k x‖ := norm_tsum_le_tsum_norm hterm
    _ = ∑' k, ‖torusFourierCoeff f k‖ := by simp
    _ ≤ ‖f‖ := hsum.tsum_le_tsum (fun k ↦ by
        simpa using mul_le_mul_of_nonneg_right
          (Real.one_le_exp (mul_nonneg hβ (freqNorm_nonneg k))) (norm_nonneg _))
        f.summable_exp_mul_fourierCoeff

/-- Uniform continuous-map norm bound $\|f\|_{C(\mathbb{T}^d)} \le \|f\|_{B_\beta}$
for $\beta \ge 0$. -/
theorem norm_toContinuousMap_le (f : WienerSpace d β) (hβ : 0 ≤ β) :
    ‖f.toContinuousMap‖ ≤ ‖f‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg f)).2 (abs_apply_le_norm f hβ)

instance instOne : One (WienerSpace d β) where
  one :=
    ⟨1, summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
      have hk0 : k ≠ 0 := fun h ↦ hk (Finset.mem_singleton.2 h)
      have h1 : (fun x : Torus d ↦ ((1 : C(Torus d, ℝ)) x : ℂ)) = torusFourier 0 := by ext x; simp
      rw [torusFourierCoeff_eq_torusFourierCoeffC, h1, torusFourierCoeffC_torusFourier,
        Pi.single_eq_of_ne hk0, norm_zero, mul_zero]⟩

@[simp] theorem one_apply (x : Torus d) : (1 : WienerSpace d β) x = 1 := by rfl
@[simp] theorem coe_one : ((1 : WienerSpace d β) : Torus d → ℝ) = 1 := by rfl

theorem torusFourierCoeff_one (k : Fin d → ℤ) :
    torusFourierCoeff ((1 : WienerSpace d β) : Torus d → ℝ) k =
      (Pi.single 0 1 : (Fin d → ℤ) → ℂ) k := by
  have h1 : (fun x : Torus d ↦ ((1 : WienerSpace d β) x : ℂ)) = torusFourier 0 := by ext x; simp
  rw [torusFourierCoeff_eq_torusFourierCoeffC, h1, torusFourierCoeffC_torusFourier]

theorem norm_one_eq : ‖(1 : WienerSpace d β)‖ = 1 := by
  rw [norm_def, tsum_eq_single (0 : Fin d → ℤ)]
  · rw [torusFourierCoeff_one (β := β), Pi.single_eq_same, freqNorm_zero, mul_zero,
      Real.exp_zero, norm_one, one_mul]
  · intro k hk
    rw [torusFourierCoeff_one (β := β), Pi.single_eq_of_ne hk, norm_zero, mul_zero]

instance instNormOneClass : NormOneClass (WienerSpace d β) where
  norm_one := norm_one_eq

/-- Closed Hermitian-symmetric subspace
$\{c \in \ell^1(\mathbb{Z}^d, \mathbb{C}) : c_{-k} = \overline{c_k}\}$. -/
def hermitianL1Subspace (d : ℕ) : Submodule ℝ (lp (fun _ : Fin d → ℤ ↦ ℂ) 1) where
  carrier := {c | ∀ k : Fin d → ℤ, c (-k) = conj (c k)}
  zero_mem' k := by simp
  add_mem' {a b} ha hb k := by simp [ha k, hb k]
  smul_mem' r a ha k := by
    change (r : ℂ) * a (-k) = conj ((r : ℂ) * a k)
    rw [ha k, map_mul, conj_ofReal]

private lemma isClosed_hermitianL1Subspace (d : ℕ) :
    IsClosed (hermitianL1Subspace d : Set (lp (fun _ : Fin d → ℤ ↦ ℂ) 1)) := by
  have heq : (hermitianL1Subspace d : Set (lp (fun _ : Fin d → ℤ ↦ ℂ) 1)) =
      ⋂ k : Fin d → ℤ, {c : lp (fun _ : Fin d → ℤ ↦ ℂ) 1 | c (-k) = conj (c k)} := by
    ext c
    simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_ofPred_eq]
    rfl
  rw [heq]
  exact isClosed_iInter fun k ↦ isClosed_eq
    (lp.evalCLM ℝ (fun _ : Fin d → ℤ ↦ ℂ) 1 (-k)).continuous
    (Complex.continuous_conj.comp (lp.evalCLM ℝ (fun _ : Fin d → ℤ ↦ ℂ) 1 k).continuous)

/-- Linear isometry equivalence between `WienerSpace d β` ($\beta \ge 0$) and
`hermitianL1Subspace d` via $f \mapsto (e^{\beta |k|} \hat{f}_k)_{k \in \mathbb{Z}^d}$. -/
def toWeightedLpEquiv (hβ : 0 ≤ β) : WienerSpace d β ≃ₗᵢ[ℝ] hermitianL1Subspace d where
  toFun f :=
    ⟨⟨fun k ↦ (Real.exp (β * freqNorm k) : ℂ) * torusFourierCoeff f k, by
        change Memℓp (fun k ↦ (Real.exp (β * freqNorm k) : ℂ) * torusFourierCoeff f k) 1
        rw [memℓp_gen_iff (by norm_num)]
        refine f.summable_exp_mul_fourierCoeff.congr fun k ↦ ?_
        rw [ENNReal.toReal_one, Real.rpow_one, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_nonneg _)]⟩,
      fun k ↦ by
        change (Real.exp (β * freqNorm (-k)) : ℂ) * torusFourierCoeff f (-k) =
          conj ((Real.exp (β * freqNorm k) : ℂ) * torusFourierCoeff f k)
        rw [freqNorm_neg, torusFourierCoeff_neg_freq, map_mul, conj_ofReal]⟩
  invFun c :=
    let raw : (Fin d → ℤ) → ℂ := fun k ↦ (Real.exp (-β * freqNorm k) : ℂ) * c.1 k
    have hc_sum : Summable fun k ↦ ‖c.1 k‖ := by
      simpa using (lp.memℓp c.1).summable (by norm_num)
    have hraw_sum : Summable fun k ↦ ‖raw k‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
        simp only [raw, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
        simpa using mul_le_mul_of_nonneg_right
          (Real.exp_le_one_iff.2 (by nlinarith [freqNorm_nonneg k])) (norm_nonneg _)) hc_sum
    have hraw_conj : ∀ k, raw (-k) = conj (raw k) := fun k ↦ by
      simp only [raw, freqNorm_neg, c.2 k, map_mul, conj_ofReal]
    ⟨synthesizeRealContinuous raw hraw_sum, by
      rw [torusFourierCoeff_synthesizeRealContinuous hraw_sum hraw_conj]
      refine hc_sum.congr fun k ↦ ?_
      simp only [raw, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
        ← mul_assoc, ← Real.exp_add]
      have : β * freqNorm k + -β * freqNorm k = 0 := by ring
      rw [this, Real.exp_zero, one_mul]⟩
  map_add' f g := by
    ext k
    change (Real.exp (β * freqNorm k) : ℂ) * torusFourierCoeff (⇑(f + g)) k = _
    rw [coe_add, torusFourierCoeff_add f.integrable g.integrable k, mul_add]; rfl
  map_smul' r f := by
    ext k
    change (Real.exp (β * freqNorm k) : ℂ) * torusFourierCoeff (⇑(r • f)) k =
      (r : ℂ) * ((Real.exp (β * freqNorm k) : ℂ) * torusFourierCoeff f k)
    rw [coe_smul, torusFourierCoeff_smul]; ring
  left_inv f := by
    apply ext_fourierCoeff; ext k; dsimp only
    let raw : (Fin d → ℤ) → ℂ := fun n ↦
      (Real.exp (-β * freqNorm n) : ℂ) *
        ((Real.exp (β * freqNorm n) : ℂ) * torusFourierCoeff f n)
    have hraw_eq : raw = torusFourierCoeff f := funext fun n ↦ by
      simp only [raw, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
      have : -β * freqNorm n + β * freqNorm n = 0 := by ring
      rw [this, Real.exp_zero, Complex.ofReal_one, one_mul]
    have hraw_sum : Summable fun n ↦ ‖raw n‖ := by
      rw [hraw_eq]; exact f.summable_norm_fourierCoeff hβ
    have hraw_conj : ∀ n, raw (-n) = conj (raw n) := fun n ↦ by
      rw [hraw_eq, torusFourierCoeff_neg_freq]
    change torusFourierCoeff (synthesizeRealContinuous raw hraw_sum) k = torusFourierCoeff f k
    rw [torusFourierCoeff_synthesizeRealContinuous hraw_sum hraw_conj]
    exact congr_fun hraw_eq k
  right_inv c := by
    ext k; dsimp only
    let raw : (Fin d → ℤ) → ℂ := fun n ↦ (Real.exp (-β * freqNorm n) : ℂ) * c.1 n
    have hc_sum : Summable fun n ↦ ‖c.1 n‖ := by
      simpa using (lp.memℓp c.1).summable (by norm_num)
    have hraw_sum : Summable fun n ↦ ‖raw n‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ by
        simp only [raw, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
        simpa using mul_le_mul_of_nonneg_right
          (Real.exp_le_one_iff.2 (by nlinarith [freqNorm_nonneg n])) (norm_nonneg _)) hc_sum
    have hraw_conj : ∀ n, raw (-n) = conj (raw n) := fun n ↦ by
      simp only [raw, freqNorm_neg, c.2 n, map_mul, conj_ofReal]
    change (Real.exp (β * freqNorm k) : ℂ) *
      torusFourierCoeff (synthesizeRealContinuous raw hraw_sum) k = c.1 k
    rw [torusFourierCoeff_synthesizeRealContinuous hraw_sum hraw_conj]
    simp only [raw, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    have : β * freqNorm k + -β * freqNorm k = 0 := by ring
    rw [this, Real.exp_zero, Complex.ofReal_one, one_mul]
  norm_map' f := by
    change ‖(⟨fun k ↦ (Real.exp (β * freqNorm k) : ℂ) * torusFourierCoeff f k, _⟩ :
      lp (fun _ : Fin d → ℤ ↦ ℂ) 1)‖ = ‖f‖
    rw [lp.norm_eq_tsum_rpow (by norm_num), norm_def]
    simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]

/-- Complete Banach space structure on `WienerSpace d β` for $\beta \ge 0$. -/
theorem completeSpace_of_nonneg (hβ : 0 ≤ β) : CompleteSpace (WienerSpace d β) := by
  have : CompleteSpace (hermitianL1Subspace d) :=
    (isClosed_hermitianL1Subspace d).completeSpace_coe
  exact ((toWeightedLpEquiv (d := d) hβ).isometry.isUniformInducing.completeSpace_congr
    (toWeightedLpEquiv (d := d) hβ).surjective).2 inferInstance

instance instCompleteSpaceZero : CompleteSpace (WienerSpace d 0) :=
  completeSpace_of_nonneg le_rfl

instance instCompleteSpaceOfFact [hβ : Fact (0 ≤ β)] : CompleteSpace (WienerSpace d β) :=
  completeSpace_of_nonneg hβ.out

/-- Pointwise multiplication in $B_\beta$ for $\beta \ge 0$. -/
def mulOfNonneg (hβ : 0 ≤ β) (f g : WienerSpace d β) : WienerSpace d β where
  toContinuousMap := f.toContinuousMap * g.toContinuousMap
  summable_fourierCoeff := by
    have hsub : ∀ k j : Fin d → ℤ,
        Real.exp (β * freqNorm k) ≤
          Real.exp (β * freqNorm (k - j)) * Real.exp (β * freqNorm j) := fun k j ↦ by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith [freqNorm_le_sub_add k j])
    have hconv := summable_and_tsum_convolution_le_of_submultiplicative
      (w := fun k : Fin d → ℤ ↦ Real.exp (β * freqNorm k))
      (fun _ ↦ Real.exp_nonneg _) hsub f.summable_exp_mul_fourierCoeff
      g.summable_exp_mul_fourierCoeff
    refine hconv.1.congr fun k ↦ ?_
    rw [torusFourierCoeff_mul (f.summable_norm_fourierCoeff hβ)
      (g.summable_norm_fourierCoeff hβ) k]
    rfl

@[simp]
theorem mulOfNonneg_apply (hβ : 0 ≤ β) (f g : WienerSpace d β) (x : Torus d) :
    mulOfNonneg hβ f g x = f x * g x := by rfl

/-- Submultiplicativity $\|fg\|_{B_\beta} \le \|f\|_{B_\beta} \|g\|_{B_\beta}$ for $\beta \ge 0$. -/
theorem norm_mulOfNonneg_le (hβ : 0 ≤ β) (f g : WienerSpace d β) :
    ‖mulOfNonneg hβ f g‖ ≤ ‖f‖ * ‖g‖ := by
  have hsub : ∀ k j : Fin d → ℤ,
      Real.exp (β * freqNorm k) ≤
        Real.exp (β * freqNorm (k - j)) * Real.exp (β * freqNorm j) := fun k j ↦ by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith [freqNorm_le_sub_add k j])
  have hconv := summable_and_tsum_convolution_le_of_submultiplicative
    (w := fun k : Fin d → ℤ ↦ Real.exp (β * freqNorm k))
    (fun _ ↦ Real.exp_nonneg _) hsub f.summable_exp_mul_fourierCoeff
    g.summable_exp_mul_fourierCoeff
  rw [norm_def, norm_def, norm_def]
  refine le_trans (le_of_eq ?_) hconv.2
  congr 1 with k
  change Real.exp (β * freqNorm k) *
    ‖torusFourierCoeff (f.toContinuousMap * g.toContinuousMap) k‖ = _
  rw [torusFourierCoeff_mul (f.summable_norm_fourierCoeff hβ)
    (g.summable_norm_fourierCoeff hβ) k]
  rfl

instance instMulOfFact [hβ : Fact (0 ≤ β)] : Mul (WienerSpace d β) where
  mul := mulOfNonneg hβ.out

@[simp]
theorem mul_apply [Fact (0 ≤ β)] (f g : WienerSpace d β) (x : Torus d) :
    (f * g) x = f x * g x := by rfl

instance instCommRingOfFact [Fact (0 ≤ β)] : CommRing (WienerSpace d β) where
  mul_assoc a b c := by ext x; exact mul_assoc (a x) (b x) (c x)
  one_mul a := by ext x; exact one_mul (a x)
  mul_one a := by ext x; exact mul_one (a x)
  left_distrib a b c := by ext x; exact mul_add (a x) (b x) (c x)
  right_distrib a b c := by ext x; exact add_mul (a x) (b x) (c x)
  mul_comm a b := by ext x; exact mul_comm (a x) (b x)
  zero_mul a := by ext x; exact zero_mul (a x)
  mul_zero a := by ext x; exact mul_zero (a x)

instance instNormedCommRingOfFact [hβ : Fact (0 ≤ β)] : NormedCommRing (WienerSpace d β) where
  dist_eq _ _ := dist_eq_norm_neg_add _ _
  norm_mul_le := norm_mulOfNonneg_le hβ.out

instance instAlgebraOfFact [Fact (0 ≤ β)] : Algebra ℝ (WienerSpace d β) :=
  Algebra.ofModule
    (fun r f g ↦ by ext x; exact mul_assoc r (f x) (g x))
    (fun r f g ↦ by ext x; exact mul_left_comm (f x) r (g x))

instance instNormedAlgebraOfFact [Fact (0 ≤ β)] : NormedAlgebra ℝ (WienerSpace d β) where
  norm_smul_le r f := (normedSpaceCore.norm_smul r f).le

/-- Continuous inclusion $B_{\beta'} \to B_\beta$ for $\beta \le \beta'$. -/
def castLE {β β' : ℝ} (h : β ≤ β') (f : WienerSpace d β') : WienerSpace d β where
  toContinuousMap := f.toContinuousMap
  summable_fourierCoeff := Summable.of_nonneg_of_le
    (fun _ ↦ mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
    (fun k ↦ mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h (freqNorm_nonneg k))) (norm_nonneg _))
    f.summable_exp_mul_fourierCoeff

@[simp]
theorem castLE_apply {β β' : ℝ} (h : β ≤ β') (f : WienerSpace d β') (x : Torus d) :
    castLE h f x = f x := by rfl

theorem norm_castLE_le {β β' : ℝ} (h : β ≤ β') (f : WienerSpace d β') :
    ‖castLE h f‖ ≤ ‖f‖ :=
  (castLE h f).summable_exp_mul_fourierCoeff.tsum_le_tsum (fun k ↦
    mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h (freqNorm_nonneg k))) (norm_nonneg _))
    f.summable_exp_mul_fourierCoeff

/-- Contractive continuous linear inclusion $B_{\beta'} \toL[\mathbb{R}] B_\beta$ for
$\beta \le \beta'$. -/
def castLECLM {β β' : ℝ} (h : β ≤ β') : WienerSpace d β' →L[ℝ] WienerSpace d β :=
  LinearMap.mkContinuous
    { toFun := castLE h
      map_add' f g := by ext x; exact add_apply f g x
      map_smul' r f := by ext x; exact smul_apply r f x }
    1 fun f ↦ by simpa using norm_castLE_le h f

@[simp]
theorem castLECLM_apply {β β' : ℝ} (h : β ≤ β') (f : WienerSpace d β') (x : Torus d) :
    castLECLM h f x = f x := by rfl

theorem castLECLM_injective {β β' : ℝ} (h : β ≤ β') :
    Function.Injective (castLECLM (d := d) h) := fun _ _ hfg ↦
  ext fun x ↦ DFunLike.congr_fun hfg x

/-- Contractive continuous linear embedding $B_\beta \toL[\mathbb{R}] C(\mathbb{T}^d, \mathbb{R})$
for $\beta \ge 0$. -/
def toContinuousMapCLM (hβ : 0 ≤ β) : WienerSpace d β →L[ℝ] C(Torus d, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f.toContinuousMap
      map_add' _ _ := by ext x; rfl
      map_smul' _ _ := by ext x; rfl }
    1 fun f ↦ by simpa using norm_toContinuousMap_le f hβ

@[simp]
theorem toContinuousMapCLM_apply (hβ : 0 ≤ β) (f : WienerSpace d β) (x : Torus d) :
    toContinuousMapCLM hβ f x = f x := by
  change f.toContinuousMap x = f x; rfl

/-- Rapid Fourier decay for $f \in B_\beta$ when $\beta > 0$. -/
theorem summable_fourierCoeff_mul_pow_of_pos (f : WienerSpace d β) (hβ : 0 < β) (N : ℕ) :
    Summable fun k : Fin d → ℤ ↦ ‖torusFourierCoeff f k‖ * ‖k‖ ^ N := by
  set C : ℝ := (N.factorial : ℝ) / β ^ N
  refine Summable.of_nonneg_of_le
    (fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)) (fun k ↦ ?_)
    (f.summable_exp_mul_fourierCoeff.mul_left C)
  have h1 : ‖k‖ ^ N ≤ freqNorm k ^ N :=
    pow_le_pow_left₀ (norm_nonneg k) (norm_le_freqNorm k) N
  have h2 := Real.pow_div_factorial_le_exp (β * freqNorm k)
    (mul_nonneg hβ.le (freqNorm_nonneg k)) N
  rw [mul_pow, div_le_iff₀ (Nat.cast_pos.2 (Nat.factorial_pos N))] at h2
  have h3 : freqNorm k ^ N ≤ C * Real.exp (β * freqNorm k) := by
    dsimp only [C]; rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hβ N)]; linarith
  calc ‖torusFourierCoeff f k‖ * ‖k‖ ^ N
      ≤ ‖torusFourierCoeff f k‖ * (C * Real.exp (β * freqNorm k)) :=
        mul_le_mul_of_nonneg_left (h1.trans h3) (norm_nonneg _)
    _ = C * (Real.exp (β * freqNorm k) * ‖torusFourierCoeff f k‖) := by ring

/-- **Smoothness of $B_\beta$ for $\beta > 0$.** When $\beta > 0$, the periodic lift
$y \mapsto f(y \bmod 2\pi)$ of any $f \in B_\beta(\mathbb{T}^d)$ to $\mathbb{R}^d$ is $C^\infty$. -/
theorem contDiff_periodicLift_of_pos (f : WienerSpace d β) (hβ : 0 < β) :
    ContDiff ℝ ∞ (fun y : Fin d → ℝ ↦ f (fun i ↦ (y i : AddCircle (2 * Real.pi)))) := by
  have hsum0 := f.summable_norm_fourierCoeff hβ.le
  have hsmooth := TauCeti.UnitAddTorus.tsum_smul_mFourier_mem_smoothFunctions
    (f.summable_fourierCoeff_mul_pow_of_pos hβ)
  rw [TauCeti.UnitAddTorus.mem_smoothFunctions] at hsmooth
  have hscale : ContDiff ℝ ∞ (fun y : Fin d → ℝ ↦ fun i : Fin d ↦ y i / (2 * Real.pi)) :=
    contDiff_pi.2 fun i ↦
      (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i).div_const (2 * Real.pi)
  have hfun_eq : (fun y : Fin d → ℝ ↦ f (fun i ↦ (y i : AddCircle (2 * Real.pi)))) =
      (Complex.reCLM ∘ (fun x : Fin d → ℝ ↦ ∑' k : Fin d → ℤ,
        torusFourierCoeff f k • UnitAddTorus.mFourier k (fun i ↦ (x i : UnitAddCircle))) ∘
        fun y : Fin d → ℝ ↦ fun i : Fin d ↦ y i / (2 * Real.pi)) := by
    ext y
    dsimp only [Function.comp_apply, Complex.reCLM_apply]
    have hinv := torusFourier_inversion_re (f := f.toContinuousMap) hsum0
      (fun i ↦ (y i : AddCircle (2 * Real.pi)))
    change f (fun i ↦ (y i : AddCircle (2 * Real.pi))) = _ at hinv
    rw [hinv]
    congr 1; congr 1 with k
    rw [torusFourier_eq_mFourier_comp, torusToUnit_coe, smul_eq_mul]
    rfl
  rw [hfun_eq]
  exact Complex.reCLM.contDiff.comp (hsmooth.comp hscale)

/-- The open complex strip
$\{z \in \mathbb{C}^d : \sqrt{\sum_{j=1}^d (\mathrm{Im}\,z_j)^2} < \beta\}$ around
$\mathbb{R}^d$. -/
def complexStrip (d : ℕ) (β : ℝ) : Set (Fin d → ℂ) :=
  {z : Fin d → ℂ | ‖WithLp.toLp 2 (fun j : Fin d ↦ (z j).im)‖ < β}

/-- The complex Fourier extension
$F(z) = \sum_{k \in \mathbb{Z}^d} \hat{f}_k \exp(i \sum_{j=1}^d k_j z_j)$ of $f \in B_\beta$. -/
def complexExtension (f : WienerSpace d β) (z : Fin d → ℂ) : ℂ :=
  ∑' k : Fin d → ℤ,
    torusFourierCoeff f k * Complex.exp (Complex.I * ∑ j : Fin d, (k j : ℂ) * z j)

/-- On $\mathbb{R}^d \subset \mathbb{C}^d$, `complexExtension f` agrees with the periodic lift of
$f$ for $\beta \ge 0$. -/
theorem complexExtension_ofReal (f : WienerSpace d β) (hβ : 0 ≤ β) (y : Fin d → ℝ) :
    f.complexExtension (fun j ↦ (y j : ℂ)) =
      (f (fun j ↦ (y j : AddCircle (2 * Real.pi))) : ℂ) := by
  have hinv := torusFourier_inversion (f := f.toContinuousMap)
    (f.summable_norm_fourierCoeff hβ) (fun j ↦ (y j : AddCircle (2 * Real.pi)))
  change (f (fun j ↦ (y j : AddCircle (2 * Real.pi))) : ℂ) =
    ∑' k, torusFourierCoeff f k * torusFourier k _ at hinv
  rw [hinv, complexExtension]
  congr 1 with k; rw [torusFourier_coe_apply]

private lemma isOpen_complexStrip {d : ℕ} (r : ℝ) : IsOpen (complexStrip d r) := by
  refine isOpen_lt (Continuous.norm ?_) continuous_const
  exact (PiLp.continuous_toLp 2 fun _ : Fin d ↦ ℝ).comp
    (continuous_pi fun j ↦ Complex.continuous_im.comp (continuous_apply j))

private lemma convex_complexStrip {d : ℕ} (r : ℝ) : Convex ℝ (complexStrip d r) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  change ‖WithLp.toLp 2 (fun j : Fin d ↦ (a • z₁ j + b • z₂ j).im)‖ < r
  have hlin : WithLp.toLp 2 (fun j : Fin d ↦ (a • z₁ j + b • z₂ j).im) =
      a • WithLp.toLp 2 (fun j : Fin d ↦ (z₁ j).im) +
        b • WithLp.toLp 2 (fun j : Fin d ↦ (z₂ j).im) := by
    ext j; simp [Complex.add_im, Complex.real_smul, Complex.mul_im]
  rw [hlin]
  have htri := norm_add_le (a • WithLp.toLp 2 (fun j : Fin d ↦ (z₁ j).im))
    (b • WithLp.toLp 2 (fun j : Fin d ↦ (z₂ j).im))
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] at htri
  have hz₁' : ‖WithLp.toLp 2 (fun j : Fin d ↦ (z₁ j).im)‖ < r := hz₁
  have hz₂' : ‖WithLp.toLp 2 (fun j : Fin d ↦ (z₂ j).im)‖ < r := hz₂
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp only [zero_add] at hab; subst hab
    calc ‖(0 : ℝ) • WithLp.toLp 2 (fun j : Fin d ↦ (z₁ j).im) +
            (1 : ℝ) • WithLp.toLp 2 (fun j : Fin d ↦ (z₂ j).im)‖
        = ‖WithLp.toLp 2 (fun j : Fin d ↦ (z₂ j).im)‖ := by simp
      _ < r := hz₂'
  · calc ‖a • WithLp.toLp 2 (fun j : Fin d ↦ (z₁ j).im) +
            b • WithLp.toLp 2 (fun j : Fin d ↦ (z₂ j).im)‖
        ≤ a * ‖WithLp.toLp 2 (fun j : Fin d ↦ (z₁ j).im)‖ +
            b * ‖WithLp.toLp 2 (fun j : Fin d ↦ (z₂ j).im)‖ := htri
      _ < a * r + b * r := add_lt_add_of_lt_of_le
          (mul_lt_mul_of_pos_left hz₁' ha_pos) (mul_le_mul_of_nonneg_left hz₂'.le hb)
      _ = r := by rw [← add_mul, hab, one_mul]

/-- **Holomorphic strip regularity of $B_\beta$ for $\beta > 0$.** Every $f \in B_\beta$
($\beta > 0$) extends via its Fourier series `f.complexExtension` to a $\mathbb{C}$-differentiable
(holomorphic) function on `complexStrip d β`. -/
theorem differentiableOn_complexExtension_of_pos (f : WienerSpace d β) (hβ : 0 < β) :
    DifferentiableOn ℂ f.complexExtension (complexStrip d β) := by
  intro z₀ hz₀
  set n₀ : ℝ := ‖WithLp.toLp 2 (fun j : Fin d ↦ (z₀ j).im)‖
  have hn₀_nonneg : 0 ≤ n₀ := norm_nonneg _
  have hn₀_lt : n₀ < β := hz₀
  let r : ℝ := (n₀ + β) / 2
  have hr_pos : 0 < r := by dsimp only [r]; linarith
  have hr_lt : r < β := by dsimp only [r]; linarith
  have hz₀_mem : z₀ ∈ complexStrip d r := by change n₀ < r; dsimp only [r]; linarith
  have h0_mem : (0 : Fin d → ℂ) ∈ complexStrip d r := by
    change ‖WithLp.toLp 2 (fun j : Fin d ↦ ((0 : Fin d → ℂ) j).im)‖ < r
    have h0 : WithLp.toLp 2 (fun j : Fin d ↦ ((0 : Fin d → ℂ) j).im) = 0 := by ext j; simp
    rw [h0, norm_zero]; exact hr_pos
  let L : (Fin d → ℤ) → (Fin d → ℂ) →L[ℂ] ℂ := fun k ↦
    ∑ j : Fin d, (Complex.I * (k j : ℂ)) • ContinuousLinearMap.proj (R := ℂ) j
  have hL_apply (k : Fin d → ℤ) (z : Fin d → ℂ) :
      L k z = Complex.I * ∑ j : Fin d, (k j : ℂ) * z j := by simp [L, Finset.mul_sum, mul_assoc]
  have hL_norm (k : Fin d → ℤ) : ‖L k‖ ≤ ∑ j : Fin d, |(k j : ℝ)| := by
    refine ContinuousLinearMap.opNorm_le_bound _
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) fun z ↦ ?_
    rw [hL_apply, norm_mul, Complex.norm_I, one_mul]
    calc ‖∑ j : Fin d, (k j : ℂ) * z j‖
        ≤ ∑ j : Fin d, ‖(k j : ℂ) * z j‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin d, |(k j : ℝ)| * ‖z‖ := Finset.sum_le_sum fun j _ ↦ by
          rw [norm_mul, Complex.norm_intCast]
          exact mul_le_mul_of_nonneg_left (norm_le_pi_norm z j) (abs_nonneg _)
      _ = (∑ j : Fin d, |(k j : ℝ)|) * ‖z‖ := (Finset.sum_mul _ _ _).symm
  let g : (Fin d → ℤ) → (Fin d → ℂ) → ℂ := fun k z ↦
    torusFourierCoeff f k * Complex.exp (L k z)
  let g' : (Fin d → ℤ) → (Fin d → ℂ) → (Fin d → ℂ) →L[ℂ] ℂ := fun k z ↦
    (torusFourierCoeff f k * Complex.exp (L k z)) • L k
  have hg_deriv (k : Fin d → ℤ) (z : Fin d → ℂ) (_ : z ∈ complexStrip d r) :
      HasFDerivAt (g k) (g' k z) z := by
    simpa [g, g', smul_smul, mul_assoc] using
      ((Complex.hasDerivAt_exp (L k z)).comp_hasFDerivAt z (L k).hasFDerivAt).const_mul
        (torusFourierCoeff f k)
  have hexp_bound (k : Fin d → ℤ) (z : Fin d → ℂ) (hz : z ∈ complexStrip d r) :
      ‖Complex.exp (L k z)‖ ≤ Real.exp (r * freqNorm k) := by
    rw [Complex.norm_exp]; apply Real.exp_le_exp.2
    have hre : (L k z).re = -∑ j : Fin d, (k j : ℝ) * (z j).im := by
      rw [hL_apply, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
        Complex.im_sum]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by simp [Complex.mul_im]
    have hinner : -∑ j : Fin d, (k j : ℝ) * (z j).im =
        @inner ℝ (EuclideanSpace ℝ (Fin d)) _
          (WithLp.toLp 2 fun j ↦ -(k j : ℝ)) (WithLp.toLp 2 fun j ↦ (z j).im) := by
      rw [PiLp.inner_apply, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
    rw [hre, hinner]
    have hneg : (WithLp.toLp 2 fun j : Fin d ↦ -(k j : ℝ)) =
        -WithLp.toLp 2 fun j : Fin d ↦ (k j : ℝ) := by ext j; simp
    have hzr : ‖WithLp.toLp 2 fun j : Fin d ↦ (z j).im‖ < r := hz
    calc @inner ℝ (EuclideanSpace ℝ (Fin d)) _
            (WithLp.toLp 2 fun j ↦ -(k j : ℝ)) (WithLp.toLp 2 fun j ↦ (z j).im)
        ≤ ‖WithLp.toLp 2 fun j ↦ -(k j : ℝ)‖ *
            ‖WithLp.toLp 2 fun j : Fin d ↦ (z j).im‖ := real_inner_le_norm _ _
      _ = freqNorm k * ‖WithLp.toLp 2 fun j : Fin d ↦ (z j).im‖ := by
          rw [hneg, norm_neg, ← freqNorm_def]
      _ ≤ r * freqNorm k := by nlinarith [freqNorm_nonneg k]
  let δ : ℝ := β - r
  have hδ : 0 < δ := sub_pos.2 hr_lt
  let M_δ : ℝ := Real.sqrt d / δ
  have hfreq_exp (k : Fin d → ℤ) :
      (∑ j : Fin d, |(k j : ℝ)|) * Real.exp (r * freqNorm k) ≤
        M_δ * Real.exp (β * freqNorm k) := by
    have hle1 : δ * freqNorm k ≤ Real.exp (δ * freqNorm k) := by
      linarith [Real.add_one_le_exp (δ * freqNorm k)]
    have hle2 : freqNorm k * Real.exp (r * freqNorm k) ≤ δ⁻¹ * Real.exp (β * freqNorm k) := by
      rw [le_inv_mul_iff₀ hδ]
      calc δ * (freqNorm k * Real.exp (r * freqNorm k))
          = (δ * freqNorm k) * Real.exp (r * freqNorm k) := by ring
        _ ≤ Real.exp (δ * freqNorm k) * Real.exp (r * freqNorm k) :=
            mul_le_mul_of_nonneg_right hle1 (Real.exp_nonneg _)
        _ = Real.exp (β * freqNorm k) := by rw [← Real.exp_add]; congr 1; dsimp only [δ]; ring
    calc (∑ j : Fin d, |(k j : ℝ)|) * Real.exp (r * freqNorm k)
        ≤ (Real.sqrt d * freqNorm k) * Real.exp (r * freqNorm k) :=
          mul_le_mul_of_nonneg_right (sum_abs_coord_le k) (Real.exp_nonneg _)
      _ = Real.sqrt d * (freqNorm k * Real.exp (r * freqNorm k)) := by ring
      _ ≤ Real.sqrt d * (δ⁻¹ * Real.exp (β * freqNorm k)) :=
          mul_le_mul_of_nonneg_left hle2 (Real.sqrt_nonneg _)
      _ = M_δ * Real.exp (β * freqNorm k) := by dsimp only [M_δ]; rw [div_eq_mul_inv]; ring
  let u : (Fin d → ℤ) → ℝ := fun k ↦
    M_δ * (Real.exp (β * freqNorm k) * ‖torusFourierCoeff f k‖)
  have hg'_bound (k : Fin d → ℤ) (z : Fin d → ℂ) (hz : z ∈ complexStrip d r) :
      ‖g' k z‖ ≤ u k := by
    dsimp only [g', u]; rw [norm_smul, norm_mul]
    calc ‖torusFourierCoeff f k‖ * ‖Complex.exp (L k z)‖ * ‖L k‖
        ≤ ‖torusFourierCoeff f k‖ * Real.exp (r * freqNorm k) * ∑ j : Fin d, |(k j : ℝ)| :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hexp_bound k z hz) (norm_nonneg _))
            (hL_norm k) (norm_nonneg _) (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))
      _ = ‖torusFourierCoeff f k‖ *
            ((∑ j : Fin d, |(k j : ℝ)|) * Real.exp (r * freqNorm k)) := by ring
      _ ≤ ‖torusFourierCoeff f k‖ * (M_δ * Real.exp (β * freqNorm k)) :=
          mul_le_mul_of_nonneg_left (hfreq_exp k) (norm_nonneg _)
      _ = M_δ * (Real.exp (β * freqNorm k) * ‖torusFourierCoeff f k‖) := by ring
  have hg0 : Summable fun k ↦ g k 0 :=
    Summable.of_norm (by simpa [g] using f.summable_norm_fourierCoeff hβ.le)
  have hfderiv := hasFDerivAt_tsum_of_isPreconnected (f.summable_exp_mul_fourierCoeff.mul_left M_δ)
    (isOpen_complexStrip r) (convex_complexStrip r).isPreconnected hg_deriv hg'_bound
    h0_mem hg0 hz₀_mem
  have hfun_eq : (fun w ↦ ∑' k, g k w) = f.complexExtension := by
    ext w; simp only [g, complexExtension, hL_apply]
  rw [hfun_eq] at hfderiv
  exact hfderiv.differentiableAt.differentiableWithinAt

end WienerSpace

end Papers.arxiv_2512_11210
