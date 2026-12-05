module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nour G. Al Hassanieh, Alex H. Barnett,
   Leslie Greengard, "Truncated kernel windowed Fourier projection: a fast algorithm for the 3D
   free-space wave equation", arXiv:2511.20824 (v1), https://arxiv.org/abs/2511.20824. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Papers.arxiv_2511_20824.WavePotentialSplit

import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.MeasureTheory.Group.FundamentalDomain
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Spectral Discretization, Torus Periodization, and L² Convergence of the History Potential

This module formalizes the three-dimensional infinite trapezoidal discretization of the spectral
history potential, the exact elimination of spatial aliasing on the computational cube
$B = [-1, 1]^3$ once the wavenumber grid spacing satisfies $\Delta k \le 2\pi / (A + 2)$, the
periodization of the history potential on the three-torus $(\mathbb{R}/\mathbb{Z})^3$, exact
torus Fourier coefficients, $\ell^2(\mathbb{Z}^3)$ Parseval summability, and the unconditional
$L^2(B)$ convergence of the ball-truncated spectral sum for general blending windows including
the Kaiser–Bessel window, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_20824.freqGridPoint`, `Papers.arxiv_2511_20824.latticeShift`,
  `Papers.arxiv_2511_20824.freqBallFinset`, `Papers.arxiv_2511_20824.mem_freqBallFinset_iff`,
  `Papers.arxiv_2511_20824.truncatedHistorySum`: equispaced 3D wavenumber grid $n \Delta k$,
  dual spatial period shifts $(2\pi / \Delta k) m$, finite wavenumber ball, and ball-truncated
  trapezoidal Fourier sum.
* `Papers.arxiv_2511_20824.historyPotential_aliasing_eq_zero`,
  `Papers.arxiv_2511_20824.kbHistoryPotential_aliasing_eq_zero`: zero spatial aliasing on
  $B = [-1, 1]^3$ for all $m \in \mathbb{Z}^3 \setminus \{0\}$ when $0 < \Delta k \le 2\pi/(A + 2)$.
* `Papers.arxiv_2511_20824.historyPeriodization`,
  `Papers.arxiv_2511_20824.continuous_historyPeriodization`,
  `Papers.arxiv_2511_20824.historyPeriodization_periodic`,
  `Papers.arxiv_2511_20824.historyPeriodization_eq_historyPotential_on_compBox`: spatial
  periodization of `historyPotential`, continuity, periodicity, and agreement with
  `historyPotential` on $B = [-1, 1]^3$.
* `Papers.arxiv_2511_20824.historyTorusLift`,
  `Papers.arxiv_2511_20824.mFourierCoeff_historyTorusLift_neg`,
  `Papers.arxiv_2511_20824.hasSum_sq_norm_historyFourierCoeff_eq_torusIntegral`,
  `Papers.arxiv_2511_20824.summable_sq_norm_historyFourierCoeff`,
  `Papers.arxiv_2511_20824.summable_sq_norm_kbHistoryFourierCoeff`,
  `Papers.arxiv_2511_20824.tendsto_l2_compBox_truncatedHistorySum`,
  `Papers.arxiv_2511_20824.tendsto_l2_compBox_kbTruncatedHistorySum`,
  `Papers.arxiv_2511_20824.tendsto_l2_compBox_kbLocal_add_kbTruncatedHistorySum`: descent to
  `UnitAddTorus (Fin 3)`, exact torus Fourier coefficients, $\ell^2(\mathbb{Z}^3)$ summability,
  and unconditional $L^2(B)$ convergence of `truncatedHistorySum` as $K \to \infty$.

## Source correspondence

* `main.tex` (`arXiv:2511.20824v1`):
  - `\label{sec:history}`, `\label{eq:uh_approx}`:
    `freqGridPoint`, `latticeShift`, `freqBallFinset`, `truncatedHistorySum`.
  - Section 3.1 Proposition 3.1: `historyPotential_aliasing_eq_zero`, `historyPeriodization`,
    `historyPeriodization_eq_historyPotential_on_compBox`, `mFourierCoeff_historyTorusLift_neg`,
    `tendsto_l2_compBox_truncatedHistorySum`, `tendsto_l2_compBox_kbTruncatedHistorySum`,
    `tendsto_l2_compBox_kbLocal_add_kbTruncatedHistorySum`.
  - Section 3.2 Remark 3.1: `summable_sq_norm_kbHistoryFourierCoeff`.

## Formalization Notes

None in the sections formalized by this module. As noted by the authors in Section 3.2 Remark 3.1,
the discontinuous-derivative Kaiser–Bessel window produces $O(\|k\|^{-3})$ decay, which lies in
$\ell^2(\mathbb{Z}^3)$ rather than $\ell^1(\mathbb{Z}^3)$ via modulus bounds alone; this module
establishes unconditional $L^2([-1, 1]^3)$ convergence for general and Kaiser–Bessel windows,
while pointwise exactness under $\ell^1(\mathbb{Z}^3)$ summability and for $C^3$ windows is
established in `Papers.arxiv_2511_20824.HistoryConvergence`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set UnitAddTorus
open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace Interval Pointwise Topology

namespace Papers.arxiv_2511_20824

private lemma continuous_sum_finset {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommMonoid Y] [ContinuousAdd Y] {ι : Type*} (s : Finset ι) {f : ι → X → Y}
    (hf : ∀ j ∈ s, Continuous (f j)) : Continuous fun x ↦ ∑ j ∈ s, f j x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    rw [show (fun x ↦ ∑ j ∈ insert a s, f j x) = f a + fun x ↦ ∑ j ∈ s, f j x from
      funext fun _ ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integrable_sum_finset {X Y : Type*} [MeasurableSpace X] [NormedAddCommGroup Y]
    {μ : Measure X} {ι : Type*} (s : Finset ι) {f : ι → X → Y}
    (hf : ∀ j ∈ s, Integrable (f j) μ) : Integrable (fun x ↦ ∑ j ∈ s, f j x) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [show (fun x ↦ ∑ j ∈ insert a s, f j x) = f a + fun x ↦ ∑ j ∈ s, f j x from
      funext fun _ ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_sum_finset {X Y : Type*} [MeasurableSpace X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {μ : Measure X} {ι : Type*} (s : Finset ι) {f : ι → X → Y}
    (hf : ∀ j ∈ s, Integrable (f j) μ) : ∫ x, (∑ j ∈ s, f j x) ∂μ = ∑ j ∈ s, ∫ x, f j x ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [show (fun x ↦ ∑ j ∈ insert a s, f j x) = fun x ↦ f a x + ∑ j ∈ s, f j x from
      funext fun _ ↦ Finset.sum_insert ha,
      integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_sum_finset s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)), Finset.sum_insert ha]

private lemma intervalIntegral_sum_finset {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {ι : Type*} (s : Finset ι) {a b : ℝ} {f : ι → ℝ → Y}
    (hf : ∀ j ∈ s, IntervalIntegrable (f j) volume a b) :
    ∫ x in a..b, (∑ j ∈ s, f j x) = ∑ j ∈ s, ∫ x in a..b, f j x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert c s hc ih =>
    have hfs : IntervalIntegrable (fun x ↦ ∑ j ∈ s, f j x) volume a b :=
      ⟨integrable_sum_finset s fun j hj ↦ (hf j (Finset.mem_insert_of_mem hj)).1,
        integrable_sum_finset s fun j hj ↦ (hf j (Finset.mem_insert_of_mem hj)).2⟩
    rw [show (fun x ↦ ∑ j ∈ insert c s, f j x) = fun x ↦ f c x + ∑ j ∈ s, f j x from
      funext fun _ ↦ Finset.sum_insert hc,
      intervalIntegral.integral_add (hf c (Finset.mem_insert_self c s)) hfs,
      ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)), Finset.sum_insert hc]

private lemma int_mem_Icc_natFloor_of_abs_le {z : ℤ} {R : ℝ} (h : |(z : ℝ)| ≤ R) :
    z ∈ Finset.Icc (-(⌊R⌋₊ : ℤ)) (⌊R⌋₊ : ℤ) := by
  rw [Finset.mem_Icc]
  rcases le_total 0 z with hz | hz
  · lift z to ℕ using hz
    have hm : z ≤ ⌊R⌋₊ := Nat.le_floor
      (by simpa [abs_of_nonneg (Nat.cast_nonneg z : (0 : ℝ) ≤ (z : ℝ))] using h)
    omega
  · lift -z to ℕ using neg_nonneg.mpr hz with m hm_eq
    have hm : m ≤ ⌊R⌋₊ := Nat.le_floor (by
      have h1 : ((m : ℤ) : ℝ) = -(z : ℝ) := by exact_mod_cast hm_eq
      rw [Int.cast_natCast] at h1
      rwa [h1, ← abs_of_nonpos (Int.cast_nonpos.mpr hz)])
    omega

/-! ### Equispaced 3D wavenumber grid, dual period lattice, and ball-truncated Fourier sum -/

/-- Equispaced three-dimensional wavenumber grid point $n \Delta k \in \mathbb{R}^3$. -/
def freqGridPoint (dk : ℝ) (n : Fin 3 → ℤ) : Space3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm fun i ↦ dk * (n i : ℝ)

/-- Definitional unfolding of `freqGridPoint`. -/
theorem freqGridPoint_def (dk : ℝ) (n : Fin 3 → ℤ) :
    freqGridPoint dk n = (EuclideanSpace.equiv (Fin 3) ℝ).symm fun i ↦ dk * (n i : ℝ) := by rfl

/-- Coordinatewise evaluation of `freqGridPoint`. -/
@[simp, grind =]
theorem freqGridPoint_apply (dk : ℝ) (n : Fin 3 → ℤ) (i : Fin 3) :
    freqGridPoint dk n i = dk * (n i : ℝ) := by rfl

/-- At the zero multi-index, `freqGridPoint dk 0` is the origin in $\mathbb{R}^3$. -/
@[simp, grind =]
theorem freqGridPoint_zero (dk : ℝ) : freqGridPoint dk 0 = 0 := by ext i; simp

/-- Negation equivariance `freqGridPoint dk (-n) = -freqGridPoint dk n`. -/
theorem freqGridPoint_neg (dk : ℝ) (n : Fin 3 → ℤ) :
    freqGridPoint dk (-n) = -freqGridPoint dk n := by ext i; simp

/-- Additive homomorphism property of `freqGridPoint` in $n \in \mathbb{Z}^3$. -/
theorem freqGridPoint_add (dk : ℝ) (m n : Fin 3 → ℤ) :
    freqGridPoint dk (m + n) = freqGridPoint dk m + freqGridPoint dk n := by ext i; simp [mul_add]

/-- Euclidean norm squared $\|n \Delta k\|^2 = (\Delta k)^2 \sum_{i=0}^2 n_i^2$. -/
theorem norm_sq_freqGridPoint (dk : ℝ) (n : Fin 3 → ℤ) :
    ‖freqGridPoint dk n‖ ^ 2 = dk ^ 2 * ∑ i : Fin 3, (n i : ℝ) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [freqGridPoint_apply]; ring

/-- Norm invariance `‖freqGridPoint dk (-n)‖ = ‖freqGridPoint dk n‖` under negation. -/
theorem norm_freqGridPoint_neg (dk : ℝ) (n : Fin 3 → ℤ) :
    ‖freqGridPoint dk (-n)‖ = ‖freqGridPoint dk n‖ := by rw [freqGridPoint_neg, norm_neg]

/-- Coordinatewise lower bound $\Delta k\,|n_i| \le \|n \Delta k\|$ for $\Delta k \ge 0$. -/
theorem mul_abs_le_norm_freqGridPoint {dk : ℝ} (hdk : 0 ≤ dk) (n : Fin 3 → ℤ) (i : Fin 3) :
    dk * |(n i : ℝ)| ≤ ‖freqGridPoint dk n‖ := by
  have hle : |freqGridPoint dk n i| ≤ ‖freqGridPoint dk n‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (freqGridPoint dk n) i
  rwa [freqGridPoint_apply, abs_mul, abs_of_nonneg hdk] at hle

/-- For $\Delta k \ne 0$, `freqGridPoint dk n = 0` holds if and only if $n = 0$. -/
theorem freqGridPoint_eq_zero_iff {dk : ℝ} (hdk : dk ≠ 0) {n : Fin 3 → ℤ} :
    freqGridPoint dk n = 0 ↔ n = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by simp [h]⟩
  have hi : dk * (n i : ℝ) = 0 := by simpa using congrArg (fun v : Space3 ↦ v i) h
  exact Int.cast_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left hdk)

/-- Dual spatial period shift $(2\pi / \Delta k)\,m \in \mathbb{R}^3$. -/
def latticeShift (dk : ℝ) (m : Fin 3 → ℤ) : Space3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm fun i ↦ (2 * Real.pi / dk) * (m i : ℝ)

/-- Definitional unfolding of `latticeShift`. -/
theorem latticeShift_def (dk : ℝ) (m : Fin 3 → ℤ) :
    latticeShift dk m =
      (EuclideanSpace.equiv (Fin 3) ℝ).symm fun i ↦ (2 * Real.pi / dk) * (m i : ℝ) := by rfl

/-- Coordinatewise evaluation of `latticeShift`. -/
@[simp, grind =]
theorem latticeShift_apply (dk : ℝ) (m : Fin 3 → ℤ) (i : Fin 3) :
    latticeShift dk m i = (2 * Real.pi / dk) * (m i : ℝ) := by rfl

/-- At the zero integer vector, `latticeShift dk 0` is the origin in $\mathbb{R}^3$. -/
@[simp, grind =]
theorem latticeShift_zero (dk : ℝ) : latticeShift dk 0 = 0 := by ext i; simp

/-- Negation equivariance `latticeShift dk (-m) = -latticeShift dk m`. -/
theorem latticeShift_neg (dk : ℝ) (m : Fin 3 → ℤ) :
    latticeShift dk (-m) = -latticeShift dk m := by ext i; simp

/-- Additive homomorphism property of `latticeShift` in $m \in \mathbb{Z}^3$. -/
theorem latticeShift_add (dk : ℝ) (m₁ m₂ : Fin 3 → ℤ) :
    latticeShift dk (m₁ + m₂) = latticeShift dk m₁ + latticeShift dk m₂ := by ext i; simp [mul_add]

/-- Dual-lattice pairing $\langle n \Delta k, (2\pi / \Delta k) m \rangle =
2\pi \sum_{i=0}^2 n_i m_i$ for $\Delta k \ne 0$. -/
theorem inner_freqGridPoint_latticeShift {dk : ℝ} (hdk : dk ≠ 0) (n m : Fin 3 → ℤ) :
    ⟪freqGridPoint dk n, latticeShift dk m⟫_ℝ =
      2 * Real.pi * ∑ i : Fin 3, ((n i * m i : ℤ) : ℝ) := by
  rw [PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, freqGridPoint_apply, latticeShift_apply,
    Int.cast_mul]
  field_simp [hdk]

/-- Plane-wave periodicity under shifts by $(2\pi / \Delta k) m$ for $\Delta k \ne 0$. -/
theorem cexp_neg_inner_freqGridPoint_add_latticeShift {dk : ℝ} (hdk : dk ≠ 0)
    (n m : Fin 3 → ℤ) (x : Space3) :
    Complex.exp (-Complex.I * (⟪freqGridPoint dk n, x + latticeShift dk m⟫_ℝ : ℂ)) =
      Complex.exp (-Complex.I * (⟪freqGridPoint dk n, x⟫_ℝ : ℂ)) := by
  rw [inner_add_right, inner_freqGridPoint_latticeShift hdk n m]
  have hexp : -Complex.I *
        ((⟪freqGridPoint dk n, x⟫_ℝ + 2 * Real.pi * ∑ i : Fin 3, ((n i * m i : ℤ) : ℝ) : ℝ) : ℂ) =
      -Complex.I * (⟪freqGridPoint dk n, x⟫_ℝ : ℂ) +
        ((-(∑ i : Fin 3, n i * m i) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast; ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Finite wavenumber ball index set $\{n \in \mathbb{Z}^3 \mid \|n \Delta k\| \le K\}$. -/
def freqBallFinset (dk K : ℝ) : Finset (Fin 3 → ℤ) :=
  if K < 0 then ∅
  else (Fintype.piFinset fun _ : Fin 3 ↦ Finset.Icc (-(⌊K / dk⌋₊ : ℤ)) (⌊K / dk⌋₊ : ℤ)).filter
    fun n ↦ ‖freqGridPoint dk n‖ ≤ K

/-- Definitional unfolding of `freqBallFinset`. -/
theorem freqBallFinset_def (dk K : ℝ) :
    freqBallFinset dk K = if K < 0 then ∅
      else (Fintype.piFinset fun _ : Fin 3 ↦ Finset.Icc (-(⌊K / dk⌋₊ : ℤ)) (⌊K / dk⌋₊ : ℤ)).filter
        fun n ↦ ‖freqGridPoint dk n‖ ≤ K := by rfl

/-- For negative cutoff $K < 0$, `freqBallFinset dk K` is empty. -/
theorem freqBallFinset_of_neg (dk : ℝ) {K : ℝ} (hK : K < 0) : freqBallFinset dk K = ∅ := by
  simp [freqBallFinset_def, hK]

/-- Exact membership characterization: for $\Delta k > 0$, $n \in \mathrm{freqBallFinset}(\Delta k,
K)$ if and only if $\|n \Delta k\| \le K$. -/
@[simp, grind =]
theorem mem_freqBallFinset_iff {dk K : ℝ} (hdk : 0 < dk) {n : Fin 3 → ℤ} :
    n ∈ freqBallFinset dk K ↔ ‖freqGridPoint dk n‖ ≤ K := by
  rw [freqBallFinset_def]
  split_ifs with hK
  · simp only [Finset.notMem_empty, false_iff, not_le]; exact hK.trans_le (norm_nonneg _)
  · simp only [Finset.mem_filter, Fintype.mem_piFinset, and_iff_right_iff_imp]
    exact fun hnorm i ↦ int_mem_Icc_natFloor_of_abs_le
      ((le_div_iff₀' hdk).mpr ((mul_abs_le_norm_freqGridPoint hdk.le n i).trans hnorm))

/-- For $\Delta k > 0$ and $K \ge 0$, `0 ∈ freqBallFinset dk K`. -/
theorem zero_mem_freqBallFinset {dk K : ℝ} (hdk : 0 < dk) (hK : 0 ≤ K) :
    0 ∈ freqBallFinset dk K := by simp [hdk, hK]

/-- Symmetry of `freqBallFinset dk K` under multi-index negation $n \mapsto -n$. -/
theorem neg_mem_freqBallFinset_iff {dk K : ℝ} (hdk : 0 < dk) {n : Fin 3 → ℤ} :
    -n ∈ freqBallFinset dk K ↔ n ∈ freqBallFinset dk K := by simp [hdk, norm_freqGridPoint_neg]

/-- Monotonicity of `freqBallFinset dk K` in $K$ for $\Delta k > 0$. -/
theorem freqBallFinset_mono {dk K₁ K₂ : ℝ} (hdk : 0 < dk) (hK : K₁ ≤ K₂) :
    freqBallFinset dk K₁ ⊆ freqBallFinset dk K₂ := fun _ hn ↦
  (mem_freqBallFinset_iff hdk).mpr (((mem_freqBallFinset_iff hdk).mp hn).trans hK)

/-- Every finite set of lattice multi-indices is eventually contained in `freqBallFinset dk K`. -/
theorem eventually_subset_freqBallFinset {dk : ℝ} (hdk : 0 < dk) (S : Finset (Fin 3 → ℤ)) :
    ∀ᶠ K : ℝ in Filter.atTop, S ⊆ freqBallFinset dk K :=
  Filter.eventually_atTop.mpr ⟨∑ m ∈ S, ‖freqGridPoint dk m‖, fun _ hK _ hn ↦
    (mem_freqBallFinset_iff hdk).mpr
      ((Finset.single_le_sum (fun m _ ↦ norm_nonneg (freqGridPoint dk m)) hn).trans hK)⟩

/-- As $K \to \infty$, `freqBallFinset dk K` tends to `Filter.atTop` for $\Delta k > 0$. -/
theorem tendsto_freqBallFinset_atTop {dk : ℝ} (hdk : 0 < dk) :
    Filter.Tendsto (freqBallFinset dk) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_atTop.mpr fun S ↦
    ⟨∑ m ∈ S, ‖freqGridPoint dk m‖, fun _ hK _ hn ↦
      (mem_freqBallFinset_iff hdk).mpr
        ((Finset.single_le_sum (fun m _ ↦ norm_nonneg (freqGridPoint dk m)) hn).trans hK)⟩

/-- Ball-truncated 3D trapezoidal Fourier approximation
$\left(\frac{\Delta k}{2\pi}\right)^3 \sum_{\|n \Delta k\| \le K} \alpha(n \Delta k, t)\,
e^{-i \langle n \Delta k, x \rangle}$ to the history potential. -/
def truncatedHistorySum (φ : ℝ → ℝ) (A dk K : ℝ) (M : ℕ) (y : Fin M → Space3)
    (σ : Fin M → ℝ → ℝ) (x : Space3) (t : ℝ) : ℂ :=
  ((dk / (2 * Real.pi) : ℝ) : ℂ) ^ 3 *
    ∑ n ∈ freqBallFinset dk K,
      historyFourierCoeff φ A M y σ (freqGridPoint dk n) t *
        Complex.exp (-Complex.I * (⟪freqGridPoint dk n, x⟫_ℝ : ℂ))

/-- Definitional unfolding of `truncatedHistorySum`. -/
theorem truncatedHistorySum_def (φ : ℝ → ℝ) (A dk K : ℝ) (M : ℕ) (y : Fin M → Space3)
    (σ : Fin M → ℝ → ℝ) (x : Space3) (t : ℝ) :
    truncatedHistorySum φ A dk K M y σ x t =
      ((dk / (2 * Real.pi) : ℝ) : ℂ) ^ 3 *
        ∑ n ∈ freqBallFinset dk K,
          historyFourierCoeff φ A M y σ (freqGridPoint dk n) t *
            Complex.exp (-Complex.I * (⟪freqGridPoint dk n, x⟫_ℝ : ℂ)) := by rfl

/-- Spatial periodicity of `truncatedHistorySum` under shifts by $(2\pi / \Delta k) m$. -/
theorem truncatedHistorySum_add_latticeShift (φ : ℝ → ℝ) (A : ℝ) {dk : ℝ} (hdk : dk ≠ 0)
    (K : ℝ) (M : ℕ) (y : Fin M → Space3) (σ : Fin M → ℝ → ℝ) (x : Space3)
    (m : Fin 3 → ℤ) (t : ℝ) :
    truncatedHistorySum φ A dk K M y σ (x + latticeShift dk m) t =
      truncatedHistorySum φ A dk K M y σ x t := by
  simp only [truncatedHistorySum_def, cexp_neg_inner_freqGridPoint_add_latticeShift hdk]

/-! ### Zero spatial aliasing on `compBox` -/

/-- **Zero spatial aliasing of `historyPotential` on `compBox = [-1, 1]^3`.** When $A > 0$,
$0 < \Delta k \le 2\pi / (A + 2)$, $\phi(s) = 0$ for all $s \le 0$, and $y_j \in [-1, 1]^3$,
every nonzero translate $x + (2\pi / \Delta k) m$ ($m \ne 0$) of $x \in [-1, 1]^3$ lies outside
$[-A - 1, A + 1]^3$, so $u_h(x + (2\pi / \Delta k) m, t) = 0$. -/
theorem historyPotential_aliasing_eq_zero {φ : ℝ → ℝ} {A dk : ℝ} (hA : 0 < A) (hdk_pos : 0 < dk)
    (hdk : dk ≤ 2 * Real.pi / (A + 2)) (hφ0 : ∀ s ≤ 0, φ s = 0) {M : ℕ}
    {y : Fin M → Space3} (hy : ∀ j : Fin M, y j ∈ compBox) (σ : Fin M → ℝ → ℝ)
    {x : Space3} (hx : x ∈ compBox) {m : Fin 3 → ℤ} (hm : m ≠ 0) (t : ℝ) :
    historyPotential φ A M y σ (x + latticeShift dk m) t = 0 := by
  obtain ⟨i, hmi⟩ := Function.ne_iff.mp hm
  have hm_one : (1 : ℝ) ≤ |(m i : ℝ)| := by exact_mod_cast Int.one_le_abs hmi
  have hP_ge : A + 2 ≤ 2 * Real.pi / dk :=
    (le_div_iff₀' hdk_pos).mpr ((le_div_iff₀ (by linarith)).mp hdk)
  have hshift_ge : A + 2 ≤ |latticeShift dk m i| := by
    rw [latticeShift_apply, abs_mul, abs_of_pos (div_pos Real.two_pi_pos hdk_pos)]; nlinarith
  have hxi_le : |x i| ≤ 1 := abs_le.mpr ((mem_compBox_iff.mp hx) i)
  have htri : |latticeShift dk m i| - |x i| ≤ |(x + latticeShift dk m) i| := by
    simpa [abs_neg, sub_neg_eq_add, add_comm] using
      abs_sub_abs_le_abs_sub (latticeShift dk m i) (-x i)
  exact historyPotential_eq_zero_of_coord_ge hA hφ0 hy σ ⟨i, by linarith⟩ t

/-- **Zero spatial aliasing of the Kaiser–Bessel history potential on `compBox = [-1, 1]^3`.** -/
theorem kbHistoryPotential_aliasing_eq_zero (b δ : ℝ) {A dk : ℝ} (hA : 0 < A) (hdk_pos : 0 < dk)
    (hdk : dk ≤ 2 * Real.pi / (A + 2)) {M : ℕ} {y : Fin M → Space3}
    (hy : ∀ j : Fin M, y j ∈ compBox) (σ : Fin M → ℝ → ℝ) {x : Space3} (hx : x ∈ compBox)
    {m : Fin 3 → ℤ} (hm : m ≠ 0) (t : ℝ) :
    historyPotential (kbWindow b δ) A M y σ (x + latticeShift dk m) t = 0 :=
  historyPotential_aliasing_eq_zero hA hdk_pos hdk (fun _ hs ↦ kbWindow_of_nonpos hs) hy σ hx hm t

/-! ### Periodization on `UnitAddTorus (Fin 3)`, exact Fourier coefficients, and $L^2(B)$ limit -/

/-- Spatial periodization $\sum_{m \in \mathbb{Z}^3} u_h(x + (2\pi / \Delta k) m, t)$ of the
history potential with period $P = 2\pi / \Delta k$ along each coordinate axis. -/
def historyPeriodization (φ : ℝ → ℝ) (A dk : ℝ) (M : ℕ) (y : Fin M → Space3)
    (σ : Fin M → ℝ → ℝ) (x : Space3) (t : ℝ) : ℝ :=
  ∑' m : Fin 3 → ℤ, historyPotential φ A M y σ (x + latticeShift dk m) t

/-- Definitional unfolding of `historyPeriodization`. -/
theorem historyPeriodization_def (φ : ℝ → ℝ) (A dk : ℝ) (M : ℕ) (y : Fin M → Space3)
    (σ : Fin M → ℝ → ℝ) (x : Space3) (t : ℝ) :
    historyPeriodization φ A dk M y σ x t =
      ∑' m : Fin 3 → ℤ, historyPotential φ A M y σ (x + latticeShift dk m) t := by rfl

private lemma exists_finset_historyPeriodization_vanish {φ : ℝ → ℝ} {A dk : ℝ} (hA : 0 < A)
    (hdk_pos : 0 < dk) (hφ0 : ∀ s ≤ 0, φ s = 0) {M : ℕ} {y : Fin M → Space3}
    (hy : ∀ j : Fin M, y j ∈ compBox) (σ : Fin M → ℝ → ℝ) (t : ℝ) (R : ℝ) :
    ∃ T : Finset (Fin 3 → ℤ), ∀ x ∈ Metric.closedBall (0 : Space3) R, ∀ m ∉ T,
      historyPotential φ A M y σ (x + latticeShift dk m) t = 0 := by
  let P : ℝ := 2 * Real.pi / dk
  have hP_pos : 0 < P := div_pos Real.two_pi_pos hdk_pos
  let N : ℕ := ⌊(A + 1 + R) / P⌋₊
  refine ⟨Fintype.piFinset fun _ : Fin 3 ↦ Finset.Icc (-(N : ℤ)) (N : ℤ), fun x hx m hm ↦ ?_⟩
  by_contra hne
  have hsupp := support_historyPotential_subset_openBox hA hφ0 hy σ t (Function.mem_support.mpr hne)
  rw [mem_closedBall_zero_iff] at hx
  refine hm (Fintype.mem_piFinset.mpr fun i ↦ ?_)
  have hopen : |x i + P * (m i : ℝ)| < A + 1 := by
    simpa [P] using (mem_historySupportOpenBox_iff.mp hsupp) i
  have hxi : |x i| ≤ R :=
    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i : |x i| ≤ ‖x‖).trans hx
  have hPm : P * |(m i : ℝ)| ≤ A + 1 + R := by
    have htri : |P * (m i : ℝ)| - |x i| ≤ |x i + P * (m i : ℝ)| := by
      simpa [abs_neg, sub_neg_eq_add, add_comm] using abs_sub_abs_le_abs_sub (P * (m i : ℝ)) (-x i)
    rw [abs_mul, abs_of_pos hP_pos] at htri; linarith
  exact int_mem_Icc_natFloor_of_abs_le ((le_div_iff₀' hP_pos).mpr hPm)

/-- Pointwise summability of the periodization series defining `historyPeriodization`. -/
theorem summable_historyPeriodization {φ : ℝ → ℝ} {A dk : ℝ} (hA : 0 < A) (hdk_pos : 0 < dk)
    (hφ0 : ∀ s ≤ 0, φ s = 0) {M : ℕ} {y : Fin M → Space3} (hy : ∀ j : Fin M, y j ∈ compBox)
    (σ : Fin M → ℝ → ℝ) (x : Space3) (t : ℝ) :
    Summable fun m : Fin 3 → ℤ ↦ historyPotential φ A M y σ (x + latticeShift dk m) t := by
  obtain ⟨T, hT⟩ := exists_finset_historyPeriodization_vanish hA hdk_pos hφ0 hy σ t ‖x‖
  exact summable_of_ne_finset_zero fun m hm ↦ hT x (by simp) m hm

/-- Global spatial continuity of `x ↦ historyPeriodization φ A dk M y σ x t` on $\mathbb{R}^3$. -/
theorem continuous_historyPeriodization {φ : ℝ → ℝ} {A dk : ℝ} (hA : 0 < A) (hdk_pos : 0 < dk)
    (hφ_cont : Continuous φ) (hφ0 : ∀ s ≤ 0, φ s = 0)
    (hφ_deriv : HasDerivWithinAt φ (derivWithin φ (Set.Ici 0) 0) (Set.Ici 0) 0)
    {M : ℕ} {y : Fin M → Space3} (hy : ∀ j : Fin M, y j ∈ compBox) {σ : Fin M → ℝ → ℝ}
    (hσ : ∀ j : Fin M, Continuous (σ j)) (t : ℝ) :
    Continuous fun x : Space3 ↦ historyPeriodization φ A dk M y σ x t := by
  rw [continuous_iff_continuousAt]; intro x₀
  obtain ⟨T, hT⟩ := exists_finset_historyPeriodization_vanish hA hdk_pos hφ0 hy σ t (‖x₀‖ + 1)
  have hcont_uh := continuous_historyPotential hφ_cont (hφ0 0 le_rfl) hφ_deriv A y hσ t
  have hcont_sum : Continuous fun x : Space3 ↦
      ∑ m ∈ T, historyPotential φ A M y σ (x + latticeShift dk m) t :=
    continuous_sum_finset T fun _ _ ↦ hcont_uh.comp (continuous_id.add continuous_const)
  refine hcont_sum.continuousAt.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds x₀ zero_lt_one] with x hx
  have hx_ball : x ∈ Metric.closedBall (0 : Space3) (‖x₀‖ + 1) := by
    rw [mem_closedBall_zero_iff]; rw [Metric.mem_ball, dist_eq_norm] at hx
    linarith [norm_sub_norm_le x x₀]
  rw [historyPeriodization_def]
  exact tsum_eq_sum fun m hm ↦ hT x hx_ball m hm

/-- Global spatial continuity of the periodized Kaiser–Bessel history potential. -/
theorem continuous_kbHistoryPeriodization (b : ℝ) {δ A dk : ℝ} (hδ : 0 < δ) (hA : 0 < A)
    (hdk_pos : 0 < dk) {M : ℕ} {y : Fin M → Space3} (hy : ∀ j : Fin M, y j ∈ compBox)
    {σ : Fin M → ℝ → ℝ} (hσ : ∀ j : Fin M, Continuous (σ j)) (t : ℝ) :
    Continuous fun x : Space3 ↦ historyPeriodization (kbWindow b δ) A dk M y σ x t :=
  continuous_historyPeriodization hA hdk_pos (continuous_kbWindow b δ)
    (fun _ hs ↦ kbWindow_of_nonpos hs)
    ((derivWithin_kbWindow_zero hδ).symm ▸ hasDerivWithinAt_kbWindow_zero hδ) hy hσ t

/-- Spatial periodicity of `historyPeriodization` under every lattice shift $(2\pi/\Delta k)m$. -/
theorem historyPeriodization_periodic (φ : ℝ → ℝ) (A dk : ℝ) (M : ℕ) (y : Fin M → Space3)
    (σ : Fin M → ℝ → ℝ) (x : Space3) (m : Fin 3 → ℤ) (t : ℝ) :
    historyPeriodization φ A dk M y σ (x + latticeShift dk m) t =
      historyPeriodization φ A dk M y σ x t := by
  simp only [historyPeriodization_def, add_assoc, ← latticeShift_add]
  exact (Equiv.addLeft m).tsum_eq fun n ↦ historyPotential φ A M y σ (x + latticeShift dk n) t

/-- **Zero aliasing identity on `compBox = [-1, 1]^3`.** When $A > 0$ and
$0 < \Delta k \le 2\pi / (A + 2)$, `historyPeriodization` agrees identically with
`historyPotential` on $[-1, 1]^3$. -/
theorem historyPeriodization_eq_historyPotential_on_compBox {φ : ℝ → ℝ} {A dk : ℝ} (hA : 0 < A)
    (hdk_pos : 0 < dk) (hdk : dk ≤ 2 * Real.pi / (A + 2)) (hφ0 : ∀ s ≤ 0, φ s = 0) {M : ℕ}
    {y : Fin M → Space3} (hy : ∀ j : Fin M, y j ∈ compBox) (σ : Fin M → ℝ → ℝ)
    {x : Space3} (hx : x ∈ compBox) (t : ℝ) :
    historyPeriodization φ A dk M y σ x t = historyPotential φ A M y σ x t := by
  rw [historyPeriodization_def, tsum_eq_single 0
    (fun m hm ↦ historyPotential_aliasing_eq_zero hA hdk_pos hdk hφ0 hy σ hx hm t)]
  simp

/-- **Zero aliasing identity on `compBox` for the Kaiser–Bessel history potential.** -/
theorem kbHistoryPeriodization_eq_kbHistoryPotential_on_compBox (b δ : ℝ) {A dk : ℝ} (hA : 0 < A)
    (hdk_pos : 0 < dk) (hdk : dk ≤ 2 * Real.pi / (A + 2)) {M : ℕ} {y : Fin M → Space3}
    (hy : ∀ j : Fin M, y j ∈ compBox) (σ : Fin M → ℝ → ℝ) {x : Space3} (hx : x ∈ compBox)
    (t : ℝ) :
    historyPeriodization (kbWindow b δ) A dk M y σ x t =
      historyPotential (kbWindow b δ) A M y σ x t :=
  historyPeriodization_eq_historyPotential_on_compBox hA hdk_pos hdk
    (fun _ hs ↦ kbWindow_of_nonpos hs) hy σ hx t

/-- Complex-valued descent of $z \mapsto u_h^{\mathrm{per}}((2\pi / \Delta k) z, t)$ to the unit
three-torus `UnitAddTorus (Fin 3) = (ℝ / ℤ)^3`. -/
def historyTorusLift (φ : ℝ → ℝ) (A dk : ℝ) (M : ℕ) (y : Fin M → Space3)
    (σ : Fin M → ℝ → ℝ) (t : ℝ) (w : UnitAddTorus (Fin 3)) : ℂ :=
  (historyPeriodization φ A dk M y σ
    ((EuclideanSpace.equiv (Fin 3) ℝ).symm fun i ↦ (2 * Real.pi / dk) * (w i).out) t : ℂ)

/-- Definitional unfolding of `historyTorusLift`. -/
theorem historyTorusLift_def (φ : ℝ → ℝ) (A dk : ℝ) (M : ℕ) (y : Fin M → Space3)
    (σ : Fin M → ℝ → ℝ) (t : ℝ) (w : UnitAddTorus (Fin 3)) :
    historyTorusLift φ A dk M y σ t w =
      (historyPeriodization φ A dk M y σ
        ((EuclideanSpace.equiv (Fin 3) ℝ).symm fun i ↦ (2 * Real.pi / dk) * (w i).out) t : ℂ) := by
  unfold historyTorusLift
  rfl

/-- Evaluation of `historyTorusLift` on the quotient projection of $z \in \mathbb{R}^3$. -/
@[simp]
theorem historyTorusLift_coe (φ : ℝ → ℝ) (A dk : ℝ) (M : ℕ) (y : Fin M → Space3)
    (σ : Fin M → ℝ → ℝ) (t : ℝ) (z : Fin 3 → ℝ) :
    historyTorusLift φ A dk M y σ t (fun i ↦ (z i : UnitAddCircle)) =
      (historyPeriodization φ A dk M y σ
        ((EuclideanSpace.equiv (Fin 3) ℝ).symm fun i ↦ (2 * Real.pi / dk) * z i) t : ℂ) := by
  have heq : ((fun i : Fin 3 ↦ (((z i : UnitAddCircle).out : ℝ) : UnitAddCircle)) :
      UnitAddTorus (Fin 3)) = fun i ↦ (z i : UnitAddCircle) :=
    funext fun i ↦ Quotient.out_eq (z i : UnitAddCircle)
  obtain ⟨m, hm⟩ := TauCeti.UnitAddTorus.coe_eq_coe_iff.mp heq
  have hshift : ((EuclideanSpace.equiv (Fin 3) ℝ).symm fun i ↦ (2 * Real.pi / dk) * z i) =
      ((EuclideanSpace.equiv (Fin 3) ℝ).symm fun i ↦
        (2 * Real.pi / dk) * (z i : UnitAddCircle).out) + latticeShift dk m := by
    ext i
    have hmi : z i = (z i : UnitAddCircle).out + (m i : ℝ) := by
      simpa [Pi.add_apply] using congr_fun hm i
    change (2 * Real.pi / dk) * z i =
      (2 * Real.pi / dk) * (z i : UnitAddCircle).out + (2 * Real.pi / dk) * (m i : ℝ)
    conv_lhs => rw [hmi]
    ring
  rw [historyTorusLift_def, hshift, historyPeriodization_periodic]

/-- Continuity of `historyTorusLift` on `UnitAddTorus (Fin 3)`. -/
theorem continuous_historyTorusLift {φ : ℝ → ℝ} {A dk : ℝ} (hA : 0 < A) (hdk_pos : 0 < dk)
    (hφ_cont : Continuous φ) (hφ0 : ∀ s ≤ 0, φ s = 0)
    (hφ_deriv : HasDerivWithinAt φ (derivWithin φ (Set.Ici 0) 0) (Set.Ici 0) 0)
    {M : ℕ} {y : Fin M → Space3} (hy : ∀ j : Fin M, y j ∈ compBox) {σ : Fin M → ℝ → ℝ}
    (hσ : ∀ j : Fin M, Continuous (σ j)) (t : ℝ) :
    Continuous (historyTorusLift φ A dk M y σ t) := by
  let G : (Fin 3 → ℝ) → ℂ := fun z ↦
    (historyPeriodization φ A dk M y σ
      ((EuclideanSpace.equiv (Fin 3) ℝ).symm fun i ↦ (2 * Real.pi / dk) * z i) t : ℂ)
  have hG_cont : Continuous G :=
    Complex.continuous_ofReal.comp
      ((continuous_historyPeriodization hA hdk_pos hφ_cont hφ0 hφ_deriv hy hσ t).comp
        ((EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp
          (continuous_pi fun i ↦ continuous_const.mul (continuous_apply i))))
  have hG_per : ∀ m : Fin 3 → ℤ, Function.Periodic G fun i ↦ (m i : ℝ) := fun m z ↦ by
    have hshift : ((EuclideanSpace.equiv (Fin 3) ℝ).symm fun i ↦
          (2 * Real.pi / dk) * (z i + (m i : ℝ))) =
        ((EuclideanSpace.equiv (Fin 3) ℝ).symm fun i ↦ (2 * Real.pi / dk) * z i) +
          latticeShift dk m := by
      ext i
      change (2 * Real.pi / dk) * (z i + (m i : ℝ)) =
        (2 * Real.pi / dk) * z i + (2 * Real.pi / dk) * (m i : ℝ)
      ring
    simp only [G, Pi.add_apply, hshift, historyPeriodization_periodic]
  obtain ⟨g, hg_cont, hg_eq⟩ := TauCeti.UnitAddTorus.exists_continuous_comp_coe_eq hG_cont hG_per
  have hfun : historyTorusLift φ A dk M y σ t = g := funext fun w ↦ by
    obtain ⟨z, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe w
    rw [historyTorusLift_coe]; exact (hg_eq z).symm
  exact hfun ▸ hg_cont

private lemma mFourier_scale_eq_cexp_inner {dk : ℝ} (hdk : dk ≠ 0) (n : Fin 3 → ℤ)
    (z : Fin 3 → ℝ) :
    mFourier n (fun i ↦ (z i : UnitAddCircle)) =
      Complex.exp (Complex.I *
        (⟪freqGridPoint dk n,
          (EuclideanSpace.equiv (Fin 3) ℝ).symm fun i ↦ (2 * Real.pi / dk) * z i⟫_ℝ : ℂ)) := by
  rw [TauCeti.UnitAddTorus.mFourier_coe_apply]
  congr 1
  rw [PiLp.inner_apply, Complex.ofReal_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdkC : (dk : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdk
  change 2 * (Real.pi : ℂ) * Complex.I * ((n i : ℂ) * (z i : ℂ)) =
    Complex.I * ((((2 * Real.pi / dk) * z i) * (dk * (n i : ℝ)) : ℝ) : ℂ)
  push_cast; field_simp [hdkC]

private lemma mFourier_neg_coord_eq_cexp_neg_inner {dk : ℝ} (hdk : dk ≠ 0) (n : Fin 3 → ℤ)
    (x : Space3) :
    mFourier (-n) (fun i : Fin 3 ↦ (((dk / (2 * Real.pi)) * x i : ℝ) : UnitAddCircle)) =
      Complex.exp (-Complex.I * (⟪freqGridPoint dk n, x⟫_ℝ : ℂ)) := by
  have h := mFourier_scale_eq_cexp_inner hdk (-n) (fun i ↦ (dk / (2 * Real.pi)) * x i)
  have hx : ((EuclideanSpace.equiv (Fin 3) ℝ).symm fun i : Fin 3 ↦
      (2 * Real.pi / dk) * ((dk / (2 * Real.pi)) * x i)) = x := by
    ext i; change (2 * Real.pi / dk) * ((dk / (2 * Real.pi)) * x i) = x i
    field_simp [hdk, Real.pi_ne_zero]
  rw [h, hx, freqGridPoint_neg, inner_neg_left, Complex.ofReal_neg, mul_neg, neg_mul]

/-- **Exact torus Fourier coefficients of `historyTorusLift`.** For every $n \in \mathbb{Z}^3$,
the $(-n)$-th Fourier coefficient of `historyTorusLift φ A dk M y σ t` on `UnitAddTorus (Fin 3)`
equals $(\Delta k / (2\pi))^3\,\alpha(n \Delta k, t)$. -/
theorem mFourierCoeff_historyTorusLift_neg {φ : ℝ → ℝ} {A dk : ℝ} (hA : 0 < A) (hdk_pos : 0 < dk)
    (hφ_cont : Continuous φ) (hφ0 : ∀ s ≤ 0, φ s = 0)
    (hφ_deriv : HasDerivWithinAt φ (derivWithin φ (Set.Ici 0) 0) (Set.Ici 0) 0)
    {M : ℕ} {y : Fin M → Space3} (hy : ∀ j : Fin M, y j ∈ compBox) {σ : Fin M → ℝ → ℝ}
    (hσ : ∀ j : Fin M, Continuous (σ j)) (n : Fin 3 → ℤ) (t : ℝ) :
    mFourierCoeff (historyTorusLift φ A dk M y σ t) (-n) =
      ((dk / (2 * Real.pi) : ℝ) : ℂ) ^ 3 *
        historyFourierCoeff φ A M y σ (freqGridPoint dk n) t := by
  let P : ℝ := 2 * Real.pi / dk
  have hP_pos : 0 < P := div_pos Real.two_pi_pos hdk_pos
  let b := Pi.basisFun ℝ (Fin 3)
  let D : Set (Fin 3 → ℝ) := ZSpan.fundamentalDomain b
  have hD_meas : MeasurableSet D := ZSpan.fundamentalDomain_measurableSet b
  have hcube_ae : {z : Fin 3 → ℝ | ∀ i : Fin 3, z i ∈ Set.Ioc ((0 : Fin 3 → ℝ) i)
      ((0 : Fin 3 → ℝ) i + 1)} =ᵐ[volume] D := by
    have hae := (Measure.univ_pi_Ioc_ae_eq_Icc (μ := fun _ : Fin 3 ↦ (volume : Measure ℝ))
      (f := 0) (g := 1)).trans (Measure.univ_pi_Ico_ae_eq_Icc (f := 0) (g := 1)).symm
    have hset : (Set.univ.pi fun _ : Fin 3 ↦ Set.Ico (0 : ℝ) 1) = D := by
      ext z; simp [D, b, ZSpan.mem_fundamentalDomain]
    rw [volume_pi, ← hset]; simpa [Set.pi] using hae
  let scaleVec : (Fin 3 → ℝ) → Space3 := fun z ↦
    (EuclideanSpace.equiv (Fin 3) ℝ).symm fun i ↦ P * z i
  let H : Space3 → ℂ := fun x ↦
    (historyPotential φ A M y σ x t : ℂ) *
      Complex.exp (Complex.I * (⟪freqGridPoint dk n, x⟫_ℝ : ℂ))
  let F : (Fin 3 → ℝ) → ℂ := fun z ↦ H (scaleVec z)
  have hH_cont : Continuous H :=
    (Complex.continuous_ofReal.comp
      (continuous_historyPotential hφ_cont (hφ0 0 le_rfl) hφ_deriv A y hσ t)).mul
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id))))
  have hH_supp : HasCompactSupport H :=
    (HasCompactSupport.comp_left (hasCompactSupport_historyPotential hA hφ0 M y σ t)
      Complex.ofReal_zero).mul_right
  have hF_cont : Continuous F :=
    hH_cont.comp ((EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp
      (continuous_pi fun i ↦ continuous_const.mul (continuous_apply i)))
  have hF_int : Integrable F volume := by
    obtain ⟨R₀, hR₀⟩ := hH_supp.isCompact.isBounded.subset_closedBall 0
    refine hF_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact
        (K := Metric.closedBall (0 : Fin 3 → ℝ) (max R₀ 0 / P))
        (isCompact_closedBall _ _) fun z hz ↦ ?_)
    rw [Function.mem_support] at hz
    have hle : ‖scaleVec z‖ ≤ max R₀ 0 :=
      (mem_closedBall_zero_iff.mp (hR₀ (subset_tsupport H (Function.mem_support.mpr hz)))).trans
        (le_max_left R₀ 0)
    rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg (div_nonneg (le_max_right R₀ 0) hP_pos.le)).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs, le_div_iff₀' hP_pos]
    have hci : |P * z i| ≤ ‖scaleVec z‖ := by
      simpa [scaleVec, Real.norm_eq_abs] using PiLp.norm_apply_le (scaleVec z) i
    rw [abs_mul, abs_of_pos hP_pos] at hci; exact hci.trans hle
  obtain ⟨T, hT⟩ := exists_finset_historyPeriodization_vanish hA hdk_pos hφ0 hy σ t (3 * P)
  have hD_bound : ∀ z ∈ D, scaleVec z ∈ Metric.closedBall (0 : Space3) (3 * P) := fun z hz ↦ by
    rw [mem_closedBall_zero_iff]
    have hsq : ‖scaleVec z‖ ^ 2 ≤ (3 * P) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have hcoord : ∀ i : Fin 3, (scaleVec z i) ^ 2 ≤ P ^ 2 := fun i ↦ by
        have hzi : z i ∈ Set.Ico (0 : ℝ) 1 := by
          simpa [D, b, ZSpan.mem_fundamentalDomain] using hz i
        exact pow_le_pow_left₀ (mul_nonneg hP_pos.le hzi.1)
          (mul_le_of_le_one_right hP_pos.le hzi.2.le) 2
      calc ∑ i : Fin 3, (scaleVec z i) ^ 2 ≤ ∑ _ : Fin 3, P ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ hcoord i
        _ = 3 * P ^ 2 := by norm_num
        _ ≤ (3 * P) ^ 2 := by nlinarith
    exact le_of_sq_le_sq hsq (by positivity)
  have hF_shift : ∀ (z : Fin 3 → ℝ) (m : Fin 3 → ℤ),
      F ((fun i ↦ (m i : ℝ)) + z) =
        mFourier n (fun i ↦ (z i : UnitAddCircle)) *
          (historyPotential φ A M y σ (scaleVec z + latticeShift dk m) t : ℂ) := fun z m ↦ by
    have hsc : scaleVec ((fun i ↦ (m i : ℝ)) + z) = scaleVec z + latticeShift dk m := by
      ext i; change P * ((m i : ℝ) + z i) = P * z i + (2 * Real.pi / dk) * (m i : ℝ)
      dsimp only [P]; ring
    have hper_char : mFourier n (fun i ↦ (((m i : ℝ) + z i : ℝ) : UnitAddCircle)) =
        mFourier n (fun i ↦ (z i : UnitAddCircle)) := by
      rw [show (fun i : Fin 3 ↦ (((m i : ℝ) + z i : ℝ) : UnitAddCircle)) =
        fun i ↦ (z i : UnitAddCircle) from
        TauCeti.UnitAddTorus.coe_eq_coe_iff.mpr ⟨-m, by ext i; simp [add_comm]⟩]
    have hchar := mFourier_scale_eq_cexp_inner hdk_pos.ne' n ((fun i ↦ (m i : ℝ)) + z)
    simp only [Pi.add_apply] at hchar; rw [hper_char] at hchar
    change H (scaleVec ((fun i ↦ (m i : ℝ)) + z)) = _; dsimp only [H]
    have hchar' : Complex.exp (Complex.I *
          (⟪freqGridPoint dk n, scaleVec ((fun i ↦ (m i : ℝ)) + z)⟫_ℝ : ℂ)) =
        mFourier n (fun i ↦ (z i : UnitAddCircle)) := hchar.symm
    rw [hchar', hsc, mul_comm]
  let eLat : (Fin 3 → ℤ) ≃ (Submodule.span ℤ (Set.range b)).toAddSubgroup :=
    ((b.restrictScalars ℤ).equivFun.symm.toEquiv).trans
      (Equiv.refl (Submodule.span ℤ (Set.range b)))
  have : Countable (Submodule.span ℤ (Set.range b)).toAddSubgroup := eLat.symm.injective.countable
  have heLat_val : ∀ m : Fin 3 → ℤ, ((eLat m : (Submodule.span ℤ (Set.range b)).toAddSubgroup) :
      Fin 3 → ℝ) = fun i ↦ (m i : ℝ) := fun m ↦ by
    ext i; change ((b.restrictScalars ℤ).equivFun.symm m : Fin 3 → ℝ) i = (m i : ℝ)
    rw [Module.Basis.equivFun_symm_apply, Submodule.coe_sum, Finset.sum_apply]
    simp [b, zsmul_eq_mul, Pi.single_apply]
  have hcoeff_eq_intF : mFourierCoeff (historyTorusLift φ A dk M y σ t) (-n) =
      ∫ z : Fin 3 → ℝ, F z := by
    rw [mFourierCoeff_eq_integral _ (-n) 0, neg_neg, setIntegral_congr_set hcube_ae]
    have hsum_on_D : ∫ z in D, mFourier n (fun i ↦ (z i : UnitAddCircle)) •
          historyTorusLift φ A dk M y σ t (fun i ↦ (z i : UnitAddCircle)) =
        ∫ z in D, ∑ m ∈ T, F ((fun i ↦ (m i : ℝ)) + z) := by
      refine setIntegral_congr_fun hD_meas fun z hz ↦ ?_
      rw [smul_eq_mul, historyTorusLift_coe]
      change mFourier n (fun i ↦ (z i : UnitAddCircle)) *
          (historyPeriodization φ A dk M y σ (scaleVec z) t : ℂ) =
        ∑ m ∈ T, F ((fun i ↦ (m i : ℝ)) + z)
      rw [historyPeriodization_def, tsum_eq_sum fun m hm ↦ hT (scaleVec z) (hD_bound z hz) m hm,
        Complex.ofReal_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ (hF_shift z m).symm
    have hD_sub : D ⊆ Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) 1 := fun z hz i _ ↦ by
      have hzi : z i ∈ Set.Ico (0 : ℝ) 1 := by simpa [D, b, ZSpan.mem_fundamentalDomain] using hz i
      exact ⟨hzi.1, hzi.2.le⟩
    have hterm_int : ∀ m ∈ T, Integrable (fun z ↦ F ((fun i ↦ (m i : ℝ)) + z))
        (volume.restrict D) := fun m _ ↦
      ((hF_cont.comp (continuous_const.add continuous_id)).continuousOn.integrableOn_compact
        (isCompact_univ_pi fun _ ↦ isCompact_Icc)).mono_set hD_sub
    have hvanish_int : ∀ m ∉ T, ∫ z in D, F ((fun i ↦ (m i : ℝ)) + z) = 0 := fun m hm ↦
      setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ by
        rw [hF_shift z m, hT (scaleVec z) (hD_bound z hz) m hm, Complex.ofReal_zero, mul_zero]
    have htsum_D : (∑ m ∈ T, ∫ z in D, F ((fun i ↦ (m i : ℝ)) + z)) =
        ∑' m : Fin 3 → ℤ, ∫ z in D, F ((fun i ↦ (m i : ℝ)) + z) :=
      (tsum_eq_sum hvanish_int).symm
    rw [hsum_on_D, integral_sum_finset T hterm_int, htsum_D,
      (ZSpan.isAddFundamentalDomain' b volume).integral_eq_tsum'' F hF_int, ← eLat.tsum_eq]
    congr 1 with m
    exact setIntegral_congr_fun hD_meas fun _ _ ↦ by simp [AddSubgroup.vadd_def, heLat_val m]
  have hintF_eq : ∫ z : Fin 3 → ℝ, F z =
      ((dk / (2 * Real.pi) : ℝ) : ℂ) ^ 3 *
        historyFourierCoeff φ A M y σ (freqGridPoint dk n) t := by
    let G_lp : Space3 → ℂ := fun x ↦ H (P • x)
    have htoLp : ∫ z : Fin 3 → ℝ, F z = ∫ x : Space3, H (P • x) :=
      (PiLp.volume_preserving_toLp (Fin 3)).integral_comp
        (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding G_lp
    rw [htoLp, Measure.integral_comp_smul_of_nonneg volume H P (hR := hP_pos.le),
      finrank_euclideanSpace_fin, Complex.real_smul,
      spatialFourier_historyPotential_eq_historyFourierCoeff hA hφ_cont hφ0 hφ_deriv y hσ
        (freqGridPoint dk n) t]
    congr 1
    have hinv : (P ^ 3)⁻¹ = (dk / (2 * Real.pi)) ^ 3 := by
      dsimp only [P]; field_simp [hdk_pos.ne', Real.pi_ne_zero]
    rw [hinv, Complex.ofReal_pow]
  exact hcoeff_eq_intF.trans hintF_eq

/-- **Exact torus Fourier coefficients of the Kaiser–Bessel periodized history potential.** -/
theorem mFourierCoeff_kbHistoryTorusLift_neg (b : ℝ) {δ A dk : ℝ} (hδ : 0 < δ) (hA : 0 < A)
    (hdk_pos : 0 < dk) {M : ℕ} {y : Fin M → Space3} (hy : ∀ j : Fin M, y j ∈ compBox)
    {σ : Fin M → ℝ → ℝ} (hσ : ∀ j : Fin M, Continuous (σ j)) (n : Fin 3 → ℤ) (t : ℝ) :
    mFourierCoeff (historyTorusLift (kbWindow b δ) A dk M y σ t) (-n) =
      ((dk / (2 * Real.pi) : ℝ) : ℂ) ^ 3 *
        historyFourierCoeff (kbWindow b δ) A M y σ (freqGridPoint dk n) t :=
  mFourierCoeff_historyTorusLift_neg hA hdk_pos (continuous_kbWindow b δ)
    (fun _ hs ↦ kbWindow_of_nonpos hs)
    ((derivWithin_kbWindow_zero hδ).symm ▸ hasDerivWithinAt_kbWindow_zero hδ) hy hσ n t

/-- **Parseval identity for `historyFourierCoeff` on the 3D wavenumber lattice.** -/
theorem hasSum_sq_norm_historyFourierCoeff_eq_torusIntegral {φ : ℝ → ℝ} {A dk : ℝ} (hA : 0 < A)
    (hdk_pos : 0 < dk) (hφ_cont : Continuous φ) (hφ0 : ∀ s ≤ 0, φ s = 0)
    (hφ_deriv : HasDerivWithinAt φ (derivWithin φ (Set.Ici 0) 0) (Set.Ici 0) 0)
    {M : ℕ} {y : Fin M → Space3} (hy : ∀ j : Fin M, y j ∈ compBox) {σ : Fin M → ℝ → ℝ}
    (hσ : ∀ j : Fin M, Continuous (σ j)) (t : ℝ) :
    HasSum
      (fun n : Fin 3 → ℤ ↦
        (dk / (2 * Real.pi)) ^ 6 * ‖historyFourierCoeff φ A M y σ (freqGridPoint dk n) t‖ ^ 2)
      (∫ w : UnitAddTorus (Fin 3), ‖historyTorusLift φ A dk M y σ t w‖ ^ 2) := by
  let μT : Measure (UnitAddTorus (Fin 3)) := Measure.pi fun _ ↦ AddCircle.haarAddCircle
  let f_cont : C(UnitAddTorus (Fin 3), ℂ) :=
    ⟨historyTorusLift φ A dk M y σ t,
      continuous_historyTorusLift hA hdk_pos hφ_cont hφ0 hφ_deriv hy hσ t⟩
  let f_L2 : Lp ℂ 2 μT := f_cont.toLp 2 μT ℂ
  have hparseval := UnitAddTorus.hasSum_sq_mFourierCoeff f_L2
  change HasSum (fun i ↦ ‖mFourierCoeff f_L2 i‖ ^ 2) (∫ w, ‖f_L2 w‖ ^ 2 ∂μT) at hparseval
  have hint_eq : (∫ w, ‖f_L2 w‖ ^ 2 ∂μT) =
      ∫ w : UnitAddTorus (Fin 3), ‖historyTorusLift φ A dk M y σ t w‖ ^ 2 := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
    refine integral_congr_ae ?_
    filter_upwards [f_cont.coeFn_toAEEqFun μT] with w hw
    exact congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) hw
  rw [hint_eq, ← (Equiv.neg (Fin 3 → ℤ)).hasSum_iff] at hparseval
  refine hparseval.congr_fun fun n ↦ ?_
  simp only [Function.comp_apply, Equiv.neg_apply]
  have htoLp_eq : mFourierCoeff f_L2 (-n) = mFourierCoeff f_cont (-n) :=
    UnitAddTorus.mFourierCoeff_toLp f_cont (-n)
  rw [htoLp_eq]
  change _ = ‖mFourierCoeff (historyTorusLift φ A dk M y σ t) (-n)‖ ^ 2
  rw [mFourierCoeff_historyTorusLift_neg hA hdk_pos hφ_cont hφ0 hφ_deriv hy hσ n t,
    norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg hdk_pos.le Real.two_pi_pos.le), mul_pow, ← pow_mul]

/-- **Discrete $\ell^2(\mathbb{Z}^3)$ summability of `historyFourierCoeff` on any positive step
grid.** -/
theorem summable_sq_norm_historyFourierCoeff {φ : ℝ → ℝ} {A dk : ℝ} (hA : 0 < A)
    (hdk_pos : 0 < dk) (hφ_cont : Continuous φ) (hφ0 : ∀ s ≤ 0, φ s = 0)
    (hφ_deriv : HasDerivWithinAt φ (derivWithin φ (Set.Ici 0) 0) (Set.Ici 0) 0)
    {M : ℕ} {y : Fin M → Space3} (hy : ∀ j : Fin M, y j ∈ compBox) {σ : Fin M → ℝ → ℝ}
    (hσ : ∀ j : Fin M, Continuous (σ j)) (t : ℝ) :
    Summable fun n : Fin 3 → ℤ ↦ ‖historyFourierCoeff φ A M y σ (freqGridPoint dk n) t‖ ^ 2 := by
  have hc : (dk / (2 * Real.pi)) ^ 6 ≠ 0 := pow_ne_zero 6 (div_pos hdk_pos Real.two_pi_pos).ne'
  have hs := (hasSum_sq_norm_historyFourierCoeff_eq_torusIntegral hA hdk_pos hφ_cont hφ0
    hφ_deriv hy hσ t).summable
  exact (hs.mul_left ((dk / (2 * Real.pi)) ^ 6)⁻¹).congr fun _ ↦ inv_mul_cancel_left₀ hc _

/-- **Discrete $\ell^2(\mathbb{Z}^3)$ summability of the Kaiser–Bessel history Fourier
coefficients.** -/
theorem summable_sq_norm_kbHistoryFourierCoeff (b : ℝ) {δ A dk : ℝ} (hδ : 0 < δ) (hA : 0 < A)
    (hdk_pos : 0 < dk) {M : ℕ} {y : Fin M → Space3} (hy : ∀ j : Fin M, y j ∈ compBox)
    {σ : Fin M → ℝ → ℝ} (hσ : ∀ j : Fin M, Continuous (σ j)) (t : ℝ) :
    Summable fun n : Fin 3 → ℤ ↦
      ‖historyFourierCoeff (kbWindow b δ) A M y σ (freqGridPoint dk n) t‖ ^ 2 :=
  summable_sq_norm_historyFourierCoeff hA hdk_pos (continuous_kbWindow b δ)
    (fun _ hs ↦ kbWindow_of_nonpos hs)
    ((derivWithin_kbWindow_zero hδ).symm ▸ hasDerivWithinAt_kbWindow_zero hδ) hy hσ t

/-- **$L^2(\mathrm{compBox})$ convergence of the ball-truncated 3D trapezoidal sum.** Whenever
$A > 0$, $0 < \Delta k \le 2\pi / (A + 2)$, $y_j \in [-1, 1]^3$, $\sigma_j$ are continuous, and
$\phi$ is continuous with $\phi|_{(-\infty, 0]} = 0$ and a right derivative at $0$,
$\int_{[-1, 1]^3} \|\mathrm{truncatedHistorySum}(K, x, t) - u_h(x, t)\|^2\,dx \to 0$ as
$K \to \infty$. -/
theorem tendsto_l2_compBox_truncatedHistorySum {φ : ℝ → ℝ} {A dk : ℝ} (hA : 0 < A)
    (hdk_pos : 0 < dk) (hdk : dk ≤ 2 * Real.pi / (A + 2)) (hφ_cont : Continuous φ)
    (hφ0 : ∀ s ≤ 0, φ s = 0)
    (hφ_deriv : HasDerivWithinAt φ (derivWithin φ (Set.Ici 0) 0) (Set.Ici 0) 0)
    {M : ℕ} {y : Fin M → Space3} (hy : ∀ j : Fin M, y j ∈ compBox) {σ : Fin M → ℝ → ℝ}
    (hσ : ∀ j : Fin M, Continuous (σ j)) (t : ℝ) :
    Filter.Tendsto
      (fun K : ℝ ↦ ∫ x in compBox,
        ‖truncatedHistorySum φ A dk K M y σ x t - (historyPotential φ A M y σ x t : ℂ)‖ ^ 2)
      Filter.atTop (𝓝 0) := by
  let P : ℝ := 2 * Real.pi / dk
  have hP_pos : 0 < P := div_pos Real.two_pi_pos hdk_pos
  have hP_ge : A + 2 ≤ P := (le_div_iff₀' hdk_pos).mpr ((le_div_iff₀ (by linarith)).mp hdk)
  let μT : Measure (UnitAddTorus (Fin 3)) := Measure.pi fun _ ↦ AddCircle.haarAddCircle
  let f_cont : C(UnitAddTorus (Fin 3), ℂ) :=
    ⟨historyTorusLift φ A dk M y σ t,
      continuous_historyTorusLift hA hdk_pos hφ_cont hφ0 hφ_deriv hy hσ t⟩
  let f_L2 : Lp ℂ 2 μT := f_cont.toLp 2 μT ℂ
  let partialCont (K : ℝ) : C(UnitAddTorus (Fin 3), ℂ) :=
    ∑ m ∈ freqBallFinset dk K, mFourierCoeff f_cont m • mFourier m
  let errCont (K : ℝ) : C(UnitAddTorus (Fin 3), ℂ) := partialCont K - f_cont
  let a : Fin 3 → ℝ := fun _ ↦ -1 / 2
  let unitCube : Set (Fin 3 → ℝ) := {z | ∀ i : Fin 3, z i ∈ Set.Ioc (a i) (a i + 1)}
  have hL2_sum : Filter.Tendsto
      (fun K : ℝ ↦ ∑ m ∈ freqBallFinset dk K, mFourierCoeff f_L2 m • mFourierLp 2 m)
      Filter.atTop (𝓝 f_L2) :=
    (UnitAddTorus.hasSum_mFourier_series_L2 f_L2).comp (tendsto_freqBallFinset_atTop hdk_pos)
  have herr_toLp : ∀ K : ℝ, (errCont K).toLp 2 μT ℂ =
      (∑ m ∈ freqBallFinset dk K, mFourierCoeff f_L2 m • mFourierLp 2 m) - f_L2 := fun K ↦ by
    simp only [errCont, partialCont, map_sub, map_sum, map_smul]
    congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hcoeff : mFourierCoeff f_cont m = mFourierCoeff f_L2 m :=
      (UnitAddTorus.mFourierCoeff_toLp f_cont m).symm
    rw [hcoeff]; rfl
  have hnorm_sq_tendsto : Filter.Tendsto
      (fun K : ℝ ↦
        P ^ 3 * ∫ z : Fin 3 → ℝ in unitCube, ‖errCont K (fun i ↦ (z i : UnitAddCircle))‖ ^ 2)
      Filter.atTop (𝓝 0) := by
    have hsub : Filter.Tendsto (fun K : ℝ ↦ (errCont K).toLp 2 μT ℂ) Filter.atTop (𝓝 0) := by
      simp_rw [herr_toLp]
      simpa [sub_self] using hL2_sum.sub_const f_L2
    have ht0 : Filter.Tendsto (fun K : ℝ ↦ ‖(errCont K).toLp 2 μT ℂ‖ ^ 2) Filter.atTop (𝓝 0) := by
      have hc := (((continuous_pow 2).comp continuous_norm).tendsto 0).comp hsub
      simpa [Function.comp_def] using hc
    have hint_eq : ∀ K : ℝ,
        (∫ z : Fin 3 → ℝ in unitCube, ‖errCont K (fun i ↦ (z i : UnitAddCircle))‖ ^ 2) =
          ‖(errCont K).toLp 2 μT ℂ‖ ^ 2 := fun K ↦ by
      have hpre := UnitAddTorus.integral_preimage (fun w ↦ ‖errCont K w‖ ^ 2) a
      change (∫ w, ‖errCont K w‖ ^ 2 ∂μT) = _ at hpre
      rw [← hpre]
      let hL : Lp ℂ 2 μT := (errCont K).toLp 2 μT ℂ
      have h1 : ‖hL‖ ^ 2 = ∫ w, ‖hL w‖ ^ 2 ∂μT := by
        rw [← @RCLike.ofReal_inj ℂ, RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K,
          MeasureTheory.L2.inner_def]
        refine (integral_congr_ae (ae_of_all _ fun w ↦ ?_)).trans integral_ofReal
        rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_pow]
      rw [h1]
      refine integral_congr_ae ?_
      filter_upwards [(errCont K).coeFn_toAEEqFun μT] with w hw
      exact congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) hw.symm
    simp_rw [hint_eq]
    simpa using ht0.const_mul (P ^ 3)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hnorm_sq_tendsto
    (fun _ ↦ setIntegral_nonneg isCompact_compBox.measurableSet fun _ _ ↦ sq_nonneg _) fun K ↦ ?_
  let periodCube : Set Space3 := {x | ∀ i : Fin 3, x i ∈ Set.Ioc (-P / 2) (P / 2)}
  have herr_eval : ∀ x : Space3,
      errCont K (fun i ↦ (((dk / (2 * Real.pi)) * x i : ℝ) : UnitAddCircle)) =
        truncatedHistorySum φ A dk K M y σ x t -
          (historyPeriodization φ A dk M y σ x t : ℂ) := fun x ↦ by
    let w : UnitAddTorus (Fin 3) := fun i ↦ (((dk / (2 * Real.pi)) * x i : ℝ) : UnitAddCircle)
    have hsum_neg : ∑ m ∈ freqBallFinset dk K, mFourierCoeff f_cont m * mFourier m w =
        ∑ n ∈ freqBallFinset dk K, mFourierCoeff f_cont (-n) * mFourier (-n) w :=
      Finset.sum_equiv (Equiv.neg (Fin 3 → ℤ))
        (fun _ ↦ (neg_mem_freqBallFinset_iff hdk_pos).symm) fun _ _ ↦ by simp
    have hw_lift : f_cont w = (historyPeriodization φ A dk M y σ x t : ℂ) := by
      change historyTorusLift φ A dk M y σ t w = _
      rw [historyTorusLift_coe]; congr 2; ext i
      change (2 * Real.pi / dk) * ((dk / (2 * Real.pi)) * x i) = x i
      field_simp [hdk_pos.ne', Real.pi_ne_zero]
    simp only [errCont, partialCont, ContinuousMap.sub_apply, ContinuousMap.coe_sum,
      Finset.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
    change (∑ m ∈ freqBallFinset dk K, mFourierCoeff f_cont m * mFourier m w) - f_cont w = _
    rw [hsum_neg, hw_lift, truncatedHistorySum_def, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
    change mFourierCoeff (historyTorusLift φ A dk M y σ t) (-n) * mFourier (-n) w = _
    rw [mFourierCoeff_historyTorusLift_neg hA hdk_pos hφ_cont hφ0 hφ_deriv hy hσ n t,
      mFourier_neg_coord_eq_cexp_neg_inner hdk_pos.ne' n x, mul_assoc]
  let G : Space3 → ℝ := fun x ↦
    ‖truncatedHistorySum φ A dk K M y σ x t - (historyPeriodization φ A dk M y σ x t : ℂ)‖ ^ 2
  let lpUnitCube : Set Space3 := {x : Space3 | ∀ i : Fin 3, x i ∈ Set.Ioc (-1 / 2) (1 / 2)}
  have hpre_lp : (@WithLp.toLp 2 (Fin 3 → ℝ)) ⁻¹' lpUnitCube = unitCube := by
    ext z; simp only [Set.mem_preimage, lpUnitCube, unitCube, a, Set.mem_Ioc]; norm_num
  have hsmul_set : P • lpUnitCube = periodCube := by
    ext x; rw [Set.mem_smul_set_iff_inv_smul_mem₀ hP_pos.ne']
    simp only [lpUnitCube, periodCube, Set.mem_ofPred_eq, Set.mem_Ioc, PiLp.smul_apply, smul_eq_mul]
    refine forall_congr' fun i ↦ and_congr ?_ ?_
    · rw [show P⁻¹ * x i = x i / P by ring, lt_div_iff₀ hP_pos]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    · rw [show P⁻¹ * x i = x i / P by ring, div_le_iff₀ hP_pos]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have htoLp_int : ∫ z : Fin 3 → ℝ in unitCube,
        ‖errCont K (fun i ↦ (z i : UnitAddCircle))‖ ^ 2 = ∫ x in lpUnitCube, G (P • x) := by
    rw [← hpre_lp, ← (PiLp.volume_preserving_toLp (Fin 3)).setIntegral_preimage_emb
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding]
    have hu_eq : unitCube = Set.univ.pi fun i : Fin 3 ↦ Set.Ioc (a i) (a i + 1) := by
      ext; simp [unitCube]
    have hm : MeasurableSet ((@WithLp.toLp 2 (Fin 3 → ℝ)) ⁻¹' lpUnitCube) := by
      rw [hpre_lp, hu_eq]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
    refine setIntegral_congr_fun hm fun z _ ↦ ?_
    let xP : Space3 := P • WithLp.toLp 2 z
    have hzP : (fun i : Fin 3 ↦ (z i : UnitAddCircle)) =
        fun i ↦ (((dk / (2 * Real.pi)) * xP i : ℝ) : UnitAddCircle) := by
      ext i; congr 1; change z i = (dk / (2 * Real.pi)) * (P * z i)
      dsimp only [P]; field_simp [hdk_pos.ne', Real.pi_ne_zero]
    change ‖errCont K (fun i ↦ (z i : UnitAddCircle))‖ ^ 2 = G xP
    dsimp only [G]; rw [← herr_eval xP, hzP]
  rw [htoLp_int, Measure.setIntegral_comp_smul_of_pos volume G lpUnitCube hP_pos,
    finrank_euclideanSpace_fin, hsmul_set, smul_eq_mul,
    mul_inv_cancel_left₀ (pow_ne_zero 3 hP_pos.ne')]
  have hcomp_sub : compBox ⊆ periodCube := fun x hx i ↦
    ⟨by linarith [((mem_compBox_iff.mp hx) i).1], by linarith [((mem_compBox_iff.mp hx) i).2]⟩
  have hG_box : Set.EqOn G (fun x ↦ ‖truncatedHistorySum φ A dk K M y σ x t -
      (historyPotential φ A M y σ x t : ℂ)‖ ^ 2) compBox := fun x hx ↦ by
    dsimp only [G]
    rw [historyPeriodization_eq_historyPotential_on_compBox hA hdk_pos hdk hφ0 hy σ hx t]
  rw [← setIntegral_congr_fun isCompact_compBox.measurableSet hG_box]
  have hcont_trunc : Continuous fun x : Space3 ↦ truncatedHistorySum φ A dk K M y σ x t := by
    rw [funext (fun x ↦ truncatedHistorySum_def φ A dk K M y σ x t)]
    exact continuous_const.mul (continuous_sum_finset _ fun _ _ ↦ continuous_const.mul
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))))
  have hcont_G : Continuous G :=
    (continuous_pow 2).comp (continuous_norm.comp (hcont_trunc.sub
      (Complex.continuous_ofReal.comp
        (continuous_historyPeriodization hA hdk_pos hφ_cont hφ0 hφ_deriv hy hσ t))))
  have hperiod_sub : periodCube ⊆
      (WithLp.toLp 2 : (Fin 3 → ℝ) → Space3) ''
        (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-P / 2) (P / 2)) := fun x hx ↦
    ⟨x.ofLp, fun i _ ↦ ⟨(hx i).1.le, (hx i).2⟩, rfl⟩
  exact setIntegral_mono_set
    ((hcont_G.continuousOn.integrableOn_compact
      ((isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _))).mono_set
      hperiod_sub)
    (ae_of_all _ fun _ ↦ sq_nonneg _) hcomp_sub.eventuallySubset

/-- **Unconditional $L^2(\mathrm{compBox})$ convergence of the Kaiser–Bessel ball-truncated
history sum.** -/
theorem tendsto_l2_compBox_kbTruncatedHistorySum (b : ℝ) {δ A dk : ℝ} (hδ : 0 < δ) (hA : 0 < A)
    (hdk_pos : 0 < dk) (hdk : dk ≤ 2 * Real.pi / (A + 2)) {M : ℕ} {y : Fin M → Space3}
    (hy : ∀ j : Fin M, y j ∈ compBox) {σ : Fin M → ℝ → ℝ}
    (hσ : ∀ j : Fin M, Continuous (σ j)) (t : ℝ) :
    Filter.Tendsto
      (fun K : ℝ ↦ ∫ x in compBox,
        ‖truncatedHistorySum (kbWindow b δ) A dk K M y σ x t -
          (historyPotential (kbWindow b δ) A M y σ x t : ℂ)‖ ^ 2)
      Filter.atTop (𝓝 0) :=
  tendsto_l2_compBox_truncatedHistorySum hA hdk_pos hdk (continuous_kbWindow b δ)
    (fun _ hs ↦ kbWindow_of_nonpos hs)
    ((derivWithin_kbWindow_zero hδ).symm ▸ hasDerivWithinAt_kbWindow_zero hδ) hy hσ t

/-- **Combined $L^2(\mathrm{compBox})$ convergence of the Kaiser–Bessel local-plus-truncated-history
wave solver to the exact retarded potential.** -/
theorem tendsto_l2_compBox_kbLocal_add_kbTruncatedHistorySum {b δ A dk : ℝ} (hb : 0 < b)
    (hδ : 0 < δ) (hA_hor : truncationHorizon δ ≤ A) (hdk_pos : 0 < dk)
    (hdk : dk ≤ 2 * Real.pi / (A + 2)) {M : ℕ} {y : Fin M → Space3}
    (hy : ∀ j : Fin M, y j ∈ compBox) {σ : Fin M → ℝ → ℝ}
    (hσ : ∀ j : Fin M, Continuous (σ j)) (t : ℝ) :
    Filter.Tendsto
      (fun K : ℝ ↦ ∫ x in compBox,
        ‖(localPotential (kbWindow b δ) δ M y σ x t : ℂ) +
            truncatedHistorySum (kbWindow b δ) A dk K M y σ x t -
          (retardedPotential M y σ x t : ℂ)‖ ^ 2)
      Filter.atTop (𝓝 0) := by
  have hA_pos : 0 < A := by
    rw [truncationHorizon_def] at hA_hor
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  have hsrc_eq : {x : Space3 | ¬ ∀ j : Fin M, x ≠ y j} = ⋃ j : Fin M, ({y j} : Set Space3) := by
    ext x; simp [eq_comm]
  have hsrc_null : volume ({x : Space3 | ¬ ∀ j : Fin M, x ≠ y j}) = 0 := by
    rw [hsrc_eq]; exact measure_iUnion_null fun j ↦ measure_singleton (y j)
  have hae : ∀ K : ℝ,
      ∫ x in compBox,
          ‖(localPotential (kbWindow b δ) δ M y σ x t : ℂ) +
              truncatedHistorySum (kbWindow b δ) A dk K M y σ x t -
            (retardedPotential M y σ x t : ℂ)‖ ^ 2 =
        ∫ x in compBox,
          ‖truncatedHistorySum (kbWindow b δ) A dk K M y σ x t -
            (historyPotential (kbWindow b δ) A M y σ x t : ℂ)‖ ^ 2 := fun K ↦ by
    refine setIntegral_congr_ae isCompact_compBox.measurableSet ?_
    filter_upwards [ae_iff.mpr hsrc_null] with x hx_ne hx_box
    rw [← kbLocalPotential_add_kbHistoryPotential_eq_retardedPotential hb hδ hA_hor
      hy σ hx_box hx_ne t, Complex.ofReal_add]
    congr 2; ring
  simp_rw [hae]
  exact tendsto_l2_compBox_kbTruncatedHistorySum b hδ hA_pos hdk_pos hdk hy hσ t

end Papers.arxiv_2511_20824
