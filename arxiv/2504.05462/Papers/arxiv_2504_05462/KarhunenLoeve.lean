module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Ferko, James Halverson, "Quantum
   Mechanics and Neural Networks", arXiv:2504.05462 (v1), https://arxiv.org/abs/2504.05462.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05462.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence

import PaperLib.Analysis.PositiveDefinite.MercerExpansion
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Order.ProjIcc

/-!
# Discrete Källén–Lehmann Spectrum and Kosambi–Karhunen–Loève Expansion

Formalization of Sections 2.1 (discrete spectral representation) and 2.3 (Kosambi–Karhunen–Loève
theorem and spectral decomposition) of Christian Ferko and James Halverson, *"Quantum Mechanics and
Neural Networks"* (`arXiv:2504.05462v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- **Discrete-Spectrum Källén–Lehmann Representation (Section 2.1, eqs. 2.5–2.6)**:
  `discreteSpectralMeasure`, `isFiniteMeasure_discreteSpectralMeasure`,
  `discreteSpectralMeasure_Iio_zero`, `integral_exp_discreteSpectralMeasure`, and
  `isKallenLehmannTwoPoint_discreteSpectral`.
- **Kosambi–Karhunen–Loève Theorem (Section 2.3, eq. 2.12)**:
  `kosambi_karhunen_loeve`, `IsMQM.kosambi_karhunen_loeve`, and the uncorrelated-versus-independent
  distinction (`uncorrelated_of_indepFun`, `uncorrNotIndep_uncorrelated`,
  `uncorrNotIndep_law_ne_prod`, `uncorrNotIndep_not_indepFun`).
- **KKL Spectral Projections (Section 2.3, eqs. 2.12–2.14)**:
  `kklEigenvalues`, `kklEigenfunctions`, `kklCoefficients`, and their nonnegativity, monotonicity,
  summability, continuity, orthonormality, Fredholm eigenfunction property, uncorrelatedness, and
  uniform $L^2$ convergence on $[a, b]$.

## Source correspondence

- `main.tex` (`arXiv:2504.05462v1`):
  - Section 2.1, lines 294–306:
    eq. (2.5) `\label{spectral_two_point}` (`integral_exp_discreteSpectralMeasure`,
    `isKallenLehmannTwoPoint_discreteSpectral`) and eq. (2.6) (`discreteSpectralMeasure`).
  - Section 2.3, lines 394–402:
    Theorem `\label{KKL_theorem}` and eq. (2.12) `\label{KKL_decomposition}`
    (`kosambi_karhunen_loeve`, `IsMQM.kosambi_karhunen_loeve`); footnote 2
    (`uncorrelated_of_indepFun`, `uncorrNotIndep_uncorrelated`, `uncorrNotIndep_law_ne_prod`,
    `uncorrNotIndep_not_indepFun`).
  - Section 2.3, lines 404–428:
    KKL spectral data (`kklEigenvalues`, `kklEigenfunctions`, `kklCoefficients`) and uniform
    Mercer and $L^2$ convergence (`kkl_tendstoUniformlyOn_twoPoint`, `kkl_tendstoUniformlyOn`).
  - NN-QM architectures, quantum universal approximation, and KKL optimality are continued in
    `Papers/arxiv_2504_05462/KarhunenLoeveApprox.lean`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace Matrix intervalIntegral

namespace Papers.arxiv_2504_05462

/-! ### Private analytic and Hilbert-space helpers -/

section Helpers
private lemma inner_toLp_eq_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    ⟪hf.toLp f, hg.toLp g⟫_ℝ = ∫ ω, f ω * g ω ∂P := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with ω hωf hωg
  rw [hωf, hωg, RCLike.inner_apply, conj_trivial, mul_comm]

private lemma l2_sum_coeFn_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ι : Type*} (s : Finset ι) (u : ι → Lp ℝ 2 P) (g : ι → Ω → ℝ)
    (hg : ∀ i ∈ s, (u i : Ω → ℝ) =ᵐ[P] g i) :
    ((∑ i ∈ s, u i : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P] fun ω ↦ ∑ i ∈ s, g i ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero ℝ 2 P
  | @insert a s ha ih =>
    have hg_a : (u a : Ω → ℝ) =ᵐ[P] g a := hg a (Finset.mem_insert_self a s)
    have hg_s : ∀ i ∈ s, (u i : Ω → ℝ) =ᵐ[P] g i :=
      fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    filter_upwards [Lp.coeFn_add (u a) (∑ i ∈ s, u i), hg_a, ih hg_s] with ω hadd ha_eq hs_eq
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, Pi.add_apply, ha_eq, hs_eq]


end Helpers

/-! ### 1. Discrete-Spectrum Källén–Lehmann Representation (Section 2.1, eqs. 2.5–2.6) -/

section DiscreteSpectral

/-- Discrete spectral measure $\rho(m) = \sum_{n=0}^{\infty} |c_n|^2 \delta(m - E_n)$ associated
with energy levels $E_n \ge 0$ and transition matrix elements $c_n = \langle 0 | x | n \rangle$
(eq. 2.6). -/
@[expose] noncomputable def discreteSpectralMeasure (E c : ℕ → ℝ) : Measure ℝ :=
  Measure.sum fun n : ℕ ↦ ENNReal.ofReal ((c n) ^ 2) • Measure.dirac (E n)

/-- Definitional unfolding of `discreteSpectralMeasure`. -/
theorem discreteSpectralMeasure_def (E c : ℕ → ℝ) :
    discreteSpectralMeasure E c =
      Measure.sum fun n : ℕ ↦ ENNReal.ofReal ((c n) ^ 2) • Measure.dirac (E n) := rfl

/-- Normalizability of `discreteSpectralMeasure` when $\sum_{n=0}^{\infty} |c_n|^2 < \infty$
(line 306). -/
theorem isFiniteMeasure_discreteSpectralMeasure {E c : ℕ → ℝ}
    (hc : Summable (fun n : ℕ ↦ (c n) ^ 2)) :
    IsFiniteMeasure (discreteSpectralMeasure E c) := by
  constructor
  rw [discreteSpectralMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ,
    Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one]
  exact hc.tsum_ofReal_lt_top

/-- When every energy eigenvalue satisfies $E_n \ge 0$, the discrete spectral measure vanishes on
$(-\infty, 0)$. -/
theorem discreteSpectralMeasure_Iio_zero {E c : ℕ → ℝ} (hE : ∀ n : ℕ, 0 ≤ E n) :
    discreteSpectralMeasure E c (Set.Iio 0) = 0 := by
  rw [discreteSpectralMeasure, Measure.sum_apply _ measurableSet_Iio]
  refine tsum_eq_zero_iff.2 fun n ↦ ?_
  simp [not_lt.2 (hE n)]

/-- Summability of the discrete-spectrum two-point series
$\sum_{n=0}^{\infty} e^{-E_n |t - s|} |c_n|^2$ for all $t, s \in \mathbb{R}$ when $E_n \ge 0$ and
$\sum_n |c_n|^2 < \infty$ (eq. 2.5, line 306). -/
theorem summable_discreteSpectral_twoPoint {E c : ℕ → ℝ} (hE : ∀ n : ℕ, 0 ≤ E n)
    (hc : Summable (fun n : ℕ ↦ (c n) ^ 2)) (t s : ℝ) :
    Summable (fun n : ℕ ↦ Real.exp (-E n * |t - s|) * (c n) ^ 2) := by
  refine Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)) (fun n ↦ ?_) hc
  have hexp : Real.exp (-E n * |t - s|) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith [hE n, abs_nonneg (t - s)])
  simpa using mul_le_mul_of_nonneg_right hexp (sq_nonneg (c n))

/-- Spectral integral identity (eq. 2.5):
$\int_0^{\infty} dm\, \rho(m) e^{-m |t - s|} = \sum_{n=0}^{\infty} e^{-E_n |t - s|} |c_n|^2$. -/
theorem integral_exp_discreteSpectralMeasure (E c : ℕ → ℝ) (t s : ℝ) :
    (∫ m, Real.exp (-m * |t - s|) ∂discreteSpectralMeasure E c) =
      ∑' n : ℕ, Real.exp (-E n * |t - s|) * (c n) ^ 2 := by
  rw [discreteSpectralMeasure, integral_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top)]
  refine tsum_congr fun n ↦ ?_
  rw [ENNReal.toReal_ofReal (sq_nonneg (c n)), smul_eq_mul, mul_comm]

/-- Any discrete-spectrum two-point function
$G^{(2)}(t, s) = \sum_{n=0}^{\infty} e^{-E_n |t - s|} |c_n|^2$ with $E_n \ge 0$ and
$\sum_n |c_n|^2 < \infty$ admits a Källén–Lehmann spectral representation (eqs. 2.5–2.6). -/
theorem isKallenLehmannTwoPoint_discreteSpectral {E c : ℕ → ℝ} (hE : ∀ n : ℕ, 0 ≤ E n)
    (hc : Summable (fun n : ℕ ↦ (c n) ^ 2)) :
    IsKallenLehmannTwoPoint (fun t s : ℝ ↦ ∑' n : ℕ, Real.exp (-E n * |t - s|) * (c n) ^ 2) :=
  ⟨discreteSpectralMeasure E c, isFiniteMeasure_discreteSpectralMeasure hc,
    discreteSpectralMeasure_Iio_zero hE,
    fun t s ↦ (integral_exp_discreteSpectralMeasure E c t s).symm⟩

/-- Benchmark witness: a single excited state of energy $E_0 \ge 0$ and transition amplitude $a$
yields the Källén–Lehmann two-point function $(t, s) \mapsto e^{-E_0 |t - s|} a^2$. -/
theorem isKallenLehmannTwoPoint_singleMode {E₀ : ℝ} (hE₀ : 0 ≤ E₀) (a : ℝ) :
    IsKallenLehmannTwoPoint (fun t s : ℝ ↦ Real.exp (-E₀ * |t - s|) * a ^ 2) := by
  have hc : Summable (fun n : ℕ ↦ (if n = 0 then a else 0) ^ 2) :=
    summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
      simp [show n ≠ 0 by simpa using hn]
  have hkl := isKallenLehmannTwoPoint_discreteSpectral
    (E := fun _ ↦ E₀) (c := fun n ↦ if n = 0 then a else 0) (fun _ ↦ hE₀) hc
  have heq : (fun t s : ℝ ↦ ∑' n : ℕ, Real.exp (-E₀ * |t - s|) * (if n = 0 then a else 0) ^ 2) =
      fun t s : ℝ ↦ Real.exp (-E₀ * |t - s|) * a ^ 2 := by
    funext t s
    rw [tsum_eq_single 0]
    · simp
    · intro n hn; simp [hn]
  rwa [heq] at hkl

end DiscreteSpectral

/-! ### 2. Kosambi–Karhunen–Loève Theorem (Section 2.3, eq. 2.12 & footnote 2) -/

section KarhunenLoeveTheorem

/-- **Kosambi–Karhunen–Loève Theorem** on a compact interval $[a, b]$ ($a < b$, eq. 2.12):
any centered, square-integrable stochastic process $X_t$ on $[a, b]$ with continuous two-point
correlation function $K(t_1, t_2) = \langle X(t_1) X(t_2) \rangle$ admits an orthogonal expansion
$X_t = \sum_{k=0}^{\infty} \theta_k e_k(t)$ converging uniformly in $L^2(P)$ on $[a, b]$, where:
- $(\lambda_k)_{k \in \mathbb{N}}$ is an antitone, summable sequence of nonnegative eigenvalues;
- $(e_k)_{k \in \mathbb{N}}$ is a continuous orthonormal family on $[a, b]$ solving the Fredholm
  eigenvalue equation $\int_a^b K(t, s) e_k(s)\, ds = \lambda_k e_k(t)$;
- $(\theta_k)_{k \in \mathbb{N}}$ are measurable, square-integrable, zero-mean, pairwise
  uncorrelated random variables with $\langle \theta_j \theta_k \rangle = \delta_{jk} \lambda_k$. -/
theorem kosambi_karhunen_loeve {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {a b : ℝ} (hab : a < b) {X : ℝ → Ω → ℝ}
    (hX_lp : ∀ t ∈ Set.Icc a b, MemLp (X t) 2 P)
    (hX_mean : ∀ t ∈ Set.Icc a b, (∫ ω, X t ω ∂P) = 0)
    (hK_cont : Continuous
      (fun p : Set.Icc a b × Set.Icc a b ↦ ∫ ω, X p.1.1 ω * X p.2.1 ω ∂P)) :
    ∃ (lam : ℕ → ℝ) (e : ℕ → ℝ → ℝ) (θ : ℕ → Ω → ℝ),
      (∀ k, 0 ≤ lam k) ∧
      Antitone lam ∧
      Summable lam ∧
      (∀ k, Measurable (θ k)) ∧
      (∀ k, MemLp (θ k) 2 P) ∧
      (∀ k, (∫ ω, θ k ω ∂P) = 0) ∧
      (∀ j k, (∫ ω, θ j ω * θ k ω ∂P) = if j = k then lam k else 0) ∧
      (∀ k, Continuous (e k)) ∧
      (∀ j k, (∫ t in a..b, e j t * e k t) = if j = k then 1 else 0) ∧
      (∀ k (t : Set.Icc a b),
        (∫ s in a..b, (∫ ω, X t.1 ω * X s ω ∂P) * e k s) = lam k * e k t.1) ∧
      (∀ N (t : Set.Icc a b),
        (∫ ω, (X t.1 ω - ∑ k ∈ Finset.range N, θ k ω * e k t.1) ^ 2 ∂P) =
          (∫ ω, X t.1 ω * X t.1 ω ∂P) - ∑ k ∈ Finset.range N, lam k * e k t.1 * e k t.1) ∧
      TendstoUniformlyOn
        (fun N (p : ℝ × ℝ) ↦ ∑ k ∈ Finset.range N, lam k * e k p.1 * e k p.2)
        (fun p : ℝ × ℝ ↦ ∫ ω, X p.1 ω * X p.2 ω ∂P)
        atTop (Set.Icc a b ×ˢ Set.Icc a b) ∧
      TendstoUniformlyOn
        (fun N t ↦ ∫ ω, (X t ω - ∑ k ∈ Finset.range N, θ k ω * e k t) ^ 2 ∂P)
        0 atTop (Set.Icc a b) := by
  let K : C(Set.Icc a b × Set.Icc a b, ℝ) :=
    ⟨fun p ↦ ∫ ω, X p.1.1 ω * X p.2.1 ω ∂P, hK_cont⟩
  have hK_psd : ∀ (n : ℕ) (x : Fin n → Set.Icc a b),
      (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef := by
    intro n x
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.IsHermitian.ext fun i j ↦ ?_) fun c ↦ ?_
    · simp only [Matrix.of_apply, K, ContinuousMap.coe_mk, star_trivial]
      congr 1 with ω; ring
    · have hint_ij (i j : Fin n) :
          Integrable (fun ω ↦ c i * (c j * (X (x i).1 ω * X (x j).1 ω))) P :=
        (((hX_lp (x i).1 (x i).2).integrable_mul (hX_lp (x j).1 (x j).2)).const_mul _).const_mul _
      have hquad : star c ⬝ᵥ (Matrix.of fun i j ↦ K (x i, x j)).mulVec c =
          ∫ ω, (∑ i : Fin n, c i * X (x i).1 ω) ^ 2 ∂P := by
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial, K,
          ContinuousMap.coe_mk]
        rw [show (∑ i : Fin n, c i * ∑ j : Fin n, (∫ ω, X (x i).1 ω * X (x j).1 ω ∂P) * c j) =
            ∑ i : Fin n, ∫ ω, (∑ j : Fin n, c i * (c j * (X (x i).1 ω * X (x j).1 ω))) ∂P from
          Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.mul_sum,
              Finset.sum_congr rfl fun j _ ↦
                show c i * ((∫ ω, X (x i).1 ω * X (x j).1 ω ∂P) * c j) =
                  ∫ ω, c i * (c j * (X (x i).1 ω * X (x j).1 ω)) ∂P by
                  rw [integral_const_mul, integral_const_mul]; ring,
              ← integral_finsetSum (f := fun j ω ↦ c i * (c j * (X (x i).1 ω * X (x j).1 ω)))
                Finset.univ fun j _ ↦ hint_ij i j],
          ← integral_finsetSum (f := fun i ω ↦
            ∑ j : Fin n, c i * (c j * (X (x i).1 ω * X (x j).1 ω))) Finset.univ fun i _ ↦
            integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
        dsimp only
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hquad]
      exact integral_nonneg fun _ ↦ sq_nonneg _
  obtain ⟨lam, e, hlam_nn, hlam_anti, hlam_sum, he_cont, _, he_orth, he_eigen, _, hK_unif⟩ :=
    exists_mercer_expansion_intervalIntegral hab hK_psd (K' := fun t s ↦ ∫ ω, X t ω * X s ω ∂P)
      (fun _ _ ↦ rfl)
  let f : Set.Icc a b → Lp ℝ 2 P := fun t ↦ (hX_lp t.1 t.2).toLp (X t.1)
  have hf_inner (t s : Set.Icc a b) : ⟪f t, f s⟫_ℝ = K (t, s) :=
    inner_toLp_eq_integral (hX_lp t.1 t.2) (hX_lp s.1 s.2)
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro s
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have hsq_lim : Tendsto (fun t : Set.Icc a b ↦ ‖f t - f s‖ ^ 2) (𝓝 s) (𝓝 0) := by
      have heq : (fun t : Set.Icc a b ↦ ‖f t - f s‖ ^ 2) =
          fun t ↦ K (t, t) - 2 * K (t, s) + K (s, s) := by
        funext t
        rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          hf_inner t t, hf_inner t s, hf_inner s s]
      rw [heq, show (0 : ℝ) = K (s, s) - 2 * K (s, s) + K (s, s) by ring]
      exact ((K.continuous.comp (continuous_id.prodMk continuous_id)).sub
        ((K.continuous.comp (continuous_id.prodMk continuous_const)).const_mul 2)).add
        continuous_const |>.tendsto s
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsq_lim.sqrt
  let F : ℝ → Lp ℝ 2 P := Set.IccExtend hab.le f
  have hF_cont : Continuous F := hf_cont.Icc_extend'
  have hF_val (t : Set.Icc a b) : F t.1 = f t := Set.IccExtend_val hab.le f t
  have hF_mem {t : ℝ} (ht : t ∈ Set.Icc a b) : F t = f ⟨t, ht⟩ := hF_val ⟨t, ht⟩
  let Θ_lp : ℕ → Lp ℝ 2 P := fun k ↦ ∫ t in a..b, e k t • F t
  have hint_eF (k : ℕ) : IntervalIntegrable (fun t : ℝ ↦ e k t • F t) volume a b :=
    ((he_cont k).smul hF_cont).intervalIntegrable (μ := volume) a b
  have hinner_Θ (u : Lp ℝ 2 P) (k : ℕ) :
      ⟪u, Θ_lp k⟫_ℝ = ∫ t in a..b, e k t * ⟪u, F t⟫_ℝ := by
    have hcomm := (innerSL ℝ u).intervalIntegral_comp_comm (hint_eF k)
    simpa [Θ_lp, innerSL_apply_apply, inner_smul_right] using hcomm.symm
  let θ : ℕ → Ω → ℝ := fun k ↦ (Lp.aestronglyMeasurable (Θ_lp k)).mk (Θ_lp k)
  have hθ_meas (k : ℕ) : Measurable (θ k) := (Lp.aestronglyMeasurable (Θ_lp k)).measurable_mk
  have hθ_ae (k : ℕ) : (Θ_lp k : Ω → ℝ) =ᵐ[P] θ k := (Lp.aestronglyMeasurable (Θ_lp k)).ae_eq_mk
  have hθ_lp (k : ℕ) : MemLp (θ k) 2 P := (Lp.memLp (Θ_lp k)).ae_eq (hθ_ae k)
  have hθ_toLp (k : ℕ) : (hθ_lp k).toLp (θ k) = Θ_lp k := by
    apply Lp.ext_iff.2
    filter_upwards [(hθ_lp k).coeFn_toLp, hθ_ae k] with ω h1 h2
    exact h1.trans h2.symm
  have hθ_mean (k : ℕ) : (∫ ω, θ k ω ∂P) = 0 := by
    let u₁ : Lp ℝ 2 P := (memLp_const (1 : ℝ)).toLp (fun _ ↦ 1)
    have hu₁_inner (v : Lp ℝ 2 P) : ⟪u₁, v⟫_ℝ = ∫ ω, v ω ∂P := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp] with ω h1
      rw [h1, RCLike.inner_apply, conj_trivial, mul_one]
    have hmean_lp : (∫ ω, Θ_lp k ω ∂P) = 0 := by
      rw [← hu₁_inner (Θ_lp k), hinner_Θ u₁ k]
      have hcongr : ∀ t ∈ Set.uIcc a b, e k t * ⟪u₁, F t⟫_ℝ = 0 := by
        intro t ht
        rw [Set.uIcc_of_le hab.le] at ht
        rw [hF_mem ht, hu₁_inner (f ⟨t, ht⟩)]
        have hft_int : (∫ ω, (f ⟨t, ht⟩ : Ω → ℝ) ω ∂P) = ∫ ω, X t ω ∂P :=
          integral_congr_ae (hX_lp t ht).coeFn_toLp
        rw [hft_int, hX_mean t ht, mul_zero]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
    rw [← hmean_lp]
    exact integral_congr_ae (hθ_ae k).symm
  have hF_inner_Θ (k : ℕ) (t : Set.Icc a b) : ⟪F t.1, Θ_lp k⟫_ℝ = lam k * e k t.1 := by
    rw [hinner_Θ (F t.1) k]
    have hcongr : ∀ s ∈ Set.uIcc a b,
        e k s * ⟪F t.1, F s⟫_ℝ = (∫ ω, X t.1 ω * X s ω ∂P) * e k s := by
      intro s hs
      rw [Set.uIcc_of_le hab.le] at hs
      rw [hF_val t, hF_mem hs, hf_inner t ⟨s, hs⟩]
      dsimp only [K, ContinuousMap.coe_mk]
      ring
    rw [intervalIntegral.integral_congr hcongr, he_eigen k t]
  have hθ_uncorr (j k : ℕ) : (∫ ω, θ j ω * θ k ω ∂P) = if j = k then lam k else 0 := by
    have h_inner_eq : (∫ ω, θ j ω * θ k ω ∂P) = ⟪Θ_lp j, Θ_lp k⟫_ℝ := by
      rw [← hθ_toLp j, ← hθ_toLp k, inner_toLp_eq_integral (hθ_lp j) (hθ_lp k)]
    rw [h_inner_eq, hinner_Θ (Θ_lp j) k]
    have hcongr : ∀ t ∈ Set.uIcc a b,
        e k t * ⟪Θ_lp j, F t⟫_ℝ = lam j * (e j t * e k t) := by
      intro t ht
      rw [Set.uIcc_of_le hab.le] at ht
      rw [real_inner_comm, hF_inner_Θ j ⟨t, ht⟩]
      ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul, he_orth j k]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk]
  have hK_unif_prod : TendstoUniformlyOn
      (fun N (p : ℝ × ℝ) ↦ ∑ k ∈ Finset.range N, lam k * e k p.1 * e k p.2)
      (fun p : ℝ × ℝ ↦ ∫ ω, X p.1 ω * X p.2 ω ∂P)
      atTop (Set.Icc a b ×ˢ Set.Icc a b) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    rw [Metric.tendstoUniformly_iff] at hK_unif
    filter_upwards [hK_unif ε hε] with N hN p hp
    exact hN (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩)
  have h_err_pt (N : ℕ) (t' : Set.Icc a b) :
      (∫ ω, (X t'.1 ω - ∑ k ∈ Finset.range N, θ k ω * e k t'.1) ^ 2 ∂P) =
        (∫ ω, X t'.1 ω * X t'.1 ω ∂P) - ∑ k ∈ Finset.range N, lam k * e k t'.1 * e k t'.1 := by
    let S_lp : Lp ℝ 2 P := ∑ k ∈ Finset.range N, e k t'.1 • Θ_lp k
    have hS_ae : (S_lp : Ω → ℝ) =ᵐ[P] fun ω ↦ ∑ k ∈ Finset.range N, θ k ω * e k t'.1 := by
      have hterm_ae : ∀ k ∈ Finset.range N,
          ((e k t'.1 • Θ_lp k : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P] fun ω ↦ θ k ω * e k t'.1 := by
        intro k _
        filter_upwards [Lp.coeFn_smul (e k t'.1) (Θ_lp k), hθ_ae k] with ω hsmul hθk
        rw [hsmul, Pi.smul_apply, smul_eq_mul, hθk, mul_comm]
      exact l2_sum_coeFn_ae (Finset.range N) (fun k ↦ e k t'.1 • Θ_lp k)
        (fun k ω ↦ θ k ω * e k t'.1) hterm_ae
    have hdiff_ae : ((f t' - S_lp : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P]
        fun ω ↦ X t'.1 ω - ∑ k ∈ Finset.range N, θ k ω * e k t'.1 := by
      filter_upwards [Lp.coeFn_sub (f t') S_lp, (hX_lp t'.1 t'.2).coeFn_toLp, hS_ae]
        with ω hsub hXω hSω
      rw [hsub, Pi.sub_apply, hXω, hSω]
    have h_int_eq : (∫ ω, (X t'.1 ω - ∑ k ∈ Finset.range N, θ k ω * e k t'.1) ^ 2 ∂P) =
        ‖f t' - S_lp‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hdiff_ae] with ω hω
      rw [hω, RCLike.inner_apply, conj_trivial, sq]
    have h_inner_fS : ⟪f t', S_lp⟫_ℝ = ∑ k ∈ Finset.range N, lam k * e k t'.1 * e k t'.1 := by
      simp only [S_lp, inner_sum, inner_smul_right]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← hF_val t', hF_inner_Θ k t']
      ring
    have h_inner_SS : ⟪S_lp, S_lp⟫_ℝ = ∑ k ∈ Finset.range N, lam k * e k t'.1 * e k t'.1 := by
      simp only [S_lp, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single j]
      · have hjj : ⟪Θ_lp j, Θ_lp j⟫_ℝ = lam j := by
          rw [← hθ_toLp j, inner_toLp_eq_integral (hθ_lp j) (hθ_lp j)]
          simpa using hθ_uncorr j j
        rw [hjj]; ring
      · intro k _ hkj
        have hjk : ⟪Θ_lp j, Θ_lp k⟫_ℝ = 0 := by
          rw [← hθ_toLp j, ← hθ_toLp k, inner_toLp_eq_integral (hθ_lp j) (hθ_lp k)]
          rw [hθ_uncorr j k, ite_eq_right (Ne.symm hkj)]
        rw [real_inner_comm, hjk]; simp
      · intro hj; exfalso; exact hj ‹_›
    rw [h_int_eq, norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      hf_inner t' t', h_inner_fS, h_inner_SS]
    dsimp only [K, ContinuousMap.coe_mk]
    ring
  have hL2_unif : TendstoUniformlyOn
      (fun N t ↦ ∫ ω, (X t ω - ∑ k ∈ Finset.range N, θ k ω * e k t) ^ 2 ∂P)
      0 atTop (Set.Icc a b) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    rw [Metric.tendstoUniformly_iff] at hK_unif
    filter_upwards [hK_unif ε hε] with N hN t ht
    rw [h_err_pt N ⟨t, ht⟩]
    simpa [Real.dist_eq, abs_sub_comm, K] using hN (⟨t, ht⟩, ⟨t, ht⟩)
  exact ⟨lam, e, θ, hlam_nn, hlam_anti, hlam_sum, hθ_meas, hθ_lp, hθ_mean, hθ_uncorr,
    he_cont, he_orth, he_eigen, h_err_pt, hK_unif_prod, hL2_unif⟩

/-- Specialization of `kosambi_karhunen_loeve` to any zero-mean minimal quantum mechanical model
`IsMQM X P`. -/
theorem IsMQM.kosambi_karhunen_loeve {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    {P : Measure Ω} (hX : IsMQM X P) (hX_mean : ∀ t : ℝ, (∫ ω, X t ω ∂P) = 0)
    {a b : ℝ} (hab : a < b) :
    ∃ (lam : ℕ → ℝ) (e : ℕ → ℝ → ℝ) (θ : ℕ → Ω → ℝ),
      (∀ k, 0 ≤ lam k) ∧
      Antitone lam ∧
      Summable lam ∧
      (∀ k, Measurable (θ k)) ∧
      (∀ k, MemLp (θ k) 2 P) ∧
      (∀ k, (∫ ω, θ k ω ∂P) = 0) ∧
      (∀ j k, (∫ ω, θ j ω * θ k ω ∂P) = if j = k then lam k else 0) ∧
      (∀ k, Continuous (e k)) ∧
      (∀ j k, (∫ t in a..b, e j t * e k t) = if j = k then 1 else 0) ∧
      (∀ k (t : Set.Icc a b),
        (∫ s in a..b, (∫ ω, X t.1 ω * X s ω ∂P) * e k s) = lam k * e k t.1) ∧
      (∀ N (t : Set.Icc a b),
        (∫ ω, (X t.1 ω - ∑ k ∈ Finset.range N, θ k ω * e k t.1) ^ 2 ∂P) =
          (∫ ω, X t.1 ω * X t.1 ω ∂P) - ∑ k ∈ Finset.range N, lam k * e k t.1 * e k t.1) ∧
      TendstoUniformlyOn
        (fun N (p : ℝ × ℝ) ↦ ∑ k ∈ Finset.range N, lam k * e k p.1 * e k p.2)
        (fun p : ℝ × ℝ ↦ ∫ ω, X p.1 ω * X p.2 ω ∂P)
        atTop (Set.Icc a b ×ˢ Set.Icc a b) ∧
      TendstoUniformlyOn
        (fun N t ↦ ∫ ω, (X t ω - ∑ k ∈ Finset.range N, θ k ω * e k t) ^ 2 ∂P)
        0 atTop (Set.Icc a b) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hK_cont : Continuous
      (fun p : Set.Icc a b × Set.Icc a b ↦ ∫ ω, X p.1.1 ω * X p.2.1 ω ∂P) := by
    have hcont : Continuous (fun q : ℝ × ℝ ↦ schwinger X P ![q.1, q.2]) := hX.continuous_twoPoint
    have heq : (fun p : Set.Icc a b × Set.Icc a b ↦ ∫ ω, X p.1.1 ω * X p.2.1 ω ∂P) =
        fun p ↦ schwinger X P ![p.1.1, p.2.1] := by
      funext p; rw [schwinger_two_eq]
    rw [heq]
    exact hcont.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))
  exact Papers.arxiv_2504_05462.kosambi_karhunen_loeve hab
    (fun t _ ↦ hX.memLp t) (fun t _ ↦ hX_mean t) hK_cont

/-- Independent square-integrable random variables are uncorrelated (Section 2.3, footnote 2). -/
theorem uncorrelated_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U V : Ω → ℝ} (hU : MemLp U 2 P) (hV : MemLp V 2 P)
    (hind : ProbabilityTheory.IndepFun U V P) :
    (∫ ω, U ω * V ω ∂P) = (∫ ω, U ω ∂P) * (∫ ω, V ω ∂P) :=
  hind.integral_mul_eq_mul_integral hU.aestronglyMeasurable hV.aestronglyMeasurable

/-- Uniform probability measure on `Fin 4` used to exhibit uncorrelated non-independent random
variables (Section 2.3, footnote 2). -/
@[expose] noncomputable def uncorrNotIndepMeasure : Measure (Fin 4) :=
  (4⁻¹ : ℝ≥0∞) • Measure.count

/-- First coordinate random variable $U = (1, -1, 0, 0)$ on `Fin 4`. -/
@[expose] def uncorrNotIndepRV₁ : Fin 4 → ℝ := ![1, -1, 0, 0]

/-- Second coordinate random variable $V = (0, 0, 1, -1)$ on `Fin 4`. -/
@[expose] def uncorrNotIndepRV₂ : Fin 4 → ℝ := ![0, 0, 1, -1]

/-- `uncorrNotIndepMeasure` is a probability measure on `Fin 4`. -/
theorem isProbabilityMeasure_uncorrNotIndepMeasure :
    IsProbabilityMeasure uncorrNotIndepMeasure := by
  constructor
  simp only [uncorrNotIndepMeasure, smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card,
    Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- `uncorrNotIndepRV₁` and `uncorrNotIndepRV₂` are uncorrelated under `uncorrNotIndepMeasure`:
$\langle U V \rangle = 0 = \langle U \rangle \langle V \rangle$. -/
theorem uncorrNotIndep_uncorrelated :
    (∫ ω, uncorrNotIndepRV₁ ω * uncorrNotIndepRV₂ ω ∂uncorrNotIndepMeasure) =
      (∫ ω, uncorrNotIndepRV₁ ω ∂uncorrNotIndepMeasure) *
        (∫ ω, uncorrNotIndepRV₂ ω ∂uncorrNotIndepMeasure) := by
  have hprod : (fun ω : Fin 4 ↦ uncorrNotIndepRV₁ ω * uncorrNotIndepRV₂ ω) = fun _ ↦ 0 := by
    funext ω; fin_cases ω <;> simp [uncorrNotIndepRV₁, uncorrNotIndepRV₂]
  have hmean₁ : (∫ ω, uncorrNotIndepRV₁ ω ∂uncorrNotIndepMeasure) = 0 := by
    rw [uncorrNotIndepMeasure, integral_smul_measure, integral_fintype]
    · simp [Fin.sum_univ_four, uncorrNotIndepRV₁]
    · exact Integrable.of_finite
  rw [hprod, integral_zero, hmean₁, zero_mul]

/-- The joint distribution of `(uncorrNotIndepRV₁, uncorrNotIndepRV₂)` does not factorize into the
product of its marginals (Section 2.3, footnote 2). -/
theorem uncorrNotIndep_law_ne_prod :
    uncorrNotIndepMeasure.map (fun ω ↦ (uncorrNotIndepRV₁ ω, uncorrNotIndepRV₂ ω)) ≠
      (uncorrNotIndepMeasure.map uncorrNotIndepRV₁).prod
        (uncorrNotIndepMeasure.map uncorrNotIndepRV₂) := by
  have : IsProbabilityMeasure uncorrNotIndepMeasure :=
    isProbabilityMeasure_uncorrNotIndepMeasure
  intro heq
  let S : Set ℝ := {1}
  have hS : MeasurableSet S := measurableSet_singleton 1
  have h_app := congrArg (fun μ : Measure (ℝ × ℝ) ↦ μ (S ×ˢ S)) heq
  have hm₁ : Measurable uncorrNotIndepRV₁ := measurable_of_countable _
  have hm₂ : Measurable uncorrNotIndepRV₂ := measurable_of_countable _
  rw [Measure.map_apply (hm₁.prodMk hm₂) (hS.prod hS), Measure.prod_prod,
    Measure.map_apply hm₁ hS, Measure.map_apply hm₂ hS] at h_app
  have hpre_joint :
      (fun ω : Fin 4 ↦ (uncorrNotIndepRV₁ ω, uncorrNotIndepRV₂ ω)) ⁻¹' (S ×ˢ S) = ∅ := by
    ext ω; fin_cases ω
    · simp [S, uncorrNotIndepRV₁, uncorrNotIndepRV₂]
    · simp [S, uncorrNotIndepRV₁, uncorrNotIndepRV₂]
    · simp [S, uncorrNotIndepRV₁, uncorrNotIndepRV₂]
    · simp [S, uncorrNotIndepRV₁, uncorrNotIndepRV₂]
  have hpre₁ : uncorrNotIndepRV₁ ⁻¹' S = {0} := by
    ext ω; fin_cases ω
    · simp [S, uncorrNotIndepRV₁]
    · simp [S, uncorrNotIndepRV₁]; norm_num
    · simp [S, uncorrNotIndepRV₁]
    · simp [S, uncorrNotIndepRV₁]
  have hpre₂ : uncorrNotIndepRV₂ ⁻¹' S = {2} := by
    ext ω; fin_cases ω
    · simp [S, uncorrNotIndepRV₂]
    · simp [S, uncorrNotIndepRV₂]
    · simp [S, uncorrNotIndepRV₂]
    · simp [S, uncorrNotIndepRV₂]; norm_num
  rw [hpre_joint, hpre₁, hpre₂, measure_empty] at h_app
  have hp0 : uncorrNotIndepMeasure ({0} : Set (Fin 4)) = 4⁻¹ := by
    simp [uncorrNotIndepMeasure, smul_apply]
  have hp2 : uncorrNotIndepMeasure ({2} : Set (Fin 4)) = 4⁻¹ := by
    simp [uncorrNotIndepMeasure, smul_apply]
  rw [hp0, hp2] at h_app
  norm_num at h_app

/-- `uncorrNotIndepRV₁` and `uncorrNotIndepRV₂` are not independent under
`uncorrNotIndepMeasure` (Section 2.3, footnote 2). -/
theorem uncorrNotIndep_not_indepFun :
    ¬ ProbabilityTheory.IndepFun uncorrNotIndepRV₁ uncorrNotIndepRV₂ uncorrNotIndepMeasure := by
  have : IsProbabilityMeasure uncorrNotIndepMeasure :=
    isProbabilityMeasure_uncorrNotIndepMeasure
  intro hind
  exact uncorrNotIndep_law_ne_prod
    ((indepFun_iff_map_prod_eq_prod_map_map
      (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aemeasurable).1 hind)

/-- Existence of uncorrelated random variables on a finite probability space that are not
independent (Section 2.3, footnote 2). -/
theorem exists_uncorrelated_not_independent :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (U V : Ω → ℝ),
      Measurable U ∧ Measurable V ∧
      (∫ ω, U ω * V ω ∂P) = (∫ ω, U ω ∂P) * (∫ ω, V ω ∂P) ∧
      P.map (fun ω ↦ (U ω, V ω)) ≠ (P.map U).prod (P.map V) :=
  ⟨Fin 4, inferInstance, uncorrNotIndepMeasure, isProbabilityMeasure_uncorrNotIndepMeasure,
    uncorrNotIndepRV₁, uncorrNotIndepRV₂, measurable_of_countable _, measurable_of_countable _,
    uncorrNotIndep_uncorrelated, uncorrNotIndep_law_ne_prod⟩

end KarhunenLoeveTheorem

/-! ### 3. Countable-Parameter NN-QM, Truncated KKL Architecture, and Universal Approximation -/

section QuantumUniversalApproximation

private theorem kklWitness {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    {P : Measure Ω} (hX : IsMQM X P) {a b : ℝ} (hab : a < b) :
    ∃ (lam : ℕ → ℝ) (e : ℕ → ℝ → ℝ) (θ : ℕ → Ω → ℝ),
      (∀ k, 0 ≤ lam k) ∧
      Antitone lam ∧
      Summable lam ∧
      (∀ k, Measurable (θ k)) ∧
      (∀ k, MemLp (θ k) 2 P) ∧
      (∀ k, (∫ ω, θ k ω ∂P) = 0) ∧
      (∀ j k, (∫ ω, θ j ω * θ k ω ∂P) = if j = k then lam k else 0) ∧
      (∀ k, Continuous (e k)) ∧
      (∀ j k, (∫ t in a..b, e j t * e k t) = if j = k then 1 else 0) ∧
      (∀ k (t : Set.Icc a b),
        (∫ s in a..b, (∫ ω, centerProcess X P t.1 ω * centerProcess X P s ω ∂P) * e k s) =
          lam k * e k t.1) ∧
      (∀ N (t : Set.Icc a b),
        (∫ ω, (centerProcess X P t.1 ω - ∑ k ∈ Finset.range N, θ k ω * e k t.1) ^ 2 ∂P) =
          (∫ ω, centerProcess X P t.1 ω * centerProcess X P t.1 ω ∂P) -
            ∑ k ∈ Finset.range N, lam k * e k t.1 * e k t.1) ∧
      TendstoUniformlyOn
        (fun N (p : ℝ × ℝ) ↦ ∑ k ∈ Finset.range N, lam k * e k p.1 * e k p.2)
        (fun p : ℝ × ℝ ↦ ∫ ω, centerProcess X P p.1 ω * centerProcess X P p.2 ω ∂P)
        atTop (Set.Icc a b ×ˢ Set.Icc a b) ∧
      TendstoUniformlyOn
        (fun N t ↦ ∫ ω,
          (centerProcess X P t ω - ∑ k ∈ Finset.range N, θ k ω * e k t) ^ 2 ∂P)
        0 atTop (Set.Icc a b) :=
  hX.isMQM_centerProcess.kosambi_karhunen_loeve hX.integral_centerProcess_eq_zero hab

/-- KKL eigenvalues $(\lambda_k)_{k \in \mathbb{N}}$ of the centered covariance operator of an
`IsMQM` process on $[a, b]$. -/
noncomputable def kklEigenvalues {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    {P : Measure Ω} (hX : IsMQM X P) {a b : ℝ} (hab : a < b) : ℕ → ℝ :=
  (kklWitness hX hab).choose

/-- KKL orthonormal eigenfunctions $(e_k)_{k \in \mathbb{N}}$ on $[a, b]$ (extended continuously
to $\mathbb{R}$) of an `IsMQM` process. -/
noncomputable def kklEigenfunctions {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    {P : Measure Ω} (hX : IsMQM X P) {a b : ℝ} (hab : a < b) : ℕ → ℝ → ℝ :=
  (kklWitness hX hab).choose_spec.choose

/-- KKL random expansion coefficients $(\theta_k)_{k \in \mathbb{N}}$ on $\Omega$ of an `IsMQM`
process on $[a, b]$. -/
noncomputable def kklCoefficients {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    {P : Measure Ω} (hX : IsMQM X P) {a b : ℝ} (hab : a < b) : ℕ → Ω → ℝ :=
  (kklWitness hX hab).choose_spec.choose_spec.choose

private lemma kkl_spec {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    {P : Measure Ω} (hX : IsMQM X P) {a b : ℝ} (hab : a < b) :
    let lam := kklEigenvalues hX hab
    let e := kklEigenfunctions hX hab
    let θ := kklCoefficients hX hab
    (∀ k, 0 ≤ lam k) ∧
    Antitone lam ∧
    Summable lam ∧
    (∀ k, Measurable (θ k)) ∧
    (∀ k, MemLp (θ k) 2 P) ∧
    (∀ k, (∫ ω, θ k ω ∂P) = 0) ∧
    (∀ j k, (∫ ω, θ j ω * θ k ω ∂P) = if j = k then lam k else 0) ∧
    (∀ k, Continuous (e k)) ∧
    (∀ j k, (∫ t in a..b, e j t * e k t) = if j = k then 1 else 0) ∧
    (∀ k (t : Set.Icc a b),
      (∫ s in a..b, (∫ ω, centerProcess X P t.1 ω * centerProcess X P s ω ∂P) * e k s) =
        lam k * e k t.1) ∧
    (∀ N (t : Set.Icc a b),
      (∫ ω, (centerProcess X P t.1 ω - ∑ k ∈ Finset.range N, θ k ω * e k t.1) ^ 2 ∂P) =
        (∫ ω, centerProcess X P t.1 ω * centerProcess X P t.1 ω ∂P) -
          ∑ k ∈ Finset.range N, lam k * e k t.1 * e k t.1) ∧
    TendstoUniformlyOn
      (fun N (p : ℝ × ℝ) ↦ ∑ k ∈ Finset.range N, lam k * e k p.1 * e k p.2)
      (fun p : ℝ × ℝ ↦ ∫ ω, centerProcess X P p.1 ω * centerProcess X P p.2 ω ∂P)
      atTop (Set.Icc a b ×ˢ Set.Icc a b) ∧
    TendstoUniformlyOn
      (fun N t ↦ ∫ ω,
        (centerProcess X P t ω - ∑ k ∈ Finset.range N, θ k ω * e k t) ^ 2 ∂P)
      0 atTop (Set.Icc a b) :=
  (kklWitness hX hab).choose_spec.choose_spec.choose_spec

/-- Nonnegativity of `kklEigenvalues`. -/
theorem kklEigenvalues_nonneg {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    {P : Measure Ω} (hX : IsMQM X P) {a b : ℝ} (hab : a < b) (k : ℕ) :
    0 ≤ kklEigenvalues hX hab k := (kkl_spec hX hab).1 k

/-- Monotone decreasing ordering of `kklEigenvalues`. -/
theorem kklEigenvalues_antitone {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    {P : Measure Ω} (hX : IsMQM X P) {a b : ℝ} (hab : a < b) :
    Antitone (kklEigenvalues hX hab) := (kkl_spec hX hab).2.1

/-- Summability of `kklEigenvalues`. -/
theorem kklEigenvalues_summable {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    {P : Measure Ω} (hX : IsMQM X P) {a b : ℝ} (hab : a < b) :
    Summable (kklEigenvalues hX hab) := (kkl_spec hX hab).2.2.1

/-- Continuity of `kklEigenfunctions`. -/
theorem kklEigenfunctions_continuous {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    {P : Measure Ω} (hX : IsMQM X P) {a b : ℝ} (hab : a < b) (k : ℕ) :
    Continuous (kklEigenfunctions hX hab k) := (kkl_spec hX hab).2.2.2.2.2.2.2.1 k

/-- Orthonormality of `kklEigenfunctions` on $[a, b]$. -/
theorem kklEigenfunctions_orthonormal {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    {P : Measure Ω} (hX : IsMQM X P) {a b : ℝ} (hab : a < b) (j k : ℕ) :
    (∫ t in a..b, kklEigenfunctions hX hab j t * kklEigenfunctions hX hab k t) =
      if j = k then 1 else 0 := (kkl_spec hX hab).2.2.2.2.2.2.2.2.1 j k

/-- Fredholm eigenfunction property of `kklEigenfunctions` on $[a, b]$. -/
theorem kklEigenfunctions_eigen {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    {P : Measure Ω} (hX : IsMQM X P) {a b : ℝ} (hab : a < b) (k : ℕ) (t : Set.Icc a b) :
    (∫ s in a..b,
      (∫ ω, centerProcess X P t.1 ω * centerProcess X P s ω ∂P) *
        kklEigenfunctions hX hab k s) =
      kklEigenvalues hX hab k * kklEigenfunctions hX hab k t.1 :=
  (kkl_spec hX hab).2.2.2.2.2.2.2.2.2.1 k t

/-- Measurability of `kklCoefficients`. -/
theorem kklCoefficients_measurable {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    {P : Measure Ω} (hX : IsMQM X P) {a b : ℝ} (hab : a < b) (k : ℕ) :
    Measurable (kklCoefficients hX hab k) := (kkl_spec hX hab).2.2.2.1 k

/-- Square-integrability of `kklCoefficients`. -/
theorem kklCoefficients_memLp {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    {P : Measure Ω} (hX : IsMQM X P) {a b : ℝ} (hab : a < b) (k : ℕ) :
    MemLp (kklCoefficients hX hab k) 2 P := (kkl_spec hX hab).2.2.2.2.1 k

/-- Zero expectation of `kklCoefficients`. -/
theorem kklCoefficients_mean_zero {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    {P : Measure Ω} (hX : IsMQM X P) {a b : ℝ} (hab : a < b) (k : ℕ) :
    (∫ ω, kklCoefficients hX hab k ω ∂P) = 0 := (kkl_spec hX hab).2.2.2.2.2.1 k

/-- Pairwise uncorrelatedness of `kklCoefficients` with variance `kklEigenvalues`. -/
theorem kklCoefficients_uncorrelated {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    {P : Measure Ω} (hX : IsMQM X P) {a b : ℝ} (hab : a < b) (j k : ℕ) :
    (∫ ω, kklCoefficients hX hab j ω * kklCoefficients hX hab k ω ∂P) =
      if j = k then kklEigenvalues hX hab k else 0 := (kkl_spec hX hab).2.2.2.2.2.2.1 j k

/-- Exact pointwise $L^2$ error identity for the $N$-term KKL truncation on $[a, b]$. -/
theorem kkl_L2_error_eq {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    {P : Measure Ω} (hX : IsMQM X P) {a b : ℝ} (hab : a < b) (N : ℕ) (t : Set.Icc a b) :
    (∫ ω, (centerProcess X P t.1 ω -
      ∑ k ∈ Finset.range N, kklCoefficients hX hab k ω * kklEigenfunctions hX hab k t.1) ^ 2 ∂P) =
      (∫ ω, centerProcess X P t.1 ω * centerProcess X P t.1 ω ∂P) -
        ∑ k ∈ Finset.range N,
          kklEigenvalues hX hab k * kklEigenfunctions hX hab k t.1 *
            kklEigenfunctions hX hab k t.1 :=
  (kkl_spec hX hab).2.2.2.2.2.2.2.2.2.2.1 N t

/-- Uniform convergence on $[a, b] \times [a, b]$ of the Mercer covariance expansion. -/
theorem kkl_tendstoUniformlyOn_twoPoint {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    {P : Measure Ω} (hX : IsMQM X P) {a b : ℝ} (hab : a < b) :
    TendstoUniformlyOn
      (fun N (p : ℝ × ℝ) ↦ ∑ k ∈ Finset.range N,
        kklEigenvalues hX hab k * kklEigenfunctions hX hab k p.1 *
          kklEigenfunctions hX hab k p.2)
      (fun p : ℝ × ℝ ↦ ∫ ω, centerProcess X P p.1 ω * centerProcess X P p.2 ω ∂P)
      atTop (Set.Icc a b ×ˢ Set.Icc a b) := (kkl_spec hX hab).2.2.2.2.2.2.2.2.2.2.2.1

/-- Uniform-in-$t$ $L^2$ convergence on $[a, b]$ of the centered KKL expansion. -/
theorem kkl_tendstoUniformlyOn {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    {P : Measure Ω} (hX : IsMQM X P) {a b : ℝ} (hab : a < b) :
    TendstoUniformlyOn
      (fun N t ↦ ∫ ω,
        (centerProcess X P t ω -
          ∑ k ∈ Finset.range N, kklCoefficients hX hab k ω * kklEigenfunctions hX hab k t) ^ 2
        ∂P)
      0 atTop (Set.Icc a b) := (kkl_spec hX hab).2.2.2.2.2.2.2.2.2.2.2.2


end QuantumUniversalApproximation

end Papers.arxiv_2504_05462
