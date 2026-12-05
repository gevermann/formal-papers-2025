module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivam Dubey, Mrinal Kanti Roychowdhury,
   Saurabh Verma, "Quantization dimension for a generalized inhomogeneous bi-Lipschitz iterated
   function system", arXiv:2503.11105 (v2), https://arxiv.org/abs/2503.11105v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11105.ConformalQuantization
public import Papers.arxiv_2503_11105.QuantizationPreliminaries
public import Papers.arxiv_2503_11105.WordStopping

/-!
# Main Result: Quantization Dimension Bounds for Generalized Inhomogeneous Bi-Lipschitz IFS

This module formalizes Section 3 of Shivam Dubey, Mrinal Kanti Roychowdhury, and Saurabh Verma,
*"Quantization dimension for a generalized inhomogeneous bi-Lipschitz iterated function system"*
(`arXiv:2503.11105v2`):

* Measure support helper (`condensationMeasure_compl_eq_zero`): any condensation measure $\mu$ on
  an inhomogeneous attractor $K = \bigcup_i f_i(K) \cup C$ with $\nu(C^c) = 0$ satisfies
  $\mu(K^c) = 0$.
* Section 3 stopping-word antichains (lines 394–405, Equations (11) `\label{eq98}` and (12)
  `\label{eq99}`): the minimum scale $\xi_r$ (`condensationMinScale`), the upper bi-Lipschitz
  stopping-word antichain $\Gamma_n^r$ (`condensationUpperAntichain`), the prefix set $\Phi_n^r$
  (`condensationPrefixSet`), the relative conformal stopping-word antichains $\Gamma_n^r(\omega)$
  (`conformalRelAntichain`), and the total antichain cardinality $\psi_{n,r}$
  (`condensationAntichainCount`) on the canonical `Dynamics.IsConformalIFS` carrier.
* Lemma 3.3 (lines 406–409): Decomposition of the inhomogeneous attractor $K$ along $\Gamma_n^r$
  and $\Phi_n^r$.
* Lemma 3.4 (`\label{lemma99}`, lines 410–439) and Equation (13) (`\label{eq19}`, line 448):
  Upper bound on the $\psi_{n,r}$-th quantization error $V_{\psi_{n,r}, r}(\mu)$ of order $r$.
* Proposition 3.5 (`\label{prop00}`, lines 440–465): Uniform upper bound on
  $n (V_{n,r}(\mu))^{s / r}$ for all $s > \max\{l_r, k_r\}$, yielding
  $\overline{D}_r(\mu) \le \max\{l_r, k_r\}$.
* Remark 3.2 (`\label{rem30}`, Equation (10) `\label{Sh1}`, lines 384–393): General lower bound
  $\max\{d_r, \underline{D}_r(\nu)\} \le \underline{D}_r(\mu)$ for any bi-Lipschitz condensation
  system satisfying the Strong Separation Condition.
* Theorem 3.1 (`\label{thm1}`, lines 370–381 and 466–472): The main two-sided quantization
  dimension inequality
  $\max\{d_r, D_r(\nu)\} \le \underline{D}_r(\mu) \le \overline{D}_r(\mu) \le
  \max\{l_r, D_r(\nu)\}$.

## Main declarations

* `Papers.arxiv_2503_11105.condensationMeasure_compl_eq_zero`
* `Papers.arxiv_2503_11105.condensationMinScale`
* `Papers.arxiv_2503_11105.condensationUpperAntichain`
* `Papers.arxiv_2503_11105.condensationPrefixSet`
* `Papers.arxiv_2503_11105.conformalRelAntichain`
* `Papers.arxiv_2503_11105.condensationAntichainCount`
* `Papers.arxiv_2503_11105.lemma3_3_inhomogeneousAttractor_decomp`
* `Papers.arxiv_2503_11105.lemma3_4_quantizationError_le`
* `Papers.arxiv_2503_11105.lemma3_4_and_eq19_exists_const`
* `Papers.arxiv_2503_11105.prop3_5_quantizationError_rpow_eventually_bdd`
* `Papers.arxiv_2503_11105.remark3_2_max_le_lowerQuantizationDim`
* `Papers.arxiv_2503_11105.thm1_lower_bound`
* `Papers.arxiv_2503_11105.thm1_quantizationDim_bounds`
-/

public section

namespace Papers.arxiv_2503_11105

open MeasureTheory Filter Topology Set Metric Dynamics

variable {X : Type*} {ι : Type*}

/-! ### 1. Section 3 Stopping-Word Antichains and Lemma 3.3 -/

/-- Any condensation probability measure $\mu$ associated with an inhomogeneous attractor
$K = \bigcup_{i \in \iota} f_i(K) \cup C$ and condensation component $\nu$ supported on $C$
($\nu(C^c) = 0$) is supported on $K$ ($\mu(K^c) = 0$). -/
theorem condensationMeasure_compl_eq_zero
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [Fintype ι]
    {f : ι → X → X} {a b : ι → ℝ} {p₀ : ℝ} {p : ι → ℝ} {C K : Set X} {ν μ : Measure X}
    (hK : IsInhomogeneousAttractor f C K) (hf : IsBiLipschitzIFS f a b)
    (hp : IsCondensationWeights p₀ p) (hμ : IsCondensationMeasure f p₀ p ν μ)
    (hνC : ν Cᶜ = 0) :
    μ Kᶜ = 0 := by
  have : IsProbabilityMeasure μ := (isCondensationMeasure_iff.mp hμ).1
  have hKc_meas : MeasurableSet Kᶜ := hK.isCompact_K.isClosed.measurableSet.compl
  have hνKc : ν Kᶜ = 0 := measure_mono_null (compl_subset_compl.mpr hK.subset_C) hνC
  have hμ_map_le : ∀ i : ι, (μ.map (f i)) Kᶜ ≤ μ Kᶜ := fun i ↦ by
    rw [Measure.map_apply (hf.measurable i) hKc_meas]
    exact measure_mono fun x hx hxK ↦ hx (hK.image_subset_K i ⟨x, hxK, rfl⟩)
  have hμ_le : μ Kᶜ ≤ ENNReal.ofReal (1 - p₀) * μ Kᶜ := by
    have h_eq := congrArg (fun m : Measure X ↦ m Kᶜ) (isCondensationMeasure_iff.mp hμ).2
    simp only [add_apply, finset_sum_measure_apply, smul_apply, smul_eq_mul, hνKc,
      mul_zero, add_zero] at h_eq
    calc
      μ Kᶜ = ∑ i : ι, ENNReal.ofReal (p i) * (μ.map (f i)) Kᶜ := h_eq
      _ ≤ ∑ i : ι, ENNReal.ofReal (p i) * μ Kᶜ :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hμ_map_le i) (by positivity)
      _ = (∑ i : ι, ENNReal.ofReal (p i)) * μ Kᶜ := (Finset.sum_mul _ _ _).symm
      _ = ENNReal.ofReal (1 - p₀) * μ Kᶜ := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hp.p_nonneg i), hp.sum_p_eq]
  have h_toReal : (μ Kᶜ).toReal ≤ (1 - p₀) * (μ Kᶜ).toReal := by
    have h1 := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ Kᶜ)) hμ_le
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hp.p₀_le_one)] at h1
  have h_nonpos : (μ Kᶜ).toReal * p₀ ≤ 0 := by linarith
  have h_real_zero : (μ Kᶜ).toReal = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_left h_nonpos hp.p₀_pos) ENNReal.toReal_nonneg
  exact ((ENNReal.toReal_eq_zero_iff (μ Kᶜ)).mp h_real_zero).resolve_right (measure_ne_top μ Kᶜ)

theorem wordProd_mul_rpow {p w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (r : ℝ) (ω : Word ι) :
    wordProd (fun i : ι ↦ p i * (w i) ^ r) ω = wordProd p ω * (wordProd w ω) ^ r := by
  induction ω with
  | nil => simp
  | cons i u ih =>
    simp only [wordProd_cons, ih]; rw [Real.mul_rpow (hw i) (wordProd_nonneg hw u)]; ring

private lemma mul_rpow_pos_and_lt_one [PseudoMetricSpace X] [Fintype ι]
    {f : ι → X → X} {a b : ι → ℝ} {p₀ : ℝ} {p : ι → ℝ}
    (hf : IsBiLipschitzIFS f a b) (hp : IsCondensationWeights p₀ p) {r : ℝ} (hr : 0 < r) :
    (∀ i, 0 < p i * (b i) ^ r) ∧ (∀ i, p i * (b i) ^ r < 1) :=
  ⟨fun i ↦ mul_pos (hp.p_pos i) (Real.rpow_pos_of_pos (hf.b_pos i) r), fun i ↦ by
    have hb1 : (b i) ^ r < 1 := Real.rpow_lt_one (hf.b_nonneg i) (hf.b_lt_one i) hr
    nlinarith [hp.p_lt_one i, hp.p_pos i]⟩

section ConformalAntichainsDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype ι] [Nonempty ι] {κ : Type*} [Fintype κ] [Nonempty κ] [MeasurableSpace κ]

/-- The minimum scale constant
$\xi_r = \min\{\min_{j \in \kappa} \|g_j'\|^r \hat{\nu}[j], \min_{i \in \iota} p_i b_i^r\}$
defined at the start of Section 3 (`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:394`). -/
noncomputable def condensationMinScale
    (p b : ι → ℝ) (g : κ → E → E) (V : Set E) (ν_hat : Measure (ℕ → κ)) (r : ℝ) : ℝ :=
  min (minConformalSingletonWeight g V ν_hat r)
    (Finset.univ.inf' Finset.univ_nonempty (fun i : ι ↦ p i * (b i) ^ r))

theorem condensationMinScale_def
    (p b : ι → ℝ) (g : κ → E → E) (V : Set E) (ν_hat : Measure (ℕ → κ)) (r : ℝ) :
    condensationMinScale p b g V ν_hat r = min (minConformalSingletonWeight g V ν_hat r)
      (Finset.univ.inf' Finset.univ_nonempty (fun i : ι ↦ p i * (b i) ^ r)) := by rfl

theorem condensationMinScale_le_minConformalSingletonWeight
    (p b : ι → ℝ) (g : κ → E → E) (V : Set E) (ν_hat : Measure (ℕ → κ)) (r : ℝ) :
    condensationMinScale p b g V ν_hat r ≤ minConformalSingletonWeight g V ν_hat r :=
  min_le_left _ _

theorem condensationMinScale_le_mul_rpow
    (p b : ι → ℝ) (g : κ → E → E) (V : Set E) (ν_hat : Measure (ℕ → κ)) (r : ℝ) (i : ι) :
    condensationMinScale p b g V ν_hat r ≤ p i * (b i) ^ r :=
  (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))

/-- The finite maximal antichain $\Gamma_n^r = \{\omega \in \Sigma^* : p_\omega b_\omega^r \le
\xi_r^n < p_{\omega_-} b_{\omega_-}^r\}$ in $\Sigma^* = \iota^*$ at scale $\xi_r^n$ (Section 3,
`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:395`). -/
noncomputable def condensationUpperAntichain
    (p b : ι → ℝ) (g : κ → E → E) (V : Set E) (ν_hat : Measure (ℕ → κ)) (r : ℝ) (n : ℕ) :
    Finset (Word ι) :=
  wordStoppingWords (fun i : ι ↦ p i * (b i) ^ r) ((condensationMinScale p b g V ν_hat r) ^ n)

theorem condensationUpperAntichain_def
    (p b : ι → ℝ) (g : κ → E → E) (V : Set E) (ν_hat : Measure (ℕ → κ)) (r : ℝ) (n : ℕ) :
    condensationUpperAntichain p b g V ν_hat r n =
      wordStoppingWords (fun i : ι ↦ p i * (b i) ^ r)
        ((condensationMinScale p b g V ν_hat r) ^ n) := by rfl

/-- Equation (11) (`\label{eq98}`, `QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:398`): The finite
set $\Phi_n^r$ of strict prefixes of $\Gamma_n^r$, given by $\Phi_n^r = (\bigcup_{m <
m_{\Gamma_n^r}} \Sigma^m) \cup \Delta_{\Gamma_n^r}^*$. -/
noncomputable def condensationPrefixSet
    (p b : ι → ℝ) (g : κ → E → E) (V : Set E) (ν_hat : Measure (ℕ → κ)) (r : ℝ) (n : ℕ) :
    Finset (Word ι) :=
  wordStoppingPrefixes (fun i : ι ↦ p i * (b i) ^ r) ((condensationMinScale p b g V ν_hat r) ^ n)

theorem condensationPrefixSet_def
    (p b : ι → ℝ) (g : κ → E → E) (V : Set E) (ν_hat : Measure (ℕ → κ)) (r : ℝ) (n : ℕ) :
    condensationPrefixSet p b g V ν_hat r n =
      wordStoppingPrefixes (fun i : ι ↦ p i * (b i) ^ r)
        ((condensationMinScale p b g V ν_hat r) ^ n) := by rfl

/-- The relative conformal maximal antichain $\Gamma_n^r(\omega) \subseteq \Sigma_1^*$ for
$\omega \in \Phi_n^r$ at relative threshold $\xi_r^n / (p_\omega b_\omega^r)$
(Section 3, `QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:401`). -/
noncomputable def conformalRelAntichain
    (p b : ι → ℝ) (g : κ → E → E) (V : Set E) (ν_hat : Measure (ℕ → κ)) (r : ℝ) (n : ℕ)
    (ω : Word ι) : Finset (Word κ) :=
  conformalStoppingWords g V ν_hat r
    ((condensationMinScale p b g V ν_hat r) ^ n / (wordProd p ω * (wordProd b ω) ^ r))

theorem conformalRelAntichain_def
    (p b : ι → ℝ) (g : κ → E → E) (V : Set E) (ν_hat : Measure (ℕ → κ)) (r : ℝ) (n : ℕ)
    (ω : Word ι) :
    conformalRelAntichain p b g V ν_hat r n ω = conformalStoppingWords g V ν_hat r
      ((condensationMinScale p b g V ν_hat r) ^ n / (wordProd p ω * (wordProd b ω) ^ r)) := by rfl

/-- Equation (12) (`\label{eq99}`, `QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:404`): The total
antichain cardinality $\psi_{n,r} := |\Gamma_n^r| + \sum_{\omega \in \Phi_n^r}
|\Gamma_n^r(\omega)|$. -/
noncomputable def condensationAntichainCount
    (p b : ι → ℝ) (g : κ → E → E) (V : Set E) (ν_hat : Measure (ℕ → κ)) (r : ℝ) (n : ℕ) : ℕ :=
  (condensationUpperAntichain p b g V ν_hat r n).card +
    ∑ ω ∈ condensationPrefixSet p b g V ν_hat r n,
      (conformalRelAntichain p b g V ν_hat r n ω).card

theorem condensationAntichainCount_def
    (p b : ι → ℝ) (g : κ → E → E) (V : Set E) (ν_hat : Measure (ℕ → κ)) (r : ℝ) (n : ℕ) :
    condensationAntichainCount p b g V ν_hat r n =
      (condensationUpperAntichain p b g V ν_hat r n).card +
        ∑ ω ∈ condensationPrefixSet p b g V ν_hat r n,
          (conformalRelAntichain p b g V ν_hat r n ω).card := by rfl

end ConformalAntichainsDefs

section ConformalAntichains

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Fintype ι] [Nonempty ι] {κ : Type*} [Fintype κ]
  [Nonempty κ] [MeasurableSpace κ]
  {f : ι → E → E} {a b : ι → ℝ} {p₀ : ℝ} {p : ι → ℝ}
  {g : κ → E → E} {S V : Set E} {ν_hat : Measure (ℕ → κ)} {L c : ℝ}

theorem condensationMinScale_pos [Nontrivial E]
    (hf : IsBiLipschitzIFS f a b) (hp : IsCondensationWeights p₀ p)
    (hg : IsConformalIFS g S V) (hν : IsBoundedDistortionCodeMeasure ν_hat L)
    (r : ℝ) : 0 < condensationMinScale p b g V ν_hat r := by
  rw [condensationMinScale_def]
  refine lt_min (minConformalSingletonWeight_pos hg hν r) (Finset.lt_inf'_iff _ |>.mpr ?_)
  exact fun i _ ↦ mul_pos (hp.p_pos i) (Real.rpow_pos_of_pos (hf.b_pos i) r)

theorem condensationMinScale_lt_one
    (hg : IsConformalIFS g S V) (hν : IsBoundedDistortionCodeMeasure ν_hat L)
    (p b : ι → ℝ) {r : ℝ} (hr : 0 < r) : condensationMinScale p b g V ν_hat r < 1 :=
  (min_le_left _ _).trans_lt (minConformalSingletonWeight_lt_one hg hν hr)

private lemma condensationMinScale_pow_mem_Ioc [Nontrivial E]
    (hf : IsBiLipschitzIFS f a b) (hp : IsCondensationWeights p₀ p)
    (hg : IsConformalIFS g S V) (hν : IsBoundedDistortionCodeMeasure ν_hat L)
    {r : ℝ} (hr : 0 < r) (n : ℕ) :
    (condensationMinScale p b g V ν_hat r) ^ n ∈ Ioc (0 : ℝ) 1 :=
  have hξ0 := condensationMinScale_pos hf hp hg hν r
  ⟨pow_pos hξ0 n, pow_le_one₀ hξ0.le (condensationMinScale_lt_one hg hν p b hr).le⟩

theorem isFiniteMaxAntichain_condensationUpperAntichain [Nontrivial E]
    (hf : IsBiLipschitzIFS f a b) (hp : IsCondensationWeights p₀ p)
    (hg : IsConformalIFS g S V) (hν : IsBoundedDistortionCodeMeasure ν_hat L)
    {r : ℝ} (hr : 0 < r) (n : ℕ) :
    IsFiniteMaxAntichain (condensationUpperAntichain p b g V ν_hat r n) :=
  let ⟨hq0, hq1⟩ := mul_rpow_pos_and_lt_one hf hp hr
  isFiniteMaxAntichain_wordStoppingWords hq0 hq1
    (condensationMinScale_pow_mem_Ioc hf hp hg hν hr n)

theorem wordProd_condensationUpperAntichain_bounds [Nontrivial E]
    (hf : IsBiLipschitzIFS f a b) (hp : IsCondensationWeights p₀ p)
    (hg : IsConformalIFS g S V) (hν : IsBoundedDistortionCodeMeasure ν_hat L)
    {r : ℝ} (hr : 0 < r) {n : ℕ} {ω : Word ι}
    (hω : ω ∈ condensationUpperAntichain p b g V ν_hat r n) :
    (condensationMinScale p b g V ν_hat r) ^ (n + 1) < wordProd p ω * (wordProd b ω) ^ r ∧
      wordProd p ω * (wordProd b ω) ^ r ≤ (condensationMinScale p b g V ν_hat r) ^ n := by
  obtain ⟨hq0, hq1⟩ := mul_rpow_pos_and_lt_one hf hp hr
  have hξ0 := condensationMinScale_pos hf hp hg hν r
  have hbounds := wordProd_wordStoppingWords_bounds hq0 hq1
    (condensationMinScale_pow_mem_Ioc hf hp hg hν hr n) hω
  rw [wordProd_mul_rpow hf.b_nonneg r ω] at hbounds
  refine ⟨?_, hbounds.2⟩
  rw [pow_succ']
  exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (pow_nonneg hξ0.le n)).trans_lt hbounds.1

/-- Verification of Equation (11) (`\label{eq98}`,
`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:398`): $\Phi_n^r = (\bigcup_{m < m_{\Gamma_n^r}}
\Sigma^m) \cup \Delta_{\Gamma_n^r}^*$. -/
theorem coe_condensationPrefixSet_eq [Nontrivial E]
    (hf : IsBiLipschitzIFS f a b) (hp : IsCondensationWeights p₀ p)
    (hg : IsConformalIFS g S V) (hν : IsBoundedDistortionCodeMeasure ν_hat L)
    {r : ℝ} (hr : 0 < r) (n : ℕ) :
    ((condensationPrefixSet p b g V ν_hat r n : Finset (Word ι)) : Set (Word ι)) =
      (⋃ m < minAntichainLen (condensationUpperAntichain p b g V ν_hat r n), wordsOfLength ι m) ∪
        antichainStem (condensationUpperAntichain p b g V ν_hat r n) :=
  let ⟨hq0, hq1⟩ := mul_rpow_pos_and_lt_one hf hp hr
  coe_wordStoppingPrefixes_eq_antichainStem_union hq0 hq1
    (condensationMinScale_pow_mem_Ioc hf hp hg hν hr n)

/-- Observation following Equation (11) (`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:400`): For
every $\omega \in \Phi_n^r$, $p_\omega b_\omega^r > \xi_r^n$ (and in particular $p_\omega b_\omega^r
\ge \xi_r^n$). -/
theorem condensationPrefixSet_wordProd_gt [Nontrivial E]
    (hf : IsBiLipschitzIFS f a b) (hp : IsCondensationWeights p₀ p)
    (hg : IsConformalIFS g S V) (hν : IsBoundedDistortionCodeMeasure ν_hat L)
    {r : ℝ} (hr : 0 < r) {n : ℕ} {ω : Word ι}
    (hω : ω ∈ condensationPrefixSet p b g V ν_hat r n) :
    (condensationMinScale p b g V ν_hat r) ^ n < wordProd p ω * (wordProd b ω) ^ r := by
  obtain ⟨hq0, hq1⟩ := mul_rpow_pos_and_lt_one hf hp hr
  rw [condensationPrefixSet_def] at hω
  have h1 := (mem_wordStoppingPrefixes_iff hq0 hq1
    (condensationMinScale_pow_mem_Ioc hf hp hg hν hr n).1 ω).mp hω
  rwa [wordProd_mul_rpow hf.b_nonneg r ω] at h1

theorem isFiniteMaxAntichain_conformalRelAntichain [Nontrivial E]
    (hf : IsBiLipschitzIFS f a b) (hp : IsCondensationWeights p₀ p)
    (hg : IsConformalIFS g S V) (hν : IsBoundedDistortionCodeMeasure ν_hat L)
    {r : ℝ} (hr : 0 < r) (n : ℕ) (ω : Word ι) :
    IsFiniteMaxAntichain (conformalRelAntichain p b g V ν_hat r n ω) := by
  have hξ_pos := pow_pos (condensationMinScale_pos hf hp hg hν r) n
  have hpb_pos :=
    mul_pos (wordProd_pos hp.p_pos ω) (Real.rpow_pos_of_pos (wordProd_pos hf.b_pos ω) r)
  exact isFiniteMaxAntichain_conformalStoppingWords hg hν hr (div_pos hξ_pos hpb_pos)

theorem conformalRelAntichain_weight_bounds [Nontrivial E]
    (hf : IsBiLipschitzIFS f a b) (hp : IsCondensationWeights p₀ p)
    (hg : IsConformalIFS g S V) (hν : IsBoundedDistortionCodeMeasure ν_hat L)
    (hc : 1 ≤ c)
    (hbdp : ∀ w : Word κ, ∀ x ∈ V, ∀ y ∈ V,
      ‖fderiv ℝ (wordMap g w) y‖ ≤ c * ‖fderiv ℝ (wordMap g w) x‖)
    {r : ℝ} (hr : 0 < r) {n : ℕ} {ω : Word ι}
    (hω : ω ∈ condensationPrefixSet p b g V ν_hat r n) {τ : Word κ}
    (hτ : τ ∈ conformalRelAntichain p b g V ν_hat r n ω) :
    (c ^ r * L)⁻¹ * (condensationMinScale p b g V ν_hat r) ^ (n + 1) ≤
        wordProd p ω * (wordProd b ω) ^ r * conformalCylinderWeight g V ν_hat r τ ∧
      wordProd p ω * (wordProd b ω) ^ r * conformalCylinderWeight g V ν_hat r τ ≤
        (condensationMinScale p b g V ν_hat r) ^ n := by
  have hξ0 := condensationMinScale_pos hf hp hg hν r
  have hξn_pos : 0 < (condensationMinScale p b g V ν_hat r) ^ n := pow_pos hξ0 n
  have hpb_gt := condensationPrefixSet_wordProd_gt hf hp hg hν hr hω
  have hpb_pos : 0 < wordProd p ω * (wordProd b ω) ^ r := hξn_pos.trans hpb_gt
  have hu_mem : (condensationMinScale p b g V ν_hat r) ^ n / (wordProd p ω * (wordProd b ω) ^ r) ∈
      Ioc (0 : ℝ) 1 := ⟨div_pos hξn_pos hpb_pos, (div_le_one hpb_pos).mpr hpb_gt.le⟩
  have hbounds :=
    conformalCylinderWeight_conformalStoppingWords_bounds hg hν hc hbdp hr hu_mem hτ
  refine ⟨?_, (le_div_iff₀' hpb_pos).mp hbounds.2⟩
  have h1 := mul_le_mul_of_nonneg_left hbounds.1 hpb_pos.le
  rw [← mul_assoc, mul_comm (wordProd p ω * (wordProd b ω) ^ r),
    mul_assoc, mul_div_cancel₀ _ hpb_pos.ne'] at h1
  have hcL_pos : 0 < c ^ r * L :=
    mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hc) r) hν.L_pos
  have h_min_le := condensationMinScale_le_minConformalSingletonWeight p b g V ν_hat r
  rw [pow_succ', ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h_min_le (inv_nonneg.mpr hcL_pos.le)) hξn_pos.le).trans h1

theorem conformalRelAntichain_weight_le [Nontrivial E]
    (hf : IsBiLipschitzIFS f a b) (hp : IsCondensationWeights p₀ p)
    (hg : IsConformalIFS g S V) (hν : IsBoundedDistortionCodeMeasure ν_hat L)
    {r : ℝ} (hr : 0 < r) {n : ℕ} {ω : Word ι} {τ : Word κ}
    (hτ : τ ∈ conformalRelAntichain p b g V ν_hat r n ω) :
    wordProd p ω * (wordProd b ω) ^ r * conformalCylinderWeight g V ν_hat r τ ≤
      (condensationMinScale p b g V ν_hat r) ^ n := by
  have hξn_pos : 0 < (condensationMinScale p b g V ν_hat r) ^ n :=
    pow_pos (condensationMinScale_pos hf hp hg hν r) n
  have hpb_pos : 0 < wordProd p ω * (wordProd b ω) ^ r :=
    mul_pos (wordProd_pos hp.p_pos ω) (Real.rpow_pos_of_pos (wordProd_pos hf.b_pos ω) r)
  have hle := ((mem_conformalStoppingWords_iff hg hν hr (div_pos hξn_pos hpb_pos) τ).mp hτ).1
  exact (le_div_iff₀' hpb_pos).mp hle

theorem condensationAntichainCount_pos [Nontrivial E]
    (hf : IsBiLipschitzIFS f a b) (hp : IsCondensationWeights p₀ p)
    (hg : IsConformalIFS g S V) (hν : IsBoundedDistortionCodeMeasure ν_hat L)
    {r : ℝ} (hr : 0 < r) (n : ℕ) : 1 ≤ condensationAntichainCount p b g V ν_hat r n := by
  rw [condensationAntichainCount_def]
  have hΓ := isFiniteMaxAntichain_condensationUpperAntichain hf hp hg hν hr n
  have hcard : 1 ≤ (condensationUpperAntichain p b g V ν_hat r n).card :=
    Finset.card_pos.mpr hΓ.nonempty
  omega

/-- Lemma 3.3 (`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:406–409`):
For each $n \in \mathbb{N}$, the inhomogeneous attractor $K$ decomposes along $\Gamma_n^r$ as
$K = (\bigcup_{\omega \in \Gamma_n^r} f_\omega(K)) \cup
(\bigcup_{\omega \in \Delta_{\Gamma_n^r}^*} f_\omega(C)) \cup
(\bigcup_{m < l_{\Gamma_n^r}} \bigcup_{\omega \in \Sigma^m} f_\omega(C))$. -/
theorem lemma3_3_inhomogeneousAttractor_decomp [Nontrivial E]
    {C K : Set E} (hK : IsInhomogeneousAttractor f C K)
    (hf : IsBiLipschitzIFS f a b) (hp : IsCondensationWeights p₀ p)
    (hg : IsConformalIFS g S V) (hν : IsBoundedDistortionCodeMeasure ν_hat L)
    {r : ℝ} (hr : 0 < r) (n : ℕ) :
    K = (⋃ ω ∈ condensationUpperAntichain p b g V ν_hat r n, wordMap f ω '' K) ∪
      (⋃ ω ∈ antichainStem (condensationUpperAntichain p b g V ν_hat r n), wordMap f ω '' C) ∪
      (⋃ m < minAntichainLen (condensationUpperAntichain p b g V ν_hat r n),
        ⋃ ω ∈ wordsOfLength ι m, wordMap f ω '' C) :=
  inhomogeneousAttractor_antichain_decomp hK
    (isFiniteMaxAntichain_condensationUpperAntichain hf hp hg hν hr n)

/-- Compact form of Lemma 3.3 using Equation (11):
$K = (\bigcup_{\omega \in \Gamma_n^r} f_\omega(K)) \cup
(\bigcup_{\omega \in \Phi_n^r} f_\omega(C))$. -/
theorem lemma3_3_inhomogeneousAttractor_decomp_prefixSet [Nontrivial E]
    {C K : Set E} (hK : IsInhomogeneousAttractor f C K)
    (hf : IsBiLipschitzIFS f a b) (hp : IsCondensationWeights p₀ p)
    (hg : IsConformalIFS g S V) (hν : IsBoundedDistortionCodeMeasure ν_hat L)
    {r : ℝ} (hr : 0 < r) (n : ℕ) :
    K = (⋃ ω ∈ condensationUpperAntichain p b g V ν_hat r n, wordMap f ω '' K) ∪
      (⋃ ω ∈ condensationPrefixSet p b g V ν_hat r n, wordMap f ω '' C) := by
  have h1 := lemma3_3_inhomogeneousAttractor_decomp hK hf hp hg hν hr n
  have h2 := coe_condensationPrefixSet_eq hf hp hg hν hr n
  have h_union :
      (⋃ ω ∈ antichainStem (condensationUpperAntichain p b g V ν_hat r n), wordMap f ω '' C) ∪
        (⋃ m < minAntichainLen (condensationUpperAntichain p b g V ν_hat r n),
          ⋃ ω ∈ wordsOfLength ι m, wordMap f ω '' C) =
      ⋃ ω ∈ condensationPrefixSet p b g V ν_hat r n, wordMap f ω '' C := by
    change (⋃ ω ∈ antichainStem _, wordMap f ω '' C) ∪
        (⋃ m < minAntichainLen _, ⋃ ω ∈ wordsOfLength ι m, wordMap f ω '' C) =
      ⋃ ω ∈ ((condensationPrefixSet p b g V ν_hat r n : Finset (Word ι)) : Set (Word ι)),
        wordMap f ω '' C
    rw [h2, biUnion_union, union_comm]; congr 1; ext x; simp [mem_iUnion]
  exact h1.trans (by rw [union_assoc, h_union])

end ConformalAntichains

/-! ### 2. Lemma 3.4: Upper Bound on $V_{\psi_{n,r}, r}(\mu)$ -/

private lemma integrable_infDist_rpow_of_compl_eq_zero
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {K : Set X} (hK_compact : IsCompact K) (hK_ne : K.Nonempty) (hμK : μ Kᶜ = 0)
    {r : ℝ} (hr : 0 < r) {A : Set X} (hA : A.Nonempty) :
    Integrable (fun x : X ↦ (Metric.infDist x A) ^ r) μ := by
  obtain ⟨x₀, hx₀⟩ := hK_ne; obtain ⟨a₀, ha₀⟩ := hA
  have hcont : Continuous fun x : X ↦ (Metric.infDist x A) ^ r :=
    (Metric.continuous_infDist_pt (s := A)).rpow_const fun _ ↦ Or.inr hr.le
  refine (integrable_const ((Metric.diam K + dist x₀ a₀) ^ r)).mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_iff.mpr hμK] with x hxK
  rw [Real.norm_of_nonneg (Real.rpow_nonneg Metric.infDist_nonneg r)]
  refine Real.rpow_le_rpow Metric.infDist_nonneg ?_ hr.le
  have h_inf : Metric.infDist x A ≤ dist x a₀ := Metric.infDist_le_dist_of_mem ha₀
  linarith [Metric.dist_le_diam_of_mem hK_compact.isBounded hxK hx₀, dist_triangle x x₀ a₀]

private lemma integrable_sum_set_indicator
    [MeasurableSpace X] {α : Type*} (μ : Measure X) [IsFiniteMeasure μ]
    (Γ : Finset α) (E : α → Set X) (hE : ∀ a ∈ Γ, MeasurableSet (E a)) (Φ : α → ℝ) :
    Integrable (fun x ↦ ∑ a ∈ Γ, (E a).indicator (fun _ ↦ Φ a) x) μ := by
  classical
  induction Γ using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact ((integrable_const (Φ a)).indicator (hE a (Finset.mem_insert_self a s))).add
      (ih fun b hb ↦ hE b (Finset.mem_insert_of_mem hb))

private lemma integral_sum_set_indicator
    [MeasurableSpace X] {α : Type*} (μ : Measure X) [IsFiniteMeasure μ]
    (Γ : Finset α) (E : α → Set X) (hE : ∀ a ∈ Γ, MeasurableSet (E a)) (Φ : α → ℝ) :
    (∫ x, (∑ a ∈ Γ, (E a).indicator (fun _ ↦ Φ a) x) ∂μ) = ∑ a ∈ Γ, Φ a * μ.real (E a) := by
  classical
  induction Γ using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add ((integrable_const (Φ a)).indicator (hE a (Finset.mem_insert_self a s)))
        (integrable_sum_set_indicator μ s E (fun b hb ↦ hE b (Finset.mem_insert_of_mem hb)) Φ),
      ih (fun b hb ↦ hE b (Finset.mem_insert_of_mem hb)),
      integral_indicator_const (Φ a) (hE a (Finset.mem_insert_self a s)),
      smul_eq_mul, mul_comm (Φ a)]

section Lemma34

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [Fintype ι] [Nonempty ι] {κ : Type*}
  [Fintype κ] [Nontrivial κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
  {g : κ → E → E} {S V : Set E} {ν_hat : Measure (ℕ → κ)} {L : ℝ}
  {f : ι → E → E} {a b : ι → ℝ} {p₀ : ℝ} {p : ι → ℝ} {K : Set E} {μ : Measure E}

/-- Lemma 3.4 (`\label{lemma99}`, `QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:411`):
`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:411` prints the factor `c` in
$$V_{\psi_{n,r}, r}(\mu) \le d^*\Bigl(\sum_{\omega \in \Gamma_n^r} p_\omega b_\omega^r +
\sum_{\omega \in \Phi_n^r} \sum_{\tau \in \Gamma_n^r(\omega)} p_\omega b_\omega^r c
\|g_\tau'\|^r \hat{\nu}([\tau])\Bigr).$$
For a fixed distortion constant $c \ge 1$ from Eq. (5) (`\eqref{eq2000}`,
`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:278`),
raising $\mathrm{diam}(g_\tau(C)) \le c \|g_\tau'\| \mathrm{diam}(C)$ to the $r$-th power
(`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:419–420`) yields $c^r$; see
`lemma3_4_and_eq19_exists_const` for literal $c$. -/
theorem lemma3_4_quantizationError_le (hg : IsConformalIFS g S V)
    (hssc_g : SatisfiesSSC g hg.limitSet) (hν : IsBoundedDistortionCodeMeasure ν_hat L)
    (hssc : SatisfiesCondensationSSC f hg.limitSet K) (hf : IsBiLipschitzIFS f a b)
    (hp : IsCondensationWeights p₀ p) (hμ : IsCondensationMeasure f p₀ p (ν_hat.map hg.codingMap) μ)
    {c : ℝ} (hc : 1 ≤ c) (hdist : ∀ w : Word κ, ∀ x ∈ S, ∀ y ∈ S,
      dist (wordMap g w x) (wordMap g w y) ≤ c * derivSupNorm g V w * dist x y)
    {r : ℝ} (hr : 0 < r) (n : ℕ) :
    quantizationError μ r (condensationAntichainCount p b g V ν_hat r n) ≤
      max ((Metric.diam K) ^ r) ((Metric.diam hg.limitSet) ^ r) *
        ((∑ ω ∈ condensationUpperAntichain p b g V ν_hat r n,
            wordProd p ω * (wordProd b ω) ^ r) +
          ∑ ω ∈ condensationPrefixSet p b g V ν_hat r n,
            ∑ τ ∈ conformalRelAntichain p b g V ν_hat r n ω,
              wordProd p ω * (wordProd b ω) ^ r * c ^ r *
                conformalCylinderWeight g V ν_hat r τ) := by
  classical
  have : IsProbabilityMeasure μ := (isCondensationMeasure_iff.mp hμ).1
  have : IsProbabilityMeasure ν_hat := hν.isProbabilityMeasure
  have hπ_meas : Measurable hg.codingMap := measurable_codingMap_of_isConformalIFS hg
  have hνC : (ν_hat.map hg.codingMap) hg.limitSetᶜ = 0 :=
    limitSet_compl_map_codingMap_eq_zero hg ν_hat
  have hμK : μ Kᶜ = 0 :=
    condensationMeasure_compl_eq_zero hssc.toIsInhomogeneousAttractor hf hp hμ hνC
  have hC_comp : IsCompact hg.limitSet := isCompact_limitSet_of_isConformalIFS hg
  have hc_nonneg : 0 ≤ c := zero_le_one.trans hc
  set Γ_n := condensationUpperAntichain p b g V ν_hat r n
  set Φ_n := condensationPrefixSet p b g V ν_hat r n
  set Γ_rel := conformalRelAntichain p b g V ν_hat r n
  set d_star := max ((Metric.diam K) ^ r) ((Metric.diam hg.limitSet) ^ r)
  have hd_star_nonneg : 0 ≤ d_star := le_max_of_le_left (Real.rpow_nonneg Metric.diam_nonneg r)
  obtain ⟨x₀, hx₀⟩ := hssc.nonempty_K; obtain ⟨y₀, hy₀⟩ := hg.limitSet_nonempty
  let A : Finset E := Γ_n.image (fun ω ↦ wordMap f ω x₀) ∪
    Φ_n.biUnion (fun ω ↦ (Γ_rel ω).image (fun τ ↦ wordMap f ω (wordMap g τ y₀)))
  have hA_ne : A.Nonempty :=
    ((isFiniteMaxAntichain_condensationUpperAntichain hf hp hg hν hr n).nonempty.image _).mono
      Finset.subset_union_left
  have hA_card : A.card ≤ condensationAntichainCount p b g V ν_hat r n :=
    (Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le
      (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le)))
  refine (quantizationError_le_of_finset μ r hA_ne hA_card).trans ?_
  rw [quantizationDistortion_def]
  let E₁ : Word ι → Set E := fun ω ↦ wordMap f ω '' K
  let v₁ : Word ι → ℝ := fun ω ↦ d_star * (wordProd b ω) ^ r
  let S_pairs : Finset (Σ _ : Word ι, Word κ) := Φ_n.sigma Γ_rel
  let E₂ : (Σ _ : Word ι, Word κ) → Set E := fun p ↦ wordMap f p.1 '' (wordMap g p.2 '' hg.limitSet)
  let v₂ : (Σ _ : Word ι, Word κ) → ℝ :=
    fun p ↦ d_star * (wordProd b p.1) ^ r * c ^ r * (derivSupNorm g V p.2) ^ r
  have hE₁_meas : ∀ ω ∈ Γ_n, MeasurableSet (E₁ ω) := fun ω _ ↦
    (hssc.isCompact_K.image (continuous_wordMap hf.continuous ω)).isClosed.measurableSet
  have hCτ_comp : ∀ τ : Word κ, IsCompact (wordMap g τ '' hg.limitSet) := fun τ ↦
    hC_comp.image_of_continuousOn
      ((hg.wordMap_contDiffOn_V τ).continuousOn.mono (hg.limitSet_subset_X.trans hg.X_subset_V))
  have hE₂_meas : ∀ p ∈ S_pairs, MeasurableSet (E₂ p) := fun p _ ↦
    ((hCτ_comp p.2).image (continuous_wordMap hf.continuous p.1)).isClosed.measurableSet
  have hv₁_nonneg : ∀ ω, 0 ≤ v₁ ω := fun ω ↦
    mul_nonneg hd_star_nonneg (Real.rpow_nonneg (wordProd_nonneg hf.b_nonneg ω) r)
  have hv₂_nonneg : ∀ p, 0 ≤ v₂ p := fun p ↦
    mul_nonneg (mul_nonneg (mul_nonneg hd_star_nonneg
      (Real.rpow_nonneg (wordProd_nonneg hf.b_nonneg p.1) r))
      (Real.rpow_nonneg hc_nonneg r)) (Real.rpow_nonneg (derivSupNorm_nonneg g V p.2) r)
  have h_int_le : (∫ x, (Metric.infDist x (A : Set E)) ^ r ∂μ) ≤
      ∫ x, ((∑ ω ∈ Γ_n, (E₁ ω).indicator (fun _ ↦ v₁ ω) x) +
        (∑ p ∈ S_pairs, (E₂ p).indicator (fun _ ↦ v₂ p) x)) ∂μ := by
    refine integral_mono_ae
      (integrable_infDist_rpow_of_compl_eq_zero hssc.isCompact_K hssc.nonempty_K hμK hr
        (Finset.coe_nonempty.mpr hA_ne))
      ((integrable_sum_set_indicator μ Γ_n E₁ hE₁_meas v₁).add
        (integrable_sum_set_indicator μ S_pairs E₂ hE₂_meas v₂)) ?_
    filter_upwards [ae_iff.mpr hμK] with x hxK
    rw [lemma3_3_inhomogeneousAttractor_decomp_prefixSet
      hssc.toIsInhomogeneousAttractor hf hp hg hν hr n] at hxK
    rcases hxK with hx₁ | hx₂
    · simp only [mem_iUnion] at hx₁; obtain ⟨ω, hω, hxω⟩ := hx₁
      have h_dist : Metric.infDist x (A : Set E) ≤ wordProd b ω * Metric.diam K :=
        (Metric.infDist_le_dist_of_mem
          (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hω)))).trans
          ((Metric.dist_le_diam_of_mem
            (hssc.isCompact_K.image (continuous_wordMap hf.continuous ω)).isBounded
            hxω ⟨x₀, hx₀, rfl⟩).trans (hf.diam_image_wordMap_le ω hssc.isCompact_K.isBounded))
      have h_rpow : (Metric.infDist x (A : Set E)) ^ r ≤ v₁ ω :=
        ((Real.rpow_le_rpow Metric.infDist_nonneg h_dist hr.le).trans_eq
          (by rw [Real.mul_rpow (wordProd_nonneg hf.b_nonneg ω) Metric.diam_nonneg,
            mul_comm])).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
              (Real.rpow_nonneg (wordProd_nonneg hf.b_nonneg ω) r))
      have h_ind : v₁ ω ≤ ∑ ω' ∈ Γ_n, (E₁ ω').indicator (fun _ ↦ v₁ ω') x := by
        rw [(indicator_of_mem hxω (fun _ ↦ v₁ ω)).symm]
        exact Finset.single_le_sum (f := fun ω' ↦ (E₁ ω').indicator (fun _ ↦ v₁ ω') x)
          (fun ω' _ ↦ indicator_nonneg (fun _ _ ↦ hv₁_nonneg ω') x) hω
      have h_nn2 : 0 ≤ ∑ p ∈ S_pairs, (E₂ p).indicator (fun _ ↦ v₂ p) x :=
        Finset.sum_nonneg fun p _ ↦ indicator_nonneg (fun _ _ ↦ hv₂_nonneg p) x
      linarith
    · simp only [mem_iUnion] at hx₂; obtain ⟨ω, hω, y, hyC, rfl⟩ := hx₂
      obtain ⟨σ, rfl⟩ : y ∈ range hg.codingMap := hg.limitSet_def ▸ hyC
      obtain ⟨τ, hτ, hseq⟩ :=
        (isFiniteMaxAntichain_conformalRelAntichain hf hp hg hν hr n ω).exists_prefix σ
      have hy_cell : hg.codingMap σ ∈ wordMap g τ '' hg.limitSet := by
        refine ⟨hg.codingMap (seqShift^[τ.length] σ), mem_range_self _, ?_⟩
        conv_rhs =>
          rw [← seqAppendWord_seqRestrict_seqShift σ τ.length, hg.codingMap_seqAppendWord, hseq]
      have hx_E₂ : wordMap f ω (hg.codingMap σ) ∈ E₂ ⟨ω, τ⟩ := ⟨hg.codingMap σ, hy_cell, rfl⟩
      have ha_mem : wordMap f ω (wordMap g τ y₀) ∈ (A : Set E) :=
        Finset.mem_coe.mpr (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨ω, hω, Finset.mem_image_of_mem _ hτ⟩))
      have hdiam_Cτ : Metric.diam (wordMap g τ '' hg.limitSet) ≤
          c * derivSupNorm g V τ * Metric.diam hg.limitSet := by
        refine Metric.diam_le_of_forall_dist_le
          (mul_nonneg (mul_nonneg hc_nonneg (derivSupNorm_nonneg g V τ)) Metric.diam_nonneg) ?_
        rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
        exact (hdist τ u (hg.limitSet_subset_X hu) v (hg.limitSet_subset_X hv)).trans
          (mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem hC_comp.isBounded hu hv)
            (mul_nonneg hc_nonneg (derivSupNorm_nonneg g V τ)))
      have h_dist : Metric.infDist (wordMap f ω (hg.codingMap σ)) (A : Set E) ≤
          wordProd b ω * (c * derivSupNorm g V τ * Metric.diam hg.limitSet) :=
        (Metric.infDist_le_dist_of_mem ha_mem).trans ((Metric.dist_le_diam_of_mem
          ((hCτ_comp τ).image (continuous_wordMap hf.continuous ω)).isBounded hx_E₂
          ⟨wordMap g τ y₀, ⟨y₀, hy₀, rfl⟩, rfl⟩).trans
          ((hf.diam_image_wordMap_le ω (hCτ_comp τ).isBounded).trans
            (mul_le_mul_of_nonneg_left hdiam_Cτ (wordProd_nonneg hf.b_nonneg ω))))
      have h_rpow : (Metric.infDist (wordMap f ω (hg.codingMap σ)) (A : Set E)) ^ r ≤
          v₂ ⟨ω, τ⟩ := by
        have h1 : (Metric.infDist (wordMap f ω (hg.codingMap σ)) (A : Set E)) ^ r ≤
            (Metric.diam hg.limitSet) ^ r * (wordProd b ω) ^ r *
              c ^ r * (derivSupNorm g V τ) ^ r :=
          (Real.rpow_le_rpow Metric.infDist_nonneg h_dist hr.le).trans_eq <| by
            rw [Real.mul_rpow (wordProd_nonneg hf.b_nonneg ω)
                (mul_nonneg (mul_nonneg hc_nonneg (derivSupNorm_nonneg g V τ)) Metric.diam_nonneg),
              Real.mul_rpow (mul_nonneg hc_nonneg (derivSupNorm_nonneg g V τ)) Metric.diam_nonneg,
              Real.mul_rpow hc_nonneg (derivSupNorm_nonneg g V τ)]; ring
        exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _)
            (Real.rpow_nonneg (wordProd_nonneg hf.b_nonneg ω) r))
          (Real.rpow_nonneg hc_nonneg r)) (Real.rpow_nonneg (derivSupNorm_nonneg g V τ) r))
      have h_ind : v₂ ⟨ω, τ⟩ ≤
          ∑ p ∈ S_pairs, (E₂ p).indicator (fun _ ↦ v₂ p) (wordMap f ω (hg.codingMap σ)) := by
        rw [(indicator_of_mem hx_E₂ (fun _ ↦ v₂ ⟨ω, τ⟩)).symm]
        exact Finset.single_le_sum
          (f := fun p ↦ (E₂ p).indicator (fun _ ↦ v₂ p) (wordMap f ω (hg.codingMap σ)))
          (fun p _ ↦ indicator_nonneg (fun _ _ ↦ hv₂_nonneg p) _) (Finset.mem_sigma.mpr ⟨hω, hτ⟩)
      have h_nn1 : 0 ≤
        ∑ ω' ∈ Γ_n, (E₁ ω').indicator (fun _ ↦ v₁ ω') (wordMap f ω (hg.codingMap σ)) :=
        Finset.sum_nonneg fun ω' _ ↦ indicator_nonneg (fun _ _ ↦ hv₁_nonneg ω') _
      linarith
  refine h_int_le.trans ?_
  rw [integral_add (integrable_sum_set_indicator μ Γ_n E₁ hE₁_meas v₁)
      (integrable_sum_set_indicator μ S_pairs E₂ hE₂_meas v₂),
    integral_sum_set_indicator μ Γ_n E₁ hE₁_meas v₁,
    integral_sum_set_indicator μ S_pairs E₂ hE₂_meas v₂, mul_add, Finset.mul_sum, Finset.mul_sum]
  refine add_le_add (Finset.sum_le_sum fun ω _ ↦ ?_) ?_
  · dsimp [v₁, E₁]; rw [condensationMeasure_wordMap_image_K hssc hf hp hμ hμK hνC ω]
    ring_nf; exact le_rfl
  · simp only [S_pairs, Finset.sum_sigma]; refine Finset.sum_le_sum fun ω _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun τ _ ↦ ?_; dsimp [v₂, E₂]
    rw [condensationMeasure_wordMap_image_of_isCompact_sub_C hssc hf hp hμ hμK hνC ω
      (hg.image_wordMap_limitSet_subset τ) (hCτ_comp τ), Measure.real,
      Measure.map_apply hπ_meas (hCτ_comp τ).isClosed.measurableSet,
      preimage_wordMap_image_eq_wordCylinder hg hssc_g τ, conformalCylinderWeight_apply]
    have h_nn : 0 ≤ d_star * (wordProd b ω) ^ r * c ^ r * (derivSupNorm g V τ) ^ r *
        wordProd p ω * (ν_hat (PiNat.wordCylinder τ)).toReal :=
      mul_nonneg (mul_nonneg (hv₂_nonneg ⟨ω, τ⟩) (wordProd_nonneg hp.p_nonneg ω))
        (hν.cylinder_nonneg τ)
    nlinarith [hp.p₀_le_one]

/-- Equation (13) (`\label{eq19}`, `QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:448`):
`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:448` prints $V_{\psi_{n,r}, r}(\mu) \le d^* c \xi_r^n
\psi_{n,r}$. For a fixed distortion constant $c \ge 1$ from Eq. (5) (`\eqref{eq2000}`,
`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:278`), raising the diameter bound to the $r$-th power
(`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:419–420`) yields $c^r$; see
`lemma3_4_and_eq19_exists_const` for literal $c$. -/
theorem eq19_quantizationError_le (hg : IsConformalIFS g S V)
    (hssc_g : SatisfiesSSC g hg.limitSet) (hν : IsBoundedDistortionCodeMeasure ν_hat L)
    (hssc : SatisfiesCondensationSSC f hg.limitSet K) (hf : IsBiLipschitzIFS f a b)
    (hp : IsCondensationWeights p₀ p) (hμ : IsCondensationMeasure f p₀ p (ν_hat.map hg.codingMap) μ)
    {c : ℝ} (hc : 1 ≤ c) (hdist : ∀ w : Word κ, ∀ x ∈ S, ∀ y ∈ S,
      dist (wordMap g w x) (wordMap g w y) ≤ c * derivSupNorm g V w * dist x y)
    {r : ℝ} (hr : 0 < r) (n : ℕ) :
    quantizationError μ r (condensationAntichainCount p b g V ν_hat r n) ≤
      max ((Metric.diam K) ^ r) ((Metric.diam hg.limitSet) ^ r) * c ^ r *
        (condensationMinScale p b g V ν_hat r) ^ n *
        (condensationAntichainCount p b g V ν_hat r n : ℝ) := by
  refine (lemma3_4_quantizationError_le hg hssc_g hν hssc hf hp hμ hc hdist hr n).trans ?_
  set ξ := condensationMinScale p b g V ν_hat r
  have hc_ge_one : 1 ≤ c ^ r := Real.one_le_rpow hc hr.le
  have hξ_pos : 0 < ξ ^ n := pow_pos (condensationMinScale_pos hf hp hg hν r) n
  have h1 : ∑ ω ∈ condensationUpperAntichain p b g V ν_hat r n, wordProd p ω * (wordProd b ω) ^ r ≤
      ((condensationUpperAntichain p b g V ν_hat r n).card : ℝ) * (c ^ r * ξ ^ n) :=
    (Finset.sum_le_sum fun ω hω ↦ ((wordProd_condensationUpperAntichain_bounds hf hp hg hν hr
      hω).2).trans (le_mul_of_one_le_left hξ_pos.le hc_ge_one)).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul])
  have h2 : ∑ ω ∈ condensationPrefixSet p b g V ν_hat r n,
        ∑ τ ∈ conformalRelAntichain p b g V ν_hat r n ω,
          wordProd p ω * (wordProd b ω) ^ r * c ^ r * conformalCylinderWeight g V ν_hat r τ ≤
      (∑ ω ∈ condensationPrefixSet p b g V ν_hat r n,
        ((conformalRelAntichain p b g V ν_hat r n ω).card : ℝ)) * (c ^ r * ξ ^ n) := by
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun ω _ ↦ ?_
    refine (Finset.sum_le_sum fun τ hτ ↦ ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    rw [show wordProd p ω * (wordProd b ω) ^ r * c ^ r * conformalCylinderWeight g V ν_hat r τ =
      c ^ r * (wordProd p ω * (wordProd b ω) ^ r * conformalCylinderWeight g V ν_hat r τ) by ring]
    exact mul_le_mul_of_nonneg_left (conformalRelAntichain_weight_le hf hp hg hν hr hτ)
      (zero_le_one.trans hc_ge_one)
  refine (mul_le_mul_of_nonneg_left (add_le_add h1 h2)
    (le_max_of_le_left (Real.rpow_nonneg Metric.diam_nonneg r))).trans_eq ?_
  rw [condensationAntichainCount_def, Nat.cast_add, Nat.cast_sum]; ring

/-- Existential literal-$c$ form of Lemma 3.4 (`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:411`)
and Eq. (13) (`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:448`): for each $r > 0$, choosing $c =
\max\{c_0, c_0^r\} \ge 1$ from Eq. (5) (`\eqref{eq2000}`,
`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:278`) yields the two-sided distortion bound on $S$ and
both literal-$c$ bounds for all $n \in \mathbb{N}$. -/
theorem lemma3_4_and_eq19_exists_const (hg : IsConformalIFS g S V)
    (hssc_g : SatisfiesSSC g hg.limitSet) (hν : IsBoundedDistortionCodeMeasure ν_hat L)
    (hssc : SatisfiesCondensationSSC f hg.limitSet K) (hf : IsBiLipschitzIFS f a b)
    (hp : IsCondensationWeights p₀ p) (hμ : IsCondensationMeasure f p₀ p (ν_hat.map hg.codingMap) μ)
    {r : ℝ} (hr : 0 < r) :
    ∃ c : ℝ, 1 ≤ c ∧ (∀ w : Word κ, ∀ x ∈ S, ∀ y ∈ S,
        c⁻¹ * derivSupNorm g V w * dist x y ≤ dist (wordMap g w x) (wordMap g w y) ∧
        dist (wordMap g w x) (wordMap g w y) ≤ c * derivSupNorm g V w * dist x y) ∧
      (∀ n : ℕ, quantizationError μ r (condensationAntichainCount p b g V ν_hat r n) ≤
        max ((Metric.diam K) ^ r) ((Metric.diam hg.limitSet) ^ r) *
          ((∑ ω ∈ condensationUpperAntichain p b g V ν_hat r n,
              wordProd p ω * (wordProd b ω) ^ r) +
            ∑ ω ∈ condensationPrefixSet p b g V ν_hat r n,
              ∑ τ ∈ conformalRelAntichain p b g V ν_hat r n ω,
                wordProd p ω * (wordProd b ω) ^ r * c *
                  conformalCylinderWeight g V ν_hat r τ)) ∧
      (∀ n : ℕ, quantizationError μ r (condensationAntichainCount p b g V ν_hat r n) ≤
        max ((Metric.diam K) ^ r) ((Metric.diam hg.limitSet) ^ r) * c *
          (condensationMinScale p b g V ν_hat r) ^ n *
          (condensationAntichainCount p b g V ν_hat r n : ℝ)) := by
  obtain ⟨c₀, hc₀, hdist₀⟩ := hg.exists_dist_bounds; refine ⟨max c₀ (c₀ ^ r),
    le_max_of_le_left hc₀, fun w x hx y hy ↦ ⟨?_, ?_⟩, fun n ↦ ?_, fun n ↦ ?_⟩
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (inv_anti₀ (zero_lt_one.trans_le hc₀) (le_max_left _ _)) (derivSupNorm_nonneg g V w))
      dist_nonneg).trans (hdist₀ w x hx y hy).1
  · exact (hdist₀ w x hx y hy).2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (derivSupNorm_nonneg g V w)) dist_nonneg)
  · refine (lemma3_4_quantizationError_le hg hssc_g hν hssc hf hp hμ hc₀
      (fun w x hx y hy ↦ (hdist₀ w x hx y hy).2) hr n).trans (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (Finset.sum_le_sum fun ω _ ↦ Finset.sum_le_sum fun τ _ ↦
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _)
            (mul_nonneg (wordProd_nonneg hp.p_nonneg ω)
              (Real.rpow_nonneg (wordProd_nonneg hf.b_nonneg ω) r)))
            (conformalCylinderWeight_nonneg g V hν r τ)))
        (le_max_of_le_left (Real.rpow_nonneg Metric.diam_nonneg r)))
  · exact (eq19_quantizationError_le hg hssc_g hν hssc hf hp hμ hc₀
      (fun w x hx y hy ↦ (hdist₀ w x hx y hy).2) hr n).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _)
          (le_max_of_le_left (Real.rpow_nonneg Metric.diam_nonneg r)))
          (pow_nonneg (condensationMinScale_pos hf hp hg hν r).le n)) (Nat.cast_nonneg _))

end Lemma34

/-! ### 3. Proposition 3.5: Uniform Upper Bound on $n (V_{n,r}(\mu))^{s / r}$ -/

theorem sum_stoppingWords_and_stoppingPrefixes_rpow_eq_one
    [Fintype ι] [Nonempty ι] {q : ι → ℝ}
    (hq0 : ∀ i, 0 < q i) (hq1 : ∀ i, q i < 1) (t : ℝ) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) :
    (∑ w ∈ wordStoppingWords q u, (wordProd q w) ^ t) +
      (1 - ∑ i : ι, (q i) ^ t) * (∑ v ∈ wordStoppingPrefixes q u, (wordProd q v) ^ t) = 1 := by
  have htel := sum_wordStoppingPrefixes_telescoping hq0 hq1 hu (fun w ↦ (wordProd q w) ^ t)
  have hstep : ∀ v : Word ι, (∑ i : ι, (wordProd q (v ++ [i])) ^ t) - (wordProd q v) ^ t =
      ((∑ i : ι, (q i) ^ t) - 1) * (wordProd q v) ^ t := fun v ↦ by
    have h_sum :
        ∑ i : ι, (wordProd q (v ++ [i])) ^ t = (wordProd q v) ^ t * ∑ i : ι, (q i) ^ t := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [wordProd_append, wordProd_singleton,
        Real.mul_rpow (wordProd_nonneg (fun j ↦ (hq0 j).le) v) (hq0 i).le]
    rw [h_sum]; ring
  simp_rw [hstep, ← Finset.mul_sum, wordProd_nil, Real.one_rpow] at htel; linarith

theorem sum_stoppingWords_and_stoppingPrefixes_rpow_bounds
    [Fintype ι] [Nonempty ι] {q : ι → ℝ} (hq0 : ∀ i, 0 < q i) (hq1 : ∀ i, q i < 1) {t : ℝ}
    (hsum_lt : ∑ i : ι, (q i) ^ t < 1) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) :
    ∑ w ∈ wordStoppingWords q u, (wordProd q w) ^ t ≤ 1 ∧
      ∑ v ∈ wordStoppingPrefixes q u, (wordProd q v) ^ t ≤ 1 / (1 - ∑ i : ι, (q i) ^ t) := by
  have h_eq := sum_stoppingWords_and_stoppingPrefixes_rpow_eq_one hq0 hq1 t hu
  have hW_nn : 0 ≤ ∑ w ∈ wordStoppingWords q u, (wordProd q w) ^ t :=
    Finset.sum_nonneg fun w _ ↦ Real.rpow_nonneg (wordProd_nonneg (fun i ↦ (hq0 i).le) w) t
  have hT_nn : 0 ≤ ∑ v ∈ wordStoppingPrefixes q u, (wordProd q v) ^ t :=
    Finset.sum_nonneg fun v _ ↦ Real.rpow_nonneg (wordProd_nonneg (fun i ↦ (hq0 i).le) v) t
  exact ⟨by nlinarith, (le_div_iff₀' (sub_pos.mpr hsum_lt)).mpr (by linarith)⟩

/-- The antichain cardinality estimate in the proof of Proposition 3.5
(`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:455–457`):
For $s > \max\{l_r, k_r\}$ and $t = s / (r + s)$,
$$\psi_{n,r} ((c^r L)^{-1} \xi_r^{n + 1})^t \le
1 + \frac{(c^r L)^t}{(1 - e^{h(t)})(1 - \sum_{i \in \iota} (p_i b_i^r)^t)}.$$ -/
theorem condensationAntichainCount_mul_rpow_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    [Fintype ι] [Nonempty ι] {κ : Type*} [Fintype κ] [Nontrivial κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    {f : ι → E → E} {a b : ι → ℝ} {p₀ : ℝ} {p : ι → ℝ}
    {g : κ → E → E} {S V : Set E} {ν_hat : Measure (ℕ → κ)} {L c : ℝ}
    (hf : IsBiLipschitzIFS f a b) (hp : IsCondensationWeights p₀ p)
    (hg : IsConformalIFS g S V) (hν : IsBoundedDistortionCodeMeasure ν_hat L)
    (hc : 1 ≤ c)
    (hbdp : ∀ w : Word κ, ∀ x ∈ V, ∀ y ∈ V,
      ‖fderiv ℝ (wordMap g w) y‖ ≤ c * ‖fderiv ℝ (wordMap g w) x‖)
    {r s : ℝ} (hr : 0 < r)
    (hs : max (biLipschitzDimRoot p b r) (conformalDimRoot g V ν_hat r) < s) (n : ℕ) :
    (condensationAntichainCount p b g V ν_hat r n : ℝ) *
        ((c ^ r * L)⁻¹ * (condensationMinScale p b g V ν_hat r) ^ (n + 1)) ^ (s / (r + s)) ≤
      1 + (c ^ r * L) ^ (s / (r + s)) /
        ((1 - Real.exp (conformalPressure g V ν_hat r (s / (r + s)))) *
          (1 - ∑ i : ι, (p i * (b i) ^ r) ^ (s / (r + s)))) := by
  set t := s / (r + s)
  have hs_gt_k : conformalDimRoot g V ν_hat r < s := (le_max_right _ _).trans_lt hs
  have hs_pos : 0 < s := (conformalDimRoot_pos hg hν hr).trans hs_gt_k
  have ht_pos : 0 < t := div_pos hs_pos (by linarith)
  have hqb_lt := sum_rpow_lt_one_of_gt_biLipschitzDimRoot hr hp.p_pos hf.b_pos
    (sum_mul_rpow_lt_one_of_isCondensationWeights hp hf.b_pos hf.b_lt_one hr)
    ((le_max_left _ _).trans_lt hs)
  have hpress_neg := conformalPressure_neg_of_gt_conformalDimRoot hg hν hr hs_gt_k
  have hq0 : ∀ i, 0 < p i * (b i) ^ r :=
    fun i ↦ mul_pos (hp.p_pos i) (Real.rpow_pos_of_pos (hf.b_pos i) r)
  have hq1 : ∀ i, p i * (b i) ^ r < 1 := fun i ↦ by
    have hb1 : (b i) ^ r < 1 := Real.rpow_lt_one (hf.b_nonneg i) (hf.b_lt_one i) hr
    nlinarith [hp.p_lt_one i, hp.p_pos i]
  set ξ := condensationMinScale p b g V ν_hat r
  have hξ0 : 0 < ξ := condensationMinScale_pos hf hp hg hν r
  have hcL_ge_one : 1 ≤ c ^ r * L :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hc hr.le) hν.one_le_L
  have hcL_pos : 0 < c ^ r * L := zero_lt_one.trans_le hcL_ge_one
  have h_base_pos : 0 < (c ^ r * L)⁻¹ * ξ ^ (n + 1) :=
    mul_pos (inv_pos.mpr hcL_pos) (pow_pos hξ0 (n + 1))
  set Γ_n := condensationUpperAntichain p b g V ν_hat r n
  set Φ_n := condensationPrefixSet p b g V ν_hat r n
  set Γ_rel := conformalRelAntichain p b g V ν_hat r n
  have h_sw_bounds := sum_stoppingWords_and_stoppingPrefixes_rpow_bounds hq0 hq1 hqb_lt
    ⟨pow_pos hξ0 n, pow_le_one₀ hξ0.le (condensationMinScale_lt_one hg hν p b hr).le⟩
  have h_part1 : (Γ_n.card : ℝ) * ((c ^ r * L)⁻¹ * ξ ^ (n + 1)) ^ t ≤ 1 := by
    refine ((by rw [Finset.sum_const, nsmul_eq_mul] :
      (Γ_n.card : ℝ) * ((c ^ r * L)⁻¹ * ξ ^ (n + 1)) ^ t =
        ∑ _ω ∈ Γ_n, ((c ^ r * L)⁻¹ * ξ ^ (n + 1)) ^ t).trans_le
      (Finset.sum_le_sum fun ω hω ↦ ?_)).trans h_sw_bounds.1
    rw [wordProd_mul_rpow hf.b_nonneg r ω]
    exact Real.rpow_le_rpow h_base_pos.le
      ((mul_le_of_le_one_left (pow_nonneg hξ0.le _) (inv_le_one_of_one_le₀ hcL_ge_one)).trans
        (wordProd_condensationUpperAntichain_bounds hf hp hg hν hr hω).1.le) ht_pos.le
  have h_part2 : (∑ ω ∈ Φ_n, ((Γ_rel ω).card : ℝ)) * ((c ^ r * L)⁻¹ * ξ ^ (n + 1)) ^ t ≤
      (c ^ r * L) ^ t / ((1 - Real.exp (conformalPressure g V ν_hat r t)) *
        (1 - ∑ i : ι, (p i * (b i) ^ r) ^ t)) := by
    rw [Finset.sum_mul]
    calc
      ∑ ω ∈ Φ_n, ((Γ_rel ω).card : ℝ) * ((c ^ r * L)⁻¹ * ξ ^ (n + 1)) ^ t
        = ∑ ω ∈ Φ_n, ∑ _τ ∈ Γ_rel ω, ((c ^ r * L)⁻¹ * ξ ^ (n + 1)) ^ t :=
          Finset.sum_congr rfl fun ω _ ↦ by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ ω ∈ Φ_n, (wordProd (fun i : ι ↦ p i * (b i) ^ r) ω) ^ t *
            ∑ τ ∈ Γ_rel ω, (conformalCylinderWeight g V ν_hat r τ) ^ t := by
          refine Finset.sum_le_sum fun ω hω ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun τ hτ ↦ ?_
          have h_rpow := Real.rpow_le_rpow h_base_pos.le
            (conformalRelAntichain_weight_bounds hf hp hg hν hc hbdp hr hω hτ).1 ht_pos.le
          rwa [Real.mul_rpow (mul_nonneg (wordProd_nonneg hp.p_nonneg ω)
            (Real.rpow_nonneg (wordProd_nonneg hf.b_nonneg ω) r))
            (conformalCylinderWeight_nonneg g V hν r τ),
            ← wordProd_mul_rpow hf.b_nonneg r ω] at h_rpow
      _ ≤ (∑ ω ∈ Φ_n, (wordProd (fun i : ι ↦ p i * (b i) ^ r) ω) ^ t) *
            ((c ^ r * L) ^ t / (1 - Real.exp (conformalPressure g V ν_hat r t))) := by
          rw [Finset.sum_mul]; refine Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left
            (sum_conformalCylinderWeight_rpow_le_of_pressure_neg hg hν hc hbdp hr ht_pos.le
              hpress_neg (Γ_rel ω)) (Real.rpow_nonneg (wordProd_nonneg (fun i ↦ (hq0 i).le) ω) t)
      _ ≤ (1 / (1 - ∑ i : ι, (p i * (b i) ^ r) ^ t)) *
            ((c ^ r * L) ^ t / (1 - Real.exp (conformalPressure g V ν_hat r t))) :=
          mul_le_mul_of_nonneg_right h_sw_bounds.2
            (div_nonneg (Real.rpow_nonneg hcL_pos.le t)
              (sub_pos.mpr (Real.exp_lt_one_iff.mpr hpress_neg)).le)
      _ = (c ^ r * L) ^ t / ((1 - Real.exp (conformalPressure g V ν_hat r t)) *
            (1 - ∑ i : ι, (p i * (b i) ^ r) ^ t)) := by
          rw [one_div, inv_mul_eq_div, div_div, mul_comm (1 - _)]
  rw [condensationAntichainCount_def, Nat.cast_add, Nat.cast_sum, add_mul]
  exact add_le_add h_part1 h_part2

/-- Proposition 3.5 (`\label{prop00}`, `QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:440–465`): For
all $s > \max\{l_r, k_r\}$, $\limsup_{n \to \infty} n (V_{n,r}(\mu))^{s / r} < \infty$. Note that
`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:443` prints $\sum_i (p_i b_i)^{l_r/(r+l_r)} = 1$
omitting the exponent $r$ on $b_i$, whereas Theorem 3.1
(`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:380`) and the proof
(`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:450, 456`) use $\sum_i (p_i b_i^r)^{l_r/(r+l_r)} = 1$;
the literal $p_i b_i$ statement is refuted at $r = 1/2$ by `prop3_5_literal_pb_false` in
`CondensationExample.lean`. -/
theorem prop3_5_quantizationError_rpow_eventually_bdd
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    [Fintype ι] [Nonempty ι] {κ : Type*} [Fintype κ] [Nontrivial κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    {g : κ → E → E} {S V : Set E} {ν_hat : Measure (ℕ → κ)} {L : ℝ}
    {f : ι → E → E} {a b : ι → ℝ} {p₀ : ℝ} {p : ι → ℝ} {K : Set E} {μ : Measure E}
    (hg : IsConformalIFS g S V) (hssc_g : SatisfiesSSC g hg.limitSet)
    (hν : IsBoundedDistortionCodeMeasure ν_hat L)
    (hssc : SatisfiesCondensationSSC f hg.limitSet K) (hf : IsBiLipschitzIFS f a b)
    (hp : IsCondensationWeights p₀ p)
    (hμ : IsCondensationMeasure f p₀ p (ν_hat.map hg.codingMap) μ)
    {r s : ℝ} (hr : 0 < r)
    (hs : max (biLipschitzDimRoot p b r) (conformalDimRoot g V ν_hat r) < s) :
    ∃ M_s : ℝ, 0 < M_s ∧ ∀ᶠ m : ℕ in atTop,
      (m : ℝ) * (quantizationError μ r m) ^ (s / r) ≤ M_s := by
  obtain ⟨c_dist, hc_dist, hdist⟩ := hg.exists_dist_bounds
  obtain ⟨K_bdp, hK_bdp, hbdp⟩ := hg.bdp
  set t := s / (r + s)
  have hs_gt_k : conformalDimRoot g V ν_hat r < s := (le_max_right _ _).trans_lt hs
  have hs_pos : 0 < s := (conformalDimRoot_pos hg hν hr).trans hs_gt_k
  have ht_pos : 0 < t := div_pos hs_pos (by linarith)
  have hqb_lt := sum_rpow_lt_one_of_gt_biLipschitzDimRoot hr hp.p_pos hf.b_pos
    (sum_mul_rpow_lt_one_of_isCondensationWeights hp hf.b_pos hf.b_lt_one hr)
    ((le_max_left _ _).trans_lt hs)
  have hpress_neg := conformalPressure_neg_of_gt_conformalDimRoot hg hν hr hs_gt_k
  set ξ := condensationMinScale p b g V ν_hat r
  have hξ_pos : 0 < ξ := condensationMinScale_pos hf hp hg hν r
  have hξ_lt_one : ξ < 1 := condensationMinScale_lt_one hg hν p b hr
  have hcL_pos : 0 < K_bdp ^ r * L :=
    mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hK_bdp) r) hν.L_pos
  set B_s := 1 + (K_bdp ^ r * L) ^ t /
    ((1 - Real.exp (conformalPressure g V ν_hat r t)) * (1 - ∑ i : ι, (p i * (b i) ^ r) ^ t))
  have hBs_pos : 0 < B_s := add_pos zero_lt_one (div_pos (Real.rpow_pos_of_pos hcL_pos t)
    (mul_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr hpress_neg)) (sub_pos.mpr hqb_lt)))
  set α := (ξ ^ t)⁻¹
  have hξt_pos : 0 < ξ ^ t := Real.rpow_pos_of_pos hξ_pos t
  have hα_gt_one : 1 < α := one_lt_inv₀ hξt_pos |>.mpr (Real.rpow_lt_one hξ_pos.le hξ_lt_one ht_pos)
  have hα_pos : 0 < α := zero_lt_one.trans hα_gt_one
  set A₁ := B_s * (K_bdp ^ r * L) ^ t * α
  have hA₁_pos : 0 < A₁ := by positivity
  have hψ_le : ∀ n : ℕ,
      (condensationAntichainCount p b g V ν_hat r n : ℝ) ≤ A₁ * α ^ n := fun n ↦ by
    have h_cnt : (condensationAntichainCount p b g V ν_hat r n : ℝ) *
        ((K_bdp ^ r * L)⁻¹ * ξ ^ (n + 1)) ^ t ≤ B_s :=
      condensationAntichainCount_mul_rpow_le hf hp hg hν hK_bdp hbdp hr hs n
    rw [← le_div_iff₀ (Real.rpow_pos_of_pos
      (mul_pos (inv_pos.mpr hcL_pos) (pow_pos hξ_pos (n + 1))) t)] at h_cnt
    refine h_cnt.trans_eq ?_; dsimp [A₁, α]
    rw [Real.mul_rpow (inv_nonneg.mpr hcL_pos.le) (pow_nonneg hξ_pos.le (n + 1)),
      Real.inv_rpow hcL_pos.le, ← Real.rpow_natCast ξ (n + 1),
      ← Real.rpow_mul hξ_pos.le, mul_comm ((n + 1 : ℕ) : ℝ) t,
      Real.rpow_mul hξ_pos.le, Real.rpow_natCast, pow_succ, inv_pow]
    have := (Real.rpow_pos_of_pos hcL_pos t).ne'; have := hξt_pos.ne'
    have := (pow_pos hξt_pos n).ne'; field_simp
  set d_star := max ((Metric.diam K) ^ r) ((Metric.diam hg.limitSet) ^ r)
  have hc_dist_pos : 0 < c_dist := zero_lt_one.trans_le hc_dist
  set D₀ := (d_star + 1) * c_dist ^ r * A₁
  have hD₀_pos : 0 < D₀ := mul_pos (mul_pos
    (add_pos_of_nonneg_of_pos (le_max_of_le_left (Real.rpow_nonneg Metric.diam_nonneg r))
      zero_lt_one) (Real.rpow_pos_of_pos hc_dist_pos r)) hA₁_pos
  have hV_ψ_le : ∀ n : ℕ,
      (quantizationError μ r (condensationAntichainCount p b g V ν_hat r n)) ^ (s / r) ≤
        D₀ ^ (s / r) * (α ^ n)⁻¹ := fun n ↦ by
    have h_eq19 := eq19_quantizationError_le hg hssc_g hν hssc hf hp hμ hc_dist
      (fun w x hx y hy ↦ (hdist w x hx y hy).2) hr n
    have hV_le : quantizationError μ r (condensationAntichainCount p b g V ν_hat r n) ≤
        D₀ * (ξ * α) ^ n := by
      refine (h_eq19.trans (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by linarith : d_star ≤ d_star + 1) (Real.rpow_pos_of_pos hc_dist_pos r).le)
        (pow_nonneg hξ_pos.le n)) (hψ_le n) (Nat.cast_nonneg _) (by positivity))).trans_eq ?_
      dsimp [D₀]; rw [mul_pow]; ring
    refine (Real.rpow_le_rpow (quantizationError_nonneg μ r _) hV_le
      (div_pos hs_pos hr).le).trans_eq ?_
    rw [Real.mul_rpow hD₀_pos.le (pow_nonneg (mul_nonneg hξ_pos.le hα_pos.le) n)]; congr 1
    have h_ξα : (ξ * α) ^ (s / r) = α⁻¹ := by
      have ht1 : 1 + -t = r / (r + s) := by
        dsimp [t]; have : r + s ≠ 0 := by linarith
        field_simp; ring
      have ht2 : r / (r + s) * (s / r) = t := by
        dsimp [t]; have := hr.ne'; have : r + s ≠ 0 := by linarith
        field_simp
      dsimp [α]; rw [inv_inv, ← Real.rpow_neg hξ_pos.le, ← Real.rpow_one_add' hξ_pos.le]
      · rw [← Real.rpow_mul hξ_pos.le, ht1, ht2]
      · rw [ht1]; positivity
    rw [← Real.rpow_natCast (ξ * α) n, ← Real.rpow_mul (mul_nonneg hξ_pos.le hα_pos.le),
      mul_comm (n : ℝ) (s / r), Real.rpow_mul (mul_nonneg hξ_pos.le hα_pos.le),
      Real.rpow_natCast, h_ξα, inv_pow]
  refine ⟨A₁ * α * D₀ ^ (s / r), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1, tendsto_atTop.mp tendsto_natCast_atTop_atTop A₁] with m
    _ hmA₁
  have hex : ∃ n : ℕ, (m : ℝ) < A₁ * α ^ (n + 1) := by
    have h_atTop : Tendsto (fun n : ℕ ↦ A₁ * α ^ (n + 1)) atTop atTop :=
      Tendsto.const_mul_atTop hA₁_pos
        ((tendsto_pow_atTop_atTop_of_one_lt hα_gt_one).comp (tendsto_add_atTop_nat 1))
    exact (tendsto_atTop.mp h_atTop ((m : ℝ) + 1)).exists.imp fun n hn ↦ by linarith
  classical
  let n₀ := Nat.find hex; have hn₀_spec : (m : ℝ) < A₁ * α ^ (n₀ + 1) := Nat.find_spec hex
  have hn₀_lo : A₁ * α ^ n₀ ≤ (m : ℝ) := by
    rcases eq_or_ne n₀ 0 with h0 | hne0
    · rw [h0, pow_zero, mul_one]; exact hmA₁
    · have h_prev := Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hne0) zero_lt_one)
      rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hne0)] at h_prev
      exact le_of_not_gt h_prev
  have hV_mono := quantizationError_antitone μ r (condensationAntichainCount_pos hf hp hg hν hr n₀)
    (by exact_mod_cast (hψ_le n₀).trans hn₀_lo)
  refine (mul_le_mul hn₀_spec.le ((Real.rpow_le_rpow (quantizationError_nonneg μ r m) hV_mono
    (div_pos hs_pos hr).le).trans (hV_ψ_le n₀))
    (Real.rpow_nonneg (quantizationError_nonneg μ r m) _) (by positivity)).trans_eq ?_
  rw [pow_succ, show A₁ * (α ^ n₀ * α) * (D₀ ^ (s / r) * (α ^ n₀)⁻¹) =
    A₁ * α * D₀ ^ (s / r) * (α ^ n₀ * (α ^ n₀)⁻¹) by ring,
    mul_inv_cancel₀ (pow_pos hα_pos n₀).ne', mul_one]

/-! ### 4. Remark 3.2: General Lower Bound on $\underline{D}_r(\mu)$ -/

private lemma exists_common_prefix_of_wordsIncomparable {τ₁ τ₂ : Word ι}
    (h : WordsIncomparable τ₁ τ₂) :
    ∃ (u v₁ v₂ : Word ι) (i j : ι), i ≠ j ∧ τ₁ = u ++ (i :: v₁) ∧ τ₂ = u ++ (j :: v₂) := by
  rw [wordsIncomparable_iff] at h
  induction τ₁ generalizing τ₂ with
  | nil => exact (h.1 List.nil_prefix).elim
  | cons i w₁ ih =>
    cases τ₂ with
    | nil => exact (h.2 List.nil_prefix).elim
    | cons j w₂ =>
      by_cases hij : i = j
      · subst hij
        obtain ⟨u, v₁, v₂, i', j', hij', h₁, h₂⟩ :=
          ih ⟨fun hp ↦ h.1 (List.cons_prefix_cons.mpr ⟨rfl, hp⟩),
            fun hp ↦ h.2 (List.cons_prefix_cons.mpr ⟨rfl, hp⟩)⟩
        exact ⟨i :: u, v₁, v₂, i', j', hij', by simp [h₁], by simp [h₂]⟩
      · exact ⟨[], w₁, w₂, i, j, hij, rfl, rfl⟩

theorem exists_condensation_incomparable_sep_of_ssc
    [MetricSpace X] [Finite ι] [Nontrivial ι]
    {f : ι → X → X} {a b : ι → ℝ} {C K : Set X}
    (hssc : SatisfiesCondensationSSC f C K) (hf : IsBiLipschitzIFS f a b) :
    ∃ η : ℝ, 0 < η ∧ ∀ ⦃τ₁ τ₂ : Word ι⦄, WordsIncomparable τ₁ τ₂ →
      ∀ ⦃x : X⦄, x ∈ wordMap f τ₁ '' K → ∀ ⦃y : X⦄, y ∈ wordMap f τ₂ '' K →
        η * wordProd a τ₁ + η * wordProd a τ₂ ≤ dist x y := by
  cases nonempty_fintype ι; classical
  have hpair : ∀ p : ι × ι, p.1 ≠ p.2 → ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ f p.1 '' K, ∀ y ∈ f p.2 '' K, δ ≤ dist x y := fun p hp ↦ by
    have hc : ∀ i, IsCompact (f i '' K) := fun i ↦ hssc.isCompact_K.image (hf.continuous i)
    obtain ⟨⟨x₀, y₀⟩, ⟨hx₀, hy₀⟩, hmin⟩ := ((hc p.1).prod (hc p.2)).exists_isMinOn
      ((hssc.nonempty_K.image _).prod (hssc.nonempty_K.image _)) continuous_dist.continuousOn
    exact ⟨dist x₀ y₀, dist_pos.mpr fun h ↦ Set.disjoint_left.mp (hssc.pairwise_disjoint hp) hx₀
      (h ▸ hy₀), fun x hx y hy ↦ hmin (show (x, y) ∈ _ from ⟨hx, hy⟩)⟩
  let S : Finset (ι × ι) := Finset.univ.filter fun p : ι × ι ↦ p.1 ≠ p.2
  obtain ⟨i₀, j₀, hij₀⟩ := exists_pair_ne ι
  have hS : S.Nonempty := ⟨(i₀, j₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij₀⟩⟩
  choose δ hδ_pos hδ_le using fun p : {p : ι × ι // p ∈ S} ↦ hpair p.1 (Finset.mem_filter.mp p.2).2
  let δ₀ : ℝ := S.attach.inf' (Finset.attach_nonempty_iff.mpr hS) δ
  have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff _).mpr fun p _ ↦ hδ_pos p
  have hsep : ∀ ⦃i j : ι⦄, i ≠ j → ∀ x ∈ f i '' K, ∀ y ∈ f j '' K, δ₀ ≤ dist x y :=
    fun i j hij x hx y hy ↦ (Finset.inf'_le δ (Finset.mem_attach S ⟨(i, j),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩)).trans
        (hδ_le ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩ x hx y hy)
  refine ⟨δ₀ / 2, half_pos hδ₀_pos, fun τ₁ τ₂ hinc x hx y hy ↦ ?_⟩
  obtain ⟨u, v₁, v₂, i, j, hij, rfl, rfl⟩ := exists_common_prefix_of_wordsIncomparable hinc
  rcases hx with ⟨z₁, hz₁, rfl⟩; rcases hy with ⟨z₂, hz₂, rfl⟩
  simp only [wordMap_append, wordMap_cons, Function.comp_apply]
  have hdist_u : wordProd a u * δ₀ ≤
      dist (wordMap f u (f i (wordMap f v₁ z₁))) (wordMap f u (f j (wordMap f v₂ z₂))) :=
    (mul_le_mul_of_nonneg_left (hsep hij _ ⟨wordMap f v₁ z₁, hssc.wordMap_image_subset_K v₁
      ⟨z₁, hz₁, rfl⟩, rfl⟩ _ ⟨wordMap f v₂ z₂, hssc.wordMap_image_subset_K v₂ ⟨z₂, hz₂, rfl⟩,
      rfl⟩) (wordProd_nonneg hf.a_nonneg u)).trans (hf.le_dist_wordMap u _ _)
  have hprod_le : ∀ w : Word ι, wordProd a (u ++ w) ≤ wordProd a u := fun w ↦ by
    rw [wordProd_append]
    exact (mul_le_mul_of_nonneg_left
      ((wordProd_take_le hf.a_nonneg (fun k ↦ (hf.a_lt_one k).le) w 0).trans_eq (by simp))
      (wordProd_nonneg hf.a_nonneg u)).trans_eq (mul_one _)
  nlinarith [hprod_le (i :: v₁), hprod_le (j :: v₂)]

private lemma lowerQuantizationDim_nonneg_of_eventually_lt_one
    [MetricSpace X] [MeasurableSpace X] {μ : Measure X} {r : ℝ} (hr : 0 < r)
    (hV_lt : ∀ᶠ n : ℕ in atTop, quantizationError μ r n < 1) :
    (0 : EReal) ≤ lowerQuantizationDim μ r := by
  rw [lowerQuantizationDim_def]
  refine Filter.le_liminf_of_le (h := ?_)
  filter_upwards [eventually_ge_atTop 1, hV_lt] with n hn hlt
  rw [← EReal.coe_zero, EReal.coe_le_coe_iff, quantizationDimRatio_apply]
  rcases eq_or_lt_of_le (quantizationError_nonneg μ r n) with h0 | hpos
  · simp [← h0]
  · exact div_nonneg (mul_nonneg hr.le (Real.log_nonneg (by exact_mod_cast hn)))
      (neg_nonneg.mpr (Real.log_nonpos hpos.le hlt.le))

section CondensationLowerBound

variable [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {f : ι → X → X} {p₀ : ℝ} {p : ι → ℝ} {C K : Set X} {ν μ : Measure X}

theorem le_quantizationError_condensation_of_antichain
    [Fintype ι] {a b : ι → ℝ}
    (hssc : SatisfiesCondensationSSC f C K) (hf : IsBiLipschitzIFS f a b)
    (hp : IsCondensationWeights p₀ p) (hμ : IsCondensationMeasure f p₀ p ν μ)
    (hμK : μ Kᶜ = 0) (hνC : ν Cᶜ = 0)
    {r η w_min : ℝ} (hr : 0 < r) (hη : 0 < η) (hw_min : 0 ≤ w_min)
    (hsep : ∀ ⦃τ₁ τ₂ : Word ι⦄, WordsIncomparable τ₁ τ₂ →
      ∀ ⦃x : X⦄, x ∈ wordMap f τ₁ '' K → ∀ ⦃y : X⦄, y ∈ wordMap f τ₂ '' K →
        η * wordProd a τ₁ + η * wordProd a τ₂ ≤ dist x y)
    {Λ : Finset (Word ι)} (hΛ : IsFiniteMaxAntichain Λ)
    (hlow : ∀ τ ∈ Λ, w_min ≤ wordProd p τ * (wordProd a τ) ^ r)
    {n : ℕ} (hn : 1 ≤ n) (hcard : 2 * n ≤ Λ.card) :
    η ^ r * (n : ℝ) * w_min ≤ quantizationError μ r n := by
  classical
  have : IsProbabilityMeasure μ := (isCondensationMeasure_iff.mp hμ).1
  have : Nonempty X := ⟨hssc.nonempty_K.some⟩
  rw [le_quantizationError_iff hn]; intro A hA hA_card; have ⟨a₀, ha₀⟩ := hA
  let P : Word ι → Prop := fun τ ↦ ∀ q ∈ A, ∀ x ∈ wordMap f τ '' K, η * wordProd a τ ≤ dist x q
  let Γ := Λ.filter P; let Γc := Λ.filter (fun τ ↦ ¬ P τ)
  have hΓc_ex : ∀ τ : Word ι,
      ∃ q ∈ A, τ ∈ Γc → ∃ x ∈ wordMap f τ '' K, dist x q < η * wordProd a τ := fun τ ↦ by
    by_cases hτ : τ ∈ Γc
    · obtain ⟨q, hq, x, hx, hlt⟩ :
          ∃ q ∈ A, ∃ x ∈ wordMap f τ '' K, dist x q < η * wordProd a τ := by
        simpa [Γc, P] using (Finset.mem_filter.mp hτ).2
      exact ⟨q, hq, fun _ ↦ ⟨x, hx, hlt⟩⟩
    · exact ⟨a₀, ha₀, fun h ↦ (hτ h).elim⟩
  choose g hg_mem hg_dist using hΓc_ex
  have hg_inj : (Γc : Set (Word ι)).InjOn g := fun τ₁ hτ₁ τ₂ hτ₂ hgeq ↦ by
    by_contra hne; obtain ⟨x, hx, hdx⟩ := hg_dist τ₁ hτ₁; obtain ⟨y, hy, hdy⟩ := hg_dist τ₂ hτ₂
    have hxy := hsep (hΛ.incomparable (Finset.mem_of_mem_filter τ₁ hτ₁)
      (Finset.mem_of_mem_filter τ₂ hτ₂) hne) hx hy
    have htri : dist x y ≤ dist x (g τ₁) + dist y (g τ₂) := by
      rw [hgeq, dist_comm y (g τ₂)]; exact dist_triangle x (g τ₂) y
    linarith
  have hΓc_card : Γc.card ≤ n :=
    (Finset.card_le_card_of_injOn g (fun τ _ ↦ hg_mem τ) hg_inj).trans hA_card
  have hsum_card : Γ.card + Γc.card = Λ.card := Finset.card_filter_add_card_filter_not P
  have hn_le_Γ : (n : ℝ) ≤ (Γ.card : ℝ) := by exact_mod_cast (by omega : n ≤ Γ.card)
  rw [quantizationDistortion_def]
  let E : Word ι → Set X := fun τ ↦ wordMap f τ '' K
  let Φ : Word ι → ℝ := fun τ ↦ η ^ r * (wordProd a τ) ^ r
  have hE_meas : ∀ τ ∈ Γ, MeasurableSet (E τ) := fun τ _ ↦
    (hssc.isCompact_K.image (continuous_wordMap hf.continuous τ)).isClosed.measurableSet
  have hge : (∫ x, (∑ τ ∈ Γ, (E τ).indicator (fun _ ↦ Φ τ) x) ∂μ) ≤
      ∫ x, (Metric.infDist x (A : Set X)) ^ r ∂μ := by
    refine integral_mono (integrable_sum_set_indicator μ Γ E hE_meas Φ)
      (integrable_infDist_rpow_of_compl_eq_zero hssc.isCompact_K hssc.nonempty_K hμK hr
        (Finset.coe_nonempty.mpr hA)) fun x ↦ ?_
    by_cases hex : ∃ τ ∈ Γ, x ∈ E τ
    · obtain ⟨τ, hτ, hxτ⟩ := hex; rw [Finset.sum_eq_single τ]
      · rw [indicator_of_mem hxτ]
        have hinf : η * wordProd a τ ≤ Metric.infDist x (A : Set X) :=
          (Metric.le_infDist (Finset.coe_nonempty.mpr hA)).mpr fun q hq ↦
            (Finset.mem_filter.mp hτ).2 q hq x hxτ
        exact (Real.rpow_le_rpow (mul_nonneg hη.le (wordProd_nonneg hf.a_nonneg τ))
          hinf hr.le).trans_eq' (Real.mul_rpow hη.le (wordProd_nonneg hf.a_nonneg τ))
      · intro τ' hτ' hne
        exact indicator_of_notMem (Set.disjoint_left.mp
          (hssc.disjoint_wordMap_image_of_incomparable hf (hΛ.incomparable
            (Finset.mem_of_mem_filter τ hτ) (Finset.mem_of_mem_filter τ' hτ') hne.symm)) hxτ) _
      · exact fun hnot ↦ (hnot hτ).elim
    · simp only [not_exists, not_and] at hex
      rw [Finset.sum_eq_zero fun τ hτ ↦ indicator_of_notMem (hex τ hτ) _]
      exact Real.rpow_nonneg Metric.infDist_nonneg r
  refine le_trans ?_ hge
  rw [integral_sum_set_indicator μ Γ E hE_meas Φ,
    show ∑ τ ∈ Γ, Φ τ * μ.real (E τ) = η ^ r * ∑ τ ∈ Γ, wordProd p τ * (wordProd a τ) ^ r from by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun τ _ ↦ ?_
      dsimp [Φ, E]; rw [condensationMeasure_wordMap_image_K hssc hf hp hμ hμK hνC τ]; ring,
    mul_assoc]
  exact mul_le_mul_of_nonneg_left (((mul_le_mul_of_nonneg_right hn_le_Γ hw_min).trans_eq
    (by simp [Finset.sum_const, nsmul_eq_mul])).trans
    (Finset.sum_le_sum fun τ hτ ↦ hlow τ (Finset.mem_of_mem_filter τ hτ)))
    (Real.rpow_nonneg hη.le r)

theorem eventually_quantizationError_condensation_lower_bound
    [Fintype ι] [Nontrivial ι] {a b : ι → ℝ}
    (hssc : SatisfiesCondensationSSC f C K) (hf : IsBiLipschitzIFS f a b)
    (hp : IsCondensationWeights p₀ p) (hμ : IsCondensationMeasure f p₀ p ν μ)
    (hμK : μ Kᶜ = 0) (hνC : ν Cᶜ = 0) {r : ℝ} (hr : 0 < r) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ᶠ n : ℕ in atTop,
      C₁ * (n : ℝ) ^ (-(r / biLipschitzDimRoot p a r)) ≤ quantizationError μ r n := by
  let q : ι → ℝ := fun i ↦ p i * (a i) ^ r
  have hq0 : ∀ i, 0 < q i := fun i ↦ mul_pos (hp.p_pos i) (Real.rpow_pos_of_pos (hf.a_pos i) r)
  have hq1 : ∀ i, q i < 1 := fun i ↦ by
    have ha1 : (a i) ^ r < 1 := Real.rpow_lt_one (hf.a_nonneg i) (hf.a_lt_one i) hr
    nlinarith [hp.p_lt_one i, hp.p_pos i]
  have hsum_qa : ∑ i : ι, p i * (a i) ^ r < 1 :=
    sum_mul_rpow_lt_one_of_isCondensationWeights hp hf.a_pos hf.a_lt_one hr
  set d_r := biLipschitzDimRoot p a r
  have hd_pos : 0 < d_r := biLipschitzDimRoot_pos Fintype.one_lt_card hr hp.p_pos hf.a_pos hsum_qa
  set t₀ := similarityDim q
  have ht₀_eq : d_r / (r + d_r) = t₀ :=
    biLipschitzDimRoot_div_add_eq_similarityDim hr hp.p_pos hf.a_pos hsum_qa
  have ht₀_pos : 0 < t₀ := ht₀_eq ▸ div_pos hd_pos (by linarith)
  let q_min : ℝ := Finset.univ.inf' Finset.univ_nonempty q
  have hq_min_pos : 0 < q_min := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hq0 i
  obtain ⟨η, hη, hsep⟩ := exists_condensation_incomparable_sep_of_ssc hssc hf
  refine ⟨η ^ r * q_min * (2 : ℝ) ^ (-t₀⁻¹), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hn1_r
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by linarith
  set u := (2 * (n : ℝ)) ^ (-t₀⁻¹)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos h2n_pos _
  have hu_mem : u ∈ Ioc (0 : ℝ) 1 := ⟨hu_pos, Real.rpow_le_one_of_one_le_of_nonpos
    (by linarith : (1 : ℝ) ≤ 2 * (n : ℝ)) (neg_nonpos.mpr (inv_pos.mpr ht₀_pos).le)⟩
  set Λ := wordStoppingWords q u
  have hcard_Λ : 2 * n ≤ Λ.card := by
    have hsum1 := sum_wordStoppingWords_rpow_eq_one hq0 hq1
      (sum_rpow_similarityDim_eq_one hq0 hq1) hu_mem
    have hle_u : ∑ w ∈ Λ, (wordProd q w) ^ t₀ ≤ ∑ _w ∈ Λ, u ^ t₀ :=
      Finset.sum_le_sum fun w hw ↦ Real.rpow_le_rpow (wordProd_nonneg (fun i ↦ (hq0 i).le) w)
        (wordProd_wordStoppingWords_bounds hq0 hq1 hu_mem hw).2 ht₀_pos.le
    rw [hsum1, Finset.sum_const, nsmul_eq_mul] at hle_u
    have hu_t₀ : u ^ t₀ = (2 * (n : ℝ))⁻¹ := by
      dsimp [u]; rw [← Real.rpow_mul h2n_pos.le, neg_mul, inv_mul_cancel₀ ht₀_pos.ne',
        Real.rpow_neg_one]
    rw [hu_t₀, ← div_eq_mul_inv, one_le_div h2n_pos] at hle_u; exact_mod_cast hle_u
  have hV_ge := le_quantizationError_condensation_of_antichain hssc hf hp hμ hμK hνC hr hη
    (mul_pos hq_min_pos hu_pos).le hsep (isFiniteMaxAntichain_wordStoppingWords hq0 hq1 hu_mem)
    (fun τ hτ ↦ by
      rw [← wordProd_mul_rpow hf.a_nonneg r τ]
      exact (wordProd_wordStoppingWords_bounds hq0 hq1 hu_mem hτ).1.le) hn1 hcard_Λ
  refine hV_ge.trans_eq' ?_
  have hexp_eq : (n : ℝ) * (n : ℝ) ^ (-t₀⁻¹) = (n : ℝ) ^ (-(r / d_r)) := by
    have h1 : (1 : ℝ) + (-t₀⁻¹) = -(r / d_r) := by
      rw [← ht₀_eq]; have := hr.ne'; have := hd_pos.ne'; field_simp; ring
    rw [← h1, Real.rpow_add hn_pos, Real.rpow_one]
  dsimp [u]; rw [Real.mul_rpow zero_le_two hn_pos.le, ← hexp_eq]; ring

private lemma eventually_quantizationError_lt_one_of_isCompact
    {μ : Measure X} [IsProbabilityMeasure μ] {K : Set X}
    (hK_comp : IsCompact K) (hK_ne : K.Nonempty) (hμK : μ Kᶜ = 0) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, quantizationError μ r n < 1 := by
  classical
  set δ := (1 / 2 : ℝ) ^ (1 / r)
  obtain ⟨A₀, hA₀_cov⟩ := hK_comp.elim_finite_subcover (fun x : X ↦ Metric.ball x δ)
    (fun _ ↦ Metric.isOpen_ball) (fun x _ ↦ mem_iUnion.mpr
      ⟨x, Metric.mem_ball_self (Real.rpow_pos_of_pos (by norm_num) _)⟩)
  let A : Finset X := A₀ ∪ {hK_ne.some}
  have hA_ne : A.Nonempty := ⟨hK_ne.some, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩
  have h_dist_le : quantizationDistortion μ r (A : Set X) ≤ 1 / 2 := by
    rw [quantizationDistortion_def]
    have h_int : (∫ x, (Metric.infDist x (A : Set X)) ^ r ∂μ) ≤ ∫ _x : X, (1 / 2 : ℝ) ∂μ := by
      refine integral_mono_ae (integrable_infDist_rpow_of_compl_eq_zero hK_comp hK_ne hμK hr
        (Finset.coe_nonempty.mpr hA_ne)) (integrable_const (1 / 2 : ℝ)) ?_
      filter_upwards [ae_iff.mpr hμK] with x hxK
      obtain ⟨y, hy_A₀, hxy⟩ := by simpa only [mem_iUnion, Metric.mem_ball] using hA₀_cov hxK
      refine (Real.rpow_le_rpow Metric.infDist_nonneg ((Metric.infDist_le_dist_of_mem
        (Finset.mem_coe.mpr (Finset.mem_union_left _ hy_A₀))).trans hxy.le) hr.le).trans_eq ?_
      dsimp [δ]; rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hr.ne', Real.rpow_one]
    simpa using h_int
  filter_upwards [eventually_ge_atTop A.card] with n hn
  exact (quantizationError_le_of_finset μ r hA_ne hn).trans_lt (by linarith)

theorem biLipschitzDimRoot_le_lowerQuantizationDim
    [Fintype ι] [Nonempty ι] {a b : ι → ℝ}
    (hssc : SatisfiesCondensationSSC f C K) (hf : IsBiLipschitzIFS f a b)
    (hp : IsCondensationWeights p₀ p) (hμ : IsCondensationMeasure f p₀ p ν μ)
    (hμK : μ Kᶜ = 0) (hνC : ν Cᶜ = 0) {r : ℝ} (hr : 0 < r) :
    (biLipschitzDimRoot p a r : EReal) ≤ lowerQuantizationDim μ r := by
  have : IsProbabilityMeasure μ := (isCondensationMeasure_iff.mp hμ).1
  have hV_lt := eventually_quantizationError_lt_one_of_isCompact
    hssc.isCompact_K hssc.nonempty_K hμK hr
  have hsum_qa : ∑ i : ι, p i * (a i) ^ r < 1 :=
    sum_mul_rpow_lt_one_of_isCondensationWeights hp hf.a_pos hf.a_lt_one hr
  rcases eq_or_lt_of_le (biLipschitzDimRoot_nonneg hr hp.p_pos hf.a_pos hsum_qa) with hd0 | hd_pos
  · rw [← hd0, EReal.coe_zero]
    exact lowerQuantizationDim_nonneg_of_eventually_lt_one hr hV_lt
  · have : Nontrivial ι := by
      by_contra hnot; rw [not_nontrivial_iff_subsingleton] at hnot
      have h_eq1 := sum_rpow_biLipschitzDimRoot_eq_one hr hp.p_pos hf.a_pos hsum_qa
      obtain ⟨i₀⟩ := ‹Nonempty ι›
      have h_sub : (Finset.univ : Finset ι) = {i₀} := by ext i; simp [Subsingleton.elim i i₀]
      rw [h_sub, Finset.sum_singleton] at h_eq1
      have hq_pos : 0 < p i₀ * (a i₀) ^ r :=
        mul_pos (hp.p_pos i₀) (Real.rpow_pos_of_pos (hf.a_pos i₀) r)
      have hq_lt : p i₀ * (a i₀) ^ r < 1 := by
        have ha1 : (a i₀) ^ r < 1 := Real.rpow_lt_one (hf.a_nonneg i₀) (hf.a_lt_one i₀) hr
        nlinarith [hp.p_lt_one i₀, hp.p_pos i₀]
      have ht_pos : 0 < biLipschitzDimRoot p a r / (r + biLipschitzDimRoot p a r) :=
        div_pos hd_pos (by linarith)
      linarith [Real.rpow_lt_one hq_pos.le hq_lt ht_pos]
    obtain ⟨C₁, hC₁_pos, h_lo⟩ :=
      eventually_quantizationError_condensation_lower_bound hssc hf hp hμ hμK hνC hr
    have hV : ∀ᶠ n : ℕ in atTop, 0 < quantizationError μ r n ∧ quantizationError μ r n < 1 :=
      ((eventually_ge_atTop 1).and (h_lo.and hV_lt)).mono fun n ⟨hn1, hlo, hlt⟩ ↦
        ⟨(mul_pos hC₁_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn1) _)).trans_le hlo, hlt⟩
    refine le_lowerQuantizationDim_of_eventually_pos_lower_bound hr hd_pos hV
      fun s hs_pos hs_lt ↦ ⟨C₁ ^ (s / r), Real.rpow_pos_of_pos hC₁_pos _, ?_⟩
    filter_upwards [eventually_ge_atTop 1, h_lo] with n hn1 hlo
    have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hn1_r
    have h_rpow := Real.rpow_le_rpow
      (mul_pos hC₁_pos (Real.rpow_pos_of_pos hn_pos _)).le hlo (div_pos hs_pos hr).le
    rw [Real.mul_rpow hC₁_pos.le (Real.rpow_nonneg hn_pos.le _), ← Real.rpow_mul hn_pos.le,
      show -(r / biLipschitzDimRoot p a r) * (s / r) = -(s / biLipschitzDimRoot p a r) by
        have := hr.ne'; field_simp] at h_rpow
    have h_one_le : (1 : ℝ) ≤ (n : ℝ) * (n : ℝ) ^ (-(s / biLipschitzDimRoot p a r)) :=
      (Real.one_le_rpow hn1_r (sub_nonneg.mpr ((div_lt_one hd_pos).mpr hs_lt).le)).trans_eq
        (by rw [sub_eq_add_neg, Real.rpow_add hn_pos, Real.rpow_one])
    calc
      C₁ ^ (s / r) ≤ C₁ ^ (s / r) * ((n : ℝ) * (n : ℝ) ^ (-(s / biLipschitzDimRoot p a r))) :=
        le_mul_of_one_le_right (Real.rpow_nonneg hC₁_pos.le _) h_one_le
      _ = (n : ℝ) * (C₁ ^ (s / r) * (n : ℝ) ^ (-(s / biLipschitzDimRoot p a r))) := by ring
      _ ≤ (n : ℝ) * (quantizationError μ r n) ^ (s / r) :=
        mul_le_mul_of_nonneg_left h_rpow hn_pos.le

theorem lowerQuantizationDim_nu_le_lowerQuantizationDim_mu
    [Fintype ι]
    (hssc : SatisfiesCondensationSSC f C K)
    (hp : IsCondensationWeights p₀ p) (hμ : IsCondensationMeasure f p₀ p ν μ)
    (hμK : μ Kᶜ = 0) {r : ℝ} (hr : 0 < r) :
    lowerQuantizationDim ν r ≤ lowerQuantizationDim μ r := by
  have : IsProbabilityMeasure μ := (isCondensationMeasure_iff.mp hμ).1
  have : Nonempty X := ⟨hssc.nonempty_K.some⟩
  have h_int : ∀ (n : ℕ) (A : Finset X), A.Nonempty → A.card ≤ n →
      Integrable (fun x ↦ (Metric.infDist x (A : Set X)) ^ r) μ := fun _ _ hA _ ↦
    integrable_infDist_rpow_of_compl_eq_zero hssc.isCompact_K hssc.nonempty_K hμK hr
      (Finset.coe_nonempty.mpr hA)
  have hVμ_lt := eventually_quantizationError_lt_one_of_isCompact
    hssc.isCompact_K hssc.nonempty_K hμK hr
  by_contra! hlt
  have hDμ_nonneg : (0 : EReal) ≤ lowerQuantizationDim μ r :=
    lowerQuantizationDim_nonneg_of_eventually_lt_one hr hVμ_lt
  obtain ⟨d, hμ_lt_d, hd_lt_ν⟩ := EReal.exists_between_coe_real hlt
  have hd_pos : 0 < d := EReal.coe_pos.mp (hDμ_nonneg.trans_lt hμ_lt_d)
  have hDν_pos : (0 : EReal) < lowerQuantizationDim ν r :=
    (EReal.coe_pos.mpr hd_pos).trans hd_lt_ν
  have hVν_pos : ∀ n : ℕ, 1 ≤ n → 0 < quantizationError ν r n := fun n₀ hn₀ ↦ by
    by_contra! hle0
    have h_eq0 : ∀ᶠ n : ℕ in atTop, (quantizationDimRatio ν r n : EReal) = 0 :=
      (eventually_ge_atTop n₀).mono fun n hn ↦ by
        have hV0 : quantizationError ν r n = 0 := le_antisymm
          ((quantizationError_antitone ν r hn₀ hn).trans hle0) (quantizationError_nonneg ν r n)
        simp [quantizationDimRatio_apply, hV0]
    have hDν_zero : lowerQuantizationDim ν r = 0 := by
      rw [lowerQuantizationDim_def, Filter.liminf_congr h_eq0, Filter.liminf_const]
    exact hDν_pos.ne' hDν_zero
  have hVν_lt : ∀ᶠ n : ℕ in atTop, quantizationError ν r n < 1 := by
    by_contra hnot
    have hge1 : ∀ n : ℕ, 1 ≤ n → 1 ≤ quantizationError ν r n := fun n₁ hn₁ ↦ by
      by_contra! hlt1
      exact hnot ((eventually_ge_atTop n₁).mono fun n hn ↦
        (quantizationError_antitone ν r hn₁ hn).trans_lt hlt1)
    have h_nonpos : ∀ᶠ n : ℕ in atTop, (quantizationDimRatio ν r n : EReal) ≤ 0 :=
      (eventually_ge_atTop 1).mono fun n hn1 ↦ by
        rw [← EReal.coe_zero, EReal.coe_le_coe_iff, quantizationDimRatio_apply]
        exact div_nonpos_of_nonneg_of_nonpos
          (mul_nonneg hr.le (Real.log_nonneg (by exact_mod_cast hn1)))
          (neg_nonpos.mpr (Real.log_nonneg (hge1 n hn1)))
    have hDν_nonpos : lowerQuantizationDim ν r ≤ 0 := by
      rw [lowerQuantizationDim_def]
      exact Filter.liminf_le_of_le (h := fun b hb ↦
        let ⟨_, hn1, hn2⟩ := (hb.and h_nonpos).exists; hn1.trans hn2)
    exact hDν_pos.not_ge hDν_nonpos
  have hVν : ∀ᶠ n : ℕ in atTop, 0 < quantizationError ν r n ∧ quantizationError ν r n < 1 :=
    (eventually_ge_atTop 1).and hVν_lt |>.mono fun n ⟨hn1, hlt⟩ ↦ ⟨hVν_pos n hn1, hlt⟩
  have hVμ : ∀ᶠ n : ℕ in atTop, 0 < quantizationError μ r n ∧ quantizationError μ r n < 1 :=
    ((eventually_ge_atTop 1).and hVμ_lt).mono fun n ⟨hn1, hlt⟩ ↦ ⟨(mul_pos hp.p₀_pos
      (hVν_pos n hn1)).trans_le (quantizationError_condensation_ge hp hμ r hn1 (h_int n)), hlt⟩
  have h_d_le : (d : EReal) ≤ lowerQuantizationDim μ r := by
    refine le_lowerQuantizationDim_of_eventually_pos_lower_bound hr hd_pos hVμ
      fun s hs_pos hs_lt ↦ ⟨p₀ ^ (s / r), Real.rpow_pos_of_pos hp.p₀_pos _, ?_⟩
    have h_atTop := tendsto_quantizationError_rpow_atTop_of_lt_lowerQuantizationDim hr hVν
      hs_pos.le ((EReal.coe_lt_coe_iff.mpr hs_lt).trans hd_lt_ν)
    filter_upwards [eventually_ge_atTop 1, tendsto_atTop.mp h_atTop 1] with n hn1 h1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have h_rpow := Real.rpow_le_rpow (mul_pos hp.p₀_pos (hVν_pos n hn1)).le
      (quantizationError_condensation_ge hp hμ r hn1 (h_int n)) (div_pos hs_pos hr).le
    rw [Real.mul_rpow hp.p₀_nonneg (quantizationError_nonneg ν r n)] at h_rpow
    calc
      p₀ ^ (s / r) ≤ p₀ ^ (s / r) * ((n : ℝ) * (quantizationError ν r n) ^ (s / r)) :=
        le_mul_of_one_le_right (Real.rpow_nonneg hp.p₀_nonneg _) h1
      _ = (n : ℝ) * (p₀ ^ (s / r) * (quantizationError ν r n) ^ (s / r)) := by ring
      _ ≤ (n : ℝ) * (quantizationError μ r n) ^ (s / r) :=
        mul_le_mul_of_nonneg_left h_rpow hn_pos.le
  exact hμ_lt_d.not_ge h_d_le

end CondensationLowerBound

/-- Remark 3.2 (`\label{rem30}`, Equation (10) `\label{Sh1}`,
`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:384–393`): For $r \in (0, +\infty)$, if $\mu$ is the
condensation measure associated with a bi-Lipschitz condensation system $(\{f_i\}_{i \in \iota},
(p_0, p), \nu)$ satisfying the Strong Separation Condition, where $\nu$ is any Borel probability
measure with compact support $C$, then $\max\{d_r, \underline{D}_r(\nu)\} \le \underline{D}_r(\mu)$.
-/
theorem remark3_2_max_le_lowerQuantizationDim
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [Fintype ι] [Nonempty ι]
    {f : ι → X → X} {a b : ι → ℝ} {p₀ : ℝ} {p : ι → ℝ} {C K : Set X} {ν μ : Measure X}
    (hssc : SatisfiesCondensationSSC f C K) (hf : IsBiLipschitzIFS f a b)
    (hp : IsCondensationWeights p₀ p) (hμ : IsCondensationMeasure f p₀ p ν μ)
    (hνC : ν Cᶜ = 0) {r : ℝ} (hr : 0 < r) :
    max ((biLipschitzDimRoot p a r : ℝ) : EReal) (lowerQuantizationDim ν r) ≤
      lowerQuantizationDim μ r := by
  have hμK := condensationMeasure_compl_eq_zero hssc.toIsInhomogeneousAttractor hf hp hμ hνC
  exact max_le (biLipschitzDimRoot_le_lowerQuantizationDim hssc hf hp hμ hμK hνC hr)
    (lowerQuantizationDim_nu_le_lowerQuantizationDim_mu hssc hp hμ hμK hr)

/-! ### 5. Theorem 3.1: Main Two-Sided Quantization Dimension Inequality -/

/-- First conclusion of Theorem 3.1 (`\label{thm1}`,
`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:371–375`): Let $r > 0$ and let $\mu$ be the
condensation measure associated with a bi-Lipschitz condensation system $(\{f_i\}_{i \in \iota},
(p_0, p), \nu)$ satisfying the Strong Separation Condition, where $\nu = \hat{\nu} \circ \pi^{-1}$
is the self-conformal image measure of a shift-invariant bounded distortion code measure $\hat{\nu}$
on the self-conformal limit set $C$ of a conformal IFS $\mathcal{I}_1 = (X, \{g_j\}_{j \in \kappa})$
(without requiring $\mathcal{I}_1$ to satisfy the Strong Separation Condition). Then $\max\{d_r,
D_r(\nu)\} \le \underline{D}_r(\mu)$. -/
theorem thm1_lower_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    [Fintype ι] [Nonempty ι] {κ : Type*} [Finite κ] [Nontrivial κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    {g : κ → E → E} {S V : Set E} {ν_hat : Measure (ℕ → κ)} {L : ℝ}
    {f : ι → E → E} {a b : ι → ℝ} {p₀ : ℝ} {p : ι → ℝ} {K : Set E} {μ : Measure E}
    (hg : IsConformalIFS g S V) (hν : IsBoundedDistortionCodeMeasure ν_hat L)
    (hssc : SatisfiesCondensationSSC f hg.limitSet K) (hf : IsBiLipschitzIFS f a b)
    (hp : IsCondensationWeights p₀ p)
    (hμ : IsCondensationMeasure f p₀ p (ν_hat.map hg.codingMap) μ)
    {r : ℝ} (hr : 0 < r) :
    ((max (biLipschitzDimRoot p a r)
        (quantizationDim (ν_hat.map hg.codingMap) r) : ℝ) : EReal) ≤
      lowerQuantizationDim μ r := by
  have _ : Fintype κ := Fintype.ofFinite κ
  have hνC := limitSet_compl_map_codingMap_eq_zero hg ν_hat
  have hmax :
      ((max (biLipschitzDimRoot p a r)
          (quantizationDim (ν_hat.map hg.codingMap) r) : ℝ) : EReal) =
        max ((biLipschitzDimRoot p a r : ℝ) : EReal)
          ((quantizationDim (ν_hat.map hg.codingMap) r : ℝ) : EReal) :=
    EReal.coe_strictMono.monotone.map_max
  rw [hmax, lemma2_3_quantizationDim_eq hg hν hr, ← lemma2_3_lowerQuantizationDim_eq hg hν hr]
  exact remark3_2_max_le_lowerQuantizationDim hssc hf hp hμ hνC hr

/-- Theorem 3.1 (`\label{thm1}`, `QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:370–381, 466–472`):
Let $r > 0$ and let $\mu$ be the condensation measure associated with the bi-Lipschitz
condensation system $(\{f_i\}_{i \in \iota}, (p_0, p), \nu)$ satisfying the Strong Separation
Condition, where $\nu = \hat{\nu} \circ \pi^{-1}$ is the self-conformal image measure of a
shift-invariant bounded distortion code measure $\hat{\nu}$ on the conformal set $C$ generated by
a conformal IFS $\mathcal{I}_1 = (X, \{g_j\}_{j \in \kappa})$ satisfying the Strong Separation
Condition. Then
$\max\{d_r, D_r(\nu)\} \le \underline{D}_r(\mu) \le \overline{D}_r(\mu) \le
\max\{l_r, D_r(\nu)\}$. -/
theorem thm1_quantizationDim_bounds
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    [Fintype ι] [Nonempty ι] {κ : Type*} [Finite κ] [Nontrivial κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    {g : κ → E → E} {S V : Set E} {ν_hat : Measure (ℕ → κ)} {L : ℝ}
    {f : ι → E → E} {a b : ι → ℝ} {p₀ : ℝ} {p : ι → ℝ} {K : Set E} {μ : Measure E}
    (hg : IsConformalIFS g S V) (hssc_g : SatisfiesSSC g hg.limitSet)
    (hν : IsBoundedDistortionCodeMeasure ν_hat L)
    (hssc : SatisfiesCondensationSSC f hg.limitSet K) (hf : IsBiLipschitzIFS f a b)
    (hp : IsCondensationWeights p₀ p)
    (hμ : IsCondensationMeasure f p₀ p (ν_hat.map hg.codingMap) μ)
    {r : ℝ} (hr : 0 < r) :
    ((max (biLipschitzDimRoot p a r)
        (quantizationDim (ν_hat.map hg.codingMap) r) : ℝ) : EReal) ≤
        lowerQuantizationDim μ r ∧
      lowerQuantizationDim μ r ≤ upperQuantizationDim μ r ∧
      upperQuantizationDim μ r ≤
        ((max (biLipschitzDimRoot p b r)
          (quantizationDim (ν_hat.map hg.codingMap) r) : ℝ) : EReal) := by
  have _ : Fintype κ := Fintype.ofFinite κ
  have : IsProbabilityMeasure μ := (isCondensationMeasure_iff.mp hμ).1
  have hνC := limitSet_compl_map_codingMap_eq_zero hg ν_hat
  have hμK := condensationMeasure_compl_eq_zero hssc.toIsInhomogeneousAttractor hf hp hμ hνC
  obtain ⟨C₁, _, hC₁_pos, _, h_nu_bounds⟩ :=
    lemma2_3_eventually_quantizationError_bounds hg hν hr
  have hVμ_lt := eventually_quantizationError_lt_one_of_isCompact
    hssc.isCompact_K hssc.nonempty_K hμK hr
  have hVμ : ∀ᶠ n : ℕ in atTop, 0 < quantizationError μ r n ∧ quantizationError μ r n < 1 := by
    filter_upwards [eventually_ge_atTop 2, h_nu_bounds, hVμ_lt] with n hn2 hnu hlt
    have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
    have hnu_pos : 0 < quantizationError (ν_hat.map hg.codingMap) r n :=
      (mul_pos hC₁_pos (Real.rpow_pos_of_pos
        (mul_pos (zero_lt_one.trans hn_gt1) (Real.log_pos hn_gt1)) _)).trans_le hnu.1
    exact ⟨(mul_pos hp.p₀_pos hnu_pos).trans_le (quantizationError_condensation_ge hp hμ r
      (by omega : 1 ≤ n)
      (fun _ hA _ ↦ integrable_infDist_rpow_of_compl_eq_zero hssc.isCompact_K hssc.nonempty_K
        hμK hr (Finset.coe_nonempty.mpr hA))), hlt⟩
  refine ⟨thm1_lower_bound hg hν hssc hf hp hμ hr,
    lowerQuantizationDim_le_upperQuantizationDim μ r, ?_⟩
  rw [lemma2_3_quantizationDim_eq hg hν hr]
  refine upperQuantizationDim_le_of_eventually_bdd hr
    (le_max_of_le_right (conformalDimRoot_pos hg hν hr).le) hVμ fun s hs ↦ ?_
  obtain ⟨M_s, _, hM_s⟩ :=
    prop3_5_quantizationError_rpow_eventually_bdd hg hssc_g hν hssc hf hp hμ hr hs
  exact ⟨M_s, hM_s⟩

end Papers.arxiv_2503_11105
