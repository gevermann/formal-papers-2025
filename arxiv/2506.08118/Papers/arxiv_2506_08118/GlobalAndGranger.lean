module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ankit Srivastava, Victor Jimenez-Fernandez,
   Louis Cattafesta, Scott Dawson, "Operator theoretic causality analysis of fluid flows using
   linearized dynamics", arXiv:2506.08118 (v3), https://arxiv.org/abs/2506.08118. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Papers.arxiv_2506_08118.Defs

/-!
# Granger Causality Connection and Neumann-Series Global Causality Bounds

Formalization of Section 3.2 (`sec:granger`: fixed-coefficient Granger causality $F$-statistic
bridge and logarithmic LOCA statistic `eq:log-loca`) and Section 3.3 (`sec:graph`:
graph-theoretic indirect pathways, entrywise modulus submultiplicativity, Neumann series
convergence for $\mathsfbi{M}(\alpha) = (\alpha\mathsfbi{I} - |\mathsfbi{A}|)^{-1}$ when
$\alpha > \rho(|\mathsfbi{A}|)$, zero-entry characterization, and timescale rescaling) from
`arXiv:2506.08118v3`.

## Main declarations

- `Papers.arxiv_2506_08118.grangerFStat`: classical Granger causality $F$-statistic comparing
  restricted and unrestricted residual sums of squares (`eq:F`).
- `Papers.arxiv_2506_08118.rssDiff_eq`: exact algebraic expansion of
  $\mathrm{RSS}^r - \mathrm{RSS}^u$ for one-lag fixed-coefficient linear autoregressive models.
- `Papers.arxiv_2506_08118.grangerFStat_eq_mul_locaFStat`: exact proportionality
  $F_{\mathrm{Granger}} = (N - (m + 1)) F_{j\to i}$ under residual orthogonality and
  stationarity variance normalization (`sec:granger`, `eq:F`, `eq:F1`, `eq:granger-general`).
- `Papers.arxiv_2506_08118.logLikelihoodCausality_nonneg` and
  `Papers.arxiv_2506_08118.logLikelihoodCausality_eq_zero_iff`: non-negativity and exact
  vanishing criterion for the logarithmic LOCA statistic (`eq:log-loca`).
- `Papers.arxiv_2506_08118.erratum_eq406_counterexample`: sanity check demonstrating why the
  inner parenthesization in `eq:log-loca` is required.
- `Papers.arxiv_2506_08118.hasSum_globalCausalityMatrix`: convergent Neumann series
  $\mathsfbi{M}(\alpha) = \sum_{k=0}^\infty \alpha^{-(k+1)} |\mathsfbi{A}|^k$ for
  $\alpha > \rho(|\mathsfbi{A}|)$ (`eq:M`), leveraging `Matrix.entrywiseAbs_pow_le`.
- `Papers.arxiv_2506_08118.delayedCausality_eq_zero_of_globalCausalityMatrix_eq_zero`:
  vanishing of $M(\alpha)_{ij}$ implies $[\exp(t\mathsfbi{A})]_{ij} = 0$ for all $t$.
- `Papers.arxiv_2506_08118.globalCausalityMatrix_smul_timescale`: timescale-rescaling relation
  $(\mathsfbi{I} - |a\mathsfbi{A}|)^{-1} = a^{-1}\mathsfbi{M}(a^{-1})$.

## Source correspondence

- `sec:granger` (`eq:unrestricted`–`eq:log-loca`, `main.tex`): fixed-coefficient Granger
  causality $F$-statistic relation and logarithmic LOCA statistic.
- `sec:graph` (`eq:IndirectCausality`–`eq:M`, `main.tex`): entrywise modulus series domination,
  Neumann series resolvent $\mathsfbi{M}(\alpha)$, zero-entry criterion, and timescale rescaling.
-/

namespace Papers.arxiv_2506_08118

open Matrix NormedSpace Filter Topology
open scoped Matrix.Norms.Operator ENNReal

public section

/-- Restricted one-lag linear regression residual $\epsilon^r_{i,j}(t_n) =
[\exp(\Delta t\,\mathsfbi{A})]_{ij} c_j(t_{n-1}) + \epsilon^u_i(t_n)$ obtained when mode $j$ is
omitted from the unrestricted model with matching retained coefficients. -/
noncomputable def restrictedResidual {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (dt : ℝ) (j i : n) (cPrev epsU : ℝ) : ℝ :=
  delayedCausality A dt j i * cPrev + epsU

theorem restrictedResidual_def {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (dt : ℝ) (j i : n) (cPrev epsU : ℝ) :
    restrictedResidual A dt j i cPrev epsU = delayedCausality A dt j i * cPrev + epsU := by
  unfold restrictedResidual
  rfl

/-- Residual sum of squares $\sum_{t \in S} r(t)^2$ over a finite sample set `S`. -/
def residualSumSquares {ι : Type*} (S : Finset ι) (r : ι → ℝ) : ℝ :=
  ∑ t ∈ S, (r t) ^ 2

theorem residualSumSquares_def {ι : Type*} (S : Finset ι) (r : ι → ℝ) :
    residualSumSquares S r = ∑ t ∈ S, (r t) ^ 2 := by
  unfold residualSumSquares
  rfl

/-- Pairwise conditional Granger causality $F$-statistic
$F = (\mathrm{RSS}^r - \mathrm{RSS}^u) / (\mathrm{RSS}^u / (N - (m + 1)))$
for an $m$-dimensional state space and $N$ sample points. -/
noncomputable def grangerFStat (rssR rssU : ℝ) (N m : ℕ) : ℝ :=
  (rssR - rssU) / (rssU / ((N : ℝ) - ((m + 1 : ℕ) : ℝ)))

theorem grangerFStat_def (rssR rssU : ℝ) (N m : ℕ) :
    grangerFStat rssR rssU N m =
      (rssR - rssU) / (rssU / ((N : ℝ) - ((m + 1 : ℕ) : ℝ))) := by
  unfold grangerFStat
  rfl

/-- Exact one-lag restricted-residual expansion (`sec:granger`, `eq:unrestricted`, `eq:restricted`):
subtracting the fixed-coefficient restricted prediction from the unrestricted prediction yields
$\epsilon^r_{i,j}(t) = [\exp(\Delta t\,\mathsfbi{A})]_{ij} c_j(t) + \epsilon^u_i(t)$. -/
theorem restrictedResidual_of_models {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (dt : ℝ) (j i : n) (c : n → ℝ) (y epsU epsR : ℝ)
    (hunr : y = ∑ k : n, exp (dt • A) i k * c k + epsU)
    (hres : y = ∑ k ∈ Finset.univ.erase j, exp (dt • A) i k * c k + epsR) :
    epsR = restrictedResidual A dt j i (c j) epsU := by
  have hsum :
      ∑ k : n, exp (dt • A) i k * c k =
        exp (dt • A) i j * c j + ∑ k ∈ Finset.univ.erase j, exp (dt • A) i k * c k :=
    (Finset.add_sum_erase Finset.univ (fun k ↦ exp (dt • A) i k * c k) (Finset.mem_univ j)).symm
  rw [restrictedResidual_def, delayedCausality_def]
  linarith

/-- Exact RSS difference identity (`sec:granger`, `eq:rss-difference-granger` pre-orthogonality):
$\mathrm{RSS}^r - \mathrm{RSS}^u =
G_{ij}^2 \sum_t c_j(t)^2 + 2 G_{ij} \sum_t c_j(t)\epsilon^u_i(t)$. -/
theorem rssDiff_eq {n ι : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (dt : ℝ) (j i : n) (S : Finset ι) (cPrev epsU : ι → ℝ) :
    residualSumSquares S (fun t ↦ restrictedResidual A dt j i (cPrev t) (epsU t)) -
        residualSumSquares S epsU =
      (delayedCausality A dt j i) ^ 2 * ∑ t ∈ S, (cPrev t) ^ 2 +
        2 * delayedCausality A dt j i * ∑ t ∈ S, cPrev t * epsU t := by
  simp only [residualSumSquares_def, restrictedResidual_def]
  have hterm : ∀ t ∈ S,
      (delayedCausality A dt j i * cPrev t + epsU t) ^ 2 - (epsU t) ^ 2 =
        (delayedCausality A dt j i) ^ 2 * (cPrev t) ^ 2 +
          2 * delayedCausality A dt j i * (cPrev t * epsU t) := by
    intro t _
    ring
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]

/-- Exact fixed-coefficient Granger–LOCA proportionality (`sec:granger`, `eq:F`, `eq:F1`,
`eq:granger-general`): when the lagged predictor $c_j$ is orthogonal to the unrestricted residual
$\epsilon^u_i$ and the empirical second moments match $N \sigma_{c_j}^2$ and
$N \sigma_{\epsilon,i}^2$ with $N > m + 1$ and $\sigma_{\epsilon,i}^2 > 0$, the fixed-coefficient
Granger $F$-statistic equals $(N - (m + 1)) F_{j\to i}$. -/
theorem grangerFStat_eq_mul_locaFStat {n ι : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (dt : ℝ) (j i : n) (S : Finset ι) (cPrev epsU : ι → ℝ)
    (N m : ℕ) (σSq_j σEpsSq_i : ℝ)
    (hN : m + 1 < N) (hσEps : σEpsSq_i ≠ 0)
    (horth : ∑ t ∈ S, cPrev t * epsU t = 0)
    (hvarC : ∑ t ∈ S, (cPrev t) ^ 2 = (N : ℝ) * σSq_j)
    (hvarEps : residualSumSquares S epsU = (N : ℝ) * σEpsSq_i) :
    grangerFStat
        (residualSumSquares S (fun t ↦ restrictedResidual A dt j i (cPrev t) (epsU t)))
        (residualSumSquares S epsU) N m =
      ((N : ℝ) - ((m + 1 : ℕ) : ℝ)) * locaFStat A dt σSq_j σEpsSq_i j i := by
  have hdiff :
      residualSumSquares S (fun t ↦ restrictedResidual A dt j i (cPrev t) (epsU t)) -
          residualSumSquares S epsU =
        (delayedCausality A dt j i) ^ 2 * ((N : ℝ) * σSq_j) := by
    rw [rssDiff_eq, horth, hvarC]
    ring
  have hNpos : (0 : ℝ) < N := by
    exact_mod_cast (by omega : 0 < N)
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have hdeg : (N : ℝ) - ((m + 1 : ℕ) : ℝ) ≠ 0 := by
    have hlt : (((m + 1 : ℕ) : ℝ)) < (N : ℝ) := by exact_mod_cast hN
    linarith
  rw [grangerFStat_def, hdiff, hvarEps, locaFStat_def, ← delayedCausality_def]
  field_simp [hNne, hσEps, hdeg]

/-- Vanishing of the Granger $F$-statistic when delayed causality
$[\exp(\Delta t\,\mathsfbi{A})]_{ij} = 0$. -/
theorem grangerFStat_eq_zero_of_delayedCausality_eq_zero {n ι : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (dt : ℝ) (j i : n) (S : Finset ι) (cPrev epsU : ι → ℝ) (N m : ℕ)
    (hd : delayedCausality A dt j i = 0) :
    grangerFStat
        (residualSumSquares S (fun t ↦ restrictedResidual A dt j i (cPrev t) (epsU t)))
        (residualSumSquares S epsU) N m = 0 := by
  have hres :
      residualSumSquares S (fun t ↦ restrictedResidual A dt j i (cPrev t) (epsU t)) =
        residualSumSquares S epsU := by
    simp [residualSumSquares_def, restrictedResidual_def, hd]
  simp [grangerFStat_def, hres]

/-- Non-negativity of the logarithmic LOCA statistic $\log(1 + F_{j\to i})$ (`sec:granger`,
`eq:log-loca`) when $\sigma_j^2 \ge 0$ and $\sigma_{\epsilon,i}^2 > 0$. -/
theorem logLikelihoodCausality_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (τ σSq_j σEpsSq_i : ℝ) (j i : n)
    (hσ : 0 ≤ σSq_j) (hε : 0 < σEpsSq_i) :
    0 ≤ logLikelihoodCausality A τ σSq_j σEpsSq_i j i := by
  rw [logLikelihoodCausality_def, locaFStat_def]
  apply Real.log_nonneg
  have hnum : 0 ≤ (exp (τ • A) i j) ^ 2 * σSq_j := by positivity
  have hdiv : 0 ≤ (exp (τ • A) i j) ^ 2 * σSq_j / σEpsSq_i := div_nonneg hnum (le_of_lt hε)
  linarith

/-- Sharp characterization of vanishing logarithmic LOCA causality $\log(1 + F_{j\to i}) = 0$
(`sec:granger`, `eq:log-loca`). -/
theorem logLikelihoodCausality_eq_zero_iff {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (τ σSq_j σEpsSq_i : ℝ) (j i : n)
    (hσ : 0 < σSq_j) (hε : 0 < σEpsSq_i) :
    logLikelihoodCausality A τ σSq_j σEpsSq_i j i = 0 ↔ delayedCausality A τ j i = 0 := by
  rw [logLikelihoodCausality_def, locaFStat_def, ← delayedCausality_def]
  have hf : 0 ≤ (delayedCausality A τ j i) ^ 2 * σSq_j / σEpsSq_i := by positivity
  rw [Real.log_eq_zero]
  constructor
  · intro h
    rcases h with h1 | h1 | h1
    · linarith
    · have hzero : (delayedCausality A τ j i) ^ 2 * σSq_j / σEpsSq_i = 0 := by linarith
      rw [div_eq_zero_iff] at hzero
      rcases hzero with hmul | hε0
      · rcases mul_eq_zero.mp hmul with hsq | hσ0
        · exact sq_eq_zero_iff.mp hsq
        · linarith
      · linarith
    · linarith
  · intro hd
    right
    left
    simp [hd]

/-- Verification that the inner parenthesization in `eq:log-loca` (`sec:granger`, `main.tex`) is
essential (contrasting with an earlier v1 preprint display placing `/ σ_ε^2` outside `1 + ...`):
for $\mathsfbi{A} = 0$, $\sigma_{c_j}^2 = 1$, and $\sigma_\epsilon^2 = 2$, placing the division
outside `1 + ...` yields $\log(1/2) < 0$ despite zero causal coupling, whereas
`logLikelihoodCausality` (matching `eq:log-loca`) vanishes. -/
theorem erratum_eq406_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 0
    Real.log ((1 + (delayedCausality A 1 0 1) ^ 2 * 1) / 2) < 0 ∧
      logLikelihoodCausality A 1 1 2 0 1 = 0 := by
  intro A
  have hd : delayedCausality A 1 0 1 = 0 := by
    simp [delayedCausality_def, A]
  refine ⟨?_, ?_⟩
  · rw [hd]
    norm_num
    exact Real.log_neg (by norm_num) (by norm_num)
  · rw [logLikelihoodCausality_def, locaFStat_def, ← delayedCausality_def, hd]
    norm_num

/-- Entrywise non-negativity of integer powers of a non-negative real matrix. -/
theorem pow_nonneg_of_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℝ} (hB : ∀ i j, 0 ≤ B i j) (k : ℕ) (i j : n) :
    0 ≤ (B ^ k) i j := by
  induction k generalizing i j with
  | zero =>
    by_cases hij : i = j <;> simp [hij]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (ih i l) (hB l j)

private lemma r_pos_of_spectralRadius_lt {n : Type*} [Fintype n]
    {B : Matrix n n ℝ} {r : ℝ}
    (hr : spectralRadius ℂ (B.map Complex.ofReal) < ENNReal.ofReal r) :
    0 < r := by
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal r :=
    lt_of_le_of_lt (zero_le (a := spectralRadius ℂ (B.map Complex.ofReal))) hr
  exact ENNReal.ofReal_pos.mp hpos

private lemma spectralRadius_complex_inv_smul_lt_one {n : Type*} [Fintype n]
    {B : Matrix n n ℝ} {r : ℝ}
    (hr : spectralRadius ℂ (B.map Complex.ofReal) < ENNReal.ofReal r) :
    spectralRadius ℂ ((r⁻¹ • B).map Complex.ofReal) < 1 := by
  classical
  have hrpos : 0 < r := r_pos_of_spectralRadius_lt hr
  have hrne : r ≠ 0 := ne_of_gt hrpos
  have hrcne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrne
  have hinvne : (r : ℂ)⁻¹ ≠ 0 := inv_ne_zero hrcne
  have hmap : (r⁻¹ • B).map Complex.ofReal = (r : ℂ)⁻¹ • B.map Complex.ofReal := by
    ext i j
    simp
  rw [hmap]
  apply spectralRadius_lt_of_forall_quasispectrum_lt (r := 1)
  intro k hk
  rcases quasispectrum_eq_spectrum_union_zero ℂ ((r : ℂ)⁻¹ • B.map Complex.ofReal) ▸ hk with
    hk_spec | hk_zero
  · have hmem : (r : ℂ) * k ∈ spectrum ℂ (B.map Complex.ofReal) := by
      rw [spectrum.mem_iff] at hk_spec ⊢
      intro hunit
      apply hk_spec
      have hunit' :
          IsUnit ((r : ℂ)⁻¹ • (algebraMap ℂ (Matrix n n ℂ) ((r : ℂ) * k) - B.map Complex.ofReal)) :=
        (Units.mk0 (r : ℂ)⁻¹ hinvne • hunit.unit).isUnit
      convert hunit' using 1
      ext i j
      simp only [Algebra.algebraMap_eq_smul_one, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      rw [mul_sub, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hrcne, one_mul]
    have hle : (‖(r : ℂ) * k‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ (B.map Complex.ofReal) := by
      rw [spectralRadius_eq_of_unital]
      exact le_biSup (fun z ↦ (‖z‖₊ : ℝ≥0∞)) hmem
    have hlt : (‖(r : ℂ) * k‖₊ : ℝ≥0∞) < ENNReal.ofReal r := lt_of_le_of_lt hle hr
    have hlt' : r * ‖k‖ < r := by
      have hreal : (‖(r : ℂ) * k‖₊ : ℝ) < r := by
        rw [← ENNReal.ofReal_coe_nnreal] at hlt
        exact (ENNReal.ofReal_lt_ofReal_iff hrpos).mp hlt
      simpa [coe_nnNorm, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hrpos), norm_mul] using
        hreal
    have hklt : ‖k‖ < 1 := by nlinarith
    exact_mod_cast hklt
  · simp [Set.mem_singleton_iff.mp hk_zero]

private lemma exists_pow_norm_lt_one_complex {n : Type*} [Fintype n] [DecidableEq n]
    {C : Matrix n n ℂ} (hC : spectralRadius ℂ C < 1) :
    ∃ m : ℕ, 1 ≤ m ∧ ‖C ^ m‖ < 1 := by
  have htend :
      Tendsto (fun k : ℕ ↦ (‖C ^ k‖₊ : ℝ≥0∞) ^ (1 / (k : ℝ))) atTop
        (𝓝 (spectralRadius ℂ C)) :=
    spectrum.pow_nnNorm_pow_one_div_tendsto_nhds_spectralRadius C
  have hev : ∀ᶠ k : ℕ in atTop, (‖C ^ k‖₊ : ℝ≥0∞) ^ (1 / (k : ℝ)) < 1 :=
    (tendsto_order.mp htend).2 1 hC
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  let k : ℕ := max N 1
  have hk1 : 1 ≤ k := le_max_right N 1
  have hklt : (‖C ^ k‖₊ : ℝ≥0∞) ^ (1 / (k : ℝ)) < 1 := hN k (le_max_left N 1)
  refine ⟨k, hk1, ?_⟩
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hexp_pos : 0 < (1 / (k : ℝ)) := one_div_pos.mpr hkpos
  by_contra hge
  push Not at hge
  have h1 : (1 : ℝ≥0∞) ≤ (‖C ^ k‖₊ : ℝ≥0∞) := by
    exact_mod_cast hge
  have h2 : (1 : ℝ≥0∞) ≤ (‖C ^ k‖₊ : ℝ≥0∞) ^ (1 / (k : ℝ)) :=
    ENNReal.one_le_rpow h1 hexp_pos
  exact not_lt_of_ge h2 hklt

private lemma summable_pow_complex {n : Type*} [Fintype n] [DecidableEq n]
    {C : Matrix n n ℂ} (hC : spectralRadius ℂ C < 1) :
    Summable (fun k : ℕ ↦ C ^ k) := by
  obtain ⟨m, hm1, hnorm⟩ := exists_pow_norm_lt_one_complex hC
  let _ : NeZero m := ⟨by omega⟩
  have hmpos : 0 < m := by omega
  let M : ℝ := ∑ r ∈ Finset.range m, ‖C ^ r‖
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hgeom : Summable (fun q : ℕ ↦ ‖C ^ m‖ ^ q * M) :=
    (summable_geometric_of_lt_one (norm_nonneg _) hnorm).mul_right M
  have hprod : Summable (fun p : ℕ × Fin m ↦ ‖C ^ m‖ ^ p.1 * M) := by
    refine (summable_prod_of_nonneg fun p ↦
      mul_nonneg (pow_nonneg (norm_nonneg _) _) hM_nonneg).mpr ⟨fun _ ↦ Summable.of_finite, ?_⟩
    simpa [tsum_fintype] using hgeom.mul_left (m : ℝ)
  have hmaj : Summable (fun k : ℕ ↦ ‖C ^ m‖ ^ (k / m) * M) := by
    have heq :
        (fun k : ℕ ↦ ‖C ^ m‖ ^ (k / m) * M) =
          (fun p : ℕ × Fin m ↦ ‖C ^ m‖ ^ p.1 * M) ∘ m.divModEquiv := by
      ext k
      simp [Nat.divModEquiv]
    rw [heq]
    exact m.divModEquiv.summable_iff.mpr hprod
  apply Summable.of_norm_bounded hmaj
  intro k
  have hk_eq : k = m * (k / m) + k % m := (Nat.div_add_mod k m).symm
  have hrem_le : ‖C ^ (k % m)‖ ≤ M :=
    Finset.single_le_sum (fun r _ ↦ norm_nonneg (C ^ r))
      (Finset.mem_range.mpr (Nat.mod_lt k hmpos))
  by_cases hq : k / m = 0
  · have hkmod : k = k % m := by
      calc
        k = m * (k / m) + k % m := hk_eq
        _ = k % m := by rw [hq, mul_zero, zero_add]
    calc
      ‖C ^ k‖ = ‖C ^ (k % m)‖ := congrArg (fun d : ℕ ↦ ‖C ^ d‖) hkmod
      _ ≤ M := hrem_le
      _ = ‖C ^ m‖ ^ (k / m) * M := by simp [hq]
  · have hqpos : 0 < k / m := Nat.pos_of_ne_zero hq
    calc
      ‖C ^ k‖ = ‖(C ^ m) ^ (k / m) * C ^ (k % m)‖ := by
        conv_lhs => rw [hk_eq, pow_add, pow_mul]
      _ ≤ ‖(C ^ m) ^ (k / m)‖ * ‖C ^ (k % m)‖ := norm_mul_le _ _
      _ ≤ ‖C ^ m‖ ^ (k / m) * M :=
        mul_le_mul (norm_pow_le' _ hqpos) hrem_le (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)

private lemma hasSum_entry {n 𝕜 : Type*} [AddCommMonoid 𝕜] [TopologicalSpace 𝕜]
    {f : ℕ → Matrix n n 𝕜} {S : Matrix n n 𝕜} (hf : HasSum f S) (i j : n) :
    HasSum (fun k ↦ f k i j) (S i j) := by
  rw [HasSum] at hf ⊢
  have hcont : Continuous (fun M : Matrix n n 𝕜 ↦ M i j) :=
    (continuous_apply j).comp (continuous_apply i)
  have hcomp := (hcont.tendsto S).comp hf
  simpa [Function.comp_def, Matrix.sum_apply] using hcomp

private lemma hasSum_inv_one_sub_of_spectralRadius_lt_one {n : Type*} [Fintype n] [DecidableEq n]
    {C : Matrix n n ℝ} (hC : spectralRadius ℂ (C.map Complex.ofReal) < 1) :
    IsUnit (1 - C) ∧ HasSum (fun k : ℕ ↦ C ^ k) (1 - C)⁻¹ := by
  have hsumC : Summable (fun k : ℕ ↦ (C.map Complex.ofReal) ^ k) := summable_pow_complex hC
  have hmap_pow : ∀ k : ℕ, (C.map Complex.ofReal) ^ k = (C ^ k).map Complex.ofReal := by
    intro k
    induction k with
    | zero =>
      ext i j
      by_cases hij : i = j <;> simp [hij]
    | succ k ih =>
      rw [pow_succ, pow_succ, ih]
      ext i j
      simp [Matrix.mul_apply]
  have hsum_entry : ∀ i j : n, Summable (fun k : ℕ ↦ (C ^ k) i j) := by
    intro i j
    have h1 : Summable (fun k : ℕ ↦ ((C ^ k).map Complex.ofReal) i j) := by
      have := (hasSum_entry hsumC.hasSum i j).summable
      simpa [hmap_pow] using this
    have hre : Summable (fun k : ℕ ↦ (((C ^ k).map Complex.ofReal) i j).re) :=
      Complex.reCLM.summable h1
    simpa using hre
  have hsum : Summable (fun k : ℕ ↦ C ^ k) :=
    Pi.summable.mpr fun i ↦ Pi.summable.mpr fun j ↦ hsum_entry i j
  have htend_sum : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, C ^ k) atTop (𝓝 (∑' k : ℕ, C ^ k)) :=
    hsum.hasSum.tendsto_sum_nat
  have htend_pow : Tendsto (fun N : ℕ ↦ C ^ N) atTop (𝓝 0) :=
    hsum.tendsto_atTop_zero
  have htel : ∀ N : ℕ, (1 - C) * ∑ k ∈ Finset.range N, C ^ k = 1 - C ^ N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ']
      noncomm_ring
  have hlim_l : Tendsto (fun N : ℕ ↦ (1 - C) * ∑ k ∈ Finset.range N, C ^ k) atTop
      (𝓝 ((1 - C) * ∑' k : ℕ, C ^ k)) :=
    tendsto_const_nhds.mul htend_sum
  have hlim_r : Tendsto (fun N : ℕ ↦ 1 - C ^ N) atTop (𝓝 (1 - (0 : Matrix n n ℝ))) :=
    tendsto_const_nhds.sub htend_pow
  have hmul_eq : (1 - C) * ∑' k : ℕ, C ^ k = 1 := by
    have h := tendsto_nhds_unique (hlim_l.congr fun N ↦ htel N) hlim_r
    simpa using h
  have hinv : (1 - C)⁻¹ = ∑' k : ℕ, C ^ k :=
    Matrix.inv_eq_right_inv hmul_eq
  have hunit : IsUnit (1 - C) := isUnit_iff_exists_inv.mpr ⟨∑' k : ℕ, C ^ k, hmul_eq⟩
  refine ⟨hunit, ?_⟩
  rw [hinv]
  exact hsum.hasSum

/-- Invertibility of $\alpha\mathsfbi{I} - |\mathsfbi{A}|$ and convergent Neumann series
$\mathsfbi{M}(\alpha) = (\alpha\mathsfbi{I} - |\mathsfbi{A}|)^{-1} =
\sum_{k=0}^\infty \alpha^{-(k+1)} |\mathsfbi{A}|^k$ whenever $\alpha > \rho(|\mathsfbi{A}|)$
(`sec:graph`, `eq:M`). -/
theorem hasSum_globalCausalityMatrix {n α : Type*} [Fintype n] [DecidableEq n]
    [SeminormedAddCommGroup α] (A : Matrix n n α) {r : ℝ}
    (hr : spectralRadius ℂ ((entrywiseAbs A).map Complex.ofReal) < ENNReal.ofReal r) :
    IsUnit (r • (1 : Matrix n n ℝ) - entrywiseAbs A) ∧
      HasSum (fun k : ℕ ↦ (r ^ (k + 1))⁻¹ • entrywiseAbs A ^ k) (globalCausalityMatrix A r) := by
  have hrpos : 0 < r := r_pos_of_spectralRadius_lt hr
  have hrne : r ≠ 0 := ne_of_gt hrpos
  have hC : spectralRadius ℂ ((r⁻¹ • entrywiseAbs A).map Complex.ofReal) < 1 :=
    spectralRadius_complex_inv_smul_lt_one hr
  obtain ⟨hunitC, hsumC⟩ := hasSum_inv_one_sub_of_spectralRadius_lt_one hC
  have hfac : r • (1 : Matrix n n ℝ) - entrywiseAbs A = r • (1 - r⁻¹ • entrywiseAbs A) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hrne, one_mul]
  have hunit : IsUnit (r • (1 : Matrix n n ℝ) - entrywiseAbs A) := by
    rw [hfac]
    exact (Units.mk0 r hrne • hunitC.unit).isUnit
  have hinv_eq : globalCausalityMatrix A r = r⁻¹ • (1 - r⁻¹ • entrywiseAbs A)⁻¹ := by
    rw [globalCausalityMatrix_def, hfac]
    apply Matrix.inv_eq_right_inv
    have hmul : (1 - r⁻¹ • entrywiseAbs A) * (1 - r⁻¹ • entrywiseAbs A)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hunitC)
    calc
      (r • (1 - r⁻¹ • entrywiseAbs A)) * (r⁻¹ • (1 - r⁻¹ • entrywiseAbs A)⁻¹) =
          (r * r⁻¹) • ((1 - r⁻¹ • entrywiseAbs A) * (1 - r⁻¹ • entrywiseAbs A)⁻¹) := by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = 1 := by rw [mul_inv_cancel₀ hrne, hmul, one_smul]
  refine ⟨hunit, ?_⟩
  rw [hinv_eq]
  have hsmul_sum := hsumC.const_smul r⁻¹
  convert hsmul_sum using 1
  ext k
  rw [smul_pow, inv_pow, smul_smul, pow_succ', mul_inv]

/-- Entrywise non-negativity of the global causality matrix $\mathsfbi{M}(\alpha)$ for
$\alpha > \rho(|\mathsfbi{A}|)$. -/
theorem globalCausalityMatrix_nonneg {n α : Type*} [Fintype n] [DecidableEq n]
    [SeminormedAddCommGroup α] (A : Matrix n n α) {r : ℝ}
    (hr : spectralRadius ℂ ((entrywiseAbs A).map Complex.ofReal) < ENNReal.ofReal r) (i j : n) :
    0 ≤ globalCausalityMatrix A r i j := by
  have hrpos : 0 < r := r_pos_of_spectralRadius_lt hr
  obtain ⟨_, hsum⟩ := hasSum_globalCausalityMatrix A hr
  have hentry := hasSum_entry hsum i j
  exact ge_of_tendsto' hentry.tendsto_sum_nat fun N ↦
    Finset.sum_nonneg fun k _ ↦ by
      simp only [Matrix.smul_apply, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr (pow_nonneg (le_of_lt hrpos) _))
        (pow_nonneg_of_nonneg (Matrix.entrywiseAbs_isEntrywiseNonneg A) k i j)

/-- Entrywise domination (`sec:graph`): for every $N \in \mathbb{N}$ and
$\alpha > \rho(|\mathsfbi{A}|)$,
$\sum_{k < N} \alpha^{-(k+1)} |\mathsfbi{A}^k|_{ij} \le M(\alpha)_{ij}$. -/
theorem absPowerSeriesPartial_le_globalCausalityMatrix {n α : Type*} [Fintype n] [DecidableEq n]
    [SeminormedRing α] [NormOneClass α] (A : Matrix n n α) {r : ℝ}
    (hr : spectralRadius ℂ ((entrywiseAbs A).map Complex.ofReal) < ENNReal.ofReal r)
    (N : ℕ) (i j : n) :
    absPowerSeriesPartial A r N i j ≤ globalCausalityMatrix A r i j := by
  have hrpos : 0 < r := r_pos_of_spectralRadius_lt hr
  obtain ⟨_, hsum⟩ := hasSum_globalCausalityMatrix A hr
  have hentry := hasSum_entry hsum i j
  calc
    absPowerSeriesPartial A r N i j =
        ∑ k ∈ Finset.range N, (r ^ (k + 1))⁻¹ * entrywiseAbs (A ^ k) i j := by
      simp [absPowerSeriesPartial_def, Matrix.sum_apply]
    _ ≤ ∑ k ∈ Finset.range N, (r ^ (k + 1))⁻¹ * (entrywiseAbs A ^ k) i j := by
      gcongr with k _
      exact entrywiseAbs_pow_le A k i j
    _ ≤ globalCausalityMatrix A r i j := by
      apply sum_le_hasSum (Finset.range N) _ hentry
      intro k _
      simp only [Matrix.smul_apply, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr (pow_nonneg (le_of_lt hrpos) _))
        (pow_nonneg_of_nonneg (Matrix.entrywiseAbs_isEntrywiseNonneg A) k i j)

/-- Zero-entry equivalence for $\mathsfbi{M}(\alpha)$ (`sec:graph`, `sec:bt`): for
$\alpha > \rho(|\mathsfbi{A}|)$, $M(\alpha)_{ij} = 0$ if and only if $(|\mathsfbi{A}|^k)_{ij} = 0$
for all $k \in \mathbb{N}$. -/
theorem globalCausalityMatrix_eq_zero_iff {n α : Type*} [Fintype n] [DecidableEq n]
    [SeminormedAddCommGroup α] (A : Matrix n n α) {r : ℝ}
    (hr : spectralRadius ℂ ((entrywiseAbs A).map Complex.ofReal) < ENNReal.ofReal r) (i j : n) :
    globalCausalityMatrix A r i j = 0 ↔ ∀ k : ℕ, (entrywiseAbs A ^ k) i j = 0 := by
  have hrpos : 0 < r := r_pos_of_spectralRadius_lt hr
  obtain ⟨_, hsum⟩ := hasSum_globalCausalityMatrix A hr
  have hentry :
      HasSum (fun k : ℕ ↦ (r ^ (k + 1))⁻¹ * (entrywiseAbs A ^ k) i j)
        (globalCausalityMatrix A r i j) := by
    simpa [Matrix.smul_apply, smul_eq_mul] using hasSum_entry hsum i j
  have hnonneg : ∀ k : ℕ, 0 ≤ (r ^ (k + 1))⁻¹ * (entrywiseAbs A ^ k) i j := fun k ↦
    mul_nonneg (inv_nonneg.mpr (pow_nonneg (le_of_lt hrpos) _))
      (pow_nonneg_of_nonneg (Matrix.entrywiseAbs_isEntrywiseNonneg A) k i j)
  constructor
  · intro hzero k
    have hterm : (r ^ (k + 1))⁻¹ * (entrywiseAbs A ^ k) i j = 0 := by
      have hle : (r ^ (k + 1))⁻¹ * (entrywiseAbs A ^ k) i j ≤ globalCausalityMatrix A r i j := by
        have := sum_le_hasSum {k} (fun m _ ↦ hnonneg m) hentry
        simpa using this
      linarith [hnonneg k]
    rcases mul_eq_zero.mp hterm with hinv0 | hpow0
    · exfalso
      exact inv_ne_zero (pow_ne_zero _ (ne_of_gt hrpos)) hinv0
    · exact hpow0
  · intro hall
    have hfun : (fun k : ℕ ↦ (r ^ (k + 1))⁻¹ * (entrywiseAbs A ^ k) i j) = 0 := by
      ext k
      simp [hall k]
    rw [hfun] at hentry
    exact hentry.unique hasSum_zero

/-- If $M(\alpha)_{ij} = 0$ for $\alpha > \rho(|\mathsfbi{A}|)$, then every matrix power satisfies
$(\mathsfbi{A}^k)_{ij} = 0$ (`sec:graph`, `eq:M`, `sec:bt`, `main.tex`). -/
theorem pow_eq_zero_of_globalCausalityMatrix_eq_zero {n α : Type*} [Fintype n] [DecidableEq n]
    [NormedRing α] [NormOneClass α] (A : Matrix n n α) {r : ℝ}
    (hr : spectralRadius ℂ ((entrywiseAbs A).map Complex.ofReal) < ENNReal.ofReal r) {i j : n}
    (hM : globalCausalityMatrix A r i j = 0) (k : ℕ) :
    (A ^ k) i j = 0 := by
  have habs0 : (entrywiseAbs A ^ k) i j = 0 :=
    (globalCausalityMatrix_eq_zero_iff A hr i j).mp hM k
  have hle : ‖(A ^ k) i j‖ ≤ 0 := by
    calc
      ‖(A ^ k) i j‖ = entrywiseAbs (A ^ k) i j := (Matrix.entrywiseAbs_apply (A ^ k) i j).symm
      _ ≤ (entrywiseAbs A ^ k) i j := entrywiseAbs_pow_le A k i j
      _ = 0 := habs0
  exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))

/-- Fundamental global-to-delayed causality implication (`sec:graph`): if $M(\alpha)_{ij} = 0$
for $\alpha > \rho(|\mathsfbi{A}|)$, then the delayed causality sensitivity
$[\exp(t\mathsfbi{A})]_{ij}$ vanishes identically for all time horizons $t$. -/
theorem delayedCausality_eq_zero_of_globalCausalityMatrix_eq_zero {n 𝕜 : Type*} [Fintype n]
    [DecidableEq n] [RCLike 𝕜] (A : Matrix n n 𝕜) {r : ℝ}
    (hr : spectralRadius ℂ ((entrywiseAbs A).map Complex.ofReal) < ENNReal.ofReal r) {i j : n}
    (hM : globalCausalityMatrix A r i j = 0) (t : 𝕜) :
    delayedCausality A t j i = 0 := by
  have hsum : Summable (fun k : ℕ ↦ (k.factorial : 𝕜)⁻¹ • (t • A) ^ k) := by
    refine Summable.of_norm_bounded (Real.summable_pow_div_factorial ‖t • A‖) fun k ↦ ?_
    by_cases hk : k = 0
    · subst hk
      by_cases hn : Nonempty n
      · simp
      · have hEmp : IsEmpty n := not_nonempty_iff.mp hn
        simp [Subsingleton.elim (1 : Matrix n n 𝕜) 0]
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
      rw [norm_smul, norm_inv, RCLike.norm_natCast, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (norm_pow_le' _ hkpos)
        (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hentry :
      HasSum (fun k : ℕ ↦ ((k.factorial : 𝕜)⁻¹ • (t • A) ^ k) i j) (exp (t • A) i j) := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := 𝕜)]
    exact hasSum_entry hsum.hasSum i j
  have hzero_term : (fun k : ℕ ↦ ((k.factorial : 𝕜)⁻¹ • (t • A) ^ k) i j) = 0 := by
    ext k
    have hpow := pow_eq_zero_of_globalCausalityMatrix_eq_zero A hr hM k
    simp [smul_pow, Matrix.smul_apply, hpow]
  rw [delayedCausality_def]
  rw [hzero_term] at hentry
  exact hentry.unique hasSum_zero

/-- Sufficient norm criterion for the global causality spectral radius condition: if
$\|\,|\mathsfbi{A}|\,\| < r$ in the operator norm, then $\rho_{\mathbb{C}}(|\mathsfbi{A}|) < r$. -/
theorem spectralRadius_complex_entrywiseAbs_lt_of_norm_lt {n α : Type*} [Fintype n] [DecidableEq n]
    [SeminormedAddCommGroup α] (A : Matrix n n α) {r : ℝ}
    (hr : ‖(entrywiseAbs A).map Complex.ofReal‖ < r) :
    spectralRadius ℂ ((entrywiseAbs A).map Complex.ofReal) < ENNReal.ofReal r := by
  have hrpos : 0 < r := lt_of_le_of_lt (norm_nonneg _) hr
  have hle : spectralRadius ℂ ((entrywiseAbs A).map Complex.ofReal) ≤
      ‖(entrywiseAbs A).map Complex.ofReal‖₊ :=
    spectralRadius_le_nnNorm ((entrywiseAbs A).map Complex.ofReal)
  have hlt : (‖(entrywiseAbs A).map Complex.ofReal‖₊ : ℝ≥0∞) < ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_lt_ofReal_iff hrpos] at *
    simpa [ENNReal.ofReal_coe_nnreal, coe_nnNorm] using hr
  exact lt_of_le_of_lt hle hlt

/-- Timescale rescaling invariance (`sec:graph`, `main.tex`): rescaling $\tau = t / a$ ($a > 0$)
transforms $\dot{\mathbf{c}} = \mathsfbi{A}\mathbf{c}$ into
$d\mathbf{c}/d\tau = (a\mathsfbi{A})\mathbf{c}$, satisfying
$(\mathsfbi{I} - |a\mathsfbi{A}|)^{-1} = a^{-1} \mathsfbi{M}(a^{-1})$. -/
theorem globalCausalityMatrix_smul_timescale {n α : Type*} [Fintype n] [DecidableEq n]
    [NormedRing α] [NormedSpace ℝ α] (A : Matrix n n α) {a : ℝ} (ha : 0 < a) :
    (1 - entrywiseAbs (a • A))⁻¹ = a⁻¹ • globalCausalityMatrix A a⁻¹ := by
  have hane : a ≠ 0 := ne_of_gt ha
  have habs : entrywiseAbs (a • A) = a • entrywiseAbs A := by
    rw [Matrix.entrywiseAbs_smul, Real.norm_of_nonneg (le_of_lt ha)]
  rw [globalCausalityMatrix_def, habs]
  have hmat : 1 - a • entrywiseAbs A = a • (a⁻¹ • (1 : Matrix n n ℝ) - entrywiseAbs A) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hane, one_mul]
  rw [hmat]
  by_cases hunit : IsUnit (a⁻¹ • (1 : Matrix n n ℝ) - entrywiseAbs A)
  · apply Matrix.inv_eq_right_inv
    have hmul :
        (a⁻¹ • (1 : Matrix n n ℝ) - entrywiseAbs A) *
          (a⁻¹ • (1 : Matrix n n ℝ) - entrywiseAbs A)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hunit)
    calc
      (a • (a⁻¹ • (1 : Matrix n n ℝ) - entrywiseAbs A)) *
          (a⁻¹ • (a⁻¹ • (1 : Matrix n n ℝ) - entrywiseAbs A)⁻¹) =
        (a * a⁻¹) • ((a⁻¹ • (1 : Matrix n n ℝ) - entrywiseAbs A) *
          (a⁻¹ • (1 : Matrix n n ℝ) - entrywiseAbs A)⁻¹) := by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = 1 := by rw [mul_inv_cancel₀ hane, hmul, one_smul]
  · have hdet0 : (a⁻¹ • (1 : Matrix n n ℝ) - entrywiseAbs A).det = 0 := by
      by_contra hne
      exact hunit ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne))
    have hdet0' : (a • (a⁻¹ • (1 : Matrix n n ℝ) - entrywiseAbs A)).det = 0 := by
      rw [Matrix.det_smul, hdet0, mul_zero]
    rw [Matrix.nonsing_inv_apply_not_isUnit (a • (a⁻¹ • (1 : Matrix n n ℝ) - entrywiseAbs A))
        (by simp [hdet0']),
      Matrix.nonsing_inv_apply_not_isUnit (a⁻¹ • (1 : Matrix n n ℝ) - entrywiseAbs A)
        (by simp [hdet0]),
      smul_zero]

end

end Papers.arxiv_2506_08118
