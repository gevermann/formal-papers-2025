module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abay Zhakenov, Pradip Kattel, Natan Andrei,
   "Thermodynamics in a split Hilbert space: Quantum impurity at the edge of the Heisenberg
   chain", arXiv:2508.19334 (v1), https://arxiv.org/abs/2508.19334v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Papers.arxiv_2508_19334.KernelsAndTBA
public import Papers.arxiv_2508_19334.Model

/-!
# Split-Hilbert-Space Tower Free Energies, TBA Fixed Points, and Impurity Entropies

Formalizes the Fourier-space Takahashi operator inversion and kernel fusion
$\widehat{G}(\xi) \widehat{A}_{nm}(\xi) = \widehat{Y}_{nm}(\xi)$, the stationary IR ($T = 0$)
and UV ($T = \infty$) algebraic TBA solutions $\eta_n^{T=0} = n^2 - 1$ ($n \ge 1$, $\eta_0 = 0$)
and $\eta_n^{T=\infty} = (n + 1)^2 - 1$, the UV bulk saddle-point entropy discrepancy
$\mathcal{S}_{\mathrm{saddle}}^0(\infty) = N\ln 2 + \frac{1}{2}\ln 2$, the multi-tower
Boltzmann-weighted Shannon mixing entropy decomposition, the TBA-derived IR and UV impurity
entropies across all three towers ($\mathcal{T}_{\mathrm{str}}, \mathcal{T}_{\mathrm{BS}},
\mathcal{T}_{\mathrm{hBS}}$) and all four phases, the universal high-temperature impurity
entropy $S_{\mathrm{imp}}(\infty) = \ln 2$, and the asymptotic Hilbert-space dimension sum
rules $\sum_k \dim \mathcal{T}_k = |\mathrm{SpinConfig}(N)| = 2^{N+1}$.

## Main definitions

* `Papers.arxiv_2508_19334.fourierKernelA`: Fourier symbol $\widehat{A}_{nm}(\xi)$ of the TBA
  scattering kernel.
* `Papers.arxiv_2508_19334.etaIR`, `Papers.arxiv_2508_19334.etaUV`: stationary IR ($T = 0$)
  and UV ($T = \infty$) algebraic TBA occupation ratios satisfying $\eta_0 = 0$.
* `Papers.arxiv_2508_19334.bulkSaddleEntropyUV`: infinite-temperature (UV) bulk saddle-point
  entropy $\mathcal{S}_{\mathrm{saddle}}^0(T = \infty)$.
* `Papers.arxiv_2508_19334.towerTotalImpurityFreeEnergy`,
  `Papers.arxiv_2508_19334.towerBoltzmannWeight`: multi-tower partition sum
  $F_{\mathrm{imp}} = -T \ln \sum_k e^{-F_k^{\mathrm{imp}}/T}$ and thermal weights $p_k(T)$.
* `Papers.arxiv_2508_19334.stringTowerEntropyFromEta`,
  `Papers.arxiv_2508_19334.boundaryStringEntropyFromEta`,
  `Papers.arxiv_2508_19334.higherBoundaryStringEntropyFromEta`: general constant-$\eta$ TBA
  tower entropy functionals and their IR/UV specializations (`stringTowerEntropyIR`,
  `stringTowerEntropyUV`, `boundaryStringEntropyIR`, `boundaryStringEntropyUV`,
  `higherBoundaryStringEntropyIR`, `higherBoundaryStringEntropyUV`).
* `Papers.arxiv_2508_19334.towerAsymptoticDim`: TBA-predicted tower dimension
  $2^N e^{\mathcal{S}_k^{\mathrm{imp}}(T = \infty)}$.

## Main results

* `Papers.arxiv_2508_19334.takahashi_fourier_inv_one`,
  `Papers.arxiv_2508_19334.takahashi_fourier_inv_succ`,
  `Papers.arxiv_2508_19334.takahashi_fourier_kernelY`: exact Fourier-space Takahashi operator
  inversion and fusion identity $\widehat{G} \widehat{A}_{nm} = \widehat{Y}_{nm}$.
* `Papers.arxiv_2508_19334.etaIR_tba_recurrence`,
  `Papers.arxiv_2508_19334.etaUV_tba_recurrence_one`,
  `Papers.arxiv_2508_19334.etaUV_tba_recurrence`: algebraic TBA recurrences and large-$n$
  growth limits.
* `Papers.arxiv_2508_19334.bulkSaddleEntropyUV_eq`,
  `Papers.arxiv_2508_19334.bulkSaddleEntropyUV_sub_exact`: UV bulk saddle-point entropy
  $N\ln 2 + \frac{1}{2}\ln 2$ and Fredholm discrepancy $\frac{1}{2}\ln 2$.
* `Papers.arxiv_2508_19334.hasDerivAt_towerTotalImpurityFreeEnergy`: exact Boltzmann + Shannon
  tower-mixing entropy decomposition.
* `Papers.arxiv_2508_19334.kondo_tower_entropies`,
  `Papers.arxiv_2508_19334.abm_tower_entropies`,
  `Papers.arxiv_2508_19334.fbm_tower_entropies`,
  `Papers.arxiv_2508_19334.localMoment_tower_entropy_sums`,
  `Papers.arxiv_2508_19334.tendsto_towerTotalImpurityEntropy_uv`: closed-form IR/UV tower
  entropies and universal $S_{\mathrm{imp}}(\infty) = \ln 2$ across all four phases.
* `Papers.arxiv_2508_19334.abm_hilbert_space_split`,
  `Papers.arxiv_2508_19334.fbm_hilbert_space_split`,
  `Papers.arxiv_2508_19334.localMoment_hilbert_space_split`,
  `Papers.arxiv_2508_19334.tendsto_localMoment_tower_fractions`: Hilbert-space dimension sum
  rules $\sum_k \dim \mathcal{T}_k = |\mathrm{SpinConfig}(N)|$ and $\gamma \to \infty$ limit.

## Source correspondence

* `main.tex` (`arXiv:2508.19334v1`):
  - Eqs. (554), (577)–(581): `takahashi_fourier_inv_one`, `takahashi_fourier_inv_succ`, and
    `takahashi_fourier_kernelY`.
  - Line 337 & Eqs. (674)–(695): `etaIR`, `etaUV`, `etaIR_tba_recurrence`,
    `tendsto_log_etaIR_div_atTop`, `etaUV_tba_recurrence_one`, `etaUV_tba_recurrence`, and
    `tendsto_log_etaUV_div_atTop`.
  - Eqs. (659), (699)–(719): `stringTowerEntropyFromEta`, `stringTowerEntropyIR`,
    `stringTowerEntropyUV`, and their closed-form evaluations.
  - Eqs. (722)–(727): `bulkSaddleEntropyUV`, `bulkSaddleEntropyUV_eq`, and
    `bulkSaddleEntropyUV_sub_exact`.
  - Eqs. (761), (772), (780)–(791): `boundaryStringEntropyFromEta`, `boundaryStringEntropyIR`,
    `boundaryStringEntropyUV`, and their closed-form evaluations.
  - Eqs. (814), (825)–(830): `higherBoundaryStringEntropyFromEta`,
    `higherBoundaryStringEntropyIR`, `higherBoundaryStringEntropyUV`, and their closed-form
    evaluations (note: inside the subsection `Higher-order boundary string`, Eq. (829) prints the
    LHS subscript as $\mathcal{S}_{\mathrm{BS}}^{\mathrm{imp}}(T \to \infty)$ instead of
    $\mathcal{S}_{\mathrm{hBS}}^{\mathrm{imp}}(T \to \infty)$, confirmed by Fig. 5 caption line
    1108 giving $S_{\mathrm{imp}}^{\mathcal{T}_{\mathrm{hBS}}} = -\ln 6$ at $J = -5$).
  - Lines 363, 397, 976–980 (Fig. 2 caption) & 1103–1108 (Fig. 5 caption):
    `abm_hilbert_space_split`, `fbm_hilbert_space_split`, `localMoment_hilbert_space_split`, and
    `tendsto_localMoment_tower_fractions`.
-/

public section

open Filter Topology
open scoped BigOperators

namespace Papers.arxiv_2508_19334

/-! ### Fourier-Space Takahashi Operator Inversion and Kernel Fusion -/

/-- Elementary hyperbolic-secant exponential cancellation:
$\frac{1}{2\cosh(\pi\xi)} \bigl(e^{-\pi(r - 1)|\xi|} + e^{-\pi(r + 1)|\xi|}\bigr) =
e^{-\pi r |\xi|}$ for every $r \ge 1$ and $\xi \in \mathbb{R}$. -/
theorem sechKernel_mul_exp_pair {r : ℕ} (hr : 1 ≤ r) (ξ : ℝ) :
    sechKernel ξ *
        (Real.exp (-Real.pi * ((r - 1 : ℕ) : ℝ) * |ξ|) +
          Real.exp (-Real.pi * ((r + 1 : ℕ) : ℝ) * |ξ|)) =
      Real.exp (-Real.pi * (r : ℝ) * |ξ|) := by
  rw [sechKernel_def, Real.cosh_eq]
  have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    have : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := Int.ofNat_sub hr
    exact_mod_cast this
  rw [hcast]
  have he1 : Real.exp (-Real.pi * ((r : ℝ) - 1) * |ξ|) =
      Real.exp (-Real.pi * (r : ℝ) * |ξ|) * Real.exp (Real.pi * |ξ|) := by
    rw [← Real.exp_add]; congr 1; ring
  have he2 : Real.exp (-Real.pi * ((r + 1 : ℕ) : ℝ) * |ξ|) =
      Real.exp (-Real.pi * (r : ℝ) * |ξ|) * Real.exp (-Real.pi * |ξ|) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  have hcosh_abs : Real.exp (Real.pi * ξ) + Real.exp (-(Real.pi * ξ)) =
      Real.exp (Real.pi * |ξ|) + Real.exp (-Real.pi * |ξ|) := by
    rcases le_total 0 ξ with hge | hle
    · rw [abs_of_nonneg hge, neg_mul]
    · rw [abs_of_nonpos hle]
      have e1 : Real.pi * -ξ = -(Real.pi * ξ) := by ring
      have e2 : -Real.pi * -ξ = Real.pi * ξ := by ring
      rw [e1, e2, add_comm]
  rw [he1, he2, hcosh_abs]
  have hden : Real.exp (Real.pi * |ξ|) + Real.exp (-Real.pi * |ξ|) ≠ 0 := by positivity
  field_simp [hden]

/-- Fourier-space Takahashi inversion at $n = 1$ (Eq. (554)):
$\widehat{K}_1(\xi) - \widehat{G}(\xi) \widehat{K}_2(\xi) = \widehat{G}(\xi)$. -/
theorem takahashi_fourier_inv_one (ξ : ℝ) :
    Real.exp (-Real.pi * |ξ|) - sechKernel ξ * Real.exp (-Real.pi * 2 * |ξ|) =
      sechKernel ξ := by
  have h := sechKernel_mul_exp_pair (r := 1) le_rfl ξ
  simp only [Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul, Real.exp_zero, Nat.cast_one,
    mul_one] at h
  have h2 : ((1 + 1 : ℕ) : ℝ) = 2 := by norm_num
  rw [h2] at h
  linarith

/-- Fourier-space Takahashi inversion at $n \ge 2$ (Eq. (554)):
$\widehat{K}_n(\xi) - \widehat{G}(\xi)\bigl(\widehat{K}_{n-1}(\xi) + \widehat{K}_{n+1}(\xi)\bigr)
= 0$. -/
theorem takahashi_fourier_inv_succ {n : ℕ} (hn : 2 ≤ n) (ξ : ℝ) :
    Real.exp (-Real.pi * (n : ℝ) * |ξ|) -
      sechKernel ξ *
        (Real.exp (-Real.pi * ((n - 1 : ℕ) : ℝ) * |ξ|) +
          Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) * |ξ|)) = 0 := by
  have h := sechKernel_mul_exp_pair (r := n) (by omega) ξ
  linarith

/-- Fourier symbol $\widehat{A}_{nm}(\xi) = \sum_{l=1}^{\min(n,m)}
\bigl(e^{-\pi(n + m - 2l)|\xi|} + e^{-\pi(n + m + 2 - 2l)|\xi|}\bigr)$ of the TBA
scattering matrix $A_{nm} = \delta_{nm} + a_{nm}$ (Eqs. (542), (581)). -/
noncomputable def fourierKernelA (n m : ℕ) (ξ : ℝ) : ℝ :=
  ∑ l ∈ Finset.Icc 1 (min n m),
    (Real.exp (-Real.pi * ((n + m - 2 * l : ℕ) : ℝ) * |ξ|) +
      Real.exp (-Real.pi * ((n + m + 2 - 2 * l : ℕ) : ℝ) * |ξ|))

theorem fourierKernelA_def (n m : ℕ) (ξ : ℝ) :
    fourierKernelA n m ξ =
      ∑ l ∈ Finset.Icc 1 (min n m),
        (Real.exp (-Real.pi * ((n + m - 2 * l : ℕ) : ℝ) * |ξ|) +
          Real.exp (-Real.pi * ((n + m + 2 - 2 * l : ℕ) : ℝ) * |ξ|)) := by
  unfold fourierKernelA; exact (zero_add _).symm.trans (zero_add _)

/-- Fourier-space fusion identity $\widehat{G}(\xi) \widehat{A}_{nm}(\xi) = \widehat{Y}_{nm}(\xi)$
for all $n, m \ge 1$ (Eq. (581)). -/
theorem takahashi_fourier_kernelY (n m : ℕ) (ξ : ℝ) :
    sechKernel ξ * fourierKernelA n m ξ =
      ∑ l ∈ Finset.Icc 1 (min n m),
        Real.exp (-Real.pi * ((n + m + 1 - 2 * l : ℕ) : ℝ) * |ξ|) := by
  rw [fourierKernelA_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  simp only [Finset.mem_Icc] at hl
  have hr : 1 ≤ n + m + 1 - 2 * l := by omega
  have hsub1 : n + m + 1 - 2 * l - 1 = n + m - 2 * l := by omega
  have hadd1 : n + m + 1 - 2 * l + 1 = n + m + 2 - 2 * l := by omega
  have h := sechKernel_mul_exp_pair hr ξ
  rwa [hsub1, hadd1] at h

/-! ### Stationary IR ($T = 0$) and UV ($T = \infty$) TBA Algebraic Solutions -/

/-- Zero-temperature (IR, $T = 0$) stationary TBA occupation ratio $\eta_n^{T=0}$ satisfying the
boundary condition $\eta_0^{T=0} = 0$ and $\eta_n^{T=0} = n^2 - 1$ for $n \ge 1$
(line 337, Eq. (692)). -/
noncomputable def etaIR (n : ℕ) : ℝ :=
  if n = 0 then 0 else (n : ℝ) ^ 2 - 1

theorem etaIR_def (n : ℕ) : etaIR n = if n = 0 then 0 else (n : ℝ) ^ 2 - 1 := by
  unfold etaIR; exact (zero_add _).symm.trans (zero_add _)

/-- Infinite-temperature (UV, $T = \infty$) stationary TBA occupation ratio
$\eta_n^{T=\infty} = (n + 1)^2 - 1$, automatically satisfying $\eta_0^{T=\infty} = 0$
(line 337, Eq. (693)). -/
noncomputable def etaUV (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ 2 - 1

theorem etaUV_def (n : ℕ) : etaUV n = ((n : ℝ) + 1) ^ 2 - 1 := by
  unfold etaUV; exact (zero_add _).symm.trans (zero_add _)

@[simp]
theorem etaIR_zero : etaIR 0 = 0 := by
  rw [etaIR_def]; simp

@[simp]
theorem etaIR_one : etaIR 1 = 0 := by
  rw [etaIR_def]; norm_num

@[simp]
theorem etaUV_zero : etaUV 0 = 0 := by
  rw [etaUV_def]; norm_num

theorem one_add_etaIR_zero : 1 + etaIR 0 = 1 := by
  rw [etaIR_zero]; ring

theorem one_add_etaIR {n : ℕ} (hn : 1 ≤ n) : 1 + etaIR n = (n : ℝ) ^ 2 := by
  rw [etaIR_def]
  split_ifs with h
  · omega
  · ring

@[simp]
theorem one_add_etaUV (n : ℕ) : 1 + etaUV n = ((n : ℝ) + 1) ^ 2 := by
  rw [etaUV_def]; ring

theorem etaIR_pos {n : ℕ} (hn : 2 ≤ n) : 0 < etaIR n := by
  rw [etaIR_def]
  split_ifs with h
  · omega
  · have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    nlinarith

theorem etaUV_pos {n : ℕ} (hn : 1 ≤ n) : 0 < etaUV n := by
  rw [etaUV_def]
  have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  nlinarith

/-- Zero-temperature (IR) algebraic TBA recurrence (Eq. (677)):
$\ln \eta_n^{T=0} = \frac{1}{2} \ln\bigl[(1 + \eta_{n-1}^{T=0})(1 + \eta_{n+1}^{T=0})\bigr]$
for every $n \ge 2$. -/
theorem etaIR_tba_recurrence {n : ℕ} (hn : 2 ≤ n) :
    Real.log (etaIR n) =
      (1 / 2) * Real.log ((1 + etaIR (n - 1)) * (1 + etaIR (n + 1))) := by
  rw [one_add_etaIR (by omega), one_add_etaIR (by omega), etaIR_def]
  split_ifs with h
  · omega
  · have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      have : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := Int.ofNat_sub (by omega)
      exact_mod_cast this
    rw [hcast]
    have hsq : (((n : ℝ) - 1) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2) = ((n : ℝ) ^ 2 - 1) ^ 2 := by
      push_cast; ring
    rw [hsq, Real.log_pow]
    push_cast
    ring

/-- Infinite-temperature (UV) algebraic TBA boundary equation at $n = 1$ (Eq. (684)):
$\ln \eta_1^{T=\infty} = \frac{1}{2} \ln(1 + \eta_2^{T=\infty})$. -/
theorem etaUV_tba_recurrence_one :
    Real.log (etaUV 1) = (1 / 2) * Real.log (1 + etaUV 2) := by
  rw [etaUV_def, one_add_etaUV]
  have h1 : (((1 : ℕ) : ℝ) + 1) ^ 2 - 1 = 3 := by norm_num
  have h2 : (((2 : ℕ) : ℝ) + 1) ^ 2 = 3 ^ 2 := by norm_num
  rw [h1, h2, Real.log_pow]
  push_cast
  ring

/-- Infinite-temperature (UV) algebraic TBA recurrence for $n \ge 2$ (Eq. (685)):
$\ln \eta_n^{T=\infty} = \frac{1}{2} \ln\bigl[(1 + \eta_{n-1}^{T=\infty})
(1 + \eta_{n+1}^{T=\infty})\bigr]$. -/
theorem etaUV_tba_recurrence {n : ℕ} (hn : 2 ≤ n) :
    Real.log (etaUV n) =
      (1 / 2) * Real.log ((1 + etaUV (n - 1)) * (1 + etaUV (n + 1))) := by
  rw [one_add_etaUV, one_add_etaUV, etaUV_def]
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    have : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := Int.ofNat_sub (by omega)
    exact_mod_cast this
  rw [hcast]
  have hsq : ((((n : ℝ) - 1) + 1) ^ 2 * (((n + 1 : ℕ) : ℝ) + 1) ^ 2) =
      (((n : ℝ) + 1) ^ 2 - 1) ^ 2 := by
    push_cast; ring
  rw [hsq, Real.log_pow]
  push_cast
  ring

/-- IR asymptotic growth condition $\lim_{n \to \infty} \frac{\ln \eta_n^{T=0}}{n} = 0$
(Eq. (678)). -/
theorem tendsto_log_etaIR_div_atTop :
    Tendsto (fun n : ℕ ↦ Real.log (etaIR n) / (n : ℝ)) atTop (𝓝 0) := by
  have hbase : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
    simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hcomp := hbase.comp hnat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa [Function.comp_def] using hcomp.const_mul (2 : ℝ)) ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg n)
    rw [etaIR_def]
    split_ifs with h
    · omega
    · have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
      nlinarith
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hle : etaIR n ≤ (n : ℝ) ^ 2 := by
      rw [etaIR_def]
      split_ifs with h
      · omega
      · linarith
    have hlog := Real.log_le_log (etaIR_pos hn) hle
    rw [Real.log_pow] at hlog
    push_cast at hlog
    have hdiv := div_le_div_of_nonneg_right hlog hnpos.le
    linarith [show 2 * Real.log (n : ℝ) / (n : ℝ) = 2 * (Real.log (n : ℝ) / (n : ℝ)) by ring]

/-- UV asymptotic growth condition $\lim_{n \to \infty} \frac{\ln \eta_n^{T=\infty}}{n} = 0$
(Eq. (686)). -/
theorem tendsto_log_etaUV_div_atTop :
    Tendsto (fun n : ℕ ↦ Real.log (etaUV n) / (n : ℝ)) atTop (𝓝 0) := by
  have hbase : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
    simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hcomp := hbase.comp hnat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa [Function.comp_def] using hcomp.const_mul (3 : ℝ)) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_nonneg (Real.log_nonneg (by
      have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
      rw [etaUV_def]; nlinarith)) (Nat.cast_nonneg n)
  · filter_upwards [eventually_ge_atTop 3] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    have hle : etaUV n ≤ (n : ℝ) ^ 3 := by
      rw [etaUV_def]
      have h1 : ((n : ℝ) + 1) ^ 2 - 1 ≤ 3 * (n : ℝ) ^ 2 := by nlinarith
      have h2 : 3 * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by
        calc 3 * (n : ℝ) ^ 2 ≤ (n : ℝ) * (n : ℝ) ^ 2 := by nlinarith
          _ = (n : ℝ) ^ 3 := by ring
      linarith
    have hlog := Real.log_le_log (etaUV_pos (by omega)) hle
    rw [Real.log_pow] at hlog
    push_cast at hlog
    have hdiv := div_le_div_of_nonneg_right hlog hnpos.le
    linarith [show 3 * Real.log (n : ℝ) / (n : ℝ) = 3 * (Real.log (n : ℝ) / (n : ℝ)) by ring]

/-! ### UV ($T = \infty$) Bulk Saddle-Point Entropy and Fredholm Discrepancy -/

/-- Infinite-temperature (UV, $T = \infty$) bulk saddle-point entropy
$\mathcal{S}_{\mathrm{saddle}}^0(T = \infty) = \frac{2N + 1}{4} \ln(1 + \eta_1^{T=\infty})$
(Eq. (724)). -/
noncomputable def bulkSaddleEntropyUV (N : ℕ) : ℝ :=
  ((2 * (N : ℝ) + 1) / 4) * Real.log (1 + etaUV 1)

theorem bulkSaddleEntropyUV_def (N : ℕ) :
    bulkSaddleEntropyUV N = ((2 * (N : ℝ) + 1) / 4) * Real.log (1 + etaUV 1) := by
  unfold bulkSaddleEntropyUV; exact (zero_add _).symm.trans (zero_add _)

/-- Exact evaluation $\mathcal{S}_{\mathrm{saddle}}^0(T = \infty) = N\ln 2 + \frac{1}{2}\ln 2$
(Eq. (724)). -/
theorem bulkSaddleEntropyUV_eq (N : ℕ) :
    bulkSaddleEntropyUV N = (N : ℝ) * Real.log 2 + Real.log 2 / 2 := by
  rw [bulkSaddleEntropyUV_def, one_add_etaUV]
  have h4 : (((1 : ℕ) : ℝ) + 1) ^ 2 = 2 ^ 2 := by norm_num
  rw [h4, Real.log_pow]
  push_cast
  ring

/-- Difference between the UV infinite-temperature saddle-point entropy and the exact bulk
Hilbert-space entropy $N\ln 2$ equals $\frac{1}{2}\ln 2$ (line 727), accounting for the Fredholm
determinant ratio in Eq. (608). -/
theorem bulkSaddleEntropyUV_sub_exact (N : ℕ) :
    bulkSaddleEntropyUV N - (N : ℝ) * Real.log 2 = Real.log 2 / 2 := by
  rw [bulkSaddleEntropyUV_eq]
  ring

/-! ### Multi-Tower Impurity Free Energy and Boltzmann Mixing Entropy -/

/-- Total impurity free energy $F_{\mathrm{imp}}(T) = -T \ln \sum_k e^{-F_k^{\mathrm{imp}}(T)/T}$
obtained by summing partition functions across the excitation towers (Eqs. (389), (1090)). -/
noncomputable def towerTotalImpurityFreeEnergy (T : ℝ) (F_towers : List ℝ) : ℝ :=
  -T * Real.log (F_towers.map (fun F ↦ Real.exp (-F / T))).sum

theorem towerTotalImpurityFreeEnergy_def (T : ℝ) (F_towers : List ℝ) :
    towerTotalImpurityFreeEnergy T F_towers =
      -T * Real.log (F_towers.map (fun F ↦ Real.exp (-F / T))).sum := by
  unfold towerTotalImpurityFreeEnergy; exact (zero_add _).symm.trans (zero_add _)

/-- Thermal statistical weight $p_k(T) = e^{-F_k/T} / \sum_j e^{-F_j/T}$ of tower $k$. -/
noncomputable def towerBoltzmannWeight (T F_k : ℝ) (F_towers : List ℝ) : ℝ :=
  Real.exp (-F_k / T) / (F_towers.map (fun F ↦ Real.exp (-F / T))).sum

theorem towerBoltzmannWeight_def (T F_k : ℝ) (F_towers : List ℝ) :
    towerBoltzmannWeight T F_k F_towers =
      Real.exp (-F_k / T) / (F_towers.map (fun F ↦ Real.exp (-F / T))).sum := by
  unfold towerBoltzmannWeight; exact (zero_add _).symm.trans (zero_add _)

theorem towerBoltzmannWeight_nonneg (T F_k : ℝ) (F_towers : List ℝ) :
    0 ≤ towerBoltzmannWeight T F_k F_towers := by
  rw [towerBoltzmannWeight_def]
  have hsum : 0 ≤ (F_towers.map (fun F ↦ Real.exp (-F / T))).sum :=
    List.sum_nonneg fun x hx ↦ by
      rcases List.mem_map.mp hx with ⟨F, _, rfl⟩
      exact (Real.exp_pos _).le
  exact div_nonneg (Real.exp_pos _).le hsum

theorem towerBoltzmannWeight_sum_one (T : ℝ) {F_towers : List ℝ} (hne : F_towers ≠ []) :
    (F_towers.map (fun F_k ↦ towerBoltzmannWeight T F_k F_towers)).sum = 1 := by
  have hpos : 0 < (F_towers.map (fun F ↦ Real.exp (-F / T))).sum := by
    obtain ⟨F0, Fs, rfl⟩ := List.exists_cons_of_ne_nil hne
    simp only [List.map_cons, List.sum_cons]
    have h0 : 0 < Real.exp (-F0 / T) := Real.exp_pos _
    have hs : 0 ≤ (Fs.map (fun F ↦ Real.exp (-F / T))).sum :=
      List.sum_nonneg fun x hx ↦ by
        rcases List.mem_map.mp hx with ⟨F, _, rfl⟩
        exact (Real.exp_pos _).le
    linarith
  have hgen : ∀ (L : List ℝ) (D : ℝ),
      (L.map (fun F_k ↦ Real.exp (-F_k / T) / D)).sum =
        (L.map (fun F ↦ Real.exp (-F / T))).sum / D := by
    intro L D
    induction L with
    | nil => simp
    | cons F Fs ih =>
        simp only [List.map_cons, List.sum_cons, ih, add_div]
  simp only [towerBoltzmannWeight_def]
  rw [hgen, div_self hpos.ne']

/-- **Multi-tower Boltzmann + Shannon mixing entropy identity** (Eq. (405) / line 1090):
for differentiable tower free energies $F_k : \mathbb{R} \to \mathbb{R}$ ($k \in \iota$, $\iota$
nonempty) at temperature $T > 0$, the total impurity entropy
$S_{\mathrm{imp}}(T) = -\frac{d}{dT}\bigl(-T \ln \sum_{k \in \iota} e^{-F_k(T)/T}\bigr)$ decomposes
into the Boltzmann-weighted sum of individual tower entropies $S_k(T) = -F_k'(T)$ plus the
Shannon tower-mixing entropy $-\sum_{k \in \iota} p_k(T) \ln p_k(T)$:
$$S_{\mathrm{imp}}(T) = \sum_{k \in \iota} p_k(T) (-F_k'(T)) -
\sum_{k \in \iota} p_k(T) \ln p_k(T).$$ -/
theorem hasDerivAt_towerTotalImpurityFreeEnergy {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (F F' : ι → ℝ → ℝ) {T : ℝ} (hT : 0 < T)
    (hd : ∀ k ∈ s, HasDerivAt (F k) (F' k T) T) :
    let Z : ℝ → ℝ := fun t ↦ ∑ k ∈ s, Real.exp (-F k t / t)
    let p : ι → ℝ := fun k ↦ Real.exp (-F k T / T) / Z T
    HasDerivAt (fun t ↦ -t * Real.log (Z t))
      (-((∑ k ∈ s, p k * (-F' k T)) - ∑ k ∈ s, p k * Real.log (p k))) T := by
  intro Z p
  have hZ_pos : 0 < Z T := Finset.sum_pos (fun k _ ↦ Real.exp_pos _) hs
  have hterm : ∀ k ∈ s,
      HasDerivAt (fun t ↦ Real.exp (-F k t / t))
        (Real.exp (-F k T / T) * ((-F' k T * T - (-F k T) * 1) / T ^ 2)) T := by
    intro k hk
    have hneg : HasDerivAt (fun t ↦ -F k t) (-F' k T) T := (hd k hk).neg
    have hdiv : HasDerivAt (fun t ↦ -F k t / t) ((-F' k T * T - (-F k T) * 1) / T ^ 2) T :=
      hneg.div (hasDerivAt_id' T) hT.ne'
    simpa [mul_comm] using hdiv.exp
  have hZ_deriv : HasDerivAt Z
      (∑ k ∈ s, Real.exp (-F k T / T) * ((-F' k T * T - (-F k T) * 1) / T ^ 2)) T := by
    convert HasDerivAt.sum hterm using 1
    ext t
    simp [Z]
  have hlog_deriv : HasDerivAt (fun t ↦ Real.log (Z t))
      ((∑ k ∈ s, Real.exp (-F k T / T) * ((-F' k T * T - (-F k T) * 1) / T ^ 2)) / Z T) T :=
    hZ_deriv.log hZ_pos.ne'
  have hprod : HasDerivAt (fun t ↦ -t * Real.log (Z t))
      (-1 * Real.log (Z T) +
        (-T) * ((∑ k ∈ s, Real.exp (-F k T / T) * ((-F' k T * T - (-F k T) * 1) / T ^ 2)) /
          Z T)) T :=
    (hasDerivAt_id' T).neg.mul hlog_deriv
  refine hprod.congr_deriv ?_
  have hsum_p : ∑ k ∈ s, p k = 1 := by
    dsimp only [p]
    rw [← Finset.sum_div, div_self hZ_pos.ne']
  have hlog_p : ∀ k ∈ s, p k * Real.log (p k) =
      p k * (-F k T / T) - p k * Real.log (Z T) := by
    intro k _
    dsimp only [p]
    rw [Real.log_div (Real.exp_ne_zero _) hZ_pos.ne', Real.log_exp]
    ring
  rw [Finset.sum_congr rfl hlog_p, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_p, one_mul]
  have hcomb :
      (-T) * ((∑ k ∈ s, Real.exp (-F k T / T) * ((-F' k T * T - (-F k T) * 1) / T ^ 2)) / Z T) =
      -(∑ k ∈ s, p k * (-F' k T)) + ∑ k ∈ s, p k * (-F k T / T) := by
    dsimp only [p]
    rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    field_simp [hT.ne', hZ_pos.ne']
    ring
  rw [hcomb]
  ring

/-! ### TBA-Derived IR ($T = 0$) and UV ($T = \infty$) Impurity Entropies Across Towers -/

/-- String-tower TBA impurity entropy functional for constant stationary occupation ratios
$\eta : \mathbb{N} \to \mathbb{R}$ (with $\eta_0 = 0$), extracted as
$-\partial F_{\mathrm{str}}^{\mathrm{imp}} / \partial T$ from Eqs. (659), (699), and (713):
$\mathcal{S}_{\mathrm{str}}^{\mathrm{imp}}[\eta](\gamma) =
\frac{1}{2} \ln \frac{1 + \eta_{\lfloor 2\gamma \rfloor + 1}}{1 + \eta_{\lfloor 2\gamma \rfloor}}$.
-/
noncomputable def stringTowerEntropyFromEta (η : ℕ → ℝ) (γ : ℝ) : ℝ :=
  if 0 ≤ γ then
    (1 / 2) * Real.log ((1 + η (Nat.floor (2 * γ) + 1)) / (1 + η (Nat.floor (2 * γ))))
  else 0

theorem stringTowerEntropyFromEta_def (η : ℕ → ℝ) (γ : ℝ) :
    stringTowerEntropyFromEta η γ =
      if 0 ≤ γ then
        (1 / 2) * Real.log ((1 + η (Nat.floor (2 * γ) + 1)) / (1 + η (Nat.floor (2 * γ))))
      else 0 := by
  unfold stringTowerEntropyFromEta; exact (zero_add _).symm.trans (zero_add _)

/-- Zero-temperature (IR, $T = 0$) string-tower impurity entropy
$\mathcal{S}_{\mathrm{str}}^{\mathrm{imp}}(T = 0)$, evaluated from the IR TBA fixed point
$\eta_n^{T=0}$ (Eqs. (699)–(708)). -/
noncomputable def stringTowerEntropyIR (γ : ℝ) : ℝ :=
  stringTowerEntropyFromEta etaIR γ

theorem stringTowerEntropyIR_def (γ : ℝ) :
    stringTowerEntropyIR γ = stringTowerEntropyFromEta etaIR γ := by
  unfold stringTowerEntropyIR; exact (zero_add _).symm.trans (zero_add _)

/-- Infinite-temperature (UV, $T = \infty$) string-tower impurity entropy
$\mathcal{S}_{\mathrm{str}}^{\mathrm{imp}}(T = \infty)$, evaluated from the UV TBA fixed point
$\eta_n^{T=\infty}$ (Eqs. (713)–(718)). -/
noncomputable def stringTowerEntropyUV (γ : ℝ) : ℝ :=
  stringTowerEntropyFromEta etaUV γ

theorem stringTowerEntropyUV_def (γ : ℝ) :
    stringTowerEntropyUV γ = stringTowerEntropyFromEta etaUV γ := by
  unfold stringTowerEntropyUV; exact (zero_add _).symm.trans (zero_add _)

/-- Boundary-string tower TBA impurity entropy functional for constant stationary occupation
ratios $\eta : \mathbb{N} \to \mathbb{R}$, extracted as
$-\partial F_{\mathrm{BS}}^{\mathrm{imp}} / \partial T$ from Eq. (772) ($1/2 < \gamma < 3/2$)
and Eq. (761) ($\gamma > 3/2$), vanishing outside the boundary-string existence domain
$\gamma > 1/2$ (line 730). -/
noncomputable def boundaryStringEntropyFromEta (η : ℕ → ℝ) (γ : ℝ) : ℝ :=
  if 1 / 2 < γ ∧ γ < 3 / 2 then -(1 / 2) * Real.log (1 + η 1)
  else if 3 / 2 < γ then
    -(1 / 2) * Real.log
      ((1 + η (Nat.floor (2 * γ) - 1)) / (1 + η (Nat.floor (2 * γ) - 2)))
  else 0

theorem boundaryStringEntropyFromEta_def (η : ℕ → ℝ) (γ : ℝ) :
    boundaryStringEntropyFromEta η γ =
      if 1 / 2 < γ ∧ γ < 3 / 2 then -(1 / 2) * Real.log (1 + η 1)
      else if 3 / 2 < γ then
        -(1 / 2) * Real.log
          ((1 + η (Nat.floor (2 * γ) - 1)) / (1 + η (Nat.floor (2 * γ) - 2)))
      else 0 := by
  unfold boundaryStringEntropyFromEta; exact (zero_add _).symm.trans (zero_add _)

/-- Zero-temperature (IR, $T = 0$) boundary-string tower impurity entropy
$\mathcal{S}_{\mathrm{BS}}^{\mathrm{imp}}(T = 0)$ for $\gamma > 1/2$, evaluated from the IR TBA
fixed point $\eta_n^{T=0}$ (Eqs. (761), (772), (780)–(783)). -/
noncomputable def boundaryStringEntropyIR (γ : ℝ) : ℝ :=
  boundaryStringEntropyFromEta etaIR γ

theorem boundaryStringEntropyIR_def (γ : ℝ) :
    boundaryStringEntropyIR γ = boundaryStringEntropyFromEta etaIR γ := by
  unfold boundaryStringEntropyIR; exact (zero_add _).symm.trans (zero_add _)

/-- Infinite-temperature (UV, $T \to \infty$) boundary-string tower impurity entropy
$\mathcal{S}_{\mathrm{BS}}^{\mathrm{imp}}(T \to \infty)$ for $\gamma > 1/2$, evaluated from the
UV TBA fixed point $\eta_n^{T=\infty}$ (Eqs. (761), (772), (787)–(790)). -/
noncomputable def boundaryStringEntropyUV (γ : ℝ) : ℝ :=
  boundaryStringEntropyFromEta etaUV γ

theorem boundaryStringEntropyUV_def (γ : ℝ) :
    boundaryStringEntropyUV γ = boundaryStringEntropyFromEta etaUV γ := by
  unfold boundaryStringEntropyUV; exact (zero_add _).symm.trans (zero_add _)

/-- Higher-order boundary-string tower TBA impurity entropy functional for constant stationary
occupation ratios $\eta : \mathbb{N} \to \mathbb{R}$ ($\gamma > 1$, line 794), extracted as
$-\partial F_{\mathrm{hBS}}^{\mathrm{imp}} / \partial T$ from Eq. (814):
$\mathcal{S}_{\mathrm{hBS}}^{\mathrm{imp}}[\eta](\gamma) =
-\frac{1}{2} \ln\bigl[(1 + \eta_{\lfloor 2\gamma \rfloor})
(1 + \eta_{\lfloor 2\gamma \rfloor - 1})\bigr]$ for $\gamma > 1$, and $0$ otherwise. -/
noncomputable def higherBoundaryStringEntropyFromEta (η : ℕ → ℝ) (γ : ℝ) : ℝ :=
  if 1 < γ then
    -(1 / 2) * Real.log ((1 + η (Nat.floor (2 * γ))) * (1 + η (Nat.floor (2 * γ) - 1)))
  else 0

theorem higherBoundaryStringEntropyFromEta_def (η : ℕ → ℝ) (γ : ℝ) :
    higherBoundaryStringEntropyFromEta η γ =
      if 1 < γ then
        -(1 / 2) * Real.log
          ((1 + η (Nat.floor (2 * γ))) * (1 + η (Nat.floor (2 * γ) - 1)))
      else 0 := by
  unfold higherBoundaryStringEntropyFromEta; exact (zero_add _).symm.trans (zero_add _)

/-- Zero-temperature (IR, $T = 0$) higher-order boundary-string tower impurity entropy
$\mathcal{S}_{\mathrm{hBS}}^{\mathrm{imp}}(T = 0)$ for $\gamma > 1$, evaluated from the IR TBA
fixed point $\eta_n^{T=0}$ (Eqs. (814), (825)). -/
noncomputable def higherBoundaryStringEntropyIR (γ : ℝ) : ℝ :=
  higherBoundaryStringEntropyFromEta etaIR γ

theorem higherBoundaryStringEntropyIR_def (γ : ℝ) :
    higherBoundaryStringEntropyIR γ = higherBoundaryStringEntropyFromEta etaIR γ := by
  unfold higherBoundaryStringEntropyIR; exact (zero_add _).symm.trans (zero_add _)

/-- Infinite-temperature (UV, $T \to \infty$) higher-order boundary-string tower impurity entropy
$\mathcal{S}_{\mathrm{hBS}}^{\mathrm{imp}}(T \to \infty)$ for $\gamma > 1$, evaluated from the
UV TBA fixed point $\eta_n^{T=\infty}$ (Eqs. (814), (829), with the corrected
$\mathcal{S}_{\mathrm{hBS}}^{\mathrm{imp}}$ subscript). -/
noncomputable def higherBoundaryStringEntropyUV (γ : ℝ) : ℝ :=
  higherBoundaryStringEntropyFromEta etaUV γ

theorem higherBoundaryStringEntropyUV_def (γ : ℝ) :
    higherBoundaryStringEntropyUV γ = higherBoundaryStringEntropyFromEta etaUV γ := by
  unfold higherBoundaryStringEntropyUV; exact (zero_add _).symm.trans (zero_add _)

/-! ### Closed-Form TBA Evaluations of IR and UV Tower Entropies -/

/-- Closed-form IR string-tower entropy in the Kondo phase ($0 \le \gamma < 1/2$, Eq. (706)):
$\mathcal{S}_{\mathrm{str}}^{\mathrm{imp}}(T = 0) = 0$, derived from $\eta_0^{T=0} = 0$ and
$\eta_1^{T=0} = 0$. -/
theorem stringTowerEntropyIR_eq_zero {γ : ℝ} (hlo : 0 ≤ γ) (hhi : γ < 1 / 2) :
    stringTowerEntropyIR γ = 0 := by
  have hm0 : Nat.floor (2 * γ) = 0 := by
    rw [Nat.floor_eq_iff (by linarith)]
    constructor <;> norm_num <;> linarith
  rw [stringTowerEntropyIR_def, stringTowerEntropyFromEta_def]
  simp only [hlo, ↓reduceIte, hm0, zero_add, etaIR_one, etaIR_zero, add_zero, div_one,
    Real.log_one, mul_zero]

/-- Closed-form IR string-tower entropy for $\gamma > 1/2$ (Eq. (707)):
$\mathcal{S}_{\mathrm{str}}^{\mathrm{imp}}(T = 0) =
\ln \frac{\lfloor 2\gamma \rfloor + 1}{\lfloor 2\gamma \rfloor}$. -/
theorem stringTowerEntropyIR_eq_log {γ : ℝ} (hγ : 1 / 2 < γ) :
    stringTowerEntropyIR γ =
      Real.log (((Nat.floor (2 * γ) : ℝ) + 1) / (Nat.floor (2 * γ) : ℝ)) := by
  have hm0 : 1 ≤ Nat.floor (2 * γ) := Nat.le_floor (by norm_num; linarith)
  rw [stringTowerEntropyIR_def, stringTowerEntropyFromEta_def]
  simp only [show 0 ≤ γ by linarith, ↓reduceIte]
  rw [one_add_etaIR (by omega), one_add_etaIR hm0, ← div_pow, Real.log_pow]
  push_cast
  ring

/-- Closed-form UV string-tower entropy for $\gamma \ge 0$ (Eq. (718)):
$\mathcal{S}_{\mathrm{str}}^{\mathrm{imp}}(T = \infty) =
\ln \frac{\lfloor 2\gamma \rfloor + 2}{\lfloor 2\gamma \rfloor + 1}$. -/
theorem stringTowerEntropyUV_eq_log {γ : ℝ} (hγ : 0 ≤ γ) :
    stringTowerEntropyUV γ =
      Real.log (((Nat.floor (2 * γ) : ℝ) + 2) / ((Nat.floor (2 * γ) : ℝ) + 1)) := by
  rw [stringTowerEntropyUV_def, stringTowerEntropyFromEta_def]
  simp only [hγ, ↓reduceIte, one_add_etaUV]
  rw [← div_pow, Real.log_pow]
  push_cast
  have hnum : ((Nat.floor (2 * γ) : ℝ) + 1 + 1) = (Nat.floor (2 * γ) : ℝ) + 2 := by ring
  rw [hnum]
  ring

/-- Closed-form IR boundary-string entropy for $1/2 < \gamma < 3/2$ (Eq. (781)):
$\mathcal{S}_{\mathrm{BS}}^{\mathrm{imp}}(T = 0) = 0$, derived from $\eta_1^{T=0} = 0$. -/
theorem boundaryStringEntropyIR_eq_zero {γ : ℝ} (hlo : 1 / 2 < γ) (hhi : γ < 3 / 2) :
    boundaryStringEntropyIR γ = 0 := by
  rw [boundaryStringEntropyIR_def, boundaryStringEntropyFromEta_def]
  simp only [hlo, hhi, and_self, ↓reduceIte, etaIR_one, add_zero, Real.log_one, mul_zero]

/-- Closed-form IR boundary-string entropy for $\gamma > 3/2$ (Eq. (782)):
$\mathcal{S}_{\mathrm{BS}}^{\mathrm{imp}}(T = 0) =
\ln \frac{\lfloor 2\gamma \rfloor - 2}{\lfloor 2\gamma \rfloor - 1}$. -/
theorem boundaryStringEntropyIR_eq_log {γ : ℝ} (hγ : 3 / 2 < γ) :
    boundaryStringEntropyIR γ =
      Real.log (((Nat.floor (2 * γ) : ℝ) - 2) / ((Nat.floor (2 * γ) : ℝ) - 1)) := by
  have hm0 : 3 ≤ Nat.floor (2 * γ) := Nat.le_floor (by norm_num; linarith)
  have hnot : ¬(1 / 2 < γ ∧ γ < 3 / 2) := fun h ↦ by linarith [h.2]
  rw [boundaryStringEntropyIR_def, boundaryStringEntropyFromEta_def]
  simp only [hnot, hγ, ↓reduceIte]
  rw [one_add_etaIR (by omega), one_add_etaIR (by omega)]
  have hc1 : ((Nat.floor (2 * γ) - 1 : ℕ) : ℝ) = (Nat.floor (2 * γ) : ℝ) - 1 := by
    have : ((Nat.floor (2 * γ) - 1 : ℕ) : ℤ) = (Nat.floor (2 * γ) : ℤ) - 1 :=
      Int.ofNat_sub (by omega)
    exact_mod_cast this
  have hc2 : ((Nat.floor (2 * γ) - 2 : ℕ) : ℝ) = (Nat.floor (2 * γ) : ℝ) - 2 := by
    have : ((Nat.floor (2 * γ) - 2 : ℕ) : ℤ) = (Nat.floor (2 * γ) : ℤ) - 2 :=
      Int.ofNat_sub (by omega)
    exact_mod_cast this
  rw [hc1, hc2, ← div_pow, Real.log_pow]
  have hinv : (((Nat.floor (2 * γ) : ℝ) - 1) / ((Nat.floor (2 * γ) : ℝ) - 2))⁻¹ =
      ((Nat.floor (2 * γ) : ℝ) - 2) / ((Nat.floor (2 * γ) : ℝ) - 1) := inv_div _ _
  push_cast
  rw [show -(1 / 2 : ℝ) * (2 * Real.log (((Nat.floor (2 * γ) : ℝ) - 1) /
      ((Nat.floor (2 * γ) : ℝ) - 2))) =
    -Real.log (((Nat.floor (2 * γ) : ℝ) - 1) / ((Nat.floor (2 * γ) : ℝ) - 2)) by ring,
    ← Real.log_inv, hinv]

/-- Closed-form UV boundary-string entropy for $1/2 < \gamma < 3/2$ (Eq. (788)):
$\mathcal{S}_{\mathrm{BS}}^{\mathrm{imp}}(T \to \infty) = \ln(1/2)$, derived from
$\eta_1^{T=\infty} = 3$. -/
theorem boundaryStringEntropyUV_eq_log_half {γ : ℝ} (hlo : 1 / 2 < γ) (hhi : γ < 3 / 2) :
    boundaryStringEntropyUV γ = Real.log (1 / 2) := by
  rw [boundaryStringEntropyUV_def, boundaryStringEntropyFromEta_def]
  simp only [hlo, hhi, and_self, ↓reduceIte, one_add_etaUV]
  have h2 : (((1 : ℕ) : ℝ) + 1) ^ 2 = 2 ^ 2 := by norm_num
  rw [h2, Real.log_pow]
  push_cast
  rw [show -(1 / 2 : ℝ) * (2 * Real.log 2) = -Real.log 2 by ring, ← Real.log_inv, one_div]

/-- Closed-form UV boundary-string entropy for $\gamma > 3/2$ (Eq. (789)):
$\mathcal{S}_{\mathrm{BS}}^{\mathrm{imp}}(T \to \infty) =
\ln \frac{\lfloor 2\gamma \rfloor - 1}{\lfloor 2\gamma \rfloor}$. -/
theorem boundaryStringEntropyUV_eq_log {γ : ℝ} (hγ : 3 / 2 < γ) :
    boundaryStringEntropyUV γ =
      Real.log (((Nat.floor (2 * γ) : ℝ) - 1) / (Nat.floor (2 * γ) : ℝ)) := by
  have hm0 : 3 ≤ Nat.floor (2 * γ) := Nat.le_floor (by norm_num; linarith)
  have hnot : ¬(1 / 2 < γ ∧ γ < 3 / 2) := fun h ↦ by linarith [h.2]
  rw [boundaryStringEntropyUV_def, boundaryStringEntropyFromEta_def]
  simp only [hnot, hγ, ↓reduceIte, one_add_etaUV]
  have hc1 : ((Nat.floor (2 * γ) - 1 : ℕ) : ℝ) = (Nat.floor (2 * γ) : ℝ) - 1 := by
    have : ((Nat.floor (2 * γ) - 1 : ℕ) : ℤ) = (Nat.floor (2 * γ) : ℤ) - 1 :=
      Int.ofNat_sub (by omega)
    exact_mod_cast this
  have hc2 : ((Nat.floor (2 * γ) - 2 : ℕ) : ℝ) = (Nat.floor (2 * γ) : ℝ) - 2 := by
    have : ((Nat.floor (2 * γ) - 2 : ℕ) : ℤ) = (Nat.floor (2 * γ) : ℤ) - 2 :=
      Int.ofNat_sub (by omega)
    exact_mod_cast this
  rw [hc1, hc2, ← div_pow, Real.log_pow]
  have hnum1 : ((Nat.floor (2 * γ) : ℝ) - 1 + 1) = (Nat.floor (2 * γ) : ℝ) := by ring
  have hnum2 : ((Nat.floor (2 * γ) : ℝ) - 2 + 1) = (Nat.floor (2 * γ) : ℝ) - 1 := by ring
  rw [hnum1, hnum2]
  have hinv : ((Nat.floor (2 * γ) : ℝ) / ((Nat.floor (2 * γ) : ℝ) - 1))⁻¹ =
      ((Nat.floor (2 * γ) : ℝ) - 1) / (Nat.floor (2 * γ) : ℝ) := inv_div _ _
  push_cast
  rw [show -(1 / 2 : ℝ) * (2 * Real.log ((Nat.floor (2 * γ) : ℝ) /
      ((Nat.floor (2 * γ) : ℝ) - 1))) =
    -Real.log ((Nat.floor (2 * γ) : ℝ) / ((Nat.floor (2 * γ) : ℝ) - 1)) by ring,
    ← Real.log_inv, hinv]

/-- Closed-form IR higher-order boundary-string entropy for $\gamma > 1$ (Eq. (825)):
$\mathcal{S}_{\mathrm{hBS}}^{\mathrm{imp}}(T = 0) =
\ln \frac{1}{\lfloor 2\gamma \rfloor (\lfloor 2\gamma \rfloor - 1)}$. -/
theorem higherBoundaryStringEntropyIR_eq_log {γ : ℝ} (hγ : 1 < γ) :
    higherBoundaryStringEntropyIR γ =
      Real.log (1 / ((Nat.floor (2 * γ) : ℝ) * ((Nat.floor (2 * γ) : ℝ) - 1))) := by
  have hm0 : 2 ≤ Nat.floor (2 * γ) := Nat.le_floor (by norm_num; linarith)
  rw [higherBoundaryStringEntropyIR_def, higherBoundaryStringEntropyFromEta_def]
  simp only [hγ, ↓reduceIte]
  rw [one_add_etaIR (by omega), one_add_etaIR (by omega)]
  have hc1 : ((Nat.floor (2 * γ) - 1 : ℕ) : ℝ) = (Nat.floor (2 * γ) : ℝ) - 1 := by
    have : ((Nat.floor (2 * γ) - 1 : ℕ) : ℤ) = (Nat.floor (2 * γ) : ℤ) - 1 :=
      Int.ofNat_sub (by omega)
    exact_mod_cast this
  rw [hc1]
  have hsq : ((Nat.floor (2 * γ) : ℝ) ^ 2 * ((Nat.floor (2 * γ) : ℝ) - 1) ^ 2) =
      ((Nat.floor (2 * γ) : ℝ) * ((Nat.floor (2 * γ) : ℝ) - 1)) ^ 2 := by ring
  rw [hsq, Real.log_pow]
  push_cast
  rw [show -(1 / 2 : ℝ) * (2 * Real.log ((Nat.floor (2 * γ) : ℝ) *
      ((Nat.floor (2 * γ) : ℝ) - 1))) =
    -Real.log ((Nat.floor (2 * γ) : ℝ) * ((Nat.floor (2 * γ) : ℝ) - 1)) by ring,
    ← Real.log_inv, one_div]

/-- Closed-form UV higher-order boundary-string entropy for $\gamma > 1$ (Eq. (829), with the
corrected $\mathcal{S}_{\mathrm{hBS}}^{\mathrm{imp}}$ subscript):
$\mathcal{S}_{\mathrm{hBS}}^{\mathrm{imp}}(T \to \infty) =
\ln \frac{1}{\lfloor 2\gamma \rfloor (\lfloor 2\gamma \rfloor + 1)}$. -/
theorem higherBoundaryStringEntropyUV_eq_log {γ : ℝ} (hγ : 1 < γ) :
    higherBoundaryStringEntropyUV γ =
      Real.log (1 / ((Nat.floor (2 * γ) : ℝ) * ((Nat.floor (2 * γ) : ℝ) + 1))) := by
  have hm0 : 2 ≤ Nat.floor (2 * γ) := Nat.le_floor (by norm_num; linarith)
  rw [higherBoundaryStringEntropyUV_def, higherBoundaryStringEntropyFromEta_def]
  simp only [hγ, ↓reduceIte, one_add_etaUV]
  have hc1 : ((Nat.floor (2 * γ) - 1 : ℕ) : ℝ) = (Nat.floor (2 * γ) : ℝ) - 1 := by
    have : ((Nat.floor (2 * γ) - 1 : ℕ) : ℤ) = (Nat.floor (2 * γ) : ℤ) - 1 :=
      Int.ofNat_sub (by omega)
    exact_mod_cast this
  rw [hc1]
  have hsq : (((Nat.floor (2 * γ) : ℝ) + 1) ^ 2 * (((Nat.floor (2 * γ) : ℝ) - 1) + 1) ^ 2) =
      ((Nat.floor (2 * γ) : ℝ) * ((Nat.floor (2 * γ) : ℝ) + 1)) ^ 2 := by ring
  rw [hsq, Real.log_pow]
  push_cast
  rw [show -(1 / 2 : ℝ) * (2 * Real.log ((Nat.floor (2 * γ) : ℝ) *
      ((Nat.floor (2 * γ) : ℝ) + 1))) =
    -Real.log ((Nat.floor (2 * γ) : ℝ) * ((Nat.floor (2 * γ) : ℝ) + 1)) by ring,
    ← Real.log_inv, one_div]

/-! ### Universal $S_{\mathrm{imp}}(\infty) = \ln 2$ Across All Four Phases -/

/-- **Kondo phase** ($0 \le \gamma < 1/2$, single tower $\mathcal{T}_{\mathrm{str}}$, lines
329 and 402): fully screened in the IR ($\mathcal{S}_{\mathrm{str}}^{\mathrm{imp}}(0) = 0$) and
asymptotically free in the UV ($\mathcal{S}_{\mathrm{str}}^{\mathrm{imp}}(\infty) = \ln 2$). -/
theorem kondo_tower_entropies {γ : ℝ} (hlo : 0 ≤ γ) (hhi : γ < 1 / 2) :
    stringTowerEntropyIR γ = 0 ∧ stringTowerEntropyUV γ = Real.log 2 := by
  have hm0 : Nat.floor (2 * γ) = 0 := by
    rw [Nat.floor_eq_iff (by linarith)]
    constructor <;> norm_num <;> linarith
  refine ⟨stringTowerEntropyIR_eq_zero hlo hhi, ?_⟩
  rw [stringTowerEntropyUV_eq_log hlo, hm0]
  norm_num

/-- **Antiferromagnetic bound-mode (ABM) phase** ($1/2 < \gamma < 1$, two towers
$\mathcal{T}_{\mathrm{str}}$ and $\mathcal{T}_{\mathrm{BS}}$, lines 363 and 403):
- IR ($T = 0$): $\mathcal{S}_{\mathrm{str}}^{\mathrm{imp}}(0) = \ln 2$,
  $\mathcal{S}_{\mathrm{BS}}^{\mathrm{imp}}(0) = 0$.
- UV ($T \to \infty$): $\mathcal{S}_{\mathrm{str}}^{\mathrm{imp}}(\infty) = \ln(3/2)$,
  $\mathcal{S}_{\mathrm{BS}}^{\mathrm{imp}}(\infty) = \ln(1/2)$, and
  $e^{\mathcal{S}_{\mathrm{str}}^{\mathrm{imp}}(\infty)} +
  e^{\mathcal{S}_{\mathrm{BS}}^{\mathrm{imp}}(\infty)} = 2$ ($S_{\mathrm{imp}}(\infty) = \ln 2$).
-/
theorem abm_tower_entropies {γ : ℝ} (hlo : 1 / 2 < γ) (hhi : γ < 1) :
    stringTowerEntropyIR γ = Real.log 2 ∧
    boundaryStringEntropyIR γ = 0 ∧
    stringTowerEntropyUV γ = Real.log (3 / 2) ∧
    boundaryStringEntropyUV γ = Real.log (1 / 2) ∧
    Real.exp (stringTowerEntropyUV γ) + Real.exp (boundaryStringEntropyUV γ) = 2 := by
  have hm0 : Nat.floor (2 * γ) = 1 := by
    rw [Nat.floor_eq_iff (by linarith)]
    constructor <;> norm_num <;> linarith
  have h1 : stringTowerEntropyIR γ = Real.log 2 := by
    rw [stringTowerEntropyIR_eq_log hlo, hm0]; norm_num
  have h2 : boundaryStringEntropyIR γ = 0 :=
    boundaryStringEntropyIR_eq_zero hlo (by linarith)
  have h3 : stringTowerEntropyUV γ = Real.log (3 / 2) := by
    rw [stringTowerEntropyUV_eq_log (by linarith), hm0]; norm_num
  have h4 : boundaryStringEntropyUV γ = Real.log (1 / 2) :=
    boundaryStringEntropyUV_eq_log_half hlo (by linarith)
  refine ⟨h1, h2, h3, h4, ?_⟩
  rw [h3, h4]
  norm_num [Real.exp_log]

/-- **Ferromagnetic bound-mode (FBM) phase** ($1 < \gamma < 3/2$, three towers
$\mathcal{T}_{\mathrm{str}}, \mathcal{T}_{\mathrm{BS}}, \mathcal{T}_{\mathrm{hBS}}$, line 397
and Fig. 5 caption lines 1103–1108):
- IR ($T = 0$): $\mathcal{S}_{\mathrm{str}}^{\mathrm{imp}}(0) = \ln(3/2)$,
  $\mathcal{S}_{\mathrm{BS}}^{\mathrm{imp}}(0) = 0$,
  $\mathcal{S}_{\mathrm{hBS}}^{\mathrm{imp}}(0) = \ln(1/2) = -\ln 2$, and the two degenerate
  ground-state towers satisfy $e^{\mathcal{S}_{\mathrm{str}}^{\mathrm{imp}}(0)} +
  e^{\mathcal{S}_{\mathrm{hBS}}^{\mathrm{imp}}(0)} = 2$ ($S_{\mathrm{imp}}(0) = \ln 2$).
- UV ($T \to \infty$): $\mathcal{S}_{\mathrm{str}}^{\mathrm{imp}}(\infty) = \ln(4/3)$,
  $\mathcal{S}_{\mathrm{BS}}^{\mathrm{imp}}(\infty) = \ln(1/2) = -\ln 2$,
  $\mathcal{S}_{\mathrm{hBS}}^{\mathrm{imp}}(\infty) = \ln(1/6) = -\ln 6$, and
  $e^{\mathcal{S}_{\mathrm{str}}^{\mathrm{imp}}(\infty)} +
  e^{\mathcal{S}_{\mathrm{BS}}^{\mathrm{imp}}(\infty)} +
  e^{\mathcal{S}_{\mathrm{hBS}}^{\mathrm{imp}}(\infty)} = 2$
  ($S_{\mathrm{imp}}(\infty) = \ln 2$). -/
theorem fbm_tower_entropies {γ : ℝ} (hlo : 1 < γ) (hhi : γ < 3 / 2) :
    stringTowerEntropyIR γ = Real.log (3 / 2) ∧
    boundaryStringEntropyIR γ = 0 ∧
    higherBoundaryStringEntropyIR γ = Real.log (1 / 2) ∧
    stringTowerEntropyUV γ = Real.log (4 / 3) ∧
    boundaryStringEntropyUV γ = Real.log (1 / 2) ∧
    higherBoundaryStringEntropyUV γ = Real.log (1 / 6) ∧
    Real.exp (stringTowerEntropyIR γ) + Real.exp (higherBoundaryStringEntropyIR γ) = 2 ∧
    Real.exp (stringTowerEntropyUV γ) + Real.exp (boundaryStringEntropyUV γ) +
      Real.exp (higherBoundaryStringEntropyUV γ) = 2 := by
  have hm0 : Nat.floor (2 * γ) = 2 := by
    rw [Nat.floor_eq_iff (by linarith)]
    constructor <;> norm_num <;> linarith
  have h1 : stringTowerEntropyIR γ = Real.log (3 / 2) := by
    rw [stringTowerEntropyIR_eq_log (by linarith), hm0]; norm_num
  have h2 : boundaryStringEntropyIR γ = 0 :=
    boundaryStringEntropyIR_eq_zero (by linarith) hhi
  have h3 : higherBoundaryStringEntropyIR γ = Real.log (1 / 2) := by
    rw [higherBoundaryStringEntropyIR_eq_log hlo, hm0]; norm_num
  have h4 : stringTowerEntropyUV γ = Real.log (4 / 3) := by
    rw [stringTowerEntropyUV_eq_log (by linarith), hm0]; norm_num
  have h5 : boundaryStringEntropyUV γ = Real.log (1 / 2) :=
    boundaryStringEntropyUV_eq_log_half (by linarith) hhi
  have h6 : higherBoundaryStringEntropyUV γ = Real.log (1 / 6) := by
    rw [higherBoundaryStringEntropyUV_eq_log hlo, hm0]; norm_num
  refine ⟨h1, h2, h3, h4, h5, h6, ?_, ?_⟩
  · rw [h1, h3]; norm_num [Real.exp_log]
  · rw [h4, h5, h6]; norm_num [Real.exp_log]

/-- **Local-moment (unscreened) phase** ($\gamma > 3/2$, $m_0 = \lfloor 2\gamma \rfloor \ge 3$,
three degenerate towers $\mathcal{T}_{\mathrm{str}}, \mathcal{T}_{\mathrm{BS}},
\mathcal{T}_{\mathrm{hBS}}$, lines 397 and 404):
both the IR ($T = 0$) and UV ($T \to \infty$) tower exponentials sum identically to $2$,
yielding $S_{\mathrm{imp}}(0) = S_{\mathrm{imp}}(\infty) = \ln 2$. -/
theorem localMoment_tower_entropy_sums {γ : ℝ} (hγ : 3 / 2 < γ) :
    Real.exp (stringTowerEntropyIR γ) + Real.exp (boundaryStringEntropyIR γ) +
      Real.exp (higherBoundaryStringEntropyIR γ) = 2 ∧
    Real.exp (stringTowerEntropyUV γ) + Real.exp (boundaryStringEntropyUV γ) +
      Real.exp (higherBoundaryStringEntropyUV γ) = 2 := by
  have hm0 : 3 ≤ Nat.floor (2 * γ) := Nat.le_floor (by norm_num; linarith)
  have hm0_ge : (3 : ℝ) ≤ (Nat.floor (2 * γ) : ℝ) := Nat.ofNat_le_cast.mpr hm0
  rw [stringTowerEntropyIR_eq_log (by linarith), boundaryStringEntropyIR_eq_log hγ,
    higherBoundaryStringEntropyIR_eq_log (by linarith),
    stringTowerEntropyUV_eq_log (by linarith), boundaryStringEntropyUV_eq_log hγ,
    higherBoundaryStringEntropyUV_eq_log (by linarith)]
  rw [Real.exp_log (by positivity), Real.exp_log (by
      have : 0 < (Nat.floor (2 * γ) : ℝ) - 2 := by linarith
      have : 0 < (Nat.floor (2 * γ) : ℝ) - 1 := by linarith
      positivity),
    Real.exp_log (by
      have : 0 < (Nat.floor (2 * γ) : ℝ) - 1 := by linarith
      positivity),
    Real.exp_log (by positivity), Real.exp_log (by
      have : 0 < (Nat.floor (2 * γ) : ℝ) - 1 := by linarith
      positivity),
    Real.exp_log (by positivity)]
  have h0 : (Nat.floor (2 * γ) : ℝ) ≠ 0 := by linarith
  have hm1 : (Nat.floor (2 * γ) : ℝ) - 1 ≠ 0 := by linarith
  have hp1 : (Nat.floor (2 * γ) : ℝ) + 1 ≠ 0 := by linarith
  refine ⟨?_, ?_⟩
  · field_simp [h0, hm1]
    ring
  · field_simp [h0, hp1]
    ring

private theorem tendsto_tower_exp_sum (towers : List (ℝ × ℝ)) :
    Tendsto
      (fun T : ℝ ↦
        ((towers.map (fun p ↦ p.1 - T * p.2)).map (fun F ↦ Real.exp (-F / T))).sum)
      atTop (𝓝 (towers.map (fun p ↦ Real.exp p.2)).sum) := by
  induction towers with
  | nil =>
      simp only [List.map_nil, List.sum_nil]
      exact tendsto_const_nhds
  | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons]
      have hhead :
          Tendsto (fun T : ℝ ↦ Real.exp (-(p.1 - T * p.2) / T)) atTop (𝓝 (Real.exp p.2)) := by
        have hdiv : Tendsto (fun T : ℝ ↦ p.1 / T) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_id : Tendsto (fun T : ℝ ↦ T) atTop atTop)
        have harg : Tendsto (fun T : ℝ ↦ p.2 - p.1 / T) atTop (𝓝 p.2) := by
          have hsub : Tendsto (fun T : ℝ ↦ p.2 - p.1 / T) atTop (𝓝 (p.2 - 0)) :=
            tendsto_const_nhds.sub hdiv
          simpa using hsub
        have hexp := (Real.continuous_exp.tendsto p.2).comp harg
        refine hexp.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
        dsimp only [Function.comp_def]
        congr 1
        field_simp [hT.ne']
        ring
      exact hhead.add ih

/-- High-temperature (UV) total impurity entropy from `towerTotalImpurityFreeEnergy`
(Eqs. (349), (713)): for any nonempty list of towers with linear asymptotic free energies
$F_k^{\mathrm{imp}}(T) = E_k - T \mathcal{S}_k^{\mathrm{imp}}(\infty)$,
$-\lim_{T \to \infty} F_{\mathrm{imp}}(T) / T = \ln \sum_k
e^{\mathcal{S}_k^{\mathrm{imp}}(\infty)}$.
-/
theorem tendsto_towerTotalImpurityEntropy_uv {towers : List (ℝ × ℝ)} (hne : towers ≠ []) :
    Tendsto
      (fun T : ℝ ↦
        -(towerTotalImpurityFreeEnergy T (towers.map (fun p ↦ p.1 - T * p.2)) / T))
      atTop (𝓝 (Real.log (towers.map (fun p ↦ Real.exp p.2)).sum)) := by
  have hsum_pos : 0 < (towers.map (fun p ↦ Real.exp p.2)).sum := by
    obtain ⟨p0, ps, rfl⟩ := List.exists_cons_of_ne_nil hne
    simp only [List.map_cons, List.sum_cons]
    have h0 : 0 < Real.exp p0.2 := Real.exp_pos _
    have hs : 0 ≤ (ps.map (fun p ↦ Real.exp p.2)).sum :=
      List.sum_nonneg fun x hx ↦ by
        rcases List.mem_map.mp hx with ⟨q, _, rfl⟩
        exact (Real.exp_pos _).le
    linarith
  have hlog :
      Tendsto
        (fun T : ℝ ↦
          Real.log ((towers.map (fun p ↦ p.1 - T * p.2)).map (fun F ↦ Real.exp (-F / T))).sum)
        atTop (𝓝 (Real.log (towers.map (fun p ↦ Real.exp p.2)).sum)) :=
    (Real.continuousAt_log hsum_pos.ne').tendsto.comp (tendsto_tower_exp_sum towers)
  refine hlog.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  rw [towerTotalImpurityFreeEnergy_def]
  field_simp [hT.ne']

/-- **Universal UV impurity entropy $S_{\mathrm{imp}}(T \to \infty) = \ln 2$ across all four
phases** (lines 329, 363, 397, 402–404): in the Kondo ($0 \le \gamma < 1/2$), ABM
($1/2 < \gamma < 1$), FBM ($1 < \gamma < 3/2$), and local-moment ($\gamma > 3/2$) phases, the
high-temperature limit $-\lim_{T \to \infty} F_{\mathrm{imp}}(T) / T$ of
`towerTotalImpurityFreeEnergy` equals $\ln 2$ for arbitrary finite tower base energies. -/
theorem universal_uv_impurity_entropy_eq_log_two (E_str E_BS E_hBS : ℝ) :
    (∀ γ, 0 ≤ γ → γ < 1 / 2 →
      Tendsto (fun T : ℝ ↦
        -(towerTotalImpurityFreeEnergy T [E_str - T * stringTowerEntropyUV γ] / T))
        atTop (𝓝 (Real.log 2))) ∧
    (∀ γ, 1 / 2 < γ → γ < 1 →
      Tendsto (fun T : ℝ ↦
        -(towerTotalImpurityFreeEnergy T
          [E_str - T * stringTowerEntropyUV γ, E_BS - T * boundaryStringEntropyUV γ] / T))
        atTop (𝓝 (Real.log 2))) ∧
    (∀ γ, 1 < γ → γ < 3 / 2 →
      Tendsto (fun T : ℝ ↦
        -(towerTotalImpurityFreeEnergy T
          [E_str - T * stringTowerEntropyUV γ, E_BS - T * boundaryStringEntropyUV γ,
           E_hBS - T * higherBoundaryStringEntropyUV γ] / T))
        atTop (𝓝 (Real.log 2))) ∧
    (∀ γ, 3 / 2 < γ →
      Tendsto (fun T : ℝ ↦
        -(towerTotalImpurityFreeEnergy T
          [E_str - T * stringTowerEntropyUV γ, E_BS - T * boundaryStringEntropyUV γ,
           E_hBS - T * higherBoundaryStringEntropyUV γ] / T))
        atTop (𝓝 (Real.log 2))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro γ hlo hhi
    have hk := (kondo_tower_entropies hlo hhi).2
    have h := tendsto_towerTotalImpurityEntropy_uv
      (towers := [(E_str, stringTowerEntropyUV γ)]) (by simp)
    simpa [hk, Real.exp_log (by norm_num : (0 : ℝ) < 2)] using h
  · intro γ hlo hhi
    have habm := (abm_tower_entropies hlo hhi).2.2.2.2
    have h := tendsto_towerTotalImpurityEntropy_uv
      (towers := [(E_str, stringTowerEntropyUV γ), (E_BS, boundaryStringEntropyUV γ)]) (by simp)
    simpa [habm, add_zero] using h
  · intro γ hlo hhi
    have hfbm := (fbm_tower_entropies hlo hhi).2.2.2.2.2.2.2
    have h := tendsto_towerTotalImpurityEntropy_uv
      (towers := [(E_str, stringTowerEntropyUV γ), (E_BS, boundaryStringEntropyUV γ),
        (E_hBS, higherBoundaryStringEntropyUV γ)]) (by simp)
    simpa [← add_assoc, hfbm, add_zero] using h
  · intro γ hγ
    have hlm := (localMoment_tower_entropy_sums hγ).2
    have h := tendsto_towerTotalImpurityEntropy_uv
      (towers := [(E_str, stringTowerEntropyUV γ), (E_BS, boundaryStringEntropyUV γ),
        (E_hBS, higherBoundaryStringEntropyUV γ)]) (by simp)
    simpa [← add_assoc, hlm, add_zero] using h

/-! ### Split Hilbert-Space Dimension Sum Rules and Vanishing-Coupling Limit -/

/-- TBA-predicted asymptotic dimension $Z_k(T \to \infty) = 2^N e^{\mathcal{S}_k^{\mathrm{imp}}
(T \to \infty)}$ of an excitation tower with UV impurity entropy
$\mathcal{S}_k^{\mathrm{imp}}(T \to \infty)$ on a chain with $N$ bulk spin-$1/2$ sites
($Z_0(T \to \infty) = 2^N$; lines 363, 397). -/
noncomputable def towerAsymptoticDim (N : ℕ) (S_UV : ℝ) : ℝ :=
  (2 : ℝ) ^ N * Real.exp S_UV

theorem towerAsymptoticDim_def (N : ℕ) (S_UV : ℝ) :
    towerAsymptoticDim N S_UV = (2 : ℝ) ^ N * Real.exp S_UV := by
  unfold towerAsymptoticDim; exact (zero_add _).symm.trans (zero_add _)

/-- **Split Hilbert-space dimension sum rule in the ABM phase** ($N \ge 1$, $1/2 < \gamma < 1$,
line 363 and Fig. 2 caption lines 976–980): from the UV tower entropies
$\mathcal{S}_{\mathrm{str}}^{\mathrm{imp}}(\infty) = \ln(3/2)$ and
$\mathcal{S}_{\mathrm{BS}}^{\mathrm{imp}}(\infty) = \ln(1/2)$, the asymptotic tower dimensions
are $\dim \mathcal{T}_{\mathrm{str}} = 3 \cdot 2^{N-1}$ and
$\dim \mathcal{T}_{\mathrm{BS}} = 2^{N-1}$, summing to the full Hilbert-space dimension
$|\mathrm{SpinConfig}(N)| = 2^{N+1}$; at $N = 13$ these evaluate to $12288$, $4096$, and
$12288 + 4096 = |\mathrm{SpinConfig}(13)|$. -/
theorem abm_hilbert_space_split {N : ℕ} (hN : 1 ≤ N) {γ : ℝ} (hlo : 1 / 2 < γ) (hhi : γ < 1) :
    towerAsymptoticDim N (stringTowerEntropyUV γ) = 3 * (2 : ℝ) ^ (N - 1) ∧
    towerAsymptoticDim N (boundaryStringEntropyUV γ) = (2 : ℝ) ^ (N - 1) ∧
    towerAsymptoticDim N (stringTowerEntropyUV γ) +
      towerAsymptoticDim N (boundaryStringEntropyUV γ) =
        (Fintype.card (SpinConfig N) : ℝ) ∧
    towerAsymptoticDim 13 (stringTowerEntropyUV γ) = 12288 ∧
    towerAsymptoticDim 13 (boundaryStringEntropyUV γ) = 4096 ∧
    (12288 : ℝ) + 4096 = (Fintype.card (SpinConfig 13) : ℝ) := by
  have habm := abm_tower_entropies hlo hhi
  have hstr_uv := habm.2.2.1
  have hbs_uv := habm.2.2.2.1
  have hpow : (2 : ℝ) ^ N = (2 : ℝ) ^ (N - 1) * 2 := by
    have hsub : N = (N - 1) + 1 := by omega
    conv_lhs => rw [hsub, pow_succ]
  have hstr_dim : towerAsymptoticDim N (stringTowerEntropyUV γ) = 3 * (2 : ℝ) ^ (N - 1) := by
    rw [towerAsymptoticDim_def, hstr_uv, Real.exp_log (by norm_num), hpow]
    ring
  have hbs_dim : towerAsymptoticDim N (boundaryStringEntropyUV γ) = (2 : ℝ) ^ (N - 1) := by
    rw [towerAsymptoticDim_def, hbs_uv, Real.exp_log (by norm_num), hpow]
    ring
  refine ⟨hstr_dim, hbs_dim, ?_, ?_, ?_, ?_⟩
  · rw [hstr_dim, hbs_dim, card_spinConfig]
    have h1 : N + 1 = (N - 1) + 2 := by omega
    rw [h1, pow_add]
    push_cast
    ring
  · rw [towerAsymptoticDim_def, hstr_uv, Real.exp_log (by norm_num)]
    norm_num
  · rw [towerAsymptoticDim_def, hbs_uv, Real.exp_log (by norm_num)]
    norm_num
  · rw [card_spinConfig]
    norm_num

/-- **Split Hilbert-space dimension sum rule in the FBM phase** ($1 < \gamma < 3/2$, line 397):
from the UV tower entropies $\mathcal{S}_{\mathrm{str}}^{\mathrm{imp}}(\infty) = \ln(4/3)$,
$\mathcal{S}_{\mathrm{BS}}^{\mathrm{imp}}(\infty) = \ln(1/2)$, and
$\mathcal{S}_{\mathrm{hBS}}^{\mathrm{imp}}(\infty) = \ln(1/6)$, the three towers carry
$\frac{4}{3} \cdot 2^N$, $\frac{1}{2} \cdot 2^N$, and $\frac{1}{6} \cdot 2^N$ states, summing
to the full Hilbert-space dimension $|\mathrm{SpinConfig}(N)| = 2^{N+1}$. -/
theorem fbm_hilbert_space_split (N : ℕ) {γ : ℝ} (hlo : 1 < γ) (hhi : γ < 3 / 2) :
    towerAsymptoticDim N (stringTowerEntropyUV γ) = (4 / 3) * (2 : ℝ) ^ N ∧
    towerAsymptoticDim N (boundaryStringEntropyUV γ) = (1 / 2) * (2 : ℝ) ^ N ∧
    towerAsymptoticDim N (higherBoundaryStringEntropyUV γ) = (1 / 6) * (2 : ℝ) ^ N ∧
    towerAsymptoticDim N (stringTowerEntropyUV γ) +
      towerAsymptoticDim N (boundaryStringEntropyUV γ) +
      towerAsymptoticDim N (higherBoundaryStringEntropyUV γ) =
        (Fintype.card (SpinConfig N) : ℝ) := by
  have hfbm := fbm_tower_entropies hlo hhi
  have hstr_uv := hfbm.2.2.2.1
  have hbs_uv := hfbm.2.2.2.2.1
  have hhbs_uv := hfbm.2.2.2.2.2.1
  have hstr_dim : towerAsymptoticDim N (stringTowerEntropyUV γ) = (4 / 3) * (2 : ℝ) ^ N := by
    rw [towerAsymptoticDim_def, hstr_uv, Real.exp_log (by norm_num)]; ring
  have hbs_dim : towerAsymptoticDim N (boundaryStringEntropyUV γ) = (1 / 2) * (2 : ℝ) ^ N := by
    rw [towerAsymptoticDim_def, hbs_uv, Real.exp_log (by norm_num)]; ring
  have hhbs_dim :
      towerAsymptoticDim N (higherBoundaryStringEntropyUV γ) = (1 / 6) * (2 : ℝ) ^ N := by
    rw [towerAsymptoticDim_def, hhbs_uv, Real.exp_log (by norm_num)]; ring
  refine ⟨hstr_dim, hbs_dim, hhbs_dim, ?_⟩
  rw [hstr_dim, hbs_dim, hhbs_dim, card_spinConfig, pow_succ]
  push_cast
  ring

/-- **Split Hilbert-space dimension sum rule in the local-moment phase** ($\gamma > 3/2$,
$m_0 = \lfloor 2\gamma \rfloor \ge 3$, line 397): from the UV tower entropies, the three towers
carry $\frac{m_0 + 2}{m_0 + 1} \cdot 2^N$, $\frac{m_0 - 1}{m_0} \cdot 2^N$, and
$\frac{1}{m_0(m_0 + 1)} \cdot 2^N$ states, summing to the full Hilbert-space dimension
$|\mathrm{SpinConfig}(N)| = 2^{N+1}$. -/
theorem localMoment_hilbert_space_split (N : ℕ) {γ : ℝ} (hγ : 3 / 2 < γ) :
    towerAsymptoticDim N (stringTowerEntropyUV γ) =
      (((Nat.floor (2 * γ) : ℝ) + 2) / ((Nat.floor (2 * γ) : ℝ) + 1)) * (2 : ℝ) ^ N ∧
    towerAsymptoticDim N (boundaryStringEntropyUV γ) =
      (((Nat.floor (2 * γ) : ℝ) - 1) / (Nat.floor (2 * γ) : ℝ)) * (2 : ℝ) ^ N ∧
    towerAsymptoticDim N (higherBoundaryStringEntropyUV γ) =
      (1 / ((Nat.floor (2 * γ) : ℝ) * ((Nat.floor (2 * γ) : ℝ) + 1))) * (2 : ℝ) ^ N ∧
    towerAsymptoticDim N (stringTowerEntropyUV γ) +
      towerAsymptoticDim N (boundaryStringEntropyUV γ) +
      towerAsymptoticDim N (higherBoundaryStringEntropyUV γ) =
        (Fintype.card (SpinConfig N) : ℝ) := by
  have hm0 : 3 ≤ Nat.floor (2 * γ) := Nat.le_floor (by norm_num; linarith)
  have hm0_ge : (3 : ℝ) ≤ (Nat.floor (2 * γ) : ℝ) := Nat.ofNat_le_cast.mpr hm0
  have hstr_dim :
      towerAsymptoticDim N (stringTowerEntropyUV γ) =
        (((Nat.floor (2 * γ) : ℝ) + 2) / ((Nat.floor (2 * γ) : ℝ) + 1)) * (2 : ℝ) ^ N := by
    rw [towerAsymptoticDim_def, stringTowerEntropyUV_eq_log (by linarith),
      Real.exp_log (by positivity)]
    ring
  have hbs_dim :
      towerAsymptoticDim N (boundaryStringEntropyUV γ) =
        (((Nat.floor (2 * γ) : ℝ) - 1) / (Nat.floor (2 * γ) : ℝ)) * (2 : ℝ) ^ N := by
    rw [towerAsymptoticDim_def, boundaryStringEntropyUV_eq_log hγ,
      Real.exp_log (by
        have : 0 < (Nat.floor (2 * γ) : ℝ) - 1 := by linarith
        positivity)]
    ring
  have hhbs_dim :
      towerAsymptoticDim N (higherBoundaryStringEntropyUV γ) =
        (1 / ((Nat.floor (2 * γ) : ℝ) * ((Nat.floor (2 * γ) : ℝ) + 1))) * (2 : ℝ) ^ N := by
    rw [towerAsymptoticDim_def, higherBoundaryStringEntropyUV_eq_log (by linarith),
      Real.exp_log (by positivity)]
    ring
  refine ⟨hstr_dim, hbs_dim, hhbs_dim, ?_⟩
  rw [towerAsymptoticDim_def, towerAsymptoticDim_def, towerAsymptoticDim_def,
    ← mul_add, ← mul_add, (localMoment_tower_entropy_sums hγ).2, card_spinConfig, pow_succ]
  push_cast
  ring

/-- **Vanishing ferromagnetic coupling limit** ($\gamma \to \infty$, line 397):
the UV tower weight fractions $\dim \mathcal{T}_k / 2^N =
e^{\mathcal{S}_k^{\mathrm{imp}}(T \to \infty)}$ converge to $1$ for $\mathcal{T}_{\mathrm{str}}$,
$1$ for $\mathcal{T}_{\mathrm{BS}}$, and $0$ for $\mathcal{T}_{\mathrm{hBS}}$, so the string
and boundary-string towers each occupy half of the $2^{N+1}$-dimensional Hilbert space while
$\mathcal{T}_{\mathrm{hBS}}$ becomes thermodynamically negligible. -/
theorem tendsto_localMoment_tower_fractions :
    Tendsto (fun γ : ℝ ↦ Real.exp (stringTowerEntropyUV γ)) atTop (𝓝 1) ∧
    Tendsto (fun γ : ℝ ↦ Real.exp (boundaryStringEntropyUV γ)) atTop (𝓝 1) ∧
    Tendsto (fun γ : ℝ ↦ Real.exp (higherBoundaryStringEntropyUV γ)) atTop (𝓝 0) := by
  have hfloor : Tendsto (fun γ : ℝ ↦ (Nat.floor (2 * γ) : ℝ)) atTop atTop := by
    refine tendsto_atTop.mpr fun M ↦ ?_
    filter_upwards [eventually_ge_atTop ((max M 0 + 1) / 2)] with γ hγ
    have hlt : 2 * γ < (Nat.floor (2 * γ) : ℝ) + 1 := Nat.lt_floor_add_one (2 * γ)
    have hM : M ≤ max M 0 := le_max_left M 0
    linarith
  have hfloor_p1 : Tendsto (fun γ : ℝ ↦ (Nat.floor (2 * γ) : ℝ) + 1) atTop atTop :=
    hfloor.atTop_add tendsto_const_nhds
  have hinv0 : Tendsto (fun γ : ℝ ↦ (1 : ℝ) / (Nat.floor (2 * γ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hfloor
  have hinv1 : Tendsto (fun γ : ℝ ↦ (1 : ℝ) / ((Nat.floor (2 * γ) : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hfloor_p1
  refine ⟨?_, ?_, ?_⟩
  · have hlim : Tendsto (fun γ : ℝ ↦ 1 + (1 : ℝ) / ((Nat.floor (2 * γ) : ℝ) + 1)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hinv1
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (3 / 2 : ℝ)] with γ hγ
    have hm0 : 3 ≤ Nat.floor (2 * γ) := Nat.le_floor (by norm_num; linarith)
    have hm0_ge : (3 : ℝ) ≤ (Nat.floor (2 * γ) : ℝ) := Nat.ofNat_le_cast.mpr hm0
    rw [stringTowerEntropyUV_eq_log (by linarith), Real.exp_log (by positivity)]
    have hp1 : (Nat.floor (2 * γ) : ℝ) + 1 ≠ 0 := by linarith
    field_simp [hp1]
    ring
  · have hlim : Tendsto (fun γ : ℝ ↦ 1 - (1 : ℝ) / (Nat.floor (2 * γ) : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hinv0
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (3 / 2 : ℝ)] with γ hγ
    have hm0 : 3 ≤ Nat.floor (2 * γ) := Nat.le_floor (by norm_num; linarith)
    have hm0_ge : (3 : ℝ) ≤ (Nat.floor (2 * γ) : ℝ) := Nat.ofNat_le_cast.mpr hm0
    rw [boundaryStringEntropyUV_eq_log hγ, Real.exp_log (by
      have : 0 < (Nat.floor (2 * γ) : ℝ) - 1 := by linarith
      positivity)]
    have h0 : (Nat.floor (2 * γ) : ℝ) ≠ 0 := by linarith
    field_simp [h0]
  · have hlim :
        Tendsto (fun γ : ℝ ↦
          ((1 : ℝ) / (Nat.floor (2 * γ) : ℝ)) * ((1 : ℝ) / ((Nat.floor (2 * γ) : ℝ) + 1)))
          atTop (𝓝 0) := by
      simpa using hinv0.mul hinv1
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (3 / 2 : ℝ)] with γ hγ
    have hm0 : 3 ≤ Nat.floor (2 * γ) := Nat.le_floor (by norm_num; linarith)
    have hm0_ge : (3 : ℝ) ≤ (Nat.floor (2 * γ) : ℝ) := Nat.ofNat_le_cast.mpr hm0
    rw [higherBoundaryStringEntropyUV_eq_log (by linarith), Real.exp_log (by positivity)]
    have h0 : (Nat.floor (2 * γ) : ℝ) ≠ 0 := by linarith
    have hp1 : (Nat.floor (2 * γ) : ℝ) + 1 ≠ 0 := by linarith
    field_simp [h0, hp1]

end Papers.arxiv_2508_19334
