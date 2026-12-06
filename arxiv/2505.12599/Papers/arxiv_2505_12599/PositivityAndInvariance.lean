module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bohan Zhou, Shu Liu, Xinzhe Zuo, Wuchen Li,
   "Accelerated Markov Chain Monte Carlo Algorithms on Discrete States", arXiv:2505.12599v3,
   https://arxiv.org/abs/2505.12599. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_12599.FisherSpecializations

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Normalizing-Constant Invariance and Strict Positivity of Accelerated MCMC

This module formalizes under standard Lean axioms Sections 4.1–4.2, Table 2 row 1, and Appendix E
(lines 1544–1573) of `arXiv:2505.12599v3`: scaling and exact normalizing-constant (`Z`) invariance
under Metropolis–Hastings transition rates, the general barrier-kernel positivity theorem
preventing finite-time boundary hitting, Examples 1 & 2 (`log-Fisher` and `con-Fisher`), and an
explicit closed-form `Chi-squared` trajectory crossing below zero.

## Main declarations

* **Section 4.1 normalizing-constant scaling and invariance**:
  `onsagerMatrix_smul_left`, `edgeWeight_mhRateMatrix_smul_pos`,
  `onsagerMatrix_mhRateMatrix_const_smul_pos`, `onsagerMatrix_mhRateMatrix_klGenerator_smul_pos`,
  `onsagerMatrix_mhRateMatrix_klGenerator_of_ne`, `logFisherInfo_mhRateMatrix_smul_pos`,
  `gradLogFisherInfo_mhRateMatrix_smul_pos`, `isAMCMCSol_logFisher_mhRateMatrix_smul_pos`,
  `amcmcJumpGenerator_mhRateMatrix_klGenerator_smul_pos`, `freeEnergy_sub_neg_log_eq_discreteKLDiv`.
* **Section 4.2 barrier-kernel positivity (Theorem 5), Examples 1 & 2, and sign crossing**:
  `IsBarrierPairKernel`, `pairKernelPotential`, `pairKernelPotential_nonneg`,
  `exists_pos_lower_bound_of_isBarrierPairKernel`, `uniform_positivity_of_hamiltonian_le`,
  `amcmc_uniform_positivity`, `pos_at_endpoint_of_uniform_positivity`, `logFisherPairKernel`,
  `pairKernelPotential_logFisherPairKernel`, `isBarrierPairKernel_logFisherPairKernel`,
  `logFisher_uniform_positivity`, `sqLogPairKernel`, `isBarrierPairKernel_sqLogPairKernel`,
  `pairKernelPotential_sqLogPairKernel_one`, `conFisher_uniform_positivity`,
  `exists_chiSq_trajectory_neg`.

## Source correspondence

`main.tex` (`arXiv:2505.12599v3`):
* Section 4.1 (lines 535–545) and Figures 4, 8, 9, 10 captions (lines 1060, 1180, 1270, 1652).
* Section 4.2 (Theorem 5, Examples 1–2, Table 2 row 1, lines 547–572) and Appendix E (proof of
  Theorem 5, lines 1544–1573).

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2505_12599

/-! ### 1. Normalizing-constant scaling and exact `Z`-invariance -/

section NormalizingConstantInvariance
variable {V : Type*} [Fintype V]

/-- Left homogeneity `onsagerMatrix (Z • ω) Θ = Z • onsagerMatrix ω Θ`. -/
theorem onsagerMatrix_smul_left (Z : ℝ) (ω Θ : Matrix V V ℝ) :
    onsagerMatrix (Z • ω) Θ = Z • onsagerMatrix ω Θ := by
  classical
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.smul_apply, smul_eq_mul, onsagerMatrix_diag, Finset.mul_sum, mul_assoc]
  · simp only [Matrix.smul_apply, smul_eq_mul, onsagerMatrix_of_ne _ _ hij]; ring

/-- Under Metropolis–Hastings rates, scaling $\pi \mapsto Z \cdot \pi$ ($Z > 0$) scales the edge
weight matrix linearly by $Z$. -/
theorem edgeWeight_mhRateMatrix_smul_pos {Z : ℝ} (hZ : 0 < Z) (π : V → ℝ) (q : Matrix V V ℝ) :
    edgeWeight (Z • π) (mhRateMatrix (Z • π) q) = Z • edgeWeight π (mhRateMatrix π q) := by
  rw [mhRateMatrix_smul_pos hZ]
  ext i j; simp [edgeWeight_apply, mul_assoc]

/-- Constant-mobility (`Chi-squared` and `con-Fisher`) Onsager response matrices scale linearly by
$Z$ under $\pi \mapsto Z \cdot \pi$ ($Z > 0$). -/
theorem onsagerMatrix_mhRateMatrix_const_smul_pos {Z : ℝ} (hZ : 0 < Z) (π : V → ℝ)
    (q Θ : Matrix V V ℝ) :
    onsagerMatrix (edgeWeight (Z • π) (mhRateMatrix (Z • π) q)) Θ =
      Z • onsagerMatrix (edgeWeight π (mhRateMatrix π q)) Θ := by
  rw [edgeWeight_mhRateMatrix_smul_pos hZ, onsagerMatrix_smul_left]

private lemma edgeWeight_mul_stateMobility_klGenerator_smul_pos {Z : ℝ} (hZ : 0 < Z)
    {π p : V → ℝ} (hπ : ∀ i, 0 < π i) (hp : ∀ i, 0 < p i) (q : Matrix V V ℝ) (i j : V) :
    edgeWeight (Z • π) (mhRateMatrix (Z • π) q) i j *
        stateMobility klGenerator (Z • π) p i j =
      edgeWeight π (mhRateMatrix π q) i j * stateMobility klGenerator π p i j := by
  rw [mhRateMatrix_smul_pos hZ, edgeWeight_apply, edgeWeight_apply, stateMobility_apply,
    stateMobility_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  have hri : 0 < p i / π i := div_pos (hp i) (hπ i)
  have hrj : 0 < p j / π j := div_pos (hp j) (hπ j)
  have hZi : p i / (Z * π i) = Z⁻¹ * (p i / π i) := by ring
  have hZj : p j / (Z * π j) = Z⁻¹ * (p j / π j) := by ring
  rw [hZi, hZj, mobility_klGenerator (mul_pos (inv_pos.mpr hZ) hri) (mul_pos (inv_pos.mpr hZ) hrj),
    mobility_klGenerator hri hrj, Real.logMean_mul_left (inv_pos.mpr hZ) hri hrj]
  have hZne := hZ.ne'; field_simp [hZne]

/-- Exact normalizing-constant invariance of the `KL` / `log-Fisher` Onsager response matrix under
$\pi \mapsto Z \cdot \pi$ ($Z > 0$). -/
theorem onsagerMatrix_mhRateMatrix_klGenerator_smul_pos {Z : ℝ} (hZ : 0 < Z)
    {π p : V → ℝ} (hπ : ∀ i, 0 < π i) (hp : ∀ i, 0 < p i) (q : Matrix V V ℝ) :
    onsagerMatrix (edgeWeight (Z • π) (mhRateMatrix (Z • π) q))
        (stateMobility klGenerator (Z • π) p) =
      onsagerMatrix (edgeWeight π (mhRateMatrix π q)) (stateMobility klGenerator π p) := by
  rw [onsagerMatrix_def, onsagerMatrix_def]
  congr 2; ext i j
  exact edgeWeight_mul_stateMobility_klGenerator_smul_pos hZ hπ hp q i j

/-- Off-diagonal closed form of the `KL` / `log-Fisher` Onsager matrix matching `main.tex` line 544:
$K_{ij}(p) = -Q^{\mathrm{MH}}_{ij}\frac{p_i - p_j(\pi_i/\pi_j)}{\log((\pi_j/\pi_i)(p_i/p_j))}$
whenever $i \ne j$ and $p_i/\pi_i \ne p_j/\pi_j$. -/
theorem onsagerMatrix_mhRateMatrix_klGenerator_of_ne {π p : V → ℝ} (q : Matrix V V ℝ)
    (hπ : ∀ k, 0 < π k) (hp : ∀ k, 0 < p k) {i j : V} (hij : i ≠ j)
    (hratio : p i / π i ≠ p j / π j) :
    onsagerMatrix (edgeWeight π (mhRateMatrix π q)) (stateMobility klGenerator π p) i j =
      -mhRateMatrix π q i j * (p i - p j * (π i / π j)) /
        Real.log ((π j / π i) * (p i / p j)) := by
  rw [onsagerMatrix_of_ne _ _ hij, edgeWeight_apply, stateMobility_apply,
    mobility_klGenerator (div_pos (hp i) (hπ i)) (div_pos (hp j) (hπ j)),
    Real.logMean_of_ne hratio]
  have hlog : Real.log (p i / π i) - Real.log (p j / π j) =
      Real.log ((π j / π i) * (p i / p j)) := by
    rw [← Real.log_div (div_pos (hp i) (hπ i)).ne' (div_pos (hp j) (hπ j)).ne']
    congr 1
    have h1 := (hπ i).ne'; have h2 := (hπ j).ne'; have h3 := (hp j).ne'; field_simp [h1, h2, h3]
  rw [hlog]
  have hπi := (hπ i).ne'
  field_simp [hπi]

/-- Exact normalizing-constant invariance of `logFisherInfo` under $\pi \mapsto Z \cdot \pi$. -/
theorem logFisherInfo_mhRateMatrix_smul_pos {Z : ℝ} (hZ : 0 < Z) {π p : V → ℝ}
    (hπ : ∀ i, 0 < π i) (hp : ∀ i, 0 < p i) (q : Matrix V V ℝ) :
    logFisherInfo (edgeWeight (Z • π) (mhRateMatrix (Z • π) q)) (Z • π) p =
      logFisherInfo (edgeWeight π (mhRateMatrix π q)) π p := by
  rw [logFisherInfo_def, logFisherInfo_def, mhRateMatrix_smul_pos hZ]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [edgeWeight_apply, Pi.smul_apply, smul_eq_mul]
  have hlog : Real.log (p i / (Z * π i)) - Real.log (p j / (Z * π j)) =
      Real.log (p i / π i) - Real.log (p j / π j) := by
    rw [show p i / (Z * π i) = (p i / π i) / Z by ring,
      show p j / (Z * π j) = (p j / π j) / Z by ring,
      Real.log_div (div_pos (hp i) (hπ i)).ne' hZ.ne',
      Real.log_div (div_pos (hp j) (hπ j)).ne' hZ.ne']
    ring
  rw [hlog]; have hZne := hZ.ne'; field_simp [hZne]

/-- Exact normalizing-constant invariance of `gradLogFisherInfo` under $\pi \mapsto Z \cdot \pi$. -/
theorem gradLogFisherInfo_mhRateMatrix_smul_pos [DecidableEq V] {Z : ℝ} (hZ : 0 < Z)
    (π p : V → ℝ) (q : Matrix V V ℝ) :
    gradLogFisherInfo (edgeWeight (Z • π) (mhRateMatrix (Z • π) q)) (Z • π) p =
      gradLogFisherInfo (edgeWeight π (mhRateMatrix π q)) π p := by
  ext i
  rw [gradLogFisherInfo_apply, gradLogFisherInfo_apply, mhRateMatrix_smul_pos hZ,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [edgeWeight_apply, Pi.smul_apply, smul_eq_mul]
  have hZne := hZ.ne'
  have hratio : (Z * π j * p i) / (Z * π i * p j) = (π j * p i) / (π i * p j) := by
    rw [mul_assoc Z, mul_assoc Z, mul_div_mul_left _ _ hZne]
  rw [hratio]; field_simp [hZne]

/-- Exact normalizing-constant invariance of the full `log-Fisher` damped Hamiltonian ODE system
under $\pi \mapsto Z \cdot \pi$ ($Z > 0$). -/
theorem isAMCMCSol_logFisher_mhRateMatrix_smul_pos [DecidableEq V] {Z : ℝ} (hZ : 0 < Z)
    {π : V → ℝ} (hπ : ∀ i, 0 < π i) (q : Matrix V V ℝ) (γ : ℝ → ℝ) {p ψ : ℝ → V → ℝ}
    {s : Set ℝ} (hp : ∀ t ∈ s, ∀ i, 0 < p t i) :
    IsAMCMCSol (edgeWeight (Z • π) (mhRateMatrix (Z • π) q))
        (stateMobility klGenerator (Z • π)) (dLogMeanMobility (Z • π))
        (gradLogFisherInfo (edgeWeight (Z • π) (mhRateMatrix (Z • π) q)) (Z • π)) γ p ψ s ↔
      IsAMCMCSol (edgeWeight π (mhRateMatrix π q))
        (stateMobility klGenerator π) (dLogMeanMobility π)
        (gradLogFisherInfo (edgeWeight π (mhRateMatrix π q)) π) γ p ψ s := by
  rw [isAMCMCSol_iff, isAMCMCSol_iff]
  refine forall₂_congr fun t ht ↦ forall_congr' fun i ↦ ?_
  rw [onsagerMatrix_mhRateMatrix_klGenerator_smul_pos hZ hπ (hp t ht) q,
    gradLogFisherInfo_mhRateMatrix_smul_pos hZ π (p t) q]
  refine and_congr_right' ?_
  have hsum : (∑ j ∈ Finset.univ.erase i,
        edgeWeight (Z • π) (mhRateMatrix (Z • π) q) i j *
          dLogMeanMobility (Z • π) (p t) i j * (ψ t i - ψ t j) ^ 2) =
      ∑ j ∈ Finset.univ.erase i,
        edgeWeight π (mhRateMatrix π q) i j *
          dLogMeanMobility π (p t) i j * (ψ t i - ψ t j) ^ 2 := by
    rw [mhRateMatrix_smul_pos hZ]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [edgeWeight_apply, dLogMeanMobility_apply, Pi.smul_apply, smul_eq_mul]
    have hZne := hZ.ne'
    have hlp : logMeanPartialLeft (p t i / (Z * π i)) (p t j / (Z * π j)) =
        logMeanPartialLeft (p t i / π i) (p t j / π j) := by
      have hdiv : (p t i / (Z * π i)) / (p t j / (Z * π j)) =
          (p t i / π i) / (p t j / π j) := by field_simp [hZne]
      have heq_iff : (p t i / (Z * π i) = p t j / (Z * π j)) ↔
          p t i / π i = p t j / π j := by
        rw [show p t i / (Z * π i) = Z⁻¹ * (p t i / π i) by ring,
          show p t j / (Z * π j) = Z⁻¹ * (p t j / π j) by ring,
          mul_right_inj' (inv_ne_zero hZne)]
      by_cases hxy : p t i / π i = p t j / π j
      · simp [heq_iff.mpr hxy, hxy]
      · simp [logMeanPartialLeft_def, mt heq_iff.mp hxy, hxy, hdiv]
    rw [hlp]; field_simp [hZne]
  rw [hsum]

/-- Exact normalizing-constant invariance of the momentum-parameterized jump-rate matrix
`amcmcJumpGenerator` for `KL` / `log-Fisher` mobility under $\pi \mapsto Z \cdot \pi$ ($Z > 0$). -/
theorem amcmcJumpGenerator_mhRateMatrix_klGenerator_smul_pos {Z : ℝ} (hZ : 0 < Z)
    {π p : V → ℝ} (hπ : ∀ i, 0 < π i) (hp : ∀ i, 0 < p i) (q : Matrix V V ℝ) (ψ : V → ℝ) :
    amcmcJumpGenerator (edgeWeight (Z • π) (mhRateMatrix (Z • π) q))
        (stateMobility klGenerator (Z • π)) p ψ =
      amcmcJumpGenerator (edgeWeight π (mhRateMatrix π q))
        (stateMobility klGenerator π) p ψ := by
  rw [amcmcJumpGenerator_def, amcmcJumpGenerator_def]
  congr 1; ext i j
  simp only [Matrix.of_apply]
  rw [edgeWeight_mul_stateMobility_klGenerator_smul_pos hZ hπ hp q i j]

/-- Variational free-energy identity (`main.tex` Figures 4, 8, 9, 10 captions, lines 1060, 1180,
1270, and 1652): for $p \in \mathbb{P}(V)$, $\pi > 0$, and $Z > 0$,
$\sum_i p_i \log\frac{p_i}{Z \pi_i} - (-\log Z) = \mathrm{D}_{\mathrm{KL}}(p \| \pi)$. -/
theorem freeEnergy_sub_neg_log_eq_discreteKLDiv {π p : V → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hπ : ∀ i, 0 < π i) {Z : ℝ} (hZ : 0 < Z) :
    (∑ i, p i * Real.log (p i / (Z * π i))) - (-Real.log Z) =
      InformationTheory.discreteKLDiv p π := by
  rw [InformationTheory.discreteKLDiv_eq_sum]
  have hterm : (∑ i, p i * Real.log (p i / (Z * π i))) =
      (∑ i, p i * Real.log (p i / π i)) - (∑ i, p i) * Real.log Z := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hpi : p i = 0
    · simp [hpi]
    · rw [show p i / (Z * π i) = (p i / π i) / Z by ring,
        Real.log_div (div_ne_zero hpi (hπ i).ne') hZ.ne']
      ring
  rw [hterm, hp.sum_eq_one]; ring

end NormalizingConstantInvariance

/-! ### 2. Barrier-kernel positivity (Theorem 5), Examples 1–2, and sign crossing -/

section PositivityAndBarrierKernels
variable {V : Type*}

/-- Barrier pair-kernel hypothesis of Theorem 5 (`main.tex` lines 551–562): a family
$F : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ (writing `F r₀ r` for $F_{r_0}(r)$) on $(0, \infty)$
that is nonnegative with unique zero at $r = r_0$, blows up to $+\infty$ as $r \to 0^+$, is
strictly decreasing on $(0, r_0]$, and is strictly increasing in $r_0 > 0$ at any fixed
$r \in (0, r_0]$. -/
@[nolint defsWithUnderscore]
def IsBarrierPairKernel (F : ℝ → ℝ → ℝ) : Prop :=
  (∀ r₀ > 0, ∀ r > 0, 0 ≤ F r₀ r ∧ (F r₀ r = 0 ↔ r = r₀)) ∧
    (∀ r₀ > 0, Filter.Tendsto (F r₀) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop) ∧
    (∀ r₀ > 0, StrictAntiOn (F r₀) (Set.Ioc 0 r₀)) ∧
    ∀ r₀ > 0, ∀ r₁ > r₀, ∀ r ∈ Set.Ioc 0 r₀, F r₀ r < F r₁ r

/-- Definitional expansion of `IsBarrierPairKernel`. -/
lemma isBarrierPairKernel_def (F : ℝ → ℝ → ℝ) :
    IsBarrierPairKernel F =
      ((∀ r₀ > 0, ∀ r > 0, 0 ≤ F r₀ r ∧ (F r₀ r = 0 ↔ r = r₀)) ∧
        (∀ r₀ > 0, Filter.Tendsto (F r₀) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop) ∧
        (∀ r₀ > 0, StrictAntiOn (F r₀) (Set.Ioc 0 r₀)) ∧
        ∀ r₀ > 0, ∀ r₁ > r₀, ∀ r ∈ Set.Ioc 0 r₀, F r₀ r < F r₁ r) := by rfl

/-- Characterization of `IsBarrierPairKernel` via Conditions 1)–4). -/
@[simp, grind =] lemma isBarrierPairKernel_iff {F : ℝ → ℝ → ℝ} :
    IsBarrierPairKernel F ↔
      (∀ r₀ > 0, ∀ r > 0, 0 ≤ F r₀ r ∧ (F r₀ r = 0 ↔ r = r₀)) ∧
        (∀ r₀ > 0, Filter.Tendsto (F r₀) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop) ∧
        (∀ r₀ > 0, StrictAntiOn (F r₀) (Set.Ioc 0 r₀)) ∧
        ∀ r₀ > 0, ∀ r₁ > r₀, ∀ r ∈ Set.Ioc 0 r₀, F r₀ r < F r₁ r := by rfl

/-- Pairwise kernel potential $\mathcal{U}(p) = \frac{1}{4}\sum_{i, j \in V}
F_{p_i/\pi_i}(p_j/\pi_j)\,\omega_{ij}$ of Theorem 5. -/
@[nolint defsWithUnderscore]
noncomputable def pairKernelPotential [Fintype V] (F : ℝ → ℝ → ℝ) (ω : Matrix V V ℝ)
    (π p : V → ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∑ i, ∑ j, F (p i / π i) (p j / π j) * ω i j

/-- Definitional expansion of `pairKernelPotential`. -/
lemma pairKernelPotential_def [Fintype V] (F : ℝ → ℝ → ℝ) (ω : Matrix V V ℝ) (π p : V → ℝ) :
    pairKernelPotential F ω π p =
      (1 / 4 : ℝ) * ∑ i, ∑ j, F (p i / π i) (p j / π j) * ω i j := by rfl

/-- Nonnegativity of `pairKernelPotential` for any barrier pair kernel $F$, off-diagonally
nonnegative $\omega$, and $\pi, p > 0$. -/
theorem pairKernelPotential_nonneg [Fintype V] {F : ℝ → ℝ → ℝ} (hF : IsBarrierPairKernel F)
    {ω : Matrix V V ℝ} (hω : ∀ i j, i ≠ j → 0 ≤ ω i j) {π p : V → ℝ}
    (hπ : ∀ i, 0 < π i) (hp : ∀ i, 0 < p i) :
    0 ≤ pairKernelPotential F ω π p := by
  rw [pairKernelPotential_def]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
  have hri := div_pos (hp i) (hπ i)
  have hrj := div_pos (hp j) (hπ j)
  by_cases hij : i = j
  · subst hij; rw [(hF.1 _ hri _ hri).2.mpr rfl, zero_mul]
  · exact mul_nonneg (hF.1 _ hri _ hrj).1 (hω i j hij)

private lemma exists_edge_lower_bound_of_isBarrierPairKernel {F : ℝ → ℝ → ℝ}
    (hF : IsBarrierPairKernel F) {a : ℝ} (ha : 0 < a) (M : ℝ) :
    ∃ b > 0, b < a ∧ ∀ {r₁ r : ℝ}, a ≤ r₁ → 0 < r → F r₁ r ≤ M → b < r := by
  obtain ⟨η, hη_pos, hη⟩ :=
    Metric.mem_nhdsWithin_iff.mp ((hF.2.1 a ha).eventually_gt_atTop M)
  refine ⟨min (η / 2) (a / 2), lt_min (half_pos hη_pos) (half_pos ha),
    lt_of_le_of_lt (min_le_right _ _) (half_lt_self ha), fun {r₁ r} har₁ hr hFM ↦ ?_⟩
  by_contra! hrb
  have hr_lt_η : r < η := lt_of_le_of_lt (hrb.trans (min_le_left _ _)) (half_lt_self hη_pos)
  have hr_lt_a : r < a := lt_of_le_of_lt (hrb.trans (min_le_right _ _)) (half_lt_self ha)
  have hgt : M < F a r := hη ⟨by simpa [Real.dist_0_eq_abs, abs_of_pos hr] using hr_lt_η, hr⟩
  have hle : F a r ≤ F r₁ r := by
    rcases eq_or_lt_of_le har₁ with rfl | hlt
    · exact le_rfl
    · exact (hF.2.2.2 a ha r₁ hlt r ⟨hr, hr_lt_a.le⟩).le
  linarith

private def RelPow (r : V → V → Prop) : ℕ → V → V → Prop
  | 0, x, y => x = y
  | k + 1, x, y => ∃ z, RelPow r k x z ∧ r z y

private lemma exists_relPow_of_reflTransGen {r : V → V → Prop} {x y : V}
    (ht : Relation.ReflTransGen r x y) : ∃ k : ℕ, RelPow r k x y := by
  induction ht with
  | refl => exact ⟨0, rfl⟩
  | tail _ hbc ih => obtain ⟨k, hk⟩ := ih; exact ⟨k + 1, _, hk, hbc⟩

section FintypePositivity
variable [Fintype V]

/-- **Theorem 5 (core uniform sublevel lower bound, `main.tex` lines 551–562 and
1544–1573)**: given $\pi \in \mathbb{P}_+(V)$, an irreducible Markov generator $Q$, a barrier pair
kernel $F$, and any energy bound $C \in \mathbb{R}$, there exists $\varepsilon > 0$ depending only
on $(\pi, Q, F, C)$ such that every $p \in \mathbb{P}_+(V)$ with
`pairKernelPotential F (edgeWeight π Q) π p ≤ C` satisfies $p_i > \varepsilon$ for all $i \in V$.
-/
theorem exists_pos_lower_bound_of_isBarrierPairKernel {π : V → ℝ} {Q : Matrix V V ℝ}
    {F : ℝ → ℝ → ℝ} (hπ : IsPosProbDist π) (hIrr : Q.IsIrreducibleGenerator)
    (hF : IsBarrierPairKernel F) (C : ℝ) :
    ∃ ε > 0, ∀ p : V → ℝ, IsPosProbDist p →
      pairKernelPotential F (edgeWeight π Q) π p ≤ C → ∀ i, ε < p i := by
  classical
  let _ : Nonempty V := hπ.nonempty
  set π_max := Finset.univ.sup' Finset.univ_nonempty π
  set π_min := Finset.univ.inf' Finset.univ_nonempty π
  have hπ_max_pos : 0 < π_max :=
    lt_of_lt_of_le (hπ.pos (Classical.arbitrary V))
      (Finset.le_sup' π (Finset.mem_univ (Classical.arbitrary V)))
  have hπ_min_pos : 0 < π_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hπ.pos i
  have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  set a₀ : ℝ := ((Fintype.card V : ℝ) * π_max)⁻¹
  have ha₀_pos : 0 < a₀ := inv_pos.mpr (mul_pos hcard_pos hπ_max_pos)
  set E : Finset (V × V) := Finset.univ.filter fun e ↦ e.1 ≠ e.2 ∧ 0 < Q e.1 e.2
  set ω_min : ℝ := if hE : E.Nonempty then E.inf' hE (fun e ↦ edgeWeight π Q e.1 e.2) else 1
  have hω_min_pos : 0 < ω_min := by
    dsimp [ω_min]
    split_ifs with hE
    · exact (Finset.lt_inf'_iff hE).mpr fun e he ↦
        mul_pos (hπ.pos e.1) (Finset.mem_filter.mp he).2.2
    · exact one_pos
  set M : ℝ := 4 * max C 0 / ω_min
  let stepSeq : ℕ → {x : ℝ // 0 < x} :=
    Nat.rec ⟨a₀, ha₀_pos⟩ fun _ prev ↦
      let h := exists_edge_lower_bound_of_isBarrierPairKernel hF prev.2 M
      ⟨h.choose, h.choose_spec.1⟩
  have hstep_lt : ∀ k, (stepSeq (k + 1)).1 < (stepSeq k).1 := fun k ↦
    (exists_edge_lower_bound_of_isBarrierPairKernel hF (stepSeq k).2 M).choose_spec.2.1
  have hstep_edge : ∀ k {r₁ r : ℝ}, (stepSeq k).1 ≤ r₁ → 0 < r → F r₁ r ≤ M →
      (stepSeq (k + 1)).1 < r := fun k ↦
    (exists_edge_lower_bound_of_isBarrierPairKernel hF (stepSeq k).2 M).choose_spec.2.2
  have hstep_anti : Antitone (fun k ↦ (stepSeq k).1) :=
    antitone_nat_of_succ_le fun k ↦ (hstep_lt k).le
  let rel : V → V → Prop := fun a b ↦ a ≠ b ∧ 0 < Q a b
  have hex_pow : ∀ e : V × V, ∃ k : ℕ, RelPow rel k e.1 e.2 := fun ⟨x, y⟩ ↦
    exists_relPow_of_reflTransGen (hIrr.reachable x y)
  set K : ℕ := (Finset.univ : Finset (V × V)).sup fun e ↦ (hex_pow e).choose
  refine ⟨π_min * (stepSeq (K + 1)).1, mul_pos hπ_min_pos (stepSeq (K + 1)).2,
    fun p hp hU i ↦ ?_⟩
  have hex_i₁ : ∃ i₁ : V, (Fintype.card V : ℝ)⁻¹ ≤ p i₁ := by
    by_contra! hall
    have hsum_lt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ hall j
    simp only [hp.sum_eq_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_inv_cancel₀ hcard_pos.ne'] at hsum_lt
    exact lt_irrefl 1 hsum_lt
  obtain ⟨i₁, hi₁⟩ := hex_i₁
  have hr_i₁ : (stepSeq 0).1 ≤ p i₁ / π i₁ := by
    change ((Fintype.card V : ℝ) * π_max)⁻¹ ≤ p i₁ / π i₁
    rw [mul_inv_rev, mul_comm π_max⁻¹]
    calc (Fintype.card V : ℝ)⁻¹ * π_max⁻¹ ≤ p i₁ * π_max⁻¹ :=
          mul_le_mul_of_nonneg_right hi₁ (inv_nonneg.mpr hπ_max_pos.le)
      _ ≤ p i₁ * (π i₁)⁻¹ := mul_le_mul_of_nonneg_left
          (inv_anti₀ (hπ.pos i₁) (Finset.le_sup' π (Finset.mem_univ i₁))) (hp.nonneg i₁)
      _ = p i₁ / π i₁ := (div_eq_mul_inv ..).symm
  have hedge_M : ∀ {a b : V}, rel a b → F (p a / π a) (p b / π b) ≤ M := fun {a b} hab ↦ by
    have hmemE : (a, b) ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
    have hE_ne : E.Nonempty := ⟨(a, b), hmemE⟩
    have hω_le : ω_min ≤ edgeWeight π Q a b := by
      dsimp [ω_min]; split_ifs
      exact Finset.inf'_le (fun e ↦ edgeWeight π Q e.1 e.2) hmemE
    have hterm_nn : ∀ x y : V, 0 ≤ F (p x / π x) (p y / π y) * edgeWeight π Q x y := fun x y ↦ by
      have hrx := div_pos (hp.pos x) (hπ.pos x)
      have hry := div_pos (hp.pos y) (hπ.pos y)
      by_cases hxy : x = y
      · subst hxy; rw [(hF.1 _ hrx _ hrx).2.mpr rfl, zero_mul]
      · exact mul_nonneg (hF.1 _ hrx _ hry).1
          (mul_nonneg (hπ.nonneg x) (hIrr.isMarkovGenerator.offDiag hxy))
    have hsingle : F (p a / π a) (p b / π b) * edgeWeight π Q a b ≤ 4 * max C 0 := by
      have hrow_le := Finset.single_le_sum
        (f := fun x ↦ ∑ y : V, F (p x / π x) (p y / π y) * edgeWeight π Q x y)
        (fun x _ ↦ Finset.sum_nonneg fun y _ ↦ hterm_nn x y) (Finset.mem_univ a)
      have hcol_le := Finset.single_le_sum (fun y _ ↦ hterm_nn a y) (Finset.mem_univ b)
      have htot : ∑ x, ∑ y, F (p x / π x) (p y / π y) * edgeWeight π Q x y =
          4 * pairKernelPotential F (edgeWeight π Q) π p := by
        rw [pairKernelPotential_def]; ring
      linarith [le_max_left C 0]
    have hF_nn := (hF.1 _ (div_pos (hp.pos a) (hπ.pos a)) _ (div_pos (hp.pos b) (hπ.pos b))).1
    rw [le_div_iff₀ hω_min_pos]
    exact (mul_le_mul_of_nonneg_left hω_le hF_nn).trans hsingle
  have hprop : ∀ k {y : V}, RelPow rel k i₁ y → (stepSeq k).1 ≤ p y / π y := by
    intro k
    induction k with
    | zero => intro y hy; rw [← hy]; exact hr_i₁
    | succ k ih =>
      rintro y ⟨z, hkz, hzy⟩
      exact (hstep_edge k (ih hkz) (div_pos (hp.pos y) (hπ.pos y)) (hedge_M hzy)).le
  set k₀ := (hex_pow (i₁, i)).choose
  have hk₀_rel : RelPow rel k₀ i₁ i := (hex_pow (i₁, i)).choose_spec
  have hk₀_le : k₀ ≤ K := Finset.le_sup (f := fun e ↦ (hex_pow e).choose) (Finset.mem_univ (i₁, i))
  have hr_gt : (stepSeq (K + 1)).1 < p i / π i :=
    lt_of_lt_of_le (hstep_lt K) ((hstep_anti hk₀_le).trans (hprop k₀ hk₀_rel))
  calc π_min * (stepSeq (K + 1)).1
      ≤ π i * (stepSeq (K + 1)).1 :=
        mul_le_mul_of_nonneg_right (Finset.inf'_le π (Finset.mem_univ i)) (stepSeq (K + 1)).2.le
    _ < π i * (p i / π i) := mul_lt_mul_of_pos_left hr_gt (hπ.pos i)
    _ = p i := mul_div_cancel₀ _ (hπ.pos i).ne'

/-- Trajectory uniform positivity under any Hamiltonian upper bound $B$: if
$\mathcal{H}(p(t), \psi(t)) \le B$ on $s$ with nonnegative symmetric mobility, then $p_i(t) >
\varepsilon$ uniformly for all $t \in s$ and $i \in V$. -/
theorem uniform_positivity_of_hamiltonian_le {π : V → ℝ} {Q : Matrix V V ℝ}
    {Θ : (V → ℝ) → Matrix V V ℝ} {F : ℝ → ℝ → ℝ} {p ψ : ℝ → V → ℝ} {s : Set ℝ}
    (hπ : IsPosProbDist π) (hIrr : Q.IsIrreducibleGenerator)
    (hRev : ProbabilityTheory.IsReversibleMeasure Q π) (hF : IsBarrierPairKernel F)
    (hp : ∀ t ∈ s, IsPosProbDist (p t))
    (hΘsymm : ∀ t ∈ s, (Θ (p t)).IsSymm)
    (hΘnn : ∀ t ∈ s, ∀ i j, i ≠ j → 0 ≤ Θ (p t) i j)
    {B : ℝ} (hH : ∀ t ∈ s, graphHamiltonian (edgeWeight π Q) Θ
      (pairKernelPotential F (edgeWeight π Q) π) (p t) (ψ t) ≤ B) :
    ∃ ε > 0, ∀ t ∈ s, ∀ i, ε < p t i := by
  obtain ⟨ε, hε_pos, hbound⟩ := exists_pos_lower_bound_of_isBarrierPairKernel hπ hIrr hF B
  refine ⟨ε, hε_pos, fun t ht i ↦ hbound (p t) (hp t ht) ?_ i⟩
  have hkin : 0 ≤ kineticEnergy (edgeWeight π Q) Θ (p t) (ψ t) :=
    kineticEnergy_nonneg (posSemidef_onsagerMatrix hπ.nonneg hIrr.isMarkovGenerator hRev
      (hΘsymm t ht) (hΘnn t ht)) (ψ t)
  have hdef := graphHamiltonian_def (edgeWeight π Q) Θ
    (pairKernelPotential F (edgeWeight π Q) π) (p t) (ψ t)
  linarith [hH t ht]

/-- Exclusion of finite-time boundary hitting: if $p_i(t) > \varepsilon > 0$ on $[0, T)$ and $p$ is
continuous up to $T > 0$, then $p(T) \in \mathbb{P}_+(V)$ with $p_i(T) \ge \varepsilon > 0$ (hence
$p_i(t) > \varepsilon / 2$ across the closed interval $[0, T]$). -/
theorem pos_at_endpoint_of_uniform_positivity {p : ℝ → V → ℝ} {T ε : ℝ}
    (hT : 0 < T) (hε : 0 < ε)
    (hp_prob : ∀ t ∈ Set.Ico 0 T, IsPosProbDist (p t))
    (hbound : ∀ t ∈ Set.Ico 0 T, ∀ i, ε < p t i)
    (hcont : ∀ i, ContinuousOn (fun t ↦ p t i) (Set.Icc 0 T)) :
    IsPosProbDist (p T) ∧ (∀ i, ε ≤ p T i) ∧ ∀ t ∈ Set.Icc 0 T, ∀ i, ε / 2 < p t i := by
  have hne : (nhdsWithin T (Set.Ico 0 T)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hT.ne]
    exact ⟨hT.le, le_rfl⟩
  have hle : ∀ i, ε ≤ p T i := fun i ↦ by
    have htend : Filter.Tendsto (fun t ↦ p t i) (nhdsWithin T (Set.Ico 0 T)) (nhds (p T i)) :=
      ((hcont i T ⟨hT.le, le_rfl⟩).mono Set.Ico_subset_Icc_self).tendsto
    exact le_of_tendsto_of_tendsto tendsto_const_nhds htend
      (eventually_nhdsWithin_iff.mpr <|
        Filter.Eventually.of_forall fun t ht ↦ (hbound t ht i).le)
  have hsum : ∑ i, p T i = 1 := by
    have hcont_sum : ContinuousOn (fun t ↦ ∑ i, p t i) (Set.Icc 0 T) :=
      continuousOn_finsetSum Finset.univ fun i _ ↦ hcont i
    have htend : Filter.Tendsto (fun t ↦ ∑ i, p t i)
        (nhdsWithin T (Set.Ico 0 T)) (nhds (∑ i, p T i)) :=
      ((hcont_sum T ⟨hT.le, le_rfl⟩).mono Set.Ico_subset_Icc_self).tendsto
    have htend1 : Filter.Tendsto (fun t ↦ ∑ i, p t i) (nhdsWithin T (Set.Ico 0 T)) (nhds 1) :=
      tendsto_const_nhds.congr' <| eventually_nhdsWithin_iff.mpr <|
        Filter.Eventually.of_forall fun t ht ↦ (hp_prob t ht).sum_eq_one.symm
    exact tendsto_nhds_unique htend htend1
  refine ⟨isPosProbDist_of_pos_of_sum_eq_one (fun i ↦ lt_of_lt_of_le hε (hle i)) hsum, hle,
    fun t ht i ↦ ?_⟩
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · exact lt_of_lt_of_le (half_lt_self hε) (hle i)
  · exact lt_trans (half_lt_self hε) (hbound t ⟨ht.1, hlt⟩ i)

/-- **Theorem 5 (damped Hamiltonian trajectory form, `main.tex` lines 551–562)**:
for any `IsAMCMCSol` trajectory on a convex interval $s \subseteq [0, \infty)$ containing $0$ with
$p(0) \in \mathbb{P}_+(V)$ and $\gamma(t) \ge 0$, if $\Theta$ is symmetric and off-diagonally
nonnegative on positive states and chain-rule differentiable along with
`pairKernelPotential F` at positive points, then $p$ remains strictly positive on all of $s$ and
there exists $\varepsilon > 0$ such that $p_i(t) > \varepsilon$ for all $t \in s$ and $i \in V$. -/
theorem amcmc_uniform_positivity [DecidableEq V] {π : V → ℝ} {Q : Matrix V V ℝ}
    {Θ : (V → ℝ) → Matrix V V ℝ} {dΘ : (V → ℝ) → V → V → ℝ} {gradU : (V → ℝ) → V → ℝ}
    {F : ℝ → ℝ → ℝ} {γ : ℝ → ℝ} {p ψ : ℝ → V → ℝ} {s : Set ℝ}
    (hs : Convex ℝ s) (h0 : (0 : ℝ) ∈ s) (ht_nn : ∀ t ∈ s, 0 ≤ t)
    (hπ : IsPosProbDist π) (hIrr : Q.IsIrreducibleGenerator)
    (hRev : ProbabilityTheory.IsReversibleMeasure Q π) (hF : IsBarrierPairKernel F)
    (hsol : IsAMCMCSol (edgeWeight π Q) Θ dΘ gradU γ p ψ s)
    (hγ : ∀ t ∈ s, 0 ≤ γ t) (hp0 : IsPosProbDist (p 0))
    (hΘsymm : ∀ q : V → ℝ, (∀ i, 0 < q i) → (Θ q).IsSymm)
    (hΘnn : ∀ q : V → ℝ, (∀ i, 0 < q i) → ∀ i j, i ≠ j → 0 ≤ Θ q i j)
    (hdΘ_along : ∀ t ∈ s, (∀ i, 0 < p t i) → ∀ i, ∀ j ∈ Finset.univ.erase i,
      HasDerivAt (fun τ ↦ Θ (p τ) i j)
        (dΘ (p t) i j * (ψ t ᵥ* onsagerMatrix (edgeWeight π Q) (Θ (p t))) i +
          dΘ (p t) j i * (ψ t ᵥ* onsagerMatrix (edgeWeight π Q) (Θ (p t))) j) t)
    (hdU_along : ∀ t ∈ s, (∀ i, 0 < p t i) →
      HasDerivAt (fun τ ↦ pairKernelPotential F (edgeWeight π Q) π (p τ))
        (gradU (p t) ⬝ᵥ (ψ t ᵥ* onsagerMatrix (edgeWeight π Q) (Θ (p t)))) t) :
    ∃ ε > 0, ∀ t ∈ s, ∀ i, ε < p t i := by
  have hΘ_nhds : ∀ t ∈ s, (∀ i, 0 < p t i) → ∀ᶠ τ in nhds t, (Θ (p τ)).IsSymm :=
    fun t ht hp_t ↦
      (Filter.eventually_all.mpr fun i ↦
        ((isAMCMCSol_iff.mp hsol) t ht i).1.continuousAt.eventually
          (isOpen_Ioi.mem_nhds (hp_t i))).mono
        fun τ hτ ↦ hΘsymm (p τ) hτ
  have hp_pos : ∀ t ∈ s, ∀ i, 0 < p t i := by
    intro t₁ ht₁
    by_cases ht₁_zero : t₁ = 0
    · subst ht₁_zero; exact hp0.pos
    · have ht₁_pos : 0 < t₁ := lt_of_le_of_ne (ht_nn t₁ ht₁) (Ne.symm ht₁_zero)
      have hIcc_sub : Set.Icc 0 t₁ ⊆ s := hs.ordConnected.out h0 ht₁
      have hcont : ∀ i, ContinuousOn (fun t ↦ p t i) (Set.Icc 0 t₁) := fun i t ht ↦
        ((isAMCMCSol_iff.mp hsol) t (hIcc_sub ht) i).1.continuousAt.continuousWithinAt
      let E : Set ℝ := ⋃ i : V, Set.Icc 0 t₁ ∩ (fun t ↦ p t i) ⁻¹' Set.Iic 0
      have hE_closed : IsClosed E := isClosed_iUnion_of_finite fun i ↦
        (hcont i).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      have hE_sub : E ⊆ Set.Icc 0 t₁ := Set.iUnion_subset fun _ ↦ Set.inter_subset_left
      have hE_comp : IsCompact E := isCompact_Icc.of_isClosed_subset hE_closed hE_sub
      have hno_E : ¬ E.Nonempty := by
        intro hE_ne
        obtain ⟨T, hT_mem, hT_min⟩ := hE_comp.exists_isLeast hE_ne
        have hT_Icc : T ∈ Set.Icc 0 t₁ := hE_sub hT_mem
        have hT_ne0 : T ≠ 0 := by
          rintro rfl
          rw [Set.mem_iUnion] at hT_mem
          obtain ⟨i, -, hi⟩ := hT_mem
          exact absurd (hp0.pos i) (not_lt.mpr hi)
        have hT_pos : 0 < T := lt_of_le_of_ne hT_Icc.1 (Ne.symm hT_ne0)
        have hIco_sub : Set.Ico 0 T ⊆ Set.Icc 0 t₁ :=
          Set.Ico_subset_Icc_self.trans (Set.Icc_subset_Icc_right hT_Icc.2)
        have hp_Ico : ∀ t ∈ Set.Ico 0 T, ∀ i, 0 < p t i := fun t ht i ↦ by
          by_contra! hle
          have htE : t ∈ E := Set.mem_iUnion.mpr ⟨i, hIco_sub ht, hle⟩
          exact absurd ht.2 (not_lt.mpr (hT_min htE))
        have hIco_s : Set.Ico 0 T ⊆ s := hIco_sub.trans hIcc_sub
        have h0_Ico : (0 : ℝ) ∈ Set.Ico 0 T := ⟨le_rfl, hT_pos⟩
        have hsol_Ico : IsAMCMCSol (edgeWeight π Q) Θ dΘ gradU γ p ψ (Set.Ico 0 T) :=
          isAMCMCSol_iff.mpr fun t ht ↦ (isAMCMCSol_iff.mp hsol) t (hIco_s ht)
        have hp_prob_Ico : ∀ t ∈ Set.Ico 0 T, IsPosProbDist (p t) := fun t ht ↦
          isPosProbDist_of_pos_of_sum_eq_one (hp_Ico t ht)
            ((hsol_Ico.sum_eq_on_convex (convex_Ico 0 T) (isSymm_edgeWeight hRev)
              (fun τ hτ ↦ hΘsymm (p τ) (hp_Ico τ hτ)) ht h0_Ico).trans hp0.sum_eq_one)
        have hant_Ico := antitoneOn_graphHamiltonian_of_isAMCMCSol (convex_Ico 0 T) hsol_Ico
          (isSymm_edgeWeight hRev)
          (fun t ht ↦ hΘ_nhds t (hIco_s ht) (hp_Ico t ht))
          (fun t ht ↦ hdΘ_along t (hIco_s ht) (hp_Ico t ht))
          (fun t ht ↦ hdU_along t (hIco_s ht) (hp_Ico t ht))
          (fun t ht ↦ hγ t (hIco_s ht))
          (fun t ht ↦ posSemidef_onsagerMatrix hπ.nonneg hIrr.isMarkovGenerator hRev
            (hΘsymm (p t) (hp_Ico t ht)) (hΘnn (p t) (hp_Ico t ht)))
        obtain ⟨ε, hε_pos, hε⟩ := uniform_positivity_of_hamiltonian_le hπ hIrr hRev hF
          hp_prob_Ico (fun t ht ↦ hΘsymm (p t) (hp_Ico t ht))
          (fun t ht ↦ hΘnn (p t) (hp_Ico t ht))
          fun t ht ↦ hant_Ico h0_Ico ht ht.1
        have hcont_T : ∀ i, ContinuousOn (fun t ↦ p t i) (Set.Icc 0 T) :=
          fun i ↦ (hcont i).mono (Set.Icc_subset_Icc_right hT_Icc.2)
        obtain ⟨-, hT_ge, -⟩ := pos_at_endpoint_of_uniform_positivity hT_pos hε_pos hp_prob_Ico hε
          hcont_T
        rw [Set.mem_iUnion] at hT_mem
        obtain ⟨i₀, -, hi₀⟩ := hT_mem
        exact absurd (lt_of_lt_of_le hε_pos (hT_ge i₀)) (not_lt.mpr hi₀)
      intro i
      by_contra! hle
      exact hno_E ⟨t₁, Set.mem_iUnion.mpr ⟨i, ⟨ht_nn t₁ ht₁, le_rfl⟩, hle⟩⟩
  have hp_prob : ∀ t ∈ s, IsPosProbDist (p t) := fun t ht ↦
    isPosProbDist_of_pos_of_sum_eq_one (hp_pos t ht)
      ((hsol.sum_eq_on_convex hs (isSymm_edgeWeight hRev)
        (fun τ hτ ↦ hΘsymm (p τ) (hp_pos τ hτ)) ht h0).trans hp0.sum_eq_one)
  have hant := antitoneOn_graphHamiltonian_of_isAMCMCSol hs hsol (isSymm_edgeWeight hRev)
    (fun t ht ↦ hΘ_nhds t ht (hp_pos t ht))
    (fun t ht ↦ hdΘ_along t ht (hp_pos t ht))
    (fun t ht ↦ hdU_along t ht (hp_pos t ht))
    hγ
    fun t ht ↦ posSemidef_onsagerMatrix hπ.nonneg hIrr.isMarkovGenerator hRev
      (hΘsymm (p t) (hp_pos t ht)) (hΘnn (p t) (hp_pos t ht))
  exact uniform_positivity_of_hamiltonian_le hπ hIrr hRev hF hp_prob
    (fun t ht ↦ hΘsymm (p t) (hp_pos t ht))
    (fun t ht ↦ hΘnn (p t) (hp_pos t ht))
    fun t ht ↦ hant h0 ht (ht_nn t ht)

/-! #### 2.1 Example 1: `log-Fisher` pair kernel and trajectory uniform positivity -/

/-- Pair kernel $F_{r_0}(r) = (\log r_0 - \log r)(r_0 - r)$ of the `log-Fisher` potential
(`main.tex` Example 1, lines 564–566). -/
@[nolint defsWithUnderscore]
noncomputable def logFisherPairKernel (r₀ r : ℝ) : ℝ :=
  (Real.log r₀ - Real.log r) * (r₀ - r)

/-- Definitional expansion of `logFisherPairKernel`. -/
lemma logFisherPairKernel_def (r₀ r : ℝ) :
    logFisherPairKernel r₀ r = (Real.log r₀ - Real.log r) * (r₀ - r) := by rfl

/-- Pointwise evaluation of `logFisherPairKernel`. -/
@[simp, grind =] lemma logFisherPairKernel_apply (r₀ r : ℝ) :
    logFisherPairKernel r₀ r = (Real.log r₀ - Real.log r) * (r₀ - r) := by rfl

/-- `pairKernelPotential logFisherPairKernel ω π p` coincides identically with `logFisherInfo`. -/
theorem pairKernelPotential_logFisherPairKernel (ω : Matrix V V ℝ) (π p : V → ℝ) :
    pairKernelPotential logFisherPairKernel ω π p = logFisherInfo ω π p := by
  rw [pairKernelPotential_def, logFisherInfo_def]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    simp only [logFisherPairKernel_apply]; ring

private lemma sub_log_mul_sub_nonneg {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 ≤ (Real.log x - Real.log y) * (x - y) := by
  rcases le_total x y with hxy | hyx
  · exact mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr (Real.log_le_log hx hxy)) (sub_nonpos.mpr hxy)
  · exact mul_nonneg (sub_nonneg.mpr (Real.log_le_log hy hyx)) (sub_nonneg.mpr hyx)

private lemma sub_log_mul_sub_eq_zero_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (Real.log x - Real.log y) * (x - y) = 0 ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  rcases mul_eq_zero.mp h with hlog | hlin
  · exact Real.log_injOn_pos hx hy (sub_eq_zero.mp hlog)
  · exact sub_eq_zero.mp hlin

/-- **Example 1 (`main.tex` lines 564–566 and 572)**: `logFisherPairKernel` satisfies all four
conditions of `IsBarrierPairKernel`. -/
theorem isBarrierPairKernel_logFisherPairKernel : IsBarrierPairKernel logFisherPairKernel := by
  refine ⟨fun r₀ hr₀ r hr ↦ ⟨sub_log_mul_sub_nonneg hr₀ hr,
      (sub_log_mul_sub_eq_zero_iff hr₀ hr).trans eq_comm⟩,
    fun r₀ hr₀ ↦ ?_, fun r₀ _ a ha b hb hab ↦ ?_, fun r₀ _ r₁ hr₁ r hr ↦ ?_⟩
  · have hlog : Filter.Tendsto (fun r ↦ Real.log r₀ - Real.log r)
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
      Filter.tendsto_atTop.mpr fun M ↦ by
        filter_upwards [Filter.tendsto_atBot.mp Real.tendsto_log_nhdsGT_zero (Real.log r₀ - M)]
          with r hr
        linarith
    rw [Filter.tendsto_atTop] at hlog ⊢
    intro B
    have hev1 := hlog (max B 0 / (r₀ / 2))
    have hev2 : Set.Ioo 0 (r₀ / 2) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      mem_nhdsWithin.mpr ⟨Set.Iio (r₀ / 2), isOpen_Iio, half_pos hr₀,
        fun x ⟨hx1, hx2⟩ ↦ ⟨hx2, hx1⟩⟩
    filter_upwards [hev1, hev2] with r hr1 hr2
    have hpos1 : 0 ≤ max B 0 / (r₀ / 2) := div_nonneg (le_max_right B 0) (half_pos hr₀).le
    have hsub : r₀ / 2 ≤ r₀ - r := by linarith [hr2.2]
    calc B ≤ max B 0 := le_max_left B 0
      _ = (max B 0 / (r₀ / 2)) * (r₀ / 2) := (div_mul_cancel₀ _ (half_pos hr₀).ne').symm
      _ ≤ (Real.log r₀ - Real.log r) * (r₀ - r) :=
        mul_le_mul hr1 hsub (half_pos hr₀).le (hpos1.trans hr1)
  · simp only [logFisherPairKernel_apply]
    have h1 : 0 ≤ Real.log r₀ - Real.log b := sub_nonneg.mpr (Real.log_le_log hb.1 hb.2)
    have h2 : Real.log r₀ - Real.log b < Real.log r₀ - Real.log a :=
      sub_lt_sub_left (Real.log_lt_log ha.1 hab) _
    have h3 : 0 ≤ r₀ - b := sub_nonneg.mpr hb.2
    have h4 : r₀ - b < r₀ - a := sub_lt_sub_left hab _
    exact mul_lt_mul'' h2 h4 h1 h3
  · simp only [logFisherPairKernel_apply]
    have h1 : 0 ≤ Real.log r₀ - Real.log r := sub_nonneg.mpr (Real.log_le_log hr.1 hr.2)
    have h2 : Real.log r₀ - Real.log r < Real.log r₁ - Real.log r :=
      sub_lt_sub_right (Real.log_lt_log (lt_of_lt_of_le hr.1 hr.2) hr₁) _
    have h3 : 0 ≤ r₀ - r := sub_nonneg.mpr hr.2
    have h4 : r₀ - r < r₁ - r := sub_lt_sub_right hr₁ _
    exact mul_lt_mul'' h2 h4 h1 h3

/-- Uniform strict positivity along any `log-Fisher` damped Hamiltonian trajectory on a convex time
domain $s \subseteq [0, \infty)$ containing $0$ with $p(0) \in \mathbb{P}_+(V)$. -/
theorem logFisher_uniform_positivity [DecidableEq V] {π : V → ℝ} {Q : Matrix V V ℝ}
    {γ : ℝ → ℝ} {p ψ : ℝ → V → ℝ} {s : Set ℝ}
    (hs : Convex ℝ s) (h0 : (0 : ℝ) ∈ s) (ht_nn : ∀ t ∈ s, 0 ≤ t)
    (hπ : IsPosProbDist π) (hIrr : Q.IsIrreducibleGenerator)
    (hRev : ProbabilityTheory.IsReversibleMeasure Q π)
    (hsol : IsAMCMCSol (edgeWeight π Q) (stateMobility klGenerator π) (dLogMeanMobility π)
      (gradLogFisherInfo (edgeWeight π Q) π) γ p ψ s)
    (hγ : ∀ t ∈ s, 0 ≤ γ t) (hp0 : IsPosProbDist (p 0)) :
    ∃ ε > 0, ∀ t ∈ s, ∀ i, ε < p t i := by
  have hpot : pairKernelPotential logFisherPairKernel (edgeWeight π Q) π =
      logFisherInfo (edgeWeight π Q) π :=
    funext fun q ↦ pairKernelPotential_logFisherPairKernel _ _ q
  refine amcmc_uniform_positivity hs h0 ht_nn hπ hIrr hRev
    isBarrierPairKernel_logFisherPairKernel hsol hγ hp0
    (fun _ _ ↦ isSymm_stateMobility _ _ _)
    (fun q hq i j _ ↦ (stateMobility_pos isEntropyGenerator_klGenerator hπ.pos hq i j).le)
    (fun t ht hp i j _ ↦ hasDerivAt_stateMobility_klGenerator_along hπ.pos hp
      (fun k ↦ ((isAMCMCSol_iff.mp hsol) t ht k).1) i j)
    fun t ht hp ↦ ?_
  rw [hpot]
  exact hasDerivAt_logFisherInfo_along (isSymm_edgeWeight hRev) hπ.pos hp
    fun k ↦ ((isAMCMCSol_iff.mp hsol) t ht k).1

/-! #### 2.2 Example 2: `con-Fisher` squared-log pair kernel and trajectory uniform positivity -/

/-- Squared-logarithmic pair kernel $F_{r_0}(r) = (\log r_0 - \log r)^2 \theta$ of the `con-Fisher`
potential (`main.tex` Example 2, lines 568–570). -/
@[nolint defsWithUnderscore]
noncomputable def sqLogPairKernel (θ r₀ r : ℝ) : ℝ :=
  (Real.log r₀ - Real.log r) ^ 2 * θ

/-- Definitional expansion of `sqLogPairKernel`. -/
lemma sqLogPairKernel_def (θ r₀ r : ℝ) :
    sqLogPairKernel θ r₀ r = (Real.log r₀ - Real.log r) ^ 2 * θ := by rfl

/-- Pointwise evaluation of `sqLogPairKernel`. -/
@[simp, grind =] lemma sqLogPairKernel_apply (θ r₀ r : ℝ) :
    sqLogPairKernel θ r₀ r = (Real.log r₀ - Real.log r) ^ 2 * θ := by rfl

/-- **Example 2 (`main.tex` lines 568–570 and 572)**: for every $\theta > 0$,
`sqLogPairKernel θ` satisfies all four conditions of `IsBarrierPairKernel`. -/
theorem isBarrierPairKernel_sqLogPairKernel {θ : ℝ} (hθ : 0 < θ) :
    IsBarrierPairKernel (sqLogPairKernel θ) := by
  refine ⟨fun r₀ hr₀ r hr ↦ ⟨mul_nonneg (sq_nonneg _) hθ.le, ?_⟩,
    fun r₀ hr₀ ↦ ?_, fun r₀ _ a ha b hb hab ↦ ?_, fun r₀ _ r₁ hr₁ r hr ↦ ?_⟩
  · simp only [sqLogPairKernel_apply, mul_eq_zero, or_iff_left hθ.ne', sq_eq_zero_iff,
      sub_eq_zero]
    exact ⟨fun h ↦ (Real.log_injOn_pos hr₀ hr h).symm, fun h ↦ by rw [h]⟩
  · have hlog : Filter.Tendsto (fun r ↦ Real.log r₀ - Real.log r)
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
      Filter.tendsto_atTop.mpr fun M ↦ by
        filter_upwards [Filter.tendsto_atBot.mp Real.tendsto_log_nhdsGT_zero (Real.log r₀ - M)]
          with r hr
        linarith
    have hsq : Filter.Tendsto (fun r ↦ (Real.log r₀ - Real.log r) ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
      (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hlog
    exact hsq.atTop_mul_const hθ
  · simp only [sqLogPairKernel_apply]
    have h1 : 0 ≤ Real.log r₀ - Real.log b := sub_nonneg.mpr (Real.log_le_log hb.1 hb.2)
    have h2 : Real.log r₀ - Real.log b < Real.log r₀ - Real.log a :=
      sub_lt_sub_left (Real.log_lt_log ha.1 hab) _
    exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h2 h1 (by norm_num)) hθ
  · simp only [sqLogPairKernel_apply]
    have h1 : 0 ≤ Real.log r₀ - Real.log r := sub_nonneg.mpr (Real.log_le_log hr.1 hr.2)
    have h2 : Real.log r₀ - Real.log r < Real.log r₁ - Real.log r :=
      sub_lt_sub_right (Real.log_lt_log (lt_of_lt_of_le hr.1 hr.2) hr₁) _
    exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h2 h1 (by norm_num)) hθ

/-- `pairKernelPotential (sqLogPairKernel 1)` coincides with `conFisherInfo` at
`uniformMobility`. -/
theorem pairKernelPotential_sqLogPairKernel_one (ω : Matrix V V ℝ) (π p : V → ℝ) :
    pairKernelPotential (sqLogPairKernel 1) ω π p = conFisherInfo ω (uniformMobility V) π p := by
  rw [pairKernelPotential_def, conFisherInfo_def]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp; ring

/-- Uniform strict positivity along any `con-Fisher` trajectory on a convex time domain
$s \subseteq [0, \infty)$ containing $0$ with $p(0) \in \mathbb{P}_+(V)$ and general symmetric
off-diagonally positive mobility matrix $\Theta$ (`main.tex` Example 2, lines 568–572). -/
theorem conFisher_uniform_positivity [DecidableEq V] {π : V → ℝ} {Q Θ : Matrix V V ℝ}
    {γ : ℝ → ℝ} {p ψ : ℝ → V → ℝ} {s : Set ℝ}
    (hs : Convex ℝ s) (h0 : (0 : ℝ) ∈ s) (ht_nn : ∀ t ∈ s, 0 ≤ t)
    (hπ : IsPosProbDist π) (hIrr : Q.IsIrreducibleGenerator)
    (hRev : ProbabilityTheory.IsReversibleMeasure Q π)
    (hΘ : Θ.IsSymm) (hΘpos : ∀ i j, i ≠ j → 0 < Θ i j)
    (hsol : IsAMCMCSol (edgeWeight π Q) (fun _ ↦ Θ) (fun _ _ _ ↦ 0)
      (gradConFisherInfo (edgeWeight π Q) Θ π) γ p ψ s)
    (hγ : ∀ t ∈ s, 0 ≤ γ t) (hp0 : IsPosProbDist (p 0)) :
    ∃ ε > 0, ∀ t ∈ s, ∀ i, ε < p t i := by
  set QΘ : Matrix V V ℝ := rowZeroProj (Matrix.of fun i j ↦ Θ i j * Q i j)
  have hQΘ_irr : QΘ.IsIrreducibleGenerator := by
    refine ⟨⟨fun i j hij ↦ ?_, fun i ↦ rowZeroProj_row_sum _ i⟩, fun i j ↦ ?_⟩
    · dsimp only [QΘ]; rw [rowZeroProj_of_ne _ hij]
      exact mul_nonneg (hΘpos i j hij).le (hIrr.isMarkovGenerator.offDiag hij)
    · exact Relation.ReflTransGen.mono (fun a b h ↦ ⟨h.1, by
        dsimp only [QΘ]; rw [rowZeroProj_of_ne _ h.1]; exact mul_pos (hΘpos _ _ h.1) h.2⟩)
        i j (hIrr.reachable i j)
  have hQΘ_rev : ProbabilityTheory.IsReversibleMeasure QΘ π := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; rfl
    · dsimp only [QΘ]
      rw [rowZeroProj_of_ne _ hij, rowZeroProj_of_ne _ (Ne.symm hij),
        Matrix.of_apply, Matrix.of_apply]
      calc π i * (Θ i j * Q i j) = Θ i j * (π i * Q i j) := by ring
        _ = Θ j i * (π j * Q j i) := by rw [hΘ.apply j i, hRev i j]
        _ = π j * (Θ j i * Q j i) := by ring
  have hK_eq : onsagerMatrix (edgeWeight π QΘ) (uniformMobility V) =
      onsagerMatrix (edgeWeight π Q) Θ := by
    ext i j; by_cases hij : i = j
    · subst hij
      rw [onsagerMatrix_diag, onsagerMatrix_diag]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hik : i ≠ k := (Finset.mem_erase.mp hk).1.symm
      simp only [QΘ, rowZeroProj_of_ne _ hik, edgeWeight_apply, uniformMobility_apply,
        Matrix.of_apply]
      ring
    · rw [onsagerMatrix_of_ne _ _ hij, onsagerMatrix_of_ne _ _ hij]
      simp only [QΘ, rowZeroProj_of_ne _ hij, edgeWeight_apply, uniformMobility_apply,
        Matrix.of_apply]
      ring
  have hpot_eq : pairKernelPotential (sqLogPairKernel 1) (edgeWeight π QΘ) π =
      conFisherInfo (edgeWeight π Q) Θ π := by
    ext q
    rw [pairKernelPotential_def, conFisherInfo_def]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij; simp
    · simp only [sqLogPairKernel_apply, edgeWeight_apply, QΘ, rowZeroProj_of_ne _ hij,
        Matrix.of_apply]
      ring
  have hsol_QΘ : IsAMCMCSol (edgeWeight π QΘ) (fun _ ↦ uniformMobility V) (fun _ _ _ ↦ 0)
      (gradConFisherInfo (edgeWeight π Q) Θ π) γ p ψ s := by
    rw [isAMCMCSol_iff] at hsol ⊢
    intro t ht i
    simpa [hK_eq] using hsol t ht i
  refine amcmc_uniform_positivity hs h0 ht_nn hπ hQΘ_irr hQΘ_rev
    (isBarrierPairKernel_sqLogPairKernel one_pos) hsol_QΘ hγ hp0
    (fun _ _ ↦ isSymm_uniformMobility) (fun _ _ _ _ _ ↦ by simp)
    (fun t _ _ i j _ ↦ by simpa using hasDerivAt_const t (1 : ℝ))
    fun t ht hp ↦ ?_
  rw [hpot_eq, hK_eq]
  exact hasDerivAt_conFisherInfo_along (isSymm_edgeWeight hRev) hΘ hπ.pos hp
    fun k ↦ ((isAMCMCSol_iff.mp hsol) t ht k).1

end FintypePositivity

/-! #### 2.3 Explicit `Fin 2` `Chi-squared` trajectory violating strict positivity -/

/-- Closed-form `Fin 2` witness (`main.tex` Table 2 row 1 and line 549): on the reversible
two-state Markov chain with uniform target $\pi = (\frac{1}{2}, \frac{1}{2})$, irreducible
generator $Q = \begin{bmatrix} -1 & 1 \\ 1 & -1 \end{bmatrix}$, positive damping $\gamma = 3$, and
strictly positive initial distribution $p(0) = (\frac{1}{2}, \frac{1}{2})$, there exists a global
`Chi-squared` damped Hamiltonian trajectory $(p, \psi)$ that becomes strictly negative
($p_0(\log 2) = -\frac{1}{2} < 0$). -/
theorem exists_chiSq_trajectory_neg :
    ∃ (π : Fin 2 → ℝ) (Q : Matrix (Fin 2) (Fin 2) ℝ) (p ψ : ℝ → Fin 2 → ℝ),
      IsPosProbDist π ∧ Q.IsIrreducibleGenerator ∧
        ProbabilityTheory.IsReversibleMeasure Q π ∧
        IsPosProbDist (p 0) ∧
        IsChiSqComponentODESol π Q (fun _ ↦ 3) p ψ Set.univ ∧
        IsAMCMCSol (edgeWeight π Q) (fun _ ↦ uniformMobility (Fin 2)) (fun _ _ _ ↦ 0)
          (gradChiSqDiv π) (fun _ ↦ 3) p ψ Set.univ ∧
        ∃ t > 0, p t 0 < 0 := by
  let π : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let Q : Matrix (Fin 2) (Fin 2) ℝ := ![![-1, 1], ![1, -1]]
  let p : ℝ → Fin 2 → ℝ := fun t ↦
    ![1 / 2 - 4 * (Real.exp (-t) - Real.exp (-2 * t)),
      1 / 2 + 4 * (Real.exp (-t) - Real.exp (-2 * t))]
  let ψ : ℝ → Fin 2 → ℝ := fun t ↦
    ![-4 * (2 * Real.exp (-2 * t) - Real.exp (-t)),
      4 * (2 * Real.exp (-2 * t) - Real.exp (-t))]
  have hπ : IsPosProbDist π := by
    refine isPosProbDist_of_pos_of_sum_eq_one (fun i ↦ ?_) ?_
    · fin_cases i <;> norm_num [π]
    · simp [Fin.sum_univ_two, π]; norm_num
  have hQ_gen : Q.IsMarkovGenerator := by
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp_all [Q]
    · fin_cases i <;> simp [Fin.sum_univ_two, Q]
  have hIrr : Q.IsIrreducibleGenerator := by
    refine ⟨hQ_gen, fun i j ↦ ?_⟩
    by_cases hij : i = j
    · subst hij; exact Relation.ReflTransGen.refl
    · refine Relation.ReflTransGen.single ⟨hij, ?_⟩
      fin_cases i <;> fin_cases j <;> simp_all [Q]
  have hRev : ProbabilityTheory.IsReversibleMeasure Q π := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [π, Q]
  have hp0 : IsPosProbDist (p 0) := by
    convert hπ using 1; ext i; fin_cases i <;> simp [p, π]
  have he1 : ∀ t, HasDerivAt (fun τ ↦ Real.exp (-τ)) (-Real.exp (-t)) t := fun t ↦
    ((hasDerivAt_neg t).exp).congr_deriv (by ring)
  have he2 : ∀ t, HasDerivAt (fun τ ↦ Real.exp (-2 * τ)) (-2 * Real.exp (-2 * t)) t := fun t ↦
    (((hasDerivAt_id' t).const_mul (-2)).exp).congr_deriv (by ring)
  have her0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have her1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  have hz0 : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
  have hz1 : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
  have hw01 : edgeWeight π Q 0 1 = 1 / 2 := by rw [edgeWeight_apply]; norm_num [π, Q]
  have hw10 : edgeWeight π Q 1 0 = 1 / 2 := by rw [edgeWeight_apply]; norm_num [π, Q]
  have hsol : IsChiSqComponentODESol π Q (fun _ ↦ 3) p ψ Set.univ := by
    refine fun t _ ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> dsimp only
      · have hd := (hasDerivAt_const t (1 / 2 : ℝ)).sub (((he1 t).sub (he2 t)).const_mul 4)
        refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ by
          dsimp only [p]; simp)).congr_deriv ?_
        simp only [hz0, her0, Finset.sum_singleton, hw01, hw10, ψ,
          Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      · have hd := (hasDerivAt_const t (1 / 2 : ℝ)).add (((he1 t).sub (he2 t)).const_mul 4)
        refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ by
          dsimp only [p]; simp)).congr_deriv ?_
        simp only [hz1, her1, Finset.sum_singleton, hw01, hw10, ψ,
          Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    · fin_cases i <;> dsimp only
      · have hd := (((he2 t).const_mul 2).sub (he1 t)).const_mul (-4)
        refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ by
          dsimp only [ψ]; simp)).congr_deriv ?_
        simp [π, p, ψ]; ring
      · have hd := (((he2 t).const_mul 2).sub (he1 t)).const_mul 4
        refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ by
          dsimp only [ψ]; simp)).congr_deriv ?_
        simp [π, p, ψ]; ring
  refine ⟨π, Q, p, ψ, hπ, hIrr, hRev, hp0, hsol,
    (isAMCMCSol_chiSq_iff_componentODESol π hQ_gen _ p ψ Set.univ).mpr hsol,
    Real.log 2, Real.log_pos (by norm_num), ?_⟩
  have hexp1 : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hexp2 : Real.exp (-2 * Real.log 2) = 1 / 4 := by
    rw [show (-2 * Real.log 2 : ℝ) = (-Real.log 2) + (-Real.log 2) by ring, Real.exp_add, hexp1]
    norm_num
  simp only [p, Matrix.cons_val_zero]
  rw [hexp1, hexp2]; norm_num

end PositivityAndBarrierKernels

end Papers.arxiv_2505_12599
