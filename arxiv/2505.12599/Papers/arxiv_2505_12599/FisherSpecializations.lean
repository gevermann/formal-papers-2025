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

public import Papers.arxiv_2505_12599.AcceleratedDynamics

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Concrete Damped Hamiltonian Specializations and Uniqueness of Fisher Equilibria

This module formalizes under standard Lean axioms Sections 3.1–3.4 and Appendix E
(lines 1521–1541) of `arXiv:2505.12599v3`: the concrete `Chi-squared`, `KL`, `log-Fisher`, and
`con-Fisher` damped Hamiltonian dynamics on finite state spaces, coordinate partial derivatives and
chain-rule differentiation along trajectories, Hamiltonian energy dissipation and monotonicity, and
uniqueness of the critical and stationary points of the relative Fisher information on the positive
simplex.

## Main declarations

* **Section 3.1 (`Chi-squared`) & Section 3.2 (`KL`) specializations**:
  `uniformMobility`, `isSymm_uniformMobility`, `stateMobility_chiSqGenerator`,
  `chiSqDiv_eq_fDivergence_chiSqGenerator`, `onsagerMatrix_edgeWeight_uniformMobility`,
  `isAMCMCSol_chiSq_iff_componentODESol`, `isAMCMCSol_chiSq_iff_blockODESol`,
  `dLogMeanMobility`, `discreteKLDiv_eq_fDivergence_klGenerator`,
  `discreteKLDiv_nonneg_of_isProbDist`, `discreteKLDiv_eq_zero_iff_of_isProbDist`,
  `hasDerivAt_discreteKLDiv_coord`, `hasDerivAt_stateMobility_klGenerator_coord`,
  `isAMCMCSol_kl_iff`, `isAMCMCSol_kl_gauge_shift`.
* **Section 3.3 (`log-Fisher`) and Lemma 4**:
  `logFisherInfo_nonneg`, `logFisherInfo_eq_zero_iff_ratio_const`, `logFisherInfo_eq_zero_iff`,
  `hasDerivAt_logFisherInfo_coord_general`, `gradLogFisherInfo_eq_sum_sub`,
  `hasDerivAt_logFisherInfo_coord`, `gradLogFisherInfo_eq_const_iff`,
  `gradLogFisherInfo_eq_zero_iff`, `logFisherInfo_critical_point_iff`,
  `logFisher_stationary_point_unique`, `isAMCMCSol_logFisher_iff`,
  `hasDerivAt_stateMobility_klGenerator_along`, `hasDerivAt_logFisherInfo_along`,
  `hasDerivAt_graphHamiltonian_logFisher`, `antitoneOn_graphHamiltonian_logFisher`.
* **Section 3.4 (`con-Fisher`)**:
  `conFisherInfo_nonneg`, `conFisherInfo_eq_zero_iff`, `hasDerivAt_conFisherInfo_coord`,
  `gradConFisherInfo_eq_const_iff`, `gradConFisherInfo_eq_zero_iff`, `isAMCMCSol_conFisher_iff`,
  `hasDerivAt_conFisherInfo_along`, `hasDerivAt_graphHamiltonian_conFisher`,
  `antitoneOn_graphHamiltonian_conFisher`.

## Source correspondence

`main.tex` (`arXiv:2505.12599v3`):
* Sections 3.1–3.4 (Lemma 4, lines 444–531).
* Appendix E (proof of Lemma 4, lines 1521–1541).

## Formalization Notes

* **KL gradient gauge shift (`main.tex` lines 485–495)**: The ambient Euclidean partial derivative
  of $\mathrm{D}_{\mathrm{KL}}(p\|\pi)$ is $\log(p_i/\pi_i) + 1$ (`gradKlDiv`), whereas Eq. (30)
  writes $\log(p_i/\pi_i)$ (`gradNormalizedKlDiv`); since $\mathbbm{1} \in \ker(\mathbb{K}(p))$,
  the spatially constant $+1$ offset is absorbed by the momentum gauge transformation proved in
  `isAMCMCSol_kl_gauge_shift`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2505_12599

/-! ### 1. Concrete damped Hamiltonian specializations and uniqueness of Fisher equilibria -/

section SpecializationsAndUniqueness
variable {V : Type*}

/-- Constant all-ones mobility matrix $\Theta_{ij} = 1$ for uniform activation. -/
@[nolint defsWithUnderscore]
def uniformMobility (V : Type*) : Matrix V V ℝ :=
  Matrix.of fun _ _ ↦ 1

/-- Definitional expansion of `uniformMobility`. -/
lemma uniformMobility_def (V : Type*) :
    uniformMobility V = Matrix.of fun _ _ ↦ 1 := by rfl

/-- Entrywise evaluation of `uniformMobility`. -/
@[simp, grind =] lemma uniformMobility_apply (i j : V) :
    uniformMobility V i j = 1 := by rfl

/-- Symmetry of `uniformMobility`. -/
theorem isSymm_uniformMobility : (uniformMobility V).IsSymm := by
  ext i j; simp

/-- `stateMobility chiSqGenerator π p` equals `uniformMobility V` for every $\pi$ and $p$. -/
@[simp, grind =] theorem stateMobility_chiSqGenerator (π p : V → ℝ) :
    stateMobility chiSqGenerator π p = uniformMobility V := by
  ext i j; simp [stateMobility_apply, mobility_chiSqGenerator]

/-- Coordinate partial derivative tensor $\partial_{p_i}\Theta_{ij}(p) =
\partial_1\theta_{\mathrm{KL}}(p_i/\pi_i, p_j/\pi_j) / \pi_i$ of logarithmic-mean mobility. -/
@[nolint defsWithUnderscore]
noncomputable def dLogMeanMobility (π p : V → ℝ) (i j : V) : ℝ :=
  logMeanPartialLeft (p i / π i) (p j / π j) / π i

/-- Definitional expansion of `dLogMeanMobility`. -/
lemma dLogMeanMobility_def (π p : V → ℝ) (i j : V) :
    dLogMeanMobility π p i j = logMeanPartialLeft (p i / π i) (p j / π j) / π i := by rfl

/-- Entrywise evaluation of `dLogMeanMobility`. -/
@[simp, grind =] lemma dLogMeanMobility_apply (π p : V → ℝ) (i j : V) :
    dLogMeanMobility π p i j = logMeanPartialLeft (p i / π i) (p j / π j) / π i := by rfl

section FintypeSpecializations
variable [Fintype V]

/-- Agreement between `chiSqDiv π p` and `fDivergence chiSqGenerator π p` for $\pi > 0$. -/
theorem chiSqDiv_eq_fDivergence_chiSqGenerator {π : V → ℝ} (hπ : ∀ i, 0 < π i) (p : V → ℝ) :
    chiSqDiv π p = fDivergence chiSqGenerator π p :=
  (fDivergence_chiSqGenerator hπ p).symm

/-- For any Markov generator $Q$, the Onsager matrix with `uniformMobility V` equals
`chiSqOnsager π Q = -edgeWeight π Q`. -/
theorem onsagerMatrix_edgeWeight_uniformMobility (π : V → ℝ) {Q : Matrix V V ℝ}
    (hQ : Q.IsMarkovGenerator) :
    onsagerMatrix (edgeWeight π Q) (uniformMobility V) = chiSqOnsager π Q := by
  have hm : (Matrix.of fun i j ↦ edgeWeight π Q i j * uniformMobility V i j) = edgeWeight π Q := by
    ext i j; simp
  rw [onsagerMatrix_def, hm, rowZeroProj_eq_self_iff.mpr (edgeWeight_row_sum π hQ),
    chiSqOnsager_def]

/-- Exact equivalence between the general `IsAMCMCSol` specialization for `Chi-squared` and
`IsChiSqComponentODESol`. -/
theorem isAMCMCSol_chiSq_iff_componentODESol [DecidableEq V] (π : V → ℝ) {Q : Matrix V V ℝ}
    (hQ : Q.IsMarkovGenerator) (γ : ℝ → ℝ) (p ψ : ℝ → V → ℝ) (s : Set ℝ) :
    IsAMCMCSol (edgeWeight π Q) (fun _ ↦ uniformMobility V) (fun _ _ _ ↦ 0)
      (gradChiSqDiv π) γ p ψ s ↔ IsChiSqComponentODESol π Q γ p ψ s := by
  rw [isAMCMCSol_iff]
  refine ⟨fun h t ht ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩, fun h t ht i ↦ ⟨?_, ?_⟩⟩
  · simpa only [onsagerMatrix_edgeWeight_uniformMobility π hQ,
      vecMul_chiSqOnsager_apply_eq_flux π hQ (ψ t) i] using (h t ht i).1
  · convert (h t ht i).2 using 1
    simp [gradChiSqDiv_apply]; ring
  · simpa only [onsagerMatrix_edgeWeight_uniformMobility π hQ,
      vecMul_chiSqOnsager_apply_eq_flux π hQ (ψ t) i] using (h t ht).1 i
  · convert (h t ht).2 i using 1
    simp [gradChiSqDiv_apply]; ring

/-- Exact equivalence between the general `IsAMCMCSol` specialization for `Chi-squared` and the
$2|V| \times 2|V|$ affine-linear block matrix ODE `IsChiSqBlockODESol`. -/
theorem isAMCMCSol_chiSq_iff_blockODESol [DecidableEq V] (π : V → ℝ) {Q : Matrix V V ℝ}
    (hQ : Q.IsMarkovGenerator) (γ : ℝ → ℝ) (p ψ : ℝ → V → ℝ) (s : Set ℝ) :
    IsAMCMCSol (edgeWeight π Q) (fun _ ↦ uniformMobility V) (fun _ _ _ ↦ 0)
      (gradChiSqDiv π) γ p ψ s ↔ IsChiSqBlockODESol π Q γ p ψ s :=
  (isAMCMCSol_chiSq_iff_componentODESol π hQ γ p ψ s).trans
    (isChiSqComponentODESol_iff_blockODESol π hQ γ p ψ s)

/-- Agreement between `InformationTheory.discreteKLDiv p π` and `fDivergence klGenerator π p` for
$\pi > 0$. -/
theorem discreteKLDiv_eq_fDivergence_klGenerator {π : V → ℝ} (hπ : ∀ i, 0 < π i) (p : V → ℝ) :
    InformationTheory.discreteKLDiv p π = fDivergence klGenerator π p := by
  rw [InformationTheory.discreteKLDiv_eq_sum, fDivergence_klGenerator hπ]

/-- Nonnegativity `0 ≤ discreteKLDiv p π` for $p \in \mathbb{P}(V)$ and strictly positive target
$\pi$. -/
theorem discreteKLDiv_nonneg_of_isProbDist {π p : V → ℝ} (hπ : IsPosProbDist π)
    (hp : ProbabilityTheory.IsProbDist p) :
    0 ≤ InformationTheory.discreteKLDiv p π := by
  rw [discreteKLDiv_eq_fDivergence_klGenerator hπ.pos]
  exact fDivergence_nonneg isEntropyGenerator_klGenerator hπ hp

/-- Strict definiteness `discreteKLDiv p π = 0 ↔ p = π` on $\mathbb{P}(V)$ for strictly positive
target $\pi$. -/
theorem discreteKLDiv_eq_zero_iff_of_isProbDist {π p : V → ℝ} (hπ : IsPosProbDist π)
    (hp : ProbabilityTheory.IsProbDist p) :
    InformationTheory.discreteKLDiv p π = 0 ↔ p = π := by
  rw [discreteKLDiv_eq_fDivergence_klGenerator hπ.pos]
  exact fDivergence_eq_zero_iff isEntropyGenerator_klGenerator hπ hp

/-- Coordinate partial derivative of `InformationTheory.discreteKLDiv` along state $i$ at
$p_i > 0$, $\pi_i > 0$. -/
theorem hasDerivAt_discreteKLDiv_coord [DecidableEq V] {π p : V → ℝ} {i : V}
    (hπi : 0 < π i) (hpi : 0 < p i) :
    HasDerivAt (fun u ↦ InformationTheory.discreteKLDiv (Function.update p i u) π)
      (gradKlDiv π p i) (p i) := by
  have heq : (fun u ↦ InformationTheory.discreteKLDiv (Function.update p i u) π) =
      fun u ↦ u * Real.log (u / π i) +
        ∑ j ∈ Finset.univ.erase i, p j * Real.log (p j / π j) := by
    ext u
    rw [InformationTheory.discreteKLDiv_eq_sum,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [heq]
  have hd_div : HasDerivAt (fun u ↦ u / π i) (1 / π i) (p i) :=
    (hasDerivAt_id' (p i)).div_const (π i)
  have hd_log : HasDerivAt (fun u ↦ Real.log (u / π i)) ((1 / π i) / (p i / π i)) (p i) :=
    hd_div.log (div_pos hpi hπi).ne'
  have hd_prod : HasDerivAt (fun u ↦ u * Real.log (u / π i)) (gradKlDiv π p i) (p i) := by
    have hd := ((hasDerivAt_id' (p i)).mul hd_log).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
    convert hd using 1
    rw [gradKlDiv_apply]
    have hπne : π i ≠ 0 := hπi.ne'; have hpne : p i ≠ 0 := hpi.ne'
    field_simp [hπne, hpne]
  simpa using hd_prod.add_const (∑ j ∈ Finset.univ.erase i, p j * Real.log (p j / π j))

omit [Fintype V] in
/-- Coordinate partial derivative of `stateMobility klGenerator π` at $i \ne j$ for positive
coordinates. -/
theorem hasDerivAt_stateMobility_klGenerator_coord [DecidableEq V] {π p : V → ℝ} {i j : V}
    (hij : i ≠ j) (hπi : 0 < π i) (hπj : 0 < π j) (hpi : 0 < p i) (hpj : 0 < p j) :
    HasDerivAt (fun u ↦ stateMobility klGenerator π (Function.update p i u) i j)
      (dLogMeanMobility π p i j) (p i) := by
  have hev : (fun u ↦ stateMobility klGenerator π (Function.update p i u) i j) =ᶠ[nhds (p i)]
      fun u ↦ Real.logMean (Function.update p i u i / π i)
        (Function.update p i u j / π j) := by
    filter_upwards [isOpen_Ioi.mem_nhds hpi] with u hu
    rw [stateMobility_apply, Function.update_self, Function.update_of_ne hij.symm,
      mobility_klGenerator (div_pos hu hπi) (div_pos hpj hπj)]
  rw [dLogMeanMobility_apply]
  exact (hasDerivAt_logMean_coord hij hπi hπj hpi hpj).congr_of_eventuallyEq hev

/-- Explicit coordinatewise characterization of the `KL` damped Hamiltonian ODE system. -/
theorem isAMCMCSol_kl_iff [DecidableEq V] {π : V → ℝ} {Q : Matrix V V ℝ}
    (hπ : ∀ i, 0 < π i) (hRev : ProbabilityTheory.IsReversibleMeasure Q π)
    {γ : ℝ → ℝ} {p ψ : ℝ → V → ℝ} {s : Set ℝ} (hp : ∀ t ∈ s, ∀ i, 0 < p t i) :
    IsAMCMCSol (edgeWeight π Q) (stateMobility klGenerator π) (dLogMeanMobility π)
      (gradNormalizedKlDiv π) γ p ψ s ↔
      ∀ t ∈ s, ∀ i : V,
        HasDerivAt (fun τ ↦ p τ i)
          (∑ j ∈ Finset.univ.erase i,
            π i * Q i j * Real.logMean (p t i / π i) (p t j / π j) * (ψ t i - ψ t j)) t ∧
        HasDerivAt (fun τ ↦ ψ τ i)
          (-γ t * ψ t i - Real.log (p t i / π i) -
            (1 / 2 : ℝ) * ∑ j ∈ Finset.univ.erase i,
              Q i j * logMeanPartialLeft (p t i / π i) (p t j / π j) * (ψ t i - ψ t j) ^ 2) t := by
  rw [isAMCMCSol_iff_flux (isSymm_edgeWeight hRev) (fun t _ ↦ isSymm_stateMobility _ _ _)]
  refine forall₂_congr fun t ht ↦ forall_congr' fun i ↦ ?_
  have hp_eq : (∑ j ∈ Finset.univ.erase i,
        edgeWeight π Q i j * stateMobility klGenerator π (p t) i j * (ψ t i - ψ t j)) =
      ∑ j ∈ Finset.univ.erase i,
        π i * Q i j * Real.logMean (p t i / π i) (p t j / π j) * (ψ t i - ψ t j) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [edgeWeight_apply, stateMobility_apply,
        mobility_klGenerator (div_pos (hp t ht i) (hπ i)) (div_pos (hp t ht j) (hπ j))]
  have hψ_eq : -γ t * ψ t i - (1 / 2 : ℝ) *
        (∑ j ∈ Finset.univ.erase i,
          edgeWeight π Q i j * dLogMeanMobility π (p t) i j * (ψ t i - ψ t j) ^ 2) -
        gradNormalizedKlDiv π (p t) i =
      -γ t * ψ t i - Real.log (p t i / π i) -
        (1 / 2 : ℝ) * ∑ j ∈ Finset.univ.erase i,
          Q i j * logMeanPartialLeft (p t i / π i) (p t j / π j) * (ψ t i - ψ t j) ^ 2 := by
    rw [gradNormalizedKlDiv_apply]
    have hsum : (∑ j ∈ Finset.univ.erase i,
          edgeWeight π Q i j * dLogMeanMobility π (p t) i j * (ψ t i - ψ t j) ^ 2) =
        ∑ j ∈ Finset.univ.erase i,
          Q i j * logMeanPartialLeft (p t i / π i) (p t j / π j) * (ψ t i - ψ t j) ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [edgeWeight_apply, dLogMeanMobility_apply]
        have hne : π i ≠ 0 := (hπ i).ne'
        field_simp [hne]
    rw [hsum]; ring
  rw [hp_eq, hψ_eq]

/-- Gauge equivalence of the `KL` ODE between `gradNormalizedKlDiv` ($\log(p_i/\pi_i)$) and
`gradKlDiv` ($\log(p_i/\pi_i) + 1$) along $\dot{c}(t) = -\gamma(t)c(t) - 1$. -/
theorem isAMCMCSol_kl_gauge_shift [DecidableEq V] {π : V → ℝ} {Q : Matrix V V ℝ}
    (hRev : ProbabilityTheory.IsReversibleMeasure Q π) {γ c : ℝ → ℝ}
    {p ψ : ℝ → V → ℝ} {s : Set ℝ} (hc : ∀ t ∈ s, HasDerivAt c (-γ t * c t - 1) t) :
    IsAMCMCSol (edgeWeight π Q) (stateMobility klGenerator π) (dLogMeanMobility π)
      (gradNormalizedKlDiv π) γ p ψ s ↔
      IsAMCMCSol (edgeWeight π Q) (stateMobility klGenerator π) (dLogMeanMobility π)
        (gradKlDiv π) γ p (fun t i ↦ ψ t i + c t) s :=
  isAMCMCSol_gauge_shift (isSymm_edgeWeight hRev) (fun _ _ ↦ isSymm_stateMobility _ _ _)
    (fun _ _ i ↦ by simp [gradKlDiv_apply, gradNormalizedKlDiv_apply]) hc

/-! #### 1.3 Relative Fisher information (`log-Fisher`) and Lemma 4 -/

private lemma sub_log_mul_sub_nonneg {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 ≤ (Real.log x - Real.log y) * (x - y) := by
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · exact mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr (Real.log_le_log hx hlt.le)) (sub_nonpos.mpr hlt.le)
  · simp
  · exact mul_nonneg (sub_nonneg.mpr (Real.log_le_log hy hgt.le)) (sub_nonneg.mpr hgt.le)

private lemma sub_log_mul_sub_eq_zero_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (Real.log x - Real.log y) * (x - y) = 0 ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; simp⟩
  rcases mul_eq_zero.mp h with hlog | hsub
  · exact Real.log_injOn_pos hx hy (sub_eq_zero.mp hlog)
  · exact sub_eq_zero.mp hsub

/-- Nonnegativity `0 ≤ logFisherInfo ω π p` whenever $\omega$ has nonnegative off-diagonal entries
and $\pi, p > 0$. -/
theorem logFisherInfo_nonneg {ω : Matrix V V ℝ} {π p : V → ℝ}
    (hω : ∀ i j, i ≠ j → 0 ≤ ω i j) (hπ : ∀ i, 0 < π i) (hp : ∀ i, 0 < p i) :
    0 ≤ logFisherInfo ω π p := by
  rw [logFisherInfo_def]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
  by_cases hij : i = j
  · subst hij; simp
  · rw [mul_assoc]
    exact mul_nonneg (hω i j hij)
      (sub_log_mul_sub_nonneg (div_pos (hp i) (hπ i)) (div_pos (hp j) (hπ j)))

omit [Fintype V] in
private lemma ratio_eq_of_reflTransGen {r : V → V → Prop} {x : V → ℝ}
    (hstep : ∀ a b : V, r a b → x a = x b) {i j : V} (ht : Relation.ReflTransGen r i j) :
    x i = x j := by
  induction ht with
  | refl => rfl
  | tail _ hbc ih => exact ih.trans (hstep _ _ hbc)

/-- Proportionality characterization: for $\pi, p > 0$ and an irreducible Markov generator $Q$,
`logFisherInfo (edgeWeight π Q) π p = 0` iff $p_i / \pi_i$ is constant across $V$. -/
theorem logFisherInfo_eq_zero_iff_ratio_const {π p : V → ℝ} {Q : Matrix V V ℝ}
    (hπ : ∀ i, 0 < π i) (hIrr : Q.IsIrreducibleGenerator) (hp : ∀ i, 0 < p i) :
    logFisherInfo (edgeWeight π Q) π p = 0 ↔ ∃ c : ℝ, ∀ i, p i / π i = c := by
  refine ⟨fun h0 ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · rw [logFisherInfo_def, mul_eq_zero, or_iff_right (by norm_num : (1 / 4 : ℝ) ≠ 0)] at h0
    have hnn : ∀ i j : V, 0 ≤ edgeWeight π Q i j *
        (Real.log (p i / π i) - Real.log (p j / π j)) * (p i / π i - p j / π j) := fun i j ↦ by
      by_cases hij : i = j
      · subst hij; simp
      · rw [edgeWeight_apply, mul_assoc]
        exact mul_nonneg (mul_nonneg (hπ i).le (hIrr.isMarkovGenerator.offDiag hij))
          (sub_log_mul_sub_nonneg (div_pos (hp i) (hπ i)) (div_pos (hp j) (hπ j)))
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ hnn i j).mp h0
    have hstep : ∀ a b : V, a ≠ b ∧ 0 < Q a b → p a / π a = p b / π b := fun a b ⟨_, hQ⟩ ↦ by
      have hab0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hnn a j).mp
        (hrow a (Finset.mem_univ a)) b (Finset.mem_univ b)
      rw [edgeWeight_apply, mul_assoc, mul_eq_zero, or_iff_right (mul_pos (hπ a) hQ).ne'] at hab0
      exact (sub_log_mul_sub_eq_zero_iff (div_pos (hp a) (hπ a)) (div_pos (hp b) (hπ b))).mp hab0
    cases isEmpty_or_nonempty V
    · exact ⟨1, fun i ↦ isEmptyElim i⟩
    · obtain ⟨i₀⟩ := ‹Nonempty V›
      exact ⟨p i₀ / π i₀, fun i ↦ (ratio_eq_of_reflTransGen hstep (hIrr.reachable i₀ i)).symm⟩
  · rw [logFisherInfo_def]; simp [hc]

/-- On `IsPosProbDist`, `logFisherInfo (edgeWeight π Q) π p = 0` iff $p = \pi$. -/
theorem logFisherInfo_eq_zero_iff {π p : V → ℝ} {Q : Matrix V V ℝ}
    (hπ : IsPosProbDist π) (hIrr : Q.IsIrreducibleGenerator) (hp : IsPosProbDist p) :
    logFisherInfo (edgeWeight π Q) π p = 0 ↔ p = π := by
  rw [logFisherInfo_eq_zero_iff_ratio_const hπ.pos hIrr hp.pos]
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun h ↦ ⟨1, fun i ↦ by rw [h, div_self (hπ.pos i).ne']⟩⟩
  have hpi : ∀ i, p i = c * π i := fun i ↦ (div_eq_iff (hπ.pos i).ne').mp (hc i)
  have hsum : 1 = c := by
    calc 1 = ∑ i, p i := hp.sum_eq_one.symm
      _ = ∑ i, c * π i := Finset.sum_congr rfl fun i _ ↦ hpi i
      _ = c * ∑ i, π i := (Finset.mul_sum ..).symm
      _ = c := by rw [hπ.sum_eq_one, mul_one]
  ext i; rw [hpi i, ← hsum, one_mul]

/-- Coordinate partial derivative of `logFisherInfo` for an arbitrary weight matrix $\omega$:
$\partial_{p_i}\mathrm{I}(p \| \pi) = \frac{1}{4}\sum_{j \ne i}(\omega_{ij} + \omega_{ji})
\bigl[\pi_i^{-1}(\log\frac{p_i}{\pi_i} - \log\frac{p_j}{\pi_j}) +
p_i^{-1}(\frac{p_i}{\pi_i} - \frac{p_j}{\pi_j})\bigr]$. -/
theorem hasDerivAt_logFisherInfo_coord_general [DecidableEq V] (ω : Matrix V V ℝ)
    {π p : V → ℝ} (hπ : ∀ j, 0 < π j) (hp : ∀ j, 0 < p j) (i : V) :
    HasDerivAt (fun u ↦ logFisherInfo ω π (Function.update p i u))
      ((1 / 4 : ℝ) * ∑ j ∈ Finset.univ.erase i, (ω i j + ω j i) *
        ((π i)⁻¹ * (Real.log (p i / π i) - Real.log (p j / π j)) +
          (p i)⁻¹ * (p i / π i - p j / π j))) (p i) := by
  have hdecomp : (fun u ↦ logFisherInfo ω π (Function.update p i u)) =
      fun u ↦ (1 / 4 : ℝ) * ((∑ j ∈ Finset.univ.erase i, (ω i j + ω j i) *
        ((Real.log (u / π i) - Real.log (p j / π j)) * (u / π i - p j / π j))) +
        ∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i,
          ω a b * (Real.log (p a / π a) - Real.log (p b / π b)) * (p a / π a - p b / π b)) := by
    ext u; rw [logFisherInfo_def]; congr 1
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have hrow_i : (∑ b, ω i b *
          (Real.log (Function.update p i u i / π i) - Real.log (Function.update p i u b / π b)) *
          (Function.update p i u i / π i - Function.update p i u b / π b)) =
        ∑ j ∈ Finset.univ.erase i, ω i j *
          ((Real.log (u / π i) - Real.log (p j / π j)) * (u / π i - p j / π j)) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
      simp only [sub_self, mul_zero, zero_add]
      exact Finset.sum_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj), mul_assoc]
    have hrows_ne : (∑ a ∈ Finset.univ.erase i, ∑ b, ω a b *
          (Real.log (Function.update p i u a / π a) - Real.log (Function.update p i u b / π b)) *
          (Function.update p i u a / π a - Function.update p i u b / π b)) =
        (∑ a ∈ Finset.univ.erase i, ω a i *
          ((Real.log (u / π i) - Real.log (p a / π a)) * (u / π i - p a / π a))) +
        ∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i,
          ω a b * (Real.log (p a / π a) - Real.log (p b / π b)) * (p a / π a - p b / π b) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hai : a ≠ i := Finset.ne_of_mem_erase ha
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_of_ne hai,
        Function.update_self]
      congr 1; · ring
      · exact Finset.sum_congr rfl fun b hb ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hb)]
    rw [hrow_i, hrows_ne, ← add_assoc, ← Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hdecomp]
  have hterm : ∀ j ∈ Finset.univ.erase i, HasDerivAt
      (fun u ↦ (ω i j + ω j i) *
        ((Real.log (u / π i) - Real.log (p j / π j)) * (u / π i - p j / π j)))
      ((ω i j + ω j i) * ((π i)⁻¹ * (Real.log (p i / π i) - Real.log (p j / π j)) +
        (p i)⁻¹ * (p i / π i - p j / π j))) (p i) := fun j _ ↦ by
    have hd_div : HasDerivAt (fun u ↦ u / π i) (π i)⁻¹ (p i) := by
      simpa [one_div] using (hasDerivAt_id' (p i)).div_const (π i)
    have hd_log : HasDerivAt (fun u ↦ Real.log (u / π i) - Real.log (p j / π j))
        (p i)⁻¹ (p i) := by
      convert (hd_div.log (div_pos (hp i) (hπ i)).ne').sub_const (Real.log (p j / π j)) using 1
      have hπne := (hπ i).ne'; have hpne := (hp i).ne'
      field_simp [hπne, hpne]
    have hd_mul := ((hd_log.mul (hd_div.sub_const (p j / π j))).const_mul (ω i j + ω j i))
      |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    convert hd_mul using 1
    ring
  simpa using ((HasDerivAt.fun_sum hterm).add_const _).const_mul (1 / 4 : ℝ)

/-- Algebraic identity equating the ratio form `gradLogFisherInfo` and the difference form of the
relative Fisher partial derivative for $\pi, p > 0$. -/
theorem gradLogFisherInfo_eq_sum_sub [DecidableEq V] (ω : Matrix V V ℝ) {π p : V → ℝ}
    (hπ : ∀ j, 0 < π j) (hp : ∀ j, 0 < p j) (i : V) :
    gradLogFisherInfo ω π p i =
      (1 / 2 : ℝ) * ∑ j ∈ Finset.univ.erase i, ω i j *
        ((π i)⁻¹ * (Real.log (p i / π i) - Real.log (p j / π j)) +
          (p i)⁻¹ * (p i / π i - p j / π j)) := by
  rw [gradLogFisherInfo_apply, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hratio : (π j * p i) / (π i * p j) = (p i / π i) / (p j / π j) := by
    have hπi := (hπ i).ne'; have hπj := (hπ j).ne'; have hpj := (hp j).ne'
    field_simp [hπi, hπj, hpj]
  rw [hratio, Real.log_div (div_pos (hp i) (hπ i)).ne' (div_pos (hp j) (hπ j)).ne']
  have hπi := (hπ i).ne'; have hπj := (hπ j).ne'; have hpi := (hp i).ne'; have hpj := (hp j).ne'
  field_simp [hπi, hπj, hpi, hpj]; ring

/-- Coordinate partial derivative of `logFisherInfo` for symmetric $\omega$ equals
`gradLogFisherInfo ω π p i`. -/
theorem hasDerivAt_logFisherInfo_coord [DecidableEq V] {ω : Matrix V V ℝ} (hω : ω.IsSymm)
    {π p : V → ℝ} (hπ : ∀ j, 0 < π j) (hp : ∀ j, 0 < p j) (i : V) :
    HasDerivAt (fun u ↦ logFisherInfo ω π (Function.update p i u))
      (gradLogFisherInfo ω π p i) (p i) := by
  convert hasDerivAt_logFisherInfo_coord_general ω hπ hp i using 1
  rw [gradLogFisherInfo_eq_sum_sub ω hπ hp i, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hω.apply j i]; ring

private lemma eq_of_weighted_ratio_diff_const [DecidableEq V] {W : Matrix V V ℝ} {π p : V → ℝ}
    (hW_nn : ∀ i j, i ≠ j → 0 ≤ W i j)
    (hW_conn : ∀ i j, Relation.ReflTransGen (fun a b ↦ a ≠ b ∧ 0 < W a b) i j)
    (hπ : IsPosProbDist π) (hp : IsPosProbDist p) {φ : V → V → ℝ}
    (hφ_pos : ∀ i j, p j / π j < p i / π i → 0 < φ i j)
    (hφ_neg : ∀ i j, p i / π i < p j / π j → φ i j < 0)
    (hφ_diag : ∀ i j, p i / π i = p j / π j → φ i j = 0)
    {scale : V → ℝ} (hscale : ∀ i, 0 < scale i) {c : ℝ}
    (hconst : ∀ i, scale i * (∑ j ∈ Finset.univ.erase i, W i j * φ i j) = c) :
    p = π := by
  let _ : Nonempty V := hπ.nonempty
  obtain ⟨i₁, _, hi₁_max⟩ :=
    Finset.exists_max_image Finset.univ (fun j ↦ p j / π j) Finset.univ_nonempty
  obtain ⟨i₀, _, hi₀_min⟩ :=
    Finset.exists_min_image Finset.univ (fun j ↦ p j / π j) Finset.univ_nonempty
  have hmax_nn : ∀ a : V, (∀ j, p j / π j ≤ p a / π a) →
      ∀ j ∈ Finset.univ.erase a, 0 ≤ W a j * φ a j := fun a ha j hj ↦ by
    have haj : a ≠ j := (Finset.ne_of_mem_erase hj).symm
    rcases lt_or_eq_of_le (ha j) with hlt | heq
    · exact mul_nonneg (hW_nn a j haj) (hφ_pos a j hlt).le
    · rw [hφ_diag a j heq.symm, mul_zero]
  have hc_nonneg : 0 ≤ c := by
    rw [← hconst i₁]
    exact mul_nonneg (hscale i₁).le
      (Finset.sum_nonneg (hmax_nn i₁ fun j ↦ hi₁_max j (Finset.mem_univ j)))
  have hc_nonpos : c ≤ 0 := by
    rw [← hconst i₀]
    refine mul_nonpos_of_nonneg_of_nonpos (hscale i₀).le (Finset.sum_nonpos fun j hj ↦ ?_)
    have hi₀j : i₀ ≠ j := (Finset.ne_of_mem_erase hj).symm
    rcases lt_or_eq_of_le (hi₀_min j (Finset.mem_univ j)) with hlt | heq
    · exact mul_nonpos_of_nonneg_of_nonpos (hW_nn i₀ j hi₀j) (hφ_neg i₀ j hlt).le
    · rw [hφ_diag i₀ j heq, mul_zero]
  have hc0 : c = 0 := le_antisymm hc_nonpos hc_nonneg
  have hstep : ∀ {a b : V}, p a / π a = p i₁ / π i₁ → a ≠ b → 0 < W a b →
      p b / π b = p i₁ / π i₁ := fun {a b} ha hab hWab ↦ by
    have ha_max : ∀ j, p j / π j ≤ p a / π a := fun j ↦ ha ▸ hi₁_max j (Finset.mem_univ j)
    have hsum0 : ∑ j ∈ Finset.univ.erase a, W a j * φ a j = 0 := by
      have h := hconst a
      rw [hc0, mul_eq_zero, or_iff_right (hscale a).ne'] at h; exact h
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg (hmax_nn a ha_max)).mp hsum0 b
      (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)
    rw [mul_eq_zero, or_iff_right hWab.ne'] at hterm0
    rcases lt_or_eq_of_le (ha_max b) with hlt | heq
    · exact absurd hterm0 (hφ_pos a b hlt).ne'
    · exact heq.trans ha
  have hreach : ∀ {b : V}, Relation.ReflTransGen (fun x y ↦ x ≠ y ∧ 0 < W x y) i₁ b →
      p b / π b = p i₁ / π i₁ := fun ht ↦ by
    induction ht with
    | refl => rfl
    | tail _ hbc ih => exact hstep ih hbc.1 hbc.2
  have hall : ∀ j : V, p j / π j = p i₁ / π i₁ := fun j ↦ hreach (hW_conn i₁ j)
  have hpi : ∀ j, p j = (p i₁ / π i₁) * π j := fun j ↦
    (div_eq_iff (hπ.pos j).ne').mp (hall j)
  have hratio1 : p i₁ / π i₁ = 1 := by
    calc p i₁ / π i₁ = (p i₁ / π i₁) * ∑ j, π j := by rw [hπ.sum_eq_one, mul_one]
      _ = ∑ j, p j := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ (hpi j).symm
      _ = 1 := hp.sum_eq_one
  ext j; rw [hpi j, hratio1, one_mul]

/-- Constant-gradient characterization for `gradLogFisherInfo`: on $\mathbb{P}_+(V)$ with
irreducible $Q$, `gradLogFisherInfo (edgeWeight π Q) π p` is spatially constant iff $p = \pi$. -/
theorem gradLogFisherInfo_eq_const_iff [DecidableEq V] {π p : V → ℝ} {Q : Matrix V V ℝ}
    (hπ : IsPosProbDist π) (hIrr : Q.IsIrreducibleGenerator) (hp : IsPosProbDist p) :
    (∃ c : ℝ, ∀ i, gradLogFisherInfo (edgeWeight π Q) π p i = c) ↔ p = π := by
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun h ↦ ⟨0, fun i ↦ ?_⟩⟩
  · refine eq_of_weighted_ratio_diff_const
      (W := edgeWeight π Q)
      (fun i j hij ↦ by
        rw [edgeWeight_apply]
        exact mul_nonneg (hπ.nonneg i) (hIrr.isMarkovGenerator.offDiag hij))
      (fun i j ↦ Relation.ReflTransGen.mono
        (fun a b h ↦ ⟨h.1, by rw [edgeWeight_apply]; exact mul_pos (hπ.pos a) h.2⟩)
        i j (hIrr.reachable i j))
      hπ hp
      (φ := fun i j ↦ (π i)⁻¹ * (Real.log (p i / π i) - Real.log (p j / π j)) +
        (p i)⁻¹ * (p i / π i - p j / π j))
      (fun i j hlt ↦ add_pos
        (mul_pos (inv_pos.mpr (hπ.pos i))
          (sub_pos.mpr (Real.log_lt_log (div_pos (hp.pos j) (hπ.pos j)) hlt)))
        (mul_pos (inv_pos.mpr (hp.pos i)) (sub_pos.mpr hlt)))
      (fun i j hlt ↦ add_neg
        (mul_neg_of_pos_of_neg (inv_pos.mpr (hπ.pos i))
          (sub_neg.mpr (Real.log_lt_log (div_pos (hp.pos i) (hπ.pos i)) hlt)))
        (mul_neg_of_pos_of_neg (inv_pos.mpr (hp.pos i)) (sub_neg.mpr hlt)))
      (fun _ _ heq ↦ by simp [heq])
      (scale := fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ by norm_num) (c := c) fun i ↦ ?_
    rw [← gradLogFisherInfo_eq_sum_sub (edgeWeight π Q) hπ.pos hp.pos i, hc i]
  · rw [h, gradLogFisherInfo_eq_sum_sub (edgeWeight π Q) hπ.pos hπ.pos i]
    have hdiv : ∀ k, π k / π k = 1 := fun k ↦ div_self (hπ.pos k).ne'
    simp [hdiv]

/-- **Lemma 4 (`gradLogFisherInfo` form)**: for strictly positive target $\pi$,
irreducible generator $Q$, and $p \in \mathbb{P}_+(V)$,
`gradLogFisherInfo (edgeWeight π Q) π p = 0 ↔ p = π`. -/
theorem gradLogFisherInfo_eq_zero_iff [DecidableEq V] {π p : V → ℝ} {Q : Matrix V V ℝ}
    (hπ : IsPosProbDist π) (hIrr : Q.IsIrreducibleGenerator) (hp : IsPosProbDist p) :
    gradLogFisherInfo (edgeWeight π Q) π p = 0 ↔ p = π := by
  refine ⟨fun h0 ↦ (gradLogFisherInfo_eq_const_iff hπ hIrr hp).mp ⟨0, congrFun h0⟩, fun h ↦ ?_⟩
  ext i
  rw [h, gradLogFisherInfo_eq_sum_sub (edgeWeight π Q) hπ.pos hπ.pos i, Pi.zero_apply]
  have hdiv : ∀ k, π k / π k = 1 := fun k ↦ div_self (hπ.pos k).ne'
  simp [hdiv]

/-- **Lemma 4 (coordinate `deriv` form)**: for strictly positive target $\pi$,
irreducible generator $Q$, and $p \in \mathbb{P}_+(V)$, all coordinate partial derivatives of
`logFisherInfo (edgeWeight π Q) π` vanish at $p$ if and only if $p = \pi$. -/
theorem logFisherInfo_critical_point_iff [DecidableEq V] {π p : V → ℝ} {Q : Matrix V V ℝ}
    (hπ : IsPosProbDist π) (hIrr : Q.IsIrreducibleGenerator) (hp : IsPosProbDist p) :
    (∀ i, deriv (fun u ↦ logFisherInfo (edgeWeight π Q) π (Function.update p i u)) (p i) = 0) ↔
      p = π := by
  have hderiv : ∀ i,
      deriv (fun u ↦ logFisherInfo (edgeWeight π Q) π (Function.update p i u)) (p i) =
      (1 / 4 : ℝ) * ∑ j ∈ Finset.univ.erase i, (edgeWeight π Q i j + edgeWeight π Q j i) *
        ((π i)⁻¹ * (Real.log (p i / π i) - Real.log (p j / π j)) +
          (p i)⁻¹ * (p i / π i - p j / π j)) := fun i ↦
    (hasDerivAt_logFisherInfo_coord_general (edgeWeight π Q) hπ.pos hp.pos i).deriv
  refine ⟨fun h0 ↦ ?_, fun h i ↦ ?_⟩
  · refine eq_of_weighted_ratio_diff_const
      (W := Matrix.of fun i j ↦ edgeWeight π Q i j + edgeWeight π Q j i)
      (fun i j hij ↦ by
        simp only [Matrix.of_apply, edgeWeight_apply]
        exact add_nonneg
          (mul_nonneg (hπ.nonneg i) (hIrr.isMarkovGenerator.offDiag hij))
          (mul_nonneg (hπ.nonneg j) (hIrr.isMarkovGenerator.offDiag hij.symm)))
      (fun i j ↦ Relation.ReflTransGen.mono
        (fun a b h ↦ ⟨h.1, by
          simp only [Matrix.of_apply, edgeWeight_apply]
          exact add_pos_of_pos_of_nonneg (mul_pos (hπ.pos a) h.2)
            (mul_nonneg (hπ.nonneg b) (hIrr.isMarkovGenerator.offDiag h.1.symm))⟩)
        i j (hIrr.reachable i j))
      hπ hp
      (φ := fun i j ↦ (π i)⁻¹ * (Real.log (p i / π i) - Real.log (p j / π j)) +
        (p i)⁻¹ * (p i / π i - p j / π j))
      (fun i j hlt ↦ add_pos
        (mul_pos (inv_pos.mpr (hπ.pos i))
          (sub_pos.mpr (Real.log_lt_log (div_pos (hp.pos j) (hπ.pos j)) hlt)))
        (mul_pos (inv_pos.mpr (hp.pos i)) (sub_pos.mpr hlt)))
      (fun i j hlt ↦ add_neg
        (mul_neg_of_pos_of_neg (inv_pos.mpr (hπ.pos i))
          (sub_neg.mpr (Real.log_lt_log (div_pos (hp.pos i) (hπ.pos i)) hlt)))
        (mul_neg_of_pos_of_neg (inv_pos.mpr (hp.pos i)) (sub_neg.mpr hlt)))
      (fun _ _ heq ↦ by simp [heq])
      (scale := fun _ ↦ (1 / 4 : ℝ)) (fun _ ↦ by norm_num) (c := 0) fun i ↦ ?_
    simpa [hderiv i] using h0 i
  · rw [h, (hasDerivAt_logFisherInfo_coord_general (edgeWeight π Q) hπ.pos hπ.pos i).deriv]
    have hdiv : ∀ k, π k / π k = 1 := fun k ↦ div_self (hπ.pos k).ne'
    simp [hdiv]

/-- Unique equilibrium of the `log-Fisher` damped Hamiltonian system when $\gamma(t) \ne 0$: any
stationary solution $(p^*, \psi^*)$ with $p^* \in \mathbb{P}_+(V)$ satisfies $p^* = \pi$ and
$\psi^* = 0$. -/
theorem logFisher_stationary_point_unique [DecidableEq V] {π pStar ψStar : V → ℝ}
    {Q : Matrix V V ℝ} {γ : ℝ → ℝ} {s : Set ℝ} {t : ℝ}
    (hπ : IsPosProbDist π) (hIrr : Q.IsIrreducibleGenerator)
    (hRev : ProbabilityTheory.IsReversibleMeasure Q π)
    (hpStar : IsPosProbDist pStar) (hγ : γ t ≠ 0)
    (hsol : IsAMCMCSol (edgeWeight π Q) (stateMobility klGenerator π) (dLogMeanMobility π)
      (gradLogFisherInfo (edgeWeight π Q) π) γ (fun _ ↦ pStar) (fun _ ↦ ψStar) s)
    (ht : t ∈ s) :
    pStar = π ∧ ψStar = 0 := by
  obtain ⟨c, hψc, hgrad⟩ := amcmc_stationary_point hπ.pos hIrr hRev
    (isSymm_stateMobility klGenerator π pStar)
    (fun i j _ ↦ stateMobility_pos isEntropyGenerator_klGenerator hπ.pos hpStar.pos i j) hsol ht
  have hp_eq : pStar = π :=
    (gradLogFisherInfo_eq_const_iff hπ hIrr hpStar).mp ⟨-γ t * c, hgrad⟩
  refine ⟨hp_eq, ?_⟩
  let _ : Nonempty V := hπ.nonempty
  obtain ⟨i₀⟩ := ‹Nonempty V›
  have h0 : gradLogFisherInfo (edgeWeight π Q) π π i₀ = 0 := by
    rw [(gradLogFisherInfo_eq_zero_iff hπ hIrr hπ).mpr rfl]; rfl
  have hc0 : -γ t * c = 0 := by rw [← hgrad i₀, hp_eq, h0]
  have hc_eq : c = 0 := (mul_eq_zero.mp hc0).resolve_left (neg_ne_zero.mpr hγ)
  ext i; rw [hψc i, hc_eq, Pi.zero_apply]

/-- Explicit coordinatewise characterization of the `log-Fisher` damped Hamiltonian ODE system. -/
theorem isAMCMCSol_logFisher_iff [DecidableEq V] {π : V → ℝ} {Q : Matrix V V ℝ}
    (hπ : ∀ i, 0 < π i) (hRev : ProbabilityTheory.IsReversibleMeasure Q π) {γ : ℝ → ℝ}
    {p ψ : ℝ → V → ℝ} {s : Set ℝ} (hp : ∀ t ∈ s, ∀ i, 0 < p t i) :
    IsAMCMCSol (edgeWeight π Q) (stateMobility klGenerator π) (dLogMeanMobility π)
      (gradLogFisherInfo (edgeWeight π Q) π) γ p ψ s ↔
      ∀ t ∈ s, ∀ i : V,
        HasDerivAt (fun τ ↦ p τ i)
          (∑ j ∈ Finset.univ.erase i,
            π i * Q i j * Real.logMean (p t i / π i) (p t j / π j) * (ψ t i - ψ t j)) t ∧
        HasDerivAt (fun τ ↦ ψ τ i)
          (-γ t * ψ t i -
            (1 / 2 : ℝ) * (∑ j ∈ Finset.univ.erase i,
              Q i j * (Real.log ((π j * p t i) / (π i * p t j)) + 1 -
                ((π j * p t i) / (π i * p t j))⁻¹)) -
            (1 / 2 : ℝ) * (∑ j ∈ Finset.univ.erase i,
              Q i j * logMeanPartialLeft (p t i / π i) (p t j / π j) * (ψ t i - ψ t j) ^ 2)) t := by
  rw [isAMCMCSol_iff_flux (isSymm_edgeWeight hRev) (fun t _ ↦ isSymm_stateMobility _ _ _)]
  refine forall₂_congr fun t ht ↦ forall_congr' fun i ↦ ?_
  have hp_eq : (∑ j ∈ Finset.univ.erase i,
        edgeWeight π Q i j * stateMobility klGenerator π (p t) i j * (ψ t i - ψ t j)) =
      ∑ j ∈ Finset.univ.erase i,
        π i * Q i j * Real.logMean (p t i / π i) (p t j / π j) * (ψ t i - ψ t j) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [edgeWeight_apply, stateMobility_apply,
        mobility_klGenerator (div_pos (hp t ht i) (hπ i)) (div_pos (hp t ht j) (hπ j))]
  have hgrad_eq : gradLogFisherInfo (edgeWeight π Q) π (p t) i =
      (1 / 2 : ℝ) * ∑ j ∈ Finset.univ.erase i,
        Q i j * (Real.log ((π j * p t i) / (π i * p t j)) + 1 -
          ((π j * p t i) / (π i * p t j))⁻¹) := by
    rw [gradLogFisherInfo_apply, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [edgeWeight_apply]; have hne := (hπ i).ne'; field_simp [hne]
  have hdΘ_eq : (∑ j ∈ Finset.univ.erase i,
        edgeWeight π Q i j * dLogMeanMobility π (p t) i j * (ψ t i - ψ t j) ^ 2) =
      ∑ j ∈ Finset.univ.erase i,
        Q i j * logMeanPartialLeft (p t i / π i) (p t j / π j) * (ψ t i - ψ t j) ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [edgeWeight_apply, dLogMeanMobility_apply]; have hne := (hπ i).ne'; field_simp [hne]
  rw [hp_eq, hgrad_eq, hdΘ_eq]
  exact and_congr_right' (iff_of_eq (congrArg (fun v ↦ HasDerivAt (fun τ ↦ ψ τ i) v t) (by ring)))

omit [Fintype V] in
/-- Chain-rule time derivative of `stateMobility klGenerator π (p τ) i j` along a differentiable
positive trajectory $p$. -/
theorem hasDerivAt_stateMobility_klGenerator_along {π : V → ℝ} {p : ℝ → V → ℝ}
    {p' : V → ℝ} {t : ℝ} (hπ : ∀ k, 0 < π k) (hp : ∀ k, 0 < p t k)
    (hp' : ∀ k, HasDerivAt (fun τ ↦ p τ k) (p' k) t) (i j : V) :
    HasDerivAt (fun τ ↦ stateMobility klGenerator π (p τ) i j)
      (dLogMeanMobility π (p t) i j * p' i + dLogMeanMobility π (p t) j i * p' j) t := by
  set r : ℝ → ℝ := fun τ ↦ p τ i / π i
  set s : ℝ → ℝ := fun τ ↦ p τ j / π j
  have hr0 : 0 < r t := div_pos (hp i) (hπ i)
  have hs0 : 0 < s t := div_pos (hp j) (hπ j)
  have hr' : HasDerivAt r (p' i / π i) t := (hp' i).div_const (π i)
  have hs' : HasDerivAt s (p' j / π j) t := (hp' j).div_const (π j)
  have hev : (fun τ ↦ stateMobility klGenerator π (p τ) i j) =ᶠ[nhds t]
      fun τ ↦ r τ * Real.expDivSubOne (Real.log (s τ) - Real.log (r τ)) := by
    filter_upwards [hr'.continuousAt.eventually (isOpen_Ioi.mem_nhds hr0),
      hs'.continuousAt.eventually (isOpen_Ioi.mem_nhds hs0)] with τ hτr hτs
    rw [stateMobility_apply, mobility_klGenerator hτr hτs, Real.logMean_eq_mul_expDivSubOne hτr hτs,
      Real.log_div hτs.ne' hτr.ne']
  have hlog : HasDerivAt (fun τ ↦ Real.log (s τ) - Real.log (r τ))
      ((p' j / π j) / s t - (p' i / π i) / r t) t :=
    ((hs'.log hs0.ne').sub (hr'.log hr0.ne')).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hphi : HasDerivAt (fun τ ↦ Real.expDivSubOne (Real.log (s τ) - Real.log (r τ)))
      (deriv Real.expDivSubOne (Real.log (s t) - Real.log (r t)) *
        ((p' j / π j) / s t - (p' i / π i) / r t)) t :=
    ((Real.differentiable_expDivSubOne _).hasDerivAt.comp t hlog).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hmul := (hr'.mul hphi).congr_of_eventuallyEq hev
  convert hmul using 1
  have hleft : logMeanPartialLeft (r t) (s t) =
      Real.expDivSubOne (Real.log (s t / r t)) - deriv Real.expDivSubOne (Real.log (s t / r t)) :=
    (hasDerivAt_logMean_left hr0 hs0).unique (Real.hasDerivAt_logMean_left hr0 hs0)
  have hright : logMeanPartialLeft (s t) (r t) =
      (r t / s t) * deriv Real.expDivSubOne (Real.log (s t / r t)) := by
    have hcomm : (fun y ↦ Real.logMean y (r t)) = fun y ↦ Real.logMean (r t) y :=
      funext fun y ↦ Real.logMean_comm y (r t)
    have hd1 := (hasDerivAt_logMean_left hs0 hr0).deriv
    rw [hcomm] at hd1
    exact hd1.symm.trans (Real.deriv_logMean_right hr0 hs0)
  rw [dLogMeanMobility_apply, dLogMeanMobility_apply]
  change (logMeanPartialLeft (r t) (s t) / π i) * p' i +
      (logMeanPartialLeft (s t) (r t) / π j) * p' j = _
  rw [hleft, hright, Real.log_div hs0.ne' hr0.ne']
  have hrne := hr0.ne'; have hsne := hs0.ne'
  field_simp [hrne, hsne]; ring

private lemma sum_erase_ite_eq [DecidableEq V] (a : V) (g : V → ℝ) :
    ∑ b ∈ Finset.univ.erase a, g b = ∑ b, (if b = a then 0 else g b) := by
  rw [← Finset.add_sum_erase Finset.univ (fun b ↦ if b = a then 0 else g b) (Finset.mem_univ a)]
  simp only [↓reduceIte, zero_add]
  exact Finset.sum_congr rfl fun b hb ↦
    (ite_eq_right_iff.mpr fun hba ↦ absurd hba (Finset.ne_of_mem_erase hb)).symm

/-- Chain-rule time derivative of `logFisherInfo ω π (p τ)` along a differentiable positive
trajectory $p$ for symmetric $\omega$. -/
theorem hasDerivAt_logFisherInfo_along [DecidableEq V] {ω : Matrix V V ℝ} (hω : ω.IsSymm)
    {π : V → ℝ} {p : ℝ → V → ℝ} {p' : V → ℝ} {t : ℝ}
    (hπ : ∀ k, 0 < π k) (hp : ∀ k, 0 < p t k)
    (hp' : ∀ k, HasDerivAt (fun τ ↦ p τ k) (p' k) t) :
    HasDerivAt (fun τ ↦ logFisherInfo ω π (p τ)) (gradLogFisherInfo ω π (p t) ⬝ᵥ p') t := by
  rw [show (fun τ ↦ logFisherInfo ω π (p τ)) = fun τ ↦ (1 / 4 : ℝ) * ∑ i, ∑ j,
      ω i j * (Real.log (p τ i / π i) - Real.log (p τ j / π j)) *
        (p τ i / π i - p τ j / π j) by ext τ; exact logFisherInfo_def ω π (p τ)]
  have hlog : ∀ k, HasDerivAt (fun τ ↦ Real.log (p τ k / π k)) (p' k / p t k) t := fun k ↦ by
    convert ((hp' k).div_const (π k)).log (div_pos (hp k) (hπ k)).ne' using 1
    have hπk := (hπ k).ne'; have hpk := (hp k).ne'; field_simp [hπk, hpk]
  have hlin : ∀ k, HasDerivAt (fun τ ↦ p τ k / π k) (p' k / π k) t := fun k ↦
    (hp' k).div_const (π k)
  have hterm : ∀ i j : V, HasDerivAt
      (fun τ ↦ ω i j * (Real.log (p τ i / π i) - Real.log (p τ j / π j)) *
        (p τ i / π i - p τ j / π j))
      (ω i j * ((p' i / p t i - p' j / p t j) * (p t i / π i - p t j / π j) +
        (Real.log (p t i / π i) - Real.log (p t j / π j)) * (p' i / π i - p' j / π j))) t :=
    fun i j ↦ by
      have hd1 : HasDerivAt (fun τ ↦ ω i j * (Real.log (p τ i / π i) - Real.log (p τ j / π j)))
          (ω i j * (p' i / p t i - p' j / p t j)) t :=
        (((hlog i).sub (hlog j)).const_mul (ω i j)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl)
      have hd2 : HasDerivAt (fun τ ↦ p τ i / π i - p τ j / π j)
          (p' i / π i - p' j / π j) t :=
        ((hlin i).sub (hlin j)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl)
      convert (hd1.mul hd2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl) using 1
      ring
  have hall := ((HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
    HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ hterm i j).const_mul (1 / 4 : ℝ))
    |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  convert hall using 1
  simp only [dotProduct, gradLogFisherInfo_eq_sum_sub ω hπ hp, sum_erase_ite_eq]
  set A : V → V → ℝ := fun i j ↦
    ω i j * ((π i)⁻¹ * (Real.log (p t i / π i) - Real.log (p t j / π j)) +
      (p t i)⁻¹ * (p t i / π i - p t j / π j)) * p' i
  have hsplit : (∑ i, ∑ j, ω i j *
        ((p' i / p t i - p' j / p t j) * (p t i / π i - p t j / π j) +
          (Real.log (p t i / π i) - Real.log (p t j / π j)) * (p' i / π i - p' j / π j))) =
      (∑ i, ∑ j, A i j) + ∑ i, ∑ j, A j i := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [A]
    rw [hω.apply j i, div_eq_inv_mul (p' i), div_eq_inv_mul (p' j),
      div_eq_inv_mul (p' i) (π i), div_eq_inv_mul (p' j) (π j)]
    ring
  rw [hsplit, Finset.sum_comm (f := fun i j ↦ A j i)]
  have hite : ∀ i, (∑ j, if j = i then 0 else ω i j *
        ((π i)⁻¹ * (Real.log (p t i / π i) - Real.log (p t j / π j)) +
          (p t i)⁻¹ * (p t i / π i - p t j / π j))) * p' i = ∑ j, A i j := fun i ↦ by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hji : j = i
    · subst hji; simp [A]
    · simp [hji, A]
  have hlhs : (∑ i, (1 / 2 : ℝ) * (∑ j, if j = i then 0 else ω i j *
        ((π i)⁻¹ * (Real.log (p t i / π i) - Real.log (p t j / π j)) +
          (p t i)⁻¹ * (p t i / π i - p t j / π j))) * p' i) =
      (1 / 2 : ℝ) * ∑ i, ∑ j, A i j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by rw [mul_assoc, hite i]
  rw [hlhs]; ring

/-- Exact Hamiltonian dissipation rate along any positive `log-Fisher` trajectory. -/
theorem hasDerivAt_graphHamiltonian_logFisher [DecidableEq V] {π : V → ℝ} {Q : Matrix V V ℝ}
    {γ : ℝ → ℝ} {p ψ : ℝ → V → ℝ} {s : Set ℝ}
    (hsol : IsAMCMCSol (edgeWeight π Q) (stateMobility klGenerator π) (dLogMeanMobility π)
      (gradLogFisherInfo (edgeWeight π Q) π) γ p ψ s)
    {t : ℝ} (ht : t ∈ s) (hπ : ∀ i, 0 < π i) (hRev : ProbabilityTheory.IsReversibleMeasure Q π)
    (hp : ∀ i, 0 < p t i) :
    HasDerivAt
      (fun τ ↦ graphHamiltonian (edgeWeight π Q) (stateMobility klGenerator π)
        (logFisherInfo (edgeWeight π Q) π) (p τ) (ψ τ))
      (-γ t * (ψ t ⬝ᵥ
        (onsagerMatrix (edgeWeight π Q) (stateMobility klGenerator π (p t)) *ᵥ ψ t))) t := by
  have hp' : ∀ k, HasDerivAt (fun τ ↦ p τ k)
      ((ψ t ᵥ* onsagerMatrix (edgeWeight π Q) (stateMobility klGenerator π (p t))) k) t :=
    fun k ↦ ((isAMCMCSol_iff.mp hsol) t ht k).1
  exact hasDerivAt_graphHamiltonian hsol ht (isSymm_edgeWeight hRev)
    (Filter.Eventually.of_forall fun _ ↦ isSymm_stateMobility _ _ _)
    (fun i j _ ↦ hasDerivAt_stateMobility_klGenerator_along hπ hp hp' i j)
    (hasDerivAt_logFisherInfo_along (isSymm_edgeWeight hRev) hπ hp hp')

/-- Monotonicity (`AntitoneOn`) of the graphical Hamiltonian along any positive `log-Fisher`
trajectory on a convex time interval $s \subseteq \mathbb{R}$. -/
theorem antitoneOn_graphHamiltonian_logFisher [DecidableEq V] {π : V → ℝ} {Q : Matrix V V ℝ}
    {γ : ℝ → ℝ} {p ψ : ℝ → V → ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    (hsol : IsAMCMCSol (edgeWeight π Q) (stateMobility klGenerator π) (dLogMeanMobility π)
      (gradLogFisherInfo (edgeWeight π Q) π) γ p ψ s)
    (hπ : ∀ i, 0 < π i) (hQ : Q.IsMarkovGenerator)
    (hRev : ProbabilityTheory.IsReversibleMeasure Q π)
    (hγ : ∀ t ∈ s, 0 ≤ γ t) (hp : ∀ t ∈ s, ∀ i, 0 < p t i) :
    AntitoneOn
      (fun τ ↦ graphHamiltonian (edgeWeight π Q) (stateMobility klGenerator π)
        (logFisherInfo (edgeWeight π Q) π) (p τ) (ψ τ)) s :=
  antitoneOn_graphHamiltonian hs
    (fun t ht ↦ hasDerivAt_graphHamiltonian_logFisher hsol ht hπ hRev (hp t ht)) hγ
    fun t ht ↦ posSemidef_onsagerMatrix (fun i ↦ (hπ i).le) hQ hRev
      (isSymm_stateMobility _ _ _)
      fun i j _ ↦ (stateMobility_pos isEntropyGenerator_klGenerator hπ (hp t ht) i j).le

/-! #### 1.4 Relative Fisher information with constant activation (`con-Fisher`) -/

/-- Nonnegativity `0 ≤ conFisherInfo ω Θ π p` for off-diagonally nonnegative $\omega$ and $\Theta$.
-/
theorem conFisherInfo_nonneg {ω Θ : Matrix V V ℝ} (hω : ∀ i j, i ≠ j → 0 ≤ ω i j)
    (hΘ : ∀ i j, i ≠ j → 0 ≤ Θ i j) (π p : V → ℝ) :
    0 ≤ conFisherInfo ω Θ π p := by
  rw [conFisherInfo_def]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
  by_cases hij : i = j
  · subst hij; simp
  · exact mul_nonneg (mul_nonneg (hω i j hij) (hΘ i j hij)) (sq_nonneg _)

/-- On $\mathbb{P}_+(V)$ with irreducible $Q$ and off-diagonally positive $\Theta$,
`conFisherInfo (edgeWeight π Q) Θ π p = 0 ↔ p = π`. -/
theorem conFisherInfo_eq_zero_iff {π p : V → ℝ} {Q Θ : Matrix V V ℝ}
    (hπ : IsPosProbDist π) (hIrr : Q.IsIrreducibleGenerator)
    (hΘpos : ∀ i j, i ≠ j → 0 < Θ i j) (hp : IsPosProbDist p) :
    conFisherInfo (edgeWeight π Q) Θ π p = 0 ↔ p = π := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ by rw [h]; simp [conFisherInfo_def]⟩
  rw [conFisherInfo_def, mul_eq_zero, or_iff_right (by norm_num : (1 / 4 : ℝ) ≠ 0)] at h0
  have hnn : ∀ i j : V,
      0 ≤ edgeWeight π Q i j * Θ i j * (Real.log (p i / π i) - Real.log (p j / π j)) ^ 2 :=
    fun i j ↦ by
      by_cases hij : i = j
      · subst hij; simp
      · rw [edgeWeight_apply]
        exact mul_nonneg (mul_nonneg (mul_nonneg (hπ.nonneg i)
          (hIrr.isMarkovGenerator.offDiag hij)) (hΘpos i j hij).le) (sq_nonneg _)
  have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ hnn i j).mp h0
  have hstep : ∀ a b : V, a ≠ b ∧ 0 < Q a b → p a / π a = p b / π b := fun a b ⟨hab, hQ⟩ ↦ by
    have hab0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hnn a j).mp
      (hrow a (Finset.mem_univ a)) b (Finset.mem_univ b)
    have hwpos : 0 < edgeWeight π Q a b * Θ a b := by
      rw [edgeWeight_apply]; exact mul_pos (mul_pos (hπ.pos a) hQ) (hΘpos a b hab)
    rw [mul_eq_zero, or_iff_right hwpos.ne', sq_eq_zero_iff, sub_eq_zero] at hab0
    exact Real.log_injOn_pos (div_pos (hp.pos a) (hπ.pos a)) (div_pos (hp.pos b) (hπ.pos b)) hab0
  let _ : Nonempty V := hπ.nonempty
  obtain ⟨i₀⟩ := ‹Nonempty V›
  have hall : ∀ i, p i / π i = p i₀ / π i₀ := fun i ↦
    ratio_eq_of_reflTransGen hstep (hIrr.reachable i i₀)
  have hpi : ∀ i, p i = (p i₀ / π i₀) * π i := fun i ↦ (div_eq_iff (hπ.pos i).ne').mp (hall i)
  have hc1 : p i₀ / π i₀ = 1 := by
    calc p i₀ / π i₀ = (p i₀ / π i₀) * ∑ i, π i := by rw [hπ.sum_eq_one, mul_one]
      _ = ∑ i, p i := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ (hpi i).symm
      _ = 1 := hp.sum_eq_one
  ext i; rw [hpi i, hc1, one_mul]

omit [Fintype V] in
private lemma log_cross_ratio_eq_sub {π p : V → ℝ} {i j : V}
    (hπi : 0 < π i) (hπj : 0 < π j) (hpi : 0 < p i) (hpj : 0 < p j) :
    Real.log ((π j * p i) / (π i * p j)) = Real.log (p i / π i) - Real.log (p j / π j) := by
  have hratio : (π j * p i) / (π i * p j) = (p i / π i) / (p j / π j) := by
    have h1 := hπi.ne'; have h2 := hπj.ne'; have h3 := hpj.ne'; field_simp [h1, h2, h3]
  rw [hratio, Real.log_div (div_pos hpi hπi).ne' (div_pos hpj hπj).ne']

/-- Coordinate partial derivative of `conFisherInfo` for symmetric $\omega$ and $\Theta$ equals
`gradConFisherInfo ω Θ π p i`. -/
theorem hasDerivAt_conFisherInfo_coord [DecidableEq V] {ω Θ : Matrix V V ℝ}
    (hω : ω.IsSymm) (hΘ : Θ.IsSymm) {π p : V → ℝ}
    (hπ : ∀ j, 0 < π j) (hp : ∀ j, 0 < p j) (i : V) :
    HasDerivAt (fun u ↦ conFisherInfo ω Θ π (Function.update p i u))
      (gradConFisherInfo ω Θ π p i) (p i) := by
  have hdecomp : (fun u ↦ conFisherInfo ω Θ π (Function.update p i u)) =
      fun u ↦ (1 / 2 : ℝ) * (∑ j ∈ Finset.univ.erase i,
        ω i j * Θ i j * (Real.log (u / π i) - Real.log (p j / π j)) ^ 2) +
        (1 / 4 : ℝ) * ∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i,
          ω a b * Θ a b * (Real.log (p a / π a) - Real.log (p b / π b)) ^ 2 := by
    ext u; rw [conFisherInfo_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have hrow_i : (∑ b, ω i b * Θ i b *
          (Real.log (Function.update p i u i / π i) -
            Real.log (Function.update p i u b / π b)) ^ 2) =
        ∑ j ∈ Finset.univ.erase i,
          ω i j * Θ i j * (Real.log (u / π i) - Real.log (p j / π j)) ^ 2 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        zero_add]
      exact Finset.sum_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have hrows_ne : (∑ a ∈ Finset.univ.erase i, ∑ b, ω a b * Θ a b *
          (Real.log (Function.update p i u a / π a) -
            Real.log (Function.update p i u b / π b)) ^ 2) =
        (∑ j ∈ Finset.univ.erase i,
          ω i j * Θ i j * (Real.log (u / π i) - Real.log (p j / π j)) ^ 2) +
        ∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i,
          ω a b * Θ a b * (Real.log (p a / π a) - Real.log (p b / π b)) ^ 2 := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hai : a ≠ i := Finset.ne_of_mem_erase ha
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_of_ne hai,
        Function.update_self, hω.apply i a, hΘ.apply i a]
      congr 1; · ring
      · exact Finset.sum_congr rfl fun b hb ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hb)]
    rw [hrow_i, hrows_ne]; ring
  rw [hdecomp]
  have hterm : ∀ j ∈ Finset.univ.erase i, HasDerivAt
      (fun u ↦ ω i j * Θ i j * (Real.log (u / π i) - Real.log (p j / π j)) ^ 2)
      (2 * (ω i j * Θ i j * Real.log ((π j * p i) / (π i * p j)) / p i)) (p i) := fun j _ ↦ by
    have hd_div : HasDerivAt (fun u ↦ u / π i) (π i)⁻¹ (p i) := by
      simpa [one_div] using (hasDerivAt_id' (p i)).div_const (π i)
    have hd_log : HasDerivAt (fun u ↦ Real.log (u / π i) - Real.log (p j / π j)) (p i)⁻¹ (p i) := by
      convert (hd_div.log (div_pos (hp i) (hπ i)).ne').sub_const (Real.log (p j / π j)) using 1
      have h1 := (hπ i).ne'; have h2 := (hp i).ne'; field_simp [h1, h2]
    have hd_pow : HasDerivAt
        (fun u ↦ ω i j * Θ i j * (Real.log (u / π i) - Real.log (p j / π j)) ^ 2)
        (ω i j * Θ i j * (2 * (Real.log (p i / π i) - Real.log (p j / π j)) ^ (2 - 1) *
          (p i)⁻¹)) (p i) :=
      ((hd_log.pow 2).const_mul (ω i j * Θ i j)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    convert hd_pow using 1
    rw [log_cross_ratio_eq_sub (hπ i) (hπ j) (hp i) (hp j), div_eq_mul_inv]; ring
  convert (((HasDerivAt.fun_sum hterm).const_mul (1 / 2 : ℝ)).add_const
    ((1 / 4 : ℝ) * ∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i,
      ω a b * Θ a b * (Real.log (p a / π a) - Real.log (p b / π b)) ^ 2)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl) using 1
  rw [gradConFisherInfo_apply, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Constant-gradient characterization for `gradConFisherInfo`: on $\mathbb{P}_+(V)$ with
irreducible $Q$ and positive off-diagonal $\Theta$, `gradConFisherInfo (edgeWeight π Q) Θ π p` is
spatially constant iff $p = \pi$. -/
theorem gradConFisherInfo_eq_const_iff [DecidableEq V] {π p : V → ℝ} {Q Θ : Matrix V V ℝ}
    (hπ : IsPosProbDist π) (hIrr : Q.IsIrreducibleGenerator)
    (hΘpos : ∀ i j, i ≠ j → 0 < Θ i j) (hp : IsPosProbDist p) :
    (∃ c : ℝ, ∀ i, gradConFisherInfo (edgeWeight π Q) Θ π p i = c) ↔ p = π := by
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun h ↦ ⟨0, fun i ↦ ?_⟩⟩
  · refine eq_of_weighted_ratio_diff_const
      (W := Matrix.of fun i j ↦ edgeWeight π Q i j * Θ i j)
      (fun i j hij ↦ by
        simp only [Matrix.of_apply, edgeWeight_apply]
        exact mul_nonneg (mul_nonneg (hπ.nonneg i) (hIrr.isMarkovGenerator.offDiag hij))
          (hΘpos i j hij).le)
      (fun i j ↦ Relation.ReflTransGen.mono
        (fun a b h ↦ ⟨h.1, by
          simp only [Matrix.of_apply, edgeWeight_apply]
          exact mul_pos (mul_pos (hπ.pos a) h.2) (hΘpos a b h.1)⟩)
        i j (hIrr.reachable i j))
      hπ hp
      (φ := fun i j ↦ Real.log ((π j * p i) / (π i * p j)))
      (fun i j hlt ↦ by
        rw [log_cross_ratio_eq_sub (hπ.pos i) (hπ.pos j) (hp.pos i) (hp.pos j)]
        exact sub_pos.mpr (Real.log_lt_log (div_pos (hp.pos j) (hπ.pos j)) hlt))
      (fun i j hlt ↦ by
        rw [log_cross_ratio_eq_sub (hπ.pos i) (hπ.pos j) (hp.pos i) (hp.pos j)]
        exact sub_neg.mpr (Real.log_lt_log (div_pos (hp.pos i) (hπ.pos i)) hlt))
      (fun i j heq ↦ by
        rw [log_cross_ratio_eq_sub (hπ.pos i) (hπ.pos j) (hp.pos i) (hp.pos j), heq, sub_self])
      (scale := fun i ↦ 1 / p i) (fun i ↦ one_div_pos.mpr (hp.pos i)) (c := c) fun i ↦ ?_
    simpa [gradConFisherInfo_apply, mul_assoc] using hc i
  · rw [h, gradConFisherInfo_apply]
    simp [log_cross_ratio_eq_sub (hπ.pos i) (hπ.pos _) (hπ.pos i) (hπ.pos _)]

/-- Unique critical point of `conFisherInfo`: on $\mathbb{P}_+(V)$ with irreducible $Q$ and
positive off-diagonal $\Theta$, `gradConFisherInfo (edgeWeight π Q) Θ π p = 0 ↔ p = π`. -/
theorem gradConFisherInfo_eq_zero_iff [DecidableEq V] {π p : V → ℝ} {Q Θ : Matrix V V ℝ}
    (hπ : IsPosProbDist π) (hIrr : Q.IsIrreducibleGenerator)
    (hΘpos : ∀ i j, i ≠ j → 0 < Θ i j) (hp : IsPosProbDist p) :
    gradConFisherInfo (edgeWeight π Q) Θ π p = 0 ↔ p = π := by
  refine ⟨fun h0 ↦ (gradConFisherInfo_eq_const_iff hπ hIrr hΘpos hp).mp ⟨0, congrFun h0⟩,
    fun h ↦ ?_⟩
  ext i; rw [h, gradConFisherInfo_apply, Pi.zero_apply]
  simp [log_cross_ratio_eq_sub (hπ.pos i) (hπ.pos _) (hπ.pos i) (hπ.pos _)]

/-- Explicit coordinatewise characterization of the `con-Fisher` damped Hamiltonian ODE system. -/
theorem isAMCMCSol_conFisher_iff [DecidableEq V] {π : V → ℝ} {Q Θ : Matrix V V ℝ}
    (hRev : ProbabilityTheory.IsReversibleMeasure Q π) (hΘ : Θ.IsSymm) (γ : ℝ → ℝ)
    (p ψ : ℝ → V → ℝ) (s : Set ℝ) :
    IsAMCMCSol (edgeWeight π Q) (fun _ ↦ Θ) (fun _ _ _ ↦ 0)
      (gradConFisherInfo (edgeWeight π Q) Θ π) γ p ψ s ↔
      ∀ t ∈ s, ∀ i : V,
        HasDerivAt (fun τ ↦ p τ i)
          (∑ j ∈ Finset.univ.erase i, π i * Q i j * Θ i j * (ψ t i - ψ t j)) t ∧
        HasDerivAt (fun τ ↦ ψ τ i)
          (-γ t * ψ t i - (π i / p t i) * ∑ j ∈ Finset.univ.erase i,
            Q i j * Θ i j * Real.log ((π j * p t i) / (π i * p t j))) t := by
  rw [isAMCMCSol_iff_flux (isSymm_edgeWeight hRev) (fun _ _ ↦ hΘ)]
  refine forall₂_congr fun t _ ↦ forall_congr' fun i ↦ and_congr (iff_of_eq ?_) (iff_of_eq ?_)
  · congr 1
  · congr 1
    simp only [mul_zero, zero_mul, Finset.sum_const_zero, sub_zero, gradConFisherInfo_apply,
      edgeWeight_apply, Finset.mul_sum, div_eq_mul_inv]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Chain-rule time derivative of `conFisherInfo ω Θ π (p τ)` along a differentiable positive
trajectory $p$ for symmetric $\omega$ and $\Theta$. -/
theorem hasDerivAt_conFisherInfo_along [DecidableEq V] {ω Θ : Matrix V V ℝ}
    (hω : ω.IsSymm) (hΘ : Θ.IsSymm) {π : V → ℝ} {p : ℝ → V → ℝ} {p' : V → ℝ} {t : ℝ}
    (hπ : ∀ k, 0 < π k) (hp : ∀ k, 0 < p t k)
    (hp' : ∀ k, HasDerivAt (fun τ ↦ p τ k) (p' k) t) :
    HasDerivAt (fun τ ↦ conFisherInfo ω Θ π (p τ)) (gradConFisherInfo ω Θ π (p t) ⬝ᵥ p') t := by
  rw [show (fun τ ↦ conFisherInfo ω Θ π (p τ)) = fun τ ↦ (1 / 4 : ℝ) * ∑ i, ∑ j,
      ω i j * Θ i j * (Real.log (p τ i / π i) - Real.log (p τ j / π j)) ^ 2 by
    ext τ; exact conFisherInfo_def ω Θ π (p τ)]
  have hlog : ∀ k, HasDerivAt (fun τ ↦ Real.log (p τ k / π k)) (p' k / p t k) t := fun k ↦ by
    convert ((hp' k).div_const (π k)).log (div_pos (hp k) (hπ k)).ne' using 1
    have hπk := (hπ k).ne'; have hpk := (hp k).ne'; field_simp [hπk, hpk]
  have hterm : ∀ i j : V, HasDerivAt
      (fun τ ↦ ω i j * Θ i j * (Real.log (p τ i / π i) - Real.log (p τ j / π j)) ^ 2)
      (2 * (ω i j * Θ i j * (Real.log (p t i / π i) - Real.log (p t j / π j)) *
        (p' i / p t i - p' j / p t j))) t := fun i j ↦ by
    have hd_sub : HasDerivAt (fun τ ↦ Real.log (p τ i / π i) - Real.log (p τ j / π j))
        (p' i / p t i - p' j / p t j) t :=
      ((hlog i).sub (hlog j)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    convert ((hd_sub.pow 2).const_mul (ω i j * Θ i j)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl) using 1
    ring
  have hall := ((HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
    HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ hterm i j).const_mul (1 / 4 : ℝ))
    |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  convert hall using 1
  simp only [dotProduct, gradConFisherInfo_apply, sum_erase_ite_eq]
  set B : V → V → ℝ := fun i j ↦
    ω i j * Θ i j * (Real.log (p t i / π i) - Real.log (p t j / π j)) * (p' i / p t i)
  have hsplit : (∑ i, ∑ j, 2 * (ω i j * Θ i j *
        (Real.log (p t i / π i) - Real.log (p t j / π j)) * (p' i / p t i - p' j / p t j))) =
      2 * (∑ i, ∑ j, B i j) + 2 * ∑ i, ∑ j, B j i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [B]; rw [hω.apply j i, hΘ.apply j i]; ring
  rw [hsplit, Finset.sum_comm (f := fun i j ↦ B j i)]
  have hlhs : (∑ i, (1 / p t i) * (∑ j, if j = i then 0 else
        ω i j * Θ i j * Real.log ((π j * p t i) / (π i * p t j))) * p' i) =
      ∑ i, ∑ j, B i j := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hji : j = i
    · subst hji; simp [B]
    · simp only [hji, ↓reduceIte, B]
      rw [log_cross_ratio_eq_sub (hπ i) (hπ j) (hp i) (hp j)]
      ring
  rw [hlhs]; ring

/-- Exact Hamiltonian dissipation rate along any positive `con-Fisher` trajectory. -/
theorem hasDerivAt_graphHamiltonian_conFisher [DecidableEq V] {π : V → ℝ} {Q Θ : Matrix V V ℝ}
    {γ : ℝ → ℝ} {p ψ : ℝ → V → ℝ} {s : Set ℝ}
    (hsol : IsAMCMCSol (edgeWeight π Q) (fun _ ↦ Θ) (fun _ _ _ ↦ 0)
      (gradConFisherInfo (edgeWeight π Q) Θ π) γ p ψ s)
    {t : ℝ} (ht : t ∈ s) (hπ : ∀ i, 0 < π i)
    (hRev : ProbabilityTheory.IsReversibleMeasure Q π)
    (hΘ : Θ.IsSymm) (hp : ∀ i, 0 < p t i) :
    HasDerivAt
      (fun τ ↦ graphHamiltonian (edgeWeight π Q) (fun _ ↦ Θ)
        (conFisherInfo (edgeWeight π Q) Θ π) (p τ) (ψ τ))
      (-γ t * (ψ t ⬝ᵥ (onsagerMatrix (edgeWeight π Q) Θ *ᵥ ψ t))) t := by
  have hp' : ∀ k, HasDerivAt (fun τ ↦ p τ k)
      ((ψ t ᵥ* onsagerMatrix (edgeWeight π Q) Θ) k) t :=
    fun k ↦ ((isAMCMCSol_iff.mp hsol) t ht k).1
  exact hasDerivAt_graphHamiltonian hsol ht (isSymm_edgeWeight hRev)
    (Filter.Eventually.of_forall fun _ ↦ hΘ)
    (fun i j _ ↦ by simpa using hasDerivAt_const t (Θ i j))
    (hasDerivAt_conFisherInfo_along (isSymm_edgeWeight hRev) hΘ hπ hp hp')

/-- Monotonicity (`AntitoneOn`) of the graphical Hamiltonian along any positive `con-Fisher`
trajectory on a convex time interval $s \subseteq \mathbb{R}$. -/
theorem antitoneOn_graphHamiltonian_conFisher [DecidableEq V] {π : V → ℝ} {Q Θ : Matrix V V ℝ}
    {γ : ℝ → ℝ} {p ψ : ℝ → V → ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    (hsol : IsAMCMCSol (edgeWeight π Q) (fun _ ↦ Θ) (fun _ _ _ ↦ 0)
      (gradConFisherInfo (edgeWeight π Q) Θ π) γ p ψ s)
    (hπ : ∀ i, 0 < π i) (hQ : Q.IsMarkovGenerator)
    (hRev : ProbabilityTheory.IsReversibleMeasure Q π)
    (hΘ : Θ.IsSymm) (hΘnn : ∀ i j, i ≠ j → 0 ≤ Θ i j)
    (hγ : ∀ t ∈ s, 0 ≤ γ t) (hp : ∀ t ∈ s, ∀ i, 0 < p t i) :
    AntitoneOn
      (fun τ ↦ graphHamiltonian (edgeWeight π Q) (fun _ ↦ Θ)
        (conFisherInfo (edgeWeight π Q) Θ π) (p τ) (ψ τ)) s :=
  antitoneOn_graphHamiltonian hs
    (fun t ht ↦ hasDerivAt_graphHamiltonian_conFisher hsol ht hπ hRev hΘ (hp t ht)) hγ
    fun _ _ ↦ posSemidef_onsagerMatrix (fun i ↦ (hπ i).le) hQ hRev hΘ hΘnn

end FintypeSpecializations
end SpecializationsAndUniqueness

end Papers.arxiv_2505_12599
