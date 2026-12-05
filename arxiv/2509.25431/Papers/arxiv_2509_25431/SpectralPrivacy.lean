module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huaiyuan Rao, Calvin Hawkins, Alexander
   Benvenuti, Matthew Hale, "Generating Differentially Private Networks with a Modified
   Erdős-Rényi Model", arXiv:2509.25431, https://arxiv.org/abs/2509.25431v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh
public import Papers.arxiv_2509_25431.GraphExponential
public import Papers.arxiv_2509_25431.ModifiedErdosRenyi

import PaperLib.InformationTheory.DifferentialPrivacy.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Distributional Equivalence, Private Network Synthesis, and Laplacian Spectral Privacy

This module formalizes under standard Lean axioms the distributional equivalence between the
graph exponential mechanism and the modified Erdős–Rényi mechanism, the resulting edge differential
privacy guarantees and limiting privacy regimes, and differentially private graph Laplacian
spectrum release with budget calibration and guarded relative spectral error:

1. **Distributional equivalence of the graph exponential and modified Erdős–Rényi mechanisms**:
   pointwise kernel equality `modifiedErdosRenyiKernel_eq_graphExpKernel_apply`, functional kernel
   equality `modifiedErdosRenyiKernel_eq_graphExpKernel`, probability mass function equality
   `modifiedErdosRenyiPMF_eq_graphExpPMF`, output measure equality
   `modifiedErdosRenyiMeasure_eq_graphExpMeasure`, upper-triangular sampling equivalence
   `algModifiedErdosRenyiPMF_eq_graphExpPMF`, utility distance-sphere probability equivalence
   `probDistanceSphereModifiedER_eq_probDistanceSphereGraphExp`, the logarithmic uniqueness
   derivation of the edge retention probability $p = 1 / (1 + \exp(-\varepsilon / A))$ for
   $|V| \ge 2$, and transfer of the $\varepsilon = 0$ uniform Erdős–Rényi limit and the
   $\varepsilon \to \infty$ deterministic recovery limit to the graph exponential mechanism.
2. **Pure $\varepsilon$-edge differential privacy of the modified Erdős–Rényi mechanism**:
   kernel-level (`isPureDP_modifiedErdosRenyiKernel`), measure-level
   (`isDiffPrivateMeasure_modifiedErdosRenyiMeasure`), eventwise
   (`measureReal_modifiedErdosRenyiMeasure_le`), upper-triangular algorithmic
   (`isDiffPrivateMeasure_algModifiedErdosRenyi`), and random-variable
   (`isGraphEdgeDP_of_map_eq_modifiedErdosRenyiMeasure`, `isGraphEdgeDP_modifiedErdosRenyiRV`)
   $\varepsilon$-differential privacy on the independent Boolean edge-coin sample space
   `SimpleGraph V → OffDiagPair V → Bool`.
3. **Graph Laplacian spectrum privatization, budget calibration, and spectral error**:
   structural properties of the real combinatorial Laplacian $L(G) = D(G) - Z(G)$, graph
   independence and zero sensitivity of $\lambda_1 = 0$, the nontrivial ascending Laplacian
   spectrum `nontrivialLapSpectrum` ($\{\lambda_2, \dots, \lambda_n\}$), its privatized output law
   `privateLapSpectrumMeasure` and $\varepsilon$-differential privacy via post-processing,
   $(n - 1)\varepsilon_{\mathrm{bl}}$ sequential composition for per-eigenvalue mechanisms, fair
   privacy budget calibration $\varepsilon = (n - 1)\varepsilon_{\mathrm{bl}}$
   (`calibrated_lapSpectrum_privacy`), strict positivity of all nontrivial Laplacian eigenvalues on
   connected graphs (`nontrivialLapSpectrum_pos_of_connected`), and guarded mean relative spectral
   error `meanRelSpectralError` with exact zero-error faithfulness on connected graphs.
4. **Joint intended-domain non-vacuity**: simultaneous verification on the concrete connected
   non-complete four-vertex cycle graph `fig1AdjGraph` ($C_4$ on `Fin 4`) at $A = 2$ and
   $\varepsilon = 5 / 2$ (`intendedDomain_nonvacuity_fig1AdjGraph`).

## Main declarations

- `Papers.arxiv_2509_25431.modifiedErdosRenyiKernel_eq_graphExpKernel_apply`,
  `Papers.arxiv_2509_25431.modifiedErdosRenyiKernel_eq_graphExpKernel`,
  `Papers.arxiv_2509_25431.modifiedErdosRenyiPMF_eq_graphExpPMF`,
  `Papers.arxiv_2509_25431.modifiedErdosRenyiMeasure_eq_graphExpMeasure`,
  `Papers.arxiv_2509_25431.algModifiedErdosRenyiPMF_eq_graphExpPMF`: exact distributional
  equivalence at kernel, `PMF`, `Measure`, and upper-triangular sampling levels.
- `Papers.arxiv_2509_25431.probDistanceSphereModifiedER`,
  `Papers.arxiv_2509_25431.probDistanceSphereModifiedER_eq_probDistanceSphereGraphExp`,
  `Papers.arxiv_2509_25431.paramModifiedErdosRenyi_prob_utility_zero_eq_iff`,
  `Papers.arxiv_2509_25431.paramModifiedErdosRenyiMeasure_eq_graphExpMeasure_iff`:
  distance-sphere utility equivalence and uniqueness of $p = \mathrm{edgeKeepProb}(A, \varepsilon)$.
- `Papers.arxiv_2509_25431.graphExpKernel_zero_eps`,
  `Papers.arxiv_2509_25431.graphExpMeasure_zero_eps`,
  `Papers.arxiv_2509_25431.tendsto_graphExpKernel_self_atTop`,
  `Papers.arxiv_2509_25431.tendsto_graphExpKernel_of_ne_atTop`: limiting privacy regimes for the
  graph exponential mechanism at $\varepsilon = 0$ and as $\varepsilon \to \infty$.
- `Papers.arxiv_2509_25431.isPureDP_modifiedErdosRenyiKernel`,
  `Papers.arxiv_2509_25431.isDiffPrivateMeasure_modifiedErdosRenyiMeasure`,
  `Papers.arxiv_2509_25431.measureReal_modifiedErdosRenyiMeasure_le`,
  `Papers.arxiv_2509_25431.isDiffPrivateMeasure_algModifiedErdosRenyi`,
  `Papers.arxiv_2509_25431.modifiedErdosRenyiSampleMeasure`,
  `Papers.arxiv_2509_25431.modifiedErdosRenyiRV`,
  `Papers.arxiv_2509_25431.isGraphEdgeDP_modifiedErdosRenyiRV`: pure $\varepsilon$-edge
  differential privacy of the modified Erdős–Rényi mechanism and its edge-coin realization.
- `Papers.arxiv_2509_25431.lapMatrix_eq_degMatrix_sub_adjMatrix`,
  `Papers.arxiv_2509_25431.ascLapEigenvalue_zero_eq_zero_and_indep`,
  `Papers.arxiv_2509_25431.nontrivialLapSpectrum`,
  `Papers.arxiv_2509_25431.privateLapSpectrumMeasure`,
  `Papers.arxiv_2509_25431.isDiffPrivateMeasure_privateLapSpectrumMeasure`,
  `Papers.arxiv_2509_25431.isDiffPrivateRV_nontrivialLapSpectrum`,
  `Papers.arxiv_2509_25431.calibrated_lapSpectrum_privacy`: Laplacian spectral privacy via
  post-processing, per-eigenvalue sequential composition, and fair budget calibration.
- `Papers.arxiv_2509_25431.nontrivialLapSpectrum_pos_of_connected`,
  `Papers.arxiv_2509_25431.meanRelSpectralError`,
  `Papers.arxiv_2509_25431.meanRelSpectralError_eq_zero_iff`,
  `Papers.arxiv_2509_25431.intendedDomain_nonvacuity_fig1AdjGraph`: strict positivity of
  nontrivial eigenvalues on connected graphs, guarded mean relative spectral error, and concrete
  intended-domain non-vacuity on $C_4$.

## Source correspondence

From `root.tex` (arXiv:2509.25431v1), Section `\label{sec:eff_mech}`
(lines 688–795) and Section `\label{sec:IV}` (lines 797–894):

- Theorem `\label{thm:equiv}` and Equations `\label{eq:mech1_initP}`, `\label{eq:P_k2}` (lines
  691–769):
  `modifiedErdosRenyiKernel_eq_graphExpKernel_apply`,
  `modifiedErdosRenyiKernel_eq_graphExpKernel`, `modifiedErdosRenyiPMF_eq_graphExpPMF`,
  `modifiedErdosRenyiMeasure_eq_graphExpMeasure`,
  `measureReal_modifiedErdosRenyiMeasure_eq_graphExpMeasure`,
  `algModifiedErdosRenyiPMF_eq_graphExpPMF`, `algModifiedErdosRenyiMeasure_eq_graphExpMeasure`,
  `probDistanceSphereModifiedER`, `probDistanceSphereModifiedER_def`,
  `probDistanceSphereModifiedER_eq_sum_distanceSphere`, `probDistanceSphereModifiedER_eq_pow`,
  `probDistanceSphereModifiedER_eq_probDistanceSphereGraphExp`,
  `log_bernoulli_distanceSphere_factor`, `log_exp_distanceSphere_factor`,
  `neg_choose_two_mul_log_eq_iff_edgeKeepProb`,
  `paramModifiedErdosRenyi_prob_utility_zero_eq_iff`,
  `forall_prob_utility_paramModifiedErdosRenyi_eq_iff`,
  `paramModifiedErdosRenyiMeasure_eq_graphExpMeasure_iff`.
- Differential privacy of Mechanism `\label{mech:2}` and Algorithm `\label{alg:mech2}`
  (lines 771–773): `modifiedErdosRenyiKernel_le_exp_mul`, `isPureDP_modifiedErdosRenyiKernel`,
  `isDiffPrivateMeasure_modifiedErdosRenyiMeasure`, `measureReal_modifiedErdosRenyiMeasure_le`,
  `isDiffPrivateMeasure_algModifiedErdosRenyi`,
  `isGraphEdgeDP_of_map_eq_modifiedErdosRenyiMeasure`, `modifiedErdosRenyiSampleMeasure`,
  `modifiedErdosRenyiRV`, `map_modifiedErdosRenyiRV`,
  `iIndepFun_edgeCoins_modifiedErdosRenyiSampleMeasure`, `isGraphEdgeDP_modifiedErdosRenyiRV`,
  `isDiffPrivateRV_postProcess_modifiedErdosRenyiRV`.
- Limiting privacy regimes $\varepsilon = 0$ and $\varepsilon \to \infty$ (lines 775–785):
  `graphExpKernel_zero_eps`, `graphExpMeasure_zero_eps`, `graphExpMeasure_zero_eps_indep`,
  `tendsto_graphExpKernel_self_atTop`, `tendsto_graphExpKernel_of_ne_atTop`.
- Section `\label{sec:IV}` and Equation `\label{eq:fair_eps}` (lines 803–838):
  `lapMatrix_eq_degMatrix_sub_adjMatrix`, `ascLapEigenvalue_zero_eq_zero_and_indep`,
  `hasSensitivity_ascLapEigenvalue_zero`, `nontrivialLapSpectrum`, `nontrivialLapSpectrum_nonneg`,
  `monotone_nontrivialLapSpectrum`, `nontrivialLapSpectrum_zero_eq_algebraicConnectivity`,
  `nontrivialLapSpectrum_last_eq_maxLapEigenvalue`, `nontrivialLapSpectrum_le_maxLapEigenvalue`,
  `privateLapSpectrumMeasure`, `privateLapSpectrumMeasure_eq_map_graphExpMeasure`,
  `isDiffPrivateMeasure_privateLapSpectrumMeasure`, `isDiffPrivateRV_nontrivialLapSpectrum`,
  `isDiffPrivateRV_nontrivialLapSpectrum_modifiedErdosRenyiRV`,
  `isDiffPrivateMeasure_perEigenvalue_pi`, `isDiffPrivateMeasure_perEigenvalue_pi_nonempty`,
  `isDiffPrivateRV_perEigenvalue_pi`, `calibrated_lapSpectrum_privacy`,
  `calibrated_perEigenvalue_budget_div`.
- Spectral accuracy metrics and intended-domain verification (lines 864–894):
  `nontrivialLapSpectrum_pos_of_connected`, `meanRelSpectralError`,
  `meanRelSpectralError_denominators_pos`, `meanRelSpectralError_nonneg`,
  `meanRelSpectralError_self`, `meanRelSpectralError_eq_zero_iff`,
  `sampleMeanRelSpectralError`, `intendedDomain_nonvacuity_fig1AdjGraph`.

## Formalization notes

None.
-/

@[expose] public section

open Finset Filter MeasureTheory ProbabilityTheory unitInterval
open scoped BigOperators ENNReal Matrix Sym2 Topology

namespace Papers.arxiv_2509_25431

/-! ### 1. Distributional equivalence and limiting privacy transfers -/

section DistributionalEquivalence

/-- Pointwise transition probability equality between the modified Erdős–Rényi mechanism and the
graph exponential mechanism for every adjacency parameter $A \in \mathbb{N}$, privacy parameter
$\varepsilon \in \mathbb{R}$, and pair of graphs $G, H$ on $V$. -/
theorem modifiedErdosRenyiKernel_eq_graphExpKernel_apply {V : Type*} [Fintype V]
    (A : ℕ) (ε : ℝ) (G H : SimpleGraph V) :
    modifiedErdosRenyiKernel A ε G H = graphExpKernel A ε G H :=
  (modifiedErdosRenyiKernel_eq_exp_div A ε G H).trans (graphExpKernel_eq A ε G H).symm

/-- Functional equality of the transition probability kernels `modifiedErdosRenyiKernel` and
`graphExpKernel` on `SimpleGraph V`. -/
theorem modifiedErdosRenyiKernel_eq_graphExpKernel {V : Type*} [Fintype V] (A : ℕ) (ε : ℝ) :
    modifiedErdosRenyiKernel (V := V) A ε = graphExpKernel (V := V) A ε := by
  funext G H
  exact modifiedErdosRenyiKernel_eq_graphExpKernel_apply A ε G H

/-- Distributional equality at the `PMF` level: for every sensitive input graph $G$, the modified
Erdős–Rényi mechanism `modifiedErdosRenyiPMF A ε G` and the graph exponential mechanism
`graphExpPMF A ε G` define identical probability mass functions on `SimpleGraph V`. -/
theorem modifiedErdosRenyiPMF_eq_graphExpPMF {V : Type*} [Fintype V]
    (A : ℕ) (ε : ℝ) (G : SimpleGraph V) :
    modifiedErdosRenyiPMF A ε G = graphExpPMF A ε G := by
  ext H
  rw [← ENNReal.ofReal_toReal ((modifiedErdosRenyiPMF A ε G).apply_ne_top H),
    ← modifiedErdosRenyiKernel_def, modifiedErdosRenyiKernel_eq_graphExpKernel_apply,
    graphExpPMF_apply]

/-- Distributional equality at the `Measure` level: for every sensitive input graph $G$,
`modifiedErdosRenyiMeasure A ε G` and `graphExpMeasure A ε G` coincide as probability measures on
`SimpleGraph V`. -/
theorem modifiedErdosRenyiMeasure_eq_graphExpMeasure {V : Type*} [Fintype V]
    (A : ℕ) (ε : ℝ) (G : SimpleGraph V) :
    modifiedErdosRenyiMeasure A ε G = graphExpMeasure A ε G := by
  rw [modifiedErdosRenyiMeasure_def, graphExpMeasure_def, modifiedErdosRenyiPMF_eq_graphExpPMF]

/-- Eventwise real probability equality between `modifiedErdosRenyiMeasure` and `graphExpMeasure`
on every subset $S \subseteq \mathrm{SimpleGraph}\,V$. -/
theorem measureReal_modifiedErdosRenyiMeasure_eq_graphExpMeasure {V : Type*} [Fintype V]
    (A : ℕ) (ε : ℝ) (G : SimpleGraph V) (S : Set (SimpleGraph V)) :
    (modifiedErdosRenyiMeasure A ε G).real S = (graphExpMeasure A ε G).real S := by
  rw [modifiedErdosRenyiMeasure_eq_graphExpMeasure]

/-- The upper-triangular $\binom{n}{2}$-step sampling distribution `algModifiedErdosRenyiPMF`
defines the exact same probability mass function on `SimpleGraph (Fin n)` as `graphExpPMF`. -/
theorem algModifiedErdosRenyiPMF_eq_graphExpPMF (n A : ℕ) (ε : ℝ) (G : SimpleGraph (Fin n)) :
    algModifiedErdosRenyiPMF n A ε G = graphExpPMF A ε G :=
  (algModifiedErdosRenyiPMF_eq_modifiedErdosRenyiPMF n A ε G).trans
    (modifiedErdosRenyiPMF_eq_graphExpPMF A ε G)

/-- Measure-level equivalence between the upper-triangular $\binom{n}{2}$-step sampling procedure
`algModifiedErdosRenyiPMF` and `graphExpMeasure` on `SimpleGraph (Fin n)`. -/
theorem algModifiedErdosRenyiMeasure_eq_graphExpMeasure (n A : ℕ) (ε : ℝ)
    (G : SimpleGraph (Fin n)) :
    (algModifiedErdosRenyiPMF n A ε G).toMeasure = graphExpMeasure A ε G := by
  rw [algModifiedErdosRenyiPMF_eq_graphExpPMF, ← graphExpMeasure_def]

/-- Probability $\mathbb{P}_k^E = \mathbb{P}[u(G, \mathcal{M}_E(G)) = -k]$ that the output of the
modified Erdős–Rényi mechanism has utility $-k$ (equivalently, lies at Fréchet–Nikodym edge
distance $k$ from $G$). -/
noncomputable def probDistanceSphereModifiedER {V : Type*} [Fintype V]
    (A : ℕ) (ε : ℝ) (G : SimpleGraph V) (k : ℕ) : ℝ :=
  (modifiedErdosRenyiMeasure A ε G).real {H : SimpleGraph V | graphUtility G H = -(k : ℤ)}

/-- Unfolding formula for `probDistanceSphereModifiedER`. -/
lemma probDistanceSphereModifiedER_def {V : Type*} [Fintype V]
    (A : ℕ) (ε : ℝ) (G : SimpleGraph V) (k : ℕ) :
    probDistanceSphereModifiedER A ε G k =
      (modifiedErdosRenyiMeasure A ε G).real
        {H : SimpleGraph V | graphUtility G H = -(k : ℤ)} := by rfl

/-- Under decidable vertex equality, `probDistanceSphereModifiedER A ε G k` equals the sum of
`modifiedErdosRenyiKernel A ε G H` over the distance sphere `distanceSphere G k`. -/
lemma probDistanceSphereModifiedER_eq_sum_distanceSphere {V : Type*} [Fintype V] [DecidableEq V]
    (A : ℕ) (ε : ℝ) (G : SimpleGraph V) (k : ℕ) :
    probDistanceSphereModifiedER A ε G k =
      ∑ H ∈ distanceSphere G k, modifiedErdosRenyiKernel A ε G H := by
  rw [probDistanceSphereModifiedER_def, ← coe_distanceSphere_eq_utility_set,
    InformationTheory.measureReal_finset_eq_sum_singleton]
  exact Finset.sum_congr rfl fun H _ ↦ modifiedErdosRenyiMeasure_real_singleton A ε G H

/-- Binomial Bernoulli-power closed form for `probDistanceSphereModifiedER`:
$\mathbb{P}_k^E = \binom{\binom{|V|}{2}}{k} p^{\binom{|V|}{2} - k} (1 - p)^k$ with
$p = \mathrm{edgeKeepProb}(A, \varepsilon)$. -/
theorem probDistanceSphereModifiedER_eq_pow {V : Type*} [Fintype V]
    (A : ℕ) (ε : ℝ) (G : SimpleGraph V) (k : ℕ) :
    probDistanceSphereModifiedER A ε G k =
      (((Fintype.card V).choose 2).choose k : ℝ) *
        edgeKeepProb A ε ^ ((Fintype.card V).choose 2 - k) *
        (1 - edgeKeepProb A ε) ^ k := by
  have hset :
      {H : SimpleGraph V | graphUtility G H = -(k : ℤ)} =
        {H : SimpleGraph V | graphEdgeDist G H = k} := by
    ext H
    simp [graphUtility_eq_neg_graphEdgeDist]
  rw [probDistanceSphereModifiedER_def, hset, modifiedErdosRenyiMeasure_def,
    modifiedErdosRenyiPMF_def, paramModifiedErdosRenyi_prob_graphEdgeDist_eq,
    coe_edgeKeepProbUnit]

/-- Equality of utility-sphere probabilities $\mathbb{P}_k^E = \mathbb{P}_k^{\mathcal{G}}$ between
the modified Erdős–Rényi mechanism and the graph exponential mechanism for every $k \in \mathbb{N}$.
-/
theorem probDistanceSphereModifiedER_eq_probDistanceSphereGraphExp {V : Type*} [Fintype V]
    (A : ℕ) (ε : ℝ) (G : SimpleGraph V) (k : ℕ) :
    probDistanceSphereModifiedER A ε G k = probDistanceSphereGraphExp A ε G k := by
  rw [probDistanceSphereModifiedER_def, probDistanceSphereGraphExp_def,
    modifiedErdosRenyiMeasure_eq_graphExpMeasure]

/-- Logarithmic expansion of the normalized Bernoulli distance-sphere factor
$p^{\binom{|V|}{2} - k} (1 - p)^k$ for $p \in (0, 1)$ and $k \le \binom{|V|}{2}$. -/
theorem log_bernoulli_distanceSphere_factor {V : Type*} [Fintype V] {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) {k : ℕ} (hk : k ≤ (Fintype.card V).choose 2) :
    Real.log (p ^ ((Fintype.card V).choose 2 - k) * (1 - p) ^ k) =
      ((Fintype.card V).choose 2 - (k : ℝ)) * Real.log p + (k : ℝ) * Real.log (1 - p) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  rw [Real.log_mul (pow_pos hp₀ _).ne' (pow_pos h1p _).ne', Real.log_pow, Real.log_pow,
    Nat.cast_sub hk]

/-- Logarithmic expansion of the normalized exponential distance-sphere factor
$\exp(-\varepsilon k / A) / (1 + \exp(-\varepsilon / A))^{\binom{|V|}{2}}$. -/
theorem log_exp_distanceSphere_factor (V : Type*) [Fintype V] (A : ℕ) (ε : ℝ) (k : ℕ) :
    Real.log (Real.exp (-ε * (k : ℝ) / (A : ℝ)) /
        (1 + Real.exp (-ε / (A : ℝ))) ^ (Fintype.card V).choose 2) =
      -((Fintype.card V).choose 2 : ℝ) * Real.log (1 + Real.exp (-ε / (A : ℝ))) -
        (k : ℝ) * ε / (A : ℝ) := by
  have hden : (0 : ℝ) < 1 + Real.exp (-ε / (A : ℝ)) := by positivity
  rw [Real.log_div (Real.exp_pos _).ne' (pow_pos hden _).ne', Real.log_exp, Real.log_pow]
  ring

/-- On $|V| \ge 2$ vertices with $p > 0$, the $k = 0$ logarithmic sphere equation
$-\binom{|V|}{2} \log(1 + \exp(-\varepsilon / A)) = \binom{|V|}{2} \log p$ holds if and only if
$p = \mathrm{edgeKeepProb}(A, \varepsilon)$. -/
theorem neg_choose_two_mul_log_eq_iff_edgeKeepProb {V : Type*} [Fintype V]
    (hV : 2 ≤ Fintype.card V) {p : ℝ} (hp : 0 < p) (A : ℕ) (ε : ℝ) :
    -((Fintype.card V).choose 2 : ℝ) * Real.log (1 + Real.exp (-ε / (A : ℝ))) =
        ((Fintype.card V).choose 2 : ℝ) * Real.log p ↔
      p = edgeKeepProb A ε := by
  have hm_ne : ((Fintype.card V).choose 2 : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hV).ne'
  have hlog_inv :
      -Real.log (1 + Real.exp (-ε / (A : ℝ))) = Real.log (edgeKeepProb A ε) := by
    rw [edgeKeepProb_def, one_div, Real.log_inv]
  have hmul :
      -((Fintype.card V).choose 2 : ℝ) * Real.log (1 + Real.exp (-ε / (A : ℝ))) =
        ((Fintype.card V).choose 2 : ℝ) * Real.log (edgeKeepProb A ε) := by
    rw [← hlog_inv]
    ring
  rw [hmul, mul_right_inj' hm_ne, eq_comm,
    Real.log_injOn_pos.eq_iff hp (edgeKeepProb_pos A ε)]

/-- Uniqueness of the edge retention probability at $k = 0$: on any finite vertex type with
$|V| \ge 2$ (so $\binom{|V|}{2} > 0$), a parametric modified Erdős–Rényi model with parameter
$p \in [0, 1]$ matches `probDistanceSphereGraphExp A ε G 0` at utility $0$ if and only if
$p = \mathrm{edgeKeepProb}(A, \varepsilon)$. -/
theorem paramModifiedErdosRenyi_prob_utility_zero_eq_iff {V : Type*} [Fintype V]
    (hV : 2 ≤ Fintype.card V) (p : unitInterval) (A : ℕ) (ε : ℝ) (G : SimpleGraph V) :
    ((paramModifiedErdosRenyiPMF p G).toMeasure).real
        {H : SimpleGraph V | graphUtility G H = 0} =
      probDistanceSphereGraphExp A ε G 0 ↔ (p : ℝ) = edgeKeepProb A ε := by
  let m : ℕ := (Fintype.card V).choose 2
  have hm_ne : m ≠ 0 := (Nat.choose_pos hV).ne'
  have hset :
      {H : SimpleGraph V | graphUtility G H = 0} =
        {H : SimpleGraph V | graphEdgeDist G H = 0} := by
    ext H
    simp [graphUtility_eq_neg_graphEdgeDist]
  have hLHS :
      ((paramModifiedErdosRenyiPMF p G).toMeasure).real
          {H : SimpleGraph V | graphUtility G H = 0} = (p : ℝ) ^ m := by
    rw [hset, paramModifiedErdosRenyi_prob_graphEdgeDist_eq]
    simp [m]
  have hRHS : probDistanceSphereGraphExp A ε G 0 = edgeKeepProb A ε ^ m := by
    rw [probDistanceSphereGraphExp_eq, edgeKeepProb_def, div_pow, one_pow]
    simp [m]
  rw [hLHS, hRHS]
  exact pow_left_inj₀ (unitInterval.nonneg p) (edgeKeepProb_pos A ε).le hm_ne

/-- On $|V| \ge 2$ vertices, `paramModifiedErdosRenyiPMF p G` matches all utility-sphere
probabilities `probDistanceSphereGraphExp A ε G k` ($k \in \mathbb{N}$) if and only if
`p = edgeKeepProbUnit A ε`. -/
theorem forall_prob_utility_paramModifiedErdosRenyi_eq_iff {V : Type*} [Fintype V]
    (hV : 2 ≤ Fintype.card V) (p : unitInterval) (A : ℕ) (ε : ℝ) (G : SimpleGraph V) :
    (∀ k : ℕ,
        ((paramModifiedErdosRenyiPMF p G).toMeasure).real
            {H : SimpleGraph V | graphUtility G H = -(k : ℤ)} =
          probDistanceSphereGraphExp A ε G k) ↔
      p = edgeKeepProbUnit A ε := by
  refine ⟨fun h ↦ Subtype.ext ?_, ?_⟩
  · have h0 := h 0
    simp only [Nat.cast_zero, neg_zero] at h0
    rw [coe_edgeKeepProbUnit]
    exact (paramModifiedErdosRenyi_prob_utility_zero_eq_iff hV p A ε G).mp h0
  · rintro rfl k
    rw [← modifiedErdosRenyiPMF_def, ← modifiedErdosRenyiMeasure_def,
      ← probDistanceSphereModifiedER_def,
      probDistanceSphereModifiedER_eq_probDistanceSphereGraphExp]

/-- Measure-level uniqueness characterization on $|V| \ge 2$ vertices: the parametric modified
Erdős–Rényi distribution `(paramModifiedErdosRenyiPMF p G).toMeasure` equals
`graphExpMeasure A ε G` if and only if `p = edgeKeepProbUnit A ε`. -/
theorem paramModifiedErdosRenyiMeasure_eq_graphExpMeasure_iff {V : Type*} [Fintype V]
    (hV : 2 ≤ Fintype.card V) (p : unitInterval) (A : ℕ) (ε : ℝ) (G : SimpleGraph V) :
    (paramModifiedErdosRenyiPMF p G).toMeasure = graphExpMeasure A ε G ↔
      p = edgeKeepProbUnit A ε := by
  refine ⟨fun hEq ↦ Subtype.ext ?_, ?_⟩
  · have h0 :
        ((paramModifiedErdosRenyiPMF p G).toMeasure).real
            {H : SimpleGraph V | graphUtility G H = 0} =
          probDistanceSphereGraphExp A ε G 0 := by
      rw [hEq, probDistanceSphereGraphExp_def]
      simp
    rw [coe_edgeKeepProbUnit]
    exact (paramModifiedErdosRenyi_prob_utility_zero_eq_iff hV p A ε G).mp h0
  · rintro rfl
    rw [← modifiedErdosRenyiPMF_def, ← modifiedErdosRenyiMeasure_def]
    exact modifiedErdosRenyiMeasure_eq_graphExpMeasure A ε G

/-- At $\varepsilon = 0$, the graph exponential mechanism assigns uniform probability
$(1 / 2)^{\binom{|V|}{2}}$ to every candidate graph $H$, independent of the input graph $G$. -/
theorem graphExpKernel_zero_eps {V : Type*} [Fintype V] (A : ℕ) (G H : SimpleGraph V) :
    graphExpKernel A 0 G H = (1 / 2 : ℝ) ^ (Fintype.card V).choose 2 :=
  (modifiedErdosRenyiKernel_eq_graphExpKernel_apply A 0 G H).symm.trans
    (modifiedErdosRenyiKernel_zero_eps A G H)

/-- At $\varepsilon = 0$, the output law `graphExpMeasure A 0 G` of the graph exponential mechanism
coincides with Mathlib's uniform Erdős–Rényi random graph `SimpleGraph.binomialRandom V (1 / 2)`
for every sensitive input graph $G$. -/
theorem graphExpMeasure_zero_eps {V : Type*} [Fintype V] (A : ℕ) (G : SimpleGraph V) :
    graphExpMeasure A 0 G =
      SimpleGraph.binomialRandom V ⟨1 / 2, by constructor <;> norm_num⟩ :=
  (modifiedErdosRenyiMeasure_eq_graphExpMeasure A 0 G).symm.trans
    (modifiedErdosRenyiMeasure_zero_eps A G)

/-- At $\varepsilon = 0$, any two input graphs $G, G'$ produce identical output distributions under
both `graphExpMeasure` and `modifiedErdosRenyiMeasure`. -/
theorem graphExpMeasure_zero_eps_indep {V : Type*} [Fintype V]
    (A : ℕ) (G G' : SimpleGraph V) :
    graphExpMeasure A 0 G = graphExpMeasure A 0 G' ∧
      modifiedErdosRenyiMeasure A 0 G = modifiedErdosRenyiMeasure A 0 G' := by
  refine ⟨?_, ?_⟩
  · rw [graphExpMeasure_zero_eps, graphExpMeasure_zero_eps]
  · rw [modifiedErdosRenyiMeasure_zero_eps, modifiedErdosRenyiMeasure_zero_eps]

/-- As $\varepsilon \to \infty$ (with $A > 0$), the probability that the graph exponential mechanism
outputs its unmodified sensitive input graph $G$ converges to $1$. -/
theorem tendsto_graphExpKernel_self_atTop {V : Type*} [Fintype V] {A : ℕ}
    (hA : 0 < A) (G : SimpleGraph V) :
    Filter.Tendsto (fun ε ↦ graphExpKernel A ε G G) Filter.atTop (nhds 1) := by
  simpa only [modifiedErdosRenyiKernel_eq_graphExpKernel_apply] using
    tendsto_modifiedErdosRenyiKernel_self_atTop hA G

/-- As $\varepsilon \to \infty$ (with $A > 0$), the probability that the graph exponential mechanism
outputs any candidate graph $H \ne G$ converges to $0$. -/
theorem tendsto_graphExpKernel_of_ne_atTop {V : Type*} [Fintype V] {A : ℕ}
    (hA : 0 < A) {G H : SimpleGraph V} (hGH : H ≠ G) :
    Filter.Tendsto (fun ε ↦ graphExpKernel A ε G H) Filter.atTop (nhds 0) := by
  simpa only [modifiedErdosRenyiKernel_eq_graphExpKernel_apply] using
    tendsto_modifiedErdosRenyiKernel_of_ne_atTop hA hGH

end DistributionalEquivalence

/-! ### 2. Differential privacy of the modified Erdős–Rényi mechanism -/

section ModifiedErdosRenyiPrivacy

/-- Pointwise multiplicative differential privacy inequality for `modifiedErdosRenyiKernel` on
$A$-edge-adjacent graphs when $A > 0$ and $\varepsilon \ge 0$. -/
theorem modifiedErdosRenyiKernel_le_exp_mul {V : Type*} [Fintype V] {A : ℕ} {ε : ℝ}
    (hA : 0 < A) (hε : 0 ≤ ε) {G G' : SimpleGraph V} (hAdj : EdgeAdjacent A G G')
    (H : SimpleGraph V) :
    modifiedErdosRenyiKernel A ε G H ≤ Real.exp ε * modifiedErdosRenyiKernel A ε G' H := by
  rw [modifiedErdosRenyiKernel_eq_graphExpKernel_apply,
    modifiedErdosRenyiKernel_eq_graphExpKernel_apply]
  exact graphExpKernel_le_exp_mul hA hε hAdj H

/-- Pure $\varepsilon$-differential privacy of the transition kernel `modifiedErdosRenyiKernel A ε`
under $A$-edge adjacency `EdgeAdjacent A` for all $A > 0$ and $\varepsilon \ge 0$. -/
theorem isPureDP_modifiedErdosRenyiKernel {V : Type*} [Fintype V] {A : ℕ} {ε : ℝ}
    (hA : 0 < A) (hε : 0 ≤ ε) :
    InformationTheory.IsPureDP (EdgeAdjacent (V := V) A) (modifiedErdosRenyiKernel A ε) ε := by
  rw [modifiedErdosRenyiKernel_eq_graphExpKernel]
  exact isPureDP_graphExpKernel hA hε

/-- Measure-valued pure $\varepsilon$-differential privacy of `modifiedErdosRenyiMeasure A ε` under
`EdgeAdjacent A` for all $A > 0$ and $\varepsilon \ge 0$. -/
theorem isDiffPrivateMeasure_modifiedErdosRenyiMeasure {V : Type*} [Fintype V] {A : ℕ} {ε : ℝ}
    (hA : 0 < A) (hε : 0 ≤ ε) :
    IsDiffPrivateMeasure (EdgeAdjacent (V := V) A) ε (modifiedErdosRenyiMeasure A ε) := by
  have hEq : modifiedErdosRenyiMeasure (V := V) A ε = graphExpMeasure (V := V) A ε :=
    funext (modifiedErdosRenyiMeasure_eq_graphExpMeasure A ε)
  rw [hEq]
  exact isDiffPrivateMeasure_graphExpMeasure hA hε

/-- Eventwise pure $\varepsilon$-differential privacy inequality for `modifiedErdosRenyiMeasure` on
every subset $S \subseteq \mathrm{SimpleGraph}\,V$. -/
theorem measureReal_modifiedErdosRenyiMeasure_le {V : Type*} [Fintype V] {A : ℕ} {ε : ℝ}
    (hA : 0 < A) (hε : 0 ≤ ε) {G G' : SimpleGraph V} (hAdj : EdgeAdjacent A G G')
    (S : Set (SimpleGraph V)) :
    (modifiedErdosRenyiMeasure A ε G).real S ≤
      Real.exp ε * (modifiedErdosRenyiMeasure A ε G').real S :=
  (isDiffPrivateMeasure_modifiedErdosRenyiMeasure hA hε).measureReal_le hAdj
    MeasurableSet.of_discrete

/-- Measure-valued pure $\varepsilon$-differential privacy of the upper-triangular
$\binom{n}{2}$-step sampling distribution `algModifiedErdosRenyiPMF` on `SimpleGraph (Fin n)`. -/
theorem isDiffPrivateMeasure_algModifiedErdosRenyi {n A : ℕ} {ε : ℝ}
    (hA : 0 < A) (hε : 0 ≤ ε) :
    IsDiffPrivateMeasure (EdgeAdjacent (V := Fin n) A) ε
      (fun G ↦ (algModifiedErdosRenyiPMF n A ε G).toMeasure) := by
  have hEq :
      (fun G ↦ (algModifiedErdosRenyiPMF n A ε G).toMeasure) =
        modifiedErdosRenyiMeasure (V := Fin n) A ε := by
    funext G
    rw [algModifiedErdosRenyiPMF_eq_modifiedErdosRenyiPMF, modifiedErdosRenyiMeasure_def]
  rw [hEq]
  exact isDiffPrivateMeasure_modifiedErdosRenyiMeasure hA hε

/-- Random-variable $\varepsilon$-edge differential privacy (`IsGraphEdgeDP`) for any measurable
mechanism $M : \mathrm{SimpleGraph}\,V \to \Omega \to \mathrm{SimpleGraph}\,V$ on $(\Omega, P)$
whose pushforward law $P.\mathrm{map}(M G)$ equals `modifiedErdosRenyiMeasure A ε G` for every $G$.
-/
theorem isGraphEdgeDP_of_map_eq_modifiedErdosRenyiMeasure {V Ω : Type*} [Fintype V]
    [MeasurableSpace Ω] {P : Measure Ω} {A : ℕ} {ε : ℝ}
    {M : SimpleGraph V → Ω → SimpleGraph V}
    (hA : 0 < A) (hε : 0 ≤ ε) (hMeas : ∀ G, Measurable (M G))
    (hLaw : ∀ G, P.map (M G) = modifiedErdosRenyiMeasure A ε G) :
    IsGraphEdgeDP P A ε M :=
  isGraphEdgeDP_of_map_eq_graphExpMeasure hA hε hMeas fun G ↦
    (hLaw G).trans (modifiedErdosRenyiMeasure_eq_graphExpMeasure A ε G)

private lemma measurable_graphEquivEdgeProfile_symm {V : Type*} :
    Measurable (graphEquivEdgeProfile V).symm := by
  rw [SimpleGraph.measurable_iff_adj]
  intro u v
  by_cases huv : u = v
  · subst huv
    simp only [SimpleGraph.irrefl]
    exact measurable_const
  · simp_rw [adj_graphEquivEdgeProfile_symm _ huv]
    exact (Measurable.of_discrete (f := fun b : Bool ↦ b = true)).comp (measurable_pi_apply _)

/-- Product probability measure on the independent Boolean edge-coin sample space
`SimpleGraph V → OffDiagPair V → Bool`, drawing for each input graph $G$ an independent family of
$\binom{|V|}{2}$ Bernoulli edge decisions `edgeTrialPMF (edgeKeepProbUnit A ε) G e`. -/
noncomputable def modifiedErdosRenyiSampleMeasure {V : Type*} [Fintype V] (A : ℕ) (ε : ℝ) :
    Measure (SimpleGraph V → OffDiagPair V → Bool) := by
  classical
  exact Measure.pi fun G : SimpleGraph V ↦
    (ProbabilityTheory.prodPMF fun e : OffDiagPair V ↦
      edgeTrialPMF (edgeKeepProbUnit A ε) G e).toMeasure

/-- `modifiedErdosRenyiSampleMeasure A ε` is a probability measure on the edge-coin sample space
`SimpleGraph V → OffDiagPair V → Bool`. -/
scoped instance isProbabilityMeasure_modifiedErdosRenyiSampleMeasure {V : Type*} [Fintype V]
    (A : ℕ) (ε : ℝ) :
    IsProbabilityMeasure (modifiedErdosRenyiSampleMeasure (V := V) A ε) := by
  classical
  dsimp [modifiedErdosRenyiSampleMeasure]
  infer_instance

/-- Random-variable realization of the modified Erdős–Rényi mechanism on the edge-coin sample space
`SimpleGraph V → OffDiagPair V → Bool`, reconstructing the private output graph from the
$\binom{|V|}{2}$ Boolean coin outcomes `ω G` via `(graphEquivEdgeProfile V).symm`. -/
noncomputable def modifiedErdosRenyiRV {V : Type*} (G : SimpleGraph V)
    (ω : SimpleGraph V → OffDiagPair V → Bool) : SimpleGraph V :=
  (graphEquivEdgeProfile V).symm (ω G)

/-- Unfolding formula for `modifiedErdosRenyiRV`. -/
lemma modifiedErdosRenyiRV_def {V : Type*} (G : SimpleGraph V)
    (ω : SimpleGraph V → OffDiagPair V → Bool) :
    modifiedErdosRenyiRV G ω = (graphEquivEdgeProfile V).symm (ω G) := by rfl

/-- Each map `modifiedErdosRenyiRV G` from the edge-coin sample space to `SimpleGraph V` is
measurable. -/
lemma measurable_modifiedErdosRenyiRV {V : Type*} (G : SimpleGraph V) :
    Measurable (modifiedErdosRenyiRV G) :=
  measurable_graphEquivEdgeProfile_symm.comp (measurable_pi_apply G)

/-- Under `modifiedErdosRenyiSampleMeasure A ε`, the pushforward distribution of
`modifiedErdosRenyiRV G` equals `modifiedErdosRenyiMeasure A ε G`. -/
@[simp]
lemma map_modifiedErdosRenyiRV {V : Type*} [Fintype V] (A : ℕ) (ε : ℝ) (G : SimpleGraph V) :
    (modifiedErdosRenyiSampleMeasure A ε).map (modifiedErdosRenyiRV G) =
      modifiedErdosRenyiMeasure A ε G := by
  classical
  let Q : SimpleGraph V → PMF (OffDiagPair V → Bool) := fun G' ↦
    ProbabilityTheory.prodPMF fun e : OffDiagPair V ↦
      edgeTrialPMF (edgeKeepProbUnit A ε) G' e
  have hEval :
      (modifiedErdosRenyiSampleMeasure A ε).map (fun ω ↦ ω G) = (Q G).toMeasure := by
    change (Measure.pi fun G' ↦ (Q G').toMeasure).map (fun ω ↦ ω G) = (Q G).toMeasure
    exact (measurePreserving_eval (fun G' ↦ (Q G').toMeasure) G).map_eq
  calc
    (modifiedErdosRenyiSampleMeasure A ε).map (modifiedErdosRenyiRV G)
      = ((modifiedErdosRenyiSampleMeasure A ε).map (fun ω ↦ ω G)).map
          (graphEquivEdgeProfile V).symm :=
          (Measure.map_map measurable_graphEquivEdgeProfile_symm (measurable_pi_apply G)).symm
    _ = ((Q G).toMeasure).map (graphEquivEdgeProfile V).symm := by rw [hEval]
    _ = ((Q G).map (graphEquivEdgeProfile V).symm).toMeasure := by
          rw [PMF.toMeasure_map _ _ measurable_graphEquivEdgeProfile_symm]
    _ = modifiedErdosRenyiMeasure A ε G := by
          rw [modifiedErdosRenyiMeasure_def, modifiedErdosRenyiPMF_def,
            paramModifiedErdosRenyiPMF_eq_map_prodPMF]

/-- Under `modifiedErdosRenyiSampleMeasure A ε`, for every input graph $G$, the $\binom{|V|}{2}$
Boolean edge coin flips `fun ω ↦ ω G e` indexed by `e : OffDiagPair V` are mutually independent. -/
theorem iIndepFun_edgeCoins_modifiedErdosRenyiSampleMeasure {V : Type*} [Fintype V]
    (A : ℕ) (ε : ℝ) (G : SimpleGraph V) :
    ProbabilityTheory.iIndepFun
      (fun (e : OffDiagPair V) (ω : SimpleGraph V → OffDiagPair V → Bool) ↦ ω G e)
      (modifiedErdosRenyiSampleMeasure A ε) := by
  classical
  have hm : ∀ e : OffDiagPair V,
      AEMeasurable (fun ω : SimpleGraph V → OffDiagPair V → Bool ↦ ω G e)
        (modifiedErdosRenyiSampleMeasure A ε) :=
    fun e ↦ ((measurable_pi_apply e).comp (measurable_pi_apply G)).aemeasurable
  have hmH : ∀ e : OffDiagPair V,
      AEMeasurable (fun H : SimpleGraph V ↦ graphEquivEdgeProfile V H e)
        (modifiedErdosRenyiMeasure A ε G) :=
    fun _ ↦ Measurable.of_discrete.aemeasurable
  rw [ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map hm]
  have hind := (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map hmH).mp
    (iIndepFun_edgeIndicator_modifiedErdosRenyi A ε G)
  have hLHS :
      (modifiedErdosRenyiSampleMeasure A ε).map (fun ω (e : OffDiagPair V) ↦ ω G e) =
        (modifiedErdosRenyiMeasure A ε G).map
          (fun H (e : OffDiagPair V) ↦ graphEquivEdgeProfile V H e) := by
    rw [← map_modifiedErdosRenyiRV A ε G,
      Measure.map_map Measurable.of_discrete (measurable_modifiedErdosRenyiRV G)]
    congr 1
    funext ω e
    simp [modifiedErdosRenyiRV]
  have hRHS :
      (fun e : OffDiagPair V ↦
          (modifiedErdosRenyiSampleMeasure A ε).map (fun ω ↦ ω G e)) =
        fun e : OffDiagPair V ↦
          (modifiedErdosRenyiMeasure A ε G).map (fun H ↦ graphEquivEdgeProfile V H e) := by
    funext e
    rw [← map_modifiedErdosRenyiRV A ε G,
      Measure.map_map Measurable.of_discrete (measurable_modifiedErdosRenyiRV G)]
    congr 1
    funext ω
    simp [modifiedErdosRenyiRV]
  rw [hLHS, hRHS, hind]

/-- Concrete edge-coin random-variable realization of the modified Erdős–Rényi mechanism satisfying
`IsGraphEdgeDP` for all $A > 0$ and $\varepsilon \ge 0$. -/
theorem isGraphEdgeDP_modifiedErdosRenyiRV {V : Type*} [Fintype V] {A : ℕ} {ε : ℝ}
    (hA : 0 < A) (hε : 0 ≤ ε) :
    IsGraphEdgeDP (modifiedErdosRenyiSampleMeasure (V := V) A ε) A ε modifiedErdosRenyiRV :=
  isGraphEdgeDP_of_map_eq_modifiedErdosRenyiMeasure hA hε
    measurable_modifiedErdosRenyiRV (map_modifiedErdosRenyiRV A ε)

/-- Post-processing invariance for `modifiedErdosRenyiRV`: computing any summary function
$h : \mathrm{SimpleGraph}\,V \to Z$ into a measurable space $Z$ (requiring no measurability
hypothesis on $h$) preserves pure $\varepsilon$-differential privacy for $A > 0$ and
$\varepsilon \ge 0$. -/
theorem isDiffPrivateRV_postProcess_modifiedErdosRenyiRV {V Z : Type*} [Fintype V]
    [MeasurableSpace Z] {A : ℕ} {ε : ℝ} (hA : 0 < A) (hε : 0 ≤ ε) (h : SimpleGraph V → Z) :
    IsDiffPrivateRV (modifiedErdosRenyiSampleMeasure (V := V) A ε) (EdgeAdjacent A) ε
      (fun G ω ↦ h (modifiedErdosRenyiRV G ω)) :=
  (isGraphEdgeDP_modifiedErdosRenyiRV hA hε).postProcess h

end ModifiedErdosRenyiPrivacy

/-! ### 3. Graph Laplacian spectrum privatization, budget calibration, and spectral error -/

section LaplacianSpectralPrivacy

/-- Structural characterization of the real combinatorial graph Laplacian $L(G)$: it is symmetric,
is positive semidefinite, equals the difference $D(G) - Z(G)$ between the diagonal degree matrix and
the $\{0, 1\}$ adjacency matrix, and annihilates the all-ones vector. -/
theorem lapMatrix_eq_degMatrix_sub_adjMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.lapMatrix ℝ).IsSymm ∧ (G.lapMatrix ℝ).PosSemidef ∧
      G.lapMatrix ℝ = G.degMatrix ℝ - G.adjMatrix ℝ ∧
      G.lapMatrix ℝ *ᵥ 1 = 0 :=
  ⟨G.isSymm_lapMatrix ℝ, G.posSemidef_lapMatrix ℝ, rfl, G.lapMatrix_mulVec_one_eq_zero ℝ⟩

/-- On any nonempty finite vertex set ($|V| > 0$), the smallest ascending Laplacian eigenvalue
$\lambda_1(G)$ vanishes identically and is therefore independent of the underlying graph. -/
theorem ascLapEigenvalue_zero_eq_zero_and_indep {V : Type*} [Fintype V]
    (h0 : 0 < Fintype.card V) (G G' : SimpleGraph V) :
    G.ascLapEigenvalue ⟨0, h0⟩ = 0 ∧
      G.ascLapEigenvalue ⟨0, h0⟩ = G'.ascLapEigenvalue ⟨0, h0⟩ := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp h0
  have hG : G.ascLapEigenvalue ⟨0, h0⟩ = 0 := G.ascLapEigenvalue_zero
  have hG' : G'.ascLapEigenvalue ⟨0, h0⟩ = 0 := G'.ascLapEigenvalue_zero
  exact ⟨hG, hG.trans hG'.symm⟩

/-- Because $\lambda_1(G) = 0$ is graph-independent on any nonempty finite vertex type, its global
sensitivity with respect to `EdgeAdjacent A` is $0$. -/
theorem hasSensitivity_ascLapEigenvalue_zero {V : Type*} [Fintype V]
    (h0 : 0 < Fintype.card V) (A : ℕ) :
    InformationTheory.HasSensitivity (EdgeAdjacent (V := V) A)
      (fun (G : SimpleGraph V) (_ : Unit) ↦ G.ascLapEigenvalue ⟨0, h0⟩) 0 := by
  rw [InformationTheory.hasSensitivity_iff]
  intro G₁ G₂ _ _
  rw [(ascLapEigenvalue_zero_eq_zero_and_indep h0 G₁ G₂).2, sub_self, abs_zero]

/-- The nontrivial ascending Laplacian spectrum $(\lambda_2(G), \dots, \lambda_n(G))$ of a finite
simple graph $G$ on $V$, indexed by `Fin (Fintype.card V - 1)`. -/
noncomputable def nontrivialLapSpectrum {V : Type*} [Fintype V]
    (G : SimpleGraph V) : Fin (Fintype.card V - 1) → ℝ :=
  fun i ↦ G.ascLapEigenvalue ⟨i.1 + 1, by omega⟩

/-- Unfolding formula for `nontrivialLapSpectrum`. -/
lemma nontrivialLapSpectrum_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    nontrivialLapSpectrum G = fun i ↦ G.ascLapEigenvalue ⟨i.1 + 1, by omega⟩ := by rfl

/-- Pointwise evaluation of `nontrivialLapSpectrum G` in terms of `SimpleGraph.ascLapEigenvalue`. -/
@[simp, grind =]
lemma nontrivialLapSpectrum_apply {V : Type*} [Fintype V] (G : SimpleGraph V)
    (i : Fin (Fintype.card V - 1)) :
    nontrivialLapSpectrum G i = G.ascLapEigenvalue ⟨i.1 + 1, by omega⟩ := by rfl

/-- Every nontrivial Laplacian eigenvalue $\lambda_{i+2}(G)$ is nonnegative. -/
theorem nontrivialLapSpectrum_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V)
    (i : Fin (Fintype.card V - 1)) :
    0 ≤ nontrivialLapSpectrum G i :=
  G.ascLapEigenvalue_nonneg ⟨i.1 + 1, by omega⟩

/-- The nontrivial Laplacian spectrum `nontrivialLapSpectrum G` is monotone nondecreasing:
$\lambda_2(G) \le \dots \le \lambda_n(G)$. -/
theorem monotone_nontrivialLapSpectrum {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Monotone (nontrivialLapSpectrum G) := by
  intro i j hij
  rw [nontrivialLapSpectrum_apply, nontrivialLapSpectrum_apply]
  exact G.ascLapEigenvalue_mono (by simp only [Fin.mk_le_mk]; omega)

/-- For $|V| \ge 2$, the initial entry of `nontrivialLapSpectrum G` equals the algebraic
connectivity $\lambda_2(G) = a(G)$. -/
theorem nontrivialLapSpectrum_zero_eq_algebraicConnectivity {V : Type*} [Fintype V]
    (hV : 2 ≤ Fintype.card V) (G : SimpleGraph V) :
    nontrivialLapSpectrum G ⟨0, by omega⟩ = G.algebraicConnectivity := by
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hV
  simpa only [nontrivialLapSpectrum_apply, zero_add] using
    G.ascLapEigenvalue_one_eq_algebraicConnectivity

/-- For $|V| \ge 2$, the final entry of `nontrivialLapSpectrum G` equals the maximum Laplacian
eigenvalue $\lambda_n(G) = \lambda_{\max}(G)$. -/
theorem nontrivialLapSpectrum_last_eq_maxLapEigenvalue {V : Type*} [Fintype V]
    (hV : 2 ≤ Fintype.card V) (G : SimpleGraph V) :
    nontrivialLapSpectrum G ⟨Fintype.card V - 2, by omega⟩ = G.maxLapEigenvalue := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  rw [nontrivialLapSpectrum_apply, ← G.ascLapEigenvalue_last_eq_maxLapEigenvalue]
  congr 1
  ext
  dsimp
  omega

/-- Every entry of `nontrivialLapSpectrum G` is bounded above by `G.maxLapEigenvalue`. -/
theorem nontrivialLapSpectrum_le_maxLapEigenvalue {V : Type*} [Fintype V] (G : SimpleGraph V)
    (i : Fin (Fintype.card V - 1)) :
    nontrivialLapSpectrum G i ≤ G.maxLapEigenvalue := by
  have hV : 2 ≤ Fintype.card V := by
    have hi := i.isLt
    omega
  rw [← nontrivialLapSpectrum_last_eq_maxLapEigenvalue hV G]
  exact monotone_nontrivialLapSpectrum G (by simp only [Fin.le_def]; omega)

/-- Privatized nontrivial Laplacian spectrum distribution on $\mathbb{R}^{|V| - 1}$, obtained by
sampling a private graph from `modifiedErdosRenyiMeasure A ε G` and computing its nontrivial
Laplacian eigenvalues `nontrivialLapSpectrum` via post-processing. -/
noncomputable def privateLapSpectrumMeasure {V : Type*} [Fintype V]
    (A : ℕ) (ε : ℝ) (G : SimpleGraph V) : Measure (Fin (Fintype.card V - 1) → ℝ) :=
  (modifiedErdosRenyiMeasure A ε G).map nontrivialLapSpectrum

/-- Unfolding formula for `privateLapSpectrumMeasure`. -/
lemma privateLapSpectrumMeasure_def {V : Type*} [Fintype V]
    (A : ℕ) (ε : ℝ) (G : SimpleGraph V) :
    privateLapSpectrumMeasure A ε G =
      (modifiedErdosRenyiMeasure A ε G).map nontrivialLapSpectrum := by rfl

/-- `privateLapSpectrumMeasure A ε G` is a probability measure on
`Fin (Fintype.card V - 1) → ℝ`. -/
scoped instance isProbabilityMeasure_privateLapSpectrumMeasure {V : Type*} [Fintype V]
    (A : ℕ) (ε : ℝ) (G : SimpleGraph V) :
    IsProbabilityMeasure (privateLapSpectrumMeasure A ε G) := by
  refine ⟨?_⟩
  rw [privateLapSpectrumMeasure_def,
    Measure.map_apply Measurable.of_discrete MeasurableSet.univ, Set.preimage_univ, measure_univ]

/-- Equivalence of privatized Laplacian spectrum laws: `privateLapSpectrumMeasure A ε G` coincides
with pushing forward `graphExpMeasure A ε G` by `nontrivialLapSpectrum`. -/
theorem privateLapSpectrumMeasure_eq_map_graphExpMeasure {V : Type*} [Fintype V]
    (A : ℕ) (ε : ℝ) (G : SimpleGraph V) :
    privateLapSpectrumMeasure A ε G = (graphExpMeasure A ε G).map nontrivialLapSpectrum := by
  rw [privateLapSpectrumMeasure_def, modifiedErdosRenyiMeasure_eq_graphExpMeasure]

/-- Pure $\varepsilon$-differential privacy of `privateLapSpectrumMeasure A ε` under
`EdgeAdjacent A` for all $A > 0$ and $\varepsilon \ge 0$, established by immunity of
`modifiedErdosRenyiMeasure` to post-processing. -/
theorem isDiffPrivateMeasure_privateLapSpectrumMeasure {V : Type*} [Fintype V] {A : ℕ} {ε : ℝ}
    (hA : 0 < A) (hε : 0 ≤ ε) :
    IsDiffPrivateMeasure (EdgeAdjacent (V := V) A) ε (privateLapSpectrumMeasure A ε) :=
  (isDiffPrivateMeasure_modifiedErdosRenyiMeasure hA hε).postProcess_graph nontrivialLapSpectrum

/-- Random-variable post-processing guarantee for Laplacian spectrum release: for any graph
mechanism $M : \mathrm{SimpleGraph}\,V \to \Omega \to \mathrm{SimpleGraph}\,V$ satisfying
`IsGraphEdgeDP P A ε M`, computing `nontrivialLapSpectrum (M G ω)` satisfies
`IsDiffPrivateRV P (EdgeAdjacent A) ε`. -/
theorem isDiffPrivateRV_nontrivialLapSpectrum {V Ω : Type*} [Fintype V] [MeasurableSpace Ω]
    {P : Measure Ω} {A : ℕ} {ε : ℝ} {M : SimpleGraph V → Ω → SimpleGraph V}
    (hM : IsGraphEdgeDP P A ε M) :
    IsDiffPrivateRV P (EdgeAdjacent A) ε (fun G ω ↦ nontrivialLapSpectrum (M G ω)) :=
  hM.postProcess nontrivialLapSpectrum

/-- Concrete random-variable $\varepsilon$-differential privacy for releasing the nontrivial
Laplacian spectrum of `modifiedErdosRenyiRV` on the edge-coin probability space. -/
theorem isDiffPrivateRV_nontrivialLapSpectrum_modifiedErdosRenyiRV {V : Type*} [Fintype V]
    {A : ℕ} {ε : ℝ} (hA : 0 < A) (hε : 0 ≤ ε) :
    IsDiffPrivateRV (modifiedErdosRenyiSampleMeasure (V := V) A ε) (EdgeAdjacent A) ε
      (fun G ω ↦ nontrivialLapSpectrum (modifiedErdosRenyiRV G ω)) :=
  isDiffPrivateRV_nontrivialLapSpectrum (isGraphEdgeDP_modifiedErdosRenyiRV hA hε)

/-- Sequential composition for $(|V| - 1)$ independent per-eigenvalue mechanisms (measure version):
if each coordinate mechanism `M_eig i` satisfies `IsDiffPrivateMeasure (EdgeAdjacent A) ε_bl`, then
their independent product `Measure.pi (fun i ↦ M_eig i G)` satisfies pure differential privacy at
budget `((Fintype.card V - 1 : ℕ) : ℝ) * ε_bl`. -/
theorem isDiffPrivateMeasure_perEigenvalue_pi {V : Type*} [Fintype V] {A : ℕ} {ε_bl : ℝ}
    {M_eig : Fin (Fintype.card V - 1) → SimpleGraph V → Measure ℝ}
    (hEig : ∀ i, IsDiffPrivateMeasure (EdgeAdjacent (V := V) A) ε_bl (M_eig i)) :
    IsDiffPrivateMeasure (EdgeAdjacent (V := V) A) (((Fintype.card V - 1 : ℕ) : ℝ) * ε_bl)
      (fun G ↦ Measure.pi fun i ↦ M_eig i G) := by
  have hcomp := isDiffPrivateMeasure_fin_pi hEig
  have hsum : (∑ _ : Fin (Fintype.card V - 1), ε_bl) = ((Fintype.card V - 1 : ℕ) : ℝ) * ε_bl := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rwa [hsum] at hcomp

/-- On any nonempty finite vertex set $V$, independent composition of $(|V| - 1)$ per-eigenvalue
$\varepsilon_{\mathrm{bl}}$-differentially private mechanisms protects the sensitive graph at budget
$(|V| - 1) \varepsilon_{\mathrm{bl}}$. -/
theorem isDiffPrivateMeasure_perEigenvalue_pi_nonempty {V : Type*} [Fintype V] [Nonempty V]
    {A : ℕ} {ε_bl : ℝ}
    {M_eig : Fin (Fintype.card V - 1) → SimpleGraph V → Measure ℝ}
    (hEig : ∀ i, IsDiffPrivateMeasure (EdgeAdjacent (V := V) A) ε_bl (M_eig i)) :
    IsDiffPrivateMeasure (EdgeAdjacent (V := V) A) (((Fintype.card V : ℝ) - 1) * ε_bl)
      (fun G ↦ Measure.pi fun i ↦ M_eig i G) := by
  have hsub : ((Fintype.card V - 1 : ℕ) : ℝ) = (Fintype.card V : ℝ) - 1 := by
    rw [Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  rw [← hsub]
  exact isDiffPrivateMeasure_perEigenvalue_pi hEig

/-- Random-variable sequential composition for $(|V| - 1)$ mutually independent per-eigenvalue
mechanisms on a nonempty finite vertex set $V$: if each `M_eig i` is
$\varepsilon_{\mathrm{bl}}$-differentially private and `fun i ω ↦ M_eig i G ω` are mutually
independent for every $G$, their joint tuple satisfies $((|V| - 1) \varepsilon_{\mathrm{bl}})$
differential privacy. -/
theorem isDiffPrivateRV_perEigenvalue_pi {V Ω : Type*} [Fintype V] [Nonempty V]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {A : ℕ} {ε_bl : ℝ}
    {M_eig : Fin (Fintype.card V - 1) → SimpleGraph V → Ω → ℝ}
    (hEig : ∀ i, IsDiffPrivateRV P (EdgeAdjacent (V := V) A) ε_bl (M_eig i))
    (hIndep : ∀ G, ProbabilityTheory.iIndepFun (fun i ω ↦ M_eig i G ω) P) :
    IsDiffPrivateRV P (EdgeAdjacent (V := V) A) (((Fintype.card V : ℝ) - 1) * ε_bl)
      (fun G ω i ↦ M_eig i G ω) := by
  have hcomp := isDiffPrivateRV_fin_pi hEig hIndep
  have hsum : (∑ _ : Fin (Fintype.card V - 1), ε_bl) = ((Fintype.card V : ℝ) - 1) * ε_bl := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  rwa [hsum] at hcomp

/-- Fair privacy budget calibration on a nonempty finite vertex set $V$: when
$\varepsilon = (|V| - 1) \varepsilon_{\mathrm{bl}}$ with $A > 0$ and
$\varepsilon_{\mathrm{bl}} \ge 0$, both the independent product of $(|V| - 1)$ per-eigenvalue
$\varepsilon_{\mathrm{bl}}$-DP mechanisms and the whole-graph post-processing law
`privateLapSpectrumMeasure A ε` enforce the same overall $\varepsilon$-differential privacy
guarantee for the sensitive graph. -/
theorem calibrated_lapSpectrum_privacy {V : Type*} [Fintype V] [Nonempty V] {A : ℕ}
    {ε ε_bl : ℝ} {M_eig : Fin (Fintype.card V - 1) → SimpleGraph V → Measure ℝ}
    (hA : 0 < A) (hε_bl : 0 ≤ ε_bl)
    (hCalib : ε = ((Fintype.card V : ℝ) - 1) * ε_bl)
    (hEig : ∀ i, IsDiffPrivateMeasure (EdgeAdjacent (V := V) A) ε_bl (M_eig i)) :
    IsDiffPrivateMeasure (EdgeAdjacent (V := V) A) ε (fun G ↦ Measure.pi fun i ↦ M_eig i G) ∧
      IsDiffPrivateMeasure (EdgeAdjacent (V := V) A) ε (privateLapSpectrumMeasure A ε) := by
  have hcard : (1 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have hε : 0 ≤ ε := by
    rw [hCalib]
    exact mul_nonneg (sub_nonneg.mpr hcard) hε_bl
  refine ⟨?_, isDiffPrivateMeasure_privateLapSpectrumMeasure hA hε⟩
  rw [hCalib]
  exact isDiffPrivateMeasure_perEigenvalue_pi_nonempty hEig

/-- On $|V| \ge 2$ vertices, the fair budget calibration condition
$\varepsilon = (|V| - 1) \varepsilon_{\mathrm{bl}}$ is equivalent to the per-query budget formula
$\varepsilon_{\mathrm{bl}} = \varepsilon / (|V| - 1)$ with strictly positive denominator. -/
theorem calibrated_perEigenvalue_budget_div {V : Type*} [Fintype V]
    (hV : 2 ≤ Fintype.card V) (ε ε_bl : ℝ) :
    ε = ((Fintype.card V : ℝ) - 1) * ε_bl ↔ ε_bl = ε / ((Fintype.card V : ℝ) - 1) := by
  have hcard : (2 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.ofNat_le_cast.mpr hV
  have hpos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by linarith
  rw [eq_div_iff hpos.ne', mul_comm, eq_comm]

/-! #### Guarded mean relative spectral error on connected graphs -/

/-- On any connected finite graph $G$, every nontrivial Laplacian eigenvalue
$\lambda_2(G), \dots, \lambda_n(G)$ is strictly positive. -/
theorem nontrivialLapSpectrum_pos_of_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hConn : G.Connected) (i : Fin (Fintype.card V - 1)) :
    0 < nontrivialLapSpectrum G i := by
  have hV : 2 ≤ Fintype.card V := by
    have hi := i.isLt
    omega
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hV
  have h1 : 0 < G.ascLapEigenvalue ⟨1, Fintype.one_lt_card⟩ := hConn.ascLapEigenvalue_one_pos
  have hle : G.ascLapEigenvalue ⟨1, Fintype.one_lt_card⟩ ≤
      G.ascLapEigenvalue ⟨i.1 + 1, by omega⟩ :=
    G.ascLapEigenvalue_mono (by simp only [Fin.mk_le_mk]; omega)
  exact h1.trans_le hle

/-- Every nontrivial Laplacian eigenvalue of a connected finite graph is nonzero. -/
lemma nontrivialLapSpectrum_ne_zero_of_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hConn : G.Connected) (i : Fin (Fintype.card V - 1)) :
    nontrivialLapSpectrum G i ≠ 0 :=
  (nontrivialLapSpectrum_pos_of_connected hConn i).ne'

/-- Mean relative spectral error
$\frac{1}{|V| - 1} \sum_{i=2}^{|V|}
\bigl|\frac{\tilde{\lambda}_i - \lambda_i(G)}{\lambda_i(G)}\bigr|$ between a privatized spectrum
vector `tildeLambda` and the true nontrivial Laplacian spectrum `nontrivialLapSpectrum G`. -/
noncomputable def meanRelSpectralError {V : Type*} [Fintype V] (G : SimpleGraph V)
    (tildeLambda : Fin (Fintype.card V - 1) → ℝ) : ℝ :=
  (1 / ((Fintype.card V - 1 : ℕ) : ℝ)) *
    ∑ i : Fin (Fintype.card V - 1),
      |(tildeLambda i - nontrivialLapSpectrum G i) / nontrivialLapSpectrum G i|

/-- Unfolding formula for `meanRelSpectralError`. -/
lemma meanRelSpectralError_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    (tildeLambda : Fin (Fintype.card V - 1) → ℝ) :
    meanRelSpectralError G tildeLambda =
      (1 / ((Fintype.card V - 1 : ℕ) : ℝ)) *
        ∑ i : Fin (Fintype.card V - 1),
          |(tildeLambda i - nontrivialLapSpectrum G i) / nontrivialLapSpectrum G i| := by rfl

/-- On any nonempty finite vertex set $V$, `meanRelSpectralError` writes the outer normalization
factor with real subtraction $1 / (|V| - 1)$. -/
lemma meanRelSpectralError_eq_div_card_sub_one {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (tildeLambda : Fin (Fintype.card V - 1) → ℝ) :
    meanRelSpectralError G tildeLambda =
      (1 / ((Fintype.card V : ℝ) - 1)) *
        ∑ i : Fin (Fintype.card V - 1),
          |(tildeLambda i - nontrivialLapSpectrum G i) / nontrivialLapSpectrum G i| := by
  rw [meanRelSpectralError_def, Nat.cast_sub Fintype.card_pos, Nat.cast_one]

/-- Denominator positivity guard for `meanRelSpectralError` on nontrivial connected graphs
($|V| \ge 2$ and `G.Connected`): both the outer averaging denominator $|V| - 1$ and every
eigenvalue denominator $\lambda_i(G)$ ($i \in \{2, \dots, |V|\}$) are strictly positive. -/
theorem meanRelSpectralError_denominators_pos {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hV : 2 ≤ Fintype.card V) (hConn : G.Connected) :
    0 < ((Fintype.card V - 1 : ℕ) : ℝ) ∧
      ∀ i : Fin (Fintype.card V - 1), 0 < nontrivialLapSpectrum G i :=
  ⟨Nat.cast_pos.mpr (by omega), nontrivialLapSpectrum_pos_of_connected hConn⟩

/-- `meanRelSpectralError G tildeLambda` is nonnegative for all graphs $G$ and candidate spectra
`tildeLambda`. -/
theorem meanRelSpectralError_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V)
    (tildeLambda : Fin (Fintype.card V - 1) → ℝ) :
    0 ≤ meanRelSpectralError G tildeLambda := by
  rw [meanRelSpectralError_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- At the true nontrivial Laplacian spectrum `nontrivialLapSpectrum G`, `meanRelSpectralError`
equals $0$. -/
@[simp]
theorem meanRelSpectralError_self {V : Type*} [Fintype V] (G : SimpleGraph V) :
    meanRelSpectralError G (nontrivialLapSpectrum G) = 0 := by
  simp [meanRelSpectralError_def]

/-- Exact zero-error faithfulness on nontrivial connected graphs ($|V| \ge 2$ and `G.Connected`):
`meanRelSpectralError G tildeLambda = 0` holds if and only if `tildeLambda` equals the true
nontrivial Laplacian spectrum `nontrivialLapSpectrum G`, with strictly positive outer normalization
factor $|V| - 1 > 0$. -/
theorem meanRelSpectralError_eq_zero_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hConn : G.Connected) (tildeLambda : Fin (Fintype.card V - 1) → ℝ) :
    meanRelSpectralError G tildeLambda = 0 ↔ tildeLambda = nontrivialLapSpectrum G := by
  refine ⟨fun h0 ↦ funext fun i ↦ ?_, fun hEq ↦ hEq ▸ meanRelSpectralError_self G⟩
  have hpos_card : 0 < ((Fintype.card V - 1 : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hinv_ne : (1 : ℝ) / ((Fintype.card V - 1 : ℕ) : ℝ) ≠ 0 :=
    one_div_ne_zero hpos_card.ne'
  rw [meanRelSpectralError_def, mul_eq_zero] at h0
  have hsum :
      ∑ j : Fin (Fintype.card V - 1),
        |(tildeLambda j - nontrivialLapSpectrum G j) / nontrivialLapSpectrum G j| = 0 :=
    h0.resolve_left hinv_ne
  have hterm :
      |(tildeLambda i - nontrivialLapSpectrum G i) / nontrivialLapSpectrum G i| = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp hsum i (Finset.mem_univ i)
  have hdiv : (tildeLambda i - nontrivialLapSpectrum G i) / nontrivialLapSpectrum G i = 0 :=
    abs_eq_zero.mp hterm
  have hsub : tildeLambda i - nontrivialLapSpectrum G i = 0 :=
    (div_eq_zero_iff.mp hdiv).resolve_right (nontrivialLapSpectrum_ne_zero_of_connected hConn i)
  exact sub_eq_zero.mp hsub

/-- Empirical average of `meanRelSpectralError G` across $M$ privatized spectrum samples
`samples : Fin M → Fin (Fintype.card V - 1) → ℝ`. -/
noncomputable def sampleMeanRelSpectralError {V : Type*} [Fintype V] {M : ℕ}
    (G : SimpleGraph V) (samples : Fin M → Fin (Fintype.card V - 1) → ℝ) : ℝ :=
  (1 / (M : ℝ)) * ∑ m : Fin M, meanRelSpectralError G (samples m)

/-- Unfolding formula for `sampleMeanRelSpectralError`. -/
lemma sampleMeanRelSpectralError_def {V : Type*} [Fintype V] {M : ℕ}
    (G : SimpleGraph V) (samples : Fin M → Fin (Fintype.card V - 1) → ℝ) :
    sampleMeanRelSpectralError G samples =
      (1 / (M : ℝ)) * ∑ m : Fin M, meanRelSpectralError G (samples m) := by rfl

/-- Nonnegativity and zero-error characterization of `sampleMeanRelSpectralError` across $M > 0$
samples on a connected graph $G$. -/
theorem sampleMeanRelSpectralError_nonneg_and_eq_zero_iff {V : Type*} [Fintype V] {M : ℕ}
    {G : SimpleGraph V} (hM : 0 < M) (hConn : G.Connected)
    (samples : Fin M → Fin (Fintype.card V - 1) → ℝ) :
    0 ≤ sampleMeanRelSpectralError G samples ∧
      (sampleMeanRelSpectralError G samples = 0 ↔
        ∀ m : Fin M, samples m = nontrivialLapSpectrum G) := by
  have hnn : 0 ≤ sampleMeanRelSpectralError G samples :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ ↦ meanRelSpectralError_nonneg G _)
  refine ⟨hnn, ⟨fun h0 m ↦ ?_, fun hall ↦ ?_⟩⟩
  · have hM_ne : (1 : ℝ) / (M : ℝ) ≠ 0 :=
      one_div_ne_zero (Nat.cast_ne_zero.mpr hM.ne')
    rw [sampleMeanRelSpectralError, mul_eq_zero] at h0
    have hsum := h0.resolve_left hM_ne
    have hm :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ meanRelSpectralError_nonneg G (samples k)).mp
        hsum m (Finset.mem_univ m)
    exact (meanRelSpectralError_eq_zero_iff hConn (samples m)).mp hm
  · simp [sampleMeanRelSpectralError, hall]

end LaplacianSpectralPrivacy

/-! ### 4. Joint intended-domain non-vacuity on the four-cycle graph -/

section IntendedDomainNonvacuity

/-- Joint non-vacuity verification on the concrete connected non-complete four-vertex cycle graph
`fig1AdjGraph : SimpleGraph (Fin 4)` ($C_4$) at adjacency parameter $A = 2$ and privacy budget
$\varepsilon = 5 / 2$: simultaneously witnesses connectivity, non-degeneracy
($G \ne \bot$, $G \ne \top$), $2$-edge adjacency to `fig1OrigGraph` ($K_4$) and non-adjacency
separation of `fig1NonAdjGraph` ($P_4$), exact global sensitivity $\Delta u = 2$ and partition
constant $(1 + \exp(-5 / 4))^6$, strict edge-retention probability bounds $1 / 2 < p < 1$,
distributional equality between the modified Erdős–Rényi and graph exponential mechanisms, pure
$(5 / 2)$-edge differential privacy of both graph and Laplacian-spectrum release, and strict
positivity of all three nontrivial Laplacian eigenvalues. -/
theorem intendedDomain_nonvacuity_fig1AdjGraph :
    (fig1AdjGraph.Connected ∧ fig1AdjGraph ≠ ⊥ ∧ fig1AdjGraph ≠ ⊤) ∧
      (EdgeAdjacent 2 fig1AdjGraph fig1OrigGraph ∧ fig1AdjGraph ≠ fig1OrigGraph ∧
        ¬ EdgeAdjacent 2 fig1OrigGraph fig1NonAdjGraph) ∧
      (globalSensitivity (Fin 4) 2 = 2 ∧
        normConstDelta 2 (5 / 2) fig1AdjGraph = (1 + Real.exp (-(5 / 2 : ℝ) / 2)) ^ 6) ∧
      (1 / 2 < edgeKeepProb 2 (5 / 2) ∧ edgeKeepProb 2 (5 / 2) < 1) ∧
      modifiedErdosRenyiMeasure 2 (5 / 2) fig1AdjGraph =
        graphExpMeasure 2 (5 / 2) fig1AdjGraph ∧
      (IsDiffPrivateMeasure (EdgeAdjacent (V := Fin 4) 2) (5 / 2)
          (modifiedErdosRenyiMeasure 2 (5 / 2)) ∧
        IsDiffPrivateMeasure (EdgeAdjacent (V := Fin 4) 2) (5 / 2)
          (privateLapSpectrumMeasure 2 (5 / 2))) ∧
      ∀ i : Fin 3, 0 < nontrivialLapSpectrum fig1AdjGraph (i.cast (by simp)) := by
  have hne_bot : fig1AdjGraph ≠ ⊥ := by
    intro h
    have hc := card_edgeFinsetOf_fig1AdjGraph
    rw [h, edgeFinsetOf_bot, Finset.card_empty] at hc
    omega
  have hne_top : fig1AdjGraph ≠ ⊤ := by
    intro h
    have hc := card_edgeFinsetOf_fig1AdjGraph
    rw [h, edgeFinsetOf_top, card_offDiagPairs, Fintype.card_fin] at hc
    exact absurd hc (by decide)
  have hne_orig : fig1AdjGraph ≠ fig1OrigGraph := by
    intro h
    have hc := card_edgeFinsetOf_fig1AdjGraph
    rw [h, card_edgeFinsetOf_fig1OrigGraph] at hc
    omega
  have hsens : globalSensitivity (Fin 4) 2 = 2 := by
    rw [globalSensitivity_eq_min, Fintype.card_fin]
    decide
  have hnorm : normConstDelta 2 (5 / 2) fig1AdjGraph = (1 + Real.exp (-(5 / 2 : ℝ) / 2)) ^ 6 := by
    have hle : (2 : ℕ) ≤ (Fintype.card (Fin 4)).choose 2 := by
      rw [Fintype.card_fin]
      decide
    have h6 : (Fintype.card (Fin 4)).choose 2 = 6 := by
      rw [Fintype.card_fin]
      decide
    rw [normConstDelta_eq_graphExpNormConst_of_le_choose_two hle (5 / 2) fig1AdjGraph, h6]
    norm_num
  refine ⟨⟨connected_fig1AdjGraph, hne_bot, hne_top⟩,
    ⟨edgeAdjacent_fig1.symm, hne_orig, not_edgeAdjacent_fig1⟩,
    ⟨hsens, hnorm⟩,
    ⟨half_lt_edgeKeepProb (by omega) (by norm_num), edgeKeepProb_lt_one 2 (5 / 2)⟩,
    modifiedErdosRenyiMeasure_eq_graphExpMeasure 2 (5 / 2) fig1AdjGraph,
    ⟨isDiffPrivateMeasure_modifiedErdosRenyiMeasure (by omega) (by norm_num),
      isDiffPrivateMeasure_privateLapSpectrumMeasure (by omega) (by norm_num)⟩,
    fun i ↦ nontrivialLapSpectrum_pos_of_connected connected_fig1AdjGraph (i.cast (by simp))⟩

end IntendedDomainNonvacuity

end Papers.arxiv_2509_25431
