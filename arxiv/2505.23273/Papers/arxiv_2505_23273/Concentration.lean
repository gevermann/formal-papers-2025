module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Fan, Ailing Yan, Xianchao Xiu, Wanquan
   Liu, "Robust sparse phase retrieval: statistical guarantee, optimality theory and convergent
   algorithm", arXiv:2505.23273, https://arxiv.org/abs/2505.23273, DOI:
   https://doi.org/10.1088/1361-6420/ae5e02. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Topology.MetricSpace.Cover
public import Papers.arxiv_2505_23273.Defs
public import TauCeti.Probability.Moments.SubExponential

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Statistical Concentration Bounds for Robust Sparse Phase Retrieval

This module formalizes the sensing-design conditions, statistical deviation threshold, sphere-net
discretization bound, and sub-Gaussian / sub-exponential concentration inequalities for robust
sparse phase retrieval from Section 3 and Appendix A of Fan, Yan, Xiu, and Liu (2026):

1. **Sensing design and inlier sets**: the $\mu$-stability condition `IsStableDesign`
   (`\label{cond-ai-c1c2}`), the inlier index set `inlierIndices`
   ($\mathcal{I}_0^{\mathrm{in}} = \{i : |\varepsilon_i| \le \rho_0 \alpha\}$), the inlier quadratic
   moment lower bound `IsInlierMomentLowerBound` (`\label{cond-ai-c2}`), and the statistical
   threshold $t_n = \sqrt{2(2p + 1)\log(1 + 2n)/n}$ (`statThreshold`).
2. **Sphere covering and bilinear net discretization (`\label{norm2-number}`)**: applying
   `TauCeti.exists_finset_isCover_sphere` at resolution $\eta = 1/n$ to construct a unit-sphere
   cover $N \subset S^{p-1}$ with $|N| \le (1 + 2n)^p$, together with the exact spherical
   quadratic-form Lipschitz bound $|\langle u, a\rangle\langle a, v\rangle -
   \langle u_0, a\rangle\langle a, v_0\rangle| \le \max(\|u - u_0\|, \|v - v_0\|)$ on unit
   vectors, yielding
   $\sup_{u, v \in S^{p-1}} |\frac{1}{n}\sum_i \langle u, a_i\rangle\langle a_i, v\rangle
   h'_\alpha(\varepsilon_i)| \le \max_{u, v \in N} |\cdots| + \alpha / n$.
3. **Sub-Gaussian and sub-exponential tail bounds (`\label{uav-error}`, `\label{prob-E1}`,
   `\label{prob-E}`)**: establishing `HasSubgaussianMGF` for $h'_\alpha(\varepsilon_i)$ via
   symmetry and boundedness, applying `HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun` and a
   union bound over $N \times N$ to obtain $\mathbb{P}(E_2^c) \le 2 / (1 + 2n)$, and applying
   `ProbabilityTheory.iIndepFun.measureReal_sum_ge_le_of_hasSubexponentialMGF` to centered
   $|\varepsilon_i|$ to obtain the finite-sample and asymptotic (`Lemma 3.1`) bounds
   $\mathbb{P}(E_1 \cap E_2) \to 1$ as $p \log n / n \to 0$.

## Main declarations

* `Papers.«arxiv-2505.23273».IsStableDesign`, `Papers.«arxiv-2505.23273».inlierIndices`,
  `Papers.«arxiv-2505.23273».IsInlierMomentLowerBound`, `Papers.«arxiv-2505.23273».statThreshold`
* `Papers.«arxiv-2505.23273».empiricalScoreBilinear`,
  `Papers.«arxiv-2505.23273».supSphereScoreBilinear`,
  `Papers.«arxiv-2505.23273».maxNetScoreBilinear`
* `Papers.«arxiv-2505.23273».eventE1`, `Papers.«arxiv-2505.23273».eventE2`
* `Papers.«arxiv-2505.23273».supSphereScoreBilinear_le_maxNetScoreBilinear_add`
* `Papers.«arxiv-2505.23273».measureReal_compl_eventE2_le`
* `Papers.«arxiv-2505.23273».measureReal_compl_eventE1_le`
* `Papers.«arxiv-2505.23273».le_measureReal_eventE1_inter_eventE2`
* `Papers.«arxiv-2505.23273».tendsto_measureReal_eventE1_inter_eventE2`

## Source correspondence

Anchored to `IP2025.tex` (Section 3, lines 549–585, and Appendix A,
lines 1968–2063):

* `\label{cond-ai-c1c2}` (line 549): `IsStableDesign`.
* `\label{prob-E}` (line 560) & `\label{prob-E1E2}` (line 562): `eventE1`, `eventE2`,
  `le_measureReal_eventE1_inter_eventE2`, `tendsto_measureReal_eventE1_inter_eventE2`.
* `\label{cond-ai-c2}` (line 575): `inlierIndices`, `IsInlierMomentLowerBound`.
* `t_n` (line 585): `statThreshold`, `tendsto_statThreshold_zero`.
* `\label{prob-E1}` (line 1979): `measureReal_compl_eventE1_le`.
* `\label{uav-error}` (line 1996): `measureReal_abs_empiricalScoreBilinear_ge_le`.
* `\label{norm2-number}` (line 2033): `supSphereScoreBilinear_le_maxNetScoreBilinear_add`.
-/

@[expose] public section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2505_23273

/-! ### 1. Sensing-Design Conditions, Inlier Set, and Statistical Threshold -/

section DesignAndThreshold

/-- The $\mu$-stability design condition (`\label{cond-ai-c1c2}`):
$\frac{1}{n}\sum_{i=1}^n |\langle u, a_i \rangle \langle a_i, v \rangle| \ge \mu \|u\| \|v\|$
for all $u, v \in \mathbb{R}^p$. -/
def IsStableDesign {n p : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin p)) (μ : ℝ) : Prop :=
  0 ≤ μ ∧ ∀ u v : EuclideanSpace ℝ (Fin p),
    μ * ‖u‖ * ‖v‖ ≤ (1 / (n : ℝ)) * ∑ i : Fin n, |⟪u, a i⟫_ℝ * ⟪a i, v⟫_ℝ|

/-- Definitional unfolding of `IsStableDesign`. -/
theorem IsStableDesign_def {n p : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin p)) (μ : ℝ) :
    IsStableDesign a μ ↔ 0 ≤ μ ∧ ∀ u v : EuclideanSpace ℝ (Fin p),
      μ * ‖u‖ * ‖v‖ ≤ (1 / (n : ℝ)) * ∑ i : Fin n, |⟪u, a i⟫_ℝ * ⟪a i, v⟫_ℝ| :=
  Iff.rfl

/-- The inlier index set
$\mathcal{I}_0^{\mathrm{in}} = \{i : |\varepsilon_i| \le \rho_0 \alpha\}$. -/
noncomputable def inlierIndices {n : ℕ} (α ρ₀ : ℝ) (ε : Fin n → ℝ) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun i ↦ |ε i| ≤ ρ₀ * α

/-- Definitional unfolding of `inlierIndices`. -/
theorem inlierIndices_def {n : ℕ} (α ρ₀ : ℝ) (ε : Fin n → ℝ) :
    inlierIndices α ρ₀ ε = (by classical exact Finset.univ.filter fun i ↦ |ε i| ≤ ρ₀ * α) :=
  rfl

@[simp, grind =]
theorem mem_inlierIndices {n : ℕ} {α ρ₀ : ℝ} {ε : Fin n → ℝ} {i : Fin n} :
    i ∈ inlierIndices α ρ₀ ε ↔ |ε i| ≤ ρ₀ * α := by
  classical simp [inlierIndices_def]

/-- The inlier quadratic moment lower bound (`\label{cond-ai-c2}`):
$\frac{1}{n}\sum_{i \in \mathcal{I}_0^{\mathrm{in}}}
\langle u, a_i \rangle^2 \langle a_i, v \rangle^2 \ge C_2 \|u\|^2 \|v\|^2$
for all $u, v \in \mathbb{R}^p$. -/
def IsInlierMomentLowerBound {n p : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin p))
    (I₀ : Finset (Fin n)) (C₂ : ℝ) : Prop :=
  0 < C₂ ∧ ∀ u v : EuclideanSpace ℝ (Fin p),
    C₂ * ‖u‖ ^ 2 * ‖v‖ ^ 2 ≤ (1 / (n : ℝ)) * ∑ i ∈ I₀, (⟪u, a i⟫_ℝ * ⟪a i, v⟫_ℝ) ^ 2

/-- Definitional unfolding of `IsInlierMomentLowerBound`. -/
theorem IsInlierMomentLowerBound_def {n p : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin p))
    (I₀ : Finset (Fin n)) (C₂ : ℝ) :
    IsInlierMomentLowerBound a I₀ C₂ ↔ 0 < C₂ ∧ ∀ u v : EuclideanSpace ℝ (Fin p),
      C₂ * ‖u‖ ^ 2 * ‖v‖ ^ 2 ≤ (1 / (n : ℝ)) * ∑ i ∈ I₀, (⟪u, a i⟫_ℝ * ⟪a i, v⟫_ℝ) ^ 2 :=
  Iff.rfl

/-- The statistical deviation threshold
$t_n = \sqrt{2(2p + 1)\log(1 + 2n) / n}$. -/
noncomputable def statThreshold (n p : ℕ) : ℝ :=
  Real.sqrt (2 * (2 * (p : ℝ) + 1) * Real.log (1 + 2 * (n : ℝ)) / (n : ℝ))

/-- Definitional unfolding of `statThreshold`. -/
theorem statThreshold_def (n p : ℕ) :
    statThreshold n p =
      Real.sqrt (2 * (2 * (p : ℝ) + 1) * Real.log (1 + 2 * (n : ℝ)) / (n : ℝ)) :=
  rfl

/-- Nonnegativity of `statThreshold n p`. -/
theorem statThreshold_nonneg (n p : ℕ) : 0 ≤ statThreshold n p :=
  Real.sqrt_nonneg _

/-- Positivity of `statThreshold n p` when `1 ≤ n`. -/
theorem statThreshold_pos {n p : ℕ} (hn : 1 ≤ n) : 0 < statThreshold n p := by
  rw [statThreshold_def]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlog : 0 < Real.log (1 + 2 * (n : ℝ)) := Real.log_pos (by linarith)
  exact Real.sqrt_pos.2 (by positivity)

/-- Square identity for `statThreshold n p`. -/
theorem sq_statThreshold (n p : ℕ) :
    statThreshold n p ^ 2 =
      2 * (2 * (p : ℝ) + 1) * Real.log (1 + 2 * (n : ℝ)) / (n : ℝ) := by
  rw [statThreshold_def]
  refine Real.sq_sqrt ?_
  have hlog : 0 ≤ Real.log (1 + 2 * (n : ℝ)) :=
    Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n])
  exact div_nonneg (mul_nonneg (by positivity) hlog) (Nat.cast_nonneg n)

/-- Product identity `(n : ℝ) * statThreshold n p ^ 2` for `1 ≤ n`. -/
theorem mul_sq_statThreshold {n : ℕ} (hn : 1 ≤ n) (p : ℕ) :
    (n : ℝ) * statThreshold n p ^ 2 =
      2 * (2 * (p : ℝ) + 1) * Real.log (1 + 2 * (n : ℝ)) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [sq_statThreshold, mul_div_cancel₀ _ hn_ne]

/-- Lower bound `1 ≤ (n : ℝ) * statThreshold n p` for `1 ≤ n`. -/
theorem one_le_mul_statThreshold {n : ℕ} (hn : 1 ≤ n) (p : ℕ) :
    1 ≤ (n : ℝ) * statThreshold n p := by
  have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog : 1 ≤ Real.log (1 + 2 * (n : ℝ)) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    linarith [Real.exp_one_lt_d9]
  have h2p : (2 : ℝ) ≤ 2 * (2 * (p : ℝ) + 1) := by
    have : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    linarith
  have hsq : (1 : ℝ) ^ 2 ≤ ((n : ℝ) * statThreshold n p) ^ 2 := by
    calc (1 : ℝ) ^ 2 ≤ (2 * (2 * (p : ℝ) + 1)) * Real.log (1 + 2 * (n : ℝ)) * (n : ℝ) := by
          have h1 : 2 * 1 * 1 ≤
              (2 * (2 * (p : ℝ) + 1)) * Real.log (1 + 2 * (n : ℝ)) * (n : ℝ) := by
            exact mul_le_mul (mul_le_mul h2p hlog zero_le_one (by positivity))
              hn_ge zero_le_one (by positivity)
          linarith
      _ = (n : ℝ) * ((n : ℝ) * statThreshold n p ^ 2) := by
          rw [mul_sq_statThreshold hn p]; ring
      _ = ((n : ℝ) * statThreshold n p) ^ 2 := by ring
  nlinarith [mul_nonneg (Nat.cast_nonneg n) (statThreshold_nonneg n p)]

/-- Lower bound `2 ≤ (n : ℝ) * statThreshold n p` for `2 ≤ n`. -/
theorem two_le_mul_statThreshold {n : ℕ} (hn : 2 ≤ n) (p : ℕ) :
    2 ≤ (n : ℝ) * statThreshold n p := by
  have hn_ge : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog : 1 ≤ Real.log (1 + 2 * (n : ℝ)) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    linarith [Real.exp_one_lt_d9]
  have h2p : (2 : ℝ) ≤ 2 * (2 * (p : ℝ) + 1) := by
    have : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    linarith
  have hsq : (2 : ℝ) ^ 2 ≤ ((n : ℝ) * statThreshold n p) ^ 2 := by
    calc (2 : ℝ) ^ 2 ≤ (2 * (2 * (p : ℝ) + 1)) * Real.log (1 + 2 * (n : ℝ)) * (n : ℝ) := by
          have h1 : 2 * 1 * 2 ≤
              (2 * (2 * (p : ℝ) + 1)) * Real.log (1 + 2 * (n : ℝ)) * (n : ℝ) := by
            exact mul_le_mul (mul_le_mul h2p hlog zero_le_one (by positivity))
              hn_ge (by positivity) (by positivity)
          linarith
      _ = (n : ℝ) * ((n : ℝ) * statThreshold n p ^ 2) := by
          rw [mul_sq_statThreshold (by omega) p]; ring
      _ = ((n : ℝ) * statThreshold n p) ^ 2 := by ring
  nlinarith [mul_nonneg (Nat.cast_nonneg n) (statThreshold_nonneg n p)]

/-- Asymptotic vanishing `statThreshold n (p n) → 0` when `1 ≤ p n` and `p n * log n / n → 0`. -/
theorem tendsto_statThreshold_zero {p : ℕ → ℕ}
    (hp_pos : ∀ᶠ n in atTop, 1 ≤ p n)
    (hp_rate : Tendsto (fun n : ℕ ↦ (p n : ℝ) * Real.log n / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ statThreshold n (p n)) atTop (𝓝 0) := by
  have h_sq : Tendsto (fun n : ℕ ↦
      2 * (2 * (p n : ℝ) + 1) * Real.log (1 + 2 * (n : ℝ)) / (n : ℝ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hp_rate.const_mul 12) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hlog : 0 ≤ Real.log (1 + 2 * (n : ℝ)) :=
        Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n])
      exact div_nonneg (mul_nonneg (by positivity) hlog) (Nat.cast_nonneg n)
    · filter_upwards [hp_pos, eventually_ge_atTop 3] with n hp hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      have hn_ge : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hp_ge : (1 : ℝ) ≤ (p n : ℝ) := by exact_mod_cast hp
      have hlog_le : Real.log (1 + 2 * (n : ℝ)) ≤ 2 * Real.log (n : ℝ) := by
        calc Real.log (1 + 2 * (n : ℝ))
            ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log (by positivity) (by nlinarith)
          _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
      have hlog_nonneg : 0 ≤ Real.log (1 + 2 * (n : ℝ)) :=
        Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n])
      have hnum : 2 * (2 * (p n : ℝ) + 1) * Real.log (1 + 2 * (n : ℝ)) ≤
          12 * ((p n : ℝ) * Real.log (n : ℝ)) := by
        calc 2 * (2 * (p n : ℝ) + 1) * Real.log (1 + 2 * (n : ℝ))
            ≤ 2 * (3 * (p n : ℝ)) * (2 * Real.log (n : ℝ)) := by
              gcongr
              linarith
          _ = 12 * ((p n : ℝ) * Real.log (n : ℝ)) := by ring
      calc 2 * (2 * (p n : ℝ) + 1) * Real.log (1 + 2 * (n : ℝ)) / (n : ℝ)
          ≤ 12 * ((p n : ℝ) * Real.log (n : ℝ)) / (n : ℝ) := by gcongr
        _ = 12 * ((p n : ℝ) * Real.log (n : ℝ) / (n : ℝ)) := by ring
  have h_comp : Tendsto
      (Real.sqrt ∘ fun n : ℕ ↦ 2 * (2 * (p n : ℝ) + 1) * Real.log (1 + 2 * (n : ℝ)) / (n : ℝ))
      atTop (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto 0).comp h_sq
  exact h_comp

end DesignAndThreshold

/-! ### 2. Empirical Score Bilinear Form, Sphere Supremum, and Concentration Events -/

section EventsAndDiscretization

/-- Empirical score-weighted bilinear form
$\frac{1}{n} \sum_{i=1}^n \langle u, a_i \rangle \langle a_i, v \rangle
h'_\alpha(\varepsilon_i)$. -/
noncomputable def empiricalScoreBilinear {n p : ℕ} (α : ℝ)
    (a : Fin n → EuclideanSpace ℝ (Fin p)) (ε : Fin n → ℝ)
    (u v : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, ⟪u, a i⟫_ℝ * ⟪a i, v⟫_ℝ * huberScoreDeriv α (ε i)

/-- Definitional unfolding of `empiricalScoreBilinear`. -/
theorem empiricalScoreBilinear_def {n p : ℕ} (α : ℝ)
    (a : Fin n → EuclideanSpace ℝ (Fin p)) (ε : Fin n → ℝ)
    (u v : EuclideanSpace ℝ (Fin p)) :
    empiricalScoreBilinear α a ε u v =
      (1 / (n : ℝ)) * ∑ i : Fin n, ⟪u, a i⟫_ℝ * ⟪a i, v⟫_ℝ * huberScoreDeriv α (ε i) :=
  rfl

/-- Scalar homogeneity in both vector arguments of `empiricalScoreBilinear`. -/
theorem empiricalScoreBilinear_smul {n p : ℕ} (α : ℝ)
    (a : Fin n → EuclideanSpace ℝ (Fin p)) (ε : Fin n → ℝ)
    (c₁ c₂ : ℝ) (u v : EuclideanSpace ℝ (Fin p)) :
    empiricalScoreBilinear α a ε (c₁ • u) (c₂ • v) =
      c₁ * c₂ * empiricalScoreBilinear α a ε u v := by
  calc empiricalScoreBilinear α a ε (c₁ • u) (c₂ • v)
      = (1 / (n : ℝ)) *
          ∑ i : Fin n, c₁ * c₂ * (⟪u, a i⟫_ℝ * ⟪a i, v⟫_ℝ * huberScoreDeriv α (ε i)) := by
        rw [empiricalScoreBilinear_def]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
        ring
    _ = c₁ * c₂ * empiricalScoreBilinear α a ε u v := by
        rw [empiricalScoreBilinear_def, ← Finset.mul_sum]
        ring

/-- Supremum of `|empiricalScoreBilinear α a ε u v|` over pairs `(u, v)` on the unit sphere
$S^{p-1} \times S^{p-1}$. -/
noncomputable def supSphereScoreBilinear {n p : ℕ} (α : ℝ)
    (a : Fin n → EuclideanSpace ℝ (Fin p)) (ε : Fin n → ℝ) : ℝ :=
  sSup ((fun uv : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
    |empiricalScoreBilinear α a ε uv.1 uv.2|) ''
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1 ×ˢ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1))

/-- Definitional unfolding of `supSphereScoreBilinear`. -/
theorem supSphereScoreBilinear_def {n p : ℕ} (α : ℝ)
    (a : Fin n → EuclideanSpace ℝ (Fin p)) (ε : Fin n → ℝ) :
    supSphereScoreBilinear α a ε =
      sSup ((fun uv : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
        |empiricalScoreBilinear α a ε uv.1 uv.2|) ''
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1 ×ˢ
            Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1)) :=
  rfl

/-- Finite maximum of `|empiricalScoreBilinear α a ε u v|` over pairs `(u, v) ∈ N ×ˢ N`. -/
noncomputable def maxNetScoreBilinear {n p : ℕ} (α : ℝ)
    (a : Fin n → EuclideanSpace ℝ (Fin p)) (ε : Fin n → ℝ)
    (N : Finset (EuclideanSpace ℝ (Fin p))) : ℝ :=
  sSup ((fun uv : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
    |empiricalScoreBilinear α a ε uv.1 uv.2|) ''
      ((N ×ˢ N : Finset (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p))) : Set _))

/-- Definitional unfolding of `maxNetScoreBilinear`. -/
theorem maxNetScoreBilinear_def {n p : ℕ} (α : ℝ)
    (a : Fin n → EuclideanSpace ℝ (Fin p)) (ε : Fin n → ℝ)
    (N : Finset (EuclideanSpace ℝ (Fin p))) :
    maxNetScoreBilinear α a ε N =
      sSup ((fun uv : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
        |empiricalScoreBilinear α a ε uv.1 uv.2|) ''
          ((N ×ˢ N : Finset (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p))) : Set _)) :=
  rfl

theorem maxNetScoreBilinear_nonneg {n p : ℕ} (α : ℝ)
    (a : Fin n → EuclideanSpace ℝ (Fin p)) (ε : Fin n → ℝ)
    (N : Finset (EuclideanSpace ℝ (Fin p))) :
    0 ≤ maxNetScoreBilinear α a ε N := by
  rw [maxNetScoreBilinear_def]
  by_cases hne : (N ×ˢ N).Nonempty
  · obtain ⟨uv, huv⟩ := hne
    have hbdd : BddAbove ((fun uv : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
        |empiricalScoreBilinear α a ε uv.1 uv.2|) ''
          ((N ×ˢ N : Finset _) : Set _)) :=
      ((N ×ˢ N).finite_toSet.image _).bddAbove
    exact (abs_nonneg _).trans (le_csSup hbdd ⟨uv, Finset.mem_coe.2 huv, rfl⟩)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp [hne]

/-- The noise-magnitude concentration event $E_1$ (`\label{prob-E}`):
$\frac{1}{n} \sum_{i=1}^n |\varepsilon_i(\omega)| \le \mathbb{E}|\varepsilon_0| + t_n$. -/
def eventE1 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ} (p : ℕ)
    (ε : Fin n → Ω → ℝ) : Set Ω :=
  {ω | (1 / (n : ℝ)) * ∑ i : Fin n, |ε i ω| ≤
    (if hn : 0 < n then P[fun ω' ↦ |ε ⟨0, hn⟩ ω'|] else 0) + statThreshold n p}

/-- Membership characterization for `eventE1` when `0 < n`. -/
@[simp]
theorem mem_eventE1_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n p : ℕ}
    (hn : 0 < n) {ε : Fin n → Ω → ℝ} {ω : Ω} :
    ω ∈ eventE1 P p ε ↔
      (1 / (n : ℝ)) * ∑ i : Fin n, |ε i ω| ≤
        P[fun ω' ↦ |ε ⟨0, hn⟩ ω'|] + statThreshold n p := by
  simp [eventE1, hn]

/-- The score-process concentration event $E_2$ (`\label{prob-E}`):
$\sup_{u, v \in S^{p-1}} |\frac{1}{n} \sum_{i=1}^n \langle u, a_i \rangle \langle a_i, v \rangle
h'_\alpha(\varepsilon_i(\omega))| \le t_n \alpha + \alpha / n$. -/
def eventE2 {Ω : Type*} {n p : ℕ} (α : ℝ) (a : Fin n → EuclideanSpace ℝ (Fin p))
    (ε : Fin n → Ω → ℝ) : Set Ω :=
  {ω | supSphereScoreBilinear α a (fun i ↦ ε i ω) ≤ statThreshold n p * α + α / (n : ℝ)}

/-- Membership characterization for `eventE2`. -/
@[simp]
theorem mem_eventE2_iff {Ω : Type*} {n p : ℕ} {α : ℝ}
    {a : Fin n → EuclideanSpace ℝ (Fin p)} {ε : Fin n → Ω → ℝ} {ω : Ω} :
    ω ∈ eventE2 α a ε ↔
      supSphereScoreBilinear α a (fun i ↦ ε i ω) ≤ statThreshold n p * α + α / (n : ℝ) :=
  Iff.rfl

private lemma bddAbove_sphere_image {n p : ℕ} (α : ℝ)
    (a : Fin n → EuclideanSpace ℝ (Fin p)) (ε : Fin n → ℝ) :
    BddAbove ((fun uv : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
      |empiricalScoreBilinear α a ε uv.1 uv.2|) ''
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1 ×ˢ
          Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1)) := by
  have hcomp : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1 ×ˢ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin p)) 1).prod
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin p)) 1)
  have hcont : Continuous (fun uv : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
      |empiricalScoreBilinear α a ε uv.1 uv.2|) := by
    unfold empiricalScoreBilinear
    fun_prop
  exact (hcomp.image hcont).bddAbove

/-- Any unit-sphere pair is bounded by `supSphereScoreBilinear`. -/
theorem abs_empiricalScoreBilinear_le_supSphere {n p : ℕ} (α : ℝ)
    (a : Fin n → EuclideanSpace ℝ (Fin p)) (ε : Fin n → ℝ)
    {u v : EuclideanSpace ℝ (Fin p)}
    (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1)
    (hv : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) :
    |empiricalScoreBilinear α a ε u v| ≤ supSphereScoreBilinear α a ε :=
  le_csSup (bddAbove_sphere_image α a ε) ⟨(u, v), ⟨hu, hv⟩, rfl⟩

/-- Scaling bound `|empiricalScoreBilinear α a ε u v| ≤ supSphereScoreBilinear α a ε * ‖u‖ * ‖v‖`
for arbitrary vectors `u, v`. -/
theorem abs_empiricalScoreBilinear_le_supSphere_mul {n p : ℕ} (α : ℝ)
    (a : Fin n → EuclideanSpace ℝ (Fin p)) (ε : Fin n → ℝ)
    (u v : EuclideanSpace ℝ (Fin p)) :
    |empiricalScoreBilinear α a ε u v| ≤ supSphereScoreBilinear α a ε * ‖u‖ * ‖v‖ := by
  by_cases hu : u = 0
  · subst hu; simp [empiricalScoreBilinear_def]
  by_cases hv : v = 0
  · subst hv; simp [empiricalScoreBilinear_def]
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
  set u₀ : EuclideanSpace ℝ (Fin p) := ‖u‖⁻¹ • u
  set v₀ : EuclideanSpace ℝ (Fin p) := ‖v‖⁻¹ • v
  have hu₀ : u₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1 := by
    simp [u₀, norm_smul, inv_mul_cancel₀ hu_pos.ne']
  have hv₀ : v₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1 := by
    simp [v₀, norm_smul, inv_mul_cancel₀ hv_pos.ne']
  have hvec : u = ‖u‖ • u₀ ∧ v = ‖v‖ • v₀ := by
    simp [u₀, v₀, smul_smul, mul_inv_cancel₀ hu_pos.ne', mul_inv_cancel₀ hv_pos.ne']
  conv_lhs => rw [hvec.1, hvec.2, empiricalScoreBilinear_smul]
  rw [abs_mul, abs_mul, abs_of_pos hu_pos, abs_of_pos hv_pos]
  calc ‖u‖ * ‖v‖ * |empiricalScoreBilinear α a ε u₀ v₀|
      = |empiricalScoreBilinear α a ε u₀ v₀| * ‖u‖ * ‖v‖ := by ring
    _ ≤ supSphereScoreBilinear α a ε * ‖u‖ * ‖v‖ := by
        gcongr
        exact abs_empiricalScoreBilinear_le_supSphere α a ε hu₀ hv₀

private lemma inner_orth_component_norm_sq {p : ℕ}
    {u a : EuclideanSpace ℝ (Fin p)} (hu : ‖u‖ = 1) (ha : ‖a‖ = 1) :
    ‖u - ⟪u, a⟫_ℝ • a‖ ^ 2 = 1 - ⟪u, a⟫_ℝ ^ 2 := by
  have horth : ⟪u - ⟪u, a⟫_ℝ • a, a⟫_ℝ = 0 := by
    rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, ha]
    ring
  have hpyth := norm_add_sq_real (u - ⟪u, a⟫_ℝ • a) (⟪u, a⟫_ℝ • a)
  have hsum : (u - ⟪u, a⟫_ℝ • a) + ⟪u, a⟫_ℝ • a = u := sub_add_cancel u _
  rw [hsum, hu, inner_smul_right, horth, mul_zero, norm_smul, Real.norm_eq_abs, ha] at hpyth
  nlinarith [sq_abs ⟪u, a⟫_ℝ]

private lemma unit_inner_sub_sq_le {p : ℕ}
    {u u₀ a : EuclideanSpace ℝ (Fin p)} (hu : ‖u‖ = 1) (hu₀ : ‖u₀‖ = 1) (ha : ‖a‖ = 1) :
    2 * (1 - (⟪u, a⟫_ℝ * ⟪u₀, a⟫_ℝ +
      Real.sqrt (1 - ⟪u, a⟫_ℝ ^ 2) * Real.sqrt (1 - ⟪u₀, a⟫_ℝ ^ 2))) ≤ ‖u - u₀‖ ^ 2 := by
  set x := ⟪u, a⟫_ℝ
  set x₀ := ⟪u₀, a⟫_ℝ
  set w := u - x • a
  set w₀ := u₀ - x₀ • a
  have hw_orth : ⟪w - w₀, a⟫_ℝ = 0 := by
    simp only [w, w₀, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, ha]
    ring
  have hdecomp : u - u₀ = (x - x₀) • a + (w - w₀) := by
    simp only [w, w₀, sub_smul]
    abel
  have hpyth := norm_add_sq_real ((x - x₀) • a) (w - w₀)
  rw [← hdecomp, inner_smul_left, RCLike.conj_to_real, real_inner_comm, hw_orth,
    mul_zero, norm_smul, Real.norm_eq_abs, ha, mul_one, sq_abs] at hpyth
  have hw_norm : ‖w‖ = Real.sqrt (1 - x ^ 2) := by
    have hx : |x| ≤ 1 := by simpa [x, hu, ha] using abs_real_inner_le_norm u a
    have hx_nn : 0 ≤ 1 - x ^ 2 := by nlinarith [sq_abs x, abs_nonneg x]
    rw [eq_comm, Real.sqrt_eq_iff_eq_sq hx_nn (norm_nonneg w)]
    exact (inner_orth_component_norm_sq hu ha).symm
  have hw₀_norm : ‖w₀‖ = Real.sqrt (1 - x₀ ^ 2) := by
    have hx₀ : |x₀| ≤ 1 := by simpa [x₀, hu₀, ha] using abs_real_inner_le_norm u₀ a
    have hx₀_nn : 0 ≤ 1 - x₀ ^ 2 := by nlinarith [sq_abs x₀, abs_nonneg x₀]
    rw [eq_comm, Real.sqrt_eq_iff_eq_sq hx₀_nn (norm_nonneg w₀)]
    exact (inner_orth_component_norm_sq hu₀ ha).symm
  have htri : (‖w‖ - ‖w₀‖) ^ 2 ≤ ‖w - w₀‖ ^ 2 := by
    have h1 : |‖w‖ - ‖w₀‖| ≤ ‖w - w₀‖ := abs_norm_sub_norm_le w w₀
    nlinarith [sq_abs (‖w‖ - ‖w₀‖), abs_nonneg (‖w‖ - ‖w₀‖), norm_nonneg (w - w₀)]
  rw [hw_norm, hw₀_norm] at htri
  have hsq1 : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := by
    refine Real.sq_sqrt ?_
    have hx : |x| ≤ 1 := by
      simpa [x, hu, ha] using abs_real_inner_le_norm u a
    nlinarith [sq_abs x, abs_nonneg x]
  have hsq2 : Real.sqrt (1 - x₀ ^ 2) ^ 2 = 1 - x₀ ^ 2 := by
    refine Real.sq_sqrt ?_
    have hx₀ : |x₀| ≤ 1 := by
      simpa [x₀, hu₀, ha] using abs_real_inner_le_norm u₀ a
    nlinarith [sq_abs x₀, abs_nonneg x₀]
  nlinarith

private lemma abs_mul_sub_mul_le_of_unit
    {x x₀ y y₀ sx sx₀ sy sy₀ δ : ℝ}
    (hδ : 0 ≤ δ)
    (hsx_sq : sx ^ 2 = 1 - x ^ 2) (hsx₀_sq : sx₀ ^ 2 = 1 - x₀ ^ 2)
    (hsy_sq : sy ^ 2 = 1 - y ^ 2) (hsy₀_sq : sy₀ ^ 2 = 1 - y₀ ^ 2)
    (ha₁_low : 2 * (1 - (x * x₀ + sx * sx₀)) ≤ δ ^ 2)
    (ha₂_low : 2 * (1 - (y * y₀ + sy * sy₀)) ≤ δ ^ 2) :
    |x * y - x₀ * y₀| ≤ δ := by
  have ha₁_le : x * x₀ + sx * sx₀ ≤ 1 := by
    have h : (x * x₀ + sx * sx₀) ^ 2 + (sx * x₀ - x * sx₀) ^ 2 =
        (x ^ 2 + sx ^ 2) * (x₀ ^ 2 + sx₀ ^ 2) := by ring
    rw [hsx_sq, hsx₀_sq] at h
    nlinarith [sq_nonneg (sx * x₀ - x * sx₀)]
  have ha₂_le : y * y₀ + sy * sy₀ ≤ 1 := by
    have h : (y * y₀ + sy * sy₀) ^ 2 + (sy * y₀ - y * sy₀) ^ 2 =
        (y ^ 2 + sy ^ 2) * (y₀ ^ 2 + sy₀ ^ 2) := by ring
    rw [hsy_sq, hsy₀_sq] at h
    nlinarith [sq_nonneg (sy * y₀ - y * sy₀)]
  have hd₁_eq :
      (x * y - sx * sy - (x₀ * y₀ - sx₀ * sy₀)) ^ 2 +
        (x * sy + sx * y - (x₀ * sy₀ + sx₀ * y₀)) ^ 2 =
      2 * (1 - (x * x₀ + sx * sx₀) * (y * y₀ + sy * sy₀) +
        (sx * x₀ - x * sx₀) * (sy * y₀ - y * sy₀)) := by
    have h :
        (x * y - sx * sy - (x₀ * y₀ - sx₀ * sy₀)) ^ 2 +
          (x * sy + sx * y - (x₀ * sy₀ + sx₀ * y₀)) ^ 2 =
        (x ^ 2 + sx ^ 2) * (y ^ 2 + sy ^ 2) + (x₀ ^ 2 + sx₀ ^ 2) * (y₀ ^ 2 + sy₀ ^ 2) -
          2 * ((x * x₀ + sx * sx₀) * (y * y₀ + sy * sy₀) -
            (sx * x₀ - x * sx₀) * (sy * y₀ - y * sy₀)) := by ring
    rw [h, hsx_sq, hsx₀_sq, hsy_sq, hsy₀_sq]; ring
  have hd₂_eq :
      (x * y + sx * sy - (x₀ * y₀ + sx₀ * sy₀)) ^ 2 +
        (x * sy - sx * y - (x₀ * sy₀ - sx₀ * y₀)) ^ 2 =
      2 * (1 - (x * x₀ + sx * sx₀) * (y * y₀ + sy * sy₀) -
        (sx * x₀ - x * sx₀) * (sy * y₀ - y * sy₀)) := by
    have h :
        (x * y + sx * sy - (x₀ * y₀ + sx₀ * sy₀)) ^ 2 +
          (x * sy - sx * y - (x₀ * sy₀ - sx₀ * y₀)) ^ 2 =
        (x ^ 2 + sx ^ 2) * (y ^ 2 + sy ^ 2) + (x₀ ^ 2 + sx₀ ^ 2) * (y₀ ^ 2 + sy₀ ^ 2) -
          2 * ((x * x₀ + sx * sx₀) * (y * y₀ + sy * sy₀) +
            (sx * x₀ - x * sx₀) * (sy * y₀ - y * sy₀)) := by ring
    rw [h, hsx_sq, hsx₀_sq, hsy_sq, hsy₀_sq]; ring
  have hd₁_nn : 0 ≤ (x * y - sx * sy - (x₀ * y₀ - sx₀ * sy₀)) ^ 2 +
      (x * sy + sx * y - (x₀ * sy₀ + sx₀ * y₀)) ^ 2 := by positivity
  have hd₂_nn : 0 ≤ (x * y + sx * sy - (x₀ * y₀ + sx₀ * sy₀)) ^ 2 +
      (x * sy - sx * y - (x₀ * sy₀ - sx₀ * y₀)) ^ 2 := by positivity
  have hp₁_le : |x * y - sx * sy - (x₀ * y₀ - sx₀ * sy₀)| ≤
      Real.sqrt ((x * y - sx * sy - (x₀ * y₀ - sx₀ * sy₀)) ^ 2 +
        (x * sy + sx * y - (x₀ * sy₀ + sx₀ * y₀)) ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have hp₂_le : |x * y + sx * sy - (x₀ * y₀ + sx₀ * sy₀)| ≤
      Real.sqrt ((x * y + sx * sy - (x₀ * y₀ + sx₀ * sy₀)) ^ 2 +
        (x * sy - sx * y - (x₀ * sy₀ - sx₀ * y₀)) ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have habs_le : 2 * |x * y - x₀ * y₀| ≤
      Real.sqrt ((x * y - sx * sy - (x₀ * y₀ - sx₀ * sy₀)) ^ 2 +
        (x * sy + sx * y - (x₀ * sy₀ + sx₀ * y₀)) ^ 2) +
      Real.sqrt ((x * y + sx * sy - (x₀ * y₀ + sx₀ * sy₀)) ^ 2 +
        (x * sy - sx * y - (x₀ * sy₀ - sx₀ * y₀)) ^ 2) := by
    have hsum : 2 * (x * y - x₀ * y₀) =
        (x * y - sx * sy - (x₀ * y₀ - sx₀ * sy₀)) +
          (x * y + sx * sy - (x₀ * y₀ + sx₀ * sy₀)) := by ring
    calc 2 * |x * y - x₀ * y₀| = |(2 : ℝ)| * |x * y - x₀ * y₀| := by
          rw [abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
      _ = |2 * (x * y - x₀ * y₀)| := (abs_mul 2 _).symm
      _ = |(x * y - sx * sy - (x₀ * y₀ - sx₀ * sy₀)) +
            (x * y + sx * sy - (x₀ * y₀ + sx₀ * sy₀))| := by rw [hsum]
      _ ≤ |x * y - sx * sy - (x₀ * y₀ - sx₀ * sy₀)| +
            |x * y + sx * sy - (x₀ * y₀ + sx₀ * sy₀)| := abs_add_le _ _
      _ ≤ _ := add_le_add hp₁_le hp₂_le
  have hprod_sq :
      (Real.sqrt ((x * y - sx * sy - (x₀ * y₀ - sx₀ * sy₀)) ^ 2 +
          (x * sy + sx * y - (x₀ * sy₀ + sx₀ * y₀)) ^ 2) *
        Real.sqrt ((x * y + sx * sy - (x₀ * y₀ + sx₀ * sy₀)) ^ 2 +
          (x * sy - sx * y - (x₀ * sy₀ - sx₀ * y₀)) ^ 2)) ^ 2 =
      (2 * |(x * x₀ + sx * sx₀) - (y * y₀ + sy * sy₀)|) ^ 2 := by
    have hb₁ : (sx * x₀ - x * sx₀) ^ 2 = 1 - (x * x₀ + sx * sx₀) ^ 2 := by
      have h : (x * x₀ + sx * sx₀) ^ 2 + (sx * x₀ - x * sx₀) ^ 2 =
          (x ^ 2 + sx ^ 2) * (x₀ ^ 2 + sx₀ ^ 2) := by ring
      rw [hsx_sq, hsx₀_sq] at h; linarith
    have hb₂ : (sy * y₀ - y * sy₀) ^ 2 = 1 - (y * y₀ + sy * sy₀) ^ 2 := by
      have h : (y * y₀ + sy * sy₀) ^ 2 + (sy * y₀ - y * sy₀) ^ 2 =
          (y ^ 2 + sy ^ 2) * (y₀ ^ 2 + sy₀ ^ 2) := by ring
      rw [hsy_sq, hsy₀_sq] at h; linarith
    have hbb : ((sx * x₀ - x * sx₀) * (sy * y₀ - y * sy₀)) ^ 2 =
        (1 - (x * x₀ + sx * sx₀) ^ 2) * (1 - (y * y₀ + sy * sy₀) ^ 2) := by
      rw [mul_pow, hb₁, hb₂]
    calc (Real.sqrt ((x * y - sx * sy - (x₀ * y₀ - sx₀ * sy₀)) ^ 2 +
            (x * sy + sx * y - (x₀ * sy₀ + sx₀ * y₀)) ^ 2) *
          Real.sqrt ((x * y + sx * sy - (x₀ * y₀ + sx₀ * sy₀)) ^ 2 +
            (x * sy - sx * y - (x₀ * sy₀ - sx₀ * y₀)) ^ 2)) ^ 2
        = ((x * y - sx * sy - (x₀ * y₀ - sx₀ * sy₀)) ^ 2 +
            (x * sy + sx * y - (x₀ * sy₀ + sx₀ * y₀)) ^ 2) *
          ((x * y + sx * sy - (x₀ * y₀ + sx₀ * sy₀)) ^ 2 +
            (x * sy - sx * y - (x₀ * sy₀ - sx₀ * y₀)) ^ 2) := by
          rw [mul_pow, Real.sq_sqrt hd₁_nn, Real.sq_sqrt hd₂_nn]
      _ = 4 * ((1 - (x * x₀ + sx * sx₀) * (y * y₀ + sy * sy₀)) ^ 2 -
            ((sx * x₀ - x * sx₀) * (sy * y₀ - y * sy₀)) ^ 2) := by
          rw [hd₁_eq, hd₂_eq]; ring
      _ = 4 * ((1 - (x * x₀ + sx * sx₀) * (y * y₀ + sy * sy₀)) ^ 2 -
            (1 - (x * x₀ + sx * sx₀) ^ 2) * (1 - (y * y₀ + sy * sy₀) ^ 2)) := by
          rw [hbb]
      _ = 4 * ((x * x₀ + sx * sx₀) - (y * y₀ + sy * sy₀)) ^ 2 := by ring
      _ = (2 * |(x * x₀ + sx * sx₀) - (y * y₀ + sy * sy₀)|) ^ 2 := by
          rw [mul_pow, sq_abs]; ring
  have hprod :
      Real.sqrt ((x * y - sx * sy - (x₀ * y₀ - sx₀ * sy₀)) ^ 2 +
          (x * sy + sx * y - (x₀ * sy₀ + sx₀ * y₀)) ^ 2) *
        Real.sqrt ((x * y + sx * sy - (x₀ * y₀ + sx₀ * sy₀)) ^ 2 +
          (x * sy - sx * y - (x₀ * sy₀ - sx₀ * y₀)) ^ 2) =
      2 * |(x * x₀ + sx * sx₀) - (y * y₀ + sy * sy₀)| :=
    (sq_eq_sq₀ (by positivity) (by positivity)).1 hprod_sq
  have hsum_sq :
      (Real.sqrt ((x * y - sx * sy - (x₀ * y₀ - sx₀ * sy₀)) ^ 2 +
          (x * sy + sx * y - (x₀ * sy₀ + sx₀ * y₀)) ^ 2) +
        Real.sqrt ((x * y + sx * sy - (x₀ * y₀ + sx₀ * sy₀)) ^ 2 +
          (x * sy - sx * y - (x₀ * sy₀ - sx₀ * y₀)) ^ 2)) ^ 2 ≤
      (2 * δ) ^ 2 := by
    have hexp :
        (Real.sqrt ((x * y - sx * sy - (x₀ * y₀ - sx₀ * sy₀)) ^ 2 +
            (x * sy + sx * y - (x₀ * sy₀ + sx₀ * y₀)) ^ 2) +
          Real.sqrt ((x * y + sx * sy - (x₀ * y₀ + sx₀ * sy₀)) ^ 2 +
            (x * sy - sx * y - (x₀ * sy₀ - sx₀ * y₀)) ^ 2)) ^ 2 =
        4 * (1 - (x * x₀ + sx * sx₀) * (y * y₀ + sy * sy₀) +
          |(x * x₀ + sx * sx₀) - (y * y₀ + sy * sy₀)|) := by
      calc (Real.sqrt ((x * y - sx * sy - (x₀ * y₀ - sx₀ * sy₀)) ^ 2 +
              (x * sy + sx * y - (x₀ * sy₀ + sx₀ * y₀)) ^ 2) +
            Real.sqrt ((x * y + sx * sy - (x₀ * y₀ + sx₀ * sy₀)) ^ 2 +
              (x * sy - sx * y - (x₀ * sy₀ - sx₀ * y₀)) ^ 2)) ^ 2
          = Real.sqrt ((x * y - sx * sy - (x₀ * y₀ - sx₀ * sy₀)) ^ 2 +
              (x * sy + sx * y - (x₀ * sy₀ + sx₀ * y₀)) ^ 2) ^ 2 +
            Real.sqrt ((x * y + sx * sy - (x₀ * y₀ + sx₀ * sy₀)) ^ 2 +
              (x * sy - sx * y - (x₀ * sy₀ - sx₀ * y₀)) ^ 2) ^ 2 +
            2 * (Real.sqrt ((x * y - sx * sy - (x₀ * y₀ - sx₀ * sy₀)) ^ 2 +
              (x * sy + sx * y - (x₀ * sy₀ + sx₀ * y₀)) ^ 2) *
            Real.sqrt ((x * y + sx * sy - (x₀ * y₀ + sx₀ * sy₀)) ^ 2 +
              (x * sy - sx * y - (x₀ * sy₀ - sx₀ * y₀)) ^ 2)) := by ring
        _ = 4 * (1 - (x * x₀ + sx * sx₀) * (y * y₀ + sy * sy₀) +
              |(x * x₀ + sx * sx₀) - (y * y₀ + sy * sy₀)|) := by
            rw [hprod, Real.sq_sqrt hd₁_nn, Real.sq_sqrt hd₂_nn, hd₁_eq, hd₂_eq]; ring
    rw [hexp]
    rcases le_total (x * x₀ + sx * sx₀) (y * y₀ + sy * sy₀) with hle | hle
    · rw [abs_of_nonpos (sub_nonpos.2 hle)]
      have hfac : 1 - (x * x₀ + sx * sx₀) * (y * y₀ + sy * sy₀) +
          -((x * x₀ + sx * sx₀) - (y * y₀ + sy * sy₀)) =
          (1 - (x * x₀ + sx * sx₀)) * (1 + (y * y₀ + sy * sy₀)) := by ring
      rw [hfac]
      nlinarith
    · rw [abs_of_nonneg (sub_nonneg.2 hle)]
      have hfac : 1 - (x * x₀ + sx * sx₀) * (y * y₀ + sy * sy₀) +
          ((x * x₀ + sx * sx₀) - (y * y₀ + sy * sy₀)) =
          (1 - (y * y₀ + sy * sy₀)) * (1 + (x * x₀ + sx * sx₀)) := by ring
      rw [hfac]
      nlinarith
  have hsum_le :
      Real.sqrt ((x * y - sx * sy - (x₀ * y₀ - sx₀ * sy₀)) ^ 2 +
          (x * sy + sx * y - (x₀ * sy₀ + sx₀ * y₀)) ^ 2) +
        Real.sqrt ((x * y + sx * sy - (x₀ * y₀ + sx₀ * sy₀)) ^ 2 +
          (x * sy - sx * y - (x₀ * sy₀ - sx₀ * y₀)) ^ 2) ≤ 2 * δ :=
    (sq_le_sq₀ (by positivity) (by positivity)).1 hsum_sq
  linarith

private lemma abs_unit_bilinear_sub_le {p : ℕ}
    {u u₀ v v₀ a : EuclideanSpace ℝ (Fin p)}
    (hu : ‖u‖ = 1) (hu₀ : ‖u₀‖ = 1) (hv : ‖v‖ = 1) (hv₀ : ‖v₀‖ = 1) (ha : ‖a‖ = 1)
    {δ : ℝ} (hδ : 0 ≤ δ) (hu_dist : ‖u - u₀‖ ≤ δ) (hv_dist : ‖v - v₀‖ ≤ δ) :
    |⟪u, a⟫_ℝ * ⟪a, v⟫_ℝ - ⟪u₀, a⟫_ℝ * ⟪a, v₀⟫_ℝ| ≤ δ := by
  rw [real_inner_comm v a, real_inner_comm v₀ a]
  have hx_le : ⟪u, a⟫_ℝ ^ 2 ≤ 1 := by
    have h : |⟪u, a⟫_ℝ| ≤ 1 := by simpa [hu, ha] using abs_real_inner_le_norm u a
    nlinarith [sq_abs ⟪u, a⟫_ℝ, abs_nonneg ⟪u, a⟫_ℝ]
  have hx₀_le : ⟪u₀, a⟫_ℝ ^ 2 ≤ 1 := by
    have h : |⟪u₀, a⟫_ℝ| ≤ 1 := by simpa [hu₀, ha] using abs_real_inner_le_norm u₀ a
    nlinarith [sq_abs ⟪u₀, a⟫_ℝ, abs_nonneg ⟪u₀, a⟫_ℝ]
  have hy_le : ⟪v, a⟫_ℝ ^ 2 ≤ 1 := by
    have h : |⟪v, a⟫_ℝ| ≤ 1 := by simpa [hv, ha] using abs_real_inner_le_norm v a
    nlinarith [sq_abs ⟪v, a⟫_ℝ, abs_nonneg ⟪v, a⟫_ℝ]
  have hy₀_le : ⟪v₀, a⟫_ℝ ^ 2 ≤ 1 := by
    have h : |⟪v₀, a⟫_ℝ| ≤ 1 := by simpa [hv₀, ha] using abs_real_inner_le_norm v₀ a
    nlinarith [sq_abs ⟪v₀, a⟫_ℝ, abs_nonneg ⟪v₀, a⟫_ℝ]
  have ha₁_low : 2 * (1 - (⟪u, a⟫_ℝ * ⟪u₀, a⟫_ℝ +
      Real.sqrt (1 - ⟪u, a⟫_ℝ ^ 2) * Real.sqrt (1 - ⟪u₀, a⟫_ℝ ^ 2))) ≤ δ ^ 2 := by
    have h1 := unit_inner_sub_sq_le hu hu₀ ha
    nlinarith [norm_nonneg (u - u₀)]
  have ha₂_low : 2 * (1 - (⟪v, a⟫_ℝ * ⟪v₀, a⟫_ℝ +
      Real.sqrt (1 - ⟪v, a⟫_ℝ ^ 2) * Real.sqrt (1 - ⟪v₀, a⟫_ℝ ^ 2))) ≤ δ ^ 2 := by
    have h2 := unit_inner_sub_sq_le hv hv₀ ha
    nlinarith [norm_nonneg (v - v₀)]
  exact abs_mul_sub_mul_le_of_unit hδ
    (Real.sq_sqrt (by linarith)) (Real.sq_sqrt (by linarith))
    (Real.sq_sqrt (by linarith)) (Real.sq_sqrt (by linarith))
    ha₁_low ha₂_low

/-- Net discretization bound (`\label{norm2-number}`): on an `(1 / n)`-cover `N` of the unit sphere,
`supSphereScoreBilinear α a ε ≤ maxNetScoreBilinear α a ε N + α / n`. -/
theorem supSphereScoreBilinear_le_maxNetScoreBilinear_add {n p : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hα : 0 ≤ α)
    {a : Fin n → EuclideanSpace ℝ (Fin p)} (ha : ∀ i, ‖a i‖ = 1)
    (ε : Fin n → ℝ)
    {N : Finset (EuclideanSpace ℝ (Fin p))}
    (hN_sub : (N : Set (EuclideanSpace ℝ (Fin p))) ⊆
      Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1)
    (hN_cov : Metric.IsCover (⟨1 / (n : ℝ), by positivity⟩ : ℝ≥0)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) N) :
    supSphereScoreBilinear α a ε ≤ maxNetScoreBilinear α a ε N + α / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  by_cases hs : (Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1).Nonempty
  · rw [supSphereScoreBilinear_def]
    refine csSup_le (hs.prod hs |>.image _) ?_
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    have hcov_ball := Metric.isCover_iff_subset_iUnion_closedBall.1 hN_cov
    obtain ⟨u₀, hu₀N, hu₀_ball⟩ := Set.mem_iUnion₂.1 (hcov_ball hu)
    obtain ⟨v₀, hv₀N, hv₀_ball⟩ := Set.mem_iUnion₂.1 (hcov_ball hv)
    have hu₀_sph : ‖u₀‖ = 1 := by simpa using hN_sub hu₀N
    have hv₀_sph : ‖v₀‖ = 1 := by simpa using hN_sub hv₀N
    have hu_sph : ‖u‖ = 1 := by simpa using hu
    have hv_sph : ‖v‖ = 1 := by simpa using hv
    have hu_dist : ‖u - u₀‖ ≤ 1 / (n : ℝ) := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hu₀_ball
      exact hu₀_ball
    have hv_dist : ‖v - v₀‖ ≤ 1 / (n : ℝ) := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hv₀_ball
      exact hv₀_ball
    have hdiff : |empiricalScoreBilinear α a ε u v - empiricalScoreBilinear α a ε u₀ v₀| ≤
        α / (n : ℝ) := by
      rw [empiricalScoreBilinear_def, empiricalScoreBilinear_def, ← mul_sub, abs_mul,
        abs_of_pos (by positivity)]
      calc (1 / (n : ℝ)) *
            |∑ i : Fin n, ⟪u, a i⟫_ℝ * ⟪a i, v⟫_ℝ * huberScoreDeriv α (ε i) -
              ∑ i : Fin n, ⟪u₀, a i⟫_ℝ * ⟪a i, v₀⟫_ℝ * huberScoreDeriv α (ε i)|
          = (1 / (n : ℝ)) *
              |∑ i : Fin n,
                (⟪u, a i⟫_ℝ * ⟪a i, v⟫_ℝ - ⟪u₀, a i⟫_ℝ * ⟪a i, v₀⟫_ℝ) *
                  huberScoreDeriv α (ε i)| := by
              congr 2
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ ≤ (1 / (n : ℝ)) * ∑ i : Fin n,
              |(⟪u, a i⟫_ℝ * ⟪a i, v⟫_ℝ - ⟪u₀, a i⟫_ℝ * ⟪a i, v₀⟫_ℝ) *
                huberScoreDeriv α (ε i)| := by
              gcongr
              exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ (1 / (n : ℝ)) * ∑ _i : Fin n, (1 / (n : ℝ)) * α := by
              gcongr with i _
              rw [abs_mul]
              exact mul_le_mul
                (abs_unit_bilinear_sub_le hu_sph hu₀_sph hv_sph hv₀_sph (ha i)
                  (by positivity) hu_dist hv_dist)
                (abs_huberScoreDeriv_le hα (ε i)) (abs_nonneg _) (by positivity)
        _ = α / (n : ℝ) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp [hn_pos.ne']
    have hnet : |empiricalScoreBilinear α a ε u₀ v₀| ≤ maxNetScoreBilinear α a ε N := by
      have huv_mem : (u₀, v₀) ∈ N ×ˢ N := Finset.mem_product.2 ⟨hu₀N, hv₀N⟩
      have hbdd : BddAbove ((fun uv : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
          |empiricalScoreBilinear α a ε uv.1 uv.2|) ''
            ((N ×ˢ N : Finset _) : Set _)) :=
        ((N ×ˢ N).finite_toSet.image _).bddAbove
      rw [maxNetScoreBilinear_def]
      exact le_csSup hbdd ⟨(u₀, v₀), Finset.mem_coe.2 huv_mem, rfl⟩
    have htri : |empiricalScoreBilinear α a ε u v| ≤
        |empiricalScoreBilinear α a ε u₀ v₀| +
          |empiricalScoreBilinear α a ε u v - empiricalScoreBilinear α a ε u₀ v₀| := by
      have h := abs_add_le (empiricalScoreBilinear α a ε u₀ v₀)
        (empiricalScoreBilinear α a ε u v - empiricalScoreBilinear α a ε u₀ v₀)
      simpa using h
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hs
    simp only [supSphereScoreBilinear_def, hs, Set.empty_prod, Set.image_empty, Real.sSup_empty]
    have h1 := maxNetScoreBilinear_nonneg α a ε N
    have h2 : 0 ≤ α / (n : ℝ) := by positivity
    linarith

end EventsAndDiscretization

/-! ### 3. Sub-Gaussian and Sub-Exponential Tail Bounds (`Lemma 3.1`) -/

section ConcentrationBounds

private lemma huberScoreDeriv_zero_left (u : ℝ) : huberScoreDeriv 0 u = 0 := by
  rw [huberScoreDeriv_def]; simp

private lemma integral_huberScoreDeriv_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : ℝ} (hα : 0 ≤ α) {X : Ω → ℝ}
    (h_symm : IdentDistrib X (-X) P P) :
    P[fun ω ↦ huberScoreDeriv α (X ω)] = 0 := by
  have h1 := h_symm.comp (continuous_huberScoreDeriv α).measurable
  have h_eq : (huberScoreDeriv α ∘ (-X)) = (fun ω ↦ -(huberScoreDeriv α (X ω))) :=
    funext fun ω ↦ by simp [huberScoreDeriv_neg hα]
  have hid : IdentDistrib (fun ω ↦ huberScoreDeriv α (X ω))
      (fun ω ↦ -(huberScoreDeriv α (X ω))) P P := by
    rw [← h_eq]
    exact h1
  have hint := hid.integral_eq
  rw [integral_neg] at hint
  linarith

private lemma hasSubgaussianMGF_huberScoreDeriv {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα : 0 ≤ α) {X : Ω → ℝ} (hX : Measurable X)
    (h_symm : IdentDistrib X (-X) P P) :
    HasSubgaussianMGF (fun ω ↦ huberScoreDeriv α (X ω)) ((‖α - (-α)‖₊ / 2) ^ 2) P := by
  refine hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    ((continuous_huberScoreDeriv α).measurable.comp hX).aemeasurable
    (Filter.Eventually.of_forall fun ω ↦ abs_le.1 (abs_huberScoreDeriv_le hα (X ω)))
    (integral_huberScoreDeriv_eq_zero hα h_symm)

/-- Pointwise sub-Gaussian tail bound (`\label{uav-error}`) for `empiricalScoreBilinear`
at any fixed pair `(u, v)`. -/
theorem measureReal_abs_empiricalScoreBilinear_ge_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {n p : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α)
    {a : Fin n → EuclideanSpace ℝ (Fin p)} (ha : ∀ i, ‖a i‖ = 1)
    {ε : Fin n → Ω → ℝ} (h_indep : iIndepFun ε P) (h_meas : ∀ i, Measurable (ε i))
    (h_symm : ∀ i, IdentDistrib (ε i) (-ε i) P P)
    {u v : EuclideanSpace ℝ (Fin p)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    P.real {ω | statThreshold n p * α ≤ |empiricalScoreBilinear α a (fun i ↦ ε i ω) u v|} ≤
      2 * (1 + 2 * (n : ℝ)) ^ (-(2 * (p : ℝ) + 1)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hinv_nn : 0 ≤ 1 / (n : ℝ) := by positivity
  set c : Fin n → ℝ := fun i ↦ (1 / (n : ℝ)) * ⟪u, a i⟫_ℝ * ⟪a i, v⟫_ℝ
  set Z : Fin n → Ω → ℝ := fun i ω ↦ huberScoreDeriv α (ε i ω)
  set w : Fin n → ℝ≥0 := fun i ↦ NNReal.mk (c i ^ 2) (sq_nonneg (c i)) * ((‖α - (-α)‖₊ / 2) ^ 2)
  have hw_coe : ∀ i : Fin n, (w i : ℝ) = c i ^ 2 * α ^ 2 := by
    intro i
    dsimp [w]
    rw [abs_of_nonneg (by linarith : 0 ≤ α - (-α))]
    ring
  have hZ_subG : ∀ i, HasSubgaussianMGF (Z i) ((‖α - (-α)‖₊ / 2) ^ 2) P :=
    fun i ↦ hasSubgaussianMGF_huberScoreDeriv hα.le (h_meas i) (h_symm i)
  have hZ_indep : iIndepFun Z P :=
    h_indep.comp (fun _ x ↦ huberScoreDeriv α x) fun _ ↦ (continuous_huberScoreDeriv α).measurable
  have hc_abs : ∀ i : Fin n, |c i| ≤ 1 / (n : ℝ) := by
    intro i
    have h1 : |⟪u, a i⟫_ℝ| ≤ 1 := by simpa [hu, ha i] using abs_real_inner_le_norm u (a i)
    have h2 : |⟪a i, v⟫_ℝ| ≤ 1 := by simpa [ha i, hv] using abs_real_inner_le_norm (a i) v
    have h12 : |⟪u, a i⟫_ℝ| * |⟪a i, v⟫_ℝ| ≤ 1 := by
      calc |⟪u, a i⟫_ℝ| * |⟪a i, v⟫_ℝ| ≤ 1 * 1 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
        _ = 1 := mul_one 1
    calc |c i| = (1 / (n : ℝ)) * (|⟪u, a i⟫_ℝ| * |⟪a i, v⟫_ℝ|) := by
          simp only [c, abs_mul, abs_of_pos (show 0 < 1 / (n : ℝ) by positivity)]; ring
      _ ≤ (1 / (n : ℝ)) * 1 := mul_le_mul_of_nonneg_left h12 hinv_nn
      _ = 1 / (n : ℝ) := mul_one _
  have hsum_var : ∑ i : Fin n, (w i : ℝ) ≤ α ^ 2 / (n : ℝ) := by
    calc ∑ i : Fin n, (w i : ℝ)
        = ∑ i : Fin n, c i ^ 2 * α ^ 2 := Finset.sum_congr rfl fun i _ ↦ hw_coe i
      _ ≤ ∑ _i : Fin n, (1 / (n : ℝ)) ^ 2 * α ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg α)
            rw [sq_le_sq, abs_of_nonneg hinv_nn]
            exact hc_abs i
      _ = α ^ 2 / (n : ℝ) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hn_pos.ne']
  have h_one_side : ∀ sgn : ℝ, |sgn| = 1 →
      P.real {ω | statThreshold n p * α ≤ ∑ i : Fin n, (sgn * c i) * Z i ω} ≤
        (1 + 2 * (n : ℝ)) ^ (-(2 * (p : ℝ) + 1)) := by
    intro sgn hsgn
    have h_indep' : iIndepFun (fun i ω ↦ (sgn * c i) * Z i ω) P :=
      hZ_indep.comp (fun i x ↦ (sgn * c i) * x) fun _ ↦ measurable_const.mul measurable_id
    have h_subG' : ∀ i ∈ Finset.univ,
        HasSubgaussianMGF (fun ω ↦ (sgn * c i) * Z i ω) (w i) P := by
      intro i _
      convert (hZ_subG i).const_mul (sgn * c i) using 2
      ext
      have hsgn_sq : sgn ^ 2 = 1 := by nlinarith [sq_abs sgn]
      dsimp [w]
      calc c i ^ 2 * (|α - -α| / 2) ^ 2
          = (sgn ^ 2 * c i ^ 2) * (|α - -α| / 2) ^ 2 := by rw [hsgn_sq, one_mul]
        _ = (sgn * c i) ^ 2 * (|α - -α| / 2) ^ 2 := by ring
    have ht_nonneg : 0 ≤ statThreshold n p * α := mul_nonneg (statThreshold_nonneg n p) hα.le
    have htail := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun h_indep' h_subG' ht_nonneg
    by_cases hsum0 : ∑ i : Fin n, (w i : ℝ) = 0
    · have hc_zero : ∀ i : Fin n, c i = 0 := by
        intro i
        have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ NNReal.coe_nonneg _).1
          hsum0 i (Finset.mem_univ _)
        rw [hw_coe i] at hi
        exact sq_eq_zero_iff.1 ((mul_eq_zero.1 hi).resolve_right (by positivity))
      have hempty : {ω | statThreshold n p * α ≤ ∑ i : Fin n, (sgn * c i) * Z i ω} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, hc_zero,
          mul_zero, zero_mul, Finset.sum_const_zero]
        exact mul_pos (statThreshold_pos hn) hα
      rw [hempty, measureReal_empty]
      positivity
    · have hvar_pos : 0 < 2 * ∑ i : Fin n, (w i : ℝ) := by
        have hnn : 0 ≤ ∑ i : Fin n, (w i : ℝ) := Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _
        have hpos : 0 < ∑ i : Fin n, (w i : ℝ) := lt_of_le_of_ne hnn (Ne.symm hsum0)
        linarith
      have hnum_pos : 0 < (statThreshold n p * α) ^ 2 := by
        have := statThreshold_pos (p := p) hn; positivity
      have hexp_le : -(statThreshold n p * α) ^ 2 / (2 * ∑ i : Fin n, (w i : ℝ)) ≤
          -(2 * (p : ℝ) + 1) * Real.log (1 + 2 * (n : ℝ)) := by
        calc -(statThreshold n p * α) ^ 2 / (2 * ∑ i : Fin n, (w i : ℝ))
            ≤ -(statThreshold n p * α) ^ 2 / (2 * (α ^ 2 / (n : ℝ))) := by
                rw [neg_div, neg_div, neg_le_neg_iff]
                exact div_le_div_of_nonneg_left hnum_pos.le hvar_pos (by linarith)
          _ = -((n : ℝ) * statThreshold n p ^ 2) / 2 := by
                field_simp [hn_pos.ne', hα.ne']
          _ = -(2 * (p : ℝ) + 1) * Real.log (1 + 2 * (n : ℝ)) := by
                rw [mul_sq_statThreshold hn p]; ring
      calc P.real {ω | statThreshold n p * α ≤ ∑ i : Fin n, (sgn * c i) * Z i ω}
          ≤ Real.exp (-(statThreshold n p * α) ^ 2 / (2 * (((∑ i : Fin n, w i) : ℝ≥0) : ℝ))) :=
            htail
        _ = Real.exp (-(statThreshold n p * α) ^ 2 / (2 * ∑ i : Fin n, (w i : ℝ))) := by
            push_cast; rfl
        _ ≤ Real.exp (-(2 * (p : ℝ) + 1) * Real.log (1 + 2 * (n : ℝ))) :=
            Real.exp_le_exp.2 hexp_le
        _ = (1 + 2 * (n : ℝ)) ^ (-(2 * (p : ℝ) + 1)) := by
            rw [mul_comm, Real.rpow_def_of_pos (by positivity)]
  have hsub : {ω | statThreshold n p * α ≤ |empiricalScoreBilinear α a (fun i ↦ ε i ω) u v|} ⊆
      {ω | statThreshold n p * α ≤ ∑ i : Fin n, (1 * c i) * Z i ω} ∪
        {ω | statThreshold n p * α ≤ ∑ i : Fin n, ((-1) * c i) * Z i ω} := by
    intro ω hω
    simp only [Set.mem_union, Set.mem_ofPred_eq, empiricalScoreBilinear_def, one_mul, neg_mul,
      Finset.sum_neg_distrib] at hω ⊢
    have hsum_eq : (1 / (n : ℝ)) * ∑ i : Fin n, ⟪u, a i⟫_ℝ * ⟪a i, v⟫_ℝ * Z i ω =
        ∑ i : Fin n, c i * Z i ω := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [c]; ring
    rw [hsum_eq] at hω
    exact le_abs.1 hω
  calc P.real {ω | statThreshold n p * α ≤ |empiricalScoreBilinear α a (fun i ↦ ε i ω) u v|}
      ≤ P.real ({ω | statThreshold n p * α ≤ ∑ i : Fin n, (1 * c i) * Z i ω} ∪
          {ω | statThreshold n p * α ≤ ∑ i : Fin n, ((-1) * c i) * Z i ω}) :=
        measureReal_mono hsub
    _ ≤ P.real {ω | statThreshold n p * α ≤ ∑ i : Fin n, (1 * c i) * Z i ω} +
          P.real {ω | statThreshold n p * α ≤ ∑ i : Fin n, ((-1) * c i) * Z i ω} :=
        measureReal_union_le _ _
    _ ≤ (1 + 2 * (n : ℝ)) ^ (-(2 * (p : ℝ) + 1)) +
          (1 + 2 * (n : ℝ)) ^ (-(2 * (p : ℝ) + 1)) :=
        add_le_add (h_one_side 1 (by norm_num)) (h_one_side (-1) (by norm_num))
    _ = 2 * (1 + 2 * (n : ℝ)) ^ (-(2 * (p : ℝ) + 1)) := by ring

/-- Upper bound `P.real (eventE2 α a ε)ᶜ ≤ 2 / (1 + 2 * n)` via `(1 / n)`-covering of $S^{p-1}$
and union bound over `N ×ˢ N`. -/
theorem measureReal_compl_eventE2_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {n p : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 ≤ α)
    {a : Fin n → EuclideanSpace ℝ (Fin p)} (ha : ∀ i, ‖a i‖ = 1)
    {ε : Fin n → Ω → ℝ} (h_indep : iIndepFun ε P) (h_meas : ∀ i, Measurable (ε i))
    (h_symm : ∀ i, IdentDistrib (ε i) (-ε i) P P) :
    P.real (eventE2 α a ε)ᶜ ≤ 2 / (1 + 2 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · have hempty : (eventE2 0 a ε)ᶜ = ∅ := by
      ext ω
      simp only [Set.mem_compl_iff, mem_eventE2_iff, supSphereScoreBilinear_def,
        empiricalScoreBilinear_def, huberScoreDeriv_zero_left, mul_zero, Finset.sum_const_zero,
        abs_zero, zero_div, add_zero, Set.mem_empty_iff_false, iff_false, not_not]
      exact Real.sSup_le (by rintro _ ⟨_, _, rfl⟩; exact le_rfl) le_rfl
    rw [hempty, measureReal_empty]
    positivity
  · set η : ℝ≥0 := ⟨1 / (n : ℝ), by positivity⟩
    have hη_coe : (η : ℝ) = 1 / (n : ℝ) := rfl
    have hη : η ≠ 0 := by
      intro h0
      have : (η : ℝ) = 0 := congrArg NNReal.toReal h0
      rw [hη_coe] at this
      exact (div_ne_zero one_ne_zero hn_pos.ne') this
    obtain ⟨N, hN_sub, hN_cov, hN_card⟩ :=
      TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ (Fin p)) hη
    rw [finrank_euclideanSpace_fin] at hN_card
    have hN_card' : (N.card : ℝ) ≤ (1 + 2 * (n : ℝ)) ^ p := by
      have hdiv : (1 + 2 / (η : ℝ)) = 1 + 2 * (n : ℝ) := by
        rw [hη_coe]
        field_simp [hn_pos.ne']
      rwa [hdiv] at hN_card
    have hcompl_sub : (eventE2 α a ε)ᶜ ⊆
        ⋃ uv ∈ N ×ˢ N, {ω | statThreshold n p * α ≤
          |empiricalScoreBilinear α a (fun i ↦ ε i ω) uv.1 uv.2|} := by
      intro ω hω
      simp only [Set.mem_compl_iff, mem_eventE2_iff, not_le] at hω
      have hdisc := supSphereScoreBilinear_le_maxNetScoreBilinear_add hn hα_pos.le ha
        (fun i ↦ ε i ω) hN_sub hN_cov
      have hmax_lt : statThreshold n p * α < maxNetScoreBilinear α a (fun i ↦ ε i ω) N := by
        linarith
      by_cases hne : (N ×ˢ N).Nonempty
      · have hfin : ((fun uv : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
            |empiricalScoreBilinear α a (fun i ↦ ε i ω) uv.1 uv.2|) ''
              ((N ×ˢ N : Finset _) : Set _)).Finite :=
          (N ×ˢ N).finite_toSet.image _
        have hne_img : ((fun uv : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
            |empiricalScoreBilinear α a (fun i ↦ ε i ω) uv.1 uv.2|) ''
              ((N ×ˢ N : Finset _) : Set _)).Nonempty :=
          (Finset.coe_nonempty.2 hne).image _
        rw [maxNetScoreBilinear_def, lt_csSup_iff hfin.bddAbove hne_img] at hmax_lt
        obtain ⟨_, ⟨uv, huv_mem, rfl⟩, huv_lt⟩ := hmax_lt
        exact Set.mem_iUnion₂.2 ⟨uv, Finset.mem_coe.1 huv_mem, huv_lt.le⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        simp only [maxNetScoreBilinear_def, hne, Finset.coe_empty, Set.image_empty,
          Real.sSup_empty] at hmax_lt
        exfalso
        exact not_lt_of_ge (mul_nonneg (statThreshold_nonneg n p) hα_pos.le) hmax_lt
    have hfin_net : P (⋃ uv ∈ N ×ˢ N, {ω | statThreshold n p * α ≤
        |empiricalScoreBilinear α a (fun i ↦ ε i ω) uv.1 uv.2|}) ≠ ∞ :=
      measure_ne_top P _
    calc P.real (eventE2 α a ε)ᶜ
        ≤ P.real (⋃ uv ∈ N ×ˢ N, {ω | statThreshold n p * α ≤
            |empiricalScoreBilinear α a (fun i ↦ ε i ω) uv.1 uv.2|}) :=
          measureReal_mono hcompl_sub hfin_net
      _ ≤ ∑ uv ∈ N ×ˢ N, P.real {ω | statThreshold n p * α ≤
            |empiricalScoreBilinear α a (fun i ↦ ε i ω) uv.1 uv.2|} :=
          measureReal_biUnion_finset_le (N ×ˢ N) _
      _ ≤ ∑ _uv ∈ N ×ˢ N, 2 * (1 + 2 * (n : ℝ)) ^ (-(2 * (p : ℝ) + 1)) := by
          gcongr with uv huv
          obtain ⟨huN, hvN⟩ := Finset.mem_product.1 huv
          exact measureReal_abs_empiricalScoreBilinear_ge_le hn hα_pos ha h_indep h_meas h_symm
            (by simpa using hN_sub huN) (by simpa using hN_sub hvN)
      _ = ((N ×ˢ N).card : ℝ) * (2 * (1 + 2 * (n : ℝ)) ^ (-(2 * (p : ℝ) + 1))) := by
          simp
      _ ≤ ((1 + 2 * (n : ℝ)) ^ p) ^ 2 * (2 * (1 + 2 * (n : ℝ)) ^ (-(2 * (p : ℝ) + 1))) := by
          gcongr
          rw [Finset.card_product, Nat.cast_mul, sq]
          exact mul_le_mul hN_card' hN_card' (Nat.cast_nonneg _) (by positivity)
      _ = 2 / (1 + 2 * (n : ℝ)) := by
          have hb : (0 : ℝ) < 1 + 2 * (n : ℝ) := by positivity
          have hp2 : ((1 + 2 * (n : ℝ)) ^ p) ^ 2 =
              (1 + 2 * (n : ℝ)) ^ ((p : ℝ) + (p : ℝ)) := by
            calc ((1 + 2 * (n : ℝ)) ^ p) ^ 2
                = ((1 + 2 * (n : ℝ)) ^ (p : ℝ)) ^ (2 : ℝ) := by norm_cast
              _ = (1 + 2 * (n : ℝ)) ^ ((p : ℝ) * 2) := (Real.rpow_mul hb.le _ _).symm
              _ = (1 + 2 * (n : ℝ)) ^ ((p : ℝ) + (p : ℝ)) := by congr 1; ring
          rw [hp2, mul_comm _ (2 * _), mul_assoc, ← Real.rpow_add hb]
          have hexp : -(2 * (p : ℝ) + 1) + ((p : ℝ) + (p : ℝ)) = (-1 : ℝ) := by ring
          rw [hexp, Real.rpow_neg_one, div_eq_mul_inv]

private lemma hasSubexponentialMGF_of_identDistrib {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} {K : ℝ}
    (hX : TauCeti.Probability.HasSubexponentialMGF X K P)
    (hXY : IdentDistrib Y X P P) :
    TauCeti.Probability.HasSubexponentialMGF Y K P where
  parameter_pos := hX.parameter_pos
  integrable := (hXY.integrable_iff).2 hX.integrable
  integrable_exp_mul_centered t ht := by
    have heq_mean : P[Y] = P[X] := hXY.integral_eq
    let g : ℝ → ℝ := fun z ↦ Real.exp (t * (z - P[X]))
    have hg : Measurable g := Measurable.exp (measurable_const.mul (measurable_id.sub_const _))
    have hcomp : IdentDistrib (g ∘ Y) (g ∘ X) P P := hXY.comp hg
    have hcomp' : IdentDistrib (fun ω ↦ Real.exp (t * (Y ω - P[Y])))
        (fun ω ↦ Real.exp (t * (X ω - P[X]))) P P := by
      simpa [g, Function.comp_def, heq_mean] using hcomp
    exact (hcomp'.integrable_iff).2 (hX.integrable_exp_mul_centered t ht)
  centered_mgf_le t ht := by
    have heq_mean : P[Y] = P[X] := hXY.integral_eq
    let g : ℝ → ℝ := fun z ↦ Real.exp (t * (z - P[X]))
    have hg : Measurable g := Measurable.exp (measurable_const.mul (measurable_id.sub_const _))
    have hcomp : IdentDistrib (g ∘ Y) (g ∘ X) P P := hXY.comp hg
    have hcomp' : IdentDistrib (fun ω ↦ Real.exp (t * (Y ω - P[Y])))
        (fun ω ↦ Real.exp (t * (X ω - P[X]))) P P := by
      simpa [g, Function.comp_def, heq_mean] using hcomp
    unfold mgf
    rw [hcomp'.integral_eq]
    exact hX.centered_mgf_le t ht

/-- Sub-exponential Bernstein tail bound (`\label{prob-E1}`) for `(eventE1 P p ε)ᶜ`. -/
theorem measureReal_compl_eventE1_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) (p : ℕ)
    {ε : Fin n → Ω → ℝ} (h_indep : iIndepFun ε P)
    (h_ident : ∀ i, IdentDistrib (ε i) (ε ⟨0, hn⟩) P P)
    {K : ℝ} (h_subexp : TauCeti.Probability.HasSubexponentialMGF
      (fun ω ↦ |ε ⟨0, hn⟩ ω|) K P) :
    P.real (eventE1 P p ε)ᶜ ≤
      Real.exp (-(n : ℝ) * statThreshold n p ^ 2 /
        (4 * (K ^ 2 + K * statThreshold n p))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set μ₀ : ℝ := P[fun ω' ↦ |ε ⟨0, hn⟩ ω'|]
  set Y : Fin n → Ω → ℝ := fun i ω ↦ |ε i ω| - μ₀
  have h_abs_ident : ∀ i : Fin n,
      IdentDistrib (fun ω ↦ |ε i ω|) (fun ω ↦ |ε ⟨0, hn⟩ ω|) P P :=
    fun i ↦ (h_ident i).comp continuous_abs.measurable
  have hY_subexp : ∀ i : Fin n, TauCeti.Probability.HasSubexponentialMGF (Y i) K P := by
    intro i
    have hsub_i := hasSubexponentialMGF_of_identDistrib h_subexp (h_abs_ident i)
    have hmean_i : P[fun ω ↦ |ε i ω|] = μ₀ := (h_abs_ident i).integral_eq
    simpa [Y, hmean_i] using hsub_i.center
  have hY_mean : ∀ i : Fin n, P[Y i] = 0 := by
    intro i
    have hint_i : Integrable (fun ω ↦ |ε i ω|) P :=
      ((h_abs_ident i).integrable_iff).2 h_subexp.integrable
    rw [integral_sub hint_i (integrable_const μ₀), integral_const, probReal_univ, one_smul,
      (h_abs_ident i).integral_eq, sub_self]
  have hY_indep : iIndepFun Y P :=
    h_indep.comp (fun _ x ↦ |x| - μ₀) fun _ ↦ continuous_abs.measurable.sub_const μ₀
  have hcompl_sub : (eventE1 P p ε)ᶜ ⊆ {ω | (n : ℝ) * statThreshold n p ≤ ∑ i : Fin n, Y i ω} := by
    intro ω hω
    simp only [Set.mem_compl_iff, mem_eventE1_iff hn, not_le] at hω
    simp only [Set.mem_ofPred_eq, Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hmul : μ₀ + statThreshold n p < (1 / (n : ℝ)) * ∑ i : Fin n, |ε i ω| := hω
    rw [one_div, inv_mul_eq_div, lt_div_iff₀ hn_pos] at hmul
    linarith
  have ht_pos : 0 < (n : ℝ) * statThreshold n p := mul_pos hn_pos (statThreshold_pos hn)
  calc P.real (eventE1 P p ε)ᶜ
      ≤ P.real {ω | (n : ℝ) * statThreshold n p ≤ ∑ i : Fin n, Y i ω} :=
        measureReal_mono hcompl_sub
    _ ≤ Real.exp (-((n : ℝ) * statThreshold n p) ^ 2 /
          (4 * (((Finset.univ : Finset (Fin n)).card : ℝ) * K ^ 2 +
            K * ((n : ℝ) * statThreshold n p)))) :=
        hY_indep.measureReal_sum_ge_le_of_hasSubexponentialMGF h_subexp.parameter_pos
          (fun i _ ↦ hY_subexp i) (fun i _ ↦ hY_mean i) ht_pos
    _ = Real.exp (-(n : ℝ) * statThreshold n p ^ 2 /
          (4 * (K ^ 2 + K * statThreshold n p))) := by
        simp only [Finset.card_univ, Fintype.card_fin]
        congr 1
        field_simp [hn_pos.ne']

/-- Explicit finite-sample lower bound on `P.real (eventE1 P p ε ∩ eventE2 α a ε)` (`Lemma 3.1`). -/
theorem le_measureReal_eventE1_inter_eventE2 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {n p : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 ≤ α)
    {a : Fin n → EuclideanSpace ℝ (Fin p)} (ha : ∀ i, ‖a i‖ = 1)
    {ε : Fin n → Ω → ℝ} (h_indep : iIndepFun ε P) (h_meas : ∀ i, Measurable (ε i))
    (h_ident : ∀ i, IdentDistrib (ε i) (ε ⟨0, hn⟩) P P)
    (h_symm : ∀ i, IdentDistrib (ε i) (-ε i) P P)
    {K : ℝ} (h_subexp : TauCeti.Probability.HasSubexponentialMGF
      (fun ω ↦ |ε ⟨0, hn⟩ ω|) K P) :
    1 - Real.exp (-(n : ℝ) * statThreshold n p ^ 2 /
        (4 * (K ^ 2 + K * statThreshold n p))) - 2 / (1 + 2 * (n : ℝ)) ≤
      P.real (eventE1 P p ε ∩ eventE2 α a ε) := by
  have h1 : 1 ≤ P.real (eventE1 P p ε ∩ eventE2 α a ε) +
      P.real (eventE1 P p ε ∩ eventE2 α a ε)ᶜ := by
    calc (1 : ℝ) = P.real Set.univ := probReal_univ.symm
      _ ≤ P.real ((eventE1 P p ε ∩ eventE2 α a ε) ∪
            (eventE1 P p ε ∩ eventE2 α a ε)ᶜ) :=
          measureReal_mono (Set.union_compl_self _).ge
      _ ≤ P.real (eventE1 P p ε ∩ eventE2 α a ε) +
            P.real (eventE1 P p ε ∩ eventE2 α a ε)ᶜ :=
          measureReal_union_le _ _
  have hcompl : P.real (eventE1 P p ε ∩ eventE2 α a ε)ᶜ ≤
      P.real (eventE1 P p ε)ᶜ + P.real (eventE2 α a ε)ᶜ := by
    rw [Set.compl_inter]
    exact measureReal_union_le _ _
  linarith [measureReal_compl_eventE1_le (by omega) p h_indep h_ident h_subexp,
    measureReal_compl_eventE2_le hn hα ha h_indep h_meas h_symm]

/-- Asymptotic concentration (`Lemma 3.1`, `\label{prob-E1E2}`):
$\mathbb{P}(E_1 \cap E_2) \to 1$ as $n \to \infty$ whenever $1 \le p_n$ and
$p_n \log n / n \to 0$. -/
theorem tendsto_measureReal_eventE1_inter_eventE2
    {p : ℕ → ℕ} (hp_pos : ∀ᶠ n in atTop, 1 ≤ p n)
    (hp_rate : Tendsto (fun n : ℕ ↦ (p n : ℝ) * Real.log n / (n : ℝ)) atTop (𝓝 0))
    {α : ℕ → ℝ} (hα : ∀ᶠ n in atTop, 0 ≤ α n)
    {a : ∀ n, Fin n → EuclideanSpace ℝ (Fin (p n))} (ha : ∀ n i, ‖a n i‖ = 1)
    {Ω : ℕ → Type*} {instM : ∀ n, MeasurableSpace (Ω n)}
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {ε : ∀ n, Fin n → Ω n → ℝ}
    (h_indep : ∀ n, iIndepFun (ε n) (P n))
    (h_meas : ∀ n i, Measurable (ε n i))
    (h_ident : ∀ n (hn : 0 < n) i, IdentDistrib (ε n i) (ε n ⟨0, hn⟩) (P n) (P n))
    (h_symm : ∀ n i, IdentDistrib (ε n i) (-ε n i) (P n) (P n))
    {K : ℝ} (h_subexp : ∀ n (hn : 0 < n),
      TauCeti.Probability.HasSubexponentialMGF (fun ω ↦ |ε n ⟨0, hn⟩ ω|) K (P n)) :
    Tendsto (fun n : ℕ ↦
        (P n).real (eventE1 (P n) (p n) (ε n) ∩ eventE2 (α n) (a n) (ε n)))
      atTop (𝓝 1) := by
  have hK : 0 < K := (h_subexp 1 zero_lt_one).parameter_pos
  have ht_zero : Tendsto (fun n : ℕ ↦ statThreshold n (p n)) atTop (𝓝 0) :=
    tendsto_statThreshold_zero hp_pos hp_rate
  have h_net_zero : Tendsto (fun n : ℕ ↦ 2 / (1 + 2 * (n : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_left atTop 1
        (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two))
  have h_den : Tendsto (fun n : ℕ ↦ 4 * (K ^ 2 + K * statThreshold n (p n)))
      atTop (𝓝 (4 * K ^ 2)) := by
    have h1 : Tendsto (fun n : ℕ ↦ K ^ 2 + K * statThreshold n (p n))
        atTop (𝓝 (K ^ 2 + K * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul ht_zero)
    simpa using h1.const_mul 4
  have h_num : Tendsto (fun n : ℕ ↦ (n : ℝ) * statThreshold n (p n) ^ 2) atTop atTop := by
    refine tendsto_atTop_mono' (f₁ := fun n : ℕ ↦ 6 * Real.log (1 + 2 * (n : ℝ))) atTop ?_ ?_
    · filter_upwards [eventually_ge_atTop 1, hp_pos] with n hn hp
      have hp_ge : (1 : ℝ) ≤ (p n : ℝ) := by exact_mod_cast hp
      have hlog : 0 ≤ Real.log (1 + 2 * (n : ℝ)) :=
        Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n])
      rw [mul_sq_statThreshold hn (p n)]
      nlinarith
    · have hlog : Tendsto (fun n : ℕ ↦ Real.log (1 + 2 * (n : ℝ))) atTop atTop :=
        Real.tendsto_log_atTop.comp
          (tendsto_atTop_add_const_left atTop 1
            (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two))
      exact hlog.const_mul_atTop (by norm_num)
  have h_ratio : Tendsto (fun n : ℕ ↦
      (n : ℝ) * statThreshold n (p n) ^ 2 / (4 * (K ^ 2 + K * statThreshold n (p n))))
      atTop atTop := by
    have h_inv : Tendsto (fun n : ℕ ↦ (4 * (K ^ 2 + K * statThreshold n (p n)))⁻¹)
        atTop (𝓝 ((4 * K ^ 2)⁻¹)) := h_den.inv₀ (by positivity)
    have h_mul := h_inv.pos_mul_atTop (by positivity) h_num
    simpa only [div_eq_inv_mul] using h_mul
  have h_exp_zero : Tendsto (fun n : ℕ ↦
      Real.exp (-(n : ℝ) * statThreshold n (p n) ^ 2 /
        (4 * (K ^ 2 + K * statThreshold n (p n))))) atTop (𝓝 0) := by
    have h_neg : Tendsto (fun n : ℕ ↦
        -((n : ℝ) * statThreshold n (p n) ^ 2 /
          (4 * (K ^ 2 + K * statThreshold n (p n))))) atTop atBot :=
      tendsto_neg_atTop_atBot.comp h_ratio
    have h_eq : (fun n : ℕ ↦
        Real.exp (-(n : ℝ) * statThreshold n (p n) ^ 2 /
          (4 * (K ^ 2 + K * statThreshold n (p n))))) =
        (fun n : ℕ ↦ Real.exp (-((n : ℝ) * statThreshold n (p n) ^ 2 /
          (4 * (K ^ 2 + K * statThreshold n (p n)))))) := by
      ext n; ring_nf
    rw [h_eq]
    exact Real.tendsto_exp_atBot.comp h_neg
  have h_low : Tendsto (fun n : ℕ ↦
      1 - Real.exp (-(n : ℝ) * statThreshold n (p n) ^ 2 /
        (4 * (K ^ 2 + K * statThreshold n (p n)))) - 2 / (1 + 2 * (n : ℝ)))
      atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.sub h_exp_zero).sub h_net_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_low tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1, hα] with n hn hαn
    exact le_measureReal_eventE1_inter_eventE2 hn hαn (ha n) (h_indep n) (h_meas n)
      (h_ident n hn) (h_symm n) (h_subexp n hn)
  · filter_upwards with n
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

end ConcentrationBounds

end Papers.arxiv_2505_23273
