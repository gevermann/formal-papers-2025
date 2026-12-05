module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinonso Onah, Roman Firt, Kristel
   Michielsen, "Empirical Quantum Advantage in Constrained Optimization from Encoded Unitary
   Designs", arXiv:2511.14296 (v1), https://arxiv.org/abs/2511.14296. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_14296.GlobalTwoDesign
public import Papers.arxiv_2511_14296.TSPApplication

import PaperLib.Probability.Combinatorics.SetBernoulli.SecondMoment
import TauCeti.Topology.Instances.Matrix

/-!
# Encoded 2-Design Anticoncentration and Rank-$S$ Feasible-Projector Moments

This module formalizes Corollary `\ref{cor:pz-constant}` (`\eqref{eq:ce-SoverD}`,
`main-ce-qaoa.tex:1628–1647`) and Appendices `\ref{sec:detail-second-moment-single-target}` and
`\ref{sec:rank-S-second-moment}` (`app_ceqaoa.tex:433–688`) from `arXiv:2511.14296v1` under
standard Lean axioms:

1. **Single-target moments and Paley–Zygmund anticoncentration**: exact $1/D$ and
   $2 / (D(D + 1))$ moments (`\eqref{eq:EX-detail}`, `\eqref{eq:EX2-final}`), $\varepsilon$-design
   perturbation bounds (`\eqref{eq:EX2-approx-design}`), and constant-measure $\Omega(1)$
   Paley–Zygmund lower tails on `Fin m → Fin n` (`D = n ^ m`) composed directly with
   Theorem `\ref{thm:global-2design}` Cases (i) and (ii) (inheriting qualitative finite-depth
   convergence and the `IsPairwisePenalty` / non-resonance repairs).
2. **Rank-$S$ feasible-projector moments and Paley–Zygmund tails**: orthogonal projector
   `feasibleProjector K` onto `K.feasibleSet`, exact first/second moments $S/D$ and
   $(S^2 + S)/(D(D + 1)) \le 2(S/D)^2$ (`\eqref{eq:EY2-rankS}`, `\eqref{eq:EY2-rankS-final}`),
   $\varepsilon$-design perturbation bounds, and Paley–Zygmund feasible-mass tails.
3. **Intended-domain witnesses**: instantiated directly on `permConstraintKernel` and the
   anchored $4$-city TSP kernel `anchoredTspKernel 3 fourCityDist` ($S = 6$, $D = 27$).

## Source correspondence
- `main-ce-qaoa.tex` lines 1628–1647 (`\label{cor:pz-constant}`,
  `\eqref{eq:ce-SoverD}`).
- `app_ceqaoa.tex` lines 433–688
  (`\label{sec:detail-second-moment-single-target}`,
  `\eqref{eq:EY2-rankS}`, `\eqref{eq:EY2-rankS-final}`).

## Formalization Notes
- Inherits Theorem `\ref{thm:global-2design}` repairs from `GlobalTwoDesign` in
  `encoded_pz_anticoncentration_case_i` (`IsPairwisePenalty pen`) and
  `encoded_pz_anticoncentration_case_ii` (non-resonant edge gates). -/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2511_14296

open MeasureTheory ProbabilityTheory QuantumInformation
open scoped BigOperators InnerProductSpace Matrix MatrixGroups ENNReal

/-! ### 1. Normalized encoded states and single-target overlap identities -/

section SingleTargetAnticoncentration

/-- Coordinate sum-of-squares normalization for any `IsNormalizedState` in `EuclideanSpace ℂ ι`. -/
theorem sum_norm_sq_of_isNormalizedState {ι : Type*} [Fintype ι]
    {φ : EuclideanSpace ℂ ι} (hφ : IsNormalizedState φ) :
    ∑ i : ι, ‖φ.ofLp i‖ ^ 2 = 1 := by
  have h1 : ‖φ‖ ^ 2 = 1 := by rw [(isNormalizedState_iff φ).mp hφ, one_pow]
  rwa [EuclideanSpace.norm_sq_eq] at h1

/-- Inner-product Born overlap $|\langle x | U | \phi \rangle|^2$ coincides with coordinate entry
`‖(U *ᵥ φ.ofLp) x‖ ^ 2`. -/
theorem norm_inner_single_toEuclideanLin_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (φ : EuclideanSpace ℂ ι) (x : ι) :
    ‖⟪EuclideanSpace.single x (1 : ℂ), Matrix.toEuclideanLin U φ⟫_ℂ‖ ^ 2 =
      ‖(U *ᵥ φ.ofLp) x‖ ^ 2 := by
  have h : ⟪EuclideanSpace.single x (1 : ℂ), Matrix.toEuclideanLin U φ⟫_ℂ =
      (U *ᵥ φ.ofLp) x := by
    rw [EuclideanSpace.inner_single_left]
    simp
  rw [h]

/-- Exact unitary $1$-design single-target overlap mean (`\eqref{eq:EX-detail}`):
$\mathbb{E}_U[|\langle x | U | \phi \rangle|^2] = 1 / n^m$. -/
theorem encoded_singleTarget_firstMoment_of_oneDesign {m n : ℕ}
    {μ : Measure (Matrix.unitaryGroup (Fin m → Fin n) ℂ)}
    (hμ : Matrix.IsMeasureUnitaryDesign 1 μ)
    {φ : EuclideanSpace ℂ (Fin m → Fin n)} (hφ : IsNormalizedState φ) (x : Fin m → Fin n) :
    (∫ U : Matrix.unitaryGroup (Fin m → Fin n) ℂ,
      ‖((U : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ) *ᵥ φ.ofLp) x‖ ^ 2 ∂μ) =
      ((n : ℝ) ^ m)⁻¹ := by
  have hcard : (Fintype.card (Fin m → Fin n) : ℝ) = (n : ℝ) ^ m := by simp
  rw [← hcard]
  exact Matrix.integral_norm_mulVec_sq_of_oneDesign hμ (sum_norm_sq_of_isNormalizedState hφ) x

/-- Exact unitary $2$-design single-target second moment (`\eqref{eq:EX2-final}`):
$\mathbb{E}_U[|\langle x | U | \phi \rangle|^4] = 2 / (n^m (n^m + 1))$. -/
theorem encoded_singleTarget_secondMoment_of_twoDesign {m n : ℕ}
    {μ : Measure (Matrix.unitaryGroup (Fin m → Fin n) ℂ)}
    (hμ : Matrix.IsMeasureUnitaryDesign 2 μ)
    {φ : EuclideanSpace ℂ (Fin m → Fin n)} (hφ : IsNormalizedState φ) (x : Fin m → Fin n) :
    (∫ U : Matrix.unitaryGroup (Fin m → Fin n) ℂ,
      (‖((U : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ) *ᵥ φ.ofLp) x‖ ^ 2) ^ 2 ∂μ) =
      2 / ((n : ℝ) ^ m * ((n : ℝ) ^ m + 1)) := by
  have hcard : (Fintype.card (Fin m → Fin n) : ℝ) = (n : ℝ) ^ m := by simp
  rw [← hcard]
  exact Matrix.integral_norm_mulVec_pow_four_of_twoDesign hμ
    (sum_norm_sq_of_isNormalizedState hφ) x

/-- Exact unitary $2$-design Paley–Zygmund lower tail (`\eqref{eq:PZ-single-target-detail}`):
$\Pr[|\langle x | U | \phi \rangle|^2 \ge 1 / (2 n^m)] \ge (n^m + 1) / (8 n^m)$. -/
theorem encoded_pz_anticoncentration_of_twoDesign {m n : ℕ}
    {μ : Measure (Matrix.unitaryGroup (Fin m → Fin n) ℂ)}
    (hμ : Matrix.IsMeasureUnitaryDesign 2 μ)
    {φ : EuclideanSpace ℂ (Fin m → Fin n)} (hφ : IsNormalizedState φ) (x : Fin m → Fin n) :
    ((n : ℝ) ^ m + 1) / (8 * (n : ℝ) ^ m) ≤
      μ.real {U : Matrix.unitaryGroup (Fin m → Fin n) ℂ |
        (2 * (n : ℝ) ^ m)⁻¹ ≤
          ‖((U : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ) *ᵥ φ.ofLp) x‖ ^ 2} := by
  have hcard : (Fintype.card (Fin m → Fin n) : ℝ) = (n : ℝ) ^ m := by simp
  rw [← hcard]
  exact Matrix.measureReal_le_norm_mulVec_sq_of_twoDesign hμ
    (sum_norm_sq_of_isNormalizedState hφ) x

/-- First-moment perturbation bound for $\varepsilon$-approximate $2$-designs
(`app_ceqaoa.tex:630`): $|\mathbb{E}[X] - 1 / n^m| \le \varepsilon$. -/
theorem encoded_singleTarget_firstMoment_sub_le {m n : ℕ} {ε : ℝ}
    {μ : Measure (Matrix.unitaryGroup (Fin m → Fin n) ℂ)}
    (hμ : Matrix.IsApproxUnitaryDesign 2 ε μ)
    {φ : EuclideanSpace ℂ (Fin m → Fin n)} (hφ : IsNormalizedState φ) (x : Fin m → Fin n) :
    |(∫ U : Matrix.unitaryGroup (Fin m → Fin n) ℂ,
        ‖((U : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ) *ᵥ φ.ofLp) x‖ ^ 2 ∂μ) -
      ((n : ℝ) ^ m)⁻¹| ≤ ε := by
  have hcard : (Fintype.card (Fin m → Fin n) : ℝ) = (n : ℝ) ^ m := by simp
  rw [← hcard]
  exact Matrix.abs_integral_norm_mulVec_sq_sub_le hμ (sum_norm_sq_of_isNormalizedState hφ) x

/-- Second-moment perturbation bound for $\varepsilon$-approximate $2$-designs
(`\eqref{eq:EX2-approx-design}`): $|\mathbb{E}[X^2] - 2 / (n^m (n^m + 1))| \le \varepsilon$. -/
theorem encoded_singleTarget_secondMoment_sub_le {m n : ℕ} {ε : ℝ}
    {μ : Measure (Matrix.unitaryGroup (Fin m → Fin n) ℂ)}
    (hμ : Matrix.IsApproxUnitaryDesign 2 ε μ)
    {φ : EuclideanSpace ℂ (Fin m → Fin n)} (hφ : IsNormalizedState φ) (x : Fin m → Fin n) :
    |(∫ U : Matrix.unitaryGroup (Fin m → Fin n) ℂ,
        (‖((U : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ) *ᵥ φ.ofLp) x‖ ^ 2) ^ 2 ∂μ) -
      2 / ((n : ℝ) ^ m * ((n : ℝ) ^ m + 1))| ≤ ε := by
  have hcard : (Fintype.card (Fin m → Fin n) : ℝ) = (n : ℝ) ^ m := by simp
  rw [← hcard]
  exact Matrix.abs_integral_norm_mulVec_pow_four_sub_le hμ
    (sum_norm_sq_of_isNormalizedState hφ) x

/-- **Corollary `\ref{cor:pz-constant}`** (`\eqref{eq:ce-SoverD}`, general
$\varepsilon$-approximate unitary $2$-design): for $\varepsilon \le 1 / (2 n^m)$,
$\Pr[|\langle x | U | \phi \rangle|^2 \ge 1 / (2 n^m)] \ge
((2 n^m)^{-1} - \varepsilon)^2 / (2 / (n^m (n^m + 1)) + \varepsilon)$. -/
theorem encoded_pz_anticoncentration_of_approxTwoDesign {m n : ℕ} {ε : ℝ}
    {μ : Measure (Matrix.unitaryGroup (Fin m → Fin n) ℂ)}
    (hμ : Matrix.IsApproxUnitaryDesign 2 ε μ)
    {φ : EuclideanSpace ℂ (Fin m → Fin n)} (hφ : IsNormalizedState φ)
    (hε : ε ≤ (2 * (n : ℝ) ^ m)⁻¹) (x : Fin m → Fin n) :
    (((2 * (n : ℝ) ^ m)⁻¹ - ε) ^ 2) / (2 / ((n : ℝ) ^ m * ((n : ℝ) ^ m + 1)) + ε) ≤
      μ.real {U : Matrix.unitaryGroup (Fin m → Fin n) ℂ |
        (2 * (n : ℝ) ^ m)⁻¹ ≤
          ‖((U : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ) *ᵥ φ.ofLp) x‖ ^ 2} := by
  have hcard : (Fintype.card (Fin m → Fin n) : ℝ) = (n : ℝ) ^ m := by simp
  rw [← hcard]
  exact Matrix.measureReal_half_inv_card_le_norm_mulVec_sq_of_approxTwoDesign hμ
    (sum_norm_sq_of_isNormalizedState hφ) (by simpa [hcard] using hε) x

/-- Dimension-independent $\Omega(1)$ specialization of **Corollary `\ref{cor:pz-constant}`**: when
$n \ge 1$ and $\varepsilon \le 1 / (4 (n^m)^2)$, the Paley–Zygmund probability is bounded below
by the universal constant $1 / 36$. -/
theorem encoded_pz_constant_lower_of_approxTwoDesign {m n : ℕ} (hn : 0 < n) {ε : ℝ}
    {μ : Measure (Matrix.unitaryGroup (Fin m → Fin n) ℂ)}
    (hμ : Matrix.IsApproxUnitaryDesign 2 ε μ)
    {φ : EuclideanSpace ℂ (Fin m → Fin n)} (hφ : IsNormalizedState φ)
    (hε : ε ≤ (4 * ((n : ℝ) ^ m) ^ 2)⁻¹) (x : Fin m → Fin n) :
    (1 / 36 : ℝ) ≤
      μ.real {U : Matrix.unitaryGroup (Fin m → Fin n) ℂ |
        (2 * (n : ℝ) ^ m)⁻¹ ≤
          ‖((U : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ) *ᵥ φ.ofLp) x‖ ^ 2} := by
  set D : ℝ := (n : ℝ) ^ m
  have hD : 1 ≤ D := one_le_pow₀ (Nat.one_le_cast.mpr hn)
  have hD_pos : 0 < D := by positivity
  have hε_half : ε ≤ (2 * D)⁻¹ := hε.trans (inv_anti₀ (by positivity) (by nlinarith))
  have hpz := encoded_pz_anticoncentration_of_approxTwoDesign hμ hφ hε_half x
  have hε_qtr : ε ≤ (4 * D)⁻¹ := hε.trans (inv_anti₀ (by positivity) (by nlinarith))
  have hsub : (4 * D)⁻¹ ≤ (2 * D)⁻¹ - ε := by
    have h42 : (2 * D)⁻¹ - (4 * D)⁻¹ = (4 * D)⁻¹ := by field_simp [hD_pos.ne']; ring
    linarith
  have hnum : (16 * D ^ 2)⁻¹ ≤ ((2 * D)⁻¹ - ε) ^ 2 := by
    calc
      (16 * D ^ 2)⁻¹ = ((4 * D)⁻¹) ^ 2 := by ring
      _ ≤ ((2 * D)⁻¹ - ε) ^ 2 := pow_le_pow_left₀ (by positivity) hsub 2
  have h2_le : 2 / (D * (D + 1)) ≤ 2 / D ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
  have hden_le : 2 / (D * (D + 1)) + ε ≤ 9 / (4 * D ^ 2) := by
    calc
      2 / (D * (D + 1)) + ε ≤ 2 / D ^ 2 + (4 * D ^ 2)⁻¹ := add_le_add h2_le hε
      _ = 9 / (4 * D ^ 2) := by field_simp [hD_pos.ne']; ring
  have hden_pos : 0 < 2 / (D * (D + 1)) + ε := by
    have hε0 : 0 ≤ ε := ((Matrix.isApproxUnitaryDesign_def 2 ε μ).mp hμ).2.1
    positivity
  have hrat : (1 / 36 : ℝ) ≤
      (((2 * D)⁻¹ - ε) ^ 2) / (2 / (D * (D + 1)) + ε) := by
    calc
      (1 / 36 : ℝ) = (16 * D ^ 2)⁻¹ / (9 / (4 * D ^ 2)) := by
          field_simp [hD_pos.ne']; norm_num
      _ ≤ (((2 * D)⁻¹ - ε) ^ 2) / (9 / (4 * D ^ 2)) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ (((2 * D)⁻¹ - ε) ^ 2) / (2 / (D * (D + 1)) + ε) :=
          div_le_div_of_nonneg_left (sq_nonneg _) hden_pos hden_le
  exact hrat.trans hpz

/-- **Corollary `\ref{cor:pz-constant}` composed with Theorem `\ref{thm:global-2design}` Case (i)**:
under connected pairwise `pen` (`IsPairwisePenalty`) and continuous local/global phase densities,
there exist finite depths `(L_loc, L_glob)` for which alternating CE-QAOA circuits achieve the
dimension-independent $1 / 36$ Paley–Zygmund overlap tail for every target $x$ and normalized
input $|\phi\rangle$ (qualitative fixed-$(m,n)$ convergence without uniform polynomial gap
scaling). -/
theorem encoded_pz_anticoncentration_case_i {m n : ℕ} (hn : 2 ≤ n)
    (pen : (Fin m → Fin n) → ℝ) (hpair : IsPairwisePenalty pen)
    (hconn : (blockInteractionGraph pen).Connected)
    (ρ_glob : ℝ → ℝ≥0∞) [IsProbabilityMeasure (MeasureTheory.volume.withDensity ρ_glob)]
    (k : Fin m → Fin n) (ρ_loc : ℝ → ℝ≥0∞)
    [IsProbabilityMeasure (MeasureTheory.volume.withDensity ρ_loc)]
    {φ : EuclideanSpace ℂ (Fin m → Fin n)} (hφ : IsNormalizedState φ) (x : Fin m → Fin n) :
    ∃ L_loc L_glob : ℕ, (1 / 36 : ℝ) ≤
      (iteratedCircuitMeasure (ceqaoaCaseILayerMeasure (fun b ↦ iteratedCircuitMeasure
        (scaledBlockRandomPulseMeasure (pauliZBlockSpectrum n (k b)) qubitPulseScale
          (MeasureTheory.volume.withDensity ρ_loc)) L_loc)
        pen (MeasureTheory.volume.withDensity ρ_glob)) L_glob).real
        {U : Matrix.unitaryGroup (Fin m → Fin n) ℂ |
          (2 * (n : ℝ) ^ m)⁻¹ ≤
            ‖((U : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ) *ᵥ φ.ofLp) x‖ ^ 2} := by
  have hεpos : 0 < (4 * ((n : ℝ) ^ m) ^ 2)⁻¹ := by
    have hn0 : 0 < n := by omega
    positivity
  obtain ⟨L_loc, L_glob, hdes⟩ := exists_depth_isApproxUnitaryDesign_case_i hn pen hpair hconn
    k ρ_loc ρ_glob hεpos
  exact ⟨L_loc, L_glob,
    encoded_pz_constant_lower_of_approxTwoDesign (by omega) hdes hφ le_rfl x⟩

/-- **Corollary `\ref{cor:pz-constant}` composed with Theorem `\ref{thm:global-2design}`**
**Case (ii)**: under a connected block-interaction graph and non-resonant edge-random penalty
updates at fixed angle $\gamma$, there exist finite depths `(L_loc, L_glob)` achieving the
dimension-independent $1 / 36$ Paley–Zygmund overlap tail (qualitative fixed-$(m,n)$ convergence
without uniform polynomial gap scaling). -/
theorem encoded_pz_anticoncentration_case_ii {m n : ℕ} {E : Type*}
    [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E]
    (hn : 2 ≤ n) (pen : (Fin m → Fin n) → ℝ) (hconn : (blockInteractionGraph pen).Connected)
    (penEdge : E → (Fin m → Fin n) → ℝ) (μ_edge : Measure E) [IsProbabilityMeasure μ_edge]
    (γ : ℝ)
    (hfull : ∀ b b' : Fin m, (blockInteractionGraph pen).Adj b b' →
      ∃ e : E, μ_edge {e} ≠ 0 ∧
        (∀ z₁ z₂ : Fin m → Fin n, z₁ b = z₂ b → z₁ b' = z₂ b' → penEdge e z₁ = penEdge e z₂) ∧
        ∃ z₀ : Fin m → Fin n, 1 < operatorSchmidtRank (twoQuditDiagGate (penEdge e) z₀ b b' γ))
    (k : Fin m → Fin n) (ρ_loc : ℝ → ℝ≥0∞)
    [IsProbabilityMeasure (MeasureTheory.volume.withDensity ρ_loc)]
    {φ : EuclideanSpace ℂ (Fin m → Fin n)} (hφ : IsNormalizedState φ) (x : Fin m → Fin n) :
    ∃ L_loc L_glob : ℕ, (1 / 36 : ℝ) ≤
      (iteratedCircuitMeasure (ceqaoaCaseIILayerMeasure (fun b ↦ iteratedCircuitMeasure
        (scaledBlockRandomPulseMeasure (pauliZBlockSpectrum n (k b)) qubitPulseScale
          (MeasureTheory.volume.withDensity ρ_loc)) L_loc)
        penEdge μ_edge γ) L_glob).real
        {U : Matrix.unitaryGroup (Fin m → Fin n) ℂ |
          (2 * (n : ℝ) ^ m)⁻¹ ≤
            ‖((U : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ) *ᵥ φ.ofLp) x‖ ^ 2} := by
  have hεpos : 0 < (4 * ((n : ℝ) ^ m) ^ 2)⁻¹ := by
    have hn0 : 0 < n := by omega
    positivity
  obtain ⟨L_loc, L_glob, hdes⟩ := exists_depth_isApproxUnitaryDesign_case_ii hn pen hconn penEdge
    μ_edge γ hfull k ρ_loc hεpos
  exact ⟨L_loc, L_glob,
    encoded_pz_constant_lower_of_approxTwoDesign (by omega) hdes hφ le_rfl x⟩

end SingleTargetAnticoncentration

/-! ### 2. Rank-$S$ feasible projector moments (`App \ref{sec:rank-S-second-moment}`) -/

section RankSFeasibleProjector

/-- Orthogonal projector $P_F = \sum_{z \in F} |z\rangle\langle z|$ onto the zero-penalty
feasible set `K.feasibleSet` (`app_ceqaoa.tex:640`). -/
def feasibleProjector {m n : ℕ} (K : CEQAOAKernel m n) :
    Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ :=
  Matrix.diagonal fun z ↦ if z ∈ K.feasibleSet then 1 else 0

lemma feasibleProjector_def {m n : ℕ} (K : CEQAOAKernel m n) :
    feasibleProjector K = Matrix.diagonal fun z ↦ if z ∈ K.feasibleSet then 1 else 0 := rfl

@[simp] lemma feasibleProjector_apply_same {m n : ℕ} (K : CEQAOAKernel m n) (z : Fin m → Fin n) :
    feasibleProjector K z z = if z ∈ K.feasibleSet then 1 else 0 := by
  simp [feasibleProjector_def]

@[simp] lemma feasibleProjector_apply_ne {m n : ℕ} (K : CEQAOAKernel m n)
    {z w : Fin m → Fin n} (h : z ≠ w) : feasibleProjector K z w = 0 := by
  simp [feasibleProjector_def, Matrix.diagonal_apply_ne _ h]

theorem isHermitian_feasibleProjector {m n : ℕ} (K : CEQAOAKernel m n) :
    (feasibleProjector K).IsHermitian := by
  rw [feasibleProjector_def]
  ext i j
  by_cases hij : i = j
  · subst hij; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq]; split_ifs <;> simp
  · simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ hij,
      Matrix.diagonal_apply_ne _ (Ne.symm hij)]

theorem feasibleProjector_mul_self {m n : ℕ} (K : CEQAOAKernel m n) :
    feasibleProjector K * feasibleProjector K = feasibleProjector K := by
  rw [feasibleProjector_def, Matrix.diagonal_mul_diagonal]
  congr 1; ext z; split_ifs <;> simp

@[simp] theorem trace_feasibleProjector {m n : ℕ} (K : CEQAOAKernel m n) :
    (feasibleProjector K).trace = (K.feasibleSet.card : ℂ) := by
  rw [feasibleProjector_def, Matrix.trace_diagonal]
  simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

theorem re_trace_feasibleProjector {m n : ℕ} (K : CEQAOAKernel m n) :
    ((feasibleProjector K).trace).re = (K.feasibleSet.card : ℝ) := by
  rw [trace_feasibleProjector, Complex.natCast_re]

private lemma conj_vecMulVec_star_encoded {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (φ : ι → ℂ) :
    A * Matrix.vecMulVec φ (star φ) * Aᴴ = Matrix.vecMulVec (A *ᵥ φ) (star (A *ᵥ φ)) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply, Pi.star_apply,
    Matrix.mulVec, dotProduct, star_sum, star_mul']
  calc
    ∑ l : ι, (∑ k : ι, A i k * (φ k * star (φ l))) * star (A j l)
      = ∑ l : ι, ∑ k : ι, A i k * φ k * (star (A j l) * star (φ l)) := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ k : ι, ∑ l : ι, A i k * φ k * (star (A j l) * star (φ l)) := Finset.sum_comm
    _ = (∑ k : ι, A i k * φ k) * ∑ l : ι, star (A j l) * star (φ l) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm

/-- Identification of the projector trace observable $\mathrm{Tr}(P_F U |\phi\rangle\langle\phi|
U^\dagger)$ with total feasible-set Born probability mass
$Y(U) = \sum_{z \in F} |\langle z | U | \phi \rangle|^2$. -/
theorem re_trace_feasibleProjector_eq_sum {m n : ℕ} (K : CEQAOAKernel m n)
    (U : Matrix.unitaryGroup (Fin m → Fin n) ℂ) (φ : EuclideanSpace ℂ (Fin m → Fin n)) :
    ((feasibleProjector K * (U : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ) *
      Matrix.vecMulVec φ.ofLp (star φ.ofLp) *
      (U : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ)ᴴ).trace).re =
      ∑ z ∈ K.feasibleSet,
        ‖((U : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ) *ᵥ φ.ofLp) z‖ ^ 2 := by
  let ψ : (Fin m → Fin n) → ℂ := (U : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ) *ᵥ φ.ofLp
  rw [Matrix.mul_assoc (feasibleProjector K), Matrix.mul_assoc (feasibleProjector K),
    conj_vecMulVec_star_encoded (U : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ) φ.ofLp]
  change ((feasibleProjector K * Matrix.vecMulVec ψ (star ψ)).trace).re =
    ∑ z ∈ K.feasibleSet, ‖ψ z‖ ^ 2
  have htr : (feasibleProjector K * Matrix.vecMulVec ψ (star ψ)).trace =
      ∑ z : Fin m → Fin n,
        if z ∈ K.feasibleSet then ((‖ψ z‖ ^ 2 : ℝ) : ℂ) else 0 := by
    rw [feasibleProjector_def, Matrix.trace]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
      one_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.vecMulVec_apply,
      Pi.star_apply, RCLike.star_def, Complex.mul_conj', Complex.ofReal_pow]
  rw [htr, Complex.re_sum]
  simp_rw [apply_ite Complex.re, Complex.ofReal_re, Complex.zero_re]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- Exact unitary $1$-design mean feasible mass (`app_ceqaoa.tex:650`):
$\mathbb{E}_U[Y] = S / D$. -/
theorem feasibleProjector_firstMoment_of_oneDesign {m n : ℕ} (K : CEQAOAKernel m n)
    {μ : Measure (Matrix.unitaryGroup (Fin m → Fin n) ℂ)}
    (hμ : Matrix.IsMeasureUnitaryDesign 1 μ)
    {φ : EuclideanSpace ℂ (Fin m → Fin n)} (hφ : IsNormalizedState φ) :
    (∫ U : Matrix.unitaryGroup (Fin m → Fin n) ℂ,
      ∑ z ∈ K.feasibleSet,
        ‖((U : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ) *ᵥ φ.ofLp) z‖ ^ 2 ∂μ) =
      (K.feasibleSet.card : ℝ) / (n : ℝ) ^ m := by
  have hcard : (Fintype.card (Fin m → Fin n) : ℝ) = (n : ℝ) ^ m := by simp
  simp_rw [← re_trace_feasibleProjector_eq_sum K]
  rw [Matrix.integral_re_trace_proj_conj_vecMulVec_of_oneDesign hμ
      (sum_norm_sq_of_isNormalizedState hφ) (feasibleProjector K),
    re_trace_feasibleProjector, hcard]

/-- Exact unitary $2$-design feasible-mass second moment (`\eqref{eq:EY2-rankS}`,
`\eqref{eq:EY2-rankS-final}`): $\mathbb{E}_U[Y^2] = (S^2 + S) / (D (D + 1))$. -/
theorem feasibleProjector_secondMoment_of_twoDesign {m n : ℕ} (K : CEQAOAKernel m n)
    {μ : Measure (Matrix.unitaryGroup (Fin m → Fin n) ℂ)}
    (hμ : Matrix.IsMeasureUnitaryDesign 2 μ)
    {φ : EuclideanSpace ℂ (Fin m → Fin n)} (hφ : IsNormalizedState φ) :
    (∫ U : Matrix.unitaryGroup (Fin m → Fin n) ℂ,
      (∑ z ∈ K.feasibleSet,
        ‖((U : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ) *ᵥ φ.ofLp) z‖ ^ 2) ^ 2 ∂μ) =
      ((K.feasibleSet.card : ℝ) ^ 2 + (K.feasibleSet.card : ℝ)) /
        ((n : ℝ) ^ m * ((n : ℝ) ^ m + 1)) := by
  have hcard : (Fintype.card (Fin m → Fin n) : ℝ) = (n : ℝ) ^ m := by simp
  simp_rw [← re_trace_feasibleProjector_eq_sum K]
  rw [Matrix.integral_sq_re_trace_proj_conj_vecMulVec_of_twoDesign hμ
      (sum_norm_sq_of_isNormalizedState hφ) (isHermitian_feasibleProjector K)
      (feasibleProjector_mul_self K),
    re_trace_feasibleProjector, hcard]

/-- Quadratic upper bound (`app_ceqaoa.tex:682–687`): when $S = |F| \ge 1$,
$\mathbb{E}_U[Y^2] \le 2 (S / D)^2$. -/
theorem feasibleProjector_secondMoment_le_of_twoDesign {m n : ℕ} (K : CEQAOAKernel m n)
    (hne : K.feasibleSet.Nonempty)
    {μ : Measure (Matrix.unitaryGroup (Fin m → Fin n) ℂ)}
    (hμ : Matrix.IsMeasureUnitaryDesign 2 μ)
    {φ : EuclideanSpace ℂ (Fin m → Fin n)} (hφ : IsNormalizedState φ) :
    (∫ U : Matrix.unitaryGroup (Fin m → Fin n) ℂ,
      (∑ z ∈ K.feasibleSet,
        ‖((U : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ) *ᵥ φ.ofLp) z‖ ^ 2) ^ 2 ∂μ) ≤
      2 * ((K.feasibleSet.card : ℝ) / (n : ℝ) ^ m) ^ 2 := by
  have hcard : (Fintype.card (Fin m → Fin n) : ℝ) = (n : ℝ) ^ m := by simp
  have hS : (1 : ℝ) ≤ ((feasibleProjector K).trace).re := by
    rw [re_trace_feasibleProjector]; exact Nat.one_le_cast.mpr hne.card_pos
  simp_rw [← re_trace_feasibleProjector_eq_sum K]
  rw [← hcard, ← re_trace_feasibleProjector K]
  exact Matrix.integral_sq_re_trace_proj_conj_vecMulVec_le_of_twoDesign hμ
    (sum_norm_sq_of_isNormalizedState hφ) (isHermitian_feasibleProjector K)
    (feasibleProjector_mul_self K) hS

private lemma nonempty_of_isNormalizedState {ι : Type*} [Fintype ι]
    {φ : EuclideanSpace ℂ ι} (hφ : IsNormalizedState φ) : Nonempty ι := by
  by_contra hne
  rw [not_nonempty_iff] at hne
  have hs := sum_norm_sq_of_isNormalizedState hφ
  rw [Fintype.sum_empty] at hs
  norm_num at hs

/-- First-moment perturbation bound for the rank-$S$ feasible projector under an
$\varepsilon$-approximate $2$-design: $|\mathbb{E}[Y] - S / D| \le S \varepsilon$. -/
theorem feasibleProjector_firstMoment_sub_le {m n : ℕ} (K : CEQAOAKernel m n) {ε : ℝ}
    {μ : Measure (Matrix.unitaryGroup (Fin m → Fin n) ℂ)}
    (hμ : Matrix.IsApproxUnitaryDesign 2 ε μ)
    {φ : EuclideanSpace ℂ (Fin m → Fin n)} (hφ : IsNormalizedState φ) :
    |(∫ U : Matrix.unitaryGroup (Fin m → Fin n) ℂ,
        ∑ z ∈ K.feasibleSet,
          ‖((U : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ) *ᵥ φ.ofLp) z‖ ^ 2 ∂μ) -
      (K.feasibleSet.card : ℝ) / (n : ℝ) ^ m| ≤ (K.feasibleSet.card : ℝ) * ε := by
  have := nonempty_of_isNormalizedState hφ
  have hcard : (Fintype.card (Fin m → Fin n) : ℝ) = (n : ℝ) ^ m := by simp
  simp_rw [← re_trace_feasibleProjector_eq_sum K]
  have h := Matrix.abs_integral_re_trace_proj_conj_vecMulVec_sub_le hμ.one_of_two
    (sum_norm_sq_of_isNormalizedState hφ) (isHermitian_feasibleProjector K)
    (feasibleProjector_mul_self K)
  rwa [re_trace_feasibleProjector, hcard] at h

/-- Second-moment perturbation bound for the rank-$S$ feasible projector under an
$\varepsilon$-approximate $2$-design:
$|\mathbb{E}[Y^2] - (S^2 + S) / (D (D + 1))| \le S^2 \varepsilon$. -/
theorem feasibleProjector_secondMoment_sub_le {m n : ℕ} (K : CEQAOAKernel m n) {ε : ℝ}
    {μ : Measure (Matrix.unitaryGroup (Fin m → Fin n) ℂ)}
    (hμ : Matrix.IsApproxUnitaryDesign 2 ε μ)
    {φ : EuclideanSpace ℂ (Fin m → Fin n)} (hφ : IsNormalizedState φ) :
    |(∫ U : Matrix.unitaryGroup (Fin m → Fin n) ℂ,
        (∑ z ∈ K.feasibleSet,
          ‖((U : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ) *ᵥ φ.ofLp) z‖ ^ 2) ^ 2 ∂μ) -
      ((K.feasibleSet.card : ℝ) ^ 2 + (K.feasibleSet.card : ℝ)) /
        ((n : ℝ) ^ m * ((n : ℝ) ^ m + 1))| ≤ (K.feasibleSet.card : ℝ) ^ 2 * ε := by
  have hcard : (Fintype.card (Fin m → Fin n) : ℝ) = (n : ℝ) ^ m := by simp
  simp_rw [← re_trace_feasibleProjector_eq_sum K]
  have h := Matrix.abs_integral_sq_re_trace_proj_conj_vecMulVec_sub_le hμ
    (sum_norm_sq_of_isNormalizedState hφ) (isHermitian_feasibleProjector K)
    (feasibleProjector_mul_self K)
  rwa [re_trace_feasibleProjector, hcard] at h

private lemma memLp_feasibleMass {m n : ℕ} (K : CEQAOAKernel m n)
    (μ : Measure (Matrix.unitaryGroup (Fin m → Fin n) ℂ)) [IsFiniteMeasure μ]
    (φ : EuclideanSpace ℂ (Fin m → Fin n)) :
    MemLp (fun U : Matrix.unitaryGroup (Fin m → Fin n) ℂ ↦
      ∑ z ∈ K.feasibleSet,
        ‖((U : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ) *ᵥ φ.ofLp) z‖ ^ 2) 2 μ := by
  have hcont : Continuous (fun U : Matrix.unitaryGroup (Fin m → Fin n) ℂ ↦
      ∑ z ∈ K.feasibleSet,
        ‖((U : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ) *ᵥ φ.ofLp) z‖ ^ 2) := by
    refine continuous_finsetSum _ fun z _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    exact ((continuous_finsetSum _ fun j _ ↦
      (continuous_subtype_val.matrix_elem z j).mul continuous_const).norm).pow 2
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  exact MemLp.of_bound hcont.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun U ↦ hC U (Set.mem_univ U))

private lemma one_le_card_domain {m n : ℕ} (hne : Nonempty (Fin m → Fin n)) :
    (1 : ℝ) ≤ (n : ℝ) ^ m := by
  by_cases hm : m = 0
  · subst hm; simp
  · obtain ⟨z⟩ := hne
    exact one_le_pow₀ (Nat.one_le_cast.mpr (Fin.pos (z ⟨0, Nat.pos_of_ne_zero hm⟩)))

/-- Rank-$S$ Paley–Zygmund lower tail for total feasible-set probability mass under an
$\varepsilon$-approximate unitary $2$-design (and $\Omega(1)$ when $\varepsilon = O(1 / D^2)$). -/
theorem feasibleProjector_pz_of_approxTwoDesign {m n : ℕ} (K : CEQAOAKernel m n)
    (hne : K.feasibleSet.Nonempty) {ε : ℝ}
    {μ : Measure (Matrix.unitaryGroup (Fin m → Fin n) ℂ)}
    (hμ : Matrix.IsApproxUnitaryDesign 2 ε μ)
    {φ : EuclideanSpace ℂ (Fin m → Fin n)} (hφ : IsNormalizedState φ)
    (hε : ε ≤ (2 * (n : ℝ) ^ m)⁻¹) :
    (((K.feasibleSet.card : ℝ) / (2 * (n : ℝ) ^ m) - (K.feasibleSet.card : ℝ) * ε) ^ 2) /
        (((K.feasibleSet.card : ℝ) ^ 2 + (K.feasibleSet.card : ℝ)) /
          ((n : ℝ) ^ m * ((n : ℝ) ^ m + 1)) + (K.feasibleSet.card : ℝ) ^ 2 * ε) ≤
      μ.real {U : Matrix.unitaryGroup (Fin m → Fin n) ℂ |
        (K.feasibleSet.card : ℝ) / (2 * (n : ℝ) ^ m) ≤
          ∑ z ∈ K.feasibleSet,
            ‖((U : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ) *ᵥ φ.ofLp) z‖ ^ 2} := by
  have := ((Matrix.isApproxUnitaryDesign_def 2 ε μ).mp hμ).1
  set D : ℝ := (n : ℝ) ^ m
  set S : ℝ := (K.feasibleSet.card : ℝ)
  have hD : 1 ≤ D := one_le_card_domain (let ⟨z, _⟩ := hne; ⟨z⟩)
  have hS : 1 ≤ S := Nat.one_le_cast.mpr hne.card_pos
  rcases eq_or_lt_of_le hε with rfl | hε_lt
  · have hzero : S / (2 * D) - S * (2 * D)⁻¹ = 0 := by ring
    rw [hzero, zero_pow two_ne_zero, zero_div]
    exact measureReal_nonneg
  · set m₁ := ∫ U : Matrix.unitaryGroup (Fin m → Fin n) ℂ,
      ∑ z ∈ K.feasibleSet,
        ‖((U : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ) *ᵥ φ.ofLp) z‖ ^ 2 ∂μ
    set m₂ := ∫ U : Matrix.unitaryGroup (Fin m → Fin n) ℂ,
      (∑ z ∈ K.feasibleSet,
        ‖((U : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ) *ᵥ φ.ofLp) z‖ ^ 2) ^ 2 ∂μ
    have hb1 := (abs_le.mp (feasibleProjector_firstMoment_sub_le K hμ hφ)).1
    have hb2 := (abs_le.mp (feasibleProjector_secondMoment_sub_le K hμ hφ)).2
    have hS2D_pos : 0 < S / (2 * D) := by positivity
    have hsub_eq : S / D - S / (2 * D) = S / (2 * D) := by
      field_simp [(by positivity : D ≠ 0)]; ring
    have hm1_gt : S / (2 * D) < m₁ := by
      have hlt : S * ε < S / (2 * D) := by
        rw [div_eq_mul_inv]
        exact mul_lt_mul_of_pos_left hε_lt (by positivity)
      linarith
    have hm1_pos : 0 < m₁ := hS2D_pos.trans hm1_gt
    let θ : ℝ := (S / (2 * D)) / m₁
    have hθ0 : 0 ≤ θ := div_nonneg hS2D_pos.le hm1_pos.le
    have hθ1 : θ ≤ 1 := (div_le_one hm1_pos).mpr hm1_gt.le
    have hpz := paley_zygmund_ge (P := μ) (memLp_feasibleMass K μ φ)
      (Filter.Eventually.of_forall fun U ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      hm1_pos hθ0 hθ1
    have hm2_pos : 0 < m₂ :=
      integral_sq_pos_of_integral_pos (memLp_feasibleMass K μ φ) hm1_pos
    have hθm : θ * m₁ = S / (2 * D) := div_mul_cancel₀ _ hm1_pos.ne'
    have hnum_eq : (1 - θ) ^ 2 * m₁ ^ 2 = (m₁ - S / (2 * D)) ^ 2 := by
      calc
        (1 - θ) ^ 2 * m₁ ^ 2 = (m₁ - θ * m₁) ^ 2 := by ring
        _ = (m₁ - S / (2 * D)) ^ 2 := by rw [hθm]
    have hnum_le : (S / (2 * D) - S * ε) ^ 2 ≤ (1 - θ) ^ 2 * m₁ ^ 2 := by
      rw [hnum_eq]
      exact pow_le_pow_left₀ (by
        rw [div_eq_mul_inv]
        exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left hε_lt.le (by positivity)))
        (by linarith) 2
    rw [hθm] at hpz
    refine (div_le_div₀ (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hnum_le hm2_pos
      (by linarith)).trans hpz

/-- Exact unitary $2$-design rank-$S$ Paley–Zygmund lower tail (`app_ceqaoa.tex:676–688`): when
$S = |F| \ge 1$, $\Pr[Y \ge S / (2D)] \ge 1 / 8$. -/
theorem feasibleProjector_pz_of_twoDesign {m n : ℕ} (K : CEQAOAKernel m n)
    (hne : K.feasibleSet.Nonempty)
    {μ : Measure (Matrix.unitaryGroup (Fin m → Fin n) ℂ)}
    (hμ : Matrix.IsMeasureUnitaryDesign 2 μ)
    {φ : EuclideanSpace ℂ (Fin m → Fin n)} (hφ : IsNormalizedState φ) :
    (1 / 8 : ℝ) ≤
      μ.real {U : Matrix.unitaryGroup (Fin m → Fin n) ℂ |
        (K.feasibleSet.card : ℝ) / (2 * (n : ℝ) ^ m) ≤
          ∑ z ∈ K.feasibleSet,
            ‖((U : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ) *ᵥ φ.ofLp) z‖ ^ 2} := by
  have happrox := Matrix.IsMeasureUnitaryDesign.isApproxUnitaryDesign hμ le_rfl
  set D : ℝ := (n : ℝ) ^ m
  set S : ℝ := (K.feasibleSet.card : ℝ)
  have hD : 1 ≤ D := one_le_card_domain (let ⟨z, _⟩ := hne; ⟨z⟩)
  have hS : 1 ≤ S := Nat.one_le_cast.mpr hne.card_pos
  have hpz := feasibleProjector_pz_of_approxTwoDesign K hne happrox hφ (by positivity)
  simp only [mul_zero, sub_zero, add_zero] at hpz
  have hnum : (S / (2 * D)) ^ 2 = S ^ 2 / (4 * D ^ 2) := by ring
  have hden_le : (S ^ 2 + S) / (D * (D + 1)) ≤ 2 * S ^ 2 / D ^ 2 := by
    calc
      (S ^ 2 + S) / (D * (D + 1)) ≤ (2 * S ^ 2) / (D * (D + 1)) := by
        gcongr; nlinarith
      _ ≤ 2 * S ^ 2 / D ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  have hrat : (1 / 8 : ℝ) ≤ (S / (2 * D)) ^ 2 / ((S ^ 2 + S) / (D * (D + 1))) := by
    calc
      (1 / 8 : ℝ) = (S ^ 2 / (4 * D ^ 2)) / (2 * S ^ 2 / D ^ 2) := by
          field_simp [(by positivity : S ≠ 0), (by positivity : D ≠ 0)]; norm_num
      _ = (S / (2 * D)) ^ 2 / (2 * S ^ 2 / D ^ 2) := by rw [hnum]
      _ ≤ (S / (2 * D)) ^ 2 / ((S ^ 2 + S) / (D * (D + 1))) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden_le
  exact hrat.trans hpz

end RankSFeasibleProjector

/-! ### 3. Concrete intended-domain anticoncentration witnesses -/

section ConcreteWitnesses

/-- End-to-end single-target anticoncentration witness on `permConstraintKernel n obj` ($n \ge 2$):
for any normalized input state `φ` (in particular `uniformBlockState n n`) and target basis state
`x`, finite-depth Case (i) alternating circuits hit overlap `≥ 1 / (2 n^n)` with probability
at least `1 / 36`. -/
theorem permConstraintKernel_caseI_pz_witness {n : ℕ} (hn : 2 ≤ n)
    (obj : (Fin n → Fin n) → ℝ) (x : Fin n → Fin n) :
    ∃ L_loc L_glob : ℕ, (1 / 36 : ℝ) ≤
      (iteratedCircuitMeasure (ceqaoaCaseILayerMeasure (fun _ : Fin n ↦ iteratedCircuitMeasure
        (scaledBlockRandomPulseMeasure (pauliZBlockSpectrum n ⟨0, by omega⟩) qubitPulseScale
          (MeasureTheory.volume.withDensity unitIntervalDensity)) L_loc)
        (permConstraintKernel n obj).pen
        (MeasureTheory.volume.withDensity unitIntervalDensity)) L_glob).real
        {U : Matrix.unitaryGroup (Fin n → Fin n) ℂ |
          (2 * (n : ℝ) ^ n)⁻¹ ≤
            ‖((U : Matrix (Fin n → Fin n) (Fin n → Fin n) ℂ) *ᵥ
              (uniformBlockState n n).ofLp) x‖ ^ 2} :=
  encoded_pz_anticoncentration_case_i hn (permConstraintKernel n obj).pen
    (isPairwisePenalty_permConstraintKernel obj)
    (connected_blockInteractionGraph_permConstraintKernel (by omega) obj)
    unitIntervalDensity (fun _ ↦ ⟨0, by omega⟩) unitIntervalDensity
    (isNormalizedState_uniformBlockState (by omega)) x

/-- End-to-end rank-$S$ feasible-mass witness on the anchored $4$-city TSP kernel
`anchoredTspKernel 3 fourCityDist` ($S = 6$ feasible tours out of $D = 27$ encoded basis states):
finite-depth Case (i) circuits starting from `uniformBlockState 3 3` achieve total feasible-set
probability mass at least `1 / 9 = 6 / 54` with probability at least `1 / 8`. -/
theorem anchoredTsp_fourCity_caseI_pz_witness :
    let K := anchoredTspKernel 3 fourCityDist
    ∃ L_loc L_glob : ℕ, (1 / 8 : ℝ) ≤
      (iteratedCircuitMeasure (ceqaoaCaseILayerMeasure (fun _ : Fin 3 ↦ iteratedCircuitMeasure
        (scaledBlockRandomPulseMeasure (pauliZBlockSpectrum 3 ⟨0, by decide⟩) qubitPulseScale
          (MeasureTheory.volume.withDensity unitIntervalDensity)) L_loc)
        K.pen (MeasureTheory.volume.withDensity unitIntervalDensity)) L_glob).real
        {U : Matrix.unitaryGroup (Fin 3 → Fin 3) ℂ |
          (6 / 54 : ℝ) ≤
            ∑ z ∈ K.feasibleSet,
              ‖((U : Matrix (Fin 3 → Fin 3) (Fin 3 → Fin 3) ℂ) *ᵥ
                (uniformBlockState 3 3).ofLp) z‖ ^ 2} := by
  intro K
  let ε0 : ℝ := (1080 : ℝ)⁻¹
  have hε0 : 0 < ε0 := by norm_num
  obtain ⟨L_loc, L_glob, hdes⟩ := exists_depth_isApproxUnitaryDesign_case_i (by decide : 2 ≤ 3)
    K.pen (isPairwisePenalty_permConstraintKernel (anchoredTspObj fourCityDist))
    (connected_blockInteractionGraph_permConstraintKernel (by decide) _)
    (fun _ ↦ ⟨0, by decide⟩) unitIntervalDensity unitIntervalDensity hε0
  have hcard : K.feasibleSet.card = 6 := by
    change (anchoredTspKernel 3 fourCityDist).feasibleSet.card = 6
    have h := card_anchoredFeasibleSet 3 fourCityDist
    rw [anchoredFeasibleSet_eq_image,
      Finset.card_image_of_injective _ (fun _ _ heq ↦ anchorExtend_injective heq)] at h
    exact h
  have hne : K.feasibleSet.Nonempty := Finset.card_pos.mp (by rw [hcard]; decide)
  have hpz := feasibleProjector_pz_of_approxTwoDesign K hne hdes
    (isNormalizedState_uniformBlockState (by decide)) (by norm_num [ε0])
  rw [hcard] at hpz
  have hbound : (1 / 8 : ℝ) ≤
      (((6 : ℝ) / (2 * (3 : ℝ) ^ 3) - (6 : ℝ) * ε0) ^ 2) /
        (((6 : ℝ) ^ 2 + (6 : ℝ)) / ((3 : ℝ) ^ 3 * ((3 : ℝ) ^ 3 + 1)) +
          (6 : ℝ) ^ 2 * ε0) := by
    norm_num [ε0]
  refine ⟨L_loc, L_glob, hbound.trans ?_⟩
  simpa [hcard, show (6 : ℝ) / (2 * (3 : ℝ) ^ 3) = 6 / 54 by norm_num] using hpz

end ConcreteWitnesses

end Papers.arxiv_2511_14296
