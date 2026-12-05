module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hòa T. Bùi and Alberto De Marchi, "Cutting plane methods with gradient-based heuristics",
arXiv:2511.00520 (v1), https://arxiv.org/abs/2511.00520v1. Original paper copyright (c) 2025
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Optimization.VariationalAnalysis.AsplundEnvelope
public import PaperLib.Optimization.VariationalAnalysis.NormalConeCalculus
public import Papers.arxiv_2511_00520.Problem

/-!
# Projected Gradient Heuristic, Criticality, Stationarity, and Finite Exact Termination

Formalization of Section 2 and Appendix A of Hòa T. Bùi and Alberto De Marchi,
*Cutting plane methods with gradient-based heuristics*
(`main.tex`, `arXiv:2511.00520v1`):

- **Set-valued Euclidean metric projection**:
  `metricProjSet A z` (`\Pi_A(z) = \arg\min_{x \in A} \|x - z\|^2`), nonemptiness on compact and
  finite nonempty sets, bridge to `VariationalAnalysis.highOrderProxOp (charIndicator A) 2 1 z`,
  linear binary reformulation `\arg\min_{x \in A} \langle 1 - 2z, x \rangle` for
  `A \subseteq \{0, 1\}^n`, and equivalence with the quadratic proximal model.
- **Sufficient decrease conditions (`\eqref{eq:PGsuffdecrease}`, `\eqref{eq:PGqualityratio}`)**:
  `SatisfiesPGSuffDecrease`, `SatisfiesPGQualityRatio`, the projection variational bound, the
  implication `\eqref{eq:PGqualityratio} \implies \eqref{eq:PGsuffdecrease}`, and strict objective
  decrease whenever a projected-gradient step moves (`xPlus ≠ x`).
- **Criticality and limiting-normal-cone stationarity (`\eqref{eq:criticality}`,
  `\eqref{eq:stationarity}`, Appendix A)**:
  `IsPGMCritical`, `IsPGMStationary` (via `VariationalAnalysis.innerLimitingNormalCone`), the
  proximal-to-limiting normal inclusion `z \in \Pi_A(v) \implies v - z \in \mathcal{N}^{lim}_A(z)`,
  `IsPGMCritical.isPGMStationary`, equivalence under convexity, local minimizer stationarity,
  and the `coordAxesSet` witness showing the converse fails for nonconvex sets.
- **Algorithm 3 and Theorem 2.1**:
  discrete singleton collapse of `\Pi_A(x - \eta v)` for small `\eta > 0` on finite integer
  lattices, finite termination of backtracking inner loops (`IsPGMInnerFirstStop`), universal step
  bound `J < A.ncard` on finite PGM executions (`IsPGMFiniteSeq`), termination for arbitrary
  projection tie-breaking rules (`forall_selector_pgm_finite_exact_termination`), exact finite
  termination on nonempty compact `A \subseteq \mathbb{N}^n`
  (`exists_pgm_finite_exact_termination`) and `A \subseteq \mathbb{Z}^n`
  (`exists_pgm_finite_exact_termination_intLattice`), and a concrete `Fin 2` binary witness.

## Main declarations

- `Papers.arxiv_2511_00520.metricProjSet`, `Papers.arxiv_2511_00520.onesVec`,
  `Papers.arxiv_2511_00520.mem_metricProjSet_iff_isMinOn_sq`,
  `Papers.arxiv_2511_00520.metricProjSet_eq_highOrderProxOp_charIndicator`,
  `Papers.arxiv_2511_00520.mem_metricProjSet_iff_isMinOn_binary`,
  `Papers.arxiv_2511_00520.mem_metricProjSet_iff_isMinOn_quadModel`.
- `Papers.arxiv_2511_00520.SatisfiesPGSuffDecrease`,
  `Papers.arxiv_2511_00520.SatisfiesPGQualityRatio`,
  `Papers.arxiv_2511_00520.SatisfiesPGQualityRatio.satisfiesPGSuffDecrease`,
  `Papers.arxiv_2511_00520.lt_of_mem_metricProjSet_of_ne_of_suffDecrease`.
- `Papers.arxiv_2511_00520.IsPGMCritical`, `Papers.arxiv_2511_00520.IsPGMStationary`,
  `Papers.arxiv_2511_00520.sub_mem_innerLimitingNormalCone_of_mem_metricProjSet`,
  `Papers.arxiv_2511_00520.IsPGMCritical.isPGMStationary`,
  `Papers.arxiv_2511_00520.isPGMStationary_iff_isPGMCritical_of_convex`,
  `Papers.arxiv_2511_00520.IsLocalMinOn.isPGMStationary`,
  `Papers.arxiv_2511_00520.exists_isPGMStationary_not_isPGMCritical_coordAxesSet`.
- `Papers.arxiv_2511_00520.pgmTrialStep`, `Papers.arxiv_2511_00520.IsPGMInnerFirstStop`,
  `Papers.arxiv_2511_00520.IsPGMFiniteSeq`,
  `Papers.arxiv_2511_00520.metricProjSet_eq_singleton_of_finite_intLattice`,
  `Papers.arxiv_2511_00520.forall_selector_pgm_finite_exact_termination`,
  `Papers.arxiv_2511_00520.exists_pgm_finite_exact_termination_intLattice`,
  `Papers.arxiv_2511_00520.exists_pgm_finite_exact_termination`,
  `Papers.arxiv_2511_00520.exists_pgm_binary_improvement_witness`.

## Source correspondence

- `main.tex` (Section 2 `\label{eq:localProblem}`,
  Section 2.1 `\label{eq:PGiteration}`, Section 2.2 `\label{eq:criticality}`, Appendix A
  `\label{sec:local_optimality}`).

## Formalization Notes

- None in Section 2 or Appendix A.
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace Papers.arxiv_2511_00520

/-! ### Set-valued Euclidean projection and MILP/quadratic reformulations -/

section MetricProjectionNorm

variable {E : Type*} [NormedAddCommGroup E]

/-- Set-valued Euclidean metric projection `Π_A(z) := {x ∈ A | ∀ y ∈ A, ‖x - z‖ ≤ ‖y - z‖}`
(`arg min_{x ∈ A} ‖x - z‖²`). -/
def metricProjSet (A : Set E) (z : E) : Set E :=
  {x | x ∈ A ∧ ∀ y ∈ A, ‖x - z‖ ≤ ‖y - z‖}

lemma metricProjSet_def (A : Set E) (z : E) :
    metricProjSet A z = {x | x ∈ A ∧ ∀ y ∈ A, ‖x - z‖ ≤ ‖y - z‖} := rfl

@[simp, grind =]
lemma mem_metricProjSet_iff {A : Set E} {z x : E} :
    x ∈ metricProjSet A z ↔ x ∈ A ∧ ∀ y ∈ A, ‖x - z‖ ≤ ‖y - z‖ := Iff.rfl

/-- Squared-norm formulation `x ∈ Π_A(z) ↔ x ∈ A ∧ ∀ y ∈ A, ‖x - z‖² ≤ ‖y - z‖²`. -/
theorem mem_metricProjSet_iff_sq {A : Set E} {z x : E} :
    x ∈ metricProjSet A z ↔ x ∈ A ∧ ∀ y ∈ A, ‖x - z‖ ^ 2 ≤ ‖y - z‖ ^ 2 := by
  refine and_congr_right fun _ ↦ forall₂_congr fun y _ ↦ ?_
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).symm

/-- `IsMinOn` formulation `x ∈ Π_A(z) ↔ x ∈ A ∧ IsMinOn (fun w ↦ ‖w - z‖²) A x`. -/
theorem mem_metricProjSet_iff_isMinOn_sq {A : Set E} {z x : E} :
    x ∈ metricProjSet A z ↔ x ∈ A ∧ IsMinOn (fun w ↦ ‖w - z‖ ^ 2) A x := by
  rw [mem_metricProjSet_iff_sq, isMinOn_iff]

/-- Every point in a nonempty compact set `A` admits a Euclidean projection onto `A`. -/
theorem nonempty_metricProjSet_of_isCompact {A : Set E} (hAne : A.Nonempty) (hAcpt : IsCompact A)
    (z : E) : (metricProjSet A z).Nonempty := by
  have hcont : ContinuousOn (fun w : E ↦ ‖w - z‖) A :=
    (continuous_id.sub continuous_const).norm.continuousOn
  obtain ⟨x, hxA, hmin⟩ := hAcpt.exists_isMinOn hAne hcont
  exact ⟨x, hxA, fun y hy ↦ isMinOn_iff.mp hmin y hy⟩

/-- Every nonempty finite set `A` admits a Euclidean projection onto `A`. -/
theorem nonempty_metricProjSet_of_finite {A : Set E} (hAfin : A.Finite) (hAne : A.Nonempty)
    (z : E) : (metricProjSet A z).Nonempty :=
  nonempty_metricProjSet_of_isCompact hAne hAfin.isCompact z

/-- Proximal-indicator representation: for nonempty `A`, `metricProjSet A z` coincides with
`highOrderProxOp (charIndicator A) 2 1 z`. -/
theorem metricProjSet_eq_highOrderProxOp_charIndicator {A : Set E} (hAne : A.Nonempty) (z : E) :
    metricProjSet A z =
      VariationalAnalysis.highOrderProxOp (VariationalAnalysis.charIndicator A) 2 1 z := by
  rw [VariationalAnalysis.highOrderProxOp_charIndicator hAne one_pos z]
  ext x
  rw [mem_metricProjSet_iff, Set.mem_ofPred_eq]
  refine and_congr_right fun hxA ↦ ?_
  constructor
  · intro hmin
    refine le_antisymm ?_ (Metric.infDist_le_dist_of_mem hxA)
    exact (Metric.le_infDist hAne).mpr fun y hy ↦ by
      rw [dist_eq_norm, dist_eq_norm, norm_sub_rev z x, norm_sub_rev z y]
      exact hmin y hy
  · intro heq y hy
    have hle := Metric.infDist_le_dist_of_mem (x := z) hy
    rw [← heq, dist_eq_norm, dist_eq_norm, norm_sub_rev z x, norm_sub_rev z y] at hle
    exact hle

end MetricProjectionNorm

section MetricProjectionInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Projection variational inequality**: if `x ∈ A` and `xPlus ∈ metricProjSet A (x - γ • g)`,
then `‖xPlus - x‖² ≤ 2 * γ * ⟪g, x - xPlus⟫`. -/
theorem norm_sub_sq_le_two_mul_inner_of_mem_metricProjSet {A : Set E} {x xPlus g : E} {γ : ℝ}
    (hx : x ∈ A) (hxPlus : xPlus ∈ metricProjSet A (x - γ • g)) :
    ‖xPlus - x‖ ^ 2 ≤ 2 * γ * ⟪g, x - xPlus⟫_ℝ := by
  have hsq := (mem_metricProjSet_iff_sq.mp hxPlus).2 x hx
  have hexp : ‖xPlus - (x - γ • g)‖ ^ 2 =
      ‖xPlus - x‖ ^ 2 + 2 * γ * ⟪xPlus - x, g⟫_ℝ + ‖γ • g‖ ^ 2 := by
    rw [show xPlus - (x - γ • g) = (xPlus - x) + γ • g by abel, norm_add_sq_real,
      inner_smul_right]
    ring
  have hright : x - (x - γ • g) = γ • g := by abel
  rw [hexp, hright] at hsq
  have hneg : ⟪xPlus - x, g⟫_ℝ = -⟪g, x - xPlus⟫_ℝ := by
    rw [real_inner_comm, ← inner_neg_right, neg_sub]
  rw [hneg] at hsq
  linarith

/-- Scaled projection variational bound `‖xPlus - x‖² / (2 * γ) ≤ ⟪g, x - xPlus⟫`. -/
theorem norm_sub_sq_div_le_inner_of_mem_metricProjSet {A : Set E} {x xPlus g : E} {γ : ℝ}
    (hx : x ∈ A) (hγ : 0 < γ) (hxPlus : xPlus ∈ metricProjSet A (x - γ • g)) :
    ‖xPlus - x‖ ^ 2 / (2 * γ) ≤ ⟪g, x - xPlus⟫_ℝ := by
  rw [div_le_iff₀ (by positivity)]
  have h := norm_sub_sq_le_two_mul_inner_of_mem_metricProjSet hx hxPlus
  linarith

/-- Quadratic proximal model equivalence: for `γ > 0`, `y ∈ Π_A(x - γ • g)` iff `y ∈ A` and
`y` minimizes `w ↦ c₀ + ⟪g, w - x⟫ + (2γ)⁻¹ ‖w - x‖²` over `A`. -/
theorem mem_metricProjSet_iff_isMinOn_quadModel (c₀ : ℝ) {A : Set E} {x g : E} {γ : ℝ}
    (hγ : 0 < γ) (y : E) :
    y ∈ metricProjSet A (x - γ • g) ↔
      y ∈ A ∧ IsMinOn (fun w ↦ c₀ + ⟪g, w - x⟫_ℝ + (1 / (2 * γ)) * ‖w - x‖ ^ 2) A y := by
  rw [mem_metricProjSet_iff_sq]
  refine and_congr_right fun _ ↦ ?_
  rw [isMinOn_iff]
  have hrel (w : E) :
      c₀ + ⟪g, w - x⟫_ℝ + (1 / (2 * γ)) * ‖w - x‖ ^ 2 =
        (1 / (2 * γ)) * ‖w - (x - γ • g)‖ ^ 2 + (c₀ - (γ / 2) * ‖g‖ ^ 2) := by
    have hexp : ‖w - (x - γ • g)‖ ^ 2 =
        ‖w - x‖ ^ 2 + 2 * γ * ⟪g, w - x⟫_ℝ + γ ^ 2 * ‖g‖ ^ 2 := by
      rw [show w - (x - γ • g) = (w - x) + γ • g by abel, norm_add_sq_real,
        inner_smul_right, real_inner_comm (w - x) g, norm_smul, Real.norm_of_nonneg hγ.le,
        mul_pow]
      ring
    rw [hexp]
    field_simp [hγ.ne']
    ring
  refine forall₂_congr fun w _ ↦ ?_
  rw [hrel y, hrel w]
  have hc : 0 < 1 / (2 * γ) := by positivity
  constructor
  · intro h
    linarith [mul_le_mul_of_nonneg_left h hc.le]
  · intro h
    have hmul : (1 / (2 * γ)) * ‖y - (x - γ • g)‖ ^ 2 ≤ (1 / (2 * γ)) * ‖w - (x - γ • g)‖ ^ 2 := by
      linarith
    exact (mul_le_mul_iff_right₀ hc).mp hmul

end MetricProjectionInner

section BinaryProjection

/-- All-ones vector in `EuclideanSpace ℝ (Fin n)`. -/
def onesVec (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm fun _ ↦ 1

lemma onesVec_def (n : ℕ) :
    onesVec n = (WithLp.equiv 2 (Fin n → ℝ)).symm (fun _ ↦ 1) := rfl

@[simp, grind =]
lemma onesVec_apply (n : ℕ) (i : Fin n) : onesVec n i = 1 := rfl

/-- Binary projection linear reformulation: when `A ⊆ {0, 1}ⁿ`, Euclidean projection onto `A`
reduces to minimizing the linear function `y ↦ ⟪1 - 2z, y⟫` over `A`. -/
theorem mem_metricProjSet_iff_isMinOn_binary {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : A ⊆ binarySet n) (z x : EuclideanSpace ℝ (Fin n)) :
    x ∈ metricProjSet A z ↔
      x ∈ A ∧ IsMinOn (fun y ↦ ⟪onesVec n - (2 : ℝ) • z, y⟫_ℝ) A x := by
  rw [mem_metricProjSet_iff_sq, isMinOn_iff]
  refine and_congr_right fun hxA ↦ ?_
  have hsq_eq : ∀ y ∈ A, ‖y - z‖ ^ 2 = ⟪onesVec n - (2 : ℝ) • z, y⟫_ℝ + ‖z‖ ^ 2 := fun y hyA ↦ by
    have hbin : ∀ i : Fin n, y i ^ 2 = y i := fun i ↦ by
      rcases (mem_binarySet_iff.mp (hA hyA)) i with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, onesVec_apply,
      RCLike.inner_apply, conj_trivial]
    calc ∑ i : Fin n, (y i - z i) ^ 2
        = ∑ i : Fin n, (y i ^ 2 - 2 * z i * y i + z i ^ 2) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
      _ = ∑ i : Fin n, ((1 - 2 * z i) * y i + z i ^ 2) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hbin i]; ring
      _ = ∑ i : Fin n, y i * (1 - 2 * z i) + ∑ i : Fin n, z i ^ 2 := by
          rw [Finset.sum_add_distrib]
          refine congrArg (· + _) (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _)
  refine ⟨fun h y hyA ↦ ?_, fun h y hyA ↦ ?_⟩
  · have hxy := h y hyA
    rw [hsq_eq x hxA, hsq_eq y hyA] at hxy
    linarith
  · rw [hsq_eq x hxA, hsq_eq y hyA]
    linarith [h y hyA]

/-- Coordinate sum form of the binary projection linear reformulation. -/
theorem mem_metricProjSet_iff_isMinOn_binary_sum {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : A ⊆ binarySet n) (z x : EuclideanSpace ℝ (Fin n)) :
    x ∈ metricProjSet A z ↔
      x ∈ A ∧ IsMinOn (fun y ↦ ∑ i : Fin n, (1 - 2 * z i) * y i) A x := by
  rw [mem_metricProjSet_iff_isMinOn_binary hA z x]
  refine and_congr_right fun _ ↦ ?_
  have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪onesVec n - (2 : ℝ) • z, y⟫_ℝ) =
      fun y ↦ ∑ i : Fin n, (1 - 2 * z i) * y i := by
    ext y
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [RCLike.inner_apply, mul_comm]
  rw [heq]

end BinaryProjection

/-! ### Sufficient decrease conditions, criticality, and limiting-normal stationarity -/

section DecreaseSuff

variable {E : Type*} [NormedAddCommGroup E]

/-- Squared-step sufficient decrease condition: `f(x⁺) ≤ f(x) - α ‖x⁺ - x‖² / (2γ)`. -/
def SatisfiesPGSuffDecrease (f : E → ℝ) (α γ : ℝ) (x xPlus : E) : Prop :=
  f xPlus ≤ f x - α * (‖xPlus - x‖ ^ 2 / (2 * γ))

lemma satisfiesPGSuffDecrease_def (f : E → ℝ) (α γ : ℝ) (x xPlus : E) :
    SatisfiesPGSuffDecrease f α γ x xPlus =
      (f xPlus ≤ f x - α * (‖xPlus - x‖ ^ 2 / (2 * γ))) := rfl

@[simp, grind =]
lemma satisfiesPGSuffDecrease_iff {f : E → ℝ} {α γ : ℝ} {x xPlus : E} :
    SatisfiesPGSuffDecrease f α γ x xPlus ↔
      f xPlus ≤ f x - α * (‖xPlus - x‖ ^ 2 / (2 * γ)) := Iff.rfl

end DecreaseSuff

section ProximalNormal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Proximal normal inclusion: `z ∈ Π_A(v) → v - z ∈ N^{lim}_A(z)`. -/
theorem sub_mem_innerLimitingNormalCone_of_mem_metricProjSet {A : Set E} {v z : E}
    (hz : z ∈ metricProjSet A v) :
    v - z ∈ VariationalAnalysis.innerLimitingNormalCone A z :=
  VariationalAnalysis.sub_mem_innerLimitingNormalCone_of_isMinOn_norm hz.1 fun y hy ↦ by
    rw [norm_sub_rev v z, norm_sub_rev v y]
    exact hz.2 y hy

end ProximalNormal

section DecreaseAndOptimality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Gradient-inner-product quality-ratio decrease condition:
`f(x⁺) ≤ f(x) - α ⟪∇f(x), x - x⁺⟫`. -/
def SatisfiesPGQualityRatio (f : E → ℝ) (α : ℝ) (x xPlus : E) : Prop :=
  f xPlus ≤ f x - α * ⟪gradient f x, x - xPlus⟫_ℝ

lemma satisfiesPGQualityRatio_def (f : E → ℝ) (α : ℝ) (x xPlus : E) :
    SatisfiesPGQualityRatio f α x xPlus =
      (f xPlus ≤ f x - α * ⟪gradient f x, x - xPlus⟫_ℝ) := rfl

@[simp, grind =]
lemma satisfiesPGQualityRatio_iff {f : E → ℝ} {α : ℝ} {x xPlus : E} :
    SatisfiesPGQualityRatio f α x xPlus ↔
      f xPlus ≤ f x - α * ⟪gradient f x, x - xPlus⟫_ℝ := Iff.rfl

/-- `SatisfiesPGQualityRatio` implies `SatisfiesPGSuffDecrease` whenever
`xPlus ∈ Π_A(x - γ ∇f(x))`, `x ∈ A`, `0 ≤ α`, and `0 < γ`. -/
theorem SatisfiesPGQualityRatio.satisfiesPGSuffDecrease {f : E → ℝ} {A : Set E} {α γ : ℝ}
    {x xPlus : E} (hx : x ∈ A) (hα : 0 ≤ α) (hγ : 0 < γ)
    (hproj : xPlus ∈ metricProjSet A (x - γ • gradient f x))
    (hqual : SatisfiesPGQualityRatio f α x xPlus) :
    SatisfiesPGSuffDecrease f α γ x xPlus := by
  have hvar := norm_sub_sq_div_le_inner_of_mem_metricProjSet hx hγ hproj
  rw [satisfiesPGSuffDecrease_iff]
  rw [satisfiesPGQualityRatio_iff] at hqual
  nlinarith

/-- Any projected-gradient step `xPlus ≠ x` satisfying either `SatisfiesPGSuffDecrease` or
`SatisfiesPGQualityRatio` strictly decreases `f` (`f xPlus < f x`). -/
theorem lt_of_mem_metricProjSet_of_ne_of_suffDecrease {f : E → ℝ} {A : Set E} {α γ : ℝ}
    {x xPlus : E} (hx : x ∈ A) (hα : 0 < α) (hγ : 0 < γ)
    (hproj : xPlus ∈ metricProjSet A (x - γ • gradient f x)) (hne : xPlus ≠ x)
    (hdec : SatisfiesPGSuffDecrease f α γ x xPlus ∨ SatisfiesPGQualityRatio f α x xPlus) :
    f xPlus < f x := by
  have hsuff : SatisfiesPGSuffDecrease f α γ x xPlus :=
    hdec.elim id (fun hq ↦ hq.satisfiesPGSuffDecrease hx hα.le hγ hproj)
  have hnorm_pos : 0 < ‖xPlus - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hdrop : 0 < α * (‖xPlus - x‖ ^ 2 / (2 * γ)) := by positivity
  rw [satisfiesPGSuffDecrease_iff] at hsuff
  linarith

/-- Projected-gradient criticality: `xBar` is critical for minimizing `f` over `A` if there exists
`η > 0` such that `xBar ∈ Π_A(xBar - η ∇f(xBar))`. -/
def IsPGMCritical (A : Set E) (f : E → ℝ) (xBar : E) : Prop :=
  ∃ η > (0 : ℝ), xBar ∈ metricProjSet A (xBar - η • gradient f xBar)

lemma isPGMCritical_def (A : Set E) (f : E → ℝ) (xBar : E) :
    IsPGMCritical A f xBar =
      (∃ η > (0 : ℝ), xBar ∈ metricProjSet A (xBar - η • gradient f xBar)) := rfl

@[simp, grind =]
lemma isPGMCritical_iff {A : Set E} {f : E → ℝ} {xBar : E} :
    IsPGMCritical A f xBar ↔
      ∃ η > (0 : ℝ), xBar ∈ metricProjSet A (xBar - η • gradient f xBar) := Iff.rfl

/-- Feasibility is necessary for criticality. -/
theorem IsPGMCritical.mem {A : Set E} {f : E → ℝ} {xBar : E} (h : IsPGMCritical A f xBar) :
    xBar ∈ A :=
  let ⟨_, _, hx⟩ := h
  hx.1

/-- Limiting-normal-cone stationarity: `xBar ∈ A` and `-∇f(xBar) ∈ N^{lim}_A(xBar)`. -/
def IsPGMStationary (A : Set E) (f : E → ℝ) (xBar : E) : Prop :=
  xBar ∈ A ∧ -gradient f xBar ∈ VariationalAnalysis.innerLimitingNormalCone A xBar

lemma isPGMStationary_def (A : Set E) (f : E → ℝ) (xBar : E) :
    IsPGMStationary A f xBar =
      (xBar ∈ A ∧ -gradient f xBar ∈ VariationalAnalysis.innerLimitingNormalCone A xBar) := rfl

@[simp, grind =]
lemma isPGMStationary_iff {A : Set E} {f : E → ℝ} {xBar : E} :
    IsPGMStationary A f xBar ↔
      xBar ∈ A ∧ -gradient f xBar ∈ VariationalAnalysis.innerLimitingNormalCone A xBar := Iff.rfl

/-- Every critical point of `f` on `A` is stationary. -/
theorem IsPGMCritical.isPGMStationary {A : Set E} {f : E → ℝ} {xBar : E}
    (hcrit : IsPGMCritical A f xBar) :
    IsPGMStationary A f xBar := by
  rcases hcrit with ⟨η, hη, hxBar⟩
  refine ⟨hxBar.1, ?_⟩
  have hprox := sub_mem_innerLimitingNormalCone_of_mem_metricProjSet hxBar
  have hvec : (xBar - η • gradient f xBar) - xBar = -(η • gradient f xBar) := by abel
  rw [hvec] at hprox
  have hcone := VariationalAnalysis.smul_mem_innerLimitingNormalCone (inv_pos.mpr hη).le hprox
  rwa [smul_neg, inv_smul_smul₀ hη.ne'] at hcone

/-- When `A` is convex, stationarity and criticality coincide:
`IsPGMStationary A f xBar ↔ IsPGMCritical A f xBar`. -/
theorem isPGMStationary_iff_isPGMCritical_of_convex {A : Set E} (hA : Convex ℝ A)
    {f : E → ℝ} {xBar : E} :
    IsPGMStationary A f xBar ↔ IsPGMCritical A f xBar := by
  refine ⟨fun ⟨hxA, hstat⟩ ↦ ?_, fun hcrit ↦ hcrit.isPGMStationary⟩
  rw [VariationalAnalysis.mem_innerLimitingNormalCone_iff,
    VariationalAnalysis.limitingNormalCone_eq_frechetNormalCone_of_convex hA hxA,
    VariationalAnalysis.mem_frechetNormalCone_iff_of_convex hA hxA] at hstat
  refine ⟨1, zero_lt_one, mem_metricProjSet_iff_sq.mpr ⟨hxA, fun y hyA ↦ ?_⟩⟩
  have hnonneg : 0 ≤ ⟪gradient f xBar, y - xBar⟫_ℝ := by
    have hle := hstat y hyA
    simpa [InnerProductSpace.toDual_apply_apply, inner_neg_left] using hle
  have hexp : ‖y - (xBar - (1 : ℝ) • gradient f xBar)‖ ^ 2 =
      ‖y - xBar‖ ^ 2 + 2 * ⟪gradient f xBar, y - xBar⟫_ℝ + ‖gradient f xBar‖ ^ 2 := by
    rw [show y - (xBar - (1 : ℝ) • gradient f xBar) = (y - xBar) + gradient f xBar by
      simp [sub_eq_add_neg]; abel, norm_add_sq_real, real_inner_comm (y - xBar)]
  have hleft : ‖xBar - (xBar - (1 : ℝ) • gradient f xBar)‖ ^ 2 = ‖gradient f xBar‖ ^ 2 := by
    simp
  rw [hexp, hleft]
  nlinarith [sq_nonneg ‖y - xBar‖]

/-- **Constrained local minimizer implies stationarity**: if `xBar ∈ A` is a local minimizer of
`f` on `A` and `f` is differentiable at `xBar`, then `IsPGMStationary A f xBar`. -/
theorem IsLocalMinOn.isPGMStationary {A : Set E} {f : E → ℝ} {xBar : E} (hx : xBar ∈ A)
    (hmin : IsLocalMinOn f A xBar) (hdiff : DifferentiableAt ℝ f xBar) :
    IsPGMStationary A f xBar := by
  refine ⟨hx, VariationalAnalysis.mem_innerLimitingNormalCone_iff.mpr ?_⟩
  refine VariationalAnalysis.frechetNormalCone_subset_limitingNormalCone A xBar ?_
  have hf := VariationalAnalysis.neg_mem_frechetNormalCone_of_isLocalMinOn_hasFDerivAt hx hmin
    (hasGradientAt_iff_hasFDerivAt.mp hdiff.hasGradientAt)
  simpa [InnerProductSpace.toDual_apply_apply] using hf

/-- Nonconvex converse counterexample: on `VariationalAnalysis.coordAxesSet` inside
`EuclideanSpace ℝ (Fin 2)` with smooth objective `f(x) = -x₀`, the origin `0` is stationary
(`-∇f(0) ∈ N^{lim}_A(0)`), yet not critical (`0 ∉ Π_A(0 - η ∇f(0))` for all `η > 0`). -/
theorem exists_isPGMStationary_not_isPGMCritical_coordAxesSet :
    ∃ (A : Set (EuclideanSpace ℝ (Fin 2))) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (xBar : EuclideanSpace ℝ (Fin 2)),
      IsClosed A ∧ ContDiff ℝ 1 f ∧ IsPGMStationary A f xBar ∧ ¬ IsPGMCritical A f xBar := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -⟪e₀, x⟫_ℝ
  have hf_cont : ContDiff ℝ 1 f :=
    ((innerSL ℝ e₀).contDiff.neg)
  have hf_grad (x : EuclideanSpace ℝ (Fin 2)) : gradient f x = -e₀ := by
    have hgrad : HasGradientAt f (-e₀) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      exact ((innerSL ℝ e₀).hasFDerivAt.neg).congr_fderiv (by ext v; simp)
    exact hgrad.gradient
  have hstat : IsPGMStationary VariationalAnalysis.coordAxesSet f 0 := by
    refine ⟨VariationalAnalysis.zero_mem_coordAxesSet, ?_⟩
    rw [VariationalAnalysis.mem_innerLimitingNormalCone_iff,
      VariationalAnalysis.mem_limitingNormalCone_coordAxesSet_zero_iff]
    refine Or.inr ?_
    rw [hf_grad 0, neg_neg, innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
    simp [e₀]
  have hnot_crit : ¬ IsPGMCritical VariationalAnalysis.coordAxesSet f 0 := by
    rintro ⟨η, hη, hmem⟩
    rw [hf_grad 0, zero_sub, smul_neg, neg_neg] at hmem
    have hη_mem : η • e₀ ∈ VariationalAnalysis.coordAxesSet := by
      rw [VariationalAnalysis.mem_coordAxesSet_iff]
      exact Or.inr (by simp [e₀])
    have hle := hmem.2 (η • e₀) hη_mem
    rw [zero_sub, sub_self, norm_zero, norm_neg, norm_smul, Real.norm_of_nonneg hη.le] at hle
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
    rw [he₀_norm, mul_one] at hle
    linarith
  exact ⟨VariationalAnalysis.coordAxesSet, f, 0,
    VariationalAnalysis.isClosed_coordAxesSet, hf_cont, hstat, hnot_crit⟩

end DecreaseAndOptimality

/-! ### Discrete isolation, Algorithm 3 (`alg:PGM`), and finite exact termination -/

section DiscretePGM

/-- **Discrete projection isolation**: for a finite integer-lattice subset `A ⊆ ℤⁿ` and any
`x ∈ A`, `v : EuclideanSpace ℝ (Fin n)`, there is a positive threshold `η₀ > 0` below which
`Π_A(x - η • v) = {x}`. -/
theorem metricProjSet_eq_singleton_of_finite_intLattice {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : A ⊆ intLattice n) (hAfin : A.Finite)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ A) (v : EuclideanSpace ℝ (Fin n)) :
    ∃ η₀ > (0 : ℝ), ∀ η ∈ Set.Ioo (0 : ℝ) η₀, metricProjSet A (x - η • v) = {x} := by
  classical
  let A_fin : Finset (EuclideanSpace ℝ (Fin n)) := hAfin.toFinset
  let M : ℝ := 1 + ‖v‖ * A_fin.sum fun u ↦ ‖u - x‖
  have hM_pos : 0 < M := by positivity
  refine ⟨1 / (2 * M), by positivity, fun η ⟨hη_pos, hη_lt⟩ ↦ ?_⟩
  have hstrict : ∀ w ∈ A, w ≠ x →
      ‖x - (x - η • v)‖ ^ 2 < ‖w - (x - η • v)‖ ^ 2 := fun w hwA hwx ↦ by
    have hnorm_ge : 1 ≤ ‖w - x‖ :=
      norm_ge_one_of_mem_intLattice_ne (hA hwA) (hA hx) hwx
    have hsq_ge : 1 ≤ ‖w - x‖ ^ 2 := by nlinarith
    have hw_mem : w ∈ A_fin := (hAfin.mem_toFinset).mpr hwA
    have hw_le_sum : ‖w - x‖ ≤ A_fin.sum fun u ↦ ‖u - x‖ :=
      Finset.single_le_sum (fun u _ ↦ norm_nonneg (u - x)) hw_mem
    have hinner_bound : |⟪v, w - x⟫_ℝ| ≤ ‖v‖ * A_fin.sum fun u ↦ ‖u - x‖ :=
      (abs_real_inner_le_norm v (w - x)).trans
        (mul_le_mul_of_nonneg_left hw_le_sum (norm_nonneg v))
    have h2η_lt : 2 * η * (‖v‖ * A_fin.sum fun u ↦ ‖u - x‖) < 1 := by
      have hlt1 : 2 * η * M < 1 := by
        have hmul := mul_lt_mul_of_pos_right hη_lt (by positivity : 0 < 2 * M)
        rw [one_div_mul_cancel (by positivity : 2 * M ≠ 0)] at hmul
        linarith
      have hle1 : ‖v‖ * A_fin.sum (fun u ↦ ‖u - x‖) ≤ M := by
        dsimp [M]; linarith
      have hle2 := mul_le_mul_of_nonneg_left hle1 (by positivity : 0 ≤ 2 * η)
      linarith
    have hcross : -(2 * η * ⟪v, w - x⟫_ℝ) < 1 := by
      have hab : -(2 * η * ⟪v, w - x⟫_ℝ) ≤ 2 * η * |⟪v, w - x⟫_ℝ| := by
        nlinarith [neg_le_abs ⟪v, w - x⟫_ℝ, hη_pos]
      have hmul := mul_le_mul_of_nonneg_left hinner_bound (by positivity : 0 ≤ 2 * η)
      linarith
    have hexp : ‖w - (x - η • v)‖ ^ 2 =
        ‖w - x‖ ^ 2 + 2 * η * ⟪v, w - x⟫_ℝ + ‖η • v‖ ^ 2 := by
      rw [show w - (x - η • v) = (w - x) + η • v by abel, norm_add_sq_real,
        inner_smul_right, real_inner_comm (w - x) v]
      ring
    have hleft : ‖x - (x - η • v)‖ ^ 2 = ‖η • v‖ ^ 2 := by
      rw [show x - (x - η • v) = η • v by abel]
    rw [hexp, hleft]
    linarith
  ext y
  rw [Set.mem_singleton_iff]
  refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
  · by_contra hyx
    have hlt := hstrict y hy.1 hyx
    have hle := (mem_metricProjSet_iff_sq.mp hy).2 x hx
    linarith
  · rw [hy, mem_metricProjSet_iff_sq]
    refine ⟨hx, fun w hwA ↦ ?_⟩
    by_cases hwx : w = x
    · rw [hwx]
    · exact (hstrict w hwA hwx).le

/-- Backtracking trial stepsize `β^k * γ` at inner iteration `k` of the projected gradient
method. -/
def pgmTrialStep (γ β : ℝ) (k : ℕ) : ℝ :=
  β ^ k * γ

lemma pgmTrialStep_def (γ β : ℝ) (k : ℕ) : pgmTrialStep γ β k = β ^ k * γ := rfl

@[simp, grind =]
lemma pgmTrialStep_zero (γ β : ℝ) : pgmTrialStep γ β 0 = γ := by
  simp [pgmTrialStep_def]

@[simp, grind =]
lemma pgmTrialStep_succ (γ β : ℝ) (k : ℕ) :
    pgmTrialStep γ β (k + 1) = β * pgmTrialStep γ β k := by
  rw [pgmTrialStep_def, pow_succ', mul_assoc]
  rfl

/-- Positivity of `pgmTrialStep γ β k` when `0 < γ` and `0 < β`. -/
theorem pgmTrialStep_pos {γ β : ℝ} (hγ : 0 < γ) (hβ : 0 < β) (k : ℕ) :
    0 < pgmTrialStep γ β k := by
  rw [pgmTrialStep_def]
  positivity

/-- As `k → ∞` with `0 ≤ β < 1`, the backtracking trial stepsize `pgmTrialStep γ β k` tends to `0`.
-/
theorem tendsto_pgmTrialStep_zero (γ : ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    Filter.Tendsto (pgmTrialStep γ β) Filter.atTop (nhds 0) := by
  have hpow : Filter.Tendsto (fun k : ℕ ↦ β ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hβ₀ hβ₁
  have heq : pgmTrialStep γ β = fun k ↦ β ^ k * γ := rfl
  rw [heq]
  simpa using hpow.mul_const γ

/-- Inner backtracking stopping predicate at index `k` in the projected gradient method: all
earlier trials `i < k` admitted a projected iterate `y ≠ xPrev` failing both
`SatisfiesPGSuffDecrease` and `SatisfiesPGQualityRatio`, while trial `k` reaches `xNext`
satisfying `xNext = xPrev`, `SatisfiesPGSuffDecrease`, or `SatisfiesPGQualityRatio`. -/
def IsPGMInnerFirstStop {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (A : Set E) (f : E → ℝ) (α β γPrev : ℝ) (xPrev xNext : E) (k : ℕ) :
    Prop :=
  xNext ∈ metricProjSet A (xPrev - pgmTrialStep γPrev β k • gradient f xPrev) ∧
    (xNext = xPrev ∨
      SatisfiesPGSuffDecrease f α (pgmTrialStep γPrev β k) xPrev xNext ∨
      SatisfiesPGQualityRatio f α xPrev xNext) ∧
    ∀ i < k, ∃ y ∈ metricProjSet A (xPrev - pgmTrialStep γPrev β i • gradient f xPrev),
      y ≠ xPrev ∧
      ¬ SatisfiesPGSuffDecrease f α (pgmTrialStep γPrev β i) xPrev y ∧
      ¬ SatisfiesPGQualityRatio f α xPrev y

lemma isPGMInnerFirstStop_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (A : Set E) (f : E → ℝ) (α β γPrev : ℝ) (xPrev xNext : E) (k : ℕ) :
    IsPGMInnerFirstStop A f α β γPrev xPrev xNext k =
      (xNext ∈ metricProjSet A (xPrev - pgmTrialStep γPrev β k • gradient f xPrev) ∧
        (xNext = xPrev ∨
          SatisfiesPGSuffDecrease f α (pgmTrialStep γPrev β k) xPrev xNext ∨
          SatisfiesPGQualityRatio f α xPrev xNext) ∧
        ∀ i < k, ∃ y ∈ metricProjSet A (xPrev - pgmTrialStep γPrev β i • gradient f xPrev),
          y ≠ xPrev ∧
          ¬ SatisfiesPGSuffDecrease f α (pgmTrialStep γPrev β i) xPrev y ∧
          ¬ SatisfiesPGQualityRatio f α xPrev y) := rfl

@[simp, grind =]
lemma isPGMInnerFirstStop_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {A : Set E} {f : E → ℝ} {α β γPrev : ℝ} {xPrev xNext : E} {k : ℕ} :
    IsPGMInnerFirstStop A f α β γPrev xPrev xNext k ↔
      xNext ∈ metricProjSet A (xPrev - pgmTrialStep γPrev β k • gradient f xPrev) ∧
        (xNext = xPrev ∨
          SatisfiesPGSuffDecrease f α (pgmTrialStep γPrev β k) xPrev xNext ∨
          SatisfiesPGQualityRatio f α xPrev xNext) ∧
        ∀ i < k, ∃ y ∈ metricProjSet A (xPrev - pgmTrialStep γPrev β i • gradient f xPrev),
          y ≠ xPrev ∧
          ¬ SatisfiesPGSuffDecrease f α (pgmTrialStep γPrev β i) xPrev y ∧
          ¬ SatisfiesPGQualityRatio f α xPrev y := Iff.rfl

section InnerStopProps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Any iterate produced by an inner-loop stopping step remains feasible in `A`. -/
theorem IsPGMInnerFirstStop.mem_next {A : Set E} {f : E → ℝ} {α β γPrev : ℝ}
    {xPrev xNext : E} {k : ℕ} (h : IsPGMInnerFirstStop A f α β γPrev xPrev xNext k) :
    xNext ∈ A :=
  h.1.1

/-- If an inner-loop stopping step moves (`xNext ≠ xPrev`), it strictly decreases `f`. -/
theorem IsPGMInnerFirstStop.lt_of_ne {A : Set E} {f : E → ℝ} {α β γPrev : ℝ}
    {xPrev xNext : E} {k : ℕ} (hx : xPrev ∈ A) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γPrev)
    (h : IsPGMInnerFirstStop A f α β γPrev xPrev xNext k) (hne : xNext ≠ xPrev) :
    f xNext < f xPrev := by
  have hdec : SatisfiesPGSuffDecrease f α (pgmTrialStep γPrev β k) xPrev xNext ∨
      SatisfiesPGQualityRatio f α xPrev xNext :=
    h.2.1.elim (fun heq ↦ absurd heq hne) id
  exact lt_of_mem_metricProjSet_of_ne_of_suffDecrease hx hα (pgmTrialStep_pos hγ hβ k)
    h.1 hne hdec

/-- If an inner-loop stopping step repeats `xPrev`, then `xPrev` is PGM-critical. -/
theorem IsPGMInnerFirstStop.isPGMCritical_of_eq {A : Set E} {f : E → ℝ} {α β γPrev : ℝ}
    {xPrev : E} {k : ℕ} (hβ : 0 < β) (hγ : 0 < γPrev)
    (h : IsPGMInnerFirstStop A f α β γPrev xPrev xPrev k) :
    IsPGMCritical A f xPrev :=
  ⟨pgmTrialStep γPrev β k, pgmTrialStep_pos hγ hβ k, h.1⟩

end InnerStopProps

/-- **Backtracking termination for any projection tie-breaking selector**: for finite `A ⊆ ℤⁿ`,
`xPrev ∈ A`, `β ∈ (0, 1)`, `γPrev > 0`, and any projection selector `proj` choosing inside
`metricProjSet A z`, the inner backtracking loop terminates at a first step `k : ℕ`. -/
theorem exists_isPGMInnerFirstStop_of_selector {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : A ⊆ intLattice n) (hAfin : A.Finite)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (α β γPrev : ℝ) (hβ : β ∈ Set.Ioo 0 1)
    (hγ : 0 < γPrev) {xPrev : EuclideanSpace ℝ (Fin n)} (hx : xPrev ∈ A)
    (proj : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hproj : ∀ z : EuclideanSpace ℝ (Fin n), proj z ∈ metricProjSet A z) :
    ∃ k : ℕ,
      let xNext := proj (xPrev - pgmTrialStep γPrev β k • gradient f xPrev)
      IsPGMInnerFirstStop A f α β γPrev xPrev xNext k ∧
        ∀ i < k,
          proj (xPrev - pgmTrialStep γPrev β i • gradient f xPrev) ≠ xPrev ∧
          ¬ SatisfiesPGSuffDecrease f α (pgmTrialStep γPrev β i) xPrev
            (proj (xPrev - pgmTrialStep γPrev β i • gradient f xPrev)) ∧
          ¬ SatisfiesPGQualityRatio f α xPrev
            (proj (xPrev - pgmTrialStep γPrev β i • gradient f xPrev)) := by
  classical
  let y : ℕ → EuclideanSpace ℝ (Fin n) :=
    fun i ↦ proj (xPrev - pgmTrialStep γPrev β i • gradient f xPrev)
  let P : ℕ → Prop := fun i ↦
    y i = xPrev ∨ SatisfiesPGSuffDecrease f α (pgmTrialStep γPrev β i) xPrev (y i) ∨
      SatisfiesPGQualityRatio f α xPrev (y i)
  have hex : ∃ k : ℕ, P k := by
    obtain ⟨η₀, hη₀, hsing⟩ :=
      metricProjSet_eq_singleton_of_finite_intLattice hA hAfin hx (gradient f xPrev)
    have htend := tendsto_pgmTrialStep_zero γPrev hβ.1.le hβ.2
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp htend) η₀ hη₀
    have hK_lt : pgmTrialStep γPrev β K < η₀ := by
      have hdist := hK K le_rfl
      rw [Real.dist_eq, sub_zero,
        abs_of_pos (pgmTrialStep_pos hγ hβ.1 K)] at hdist
      exact hdist
    have hset : metricProjSet A (xPrev - pgmTrialStep γPrev β K • gradient f xPrev) = {xPrev} :=
      hsing (pgmTrialStep γPrev β K) ⟨pgmTrialStep_pos hγ hβ.1 K, hK_lt⟩
    have hyK_mem : y K ∈ ({xPrev} : Set (EuclideanSpace ℝ (Fin n))) := by
      rw [← hset]
      exact hproj _
    exact ⟨K, Or.inl (Set.mem_singleton_iff.mp hyK_mem)⟩
  let k : ℕ := Nat.find hex
  refine ⟨k, ⟨hproj _, Nat.find_spec hex, fun i hi ↦ ?_⟩, fun i hi ↦ ?_⟩
  · have hnot := Nat.find_min hex hi
    simp only [P, not_or] at hnot
    exact ⟨y i, hproj _, hnot.1, hnot.2.1, hnot.2.2⟩
  · have hnot := Nat.find_min hex hi
    simp only [P, not_or] at hnot
    exact hnot

/-- Existence of a first inner backtracking stopping step for `IsPGMInnerFirstStop`. -/
theorem exists_isPGMInnerFirstStop {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : A ⊆ intLattice n) (hAfin : A.Finite)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (α β γPrev : ℝ) (hβ : β ∈ Set.Ioo 0 1)
    (hγ : 0 < γPrev) {xPrev : EuclideanSpace ℝ (Fin n)} (hx : xPrev ∈ A) :
    ∃ (k : ℕ) (xNext : EuclideanSpace ℝ (Fin n)),
      IsPGMInnerFirstStop A f α β γPrev xPrev xNext k := by
  classical
  let proj : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun z ↦ (nonempty_metricProjSet_of_finite hAfin ⟨xPrev, hx⟩ z).some
  have hproj : ∀ z, proj z ∈ metricProjSet A z :=
    fun z ↦ (nonempty_metricProjSet_of_finite hAfin ⟨xPrev, hx⟩ z).some_mem
  obtain ⟨k, hstop, _⟩ :=
    exists_isPGMInnerFirstStop_of_selector hA hAfin f α β γPrev hβ hγ hx proj hproj
  exact ⟨k, proj (xPrev - pgmTrialStep γPrev β k • gradient f xPrev), hstop⟩

/-- Finite projected-gradient execution trace of length `J` from `x₀` with initial stepsize
`γ₀`: steps `0 ≤ j < J` advance strictly (`x (j + 1) ≠ x j`) via first inner stops, and step
`J` triggers the termination condition `x^{J+1} = x^J`. -/
def IsPGMFiniteSeq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (A : Set E) (f : E → ℝ) (α β γ₀ : ℝ) (x₀ : E)
    (x : ℕ → E) (γ : ℕ → ℝ) (J : ℕ) : Prop :=
  x 0 = x₀ ∧ γ 0 = γ₀ ∧
    (∀ j < J, ∃ k : ℕ,
      IsPGMInnerFirstStop A f α β (γ j) (x j) (x (j + 1)) k ∧
      γ (j + 1) = pgmTrialStep (γ j) β k ∧
      x (j + 1) ≠ x j) ∧
    ∃ k : ℕ, IsPGMInnerFirstStop A f α β (γ J) (x J) (x J) k

lemma isPGMFiniteSeq_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (A : Set E) (f : E → ℝ) (α β γ₀ : ℝ) (x₀ : E)
    (x : ℕ → E) (γ : ℕ → ℝ) (J : ℕ) :
    IsPGMFiniteSeq A f α β γ₀ x₀ x γ J =
      (x 0 = x₀ ∧ γ 0 = γ₀ ∧
        (∀ j < J, ∃ k : ℕ,
          IsPGMInnerFirstStop A f α β (γ j) (x j) (x (j + 1)) k ∧
          γ (j + 1) = pgmTrialStep (γ j) β k ∧
          x (j + 1) ≠ x j) ∧
        ∃ k : ℕ, IsPGMInnerFirstStop A f α β (γ J) (x J) (x J) k) := rfl

@[simp, grind =]
lemma isPGMFiniteSeq_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {A : Set E} {f : E → ℝ} {α β γ₀ : ℝ} {x₀ : E}
    {x : ℕ → E} {γ : ℕ → ℝ} {J : ℕ} :
    IsPGMFiniteSeq A f α β γ₀ x₀ x γ J ↔
      x 0 = x₀ ∧ γ 0 = γ₀ ∧
        (∀ j < J, ∃ k : ℕ,
          IsPGMInnerFirstStop A f α β (γ j) (x j) (x (j + 1)) k ∧
          γ (j + 1) = pgmTrialStep (γ j) β k ∧
          x (j + 1) ≠ x j) ∧
        ∃ k : ℕ, IsPGMInnerFirstStop A f α β (γ J) (x J) (x J) k := Iff.rfl

section FiniteSeqProps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Every iterate `x j` (`j ≤ J`) in a finite `IsPGMFiniteSeq` trace stays inside `A`. -/
theorem IsPGMFiniteSeq.mem_of_le {A : Set E} {f : E → ℝ} {α β γ₀ : ℝ} {x₀ : E}
    {x : ℕ → E} {γ : ℕ → ℝ} {J : ℕ} (hx₀ : x₀ ∈ A)
    (hseq : IsPGMFiniteSeq A f α β γ₀ x₀ x γ J) :
    ∀ j ≤ J, x j ∈ A := by
  intro j hj
  induction j with
  | zero => rwa [hseq.1]
  | succ j _ =>
    rcases hseq.2.2.1 j (Nat.lt_of_succ_le hj) with ⟨_, hstop, _, _⟩
    exact hstop.mem_next

/-- Every accepted stepsize `γ j` (`j ≤ J`) in a finite `IsPGMFiniteSeq` trace is strictly
positive. -/
theorem IsPGMFiniteSeq.pos_step_of_le {A : Set E} {f : E → ℝ} {α β γ₀ : ℝ} {x₀ : E}
    {x : ℕ → E} {γ : ℕ → ℝ} {J : ℕ} (hβ : 0 < β) (hγ₀ : 0 < γ₀)
    (hseq : IsPGMFiniteSeq A f α β γ₀ x₀ x γ J) :
    ∀ j ≤ J, 0 < γ j := by
  intro j hj
  induction j with
  | zero => rwa [hseq.2.1]
  | succ j ih =>
    have hj_lt : j < J := Nat.lt_of_succ_le hj
    rcases hseq.2.2.1 j hj_lt with ⟨_, _, hstep, _⟩
    rw [hstep]
    exact pgmTrialStep_pos (ih hj_lt.le) hβ _

/-- Every non-terminal outer iteration `j < J` in `IsPGMFiniteSeq` strictly decreases `f`. -/
theorem IsPGMFiniteSeq.strict_decrease_of_lt {A : Set E} {f : E → ℝ} {α β γ₀ : ℝ} {x₀ : E}
    {x : ℕ → E} {γ : ℕ → ℝ} {J : ℕ} (hx₀ : x₀ ∈ A) (hα : 0 < α) (hβ : 0 < β) (hγ₀ : 0 < γ₀)
    (hseq : IsPGMFiniteSeq A f α β γ₀ x₀ x γ J) {j : ℕ} (hj : j < J) :
    f (x (j + 1)) < f (x j) := by
  rcases hseq.2.2.1 j hj with ⟨_, hstop, _, hne⟩
  exact hstop.lt_of_ne (hseq.mem_of_le hx₀ j hj.le) hα hβ
    (hseq.pos_step_of_le hβ hγ₀ j hj.le) hne

/-- Objective values along a finite `IsPGMFiniteSeq` trace are antitone (`j₁ ≤ j₂ ≤ J`). -/
theorem IsPGMFiniteSeq.antitone_of_le {A : Set E} {f : E → ℝ} {α β γ₀ : ℝ} {x₀ : E}
    {x : ℕ → E} {γ : ℕ → ℝ} {J : ℕ} (hx₀ : x₀ ∈ A) (hα : 0 < α) (hβ : 0 < β) (hγ₀ : 0 < γ₀)
    (hseq : IsPGMFiniteSeq A f α β γ₀ x₀ x γ J) {j₁ j₂ : ℕ} (h12 : j₁ ≤ j₂) (h2J : j₂ ≤ J) :
    f (x j₂) ≤ f (x j₁) := by
  induction j₂ with
  | zero =>
    have hj₁ : j₁ = 0 := Nat.eq_zero_of_le_zero h12
    rw [hj₁]
  | succ m ih =>
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · exact le_rfl
    · have hmJ : m < J := Nat.lt_of_succ_le h2J
      exact (hseq.strict_decrease_of_lt hx₀ hα hβ hγ₀ hmJ).le.trans
        (ih (Nat.lt_succ_iff.mp hlt) hmJ.le)

/-- Strict objective decrease for `j₁ < j₂ ≤ J` along any finite `IsPGMFiniteSeq` trace. -/
theorem IsPGMFiniteSeq.strict_decrease_lt_le {A : Set E} {f : E → ℝ} {α β γ₀ : ℝ} {x₀ : E}
    {x : ℕ → E} {γ : ℕ → ℝ} {J : ℕ} (hx₀ : x₀ ∈ A) (hα : 0 < α) (hβ : 0 < β) (hγ₀ : 0 < γ₀)
    (hseq : IsPGMFiniteSeq A f α β γ₀ x₀ x γ J) {j₁ j₂ : ℕ} (h12 : j₁ < j₂) (h2J : j₂ ≤ J) :
    f (x j₂) < f (x j₁) :=
  (hseq.antitone_of_le hx₀ hα hβ hγ₀ (Nat.succ_le_of_lt h12) h2J).trans_lt
    (hseq.strict_decrease_of_lt hx₀ hα hβ hγ₀ (Nat.lt_of_lt_of_le h12 h2J))

/-- The terminal iterate satisfies `f (x J) ≤ f x₀`. -/
theorem IsPGMFiniteSeq.le_init {A : Set E} {f : E → ℝ} {α β γ₀ : ℝ} {x₀ : E}
    {x : ℕ → E} {γ : ℕ → ℝ} {J : ℕ} (hx₀ : x₀ ∈ A) (hα : 0 < α) (hβ : 0 < β) (hγ₀ : 0 < γ₀)
    (hseq : IsPGMFiniteSeq A f α β γ₀ x₀ x γ J) :
    f (x J) ≤ f x₀ := by
  rw [← hseq.1]
  exact hseq.antitone_of_le hx₀ hα hβ hγ₀ (Nat.zero_le J) le_rfl

/-- The terminal iterate of any finite `IsPGMFiniteSeq` trace is PGM-critical for `A`. -/
theorem IsPGMFiniteSeq.isPGMCritical {A : Set E} {f : E → ℝ} {α β γ₀ : ℝ} {x₀ : E}
    {x : ℕ → E} {γ : ℕ → ℝ} {J : ℕ} (hβ : 0 < β) (hγ₀ : 0 < γ₀)
    (hseq : IsPGMFiniteSeq A f α β γ₀ x₀ x γ J) :
    IsPGMCritical A f (x J) := by
  rcases hseq.2.2.2 with ⟨_, hstop⟩
  exact hstop.isPGMCritical_of_eq hβ (hseq.pos_step_of_le hβ hγ₀ J le_rfl)

/-- Universal finite termination bound: every finite `IsPGMFiniteSeq` trace on a finite set `A`
has `J < A.ncard`. -/
theorem IsPGMFiniteSeq.lt_ncard {A : Set E} (hAfin : A.Finite) {f : E → ℝ} {α β γ₀ : ℝ} {x₀ : E}
    {x : ℕ → E} {γ : ℕ → ℝ} {J : ℕ} (hx₀ : x₀ ∈ A) (hα : 0 < α) (hβ : 0 < β) (hγ₀ : 0 < γ₀)
    (hseq : IsPGMFiniteSeq A f α β γ₀ x₀ x γ J) :
    J < A.ncard := by
  classical
  let mapIdx : Fin (J + 1) → hAfin.toFinset := fun i ↦
    ⟨x i.1, (hAfin.mem_toFinset).mpr (hseq.mem_of_le hx₀ i.1 (Nat.lt_succ_iff.mp i.2))⟩
  have hinj : Function.Injective mapIdx := fun i₁ i₂ heq ↦ by
    have hval : x i₁.1 = x i₂.1 := congrArg Subtype.val heq
    rcases lt_trichotomy i₁.1 i₂.1 with hlt | heqNat | hgt
    · have hflt := hseq.strict_decrease_lt_le hx₀ hα hβ hγ₀ hlt (Nat.lt_succ_iff.mp i₂.2)
      rw [hval] at hflt
      exact absurd hflt (lt_irrefl _)
    · exact Fin.ext heqNat
    · have hflt := hseq.strict_decrease_lt_le hx₀ hα hβ hγ₀ hgt (Nat.lt_succ_iff.mp i₁.2)
      rw [hval] at hflt
      exact absurd hflt (lt_irrefl _)
  have hcard : J + 1 ≤ hAfin.toFinset.card := by
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective mapIdx hinj
  rwa [← Set.ncard_eq_toFinset_card A hAfin] at hcard

end FiniteSeqProps

private noncomputable def pgmSelectorMachineStep {n : ℕ}
    (A : Set (EuclideanSpace ℝ (Fin n))) (hA : A ⊆ intLattice n) (hAfin : A.Finite)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (α β : ℝ) (hβ : β ∈ Set.Ioo 0 1)
    (proj : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hproj : ∀ z, proj z ∈ metricProjSet A z)
    (st : EuclideanSpace ℝ (Fin n) × ℝ × Bool × ℕ) :
    EuclideanSpace ℝ (Fin n) × ℝ × Bool × ℕ := by
  classical
  exact if hok : st.1 ∈ A ∧ 0 < st.2.1 ∧ ¬ st.2.2.1 then
    let k := (exists_isPGMInnerFirstStop_of_selector hA hAfin f α β st.2.1 hβ hok.2.1 hok.1
      proj hproj).choose
    let xNext := proj (st.1 - pgmTrialStep st.2.1 β k • gradient f st.1)
    if xNext = st.1 then (st.1, st.2.1, true, k)
    else (xNext, pgmTrialStep st.2.1 β k, false, k)
  else
    st

/-- **Universal finite exact termination across all projection tie-breaking rules**: for any
nonempty compact `A ⊆ ℤⁿ`, any `f : EuclideanSpace ℝ (Fin n) → ℝ`, any `x₀ ∈ A`, parameters
`α, β ∈ (0, 1)`, `γ₀ > 0`, and **any** tie-breaking selector `proj` returning an element of
`metricProjSet A z`, there exists a finite `IsPGMFiniteSeq` trace `x 0, ..., x J` in `A` with
`J < A.ncard`, strictly decreasing `f` before termination, and terminating at a PGM-critical point
`x J ∈ A` with `f (x J) ≤ f x₀`. -/
theorem forall_selector_pgm_finite_exact_termination {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : A ⊆ intLattice n) (hAcpt : IsCompact A)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ A)
    {α β γ₀ : ℝ} (hα : α ∈ Set.Ioo 0 1) (hβ : β ∈ Set.Ioo 0 1) (hγ₀ : 0 < γ₀)
    (proj : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hproj : ∀ z : EuclideanSpace ℝ (Fin n), proj z ∈ metricProjSet A z) :
    ∃ (J : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin n)) (γ : ℕ → ℝ),
      J < A.ncard ∧
      IsPGMFiniteSeq A f α β γ₀ x₀ x γ J ∧
      (∀ j ≤ J, x j ∈ A) ∧
      (∀ j < J, f (x (j + 1)) < f (x j)) ∧
      IsPGMCritical A f (x J) ∧
      f (x J) ≤ f x₀ ∧
      (∀ j < J, ∃ k : ℕ, x (j + 1) = proj (x j - pgmTrialStep (γ j) β k • gradient f (x j))) := by
  classical
  have hAfin : A.Finite := finite_intLattice_subset_of_isCompact hA hAcpt
  let st : ℕ → EuclideanSpace ℝ (Fin n) × ℝ × Bool × ℕ :=
    Nat.rec (x₀, γ₀, false, 0) fun _ cur ↦
      pgmSelectorMachineStep A hA hAfin f α β hβ proj hproj cur
  let x : ℕ → EuclideanSpace ℝ (Fin n) := fun j ↦ (st j).1
  let γ : ℕ → ℝ := fun j ↦ (st j).2.1
  let stop : ℕ → Bool := fun j ↦ (st j).2.2.1
  let innerK : ℕ → ℕ := fun j ↦ (st (j + 1)).2.2.2
  have hInv : ∀ j : ℕ, (st j).1 ∈ A ∧ 0 < (st j).2.1 := fun j ↦ by
    induction j with
    | zero => exact ⟨hx₀, hγ₀⟩
    | succ j ih =>
      dsimp [st, pgmSelectorMachineStep]
      split_ifs with hok heq
      · exact ih
      · exact ⟨(hproj _).1, pgmTrialStep_pos ih.2 hβ.1 _⟩
      · exact ih
  have hstep_false : ∀ j : ℕ, stop j = false →
      ∃ k : ℕ,
        let xNext := proj (x j - pgmTrialStep (γ j) β k • gradient f (x j))
        IsPGMInnerFirstStop A f α β (γ j) (x j) xNext k ∧
        ((xNext = x j ∧ stop (j + 1) = true ∧ x (j + 1) = x j ∧ γ (j + 1) = γ j) ∨
         (xNext ≠ x j ∧ stop (j + 1) = false ∧ x (j + 1) = xNext ∧
          γ (j + 1) = pgmTrialStep (γ j) β k ∧ innerK j = k)) := fun j hnot ↦ by
    have hok : (st j).1 ∈ A ∧ 0 < (st j).2.1 ∧ ¬ (st j).2.2.1 :=
      ⟨(hInv j).1, (hInv j).2, by simp [stop] at hnot; simp [hnot]⟩
    have hspec := (exists_isPGMInnerFirstStop_of_selector hA hAfin f α β (st j).2.1 hβ
      hok.2.1 hok.1 proj hproj).choose_spec
    let k := (exists_isPGMInnerFirstStop_of_selector hA hAfin f α β (st j).2.1 hβ
      hok.2.1 hok.1 proj hproj).choose
    refine ⟨k, hspec.1, ?_⟩
    by_cases heq : proj (x j - pgmTrialStep (γ j) β k • gradient f (x j)) = x j
    · have hst : pgmSelectorMachineStep A hA hAfin f α β hβ proj hproj (st j) =
          ((st j).1, (st j).2.1, true, k) := by
        dsimp [pgmSelectorMachineStep]
        split_ifs
        rfl
      refine Or.inl ⟨heq, ?_, ?_, ?_⟩
      · change (pgmSelectorMachineStep A hA hAfin f α β hβ proj hproj (st j)).2.2.1 = true
        rw [hst]
      · change (pgmSelectorMachineStep A hA hAfin f α β hβ proj hproj (st j)).1 = _
        rw [hst]
      · change (pgmSelectorMachineStep A hA hAfin f α β hβ proj hproj (st j)).2.1 = _
        rw [hst]
    · have hst : pgmSelectorMachineStep A hA hAfin f α β hβ proj hproj (st j) =
          (proj ((st j).1 - pgmTrialStep (st j).2.1 β k • gradient f (st j).1),
            pgmTrialStep (st j).2.1 β k, false, k) := by
        dsimp [pgmSelectorMachineStep]
        split_ifs
        rfl
      refine Or.inr ⟨heq, ?_, ?_, ?_, ?_⟩
      · change (pgmSelectorMachineStep A hA hAfin f α β hβ proj hproj (st j)).2.2.1 = false
        rw [hst]
      · change (pgmSelectorMachineStep A hA hAfin f α β hβ proj hproj (st j)).1 = _
        rw [hst]
      · change (pgmSelectorMachineStep A hA hAfin f α β hβ proj hproj (st j)).2.1 = _
        rw [hst]
      · change (pgmSelectorMachineStep A hA hAfin f α β hβ proj hproj (st j)).2.2.2 = _
        rw [hst]
  have hstep_dec : ∀ j : ℕ, stop (j + 1) = false →
      stop j = false ∧ f (x (j + 1)) < f (x j) := fun j hj1 ↦ by
    by_cases hj0 : stop j = true
    · exfalso
      have hnot : ¬ ((st j).1 ∈ A ∧ 0 < (st j).2.1 ∧ ¬ (st j).2.2.1) := by
        intro ⟨_, _, hf⟩
        exact hf (by simpa [stop] using hj0)
      have heq_st : st (j + 1) = st j := by
        change pgmSelectorMachineStep A hA hAfin f α β hβ proj hproj (st j) = st j
        dsimp [pgmSelectorMachineStep]
        split_ifs
        rfl
      have hcontra : stop (j + 1) = true := by
        change (st (j + 1)).2.2.1 = true
        rw [heq_st]
        exact hj0
      rw [hj1] at hcontra
      exact Bool.false_ne_true hcontra
    · have hj0_false : stop j = false := Bool.eq_false_iff.mpr hj0
      rcases hstep_false j hj0_false with ⟨k, hinner, ⟨_, hs1, _, _⟩ | ⟨hne, _, hx1, _, _⟩⟩
      · rw [hs1] at hj1
        exact absurd hj1 Bool.false_ne_true.symm
      · refine ⟨hj0_false, ?_⟩
        rw [hx1]
        exact hinner.lt_of_ne (hInv j).1 hα.1 hβ.1 (hInv j).2 hne
  have hex_stop : ∃ K : ℕ, stop K = true := by
    by_contra hnever
    push Not at hnever
    have hall_false : ∀ j : ℕ, stop j = false := fun j ↦ Bool.eq_false_iff.mpr (hnever j)
    have hdec_all : ∀ j : ℕ, f (x (j + 1)) < f (x j) :=
      fun j ↦ (hstep_dec j (hall_false (j + 1))).2
    have hanti : ∀ j₁ j₂ : ℕ, j₁ < j₂ → f (x j₂) < f (x j₁) := fun j₁ j₂ hlt ↦ by
      have hle : ∀ a b : ℕ, a ≤ b → f (x b) ≤ f (x a) := fun a b hab ↦ by
        induction b with
        | zero => rw [Nat.eq_zero_of_le_zero hab]
        | succ m ih =>
          rcases eq_or_lt_of_le hab with rfl | hlt'
          · exact le_rfl
          · exact (hdec_all m).le.trans (ih (Nat.lt_succ_iff.mp hlt'))
      exact (hle (j₁ + 1) j₂ (Nat.succ_le_of_lt hlt)).trans_lt (hdec_all j₁)
    let mapIdx : Fin (A.ncard + 1) → hAfin.toFinset := fun i ↦
      ⟨x i.1, (hAfin.mem_toFinset).mpr (hInv i.1).1⟩
    have hinj : Function.Injective mapIdx := fun i₁ i₂ heq ↦ by
      have hval : x i₁.1 = x i₂.1 := congrArg Subtype.val heq
      rcases lt_trichotomy i₁.1 i₂.1 with hlt | heqNat | hgt
      · have := hanti i₁.1 i₂.1 hlt
        rw [hval] at this
        exact absurd this (lt_irrefl _)
      · exact Fin.ext heqNat
      · have := hanti i₂.1 i₁.1 hgt
        rw [hval] at this
        exact absurd this (lt_irrefl _)
    have hcard : A.ncard + 1 ≤ hAfin.toFinset.card := by
      simpa [Fintype.card_coe] using Fintype.card_le_of_injective mapIdx hinj
    rw [← Set.ncard_eq_toFinset_card A hAfin] at hcard
    omega
  let K : ℕ := Nat.find hex_stop
  have hstop_before : ∀ j : ℕ, j < K → stop j = false := fun j hj ↦
    Bool.eq_false_iff.mpr (Nat.find_min hex_stop hj)
  have hstopK : stop K = true := Nat.find_spec hex_stop
  have hK_pos : 0 < K := by
    by_contra hK0
    have hKz : K = 0 := Nat.eq_zero_of_not_pos hK0
    rw [hKz] at hstopK
    exact Bool.false_ne_true hstopK
  let J : ℕ := K - 1
  have hJK : J + 1 = K := Nat.sub_add_cancel hK_pos
  have hseq : IsPGMFiniteSeq A f α β γ₀ x₀ x γ J := by
    refine ⟨rfl, rfl, fun j hj ↦ ?_, ?_⟩
    · have hj_ltK : j < K := lt_of_lt_of_le hj (Nat.sub_le K 1)
      have hj1_ltK : j + 1 < K := by omega
      have hj_false : stop j = false := hstop_before j hj_ltK
      have hj1_false : stop (j + 1) = false := hstop_before (j + 1) hj1_ltK
      rcases hstep_false j hj_false with ⟨k, hinner, ⟨_, hs1, _, _⟩ | ⟨hne, _, hx1, hγ1, _⟩⟩
      · rw [hs1] at hj1_false
        exact absurd hj1_false Bool.false_ne_true.symm
      · refine ⟨k, ?_, hγ1, ?_⟩
        · simpa [hx1] using hinner
        · simpa [hx1] using hne
    · have hJ_ltK : J < K := Nat.sub_lt hK_pos zero_lt_one
      have hJ_false : stop J = false := hstop_before J hJ_ltK
      rcases hstep_false J hJ_false with ⟨k, hinner, ⟨heq, _, _, _⟩ | ⟨_, hs1, _, _, _⟩⟩
      · refine ⟨k, ?_⟩
        simpa [heq] using hinner
      · rw [hJK] at hs1
        rw [hs1] at hstopK
        exact absurd hstopK Bool.false_ne_true
  have hproj_match : ∀ j < J, ∃ k : ℕ,
      x (j + 1) = proj (x j - pgmTrialStep (γ j) β k • gradient f (x j)) := fun j hj ↦ by
    have hj_ltK : j < K := lt_of_lt_of_le hj (Nat.sub_le K 1)
    have hj1_ltK : j + 1 < K := by omega
    have hj_false : stop j = false := hstop_before j hj_ltK
    have hj1_false : stop (j + 1) = false := hstop_before (j + 1) hj1_ltK
    rcases hstep_false j hj_false with ⟨k, _, ⟨_, hs1, _, _⟩ | ⟨_, _, hx1, _, _⟩⟩
    · rw [hs1] at hj1_false
      exact absurd hj1_false Bool.false_ne_true.symm
    · exact ⟨k, hx1⟩
  exact ⟨J, x, γ,
    hseq.lt_ncard hAfin hx₀ hα.1 hβ.1 hγ₀,
    hseq,
    hseq.mem_of_le hx₀,
    fun j hj ↦ hseq.strict_decrease_of_lt hx₀ hα.1 hβ.1 hγ₀ hj,
    hseq.isPGMCritical hβ.1 hγ₀,
    hseq.le_init hx₀ hα.1 hβ.1 hγ₀,
    hproj_match⟩

/-- Finite exact termination of the projected gradient method on any nonempty compact subset
`A ⊆ intLattice n`. -/
theorem exists_pgm_finite_exact_termination_intLattice {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : A ⊆ intLattice n) (hAcpt : IsCompact A)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ A)
    {α β γ₀ : ℝ} (hα : α ∈ Set.Ioo 0 1) (hβ : β ∈ Set.Ioo 0 1) (hγ₀ : 0 < γ₀) :
    ∃ (J : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin n)) (γ : ℕ → ℝ),
      J < A.ncard ∧
      IsPGMFiniteSeq A f α β γ₀ x₀ x γ J ∧
      (∀ j ≤ J, x j ∈ A) ∧
      (∀ j < J, f (x (j + 1)) < f (x j)) ∧
      IsPGMCritical A f (x J) ∧
      f (x J) ≤ f x₀ := by
  classical
  have hAfin : A.Finite := finite_intLattice_subset_of_isCompact hA hAcpt
  let proj : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun z ↦ (nonempty_metricProjSet_of_finite hAfin ⟨x₀, hx₀⟩ z).some
  have hproj : ∀ z, proj z ∈ metricProjSet A z :=
    fun z ↦ (nonempty_metricProjSet_of_finite hAfin ⟨x₀, hx₀⟩ z).some_mem
  obtain ⟨J, x, γ, hJ, hseq, hmem, hdec, hcrit, hle, _⟩ :=
    forall_selector_pgm_finite_exact_termination f hA hAcpt hx₀ hα hβ hγ₀ proj hproj
  exact ⟨J, x, γ, hJ, hseq, hmem, hdec, hcrit, hle⟩

/-- **Finite exact termination of the projected gradient method on compact nonnegative integer
domains**: starting from any `x₀ ∈ A` with `A ⊆ natLattice n` compact and any real objective
`f : EuclideanSpace ℝ (Fin n) → ℝ`, `IsPGMFiniteSeq` generates a finite sequence `x 0, ..., x J`
in `A` (`J < A.ncard`) with strictly decreasing objective before termination and terminates at a
PGM-critical point `x J ∈ A` with `f (x J) ≤ f x₀`. -/
theorem exists_pgm_finite_exact_termination {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : A ⊆ natLattice n) (hAcpt : IsCompact A)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ A)
    {α β γ₀ : ℝ} (hα : α ∈ Set.Ioo 0 1) (hβ : β ∈ Set.Ioo 0 1) (hγ₀ : 0 < γ₀) :
    ∃ (J : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin n)) (γ : ℕ → ℝ),
      J < A.ncard ∧
      IsPGMFiniteSeq A f α β γ₀ x₀ x γ J ∧
      (∀ j ≤ J, x j ∈ A) ∧
      (∀ j < J, f (x (j + 1)) < f (x j)) ∧
      IsPGMCritical A f (x J) ∧
      f (x J) ≤ f x₀ :=
  exists_pgm_finite_exact_termination_intLattice f
    (hA.trans (natLattice_subset_intLattice n)) hAcpt hx₀ hα hβ hγ₀

/-- **Concrete binary PGM improvement witness** (`Fin 2`): on `A = {e₀, e₁} ⊆ {0, 1}²` with
convex smooth objective `f(x) = (x₀ - 1)² + 4 x₁²`, starting from `x₀ = e₁` (`f(e₁) = 5`),
`IsPGMFiniteSeq` with `α = 1/2`, `β = 1/2`, `γ₀ = 1` steps in `J = 1` outer iteration to the
global minimizer `e₀` (`f(e₀) = 0 < 5`), where it terminates as a critical point. -/
theorem exists_pgm_binary_improvement_witness :
    ∃ (A : Set (EuclideanSpace ℝ (Fin 2))) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (x₀ : EuclideanSpace ℝ (Fin 2)) (x : ℕ → EuclideanSpace ℝ (Fin 2)) (γ : ℕ → ℝ),
      A ⊆ binarySet 2 ∧ A.Finite ∧ x₀ ∈ A ∧
      ContDiff ℝ 1 f ∧
      IsPGMFiniteSeq A f (1 / 2) (1 / 2) 1 x₀ x γ 1 ∧
      IsPGMCritical A f (x 1) ∧ f (x 1) < f x₀ := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let A : Set (EuclideanSpace ℝ (Fin 2)) := {e₀, e₁}
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (z 0 - 1) ^ 2 + 4 * (z 1) ^ 2
  have he₀_bin : e₀ ∈ binarySet 2 := mem_binarySet_iff.mpr fun i ↦ by
    fin_cases i <;> simp [e₀]
  have he₁_bin : e₁ ∈ binarySet 2 := mem_binarySet_iff.mpr fun i ↦ by
    fin_cases i <;> simp [e₁]
  have hA_bin : A ⊆ binarySet 2 := fun z hz ↦ by
    rcases hz with rfl | rfl <;> assumption
  have hA_fin : A.Finite := (Set.finite_singleton e₁).insert e₀
  let c₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
      (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap
  let c₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp
      (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap
  have hc₀_diff : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 - 1) :=
    c₀.contDiff.sub contDiff_const
  have hc₁_diff : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) :=
    c₁.contDiff
  have hf_cont : ContDiff ℝ 1 f :=
    (hc₀_diff.pow 2).add (contDiff_const.mul (hc₁_diff.pow 2))
  have hgrad (z : EuclideanSpace ℝ (Fin 2)) :
      gradient f z = (2 * (z 0 - 1)) • e₀ + (8 * z 1) • e₁ := by
    have hg₀ : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ (w 0 - 1) ^ 2)
        ((2 * (z 0 - 1)) • c₀) z := by
      have hp : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0 - 1) c₀ z :=
        ((c₀.hasFDerivAt.sub (hasFDerivAt_const (1 : ℝ) z)).congr_fderiv
          (sub_zero c₀)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ by simp [c₀])
      have hmul := hp.mul hp
      refine hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ by simp [sq])
        |>.congr_fderiv ?_
      ext v; simp [two_mul, add_smul]
    have hg₁ : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ 4 * (w 1) ^ 2)
        ((8 * z 1) • c₁) z := by
      have hp : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) c₁ z := c₁.hasFDerivAt
      have hmul := (hp.mul hp).const_mul 4
      refine hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ by simp [sq])
        |>.congr_fderiv ?_
      ext v; simp; ring
    have hf_fderiv : HasFDerivAt f ((2 * (z 0 - 1)) • c₀ + (8 * z 1) • c₁) z :=
      hg₀.add hg₁
    have hgradAt : HasGradientAt f ((2 * (z 0 - 1)) • e₀ + (8 * z 1) • e₁) z := by
      rw [hasGradientAt_iff_hasFDerivAt]
      convert hf_fderiv using 1
      ext v
      simp [c₀, c₁, PiLp.inner_apply, e₀, e₁]
    exact hgradAt.gradient
  have he₀_apply : e₀ 0 = 1 ∧ e₀ 1 = 0 := by simp [e₀]
  have he₁_apply : e₁ 0 = 0 ∧ e₁ 1 = 1 := by simp [e₁]
  have hfe₀ : f e₀ = 0 := by simp [f, he₀_apply]
  have hfe₁ : f e₁ = 5 := by simp [f, he₁_apply]; norm_num
  have hgrad_e₁ : gradient f e₁ = (-2 : ℝ) • e₀ + (8 : ℝ) • e₁ := by
    rw [hgrad e₁, he₁_apply.1, he₁_apply.2]
    norm_num
  have hgrad_e₀ : gradient f e₀ = 0 := by
    rw [hgrad e₀, he₀_apply.1, he₀_apply.2]
    simp
  have he₀_proj : e₀ ∈ metricProjSet A (e₁ - (1 : ℝ) • gradient f e₁) := by
    refine ⟨Or.inl rfl, fun y hy ↦ ?_⟩
    have hsq_e₀ : ‖e₀ - (e₁ - (1 : ℝ) • gradient f e₁)‖ ^ 2 = 50 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hgrad_e₁]
      simp [he₀_apply, he₁_apply]
      norm_num
    have hsq_le : ‖e₀ - (e₁ - (1 : ℝ) • gradient f e₁)‖ ^ 2 ≤
        ‖y - (e₁ - (1 : ℝ) • gradient f e₁)‖ ^ 2 := by
      rcases hy with rfl | rfl
      · exact le_rfl
      · rw [hsq_e₀, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hgrad_e₁]
        simp [he₀_apply, he₁_apply]
        norm_num
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_le
  have hsuff0 : SatisfiesPGSuffDecrease f (1 / 2) 1 e₁ e₀ := by
    rw [satisfiesPGSuffDecrease_iff, hfe₀, hfe₁]
    have hnorm : ‖e₀ - e₁‖ ^ 2 = 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [he₀_apply, he₁_apply]
      norm_num
    rw [hnorm]
    norm_num
  have hne : e₀ ≠ e₁ := fun heq ↦ by
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) heq
    simp [he₀_apply, he₁_apply] at h0
  have he₀_self : e₀ ∈ metricProjSet A (e₀ - (1 : ℝ) • gradient f e₀) := by
    rw [hgrad_e₀, smul_zero, sub_zero]
    exact ⟨Or.inl rfl, fun y hy ↦ by
      rcases hy with rfl | rfl
      · exact le_rfl
      · have h0 : ‖e₀ - e₀‖ = 0 := by simp
        rw [h0]
        exact norm_nonneg _⟩
  let xSeq : ℕ → EuclideanSpace ℝ (Fin 2) := fun j ↦ if j = 0 then e₁ else e₀
  let γSeq : ℕ → ℝ := fun _ ↦ 1
  have hseq : IsPGMFiniteSeq A f (1 / 2) (1 / 2) 1 e₁ xSeq γSeq 1 := by
    refine ⟨rfl, rfl, fun j hj ↦ ?_, ?_⟩
    · have hj0 : j = 0 := Nat.lt_one_iff.mp hj
      subst hj0
      refine ⟨0, ⟨by simpa [xSeq, γSeq] using he₀_proj,
        Or.inr (Or.inl (by simpa [xSeq, γSeq] using hsuff0)),
        fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩, by simp [γSeq], by simpa [xSeq] using hne⟩
    · refine ⟨0, by simpa [xSeq, γSeq] using he₀_self, Or.inl rfl,
        fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
  refine ⟨A, f, e₁, xSeq, γSeq, hA_bin, hA_fin, Or.inr rfl, hf_cont, hseq,
    hseq.isPGMCritical (by norm_num) one_pos, ?_⟩
  change f e₀ < f e₁
  linarith

end DiscretePGM

end Papers.arxiv_2511_00520
