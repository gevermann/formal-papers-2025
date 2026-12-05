module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kay Barshad, Yair Censor, "General
   Perturbation Resilient Dynamic String-Averaging for Inconsistent Problems with
   Superiorization", arXiv:2507.00717, https://arxiv.org/abs/2507.00717. Original paper
   copyright (c) 2025 Kay Barshad, Yair Censor, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FormalizedPaper.FejerMonotone
public import PaperLib.Analysis.FormalizedPaper.FirmlyNonexpansive
public import PaperLib.Analysis.FixedPoint.KrasnoselskiiAveraging
public import PaperLib.Optimization.MonotoneOperator.QuasiNonexpansive
public import PaperLib.Optimization.MonotoneOperator.ResolventCalculus
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import PaperLib.Optimization.QuasiFejer.QuasiFejer

/-!
# Hilbert-Space Operator Preliminaries for Dynamic String-Averaging

Formalization of Section 2 of Kay Barshad and Yair Censor, *"General Perturbation Resilient Dynamic
String-Averaging for Inconsistent Problems with Superiorization"* (`arXiv:2507.00717`), built on
top of existing `PaperLib` operators (`IsFirmlyNonexpansive`, `krasnoselskiiAvg`,
`MonotoneOperator.IsStronglyQuasiNonexpansive`, `MonotoneOperator.lipschitzWith_one_sum_smul`,
`MonotoneOperator.isFirmlyNonexpansive_sum_smul`, `Optimization.metricProj`,
`Metric.IsFejerMonotone`, and `Optimization.weakSeqClusterSet`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2507_00717`:

- Separating half-spaces and cutters: `separatingHalfSpace`, `separatingHalfSpace_def`,
  `mem_separatingHalfSpace_iff`, `isClosed_separatingHalfSpace`, `convex_separatingHalfSpace`,
  `IsCutter`, `isCutter_def`, `isCutter_iff`, `isCutter_iff_inner`,
  `fixedPoints_eq_iInter_separatingHalfSpace`, `isClosed_fixedPoints_of_isCutter`,
  `convex_fixedPoints_of_isCutter`, `fixedPoints_krasnoselskiiAvg_eq`,
  `separatingHalfSpace_subset_krasnoselskiiAvg`, `isCutter_krasnoselskiiAvg`.
- Relaxed and $\rho$-firmly nonexpansive operators: `IsRelaxedNonexpansive`,
  `isRelaxedNonexpansive_def`, `isRelaxedNonexpansive_iff`, `IsRelaxedCutter`,
  `isRelaxedCutter_def`, `isRelaxedCutter_iff`, `IsRhoFirmlyNonexpansive`,
  `isRhoFirmlyNonexpansive_def`, `isRhoFirmlyNonexpansive_iff`, `IsRhoFirmlyNonexpansive.mono`,
  `IsRelaxedFirmlyNonexpansive`, `isRelaxedFirmlyNonexpansive_def`,
  `isRelaxedFirmlyNonexpansive_iff`, `IsRelaxedFirmlyNonexpansive.lipschitzWith_one`.
- Finite operator compositions and nonexpansiveness closure: `compFin`, `compFin_def`,
  `compFin_zero`, `compFin_succ`, `lipschitzWith_one_compFin`, `lipschitzWith_one_krasnoselskiiAvg`.
- Characterizations of firmly and $\rho$-firmly nonexpansive maps:
  `isFirmlyNonexpansive_iff_inner`, `IsFirmlyNonexpansive.isCutter`,
  `isFirmlyNonexpansive_tfae_krasnoselskiiAvg`,
  `isFirmlyNonexpansive_iff_isRhoFirmlyNonexpansive_krasnoselskiiAvg`,
  `isRhoFirmlyNonexpansive_iff_isFirmlyNonexpansive_krasnoselskiiAvg`,
  `lipschitzWith_one_iff_isFirmlyNonexpansive_half`,
  `IsRhoFirmlyNonexpansive.isStronglyQuasiNonexpansive`,
  `isRhoFirmlyNonexpansive_sum_smul_finset`, `isRhoFirmlyNonexpansive_sum_smul`,
  `isRhoFirmlyNonexpansive_compFin`.
- Metric projection properties: `metricProj_isFirmlyNonexpansive`, `metricProj_isCutter`,
  `metricProj_fixedPoints_eq`.
- Strict Fejér monotonicity, algorithmic framework, bounded perturbations resilience, and
  coherence: `IsStrictlyFejerMonotone`, `isStrictlyFejerMonotone_def`,
  `isStrictlyFejerMonotone_iff`, `IsStrictlyFejerMonotone.isFejerMonotone`, `IsAlg1Seq`,
  `isAlg1Seq_def`, `isAlg1Seq_iff`, `isAlg1Seq_eq_krasnoselskiiAvg`,
  `IsWeaklyBoundedPerturbationsResilient`, `isWeaklyBoundedPerturbationsResilient_def`,
  `isWeaklyBoundedPerturbationsResilient_iff`, `IsStronglyBoundedPerturbationsResilient`,
  `isStronglyBoundedPerturbationsResilient_def`, `isStronglyBoundedPerturbationsResilient_iff`,
  `IsCoherent`, `isCoherent_def`, `isCoherent_iff`, `IsStronglyCoherent`,
  `isStronglyCoherent_def`, `isStronglyCoherent_iff`.

## Source correspondence

Anchored to `GDSA_revised-JOTA-150625.tex`, Section 2 (lines 376–771):

- Definitions 2.1, 2.2, 2.4, 2.8, and 2.9 (lines 416–434, 457–468, 509–530): relaxed nonexpansive,
  cutter, $\rho$-firmly nonexpansive, and relaxed firmly nonexpansive operators.
- Remark 2.3: `lipschitzWith_one_compFin`, `lipschitzWith_one_krasnoselskiiAvg`
  (convex combinations of $1$-Lipschitz maps are handled by
  `MonotoneOperator.lipschitzWith_one_sum_smul`).
- Proposition 2.5 (line 470): `fixedPoints_eq_iInter_separatingHalfSpace`,
  `isClosed_fixedPoints_of_isCutter`, `convex_fixedPoints_of_isCutter`.
- Remark 2.7: `fixedPoints_krasnoselskiiAvg_eq`,
  `separatingHalfSpace_subset_krasnoselskiiAvg`, `isCutter_krasnoselskiiAvg`.
- Theorem 2.10: `isFirmlyNonexpansive_iff_inner`, `IsFirmlyNonexpansive.isCutter`
  (with nonexpansiveness given by `IsFirmlyNonexpansive.lipschitzWith_one`).
- Theorem 2.11: `isFirmlyNonexpansive_tfae_krasnoselskiiAvg`.
- Theorem 2.12: `isFirmlyNonexpansive_iff_isRhoFirmlyNonexpansive_krasnoselskiiAvg`.
- Corollary 2.13: `isRhoFirmlyNonexpansive_iff_isFirmlyNonexpansive_krasnoselskiiAvg`,
  `lipschitzWith_one_iff_isFirmlyNonexpansive_half`.
- Remark 2.15: `IsRhoFirmlyNonexpansive.isStronglyQuasiNonexpansive` (with quasi-nonexpansive
  implication given by `MonotoneOperator.IsStronglyQuasiNonexpansive.isQuasiNonexpansive`).
- Corollary 2.17(i)–(ii): `isRhoFirmlyNonexpansive_sum_smul`,
  `isRhoFirmlyNonexpansive_compFin`.
- Definition 2.18 and Lemma 2.19: reused via `MonotoneOperator.IsWeaklyDemiclosedAtZero`
  and `LipschitzWith.isWeaklyDemiclosedAtZero`.
- Example 2.20: `metricProj_isFirmlyNonexpansive`, `metricProj_isCutter`,
  `metricProj_fixedPoints_eq`.
- Definition 2.21 and Theorem 2.22: `IsStrictlyFejerMonotone` (Fejér monotonicity and
  distance convergence criterion reused from `Metric.IsFejerMonotone` and
  `Metric.IsFejerMonotone.exists_mem_and_tendsto_iff_tendsto_infDist_zero`).
- Algorithm 2.23: `IsAlg1Seq`, `isAlg1Seq_eq_krasnoselskiiAvg`.
- Definition 2.24: `IsWeaklyBoundedPerturbationsResilient`,
  `IsStronglyBoundedPerturbationsResilient`.
- Definition 2.26 (lines 743–765): `IsCoherent`, `IsStronglyCoherent`.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2507_00717

/-! ### Separating Half-Spaces and Cutter Operators -/

section SeparatingHalfSpaceAndCutters

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The separating half-space $H(x, y) := \{u \in H \mid \langle u - y, x - y \rangle \le 0\}$
associated with an ordered pair $(x, y) \in H^2$. -/
def separatingHalfSpace (x y : H) : Set H :=
  {u | ⟪u - y, x - y⟫_ℝ ≤ 0}

/-- Definitional equality for `separatingHalfSpace`. -/
theorem separatingHalfSpace_def (x y : H) :
    separatingHalfSpace x y = {u | ⟪u - y, x - y⟫_ℝ ≤ 0} :=
  rfl

/-- Membership characterization for `separatingHalfSpace`. -/
@[simp, grind =]
theorem mem_separatingHalfSpace_iff {x y u : H} :
    u ∈ separatingHalfSpace x y ↔ ⟪u - y, x - y⟫_ℝ ≤ 0 :=
  Iff.rfl

/-- Every separating half-space $H(x, y)$ is closed in $H$. -/
theorem isClosed_separatingHalfSpace (x y : H) : IsClosed (separatingHalfSpace x y) := by
  change IsClosed {u : H | ⟪u - y, x - y⟫_ℝ ≤ 0}
  exact isClosed_le ((continuous_id.sub continuous_const).inner continuous_const) continuous_const

/-- Every separating half-space $H(x, y)$ is convex in $H$. -/
theorem convex_separatingHalfSpace (x y : H) : Convex ℝ (separatingHalfSpace x y) := by
  intro u hu v hv a b ha hb hab
  rw [mem_separatingHalfSpace_iff] at hu hv ⊢
  have hsub : (a • u + b • v) - y = a • (u - y) + b • (v - y) := by
    calc (a • u + b • v) - y = (a • u + b • v) - (a + b) • y := by rw [hab, one_smul]
      _ = a • (u - y) + b • (v - y) := by rw [add_smul, smul_sub, smul_sub]; abel
  rw [hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hu) (mul_nonpos_of_nonneg_of_nonpos hb hv)

/-- An operator $T : H \to H$ is a *cutter* if $\mathrm{Fix}(T) \subseteq H(x, T(x))$ for every
$x \in H$ (without assuming $\mathrm{Fix}(T)$ is nonempty). -/
def IsCutter (T : H → H) : Prop :=
  ∀ x, Function.fixedPoints T ⊆ separatingHalfSpace x (T x)

/-- Definitional equality for `IsCutter`. -/
theorem isCutter_def (T : H → H) :
    IsCutter T = ∀ x, Function.fixedPoints T ⊆ separatingHalfSpace x (T x) :=
  rfl

/-- Characterization of `IsCutter` via `separatingHalfSpace`. -/
@[simp, grind =]
theorem isCutter_iff {T : H → H} :
    IsCutter T ↔ ∀ x, Function.fixedPoints T ⊆ separatingHalfSpace x (T x) :=
  Iff.rfl

/-- Inner-product characterization of `IsCutter`: $T$ is a cutter iff
$\langle z - T(x), x - T(x) \rangle \le 0$ for all $x \in H$ and $z \in \mathrm{Fix}(T)$. -/
theorem isCutter_iff_inner {T : H → H} :
    IsCutter T ↔ ∀ x, ∀ z ∈ Function.fixedPoints T, ⟪z - T x, x - T x⟫_ℝ ≤ 0 := by
  simp only [isCutter_iff, Set.subset_def, mem_separatingHalfSpace_iff]

/-- For every cutter $T : H \to H$,
$\mathrm{Fix}(T) = \bigcap_{x \in H} H(x, T(x))$. -/
theorem fixedPoints_eq_iInter_separatingHalfSpace {T : H → H} (hT : IsCutter T) :
    Function.fixedPoints T = ⋂ x : H, separatingHalfSpace x (T x) := by
  refine Set.Subset.antisymm (Set.subset_iInter hT) fun z hz ↦ ?_
  have hz' : z ∈ separatingHalfSpace z (T z) := Set.mem_iInter.mp hz z
  rw [mem_separatingHalfSpace_iff, real_inner_self_eq_norm_sq] at hz'
  have hsq : ‖z - T z‖ ^ 2 = 0 := le_antisymm hz' (sq_nonneg _)
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))).symm

/-- The fixed-point set of any cutter operator is closed. -/
theorem isClosed_fixedPoints_of_isCutter {T : H → H} (hT : IsCutter T) :
    IsClosed (Function.fixedPoints T) := by
  rw [fixedPoints_eq_iInter_separatingHalfSpace hT]
  exact isClosed_iInter fun x ↦ isClosed_separatingHalfSpace x (T x)

/-- The fixed-point set of any cutter operator is convex. -/
theorem convex_fixedPoints_of_isCutter {T : H → H} (hT : IsCutter T) :
    Convex ℝ (Function.fixedPoints T) := by
  rw [fixedPoints_eq_iInter_separatingHalfSpace hT]
  exact convex_iInter fun x ↦ convex_separatingHalfSpace x (T x)

end SeparatingHalfSpaceAndCutters

section RelaxationCutters

/-- For every $t \ne 0$, an operator $T$ and its Krasnoselskii relaxation $T_t$ have the same
fixed-point set: $\mathrm{Fix}(T) = \mathrm{Fix}(T_t)$. -/
theorem fixedPoints_krasnoselskiiAvg_eq {H : Type*} [AddCommGroup H] [Module ℝ H]
    {t : ℝ} (ht : t ≠ 0) (T : H → H) :
    Function.fixedPoints T = Function.fixedPoints (krasnoselskiiAvg t T) :=
  (fixedPoints_krasnoselskiiAvg ht T).symm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- For every $x \in H$ and $t \in [0, 1]$, the separating half-space of $T$ at $x$ is contained in
that of its $t$-relaxation $T_t$: $H(x, T(x)) \subseteq H(x, T_t(x))$. -/
theorem separatingHalfSpace_subset_krasnoselskiiAvg {T : H → H} (x : H) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    separatingHalfSpace x (T x) ⊆ separatingHalfSpace x (krasnoselskiiAvg t T x) := by
  intro u hu
  rw [mem_separatingHalfSpace_iff] at hu ⊢
  have hx : x - krasnoselskiiAvg t T x = t • (x - T x) := by
    rw [krasnoselskiiAvg_apply]
    module
  have hu_diff : u - krasnoselskiiAvg t T x = (u - T x) - (1 - t) • (x - T x) := by
    rw [krasnoselskiiAvg_apply]
    module
  rw [hx, hu_diff, inner_sub_left, real_inner_smul_left]
  simp_rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hsub_le : ⟪u - T x, x - T x⟫_ℝ - (1 - t) * ‖x - T x‖ ^ 2 ≤ 0 := by
    nlinarith [ht.2, sq_nonneg ‖x - T x‖]
  nlinarith [ht.1]

/-- If $T : H \to H$ is a cutter and $t \in [0, 1]$, then its Krasnoselskii relaxation $T_t$ is
also a cutter. -/
theorem isCutter_krasnoselskiiAvg {T : H → H} (hT : IsCutter T) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    IsCutter (krasnoselskiiAvg t T) := by
  rcases eq_or_ne t 0 with rfl | ht0
  · intro x z _
    simp [mem_separatingHalfSpace_iff]
  · intro x
    rw [fixedPoints_krasnoselskiiAvg ht0]
    exact (hT x).trans (separatingHalfSpace_subset_krasnoselskiiAvg x ht)

end RelaxationCutters

/-! ### Relaxed and $\rho$-Firmly Nonexpansive Operators and Finite Compositions -/

section OperatorClasses

/-- For $\lambda \in \mathbb{R}$, an operator $T : H \to H$ is *$\lambda$-relaxed nonexpansive*
if $\lambda \in [0, 2]$ and $T = U_\lambda$ for some $1$-Lipschitz operator $U : H \to H$. -/
def IsRelaxedNonexpansive {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (lam : ℝ) (T : H → H) : Prop :=
  lam ∈ Set.Icc (0 : ℝ) 2 ∧ ∃ U : H → H, LipschitzWith 1 U ∧ T = krasnoselskiiAvg lam U

/-- Definitional equality for `IsRelaxedNonexpansive`. -/
theorem isRelaxedNonexpansive_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (lam : ℝ) (T : H → H) :
    IsRelaxedNonexpansive lam T =
      (lam ∈ Set.Icc (0 : ℝ) 2 ∧ ∃ U : H → H, LipschitzWith 1 U ∧ T = krasnoselskiiAvg lam U) :=
  rfl

/-- Characterization of `IsRelaxedNonexpansive`. -/
@[simp, grind =]
theorem isRelaxedNonexpansive_iff {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {lam : ℝ} {T : H → H} :
    IsRelaxedNonexpansive lam T ↔
      lam ∈ Set.Icc (0 : ℝ) 2 ∧ ∃ U : H → H, LipschitzWith 1 U ∧ T = krasnoselskiiAvg lam U :=
  Iff.rfl

/-- For $\lambda \in \mathbb{R}$, an operator $T : H \to H$ is a *$\lambda$-relaxed cutter* if
$\lambda \in [0, 2]$ and $T = U_\lambda$ for some cutter $U : H \to H$. -/
def IsRelaxedCutter {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (lam : ℝ) (T : H → H) : Prop :=
  lam ∈ Set.Icc (0 : ℝ) 2 ∧ ∃ U : H → H, IsCutter U ∧ T = krasnoselskiiAvg lam U

/-- Definitional equality for `IsRelaxedCutter`. -/
theorem isRelaxedCutter_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (lam : ℝ) (T : H → H) :
    IsRelaxedCutter lam T =
      (lam ∈ Set.Icc (0 : ℝ) 2 ∧ ∃ U : H → H, IsCutter U ∧ T = krasnoselskiiAvg lam U) :=
  rfl

/-- Characterization of `IsRelaxedCutter`. -/
@[simp, grind =]
theorem isRelaxedCutter_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {lam : ℝ} {T : H → H} :
    IsRelaxedCutter lam T ↔
      lam ∈ Set.Icc (0 : ℝ) 2 ∧ ∃ U : H → H, IsCutter U ∧ T = krasnoselskiiAvg lam U :=
  Iff.rfl

/-- For $\rho \in \mathbb{R}$, an operator $T : H \to H$ is *$\rho$-firmly nonexpansive* if
$\rho \ge 0$ and $\|T(x) - T(y)\|^2 \le \|x - y\|^2 - \rho \|(x - T(x)) - (y - T(y))\|^2$ for
all $x, y \in H$. -/
def IsRhoFirmlyNonexpansive {H : Type*} [SeminormedAddCommGroup H] (ρ : ℝ) (T : H → H) : Prop :=
  0 ≤ ρ ∧ ∀ x y : H, ‖T x - T y‖ ^ 2 ≤ ‖x - y‖ ^ 2 - ρ * ‖(x - T x) - (y - T y)‖ ^ 2

/-- Definitional equality for `IsRhoFirmlyNonexpansive`. -/
theorem isRhoFirmlyNonexpansive_def {H : Type*} [SeminormedAddCommGroup H]
    (ρ : ℝ) (T : H → H) :
    IsRhoFirmlyNonexpansive ρ T =
      (0 ≤ ρ ∧
        ∀ x y : H, ‖T x - T y‖ ^ 2 ≤ ‖x - y‖ ^ 2 - ρ * ‖(x - T x) - (y - T y)‖ ^ 2) :=
  rfl

/-- Characterization of `IsRhoFirmlyNonexpansive`. -/
@[simp, grind =]
theorem isRhoFirmlyNonexpansive_iff {H : Type*} [SeminormedAddCommGroup H]
    {ρ : ℝ} {T : H → H} :
    IsRhoFirmlyNonexpansive ρ T ↔
      0 ≤ ρ ∧ ∀ x y : H, ‖T x - T y‖ ^ 2 ≤ ‖x - y‖ ^ 2 - ρ * ‖(x - T x) - (y - T y)‖ ^ 2 :=
  Iff.rfl

/-- Antitonicity of `IsRhoFirmlyNonexpansive` in the parameter $\rho \ge 0$: if $0 \le \rho' \le
\rho$ and $T$ is $\rho$-firmly nonexpansive, then $T$ is $\rho'$-firmly nonexpansive. -/
theorem IsRhoFirmlyNonexpansive.mono {H : Type*} [SeminormedAddCommGroup H] {ρ ρ' : ℝ}
    {T : H → H} (hρ' : 0 ≤ ρ') (hle : ρ' ≤ ρ) (hT : IsRhoFirmlyNonexpansive ρ T) :
    IsRhoFirmlyNonexpansive ρ' T := by
  refine ⟨hρ', fun x y ↦ ?_⟩
  have hmul : ρ' * ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ρ * ‖(x - T x) - (y - T y)‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  linarith [hT.2 x y]

/-- For $\lambda \in \mathbb{R}$, an operator $T : H \to H$ is *$\lambda$-relaxed firmly
nonexpansive* if $\lambda \in [0, 2]$ and $T = U_\lambda$ for some firmly nonexpansive operator
$U : H \to H$. -/
def IsRelaxedFirmlyNonexpansive {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (lam : ℝ) (T : H → H) : Prop :=
  lam ∈ Set.Icc (0 : ℝ) 2 ∧ ∃ U : H → H, IsFirmlyNonexpansive U ∧ T = krasnoselskiiAvg lam U

/-- Definitional equality for `IsRelaxedFirmlyNonexpansive`. -/
theorem isRelaxedFirmlyNonexpansive_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (lam : ℝ) (T : H → H) :
    IsRelaxedFirmlyNonexpansive lam T =
      (lam ∈ Set.Icc (0 : ℝ) 2 ∧
        ∃ U : H → H, IsFirmlyNonexpansive U ∧ T = krasnoselskiiAvg lam U) :=
  rfl

/-- Characterization of `IsRelaxedFirmlyNonexpansive`. -/
@[simp, grind =]
theorem isRelaxedFirmlyNonexpansive_iff {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {lam : ℝ} {T : H → H} :
    IsRelaxedFirmlyNonexpansive lam T ↔
      lam ∈ Set.Icc (0 : ℝ) 2 ∧
        ∃ U : H → H, IsFirmlyNonexpansive U ∧ T = krasnoselskiiAvg lam U :=
  Iff.rfl

end OperatorClasses

section FiniteComposition

/-- Ordered finite composition $U_{m-1} \circ \dots \circ U_1 \circ U_0$ of a family of
operators `U : Fin m → H → H`, evaluating to `id` when `m = 0`. -/
def compFin {H : Type*} : ∀ {m : ℕ}, (Fin m → H → H) → H → H
  | 0, _ => id
  | n + 1, U => fun x ↦ U (Fin.last n) (compFin (fun i ↦ U i.castSucc) x)

/-- Definitional equality for `compFin`. -/
theorem compFin_def {H : Type*} {m : ℕ} (U : Fin m → H → H) :
    compFin U =
      match m, U with
      | 0, _ => id
      | n + 1, V => fun x ↦ V (Fin.last n) (compFin (fun i ↦ V i.castSucc) x) := by
  cases m <;> rfl

/-- On an empty family `Fin 0 → H → H`, `compFin` reduces to the identity map. -/
@[simp]
theorem compFin_zero {H : Type*} (U : Fin 0 → H → H) :
    compFin U = id :=
  rfl

/-- Recursive step for `compFin` on `Fin (n + 1)`. -/
theorem compFin_succ {H : Type*} {n : ℕ} (U : Fin (n + 1) → H → H) (x : H) :
    compFin U x = U (Fin.last n) (compFin (fun i ↦ U i.castSucc) x) :=
  rfl

/-- A finite composition `compFin U` of $1$-Lipschitz maps is $1$-Lipschitz. -/
theorem lipschitzWith_one_compFin {H : Type*} [PseudoMetricSpace H] :
    ∀ {m : ℕ} {U : Fin m → H → H}, (∀ i, LipschitzWith 1 (U i)) → LipschitzWith 1 (compFin U)
  | 0, _, _ => LipschitzWith.id
  | n + 1, U, hU => by
      have hsub : LipschitzWith 1 (compFin (fun i : Fin n ↦ U i.castSucc)) :=
        lipschitzWith_one_compFin fun i ↦ hU i.castSucc
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [compFin_succ, compFin_succ]
      have h1 := (hU (Fin.last n)).dist_le_mul
        (compFin (fun i : Fin n ↦ U i.castSucc) x)
        (compFin (fun i : Fin n ↦ U i.castSucc) y)
      have h2 := hsub.dist_le_mul x y
      simp only [NNReal.coe_one, one_mul] at h1 h2 ⊢
      exact h1.trans h2

/-- For any $1$-Lipschitz map $U : H \to H$ and $\lambda \in [0, 1]$, the Krasnoselskii
relaxation $U_\lambda$ is $1$-Lipschitz. -/
theorem lipschitzWith_one_krasnoselskiiAvg {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {U : H → H} (hU : LipschitzWith 1 U) {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    LipschitzWith 1 (krasnoselskiiAvg lam U) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, krasnoselskiiAvg_sub_krasnoselskiiAvg]
  have hUxy : ‖U x - U y‖ ≤ ‖x - y‖ := by
    simpa [dist_eq_norm] using hU.dist_le_mul x y
  calc ‖(1 - lam) • (x - y) + lam • (U x - U y)‖
      ≤ ‖(1 - lam) • (x - y)‖ + ‖lam • (U x - U y)‖ := norm_add_le _ _
    _ = (1 - lam) * ‖x - y‖ + lam * ‖U x - U y‖ := by
        rw [norm_smul_of_nonneg (sub_nonneg.mpr hlam.2), norm_smul_of_nonneg hlam.1]
    _ ≤ (1 - lam) * ‖x - y‖ + lam * ‖x - y‖ :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hUxy hlam.1)
    _ = ‖x - y‖ := by ring

end FiniteComposition

/-! ### Characterizations of Firmly and $\rho$-Firmly Nonexpansive Operators -/

section FirmlyNonexpansiveCharacterizations

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Inner-product characterization of firm nonexpansiveness: $T : H \to H$ is firmly nonexpansive
iff $\|T(x) - T(y)\|^2 \le \langle T(x) - T(y), x - y \rangle$ for all $x, y \in H$. -/
theorem isFirmlyNonexpansive_iff_inner {T : H → H} :
    IsFirmlyNonexpansive T ↔ ∀ x y : H, ‖T x - T y‖ ^ 2 ≤ ⟪T x - T y, x - y⟫_ℝ := by
  simpa [isCocoercive_iff] using isFirmlyNonexpansive_iff_isCocoercive_one (E := H) (T := T)

/-- Every firmly nonexpansive operator on a real inner product space is a cutter. -/
theorem IsFirmlyNonexpansive.isCutter {T : H → H} (hT : IsFirmlyNonexpansive T) :
    IsCutter T := by
  rw [isCutter_iff_inner]
  intro x z hz
  have hinner := isFirmlyNonexpansive_iff_inner.mp hT x z
  rw [Function.mem_fixedPoints_iff.mp hz] at hinner
  have hsplit : x - z = (x - T x) + (T x - z) := by abel
  rw [hsplit, inner_add_right, real_inner_self_eq_norm_sq] at hinner
  have hneg : ⟪z - T x, x - T x⟫_ℝ = -⟪T x - z, x - T x⟫_ℝ := by
    rw [show z - T x = -(T x - z) by abel, inner_neg_left]
  linarith

/-- Three-way characterization of firmly nonexpansive operators via Krasnoselskii relaxations:
firm nonexpansiveness of $T$, $1$-Lipschitz continuity of $T_\lambda$ for all $\lambda \in [0, 2]$,
and existence of a $1$-Lipschitz operator $N$ with $T = \frac{1}{2}(\mathrm{Id} + N)$ are
equivalent. -/
theorem isFirmlyNonexpansive_tfae_krasnoselskiiAvg (T : H → H) :
    List.TFAE [
      IsFirmlyNonexpansive T,
      ∀ lam ∈ Set.Icc (0 : ℝ) 2, LipschitzWith 1 (krasnoselskiiAvg lam T),
      ∃ N : H → H, LipschitzWith 1 N ∧ T = krasnoselskiiAvg (1 / 2) N] := by
  tfae_have 1 ↔ 3 := by
    rw [isFirmlyNonexpansive_iff_isAveraged_one_half, isAveraged_iff]
    have hmem : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
    refine ⟨fun ⟨_, N, hN, hT⟩ ↦ ⟨N, hN, funext fun x ↦ ?_⟩,
      fun ⟨N, hN, hT⟩ ↦ ⟨hmem, N, hN, fun x ↦ ?_⟩⟩
    · simpa [krasnoselskiiAvg_apply] using hT x
    · simpa [krasnoselskiiAvg_apply] using congrFun hT x
  tfae_have 3 → 2 := by
    rintro ⟨N, hN, rfl⟩ lam hlam
    rw [krasnoselskiiAvg_krasnoselskiiAvg]
    have hhalf : lam * (1 / 2) ∈ Set.Icc (0 : ℝ) 1 := by
      constructor <;> linarith [hlam.1, hlam.2]
    exact lipschitzWith_one_krasnoselskiiAvg hN hhalf
  tfae_have 2 → 3 := by
    intro h
    refine ⟨krasnoselskiiAvg 2 T, h 2 (by norm_num), ?_⟩
    rw [krasnoselskiiAvg_krasnoselskiiAvg]
    norm_num
  tfae_finish

/-- Every $\lambda$-relaxed firmly nonexpansive operator (with $\lambda \in [0, 2]$) is
$1$-Lipschitz. -/
theorem IsRelaxedFirmlyNonexpansive.lipschitzWith_one {lam : ℝ} {T : H → H}
    (hT : IsRelaxedFirmlyNonexpansive lam T) : LipschitzWith 1 T := by
  obtain ⟨hlam, U, hU, rfl⟩ := hT
  have hiff : IsFirmlyNonexpansive U ↔
      ∀ lam ∈ Set.Icc (0 : ℝ) 2, LipschitzWith 1 (krasnoselskiiAvg lam U) :=
    (isFirmlyNonexpansive_tfae_krasnoselskiiAvg U).out 1 2
  exact hiff.mp hU lam hlam

/-- For any $\alpha \in (0, 2]$, an operator $T : H \to H$ is firmly nonexpansive if and only if
its relaxation $T_\alpha$ is $(2 - \alpha)\alpha^{-1}$-firmly nonexpansive. -/
theorem isFirmlyNonexpansive_iff_isRhoFirmlyNonexpansive_krasnoselskiiAvg
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 2) (T : H → H) :
    IsFirmlyNonexpansive T ↔ IsRhoFirmlyNonexpansive ((2 - α) / α) (krasnoselskiiAvg α T) := by
  have hα_pos : 0 < α := hα.1
  have hρ_nonneg : 0 ≤ (2 - α) / α := div_nonneg (sub_nonneg.mpr hα.2) hα_pos.le
  rw [isFirmlyNonexpansive_iff, isRhoFirmlyNonexpansive_iff]
  refine ⟨fun h ↦ ⟨hρ_nonneg, fun x y ↦ ?_⟩, fun ⟨_, h⟩ x y ↦ ?_⟩
  · have hxy := h x y
    have hdiff : (x - krasnoselskiiAvg α T x) - (y - krasnoselskiiAvg α T y) =
        α • ((x - T x) - (y - T y)) := by
      simp only [krasnoselskiiAvg_apply, sub_smul, one_smul, smul_sub]
      abel
    have hnorm_diff : ‖(x - krasnoselskiiAvg α T x) - (y - krasnoselskiiAvg α T y)‖ ^ 2 =
        α ^ 2 * ‖(x - T x) - (y - T y)‖ ^ 2 := by
      rw [hdiff, norm_smul_of_nonneg hα_pos.le, mul_pow]
    have hsub : (x - y) - (T x - T y) = (x - T x) - (y - T y) := by abel
    have hsq : ‖krasnoselskiiAvg α T x - krasnoselskiiAvg α T y‖ ^ 2 =
        (1 - α) * ‖x - y‖ ^ 2 + α * ‖T x - T y‖ ^ 2 -
          α * (1 - α) * ‖(x - T x) - (y - T y)‖ ^ 2 := by
      rw [norm_krasnoselskiiAvg_sub_sq, hsub]
    have hcoeff : ((2 - α) / α) * (α ^ 2 * ‖(x - T x) - (y - T y)‖ ^ 2) =
        α * (2 - α) * ‖(x - T x) - (y - T y)‖ ^ 2 := by
      field_simp [hα_pos.ne']
    rw [hsq, hnorm_diff, hcoeff]
    have hmul : α * (‖T x - T y‖ ^ 2 + ‖(x - T x) - (y - T y)‖ ^ 2) ≤ α * ‖x - y‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hxy hα_pos.le
    linarith
  · have hxy := h x y
    have hdiff : (x - krasnoselskiiAvg α T x) - (y - krasnoselskiiAvg α T y) =
        α • ((x - T x) - (y - T y)) := by
      simp only [krasnoselskiiAvg_apply, sub_smul, one_smul, smul_sub]
      abel
    have hnorm_diff : ‖(x - krasnoselskiiAvg α T x) - (y - krasnoselskiiAvg α T y)‖ ^ 2 =
        α ^ 2 * ‖(x - T x) - (y - T y)‖ ^ 2 := by
      rw [hdiff, norm_smul_of_nonneg hα_pos.le, mul_pow]
    have hsub : (x - y) - (T x - T y) = (x - T x) - (y - T y) := by abel
    have hsq : ‖krasnoselskiiAvg α T x - krasnoselskiiAvg α T y‖ ^ 2 =
        (1 - α) * ‖x - y‖ ^ 2 + α * ‖T x - T y‖ ^ 2 -
          α * (1 - α) * ‖(x - T x) - (y - T y)‖ ^ 2 := by
      rw [norm_krasnoselskiiAvg_sub_sq, hsub]
    have hcoeff : ((2 - α) / α) * (α ^ 2 * ‖(x - T x) - (y - T y)‖ ^ 2) =
        α * (2 - α) * ‖(x - T x) - (y - T y)‖ ^ 2 := by
      field_simp [hα_pos.ne']
    rw [hsq, hnorm_diff, hcoeff] at hxy
    have hmul : α * (‖T x - T y‖ ^ 2 + ‖(x - T x) - (y - T y)‖ ^ 2) ≤ α * ‖x - y‖ ^ 2 := by
      linarith
    exact le_of_mul_le_mul_left hmul hα_pos

/-- For any $\rho \ge 0$ and $U : H \to H$, $U$ is $\rho$-firmly nonexpansive if and only if
$U_{\frac{1 + \rho}{2}}$ is firmly nonexpansive. -/
theorem isRhoFirmlyNonexpansive_iff_isFirmlyNonexpansive_krasnoselskiiAvg
    {ρ : ℝ} (hρ : 0 ≤ ρ) (U : H → H) :
    IsRhoFirmlyNonexpansive ρ U ↔ IsFirmlyNonexpansive (krasnoselskiiAvg ((1 + ρ) / 2) U) := by
  have h1ρ : 0 < 1 + ρ := by linarith
  have hα : 2 / (1 + ρ) ∈ Set.Ioc (0 : ℝ) 2 :=
    ⟨div_pos two_pos h1ρ, div_le_self zero_le_two (by linarith)⟩
  have hU : krasnoselskiiAvg (2 / (1 + ρ)) (krasnoselskiiAvg ((1 + ρ) / 2) U) = U := by
    rw [krasnoselskiiAvg_krasnoselskiiAvg]
    have hmul : (2 / (1 + ρ)) * ((1 + ρ) / 2) = 1 := by
      field_simp [h1ρ.ne']
    rw [hmul, krasnoselskiiAvg_one]
  have hρ_eq : (2 - 2 / (1 + ρ)) / (2 / (1 + ρ)) = ρ := by
    field_simp [h1ρ.ne']
    ring
  have hiff :=
    (isFirmlyNonexpansive_iff_isRhoFirmlyNonexpansive_krasnoselskiiAvg hα
      (krasnoselskiiAvg ((1 + ρ) / 2) U)).symm
  rwa [hU, hρ_eq] at hiff

/-- An operator $U : H \to H$ is $1$-Lipschitz if and only if $\frac{1}{2}(\mathrm{Id} + U)$ is
firmly nonexpansive. -/
theorem lipschitzWith_one_iff_isFirmlyNonexpansive_half (U : H → H) :
    LipschitzWith 1 U ↔ IsFirmlyNonexpansive (krasnoselskiiAvg (1 / 2) U) := by
  have h0 : IsRhoFirmlyNonexpansive 0 U ↔ LipschitzWith 1 U := by
    rw [isRhoFirmlyNonexpansive_iff, lipschitzWith_iff_dist_le_mul]
    simp only [le_refl, zero_mul, sub_zero, true_and, NNReal.coe_one, one_mul, dist_eq_norm]
    refine forall₂_congr fun x y ↦ ?_
    constructor
    · intro h
      have habs := sq_le_sq.mp h
      rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs
    · intro h
      exact pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [← h0]
  simpa using isRhoFirmlyNonexpansive_iff_isFirmlyNonexpansive_krasnoselskiiAvg (H := H)
    le_rfl U

end FirmlyNonexpansiveCharacterizations

section RhoFirmlyNonexpansiveProps

/-- Every $\rho$-firmly nonexpansive operator is $\rho$-strongly quasi-nonexpansive. -/
theorem IsRhoFirmlyNonexpansive.isStronglyQuasiNonexpansive {H : Type*}
    [SeminormedAddCommGroup H] {ρ : ℝ} {T : H → H} (hT : IsRhoFirmlyNonexpansive ρ T) :
    MonotoneOperator.IsStronglyQuasiNonexpansive ρ T := by
  intro x y hy
  have hxy := hT.2 x y
  rw [Function.mem_fixedPoints_iff.mp hy, sub_self, sub_zero] at hxy
  linarith

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Convex combinations of $r$-firmly nonexpansive operators over a finite index set are
$r$-firmly nonexpansive. -/
theorem isRhoFirmlyNonexpansive_sum_smul_finset {ι : Type*} {s : Finset ι} {ω : ι → ℝ}
    (hω : ∀ i ∈ s, 0 ≤ ω i) (hω_sum : ∑ i ∈ s, ω i = 1) {r : ℝ} (hr : 0 ≤ r)
    {U : ι → H → H} (hU : ∀ i ∈ s, IsRhoFirmlyNonexpansive r (U i)) :
    IsRhoFirmlyNonexpansive r (fun x ↦ ∑ i ∈ s, ω i • U i x) := by
  let α : ℝ := (1 + r) / 2
  have hT : ∀ i ∈ s, IsFirmlyNonexpansive (krasnoselskiiAvg α (U i)) := fun i hi ↦
    (isRhoFirmlyNonexpansive_iff_isFirmlyNonexpansive_krasnoselskiiAvg hr (U i)).mp (hU i hi)
  have hT_sum : IsFirmlyNonexpansive (fun x ↦ ∑ i ∈ s, ω i • krasnoselskiiAvg α (U i) x) :=
    MonotoneOperator.isFirmlyNonexpansive_sum_smul hω hω_sum hT
  have heq : (fun x ↦ ∑ i ∈ s, ω i • krasnoselskiiAvg α (U i) x) =
      krasnoselskiiAvg α (fun x ↦ ∑ i ∈ s, ω i • U i x) := by
    funext x
    calc ∑ i ∈ s, ω i • krasnoselskiiAvg α (U i) x
        = ∑ i ∈ s, (ω i • ((1 - α) • x) + ω i • (α • U i x)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [krasnoselskiiAvg_apply, smul_add]
      _ = (∑ i ∈ s, ω i • ((1 - α) • x)) + ∑ i ∈ s, ω i • (α • U i x) :=
            Finset.sum_add_distrib
      _ = (1 - α) • x + α • ∑ i ∈ s, ω i • U i x := by
            congr 1
            · rw [← Finset.sum_smul, hω_sum, one_smul]
            · rw [Finset.smul_sum]
              exact Finset.sum_congr rfl fun i _ ↦ smul_comm (ω i) α (U i x)
      _ = krasnoselskiiAvg α (fun x ↦ ∑ i ∈ s, ω i • U i x) x := rfl
  rw [heq] at hT_sum
  exact (isRhoFirmlyNonexpansive_iff_isFirmlyNonexpansive_krasnoselskiiAvg hr _).mpr hT_sum

/-- Convex combinations of $\rho_i$-firmly nonexpansive operators ($0 < m$) are
$(\min_i \rho_i)$-firmly nonexpansive. -/
theorem isRhoFirmlyNonexpansive_sum_smul {m : ℕ} (hm : 0 < m) {ρ : Fin m → ℝ}
    {U : Fin m → H → H} (hU : ∀ i, IsRhoFirmlyNonexpansive (ρ i) (U i))
    {ω : Fin m → ℝ} (hω : ∀ i, 0 ≤ ω i) (hω_sum : ∑ i, ω i = 1) :
    IsRhoFirmlyNonexpansive (Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ ρ)
      (fun x ↦ ∑ i, ω i • U i x) := by
  let hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let r : ℝ := Finset.univ.inf' hne ρ
  have hr0 : 0 ≤ r := Finset.le_inf' hne ρ fun i _ ↦ (hU i).1
  have hUr : ∀ i ∈ (Finset.univ : Finset (Fin m)), IsRhoFirmlyNonexpansive r (U i) :=
    fun i _ ↦ (hU i).mono hr0 (Finset.inf'_le ρ (Finset.mem_univ i))
  exact isRhoFirmlyNonexpansive_sum_smul_finset (fun i _ ↦ hω i) hω_sum hr0 hUr

private lemma isRhoFirmlyNonexpansive_comp {ρ₁ ρ₂ : ℝ} {T₁ T₂ : H → H}
    (hT₁ : IsRhoFirmlyNonexpansive ρ₁ T₁) (hT₂ : IsRhoFirmlyNonexpansive ρ₂ T₂) :
    IsRhoFirmlyNonexpansive (ρ₁ * ρ₂ / (ρ₁ + ρ₂)) (fun x ↦ T₂ (T₁ x)) := by
  have hρ₁ : 0 ≤ ρ₁ := hT₁.1
  have hρ₂ : 0 ≤ ρ₂ := hT₂.1
  refine ⟨div_nonneg (mul_nonneg hρ₁ hρ₂) (add_nonneg hρ₁ hρ₂), fun x y ↦ ?_⟩
  let a : H := (x - T₁ x) - (y - T₁ y)
  let b : H := (T₁ x - T₂ (T₁ x)) - (T₁ y - T₂ (T₁ y))
  have hab : a + b = (x - T₂ (T₁ x)) - (y - T₂ (T₁ y)) := by
    dsimp [a, b]
    abel
  have h1 : ‖T₁ x - T₁ y‖ ^ 2 ≤ ‖x - y‖ ^ 2 - ρ₁ * ‖a‖ ^ 2 := hT₁.2 x y
  have h2 : ‖T₂ (T₁ x) - T₂ (T₁ y)‖ ^ 2 ≤ ‖T₁ x - T₁ y‖ ^ 2 - ρ₂ * ‖b‖ ^ 2 :=
    hT₂.2 (T₁ x) (T₁ y)
  have hsum : ‖T₂ (T₁ x) - T₂ (T₁ y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 - (ρ₁ * ‖a‖ ^ 2 + ρ₂ * ‖b‖ ^ 2) := by
    linarith
  have hquad : ρ₁ * ρ₂ * ‖a + b‖ ^ 2 ≤ (ρ₁ + ρ₂) * (ρ₁ * ‖a‖ ^ 2 + ρ₂ * ‖b‖ ^ 2) := by
    have hid : (ρ₁ + ρ₂) * (ρ₁ * ‖a‖ ^ 2 + ρ₂ * ‖b‖ ^ 2) - ρ₁ * ρ₂ * ‖a + b‖ ^ 2 =
        ‖ρ₁ • a - ρ₂ • b‖ ^ 2 := by
      rw [norm_add_sq_real a b, norm_sub_sq_real (ρ₁ • a) (ρ₂ • b),
        norm_smul_of_nonneg hρ₁, norm_smul_of_nonneg hρ₂,
        real_inner_smul_left, real_inner_smul_right]
      ring
    linarith [sq_nonneg ‖ρ₁ • a - ρ₂ • b‖]
  have hbound : (ρ₁ * ρ₂ / (ρ₁ + ρ₂)) * ‖a + b‖ ^ 2 ≤ ρ₁ * ‖a‖ ^ 2 + ρ₂ * ‖b‖ ^ 2 := by
    rcases eq_or_lt_of_le (add_nonneg hρ₁ hρ₂) with hzero | hpos
    · have hρ₁0 : ρ₁ = 0 := by linarith
      have hρ₂0 : ρ₂ = 0 := by linarith
      simp only [hρ₁0, hρ₂0, mul_zero, add_zero, div_zero, zero_mul, le_refl]
    · rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
      linarith
  rw [← hab]
  linarith

private lemma isRhoFirmlyNonexpansive_compFin_uniform :
    ∀ (m : ℕ), 0 < m → ∀ {r : ℝ} {U : Fin m → H → H},
      (∀ i, IsRhoFirmlyNonexpansive r (U i)) →
      IsRhoFirmlyNonexpansive (r / (m : ℝ)) (compFin U)
  | 0, hm, _, _, _ => by exact False.elim (Nat.not_lt_zero 0 hm)
  | 1, _, r, U, hU => by
      have heq : compFin U = U (Fin.last 0) := by
        funext x
        rfl
      simpa [heq] using hU (Fin.last 0)
  | n + 2, _, r, U, hU => by
      have hV : IsRhoFirmlyNonexpansive (r / ((n + 1 : ℕ) : ℝ))
          (compFin (fun i : Fin (n + 1) ↦ U i.castSucc)) :=
        isRhoFirmlyNonexpansive_compFin_uniform (n + 1) (Nat.succ_pos n) fun i ↦ hU i.castSucc
      have hlast : IsRhoFirmlyNonexpansive r (U (Fin.last (n + 1))) := hU (Fin.last (n + 1))
      have hcomp : IsRhoFirmlyNonexpansive
          ((r / ((n + 1 : ℕ) : ℝ)) * r / (r / ((n + 1 : ℕ) : ℝ) + r))
          (fun x ↦ U (Fin.last (n + 1)) (compFin (fun i ↦ U i.castSucc) x)) :=
        isRhoFirmlyNonexpansive_comp hV hlast
      have hr0 : 0 ≤ r := hlast.1
      have hcoeff : (r / ((n + 1 : ℕ) : ℝ)) * r / (r / ((n + 1 : ℕ) : ℝ) + r) =
          r / ((n + 2 : ℕ) : ℝ) := by
        rcases eq_or_lt_of_le hr0 with rfl | hr_pos
        · simp
        · have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hn2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
          have hden : r / ((n + 1 : ℕ) : ℝ) + r ≠ 0 := by positivity
          field_simp [hn1, hn2, hden]
          push_cast
          ring
      simpa only [compFin, hcoeff] using hcomp

/-- Finite compositions `compFin U` of $\rho_i$-firmly nonexpansive operators ($0 < m$) are
$((\min_i \rho_i) / m)$-firmly nonexpansive. -/
theorem isRhoFirmlyNonexpansive_compFin {m : ℕ} (hm : 0 < m) {ρ : Fin m → ℝ}
    {U : Fin m → H → H} (hU : ∀ i, IsRhoFirmlyNonexpansive (ρ i) (U i)) :
    IsRhoFirmlyNonexpansive ((Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ ρ) / (m : ℝ))
      (compFin U) := by
  let hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let r : ℝ := Finset.univ.inf' hne ρ
  have hr0 : 0 ≤ r := Finset.le_inf' hne ρ fun i _ ↦ (hU i).1
  have hUr : ∀ i, IsRhoFirmlyNonexpansive r (U i) :=
    fun i ↦ (hU i).mono hr0 (Finset.inf'_le ρ (Finset.mem_univ i))
  exact isRhoFirmlyNonexpansive_compFin_uniform m hm hUr

end RhoFirmlyNonexpansiveProps

/-! ### Metric Projection Properties -/

section MetricProjection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The metric projection `Optimization.metricProj C` onto any set `C : Set H` in a real Hilbert
space is firmly nonexpansive. -/
theorem metricProj_isFirmlyNonexpansive (C : Set H) :
    IsFirmlyNonexpansive (Optimization.metricProj C) := by
  rw [isFirmlyNonexpansive_iff_inner]
  intro x y
  rw [real_inner_comm]
  exact Optimization.norm_metricProj_sub_sq_le_inner C x y

/-- The metric projection `Optimization.metricProj C` onto any set `C : Set H` in a real Hilbert
space is a cutter. -/
theorem metricProj_isCutter (C : Set H) :
    IsCutter (Optimization.metricProj C) :=
  IsFirmlyNonexpansive.isCutter (metricProj_isFirmlyNonexpansive C)

/-- For a nonempty, closed, and convex subset $C \subseteq H$, the fixed-point set of
`Optimization.metricProj C` coincides with $C$. -/
theorem metricProj_fixedPoints_eq {C : Set H} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) :
    Function.fixedPoints (Optimization.metricProj C) = C := by
  ext x
  exact Optimization.metricProj_eq_self_iff hC_ne hC_closed hC_conv

end MetricProjection

/-! ### Strict Fejér Monotonicity, Algorithm 1, Resilience, and Coherence -/

section AlgorithmicDefinitions

/-- A sequence $x : \mathbb{N} \to H$ is *strictly Fejér monotone* with respect to $C \subseteq H$
if $\|x_{k+1} - z\| < \|x_k - z\|$ for all $z \in C$ and all $k \in \mathbb{N}$. -/
def IsStrictlyFejerMonotone {H : Type*} [SeminormedAddCommGroup H]
    (C : Set H) (x : ℕ → H) : Prop :=
  ∀ z ∈ C, ∀ k : ℕ, ‖x (k + 1) - z‖ < ‖x k - z‖

/-- Definitional equality for `IsStrictlyFejerMonotone`. -/
theorem isStrictlyFejerMonotone_def {H : Type*} [SeminormedAddCommGroup H]
    (C : Set H) (x : ℕ → H) :
    IsStrictlyFejerMonotone C x = ∀ z ∈ C, ∀ k : ℕ, ‖x (k + 1) - z‖ < ‖x k - z‖ :=
  rfl

/-- Characterization of `IsStrictlyFejerMonotone`. -/
@[simp, grind =]
theorem isStrictlyFejerMonotone_iff {H : Type*} [SeminormedAddCommGroup H]
    {C : Set H} {x : ℕ → H} :
    IsStrictlyFejerMonotone C x ↔ ∀ z ∈ C, ∀ k : ℕ, ‖x (k + 1) - z‖ < ‖x k - z‖ :=
  Iff.rfl

/-- Every strictly Fejér monotone sequence with respect to $C$ is Fejér monotone with respect to
$C$. -/
theorem IsStrictlyFejerMonotone.isFejerMonotone {H : Type*} [SeminormedAddCommGroup H]
    {C : Set H} {x : ℕ → H} (hx : IsStrictlyFejerMonotone C x) :
    Metric.IsFejerMonotone C x := by
  rw [Metric.isFejerMonotone_iff]
  intro z hz k
  rw [dist_eq_norm, dist_eq_norm]
  exact (hx z hz k).le

/-- A sequence $x : \mathbb{N} \to H$ is generated by the relaxed iterative scheme
$x^{k+1} = x^k + \lambda_k (T_k(x^k) - x^k)$ for operators $T : \mathbb{N} \to H \to H$ and
relaxation parameters $\lambda : \mathbb{N} \to \mathbb{R}$. -/
def IsAlg1Seq {H : Type*} [AddCommGroup H] [Module ℝ H]
    (T : ℕ → H → H) (lam : ℕ → ℝ) (x : ℕ → H) : Prop :=
  ∀ k : ℕ, x (k + 1) = x k + lam k • (T k (x k) - x k)

/-- Definitional equality for `IsAlg1Seq`. -/
theorem isAlg1Seq_def {H : Type*} [AddCommGroup H] [Module ℝ H]
    (T : ℕ → H → H) (lam : ℕ → ℝ) (x : ℕ → H) :
    IsAlg1Seq T lam x = ∀ k : ℕ, x (k + 1) = x k + lam k • (T k (x k) - x k) :=
  rfl

/-- Characterization of `IsAlg1Seq`. -/
@[simp, grind =]
theorem isAlg1Seq_iff {H : Type*} [AddCommGroup H] [Module ℝ H]
    {T : ℕ → H → H} {lam : ℕ → ℝ} {x : ℕ → H} :
    IsAlg1Seq T lam x ↔ ∀ k : ℕ, x (k + 1) = x k + lam k • (T k (x k) - x k) :=
  Iff.rfl

/-- Each iterate of `IsAlg1Seq` equals the corresponding Krasnoselskii relaxation iterate
$x^{k+1} = (T_k)_{\lambda_k}(x^k)$. -/
theorem isAlg1Seq_eq_krasnoselskiiAvg {H : Type*} [AddCommGroup H] [Module ℝ H]
    {T : ℕ → H → H} {lam : ℕ → ℝ} {x : ℕ → H} (hx : IsAlg1Seq T lam x) (k : ℕ) :
    x (k + 1) = krasnoselskiiAvg (lam k) (T k) (x k) := by
  rw [hx k, krasnoselskiiAvg_apply]
  module

/-- An operator sequence $T : \mathbb{N} \to H \to H$ is *weakly bounded perturbations resilient*
with respect to $\Gamma \subseteq H$ if weak convergence to a point in $\Gamma$ of every exact
orbit $x^{k+1} = T_k(x^k)$ implies weak convergence to a point in $\Gamma$ of every perturbed
orbit $y^{k+1} = T_k(y^k + \beta_k v^k)$ with $\beta_k > 0$, $\sum_{k=0}^\infty \beta_k < \infty$,
and $\{v^k\}$ bounded. -/
def IsWeaklyBoundedPerturbationsResilient {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Γ : Set H) (T : ℕ → H → H) : Prop :=
  (∀ (x₀ : H) (x : ℕ → H), x 0 = x₀ ∧ (∀ k, x (k + 1) = T k (x k)) →
    ∃ z ∈ Γ, Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z))) →
  ∀ (y₀ : H) (β : ℕ → ℝ) (v : ℕ → H) (y : ℕ → H),
    ((∀ k, 0 < β k) ∧ Summable β) → Bornology.IsBounded (Set.range v) →
    (y 0 = y₀ ∧ ∀ k, y (k + 1) = T k (y k + β k • v k)) →
    ∃ z ∈ Γ, Tendsto (fun k ↦ toWeakSpace ℝ H (y k)) atTop (𝓝 (toWeakSpace ℝ H z))

/-- Definitional equality for `IsWeaklyBoundedPerturbationsResilient`. -/
theorem isWeaklyBoundedPerturbationsResilient_def {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (Γ : Set H) (T : ℕ → H → H) :
    IsWeaklyBoundedPerturbationsResilient Γ T =
      ((∀ (x₀ : H) (x : ℕ → H), x 0 = x₀ ∧ (∀ k, x (k + 1) = T k (x k)) →
        ∃ z ∈ Γ, Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z))) →
      ∀ (y₀ : H) (β : ℕ → ℝ) (v : ℕ → H) (y : ℕ → H),
        ((∀ k, 0 < β k) ∧ Summable β) → Bornology.IsBounded (Set.range v) →
        (y 0 = y₀ ∧ ∀ k, y (k + 1) = T k (y k + β k • v k)) →
        ∃ z ∈ Γ, Tendsto (fun k ↦ toWeakSpace ℝ H (y k)) atTop (𝓝 (toWeakSpace ℝ H z))) :=
  rfl

/-- Characterization of `IsWeaklyBoundedPerturbationsResilient`. -/
@[simp, grind =]
theorem isWeaklyBoundedPerturbationsResilient_iff {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {Γ : Set H} {T : ℕ → H → H} :
    IsWeaklyBoundedPerturbationsResilient Γ T ↔
      ((∀ (x₀ : H) (x : ℕ → H), x 0 = x₀ ∧ (∀ k, x (k + 1) = T k (x k)) →
        ∃ z ∈ Γ, Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z))) →
      ∀ (y₀ : H) (β : ℕ → ℝ) (v : ℕ → H) (y : ℕ → H),
        ((∀ k, 0 < β k) ∧ Summable β) → Bornology.IsBounded (Set.range v) →
        (y 0 = y₀ ∧ ∀ k, y (k + 1) = T k (y k + β k • v k)) →
        ∃ z ∈ Γ, Tendsto (fun k ↦ toWeakSpace ℝ H (y k)) atTop (𝓝 (toWeakSpace ℝ H z))) :=
  Iff.rfl

/-- An operator sequence $T : \mathbb{N} \to H \to H$ is *strongly bounded perturbations resilient*
with respect to $\Gamma \subseteq H$ if strong convergence to a point in $\Gamma$ of every exact
orbit $x^{k+1} = T_k(x^k)$ implies strong convergence to a point in $\Gamma$ of every perturbed
orbit $y^{k+1} = T_k(y^k + \beta_k v^k)$ with $\beta_k > 0$, $\sum_{k=0}^\infty \beta_k < \infty$,
and $\{v^k\}$ bounded. -/
def IsStronglyBoundedPerturbationsResilient {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Γ : Set H) (T : ℕ → H → H) : Prop :=
  (∀ (x₀ : H) (x : ℕ → H), x 0 = x₀ ∧ (∀ k, x (k + 1) = T k (x k)) →
    ∃ z ∈ Γ, Tendsto x atTop (𝓝 z)) →
  ∀ (y₀ : H) (β : ℕ → ℝ) (v : ℕ → H) (y : ℕ → H),
    ((∀ k, 0 < β k) ∧ Summable β) → Bornology.IsBounded (Set.range v) →
    (y 0 = y₀ ∧ ∀ k, y (k + 1) = T k (y k + β k • v k)) →
    ∃ z ∈ Γ, Tendsto y atTop (𝓝 z)

/-- Definitional equality for `IsStronglyBoundedPerturbationsResilient`. -/
theorem isStronglyBoundedPerturbationsResilient_def {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (Γ : Set H) (T : ℕ → H → H) :
    IsStronglyBoundedPerturbationsResilient Γ T =
      ((∀ (x₀ : H) (x : ℕ → H), x 0 = x₀ ∧ (∀ k, x (k + 1) = T k (x k)) →
        ∃ z ∈ Γ, Tendsto x atTop (𝓝 z)) →
      ∀ (y₀ : H) (β : ℕ → ℝ) (v : ℕ → H) (y : ℕ → H),
        ((∀ k, 0 < β k) ∧ Summable β) → Bornology.IsBounded (Set.range v) →
        (y 0 = y₀ ∧ ∀ k, y (k + 1) = T k (y k + β k • v k)) →
        ∃ z ∈ Γ, Tendsto y atTop (𝓝 z)) :=
  rfl

/-- Characterization of `IsStronglyBoundedPerturbationsResilient`. -/
@[simp, grind =]
theorem isStronglyBoundedPerturbationsResilient_iff {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {Γ : Set H} {T : ℕ → H → H} :
    IsStronglyBoundedPerturbationsResilient Γ T ↔
      ((∀ (x₀ : H) (x : ℕ → H), x 0 = x₀ ∧ (∀ k, x (k + 1) = T k (x k)) →
        ∃ z ∈ Γ, Tendsto x atTop (𝓝 z)) →
      ∀ (y₀ : H) (β : ℕ → ℝ) (v : ℕ → H) (y : ℕ → H),
        ((∀ k, 0 < β k) ∧ Summable β) → Bornology.IsBounded (Set.range v) →
        (y 0 = y₀ ∧ ∀ k, y (k + 1) = T k (y k + β k • v k)) →
        ∃ z ∈ Γ, Tendsto y atTop (𝓝 z)) :=
  Iff.rfl

/-- A sequence of operators $T : \mathbb{N} \to H \to H$ is *coherent* if for every bounded
sequence $z : \mathbb{N} \to H$ satisfying $\sum_{k=0}^\infty \|z_{k+1} - z_k\|^2 < \infty$ and
$\sum_{k=0}^\infty \|T_k(z_k) - z_k\|^2 < \infty$, every weak sequential cluster point of $z$
lies in $\bigcap_{k=0}^\infty \mathrm{Fix}(T_k)$. -/
def IsCoherent {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (T : ℕ → H → H) : Prop :=
  ∀ z : ℕ → H, Bornology.IsBounded (Set.range z) →
    Summable (fun k ↦ ‖z (k + 1) - z k‖ ^ 2) →
    Summable (fun k ↦ ‖T k (z k) - z k‖ ^ 2) →
    Optimization.weakSeqClusterSet z ⊆ ⋂ k, Function.fixedPoints (T k)

/-- Definitional equality for `IsCoherent`. -/
theorem isCoherent_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (T : ℕ → H → H) :
    IsCoherent T =
      (∀ z : ℕ → H, Bornology.IsBounded (Set.range z) →
        Summable (fun k ↦ ‖z (k + 1) - z k‖ ^ 2) →
        Summable (fun k ↦ ‖T k (z k) - z k‖ ^ 2) →
        Optimization.weakSeqClusterSet z ⊆ ⋂ k, Function.fixedPoints (T k)) :=
  rfl

/-- Characterization of `IsCoherent`. -/
@[simp, grind =]
theorem isCoherent_iff {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {T : ℕ → H → H} :
    IsCoherent T ↔
      ∀ z : ℕ → H, Bornology.IsBounded (Set.range z) →
        Summable (fun k ↦ ‖z (k + 1) - z k‖ ^ 2) →
        Summable (fun k ↦ ‖T k (z k) - z k‖ ^ 2) →
        Optimization.weakSeqClusterSet z ⊆ ⋂ k, Function.fixedPoints (T k) :=
  Iff.rfl

/-- A sequence of operators $T : \mathbb{N} \to H \to H$ is *strongly coherent* if for every
bounded sequence $z : \mathbb{N} \to H$ satisfying $z_{k+1} - z_k \to 0$ and $T_k(z_k) - z_k \to 0$,
every weak sequential cluster point of $z$ lies in $\bigcap_{k=0}^\infty \mathrm{Fix}(T_k)$. -/
def IsStronglyCoherent {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (T : ℕ → H → H) : Prop :=
  ∀ z : ℕ → H, Bornology.IsBounded (Set.range z) →
    Tendsto (fun k ↦ z (k + 1) - z k) atTop (𝓝 0) →
    Tendsto (fun k ↦ T k (z k) - z k) atTop (𝓝 0) →
    Optimization.weakSeqClusterSet z ⊆ ⋂ k, Function.fixedPoints (T k)

/-- Definitional equality for `IsStronglyCoherent`. -/
theorem isStronglyCoherent_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (T : ℕ → H → H) :
    IsStronglyCoherent T =
      (∀ z : ℕ → H, Bornology.IsBounded (Set.range z) →
        Tendsto (fun k ↦ z (k + 1) - z k) atTop (𝓝 0) →
        Tendsto (fun k ↦ T k (z k) - z k) atTop (𝓝 0) →
        Optimization.weakSeqClusterSet z ⊆ ⋂ k, Function.fixedPoints (T k)) :=
  rfl

/-- Characterization of `IsStronglyCoherent`. -/
@[simp, grind =]
theorem isStronglyCoherent_iff {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {T : ℕ → H → H} :
    IsStronglyCoherent T ↔
      ∀ z : ℕ → H, Bornology.IsBounded (Set.range z) →
        Tendsto (fun k ↦ z (k + 1) - z k) atTop (𝓝 0) →
        Tendsto (fun k ↦ T k (z k) - z k) atTop (𝓝 0) →
        Optimization.weakSeqClusterSet z ⊆ ⋂ k, Function.fixedPoints (T k) :=
  Iff.rfl

end AlgorithmicDefinitions

end Papers.arxiv_2507_00717
