module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mootta Prangprakhon, Nimit Nimana,
   "Subgradient Splitting Methods for Nonsmooth Fractional Programming with Fixed-Point
   Constraints", arXiv:2509.01151, https://arxiv.org/abs/2509.01151, DOI:
   https://doi.org/10.1007/s10915-026-03367-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.Cutter
public import PaperLib.Optimization.NonsmoothOptimization.StrongQuasiconvex

/-!
# Nonsmooth Fractional Programming with Fixed-Point Constraints: Problem Formulations

Problem formulations and operator/subdifferential preliminaries for *Subgradient Splitting Methods
for Nonsmooth Fractional Programming with Fixed-Point Constraints* (`arXiv:2509.01151`,
`PN_FSSM_submitted.tex`, Sections 1, 2, and 4):

1. **Single-ratio fractional programming over fixed-point sets**: `fractionalRatio`,
   `fractionalSolSet`, and `fractionalOptVal`, with ratio identities, continuity, optimal-value
   characterizations, and unique solvability under strong convexity.
2. **Sum-of-ratios fractional programming over common fixed-point sets**: `sumOfRatiosObj`,
   `sumDenom`, `commonFixedPoints`, `sumOfRatiosSolSet`, and `sumOfRatiosOptVal`, with continuity
   and optimal-value characterizations.
3. **Euclidean metric projections, subdifferential bounds, and Maingé's index sequence**:
   nearest-point characterization and uniqueness of `Optimization.metricProj`, the Euclidean
   operator hierarchy (`metricProj_euclidean_hierarchy`), continuity and boundedness of globally
   convex functions and their Hilbert subdifferentials, strong monotonicity of
   `Optimization.hilbertSubdiff`, and Maingé's maximum-index sequence.

## Main declarations

All declarations reside in `namespace Papers.«arxiv-2509.01151»`:

- **Single-ratio problem**: `fractionalRatio`, `fractionalRatio_def`, `fractionalRatio_apply`,
  `fractionalRatio_nonneg`, `fractionalRatio_mul_cancel`, `sub_mul_fractionalRatio_eq`,
  `inner_add_smul_sub_le_of_mem_hilbertSubdiff`, `continuousAt_fractionalRatio`,
  `continuousOn_fractionalRatio`, `fractionalSolSet`, `fractionalSolSet_def`,
  `mem_fractionalSolSet_iff`, `fractionalSolSet_subset_fixedPoints`, `fractionalOptVal`,
  `fractionalOptVal_def`, `fractionalRatio_eq_fractionalOptVal_of_mem_fractionalSolSet`,
  `bddBelow_image_fractionalRatio_of_nonempty`, `fractionalOptVal_le_of_mem_fixedPoints`,
  `fractionalOptVal_le_of_nonempty_fractionalSolSet`,
  `mem_fractionalSolSet_iff_eq_fractionalOptVal`, `existsUnique_mem_fractionalSolSet`.
- **Sum-of-ratios problem**: `sumOfRatiosObj`, `sumOfRatiosObj_def`, `sumOfRatiosObj_apply`,
  `continuousAt_sumOfRatiosObj`, `continuousOn_sumOfRatiosObj`, `sumDenom`, `sumDenom_def`,
  `sumDenom_apply`, `sumDenom_nonneg`, `sumDenom_pos`, `commonFixedPoints`,
  `commonFixedPoints_def`, `mem_commonFixedPoints_iff`, `commonFixedPoints_subset_fixedPoints`,
  `commonFixedPoints_subset_iInter_range`, `sumOfRatiosSolSet`, `sumOfRatiosSolSet_def`,
  `mem_sumOfRatiosSolSet_iff`, `sumOfRatiosSolSet_subset_commonFixedPoints`, `sumOfRatiosOptVal`,
  `sumOfRatiosOptVal_def`, `sumOfRatiosObj_eq_sumOfRatiosOptVal_of_mem_sumOfRatiosSolSet`,
  `bddBelow_image_sumOfRatiosObj_of_nonempty`, `sumOfRatiosOptVal_le_of_mem_commonFixedPoints`,
  `mem_sumOfRatiosSolSet_iff_eq_sumOfRatiosOptVal`.
- **Preliminaries**: `eq_metricProj_iff_forall_norm_sub_le`,
  `existsUnique_mem_forall_norm_sub_le`, `metricProj_euclidean_hierarchy`,
  `convexOn_univ_continuous_and_isBounded_and_hilbertSubdiff`,
  `mul_norm_sub_sq_le_inner_sub_euclidean`, `exists_maingeIndex_monotone_tendsto_and_le`,
  `exists_maingeIndex_of_forall_exists_lt_succ`, `antitoneOn_Ici_or_exists_maingeIndex`.

## Source correspondence

Anchored to `PN_FSSM_submitted.tex` (`arXiv:2509.01151`):

- Section 1, Problem (P) (`\label{main-FP}`, lines 176–192): `fractionalRatio`,
  `fractionalSolSet`, `fractionalOptVal`,
  `fractionalRatio_eq_fractionalOptVal_of_mem_fractionalSolSet`,
  `fractionalOptVal_le_of_mem_fixedPoints`, `mem_fractionalSolSet_iff_eq_fractionalOptVal`,
  `existsUnique_mem_fractionalSolSet`.
- Section 2, Preliminaries (`\label{sect-2}`, lines 284–305):
  `eq_metricProj_iff_forall_norm_sub_le`, `existsUnique_mem_forall_norm_sub_le`,
  `metricProj_euclidean_hierarchy`, together with upstream operator bridges
  `MonotoneOperator.isCutter_iff_isStronglyQuasiNonexpansive_one`,
  `MonotoneOperator.IsRhoFirmlyNonexpansive.isStronglyQuasiNonexpansive`,
  `MonotoneOperator.IsStronglyQuasiNonexpansive.isQuasiNonexpansive`,
  `MonotoneOperator.IsFirmlyNonexpansive.isCutter`, and
  `MonotoneOperator.LipschitzWith.isDemiclosedAtZero`.
- Section 2, Proposition (`\label{fact-BC17}`, lines 330–337):
  `convexOn_univ_continuous_and_isBounded_and_hilbertSubdiff`.
- Section 2, Lemma (`\label{lemma-strongconvex}`, lines 340–349):
  `mul_norm_sub_sq_le_inner_sub_euclidean`.
- Section 2, Lemma (`\label{paul}`, lines 357–366):
  `exists_maingeIndex_monotone_tendsto_and_le`, `exists_maingeIndex_of_forall_exists_lt_succ`,
  `antitoneOn_Ici_or_exists_maingeIndex`.
- Section 4, Problem (SP) (`\label{P-Incremental}`, lines 900–916) and lines 959–963:
  `sumOfRatiosObj`, `sumDenom`, `commonFixedPoints`, `sumOfRatiosSolSet`, `sumOfRatiosOptVal`.
-/

@[expose] public section

namespace Papers.arxiv_2509_01151

open Filter Optimization Set Topology
open scoped BigOperators InnerProductSpace NNReal

/-! ### 1. Single-Ratio Nonsmooth Fractional Programming over Fixed-Point Sets -/

section SingleRatioDefs
variable {H : Type*}

/-- Pointwise fractional objective $x \mapsto f(x) / g(x)$ for $f, g : H \to \mathbb{R}$. -/
noncomputable def fractionalRatio (f g : H → ℝ) (x : H) : ℝ := f x / g x
theorem fractionalRatio_def (f g : H → ℝ) : fractionalRatio f g = fun x ↦ f x / g x := rfl
@[simp, grind =] theorem fractionalRatio_apply (f g : H → ℝ) (x : H) :
    fractionalRatio f g x = f x / g x := rfl

/-- Nonnegativity of `fractionalRatio f g x` when $f(x) \ge 0$ and $g(x) \ge 0$. -/
theorem fractionalRatio_nonneg {f g : H → ℝ} {x : H} (hf : 0 ≤ f x) (hg : 0 ≤ g x) :
    0 ≤ fractionalRatio f g x := div_nonneg hf hg

/-- Clearing a nonzero denominator: $(f(x) / g(x)) \cdot g(x) = f(x)$. -/
theorem fractionalRatio_mul_cancel {f g : H → ℝ} {x : H} (hg : g x ≠ 0) :
    fractionalRatio f g x * g x = f x := div_mul_cancel₀ (f x) hg

/-- Linearized residual identity $f(z) - \theta g(z) = g(z) \cdot (f(z)/g(z) - \theta)$ for
$g(z) \ne 0$. -/
theorem sub_mul_fractionalRatio_eq {f g : H → ℝ} {z : H} (θ : ℝ) (hgz : g z ≠ 0) :
    f z - θ * g z = g z * (fractionalRatio f g z - θ) := by
  rw [fractionalRatio_apply, mul_sub, mul_div_cancel₀ _ hgz, mul_comm]

/-- Solution set $\mathcal{S} = \{x^* \in \mathrm{Fix}(T) \mid \forall z \in \mathrm{Fix}(T),\;
f(x^*)/g(x^*) \le f(z)/g(z)\}$ of single-ratio fractional programming over $\mathrm{Fix}(T)$. -/
def fractionalSolSet (T : H → H) (f g : H → ℝ) : Set H :=
  {xStar ∈ Function.fixedPoints T | IsMinOn (fractionalRatio f g) (Function.fixedPoints T) xStar}
theorem fractionalSolSet_def (T : H → H) (f g : H → ℝ) :
    fractionalSolSet T f g =
      {xStar ∈ Function.fixedPoints T |
        IsMinOn (fractionalRatio f g) (Function.fixedPoints T) xStar} := rfl

/-- Every solution in `fractionalSolSet T f g` is a fixed point of $T$. -/
theorem fractionalSolSet_subset_fixedPoints (T : H → H) (f g : H → ℝ) :
    fractionalSolSet T f g ⊆ Function.fixedPoints T := fun _ hx ↦ hx.1

/-- Optimal objective value $\theta^* = \inf_{x \in \mathrm{Fix}(T)} f(x)/g(x)$ of single-ratio
fractional programming over $\mathrm{Fix}(T)$. -/
noncomputable def fractionalOptVal (T : H → H) (f g : H → ℝ) : ℝ :=
  sInf (fractionalRatio f g '' Function.fixedPoints T)
theorem fractionalOptVal_def (T : H → H) (f g : H → ℝ) :
    fractionalOptVal T f g = sInf (fractionalRatio f g '' Function.fixedPoints T) := rfl

section SingleRatioOpt
variable {T : H → H} {f g : H → ℝ}

@[simp, grind =] theorem mem_fractionalSolSet_iff {xStar : H} :
    xStar ∈ fractionalSolSet T f g ↔
      xStar ∈ Function.fixedPoints T ∧
        IsMinOn (fractionalRatio f g) (Function.fixedPoints T) xStar := Iff.rfl

/-- At every solution $x^* \in \mathcal{S}$, the fractional objective attains `fractionalOptVal`. -/
theorem fractionalRatio_eq_fractionalOptVal_of_mem_fractionalSolSet {xStar : H}
    (hx : xStar ∈ fractionalSolSet T f g) :
    fractionalRatio f g xStar = fractionalOptVal T f g := by
  rw [fractionalOptVal_def]; symm
  refine IsLeast.csInf_eq ⟨⟨xStar, hx.1, rfl⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩; exact hx.2 hz

/-- Whenever `fractionalSolSet T f g` is nonempty, `fractionalRatio f g '' Function.fixedPoints T`
is bounded below. -/
theorem bddBelow_image_fractionalRatio_of_nonempty (hsol : (fractionalSolSet T f g).Nonempty) :
    BddBelow (fractionalRatio f g '' Function.fixedPoints T) := by
  obtain ⟨xStar, hx⟩ := hsol
  refine ⟨fractionalRatio f g xStar, ?_⟩
  rintro _ ⟨z, hz, rfl⟩; exact hx.2 hz

/-- When the fractional objective is bounded below on $\mathrm{Fix}(T)$, `fractionalOptVal T f g`
bounds `fractionalRatio f g z` from below at every fixed point $z \in \mathrm{Fix}(T)$. -/
theorem fractionalOptVal_le_of_mem_fixedPoints {z : H}
    (hbdd : BddBelow (fractionalRatio f g '' Function.fixedPoints T))
    (hz : z ∈ Function.fixedPoints T) :
    fractionalOptVal T f g ≤ fractionalRatio f g z := by
  rw [fractionalOptVal_def]; exact csInf_le hbdd ⟨z, hz, rfl⟩

/-- When `fractionalSolSet T f g` is nonempty, `fractionalOptVal T f g ≤ fractionalRatio f g z` for
every $z \in \mathrm{Fix}(T)$. -/
theorem fractionalOptVal_le_of_nonempty_fractionalSolSet {z : H}
    (hsol : (fractionalSolSet T f g).Nonempty) (hz : z ∈ Function.fixedPoints T) :
    fractionalOptVal T f g ≤ fractionalRatio f g z :=
  fractionalOptVal_le_of_mem_fixedPoints (bddBelow_image_fractionalRatio_of_nonempty hsol) hz

/-- When `fractionalSolSet T f g` is nonempty, $x^* \in \mathrm{fractionalSolSet}(T, f, g)$ if and
only if $x^* \in \mathrm{Fix}(T)$ and `fractionalRatio f g xStar = fractionalOptVal T f g`. -/
theorem mem_fractionalSolSet_iff_eq_fractionalOptVal {xStar : H}
    (hsol : (fractionalSolSet T f g).Nonempty) :
    xStar ∈ fractionalSolSet T f g ↔
      xStar ∈ Function.fixedPoints T ∧ fractionalRatio f g xStar = fractionalOptVal T f g := by
  refine ⟨fun hx ↦ ⟨hx.1, fractionalRatio_eq_fractionalOptVal_of_mem_fractionalSolSet hx⟩, ?_⟩
  rintro ⟨hx_fix, hx_eq⟩
  refine ⟨hx_fix, fun z hz ↦ ?_⟩
  change fractionalRatio f g xStar ≤ fractionalRatio f g z
  rw [hx_eq]
  exact fractionalOptVal_le_of_nonempty_fractionalSolSet hsol hz

end SingleRatioOpt
end SingleRatioDefs

section SingleRatioTopology
variable {H : Type*} [TopologicalSpace H]

/-- Continuity of `fractionalRatio f g` at $x$ when $f$ and $g$ are continuous at $x$ and
$g(x) \ne 0$. -/
theorem continuousAt_fractionalRatio {f g : H → ℝ} {x : H}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) (hgx : g x ≠ 0) :
    ContinuousAt (fractionalRatio f g) x := by
  rw [fractionalRatio_def]; exact hf.div hg hgx

/-- Continuity of `fractionalRatio f g` on $s$ when $f$ and $g$ are continuous on $s$ and $g$ never
vanishes on $s$. -/
theorem continuousOn_fractionalRatio {f g : H → ℝ} {s : Set H}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) (hgs : ∀ x ∈ s, g x ≠ 0) :
    ContinuousOn (fractionalRatio f g) s := by
  rw [fractionalRatio_def]; exact hf.div hg hgs

end SingleRatioTopology

section SingleRatioSubdiffAndExistence

/-- Combined Hilbert subgradient inequality for convex-over-concave fractional splitting: if
$df \in \partial f(x)$, $dh \in \partial(-g)(x)$, $\theta = f(x)/g(x) \ge 0$, $g(x) \ne 0$, and
$g(z) \ne 0$, then
$\langle df + \theta \cdot dh, z - x \rangle \le g(z) \cdot (f(z)/g(z) - f(x)/g(x))$. -/
theorem inner_add_smul_sub_le_of_mem_hilbertSubdiff {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f g : H → ℝ} {x z df dh : H}
    (hdf : df ∈ hilbertSubdiff f x) (hdh : dh ∈ hilbertSubdiff (-g) x)
    (hθ : 0 ≤ fractionalRatio f g x) (hgx : g x ≠ 0) (hgz : g z ≠ 0) :
    ⟪df + fractionalRatio f g x • dh, z - x⟫_ℝ ≤
      g z * (fractionalRatio f g z - fractionalRatio f g x) := by
  have hdf_le : ⟪df, z - x⟫_ℝ ≤ f z - f x := by linarith [mem_hilbertSubdiff_iff.mp hdf z]
  have hdh_le : ⟪dh, z - x⟫_ℝ ≤ g x - g z := by
    have h := mem_hilbertSubdiff_iff.mp hdh z
    simp only [Pi.neg_apply] at h; linarith
  have hmul : fractionalRatio f g x * ⟪dh, z - x⟫_ℝ ≤ fractionalRatio f g x * (g x - g z) :=
    mul_le_mul_of_nonneg_left hdh_le hθ
  have hcancel : fractionalRatio f g x * g x = f x := fractionalRatio_mul_cancel hgx
  have hlin := sub_mul_fractionalRatio_eq (f := f) (g := g) (fractionalRatio f g x) hgz
  rw [inner_add_left, real_inner_smul_left]; linarith

/-- Existence and uniqueness of the global solution in `fractionalSolSet T f g` on a
finite-dimensional real inner product space when $T$ is $\rho$-strongly quasi-nonexpansive
($\rho \ge 0$) and demiclosed at zero with $\mathrm{Fix}(T) \ne \emptyset$, $f$ is globally
$\sigma$-strongly convex ($\sigma > 0$) and nonnegative on $\mathrm{im}(T)$, and $g$ is globally
concave with $0 < g(x) \le M$ on $\mathrm{im}(T)$. -/
theorem existsUnique_mem_fractionalSolSet {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {T : H → H} {f g : H → ℝ} {ρ σ M : ℝ}
    (hfix : (Function.fixedPoints T).Nonempty)
    (hT_sqne : MonotoneOperator.IsStronglyQuasiNonexpansive ρ T) (hρ : 0 ≤ ρ)
    (hT_demi : MonotoneOperator.IsDemiclosedAtZero T)
    (hf : StrongConvexOn Set.univ σ f) (hσ : 0 < σ)
    (hf_nonneg : ∀ x ∈ Set.range T, 0 ≤ f x)
    (hg : ConcaveOn ℝ Set.univ g)
    (hg_pos : ∀ x ∈ Set.range T, 0 < g x) (hg_le : ∀ x ∈ Set.range T, g x ≤ M) :
    ∃! xStar, xStar ∈ fractionalSolSet T f g := by
  have hsub_range : Function.fixedPoints T ⊆ Set.range T :=
    fun x hx ↦ ⟨x, Function.mem_fixedPoints_iff.mp hx⟩
  have hK_conv : Convex ℝ (Function.fixedPoints T) := hT_sqne.convex_fixedPoints hρ
  have hK_closed : IsClosed (Function.fixedPoints T) := hT_demi.isClosed_fixedPoints
  have hf_K : StrongConvexOn (Function.fixedPoints T) σ f :=
    ⟨hK_conv, fun _ _ _ _ _ _ ha hb hab ↦ hf.2 (mem_univ _) (mem_univ _) ha hb hab⟩
  have hf_univ : ConvexOn ℝ Set.univ f := hf.convexOn (fun _ ↦ by positivity)
  have hg_K : ConcaveOn ℝ (Function.fixedPoints T) g := hg.subset (subset_univ _) hK_conv
  have hf_cont : ContinuousOn f (Function.fixedPoints T) :=
    (ConvexOn.continuous_of_univ hf_univ).continuousOn
  have hg_cont : ContinuousOn g (Function.fixedPoints T) :=
    (ConcaveOn.continuous_of_univ hg).continuousOn
  simpa only [mem_fractionalSolSet_iff, fractionalRatio_def] using
    NonsmoothOptimization.existsUnique_isMinOn_div_of_strongConvexOn_concaveOn hfix hK_closed hf_K
      hσ hf_cont (fun x hx ↦ hf_nonneg x (hsub_range hx)) hg_K hg_cont
      (fun x hx ↦ hg_pos x (hsub_range hx)) (fun x hx ↦ hg_le x (hsub_range hx))

end SingleRatioSubdiffAndExistence

/-! ### 2. Sum-of-Ratios Fractional Programming over Common Fixed-Point Sets -/

section SumOfRatiosDefs
variable {H : Type*} {m : ℕ}

/-- Finite-sum fractional objective $F(x) = \sum_{i \in \mathrm{Fin}\, m} f_i(x) / g_i(x)$. -/
noncomputable def sumOfRatiosObj (f g : Fin m → H → ℝ) (x : H) : ℝ :=
  ∑ i : Fin m, fractionalRatio (f i) (g i) x
theorem sumOfRatiosObj_def (f g : Fin m → H → ℝ) :
    sumOfRatiosObj f g = fun x ↦ ∑ i : Fin m, fractionalRatio (f i) (g i) x := rfl
@[simp, grind =] theorem sumOfRatiosObj_apply (f g : Fin m → H → ℝ) (x : H) :
    sumOfRatiosObj f g x = ∑ i : Fin m, fractionalRatio (f i) (g i) x := rfl

/-- Finite sum $g(x) = \sum_{i \in \mathrm{Fin}\, m} g_i(x)$ of the component denominators. -/
noncomputable def sumDenom (g : Fin m → H → ℝ) (x : H) : ℝ := ∑ i : Fin m, g i x
theorem sumDenom_def (g : Fin m → H → ℝ) : sumDenom g = fun x ↦ ∑ i : Fin m, g i x := rfl
@[simp, grind =] theorem sumDenom_apply (g : Fin m → H → ℝ) (x : H) :
    sumDenom g x = ∑ i : Fin m, g i x := rfl

/-- Nonnegativity of `sumDenom g x` when $g_i(x) \ge 0$ for every component $i$. -/
theorem sumDenom_nonneg {g : Fin m → H → ℝ} {x : H} (hg : ∀ i : Fin m, 0 ≤ g i x) :
    0 ≤ sumDenom g x := Finset.sum_nonneg fun i _ ↦ hg i
/-- Strict positivity of `sumDenom g x` when $m > 0$ and $g_i(x) > 0$ for every component $i$. -/
theorem sumDenom_pos (hm : 0 < m) {g : Fin m → H → ℝ} {x : H} (hg : ∀ i : Fin m, 0 < g i x) :
    0 < sumDenom g x := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact Finset.sum_pos (fun i _ ↦ hg i) Finset.univ_nonempty

/-- Common fixed-point set $\bigcap_{i \in \mathrm{Fin}\, m} \mathrm{Fix}(T_i)$ of a finite family
of operators $T_i : H \to H$. -/
def commonFixedPoints (T : Fin m → H → H) : Set H := ⋂ i : Fin m, Function.fixedPoints (T i)
theorem commonFixedPoints_def (T : Fin m → H → H) :
    commonFixedPoints T = ⋂ i : Fin m, Function.fixedPoints (T i) := rfl
@[simp, grind =] theorem mem_commonFixedPoints_iff {T : Fin m → H → H} {x : H} :
    x ∈ commonFixedPoints T ↔ ∀ i : Fin m, x ∈ Function.fixedPoints (T i) := Set.mem_iInter
/-- `commonFixedPoints T` is contained in each individual fixed-point set $\mathrm{Fix}(T_i)$. -/
theorem commonFixedPoints_subset_fixedPoints (T : Fin m → H → H) (i : Fin m) :
    commonFixedPoints T ⊆ Function.fixedPoints (T i) := Set.iInter_subset _ i
/-- Every common fixed point belongs to $\bigcap_{i \in \mathrm{Fin}\, m} \mathrm{im}(T_i)$. -/
theorem commonFixedPoints_subset_iInter_range (T : Fin m → H → H) :
    commonFixedPoints T ⊆ ⋂ i : Fin m, Set.range (T i) :=
  fun x hx ↦ Set.mem_iInter.mpr fun i ↦
    ⟨x, Function.mem_fixedPoints_iff.mp (mem_commonFixedPoints_iff.mp hx i)⟩

/-- Solution set $\mathcal{Z} = \{x^* \in \bigcap_i \mathrm{Fix}(T_i) \mid
\forall z \in \bigcap_i \mathrm{Fix}(T_i),\; F(x^*) \le F(z)\}$ of sum-of-ratios fractional
programming over the common fixed-point set. -/
def sumOfRatiosSolSet (T : Fin m → H → H) (f g : Fin m → H → ℝ) : Set H :=
  {xStar ∈ commonFixedPoints T | IsMinOn (sumOfRatiosObj f g) (commonFixedPoints T) xStar}
theorem sumOfRatiosSolSet_def (T : Fin m → H → H) (f g : Fin m → H → ℝ) :
    sumOfRatiosSolSet T f g =
      {xStar ∈ commonFixedPoints T |
        IsMinOn (sumOfRatiosObj f g) (commonFixedPoints T) xStar} := rfl
/-- Every solution in `sumOfRatiosSolSet T f g` lies in `commonFixedPoints T`. -/
theorem sumOfRatiosSolSet_subset_commonFixedPoints (T : Fin m → H → H) (f g : Fin m → H → ℝ) :
    sumOfRatiosSolSet T f g ⊆ commonFixedPoints T := fun _ hx ↦ hx.1

/-- Optimal value $\theta^* = \inf_{x \in \bigcap_i \mathrm{Fix}(T_i)} \sum_i f_i(x)/g_i(x)$ of the
sum-of-ratios fractional programming problem. -/
noncomputable def sumOfRatiosOptVal (T : Fin m → H → H) (f g : Fin m → H → ℝ) : ℝ :=
  sInf (sumOfRatiosObj f g '' commonFixedPoints T)
theorem sumOfRatiosOptVal_def (T : Fin m → H → H) (f g : Fin m → H → ℝ) :
    sumOfRatiosOptVal T f g = sInf (sumOfRatiosObj f g '' commonFixedPoints T) := rfl

section SumOfRatiosOpt
variable {T : Fin m → H → H} {f g : Fin m → H → ℝ}

@[simp, grind =] theorem mem_sumOfRatiosSolSet_iff {xStar : H} :
    xStar ∈ sumOfRatiosSolSet T f g ↔
      xStar ∈ commonFixedPoints T ∧
        IsMinOn (sumOfRatiosObj f g) (commonFixedPoints T) xStar := Iff.rfl

/-- At every solution $x^* \in \mathcal{Z}$, `sumOfRatiosObj f g xStar` equals
`sumOfRatiosOptVal T f g`. -/
theorem sumOfRatiosObj_eq_sumOfRatiosOptVal_of_mem_sumOfRatiosSolSet {xStar : H}
    (hx : xStar ∈ sumOfRatiosSolSet T f g) :
    sumOfRatiosObj f g xStar = sumOfRatiosOptVal T f g := by
  rw [sumOfRatiosOptVal_def]; symm
  refine IsLeast.csInf_eq ⟨⟨xStar, hx.1, rfl⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩; exact hx.2 hz

/-- Whenever `sumOfRatiosSolSet T f g` is nonempty, `sumOfRatiosObj f g '' commonFixedPoints T` is
bounded below. -/
theorem bddBelow_image_sumOfRatiosObj_of_nonempty (hsol : (sumOfRatiosSolSet T f g).Nonempty) :
    BddBelow (sumOfRatiosObj f g '' commonFixedPoints T) := by
  obtain ⟨xStar, hx⟩ := hsol
  refine ⟨sumOfRatiosObj f g xStar, ?_⟩
  rintro _ ⟨z, hz, rfl⟩; exact hx.2 hz

/-- When `sumOfRatiosObj f g` is bounded below on `commonFixedPoints T`,
`sumOfRatiosOptVal T f g ≤ sumOfRatiosObj f g z` for every $z \in \mathrm{commonFixedPoints}(T)$. -/
theorem sumOfRatiosOptVal_le_of_mem_commonFixedPoints {z : H}
    (hbdd : BddBelow (sumOfRatiosObj f g '' commonFixedPoints T)) (hz : z ∈ commonFixedPoints T) :
    sumOfRatiosOptVal T f g ≤ sumOfRatiosObj f g z := by
  rw [sumOfRatiosOptVal_def]; exact csInf_le hbdd ⟨z, hz, rfl⟩

/-- When `sumOfRatiosSolSet T f g` is nonempty, $x^* \in \mathrm{sumOfRatiosSolSet}(T, f, g)$ if and
only if $x^* \in \mathrm{commonFixedPoints}(T)$ and
`sumOfRatiosObj f g xStar = sumOfRatiosOptVal T f g`. -/
theorem mem_sumOfRatiosSolSet_iff_eq_sumOfRatiosOptVal {xStar : H}
    (hsol : (sumOfRatiosSolSet T f g).Nonempty) :
    xStar ∈ sumOfRatiosSolSet T f g ↔
      xStar ∈ commonFixedPoints T ∧ sumOfRatiosObj f g xStar = sumOfRatiosOptVal T f g := by
  refine ⟨fun hx ↦ ⟨hx.1, sumOfRatiosObj_eq_sumOfRatiosOptVal_of_mem_sumOfRatiosSolSet hx⟩, ?_⟩
  rintro ⟨hx_fix, hx_eq⟩
  refine ⟨hx_fix, fun z hz ↦ ?_⟩
  change sumOfRatiosObj f g xStar ≤ sumOfRatiosObj f g z
  rw [hx_eq]
  exact sumOfRatiosOptVal_le_of_mem_commonFixedPoints
    (bddBelow_image_sumOfRatiosObj_of_nonempty hsol) hz

end SumOfRatiosOpt
end SumOfRatiosDefs

section SumOfRatiosTopology
variable {H : Type*} [TopologicalSpace H] {m : ℕ}

/-- Continuity of `sumOfRatiosObj f g` at $x$ when every $f_i$ and $g_i$ is continuous at $x$ and
$g_i(x) \ne 0$ for all $i$. -/
theorem continuousAt_sumOfRatiosObj {f g : Fin m → H → ℝ} {x : H}
    (hf : ∀ i : Fin m, ContinuousAt (f i) x) (hg : ∀ i : Fin m, ContinuousAt (g i) x)
    (hgx : ∀ i : Fin m, g i x ≠ 0) :
    ContinuousAt (sumOfRatiosObj f g) x := by
  rw [sumOfRatiosObj_def]; classical
  exact Finset.univ.induction_on (by simpa using continuousAt_const) fun i s hi ih ↦
    ((continuousAt_fractionalRatio (hf i) (hg i) (hgx i)).add ih).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ Finset.sum_insert hi)

/-- Continuity of `sumOfRatiosObj f g` on $s$ when every $f_i$ and $g_i$ is continuous on $s$ and
$g_i(x) \ne 0$ for all $i$ and $x \in s$. -/
theorem continuousOn_sumOfRatiosObj {f g : Fin m → H → ℝ} {s : Set H}
    (hf : ∀ i : Fin m, ContinuousOn (f i) s) (hg : ∀ i : Fin m, ContinuousOn (g i) s)
    (hgs : ∀ i : Fin m, ∀ x ∈ s, g i x ≠ 0) :
    ContinuousOn (sumOfRatiosObj f g) s := by
  rw [sumOfRatiosObj_def]; classical
  exact Finset.univ.induction_on (by simpa using continuousOn_const) fun i t hi ih ↦
    ((continuousOn_fractionalRatio (hf i) (hg i) (hgs i)).add ih).congr
      fun _ _ ↦ Finset.sum_insert hi

end SumOfRatiosTopology

/-! ### 3. Metric Projections, Subdifferential Bounds, and Maingé's Maximum-Index Sequence -/

section MetricProjPreliminaries
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Nearest-point distance characterization of `metricProj C x` for a nonempty closed convex subset
$C \subseteq H$ of a real Hilbert space: $y = P_C(x)$ if and only if $y \in C$ and
$\|y - x\| \le \|z - x\|$ for every $z \in C$. -/
theorem eq_metricProj_iff_forall_norm_sub_le {C : Set H} (hne : C.Nonempty) (hclosed : IsClosed C)
    (hconv : Convex ℝ C) {x y : H} :
    y = metricProj C x ↔ y ∈ C ∧ ∀ z ∈ C, ‖y - x‖ ≤ ‖z - x‖ := by
  refine ⟨?_, fun ⟨hy, hmin⟩ ↦ ?_⟩
  · rintro rfl
    refine ⟨metricProj_mem hne hclosed hconv x, fun z hz ↦ ?_⟩
    set p := metricProj C x
    have hvi : ⟪x - p, z - p⟫_ℝ ≤ 0 := inner_sub_metricProj_le_zero hne hclosed hconv x hz
    have hsq : ‖z - x‖ ^ 2 = ‖z - p‖ ^ 2 - 2 * ⟪z - p, x - p⟫_ℝ + ‖x - p‖ ^ 2 := by
      rw [show z - x = (z - p) - (x - p) by abel, norm_sub_sq_real]
    rw [real_inner_comm (x - p) (z - p), norm_sub_rev x p] at hsq
    have habs := sq_le_sq.mp (show ‖p - x‖ ^ 2 ≤ ‖z - x‖ ^ 2 by nlinarith [sq_nonneg ‖z - p‖])
    rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs
  · set p := metricProj C x
    have hle : ‖y - x‖ ^ 2 ≤ ‖p - x‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hmin p (metricProj_mem hne hclosed hconv x)) 2
    have hvi : ⟪x - p, y - p⟫_ℝ ≤ 0 := inner_sub_metricProj_le_zero hne hclosed hconv x hy
    have hsq : ‖y - x‖ ^ 2 = ‖y - p‖ ^ 2 - 2 * ⟪y - p, x - p⟫_ℝ + ‖x - p‖ ^ 2 := by
      rw [show y - x = (y - p) - (x - p) by abel, norm_sub_sq_real]
    rw [real_inner_comm (x - p) (y - p), norm_sub_rev x p] at hsq
    have hzero : ‖y - p‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))

/-- Existence and uniqueness of the metric projection onto a nonempty closed convex subset
$C \subseteq H$ characterized by minimum distance $\|y - x\| \le \|z - x\|$ over all $z \in C$. -/
theorem existsUnique_mem_forall_norm_sub_le {C : Set H} (hne : C.Nonempty) (hclosed : IsClosed C)
    (hconv : Convex ℝ C) (x : H) :
    ∃! y, y ∈ C ∧ ∀ z ∈ C, ‖y - x‖ ≤ ‖z - x‖ :=
  ⟨metricProj C x, (eq_metricProj_iff_forall_norm_sub_le hne hclosed hconv).mp rfl,
    fun _ hy ↦ (eq_metricProj_iff_forall_norm_sub_le hne hclosed hconv).mpr hy⟩

end MetricProjPreliminaries

section EuclideanPreliminaries

/-- Bundled operator hierarchy of the Euclidean metric projection `metricProj C` onto a nonempty
closed convex subset $C \subseteq \mathbb{R}^k$: unique nearest-point existence, minimum-distance
characterization, firm nonexpansiveness, cutter property, $1$-Lipschitz nonexpansiveness,
$1$-strong quasi-nonexpansiveness, demiclosedness at zero, $\mathrm{Fix}(P_C) = C$, and
$\mathrm{im}(P_C) = C$. -/
theorem metricProj_euclidean_hierarchy {k : ℕ} {C : Set (EuclideanSpace ℝ (Fin k))}
    (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C) :
    (∀ x : EuclideanSpace ℝ (Fin k), ∃! y, y ∈ C ∧ ∀ z ∈ C, ‖y - x‖ ≤ ‖z - x‖) ∧
      (∀ x y : EuclideanSpace ℝ (Fin k),
        y = metricProj C x ↔ y ∈ C ∧ ∀ z ∈ C, ‖y - x‖ ≤ ‖z - x‖) ∧
      IsFirmlyNonexpansive (metricProj C) ∧
      MonotoneOperator.IsCutter (metricProj C) ∧
      LipschitzWith 1 (metricProj C) ∧
      MonotoneOperator.IsStronglyQuasiNonexpansive 1 (metricProj C) ∧
      MonotoneOperator.IsDemiclosedAtZero (metricProj C) ∧
      Function.fixedPoints (metricProj C) = C ∧
      Set.range (metricProj C) = C :=
  ⟨existsUnique_mem_forall_norm_sub_le hne hclosed hconv,
    fun _ _ ↦ eq_metricProj_iff_forall_norm_sub_le hne hclosed hconv,
    MonotoneOperator.isFirmlyNonexpansive_metricProj C,
    MonotoneOperator.isCutter_metricProj C,
    lipschitzWith_one_metricProj C,
    MonotoneOperator.isStronglyQuasiNonexpansive_one_metricProj C,
    (lipschitzWith_one_metricProj C).isDemiclosedAtZero,
    MonotoneOperator.fixedPoints_metricProj_eq hne hclosed hconv,
    MonotoneOperator.range_metricProj_eq hne hclosed hconv⟩

/-- Every globally convex function $f : \mathbb{R}^k \to \mathbb{R}$ on Euclidean space is
continuous everywhere, maps bounded sets to bounded sets, and has bounded Hilbert subdifferential
images $\bigcup_{x \in B} \partial f(x)$ over every bounded subset $B \subseteq \mathbb{R}^k$. -/
theorem convexOn_univ_continuous_and_isBounded_and_hilbertSubdiff {k : ℕ}
    {f : EuclideanSpace ℝ (Fin k) → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    Continuous f ∧
      (∀ B : Set (EuclideanSpace ℝ (Fin k)),
        Bornology.IsBounded B → Bornology.IsBounded (f '' B)) ∧
      (∀ B : Set (EuclideanSpace ℝ (Fin k)),
        Bornology.IsBounded B → Bornology.IsBounded (⋃ x ∈ B, hilbertSubdiff f x)) :=
  ⟨ConvexOn.continuous_of_univ hf,
    fun _ hB ↦ ConvexOn.isBounded_image_of_isBounded hf hB,
    fun _ hB ↦ ConvexOn.isBounded_biUnion_hilbertSubdiff_of_isBounded hf hB⟩

/-- Strong monotonicity of the Hilbert subdifferential on $\mathbb{R}^k$: for any globally
$\sigma$-strongly convex function $f : \mathbb{R}^k \to \mathbb{R}$ and subgradients
$v_x \in \partial f(x)$ and $v_y \in \partial f(y)$,
$\sigma \|x - y\|^2 \le \langle v_x - v_y, x - y \rangle$. -/
theorem mul_norm_sub_sq_le_inner_sub_euclidean {k : ℕ} {σ : ℝ}
    {f : EuclideanSpace ℝ (Fin k) → ℝ} {x y vx vy : EuclideanSpace ℝ (Fin k)}
    (hf : StrongConvexOn Set.univ σ f) (hvx : vx ∈ hilbertSubdiff f x)
    (hvy : vy ∈ hilbertSubdiff f y) :
    σ * ‖x - y‖ ^ 2 ≤ ⟪vx - vy, x - y⟫_ℝ :=
  StrongConvexOn.mul_norm_sub_sq_le_inner_sub_of_mem_hilbertSubdiff hf hvx hvy

end EuclideanPreliminaries

section MaingePreliminaries

/-- Maingé's maximum-index lemma along a strictly increasing subsequence: if $a : \mathbb{N} \to
\mathbb{R}$ and $\varphi : \mathbb{N} \to \mathbb{N}$ is strictly increasing with
$a_{\varphi(j)} < a_{\varphi(j+1)}$ for all $j$, then there exists a base index
$n_0 \ge \varphi(0)$ with $a_{n_0} < a_{n_0 + 1}$ such that `MonotoneOperator.maingeIndex a n₀` is
monotone, diverges to $+\infty$, and satisfies $a_{\nu(n)} \le a_{\nu(n)+1}$ and
$a_n \le a_{\nu(n)+1}$ for all $n \ge n_0$. -/
theorem exists_maingeIndex_monotone_tendsto_and_le {a : ℕ → ℝ} {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (hsub : ∀ j, a (φ j) < a (φ (j + 1))) :
    ∃ n₀, φ 0 ≤ n₀ ∧ a n₀ < a (n₀ + 1) ∧
      Monotone (MonotoneOperator.maingeIndex a n₀) ∧
      MonotoneOn (MonotoneOperator.maingeIndex a n₀) (Set.Ici n₀) ∧
      Tendsto (MonotoneOperator.maingeIndex a n₀) atTop atTop ∧
      ∀ n ≥ n₀, a (MonotoneOperator.maingeIndex a n₀ n) ≤
          a (MonotoneOperator.maingeIndex a n₀ n + 1) ∧
        a n ≤ a (MonotoneOperator.maingeIndex a n₀ n + 1) := by
  obtain ⟨n₀, hn₀_ge, hn₀_lt⟩ := MonotoneOperator.exists_le_and_lt_succ_of_strictMono hφ hsub
  exact ⟨n₀, hn₀_ge, hn₀_lt, MonotoneOperator.monotone_maingeIndex hn₀_lt,
    MonotoneOperator.monotoneOn_maingeIndex hn₀_lt,
    MonotoneOperator.tendsto_maingeIndex_atTop_of_strictMono n₀ hφ hsub,
    fun n hn ↦ ⟨MonotoneOperator.le_succ_maingeIndex hn₀_lt hn,
      MonotoneOperator.le_apply_succ_maingeIndex hn₀_lt hn⟩⟩

/-- Maingé's maximum-index lemma under infinitely many strict single-step ascents
($\forall N,\; \exists k \ge N,\; a_k < a_{k+1}$): yields a base index $n_0$ with
$a_{n_0} < a_{n_0+1}$ for which `MonotoneOperator.maingeIndex a n₀` is monotone, diverges to
$+\infty$, and satisfies $a_{\nu(n)} < a_{\nu(n)+1}$, $a_{\nu(n)} \le a_{\nu(n)+1}$, and
$a_n \le a_{\nu(n)+1}$ for all $n \ge n_0$. -/
theorem exists_maingeIndex_of_forall_exists_lt_succ {a : ℕ → ℝ}
    (hinf : ∀ N, ∃ k ≥ N, a k < a (k + 1)) :
    ∃ n₀, a n₀ < a (n₀ + 1) ∧
      Monotone (MonotoneOperator.maingeIndex a n₀) ∧
      MonotoneOn (MonotoneOperator.maingeIndex a n₀) (Set.Ici n₀) ∧
      Tendsto (MonotoneOperator.maingeIndex a n₀) atTop atTop ∧
      ∀ n ≥ n₀, a (MonotoneOperator.maingeIndex a n₀ n) <
          a (MonotoneOperator.maingeIndex a n₀ n + 1) ∧
        a (MonotoneOperator.maingeIndex a n₀ n) ≤
          a (MonotoneOperator.maingeIndex a n₀ n + 1) ∧
        a n ≤ a (MonotoneOperator.maingeIndex a n₀ n + 1) := by
  obtain ⟨n₀, -, hn₀_lt⟩ := hinf 0
  exact ⟨n₀, hn₀_lt, MonotoneOperator.monotone_maingeIndex hn₀_lt,
    MonotoneOperator.monotoneOn_maingeIndex hn₀_lt,
    MonotoneOperator.tendsto_maingeIndex_atTop n₀ hinf,
    fun n hn ↦ ⟨MonotoneOperator.lt_succ_maingeIndex hn₀_lt hn,
      MonotoneOperator.le_succ_maingeIndex hn₀_lt hn,
      MonotoneOperator.le_apply_succ_maingeIndex hn₀_lt hn⟩⟩

/-- Exhaustive monotone-vs-oscillatory dichotomy for any real sequence $a : \mathbb{N} \to
\mathbb{R}$: either $a$ is eventually nonincreasing (`AntitoneOn a (Set.Ici n₀)`), or $a$ admits a
base index $n_0$ for which `MonotoneOperator.maingeIndex a n₀` is monotone, diverges to $+\infty$,
and satisfies $a_{\nu(n)} < a_{\nu(n)+1}$ and $a_n \le a_{\nu(n)+1}$ for all $n \ge n_0$. -/
theorem antitoneOn_Ici_or_exists_maingeIndex (a : ℕ → ℝ) :
    (∃ n₀, AntitoneOn a (Set.Ici n₀)) ∨
      ∃ n₀, a n₀ < a (n₀ + 1) ∧
        Monotone (MonotoneOperator.maingeIndex a n₀) ∧
        MonotoneOn (MonotoneOperator.maingeIndex a n₀) (Set.Ici n₀) ∧
        Tendsto (MonotoneOperator.maingeIndex a n₀) atTop atTop ∧
        ∀ n ≥ n₀, a (MonotoneOperator.maingeIndex a n₀ n) <
            a (MonotoneOperator.maingeIndex a n₀ n + 1) ∧
          a (MonotoneOperator.maingeIndex a n₀ n) ≤
            a (MonotoneOperator.maingeIndex a n₀ n + 1) ∧
          a n ≤ a (MonotoneOperator.maingeIndex a n₀ n + 1) := by
  by_cases hstep : ∃ n₀, ∀ k ≥ n₀, a (k + 1) ≤ a k
  · left
    obtain ⟨n₀, hdesc⟩ := hstep
    refine ⟨n₀, fun m hm ↦ ?_⟩
    have hind : ∀ n, m ≤ n → a n ≤ a m := by
      intro n hmn
      induction n, hmn using Nat.le_induction with
      | base => exact le_rfl
      | succ k hmk ih => exact (hdesc k (hm.trans hmk)).trans ih
    exact fun n _ hmn ↦ hind n hmn
  · right
    push Not at hstep
    exact exists_maingeIndex_of_forall_exists_lt_succ hstep

end MaingePreliminaries

end Papers.arxiv_2509_01151
