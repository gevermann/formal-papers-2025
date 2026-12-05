module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bugra Kilictas, Faruk Alpay, "The
   phi-Process: Operator-Algebraic Embeddings of Possibilities, Transfinite Stabilization, and a
   Quantitative Application to Sensory Depletion", arXiv:2508.10650,
   https://arxiv.org/abs/2508.10650v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.FixedPoint.IteratedContraction
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2508_10650.Basic
public import TauCeti.Analysis.InnerProductSpace.BorelCalculus.Basic
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.DominatedConvergence

import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Logical Contractions, Spectral Contraction, and Ordinal Stabilization

Formalization of the metric and operator-theoretic stabilization results from Section 3 of
Alpay and Kilictas (*The $\Phi$-Process: Operator-Algebraic Embeddings of Possibilities,
Transfinite Stabilization, and a Quantitative Application to Sensory Depletion*,
`arXiv:2508.10650`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2508_10650.IsLogicallyContractive`,
  `Papers.arxiv_2508_10650.ContractingWith.isLogicallyContractive`,
  `Papers.arxiv_2508_10650.exists_nontrivial_isLogicallyContractive_not_nonexpansive`:
  event-indexed logical contraction, embedding of Banach contractions, and a discontinuous,
  non-nonexpansive witness on $\mathbb{R}$.
- `Papers.arxiv_2508_10650.existsUnique_fixedPt_of_isLogicallyContractive`,
  `Papers.arxiv_2508_10650.tendsto_iterate_of_isLogicallyContractive`,
  `Papers.arxiv_2508_10650.omegaLimit_eq_of_isLogicallyContractive`:
  fixed-point existence, uniqueness, and full-orbit stage-$\omega$ convergence for logical
  contractions on nonempty complete metric spaces.
- `Papers.arxiv_2508_10650.tendsto_borelCalculus_pow_of_norm_lt_one`,
  `Papers.arxiv_2508_10650.tendsto_borelCalculus_pow_of_sup_lt_one`,
  `Papers.arxiv_2508_10650.tendsto_borelCalculus_pow_of_unitary`:
  strong convergence of $(g(T))^n$ to the spectral projection $E(\{1\})$ for normal and unitary
  operators under sharp spectral contraction bounds.
- `Papers.arxiv_2508_10650.fixedSubmodule`,
  `Papers.arxiv_2508_10650.spectralPVM_singleton_one_eq_starProjection`,
  `Papers.arxiv_2508_10650.omegaLimit_borelCalculus_eq_starProjection`,
  `Papers.arxiv_2508_10650.isFixedPt_omegaLimit_borelCalculus`,
  `Papers.arxiv_2508_10650.fejer_monotone_borelCalculus_pow`,
  `Papers.arxiv_2508_10650.residual_norm_antitone_borelCalculus`:
  identification of $E(\{1\})$ with the orthogonal projection onto $\mathrm{Fix}(g(T))$,
  stabilization at stage $\omega$, and Fejér monotonicity of residual norms.
- `Papers.arxiv_2508_10650.diagTwoOp`,
  `Papers.arxiv_2508_10650.unitarySpectralStabilizationWitness`,
  `Papers.arxiv_2508_10650.normalSpectralStabilizationWitness`,
  `Papers.arxiv_2508_10650.counterexample_normal_offCircle_unbounded_orbit`:
  concrete two-dimensional unitary and normal witnesses together with a counterexample showing
  why off-circle spectral decay cannot be omitted for general normal operators.

## Source correspondence

- `\label{ax:logical-contraction}`: `IsLogicallyContractive`, `isLogicallyContractive_def`,
  `isLogicallyContractive_iff`, `ContractingWith.isLogicallyContractive`,
  `exists_nontrivial_isLogicallyContractive_not_nonexpansive`.
- `\label{thm:logical-contraction}`: `existsUnique_fixedPt_of_isLogicallyContractive`,
  `tendsto_iterate_of_isLogicallyContractive`, `omegaLimit_eq_of_isLogicallyContractive`,
  `existsUnique_fixedPt_and_tendsto_of_isLogicallyContractive` (with the standard tacit
  assumption `[Nonempty X]`, and proved directly via the contracting iterate $T^{[n_1]}$
  without assuming nonexpansivity of $T$).
- `\label{lem:normal-omega}`: `tendsto_borelCalculus_pow_of_norm_lt_one` (sharp general form),
  `tendsto_borelCalculus_pow_of_sup_lt_one`, `tendsto_borelCalculus_pow_of_unitary`.
- `\label{thm:ordinal}`: `fixedSubmodule`, `isClosed_fixedSubmodule`,
  `spectralPVM_singleton_one_eq_starProjection`, `omegaLimit_borelCalculus_eq_starProjection`,
  `isFixedPt_omegaLimit_borelCalculus`, `fejer_monotone_borelCalculus_pow`,
  `residual_norm_antitone_borelCalculus`, `unitarySpectralStabilizationWitness`,
  `normalSpectralStabilizationWitness`.

## Formalization Notes

- In `\label{lem:normal-omega}` (`arXiv:2508.10650v1`), the hypothesis
  $\sup_{\lambda \in \sigma(T) \cap \mathbb{T} \setminus \{1\}} |g(\lambda)| \le r < 1$
  only constrains the unimodular part of $\sigma(T)$. When $T$ is merely normal with off-circle
  spectrum (for example `diagTwoOp 1 0` with $\sigma(T) = \{0, 1\}$ and $g \equiv 1$),
  $(g(T))^n$ need not converge strongly to $E(\{1\})$
  (`counterexample_normal_offCircle_unbounded_orbit`). The sharp general lemma
  (`tendsto_borelCalculus_pow_of_norm_lt_one`) requires $\|g(x)\| \le 1$ on $\sigma(T)$ and
  $\|g(x)\| < 1$ for every $x \in \sigma(T) \setminus \{1\}$; the unimodular bound from the
  preprint holds verbatim when $T$ is unitary (`tendsto_borelCalculus_pow_of_unitary`).
-/

@[expose] public section

namespace Papers.arxiv_2508_10650

section LogicalContraction

open Filter Function
open scoped Topology NNReal

/-- A self-map $T : X \to X$ on a pseudometric space is *logically contractive* if there exist a
strictly increasing event subsequence $(n_k)_{k \in \mathbb{N}}$ and factors $\lambda_k \in (0, 1)$
such that $d(T^{[n_k]} x, T^{[n_k]} y) \le \lambda_k \, d(x, y)$ for all $x, y \in X$ and
$\lim_{N \to \infty} \prod_{k < N} \lambda_k = 0$. -/
def IsLogicallyContractive {X : Type*} [PseudoMetricSpace X] (T : X → X) : Prop :=
  ∃ (n : ℕ → ℕ) (lam : ℕ → ℝ), StrictMono n ∧ (∀ k, 0 < lam k ∧ lam k < 1) ∧
    (∀ k x y, dist (T^[n k] x) (T^[n k] y) ≤ lam k * dist x y) ∧
    Tendsto (fun N ↦ ∏ k ∈ Finset.range N, lam k) atTop (𝓝 0)

/-- Definitional unfolding of `IsLogicallyContractive`. -/
theorem isLogicallyContractive_def {X : Type*} [PseudoMetricSpace X] (T : X → X) :
    IsLogicallyContractive T =
      ∃ (n : ℕ → ℕ) (lam : ℕ → ℝ), StrictMono n ∧ (∀ k, 0 < lam k ∧ lam k < 1) ∧
        (∀ k x y, dist (T^[n k] x) (T^[n k] y) ≤ lam k * dist x y) ∧
        Tendsto (fun N ↦ ∏ k ∈ Finset.range N, lam k) atTop (𝓝 0) :=
  rfl

/-- Logical equivalence unfolding `IsLogicallyContractive`. -/
@[grind =]
theorem isLogicallyContractive_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} :
    IsLogicallyContractive T ↔
      ∃ (n : ℕ → ℕ) (lam : ℕ → ℝ), StrictMono n ∧ (∀ k, 0 < lam k ∧ lam k < 1) ∧
        (∀ k x y, dist (T^[n k] x) (T^[n k] y) ≤ lam k * dist x y) ∧
        Tendsto (fun N ↦ ∏ k ∈ Finset.range N, lam k) atTop (𝓝 0) :=
  Iff.rfl

/-- Every Banach contraction `ContractingWith K T` on a metric space is logically contractive. -/
theorem ContractingWith.isLogicallyContractive {X : Type*} [MetricSpace X] {K : ℝ≥0}
    {T : X → X} (hT : ContractingWith K T) : IsLogicallyContractive T := by
  let r : ℝ := max (K : ℝ) (1 / 2)
  have hr₀ : 0 < r := lt_max_of_lt_right (by norm_num)
  have hr₁ : r < 1 := max_lt (NNReal.coe_lt_one.mpr hT.1) (by norm_num)
  refine ⟨fun k ↦ k + 1, fun _ ↦ r, fun _ _ h ↦ Nat.add_lt_add_right h 1,
    fun _ ↦ ⟨hr₀, hr₁⟩, fun k x y ↦ ?_, ?_⟩
  · have hpow := dist_iterate_le_pow_mul_of_dist_le_mul K.coe_nonneg hT.dist_le_mul (k + 1) x y
    have hK_le : (K : ℝ) ^ (k + 1) ≤ r := by
      calc (K : ℝ) ^ (k + 1) ≤ (K : ℝ) ^ 1 :=
            pow_le_pow_of_le_one K.coe_nonneg (NNReal.coe_lt_one.mpr hT.1).le (Nat.le_add_left 1 k)
        _ = (K : ℝ) := pow_one _
        _ ≤ r := le_max_left _ _
    exact hpow.trans (mul_le_mul_of_nonneg_right hK_le dist_nonneg)
  · simpa only [Finset.prod_const, Finset.card_range] using
      tendsto_pow_atTop_nhds_zero_of_lt_one hr₀.le hr₁

/-- Discontinuous, non-nonexpansive logically contractive map $T : \mathbb{R} \to \mathbb{R}$
sending $1 \mapsto 3$, $3 \mapsto 10$, and every $x \notin \{1, 3\}$ to $0$. -/
noncomputable def logicalContractionWitness (x : ℝ) : ℝ :=
  if x = 1 then 3 else if x = 3 then 10 else 0

/-- Definitional unfolding of `logicalContractionWitness`. -/
theorem logicalContractionWitness_def :
    logicalContractionWitness = fun x : ℝ ↦ if x = 1 then 3 else if x = 3 then 10 else 0 :=
  rfl

/-- Evaluation formula for `logicalContractionWitness`. -/
@[simp, grind =]
lemma logicalContractionWitness_apply (x : ℝ) :
    logicalContractionWitness x = if x = 1 then 3 else if x = 3 then 10 else 0 :=
  rfl

/-- The third iterate of `logicalContractionWitness` vanishes identically on $\mathbb{R}$. -/
@[simp]
lemma logicalContractionWitness_iterate_three (x : ℝ) :
    logicalContractionWitness^[3] x = 0 := by
  rw [iterate_succ_apply', iterate_succ_apply', iterate_succ_apply', iterate_zero_apply]
  by_cases h1 : x = 1
  · norm_num [h1]
  · by_cases h3 : x = 3 <;> norm_num [h1, h3]

/-- Every iterate of order $k + 3$ of `logicalContractionWitness` vanishes identically. -/
private lemma logicalContractionWitness_iterate_add_three (k : ℕ) (x : ℝ) :
    logicalContractionWitness^[k + 3] x = 0 := by
  rw [iterate_add_apply, logicalContractionWitness_iterate_three]
  have hfix : IsFixedPt logicalContractionWitness 0 := by
    rw [IsFixedPt]
    norm_num
  exact (hfix.iterate k).eq

/-- `logicalContractionWitness` is logically contractive on $\mathbb{R}$. -/
theorem isLogicallyContractive_logicalContractionWitness :
    IsLogicallyContractive logicalContractionWitness := by
  refine ⟨fun k ↦ k + 3, fun _ ↦ 1 / 2, fun _ _ h ↦ Nat.add_lt_add_right h 3,
    fun _ ↦ ⟨by norm_num, by norm_num⟩, fun k x y ↦ ?_, ?_⟩
  · simp only [logicalContractionWitness_iterate_add_three, dist_self]
    positivity
  · simpa only [Finset.prod_const, Finset.card_range] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)

/-- `logicalContractionWitness` fails nonexpansivity on $\mathbb{R}$. -/
theorem not_nonexpansive_logicalContractionWitness :
    ¬ ∀ x y, dist (logicalContractionWitness x) (logicalContractionWitness y) ≤ dist x y := by
  intro h
  have h10 := h 1 0
  norm_num [Real.dist_eq] at h10

/-- `logicalContractionWitness` is discontinuous at $1 \in \mathbb{R}$. -/
theorem not_continuous_logicalContractionWitness : ¬ Continuous logicalContractionWitness := by
  intro hcont
  let seq : ℕ → ℝ := fun m ↦ 1 + 1 / ((m : ℝ) + 2)
  have hdiv : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun m ↦ by
      simp [Nat.cast_add, add_assoc, one_add_one_eq_two]
  have hseq : Tendsto seq atTop (𝓝 1) := by
    simpa [seq] using tendsto_const_nhds.add hdiv
  have hlim1 : Tendsto (fun m ↦ logicalContractionWitness (seq m)) atTop (𝓝 3) := by
    have hval : logicalContractionWitness 1 = 3 := by norm_num
    rw [← hval]
    exact (hcont.tendsto 1).comp hseq
  have hzero : ∀ m : ℕ, logicalContractionWitness (seq m) = 0 := fun m ↦ by
    have hm_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hgt : 1 < seq m := lt_add_of_pos_right 1 (one_div_pos.mpr hm_pos)
    have hlt : seq m < 3 := by
      have hle : (1 : ℝ) / ((m : ℝ) + 2) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m])
      linarith
    simp only [logicalContractionWitness_apply]
    split_ifs <;> linarith
  have hlim0 : Tendsto (fun m ↦ logicalContractionWitness (seq m)) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun m ↦ (hzero m).symm
  exact absurd (tendsto_nhds_unique hlim1 hlim0) (by norm_num)

/-- Non-vacuity witness: there exists a logically contractive map on $\mathbb{R}$ that is neither
nonexpansive nor continuous. -/
theorem exists_nontrivial_isLogicallyContractive_not_nonexpansive :
    ∃ T : ℝ → ℝ, IsLogicallyContractive T ∧
      (¬ ∀ x y, dist (T x) (T y) ≤ dist x y) ∧ ¬ Continuous T :=
  ⟨logicalContractionWitness, isLogicallyContractive_logicalContractionWitness,
    not_nonexpansive_logicalContractionWitness, not_continuous_logicalContractionWitness⟩

private lemma isLogicallyContractive_iterate_contractingWith
    {X : Type*} [MetricSpace X] {T : X → X} (hT : IsLogicallyContractive T) :
    ∃ (p : ℕ) (K : ℝ≥0), 1 ≤ p ∧ ContractingWith K (T^[p]) := by
  obtain ⟨n, lam, hmono, hlam, hdist, _⟩ := hT
  have hp : 1 ≤ n 1 := by
    have hlt : n 0 < n 1 := hmono zero_lt_one
    omega
  refine ⟨n 1, ⟨lam 1, (hlam 1).1.le⟩, hp, NNReal.coe_lt_one.mp (hlam 1).2,
    LipschitzWith.of_dist_le_mul (hdist 1)⟩

/-- Every logically contractive map on a nonempty complete metric space admits a unique fixed
point. -/
theorem existsUnique_fixedPt_of_isLogicallyContractive
    {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {T : X → X} (hT : IsLogicallyContractive T) :
    ∃! xStar : X, IsFixedPt T xStar := by
  obtain ⟨_, _, _, hcw⟩ := isLogicallyContractive_iterate_contractingWith hT
  exact existsUnique_fixedPt_of_existsUnique_fixedPt_iterate
    ⟨hcw.fixedPoint _, hcw.fixedPoint_isFixedPt, fun _ hy ↦ hcw.fixedPoint_unique hy⟩

/-- Every Picard orbit of a logically contractive map on a nonempty complete metric space converges
to its unique fixed point. -/
theorem tendsto_iterate_of_isLogicallyContractive
    {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {T : X → X} (hT : IsLogicallyContractive T) {xStar : X} (hxStar : IsFixedPt T xStar)
    (x : X) :
    Tendsto (fun m ↦ T^[m] x) atTop (𝓝 xStar) := by
  obtain ⟨p, _, _, hcw⟩ := isLogicallyContractive_iterate_contractingWith hT
  have heq : hcw.fixedPoint (T^[p]) = xStar := (hcw.fixedPoint_unique (hxStar.iterate p)).symm
  rw [← heq]
  exact contractingWith_iterate_tendsto_iterate hcw x

/-- For a logically contractive map on a nonempty complete metric space, `omegaLimit T x` equals
the unique fixed point for every initial state `x`. -/
theorem omegaLimit_eq_of_isLogicallyContractive
    {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {T : X → X} (hT : IsLogicallyContractive T) {xStar : X} (hxStar : IsFixedPt T xStar)
    (x : X) :
    omegaLimit T x = xStar :=
  omegaLimit_eq (tendsto_iterate_of_isLogicallyContractive hT hxStar x)

/-- Combined fixed-point uniqueness and stage-$\omega$ orbit convergence for a logically
contractive map on a nonempty complete metric space. -/
theorem existsUnique_fixedPt_and_tendsto_of_isLogicallyContractive
    {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {T : X → X} (hT : IsLogicallyContractive T) :
    ∃! xStar : X, IsFixedPt T xStar ∧
      ∀ x : X, Tendsto (fun m ↦ T^[m] x) atTop (𝓝 xStar) ∧ omegaLimit T x = xStar := by
  obtain ⟨xStar, hxStar, huniq⟩ := existsUnique_fixedPt_of_isLogicallyContractive hT
  refine ⟨xStar, ⟨hxStar, fun x ↦ ⟨tendsto_iterate_of_isLogicallyContractive hT hxStar x,
    omegaLimit_eq_of_isLogicallyContractive hT hxStar x⟩⟩, fun y hy ↦ huniq y hy.1⟩

end LogicalContraction

section SpectralContraction

open Filter Function MeasureTheory TauCeti
open scoped InnerProductSpace Topology

/-- Measurability of the spectral singleton locus $\{x \in \sigma(T) : x = 1\}$. -/
theorem measurableSet_spectrum_eq_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (T : H →L[ℂ] H) :
    MeasurableSet {x : spectrum ℂ T | x.1 = 1} :=
  (isClosed_singleton.preimage continuous_subtype_val).measurableSet

/-- General sharp spectral contraction lemma: if $T$ is a bounded normal operator on a complex
Hilbert space and $g : \sigma(T) \to \mathbb{C}$ is a bounded Borel function satisfying
$\|g(x)\| \le 1$ everywhere on $\sigma(T)$, $g(1) = 1$ (when $1 \in \sigma(T)$), and
$\|g(x)\| < 1$ for all $x \in \sigma(T) \setminus \{1\}$, then $(g(T))^n \xi \to E(\{1\}) \xi$
strongly for every $\xi \in H$. -/
theorem tendsto_borelCalculus_pow_of_norm_lt_one
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) [IsStarNormal T]
    (g : BoundedBorelFunction (spectrum ℂ T))
    (hg_le : ∀ x, ‖g x‖ ≤ 1)
    (hg_one : ∀ h1 : (1 : ℂ) ∈ spectrum ℂ T, g ⟨1, h1⟩ = 1)
    (hg_lt : ∀ x : spectrum ℂ T, x.1 ≠ 1 → ‖g x‖ < 1) (ξ : H) :
    Tendsto (fun n : ℕ ↦ ((T.borelCalculus g) ^ n) ξ) atTop
      (𝓝 (T.spectralPVM.proj {x : spectrum ℂ T | x.1 = 1}
        (measurableSet_spectrum_eq_one T) ξ)) := by
  let S : Set (spectrum ℂ T) := {x : spectrum ℂ T | x.1 = 1}
  let hS : MeasurableSet S := measurableSet_spectrum_eq_one T
  let f : BoundedBorelFunction (spectrum ℂ T) := BoundedBorelFunction.indicator S hS 1
  have hpow (x : spectrum ℂ T) (n : ℕ) : (g ^ n) x = (g x) ^ n := rfl
  have h_bound : ∀ᶠ n : ℕ in atTop, ∀ᶠ x in T.spectralPVM.ae, ‖(g ^ n) x‖ ≤ (1 : ℝ) :=
    Eventually.of_forall fun n ↦ Eventually.of_forall fun x ↦ by
      rw [hpow, norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (hg_le x)
  have h_lim : ∀ᶠ x in T.spectralPVM.ae, Tendsto (fun n : ℕ ↦ (g ^ n) x) atTop (𝓝 (f x)) :=
    Eventually.of_forall fun x ↦ by
      simp_rw [hpow]
      by_cases hx : x.1 = 1
      · have h1 : (1 : ℂ) ∈ spectrum ℂ T := hx ▸ x.2
        have hx_eq : x = ⟨1, h1⟩ := Subtype.ext hx
        have hgx : g x = 1 := by rw [hx_eq, hg_one h1]
        have hfx : f x = 1 := by simp [f, S, hx]
        simp [hgx, hfx]
      · have hfx : f x = 0 := by simp [f, S, hx]
        simpa [hfx] using tendsto_pow_atTop_nhds_zero_of_norm_lt_one (hg_lt x hx)
  have hdc := T.spectralPVM.tendsto_integral_apply_filter_of_dominated_convergence
    (F := fun n : ℕ ↦ g ^ n) (f := f) (M := 1) h_bound h_lim ξ
  have hf_proj : T.borelCalculus f = T.spectralPVM.proj S hS := T.borelCalculus_indicator hS
  rw [T.integral_spectralPVM, hf_proj] at hdc
  simpa only [T.integral_spectralPVM, map_pow] using hdc

/-- Uniform off-$1$ spectral contraction specialization for normal operators: if $g(1) = 1$ (when
$1 \in \sigma(T)$) and $\sup_{x \in \sigma(T) \setminus \{1\}} \|g(x)\| \le r < 1$, then
$(g(T))^n \xi \to E(\{1\}) \xi$ strongly for every $\xi \in H$. -/
theorem tendsto_borelCalculus_pow_of_sup_lt_one
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) [IsStarNormal T]
    (g : BoundedBorelFunction (spectrum ℂ T))
    (hg_one : ∀ h1 : (1 : ℂ) ∈ spectrum ℂ T, g ⟨1, h1⟩ = 1)
    (hg_lt : ∃ r < 1, ∀ x : spectrum ℂ T, x.1 ≠ 1 → ‖g x‖ ≤ r) (ξ : H) :
    Tendsto (fun n : ℕ ↦ ((T.borelCalculus g) ^ n) ξ) atTop
      (𝓝 (T.spectralPVM.proj {x : spectrum ℂ T | x.1 = 1}
        (measurableSet_spectrum_eq_one T) ξ)) := by
  obtain ⟨r, hr, hbound⟩ := hg_lt
  refine tendsto_borelCalculus_pow_of_norm_lt_one T g (fun x ↦ ?_) hg_one
    (fun x hx ↦ (hbound x hx).trans_lt hr) ξ
  by_cases hx : x.1 = 1
  · have h1 : (1 : ℂ) ∈ spectrum ℂ T := hx ▸ x.2
    have hx_eq : x = ⟨1, h1⟩ := Subtype.ext hx
    rw [hx_eq, hg_one h1, norm_one]
  · exact (hbound x hx).trans hr.le

/-- Any unitary operator on a complex Hilbert space is normal. -/
theorem isStarNormal_of_unitary
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} (hT : T ∈ unitary (H →L[ℂ] H)) : IsStarNormal T where
  star_comm_self := (Unitary.star_mul_self_of_mem hT).trans (Unitary.mul_star_self_of_mem hT).symm

/-- Every spectral value of a unitary operator on a complex Hilbert space lies on the unit
circle. -/
theorem norm_eq_one_of_mem_spectrum_unitary
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} (hT : T ∈ unitary (H →L[ℂ] H)) (x : spectrum ℂ T) :
    ‖x.1‖ = 1 :=
  spectrum.norm_eq_one_of_unitary hT x.2

/-- Unitary specialization: when $T$ is unitary, bounding $\|g(x)\| \le r < 1$ on
$\sigma(T) \cap \mathbb{T} \setminus \{1\}$ together with $g(1) = 1$ (if $1 \in \sigma(T)$)
implies $(g(T))^n \xi \to E(\{1\}) \xi$ strongly for every $\xi \in H$. -/
theorem tendsto_borelCalculus_pow_of_unitary
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (hT : T ∈ unitary (H →L[ℂ] H))
    (g : BoundedBorelFunction (spectrum ℂ T))
    (hg_one : ∀ h1 : (1 : ℂ) ∈ spectrum ℂ T, g ⟨1, h1⟩ = 1)
    (hg_lt : ∃ r < 1, ∀ x : spectrum ℂ T, ‖x.1‖ = 1 → x.1 ≠ 1 → ‖g x‖ ≤ r) (ξ : H) :
    let _hNorm : IsStarNormal T := isStarNormal_of_unitary hT
    Tendsto (fun n : ℕ ↦ ((T.borelCalculus g) ^ n) ξ) atTop
      (𝓝 (T.spectralPVM.proj {x : spectrum ℂ T | x.1 = 1}
        (measurableSet_spectrum_eq_one T) ξ)) := by
  let _hNorm : IsStarNormal T := isStarNormal_of_unitary hT
  obtain ⟨r, hr, hbound⟩ := hg_lt
  refine tendsto_borelCalculus_pow_of_sup_lt_one T g hg_one ⟨r, hr, fun x hx ↦ ?_⟩ ξ
  exact hbound x (norm_eq_one_of_mem_spectrum_unitary hT x) hx

/-- Fixed-point subspace $\mathrm{Fix}(A) = \ker(I - A)$ of a bounded complex-linear operator. -/
def fixedSubmodule {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (A : H →L[ℂ] H) : Submodule ℂ H :=
  LinearMap.ker (1 - A).toLinearMap

/-- Definitional unfolding of `fixedSubmodule`. -/
theorem fixedSubmodule_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (A : H →L[ℂ] H) :
    fixedSubmodule A = LinearMap.ker (1 - A).toLinearMap :=
  rfl

/-- A vector belongs to `fixedSubmodule A` if and only if $A \xi = \xi$. -/
@[simp, grind =]
theorem mem_fixedSubmodule_iff {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {A : H →L[ℂ] H} {ξ : H} :
    ξ ∈ fixedSubmodule A ↔ A ξ = ξ := by
  rw [fixedSubmodule_def, LinearMap.mem_ker]
  change (1 - A) ξ = 0 ↔ A ξ = ξ
  rw [sub_apply, one_apply_eq_self, sub_eq_zero, eq_comm]

/-- The fixed-point subspace of a continuous linear operator is topologically closed. -/
theorem isClosed_fixedSubmodule {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (A : H →L[ℂ] H) : IsClosed (fixedSubmodule A : Set H) :=
  (1 - A).isClosed_ker

/-- The fixed-point subspace of a bounded operator on a complex Hilbert space admits an
orthogonal projection. -/
noncomputable instance instHasOrthogonalProjectionFixedSubmodule
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) : (fixedSubmodule A).HasOrthogonalProjection :=
  let _ := (isClosed_fixedSubmodule A).completeSpace_coe
  Submodule.HasOrthogonalProjection.ofCompleteSpace _

private lemma continuousLinearMap_pow_apply {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] (A : H →L[ℂ] H) (n : ℕ) (ξ : H) :
    (fun v ↦ A v)^[n] ξ = (A ^ n) ξ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', pow_succ', mul_apply_eq_comp, ih]

private lemma continuousLinearMap_pow_apply_eq_self {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] {A : H →L[ℂ] H} {η : H} (hη : A η = η) (n : ℕ) :
    (A ^ n) η = η := by
  rw [← continuousLinearMap_pow_apply]
  exact ((show IsFixedPt A η from hη).iterate n).eq

/-- Identification of the spectral projection $E(\{1\})$ with the orthogonal projection onto
$\mathrm{Fix}(g(T))$ under the hypotheses of `tendsto_borelCalculus_pow_of_norm_lt_one`. -/
theorem spectralPVM_singleton_one_eq_starProjection
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) [IsStarNormal T]
    (g : BoundedBorelFunction (spectrum ℂ T))
    (hg_le : ∀ x, ‖g x‖ ≤ 1)
    (hg_one : ∀ h1 : (1 : ℂ) ∈ spectrum ℂ T, g ⟨1, h1⟩ = 1)
    (hg_lt : ∀ x : spectrum ℂ T, x.1 ≠ 1 → ‖g x‖ < 1) :
    T.spectralPVM.proj {x : spectrum ℂ T | x.1 = 1}
        (measurableSet_spectrum_eq_one T) =
      (fixedSubmodule (T.borelCalculus g)).starProjection := by
  let S : Set (spectrum ℂ T) := {x : spectrum ℂ T | x.1 = 1}
  let hS : MeasurableSet S := measurableSet_spectrum_eq_one T
  let P : H →L[ℂ] H := T.spectralPVM.proj S hS
  let A : H →L[ℂ] H := T.borelCalculus g
  have hmul_sym : g * BoundedBorelFunction.indicator S hS 1 =
      BoundedBorelFunction.indicator S hS 1 := by
    ext x
    rw [BoundedBorelFunction.mul_apply, BoundedBorelFunction.indicator_apply]
    by_cases hx : x ∈ S
    · have hx1 : x.1 = 1 := hx
      have h1 : (1 : ℂ) ∈ spectrum ℂ T := hx1 ▸ x.2
      have hx_eq : x = ⟨1, h1⟩ := Subtype.ext hx1
      have hgx : g x = 1 := by rw [hx_eq, hg_one h1]
      simp [hx, hgx]
    · simp [hx]
  have hAP : A * P = P := by
    change T.borelCalculus g * T.spectralPVM.proj S hS = T.spectralPVM.proj S hS
    rw [← T.borelCalculus_indicator hS, ← map_mul, hmul_sym]
  have hrange : ∀ ξ : H, P ξ ∈ fixedSubmodule A := fun ξ ↦ by
    rw [mem_fixedSubmodule_iff, ← mul_apply_eq_comp, hAP]
  have hfix_P : ∀ η ∈ fixedSubmodule A, P η = η := fun η hη ↦ by
    rw [mem_fixedSubmodule_iff] at hη
    have hlimP : Tendsto (fun n : ℕ ↦ (A ^ n) η) atTop (𝓝 (P η)) :=
      tendsto_borelCalculus_pow_of_norm_lt_one T g hg_le hg_one hg_lt η
    have hconst : Tendsto (fun n : ℕ ↦ (A ^ n) η) atTop (𝓝 η) := by
      have hfn : (fun n : ℕ ↦ (A ^ n) η) = fun _ ↦ η :=
        funext fun n ↦ continuousLinearMap_pow_apply_eq_self hη n
      rw [hfn]
      exact tendsto_const_nhds
    have heq : P η = η := tendsto_nhds_unique hlimP hconst
    exact heq
  have hsymP : P.IsSymmetric := (T.spectralPVM.isSelfAdjoint_proj S hS).isSymmetric
  refine ContinuousLinearMap.ext fun ξ ↦ Eq.symm ?_
  refine Submodule.eq_starProjection_of_mem_orthogonal (hrange ξ) ?_
  rw [Submodule.mem_orthogonal']
  intro η hη
  rw [inner_sub_left]
  change ⟪ξ, η⟫_ℂ - ⟪P ξ, η⟫_ℂ = 0
  have hsym_eq : ⟪P ξ, η⟫_ℂ = ⟪ξ, P η⟫_ℂ := hsymP ξ η
  rw [hsym_eq, hfix_P η hη, sub_self]

/-- Strong convergence of $(g(T))^n \xi$ to the orthogonal projection of $\xi$ onto
$\mathrm{Fix}(g(T))$. -/
theorem tendsto_borelCalculus_pow_starProjection
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) [IsStarNormal T]
    (g : BoundedBorelFunction (spectrum ℂ T))
    (hg_le : ∀ x, ‖g x‖ ≤ 1)
    (hg_one : ∀ h1 : (1 : ℂ) ∈ spectrum ℂ T, g ⟨1, h1⟩ = 1)
    (hg_lt : ∀ x : spectrum ℂ T, x.1 ≠ 1 → ‖g x‖ < 1) (ξ : H) :
    Tendsto (fun n : ℕ ↦ ((T.borelCalculus g) ^ n) ξ) atTop
      (𝓝 ((fixedSubmodule (T.borelCalculus g)).starProjection ξ)) := by
  rw [← spectralPVM_singleton_one_eq_starProjection T g hg_le hg_one hg_lt]
  exact tendsto_borelCalculus_pow_of_norm_lt_one T g hg_le hg_one hg_lt ξ

/-- Existence of the stage-$\omega$ limit of $v \mapsto g(T) v$ at every vector $\xi \in H$. -/
theorem hasOmegaLimit_borelCalculus
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) [IsStarNormal T]
    (g : BoundedBorelFunction (spectrum ℂ T))
    (hg_le : ∀ x, ‖g x‖ ≤ 1)
    (hg_one : ∀ h1 : (1 : ℂ) ∈ spectrum ℂ T, g ⟨1, h1⟩ = 1)
    (hg_lt : ∀ x : spectrum ℂ T, x.1 ≠ 1 → ‖g x‖ < 1) (ξ : H) :
    HasOmegaLimit (fun v ↦ T.borelCalculus g v) ξ := by
  refine ⟨(fixedSubmodule (T.borelCalculus g)).starProjection ξ, ?_⟩
  simpa only [continuousLinearMap_pow_apply] using
    tendsto_borelCalculus_pow_starProjection T g hg_le hg_one hg_lt ξ

/-- Identification of the stage-$\omega$ limit $\Phi^{(\omega)}(\xi)$ with the orthogonal
projection $P_{\mathrm{Fix}} \xi$ onto $\mathrm{Fix}(g(T))$. -/
theorem omegaLimit_borelCalculus_eq_starProjection
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) [IsStarNormal T]
    (g : BoundedBorelFunction (spectrum ℂ T))
    (hg_le : ∀ x, ‖g x‖ ≤ 1)
    (hg_one : ∀ h1 : (1 : ℂ) ∈ spectrum ℂ T, g ⟨1, h1⟩ = 1)
    (hg_lt : ∀ x : spectrum ℂ T, x.1 ≠ 1 → ‖g x‖ < 1) (ξ : H) :
    omegaLimit (fun v ↦ T.borelCalculus g v) ξ =
      (fixedSubmodule (T.borelCalculus g)).starProjection ξ := by
  apply omegaLimit_eq
  simpa only [continuousLinearMap_pow_apply] using
    tendsto_borelCalculus_pow_starProjection T g hg_le hg_one hg_lt ξ

/-- Ordinal stabilization at stage $\omega$: `omegaLimit (fun v ↦ T.borelCalculus g v) ξ` is a
fixed point of $T.\mathrm{borelCalculus}\ g$. -/
theorem isFixedPt_omegaLimit_borelCalculus
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) [IsStarNormal T]
    (g : BoundedBorelFunction (spectrum ℂ T))
    (hg_le : ∀ x, ‖g x‖ ≤ 1)
    (hg_one : ∀ h1 : (1 : ℂ) ∈ spectrum ℂ T, g ⟨1, h1⟩ = 1)
    (hg_lt : ∀ x : spectrum ℂ T, x.1 ≠ 1 → ‖g x‖ < 1) (ξ : H) :
    T.borelCalculus g (omegaLimit (fun v ↦ T.borelCalculus g v) ξ) =
      omegaLimit (fun v ↦ T.borelCalculus g v) ξ := by
  have hL : Tendsto (fun n : ℕ ↦ (fun v ↦ T.borelCalculus g v)^[n] ξ) atTop
      (𝓝 ((fixedSubmodule (T.borelCalculus g)).starProjection ξ)) := by
    simpa only [continuousLinearMap_pow_apply] using
      tendsto_borelCalculus_pow_starProjection T g hg_le hg_one hg_lt ξ
  exact isFixedPt_omegaLimit_of_continuousAt hL (T.borelCalculus g).continuous.continuousAt

/-- Idempotency at stage $\omega$: iterating from $\Phi^{(\omega)}(\xi)$ returns
$\Phi^{(\omega)}(\xi)$ immediately. -/
theorem omegaLimit_omegaLimit_borelCalculus
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) [IsStarNormal T]
    (g : BoundedBorelFunction (spectrum ℂ T))
    (hg_le : ∀ x, ‖g x‖ ≤ 1)
    (hg_one : ∀ h1 : (1 : ℂ) ∈ spectrum ℂ T, g ⟨1, h1⟩ = 1)
    (hg_lt : ∀ x : spectrum ℂ T, x.1 ≠ 1 → ‖g x‖ < 1) (ξ : H) :
    omegaLimit (fun v ↦ T.borelCalculus g v)
        (omegaLimit (fun v ↦ T.borelCalculus g v) ξ) =
      omegaLimit (fun v ↦ T.borelCalculus g v) ξ := by
  rw [omegaLimit_borelCalculus_eq_starProjection T g hg_le hg_one hg_lt,
    omegaLimit_borelCalculus_eq_starProjection T g hg_le hg_one hg_lt]
  exact Submodule.starProjection_eq_self_iff.mpr
    (Submodule.starProjection_apply_mem (fixedSubmodule (T.borelCalculus g)) ξ)

/-- Fejér monotonicity of $(g(T))^n \xi$ with respect to every fixed point
$\zeta \in \mathrm{Fix}(g(T))$ when $\|g(x)\| \le 1$ on $\sigma(T)$. -/
theorem fejer_monotone_borelCalculus_pow
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) [IsStarNormal T]
    (g : BoundedBorelFunction (spectrum ℂ T))
    (hg_le : ∀ x, ‖g x‖ ≤ 1)
    {ζ : H} (hζ : ζ ∈ fixedSubmodule (T.borelCalculus g)) (ξ : H) (n : ℕ) :
    ‖((T.borelCalculus g) ^ (n + 1)) ξ - ζ‖ ≤ ‖((T.borelCalculus g) ^ n) ξ - ζ‖ := by
  let A : H →L[ℂ] H := T.borelCalculus g
  have hA : ‖A‖ ≤ 1 := T.norm_borelCalculus_le zero_le_one hg_le
  have hζfix : A ζ = ζ := mem_fixedSubmodule_iff.mp hζ
  have heq : (A ^ (n + 1)) ξ - ζ = A ((A ^ n) ξ - ζ) := by
    rw [pow_succ', mul_apply_eq_comp, map_sub, hζfix]
  rw [heq]
  exact (A.le_of_opNorm_le hA _).trans_eq (one_mul _)

/-- Monotonicity of the residual norms
$\|(g(T))^n \xi - P_{\mathrm{Fix}} \xi\|$ when $\|g(x)\| \le 1$ on $\sigma(T)$. -/
theorem residual_norm_succ_le_borelCalculus
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) [IsStarNormal T]
    (g : BoundedBorelFunction (spectrum ℂ T))
    (hg_le : ∀ x, ‖g x‖ ≤ 1) (ξ : H) (n : ℕ) :
    ‖((T.borelCalculus g) ^ (n + 1)) ξ -
        (fixedSubmodule (T.borelCalculus g)).starProjection ξ‖ ≤
      ‖((T.borelCalculus g) ^ n) ξ -
        (fixedSubmodule (T.borelCalculus g)).starProjection ξ‖ :=
  fejer_monotone_borelCalculus_pow T g hg_le
    (Submodule.starProjection_apply_mem (fixedSubmodule (T.borelCalculus g)) ξ) ξ n

/-- Antitonicity of the residual norm sequence
$n \mapsto \|(g(T))^n \xi - P_{\mathrm{Fix}} \xi\|$. -/
theorem residual_norm_antitone_borelCalculus
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) [IsStarNormal T]
    (g : BoundedBorelFunction (spectrum ℂ T))
    (hg_le : ∀ x, ‖g x‖ ≤ 1) (ξ : H) :
    Antitone (fun n : ℕ ↦ ‖((T.borelCalculus g) ^ n) ξ -
      (fixedSubmodule (T.borelCalculus g)).starProjection ξ‖) :=
  antitone_nat_of_succ_le (residual_norm_succ_le_borelCalculus T g hg_le ξ)

end SpectralContraction

section ConcreteWitnesses

open Filter Function TauCeti
open scoped InnerProductSpace Topology

/-- Diagonal operator $\mathrm{diag}(a, b)$ on $\mathbb{C}^2 = \mathrm{EuclideanSpace}\ \mathbb{C}\
(\mathrm{Fin}\ 2)$. -/
noncomputable def diagTwoOp (a b : ℂ) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun x := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then a * x 0 else b * x 1
  map_add' x y := by
    ext i
    fin_cases i <;> simp [mul_add]
  map_smul' c x := by
    ext i
    fin_cases i <;> simp [mul_left_comm]
  cont :=
    (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i ↦ by
        fin_cases i
        · exact continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℂ) 0).continuous)
        · exact continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℂ) 1).continuous))

/-- Definitional unfolding of `diagTwoOp` on vectors. -/
theorem diagTwoOp_def (a b : ℂ) (x : EuclideanSpace ℂ (Fin 2)) :
    diagTwoOp a b x = WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then a * x 0 else b * x 1 :=
  rfl

/-- Coordinate evaluation of `diagTwoOp a b x i`. -/
@[simp, grind =]
lemma diagTwoOp_apply (a b : ℂ) (x : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    diagTwoOp a b x i = if i = 0 then a * x 0 else b * x 1 :=
  rfl

/-- Multiplication of diagonal operators on $\mathbb{C}^2$. -/
@[simp]
lemma diagTwoOp_mul (a b c d : ℂ) :
    diagTwoOp a b * diagTwoOp c d = diagTwoOp (a * c) (b * d) := by
  ext x i
  rw [mul_apply_eq_comp]
  fin_cases i <;> simp [mul_assoc]

/-- Identity operator as `diagTwoOp 1 1`. -/
@[simp]
lemma diagTwoOp_one : diagTwoOp 1 1 = 1 := by
  ext x i
  fin_cases i <;> simp

/-- Scalar multiple of a diagonal operator on $\mathbb{C}^2$. -/
@[simp]
lemma smul_diagTwoOp (c a b : ℂ) : c • diagTwoOp a b = diagTwoOp (c * a) (c * b) := by
  ext x i
  fin_cases i <;> simp [mul_assoc]

/-- Addition of diagonal operators on $\mathbb{C}^2$. -/
@[simp]
lemma diagTwoOp_add (a b c d : ℂ) :
    diagTwoOp a b + diagTwoOp c d = diagTwoOp (a + c) (b + d) := by
  ext x i
  fin_cases i <;> simp [add_mul]

/-- Subtraction of diagonal operators on $\mathbb{C}^2$. -/
@[simp]
lemma diagTwoOp_sub (a b c d : ℂ) :
    diagTwoOp a b - diagTwoOp c d = diagTwoOp (a - c) (b - d) := by
  ext x i
  fin_cases i <;> simp [sub_mul]

/-- Adjoint (`star`) of `diagTwoOp a b` is `diagTwoOp (star a) (star b)`. -/
@[simp]
lemma diagTwoOp_star (a b : ℂ) : star (diagTwoOp a b) = diagTwoOp (star a) (star b) := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  refine ((ContinuousLinearMap.eq_adjoint_iff (diagTwoOp (star a) (star b))
    (diagTwoOp a b)).mpr fun x y ↦ ?_).symm
  simp only [PiLp.inner_apply, Fin.sum_univ_two, Fin.isValue, diagTwoOp_apply,
    ite_true, Fin.reduceEq, ite_false, RCLike.inner_apply, starRingEnd_apply,
    star_mul, star_star]
  ring

/-- Every `diagTwoOp a b` is normal. -/
instance isStarNormal_diagTwoOp (a b : ℂ) : IsStarNormal (diagTwoOp a b) where
  star_comm_self := by
    rw [commute_iff_eq, diagTwoOp_star, diagTwoOp_mul, diagTwoOp_mul,
      mul_comm (star a) a, mul_comm (star b) b]

/-- Unitarity characterization for `diagTwoOp a b`. -/
lemma diagTwoOp_mem_unitary_iff (a b : ℂ) :
    diagTwoOp a b ∈ unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ↔
      star a * a = 1 ∧ star b * b = 1 := by
  rw [Unitary.mem_iff, diagTwoOp_star, diagTwoOp_mul, diagTwoOp_mul, ← diagTwoOp_one]
  constructor
  · rintro ⟨h1, _⟩
    have h0 := congrArg (fun M : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
      M (EuclideanSpace.single 0 1) 0) h1
    have h1' := congrArg (fun M : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
      M (EuclideanSpace.single 1 1) 1) h1
    simpa [PiLp.single_apply] using And.intro h0 h1'
  · rintro ⟨ha, hb⟩
    rw [ha, hb, mul_comm a (star a), mul_comm b (star b), ha, hb]
    exact ⟨rfl, rfl⟩

/-- Exact spectrum of `diagTwoOp a b`: $\sigma(\mathrm{diag}(a, b)) = \{a, b\}$. -/
theorem spectrum_diagTwoOp (a b : ℂ) : spectrum ℂ (diagTwoOp a b) = {a, b} := by
  ext z
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, ← diagTwoOp_one, smul_diagTwoOp,
    mul_one, diagTwoOp_sub]
  constructor
  · intro hnot
    by_contra hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hmem
    have hza : z - a ≠ 0 := sub_ne_zero.mpr hmem.1
    have hzb : z - b ≠ 0 := sub_ne_zero.mpr hmem.2
    refine hnot ⟨⟨diagTwoOp (z - a) (z - b), diagTwoOp (z - a)⁻¹ (z - b)⁻¹, ?_, ?_⟩, rfl⟩
    · rw [diagTwoOp_mul, mul_inv_cancel₀ hza, mul_inv_cancel₀ hzb, diagTwoOp_one]
    · rw [diagTwoOp_mul, inv_mul_cancel₀ hza, inv_mul_cancel₀ hzb, diagTwoOp_one]
  · intro hz hu
    obtain ⟨v, hv⟩ := hu.exists_left_inv
    rcases hz with rfl | rfl
    · have h0 := congrArg (fun M : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
        M (EuclideanSpace.single 0 1) 0) hv
      have hzero : diagTwoOp (z - z) (z - b) (EuclideanSpace.single 0 (1 : ℂ)) = 0 := by
        ext i; fin_cases i <;> simp
      rw [mul_apply_eq_comp, hzero, map_zero, one_apply_eq_self] at h0
      simp at h0
    · have h1 := congrArg (fun M : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
        M (EuclideanSpace.single 1 1) 1) hv
      have hzero : diagTwoOp (z - a) (z - z) (EuclideanSpace.single 1 (1 : ℂ)) = 0 := by
        ext i; fin_cases i <;> simp
      rw [mul_apply_eq_comp, hzero, map_zero, one_apply_eq_self] at h1
      simp at h1

/-- Concrete nontrivial unitary witness for spectral contraction and stage-$\omega$ stabilization:
on $\mathbb{C}^2$, the unitary operator $T = \mathrm{diag}(1, i)$ with filter
$g(z) = \frac{1 + z}{2}$ yields $g(T) = \mathrm{diag}(1, \frac{1 + i}{2})$, whose iterates
converge strictly after infinitely many steps to the orthogonal projection onto $\mathbb{C} e_0$,
with $\Phi^{(\omega)}(!_2[1, 1]) = !_2[1, 0] \ne !_2[1, 1]$. -/
theorem unitarySpectralStabilizationWitness :
    ∃ (T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) (_ : IsStarNormal T)
      (g : BoundedBorelFunction (spectrum ℂ T)),
      T ∈ unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ∧
      (∀ h1 : (1 : ℂ) ∈ spectrum ℂ T, g ⟨1, h1⟩ = 1) ∧
      (∃ r < 1, ∀ x : spectrum ℂ T, ‖x.1‖ = 1 → x.1 ≠ 1 → ‖g x‖ ≤ r) ∧
      T.borelCalculus g = diagTwoOp 1 ((1 + Complex.I) / 2) ∧
      omegaLimit (fun v ↦ T.borelCalculus g v) !₂[1, 1] = !₂[1, 0] ∧
      T.borelCalculus g !₂[1, 0] = !₂[1, 0] ∧
      !₂[(1 : ℂ), 0] ≠ !₂[1, 1] := by
  let T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := diagTwoOp 1 Complex.I
  have hT_norm : IsStarNormal T := isStarNormal_diagTwoOp 1 Complex.I
  let gId : BoundedBorelFunction (spectrum ℂ T) :=
    BoundedBorelFunction.ofContinuousMap ((ContinuousMap.id ℂ).restrict (spectrum ℂ T))
  let g : BoundedBorelFunction (spectrum ℂ T) := (1 / 2 : ℂ) • (1 + gId)
  have hT_unit : T ∈ unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
    rw [diagTwoOp_mem_unitary_iff]
    simp
  have hg_eval : ∀ x : spectrum ℂ T, g x = (1 + x.1) / 2 := fun x ↦ by
    simp only [g, gId, BoundedBorelFunction.smul_apply, BoundedBorelFunction.add_apply,
      BoundedBorelFunction.one_apply, BoundedBorelFunction.ofContinuousMap_apply,
      ContinuousMap.restrict_apply, ContinuousMap.id_apply]
    ring
  have hg_one : ∀ h1 : (1 : ℂ) ∈ spectrum ℂ T, g ⟨1, h1⟩ = 1 := fun h1 ↦ by
    rw [hg_eval ⟨1, h1⟩]
    norm_num
  have hnorm_half : ‖(1 + Complex.I) / 2‖ < 4 / 5 := by
    have hsq : ‖(1 + Complex.I) / 2‖ ^ 2 = 1 / 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_div]
      simp [Complex.normSq_add, Complex.normSq_I]
      norm_num
    have hlt_sq : ‖(1 + Complex.I) / 2‖ ^ 2 < (4 / 5 : ℝ) ^ 2 := by
      rw [hsq]; norm_num
    exact (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp hlt_sq
  have hg_bound : ∀ x : spectrum ℂ T, x.1 ≠ 1 → ‖g x‖ ≤ 4 / 5 := fun x hx ↦ by
    have hx_spec : x.1 ∈ ({(1 : ℂ), Complex.I} : Set ℂ) := by
      rw [← spectrum_diagTwoOp 1 Complex.I]
      exact x.2
    rcases hx_spec with h1 | hi
    · exact absurd h1 hx
    · rw [hg_eval x, hi]
      exact hnorm_half.le
  have hg_le : ∀ x : spectrum ℂ T, ‖g x‖ ≤ 1 := fun x ↦ by
    by_cases hx : x.1 = 1
    · have h1 : (1 : ℂ) ∈ spectrum ℂ T := hx ▸ x.2
      have hx_eq : x = ⟨1, h1⟩ := Subtype.ext hx
      rw [hx_eq, hg_one h1, norm_one]
    · exact (hg_bound x hx).trans (by norm_num)
  have hg_lt : ∀ x : spectrum ℂ T, x.1 ≠ 1 → ‖g x‖ < 1 := fun x hx ↦
    (hg_bound x hx).trans_lt (by norm_num)
  have hcalc : T.borelCalculus g = diagTwoOp 1 ((1 + Complex.I) / 2) := by
    simp only [g, map_smul, map_add, map_one, gId, ContinuousLinearMap.borelCalculus_restrict_id]
    rw [← diagTwoOp_one, diagTwoOp_add, smul_diagTwoOp]
    congr 1
    · norm_num
    · ring
  have homega : omegaLimit (fun v ↦ T.borelCalculus g v) !₂[1, 1] = !₂[1, 0] := by
    rw [omegaLimit_borelCalculus_eq_starProjection T g hg_le hg_one hg_lt]
    refine Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_
    · rw [mem_fixedSubmodule_iff, hcalc]
      ext i; fin_cases i <;> simp
    · rw [Submodule.mem_orthogonal']
      intro η hη
      rw [mem_fixedSubmodule_iff, hcalc] at hη
      have hη1 : η 1 = 0 := by
        have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) hη
        change (if (1 : Fin 2) = 0 then 1 * η 0 else ((1 + Complex.I) / 2) * η 1) = η 1 at h1
        simp only [Fin.reduceEq, ite_false] at h1
        have hne : (1 + Complex.I) / 2 - 1 ≠ 0 := by
          intro heq
          have him := congrArg Complex.im heq
          norm_num at him
        have hmul : ((1 + Complex.I) / 2 - 1) * η 1 = 0 := by linear_combination h1
        exact (mul_eq_zero.mp hmul).resolve_left hne
      have hsub : (!₂[(1 : ℂ), 1] - !₂[1, 0]) = !₂[0, 1] := by
        ext i; fin_cases i <;> simp
      rw [hsub, PiLp.inner_apply, Fin.sum_univ_two]
      simp [hη1]
  have hfix10 : T.borelCalculus g !₂[1, 0] = !₂[1, 0] := by
    rw [hcalc]
    ext i; fin_cases i <;> simp
  have hne : !₂[(1 : ℂ), 0] ≠ !₂[1, 1] := fun h ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) h
    norm_num at h1
  exact ⟨T, hT_norm, g, hT_unit, hg_one, ⟨4 / 5, by norm_num, fun x _ hx ↦ hg_bound x hx⟩,
    hcalc, homega, hfix10, hne⟩

/-- Concrete nontrivial non-unitary normal witness: $T = \mathrm{diag}(1, 1/2)$ with $g(z) = z$
satisfies the sharp hypotheses of `tendsto_borelCalculus_pow_of_norm_lt_one` and stabilizes at
stage $\omega$ to $!_2[1, 0]$. -/
theorem normalSpectralStabilizationWitness :
    ∃ (T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) (_ : IsStarNormal T)
      (g : BoundedBorelFunction (spectrum ℂ T)),
      T ∉ unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ∧
      (∀ x, ‖g x‖ ≤ 1) ∧
      (∀ h1 : (1 : ℂ) ∈ spectrum ℂ T, g ⟨1, h1⟩ = 1) ∧
      (∀ x : spectrum ℂ T, x.1 ≠ 1 → ‖g x‖ < 1) ∧
      omegaLimit (fun v ↦ T.borelCalculus g v) !₂[1, 1] = !₂[1, 0] := by
  let T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := diagTwoOp 1 (1 / 2)
  have hT_norm : IsStarNormal T := isStarNormal_diagTwoOp 1 (1 / 2)
  let g : BoundedBorelFunction (spectrum ℂ T) :=
    BoundedBorelFunction.ofContinuousMap ((ContinuousMap.id ℂ).restrict (spectrum ℂ T))
  have hnot_unit : T ∉ unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
    rw [diagTwoOp_mem_unitary_iff]
    norm_num [Complex.star_def]
  have hg_eval : ∀ x : spectrum ℂ T, g x = x.1 := fun x ↦
    BoundedBorelFunction.ofContinuousMap_apply _ x
  have hg_one : ∀ h1 : (1 : ℂ) ∈ spectrum ℂ T, g ⟨1, h1⟩ = 1 := fun h1 ↦ hg_eval ⟨1, h1⟩
  have hg_lt : ∀ x : spectrum ℂ T, x.1 ≠ 1 → ‖g x‖ < 1 := fun x hx ↦ by
    have hx_spec : x.1 ∈ ({(1 : ℂ), 1 / 2} : Set ℂ) := by
      rw [← spectrum_diagTwoOp 1 (1 / 2)]
      exact x.2
    rcases hx_spec with h1 | hhalf
    · exact absurd h1 hx
    · rw [hg_eval x, hhalf]
      norm_num
  have hg_le : ∀ x : spectrum ℂ T, ‖g x‖ ≤ 1 := fun x ↦ by
    by_cases hx : x.1 = 1
    · rw [hg_eval x, hx, norm_one]
    · exact (hg_lt x hx).le
  have hcalc : T.borelCalculus g = T := ContinuousLinearMap.borelCalculus_restrict_id T
  have homega : omegaLimit (fun v ↦ T.borelCalculus g v) !₂[1, 1] = !₂[1, 0] := by
    rw [omegaLimit_borelCalculus_eq_starProjection T g hg_le hg_one hg_lt]
    refine Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_
    · rw [mem_fixedSubmodule_iff, hcalc]
      ext i; fin_cases i <;> simp [T]
    · rw [Submodule.mem_orthogonal']
      intro η hη
      rw [mem_fixedSubmodule_iff, hcalc] at hη
      have hη1 : η 1 = 0 := by
        have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) hη
        change (if (1 : Fin 2) = 0 then 1 * η 0 else (1 / 2 : ℂ) * η 1) = η 1 at h1
        simp only [Fin.reduceEq, ite_false] at h1
        have hmul : ((1 / 2 : ℂ) - 1) * η 1 = 0 := by linear_combination h1
        exact (mul_eq_zero.mp hmul).resolve_left (by norm_num)
      have hsub : (!₂[(1 : ℂ), 1] - !₂[1, 0]) = !₂[0, 1] := by
        ext i; fin_cases i <;> simp
      rw [hsub, PiLp.inner_apply, Fin.sum_univ_two]
      simp [hη1]
  exact ⟨T, hT_norm, g, hnot_unit, hg_le, hg_one, hg_lt, homega⟩

/-- Counterexample showing that for a general normal operator with off-circle spectrum,
bounding $\|g\|$ only on $\sigma(T) \cap \mathbb{T} \setminus \{1\}$ (along with $g(1) = 1$)
is insufficient for $(g(T))^n \to E(\{1\})$: for $T = \mathrm{diag}(1, 0)$ and $g \equiv 1$,
$\sigma(T) \cap \mathbb{T} \setminus \{1\} = \emptyset$, while $(g(T))^n e_1 = e_1 \not\to 0 =
E(\{1\}) e_1$. -/
theorem counterexample_normal_offCircle_unbounded_orbit :
    ∃ (T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) (_ : IsStarNormal T)
      (g : BoundedBorelFunction (spectrum ℂ T))
      (ξ : EuclideanSpace ℂ (Fin 2)),
      (∀ h1 : (1 : ℂ) ∈ spectrum ℂ T, g ⟨1, h1⟩ = 1) ∧
      (∀ x : spectrum ℂ T, ‖x.1‖ = 1 → x.1 ≠ 1 → ‖g x‖ ≤ (1 / 2 : ℝ)) ∧
      ¬ Tendsto (fun n : ℕ ↦ ((T.borelCalculus g) ^ n) ξ) atTop
          (𝓝 (T.spectralPVM.proj {x : spectrum ℂ T | x.1 = 1}
            (measurableSet_spectrum_eq_one T) ξ)) := by
  let T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := diagTwoOp 1 0
  have hT_norm : IsStarNormal T := isStarNormal_diagTwoOp 1 0
  let g : BoundedBorelFunction (spectrum ℂ T) := 1
  let ξ : EuclideanSpace ℂ (Fin 2) := !₂[0, 1]
  have hg_unit : ∀ x : spectrum ℂ T, ‖x.1‖ = 1 → x.1 ≠ 1 → ‖g x‖ ≤ (1 / 2 : ℝ) :=
    fun x hxnorm hx1 ↦ by
      have hx_spec : x.1 ∈ ({(1 : ℂ), 0} : Set ℂ) := by
        rw [← spectrum_diagTwoOp 1 0]
        exact x.2
      rcases hx_spec with h1 | h0
      · exact absurd h1 hx1
      · rw [h0, norm_zero] at hxnorm
        exact absurd hxnorm zero_ne_one
  let gId : BoundedBorelFunction (spectrum ℂ T) :=
    BoundedBorelFunction.ofContinuousMap ((ContinuousMap.id ℂ).restrict (spectrum ℂ T))
  have hgId_eval : ∀ x : spectrum ℂ T, gId x = x.1 := fun x ↦
    BoundedBorelFunction.ofContinuousMap_apply _ x
  have hgId_lt : ∀ x : spectrum ℂ T, x.1 ≠ 1 → ‖gId x‖ < 1 := fun x hx ↦ by
    have hx_spec : x.1 ∈ ({(1 : ℂ), 0} : Set ℂ) := by
      rw [← spectrum_diagTwoOp 1 0]
      exact x.2
    rcases hx_spec with h1 | h0
    · exact absurd h1 hx
    · rw [hgId_eval x, h0, norm_zero]
      norm_num
  have hgId_le : ∀ x : spectrum ℂ T, ‖gId x‖ ≤ 1 := fun x ↦ by
    by_cases hx : x.1 = 1
    · rw [hgId_eval x, hx, norm_one]
    · exact (hgId_lt x hx).le
  have hgId_one : ∀ h1 : (1 : ℂ) ∈ spectrum ℂ T, gId ⟨1, h1⟩ = 1 := fun h1 ↦ hgId_eval ⟨1, h1⟩
  have hproj_eq :
      T.spectralPVM.proj {x : spectrum ℂ T | x.1 = 1} (measurableSet_spectrum_eq_one T) =
        (fixedSubmodule T).starProjection := by
    have hcalc : T.borelCalculus gId = T := ContinuousLinearMap.borelCalculus_restrict_id T
    simpa only [hcalc] using
      spectralPVM_singleton_one_eq_starProjection T gId hgId_le hgId_one hgId_lt
  have hproj_zero :
      T.spectralPVM.proj {x : spectrum ℂ T | x.1 = 1} (measurableSet_spectrum_eq_one T) ξ = 0 := by
    rw [hproj_eq, Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal']
    intro η hη
    rw [mem_fixedSubmodule_iff] at hη
    have hη1 : η 1 = 0 := by
      have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) hη
      simpa [T] using h1.symm
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [ξ, hη1]
  have hnot : ¬ Tendsto (fun n : ℕ ↦ ((T.borelCalculus g) ^ n) ξ) atTop (𝓝 0) := by
    have hseq : (fun n : ℕ ↦ ((T.borelCalculus g) ^ n) ξ) = fun _ ↦ ξ := funext fun n ↦ by
      simp [g]
    rw [hseq]
    intro hlim
    have heq := tendsto_nhds_unique hlim tendsto_const_nhds
    have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) heq
    norm_num [ξ] at h1
  exact ⟨T, hT_norm, g, ξ, fun _ ↦ rfl, hg_unit, by rwa [hproj_zero]⟩

end ConcreteWitnesses

end Papers.arxiv_2508_10650
