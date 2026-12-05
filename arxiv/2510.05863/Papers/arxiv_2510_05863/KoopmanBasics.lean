module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Francesco Caravelli and Jean-Charles Delvenne, "Analog and Symbolic Computation through the
Koopman Framework", arXiv:2510.05863 (v1), https://arxiv.org/abs/2510.05863, J. Phys. Complex.
7 025012 (2026). Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.MetricSpace.PiNat
public import TauCeti.Topology.Instances.CantorSpace

import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Koopman Operator on Continuous Observables, Neumann Series, and Reachability

This module formalizes the continuous-observable Koopman operator framework of Sections 2 and 3 of
Caravelli–Delvenne (`arXiv:2510.05863v1`):

1. **Koopman composition operator on $C(X, \mathbb{C})$**: for a continuous map $F : X \to X$ on a
   compact space $X$, `koopmanCLM F` is the bounded linear operator $g \mapsto g \circ F$ on the
   complex Banach algebra $C(X, \mathbb{C})$, with operator norm $\le 1$ (equal to $1$ when $X$ is
   nonempty), power law $(\mathcal{K}^n g)(x) = g(F^{[n]}(x))$, constant-$1$ eigenfunction at
   eigenvalue $\lambda = 1$, and spectrum contained in the closed unit disk $\{|\lambda| \le 1\}$.
2. **Resolvent and Neumann series**: for every $\mu \in \mathbb{C}$ with $1 < \|\mu\|$,
   $\mu \in \mathrm{resolventSet}\,\mathbb{C}\,(\mathcal{K})$, and the resolvent
   $(\mu I - \mathcal{K})^{-1}$ admits the norm-convergent Neumann series
   $\mu^{-1} \sum_{n=0}^{\infty} \mu^{-n} \mathcal{K}^n$, evaluating pointwise on
   $g \in C(X, \mathbb{C})$ as $\mu^{-1} \sum_{n=0}^{\infty} \mu^{-n} g(F^{[n]}(x))$
   with geometric tail bound
   $\|(\mu I - \mathcal{K})^{-1} g - \mu^{-1} \sum_{n=0}^{N-1} \mu^{-n} \mathcal{K}^n g\|
   \le \|g\| \|\mu\|^{-N} / (\|\mu\| - 1)$.
3. **Clopen indicators and symbolic set-to-set reachability**: for a clopen subset $B \subseteq X$,
   its continuous indicator $\chi_B \in C(X, \mathbb{C})$ (`clopenIndicator`), and for real
   $\mu > 1$, the exact resolvent-reachability equivalences
   $((\mu I - \mathcal{K})^{-1} \chi_B)(x) \neq 0 \iff \exists t \in \mathbb{N},\, F^{[t]}(x)
   \in B$ and $\chi_A \cdot (\mu I - \mathcal{K})^{-1} \chi_B \neq 0 \iff \exists x \in A,\,
   \exists t \in \mathbb{N},\, F^{[t]}(x) \in B$, together with a concrete counterexample on Cantor
   space showing why the sign condition $\mu > 1$ (as opposed to $|\mu| > 1$ allowing $\mu < -1$)
   is required.

## Main declarations

- `Papers.arxiv_2510_05863.koopmanCLM`, `Papers.arxiv_2510_05863.koopmanCLM_apply`,
  `Papers.arxiv_2510_05863.koopmanCLM_pow_apply`,
  `Papers.arxiv_2510_05863.norm_koopmanCLM_le_one`,
  `Papers.arxiv_2510_05863.norm_koopmanCLM_eq_one`, `Papers.arxiv_2510_05863.koopmanCLM_one`,
  `Papers.arxiv_2510_05863.one_mem_spectrum_koopmanCLM`,
  `Papers.arxiv_2510_05863.norm_le_one_of_mem_spectrum_koopmanCLM`: continuous-observable Koopman
  operator, powers, norm, and spectral containment.
- `Papers.arxiv_2510_05863.mem_resolventSet_koopmanCLM_of_one_lt_norm`,
  `Papers.arxiv_2510_05863.koopmanResolvent`,
  `Papers.arxiv_2510_05863.koopmanResolvent_eq_tsum`,
  `Papers.arxiv_2510_05863.koopmanResolvent_apply_eq_tsum`,
  `Papers.arxiv_2510_05863.koopmanResolvent_apply_eval_eq_tsum`,
  `Papers.arxiv_2510_05863.norm_koopmanResolvent_sub_partialSum_le`: resolvent Neumann series and
  explicit tail bound.
- `Papers.arxiv_2510_05863.clopenIndicator`,
  `Papers.arxiv_2510_05863.koopmanResolvent_clopenIndicator_ne_zero_iff`,
  `Papers.arxiv_2510_05863.clopenIndicator_mul_koopmanResolvent_ne_zero_iff`,
  `Papers.arxiv_2510_05863.exists_neg_lambda_reachability_cancellation`,
  `Papers.arxiv_2510_05863.exists_neumann_prefactor_discrepancy`: clopen indicators,
  resolvent-reachability equivalence for $\mu > 1$, negative-$\mu$ cancellation counterexample,
  and Neumann prefactor witness.

## Source correspondence

- `main2.tex` (`arXiv:2510.05863v1`), Sections 2.1–2.3 and Section 3
  (equations `\eqref{eq:discrete-map}`, `\eqref{eq:koopman-definition}`,
  `\eqref{eq:koopman-eigenfunction}`, Neumann series, and clopen reachability equivalences).

## Formalization Notes

See `README.md#formalization-notes` for the sign restriction $\lambda > 1$ (vs. $|\lambda| > 1$
with $\lambda < -1$) in the clopen resolvent-reachability equivalence and the prefactor
$\lambda^{-1}$ (vs. $\lambda$) in the Neumann series expansion inside the proof of Theorem 1.
-/

@[expose] public section

namespace Papers.arxiv_2510_05863

open scoped Topology BigOperators
open Filter Set Function

/-! ### 1. Koopman composition operator on $C(X, \mathbb{C})$ -/

section KoopmanOperator

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- The Koopman composition operator $\mathcal{K} : C(X, \mathbb{C}) \to_L[\mathbb{C}]
C(X, \mathbb{C})$ associated with a continuous map $F : X \to X$ on a compact space, sending $g$
to $g \circ F$. -/
noncomputable def koopmanCLM (F : C(X, X)) : C(X, ℂ) →L[ℂ] C(X, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ g.comp F
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun g ↦ by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg g)]
      intro x
      exact ContinuousMap.norm_coe_le_norm g (F x))

/-- Definitional formula for applying `koopmanCLM F` to an observable `g`. -/
theorem koopmanCLM_def (F : C(X, X)) (g : C(X, ℂ)) :
    koopmanCLM F g = g.comp F := rfl

/-- Pointwise evaluation of the Koopman operator: $(\mathcal{K} g)(x) = g(F(x))$. -/
@[simp, grind =]
theorem koopmanCLM_apply (F : C(X, X)) (g : C(X, ℂ)) (x : X) :
    koopmanCLM F g x = g (F x) := rfl

/-- The Koopman operator fixes the constant observable $1$. -/
@[simp, grind =]
theorem koopmanCLM_one (F : C(X, X)) : koopmanCLM F (1 : C(X, ℂ)) = 1 := by
  ext x; rfl

/-- The Koopman operator is multiplicative on pointwise products of continuous observables. -/
@[simp, grind =]
theorem koopmanCLM_mul (F : C(X, X)) (g h : C(X, ℂ)) :
    koopmanCLM F (g * h) = koopmanCLM F g * koopmanCLM F h := by
  ext x; rfl

/-- The operator norm of `koopmanCLM F` is at most $1$. -/
theorem norm_koopmanCLM_le_one (F : C(X, X)) : ‖koopmanCLM F‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- On a nonempty compact space, the operator norm of `koopmanCLM F` equals $1$. -/
theorem norm_koopmanCLM_eq_one [Nonempty X] (F : C(X, X)) : ‖koopmanCLM F‖ = 1 := by
  refine le_antisymm (norm_koopmanCLM_le_one F) ?_
  have h1 : (‖(1 : C(X, ℂ))‖ : ℝ) = 1 := by
    refine le_antisymm ?_ ?_
    · rw [ContinuousMap.norm_le _ zero_le_one]
      intro x; simp
    · obtain ⟨x₀⟩ := ‹Nonempty X›
      have h0 := ContinuousMap.norm_coe_le_norm (1 : C(X, ℂ)) x₀
      change ‖(1 : ℂ)‖ ≤ ‖(1 : C(X, ℂ))‖ at h0
      rwa [norm_one] at h0
  have hle := (koopmanCLM F).le_opNorm (1 : C(X, ℂ))
  rw [koopmanCLM_one, h1, mul_one] at hle
  exact hle

/-- Pointwise evaluation of powers of the Koopman operator:
$(\mathcal{K}^n g)(x) = g(F^{[n]}(x))$. -/
@[simp, grind =]
theorem koopmanCLM_pow_apply (F : C(X, X)) (n : ℕ) (g : C(X, ℂ)) (x : X) :
    ((koopmanCLM F) ^ n) g x = g (F^[n] x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, koopmanCLM_apply, ih, Function.iterate_succ_apply]

/-- Norm bound on powers of the Koopman operator: $\|\mathcal{K}^n\| \le 1$. -/
theorem norm_koopmanCLM_pow_le_one (F : C(X, X)) (n : ℕ) : ‖(koopmanCLM F) ^ n‖ ≤ 1 := by
  induction n with
  | zero =>
    change ‖ContinuousLinearMap.id ℂ C(X, ℂ)‖ ≤ 1
    exact ContinuousLinearMap.norm_id_le
  | succ n ih =>
    rw [pow_succ]
    calc ‖(koopmanCLM F) ^ n * koopmanCLM F‖
        ≤ ‖(koopmanCLM F) ^ n‖ * ‖koopmanCLM F‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * 1 := mul_le_mul ih (norm_koopmanCLM_le_one F) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

/-- Every observable satisfies $\|\mathcal{K}^n g\| \le \|g\|$. -/
theorem norm_koopmanCLM_pow_apply_le (F : C(X, X)) (n : ℕ) (g : C(X, ℂ)) :
    ‖((koopmanCLM F) ^ n) g‖ ≤ ‖g‖ := by
  rw [ContinuousMap.norm_le _ (norm_nonneg g)]
  intro x
  rw [koopmanCLM_pow_apply]
  exact ContinuousMap.norm_coe_le_norm g (F^[n] x)

/-- On a nonempty compact space, $\mu = 1$ belongs to the spectrum of $\mathcal{K}$, witnessed
by the constant eigenfunction $1$. -/
theorem one_mem_spectrum_koopmanCLM [Nonempty X] (F : C(X, X)) :
    (1 : ℂ) ∈ spectrum ℂ (koopmanCLM F) := by
  intro hunit
  obtain ⟨u, hu⟩ := hunit
  have h1ne : (1 : C(X, ℂ)) ≠ 0 := by
    intro h0
    obtain ⟨x₀⟩ := ‹Nonempty X›
    have := congrArg (fun f : C(X, ℂ) ↦ f x₀) h0
    simp at this
  have hzero : (algebraMap ℂ (C(X, ℂ) →L[ℂ] C(X, ℂ)) 1 - koopmanCLM F) (1 : C(X, ℂ)) = 0 := by
    simp [Algebra.algebraMap_eq_smul_one, koopmanCLM_one]
  have hinv := congrArg (fun g ↦ (↑u⁻¹ : C(X, ℂ) →L[ℂ] C(X, ℂ)) g) hzero
  rw [map_zero, ← mul_apply_eq_comp, ← hu, u.inv_mul] at hinv
  exact h1ne hinv

omit [CompactSpace X] in
private lemma clm_smul_mul (c : ℂ) (S T : C(X, ℂ) →L[ℂ] C(X, ℂ)) :
    (c • S) * T = c • (S * T) := by
  ext g x; rfl

omit [CompactSpace X] in
private lemma clm_mul_smul (c : ℂ) (S T : C(X, ℂ) →L[ℂ] C(X, ℂ)) :
    S * (c • T) = c • (S * T) := by
  ext g x
  change S (c • T g) x = c * S (T g) x
  rw [map_smul]; rfl

omit [CompactSpace X] in
private lemma clm_smul_pow (c : ℂ) (T : C(X, ℂ) →L[ℂ] C(X, ℂ)) (n : ℕ) :
    (c • T) ^ n = c ^ n • T ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, ih, clm_smul_mul, clm_mul_smul, smul_smul, pow_succ]

/-- Every $\mu \in \mathbb{C}$ with $1 < \|\mu\|$ lies in the resolvent set of
`koopmanCLM F`. -/
theorem mem_resolventSet_koopmanCLM_of_one_lt_norm (F : C(X, X)) {μ : ℂ} (hμ : 1 < ‖μ‖) :
    μ ∈ resolventSet ℂ (koopmanCLM F) := by
  have hμ0 : μ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hμ; linarith
  have hlt : ‖μ⁻¹ • koopmanCLM F‖ < 1 := by
    rw [norm_smul, norm_inv]
    calc ‖μ‖⁻¹ * ‖koopmanCLM F‖ ≤ ‖μ‖⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left (norm_koopmanCLM_le_one F) (by positivity)
      _ = ‖μ‖⁻¹ := mul_one _
      _ < 1 := inv_lt_one_of_one_lt₀ hμ
  let u := Units.oneSub (μ⁻¹ • koopmanCLM F) hlt
  let v : (C(X, ℂ) →L[ℂ] C(X, ℂ))ˣ :=
    { val := algebraMap ℂ (C(X, ℂ) →L[ℂ] C(X, ℂ)) μ - koopmanCLM F
      inv := μ⁻¹ • (↑u⁻¹ : C(X, ℂ) →L[ℂ] C(X, ℂ))
      val_inv := by
        have hfac : algebraMap ℂ (C(X, ℂ) →L[ℂ] C(X, ℂ)) μ - koopmanCLM F =
            μ • (1 - μ⁻¹ • koopmanCLM F) := by
          rw [smul_sub, smul_smul, mul_inv_cancel₀ hμ0, one_smul, Algebra.algebraMap_eq_smul_one]
        rw [hfac, clm_smul_mul, clm_mul_smul, smul_smul, mul_inv_cancel₀ hμ0, one_smul]
        exact u.mul_inv
      inv_val := by
        have hfac : algebraMap ℂ (C(X, ℂ) →L[ℂ] C(X, ℂ)) μ - koopmanCLM F =
            μ • (1 - μ⁻¹ • koopmanCLM F) := by
          rw [smul_sub, smul_smul, mul_inv_cancel₀ hμ0, one_smul, Algebra.algebraMap_eq_smul_one]
        rw [hfac, clm_smul_mul, clm_mul_smul, smul_smul, inv_mul_cancel₀ hμ0, one_smul]
        exact u.inv_mul }
  exact ⟨v, rfl⟩

/-- Every spectral value $\mu \in \sigma(\mathcal{K})$ lies in the closed unit disk
$\|\mu\| \le 1$. -/
theorem norm_le_one_of_mem_spectrum_koopmanCLM (F : C(X, X)) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (koopmanCLM F)) : ‖μ‖ ≤ 1 := by
  by_contra hlt
  push Not at hlt
  exact hμ (mem_resolventSet_koopmanCLM_of_one_lt_norm F hlt)

/-! ### 2. Resolvent and Neumann series -/

/-- The resolvent $(\mu I - \mathcal{K})^{-1}$ of `koopmanCLM F` in the Banach algebra
`C(X, ℂ) →L[ℂ] C(X, ℂ)`, defined via Mathlib's canonical `resolvent`. -/
noncomputable def koopmanResolvent (F : C(X, X)) (μ : ℂ) : C(X, ℂ) →L[ℂ] C(X, ℂ) :=
  resolvent (koopmanCLM F) μ

/-- Definitional equality for `koopmanResolvent`. -/
theorem koopmanResolvent_def (F : C(X, X)) (μ : ℂ) :
    koopmanResolvent F μ = resolvent (koopmanCLM F) μ := rfl

/-- Left inverse identity $(\mu I - \mathcal{K}) (\mu I - \mathcal{K})^{-1} = I$ for
$\|\mu\| > 1$. -/
theorem mul_koopmanResolvent_self (F : C(X, X)) {μ : ℂ} (hμ : 1 < ‖μ‖) :
    (algebraMap ℂ (C(X, ℂ) →L[ℂ] C(X, ℂ)) μ - koopmanCLM F) * koopmanResolvent F μ = 1 := by
  have hmem := mem_resolventSet_koopmanCLM_of_one_lt_norm F hμ
  rw [koopmanResolvent_def, resolvent]
  exact Ring.mul_inverse_cancel _ hmem

/-- Right inverse identity $(\mu I - \mathcal{K})^{-1} (\mu I - \mathcal{K}) = I$ for
$\|\mu\| > 1$. -/
theorem koopmanResolvent_mul_self (F : C(X, X)) {μ : ℂ} (hμ : 1 < ‖μ‖) :
    koopmanResolvent F μ * (algebraMap ℂ (C(X, ℂ) →L[ℂ] C(X, ℂ)) μ - koopmanCLM F) = 1 := by
  have hmem := mem_resolventSet_koopmanCLM_of_one_lt_norm F hμ
  rw [koopmanResolvent_def, resolvent]
  exact Ring.inverse_mul_cancel _ hmem

/-- Summability of the scaled Koopman power series $\sum_{n=0}^{\infty} \mu^{-n} \mathcal{K}^n$
in operator norm whenever $\|\mu\| > 1$. -/
theorem summable_inv_pow_smul_koopmanCLM_pow (F : C(X, X)) {μ : ℂ} (hμ : 1 < ‖μ‖) :
    Summable fun n : ℕ ↦ (μ⁻¹) ^ n • (koopmanCLM F) ^ n := by
  have hgeom : Summable fun n : ℕ ↦ (‖μ‖⁻¹) ^ n :=
    summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hμ)
  refine Summable.of_norm_bounded hgeom fun n ↦ ?_
  rw [norm_smul, norm_pow, norm_inv]
  calc (‖μ‖⁻¹) ^ n * ‖(koopmanCLM F) ^ n‖
      ≤ (‖μ‖⁻¹) ^ n * 1 :=
        mul_le_mul_of_nonneg_left (norm_koopmanCLM_pow_le_one F n) (by positivity)
    _ = (‖μ‖⁻¹) ^ n := mul_one _

/-- Neumann series expansion of the Koopman resolvent in operator norm: for $\|\mu\| > 1$,
$(\mu I - \mathcal{K})^{-1} = \mu^{-1} \sum_{n=0}^{\infty} \mu^{-n} \mathcal{K}^n$. -/
theorem koopmanResolvent_eq_tsum (F : C(X, X)) {μ : ℂ} (hμ : 1 < ‖μ‖) :
    koopmanResolvent F μ = μ⁻¹ • ∑' n : ℕ, (μ⁻¹) ^ n • (koopmanCLM F) ^ n := by
  have hμ0 : μ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hμ; linarith
  have hlt : ‖μ⁻¹ • koopmanCLM F‖ < 1 := by
    rw [norm_smul, norm_inv]
    calc ‖μ‖⁻¹ * ‖koopmanCLM F‖ ≤ ‖μ‖⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left (norm_koopmanCLM_le_one F) (by positivity)
      _ = ‖μ‖⁻¹ := mul_one _
      _ < 1 := inv_lt_one_of_one_lt₀ hμ
  set S : C(X, ℂ) →L[ℂ] C(X, ℂ) := ∑' n : ℕ, (μ⁻¹) ^ n • (koopmanCLM F) ^ n
  have hS_eq : S = ↑(Units.oneSub (μ⁻¹ • koopmanCLM F) hlt)⁻¹ := by
    change (∑' n : ℕ, (μ⁻¹) ^ n • (koopmanCLM F) ^ n) = ∑' n : ℕ, (μ⁻¹ • koopmanCLM F) ^ n
    exact tsum_congr fun n ↦ (clm_smul_pow μ⁻¹ (koopmanCLM F) n).symm
  have hleft : (algebraMap ℂ (C(X, ℂ) →L[ℂ] C(X, ℂ)) μ - koopmanCLM F) * (μ⁻¹ • S) = 1 := by
    have hfac : algebraMap ℂ (C(X, ℂ) →L[ℂ] C(X, ℂ)) μ - koopmanCLM F =
        μ • (1 - μ⁻¹ • koopmanCLM F) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hμ0, one_smul, Algebra.algebraMap_eq_smul_one]
    rw [hfac, clm_smul_mul, clm_mul_smul, smul_smul, mul_inv_cancel₀ hμ0, one_smul, hS_eq]
    exact (Units.oneSub (μ⁻¹ • koopmanCLM F) hlt).mul_inv
  calc koopmanResolvent F μ
      = koopmanResolvent F μ * 1 := (mul_one _).symm
    _ = koopmanResolvent F μ *
          ((algebraMap ℂ (C(X, ℂ) →L[ℂ] C(X, ℂ)) μ - koopmanCLM F) * (μ⁻¹ • S)) := by
        rw [hleft]
    _ = (koopmanResolvent F μ *
          (algebraMap ℂ (C(X, ℂ) →L[ℂ] C(X, ℂ)) μ - koopmanCLM F)) * (μ⁻¹ • S) := by
        rw [mul_assoc]
    _ = 1 * (μ⁻¹ • S) := by rw [koopmanResolvent_mul_self F hμ]
    _ = μ⁻¹ • S := one_mul _

/-- Applying `koopmanResolvent F μ` to an observable $g \in C(X, \mathbb{C})$ expands as the
norm-convergent series $\mu^{-1} \sum_{n=0}^{\infty} \mu^{-n} \mathcal{K}^n g$. -/
theorem koopmanResolvent_apply_eq_tsum (F : C(X, X)) {μ : ℂ} (hμ : 1 < ‖μ‖) (g : C(X, ℂ)) :
    koopmanResolvent F μ g = μ⁻¹ • ∑' n : ℕ, (μ⁻¹) ^ n • ((koopmanCLM F) ^ n) g := by
  rw [koopmanResolvent_eq_tsum F hμ, FunLike.coe_smul, Pi.smul_apply]
  congr 1
  have hsum := summable_inv_pow_smul_koopmanCLM_pow F hμ
  have htsum := (ContinuousLinearMap.apply ℂ C(X, ℂ) g).map_tsum hsum
  simpa only [ContinuousLinearMap.apply_apply, FunLike.coe_smul, Pi.smul_apply] using htsum

/-- Summability of the observable-valued Neumann series
$\sum_{n=0}^{\infty} \mu^{-n} \mathcal{K}^n g$ in $C(X, \mathbb{C})$. -/
theorem summable_inv_pow_smul_koopmanCLM_pow_apply (F : C(X, X)) {μ : ℂ} (hμ : 1 < ‖μ‖)
    (g : C(X, ℂ)) :
    Summable fun n : ℕ ↦ (μ⁻¹) ^ n • ((koopmanCLM F) ^ n) g := by
  have hsum := summable_inv_pow_smul_koopmanCLM_pow F hμ
  simpa only [ContinuousLinearMap.apply_apply, FunLike.coe_smul, Pi.smul_apply] using
    (ContinuousLinearMap.apply ℂ C(X, ℂ) g).summable hsum

/-- Pointwise evaluation of the Koopman resolvent: for $\|\mu\| > 1$,
$((\mu I - \mathcal{K})^{-1} g)(x) = \mu^{-1} \sum_{n=0}^{\infty} \mu^{-n} g(F^{[n]}(x))$. -/
theorem koopmanResolvent_apply_eval_eq_tsum (F : C(X, X)) {μ : ℂ} (hμ : 1 < ‖μ‖)
    (g : C(X, ℂ)) (x : X) :
    koopmanResolvent F μ g x = μ⁻¹ * ∑' n : ℕ, (μ⁻¹) ^ n * g (F^[n] x) := by
  rw [koopmanResolvent_apply_eq_tsum F hμ g, ContinuousMap.smul_apply, smul_eq_mul]
  congr 1
  have hsum := summable_inv_pow_smul_koopmanCLM_pow_apply F hμ g
  let ev : C(X, ℂ) →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ f x
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1
      (fun f ↦ by simpa using ContinuousMap.norm_coe_le_norm f x)
  have htsum := ev.map_tsum hsum
  simpa only [ev, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    ContinuousMap.smul_apply, smul_eq_mul, koopmanCLM_pow_apply] using htsum

/-- Summability of the scalar pointwise Neumann series
$\sum_{n=0}^{\infty} \mu^{-n} g(F^{[n]}(x))$. -/
theorem summable_inv_pow_mul_apply_iterate (F : C(X, X)) {μ : ℂ} (hμ : 1 < ‖μ‖)
    (g : C(X, ℂ)) (x : X) :
    Summable fun n : ℕ ↦ (μ⁻¹) ^ n * g (F^[n] x) := by
  have hsum := summable_inv_pow_smul_koopmanCLM_pow_apply F hμ g
  let ev : C(X, ℂ) →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ f x
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1
      (fun f ↦ by simpa using ContinuousMap.norm_coe_le_norm f x)
  simpa only [ev, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    ContinuousMap.smul_apply, smul_eq_mul, koopmanCLM_pow_apply] using ev.summable hsum

/-- Explicit geometric tail bound for the $N$-th Neumann partial sum of
$(\mu I - \mathcal{K})^{-1} g$ when $\|\mu\| > 1$:
$\|(\mu I - \mathcal{K})^{-1} g - \mu^{-1} \sum_{n=0}^{N-1} \mu^{-n} \mathcal{K}^n g\|
\le \|g\| \|\mu\|^{-N} / (\|\mu\| - 1)$. -/
theorem norm_koopmanResolvent_sub_partialSum_le (F : C(X, X)) {μ : ℂ} (hμ : 1 < ‖μ‖)
    (g : C(X, ℂ)) (N : ℕ) :
    ‖koopmanResolvent F μ g -
      μ⁻¹ • ∑ n ∈ Finset.range N, (μ⁻¹) ^ n • ((koopmanCLM F) ^ n) g‖ ≤
      ‖g‖ * (‖μ‖⁻¹) ^ N / (‖μ‖ - 1) := by
  have hsum := summable_inv_pow_smul_koopmanCLM_pow_apply F hμ g
  rw [koopmanResolvent_apply_eq_tsum F hμ g, ← smul_sub, norm_smul, norm_inv]
  have htail :
      (∑' n : ℕ, (μ⁻¹) ^ n • ((koopmanCLM F) ^ n) g) -
        ∑ n ∈ Finset.range N, (μ⁻¹) ^ n • ((koopmanCLM F) ^ n) g =
      ∑' k : ℕ, (μ⁻¹) ^ (k + N) • ((koopmanCLM F) ^ (k + N)) g := by
    rw [← hsum.sum_add_tsum_nat_add N, add_sub_cancel_left]
  rw [htail]
  have hbound_sum : Summable fun k : ℕ ↦ (‖μ‖⁻¹) ^ (k + N) * ‖g‖ := by
    have hlt : ‖μ‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hμ
    have h0 : 0 ≤ ‖μ‖⁻¹ := by positivity
    simpa [pow_add, mul_assoc] using
      ((summable_geometric_of_lt_one h0 hlt).mul_right ((‖μ‖⁻¹) ^ N * ‖g‖))
  have hterm : ∀ k : ℕ,
      ‖(μ⁻¹) ^ (k + N) • ((koopmanCLM F) ^ (k + N)) g‖ ≤ (‖μ‖⁻¹) ^ (k + N) * ‖g‖ := fun k ↦ by
    rw [norm_smul, norm_pow, norm_inv]
    exact mul_le_mul_of_nonneg_left (norm_koopmanCLM_pow_apply_le F (k + N) g) (by positivity)
  have htsum_le : ‖∑' k : ℕ, (μ⁻¹) ^ (k + N) • ((koopmanCLM F) ^ (k + N)) g‖ ≤
      ∑' k : ℕ, (‖μ‖⁻¹) ^ (k + N) * ‖g‖ :=
    norm_tsum_le_tsum_norm (hbound_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm) |>.trans
      (Summable.tsum_le_tsum hterm (hbound_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm)
        hbound_sum)
  have hgeom_val :
      (∑' k : ℕ, (‖μ‖⁻¹) ^ (k + N) * ‖g‖) = (1 - ‖μ‖⁻¹)⁻¹ * ((‖μ‖⁻¹) ^ N * ‖g‖) := by
    have hlt : ‖μ‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hμ
    have h0 : 0 ≤ ‖μ‖⁻¹ := by positivity
    calc ∑' k : ℕ, (‖μ‖⁻¹) ^ (k + N) * ‖g‖
        = ∑' k : ℕ, (‖μ‖⁻¹) ^ k * ((‖μ‖⁻¹) ^ N * ‖g‖) := by
            congr 1; ext k; rw [pow_add, mul_assoc]
      _ = (∑' k : ℕ, (‖μ‖⁻¹) ^ k) * ((‖μ‖⁻¹) ^ N * ‖g‖) := tsum_mul_right
      _ = (1 - ‖μ‖⁻¹)⁻¹ * ((‖μ‖⁻¹) ^ N * ‖g‖) := by rw [tsum_geometric_of_lt_one h0 hlt]
  have hμpos : 0 < ‖μ‖ := zero_lt_one.trans hμ
  have hsubpos : 0 < ‖μ‖ - 1 := sub_pos.mpr hμ
  calc ‖μ‖⁻¹ * ‖∑' k : ℕ, (μ⁻¹) ^ (k + N) • ((koopmanCLM F) ^ (k + N)) g‖
      ≤ ‖μ‖⁻¹ * ((1 - ‖μ‖⁻¹)⁻¹ * ((‖μ‖⁻¹) ^ N * ‖g‖)) :=
        mul_le_mul_of_nonneg_left (htsum_le.trans_eq hgeom_val) (by positivity)
    _ = ‖g‖ * (‖μ‖⁻¹) ^ N / (‖μ‖ - 1) := by
        field_simp [hμpos.ne', hsubpos.ne', (sub_pos.mpr (inv_lt_one_of_one_lt₀ hμ)).ne']

/-- Operator-norm bound on `koopmanResolvent F μ g`:
$\|(\mu I - \mathcal{K})^{-1} g\| \le \|g\| / (\|\mu\| - 1)$. -/
theorem norm_koopmanResolvent_apply_le (F : C(X, X)) {μ : ℂ} (hμ : 1 < ‖μ‖) (g : C(X, ℂ)) :
    ‖koopmanResolvent F μ g‖ ≤ ‖g‖ / (‖μ‖ - 1) := by
  simpa using norm_koopmanResolvent_sub_partialSum_le F hμ g 0

end KoopmanOperator

/-! ### 3. Clopen indicators and symbolic set-to-set reachability -/

section ClopenIndicator

variable {X : Type*} [TopologicalSpace X]

/-- The continuous characteristic observable $\chi_A \in C(X, \mathbb{C})$ of a clopen subset
$A \subseteq X$, taking value $1$ on $A$ and $0$ outside $A$. -/
noncomputable def clopenIndicator {A : Set X} (hA : IsClopen A) : C(X, ℂ) where
  toFun := by classical exact A.indicator (fun _ ↦ (1 : ℂ))
  continuous_toFun := by
    classical
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    by_cases hx : x ∈ A
    · have hEq : A.indicator (fun _ ↦ (1 : ℂ)) =ᶠ[𝓝 x] fun _ ↦ (1 : ℂ) := by
        filter_upwards [hA.isOpen.mem_nhds hx] with y hy
        exact Set.indicator_of_mem hy _
      exact (continuousAt_const (y := (1 : ℂ))).congr hEq.symm
    · have hEq : A.indicator (fun _ ↦ (1 : ℂ)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℂ) := by
        filter_upwards [hA.isClosed.isOpen_compl.mem_nhds hx] with y hy
        exact Set.indicator_of_notMem hy _
      exact (continuousAt_const (y := (0 : ℂ))).congr hEq.symm

/-- Definitional formula for `clopenIndicator`. -/
theorem clopenIndicator_def {A : Set X} (hA : IsClopen A) (x : X) :
    clopenIndicator hA x = by classical exact A.indicator (fun _ ↦ (1 : ℂ)) x := rfl

/-- Evaluation of `clopenIndicator hA` at a point inside $A$. -/
@[simp, grind =]
theorem clopenIndicator_of_mem {A : Set X} (hA : IsClopen A) {x : X} (hx : x ∈ A) :
    clopenIndicator hA x = 1 := by
  classical simp [clopenIndicator_def, hx]

/-- Evaluation of `clopenIndicator hA` at a point outside $A$. -/
@[simp, grind =]
theorem clopenIndicator_of_notMem {A : Set X} (hA : IsClopen A) {x : X} (hx : x ∉ A) :
    clopenIndicator hA x = 0 := by
  classical simp [clopenIndicator_def, hx]

/-- For a real scalar $\mu > 1$ and clopen set $B \subseteq X$, the resolvent observable
$(\mu I - \mathcal{K})^{-1} \chi_B$ is nonzero at $x$ if and only if the forward orbit of $x$
under $F$ eventually enters $B$. -/
theorem koopmanResolvent_clopenIndicator_ne_zero_iff [CompactSpace X] (F : C(X, X))
    {μ : ℝ} (hμ : 1 < μ) {B : Set X} (hB : IsClopen B) (x : X) :
    koopmanResolvent F (μ : ℂ) (clopenIndicator hB) x ≠ 0 ↔ ∃ t : ℕ, F^[t] x ∈ B := by
  classical
  have hμpos : 0 < μ := zero_lt_one.trans hμ
  have hnorm : 1 < ‖(μ : ℂ)‖ := by rwa [Complex.norm_real, Real.norm_of_nonneg hμpos.le]
  rw [koopmanResolvent_apply_eval_eq_tsum F hnorm (clopenIndicator hB) x]
  have hreal_term : ∀ n : ℕ,
      (((μ : ℂ)⁻¹) ^ n * clopenIndicator hB (F^[n] x)) =
        (((μ⁻¹) ^ n * (if F^[n] x ∈ B then (1 : ℝ) else 0) : ℝ) : ℂ) := fun n ↦ by
    by_cases hmem : F^[n] x ∈ B <;> simp [hmem]
  have hsum_real : Summable fun n : ℕ ↦ (μ⁻¹) ^ n * (if F^[n] x ∈ B then (1 : ℝ) else 0) := by
    have hgeom : Summable fun n : ℕ ↦ (μ⁻¹) ^ n :=
      summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hμ)
    refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) hgeom
    · split_ifs <;> positivity
    · by_cases hmem : F^[n] x ∈ B
      · simp [hmem]
      · simp only [hmem, ↓reduceIte, mul_zero]; positivity
  have htsum_cast :
      (∑' n : ℕ, ((μ : ℂ)⁻¹) ^ n * clopenIndicator hB (F^[n] x)) =
        ((∑' n : ℕ, (μ⁻¹) ^ n * (if F^[n] x ∈ B then (1 : ℝ) else 0) : ℝ) : ℂ) := by
    simp_rw [hreal_term]
    exact Complex.ofReal_tsum _ |>.symm
  rw [htsum_cast, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_ne_zero,
    mul_ne_zero_iff]
  have hinv_ne : μ⁻¹ ≠ 0 := inv_ne_zero hμpos.ne'
  rw [and_iff_right hinv_ne]
  constructor
  · intro hne
    by_contra hnone
    push Not at hnone
    have hzero : ∀ n : ℕ, (μ⁻¹) ^ n * (if F^[n] x ∈ B then (1 : ℝ) else 0) = 0 := fun n ↦ by
      simp [hnone n]
    exact hne (by simp_rw [hzero]; exact tsum_zero)
  · rintro ⟨t, ht⟩
    have hpos : 0 < (μ⁻¹) ^ t * (if F^[t] x ∈ B then (1 : ℝ) else 0) := by
      simp only [ht, ↓reduceIte, mul_one]; positivity
    have hle : (μ⁻¹) ^ t * (if F^[t] x ∈ B then (1 : ℝ) else 0) ≤
        ∑' n : ℕ, (μ⁻¹) ^ n * (if F^[n] x ∈ B then (1 : ℝ) else 0) :=
      hsum_real.le_tsum t fun n _ ↦ by split_ifs <;> positivity
    exact (hpos.trans_le hle).ne'

/-- For a real scalar $\mu > 1$ and clopen sets $A, B \subseteq X$, the product observable
$\chi_A \cdot (\mu I - \mathcal{K})^{-1} \chi_B$ is nonzero in $C(X, \mathbb{C})$ if and only
if some orbit starting in $A$ eventually visits $B$. -/
theorem clopenIndicator_mul_koopmanResolvent_ne_zero_iff [CompactSpace X] (F : C(X, X))
    {μ : ℝ} (hμ : 1 < μ) {A B : Set X} (hA : IsClopen A) (hB : IsClopen B) :
    clopenIndicator hA * koopmanResolvent F (μ : ℂ) (clopenIndicator hB) ≠ 0 ↔
      ∃ x ∈ A, ∃ t : ℕ, F^[t] x ∈ B := by
  constructor
  · intro hne
    have hex : ∃ x : X,
        (clopenIndicator hA * koopmanResolvent F (μ : ℂ) (clopenIndicator hB)) x ≠ 0 := by
      by_contra hall; push Not at hall
      exact hne (ContinuousMap.ext hall)
    obtain ⟨x, hx⟩ := hex
    rw [ContinuousMap.mul_apply, mul_ne_zero_iff] at hx
    have hxA : x ∈ A := by
      by_contra hnot
      exact hx.1 (clopenIndicator_of_notMem hA hnot)
    exact ⟨x, hxA, (koopmanResolvent_clopenIndicator_ne_zero_iff F hμ hB x).mp hx.2⟩
  · rintro ⟨x, hxA, t, ht⟩ hzero
    have hev := congrArg (fun f : C(X, ℂ) ↦ f x) hzero
    rw [ContinuousMap.mul_apply, ContinuousMap.zero_apply, clopenIndicator_of_mem hA hxA,
      one_mul] at hev
    exact (koopmanResolvent_clopenIndicator_ne_zero_iff F hμ hB x).mpr ⟨t, ht⟩ hev

end ClopenIndicator

/-! ### 4. Sign-sharpness counterexample for $\mu < -1$ on Cantor space -/

/-- Counterexample showing that the clopen resolvent-reachability equivalence fails for negative
rational $\mu < -1$ (specifically $\mu = -3/2$, which satisfies $|\mu| = 3/2 > 1$): on the
Cantor space $X = (\mathbb{N} \to \mathrm{Fin}\,3)$ there exist a continuous map $F : C(X, X)$
and nonempty clopen cylinders $A, B \subseteq X$ such that every orbit starting in $A$ reaches
$B$ in one step, yet $\chi_A \cdot (\mu I - \mathcal{K})^{-1} \chi_B = 0$ identically due to
alternating-sign cancellation in the Neumann series. -/
theorem exists_neg_lambda_reachability_cancellation :
    ∃ (F : C(ℕ → Fin 3, ℕ → Fin 3)) (A B : Set (ℕ → Fin 3))
      (hA : IsClopen A) (hB : IsClopen B) (μ : ℚ),
      1 < |(μ : ℝ)| ∧
      (∃ x ∈ A, ∃ t : ℕ, F^[t] x ∈ B) ∧
      clopenIndicator hA * koopmanResolvent F ((μ : ℝ) : ℂ) (clopenIndicator hB) = 0 := by
  classical
  let r : ℝ := 2 / 3
  have hr_pos : 0 < r := by norm_num [r]
  have hr_lt : r < 1 := by norm_num [r]
  let U : ℕ → ℝ := fun n ↦ if Even n then r ^ n / (1 - r ^ 2) else r ^ (n + 1) / (1 - r ^ 2)
  let L : ℕ → ℝ := fun n ↦ if Even n then -(r ^ (n + 1) / (1 - r ^ 2)) else -(r ^ n / (1 - r ^ 2))
  have h1r2 : (0 : ℝ) < 1 - r ^ 2 := by norm_num [r]
  let step : ℕ → ℝ → Bool × ℝ := fun n y ↦
    if Even n then
      if y ≤ U (n + 1) then (false, y) else (true, y - r ^ n)
    else
      if L (n + 1) ≤ y then (false, y) else (true, y + r ^ n)
  let recState : ℕ → ℝ := fun n ↦ Nat.rec (-1 : ℝ) (fun k y ↦ (step (k + 1) y).2) n
  let c : ℕ → Bool := fun n ↦
    match n with
    | 0 => true
    | k + 1 => (step (k + 1) (recState k)).1
  have hstep_ev_le : ∀ (k : ℕ), Even (k + 1) → recState k ≤ U (k + 2) →
      step (k + 1) (recState k) = (false, recState k) := fun k hev hle ↦ by
    simp only [step, hev, ↓reduceIte]
    exact ite_eq_left_iff.mpr fun h ↦ absurd hle h
  have hstep_ev_gt : ∀ (k : ℕ), Even (k + 1) → U (k + 2) < recState k →
      step (k + 1) (recState k) = (true, recState k - r ^ (k + 1)) := fun k hev hgt ↦ by
    simp only [step, hev, ↓reduceIte]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hgt)
  have hstep_od_le : ∀ (k : ℕ), ¬ Even (k + 1) → L (k + 2) ≤ recState k →
      step (k + 1) (recState k) = (false, recState k) := fun k hev hle ↦ by
    simp only [step, hev, ↓reduceIte]
    exact ite_eq_left_iff.mpr fun h ↦ absurd hle h
  have hstep_od_gt : ∀ (k : ℕ), ¬ Even (k + 1) → recState k < L (k + 2) →
      step (k + 1) (recState k) = (true, recState k + r ^ (k + 1)) := fun k hev hlt ↦ by
    simp only [step, hev, ↓reduceIte]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlt)
  have hbounds : ∀ n : ℕ, L (n + 1) ≤ recState n ∧ recState n ≤ U (n + 1) := by
    intro n
    induction n with
    | zero =>
      simp only [recState, L, U, r]
      norm_num
    | succ k ih =>
      rcases ih with ⟨hL, hU⟩
      change L (k + 2) ≤ (step (k + 1) (recState k)).2 ∧ (step (k + 1) (recState k)).2 ≤ U (k + 2)
      by_cases hev : Even (k + 1)
      · have hodd : ¬ Even (k + 2) := by
          rw [Nat.even_add_one]; push Not; exact hev
        have hL_eq : L (k + 2) = L (k + 1) := by
          simp only [L, hev, hodd, ↓reduceIte]
        have hU_rel : U (k + 1) = r ^ (k + 1) + U (k + 2) := by
          simp only [U, hev, hodd, ↓reduceIte]
          have hpow : r ^ (k + 2 + 1) = r ^ (k + 1) * r ^ 2 := by ring
          rw [hpow]; field_simp [h1r2.ne']; ring
        have hoverlap : L (k + 2) + r ^ (k + 1) ≤ U (k + 2) := by
          simp only [L, U, hodd, ↓reduceIte]
          rw [show r ^ (k + 2) = r ^ (k + 1) * r by ring,
            show r ^ (k + 2 + 1) = r ^ (k + 1) * r ^ 2 by ring]
          have hcoeff : -(r / (1 - r ^ 2)) + 1 ≤ r ^ 2 / (1 - r ^ 2) := by norm_num [r]
          have hpow_pos : 0 ≤ r ^ (k + 1) := by positivity
          have hmul := mul_le_mul_of_nonneg_left hcoeff hpow_pos
          linarith [show r ^ (k + 1) * (-(r / (1 - r ^ 2)) + 1) =
            -(r ^ (k + 1) * r / (1 - r ^ 2)) + r ^ (k + 1) by ring,
            show r ^ (k + 1) * (r ^ 2 / (1 - r ^ 2)) = r ^ (k + 1) * r ^ 2 / (1 - r ^ 2) by ring]
        rcases le_or_gt (recState k) (U (k + 2)) with hle | hgt
        · rw [hstep_ev_le k hev hle]
          exact ⟨hL_eq ▸ hL, hle⟩
        · rw [hstep_ev_gt k hev hgt]
          exact ⟨by linarith, by linarith⟩
      · have hev2 : Even (k + 2) := by
          rwa [Nat.even_add_one]
        have hU_eq : U (k + 2) = U (k + 1) := by
          simp only [U, hev, hev2, ↓reduceIte]
        have hL_rel : L (k + 1) = L (k + 2) - r ^ (k + 1) := by
          simp only [L, hev, hev2, ↓reduceIte]
          have hpow : r ^ (k + 2 + 1) = r ^ (k + 1) * r ^ 2 := by ring
          rw [hpow]; field_simp [h1r2.ne']; ring
        have hoverlap : L (k + 2) ≤ U (k + 2) - r ^ (k + 1) := by
          simp only [L, U, hev2, ↓reduceIte]
          rw [show r ^ (k + 2) = r ^ (k + 1) * r by ring,
            show r ^ (k + 2 + 1) = r ^ (k + 1) * r ^ 2 by ring]
          have hcoeff : -(r ^ 2 / (1 - r ^ 2)) ≤ r / (1 - r ^ 2) - 1 := by norm_num [r]
          have hpow_pos : 0 ≤ r ^ (k + 1) := by positivity
          have hmul := mul_le_mul_of_nonneg_left hcoeff hpow_pos
          linarith [show r ^ (k + 1) * (-(r ^ 2 / (1 - r ^ 2))) =
            -(r ^ (k + 1) * r ^ 2 / (1 - r ^ 2)) by ring,
            show r ^ (k + 1) * (r / (1 - r ^ 2) - 1) =
              r ^ (k + 1) * r / (1 - r ^ 2) - r ^ (k + 1) by ring]
        rcases le_or_gt (L (k + 2)) (recState k) with hle | hlt
        · rw [hstep_od_le k hev hle]
          exact ⟨hle, hU_eq ▸ hU⟩
        · rw [hstep_od_gt k hev hlt]
          exact ⟨by linarith, by linarith⟩
  have hpartial : ∀ N : ℕ,
      (∑ n ∈ Finset.range (N + 1), (-r) ^ n * (if c n then (1 : ℝ) else 0)) = -recState N := by
    intro N
    induction N with
    | zero =>
      simp [c, recState]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      change -recState k + (-r) ^ (k + 1) * (if (step (k + 1) (recState k)).1 then 1 else 0) =
        -(step (k + 1) (recState k)).2
      by_cases hev : Even (k + 1)
      · have hpow : (-r) ^ (k + 1) = r ^ (k + 1) := hev.neg_pow r
        rw [hpow]
        rcases le_or_gt (recState k) (U (k + 2)) with hle | hgt
        · rw [hstep_ev_le k hev hle]; simp
        · rw [hstep_ev_gt k hev hgt]; simp; ring
      · have hodd : Odd (k + 1) := Nat.not_even_iff_odd.mp hev
        have hpow : (-r) ^ (k + 1) = -(r ^ (k + 1)) := hodd.neg_pow r
        rw [hpow]
        rcases le_or_gt (L (k + 2)) (recState k) with hle | hlt
        · rw [hstep_od_le k hev hle]; simp
        · rw [hstep_od_gt k hev hlt]; simp; ring
  have hrec_tendsto : Tendsto recState atTop (𝓝 0) := by
    have hU_tend : Tendsto (fun n : ℕ ↦ r ^ (n + 1) / (1 - r ^ 2)) atTop (𝓝 0) := by
      have ht : Tendsto (fun n : ℕ ↦ r ^ (n + 1)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt).comp (tendsto_add_atTop_nat 1)
      simpa using ht.div_const (1 - r ^ 2)
    have hL_tend : Tendsto (fun n : ℕ ↦ -(r ^ (n + 1) / (1 - r ^ 2))) atTop (𝓝 0) := by
      simpa using hU_tend.neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hL_tend hU_tend (fun n ↦ ?_) (fun n ↦ ?_)
    · have h1 := (hbounds n).1
      dsimp only [L] at h1
      split_ifs at h1
      · have hle : r ^ (n + 2) ≤ r ^ (n + 1) := by
          rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) hr_lt.le
        have hdiv : r ^ (n + 2) / (1 - r ^ 2) ≤ r ^ (n + 1) / (1 - r ^ 2) :=
          div_le_div_of_nonneg_right hle h1r2.le
        linarith
      · exact h1
    · have h2 := (hbounds n).2
      dsimp only [U] at h2
      split_ifs at h2
      · exact h2
      · have hle : r ^ (n + 2) ≤ r ^ (n + 1) := by
          rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) hr_lt.le
        have hdiv : r ^ (n + 2) / (1 - r ^ 2) ≤ r ^ (n + 1) / (1 - r ^ 2) :=
          div_le_div_of_nonneg_right hle h1r2.le
        linarith
  have hsum_c : Summable fun n : ℕ ↦ (-r) ^ n * (if c n then (1 : ℝ) else 0) := by
    have hgeom : Summable fun n : ℕ ↦ r ^ n :=
      summable_geometric_of_lt_one hr_pos.le hr_lt
    refine Summable.of_norm_bounded hgeom fun n ↦ ?_
    rw [norm_mul, norm_pow, Real.norm_eq_abs, abs_neg, abs_of_pos hr_pos]
    by_cases hcn : c n = true
    · simp [hcn]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcn, norm_zero, mul_zero]; positivity
  have htsum_zero : (∑' n : ℕ, (-r) ^ n * (if c n then (1 : ℝ) else 0)) = 0 := by
    have h1 := hsum_c.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1),
        (-r) ^ n * (if c n then (1 : ℝ) else 0)) atTop (𝓝 0) := by
      simp_rw [hpartial]
      simpa using hrec_tendsto.neg
    exact tendsto_nhds_unique h1 h2
  let c3 : ℕ → Fin 3 := fun n ↦ if c n then (1 : Fin 3) else (0 : Fin 3)
  have hc3_ne2 : ∀ n : ℕ, c3 n ≠ (2 : Fin 3) := fun n ↦ by
    dsimp only [c3]; split_ifs <;> decide
  have hc3_zero : c3 0 = (1 : Fin 3) := by
    simp [c3, c]
  let A : Set (ℕ → Fin 3) := PiNat.wordCylinder [(2 : Fin 3)]
  let B : Set (ℕ → Fin 3) := PiNat.wordCylinder [(1 : Fin 3)]
  have hA : IsClopen A := PiNat.isClopen_wordCylinder [(2 : Fin 3)]
  have hB : IsClopen B := PiNat.isClopen_wordCylinder [(1 : Fin 3)]
  let F : C(ℕ → Fin 3, ℕ → Fin 3) :=
    { toFun := fun y ↦ if y 0 = (2 : Fin 3) then c3 else fun n ↦ y (n + 1)
      continuous_toFun := by
        refine continuous_iff_continuousAt.mpr fun y ↦ ?_
        have hA_eq : A = {z : ℕ → Fin 3 | z 0 = (2 : Fin 3)} := by
          ext z; rw [PiNat.mem_wordCylinder_iff]
          constructor
          · intro h; simpa using h 0 (by simp)
          · intro h0 i hi
            have hi0 : i = 0 := by simp at hi; omega
            subst hi0; simpa using h0
        have hAc_eq : Aᶜ = {z : ℕ → Fin 3 | z 0 ≠ (2 : Fin 3)} := by
          rw [hA_eq]; rfl
        have hopen2 : IsOpen {z : ℕ → Fin 3 | z 0 = (2 : Fin 3)} := hA_eq ▸ hA.isOpen
        have hopen_ne2 : IsOpen {z : ℕ → Fin 3 | z 0 ≠ (2 : Fin 3)} :=
          hAc_eq ▸ hA.isClosed.isOpen_compl
        by_cases hy : y 0 = (2 : Fin 3)
        · have hEq : (fun z : ℕ → Fin 3 ↦ if z 0 = 2 then c3 else fun n ↦ z (n + 1)) =ᶠ[𝓝 y]
              fun _ ↦ c3 := by
            filter_upwards [hopen2.mem_nhds hy] with z hz
            simp [hz]
          exact continuousAt_const.congr hEq.symm
        · have hEq : (fun z : ℕ → Fin 3 ↦ if z 0 = 2 then c3 else fun n ↦ z (n + 1)) =ᶠ[𝓝 y]
              fun z n ↦ z (n + 1) := by
            filter_upwards [hopen_ne2.mem_nhds hy] with z hz
            simp [hz]
          have hcont : Continuous (fun (z : ℕ → Fin 3) (n : ℕ) ↦ z (n + 1)) :=
            continuous_pi fun n ↦ continuous_apply (n + 1)
          exact hcont.continuousAt.congr hEq.symm }
  have hiter_c3 : ∀ n : ℕ, F^[n] c3 = fun k ↦ c3 (k + n) := by
    intro n
    induction n with
    | zero => ext k; simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      change (if c3 (0 + n) = 2 then c3 else fun k ↦ c3 (k + 1 + n)) = fun k ↦ c3 (k + (n + 1))
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (hc3_ne2 (0 + n)))]
      ext k
      have hk : k + 1 + n = k + (n + 1) := by omega
      rw [hk]
  have hiter_A : ∀ x ∈ A, ∀ n : ℕ, F^[n + 1] x = fun k ↦ c3 (k + n) := by
    intro x hx n
    have hx0 : x 0 = (2 : Fin 3) := by
      have := (PiNat.mem_wordCylinder_iff.mp hx) 0 (by simp)
      simpa using this
    rw [Function.iterate_succ_apply]
    have hFx : F x = c3 := by
      change (if x 0 = 2 then c3 else _) = c3
      exact ite_eq_left_iff.mpr fun h ↦ absurd hx0 h
    rw [hFx, hiter_c3 n]
  refine ⟨F, A, B, hA, hB, (-3 / 2 : ℚ), ?_, ?_, ?_⟩
  · norm_num
  · refine ⟨fun _ ↦ (2 : Fin 3), ?_, 1, ?_⟩
    · exact PiNat.mem_wordCylinder_iff.mpr fun i hi ↦ by
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0; rfl
    · have hxA : (fun _ : ℕ ↦ (2 : Fin 3)) ∈ A :=
        PiNat.mem_wordCylinder_iff.mpr fun i hi ↦ by
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0; rfl
      rw [hiter_A _ hxA 0]
      exact PiNat.mem_wordCylinder_iff.mpr fun i hi ↦ by
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0; simpa using hc3_zero
  · ext x
    rw [ContinuousMap.mul_apply, ContinuousMap.zero_apply]
    by_cases hxA : x ∈ A
    · rw [clopenIndicator_of_mem hA hxA, one_mul]
      have hnorm : 1 < ‖(((-3 / 2 : ℚ) : ℝ) : ℂ)‖ := by norm_num
      rw [koopmanResolvent_apply_eval_eq_tsum F hnorm (clopenIndicator hB) x]
      have hsum_ev := summable_inv_pow_mul_apply_iterate F hnorm (clopenIndicator hB) x
      rw [hsum_ev.tsum_eq_zero_add]
      have hx_notB : x ∉ B := by
        intro hxB
        have h1 := (PiNat.mem_wordCylinder_iff.mp hxA) 0 (by simp)
        have h2 := (PiNat.mem_wordCylinder_iff.mp hxB) 0 (by simp)
        simp only [List.getElem_cons_zero] at h1 h2
        rw [h1] at h2
        exact absurd h2 (by decide)
      rw [Function.iterate_zero_apply, clopenIndicator_of_notMem hB hx_notB, mul_zero, zero_add]
      have hinv_eq : ((((-3 / 2 : ℚ) : ℝ) : ℂ)⁻¹) = ((-r : ℝ) : ℂ) := by
        dsimp only [r]; push_cast; norm_num
      have hterm_eq : ∀ n : ℕ,
          (((((-3 / 2 : ℚ) : ℝ) : ℂ)⁻¹) ^ (n + 1) * clopenIndicator hB (F^[n + 1] x)) =
            ((-r : ℝ) : ℂ) * (((-r) ^ n * (if c n then (1 : ℝ) else 0) : ℝ) : ℂ) := fun n ↦ by
        rw [hinv_eq, pow_succ', hiter_A x hxA n]
        have hmemB : (fun k ↦ c3 (k + n)) ∈ B ↔ c n = true := by
          rw [PiNat.mem_wordCylinder_iff]
          constructor
          · intro h
            have h0 := h 0 (by simp)
            simp only [zero_add, List.getElem_cons_zero, c3] at h0
            cases hc : c n
            · simp [hc] at h0
            · rfl
          · intro hcn i hi
            have hi0 : i = 0 := by simp at hi; omega
            subst hi0
            simp [c3, hcn]
        by_cases hcn : c n = true
        · have hmem : (fun k ↦ c3 (k + n)) ∈ B := hmemB.mpr hcn
          rw [clopenIndicator_of_mem hB hmem, hcn]
          simp
        · have hnot : (fun k ↦ c3 (k + n)) ∉ B := mt hmemB.mp hcn
          rw [clopenIndicator_of_notMem hB hnot]
          simp [hcn]
      simp_rw [hterm_eq]
      rw [tsum_mul_left, ← Complex.ofReal_tsum, htsum_zero]
      simp
    · rw [clopenIndicator_of_notMem hA hxA, zero_mul]

/-- Concrete witness on Cantor space $X = (\mathbb{N} \to \mathrm{Bool})$ showing that the prefactor
in the Neumann expansion of $g_a \cdot (\mu I - \mathcal{K})^{-1} g_b$ is $\mu^{-1}$ rather than
$\mu$: for $F = \mathrm{id}$, $\mu = 2$, and $g_a = g_b = 1$, one has
$g_a \cdot (\mu I - \mathcal{K})^{-1} g_b = 1$, whereas
$\mu \sum_{n=0}^{\infty} g_a \cdot (\mu^{-1} \mathcal{K})^n g_b = 4 \neq 1$. -/
theorem exists_neumann_prefactor_discrepancy :
    ∃ (F : C(ℕ → Bool, ℕ → Bool)) (ga gb : C(ℕ → Bool, ℂ)) (μ : ℚ),
      1 < |(μ : ℝ)| ∧
      ga * koopmanResolvent F ((μ : ℝ) : ℂ) gb ≠
        ((μ : ℝ) : ℂ) •
          ∑' n : ℕ, ga * ((((μ : ℝ) : ℂ)⁻¹) ^ n • ((koopmanCLM F) ^ n) gb) := by
  let F : C(ℕ → Bool, ℕ → Bool) := ContinuousMap.id (ℕ → Bool)
  refine ⟨F, 1, 1, 2, by norm_num, fun heq ↦ ?_⟩
  have hnorm : 1 < ‖(((2 : ℚ) : ℝ) : ℂ)‖ := by norm_num
  have hpow1 : ∀ n : ℕ, ((koopmanCLM F) ^ n) (1 : C(ℕ → Bool, ℂ)) = 1 := fun n ↦ by
    ext x; simp [F]
  have hpt := congrArg (fun f : C(ℕ → Bool, ℂ) ↦ f (fun _ ↦ false)) heq
  rw [one_mul, koopmanResolvent_apply_eval_eq_tsum F hnorm 1 (fun _ ↦ false),
    ContinuousMap.smul_apply, smul_eq_mul] at hpt
  have htsum_lhs : (∑' n : ℕ, (((2 : ℚ) : ℝ) : ℂ)⁻¹ ^ n * (1 : C(ℕ → Bool, ℂ))
      (F^[n] (fun _ ↦ false))) = 2 := by
    have hgeom : (∑' n : ℕ, ((2 : ℝ)⁻¹) ^ n) = 2 := by
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    have hterm : ∀ n : ℕ, (((2 : ℚ) : ℝ) : ℂ)⁻¹ ^ n *
        (1 : C(ℕ → Bool, ℂ)) (F^[n] (fun _ ↦ false)) = ((((2 : ℝ)⁻¹) ^ n : ℝ) : ℂ) := fun n ↦ by
      push_cast; simp
    simp_rw [hterm]
    rw [← Complex.ofReal_tsum, hgeom]
    norm_num
  have htsum_rhs : ((∑' n : ℕ, (1 : C(ℕ → Bool, ℂ)) *
      ((((2 : ℚ) : ℝ) : ℂ)⁻¹ ^ n • ((koopmanCLM F) ^ n) 1)) (fun _ ↦ false)) = 2 := by
    simp_rw [one_mul, hpow1]
    have hsum : Summable fun n : ℕ ↦
        ((((2 : ℚ) : ℝ) : ℂ)⁻¹ ^ n • (1 : C(ℕ → Bool, ℂ))) := by
      simpa only [hpow1] using summable_inv_pow_smul_koopmanCLM_pow_apply F hnorm 1
    let ev : C(ℕ → Bool, ℂ) →L[ℂ] ℂ :=
      LinearMap.mkContinuous
        { toFun := fun f ↦ f (fun _ ↦ false)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
        1 (fun f ↦ by simpa using ContinuousMap.norm_coe_le_norm f (fun _ ↦ false))
    have hev := ev.map_tsum hsum
    have hval : (∑' n : ℕ, ev ((((2 : ℚ) : ℝ) : ℂ)⁻¹ ^ n • (1 : C(ℕ → Bool, ℂ)))) = 2 := by
      simpa [ev] using htsum_lhs
    simpa [ev] using hev.trans hval
  rw [htsum_lhs, htsum_rhs] at hpt
  norm_num at hpt

end Papers.arxiv_2510_05863
