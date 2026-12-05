module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christoph Aistleitner, Zakhar Kabluchko, Joscha Prochno, "Arithmetic sensitivity of cumulant growth
in lacunary sums: transcendental versus algebraic ratio limits", arXiv:2512.15501 (v1),
https://arxiv.org/abs/2512.15501v1. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2512_15501/README.md. -/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Integral
public import PaperLib.Probability.Distributions.EquilibriumArcsine
public import PaperLib.Probability.Moments.Cumulant
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# Lacunary Trigonometric Sums, Independent Model, and Moment Formulas

This module formalizes the foundational objects and identities from Section 1.1 and Section 5.1 of
Aistleitner, Kabluchko, and Prochno (`arXiv:2512.15501v1`):

1. **Lacunary sums and the independent model**: partial sums
   $S_{p,q}(\omega) = \sum_{k=p}^q \cos(2 \pi a_k \omega)$ and $S_n = S_{1,n}$ on the canonical unit
   uniform probability space `TauCeti.Probability.uniformMeasure 0 1`, together with the independent
   model $\widetilde{S}_{p,q}(u) = \sum_{k=p}^q \cos(2 \pi a_k u_k)$ and
   $\widetilde{S}_n = \widetilde{S}_{1,n}$ on the countably infinite product probability space
   `indepUniformMeasure = Measure.infinitePi (fun _ : ℕ ↦ uniformMeasure 0 1)`.
2. **Arcsine distribution and modified Bessel MGF**: for every integer $a \ge 1$, the pushforward
   of `uniformMeasure 0 1` under $\omega \mapsto \cos(2 \pi a \omega)$ equals
   `ProbabilityTheory.equilibriumArcsineMeasure`, whose moment-generating function is the modified
   Bessel function $I_0(t) = \sum_{j=0}^\infty (t/2)^{2j} / (j!)^2
   = \pi^{-1} \int_0^\pi e^{t\cos u}\,du$.
   Consequently, the independent-model cumulants satisfy
   $\widetilde{\kappa}_m = \frac{d^m}{dt^m}\log I_0(t)\big|_{t=0}$ and
   $\kappa_m(\widetilde{S}_n) = n \widetilde{\kappa}_m$.
3. **Parity vanishing and exact low-order cumulants**: odd cumulants $\widetilde{\kappa}_{2j+1}$
   vanish, raw moments of $\cos(2\pi \omega)$ equal $\binom{2j}{j} / 4^j$ for even orders and $0$
   for odd orders, and the Leibniz recursion yields the exact values
   $\widetilde{\kappa}_2 = 1/2$, $\widetilde{\kappa}_4 = -3/8$, $\widetilde{\kappa}_6 = 5/4$,
   $\widetilde{\kappa}_8 = -1155/128$, and $\widetilde{\kappa}_{10} = 3591/32$.
4. **Combinatorial moment formulas**: exponential orthogonality on `[0, 1]`, the zero-sum tuple
   moment formula for $S_{p,q}$ and $S_n$, the two-block product-moment formula
   $\mathbb{E}[S_{p_1,q_1}^u S_{p_2,q_2}^v]$, and the coordinatewise-balanced tuple moment formula
   for $\widetilde{S}_{p,q}$ and $\widetilde{S}_n$.

## Main declarations

- `Papers.arxiv_2512_15501.indepUniformMeasure`,
  `Papers.arxiv_2512_15501.lacunarySumRange`,
  `Papers.arxiv_2512_15501.lacunarySum`,
  `Papers.arxiv_2512_15501.indepCosSum`,
  `Papers.arxiv_2512_15501.indepLacunarySum`,
  `Papers.arxiv_2512_15501.indepModelCumulant`
- `Papers.arxiv_2512_15501.map_cos_two_pi_mul_uniformMeasure`,
  `Papers.arxiv_2512_15501.hasLaw_cos_two_pi_mul_uniformMeasure`,
  `Papers.arxiv_2512_15501.identDistrib_cos_two_pi_mul_uniformMeasure`,
  `Papers.arxiv_2512_15501.besselI_zero_eq_tsum`,
  `Papers.arxiv_2512_15501.mgf_cos_two_pi_mul_uniformMeasure`,
  `Papers.arxiv_2512_15501.indepModelCumulant_eq_iteratedDeriv_log_besselI`,
  `Papers.arxiv_2512_15501.cumulant_indepCosSum`,
  `Papers.arxiv_2512_15501.cumulant_indepLacunarySum`
- `Papers.arxiv_2512_15501.indepModelCumulant_odd`,
  `Papers.arxiv_2512_15501.moment_cos_two_pi_uniformMeasure`,
  `Papers.arxiv_2512_15501.indepModelCumulant_two`,
  `Papers.arxiv_2512_15501.indepModelCumulant_four`,
  `Papers.arxiv_2512_15501.indepModelCumulant_six`,
  `Papers.arxiv_2512_15501.indepModelCumulant_eight`,
  `Papers.arxiv_2512_15501.indepModelCumulant_ten`
- `Papers.arxiv_2512_15501.integral_cexp_two_pi_I_mul_uniformMeasure`,
  `Papers.arxiv_2512_15501.moment_lacunarySumRange`,
  `Papers.arxiv_2512_15501.moment_lacunarySum`,
  `Papers.arxiv_2512_15501.integral_lacunarySumRange_pow_mul_pow`,
  `Papers.arxiv_2512_15501.moment_indepCosSum`,
  `Papers.arxiv_2512_15501.moment_indepLacunarySum`

## Source correspondence

- `Cumulants.tex` (`arXiv:2512.15501v1`):
  - Section 1.1:
    `lacunarySum`, `indepLacunarySum`, `indepModelCumulant`,
    `map_cos_two_pi_mul_uniformMeasure`, `besselI_zero_eq_tsum`,
    `mgf_cos_two_pi_mul_uniformMeasure`, `indepModelCumulant_eq_iteratedDeriv_log_besselI`,
    `cumulant_indepLacunarySum`, `indepModelCumulant_odd`, `indepModelCumulant_two`,
    `indepModelCumulant_four`, `indepModelCumulant_six`, `indepModelCumulant_eight`,
    `indepModelCumulant_ten`.
  - Section 5.1:
    `moment_lacunarySumRange`, `moment_lacunarySum`.
  - Section 2 (`\label{lemma1}`, `\label{lemma2}` moment expansions):
    `integral_lacunarySumRange_pow_mul_pow`, `moment_indepCosSum`, `moment_indepLacunarySum`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_15501

open Filter MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped BigOperators ENNReal Nat ProbabilityTheory Topology

/-! ### Canonical definitions and basic regularity -/

/-- Countably infinite product probability measure
$\bigotimes_{k \in \mathbb{N}} \mathrm{Unif}[0,1]$ on $\mathbb{N} \to \mathbb{R}$, modeling an
i.i.d. sequence $(U_k)_{k \in \mathbb{N}}$ of standard uniform random variables on $[0, 1]$. -/
noncomputable def indepUniformMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ uniformMeasure 0 1)

/-- Definitional unfolding of `indepUniformMeasure`. -/
lemma indepUniformMeasure_def :
    indepUniformMeasure = Measure.infinitePi (fun _ : ℕ ↦ uniformMeasure 0 1) := rfl

/-- `indepUniformMeasure` is a probability measure on `ℕ → ℝ`. -/
noncomputable instance isProbabilityMeasure_indepUniformMeasure :
    IsProbabilityMeasure indepUniformMeasure := by
  unfold indepUniformMeasure
  infer_instance

/-- Coordinate evaluation `u ↦ u k` pushes `indepUniformMeasure` forward to
`uniformMeasure 0 1`. -/
theorem measurePreserving_eval_indepUniformMeasure (k : ℕ) :
    MeasurePreserving (Function.eval k) indepUniformMeasure (uniformMeasure 0 1) :=
  measurePreserving_eval_infinitePi (fun _ : ℕ ↦ uniformMeasure 0 1) k

/-- The coordinate projections `(u ↦ u k)` are mutually independent under `indepUniformMeasure`. -/
theorem iIndepFun_eval_indepUniformMeasure :
    iIndepFun (fun k (u : ℕ → ℝ) ↦ u k) indepUniformMeasure :=
  iIndepFun_infinitePi (P := fun _ : ℕ ↦ uniformMeasure 0 1) (X := fun _ x ↦ x)
    (fun _ ↦ measurable_id)

/-- Block lacunary cosine sum $S_{p,q}(\omega) = \sum_{k=p}^q \cos(2 \pi a_k \omega)$ on
$\mathbb{R}$. -/
noncomputable def lacunarySumRange (a : ℕ → ℕ) (p q : ℕ) (ω : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc p q, Real.cos (2 * Real.pi * (a k : ℝ) * ω)

/-- Definitional unfolding of `lacunarySumRange`. -/
lemma lacunarySumRange_def (a : ℕ → ℕ) (p q : ℕ) (ω : ℝ) :
    lacunarySumRange a p q ω = ∑ k ∈ Finset.Icc p q, Real.cos (2 * Real.pi * (a k : ℝ) * ω) := rfl

/-- Partial lacunary cosine sum $S_n(\omega) = \sum_{k=1}^n \cos(2 \pi a_k \omega)$. -/
noncomputable def lacunarySum (a : ℕ → ℕ) (n : ℕ) (ω : ℝ) : ℝ :=
  lacunarySumRange a 1 n ω

/-- Definitional unfolding of `lacunarySum`. -/
lemma lacunarySum_def (a : ℕ → ℕ) (n : ℕ) (ω : ℝ) :
    lacunarySum a n ω = lacunarySumRange a 1 n ω := rfl

/-- The zeroth partial lacunary cosine sum vanishes identically. -/
@[simp]
theorem lacunarySum_zero (a : ℕ → ℕ) (ω : ℝ) : lacunarySum a 0 ω = 0 := by
  simp [lacunarySum_def, lacunarySumRange_def]

private lemma Icc_one_eq_union_split {ℓ n : ℕ} (hℓn : ℓ ≤ n) :
    Finset.Icc 1 n = Finset.Icc 1 ℓ ∪ Finset.Icc (ℓ + 1) n := by
  ext k
  simp only [Finset.mem_Icc, Finset.mem_union]
  omega

private lemma disjoint_Icc_one_split (ℓ n : ℕ) :
    Disjoint (Finset.Icc 1 ℓ) (Finset.Icc (ℓ + 1) n) := by
  rw [Finset.disjoint_left]
  intro k hk1 hk2
  simp only [Finset.mem_Icc] at hk1 hk2
  omega

/-- Splitting a partial lacunary sum at $\ell \le n$:
$S_n(\omega) = S_{1,\ell}(\omega) + S_{\ell+1,n}(\omega)$. -/
theorem lacunarySum_eq_add_split (a : ℕ → ℕ) {ℓ n : ℕ} (hℓn : ℓ ≤ n) (ω : ℝ) :
    lacunarySum a n ω = lacunarySumRange a 1 ℓ ω + lacunarySumRange a (ℓ + 1) n ω := by
  rw [lacunarySum_def, lacunarySumRange_def, lacunarySumRange_def, lacunarySumRange_def,
    Icc_one_eq_union_split hℓn, Finset.sum_union (disjoint_Icc_one_split ℓ n)]

/-- `lacunarySumRange a p q` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_lacunarySumRange (a : ℕ → ℕ) (p q : ℕ) :
    Continuous (lacunarySumRange a p q) := by
  unfold lacunarySumRange
  fun_prop

/-- `lacunarySum a n` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_lacunarySum (a : ℕ → ℕ) (n : ℕ) : Continuous (lacunarySum a n) :=
  continuous_lacunarySumRange a 1 n

/-- Pointwise bound $|S_{p,q}(\omega)| \le |[p, q]|$. -/
theorem abs_lacunarySumRange_le (a : ℕ → ℕ) (p q : ℕ) (ω : ℝ) :
    |lacunarySumRange a p q ω| ≤ ((Finset.Icc p q).card : ℝ) := by
  rw [lacunarySumRange_def]
  calc |∑ k ∈ Finset.Icc p q, Real.cos (2 * Real.pi * (a k : ℝ) * ω)|
      ≤ ∑ k ∈ Finset.Icc p q, |Real.cos (2 * Real.pi * (a k : ℝ) * ω)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.Icc p q, (1 : ℝ) :=
        Finset.sum_le_sum fun k _ ↦ Real.abs_cos_le_one _
    _ = ((Finset.Icc p q).card : ℝ) := by simp

/-- Pointwise bound $|S_n(\omega)| \le n$. -/
theorem abs_lacunarySum_le (a : ℕ → ℕ) (n : ℕ) (ω : ℝ) :
    |lacunarySum a n ω| ≤ (n : ℝ) := by
  simpa [lacunarySum_def, Nat.card_Icc] using abs_lacunarySumRange_le a 1 n ω

private lemma integrableExpSet_eq_univ_of_abs_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : AEMeasurable X μ) {C : ℝ} (hC : ∀ ω, |X ω| ≤ C) :
    integrableExpSet X μ = Set.univ := by
  ext t
  simp only [Set.mem_univ, iff_true, integrableExpSet, Set.mem_ofPred_eq]
  exact integrable_exp_mul_of_mem_Icc hX
    (Filter.Eventually.of_forall fun ω ↦ abs_le.mp (hC ω))

/-- Every exponential moment of `lacunarySumRange a p q` under `uniformMeasure 0 1` is finite. -/
@[simp]
theorem integrableExpSet_lacunarySumRange (a : ℕ → ℕ) (p q : ℕ) :
    integrableExpSet (lacunarySumRange a p q) (uniformMeasure 0 1) = Set.univ :=
  integrableExpSet_eq_univ_of_abs_le (continuous_lacunarySumRange a p q).aemeasurable
    (abs_lacunarySumRange_le a p q)

/-- The origin lies in the interior of `integrableExpSet` for `lacunarySumRange a p q`. -/
theorem zero_mem_interior_integrableExpSet_lacunarySumRange (a : ℕ → ℕ) (p q : ℕ) :
    (0 : ℝ) ∈ interior (integrableExpSet (lacunarySumRange a p q) (uniformMeasure 0 1)) := by
  simp

/-- The origin lies in the interior of `integrableExpSet` for `lacunarySum a n`. -/
theorem zero_mem_interior_integrableExpSet_lacunarySum (a : ℕ → ℕ) (n : ℕ) :
    (0 : ℝ) ∈ interior (integrableExpSet (lacunarySum a n) (uniformMeasure 0 1)) :=
  zero_mem_interior_integrableExpSet_lacunarySumRange a 1 n

/-- Block independent-model sum $\widetilde{S}_{p,q}(u) = \sum_{k=p}^q \cos(2 \pi a_k u_k)$ on
`ℕ → ℝ`. -/
noncomputable def indepCosSum (a : ℕ → ℕ) (p q : ℕ) (u : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc p q, Real.cos (2 * Real.pi * (a k : ℝ) * u k)

/-- Definitional unfolding of `indepCosSum`. -/
lemma indepCosSum_def (a : ℕ → ℕ) (p q : ℕ) (u : ℕ → ℝ) :
    indepCosSum a p q u = ∑ k ∈ Finset.Icc p q, Real.cos (2 * Real.pi * (a k : ℝ) * u k) := rfl

/-- Partial independent-model sum $\widetilde{S}_n(u) = \sum_{k=1}^n \cos(2 \pi a_k u_k)$. -/
noncomputable def indepLacunarySum (a : ℕ → ℕ) (n : ℕ) (u : ℕ → ℝ) : ℝ :=
  indepCosSum a 1 n u

/-- Definitional unfolding of `indepLacunarySum`. -/
lemma indepLacunarySum_def (a : ℕ → ℕ) (n : ℕ) (u : ℕ → ℝ) :
    indepLacunarySum a n u = indepCosSum a 1 n u := rfl

@[simp]
theorem indepLacunarySum_zero (a : ℕ → ℕ) (u : ℕ → ℝ) : indepLacunarySum a 0 u = 0 := by
  simp [indepLacunarySum_def, indepCosSum_def]

/-- Splitting a partial independent-model sum at $\ell \le n$:
$\widetilde{S}_n(u) = \widetilde{S}_{1,\ell}(u) + \widetilde{S}_{\ell+1,n}(u)$. -/
theorem indepLacunarySum_eq_add_split (a : ℕ → ℕ) {ℓ n : ℕ} (hℓn : ℓ ≤ n) (u : ℕ → ℝ) :
    indepLacunarySum a n u = indepCosSum a 1 ℓ u + indepCosSum a (ℓ + 1) n u := by
  rw [indepLacunarySum_def, indepCosSum_def, indepCosSum_def, indepCosSum_def,
    Icc_one_eq_union_split hℓn, Finset.sum_union (disjoint_Icc_one_split ℓ n)]

/-- `indepCosSum a p q` is measurable on `ℕ → ℝ`. -/
@[fun_prop]
theorem measurable_indepCosSum (a : ℕ → ℕ) (p q : ℕ) : Measurable (indepCosSum a p q) := by
  unfold indepCosSum
  fun_prop

/-- `indepLacunarySum a n` is measurable on `ℕ → ℝ`. -/
@[fun_prop]
theorem measurable_indepLacunarySum (a : ℕ → ℕ) (n : ℕ) : Measurable (indepLacunarySum a n) :=
  measurable_indepCosSum a 1 n

/-- Pointwise bound $|\widetilde{S}_{p,q}(u)| \le |[p, q]|$. -/
theorem abs_indepCosSum_le (a : ℕ → ℕ) (p q : ℕ) (u : ℕ → ℝ) :
    |indepCosSum a p q u| ≤ ((Finset.Icc p q).card : ℝ) := by
  rw [indepCosSum_def]
  calc |∑ k ∈ Finset.Icc p q, Real.cos (2 * Real.pi * (a k : ℝ) * u k)|
      ≤ ∑ k ∈ Finset.Icc p q, |Real.cos (2 * Real.pi * (a k : ℝ) * u k)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.Icc p q, (1 : ℝ) :=
        Finset.sum_le_sum fun k _ ↦ Real.abs_cos_le_one _
    _ = ((Finset.Icc p q).card : ℝ) := by simp

/-- Every exponential moment of `indepCosSum a p q` under `indepUniformMeasure` is finite. -/
@[simp]
theorem integrableExpSet_indepCosSum (a : ℕ → ℕ) (p q : ℕ) :
    integrableExpSet (indepCosSum a p q) indepUniformMeasure = Set.univ :=
  integrableExpSet_eq_univ_of_abs_le (measurable_indepCosSum a p q).aemeasurable
    (abs_indepCosSum_le a p q)

/-- The origin lies in the interior of `integrableExpSet` for `indepCosSum a p q`. -/
theorem zero_mem_interior_integrableExpSet_indepCosSum (a : ℕ → ℕ) (p q : ℕ) :
    (0 : ℝ) ∈ interior (integrableExpSet (indepCosSum a p q) indepUniformMeasure) := by
  simp

/-- The origin lies in the interior of `integrableExpSet` for `indepLacunarySum a n`. -/
theorem zero_mem_interior_integrableExpSet_indepLacunarySum (a : ℕ → ℕ) (n : ℕ) :
    (0 : ℝ) ∈ interior (integrableExpSet (indepLacunarySum a n) indepUniformMeasure) :=
  zero_mem_interior_integrableExpSet_indepCosSum a 1 n

/-- The $m$-th cumulant $\widetilde{\kappa}_m = \kappa_m(\cos(2 \pi U))$ of a single summand in
the independent model, where $U \sim \mathrm{Unif}[0, 1]$. -/
noncomputable def indepModelCumulant (m : ℕ) : ℝ :=
  cumulant (fun ω : ℝ ↦ Real.cos (2 * Real.pi * ω)) m (uniformMeasure 0 1)

/-- Definitional unfolding of `indepModelCumulant`. -/
lemma indepModelCumulant_def (m : ℕ) :
    indepModelCumulant m =
      cumulant (fun ω : ℝ ↦ Real.cos (2 * Real.pi * ω)) m (uniformMeasure 0 1) := rfl

/-! ### Arcsine distribution, Bessel $I_0$ MGF, and independent-model additivity -/

private lemma intervalIntegral_periodic_nat_mul {g : ℝ → ℝ} {T : ℝ}
    (hg : Function.Periodic g T) (hcont : Continuous g) (a : ℕ) :
    ∫ u in (0 : ℝ)..((a : ℝ) * T), g u = (a : ℝ) * ∫ u in (0 : ℝ)..T, g u := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hsplit : ∫ u in (0 : ℝ)..(((a + 1 : ℕ) : ℝ) * T), g u =
        (∫ u in (0 : ℝ)..((a : ℝ) * T), g u) +
          ∫ u in ((a : ℝ) * T)..(((a + 1 : ℕ) : ℝ) * T), g u :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
    have hshift : ∫ u in ((a : ℝ) * T)..(((a + 1 : ℕ) : ℝ) * T), g u =
        ∫ u in (0 : ℝ)..T, g u := by
      have h1 : (((a + 1 : ℕ) : ℝ) * T) = (a : ℝ) * T + T := by push_cast; ring
      rw [h1]
      simpa using hg.intervalIntegral_add_eq ((a : ℝ) * T) 0
    rw [hsplit, ih, hshift]
    push_cast
    ring

/-- Change-of-variables identity on `[0, 1]`: for every integer $a \ge 1$ and continuous
$f : \mathbb{R} \to \mathbb{R}$,
$\int_0^1 f(\cos(2 \pi a \omega))\,d\omega = \pi^{-1} \int_0^\pi f(\cos \theta)\,d\theta$. -/
theorem integral_comp_cos_two_pi_mul_uniformMeasure {a : ℕ} (ha : 1 ≤ a) {f : ℝ → ℝ}
    (hf : Continuous f) :
    ∫ ω, f (Real.cos (2 * Real.pi * (a : ℝ) * ω)) ∂(uniformMeasure 0 1) =
      Real.pi⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, f (Real.cos θ) := by
  rw [integral_uniformMeasure (by norm_num : (0 : ℝ) ≤ 1)]
  simp only [sub_zero, inv_one, one_smul]
  let g : ℝ → ℝ := fun u ↦ f (Real.cos u)
  have hg_cont : Continuous g := by fun_prop
  have hg_per : Function.Periodic g (2 * Real.pi) := fun u ↦ by
    dsimp [g]
    rw [Real.cos_add_two_pi]
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast (Nat.succ_le_iff.mp ha)
  have hc_ne : 2 * Real.pi * (a : ℝ) ≠ 0 := by positivity
  have hsub := intervalIntegral.integral_comp_mul_left g hc_ne (a := (0 : ℝ)) (b := 1)
  rw [mul_zero, mul_one, smul_eq_mul] at hsub
  change ∫ ω in (0 : ℝ)..1, g (2 * Real.pi * (a : ℝ) * ω) = _
  rw [hsub, show 2 * Real.pi * (a : ℝ) = (a : ℝ) * (2 * Real.pi) by ring,
    intervalIntegral_periodic_nat_mul hg_per hg_cont a]
  have hsplit : ∫ u in (0 : ℝ)..(2 * Real.pi), g u =
      (∫ u in (0 : ℝ)..Real.pi, g u) + ∫ u in Real.pi..(2 * Real.pi), g u :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)).symm
  have hsym : ∫ u in Real.pi..(2 * Real.pi), g u = ∫ u in (0 : ℝ)..Real.pi, g u := by
    have hcomp := intervalIntegral.integral_comp_sub_left g (2 * Real.pi)
      (a := (0 : ℝ)) (b := Real.pi)
    have hge : ∀ u : ℝ, g (2 * Real.pi - u) = g u := fun u ↦ by
      dsimp [g]
      rw [Real.cos_two_pi_sub]
    simp_rw [hge] at hcomp
    rw [sub_zero, show 2 * Real.pi - Real.pi = Real.pi by ring] at hcomp
    exact hcomp.symm
  rw [hsplit, hsym, ← two_mul]
  have hg_def : ∫ u in (0 : ℝ)..Real.pi, g u = ∫ θ in (0 : ℝ)..Real.pi, f (Real.cos θ) := rfl
  rw [hg_def]
  field_simp [ha_pos.ne', Real.pi_ne_zero]

/-- For every integer $a \ge 1$, the pushforward of `uniformMeasure 0 1` under
$\omega \mapsto \cos(2 \pi a \omega)$ equals `ProbabilityTheory.equilibriumArcsineMeasure`. -/
theorem map_cos_two_pi_mul_uniformMeasure {a : ℕ} (ha : 1 ≤ a) :
    (uniformMeasure 0 1).map (fun ω : ℝ ↦ Real.cos (2 * Real.pi * (a : ℝ) * ω)) =
      equilibriumArcsineMeasure := by
  have hmeas : Measurable (fun ω : ℝ ↦ Real.cos (2 * Real.pi * (a : ℝ) * ω)) := by fun_prop
  have : IsFiniteMeasure
      ((uniformMeasure 0 1).map (fun ω : ℝ ↦ Real.cos (2 * Real.pi * (a : ℝ) * ω))) :=
    Measure.isFiniteMeasure_map _ _
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
  rw [integral_map hmeas.aemeasurable f.continuous.aestronglyMeasurable,
    integral_comp_cos_two_pi_mul_uniformMeasure ha f.continuous,
    integral_equilibriumArcsineMeasure_eq_integral_cos]

/-- For every integer $a \ge 1$, $\omega \mapsto \cos(2 \pi a \omega)$ under `uniformMeasure 0 1`
has the equilibrium arcsine law on $[-1, 1]$. -/
theorem hasLaw_cos_two_pi_mul_uniformMeasure {a : ℕ} (ha : 1 ≤ a) :
    HasLaw (fun ω : ℝ ↦ Real.cos (2 * Real.pi * (a : ℝ) * ω)) equilibriumArcsineMeasure
      (uniformMeasure 0 1) where
  aemeasurable := (by fun_prop : Continuous fun ω : ℝ ↦
    Real.cos (2 * Real.pi * (a : ℝ) * ω)).aemeasurable
  map_eq := map_cos_two_pi_mul_uniformMeasure ha

/-- For every integer $a \ge 1$, $\omega \mapsto \cos(2 \pi a \omega)$ has the same distribution
under `uniformMeasure 0 1` as $\omega \mapsto \cos(2 \pi \omega)$. -/
theorem identDistrib_cos_two_pi_mul_uniformMeasure {a : ℕ} (ha : 1 ≤ a) :
    IdentDistrib (fun ω : ℝ ↦ Real.cos (2 * Real.pi * (a : ℝ) * ω))
      (fun ω : ℝ ↦ Real.cos (2 * Real.pi * ω)) (uniformMeasure 0 1) (uniformMeasure 0 1) where
  aemeasurable_fst := (by fun_prop : Continuous fun ω : ℝ ↦
    Real.cos (2 * Real.pi * (a : ℝ) * ω)).aemeasurable
  aemeasurable_snd := (by fun_prop : Continuous fun ω : ℝ ↦
    Real.cos (2 * Real.pi * ω)).aemeasurable
  map_eq := by
    rw [map_cos_two_pi_mul_uniformMeasure ha]
    simpa only [Nat.cast_one, mul_one] using
      (map_cos_two_pi_mul_uniformMeasure (a := 1) le_rfl).symm

/-- Integral transfer from $\cos(2 \pi a \omega)$ under `uniformMeasure 0 1` to
`equilibriumArcsineMeasure` for every continuous function $f : \mathbb{R} \to \mathbb{R}$. -/
theorem integral_comp_cos_two_pi_mul_eq_equilibriumArcsineMeasure {a : ℕ} (ha : 1 ≤ a)
    {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ ω, f (Real.cos (2 * Real.pi * (a : ℝ) * ω)) ∂(uniformMeasure 0 1) =
      ∫ x, f x ∂equilibriumArcsineMeasure := by
  rw [integral_comp_cos_two_pi_mul_uniformMeasure ha hf,
    integral_equilibriumArcsineMeasure_eq_integral_cos]

/-- Power-series expansion of the order-zero modified Bessel function:
$I_0(t) = \sum_{j=0}^\infty (t / 2)^{2 j} / (j!)^2$. -/
theorem besselI_zero_eq_tsum (t : ℝ) :
    Real.besselI 0 t = ∑' j : ℕ, (t / 2) ^ (2 * j) / ((j.factorial : ℝ) ^ 2) := by
  have h := (Real.hasSum_besselI_natCast 0 t).tsum_eq
  simpa only [Nat.cast_zero, add_zero, sq] using h.symm

/-- Moment-generating function of $\cos(2 \pi a U)$ ($a \ge 1$, $U \sim \mathrm{Unif}[0, 1]$):
$\mathbb{E}[e^{t \cos(2 \pi a U)}] = I_0(t)$. -/
theorem mgf_cos_two_pi_mul_uniformMeasure {a : ℕ} (ha : 1 ≤ a) (t : ℝ) :
    mgf (fun ω : ℝ ↦ Real.cos (2 * Real.pi * (a : ℝ) * ω)) (uniformMeasure 0 1) t =
      Real.besselI 0 t := by
  change ∫ ω, Real.exp (t * Real.cos (2 * Real.pi * (a : ℝ) * ω)) ∂(uniformMeasure 0 1) = _
  rw [integral_comp_cos_two_pi_mul_uniformMeasure ha (f := fun x : ℝ ↦ Real.exp (t * x))
    (by fun_prop), Real.besselI_zero_eq_integral, one_div]

/-- Arcsine density integral representation of the MGF of $\cos(2 \pi a U)$ ($a \ge 1$):
$\mathbb{E}[e^{t \cos(2 \pi a U)}] = \int_{-1}^1 e^{t x} (\pi \sqrt{1 - x^2})^{-1}\,dx$. -/
theorem mgf_cos_two_pi_mul_uniformMeasure_eq_intervalIntegral {a : ℕ} (ha : 1 ≤ a) (t : ℝ) :
    mgf (fun ω : ℝ ↦ Real.cos (2 * Real.pi * (a : ℝ) * ω)) (uniformMeasure 0 1) t =
      ∫ x in (-1 : ℝ)..1, Real.exp (t * x) * equilibriumArcsineDensity x := by
  change ∫ ω, Real.exp (t * Real.cos (2 * Real.pi * (a : ℝ) * ω)) ∂(uniformMeasure 0 1) = _
  rw [integral_comp_cos_two_pi_mul_eq_equilibriumArcsineMeasure ha
    (f := fun x : ℝ ↦ Real.exp (t * x)) (by fun_prop),
    integral_equilibriumArcsineMeasure_eq_intervalIntegral]

/-- Cumulant-generating function of $\cos(2 \pi a U)$ ($a \ge 1$):
$\log \mathbb{E}[e^{t \cos(2 \pi a U)}] = \log I_0(t)$. -/
theorem cgf_cos_two_pi_mul_uniformMeasure {a : ℕ} (ha : 1 ≤ a) (t : ℝ) :
    cgf (fun ω : ℝ ↦ Real.cos (2 * Real.pi * (a : ℝ) * ω)) (uniformMeasure 0 1) t =
      Real.log (Real.besselI 0 t) := by
  rw [cgf, mgf_cos_two_pi_mul_uniformMeasure ha t]

/-- Explicit derivative formula for the independent-model cumulants:
$\widetilde{\kappa}_m = \frac{d^m}{dt^m} \log I_0(t)\big|_{t=0}$. -/
theorem indepModelCumulant_eq_iteratedDeriv_log_besselI (m : ℕ) :
    indepModelCumulant m = iteratedDeriv m (fun t ↦ Real.log (Real.besselI 0 t)) 0 := by
  rw [indepModelCumulant_def, cumulant_def]
  have hcgf : cgf (fun ω : ℝ ↦ Real.cos (2 * Real.pi * ω)) (uniformMeasure 0 1) =
      fun t ↦ Real.log (Real.besselI 0 t) := by
    ext t
    simpa only [Nat.cast_one, mul_one] using
      cgf_cos_two_pi_mul_uniformMeasure (a := 1) le_rfl t
  rw [hcgf]

/-- Every positive frequency $a \ge 1$ yields the same single-summand cumulant
$\widetilde{\kappa}_m$. -/
theorem cumulant_cos_two_pi_mul_uniformMeasure {a : ℕ} (ha : 1 ≤ a) (m : ℕ) :
    cumulant (fun ω : ℝ ↦ Real.cos (2 * Real.pi * (a : ℝ) * ω)) m (uniformMeasure 0 1) =
      indepModelCumulant m :=
  cumulant_congr_identDistrib (identDistrib_cos_two_pi_mul_uniformMeasure ha) m

/-- Additivity of cumulants for block sums of the independent model:
$\kappa_m(\widetilde{S}_{p,q}) = |[p, q]| \cdot \widetilde{\kappa}_m$ whenever $a_k \ge 1$ on
$[p, q]$. -/
theorem cumulant_indepCosSum {a : ℕ → ℕ} {p q : ℕ} (ha : ∀ k ∈ Finset.Icc p q, 1 ≤ a k) (m : ℕ) :
    cumulant (indepCosSum a p q) m indepUniformMeasure =
      ((Finset.Icc p q).card : ℝ) * indepModelCumulant m := by
  let X : ℕ → (ℕ → ℝ) → ℝ := fun k u ↦ Real.cos (2 * Real.pi * (a k : ℝ) * u k)
  have hind : iIndepFun X indepUniformMeasure :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ uniformMeasure 0 1)
      (X := fun k x ↦ Real.cos (2 * Real.pi * (a k : ℝ) * x)) (fun k ↦ by fun_prop)
  have hdom : ∀ k ∈ Finset.Icc p q,
      (0 : ℝ) ∈ interior (integrableExpSet (X k) indepUniformMeasure) := fun k _ ↦ by
    have huniv : integrableExpSet (X k) indepUniformMeasure = Set.univ :=
      integrableExpSet_eq_univ_of_abs_le
        (by dsimp [X]; fun_prop : Measurable (X k)).aemeasurable
        (fun u ↦ Real.abs_cos_le_one _)
    simp [huniv]
  rw [show indepCosSum a p q = fun u ↦ ∑ k ∈ Finset.Icc p q, X k u from rfl,
    hind.cumulant_fun_sum hdom m]
  have hterm : ∀ k ∈ Finset.Icc p q,
      cumulant (X k) m indepUniformMeasure = indepModelCumulant m := by
    intro k hk
    let g : ℝ → ℝ := fun ω ↦ Real.cos (2 * Real.pi * (a k : ℝ) * ω)
    have hg : Measurable g := by dsimp [g]; fun_prop
    have hident : IdentDistrib (X k) g indepUniformMeasure (uniformMeasure 0 1) := by
      refine ⟨(by dsimp [X]; fun_prop : Measurable (X k)).aemeasurable, hg.aemeasurable, ?_⟩
      change indepUniformMeasure.map (g ∘ Function.eval k) = _
      rw [← Measure.map_map hg (measurable_pi_apply k),
        (measurePreserving_eval_indepUniformMeasure k).map_eq]
    rw [cumulant_congr_identDistrib hident m, cumulant_cos_two_pi_mul_uniformMeasure (ha k hk) m]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]

/-- Cumulants of the independent model $\widetilde{S}_n$:
$\kappa_m(\widetilde{S}_n) = n \widetilde{\kappa}_m$ whenever $a_k \ge 1$ for $1 \le k \le n$. -/
theorem cumulant_indepLacunarySum {a : ℕ → ℕ} {n : ℕ} (ha : ∀ k ∈ Finset.Icc 1 n, 1 ≤ a k)
    (m : ℕ) :
    cumulant (indepLacunarySum a n) m indepUniformMeasure = (n : ℝ) * indepModelCumulant m := by
  have heq : indepLacunarySum a n = indepCosSum a 1 n := rfl
  rw [heq, cumulant_indepCosSum ha m]
  simp [Nat.card_Icc]

/-! ### Odd vanishing, raw moments, and explicit low-order cumulants -/

private lemma zero_mem_interior_integrableExpSet_cos_two_pi :
    (0 : ℝ) ∈ interior
      (integrableExpSet (fun ω : ℝ ↦ Real.cos (2 * Real.pi * ω)) (uniformMeasure 0 1)) := by
  have huniv :
      integrableExpSet (fun ω : ℝ ↦ Real.cos (2 * Real.pi * ω)) (uniformMeasure 0 1) = Set.univ :=
    integrableExpSet_eq_univ_of_abs_le
      (by fun_prop : Continuous fun ω : ℝ ↦ Real.cos (2 * Real.pi * ω)).aemeasurable
      (fun ω ↦ Real.abs_cos_le_one _)
  simp [huniv]

/-- All odd cumulants of the independent model vanish: $\widetilde{\kappa}_m = 0$ for odd $m$. -/
theorem indepModelCumulant_odd {m : ℕ} (hm : Odd m) : indepModelCumulant m = 0 := by
  let X : ℝ → ℝ := fun ω ↦ Real.cos (2 * Real.pi * ω)
  have hmgf : ∀ t : ℝ, mgf X (uniformMeasure 0 1) t = Real.besselI 0 t := fun t ↦ by
    simpa [X] using mgf_cos_two_pi_mul_uniformMeasure (a := 1) le_rfl t
  have hcgf_neg : cgf (-X) (uniformMeasure 0 1) = cgf X (uniformMeasure 0 1) := by
    ext t
    rw [cgf, cgf, mgf_neg, hmgf (-t), hmgf t]
    have hpar : Real.besselI 0 (-t) = Real.besselI 0 t := by
      simpa using Real.besselI_int_neg 0 t
    rw [hpar]
  have hcum_eq : cumulant (-X) m (uniformMeasure 0 1) = cumulant X m (uniformMeasure 0 1) := by
    rw [cumulant_def, cumulant_def, hcgf_neg]
  have hcum_neg : cumulant (-X) m (uniformMeasure 0 1) =
      (-1 : ℝ) ^ m * cumulant X m (uniformMeasure 0 1) :=
    cumulant_neg zero_mem_interior_integrableExpSet_cos_two_pi m
  rw [hm.neg_one_pow] at hcum_neg
  rw [indepModelCumulant_def]
  change cumulant X m (uniformMeasure 0 1) = 0
  linarith

/-- Odd raw moments of $\cos(2 \pi U)$ ($U \sim \mathrm{Unif}[0, 1]$) vanish. -/
theorem moment_cos_two_pi_uniformMeasure_odd {m : ℕ} (hm : Odd m) :
    moment (fun ω : ℝ ↦ Real.cos (2 * Real.pi * ω)) m (uniformMeasure 0 1) = 0 := by
  obtain ⟨k, rfl⟩ := hm
  rw [moment_def]
  change ∫ ω : ℝ, Real.cos (2 * Real.pi * ω) ^ (2 * k + 1) ∂(uniformMeasure 0 1) = 0
  have h := integral_comp_cos_two_pi_mul_eq_equilibriumArcsineMeasure (a := 1) le_rfl
    (f := fun x : ℝ ↦ x ^ (2 * k + 1)) (by fun_prop)
  simpa only [Nat.cast_one, mul_one, integral_pow_two_mul_add_one_equilibriumArcsineMeasure] using h

/-- Even raw moments of $\cos(2 \pi U)$ ($U \sim \mathrm{Unif}[0, 1]$):
$\mathbb{E}[\cos(2 \pi U)^{2 j}] = \binom{2 j}{j} / 4^j$. -/
theorem moment_cos_two_pi_uniformMeasure_two_mul (j : ℕ) :
    moment (fun ω : ℝ ↦ Real.cos (2 * Real.pi * ω)) (2 * j) (uniformMeasure 0 1) =
      ((2 * j).choose j : ℝ) / 4 ^ j := by
  rw [moment_def]
  change ∫ ω : ℝ, Real.cos (2 * Real.pi * ω) ^ (2 * j) ∂(uniformMeasure 0 1) = _
  have h := integral_comp_cos_two_pi_mul_eq_equilibriumArcsineMeasure (a := 1) le_rfl
    (f := fun x : ℝ ↦ x ^ (2 * j)) (by fun_prop)
  rw [Nat.cast_one, mul_one, integral_pow_two_mul_equilibriumArcsineMeasure] at h
  rw [h, pow_mul]
  norm_num

/-- Exact raw moments of $\cos(2 \pi U)$ for all orders $m \in \mathbb{N}$. -/
theorem moment_cos_two_pi_uniformMeasure (m : ℕ) :
    moment (fun ω : ℝ ↦ Real.cos (2 * Real.pi * ω)) m (uniformMeasure 0 1) =
      if Even m then (m.choose (m / 2) : ℝ) / 4 ^ (m / 2) else 0 := by
  rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
  · simp only [even_two_mul, ↓reduceIte, Nat.mul_div_cancel_left _ two_pos]
    exact moment_cos_two_pi_uniformMeasure_two_mul j
  · simp only [Nat.not_even_two_mul_add_one, ↓reduceIte]
    exact moment_cos_two_pi_uniformMeasure_odd ⟨j, rfl⟩

private lemma sum_range_two_mul_split (F : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range (2 * m), F k =
      ∑ i ∈ Finset.range m, F (2 * i) + ∑ i ∈ Finset.range m, F (2 * i + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 from rfl, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, Finset.sum_range_succ]
    ring

private lemma indepModelCumulant_even_recursion (j : ℕ) :
    indepModelCumulant (2 * (j + 1)) =
      ((2 * (j + 1)).choose (j + 1) : ℝ) / 4 ^ (j + 1) -
        ∑ i ∈ Finset.range j,
          ((2 * j + 1).choose (2 * i + 1) : ℝ) *
            (((2 * (j - i)).choose (j - i) : ℝ) / 4 ^ (j - i)) *
              indepModelCumulant (2 * (i + 1)) := by
  have hrec := moment_succ_eq_sum_moment_mul_cumulant
    zero_mem_interior_integrableExpSet_cos_two_pi (2 * j + 1)
  have hsplit : ∑ k ∈ Finset.range (2 * j + 2),
        ((2 * j + 1).choose k : ℝ) *
          moment (fun ω : ℝ ↦ Real.cos (2 * Real.pi * ω)) (2 * j + 1 - k) (uniformMeasure 0 1) *
            cumulant (fun ω : ℝ ↦ Real.cos (2 * Real.pi * ω)) (k + 1) (uniformMeasure 0 1) =
      ∑ i ∈ Finset.range (j + 1),
        ((2 * j + 1).choose (2 * i + 1) : ℝ) *
          moment (fun ω : ℝ ↦ Real.cos (2 * Real.pi * ω)) (2 * (j - i)) (uniformMeasure 0 1) *
            indepModelCumulant (2 * (i + 1)) := by
    rw [show 2 * j + 2 = 2 * (j + 1) from rfl, sum_range_two_mul_split]
    have hzero : ∀ i ∈ Finset.range (j + 1),
        ((2 * j + 1).choose (2 * i) : ℝ) *
          moment (fun ω : ℝ ↦ Real.cos (2 * Real.pi * ω)) (2 * j + 1 - 2 * i)
            (uniformMeasure 0 1) *
          cumulant (fun ω : ℝ ↦ Real.cos (2 * Real.pi * ω)) (2 * i + 1) (uniformMeasure 0 1) =
        0 := fun i _ ↦ by
      rw [← indepModelCumulant_def (2 * i + 1), indepModelCumulant_odd ⟨i, rfl⟩, mul_zero]
    rw [Finset.sum_eq_zero hzero, zero_add]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsub : 2 * j + 1 - (2 * i + 1) = 2 * (j - i) := by omega
    rw [hsub, ← indepModelCumulant_def (2 * i + 1 + 1)]
    rfl
  have hm0 : moment (fun ω : ℝ ↦ Real.cos (2 * Real.pi * ω)) 0 (uniformMeasure 0 1) = 1 := by
    simp [moment_def]
  rw [hsplit, show 2 * j + 1 + 1 = 2 * (j + 1) from rfl, moment_cos_two_pi_uniformMeasure_two_mul,
    Finset.sum_range_succ] at hrec
  simp only [Nat.choose_self, Nat.cast_one, one_mul, tsub_self,
    moment_cos_two_pi_uniformMeasure_two_mul, mul_zero, hm0] at hrec
  linarith

/-- Second cumulant of the independent model: $\widetilde{\kappa}_2 = 1 / 2$. -/
theorem indepModelCumulant_two : indepModelCumulant 2 = 1 / 2 := by
  have h := indepModelCumulant_even_recursion 0
  have h21 : Nat.choose 2 1 = 2 := by decide
  simp only [Nat.reduceAdd, Nat.reduceMul, Finset.range_zero, Finset.sum_empty, sub_zero, h21] at h
  norm_num at h
  exact h

/-- Fourth cumulant of the independent model: $\widetilde{\kappa}_4 = -3 / 8$. -/
theorem indepModelCumulant_four : indepModelCumulant 4 = -3 / 8 := by
  have h := indepModelCumulant_even_recursion 1
  rw [Finset.sum_range_one] at h
  have h42 : Nat.choose 4 2 = 6 := by decide
  have h31 : Nat.choose 3 1 = 3 := by decide
  have h21 : Nat.choose 2 1 = 2 := by decide
  simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub, h42, h31, h21,
    indepModelCumulant_two] at h
  linarith

/-- Sixth cumulant of the independent model: $\widetilde{\kappa}_6 = 5 / 4$. -/
theorem indepModelCumulant_six : indepModelCumulant 6 = 5 / 4 := by
  have h := indepModelCumulant_even_recursion 2
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h
  have h63 : Nat.choose 6 3 = 20 := by decide
  have h51 : Nat.choose 5 1 = 5 := by decide
  have h53 : Nat.choose 5 3 = 10 := by decide
  have h42 : Nat.choose 4 2 = 6 := by decide
  have h21 : Nat.choose 2 1 = 2 := by decide
  simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub, h63, h51, h53, h42, h21,
    indepModelCumulant_two, indepModelCumulant_four] at h
  linarith

/-- Eighth cumulant of the independent model: $\widetilde{\kappa}_8 = -1155 / 128$. -/
theorem indepModelCumulant_eight : indepModelCumulant 8 = -1155 / 128 := by
  have h := indepModelCumulant_even_recursion 3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
  have h84 : Nat.choose 8 4 = 70 := by decide
  have h71 : Nat.choose 7 1 = 7 := by decide
  have h73 : Nat.choose 7 3 = 35 := by decide
  have h75 : Nat.choose 7 5 = 21 := by decide
  have h63 : Nat.choose 6 3 = 20 := by decide
  have h42 : Nat.choose 4 2 = 6 := by decide
  have h21 : Nat.choose 2 1 = 2 := by decide
  simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub, h84, h71, h73, h75, h63, h42, h21,
    indepModelCumulant_two, indepModelCumulant_four, indepModelCumulant_six] at h
  linarith

/-- Tenth cumulant of the independent model: $\widetilde{\kappa}_{10} = 3591 / 32$. -/
theorem indepModelCumulant_ten : indepModelCumulant 10 = 3591 / 32 := by
  have h := indepModelCumulant_even_recursion 4
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at h
  have h105 : Nat.choose 10 5 = 252 := by decide
  have h91 : Nat.choose 9 1 = 9 := by decide
  have h93 : Nat.choose 9 3 = 84 := by decide
  have h95 : Nat.choose 9 5 = 126 := by decide
  have h97 : Nat.choose 9 7 = 36 := by decide
  have h84 : Nat.choose 8 4 = 70 := by decide
  have h63 : Nat.choose 6 3 = 20 := by decide
  have h42 : Nat.choose 4 2 = 6 := by decide
  have h21 : Nat.choose 2 1 = 2 := by decide
  simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub, h105, h91, h93, h95, h97, h84, h63,
    h42, h21, indepModelCumulant_two, indepModelCumulant_four, indepModelCumulant_six,
    indepModelCumulant_eight] at h
  linarith

/-! ### Exponential orthogonality and combinatorial moment formulas -/

/-- Orthogonality of complex exponentials on $[0, 1]$:
$\int_0^1 e^{2 \pi i z \omega}\,d\omega = \mathbf{1}_{z = 0}$ for every $z \in \mathbb{Z}$. -/
theorem integral_cexp_two_pi_I_mul_uniformMeasure (z : ℤ) :
    ∫ ω, Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) * (ω : ℂ)) ∂(uniformMeasure 0 1) =
      if z = 0 then 1 else 0 := by
  rw [integral_uniformMeasure (by norm_num : (0 : ℝ) ≤ 1)]
  simp only [sub_zero, inv_one, one_smul]
  split_ifs with hz
  · subst hz
    simp
  · let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (z : ℂ)
    have hc : c ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero) ?_
      · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      · exact Int.cast_ne_zero.mpr hz
    have hderiv : ∀ ω ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦ Complex.exp (c * (x : ℂ)) / c)
          (Complex.exp (c * (ω : ℂ))) ω := fun ω _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ c * (x : ℂ)) c ω := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := ω)).const_mul c
      simpa [mul_div_cancel_right₀ _ hc] using (h1.cexp.div_const c)
    have hint : IntervalIntegrable (fun x : ℝ ↦ Complex.exp (c * (x : ℂ))) volume 0 1 :=
      (by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (c * (x : ℂ))).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hexp : Complex.exp c = 1 := by
      simpa [c, mul_comm, mul_left_comm, mul_assoc] using Complex.exp_int_mul_two_pi_mul_I z
    rw [Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, Complex.exp_zero, hexp,
      sub_self]

private lemma ofReal_cos_two_pi_mul (a : ℕ) (ω : ℝ) :
    ((Real.cos (2 * Real.pi * (a : ℝ) * ω) : ℝ) : ℂ) =
      (1 / 2 : ℂ) * ∑ ε : Bool,
        Complex.exp (2 * Real.pi * Complex.I *
          (((if ε then (1 : ℤ) else -1) * (a : ℤ) : ℤ) : ℂ) * (ω : ℂ)) := by
  rw [Complex.ofReal_cos, Complex.cos, Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true, one_mul, neg_mul, Int.cast_natCast, Int.cast_neg]
  push_cast
  have h1 : (2 : ℂ) * Real.pi * (a : ℂ) * (ω : ℂ) * Complex.I =
      2 * Real.pi * Complex.I * (a : ℂ) * (ω : ℂ) := by ring
  have h2 : -(2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (ω : ℂ)) =
      2 * Real.pi * Complex.I * -(a : ℂ) * (ω : ℂ) := by ring
  rw [h1, h2]
  ring

private lemma ofReal_lacunarySumRange_pow (a : ℕ → ℕ) (p q m : ℕ) (ω : ℝ) :
    ((lacunarySumRange a p q ω ^ m : ℝ) : ℂ) =
      (1 / 2 : ℂ) ^ m *
        ∑ T ∈ Fintype.piFinset (fun _ : Fin m ↦ Finset.Icc p q) ×ˢ
            (Finset.univ : Finset (Fin m → Bool)),
          Complex.exp (2 * Real.pi * Complex.I *
            ((∑ r : Fin m, (if T.2 r then (1 : ℤ) else -1) * (a (T.1 r) : ℤ) : ℤ) : ℂ) *
              (ω : ℂ)) := by
  rw [lacunarySumRange_def, Complex.ofReal_pow, Complex.ofReal_sum]
  simp_rw [ofReal_cos_two_pi_mul]
  rw [← Finset.mul_sum, mul_pow, Finset.sum_pow']
  congr 1
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun ε _ ↦ ?_
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]

private lemma integrable_cexp_two_pi_I_mul_uniformMeasure (z : ℤ) :
    Integrable (fun ω : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) * (ω : ℂ)))
      (uniformMeasure 0 1) :=
  integrable_uniformMeasure
    (by fun_prop : Continuous fun ω : ℝ ↦
      Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) * (ω : ℂ))).integrableOn_Ioc

/-- **Combinatorial moment formula for block lacunary sums**:
$\mathbb{E}[S_{p,q}^m]$ equals $2^{-m}$ times the number of zero-sum tuples
$(k_1,\dots,k_m; \varepsilon_1,\dots,\varepsilon_m) \in [p, q]^m \times \{\pm 1\}^m$ satisfying
$\sum_{r=1}^m \varepsilon_r a_{k_r} = 0$. -/
theorem moment_lacunarySumRange (a : ℕ → ℕ) (p q m : ℕ) :
    moment (lacunarySumRange a p q) m (uniformMeasure 0 1) =
      (1 / (2 : ℝ) ^ m) *
        (((Fintype.piFinset (fun _ : Fin m ↦ Finset.Icc p q) ×ˢ
            (Finset.univ : Finset (Fin m → Bool))).filter
          (fun T ↦ ∑ r : Fin m, (if T.2 r then (1 : ℤ) else -1) * (a (T.1 r) : ℤ) = 0)).card :
            ℝ) := by
  apply Complex.ofReal_injective
  rw [moment_def]
  change ((∫ ω, lacunarySumRange a p q ω ^ m ∂(uniformMeasure 0 1) : ℝ) : ℂ) = _
  rw [← integral_complex_ofReal]
  simp_rw [ofReal_lacunarySumRange_pow]
  rw [integral_const_mul,
    integral_finsetSum _ fun T _ ↦ integrable_cexp_two_pi_I_mul_uniformMeasure _]
  simp_rw [integral_cexp_two_pi_I_mul_uniformMeasure, Finset.sum_boole]
  push_cast
  rw [one_div_pow]

/-- **Combinatorial moment formula for partial lacunary sums**:
$\mathbb{E}[S_n^m]$ equals $2^{-m}$ times the number of zero-sum tuples in
$\{1, \dots, n\}^m \times \{\pm 1\}^m$. -/
theorem moment_lacunarySum (a : ℕ → ℕ) (n m : ℕ) :
    moment (lacunarySum a n) m (uniformMeasure 0 1) =
      (1 / (2 : ℝ) ^ m) *
        (((Fintype.piFinset (fun _ : Fin m ↦ Finset.Icc 1 n) ×ˢ
            (Finset.univ : Finset (Fin m → Bool))).filter
          (fun T ↦ ∑ r : Fin m, (if T.2 r then (1 : ℤ) else -1) * (a (T.1 r) : ℤ) = 0)).card :
            ℝ) :=
  moment_lacunarySumRange a 1 n m

/-- **Two-block product-moment formula**:
$\mathbb{E}[S_{p_1,q_1}^u S_{p_2,q_2}^v]$ equals $2^{-(u+v)}$ times the number of pairs of signed
tuples $(T_1, T_2)$ whose combined signed sum $\sum \varepsilon_{1,r} a_{k_{1,r}} +
\sum \varepsilon_{2,r} a_{k_{2,r}}$ vanishes. -/
theorem integral_lacunarySumRange_pow_mul_pow (a : ℕ → ℕ) (p₁ q₁ p₂ q₂ u v : ℕ) :
    ∫ ω, lacunarySumRange a p₁ q₁ ω ^ u * lacunarySumRange a p₂ q₂ ω ^ v ∂(uniformMeasure 0 1) =
      (1 / (2 : ℝ) ^ (u + v)) *
        ((((Fintype.piFinset (fun _ : Fin u ↦ Finset.Icc p₁ q₁) ×ˢ
              (Finset.univ : Finset (Fin u → Bool))) ×ˢ
            (Fintype.piFinset (fun _ : Fin v ↦ Finset.Icc p₂ q₂) ×ˢ
              (Finset.univ : Finset (Fin v → Bool)))).filter
          (fun T ↦
            (∑ r : Fin u, (if T.1.2 r then (1 : ℤ) else -1) * (a (T.1.1 r) : ℤ)) +
            (∑ r : Fin v, (if T.2.2 r then (1 : ℤ) else -1) * (a (T.2.1 r) : ℤ)) = 0)).card :
              ℝ) := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  let S₁ := Fintype.piFinset (fun _ : Fin u ↦ Finset.Icc p₁ q₁) ×ˢ
    (Finset.univ : Finset (Fin u → Bool))
  let S₂ := Fintype.piFinset (fun _ : Fin v ↦ Finset.Icc p₂ q₂) ×ˢ
    (Finset.univ : Finset (Fin v → Bool))
  let Z₁ : (Fin u → ℕ) × (Fin u → Bool) → ℤ :=
    fun T ↦ ∑ r : Fin u, (if T.2 r then (1 : ℤ) else -1) * (a (T.1 r) : ℤ)
  let Z₂ : (Fin v → ℕ) × (Fin v → Bool) → ℤ :=
    fun T ↦ ∑ r : Fin v, (if T.2 r then (1 : ℤ) else -1) * (a (T.1 r) : ℤ)
  have hexpand : ∀ ω : ℝ,
      ((lacunarySumRange a p₁ q₁ ω ^ u * lacunarySumRange a p₂ q₂ ω ^ v : ℝ) : ℂ) =
        (1 / 2 : ℂ) ^ (u + v) *
          ∑ T ∈ S₁ ×ˢ S₂,
            Complex.exp (2 * Real.pi * Complex.I * ((Z₁ T.1 + Z₂ T.2 : ℤ) : ℂ) * (ω : ℂ)) := by
    intro ω
    rw [Complex.ofReal_mul, ofReal_lacunarySumRange_pow, ofReal_lacunarySumRange_pow]
    calc ((1 / 2 : ℂ) ^ u * ∑ T₁ ∈ S₁, Complex.exp (2 * Real.pi * Complex.I * (Z₁ T₁ : ℂ) * ω)) *
            ((1 / 2 : ℂ) ^ v *
              ∑ T₂ ∈ S₂, Complex.exp (2 * Real.pi * Complex.I * (Z₂ T₂ : ℂ) * ω))
        = (1 / 2 : ℂ) ^ (u + v) *
            ((∑ T₁ ∈ S₁, Complex.exp (2 * Real.pi * Complex.I * (Z₁ T₁ : ℂ) * ω)) *
             (∑ T₂ ∈ S₂, Complex.exp (2 * Real.pi * Complex.I * (Z₂ T₂ : ℂ) * ω))) := by
          rw [pow_add]; ring
      _ = (1 / 2 : ℂ) ^ (u + v) *
            ∑ T ∈ S₁ ×ˢ S₂,
              Complex.exp (2 * Real.pi * Complex.I * ((Z₁ T.1 + Z₂ T.2 : ℤ) : ℂ) * (ω : ℂ)) := by
          congr 1
          rw [Finset.sum_product (s := S₁) (t := S₂), Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun T₁ _ ↦ Finset.sum_congr rfl fun T₂ _ ↦ ?_
          rw [← Complex.exp_add]
          congr 1
          push_cast
          ring
  simp_rw [hexpand]
  rw [integral_const_mul,
    integral_finsetSum _ fun T _ ↦ integrable_cexp_two_pi_I_mul_uniformMeasure _]
  simp_rw [integral_cexp_two_pi_I_mul_uniformMeasure, Finset.sum_boole]
  push_cast
  rw [one_div_pow]

private lemma ofReal_indepCosSum_pow (a : ℕ → ℕ) (p q m : ℕ) (u : ℕ → ℝ) :
    ((indepCosSum a p q u ^ m : ℝ) : ℂ) =
      (1 / 2 : ℂ) ^ m *
        ∑ T ∈ Fintype.piFinset (fun _ : Fin m ↦ Finset.Icc p q) ×ˢ
            (Finset.univ : Finset (Fin m → Bool)),
          ∏ k ∈ Finset.Icc p q,
            Complex.exp (2 * Real.pi * Complex.I *
              (((∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ T.1 r = k),
                (if T.2 r then (1 : ℤ) else -1)) * (a k : ℤ) : ℤ) : ℂ) * (u k : ℂ)) := by
  rw [indepCosSum_def, Complex.ofReal_pow, Complex.ofReal_sum]
  simp_rw [ofReal_cos_two_pi_mul]
  rw [← Finset.mul_sum, mul_pow, Finset.sum_pow']
  congr 1
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun f hf ↦ ?_
  have hf_mem : ∀ r : Fin m, f r ∈ Finset.Icc p q := Fintype.mem_piFinset.mp hf
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun ε _ ↦ ?_
  rw [← Finset.prod_fiberwise_of_maps_to (g := f) (t := Finset.Icc p q)
    (fun r _ ↦ hf_mem r)]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [← Complex.exp_sum]
  congr 1
  calc ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ f r = k),
          2 * (Real.pi : ℂ) * Complex.I *
            (((if ε r then (1 : ℤ) else -1) * (a (f r) : ℤ) : ℤ) : ℂ) * (u (f r) : ℂ)
      = ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ f r = k),
          2 * (Real.pi : ℂ) * Complex.I *
            (((if ε r then (1 : ℤ) else -1) * (a k : ℤ) : ℤ) : ℂ) * (u k : ℂ) := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [(Finset.mem_filter.mp hr).2]
    _ = 2 * (Real.pi : ℂ) * Complex.I *
          (((∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ f r = k),
            (if ε r then (1 : ℤ) else -1)) * (a k : ℤ) : ℤ) : ℂ) * (u k : ℂ) := by
        push_cast
        rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]

/-- **Combinatorial moment formula for the independent model**: when $a_k \ge 1$ on $[p, q]$,
$\mathbb{E}[\widetilde{S}_{p,q}^m]$ equals $2^{-m}$ times the number of coordinatewise-balanced
tuples $(k_1,\dots,k_m; \varepsilon_1,\dots,\varepsilon_m) \in [p, q]^m \times \{\pm 1\}^m$, i.e.
tuples where for every $k \in [p, q]$ the signs $\varepsilon_r$ with $k_r = k$ sum to $0$. -/
theorem moment_indepCosSum {a : ℕ → ℕ} {p q : ℕ} (ha : ∀ k ∈ Finset.Icc p q, 1 ≤ a k) (m : ℕ) :
    moment (indepCosSum a p q) m indepUniformMeasure =
      (1 / (2 : ℝ) ^ m) *
        (((Fintype.piFinset (fun _ : Fin m ↦ Finset.Icc p q) ×ˢ
            (Finset.univ : Finset (Fin m → Bool))).filter
          (fun T ↦ ∀ k ∈ Finset.Icc p q,
            ∑ r ∈ Finset.univ.filter (fun r ↦ T.1 r = k),
              (if T.2 r then (1 : ℤ) else -1) = 0)).card : ℝ) := by
  apply Complex.ofReal_injective
  rw [moment_def]
  change ((∫ u, indepCosSum a p q u ^ m ∂indepUniformMeasure : ℝ) : ℂ) = _
  rw [← integral_complex_ofReal]
  simp_rw [ofReal_indepCosSum_pow]
  let c : ((Fin m → ℕ) × (Fin m → Bool)) → ℕ → ℤ := fun T k ↦
    ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ T.1 r = k), (if T.2 r then (1 : ℤ) else -1)
  have hint : ∀ T ∈ Fintype.piFinset (fun _ : Fin m ↦ Finset.Icc p q) ×ˢ
      (Finset.univ : Finset (Fin m → Bool)),
      Integrable (fun u : ℕ → ℝ ↦ ∏ k ∈ Finset.Icc p q,
        Complex.exp (2 * Real.pi * Complex.I * ((c T k * (a k : ℤ) : ℤ) : ℂ) * (u k : ℂ)))
        indepUniformMeasure := by
    intro T _
    refine Integrable.of_bound (by fun_prop : Measurable fun u : ℕ → ℝ ↦
      ∏ k ∈ Finset.Icc p q,
        Complex.exp (2 * Real.pi * Complex.I *
          ((c T k * (a k : ℤ) : ℤ) : ℂ) * (u k : ℂ))).aestronglyMeasurable 1 ?_
    refine Filter.Eventually.of_forall fun u ↦ ?_
    rw [norm_prod]
    refine Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ ?_
    have hre : (2 * (Real.pi : ℂ) * Complex.I *
        ((c T k * (a k : ℤ) : ℤ) : ℂ) * (u k : ℂ)).re = 0 := by
      have harg : 2 * (Real.pi : ℂ) * Complex.I * ((c T k * (a k : ℤ) : ℤ) : ℂ) * (u k : ℂ) =
          (((2 * Real.pi * (c T k * (a k : ℤ) : ℝ) * u k : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
    rw [Complex.norm_exp, hre, Real.exp_zero]
  rw [integral_const_mul, integral_finsetSum _ hint]
  have heval : ∀ T ∈ Fintype.piFinset (fun _ : Fin m ↦ Finset.Icc p q) ×ˢ
      (Finset.univ : Finset (Fin m → Bool)),
      ∫ u, ∏ k ∈ Finset.Icc p q,
        Complex.exp (2 * Real.pi * Complex.I * ((c T k * (a k : ℤ) : ℤ) : ℂ) * (u k : ℂ))
        ∂indepUniformMeasure =
      if ∀ k ∈ Finset.Icc p q, c T k = 0 then (1 : ℂ) else 0 := by
    intro T _
    let f : ℕ → ℝ → ℂ := fun k x ↦
      Complex.exp (2 * Real.pi * Complex.I * ((c T k * (a k : ℤ) : ℤ) : ℂ) * (x : ℂ))
    have hind_all : iIndepFun (fun k (u : ℕ → ℝ) ↦ f k (u k)) indepUniformMeasure :=
      iIndepFun_infinitePi (P := fun _ : ℕ ↦ uniformMeasure 0 1) (X := f)
        (fun k ↦ by dsimp [f]; fun_prop)
    have hind : iIndepFun (fun (k : Finset.Icc p q) (u : ℕ → ℝ) ↦ f k.1 (u k.1))
        indepUniformMeasure :=
      hind_all.precomp Subtype.val_injective
    have hprod_eq :
        ∫ u, ∏ k ∈ Finset.Icc p q, f k (u k) ∂indepUniformMeasure =
          ∫ u, ∏ k : Finset.Icc p q, f k.1 (u k.1) ∂indepUniformMeasure := by
      congr 1 with u
      exact (Finset.prod_coe_sort (Finset.Icc p q) (fun k ↦ f k (u k))).symm
    change ∫ u, ∏ k ∈ Finset.Icc p q, f k (u k) ∂indepUniformMeasure = _
    rw [hprod_eq, hind.integral_fun_prod_eq_prod_integral (fun k ↦
      (by dsimp [f]; fun_prop : Measurable fun u : ℕ → ℝ ↦ f k.1 (u k.1)).aestronglyMeasurable),
      Finset.prod_coe_sort (Finset.Icc p q) (fun k ↦ ∫ u, f k (u k) ∂indepUniformMeasure)]
    have hcoord : ∀ k ∈ Finset.Icc p q,
        ∫ u, f k (u k) ∂indepUniformMeasure = if c T k = 0 then (1 : ℂ) else 0 := by
      intro k hk
      have hmap : ∫ u, f k (u k) ∂indepUniformMeasure = ∫ ω, f k ω ∂(uniformMeasure 0 1) := by
        rw [← (measurePreserving_eval_indepUniformMeasure k).map_eq]
        exact (integral_map (measurable_pi_apply k).aemeasurable
          (by dsimp [f]; fun_prop : Continuous (f k)).aestronglyMeasurable).symm
      rw [hmap, integral_cexp_two_pi_I_mul_uniformMeasure (c T k * (a k : ℤ))]
      have ha_ne : a k ≠ 0 := by have := ha k hk; omega
      simp [mul_eq_zero, ha_ne]
    rw [Finset.prod_congr rfl hcoord, Finset.prod_boole]
  rw [Finset.sum_congr rfl heval, Finset.sum_boole]
  push_cast
  rw [one_div_pow]

/-- **Combinatorial moment formula for partial sums of the independent model**: when $a_k \ge 1$
for $1 \le k \le n$, $\mathbb{E}[\widetilde{S}_n^m]$ equals $2^{-m}$ times the number of
coordinatewise-balanced tuples in $\{1, \dots, n\}^m \times \{\pm 1\}^m$. -/
theorem moment_indepLacunarySum {a : ℕ → ℕ} {n : ℕ} (ha : ∀ k ∈ Finset.Icc 1 n, 1 ≤ a k)
    (m : ℕ) :
    moment (indepLacunarySum a n) m indepUniformMeasure =
      (1 / (2 : ℝ) ^ m) *
        (((Fintype.piFinset (fun _ : Fin m ↦ Finset.Icc 1 n) ×ˢ
            (Finset.univ : Finset (Fin m → Bool))).filter
          (fun T ↦ ∀ k ∈ Finset.Icc 1 n,
            ∑ r ∈ Finset.univ.filter (fun r ↦ T.1 r = k),
              (if T.2 r then (1 : ℤ) else -1) = 0)).card : ℝ) :=
  moment_indepCosSum ha m

end Papers.arxiv_2512_15501
