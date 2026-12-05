module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Ferko, James Halverson, "Quantum
   Mechanics and Neural Networks", arXiv:2504.05462 (v1), https://arxiv.org/abs/2504.05462.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05462.DeepNNQMArch
public import Papers.arxiv_2504_05462.OrnsteinUhlenbeck

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Deep NN-QM with Ornstein–Uhlenbeck Inputs (Section 4.2.2)

Formalization of Section 4.2.2 (`\label{sec:NN_of_OU}`, lines 1221–1328, eqs. 4.37–4.40) of
Christian Ferko and James Halverson, *"Quantum Mechanics and Neural Networks"*
(`arXiv:2504.05462v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):
- Zero-bias hyperbolic-tangent deep neural network architecture (`TanhNNParam`, `tanhNNWeightLaw`,
  `tanhNNArch`, eqs. 4.37–4.39) with i.i.d. $\mathcal{N}(0, 1)$ weights $w_i^{(1)}, w_{ij}^{(0)}$
  and activation $\sigma(z) = \tanh(z)$.
- General preservation theorems for `ouTanhNNProcess d N Y`: reflection positivity (`(E4)`),
  Euclidean invariance (`(E1)`), minimal quantum mechanical model (`IsMQM`), tempered Schwinger
  functions (`(E0)`), vanishing one-point function, and uniform second-moment bound $\le d^2$
  for $N \ge 1$.
- Instantiation on $d$ independent stationary Ornstein–Uhlenbeck processes (`ouJointLaw`,
  `ouCoordProcess`, `ouTanhNN`) and the paper's benchmark architecture (`ouTanhNNBenchmark` with
  $d = 3$, $N = 10$, line 1232 & Table 2), as well as deterministic-weight realizations
  (`ouTanhNNDeterministic`, line 1238 & Section 5 line 1350).

## Source correspondence & errata
- `main.tex` (`arXiv:2504.05462v1`), Section 4.2.2 (lines 1221–1328):
  Eq. (4.37) `\label{nn_ou_arch}`, Eq. (4.38) `\label{tanh}`, Eq. (4.39) `\label{wdist}`,
  Eq. (4.40) `\label{shift_mixing}` (counterexample formalized in
  `not_isMixing_random_rademacher_shift` in `DeepNNQMArch.lean`), and Table 2
  `\label{tab:uncertainties_NN_OU}`. Errata: None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2504_05462

/-! ### 1. Analytic Bounds on `Real.tanh` and the Zero-Bias `tanh` Architecture -/

section TanhArchitecture

/-- Pointwise bound $|\tanh(x)| \le 1$ for all $x \in \mathbb{R}$. -/
theorem abs_tanh_le_one (x : ℝ) : |Real.tanh x| ≤ 1 := by
  have hc_pos : 0 < Real.cosh x := Real.cosh_pos x
  have hsq : Real.sinh x ^ 2 ≤ Real.cosh x ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq x]
  have habs : |Real.sinh x| ≤ Real.cosh x := by
    rw [← abs_of_pos hc_pos]
    exact sq_le_sq.mp hsq
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos hc_pos]
  exact (div_le_one hc_pos).mpr habs

/-- Global $1$-Lipschitz bound $|\tanh(x) - \tanh(y)| \le |x - y|$ for all $x, y \in \mathbb{R}$. -/
theorem abs_tanh_sub_tanh_le (x y : ℝ) : |Real.tanh x - Real.tanh y| ≤ |x - y| := by
  have hderiv : ∀ z ∈ (Set.univ : Set ℝ),
      HasDerivWithinAt Real.tanh (1 / Real.cosh z ^ 2) Set.univ z :=
    fun z _ ↦ (Real.hasDerivAt_tanh z).hasDerivWithinAt
  have hbound : ∀ z ∈ (Set.univ : Set ℝ), ‖1 / Real.cosh z ^ 2‖ ≤ (1 : ℝ) := fun z _ ↦ by
    have hc1 : (1 : ℝ) ≤ Real.cosh z := Real.one_le_cosh z
    have hc2 : (1 : ℝ) ≤ Real.cosh z ^ 2 := by nlinarith
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ hc2 (by positivity)
  simpa only [Real.norm_eq_abs, one_mul] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound convex_univ
      (Set.mem_univ y) (Set.mem_univ x)

/-- Weight space $\Theta_{d, N} = \mathbb{R}^N \times \mathbb{R}^{N \times d}$ for the zero-bias
two-layer `tanh` network $(w^{(1)}, w^{(0)})$ (eqs. 4.37, 4.39). -/
abbrev TanhNNParam (d N : ℕ) := (Fin N → ℝ) × (Fin N → Fin d → ℝ)

/-- Standard i.i.d. Gaussian weight law $w_i^{(1)}, w_{ij}^{(0)} \sim \mathcal{N}(0, 1)$
(eq. 4.39 `\label{wdist}`). -/
noncomputable def tanhNNWeightLaw (d N : ℕ) : Measure (TanhNNParam d N) :=
  (Measure.pi fun _ : Fin N ↦ gaussianReal 0 1).prod
    (Measure.pi fun _ : Fin N ↦ Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)

/-- Definitional unfolding of `tanhNNWeightLaw`. -/
theorem tanhNNWeightLaw_def (d N : ℕ) : tanhNNWeightLaw d N =
    (Measure.pi fun _ : Fin N ↦ gaussianReal 0 1).prod
      (Measure.pi fun _ : Fin N ↦ Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) := rfl

instance instIsProbabilityMeasure_tanhNNWeightLaw (d N : ℕ) :
    IsProbabilityMeasure (tanhNNWeightLaw d N) := by
  rw [tanhNNWeightLaw_def]; infer_instance

/-- Zero-bias `tanh` neural network map (eqs. 4.37–4.38 `\label{nn_ou_arch}`):
$\Phi_w(y) = \frac{1}{\sqrt{N}} \sum_{i=1}^N \sum_{j=1}^d w_i^{(1)} \tanh(w_{ij}^{(0)} y_j)$. -/
noncomputable def tanhNNArch (d N : ℕ) (w : TanhNNParam d N) (y : Fin d → ℝ) : ℝ :=
  (1 / Real.sqrt N) * ∑ i : Fin N, ∑ j : Fin d, w.1 i * Real.tanh (w.2 i j * y j)

/-- Definitional unfolding of `tanhNNArch`. -/
theorem tanhNNArch_def (d N : ℕ) : tanhNNArch d N = fun w y ↦
    (1 / Real.sqrt N) * ∑ i : Fin N, ∑ j : Fin d, w.1 i * Real.tanh (w.2 i j * y j) := rfl

/-- Pointwise evaluation of `tanhNNArch`. -/
@[simp, grind =] theorem tanhNNArch_apply (d N : ℕ) (w : TanhNNParam d N) (y : Fin d → ℝ) :
    tanhNNArch d N w y =
      (1 / Real.sqrt N) * ∑ i : Fin N, ∑ j : Fin d, w.1 i * Real.tanh (w.2 i j * y j) := rfl

/-- Uniform-in-$y$ envelope bound on `tanhNNArch` using $|\tanh| \le 1$:
$|\Phi_w(y)| \le \frac{d}{\sqrt{N}} \sum_{i=1}^N |w_i^{(1)}|$. -/
theorem abs_tanhNNArch_le (d N : ℕ) (w : TanhNNParam d N) (y : Fin d → ℝ) :
    |tanhNNArch d N w y| ≤ (1 / Real.sqrt N) * (d : ℝ) * ∑ i : Fin N, |w.1 i| := by
  rw [tanhNNArch_apply, abs_mul, abs_of_nonneg (by positivity)]
  have hsum : |∑ i : Fin N, ∑ j : Fin d, w.1 i * Real.tanh (w.2 i j * y j)| ≤
      (d : ℝ) * ∑ i : Fin N, |w.1 i| := by
    calc |∑ i : Fin N, ∑ j : Fin d, w.1 i * Real.tanh (w.2 i j * y j)|
        ≤ ∑ i : Fin N, |∑ j : Fin d, w.1 i * Real.tanh (w.2 i j * y j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin N, ∑ j : Fin d, |w.1 i * Real.tanh (w.2 i j * y j)| :=
          Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin N, ∑ _j : Fin d, |w.1 i| := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (abs_tanh_le_one _)
      _ = (d : ℝ) * ∑ i : Fin N, |w.1 i| := by
          simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
  calc (1 / Real.sqrt N) * |∑ i : Fin N, ∑ j : Fin d, w.1 i * Real.tanh (w.2 i j * y j)|
      ≤ (1 / Real.sqrt N) * ((d : ℝ) * ∑ i : Fin N, |w.1 i|) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (1 / Real.sqrt N) * (d : ℝ) * ∑ i : Fin N, |w.1 i| := by ring

/-- Oddness of `tanhNNArch` under sign reversal $w^{(1)} \mapsto -w^{(1)}$ of the readout layer. -/
theorem tanhNNArch_neg_fst (d N : ℕ) (w : TanhNNParam d N) (y : Fin d → ℝ) :
    tanhNNArch d N (-w.1, w.2) y = -tanhNNArch d N w y := by
  simp only [tanhNNArch_apply, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, mul_neg]

/-- Joint measurability of `tanhNNArch d N` in `(w, y)`. -/
theorem measurable_tanhNNArch (d N : ℕ) : Measurable (Function.uncurry (tanhNNArch d N)) := by
  unfold Function.uncurry tanhNNArch
  refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
    Finset.measurable_sum Finset.univ fun j _ ↦ ?_)
  have hw1 : Measurable (fun p : TanhNNParam d N × (Fin d → ℝ) ↦ p.1.1 i) :=
    (measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)
  have hw0 : Measurable (fun p : TanhNNParam d N × (Fin d → ℝ) ↦ p.1.2 i j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst))
  have hy : Measurable (fun p : TanhNNParam d N × (Fin d → ℝ) ↦ p.2 j) :=
    (measurable_pi_apply j).comp measurable_snd
  exact hw1.mul (Real.continuous_tanh.measurable.comp (hw0.mul hy))

private lemma memLp_tanhNNWeightLaw_fst (d N : ℕ) (i : Fin N) (p : ℝ≥0) :
    MemLp (fun w : TanhNNParam d N ↦ w.1 i) p (tanhNNWeightLaw d N) := by
  have hlaw : HasLaw (fun w : TanhNNParam d N ↦ w.1 i) (gaussianReal 0 1)
      (tanhNNWeightLaw d N) := by
    refine ⟨((measurable_pi_apply i).comp measurable_fst).aemeasurable, ?_⟩
    change ((Measure.pi fun _ : Fin N ↦ gaussianReal 0 1).prod
      (Measure.pi fun _ : Fin N ↦ Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)).map
        ((fun u : Fin N → ℝ ↦ u i) ∘ Prod.fst) = gaussianReal 0 1
    rw [← Measure.map_map (measurable_pi_apply i) measurable_fst,
      measurePreserving_fst.map_eq, (measurePreserving_eval _ i).map_eq]
  exact hlaw.memLp (memLp_id_gaussianReal p)

private lemma memLp_tanhNNWeightLaw_snd (d N : ℕ) (i : Fin N) (j : Fin d) (p : ℝ≥0) :
    MemLp (fun w : TanhNNParam d N ↦ w.2 i j) p (tanhNNWeightLaw d N) := by
  have hlaw : HasLaw (fun w : TanhNNParam d N ↦ w.2 i j) (gaussianReal 0 1)
      (tanhNNWeightLaw d N) := by
    refine ⟨((measurable_pi_apply j).comp
      ((measurable_pi_apply i).comp measurable_snd)).aemeasurable, ?_⟩
    have hcomp : (fun w : TanhNNParam d N ↦ w.2 i j) =
        ((fun v : Fin d → ℝ ↦ v j) ∘ (fun u : Fin N → Fin d → ℝ ↦ u i)) ∘ Prod.snd := rfl
    rw [hcomp]
    change ((Measure.pi fun _ : Fin N ↦ gaussianReal 0 1).prod
      (Measure.pi fun _ : Fin N ↦ Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)).map
        (((fun v : Fin d → ℝ ↦ v j) ∘ (fun u : Fin N → Fin d → ℝ ↦ u i)) ∘ Prod.snd) =
      gaussianReal 0 1
    rw [← Measure.map_map ((measurable_pi_apply j).comp (measurable_pi_apply i)) measurable_snd,
      measurePreserving_snd.map_eq,
      ← Measure.map_map (measurable_pi_apply j) (measurable_pi_apply i),
      (measurePreserving_eval _ i).map_eq, (measurePreserving_eval _ j).map_eq]
  exact hlaw.memLp (memLp_id_gaussianReal p)

private lemma memLp_tanhNNWeightLaw_envelope (d N : ℕ) (p : ℝ≥0) :
    MemLp (fun w : TanhNNParam d N ↦ (1 / Real.sqrt N) * (d : ℝ) * ∑ i : Fin N, |w.1 i|)
      p (tanhNNWeightLaw d N) := by
  have hsum : MemLp (fun w : TanhNNParam d N ↦ ∑ i : Fin N, |w.1 i|) p (tanhNNWeightLaw d N) :=
    memLp_finsetSum Finset.univ fun i _ ↦ (memLp_tanhNNWeightLaw_fst d N i p).abs
  exact hsum.const_mul ((1 / Real.sqrt N) * (d : ℝ))

end TanhArchitecture

/-! ### 2. General Deep NN-QM Output Process & Preservation Theorems -/

section GeneralTanhNNProcess

/-- Output stochastic process
$x_t(\omega, w) = \Phi_w(y_t^{(1)}(\omega), \ldots, y_t^{(d)}(\omega))$
formed by feeding $d$ input processes `Y` into the zero-bias `tanh` architecture with independent
weights $w \sim \mathrm{tanhNNWeightLaw}(d, N)$ (eq. 4.37). -/
noncomputable def ouTanhNNProcess {Ω : Type*} (d N : ℕ) (Y : Fin d → ℝ → Ω → ℝ) (t : ℝ)
    (ωw : Ω × TanhNNParam d N) : ℝ :=
  tanhNNArch d N ωw.2 (fun j ↦ Y j t ωw.1)

/-- Definitional unfolding of `ouTanhNNProcess`. -/
theorem ouTanhNNProcess_def {Ω : Type*} (d N : ℕ) (Y : Fin d → ℝ → Ω → ℝ) :
    ouTanhNNProcess d N Y = fun t ωw ↦ tanhNNArch d N ωw.2 (fun j ↦ Y j t ωw.1) := rfl

/-- Pointwise evaluation of `ouTanhNNProcess`. -/
@[simp, grind =] theorem ouTanhNNProcess_apply {Ω : Type*} (d N : ℕ) (Y : Fin d → ℝ → Ω → ℝ)
    (t : ℝ) (ωw : Ω × TanhNNParam d N) :
    ouTanhNNProcess d N Y t ωw = tanhNNArch d N ωw.2 (fun j ↦ Y j t ωw.1) := rfl

/-- Measurability of `ouTanhNNProcess d N Y t` at every time $t$. -/
theorem measurable_ouTanhNNProcess {Ω : Type*} [MeasurableSpace Ω] {d N : ℕ}
    {Y : Fin d → ℝ → Ω → ℝ} (hY : ∀ j t, Measurable (Y j t)) (t : ℝ) :
    Measurable (ouTanhNNProcess d N Y t) :=
  (measurable_tanhNNArch d N).comp
    (measurable_snd.prodMk (Measurable.of_eval fun j ↦ (hY j t).comp measurable_fst))

private lemma integrable_of_bdd_ou {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {f : Ω → E} (hf : Measurable f) {C : ℝ}
    (hC : ∀ ω, ‖f ω‖ ≤ C) : Integrable f P :=
  Integrable.mono' (integrable_const (max C 0)) hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ (hC ω).trans (le_max_left C 0))

private lemma prod_abs_le_pow {n : ℕ} {a : Fin n → ℝ} {M : ℝ} (ha : ∀ i, |a i| ≤ M) :
    ∏ i : Fin n, |a i| ≤ M ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_succ, pow_succ']
    exact mul_le_mul (ha 0) (ih fun i ↦ ha i.succ)
      (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) ((abs_nonneg (a 0)).trans (ha 0))

/-- **Reflection positivity `(E4)` for `ouTanhNNProcess`** (Theorem `\label{deep_nnqm_theorem}`,
Section 4.2.2 line 1238): if the input processes `Y` are jointly reflection positive, then
`ouTanhNNProcess d N Y` is reflection positive. -/
theorem isReflectionPositive_ouTanhNNProcess {Ω : Type*} [MeasurableSpace Ω] {d N : ℕ}
    {Y : Fin d → ℝ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : ∀ j t, Measurable (Y j t)) (hJ : IsJointReflectionPositive Y P) :
    IsReflectionPositive (ouTanhNNProcess d N Y) (P.prod (tanhNNWeightLaw d N)) := by
  intro n t ht F hF ⟨C, hC⟩
  let Pθ := tanhNNWeightLaw d N
  let H : Ω × TanhNNParam d N → ℂ := fun ωw ↦
    F (fun k ↦ ouTanhNNProcess d N Y (t k) ωw) *
      starRingEnd ℂ (F (fun k ↦ ouTanhNNProcess d N Y (-t k) ωw))
  have hH_meas : Measurable H :=
    (hF.comp (Measurable.of_eval fun k ↦ (measurable_ouTanhNNProcess hY (t k)))).mul
      (continuous_star.measurable.comp
        (hF.comp (Measurable.of_eval fun k ↦ (measurable_ouTanhNNProcess hY (-t k)))))
  have hH_bdd : ∀ ωw, ‖H ωw‖ ≤ max C 0 ^ 2 := fun ωw ↦ by
    dsimp [H]; rw [norm_mul, Complex.norm_conj, pow_two]
    exact mul_le_mul ((hC _).trans (le_max_left C 0)) ((hC _).trans (le_max_left C 0))
      (norm_nonneg _) (le_max_right C 0)
  have hH_int : Integrable H (P.prod Pθ) := integrable_of_bdd_ou hH_meas hH_bdd
  have hslice (w : TanhNNParam d N) : ∃ r : ℝ, 0 ≤ r ∧ (∫ ω, H (ω, w) ∂P) = (r : ℂ) := by
    let Fw : (Fin n → Fin d → ℝ) → ℂ := fun x ↦ F (fun k ↦ tanhNNArch d N w (x k))
    have hFw : Measurable Fw := hF.comp (Measurable.of_eval fun k ↦
      (measurable_tanhNNArch d N).comp (measurable_const.prodMk (measurable_pi_apply k)))
    exact hJ n t ht Fw hFw ⟨C, fun _ ↦ hC _⟩
  let g : TanhNNParam d N → ℂ := fun w ↦ ∫ ω, H (ω, w) ∂P
  have hg_int : Integrable g Pθ := hH_int.integral_prod_right
  refine ⟨(∫ w, g w ∂Pθ).re, ?_, ?_⟩
  · change 0 ≤ RCLike.re (∫ w, g w ∂Pθ)
    rw [← integral_re hg_int]
    refine integral_nonneg fun w ↦ ?_
    obtain ⟨r, hr, hrg⟩ := hslice w; dsimp [g]; rw [hrg]; simpa using hr
  · rw [integral_prod_symm H hH_int]
    refine Complex.ext rfl ?_
    change RCLike.im (∫ w, g w ∂Pθ) = 0
    rw [← integral_im hg_int]
    have him0 : (fun w ↦ (g w).im) = fun _ ↦ (0 : ℝ) := funext fun w ↦ by
      obtain ⟨r, _, hrg⟩ := hslice w; dsimp [g]; rw [hrg]; simp
    simp [him0]

private lemma map_ouTanhNNProcess_eval {Ω : Type*} [MeasurableSpace Ω] {d N : ℕ}
    {Y : Fin d → ℝ → Ω → ℝ} (P : Measure Ω) (hY : ∀ j t, Measurable (Y j t))
    {n : ℕ} (s : Fin n → ℝ) :
    (P.prod (tanhNNWeightLaw d N)).map (fun ωw (k : Fin n) ↦ ouTanhNNProcess d N Y (s k) ωw) =
      ((P.map (fun ω (k : Fin n) (j : Fin d) ↦ Y j (s k) ω)).prod
        ((tanhNNWeightLaw d N).map id)).map
        (fun p : (Fin n → Fin d → ℝ) × TanhNNParam d N ↦ fun k ↦ tanhNNArch d N p.2 (p.1 k)) := by
  let Ψ : (Fin n → Fin d → ℝ) × TanhNNParam d N → Fin n → ℝ :=
    fun p k ↦ tanhNNArch d N p.2 (p.1 k)
  have hΨ : Measurable Ψ := Measurable.of_eval fun k ↦
    (measurable_tanhNNArch d N).comp
      (measurable_snd.prodMk ((measurable_pi_apply k).comp measurable_fst))
  let F : Ω → Fin n → Fin d → ℝ := fun ω k j ↦ Y j (s k) ω
  have hF : Measurable F := Measurable.of_eval fun k ↦ Measurable.of_eval fun j ↦ hY j (s k)
  have hcomp : (fun ωw : Ω × TanhNNParam d N ↦ fun k : Fin n ↦ ouTanhNNProcess d N Y (s k) ωw) =
      Ψ ∘ Prod.map F id := rfl
  rw [hcomp, ← Measure.map_map hΨ (hF.prodMap measurable_id),
    ← Measure.map_prod_map P (tanhNNWeightLaw d N) hF measurable_id]

/-- **Euclidean invariance `(E1)` for `ouTanhNNProcess`** (Section 4.2.2): if the input processes
`Y` are jointly stationary and time-reflection symmetric, then `ouTanhNNProcess d N Y` is
Euclidean invariant. -/
theorem isEuclideanInvariant_ouTanhNNProcess {Ω : Type*} [MeasurableSpace Ω] {d N : ℕ}
    {Y : Fin d → ℝ → Ω → ℝ} {P : Measure Ω}
    (hY : ∀ j t, Measurable (Y j t)) (hE : IsJointEuclideanInvariant Y P) :
    IsEuclideanInvariant (ouTanhNNProcess d N Y) (P.prod (tanhNNWeightLaw d N)) := by
  refine isEuclideanInvariant_iff_stationary_and_timeSymmetric.mpr ⟨fun τ n t ↦ ?_, fun n t ↦ ?_⟩
  · rw [map_ouTanhNNProcess_eval P hY t,
      map_ouTanhNNProcess_eval P hY (fun k ↦ t k + τ), hE.1 τ n t]
  · rw [map_ouTanhNNProcess_eval P hY t,
      map_ouTanhNNProcess_eval P hY (fun k ↦ -t k), hE.2 n t]

/-- **Tempered Schwinger functions `(E0)` for `ouTanhNNProcess`**: because $|\tanh| \le 1$ and the
readout weights $w_i^{(1)} \sim \mathcal{N}(0, 1)$ have finite moments of every order, all
$n$-point Schwinger functions of `ouTanhNNProcess d N Y` are uniformly bounded across all
$t \in \mathbb{R}^n$. -/
theorem isTemperedSchwinger_ouTanhNNProcess {Ω : Type*} [MeasurableSpace Ω] {d N : ℕ}
    {Y : Fin d → ℝ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : ∀ j t, Measurable (Y j t)) :
    IsTemperedSchwinger (ouTanhNNProcess d N Y) (P.prod (tanhNNWeightLaw d N)) := by
  let Pθ := tanhNNWeightLaw d N
  have : IsProbabilityMeasure Pθ := instIsProbabilityMeasure_tanhNNWeightLaw d N
  let B : TanhNNParam d N → ℝ := fun w ↦ (1 / Real.sqrt N) * (d : ℝ) * ∑ i : Fin N, |w.1 i|
  have hB_nonneg : ∀ w, 0 ≤ B w := fun w ↦
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  intro n
  have hBn_int : Integrable (fun w ↦ B w ^ n) Pθ := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hrpow := (memLp_tanhNNWeightLaw_envelope d N n).integrable_norm_rpow
        (Nat.cast_ne_zero.mpr hn.ne') ENNReal.coe_ne_top
      refine hrpow.congr (Filter.Eventually.of_forall fun w ↦ ?_)
      dsimp [B]
      rw [abs_of_nonneg (hB_nonneg w), ENNReal.toReal_natCast, Real.rpow_natCast]
  refine ⟨∫ w, B w ^ n ∂Pθ, 0, integral_nonneg fun w ↦ pow_nonneg (hB_nonneg w) n, fun t ↦ ?_⟩
  rw [pow_zero, mul_one, schwinger_def]
  have hint_rhs : Integrable (fun ωw : Ω × TanhNNParam d N ↦ B ωw.2 ^ n) (P.prod Pθ) :=
    ((memLp_one_iff_integrable.mpr hBn_int).comp_measurePreserving
      measurePreserving_snd).integrable le_rfl
  have hint_lhs : Integrable (fun ωw : Ω × TanhNNParam d N ↦
      ∏ i : Fin n, ouTanhNNProcess d N Y (t i) ωw) (P.prod Pθ) := by
    refine Integrable.mono' hint_rhs
      (Finset.measurable_prod Finset.univ fun i _ ↦
        measurable_ouTanhNNProcess hY (t i)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ωw ↦ ?_)
    rw [Real.norm_eq_abs, Finset.abs_prod]
    exact prod_abs_le_pow fun i ↦ abs_tanhNNArch_le d N ωw.2 _
  calc |∫ ωw, ∏ i : Fin n, ouTanhNNProcess d N Y (t i) ωw ∂(P.prod Pθ)|
      ≤ ∫ ωw, |∏ i : Fin n, ouTanhNNProcess d N Y (t i) ωw| ∂(P.prod Pθ) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ ωw, B ωw.2 ^ n ∂(P.prod Pθ) := integral_mono hint_lhs.abs hint_rhs fun ωw ↦ by
        rw [Finset.abs_prod]
        exact prod_abs_le_pow fun i ↦ abs_tanhNNArch_le d N ωw.2 _
    _ = ∫ w, B w ^ n ∂Pθ := by
        rw [integral_prod _ hint_rhs]
        simp [integral_const]

/-- **Minimal quantum mechanical model (`IsMQM`, `(P1)` & `(P2)`) for `ouTanhNNProcess`**: if each
input process $y_t^{(j)}$ is an `IsMQM`, then `ouTanhNNProcess d N Y` has finite second moments and
is mean-square continuous. -/
theorem isMQM_ouTanhNNProcess {Ω : Type*} [MeasurableSpace Ω] {d N : ℕ}
    {Y : Fin d → ℝ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : ∀ j, IsMQM (Y j) P) :
    IsMQM (ouTanhNNProcess d N Y) (P.prod (tanhNNWeightLaw d N)) := by
  let Pθ := tanhNNWeightLaw d N
  have : IsProbabilityMeasure Pθ := instIsProbabilityMeasure_tanhNNWeightLaw d N
  have hY_meas : ∀ j t, Measurable (Y j t) := fun j ↦ (hY j).measurable
  let B : TanhNNParam d N → ℝ := fun w ↦ (1 / Real.sqrt N) * (d : ℝ) * ∑ i : Fin N, |w.1 i|
  have hB2_memLp : MemLp B 2 Pθ := memLp_tanhNNWeightLaw_envelope d N 2
  have hB2_prod : MemLp (fun ωw : Ω × TanhNNParam d N ↦ B ωw.2) 2 (P.prod Pθ) := by
    have hmp : MeasurePreserving Prod.snd (P.prod Pθ) Pθ := measurePreserving_snd
    exact hB2_memLp.comp_measurePreserving hmp
  have hmemLp : ∀ r : ℝ, MemLp (ouTanhNNProcess d N Y r) 2 (P.prod Pθ) := fun r ↦
    MemLp.mono' hB2_prod (measurable_ouTanhNNProcess hY_meas r).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ωw ↦ by
        rw [Real.norm_eq_abs]; exact abs_tanhNNArch_le d N ωw.2 _)
  refine ⟨inferInstance, measurable_ouTanhNNProcess hY_meas, hmemLp, fun s ↦ ?_⟩
  let cw : TanhNNParam d N → ℝ := fun w ↦
    ((1 / Real.sqrt N) ^ 2 * (N * d : ℝ)) * ∑ i : Fin N, ∑ j : Fin d, w.1 i ^ 2 * w.2 i j ^ 2
  have hcw_nn : ∀ w, 0 ≤ cw w := fun w ↦ by dsimp [cw]; positivity
  have hcw_int : Integrable cw Pθ := by
    let μ₁ : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ gaussianReal 0 1
    let μ₀ : Measure (Fin N → Fin d → ℝ) :=
      Measure.pi fun _ : Fin N ↦ Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
    have h_u1_sq (i : Fin N) : Integrable (fun u : Fin N → ℝ ↦ u i ^ 2) μ₁ := by
      have hlaw : HasLaw (fun u : Fin N → ℝ ↦ u i) (gaussianReal 0 1) μ₁ :=
        ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
      exact (hlaw.memLp (memLp_id_gaussianReal 2)).integrable_sq
    have h_u0_sq (i : Fin N) (j : Fin d) :
        Integrable (fun v : Fin N → Fin d → ℝ ↦ v i j ^ 2) μ₀ := by
      have hlaw : HasLaw (fun v : Fin N → Fin d → ℝ ↦ v i j) (gaussianReal 0 1) μ₀ := by
        refine ⟨((measurable_pi_apply j).comp (measurable_pi_apply i)).aemeasurable, ?_⟩
        change μ₀.map ((fun v : Fin d → ℝ ↦ v j) ∘ (fun u : Fin N → Fin d → ℝ ↦ u i)) =
          gaussianReal 0 1
        rw [← Measure.map_map (measurable_pi_apply j) (measurable_pi_apply i),
          (measurePreserving_eval _ i).map_eq, (measurePreserving_eval _ j).map_eq]
      exact (hlaw.memLp (memLp_id_gaussianReal 2)).integrable_sq
    change Integrable (fun w : (Fin N → ℝ) × (Fin N → Fin d → ℝ) ↦ cw w) (μ₁.prod μ₀)
    refine (integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ (h_u1_sq i).mul_prod (h_u0_sq i j)).const_mul _
  have hpt_sq : ∀ (t : ℝ) (ωw : Ω × TanhNNParam d N),
      (ouTanhNNProcess d N Y t ωw - ouTanhNNProcess d N Y s ωw) ^ 2 ≤
        cw ωw.2 * ∑ j : Fin d, (Y j t ωw.1 - Y j s ωw.1) ^ 2 := fun t ωw ↦ by
    have hdiff : |ouTanhNNProcess d N Y t ωw - ouTanhNNProcess d N Y s ωw| ≤
        (1 / Real.sqrt N) * ∑ i : Fin N, ∑ j : Fin d,
          |ωw.2.1 i| * |ωw.2.2 i j| * |Y j t ωw.1 - Y j s ωw.1| := by
      rw [ouTanhNNProcess_apply, ouTanhNNProcess_apply, tanhNNArch_apply, tanhNNArch_apply,
        ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← Finset.sum_sub_distrib]
      calc |∑ i : Fin N, (∑ j : Fin d, ωw.2.1 i * Real.tanh (ωw.2.2 i j * Y j t ωw.1) -
            ∑ j : Fin d, ωw.2.1 i * Real.tanh (ωw.2.2 i j * Y j s ωw.1))|
          ≤ ∑ i : Fin N, |∑ j : Fin d, ωw.2.1 i * Real.tanh (ωw.2.2 i j * Y j t ωw.1) -
            ∑ j : Fin d, ωw.2.1 i * Real.tanh (ωw.2.2 i j * Y j s ωw.1)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin N, ∑ j : Fin d,
            |ωw.2.1 i * Real.tanh (ωw.2.2 i j * Y j t ωw.1) -
              ωw.2.1 i * Real.tanh (ωw.2.2 i j * Y j s ωw.1)| := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [← Finset.sum_sub_distrib]; exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin N, ∑ j : Fin d,
            |ωw.2.1 i| * |ωw.2.2 i j| * |Y j t ωw.1 - Y j s ωw.1| := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            rw [← mul_sub, abs_mul, mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            calc |Real.tanh (ωw.2.2 i j * Y j t ωw.1) - Real.tanh (ωw.2.2 i j * Y j s ωw.1)|
                ≤ |ωw.2.2 i j * Y j t ωw.1 - ωw.2.2 i j * Y j s ωw.1| :=
                  abs_tanh_sub_tanh_le _ _
              _ = |ωw.2.2 i j| * |Y j t ωw.1 - Y j s ωw.1| := by rw [← mul_sub, abs_mul]
    have hsq1 : (ouTanhNNProcess d N Y t ωw - ouTanhNNProcess d N Y s ωw) ^ 2 ≤
        ((1 / Real.sqrt N) * ∑ p ∈ (Finset.univ : Finset (Fin N × Fin d)),
          |ωw.2.1 p.1| * |ωw.2.2 p.1 p.2| * |Y p.2 t ωw.1 - Y p.2 s ωw.1|) ^ 2 := by
      rw [← sq_abs (ouTanhNNProcess d N Y t ωw - ouTanhNNProcess d N Y s ωw),
        Fintype.sum_prod_type]
      exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N × Fin d))
      (fun _ : Fin N × Fin d ↦ (1 : ℝ))
      (fun p ↦ |ωw.2.1 p.1| * |ωw.2.2 p.1 p.2| * |Y p.2 t ωw.1 - Y p.2 s ωw.1|)
    simp only [one_pow, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_mul] at hcs
    have hcs' : (∑ p ∈ (Finset.univ : Finset (Fin N × Fin d)),
        |ωw.2.1 p.1| * |ωw.2.2 p.1 p.2| * |Y p.2 t ωw.1 - Y p.2 s ωw.1|) ^ 2 ≤
        (N * d : ℝ) * ∑ i : Fin N, ∑ j : Fin d,
          (|ωw.2.1 i| * |ωw.2.2 i j| * |Y j t ωw.1 - Y j s ωw.1|) ^ 2 := by
      refine hcs.trans_eq ?_
      rw [Fintype.sum_prod_type]
    have hterm : ∑ i : Fin N, ∑ j : Fin d,
        (|ωw.2.1 i| * |ωw.2.2 i j| * |Y j t ωw.1 - Y j s ωw.1|) ^ 2 ≤
        (∑ i : Fin N, ∑ j : Fin d, ωw.2.1 i ^ 2 * ωw.2.2 i j ^ 2) *
          (∑ j : Fin d, (Y j t ωw.1 - Y j s ωw.1) ^ 2) := by
      have h1 : ∀ i : Fin N, ∀ j : Fin d,
          (|ωw.2.1 i| * |ωw.2.2 i j| * |Y j t ωw.1 - Y j s ωw.1|) ^ 2 ≤
            (ωw.2.1 i ^ 2 * ωw.2.2 i j ^ 2) * (∑ j' : Fin d, (Y j' t ωw.1 - Y j' s ωw.1) ^ 2) :=
        fun i j ↦ by
          have heq : (|ωw.2.1 i| * |ωw.2.2 i j| * |Y j t ωw.1 - Y j s ωw.1|) ^ 2 =
              (ωw.2.1 i ^ 2 * ωw.2.2 i j ^ 2) * (Y j t ωw.1 - Y j s ωw.1) ^ 2 := by
            rw [mul_pow, mul_pow, sq_abs, sq_abs, sq_abs]
          rw [heq]
          exact mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (f := fun j' : Fin d ↦ (Y j' t ωw.1 - Y j' s ωw.1) ^ 2)
              (fun j' _ ↦ sq_nonneg _) (Finset.mem_univ j))
            (by positivity)
      calc ∑ i : Fin N, ∑ j : Fin d,
            (|ωw.2.1 i| * |ωw.2.2 i j| * |Y j t ωw.1 - Y j s ωw.1|) ^ 2
          ≤ ∑ i : Fin N, ∑ j : Fin d,
              (ωw.2.1 i ^ 2 * ωw.2.2 i j ^ 2) * (∑ j' : Fin d, (Y j' t ωw.1 - Y j' s ωw.1) ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ h1 i j
        _ = (∑ i : Fin N, ∑ j : Fin d, ωw.2.1 i ^ 2 * ωw.2.2 i j ^ 2) *
              (∑ j' : Fin d, (Y j' t ωw.1 - Y j' s ωw.1) ^ 2) := by
            simp_rw [← Finset.sum_mul]
    calc (ouTanhNNProcess d N Y t ωw - ouTanhNNProcess d N Y s ωw) ^ 2
        ≤ (1 / Real.sqrt N) ^ 2 * ((N * d : ℝ) * ∑ i : Fin N, ∑ j : Fin d,
            (|ωw.2.1 i| * |ωw.2.2 i j| * |Y j t ωw.1 - Y j s ωw.1|) ^ 2) := by
          rw [mul_pow] at hsq1
          exact hsq1.trans (mul_le_mul_of_nonneg_left hcs' (sq_nonneg _))
      _ ≤ (1 / Real.sqrt N) ^ 2 * ((N * d : ℝ) *
            ((∑ i : Fin N, ∑ j : Fin d, ωw.2.1 i ^ 2 * ωw.2.2 i j ^ 2) *
              (∑ j' : Fin d, (Y j' t ωw.1 - Y j' s ωw.1) ^ 2))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hterm (by positivity)) (sq_nonneg _)
      _ = cw ωw.2 * ∑ j : Fin d, (Y j t ωw.1 - Y j s ωw.1) ^ 2 := by dsimp [cw]; ring
  let Cw : ℝ := ∫ w, cw w ∂Pθ
  have hbound (t : ℝ) :
      ∫ ωw, (ouTanhNNProcess d N Y t ωw - ouTanhNNProcess d N Y s ωw) ^ 2 ∂(P.prod Pθ) ≤
        Cw * ∑ j : Fin d, ∫ ω, (Y j t ω - Y j s ω) ^ 2 ∂P := by
    let G : Ω → ℝ := fun ω ↦ ∑ j : Fin d, (Y j t ω - Y j s ω) ^ 2
    have hG_nn : ∀ ω, 0 ≤ G ω := fun ω ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hint_j (j : Fin d) : Integrable (fun ω ↦ (Y j t ω - Y j s ω) ^ 2) P :=
      (((hY j).memLp t).sub ((hY j).memLp s)).integrable_sq
    have hG_int : Integrable G P := integrable_finsetSum Finset.univ fun j _ ↦ hint_j j
    have h1 : Integrable (fun ωw : Ω × TanhNNParam d N ↦ G ωw.1) (P.prod Pθ) :=
      ((memLp_one_iff_integrable.mpr hG_int).comp_measurePreserving
        measurePreserving_fst).integrable le_rfl
    have h2 : Integrable (fun ωw : Ω × TanhNNParam d N ↦ cw ωw.2) (P.prod Pθ) :=
      ((memLp_one_iff_integrable.mpr hcw_int).comp_measurePreserving
        measurePreserving_snd).integrable le_rfl
    have hrhs_int : Integrable (fun ωw : Ω × TanhNNParam d N ↦ cw ωw.2 * G ωw.1) (P.prod Pθ) := by
      refine (integrable_prod_iff
        (by exact h2.aestronglyMeasurable.mul h1.aestronglyMeasurable)).mpr ?_
      refine ⟨Filter.Eventually.of_forall fun ω ↦ hcw_int.mul_const (G ω), ?_⟩
      have heq_norm : (fun ω ↦ ∫ w, ‖cw w * G ω‖ ∂Pθ) = fun ω ↦ Cw * G ω := by
        ext ω
        simp_rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hcw_nn _), abs_of_nonneg (hG_nn ω),
          integral_mul_const]
        rfl
      rw [heq_norm]
      exact hG_int.const_mul Cw
    have hrhs_eq : ∫ ωw, cw ωw.2 * G ωw.1 ∂(P.prod Pθ) = Cw * ∫ ω, G ω ∂P := by
      rw [integral_prod _ hrhs_int]
      simp_rw [integral_mul_const]
      rw [integral_const_mul]
    have hlhs_int : Integrable (fun ωw : Ω × TanhNNParam d N ↦
        (ouTanhNNProcess d N Y t ωw - ouTanhNNProcess d N Y s ωw) ^ 2) (P.prod Pθ) :=
      ((hmemLp t).sub (hmemLp s)).integrable_sq
    calc ∫ ωw, (ouTanhNNProcess d N Y t ωw - ouTanhNNProcess d N Y s ωw) ^ 2 ∂(P.prod Pθ)
        ≤ ∫ ωw, cw ωw.2 * G ωw.1 ∂(P.prod Pθ) :=
          integral_mono hlhs_int hrhs_int (hpt_sq t)
      _ = Cw * ∫ ω, G ω ∂P := hrhs_eq
      _ = Cw * ∑ j : Fin d, ∫ ω, (Y j t ω - Y j s ω) ^ 2 ∂P := by
          dsimp [G]
          rw [integral_finsetSum Finset.univ fun j _ ↦ hint_j j]
  have htend : Tendsto (fun t ↦ Cw * ∑ j : Fin d, ∫ ω, (Y j t ω - Y j s ω) ^ 2 ∂P)
      (𝓝 s) (𝓝 0) := by
    rw [show (0 : ℝ) = Cw * ∑ _j : Fin d, (0 : ℝ) by simp]
    exact tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun j _ ↦ (hY j).2.2.2 s)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend
    (fun t ↦ integral_nonneg fun _ ↦ sq_nonneg _) hbound

private lemma gaussianReal_zero_one_map_neg :
    (gaussianReal 0 1).map Neg.neg = gaussianReal 0 1 := by
  change (gaussianReal 0 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1
  rw [gaussianReal_map_neg, neg_zero]

private lemma tanhNNWeightLaw_map_neg_fst (d N : ℕ) :
    (tanhNNWeightLaw d N).map (fun w : TanhNNParam d N ↦ (-w.1, w.2)) = tanhNNWeightLaw d N := by
  let μ₁ : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ gaussianReal 0 1
  let μ₀ : Measure (Fin N → Fin d → ℝ) :=
    Measure.pi fun _ : Fin N ↦ Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  have hneg1 : μ₁.map (fun u : Fin N → ℝ ↦ -u) = μ₁ := by
    dsimp [μ₁]
    change (Measure.pi fun _ : Fin N ↦ gaussianReal 0 1).map (fun u i ↦ -u i) = _
    rw [Measure.pi_map_pi (fun _ ↦ measurable_neg.aemeasurable)]
    congr 1; exact funext fun _ ↦ gaussianReal_zero_one_map_neg
  change (μ₁.prod μ₀).map (Prod.map Neg.neg id) = μ₁.prod μ₀
  rw [← Measure.map_prod_map μ₁ μ₀ measurable_neg measurable_id, hneg1, Measure.map_id]

/-- **Vanishing one-point function** for `ouTanhNNProcess`: by oddness under readout sign
reversal $w^{(1)} \mapsto -w^{(1)}$, $\langle x_t \rangle = 0$ for all $t \in \mathbb{R}$. -/
theorem integral_ouTanhNNProcess_eq_zero {Ω : Type*} [MeasurableSpace Ω] {d N : ℕ}
    (Y : Fin d → ℝ → Ω → ℝ) (P : Measure Ω) (t : ℝ) :
    ∫ ωw, ouTanhNNProcess d N Y t ωw ∂(P.prod (tanhNNWeightLaw d N)) = 0 := by
  let Pθ := tanhNNWeightLaw d N
  have : IsProbabilityMeasure Pθ := instIsProbabilityMeasure_tanhNNWeightLaw d N
  let flip : (Ω × TanhNNParam d N) ≃ᵐ (Ω × TanhNNParam d N) :=
    { toFun := fun ωw ↦ (ωw.1, (-ωw.2.1, ωw.2.2))
      invFun := fun ωw ↦ (ωw.1, (-ωw.2.1, ωw.2.2))
      left_inv := fun ⟨ω, w1, w0⟩ ↦ by simp
      right_inv := fun ⟨ω, w1, w0⟩ ↦ by simp
      measurable_toFun := measurable_fst.prodMk
        ((measurable_neg.comp (measurable_fst.comp measurable_snd)).prodMk
          (measurable_snd.comp measurable_snd))
      measurable_invFun := measurable_fst.prodMk
        ((measurable_neg.comp (measurable_fst.comp measurable_snd)).prodMk
          (measurable_snd.comp measurable_snd)) }
  have hmp : MeasurePreserving flip (P.prod Pθ) (P.prod Pθ) := by
    refine ⟨flip.measurable, ?_⟩
    have hmap : (P.prod Pθ).map flip =
        (P.map id).prod (Pθ.map fun w : TanhNNParam d N ↦ (-w.1, w.2)) :=
      (Measure.map_prod_map P Pθ measurable_id
        ((measurable_neg.comp measurable_fst).prodMk measurable_snd)).symm
    rw [hmap, Measure.map_id, tanhNNWeightLaw_map_neg_fst]
  have hodd : ∀ ωw : Ω × TanhNNParam d N,
      ouTanhNNProcess d N Y t (flip ωw) = -ouTanhNNProcess d N Y t ωw := fun ωw ↦
    tanhNNArch_neg_fst d N ωw.2 _
  have heq : ∫ ωw, ouTanhNNProcess d N Y t ωw ∂(P.prod Pθ) =
      -∫ ωw, ouTanhNNProcess d N Y t ωw ∂(P.prod Pθ) := by
    calc ∫ ωw, ouTanhNNProcess d N Y t ωw ∂(P.prod Pθ)
        = ∫ ωw, ouTanhNNProcess d N Y t (flip ωw) ∂(P.prod Pθ) :=
          (hmp.integral_comp' (ouTanhNNProcess d N Y t)).symm
      _ = ∫ ωw, -ouTanhNNProcess d N Y t ωw ∂(P.prod Pθ) := funext hodd ▸ rfl
      _ = -∫ ωw, ouTanhNNProcess d N Y t ωw ∂(P.prod Pθ) := integral_neg _
  linarith

/-- **Uniform second-moment bound** for `ouTanhNNProcess` when $N \ge 1$:
$\langle x_t^2 \rangle \le d^2$ for all $t \in \mathbb{R}$, uniformly in the input processes `Y` and
width $N \ge 1$. -/
theorem integral_ouTanhNNProcess_sq_le {Ω : Type*} [MeasurableSpace Ω] {d N : ℕ} (hN : 1 ≤ N)
    {Y : Fin d → ℝ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : ∀ j t, Measurable (Y j t)) (t : ℝ) :
    ∫ ωw, ouTanhNNProcess d N Y t ωw ^ 2 ∂(P.prod (tanhNNWeightLaw d N)) ≤ (d : ℝ) ^ 2 := by
  let Pθ := tanhNNWeightLaw d N
  let μ₁ : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ gaussianReal 0 1
  let μ₀ : Measure (Fin N → Fin d → ℝ) :=
    Measure.pi fun _ : Fin N ↦ Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  have h_w1_law (i : Fin N) : HasLaw (fun u : Fin N → ℝ ↦ u i) (gaussianReal 0 1) μ₁ :=
    ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
  have h_w1_memLp (i : Fin N) : MemLp (fun u : Fin N → ℝ ↦ u i) 2 μ₁ :=
    (h_w1_law i).memLp (memLp_id_gaussianReal 2)
  have h_w1_mean (i : Fin N) : ∫ u, u i ∂μ₁ = 0 := by
    simpa [integral_id_gaussianReal] using (h_w1_law i).integral_eq
  have h_w1_sq (i : Fin N) : ∫ u, u i ^ 2 ∂μ₁ = 1 := by
    have hvar : Var[fun u : Fin N → ℝ ↦ u i; μ₁] = 1 := by
      simpa [variance_id_gaussianReal] using (h_w1_law i).variance_eq
    rw [variance_eq_sub (h_w1_memLp i), h_w1_mean i] at hvar
    simpa [Pi.pow_apply] using hvar
  have h_w1_indep : iIndepFun (fun i (u : Fin N → ℝ) ↦ u i) μ₁ :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have h_w1_cross {i i' : Fin N} (hne : i ≠ i') : ∫ u, u i * u i' ∂μ₁ = 0 := by
    have hfin := h_w1_indep.indepFun_finset {i} {i'} (Finset.disjoint_singleton.mpr hne)
      (fun _ ↦ measurable_pi_apply _)
    set hind := hfin.comp (measurable_pi_apply ⟨i, by simp⟩) (measurable_pi_apply ⟨i', by simp⟩)
    have hmul := hind.integral_fun_mul_eq_mul_integral
      ((h_w1_memLp i).integrable one_le_two).aestronglyMeasurable
      ((h_w1_memLp i').integrable one_le_two).aestronglyMeasurable
    simp only [Function.comp_def, h_w1_mean i] at hmul
    rwa [zero_mul] at hmul
  have h_slice (ω : Ω) (w0 : Fin N → Fin d → ℝ) :
      ∫ u : Fin N → ℝ, tanhNNArch d N (u, w0) (fun j ↦ Y j t ω) ^ 2 ∂μ₁ ≤ (d : ℝ) ^ 2 := by
    let a : Fin N → ℝ := fun i ↦ ∑ j : Fin d, Real.tanh (w0 i j * Y j t ω)
    have ha_le (i : Fin N) : |a i| ≤ (d : ℝ) := by
      calc |a i| ≤ ∑ j : Fin d, |Real.tanh (w0 i j * Y j t ω)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin d, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ abs_tanh_le_one _
        _ = (d : ℝ) := by simp
    have h_expand (u : Fin N → ℝ) :
        tanhNNArch d N (u, w0) (fun j ↦ Y j t ω) ^ 2 =
          (1 / Real.sqrt N) ^ 2 *
            ∑ i : Fin N, ∑ i' : Fin N, (a i * a i') * (u i * u i') := by
      have hfactor : tanhNNArch d N (u, w0) (fun j ↦ Y j t ω) =
          (1 / Real.sqrt N) * ∑ i : Fin N, u i * a i := by
        rw [tanhNNArch_apply]; congr 1
        exact Finset.sum_congr rfl fun i _ ↦ by dsimp [a]; rw [Finset.mul_sum]
      rw [hfactor, mul_pow, sq (∑ i : Fin N, u i * a i), Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i' _ ↦ by ring
    have hint_prod (i i' : Fin N) :
        Integrable (fun u : Fin N → ℝ ↦ (a i * a i') * (u i * u i')) μ₁ :=
      ((h_w1_memLp i).integrable_mul (h_w1_memLp i')).const_mul (a i * a i')
    simp_rw [h_expand]
    rw [integral_const_mul,
      integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun i' _ ↦ hint_prod i i']
    have hsum_eq :
        ∑ i : Fin N, ∫ u, (∑ i' : Fin N, (a i * a i') * (u i * u i')) ∂μ₁ =
          ∑ i : Fin N, a i ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun i' _ ↦ hint_prod i i']
      rw [Finset.sum_eq_single i]
      · simp_rw [← sq]
        rw [integral_const_mul, h_w1_sq i, mul_one]
      · intro i' _ hne
        rw [integral_const_mul, h_w1_cross hne.symm, mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ i) hmem
    rw [hsum_eq]
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsqrt_sq : (1 / Real.sqrt N) ^ 2 = 1 / (N : ℝ) := by
      rw [one_div, inv_pow, Real.sq_sqrt hN_pos.le, one_div]
    rw [hsqrt_sq]
    have hsum_le : ∑ i : Fin N, a i ^ 2 ≤ (N : ℝ) * (d : ℝ) ^ 2 := by
      calc ∑ i : Fin N, a i ^ 2 ≤ ∑ _i : Fin N, (d : ℝ) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [← sq_abs (a i)]
            exact pow_le_pow_left₀ (abs_nonneg _) (ha_le i) 2
        _ = (N : ℝ) * (d : ℝ) ^ 2 := by simp
    calc (1 / (N : ℝ)) * ∑ i : Fin N, a i ^ 2
        ≤ (1 / (N : ℝ)) * ((N : ℝ) * (d : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (d : ℝ) ^ 2 := by field_simp [hN_pos.ne']
  have hsq_int : Integrable (fun ωw : Ω × TanhNNParam d N ↦ ouTanhNNProcess d N Y t ωw ^ 2)
      (P.prod Pθ) := by
    have hB2_prod : MemLp (fun ωw : Ω × TanhNNParam d N ↦
        (1 / Real.sqrt N) * (d : ℝ) * ∑ i : Fin N, |ωw.2.1 i|) 2 (P.prod Pθ) :=
      (memLp_tanhNNWeightLaw_envelope d N 2).comp_measurePreserving measurePreserving_snd
    exact (MemLp.mono' hB2_prod (measurable_ouTanhNNProcess hY t).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ωw ↦ by
        rw [Real.norm_eq_abs]; exact abs_tanhNNArch_le d N ωw.2 _)).integrable_sq
  rw [integral_prod _ hsq_int]
  have h_outer (ω : Ω) :
      ∫ w : TanhNNParam d N, ouTanhNNProcess d N Y t (ω, w) ^ 2 ∂Pθ ≤ (d : ℝ) ^ 2 := by
    have hslice_int : Integrable (fun w : TanhNNParam d N ↦
        ouTanhNNProcess d N Y t (ω, w) ^ 2) Pθ := by
      have hB2 : MemLp (fun w : TanhNNParam d N ↦
          (1 / Real.sqrt N) * (d : ℝ) * ∑ i : Fin N, |w.1 i|) 2 Pθ :=
        memLp_tanhNNWeightLaw_envelope d N 2
      have hm : Measurable (fun w : TanhNNParam d N ↦ ouTanhNNProcess d N Y t (ω, w)) :=
        (measurable_ouTanhNNProcess hY t).comp (measurable_const.prodMk measurable_id)
      exact (MemLp.mono' hB2 hm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun w ↦ by
          rw [Real.norm_eq_abs]; exact abs_tanhNNArch_le d N w _)).integrable_sq
    change ∫ w : (Fin N → ℝ) × (Fin N → Fin d → ℝ),
      ouTanhNNProcess d N Y t (ω, w) ^ 2 ∂(μ₁.prod μ₀) ≤ (d : ℝ) ^ 2
    rw [integral_prod_symm _ hslice_int]
    calc ∫ w0 : Fin N → Fin d → ℝ,
          ∫ u : Fin N → ℝ, ouTanhNNProcess d N Y t (ω, (u, w0)) ^ 2 ∂μ₁ ∂μ₀
        ≤ ∫ _w0 : Fin N → Fin d → ℝ, (d : ℝ) ^ 2 ∂μ₀ :=
          integral_mono_of_nonneg
            (Filter.Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
            (integrable_const ((d : ℝ) ^ 2))
            (Filter.Eventually.of_forall fun w0 ↦ h_slice ω w0)
      _ = (d : ℝ) ^ 2 := by simp
  calc ∫ ω : Ω, ∫ w : TanhNNParam d N, ouTanhNNProcess d N Y t (ω, w) ^ 2 ∂Pθ ∂P
      ≤ ∫ _ω : Ω, (d : ℝ) ^ 2 ∂P :=
        integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
          (integrable_const ((d : ℝ) ^ 2))
          (Filter.Eventually.of_forall h_outer)
    _ = (d : ℝ) ^ 2 := by simp

end GeneralTanhNNProcess

/-! ### 3. Instantiation on $d$ Independent Ornstein–Uhlenbeck Processes (Section 4.2.2) -/

section OUDeepNNInstantiation

/-- Joint product law of $d$ independent stationary Ornstein–Uhlenbeck processes with drift
parameters $\theta^{(j)} > 0$ and noise amplitudes $\sigma^{(j)}$ (Section 4.2.2, line 1232). -/
noncomputable def ouJointLaw (d : ℕ) (θ σ : Fin d → ℝ) (hθ : ∀ j, 0 < θ j) :
    Measure (Fin d → ℝ → ℝ) :=
  Measure.pi fun j : Fin d ↦ ouLaw (θ j) (σ j) (hθ j)

/-- Definitional unfolding of `ouJointLaw`. -/
theorem ouJointLaw_def (d : ℕ) (θ σ : Fin d → ℝ) (hθ : ∀ j, 0 < θ j) :
    ouJointLaw d θ σ hθ = Measure.pi fun j : Fin d ↦ ouLaw (θ j) (σ j) (hθ j) := rfl

instance instIsProbabilityMeasure_ouJointLaw (d : ℕ) (θ σ : Fin d → ℝ) (hθ : ∀ j, 0 < θ j) :
    IsProbabilityMeasure (ouJointLaw d θ σ hθ) := by
  rw [ouJointLaw_def]; infer_instance

/-- The $j$-th input Ornstein–Uhlenbeck coordinate process $y_t^{(j)}(\omega) = \omega_j(t)$. -/
def ouCoordProcess (d : ℕ) (j : Fin d) (t : ℝ) (ω : Fin d → ℝ → ℝ) : ℝ :=
  ouProcess t (ω j)

/-- Definitional unfolding of `ouCoordProcess`. -/
theorem ouCoordProcess_def (d : ℕ) (j : Fin d) :
    ouCoordProcess d j = fun (t : ℝ) (ω : Fin d → ℝ → ℝ) ↦ ouProcess t (ω j) := rfl

/-- Pointwise evaluation of `ouCoordProcess`. -/
@[simp, grind =] theorem ouCoordProcess_apply (d : ℕ) (j : Fin d) (t : ℝ) (ω : Fin d → ℝ → ℝ) :
    ouCoordProcess d j t ω = ω j t := rfl

/-- Measurability of `ouCoordProcess d j t`. -/
theorem measurable_ouCoordProcess (d : ℕ) (j : Fin d) (t : ℝ) :
    Measurable (ouCoordProcess d j t) :=
  (measurable_ouProcess t).comp (measurable_pi_apply j)

/-- Mutual independence of the $d$ input Ornstein–Uhlenbeck processes under `ouJointLaw`. -/
theorem iIndepFun_ouCoordProcess (d : ℕ) (θ σ : Fin d → ℝ) (hθ : ∀ j, 0 < θ j) :
    iIndepFun (fun j ω t ↦ ouCoordProcess d j t ω) (ouJointLaw d θ σ hθ) := by
  rw [ouJointLaw_def]
  exact iIndepFun_pi fun _ ↦ measurable_id.aemeasurable

/-- Marginal law of each coordinate `ouCoordProcess d j` under `ouJointLaw` equals
`ouLaw (θ j) (σ j) (hθ j)`. -/
theorem hasSameFiniteDimLaws_ouCoordProcess (d : ℕ) (θ σ : Fin d → ℝ) (hθ : ∀ j, 0 < θ j)
    (j : Fin d) :
    HasSameFiniteDimLaws (ouCoordProcess d j) (ouJointLaw d θ σ hθ)
      ouProcess (ouLaw (θ j) (σ j) (hθ j)) := by
  intro n t
  have hmp : MeasurePreserving (fun ω : Fin d → ℝ → ℝ ↦ ω j)
      (ouJointLaw d θ σ hθ) (ouLaw (θ j) (σ j) (hθ j)) := measurePreserving_eval _ j
  have hm : Measurable (fun (η : ℝ → ℝ) (i : Fin n) ↦ ouProcess (t i) η) :=
    Measurable.of_eval fun i ↦ measurable_ouProcess (t i)
  change (ouJointLaw d θ σ hθ).map ((fun η i ↦ ouProcess (t i) η) ∘ fun ω ↦ ω j) = _
  rw [← Measure.map_map hm (measurable_pi_apply j), hmp.map_eq]

/-- Each input coordinate process `ouCoordProcess d j` is reflection positive under `ouJointLaw`. -/
theorem isReflectionPositive_ouCoordProcess (d : ℕ) (θ σ : Fin d → ℝ) (hθ : ∀ j, 0 < θ j)
    (j : Fin d) :
    IsReflectionPositive (ouCoordProcess d j) (ouJointLaw d θ σ hθ) :=
  ((hasSameFiniteDimLaws_ouCoordProcess d θ σ hθ j).isReflectionPositive_congr
    (measurable_ouCoordProcess d j) measurable_ouProcess).mpr
    (isReflectionPositive_ouProcess (θ j) (σ j) (hθ j))

/-- The $d$ input Ornstein–Uhlenbeck processes are jointly reflection positive under
`ouJointLaw`. -/
theorem isJointReflectionPositive_ouCoordProcess (d : ℕ) (θ σ : Fin d → ℝ) (hθ : ∀ j, 0 < θ j) :
    IsJointReflectionPositive (ouCoordProcess d) (ouJointLaw d θ σ hθ) :=
  IsJointReflectionPositive.of_iIndepFun (measurable_ouCoordProcess d)
    (iIndepFun_ouCoordProcess d θ σ hθ) (isReflectionPositive_ouCoordProcess d θ σ hθ)

/-- Each input coordinate process `ouCoordProcess d j` is Euclidean invariant under `ouJointLaw`. -/
theorem isEuclideanInvariant_ouCoordProcess (d : ℕ) (θ σ : Fin d → ℝ) (hθ : ∀ j, 0 < θ j)
    (j : Fin d) :
    IsEuclideanInvariant (ouCoordProcess d j) (ouJointLaw d θ σ hθ) :=
  (hasSameFiniteDimLaws_ouCoordProcess d θ σ hθ j).isEuclideanInvariant_congr.mpr
    (isEuclideanInvariant_ouProcess (θ j) (σ j) (hθ j))

/-- The $d$ input Ornstein–Uhlenbeck processes are jointly Euclidean invariant under
`ouJointLaw`. -/
theorem isJointEuclideanInvariant_ouCoordProcess (d : ℕ) (θ σ : Fin d → ℝ) (hθ : ∀ j, 0 < θ j) :
    IsJointEuclideanInvariant (ouCoordProcess d) (ouJointLaw d θ σ hθ) :=
  isJointEuclideanInvariant_of_iIndepFun (measurable_ouCoordProcess d)
    (iIndepFun_ouCoordProcess d θ σ hθ) (isEuclideanInvariant_ouCoordProcess d θ σ hθ)

/-- Each input coordinate process `ouCoordProcess d j` is a minimal quantum mechanical model
(`IsMQM`) under `ouJointLaw`. -/
theorem isMQM_ouCoordProcess (d : ℕ) (θ σ : Fin d → ℝ) (hθ : ∀ j, 0 < θ j) (j : Fin d) :
    IsMQM (ouCoordProcess d j) (ouJointLaw d θ σ hθ) :=
  (isMQM_ouProcess (θ j) (σ j) (hθ j)).of_hasSameFiniteDimLaws
    (measurable_ouCoordProcess d j) (hasSameFiniteDimLaws_ouCoordProcess d θ σ hθ j).symm

/-- The deep NN-QM process $x_t = \frac{1}{\sqrt{N}} \sum_{i=1}^N \sum_{j=1}^d w_i^{(1)}
\tanh(w_{ij}^{(0)} y_t^{(j)})$ driven by $d$ independent stationary Ornstein–Uhlenbeck processes
(Section 4.2.2, eqs. 4.37–4.39). -/
noncomputable def ouTanhNN (d N : ℕ) :
    ℝ → (Fin d → ℝ → ℝ) × TanhNNParam d N → ℝ :=
  ouTanhNNProcess d N (ouCoordProcess d)

/-- Joint probability measure of $d$ independent stationary Ornstein–Uhlenbeck input paths and
i.i.d. $\mathcal{N}(0, 1)$ network weights (eqs. 4.37, 4.39). -/
noncomputable def ouTanhNNLaw (d N : ℕ) (θ σ : Fin d → ℝ) (hθ : ∀ j, 0 < θ j) :
    Measure ((Fin d → ℝ → ℝ) × TanhNNParam d N) :=
  (ouJointLaw d θ σ hθ).prod (tanhNNWeightLaw d N)

instance instIsProbabilityMeasure_ouTanhNNLaw (d N : ℕ) (θ σ : Fin d → ℝ) (hθ : ∀ j, 0 < θ j) :
    IsProbabilityMeasure (ouTanhNNLaw d N θ σ hθ) := by
  rw [ouTanhNNLaw]; infer_instance

/-- **Reflection positivity `(E4)` for `ouTanhNN`** (Section 4.2.2, line 1238). -/
theorem isReflectionPositive_ouTanhNN (d N : ℕ) (θ σ : Fin d → ℝ) (hθ : ∀ j, 0 < θ j) :
    IsReflectionPositive (ouTanhNN d N) (ouTanhNNLaw d N θ σ hθ) :=
  isReflectionPositive_ouTanhNNProcess (measurable_ouCoordProcess d)
    (isJointReflectionPositive_ouCoordProcess d θ σ hθ)

/-- **Euclidean invariance `(E1)` for `ouTanhNN`** (Section 4.2.2). -/
theorem isEuclideanInvariant_ouTanhNN (d N : ℕ) (θ σ : Fin d → ℝ) (hθ : ∀ j, 0 < θ j) :
    IsEuclideanInvariant (ouTanhNN d N) (ouTanhNNLaw d N θ σ hθ) :=
  isEuclideanInvariant_ouTanhNNProcess (measurable_ouCoordProcess d)
    (isJointEuclideanInvariant_ouCoordProcess d θ σ hθ)

/-- **Tempered Schwinger functions `(E0)` for `ouTanhNN`**. -/
theorem isTemperedSchwinger_ouTanhNN (d N : ℕ) (θ σ : Fin d → ℝ) (hθ : ∀ j, 0 < θ j) :
    IsTemperedSchwinger (ouTanhNN d N) (ouTanhNNLaw d N θ σ hθ) :=
  isTemperedSchwinger_ouTanhNNProcess (measurable_ouCoordProcess d)

/-- **Minimal quantum mechanical model (`IsMQM`) for `ouTanhNN`**. -/
theorem isMQM_ouTanhNN (d N : ℕ) (θ σ : Fin d → ℝ) (hθ : ∀ j, 0 < θ j) :
    IsMQM (ouTanhNN d N) (ouTanhNNLaw d N θ σ hθ) :=
  isMQM_ouTanhNNProcess (isMQM_ouCoordProcess d θ σ hθ)

/-- Exact zero one-point expectation $\langle x_t \rangle = 0$ for `ouTanhNN`. -/
theorem integral_ouTanhNN_eq_zero (d N : ℕ) (θ σ : Fin d → ℝ) (hθ : ∀ j, 0 < θ j) (t : ℝ) :
    ∫ ωw, ouTanhNN d N t ωw ∂(ouTanhNNLaw d N θ σ hθ) = 0 :=
  integral_ouTanhNNProcess_eq_zero (ouCoordProcess d) (ouJointLaw d θ σ hθ) t

/-- Uniform second-moment bound $\langle x_t^2 \rangle \le d^2$ for `ouTanhNN` when $N \ge 1$. -/
theorem integral_ouTanhNN_sq_le {d N : ℕ} (hN : 1 ≤ N) (θ σ : Fin d → ℝ) (hθ : ∀ j, 0 < θ j)
    (t : ℝ) :
    ∫ ωw, ouTanhNN d N t ωw ^ 2 ∂(ouTanhNNLaw d N θ σ hθ) ≤ (d : ℝ) ^ 2 :=
  integral_ouTanhNNProcess_sq_le hN (measurable_ouCoordProcess d) t

/-- **Paper benchmark architecture** (Section 4.2.2, line 1232 & Table 2): $d = 3$ independent
stationary Ornstein–Uhlenbeck inputs fed into a zero-bias `tanh` hidden layer of width $N = 10$.
It satisfies reflection positivity `(E4)`, Euclidean invariance `(E1)`, tempered Schwinger functions
`(E0)`, `IsMQM`, vanishing mean, and $\langle x_t^2 \rangle \le 9$. -/
theorem ouTanhNN_benchmark_three_ten (θ σ : Fin 3 → ℝ) (hθ : ∀ j, 0 < θ j) :
    IsReflectionPositive (ouTanhNN 3 10) (ouTanhNNLaw 3 10 θ σ hθ) ∧
      IsEuclideanInvariant (ouTanhNN 3 10) (ouTanhNNLaw 3 10 θ σ hθ) ∧
      IsTemperedSchwinger (ouTanhNN 3 10) (ouTanhNNLaw 3 10 θ σ hθ) ∧
      IsMQM (ouTanhNN 3 10) (ouTanhNNLaw 3 10 θ σ hθ) ∧
      (∀ t, ∫ ωw, ouTanhNN 3 10 t ωw ∂(ouTanhNNLaw 3 10 θ σ hθ) = 0) ∧
      (∀ t, ∫ ωw, ouTanhNN 3 10 t ωw ^ 2 ∂(ouTanhNNLaw 3 10 θ σ hθ) ≤ 9) := by
  refine ⟨isReflectionPositive_ouTanhNN 3 10 θ σ hθ,
    isEuclideanInvariant_ouTanhNN 3 10 θ σ hθ,
    isTemperedSchwinger_ouTanhNN 3 10 θ σ hθ,
    isMQM_ouTanhNN 3 10 θ σ hθ,
    integral_ouTanhNN_eq_zero 3 10 θ σ hθ, fun t ↦ ?_⟩
  have h9 := integral_ouTanhNN_sq_le (d := 3) (N := 10) (by omega) θ σ hθ t
  norm_num at h9
  exact h9

/-- **Deterministic-weight `tanh` network on $d$ OU inputs** (Section 4.2.2, line 1238 & Section 5,
line 1350): when the weights $w = (w^{(1)}, w^{(0)})$ are fixed across all sample paths,
$x_t(\omega) = \Phi_w(y_t^{(1)}(\omega), \ldots, y_t^{(d)}(\omega))$ preserves reflection
positivity `(E4)`, Euclidean invariance `(E1)`, temperedness `(E0)`, and `IsMQM`. -/
noncomputable def ouTanhNNDeterministic (d N : ℕ) (w : TanhNNParam d N) (t : ℝ)
    (ω : Fin d → ℝ → ℝ) : ℝ :=
  tanhNNArch d N w (fun j ↦ ouCoordProcess d j t ω)

/-- Deterministic-weight `ouTanhNNDeterministic d N w` satisfies `(E4)`, `(E1)`, `(E0)`, and
`IsMQM` under `ouJointLaw d θ σ hθ` (Section 4.2.2, line 1238). -/
theorem ouTanhNNDeterministic_properties (d N : ℕ) (w : TanhNNParam d N)
    (θ σ : Fin d → ℝ) (hθ : ∀ j, 0 < θ j) :
    IsReflectionPositive (ouTanhNNDeterministic d N w) (ouJointLaw d θ σ hθ) ∧
      IsEuclideanInvariant (ouTanhNNDeterministic d N w) (ouJointLaw d θ σ hθ) ∧
      IsTemperedSchwinger (ouTanhNNDeterministic d N w) (ouJointLaw d θ σ hθ) ∧
      IsMQM (ouTanhNNDeterministic d N w) (ouJointLaw d θ σ hθ) := by
  let P := ouJointLaw d θ σ hθ
  let Φ : (Fin d → ℝ) → ℝ := tanhNNArch d N w
  have hΦ_meas : Measurable Φ :=
    (measurable_tanhNNArch d N).comp (measurable_const.prodMk measurable_id)
  have hdet_meas : ∀ t, Measurable (ouTanhNNDeterministic d N w t) := fun t ↦
    hΦ_meas.comp (Measurable.of_eval fun j ↦ measurable_ouCoordProcess d j t)
  have hB : ∀ t ω, |ouTanhNNDeterministic d N w t ω| ≤
      (1 / Real.sqrt N) * (d : ℝ) * ∑ i : Fin N, |w.1 i| := fun t ω ↦
    abs_tanhNNArch_le d N w _
  have hRP : IsReflectionPositive (ouTanhNNDeterministic d N w) P := by
    intro n t ht F hF ⟨C, hC⟩
    exact isJointReflectionPositive_ouCoordProcess d θ σ hθ n t ht
      (fun x ↦ F (fun i ↦ Φ (x i)))
      (hF.comp (Measurable.of_eval fun i ↦ hΦ_meas.comp (measurable_pi_apply i)))
      ⟨C, fun x ↦ hC _⟩
  have hEuc : IsEuclideanInvariant (ouTanhNNDeterministic d N w) P := by
    refine isEuclideanInvariant_iff_stationary_and_timeSymmetric.mpr ⟨fun τ n t ↦ ?_, fun n t ↦ ?_⟩
    · let Ψ : (Fin n → Fin d → ℝ) → Fin n → ℝ := fun x i ↦ Φ (x i)
      have hΨ : Measurable Ψ := Measurable.of_eval fun i ↦ hΦ_meas.comp (measurable_pi_apply i)
      have hm1 : Measurable (fun ω (i : Fin n) (j : Fin d) ↦ ouCoordProcess d j (t i) ω) :=
        Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ measurable_ouCoordProcess d j (t i)
      have hm2 : Measurable (fun ω (i : Fin n) (j : Fin d) ↦ ouCoordProcess d j (t i + τ) ω) :=
        Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
          measurable_ouCoordProcess d j (t i + τ)
      change P.map (Ψ ∘ fun ω i j ↦ ouCoordProcess d j (t i) ω) =
        P.map (Ψ ∘ fun ω i j ↦ ouCoordProcess d j (t i + τ) ω)
      rw [← Measure.map_map hΨ hm1, ← Measure.map_map hΨ hm2]
      exact congrArg (Measure.map Ψ)
        ((isJointEuclideanInvariant_ouCoordProcess d θ σ hθ).1 τ n t)
    · let Ψ : (Fin n → Fin d → ℝ) → Fin n → ℝ := fun x i ↦ Φ (x i)
      have hΨ : Measurable Ψ := Measurable.of_eval fun i ↦ hΦ_meas.comp (measurable_pi_apply i)
      have hm1 : Measurable (fun ω (i : Fin n) (j : Fin d) ↦ ouCoordProcess d j (t i) ω) :=
        Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ measurable_ouCoordProcess d j (t i)
      have hm2 : Measurable (fun ω (i : Fin n) (j : Fin d) ↦ ouCoordProcess d j (-t i) ω) :=
        Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
          measurable_ouCoordProcess d j (-t i)
      change P.map (Ψ ∘ fun ω i j ↦ ouCoordProcess d j (t i) ω) =
        P.map (Ψ ∘ fun ω i j ↦ ouCoordProcess d j (-t i) ω)
      rw [← Measure.map_map hΨ hm1, ← Measure.map_map hΨ hm2]
      exact congrArg (Measure.map Ψ)
        ((isJointEuclideanInvariant_ouCoordProcess d θ σ hθ).2 n t)
  let M : ℝ := (1 / Real.sqrt N) * (d : ℝ) * ∑ i : Fin N, |w.1 i|
  have hM_nn : 0 ≤ M := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hTemp : IsTemperedSchwinger (ouTanhNNDeterministic d N w) P := by
    intro n
    refine ⟨M ^ n, 0, pow_nonneg hM_nn n, fun t ↦ ?_⟩
    rw [pow_zero, mul_one, schwinger_def]
    have hint : Integrable (fun ω ↦ ∏ i : Fin n, ouTanhNNDeterministic d N w (t i) ω) P :=
      integrable_of_bdd_ou
        (Finset.measurable_prod Finset.univ fun i _ ↦ hdet_meas (t i)) (C := M ^ n) fun ω ↦ by
          rw [Real.norm_eq_abs, Finset.abs_prod]
          exact prod_abs_le_pow fun i ↦ hB (t i) ω
    calc |∫ ω, ∏ i : Fin n, ouTanhNNDeterministic d N w (t i) ω ∂P|
        ≤ ∫ ω, |∏ i : Fin n, ouTanhNNDeterministic d N w (t i) ω| ∂P :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _ω, M ^ n ∂P :=
          integral_mono hint.abs (integrable_const (M ^ n)) fun ω ↦ by
            rw [Finset.abs_prod]
            exact prod_abs_le_pow fun i ↦ hB (t i) ω
      _ = M ^ n := by simp
  have hMQM : IsMQM (ouTanhNNDeterministic d N w) P := by
    refine ⟨inferInstance, hdet_meas,
      fun t ↦ MemLp.of_bound (hdet_meas t).aestronglyMeasurable M
        (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hB t ω),
      fun s ↦ ?_⟩
    let cw : ℝ := (1 / Real.sqrt N) ^ 2 *
      ((N * d : ℝ) * ∑ i : Fin N, ∑ j : Fin d, w.1 i ^ 2 * w.2 i j ^ 2)
    have hcw_nn : 0 ≤ cw := by dsimp [cw]; positivity
    have hpt (t : ℝ) (ω : Fin d → ℝ → ℝ) :
        (ouTanhNNDeterministic d N w t ω - ouTanhNNDeterministic d N w s ω) ^ 2 ≤
          cw * ∑ j : Fin d, (ouCoordProcess d j t ω - ouCoordProcess d j s ω) ^ 2 := by
      have hdiff : |ouTanhNNDeterministic d N w t ω - ouTanhNNDeterministic d N w s ω| ≤
          (1 / Real.sqrt N) * ∑ i : Fin N, ∑ j : Fin d,
            |w.1 i| * |w.2 i j| * |ouCoordProcess d j t ω - ouCoordProcess d j s ω| := by
        dsimp [ouTanhNNDeterministic]
        rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← Finset.sum_sub_distrib]
        calc |∑ i : Fin N, (∑ j : Fin d, w.1 i * Real.tanh (w.2 i j * ouCoordProcess d j t ω) -
              ∑ j : Fin d, w.1 i * Real.tanh (w.2 i j * ouCoordProcess d j s ω))|
            ≤ ∑ i : Fin N, |∑ j : Fin d, w.1 i * Real.tanh (w.2 i j * ouCoordProcess d j t ω) -
              ∑ j : Fin d, w.1 i * Real.tanh (w.2 i j * ouCoordProcess d j s ω)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin N, ∑ j : Fin d,
              |w.1 i * Real.tanh (w.2 i j * ouCoordProcess d j t ω) -
                w.1 i * Real.tanh (w.2 i j * ouCoordProcess d j s ω)| := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [← Finset.sum_sub_distrib]; exact Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin N, ∑ j : Fin d,
              |w.1 i| * |w.2 i j| * |ouCoordProcess d j t ω - ouCoordProcess d j s ω| := by
              refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
              rw [← mul_sub, abs_mul, mul_assoc]
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              calc |Real.tanh (w.2 i j * ouCoordProcess d j t ω) -
                      Real.tanh (w.2 i j * ouCoordProcess d j s ω)|
                  ≤ |w.2 i j * ouCoordProcess d j t ω - w.2 i j * ouCoordProcess d j s ω| :=
                    abs_tanh_sub_tanh_le _ _
                _ = |w.2 i j| * |ouCoordProcess d j t ω - ouCoordProcess d j s ω| := by
                    rw [← mul_sub, abs_mul]
      have hsq1 : (ouTanhNNDeterministic d N w t ω - ouTanhNNDeterministic d N w s ω) ^ 2 ≤
          ((1 / Real.sqrt N) * ∑ p ∈ (Finset.univ : Finset (Fin N × Fin d)),
            |w.1 p.1| * |w.2 p.1 p.2| *
              |ouCoordProcess d p.2 t ω - ouCoordProcess d p.2 s ω|) ^ 2 := by
        rw [← sq_abs (ouTanhNNDeterministic d N w t ω - ouTanhNNDeterministic d N w s ω),
          Fintype.sum_prod_type]
        exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N × Fin d))
        (fun _ : Fin N × Fin d ↦ (1 : ℝ))
        (fun p ↦ |w.1 p.1| * |w.2 p.1 p.2| *
          |ouCoordProcess d p.2 t ω - ouCoordProcess d p.2 s ω|)
      simp only [one_pow, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_mul] at hcs
      have hcs' : (∑ p ∈ (Finset.univ : Finset (Fin N × Fin d)),
          |w.1 p.1| * |w.2 p.1 p.2| *
            |ouCoordProcess d p.2 t ω - ouCoordProcess d p.2 s ω|) ^ 2 ≤
          (N * d : ℝ) * ∑ i : Fin N, ∑ j : Fin d,
            (|w.1 i| * |w.2 i j| * |ouCoordProcess d j t ω - ouCoordProcess d j s ω|) ^ 2 := by
        refine hcs.trans_eq ?_
        rw [Fintype.sum_prod_type]
      have hterm : ∑ i : Fin N, ∑ j : Fin d,
          (|w.1 i| * |w.2 i j| * |ouCoordProcess d j t ω - ouCoordProcess d j s ω|) ^ 2 ≤
          (∑ i : Fin N, ∑ j : Fin d, w.1 i ^ 2 * w.2 i j ^ 2) *
            (∑ j : Fin d, (ouCoordProcess d j t ω - ouCoordProcess d j s ω) ^ 2) := by
        have h1 : ∀ i : Fin N, ∀ j : Fin d,
            (|w.1 i| * |w.2 i j| * |ouCoordProcess d j t ω - ouCoordProcess d j s ω|) ^ 2 ≤
              (w.1 i ^ 2 * w.2 i j ^ 2) *
                (∑ j' : Fin d, (ouCoordProcess d j' t ω - ouCoordProcess d j' s ω) ^ 2) :=
          fun i j ↦ by
            have heq :
                (|w.1 i| * |w.2 i j| * |ouCoordProcess d j t ω - ouCoordProcess d j s ω|) ^ 2 =
                  (w.1 i ^ 2 * w.2 i j ^ 2) *
                    (ouCoordProcess d j t ω - ouCoordProcess d j s ω) ^ 2 := by
              rw [mul_pow, mul_pow, sq_abs, sq_abs, sq_abs]
            rw [heq]
            exact mul_le_mul_of_nonneg_left
              (Finset.single_le_sum
                (f := fun j' : Fin d ↦ (ouCoordProcess d j' t ω - ouCoordProcess d j' s ω) ^ 2)
                (fun j' _ ↦ sq_nonneg _) (Finset.mem_univ j))
              (by positivity)
        calc ∑ i : Fin N, ∑ j : Fin d,
              (|w.1 i| * |w.2 i j| * |ouCoordProcess d j t ω - ouCoordProcess d j s ω|) ^ 2
            ≤ ∑ i : Fin N, ∑ j : Fin d,
                (w.1 i ^ 2 * w.2 i j ^ 2) *
                  (∑ j' : Fin d, (ouCoordProcess d j' t ω - ouCoordProcess d j' s ω) ^ 2) :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ h1 i j
          _ = (∑ i : Fin N, ∑ j : Fin d, w.1 i ^ 2 * w.2 i j ^ 2) *
                (∑ j' : Fin d, (ouCoordProcess d j' t ω - ouCoordProcess d j' s ω) ^ 2) := by
              simp_rw [← Finset.sum_mul]
      calc (ouTanhNNDeterministic d N w t ω - ouTanhNNDeterministic d N w s ω) ^ 2
          ≤ (1 / Real.sqrt N) ^ 2 * ((N * d : ℝ) * ∑ i : Fin N, ∑ j : Fin d,
              (|w.1 i| * |w.2 i j| * |ouCoordProcess d j t ω - ouCoordProcess d j s ω|) ^ 2) := by
            rw [mul_pow] at hsq1
            exact hsq1.trans (mul_le_mul_of_nonneg_left hcs' (sq_nonneg _))
        _ ≤ (1 / Real.sqrt N) ^ 2 * ((N * d : ℝ) *
              ((∑ i : Fin N, ∑ j : Fin d, w.1 i ^ 2 * w.2 i j ^ 2) *
                (∑ j' : Fin d, (ouCoordProcess d j' t ω - ouCoordProcess d j' s ω) ^ 2))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hterm (by positivity)) (sq_nonneg _)
        _ = cw * ∑ j : Fin d, (ouCoordProcess d j t ω - ouCoordProcess d j s ω) ^ 2 := by
            dsimp [cw]; ring
    have hbound (t : ℝ) :
        ∫ ω, (ouTanhNNDeterministic d N w t ω - ouTanhNNDeterministic d N w s ω) ^ 2 ∂P ≤
          cw * ∑ j : Fin d, ∫ ω, (ouCoordProcess d j t ω - ouCoordProcess d j s ω) ^ 2 ∂P := by
      have hint_j (j : Fin d) : Integrable
          (fun ω ↦ (ouCoordProcess d j t ω - ouCoordProcess d j s ω) ^ 2) P :=
        (((isMQM_ouCoordProcess d θ σ hθ j).memLp t).sub
          ((isMQM_ouCoordProcess d θ σ hθ j).memLp s)).integrable_sq
      have hint_lhs : Integrable
          (fun ω ↦ (ouTanhNNDeterministic d N w t ω - ouTanhNNDeterministic d N w s ω) ^ 2) P :=
        ((MemLp.of_bound (hdet_meas t).aestronglyMeasurable M
          (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hB t ω)).sub
          (MemLp.of_bound (hdet_meas s).aestronglyMeasurable M
            (Filter.Eventually.of_forall fun ω ↦ by
              rw [Real.norm_eq_abs]; exact hB s ω))).integrable_sq
      calc ∫ ω, (ouTanhNNDeterministic d N w t ω - ouTanhNNDeterministic d N w s ω) ^ 2 ∂P
          ≤ ∫ ω, cw * ∑ j : Fin d, (ouCoordProcess d j t ω - ouCoordProcess d j s ω) ^ 2 ∂P :=
            integral_mono hint_lhs
              ((integrable_finsetSum Finset.univ fun j _ ↦ hint_j j).const_mul cw) (hpt t)
        _ = cw * ∑ j : Fin d, ∫ ω, (ouCoordProcess d j t ω - ouCoordProcess d j s ω) ^ 2 ∂P := by
            rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ hint_j j]
    have htend : Tendsto
        (fun t ↦ cw * ∑ j : Fin d, ∫ ω, (ouCoordProcess d j t ω - ouCoordProcess d j s ω) ^ 2 ∂P)
        (𝓝 s) (𝓝 0) := by
      rw [show (0 : ℝ) = cw * ∑ _j : Fin d, (0 : ℝ) by simp]
      exact tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun j _ ↦
        (isMQM_ouCoordProcess d θ σ hθ j).2.2.2 s)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend
      (fun t ↦ integral_nonneg fun _ ↦ sq_nonneg _) hbound
  exact ⟨hRP, hEuc, hTemp, hMQM⟩

end OUDeepNNInstantiation

end Papers.arxiv_2504_05462
