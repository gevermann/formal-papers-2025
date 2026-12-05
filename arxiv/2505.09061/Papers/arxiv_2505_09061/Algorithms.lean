module
/- Source paper attribution (adapted work):
   Adapted from Halyun Jeong, Deanna Needell, Chi-Hao Wu (https://arxiv.org/abs/2505.09061v1);
   copyright (c) 2025 the author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   Papers/arxiv-2505.09061/README.md. -/
public import Papers.arxiv_2505_09061.Defs
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.CompMap
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.Prod
/-!
# Federated Kaczmarz Algorithm and Multi-Step Local RK Monotonicity

This module formalizes Algorithm 1 (`\label{algorithm1}`) of *A federated Kaczmarz algorithm*
(`arXiv:2505.09061`) as a Markov transition kernel and path law on Euclidean space, proves the
multi-step local randomized Kaczmarz monotonicity estimates (`\label{maineq9}`), and establishes the
server active-row convex-averaging property, exact subspace-projection correspondence at
$\tau = \infty$, and translation equivariance under the global solution subspace.

## Main declarations

* `FedKaczmarz.piKernel`, `FedKaczmarz.map_eval_piKernel`, `FedKaczmarz.piKernel_deterministic`:
  finite product Markov kernels for independent local client updates.
* `FedKaczmarz.rkMarkovKernel_pow_ae_norm_sub_le`,
  `FedKaczmarz.integral_rkMarkovKernel_pow_norm_sq_sub_antitone`,
  `FedKaczmarz.integral_rkMarkovKernel_pow_norm_antitone`,
  `FedKaczmarz.integral_rkMarkovKernel_strohmerVershynin_pow_norm_sq`: monotonicity of expected
  norm and squared error across multi-step local randomized Kaczmarz (`\label{maineq9}`).
* `FedKaczmarz.ServerState`, `FedKaczmarz.activeDeltaSet`, `FedKaczmarz.serverRKStep`,
  `FedKaczmarz.serverStepKernel`, `FedKaczmarz.fedRKKernel`, `FedKaczmarz.fedRKChainLaw`,
  `FedKaczmarz.clientSVRKKernels`, `FedKaczmarz.exactProjKernels`,
  `FedKaczmarz.integral_fedRKKernel_one_norm_sq_le`,
  `FedKaczmarz.fedRKKernel_exactProj_pow_norm_sq_le`,
  `FedKaczmarz.fedRKKernel_exactProj_map_add_mem_iInf`,
  `FedKaczmarz.fedRKKernel_exactProj_map_linearIsometry`: exact Markov transition kernel and
  path law for Algorithm 1 (`\label{algorithm1}`), finite-`τ` and exact-projection (`τ = ∞`)
  one-round contraction bounds, and kernel translation/isometry equivariance.

## Source correspondence

`sn-article.tex`:
* `\label{algorithm1}`: `FedKaczmarz.ServerState`, `FedKaczmarz.serverRKStep`,
  `FedKaczmarz.serverStepKernel`, `FedKaczmarz.fedRKKernel`, `FedKaczmarz.fedRKChainLaw`.
* `\label{introeq1}`: `FedKaczmarz.fedRKKernel_exactProj_one_integral`.
* `\label{maineq8}`, `\label{maineq9}`: `FedKaczmarz.integral_rkMarkovKernel_pow_norm_antitone`,
  `FedKaczmarz.integral_rkMarkovKernel_pow_norm_sq_sub_antitone`,
  `FedKaczmarz.integral_rkMarkovKernel_strohmerVershynin_pow_norm_sq`,
  `FedKaczmarz.integral_fedRKKernel_one_norm_sq_le`.

-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace

namespace Papers.arxiv_2505_09061.FedKaczmarz

/-! ### 1. Measurable finite-product kernels (`piKernel`) -/

section ProductKernels

private lemma isMarkovKernel_pow {α : Type*} [MeasurableSpace α]
    (κ : Kernel α α) [IsMarkovKernel κ] : ∀ k : ℕ, IsMarkovKernel (κ ^ k)
  | 0 => by
    change IsMarkovKernel Kernel.id
    infer_instance
  | k + 1 => by
    have hk := isMarkovKernel_pow κ k
    rw [Kernel.pow_add, pow_one]
    exact Kernel.IsMarkovKernel.comp (κ ^ k) κ

/-- Independent finite-product Markov kernel on `Fin M → β` built recursively via `Kernel.prod`. -/
def piKernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] :
    {M : ℕ} → ((i : Fin M) → Kernel α β) → Kernel α (Fin M → β)
  | 0, _ => Kernel.deterministic (fun _ ↦ Fin.elim0) measurable_const
  | _ + 1, κ =>
    ((κ 0) ×ₖ piKernel (fun i ↦ κ i.succ)).map (fun p ↦ Fin.cons p.1 p.2)

private lemma measurable_finCons {β : Type*} [MeasurableSpace β] {M : ℕ} :
    Measurable fun p : β × (Fin M → β) ↦ (Fin.cons p.1 p.2 : Fin (M + 1) → β) :=
  measurable_pi_iff.2 fun i ↦
    Fin.cases measurable_fst (fun j ↦ (measurable_pi_apply j).comp measurable_snd) i

/-- `FedKaczmarz.piKernel` is a Markov kernel whenever every component kernel is a Markov
kernel. -/
instance isMarkovKernel_piKernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] :
    ∀ {M : ℕ} (κ : (i : Fin M) → Kernel α β) [∀ i, IsMarkovKernel (κ i)],
      IsMarkovKernel (piKernel κ)
  | 0, _, _ => by
    dsimp only [piKernel]
    infer_instance
  | M + 1, κ, hκ => by
    dsimp only [piKernel]
    have hsucc : ∀ i : Fin M, IsMarkovKernel (κ i.succ) := fun i ↦ hκ i.succ
    have h0 : IsMarkovKernel (κ 0) := hκ 0
    have hpi : IsMarkovKernel (piKernel (fun i : Fin M ↦ κ i.succ)) :=
      isMarkovKernel_piKernel (fun i ↦ κ i.succ)
    exact Kernel.IsMarkovKernel.map _ measurable_finCons

/-- The `i`-th coordinate marginal of `piKernel κ` equals `κ i`. -/
theorem map_eval_piKernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] :
    ∀ {M : ℕ} (κ : (i : Fin M) → Kernel α β) [∀ i, IsMarkovKernel (κ i)] (i : Fin M),
      (piKernel κ).map (fun w : Fin M → β ↦ w i) = κ i
  | 0, _, _, i => Fin.elim0 i
  | M + 1, κ, hκ, i => by
    have hsucc : ∀ j : Fin M, IsMarkovKernel (κ j.succ) := fun j ↦ hκ j.succ
    have h0 : IsMarkovKernel (κ 0) := hκ 0
    have hpi : IsMarkovKernel (piKernel (fun j : Fin M ↦ κ j.succ)) :=
      isMarkovKernel_piKernel (fun j ↦ κ j.succ)
    dsimp only [piKernel]
    rw [← Kernel.map_comp_right _ measurable_finCons (measurable_pi_apply i)]
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · have hfn : (fun w : Fin (M + 1) → β ↦ w 0) ∘
          (fun p : β × (Fin M → β) ↦ (Fin.cons p.1 p.2 : Fin (M + 1) → β)) = Prod.fst := by
        ext p; simp
      rw [hfn, ← Kernel.fst_eq, Kernel.fst_prod]
    · have hfn : (fun w : Fin (M + 1) → β ↦ w j.succ) ∘
          (fun p : β × (Fin M → β) ↦ (Fin.cons p.1 p.2 : Fin (M + 1) → β)) =
          (fun w : Fin M → β ↦ w j) ∘ Prod.snd := by
        ext p; simp
      rw [hfn, Kernel.map_comp_right _ measurable_snd (measurable_pi_apply j),
        ← Kernel.snd_eq, Kernel.snd_prod]
      exact map_eval_piKernel (fun k : Fin M ↦ κ k.succ) j

/-- Expectation of a single coordinate under `piKernel κ a` agrees with expectation under
`κ i a`. -/
theorem integral_piKernel_eval {α β F : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {M : ℕ} (κ : (i : Fin M) → Kernel α β) [∀ i, IsMarkovKernel (κ i)]
    (i : Fin M) (a : α) {f : β → F} (hf : AEStronglyMeasurable f (κ i a)) :
    ∫ w, f (w i) ∂(piKernel κ a) = ∫ z, f z ∂(κ i a) := by
  have hmap : (piKernel κ a).map (fun w : Fin M → β ↦ w i) = κ i a := by
    rw [← Kernel.map_apply _ (measurable_pi_apply i), map_eval_piKernel]
  rw [← hmap, integral_map (measurable_pi_apply i).aemeasurable (by simpa [hmap] using hf)]

/-- Almost-everywhere coordinate properties pass from each `κ i a` to `piKernel κ a`. -/
theorem ae_piKernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {M : ℕ} (κ : (i : Fin M) → Kernel α β) [∀ i, IsMarkovKernel (κ i)]
    {P : (i : Fin M) → β → Prop} (a : α) (hPa : ∀ i : Fin M, ∀ᵐ z ∂(κ i a), P i z) :
    ∀ᵐ w ∂(piKernel κ a), ∀ i : Fin M, P i (w i) := by
  rw [ae_all_iff]
  intro i
  have hmap : (piKernel κ a).map (fun w : Fin M → β ↦ w i) = κ i a := by
    rw [← Kernel.map_apply _ (measurable_pi_apply i), map_eval_piKernel]
  exact ae_of_ae_map (measurable_pi_apply i).aemeasurable (by simpa [hmap] using hPa i)

/-- A finite product of deterministic kernels is the deterministic kernel of the tuple map. -/
theorem piKernel_deterministic {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] :
    ∀ {M : ℕ} (f : (i : Fin M) → α → β) (hf : ∀ i, Measurable (f i)),
      piKernel (fun i ↦ Kernel.deterministic (f i) (hf i)) =
        Kernel.deterministic (fun a i ↦ f i a) (measurable_pi_iff.mpr hf)
  | 0, _, _ => by
    dsimp only [piKernel]
    congr 1
    ext a i
    exact Fin.elim0 i
  | M + 1, f, hf => by
    dsimp only [piKernel]
    rw [piKernel_deterministic (fun i : Fin M ↦ f i.succ) (fun i ↦ hf i.succ),
      Kernel.deterministic_prod_deterministic,
      ← Kernel.deterministic_comp_eq_map measurable_finCons,
      Kernel.deterministic_comp_deterministic]
    congr 1; ext a i
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp

end ProductKernels

/-! ### 2. Multi-step local RK monotonicity (`\label{maineq9}`) -/

section LocalRKMonotonicity

/-- Pointwise a.e. nonexpansiveness along any iterate of `rkMarkovKernel A b p` relative to a
consistent solution `x₀ ∈ clientAffineSet A b`. -/
theorem rkMarkovKernel_pow_ae_norm_sub_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (p : PMF (Fin m)) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ clientAffineSet A b)
    (x : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ∀ᵐ y ∂((rkMarkovKernel A b p ^ k) x), ‖y - x₀‖ ≤ ‖x - x₀‖ := by
  induction k generalizing x with
  | zero =>
    rw [pow_zero]
    change ∀ᵐ y ∂(Kernel.id x), ‖y - x₀‖ ≤ ‖x - x₀‖
    have hmeas0 : MeasurableSet {y : EuclideanSpace ℝ (Fin n) | ‖y - x₀‖ ≤ ‖x - x₀‖} :=
      (isClosed_le (continuous_norm.comp (continuous_id.sub continuous_const))
        continuous_const).measurableSet
    rw [Kernel.id_apply, ae_dirac_iff hmeas0]
  | succ k ih =>
    have hmeas : MeasurableSet {y : EuclideanSpace ℝ (Fin n) | ‖y - x₀‖ ≤ ‖x - x₀‖} :=
      (isClosed_le (continuous_norm.comp (continuous_id.sub continuous_const))
        continuous_const).measurableSet
    rw [show k + 1 = 1 + k from Nat.add_comm k 1, Kernel.pow_add, pow_one,
      Kernel.ae_comp_iff hmeas]
    filter_upwards [ih x] with y hy
    refine ae_rkMarkovKernel A b p hmeas y fun j _ ↦ ?_
    rw [rkAffineStep_sub_of_mem_clientAffineSet hx₀ j y]
    exact (norm_orthHyperplaneProj_le (matrixRowVec A j) (y - x₀)).trans hy

/-- One-step integrability for `y ↦ ‖y - x₀‖^2` and `y ↦ ‖y - x₀‖` under `rkMarkovKernel ^ k`. -/
theorem integrable_rkMarkovKernel_pow_norm_sq_sub {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (p : PMF (Fin m)) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ clientAffineSet A b) (x : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - x₀‖ ^ 2)
      ((rkMarkovKernel A b p ^ k) x) := by
  have hmk := isMarkovKernel_pow (rkMarkovKernel A b p) k
  refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) (‖x - x₀‖ ^ 2) ?_
  filter_upwards [rkMarkovKernel_pow_ae_norm_sub_le A b p hx₀ x k] with y hy
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) hy 2

/-- One-step integrability for `y ↦ ‖y - x₀‖` under `rkMarkovKernel ^ k`. -/
theorem integrable_rkMarkovKernel_pow_norm_sub {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (p : PMF (Fin m)) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ clientAffineSet A b) (x : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - x₀‖)
      ((rkMarkovKernel A b p ^ k) x) := by
  have hmk := isMarkovKernel_pow (rkMarkovKernel A b p) k
  refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) ‖x - x₀‖ ?_
  filter_upwards [rkMarkovKernel_pow_ae_norm_sub_le A b p hx₀ x k] with y hy
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact hy

private lemma sum_toReal_pmf_eq_one {m : ℕ} (p : PMF (Fin m)) :
    ∑ j : Fin m, (p j).toReal = 1 := by
  have htsum : ∑ j : Fin m, p j = 1 := by
    have h := PMF.tsum_coe p
    rwa [tsum_fintype] at h
  rw [← ENNReal.toReal_sum (fun j _ ↦ PMF.apply_ne_top p j), htsum, ENNReal.toReal_one]

/-- One-step decrease of expected squared error under `rkMarkovKernel A b p`. -/
theorem integral_rkMarkovKernel_norm_sq_sub_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (p : PMF (Fin m)) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ clientAffineSet A b) (x : EuclideanSpace ℝ (Fin n)) :
    ∫ y, ‖y - x₀‖ ^ 2 ∂(rkMarkovKernel A b p x) ≤ ‖x - x₀‖ ^ 2 := by
  rw [integral_rkMarkovKernel_norm_sq_sub A b p hx₀ x]
  calc ∑ j : Fin m, (p j).toReal * ‖orthHyperplaneProj (matrixRowVec A j) (x - x₀)‖ ^ 2
      ≤ ∑ j : Fin m, (p j).toReal * ‖x - x₀‖ ^ 2 :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (norm_sq_orthHyperplaneProj_le _ _) ENNReal.toReal_nonneg
    _ = (∑ j : Fin m, (p j).toReal) * ‖x - x₀‖ ^ 2 := (Finset.sum_mul Finset.univ _ _).symm
    _ = ‖x - x₀‖ ^ 2 := by rw [sum_toReal_pmf_eq_one p, one_mul]

/-- One-step decrease of expected norm error under `rkMarkovKernel A b p`. -/
theorem integral_rkMarkovKernel_norm_sub_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (p : PMF (Fin m)) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ clientAffineSet A b) (x : EuclideanSpace ℝ (Fin n)) :
    ∫ y, ‖y - x₀‖ ∂(rkMarkovKernel A b p x) ≤ ‖x - x₀‖ := by
  rw [integral_rkMarkovKernel]
  calc ∑ j : Fin m, (p j).toReal • ‖rkAffineStep A b j x - x₀‖
      = ∑ j : Fin m, (p j).toReal * ‖orthHyperplaneProj (matrixRowVec A j) (x - x₀)‖ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_eq_mul, rkAffineStep_sub_of_mem_clientAffineSet hx₀ j x]
    _ ≤ ∑ j : Fin m, (p j).toReal * ‖x - x₀‖ :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (norm_orthHyperplaneProj_le _ _) ENNReal.toReal_nonneg
    _ = (∑ j : Fin m, (p j).toReal) * ‖x - x₀‖ := (Finset.sum_mul Finset.univ _ _).symm
    _ = ‖x - x₀‖ := by rw [sum_toReal_pmf_eq_one p, one_mul]

/-- Monotonicity of expected squared error along powers of `rkMarkovKernel A b p`: for `k ≤ l`,
`E[‖X^{(l)} - x₀‖^2] ≤ E[‖X^{(k)} - x₀‖^2]`. -/
theorem integral_rkMarkovKernel_pow_norm_sq_sub_antitone {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (p : PMF (Fin m))
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ clientAffineSet A b)
    (x : EuclideanSpace ℝ (Fin n)) {k l : ℕ} (hkl : k ≤ l) :
    ∫ y, ‖y - x₀‖ ^ 2 ∂((rkMarkovKernel A b p ^ l) x) ≤
      ∫ y, ‖y - x₀‖ ^ 2 ∂((rkMarkovKernel A b p ^ k) x) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkl
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep : ∫ y, ‖y - x₀‖ ^ 2 ∂((rkMarkovKernel A b p ^ (k + (d + 1))) x) ≤
        ∫ y, ‖y - x₀‖ ^ 2 ∂((rkMarkovKernel A b p ^ (k + d)) x) := by
      have hid : k + (d + 1) = 1 + (k + d) := by omega
      have hint : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - x₀‖ ^ 2)
          (((rkMarkovKernel A b p ^ 1) ∘ₖ (rkMarkovKernel A b p ^ (k + d))) x) := by
        rw [← Kernel.pow_add, ← hid]
        exact integrable_rkMarkovKernel_pow_norm_sq_sub A b p hx₀ x (k + (d + 1))
      rw [hid, Kernel.pow_add]
      rw [Kernel.integral_comp hint]
      refine integral_mono ?_ (integrable_rkMarkovKernel_pow_norm_sq_sub A b p hx₀ x (k + d))
        fun y ↦ by rw [pow_one]; exact integral_rkMarkovKernel_norm_sq_sub_le A b p hx₀ y
      exact hint.integral_comp
    exact hstep.trans (ih (Nat.le_add_right k d))

/-- Monotonicity of expected unsquared distance along iterates of `rkMarkovKernel A b p`:
for `k ≤ l`, `E[‖X^{(l)} - x₀‖] ≤ E[‖X^{(k)} - x₀‖]`. -/
theorem integral_rkMarkovKernel_pow_norm_antitone {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (p : PMF (Fin m))
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ clientAffineSet A b)
    (x : EuclideanSpace ℝ (Fin n)) {k l : ℕ} (hkl : k ≤ l) :
    ∫ y, ‖y - x₀‖ ∂((rkMarkovKernel A b p ^ l) x) ≤
      ∫ y, ‖y - x₀‖ ∂((rkMarkovKernel A b p ^ k) x) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkl
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep : ∫ y, ‖y - x₀‖ ∂((rkMarkovKernel A b p ^ (k + (d + 1))) x) ≤
        ∫ y, ‖y - x₀‖ ∂((rkMarkovKernel A b p ^ (k + d)) x) := by
      have hid : k + (d + 1) = 1 + (k + d) := by omega
      have hint : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - x₀‖)
          (((rkMarkovKernel A b p ^ 1) ∘ₖ (rkMarkovKernel A b p ^ (k + d))) x) := by
        rw [← Kernel.pow_add, ← hid]
        exact integrable_rkMarkovKernel_pow_norm_sub A b p hx₀ x (k + (d + 1))
      rw [hid, Kernel.pow_add]
      rw [Kernel.integral_comp hint]
      refine integral_mono ?_ (integrable_rkMarkovKernel_pow_norm_sub A b p hx₀ x (k + d))
        fun y ↦ by rw [pow_one]; exact integral_rkMarkovKernel_norm_sub_le A b p hx₀ y
      exact hint.integral_comp
    exact hstep.trans (ih (Nat.le_add_right k d))

open scoped Matrix.Norms.Frobenius in
/-- Squared-norm multi-step client estimate with Strohmer–Vershynin sampling for `1 ≤ τ`:
`E[‖X^{(τ)} - x₀‖^2] ≤ E[‖X^{(1)} - x₀‖^2] = ‖x - x₀‖^2 - ‖A (x - x₀)‖^2 / ‖A‖_F^2`. -/
theorem integral_rkMarkovKernel_strohmerVershynin_pow_norm_sq {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) {b : Fin m → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ clientAffineSet A b)
    (x : EuclideanSpace ℝ (Fin n)) {τ : ℕ} (hτ : 1 ≤ τ) :
    ∫ y, ‖y - x₀‖ ^ 2 ∂((rkMarkovKernel A b (strohmerVershyninPMF A hA) ^ τ) x) ≤
      ‖x - x₀‖ ^ 2 - ‖A.toEuclideanLin (x - x₀)‖ ^ 2 / ‖A‖ ^ 2 := by
  calc ∫ y, ‖y - x₀‖ ^ 2 ∂((rkMarkovKernel A b (strohmerVershyninPMF A hA) ^ τ) x)
      ≤ ∫ y, ‖y - x₀‖ ^ 2 ∂((rkMarkovKernel A b (strohmerVershyninPMF A hA) ^ 1) x) :=
        integral_rkMarkovKernel_pow_norm_sq_sub_antitone A b (strohmerVershyninPMF A hA) hx₀ x hτ
    _ = ∫ y, ‖y - x₀‖ ^ 2 ∂(rkMarkovKernel A b (strohmerVershyninPMF A hA) x) := by rw [pow_one]
    _ = ‖x - x₀‖ ^ 2 - ‖A.toEuclideanLin (x - x₀)‖ ^ 2 / ‖A‖ ^ 2 :=
        integral_rkMarkovKernel_strohmerVershynin_norm_sq hA hx₀ x

open scoped Matrix.Norms.Frobenius in
/-- Homogeneous specialization of
`integral_rkMarkovKernel_strohmerVershynin_pow_norm_sq` at `b = 0`, `x₀ = 0`. -/
theorem integral_rkMarkovKernel_strohmerVershynin_pow_norm_sq_zero {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) (x : EuclideanSpace ℝ (Fin n))
    {τ : ℕ} (hτ : 1 ≤ τ) :
    ∫ y, ‖y‖ ^ 2 ∂((rkMarkovKernel A 0 (strohmerVershyninPMF A hA) ^ τ) x) ≤
      ‖x‖ ^ 2 - ‖A.toEuclideanLin x‖ ^ 2 / ‖A‖ ^ 2 := by
  have hx₀ : (0 : EuclideanSpace ℝ (Fin n)) ∈ clientAffineSet A 0 := by
    simp [WithLp.toLp_zero]
  simpa using integral_rkMarkovKernel_strohmerVershynin_pow_norm_sq hA hx₀ x hτ

end LocalRKMonotonicity

/-! ### 3. Algorithm 1 (FedRK) server dynamics (`\label{algorithm1}`) -/

section FedRKAlgorithm

/-- State space of the server loop during a single federated round: `(S, x, y, z)`, where `S` is
the sampled client subset, `x` is the round start position, `y i` is client `i`'s local output,
and `z` is the server's current RK iterate. -/
abbrev ServerState (M n : ℕ) : Type :=
  Finset (Fin M) × EuclideanSpace ℝ (Fin n) × (Fin M → EuclideanSpace ℝ (Fin n)) ×
    EuclideanSpace ℝ (Fin n)

/-- Subset of sampled clients with nonzero local change `Δ_i = y_i - x ≠ 0`. -/
def activeDeltaSet {M n : ℕ} (S : Finset (Fin M)) (x : EuclideanSpace ℝ (Fin n))
    (y : Fin M → EuclideanSpace ℝ (Fin n)) : Finset (Fin M) := by
  classical exact S.filter fun i ↦ y i ≠ x

/-- Definitional expansion of `FedKaczmarz.activeDeltaSet`. -/
theorem activeDeltaSet_def {M n : ℕ} (S : Finset (Fin M)) (x : EuclideanSpace ℝ (Fin n))
    (y : Fin M → EuclideanSpace ℝ (Fin n)) :
    activeDeltaSet S x y = by classical exact S.filter fun i ↦ y i ≠ x := by rfl

/-- Membership criterion for `FedKaczmarz.activeDeltaSet`. -/
@[simp, grind =]
theorem mem_activeDeltaSet_iff {M n : ℕ} {S : Finset (Fin M)} {x : EuclideanSpace ℝ (Fin n)}
    {y : Fin M → EuclideanSpace ℝ (Fin n)} {i : Fin M} :
    i ∈ activeDeltaSet S x y ↔ i ∈ S ∧ y i ≠ x := by
  classical simp [activeDeltaSet]

/-- Inclusion `activeDeltaSet S x y ⊆ S`. -/
theorem activeDeltaSet_subset {M n : ℕ} (S : Finset (Fin M)) (x : EuclideanSpace ℝ (Fin n))
    (y : Fin M → EuclideanSpace ℝ (Fin n)) :
    activeDeltaSet S x y ⊆ S := fun _ hi ↦ (mem_activeDeltaSet_iff.mp hi).1

/-- Active client set coincides with `activeDeltaSet` for exact subspace projections
`y i = (C i).starProjection x`. -/
theorem activeDeltaSet_starProjection_eq {M n : ℕ}
    (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (S : Finset (Fin M)) (x : EuclideanSpace ℝ (Fin n)) :
    activeDeltaSet S x (fun i ↦ (C i).starProjection x) = activeClientSet C S x := by
  ext i
  simp only [mem_activeDeltaSet_iff, mem_activeClientSet_iff, ne_eq,
    Submodule.starProjection_eq_self_iff]

/-- Single server RK step onto the surrogate hyperplane `⟨Δ_i, w⟩ = ⟨Δ_i, Δ_i + x⟩` where
`Δ_i = y_i - x`: `z + (⟪y i - x, y i - z⟫ / ‖y i - x‖^2) • (y i - x)`. -/
def serverRKStep {M n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (y : Fin M → EuclideanSpace ℝ (Fin n)) (i : Fin M) (z : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  z + (⟪y i - x, y i - z⟫_ℝ / ‖y i - x‖ ^ 2) • (y i - x)

/-- Definitional expansion of `FedKaczmarz.serverRKStep`. -/
theorem serverRKStep_def {M n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (y : Fin M → EuclideanSpace ℝ (Fin n)) (i : Fin M) (z : EuclideanSpace ℝ (Fin n)) :
    serverRKStep x y i z =
      z + (⟪y i - x, y i - z⟫_ℝ / ‖y i - x‖ ^ 2) • (y i - x) := by rfl

/-- Definitional expansion matching `d_i = ⟨Δ_i, Δ_i + x⟩` in the server RK update. -/
theorem serverRKStep_eq_rk {M n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (y : Fin M → EuclideanSpace ℝ (Fin n)) (i : Fin M) (z : EuclideanSpace ℝ (Fin n)) :
    let delta : EuclideanSpace ℝ (Fin n) := y i - x
    let d : ℝ := ⟪delta, delta + x⟫_ℝ
    serverRKStep x y i z = z + ((d - ⟪delta, z⟫_ℝ) / ‖delta‖ ^ 2) • delta := by
  have hdx : (y i - x) + x = y i := by abel
  simp only [serverRKStep, hdx, inner_sub_right]

/-- After one server step initialized at `z = x`, `serverRKStep x y i x = y i`. -/
@[simp, grind =]
theorem serverRKStep_self {M n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (y : Fin M → EuclideanSpace ℝ (Fin n)) (i : Fin M) :
    serverRKStep x y i x = y i := by
  by_cases hi : y i - x = 0
  · rw [serverRKStep, hi]
    have hyx : x = y i := (sub_eq_zero.mp hi).symm
    simp [hyx]
  · have hnorm : ‖y i - x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hi)
    rw [serverRKStep, real_inner_self_eq_norm_sq, div_self hnorm, one_smul]
    abel

/-- For exact subspace projections `y i = (C i).starProjection x`, `serverRKStep x y i z` equals
`orthHyperplaneProj (subspaceResidual (C i) x) z` for every `z`. -/
theorem serverRKStep_starProjection {M n : ℕ}
    (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n))) (S_y : Fin M → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin M) (hy : S_y i = (C i).starProjection x)
    (z : EuclideanSpace ℝ (Fin n)) :
    serverRKStep x S_y i z = orthHyperplaneProj (subspaceResidual (C i) x) z := by
  have hdelta : S_y i - x = -subspaceResidual (C i) x := by
    rw [hy, subspaceResidual_def]
    abel
  have horth : ⟪subspaceResidual (C i) x, (C i).starProjection x⟫_ℝ = 0 :=
    inner_subspaceResidual_eq_zero_of_mem (C i) x ((C i).starProjection_apply_mem x)
  rw [serverRKStep, hdelta, hy, inner_neg_left, inner_sub_right, horth, zero_sub, neg_neg,
    norm_neg, smul_neg, ← sub_eq_add_neg, ← orthHyperplaneProj_def]

/-- State-dependent finite-choice Markov kernel. -/
def stateWeightedDiracKernel {α E : Type*} [MeasurableSpace E] [Finite α]
    (w : α → E → ℝ) (hw : ∀ a : α, Measurable (w a))
    (step : α → E → E) (hstep : ∀ a : α, Measurable (step a)) : Kernel E E where
  toFun x := Measure.sum fun a : α ↦ ENNReal.ofReal (w a x) • Measure.dirac (step a x)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have : Fintype α := Fintype.ofFinite α
    simp_rw [Measure.sum_apply _ hs, tsum_fintype, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hs]
    exact Finset.measurable_sum _ fun a _ ↦
      (ENNReal.measurable_ofReal.comp (hw a)).mul ((measurable_const.indicator hs).comp (hstep a))

/-- Evaluation of `FedKaczmarz.stateWeightedDiracKernel`. -/
theorem stateWeightedDiracKernel_apply {α E : Type*} [MeasurableSpace E] [Fintype α]
    (w : α → E → ℝ) (hw : ∀ a : α, Measurable (w a))
    (step : α → E → E) (hstep : ∀ a : α, Measurable (step a)) (x : E) :
    stateWeightedDiracKernel w hw step hstep x =
      ∑ a : α, ENNReal.ofReal (w a x) • Measure.dirac (step a x) :=
  Measure.sum_fintype _

/-- `FedKaczmarz.stateWeightedDiracKernel` is a Markov kernel when weights are pointwise
nonnegative and sum to `1`. -/
theorem isMarkovKernel_stateWeightedDiracKernel {α E : Type*} [MeasurableSpace E] [Fintype α]
    {w : α → E → ℝ} (hw_meas : ∀ a : α, Measurable (w a))
    (hw_nonneg : ∀ a x, 0 ≤ w a x) (hw_sum : ∀ x, ∑ a : α, w a x = 1)
    (step : α → E → E) (hstep : ∀ a : α, Measurable (step a)) :
    IsMarkovKernel (stateWeightedDiracKernel w hw_meas step hstep) where
  isProbabilityMeasure x := ⟨by
    change (Measure.sum fun a : α ↦ ENNReal.ofReal (w a x) • Measure.dirac (step a x))
      Set.univ = 1
    rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hw_nonneg a x), hw_sum x, ENNReal.ofReal_one]⟩

/-- Any function `f : E → F` is integrable under `stateWeightedDiracKernel`. -/
theorem integrable_stateWeightedDiracKernel {α E F : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] [Finite α] [NormedAddCommGroup F]
    (w : α → E → ℝ) (hw : ∀ a : α, Measurable (w a))
    (step : α → E → E) (hstep : ∀ a : α, Measurable (step a)) (f : E → F) (x : E) :
    Integrable f (stateWeightedDiracKernel w hw step hstep x) := by
  have : Fintype α := Fintype.ofFinite α
  rw [stateWeightedDiracKernel_apply]
  refine integrable_finsetSum_measure.2 fun a _ ↦ ?_
  exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- Expectation formula for `FedKaczmarz.stateWeightedDiracKernel`. -/
theorem integral_stateWeightedDiracKernel {α E F : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] [Fintype α] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {w : α → E → ℝ} (hw : ∀ a : α, Measurable (w a))
    (hw_nonneg : ∀ a x, 0 ≤ w a x) (step : α → E → E) (hstep : ∀ a : α, Measurable (step a))
    (f : E → F) (x : E) :
    ∫ y, f y ∂(stateWeightedDiracKernel w hw step hstep x) =
      ∑ a : α, w a x • f (step a x) := by
  rw [stateWeightedDiracKernel_apply, integral_finsetSum_measure fun a _ ↦
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw_nonneg a x)]

private lemma measurableSet_serverActiveMem {M n : ℕ} (j : Fin M) :
    MeasurableSet {st : ServerState M n | j ∈ st.1 ∧ st.2.2.1 j ≠ st.2.1} := by
  have h1 : MeasurableSet {st : ServerState M n | j ∈ st.1} :=
    measurable_fst (Set.toFinite {S : Finset (Fin M) | j ∈ S}).measurableSet
  have hcf : Continuous fun q : EuclideanSpace ℝ (Fin n) × (Fin M → EuclideanSpace ℝ (Fin n)) ×
      EuclideanSpace ℝ (Fin n) ↦ q.2.1 j :=
    (continuous_apply j).comp (continuous_fst.comp continuous_snd)
  have h2 : MeasurableSet {st : ServerState M n | st.2.2.1 j ≠ st.2.1} :=
    measurable_snd (isClosed_eq hcf continuous_fst).measurableSet.compl
  exact h1.inter h2

private lemma measurable_serverActiveCount {M n : ℕ} :
    Measurable fun st : ServerState M n ↦ (activeDeltaSet st.1 st.2.1 st.2.2.1).card := by
  have heq : (fun st : ServerState M n ↦ (activeDeltaSet st.1 st.2.1 st.2.2.1).card) =
      fun st ↦ ∑ j : Fin M, if j ∈ st.1 ∧ st.2.2.1 j ≠ st.2.1 then 1 else 0 := by
    ext st
    classical
    have hfilter : activeDeltaSet st.1 st.2.1 st.2.2.1 =
        Finset.univ.filter fun j : Fin M ↦ j ∈ st.1 ∧ st.2.2.1 j ≠ st.2.1 := by
      ext j
      simp [mem_activeDeltaSet_iff]
    rw [hfilter, Finset.card_filter]
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun j _ ↦
    Measurable.ite (measurableSet_serverActiveMem j) measurable_const measurable_const

private def serverStateWeight {M n : ℕ} : Option (Fin M) → ServerState M n → ℝ
  | none, st => if (activeDeltaSet st.1 st.2.1 st.2.2.1).card = 0 then 1 else 0
  | some j, st =>
      if j ∈ st.1 ∧ st.2.2.1 j ≠ st.2.1 then
        ((activeDeltaSet st.1 st.2.1 st.2.2.1).card : ℝ)⁻¹
      else 0

private lemma measurable_serverStateWeight {M n : ℕ} (a : Option (Fin M)) :
    Measurable (serverStateWeight a : ServerState M n → ℝ) := by
  cases a with
  | none =>
    have hs : MeasurableSet {st : ServerState M n |
        (activeDeltaSet st.1 st.2.1 st.2.2.1).card = 0} :=
      measurable_serverActiveCount (MeasurableSet.singleton 0)
    exact Measurable.ite hs measurable_const measurable_const
  | some j =>
    have hcard : Measurable fun st : ServerState M n ↦
        ((activeDeltaSet st.1 st.2.1 st.2.2.1).card : ℝ) :=
      measurable_from_top.comp measurable_serverActiveCount
    exact Measurable.ite (measurableSet_serverActiveMem j) (measurable_inv.comp hcard)
      measurable_const

private def serverStateStep {M n : ℕ} : Option (Fin M) → ServerState M n → ServerState M n
  | none, st => st
  | some j, st => (st.1, st.2.1, st.2.2.1, serverRKStep st.2.1 st.2.2.1 j st.2.2.2)

private lemma measurable_serverStateStep {M n : ℕ} (a : Option (Fin M)) :
    Measurable (serverStateStep a : ServerState M n → ServerState M n) := by
  cases a with
  | none => exact measurable_id
  | some j =>
    refine measurable_fst.prodMk (measurable_fst.comp measurable_snd |>.prodMk
      ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk ?_))
    change Measurable fun st : ServerState M n ↦
      st.2.2.2 + (⟪st.2.2.1 j - st.2.1, st.2.2.1 j - st.2.2.2⟫_ℝ /
        ‖st.2.2.1 j - st.2.1‖ ^ 2) • (st.2.2.1 j - st.2.1)
    have h1 : Measurable fun st : ServerState M n ↦ st.2.1 := measurable_fst.comp measurable_snd
    have h2 : Measurable fun st : ServerState M n ↦ st.2.2.1 j :=
      (measurable_pi_apply j).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
    have h3 : Measurable fun st : ServerState M n ↦ st.2.2.2 :=
      measurable_snd.comp (measurable_snd.comp measurable_snd)
    fun_prop

/-- Single global server RK step kernel on `ServerState M n` sampling uniformly over
`activeDeltaSet S x y` (remaining fixed if every client in `S` had zero local change). -/
def serverStepKernel (M n : ℕ) : Kernel (ServerState M n) (ServerState M n) :=
  stateWeightedDiracKernel serverStateWeight measurable_serverStateWeight
    serverStateStep measurable_serverStateStep

/-- `FedKaczmarz.serverStepKernel` is a Markov kernel. -/
instance isMarkovKernel_serverStepKernel (M n : ℕ) : IsMarkovKernel (serverStepKernel M n) := by
  refine isMarkovKernel_stateWeightedDiracKernel measurable_serverStateWeight ?_ ?_ _ _
  · intro a st; cases a <;> dsimp only [serverStateWeight] <;> split_ifs <;> positivity
  · intro st
    rw [Fintype.sum_option]
    have hsome : ∑ j : Fin M, serverStateWeight (some j) st =
        if (activeDeltaSet st.1 st.2.1 st.2.2.1).card = 0 then 0 else 1 := by
      have hrewrite : (∑ j : Fin M, serverStateWeight (some j) st) =
          ∑ j ∈ activeDeltaSet st.1 st.2.1 st.2.2.1,
            ((activeDeltaSet st.1 st.2.1 st.2.2.1).card : ℝ)⁻¹ := by
        classical
        have hf : Finset.univ.filter (fun j ↦ j ∈ st.1 ∧ st.2.2.1 j ≠ st.2.1) =
            activeDeltaSet st.1 st.2.1 st.2.2.1 := by
          ext j; simp [mem_activeDeltaSet_iff]
        rw [← hf, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [serverStateWeight]
        simp [hf]
      rw [hrewrite, Finset.sum_const, nsmul_eq_mul]
      by_cases h0 : (activeDeltaSet st.1 st.2.1 st.2.2.1).card = 0
      · simp [h0]
      · have hne : ((activeDeltaSet st.1 st.2.1 st.2.2.1).card : ℝ) ≠ 0 :=
          (Nat.cast_ne_zero (R := ℝ)).mpr h0
        simp [h0, hne]
    rw [hsome]
    dsimp only [serverStateWeight]
    split_ifs <;> linarith

/-- Expectation formula for a single `serverStepKernel` step. -/
theorem integral_serverStepKernel {M n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (f : ServerState M n → F) (st : ServerState M n) :
    ∫ st', f st' ∂(serverStepKernel M n st) =
      if (activeDeltaSet st.1 st.2.1 st.2.2.1).Nonempty then
        ((activeDeltaSet st.1 st.2.1 st.2.2.1).card : ℝ)⁻¹ •
          ∑ i ∈ activeDeltaSet st.1 st.2.1 st.2.2.1,
            f (st.1, st.2.1, st.2.2.1, serverRKStep st.2.1 st.2.2.1 i st.2.2.2)
      else f st := by
  rw [serverStepKernel, integral_stateWeightedDiracKernel measurable_serverStateWeight
    (fun a x ↦ by cases a <;> dsimp [serverStateWeight] <;> split_ifs <;> positivity)
    serverStateStep measurable_serverStateStep f st, Fintype.sum_option]
  by_cases hact : (activeDeltaSet st.1 st.2.1 st.2.2.1).Nonempty
  · have hne : (activeDeltaSet st.1 st.2.1 st.2.2.1).card ≠ 0 :=
      (Finset.card_pos.mpr hact).ne'
    have hnone : serverStateWeight none st = 0 := by simp [serverStateWeight, hne]
    have hsum : ∑ i : Fin M, serverStateWeight (some i) st • f (serverStateStep (some i) st) =
        ∑ i ∈ activeDeltaSet st.1 st.2.1 st.2.2.1,
          ((activeDeltaSet st.1 st.2.1 st.2.2.1).card : ℝ)⁻¹ •
            f (st.1, st.2.1, st.2.2.1, serverRKStep st.2.1 st.2.2.1 i st.2.2.2) := by
      have hite : ∀ i : Fin M, serverStateWeight (some i) st • f (serverStateStep (some i) st) =
          if i ∈ activeDeltaSet st.1 st.2.1 st.2.2.1 then
            ((activeDeltaSet st.1 st.2.1 st.2.2.1).card : ℝ)⁻¹ •
              f (st.1, st.2.1, st.2.2.1, serverRKStep st.2.1 st.2.2.1 i st.2.2.2)
          else 0 := fun i ↦ by
        by_cases hi : i ∈ activeDeltaSet st.1 st.2.1 st.2.2.1
        · have hi' : i ∈ st.1 ∧ st.2.2.1 i ≠ st.2.1 := mem_activeDeltaSet_iff.mp hi
          simp [serverStateWeight, serverStateStep, hi, hi']
        · have hi' : ¬ (i ∈ st.1 ∧ st.2.2.1 i ≠ st.2.1) := by
            simpa [mem_activeDeltaSet_iff] using hi
          simp [serverStateWeight, hi, hi']
      simp_rw [hite, Finset.sum_ite, Finset.sum_const_zero, add_zero]
      congr 1
      ext i
      simp
    rw [hnone, zero_smul, zero_add, hsum, ← Finset.smul_sum, ite_eq_left hact]
  · have h0 : (activeDeltaSet st.1 st.2.1 st.2.2.1).card = 0 := by
      rw [Finset.card_eq_zero, Finset.not_nonempty_iff_eq_empty.mp hact]
    have hnone : serverStateWeight none st = 1 := by simp [serverStateWeight, h0]
    have hzero : ∀ i : Fin M, serverStateWeight (some i) st = 0 := fun i ↦ by
      have hnot : i ∉ activeDeltaSet st.1 st.2.1 st.2.2.1 := by
        rw [Finset.not_nonempty_iff_eq_empty.mp hact]
        exact Finset.notMem_empty i
      have hnot' : ¬ (i ∈ st.1 ∧ st.2.2.1 i ≠ st.2.1) := by
        simpa [mem_activeDeltaSet_iff] using hnot
      simp [serverStateWeight, hnot']
    simp [hnone, serverStateStep, hzero, hact]

/-- Probability measure on `Finset (Fin M)` associated with `μS : PMF (Finset (Fin M))`. -/
def finsetPMFMeasure {M : ℕ} (μS : PMF (Finset (Fin M))) : Measure (Finset (Fin M)) :=
  Measure.sum fun S : Finset (Fin M) ↦ μS S • Measure.dirac S

/-- Definitional expansion of `FedKaczmarz.finsetPMFMeasure`. -/
theorem finsetPMFMeasure_def {M : ℕ} (μS : PMF (Finset (Fin M))) :
    finsetPMFMeasure μS = Measure.sum fun S : Finset (Fin M) ↦ μS S • Measure.dirac S := by rfl

/-- `FedKaczmarz.finsetPMFMeasure` is a probability measure. -/
instance isProbabilityMeasure_finsetPMFMeasure {M : ℕ} (μS : PMF (Finset (Fin M))) :
    IsProbabilityMeasure (finsetPMFMeasure μS) := ⟨by
  rw [finsetPMFMeasure, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
  have htsum := PMF.tsum_coe μS
  rwa [tsum_fintype] at htsum⟩

/-- Expectation against `FedKaczmarz.finsetPMFMeasure μS`. -/
theorem integral_finsetPMFMeasure {M : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (μS : PMF (Finset (Fin M))) (f : Finset (Fin M) → F) :
    ∫ S, f S ∂(finsetPMFMeasure μS) = ∑ S : Finset (Fin M), (μS S).toReal • f S := by
  rw [finsetPMFMeasure, Measure.sum_fintype, integral_finsetSum_measure fun S _ ↦
    (integrable_dirac (by simp)).smul_measure (PMF.apply_ne_top μS S)]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [integral_smul_measure, integral_dirac]

/-- Initialization kernel `x ↦ (S, x, y, x)` sampling `S ~ μS` and `y ~ piKernel κloc x`. -/
def fedRKInitKernel {M n : ℕ} (μS : PMF (Finset (Fin M)))
    (κloc : (i : Fin M) → Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) :
    Kernel (EuclideanSpace ℝ (Fin n)) (ServerState M n) :=
  ((Kernel.const (EuclideanSpace ℝ (Fin n)) (finsetPMFMeasure μS) ×ₖ Kernel.id) ×ₖ
    (piKernel κloc ×ₖ Kernel.id)).map
    (fun p ↦ (p.1.1, p.1.2, p.2.1, p.2.2))

/-- Definitional expansion of `FedKaczmarz.fedRKInitKernel`. -/
theorem fedRKInitKernel_def {M n : ℕ} (μS : PMF (Finset (Fin M)))
    (κloc : (i : Fin M) → Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) :
    fedRKInitKernel μS κloc =
      ((Kernel.const (EuclideanSpace ℝ (Fin n)) (finsetPMFMeasure μS) ×ₖ Kernel.id) ×ₖ
        (piKernel κloc ×ₖ Kernel.id)).map (fun p ↦ (p.1.1, p.1.2, p.2.1, p.2.2)) := by rfl

private lemma measurable_initPack {M n : ℕ} :
    Measurable fun p : (Finset (Fin M) × EuclideanSpace ℝ (Fin n)) ×
        ((Fin M → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n)) ↦
      ((p.1.1, p.1.2, p.2.1, p.2.2) : ServerState M n) :=
  (measurable_fst.comp measurable_fst).prodMk
    ((measurable_snd.comp measurable_fst).prodMk
      ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd)))

/-- `FedKaczmarz.fedRKInitKernel` is a Markov kernel when every `κloc i` is a Markov kernel. -/
instance isMarkovKernel_fedRKInitKernel {M n : ℕ} (μS : PMF (Finset (Fin M)))
    (κloc : (i : Fin M) → Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    [∀ i, IsMarkovKernel (κloc i)] :
    IsMarkovKernel (fedRKInitKernel μS κloc) :=
  Kernel.IsMarkovKernel.map _ measurable_initPack

private lemma measurable_serverProj {M n : ℕ} :
    Measurable fun st : ServerState M n ↦ st.2.2.2 :=
  measurable_snd.comp (measurable_snd.comp measurable_snd)

private lemma measurable_serverX {M n : ℕ} :
    Measurable fun st : ServerState M n ↦ st.2.1 :=
  measurable_fst.comp measurable_snd

private lemma measurable_serverY {M n : ℕ} :
    Measurable fun st : ServerState M n ↦ st.2.2.1 :=
  measurable_fst.comp (measurable_snd.comp measurable_snd)

private lemma measurable_serverInitPack {M n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    Measurable fun q : Finset (Fin M) × (Fin M → EuclideanSpace ℝ (Fin n)) ↦
      ((q.1, x, q.2, x) : ServerState M n) :=
  measurable_fst.prodMk (measurable_const.prodMk (measurable_snd.prodMk measurable_const))

/-- One-round FedRK Markov transition kernel parameterized by client subset law `μS`, client
update kernels `κloc`, and global server iteration count `τ_g`. -/
def fedRKKernel {M n : ℕ} (μS : PMF (Finset (Fin M)))
    (κloc : (i : Fin M) → Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (τ_g : ℕ) : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
  (((serverStepKernel M n) ^ τ_g) ∘ₖ fedRKInitKernel μS κloc).map (fun st ↦ st.2.2.2)

/-- Definitional expansion of `FedKaczmarz.fedRKKernel`. -/
theorem fedRKKernel_def {M n : ℕ} (μS : PMF (Finset (Fin M)))
    (κloc : (i : Fin M) → Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (τ_g : ℕ) :
    fedRKKernel μS κloc τ_g =
      (((serverStepKernel M n) ^ τ_g) ∘ₖ fedRKInitKernel μS κloc).map (fun st ↦ st.2.2.2) := by
  rfl

/-- `FedKaczmarz.fedRKKernel` is a Markov kernel when every client kernel `κloc i` is a Markov
kernel. -/
instance isMarkovKernel_fedRKKernel {M n : ℕ} (μS : PMF (Finset (Fin M)))
    (κloc : (i : Fin M) → Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    [∀ i, IsMarkovKernel (κloc i)] (τ_g : ℕ) :
    IsMarkovKernel (fedRKKernel μS κloc τ_g) := by
  have hmk := isMarkovKernel_pow (serverStepKernel M n) τ_g
  exact Kernel.IsMarkovKernel.map _ (by fun_prop)

/-- Path law on `ℕ → EuclideanSpace ℝ (Fin n)` of the FedRK Markov chain started at `x₀`. -/
def fedRKChainLaw {M n : ℕ} (μS : PMF (Finset (Fin M)))
    (κloc : (i : Fin M) → Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    [∀ i, IsMarkovKernel (κloc i)] (τ_g : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    Measure (ℕ → EuclideanSpace ℝ (Fin n)) :=
  TauCeti.Probability.markovChainLaw (Measure.dirac x₀) (fedRKKernel μS κloc τ_g)

/-- Definitional expansion of `FedKaczmarz.fedRKChainLaw`. -/
theorem fedRKChainLaw_def {M n : ℕ} (μS : PMF (Finset (Fin M)))
    (κloc : (i : Fin M) → Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    [∀ i, IsMarkovKernel (κloc i)] (τ_g : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    fedRKChainLaw μS κloc τ_g x₀ =
      TauCeti.Probability.markovChainLaw (Measure.dirac x₀) (fedRKKernel μS κloc τ_g) := by rfl

/-- `FedKaczmarz.fedRKChainLaw` is a probability measure. -/
instance isProbabilityMeasure_fedRKChainLaw {M n : ℕ} (μS : PMF (Finset (Fin M)))
    (κloc : (i : Fin M) → Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    [∀ i, IsMarkovKernel (κloc i)] (τ_g : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsProbabilityMeasure (fedRKChainLaw μS κloc τ_g x₀) := by
  rw [fedRKChainLaw_def]
  infer_instance

/-- Local client kernel family performing `τ` steps of Strohmer–Vershynin RK (falling back to
`Kernel.id` if `A i = 0`). -/
def clientSVRKKernels {M n : ℕ} {m : Fin M → ℕ}
    (A : (i : Fin M) → Matrix (Fin (m i)) (Fin n) ℝ) (b : (i : Fin M) → Fin (m i) → ℝ)
    (τ : ℕ) (i : Fin M) : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) := by
  classical exact if hA : A i ≠ 0 then
    (rkMarkovKernel (A i) (b i) (strohmerVershyninPMF (A i) hA)) ^ τ else Kernel.id

/-- Definitional expansion of `FedKaczmarz.clientSVRKKernels`. -/
theorem clientSVRKKernels_def {M n : ℕ} {m : Fin M → ℕ}
    (A : (i : Fin M) → Matrix (Fin (m i)) (Fin n) ℝ) (b : (i : Fin M) → Fin (m i) → ℝ)
    (τ : ℕ) (i : Fin M) :
    clientSVRKKernels A b τ i = by
      classical exact if hA : A i ≠ 0 then
        (rkMarkovKernel (A i) (b i) (strohmerVershyninPMF (A i) hA)) ^ τ else Kernel.id := by rfl

/-- Every component of `clientSVRKKernels` is a Markov kernel. -/
instance isMarkovKernel_clientSVRKKernels {M n : ℕ} {m : Fin M → ℕ}
    (A : (i : Fin M) → Matrix (Fin (m i)) (Fin n) ℝ) (b : (i : Fin M) → Fin (m i) → ℝ)
    (τ : ℕ) (i : Fin M) : IsMarkovKernel (clientSVRKKernels A b τ i) := by
  classical
  dsimp only [clientSVRKKernels]
  split_ifs with hA
  · exact isMarkovKernel_pow (rkMarkovKernel (A i) (b i) (strohmerVershyninPMF (A i) hA)) τ
  · infer_instance

/-- When `A i ≠ 0`, `clientSVRKKernels A b τ i` equals the `τ`-step Strohmer–Vershynin RK
kernel. -/
theorem clientSVRKKernels_of_ne_zero {M n : ℕ} {m : Fin M → ℕ}
    (A : (i : Fin M) → Matrix (Fin (m i)) (Fin n) ℝ) (b : (i : Fin M) → Fin (m i) → ℝ)
    (τ : ℕ) {i : Fin M} (hA : A i ≠ 0) :
    clientSVRKKernels A b τ i =
      (rkMarkovKernel (A i) (b i) (strohmerVershyninPMF (A i) hA)) ^ τ := by
  classical
  dsimp only [clientSVRKKernels]
  exact dite_eq_left hA

/-- Exact `τ = ∞` local client kernel family performing orthogonal projection onto `C i`. -/
def exactProjKernels {M n : ℕ} (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n))) (i : Fin M) :
    Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
  Kernel.deterministic (fun x ↦ (C i).starProjection x) (C i).starProjection.continuous.measurable

/-- Definitional expansion of `FedKaczmarz.exactProjKernels`. -/
theorem exactProjKernels_def {M n : ℕ}
    (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n))) (i : Fin M) :
    exactProjKernels C i =
      Kernel.deterministic (fun x ↦ (C i).starProjection x)
        (C i).starProjection.continuous.measurable := by rfl

/-- Every component of `exactProjKernels C` is a Markov kernel. -/
instance isMarkovKernel_exactProjKernels {M n : ℕ}
    (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n))) (i : Fin M) :
    IsMarkovKernel (exactProjKernels C i) := by
  dsimp only [exactProjKernels]
  infer_instance

/-- Active-filter convex-average inequality: skipping zero-delta rows `y i = x` in a nonempty
subset `S` never increases the uniform average squared norm provided `‖y i‖^2 ≤ ‖x‖^2` on `S`. -/
theorem activeDelta_sq_avg_le {M n : ℕ} {S : Finset (Fin M)} (hS : S.Nonempty)
    {x : EuclideanSpace ℝ (Fin n)} {y : Fin M → EuclideanSpace ℝ (Fin n)}
    (hy : ∀ i ∈ S, ‖y i‖ ^ 2 ≤ ‖x‖ ^ 2) :
    (if (activeDeltaSet S x y).Nonempty then
      ((activeDeltaSet S x y).card : ℝ)⁻¹ * ∑ i ∈ activeDeltaSet S x y, ‖y i‖ ^ 2
    else ‖x‖ ^ 2) ≤ (S.card : ℝ)⁻¹ * ∑ i ∈ S, ‖y i‖ ^ 2 := by
  classical
  have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hS)
  by_cases hact : (activeDeltaSet S x y).Nonempty
  · rw [ite_eq_left hact]
    have hact_pos : (0 : ℝ) < (activeDeltaSet S x y).card :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr hact)
    set A : ℝ := ((activeDeltaSet S x y).card : ℝ)⁻¹ * ∑ i ∈ activeDeltaSet S x y, ‖y i‖ ^ 2
    have hA_le : A ≤ ‖x‖ ^ 2 := by
      rw [inv_mul_le_iff₀ hact_pos]
      exact (Finset.sum_le_sum fun i hi ↦ hy i (activeDeltaSet_subset S x y hi)).trans_eq
        (by simp)
    have hsplit : ∑ i ∈ S, ‖y i‖ ^ 2 =
        ∑ i ∈ activeDeltaSet S x y, ‖y i‖ ^ 2 + ∑ i ∈ S \ activeDeltaSet S x y, ‖y i‖ ^ 2 := by
      have hdisj : Disjoint (activeDeltaSet S x y) (S \ activeDeltaSet S x y) :=
        disjoint_sdiff_self_right
      rw [← Finset.sum_union hdisj, Finset.union_sdiff_of_subset (activeDeltaSet_subset S x y)]
    have hrem : ∑ i ∈ S \ activeDeltaSet S x y, ‖y i‖ ^ 2 =
        ((S \ activeDeltaSet S x y).card : ℝ) * ‖x‖ ^ 2 := by
      have hcongr : ∑ i ∈ S \ activeDeltaSet S x y, ‖y i‖ ^ 2 =
          ∑ _i ∈ S \ activeDeltaSet S x y, ‖x‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        obtain ⟨hiS, hnot⟩ := Finset.mem_sdiff.mp hi
        have heq : y i = x := by
          by_contra hne
          exact hnot (mem_activeDeltaSet_iff.mpr ⟨hiS, hne⟩)
        rw [heq]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    have hcard : (activeDeltaSet S x y).card + (S \ activeDeltaSet S x y).card = S.card := by
      have h := Finset.card_sdiff_add_card_eq_card (activeDeltaSet_subset S x y)
      omega
    have hsum_act : ∑ i ∈ activeDeltaSet S x y, ‖y i‖ ^ 2 =
        ((activeDeltaSet S x y).card : ℝ) * A := by
      dsimp only [A]
      rw [← mul_assoc, mul_inv_cancel₀ hact_pos.ne', one_mul]
    have hmul : (S.card : ℝ) * A ≤ ∑ i ∈ S, ‖y i‖ ^ 2 := by
      rw [hsplit, hrem, hsum_act, ← hcard, Nat.cast_add, add_mul]
      linarith [mul_le_mul_of_nonneg_left hA_le
        (Nat.cast_nonneg ((S \ activeDeltaSet S x y).card) : (0 : ℝ) ≤ _)]
    exact (le_inv_mul_iff₀ hS_pos).mpr hmul
  · rw [ite_eq_right hact]
    have hcongr : ∑ i ∈ S, ‖y i‖ ^ 2 = ∑ _i ∈ S, ‖x‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have heq : y i = x := by
        by_contra hne
        exact hact ⟨i, mem_activeDeltaSet_iff.mpr ⟨hi, hne⟩⟩
      rw [heq]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hS_pos.ne', one_mul]

/-- Almost-everywhere property transfer across `FedKaczmarz.stateWeightedDiracKernel`. -/
theorem ae_stateWeightedDiracKernel {α E : Type*} [MeasurableSpace E] [Finite α]
    {w : α → E → ℝ} (hw : ∀ a : α, Measurable (w a))
    (step : α → E → E) (hstep : ∀ a : α, Measurable (step a))
    {P : E → Prop} (hP : MeasurableSet {y | P y}) (x : E)
    (hPx : ∀ a : α, 0 < w a x → P (step a x)) :
    ∀ᵐ y ∂(stateWeightedDiracKernel w hw step hstep x), P y := by
  have : Fintype α := Fintype.ofFinite α
  rw [stateWeightedDiracKernel_apply, ae_finsetSum_measure_iff]
  intro a _
  by_cases ha : 0 < w a x
  · have hPc : MeasurableSet {y : E | ¬ P y} := hP.compl
    rw [ae_iff, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hPc,
      Set.indicator_of_notMem (by simp [hPx a ha]), mul_zero]
  · simp [ENNReal.ofReal_of_nonpos (not_lt.mp ha)]

private lemma fedRKInitKernel_apply {M n : ℕ} (μS : PMF (Finset (Fin M)))
    (κloc : (i : Fin M) → Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    [∀ i, IsMarkovKernel (κloc i)] (x : EuclideanSpace ℝ (Fin n)) :
    fedRKInitKernel μS κloc x =
      ((finsetPMFMeasure μS).prod (piKernel κloc x)).map
        (fun q ↦ (q.1, x, q.2, x)) := by
  let f₁ : Finset (Fin M) → Finset (Fin M) × EuclideanSpace ℝ (Fin n) := fun S ↦ (S, x)
  let f₂ : (Fin M → EuclideanSpace ℝ (Fin n)) →
      (Fin M → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) := fun y ↦ (y, x)
  have hf₁ : Measurable f₁ := measurable_id.prodMk measurable_const
  have hf₂ : Measurable f₂ := measurable_id.prodMk measurable_const
  have hf₁₂ : Measurable (Prod.map f₁ f₂) :=
    (hf₁.comp measurable_fst).prodMk (hf₂.comp measurable_snd)
  rw [fedRKInitKernel, Kernel.map_apply _ measurable_initPack, Kernel.prod_apply, Kernel.prod_apply,
    Kernel.prod_apply, Kernel.const_apply, Kernel.id_apply, Measure.prod_dirac, Measure.prod_dirac,
    Measure.map_prod_map (finsetPMFMeasure μS) (piKernel κloc x) hf₁ hf₂,
    Measure.map_map measurable_initPack hf₁₂]
  rfl

/-- Expectation formula against `FedKaczmarz.fedRKInitKernel`. -/
theorem integral_fedRKInitKernel {M n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (μS : PMF (Finset (Fin M)))
    (κloc : (i : Fin M) → Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    [∀ i, IsMarkovKernel (κloc i)] (x : EuclideanSpace ℝ (Fin n))
    {g : ServerState M n → F} (hg : Integrable g (fedRKInitKernel μS κloc x)) :
    ∫ st, g st ∂(fedRKInitKernel μS κloc x) =
      ∑ S : Finset (Fin M), (μS S).toReal • ∫ y, g (S, x, y, x) ∂(piKernel κloc x) := by
  have hm := measurable_serverInitPack (M := M) x
  rw [fedRKInitKernel_apply] at hg ⊢
  have hg' : Integrable (fun q : Finset (Fin M) × (Fin M → EuclideanSpace ℝ (Fin n)) ↦
      g (q.1, x, q.2, x)) ((finsetPMFMeasure μS).prod (piKernel κloc x)) :=
    (integrable_map_measure hg.aestronglyMeasurable hm.aemeasurable).mp hg
  rw [integral_map hm.aemeasurable hg.aestronglyMeasurable, integral_prod _ hg',
    integral_finsetPMFMeasure]

private lemma mem_of_ae_finsetPMFMeasure {M : ℕ} {μS : PMF (Finset (Fin M))}
    {P : Finset (Fin M) → Prop} (h : ∀ᵐ S ∂(finsetPMFMeasure μS), P S)
    {S : Finset (Fin M)} (hS : S ∈ μS.support) : P S := by
  by_contra hP
  have h0 : finsetPMFMeasure μS {S} = 0 :=
    measure_mono_null (Set.singleton_subset_iff.mpr hP) (ae_iff.mp h)
  have hpos : μS S ≤ finsetPMFMeasure μS {S} := by
    rw [finsetPMFMeasure, Measure.sum_apply _ (MeasurableSet.singleton S), tsum_fintype]
    exact (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ S)).trans_eq'
      (by simp [Measure.dirac_apply'])
  have hne : μS S ≠ 0 := (PMF.mem_support_iff μS S).mp hS
  exact hne (le_antisymm (hpos.trans_eq h0) zero_le)

/-- Almost-everywhere property transfer across one FedRK round (`τ_g = 1`): if a measurable
predicate `P` holds at `x` and a.e. under every local kernel `κloc i x`, then it holds a.e.
under `fedRKKernel μS κloc 1 x`. -/
theorem ae_fedRKKernel_one {M n : ℕ} (μS : PMF (Finset (Fin M)))
    (κloc : (i : Fin M) → Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    [∀ i, IsMarkovKernel (κloc i)] {P : EuclideanSpace ℝ (Fin n) → Prop}
    (hP : MeasurableSet {w | P w}) (x : EuclideanSpace ℝ (Fin n)) (hPx : P x)
    (hPκ : ∀ i : Fin M, ∀ᵐ z ∂(κloc i x), P z) :
    ∀ᵐ w ∂(fedRKKernel μS κloc 1 x), P w := by
  have hst_P : MeasurableSet {st : ServerState M n | P st.2.2.2} := measurable_serverProj hP
  rw [fedRKKernel, pow_one, Kernel.map_apply _ measurable_serverProj,
    ae_map_iff measurable_serverProj.aemeasurable hP, Kernel.ae_comp_iff hst_P]
  have hm_init := measurable_serverInitPack (M := M) x
  have hinit_all : ∀ᵐ st ∂(fedRKInitKernel μS κloc x),
      st.2.1 = x ∧ st.2.2.2 = x ∧ ∀ i : Fin M, P (st.2.2.1 i) := by
    have hae_pi : ∀ᵐ y ∂(piKernel κloc x), ∀ i : Fin M, P (y i) := ae_piKernel κloc x hPκ
    have hae_prod : ∀ᵐ q : Finset (Fin M) × (Fin M → EuclideanSpace ℝ (Fin n))
        ∂((finsetPMFMeasure μS).prod (piKernel κloc x)), ∀ i : Fin M, P (q.2 i) :=
      Measure.quasiMeasurePreserving_snd.ae hae_pi
    rw [fedRKInitKernel_apply, ae_map_iff hm_init.aemeasurable]
    · filter_upwards [hae_prod] with q hq
      exact ⟨rfl, rfl, hq⟩
    · have hmeas_pi : ∀ i : Fin M,
          MeasurableSet {st : ServerState M n | P (st.2.2.1 i)} := fun i ↦
        ((measurable_pi_apply i).comp measurable_serverY) hP
      have hmeas_int :=
        (measurable_serverX (isClosed_singleton (x := x)).measurableSet).inter
          ((measurable_serverProj (isClosed_singleton (x := x)).measurableSet).inter
            (MeasurableSet.iInter hmeas_pi))
      convert hmeas_int using 1
      ext st
      simp
  filter_upwards [hinit_all] with st ⟨hst_x, hst_z, hst_y⟩
  refine ae_stateWeightedDiracKernel measurable_serverStateWeight serverStateStep
    measurable_serverStateStep hst_P st fun a _ ↦ ?_
  cases a with
  | none => simpa [serverStateStep, hst_z] using hPx
  | some i =>
    change P (serverRKStep st.2.1 st.2.2.1 i st.2.2.2)
    rw [hst_x, hst_z, serverRKStep_self]
    exact hst_y i

/-- One-round (`τ_g = 1`) a.e. norm nonexpansiveness of FedRK when every local kernel satisfies
`‖z‖ ≤ ‖x‖` a.e. -/
theorem ae_norm_le_fedRKKernel_one {M n : ℕ} (μS : PMF (Finset (Fin M)))
    (κloc : (i : Fin M) → Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    [∀ i, IsMarkovKernel (κloc i)] (x : EuclideanSpace ℝ (Fin n))
    (hκ : ∀ i : Fin M, ∀ᵐ z ∂(κloc i x), ‖z‖ ≤ ‖x‖) :
    ∀ᵐ w ∂(fedRKKernel μS κloc 1 x), ‖w‖ ≤ ‖x‖ :=
  ae_fedRKKernel_one μS κloc
    (isClosed_le continuous_norm continuous_const).measurableSet x le_rfl hκ

/-- Integrability of `w ↦ ‖w‖^2` under `fedRKKernel μS κloc 1 x` whenever local kernels satisfy
`‖z‖ ≤ ‖x‖` a.e. -/
theorem integrable_fedRKKernel_one_norm_sq {M n : ℕ} (μS : PMF (Finset (Fin M)))
    (κloc : (i : Fin M) → Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    [∀ i, IsMarkovKernel (κloc i)] (x : EuclideanSpace ℝ (Fin n))
    (hκ : ∀ i : Fin M, ∀ᵐ z ∂(κloc i x), ‖z‖ ≤ ‖x‖) :
    Integrable (fun w : EuclideanSpace ℝ (Fin n) ↦ ‖w‖ ^ 2) (fedRKKernel μS κloc 1 x) := by
  refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) (‖x‖ ^ 2) ?_
  filter_upwards [ae_norm_le_fedRKKernel_one μS κloc x hκ] with w hw
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) hw 2

/-- Exact one-step expectation formula for `fedRKKernel` at `τ_g = 1` over arbitrary integrable
observables `f : EuclideanSpace ℝ (Fin n) → F`. -/
theorem integral_fedRKKernel_one {M n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (μS : PMF (Finset (Fin M)))
    (κloc : (i : Fin M) → Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    [∀ i, IsMarkovKernel (κloc i)] {f : EuclideanSpace ℝ (Fin n) → F}
    (x : EuclideanSpace ℝ (Fin n)) (hf : Integrable f (fedRKKernel μS κloc 1 x)) :
    ∫ w, f w ∂(fedRKKernel μS κloc 1 x) =
      ∑ S : Finset (Fin M), (μS S).toReal •
        ∫ y, (if (activeDeltaSet S x y).Nonempty then
            ((activeDeltaSet S x y).card : ℝ)⁻¹ • ∑ i ∈ activeDeltaSet S x y, f (y i)
          else f x) ∂(piKernel κloc x) := by
  have hmap_eq : fedRKKernel μS κloc 1 x =
      ((serverStepKernel M n ∘ₖ fedRKInitKernel μS κloc) x).map (fun st ↦ st.2.2.2) := by
    rw [fedRKKernel, pow_one, Kernel.map_apply _ measurable_serverProj]
  rw [hmap_eq] at hf ⊢
  have hf_comp : Integrable (fun st : ServerState M n ↦ f st.2.2.2)
      ((serverStepKernel M n ∘ₖ fedRKInitKernel μS κloc) x) :=
    (integrable_map_measure hf.aestronglyMeasurable measurable_serverProj.aemeasurable).mp hf
  rw [integral_map measurable_serverProj.aemeasurable hf.aestronglyMeasurable,
    ProbabilityTheory.Kernel.integral_comp hf_comp,
    integral_fedRKInitKernel μS κloc x hf_comp.integral_comp]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  congr 1
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [integral_serverStepKernel]
  dsimp only
  split_ifs with hact
  · congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [serverRKStep_self]
  · rfl

/-- Almost-everywhere norm nonexpansiveness of the homogeneous Strohmer–Vershynin local client
kernels `clientSVRKKernels A 0 τ i`. -/
theorem ae_norm_le_clientSVRKKernels {M n : ℕ} {m : Fin M → ℕ}
    (A : (i : Fin M) → Matrix (Fin (m i)) (Fin n) ℝ) (τ : ℕ) (i : Fin M)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∀ᵐ z ∂(clientSVRKKernels A 0 τ i x), ‖z‖ ≤ ‖x‖ := by
  classical
  dsimp only [clientSVRKKernels]
  split_ifs with hA
  · have hx₀ : (0 : EuclideanSpace ℝ (Fin n)) ∈ clientAffineSet (A i) 0 := by
      simp [WithLp.toLp_zero]
    simpa only [sub_zero, Pi.zero_apply] using
      rkMarkovKernel_pow_ae_norm_sub_le (A i) 0 (strohmerVershyninPMF (A i) hA) hx₀ x τ
  · have hmeas : MeasurableSet {z : EuclideanSpace ℝ (Fin n) | ‖z‖ ≤ ‖x‖} :=
      (isClosed_le continuous_norm continuous_const).measurableSet
    rw [Kernel.id_apply, ae_dirac_iff hmeas]

open scoped Matrix.Norms.Frobenius in
/-- One-round (`τ_g = 1`) expected squared-norm contraction bound for FedRK with `τ ≥ 1`
local Strohmer–Vershynin RK steps at each client. -/
theorem integral_fedRKKernel_one_norm_sq_le {M n : ℕ} {m : Fin M → ℕ}
    (A : (i : Fin M) → Matrix (Fin (m i)) (Fin n) ℝ)
    (hA_ne : ∀ i : Fin M, A i ≠ 0) (μS : PMF (Finset (Fin M)))
    (hμS_ne : ∀ S ∈ μS.support, S.Nonempty) {τ : ℕ} (hτ : 1 ≤ τ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∫ w, ‖w‖ ^ 2 ∂(fedRKKernel μS (clientSVRKKernels A 0 τ) 1 x) ≤
      ∑ S : Finset (Fin M), (μS S).toReal *
        ((S.card : ℝ)⁻¹ * ∑ i ∈ S,
          (‖x‖ ^ 2 - ‖(A i).toEuclideanLin x‖ ^ 2 / ‖A i‖ ^ 2)) := by
  let κloc := clientSVRKKernels A 0 τ
  have h_ae : ∀ i : Fin M, ∀ᵐ z ∂(κloc i x), ‖z‖ ≤ ‖x‖ :=
    fun i ↦ ae_norm_le_clientSVRKKernels A τ i x
  have hint : Integrable (fun w : EuclideanSpace ℝ (Fin n) ↦ ‖w‖ ^ 2)
      (fedRKKernel μS κloc 1 x) :=
    integrable_fedRKKernel_one_norm_sq μS κloc x h_ae
  rw [integral_fedRKKernel_one μS κloc x hint]
  refine Finset.sum_le_sum fun S _ ↦ ?_
  by_cases hS_supp : S ∈ μS.support
  · have hS_ne : S.Nonempty := hμS_ne S hS_supp
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    have hf_comp : Integrable (fun st : ServerState M n ↦ ‖st.2.2.2‖ ^ 2)
        ((serverStepKernel M n ∘ₖ fedRKInitKernel μS κloc) x) := by
      have hint' := hint
      rw [fedRKKernel, pow_one, Kernel.map_apply _ measurable_serverProj] at hint'
      exact (integrable_map_measure hint'.aestronglyMeasurable
        measurable_serverProj.aemeasurable).mp hint'
    have hg_init := hf_comp.integral_comp
    rw [fedRKInitKernel_apply] at hg_init
    have hg_prod : Integrable (fun q : Finset (Fin M) × (Fin M → EuclideanSpace ℝ (Fin n)) ↦
        ∫ st', ‖st'.2.2.2‖ ^ 2 ∂(serverStepKernel M n (q.1, x, q.2, x)))
        ((finsetPMFMeasure μS).prod (piKernel κloc x)) :=
      (integrable_map_measure hg_init.aestronglyMeasurable
        (measurable_serverInitPack x).aemeasurable).mp hg_init
    have h_int_lhs : Integrable (fun y : Fin M → EuclideanSpace ℝ (Fin n) ↦
        if (activeDeltaSet S x y).Nonempty then
          ((activeDeltaSet S x y).card : ℝ)⁻¹ * ∑ i ∈ activeDeltaSet S x y, ‖y i‖ ^ 2
        else ‖x‖ ^ 2) (piKernel κloc x) := by
      have h_int_step := mem_of_ae_finsetPMFMeasure hg_prod.prod_right_ae hS_supp
      refine h_int_step.congr (ae_of_all _ fun y ↦ ?_)
      dsimp only
      rw [integral_serverStepKernel]
      dsimp only
      split_ifs with hact
      · rw [smul_eq_mul]
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ by rw [serverRKStep_self]
      · rfl
    have h_int_coord : ∀ i : Fin M, Integrable (fun y : Fin M → EuclideanSpace ℝ (Fin n) ↦
        ‖y i‖ ^ 2) (piKernel κloc x) := fun i ↦ by
      refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) (‖x‖ ^ 2) ?_
      filter_upwards [ae_piKernel κloc x h_ae] with y hy
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hy i) 2
    have h_int_rhs : Integrable (fun y : Fin M → EuclideanSpace ℝ (Fin n) ↦
        (S.card : ℝ)⁻¹ * ∑ i ∈ S, ‖y i‖ ^ 2) (piKernel κloc x) :=
      (integrable_finsetSum S fun i _ ↦ h_int_coord i).const_mul _
    have hae_le : ∀ᵐ y ∂(piKernel κloc x),
        (if (activeDeltaSet S x y).Nonempty then
          ((activeDeltaSet S x y).card : ℝ)⁻¹ * ∑ i ∈ activeDeltaSet S x y, ‖y i‖ ^ 2
        else ‖x‖ ^ 2) ≤ (S.card : ℝ)⁻¹ * ∑ i ∈ S, ‖y i‖ ^ 2 := by
      filter_upwards [ae_piKernel κloc x h_ae] with y hy
      refine activeDelta_sq_avg_le hS_ne fun i _ ↦ ?_
      exact pow_le_pow_left₀ (norm_nonneg _) (hy i) 2
    calc ∫ y, (if (activeDeltaSet S x y).Nonempty then
            ((activeDeltaSet S x y).card : ℝ)⁻¹ • ∑ i ∈ activeDeltaSet S x y, ‖y i‖ ^ 2
          else ‖x‖ ^ 2) ∂(piKernel κloc x)
        ≤ ∫ y, (S.card : ℝ)⁻¹ * ∑ i ∈ S, ‖y i‖ ^ 2 ∂(piKernel κloc x) := by
          simpa only [smul_eq_mul] using integral_mono_ae h_int_lhs h_int_rhs hae_le
      _ = (S.card : ℝ)⁻¹ * ∑ i ∈ S, ∫ y, ‖y i‖ ^ 2 ∂(piKernel κloc x) := by
          rw [integral_const_mul, integral_finsetSum S fun i _ ↦ h_int_coord i]
      _ = (S.card : ℝ)⁻¹ * ∑ i ∈ S, ∫ z, ‖z‖ ^ 2 ∂(κloc i x) := by
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact integral_piKernel_eval (F := ℝ) κloc i x
            (f := fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2)
            (Continuous.aestronglyMeasurable (by fun_prop))
      _ ≤ (S.card : ℝ)⁻¹ * ∑ i ∈ S, (‖x‖ ^ 2 - ‖(A i).toEuclideanLin x‖ ^ 2 / ‖A i‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
            (inv_nonneg.mpr (Nat.cast_nonneg _))
          rw [show κloc i =
            (rkMarkovKernel (A i) 0 (strohmerVershyninPMF (A i) (hA_ne i))) ^ τ from
            clientSVRKKernels_of_ne_zero A 0 τ (hA_ne i)]
          exact integral_rkMarkovKernel_strohmerVershynin_pow_norm_sq_zero (hA_ne i) x hτ
  · have hzero : μS S = 0 := by
      by_contra hne
      exact hS_supp ((PMF.mem_support_iff μS S).mpr hne)
    simp [hzero]

private lemma measurableSet_exactProjInv {M n : ℕ} (st : ServerState M n) :
    MeasurableSet {q : ServerState M n |
      q.2.1 = st.2.1 ∧ q.2.2.1 = st.2.2.1 ∧ ‖q.2.2.2‖ ≤ ‖st.2.2.2‖} :=
  (measurable_serverX (isClosed_singleton (x := st.2.1)).measurableSet).inter
    ((measurable_serverY (isClosed_singleton (x := st.2.2.1)).measurableSet).inter
      (measurable_serverProj (isClosed_le continuous_norm continuous_const).measurableSet))

private lemma piKernel_exactProjKernels_apply {M n : ℕ}
    (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    piKernel (exactProjKernels C) x = Measure.dirac (fun i ↦ (C i).starProjection x) := by
  have heq : exactProjKernels C =
      fun i ↦ Kernel.deterministic (fun z ↦ (C i).starProjection z)
        (C i).starProjection.continuous.measurable := rfl
  rw [heq, piKernel_deterministic, Kernel.deterministic_apply]

private lemma ae_exactProj_step {M n : ℕ}
    (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n))) (st : ServerState M n)
    (hst : st.2.2.1 = fun i ↦ (C i).starProjection st.2.1) :
    ∀ᵐ st' ∂(serverStepKernel M n st),
      st'.2.1 = st.2.1 ∧ st'.2.2.1 = st.2.2.1 ∧ ‖st'.2.2.2‖ ≤ ‖st.2.2.2‖ := by
  refine ae_stateWeightedDiracKernel measurable_serverStateWeight serverStateStep
    measurable_serverStateStep (measurableSet_exactProjInv st) st fun a _ ↦ ?_
  cases a with
  | none => exact ⟨rfl, rfl, le_rfl⟩
  | some i =>
    refine ⟨rfl, rfl, ?_⟩
    change ‖serverRKStep st.2.1 st.2.2.1 i st.2.2.2‖ ≤ ‖st.2.2.2‖
    rw [serverRKStep_starProjection C st.2.2.1 st.2.1 i (congrFun hst i) st.2.2.2]
    exact norm_orthHyperplaneProj_le _ _

/-- Multi-step invariant under `(serverStepKernel M n) ^ k` from an exact-projection state:
`st'.2.1 = st.2.1`, `st'.2.2.1 = st.2.2.1`, and `‖st'.2.2.2‖ ≤ ‖st.2.2.2‖` almost surely. -/
theorem serverStepKernel_pow_ae_exactProj {M n : ℕ}
    (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n))) (k : ℕ) (st : ServerState M n)
    (hst : st.2.2.1 = fun i ↦ (C i).starProjection st.2.1) :
    ∀ᵐ st' ∂((serverStepKernel M n ^ k) st),
      st'.2.1 = st.2.1 ∧ st'.2.2.1 = st.2.2.1 ∧ ‖st'.2.2.2‖ ≤ ‖st.2.2.2‖ := by
  induction k generalizing st with
  | zero =>
    rw [pow_zero]
    change ∀ᵐ st' ∂(Kernel.id st),
      st'.2.1 = st.2.1 ∧ st'.2.2.1 = st.2.2.1 ∧ ‖st'.2.2.2‖ ≤ ‖st.2.2.2‖
    rw [Kernel.id_apply, ae_dirac_iff (measurableSet_exactProjInv st)]
    exact ⟨rfl, rfl, le_rfl⟩
  | succ k ih =>
    rw [show k + 1 = 1 + k from Nat.add_comm k 1, Kernel.pow_add, pow_one,
      Kernel.ae_comp_iff (measurableSet_exactProjInv st)]
    filter_upwards [ih st hst] with st₁ ⟨hx₁, hy₁, hnorm₁⟩
    have hst₁ : st₁.2.2.1 = fun i ↦ (C i).starProjection st₁.2.1 := by
      rw [hy₁, hx₁, hst]
    filter_upwards [ae_exactProj_step C st₁ hst₁] with st₂ ⟨hx₂, hy₂, hnorm₂⟩
    exact ⟨hx₂.trans hx₁, hy₂.trans hy₁, hnorm₂.trans hnorm₁⟩

private lemma ae_fedRKInitKernel_exactProj {M n : ℕ} (μS : PMF (Finset (Fin M)))
    (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    ∀ᵐ st ∂(fedRKInitKernel μS (exactProjKernels C) x),
      st.2.1 = x ∧ st.2.2.1 = (fun i ↦ (C i).starProjection x) ∧ st.2.2.2 = x := by
  let px : Fin M → EuclideanSpace ℝ (Fin n) := fun i ↦ (C i).starProjection x
  have hmeas : MeasurableSet
      {st : ServerState M n | st.2.1 = x ∧ st.2.2.1 = px ∧ st.2.2.2 = x} :=
    (measurable_serverX (isClosed_singleton (x := x)).measurableSet).inter
      ((measurable_serverY (isClosed_singleton (x := px)).measurableSet).inter
        (measurable_serverProj (isClosed_singleton (x := x)).measurableSet))
  rw [fedRKInitKernel_apply, piKernel_exactProjKernels_apply, Measure.prod_dirac,
    Measure.map_map (measurable_serverInitPack x) measurable_prodMk_right,
    ae_map_iff ((measurable_serverInitPack x).comp measurable_prodMk_right).aemeasurable hmeas]
  exact ae_of_all _ fun _ ↦ ⟨rfl, rfl, rfl⟩

/-- Pointwise a.e. nonexpansiveness `‖w‖ ≤ ‖x‖` of `fedRKKernel μS (exactProjKernels C) τ_g x`
for every global iteration count `τ_g : ℕ`. -/
theorem ae_norm_le_fedRKKernel_exactProj {M n : ℕ}
    (μS : PMF (Finset (Fin M))) (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (τ_g : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ∀ᵐ w ∂(fedRKKernel μS (exactProjKernels C) τ_g x), ‖w‖ ≤ ‖x‖ := by
  have hP : MeasurableSet {w : EuclideanSpace ℝ (Fin n) | ‖w‖ ≤ ‖x‖} :=
    (isClosed_le continuous_norm continuous_const).measurableSet
  have hst_P : MeasurableSet {st : ServerState M n | ‖st.2.2.2‖ ≤ ‖x‖} := measurable_serverProj hP
  have hmk := isMarkovKernel_pow (serverStepKernel M n) τ_g
  rw [fedRKKernel, Kernel.map_apply _ measurable_serverProj,
    ae_map_iff measurable_serverProj.aemeasurable hP, Kernel.ae_comp_iff hst_P]
  filter_upwards [ae_fedRKInitKernel_exactProj μS C x] with st ⟨hx, hy, hz⟩
  filter_upwards [serverStepKernel_pow_ae_exactProj C τ_g st (by rw [hy, hx])] with st' hst'
  simpa [hz] using hst'.2.2

/-- Exact projection along residual `x - P_{C s} x` recovers `P_{C s} x`. -/
theorem orthHyperplaneProj_subspaceResidual_self {n : ℕ}
    (C : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    orthHyperplaneProj (subspaceResidual C x) x = C.starProjection x := by
  by_cases hx : x ∈ C
  · rw [(subspaceResidual_eq_zero_iff).mpr hx, orthHyperplaneProj_zero,
      Submodule.starProjection_eq_self_iff.mpr hx]
  · have hnorm : ‖subspaceResidual C x‖ ^ 2 ≠ 0 :=
      pow_ne_zero 2 (norm_ne_zero_iff.mpr ((subspaceResidual_eq_zero_iff).not.mpr hx))
    rw [orthHyperplaneProj_def, inner_subspaceResidual_self, div_self hnorm, one_smul,
      subspaceResidual_def]
    abel

/-- Exact one-round (`τ_g = 1`) vector expectation formula for FedRK with exact local projections
`exactProjKernels C`, summed uniformly over `activeClientSet C S x` (returning `x` when empty). -/
theorem fedRKKernel_exactProj_one_integral {M n : ℕ} (μS : PMF (Finset (Fin M)))
    (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    ∫ w, w ∂(fedRKKernel μS (exactProjKernels C) 1 x) =
      ∑ S : Finset (Fin M), (μS S).toReal •
        if (activeClientSet C S x).Nonempty then
          ((activeClientSet C S x).card : ℝ)⁻¹ •
            ∑ s ∈ activeClientSet C S x, orthHyperplaneProj (subspaceResidual (C s) x) x
        else x := by
  have hint : Integrable (fun w : EuclideanSpace ℝ (Fin n) ↦ w)
      (fedRKKernel μS (exactProjKernels C) 1 x) :=
    Integrable.of_bound (Continuous.aestronglyMeasurable continuous_id) ‖x‖
      (ae_norm_le_fedRKKernel_exactProj μS C 1 x)
  rw [integral_fedRKKernel_one μS (exactProjKernels C) x hint]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  congr 1
  rw [piKernel_exactProjKernels_apply, integral_dirac, activeDeltaSet_starProjection_eq]
  split_ifs with hact
  · congr 1
    exact Finset.sum_congr rfl fun s _ ↦ (orthHyperplaneProj_subspaceResidual_self (C s) x).symm
  · rfl

private lemma integrable_fedRKKernel_exactProj_norm_sq {M n : ℕ} (μS : PMF (Finset (Fin M)))
    (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n))) (τ_g : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun w : EuclideanSpace ℝ (Fin n) ↦ ‖w‖ ^ 2)
      (fedRKKernel μS (exactProjKernels C) τ_g x) := by
  refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) (‖x‖ ^ 2) ?_
  filter_upwards [ae_norm_le_fedRKKernel_exactProj μS C τ_g x] with w hw
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) hw 2

/-- Exact one-round (`τ_g = 1`) expected squared norm identity matching `fedRKSubsetDecay` for
FedRK at `τ = ∞`. -/
theorem fedRKKernel_exactProj_one_norm_sq {M n : ℕ} (μS : PMF (Finset (Fin M)))
    (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    ∫ w, ‖w‖ ^ 2 ∂(fedRKKernel μS (exactProjKernels C) 1 x) =
      ∑ S : Finset (Fin M), (μS S).toReal * fedRKSubsetDecay C S x x := by
  rw [integral_fedRKKernel_one μS (exactProjKernels C) x
    (integrable_fedRKKernel_exactProj_norm_sq μS C 1 x)]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [smul_eq_mul]; congr 1
  rw [piKernel_exactProjKernels_apply, integral_dirac, activeDeltaSet_starProjection_eq]
  by_cases hact : (activeClientSet C S x).Nonempty
  · rw [ite_eq_left hact, fedRKSubsetDecay_of_nonempty C hact, fedRKAvg_def, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [uniformFinsetPMF_toReal_of_mem hact hs, orthHyperplaneProj_subspaceResidual_self]
  · rw [ite_eq_right hact, fedRKSubsetDecay_of_not_nonempty C hact]

/-- For every `1 ≤ τ_g`, running `τ_g` global server steps at `τ = ∞` achieves expected squared
norm at most the `τ_g = 1` value `∑ S, (μS S).toReal * fedRKSubsetDecay C S x x`. -/
theorem fedRKKernel_exactProj_pow_norm_sq_le {M n : ℕ} (μS : PMF (Finset (Fin M)))
    (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n))) {τ_g : ℕ} (hτg : 1 ≤ τ_g)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∫ w, ‖w‖ ^ 2 ∂(fedRKKernel μS (exactProjKernels C) τ_g x) ≤
      ∑ S : Finset (Fin M), (μS S).toReal * fedRKSubsetDecay C S x x := by
  rw [← fedRKKernel_exactProj_one_norm_sq μS C x]
  have hmk := isMarkovKernel_pow (serverStepKernel M n) τ_g
  have hmk1 := isMarkovKernel_pow (serverStepKernel M n) (τ_g - 1)
  have hint_t := integrable_fedRKKernel_exactProj_norm_sq μS C τ_g x
  have hint_1 := integrable_fedRKKernel_exactProj_norm_sq μS C 1 x
  simp only [fedRKKernel, Kernel.map_apply _ measurable_serverProj] at hint_t hint_1 ⊢
  have hf_t := (integrable_map_measure hint_t.aestronglyMeasurable
    measurable_serverProj.aemeasurable).mp hint_t
  have hf_1 := (integrable_map_measure hint_1.aestronglyMeasurable
    measurable_serverProj.aemeasurable).mp hint_1
  rw [integral_map measurable_serverProj.aemeasurable hint_t.aestronglyMeasurable,
    integral_map measurable_serverProj.aemeasurable hint_1.aestronglyMeasurable]
  have hdecomp : serverStepKernel M n ^ τ_g =
      (serverStepKernel M n ^ (τ_g - 1)) ∘ₖ serverStepKernel M n := by
    conv_lhs => rw [← Nat.sub_add_cancel hτg, Kernel.pow_add, pow_one]
  have hf_t' : Integrable (fun st : ServerState M n ↦ ‖st.2.2.2‖ ^ 2)
      (((serverStepKernel M n ^ (τ_g - 1)) ∘ₖ
        (serverStepKernel M n ∘ₖ fedRKInitKernel μS (exactProjKernels C))) x) := by
    rw [← Kernel.comp_assoc, ← hdecomp]; exact hf_t
  rw [hdecomp, Kernel.comp_assoc, Kernel.integral_comp hf_t']
  rw [pow_one] at hf_1 ⊢
  refine integral_mono_ae hf_t'.integral_comp hf_1 ?_
  have hmeas_eq : MeasurableSet {st : ServerState M n |
      st.2.2.1 = fun i ↦ (C i).starProjection st.2.1} := by
    rw [show {st : ServerState M n | st.2.2.1 = fun i ↦ (C i).starProjection st.2.1} =
        ⋂ i : Fin M, {st : ServerState M n | st.2.2.1 i - (C i).starProjection st.2.1 = 0} from by
      ext st; simp [funext_iff, sub_eq_zero]]
    refine MeasurableSet.iInter fun i ↦ (((measurable_pi_apply i).comp measurable_serverY).sub
      ((C i).starProjection.continuous.measurable.comp measurable_serverX))
      (isClosed_singleton (x := 0)).measurableSet
  have hae_step1 : ∀ᵐ st₁ ∂((serverStepKernel M n ∘ₖ fedRKInitKernel μS (exactProjKernels C)) x),
      st₁.2.2.1 = fun i ↦ (C i).starProjection st₁.2.1 := by
    rw [Kernel.ae_comp_iff hmeas_eq]
    filter_upwards [ae_fedRKInitKernel_exactProj μS C x] with st ⟨hx, hy, _⟩
    have hst : st.2.2.1 = fun i ↦ (C i).starProjection st.2.1 := by rw [hy, hx]
    filter_upwards [ae_exactProj_step C st hst] with st₁ hst₁
    rw [hst₁.2.1, hst₁.1, hst]
  filter_upwards [hf_t'.ae_of_comp, hae_step1] with st₁ hint_st₁ hst₁
  calc ∫ st₂, ‖st₂.2.2.2‖ ^ 2 ∂((serverStepKernel M n ^ (τ_g - 1)) st₁)
      ≤ ∫ _, ‖st₁.2.2.2‖ ^ 2 ∂((serverStepKernel M n ^ (τ_g - 1)) st₁) := by
        refine integral_mono_ae hint_st₁ (integrable_const _) ?_
        filter_upwards [serverStepKernel_pow_ae_exactProj C (τ_g - 1) st₁ hst₁] with st₂ hst₂
        exact pow_le_pow_left₀ (norm_nonneg _) hst₂.2.2 2
    _ = ‖st₁.2.2.2‖ ^ 2 := by simp

private def mapServerState {M d n : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (st : ServerState M d) :
    ServerState M n :=
  (st.1, f st.2.1, fun i ↦ f (st.2.2.1 i), f st.2.2.2)

private lemma measurable_mapServerState {M d n : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hf : Measurable f) :
    Measurable (mapServerState (M := M) f) :=
  measurable_fst.prodMk ((hf.comp measurable_serverX).prodMk
    ((measurable_pi_iff.mpr fun i ↦
      hf.comp ((measurable_pi_apply i).comp measurable_serverY)).prodMk
      (hf.comp measurable_serverProj)))

private lemma serverStepKernel_mapServerState {M d n : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hf_meas : Measurable f)
    (hf_inj : Function.Injective f)
    (hf_rk : ∀ (x : EuclideanSpace ℝ (Fin d)) (y : Fin M → EuclideanSpace ℝ (Fin d))
      (i : Fin M) (z : EuclideanSpace ℝ (Fin d)),
      serverRKStep (f x) (fun j ↦ f (y j)) i (f z) = f (serverRKStep x y i z))
    (st : ServerState M d) :
    serverStepKernel M n (mapServerState f st) =
      (serverStepKernel M d st).map (mapServerState f) := by
  have hact_eq : activeDeltaSet (mapServerState f st).1 (mapServerState f st).2.1
      (mapServerState f st).2.2.1 = activeDeltaSet st.1 st.2.1 st.2.2.1 := by
    ext j; simp [mapServerState, mem_activeDeltaSet_iff, hf_inj.ne_iff]
  have hw_eq : ∀ a : Option (Fin M),
      serverStateWeight a (mapServerState f st) = serverStateWeight a st := fun a ↦ by
    cases a with
    | none => simp [serverStateWeight, hact_eq]
    | some j => dsimp only [serverStateWeight]; rw [hact_eq]; simp [mapServerState, hf_inj.ne_iff]
  have hstep_eq : ∀ a : Option (Fin M),
      serverStateStep a (mapServerState f st) = mapServerState f (serverStateStep a st) := by
    intro a
    cases a with
    | none => rfl
    | some j =>
      exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (hf_rk st.2.1 st.2.2.1 j st.2.2.2)))
  simp_rw [serverStepKernel, stateWeightedDiracKernel_apply,
    Measure.map_finset_sum' (measurable_mapServerState hf_meas).aemeasurable]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [hw_eq a, hstep_eq a, Measure.map_smul _ (measurable_mapServerState hf_meas).aemeasurable,
    Measure.map_dirac' (measurable_mapServerState hf_meas)]

private lemma serverStepKernel_pow_mapServerState {M d n : ℕ} (k : ℕ)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hf_meas : Measurable f)
    (hf_inj : Function.Injective f)
    (hf_rk : ∀ (x : EuclideanSpace ℝ (Fin d)) (y : Fin M → EuclideanSpace ℝ (Fin d))
      (i : Fin M) (z : EuclideanSpace ℝ (Fin d)),
      serverRKStep (f x) (fun j ↦ f (y j)) i (f z) = f (serverRKStep x y i z))
    (st : ServerState M d) :
    (serverStepKernel M n ^ k) (mapServerState f st) =
      ((serverStepKernel M d ^ k) st).map (mapServerState f) := by
  induction k generalizing st with
  | zero =>
    change Kernel.id (mapServerState f st) = (Kernel.id st).map (mapServerState f)
    rw [Kernel.id_apply, Kernel.id_apply, Measure.map_dirac' (measurable_mapServerState hf_meas)]
  | succ k ih =>
    have hmk := isMarkovKernel_pow (serverStepKernel M d) k
    simp_rw [Kernel.pow_add, pow_one, Kernel.comp_apply]
    rw [serverStepKernel_mapServerState hf_meas hf_inj hf_rk,
      Measure.bind_map (measurable_mapServerState hf_meas).aemeasurable
        (serverStepKernel M n ^ k).measurable.aemeasurable,
      Measure.map_bind (serverStepKernel M d ^ k).measurable.aemeasurable
        (measurable_mapServerState hf_meas).aemeasurable]
    exact Measure.bind_congr_right (ae_of_all _ fun st₁ ↦ ih st₁)

private lemma fedRKKernel_exactProj_map_comm {M d n : ℕ} (μS : PMF (Finset (Fin M)))
    (C' : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n))) (τ_g : ℕ)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hf_meas : Measurable f)
    (hf_inj : Function.Injective f)
    (hf_rk : ∀ (x : EuclideanSpace ℝ (Fin d)) (y : Fin M → EuclideanSpace ℝ (Fin d))
      (i : Fin M) (z : EuclideanSpace ℝ (Fin d)),
      serverRKStep (f x) (fun j ↦ f (y j)) i (f z) = f (serverRKStep x y i z))
    (hf_proj : ∀ i x, (C i).starProjection (f x) = f ((C' i).starProjection x))
    (x : EuclideanSpace ℝ (Fin d)) :
    fedRKKernel μS (exactProjKernels C) τ_g (f x) =
      (fedRKKernel μS (exactProjKernels C') τ_g x).map f := by
  have hinit_map : fedRKInitKernel μS (exactProjKernels C) (f x) =
      (fedRKInitKernel μS (exactProjKernels C') x).map (mapServerState f) := by
    have hproj_eq : (fun i : Fin M ↦ (C i).starProjection (f x)) =
        fun i : Fin M ↦ f ((C' i).starProjection x) := funext fun i ↦ hf_proj i x
    rw [fedRKInitKernel_apply, fedRKInitKernel_apply, piKernel_exactProjKernels_apply,
      piKernel_exactProjKernels_apply, hproj_eq, Measure.prod_dirac, Measure.prod_dirac,
      Measure.map_map (measurable_serverInitPack (f x)) measurable_prodMk_right,
      Measure.map_map (measurable_mapServerState hf_meas) (measurable_serverInitPack x),
      Measure.map_map ((measurable_mapServerState hf_meas).comp (measurable_serverInitPack x))
        measurable_prodMk_right]
    rfl
  have hmk := isMarkovKernel_pow (serverStepKernel M d) τ_g
  have hbind : ((fun a ↦ (serverStepKernel M n ^ τ_g) (mapServerState f a)) ∘ₘ
      fedRKInitKernel μS (exactProjKernels C') x) =
      ((serverStepKernel M d ^ τ_g) ∘ₘ fedRKInitKernel μS (exactProjKernels C') x).map
        (mapServerState f) := by
    rw [Measure.map_bind (serverStepKernel M d ^ τ_g).measurable.aemeasurable
      (measurable_mapServerState hf_meas).aemeasurable]
    exact Measure.bind_congr_right
      (ae_of_all _ fun st ↦ serverStepKernel_pow_mapServerState τ_g hf_meas hf_inj hf_rk st)
  rw [fedRKKernel, fedRKKernel, Kernel.map_apply _ measurable_serverProj,
    Kernel.map_apply _ measurable_serverProj, Kernel.comp_apply, Kernel.comp_apply, hinit_map,
    Measure.bind_map (measurable_mapServerState hf_meas).aemeasurable
      (serverStepKernel M n ^ τ_g).measurable.aemeasurable,
    hbind, Measure.map_map measurable_serverProj (measurable_mapServerState hf_meas),
    Measure.map_map hf_meas measurable_serverProj]
  rfl

/-- Translation equivariance of `fedRKKernel μS (exactProjKernels C) τ_g` under shifts
`v ∈ ⨅ i, C i`. -/
theorem fedRKKernel_exactProj_map_add_mem_iInf {M n : ℕ} (μS : PMF (Finset (Fin M)))
    (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n))) (τ_g : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ ⨅ i : Fin M, C i) :
    fedRKKernel μS (exactProjKernels C) τ_g (x + v) =
      (fedRKKernel μS (exactProjKernels C) τ_g x).map (fun w ↦ w + v) := by
  have hv_mem : ∀ i : Fin M, v ∈ C i := (Submodule.mem_iInf _).mp hv
  refine fedRKKernel_exactProj_map_comm μS C C τ_g
    (by fun_prop : Measurable fun w : EuclideanSpace ℝ (Fin n) ↦ w + v)
    (add_left_injective v) (fun u y i z ↦ ?_) (fun i u ↦ ?_) x
  · dsimp only [serverRKStep]
    rw [show (y i + v) - (u + v) = y i - u by abel,
      show (y i + v) - (z + v) = y i - z by abel]
    abel
  · have hfix : (C i).starProjection v = v := Submodule.starProjection_eq_self_iff.mpr (hv_mem i)
    simp [map_add, hfix]

/-- Pushforward equivariance of `fedRKKernel μS (exactProjKernels C) τ_g` along any linear
isometry `e` whose subspaces intertwine client projections. -/
theorem fedRKKernel_exactProj_map_linearIsometry {M d n : ℕ} (μS : PMF (Finset (Fin M)))
    (C' : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (e : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (τ_g : ℕ)
    (hproj : ∀ i u, (C i).starProjection (e u) = e ((C' i).starProjection u))
    (u : EuclideanSpace ℝ (Fin d)) :
    fedRKKernel μS (exactProjKernels C) τ_g (e u) =
      (fedRKKernel μS (exactProjKernels C') τ_g u).map e := by
  refine fedRKKernel_exactProj_map_comm μS C' C τ_g e.continuous.measurable e.injective
    (fun x y i z ↦ ?_) hproj u
  dsimp only [serverRKStep]
  rw [← map_sub, ← map_sub, e.inner_map_map, e.norm_map, ← e.map_smul, ← map_add]

end FedRKAlgorithm

end Papers.arxiv_2505_09061.FedKaczmarz

end
