module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rustem Islamov, Yarden As, Ilyas Fatkhullin,
   "Safe-EF: Error Feedback for Nonsmooth Constrained Optimization", arXiv:2505.06053 (v1),
   https://arxiv.org/abs/2505.06053v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_06053.ProjectedEF21Rates
public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Randomized Projected-EF21 Dynamics and Conditional Distortion Contraction

Formalization of the measurable state encoding, randomized `Projected-EF21` dynamics, and
conditional distortion contraction via Tonelli/Fubini from Appendix C (`\label{eq:Proj_EF21_Proj}`
and `\label{eq:ef21_recursion}`) of `arXiv:2505.06053v1`, all inside
`namespace Papers.arxiv_2505_06053` (expected Lyapunov recursion, Theorem C.1 expectation
rates, and Bernoulli convergence witness live in `ProjectedEF21RandRates.lean`):

1. **Measurable state & dynamics** (`ef21StateToProd`, `projEF21RandIter`,
   `projEF21RandIter_x_mem`, `measurable_projEF21RandIter`, `measurable_projEF21RandIter_x`,
   `measurable_projEF21RandIter_v`, `indepFun_seed_projEF21RandIter_of_iIndepFun`).
2. **Conditional distortion contraction & integrability** via Tonelli/Fubini
   (`integrable_projEF21RandIter_step_diff_sq`, `integrable_distAverage_sub_projEF21RandIter`,
   `projEF21Rand_worker_distortion_step_le`, `integrable_projEF21RandIter_distortion`,
   `projEF21Rand_distortion_step_le`, `integrable_projEF21RandIter_lyapunov`).

Source (`main.tex`, lines 669–740): `\label{eq:Proj_EF21_Proj}`, `\label{eq:ef21_recursion}`.
-/

@[expose] public section

open Finset BigOperators MeasureTheory ProbabilityTheory
open scoped InnerProductSpace ENNReal

namespace Papers.arxiv_2505_06053

/-! ### 1. Measurable state encoding and randomized Projected-EF21 dynamics -/

section StateProduct

/-- Product encoding `(s.x, s.v)` of an `EF21State n E` into `E × (Fin n → E)`. -/
def ef21StateToProd {n : ℕ} {E : Type*} (s : EF21State n E) : E × (Fin n → E) := (s.x, s.v)

/-- Definitional unfolding of `ef21StateToProd`. -/
theorem ef21StateToProd_def {n : ℕ} {E : Type*} (s : EF21State n E) :
    ef21StateToProd s = (s.x, s.v) := rfl

@[simp, grind =] theorem ef21StateToProd_fst {n : ℕ} {E : Type*} (s : EF21State n E) :
    (ef21StateToProd s).1 = s.x := rfl

@[simp, grind =] theorem ef21StateToProd_snd {n : ℕ} {E : Type*} (s : EF21State n E) :
    (ef21StateToProd s).2 = s.v := rfl

end StateProduct

section RandDynamics

variable {Ω α E : Type*}

/-- Randomized state trajectory $(x^t, v^t)$ of `Projected-EF21` driven by random seeds
`ξ : ℕ → Ω → α` and seed-indexed compressors `C : α → Fin n → E → E`, starting from `s0`. -/
noncomputable def projEF21RandIter [AddCommGroup E] [Module ℝ E] (n : ℕ) (γ : ℝ) (proj : E → E)
    (C : α → Fin n → E → E) (gradF : Fin n → E → E) (s0 : EF21State n E) (ξ : ℕ → Ω → α)
    (ω : Ω) : ℕ → EF21State n E
  | 0 => s0
  | t + 1 =>
      projEF21Step n γ proj (C (ξ t ω)) gradF (projEF21RandIter n γ proj C gradF s0 ξ ω t)

@[simp, grind =] theorem projEF21RandIter_zero [AddCommGroup E] [Module ℝ E] (n : ℕ) (γ : ℝ)
    (proj : E → E) (C : α → Fin n → E → E) (gradF : Fin n → E → E) (s0 : EF21State n E)
    (ξ : ℕ → Ω → α) (ω : Ω) : projEF21RandIter n γ proj C gradF s0 ξ ω 0 = s0 := rfl

@[simp, grind =] theorem projEF21RandIter_succ [AddCommGroup E] [Module ℝ E] (n : ℕ) (γ : ℝ)
    (proj : E → E) (C : α → Fin n → E → E) (gradF : Fin n → E → E) (s0 : EF21State n E)
    (ξ : ℕ → Ω → α) (ω : Ω) (t : ℕ) : projEF21RandIter n γ proj C gradF s0 ξ ω (t + 1) =
      projEF21Step n γ proj (C (ξ t ω)) gradF (projEF21RandIter n γ proj C gradF s0 ξ ω t) :=
  rfl

/-- When `proj` is a Euclidean projection onto $X$ and $x^0 \in X$, every iterate $x^t$ of
`projEF21RandIter` belongs to $X$. -/
theorem projEF21RandIter_x_mem [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] {X : Set E}
    {proj : E → E} (hproj : IsEuclideanProjOn X proj) (n : ℕ) (γ : ℝ) (C : α → Fin n → E → E)
    (gradF : Fin n → E → E) {s0 : EF21State n E} (hx0 : s0.x ∈ X) (ξ : ℕ → Ω → α) (ω : Ω)
    (t : ℕ) : (projEF21RandIter n γ proj C gradF s0 ξ ω t).x ∈ X := by
  induction t with
  | zero => exact hx0
  | succ _ _ => rw [projEF21RandIter_succ, projEF21Step_x]; exact hproj.mem _

private noncomputable def projEF21StepProd [AddCommGroup E] [Module ℝ E] (n : ℕ) (γ : ℝ)
    (proj : E → E) (C : α → Fin n → E → E) (gradF : Fin n → E → E) (a : α)
    (p : E × (Fin n → E)) : E × (Fin n → E) :=
  ef21StateToProd (projEF21Step n γ proj (C a) gradF ⟨p.1, p.2⟩)

private lemma measurable_projEF21StepProd [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] (n : ℕ)
    (γ : ℝ) {proj : E → E} (hproj_meas : Measurable proj) {C : α → Fin n → E → E}
    (hC_meas : ∀ i, Measurable (fun p : α × E ↦ C p.1 i p.2)) {gradF : Fin n → E → E}
    (hgrad_meas : ∀ i, Measurable (gradF i)) :
    Measurable (fun q : α × (E × (Fin n → E)) ↦ projEF21StepProd n γ proj C gradF q.1 q.2) := by
  have hsnd : Measurable (fun q : α × (E × (Fin n → E)) ↦ q.2.2) :=
    measurable_snd.comp measurable_snd
  have hxNext : Measurable (fun q : α × (E × (Fin n → E)) ↦
      proj (q.2.1 - γ • ((n : ℝ)⁻¹ • ∑ i : Fin n, q.2.2 i))) :=
    hproj_meas.comp ((measurable_fst.comp measurable_snd).sub
      (((Finset.measurable_sum Finset.univ fun i _ ↦
        (measurable_pi_apply i).comp hsnd).const_smul (n : ℝ)⁻¹).const_smul γ))
  have hv : Measurable (fun q : α × (E × (Fin n → E)) ↦ fun i : Fin n ↦ q.2.2 i + C q.1 i
      (gradF i (proj (q.2.1 - γ • ((n : ℝ)⁻¹ • ∑ j : Fin n, q.2.2 j))) - q.2.2 i)) := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    have hvi := (measurable_pi_apply i).comp hsnd
    exact hvi.add
      ((hC_meas i).comp (measurable_fst.prodMk (((hgrad_meas i).comp hxNext).sub hvi)))
  simpa only [projEF21StepProd, ef21StateToProd_def, projEF21Step_def, ef21AvgEst_def] using
    hxNext.prodMk hv

private noncomputable def projEF21PrefixProd [AddCommGroup E] [Module ℝ E] (n : ℕ) (γ : ℝ)
    (proj : E → E) (C : α → Fin n → E → E) (gradF : Fin n → E → E) (s0 : EF21State n E) :
    (t : ℕ) → (Finset.range t → α) → E × (Fin n → E)
  | 0, _ => ef21StateToProd s0
  | t + 1, σ =>
      let σPrev : Finset.range t → α :=
        fun k ↦ σ ⟨k.1, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp k.2))⟩
      projEF21StepProd n γ proj C gradF (σ ⟨t, Finset.self_mem_range_succ t⟩)
        (projEF21PrefixProd n γ proj C gradF s0 t σPrev)

private lemma measurable_projEF21PrefixProd [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] (n : ℕ)
    (γ : ℝ) {proj : E → E} (hproj_meas : Measurable proj) {C : α → Fin n → E → E}
    (hC_meas : ∀ i, Measurable (fun p : α × E ↦ C p.1 i p.2)) {gradF : Fin n → E → E}
    (hgrad_meas : ∀ i, Measurable (gradF i)) (s0 : EF21State n E) (t : ℕ) :
    Measurable (projEF21PrefixProd n γ proj C gradF s0 t) := by
  induction t with
  | zero => exact measurable_const
  | succ m ih =>
      have hres : Measurable (fun σ : Finset.range (m + 1) → α ↦
          (σ ⟨m, Finset.self_mem_range_succ m⟩, projEF21PrefixProd n γ proj C gradF s0 m fun k ↦
            σ ⟨k.1, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp k.2))⟩)) :=
        (measurable_pi_apply _).prodMk
          (ih.comp (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _))
      exact (measurable_projEF21StepProd n γ hproj_meas hC_meas hgrad_meas).comp hres

private lemma projEF21PrefixProd_eq [AddCommGroup E] [Module ℝ E] (n : ℕ) (γ : ℝ) (proj : E → E)
    (C : α → Fin n → E → E) (gradF : Fin n → E → E) (s0 : EF21State n E) (ξ : ℕ → Ω → α)
    (ω : Ω) (t : ℕ) :
    projEF21PrefixProd n γ proj C gradF s0 t (fun k : Finset.range t ↦ ξ k.1 ω) =
      ef21StateToProd (projEF21RandIter n γ proj C gradF s0 ξ ω t) := by
  induction t with
  | zero => rfl
  | succ m ih =>
      dsimp only [projEF21PrefixProd]
      rw [ih, projEF21StepProd, ef21StateToProd_fst, ef21StateToProd_snd]; rfl

/-- Measurability of `fun ω ↦ ef21StateToProd (projEF21RandIter ... ω t)`. -/
theorem measurable_projEF21RandIter [MeasurableSpace Ω] [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (n : ℕ) (γ : ℝ) {proj : E → E} (hproj_meas : Measurable proj)
    {C : α → Fin n → E → E} (hC_meas : ∀ i, Measurable (fun p : α × E ↦ C p.1 i p.2))
    {gradF : Fin n → E → E} (hgrad_meas : ∀ i, Measurable (gradF i)) (s0 : EF21State n E)
    {ξ : ℕ → Ω → α} (hξ_meas : ∀ t, Measurable (ξ t)) (t : ℕ) :
    Measurable (fun ω ↦ ef21StateToProd (projEF21RandIter n γ proj C gradF s0 ξ ω t)) := by
  rw [show (fun ω ↦ ef21StateToProd (projEF21RandIter n γ proj C gradF s0 ξ ω t)) =
      (projEF21PrefixProd n γ proj C gradF s0 t) ∘ (fun ω (k : Finset.range t) ↦ ξ k.1 ω) from
    funext fun ω ↦ (projEF21PrefixProd_eq n γ proj C gradF s0 ξ ω t).symm]
  exact (measurable_projEF21PrefixProd n γ hproj_meas hC_meas hgrad_meas s0 t).comp
    (measurable_pi_iff.mpr fun k ↦ hξ_meas k.1)

/-- Measurability of the primal iterate `(projEF21RandIter ... ω t).x`. -/
theorem measurable_projEF21RandIter_x [MeasurableSpace Ω] [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (n : ℕ) (γ : ℝ) {proj : E → E} (hproj_meas : Measurable proj)
    {C : α → Fin n → E → E} (hC_meas : ∀ i, Measurable (fun p : α × E ↦ C p.1 i p.2))
    {gradF : Fin n → E → E} (hgrad_meas : ∀ i, Measurable (gradF i)) (s0 : EF21State n E)
    {ξ : ℕ → Ω → α} (hξ_meas : ∀ t, Measurable (ξ t)) (t : ℕ) :
    Measurable (fun ω ↦ (projEF21RandIter n γ proj C gradF s0 ξ ω t).x) :=
  measurable_fst.comp (measurable_projEF21RandIter n γ hproj_meas hC_meas hgrad_meas s0 hξ_meas t)

/-- Measurability of the worker gradient estimator `(projEF21RandIter ... ω t).v i`. -/
theorem measurable_projEF21RandIter_v [MeasurableSpace Ω] [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (n : ℕ) (γ : ℝ) {proj : E → E} (hproj_meas : Measurable proj)
    {C : α → Fin n → E → E} (hC_meas : ∀ i, Measurable (fun p : α × E ↦ C p.1 i p.2))
    {gradF : Fin n → E → E} (hgrad_meas : ∀ i, Measurable (gradF i)) (s0 : EF21State n E)
    {ξ : ℕ → Ω → α} (hξ_meas : ∀ t, Measurable (ξ t)) (t : ℕ) (i : Fin n) :
    Measurable (fun ω ↦ (projEF21RandIter n γ proj C gradF s0 ξ ω t).v i) :=
  (measurable_pi_apply i).comp (measurable_snd.comp
    (measurable_projEF21RandIter n γ hproj_meas hC_meas hgrad_meas s0 hξ_meas t))

/-- When `ξ` is mutually independent (`iIndepFun ξ P`), the time-`t` seed `ξ t` is independent
of the time-`t` algorithm state `ef21StateToProd (s t)`. -/
theorem indepFun_seed_projEF21RandIter_of_iIndepFun [MeasurableSpace Ω] [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (n : ℕ) (γ : ℝ) {proj : E → E} (hproj_meas : Measurable proj)
    {C : α → Fin n → E → E} (hC_meas : ∀ i, Measurable (fun p : α × E ↦ C p.1 i p.2))
    {gradF : Fin n → E → E} (hgrad_meas : ∀ i, Measurable (gradF i)) (s0 : EF21State n E)
    {ξ : ℕ → Ω → α} {P : Measure Ω} (h_iIndep : iIndepFun ξ P) (hξ_meas : ∀ t, Measurable (ξ t))
    (t : ℕ) :
    IndepFun (ξ t) (fun ω ↦ ef21StateToProd (projEF21RandIter n γ proj C gradF s0 ξ ω t)) P := by
  have hsplit := h_iIndep.indepFun_finset {t} (Finset.range t) (by simp) hξ_meas
  have hcomp := hsplit.comp (measurable_pi_apply ⟨t, Finset.mem_singleton_self t⟩)
    (measurable_projEF21PrefixProd n γ hproj_meas hC_meas hgrad_meas s0 t)
  simpa only [Function.comp_def, projEF21PrefixProd_eq] using hcomp

end RandDynamics

/-! ### 2. Conditional distortion contraction and integrability via Tonelli/Fubini -/

section RandTheory

variable {Ω α E : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

private lemma enorm_sq_eq_ofReal_norm_sq {F : Type*} [SeminormedAddCommGroup F] (y : F) :
    ‖y‖ₑ ^ 2 = ENNReal.ofReal (‖y‖ ^ 2) := by
  rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg y)]

private lemma enorm_norm_sq_eq_enorm_sq {F : Type*} [SeminormedAddCommGroup F] (y : F) :
    ‖‖y‖ ^ 2‖ₑ = ‖y‖ₑ ^ 2 := by
  rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg ‖y‖), enorm_sq_eq_ofReal_norm_sq]

private lemma one_sub_delta_norm_add_sq_le {F : Type*} [SeminormedAddCommGroup F] {δ : ℝ}
    (hδ : δ ∈ Set.Ioc 0 1) (u v : F) :
    (1 - δ) * ‖u + v‖ ^ 2 ≤ (1 - δ / 2) * ‖u‖ ^ 2 + (3 / δ) * ‖v‖ ^ 2 := by
  have hδ_pos := hδ.1; have h1δ := sub_nonneg.mpr hδ.2
  have htri : ‖u + v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (u + v), norm_nonneg u, norm_nonneg v]) (norm_add_le u v)
  have hstep := mul_le_mul_of_nonneg_left htri h1δ
  have hdiff : (1 - δ / 2) * ‖u‖ ^ 2 + (3 / δ) * ‖v‖ ^ 2 - (1 - δ) * (‖u‖ + ‖v‖) ^ 2 =
      ((δ * ‖u‖ - 2 * (1 - δ) * ‖v‖) ^ 2 +
        2 * (1 + 2 * δ + δ * (1 - δ)) * ‖v‖ ^ 2) / (2 * δ) := by
    field_simp [hδ_pos.ne']; ring
  linarith [show 0 ≤ ((δ * ‖u‖ - 2 * (1 - δ) * ‖v‖) ^ 2 +
    2 * (1 + 2 * δ + δ * (1 - δ)) * ‖v‖ ^ 2) / (2 * δ) by positivity]

/-- Uniform boundedness and integrability of the squared step difference
$\|x^{t+1} - x^t\|^2$ when $\mathcal{X}$ has radius bound $R_{\mathcal{X}}$ around $x_*$. -/
theorem integrable_projEF21RandIter_step_diff_sq (n : ℕ) (γ : ℝ) {RX : ℝ} {X : Set E}
    {proj : E → E} (hproj : IsEuclideanProjOn X proj) (hproj_meas : Measurable proj)
    {C : α → Fin n → E → E} (hC_meas : ∀ i, Measurable (fun p : α × E ↦ C p.1 i p.2))
    {gradF : Fin n → E → E} (hgrad_meas : ∀ i, Measurable (gradF i)) {s0 : EF21State n E}
    (hx0 : s0.x ∈ X) {xStar : E} (hRX : ∀ x ∈ X, ‖x - xStar‖ ≤ RX) {ξ : ℕ → Ω → α}
    (hξ_meas : ∀ t, Measurable (ξ t)) {P : Measure Ω} [IsProbabilityMeasure P] (t : ℕ) :
    let s := projEF21RandIter n γ proj C gradF s0 ξ
    Integrable (fun ω ↦ ‖(s ω (t + 1)).x - (s ω t).x‖ ^ 2) P := by
  intro s
  have hx_meas := measurable_projEF21RandIter_x n γ hproj_meas hC_meas hgrad_meas s0 hξ_meas
  refine Integrable.of_bound
    (((hx_meas (t + 1)).sub (hx_meas t)).norm.pow_const 2).aestronglyMeasurable ((2 * RX) ^ 2)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hdiff : ‖(s ω (t + 1)).x - (s ω t).x‖ ≤ 2 * RX :=
    (norm_sub_le_norm_sub_add_norm_sub _ xStar _).trans (by
      rw [norm_sub_rev xStar]
      linarith [hRX _ (projEF21RandIter_x_mem hproj n γ C gradF hx0 ξ ω (t + 1)),
        hRX _ (projEF21RandIter_x_mem hproj n γ C gradF hx0 ξ ω t)])
  rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) hdiff 2

/-- Uniform boundedness and integrability of $f(x^t) - f(x_*)$ along `projEF21RandIter`. -/
theorem integrable_distAverage_sub_projEF21RandIter (n : ℕ) (hn : 0 < n) (γ : ℝ) {RX : ℝ}
    {X : Set E} {proj : E → E} (hproj : IsEuclideanProjOn X proj) (hproj_meas : Measurable proj)
    {C : α → Fin n → E → E} (hC_meas : ∀ i, Measurable (fun p : α × E ↦ C p.1 i p.2))
    {L : Fin n → ℝ} {f : Fin n → E → ℝ} {gradF : Fin n → E → E}
    (hf : ∀ i, IsLSmoothOn X (L i) (f i) (gradF i))
    (hfAvg_conv : ∀ x ∈ X, ∀ y ∈ X,
      distAverage n f x + ⟪(n : ℝ)⁻¹ • ∑ i : Fin n, gradF i x, y - x⟫_ℝ ≤ distAverage n f y)
    (hf_meas : ∀ i, Measurable (f i)) (hgrad_meas : ∀ i, Measurable (gradF i))
    {s0 : EF21State n E} (hx0 : s0.x ∈ X) {xStar : E} (hxStar : xStar ∈ X)
    (hRX : ∀ x ∈ X, ‖x - xStar‖ ≤ RX) {ξ : ℕ → Ω → α} (hξ_meas : ∀ t, Measurable (ξ t))
    {P : Measure Ω} [IsProbabilityMeasure P] (t : ℕ) :
    let s := projEF21RandIter n γ proj C gradF s0 ξ
    Integrable (fun ω ↦ distAverage n f (s ω t).x - distAverage n f xStar) P := by
  intro s
  have hfAvg := distAverage_isLSmoothConvexOn hn hf hfAvg_conv
  set gradAvg : E → E := fun x ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, gradF i x
  set Lbar : ℝ := projEF21QuadMeanL n L; have hLbar_nonneg := projEF21QuadMeanL_nonneg n L
  have hx_meas := measurable_projEF21RandIter_x n γ hproj_meas hC_meas hgrad_meas s0 hξ_meas t
  have hf_avg_meas : Measurable (fun ω ↦ distAverage n f (s ω t).x - distAverage n f xStar) := by
    simp only [distAverage_apply]
    exact ((Finset.measurable_sum Finset.univ fun i _ ↦ (hf_meas i).comp hx_meas).const_mul
      (n : ℝ)⁻¹).sub measurable_const
  refine Integrable.of_bound hf_avg_meas.aestronglyMeasurable
    (‖gradAvg xStar‖ * RX + Lbar / 2 * RX ^ 2) (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hxt := projEF21RandIter_x_mem hproj n γ C gradF hx0 ξ ω t
  have hnorm_le : ‖(s ω t).x - xStar‖ ≤ RX := hRX _ hxt
  have hinner : |⟪gradAvg xStar, (s ω t).x - xStar⟫_ℝ| ≤ ‖gradAvg xStar‖ * RX :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hnorm_le (norm_nonneg _))
  have hlow := hfAvg.convex_ineq hxStar hxt; have hup := hfAvg.smooth_upper hxStar hxt
  have hsq : Lbar / 2 * ‖(s ω t).x - xStar‖ ^ 2 ≤ Lbar / 2 * RX ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2) (by positivity)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [abs_le.mp hinner, show (0 : ℝ) ≤ Lbar / 2 * RX ^ 2 by positivity]

/-- One-step Tonelli/Fubini conditional contraction and inductive integrability for a single
worker's squared gradient distortion $\|v_i^t - \nabla f_i(x^t)\|^2$. -/
theorem projEF21Rand_worker_distortion_step_le {n : ℕ} {γ δ RX : ℝ} {X : Set E}
    (hX_closed : IsClosed X) {proj : E → E} (hproj : IsEuclideanProjOn X proj)
    (hproj_meas : Measurable proj) {C : α → Fin n → E → E}
    (hC_meas : ∀ j, Measurable (fun p : α × E ↦ C p.1 j p.2)) {L : Fin n → ℝ}
    {f : Fin n → E → ℝ} {gradF : Fin n → E → E} (hgrad_meas : ∀ j, Measurable (gradF j))
    {s0 : EF21State n E} (hx0 : s0.x ∈ X) {xStar : E} (hRX : ∀ x ∈ X, ‖x - xStar‖ ≤ RX)
    {ξ : ℕ → Ω → α} (hξ_meas : ∀ k, Measurable (ξ k)) {P : Measure Ω} [IsProbabilityMeasure P]
    {t : ℕ} (i : Fin n) (h_indep : IndepFun (ξ t)
      (fun ω ↦ ef21StateToProd (projEF21RandIter n γ proj C gradF s0 ξ ω t)) P)
    (hC : IsRandContractiveCompressor δ (fun ω ↦ C (ξ t ω) i) P)
    (hfi : IsLSmoothOn X (L i) (f i) (gradF i))
    (ht_int : Integrable (fun ω ↦ ‖(projEF21RandIter n γ proj C gradF s0 ξ ω t).v i -
      gradF i (projEF21RandIter n γ proj C gradF s0 ξ ω t).x‖ ^ 2) P) :
    let s := projEF21RandIter n γ proj C gradF s0 ξ
    Integrable (fun ω ↦ ‖(s ω (t + 1)).v i - gradF i (s ω (t + 1)).x‖ ^ 2) P ∧
      ∫ ω, ‖(s ω (t + 1)).v i - gradF i (s ω (t + 1)).x‖ ^ 2 ∂P ≤
        (1 - δ / 2) * (∫ ω, ‖(s ω t).v i - gradF i (s ω t).x‖ ^ 2 ∂P) +
          3 * L i ^ 2 / δ * ∫ ω, ‖(s ω (t + 1)).x - (s ω t).x‖ ^ 2 ∂P := by
  intro s
  have hδ : δ ∈ Set.Ioc 0 1 := hC.1; have hδ_pos := hδ.1
  have h1δ_half : 0 ≤ 1 - δ / 2 := by linarith [hδ.2]
  have h3L_nonneg : 0 ≤ 3 * L i ^ 2 / δ := by positivity
  set μs := P.map (fun ω ↦ ef21StateToProd (s ω t)); set μξ := P.map (ξ t)
  set xNext : E × (Fin n → E) → E :=
    fun p ↦ proj (p.1 - γ • ((n : ℝ)⁻¹ • ∑ j : Fin n, p.2 j))
  set SX : Set (E × (Fin n → E)) := {p | p.1 ∈ X}
  have hSX : MeasurableSet SX := hX_closed.measurableSet.preimage measurable_fst
  have hxNext_meas : Measurable xNext := hproj_meas.comp (measurable_fst.sub
    (((Finset.measurable_sum Finset.univ fun j _ ↦
      (measurable_pi_apply j).comp measurable_snd).const_smul (n : ℝ)⁻¹).const_smul γ))
  have hvi_meas : Measurable (fun p : E × (Fin n → E) ↦ p.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  set F : (E × (Fin n → E)) × α → ℝ≥0∞ := (SX ×ˢ (Set.univ : Set α)).indicator fun z ↦
    ‖z.1.2 i + C z.2 i (gradF i (xNext z.1) - z.1.2 i) - gradF i (xNext z.1)‖ₑ ^ 2
  have hF_meas : Measurable F := by
    refine Measurable.indicator ?_ (hSX.prod MeasurableSet.univ)
    have h1 : Measurable (fun z : (E × (Fin n → E)) × α ↦ z.1.2 i) := hvi_meas.comp measurable_fst
    have hgx : Measurable (fun z : (E × (Fin n → E)) × α ↦ gradF i (xNext z.1)) :=
      (hgrad_meas i).comp (hxNext_meas.comp measurable_fst)
    exact ((h1.add ((hC_meas i).comp (measurable_snd.prodMk (hgx.sub h1)))).sub
      hgx).eNorm.pow_const 2
  have hinner : ∀ p : E × (Fin n → E), (∫⁻ a, F (p, a) ∂μξ) ≤
      ENNReal.ofReal ((1 - δ / 2) * ‖p.2 i - gradF i p.1‖ ^ 2) +
        ENNReal.ofReal (3 * L i ^ 2 / δ * ‖xNext p - p.1‖ ^ 2) := fun p ↦ by
    by_cases hp : p ∈ SX
    · have hpx : p.1 ∈ X := hp; have hxNext_mem : xNext p ∈ X := hproj.mem _
      set u0 : E := gradF i p.1 - p.2 i; set w : E := gradF i (xNext p) - gradF i p.1
      set u : E := u0 + w
      have hFun_eq : (fun a ↦ F (p, a)) = fun a ↦ ‖C a i u - u‖ₑ ^ 2 := funext fun a ↦ by
        have hu_eq : gradF i (xNext p) - p.2 i = u := by
          dsimp [u, u0, w]; rw [add_comm, sub_add_sub_cancel]
        have hvec : p.2 i + C a i (gradF i (xNext p) - p.2 i) - gradF i (xNext p) =
            C a i u - u := by rw [hu_eq]; dsimp [u, u0, w]; abel_nf
        simp only [F, Set.indicator_of_mem (Set.mk_mem_prod hp (Set.mem_univ a)), hvec]
      have hcomp_meas : Measurable (fun a ↦ ‖C a i u - u‖ₑ ^ 2) :=
        (((hC_meas i).comp (measurable_id.prodMk measurable_const)).sub
          measurable_const).eNorm.pow_const 2
      have hmap : (∫⁻ a, F (p, a) ∂μξ) = ENNReal.ofReal (∫ ω, ‖C (ξ t ω) i u - u‖ ^ 2 ∂P) := by
        rw [hFun_eq, lintegral_map hcomp_meas (hξ_meas t)]; simp_rw [enorm_sq_eq_ofReal_norm_sq]
        exact (ofReal_integral_eq_lintegral_ofReal (hC.2 u).1
          (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)).symm
      have hw_norm : ‖w‖ ^ 2 ≤ L i ^ 2 * ‖xNext p - p.1‖ ^ 2 :=
        (pow_le_pow_left₀ (norm_nonneg _) (hfi.norm_grad_sub_le hxNext_mem hpx) 2).trans_eq
          (mul_pow _ _ _)
      have hterm2 : (3 / δ) * ‖w‖ ^ 2 ≤ 3 * L i ^ 2 / δ * ‖xNext p - p.1‖ ^ 2 :=
        (mul_le_mul_of_nonneg_left hw_norm (by positivity)).trans_eq (by ring)
      have hyoung : (1 - δ) * ‖u‖ ^ 2 ≤
          (1 - δ / 2) * ‖p.2 i - gradF i p.1‖ ^ 2 + 3 * L i ^ 2 / δ * ‖xNext p - p.1‖ ^ 2 := by
        have h1 := one_sub_delta_norm_add_sq_le hδ u0 w
        rw [norm_sub_rev (gradF i p.1) (p.2 i)] at h1; linarith
      rw [hmap, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal ((hC.2 u).2.trans hyoung)
    · rw [show (fun a ↦ F (p, a)) = fun _ ↦ 0 from funext fun a ↦ Set.indicator_of_notMem
        (show (p, a) ∉ SX ×ˢ (Set.univ : Set α) from fun h ↦ hp (Set.mem_prod.mp h).1) _]
      simp
  have hs_meas := measurable_projEF21RandIter n γ hproj_meas hC_meas hgrad_meas s0 hξ_meas t
  have hxN : ∀ ω, xNext (ef21StateToProd (projEF21RandIter n γ proj C gradF s0 ξ ω t)) =
      (projEF21RandIter n γ proj C gradF s0 ξ ω (t + 1)).x := fun ω ↦ by
    simp only [xNext, projEF21RandIter_succ, projEF21Step_x, ef21AvgEst_def,
      ef21StateToProd_fst, ef21StateToProd_snd]
  have hlhs_eq : (∫⁻ ω, ‖(s ω (t + 1)).v i - gradF i (s ω (t + 1)).x‖ₑ ^ 2 ∂P) =
      ∫⁻ p, ∫⁻ a, F (p, a) ∂μξ ∂μs := by
    have htraj : (fun ω ↦ ‖(s ω (t + 1)).v i - gradF i (s ω (t + 1)).x‖ₑ ^ 2) =
        fun ω ↦ F (ef21StateToProd (s ω t), ξ t ω) := funext fun ω ↦ by
      have hxmem : ef21StateToProd (s ω t) ∈ SX :=
        projEF21RandIter_x_mem hproj n γ C gradF hx0 ξ ω t
      have hvN : (s ω t).v i + C (ξ t ω) i (gradF i (s ω (t + 1)).x - (s ω t).v i) =
          (s ω (t + 1)).v i := by simp only [s, projEF21RandIter_succ, projEF21Step_v]
      simp only [F, Set.indicator_of_mem (Set.mk_mem_prod hxmem (Set.mem_univ (ξ t ω))),
        ef21StateToProd_snd, s, hxN ω, hvN]
    rw [htraj, ← lintegral_map hF_meas (hs_meas.prodMk (hξ_meas t)),
      h_indep.symm.map_prod_eq_prod_map_map hs_meas.aemeasurable (hξ_meas t).aemeasurable,
      lintegral_prod _ hF_meas.aemeasurable]
  have hterm1_meas : Measurable
      (fun p : E × (Fin n → E) ↦ ENNReal.ofReal ((1 - δ / 2) * ‖p.2 i - gradF i p.1‖ ^ 2)) :=
    (((hvi_meas.sub ((hgrad_meas i).comp measurable_fst)).norm.pow_const 2).const_mul
      _).ennreal_ofReal
  have hterm2_meas : Measurable
      (fun p : E × (Fin n → E) ↦ ENNReal.ofReal (3 * L i ^ 2 / δ * ‖xNext p - p.1‖ ^ 2)) :=
    (((hxNext_meas.sub measurable_fst).norm.pow_const 2).const_mul _).ennreal_ofReal
  have hdx_int := integrable_projEF21RandIter_step_diff_sq n γ hproj hproj_meas hC_meas
    hgrad_meas hx0 hRX hξ_meas (P := P) t
  dsimp only at hdx_int
  have hnonneg : 0 ≤ (1 - δ / 2) * (∫ ω, ‖(s ω t).v i - gradF i (s ω t).x‖ ^ 2 ∂P) +
      3 * L i ^ 2 / δ * ∫ ω, ‖(s ω (t + 1)).x - (s ω t).x‖ ^ 2 ∂P :=
    add_nonneg (mul_nonneg h1δ_half (integral_nonneg fun _ ↦ sq_nonneg _))
      (mul_nonneg h3L_nonneg (integral_nonneg fun _ ↦ sq_nonneg _))
  have hle_enn : (∫⁻ ω, ‖(s ω (t + 1)).v i - gradF i (s ω (t + 1)).x‖ₑ ^ 2 ∂P) ≤
      ENNReal.ofReal ((1 - δ / 2) * (∫ ω, ‖(s ω t).v i - gradF i (s ω t).x‖ ^ 2 ∂P) +
        3 * L i ^ 2 / δ * ∫ ω, ‖(s ω (t + 1)).x - (s ω t).x‖ ^ 2 ∂P) := by
    have hm := lintegral_mono (μ := μs) hinner
    rw [lintegral_add_left hterm1_meas, ← hlhs_eq, lintegral_map hterm1_meas hs_meas,
      lintegral_map hterm2_meas hs_meas] at hm
    simp_rw [ef21StateToProd_fst, ef21StateToProd_snd, hxN, ENNReal.ofReal_mul h1δ_half,
      ENNReal.ofReal_mul h3L_nonneg] at hm
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← ofReal_integral_eq_lintegral_ofReal ht_int
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal hdx_int
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _),
      ← ENNReal.ofReal_mul h1δ_half, ← ENNReal.ofReal_mul h3L_nonneg,
      ← ENNReal.ofReal_add (mul_nonneg h1δ_half (integral_nonneg fun _ ↦ sq_nonneg _))
        (mul_nonneg h3L_nonneg (integral_nonneg fun _ ↦ sq_nonneg _))] at hm
    exact hm
  have hsucc_int : Integrable (fun ω ↦ ‖(s ω (t + 1)).v i - gradF i (s ω (t + 1)).x‖ ^ 2) P := by
    refine ⟨(((measurable_projEF21RandIter_v n γ hproj_meas hC_meas hgrad_meas s0 hξ_meas
      (t + 1) i).sub ((hgrad_meas i).comp (measurable_projEF21RandIter_x n γ hproj_meas hC_meas
        hgrad_meas s0 hξ_meas (t + 1)))).norm.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]; simp_rw [enorm_norm_sq_eq_enorm_sq]
    exact lt_of_le_of_lt hle_enn ENNReal.ofReal_lt_top
  refine ⟨hsucc_int, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hnonneg,
    ofReal_integral_eq_lintegral_ofReal hsucc_int
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
  simp_rw [← enorm_sq_eq_ofReal_norm_sq]; exact hle_enn

/-- Inductive integrability of each worker's squared gradient distortion
$\|v_i^t - \nabla f_i(x^t)\|^2$ and of `projEF21Distortion` at every step `t`. -/
theorem integrable_projEF21RandIter_distortion {n : ℕ} {γ δ RX : ℝ} {X : Set E}
    (hX_closed : IsClosed X) {proj : E → E} (hproj : IsEuclideanProjOn X proj)
    (hproj_meas : Measurable proj) {C : α → Fin n → E → E}
    (hC_meas : ∀ j, Measurable (fun p : α × E ↦ C p.1 j p.2)) {L : Fin n → ℝ}
    {f : Fin n → E → ℝ} {gradF : Fin n → E → E}
    (hf : ∀ j, IsLSmoothOn X (L j) (f j) (gradF j))
    (hgrad_meas : ∀ j, Measurable (gradF j)) {s0 : EF21State n E} (hx0 : s0.x ∈ X) {xStar : E}
    (hRX : ∀ x ∈ X, ‖x - xStar‖ ≤ RX) {ξ : ℕ → Ω → α} (hξ_meas : ∀ k, Measurable (ξ k))
    {P : Measure Ω} [IsProbabilityMeasure P] (h_indep : ∀ t, IndepFun (ξ t)
      (fun ω ↦ ef21StateToProd (projEF21RandIter n γ proj C gradF s0 ξ ω t)) P)
    (hC : ∀ t i, IsRandContractiveCompressor δ (fun ω ↦ C (ξ t ω) i) P) (t : ℕ) :
    let s := projEF21RandIter n γ proj C gradF s0 ξ
    (∀ i : Fin n, Integrable (fun ω ↦ ‖(s ω t).v i - gradF i (s ω t).x‖ ^ 2) P) ∧
      Integrable (fun ω ↦ projEF21Distortion gradF (s ω t)) P := by
  intro s
  have hworker : ∀ i : Fin n, Integrable (fun ω ↦ ‖(s ω t).v i - gradF i (s ω t).x‖ ^ 2) P :=
    fun i ↦ by
      induction t with
      | zero => simp only [s, projEF21RandIter_zero]; exact integrable_const _
      | succ m ih => exact (projEF21Rand_worker_distortion_step_le hX_closed hproj hproj_meas
          hC_meas hgrad_meas hx0 hRX hξ_meas i (h_indep m) (hC m i) (hf i) ih).1
  refine ⟨hworker, ?_⟩
  simp_rw [projEF21Distortion_def]
  exact (integrable_finsetSum Finset.univ fun i _ ↦ hworker i).const_mul _

/-- Expected gradient distortion contraction (`\label{eq:ef21_recursion}` in expectation):
$\mathbb{E}[V_{t+1}] \le (1 - \delta / 2) \mathbb{E}[V_t] +
  \frac{3 L^2}{\delta} \mathbb{E}[\|x^{t+1} - x^t\|^2]$. -/
theorem projEF21Rand_distortion_step_le {n : ℕ} (hn : 0 < n) {γ δ RX : ℝ} {X : Set E}
    (hX_closed : IsClosed X) {proj : E → E} (hproj : IsEuclideanProjOn X proj)
    (hproj_meas : Measurable proj) {C : α → Fin n → E → E}
    (hC_meas : ∀ j, Measurable (fun p : α × E ↦ C p.1 j p.2)) {L : Fin n → ℝ}
    {f : Fin n → E → ℝ} {gradF : Fin n → E → E}
    (hf : ∀ j, IsLSmoothOn X (L j) (f j) (gradF j))
    (hgrad_meas : ∀ j, Measurable (gradF j)) {s0 : EF21State n E} (hx0 : s0.x ∈ X) {xStar : E}
    (hRX : ∀ x ∈ X, ‖x - xStar‖ ≤ RX) {ξ : ℕ → Ω → α} (hξ_meas : ∀ k, Measurable (ξ k))
    {P : Measure Ω} [IsProbabilityMeasure P] (h_indep : ∀ t, IndepFun (ξ t)
      (fun ω ↦ ef21StateToProd (projEF21RandIter n γ proj C gradF s0 ξ ω t)) P)
    (hC : ∀ t i, IsRandContractiveCompressor δ (fun ω ↦ C (ξ t ω) i) P) (t : ℕ) :
    let s := projEF21RandIter n γ proj C gradF s0 ξ
    (∫ ω, projEF21Distortion gradF (s ω (t + 1)) ∂P) ≤
      (1 - δ / 2) * (∫ ω, projEF21Distortion gradF (s ω t) ∂P) +
        3 * (projEF21QuadMeanL n L) ^ 2 / δ * ∫ ω, ‖(s ω (t + 1)).x - (s ω t).x‖ ^ 2 ∂P := by
  intro s
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have ht_int := (integrable_projEF21RandIter_distortion hX_closed hproj hproj_meas hC_meas hf
    hgrad_meas hx0 hRX hξ_meas h_indep hC t).1
  have hsucc_int := (integrable_projEF21RandIter_distortion hX_closed hproj hproj_meas hC_meas hf
    hgrad_meas hx0 hRX hξ_meas h_indep hC (t + 1)).1
  simp_rw [projEF21Distortion_def]
  rw [integral_const_mul, integral_const_mul,
    integral_finsetSum Finset.univ fun i _ ↦ hsucc_int i,
    integral_finsetSum Finset.univ fun i _ ↦ ht_int i, sq_projEF21QuadMeanL]
  have hsum : ∑ i : Fin n, (∫ ω, ‖(s ω (t + 1)).v i - gradF i (s ω (t + 1)).x‖ ^ 2 ∂P) ≤
      (1 - δ / 2) * (∑ i : Fin n, ∫ ω, ‖(s ω t).v i - gradF i (s ω t).x‖ ^ 2 ∂P) +
        3 * (∑ i : Fin n, L i ^ 2) / δ * ∫ ω, ‖(s ω (t + 1)).x - (s ω t).x‖ ^ 2 ∂P := by
    refine (Finset.sum_le_sum fun i _ ↦ (projEF21Rand_worker_distortion_step_le hX_closed hproj
      hproj_meas hC_meas hgrad_meas hx0 hRX hξ_meas i (h_indep t) (hC t i) (hf i)
      (ht_int i)).2).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div,
      ← Finset.mul_sum]
  calc (n : ℝ)⁻¹ * ∑ i : Fin n, (∫ ω, ‖(s ω (t + 1)).v i - gradF i (s ω (t + 1)).x‖ ^ 2 ∂P)
    _ ≤ (n : ℝ)⁻¹ * ((1 - δ / 2) *
          (∑ i : Fin n, ∫ ω, ‖(s ω t).v i - gradF i (s ω t).x‖ ^ 2 ∂P) +
          3 * (∑ i : Fin n, L i ^ 2) / δ * ∫ ω, ‖(s ω (t + 1)).x - (s ω t).x‖ ^ 2 ∂P) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)
    _ = _ := by dsimp only [s]; field_simp [hn_pos.ne']

/-- Integrability of `projEF21Lyapunov` along the randomized Projected-EF21 trajectory. -/
theorem integrable_projEF21RandIter_lyapunov {n : ℕ} (hn : 0 < n) {γ δ RX : ℝ} {X : Set E}
    (hX_closed : IsClosed X) {proj : E → E} (hproj : IsEuclideanProjOn X proj)
    (hproj_meas : Measurable proj) {C : α → Fin n → E → E}
    (hC_meas : ∀ j, Measurable (fun p : α × E ↦ C p.1 j p.2)) {L : Fin n → ℝ}
    {f : Fin n → E → ℝ} {gradF : Fin n → E → E}
    (hf : ∀ j, IsLSmoothOn X (L j) (f j) (gradF j))
    (hfAvg_conv : ∀ x ∈ X, ∀ y ∈ X,
      distAverage n f x + ⟪(n : ℝ)⁻¹ • ∑ i : Fin n, gradF i x, y - x⟫_ℝ ≤ distAverage n f y)
    (hf_meas : ∀ j, Measurable (f j)) (hgrad_meas : ∀ j, Measurable (gradF j))
    {s0 : EF21State n E} (hx0 : s0.x ∈ X) {xStar : E} (hxStar : xStar ∈ X)
    (hRX : ∀ x ∈ X, ‖x - xStar‖ ≤ RX) {ξ : ℕ → Ω → α} (hξ_meas : ∀ k, Measurable (ξ k))
    {P : Measure Ω} [IsProbabilityMeasure P] (h_indep : ∀ t, IndepFun (ξ t)
      (fun ω ↦ ef21StateToProd (projEF21RandIter n γ proj C gradF s0 ξ ω t)) P)
    (hC : ∀ t i, IsRandContractiveCompressor δ (fun ω ↦ C (ξ t ω) i) P) (t : ℕ) :
    let s := projEF21RandIter n γ proj C gradF s0 ξ
    Integrable (fun ω ↦ projEF21Lyapunov n γ δ f gradF xStar (s ω t)) P := by
  intro s; simp_rw [projEF21Lyapunov_def]
  exact (integrable_distAverage_sub_projEF21RandIter n hn γ hproj hproj_meas hC_meas hf hfAvg_conv
    hf_meas hgrad_meas hx0 hxStar hRX hξ_meas (P := P) t).add
    ((integrable_projEF21RandIter_distortion hX_closed hproj hproj_meas hC_meas hf hgrad_meas hx0
      hRX hξ_meas h_indep hC t).2.const_mul _)

end RandTheory

end Papers.arxiv_2505_06053
