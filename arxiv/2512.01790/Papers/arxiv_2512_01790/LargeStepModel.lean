module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard Bercu, Luis Fredes, Eméric
   Gbaguidi, "An hybrid stochastic Newton algorithm for logistic regression", arXiv:2512.01790
   (v1), https://arxiv.org/abs/2512.01790. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_01790.Examples

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# One-Dimensional Large-Step Bernoulli Model and Exponential Lower Bound

This module defines the $1$-dimensional Bernoulli logistic regression model `oneDimBernoulliModel`
with constant unit feature $\Phi_{n+1} \equiv e_0$, i.i.d. $\mathrm{Bernoulli}(1/2)$ responses
$Y_{n+1}$, true parameter $\theta = 0$, and step-scale parameters $\alpha = 0$, $\beta = 20$,
together with the two-coordinate Markov process `ceStateAt x₀ k ω` tracking
$(\widehat{\theta}_k(\omega), (S_k(\omega))_{0,0})$ from initial iterate
$\widehat{\theta}_0 = x_0 e_0$, its step-expectation identity (`integral_ceStepFn_comp`), and the
exponential lower tail bound $\mathbb{P}(S_k < \frac{4}{7} k) \le (64/65)^k$
(`measureReal_ceStateAt_lt_four_sevenths`).
-/

public section

noncomputable section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator NNReal RealInnerProductSpace

namespace Papers.arxiv_2512_01790

section LargeStepModel

/-- Unit basis vector $e_0 = (1) \in \mathbb{R}^1$. -/
def unitVec1 : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ : Fin 1 ↦ 1

theorem unitVec1_ofLp (i : Fin 1) : unitVec1.ofLp i = 1 := by rfl

theorem norm_unitVec1 : ‖unitVec1‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
  simp [unitVec1_ofLp]

theorem outerSelf_unitVec1 : outerSelf unitVec1 = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j
  fin_cases i; fin_cases j
  simp [unitVec1_ofLp]

theorem inner_unitVec1 (v : EuclideanSpace ℝ (Fin 1)) :
    ⟪v, unitVec1⟫ = v.ofLp 0 := by
  simp [unitVec1_ofLp, PiLp.inner_apply]

/-- One-dimensional logistic regression model on $\Omega = \mathbb{N} \to \mathrm{Bool}$ with
constant unit feature $\Phi_{n+1} \equiv e_0$, i.i.d. $\mathrm{Bernoulli}(1/2)$ responses
$Y_{n+1}(\omega) = \mathbf{1}_{\omega_n}$, and true parameter $\theta = 0$. -/
def oneDimBernoulliModel : LogisticRegressionModel 1 (ℕ → Bool) where
  μ := coinSeqMeasure
  isProbabilityMeasure := inferInstance
  ℱ := coinFiltration
  θ := 0
  Φ := fun _ _ ↦ unitVec1
  Y := fun n ω ↦
    match n with
    | 0 => 0
    | k + 1 => boolIndicator (ω k)
  d_Φ := 1
  stronglyMeasurable_Φ := fun _ ↦ stronglyMeasurable_const
  stronglyMeasurable_Y := fun k ↦
    ((Measurable.of_discrete (f := boolIndicator)).comp
      (measurable_coinCoord_filtration (Nat.lt_succ_self k))).stronglyMeasurable
  Y_binary := fun k ω ↦ by
    dsimp only
    rw [boolIndicator_def]
    cases ω k <;> simp
  identDistrib_pair := fun k ↦ by
    dsimp only
    let g : Bool → EuclideanSpace ℝ (Fin 1) × ℝ := fun b ↦ (unitVec1, boolIndicator b)
    have hg : Measurable g := Measurable.of_discrete
    refine ⟨(hg.comp (measurable_pi_apply k)).aemeasurable,
      (hg.comp (measurable_pi_apply 0)).aemeasurable, ?_⟩
    change coinSeqMeasure.map (g ∘ fun ω : ℕ → Bool ↦ ω k) =
      coinSeqMeasure.map (g ∘ fun ω : ℕ → Bool ↦ ω 0)
    rw [← Measure.map_map hg (measurePreserving_coinCoord k).measurable,
      ← Measure.map_map hg (measurePreserving_coinCoord 0).measurable,
      (measurePreserving_coinCoord k).map_eq, (measurePreserving_coinCoord 0).map_eq]
  indep_pair := fun k ↦ by
    rw [coinFiltration_eq]
    exact (indepFun_coinCoord_filtration k).comp
      (Measurable.of_discrete (f := fun b ↦ (unitVec1, boolIndicator b)))
      measurable_id
  condExp_Y := fun k ↦ by
    dsimp only
    have hconst : MeasurableSpace.comap (fun _ : ℕ → Bool ↦ unitVec1) inferInstance = ⊥ :=
      MeasurableSpace.comap_const _
    rw [hconst, sup_bot_eq]
    have hind_sub :
        Indep (MeasurableSpace.comap (fun ω : ℕ → Bool ↦ boolIndicator (ω k)) inferInstance)
          (coinFiltration k) coinSeqMeasure := by
      rw [coinFiltration_eq]
      exact (indepFun_coinCoord_filtration k).comp
        (Measurable.of_discrete (f := boolIndicator)) measurable_id
    have hce := condExp_indep_eq
      (Measurable.comap_le ((Measurable.of_discrete (f := boolIndicator)).comp
        ((measurable_coinCoord_filtration (Nat.lt_succ_self k)).mono
          (coinFiltration.le (k + 1)) le_rfl)))
      (coinFiltration.le k)
      (measurable_iff_comap_le.mpr le_rfl).stronglyMeasurable
      hind_sub
    have hint_Y : ∫ ω, boolIndicator (ω k) ∂coinSeqMeasure = 1 / 2 := by
      have hmp := measurePreserving_coinCoord k
      have hmap : ∫ ω, boolIndicator (ω k) ∂coinSeqMeasure =
          ∫ b, boolIndicator b ∂fairCoinMeasure := by
        rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
          Measurable.of_discrete.aestronglyMeasurable]
      rw [hmap, integral_fairCoinMeasure]
      simp [boolIndicator_def]
    filter_upwards [hce] with ω hω
    dsimp only [Function.comp_def] at hω
    rw [hω, hint_Y]
    simp [Real.sigmoid_zero]
  d_Φ_pos := zero_lt_one
  norm_Φ_le := .of_forall fun _ ↦ by rw [norm_unitVec1]
  posDef_expectedOuterΦ := by
    simp only [outerSelf_unitVec1, integral_const, probReal_univ, one_smul]
    exact Matrix.PosDef.one
  posDef_hessianG_θ := by
    simp only [inner_zero_left, logisticVar_zero, outerSelf_unitVec1, integral_const,
      probReal_univ, one_smul]
    exact Matrix.PosDef.one.smul (by norm_num)

theorem oneDimBernoulliModel_mu : oneDimBernoulliModel.μ = coinSeqMeasure := by rfl

theorem oneDimBernoulliModel_theta : oneDimBernoulliModel.θ = 0 := by rfl

theorem oneDimBernoulliModel_d_Φ : oneDimBernoulliModel.d_Φ = 1 := by rfl

theorem oneDimBernoulliModel_Phi (n : ℕ) (ω : ℕ → Bool) :
    oneDimBernoulliModel.Φ n ω = unitVec1 := by rfl

theorem oneDimBernoulliModel_Y_succ (k : ℕ) (ω : ℕ → Bool) :
    oneDimBernoulliModel.Y (k + 1) ω = boolIndicator (ω k) := by rfl

theorem oneDimBernoulliModel_hessianG :
    oneDimBernoulliModel.hessianG oneDimBernoulliModel.θ =
      (1 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [LogisticRegressionModel.hessianG_def, oneDimBernoulliModel_theta, oneDimBernoulliModel_mu]
  simp only [oneDimBernoulliModel_Phi, inner_zero_left, logisticVar_zero, outerSelf_unitVec1,
    integral_const, probReal_univ, one_smul]

/-- State $(\widehat{\theta}_k(\omega), (S_k(\omega))_{0,0})$ of `oneDimBernoulliModel` at
$\alpha = 0$, $\beta = 20$, and $\widehat{\theta}_0 = x_0 e_0$. -/
def ceStateAt (x₀ : ℝ) (k : ℕ) (ω : ℕ → Bool) : ℝ × ℝ :=
  ((thetaHat oneDimBernoulliModel 0 20 (x₀ • unitVec1) k ω).ofLp 0,
   (matS oneDimBernoulliModel 0 20 (x₀ • unitVec1) k ω) 0 0)

theorem ceStateAt_def (x₀ : ℝ) (k : ℕ) (ω : ℕ → Bool) :
    ceStateAt x₀ k ω =
      ((thetaHat oneDimBernoulliModel 0 20 (x₀ • unitVec1) k ω).ofLp 0,
       (matS oneDimBernoulliModel 0 20 (x₀ • unitVec1) k ω) 0 0) := by rfl

/-- Deterministic one-step Markov transition map for `ceStateAt`. -/
def ceStepFn (st : ℝ × ℝ) (b : Bool) : ℝ × ℝ :=
  let p := Real.sigmoid st.1
  let y := boolIndicator b
  let c := 20 * (p - y) ^ 2
  let sNext := st.2 + c
  (st.1 - (p - y) / sNext, sNext)

theorem ceStepFn_def (st : ℝ × ℝ) (b : Bool) :
    ceStepFn st b =
      (st.1 - (Real.sigmoid st.1 - boolIndicator b) /
          (st.2 + 20 * (Real.sigmoid st.1 - boolIndicator b) ^ 2),
        st.2 + 20 * (Real.sigmoid st.1 - boolIndicator b) ^ 2) := by rfl

private lemma hsnaStep_oneDim_spec (st : HSNAState 1) (hs_ge1 : 1 ≤ st.matS 0 0)
    (hinv : st.matSInv 0 0 = (st.matS 0 0)⁻¹) (b : Bool) :
    let st' := hsnaStep 0 20 st unitVec1 (boolIndicator b)
    (st'.theta.ofLp 0, st'.matS 0 0) = ceStepFn (st.theta.ofLp 0, st.matS 0 0) b ∧
      1 ≤ st'.matS 0 0 ∧ st'.matSInv 0 0 = (st'.matS 0 0)⁻¹ := by
  intro st'
  have hs_pos : 0 < st.matS 0 0 := by linarith
  have hs_ne : st.matS 0 0 ≠ 0 := hs_pos.ne'
  have hs'_eq : st'.matS 0 0 =
      st.matS 0 0 + 20 * (Real.sigmoid (st.theta.ofLp 0) - boolIndicator b) ^ 2 := by
    simp [st', hsnaStep_def, outerSelf_unitVec1, inner_unitVec1]
  have hs'_ge1 : 1 ≤ st'.matS 0 0 := by
    rw [hs'_eq]
    nlinarith [sq_nonneg (Real.sigmoid (st.theta.ofLp 0) - boolIndicator b)]
  have hs'_pos : 0 < st'.matS 0 0 := by linarith
  have hinv' : st'.matSInv 0 0 = (st'.matS 0 0)⁻¹ := by
    have hmatSInv_def : st'.matSInv =
        shermanMorrisonInv st.matSInv
          (20 * (Real.sigmoid (st.theta.ofLp 0) - boolIndicator b) ^ 2) unitVec1 := by
      simp [st', hsnaStep_def, inner_unitVec1]
    rw [hmatSInv_def, shermanMorrisonInv_def, shermanMorrisonGain_def, outerSelf_unitVec1]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
      Fin.sum_univ_one, smul_eq_mul, unitVec1_ofLp, mul_one, hinv]
    have hden_ne : 1 + 20 * (Real.sigmoid (st.theta.ofLp 0) - boolIndicator b) ^ 2 *
        (st.matS 0 0)⁻¹ ≠ 0 := by positivity
    field_simp [hs_ne, hden_ne, hs'_pos.ne']
    rw [hs'_eq]
    ring
  refine ⟨?_, hs'_ge1, hinv'⟩
  refine Prod.ext ?_ ?_
  · have htheta_step : st'.theta.ofLp 0 =
        st.theta.ofLp 0 -
          st'.matSInv 0 0 * (Real.sigmoid (st.theta.ofLp 0) - boolIndicator b) := by
      dsimp only [st']; rw [hsnaStep_def]
      simp [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, unitVec1_ofLp]
      ring
    dsimp only [ceStepFn]
    rw [htheta_step, hinv', hs'_eq, div_eq_inv_mul]
  · simp [hs'_eq, ceStepFn]

theorem ceStateAt_zero (x₀ : ℝ) (ω : ℕ → Bool) :
    ceStateAt x₀ 0 ω = (x₀, 1) := by
  ext <;> simp [ceStateAt_def, thetaHat_def, matS_def, hsnaSeq_zero, hsnaInit_def, unitVec1_ofLp]

theorem ceStateAt_succ_and_inv (x₀ : ℝ) (k : ℕ) (ω : ℕ → Bool) :
    ceStateAt x₀ (k + 1) ω = ceStepFn (ceStateAt x₀ k ω) (ω k) ∧
      1 ≤ (ceStateAt x₀ k ω).2 ∧
      (matSInv oneDimBernoulliModel 0 20 (x₀ • unitVec1) k ω) 0 0 =
        ((ceStateAt x₀ k ω).2)⁻¹ := by
  induction k with
  | zero =>
    have h0 : ceStateAt x₀ 0 ω = (x₀, 1) := ceStateAt_zero x₀ ω
    have hinit_inv : (hsnaSeq oneDimBernoulliModel 0 20 (x₀ • unitVec1) 0 ω).matSInv 0 0 =
        ((hsnaSeq oneDimBernoulliModel 0 20 (x₀ • unitVec1) 0 ω).matS 0 0)⁻¹ := by
      simp [hsnaSeq_zero, hsnaInit_def]
    have hstep := hsnaStep_oneDim_spec
      (hsnaSeq oneDimBernoulliModel 0 20 (x₀ • unitVec1) 0 ω)
      (by simp [hsnaSeq_zero, hsnaInit_def]) hinit_inv (ω 0)
    refine ⟨?_, by simp [h0], by simp [h0, matSInv_def, hsnaSeq_zero, hsnaInit_def]⟩
    simpa [ceStateAt_def, thetaHat_def, matS_def, hsnaSeq_succ,
      oneDimBernoulliModel_Phi, oneDimBernoulliModel_Y_succ] using hstep.1
  | succ k ih =>
    obtain ⟨_, hs_ge1, hinv⟩ := ih
    have hstep_k := hsnaStep_oneDim_spec
      (hsnaSeq oneDimBernoulliModel 0 20 (x₀ • unitVec1) k ω) hs_ge1 hinv (ω k)
    have hs1_ge1 : 1 ≤ (ceStateAt x₀ (k + 1) ω).2 := by
      simpa [ceStateAt_def, matS_def, hsnaSeq_succ,
        oneDimBernoulliModel_Phi, oneDimBernoulliModel_Y_succ] using hstep_k.2.1
    have hinv1 : (matSInv oneDimBernoulliModel 0 20 (x₀ • unitVec1) (k + 1) ω) 0 0 =
        ((ceStateAt x₀ (k + 1) ω).2)⁻¹ := by
      simpa [ceStateAt_def, matS_def, matSInv_def, hsnaSeq_succ,
        oneDimBernoulliModel_Phi, oneDimBernoulliModel_Y_succ] using hstep_k.2.2
    have hstep_k1 := hsnaStep_oneDim_spec
      (hsnaSeq oneDimBernoulliModel 0 20 (x₀ • unitVec1) (k + 1) ω) hs1_ge1 hinv1 (ω (k + 1))
    refine ⟨?_, hs1_ge1, hinv1⟩
    simpa [ceStateAt_def, thetaHat_def, matS_def, hsnaSeq_succ,
      oneDimBernoulliModel_Phi, oneDimBernoulliModel_Y_succ] using hstep_k1.1

theorem measurable_ceStepFn_pair :
    Measurable fun p : (ℝ × ℝ) × Bool ↦ ceStepFn p.1 p.2 := by
  refine measurable_prod_bool ceStepFn ?_ ?_
  · dsimp only [ceStepFn]
    simp only [boolIndicator_true]
    fun_prop
  · dsimp only [ceStepFn]
    simp only [boolIndicator_false]
    fun_prop

theorem measurable_ceStateAt (x₀ : ℝ) (k : ℕ) :
    Measurable[coinFiltration k] (ceStateAt x₀ k) := by
  induction k with
  | zero =>
    have h0 : ceStateAt x₀ 0 = fun _ ↦ (x₀, 1) := funext fun ω ↦ ceStateAt_zero x₀ ω
    rw [h0]
    exact measurable_const
  | succ k ih =>
    have hfn : ceStateAt x₀ (k + 1) = fun ω ↦ ceStepFn (ceStateAt x₀ k ω) (ω k) :=
      funext fun ω ↦ (ceStateAt_succ_and_inv x₀ k ω).1
    rw [hfn]
    have hprev : Measurable[coinFiltration (k + 1)] (ceStateAt x₀ k) :=
      ih.mono (coinFiltration.mono (Nat.le_succ k)) le_rfl
    have hcur : Measurable[coinFiltration (k + 1)] (fun ω : ℕ → Bool ↦ ω k) :=
      measurable_coinCoord_filtration (Nat.lt_succ_self k)
    exact measurable_ceStepFn_pair.comp (hprev.prodMk hcur)

theorem measurable_ceStateAt_ambient (x₀ : ℝ) (k : ℕ) : Measurable (ceStateAt x₀ k) :=
  (measurable_ceStateAt x₀ k).mono (coinFiltration.le k) le_rfl

theorem ceStateAt_bound (x₀ : ℝ) (k : ℕ) (ω : ℕ → Bool) :
    |(ceStateAt x₀ k ω).1| ≤ (k : ℝ) + |x₀| ∧ 1 ≤ (ceStateAt x₀ k ω).2 := by
  induction k with
  | zero =>
    rw [ceStateAt_zero]
    simp
  | succ k ih =>
    obtain ⟨hx_bnd, _⟩ := ih
    obtain ⟨hstep, _, _⟩ := ceStateAt_succ_and_inv x₀ k ω
    have hs1_ge1 : 1 ≤ (ceStateAt x₀ (k + 1) ω).2 := by
      rw [hstep]
      dsimp only [ceStepFn]
      nlinarith [sq_nonneg (Real.sigmoid (ceStateAt x₀ k ω).1 - boolIndicator (ω k)),
        (ceStateAt_succ_and_inv x₀ k ω).2.1]
    refine ⟨?_, hs1_ge1⟩
    rw [hstep]
    dsimp only [ceStepFn]
    set p := Real.sigmoid (ceStateAt x₀ k ω).1
    set y := boolIndicator (ω k)
    have hp0 : 0 ≤ p := Real.sigmoid_nonneg _
    have hp1 : p ≤ 1 := Real.sigmoid_le_one _
    have hy0 : 0 ≤ y := by dsimp only [y]; cases ω k <;> simp
    have hy1 : y ≤ 1 := by dsimp only [y]; cases ω k <;> simp
    have hpy_le1 : |p - y| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hs_pos : 0 < (ceStateAt x₀ k ω).2 + 20 * (p - y) ^ 2 := by
      have := (ceStateAt_succ_and_inv x₀ k ω).2.1
      positivity
    have hstep_le1 : |(p - y) / ((ceStateAt x₀ k ω).2 + 20 * (p - y) ^ 2)| ≤ 1 := by
      have hs1 := (ceStateAt_succ_and_inv x₀ k ω).2.1
      rw [abs_div, abs_of_pos hs_pos, div_le_one hs_pos]
      nlinarith [sq_nonneg (p - y)]
    calc |(ceStateAt x₀ k ω).1 - (p - y) / ((ceStateAt x₀ k ω).2 + 20 * (p - y) ^ 2)|
        ≤ |(ceStateAt x₀ k ω).1| + |(p - y) / ((ceStateAt x₀ k ω).2 + 20 * (p - y) ^ 2)| :=
          abs_sub _ _
      _ ≤ ((k : ℝ) + |x₀|) + 1 := add_le_add hx_bnd hstep_le1
      _ = ((k + 1 : ℕ) : ℝ) + |x₀| := by push_cast; ring

theorem integral_coinFiltration_mul_step_eq {α : Type*} [MeasurableSpace α]
    [TopologicalSpace α] [T1Space α] [TopologicalSpace.PseudoMetrizableSpace α]
    {k : ℕ} (F : (ℕ → Bool) → α)
    (hF_meas : Measurable[coinFiltration k] F)
    (hF_sm : StronglyMeasurable[coinFiltration k] F)
    (g : α → Bool → ℝ) (hg_meas : Measurable fun p : α × Bool ↦ g p.1 p.2)
    (hg_int : Integrable (fun ω ↦ g (F ω) (ω k)) coinSeqMeasure) :
    ∫ ω, g (F ω) (ω k) ∂coinSeqMeasure =
      ∫ ω, ((1 / 2 : ℝ) * (g (F ω) true + g (F ω) false)) ∂coinSeqMeasure := by
  have hF_amb : Measurable F := hF_meas.mono (coinFiltration.le k) le_rfl
  have hind : IndepFun F (fun ω : ℕ → Bool ↦ ω k) coinSeqMeasure := by
    have h := (indepFun_coinCoord_filtration k).symm
    let projK : (Finset.range k → Bool) → α := fun f ↦
      F (fun n ↦ if hn : n ∈ Finset.range k then f ⟨n, hn⟩ else false)
    have hfactor : F = projK ∘ (fun ω : ℕ → Bool ↦ fun j : Finset.range k ↦ ω j.1) := by
      funext ω
      exact stronglyMeasurable_coinFiltration_dependsOn hF_sm fun n hn ↦ by simp [hn]
    have hprojK_meas : Measurable projK := by
      have hmap_in : Measurable (fun (f : Finset.range k → Bool) (n : ℕ) ↦
          if hn : n ∈ Finset.range k then f ⟨n, hn⟩ else false) := by
        refine Measurable.of_eval fun n ↦ ?_
        by_cases hn : n ∈ Finset.range k
        · simp only [hn, ↓reduceDIte]
          exact measurable_pi_apply (⟨n, hn⟩ : Finset.range k)
        · simp only [hn, ↓reduceDIte]
          exact measurable_const
      exact hF_amb.comp hmap_in
    rw [hfactor]
    exact h.comp hprojK_meas measurable_id
  have hmap : coinSeqMeasure.map (fun ω ↦ (F ω, ω k)) =
      (coinSeqMeasure.map F).prod fairCoinMeasure := by
    rw [hind.map_prod_eq_prod_map_map hF_amb.aemeasurable (measurable_pi_apply k).aemeasurable,
      (measurePreserving_coinCoord k).map_eq]
  have hmeas_avg : Measurable (fun a : α ↦ (1 / 2 : ℝ) * (g a true + g a false)) := by
    have ht : Measurable (fun a : α ↦ g a true) :=
      hg_meas.comp (measurable_id.prodMk measurable_const)
    have hf : Measurable (fun a : α ↦ g a false) :=
      hg_meas.comp (measurable_id.prodMk measurable_const)
    exact (ht.add hf).const_mul (1 / 2)
  calc ∫ ω, g (F ω) (ω k) ∂coinSeqMeasure
      = ∫ p, g p.1 p.2 ∂(coinSeqMeasure.map (fun ω ↦ (F ω, ω k))) :=
        (integral_map (hF_amb.prodMk (measurable_pi_apply k)).aemeasurable
          hg_meas.aestronglyMeasurable).symm
    _ = ∫ p, g p.1 p.2 ∂((coinSeqMeasure.map F).prod fairCoinMeasure) := by rw [hmap]
    _ = ∫ a, (∫ b, g a b ∂fairCoinMeasure) ∂(coinSeqMeasure.map F) := by
        refine integral_prod _ ?_
        rw [← hmap]
        exact (integrable_map_measure hg_meas.aestronglyMeasurable
          (hF_amb.prodMk (measurable_pi_apply k)).aemeasurable).mpr
          (by simpa [Function.comp_def] using hg_int)
    _ = ∫ a, ((1 / 2 : ℝ) * (g a true + g a false)) ∂(coinSeqMeasure.map F) := by
        refine integral_congr_ae (ae_of_all _ fun a ↦ ?_)
        exact integral_fairCoinMeasure (fun b ↦ g a b)
    _ = ∫ ω, ((1 / 2 : ℝ) * (g (F ω) true + g (F ω) false)) ∂coinSeqMeasure :=
        integral_map hF_amb.aemeasurable hmeas_avg.aestronglyMeasurable

theorem integral_ceStepFn_comp (x₀ : ℝ) (k : ℕ) (g : ℝ × ℝ → ℝ) (hg_cont : Continuous g)
    (hg_int : Integrable (fun ω ↦ g (ceStateAt x₀ (k + 1) ω)) coinSeqMeasure) :
    ∫ ω, g (ceStateAt x₀ (k + 1) ω) ∂coinSeqMeasure =
      ∫ ω, ((1 / 2 : ℝ) * (g (ceStepFn (ceStateAt x₀ k ω) true) +
        g (ceStepFn (ceStateAt x₀ k ω) false))) ∂coinSeqMeasure := by
  have h1 : (fun ω ↦ g (ceStateAt x₀ (k + 1) ω)) =
      fun ω ↦ g (ceStepFn (ceStateAt x₀ k ω) (ω k)) :=
    funext fun ω ↦ congrArg g (ceStateAt_succ_and_inv x₀ k ω).1
  rw [h1]
  have hmeas_k := measurable_ceStateAt x₀ k
  have hg_pair : Measurable (fun p : (ℝ × ℝ) × Bool ↦ g (ceStepFn p.1 p.2)) :=
    hg_cont.measurable.comp measurable_ceStepFn_pair
  exact integral_coinFiltration_mul_step_eq (ceStateAt x₀ k) hmeas_k hmeas_k.stronglyMeasurable
    (fun st b ↦ g (ceStepFn st b)) hg_pair (by simpa [← h1] using hg_int)

private lemma integral_exp_neg_ceStateAt_le (x₀ : ℝ) (k : ℕ) :
    ∫ ω, Real.exp (-(ceStateAt x₀ k ω).2) ∂coinSeqMeasure ≤ (11 / 20 : ℝ) ^ k := by
  induction k with
  | zero =>
    have h0 : ∀ ω, (ceStateAt x₀ 0 ω).2 = 1 := fun ω ↦ by rw [ceStateAt_zero]
    simp only [h0, pow_zero, integral_const, probReal_univ, one_smul]
    exact Real.exp_le_one_iff.mpr (by norm_num)
  | succ k ih =>
    have hint1 : Integrable (fun ω ↦ Real.exp (-(ceStateAt x₀ (k + 1) ω).2)) coinSeqMeasure := by
      refine Integrable.of_bound
        (((by fun_prop : Continuous fun st : ℝ × ℝ ↦ Real.exp (-st.2)).measurable).comp
          (measurable_ceStateAt_ambient x₀ (k + 1))).aestronglyMeasurable
        1 (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      linarith [(ceStateAt_bound x₀ (k + 1) ω).2]
    rw [integral_ceStepFn_comp x₀ k (fun st : ℝ × ℝ ↦ Real.exp (-st.2)) (by fun_prop) hint1]
    have hstep_pt : ∀ ω,
        (1 / 2 : ℝ) * (Real.exp (-(ceStepFn (ceStateAt x₀ k ω) true).2) +
          Real.exp (-(ceStepFn (ceStateAt x₀ k ω) false).2)) ≤
        (11 / 20 : ℝ) * Real.exp (-(ceStateAt x₀ k ω).2) := by
      intro ω
      dsimp only [ceStepFn]
      simp only [boolIndicator_true, boolIndicator_false]
      set p := Real.sigmoid (ceStateAt x₀ k ω).1
      set s := (ceStateAt x₀ k ω).2
      rw [neg_add, Real.exp_add, neg_add, Real.exp_add]
      have hmax : (1 / 4 : ℝ) ≤ p ^ 2 ∨ (1 / 4 : ℝ) ≤ (1 - p) ^ 2 := by
        by_cases hp : p ≤ 1 / 2
        · right; nlinarith
        · left; nlinarith
      have hexp5 : Real.exp (-5) ≤ 1 / 10 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 5) (by norm_num)]
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
        have h32 : (32 : ℝ) ≤ Real.exp 5 := by
          calc (32 : ℝ) = (2 : ℝ) ^ 5 := by norm_num
            _ ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ zero_le_two h2 5
            _ = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
        linarith
      have hsum_le : Real.exp (-(20 * (p - 1) ^ 2)) + Real.exp (-(20 * (p - 0) ^ 2)) ≤ 11 / 10 := by
        rcases hmax with h1 | h2
        · have he1 : Real.exp (-(20 * (p - 1) ^ 2)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (p - 1)])
          have he2 : Real.exp (-(20 * (p - 0) ^ 2)) ≤ Real.exp (-5) :=
            Real.exp_le_exp.mpr (by nlinarith)
          linarith
        · have he1 : Real.exp (-(20 * (p - 1) ^ 2)) ≤ Real.exp (-5) :=
            Real.exp_le_exp.mpr (by nlinarith)
          have he2 : Real.exp (-(20 * (p - 0) ^ 2)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (p - 0)])
          linarith
      have hs_pos : 0 < Real.exp (-s) := Real.exp_pos (-s)
      calc (1 / 2 : ℝ) * (Real.exp (-s) * Real.exp (-(20 * (p - 1) ^ 2)) +
            Real.exp (-s) * Real.exp (-(20 * (p - 0) ^ 2)))
          = (1 / 2 : ℝ) * (Real.exp (-(20 * (p - 1) ^ 2)) +
              Real.exp (-(20 * (p - 0) ^ 2))) * Real.exp (-s) := by ring
        _ ≤ (1 / 2 : ℝ) * (11 / 10) * Real.exp (-s) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hsum_le (by norm_num)) hs_pos.le
        _ = (11 / 20 : ℝ) * Real.exp (-s) := by ring
    have hint_k : Integrable (fun ω ↦ Real.exp (-(ceStateAt x₀ k ω).2)) coinSeqMeasure := by
      refine Integrable.of_bound
        (((by fun_prop : Continuous fun st : ℝ × ℝ ↦ Real.exp (-st.2)).measurable).comp
          (measurable_ceStateAt_ambient x₀ k)).aestronglyMeasurable
        1 (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      linarith [(ceStateAt_bound x₀ k ω).2]
    calc ∫ ω, ((1 / 2 : ℝ) * (Real.exp (-(ceStepFn (ceStateAt x₀ k ω) true).2) +
            Real.exp (-(ceStepFn (ceStateAt x₀ k ω) false).2))) ∂coinSeqMeasure
        ≤ ∫ ω, ((11 / 20 : ℝ) * Real.exp (-(ceStateAt x₀ k ω).2)) ∂coinSeqMeasure := by
          refine integral_mono ?_ (hint_k.const_mul _) hstep_pt
          have hcont_avg : Continuous fun st : ℝ × ℝ ↦
              (1 / 2 : ℝ) * (Real.exp (-(ceStepFn st true).2) +
                Real.exp (-(ceStepFn st false).2)) := by
            dsimp only [ceStepFn]
            simp only [boolIndicator_true, boolIndicator_false]
            fun_prop
          refine Integrable.of_bound
            (hcont_avg.measurable.comp (measurable_ceStateAt_ambient x₀ k)).aestronglyMeasurable
            2 (ae_of_all _ fun ω ↦ ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          have h1 : Real.exp (-(ceStepFn (ceStateAt x₀ k ω) true).2) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            dsimp only [ceStepFn]
            linarith [(ceStateAt_bound x₀ k ω).2,
              sq_nonneg (Real.sigmoid (ceStateAt x₀ k ω).1 - boolIndicator true)]
          have h2 : Real.exp (-(ceStepFn (ceStateAt x₀ k ω) false).2) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            dsimp only [ceStepFn]
            linarith [(ceStateAt_bound x₀ k ω).2,
              sq_nonneg (Real.sigmoid (ceStateAt x₀ k ω).1 - boolIndicator false)]
          linarith
      _ = (11 / 20 : ℝ) * ∫ ω, Real.exp (-(ceStateAt x₀ k ω).2) ∂coinSeqMeasure :=
          integral_const_mul _ _
      _ ≤ (11 / 20 : ℝ) * (11 / 20 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (11 / 20 : ℝ) ^ (k + 1) := by ring

theorem measureReal_ceStateAt_lt_four_sevenths (x₀ : ℝ) (k : ℕ) :
    coinSeqMeasure.real {ω | (ceStateAt x₀ k ω).2 < (4 / 7 : ℝ) * (k : ℝ)} ≤ (64 / 65 : ℝ) ^ k := by
  have hint : Integrable (fun ω ↦ Real.exp (-(ceStateAt x₀ k ω).2)) coinSeqMeasure := by
    refine Integrable.of_bound
      (((by fun_prop : Continuous fun st : ℝ × ℝ ↦ Real.exp (-st.2)).measurable).comp
        (measurable_ceStateAt_ambient x₀ k)).aestronglyMeasurable
      1 (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    linarith [(ceStateAt_bound x₀ k ω).2]
  let bad : Set (ℕ → Bool) := {ω | (ceStateAt x₀ k ω).2 < (4 / 7 : ℝ) * (k : ℝ)}
  have hbad_meas : MeasurableSet bad := by
    have hmeas : Measurable (fun ω ↦ (ceStateAt x₀ k ω).2) :=
      ((by fun_prop : Continuous fun st : ℝ × ℝ ↦ st.2).measurable).comp
        (measurable_ceStateAt_ambient x₀ k)
    exact measurableSet_lt hmeas measurable_const
  have hpt_ind : ∀ ω, bad.indicator (fun _ ↦ Real.exp (-(4 / 7 : ℝ) * (k : ℝ))) ω ≤
      Real.exp (-(ceStateAt x₀ k ω).2) := by
    intro ω
    by_cases hω : ω ∈ bad
    · simp only [bad, Set.indicator_of_mem hω, Set.mem_ofPred_eq] at hω ⊢
      exact Real.exp_le_exp.mpr (by linarith)
    · simp only [Set.indicator_of_notMem hω]
      exact (Real.exp_pos _).le
  have hmarkov : Real.exp (-(4 / 7 : ℝ) * (k : ℝ)) * coinSeqMeasure.real bad ≤
      ∫ ω, Real.exp (-(ceStateAt x₀ k ω).2) ∂coinSeqMeasure := by
    have h1 := integral_mono ((integrable_const _).indicator hbad_meas) hint hpt_ind
    rwa [integral_indicator_const _ hbad_meas, smul_eq_mul, mul_comm] at h1
  have hmeas_le : coinSeqMeasure.real bad ≤
      Real.exp ((4 / 7 : ℝ) * (k : ℝ)) * (11 / 20 : ℝ) ^ k := by
    have h1 := (le_div_iff₀' (Real.exp_pos _)).mpr hmarkov
    calc coinSeqMeasure.real bad
        ≤ (∫ ω, Real.exp (-(ceStateAt x₀ k ω).2) ∂coinSeqMeasure) /
            Real.exp (-(4 / 7 : ℝ) * (k : ℝ)) := h1
      _ ≤ (11 / 20 : ℝ) ^ k / Real.exp (-(4 / 7 : ℝ) * (k : ℝ)) :=
          div_le_div_of_nonneg_right (integral_exp_neg_ceStateAt_le x₀ k) (Real.exp_pos _).le
      _ = Real.exp ((4 / 7 : ℝ) * (k : ℝ)) * (11 / 20 : ℝ) ^ k := by
          rw [div_eq_mul_inv, ← Real.exp_neg]
          ring_nf
  have hexp_base : Real.exp (4 / 7 : ℝ) * (11 / 20 : ℝ) ≤ 64 / 65 := by
    have he1 : Real.exp 1 ≤ 272 / 100 := by linarith [Real.exp_one_lt_d9]
    have he4 : Real.exp 4 ≤ (272 / 100 : ℝ) ^ 4 := by
      calc Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ (272 / 100 : ℝ) ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le he1 4
    have he47 : Real.exp (4 / 7 : ℝ) ≤ (64 / 65 : ℝ) * (20 / 11 : ℝ) := by
      have h7 : (Real.exp (4 / 7 : ℝ)) ^ 7 ≤ ((64 / 65 : ℝ) * (20 / 11 : ℝ)) ^ 7 := by
        rw [← Real.exp_nat_mul]
        norm_num
        linarith
      by_contra hlt
      push Not at hlt
      have hpow := pow_lt_pow_left₀ hlt (by positivity) (by decide : 7 ≠ 0)
      linarith
    linarith
  calc coinSeqMeasure.real bad
      ≤ Real.exp ((4 / 7 : ℝ) * (k : ℝ)) * (11 / 20 : ℝ) ^ k := hmeas_le
    _ = (Real.exp (4 / 7 : ℝ) * (11 / 20 : ℝ)) ^ k := by
        rw [mul_pow, ← Real.exp_nat_mul]
        ring_nf
    _ ≤ (64 / 65 : ℝ) ^ k :=
        pow_le_pow_left₀ (by positivity) hexp_base k

end LargeStepModel

end Papers.arxiv_2512_01790

end
