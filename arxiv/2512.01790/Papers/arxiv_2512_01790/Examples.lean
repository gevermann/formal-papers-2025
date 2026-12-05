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

public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2512_01790.QuadraticStrongLaw

/-!
# Concrete Bernoulli Product Space and Two-Dimensional Model Witness

This module constructs the canonical fair-coin product probability space on
$\Omega = \mathbb{N} \to \mathrm{Bool}$ and a concrete non-degenerate $2$-dimensional logistic
regression model instantiating `LogisticRegressionModel` and verifying the joint consistency of
the hypotheses of Theorems 3.1–3.4 of Bernard Bercu, Luis Fredes, and Eméric Gbaguidi,
*"An hybrid stochastic Newton algorithm for logistic regression"* (`arXiv:2512.01790v1`):

1. **Fair-coin product probability space (`BernoulliProductSpace`)**:
   defines `fairCoinMeasure` on `Bool`, the infinite product measure `coinSeqMeasure` on
   $\Omega = \mathbb{N} \to \mathrm{Bool}$, the coordinate filtration `coinFiltration`, the
   $\{0, 1\}$-valued indicator `boolIndicator`, and independence / measurability / Fubini lemmas.
2. **Two-dimensional non-degenerate logistic regression witness
   (`exists_logisticRegressionModel_witness`)**:
   on $\Omega = \mathbb{N} \to \mathrm{Bool}$ with $d = 2$, basis features
   $\Phi_{n+1}(\omega) \in \{e_0, e_1\}$, independent $\mathrm{Bernoulli}(1/2)$ responses
   $Y_{n+1}(\omega) \in \{0, 1\}$, and true parameter $\theta = 0$, every field of
   `LogisticRegressionModel 2 Ω` holds with $d_\Phi = 1$,
   $\mathbb{E}[\Phi \Phi^T] = \frac{1}{2} I_2 \succ 0$, and
   $\nabla^2 G(0) = \frac{1}{8} I_2 \succ 0$.
-/

public section

noncomputable section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator NNReal RealInnerProductSpace

namespace Papers.arxiv_2512_01790

section BernoulliProductSpace

/-- Fair-coin probability measure on `Bool` assigning mass $1/2$ to `true` and `false`. -/
def fairCoinMeasure : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)

theorem fairCoinMeasure_def :
    fairCoinMeasure = (2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false) := by rfl

instance instIsProbabilityMeasureFairCoinMeasure : IsProbabilityMeasure fairCoinMeasure where
  measure_univ := by
    simp [fairCoinMeasure_def, ENNReal.inv_two_add_inv_two]

theorem integral_fairCoinMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Bool → E) :
    ∫ b, f b ∂fairCoinMeasure = (1 / 2 : ℝ) • (f true + f false) := by
  rw [fairCoinMeasure_def, integral_smul_measure,
    integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_dirac, integral_dirac]
  simp [ENNReal.toReal_inv, ENNReal.toReal_ofNat]

theorem measurable_prod_bool {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (f : X → Bool → Y) (ht : Measurable fun x ↦ f x true)
    (hf : Measurable fun x ↦ f x false) :
    Measurable fun p : X × Bool ↦ f p.1 p.2 := by
  have hfun : (fun p : X × Bool ↦ f p.1 p.2) =
      fun p ↦ if p.2 = true then f p.1 true else f p.1 false := by
    ext ⟨x, b⟩
    cases b <;> rfl
  rw [hfun]
  exact Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const)
    (ht.comp measurable_fst) (hf.comp measurable_fst)

/-- Binary indicator in $\{0, 1\} \subset \mathbb{R}$. -/
def boolIndicator (b : Bool) : ℝ :=
  if b then 1 else 0

theorem boolIndicator_def (b : Bool) :
    boolIndicator b = if b then 1 else 0 := by rfl

@[simp]
theorem boolIndicator_true : boolIndicator true = 1 := by rfl

@[simp]
theorem boolIndicator_false : boolIndicator false = 0 := by rfl

/-- Infinite product of fair-coin measures on $\Omega = \mathbb{N} \to \mathrm{Bool}$. -/
def coinSeqMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ ↦ fairCoinMeasure

theorem coinSeqMeasure_def :
    coinSeqMeasure = Measure.infinitePi fun _ : ℕ ↦ fairCoinMeasure := by rfl

instance instIsProbabilityMeasureCoinSeqMeasure : IsProbabilityMeasure coinSeqMeasure := by
  rw [coinSeqMeasure_def]
  infer_instance

/-- Canonical filtration $\mathcal{F}_n = \sigma(\omega_0, \dots, \omega_{n-1})$ on
$\mathbb{N} \to \mathrm{Bool}$. -/
def coinFiltration : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)) where
  seq n := MeasurableSpace.comap
    (fun ω : ℕ → Bool ↦ fun k : Finset.range n ↦ ω k.1) inferInstance
  mono' m n hmn := by
    dsimp only
    let proj : (Finset.range n → Bool) → (Finset.range m → Bool) :=
      fun f k ↦ f ⟨k.1, Finset.mem_range.mpr
        (lt_of_lt_of_le (Finset.mem_range.mp k.2) hmn)⟩
    have hcomp : (fun ω : ℕ → Bool ↦ fun k : Finset.range m ↦ ω k.1) =
        proj ∘ (fun ω : ℕ → Bool ↦ fun k : Finset.range n ↦ ω k.1) := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (by fun_prop : Measurable proj).comap_le
  le' _ := Measurable.comap_le (by fun_prop)

theorem coinFiltration_eq (n : ℕ) :
    coinFiltration n =
      MeasurableSpace.comap (fun ω : ℕ → Bool ↦ fun k : Finset.range n ↦ ω k.1)
        inferInstance := by rfl

theorem stronglyMeasurable_coinFiltration_dependsOn {α : Type*} [TopologicalSpace α]
    [T1Space α] [TopologicalSpace.PseudoMetrizableSpace α]
    {k : ℕ} {f : (ℕ → Bool) → α} (hf : StronglyMeasurable[coinFiltration k] f)
    {x y : ℕ → Bool} (hxy : ∀ j ∈ Finset.range k, x j = y j) : f x = f y := by
  rw [coinFiltration_eq] at hf
  exact hf.dependsOn_of_piFinset (s := Finset.range k) fun j hj ↦
    hxy j (by simpa only [Finset.mem_coe] using hj)

theorem iIndepFun_coinCoord :
    iIndepFun (fun (i : ℕ) (ω : ℕ → Bool) ↦ ω i) coinSeqMeasure := by
  rw [coinSeqMeasure_def]
  exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ fairCoinMeasure) (X := fun _ b ↦ b)
    (fun _ ↦ measurable_id)

theorem measurable_coinCoord_filtration {k n : ℕ} (hkn : k < n) :
    Measurable[coinFiltration n] (fun ω : ℕ → Bool ↦ ω k) := by
  change Measurable[MeasurableSpace.comap
    (fun ω : ℕ → Bool ↦ fun j : Finset.range n ↦ ω j.1) inferInstance] (fun ω : ℕ → Bool ↦ ω k)
  let evalK : (Finset.range n → Bool) → Bool := fun f ↦ f ⟨k, Finset.mem_range.mpr hkn⟩
  have hcomp : (fun ω : ℕ → Bool ↦ ω k) =
      evalK ∘ (fun ω : ℕ → Bool ↦ fun j : Finset.range n ↦ ω j.1) := rfl
  rw [hcomp]
  exact (by fun_prop : Measurable evalK).comp (Measurable.of_comap_le le_rfl)

theorem indepFun_coinCoord_filtration (n : ℕ) :
    IndepFun (fun ω : ℕ → Bool ↦ ω n)
      (fun ω : ℕ → Bool ↦ fun k : Finset.range n ↦ ω k.1) coinSeqMeasure := by
  have hind := iIndepFun_coinCoord.indepFun_finset {n} (Finset.range n) (by simp)
    (fun _ ↦ measurable_pi_apply _)
  let evalN : (({n} : Finset ℕ) → Bool) → Bool := fun f ↦ f ⟨n, Finset.mem_singleton_self n⟩
  have hcomp : (fun ω : ℕ → Bool ↦ ω n) =
      evalN ∘ (fun ω : ℕ → Bool ↦ fun k : ({n} : Finset ℕ) ↦ ω k.1) := rfl
  rw [hcomp]
  exact hind.comp (by fun_prop : Measurable evalN) measurable_id

theorem measurePreserving_coinCoord (n : ℕ) :
    MeasurePreserving (fun ω : ℕ → Bool ↦ ω n) coinSeqMeasure fairCoinMeasure := by
  rw [coinSeqMeasure_def]
  exact measurePreserving_eval_infinitePi (fun _ : ℕ ↦ fairCoinMeasure) n

end BernoulliProductSpace

section TwoDimWitness

/-- Feature vector in $\mathbb{R}^2$ selecting $e_1$ if $b = \mathrm{true}$ and $e_0$ if
$b = \mathrm{false}$. -/
private def basisFeature2 (b : Bool) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ if i = (if b then 1 else 0) then 1 else 0

private lemma norm_basisFeature2 (b : Bool) : ‖basisFeature2 b‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  cases b <;> simp [basisFeature2]

private lemma expected_outerSelf_basisFeature2 :
    (∫ b, outerSelf (basisFeature2 b) ∂fairCoinMeasure) =
      (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [integral_fairCoinMeasure (fun b ↦ outerSelf (basisFeature2 b))]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [basisFeature2, outerSelf_def, Matrix.vecMulVec]

/-- **Joint non-vacuity witness for `LogisticRegressionModel` and Theorems 3.1–3.4**:
constructs a concrete $2$-dimensional logistic regression model on
$\Omega = \mathbb{N} \to \mathrm{Bool}$ with uniform random basis features
$\Phi_{n+1}(\omega) \in \{e_0, e_1\}$, independent $\mathrm{Bernoulli}(1/2)$ responses
$Y_{n+1}(\omega) \in \{0, 1\}$, and true parameter $\theta = 0$, satisfying Assumptions 2.1–2.2
with $d_\Phi = 1$, $\mathbb{E}[\Phi \Phi^T] = \frac{1}{2} I_2 \succ 0$, and
$\nabla^2 G(0) = \frac{1}{8} I_2 \succ 0$. -/
theorem exists_logisticRegressionModel_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (M : LogisticRegressionModel 2 Ω),
      M.θ = 0 ∧ M.d_Φ = 1 ∧ M.hessianG M.θ = (1 / 8 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  let ℱ2 : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)) :=
    { seq := fun n ↦ coinFiltration (2 * n)
      mono' := fun m n hmn ↦ coinFiltration.mono (by omega)
      le' := fun n ↦ coinFiltration.le (2 * n) }
  let Φ2 : ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 2) := fun n ω ↦
    match n with
    | 0 => 0
    | k + 1 => basisFeature2 (ω (2 * k))
  let Y2 : ℕ → (ℕ → Bool) → ℝ := fun n ω ↦
    match n with
    | 0 => 0
    | k + 1 => boolIndicator (ω (2 * k + 1))
  have hΦ_meas : ∀ k : ℕ, Measurable[ℱ2 (k + 1)] (Φ2 (k + 1)) := fun k ↦
    (Measurable.of_discrete (f := basisFeature2)).comp
      (measurable_coinCoord_filtration (by omega))
  have hY_meas : ∀ k : ℕ, Measurable[ℱ2 (k + 1)] (Y2 (k + 1)) := fun k ↦
    (Measurable.of_discrete (f := boolIndicator)).comp
      (measurable_coinCoord_filtration (by omega))
  have hmp_pair : ∀ k : ℕ, MeasurePreserving (fun ω : ℕ → Bool ↦ (ω (2 * k), ω (2 * k + 1)))
      coinSeqMeasure (fairCoinMeasure.prod fairCoinMeasure) := by
    intro k
    have hind := iIndepFun_coinCoord.indepFun (show 2 * k ≠ 2 * k + 1 by omega)
    refine ⟨by fun_prop, ?_⟩
    rw [hind.map_prod_eq_prod_map_map (measurable_pi_apply _).aemeasurable
        (measurable_pi_apply _).aemeasurable,
      (measurePreserving_coinCoord (2 * k)).map_eq,
      (measurePreserving_coinCoord (2 * k + 1)).map_eq]
  have hident : ∀ k : ℕ,
      IdentDistrib (fun ω ↦ (Φ2 (k + 1) ω, Y2 (k + 1) ω))
        (fun ω ↦ (Φ2 1 ω, Y2 1 ω)) coinSeqMeasure coinSeqMeasure := by
    intro k
    let g : Bool × Bool → EuclideanSpace ℝ (Fin 2) × ℝ :=
      fun p ↦ (basisFeature2 p.1, boolIndicator p.2)
    have hg : Measurable g := Measurable.of_discrete
    refine ⟨by fun_prop, by fun_prop, ?_⟩
    change coinSeqMeasure.map (g ∘ fun ω : ℕ → Bool ↦ (ω (2 * k), ω (2 * k + 1))) =
      coinSeqMeasure.map (g ∘ fun ω : ℕ → Bool ↦ (ω 0, ω 1))
    rw [← Measure.map_map hg (hmp_pair k).measurable,
      ← Measure.map_map hg (hmp_pair 0).measurable,
      (hmp_pair k).map_eq, (hmp_pair 0).map_eq]
  have hind_filt : ∀ k : ℕ,
      Indep (MeasurableSpace.comap (fun ω ↦ (Φ2 (k + 1) ω, Y2 (k + 1) ω)) inferInstance)
        (ℱ2 k) coinSeqMeasure := by
    intro k
    let Sk : Finset ℕ := {2 * k, 2 * k + 1}
    have hdisj : Disjoint Sk (Finset.range (2 * k)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Sk, Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hx1 hx2
      omega
    have hind := iIndepFun_coinCoord.indepFun_finset Sk (Finset.range (2 * k)) hdisj
      (fun _ ↦ measurable_pi_apply _)
    let gk : (Sk → Bool) → EuclideanSpace ℝ (Fin 2) × ℝ := fun f ↦
      (basisFeature2 (f ⟨2 * k, by simp [Sk]⟩), boolIndicator (f ⟨2 * k + 1, by simp [Sk]⟩))
    exact hind.comp (Measurable.of_discrete (f := gk)) measurable_id
  have hcondY : ∀ k : ℕ,
      coinSeqMeasure[Y2 (k + 1) | ℱ2 k ⊔ MeasurableSpace.comap (Φ2 (k + 1)) inferInstance] =ᵐ[
        coinSeqMeasure] fun ω ↦ Real.sigmoid ⟪(0 : EuclideanSpace ℝ (Fin 2)), Φ2 (k + 1) ω⟫ := by
    intro k
    have hle : ℱ2 k ⊔ MeasurableSpace.comap (Φ2 (k + 1)) inferInstance ≤
        coinFiltration (2 * k + 1) := by
      refine sup_le (coinFiltration.mono (by omega)) (Measurable.comap_le ?_)
      exact (Measurable.of_discrete (f := basisFeature2)).comp
        (measurable_coinCoord_filtration (by omega))
    have hind_Y : IndepFun (Y2 (k + 1))
        (fun ω : ℕ → Bool ↦ fun j : Finset.range (2 * k + 1) ↦ ω j.1) coinSeqMeasure :=
      (indepFun_coinCoord_filtration (2 * k + 1)).comp
        (Measurable.of_discrete (f := boolIndicator)) measurable_id
    have hind_sub : Indep (MeasurableSpace.comap (Y2 (k + 1)) inferInstance)
        (ℱ2 k ⊔ MeasurableSpace.comap (Φ2 (k + 1)) inferInstance) coinSeqMeasure :=
      indep_of_indep_of_le_right hind_Y hle
    have hce := condExp_indep_eq
      (Measurable.comap_le ((hY_meas k).mono (ℱ2.le (k + 1)) le_rfl))
      (hle.trans (coinFiltration.le (2 * k + 1)))
      (measurable_iff_comap_le.mpr le_rfl).stronglyMeasurable
      hind_sub
    have hint_Y : ∫ ω, Y2 (k + 1) ω ∂coinSeqMeasure = 1 / 2 := by
      have hmp := measurePreserving_coinCoord (2 * k + 1)
      have hmap : ∫ ω, Y2 (k + 1) ω ∂coinSeqMeasure =
          ∫ b, boolIndicator b ∂fairCoinMeasure := by
        change ∫ ω, boolIndicator (ω (2 * k + 1)) ∂coinSeqMeasure = _
        rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
          Measurable.of_discrete.aestronglyMeasurable]
      rw [hmap, integral_fairCoinMeasure]
      simp [boolIndicator_def]
    filter_upwards [hce] with ω hω
    rw [hω, hint_Y]
    simp [Real.sigmoid_zero]
  have hexp_outer : (∫ ω, outerSelf (Φ2 1 ω) ∂coinSeqMeasure) =
      (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have hmp := measurePreserving_coinCoord 0
    have hmap : ∫ ω, outerSelf (Φ2 1 ω) ∂coinSeqMeasure =
        ∫ b, outerSelf (basisFeature2 b) ∂fairCoinMeasure := by
      change ∫ ω, outerSelf (basisFeature2 (ω 0)) ∂coinSeqMeasure = _
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
        Measurable.of_discrete.aestronglyMeasurable]
    exact hmap.trans expected_outerSelf_basisFeature2
  have hpos_outer : (∫ ω, outerSelf (Φ2 1 ω) ∂coinSeqMeasure).PosDef := by
    rw [hexp_outer]
    exact Matrix.PosDef.one.smul (by norm_num)
  have hpos_hess : (∫ ω, logisticVar ⟪(0 : EuclideanSpace ℝ (Fin 2)), Φ2 1 ω⟫ •
      outerSelf (Φ2 1 ω) ∂coinSeqMeasure).PosDef := by
    simp only [inner_zero_left, logisticVar_zero, integral_smul, hexp_outer, smul_smul]
    exact Matrix.PosDef.one.smul (by norm_num)
  let M : LogisticRegressionModel 2 (ℕ → Bool) :=
    { μ := coinSeqMeasure
      isProbabilityMeasure := inferInstance
      ℱ := ℱ2
      θ := 0
      Φ := Φ2
      Y := Y2
      d_Φ := 1
      stronglyMeasurable_Φ := fun k ↦ (hΦ_meas k).stronglyMeasurable
      stronglyMeasurable_Y := fun k ↦ (hY_meas k).stronglyMeasurable
      Y_binary := fun k ω ↦ by
        dsimp only [Y2]
        cases ω (2 * k + 1) <;> simp
      identDistrib_pair := hident
      indep_pair := hind_filt
      condExp_Y := hcondY
      d_Φ_pos := zero_lt_one
      norm_Φ_le := .of_forall fun ω ↦ by
        dsimp only [Φ2]
        rw [norm_basisFeature2]
      posDef_expectedOuterΦ := hpos_outer
      posDef_hessianG_θ := hpos_hess }
  refine ⟨ℕ → Bool, inferInstance, M, rfl, rfl, ?_⟩
  simp only [LogisticRegressionModel.hessianG_def, M, inner_zero_left, logisticVar_zero,
    integral_smul, hexp_outer, smul_smul]
  norm_num

end TwoDimWitness


end Papers.arxiv_2512_01790

end
