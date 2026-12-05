module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksei Aleksandrov, Vladimir Peller,
   "Analytic Schur multipliers", arXiv:2506.15173, https://arxiv.org/abs/2506.15173. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2506_15173/README.md.
-/

public import Mathlib.MeasureTheory.Function.Floor
public import PaperLib.Analysis.OperatorIdeal.DoubleOperatorIntegral.HilbertSchmidt
public import Papers.arxiv_2506_15173.BidiscSchur
public import Papers.arxiv_2506_15173.UpperHalfPlaneSchur

/-!
# Compiled-Source Discrepancies and Closed-Boundary Counterexamples

Constructs concrete, non-vacuous counterexamples on the canonical carriers of `AnalMult.tex`
while confirming that every standing assumption of the paper is satisfied:

1. **Duality index reversal (`AnalMult.tex:152`)**:
   On `H = ℓ²(ℕ, ℂ)` with standard atomic spectral measures `E₁ := atomicDiagPVM nonnegSeqPts`
   (`n ↦ (n : ℝ)`) and `E₂ := atomicDiagPVM negSeqPts` (`n ↦ -(n : ℝ) - 1`), the bounded Borel
   symbol
   `dualityCounterexampleSymbol x y := if 0 ≤ x ∧ y < 0 then livshitsBlockKernel ⌊x⌋₊ ⌊-y - 1⌋₊
   else 0`
   satisfies `\Phi \in \mathfrak{M}_{E₂, E₁}` (with `schurMultiplierNorm E₂ E₁ \Phi = 0`), yet
   `\Phi \notin \mathfrak{M}_{E₁, E₂}` and no bounded linear operator `T : B(H) →L[ℂ] B(H)`
   extends `Q.op ↦ (doubleOpIntegralHS E₁ E₂ \Phi Q).op` from `S₂(H)`.

2. **Closed-boundary diagonal convergence gap (`AnalMult.tex:676, 724`)**:
   Constructs an explicit analytic Schur multiplier
   `\Phi(z, w) = \sum_{n=0}^{\infty} \varphi_n(z)\varphi_n(w)` in
   `\mathrm{C}_{\mathrm{A}}(\mathbb{D}) \otimes_{\mathrm{h}} \mathrm{C}_{\mathrm{A}}(\mathbb{D})
   \subseteq \mathfrak{M}_{\mathrm{A}}(\mathbb{D}^2)` (hence satisfying all hypotheses of
   Lemma 2 and Theorem 5) with `\Phi(1, 1) = 0` and `\mathrm{Re}\,\Phi(r, r) \ge 1/25600` for
   all `r \in [3/4, 1)`, refuting pointwise and `\mathfrak{M}_{\mathrm{d}}`-norm convergence
   `\Phi_r \to \Phi` on `\overline{\mathbb{D}}^2` (explaining the proof gap at
   `AnalMult.tex:676, 724`). Via Cayley pullback, `uhpDiagFailKernel` likewise lies in
   `\mathrm{C}_{\mathrm{A}}(\mathbb{C}_+) \otimes_{\mathrm{h}} \mathrm{C}_{\mathrm{A}}(\mathbb{C}_+)
   \subseteq \mathfrak{M}_{\mathrm{A}}(\mathbb{C}_+^2)` while failing diagonal vertical shift
   convergence at `(0, 0)`, illustrating why Lemma 1 passes to the open domain `\mathbb{C}_+^2`.

## Main declarations

* `Papers.arxiv_2506_15173.atomicDiagPVM`,
  `Papers.arxiv_2506_15173.dualityCounterexampleSymbol`,
  `Papers.arxiv_2506_15173.dualityCounterexample_isSchurMultiplier_rev`,
  `Papers.arxiv_2506_15173.dualityCounterexample_not_isSchurMultiplier`,
  `Papers.arxiv_2506_15173.dualityCounterexample_not_exists_bounded_transformer`: Erratum 1.
* `Papers.arxiv_2506_15173.bidiscDiagFailTerm`,
  `Papers.arxiv_2506_15173.bidiscDiagFailKernel`,
  `Papers.arxiv_2506_15173.bidiscDiagFailKernel_mem_haagerup_diskAlg`,
  `Papers.arxiv_2506_15173.bidiscDiagFailKernel_isAnalyticSchurMultiplier`,
  `Papers.arxiv_2506_15173.bidiscDiagFailKernel_not_tendsto_diagonal_one`,
  `Papers.arxiv_2506_15173.bidiscDiagFailKernel_not_tendsto_discreteSchurNorm_closed`,
  `Papers.arxiv_2506_15173.uhpDiagFailTerm`,
  `Papers.arxiv_2506_15173.uhpDiagFailKernel`,
  `Papers.arxiv_2506_15173.uhpDiagFailKernel_mem_haagerup_vanishing`,
  `Papers.arxiv_2506_15173.uhpDiagFailKernel_isAnalyticSchurMultiplier`,
  `Papers.arxiv_2506_15173.uhpDiagFailKernel_not_tendsto_boundary`,
  `Papers.arxiv_2506_15173.uhpDiagFailKernel_not_tendsto_discreteSchurNorm_closed`:
  Closed-boundary diagonal convergence counterexamples.

## Source correspondence

* `AnalMult.tex`: lines 152, 676, 724.
-/

public section

noncomputable section

open Complex DoubleOperatorIntegral Filter HaagerupTensor InnerProductSpace MeasureTheory Metric
  SchurMultiplier Set Topology
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator lp

namespace Papers.arxiv_2506_15173

/-! ## Erratum 1: Duality Index Reversal (`AnalMult.tex:152`) -/

section DualityErratum

private def diagSeqOpLocal {Z : Type*} (pts : ℕ → Z) (A : Set Z) :
    ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ ⟨fun n ↦ @ite _ (pts n ∈ A) (Classical.propDecidable _) (v n) 0,
        (lp.memℓp v).mono' fun n ↦ by by_cases h : pts n ∈ A <;> simp [h]⟩
      map_add' := fun v w ↦ lp.ext <| funext fun n ↦ by
        classical
        change (if pts n ∈ A then v n + w n else 0) =
          (if pts n ∈ A then v n else 0) + (if pts n ∈ A then w n else 0)
        by_cases h : pts n ∈ A <;> simp [h]
      map_smul' := fun c v ↦ lp.ext <| funext fun n ↦ by
        classical
        change (if pts n ∈ A then c * v n else 0) = c * (if pts n ∈ A then v n else 0)
        by_cases h : pts n ∈ A <;> simp [h] }
    1 fun v ↦ by
      rw [one_mul]
      let w : ℓ²(ℕ, ℂ) := ⟨fun n ↦ @ite _ (pts n ∈ A) (Classical.propDecidable _) (v n) 0,
        (lp.memℓp v).mono' fun n ↦ by by_cases h : pts n ∈ A <;> simp [h]⟩
      have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      have hw : ‖w‖ ^ 2 ≤ ‖v‖ ^ 2 := by
        have hw2 := lp.norm_rpow_eq_tsum hp w; have hv2 := lp.norm_rpow_eq_tsum hp v
        simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hw2 hv2
        rw [hw2, hv2]
        refine Summable.tsum_le_tsum (fun n ↦ by by_cases h : pts n ∈ A <;> simp [w, h]) ?_ ?_
        · simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.memℓp w).summable hp
        · simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.memℓp v).summable hp
      change ‖w‖ ≤ ‖v‖; rw [← Real.sqrt_sq (norm_nonneg w), ← Real.sqrt_sq (norm_nonneg v)]
      exact Real.sqrt_le_sqrt hw

private lemma diagSeqOpLocal_apply {Z : Type*} (pts : ℕ → Z) (A : Set Z) (v : ℓ²(ℕ, ℂ))
    (n : ℕ) :
    diagSeqOpLocal pts A v n = @ite _ (pts n ∈ A) (Classical.propDecidable _) (v n) 0 := rfl

/-- Atomic diagonal projection-valued measure supported on `pts : ℕ → Z` acting on `ℓ²(ℕ, ℂ)`. -/
def atomicDiagPVM {Z : Type*} [MeasurableSpace Z] (pts : ℕ → Z) :
    TauCeti.ProjValMeasure Z ℓ²(ℕ, ℂ) where
  proj A _ := diagSeqOpLocal pts A
  diag v := Measure.sum fun n ↦ ‖v n‖ₑ ^ 2 • Measure.dirac (pts n)
  diag_finite v := by
    rw [isFiniteMeasure_iff, Measure.sum_apply _ MeasurableSet.univ]
    have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    have h2 := lp.norm_rpow_eq_tsum hp v; simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h2
    have hsum_v : Summable fun n ↦ ‖v n‖ ^ 2 := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.memℓp v).summable hp
    have hv : ∑' n, ‖v n‖ₑ ^ 2 = ‖v‖ₑ ^ 2 := by
      simp_rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum_v, ← h2]
    rw [show (∑' n, (‖v n‖ₑ ^ 2 • Measure.dirac (pts n)) Set.univ) = ∑' n, ‖v n‖ₑ ^ 2 from
      tsum_congr fun n ↦ by simp [Measure.dirac_apply' _ MeasurableSet.univ], hv]
    exact ENNReal.pow_lt_top eNorm_lt_top
  inner_proj A hA v := by
    rw [lp.inner_eq_tsum, Measure.sum_apply _ hA]
    have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    have h2 := lp.norm_rpow_eq_tsum hp v; simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h2
    have hsum_v : Summable fun n ↦ ‖v n‖ ^ 2 := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.memℓp v).summable hp
    have hfin : (∑' n, (‖v n‖ₑ ^ 2 • Measure.dirac (pts n)) A) ≠ ∞ := by
      have hle : (∑' n, (‖v n‖ₑ ^ 2 • Measure.dirac (pts n)) A) ≤
          ∑' n, (‖v n‖ₑ ^ 2 • Measure.dirac (pts n)) Set.univ := by
        gcongr with n; exact Set.subset_univ A
      have h_eq : (∑' n, (‖v n‖ₑ ^ 2 • Measure.dirac (pts n)) Set.univ) =
          ENNReal.ofReal (‖v‖ ^ 2) := by
        simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
          Set.indicator_univ, Pi.one_apply, mul_one, ← ofReal_norm,
          ← ENNReal.ofReal_pow (norm_nonneg _)]
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum_v, ← h2]
      refine ne_top_of_le_ne_top ?_ hle; rw [h_eq]; exact ENNReal.ofReal_ne_top
    have hre : (((∑' n, (‖v n‖ₑ ^ 2 • Measure.dirac (pts n)) A).toReal : ℝ) : ℂ) =
        ∑' n, (((((‖v n‖ₑ ^ 2 • Measure.dirac (pts n)) A).toReal : ℝ)) : ℂ) := by
      rw [ENNReal.tsum_toReal_eq fun n ↦ by
        rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hA]
        by_cases h : pts n ∈ A <;> simp [h]]
      exact Complex.ofRealCLM.map_tsum (ENNReal.summable_toReal hfin)
    rw [hre]; refine tsum_congr fun n ↦ ?_
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hA, diagSeqOpLocal_apply]
    by_cases h : pts n ∈ A
    · simp [h, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow, ← ofReal_norm,
        ENNReal.toReal_pow]
    · simp [h]
  proj_univ := by ext v n; simp [diagSeqOpLocal_apply]
  proj_inter A₁ A₂ _ _ := by
    ext v n
    change diagSeqOpLocal pts A₁ (diagSeqOpLocal pts A₂ v) n =
      diagSeqOpLocal pts (A₁ ∩ A₂) v n
    rw [diagSeqOpLocal_apply, diagSeqOpLocal_apply, diagSeqOpLocal_apply]
    by_cases h₁ : pts n ∈ A₁ <;> by_cases h₂ : pts n ∈ A₂ <;> simp [h₁, h₂]

private lemma diagSeqOpLocal_inner_single {Z : Type*} (pts : ℕ → Z) (A : Set Z) (k : ℕ)
    (v : ℓ²(ℕ, ℂ)) :
    ⟪lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (1 : ℂ), diagSeqOpLocal pts A v⟫_ℂ =
      @ite _ (pts k ∈ A) (Classical.propDecidable _)
        ⟪lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (1 : ℂ), v⟫_ℂ 0 := by
  rw [lp.inner_single_left, lp.inner_single_left, diagSeqOpLocal_apply]
  by_cases h : pts k ∈ A <;> simp [h]

private lemma diagSeqOpLocal_single {Z : Type*} (pts : ℕ → Z) (A : Set Z) (k : ℕ) :
    diagSeqOpLocal pts A (lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (1 : ℂ)) =
      @ite _ (pts k ∈ A) (Classical.propDecidable _)
        (lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (1 : ℂ)) 0 := by
  ext m; rw [diagSeqOpLocal_apply]; by_cases hA : pts k ∈ A <;> by_cases hm : m = k <;>
    simp [hA, hm]

private lemma doubleOpIntegralHS_atomicDiagPVM_single {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [StandardBorelSpace X] [StandardBorelSpace Y]
    (pts₁ : ℕ → X) (pts₂ : ℕ → Y) (Ψ : TauCeti.BoundedBorelFunction (X × Y)) (i j : ℕ) :
    (doubleOpIntegralHS (atomicDiagPVM pts₁) (atomicDiagPVM pts₂) Ψ
      (hsRankOne (lp.single (E := fun _ : ℕ ↦ ℂ) 2 i (1 : ℂ))
        (lp.single (E := fun _ : ℕ ↦ ℂ) 2 j (1 : ℂ)))).op =
      Ψ (pts₁ i, pts₂ j) • rankOne ℂ (lp.single (E := fun _ : ℕ ↦ ℂ) 2 i (1 : ℂ))
        (lp.single (E := fun _ : ℕ ↦ ℂ) 2 j (1 : ℂ)) := by
  let eᵢ : ℓ²(ℕ, ℂ) := lp.single (E := fun _ : ℕ ↦ ℂ) 2 i (1 : ℂ)
  let eⱼ : ℓ²(ℕ, ℂ) := lp.single (E := fun _ : ℕ ↦ ℂ) 2 j (1 : ℂ)
  let R₀ := hsRankOne eᵢ eⱼ
  have heval : Continuous fun f : TauCeti.BoundedBorelFunction (X × Y) ↦ f (pts₁ i, pts₂ j) := by
    refine continuous_iff_continuousAt.mpr fun f ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
      ⟨ε, hε, fun {g} hg ↦ ?_⟩
    rw [dist_eq_norm] at hg ⊢; rw [← TauCeti.BoundedBorelFunction.sub_apply]
    exact ((g - f).norm_coe_le_norm _).trans_lt hg
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_indicator_prod
    (D := fun Θ ↦ (doubleOpIntegralHS (atomicDiagPVM pts₁) (atomicDiagPVM pts₂) Θ R₀).op -
      Θ (pts₁ i, pts₂ j) • rankOne ℂ eᵢ eⱼ)
    ((continuous_doubleOpIntegralHS_op (atomicDiagPVM pts₁) (atomicDiagPVM pts₂) R₀).sub
      (heval.smul continuous_const))
    (by simp) (fun Φ₁ Φ₂ ↦ by simp [doubleOpIntegralHS_add, add_smul]; abel)
    (fun c Φ hΦ ↦ by
      simp only [doubleOpIntegralHS_smul, smul_apply, HilbertSchmidtSpace.op_smul,
        TauCeti.BoundedBorelFunction.smul_apply, mul_smul, ← smul_sub, hΦ, smul_zero])
    (fun k hk hdisj ↦ ?_) (fun {A} hA {B} hB ↦ ?_) Ψ
  · have hind (S : Set (X × Y)) (hS : MeasurableSet S) :
        (TauCeti.BoundedBorelFunction.indicator S hS
          (1 : TauCeti.BoundedBorelFunction (X × Y))) (pts₁ i, pts₂ j) =
          S.indicator (1 : X × Y → ℂ) (pts₁ i, pts₂ j) := by
      rw [TauCeti.BoundedBorelFunction.indicator_apply, TauCeti.BoundedBorelFunction.coe_one]
    have h_ind : Tendsto (fun n ↦ ∑ m < n, ((k m).indicator (1 : X × Y → ℂ) (pts₁ i, pts₂ j)))
        atTop (𝓝 ((⋃ m, k m).indicator (1 : X × Y → ℂ) (pts₁ i, pts₂ j))) := by
      by_cases hp : (pts₁ i, pts₂ j) ∈ ⋃ m, k m
      · rw [Set.mem_iUnion] at hp; obtain ⟨m₀, hm₀⟩ := hp
        have hfin : ∀ᶠ n in atTop,
            ∑ m < n, ((k m).indicator (1 : X × Y → ℂ) (pts₁ i, pts₂ j)) = 1 :=
          Filter.eventually_atTop.mpr ⟨m₀ + 1, fun n hn ↦ by
            rw [Finset.sum_eq_single m₀ (fun m _ hm ↦ by
              simp [Set.disjoint_left.mp (hdisj hm.symm) hm₀])
              fun hmem ↦ False.elim (hmem (Finset.mem_Iio.mpr (by omega)))]
            simp [hm₀]⟩
        simpa [Set.mem_iUnion.mpr ⟨m₀, hm₀⟩] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℂ)) atTop (𝓝 1)).congr'
            (hfin.mono fun _ ↦ Eq.symm)
      · have hnot : ∀ m, (pts₁ i, pts₂ j) ∉ k m := fun m hm ↦ hp (Set.mem_iUnion.mpr ⟨m, hm⟩)
        simp [hp, hnot]
    have h_ind' : Tendsto (fun n ↦ ∑ m < n, (TauCeti.BoundedBorelFunction.indicator (k m) (hk m)
        (1 : TauCeti.BoundedBorelFunction (X × Y))) (pts₁ i, pts₂ j)) atTop
        (𝓝 ((TauCeti.BoundedBorelFunction.indicator (⋃ m, k m) (.iUnion hk)
          (1 : TauCeti.BoundedBorelFunction (X × Y))) (pts₁ i, pts₂ j))) := by
      simp_rw [hind]; exact h_ind
    refine ((tendsto_sum_doubleOpIntegralHS_indicator_op (atomicDiagPVM pts₁)
      (atomicDiagPVM pts₂) R₀ hk hdisj).sub (h_ind'.smul tendsto_const_nhds)).congr fun n ↦ ?_
    simp [Finset.sum_smul, Finset.sum_sub_distrib]
  · rw [doubleOpIntegralHS_indicator_prod_op (atomicDiagPVM pts₁) (atomicDiagPVM pts₂) hA hB,
      op_hsRankOne, TauCeti.BoundedBorelFunction.indicator_apply,
      TauCeti.BoundedBorelFunction.coe_one, sub_eq_zero]
    ext v : 1
    simp only [ContinuousLinearMap.comp_apply, smul_apply, rankOne_apply, map_smul, atomicDiagPVM]
    change ⟪eⱼ, diagSeqOpLocal pts₂ B v⟫_ℂ • diagSeqOpLocal pts₁ A eᵢ =
      (A ×ˢ B).indicator (1 : X × Y → ℂ) (pts₁ i, pts₂ j) • (⟪eⱼ, v⟫_ℂ • eᵢ)
    rw [diagSeqOpLocal_single, diagSeqOpLocal_inner_single]
    by_cases hA' : pts₁ i ∈ A <;> by_cases hB' : pts₂ j ∈ B <;>
      simp [eᵢ, eⱼ, hA', hB', smul_smul]

/-- Nonnegative sequence `n ↦ (n : ℝ)` for the first counterexample spectral measure. -/
def nonnegSeqPts (n : ℕ) : ℝ := (n : ℝ)

/-- Strictly negative sequence `n ↦ -(n : ℝ) - 1` for the second counterexample spectral
measure. -/
def negSeqPts (n : ℕ) : ℝ := -(n : ℝ) - 1

/-- Borel symbol on `ℝ × ℝ` given by `livshitsBlockKernel ⌊x⌋₊ ⌊-y - 1⌋₊` on `[0, ∞) × (-∞, 0)` and
`0` elsewhere. -/
def dualityCounterexampleSymbol (x y : ℝ) : ℂ :=
  if 0 ≤ x ∧ y < 0 then livshitsBlockKernel ⌊x⌋₊ ⌊-y - 1⌋₊ else 0

/-- Uniform norm bound `‖dualityCounterexampleSymbol x y‖ ≤ 1`. -/
lemma norm_dualityCounterexampleSymbol_le_one (x y : ℝ) :
    ‖dualityCounterexampleSymbol x y‖ ≤ 1 := by
  dsimp only [dualityCounterexampleSymbol]
  split_ifs
  · exact norm_livshitsBlockKernel_le_one ⌊x⌋₊ ⌊-y - 1⌋₊
  · simp

/-- Joint Borel measurability of `Function.uncurry dualityCounterexampleSymbol`. -/
lemma measurable_dualityCounterexampleSymbol :
    Measurable (Function.uncurry dualityCounterexampleSymbol) := by
  have hcond : MeasurableSet { p : ℝ × ℝ | 0 ≤ p.1 ∧ p.2 < 0 } :=
    (measurableSet_Ici.preimage measurable_fst).inter (measurableSet_Iio.preimage measurable_snd)
  have hk : Measurable fun p : ℝ × ℝ ↦ livshitsBlockKernel ⌊p.1⌋₊ ⌊-p.2 - 1⌋₊ :=
    (Measurable.of_discrete (f := Function.uncurry livshitsBlockKernel)).comp
      ((Measurable.nat_floor measurable_fst).prodMk
        (Measurable.nat_floor (measurable_snd.neg.sub measurable_const)))
  exact Measurable.ite hcond hk measurable_const

private lemma doubleOpIntegralHS_rev_eq_zero (Q : HilbertSchmidtSpace ℓ²(ℕ, ℂ)) :
    (doubleOpIntegralHS (atomicDiagPVM negSeqPts) (atomicDiagPVM nonnegSeqPts)
      (uncurryBoundedBorel dualityCounterexampleSymbol measurable_dualityCounterexampleSymbol
        ⟨1, norm_dualityCounterexampleSymbol_le_one⟩) Q).op = 0 := by
  let Φb := uncurryBoundedBorel dualityCounterexampleSymbol measurable_dualityCounterexampleSymbol
    ⟨1, norm_dualityCounterexampleSymbol_le_one⟩
  let ind : TauCeti.BoundedBorelFunction (ℝ × ℝ) :=
    TauCeti.BoundedBorelFunction.indicator (Set.Iio (0 : ℝ) ×ˢ Set.Ici (0 : ℝ))
      (measurableSet_Iio.prod measurableSet_Ici) 1
  have hS : Φb * ind = 0 := by
    ext ⟨x, y⟩
    rw [TauCeti.BoundedBorelFunction.mul_apply, TauCeti.BoundedBorelFunction.coe_zero,
      Pi.zero_apply, TauCeti.BoundedBorelFunction.indicator_apply,
      TauCeti.BoundedBorelFunction.coe_one]
    by_cases hp : (x, y) ∈ Set.Iio (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)
    · rw [Set.indicator_of_mem hp, Pi.one_apply, mul_one]
      simp only [Φb, uncurryBoundedBorel_apply, dualityCounterexampleSymbol]
      have hnot : ¬ (0 ≤ x ∧ y < 0) := fun h ↦ by
        have hx : x < 0 := hp.1
        linarith [h.1]
      exact ite_eq_right hnot
    · rw [Set.indicator_of_notMem hp, mul_zero]
  have hind : doubleOpIntegralHS (atomicDiagPVM negSeqPts) (atomicDiagPVM nonnegSeqPts) ind Q =
      Q := by
    apply HilbertSchmidtSpace.ext_op
    rw [doubleOpIntegralHS_indicator_prod_op (atomicDiagPVM negSeqPts)
      (atomicDiagPVM nonnegSeqPts) measurableSet_Iio measurableSet_Ici]
    have h1 : (atomicDiagPVM negSeqPts).proj (Set.Iio 0) measurableSet_Iio =
        ContinuousLinearMap.id ℂ ℓ²(ℕ, ℂ) := by
      ext v n
      change diagSeqOpLocal negSeqPts (Set.Iio 0) v n = v n
      rw [diagSeqOpLocal_apply]
      have hn : negSeqPts n ∈ Set.Iio 0 := by
        change -(n : ℝ) - 1 < 0
        linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      exact ite_eq_left hn
    have h2 : (atomicDiagPVM nonnegSeqPts).proj (Set.Ici 0) measurableSet_Ici =
        ContinuousLinearMap.id ℂ ℓ²(ℕ, ℂ) := by
      ext v n
      change diagSeqOpLocal nonnegSeqPts (Set.Ici 0) v n = v n
      rw [diagSeqOpLocal_apply]
      have hn : nonnegSeqPts n ∈ Set.Ici 0 := (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
      exact ite_eq_left hn
    rw [h1, h2, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]
  calc
    (doubleOpIntegralHS (atomicDiagPVM negSeqPts) (atomicDiagPVM nonnegSeqPts) Φb Q).op
      = (doubleOpIntegralHS (atomicDiagPVM negSeqPts) (atomicDiagPVM nonnegSeqPts) Φb
          (doubleOpIntegralHS (atomicDiagPVM negSeqPts) (atomicDiagPVM nonnegSeqPts) ind Q)).op :=
        by rw [hind]
    _ = (doubleOpIntegralHS (atomicDiagPVM negSeqPts) (atomicDiagPVM nonnegSeqPts)
          (Φb * ind) Q).op := by
        rw [doubleOpIntegralHS_mul]
        rfl
    _ = 0 := by rw [hS, doubleOpIntegralHS_zero, zero_apply, HilbertSchmidtSpace.op_zero]

/-- **Erratum 1 (positive side)**: with reversed spectral measure order `(E₂, E₁)`, the symbol
`dualityCounterexampleSymbol` satisfies `\Phi \in \mathfrak{M}_{E₂, E₁}` (`AnalMult.tex:152`)
with `schurMultiplierNorm E₂ E₁ \Phi = 0`. -/
theorem dualityCounterexample_isSchurMultiplier_rev :
    IsSchurMultiplier (atomicDiagPVM negSeqPts) (atomicDiagPVM nonnegSeqPts)
      dualityCounterexampleSymbol ∧
      schurMultiplierNorm (atomicDiagPVM negSeqPts) (atomicDiagPVM nonnegSeqPts)
        dualityCounterexampleSymbol = 0 := by
  have hm := measurable_dualityCounterexampleSymbol
  have hb : ∃ B : ℝ, ∀ x y, ‖dualityCounterexampleSymbol x y‖ ≤ B :=
    ⟨1, norm_dualityCounterexampleSymbol_le_one⟩
  have hres := isSchurMultiplier_and_norm_le_of_rankOne (E₁ := atomicDiagPVM negSeqPts)
    (E₂ := atomicDiagPVM nonnegSeqPts) le_rfl hm hb fun v u _ _ ↦ by
      have hz := doubleOpIntegralHS_rev_eq_zero (hsRankOne v u)
      simpa only [hz, ContinuousLinearMap.nuclearENorm_zero, ENNReal.ofReal_zero] using le_rfl
  exact ⟨hres.1, le_antisymm hres.2 (schurMultiplierNorm_nonneg _ _ _)⟩

private lemma dualityCounterexampleSymbol_on_pts (i j : ℕ) :
    dualityCounterexampleSymbol (nonnegSeqPts i) (negSeqPts j) = livshitsBlockKernel i j := by
  dsimp only [dualityCounterexampleSymbol, nonnegSeqPts, negSeqPts]
  have hmem : (0 : ℝ) ≤ (i : ℝ) ∧ -(j : ℝ) - 1 < 0 :=
    ⟨Nat.cast_nonneg i, by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]⟩
  rw [ite_eq_left hmem]
  have hneg : -(-(j : ℝ) - 1) - 1 = (j : ℝ) := by ring
  rw [hneg, Nat.floor_natCast, Nat.floor_natCast]

private lemma ofFiniteMatrix_eq_sum_rankOne {s t : Finset ℕ} (B : Matrix s t ℂ) :
    ContinuousLinearMap.ofFiniteMatrix B =
      ∑ i : s, ∑ j : t, B i j •
        rankOne ℂ (lp.single (E := fun _ : ℕ ↦ ℂ) 2 i.1 (1 : ℂ))
          (lp.single (E := fun _ : ℕ ↦ ℂ) 2 j.1 (1 : ℂ)) := by
  refine ContinuousLinearMap.ext_of_matrixEntry_eq fun a b ↦ ?_
  classical
  have hsum : (∑ i : s, ∑ j : t, B i j •
      rankOne ℂ (lp.single (E := fun _ : ℕ ↦ ℂ) 2 i.1 (1 : ℂ))
        (lp.single (E := fun _ : ℕ ↦ ℂ) 2 j.1 (1 : ℂ))).matrixEntry a b =
      ∑ i : s, ∑ j : t, B i j *
        (rankOne ℂ (lp.single (E := fun _ : ℕ ↦ ℂ) 2 i.1 (1 : ℂ))
          (lp.single (E := fun _ : ℕ ↦ ℂ) 2 j.1 (1 : ℂ))).matrixEntry a b := by
    simp only [ContinuousLinearMap.matrixEntry_def, sum_apply,
      smul_apply, inner_sum, inner_smul_right]
  rw [hsum]
  have hentry (i : s) (j : t) :
      (rankOne ℂ (lp.single (E := fun _ : ℕ ↦ ℂ) 2 i.1 (1 : ℂ))
        (lp.single (E := fun _ : ℕ ↦ ℂ) 2 j.1 (1 : ℂ))).matrixEntry a b =
        (if i.1 = a then 1 else 0) * (if j.1 = b then 1 else 0) := by
    rw [ContinuousLinearMap.matrixEntry_def, rankOne_apply, inner_smul_right,
      lp.inner_single_left, lp.inner_single_left]
    simp only [lp.single_apply, mul_ite, mul_one, mul_zero]
    by_cases ha : a = i.1 <;> by_cases hb : b = j.1 <;> simp [ha, hb, eq_comm]
  simp_rw [hentry]
  by_cases ha : a ∈ s
  · by_cases hb : b ∈ t
    · rw [ContinuousLinearMap.matrixEntry_ofFiniteMatrix_of_mem B ha hb]
      rw [Finset.sum_eq_single ⟨a, ha⟩ (fun i _ hia ↦ by
          have hne : i.1 ≠ a := fun h ↦ hia (Subtype.ext h)
          exact Finset.sum_eq_zero fun j _ ↦ by simp [hne])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
      rw [Finset.sum_eq_single ⟨b, hb⟩ (fun j _ hjb ↦ by
          have hne : j.1 ≠ b := fun h ↦ hjb (Subtype.ext h)
          simp [hne])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp
    · rw [ContinuousLinearMap.matrixEntry_ofFiniteMatrix_of_notMem_right B a hb]
      symm; refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : j.1 ≠ b := fun h ↦ hb (h ▸ j.2)
      simp [hne]
  · rw [ContinuousLinearMap.matrixEntry_ofFiniteMatrix_of_notMem_left B ha b]
    symm; refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : i.1 ≠ a := fun h ↦ ha (h ▸ i.2)
    simp [hne]

private lemma ofFiniteMatrix_mem_hilbertSchmidt {s t : Finset ℕ} (B : Matrix s t ℂ) :
    (ContinuousLinearMap.ofFiniteMatrix B).IsHilbertSchmidt := by
  let Q : HilbertSchmidtSpace ℓ²(ℕ, ℂ) := ∑ i : s, ∑ j : t, B i j •
    hsRankOne (lp.single (E := fun _ : ℕ ↦ ℂ) 2 i.1 (1 : ℂ))
      (lp.single (E := fun _ : ℕ ↦ ℂ) 2 j.1 (1 : ℂ))
  have hQ_op : Q.op = ContinuousLinearMap.ofFiniteMatrix B := by
    rw [ofFiniteMatrix_eq_sum_rankOne B]
    have h1 := map_sum (HilbertSchmidtSpace.opCLM (H := ℓ²(ℕ, ℂ)))
      (fun i : s ↦ ∑ j : t, B i j •
        hsRankOne (lp.single (E := fun _ : ℕ ↦ ℂ) 2 i.1 (1 : ℂ))
          (lp.single (E := fun _ : ℕ ↦ ℂ) 2 j.1 (1 : ℂ))) Finset.univ
    simp only [HilbertSchmidtSpace.opCLM_apply] at h1
    change Q.op = _
    rw [show Q = ∑ i : s, ∑ j : t, B i j •
        hsRankOne (lp.single (E := fun _ : ℕ ↦ ℂ) 2 i.1 (1 : ℂ))
          (lp.single (E := fun _ : ℕ ↦ ℂ) 2 j.1 (1 : ℂ)) from rfl, h1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h2 := map_sum (HilbertSchmidtSpace.opCLM (H := ℓ²(ℕ, ℂ)))
      (fun j : t ↦ B i j •
        hsRankOne (lp.single (E := fun _ : ℕ ↦ ℂ) 2 i.1 (1 : ℂ))
          (lp.single (E := fun _ : ℕ ↦ ℂ) 2 j.1 (1 : ℂ))) Finset.univ
    simp only [HilbertSchmidtSpace.opCLM_apply, HilbertSchmidtSpace.op_smul, op_hsRankOne] at h2
    exact h2
  exact hQ_op ▸ Q.isHilbertSchmidt_op

/-- **Erratum 1 (negative side)**: even though
`dualityCounterexampleSymbol ∈ \mathfrak{M}_{E₂, E₁}`,
it does NOT belong to `\mathfrak{M}_{E₁, E₂}`, and there is NO bounded linear operator
`T : B(H) →L[ℂ] B(H)` extending the Hilbert--Schmidt double operator integral
`Q.op ↦ (doubleOpIntegralHS E₁ E₂ Φ Q).op` (`AnalMult.tex:152`). -/
theorem dualityCounterexample_not_exists_bounded_transformer :
    let E₁ := atomicDiagPVM nonnegSeqPts
    let E₂ := atomicDiagPVM negSeqPts
    let Φb := uncurryBoundedBorel dualityCounterexampleSymbol
      measurable_dualityCounterexampleSymbol ⟨1, norm_dualityCounterexampleSymbol_le_one⟩
    IsSchurMultiplier E₂ E₁ dualityCounterexampleSymbol ∧
      ¬ IsSchurMultiplier E₁ E₂ dualityCounterexampleSymbol ∧
      ¬ ∃ T : (ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) →L[ℂ] (ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)),
        ∀ Q : HilbertSchmidtSpace ℓ²(ℕ, ℂ), T Q.op = (doubleOpIntegralHS E₁ E₂ Φb Q).op := by
  intro E₁ E₂ Φb
  have hrev := dualityCounterexample_isSchurMultiplier_rev.1
  have hnot_exists : ¬ ∃ T : (ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) →L[ℂ] (ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)),
      ∀ Q : HilbertSchmidtSpace ℓ²(ℕ, ℂ), T Q.op = (doubleOpIntegralHS E₁ E₂ Φb Q).op := by
    rintro ⟨T, hT⟩
    apply not_isDiscreteSchurMultiplier_livshitsBlockKernel
    refine ((isDiscreteSchurMultiplier_and_discreteSchurNorm_le_iff livshitsBlockKernel
      (norm_nonneg T)).2 fun s t ↦ ?_).1
    rw [Matrix.schurMultiplierNorm_le_iff_mul _ (norm_nonneg T)]
    intro B
    let Q : HilbertSchmidtSpace ℓ²(ℕ, ℂ) := ∑ i : s, ∑ j : t, B i j •
      hsRankOne (lp.single (E := fun _ : ℕ ↦ ℂ) 2 i.1 (1 : ℂ))
        (lp.single (E := fun _ : ℕ ↦ ℂ) 2 j.1 (1 : ℂ))
    have hQ_op : Q.op = ContinuousLinearMap.ofFiniteMatrix B := by
      rw [ofFiniteMatrix_eq_sum_rankOne B]
      have h1 := map_sum (HilbertSchmidtSpace.opCLM (H := ℓ²(ℕ, ℂ)))
        (fun i : s ↦ ∑ j : t, B i j •
          hsRankOne (lp.single (E := fun _ : ℕ ↦ ℂ) 2 i.1 (1 : ℂ))
            (lp.single (E := fun _ : ℕ ↦ ℂ) 2 j.1 (1 : ℂ))) Finset.univ
      simp only [HilbertSchmidtSpace.opCLM_apply] at h1
      rw [show Q = ∑ i : s, ∑ j : t, B i j •
          hsRankOne (lp.single (E := fun _ : ℕ ↦ ℂ) 2 i.1 (1 : ℂ))
            (lp.single (E := fun _ : ℕ ↦ ℂ) 2 j.1 (1 : ℂ)) from rfl, h1]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h2 := map_sum (HilbertSchmidtSpace.opCLM (H := ℓ²(ℕ, ℂ)))
        (fun j : t ↦ B i j •
          hsRankOne (lp.single (E := fun _ : ℕ ↦ ℂ) 2 i.1 (1 : ℂ))
            (lp.single (E := fun _ : ℕ ↦ ℂ) 2 j.1 (1 : ℂ))) Finset.univ
      simp only [HilbertSchmidtSpace.opCLM_apply, HilbertSchmidtSpace.op_smul, op_hsRankOne] at h2
      exact h2
    have hTQ : T (ContinuousLinearMap.ofFiniteMatrix B) =
        ContinuousLinearMap.ofFiniteMatrix
          ((Matrix.of fun (i : s) (j : t) ↦ livshitsBlockKernel i.1 j.1) ⊙ B) := by
      rw [← hQ_op, hT Q]
      have hdoi : (doubleOpIntegralHS E₁ E₂ Φb Q).op =
          ∑ i : s, ∑ j : t, (B i j * livshitsBlockKernel i.1 j.1) •
            rankOne ℂ (lp.single (E := fun _ : ℕ ↦ ℂ) 2 i.1 (1 : ℂ))
              (lp.single (E := fun _ : ℕ ↦ ℂ) 2 j.1 (1 : ℂ)) := by
        let L : HilbertSchmidtSpace ℓ²(ℕ, ℂ) →L[ℂ] (ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) :=
          HilbertSchmidtSpace.opCLM.comp (doubleOpIntegralHS E₁ E₂ Φb)
        have hLQ : L Q =
            ∑ i : s, ∑ j : t, (B i j * livshitsBlockKernel i.1 j.1) •
              rankOne ℂ (lp.single (E := fun _ : ℕ ↦ ℂ) 2 i.1 (1 : ℂ))
                (lp.single (E := fun _ : ℕ ↦ ℂ) 2 j.1 (1 : ℂ)) := by
          rw [show Q = ∑ i : s, ∑ j : t, B i j •
              hsRankOne (lp.single (E := fun _ : ℕ ↦ ℂ) 2 i.1 (1 : ℂ))
                (lp.single (E := fun _ : ℕ ↦ ℂ) 2 j.1 (1 : ℂ)) from rfl,
            map_sum L]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_sum L]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [L, ContinuousLinearMap.comp_apply, map_smul, HilbertSchmidtSpace.opCLM_apply]
          rw [doubleOpIntegralHS_atomicDiagPVM_single, smul_smul, uncurryBoundedBorel_apply,
            dualityCounterexampleSymbol_on_pts]
        exact (HilbertSchmidtSpace.opCLM_apply (doubleOpIntegralHS E₁ E₂ Φb Q)).symm.trans hLQ
      rw [hdoi, ofFiniteMatrix_eq_sum_rankOne]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Matrix.hadamard_apply, mul_comm]
    calc
      ‖(Matrix.of fun (i : s) (j : t) ↦ livshitsBlockKernel i.1 j.1) ⊙ B‖
        = ‖ContinuousLinearMap.ofFiniteMatrix
            ((Matrix.of fun (i : s) (j : t) ↦ livshitsBlockKernel i.1 j.1) ⊙ B)‖ :=
          (ContinuousLinearMap.norm_ofFiniteMatrix _).symm
      _ = ‖T (ContinuousLinearMap.ofFiniteMatrix B)‖ := by rw [hTQ]
      _ ≤ ‖T‖ * ‖ContinuousLinearMap.ofFiniteMatrix B‖ := T.le_opNorm _
      _ = ‖T‖ * ‖B‖ := by rw [ContinuousLinearMap.norm_ofFiniteMatrix]
  refine ⟨hrev, fun hfwd ↦ hnot_exists ⟨doiOp E₁ E₂ ((isSchurMultiplier_iff_transpose E₁ E₂ _).1
    hfwd), fun Q ↦ ?_⟩, hnot_exists⟩
  have hsym : ((isSchurMultiplier_iff_transpose E₁ E₂ dualityCounterexampleSymbol).2
      ((isSchurMultiplier_iff_transpose E₁ E₂ dualityCounterexampleSymbol).1 hfwd)).symbol =
        Φb := by
    ext p
    rw [IsSchurMultiplier.symbol_apply, uncurryBoundedBorel_apply]
  rw [doiOp_op_eq, hsym]

/-- Standalone negative projection for Erratum 1 (`\Phi \notin \mathfrak{M}_{E₁, E₂}`). -/
theorem dualityCounterexample_not_isSchurMultiplier :
    ¬ IsSchurMultiplier (atomicDiagPVM nonnegSeqPts) (atomicDiagPVM negSeqPts)
      dualityCounterexampleSymbol :=
  dualityCounterexample_not_exists_bounded_transformer.2.1

end DualityErratum

/-! ## Closed-Boundary Diagonal Convergence Gap (`AnalMult.tex:676, 724`) -/

section DiagonalLimitErratum

private def dyadicShift (n : ℕ) : ℝ := 1 - (1 / 2 : ℝ) ^ (n + 1)

private lemma dyadicShift_pos (n : ℕ) : 0 < dyadicShift n := by
  have hle : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 / 2 :=
    pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
  dsimp only [dyadicShift]; linarith

private lemma dyadicShift_lt_one (n : ℕ) : dyadicShift n < 1 := by
  dsimp only [dyadicShift]; linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (n + 1)]

private lemma one_sub_dyadicShift_mul_ne_zero (n : ℕ) {z : ℂ} (hz : z ∈ closedUnitDisk) :
    (1 : ℂ) - (dyadicShift n : ℂ) * z ≠ 0 := by
  have hlt : ‖(dyadicShift n : ℂ) * z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (dyadicShift_pos n).le]
    exact (mul_le_of_le_one_right (dyadicShift_pos n).le (mem_closedBall_zero_iff.mp hz)).trans_lt
      (dyadicShift_lt_one n)
  intro h0
  have h1 : (dyadicShift n : ℂ) * z = 1 := (sub_eq_zero.mp h0).symm
  rw [h1, norm_one] at hlt
  exact lt_irrefl 1 hlt

private def bidiscBumpFun (n : ℕ) (z : ℂ) : ℂ :=
  (1 - z) / (1 - (dyadicShift n : ℂ) * z)

private lemma bidiscBumpFun_one (n : ℕ) : bidiscBumpFun n 1 = 0 := by
  simp [bidiscBumpFun]

private lemma one_sub_le_two_mul_one_sub_dyadicShift {n : ℕ} {z : ℂ} (hz : z ∈ closedUnitDisk) :
    ‖(1 : ℂ) - z‖ ≤ 2 * ‖(1 : ℂ) - (dyadicShift n : ℂ) * z‖ := by
  have hz_le : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
  have h1z : z.re * z.re + z.im * z.im ≤ 1 := by
    have h2 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
    simpa [Complex.normSq_apply, Complex.sq_norm] using h2
  have hre : z.re ≤ 1 := (Complex.re_le_norm z).trans hz_le
  have hs_ge : (1 / 2 : ℝ) ≤ dyadicShift n := by
    have hp : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 / 2 :=
      pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
    dsimp only [dyadicShift]; linarith
  have hs_lt : dyadicShift n < 1 := dyadicShift_lt_one n
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hid : 2 ^ 2 * ((1 - dyadicShift n * z.re) * (1 - dyadicShift n * z.re) +
        -(0 + dyadicShift n * z.im) * -(0 + dyadicShift n * z.im)) -
      ((1 - z.re) * (1 - z.re) + -z.im * -z.im) =
      4 * (1 - dyadicShift n) ^ 2 +
        8 * dyadicShift n * (1 - dyadicShift n) * (1 - z.re) +
        (4 * dyadicShift n ^ 2 - 1) * ((1 - z.re) ^ 2 + z.im ^ 2) := by ring
  have h4s : 0 ≤ 4 * dyadicShift n ^ 2 - 1 := by nlinarith
  have hnn1 : 0 ≤ 4 * (1 - dyadicShift n) ^ 2 := by positivity
  have hnn2 : 0 ≤ 8 * dyadicShift n * (1 - dyadicShift n) * (1 - z.re) := by
    have h1 : 0 ≤ 8 * dyadicShift n * (1 - dyadicShift n) := by nlinarith
    exact mul_nonneg h1 (sub_nonneg.mpr hre)
  have hnn3 : 0 ≤ (4 * dyadicShift n ^ 2 - 1) * ((1 - z.re) ^ 2 + z.im ^ 2) :=
    mul_nonneg h4s (by positivity)
  linarith

private lemma norm_bidiscBumpFun_le_two {n : ℕ} {z : ℂ} (hz : z ∈ closedUnitDisk) :
    ‖bidiscBumpFun n z‖ ≤ 2 := by
  rw [bidiscBumpFun, norm_div]
  exact div_le_of_le_mul₀ (norm_nonneg _) (by positivity)
    (one_sub_le_two_mul_one_sub_dyadicShift hz)

private lemma one_sub_dyadicShift_le_norm {n : ℕ} {z : ℂ} (hz : z ∈ closedUnitDisk) :
    1 - dyadicShift n ≤ ‖(1 : ℂ) - (dyadicShift n : ℂ) * z‖ := by
  have h1 : ‖(dyadicShift n : ℂ) * z‖ ≤ dyadicShift n := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (dyadicShift_pos n).le]
    exact mul_le_of_le_one_right (dyadicShift_pos n).le (mem_closedBall_zero_iff.mp hz)
  have htr : (1 : ℝ) - ‖(dyadicShift n : ℂ) * z‖ ≤
      ‖(1 : ℂ) - (dyadicShift n : ℂ) * z‖ := by
    simpa only [norm_one] using norm_sub_norm_le (1 : ℂ) ((dyadicShift n : ℂ) * z)
  linarith

private lemma dyadicShift_sub_succ (n : ℕ) :
    dyadicShift (n + 1) - dyadicShift n = (1 / 2 : ℝ) ^ (n + 2) := by
  dsimp only [dyadicShift]; rw [pow_succ]; ring

private lemma one_sub_dyadicShift_eq (n : ℕ) :
    1 - dyadicShift n = (1 / 2 : ℝ) ^ (n + 1) := by
  dsimp only [dyadicShift]; ring

private lemma bidiscBumpFun_succ_sub (n : ℕ) {z : ℂ} (hz : z ∈ closedUnitDisk) :
    bidiscBumpFun (n + 1) z - bidiscBumpFun n z =
      (((1 / 2 : ℝ) ^ (n + 2) : ℝ) : ℂ) * z * (1 - z) /
        ((1 - (dyadicShift (n + 1) : ℂ) * z) * (1 - (dyadicShift n : ℂ) * z)) := by
  have h1 := one_sub_dyadicShift_mul_ne_zero (n + 1) hz
  have h2 := one_sub_dyadicShift_mul_ne_zero n hz
  dsimp only [bidiscBumpFun]
  have hs : (dyadicShift (n + 1) : ℂ) - (dyadicShift n : ℂ) =
      (((1 / 2 : ℝ) ^ (n + 2) : ℝ) : ℂ) := by
    exact_mod_cast dyadicShift_sub_succ n
  rw [div_sub_div _ _ h1 h2, div_eq_div_iff (mul_ne_zero h1 h2) (mul_ne_zero h1 h2)]
  calc ((1 - z) * (1 - (dyadicShift n : ℂ) * z) -
        (1 - (dyadicShift (n + 1) : ℂ) * z) * (1 - z)) *
        ((1 - (dyadicShift (n + 1) : ℂ) * z) * (1 - (dyadicShift n : ℂ) * z))
      = ((dyadicShift (n + 1) : ℂ) - (dyadicShift n : ℂ)) * z * (1 - z) *
          ((1 - (dyadicShift (n + 1) : ℂ) * z) * (1 - (dyadicShift n : ℂ) * z)) := by ring
    _ = (((1 / 2 : ℝ) ^ (n + 2) : ℝ) : ℂ) * z * (1 - z) *
          ((1 - (dyadicShift (n + 1) : ℂ) * z) * (1 - (dyadicShift n : ℂ) * z)) := by rw [hs]

private lemma norm_bidiscBumpFun_succ_sub_le_left (n : ℕ) {z : ℂ} (hz : z ∈ closedUnitDisk) :
    ‖bidiscBumpFun (n + 1) z - bidiscBumpFun n z‖ ≤ 4 * (1 / 2 : ℝ) ^ (n + 2) / ‖1 - z‖ := by
  by_cases hz1 : z = 1
  · subst hz1; simp [bidiscBumpFun]
  have h1z_pos : 0 < ‖(1 : ℂ) - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hz1))
  rw [bidiscBumpFun_succ_sub n hz, norm_div, norm_mul, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hnum : (1 / 2 : ℝ) ^ (n + 2) * ‖z‖ * ‖1 - z‖ ≤ (1 / 2 : ℝ) ^ (n + 2) * 1 * ‖1 - z‖ := by
    gcongr; exact mem_closedBall_zero_iff.mp hz
  have hden : ‖(1 : ℂ) - z‖ ^ 2 / 4 ≤
      ‖(1 : ℂ) - (dyadicShift (n + 1) : ℂ) * z‖ * ‖(1 : ℂ) - (dyadicShift n : ℂ) * z‖ := by
    have ha := one_sub_le_two_mul_one_sub_dyadicShift (n := n + 1) hz
    have hb := one_sub_le_two_mul_one_sub_dyadicShift (n := n) hz
    nlinarith [norm_nonneg ((1 : ℂ) - z)]
  have h1 : (1 / 2 : ℝ) ^ (n + 2) * ‖z‖ * ‖1 - z‖ /
      (‖(1 : ℂ) - (dyadicShift (n + 1) : ℂ) * z‖ * ‖(1 : ℂ) - (dyadicShift n : ℂ) * z‖) ≤
      (1 / 2 : ℝ) ^ (n + 2) * ‖1 - z‖ / (‖(1 : ℂ) - z‖ ^ 2 / 4) := by
    refine div_le_div₀ (by positivity) ?_ (by positivity) hden
    simpa [mul_one] using hnum
  refine h1.trans_eq ?_
  have hne : ‖(1 : ℂ) - z‖ ≠ 0 := h1z_pos.ne'
  field_simp [hne]

private lemma norm_bidiscBumpFun_succ_sub_le_right (n : ℕ) {z : ℂ} (hz : z ∈ closedUnitDisk) :
    ‖bidiscBumpFun (n + 1) z - bidiscBumpFun n z‖ ≤ 2 * ‖1 - z‖ / (1 / 2 : ℝ) ^ (n + 1) := by
  rw [bidiscBumpFun_succ_sub n hz, norm_div, norm_mul, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hnum : (1 / 2 : ℝ) ^ (n + 2) * ‖z‖ * ‖1 - z‖ ≤ (1 / 2 : ℝ) ^ (n + 2) * 1 * ‖1 - z‖ := by
    gcongr; exact mem_closedBall_zero_iff.mp hz
  have hden1 : (1 / 2 : ℝ) ^ (n + 2) ≤ ‖(1 : ℂ) - (dyadicShift (n + 1) : ℂ) * z‖ := by
    simpa only [one_sub_dyadicShift_eq] using one_sub_dyadicShift_le_norm (n := n + 1) hz
  have hden2 : (1 / 2 : ℝ) ^ (n + 1) ≤ ‖(1 : ℂ) - (dyadicShift n : ℂ) * z‖ := by
    simpa only [one_sub_dyadicShift_eq] using one_sub_dyadicShift_le_norm (n := n) hz
  have hden : (1 / 2 : ℝ) ^ (n + 2) * (1 / 2 : ℝ) ^ (n + 1) ≤
      ‖(1 : ℂ) - (dyadicShift (n + 1) : ℂ) * z‖ * ‖(1 : ℂ) - (dyadicShift n : ℂ) * z‖ :=
    mul_le_mul hden1 hden2 (by positivity) (norm_nonneg _)
  have h1 : (1 / 2 : ℝ) ^ (n + 2) * ‖z‖ * ‖1 - z‖ /
      (‖(1 : ℂ) - (dyadicShift (n + 1) : ℂ) * z‖ * ‖(1 : ℂ) - (dyadicShift n : ℂ) * z‖) ≤
      (1 / 2 : ℝ) ^ (n + 2) * ‖1 - z‖ / ((1 / 2 : ℝ) ^ (n + 2) * (1 / 2 : ℝ) ^ (n + 1)) := by
    refine div_le_div₀ (by positivity) ?_ (by positivity) hden
    simpa [mul_one] using hnum
  refine h1.trans ?_
  have hp2 : (1 / 2 : ℝ) ^ (n + 2) ≠ 0 := by positivity
  have hp1 : (1 / 2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
  calc (1 / 2 : ℝ) ^ (n + 2) * ‖1 - z‖ / ((1 / 2 : ℝ) ^ (n + 2) * (1 / 2 : ℝ) ^ (n + 1))
      = ‖1 - z‖ / (1 / 2 : ℝ) ^ (n + 1) := by field_simp [hp2, hp1]
    _ ≤ 2 * ‖1 - z‖ / (1 / 2 : ℝ) ^ (n + 1) := by
        have hnn : 0 ≤ ‖(1 : ℂ) - z‖ := norm_nonneg _
        have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) := by positivity
        exact div_le_div_of_nonneg_right (by linarith) hpos.le

/-- Explicit disc-algebra building block `\varphi_n(z) = \frac{1}{10}(f_{n+1}(z) - f_n(z))` on
`\overline{\mathbb{D}}`, where `f_n(z) = (1 - z) / (1 - (1 - 2^{-(n+1)}) z)`. -/
def bidiscDiagFailTerm (n : ℕ) (z : closedUnitDisk) : ℂ :=
  (1 / 10 : ℂ) * (bidiscBumpFun (n + 1) z.1 - bidiscBumpFun n z.1)

private lemma continuous_bidiscBumpFun (n : ℕ) :
    Continuous (fun z : closedUnitDisk ↦ bidiscBumpFun n z.1) :=
  (continuous_const.sub continuous_subtype_val).div
    (continuous_const.sub (continuous_const.mul continuous_subtype_val))
    fun z ↦ one_sub_dyadicShift_mul_ne_zero n z.2

private lemma bidiscBumpFun_mem_diskAlgebra (n : ℕ) :
    (fun z : closedUnitDisk ↦ bidiscBumpFun n z.1) ∈ diskAlgebraOneSet := by
  let Fc : C(closedBall (0 : ℂ) 1, ℂ) :=
    ⟨fun z ↦ bidiscBumpFun n z.1, continuous_bidiscBumpFun n⟩
  have hdiff : DifferentiableOn ℂ (diskZeroExtend Fc) (Metric.ball (0 : ℂ) 1) := by
    refine (DifferentiableOn.div (differentiableOn_const 1 |>.sub differentiableOn_id)
      (differentiableOn_const 1 |>.sub (differentiableOn_const _ |>.mul differentiableOn_id))
      fun z hz ↦ one_sub_dyadicShift_mul_ne_zero n (ball_subset_closedBall hz)).congr
      fun z hz ↦ ?_
    rw [diskZeroExtend_of_mem _ (ball_subset_closedBall hz)]
    rfl
  exact (mem_diskAlgebraOneSet_iff).mpr ⟨⟨Fc, mem_diskAlgebra_iff.mpr hdiff⟩, fun _ ↦ rfl⟩

/-- Each building block `bidiscDiagFailTerm n` lies in the disc algebra `diskAlgebraOneSet`. -/
theorem bidiscDiagFailTerm_mem_diskAlgebra (n : ℕ) :
    bidiscDiagFailTerm n ∈ diskAlgebraOneSet := by
  have hsub := isUniformlyClosedSubspace_def diskAlgebraOneSet |>.mp
    isUniformlyClosedSubspace_diskAlgebraOneSet
  have hdiff : (fun z : closedUnitDisk ↦ bidiscBumpFun (n + 1) z.1) -
      (fun z : closedUnitDisk ↦ bidiscBumpFun n z.1) ∈ diskAlgebraOneSet :=
    hsub.2.1 _ (bidiscBumpFun_mem_diskAlgebra (n + 1)) _
      (by simpa only [neg_one_smul] using
        hsub.2.2.1 (-1 : ℂ) _ (bidiscBumpFun_mem_diskAlgebra n))
  have hsmul := hsub.2.2.1 (1 / 10 : ℂ) _ hdiff
  have heq : (1 / 10 : ℂ) • ((fun z : closedUnitDisk ↦ bidiscBumpFun (n + 1) z.1) -
      (fun z : closedUnitDisk ↦ bidiscBumpFun n z.1)) = bidiscDiagFailTerm n := rfl
  exact heq ▸ hsmul

private lemma sum_pow_half_le_two (s : Finset ℕ) (k₀ : ℕ) (hk₀ : ∀ n ∈ s, k₀ ≤ n) :
    ∑ n ∈ s, (1 / 2 : ℝ) ^ n ≤ 2 * (1 / 2 : ℝ) ^ k₀ := by
  have hle : ∑ n ∈ s, (1 / 2 : ℝ) ^ n ≤ ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + k₀) := by
    have hsum : Summable fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + k₀) := by
      simpa only [pow_add] using (summable_geometric_two).mul_right ((1 / 2 : ℝ) ^ k₀)
    let f : ℕ → ℕ := fun n ↦ n - k₀
    have hinj : Set.InjOn f s := fun a ha b hb hab ↦ by
      have ha' := hk₀ a ha; have hb' := hk₀ b hb
      dsimp only [f] at hab; omega
    have hmap : ∑ n ∈ s, (1 / 2 : ℝ) ^ n = ∑ n ∈ s, (1 / 2 : ℝ) ^ (f n + k₀) :=
      Finset.sum_congr rfl fun n hn ↦ by
        have := hk₀ n hn
        dsimp only [f]
        rw [Nat.sub_add_cancel this]
    rw [hmap, ← Finset.sum_image (f := fun j ↦ (1 / 2 : ℝ) ^ (j + k₀)) hinj]
    exact hsum.sum_le_tsum (s.image f) fun _ _ ↦ by positivity
  refine hle.trans_eq ?_
  simp_rw [pow_add, tsum_mul_right, tsum_geometric_two]

private lemma sum_norm_bidiscDiagFailTerm_le_one (s : Finset ℕ) (z : closedUnitDisk) :
    ∑ n ∈ s, ‖bidiscDiagFailTerm n z‖ ≤ 1 := by
  have hterm (n : ℕ) : ‖bidiscDiagFailTerm n z‖ =
      (1 / 10 : ℝ) * ‖bidiscBumpFun (n + 1) z.1 - bidiscBumpFun n z.1‖ := by
    simp [bidiscDiagFailTerm]
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  by_cases hz1 : z.1 = 1
  · have h0 : ∑ n ∈ s, ‖bidiscBumpFun (n + 1) z.1 - bidiscBumpFun n z.1‖ = 0 :=
      Finset.sum_eq_zero fun n _ ↦ by simp [hz1, bidiscBumpFun]
    rw [h0, mul_zero]; norm_num
  have hd_pos : 0 < ‖(1 : ℂ) - z.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hz1))
  let k₀ : ℕ := ⌈Real.log (1 / ‖(1 : ℂ) - z.1‖) / Real.log 2⌉₊
  let s₁ := s.filter (fun n ↦ n < k₀)
  let s₂ := s.filter (fun n ↦ k₀ ≤ n)
  have hsplit : ∑ n ∈ s, ‖bidiscBumpFun (n + 1) z.1 - bidiscBumpFun n z.1‖ =
      (∑ n ∈ s₁, ‖bidiscBumpFun (n + 1) z.1 - bidiscBumpFun n z.1‖) +
      (∑ n ∈ s₂, ‖bidiscBumpFun (n + 1) z.1 - bidiscBumpFun n z.1‖) := by
    rw [← Finset.sum_filter_add_sum_filter_not s (fun n ↦ n < k₀)]
    congr 2; ext n; simp [s₂]
  have h2_le : (1 : ℝ) / ‖(1 : ℂ) - z.1‖ ≤ (2 : ℝ) ^ k₀ := by
    by_cases h1 : 1 / ‖(1 : ℂ) - z.1‖ ≤ 1
    · exact h1.trans (one_le_pow₀ (by norm_num))
    · push Not at h1
      have hlog : Real.log (1 / ‖(1 : ℂ) - z.1‖) / Real.log 2 ≤ (k₀ : ℝ) := Nat.le_ceil _
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hmul : Real.log (1 / ‖(1 : ℂ) - z.1‖) ≤ (k₀ : ℝ) * Real.log 2 :=
        (div_le_iff₀ hlog2).mp hlog
      rw [← Real.exp_le_exp, Real.exp_log (by positivity), mul_comm,
        ← Real.rpow_def_of_pos (by norm_num), Real.rpow_natCast] at hmul
      exact hmul
  have hk₀_le_d : (1 / 2 : ℝ) ^ k₀ ≤ ‖(1 : ℂ) - z.1‖ := by
    rw [one_div, inv_pow, ← one_div]
    have hmul : 1 ≤ ‖(1 : ℂ) - z.1‖ * (2 : ℝ) ^ k₀ := by
      have h := (div_le_iff₀ hd_pos).mp h2_le
      linarith
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ k₀)).mpr hmul
  have hs₂_le : ∑ n ∈ s₂, ‖bidiscBumpFun (n + 1) z.1 - bidiscBumpFun n z.1‖ ≤ 2 := by
    have hb : ∑ n ∈ s₂, ‖bidiscBumpFun (n + 1) z.1 - bidiscBumpFun n z.1‖ ≤
        ∑ n ∈ s₂, 4 * (1 / 2 : ℝ) ^ (n + 2) / ‖(1 : ℂ) - z.1‖ :=
      Finset.sum_le_sum fun n _ ↦ norm_bidiscBumpFun_succ_sub_le_left n z.2
    have heq : ∑ n ∈ s₂, 4 * (1 / 2 : ℝ) ^ (n + 2) / ‖(1 : ℂ) - z.1‖ =
        ((1 : ℝ) / ‖(1 : ℂ) - z.1‖) * ∑ n ∈ s₂, (1 / 2 : ℝ) ^ n := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [pow_add]; ring
    have hsum2 := sum_pow_half_le_two s₂ k₀ fun n hn ↦ (Finset.mem_filter.mp hn).2
    refine hb.trans (heq ▸ ?_)
    calc ((1 : ℝ) / ‖(1 : ℂ) - z.1‖) * ∑ n ∈ s₂, (1 / 2 : ℝ) ^ n
        ≤ ((1 : ℝ) / ‖(1 : ℂ) - z.1‖) * (2 * (1 / 2 : ℝ) ^ k₀) := by gcongr
      _ = 2 * ((1 / 2 : ℝ) ^ k₀ / ‖(1 : ℂ) - z.1‖) := by ring
      _ ≤ 2 * 1 := by gcongr; exact (div_le_one hd_pos).mpr hk₀_le_d
      _ = 2 := mul_one 2
  have hs₁_le : ∑ n ∈ s₁, ‖bidiscBumpFun (n + 1) z.1 - bidiscBumpFun n z.1‖ ≤ 8 := by
    by_cases hk₀0 : k₀ = 0
    · have hemp : s₁ = ∅ := Finset.filter_eq_empty_iff.mpr fun n _ hn ↦ by omega
      rw [hemp, Finset.sum_empty]; norm_num
    · have hk₀_pos : 1 ≤ k₀ := Nat.pos_of_ne_zero hk₀0
      have hd_lt : ‖(1 : ℂ) - z.1‖ < (1 / 2 : ℝ) ^ (k₀ - 1) := by
        have hlt_ceil : (k₀ : ℝ) - 1 < Real.log (1 / ‖(1 : ℂ) - z.1‖) / Real.log 2 := by
          by_contra hle
          push Not at hle
          have hk_le : ⌈Real.log (1 / ‖(1 : ℂ) - z.1‖) / Real.log 2⌉₊ ≤ k₀ - 1 := by
            rw [Nat.ceil_le, Nat.cast_sub hk₀_pos, Nat.cast_one]
            exact hle
          change k₀ ≤ k₀ - 1 at hk_le
          omega
        have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hmul : ((k₀ - 1 : ℕ) : ℝ) * Real.log 2 < Real.log (1 / ‖(1 : ℂ) - z.1‖) := by
          rw [Nat.cast_sub hk₀_pos, Nat.cast_one]
          exact (lt_div_iff₀ hlog2).mp hlt_ceil
        rw [← Real.exp_lt_exp, Real.exp_log (by positivity), mul_comm,
          ← Real.rpow_def_of_pos (by norm_num), Real.rpow_natCast] at hmul
        rw [one_div, inv_pow, ← one_div]
        have hmul' : ‖(1 : ℂ) - z.1‖ * (2 : ℝ) ^ (k₀ - 1) < 1 := by
          have h := (lt_div_iff₀ hd_pos).mp hmul
          linarith
        exact (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ (k₀ - 1))).mpr hmul'
      have hb : ∑ n ∈ s₁, ‖bidiscBumpFun (n + 1) z.1 - bidiscBumpFun n z.1‖ ≤
          ∑ n ∈ s₁, 2 * ‖(1 : ℂ) - z.1‖ / (1 / 2 : ℝ) ^ (n + 1) :=
        Finset.sum_le_sum fun n _ ↦ norm_bidiscBumpFun_succ_sub_le_right n z.2
      have hfin : ∑ n ∈ s₁, 2 * ‖(1 : ℂ) - z.1‖ / (1 / 2 : ℝ) ^ (n + 1) ≤
          ∑ n ∈ Finset.range k₀, 2 * ‖(1 : ℂ) - z.1‖ / (1 / 2 : ℝ) ^ (n + 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun n hn ↦
          Finset.mem_range.mpr (Finset.mem_filter.mp hn).2) fun _ _ _ ↦ by positivity
      have hgeom : ∑ n ∈ Finset.range k₀, 2 * ‖(1 : ℂ) - z.1‖ / (1 / 2 : ℝ) ^ (n + 1) =
          4 * ‖(1 : ℂ) - z.1‖ * ((2 : ℝ) ^ k₀ - 1) := by
        have hsum_pow : ∑ n ∈ Finset.range k₀, (2 : ℝ) ^ n = 2 ^ k₀ - 1 := by
          have hg := geom_sum_mul (2 : ℝ) k₀
          linarith
        have hcongr : ∑ n ∈ Finset.range k₀, 2 * ‖(1 : ℂ) - z.1‖ / (1 / 2 : ℝ) ^ (n + 1) =
            (4 * ‖(1 : ℂ) - z.1‖) * ∑ n ∈ Finset.range k₀, (2 : ℝ) ^ n := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          have hp : (1 / 2 : ℝ) ^ (n + 1) = ((2 : ℝ) ^ (n + 1))⁻¹ := by
            rw [one_div, inv_pow]
          rw [hp, div_inv_eq_mul, pow_succ']
          ring
        rw [hcongr, hsum_pow]
      have hbound : 4 * ‖(1 : ℂ) - z.1‖ * ((2 : ℝ) ^ k₀ - 1) ≤ 8 := by
        have hk2 : (2 : ℝ) ^ k₀ = 2 * (2 : ℝ) ^ (k₀ - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hk₀_pos, pow_succ']
        have hlt2 : ‖(1 : ℂ) - z.1‖ * (2 : ℝ) ^ (k₀ - 1) < 1 := by
          have h := hd_lt
          rw [one_div, inv_pow, ← one_div,
            lt_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ (k₀ - 1))] at h
          exact h
        have h1 : ‖(1 : ℂ) - z.1‖ * ((2 : ℝ) ^ k₀ - 1) ≤ 2 := by
          rw [hk2]
          nlinarith [norm_nonneg ((1 : ℂ) - z.1)]
        linarith
      exact (hb.trans hfin).trans (hgeom.symm ▸ hbound)
  linarith

private lemma summable_norm_bidiscDiagFailTerm (z : closedUnitDisk) :
    Summable fun n ↦ ‖bidiscDiagFailTerm n z‖ :=
  summable_of_sum_le (fun _ ↦ norm_nonneg _) fun s ↦ sum_norm_bidiscDiagFailTerm_le_one s z

private lemma tsum_norm_sq_bidiscDiagFailTerm_le_one (z : closedUnitDisk) :
    Summable (fun n ↦ ‖bidiscDiagFailTerm n z‖ ^ 2) ∧
      (∑' n, ‖bidiscDiagFailTerm n z‖ ^ 2) ≤ 1 := by
  have h1 : Summable fun n ↦ ‖bidiscDiagFailTerm n z‖ := summable_norm_bidiscDiagFailTerm z
  have hts : ∑' n, ‖bidiscDiagFailTerm n z‖ ≤ 1 :=
    h1.tsum_le_of_sum_le fun s ↦ sum_norm_bidiscDiagFailTerm_le_one s z
  have hle1 (n : ℕ) : ‖bidiscDiagFailTerm n z‖ ≤ 1 :=
    (h1.le_tsum n fun _ _ ↦ norm_nonneg _).trans hts
  have hle_sq (n : ℕ) : ‖bidiscDiagFailTerm n z‖ ^ 2 ≤ ‖bidiscDiagFailTerm n z‖ := by
    nlinarith [norm_nonneg (bidiscDiagFailTerm n z), hle1 n]
  have h2 : Summable fun n ↦ ‖bidiscDiagFailTerm n z‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hle_sq h1
  exact ⟨h2, (h2.tsum_le_tsum hle_sq h1).trans hts⟩

private lemma bidiscDiagFailTerm_isSquareBoundedSeq : IsSquareBoundedSeq bidiscDiagFailTerm :=
  (isSquareBoundedSeq_def _).mpr
    ⟨fun z ↦ (tsum_norm_sq_bidiscDiagFailTerm_le_one z).1,
      1, zero_le_one, fun z ↦ (tsum_norm_sq_bidiscDiagFailTerm_le_one z).2.trans (by norm_num)⟩

/-- Explicit counterexample kernel on `\overline{\mathbb{D}}^2` in
`\mathrm{C}_{\mathrm{A}}(\mathbb{D}) \otimes_{\mathrm{h}} \mathrm{C}_{\mathrm{A}}(\mathbb{D})`:
`\Phi(z, w) = \sum_{n=0}^{\infty} \varphi_n(z) \varphi_n(w)`. -/
def bidiscDiagFailKernel (p : closedUnitDisk × closedUnitDisk) : ℂ :=
  ∑' n : ℕ, bidiscDiagFailTerm n p.1 * bidiscDiagFailTerm n p.2

/-- **Bidisc membership in `C_A \otimes_h C_A`**:
`bidiscDiagFailKernel ∈ \mathrm{C}_{\mathrm{A}}(\mathbb{D}) \otimes_{\mathrm{h}}
\mathrm{C}_{\mathrm{A}}(\mathbb{D})` with Haagerup norm at most `1`. -/
theorem bidiscDiagFailKernel_mem_haagerup_diskAlg :
    MemHaagerupTensor diskAlgebraOneSet diskAlgebraOneSet
        (Function.curry bidiscDiagFailKernel) ∧
      haagerupNorm diskAlgebraOneSet diskAlgebraOneSet
        (Function.curry bidiscDiagFailKernel) ≤ 1 := by
  have hs := bidiscDiagFailTerm_isSquareBoundedSeq
  have hrep : IsHaagerupRepresentation diskAlgebraOneSet diskAlgebraOneSet
      (Function.curry bidiscDiagFailKernel) bidiscDiagFailTerm bidiscDiagFailTerm :=
    (isHaagerupRepresentation_def _ _ _ _ _).mpr
      ⟨bidiscDiagFailTerm_mem_diskAlgebra, bidiscDiagFailTerm_mem_diskAlgebra, hs, hs,
        fun z w ↦ (hs.summable_mul hs z w).hasSum⟩
  have hmem : MemHaagerupTensor diskAlgebraOneSet diskAlgebraOneSet
      (Function.curry bidiscDiagFailKernel) :=
    (memHaagerupTensor_def _ _ _).mpr ⟨bidiscDiagFailTerm, bidiscDiagFailTerm, hrep⟩
  have hsq : seqSquareNorm bidiscDiagFailTerm ≤ 1 :=
    (hs.seqSquareNorm_le_iff zero_le_one).mpr fun z ↦
      (tsum_norm_sq_bidiscDiagFailTerm_le_one z).2.trans (by norm_num)
  exact ⟨hmem, hrep.haagerupNorm_le.trans (by nlinarith [seqSquareNorm_nonneg bidiscDiagFailTerm])⟩

/-- **Bidisc membership in `\mathfrak{M}_{\mathrm{A}}(\mathbb{D}^2)` and slice algebra**:
`bidiscDiagFailKernel` satisfies every hypothesis of Lemma 2 and
Theorem 5, with `analyticSchurNormBidisc ≤ 1`. -/
theorem bidiscDiagFailKernel_isAnalyticSchurMultiplier :
    IsAnalyticSchurMultiplierBidisc bidiscDiagFailKernel ∧
      MemBidiscSliceDiskAlgTwo bidiscDiagFailKernel ∧
      analyticSchurNormBidisc bidiscDiagFailKernel ≤ 1 := by
  have ⟨hmem, hle⟩ := bidiscDiagFailKernel_mem_haagerup_diskAlg
  have ⟨hA, hS⟩ := (analyticSchurBidisc_sliceDiskAlg_iff_haagerup bidiscDiagFailKernel).mpr hmem
  have ⟨hnorm, _⟩ := haagerupNorm_bidisc_diskAlg_eq hmem
  exact ⟨hA, hS, hnorm ▸ hle⟩

private lemma bidiscDiagFailKernel_one_one :
    bidiscDiagFailKernel (⟨1, mem_closedBall_zero_iff.mpr (by norm_num)⟩,
      ⟨1, mem_closedBall_zero_iff.mpr (by norm_num)⟩) = 0 := by
  have h0 (n : ℕ) : bidiscDiagFailTerm n ⟨1, mem_closedBall_zero_iff.mpr (by norm_num)⟩ = 0 := by
    simp [bidiscDiagFailTerm, bidiscBumpFun]
  simp [bidiscDiagFailKernel, h0]

private lemma bidiscDiagFailTerm_ofReal_nonneg (n : ℕ) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    ∃ a : ℝ, 0 ≤ a ∧ bidiscDiagFailTerm n ⟨(r : ℂ), by
        simpa [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr.1] using hr.2⟩ =
      (a : ℂ) := by
  have hz : (r : ℂ) ∈ closedUnitDisk := by
    simpa [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr.1] using hr.2
  have hd1 : 0 < 1 - dyadicShift (n + 1) * r := by
    have hlt := dyadicShift_lt_one (n + 1)
    have hp := (dyadicShift_pos (n + 1)).le
    nlinarith [hr.1, hr.2]
  have hd2 : 0 < 1 - dyadicShift n * r := by
    have hlt := dyadicShift_lt_one n
    have hp := (dyadicShift_pos n).le
    nlinarith [hr.1, hr.2]
  let a : ℝ := (1 / 10 : ℝ) * (((1 / 2 : ℝ) ^ (n + 2) * r * (1 - r)) /
    ((1 - dyadicShift (n + 1) * r) * (1 - dyadicShift n * r)))
  have ha : 0 ≤ a := by
    have hpow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 2) := by positivity
    have h1r : 0 ≤ 1 - r := sub_nonneg.mpr hr.2
    have hnum : 0 ≤ (1 / 2 : ℝ) ^ (n + 2) * r * (1 - r) :=
      mul_nonneg (mul_nonneg hpow hr.1) h1r
    exact mul_nonneg (by norm_num) (div_nonneg hnum (mul_nonneg hd1.le hd2.le))
  refine ⟨a, ha, ?_⟩
  dsimp only [bidiscDiagFailTerm]
  rw [bidiscBumpFun_succ_sub n hz]
  push_cast [a]
  ring

private lemma bidiscDiagFailTerm_at_dyadicShift (m : ℕ) (hm : 1 ≤ m) :
    ∃ a : ℝ, (1 / 160 : ℝ) ≤ a ∧
      bidiscDiagFailTerm m ⟨(dyadicShift m : ℂ), by
        simpa [mem_closedBall_zero_iff, Complex.norm_real,
          Real.norm_of_nonneg (dyadicShift_pos m).le] using (dyadicShift_lt_one m).le⟩ =
        (a : ℂ) := by
  let δ : ℝ := (1 / 2 : ℝ) ^ (m + 1)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / 4 := by
    calc (1 / 2 : ℝ) ^ (m + 1) ≤ (1 / 2 : ℝ) ^ (1 + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 4 := by norm_num
  have hr_mem : dyadicShift m ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(dyadicShift_pos m).le, (dyadicShift_lt_one m).le⟩
  obtain ⟨a, ha0, ha_eq⟩ := bidiscDiagFailTerm_ofReal_nonneg m hr_mem
  have hz : (dyadicShift m : ℂ) ∈ closedUnitDisk := by
    simpa [mem_closedBall_zero_iff, Complex.norm_real,
      Real.norm_of_nonneg (dyadicShift_pos m).le] using (dyadicShift_lt_one m).le
  have hs_eq : dyadicShift m = 1 - δ := rfl
  have hs1_eq : dyadicShift (m + 1) = 1 - δ / 2 := by
    dsimp only [dyadicShift, δ]; rw [pow_succ]; ring
  have hpow2 : (1 / 2 : ℝ) ^ (m + 2) = δ / 2 := by dsimp only [δ]; rw [pow_succ]; ring
  have hsub_val : bidiscDiagFailTerm m ⟨(dyadicShift m : ℂ), hz⟩ =
      (((1 / 10 : ℝ) * (((δ / 2) * (1 - δ) * δ) /
        ((1 - (1 - δ / 2) * (1 - δ)) * (1 - (1 - δ) * (1 - δ)))) : ℝ) : ℂ) := by
    dsimp only [bidiscDiagFailTerm]
    rw [bidiscBumpFun_succ_sub m hz, hpow2, hs_eq, hs1_eq]
    push_cast
    ring
  have ha_val : a = (1 / 10 : ℝ) * (((δ / 2) * (1 - δ) * δ) /
      ((1 - (1 - δ / 2) * (1 - δ)) * (1 - (1 - δ) * (1 - δ)))) := by
    exact_mod_cast ha_eq.symm.trans hsub_val
  have halg : (δ / 2) * (1 - δ) * δ /
      ((1 - (1 - δ / 2) * (1 - δ)) * (1 - (1 - δ) * (1 - δ))) =
      (1 - δ) / ((3 - δ) * (2 - δ)) := by
    have hd1 : 1 - (1 - δ / 2) * (1 - δ) = δ * (3 - δ) / 2 := by ring
    have hd2 : 1 - (1 - δ) * (1 - δ) = δ * (2 - δ) := by ring
    rw [hd1, hd2]
    have hδ0 : δ ≠ 0 := hδ_pos.ne'
    have h3 : 3 - δ ≠ 0 := by linarith
    have h2 : 2 - δ ≠ 0 := by linarith
    field_simp [hδ0, h3, h2]
  have hlb : (1 / 16 : ℝ) ≤ (1 - δ) / ((3 - δ) * (2 - δ)) := by
    have hnum : (3 / 4 : ℝ) ≤ 1 - δ := by linarith
    have h1δ : 0 ≤ 1 - δ := by linarith
    have hden_pos : 0 < (3 - δ) * (2 - δ) := by nlinarith
    have hden_le : (3 - δ) * (2 - δ) ≤ 6 := by nlinarith
    have hle1 : (1 / 16 : ℝ) ≤ (3 / 4 : ℝ) / 6 := by norm_num
    exact hle1.trans (div_le_div₀ h1δ hnum hden_pos hden_le)
  refine ⟨a, ?_, ha_eq⟩
  rw [ha_val, halg]; linarith

private lemma bidiscDiagFailKernel_at_dyadicShift_re (m : ℕ) (hm : 1 ≤ m) :
    (1 / 25600 : ℝ) ≤ (bidiscDiagFailKernel (⟨(dyadicShift m : ℂ), by
        simpa [mem_closedBall_zero_iff, Complex.norm_real,
          Real.norm_of_nonneg (dyadicShift_pos m).le] using (dyadicShift_lt_one m).le⟩,
      ⟨(dyadicShift m : ℂ), by
        simpa [mem_closedBall_zero_iff, Complex.norm_real,
          Real.norm_of_nonneg (dyadicShift_pos m).le] using (dyadicShift_lt_one m).le⟩)).re := by
  let z : closedUnitDisk := ⟨(dyadicShift m : ℂ), by
    simpa [mem_closedBall_zero_iff, Complex.norm_real,
      Real.norm_of_nonneg (dyadicShift_pos m).le] using (dyadicShift_lt_one m).le⟩
  have hsum : Summable fun n ↦ bidiscDiagFailTerm n z * bidiscDiagFailTerm n z :=
    bidiscDiagFailTerm_isSquareBoundedSeq.summable_mul bidiscDiagFailTerm_isSquareBoundedSeq z z
  have hre : (bidiscDiagFailKernel (z, z)).re =
      ∑' n, (bidiscDiagFailTerm n z * bidiscDiagFailTerm n z).re := by
    rw [bidiscDiagFailKernel]
    exact Complex.reCLM.map_tsum hsum
  have hnn (n : ℕ) : 0 ≤ (bidiscDiagFailTerm n z * bidiscDiagFailTerm n z).re := by
    obtain ⟨a, ha, ha_eq⟩ := bidiscDiagFailTerm_ofReal_nonneg n
      ⟨(dyadicShift_pos m).le, (dyadicShift_lt_one m).le⟩
    change bidiscDiagFailTerm n z = (a : ℂ) at ha_eq
    rw [ha_eq]
    norm_cast
    exact mul_self_nonneg a
  have hsum_re : Summable fun n ↦ (bidiscDiagFailTerm n z * bidiscDiagFailTerm n z).re :=
    Complex.reCLM.summable hsum
  have hm_term : (1 / 25600 : ℝ) ≤ (bidiscDiagFailTerm m z * bidiscDiagFailTerm m z).re := by
    obtain ⟨a, ha, ha_eq⟩ := bidiscDiagFailTerm_at_dyadicShift m hm
    change bidiscDiagFailTerm m z = (a : ℂ) at ha_eq
    rw [ha_eq]
    norm_cast
    nlinarith
  exact hm_term.trans (hre ▸ hsum_re.le_tsum m fun n _ ↦ hnn n)

/-- **Pointwise diagonal failure on `\overline{\mathbb{D}}^2`**:
for the explicit analytic Schur multiplier `bidiscDiagFailKernel` (which lies in
`C_A \otimes_h C_A \subseteq \mathfrak{M}_{\mathrm{A}}(\mathbb{D}^2)`), the radial dilations
`\Phi_r(1, 1) = \Phi(r, r)` do **not** converge to `\Phi(1, 1) = 0` as `r \to 1^-`
(`AnalMult.tex:676, 724`). -/
theorem bidiscDiagFailKernel_not_tendsto_diagonal_one :
    ¬ Tendsto (fun r : ℝ ↦
        bidiscDiagFailKernel (radialScaleClosedDisk r
            ⟨1, mem_closedBall_zero_iff.mpr (by norm_num)⟩,
          radialScaleClosedDisk r
            ⟨1, mem_closedBall_zero_iff.mpr (by norm_num)⟩))
      (𝓝[<] (1 : ℝ))
      (𝓝 (bidiscDiagFailKernel (⟨1, mem_closedBall_zero_iff.mpr (by norm_num)⟩,
        ⟨1, mem_closedBall_zero_iff.mpr (by norm_num)⟩))) := by
  intro hlim
  rw [bidiscDiagFailKernel_one_one] at hlim
  have hre : Tendsto (fun r : ℝ ↦
      (bidiscDiagFailKernel (radialScaleClosedDisk r
          ⟨1, mem_closedBall_zero_iff.mpr (by norm_num)⟩,
        radialScaleClosedDisk r
          ⟨1, mem_closedBall_zero_iff.mpr (by norm_num)⟩)).re)
      (𝓝[<] (1 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa [Function.comp_def] using Complex.continuous_re.continuousAt.tendsto.comp hlim
  have hdy : Tendsto dyadicShift atTop (𝓝[<] (1 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall dyadicShift_lt_one⟩
    have hpow : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    have hsub : Tendsto (fun m : ℕ ↦ (1 : ℝ) - (1 / 2 : ℝ) ^ (m + 1)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hpow
    rw [sub_zero] at hsub
    exact hsub
  have hseq := hre.comp hdy
  have hge : ∀ᶠ m in atTop, (1 / 25600 : ℝ) ≤
      (bidiscDiagFailKernel (radialScaleClosedDisk (dyadicShift m)
          ⟨1, mem_closedBall_zero_iff.mpr (by norm_num)⟩,
        radialScaleClosedDisk (dyadicShift m)
          ⟨1, mem_closedBall_zero_iff.mpr (by norm_num)⟩)).re := by
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hrs : radialScaleClosedDisk (dyadicShift m)
        ⟨1, mem_closedBall_zero_iff.mpr (by norm_num)⟩ =
        ⟨(dyadicShift m : ℂ), by
          simpa [mem_closedBall_zero_iff, Complex.norm_real,
            Real.norm_of_nonneg (dyadicShift_pos m).le] using (dyadicShift_lt_one m).le⟩ := by
      ext
      rw [coe_radialScaleClosedDisk_of_mem_Icc ⟨(dyadicShift_pos m).le, (dyadicShift_lt_one m).le⟩]
      simp
    rw [hrs]
    exact bidiscDiagFailKernel_at_dyadicShift_re m hm
  have hlim_ge := ge_of_tendsto hseq hge
  norm_num at hlim_ge

/-- **Strong `\mathfrak{M}_{\mathrm{d}}`-norm failure on `\overline{\mathbb{D}}^2`**:
for `Φ = bidiscDiagFailKernel`,
`\|\Phi - \Phi_r\|_{\mathfrak{M}_{\mathrm{d}}(\overline{\mathbb{D}}^2)}`
does **not** converge to `0` as `r \to 1^-` (`AnalMult.tex:676, 724`). -/
theorem bidiscDiagFailKernel_not_tendsto_discreteSchurNorm_closed :
    ¬ Tendsto (fun r : ℝ ↦
        discreteSchurNorm (fun z w : closedUnitDisk ↦
          bidiscDiagFailKernel (z, w) -
            bidiscDiagFailKernel (radialScaleClosedDisk r z, radialScaleClosedDisk r w)))
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  intro hlim
  apply bidiscDiagFailKernel_not_tendsto_diagonal_one
  rw [bidiscDiagFailKernel_one_one, tendsto_iff_norm_sub_tendsto_zero]
  let oneD : closedUnitDisk := ⟨1, mem_closedBall_zero_iff.mpr (by norm_num)⟩
  have hle : ∀ r : ℝ, ‖bidiscDiagFailKernel (radialScaleClosedDisk r oneD,
        radialScaleClosedDisk r oneD) - 0‖ ≤
      discreteSchurNorm (fun z w : closedUnitDisk ↦
        bidiscDiagFailKernel (z, w) -
          bidiscDiagFailKernel (radialScaleClosedDisk r z, radialScaleClosedDisk r w)) := fun r ↦ by
    let M : closedUnitDisk → closedUnitDisk → ℂ := fun z w ↦
      bidiscDiagFailKernel (z, w) -
        bidiscDiagFailKernel (radialScaleClosedDisk r z, radialScaleClosedDisk r w)
    have hmem : MemHaagerupTensor diskAlgebraOneSet diskAlgebraOneSet
        (Function.curry bidiscDiagFailKernel) := bidiscDiagFailKernel_mem_haagerup_diskAlg.1
    have hΦ : IsDiscreteSchurMultiplier (fun z w : closedUnitDisk ↦ bidiscDiagFailKernel (z, w)) :=
      isDiscreteSchurMultiplier_of_memHaagerupTensor hmem
    have hΦr : IsDiscreteSchurMultiplier (fun z w : closedUnitDisk ↦
        bidiscDiagFailKernel (radialScaleClosedDisk r z, radialScaleClosedDisk r w)) :=
      isDiscreteSchurMultiplier_comp hΦ (radialScaleClosedDisk r) (radialScaleClosedDisk r)
    have hM : IsDiscreteSchurMultiplier M := isDiscreteSchurMultiplier_sub hΦ hΦr
    have hsub : ‖M oneD oneD‖ ≤ discreteSchurNorm M :=
      norm_entry_le_discreteSchurNorm hM oneD oneD
    change ‖bidiscDiagFailKernel (oneD, oneD) -
          bidiscDiagFailKernel (radialScaleClosedDisk r oneD, radialScaleClosedDisk r oneD)‖ ≤
        discreteSchurNorm M at hsub
    rw [bidiscDiagFailKernel_one_one] at hsub
    simpa [norm_neg] using hsub
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hle hlim

private def negFlipDiskAlg : DiskAlgebra →ₐ[ℂ] DiskAlgebra where
  toFun g :=
    let f : C(closedBall (0 : ℂ) 1, ℂ) :=
      ⟨fun w ↦ g.1 ⟨-w.1, by simpa only [mem_closedBall_zero_iff, norm_neg] using
          mem_closedBall_zero_iff.mp w.2⟩,
        g.1.continuous.comp (continuous_subtype_val.neg.subtype_mk fun w ↦ by
          change -w.1 ∈ closedBall (0 : ℂ) 1
          rw [mem_closedBall_zero_iff, norm_neg]
          exact mem_closedBall_zero_iff.mp w.2)⟩
    ⟨f, (mem_diskAlgebra_iff).mpr <| by
        have hcomp : DifferentiableOn ℂ (fun ζ : ℂ ↦ diskZeroExtend g.1 (-ζ))
            (Metric.ball (0 : ℂ) 1) :=
          g.2.comp differentiableOn_id.neg fun ζ hζ ↦ by simpa using hζ
        refine hcomp.congr fun ζ hζ ↦ ?_
        have hζc : ζ ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hζ
        have hneg : -ζ ∈ closedBall (0 : ℂ) 1 := by
          simpa only [mem_closedBall_zero_iff, norm_neg] using mem_closedBall_zero_iff.mp hζc
        rw [diskZeroExtend_of_mem f hζc, diskZeroExtend_of_mem g.1 hneg]
        rfl⟩
  map_one' := by apply Subtype.ext; ext w; rfl
  map_mul' f g := by apply Subtype.ext; ext w; rfl
  map_zero' := by apply Subtype.ext; ext w; rfl
  map_add' f g := by apply Subtype.ext; ext w; rfl
  commutes' c := by apply Subtype.ext; ext w; rfl

private lemma negFlipDiskAlg_apply (g : DiskAlgebra) (w : closedBall (0 : ℂ) 1) :
    (negFlipDiskAlg g).1 w =
      g.1 ⟨-w.1, by simpa only [mem_closedBall_zero_iff, norm_neg] using
        mem_closedBall_zero_iff.mp w.2⟩ := rfl

private lemma neg_cayley_mem_closedUnitDisk (z : closedUpperHalfPlane) :
    -((z.1 - I) / (z.1 + I)) ∈ closedUnitDisk := by
  have hc := (cayley_mem_closedBall_sdiff_one z.2).1
  rw [closedUnitDisk_def]
  simpa [mem_closedBall_zero_iff] using hc

/-- Explicit vanishing-at-infinity UHP building block obtained by Cayley pullback of
`bidiscDiagFailTerm n` via `z ↦ -((z - i) / (z + i))`. -/
def uhpDiagFailTerm (n : ℕ) (z : closedUpperHalfPlane) : ℂ :=
  bidiscDiagFailTerm n ⟨-((z.1 - I) / (z.1 + I)), neg_cayley_mem_closedUnitDisk z⟩

/-- Each `uhpDiagFailTerm n` belongs to `\mathrm{C}_{\mathrm{A}}(\mathbb{C}_+)`. -/
theorem uhpDiagFailTerm_mem_uhpVanishing (n : ℕ) :
    uhpDiagFailTerm n ∈ uhpVanishingOneSet := by
  have hd := bidiscDiagFailTerm_mem_diskAlgebra n
  rw [mem_diskAlgebraOneSet_iff] at hd
  obtain ⟨G, hG⟩ := hd
  refine (mem_uhpVanishingOneSet_iff).mpr
    ⟨halfPlaneVanishingEquivDiskAlgebra.symm (negFlipDiskAlg G), fun z ↦ ?_⟩
  rw [halfPlaneVanishingEquivDiskAlgebra_symm_apply, negFlipDiskAlg_apply]
  exact hG ⟨-((z.1 - I) / (z.1 + I)), neg_cayley_mem_closedUnitDisk z⟩

private lemma uhpDiagFailTerm_isSquareBoundedSeq : IsSquareBoundedSeq uhpDiagFailTerm :=
  (isSquareBoundedSeq_def _).mpr
    ⟨fun z ↦ (tsum_norm_sq_bidiscDiagFailTerm_le_one
        ⟨-((z.1 - I) / (z.1 + I)), neg_cayley_mem_closedUnitDisk z⟩).1,
      1, zero_le_one, fun z ↦
        (tsum_norm_sq_bidiscDiagFailTerm_le_one
          ⟨-((z.1 - I) / (z.1 + I)), neg_cayley_mem_closedUnitDisk z⟩).2.trans (by norm_num)⟩

/-- Explicit counterexample kernel on `\overline{\mathbb{C}_+}^2` in
`\mathrm{C}_{\mathrm{A}}(\mathbb{C}_+) \otimes_{\mathrm{h}} \mathrm{C}_{\mathrm{A}}(\mathbb{C}_+)`.
-/
def uhpDiagFailKernel (p : closedUpperHalfPlane × closedUpperHalfPlane) : ℂ :=
  ∑' n : ℕ, uhpDiagFailTerm n p.1 * uhpDiagFailTerm n p.2

/-- **UHP membership in `C_A(\mathbb{C}_+) \otimes_h C_A(\mathbb{C}_+)`**:
`uhpDiagFailKernel ∈ \mathrm{C}_{\mathrm{A}}(\mathbb{C}_+) \otimes_{\mathrm{h}}
\mathrm{C}_{\mathrm{A}}(\mathbb{C}_+)` with Haagerup norm at most `1`. -/
theorem uhpDiagFailKernel_mem_haagerup_vanishing :
    MemHaagerupTensor uhpVanishingOneSet uhpVanishingOneSet (Function.curry uhpDiagFailKernel) ∧
      haagerupNorm uhpVanishingOneSet uhpVanishingOneSet
        (Function.curry uhpDiagFailKernel) ≤ 1 := by
  have hs := uhpDiagFailTerm_isSquareBoundedSeq
  have hrep : IsHaagerupRepresentation uhpVanishingOneSet uhpVanishingOneSet
      (Function.curry uhpDiagFailKernel) uhpDiagFailTerm uhpDiagFailTerm :=
    (isHaagerupRepresentation_def _ _ _ _ _).mpr
      ⟨uhpDiagFailTerm_mem_uhpVanishing, uhpDiagFailTerm_mem_uhpVanishing, hs, hs,
        fun z w ↦ (hs.summable_mul hs z w).hasSum⟩
  have hmem : MemHaagerupTensor uhpVanishingOneSet uhpVanishingOneSet
      (Function.curry uhpDiagFailKernel) :=
    (memHaagerupTensor_def _ _ _).mpr ⟨uhpDiagFailTerm, uhpDiagFailTerm, hrep⟩
  have hsq : seqSquareNorm uhpDiagFailTerm ≤ 1 :=
    (hs.seqSquareNorm_le_iff zero_le_one).mpr fun z ↦
      (tsum_norm_sq_bidiscDiagFailTerm_le_one
        ⟨-((z.1 - I) / (z.1 + I)), neg_cayley_mem_closedUnitDisk z⟩).2.trans (by norm_num)
  exact ⟨hmem, hrep.haagerupNorm_le.trans (by nlinarith [seqSquareNorm_nonneg uhpDiagFailTerm])⟩

/-- **UHP membership in `\mathfrak{M}_{\mathrm{A}}(\mathbb{C}_+^2)` and slice algebra**:
`uhpDiagFailKernel` satisfies every hypothesis of Lemma 1 and Theorems 1--3,
with `analyticSchurNormUHP ≤ 1`. -/
theorem uhpDiagFailKernel_isAnalyticSchurMultiplier :
    IsAnalyticSchurMultiplierUHP uhpDiagFailKernel ∧
      MemUHPSliceVanishingTwo uhpDiagFailKernel ∧
      analyticSchurNormUHP uhpDiagFailKernel ≤ 1 := by
  have ⟨hmem, hle⟩ := uhpDiagFailKernel_mem_haagerup_vanishing
  have ⟨hA, hV⟩ := (analyticSchur_sliceVanishing_iff_haagerup uhpDiagFailKernel).mpr hmem
  have ⟨hnorm, _⟩ := haagerupNorm_uhpVanishing_eq hmem
  exact ⟨hA, hV, hnorm ▸ hle⟩

private lemma uhpDiagFailKernel_zero_zero :
    uhpDiagFailKernel (ofRealClosedUHP 0, ofRealClosedUHP 0) = 0 := by
  have hc : -(((ofRealClosedUHP 0 : ℂ) - I) / ((ofRealClosedUHP 0 : ℂ) + I)) = 1 := by
    simp only [coe_ofRealClosedUHP, Complex.ofReal_zero, zero_sub, zero_add]
    rw [neg_div, div_self Complex.I_ne_zero, neg_neg]
  have hpt (n : ℕ) : uhpDiagFailTerm n (ofRealClosedUHP 0) =
      bidiscDiagFailTerm n ⟨1, mem_closedBall_zero_iff.mpr (by norm_num)⟩ := by
    dsimp only [uhpDiagFailTerm]; congr 1; exact Subtype.ext hc
  have h0 (n : ℕ) : bidiscDiagFailTerm n ⟨1, mem_closedBall_zero_iff.mpr (by norm_num)⟩ = 0 := by
    simp [bidiscDiagFailTerm, bidiscBumpFun]
  simp [uhpDiagFailKernel, hpt, h0]

private lemma uhp_shift_cayley_eq (r : ℝ) (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    let t := (1 - r) / (1 + r)
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hr.2.le) (by linarith [hr.1])
    (-(((shiftClosedUHP (ofRealClosedUHP 0) ht).1 - I) /
        ((shiftClosedUHP (ofRealClosedUHP 0) ht).1 + I)) = (r : ℂ)) := by
  intro t ht
  simp only [coe_shiftClosedUHP, coe_ofRealClosedUHP, Complex.ofReal_zero, zero_add]
  have h1r : (1 : ℂ) + (r : ℂ) ≠ 0 := by exact_mod_cast (by linarith [hr.1] : (1 + r) ≠ 0)
  have h1t : (t : ℂ) + 1 ≠ 0 := by
    have ht1 : 0 < t + 1 := by linarith [ht]
    exact_mod_cast ht1.ne'
  have hti : (t : ℂ) * I + I ≠ 0 := by
    rw [show (t : ℂ) * I + I = ((t : ℂ) + 1) * I by ring]
    exact mul_ne_zero h1t Complex.I_ne_zero
  have ht_eq : (t : ℂ) = (1 - (r : ℂ)) / (1 + (r : ℂ)) := by push_cast [t]; rfl
  rw [ht_eq] at hti ⊢
  field_simp [h1r, hti]
  ring

/-- **Pointwise boundary shift failure on `\overline{\mathbb{C}_+}^2`**:
for `uhpDiagFailKernel ∈ \mathrm{C}_{\mathrm{A}}(\mathbb{C}_+) \otimes_{\mathrm{h}}
\mathrm{C}_{\mathrm{A}}(\mathbb{C}_+) \subseteq \mathfrak{M}_{\mathrm{A}}(\mathbb{C}_+^2)`,
the diagonal vertical shifts `\Phi_t(0, 0) = \Phi(it, it)` fail to converge to `\Phi(0, 0) = 0` as
`t \to 0^+`, illustrating why Lemma 1 passes to the open domain `\mathbb{C}_+^2`.
-/
theorem uhpDiagFailKernel_not_tendsto_boundary :
    ¬ Tendsto (fun t : ℝ ↦
        if ht : 0 ≤ t then
          uhpDiagFailKernel (shiftClosedUHP (ofRealClosedUHP 0) ht,
            shiftClosedUHP (ofRealClosedUHP 0) ht)
        else 0)
      (𝓝[>] (0 : ℝ))
      (𝓝 (uhpDiagFailKernel (ofRealClosedUHP 0, ofRealClosedUHP 0))) := by
  intro hlim
  rw [uhpDiagFailKernel_zero_zero] at hlim
  have hre : Tendsto (fun t : ℝ ↦
      (if ht : 0 ≤ t then
        uhpDiagFailKernel (shiftClosedUHP (ofRealClosedUHP 0) ht,
          shiftClosedUHP (ofRealClosedUHP 0) ht)
      else 0).re)
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa [Function.comp_def] using Complex.continuous_re.continuousAt.tendsto.comp hlim
  let tSeq : ℕ → ℝ := fun m ↦ (1 - dyadicShift m) / (1 + dyadicShift m)
  have htSeq_pos (m : ℕ) : 0 < tSeq m :=
    div_pos (sub_pos.mpr (dyadicShift_lt_one m)) (by linarith [dyadicShift_pos m])
  have htSeq_lim : Tendsto tSeq atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall htSeq_pos⟩
    have hdy : Tendsto dyadicShift atTop (𝓝 (1 : ℝ)) := by
      have hpow : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + 1)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
          (tendsto_add_atTop_nat 1)
      have hsub : Tendsto (fun m : ℕ ↦ (1 : ℝ) - (1 / 2 : ℝ) ^ (m + 1)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub hpow
      rw [sub_zero] at hsub
      exact hsub
    have hq : Tendsto tSeq atTop (𝓝 ((1 - 1) / (1 + 1))) :=
      (tendsto_const_nhds.sub hdy).div (tendsto_const_nhds.add hdy) (by norm_num)
    simpa using hq
  have hseq := hre.comp htSeq_lim
  have hge : ∀ᶠ m in atTop, (1 / 25600 : ℝ) ≤
      (if ht : 0 ≤ tSeq m then
        uhpDiagFailKernel (shiftClosedUHP (ofRealClosedUHP 0) ht,
          shiftClosedUHP (ofRealClosedUHP 0) ht)
      else 0).re := by
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have htn : 0 ≤ tSeq m := (htSeq_pos m).le
    rw [dite_eq_left htn]
    have hneg_eq := uhp_shift_cayley_eq (dyadicShift m)
      ⟨(dyadicShift_pos m).le, dyadicShift_lt_one m⟩
    have hpt (n : ℕ) :
        uhpDiagFailTerm n (shiftClosedUHP (ofRealClosedUHP 0) htn) =
          bidiscDiagFailTerm n ⟨(dyadicShift m : ℂ), by
            simpa [mem_closedBall_zero_iff, Complex.norm_real,
              Real.norm_of_nonneg (dyadicShift_pos m).le] using (dyadicShift_lt_one m).le⟩ := by
      dsimp only [uhpDiagFailTerm]; congr 1; ext; exact hneg_eq
    have hker : uhpDiagFailKernel (shiftClosedUHP (ofRealClosedUHP 0) htn,
        shiftClosedUHP (ofRealClosedUHP 0) htn) =
        bidiscDiagFailKernel (⟨(dyadicShift m : ℂ), by
            simpa [mem_closedBall_zero_iff, Complex.norm_real,
              Real.norm_of_nonneg (dyadicShift_pos m).le] using (dyadicShift_lt_one m).le⟩,
          ⟨(dyadicShift m : ℂ), by
            simpa [mem_closedBall_zero_iff, Complex.norm_real,
              Real.norm_of_nonneg (dyadicShift_pos m).le] using (dyadicShift_lt_one m).le⟩) := by
      simp [uhpDiagFailKernel, bidiscDiagFailKernel, hpt]
    rw [hker]
    exact bidiscDiagFailKernel_at_dyadicShift_re m hm
  have hlim_ge := ge_of_tendsto hseq hge
  norm_num at hlim_ge

/-- **Strong `\mathfrak{M}_{\mathrm{d}}`-norm failure on `\overline{\mathbb{C}_+}^2`**:
for `Φ = uhpDiagFailKernel`,
`\|\Phi - \Phi_t\|_{\mathfrak{M}_{\mathrm{d}}(\overline{\mathbb{C}_+}^2)}`
does **not** converge to `0` as `t \to 0^+`. -/
theorem uhpDiagFailKernel_not_tendsto_discreteSchurNorm_closed :
    ¬ Tendsto (fun t : ℝ ↦
        discreteSchurNorm (fun z w : closedUpperHalfPlane ↦
          uhpDiagFailKernel (z, w) -
            if ht : 0 ≤ t then
              uhpDiagFailKernel (shiftClosedUHP z ht, shiftClosedUHP w ht)
            else 0))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  intro hlim
  apply uhpDiagFailKernel_not_tendsto_boundary
  rw [uhpDiagFailKernel_zero_zero, tendsto_iff_norm_sub_tendsto_zero]
  have hle : ∀ t : ℝ,
      ‖(if ht : 0 ≤ t then
          uhpDiagFailKernel (shiftClosedUHP (ofRealClosedUHP 0) ht,
            shiftClosedUHP (ofRealClosedUHP 0) ht)
        else 0) - 0‖ ≤
        discreteSchurNorm (fun z w : closedUpperHalfPlane ↦
          uhpDiagFailKernel (z, w) -
            if ht : 0 ≤ t then
              uhpDiagFailKernel (shiftClosedUHP z ht, shiftClosedUHP w ht)
            else 0) := fun t ↦ by
    let M : closedUpperHalfPlane → closedUpperHalfPlane → ℂ := fun z w ↦
      uhpDiagFailKernel (z, w) -
        if ht : 0 ≤ t then
          uhpDiagFailKernel (shiftClosedUHP z ht, shiftClosedUHP w ht)
        else 0
    have hmem : MemHaagerupTensor uhpVanishingOneSet uhpVanishingOneSet
        (Function.curry uhpDiagFailKernel) := uhpDiagFailKernel_mem_haagerup_vanishing.1
    have hΦ : IsDiscreteSchurMultiplier (fun z w : closedUpperHalfPlane ↦
        uhpDiagFailKernel (z, w)) := isDiscreteSchurMultiplier_of_memHaagerupTensor hmem
    have hΦt : IsDiscreteSchurMultiplier (fun z w : closedUpperHalfPlane ↦
        if ht : 0 ≤ t then
          uhpDiagFailKernel (shiftClosedUHP z ht, shiftClosedUHP w ht)
        else 0) := by
      by_cases ht : 0 ≤ t
      · simpa only [dite_eq_left ht] using
          isDiscreteSchurMultiplier_comp hΦ (fun z ↦ shiftClosedUHP z ht)
            (fun w ↦ shiftClosedUHP w ht)
      · have h0 : (fun z w : closedUpperHalfPlane ↦
            if ht : 0 ≤ t then
              uhpDiagFailKernel (shiftClosedUHP z ht, shiftClosedUHP w ht)
            else 0) = (0 : closedUpperHalfPlane → closedUpperHalfPlane → ℂ) := by
          ext z w; exact dite_eq_right ht
        exact h0 ▸ isDiscreteSchurMultiplier_zero
    have hM : IsDiscreteSchurMultiplier M := isDiscreteSchurMultiplier_sub hΦ hΦt
    have hsub : ‖M (ofRealClosedUHP 0) (ofRealClosedUHP 0)‖ ≤ discreteSchurNorm M :=
      norm_entry_le_discreteSchurNorm hM (ofRealClosedUHP 0) (ofRealClosedUHP 0)
    change ‖uhpDiagFailKernel (ofRealClosedUHP 0, ofRealClosedUHP 0) -
        (if ht : 0 ≤ t then
          uhpDiagFailKernel (shiftClosedUHP (ofRealClosedUHP 0) ht,
            shiftClosedUHP (ofRealClosedUHP 0) ht)
        else 0)‖ ≤ discreteSchurNorm M at hsub
    rw [uhpDiagFailKernel_zero_zero] at hsub
    simpa [norm_neg] using hsub
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hle hlim

end DiagonalLimitErratum

end Papers.arxiv_2506_15173
