module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David P. Woodruff, Taisuke Yasuda, "John
   Ellipsoids via Lazy Updates", arXiv:2501.01801, https://arxiv.org/abs/2501.01801. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01801.ApproxQuadratic
public import Papers.arxiv_2501_01801.LazyJohnEllipsoidCore
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Main Theorem (`thm:john-ellipsoid-algorithm`) for Algorithm 3 (`alg:john-ellipsoid`)

This module proves **Theorem `thm:john-ellipsoid-algorithm` (`main.tex:362-369`)** of
Woodruff–Yasuda (`arXiv:2501.01801`) unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), building on the parameter schedule, probability spaces,
execution functions, and measurability theorems in `LazyJohnEllipsoidCore.lean`.

## Main results

- `john_ellipsoid_lazy_algorithm` (**Theorem `thm:john-ellipsoid-algorithm`**, `main.tex:362-369`):
  for every polynomial failure exponent `p ≥ 1`, Algorithm 3 (`lazyJohnOutput`) returns an
  `ε`-approximate John ellipsoid `Q` with probability at least `1 - n^(-p)` in
  `O(ε⁻¹ n d (log(n / d) + (log(ε⁻¹ log n + 2))^2 + 1) + n (ε⁻¹ (log n + 1))^50 +`
  `  n^(1/10) d^(ω + 1) ε^(-3) (log n)^2)` arithmetic operations.
-/

open scoped Matrix MatrixOrder
open MeasureTheory ProbabilityTheory TauCeti.Probability

namespace Papers.arxiv_2501_01801

attribute [local instance] coarseMeasurableSpace

public section

/-! ### Section 4: Per-block probability bound and deterministic correctness assembly -/

/-- Good event for a single block `b : Fin (lazyB p ε)`: assuming valid starting weights,
Algorithm 2 succeeds (`PosDef`, `IsApproxLoewner`, step ops) and all `T` reset JL matrices preserve
the `n` squared norms up to `1 ± ε / (80 * T)`. -/
private def lazyBlockGood {n d : ℕ} (p ε C_aq : ℝ) (A : Matrix (Fin n) (Fin d) ℝ)
    (alg : MatMulAlgorithm n d (lazyT p n d * lazyJLDim p ε n d))
    (b : Fin (lazyB p ε)) : Set (LazyJohnSpace p ε n d) :=
  {ω |
    let w_b := lazyStartWeight p ε A alg ω b.val (Nat.le_of_lt b.isLt)
    ((∀ i, 0 ≤ w_b i) ∧ (∀ i, A i ≠ 0 → 0 < w_b i)) →
      (let Q_b := approxQuadQ lazyθ lazyθ₀ lazyθ₁ (lazySubP p) (ε / 80) A w_b (ω b).1
       let V_b := approxQuadV lazyθ lazyθ₀ lazyθ₁ (lazySubP p) (ε / 80) A w_b (ω b).1
       let ops_b := approxQuadStepOps lazyθ lazyθ₀ lazyθ₁ (lazySubP p) (ε / 80) A w_b (ω b).1
       (∀ t : Fin (lazyT p n d + 1),
         (Q_b t).PosDef ∧
         IsApproxLoewner (ε / 80) (Q_b t) (weightedGram A (V_b t))) ∧
       (∀ t : Fin (lazyT p n d + 1),
         (ops_b t : ℝ) ≤ C_aq * ((n : ℝ) * (d : ℝ) +
           (n : ℝ) ^ (3 / 40 : ℝ) * (lazyT p n d : ℝ) * (ε / 80) ^ (-2 : ℤ) * (d : ℝ) ^ 3 *
             Real.log (n : ℝ))) ∧
       (∀ (t : Fin (lazyT p n d)) (i : Fin n),
         IsApproxScalar (ε / (80 * (lazyT p n d : ℝ)))
           ((((ω b).2 t *ᵥ (CFC.sqrt (Q_b t.castSucc).covariancePseudoInverse *ᵥ A i)) ⬝ᵥ
             ((ω b).2 t *ᵥ (CFC.sqrt (Q_b t.castSucc).covariancePseudoInverse *ᵥ A i))) /
               (lazyJLDim p ε n d : ℝ))
           ((CFC.sqrt (Q_b t.castSucc).covariancePseudoInverse *ᵥ A i) ⬝ᵥ
             (CFC.sqrt (Q_b t.castSucc).covariancePseudoInverse *ᵥ A i))))}

/-- Helper: per-block good event measurability and lower probability bound
`1 - 2 * n^(-(p + 3))`. -/
private theorem lazy_block_event_prob {p ε C_aq : ℝ} {n d : ℕ}
    (hn : 2 ≤ n) (hd : 1 ≤ d) (hdn : d ≤ n) (hn_ge : lazyThresh p ≤ n)
    (hp : 1 ≤ p) (hε0 : 0 < ε) (hε1 : ε < 1)
    {A : Matrix (Fin n) (Fin d) ℝ}
    (alg : MatMulAlgorithm n d (lazyT p n d * lazyJLDim p ε n d))
    (haq_guar : ∀ {w0 : Fin n → ℝ}, (∀ i, 0 ≤ w0 i) → (∀ i, A i ≠ 0 → 0 < w0 i) →
      1 - (n : ℝ) ^ (-(lazySubP p)) ≤
        (approxQuadMeasure n d (lazyT p n d) (blowUpDof lazyθ (lazySubP p + 4))
          (coarseBranch lazyθ₁ (lazySubP p + 4))
          (blowUpDof lazyθ₁ (lazySubP p + 4 + 4)) (coarseDepth lazyθ₀)).real
          {ω_aq |
            (∀ t : Fin (lazyT p n d + 1),
              (approxQuadQ lazyθ lazyθ₀ lazyθ₁ (lazySubP p) (ε / 80) A w0 ω_aq t).PosDef ∧
              IsApproxLoewner (ε / 80)
                (approxQuadQ lazyθ lazyθ₀ lazyθ₁ (lazySubP p) (ε / 80) A w0 ω_aq t)
                (weightedGram A
                  (approxQuadV lazyθ lazyθ₀ lazyθ₁ (lazySubP p) (ε / 80) A w0 ω_aq t))) ∧
            (∀ t : Fin (lazyT p n d + 1),
              (approxQuadStepOps lazyθ lazyθ₀ lazyθ₁ (lazySubP p) (ε / 80) A w0 ω_aq t : ℝ) ≤
                C_aq * ((n : ℝ) * (d : ℝ) +
                  (n : ℝ) ^ (3 / 40 : ℝ) * (lazyT p n d : ℝ) * (ε / 80) ^ (-2 : ℤ) *
                    (d : ℝ) ^ 3 * Real.log (n : ℝ)))})
    (b : Fin (lazyB p ε)) :
    MeasurableSet (lazyBlockGood p ε C_aq A alg b) ∧
    1 - 2 * (n : ℝ) ^ (-(p + 3)) ≤
      (lazyJohnMeasure p ε n d).real (lazyBlockGood p ε C_aq A alg b) := by
  classical
  let B := lazyB p ε
  let T := lazyT p n d
  let m := lazyJLDim p ε n d
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hT1 : 1 ≤ T := one_le_lazyT p n d
  have hm1 : 1 ≤ m := one_le_lazyJLDim p ε n d
  have hT_le_n : (T : ℝ) ≤ (n : ℝ) := by
    have h1 := (lazy_exp_bounds hn hd hdn hn_ge).2.2.1
    have hc1 := lazyBlowUpC_le_one p
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hlog_n : Real.log (n : ℝ) ≤ (n : ℝ) := by linarith [Real.log_le_sub_one_of_pos hn_pos]
    calc (T : ℝ) ≤ lazyBlowUpC p * Real.log (n : ℝ) := h1
      _ ≤ 1 * Real.log (n : ℝ) := mul_le_mul_of_nonneg_right hc1 hlog_nn
      _ ≤ (n : ℝ) := by linarith
  have hm_wb : Measurable (fun ω : LazyJohnSpace p ε n d ↦
      lazyStartWeight p ε A alg ω b.val (Nat.le_of_lt b.isLt)) :=
    measurable_lazyStartWeight p ε A alg b.val (Nat.le_of_lt b.isLt)
  have hm_aq : Measurable (fun ω : LazyJohnSpace p ε n d ↦
      (lazyStartWeight p ε A alg ω b.val (Nat.le_of_lt b.isLt), (ω b).1)) :=
    hm_wb.prodMk (measurable_fst.comp (measurable_pi_apply b))
  have hm_Q : ∀ t : Fin (T + 1), Measurable (fun ω : LazyJohnSpace p ε n d ↦
      approxQuadQ lazyθ lazyθ₀ lazyθ₁ (lazySubP p) (ε / 80) A
        (lazyStartWeight p ε A alg ω b.val (Nat.le_of_lt b.isLt)) (ω b).1 t) := fun t ↦
    (measurable_approxQuadQ lazyθ lazyθ₀ lazyθ₁ (lazySubP p) (ε / 80) A t).comp hm_aq
  have hm_V : ∀ t : Fin (T + 1), Measurable (fun ω : LazyJohnSpace p ε n d ↦
      approxQuadV lazyθ lazyθ₀ lazyθ₁ (lazySubP p) (ε / 80) A
        (lazyStartWeight p ε A alg ω b.val (Nat.le_of_lt b.isLt)) (ω b).1 t) := fun t ↦
    (measurable_approxQuadV lazyθ lazyθ₀ lazyθ₁ (lazySubP p) (ε / 80) A t).comp hm_aq
  have hm_ops : ∀ t : Fin (T + 1), Measurable (fun ω : LazyJohnSpace p ε n d ↦
      (approxQuadStepOps lazyθ lazyθ₀ lazyθ₁ (lazySubP p) (ε / 80) A
        (lazyStartWeight p ε A alg ω b.val (Nat.le_of_lt b.isLt)) (ω b).1 t : ℝ)) := fun t ↦
    measurable_from_top.comp
      ((measurable_approxQuadStepOps lazyθ lazyθ₀ lazyθ₁ (lazySubP p) (ε / 80) A t).comp hm_aq)
  have hmeas_pre : MeasurableSet {ω : LazyJohnSpace p ε n d |
      (∀ i, 0 ≤ lazyStartWeight p ε A alg ω b.val (Nat.le_of_lt b.isLt) i) ∧
      (∀ i, A i ≠ 0 → 0 < lazyStartWeight p ε A alg ω b.val (Nat.le_of_lt b.isLt) i)} := by
    have h1 : {ω : LazyJohnSpace p ε n d |
        (∀ i, 0 ≤ lazyStartWeight p ε A alg ω b.val (Nat.le_of_lt b.isLt) i) ∧
        (∀ i, A i ≠ 0 → 0 < lazyStartWeight p ε A alg ω b.val (Nat.le_of_lt b.isLt) i)} =
        (⋂ i : Fin n, {ω | 0 ≤ lazyStartWeight p ε A alg ω b.val (Nat.le_of_lt b.isLt) i}) ∩
        (⋂ i : Fin n,
          {ω | A i = 0} ∪ {ω | 0 < lazyStartWeight p ε A alg ω b.val (Nat.le_of_lt b.isLt) i}) := by
      ext ω; simp [imp_iff_not_or]
    rw [h1]
    refine (MeasurableSet.iInter fun i ↦
      measurableSet_le measurable_const ((measurable_pi_apply i).comp hm_wb)).inter
      (MeasurableSet.iInter fun i ↦ ?_)
    by_cases hAi : A i = 0
    · simp [hAi]
    · simp only [hAi, Set.ofPred_false, Set.empty_union]
      exact measurableSet_lt measurable_const ((measurable_pi_apply i).comp hm_wb)
  have hBG_meas : MeasurableSet (lazyBlockGood p ε C_aq A alg b) := by
    let S1 : Set (LazyJohnSpace p ε n d) := ⋂ t : Fin (T + 1),
      ((fun ω ↦ approxQuadQ lazyθ lazyθ₀ lazyθ₁ (lazySubP p) (ε / 80) A
          (lazyStartWeight p ε A alg ω b.val (Nat.le_of_lt b.isLt)) (ω b).1 t) ⁻¹'
        {Q : Matrix (Fin d) (Fin d) ℝ | Q.PosDef}) ∩
      ((fun ω ↦ (approxQuadQ lazyθ lazyθ₀ lazyθ₁ (lazySubP p) (ε / 80) A
            (lazyStartWeight p ε A alg ω b.val (Nat.le_of_lt b.isLt)) (ω b).1 t,
          weightedGram A (approxQuadV lazyθ lazyθ₀ lazyθ₁ (lazySubP p) (ε / 80) A
            (lazyStartWeight p ε A alg ω b.val (Nat.le_of_lt b.isLt)) (ω b).1 t))) ⁻¹'
        {pair | IsApproxLoewner (ε / 80) pair.1 pair.2})
    let S2 : Set (LazyJohnSpace p ε n d) := ⋂ t : Fin (T + 1),
      {ω | (approxQuadStepOps lazyθ lazyθ₀ lazyθ₁ (lazySubP p) (ε / 80) A
        (lazyStartWeight p ε A alg ω b.val (Nat.le_of_lt b.isLt)) (ω b).1 t : ℝ) ≤
        C_aq * ((n : ℝ) * (d : ℝ) +
          (n : ℝ) ^ (3 / 40 : ℝ) * (T : ℝ) * (ε / 80) ^ (-2 : ℤ) * (d : ℝ) ^ 3 *
            Real.log (n : ℝ))}
    let S3 : Set (LazyJohnSpace p ε n d) := ⋂ (t : Fin T) (i : Fin n),
      let z := fun ω : LazyJohnSpace p ε n d ↦
        CFC.sqrt (approxQuadQ lazyθ lazyθ₀ lazyθ₁ (lazySubP p) (ε / 80) A
          (lazyStartWeight p ε A alg ω b.val (Nat.le_of_lt b.isLt)) (ω b).1
            t.castSucc).covariancePseudoInverse *ᵥ A i
      {ω | (1 - ε / (80 * (T : ℝ))) * (z ω ⬝ᵥ z ω) ≤
          (((ω b).2 t *ᵥ z ω) ⬝ᵥ ((ω b).2 t *ᵥ z ω)) / (m : ℝ)} ∩
      {ω | (((ω b).2 t *ᵥ z ω) ⬝ᵥ ((ω b).2 t *ᵥ z ω)) / (m : ℝ) ≤
          (1 + ε / (80 * (T : ℝ))) * (z ω ⬝ᵥ z ω)}
    have heq : lazyBlockGood p ε C_aq A alg b =
        {ω | (∀ i, 0 ≤ lazyStartWeight p ε A alg ω b.val (Nat.le_of_lt b.isLt) i) ∧
          (∀ i, A i ≠ 0 → 0 < lazyStartWeight p ε A alg ω b.val (Nat.le_of_lt b.isLt) i)}ᶜ ∪
        (S1 ∩ (S2 ∩ S3)) := by
      ext ω; simp [lazyBlockGood, S1, S2, S3, isApproxScalar_iff, imp_iff_not_or, T, m]
    rw [heq]
    have hS1 : MeasurableSet S1 := MeasurableSet.iInter fun t ↦
      ((measurableSet_posDef d).preimage (hm_Q t)).inter
        ((measurableSet_isApproxLoewner_joint (d := d) (by positivity : 0 < ε / 80)).preimage
          ((hm_Q t).prodMk ((measurable_weightedGram A).comp (hm_V t))))
    have hS2 : MeasurableSet S2 := MeasurableSet.iInter fun t ↦
      measurableSet_le (hm_ops t) measurable_const
    have hS3 : MeasurableSet S3 := MeasurableSet.iInter fun t ↦ MeasurableSet.iInter fun i ↦ by
      have hm_sqrt := (measurable_sqrt_covariancePseudoInverse d).comp (hm_Q t.castSucc)
      have hm_G : Measurable (fun ω : LazyJohnSpace p ε n d ↦ (ω b).2 t) :=
        (measurable_pi_apply t).comp (measurable_snd.comp (measurable_pi_apply b))
      have hm_zc : ∀ k : Fin d, Measurable (fun ω : LazyJohnSpace p ε n d ↦
          (CFC.sqrt (approxQuadQ lazyθ lazyθ₀ lazyθ₁ (lazySubP p) (ε / 80) A
            (lazyStartWeight p ε A alg ω b.val (Nat.le_of_lt b.isLt)) (ω b).1
              t.castSucc).covariancePseudoInverse *ᵥ A i) k) := fun k ↦ by
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.measurable_sum _ fun c _ ↦
          ((measurable_matrix_entry k c).comp hm_sqrt).mul measurable_const
      have hm_znorm : Measurable (fun ω : LazyJohnSpace p ε n d ↦
          (CFC.sqrt (approxQuadQ lazyθ lazyθ₀ lazyθ₁ (lazySubP p) (ε / 80) A
            (lazyStartWeight p ε A alg ω b.val (Nat.le_of_lt b.isLt)) (ω b).1
              t.castSucc).covariancePseudoInverse *ᵥ A i) ⬝ᵥ
          (CFC.sqrt (approxQuadQ lazyθ lazyθ₀ lazyθ₁ (lazySubP p) (ε / 80) A
            (lazyStartWeight p ε A alg ω b.val (Nat.le_of_lt b.isLt)) (ω b).1
              t.castSucc).covariancePseudoInverse *ᵥ A i)) :=
        Finset.measurable_sum _ fun k _ ↦ (hm_zc k).mul (hm_zc k)
      have hm_Gzc : ∀ r : Fin m, Measurable (fun ω : LazyJohnSpace p ε n d ↦
          ((ω b).2 t *ᵥ (CFC.sqrt (approxQuadQ lazyθ lazyθ₀ lazyθ₁ (lazySubP p) (ε / 80) A
            (lazyStartWeight p ε A alg ω b.val (Nat.le_of_lt b.isLt)) (ω b).1
              t.castSucc).covariancePseudoInverse *ᵥ A i)) r) := fun r ↦ by
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.measurable_sum _ fun k _ ↦
          ((measurable_matrix_entry r k).comp hm_G).mul (hm_zc k)
      have hm_Gnorm : Measurable (fun ω : LazyJohnSpace p ε n d ↦
          (((ω b).2 t *ᵥ (CFC.sqrt (approxQuadQ lazyθ lazyθ₀ lazyθ₁ (lazySubP p) (ε / 80) A
            (lazyStartWeight p ε A alg ω b.val (Nat.le_of_lt b.isLt)) (ω b).1
              t.castSucc).covariancePseudoInverse *ᵥ A i)) ⬝ᵥ
          ((ω b).2 t *ᵥ (CFC.sqrt (approxQuadQ lazyθ lazyθ₀ lazyθ₁ (lazySubP p) (ε / 80) A
            (lazyStartWeight p ε A alg ω b.val (Nat.le_of_lt b.isLt)) (ω b).1
              t.castSucc).covariancePseudoInverse *ᵥ A i))) / (m : ℝ)) :=
        (Finset.measurable_sum _ fun r _ ↦ (hm_Gzc r).mul (hm_Gzc r)).div_const (m : ℝ)
      exact (measurableSet_le (measurable_const.mul hm_znorm) hm_Gnorm).inter
        (measurableSet_le hm_Gnorm (measurable_const.mul hm_znorm))
    exact hmeas_pre.compl.union (hS1.inter (hS2.inter hS3))
  refine ⟨hBG_meas, ?_⟩
  rw [lazyJohnMeasure_eq]
  have : IsProbabilityMeasure (lazyBlockMeasure n d T m (blowUpDof lazyθ (lazySubP p + 4))
      (coarseBranch lazyθ₁ (lazySubP p + 4)) (blowUpDof lazyθ₁ (lazySubP p + 4 + 4))
      (coarseDepth lazyθ₀)) :=
    isProbabilityMeasure_lazyBlockMeasure _ _ _ _ _ _ _ _
  refine prob_pi_coord_ge b hBG_meas (by positivity) fun ω ↦ ?_
  let w_fix : Fin n → ℝ := lazyStartWeight p ε A alg ω b.val (Nat.le_of_lt b.isLt)
  have hw_upd : ∀ blk, lazyStartWeight p ε A alg (Function.update ω b blk) b.val
      (Nat.le_of_lt b.isLt) = w_fix := fun blk ↦
    lazyStartWeight_congr p ε A alg b.val (Nat.le_of_lt b.isLt) fun r hr ↦ by
      have hne : (⟨r, by omega⟩ : Fin B) ≠ b := fun h ↦
        Nat.ne_of_lt hr (congrArg Fin.val h)
      simp [Function.update, hne]
  by_cases hw_ok : (∀ i, 0 ≤ w_fix i) ∧ (∀ i, A i ≠ 0 → 0 < w_fix i)
  · rw [lazyBlockMeasure_eq]
    have := isProbabilityMeasure_approxQuadMeasure n d T (blowUpDof lazyθ (lazySubP p + 4))
      (coarseBranch lazyθ₁ (lazySubP p + 4)) (blowUpDof lazyθ₁ (lazySubP p + 4 + 4))
      (coarseDepth lazyθ₀)
    have : IsProbabilityMeasure (Measure.pi fun _ : Fin T ↦ gaussianMatMeasure m d) :=
      Measure.pi.instIsProbabilityMeasure _
    let E_aq : Set (ApproxQuadSpace n d T (blowUpDof lazyθ (lazySubP p + 4))
        (coarseBranch lazyθ₁ (lazySubP p + 4)) (blowUpDof lazyθ₁ (lazySubP p + 4 + 4))
        (coarseDepth lazyθ₀)) :=
      {ω_aq |
        (∀ t : Fin (T + 1),
          (approxQuadQ lazyθ lazyθ₀ lazyθ₁ (lazySubP p) (ε / 80) A w_fix ω_aq t).PosDef ∧
          IsApproxLoewner (ε / 80)
            (approxQuadQ lazyθ lazyθ₀ lazyθ₁ (lazySubP p) (ε / 80) A w_fix ω_aq t)
            (weightedGram A
              (approxQuadV lazyθ lazyθ₀ lazyθ₁ (lazySubP p) (ε / 80) A w_fix ω_aq t))) ∧
        (∀ t : Fin (T + 1),
          (approxQuadStepOps lazyθ lazyθ₀ lazyθ₁ (lazySubP p) (ε / 80) A w_fix ω_aq t : ℝ) ≤
            C_aq * ((n : ℝ) * (d : ℝ) +
              (n : ℝ) ^ (3 / 40 : ℝ) * (T : ℝ) * (ε / 80) ^ (-2 : ℤ) * (d : ℝ) ^ 3 *
                Real.log (n : ℝ)))}
    have hE_aq_m : MeasurableSet E_aq := by
      have hm_Q1 : ∀ t : Fin (T + 1), Measurable (fun ω_aq ↦
          approxQuadQ lazyθ lazyθ₀ lazyθ₁ (lazySubP p) (ε / 80) A w_fix ω_aq t) := fun t ↦
        (measurable_approxQuadQ lazyθ lazyθ₀ lazyθ₁ (lazySubP p) (ε / 80) A t).comp
          (measurable_const.prodMk measurable_id)
      have hm_V1 : ∀ t : Fin (T + 1), Measurable (fun ω_aq ↦
          approxQuadV lazyθ lazyθ₀ lazyθ₁ (lazySubP p) (ε / 80) A w_fix ω_aq t) := fun t ↦
        (measurable_approxQuadV lazyθ lazyθ₀ lazyθ₁ (lazySubP p) (ε / 80) A t).comp
          (measurable_const.prodMk measurable_id)
      have hm_o1 : ∀ t : Fin (T + 1), Measurable (fun ω_aq ↦
          (approxQuadStepOps lazyθ lazyθ₀ lazyθ₁ (lazySubP p) (ε / 80) A w_fix ω_aq t : ℝ)) :=
        fun t ↦ measurable_from_top.comp
          ((measurable_approxQuadStepOps lazyθ lazyθ₀ lazyθ₁ (lazySubP p) (ε / 80) A t).comp
            (measurable_const.prodMk measurable_id))
      have heq : E_aq = (⋂ t : Fin (T + 1),
          ((fun ω_aq ↦ approxQuadQ lazyθ lazyθ₀ lazyθ₁ (lazySubP p) (ε / 80) A w_fix ω_aq t) ⁻¹'
            {Q : Matrix (Fin d) (Fin d) ℝ | Q.PosDef}) ∩
          ((fun ω_aq ↦ (approxQuadQ lazyθ lazyθ₀ lazyθ₁ (lazySubP p) (ε / 80) A w_fix ω_aq t,
              weightedGram A
                (approxQuadV lazyθ lazyθ₀ lazyθ₁ (lazySubP p) (ε / 80) A w_fix ω_aq t))) ⁻¹'
            {pair | IsApproxLoewner (ε / 80) pair.1 pair.2})) ∩
          (⋂ t : Fin (T + 1),
            {ω_aq | (approxQuadStepOps lazyθ lazyθ₀ lazyθ₁ (lazySubP p) (ε / 80) A w_fix ω_aq t : ℝ)
              ≤ C_aq * ((n : ℝ) * (d : ℝ) +
                (n : ℝ) ^ (3 / 40 : ℝ) * (T : ℝ) * (ε / 80) ^ (-2 : ℤ) * (d : ℝ) ^ 3 *
                  Real.log (n : ℝ))}) := by
        ext ω_aq; simp [E_aq]
      rw [heq]
      exact (MeasurableSet.iInter fun t ↦
        ((measurableSet_posDef d).preimage (hm_Q1 t)).inter
          ((measurableSet_isApproxLoewner_joint (d := d) (by positivity : 0 < ε / 80)).preimage
            ((hm_Q1 t).prodMk ((measurable_weightedGram A).comp (hm_V1 t))))).inter
        (MeasurableSet.iInter fun t ↦ measurableSet_le (hm_o1 t) measurable_const)
    have hslice_m : MeasurableSet
        {blk | Function.update ω b blk ∈ lazyBlockGood p ε C_aq A alg b} := by
      have hm_upd : Measurable (Function.update ω b) :=
        Measurable.of_eval fun j ↦ by
          by_cases hj : j = b
          · subst hj; simp only [Function.update_self]; exact measurable_id
          · simp [Function.update, hj]
      exact hBG_meas.preimage hm_upd
    have h2eq : 2 * (n : ℝ) ^ (-(p + 3)) = (n : ℝ) ^ (-(p + 3)) + (n : ℝ) ^ (-(p + 3)) := by ring
    rw [h2eq]
    have haq_hw : 1 - (n : ℝ) ^ (-(p + 3)) ≤
        (approxQuadMeasure n d T (blowUpDof lazyθ (lazySubP p + 4))
          (coarseBranch lazyθ₁ (lazySubP p + 4))
          (blowUpDof lazyθ₁ (lazySubP p + 4 + 4)) (coarseDepth lazyθ₀)).real E_aq := by
      have h1 : (n : ℝ) ^ (-(p + 3)) = (n : ℝ) ^ (-(lazySubP p)) := by rw [lazySubP_eq]
      rw [h1]
      exact haq_guar hw_ok.1 hw_ok.2
    refine prod_event_measure_sub_ge hE_aq_m hslice_m (by positivity) (by positivity) haq_hw ?_
    intro ω_aq hω_aq
    let JL_t : Fin T → Set (Fin T → Matrix (Fin m) (Fin d) ℝ) := fun t ↦
      {Gs | ∀ i : Fin n,
        let z := CFC.sqrt (approxQuadQ lazyθ lazyθ₀ lazyθ₁ (lazySubP p) (ε / 80) A w_fix ω_aq
          t.castSucc).covariancePseudoInverse *ᵥ A i
        IsApproxScalar (ε / (80 * (T : ℝ))) (((Gs t *ᵥ z) ⬝ᵥ (Gs t *ᵥ z)) / (m : ℝ)) (z ⬝ᵥ z)}
    have hJL_sub : (⋂ t : Fin T, JL_t t) ⊆
        {Gs | Function.update ω b (ω_aq, Gs) ∈ lazyBlockGood p ε C_aq A alg b} := by
      intro Gs hGs
      simp only [lazyBlockGood, Set.mem_ofPred_eq, hw_upd, Function.update_self]
      intro _
      refine ⟨hω_aq.1, hω_aq.2, fun t i ↦ Set.mem_iInter.mp hGs t i⟩
    have hJL_m : ∀ t : Fin T, MeasurableSet (JL_t t) := fun t ↦ by
      have heq : JL_t t = ⋂ i : Fin n,
          let z := CFC.sqrt (approxQuadQ lazyθ lazyθ₀ lazyθ₁ (lazySubP p) (ε / 80) A w_fix ω_aq
            t.castSucc).covariancePseudoInverse *ᵥ A i
          ({Gs : Fin T → Matrix (Fin m) (Fin d) ℝ |
              (1 - ε / (80 * (T : ℝ))) * (z ⬝ᵥ z) ≤ (((Gs t *ᵥ z) ⬝ᵥ (Gs t *ᵥ z)) / (m : ℝ))} ∩
            {Gs | (((Gs t *ᵥ z) ⬝ᵥ (Gs t *ᵥ z)) / (m : ℝ)) ≤
              (1 + ε / (80 * (T : ℝ))) * (z ⬝ᵥ z)}) := by
        ext Gs; simp [JL_t, isApproxScalar_iff]
      rw [heq]
      refine MeasurableSet.iInter fun i ↦ ?_
      let z := CFC.sqrt (approxQuadQ lazyθ lazyθ₀ lazyθ₁ (lazySubP p) (ε / 80) A w_fix ω_aq
        t.castSucc).covariancePseudoInverse *ᵥ A i
      have hm_n : Measurable (fun Gs : Fin T → Matrix (Fin m) (Fin d) ℝ ↦
          ((Gs t *ᵥ z) ⬝ᵥ (Gs t *ᵥ z)) / (m : ℝ)) :=
        ((measurable_sq_norm_mat_mulVec z).comp (measurable_pi_apply t)).div_const (m : ℝ)
      exact (measurableSet_le measurable_const hm_n).inter
        (measurableSet_le hm_n measurable_const)
    have hJL_each : ∀ t : Fin T,
        1 - (n : ℝ) ^ (-(p + 4)) ≤
          (Measure.pi fun _ : Fin T ↦ gaussianMatMeasure m d).real (JL_t t) := fun t ↦ by
      refine prob_pi_coord_ge t (hJL_m t) (by positivity) fun Gs ↦ ?_
      have hfib : {G : Matrix (Fin m) (Fin d) ℝ | Function.update Gs t G ∈ JL_t t} =
          {G | ∀ i : Fin n,
            let z := CFC.sqrt (approxQuadQ lazyθ lazyθ₀ lazyθ₁ (lazySubP p) (ε / 80) A w_fix ω_aq
              t.castSucc).covariancePseudoInverse *ᵥ A i
            IsApproxScalar (ε / (80 * (T : ℝ))) (((G *ᵥ z) ⬝ᵥ (G *ᵥ z)) / (m : ℝ)) (z ⬝ᵥ z)} := by
        ext G; simp [JL_t]
      rw [hfib]
      have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
      have hεT_pos : 0 < ε / (80 * (T : ℝ)) := by positivity
      have hεT_lt1 : ε / (80 * (T : ℝ)) < 1 := by
        rw [div_lt_one (by positivity)]
        have hT1r : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT1
        linarith
      exact gaussian_johnson_lindenstrauss hm1 hεT_pos hεT_lt1 (by positivity)
        (lazyJLDim_bounds hn hp hε0).1
        (fun i ↦ CFC.sqrt (approxQuadQ lazyθ lazyθ₀ lazyθ₁ (lazySubP p) (ε / 80) A w_fix ω_aq
          t.castSucc).covariancePseudoInverse *ᵥ A i)
    have hinter := prob_iInter_fin_ge JL_t hJL_m hJL_each
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hinter
    have hTfail : (T : ℝ) * (n : ℝ) ^ (-(p + 4)) ≤ (n : ℝ) ^ (-(p + 3)) := by
      have hmul := mul_le_mul_of_nonneg_right hT_le_n (Real.rpow_nonneg hn_pos.le (-(p + 4)))
      have hcomb : (n : ℝ) * (n : ℝ) ^ (-(p + 4)) = (n : ℝ) ^ (-(p + 3)) := by
        calc (n : ℝ) * (n : ℝ) ^ (-(p + 4))
            = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(p + 4)) := by rw [Real.rpow_one]
          _ = (n : ℝ) ^ (1 + -(p + 4)) := (Real.rpow_add hn_pos _ _).symm
          _ = (n : ℝ) ^ (-(p + 3)) := by congr 1; ring
      linarith
    exact le_trans (by linarith) (le_trans hinter (measureReal_mono hJL_sub))
  · have huniv : {blk | Function.update ω b blk ∈ lazyBlockGood p ε C_aq A alg b} = Set.univ := by
      ext blk
      simp only [lazyBlockGood, Set.mem_ofPred_eq, Set.mem_univ, iff_true, hw_upd]
      intro hok
      exact absurd hok hw_ok
    rw [huniv, probReal_univ]
    have hnn : 0 ≤ 2 * (n : ℝ) ^ (-(p + 3)) := by positivity
    linarith

/-- Helper: deterministic correctness and runtime on the intersection of all `B` block events. -/
private theorem lazy_deterministic_correct {p ε C_aq C_mm : ℝ} {n d : ℕ}
    (hn : 2 ≤ n) (hd : 1 ≤ d) (hdn : d ≤ n) (hn_ge : lazyThresh p ≤ n)
    (hp : 1 ≤ p) (hCaq : 0 < C_aq) (hCmm : 0 < C_mm) (hε0 : 0 < ε) (hε1 : ε < 1)
    {A : Matrix (Fin n) (Fin d) ℝ} (hA : (Aᵀ * A).PosDef)
    (alg : MatMulAlgorithm n d (lazyT p n d * lazyJLDim p ε n d))
    (halg_ops : (alg.prog.numOps : ℝ) ≤
      C_mm * ((n : ℝ) * (d : ℝ) + (n : ℝ) * ((lazyT p n d * lazyJLDim p ε n d : ℕ) : ℝ) ^ 11) *
        (Real.log (((lazyT p n d * lazyJLDim p ε n d : ℕ) : ℝ) + 2)) ^ 2)
    (ω : LazyJohnSpace p ε n d)
    (hAll : ∀ b : Fin (lazyB p ε), ω ∈ lazyBlockGood p ε C_aq A alg b) :
    let c := lazyBlowUpC p
    let K_m : ℝ := 51202 * (p + 6)
    let K_log : ℝ := 2 * Real.log (81 * (K_m + 2)) + 4
    let C_main : ℝ :=
      (246 * C_aq / c) + (82 / c) * C_mm * K_log ^ 2 +
      (738 / c) * C_mm * K_m ^ 11 * K_log ^ 2 + (82 / c) * (2 * K_m + 1) +
      (42000000 * C_aq / c) + (66000 * K_m / c) + (400 / c)
    (lazyMainOutput p ε A alg ω).PosDef ∧
    IsApproxJohnEllipsoid A ε (lazyMainOutput p ε A alg ω) ∧
    (lazyMainOps p ε A alg ω : ℝ) ≤ C_main * (
      ε⁻¹ * (n : ℝ) * (d : ℝ) *
        (Real.log ((n : ℝ) / (d : ℝ)) +
          (Real.log (ε⁻¹ * Real.log (n : ℝ) + 2)) ^ 2 + 1) +
      (n : ℝ) * (ε⁻¹ * (Real.log (n : ℝ) + 1)) ^ 50 +
      (n : ℝ) ^ (1 / 10 : ℝ) * (d : ℝ) ^ (matMulExponent + 1) *
        ε ^ (-3 : ℤ) * (Real.log (n : ℝ)) ^ 2) := by
  intro c K_m K_log C_main
  let B := lazyB p ε
  let T := lazyT p n d
  let m := lazyJLDim p ε n d
  have hB1 : 1 ≤ B := one_le_lazyB p ε
  have hT1 : 1 ≤ T := one_le_lazyT p n d
  have hm1 : 1 ≤ m := one_le_lazyJLDim p ε n d
  have hT1r : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hε_step_le : ε / (80 * (T : ℝ)) ≤ ε / 80 :=
    div_le_div_of_nonneg_left hε0.le (by positivity) (by linarith)
  let w_blk : Fin B → Fin (T + 1) → Fin n → ℝ := fun b ↦
    lazyBlockWeights p ε A alg (lazyStartWeight p ε A alg ω b.val (Nat.le_of_lt b.isLt)) (ω b)
  let Q_blk : Fin B → Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ := fun b ↦
    approxQuadQ lazyθ lazyθ₀ lazyθ₁ (lazySubP p) (ε / 80) A
      (lazyStartWeight p ε A alg ω b.val (Nat.le_of_lt b.isLt)) (ω b).1
  let V_blk : Fin B → Fin (T + 1) → Fin n → ℝ := fun b ↦
    approxQuadV lazyθ lazyθ₀ lazyθ₁ (lazySubP p) (ε / 80) A
      (lazyStartWeight p ε A alg ω b.val (Nat.le_of_lt b.isLt)) (ω b).1
  -- Blockwise induction: starting weights stay positive on nonzero rows and every block succeeds.
  have hstart_ok : ∀ (b : ℕ) (hb : b ≤ B),
      (∀ i, 0 ≤ lazyStartWeight p ε A alg ω b hb i) ∧
      (∀ i, A i ≠ 0 → 0 < lazyStartWeight p ε A alg ω b hb i) := by
    intro b
    induction b with
    | zero =>
      intro _
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      exact ⟨fun _ ↦ by rw [lazyStartWeight_zero]; positivity,
        fun _ _ ↦ by rw [lazyStartWeight_zero]; positivity⟩
    | succ b ih =>
      intro hb
      have hprev := ih (Nat.le_of_succ_le hb)
      let bf : Fin B := ⟨b, hb⟩
      have hgb := hAll bf hprev
      have hr_nn : ∀ (j : Fin T) (i : Fin n),
          0 ≤ (((ω bf).2 j *ᵥ (CFC.sqrt (Q_blk bf j.castSucc).covariancePseudoInverse *ᵥ A i)) ⬝ᵥ
            ((ω bf).2 j *ᵥ (CFC.sqrt (Q_blk bf j.castSucc).covariancePseudoInverse *ᵥ A i))) /
              (m : ℝ) := fun j i ↦
        div_nonneg (Finset.sum_nonneg fun r _ ↦ mul_self_nonneg _) hm_pos.le
      have hr_pos : ∀ (j : Fin T) (i : Fin n), A i ≠ 0 →
          0 < (((ω bf).2 j *ᵥ (CFC.sqrt (Q_blk bf j.castSucc).covariancePseudoInverse *ᵥ A i)) ⬝ᵥ
            ((ω bf).2 j *ᵥ (CFC.sqrt (Q_blk bf j.castSucc).covariancePseudoInverse *ᵥ A i))) /
              (m : ℝ) := fun j i hAi ↦ by
        have hjl := (isApproxScalar_iff.mp (hgb.2.2 j i)).1
        have hQ_pd : (Q_blk bf j.castSucc).PosDef := (hgb.1 j.castSucc).1
        have hznorm :
            (CFC.sqrt (Q_blk bf j.castSucc).covariancePseudoInverse *ᵥ A i) ⬝ᵥ
              (CFC.sqrt (Q_blk bf j.castSucc).covariancePseudoInverse *ᵥ A i) =
            A i ⬝ᵥ ((Q_blk bf j.castSucc)⁻¹ *ᵥ A i) := by
          rw [norm_sq_sqrt_pinv_mulVec, Matrix.covariancePseudoInverse_of_posDef hQ_pd]
        have hq_pos : 0 < A i ⬝ᵥ ((Q_blk bf j.castSucc)⁻¹ *ᵥ A i) := by
          simpa using (Matrix.posDef_iff_dotProduct_mulVec.mp hQ_pd.inv).2 hAi
        rw [hznorm] at hjl
        exact lt_of_lt_of_le (mul_pos (by linarith) hq_pos) hjl
      constructor
      · intro i
        rw [lazyStartWeight_succ, lazyBlockWeights_eq_jl_prod]
        exact mul_nonneg (hprev.1 i) (Finset.prod_nonneg fun j _ ↦ hr_nn ⟨j.val, by omega⟩ i)
      · intro i hAi
        rw [lazyStartWeight_succ, lazyBlockWeights_eq_jl_prod]
        exact mul_pos (hprev.2 i hAi)
          (Finset.prod_pos fun j _ ↦ hr_pos ⟨j.val, by omega⟩ i hAi)
  -- Per-block spectral & approximate leverage-score guarantees.
  have hblk_props : ∀ b : Fin B,
      (∀ t : Fin T,
        IsApproxLoewner (ε / 30) (Q_blk b t.castSucc) (weightedGram A (w_blk b t.castSucc)) ∧
        ∀ i : Fin n, IsApproxScalar (ε / 20) (w_blk b t.succ i)
          (leverageScore (Matrix.diagonal (fun j ↦ Real.sqrt (w_blk b t.castSucc j)) * A) i)) ∧
      (∀ t : Fin (T + 1),
        (approxQuadStepOps lazyθ lazyθ₀ lazyθ₁ (lazySubP p) (ε / 80) A
          (lazyStartWeight p ε A alg ω b.val (Nat.le_of_lt b.isLt)) (ω b).1 t : ℝ) ≤
          C_aq * ((n : ℝ) * (d : ℝ) +
            (n : ℝ) ^ (3 / 40 : ℝ) * (T : ℝ) * (ε / 80) ^ (-2 : ℤ) * (d : ℝ) ^ 3 *
              Real.log (n : ℝ))) := by
    intro b
    have hwb_ok := hstart_ok b.val (Nat.le_of_lt b.isLt)
    have hgb := hAll b hwb_ok
    refine ⟨fun t ↦ ?_, hgb.2.1⟩
    let w0 := lazyStartWeight p ε A alg ω b.val (Nat.le_of_lt b.isLt)
    have hV_eq : ∀ i : Fin n, V_blk b t.castSucc i = w0 i * ∏ j : Fin t.val,
        A i ⬝ᵥ ((Q_blk b ⟨j.val, by omega⟩)⁻¹ *ᵥ A i) := fun i ↦ by
      dsimp only [V_blk]
      rw [approxQuadV_eq_state, approxQuadV_eq_prod]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Matrix.covariancePseudoInverse_of_posDef (hgb.1 ⟨j.val, by omega⟩).1]
    have hV_nn : ∀ i : Fin n, 0 ≤ V_blk b t.castSucc i := fun i ↦ by
      rw [hV_eq i]
      exact mul_nonneg (hwb_ok.1 i) (Finset.prod_nonneg fun j _ ↦ by
        simpa using (hgb.1 ⟨j.val, by omega⟩).1.inv.posSemidef.dotProduct_mulVec_nonneg (A i))
    have hV_pos : ∀ i : Fin n, A i ≠ 0 → 0 < V_blk b t.castSucc i := fun i hAi ↦ by
      rw [hV_eq i]
      exact mul_pos (hwb_ok.2 i hAi) (Finset.prod_pos fun j _ ↦ by
        simpa using (Matrix.posDef_iff_dotProduct_mulVec.mp (hgb.1 ⟨j.val, by omega⟩).1.inv).2 hAi)
    have hpow := pow_one_add_div_le hT1 (Nat.le_of_lt t.isLt) hε0 hε1
    have h1m_nn : 0 ≤ 1 - ε / (80 * (T : ℝ)) := by linarith
    have hdrift : ∀ i : Fin n,
        (1 - ε / 80) * V_blk b t.castSucc i ≤ w_blk b t.castSucc i ∧
        w_blk b t.castSucc i ≤ (1 + ε / 60) * V_blk b t.castSucc i := fun i ↦ by
      have hwb_eq : w_blk b t.castSucc i = w0 i * ∏ j : Fin t.val,
          (((ω b).2 ⟨j.val, by omega⟩ *ᵥ
              (CFC.sqrt (Q_blk b ⟨j.val, by omega⟩).covariancePseudoInverse *ᵥ A i)) ⬝ᵥ
            ((ω b).2 ⟨j.val, by omega⟩ *ᵥ
              (CFC.sqrt (Q_blk b ⟨j.val, by omega⟩).covariancePseudoInverse *ᵥ A i))) / (m : ℝ) :=
        lazyBlockWeights_eq_jl_prod p ε A alg w0 (ω b) t.castSucc i
      have hfac_lo : ∀ j : Fin t.val,
          (1 - ε / (80 * (T : ℝ))) * (A i ⬝ᵥ ((Q_blk b ⟨j.val, by omega⟩)⁻¹ *ᵥ A i)) ≤
          (((ω b).2 ⟨j.val, by omega⟩ *ᵥ
              (CFC.sqrt (Q_blk b ⟨j.val, by omega⟩).covariancePseudoInverse *ᵥ A i)) ⬝ᵥ
            ((ω b).2 ⟨j.val, by omega⟩ *ᵥ
              (CFC.sqrt (Q_blk b ⟨j.val, by omega⟩).covariancePseudoInverse *ᵥ A i))) / (m : ℝ) :=
        fun j ↦ by
          have hjl := (isApproxScalar_iff.mp (hgb.2.2 ⟨j.val, by omega⟩ i)).1
          have hQ_pd : (Q_blk b ⟨j.val, by omega⟩).PosDef := (hgb.1 ⟨j.val, by omega⟩).1
          have hzn : (CFC.sqrt (Q_blk b ⟨j.val, by omega⟩).covariancePseudoInverse *ᵥ A i) ⬝ᵥ
              (CFC.sqrt (Q_blk b ⟨j.val, by omega⟩).covariancePseudoInverse *ᵥ A i) =
              A i ⬝ᵥ ((Q_blk b ⟨j.val, by omega⟩)⁻¹ *ᵥ A i) := by
            rw [norm_sq_sqrt_pinv_mulVec, Matrix.covariancePseudoInverse_of_posDef hQ_pd]
          change (1 - ε / (80 * (T : ℝ))) *
              ((CFC.sqrt (Q_blk b ⟨j.val, by omega⟩).covariancePseudoInverse *ᵥ A i) ⬝ᵥ
                (CFC.sqrt (Q_blk b ⟨j.val, by omega⟩).covariancePseudoInverse *ᵥ A i)) ≤ _ at hjl
          rw [hzn] at hjl
          exact hjl
      have hfac_hi : ∀ j : Fin t.val,
          (((ω b).2 ⟨j.val, by omega⟩ *ᵥ
              (CFC.sqrt (Q_blk b ⟨j.val, by omega⟩).covariancePseudoInverse *ᵥ A i)) ⬝ᵥ
            ((ω b).2 ⟨j.val, by omega⟩ *ᵥ
              (CFC.sqrt (Q_blk b ⟨j.val, by omega⟩).covariancePseudoInverse *ᵥ A i))) / (m : ℝ) ≤
          (1 + ε / (80 * (T : ℝ))) * (A i ⬝ᵥ ((Q_blk b ⟨j.val, by omega⟩)⁻¹ *ᵥ A i)) :=
        fun j ↦ by
          have hjl := (isApproxScalar_iff.mp (hgb.2.2 ⟨j.val, by omega⟩ i)).2
          have hQ_pd : (Q_blk b ⟨j.val, by omega⟩).PosDef := (hgb.1 ⟨j.val, by omega⟩).1
          have hzn : (CFC.sqrt (Q_blk b ⟨j.val, by omega⟩).covariancePseudoInverse *ᵥ A i) ⬝ᵥ
              (CFC.sqrt (Q_blk b ⟨j.val, by omega⟩).covariancePseudoInverse *ᵥ A i) =
              A i ⬝ᵥ ((Q_blk b ⟨j.val, by omega⟩)⁻¹ *ᵥ A i) := by
            rw [norm_sq_sqrt_pinv_mulVec, Matrix.covariancePseudoInverse_of_posDef hQ_pd]
          change _ ≤ (1 + ε / (80 * (T : ℝ))) *
              ((CFC.sqrt (Q_blk b ⟨j.val, by omega⟩).covariancePseudoInverse *ᵥ A i) ⬝ᵥ
                (CFC.sqrt (Q_blk b ⟨j.val, by omega⟩).covariancePseudoInverse *ᵥ A i)) at hjl
          rw [hzn] at hjl
          exact hjl
      have hprod_lo :
          (1 - ε / (80 * (T : ℝ))) ^ t.val *
            (∏ j : Fin t.val, A i ⬝ᵥ ((Q_blk b ⟨j.val, by omega⟩)⁻¹ *ᵥ A i)) ≤
          ∏ j : Fin t.val,
            (((ω b).2 ⟨j.val, by omega⟩ *ᵥ
                (CFC.sqrt (Q_blk b ⟨j.val, by omega⟩).covariancePseudoInverse *ᵥ A i)) ⬝ᵥ
              ((ω b).2 ⟨j.val, by omega⟩ *ᵥ
                (CFC.sqrt (Q_blk b ⟨j.val, by omega⟩).covariancePseudoInverse *ᵥ A i))) / (m : ℝ) :=
        by
        have h1 : ∏ j : Fin t.val,
              (1 - ε / (80 * (T : ℝ))) * (A i ⬝ᵥ ((Q_blk b ⟨j.val, by omega⟩)⁻¹ *ᵥ A i)) ≤
            ∏ j : Fin t.val,
              (((ω b).2 ⟨j.val, by omega⟩ *ᵥ
                  (CFC.sqrt (Q_blk b ⟨j.val, by omega⟩).covariancePseudoInverse *ᵥ A i)) ⬝ᵥ
                ((ω b).2 ⟨j.val, by omega⟩ *ᵥ
                  (CFC.sqrt (Q_blk b ⟨j.val, by omega⟩).covariancePseudoInverse *ᵥ A i))) /
                (m : ℝ) :=
          Finset.prod_le_prod₀ (fun j _ ↦ mul_nonneg h1m_nn (by
            simpa using (hgb.1 ⟨j.val, by omega⟩).1.inv.posSemidef.dotProduct_mulVec_nonneg (A i)))
            (fun j _ ↦ hfac_lo j)
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
        exact h1
      have hprod_hi :
          (∏ j : Fin t.val,
            (((ω b).2 ⟨j.val, by omega⟩ *ᵥ
                (CFC.sqrt (Q_blk b ⟨j.val, by omega⟩).covariancePseudoInverse *ᵥ A i)) ⬝ᵥ
              ((ω b).2 ⟨j.val, by omega⟩ *ᵥ
                (CFC.sqrt (Q_blk b ⟨j.val, by omega⟩).covariancePseudoInverse *ᵥ A i))) /
              (m : ℝ)) ≤
          (1 + ε / (80 * (T : ℝ))) ^ t.val *
            (∏ j : Fin t.val, A i ⬝ᵥ ((Q_blk b ⟨j.val, by omega⟩)⁻¹ *ᵥ A i)) := by
        have h1 : ∏ j : Fin t.val,
              (((ω b).2 ⟨j.val, by omega⟩ *ᵥ
                  (CFC.sqrt (Q_blk b ⟨j.val, by omega⟩).covariancePseudoInverse *ᵥ A i)) ⬝ᵥ
                ((ω b).2 ⟨j.val, by omega⟩ *ᵥ
                  (CFC.sqrt (Q_blk b ⟨j.val, by omega⟩).covariancePseudoInverse *ᵥ A i))) /
                (m : ℝ) ≤
            ∏ j : Fin t.val,
              (1 + ε / (80 * (T : ℝ))) * (A i ⬝ᵥ ((Q_blk b ⟨j.val, by omega⟩)⁻¹ *ᵥ A i)) :=
          Finset.prod_le_prod₀
            (fun j _ ↦ div_nonneg (Finset.sum_nonneg fun r _ ↦ mul_self_nonneg _) hm_pos.le)
            (fun j _ ↦ hfac_hi j)
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
        exact h1
      have hprod_nn : 0 ≤ ∏ j : Fin t.val, A i ⬝ᵥ ((Q_blk b ⟨j.val, by omega⟩)⁻¹ *ᵥ A i) :=
        Finset.prod_nonneg fun j _ ↦ by
          simpa using (hgb.1 ⟨j.val, by omega⟩).1.inv.posSemidef.dotProduct_mulVec_nonneg (A i)
      rw [hwb_eq, hV_eq i]
      constructor
      · calc (1 - ε / 80) * (w0 i * ∏ j : Fin t.val,
                A i ⬝ᵥ ((Q_blk b ⟨j.val, by omega⟩)⁻¹ *ᵥ A i))
            ≤ (1 - ε / (80 * (T : ℝ))) ^ t.val * (w0 i * ∏ j : Fin t.val,
                A i ⬝ᵥ ((Q_blk b ⟨j.val, by omega⟩)⁻¹ *ᵥ A i)) :=
              mul_le_mul_of_nonneg_right hpow.1 (mul_nonneg (hwb_ok.1 i) hprod_nn)
          _ = w0 i * ((1 - ε / (80 * (T : ℝ))) ^ t.val * ∏ j : Fin t.val,
                A i ⬝ᵥ ((Q_blk b ⟨j.val, by omega⟩)⁻¹ *ᵥ A i)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hprod_lo (hwb_ok.1 i)
      · calc _ ≤ w0 i * ((1 + ε / (80 * (T : ℝ))) ^ t.val * ∏ j : Fin t.val,
                A i ⬝ᵥ ((Q_blk b ⟨j.val, by omega⟩)⁻¹ *ᵥ A i)) :=
              mul_le_mul_of_nonneg_left hprod_hi (hwb_ok.1 i)
          _ = (1 + ε / (80 * (T : ℝ))) ^ t.val * (w0 i * ∏ j : Fin t.val,
                A i ⬝ᵥ ((Q_blk b ⟨j.val, by omega⟩)⁻¹ *ᵥ A i)) := by ring
          _ ≤ (1 + ε / 60) * (w0 i * ∏ j : Fin t.val,
                A i ⬝ᵥ ((Q_blk b ⟨j.val, by omega⟩)⁻¹ *ᵥ A i)) :=
              mul_le_mul_of_nonneg_right hpow.2 (mul_nonneg (hwb_ok.1 i) hprod_nn)
    have hLoew : IsApproxLoewner (ε / 30) (Q_blk b t.castSucc)
        (weightedGram A (w_blk b t.castSucc)) :=
      isApproxLoewner_trans_weights A hε0 hε1 hV_nn (hgb.1 t.castSucc).2
        (fun i ↦ (hdrift i).1) (fun i ↦ (hdrift i).2)
    have hw_nn : ∀ i, 0 ≤ w_blk b t.castSucc i := fun i ↦
      le_trans (mul_nonneg (by linarith) (hV_nn i)) (hdrift i).1
    have hw_pos : ∀ i, A i ≠ 0 → 0 < w_blk b t.castSucc i := fun i hAi ↦
      lt_of_lt_of_le (mul_pos (by linarith) (hV_pos i hAi)) (hdrift i).1
    have hW_pd : (weightedGram A (w_blk b t.castSucc)).PosDef :=
      posDef_weightedGram_of_nonzero hA hw_nn hw_pos
    refine ⟨hLoew, fun i ↦ ?_⟩
    set r_val : ℝ :=
      (((ω b).2 t *ᵥ (CFC.sqrt (Q_blk b t.castSucc).covariancePseudoInverse *ᵥ A i)) ⬝ᵥ
        ((ω b).2 t *ᵥ (CFC.sqrt (Q_blk b t.castSucc).covariancePseudoInverse *ᵥ A i))) / (m : ℝ)
    have hsucc_eq : w_blk b t.succ i = w_blk b t.castSucc i * r_val := by
      dsimp only [w_blk]
      rw [lazyBlockWeights_eq_jl_prod, lazyBlockWeights_eq_jl_prod]
      dsimp only [Fin.val_succ, Fin.val_castSucc]
      rw [Fin.prod_univ_castSucc, ← mul_assoc]
      rfl
    have hr_approx : IsApproxScalar (ε / 80) r_val (A i ⬝ᵥ ((Q_blk b t.castSucc)⁻¹ *ᵥ A i)) := by
      have hjl := isApproxScalar_iff.mp (hgb.2.2 t i)
      have hQ_pd := (hgb.1 t.castSucc).1
      have hzn : (CFC.sqrt (Q_blk b t.castSucc).covariancePseudoInverse *ᵥ A i) ⬝ᵥ
          (CFC.sqrt (Q_blk b t.castSucc).covariancePseudoInverse *ᵥ A i) =
          A i ⬝ᵥ ((Q_blk b t.castSucc)⁻¹ *ᵥ A i) := by
        rw [norm_sq_sqrt_pinv_mulVec, Matrix.covariancePseudoInverse_of_posDef hQ_pd]
      change (1 - ε / (80 * (T : ℝ))) *
          ((CFC.sqrt (Q_blk b t.castSucc).covariancePseudoInverse *ᵥ A i) ⬝ᵥ
            (CFC.sqrt (Q_blk b t.castSucc).covariancePseudoInverse *ᵥ A i)) ≤ r_val ∧
        r_val ≤ (1 + ε / (80 * (T : ℝ))) *
          ((CFC.sqrt (Q_blk b t.castSucc).covariancePseudoInverse *ᵥ A i) ⬝ᵥ
            (CFC.sqrt (Q_blk b t.castSucc).covariancePseudoInverse *ᵥ A i)) at hjl
      rw [hzn] at hjl
      have hq_nn : 0 ≤ A i ⬝ᵥ ((Q_blk b t.castSucc)⁻¹ *ᵥ A i) := by
        simpa using hQ_pd.inv.posSemidef.dotProduct_mulVec_nonneg (A i)
      rw [isApproxScalar_iff]
      constructor
      · exact le_trans (mul_le_mul_of_nonneg_right (by linarith only [hε_step_le]) hq_nn) hjl.1
      · exact le_trans hjl.2 (mul_le_mul_of_nonneg_right (by linarith only [hε_step_le]) hq_nn)
    rw [hsucc_eq]
    exact isApproxScalar_lazy_step A hε0 hε1 hw_nn hW_pd hLoew i hr_approx
  -- Flatten `B` blocks of length `T` into `Fin (B * T + 1)` for `ccly2019_approx_fixed_point`.
  have hdiv_lt : ∀ {k : ℕ}, k < B * T → k / T < B := fun {k} hk ↦
    Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hk)
  let W_flat : Fin (B * T + 1) → Fin n → ℝ := fun s ↦
    if h : s.val < B * T then
      w_blk ⟨s.val / T, hdiv_lt h⟩ (⟨s.val % T, Nat.mod_lt _ (by omega)⟩ : Fin T).castSucc
    else
      lazyStartWeight p ε A alg ω B (le_refl B)
  have hBT1 : 1 ≤ B * T := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hW_flat_zero : ∀ i : Fin n, W_flat 0 i = (d : ℝ) / (n : ℝ) := fun i ↦ by
    have h0lt : (0 : Fin (B * T + 1)).val < B * T := by simp; omega
    dsimp only [W_flat]
    rw [dite_eq_left h0lt]
    have h0b : (⟨(0 : Fin (B * T + 1)).val / T, hdiv_lt h0lt⟩ : Fin B) = ⟨0, by omega⟩ :=
      Fin.ext (Nat.zero_div T)
    have h0t : (⟨(0 : Fin (B * T + 1)).val % T, Nat.mod_lt _ (by omega)⟩ : Fin T).castSucc = 0 :=
      Fin.ext (Nat.zero_mod T)
    rw [h0b, h0t]
    dsimp only [w_blk]
    rw [lazyBlockWeights_eq_jl_prod, Finset.prod_eq_one (fun x _ ↦ absurd x.isLt (by simp)),
      mul_one, lazyStartWeight_zero]
  have hW_flat_step : ∀ (s : Fin (B * T)) (i : Fin n),
      IsApproxScalar (ε / 20) (W_flat s.succ i)
        (leverageScore (Matrix.diagonal (fun j ↦ Real.sqrt (W_flat s.castSucc j)) * A) i) := by
    intro s i
    let b_idx : Fin B := ⟨s.val / T, hdiv_lt s.isLt⟩
    let t_idx : Fin T := ⟨s.val % T, Nat.mod_lt _ (by omega)⟩
    have hs_decomp : s.val = T * b_idx.val + t_idx.val := (Nat.div_add_mod s.val T).symm
    have hcast_eq : W_flat s.castSucc = w_blk b_idx t_idx.castSucc := by
      dsimp only [W_flat]
      exact dite_eq_left s.isLt
    have hsucc_eq : W_flat s.succ = w_blk b_idx t_idx.succ := by
      by_cases hlast : t_idx.val + 1 < T
      · have hs1_lt : s.val + 1 < B * T := by
          have : b_idx.val + 1 ≤ B := b_idx.isLt
          have hmul : T * (b_idx.val + 1) ≤ T * B := Nat.mul_le_mul_left T this
          rw [mul_comm T B, mul_add, mul_one] at hmul
          omega
        have hdiv : (s.val + 1) / T = b_idx.val := by
          rw [show s.val + 1 = (t_idx.val + 1) + T * b_idx.val by omega,
            Nat.add_mul_div_left _ _ (by omega : 0 < T), Nat.div_eq_of_lt hlast, zero_add]
        have hmod : (s.val + 1) % T = t_idx.val + 1 := by
          rw [show s.val + 1 = (t_idx.val + 1) + T * b_idx.val by omega,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlast]
        dsimp only [W_flat, Fin.val_succ]
        rw [dite_eq_left hs1_lt]
        have hb_eq : (⟨(s.val + 1) / T, hdiv_lt hs1_lt⟩ : Fin B) = b_idx := Fin.ext hdiv
        have ht_eq : (⟨(s.val + 1) % T, Nat.mod_lt _ (by omega)⟩ : Fin T).castSucc =
            t_idx.succ := Fin.ext hmod
        rw [hb_eq, ht_eq]
      · have ht_end : t_idx.val + 1 = T := by omega
        have hbt_succ : t_idx.succ = Fin.last T := Fin.ext ht_end
        have hnext_start : w_blk b_idx t_idx.succ =
            lazyStartWeight p ε A alg ω (b_idx.val + 1) b_idx.isLt := by
          rw [hbt_succ, lazyStartWeight_succ]
        have hs1_mul : s.val + 1 = T * (b_idx.val + 1) := by
          rw [mul_add, mul_one]; omega
        by_cases hblast : b_idx.val + 1 < B
        · have hs1_lt : s.val + 1 < B * T := by
            rw [hs1_mul, mul_comm B T]
            exact Nat.mul_lt_mul_of_pos_left hblast (by omega)
          have hdiv : (s.val + 1) / T = b_idx.val + 1 := by
            rw [hs1_mul, Nat.mul_div_right _ (by omega : 0 < T)]
          have hmod : (s.val + 1) % T = 0 := by
            rw [hs1_mul, Nat.mul_mod_right]
          dsimp only [W_flat, Fin.val_succ]
          rw [dite_eq_left hs1_lt, hnext_start]
          have hb_eq : (⟨(s.val + 1) / T, hdiv_lt hs1_lt⟩ : Fin B) = ⟨b_idx.val + 1, hblast⟩ :=
            Fin.ext hdiv
          have ht_eq : (⟨(s.val + 1) % T, Nat.mod_lt _ (by omega)⟩ : Fin T).castSucc = 0 :=
            Fin.ext hmod
          rw [hb_eq, ht_eq]
          funext j
          dsimp only [w_blk]
          rw [lazyBlockWeights_eq_jl_prod, Finset.prod_eq_one (fun x _ ↦ absurd x.isLt (by simp)),
            mul_one]
        · have hb_end : b_idx.val + 1 = B := by omega
          have hs1_eq : s.val + 1 = B * T := by rw [hs1_mul, hb_end, mul_comm]
          have hnot : ¬ (s.succ.val < B * T) := by simp [hs1_eq]
          dsimp only [W_flat]
          rw [dite_eq_right hnot, hnext_start]
          have hfn : ∀ (k₁ k₂ : ℕ) (hk₁ : k₁ ≤ B) (hk₂ : k₂ ≤ B), k₁ = k₂ →
              lazyStartWeight p ε A alg ω k₁ hk₁ = lazyStartWeight p ε A alg ω k₂ hk₂ := by
            intro k₁ k₂ hk₁ hk₂ heq; subst heq; rfl
          exact hfn B (b_idx.val + 1) (le_refl B) b_idx.isLt hb_end.symm
    rw [hcast_eq, hsucc_eq]
    exact ((hblk_props b_idx).1 t_idx).2 i
  have hBT_ge : 5 * (ε / 4)⁻¹ * Real.log (2 * (n : ℝ) / (d : ℝ)) ≤ ((B * T : ℕ) : ℝ) := by
    have h := (lazyB_and_prod_bounds (p := p) n d hε0 hε1).2
    have h54 : 5 * (ε / 4)⁻¹ = 20 * ε⁻¹ := by field_simp [hε0.ne']; ring
    rw [h54]
    exact h
  have hccly := ccly2019_approx_fixed_point hd hdn hBT1 hA (by positivity : 0 < ε / 4)
    (by linarith) (by positivity : 0 ≤ ε / 20) (by linarith) hBT_ge W_flat hW_flat_zero hW_flat_step
  let Qbar : Matrix (Fin d) (Fin d) ℝ :=
    ((1 + ε / 20)⁻¹ / ((B * T : ℕ) : ℝ)) • ∑ s : Fin (B * T), weightedGram A (W_flat s.castSucc)
  let Qavg : Matrix (Fin d) (Fin d) ℝ :=
    ((1 + ε / 20)⁻¹ / ((B * T : ℕ) : ℝ)) •
      ∑ s : Fin (B * T),
        Q_blk ⟨s.val / T, hdiv_lt s.isLt⟩ (⟨s.val % T, Nat.mod_lt _ (by omega)⟩ : Fin T).castSucc
  have hLoew_avg : IsApproxLoewner (ε / 30) Qavg Qbar := by
    refine isApproxLoewner_sum_smul (by positivity) (fun s ↦ ?_) (fun s ↦ ?_)
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, weightedGram_eq]
      simp [Matrix.mul_assoc]
    · have hcast_eq : W_flat s.castSucc =
          w_blk ⟨s.val / T, hdiv_lt s.isLt⟩
            (⟨s.val % T, Nat.mod_lt _ (by omega)⟩ : Fin T).castSucc := by
        dsimp only [W_flat]; exact dite_eq_left s.isLt
      rw [hcast_eq]
      exact ((hblk_props ⟨s.val / T, hdiv_lt s.isLt⟩).1 ⟨s.val % T, Nat.mod_lt _ (by omega)⟩).1
  have hOut_eq : lazyMainOutput p ε A alg ω = (1 + ε / 30)⁻¹ • Qavg := by
    rw [lazyMainOutput_eq, smul_smul]
    congr 1
    dsimp only [Qavg, Q_blk]
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_nbij'
      (fun bt : Fin B × Fin T ↦
        (⟨T * bt.1.val + bt.2.val, by
          have h1 : bt.1.val + 1 ≤ B := bt.1.isLt
          have h2 : T * (bt.1.val + 1) ≤ T * B := Nat.mul_le_mul_left T h1
          rw [mul_comm T B] at h2; rw [mul_add, mul_one] at h2; omega⟩ : Fin (B * T)))
      (fun s : Fin (B * T) ↦ (⟨s.val / T, hdiv_lt s.isLt⟩, ⟨s.val % T, Nat.mod_lt _ (by omega)⟩))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro ⟨b, t⟩ _
      ext
      · change (T * b.val + t.val) / T = b.val
        rw [add_comm, Nat.add_mul_div_left _ _ (by omega : 0 < T), Nat.div_eq_of_lt t.isLt,
          zero_add]
      · change (T * b.val + t.val) % T = t.val
        rw [add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt t.isLt]
    · intro s _
      ext; exact Nat.div_add_mod s.val T
    · intro ⟨b, t⟩ _
      have hdiv : (T * b.val + t.val) / T = b.val := by
        rw [add_comm, Nat.add_mul_div_left _ _ (by omega : 0 < T), Nat.div_eq_of_lt t.isLt,
          zero_add]
      have hmod : (T * b.val + t.val) % T = t.val := by
        rw [add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt t.isLt]
      have hlt_bt : T * b.val + t.val < B * T := by
        have h1 : b.val + 1 ≤ B := b.isLt
        have h2 : T * (b.val + 1) ≤ T * B := Nat.mul_le_mul_left T h1
        rw [mul_comm T B] at h2; rw [mul_add, mul_one] at h2; omega
      have hb_eq : (⟨(T * b.val + t.val) / T, hdiv_lt hlt_bt⟩ : Fin B) = b := Fin.ext hdiv
      have ht_eq : (⟨(T * b.val + t.val) % T, Nat.mod_lt _ (by omega)⟩ : Fin T) = t :=
        Fin.ext hmod
      have hcongr : ∀ (b₁ b₂ : Fin B) (t₁ t₂ : Fin T), b₁ = b₂ → t₁ = t₂ →
          Q_blk b₁ t₁.castSucc = Q_blk b₂ t₂.castSucc := fun _ _ _ _ hb ht ↦ by
        subst hb; subst ht; rfl
      exact (hcongr _ _ _ _ hb_eq ht_eq).symm
  have hJohn := isApproxJohnEllipsoid_of_loewner_avg hd A hε0 hε1 hccly.1 hccly.2 hLoew_avg
  rw [← hOut_eq] at hJohn
  refine ⟨hJohn.1, hJohn.2, ?_⟩
  -- Runtime bound via `lazy_main_ops_bound`.
  have hExp := lazy_exp_bounds hn hd hdn hn_ge
  have hB_le := (lazyB_and_prod_bounds (p := p) n d hε0 hε1).1
  have hm_le := (lazyJLDim_bounds (d := d) hn hp hε0).2
  let aq_ops_nat : ℕ := ∑ b : Fin B,
    approxQuadTotalOps lazyθ lazyθ₀ lazyθ₁ (lazySubP p) (ε / 80) A
      (lazyStartWeight p ε A alg ω b.val (Nat.le_of_lt b.isLt)) (ω b).1
  have haq_bound : (aq_ops_nat : ℝ) ≤ (B : ℝ) * ((T : ℝ) + 1) *
      (C_aq * ((n : ℝ) * (d : ℝ) +
        (n : ℝ) ^ (3 / 40 : ℝ) * (T : ℝ) * (ε / 80) ^ (-2 : ℤ) * (d : ℝ) ^ 3 *
          Real.log (n : ℝ))) := by
    dsimp only [aq_ops_nat]
    push_cast
    calc ∑ b : Fin B,
          ((approxQuadTotalOps lazyθ lazyθ₀ lazyθ₁ (lazySubP p) (ε / 80) A
            (lazyStartWeight p ε A alg ω b.val (Nat.le_of_lt b.isLt)) (ω b).1 : ℕ) : ℝ)
        ≤ ∑ _b : Fin B, ((T : ℝ) + 1) *
            (C_aq * ((n : ℝ) * (d : ℝ) +
              (n : ℝ) ^ (3 / 40 : ℝ) * (T : ℝ) * (ε / 80) ^ (-2 : ℤ) * (d : ℝ) ^ 3 *
                Real.log (n : ℝ))) := by
          refine Finset.sum_le_sum fun b _ ↦ ?_
          rw [approxQuadTotalOps_eq]
          push_cast
          calc ∑ t : Fin (T + 1),
                ((approxQuadStepOps lazyθ lazyθ₀ lazyθ₁ (lazySubP p) (ε / 80) A
                  (lazyStartWeight p ε A alg ω b.val (Nat.le_of_lt b.isLt)) (ω b).1 t : ℕ) : ℝ)
              ≤ ∑ _t : Fin (T + 1),
                  C_aq * ((n : ℝ) * (d : ℝ) +
                    (n : ℝ) ^ (3 / 40 : ℝ) * (T : ℝ) * (ε / 80) ^ (-2 : ℤ) * (d : ℝ) ^ 3 *
                      Real.log (n : ℝ)) :=
                Finset.sum_le_sum fun t _ ↦ (hblk_props b).2 t
            _ = ((T : ℝ) + 1) * (C_aq * ((n : ℝ) * (d : ℝ) +
                  (n : ℝ) ^ (3 / 40 : ℝ) * (T : ℝ) * (ε / 80) ^ (-2 : ℤ) * (d : ℝ) ^ 3 *
                    Real.log (n : ℝ))) := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                  Nat.cast_add, Nat.cast_one]
      _ = (B : ℝ) * ((T : ℝ) + 1) * (C_aq * ((n : ℝ) * (d : ℝ) +
            (n : ℝ) ^ (3 / 40 : ℝ) * (T : ℝ) * (ε / 80) ^ (-2 : ℤ) * (d : ℝ) ^ 3 *
              Real.log (n : ℝ))) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  have hmm_bound : ((B * alg.prog.numOps : ℕ) : ℝ) ≤
      (B : ℝ) * (C_mm * ((n : ℝ) * (d : ℝ) + (n : ℝ) * ((T * m : ℕ) : ℝ) ^ 11) *
        (Real.log (((T * m : ℕ) : ℝ) + 2)) ^ 2) := by
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left halg_ops (Nat.cast_nonneg B)
  have hmain := lazy_main_ops_bound hn hd hdn hB1 hT1 hm1 hp (lazyBlowUpC_pos p)
    (lazyBlowUpC_le_one p) hCaq hCmm hε0 hε1 hExp.2.2.1 hExp.2.2.2 hB_le hm_le
    haq_bound hmm_bound
  have hops_eq : (lazyMainOps p ε A alg ω : ℝ) =
      (aq_ops_nat : ℝ) + ((B * alg.prog.numOps : ℕ) : ℝ) +
      (B : ℝ) * ((T : ℝ) * (2 * (d : ℝ) ^ 3 + 2 * (d : ℝ) ^ 2 * (m : ℝ)) +
          2 * (n : ℝ) * (T : ℝ) * (m : ℝ) + (n : ℝ) * (T : ℝ)) +
        (B : ℝ) * (T : ℝ) * (d : ℝ) ^ 2 + (d : ℝ) ^ 2 := by
    rw [lazyMainOps_eq]
    dsimp only [aq_ops_nat, B, T, m]
    push_cast
    ring
  rw [hops_eq]
  exact hmain

/-! ### Section 5: Headline Theorem (`thm:john-ellipsoid-algorithm`, `main.tex:362-369`) -/

/-- **Theorem `thm:john-ellipsoid-algorithm` (`main.tex:362-369`) — John Ellipsoids via Lazy
Updates**:
For every polynomial failure-probability exponent `p ≥ 1`, there exists a constant `C > 0`
(depending only on `p`) such that for all dimensions `n ≥ 2`, `1 ≤ d ≤ n`, and accuracy
`ε ∈ (0, 1)`, there exists a verified straight-line fast rectangular matrix multiplication
algorithm `alg` (independent of `A`) and probability measure `μ = lazyJohnMeasure p ε n d` such
that for every full-column-rank matrix `A : Matrix (Fin n) (Fin d) ℝ`, with probability at least
`1 - n^(-p)` Algorithm 3 (`lazyJohnOutput`) returns a positive-definite quadratic `Q` satisfying
`IsApproxJohnEllipsoid A ε Q` (`(1 / √(1 + ε)) • Q_ell ⊆ P ⊆ √d • Q_ell`) in
`C * (ε⁻¹ * n * d * (log(n / d) + (log(ε⁻¹ * log n + 2))^2 + 1) +`
`     n * (ε⁻¹ * (log n + 1))^50 + n^(1/10) * d^(ω + 1) * ε^(-3) * (log n)^2)`
arithmetic operations (`matMulExponent = log 7 / log 2 < 2.808`). -/
theorem john_ellipsoid_lazy_algorithm {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n d : ℕ} (_hn : 2 ≤ n) (_hd : 1 ≤ d) (_hdn : d ≤ n)
      {ε : ℝ} (_hε0 : 0 < ε) (_hε1 : ε < 1),
      ∃ alg : MatMulAlgorithm n d (lazyT p n d * lazyJLDim p ε n d),
        let μ := lazyJohnMeasure p ε n d
        IsProbabilityMeasure μ ∧
        ∀ {A : Matrix (Fin n) (Fin d) ℝ} (_hA : (Aᵀ * A).PosDef),
          1 - (n : ℝ) ^ (-p) ≤ μ.real {ω |
            let Q := lazyJohnOutput p ε A alg ω
            let ops := lazyJohnOps p ε A alg ω
            Q.PosDef ∧
            IsApproxJohnEllipsoid A ε Q ∧
            (ops : ℝ) ≤ C * (
              ε⁻¹ * (n : ℝ) * (d : ℝ) *
                (Real.log ((n : ℝ) / (d : ℝ)) +
                  (Real.log (ε⁻¹ * Real.log (n : ℝ) + 2)) ^ 2 + 1) +
              (n : ℝ) * (ε⁻¹ * (Real.log (n : ℝ) + 1)) ^ 50 +
              (n : ℝ) ^ (1 / 10 : ℝ) * (d : ℝ) ^ (matMulExponent + 1) *
                ε ^ (-3 : ℤ) * (Real.log (n : ℝ)) ^ 2)} := by
  classical
  have hθ : (0 : ℝ) < lazyθ := by rw [lazyθ_eq]; norm_num
  have hθ₀ : (0 : ℝ) < lazyθ₀ := by rw [lazyθ₀_eq]; norm_num
  have hθ₁ : (0 : ℝ) < lazyθ₁ := by rw [lazyθ₁_eq]; norm_num
  have hp_sub : 1 ≤ lazySubP p := by rw [lazySubP_eq]; linarith
  rcases approx_quadratic_guarantee hθ hθ₀ hθ₁ hp_sub with ⟨C_aq, hCaq, haq⟩
  rcases fast_rectangular_matmul with ⟨C_mm, hCmm, hmm⟩
  let c := lazyBlowUpC p
  let K_m : ℝ := 51202 * (p + 6)
  let K_log : ℝ := 2 * Real.log (81 * (K_m + 2)) + 4
  let C_main : ℝ :=
    (246 * C_aq / c) + (82 / c) * C_mm * K_log ^ 2 +
    (738 / c) * C_mm * K_m ^ 11 * K_log ^ 2 + (82 / c) * (2 * K_m + 1) +
    (42000000 * C_aq / c) + (66000 * K_m / c) + (400 / c)
  let C_fb : ℝ := 40000 * ((lazyThresh p : ℝ) + 1) ^ 2
  let C_tot : ℝ := max C_fb C_main
  have hCfb_pos : 0 < C_fb := by dsimp only [C_fb]; positivity
  have hCtot_pos : 0 < C_tot := lt_of_lt_of_le hCfb_pos (le_max_left _ _)
  refine ⟨C_tot, hCtot_pos, fun {n d} hn hd hdn {ε} hε0 hε1 ↦ ?_⟩
  have hTm1 : 1 ≤ lazyT p n d * lazyJLDim p ε n d :=
    Nat.one_le_iff_ne_zero.mpr
      (Nat.mul_ne_zero (by have := one_le_lazyT p n d; omega)
        (by have := one_le_lazyJLDim p ε n d; omega))
  rcases hmm n d (lazyT p n d * lazyJLDim p ε n d) hd hdn hTm1 with ⟨alg, halg_ops⟩
  refine ⟨alg, isProbabilityMeasure_lazyJohnMeasure p ε n d, fun {A} hA ↦ ?_⟩
  have : IsProbabilityMeasure (lazyJohnMeasure p ε n d) :=
    isProbabilityMeasure_lazyJohnMeasure p ε n d
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hdn_r : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdn
  let Term1 : ℝ := ε⁻¹ * (n : ℝ) * (d : ℝ) *
    (Real.log ((n : ℝ) / (d : ℝ)) + (Real.log (ε⁻¹ * Real.log (n : ℝ) + 2)) ^ 2 + 1)
  let Term2 : ℝ := (n : ℝ) * (ε⁻¹ * (Real.log (n : ℝ) + 1)) ^ 50
  let Term3 : ℝ := (n : ℝ) ^ (1 / 10 : ℝ) * (d : ℝ) ^ (matMulExponent + 1) *
    ε ^ (-3 : ℤ) * (Real.log (n : ℝ)) ^ 2
  have hT1_nn : 0 ≤ Term1 := by
    dsimp only [Term1]
    have hLnd : 0 ≤ Real.log ((n : ℝ) / (d : ℝ)) :=
      Real.log_nonneg ((one_le_div hd_pos).mpr hdn_r)
    exact mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr hε0.le) hn_pos.le) (Nat.cast_nonneg d))
      (by linarith [sq_nonneg (Real.log (ε⁻¹ * Real.log (n : ℝ) + 2))])
  have hT2_nn : 0 ≤ Term2 := by
    dsimp only [Term2]
    have hLnn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    exact mul_nonneg hn_pos.le (pow_nonneg (mul_nonneg (inv_nonneg.mpr hε0.le) (by linarith)) 50)
  have hT3_nn : 0 ≤ Term3 := by
    dsimp only [Term3]
    rw [_root_.zpow_neg, zpow_ofNat]
    exact mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hn_pos.le _)
      (Real.rpow_nonneg (Nat.cast_nonneg d) _)) (inv_nonneg.mpr (pow_nonneg hε0.le 3)))
      (sq_nonneg _)
  by_cases hfb : lazyIsFallback p ε n
  · -- Deterministic exact fallback regime (`n < lazyThresh p ∨ (n : ℝ) ≤ ε⁻¹`).
    have hstream := streaming_john_ellipsoid hd hdn hA hε0 hε1
    have hops_fb := lazy_fallback_ops_bound hn hd hdn hε0 hε1
      ((lazyIsFallback_iff p ε n).mp hfb) hstream.2.1
    have hgood_univ : {ω : LazyJohnSpace p ε n d |
        let Q := lazyJohnOutput p ε A alg ω
        let ops := lazyJohnOps p ε A alg ω
        Q.PosDef ∧ IsApproxJohnEllipsoid A ε Q ∧ (ops : ℝ) ≤ C_tot * (Term1 + Term2 + Term3)} =
        Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true,
        lazyJohnOutput_of_fallback p ε A alg ω hfb, lazyJohnOps_of_fallback p ε A alg ω hfb,
        lazyFallbackT_eq]
      refine ⟨hstream.2.2.2.2.1, hstream.2.2.2.2.2, ?_⟩
      have h1 : C_fb * Term2 ≤ C_tot * (Term1 + Term2 + Term3) :=
        mul_le_mul (le_max_left _ _) (by linarith) hT2_nn hCtot_pos.le
      exact le_trans hops_fb h1
    rw [hgood_univ, probReal_univ]
    have hnn : 0 ≤ (n : ℝ) ^ (-p) := by positivity
    linarith
  · -- Main lazy-update + fast-rectangular-matmul regime (`lazyThresh p ≤ n ∧ ε⁻¹ < n`).
    have hn_ge : lazyThresh p ≤ n := by
      rw [lazyIsFallback_iff] at hfb; push Not at hfb; exact hfb.1
    have hεinv_lt : ε⁻¹ < (n : ℝ) := by
      rw [lazyIsFallback_iff] at hfb; push Not at hfb; exact hfb.2
    have hExp := lazy_exp_bounds hn hd hdn hn_ge
    have hB_le := (lazyB_and_prod_bounds (p := p) n d hε0 hε1).1
    have hexp_eq : 2 * lazyθ + lazyθ₀ + 3 * lazyθ₁ = (3 / 40 : ℝ) := by
      rw [lazyθ_eq, lazyθ₀_eq, lazyθ₁_eq]; norm_num
    have haq_guar : ∀ {w0 : Fin n → ℝ}, (∀ i, 0 ≤ w0 i) → (∀ i, A i ≠ 0 → 0 < w0 i) →
        1 - (n : ℝ) ^ (-(lazySubP p)) ≤
          (approxQuadMeasure n d (lazyT p n d) (blowUpDof lazyθ (lazySubP p + 4))
            (coarseBranch lazyθ₁ (lazySubP p + 4))
            (blowUpDof lazyθ₁ (lazySubP p + 4 + 4)) (coarseDepth lazyθ₀)).real
            {ω_aq |
              (∀ t : Fin (lazyT p n d + 1),
                (approxQuadQ lazyθ lazyθ₀ lazyθ₁ (lazySubP p) (ε / 80) A w0 ω_aq t).PosDef ∧
                IsApproxLoewner (ε / 80)
                  (approxQuadQ lazyθ lazyθ₀ lazyθ₁ (lazySubP p) (ε / 80) A w0 ω_aq t)
                  (weightedGram A
                    (approxQuadV lazyθ lazyθ₀ lazyθ₁ (lazySubP p) (ε / 80) A w0 ω_aq t))) ∧
              (∀ t : Fin (lazyT p n d + 1),
                (approxQuadStepOps lazyθ lazyθ₀ lazyθ₁ (lazySubP p) (ε / 80) A w0 ω_aq t : ℝ) ≤
                  C_aq * ((n : ℝ) * (d : ℝ) +
                    (n : ℝ) ^ (3 / 40 : ℝ) * (lazyT p n d : ℝ) * (ε / 80) ^ (-2 : ℤ) *
                      (d : ℝ) ^ 3 * Real.log (n : ℝ)))} := fun {w0} hw0_nn hw0_pos ↦ by
      have := isProbabilityMeasure_approxQuadMeasure n d (lazyT p n d)
        (blowUpDof lazyθ (lazySubP p + 4)) (coarseBranch lazyθ₁ (lazySubP p + 4))
        (blowUpDof lazyθ₁ (lazySubP p + 4 + 4)) (coarseDepth lazyθ₀)
      have hT_le_c : (lazyT p n d : ℝ) ≤ blowUpConst lazyθ (lazySubP p + 4) * Real.log (n : ℝ) := by
        rw [← lazyBlowUpC_eq]; exact hExp.2.2.1
      have hspec := (haq hn hd hdn (one_le_lazyT p n d) hT_le_c hA hw0_nn hw0_pos
        (by positivity : 0 < ε / 80) (by linarith)).2
      refine le_trans hspec (measureReal_mono fun ω_aq hω_aq ↦ ?_)
      refine ⟨fun t ↦ ⟨(hω_aq.1 t).1, (hω_aq.1 t).2.1⟩, fun t ↦ ?_⟩
      simpa only [hexp_eq] using hω_aq.2 t
    let B := lazyB p ε
    have hbg := fun b : Fin B ↦
      lazy_block_event_prob hn hd hdn hn_ge hp hε0 hε1 alg haq_guar b
    have hinter := prob_iInter_fin_ge (lazyBlockGood p ε C_aq A alg)
      (fun b ↦ (hbg b).1) (fun b ↦ (hbg b).2)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hinter
    have hfail_le : (B : ℝ) * (2 * (n : ℝ) ^ (-(p + 3))) ≤ (n : ℝ) ^ (-p) := by
      have h2B : (B : ℝ) * 2 ≤ (n : ℝ) ^ 2 := by
        have h1 : (B : ℝ) * 2 ≤ (164 / c) * ε⁻¹ := by
          have := mul_le_mul_of_nonneg_right hB_le (show (0 : ℝ) ≤ 2 by norm_num)
          linarith [show (82 / c) * ε⁻¹ * 2 = (164 / c) * ε⁻¹ by ring]
        have h2 : (164 / c) * ε⁻¹ ≤ (n : ℝ) * (n : ℝ) :=
          mul_le_mul hExp.1 hεinv_lt.le (inv_nonneg.mpr hε0.le) hn_pos.le
        linarith [show (n : ℝ) * (n : ℝ) = (n : ℝ) ^ 2 by ring]
      have hmul := mul_le_mul_of_nonneg_right h2B (Real.rpow_nonneg hn_pos.le (-(p + 3)))
      have hcomb : (n : ℝ) ^ 2 * (n : ℝ) ^ (-(p + 3)) = (n : ℝ) ^ (-(p + 1)) := by
        have hsq : (n : ℝ) ^ 2 = (n : ℝ) ^ (2 : ℝ) := by norm_cast
        rw [hsq, ← Real.rpow_add hn_pos]; congr 1; ring
      have hmono : (n : ℝ) ^ (-(p + 1)) ≤ (n : ℝ) ^ (-p) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)
      linarith [show (B : ℝ) * (2 * (n : ℝ) ^ (-(p + 3))) =
        (B : ℝ) * 2 * (n : ℝ) ^ (-(p + 3)) by ring]
    have hsub : (⋂ b : Fin B, lazyBlockGood p ε C_aq A alg b) ⊆ {ω |
        let Q := lazyJohnOutput p ε A alg ω
        let ops := lazyJohnOps p ε A alg ω
        Q.PosDef ∧ IsApproxJohnEllipsoid A ε Q ∧ (ops : ℝ) ≤ C_tot * (Term1 + Term2 + Term3)} := by
      intro ω hω
      have hdet := lazy_deterministic_correct hn hd hdn hn_ge hp hCaq hCmm hε0 hε1 hA alg
        halg_ops ω (fun b ↦ Set.mem_iInter.mp hω b)
      simp only [Set.mem_ofPred_eq,
        lazyJohnOutput_of_not_fallback p ε A alg ω hfb,
        lazyJohnOps_of_not_fallback p ε A alg ω hfb]
      refine ⟨hdet.1, hdet.2.1, le_trans hdet.2.2 ?_⟩
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
    exact le_trans (by linarith) (le_trans hinter (measureReal_mono hsub))

end

end Papers.arxiv_2501_01801
