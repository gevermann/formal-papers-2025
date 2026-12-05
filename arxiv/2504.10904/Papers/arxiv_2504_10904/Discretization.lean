module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Penghui Yao, Mingnan Zhao, "A Pseudorandom
   Generator for Functions of Low-Degree Polynomial Threshold Functions", arXiv:2504.10904,
   https://arxiv.org/abs/2504.10904. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_10904.BoxMullerHash
public import Papers.arxiv_2504_10904.CarberyWright
public import Papers.arxiv_2504_10904.FoolingContinuous
import Papers.arxiv_2504_10904.HermitePolynomials
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Discretization Lemma (`lem:discrete`)

Formalizes the discretization coupling lemma of Section 4 (`discrete.tex:7-160`) and Section 1
(`intro.tex:171-173`) of `arXiv:2504.10904` unconditionally under standard Lean axioms:

* `gaussianReal_abs_gt_le`: standard Gaussian tail bound
  `Pr_{Z ~ 𝒩(0,1)}[|Z| > B] ≤ 2 exp(-B²/2)`.
* `multilinear_negative_coeff_counterexample`: witness showing why the multilinear expansion
  step in `discrete.tex:140-147` requires sign care when `c_S < 0` (logged in
  `## Formalization Notes`).
* **Lemma 4.1** (`lem_discrete_two_k`, `lem_discrete`, `lem_discrete_informal`,
  `discrete.tex:7-48`, `intro.tex:171-173`): direct `2^{2k}`-free coupling proof showing that
  any close approximation `X` to a fooling sum `Y` also fools functions of `k` degree-`≤ d` PTFs.
-/

public section

open MeasureTheory ProbabilityTheory MvPolynomial Finset Real Set Filter Topology
open scoped BigOperators ENNReal NNReal Nat

namespace Papers.arxiv_2504_10904

/-! ### 1. Standard Gaussian Tail Bound and Polynomial Lift to `L * n` Variables -/

/-- Standard Gaussian upper tail bound: for any `B ≥ 0`,
`Pr_{Z ~ 𝒩(0,1)}[B < |Z|] ≤ 2 exp(-B² / 2)`. -/
theorem gaussianReal_abs_gt_le {B : ℝ} (hB : 0 ≤ B) :
    (gaussianReal 0 1).real {x : ℝ | B < |x|} ≤ 2 * Real.exp (-(B ^ 2) / 2) := by
  have hupper : (gaussianReal 0 1) (Set.Ioi B) ≤ ENNReal.ofReal (Real.exp (-(B ^ 2) / 2)) := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ measurableSet_Ioi]
    have hpt : ∀ x ∈ Set.Ioi B, gaussianPDF 0 1 x ≤
        ENNReal.ofReal (Real.exp (-(B ^ 2) / 2)) * gaussianPDF 0 1 (x - B) := fun x hx ↦ by
      have hxB : B < x := hx
      rw [gaussianPDF_def]
      dsimp only
      rw [gaussianPDFReal_def]
      dsimp only
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [sub_zero, NNReal.coe_one, mul_one]
      have hmul : Real.exp (-(B ^ 2) / 2) *
            ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((x - B) ^ 2) / 2)) =
          (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(B ^ 2 + (x - B) ^ 2) / 2) := by
        rw [← mul_left_comm, ← Real.exp_add]; congr 2; ring
      rw [hmul]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have hcross : 0 ≤ 2 * B * (x - B) := by nlinarith
      linarith [show x ^ 2 = B ^ 2 + (x - B) ^ 2 + 2 * B * (x - B) by ring]
    calc ∫⁻ x in Set.Ioi B, gaussianPDF 0 1 x
        ≤ ∫⁻ x in Set.Ioi B,
            ENNReal.ofReal (Real.exp (-(B ^ 2) / 2)) * gaussianPDF 0 1 (x - B) :=
          setLIntegral_mono_ae
            (measurable_const.mul ((measurable_gaussianPDF 0 1).comp
              (measurable_id.sub measurable_const))).aemeasurable
            (Eventually.of_forall hpt)
      _ = ENNReal.ofReal (Real.exp (-(B ^ 2) / 2)) *
            ∫⁻ x in Set.Ioi B, gaussianPDF 0 1 (x - B) :=
          lintegral_const_mul _ ((measurable_gaussianPDF 0 1).comp
            (measurable_id.sub measurable_const))
      _ ≤ ENNReal.ofReal (Real.exp (-(B ^ 2) / 2)) * ∫⁻ x : ℝ, gaussianPDF 0 1 (x - B) := by
          gcongr; exact Measure.restrict_le_self
      _ = ENNReal.ofReal (Real.exp (-(B ^ 2) / 2)) * 1 := by
          congr 1
          have hsh := lintegral_add_right_eq_self (μ := volume)
            (fun x : ℝ ↦ gaussianPDF 0 1 (x - B)) B
          simp only [add_sub_cancel_right] at hsh
          rw [← hsh]
          simp
      _ = ENNReal.ofReal (Real.exp (-(B ^ 2) / 2)) := mul_one _
  have hsym : (gaussianReal 0 1).map Neg.neg = gaussianReal 0 1 := by
    have h1 := gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) (-1 : ℝ)
    simpa [neg_one_mul] using h1
  have hlower : (gaussianReal 0 1) (Set.Iio (-B)) ≤ ENNReal.ofReal (Real.exp (-(B ^ 2) / 2)) := by
    have hpre : Neg.neg ⁻¹' Set.Ioi B = Set.Iio (-B) := by
      ext x; simp
    rw [← hpre, ← Measure.map_apply measurable_neg measurableSet_Ioi, hsym]
    exact hupper
  have hunion : {x : ℝ | B < |x|} = Set.Ioi B ∪ Set.Iio (-B) := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioi, Set.mem_Iio, lt_abs]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (by linarith)
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (by linarith)
  rw [measureReal_def, hunion]
  have hle : (gaussianReal 0 1) (Set.Ioi B ∪ Set.Iio (-B)) ≤
      ENNReal.ofReal (2 * Real.exp (-(B ^ 2) / 2)) := by
    calc (gaussianReal 0 1) (Set.Ioi B ∪ Set.Iio (-B))
        ≤ (gaussianReal 0 1) (Set.Ioi B) + (gaussianReal 0 1) (Set.Iio (-B)) :=
          measure_union_le _ _
      _ ≤ ENNReal.ofReal (Real.exp (-(B ^ 2) / 2)) + ENNReal.ofReal (Real.exp (-(B ^ 2) / 2)) :=
          add_le_add hupper hlower
      _ = ENNReal.ofReal (2 * Real.exp (-(B ^ 2) / 2)) := by
          rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, two_mul]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- Lifted polynomial `P(z) = p(L⁻¹/² ∑_{i=1}^L z_i)` in `L * n` variables. -/
private noncomputable def liftNormSumPoly {n : ℕ} (L : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin (L * n)) ℝ :=
  MvPolynomial.aeval (fun j : Fin n ↦
    MvPolynomial.C ((Real.sqrt (L : ℝ))⁻¹) *
      ∑ i : Fin L, MvPolynomial.X (finProdFinEquiv (i, j))) p

private theorem eval_liftNormSumPoly {n L : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (zs : Fin L → Fin n → ℝ) :
    MvPolynomial.eval
        (fun a : Fin (L * n) ↦ zs (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2)
        (liftNormSumPoly L p) =
      MvPolynomial.eval (normSumMap L n zs) p := by
  unfold liftNormSumPoly
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p₁ p₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | mul_X p₁ j h₁ =>
    simp only [map_mul, h₁, MvPolynomial.aeval_X, MvPolynomial.eval_C, map_sum,
      MvPolynomial.eval_X, Equiv.symm_apply_apply, normSumMap_apply]

private theorem totalDegree_liftNormSumPoly_le {n L d : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (hp : p.totalDegree ≤ d) :
    (liftNormSumPoly L p).totalDegree ≤ d := by
  have hlin : ∀ j : Fin n, (MvPolynomial.C ((Real.sqrt (L : ℝ))⁻¹) *
      ∑ i : Fin L, MvPolynomial.X (R := ℝ) (finProdFinEquiv (i, j))).totalDegree ≤ 1 := by
    intro j
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    have hsum : ∀ (S : Finset (Fin L)),
        (∑ i ∈ S, MvPolynomial.X (R := ℝ) (finProdFinEquiv (i, j))).totalDegree ≤ 1 := fun S ↦ by
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact (MvPolynomial.totalDegree_add _ _).trans
          (max_le (by rw [MvPolynomial.totalDegree_X]) ih)
    exact hsum Finset.univ
  have hgeneral : ∀ q : MvPolynomial (Fin n) ℝ,
      (liftNormSumPoly L q).totalDegree ≤ q.totalDegree := by
    intro q
    unfold liftNormSumPoly
    conv_lhs => rw [MvPolynomial.as_sum q, map_sum]
    have hsum_deg : ∀ (S : Finset (Fin n →₀ ℕ)),
        (∑ s ∈ S, MvPolynomial.aeval (fun j : Fin n ↦
          MvPolynomial.C ((Real.sqrt (L : ℝ))⁻¹) *
            ∑ i : Fin L, MvPolynomial.X (R := ℝ) (finProdFinEquiv (i, j)))
            (MvPolynomial.monomial s (q.coeff s))).totalDegree ≤
          S.sup fun s ↦ s.sum fun _ e ↦ e := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | insert s S hs ih =>
        rw [Finset.sum_insert hs, Finset.sup_insert]
        refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (ih.trans (le_max_right _ _)))
        refine le_trans ?_ (le_max_left _ _)
        rw [MvPolynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
          MvPolynomial.smul_eq_C_mul, mul_one]
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C, zero_add, Finsupp.prod]
        have hprod : ∀ (A : Finset (Fin n)),
            (∏ j ∈ A, (MvPolynomial.C ((Real.sqrt (L : ℝ))⁻¹) *
              ∑ i : Fin L, MvPolynomial.X (R := ℝ) (finProdFinEquiv (i, j))) ^ s j).totalDegree ≤
              ∑ j ∈ A, s j := fun A ↦ by
          induction A using Finset.induction_on with
          | empty => simp
          | insert j A hj ihA =>
            rw [Finset.prod_insert hj, Finset.sum_insert hj]
            refine (MvPolynomial.totalDegree_mul _ _).trans (add_le_add ?_ ihA)
            refine (MvPolynomial.totalDegree_pow _ _).trans ?_
            exact (Nat.mul_le_mul_left _ (hlin j)).trans (by simp)
        exact (hprod s.support).trans (le_of_eq rfl)
    exact (hsum_deg q.support).trans (by rw [MvPolynomial.totalDegree])
  exact (hgeneral p).trans hp

private theorem gaussL2Norm_liftNormSumPoly {n L : ℕ} (hL : 1 ≤ L) (p : MvPolynomial (Fin n) ℝ) :
    gaussL2Norm (liftNormSumPoly L p) = gaussL2Norm p := by
  rw [gaussL2Norm_eq_sqrt, gaussL2Norm_eq_sqrt]
  congr 1
  -- Bijection `(Fin L → Fin n → ℝ) ≃ (Fin (L * n) → ℝ)` preserves `stdGaussPi`.
  let unflat : (Fin (L * n) → ℝ) → (Fin L → Fin n → ℝ) :=
    fun z i j ↦ z (finProdFinEquiv (i, j))
  have hunflat_m : Measurable unflat :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
      measurable_pi_apply (finProdFinEquiv (i, j))
  have hunflat_map : (stdGaussPi (L * n)).map unflat =
      Measure.pi fun _ : Fin L ↦ stdGaussPi n := by
    refine (Measure.pi_eq fun S hS ↦ ?_).symm
    -- Show equality on pi-rectangles by checking on products of coordinate measurable sets!
    -- Even cleaner: prove the inverse `flat` maps `Measure.pi (fun _ ↦ stdGaussPi n)` to
    -- `stdGaussPi (L * n)` via `Measure.pi_eq`!
    let flat : (Fin L → Fin n → ℝ) → (Fin (L * n) → ℝ) :=
      fun zs a ↦ zs (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2
    have hflat_m : Measurable flat :=
      measurable_pi_iff.mpr fun a ↦
        (measurable_pi_apply (finProdFinEquiv.symm a).2).comp
          (measurable_pi_apply (finProdFinEquiv.symm a).1)
    have hflat_map : (Measure.pi fun _ : Fin L ↦ stdGaussPi n).map flat = stdGaussPi (L * n) := by
      refine (Measure.pi_eq fun s hs ↦ ?_).symm
      rw [Measure.map_apply hflat_m (MeasurableSet.univ_pi hs)]
      have hpre : flat ⁻¹' Set.univ.pi s =
          Set.univ.pi fun i : Fin L ↦ Set.univ.pi fun j : Fin n ↦ s (finProdFinEquiv (i, j)) := by
        ext zs
        simp only [Set.mem_preimage, Set.mem_univ_pi, flat]
        constructor
        · intro h i j; simpa using h (finProdFinEquiv (i, j))
        · intro h a
          have := h (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2
          rwa [Prod.mk.eta, Equiv.apply_symm_apply] at this
      rw [hpre, Measure.pi_pi]
      have hinner : ∀ i : Fin L,
          stdGaussPi n (Set.univ.pi fun j : Fin n ↦ s (finProdFinEquiv (i, j))) =
            ∏ j : Fin n, gaussianReal 0 1 (s (finProdFinEquiv (i, j))) := fun i ↦
        Measure.pi_pi _ _
      simp_rw [hinner]
      rw [← Fintype.prod_prod_type']
      exact Fintype.prod_equiv finProdFinEquiv _ (fun a ↦ gaussianReal 0 1 (s a)) (fun _ ↦ rfl)
    have hcomp_id : unflat ∘ flat = id := by
      ext zs i j; simp only [Function.comp_apply, id_eq, unflat, flat, Equiv.symm_apply_apply]
    have hpush : (stdGaussPi (L * n)).map unflat = Measure.pi fun _ : Fin L ↦ stdGaussPi n := by
      rw [← hflat_map, Measure.map_map hunflat_m hflat_m, hcomp_id, Measure.map_id]
    rw [hpush, Measure.pi_pi]
  have hcomp_norm : (stdGaussPi (L * n)).map (normSumMap L n ∘ unflat) = stdGaussPi n := by
    rw [← Measure.map_map (measurable_normSumMap L n) hunflat_m, hunflat_map]
    exact normalizedSumMeasure_stdGaussPi hL
  have heval_eq : ∀ z : Fin (L * n) → ℝ,
      MvPolynomial.eval z (liftNormSumPoly L p) =
        MvPolynomial.eval (normSumMap L n (unflat z)) p := fun z ↦ by
    have hrew := eval_liftNormSumPoly p (unflat z)
    have hz : (fun a : Fin (L * n) ↦
        unflat z (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2) = z := by
      ext a; simp only [unflat, Prod.mk.eta, Equiv.apply_symm_apply]
    rwa [hz] at hrew
  simp_rw [heval_eq]
  have hcont_sq : Continuous (fun y : Fin n → ℝ ↦ (MvPolynomial.eval y p) ^ 2) :=
    (continuous_pow 2).comp (MvPolynomial.continuous_eval p)
  have hint := integral_map (μ := stdGaussPi (L * n))
    ((measurable_normSumMap L n).comp hunflat_m).aemeasurable hcont_sq.aestronglyMeasurable
  rw [hcomp_norm] at hint
  exact hint.symm

/-- If `gaussL2Norm p = 0`, then `p` evaluates identically to `0` everywhere. -/
private theorem eval_eq_zero_of_gaussL2Norm_zero {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (h0 : gaussL2Norm p = 0) (x : Fin n → ℝ) : MvPolynomial.eval x p = 0 := by
  have hsq0 : gaussL2Norm p ^ 2 = 0 := by rw [h0]; norm_num
  rw [gaussL2Norm_sq_eq_sum_hermiteCoeff_sq] at hsq0
  rw [eval_eq_sum_hermiteCoeff p x]
  refine Finset.sum_eq_zero fun α hα ↦ ?_
  have hc0 : hermiteCoeff (fun z ↦ MvPolynomial.eval z p) α ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsq0 α hα
  rw [sq_eq_zero_iff.mp hc0, zero_mul]

/-- Scaling a nonzero polynomial `p` by `(gaussL2Norm p)⁻¹` normalizes `gaussL2Norm` to `1`. -/
private theorem gaussL2Norm_smul_inv {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (hpos : 0 < gaussL2Norm p) :
    gaussL2Norm ((gaussL2Norm p)⁻¹ • p) = 1 := by
  change Real.sqrt (∫ x, (MvPolynomial.eval x ((gaussL2Norm p)⁻¹ • p)) ^ 2 ∂stdGaussPi n) = 1
  have hfn : (fun x : Fin n → ℝ ↦ (MvPolynomial.eval x ((gaussL2Norm p)⁻¹ • p)) ^ 2) =
      fun x ↦ ((gaussL2Norm p)⁻¹ ^ 2) * (MvPolynomial.eval x p) ^ 2 := by
    ext x; simp [mul_pow]
  rw [hfn, integral_const_mul]
  have hsq : ∫ x, (MvPolynomial.eval x p) ^ 2 ∂stdGaussPi n = gaussL2Norm p ^ 2 :=
    (gaussL2Norm_sq p).symm
  rw [hsq, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hpos.ne'), Real.sqrt_one]

/-- Combined perturbation + anticoncentration lemma for a single arbitrary (not necessarily
normalized) degree-`≤ d` polynomial `p`: if `Y` is a normalized sum of `L` blocks and
`|Y_{i,j}| ≤ B`, `|Y_{i,j} - X_{i,j}| ≤ δ`, then `sign01(p(X)) ≠ sign01(p(Y))` implies
`|p_norm(Y)| ≤ τ := δ (L n)^{d/2} (12 B)^d`, whose Gaussian probability is
`≤ 500000 d τ^{1/d}`. -/
private theorem norm_poly_perturb_and_anti {n d L : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (hL : 1 ≤ L)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.totalDegree ≤ d)
    {B δ : ℝ} (hB : 1 < B) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    let τ : ℝ := δ * ((L * n : ℕ) : ℝ) ^ ((d : ℝ) / 2) * (12 * B) ^ d
    ∃ (p' : MvPolynomial (Fin n) ℝ),
      p'.totalDegree ≤ d ∧
      (∀ z : Fin n → ℝ, sign01 (MvPolynomial.eval z p') = sign01 (MvPolynomial.eval z p)) ∧
      (∀ (X_blk Y_blk : Fin L → Fin n → ℝ),
        (∀ i j, |Y_blk i j| ≤ B) → (∀ i j, |X_blk i j - Y_blk i j| ≤ δ) →
        |MvPolynomial.eval (normSumMap L n X_blk) p' -
          MvPolynomial.eval (normSumMap L n Y_blk) p'| ≤ τ) ∧
      (0 < δ → (stdGaussPi n).real {y | |MvPolynomial.eval y p'| ≤ τ} ≤
        6000000 * (d : ℝ) * δ ^ (1 / (d : ℝ)) * Real.sqrt ((n * L : ℕ) : ℝ) * B) := by
  intro τ
  have hτ_nn : 0 ≤ τ := by dsimp only [τ]; positivity
  by_cases h0 : gaussL2Norm p = 0
  · refine ⟨MvPolynomial.C (τ + 1), by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _,
      fun z ↦ ?_, fun _ _ _ _ ↦ by simp [hτ_nn], fun hδpos ↦ ?_⟩
    · rw [MvPolynomial.eval_C, eval_eq_zero_of_gaussL2Norm_zero p h0 z]
      simp [sign01_eq_decide, show (0 : ℝ) ≤ τ + 1 by linarith]
    · have hemp : {y : Fin n → ℝ | |MvPolynomial.eval y (MvPolynomial.C (τ + 1))| ≤ τ} = ∅ := by
        ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          MvPolynomial.eval_C,
          abs_of_pos (by linarith : 0 < τ + 1), not_le]; linarith
      rw [hemp, measureReal_empty]; positivity
  · have hpos : 0 < gaussL2Norm p := lt_of_le_of_ne (gaussL2Norm_nonneg p) (Ne.symm h0)
    let p' : MvPolynomial (Fin n) ℝ := (gaussL2Norm p)⁻¹ • p
    have hp'_deg : p'.totalDegree ≤ d := (MvPolynomial.totalDegree_smul_le _ _).trans hp
    have hp'_norm : gaussL2Norm p' = 1 := gaussL2Norm_smul_inv p hpos
    refine ⟨p', hp'_deg, fun z ↦ ?_, fun X_blk Y_blk hY hXY ↦ ?_, fun hδpos ↦ ?_⟩
    · have hinv : 0 < (gaussL2Norm p)⁻¹ := inv_pos.mpr hpos
      have hev : MvPolynomial.eval z p' = (gaussL2Norm p)⁻¹ * MvPolynomial.eval z p := by
        simp [p']
      rw [hev, sign01_eq_decide, sign01_eq_decide]
      have hiff : (0 ≤ (gaussL2Norm p)⁻¹ * MvPolynomial.eval z p) ↔ 0 ≤ MvPolynomial.eval z p :=
        mul_nonneg_iff_of_pos_left hinv
      simp [hiff]
    · let P : MvPolynomial (Fin (L * n)) ℝ := liftNormSumPoly L p'
      have hP_deg : P.totalDegree ≤ d := totalDegree_liftNormSumPoly_le p' hp'_deg
      have hP_norm : gaussL2Norm P = 1 := (gaussL2Norm_liftNormSumPoly hL p').trans hp'_norm
      let xFlat : Fin (L * n) → ℝ :=
        fun a ↦ X_blk (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2
      let yFlat : Fin (L * n) → ℝ :=
        fun a ↦ Y_blk (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2
      have hclose_flat := lem_close (Nat.mul_pos hL hn) P hP_deg hP_norm hB hδ0 hδ1
        (x := yFlat) (x' := xFlat)
        (fun a ↦ hY _ _) (fun a ↦ by rw [abs_sub_comm]; exact hXY _ _)
      rw [eval_liftNormSumPoly, eval_liftNormSumPoly, abs_sub_comm] at hclose_flat
      exact hclose_flat
    · have hτ_pos : 0 < τ := by
        have hLn : (0 : ℝ) < ((L * n : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hL hn
        dsimp only [τ]; positivity
      have hcw := lem_anti hd p' hp'_deg hp'_norm hτ_pos
      have hτ_rpow : τ ^ (1 / (d : ℝ)) =
          δ ^ (1 / (d : ℝ)) * Real.sqrt ((n * L : ℕ) : ℝ) * (12 * B) := by
        dsimp only [τ]
        have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
        have hLn_nn : (0 : ℝ) ≤ ((L * n : ℕ) : ℝ) := Nat.cast_nonneg _
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow hδ0 (by positivity),
          ← Real.rpow_mul hLn_nn,
          show ((d : ℝ) / 2) * (1 / (d : ℝ)) = 1 / 2 by field_simp [hd_pos.ne'],
          ← Real.sqrt_eq_rpow, Nat.mul_comm L n,
          ← Real.rpow_natCast (12 * B) d, ← Real.rpow_mul (by linarith),
          mul_one_div_cancel hd_pos.ne', Real.rpow_one]
      rw [hτ_rpow] at hcw
      refine hcw.trans_eq (by ring)

/-! ### 2. Formalization-Notes Counterexample for `discrete.tex:140-147` -/

/-- Explicit counterexample to the sign-insensitive step at `discrete.tex:140-147`:
for `k = 1` and `f(b) = !b`, the multilinear expansion `f(x) = 1 - x` has `c_{{0}} = -1 < 0`,
so a one-sided upper bound `P_S(X) ≤ Q_S(Y) + η` multiplies by `c_S = -1` to reverse direction
and cannot bound `𝔼[F(X)] - 𝔼[F̃(Y)]` from above. -/
theorem multilinear_negative_coeff_counterexample :
    ∃ (f : (Fin 1 → Bool) → Bool) (c0 c1 : ℝ),
      (∀ b : Fin 1 → Bool, boolToReal (f b) = c0 + c1 * boolToReal (b 0)) ∧
      c1 < 0 ∧
      ∃ (pX qY : ℝ), pX ≤ qY ∧ c0 + c1 * pX > c0 + c1 * qY := by
  refine ⟨fun b ↦ !b 0, 1, -1, fun b ↦ ?_, by norm_num, 0, 1, by norm_num, by norm_num⟩
  rcases Bool.eq_false_or_eq_true (b 0) with h | h <;> simp [h]

/-! ### 3. Discretization Lemma (`lem:discrete`) -/

/-- Tail probability of the bad coupling event
`¬ℰ = {∃ i j, |Y_{i,j}| > log(1/δ) + 2 ∨ |X_{i,j} - Y_{i,j}| > δ}` is at most `2 n L δ`. -/
private theorem bad_coupling_event_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n L : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (X_blk Y_blk : Ω → Fin L → Fin n → ℝ)
    (hYm : Measurable Y_blk)
    (hY_std : ∀ i j, μ.map (fun ω ↦ Y_blk ω i j) = gaussianReal 0 1)
    (hclose : ∀ i j, μ.real {ω | δ < |X_blk ω i j - Y_blk ω i j|} ≤ δ) :
    let B : ℝ := Real.log (1 / δ) + 2
    let Bad : Set Ω :=
      (⋃ i : Fin L, ⋃ j : Fin n, {ω | B < |Y_blk ω i j|}) ∪
      (⋃ i : Fin L, ⋃ j : Fin n, {ω | δ < |X_blk ω i j - Y_blk ω i j|})
    μ.real Bad ≤ 2 * (n : ℝ) * (L : ℝ) * δ := by
  intro B Bad
  have hB_ge2 : 2 ≤ B := by
    have hlog : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
    dsimp only [B]; linarith
  have hB_nn : 0 ≤ B := by linarith
  have htail_le : 2 * Real.exp (-(B ^ 2) / 2) ≤ δ := by
    have hsq : B ≤ B ^ 2 / 2 := by nlinarith
    have hexp2 : (4 : ℝ) ≤ Real.exp 2 := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) h2e 2
        _ = Real.exp 2 := by rw [sq, ← Real.exp_add]; ring_nf
    calc 2 * Real.exp (-(B ^ 2) / 2)
        ≤ 2 * Real.exp (-B) := by gcongr; linarith
      _ = 2 * (Real.exp (-2) * δ) := by
          dsimp only [B]
          rw [neg_add, Real.exp_add, mul_comm (Real.exp (-Real.log (1 / δ))),
            one_div, Real.log_inv, neg_neg, Real.exp_log hδ0]
      _ ≤ 2 * ((1 / 4 : ℝ) * δ) := by
          gcongr
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 2) (by norm_num)]
          linarith
      _ ≤ δ := by linarith
  have hY_tail : ∀ i j, μ.real {ω | B < |Y_blk ω i j|} ≤ δ := fun i j ↦ by
    have hm : Measurable (fun ω ↦ Y_blk ω i j) :=
      (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hYm)
    have hset_m : MeasurableSet {x : ℝ | B < |x|} :=
      (isOpen_lt continuous_const continuous_abs).measurableSet
    have heq : μ.real {ω | B < |Y_blk ω i j|} = (gaussianReal 0 1).real {x : ℝ | B < |x|} := by
      rw [measureReal_def, measureReal_def, ← hY_std i j, Measure.map_apply hm hset_m]
      rfl
    rw [heq]
    exact (gaussianReal_abs_gt_le hB_nn).trans htail_le
  have hBad_le : μ.real Bad ≤
      (∑ i : Fin L, ∑ j : Fin n, μ.real {ω | B < |Y_blk ω i j|}) +
      (∑ i : Fin L, ∑ j : Fin n, μ.real {ω | δ < |X_blk ω i j - Y_blk ω i j|}) := by
    refine (measureReal_union_le _ _).trans (add_le_add ?_ ?_)
    · exact (measureReal_iUnion_fintype_le _).trans
        (Finset.sum_le_sum fun i _ ↦ measureReal_iUnion_fintype_le _)
    · exact (measureReal_iUnion_fintype_le _).trans
        (Finset.sum_le_sum fun i _ ↦ measureReal_iUnion_fintype_le _)
  refine hBad_le.trans ?_
  have hsum1 : ∑ i : Fin L, ∑ j : Fin n, μ.real {ω | B < |Y_blk ω i j|} ≤
      (L : ℝ) * ((n : ℝ) * δ) := by
    calc ∑ i : Fin L, ∑ j : Fin n, μ.real {ω | B < |Y_blk ω i j|}
        ≤ ∑ _i : Fin L, ∑ _j : Fin n, δ :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hY_tail i j
      _ = (L : ℝ) * ((n : ℝ) * δ) := by simp
  have hsum2 : ∑ i : Fin L, ∑ j : Fin n, μ.real {ω | δ < |X_blk ω i j - Y_blk ω i j|} ≤
      (L : ℝ) * ((n : ℝ) * δ) := by
    calc ∑ i : Fin L, ∑ j : Fin n, μ.real {ω | δ < |X_blk ω i j - Y_blk ω i j|}
        ≤ ∑ _i : Fin L, ∑ _j : Fin n, δ :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hclose i j
      _ = (L : ℝ) * ((n : ℝ) * δ) := by simp
  linarith

private theorem bad_coupling_event_measurable {Ω : Type*} [MeasurableSpace Ω] {n L : ℕ}
    {δ : ℝ} (X_blk Y_blk : Ω → Fin L → Fin n → ℝ)
    (hXm : Measurable X_blk) (hYm : Measurable Y_blk) :
    let B : ℝ := Real.log (1 / δ) + 2
    MeasurableSet
      ((⋃ i : Fin L, ⋃ j : Fin n, {ω | B < |Y_blk ω i j|}) ∪
       (⋃ i : Fin L, ⋃ j : Fin n, {ω | δ < |X_blk ω i j - Y_blk ω i j|})) := by
  intro B
  refine (MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun j ↦ ?_).union
    (MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun j ↦ ?_)
  · have hm : Measurable (fun ω ↦ Y_blk ω i j) :=
      (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hYm)
    exact measurableSet_lt measurable_const (continuous_abs.measurable.comp hm)
  · have hm1 : Measurable (fun ω ↦ X_blk ω i j) :=
      (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hXm)
    have hm2 : Measurable (fun ω ↦ Y_blk ω i j) :=
      (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hYm)
    exact measurableSet_lt measurable_const (continuous_abs.measurable.comp (hm1.sub hm2))

/-- One-sided upper bound for `lem_discrete_two_k`. -/
private theorem lem_discrete_two_k_one_sided {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    {n k d L : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) {ε δ : ℝ}
    (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (X_blk Y_blk : Ω → Fin L → Fin n → ℝ)
    (hXm : Measurable X_blk) (hYm : Measurable Y_blk)
    (hY_std : ∀ i j, μ.map (fun ω ↦ Y_blk ω i j) = gaussianReal 0 1)
    (hclose : ∀ i j, μ.real {ω | δ < |X_blk ω i j - Y_blk ω i j|} ≤ δ)
    (hYfools : ∀ F ∈ funcOfPTFsFamily n (2 * k) d,
      |∫ ω, boolToReal (F (normSumMap L n (Y_blk ω))) ∂μ -
        ∫ y, boolToReal (F y) ∂stdGaussPi n| ≤ ε)
    (f : (Fin k → Bool) → Bool)
    (p : Fin k → MvPolynomial (Fin n) ℝ) (hp : ∀ i, (p i).totalDegree ≤ d) :
    ∫ ω, funcOfPTFsReal f p (normSumMap L n (X_blk ω)) ∂μ ≤
      (∫ y, funcOfPTFsReal f p y ∂stdGaussPi n) + ε +
        6000000 * (k : ℝ) * (d : ℝ) * δ ^ (1 / (d : ℝ)) *
          Real.sqrt ((n * L : ℕ) : ℝ) * (Real.log (1 / δ) + 2) +
        2 * (n : ℝ) * (L : ℝ) * δ := by
  classical
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  set B : ℝ := Real.log (1 / δ) + 2
  have hB1 : 1 < B := by dsimp only [B]; linarith
  -- Degenerate `n = 0`: `X = Y` identically!
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hXY : ∀ ω, normSumMap L 0 (X_blk ω) = normSumMap L 0 (Y_blk ω) := fun ω ↦ by
      ext r; exact r.elim0
    simp_rw [hXY]
    -- Lift `f, p` to `2 * k` PTFs (padding upper half with `0`).
    let q : Fin (2 * k) → MvPolynomial (Fin 0) ℝ := fun i ↦
      if hi : i.1 < k then p ⟨i.1, hi⟩ else 0
    let f2 : (Fin (2 * k) → Bool) → Bool := fun b ↦ f fun r ↦ b ⟨r.1, by omega⟩
    have hmem : funcOfPTFs f2 q ∈ funcOfPTFsFamily 0 (2 * k) d :=
      ⟨q, f2, fun i ↦ by
        dsimp only [q]
        split_ifs with hi
        · exact hp _
        · simp, rfl⟩
    have hf2_eq : ∀ z, funcOfPTFs f2 q z = funcOfPTFs f p z := fun z ↦ by
      simp_rw [funcOfPTFs_apply]; dsimp only [f2, q]
      congr 1; ext r; simp [r.isLt]
    have hfy := hYfools _ hmem
    simp_rw [hf2_eq] at hfy
    have h1 := (abs_le.mp hfy).2
    have hnn : 0 ≤ 6000000 * (k : ℝ) * (d : ℝ) * δ ^ (1 / (d : ℝ)) *
        Real.sqrt ((0 * L : ℕ) : ℝ) * B + 2 * (0 : ℝ) * (L : ℝ) * δ := by positivity
    simp_rw [funcOfPTFsReal_eq_boolToReal]
    linarith
  -- Degenerate `k = 0`: `F` is constant!
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hconst : ∀ z : Fin n → ℝ, funcOfPTFsReal f p z = boolToReal (f Fin.elim0) := fun z ↦ by
      rw [funcOfPTFsReal_eq_boolToReal, funcOfPTFs_apply]; congr 2; ext i; exact i.elim0
    simp_rw [hconst]
    rw [integral_const, integral_const, probReal_univ, probReal_univ, smul_eq_mul]
    have hnn : 0 ≤ ε + 6000000 * (0 : ℝ) * (d : ℝ) * δ ^ (1 / (d : ℝ)) *
        Real.sqrt ((n * L : ℕ) : ℝ) * B + 2 * (n : ℝ) * (L : ℝ) * δ := by positivity
    linarith
  -- Main case: `1 ≤ n` and `1 ≤ k`.
  set τ : ℝ := δ * ((L * n : ℕ) : ℝ) ^ ((d : ℝ) / 2) * (12 * B) ^ d
  have hτ_pos : 0 < τ := by
    have hLn : (0 : ℝ) < ((L * n : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hL hn_pos
    dsimp only [τ]; positivity
  -- Normalize each polynomial `p r` via `norm_poly_perturb_and_anti`.
  have hnorm_ex : ∀ r : Fin k, ∃ p' : MvPolynomial (Fin n) ℝ,
      p'.totalDegree ≤ d ∧
      (∀ z : Fin n → ℝ, sign01 (MvPolynomial.eval z p') = sign01 (MvPolynomial.eval z (p r))) ∧
      (∀ (X_b Y_b : Fin L → Fin n → ℝ),
        (∀ i j, |Y_b i j| ≤ B) → (∀ i j, |X_b i j - Y_b i j| ≤ δ) →
        |MvPolynomial.eval (normSumMap L n X_b) p' -
          MvPolynomial.eval (normSumMap L n Y_b) p'| ≤ τ) ∧
      (stdGaussPi n).real {y | |MvPolynomial.eval y p'| ≤ τ} ≤
        6000000 * (d : ℝ) * δ ^ (1 / (d : ℝ)) * Real.sqrt ((n * L : ℕ) : ℝ) * B := fun r ↦ by
    obtain ⟨p', h1, h2, h3, h4⟩ :=
      norm_poly_perturb_and_anti hn_pos hd hL (p r) (hp r) hB1 hδ0.le hδ1
    exact ⟨p', h1, h2, h3, h4 hδ0⟩
  choose p' hp'_deg hp'_sign hp'_pert hp'_anti using hnorm_ex
  -- Build the `2 * k` threshold polynomials `q` and upper-envelope Boolean function `f_up`.
  let q : Fin (2 * k) → MvPolynomial (Fin n) ℝ := fun i ↦
    if hi : i.1 < k then p' ⟨i.1, hi⟩ + MvPolynomial.C τ
    else -(p' ⟨i.1 - k, by omega⟩) + MvPolynomial.C τ
  have hq_deg : ∀ i : Fin (2 * k), (q i).totalDegree ≤ d := fun i ↦ by
    dsimp only [q]
    split_ifs with hi
    · exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hp'_deg _) (by simp))
    · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp))
      rw [MvPolynomial.totalDegree_neg]; exact hp'_deg _
  let f_up : (Fin (2 * k) → Bool) → Bool := fun b ↦
    decide (∃ r : Fin k, b ⟨r.1, by omega⟩ = true ∧ b ⟨k + r.1, by omega⟩ = true) ||
    f (fun r ↦ b ⟨r.1, by omega⟩)
  have hfup_mem : funcOfPTFs f_up q ∈ funcOfPTFsFamily n (2 * k) d := ⟨q, f_up, hq_deg, rfl⟩
  -- Pointwise behavior of `funcOfPTFs f_up q z`:
  have hfup_on_band : ∀ (z : Fin n → ℝ) (r : Fin k), |MvPolynomial.eval z (p' r)| ≤ τ →
      funcOfPTFs f_up q z = true := fun z r hr ↦ by
    simp_rw [funcOfPTFs_apply]
    dsimp only [f_up]
    rw [Bool.or_eq_true]
    left
    rw [decide_eq_true_iff]
    refine ⟨r, ?_, ?_⟩
    · have hq1 : q ⟨r.1, by omega⟩ = p' r + MvPolynomial.C τ := by
        dsimp only [q]; rw [dite_eq_left r.isLt]
      rw [hq1, map_add, MvPolynomial.eval_C, sign01_eq_true_iff]
      linarith [(abs_le.mp hr).1]
    · have hq2 : q ⟨k + r.1, by omega⟩ = -(p' r) + MvPolynomial.C τ := by
        dsimp only [q]
        rw [dite_eq_right (by omega : ¬(k + r.1 < k))]
        congr 2; ext; simp
      rw [hq2, map_add, map_neg, MvPolynomial.eval_C, sign01_eq_true_iff]
      linarith [(abs_le.mp hr).2]
  have hfup_off_band : ∀ (z : Fin n → ℝ), (∀ r : Fin k, τ < |MvPolynomial.eval z (p' r)|) →
      funcOfPTFs f_up q z = funcOfPTFs f p z := fun z hz ↦ by
    simp_rw [funcOfPTFs_apply]
    dsimp only [f_up]
    have hno : ¬∃ r : Fin k,
        sign01 (MvPolynomial.eval z (q ⟨r.1, by omega⟩)) = true ∧
        sign01 (MvPolynomial.eval z (q ⟨k + r.1, by omega⟩)) = true := by
      rintro ⟨r, h1, h2⟩
      have hq1 : q ⟨r.1, by omega⟩ = p' r + MvPolynomial.C τ := by
        dsimp only [q]; rw [dite_eq_left r.isLt]
      have hq2 : q ⟨k + r.1, by omega⟩ = -(p' r) + MvPolynomial.C τ := by
        dsimp only [q]; rw [dite_eq_right (by omega : ¬(k + r.1 < k))]; congr 2; ext; simp
      rw [hq1, map_add, MvPolynomial.eval_C, sign01_eq_true_iff] at h1
      rw [hq2, map_add, map_neg, MvPolynomial.eval_C, sign01_eq_true_iff] at h2
      have habs : |MvPolynomial.eval z (p' r)| ≤ τ := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith [hz r]
    rw [decide_eq_false hno, Bool.false_or]
    congr 1; ext r
    have hq1 : q ⟨r.1, by omega⟩ = p' r + MvPolynomial.C τ := by
      dsimp only [q]; rw [dite_eq_left r.isLt]
    rw [hq1, map_add, MvPolynomial.eval_C, ← hp'_sign r z]
    rcases lt_or_ge (MvPolynomial.eval z (p' r)) 0 with hneg | hnn
    · have hlt : MvPolynomial.eval z (p' r) + τ < 0 := by
        have := hz r; rw [abs_of_neg hneg] at this; linarith
      rw [(sign01_eq_false_iff _).mpr hlt, (sign01_eq_false_iff _).mpr hneg]
    · have hge : 0 ≤ MvPolynomial.eval z (p' r) + τ := by linarith
      rw [(sign01_eq_true_iff _).mpr hge, (sign01_eq_true_iff _).mpr hnn]
  -- Step 1: Compare `F(X)` with `F_up(Y)` via the coupling event `Bad`.
  let Bad : Set Ω :=
    (⋃ i : Fin L, ⋃ j : Fin n, {ω | B < |Y_blk ω i j|}) ∪
    (⋃ i : Fin L, ⋃ j : Fin n, {ω | δ < |X_blk ω i j - Y_blk ω i j|})
  have hBad_m : MeasurableSet Bad := bad_coupling_event_measurable X_blk Y_blk hXm hYm
  have hBad_prob : μ.real Bad ≤ 2 * (n : ℝ) * (L : ℝ) * δ :=
    bad_coupling_event_le hδ0 hδ1 X_blk Y_blk hYm hY_std hclose
  have hpt_XY : ∀ ω : Ω,
      funcOfPTFsReal f p (normSumMap L n (X_blk ω)) ≤
        funcOfPTFsReal f_up q (normSumMap L n (Y_blk ω)) + Bad.indicator (fun _ ↦ (1 : ℝ)) ω := by
    intro ω
    by_cases hω : ω ∈ Bad
    · rw [Set.indicator_of_mem hω]
      linarith [funcOfPTFsReal_le_one f p (normSumMap L n (X_blk ω)),
        funcOfPTFsReal_nonneg f_up q (normSumMap L n (Y_blk ω))]
    · rw [Set.indicator_of_notMem hω, add_zero]
      have hY_bd : ∀ i j, |Y_blk ω i j| ≤ B := fun i j ↦ by
        by_contra hgt
        exact hω (Or.inl (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, not_le.mp hgt⟩⟩))
      have hXY_bd : ∀ i j, |X_blk ω i j - Y_blk ω i j| ≤ δ := fun i j ↦ by
        by_contra hgt
        exact hω (Or.inr (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, not_le.mp hgt⟩⟩))
      by_cases hband : ∃ r : Fin k, |MvPolynomial.eval (normSumMap L n (Y_blk ω)) (p' r)| ≤ τ
      · rcases hband with ⟨r, hr⟩
        simp_rw [funcOfPTFsReal_eq_boolToReal]
        rw [hfup_on_band _ r hr, boolToReal_true]
        exact boolToReal_le_one _
      · push Not at hband
        have hsame : funcOfPTFs f p (normSumMap L n (X_blk ω)) =
            funcOfPTFs f p (normSumMap L n (Y_blk ω)) := by
          simp_rw [funcOfPTFs_apply]
          congr 1; ext r
          rw [← hp'_sign r _, ← hp'_sign r _]
          have hper := hp'_pert r (X_blk ω) (Y_blk ω) hY_bd hXY_bd
          have hfar := hband r
          rcases lt_or_ge (MvPolynomial.eval (normSumMap L n (Y_blk ω)) (p' r)) 0 with hneg | hnn
          · rw [abs_of_neg hneg] at hfar
            have hXneg : MvPolynomial.eval (normSumMap L n (X_blk ω)) (p' r) < 0 := by
              linarith [(abs_le.mp hper).2]
            rw [(sign01_eq_false_iff _).mpr hXneg, (sign01_eq_false_iff _).mpr hneg]
          · rw [abs_of_nonneg hnn] at hfar
            have hXnn : 0 ≤ MvPolynomial.eval (normSumMap L n (X_blk ω)) (p' r) := by
              linarith [(abs_le.mp hper).1]
            rw [(sign01_eq_true_iff _).mpr hXnn, (sign01_eq_true_iff _).mpr hnn]
        simp_rw [funcOfPTFsReal_eq_boolToReal]
        rw [hsame, hfup_off_band _ hband]
  have hint_FX : Integrable (fun ω ↦ funcOfPTFsReal f p (normSumMap L n (X_blk ω))) μ :=
    Integrable.of_bound
      ((measurable_funcOfPTFsReal f p).comp
        ((measurable_normSumMap L n).comp hXm)).aestronglyMeasurable
      1 (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (funcOfPTFsReal_nonneg _ _ _)]
        exact funcOfPTFsReal_le_one _ _ _)
  have hint_FupY : Integrable (fun ω ↦ funcOfPTFsReal f_up q (normSumMap L n (Y_blk ω))) μ :=
    Integrable.of_bound
      ((measurable_funcOfPTFsReal f_up q).comp
        ((measurable_normSumMap L n).comp hYm)).aestronglyMeasurable
      1 (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (funcOfPTFsReal_nonneg _ _ _)]
        exact funcOfPTFsReal_le_one _ _ _)
  have hstep1 : ∫ ω, funcOfPTFsReal f p (normSumMap L n (X_blk ω)) ∂μ ≤
      (∫ ω, funcOfPTFsReal f_up q (normSumMap L n (Y_blk ω)) ∂μ) + 2 * (n : ℝ) * (L : ℝ) * δ := by
    calc ∫ ω, funcOfPTFsReal f p (normSumMap L n (X_blk ω)) ∂μ
        ≤ ∫ ω, (funcOfPTFsReal f_up q (normSumMap L n (Y_blk ω)) +
            Bad.indicator (fun _ ↦ (1 : ℝ)) ω) ∂μ :=
          integral_mono hint_FX (hint_FupY.add ((integrable_const _).indicator hBad_m)) hpt_XY
      _ = (∫ ω, funcOfPTFsReal f_up q (normSumMap L n (Y_blk ω)) ∂μ) + μ.real Bad := by
          rw [integral_add hint_FupY ((integrable_const _).indicator hBad_m),
            integral_indicator_const _ hBad_m, smul_eq_mul, mul_one]
      _ ≤ (∫ ω, funcOfPTFsReal f_up q (normSumMap L n (Y_blk ω)) ∂μ) +
            2 * (n : ℝ) * (L : ℝ) * δ := by linarith
  -- Step 2: `Y` fools `F_up` to within `ε`.
  have hstep2 : ∫ ω, funcOfPTFsReal f_up q (normSumMap L n (Y_blk ω)) ∂μ ≤
      (∫ y, funcOfPTFsReal f_up q y ∂stdGaussPi n) + ε := by
    have h := (abs_le.mp (hYfools _ hfup_mem)).2
    simp_rw [funcOfPTFsReal_eq_boolToReal]
    linarith
  -- Step 3: Compare `F_up(y)` with `F(y)` over `stdGaussPi n` via `hp'_anti`!
  let Band : Set (Fin n → ℝ) := ⋃ r : Fin k, {y | |MvPolynomial.eval y (p' r)| ≤ τ}
  have hBand_m : MeasurableSet Band :=
    MeasurableSet.iUnion fun r ↦
      (isClosed_le (MvPolynomial.continuous_eval (p' r)).abs continuous_const).measurableSet
  have hpt_y : ∀ y : Fin n → ℝ,
      funcOfPTFsReal f_up q y ≤
        funcOfPTFsReal f p y + Band.indicator (fun _ ↦ (1 : ℝ)) y := fun y ↦ by
    by_cases hy : y ∈ Band
    · rw [Set.indicator_of_mem hy]
      linarith [funcOfPTFsReal_le_one f_up q y, funcOfPTFsReal_nonneg f p y]
    · rw [Set.indicator_of_notMem hy, add_zero]
      have hfar : ∀ r : Fin k, τ < |MvPolynomial.eval y (p' r)| := fun r ↦ by
        by_contra hle; exact hy (Set.mem_iUnion.mpr ⟨r, not_lt.mp hle⟩)
      simp_rw [funcOfPTFsReal_eq_boolToReal]; rw [hfup_off_band y hfar]
  have hstep3 : ∫ y, funcOfPTFsReal f_up q y ∂stdGaussPi n ≤
      (∫ y, funcOfPTFsReal f p y ∂stdGaussPi n) +
        6000000 * (k : ℝ) * (d : ℝ) * δ ^ (1 / (d : ℝ)) * Real.sqrt ((n * L : ℕ) : ℝ) * B := by
    calc ∫ y, funcOfPTFsReal f_up q y ∂stdGaussPi n
        ≤ ∫ y, (funcOfPTFsReal f p y + Band.indicator (fun _ ↦ (1 : ℝ)) y) ∂stdGaussPi n :=
          integral_mono (integrable_funcOfPTFsReal _ _ _)
            ((integrable_funcOfPTFsReal _ _ _).add ((integrable_const _).indicator hBand_m)) hpt_y
      _ = (∫ y, funcOfPTFsReal f p y ∂stdGaussPi n) + (stdGaussPi n).real Band := by
          rw [integral_add (integrable_funcOfPTFsReal _ _ _)
            ((integrable_const _).indicator hBand_m),
            integral_indicator_const _ hBand_m, smul_eq_mul, mul_one]
      _ ≤ (∫ y, funcOfPTFsReal f p y ∂stdGaussPi n) +
            ∑ r : Fin k, (stdGaussPi n).real {y | |MvPolynomial.eval y (p' r)| ≤ τ} := by
          gcongr; exact measureReal_iUnion_fintype_le _
      _ ≤ (∫ y, funcOfPTFsReal f p y ∂stdGaussPi n) +
            ∑ _r : Fin k, (6000000 * (d : ℝ) * δ ^ (1 / (d : ℝ)) *
              Real.sqrt ((n * L : ℕ) : ℝ) * B) := by
          gcongr with r _; exact hp'_anti r
      _ = (∫ y, funcOfPTFsReal f p y ∂stdGaussPi n) +
            6000000 * (k : ℝ) * (d : ℝ) * δ ^ (1 / (d : ℝ)) * Real.sqrt ((n * L : ℕ) : ℝ) * B := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  linarith

/-- Sharper `2^{2k}`-free version of **Lemma 4.1** (`lem:discrete`, `discrete.tex:7-48`):
assuming `Y = L⁻¹/² ∑ Y_i` `ε`-fools functions of `2k` degree-`≤ d` PTFs (giving exact `1 · ε`
and zero `2^{2k}` blowup), any `X = L⁻¹/² ∑ X_i` with `Pr[|X_{i,j} - Y_{i,j}| > δ] ≤ δ`
fools every function of `k` degree-`≤ d` PTFs to within
`ε + 6000000 · k · d · δ^{1/d} · √(nL) · (log(1/δ) + 2) + 2 n L δ`. -/
theorem lem_discrete_two_k {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    {n k d L : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) {ε δ : ℝ}
    (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (X_blk Y_blk : Ω → Fin L → Fin n → ℝ)
    (hXm : Measurable X_blk) (hYm : Measurable Y_blk)
    (hY_std : ∀ i j, μ.map (fun ω ↦ Y_blk ω i j) = gaussianReal 0 1)
    (hclose : ∀ i j, μ.real {ω | δ < |X_blk ω i j - Y_blk ω i j|} ≤ δ)
    (hYfools : ∀ F ∈ funcOfPTFsFamily n (2 * k) d,
      |∫ ω, boolToReal (F (normSumMap L n (Y_blk ω))) ∂μ -
        ∫ y, boolToReal (F y) ∂stdGaussPi n| ≤ ε) :
    ∀ F ∈ funcOfPTFsFamily n k d,
      |∫ ω, boolToReal (F (normSumMap L n (X_blk ω))) ∂μ -
        ∫ y, boolToReal (F y) ∂stdGaussPi n| ≤
        ε + 6000000 * (k : ℝ) * (d : ℝ) * δ ^ (1 / (d : ℝ)) *
          Real.sqrt ((n * L : ℕ) : ℝ) * (Real.log (1 / δ) + 2) +
          2 * (n : ℝ) * (L : ℝ) * δ := by
  rintro F ⟨p, f, hp, rfl⟩
  have h1 := lem_discrete_two_k_one_sided hd hL hε0 hδ0 hδ1 X_blk Y_blk hXm hYm hY_std hclose
    hYfools f p hp
  have h2 := lem_discrete_two_k_one_sided hd hL hε0 hδ0 hδ1 X_blk Y_blk hXm hYm hY_std hclose
    hYfools (fun b ↦ !f b) p hp
  have hnot_X : ∫ ω, funcOfPTFsReal (fun b ↦ !f b) p (normSumMap L n (X_blk ω)) ∂μ =
      1 - ∫ ω, funcOfPTFsReal f p (normSumMap L n (X_blk ω)) ∂μ := by
    have hfn : (fun ω ↦ funcOfPTFsReal (fun b ↦ !f b) p (normSumMap L n (X_blk ω))) =
        fun ω ↦ 1 - funcOfPTFsReal f p (normSumMap L n (X_blk ω)) := by
      ext ω; exact boolToReal_not _
    have hint : Integrable (fun ω ↦ funcOfPTFsReal f p (normSumMap L n (X_blk ω))) μ :=
      Integrable.of_bound
        ((measurable_funcOfPTFsReal f p).comp
          ((measurable_normSumMap L n).comp hXm)).aestronglyMeasurable
        1 (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (funcOfPTFsReal_nonneg _ _ _)]
          exact funcOfPTFsReal_le_one _ _ _)
    rw [hfn, integral_sub (integrable_const _) hint, integral_const, probReal_univ, smul_eq_mul,
      one_mul]
  have hnot_y : ∫ y, funcOfPTFsReal (fun b ↦ !f b) p y ∂stdGaussPi n =
      1 - ∫ y, funcOfPTFsReal f p y ∂stdGaussPi n := by
    have hfn : funcOfPTFsReal (fun b ↦ !f b) p = fun y ↦ 1 - funcOfPTFsReal f p y := by
      ext y; exact boolToReal_not _
    rw [hfn, integral_sub (integrable_const _) (integrable_funcOfPTFsReal _ _ _),
      integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [hnot_X, hnot_y] at h2
  simp_rw [funcOfPTFsReal_eq_boolToReal] at h1 h2
  rw [abs_le]; constructor <;> linarith

/-- **Lemma 4.1** (`lem:discrete`, `discrete.tex:7-48`) under the exact `k`-PTF fooling
hypothesis of `discrete.tex:20-31`, proved directly without `2^{2k}` blowup:
`|𝔼[F(X)] - 𝔼[F(y)]| ≤ (k + 1) ε + 6000000 k d δ^{1/d} √(nL) (log(1/δ) + 2) + 2 n L δ`. -/
theorem lem_discrete {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    {n k d L : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) {ε δ : ℝ}
    (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (X_blk Y_blk : Ω → Fin L → Fin n → ℝ)
    (hXm : Measurable X_blk) (hYm : Measurable Y_blk)
    (hY_std : ∀ i j, μ.map (fun ω ↦ Y_blk ω i j) = gaussianReal 0 1)
    (hclose : ∀ i j, μ.real {ω | δ < |X_blk ω i j - Y_blk ω i j|} ≤ δ)
    (hYfools : ∀ F ∈ funcOfPTFsFamily n k d,
      |∫ ω, boolToReal (F (normSumMap L n (Y_blk ω))) ∂μ -
        ∫ y, boolToReal (F y) ∂stdGaussPi n| ≤ ε) :
    ∀ F ∈ funcOfPTFsFamily n k d,
      |∫ ω, boolToReal (F (normSumMap L n (X_blk ω))) ∂μ -
        ∫ y, boolToReal (F y) ∂stdGaussPi n| ≤
        ((k : ℝ) + 1) * ε + 6000000 * (k : ℝ) * (d : ℝ) * δ ^ (1 / (d : ℝ)) *
          Real.sqrt ((n * L : ℕ) : ℝ) * (Real.log (1 / δ) + 2) +
          2 * (n : ℝ) * (L : ℝ) * δ := by
  classical
  rintro F ⟨p, f, hp, rfl⟩
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  set B : ℝ := Real.log (1 / δ) + 2
  have hB1 : 1 < B := by dsimp only [B]; linarith
  -- Degenerate `n = 0`: `X = Y` identically.
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hXY : ∀ ω, normSumMap L 0 (X_blk ω) = normSumMap L 0 (Y_blk ω) := fun ω ↦ by
      ext r; exact r.elim0
    simp_rw [hXY]
    have hfy := hYfools _ ⟨p, f, hp, rfl⟩
    refine hfy.trans ?_
    have hnn : 0 ≤ (k : ℝ) * ε + 6000000 * (k : ℝ) * (d : ℝ) * δ ^ (1 / (d : ℝ)) *
        Real.sqrt ((0 * L : ℕ) : ℝ) * B + 2 * (0 : ℝ) * (L : ℝ) * δ := by positivity
    linarith
  -- Case `k = 0`: `F` is constant.
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hconst : ∀ z : Fin n → ℝ, boolToReal (funcOfPTFs f p z) = boolToReal (f Fin.elim0) :=
      fun z ↦ by simp_rw [funcOfPTFs_apply]; congr 2; ext i; exact i.elim0
    simp_rw [hconst]
    rw [integral_const, integral_const, probReal_univ, probReal_univ, smul_eq_mul,
      sub_self, abs_zero]
    positivity
  -- Set up normalized polynomials `p'` and bad coupling set `Bad`.
  set τ : ℝ := δ * ((L * n : ℕ) : ℝ) ^ ((d : ℝ) / 2) * (12 * B) ^ d
  have hτ_pos : 0 < τ := by
    have hLn : (0 : ℝ) < ((L * n : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hL hn_pos
    dsimp only [τ]; positivity
  have hnorm_ex : ∀ r : Fin k, ∃ p' : MvPolynomial (Fin n) ℝ,
      p'.totalDegree ≤ d ∧
      (∀ z : Fin n → ℝ, sign01 (MvPolynomial.eval z p') = sign01 (MvPolynomial.eval z (p r))) ∧
      (∀ (X_b Y_b : Fin L → Fin n → ℝ),
        (∀ i j, |Y_b i j| ≤ B) → (∀ i j, |X_b i j - Y_b i j| ≤ δ) →
        |MvPolynomial.eval (normSumMap L n X_b) p' -
          MvPolynomial.eval (normSumMap L n Y_b) p'| ≤ τ) ∧
      (stdGaussPi n).real {y | |MvPolynomial.eval y p'| ≤ τ} ≤
        6000000 * (d : ℝ) * δ ^ (1 / (d : ℝ)) * Real.sqrt ((n * L : ℕ) : ℝ) * B := fun r ↦ by
    obtain ⟨p', h1, h2, h3, h4⟩ :=
      norm_poly_perturb_and_anti hn_pos hd hL (p r) (hp r) hB1 hδ0.le hδ1
    exact ⟨p', h1, h2, h3, h4 hδ0⟩
  choose p' hp'_deg hp'_sign hp'_pert hp'_anti using hnorm_ex
  let Bad : Set Ω :=
    (⋃ i : Fin L, ⋃ j : Fin n, {ω | B < |Y_blk ω i j|}) ∪
    (⋃ i : Fin L, ⋃ j : Fin n, {ω | δ < |X_blk ω i j - Y_blk ω i j|})
  have hBad_m : MeasurableSet Bad := bad_coupling_event_measurable X_blk Y_blk hXm hYm
  have hBad_prob : μ.real Bad ≤ 2 * (n : ℝ) * (L : ℝ) * δ :=
    bad_coupling_event_le hδ0 hδ1 X_blk Y_blk hYm hY_std hclose
  -- Case `k = 1`: direct 1-PTF shifted threshold bound (even gives `1 * ε`!).
  by_cases hk1 : k = 1
  · subst hk1
    have hone_sided : ∀ (g : (Fin 1 → Bool) → Bool),
        ∫ ω, boolToReal (funcOfPTFs g p (normSumMap L n (X_blk ω))) ∂μ ≤
          (∫ y, boolToReal (funcOfPTFs g p y) ∂stdGaussPi n) + ε +
            6000000 * (d : ℝ) * δ ^ (1 / (d : ℝ)) * Real.sqrt ((n * L : ℕ) : ℝ) * B +
            2 * (n : ℝ) * (L : ℝ) * δ := by
      intro g
      have harg_eq : ∀ b : Fin 1 → Bool, b = fun _ ↦ b 0 := fun b ↦ funext fun i ↦ by
        rw [Fin.eq_zero i]
      cases hgf : g (fun _ ↦ false) <;> cases hgt : g (fun _ ↦ true)
      · -- Constant `false`
        have hc : ∀ z, boolToReal (funcOfPTFs g p z) = 0 := fun z ↦ by
          simp_rw [funcOfPTFs_apply]
          rw [harg_eq (fun i ↦ sign01 (MvPolynomial.eval z (p i)))]
          cases sign01 (MvPolynomial.eval z (p 0)) <;> simp [hgf, hgt]
        simp_rw [hc]; rw [integral_zero, integral_zero]; positivity
      · -- `g b = b 0` (`sign01 (p' 0 z)`)
        let q1 : Fin 1 → MvPolynomial (Fin n) ℝ := fun _ ↦ p' 0 + MvPolynomial.C τ
        let f1 : (Fin 1 → Bool) → Bool := fun b ↦ b 0
        have hq1_mem : funcOfPTFs f1 q1 ∈ funcOfPTFsFamily n 1 d :=
          ⟨q1, f1, fun _ ↦ (MvPolynomial.totalDegree_add _ _).trans (max_le (hp'_deg 0) (by simp)),
            rfl⟩
        have hg_eq : ∀ z, funcOfPTFs g p z = sign01 (MvPolynomial.eval z (p' 0)) := fun z ↦ by
          simp_rw [funcOfPTFs_apply]
          rw [harg_eq (fun i ↦ sign01 (MvPolynomial.eval z (p i))), ← hp'_sign 0 z]
          cases sign01 (MvPolynomial.eval z (p' 0)) <;> simp [hgf, hgt]
        have hpt_XY : ∀ ω, boolToReal (funcOfPTFs g p (normSumMap L n (X_blk ω))) ≤
            boolToReal (funcOfPTFs f1 q1 (normSumMap L n (Y_blk ω))) +
              Bad.indicator (fun _ ↦ (1 : ℝ)) ω := fun ω ↦ by
          by_cases hω : ω ∈ Bad
          · rw [Set.indicator_of_mem hω]
            linarith [boolToReal_le_one (funcOfPTFs g p (normSumMap L n (X_blk ω))),
              boolToReal_nonneg (funcOfPTFs f1 q1 (normSumMap L n (Y_blk ω)))]
          · rw [Set.indicator_of_notMem hω, add_zero, hg_eq]
            have hY_bd : ∀ i j, |Y_blk ω i j| ≤ B := fun i j ↦ by
              by_contra hgt'; exact hω (Or.inl (Set.mem_iUnion.mpr
                ⟨i, Set.mem_iUnion.mpr ⟨j, not_le.mp hgt'⟩⟩))
            have hXY_bd : ∀ i j, |X_blk ω i j - Y_blk ω i j| ≤ δ := fun i j ↦ by
              by_contra hgt'; exact hω (Or.inr (Set.mem_iUnion.mpr
                ⟨i, Set.mem_iUnion.mpr ⟨j, not_le.mp hgt'⟩⟩))
            have hper := hp'_pert 0 (X_blk ω) (Y_blk ω) hY_bd hXY_bd
            by_cases hX : 0 ≤ MvPolynomial.eval (normSumMap L n (X_blk ω)) (p' 0)
            · have hY : 0 ≤ MvPolynomial.eval (normSumMap L n (Y_blk ω)) (p' 0) + τ := by
                linarith [(abs_le.mp hper).2]
              have hq1_t : funcOfPTFs f1 q1 (normSumMap L n (Y_blk ω)) = true := by
                simp_rw [funcOfPTFs_apply]; dsimp only [f1, q1]
                rw [map_add, MvPolynomial.eval_C, sign01_eq_true_iff]; exact hY
              rw [hq1_t, boolToReal_true]; exact boolToReal_le_one _
            · rw [(sign01_eq_false_iff _).mpr (not_le.mp hX), boolToReal_false]
              exact boolToReal_nonneg _
        have hintX :
            Integrable (fun ω ↦ boolToReal (funcOfPTFs g p (normSumMap L n (X_blk ω)))) μ :=
          Integrable.of_bound
            ((measurable_funcOfPTFsReal g p).comp
              ((measurable_normSumMap L n).comp hXm)).aestronglyMeasurable
            1 (Eventually.of_forall fun _ ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (boolToReal_nonneg _)]
              exact boolToReal_le_one _)
        have hintQ :
            Integrable (fun ω ↦ boolToReal (funcOfPTFs f1 q1 (normSumMap L n (Y_blk ω)))) μ :=
          Integrable.of_bound
            ((measurable_funcOfPTFsReal f1 q1).comp
              ((measurable_normSumMap L n).comp hYm)).aestronglyMeasurable
            1 (Eventually.of_forall fun _ ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (boolToReal_nonneg _)]
              exact boolToReal_le_one _)
        have h1 : ∫ ω, boolToReal (funcOfPTFs g p (normSumMap L n (X_blk ω))) ∂μ ≤
            (∫ ω, boolToReal (funcOfPTFs f1 q1 (normSumMap L n (Y_blk ω))) ∂μ) +
              2 * (n : ℝ) * (L : ℝ) * δ := by
          calc ∫ ω, boolToReal (funcOfPTFs g p (normSumMap L n (X_blk ω))) ∂μ
              ≤ ∫ ω, (boolToReal (funcOfPTFs f1 q1 (normSumMap L n (Y_blk ω))) +
                  Bad.indicator (fun _ ↦ (1 : ℝ)) ω) ∂μ :=
                integral_mono hintX (hintQ.add ((integrable_const _).indicator hBad_m)) hpt_XY
            _ = (∫ ω, boolToReal (funcOfPTFs f1 q1 (normSumMap L n (Y_blk ω))) ∂μ) +
              μ.real Bad := by
                rw [integral_add hintQ ((integrable_const _).indicator hBad_m),
                  integral_indicator_const _ hBad_m, smul_eq_mul, mul_one]
            _ ≤ _ := by linarith
        have h2 : ∫ ω, boolToReal (funcOfPTFs f1 q1 (normSumMap L n (Y_blk ω))) ∂μ ≤
            (∫ y, boolToReal (funcOfPTFs f1 q1 y) ∂stdGaussPi n) + ε := by
          linarith [(abs_le.mp (hYfools _ hq1_mem)).2]
        let S0 : Set (Fin n → ℝ) := {y | |MvPolynomial.eval y (p' 0)| ≤ τ}
        have hS0_m : MeasurableSet S0 :=
          (isClosed_le (MvPolynomial.continuous_eval (p' 0)).abs continuous_const).measurableSet
        have hpt_y : ∀ y, boolToReal (funcOfPTFs f1 q1 y) ≤
            boolToReal (funcOfPTFs g p y) + S0.indicator (fun _ ↦ (1 : ℝ)) y := fun y ↦ by
          by_cases hy : y ∈ S0
          · rw [Set.indicator_of_mem hy]; linarith [boolToReal_le_one (funcOfPTFs f1 q1 y),
              boolToReal_nonneg (funcOfPTFs g p y)]
          · rw [Set.indicator_of_notMem hy, add_zero, hg_eq]
            have hfar : τ < |MvPolynomial.eval y (p' 0)| := not_le.mp hy
            simp_rw [funcOfPTFs_apply]; dsimp only [f1, q1]
            rw [map_add, MvPolynomial.eval_C]
            rcases lt_or_ge (MvPolynomial.eval y (p' 0)) 0 with hneg | hnn
            · rw [abs_of_neg hneg] at hfar
              rw [(sign01_eq_false_iff _).mpr (by linarith), (sign01_eq_false_iff _).mpr hneg]
            · rw [(sign01_eq_true_iff _).mpr (by linarith), (sign01_eq_true_iff _).mpr hnn]
        have h3 : ∫ y, boolToReal (funcOfPTFs f1 q1 y) ∂stdGaussPi n ≤
            (∫ y, boolToReal (funcOfPTFs g p y) ∂stdGaussPi n) + (stdGaussPi n).real S0 := by
          calc ∫ y, boolToReal (funcOfPTFs f1 q1 y) ∂stdGaussPi n
              ≤ ∫ y, (boolToReal (funcOfPTFs g p y) + S0.indicator (fun _ ↦ (1 : ℝ)) y)
                  ∂stdGaussPi n :=
                integral_mono (integrable_funcOfPTFsReal _ _ _)
                  ((integrable_funcOfPTFsReal _ _ _).add
                    ((integrable_const _).indicator hS0_m)) hpt_y
            _ = _ := by
                rw [integral_add
                  (show Integrable (fun y ↦ boolToReal (funcOfPTFs g p y)) (stdGaussPi n) from
                    integrable_funcOfPTFsReal (stdGaussPi n) g p)
                  ((integrable_const _).indicator hS0_m),
                  integral_indicator_const _ hS0_m, smul_eq_mul, mul_one]
        linarith [hp'_anti 0]
      · -- `g b = !(b 0)` (`!(sign01 (p' 0 z))`)
        let q1 : Fin 1 → MvPolynomial (Fin n) ℝ := fun _ ↦ -(p' 0) + MvPolynomial.C τ
        let f1 : (Fin 1 → Bool) → Bool := fun b ↦ b 0
        have hq1_mem : funcOfPTFs f1 q1 ∈ funcOfPTFsFamily n 1 d :=
          ⟨q1, f1, fun _ ↦ (MvPolynomial.totalDegree_add _ _).trans (max_le
            (by rw [MvPolynomial.totalDegree_neg]; exact hp'_deg 0) (by simp)), rfl⟩
        have hg_eq : ∀ z, funcOfPTFs g p z = !(sign01 (MvPolynomial.eval z (p' 0))) := fun z ↦ by
          simp_rw [funcOfPTFs_apply]
          rw [harg_eq (fun i ↦ sign01 (MvPolynomial.eval z (p i))), ← hp'_sign 0 z]
          cases sign01 (MvPolynomial.eval z (p' 0)) <;> simp [hgf, hgt]
        have hpt_XY : ∀ ω, boolToReal (funcOfPTFs g p (normSumMap L n (X_blk ω))) ≤
            boolToReal (funcOfPTFs f1 q1 (normSumMap L n (Y_blk ω))) +
              Bad.indicator (fun _ ↦ (1 : ℝ)) ω := fun ω ↦ by
          by_cases hω : ω ∈ Bad
          · rw [Set.indicator_of_mem hω]
            linarith [boolToReal_le_one (funcOfPTFs g p (normSumMap L n (X_blk ω))),
              boolToReal_nonneg (funcOfPTFs f1 q1 (normSumMap L n (Y_blk ω)))]
          · rw [Set.indicator_of_notMem hω, add_zero, hg_eq]
            have hY_bd : ∀ i j, |Y_blk ω i j| ≤ B := fun i j ↦ by
              by_contra hgt'; exact hω (Or.inl (Set.mem_iUnion.mpr
                ⟨i, Set.mem_iUnion.mpr ⟨j, not_le.mp hgt'⟩⟩))
            have hXY_bd : ∀ i j, |X_blk ω i j - Y_blk ω i j| ≤ δ := fun i j ↦ by
              by_contra hgt'; exact hω (Or.inr (Set.mem_iUnion.mpr
                ⟨i, Set.mem_iUnion.mpr ⟨j, not_le.mp hgt'⟩⟩))
            have hper := hp'_pert 0 (X_blk ω) (Y_blk ω) hY_bd hXY_bd
            by_cases hX : MvPolynomial.eval (normSumMap L n (X_blk ω)) (p' 0) < 0
            · have hY : 0 ≤ -(MvPolynomial.eval (normSumMap L n (Y_blk ω)) (p' 0)) + τ := by
                linarith [(abs_le.mp hper).1]
              have hq1_t : funcOfPTFs f1 q1 (normSumMap L n (Y_blk ω)) = true := by
                simp_rw [funcOfPTFs_apply]; dsimp only [f1, q1]
                rw [map_add, map_neg, MvPolynomial.eval_C, sign01_eq_true_iff]; exact hY
              rw [hq1_t, boolToReal_true]; exact boolToReal_le_one _
            · rw [(sign01_eq_true_iff _).mpr (not_lt.mp hX), Bool.not_true, boolToReal_false]
              exact boolToReal_nonneg _
        have hintX :
            Integrable (fun ω ↦ boolToReal (funcOfPTFs g p (normSumMap L n (X_blk ω)))) μ :=
          Integrable.of_bound
            ((measurable_funcOfPTFsReal g p).comp
              ((measurable_normSumMap L n).comp hXm)).aestronglyMeasurable
            1 (Eventually.of_forall fun _ ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (boolToReal_nonneg _)]
              exact boolToReal_le_one _)
        have hintQ :
            Integrable (fun ω ↦ boolToReal (funcOfPTFs f1 q1 (normSumMap L n (Y_blk ω)))) μ :=
          Integrable.of_bound
            ((measurable_funcOfPTFsReal f1 q1).comp
              ((measurable_normSumMap L n).comp hYm)).aestronglyMeasurable
            1 (Eventually.of_forall fun _ ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (boolToReal_nonneg _)]
              exact boolToReal_le_one _)
        have h1 : ∫ ω, boolToReal (funcOfPTFs g p (normSumMap L n (X_blk ω))) ∂μ ≤
            (∫ ω, boolToReal (funcOfPTFs f1 q1 (normSumMap L n (Y_blk ω))) ∂μ) +
              2 * (n : ℝ) * (L : ℝ) * δ := by
          calc ∫ ω, boolToReal (funcOfPTFs g p (normSumMap L n (X_blk ω))) ∂μ
              ≤ ∫ ω, (boolToReal (funcOfPTFs f1 q1 (normSumMap L n (Y_blk ω))) +
                  Bad.indicator (fun _ ↦ (1 : ℝ)) ω) ∂μ :=
                integral_mono hintX (hintQ.add ((integrable_const _).indicator hBad_m)) hpt_XY
            _ = (∫ ω, boolToReal (funcOfPTFs f1 q1 (normSumMap L n (Y_blk ω))) ∂μ) +
              μ.real Bad := by
                rw [integral_add hintQ ((integrable_const _).indicator hBad_m),
                  integral_indicator_const _ hBad_m, smul_eq_mul, mul_one]
            _ ≤ _ := by linarith
        have h2 : ∫ ω, boolToReal (funcOfPTFs f1 q1 (normSumMap L n (Y_blk ω))) ∂μ ≤
            (∫ y, boolToReal (funcOfPTFs f1 q1 y) ∂stdGaussPi n) + ε := by
          linarith [(abs_le.mp (hYfools _ hq1_mem)).2]
        let S0 : Set (Fin n → ℝ) := {y | |MvPolynomial.eval y (p' 0)| ≤ τ}
        have hS0_m : MeasurableSet S0 :=
          (isClosed_le (MvPolynomial.continuous_eval (p' 0)).abs continuous_const).measurableSet
        have hpt_y : ∀ y, boolToReal (funcOfPTFs f1 q1 y) ≤
            boolToReal (funcOfPTFs g p y) + S0.indicator (fun _ ↦ (1 : ℝ)) y := fun y ↦ by
          by_cases hy : y ∈ S0
          · rw [Set.indicator_of_mem hy]; linarith [boolToReal_le_one (funcOfPTFs f1 q1 y),
              boolToReal_nonneg (funcOfPTFs g p y)]
          · rw [Set.indicator_of_notMem hy, add_zero, hg_eq]
            have hfar : τ < |MvPolynomial.eval y (p' 0)| := not_le.mp hy
            simp_rw [funcOfPTFs_apply]; dsimp only [f1, q1]
            rw [map_add, map_neg, MvPolynomial.eval_C]
            rcases lt_or_ge (MvPolynomial.eval y (p' 0)) 0 with hneg | hnn
            · rw [(sign01_eq_true_iff _).mpr (by linarith), (sign01_eq_false_iff _).mpr hneg,
                Bool.not_false]
            · rw [abs_of_nonneg hnn] at hfar
              rw [(sign01_eq_false_iff _).mpr (by linarith), (sign01_eq_true_iff _).mpr hnn,
                Bool.not_true]
        have h3 : ∫ y, boolToReal (funcOfPTFs f1 q1 y) ∂stdGaussPi n ≤
            (∫ y, boolToReal (funcOfPTFs g p y) ∂stdGaussPi n) + (stdGaussPi n).real S0 := by
          calc ∫ y, boolToReal (funcOfPTFs f1 q1 y) ∂stdGaussPi n
              ≤ ∫ y, (boolToReal (funcOfPTFs g p y) + S0.indicator (fun _ ↦ (1 : ℝ)) y)
                  ∂stdGaussPi n :=
                integral_mono (integrable_funcOfPTFsReal _ _ _)
                  ((integrable_funcOfPTFsReal _ _ _).add
                    ((integrable_const _).indicator hS0_m)) hpt_y
            _ = _ := by
                rw [integral_add
                  (show Integrable (fun y ↦ boolToReal (funcOfPTFs g p y)) (stdGaussPi n) from
                    integrable_funcOfPTFsReal (stdGaussPi n) g p)
                  ((integrable_const _).indicator hS0_m),
                  integral_indicator_const _ hS0_m, smul_eq_mul, mul_one]
        linarith [hp'_anti 0]
      · -- Constant `true`
        have hc : ∀ z, boolToReal (funcOfPTFs g p z) = 1 := fun z ↦ by
          simp_rw [funcOfPTFs_apply]
          rw [harg_eq (fun i ↦ sign01 (MvPolynomial.eval z (p i)))]
          cases sign01 (MvPolynomial.eval z (p 0)) <;> simp [hgf, hgt]
        simp_rw [hc]; rw [integral_const, integral_const, probReal_univ, probReal_univ,
          smul_eq_mul]; linarith [show 0 ≤ ε + 6000000 * (d : ℝ) *
          δ ^ (1 / (d : ℝ)) * Real.sqrt ((n * L : ℕ) : ℝ) * B + 2 * (n : ℝ) * (L : ℝ) * δ by
            positivity]
    have ha := hone_sided f
    have hb := hone_sided (fun b ↦ !f b)
    have hnot_X : ∫ ω, boolToReal (funcOfPTFs (fun b ↦ !f b) p (normSumMap L n (X_blk ω))) ∂μ =
        1 - ∫ ω, boolToReal (funcOfPTFs f p (normSumMap L n (X_blk ω))) ∂μ := by
      have hfn : (fun ω ↦ boolToReal (funcOfPTFs (fun b ↦ !f b) p (normSumMap L n (X_blk ω)))) =
          fun ω ↦ 1 - boolToReal (funcOfPTFs f p (normSumMap L n (X_blk ω))) := by
        ext ω; exact boolToReal_not _
      have hint : Integrable (fun ω ↦ boolToReal (funcOfPTFs f p (normSumMap L n (X_blk ω)))) μ :=
        Integrable.of_bound
          ((measurable_funcOfPTFsReal f p).comp
            ((measurable_normSumMap L n).comp hXm)).aestronglyMeasurable
          1 (Eventually.of_forall fun _ ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (boolToReal_nonneg _)]; exact boolToReal_le_one _)
      rw [hfn, integral_sub (integrable_const _) hint, integral_const, probReal_univ, smul_eq_mul,
        one_mul]
    have hnot_y : ∫ y, boolToReal (funcOfPTFs (fun b ↦ !f b) p y) ∂stdGaussPi n =
        1 - ∫ y, boolToReal (funcOfPTFs f p y) ∂stdGaussPi n := by
      have hfn : (fun y ↦ boolToReal (funcOfPTFs (fun b ↦ !f b) p y)) =
          fun y ↦ 1 - boolToReal (funcOfPTFs f p y) := by ext y; exact boolToReal_not _
      rw [hfn, integral_sub (integrable_const _)
        (show Integrable (fun y ↦ boolToReal (funcOfPTFs f p y)) (stdGaussPi n) from
          integrable_funcOfPTFsReal (stdGaussPi n) f p),
        integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [hnot_X, hnot_y] at hb
    rw [abs_le]; constructor <;> simp only [Nat.cast_one] <;> linarith
  -- Case `k ≥ 2`: direct union bound over `r : Fin k` using 2-PTF band indicators!
  have hk2 : 2 ≤ k := by omega
  let BandY : Fin k → Set Ω :=
    fun r ↦ {ω | |MvPolynomial.eval (normSumMap L n (Y_blk ω)) (p' r)| ≤ τ}
  have hBandY_m : ∀ r, MeasurableSet (BandY r) := fun r ↦
    (isClosed_le (MvPolynomial.continuous_eval (p' r)).abs continuous_const).measurableSet.preimage
      ((measurable_normSumMap L n).comp hYm)
  have hBandY_prob : ∀ r : Fin k, μ.real (BandY r) ≤
      ε + 6000000 * (d : ℝ) * δ ^ (1 / (d : ℝ)) * Real.sqrt ((n * L : ℕ) : ℝ) * B := by
    intro r
    let qr : Fin k → MvPolynomial (Fin n) ℝ := fun i ↦
      if i.1 = 0 then p' r + MvPolynomial.C τ
      else if i.1 = 1 then -(p' r) + MvPolynomial.C τ
      else 0
    let fr : (Fin k → Bool) → Bool := fun b ↦ b ⟨0, by omega⟩ && b ⟨1, by omega⟩
    have hqr_mem : funcOfPTFs fr qr ∈ funcOfPTFsFamily n k d :=
      ⟨qr, fr, fun i ↦ by
        dsimp only [qr]; split_ifs
        · exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hp'_deg r) (by simp))
        · exact (MvPolynomial.totalDegree_add _ _).trans
            (max_le (by rw [MvPolynomial.totalDegree_neg]; exact hp'_deg r) (by simp))
        · simp, rfl⟩
    have hqr_eq : ∀ z : Fin n → ℝ,
        boolToReal (funcOfPTFs fr qr z) =
          {y : Fin n → ℝ | |MvPolynomial.eval y (p' r)| ≤ τ}.indicator (fun _ ↦ (1 : ℝ)) z := by
      intro z
      simp_rw [funcOfPTFs_apply]; dsimp only [fr, qr]
      simp only [ite_true, map_add, MvPolynomial.eval_C, show (1 : ℕ) ≠ 0 by norm_num, ite_false,
        map_neg]
      by_cases hz : |MvPolynomial.eval z (p' r)| ≤ τ
      · rw [Set.indicator_of_mem hz, (sign01_eq_true_iff _).mpr (by linarith [(abs_le.mp hz).1]),
          (sign01_eq_true_iff _).mpr (by linarith [(abs_le.mp hz).2]), Bool.and_self,
            boolToReal_true]
      · rw [Set.indicator_of_notMem hz]
        have hfar : τ < |MvPolynomial.eval z (p' r)| := not_le.mp hz
        rcases lt_or_ge (MvPolynomial.eval z (p' r)) 0 with hneg | hnn
        · rw [abs_of_neg hneg] at hfar
          rw [(sign01_eq_false_iff _).mpr (by linarith), Bool.false_and, boolToReal_false]
        · rw [abs_of_nonneg hnn] at hfar
          rw [(sign01_eq_false_iff (-(MvPolynomial.eval z (p' r)) + τ)).mpr (by linarith),
            Bool.and_false, boolToReal_false]
    have hfool := (abs_le.mp (hYfools _ hqr_mem)).2
    have hY_ind : ∫ ω, boolToReal (funcOfPTFs fr qr (normSumMap L n (Y_blk ω))) ∂μ =
        μ.real (BandY r) := by
      simp_rw [hqr_eq]
      have hfn : (fun ω ↦ {y : Fin n → ℝ | |MvPolynomial.eval y (p' r)| ≤ τ}.indicator
          (fun _ ↦ (1 : ℝ)) (normSumMap L n (Y_blk ω))) = (BandY r).indicator (fun _ ↦ 1) := by
        ext ω
        by_cases h : |MvPolynomial.eval (normSumMap L n (Y_blk ω)) (p' r)| ≤ τ <;> simp [BandY, h]
      rw [hfn, integral_indicator_const _ (hBandY_m r), smul_eq_mul, mul_one]
    have hy_ind : ∫ y, boolToReal (funcOfPTFs fr qr y) ∂stdGaussPi n =
        (stdGaussPi n).real {y | |MvPolynomial.eval y (p' r)| ≤ τ} := by
      simp_rw [hqr_eq]
      have hm : MeasurableSet {y : Fin n → ℝ | |MvPolynomial.eval y (p' r)| ≤ τ} :=
        (isClosed_le (MvPolynomial.continuous_eval (p' r)).abs continuous_const).measurableSet
      rw [integral_indicator_const _ hm, smul_eq_mul, mul_one]
    rw [hY_ind, hy_ind] at hfool
    linarith [hp'_anti r]
  let Diff : Set Ω := Bad ∪ ⋃ r : Fin k, BandY r
  have hDiff_m : MeasurableSet Diff := hBad_m.union (MeasurableSet.iUnion hBandY_m)
  have hpt_diff : ∀ ω, |boolToReal (funcOfPTFs f p (normSumMap L n (X_blk ω))) -
      boolToReal (funcOfPTFs f p (normSumMap L n (Y_blk ω)))| ≤
      Diff.indicator (fun _ ↦ (1 : ℝ)) ω := fun ω ↦ by
    by_cases hω : ω ∈ Diff
    · rw [Set.indicator_of_mem hω, abs_le]
      constructor <;> linarith [boolToReal_nonneg (funcOfPTFs f p (normSumMap L n (X_blk ω))),
        boolToReal_le_one (funcOfPTFs f p (normSumMap L n (X_blk ω))),
        boolToReal_nonneg (funcOfPTFs f p (normSumMap L n (Y_blk ω))),
        boolToReal_le_one (funcOfPTFs f p (normSumMap L n (Y_blk ω)))]
    · rw [Set.indicator_of_notMem hω]
      have hnbad : ω ∉ Bad := fun h ↦ hω (Or.inl h)
      have hY_bd : ∀ i j, |Y_blk ω i j| ≤ B := fun i j ↦ by
        by_contra hgt'; exact hnbad (Or.inl (Set.mem_iUnion.mpr
          ⟨i, Set.mem_iUnion.mpr ⟨j, not_le.mp hgt'⟩⟩))
      have hXY_bd : ∀ i j, |X_blk ω i j - Y_blk ω i j| ≤ δ := fun i j ↦ by
        by_contra hgt'; exact hnbad (Or.inr (Set.mem_iUnion.mpr
          ⟨i, Set.mem_iUnion.mpr ⟨j, not_le.mp hgt'⟩⟩))
      have hsame : funcOfPTFs f p (normSumMap L n (X_blk ω)) =
          funcOfPTFs f p (normSumMap L n (Y_blk ω)) := by
        simp_rw [funcOfPTFs_apply]
        congr 1; ext r
        rw [← hp'_sign r _, ← hp'_sign r _]
        have hper := hp'_pert r (X_blk ω) (Y_blk ω) hY_bd hXY_bd
        have hfar : τ < |MvPolynomial.eval (normSumMap L n (Y_blk ω)) (p' r)| := by
          by_contra hle; exact hω (Or.inr (Set.mem_iUnion.mpr ⟨r, not_lt.mp hle⟩))
        rcases lt_or_ge (MvPolynomial.eval (normSumMap L n (Y_blk ω)) (p' r)) 0 with hneg | hnn
        · rw [abs_of_neg hneg] at hfar
          rw [(sign01_eq_false_iff _).mpr (by linarith [(abs_le.mp hper).2]),
            (sign01_eq_false_iff _).mpr hneg]
        · rw [abs_of_nonneg hnn] at hfar
          rw [(sign01_eq_true_iff _).mpr (by linarith [(abs_le.mp hper).1]),
            (sign01_eq_true_iff _).mpr hnn]
      rw [hsame, sub_self, abs_zero]
  have hintX : Integrable (fun ω ↦ boolToReal (funcOfPTFs f p (normSumMap L n (X_blk ω)))) μ :=
    Integrable.of_bound
      ((measurable_funcOfPTFsReal f p).comp
        ((measurable_normSumMap L n).comp hXm)).aestronglyMeasurable
      1 (Eventually.of_forall fun _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (boolToReal_nonneg _)]; exact boolToReal_le_one _)
  have hintY : Integrable (fun ω ↦ boolToReal (funcOfPTFs f p (normSumMap L n (Y_blk ω)))) μ :=
    Integrable.of_bound
      ((measurable_funcOfPTFsReal f p).comp
        ((measurable_normSumMap L n).comp hYm)).aestronglyMeasurable
      1 (Eventually.of_forall fun _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (boolToReal_nonneg _)]; exact boolToReal_le_one _)
  have hXY_diff : |∫ ω, boolToReal (funcOfPTFs f p (normSumMap L n (X_blk ω))) ∂μ -
      ∫ ω, boolToReal (funcOfPTFs f p (normSumMap L n (Y_blk ω))) ∂μ| ≤
      (k : ℝ) * ε + 6000000 * (k : ℝ) * (d : ℝ) * δ ^ (1 / (d : ℝ)) *
        Real.sqrt ((n * L : ℕ) : ℝ) * B + 2 * (n : ℝ) * (L : ℝ) * δ := by
    calc |∫ ω, boolToReal (funcOfPTFs f p (normSumMap L n (X_blk ω))) ∂μ -
            ∫ ω, boolToReal (funcOfPTFs f p (normSumMap L n (Y_blk ω))) ∂μ|
        = |∫ ω, (boolToReal (funcOfPTFs f p (normSumMap L n (X_blk ω))) -
            boolToReal (funcOfPTFs f p (normSumMap L n (Y_blk ω)))) ∂μ| := by
          rw [integral_sub hintX hintY]
      _ ≤ ∫ ω, |boolToReal (funcOfPTFs f p (normSumMap L n (X_blk ω))) -
            boolToReal (funcOfPTFs f p (normSumMap L n (Y_blk ω)))| ∂μ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ ω, Diff.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ :=
          integral_mono (hintX.sub hintY).norm ((integrable_const _).indicator hDiff_m) hpt_diff
      _ = μ.real Diff := by rw [integral_indicator_const _ hDiff_m, smul_eq_mul, mul_one]
      _ ≤ μ.real Bad + ∑ r : Fin k, μ.real (BandY r) :=
          (measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_iUnion_fintype_le _))
      _ ≤ 2 * (n : ℝ) * (L : ℝ) * δ +
            ∑ _r : Fin k, (ε + 6000000 * (d : ℝ) * δ ^ (1 / (d : ℝ)) *
              Real.sqrt ((n * L : ℕ) : ℝ) * B) :=
          add_le_add hBad_prob (Finset.sum_le_sum fun r _ ↦ hBandY_prob r)
      _ = (k : ℝ) * ε + 6000000 * (k : ℝ) * (d : ℝ) * δ ^ (1 / (d : ℝ)) *
            Real.sqrt ((n * L : ℕ) : ℝ) * B + 2 * (n : ℝ) * (L : ℝ) * δ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hYy := hYfools _ ⟨p, f, hp, rfl⟩
  have htri : |∫ ω, boolToReal (funcOfPTFs f p (normSumMap L n (X_blk ω))) ∂μ -
      ∫ y, boolToReal (funcOfPTFs f p y) ∂stdGaussPi n| ≤
      |∫ ω, boolToReal (funcOfPTFs f p (normSumMap L n (X_blk ω))) ∂μ -
        ∫ ω, boolToReal (funcOfPTFs f p (normSumMap L n (Y_blk ω))) ∂μ| +
      |∫ ω, boolToReal (funcOfPTFs f p (normSumMap L n (Y_blk ω))) ∂μ -
        ∫ y, boolToReal (funcOfPTFs f p y) ∂stdGaussPi n| := by
    simpa [sub_add_sub_cancel] using abs_add_le
      (∫ ω, boolToReal (funcOfPTFs f p (normSumMap L n (X_blk ω))) ∂μ -
        ∫ ω, boolToReal (funcOfPTFs f p (normSumMap L n (Y_blk ω))) ∂μ)
      (∫ ω, boolToReal (funcOfPTFs f p (normSumMap L n (Y_blk ω))) ∂μ -
        ∫ y, boolToReal (funcOfPTFs f p y) ∂stdGaussPi n)
  linarith

/-- **Informal Lemma 4.1** (`intro.tex:171-173`): if `Y` `(ε / (2(k+1)))`-fools functions of `k`
degree-`≤ d` PTFs and `X_{i,j}, Y_{i,j}` are sufficiently close with high probability, then `X`
`ε`-fools every function of `k` degree-`≤ d` PTFs. -/
theorem lem_discrete_informal {n k d L : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) {ε : ℝ} (hε0 : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        (X_blk Y_blk : Ω → Fin L → Fin n → ℝ),
        Measurable X_blk → Measurable Y_blk →
        (∀ i j, μ.map (fun ω ↦ Y_blk ω i j) = gaussianReal 0 1) →
        (∀ i j, μ.real {ω | δ < |X_blk ω i j - Y_blk ω i j|} ≤ δ) →
        (∀ F ∈ funcOfPTFsFamily n k d,
          |∫ ω, boolToReal (F (normSumMap L n (Y_blk ω))) ∂μ -
            ∫ y, boolToReal (F y) ∂stdGaussPi n| ≤ ε / (2 * ((k : ℝ) + 1))) →
        ∀ F ∈ funcOfPTFsFamily n k d,
          |∫ ω, boolToReal (F (normSumMap L n (X_blk ω))) ∂μ -
            ∫ y, boolToReal (F y) ∂stdGaussPi n| ≤ ε := by
  set C : ℝ := 1 + 6000000 * (k : ℝ) * (d : ℝ) * Real.sqrt ((n * L : ℕ) : ℝ) +
    2 * (n : ℝ) * (L : ℝ)
  have hC1 : 1 ≤ C := by
    dsimp only [C]
    linarith [show (0 : ℝ) ≤ 6000000 * (k : ℝ) * (d : ℝ) * Real.sqrt ((n * L : ℕ) : ℝ) +
      2 * (n : ℝ) * (L : ℝ) by positivity]
  set A : ℝ := max 4 (16 * C * (d : ℝ) / ε)
  have hA4 : 4 ≤ A := le_max_left _ _
  have hA_ge : 16 * C * (d : ℝ) / ε ≤ A := le_max_right _ _
  set δ : ℝ := (Real.exp (2 * (d : ℝ) * A))⁻¹
  have hδ0 : 0 < δ := by positivity
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h2dA : 2 ≤ 2 * (d : ℝ) * A := by nlinarith
  have hδ1 : δ < 1 := by
    dsimp only [δ]
    rw [inv_lt_one_iff₀]; right
    exact Real.one_lt_exp_iff.mpr (by linarith)
  refine ⟨δ, hδ0, hδ1, fun X_blk Y_blk hXm hYm hY_std hclose hYfools F hF ↦ ?_⟩
  have hlem := lem_discrete hd hL (by positivity : 0 < ε / (2 * ((k : ℝ) + 1))) hδ0 hδ1
    X_blk Y_blk hXm hYm hY_std hclose hYfools F hF
  have hterm1 : ((k : ℝ) + 1) * (ε / (2 * ((k : ℝ) + 1))) = ε / 2 := by
    field_simp [(show (k : ℝ) + 1 ≠ 0 by positivity)]
  have hlog : Real.log (1 / δ) + 2 = 2 * (d : ℝ) * A + 2 := by
    dsimp only [δ]; rw [one_div, inv_inv, Real.log_exp]
  have hδ_rpow : δ ^ (1 / (d : ℝ)) = Real.exp (-2 * A) := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    dsimp only [δ]
    rw [← Real.exp_neg, ← Real.exp_mul]
    congr 1; field_simp [hd_pos.ne']
  have h2dA2 : 2 * (d : ℝ) * A + 2 ≤ 3 * (d : ℝ) * A := by nlinarith
  have hδ_le_exp : δ ≤ Real.exp (-2 * A) := by
    dsimp only [δ]
    rw [← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hA2_le_exp : A ^ 2 ≤ Real.exp (2 * A) := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * A) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two,
      Nat.cast_ofNat] at hsum
    nlinarith
  have h16Cd : 16 * C * (d : ℝ) ≤ A * ε := (div_le_iff₀ hε0).mp hA_ge
  have hterm23 : 6000000 * (k : ℝ) * (d : ℝ) * δ ^ (1 / (d : ℝ)) *
      Real.sqrt ((n * L : ℕ) : ℝ) * (Real.log (1 / δ) + 2) +
      2 * (n : ℝ) * (L : ℝ) * δ ≤ ε / 2 := by
    have hC_ge1 : 6000000 * (k : ℝ) * (d : ℝ) * Real.sqrt ((n * L : ℕ) : ℝ) ≤ C := by
      dsimp only [C]; linarith [show (0 : ℝ) ≤ 1 + 2 * (n : ℝ) * (L : ℝ) by positivity]
    have hC_ge2 : 2 * (n : ℝ) * (L : ℝ) ≤ C := by
      dsimp only [C]
      linarith [show (0 : ℝ) ≤ 1 + 6000000 * (k : ℝ) * (d : ℝ) * Real.sqrt ((n * L : ℕ) : ℝ) by
        positivity]
    have h1 : 6000000 * (k : ℝ) * (d : ℝ) * δ ^ (1 / (d : ℝ)) *
        Real.sqrt ((n * L : ℕ) : ℝ) * (Real.log (1 / δ) + 2) ≤
        C * Real.exp (-2 * A) * (3 * (d : ℝ) * A) := by
      rw [hδ_rpow, hlog]
      calc 6000000 * (k : ℝ) * (d : ℝ) * Real.exp (-2 * A) *
            Real.sqrt ((n * L : ℕ) : ℝ) * (2 * (d : ℝ) * A + 2)
          = (6000000 * (k : ℝ) * (d : ℝ) * Real.sqrt ((n * L : ℕ) : ℝ)) *
            Real.exp (-2 * A) * (2 * (d : ℝ) * A + 2) := by ring
        _ ≤ C * Real.exp (-2 * A) * (3 * (d : ℝ) * A) := by gcongr
    have h2 : 2 * (n : ℝ) * (L : ℝ) * δ ≤ C * Real.exp (-2 * A) * ((d : ℝ) * A) := by
      have hdA1 : (1 : ℝ) ≤ (d : ℝ) * A := by nlinarith
      calc 2 * (n : ℝ) * (L : ℝ) * δ
          ≤ C * Real.exp (-2 * A) := by gcongr
        _ = C * Real.exp (-2 * A) * 1 := (mul_one _).symm
        _ ≤ C * Real.exp (-2 * A) * ((d : ℝ) * A) := by gcongr
    have hsum : C * Real.exp (-2 * A) * (3 * (d : ℝ) * A) +
        C * Real.exp (-2 * A) * ((d : ℝ) * A) = (4 * C * (d : ℝ) * A) * Real.exp (-2 * A) := by
      ring
    have h4CdA : 4 * C * (d : ℝ) * A ≤ (ε / 4) * A ^ 2 := by nlinarith
    calc 6000000 * (k : ℝ) * (d : ℝ) * δ ^ (1 / (d : ℝ)) *
          Real.sqrt ((n * L : ℕ) : ℝ) * (Real.log (1 / δ) + 2) +
          2 * (n : ℝ) * (L : ℝ) * δ
        ≤ C * Real.exp (-2 * A) * (3 * (d : ℝ) * A) +
          C * Real.exp (-2 * A) * ((d : ℝ) * A) := add_le_add h1 h2
      _ = (4 * C * (d : ℝ) * A) * Real.exp (-2 * A) := hsum
      _ ≤ ((ε / 4) * A ^ 2) * Real.exp (-2 * A) :=
          mul_le_mul_of_nonneg_right h4CdA (Real.exp_pos _).le
      _ ≤ ((ε / 4) * Real.exp (2 * A)) * Real.exp (-2 * A) := by gcongr
      _ = (ε / 4) * (Real.exp (2 * A) * Real.exp (-2 * A)) := by ring
      _ = ε / 4 := by
          rw [← Real.exp_add, show 2 * A + -2 * A = 0 by ring, Real.exp_zero, mul_one]
      _ ≤ ε / 2 := by linarith
  linarith

end Papers.arxiv_2504_10904
