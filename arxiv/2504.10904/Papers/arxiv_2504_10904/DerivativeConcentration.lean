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

public import Papers.arxiv_2504_10904.GaussianHypercontractivity
import CslibFrontier.Foundations.Probability.Gaussian.NoiseOperator
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Derivative Hyperconcentration for Low-Degree Polynomials

Formalizes **Lemma 2.10** (`lem:concentrate`, Lemma 23 of [KM22], `preliminary.tex:141-147`) of
`arXiv:2504.10904`:

* `polyGradDiffSq`, `polyGradDiffNorm`: squared and Euclidean norm of the `t`-th derivative
  deviation `∇^t p(x + √λ y) - ∇^t φ(x)`.
* `abs_polyGradNorm_sub_le_polyGradDiffNorm`: reverse triangle inequality for derivative tensors.
* `lem_concentrate`: `L^R` concentration bound for `‖∇^t p(x + √λ y) - ∇^t φ(x)‖` under
  `y ~ 𝒩(0, 1)^n` for every `λ ≥ 0`, `0 ≤ t ≤ d`, and `R ≥ 1`.
-/

public section

open MeasureTheory ProbabilityTheory MvPolynomial Finset Real Filter
open scoped BigOperators ENNReal NNReal Nat

namespace Papers.arxiv_2504_10904

/-- Squared Euclidean norm of the derivative deviation `∇^t p(x + √λ y) - ∇^t φ(x)`. -/
@[expose] noncomputable def polyGradDiffSq {n : ℕ} (t : ℕ) (p : MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) (lam : ℝ) (y : Fin n → ℝ) : ℝ :=
  ∑ α ∈ multiIndicesEq n t,
    (MvPolynomial.eval (fun i ↦ x i + Real.sqrt lam * y i) (mvPolyPDeriv α p) -
      MvPolynomial.eval x (mvPolyPDeriv α (smoothedPoly lam p))) ^ 2

/-- Expansion of `polyGradDiffSq` as the sum of squared `t`-th derivative deviations. -/
theorem polyGradDiffSq_eq_sum {n : ℕ} (t : ℕ) (p : MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) (lam : ℝ) (y : Fin n → ℝ) :
    polyGradDiffSq t p x lam y =
      ∑ α ∈ multiIndicesEq n t,
        (MvPolynomial.eval (fun i ↦ x i + Real.sqrt lam * y i) (mvPolyPDeriv α p) -
          MvPolynomial.eval x (mvPolyPDeriv α (smoothedPoly lam p))) ^ 2 := rfl

/-- Euclidean norm `‖∇^t p(x + √λ y) - ∇^t φ(x)‖` (`preliminary.tex:144`). -/
@[expose] noncomputable def polyGradDiffNorm {n : ℕ} (t : ℕ) (p : MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) (lam : ℝ) (y : Fin n → ℝ) : ℝ :=
  Real.sqrt (polyGradDiffSq t p x lam y)

/-- Expansion of `polyGradDiffNorm` as the square root of `polyGradDiffSq`. -/
theorem polyGradDiffNorm_eq_sqrt {n : ℕ} (t : ℕ) (p : MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) (lam : ℝ) (y : Fin n → ℝ) :
    polyGradDiffNorm t p x lam y = Real.sqrt (polyGradDiffSq t p x lam y) := rfl

theorem polyGradDiffSq_nonneg {n : ℕ} (t : ℕ) (p : MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) (lam : ℝ) (y : Fin n → ℝ) :
    0 ≤ polyGradDiffSq t p x lam y :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem polyGradDiffNorm_nonneg {n : ℕ} (t : ℕ) (p : MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) (lam : ℝ) (y : Fin n → ℝ) :
    0 ≤ polyGradDiffNorm t p x lam y :=
  Real.sqrt_nonneg _

theorem abs_polyGradNorm_sub_le_polyGradDiffNorm {n : ℕ} (t : ℕ) (p : MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) (lam : ℝ) (y : Fin n → ℝ) :
    |polyGradNorm t p (fun i ↦ x i + Real.sqrt lam * y i) -
        polyGradNorm t (smoothedPoly lam p) x| ≤
      polyGradDiffNorm t p x lam y := by
  let u : EuclideanSpace ℝ (multiIndicesEq n t) := WithLp.toLp 2 fun α ↦
    MvPolynomial.eval (fun i ↦ x i + Real.sqrt lam * y i) (mvPolyPDeriv α.1 p)
  let v : EuclideanSpace ℝ (multiIndicesEq n t) := WithLp.toLp 2 fun α ↦
    MvPolynomial.eval x (mvPolyPDeriv α.1 (smoothedPoly lam p))
  have hu : ‖u‖ = polyGradNorm t p (fun i ↦ x i + Real.sqrt lam * y i) := by
    rw [EuclideanSpace.norm_eq, polyGradNorm_eq_sqrt, polyGradSq_eq_sum]
    congr 1; rw [← Finset.sum_coe_sort (multiIndicesEq n t)]
    refine Finset.sum_congr rfl fun α _ ↦ by simp [u]
  have hv : ‖v‖ = polyGradNorm t (smoothedPoly lam p) x := by
    rw [EuclideanSpace.norm_eq, polyGradNorm_eq_sqrt, polyGradSq_eq_sum]
    congr 1; rw [← Finset.sum_coe_sort (multiIndicesEq n t)]
    refine Finset.sum_congr rfl fun α _ ↦ by simp [v]
  have huv : ‖u - v‖ = polyGradDiffNorm t p x lam y := by
    rw [EuclideanSpace.norm_eq, polyGradDiffNorm, polyGradDiffSq]
    congr 1; rw [← Finset.sum_coe_sort (multiIndicesEq n t)]
    refine Finset.sum_congr rfl fun α _ ↦ by simp [u, v]
  rw [← hu, ← hv, ← huv]
  exact abs_norm_sub_norm_le u v

/-- Vandermonde multi-index factorial sum bound:
for fixed `γ : Fin n → ℕ` with `|γ| = j ≥ t`,
`∑_{α + β = γ, |β| = t} (α!)⁻¹ ≤ (j.choose (j - t)) ≤ d^(j - t)`. -/
private theorem sum_inv_multiFactorial_le {n : ℕ} (γ : Fin n → ℕ) {t j d : ℕ}
    (hγ : multiNorm γ = j) (htj : t ≤ j) (hjd : j ≤ d) :
    ∑ β ∈ (multiIndicesEq n t).filter (fun β ↦ ∀ i, β i ≤ γ i),
        ((multiFactorial (fun i ↦ γ i - β i) : ℝ))⁻¹ ≤
      (d : ℝ) ^ (j - t) := by
  have hterm : ∀ β ∈ (multiIndicesEq n t).filter (fun β ↦ ∀ i, β i ≤ γ i),
      ((multiFactorial (fun i ↦ γ i - β i) : ℝ))⁻¹ ≤
        ∏ i : Fin n, ((γ i).choose (β i) : ℝ) := by
    intro β hβ
    have hle := (Finset.mem_filter.mp hβ).2
    have h1 : (1 : ℝ) ≤ (multiFactorial (fun i ↦ γ i - β i) : ℝ) *
        ∏ i : Fin n, ((γ i).choose (β i) : ℝ) := by
      simp_rw [multiFactorial_eq_prod]
      rw [Nat.cast_prod, ← Finset.prod_mul_distrib]
      calc (1 : ℝ) = ∏ _i : Fin n, (1 : ℝ) := by simp
        _ ≤ ∏ i : Fin n, ((γ i - β i)! : ℝ) * ((γ i).choose (β i) : ℝ) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun i _ ↦ ?_
          have hpos : 1 ≤ (γ i - β i)! * (γ i).choose (β i) :=
            Nat.mul_pos (Nat.factorial_pos _) (Nat.choose_pos (hle i))
          exact_mod_cast hpos
    rw [inv_le_iff_one_le_mul₀' (by exact_mod_cast multiFactorial_pos _)]
    exact h1
  refine (Finset.sum_le_sum hterm).trans ?_
  have hvand : ∑ β ∈ (multiIndicesEq n t).filter (fun β ↦ ∀ i, β i ≤ γ i),
      ∏ i : Fin n, (γ i).choose (β i) = j.choose t := by
    let U : Finset (Σ i : Fin n, Fin (γ i)) := Finset.univ
    have hUcard : U.card = j := by
      rw [Finset.card_univ, Fintype.card_sigma]
      simp_rw [Fintype.card_fin]
      exact hγ
    rw [← hUcard, ← Finset.card_powersetCard t U]
    let fiber : Finset (Σ i : Fin n, Fin (γ i)) → (Fin n → ℕ) := fun S i ↦
      (Finset.univ.filter fun k : Fin (γ i) ↦ (⟨i, k⟩ : Σ i : Fin n, Fin (γ i)) ∈ S).card
    have hmap : ∀ S ∈ U.powersetCard t,
        fiber S ∈ (multiIndicesEq n t).filter (fun β ↦ ∀ i, β i ≤ γ i) := by
      intro S hS
      rw [Finset.mem_filter, mem_multiIndicesEq]
      refine ⟨?_, fun i ↦ by
        dsimp only [fiber]
        exact (Finset.card_filter_le _ _).trans (by simp)⟩
      unfold fiber
      simp_rw [multiNorm_eq_sum]
      have hcard_eq : ∑ i : Fin n,
          (Finset.univ.filter fun k : Fin (γ i) ↦ (⟨i, k⟩ : Σ i : Fin n, Fin (γ i)) ∈ S).card =
          S.card := by
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun x _ ↦ ⟨x.1, x.2⟩) ?_ ?_ ?_
        · intro ⟨i, k⟩ hx
          rw [Finset.mem_sigma, Finset.mem_filter] at hx
          exact hx.2.2
        · intro ⟨i₁, k₁⟩ _ ⟨i₂, k₂⟩ _ h
          exact h
        · intro ⟨i, k⟩ hmem
          exact ⟨⟨i, k⟩, by simp [hmem], rfl⟩
      rw [hcard_eq, (Finset.mem_powersetCard.mp hS).2]
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    refine Finset.sum_congr rfl fun β hβ ↦ ?_
    have hβeq : multiNorm β = t := mem_multiIndicesEq.mp (Finset.mem_filter.mp hβ).1
    have hbij : ((U.powersetCard t).filter fun S ↦ fiber S = β).card =
        (Fintype.piFinset fun i : Fin n ↦
          (Finset.univ : Finset (Fin (γ i))).powersetCard (β i)).card := by
      refine Finset.card_bij
        (fun S _ i ↦
          Finset.univ.filter fun k : Fin (γ i) ↦ (⟨i, k⟩ : Σ i : Fin n, Fin (γ i)) ∈ S)
        ?_ ?_ ?_
      · intro S hS
        have hfib := (Finset.mem_filter.mp hS).2
        rw [Fintype.mem_piFinset]
        intro i
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, congr_fun hfib i⟩
      · intro S₁ _ S₂ _ heq
        ext ⟨i, k⟩
        have hi := congrArg (fun f ↦ k ∈ f i) heq
        simpa using hi
      · intro f hf
        rw [Fintype.mem_piFinset] at hf
        let S : Finset (Σ i : Fin n, Fin (γ i)) := Finset.univ.sigma fun i ↦ f i
        refine ⟨S, ?_, ?_⟩
        · rw [Finset.mem_filter, Finset.mem_powersetCard]
          refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
          · rw [Finset.card_sigma]
            calc ∑ i : Fin n, (f i).card = ∑ i : Fin n, β i :=
                  Finset.sum_congr rfl fun i _ ↦ (Finset.mem_powersetCard.mp (hf i)).2
              _ = t := hβeq
          · ext i; dsimp only [fiber, S]
            have hset : (Finset.univ.filter fun k : Fin (γ i) ↦
                (⟨i, k⟩ : Σ j : Fin n, Fin (γ j)) ∈ Finset.univ.sigma f) = f i := by
              ext k; simp
            rw [hset]
            exact (Finset.mem_powersetCard.mp (hf i)).2
        · ext i k; simp [S]
    rw [hbij, Fintype.card_piFinset]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hcast : (∑ β ∈ (multiIndicesEq n t).filter (fun β ↦ ∀ i, β i ≤ γ i),
      ∏ i : Fin n, ((γ i).choose (β i) : ℝ)) = (j.choose t : ℝ) := by
    rw [← hvand]
    push_cast; rfl
  rw [hcast, ← Nat.choose_symm htj]
  have hle : j.choose (j - t) ≤ d ^ (j - t) := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    exact ((Nat.div_le_self _ _).trans (Nat.descFactorial_le_pow _ _)).trans
      (Nat.pow_le_pow_left hjd (j - t))
  exact_mod_cast hle

/-- **Lemma 2.10** (`lem:concentrate`, Lemma 23 of [KM22], `preliminary.tex:141-147`):
for `λ ≥ 0`, any polynomial `p` of degree `≤ d`, `0 ≤ t ≤ d`, and integer `R ≥ 1`,
`(𝔼_y[‖∇^t p(x + √λ y) - ∇^t φ(x)‖^R])^(1/R) ≤ √(∑_{j = t+1}^d (λ d R)^(j - t) ‖∇^j φ(x)‖²)`. -/
theorem lem_concentrate {n d : ℕ} {lam : ℝ} (hlam0 : 0 ≤ lam)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.totalDegree ≤ d) (x : Fin n → ℝ)
    {t R : ℕ} (ht : t ≤ d) (hR : 1 ≤ R) :
    (∫ y : Fin n → ℝ, (polyGradDiffNorm t p x lam y) ^ R ∂stdGaussPi n) ^ (1 / (R : ℝ)) ≤
      Real.sqrt (∑ j ∈ Finset.Icc (t + 1) d,
        (lam * (d : ℝ) * (R : ℝ)) ^ (j - t) * polyGradSq j (smoothedPoly lam p) x) := by
  let phi := smoothedPoly lam p
  let vPoly : (Fin n → ℕ) → MvPolynomial (Fin n) ℝ := fun β ↦
    polyShift (mvPolyPDeriv β p) x lam - MvPolynomial.C (MvPolynomial.eval x (mvPolyPDeriv β phi))
  have hv_eval : ∀ β y, MvPolynomial.eval y (vPoly β) =
      MvPolynomial.eval (fun i ↦ x i + Real.sqrt lam * y i) (mvPolyPDeriv β p) -
        MvPolynomial.eval x (mvPolyPDeriv β phi) := by
    intro β y; simp [vPoly, eval_polyShift]
  have hv_deg : ∀ β ∈ multiIndicesEq n t, (vPoly β).totalDegree ≤ d - t := by
    intro β hβ
    have hβt : multiNorm β = t := mem_multiIndicesEq.mp hβ
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (by simp))
    refine (totalDegree_polyShift_le _ _ _).trans ?_
    exact (totalDegree_mvPolyPDeriv_le β p).trans (by omega)
  have hv_hc : ∀ β ∈ multiIndicesEq n t, ∀ α : Fin n → ℕ,
      hermiteCoeff (fun y ↦ MvPolynomial.eval y (vPoly β)) α =
        if α = 0 then 0
        else MvPolynomial.eval x (mvPolyPDeriv (α + β) phi) /
          Real.sqrt (multiFactorial α : ℝ) * lam ^ ((multiNorm α : ℝ) / 2) := by
    intro β _ α
    have hfun : (fun y ↦ MvPolynomial.eval y (vPoly β)) =
        fun y ↦ MvPolynomial.eval (fun i ↦ x i + Real.sqrt lam * y i) (mvPolyPDeriv β p) +
          (-MvPolynomial.eval x (mvPolyPDeriv β phi)) := by
      ext y; rw [hv_eval]; ring
    rw [hfun, hermiteCoeff_add
      (by simpa only [← eval_polyShift, stdGaussPi_eq_pi] using
        memLp_eval_stdGaussPi (polyShift (mvPolyPDeriv β p) x lam) ENNReal.ofNat_ne_top)
      (memLp_const _)]
    rw [hermiteCoeff_polyShift (mvPolyPDeriv β p) x hlam0 α,
      ← mvPolyPDeriv_smoothedPoly, ← mvPolyPDeriv_add_index]
    have hconst : hermiteCoeff (fun _ : Fin n → ℝ ↦ -MvPolynomial.eval x (mvPolyPDeriv β phi)) α =
        if α = 0 then -MvPolynomial.eval x (mvPolyPDeriv β phi) else 0 := by
      have h1 : (fun _ : Fin n → ℝ ↦ -MvPolynomial.eval x (mvPolyPDeriv β phi)) =
          fun y ↦ (-MvPolynomial.eval x (mvPolyPDeriv β phi)) * multiHermite 0 y := by
        ext y; simp [multiHermite_def]
      rw [h1, hermiteCoeff_const_mul, hermiteCoeff_multiHermite]
      by_cases h0 : α = 0 <;> simp [h0, eq_comm]
    rw [hconst]
    split_ifs with hα0
    · subst hα0
      simp only [zero_add, multiFactorial_eq_prod, Pi.zero_apply, Nat.factorial_zero,
        Finset.prod_const_one, Nat.cast_one, Real.sqrt_one, div_one, multiNorm_eq_sum,
        Finset.sum_const_zero, Nat.cast_zero, zero_div, Real.rpow_zero, mul_one]
      dsimp only [phi]
      exact add_neg_cancel _
    · rw [add_zero]
  have hsum_bound : ∀ c : ℝ, 0 ≤ c →
      ∑ β ∈ multiIndicesEq n t,
        ∫ y : Fin n → ℝ, (polyNoiseOp (Real.sqrt c) (vPoly β) y) ^ 2 ∂stdGaussPi n ≤
      ∑ j ∈ Finset.Icc (t + 1) d,
        (lam * (d : ℝ) * c) ^ (j - t) * polyGradSq j phi x := by
    intro c hc
    simp_rw [integral_polyNoiseOp_sq]
    have hstep1 : ∀ β ∈ multiIndicesEq n t,
        ∑ α ∈ multiIndicesLe n (vPoly β).totalDegree,
          (Real.sqrt c) ^ (2 * multiNorm α) *
            hermiteCoeff (fun z ↦ MvPolynomial.eval z (vPoly β)) α ^ 2 ≤
        ∑ α ∈ (multiIndicesLe n (d - t)).erase 0,
          (c * lam) ^ (multiNorm α) * ((multiFactorial α : ℝ))⁻¹ *
            (MvPolynomial.eval x (mvPolyPDeriv (α + β) phi)) ^ 2 := by
      intro β hβ
      have hsub : multiIndicesLe n (vPoly β).totalDegree ⊆ multiIndicesLe n (d - t) := by
        intro α hα; exact mem_multiIndicesLe.mpr ((mem_multiIndicesLe.mp hα).trans (hv_deg β hβ))
      calc ∑ α ∈ multiIndicesLe n (vPoly β).totalDegree,
              (Real.sqrt c) ^ (2 * multiNorm α) *
                hermiteCoeff (fun z ↦ MvPolynomial.eval z (vPoly β)) α ^ 2
          ≤ ∑ α ∈ multiIndicesLe n (d - t),
              (Real.sqrt c) ^ (2 * multiNorm α) *
                hermiteCoeff (fun z ↦ MvPolynomial.eval z (vPoly β)) α ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
        _ = ∑ α ∈ (multiIndicesLe n (d - t)).erase 0,
              (c * lam) ^ (multiNorm α) * ((multiFactorial α : ℝ))⁻¹ *
                (MvPolynomial.eval x (mvPolyPDeriv (α + β) phi)) ^ 2 := by
            have h0mem : (0 : Fin n → ℕ) ∈ multiIndicesLe n (d - t) := by
              rw [mem_multiIndicesLe]; simp [multiNorm_eq_sum]
            rw [← Finset.add_sum_erase _ _ h0mem]
            rw [hv_hc β hβ 0]
            simp only [↓reduceIte, zero_pow two_ne_zero, mul_zero, zero_add]
            refine Finset.sum_congr rfl fun α hα ↦ ?_
            have hne : α ≠ 0 := (Finset.mem_erase.mp hα).1
            rw [hv_hc β hβ α]
            simp only [hne, ↓reduceIte]
            rw [pow_mul, Real.sq_sqrt hc, mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
            have hlam_sq : (lam ^ ((multiNorm α : ℝ) / 2)) ^ 2 = lam ^ (multiNorm α) := by
              rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hlam0]
              rw [show ((multiNorm α : ℝ) / 2) * (2 : ℕ) = (multiNorm α : ℝ) by push_cast; ring,
                Real.rpow_natCast]
            rw [hlam_sq, mul_pow]; ring
    refine (Finset.sum_le_sum hstep1).trans ?_
    have hregrp :
        ∑ β ∈ multiIndicesEq n t, ∑ α ∈ (multiIndicesLe n (d - t)).erase 0,
          (c * lam) ^ (multiNorm α) * ((multiFactorial α : ℝ))⁻¹ *
            (MvPolynomial.eval x (mvPolyPDeriv (α + β) phi)) ^ 2 =
        ∑ j ∈ Finset.Icc (t + 1) d, ∑ γ ∈ multiIndicesEq n j,
          (c * lam) ^ (j - t) * (MvPolynomial.eval x (mvPolyPDeriv γ phi)) ^ 2 *
            ∑ β ∈ (multiIndicesEq n t).filter (fun β ↦ ∀ i, β i ≤ γ i),
              ((multiFactorial (fun i ↦ γ i - β i) : ℝ))⁻¹ := by
      rw [← Finset.sum_product']
      have hbi : ∑ p ∈ (multiIndicesEq n t) ×ˢ ((multiIndicesLe n (d - t)).erase 0),
          (c * lam) ^ (multiNorm p.2) * ((multiFactorial p.2 : ℝ))⁻¹ *
            (MvPolynomial.eval x (mvPolyPDeriv (p.2 + p.1) phi)) ^ 2 =
          ∑ q ∈ ((Finset.Icc (t + 1) d).sigma fun j ↦ multiIndicesEq n j).sigma
              (fun jγ ↦ (multiIndicesEq n t).filter fun β ↦ ∀ i, β i ≤ jγ.2 i),
            (c * lam) ^ (q.1.1 - t) * (MvPolynomial.eval x (mvPolyPDeriv q.1.2 phi)) ^ 2 *
              ((multiFactorial (fun i ↦ q.1.2 i - q.2 i) : ℝ))⁻¹ := by
        refine Finset.sum_bij
          (fun p _ ↦ ⟨⟨multiNorm p.2 + t, p.2 + p.1⟩, p.1⟩) ?_ ?_ ?_ ?_
        · intro ⟨β, α⟩ hp_mem
          rw [Finset.mem_product, mem_multiIndicesEq, Finset.mem_erase,
            mem_multiIndicesLe] at hp_mem
          dsimp only at hp_mem
          have hαpos : 1 ≤ multiNorm α := by
            by_contra h0
            have hz : multiNorm α = 0 := by omega
            apply hp_mem.2.1
            ext i; exact (Finset.sum_eq_zero_iff.mp hz) i (Finset.mem_univ i)
          rw [Finset.mem_sigma, Finset.mem_sigma, Finset.mem_Icc, mem_multiIndicesEq,
            Finset.mem_filter, mem_multiIndicesEq]
          dsimp only
          refine ⟨⟨⟨by omega, by omega⟩, ?_⟩, hp_mem.1, fun i ↦ by simp⟩
          simp_rw [multiNorm_eq_sum] at *
          simp only [Pi.add_apply, Finset.sum_add_distrib, hp_mem.1]
        · intro ⟨β₁, α₁⟩ _ ⟨β₂, α₂⟩ _ heq
          simp only [Sigma.mk.inj_iff] at heq
          rcases heq with ⟨h1, hβ⟩
          have hβ' : β₁ = β₂ := eq_of_heq hβ
          subst hβ'
          have hadd' : α₁ + β₁ = α₂ + β₁ := eq_of_heq h1.2
          have hα : α₁ = α₂ := add_right_cancel hadd'
          subst hα; rfl
        · intro ⟨⟨j, γ⟩, β⟩ hq_mem
          rw [Finset.mem_sigma, Finset.mem_sigma, Finset.mem_Icc, mem_multiIndicesEq,
            Finset.mem_filter, mem_multiIndicesEq] at hq_mem
          dsimp only at hq_mem
          let α : Fin n → ℕ := fun i ↦ γ i - β i
          have hαadd : α + β = γ := by ext i; exact Nat.sub_add_cancel (hq_mem.2.2 i)
          have hαnorm : multiNorm α = j - t := by
            have h1 : multiNorm α + multiNorm β = multiNorm γ := by
              rw [← hαadd]; simp_rw [multiNorm_eq_sum]; simp [Finset.sum_add_distrib]
            omega
          refine ⟨⟨β, α⟩, ?_, ?_⟩
          · rw [Finset.mem_product, mem_multiIndicesEq, Finset.mem_erase, mem_multiIndicesLe]
            dsimp only
            refine ⟨hq_mem.2.1, ?_, by omega⟩
            intro h0; rw [h0] at hαnorm; simp [multiNorm_eq_sum] at hαnorm; omega
          · ext
            · simp; omega
            · exact heq_of_eq hαadd
            · rfl
        · intro ⟨β, α⟩ _
          have hsub : (fun i ↦ (α + β) i - β i) = α := by ext i; simp
          simp only [Nat.add_sub_cancel, hsub]
          ring
      rw [hbi, Finset.sum_sigma, Finset.sum_sigma]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun γ _ ↦ ?_
      dsimp only
      rw [← Finset.mul_sum]
    rw [hregrp]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj_mem := Finset.mem_Icc.mp hj
    rw [polyGradSq_eq_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun γ hγ ↦ ?_
    have hvd := sum_inv_multiFactorial_le γ (t := t) (mem_multiIndicesEq.mp hγ) (by omega) hj_mem.2
    calc (c * lam) ^ (j - t) * (MvPolynomial.eval x (mvPolyPDeriv γ phi)) ^ 2 *
            ∑ β ∈ (multiIndicesEq n t).filter (fun β ↦ ∀ i, β i ≤ γ i),
              ((multiFactorial (fun i ↦ γ i - β i) : ℝ))⁻¹
        ≤ (c * lam) ^ (j - t) * (MvPolynomial.eval x (mvPolyPDeriv γ phi)) ^ 2 *
            (d : ℝ) ^ (j - t) := by
          gcongr
      _ = (lam * (d : ℝ) * c) ^ (j - t) * (MvPolynomial.eval x (mvPolyPDeriv γ phi)) ^ 2 := by
          rw [show (lam * (d : ℝ) * c) ^ (j - t) = (c * lam) ^ (j - t) * (d : ℝ) ^ (j - t) by
            rw [← mul_pow]; congr 1; ring]
          ring
  by_cases hR1 : R = 1
  · subst hR1
    simp only [Nat.cast_one, div_one, Real.rpow_one, pow_one, mul_one]
    have hcs : ∫ y : Fin n → ℝ, polyGradDiffNorm t p x lam y ∂stdGaussPi n ≤
        Real.sqrt (∫ y : Fin n → ℝ, polyGradDiffSq t p x lam y ∂stdGaussPi n) := by
      have hint_sq : Integrable (fun y ↦ polyGradDiffSq t p x lam y) (stdGaussPi n) := by
        unfold polyGradDiffSq
        refine MeasureTheory.integrable_finsetSum _ fun β _ ↦ ?_
        have hsq : (fun y ↦
            (MvPolynomial.eval (fun i ↦ x i + Real.sqrt lam * y i) (mvPolyPDeriv β p) -
              MvPolynomial.eval x (mvPolyPDeriv β phi)) ^ 2) =
            fun y ↦ MvPolynomial.eval y ((vPoly β) ^ 2) := by
          ext y; simp [hv_eval]
        rw [hsq]; exact integrable_eval_stdGaussPi _
      have hint_n : Integrable (fun y ↦ polyGradDiffNorm t p x lam y) (stdGaussPi n) := by
        refine (hint_sq.add (integrable_const (1 : ℝ))).mono' ?_ ?_
        · unfold polyGradDiffNorm
          have hcsq : Continuous (fun y : Fin n → ℝ ↦ polyGradDiffSq t p x lam y) := by
            have hpol : (fun y : Fin n → ℝ ↦ polyGradDiffSq t p x lam y) =
                fun y ↦ MvPolynomial.eval y (∑ β ∈ multiIndicesEq n t, (vPoly β) ^ 2) := by
              ext y; simp [polyGradDiffSq, map_sum, hv_eval, phi]
            rw [hpol]; exact MvPolynomial.continuous_eval _
          exact (Real.continuous_sqrt.comp hcsq).aestronglyMeasurable
        · filter_upwards with y
          rw [Real.norm_eq_abs, abs_of_nonneg (polyGradDiffNorm_nonneg _ _ _ _ _)]
          have hnn := polyGradDiffSq_nonneg t p x lam y
          have hsq := polyGradDiffNorm_nonneg t p x lam y
          have hsq_eq : polyGradDiffNorm t p x lam y ^ 2 = polyGradDiffSq t p x lam y :=
            Real.sq_sqrt hnn
          dsimp only [Pi.add_apply]
          nlinarith
      have hvar : 0 ≤ ∫ y : Fin n → ℝ, (polyGradDiffNorm t p x lam y -
          ∫ z, polyGradDiffNorm t p x lam z ∂stdGaussPi n) ^ 2 ∂stdGaussPi n :=
        integral_nonneg fun _ ↦ sq_nonneg _
      let μE := ∫ z, polyGradDiffNorm t p x lam z ∂stdGaussPi n
      have hexp : ∀ y, (polyGradDiffNorm t p x lam y - μE) ^ 2 =
          polyGradDiffSq t p x lam y - 2 * μE * polyGradDiffNorm t p x lam y + μE ^ 2 := by
        intro y
        have hsq : polyGradDiffNorm t p x lam y ^ 2 = polyGradDiffSq t p x lam y :=
          Real.sq_sqrt (polyGradDiffSq_nonneg _ _ _ _ _)
        nlinarith
      change 0 ≤ ∫ y : Fin n → ℝ, (polyGradDiffNorm t p x lam y - μE) ^ 2 ∂stdGaussPi n at hvar
      simp_rw [hexp] at hvar
      have hsub_int : Integrable (fun y ↦ polyGradDiffSq t p x lam y -
          2 * μE * polyGradDiffNorm t p x lam y) (stdGaussPi n) :=
        hint_sq.sub (hint_n.const_mul (2 * μE))
      rw [integral_add hsub_int (integrable_const _),
        integral_sub hint_sq (hint_n.const_mul (2 * μE)), integral_const_mul, integral_const,
        probReal_univ, smul_eq_mul, one_mul] at hvar
      rw [Real.le_sqrt (integral_nonneg fun _ ↦ polyGradDiffNorm_nonneg _ _ _ _ _)
        (integral_nonneg fun _ ↦ polyGradDiffSq_nonneg _ _ _ _ _)]
      nlinarith
    refine hcs.trans (Real.sqrt_le_sqrt ?_)
    have hrew : ∫ y : Fin n → ℝ, polyGradDiffSq t p x lam y ∂stdGaussPi n =
        ∑ β ∈ multiIndicesEq n t,
          ∫ y : Fin n → ℝ, (polyNoiseOp (Real.sqrt 1) (vPoly β) y) ^ 2 ∂stdGaussPi n := by
      unfold polyGradDiffSq
      rw [MeasureTheory.integral_finsetSum]
      · refine Finset.sum_congr rfl fun β _ ↦ ?_
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        dsimp only
        rw [Real.sqrt_one, polyNoiseOp_eq_gaussianNoiseOp (by norm_num),
          gaussianNoiseOp_one, hv_eval]
      · intro β _
        have hsq : (fun y ↦
            (MvPolynomial.eval (fun i ↦ x i + Real.sqrt lam * y i) (mvPolyPDeriv β p) -
              MvPolynomial.eval x (mvPolyPDeriv β phi)) ^ 2) =
            fun y ↦ MvPolynomial.eval y ((vPoly β) ^ 2) := by
          ext y; simp [hv_eval]
        rw [hsq]; exact integrable_eval_stdGaussPi _
    rw [hrew]
    simpa using hsum_bound 1 zero_le_one
  · have hR2 : 2 ≤ R := by omega
    have hR2r : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR2
    have hRpos : (0 : ℝ) < (R : ℝ) := by linarith
    let r : ℝ := (R : ℝ) / 2
    have hr1 : 1 ≤ r := by dsimp [r]; linarith
    have hr0 : 0 < r := by linarith
    have hmink :
        (∫ y : Fin n → ℝ, (polyGradDiffNorm t p x lam y) ^ R ∂stdGaussPi n) ^ (2 / (R : ℝ)) ≤
        ∑ β ∈ multiIndicesEq n t,
          (∫ y : Fin n → ℝ, |MvPolynomial.eval y (vPoly β)| ^ (R : ℝ) ∂stdGaussPi n) ^
            (2 / (R : ℝ)) := by
      have hr_ne_zero : ENNReal.ofReal r ≠ 0 := by simp [hr0]
      have hr_ne_top : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
      have hge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr1
      have hmem_sq : ∀ β : Fin n → ℕ,
          MemLp (fun y ↦ (MvPolynomial.eval y (vPoly β)) ^ 2)
            (ENNReal.ofReal r) (stdGaussPi n) := by
        intro β
        have h := memLp_eval_stdGaussPi ((vPoly β) ^ 2) hr_ne_top
        simpa [map_pow] using h
      have htri := MeasureTheory.eLpNorm_sum_le (s := multiIndicesEq n t)
        (f := fun β y ↦ (MvPolynomial.eval y (vPoly β)) ^ 2) (μ := stdGaussPi n) hge1
      have hlhs_eq :
          (eLpNorm (∑ β ∈ multiIndicesEq n t, fun y ↦ (MvPolynomial.eval y (vPoly β)) ^ 2)
            (ENNReal.ofReal r) (stdGaussPi n)).toReal =
          (∫ y : Fin n → ℝ, (polyGradDiffNorm t p x lam y) ^ R ∂stdGaussPi n) ^ (2 / (R : ℝ)) := by
        have hsum_fn : (∑ β ∈ multiIndicesEq n t, fun y ↦ (MvPolynomial.eval y (vPoly β)) ^ 2) =
            fun y ↦ polyGradDiffSq t p x lam y := by
          ext y; simp [Finset.sum_apply, polyGradDiffSq, hv_eval, phi]
        have hmem_sum : MemLp (fun y ↦ polyGradDiffSq t p x lam y)
            (ENNReal.ofReal r) (stdGaussPi n) := by
          have hpol : (fun y : Fin n → ℝ ↦ polyGradDiffSq t p x lam y) =
              fun y ↦ MvPolynomial.eval y (∑ β ∈ multiIndicesEq n t, (vPoly β) ^ 2) := by
            ext y; simp [polyGradDiffSq, map_sum, hv_eval, phi]
          rw [hpol]; exact memLp_eval_stdGaussPi _ hr_ne_top
        rw [hsum_fn, eLpNorm_eq_lintegral_rpow_eNorm_toReal hr_ne_zero hr_ne_top
            hmem_sum.aestronglyMeasurable,
          ENNReal.toReal_ofReal hr0.le, ← ENNReal.toReal_rpow]
        have hlin2 : (∫⁻ y, ‖polyGradDiffSq t p x lam y‖ₑ ^ r ∂stdGaussPi n) =
            ∫⁻ y, ENNReal.ofReal ((polyGradDiffNorm t p x lam y) ^ R) ∂stdGaussPi n := by
          refine lintegral_congr fun y ↦ ?_
          rw [Real.eNorm_eq_ofReal (polyGradDiffSq_nonneg _ _ _ _ _),
            ENNReal.ofReal_rpow_of_nonneg (polyGradDiffSq_nonneg _ _ _ _ _) hr0.le]
          congr 1
          rw [polyGradDiffNorm, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
            ← Real.rpow_mul (polyGradDiffSq_nonneg _ _ _ _ _)]
          congr 1; dsimp [r]; ring
        rw [hlin2]
        have hintR : Integrable (fun y ↦ (polyGradDiffNorm t p x lam y) ^ R) (stdGaussPi n) := by
          have hcont : Continuous (fun y : Fin n → ℝ ↦ (polyGradDiffNorm t p x lam y) ^ R) := by
            unfold polyGradDiffNorm
            have hcsq : Continuous (fun y : Fin n → ℝ ↦ polyGradDiffSq t p x lam y) := by
              have hpol : (fun y : Fin n → ℝ ↦ polyGradDiffSq t p x lam y) =
                  fun y ↦ MvPolynomial.eval y (∑ β ∈ multiIndicesEq n t, (vPoly β) ^ 2) := by
                ext y; simp [polyGradDiffSq, map_sum, hv_eval, phi]
              rw [hpol]; exact MvPolynomial.continuous_eval _
            exact (Real.continuous_sqrt.comp hcsq).pow R
          refine ⟨hcont.aestronglyMeasurable, ?_⟩
          rw [HasFiniteIntegral]
          have hlt := hmem_sum.eLpNorm_lt_top
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr_ne_zero hr_ne_top
              hmem_sum.aestronglyMeasurable,
            ENNReal.toReal_ofReal hr0.le] at hlt
          have hfin : (∫⁻ y, ‖polyGradDiffSq t p x lam y‖ₑ ^ r ∂stdGaussPi n) < ⊤ := by
            by_contra htop
            have heq : (∫⁻ y, ‖polyGradDiffSq t p x lam y‖ₑ ^ r ∂stdGaussPi n) = ⊤ :=
              top_le_iff.mp (not_lt.mp htop)
            rw [heq, ENNReal.top_rpow_of_pos (by positivity)] at hlt
            exact lt_irrefl ⊤ hlt
          refine lt_of_eq_of_lt ?_ hfin
          rw [hlin2]
          refine lintegral_congr fun y ↦ ?_
          rw [Real.eNorm_eq_ofReal (pow_nonneg (polyGradDiffNorm_nonneg _ _ _ _ _) R)]
        rw [← integral_eq_lintegral_of_nonneg_ae
          (Filter.Eventually.of_forall fun y ↦ pow_nonneg (polyGradDiffNorm_nonneg _ _ _ _ _) R)
          hintR.aestronglyMeasurable]
        congr 1; dsimp [r]; field_simp [ne_of_gt hRpos]
      have hrhs_eq : (∑ β ∈ multiIndicesEq n t,
          eLpNorm (fun y ↦ (MvPolynomial.eval y (vPoly β)) ^ 2)
            (ENNReal.ofReal r) (stdGaussPi n)).toReal =
          ∑ β ∈ multiIndicesEq n t,
            (∫ y : Fin n → ℝ, |MvPolynomial.eval y (vPoly β)| ^ (R : ℝ) ∂stdGaussPi n) ^
              (2 / (R : ℝ)) := by
        rw [ENNReal.toReal_sum fun β _ ↦ (hmem_sq β).eLpNorm_ne_top]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr_ne_zero hr_ne_top
            (hmem_sq β).aestronglyMeasurable,
          ENNReal.toReal_ofReal hr0.le, ← ENNReal.toReal_rpow]
        have hlin : (∫⁻ y, ‖(MvPolynomial.eval y (vPoly β)) ^ 2‖ₑ ^ r ∂stdGaussPi n) =
            ∫⁻ y, ENNReal.ofReal (|MvPolynomial.eval y (vPoly β)| ^ (R : ℝ)) ∂stdGaussPi n := by
          refine lintegral_congr fun y ↦ ?_
          rw [Real.eNorm_eq_ofReal (sq_nonneg _),
            ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) hr0.le]
          congr 1
          rw [← sq_abs, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (abs_nonneg _)]
          congr 1; dsimp [r]; ring
        rw [hlin]
        have hintβ : Integrable (fun y ↦ |MvPolynomial.eval y (vPoly β)| ^ (R : ℝ))
            (stdGaussPi n) := by
          simpa [Real.rpow_natCast] using integrable_abs_eval_pow_stdGaussPi (vPoly β) R
        rw [← integral_eq_lintegral_of_nonneg_ae
          (Filter.Eventually.of_forall fun y ↦ Real.rpow_nonneg (abs_nonneg _) _)
          hintβ.aestronglyMeasurable]
        congr 1; dsimp [r]; field_simp [ne_of_gt hRpos]
      rw [← hlhs_eq, ← hrhs_eq]
      exact ENNReal.toReal_mono
        (ENNReal.sum_ne_top.mpr fun β _ ↦ (hmem_sq β).eLpNorm_ne_top) htri
    have hhc_terms : ∀ β ∈ multiIndicesEq n t,
        (∫ y : Fin n → ℝ, |MvPolynomial.eval y (vPoly β)| ^ (R : ℝ) ∂stdGaussPi n) ^
            (2 / (R : ℝ)) ≤
          ∫ y : Fin n → ℝ, (polyNoiseOp (Real.sqrt (R : ℝ)) (vPoly β) y) ^ 2 ∂stdGaussPi n := by
      intro β _
      have h1 := thm_hc hR2r (vPoly β)
      have hsq := pow_le_pow_left₀ (Real.rpow_nonneg (integral_nonneg fun _ ↦
        Real.rpow_nonneg (abs_nonneg _) _) _) h1 2
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (integral_nonneg fun _ ↦
        Real.rpow_nonneg (abs_nonneg _) _),
        Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at hsq
      rw [show (1 / (R : ℝ)) * (2 : ℕ) = 2 / (R : ℝ) by push_cast; ring] at hsq
      refine hsq.trans ?_
      rw [integral_polyNoiseOp_sq, integral_polyNoiseOp_sq]
      refine Finset.sum_le_sum fun α _ ↦ ?_
      gcongr
      linarith
    have hsq_bound :
        (∫ y : Fin n → ℝ, (polyGradDiffNorm t p x lam y) ^ R ∂stdGaussPi n) ^ (2 / (R : ℝ)) ≤
          ∑ j ∈ Finset.Icc (t + 1) d,
            (lam * (d : ℝ) * (R : ℝ)) ^ (j - t) * polyGradSq j phi x :=
      hmink.trans ((Finset.sum_le_sum hhc_terms).trans (hsum_bound (R : ℝ) hRpos.le))
    have hsqrt := Real.sqrt_le_sqrt hsq_bound
    have hlhs_sqrt :
        Real.sqrt ((∫ y : Fin n → ℝ, (polyGradDiffNorm t p x lam y) ^ R ∂stdGaussPi n) ^
          (2 / (R : ℝ))) =
        (∫ y : Fin n → ℝ, (polyGradDiffNorm t p x lam y) ^ R ∂stdGaussPi n) ^ (1 / (R : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (integral_nonneg fun _ ↦
        pow_nonneg (polyGradDiffNorm_nonneg _ _ _ _ _) R)]
      congr 1; ring
    rwa [hlhs_sqrt] at hsqrt

end Papers.arxiv_2504_10904
