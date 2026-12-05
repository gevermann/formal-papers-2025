module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Nixon Raj, "Stress-Aware Learning
   under KL Drift via Trust-Decayed Mirror Descent", arXiv:2510.15222 (v1),
   https://arxiv.org/abs/2510.15222v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_15222.MirrorDescentAndDuality

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.MeanInequalities
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Second-Order Trust-Decayed ONS and Bandit TD-MD

Formalizes the second-order Trust-Decayed ONS and Bandit TD-MD analyses (Appendices E–F) of
Gabriel Nixon Raj, *"Stress-Aware Learning under KL Drift via Trust-Decayed Mirror Descent"*
(`arXiv:2510.15222v1`):
- **Trust-Decayed ONS (`\label{thm:ons}`, Appendix E)**: Mahalanobis step
  `IsTdOnsStep`, rank-1 preconditioner `onsDesignMatrix α c g t = α • 1 + ∑_{s ≤ t} c g_s g_sᵀ`,
  elliptical potential `onsDesignMatrix_elliptical_potential_le` (via
  `Matrix.det_add_replicateCol_mul_replicateRow` and AM–GM over eigenvalues), and static-comparator
  regret bounds `trust_decayed_ons_regret` and `trust_decayed_ons_stronglyConvex_regret`.
- **Bandit TD-MD (`\label{thm:bandit}`, Appendix F)**: EXP3 mixture `exp3Mix`,
  loss estimator `banditImportanceEstimator`, stochastic Markov process (`simplexToPMF`,
  `banditState`, `banditAction`, `banditHistPMF`), and unconditional static-comparator regret bound
  `bandit_tdmd_regret` (`4 d √T + 2 κ B ∑ √ε_t`).

## Main declarations & Source correspondence

- ONS (`\label{thm:ons}`, Appendix E): `IsTdOnsStep`, `tdOns_variational_ineq`,
  `tdOns_one_step_ineq`, `onsDesignMatrix`, `onsDesignMatrix_def`, `onsDesignMatrix_posDef`,
  `onsDesignMatrix_inv_quad_le`, `onsDesignMatrix_elliptical_potential_le`,
  `trust_decayed_ons_regret`, `trust_decayed_ons_stronglyConvex_regret`.
- Bandit (`\label{thm:bandit}`, Appendix F): `exp3Mix`, `exp3Mix_weights_apply`,
  `exp3Mix_weights_ge`, `banditImportanceEstimator`, `banditImportanceEstimator_unbiased`,
  `banditImportanceEstimator_second_moment_le`, `banditImportanceEstimator_local_norm_le`,
  `bandit_tdmd_one_step_expected`, `simplexToPMF`, `simplexToPMF_apply`, `simplexToPMF_toReal`,
  `banditState`, `banditState_zero`, `banditState_succ`, `banditState_snoc`, `banditAction`,
  `banditAction_def`, `banditHistPMF`, `banditHistPMF_zero`, `banditHistPMF_succ`,
  `banditState_weights_pos`, `banditHistPMF_succ_apply`, `banditHistPMF_succ_toReal`,
  `sum_banditHistPMF_zero`, `sum_banditHistPMF_succ`, `sum_banditHistPMF_toReal_eq_one`,
  `bandit_tdmd_regret`.

## Formalization Notes

- Both `\label{thm:ons}` and `\label{thm:bandit}` are formalized here for a fixed static
  comparator `u : StdSimplex ℝ (Fin d)` (`trust_decayed_ons_regret`,
  `trust_decayed_ons_stronglyConvex_regret`, and `bandit_tdmd_regret`); dynamic-comparator bounds
  at these rates fail under switching adversaries (see `SecondOrderAndBanditCounterexamples.lean`
  and `README.md`).
- In `\label{thm:ons}`, elliptical potential telescoping bounds `log det H_T - log det H_0` by
  `d log(1 + T η β G_2^2 / (d α))` alongside `(η d / α) κ^2 B^2 ∑ ε_t + 2 κ B ∑ √ε_t`, while
  `trust_decayed_ons_stronglyConvex_regret` covers `μ`-strongly convex losses with
  `H_t = (α + η μ (t + 1)) • 1` and `(d / μ) κ^2 B^2 ∑ ε_t + 2 κ B ∑ √ε_t`.
- In `\label{thm:bandit}`, `bandit_tdmd_one_step_expected` and `bandit_tdmd_regret` model the true
  Markov process over `Fin t → Fin d` (`η = √(log d / (d T))`, `γ ≤ √(d log d / T)`) and decouple
  the bounded stress term before applying the quadratic exponential upper bound, yielding
  `4 d √T + 2 κ B ∑ √ε_t` unconditionally without any `∑ ε_t` quadratic drift term.
-/

public section

open Convexity Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2510_15222

/-! ### Appendix E: Trust-Decayed Online Newton Step (ONS) -/

/-- Mahalanobis proximal Trust-Decayed ONS step `xNext = Π_{Δ_d}^H(x - η H⁻¹ (g + λ σ))`
(Appendix E): `xNext` minimizes `q ↦ η ⟨g + λ σ, q⟩ + (1 / 2) ⟨q - x, H (q - x)⟩` over
`StdSimplex ℝ (Fin d)`. -/
@[expose] def IsTdOnsStep {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (x xNext : StdSimplex ℝ (Fin d)) (g σ : Fin d → ℝ) (η lam : ℝ) : Prop :=
  ∀ q : StdSimplex ℝ (Fin d),
    η * (∑ i : Fin d, (g i + lam * σ i) * xNext.weights i) +
      (1 / 2 : ℝ) * inner ℝ
        ((EuclideanSpace.equiv (Fin d) ℝ).symm (fun i ↦ xNext.weights i - x.weights i))
        (H.toEuclideanLin
          ((EuclideanSpace.equiv (Fin d) ℝ).symm (fun i ↦ xNext.weights i - x.weights i))) ≤
    η * (∑ i : Fin d, (g i + lam * σ i) * q.weights i) +
      (1 / 2 : ℝ) * inner ℝ
        ((EuclideanSpace.equiv (Fin d) ℝ).symm (fun i ↦ q.weights i - x.weights i))
        (H.toEuclideanLin
          ((EuclideanSpace.equiv (Fin d) ℝ).symm (fun i ↦ q.weights i - x.weights i)))

private lemma symmetric_inner_toEuclideanLin {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH_symm : H.IsSymm) (v w : EuclideanSpace ℝ (Fin d)) :
    inner ℝ v (H.toEuclideanLin w) = inner ℝ w (H.toEuclideanLin v) := by
  change ∑ i : Fin d, (∑ j : Fin d, H i j * w.ofLp j) * v.ofLp i =
    ∑ i : Fin d, (∑ j : Fin d, H i j * v.ofLp j) * w.ofLp i
  simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hHij : H j i = H i j := congrFun (congrFun hH_symm i) j
  rw [hHij]; ring

private lemma posDef_inner_toEuclideanLin_nonneg {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH_pos : H.PosDef) (v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ inner ℝ v (H.toEuclideanLin v) := by
  by_cases hv : v = 0
  · simp [hv]
  · let x₀ : Fin d →₀ ℝ := Finsupp.equivFunOnFinite.symm (fun i ↦ v.ofLp i)
    have hx₀ : x₀ ≠ 0 := fun h0 ↦ hv (by ext i; exact DFunLike.congr_fun h0 i)
    have hpos := (hH_pos.2 hx₀).le
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hpos
    have hinner : ∀ i : Fin d, (x₀.sum fun j xj ↦ star (x₀ i) * H i j * xj) =
        ∑ j : Fin d, star (x₀ i) * H i j * x₀ j :=
      fun i ↦ Finsupp.sum_fintype _ _ (fun _ ↦ by simp)
    simp_rw [hinner] at hpos
    have heq : (∑ i : Fin d, ∑ j : Fin d, star (x₀ i) * H i j * x₀ j) =
        inner ℝ v (H.toEuclideanLin v) := by
      change (∑ i : Fin d, ∑ j : Fin d, v.ofLp i * H i j * v.ofLp j) =
        ∑ i : Fin d, (∑ j : Fin d, H i j * v.ofLp j) * v.ofLp i
      simp_rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    linarith

private lemma toEuclideanLin_sub {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    (A - B).toEuclideanLin v = A.toEuclideanLin v - B.toEuclideanLin v := by
  ext i; change ((A - B).mulVec v.ofLp) i = A.mulVec v.ofLp i - B.mulVec v.ofLp i
  rw [Matrix.sub_mulVec, Pi.sub_apply]

private lemma toEuclideanLin_smul {d : ℕ} (c : ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    (c • A).toEuclideanLin v = c • A.toEuclideanLin v := by
  ext i; change ((c • A).mulVec v.ofLp) i = c * A.mulVec v.ofLp i
  rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]

/-- First-order variational inequality for `IsTdOnsStep` on the convex simplex
`StdSimplex ℝ (Fin d)`: for any comparator `u : StdSimplex ℝ (Fin d)`,
`η ⟨g + λ σ, xNext - u⟩ + ⟨xNext - x, H (xNext - u)⟩ ≤ 0`. -/
theorem tdOns_variational_ineq {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH_symm : H.IsSymm)
    {x xNext : StdSimplex ℝ (Fin d)} {g σ : Fin d → ℝ} {η lam : ℝ}
    (hstep : IsTdOnsStep H x xNext g σ η lam) (u : StdSimplex ℝ (Fin d)) :
    η * (∑ i : Fin d, (g i + lam * σ i) * (xNext.weights i - u.weights i)) + inner ℝ
      ((EuclideanSpace.equiv (Fin d) ℝ).symm (fun i ↦ xNext.weights i - x.weights i))
      (H.toEuclideanLin
        ((EuclideanSpace.equiv (Fin d) ℝ).symm (fun i ↦ xNext.weights i - u.weights i))) ≤ 0 := by
  let e := (EuclideanSpace.equiv (Fin d) ℝ).symm
  let v_x : EuclideanSpace ℝ (Fin d) := e (fun i ↦ xNext.weights i - x.weights i)
  let v_u : EuclideanSpace ℝ (Fin d) := e (fun i ↦ u.weights i - xNext.weights i)
  have hconv : ∀ θ : ℝ, 0 < θ → θ ≤ 1 →
      0 ≤ θ * (η * (∑ i : Fin d, (g i + lam * σ i) * (u.weights i - xNext.weights i)) +
            inner ℝ v_x (H.toEuclideanLin v_u)) +
          θ ^ 2 * ((1 / 2 : ℝ) * inner ℝ v_u (H.toEuclideanLin v_u)) := fun θ hθ0 hθ1 ↦ by
    let q : StdSimplex ℝ (Fin d) :=
      { weights := Finsupp.equivFunOnFinite.symm
          (fun i ↦ (1 - θ) * xNext.weights i + θ * u.weights i)
        nonneg := fun i ↦ by
          have := sub_nonneg.mpr hθ1; have := xNext.weights_nonneg i; have := u.weights_nonneg i
          simp only [Finsupp.equivFunOnFinite_symm_apply_apply]; positivity
        total := by
          rw [Finsupp.sum_fintype _ _ (by simp)]
          simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Finset.sum_add_distrib,
            ← Finset.mul_sum, xNext.total_of_fintype, u.total_of_fintype]; ring }
    have hq_w : ∀ i, q.weights i = xNext.weights i + θ * (u.weights i - xNext.weights i) :=
      fun i ↦ by rw [show q.weights i = (1 - θ) * xNext.weights i + θ * u.weights i from
        Finsupp.equivFunOnFinite_symm_apply_apply _ i]; ring
    have hv_q : e (fun i ↦ q.weights i - x.weights i) = v_x + θ • v_u := by
      ext i; change q.weights i - x.weights i =
        (xNext.weights i - x.weights i) + θ * (u.weights i - xNext.weights i); rw [hq_w]; ring
    have hlin_sum : ∑ i : Fin d, (g i + lam * σ i) * q.weights i =
        (∑ i : Fin d, (g i + lam * σ i) * xNext.weights i) +
          θ * (∑ i : Fin d, (g i + lam * σ i) * (u.weights i - xNext.weights i)) := by
      simp_rw [hq_w, mul_add]; rw [Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hquad_exp : inner ℝ (v_x + θ • v_u) (H.toEuclideanLin (v_x + θ • v_u)) =
        inner ℝ v_x (H.toEuclideanLin v_x) + 2 * θ * inner ℝ v_x (H.toEuclideanLin v_u) +
          θ ^ 2 * inner ℝ v_u (H.toEuclideanLin v_u) := by
      rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right, inner_smul_left,
        inner_smul_right, inner_smul_left, inner_smul_right,
        symmetric_inner_toEuclideanLin hH_symm v_u v_x]; simp only [conj_trivial]; ring
    have hopt := hstep q; rw [hlin_sum, hv_q, hquad_exp] at hopt
    change η * (∑ i : Fin d, (g i + lam * σ i) * xNext.weights i) +
      (1 / 2 : ℝ) * inner ℝ v_x (H.toEuclideanLin v_x) ≤ _ at hopt; linarith
  let A : ℝ := η * (∑ i : Fin d, (g i + lam * σ i) * (u.weights i - xNext.weights i)) +
    inner ℝ v_x (H.toEuclideanLin v_u)
  let Bq : ℝ := (1 / 2 : ℝ) * inner ℝ v_u (H.toEuclideanLin v_u)
  have hA_nonneg : 0 ≤ A := by
    by_contra! hA_neg; by_cases hB_le : Bq ≤ 0
    · have h1 := hconv 1 zero_lt_one le_rfl; change 0 ≤ 1 * A + 1 ^ 2 * Bq at h1; linarith
    · push Not at hB_le; let θ : ℝ := min 1 ((-A) / (2 * Bq))
      have hθ_pos : 0 < θ := lt_min zero_lt_one (div_pos (neg_pos.mpr hA_neg) (by linarith))
      have h1 := hconv θ hθ_pos (min_le_left _ _); change 0 ≤ θ * A + θ ^ 2 * Bq at h1
      have hmul : θ * Bq ≤ (-A) / 2 := by
        linarith [(le_div_iff₀ (by linarith : 0 < 2 * Bq)).mp (min_le_right 1 ((-A) / (2 * Bq)))]
      have h2 : θ ^ 2 * Bq ≤ -(θ * A) / 2 := (show θ ^ 2 * Bq = θ * (θ * Bq) by ring).symm ▸
        (mul_le_mul_of_nonneg_left hmul hθ_pos.le).trans_eq (by ring)
      linarith [mul_neg_of_pos_of_neg hθ_pos hA_neg]
  have hv_neg : e (fun i ↦ xNext.weights i - u.weights i) = -v_u := by
    ext i; change xNext.weights i - u.weights i = -(u.weights i - xNext.weights i); ring
  have hsum_neg : (∑ i : Fin d, (g i + lam * σ i) * (xNext.weights i - u.weights i)) =
      -(∑ i : Fin d, (g i + lam * σ i) * (u.weights i - xNext.weights i)) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hv_neg, map_neg, inner_neg_right, hsum_neg]; dsimp [A] at hA_nonneg; linarith

/-- One-step Mahalanobis potential inequality for `IsTdOnsStep` (Appendix E): for symmetric
positive-definite `H` (`hH_pos : H.PosDef`),
`⟨g + λ σ, x - u⟩ ≤ (1 / (2 η)) (‖u - x‖_H^2 - ‖u - xNext‖_H^2) + (η / 2) ‖g + λ σ‖_{H⁻¹}^2`. -/
theorem tdOns_one_step_ineq {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH_pos : H.PosDef)
    {x xNext : StdSimplex ℝ (Fin d)} {g σ : Fin d → ℝ} {η lam : ℝ} (hη : 0 < η)
    (hstep : IsTdOnsStep H x xNext g σ η lam) (u : StdSimplex ℝ (Fin d)) :
    (∑ i : Fin d, (g i + lam * σ i) * (x.weights i - u.weights i)) ≤
      (1 / (2 * η)) * (inner ℝ ((EuclideanSpace.equiv (Fin d) ℝ).symm
          (fun i ↦ u.weights i - x.weights i)) (H.toEuclideanLin
          ((EuclideanSpace.equiv (Fin d) ℝ).symm (fun i ↦ u.weights i - x.weights i))) -
        inner ℝ ((EuclideanSpace.equiv (Fin d) ℝ).symm (fun i ↦ u.weights i - xNext.weights i))
          (H.toEuclideanLin ((EuclideanSpace.equiv (Fin d) ℝ).symm
            (fun i ↦ u.weights i - xNext.weights i)))) +
      (η / 2) * inner ℝ ((EuclideanSpace.equiv (Fin d) ℝ).symm (fun i ↦ g i + lam * σ i))
        (H⁻¹.toEuclideanLin ((EuclideanSpace.equiv (Fin d) ℝ).symm (fun i ↦ g i + lam * σ i))) := by
  let e := (EuclideanSpace.equiv (Fin d) ℝ).symm
  let δ_x : EuclideanSpace ℝ (Fin d) := e (fun i ↦ x.weights i - xNext.weights i)
  let δ_u : EuclideanSpace ℝ (Fin d) := e (fun i ↦ u.weights i - xNext.weights i)
  let δ_ux : EuclideanSpace ℝ (Fin d) := e (fun i ↦ u.weights i - x.weights i)
  let gtilde : EuclideanSpace ℝ (Fin d) := e (fun i ↦ g i + lam * σ i)
  have hH_symm : H.IsSymm := by ext i j; simpa using congrFun (congrFun hH_pos.1 i) j
  have hvi := tdOns_variational_ineq hH_symm hstep u
  have h1 : δ_ux = δ_u - δ_x := by
    ext i; change u.weights i - x.weights i =
      (u.weights i - xNext.weights i) - (x.weights i - xNext.weights i); ring
  have h2 : e (fun i ↦ xNext.weights i - x.weights i) = -δ_x := by
    ext i; change xNext.weights i - x.weights i = -(x.weights i - xNext.weights i); ring
  have h3 : e (fun i ↦ xNext.weights i - u.weights i) = -δ_u := by
    ext i; change xNext.weights i - u.weights i = -(u.weights i - xNext.weights i); ring
  rw [h2, h3, map_neg, inner_neg_left, inner_neg_right, neg_neg] at hvi
  have h_id_three : inner ℝ δ_ux (H.toEuclideanLin δ_ux) - inner ℝ δ_u (H.toEuclideanLin δ_u) =
      inner ℝ δ_x (H.toEuclideanLin δ_x) - 2 * inner ℝ δ_x (H.toEuclideanLin δ_u) := by
    rw [h1, map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
      symmetric_inner_toEuclideanLin hH_symm δ_x δ_u]; ring
  have h_inv_cancel : H.toEuclideanLin (H⁻¹.toEuclideanLin gtilde) = gtilde := by
    have hdet : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH_pos.isUnit
    ext i; change (H.mulVec (H⁻¹.mulVec (fun j ↦ gtilde.ofLp j))) i = gtilde.ofLp i
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv H hdet, Matrix.one_mulVec]
  have h_cs : η * inner ℝ gtilde δ_x ≤ (1 / 2 : ℝ) * inner ℝ δ_x (H.toEuclideanLin δ_x) +
      (η ^ 2 / 2) * inner ℝ gtilde (H⁻¹.toEuclideanLin gtilde) := by
    let w : EuclideanSpace ℝ (Fin d) := δ_x - η • H⁻¹.toEuclideanLin gtilde
    have hw_nonneg := posDef_inner_toEuclideanLin_nonneg hH_pos w
    have hw_exp : inner ℝ w (H.toEuclideanLin w) = inner ℝ δ_x (H.toEuclideanLin δ_x) -
        2 * η * inner ℝ gtilde δ_x + η ^ 2 * inner ℝ gtilde (H⁻¹.toEuclideanLin gtilde) := by
      dsimp [w]; rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, h_inv_cancel,
        symmetric_inner_toEuclideanLin hH_symm (H⁻¹.toEuclideanLin gtilde) δ_x, h_inv_cancel,
        real_inner_comm gtilde δ_x, real_inner_comm (H⁻¹.toEuclideanLin gtilde) gtilde]
      simp only [RCLike.conj_to_real]; ring
    linarith
  have hinner_sum : inner ℝ gtilde δ_x =
      ∑ i : Fin d, (g i + lam * σ i) * (x.weights i - xNext.weights i) := by
    simp only [gtilde, δ_x, e, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]; rfl
  have hsplit_xu : (∑ i : Fin d, (g i + lam * σ i) * (x.weights i - u.weights i)) =
      (∑ i : Fin d, (g i + lam * σ i) * (xNext.weights i - u.weights i)) + inner ℝ gtilde δ_x := by
    rw [hinner_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hmul_vi := mul_le_mul_of_nonneg_left hvi (inv_nonneg.mpr hη.le)
  have hmul_cs := mul_le_mul_of_nonneg_left h_cs (inv_nonneg.mpr hη.le)
  rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hη.ne', one_mul] at hmul_vi hmul_cs
  change _ ≤ (1 / (2 * η)) * (inner ℝ δ_ux (H.toEuclideanLin δ_ux) -
    inner ℝ δ_u (H.toEuclideanLin δ_u)) + (η / 2) * inner ℝ gtilde (H⁻¹.toEuclideanLin gtilde)
  rw [hsplit_xu, h_id_three, mul_sub]
  linarith [show η⁻¹ * ((1 / 2 : ℝ) * inner ℝ δ_x (H.toEuclideanLin δ_x)) =
      (1 / (2 * η)) * inner ℝ δ_x (H.toEuclideanLin δ_x) by field_simp [hη.ne'],
    show η⁻¹ * ((η ^ 2 / 2) * inner ℝ gtilde (H⁻¹.toEuclideanLin gtilde)) =
      (η / 2) * inner ℝ gtilde (H⁻¹.toEuclideanLin gtilde) by field_simp [hη.ne'],
    show (1 / (2 * η)) * (2 * inner ℝ δ_x (H.toEuclideanLin δ_u)) =
      η⁻¹ * inner ℝ δ_x (H.toEuclideanLin δ_u) by field_simp [hη.ne']]

private lemma symmetric_inv_quad_add_le {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosDef) (v w : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (v + w) (H⁻¹.toEuclideanLin (v + w)) ≤
      2 * inner ℝ v (H⁻¹.toEuclideanLin v) + 2 * inner ℝ w (H⁻¹.toEuclideanLin w) := by
  have hHinv := hH.inv
  have hHinv_symm : H⁻¹.IsSymm := by ext i j; simpa using congrFun (congrFun hHinv.1 i) j
  have hnn := posDef_inner_toEuclideanLin_nonneg hHinv (v - w)
  have hid : inner ℝ (v + w) (H⁻¹.toEuclideanLin (v + w)) +
        inner ℝ (v - w) (H⁻¹.toEuclideanLin (v - w)) =
      2 * inner ℝ v (H⁻¹.toEuclideanLin v) + 2 * inner ℝ w (H⁻¹.toEuclideanLin w) := by
    rw [map_add, map_sub, inner_add_left, inner_add_right, inner_add_right, inner_sub_left,
      inner_sub_right, inner_sub_right, symmetric_inner_toEuclideanLin hHinv_symm w v]; ring
  linarith

private lemma simplex_l2_sq_le_two {d : ℕ} (u v : StdSimplex ℝ (Fin d)) :
    ∑ i : Fin d, (u.weights i - v.weights i) ^ 2 ≤ 2 :=
  (show ∑ i : Fin d, (u.weights i - v.weights i) ^ 2 ≤ ∑ i : Fin d, (u.weights i + v.weights i)
    from Finset.sum_le_sum fun i _ ↦ by
      have hu := u.weights_nonneg i; have hu1 := u.weights_apply_le_one i
      have hv := v.weights_nonneg i; have hv1 := v.weights_apply_le_one i
      nlinarith [sq_nonneg (u.weights i - v.weights i)]).trans_eq
    (by rw [Finset.sum_add_distrib, u.total_of_fintype, v.total_of_fintype]; norm_num)

private lemma simplex_stress_inner_le {d : ℕ} (u x : StdSimplex ℝ (Fin d))
    (σ : Fin d → ℝ) {B : ℝ} (hB : 0 ≤ B) (hσ : ∀ i : Fin d, |σ i| ≤ B) :
    ∑ i : Fin d, σ i * (u.weights i - x.weights i) ≤ 2 * B := by
  have h1 : ∑ i : Fin d, |u.weights i - x.weights i| ≤ 2 :=
    (show ∑ i : Fin d, |u.weights i - x.weights i| ≤ ∑ i : Fin d, (u.weights i + x.weights i)
      from Finset.sum_le_sum fun i _ ↦ abs_le.mpr
        ⟨by linarith [u.weights_nonneg i, x.weights_nonneg i],
         by linarith [u.weights_nonneg i, x.weights_nonneg i]⟩).trans_eq
      (by rw [Finset.sum_add_distrib, u.total_of_fintype, x.total_of_fintype]; norm_num)
  exact (show ∑ i : Fin d, σ i * (u.weights i - x.weights i) ≤
      B * ∑ i : Fin d, |u.weights i - x.weights i| by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦
      ((le_abs_self _).trans_eq (abs_mul _ _)).trans
        (mul_le_mul_of_nonneg_right (hσ i) (abs_nonneg _))).trans
    ((mul_le_mul_of_nonneg_left h1 hB).trans_eq (mul_comm B 2))

private lemma sum_range_inv_succ_le_one_add_log {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ Finset.range T, ((t : ℝ) + 1)⁻¹ ≤ 1 + Real.log (T : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T ≠ 0)
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have ha : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hb : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos ha hb)
    rw [Real.log_div ha.ne' hb.ne'] at hlog
    have hdiff : ((m : ℝ) + 1) / ((m : ℝ) + 2) - 1 = -(((m : ℝ) + 2)⁻¹) := by
      field_simp [hb.ne']; ring
    have ih' := ih (by omega : 1 ≤ m + 1)
    simp only [Nat.succ_eq_add_one] at ih' ⊢
    push_cast at ih' ⊢
    simp only [add_assoc, one_add_one_eq_two] at ih' ⊢
    linarith

private lemma smul_one_inner_toEuclideanLin {d : ℕ} (c : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    inner ℝ z ((c • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin z) =
      c * ∑ i : Fin d, (z.ofLp i) ^ 2 := by
  have hid : (c • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin z = c • z := by
    ext i
    change (∑ j : Fin d, (c • (1 : Matrix (Fin d) (Fin d) ℝ)) i j * z.ofLp j) = c * z.ofLp i
    simp [Matrix.one_apply]
  rw [hid, inner_smul_right, real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq]

private lemma vecMulVec_inner_toEuclideanLin {d : ℕ} (a : Fin d → ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    inner ℝ u ((Matrix.vecMulVec a a).toEuclideanLin u) =
      (∑ i : Fin d, a i * u.ofLp i) ^ 2 := by
  change (∑ i : Fin d, (∑ j : Fin d, (a i * a j) * u.ofLp j) * u.ofLp i) = _
  have hid : ∀ i : Fin d, (∑ j : Fin d, (a i * a j) * u.ofLp j) * u.ofLp i =
      (a i * u.ofLp i) * ∑ j : Fin d, a j * u.ofLp j := fun i ↦ by
    rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hid, ← Finset.sum_mul, ← sq]

private lemma sum_sq_le_card_mul_sq {d : ℕ} (v : Fin d → ℝ) {B : ℝ}
    (hv : ∀ i : Fin d, |v i| ≤ B) :
    ∑ i : Fin d, (v i) ^ 2 ≤ (d : ℝ) * B ^ 2 :=
  (show ∑ i : Fin d, (v i) ^ 2 ≤ ∑ _i : Fin d, B ^ 2 from
    Finset.sum_le_sum fun i _ ↦ by have := abs_le.mp (hv i); nlinarith [sq_abs (v i)]).trans_eq
    (by simp [Finset.sum_const, nsmul_eq_mul])

/-- Rank-1 Online Newton Step preconditioner
`H_t = α • 1 + ∑_{s ≤ t} c • Matrix.vecMulVec (g s) (g s)` on `Fin d` (Appendix E). -/
noncomputable def onsDesignMatrix {d : ℕ} (α c : ℝ) (g : ℕ → Fin d → ℝ) (t : ℕ) :
    Matrix (Fin d) (Fin d) ℝ :=
  α • (1 : Matrix (Fin d) (Fin d) ℝ) +
    ∑ s ∈ Finset.range (t + 1), c • Matrix.vecMulVec (g s) (g s)

/-- Unfolding lemma for `onsDesignMatrix`. -/
theorem onsDesignMatrix_def {d : ℕ} (α c : ℝ) (g : ℕ → Fin d → ℝ) (t : ℕ) :
    onsDesignMatrix α c g t =
      α • (1 : Matrix (Fin d) (Fin d) ℝ) +
        ∑ s ∈ Finset.range (t + 1), c • Matrix.vecMulVec (g s) (g s) := by
  unfold onsDesignMatrix; rfl

private noncomputable def onsPreMatrix {d : ℕ} (α c : ℝ) (g : ℕ → Fin d → ℝ) (t : ℕ) :
    Matrix (Fin d) (Fin d) ℝ :=
  α • (1 : Matrix (Fin d) (Fin d) ℝ) +
    ∑ s ∈ Finset.range t, c • Matrix.vecMulVec (g s) (g s)

private lemma onsPreMatrix_zero {d : ℕ} (α c : ℝ) (g : ℕ → Fin d → ℝ) :
    onsPreMatrix α c g 0 = α • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  simp [onsPreMatrix]

private lemma onsPreMatrix_succ {d : ℕ} (α c : ℝ) (g : ℕ → Fin d → ℝ) (t : ℕ) :
    onsPreMatrix α c g (t + 1) = onsPreMatrix α c g t + c • Matrix.vecMulVec (g t) (g t) := by
  simp only [onsPreMatrix, Finset.sum_range_succ, add_assoc]

private lemma onsPreMatrix_posDef {d : ℕ} {α c : ℝ} (hα : 0 < α) (hc : 0 ≤ c)
    (g : ℕ → Fin d → ℝ) (t : ℕ) : (onsPreMatrix α c g t).PosDef :=
  (Matrix.PosDef.one.smul hα).add_posSemidef (Matrix.posSemidef_sum _ fun s _ ↦
    Matrix.PosSemidef.smul
      (by simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (g s)) hc)

private lemma onsPreMatrix_inner_ge {d : ℕ} {α c : ℝ} (hc : 0 ≤ c)
    (g : ℕ → Fin d → ℝ) (t : ℕ) (z : EuclideanSpace ℝ (Fin d)) :
    α * ‖z‖ ^ 2 ≤ inner ℝ z ((onsPreMatrix α c g t).toEuclideanLin z) := by
  induction t with
  | zero => rw [onsPreMatrix_zero, smul_one_inner_toEuclideanLin, ← EuclideanSpace.real_norm_sq_eq]
  | succ k ih =>
    rw [onsPreMatrix_succ, map_add, LinearMap.add_apply, inner_add_right, toEuclideanLin_smul,
      inner_smul_right, vecMulVec_inner_toEuclideanLin]
    linarith [mul_nonneg hc (sq_nonneg (∑ i : Fin d, g k i * z.ofLp i))]

/-- Positive definiteness of `onsDesignMatrix α c g t` for `α > 0` and `c ≥ 0`. -/
theorem onsDesignMatrix_posDef {d : ℕ} {α c : ℝ} (hα : 0 < α) (hc : 0 ≤ c)
    (g : ℕ → Fin d → ℝ) (t : ℕ) : (onsDesignMatrix α c g t).PosDef :=
  onsPreMatrix_posDef hα hc g (t + 1)

/-- Inverse quadratic-form ridge bound for `onsDesignMatrix`:
`⟪w, (onsDesignMatrix α c g t)⁻¹ w⟫ ≤ (1 / α) * ‖w‖^2`. -/
theorem onsDesignMatrix_inv_quad_le {d : ℕ} {α c : ℝ} (hα : 0 < α) (hc : 0 ≤ c)
    (g : ℕ → Fin d → ℝ) (t : ℕ) (w : EuclideanSpace ℝ (Fin d)) :
    inner ℝ w ((onsDesignMatrix α c g t)⁻¹.toEuclideanLin w) ≤ (1 / α) * ‖w‖ ^ 2 := by
  let H := onsDesignMatrix α c g t
  have hH : H.PosDef := onsDesignMatrix_posDef hα hc g t
  let w' : EuclideanSpace ℝ (Fin d) := H⁻¹.toEuclideanLin w
  have hHw' : H.toEuclideanLin w' = w := by
    have hdet : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit
    ext i; change (H.mulVec (H⁻¹.mulVec w.ofLp)) i = w.ofLp i
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv H hdet, Matrix.one_mulVec]
  have hlower : α * ‖w'‖ ^ 2 ≤ inner ℝ w' (H.toEuclideanLin w') :=
    onsPreMatrix_inner_ge hc g (t + 1) w'
  have hcs : α * ‖w'‖ ^ 2 ≤ ‖w'‖ * ‖w‖ := hlower.trans (hHw'.symm ▸ real_inner_le_norm w' w)
  have hw'_le : ‖w'‖ ≤ ‖w‖ / α := by
    rcases (norm_nonneg w').eq_or_lt with hw0 | hw_pos
    · rw [← hw0]; positivity
    · rw [le_div_iff₀ hα, mul_comm]; exact le_of_mul_le_mul_right (by nlinarith) hw_pos
  calc inner ℝ w w' ≤ ‖w‖ * ‖w'‖ := real_inner_le_norm w w'
    _ ≤ ‖w‖ * (‖w‖ / α) := mul_le_mul_of_nonneg_left hw'_le (norm_nonneg w)
    _ = (1 / α) * ‖w‖ ^ 2 := by ring

private lemma log_onsPreMatrix_det_div_le {d : ℕ} [NeZero d]
    {α c G_2 : ℝ} (hα : 0 < α) (hc : 0 ≤ c) (g : ℕ → Fin d → ℝ) (T : ℕ)
    (hg : ∀ t < T, ∑ i : Fin d, (g t i) ^ 2 ≤ G_2 ^ 2) :
    Real.log ((onsPreMatrix α c g T).det / (onsPreMatrix α c g 0).det) ≤
      (d : ℝ) * Real.log (1 + (T : ℝ) * c * G_2 ^ 2 / ((d : ℝ) * α)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  have hVT_pd := onsPreMatrix_posDef hα hc g T
  have hV0_pd := onsPreMatrix_posDef hα hc g 0
  have hH : (onsPreMatrix α c g T).IsHermitian := hVT_pd.1
  let lam := hH.eigenvalues
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ : Fin d ↦ (d : ℝ)⁻¹)
    lam (fun _ _ ↦ by positivity) (by simp [Finset.sum_const, hd_ne])
    (fun i _ ↦ (hVT_pd.eigenvalues_pos i).le)
  have hpow := pow_le_pow_left₀
    (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hVT_pd.eigenvalues_pos i).le _) hamgm d
  rw [← Finset.prod_pow] at hpow
  have hprod_eq : (∏ i : Fin d, (lam i ^ (d : ℝ)⁻¹) ^ d) = (onsPreMatrix α c g T).det := by
    rw [show (onsPreMatrix α c g T).det = ∏ i, lam i by
      simpa [lam] using hH.det_eq_prod_eigenvalues]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hVT_pd.eigenvalues_pos i).le,
      inv_mul_cancel₀ hd_ne, Real.rpow_one]
  have hsum_eq : (∑ i : Fin d, (d : ℝ)⁻¹ * lam i) = (onsPreMatrix α c g T).trace / (d : ℝ) := by
    rw [← Finset.mul_sum, show (∑ i, lam i) = (onsPreMatrix α c g T).trace by
      simpa [lam] using hH.trace_eq_sum_eigenvalues.symm, ← div_eq_inv_mul]
  rw [hprod_eq, hsum_eq] at hpow
  have htr : (onsPreMatrix α c g T).trace ≤ (d : ℝ) * α + (T : ℝ) * c * G_2 ^ 2 := by
    rw [onsPreMatrix, Matrix.trace_add, Matrix.trace_sum, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin, smul_eq_mul, mul_comm (d : ℝ) α]
    refine add_le_add_right ?_ _
    calc ∑ s ∈ Finset.range T, (c • Matrix.vecMulVec (g s) (g s)).trace
        = ∑ s ∈ Finset.range T, c * ∑ i : Fin d, (g s i) ^ 2 :=
          Finset.sum_congr rfl fun s _ ↦ by
            rw [Matrix.trace_smul, Matrix.trace_vecMulVec, smul_eq_mul]
            congr 1; exact Finset.sum_congr rfl fun i _ ↦ (sq _).symm
      _ ≤ ∑ _s ∈ Finset.range T, c * G_2 ^ 2 := Finset.sum_le_sum fun s hs ↦
          mul_le_mul_of_nonneg_left (hg s (Finset.mem_range.mp hs)) hc
      _ = (T : ℝ) * c * G_2 ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hdet0 : (onsPreMatrix α c g 0).det = α ^ d := by simp [onsPreMatrix_zero]
  have hratio_le : (onsPreMatrix α c g T).det / (onsPreMatrix α c g 0).det ≤
      (1 + (T : ℝ) * c * G_2 ^ 2 / ((d : ℝ) * α)) ^ d := by
    rw [hdet0, div_le_iff₀ (pow_pos hα d), ← mul_pow]
    exact hpow.trans (pow_le_pow_left₀ (div_nonneg hVT_pd.posSemidef.trace_nonneg hd_pos.le)
      (by rw [show (1 + (T : ℝ) * c * G_2 ^ 2 / ((d : ℝ) * α)) * α =
            ((d : ℝ) * α + (T : ℝ) * c * G_2 ^ 2) / (d : ℝ) by field_simp [hd_ne, hα.ne']]
          exact div_le_div_of_nonneg_right htr hd_pos.le) d)
  exact (Real.log_le_log (div_pos hVT_pd.det_pos hV0_pd.det_pos) hratio_le).trans_eq
    (by rw [Real.log_pow])

/-- Elliptical potential bound for `onsDesignMatrix` (Appendix E, Sherman–Morrison rank-1
update): if `0 < α`, `0 ≤ c`, and `∑_i (g s i)^2 ≤ G_2^2` for all `s < T`, then
`∑_{t < T} c ‖g_t‖_{(H_t)⁻¹}^2 ≤ d log(1 + T c G_2^2 / (d α))`. -/
theorem onsDesignMatrix_elliptical_potential_le {d : ℕ} [NeZero d]
    {α c G_2 : ℝ} (hα : 0 < α) (hc : 0 ≤ c) (g : ℕ → Fin d → ℝ) (T : ℕ)
    (hg_bound : ∀ t < T, ∑ i : Fin d, (g t i) ^ 2 ≤ G_2 ^ 2) :
    (∑ t ∈ Finset.range T,
      c * inner ℝ ((EuclideanSpace.equiv (Fin d) ℝ).symm (g t))
        ((onsDesignMatrix α c g t)⁻¹.toEuclideanLin
          ((EuclideanSpace.equiv (Fin d) ℝ).symm (g t)))) ≤
      (d : ℝ) * Real.log (1 + (T : ℝ) * c * G_2 ^ 2 / ((d : ℝ) * α)) := by
  let V : ℕ → Matrix (Fin d) (Fin d) ℝ := onsPreMatrix α c g
  have hstep : ∀ s ∈ Finset.range T,
      c * inner ℝ ((EuclideanSpace.equiv (Fin d) ℝ).symm (g s))
          ((onsDesignMatrix α c g s)⁻¹.toEuclideanLin
            ((EuclideanSpace.equiv (Fin d) ℝ).symm (g s))) ≤
        Real.log (V (s + 1)).det - Real.log (V s).det := fun s _ ↦ by
    have hV1_pd := onsPreMatrix_posDef hα hc g (s + 1)
    have hVs_pos := (onsPreMatrix_posDef hα hc g s).det_pos
    have hV1_pos := hV1_pd.det_pos
    let u : Fin d → ℝ := fun i ↦ Real.sqrt c * g s i
    have hback : V s = V (s + 1) + Matrix.replicateCol Unit (-u) * Matrix.replicateRow Unit u := by
      dsimp only [V]; rw [onsPreMatrix_succ]; ext i j
      simp only [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_unique, Matrix.replicateCol_apply,
        Matrix.replicateRow_apply, Pi.neg_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
        smul_eq_mul]
      have hsq : (-u i) * u j = -(c * (g s i * g s j)) := by
        dsimp only [u]; rw [neg_mul, mul_mul_mul_comm, Real.mul_self_sqrt hc]
      linarith
    have hdet := Matrix.det_add_replicateCol_mul_replicateRow (ι := Unit) hV1_pos.ne'.isUnit (-u) u
    have hdu := Matrix.det_unique
      (1 + Matrix.replicateRow Unit u * (V (s + 1))⁻¹ * Matrix.replicateCol Unit (-u))
    rw [← hback, hdu] at hdet
    let q : ℝ := c * inner ℝ ((EuclideanSpace.equiv (Fin d) ℝ).symm (g s))
      ((onsDesignMatrix α c g s)⁻¹.toEuclideanLin ((EuclideanSpace.equiv (Fin d) ℝ).symm (g s)))
    have hscalar : (1 + Matrix.replicateRow Unit u * (V (s + 1))⁻¹ *
        Matrix.replicateCol Unit (-u) : Matrix Unit Unit ℝ) default default = 1 - q := by
      simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, Matrix.replicateRow_apply,
        Matrix.replicateCol_apply, Pi.neg_apply]
      have hinner : (∑ i : Fin d, (∑ j : Fin d, u j * (V (s + 1))⁻¹ j i) * (-u i)) = -q := by
        have hq' : q = inner ℝ ((EuclideanSpace.equiv (Fin d) ℝ).symm u)
            ((V (s + 1))⁻¹.toEuclideanLin ((EuclideanSpace.equiv (Fin d) ℝ).symm u)) := by
          have heu : (EuclideanSpace.equiv (Fin d) ℝ).symm u =
              Real.sqrt c • (EuclideanSpace.equiv (Fin d) ℝ).symm (g s) := by
            ext i; change Real.sqrt c * g s i = Real.sqrt c * g s i; rfl
          rw [heu, map_smul, inner_smul_left, inner_smul_right]; simp only [conj_trivial]
          rw [← mul_assoc, Real.mul_self_sqrt hc]; rfl
        rw [hq']; change (∑ i : Fin d, (∑ j : Fin d, u j * (V (s + 1))⁻¹ j i) * (-u i)) =
          -(∑ j : Fin d, (∑ i : Fin d, (V (s + 1))⁻¹ j i * u i) * u j)
        simp_rw [Finset.sum_mul]; rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hinner]; ring
    rw [hscalar] at hdet
    have h1mq_pos : 0 < 1 - q := by
      by_contra! hle
      have hnonpos : (V s).det ≤ 0 := hdet ▸ mul_nonpos_of_nonneg_of_nonpos hV1_pos.le hle; linarith
    have hratio : (V s).det / (V (s + 1)).det = 1 - q := by
      rw [hdet, mul_div_cancel_left₀ _ hV1_pos.ne']
    have hlog : Real.log (V s).det - Real.log (V (s + 1)).det ≤ -q := by
      rw [← Real.log_div hVs_pos.ne' hV1_pos.ne', hratio]
      linarith [Real.log_le_sub_one_of_pos h1mq_pos]
    linarith
  calc (∑ t ∈ Finset.range T, c * inner ℝ ((EuclideanSpace.equiv (Fin d) ℝ).symm (g t))
        ((onsDesignMatrix α c g t)⁻¹.toEuclideanLin
          ((EuclideanSpace.equiv (Fin d) ℝ).symm (g t))))
      ≤ ∑ s ∈ Finset.range T, (Real.log (V (s + 1)).det - Real.log (V s).det) :=
        Finset.sum_le_sum hstep
    _ = Real.log ((V T).det / (V 0).det) := by
        rw [Finset.sum_range_sub (fun s ↦ Real.log (V s).det) T,
          Real.log_div (onsPreMatrix_posDef hα hc g T).det_pos.ne'
            (onsPreMatrix_posDef hα hc g 0).det_pos.ne']
    _ ≤ _ := log_onsPreMatrix_det_div_le hα hc g T hg_bound

/-- Unconditional regret bound for Trust-Decayed ONS (`\label{thm:ons}`, Appendix E) under
`β`-exp-concavity (`f_t(x_t) - f_t(u) ≤ ⟨g_t, x_t - u⟩ - (β / 2) ⟨g_t, x_t - u⟩^2`) with
rank-1 design matrix `H_t = onsDesignMatrix α (η * β) g t` and `λ_t = κ √ε_t`:
`Reg_T(u) ≤ α / η + (d / β) log(1 + T η β G_2^2 / (d α)) + (η d / α) κ^2 B^2 ∑ ε_t +`
`2 κ B ∑ √ε_t`. -/
theorem trust_decayed_ons_regret {d : ℕ} [NeZero d]
    {T : ℕ} (hT : 1 ≤ T) {𝓩 : Type*} [MeasurableSpace 𝓩]
    (D : ℕ → Measure 𝓩) (f : ℕ → StdSimplex ℝ (Fin d) → ℝ)
    (x : ℕ → StdSimplex ℝ (Fin d)) (xStar : StdSimplex ℝ (Fin d))
    (g σ : ℕ → Fin d → ℝ) {α η β G_2 B κ : ℝ}
    (hα : 0 < α) (hη : 0 < η) (hβ : 0 < β) (hB : 0 ≤ B) (hκ : 0 ≤ κ)
    (hg_bound : ∀ t < T, ∑ i : Fin d, (g t i) ^ 2 ≤ G_2 ^ 2) (hσ_bound : ∀ t i, |σ t i| ≤ B)
    (hexp_concave : ∀ t : ℕ, f t (x t) - f t xStar ≤
      (∑ i : Fin d, g t i * ((x t).weights i - xStar.weights i)) -
        (β / 2) * (∑ i : Fin d, g t i * ((x t).weights i - xStar.weights i)) ^ 2)
    (hons : ∀ t : ℕ, IsTdOnsStep (onsDesignMatrix α (η * β) g t) (x t) (x (t + 1)) (g t) (σ t) η
      (if t = 0 then 0 else κ * Real.sqrt (klDrift D (t - 1)))) :
    Optimization.dynamicRegret f x (fun _ ↦ xStar) T ≤ α / η +
      ((d : ℝ) / β) * Real.log (1 + (T : ℝ) * η * β * G_2 ^ 2 / ((d : ℝ) * α)) +
      (η * (d : ℝ) / α) * κ ^ 2 * B ^ 2 * (∑ t ∈ Finset.range (T - 1), klDrift D t) +
      2 * κ * B * (∑ t ∈ Finset.range (T - 1), Real.sqrt (klDrift D t)) := by
  let e := (EuclideanSpace.equiv (Fin d) ℝ).symm
  let c : ℝ := η * β; have hc : 0 ≤ c := mul_nonneg hη.le hβ.le
  let lam : ℕ → ℝ := fun s ↦ if s = 0 then 0 else κ * Real.sqrt (klDrift D (s - 1))
  let V : ℕ → Matrix (Fin d) (Fin d) ℝ := onsPreMatrix α c g
  let w : ℕ → EuclideanSpace ℝ (Fin d) := fun t ↦ e (fun i ↦ xStar.weights i - (x t).weights i)
  let Φ : ℕ → ℝ := fun t ↦ (1 / (2 * η)) * inner ℝ (w t) ((V t).toEuclideanLin (w t))
  have hlam : ∀ t, 0 ≤ lam t := fun t ↦ by
    dsimp [lam]; split_ifs <;> [exact le_rfl; exact mul_nonneg hκ (Real.sqrt_nonneg _)]
  have hΦ_nonneg : 0 ≤ Φ T := mul_nonneg (by positivity)
    (posDef_inner_toEuclideanLin_nonneg (onsPreMatrix_posDef hα hc g T) (w T))
  have hΦ_init : Φ 0 ≤ α / η := by
    dsimp [Φ, V]; rw [onsPreMatrix_zero, smul_one_inner_toEuclideanLin]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (simplex_l2_sq_le_two xStar (x 0)) hα.le) (by positivity)).trans_eq (by field_simp [hη.ne'])
  have hround : ∀ t : ℕ, f t (x t) - f t xStar ≤ (Φ t - Φ (t + 1)) +
      η * inner ℝ (e (g t)) ((onsDesignMatrix α c g t)⁻¹.toEuclideanLin (e (g t))) +
      η * (lam t) ^ 2 * inner ℝ (e (σ t))
        ((onsDesignMatrix α c g t)⁻¹.toEuclideanLin (e (σ t))) + 2 * B * lam t := fun t ↦ by
    have hH_pd := onsDesignMatrix_posDef hα hc g t
    have hstep := tdOns_one_step_ineq hH_pd hη (hons t) xStar; rw [mul_sub] at hstep
    have hV1 : V (t + 1) = onsDesignMatrix α c g t := rfl
    have hrank1 : inner ℝ (w t) ((onsDesignMatrix α c g t).toEuclideanLin (w t)) -
        inner ℝ (w t) ((V t).toEuclideanLin (w t)) =
        c * (∑ i : Fin d, g t i * ((x t).weights i - xStar.weights i)) ^ 2 := by
      have hdiff : onsDesignMatrix α c g t - V t = c • Matrix.vecMulVec (g t) (g t) := by
        rw [← hV1]; dsimp [V]; rw [onsPreMatrix_succ, add_sub_cancel_left]
      rw [← inner_sub_right, ← toEuclideanLin_sub, hdiff, toEuclideanLin_smul, inner_smul_right,
        vecMulVec_inner_toEuclideanLin, show (∑ i : Fin d, g t i * (w t).ofLp i) =
          -(∑ i : Fin d, g t i * ((x t).weights i - xStar.weights i)) by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by change g t i * (xStar.weights i - _) = _; ring,
        neg_sq]
    have hcurv_eq : (1 / (2 * η)) *
        inner ℝ (w t) ((onsDesignMatrix α c g t).toEuclideanLin (w t)) - Φ t =
        (β / 2) * (∑ i : Fin d, g t i * ((x t).weights i - xStar.weights i)) ^ 2 := by
      dsimp only [Φ]; rw [← mul_sub, hrank1]; dsimp only [c]; field_simp [hη.ne']
    have hΦ_succ : Φ (t + 1) = (1 / (2 * η)) *
        inner ℝ (w (t + 1)) ((onsDesignMatrix α c g t).toEuclideanLin (w (t + 1))) := by
      dsimp only [Φ]; rw [hV1]
    have hsplit_g : (∑ i : Fin d, g t i * ((x t).weights i - xStar.weights i)) =
        (∑ i : Fin d, (g t i + lam t * σ t i) * ((x t).weights i - xStar.weights i)) +
          lam t * ∑ i : Fin d, σ t i * (xStar.weights i - (x t).weights i) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hstress := (mul_le_mul_of_nonneg_left
      (simplex_stress_inner_le xStar (x t) (σ t) hB (hσ_bound t)) (hlam t)).trans_eq
      (by ring : lam t * (2 * B) = 2 * B * lam t)
    have hη_quad : (η / 2) * inner ℝ (e (fun i ↦ g t i + lam t * σ t i))
          ((onsDesignMatrix α c g t)⁻¹.toEuclideanLin (e (fun i ↦ g t i + lam t * σ t i))) ≤
        η * inner ℝ (e (g t)) ((onsDesignMatrix α c g t)⁻¹.toEuclideanLin (e (g t))) +
          η * (lam t) ^ 2 *
            inner ℝ (e (σ t)) ((onsDesignMatrix α c g t)⁻¹.toEuclideanLin (e (σ t))) := by
      rw [show e (fun i ↦ g t i + lam t * σ t i) = e (g t) + lam t • e (σ t) by
        ext i; change _ = g t i + lam t * σ t i; rfl]
      have h1 := symmetric_inv_quad_add_le hH_pd (e (g t)) (lam t • e (σ t))
      rw [map_smul, inner_smul_left, inner_smul_right] at h1; simp only [conj_trivial] at h1
      exact (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ η / 2)).trans_eq (by ring)
    have h_exc := hexp_concave t
    dsimp only [lam, w, e, c] at hstep hcurv_eq hΦ_succ hη_quad hstress hsplit_g ⊢; linarith
  have hpot_sum : ∑ t ∈ Finset.range T, (Φ t - Φ (t + 1)) ≤ α / η := by
    have h := Finset.sum_range_sub (fun t ↦ -Φ t) T
    simp only [sub_neg_eq_add, neg_add_eq_sub] at h; linarith
  have hellip : (∑ t ∈ Finset.range T,
        η * inner ℝ (e (g t)) ((onsDesignMatrix α c g t)⁻¹.toEuclideanLin (e (g t)))) ≤
      ((d : ℝ) / β) * Real.log (1 + (T : ℝ) * η * β * G_2 ^ 2 / ((d : ℝ) * α)) := by
    have hpot := onsDesignMatrix_elliptical_potential_le hα hc g T hg_bound
    rw [show (∑ t ∈ Finset.range T,
          η * inner ℝ (e (g t)) ((onsDesignMatrix α c g t)⁻¹.toEuclideanLin (e (g t)))) =
        (1 / β) * ∑ t ∈ Finset.range T,
          c * inner ℝ (e (g t)) ((onsDesignMatrix α c g t)⁻¹.toEuclideanLin (e (g t))) by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      dsimp only [c]; field_simp [hβ.ne']]
    exact (mul_le_mul_of_nonneg_left hpot (by positivity : 0 ≤ 1 / β)).trans_eq
      (by rw [show (T : ℝ) * c = (T : ℝ) * η * β by dsimp [c]; ring]; ring)
  have hstress_quad : (∑ t ∈ Finset.range T, η * (lam t) ^ 2 *
        inner ℝ (e (σ t)) ((onsDesignMatrix α c g t)⁻¹.toEuclideanLin (e (σ t)))) ≤
      (η * (d : ℝ) / α) * κ ^ 2 * B ^ 2 * (∑ t ∈ Finset.range (T - 1), klDrift D t) := by
    have hterm : ∀ t ∈ Finset.range T, η * (lam t) ^ 2 *
          inner ℝ (e (σ t)) ((onsDesignMatrix α c g t)⁻¹.toEuclideanLin (e (σ t))) ≤
        (η * (d : ℝ) / α) * ((lam t) ^ 2 * B ^ 2) := fun t _ ↦ by
      have hinv := onsDesignMatrix_inv_quad_le hα hc g t (e (σ t))
      have hσ_l2 : ‖e (σ t)‖ ^ 2 ≤ (d : ℝ) * B ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]; exact sum_sq_le_card_mul_sq (σ t) (hσ_bound t)
      have h1 : inner ℝ (e (σ t)) ((onsDesignMatrix α c g t)⁻¹.toEuclideanLin (e (σ t))) ≤
          ((d : ℝ) / α) * B ^ 2 :=
        hinv.trans ((mul_le_mul_of_nonneg_left hσ_l2 (by positivity)).trans_eq (by ring))
      exact (mul_le_mul_of_nonneg_left h1 (mul_nonneg hη.le (sq_nonneg (lam t)))).trans_eq (by ring)
    exact (Finset.sum_le_sum hterm).trans_eq
      (by rw [← Finset.mul_sum, sum_lam_sq_mul_klDrift_eq D κ B hT]; ring)
  have hlam_sum := sum_lam_klDrift_eq D κ hT
  calc Optimization.dynamicRegret f x (fun _ ↦ xStar) T
      ≤ ∑ t ∈ Finset.range T, ((Φ t - Φ (t + 1)) +
          η * inner ℝ (e (g t)) ((onsDesignMatrix α c g t)⁻¹.toEuclideanLin (e (g t))) +
          η * (lam t) ^ 2 * inner ℝ (e (σ t))
            ((onsDesignMatrix α c g t)⁻¹.toEuclideanLin (e (σ t))) + 2 * B * lam t) :=
        Finset.sum_le_sum fun t _ ↦ hround t
    _ = (∑ t ∈ Finset.range T, (Φ t - Φ (t + 1))) + (∑ t ∈ Finset.range T,
          η * inner ℝ (e (g t)) ((onsDesignMatrix α c g t)⁻¹.toEuclideanLin (e (g t)))) +
        (∑ t ∈ Finset.range T, η * (lam t) ^ 2 *
          inner ℝ (e (σ t)) ((onsDesignMatrix α c g t)⁻¹.toEuclideanLin (e (σ t)))) +
        2 * B * (∑ t ∈ Finset.range T, lam t) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ _ := by rw [hlam_sum]; linarith [show 2 * B * (κ * ∑ t ∈ Finset.range (T - 1),
          Real.sqrt (klDrift D t)) = 2 * κ * B *
          (∑ t ∈ Finset.range (T - 1), Real.sqrt (klDrift D t)) by ring]

/-- Strongly convex variant of Trust-Decayed ONS (`\label{thm:ons}`, Appendix E): for `μ`-strongly
convex losses (`f_t(x_t) - f_t(u) ≤ ⟨g_t, x_t - u⟩ - (μ / 2) ‖x_t - u‖_2^2`) with preconditioners
`H_t = (α + η μ (t + 1)) • 1` and `λ_t = κ √ε_t`, Trust-Decayed ONS satisfies
`Reg_T(u) ≤ α / η + (G_2^2 / μ) (1 + log T) + (d / μ) κ^2 B^2 ∑ ε_t + 2 κ B ∑ √ε_t`. -/
theorem trust_decayed_ons_stronglyConvex_regret {d : ℕ} {T : ℕ} (hT : 1 ≤ T)
    {𝓩 : Type*} [MeasurableSpace 𝓩] (D : ℕ → Measure 𝓩) (f : ℕ → StdSimplex ℝ (Fin d) → ℝ)
    (x : ℕ → StdSimplex ℝ (Fin d)) (xStar : StdSimplex ℝ (Fin d)) (g σ : ℕ → Fin d → ℝ)
    {α η μ G_2 B κ : ℝ} (hα : 0 < α) (hη : 0 < η) (hμ : 0 < μ) (hG : 0 ≤ G_2)
    (hB : 0 ≤ B) (hκ : 0 ≤ κ) (hg_bound : ∀ t < T, ∑ i : Fin d, (g t i) ^ 2 ≤ G_2 ^ 2)
    (hσ_bound : ∀ t i, |σ t i| ≤ B) (hstrong : ∀ t : ℕ, f t (x t) - f t xStar ≤
      (∑ i : Fin d, g t i * ((x t).weights i - xStar.weights i)) -
        (μ / 2) * ∑ i : Fin d, ((x t).weights i - xStar.weights i) ^ 2)
    (hons : ∀ t : ℕ, IsTdOnsStep ((α + η * μ * ((t : ℝ) + 1)) • (1 : Matrix (Fin d) (Fin d) ℝ))
      (x t) (x (t + 1)) (g t) (σ t) η
      (if t = 0 then 0 else κ * Real.sqrt (klDrift D (t - 1)))) :
    Optimization.dynamicRegret f x (fun _ ↦ xStar) T ≤
      α / η + (G_2 ^ 2 / μ) * (1 + Real.log (T : ℝ)) +
      ((d : ℝ) / μ) * κ ^ 2 * B ^ 2 * (∑ t ∈ Finset.range (T - 1), klDrift D t) +
      2 * κ * B * (∑ t ∈ Finset.range (T - 1), Real.sqrt (klDrift D t)) := by
  let e := (EuclideanSpace.equiv (Fin d) ℝ).symm
  let lam : ℕ → ℝ := fun s ↦ if s = 0 then 0 else κ * Real.sqrt (klDrift D (s - 1))
  let cseq : ℕ → ℝ := fun t ↦ α + η * μ * (t : ℝ)
  let Φ : ℕ → ℝ := fun t ↦ (cseq t / (2 * η)) * ∑ i : Fin d, (xStar.weights i - (x t).weights i) ^ 2
  have hlam : ∀ t, 0 ≤ lam t := fun t ↦ by
    dsimp [lam]; split_ifs <;> [exact le_rfl; exact mul_nonneg hκ (Real.sqrt_nonneg _)]
  have hcseq_pos : ∀ t, 0 < cseq t := fun t ↦ by dsimp [cseq]; positivity
  have hΦ_nonneg : 0 ≤ Φ T := mul_nonneg (div_nonneg (hcseq_pos T).le (by positivity))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hΦ_init : Φ 0 ≤ α / η := by
    dsimp [Φ, cseq]; simp only [Nat.cast_zero, mul_zero, add_zero]
    exact (mul_le_mul_of_nonneg_left (simplex_l2_sq_le_two xStar (x 0))
      (by positivity : 0 ≤ α / (2 * η))).trans_eq (by field_simp [hη.ne'])
  have hround : ∀ t ∈ Finset.range T, f t (x t) - f t xStar ≤ (Φ t - Φ (t + 1)) +
      (1 / μ) * ((t : ℝ) + 1)⁻¹ * G_2 ^ 2 + ((d : ℝ) / μ) * ((lam t) ^ 2 * B ^ 2) +
      2 * B * lam t := fun t ht ↦ by
    let ct : ℝ := cseq (t + 1)
    have hct_eq : ct = α + η * μ * ((t : ℝ) + 1) := by dsimp [ct, cseq]; push_cast; ring
    have hct_pos : 0 < ct := hcseq_pos (t + 1)
    let Ht : Matrix (Fin d) (Fin d) ℝ := ct • (1 : Matrix (Fin d) (Fin d) ℝ)
    have hstep := tdOns_one_step_ineq (Matrix.PosDef.one.smul hct_pos) hη
      (by rw [hct_eq]; exact hons t) xStar
    have hinv_mat : Ht⁻¹ = ct⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      let k : ℝˣ := Units.mk0 ct hct_pos.ne'; dsimp only [Ht]
      rw [show ct • (1 : Matrix (Fin d) (Fin d) ℝ) = k • 1 from (Units.smul_def k 1).symm,
        Matrix.inv_smul' 1 k (by simp), inv_one, Units.smul_def]; rfl
    have hsq_sum : ∑ i : Fin d, (g t i + lam t * σ t i) ^ 2 ≤
        2 * G_2 ^ 2 + 2 * (d : ℝ) * ((lam t) ^ 2 * B ^ 2) := by
      have hg2 := hg_bound t (Finset.mem_range.mp ht)
      have hσ2 := sum_sq_le_card_mul_sq (σ t) (hσ_bound t)
      have hle : ∑ i : Fin d, (g t i + lam t * σ t i) ^ 2 ≤
          2 * (∑ i : Fin d, (g t i) ^ 2) + 2 * (lam t) ^ 2 * (∑ i : Fin d, (σ t i) ^ 2) :=
        (show ∑ i : Fin d, (g t i + lam t * σ t i) ^ 2 ≤
            ∑ i : Fin d, (2 * (g t i) ^ 2 + 2 * (lam t * σ t i) ^ 2) from
          Finset.sum_le_sum fun i _ ↦ by nlinarith [sq_nonneg (g t i - lam t * σ t i)]).trans_eq
          (by simp_rw [Finset.sum_add_distrib, mul_pow, ← mul_assoc, ← Finset.mul_sum])
      nlinarith [sq_nonneg (lam t)]
    have hquad_term : (η / 2) * inner ℝ (e (fun i ↦ g t i + lam t * σ t i))
          (Ht⁻¹.toEuclideanLin (e (fun i ↦ g t i + lam t * σ t i))) ≤
        (1 / μ) * ((t : ℝ) + 1)⁻¹ * G_2 ^ 2 + ((d : ℝ) / μ) * ((lam t) ^ 2 * B ^ 2) := by
      rw [hinv_mat, smul_one_inner_toEuclideanLin]
      change (η / 2) * (ct⁻¹ * ∑ i : Fin d, (g t i + lam t * σ t i) ^ 2) ≤ _
      have hct_lb1 : η * μ * ((t : ℝ) + 1) ≤ ct := by rw [hct_eq]; linarith
      have hct_lb2 : η * μ ≤ ct := by
        rw [hct_eq]; nlinarith [mul_pos hη hμ, show (1 : ℝ) ≤ (t : ℝ) + 1 by linarith]
      have hrate1 : η * ct⁻¹ * G_2 ^ 2 ≤ (1 / μ) * ((t : ℝ) + 1)⁻¹ * G_2 ^ 2 :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hct_lb1)
          hη.le) (pow_nonneg hG 2)).trans_eq (by field_simp [hη.ne', hμ.ne'])
      have hrate2 : η * ct⁻¹ * ((d : ℝ) * ((lam t) ^ 2 * B ^ 2)) ≤
          ((d : ℝ) / μ) * ((lam t) ^ 2 * B ^ 2) :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (inv_anti₀ (mul_pos hη hμ) hct_lb2)
          hη.le) (by positivity)).trans_eq (by field_simp [hη.ne', hμ.ne'])
      have hm := mul_le_mul_of_nonneg_left hsq_sum (by positivity : 0 ≤ (η / 2) * ct⁻¹); linarith
    have hpot_diff : (1 / (2 * η)) * (inner ℝ (e (fun i ↦ xStar.weights i - (x t).weights i))
            (Ht.toEuclideanLin (e (fun i ↦ xStar.weights i - (x t).weights i))) -
          inner ℝ (e (fun i ↦ xStar.weights i - (x (t + 1)).weights i))
            (Ht.toEuclideanLin (e (fun i ↦ xStar.weights i - (x (t + 1)).weights i)))) -
        (μ / 2) * ∑ i : Fin d, ((x t).weights i - xStar.weights i) ^ 2 = Φ t - Φ (t + 1) := by
      dsimp only [Ht]; rw [smul_one_inner_toEuclideanLin, smul_one_inner_toEuclideanLin]
      change (1 / (2 * η)) * (ct * (∑ i : Fin d, (xStar.weights i - (x t).weights i) ^ 2) -
          ct * (∑ i : Fin d, (xStar.weights i - (x (t + 1)).weights i) ^ 2)) -
        (μ / 2) * ∑ i : Fin d, ((x t).weights i - xStar.weights i) ^ 2 = Φ t - Φ (t + 1)
      have hsq_sym : (∑ i : Fin d, (xStar.weights i - (x t).weights i) ^ 2) =
          ∑ i : Fin d, ((x t).weights i - xStar.weights i) ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ by ring
      dsimp only [Φ, ct, cseq]; push_cast; rw [hsq_sym]; field_simp [hη.ne']; ring
    have hsplit_g : (∑ i : Fin d, g t i * ((x t).weights i - xStar.weights i)) =
        (∑ i : Fin d, (g t i + lam t * σ t i) * ((x t).weights i - xStar.weights i)) +
          lam t * ∑ i : Fin d, σ t i * (xStar.weights i - (x t).weights i) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hstress := (mul_le_mul_of_nonneg_left
      (simplex_stress_inner_le xStar (x t) (σ t) hB (hσ_bound t)) (hlam t)).trans_eq
      (by ring : lam t * (2 * B) = 2 * B * lam t)
    have hsc := hstrong t
    dsimp only [lam, e] at hstep hquad_term hpot_diff hstress hsplit_g ⊢; linarith
  have hpot_sum : ∑ t ∈ Finset.range T, (Φ t - Φ (t + 1)) ≤ α / η := by
    have htele := Finset.sum_range_sub (fun t ↦ -Φ t) T
    simp only [sub_neg_eq_add, neg_add_eq_sub] at htele; linarith
  have hharm : (∑ t ∈ Finset.range T, (1 / μ) * ((t : ℝ) + 1)⁻¹ * G_2 ^ 2) ≤
      (G_2 ^ 2 / μ) * (1 + Real.log (T : ℝ)) :=
    (show (∑ t ∈ Finset.range T, (1 / μ) * ((t : ℝ) + 1)⁻¹ * G_2 ^ 2) =
        (G_2 ^ 2 / μ) * ∑ t ∈ Finset.range T, ((t : ℝ) + 1)⁻¹ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by ring).symm ▸
      mul_le_mul_of_nonneg_left (sum_range_inv_succ_le_one_add_log hT) (by positivity)
  have hstress_quad : (∑ t ∈ Finset.range T, ((d : ℝ) / μ) * ((lam t) ^ 2 * B ^ 2)) =
      ((d : ℝ) / μ) * κ ^ 2 * B ^ 2 * (∑ t ∈ Finset.range (T - 1), klDrift D t) := by
    rw [← Finset.mul_sum, sum_lam_sq_mul_klDrift_eq D κ B hT]; ring
  have hlam_sum := sum_lam_klDrift_eq D κ hT
  calc Optimization.dynamicRegret f x (fun _ ↦ xStar) T
      ≤ ∑ t ∈ Finset.range T, ((Φ t - Φ (t + 1)) + (1 / μ) * ((t : ℝ) + 1)⁻¹ * G_2 ^ 2 +
          ((d : ℝ) / μ) * ((lam t) ^ 2 * B ^ 2) + 2 * B * lam t) := Finset.sum_le_sum hround
    _ = (∑ t ∈ Finset.range T, (Φ t - Φ (t + 1))) + (∑ t ∈ Finset.range T,
          (1 / μ) * ((t : ℝ) + 1)⁻¹ * G_2 ^ 2) + (∑ t ∈ Finset.range T,
          ((d : ℝ) / μ) * ((lam t) ^ 2 * B ^ 2)) + 2 * B * (∑ t ∈ Finset.range T, lam t) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ _ := by rw [hstress_quad, hlam_sum]; linarith [show 2 * B * (κ *
          ∑ t ∈ Finset.range (T - 1), Real.sqrt (klDrift D t)) = 2 * κ * B *
          (∑ t ∈ Finset.range (T - 1), Real.sqrt (klDrift D t)) by ring]

/-! ### Appendix F: Bandit TD-MD with EXP3 exploration -/

/-- EXP3 exploration-mixed action distribution `x_t = (1 - γ) p_t + (γ / d) 1` on
`StdSimplex ℝ (Fin d)` (`0 ≤ γ ≤ 1`), guaranteeing `x_t(i) ≥ γ / d` (Appendix F). -/
noncomputable def exp3Mix {d : ℕ} [NeZero d] (p : StdSimplex ℝ (Fin d)) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) : StdSimplex ℝ (Fin d) where
  weights := Finsupp.equivFunOnFinite.symm (fun i ↦ (1 - γ) * p.weights i + γ / (d : ℝ))
  nonneg i := by
    have : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
    have := sub_nonneg.mpr hγ1; have := p.weights_nonneg i
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply]; positivity
  total := by
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
      p.total_of_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hd_ne]; ring

/-- Coordinate formula for `exp3Mix`. -/
@[simp] theorem exp3Mix_weights_apply {d : ℕ} [NeZero d] (p : StdSimplex ℝ (Fin d)) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (i : Fin d) :
    (exp3Mix p hγ0 hγ1).weights i = (1 - γ) * p.weights i + γ / (d : ℝ) :=
  Finsupp.equivFunOnFinite_symm_apply_apply _ i

/-- Exploration floor `(exp3Mix p γ).weights i ≥ γ / d`. -/
theorem exp3Mix_weights_ge {d : ℕ} [NeZero d] (p : StdSimplex ℝ (Fin d)) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (i : Fin d) :
    γ / (d : ℝ) ≤ (exp3Mix p hγ0 hγ1).weights i := by
  rw [exp3Mix_weights_apply]; linarith [mul_nonneg (sub_nonneg.mpr hγ1) (p.weights_nonneg i)]

/-- Importance-weighted bandit loss estimator `gHat(i) = (ℓ(i) / x(i)) · 1_{I_t = i}`
(Appendix F). -/
noncomputable def banditImportanceEstimator {d : ℕ} (x : StdSimplex ℝ (Fin d))
    (ell : Fin d → ℝ) (i₀ i : Fin d) : ℝ :=
  if i = i₀ then ell i / x.weights i else 0

/-- Unbiasedness of `banditImportanceEstimator` (`𝔼_{I ∼ x}[gHat_i] = ℓ_i`) when `x_i > 0`. -/
theorem banditImportanceEstimator_unbiased {d : ℕ} {x : StdSimplex ℝ (Fin d)}
    (ell : Fin d → ℝ) {i : Fin d} (hxi : 0 < x.weights i) :
    (∑ i₀ : Fin d, x.weights i₀ * banditImportanceEstimator x ell i₀ i) = ell i := by
  rw [Finset.sum_eq_single i (fun b _ hb ↦ by simp [banditImportanceEstimator, Ne.symm hb])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  simp [banditImportanceEstimator, mul_div_cancel₀ _ hxi.ne']

/-- Second-moment variance control for `banditImportanceEstimator` under exploration floor
`x_i ≥ γ / d` (`0 < γ`, `ℓ_i ∈ [0, 1]`): `𝔼_{I ∼ x}[‖gHat‖_2^2] ≤ d^2 / γ`. -/
theorem banditImportanceEstimator_second_moment_le {d : ℕ} {x : StdSimplex ℝ (Fin d)}
    (ell : Fin d → ℝ) (hell : ∀ i, ell i ∈ Icc 0 1)
    {γ : ℝ} (hγ : 0 < γ) (hfloor : ∀ i : Fin d, γ / (d : ℝ) ≤ x.weights i) :
    (∑ i₀ : Fin d, x.weights i₀ * (∑ i : Fin d, (banditImportanceEstimator x ell i₀ i) ^ 2)) ≤
      (d : ℝ) ^ 2 / γ := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    by_cases hd0 : d = 0
    · subst hd0; have htot := x.total_of_fintype; simp at htot
    · exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
  have hterm : ∀ i₀ : Fin d, x.weights i₀ *
      (∑ i : Fin d, (banditImportanceEstimator x ell i₀ i) ^ 2) ≤ (d : ℝ) / γ := fun i₀ ↦ by
    have hinner : (∑ i : Fin d, (banditImportanceEstimator x ell i₀ i) ^ 2) =
        (ell i₀ / x.weights i₀) ^ 2 := by
      rw [Finset.sum_eq_single i₀ (fun b _ hb ↦ by simp [banditImportanceEstimator, hb])
        (fun hi ↦ absurd (Finset.mem_univ i₀) hi)]; simp [banditImportanceEstimator]
    have hxi : 0 < x.weights i₀ := lt_of_lt_of_le (div_pos hγ hd_pos) (hfloor i₀)
    have hell_sq : (ell i₀) ^ 2 ≤ 1 := by have := (hell i₀).1; have := (hell i₀).2; nlinarith
    rw [hinner, show x.weights i₀ * (ell i₀ / x.weights i₀) ^ 2 = (ell i₀) ^ 2 / x.weights i₀ by
      field_simp [hxi.ne']]
    exact (div_le_div_of_nonneg_right hell_sq hxi.le).trans
      ((one_div_le_one_div_of_le (div_pos hγ hd_pos) (hfloor i₀)).trans_eq (one_div_div γ d))
  exact (Finset.sum_le_sum fun i₀ _ ↦ hterm i₀).trans_eq
    (by simp [Finset.sum_const, nsmul_eq_mul]; ring)

/-- EXP3 local-norm second-moment bound (Appendix F): for `x = exp3Mix p γ` with
`0 < γ < 1` and `ℓ_i ∈ [0, 1]`, `𝔼_{I ∼ x}[∑_i p_i gHat_i^2] ≤ d / (1 - γ)`. -/
theorem banditImportanceEstimator_local_norm_le {d : ℕ} [NeZero d]
    (p : StdSimplex ℝ (Fin d)) (ell : Fin d → ℝ) (hell : ∀ i, ell i ∈ Icc 0 1)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    (∑ i₀ : Fin d, (exp3Mix p hγ0.le hγ1.le).weights i₀ *
      (∑ i : Fin d, p.weights i *
        (banditImportanceEstimator (exp3Mix p hγ0.le hγ1.le) ell i₀ i) ^ 2)) ≤
      (d : ℝ) / (1 - γ) := by
  let x := exp3Mix p hγ0.le hγ1.le
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have h1mγ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hterm : ∀ i₀ : Fin d, x.weights i₀ *
      (∑ i : Fin d, p.weights i * (banditImportanceEstimator x ell i₀ i) ^ 2) ≤ 1 / (1 - γ) :=
    fun i₀ ↦ by
      have hinner : (∑ i : Fin d, p.weights i * (banditImportanceEstimator x ell i₀ i) ^ 2) =
          p.weights i₀ * (ell i₀ / x.weights i₀) ^ 2 := by
        rw [Finset.sum_eq_single i₀ (fun b _ hb ↦ by simp [banditImportanceEstimator, hb])
          (fun hi ↦ absurd (Finset.mem_univ i₀) hi)]; simp [banditImportanceEstimator]
      have hxi := lt_of_lt_of_le (div_pos hγ0 hd_pos) (exp3Mix_weights_ge p hγ0.le hγ1.le i₀)
      have hp_le : (1 - γ) * p.weights i₀ ≤ x.weights i₀ := by
        dsimp [x]; rw [exp3Mix_weights_apply]; linarith [div_nonneg hγ0.le hd_pos.le]
      have hell_sq : (ell i₀) ^ 2 ≤ 1 := by have := (hell i₀).1; have := (hell i₀).2; nlinarith
      rw [hinner, show x.weights i₀ * (p.weights i₀ * (ell i₀ / x.weights i₀) ^ 2) =
          (p.weights i₀ / x.weights i₀) * (ell i₀) ^ 2 by field_simp [hxi.ne']]
      have hratio : p.weights i₀ / x.weights i₀ ≤ 1 / (1 - γ) := by
        rw [div_le_div_iff₀ hxi h1mγ]; linarith
      exact (mul_le_mul_of_nonneg_left hell_sq (div_nonneg (p.weights_nonneg i₀) hxi.le)).trans
        (by linarith)
  exact (Finset.sum_le_sum fun i₀ _ ↦ hterm i₀).trans_eq
    (by simp [Finset.sum_const, nsmul_eq_mul]; ring)

private lemma exp_neg_le_quadratic_of_nonneg {y : ℝ} (hy : 0 ≤ y) :
    Real.exp (-y) ≤ 1 - y + y ^ 2 / 2 := by
  have hpos_poly : 0 < 1 - y + y ^ 2 / 2 := by nlinarith [sq_nonneg (1 - y)]
  have hprod : 1 ≤ (1 - y + y ^ 2 / 2) * Real.exp y :=
    (by nlinarith [sq_nonneg (y ^ 2)] : 1 ≤ (1 - y + y ^ 2 / 2) * (1 + y + y ^ 2 / 2)).trans
      (mul_le_mul_of_nonneg_left (Real.quadratic_le_exp_of_nonneg hy) hpos_poly.le)
  rw [Real.exp_neg]; exact (inv_le_iff_one_le_mul₀ (Real.exp_pos y)).mpr hprod

private lemma tdmdStep_local_norm_one_step_ineq {d : ℕ} {x : StdSimplex ℝ (Fin d)}
    (hx : ∀ i : Fin d, 0 < x.weights i) (g σ : Fin d → ℝ) (hg_nonneg : ∀ i : Fin d, 0 ≤ g i)
    {η lam B : ℝ} (hη : 0 < η) (hlam : 0 ≤ lam) (hB : 0 ≤ B)
    (hσ_bound : ∀ i : Fin d, |σ i| ≤ B) (u : StdSimplex ℝ (Fin d)) :
    ∑ i : Fin d, g i * (x.weights i - u.weights i) ≤
      (discreteKLDiv u.weights x.weights -
        discreteKLDiv u.weights (tdmdStep x g σ η lam).weights) / η +
        (η / 2) * (∑ i : Fin d, x.weights i * (g i) ^ 2) + 2 * B * lam := by
  let S : ℝ := 1 - η * (∑ i : Fin d, x.weights i * g i) +
    (η ^ 2 / 2) * (∑ i : Fin d, x.weights i * (g i) ^ 2)
  have hZ_le : tdmdPartition x g σ η lam ≤ Real.exp (η * lam * B) * S := by
    rw [tdmdPartition_def]
    have hterm : ∀ i : Fin d, x.weights i * Real.exp (-η * (g i + lam * σ i)) ≤
        Real.exp (η * lam * B) * (x.weights i * (1 - η * g i + (η * g i) ^ 2 / 2)) := fun i ↦ by
      rw [show Real.exp (-η * (g i + lam * σ i)) =
          Real.exp (-(η * lam * σ i)) * Real.exp (-(η * g i)) by
        rw [← Real.exp_add]; congr 1; ring]
      have hexp_σ : Real.exp (-(η * lam * σ i)) ≤ Real.exp (η * lam * B) := by
        refine Real.exp_le_exp.mpr ?_
        have hσ_lo := (abs_le.mp (hσ_bound i)).1
        nlinarith [mul_nonneg hη.le hlam]
      have hexp_g := exp_neg_le_quadratic_of_nonneg (mul_nonneg hη.le (hg_nonneg i))
      have hprod : Real.exp (-(η * lam * σ i)) * Real.exp (-(η * g i)) ≤
          Real.exp (η * lam * B) * (1 - η * g i + (η * g i) ^ 2 / 2) :=
        mul_le_mul hexp_σ hexp_g (Real.exp_pos _).le (Real.exp_pos _).le
      exact (mul_le_mul_of_nonneg_left hprod (x.weights_nonneg i)).trans_eq (by ring)
    have hS_eq : (∑ i : Fin d, x.weights i * (1 - η * g i + (η * g i) ^ 2 / 2)) = S := by
      simp_rw [mul_add, mul_sub, mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        x.total_of_fintype, show ∀ i : Fin d, x.weights i * (η * g i) = η * (x.weights i * g i)
          from fun _ ↦ by ring,
        show ∀ i : Fin d, x.weights i * ((η * g i) ^ 2 / 2) =
          (η ^ 2 / 2) * (x.weights i * (g i) ^ 2)
          from fun _ ↦ by ring, ← Finset.mul_sum]; rfl
    exact (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq (by rw [← Finset.mul_sum, hS_eq])
  have hS_pos : 0 < S := (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp
    (lt_of_lt_of_le (tdmdPartition_pos x g σ η lam) hZ_le)
  have hlogZ_le : Real.log (tdmdPartition x g σ η lam) ≤ η * lam * B + (S - 1) :=
    (Real.log_le_log (tdmdPartition_pos x g σ η lam) hZ_le).trans (by
      rw [Real.log_mul (Real.exp_pos _).ne' hS_pos.ne', Real.log_exp]
      exact add_le_add_right (Real.log_le_sub_one_of_pos hS_pos) _)
  have h_x := tiltedPosteriorObj_eq_add_discreteKLDiv hx g σ hη lam x
  rw [tiltedPosteriorObj_def, discreteKLDiv_self, mul_zero, add_zero] at h_x
  have hkl_xx : discreteKLDiv x.weights (tdmdStep x g σ η lam).weights =
      η * (∑ i : Fin d, (g i + lam * σ i) * x.weights i) +
        Real.log (tdmdPartition x g σ η lam) := by
    have hmul' : η * (∑ i : Fin d, (g i + lam * σ i) * x.weights i) =
        -Real.log (tdmdPartition x g σ η lam) +
          discreteKLDiv x.weights (tdmdStep x g σ η lam).weights :=
      (congrArg (η * ·) h_x).trans (by field_simp [hη.ne'])
    linarith
  have hsum_gx : (∑ i : Fin d, (g i + lam * σ i) * x.weights i) =
      (∑ i : Fin d, x.weights i * g i) + lam * (∑ i : Fin d, σ i * x.weights i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hkl_le : discreteKLDiv x.weights (tdmdStep x g σ η lam).weights ≤
      η * lam * (∑ i : Fin d, σ i * x.weights i) + η * lam * B +
        (η ^ 2 / 2) * (∑ i : Fin d, x.weights i * (g i) ^ 2) := by
    rw [hkl_xx, hsum_gx]; dsimp [S] at hlogZ_le; linarith
  have hdiv : discreteKLDiv x.weights (tdmdStep x g σ η lam).weights / η ≤
      lam * (∑ i : Fin d, σ i * x.weights i) + lam * B +
        (η / 2) * (∑ i : Fin d, x.weights i * (g i) ^ 2) := by
    rw [div_le_iff₀ hη]; nlinarith
  have hthree := tdmdStep_three_point_eq hx g σ hη lam u
  have hsplit_three : ∑ i : Fin d, (g i + lam * σ i) * (x.weights i - u.weights i) =
      (∑ i : Fin d, g i * (x.weights i - u.weights i)) +
        lam * (∑ i : Fin d, σ i * x.weights i) - lam * (∑ i : Fin d, σ i * u.weights i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hσu : ∑ i : Fin d, σ i * u.weights i ≤ B :=
    (show ∑ i : Fin d, σ i * u.weights i ≤ B * ∑ i : Fin d, u.weights i from by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (abs_le.mp (hσ_bound i)).2 (u.weights_nonneg i)).trans
      ((mul_le_mul_of_nonneg_left u.total_of_fintype.le hB).trans_eq (mul_one B))
  have hlamσu := mul_le_mul_of_nonneg_left hσu hlam
  rw [add_div, hsplit_three] at hthree
  linarith

/-- One-step expected bandit regret bound combining `exp3Mix`, `banditImportanceEstimator`,
and `tdmdStep_local_norm_one_step_ineq` (Appendix F): for `x_t = exp3Mix p_t γ`
(`0 < γ ≤ 1/2`) and `p_{t+1}(I_t) = tdmdStep p_t (banditImportanceEstimator x_t ell_t I_t) σ_t η
lam_t`, `⟨ell_t, x_t - u⟩ ≤ (1 / η) (KL(u ‖ p_t) - 𝔼_{I_t ∼ x_t}[KL(u ‖ p_{t+1}(I_t))]) +
  η d + 2 B lam_t + γ`. -/
theorem bandit_tdmd_one_step_expected {d : ℕ} [NeZero d]
    {p : StdSimplex ℝ (Fin d)} (hp : ∀ i : Fin d, 0 < p.weights i) (ell σ : Fin d → ℝ)
    (hell : ∀ i, ell i ∈ Icc 0 1) {η lam B γ : ℝ} (hη : 0 < η) (hlam : 0 ≤ lam) (hB : 0 ≤ B)
    (hγ0 : 0 < γ) (hγ_half : γ ≤ 1 / 2) (hσ_bound : ∀ i, |σ i| ≤ B) (u : StdSimplex ℝ (Fin d)) :
    let x := exp3Mix p hγ0.le (by linarith)
    (∑ i : Fin d, ell i * (x.weights i - u.weights i)) ≤
      (1 / η) * (discreteKLDiv u.weights p.weights - ∑ i₀ : Fin d, x.weights i₀ *
        discreteKLDiv u.weights
          (tdmdStep p (banditImportanceEstimator x ell i₀) σ η lam).weights) +
      η * (d : ℝ) + 2 * B * lam + γ := by
  dsimp only; let x := exp3Mix p hγ0.le (by linarith)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hstep_i₀ : ∀ i₀ : Fin d,
      (∑ i : Fin d, banditImportanceEstimator x ell i₀ i * (p.weights i - u.weights i)) ≤
        (discreteKLDiv u.weights p.weights - discreteKLDiv u.weights
          (tdmdStep p (banditImportanceEstimator x ell i₀) σ η lam).weights) / η +
        (η / 2) * (∑ i : Fin d, p.weights i * (banditImportanceEstimator x ell i₀ i) ^ 2) +
          2 * B * lam := fun i₀ ↦ by
    have hg_nonneg : ∀ i : Fin d, 0 ≤ banditImportanceEstimator x ell i₀ i := fun i ↦ by
      dsimp [banditImportanceEstimator]; split_ifs
      · exact div_nonneg (hell i).1 (x.weights_nonneg i)
      · exact le_rfl
    exact tdmdStep_local_norm_one_step_ineq hp (banditImportanceEstimator x ell i₀) σ
      hg_nonneg hη hlam hB hσ_bound u
  have hunb_lhs : (∑ i₀ : Fin d, x.weights i₀ *
        (∑ i : Fin d, banditImportanceEstimator x ell i₀ i * (p.weights i - u.weights i))) =
      ∑ i : Fin d, ell i * (p.weights i - u.weights i) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hxi := lt_of_lt_of_le (div_pos hγ0 hd_pos) (exp3Mix_weights_ge p hγ0.le (by linarith) i)
    rw [show (∑ i₀ : Fin d, x.weights i₀ *
          (banditImportanceEstimator x ell i₀ i * (p.weights i - u.weights i))) =
        (∑ i₀ : Fin d, x.weights i₀ * banditImportanceEstimator x ell i₀ i) *
          (p.weights i - u.weights i) by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i₀ _ ↦ by ring,
      banditImportanceEstimator_unbiased ell hxi]
  have hloc := banditImportanceEstimator_local_norm_le p ell hell hγ0 (by linarith)
  have hloc_2d : (d : ℝ) / (1 - γ) ≤ 2 * (d : ℝ) := by
    rw [div_le_iff₀ (by linarith : 0 < 1 - γ)]; nlinarith
  have hmix_cost : (∑ i : Fin d, ell i * (x.weights i - u.weights i)) ≤
      (∑ i : Fin d, ell i * (p.weights i - u.weights i)) + γ := by
    have hdiff : (∑ i : Fin d, ell i * (x.weights i - u.weights i)) -
        (∑ i : Fin d, ell i * (p.weights i - u.weights i)) =
        γ * (∑ i : Fin d, ell i * (1 / (d : ℝ) - p.weights i)) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by dsimp [x]; rw [exp3Mix_weights_apply]; ring
    have hinner_le : (∑ i : Fin d, ell i * (1 / (d : ℝ) - p.weights i)) ≤ 1 :=
      (show ∑ i : Fin d, ell i * (1 / (d : ℝ) - p.weights i) ≤ ∑ _i : Fin d, 1 * (1 / (d : ℝ)) from
        Finset.sum_le_sum fun i _ ↦ by
          have := (hell i).1; have := (hell i).2; have := p.weights_nonneg i
          have : 0 ≤ 1 / (d : ℝ) := by positivity
          nlinarith).trans_eq (by
        simp only [one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_one_div_cancel hd_pos.ne')
    linarith [mul_le_mul_of_nonneg_left hinner_le hγ0.le]
  have hsum_x : ∑ i₀ : Fin d, x.weights i₀ = 1 := x.total_of_fintype
  have hexp_sum := Finset.sum_le_sum fun i₀ (_ : i₀ ∈ Finset.univ) ↦
    mul_le_mul_of_nonneg_left (hstep_i₀ i₀) (x.weights_nonneg i₀)
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_x, one_mul] at hexp_sum
  rw [hunb_lhs] at hexp_sum
  have hkl_exp_eq : (∑ i₀ : Fin d, x.weights i₀ * ((discreteKLDiv u.weights p.weights -
        discreteKLDiv u.weights
          (tdmdStep p (banditImportanceEstimator x ell i₀) σ η lam).weights) / η)) =
      (1 / η) * (discreteKLDiv u.weights p.weights - ∑ i₀ : Fin d, x.weights i₀ *
        discreteKLDiv u.weights
          (tdmdStep p (banditImportanceEstimator x ell i₀) σ η lam).weights) := by
    simp_rw [mul_div_assoc', ← Finset.sum_div, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      hsum_x, one_mul]; ring
  have hpull_quad : (∑ i₀ : Fin d, x.weights i₀ * ((η / 2) *
        ∑ i : Fin d, p.weights i * (banditImportanceEstimator x ell i₀ i) ^ 2)) =
      (η / 2) * ∑ i₀ : Fin d, x.weights i₀ *
        ∑ i : Fin d, p.weights i * (banditImportanceEstimator x ell i₀ i) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i₀ _ ↦ mul_left_comm _ _ _
  have hquad_le : (η / 2) * ∑ i₀ : Fin d, x.weights i₀ *
        ∑ i : Fin d, p.weights i * (banditImportanceEstimator x ell i₀ i) ^ 2 ≤ η * (d : ℝ) :=
    (mul_le_mul_of_nonneg_left (hloc.trans hloc_2d) (by positivity)).trans_eq (by ring)
  dsimp only [x] at hexp_sum hpull_quad hquad_le; rw [hkl_exp_eq, hpull_quad] at hexp_sum
  linarith

/-- Converts a point `x : StdSimplex ℝ (Fin d)` into a `PMF (Fin d)`. -/
noncomputable def simplexToPMF {d : ℕ} (x : StdSimplex ℝ (Fin d)) : PMF (Fin d) :=
  PMF.ofFintype (fun i : Fin d ↦ ENNReal.ofReal (x.weights i))
    (by rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ x.weights_nonneg i),
      x.total_of_fintype, ENNReal.ofReal_one])

/-- Coordinate mass of `simplexToPMF`. -/
theorem simplexToPMF_apply {d : ℕ} (x : StdSimplex ℝ (Fin d)) (i : Fin d) :
    simplexToPMF x i = ENNReal.ofReal (x.weights i) := PMF.ofFintype_apply _ i

/-- Real-valued coordinate weight of `simplexToPMF`. -/
@[simp] theorem simplexToPMF_toReal {d : ℕ} (x : StdSimplex ℝ (Fin d)) (i : Fin d) :
    (simplexToPMF x i).toReal = x.weights i := by
  rw [simplexToPMF_apply, ENNReal.toReal_ofReal (x.weights_nonneg i)]

/-- Posterior simplex state `p_t(ω)` of Bandit TD-MD after arm-pull history `ω : Fin t → Fin d`
(Appendix F): initialized at `uniformSimplex d` and updated via `tdmdStep` using the EXP3
importance-weighted loss estimator `banditImportanceEstimator`. -/
noncomputable def banditState {d : ℕ} [NeZero d] (ell σ : ℕ → Fin d → ℝ) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (η : ℝ) (lam : ℕ → ℝ) :
    (t : ℕ) → (Fin t → Fin d) → StdSimplex ℝ (Fin d)
  | 0 => fun _ ↦ uniformSimplex d
  | t + 1 => fun ω ↦
      let p := banditState ell σ hγ0 hγ1 η lam t (Fin.init ω)
      tdmdStep p (banditImportanceEstimator (exp3Mix p hγ0 hγ1) (ell t) (ω (Fin.last t)))
        (σ t) η (lam t)

@[simp] theorem banditState_zero {d : ℕ} [NeZero d] (ell σ : ℕ → Fin d → ℝ) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (η : ℝ) (lam : ℕ → ℝ) (ω : Fin 0 → Fin d) :
    banditState ell σ hγ0 hγ1 η lam 0 ω = uniformSimplex d := by unfold banditState; rfl

@[simp] theorem banditState_succ {d : ℕ} [NeZero d] (ell σ : ℕ → Fin d → ℝ) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (η : ℝ) (lam : ℕ → ℝ) (t : ℕ) (ω : Fin (t + 1) → Fin d) :
    banditState ell σ hγ0 hγ1 η lam (t + 1) ω =
      tdmdStep (banditState ell σ hγ0 hγ1 η lam t (Fin.init ω))
        (banditImportanceEstimator
          (exp3Mix (banditState ell σ hγ0 hγ1 η lam t (Fin.init ω)) hγ0 hγ1)
          (ell t) (ω (Fin.last t))) (σ t) η (lam t) := by conv_lhs => unfold banditState

theorem banditState_snoc {d : ℕ} [NeZero d] (ell σ : ℕ → Fin d → ℝ) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (η : ℝ) (lam : ℕ → ℝ) (t : ℕ)
    (ω : Fin t → Fin d) (i₀ : Fin d) :
    banditState ell σ hγ0 hγ1 η lam (t + 1) (Fin.snoc ω i₀) =
      tdmdStep (banditState ell σ hγ0 hγ1 η lam t ω)
        (banditImportanceEstimator (exp3Mix (banditState ell σ hγ0 hγ1 η lam t ω) hγ0 hγ1)
          (ell t) i₀) (σ t) η (lam t) := by simp [Fin.init_snoc, Fin.snoc_last]

/-- EXP3-explored action distribution `x_t(ω) = exp3Mix (banditState ... t ω) γ` of Bandit TD-MD
at round `t` given history `ω : Fin t → Fin d`. -/
noncomputable def banditAction {d : ℕ} [NeZero d] (ell σ : ℕ → Fin d → ℝ) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (η : ℝ) (lam : ℕ → ℝ) (t : ℕ)
    (ω : Fin t → Fin d) : StdSimplex ℝ (Fin d) :=
  exp3Mix (banditState ell σ hγ0 hγ1 η lam t ω) hγ0 hγ1

theorem banditAction_def {d : ℕ} [NeZero d] (ell σ : ℕ → Fin d → ℝ) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (η : ℝ) (lam : ℕ → ℝ) (t : ℕ) (ω : Fin t → Fin d) :
    banditAction ell σ hγ0 hγ1 η lam t ω =
      exp3Mix (banditState ell σ hγ0 hγ1 η lam t ω) hγ0 hγ1 := by unfold banditAction; rfl

/-- History distribution `P_t` on `Fin t → Fin d` induced by sequential arm sampling
`I_s ∼ banditAction ... s ω` for `s = 0, ..., t - 1`. -/
noncomputable def banditHistPMF {d : ℕ} [NeZero d] (ell σ : ℕ → Fin d → ℝ) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (η : ℝ) (lam : ℕ → ℝ) : (t : ℕ) → PMF (Fin t → Fin d)
  | 0 => PMF.pure Fin.elim0
  | t + 1 => (banditHistPMF ell σ hγ0 hγ1 η lam t).bind fun ω ↦
      (simplexToPMF (banditAction ell σ hγ0 hγ1 η lam t ω)).map (Fin.snoc ω)

@[simp] theorem banditHistPMF_zero {d : ℕ} [NeZero d] (ell σ : ℕ → Fin d → ℝ) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (η : ℝ) (lam : ℕ → ℝ) :
    banditHistPMF ell σ hγ0 hγ1 η lam 0 = PMF.pure Fin.elim0 := by unfold banditHistPMF; rfl

theorem banditHistPMF_succ {d : ℕ} [NeZero d] (ell σ : ℕ → Fin d → ℝ) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (η : ℝ) (lam : ℕ → ℝ) (t : ℕ) :
    banditHistPMF ell σ hγ0 hγ1 η lam (t + 1) =
      (banditHistPMF ell σ hγ0 hγ1 η lam t).bind fun ω ↦
        (simplexToPMF (banditAction ell σ hγ0 hγ1 η lam t ω)).map (Fin.snoc ω) := by
  conv_lhs => unfold banditHistPMF

/-- Strict positivity of every posterior coordinate `(banditState ... t ω).weights i`. -/
theorem banditState_weights_pos {d : ℕ} [NeZero d] (ell σ : ℕ → Fin d → ℝ) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (η : ℝ) (lam : ℕ → ℝ) (t : ℕ)
    (ω : Fin t → Fin d) (i : Fin d) :
    0 < (banditState ell σ hγ0 hγ1 η lam t ω).weights i := by
  induction t generalizing i with
  | zero => rw [banditState_zero]; exact uniformSimplex_weights_pos d i
  | succ t ih => rw [banditState_succ]; exact tdmdStep_weights_pos (ih (Fin.init ω)) _ _ η _ i

/-- One-step Markov transition formula for `banditHistPMF (t + 1) ω'`. -/
theorem banditHistPMF_succ_apply {d : ℕ} [NeZero d] (ell σ : ℕ → Fin d → ℝ) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (η : ℝ) (lam : ℕ → ℝ) (t : ℕ) (ω' : Fin (t + 1) → Fin d) :
    banditHistPMF ell σ hγ0 hγ1 η lam (t + 1) ω' =
      banditHistPMF ell σ hγ0 hγ1 η lam t (Fin.init ω') *
        simplexToPMF (banditAction ell σ hγ0 hγ1 η lam t (Fin.init ω')) (ω' (Fin.last t)) := by
  rw [banditHistPMF_succ, PMF.bind_apply, tsum_fintype]
  simp_rw [PMF.map_apply, tsum_fintype, Finset.mul_sum]
  rw [Finset.sum_eq_single (Fin.init ω') (fun ω _ hω ↦ Finset.sum_eq_zero fun i₀ _ ↦ by
        simp [show ω' ≠ Fin.snoc ω i₀ from
          fun h ↦ hω (by simpa [Fin.init_snoc] using (congrArg Fin.init h).symm)]) (by simp),
    Finset.sum_eq_single (ω' (Fin.last t)) (fun i₀ _ hi₀ ↦ by
        simp [show ω' ≠ Fin.snoc (Fin.init ω') i₀ from
          fun h ↦ hi₀ (by simpa [Fin.snoc_last] using (congrFun h (Fin.last t)).symm)]) (by simp)]
  simp [Fin.snoc_init_self]

/-- Real-valued one-step transition probability of `banditHistPMF (t + 1) ω'`. -/
theorem banditHistPMF_succ_toReal {d : ℕ} [NeZero d] (ell σ : ℕ → Fin d → ℝ) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (η : ℝ) (lam : ℕ → ℝ) (t : ℕ) (ω' : Fin (t + 1) → Fin d) :
    (banditHistPMF ell σ hγ0 hγ1 η lam (t + 1) ω').toReal =
      (banditHistPMF ell σ hγ0 hγ1 η lam t (Fin.init ω')).toReal *
        (banditAction ell σ hγ0 hγ1 η lam t (Fin.init ω')).weights (ω' (Fin.last t)) := by
  rw [banditHistPMF_succ_apply, ENNReal.toReal_mul, simplexToPMF_toReal]

/-- Expectation under the empty history distribution `banditHistPMF ... 0`. -/
theorem sum_banditHistPMF_zero {d : ℕ} [NeZero d] (ell σ : ℕ → Fin d → ℝ) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (η : ℝ) (lam : ℕ → ℝ) (F : (Fin 0 → Fin d) → ℝ) :
    (∑ ω : Fin 0 → Fin d, (banditHistPMF ell σ hγ0 hγ1 η lam 0 ω).toReal * F ω) =
      F Fin.elim0 := by
  rw [Finset.sum_eq_single Fin.elim0 (fun ω _ hne ↦ absurd (funext fun i ↦ i.elim0) hne)
    (fun h ↦ absurd (Finset.mem_univ _) h)]; simp

/-- Tower law for expectations over `banditHistPMF ... (t + 1)` via `Fin.snocEquiv`. -/
theorem sum_banditHistPMF_succ {d : ℕ} [NeZero d] (ell σ : ℕ → Fin d → ℝ) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (η : ℝ) (lam : ℕ → ℝ) (t : ℕ) (F : (Fin (t + 1) → Fin d) → ℝ) :
    (∑ ω' : Fin (t + 1) → Fin d,
      (banditHistPMF ell σ hγ0 hγ1 η lam (t + 1) ω').toReal * F ω') =
      ∑ ω : Fin t → Fin d, (banditHistPMF ell σ hγ0 hγ1 η lam t ω).toReal *
        ∑ i₀ : Fin d, (banditAction ell σ hγ0 hγ1 η lam t ω).weights i₀ * F (Fin.snoc ω i₀) := by
  rw [← (Fin.snocEquiv (fun _ : Fin (t + 1) ↦ Fin d)).sum_comp,
    Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i₀ _ ↦ ?_
  rw [Fin.snocEquiv_apply, banditHistPMF_succ_toReal, Fin.init_snoc, Fin.snoc_last, mul_assoc]

/-- Total probability mass of `banditHistPMF ... t` in `ℝ` equals `1`. -/
theorem sum_banditHistPMF_toReal_eq_one {d : ℕ} [NeZero d] (ell σ : ℕ → Fin d → ℝ) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (η : ℝ) (lam : ℕ → ℝ) (t : ℕ) :
    (∑ ω : Fin t → Fin d, (banditHistPMF ell σ hγ0 hγ1 η lam t ω).toReal) = 1 := by
  induction t with
  | zero => simpa using sum_banditHistPMF_zero ell σ hγ0 hγ1 η lam (fun _ ↦ 1)
  | succ t ih =>
    have h1 := sum_banditHistPMF_succ ell σ hγ0 hγ1 η lam t (fun _ ↦ 1)
    simp only [mul_one] at h1
    rw [h1]; simp_rw [(banditAction ell σ hγ0 hγ1 η lam t _).total_of_fintype, mul_one, ih]

private lemma discreteKLDiv_uniformSimplex_le {d : ℕ} [NeZero d] (u : StdSimplex ℝ (Fin d)) :
    discreteKLDiv u.weights (uniformSimplex d).weights ≤ Real.log (d : ℝ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d); rw [discreteKLDiv_eq_sum]
  have hterm : ∀ i : Fin d, u.weights i * Real.log (u.weights i / (uniformSimplex d).weights i) ≤
      u.weights i * Real.log (d : ℝ) := fun i ↦ by
    rw [uniformSimplex_weights_apply]; by_cases hi : u.weights i = 0
    · simp [hi]
    · have hip : 0 < u.weights i := lt_of_le_of_ne (u.weights_nonneg i) (Ne.symm hi)
      refine mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hip (by positivity)) ?_) hip.le
      rw [div_div_eq_mul_div, div_one]
      exact mul_le_of_le_one_left hd_pos.le (u.weights_apply_le_one i)
  exact (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq
    (by rw [← Finset.sum_mul, u.total_of_fintype, one_mul])

/-- Unconditional expected regret bound for the stochastic EXP3-explored Bandit TD-MD Markov
process (`\label{thm:bandit}`, Appendix F) with `η = √(log d / (d T))`, `γ ∈ (0, 1/2]`
(`γ ≤ √(d log d / T)`), and `λ_t = κ √ε_t`:
`𝔼[∑_{t < T} ⟨ℓ_t, x_t - u⟩] ≤ 4 d √T + 2 κ B ∑_{t < T - 1} √ε_t`. -/
theorem bandit_tdmd_regret {d : ℕ} [NeZero d] (hd : 2 ≤ d) {T : ℕ} (hT : 1 ≤ T)
    {𝓩 : Type*} [MeasurableSpace 𝓩] (D : ℕ → Measure 𝓩) (ell σ : ℕ → Fin d → ℝ)
    (hell : ∀ t i, ell t i ∈ Icc 0 1) {B κ γ : ℝ} (hB : 0 ≤ B) (hκ : 0 ≤ κ)
    (hγ0 : 0 < γ) (hγ_half : γ ≤ 1 / 2)
    (hγ_rate : γ ≤ Real.sqrt ((d : ℝ) * Real.log (d : ℝ) / (T : ℝ)))
    (hσ_bound : ∀ t i, |σ t i| ≤ B) (u : StdSimplex ℝ (Fin d)) :
    let η : ℝ := Real.sqrt (Real.log (d : ℝ) / ((d : ℝ) * (T : ℝ)))
    let lam : ℕ → ℝ := fun s ↦ if s = 0 then 0 else κ * Real.sqrt (klDrift D (s - 1))
    let P := banditHistPMF ell σ hγ0.le (hγ_half.trans (by norm_num)) η lam
    let x := banditAction ell σ hγ0.le (hγ_half.trans (by norm_num)) η lam
    (∑ t ∈ Finset.range T, ∑ ω : Fin t → Fin d, (P t ω).toReal *
        ∑ i : Fin d, ell t i * ((x t ω).weights i - u.weights i)) ≤
      4 * (d : ℝ) * Real.sqrt (T : ℝ) +
        2 * κ * B * (∑ t ∈ Finset.range (T - 1), Real.sqrt (klDrift D t)) := by
  dsimp only
  have hγ1 : γ ≤ 1 := hγ_half.trans (by norm_num)
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by linarith)
  have hlog_le_d : Real.log (d : ℝ) ≤ (d : ℝ) :=
    (Real.log_le_sub_one_of_pos hd_pos).trans (by linarith)
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrtT_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hT_pos
  have hsqrtd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  let η : ℝ := Real.sqrt (Real.log (d : ℝ) / ((d : ℝ) * (T : ℝ)))
  have hη_pos : 0 < η := Real.sqrt_pos.mpr (div_pos hlog_pos (mul_pos hd_pos hT_pos))
  let lam : ℕ → ℝ := fun s ↦ if s = 0 then 0 else κ * Real.sqrt (klDrift D (s - 1))
  let p_hist := banditState ell σ hγ0.le hγ1 η lam
  let x_hist := banditAction ell σ hγ0.le hγ1 η lam
  let P_hist := banditHistPMF ell σ hγ0.le hγ1 η lam
  let Φ_exp : ℕ → ℝ := fun t ↦
    ∑ ω : Fin t → Fin d, (P_hist t ω).toReal * discreteKLDiv u.weights (p_hist t ω).weights
  have hlam : ∀ t, 0 ≤ lam t := fun t ↦ by
    dsimp [lam]; split_ifs <;> [exact le_rfl; exact mul_nonneg hκ (Real.sqrt_nonneg _)]
  have hΦ_nonneg : 0 ≤ Φ_exp T := Finset.sum_nonneg fun ω _ ↦ mul_nonneg ENNReal.toReal_nonneg
    (discreteKLDiv_nonneg u.weights_nonneg (fun i ↦ (p_hist T ω).weights_nonneg i)
      u.total_of_fintype (p_hist T ω).total_of_fintype
      fun i hi ↦ absurd hi (banditState_weights_pos ell σ hγ0.le hγ1 η lam T ω i).ne')
  have hΦ_init : Φ_exp 0 ≤ Real.log (d : ℝ) := by
    dsimp [Φ_exp]; rw [sum_banditHistPMF_zero, show p_hist 0 Fin.elim0 = uniformSimplex d from
      banditState_zero ell σ hγ0.le hγ1 η lam Fin.elim0]; exact discreteKLDiv_uniformSimplex_le u
  have hround : ∀ t : ℕ, (∑ ω : Fin t → Fin d, (P_hist t ω).toReal *
        ∑ i : Fin d, ell t i * ((x_hist t ω).weights i - u.weights i)) ≤
      (Φ_exp t - Φ_exp (t + 1)) / η + η * (d : ℝ) + 2 * B * lam t + γ := fun t ↦ by
    let c_t : ℝ := η * (d : ℝ) + 2 * B * lam t + γ
    have hω_bound : ∀ ω : Fin t → Fin d,
        (∑ i : Fin d, ell t i * ((x_hist t ω).weights i - u.weights i)) ≤
          (1 / η) * (discreteKLDiv u.weights (p_hist t ω).weights -
            ∑ i₀ : Fin d, (x_hist t ω).weights i₀ *
              discreteKLDiv u.weights (p_hist (t + 1) (Fin.snoc ω i₀)).weights) + c_t := fun ω ↦ by
      have hp := banditState_weights_pos ell σ hγ0.le hγ1 η lam t ω
      have h1 := bandit_tdmd_one_step_expected hp (ell t) (σ t) (hell t) hη_pos (hlam t) hB hγ0
        hγ_half (hσ_bound t) u
      dsimp only at h1; rw [add_assoc (1 / η * _), add_assoc (1 / η * _)] at h1
      dsimp only [x_hist, p_hist, c_t]; rw [banditAction_def]; simp_rw [banditState_snoc]; exact h1
    have hsucc_eq : (∑ ω : Fin t → Fin d, (P_hist t ω).toReal * ∑ i₀ : Fin d,
        (x_hist t ω).weights i₀ * discreteKLDiv u.weights
          (p_hist (t + 1) (Fin.snoc ω i₀)).weights) = Φ_exp (t + 1) :=
      (sum_banditHistPMF_succ ell σ hγ0.le hγ1 η lam t
        (fun ω' ↦ discreteKLDiv u.weights (p_hist (t + 1) ω').weights)).symm
    calc (∑ ω : Fin t → Fin d, (P_hist t ω).toReal *
          ∑ i : Fin d, ell t i * ((x_hist t ω).weights i - u.weights i))
        ≤ ∑ ω : Fin t → Fin d, (P_hist t ω).toReal *
            ((1 / η) * (discreteKLDiv u.weights (p_hist t ω).weights - ∑ i₀ : Fin d,
              (x_hist t ω).weights i₀ * discreteKLDiv u.weights
                (p_hist (t + 1) (Fin.snoc ω i₀)).weights) + c_t) :=
          Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (hω_bound ω) ENNReal.toReal_nonneg
      _ = (Φ_exp t - Φ_exp (t + 1)) / η + η * (d : ℝ) + 2 * B * lam t + γ := by
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
          dsimp only [P_hist]
          rw [sum_banditHistPMF_toReal_eq_one, one_mul, show (∑ ω : Fin t → Fin d,
              (P_hist t ω).toReal * ((1 / η) * (discreteKLDiv u.weights (p_hist t ω).weights -
                ∑ i₀ : Fin d, (x_hist t ω).weights i₀ * discreteKLDiv u.weights
                  (p_hist (t + 1) (Fin.snoc ω i₀)).weights))) =
              (1 / η) * ∑ ω : Fin t → Fin d, ((P_hist t ω).toReal *
                discreteKLDiv u.weights (p_hist t ω).weights - (P_hist t ω).toReal * ∑ i₀ : Fin d,
                  (x_hist t ω).weights i₀ * discreteKLDiv u.weights
                    (p_hist (t + 1) (Fin.snoc ω i₀)).weights) by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ω _ ↦ by ring,
            Finset.sum_sub_distrib, hsucc_eq]
          dsimp only [Φ_exp, c_t]; ring
  have htele : ∑ t ∈ Finset.range T, (Φ_exp t - Φ_exp (t + 1)) = Φ_exp 0 - Φ_exp T := by
    have h := Finset.sum_range_sub (fun t ↦ -Φ_exp t) T
    simp only [sub_neg_eq_add, neg_add_eq_sub] at h; exact h
  have hlam_sum := sum_lam_klDrift_eq D κ hT
  have h_eta_balance : Real.log (d : ℝ) / η + (T : ℝ) * (η * (d : ℝ)) =
      2 * Real.sqrt ((d : ℝ) * (T : ℝ) * Real.log (d : ℝ)) := by
    have hη_eq : η = Real.sqrt (Real.log (d : ℝ)) / (Real.sqrt (d : ℝ) * Real.sqrt (T : ℝ)) := by
      dsimp [η]; rw [Real.sqrt_div hlog_pos.le, Real.sqrt_mul hd_pos.le]
    rw [hη_eq, Real.sqrt_mul (mul_nonneg hd_pos.le hT_pos.le), Real.sqrt_mul hd_pos.le]
    field_simp [hsqrtd_pos.ne', hsqrtT_pos.ne', (Real.sqrt_pos.mpr hlog_pos).ne']
    rw [Real.sq_sqrt hd_pos.le, Real.sq_sqrt hT_pos.le, Real.sq_sqrt hlog_pos.le]; ring
  have h_Tγ : (T : ℝ) * γ ≤ Real.sqrt ((d : ℝ) * (T : ℝ) * Real.log (d : ℝ)) :=
    (mul_le_mul_of_nonneg_left hγ_rate hT_pos.le).trans_eq (by
      rw [Real.sqrt_div (mul_nonneg hd_pos.le hlog_pos.le),
        Real.sqrt_mul (mul_nonneg hd_pos.le hT_pos.le), Real.sqrt_mul hd_pos.le]
      field_simp [hsqrtT_pos.ne']
      rw [Real.sqrt_mul hT_pos.le (d : ℝ), ← mul_assoc, ← sq, Real.sq_sqrt hT_pos.le])
  have h_sqrt_d : Real.sqrt ((d : ℝ) * (T : ℝ) * Real.log (d : ℝ)) ≤ (d : ℝ) * Real.sqrt (T : ℝ) :=
    (Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_left hlog_le_d
      (mul_nonneg hd_pos.le hT_pos.le)).trans_eq
      (by rw [mul_pow, Real.sq_sqrt hT_pos.le]; ring))).trans_eq
      (Real.sqrt_sq (mul_nonneg hd_pos.le hsqrtT_pos.le))
  have hphi_div : (Φ_exp 0 - Φ_exp T) / η ≤ Real.log (d : ℝ) / η :=
    div_le_div_of_nonneg_right (by linarith) hη_pos.le
  calc (∑ t ∈ Finset.range T, ∑ ω : Fin t → Fin d, (P_hist t ω).toReal *
        ∑ i : Fin d, ell t i * ((x_hist t ω).weights i - u.weights i))
      ≤ ∑ t ∈ Finset.range T, ((Φ_exp t - Φ_exp (t + 1)) / η +
          η * (d : ℝ) + 2 * B * lam t + γ) :=
        Finset.sum_le_sum fun t _ ↦ hround t
    _ = (Φ_exp 0 - Φ_exp T) / η + (T : ℝ) * (η * (d : ℝ)) +
          2 * B * (∑ t ∈ Finset.range T, lam t) + (T : ℝ) * γ := by
        rw [← htele]; simp only [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ _ := by
        have hd_sqrtT_nn : 0 ≤ (d : ℝ) * Real.sqrt (T : ℝ) := mul_nonneg hd_pos.le hsqrtT_pos.le
        rw [hlam_sum]; linarith [show 2 * B * (κ * ∑ t ∈ Finset.range (T - 1),
          Real.sqrt (klDrift D t)) = 2 * κ * B *
          (∑ t ∈ Finset.range (T - 1), Real.sqrt (klDrift D t)) by ring]

end Papers.arxiv_2510_15222
