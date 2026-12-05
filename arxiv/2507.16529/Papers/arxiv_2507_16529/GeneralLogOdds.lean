module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Valentinian Lungu, Joni Shaska, Ioannis Kontoyiannis, and Urbashi Mitra, "Bayesian causal
discovery: Posterior concentration and optimal detection", arXiv:2507.16529,
https://arxiv.org/abs/2507.16529. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2507_16529/README.md. -/

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Papers.arxiv_2507_16529.Asymptotics
public import Papers.arxiv_2507_16529.BinaryCase

import PaperLib.Probability.Concentration.BoundedLil
import PaperLib.Probability.Concentration.SubGammaLil
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Posterior Log-Odds Asymptotics in the General Linear Causal Model

Formalization of the exact posterior log-odds decomposition, KL divergence identity, non-subgraph
log-odds LIL bound, and single-edge supergraph log-odds limit for general weighted linear
Gaussian structural equation models
from Section 4.2 and Appendix C of Lungu, Shaska, Kontoyiannis, and Mitra (`arXiv:2507.16529`),
proved under standard Lean axioms.

## Main declarations

- **Posterior log-odds decomposition**: `log_semPosterior_div_eq`,
  `semPosterior_eq_inv_one_add_sum`.
- **KL divergence & non-subgraph log-odds**:
  `sum_limitTBlock_sub_self_eq_neg_klDiv`, `klDiv_limitSemMatrix_pos_of_not_le`,
  `log_posterior_ratio_not_le_ae`.
- **Single-edge supergraph log-odds**:
  `addParentResidualVar`, `addParentResidualVar_def`, `addParentResidualVar_pos`,
  `log_posterior_ratio_non_maximal_ae`.

## Source correspondence

- Section 4.2: `log_posterior_ratio_not_le_ae`, `log_posterior_ratio_non_maximal_ae`.
- Appendix C: `log_semPosterior_div_eq`,
  `sum_limitTBlock_sub_self_eq_neg_klDiv`, `addParentResidualVar_pos`, and the Schur-complement
  and supergraph residual expansions supporting `log_posterior_ratio_non_maximal_ae`.

## Formalization Notes

- In Section 2.2 and Section 4.2, writing `\pi(S \mid \mathbf{X}^n)` with `\propto` omits the
  model-dependent prior normalization factor `\sigma_w^{-\|S\|_0}`, contributing
  `(\|S^*\|_0 - \|S\|_0)\log \sigma_w` in `log_semPosterior_div_eq` and `\sigma / \sigma_w` in
  the `1 / \sqrt{n}` rate constant `\kappa` of `log_posterior_ratio_non_maximal_ae`.
-/

public section

namespace Papers.arxiv_2507_16529

noncomputable section

open Digraph Filter InformationTheory MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped BigOperators CausalDAG Matrix Matrix.Norms.L2Operator RealInnerProductSpace Topology

private def semKL {d : ℕ} (D : CausalDAG d) (A_star : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ) : ℝ :=
  (InformationTheory.klDiv (semLaw A_star σ) (semLaw (limitSemMatrix D A_star σ) σ)).toReal

private def lilScale (n : ℕ) : ℝ := Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))

private def semLogOdds {d n : ℕ} (D D_star : CausalDAG d) (σ σw : ℝ)
    (xs : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.log (semPosterior D σ σw xs / semPosterior D_star σ σw xs)

private lemma lilScale_ge_one {n : ℕ} (hn16 : 16 ≤ n) : 1 ≤ lilScale n := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hll := (one_lt_log_log_of_sixteen_le hn16).le
  dsimp only [lilScale]; rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith)

private lemma tendsto_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### 1. Exact Posterior Log-Odds Decomposition -/
section PosteriorLogOdds
variable {d n : ℕ}
/-- Exact log-odds decomposition between candidate DAG `D` and true DAG `D_star`:
`log (π(D | X^n) / π(D_star | X^n))` splits into the quadratic `T^{(j)}` difference, the
`log det Σ_w^{(j)}` difference, and the edge-count prior normalization `(|S^*|_0 - |S|_0) log σ_w`.
-/
theorem log_semPosterior_div_eq (D D_star : CausalDAG d) {σ σw : ℝ} (hσ : 0 < σ) (hσw : 0 < σw)
    (xs : Fin n → EuclideanSpace ℝ (Fin d)) :
    Real.log (semPosterior D σ σw xs / semPosterior D_star σ σw xs) = ∑ j : Fin d,
        ((1 / 2 : ℝ) * (semPosteriorTBlock D σ σw xs j - semPosteriorTBlock D_star σ σw xs j) +
          (1 / 2 : ℝ) * (Real.log (semPosteriorSigmaBlock D σ σw xs j).det -
            Real.log (semPosteriorSigmaBlock D_star σ σw xs j).det)) +
      ((D_star.edgeCount : ℝ) - (D.edgeCount : ℝ)) * Real.log σw := by
  have hden_pos : 0 < ∑ D' : CausalDAG d, semMarginalLikelihood D' σ σw xs :=
    Finset.sum_pos (fun D' _ ↦ semMarginalLikelihood_pos D' hσ hσw xs) (CausalDAG.univ_nonempty d)
  have hdiv : semPosterior D σ σw xs / semPosterior D_star σ σw xs =
      semMarginalLikelihood D σ σw xs / semMarginalLikelihood D_star σ σw xs := by
    rw [semPosterior_def, semPosterior_def]; exact div_div_div_cancel_right₀ hden_pos.ne' _ _
  let c_data : ℝ := (2 * π * σ ^ 2) ^ (-((n * d : ℕ) : ℝ) / 2) *
    Real.exp (-(∑ i : Fin n, ‖xs i‖ ^ 2) / (2 * σ ^ 2))
  let f : CausalDAG d → ℝ := fun G ↦ σw ^ (-(G.edgeCount : ℝ)) *
    Real.exp ((1 / 2 : ℝ) * ∑ j : Fin d, semPosteriorTBlock G σ σw xs j) *
    ∏ j : Fin d, Real.sqrt (semPosteriorSigmaBlock G σ σw xs j).det
  have hdet_pos : ∀ G j, 0 < (semPosteriorSigmaBlock G σ σw xs j).det := fun G j ↦
    (posDef_semPosteriorSigmaBlock G σ hσw xs j).det_pos
  have hf_pos : ∀ G : CausalDAG d, 0 < f G := fun G ↦ by
    have : 0 < ∏ j : Fin d, Real.sqrt (semPosteriorSigmaBlock G σ σw xs j).det :=
      Finset.prod_pos fun j _ ↦ Real.sqrt_pos.mpr (hdet_pos G j)
    dsimp only [f]; positivity
  have hlog_f : ∀ G : CausalDAG d, Real.log (f G) = -(G.edgeCount : ℝ) * Real.log σw +
      (1 / 2 : ℝ) * ∑ j : Fin d, semPosteriorTBlock G σ σw xs j +
      ∑ j : Fin d, (1 / 2 : ℝ) * Real.log (semPosteriorSigmaBlock G σ σw xs j).det := fun G ↦ by
    have hsqrt_pos : ∀ j, 0 < Real.sqrt (semPosteriorSigmaBlock G σ σw xs j).det := fun j ↦
      Real.sqrt_pos.mpr (hdet_pos G j)
    dsimp only [f]; rw [Real.log_mul (by positivity) (Finset.prod_pos fun j _ ↦ hsqrt_pos j).ne',
      Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_rpow hσw, Real.log_exp,
      Real.log_prod (s := Finset.univ)
        (f := fun j : Fin d ↦ Real.sqrt (semPosteriorSigmaBlock G σ σw xs j).det)
        (fun j _ ↦ (hsqrt_pos j).ne')]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Real.log_sqrt (hdet_pos G j).le]; ring
  have hratio : semMarginalLikelihood D σ σw xs / semMarginalLikelihood D_star σ σw xs =
      f D / f D_star := by
    rw [semMarginalLikelihood_eq D hσ hσw xs, semMarginalLikelihood_eq D_star hσ hσw xs]
    have hmul : ∀ G : CausalDAG d, (2 * π * σ ^ 2) ^ (-((n * d : ℕ) : ℝ) / 2) *
          Real.exp (-(∑ i : Fin n, ‖xs i‖ ^ 2) / (2 * σ ^ 2)) * σw ^ (-(G.edgeCount : ℝ)) *
          Real.exp ((1 / 2 : ℝ) * ∑ j : Fin d, semPosteriorTBlock G σ σw xs j) *
          ∏ j : Fin d, Real.sqrt (semPosteriorSigmaBlock G σ σw xs j).det = c_data * f G :=
      fun G ↦ by dsimp only [c_data, f]; ring
    rw [hmul D, hmul D_star]
    exact mul_div_mul_left (f D) (f D_star) (by dsimp only [c_data]; positivity)
  rw [hdiv, hratio, Real.log_div (hf_pos D).ne' (hf_pos D_star).ne', hlog_f D, hlog_f D_star]
  simp only [Finset.sum_add_distrib, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]; ring

/-- Exact inverse-sum representation of `semPosterior D_star σ σw xs`:
`π(D_star | X^n) = (1 + ∑_{D ≠ D_star} exp(log(π(D | X^n) / π(D_star | X^n))))⁻¹`. -/
theorem semPosterior_eq_inv_one_add_sum (D_star : CausalDAG d) {σ σw : ℝ} (hσ : 0 < σ)
    (hσw : 0 < σw) (xs : Fin n → EuclideanSpace ℝ (Fin d)) :
    semPosterior D_star σ σw xs = (1 + ∑ D ∈ Finset.univ.erase D_star,
        Real.exp (Real.log (semPosterior D σ σw xs / semPosterior D_star σ σw xs)))⁻¹ := by
  have hp_star := semPosterior_pos D_star hσ hσw xs
  have hsum := sum_semPosterior_eq_one hσ hσw xs
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ D_star)] at hsum
  refine eq_inv_of_mul_eq_one_right ?_
  rw [add_mul, one_mul, Finset.sum_mul, Finset.sum_congr rfl fun D _ ↦ by
    rw [Real.exp_log (div_pos (semPosterior_pos D hσ hσw xs) hp_star),
      div_mul_cancel₀ _ hp_star.ne']]
  linarith
end PosteriorLogOdds
/-! ### 2. KL Divergence Identity and Non-Subgraph Log-Odds -/
section NonSubgraphLogOdds
variable {d : ℕ}
private lemma ofLp_toEuclideanLin {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℝ) (x : EuclideanSpace ℝ κ) : (M.toEuclideanLin x).ofLp = M.mulVec x.ofLp := by
  simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) M x

private lemma toEuclideanLin_apply {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℝ) (x : EuclideanSpace ℝ κ) (i : ι) :
    (M.toEuclideanLin x).ofLp i = ∑ j : κ, M i j * x.ofLp j :=
  congrFun (ofLp_toEuclideanLin M x) i

private lemma inner_toEuclideanLin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (u v : EuclideanSpace ℝ ι) :
    ⟪u, M.toEuclideanLin v⟫ = ∑ i : ι, ∑ j : ι, u.ofLp i * M i j * v.ofLp j := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, ofLp_toEuclideanLin,
    Matrix.mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma toEuclideanLin_symm_inner {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (a b : EuclideanSpace ℝ ι) :
    ⟪a, M.toEuclideanLin b⟫ = ⟪b, M.toEuclideanLin a⟫ := by
  rw [inner_toEuclideanLin, inner_toEuclideanLin, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hMij : M i j = M j i := by simpa using (congrFun (congrFun hM.eq i) j).symm
  rw [hMij]; ring

private lemma toEuclideanLin_mul_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : IsUnit M.det) (x : EuclideanSpace ℝ ι) :
    M.toEuclideanLin (M⁻¹.toEuclideanLin x) = x := by
  change ((Matrix.toLpLin 2 2 M).comp (Matrix.toLpLin 2 2 M⁻¹)) x = x
  rw [← Matrix.toLpLin_mul_same, Matrix.mul_nonsing_inv _ hM, Matrix.toLpLin_one,
    LinearMap.id_apply]

private lemma memLp_coord_semLaw (A_star : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ) (j : Fin d) :
    MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ x j) 2 (semLaw A_star σ) :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp'
    (by rw [semLaw_def]; exact IsGaussian.memLp_id _ 2 (by simp))

/-- **Limiting `T_∞` difference equals negative KL divergence**:
`(1 / 2) ∑_j (T_∞^{(j)}(S) - T_∞^{(j)}(S^*)) = -D(P_{A^*} ‖ P_{A(S)})`. -/
theorem sum_limitTBlock_sub_self_eq_neg_klDiv (D_star D : CausalDAG d)
    (w_star : ∀ j, D_star.ParentIdx j → ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (1 / 2 : ℝ) * ∑ j : Fin d, (limitTBlock D (D_star.semMatrix w_star) σ j -
          limitTBlock D_star (D_star.semMatrix w_star) σ j) =
      -(InformationTheory.klDiv (semLaw (D_star.semMatrix w_star) σ)
        (semLaw (limitSemMatrix D (D_star.semMatrix w_star) σ) σ)).toReal := by
  let A_star := D_star.semMatrix w_star; let A := limitSemMatrix D A_star σ
  let B := (1 : Matrix (Fin d) (Fin d) ℝ) - A
  have hA_star : ∀ j i, A_star j i ≠ 0 → D_star.1.Adj i j :=
    fun _ _ h ↦ D_star.semMatrix_supported w_star h
  have hA : ∀ j i, A j i ≠ 0 → D.1.Adj i j := fun _ _ h ↦ D.semMatrix_supported _ h
  have hcoord := memLp_coord_semLaw A_star σ
  have hres_j : ∀ (j : Fin d) (x : EuclideanSpace ℝ (Fin d)),
      (x j - ⟪limitMuBlock D A_star σ j, D.parentVec j x⟫) ^ 2 = (∑ i : Fin d, B j i * x i) ^ 2 :=
    fun j x ↦ by
      have hlin : ⟪limitMuBlock D A_star σ j, D.parentVec j x⟫ = (A.toEuclideanLin x) j := by
        dsimp only [A]; rw [limitSemMatrix_def, CausalDAG.semMatrix_toEuclideanLin_apply]; rfl
      rw [hlin, toEuclideanLin_apply]; congr 1
      simp only [B, Matrix.sub_apply, Matrix.one_apply, sub_mul, ite_mul, one_mul, zero_mul,
        Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hint_j : ∀ j : Fin d,
      ∫ x, (x j - ⟪limitMuBlock D A_star σ j, D.parentVec j x⟫) ^ 2 ∂semLaw A_star σ =
        ∑ i : Fin d, ∑ k : Fin d, B j i * B j k * semCov A_star σ i k := fun j ↦ by
    have hfun : (fun x : EuclideanSpace ℝ (Fin d) ↦
        (x j - ⟪limitMuBlock D A_star σ j, D.parentVec j x⟫) ^ 2) =
        fun x ↦ ∑ i : Fin d, ∑ k : Fin d, (B j i * B j k) * (x i * x k) := by
      ext x; rw [hres_j j x, sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hfun, integral_finsetSum (f := fun i (x : EuclideanSpace ℝ (Fin d)) ↦
      ∑ k : Fin d, B j i * B j k * (x i * x k)) Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun k _ ↦
          ((hcoord i).integrable_mul (hcoord k)).const_mul _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum (f := fun k (x : EuclideanSpace ℝ (Fin d)) ↦
      B j i * B j k * (x i * x k)) Finset.univ fun k _ ↦
        ((hcoord i).integrable_mul (hcoord k)).const_mul _]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [integral_const_mul, integral_coord_mul_eq_semCov hA_star hσ i k]
  have hsum_int :
      ∑ j : Fin d, ∫ x, (x j - ⟪limitMuBlock D A_star σ j, D.parentVec j x⟫) ^ 2 ∂semLaw A_star σ =
        (σ ^ 2) * frobeniusSq (B * (1 - A_star)⁻¹) := by
    simp_rw [hint_j, semCov_def, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
      smul_eq_mul, frobeniusSq_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    conv_lhs => rw [Finset.sum_comm]
    simp_rw [Matrix.mul_apply, sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun k _ ↦ by ring
  have hsum_T : ∑ j : Fin d, (limitTBlock D A_star σ j - limitTBlock D_star A_star σ j) =
      (d : ℝ) - frobeniusSq (B * (1 - A_star)⁻¹) := by
    dsimp only [A_star]; simp_rw [limitTBlock_sub_self_eq D_star w_star hσ D]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
      ← Finset.mul_sum, hsum_int, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hσ.ne'), one_mul]
  change (1 / 2 : ℝ) * ∑ j : Fin d, (limitTBlock D A_star σ j - limitTBlock D_star A_star σ j) =
    -(InformationTheory.klDiv (semLaw A_star σ) (semLaw A σ)).toReal
  rw [hsum_T, toReal_klDiv_semLaw hA hA_star hσ]; dsimp only [B]; ring

/-- Whenever `(D_star, w_star)` is causally minimal, `0 < σ`, and `D_star` is not a subgraph of
`D`, the KL divergence `D(P_{A^*} ‖ P_{A(D)})` is strictly positive. -/
theorem klDiv_limitSemMatrix_pos_of_not_le {D_star D : CausalDAG d}
    {w_star : ∀ j, D_star.ParentIdx j → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hmin : IsCausallyMinimal D_star w_star σ) (hnle : ¬ (D_star ≤ D)) :
    0 < (InformationTheory.klDiv (semLaw (D_star.semMatrix w_star) σ)
      (semLaw (limitSemMatrix D (D_star.semMatrix w_star) σ) σ)).toReal := by
  let A_star := D_star.semMatrix w_star; let A := limitSemMatrix D A_star σ
  have hA_star : ∀ j i, A_star j i ≠ 0 → D_star.1.Adj i j :=
    fun _ _ h ↦ D_star.semMatrix_supported w_star h
  have hA : ∀ j i, A j i ≠ 0 → D.1.Adj i j := fun _ _ h ↦ D.semMatrix_supported _ h
  have hmat_ne : A_star ≠ A := fun heq ↦ hnle fun i j hij ↦ by
    by_contra hnD
    have hent := congrFun (congrFun heq j) i
    dsimp only [A_star, A] at hent; rw [limitSemMatrix_def] at hent
    rw [CausalDAG.semMatrix_apply_of_adj w_star hij,
      CausalDAG.semMatrix_apply_of_not_adj _ hnD] at hent
    exact (isCausallyMinimal_iff_forall_ne_zero hσ).mp hmin j ⟨i, hij⟩ hent
  have hlaw_ne : semLaw A_star σ ≠ semLaw A σ := fun hlaw ↦
    hmat_ne (eq_of_semLaw_eq hA_star hA hσ hlaw)
  have _ : IsProbabilityMeasure (semLaw A_star σ) := by rw [semLaw_def]; infer_instance
  have _ : IsProbabilityMeasure (semLaw A σ) := by rw [semLaw_def]; infer_instance
  refine ENNReal.toReal_pos_iff.mpr ⟨pos_iff_ne_zero.mpr fun h0 ↦
    hlaw_ne ((InformationTheory.klDiv_eq_zero_iff).mp h0), lt_top_iff_ne_top.mpr ?_⟩
  rw [semLaw_def, semLaw_def]
  exact klDiv_multivariateGaussian_ne_top (posDef_semCov hA_star hσ) (posDef_semCov hA hσ)

private lemma tendsto_log_det_semPosteriorSigmaBlock_add_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D_star : CausalDAG d} {A_star : Matrix (Fin d) (Fin d) ℝ}
    (hA_star : ∀ j i, A_star j i ≠ 0 → D_star.1.Adj i j) {σ σw : ℝ} (hσ : 0 < σ) (hσw : 0 < σw)
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (semLaw A_star σ) P) (D : CausalDAG d) (j : Fin d) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
        Real.log (semPosteriorSigmaBlock D σ σw (fun i : Fin n ↦ X i ω) j).det +
          (D.parentCount j : ℝ) * Real.log (n : ℝ))
      atTop (𝓝 (Real.log (limitSigmaBlock D A_star σ j).det)) := by
  have hlim_pos : 0 < (limitSigmaBlock D A_star σ j).det := by
    rw [limitSigmaBlock_def, Matrix.det_smul]
    have := (posDef_popParentGram hA_star hσ D j).inv.det_pos; positivity
  filter_upwards [tendsto_nsmul_semPosteriorSigmaBlock_ae hA_star hσ hσw hind hX D j] with ω hω
  refine ((Real.continuousAt_log hlim_pos.ne').tendsto.comp
    (continuous_id.matrix_det.continuousAt.tendsto.comp hω)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hdet_n := (posDef_semPosteriorSigmaBlock D σ hσw (fun i : Fin n ↦ X i ω) j).det_pos
  dsimp only [Function.comp_apply, id_eq]; rw [Matrix.det_smul, D.parentCount_eq_card_parentIdx,
    Real.log_mul (pow_ne_zero _ hn_pos.ne') hdet_n.ne', Real.log_pow, add_comm]

private lemma eventually_abs_log_det_diff_le_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D_star : CausalDAG d} {A_star : Matrix (Fin d) (Fin d) ℝ}
    (hA_star : ∀ j i, A_star j i ≠ 0 → D_star.1.Adj i j) {σ σw : ℝ} (hσ : 0 < σ) (hσw : 0 < σw)
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (semLaw A_star σ) P) (D : CausalDAG d) :
    ∃ C_det > 0, ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      |∑ j : Fin d, (Real.log (semPosteriorSigmaBlock D σ σw (fun i : Fin n ↦ X i ω) j).det -
          Real.log (semPosteriorSigmaBlock D_star σ σw (fun i : Fin n ↦ X i ω) j).det) +
        ((D.edgeCount : ℝ) - (D_star.edgeCount : ℝ)) * Real.log (n : ℝ)| ≤ C_det := by
  let L_lim : ℝ := ∑ j : Fin d, (Real.log (limitSigmaBlock D A_star σ j).det -
      Real.log (limitSigmaBlock D_star A_star σ j).det)
  refine ⟨|L_lim| + 1, by positivity, ?_⟩; filter_upwards [eventually_all.mpr
      (tendsto_log_det_semPosteriorSigmaBlock_add_ae hA_star hσ hσw hind hX D),
    eventually_all.mpr
      (tendsto_log_det_semPosteriorSigmaBlock_add_ae hA_star hσ hσw hind hX D_star)] with ω hωD hωDs
  refine ((Metric.tendsto_nhds.mp
    (tendsto_finset_sum Finset.univ fun j _ ↦ (hωD j).sub (hωDs j))) 1 zero_lt_one).mono
    fun n hn ↦ ?_
  have hrew : ∑ j : Fin d,
      ((Real.log (semPosteriorSigmaBlock D σ σw (fun i : Fin n ↦ X i ω) j).det +
          (D.parentCount j : ℝ) * Real.log (n : ℝ)) -
        (Real.log (semPosteriorSigmaBlock D_star σ σw (fun i : Fin n ↦ X i ω) j).det +
          (D_star.parentCount j : ℝ) * Real.log (n : ℝ))) =
      ∑ j : Fin d, (Real.log (semPosteriorSigmaBlock D σ σw (fun i : Fin n ↦ X i ω) j).det -
        Real.log (semPosteriorSigmaBlock D_star σ σw (fun i : Fin n ↦ X i ω) j).det) +
      ((D.edgeCount : ℝ) - (D_star.edgeCount : ℝ)) * Real.log (n : ℝ) := by
    simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul,
      ← Nat.cast_sum, D.sum_parentCount_eq_edgeCount, D_star.sum_parentCount_eq_edgeCount]; ring
  rw [Real.dist_eq, hrew] at hn; linarith [abs_sub_abs_le_abs_sub
    (∑ j : Fin d, (Real.log (semPosteriorSigmaBlock D σ σw (fun i : Fin n ↦ X i ω) j).det -
        Real.log (semPosteriorSigmaBlock D_star σ σw (fun i : Fin n ↦ X i ω) j).det) +
      ((D.edgeCount : ℝ) - (D_star.edgeCount : ℝ)) * Real.log (n : ℝ)) L_lim]

private lemma eventually_log_le_lilScale :
    ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) ≤ lilScale n := by
  filter_upwards [eventually_ge_atTop 256] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let y : ℝ := (n : ℝ) ^ (1 / 4 : ℝ); have hy_pos : 0 < y := Real.rpow_pos_of_pos hn_pos _
  have hy_ge : 4 ≤ y := by
    have h4 : (4 : ℝ) = (256 : ℝ) ^ (1 / 4 : ℝ) := by
      rw [show (256 : ℝ) = (4 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h4]; exact Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hn) (by norm_num)
  have hlog_le_sqrt : Real.log (n : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have hn_eq : (n : ℝ) = y ^ (4 : ℝ) := by
      dsimp only [y]; rw [← Real.rpow_mul hn_pos.le]; norm_num
    have hsqrt_eq : Real.sqrt (n : ℝ) = y * y := by
      rw [Real.sqrt_eq_rpow]; dsimp only [y]; rw [← Real.rpow_add hn_pos]; norm_num
    rw [hsqrt_eq, hn_eq, Real.log_rpow hy_pos]; nlinarith [Real.log_le_sub_one_of_pos hy_pos]
  exact hlog_le_sqrt.trans (Real.sqrt_le_sqrt (le_mul_of_one_le_right hn_pos.le
    (one_lt_log_log_of_sixteen_le (by omega)).le))

/-- **Lemma 4**: for any DAG `D` not containing `D_star` as a
subgraph, `D(P_{A^*} ‖ P_{A(D)}) > 0` and almost surely eventually
`|log (π(D | X^n) / π(D_star | X^n)) + n D(P_{A^*} ‖ P_{A(D)})| ≤ C √(n log log n)`. -/
theorem log_posterior_ratio_not_le_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D_star : CausalDAG d} {w_star : ∀ j, D_star.ParentIdx j → ℝ}
    {σ σw : ℝ} (hσ : 0 < σ) (hσw : 0 < σw) (hmin : IsCausallyMinimal D_star w_star σ)
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (semLaw (D_star.semMatrix w_star) σ) P)
    {D : CausalDAG d} (hnle : ¬ (D_star ≤ D)) :
    0 < (InformationTheory.klDiv (semLaw (D_star.semMatrix w_star) σ)
      (semLaw (limitSemMatrix D (D_star.semMatrix w_star) σ) σ)).toReal ∧
    ∃ C > 0, ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      |Real.log (semPosterior D σ σw (fun i : Fin n ↦ X i ω) /
          semPosterior D_star σ σw (fun i : Fin n ↦ X i ω)) +
        (n : ℝ) * (InformationTheory.klDiv (semLaw (D_star.semMatrix w_star) σ)
          (semLaw (limitSemMatrix D (D_star.semMatrix w_star) σ) σ)).toReal| ≤
        C * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  refine ⟨klDiv_limitSemMatrix_pos_of_not_le hσ hmin hnle, ?_⟩
  let A_star := D_star.semMatrix w_star
  have hA_star : ∀ j i, A_star j i ≠ 0 → D_star.1.Adj i j :=
    fun _ _ h ↦ D_star.semMatrix_supported w_star h
  choose CD hCD_pos hae_TD using fun j : Fin d ↦
    exists_abs_semPosteriorTBlock_sub_le_ae hA_star hσ hσw hind hX D j
  choose CDs hCDs_pos hae_TDs using fun j : Fin d ↦
    exists_abs_semPosteriorTBlock_sub_le_ae hA_star hσ hσw hind hX D_star j
  obtain ⟨C_det, hC_det_pos, hae_det⟩ := eventually_abs_log_det_diff_le_ae hA_star hσ hσw hind hX D
  let C_T : ℝ := ∑ j : Fin d, (CD j + CDs j)
  let C_ed : ℝ := |(D_star.edgeCount : ℝ) - (D.edgeCount : ℝ)|
  let C_pr : ℝ := C_ed * |Real.log σw|
  let C : ℝ := (1 / 2 : ℝ) * C_T + (1 / 2 : ℝ) * C_ed + (1 / 2 : ℝ) * C_det + C_pr + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ C_T := Finset.sum_nonneg fun j _ ↦ add_nonneg (hCD_pos j).le (hCDs_pos j).le
    dsimp only [C, C_pr]; positivity
  refine ⟨C, hC_pos, ?_⟩; rw [← eventually_all] at hae_TD hae_TDs
  filter_upwards [hae_TD, hae_TDs, hae_det] with ω hωD hωDs hωdet
  rw [← eventually_all] at hωD hωDs
  filter_upwards [hωD, hωDs, hωdet, eventually_ge_atTop 16, eventually_log_le_lilScale] with
    n hnD hnDs hndet hn16 hlog_le
  let xs : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ X i ω; have hLn1 := lilScale_ge_one hn16
  set T1 := (1 / 2 : ℝ) * ∑ j : Fin d,
    ((semPosteriorTBlock D σ σw xs j - (n : ℝ) * limitTBlock D A_star σ j) -
      (semPosteriorTBlock D_star σ σw xs j - (n : ℝ) * limitTBlock D_star A_star σ j))
  set T2 := (1 / 2 : ℝ) * (∑ j : Fin d, (Real.log (semPosteriorSigmaBlock D σ σw xs j).det -
        Real.log (semPosteriorSigmaBlock D_star σ σw xs j).det) +
    ((D.edgeCount : ℝ) - (D_star.edgeCount : ℝ)) * Real.log (n : ℝ))
  set T3 := (1 / 2 : ℝ) * (((D_star.edgeCount : ℝ) - (D.edgeCount : ℝ)) * Real.log (n : ℝ))
  set T4 := ((D_star.edgeCount : ℝ) - (D.edgeCount : ℝ)) * Real.log σw
  have hexact : semLogOdds D D_star σ σw xs + (n : ℝ) * semKL D A_star σ = T1 + T2 + T3 + T4 := by
    dsimp only [semLogOdds, semKL]; rw [log_semPosterior_div_eq D D_star hσ hσw xs]
    have hkl_n : (1 / 2 : ℝ) * (-(n : ℝ) * ∑ j : Fin d, limitTBlock D A_star σ j -
        -(n : ℝ) * ∑ j : Fin d, limitTBlock D_star A_star σ j) =
        (n : ℝ) * semKL D A_star σ := by
      have h := congrArg (fun x : ℝ ↦ -(n : ℝ) * x)
        (sum_limitTBlock_sub_self_eq_neg_klDiv D_star D w_star hσ)
      dsimp only [A_star, semKL]; simp only [Finset.sum_sub_distrib] at h; linarith
    dsimp only [semKL] at hkl_n; dsimp only [T1, T2, T3, T4]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; linarith
  have hb1 : |T1| ≤ (1 / 2 : ℝ) * (C_T * lilScale n) := by
    dsimp only [T1]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun j _ ↦ ?_).trans (Finset.sum_mul _ _ _).symm.le)) (by norm_num)
    have h1 := abs_sub_le (semPosteriorTBlock D σ σw xs j - (n : ℝ) * limitTBlock D A_star σ j) 0
      (semPosteriorTBlock D_star σ σw xs j - (n : ℝ) * limitTBlock D_star A_star σ j)
    rw [sub_zero, zero_sub, abs_neg] at h1; dsimp only [lilScale]; linarith [hnD j, hnDs j]
  have hb2 : |T2| ≤ (1 / 2 : ℝ) * (C_det * lilScale n) := by
    dsimp only [T2]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact mul_le_mul_of_nonneg_left
      (hndet.trans (le_mul_of_one_le_right hC_det_pos.le hLn1)) (by norm_num)
  have hb3 : |T3| ≤ (1 / 2 : ℝ) * (C_ed * lilScale n) := by
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    dsimp only [T3]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_mul, abs_of_nonneg hlog_nn]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_le (abs_nonneg _)) (by norm_num)
  have hb4 : |T4| ≤ C_pr * lilScale n := by
    dsimp only [T4]; rw [abs_mul]; exact le_mul_of_one_le_right (by positivity) hLn1
  have htri := abs_add_le (T1 + T2 + T3) T4; have htri2 := abs_add_le (T1 + T2) T3
  have htri3 := abs_add_le T1 T2
  change |semLogOdds D D_star σ σw xs + (n : ℝ) * semKL D A_star σ| ≤ C * lilScale n
  rw [hexact]; dsimp only [C]; nlinarith
end NonSubgraphLogOdds
/-! ### 3. Single-Edge Supergraph Log-Odds -/
section SingleEdgeSupergraph
variable {d : ℕ}
/-- Population residual variance `𝔼[(X(k) - β^*ᵀ P_{j₀}(S^*, X))^2]` when adding `k` as a parent
of `j₀` under `semLaw A_star σ`. -/
@[expose] def addParentResidualVar (D_star : CausalDAG d) (A_star : Matrix (Fin d) (Fin d) ℝ)
    (σ : ℝ) (j₀ k : Fin d) : ℝ :=
  let k_vec : EuclideanSpace ℝ (D_star.ParentIdx j₀) :=
    WithLp.toLp 2 fun p ↦ semCov A_star σ k p.1
  semCov A_star σ k k - ⟪k_vec, (popParentGram D_star A_star σ j₀)⁻¹.toEuclideanLin k_vec⟫

/-- Definitional equality for `addParentResidualVar`. -/
lemma addParentResidualVar_def (D_star : CausalDAG d) (A_star : Matrix (Fin d) (Fin d) ℝ)
    (σ : ℝ) (j₀ k : Fin d) :
    addParentResidualVar D_star A_star σ j₀ k =
      let k_vec : EuclideanSpace ℝ (D_star.ParentIdx j₀) :=
        WithLp.toLp 2 fun p ↦ semCov A_star σ k p.1
      semCov A_star σ k k -
        ⟪k_vec, (popParentGram D_star A_star σ j₀)⁻¹.toEuclideanLin k_vec⟫ := rfl

private lemma memLp_parentVec_semLaw' (D : CausalDAG d) (A_star : Matrix (Fin d) (Fin d) ℝ)
    (σ : ℝ) (j : Fin d) : MemLp (D.parentVec j) 2 (semLaw A_star σ) :=
  (LinearMap.toContinuousLinearMap
    { toFun := D.parentVec j, map_add' := fun _ _ ↦ by ext p; simp,
      map_smul' := fun (r : ℝ) _ ↦ by ext p; simp [CausalDAG.parentVec_apply] }).comp_memLp'
    (by rw [semLaw_def]; exact IsGaussian.memLp_id _ 2 (by simp))

/-- Whenever `A_star` is supported on `D_star`, `0 < σ`, and `k` is not already a parent of `j₀`,
`addParentResidualVar D_star A_star σ j₀ k` is strictly positive. -/
theorem addParentResidualVar_pos {D_star : CausalDAG d} {A_star : Matrix (Fin d) (Fin d) ℝ}
    (hA_star : ∀ j i, A_star j i ≠ 0 → D_star.1.Adj i j) {σ : ℝ} (hσ : 0 < σ)
    {j₀ k : Fin d} (hnadj : ¬ D_star.1.Adj k j₀) :
    0 < addParentResidualVar D_star A_star σ j₀ k := by
  classical
  let _ : IsProbabilityMeasure (semLaw A_star σ) := by rw [semLaw_def]; infer_instance
  let k_vec : EuclideanSpace ℝ (D_star.ParentIdx j₀) :=
    WithLp.toLp 2 fun p ↦ semCov A_star σ k p.1
  let β_star : EuclideanSpace ℝ (D_star.ParentIdx j₀) :=
    (popParentGram D_star A_star σ j₀)⁻¹.toEuclideanLin k_vec
  have hc_eq : (WithLp.toLp 2 fun p : D_star.ParentIdx j₀ ↦
      ∫ x, x k * D_star.parentVec j₀ x p ∂semLaw A_star σ) = k_vec := by
    ext p; simp only [CausalDAG.parentVec_apply, k_vec]
    exact integral_coord_mul_eq_semCov hA_star hσ k p.1
  have hmin := integral_sub_inner_sq_minimizer (memLp_parentVec_semLaw' D_star A_star σ j₀)
    (integral_parentVec_outer_eq_popParentGram hA_star hσ D_star j₀)
    (posDef_popParentGram hA_star hσ D_star j₀) (memLp_coord_semLaw A_star σ k)
  rw [hc_eq] at hmin; have hk2 : ∫ x, x k ^ 2 ∂semLaw A_star σ = semCov A_star σ k k := by
    rw [show (fun x : EuclideanSpace ℝ (Fin d) ↦ x k ^ 2) = fun x ↦ x k * x k by ext x; ring,
      integral_coord_mul_eq_semCov hA_star hσ k k]
  rw [addParentResidualVar_def, ← hk2]; change (∫ x, x k ^ 2 ∂semLaw A_star σ) -
    ⟪k_vec, (popParentGram D_star A_star σ j₀)⁻¹.toEuclideanLin k_vec⟫ > 0
  rw [← hmin]; let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i : Fin d ↦
    (if i = k then (1 : ℝ) else 0) - if h : D_star.1.Adj i j₀ then β_star ⟨i, h⟩ else 0
  have hv_inner : ∀ x : EuclideanSpace ℝ (Fin d),
      ⟪v, x⟫ = x k - ⟪β_star, D_star.parentVec j₀ x⟫ := fun x ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, CausalDAG.parentVec_apply, v]
    have hsub : ∑ i : Fin d, x.ofLp i * ((if i = k then (1 : ℝ) else 0) -
        if h : D_star.1.Adj i j₀ then β_star ⟨i, h⟩ else 0) =
        x.ofLp k -
          ∑ i : Fin d, (if h : D_star.1.Adj i j₀ then β_star ⟨i, h⟩ else 0) * x.ofLp i := by
      simp [mul_sub, Finset.sum_sub_distrib, mul_comm]
    rw [hsub]; congr 1; rw [← Finset.sum_subset
      (Finset.subset_univ (Finset.univ.filter fun i : Fin d ↦ D_star.1.Adj i j₀))]
    · refine Finset.sum_bij (fun i hi ↦ (⟨i, (Finset.mem_filter.mp hi).2⟩ : D_star.ParentIdx j₀))
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun p _ ↦ ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩, rfl⟩) fun i hi ↦ ?_
      have hadj : D_star.1.Adj i j₀ := (Finset.mem_filter.mp hi).2; simp [hadj, mul_comm]
    · intro i _ hi; rw [Finset.mem_filter, not_and] at hi; simp [hi (Finset.mem_univ i)]
  have hint_quad : ∫ x, (x k - ⟪β_star, D_star.parentVec j₀ x⟫) ^ 2 ∂semLaw A_star σ =
      ⟪v, (semCov A_star σ).toEuclideanLin v⟫ := by
    have hcoord := memLp_coord_semLaw A_star σ
    have hfun : (fun x : EuclideanSpace ℝ (Fin d) ↦ (x k - ⟪β_star, D_star.parentVec j₀ x⟫) ^ 2) =
        fun x ↦ ∑ a : Fin d, ∑ b : Fin d, (v a * v b) * (x a * x b) := by
      ext x; rw [← hv_inner x, sq]; simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hfun, integral_finsetSum (f := fun a (x : EuclideanSpace ℝ (Fin d)) ↦
      ∑ b : Fin d, v a * v b * (x a * x b)) Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun b _ ↦
          ((hcoord i).integrable_mul (hcoord b)).const_mul _]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, ofLp_toEuclideanLin,
      Matrix.mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_finsetSum (f := fun b (x : EuclideanSpace ℝ (Fin d)) ↦
      v a * v b * (x a * x b)) Finset.univ fun b _ ↦
        ((hcoord a).integrable_mul (hcoord b)).const_mul _]
    exact Finset.sum_congr rfl fun b _ ↦ by
      rw [integral_const_mul, integral_coord_mul_eq_semCov hA_star hσ a b]; ring
  rw [hint_quad]; have hv_ne : v.ofLp ≠ 0 := fun hz ↦ by
    have hvk := congrFun hz k; dsimp only [v] at hvk; simp [hnadj] at hvk
  rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial, ofLp_toEuclideanLin]
  simpa [dotProduct, Matrix.mulVec, mul_comm] using
    (posDef_semCov hA_star hσ).dotProduct_mulVec_pos hv_ne

private lemma posDef_quad_maximizer {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : P.PosDef) (b u : EuclideanSpace ℝ ι) :
    2 * ⟪b, u⟫ - ⟪u, P.toEuclideanLin u⟫ ≤ ⟪b, P⁻¹.toEuclideanLin b⟫ := by
  let u_star : EuclideanSpace ℝ ι := P⁻¹.toEuclideanLin b
  have hPu := toEuclideanLin_mul_inv (isUnit_iff_ne_zero.mpr hP.det_pos.ne') b
  have hsymm := toEuclideanLin_symm_inner hP.isHermitian u_star u
  have hnonneg : 0 ≤ ⟪u - u_star, P.toEuclideanLin (u - u_star)⟫ := by
    rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial, ofLp_toEuclideanLin]
    simpa [dotProduct, Matrix.mulVec, mul_comm] using
      hP.posSemidef.dotProduct_mulVec_nonneg (u - u_star).ofLp
  have hcomm : ⟪u_star, b⟫ = ⟪b, u_star⟫ := real_inner_comm _ _
  have hcomm2 : ⟪u, b⟫ = ⟪b, u⟫ := real_inner_comm _ _
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hPu, hsymm, hPu, hcomm] at hnonneg
  dsimp only [u_star] at hnonneg; linarith

private lemma sum_parentIdx_extend {D₁ D₂ : CausalDAG d} [DecidableRel D₁.1.Adj] (hle : D₁ ≤ D₂)
    (j : Fin d)
    (g : D₁.ParentIdx j → ℝ) :
    (∑ q : D₂.ParentIdx j, if h : D₁.1.Adj q.1 j then g ⟨q.1, h⟩ else 0) =
      ∑ p : D₁.ParentIdx j, g p := by
  rw [← Finset.sum_subset
    (Finset.subset_univ (Finset.univ.filter fun q : D₂.ParentIdx j ↦ D₁.1.Adj q.1 j))]
  · refine Finset.sum_bij (fun q hq ↦ (⟨q.1, (Finset.mem_filter.mp hq).2⟩ : D₁.ParentIdx j))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : D₁.ParentIdx j → Fin d) h))
      (fun p _ ↦ ⟨⟨p.1, hle p.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩, rfl⟩)
      fun _ hq ↦ dite_eq_left (Finset.mem_filter.mp hq).2
  · intro q _ hq; rw [Finset.mem_filter, not_and] at hq
    exact dite_eq_right_iff.mpr fun h ↦ absurd h (hq (Finset.mem_univ q))

private lemma semPosteriorTBlock_mono_of_le {D₁ D₂ : CausalDAG d} (hle : D₁ ≤ D₂) {σ σw : ℝ}
    (hσw : 0 < σw) {n : ℕ} (xs : Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    semPosteriorTBlock D₁ σ σw xs j ≤ semPosteriorTBlock D₂ σ σw xs j := by
  classical
  let P (D : CausalDAG d) := semPosteriorPrecisionBlock D σ σw xs j
  let b (D : CausalDAG d) := semPosteriorBBlock D σ xs j
  let u₁ : EuclideanSpace ℝ (D₁.ParentIdx j) := semPosteriorMuBlock D₁ σ σw xs j
  let u₂ : EuclideanSpace ℝ (D₂.ParentIdx j) := WithLp.toLp 2 fun q : D₂.ParentIdx j ↦
    if h : D₁.1.Adj q.1 j then u₁ ⟨q.1, h⟩ else 0
  have hb_eq : ⟪b D₂, u₂⟫ = ⟪b D₁, u₁⟫ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    simp_rw [show ∀ q : D₂.ParentIdx j, u₂.ofLp q * (b D₂).ofLp q =
      if h : D₁.1.Adj q.1 j then u₁.ofLp ⟨q.1, h⟩ * (b D₁).ofLp ⟨q.1, h⟩ else 0 from fun q ↦ by
        by_cases hadj : D₁.1.Adj q.1 j <;> simp [u₂, b, hadj, semPosteriorBBlock_def]]
    exact sum_parentIdx_extend hle j (fun p ↦ u₁.ofLp p * (b D₁).ofLp p)
  have hP_eq : ⟪u₂, (P D₂).toEuclideanLin u₂⟫ = ⟪u₁, (P D₁).toEuclideanLin u₁⟫ := by
    have hquad (D : CausalDAG d) (u : EuclideanSpace ℝ (D.ParentIdx j)) :
        ⟪u, (P D).toEuclideanLin u⟫ = (σw ^ 2)⁻¹ * ∑ p : D.ParentIdx j, u p ^ 2 +
          (σ ^ 2)⁻¹ * ∑ i : Fin n, ⟪u, D.parentVec j (xs i)⟫ ^ 2 := by
      rw [inner_toEuclideanLin]
      simp only [P, semPosteriorPrecisionBlock_def, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, CausalDAG.parentVec_apply,
        smul_eq_mul, mul_add, add_mul, Finset.sum_add_distrib]
      congr 1
      · simp_rw [show ∀ p : D.ParentIdx j,
          (∑ q : D.ParentIdx j, u.ofLp p * ((σw ^ 2)⁻¹ * if p = q then 1 else 0) * u.ofLp q) =
            (σw ^ 2)⁻¹ * u.ofLp p ^ 2 from fun p ↦ by simp [sq]; ring, Finset.mul_sum]
      · simp_rw [Finset.mul_sum, Finset.sum_mul]
        conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
        conv_lhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, CausalDAG.parentVec_apply,
          sq, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hquad D₂ u₂, hquad D₁ u₁]
    have hnorm2 : ∑ q : D₂.ParentIdx j, u₂ q ^ 2 = ∑ p : D₁.ParentIdx j, u₁ p ^ 2 := by
      simp_rw [show ∀ q : D₂.ParentIdx j, u₂ q ^ 2 =
        if h : D₁.1.Adj q.1 j then u₁ ⟨q.1, h⟩ ^ 2 else 0 from fun q ↦ by
          by_cases hadj : D₁.1.Adj q.1 j <;> simp [u₂, hadj]]
      exact sum_parentIdx_extend hle j (fun p ↦ u₁ p ^ 2)
    have hdot_i : ∀ i : Fin n, ⟪u₂, D₂.parentVec j (xs i)⟫ = ⟪u₁, D₁.parentVec j (xs i)⟫ :=
      fun i ↦ by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, CausalDAG.parentVec_apply]
        simp_rw [show ∀ q : D₂.ParentIdx j, xs i q.1 * u₂ q =
          if h : D₁.1.Adj q.1 j then xs i q.1 * u₁ ⟨q.1, h⟩ else 0 from fun q ↦ by
            by_cases hadj : D₁.1.Adj q.1 j <;> simp [u₂, hadj]]
        exact sum_parentIdx_extend hle j (fun p ↦ xs i p.1 * u₁ p)
    rw [hnorm2]; simp_rw [hdot_i]
  have hT1 : semPosteriorTBlock D₁ σ σw xs j =
      2 * ⟪b D₁, u₁⟫ - ⟪u₁, (P D₁).toEuclideanLin u₁⟫ := by
    have hP1 := posDef_semPosteriorPrecisionBlock D₁ σ hσw xs j
    have hPu : (P D₁).toEuclideanLin u₁ = b D₁ := by
      dsimp only [u₁, P, b]; rw [semPosteriorMuBlock_def, semPosteriorSigmaBlock_def]
      exact toEuclideanLin_mul_inv (isUnit_iff_ne_zero.mpr hP1.det_pos.ne') _
    rw [semPosteriorTBlock_def, ← semPosteriorMuBlock_def]
    change ⟪b D₁, u₁⟫ = _; rw [hPu, real_inner_comm u₁]; ring
  rw [hT1, ← hb_eq, ← hP_eq, semPosteriorTBlock_def, semPosteriorSigmaBlock_def]
  exact posDef_quad_maximizer (posDef_semPosteriorPrecisionBlock D₂ σ hσw xs j) (b D₂) u₂

private lemma singleEdge_other_node_blocks_eq {D_star D_plus : CausalDAG d} {k j₀ : Fin d}
    (hspec : ∀ a b, D_plus.1.Adj a b ↔ D_star.1.Adj a b ∨ (a = k ∧ b = j₀))
    {σ σw : ℝ} (hσw : 0 < σw) {n : ℕ} (xs : Fin n → EuclideanSpace ℝ (Fin d))
    {j : Fin d} (hj : j ≠ j₀) :
    (semPosteriorSigmaBlock D_plus σ σw xs j).det =
      (semPosteriorSigmaBlock D_star σ σw xs j).det ∧
    semPosteriorTBlock D_plus σ σw xs j = semPosteriorTBlock D_star σ σw xs j := by
  let e : D_star.ParentIdx j ≃ D_plus.ParentIdx j :=
    { toFun := fun p ↦ ⟨p.1, (hspec p.1 j).mpr (.inl p.2)⟩
      invFun := fun q ↦ ⟨q.1, ((hspec q.1 j).mp q.2).resolve_right fun h ↦ hj h.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let P_plus := semPosteriorPrecisionBlock D_plus σ σw xs j
  let P_star := semPosteriorPrecisionBlock D_star σ σw xs j
  let S_plus := semPosteriorSigmaBlock D_plus σ σw xs j
  let S_star := semPosteriorSigmaBlock D_star σ σw xs j
  have hP : P_plus.reindex e.symm e.symm = P_star := by
    ext p q; simp [Matrix.reindex_apply, P_plus, P_star, semPosteriorPrecisionBlock_def, e,
      Matrix.sum_apply, Matrix.vecMulVec_apply, CausalDAG.parentVec_apply, Matrix.one_apply,
      Subtype.ext_iff]
  have hdetP : P_plus.det = P_star.det := by rw [← Matrix.det_reindex_self e.symm P_plus, hP]
  have hdetP_star : IsUnit P_star.det :=
    isUnit_iff_ne_zero.mpr (posDef_semPosteriorPrecisionBlock D_star σ hσw xs j).det_pos.ne'
  have hmul_ps : P_star * (S_plus.reindex e.symm e.symm) = 1 := by
    have hmul : P_plus * S_plus = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr
      (posDef_semPosteriorPrecisionBlock D_plus σ hσw xs j).det_pos.ne')
    ext p q; have hmul_eq := congrFun (congrFun hmul (e p)) (e q)
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      Matrix.one_apply] at hmul_eq ⊢
    rw [Fintype.sum_equiv e (fun r ↦ P_star p r * S_plus (e r) (e q))
      (fun s ↦ P_plus (e p) s * S_plus s (e q)) fun r ↦ ?_]
    · simpa [e.injective.eq_iff] using hmul_eq
    · have hPr := congrFun (congrFun hP p) r
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm] at hPr; rw [← hPr]
  have hS : S_plus.reindex e.symm e.symm = S_star := by
    calc S_plus.reindex e.symm e.symm = (S_star * P_star) * (S_plus.reindex e.symm e.symm) := by
          dsimp only [S_star]; rw [semPosteriorSigmaBlock_def, Matrix.nonsing_inv_mul _ hdetP_star,
            Matrix.one_mul]
      _ = S_star * (P_star * (S_plus.reindex e.symm e.symm)) := Matrix.mul_assoc _ _ _
      _ = S_star := by rw [hmul_ps, Matrix.mul_one]
  have hB : ∀ p : D_plus.ParentIdx j, (semPosteriorBBlock D_plus σ xs j).ofLp p =
      (semPosteriorBBlock D_star σ xs j).ofLp (e.symm p) := fun p ↦ by
    change EuclideanSpace.proj (𝕜 := ℝ) p (semPosteriorBBlock D_plus σ xs j) =
      EuclideanSpace.proj (𝕜 := ℝ) (e.symm p) (semPosteriorBBlock D_star σ xs j)
    simp only [semPosteriorBBlock_def, map_smul, map_sum, EuclideanSpace.coe_proj,
      CausalDAG.parentVec_apply, smul_eq_mul]; rfl
  refine ⟨by rw [semPosteriorSigmaBlock_def, semPosteriorSigmaBlock_def,
    Matrix.det_nonsing_inv, Matrix.det_nonsing_inv, hdetP], ?_⟩
  rw [semPosteriorTBlock_def, semPosteriorTBlock_def, inner_toEuclideanLin, inner_toEuclideanLin]
  refine Fintype.sum_equiv e.symm _ _ fun p ↦ Fintype.sum_equiv e.symm _ _ fun q ↦ ?_
  have hSq := congrFun (congrFun hS (e.symm p)) (e.symm q)
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    Equiv.apply_symm_apply] at hSq
  dsimp only [S_plus, S_star] at hSq; rw [hSq, hB p, hB q]

private lemma singleEdge_schur_det_ratio {D_star D_plus : CausalDAG d} {k j₀ : Fin d}
    (hnadj : ¬ D_star.1.Adj k j₀)
    (hspec : ∀ a b, D_plus.1.Adj a b ↔ D_star.1.Adj a b ∨ (a = k ∧ b = j₀))
    {σ σw : ℝ} (hσw : 0 < σw) {n : ℕ} (xs : Fin n → EuclideanSpace ℝ (Fin d)) :
    let d_vec : EuclideanSpace ℝ (D_star.ParentIdx j₀) :=
      WithLp.toLp 2 fun p ↦ (σ ^ 2)⁻¹ * ∑ i : Fin n, xs i p.1 * xs i k
    let a_n : ℝ := (σw ^ 2)⁻¹ + (σ ^ 2)⁻¹ * ∑ i : Fin n, xs i k ^ 2 -
      ⟪d_vec, (semPosteriorSigmaBlock D_star σ σw xs j₀).toEuclideanLin d_vec⟫
    0 < a_n ∧ Real.log (semPosteriorSigmaBlock D_plus σ σw xs j₀).det -
        Real.log (semPosteriorSigmaBlock D_star σ σw xs j₀).det = -Real.log a_n := by
  classical
  intro d_vec a_n; let e : D_star.ParentIdx j₀ ⊕ Unit ≃ D_plus.ParentIdx j₀ :=
    { toFun := Sum.elim (fun p ↦ ⟨p.1, (hspec p.1 j₀).mpr (.inl p.2)⟩)
        (fun _ ↦ ⟨k, (hspec k j₀).mpr (.inr ⟨rfl, rfl⟩)⟩)
      invFun := fun q ↦ if h : D_star.1.Adj q.1 j₀ then .inl ⟨q.1, h⟩ else .inr ()
      left_inv := fun s ↦ by rcases s with p | ⟨⟩; · simp [p.2]
                             · dsimp; exact dite_eq_right_iff.mpr fun h ↦ absurd h hnadj
      right_inv := fun q ↦ by
        rcases (hspec q.1 j₀).mp q.2 with h | ⟨hqk, _⟩
        · simp [h]
        · dsimp; rw [dite_eq_right_iff.mpr fun h ↦ absurd (hqk ▸ h) hnadj]
          exact Subtype.ext hqk.symm }
  let A_n := semPosteriorPrecisionBlock D_star σ σw xs j₀
  let B_n : Matrix (D_star.ParentIdx j₀) Unit ℝ := Matrix.of fun p _ ↦ d_vec p
  let C_n : Matrix Unit (D_star.ParentIdx j₀) ℝ := Matrix.of fun _ p ↦ d_vec p
  let D_n : Matrix Unit Unit ℝ :=
    Matrix.of fun _ _ ↦ (σw ^ 2)⁻¹ + (σ ^ 2)⁻¹ * ∑ i : Fin n, xs i k ^ 2
  have hblock : (semPosteriorPrecisionBlock D_plus σ σw xs j₀).reindex e.symm e.symm =
      Matrix.fromBlocks A_n B_n C_n D_n := by
    ext s t; rcases s with p | ⟨⟩ <;> rcases t with q | ⟨⟩
    · simp [Matrix.reindex_apply, semPosteriorPrecisionBlock_def, A_n, e, Matrix.sum_apply,
        Matrix.vecMulVec_apply, CausalDAG.parentVec_apply, Matrix.one_apply, Subtype.ext_iff]
    · simp [Matrix.reindex_apply, semPosteriorPrecisionBlock_def, B_n, d_vec, e, Matrix.sum_apply,
        Matrix.vecMulVec_apply, CausalDAG.parentVec_apply,
        show (p.1 : Fin d) ≠ k from fun h ↦ hnadj (h ▸ p.2)]
    · simp [Matrix.reindex_apply, semPosteriorPrecisionBlock_def, C_n, d_vec, e, Matrix.sum_apply,
        Matrix.vecMulVec_apply, CausalDAG.parentVec_apply,
        show k ≠ (q.1 : Fin d) from fun h ↦ hnadj (h ▸ q.2), mul_comm]
    · simp [Matrix.reindex_apply, semPosteriorPrecisionBlock_def, D_n, e, Matrix.sum_apply,
        Matrix.vecMulVec_apply, CausalDAG.parentVec_apply, sq]
  have hA_pos : A_n.PosDef := posDef_semPosteriorPrecisionBlock D_star σ hσw xs j₀
  let _ : Invertible A_n := A_n.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr hA_pos.det_pos.ne')
  have hschur : D_n - C_n * ⅟A_n * B_n = Matrix.of fun _ _ ↦ a_n := by
    ext ⟨⟩ ⟨⟩; have hinv_eq : ⅟A_n = semPosteriorSigmaBlock D_star σ σw xs j₀ := by
      rw [Matrix.invOf_eq_nonsing_inv, semPosteriorSigmaBlock_def]
    have hCAB : (C_n * ⅟A_n * B_n) () () = ∑ p : D_star.ParentIdx j₀, ∑ q : D_star.ParentIdx j₀,
        d_vec.ofLp p * semPosteriorSigmaBlock D_star σ σw xs j₀ p q * d_vec.ofLp q := by
      rw [Matrix.mul_apply]; simp_rw [Matrix.mul_apply, hinv_eq, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by simp [C_n, B_n]
    simp only [Matrix.sub_apply, D_n, Matrix.of_apply, a_n, hCAB, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial]
    simp_rw [toEuclideanLin_apply]; simp only [Finset.sum_mul]
    congr 1; exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  have hdet_P : (semPosteriorPrecisionBlock D_plus σ σw xs j₀).det = A_n.det * a_n := by
    rw [← Matrix.det_reindex_self e.symm (semPosteriorPrecisionBlock D_plus σ σw xs j₀),
      hblock, Matrix.det_fromBlocks₁₁, hschur]; simp [Matrix.det_unique]
  have ha_pos : 0 < a_n := pos_of_mul_pos_right
    (hdet_P ▸ (posDef_semPosteriorPrecisionBlock D_plus σ hσw xs j₀).det_pos) hA_pos.det_pos.le
  have hdet_S_plus : (semPosteriorSigmaBlock D_plus σ σw xs j₀).det =
      (semPosteriorSigmaBlock D_star σ σw xs j₀).det * a_n⁻¹ := by
    simp only [semPosteriorSigmaBlock_def, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
      hdet_P, mul_inv]; dsimp only [A_n]
  have hS_star_pos := (posDef_semPosteriorSigmaBlock D_star σ hσw xs j₀).det_pos
  refine ⟨ha_pos, ?_⟩
  rw [hdet_S_plus, Real.log_mul hS_star_pos.ne' (inv_ne_zero ha_pos.ne'), Real.log_inv]; ring

/-- **Lemma 5**: when `D_star` is non-maximal, there exist a
single-edge acyclic supergraph `D_plus` (adding parent `k` to `j₀`), a limit constant `c₀` with
`exp c₀ = σ / (σw √addParentResidualVar) > 0`, and nonnegative `δ n ω ≥ 0` such that
`log (π(D_plus | X^n) / π(D_star | X^n)) + (log n) / 2 - δ n ω → c₀` almost surely. -/
theorem log_posterior_ratio_non_maximal_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D_star : CausalDAG d} {w_star : ∀ j, D_star.ParentIdx j → ℝ}
    (hnmax : ¬ D_star.IsMaximal) {σ σw : ℝ} (hσ : 0 < σ) (hσw : 0 < σw)
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (semLaw (D_star.semMatrix w_star) σ) P) :
    ∃ (j₀ k : Fin d) (D_plus : CausalDAG d) (c₀ : ℝ) (δ : ℕ → Ω → ℝ),
      k ≠ j₀ ∧ ¬ D_star.1.Adj k j₀ ∧
      D_star ≤ D_plus ∧ D_star ≠ D_plus ∧ D_plus.edgeCount = D_star.edgeCount + 1 ∧
      Real.exp c₀ =
        σ / (σw * Real.sqrt (addParentResidualVar D_star (D_star.semMatrix w_star) σ j₀ k)) ∧
      (∀ n ω, 0 ≤ δ n ω) ∧
      ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ Real.log (semPosterior D_plus σ σw (fun i : Fin n ↦ X i ω) /
          semPosterior D_star σ σw (fun i : Fin n ↦ X i ω)) +
          Real.log (n : ℝ) / 2 - δ n ω) atTop (𝓝 c₀) := by
  let A_star := D_star.semMatrix w_star
  have hA_star : ∀ j i, A_star j i ≠ 0 → D_star.1.Adj i j :=
    fun _ _ h ↦ D_star.semMatrix_supported w_star h
  have hS_pos := posDef_semCov hA_star hσ
  obtain ⟨k, j₀, D_plus, hkj, hnadj, hspec, hle, hne, hcnt⟩ :=
    CausalDAG.exists_addEdge_of_not_isMaximal hnmax
  let r_var : ℝ := addParentResidualVar D_star A_star σ j₀ k
  have hr_pos : 0 < r_var := addParentResidualVar_pos hA_star hσ hnadj
  let κ : ℝ := σ / (σw * Real.sqrt r_var); have hκ_pos : 0 < κ := by positivity
  let c₀ : ℝ := Real.log κ; let δ : ℕ → Ω → ℝ := fun n ω ↦ (1 / 2 : ℝ) *
    (semPosteriorTBlock D_plus σ σw (fun i : Fin n ↦ X i ω) j₀ -
      semPosteriorTBlock D_star σ σw (fun i : Fin n ↦ X i ω) j₀)
  refine ⟨j₀, k, D_plus, c₀, δ, hkj, hnadj, hle, hne, hcnt, Real.exp_log hκ_pos, ?_, ?_⟩
  · intro n ω; dsimp only [δ]
    linarith [semPosteriorTBlock_mono_of_le (σ := σ) hle hσw (fun i : Fin n ↦ X i ω) j₀]
  · have hae_cov : ∀ᵐ ω ∂P, ∀ a b : Fin d,
        Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω a * X i ω b)
          atTop (𝓝 (semCov A_star σ a b)) := by
      rw [eventually_all]; intro a; rw [eventually_all]; intro b
      exact hind.ae_tendsto_inv_mul_sum_mul_multivariateGaussian hX hS_pos.posSemidef a b
    filter_upwards [hae_cov,
      tendsto_nsmul_semPosteriorSigmaBlock_ae hA_star hσ hσw hind hX D_star j₀] with ω hω_cov hω_sig
    let S_star (n : ℕ) := semPosteriorSigmaBlock D_star σ σw (fun i : Fin n ↦ X i ω) j₀
    let k_vec : EuclideanSpace ℝ (D_star.ParentIdx j₀) :=
      WithLp.toLp 2 fun p ↦ semCov A_star σ k p.1
    let d_n : ℕ → EuclideanSpace ℝ (D_star.ParentIdx j₀) := fun n ↦
      WithLp.toLp 2 fun p ↦ (σ ^ 2)⁻¹ * ∑ i : Fin n, X i ω p.1 * X i ω k
    let a_n : ℕ → ℝ := fun n ↦ (σw ^ 2)⁻¹ + (σ ^ 2)⁻¹ * ∑ i : Fin n, X i ω k ^ 2 -
      ⟪d_n n, (S_star n).toEuclideanLin (d_n n)⟫
    have hd_coord : ∀ p : D_star.ParentIdx j₀, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * (d_n n).ofLp p)
        atTop (𝓝 ((σ ^ 2)⁻¹ * k_vec.ofLp p)) := fun p ↦ by
      have hk_symm : k_vec.ofLp p = semCov A_star σ p.1 k := by
        simpa [k_vec] using (congrFun (congrFun hS_pos.isHermitian.eq k) p.1).symm
      rw [hk_symm]; refine ((hω_cov p.1 k).const_mul (σ ^ 2)⁻¹).congr fun n ↦ ?_
      change (σ ^ 2)⁻¹ * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω p.1 * X i ω k) =
        (n : ℝ)⁻¹ * ((σ ^ 2)⁻¹ * ∑ i : Fin n, X i ω p.1 * X i ω k)
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ X i ω p.1 * X i ω k) n]; ring
    have hquad_lim : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ⟪d_n n, (S_star n).toEuclideanLin (d_n n)⟫)
        atTop (𝓝 (⟪(σ ^ 2)⁻¹ • k_vec,
          (limitSigmaBlock D_star A_star σ j₀).toEuclideanLin ((σ ^ 2)⁻¹ • k_vec)⟫)) := by
      have hsum_tendsto := tendsto_finset_sum Finset.univ fun p _ ↦
        tendsto_finset_sum Finset.univ fun q _ ↦
          ((hd_coord p).mul ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hω_sig) p)) q)).mul
            (hd_coord q)
      rw [show (∑ p : D_star.ParentIdx j₀, ∑ q : D_star.ParentIdx j₀,
          ((σ ^ 2)⁻¹ * k_vec.ofLp p) * (limitSigmaBlock D_star A_star σ j₀ p q) *
            ((σ ^ 2)⁻¹ * k_vec.ofLp q)) = ⟪(σ ^ 2)⁻¹ • k_vec,
          (limitSigmaBlock D_star A_star σ j₀).toEuclideanLin ((σ ^ 2)⁻¹ • k_vec)⟫ by
        rw [inner_toEuclideanLin]; simp only [PiLp.smul_apply, smul_eq_mul]] at hsum_tendsto
      refine hsum_tendsto.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      rw [inner_toEuclideanLin]; simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      dsimp only [S_star]; field_simp [hn_pos.ne']
    have hquad_val : ⟪(σ ^ 2)⁻¹ • k_vec,
        (limitSigmaBlock D_star A_star σ j₀).toEuclideanLin ((σ ^ 2)⁻¹ • k_vec)⟫ =
        (σ ^ 2)⁻¹ * ⟪k_vec, (popParentGram D_star A_star σ j₀)⁻¹.toEuclideanLin k_vec⟫ := by
      rw [limitSigmaBlock_def, map_smul, map_smul (Matrix.toLpLin 2 2) (σ ^ 2),
        LinearMap.smul_apply, inner_smul_left, inner_smul_right, inner_smul_right, conj_trivial]
      field_simp [pow_ne_zero 2 hσ.ne']
    have ha_div_lim : Tendsto (fun n : ℕ ↦ a_n n / (n : ℝ)) atTop (𝓝 ((σ ^ 2)⁻¹ * r_var)) := by
      have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * (σw ^ 2)⁻¹) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (σw ^ 2)⁻¹
      have hcomb := (h1.add ((hω_cov k k).const_mul (σ ^ 2)⁻¹)).sub hquad_lim
      rw [zero_add, hquad_val, show (σ ^ 2)⁻¹ * semCov A_star σ k k -
          (σ ^ 2)⁻¹ * ⟪k_vec, (popParentGram D_star A_star σ j₀)⁻¹.toEuclideanLin k_vec⟫ =
          (σ ^ 2)⁻¹ * r_var by dsimp only [r_var, addParentResidualVar, k_vec]; ring] at hcomb
      refine hcomb.congr fun n ↦ ?_
      dsimp only [a_n, S_star]; simp_rw [sq]
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ X i ω k * X i ω k) n]
      simp only [div_eq_inv_mul]; ring
    have hc₀_eq : -(1 / 2 : ℝ) * Real.log ((σ ^ 2)⁻¹ * r_var) - Real.log σw = c₀ := by
      dsimp only [c₀, κ]
      rw [Real.log_div hσ.ne' (by positivity), Real.log_mul hσw.ne' (Real.sqrt_pos.mpr hr_pos).ne',
        Real.log_sqrt hr_pos.le, Real.log_mul (inv_ne_zero (pow_ne_zero 2 hσ.ne')) hr_pos.ne',
        Real.log_inv, Real.log_pow]; push_cast; ring
    rw [← hc₀_eq]
    refine ((((Real.continuousAt_log (by positivity)).tendsto.comp ha_div_lim).const_mul
      (-(1 / 2 : ℝ))).sub_const (Real.log σw)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    let xs : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ X i ω
    obtain ⟨ha_pos, hdet_j0⟩ := singleEdge_schur_det_ratio hnadj hspec hσw xs
    rw [log_semPosterior_div_eq D_plus D_star hσ hσw xs,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
    have hrest : ∑ j ∈ Finset.univ.erase j₀, ((1 / 2 : ℝ) * (semPosteriorTBlock D_plus σ σw xs j -
            semPosteriorTBlock D_star σ σw xs j) +
          (1 / 2 : ℝ) * (Real.log (semPosteriorSigmaBlock D_plus σ σw xs j).det -
            Real.log (semPosteriorSigmaBlock D_star σ σw xs j).det)) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        obtain ⟨hd, ht⟩ := singleEdge_other_node_blocks_eq hspec hσw xs (Finset.mem_erase.mp hj).1
        rw [hd, ht]; ring
    dsimp only [Function.comp_apply]
    rw [hrest, add_zero, hdet_j0, hcnt, Nat.cast_add, Nat.cast_one,
      Real.log_div ha_pos.ne' hn_pos.ne']
    dsimp only [δ, a_n, d_n, S_star, xs]; ring
end SingleEdgeSupergraph

end

end Papers.arxiv_2507_16529
