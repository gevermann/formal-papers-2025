module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Tony Cai, Abhinav Chakraborty, Yichen
   Wang, "Optimal Differentially Private Ranking from Pairwise Comparisons", arXiv:2507.09388v1,
   https://arxiv.org/abs/2507.09388v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.MatrixChernoff
public import Papers.arxiv_2507_09388.Concentration
public import Papers.arxiv_2507_09388.EdgeHessian
public import Papers.arxiv_2507_09388.Likelihood

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Individual-DP Likelihood Hessian Spectrum and Matrix Chernoff Concentration

Deterministic upper and lower Hessian bounds for `indivNegLogLik` and Matrix Chernoff
concentration of the unweighted multigraph Laplacian spectral gap (Lemma 7.4, `lem:spectrum`)
for *Optimal Differentially Private Ranking from Pairwise Comparisons* (`arXiv:2507.09388v1`).

## Main declarations

- `Papers.arxiv_2507_09388.indivNegLogLik_hessian_upper_of_indivDegreeEvent`
- `Papers.arxiv_2507_09388.IndivHessianEvent`, `indivHessianEvent_iff`
- `Papers.arxiv_2507_09388.indivNegLogLik_hessian_lower_of_indivHessianEvent`
- `Papers.arxiv_2507_09388.indivHessian_concentration`, `indivSpectrum_concentration`,
  `indivNegLogLik_hessian_spectrum_concentration`

## Source correspondence

From `arXiv:2507.09388v1`:
- `7_Proofs_Individual_Privacy.tex`, Lemma `\label{lem:spectrum}`.
-/

public section

open MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2507_09388

/-! ### 1. Deterministic Hessian Bounds and `IndivHessianEvent` -/

private lemma inner_toEuclideanLin_vecMulVec_self {n : ℕ} (w u : EuclideanSpace ℝ (Fin n)) :
    inner ℝ u (Matrix.toEuclideanLin (Matrix.vecMulVec (WithLp.ofLp w) (WithLp.ofLp w)) u) =
      (inner ℝ w u) ^ 2 := by
  change inner ℝ u (Matrix.toLpLin 2 2
    (Matrix.vecMulVec (WithLp.ofLp w) (WithLp.ofLp w)) u) = (inner ℝ w u) ^ 2
  rw [Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  change (Matrix.vecMulVec (WithLp.ofLp w) (WithLp.ofLp w) *ᵥ WithLp.ofLp u) ⬝ᵥ
    WithLp.ofLp u = (inner ℝ w u) ^ 2
  rw [dotProduct_comm]
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply]
  calc ∑ i : Fin n, WithLp.ofLp u i * ∑ j : Fin n, WithLp.ofLp w i * WithLp.ofLp w j *
        WithLp.ofLp u j
      = ∑ i : Fin n, (WithLp.ofLp w i * WithLp.ofLp u i) *
          ∑ j : Fin n, WithLp.ofLp w j * WithLp.ofLp u j :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.mul_sum]; conv_rhs => rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = (∑ i : Fin n, WithLp.ofLp w i * WithLp.ofLp u i) ^ 2 := by
        rw [← Finset.sum_mul, sq]
    _ = (inner ℝ w u) ^ 2 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl

private lemma inner_toEuclideanLin_hessian_indivNegLogLik {n m L : ℕ} {F : ℝ → ℝ}
    {κ₁ κ₂ : ℝ} (hF : IsRegularLink F κ₁ κ₂) (D : IndivDataset n m L)
    (v u : EuclideanSpace ℝ (Fin n)) :
    inner ℝ u (Matrix.toEuclideanLin
      (TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin n) ℝ) (indivNegLogLik F D) v) u) =
      ∑ k : Fin m, ∑ l : Fin L,
        deriv (deriv (pairLoss F (D k l).2)) (v (D k l).1.fst - v (D k l).1.snd) *
          (u (D k l).1.fst - u (D k l).1.snd) ^ 2 := by
  rw [hessianMatrix_indivNegLogLik hF D v, map_sum, LinearMap.sum_apply, inner_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_sum, LinearMap.sum_apply, inner_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_smul, LinearMap.smul_apply, real_inner_smul_right,
    inner_toEuclideanLin_vecMulVec_self, inner_pairDiffVec]

private lemma sum_indiv_sq_pair_eq_sum_deg_sq {n m L : ℕ} (D : IndivDataset n m L)
    (u : EuclideanSpace ℝ (Fin n)) :
    ∑ k : Fin m, ∑ l : Fin L, (u (D k l).1.fst ^ 2 + u (D k l).1.snd ^ 2) =
      ∑ i : Fin n, indivDegree D i * u i ^ 2 := by
  have hind : ∀ (k : Fin m) (l : Fin L),
      u (D k l).1.fst ^ 2 + u (D k l).1.snd ^ 2 =
      ∑ i : Fin n, (if (D k l).1.fst = i ∨ (D k l).1.snd = i then (1 : ℝ) else 0) *
        u i ^ 2 := fun k l ↦ by
    have hsplit : ∀ i : Fin n,
        (if (D k l).1.fst = i ∨ (D k l).1.snd = i then (1 : ℝ) else 0) * u i ^ 2 =
        (if (D k l).1.fst = i then u i ^ 2 else 0) +
          (if (D k l).1.snd = i then u i ^ 2 else 0) := fun i ↦ by
      rcases eq_or_ne (D k l).1.fst i with h1 | h1 <;>
        rcases eq_or_ne (D k l).1.snd i with h2 | h2
      · exact absurd (h1.trans h2.symm) (D k l).1.ne
      all_goals simp only [Pair.fst_def, Pair.snd_def] at h1 h2; simp [h1, h2]
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp_rw [hind]
  calc ∑ k : Fin m, ∑ l : Fin L, ∑ i : Fin n,
        (if (D k l).1.fst = i ∨ (D k l).1.snd = i then (1 : ℝ) else 0) * u i ^ 2
      = ∑ k : Fin m, ∑ i : Fin n, ∑ l : Fin L,
          (if (D k l).1.fst = i ∨ (D k l).1.snd = i then (1 : ℝ) else 0) * u i ^ 2 :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ i : Fin n, ∑ k : Fin m, ∑ l : Fin L,
          (if (D k l).1.fst = i ∨ (D k l).1.snd = i then (1 : ℝ) else 0) * u i ^ 2 :=
        Finset.sum_comm
    _ = ∑ i : Fin n, indivDegree D i * u i ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by
          simp_rw [← Finset.sum_mul, indivDegree_def]

/-- Deterministic upper bound on $\nabla^2 \mathcal{L}(v; D)$ under the degree regularity event
$\mathcal{A}_0$ (`IndivDegreeEvent D`), where $S = 2 m L / n$. -/
theorem indivNegLogLik_hessian_upper_of_indivDegreeEvent {n m L : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) {D : IndivDataset n m L} (hdeg : IndivDegreeEvent D)
    (hn : 0 < n) (v u : EuclideanSpace ℝ (Fin n)) :
    inner ℝ u (Matrix.toEuclideanLin
      (TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin n) ℝ) (indivNegLogLik F D) v) u) ≤
      3 * κ₂ * (2 * (m : ℝ) * (L : ℝ) / n) * ‖u‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hκ₂ : 0 < κ₂ := hF.κ₂_pos
  rw [inner_toEuclideanLin_hessian_indivNegLogLik hF D v u]
  have hle1 : ∑ k : Fin m, ∑ l : Fin L,
      deriv (deriv (pairLoss F (D k l).2)) (v (D k l).1.fst - v (D k l).1.snd) *
        (u (D k l).1.fst - u (D k l).1.snd) ^ 2 ≤
      κ₂ * ∑ k : Fin m, ∑ l : Fin L, 2 * (u (D k l).1.fst ^ 2 + u (D k l).1.snd ^ 2) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun l _ ↦ ?_
    have hcurv := (deriv2_pairLoss_bounds hF (D k l).2 (v (D k l).1.fst - v (D k l).1.snd)).2.le
    have h1 := mul_le_mul_of_nonneg_right hcurv (sq_nonneg (u (D k l).1.fst - u (D k l).1.snd))
    have h2 := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (u (D k l).1.fst +
      u (D k l).1.snd)] : (u (D k l).1.fst - u (D k l).1.snd) ^ 2 ≤
      2 * (u (D k l).1.fst ^ 2 + u (D k l).1.snd ^ 2)) hκ₂.le
    exact h1.trans h2
  have hrewrite : κ₂ * ∑ k : Fin m, ∑ l : Fin L, 2 * (u (D k l).1.fst ^ 2 + u (D k l).1.snd ^ 2) =
      2 * κ₂ * ∑ i : Fin n, indivDegree D i * u i ^ 2 := by
    rw [← sum_indiv_sq_pair_eq_sum_deg_sq D u, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  have hdeg_sum : ∑ i : Fin n, indivDegree D i * u i ^ 2 ≤
      ∑ i : Fin n, (3 * (m * L : ℝ) / n) * u i ^ 2 :=
    Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (indivDegreeEvent_iff.mp hdeg i).2 (sq_nonneg (u i))
  have hsum_eq : 2 * κ₂ * ∑ i : Fin n, (3 * (m * L : ℝ) / n) * u i ^ 2 =
      3 * κ₂ * (2 * (m : ℝ) * (L : ℝ) / n) * ‖u‖ ^ 2 := by
    rw [← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq]; field_simp [hn_pos.ne']
  exact hle1.trans ((hrewrite ▸ mul_le_mul_of_nonneg_left hdeg_sum (by positivity)).trans_eq
    hsum_eq)

/-- Unweighted comparison-multigraph Laplacian lower-spectral event
$\lambda_2(L_{\mathcal{G}}) \ge S / 2 = m L / n$ on $\mathbf{1}^\perp$. -/
def IndivHessianEvent {n m L : ℕ} (D : IndivDataset n m L) : Prop :=
  ∀ u : EuclideanSpace ℝ (Fin n), ∑ i : Fin n, u i = 0 →
    ((m : ℝ) * (L : ℝ) / n) * ‖u‖ ^ 2 ≤
      ∑ k : Fin m, ∑ l : Fin L, (u (D k l).1.fst - u (D k l).1.snd) ^ 2

@[simp] lemma indivHessianEvent_iff {n m L : ℕ} {D : IndivDataset n m L} :
    IndivHessianEvent D ↔
      ∀ u : EuclideanSpace ℝ (Fin n), ∑ i : Fin n, u i = 0 →
        ((m : ℝ) * (L : ℝ) / n) * ‖u‖ ^ 2 ≤
          ∑ k : Fin m, ∑ l : Fin L, (u (D k l).1.fst - u (D k l).1.snd) ^ 2 :=
  Iff.rfl

/-- Deterministic lower bound on $\nabla^2 \mathcal{L}(v; D)$ restricted to $\mathbf{1}^\perp$,
holding simultaneously for all `v` with $\|v - \theta^*\|_\infty \le 1$. -/
theorem indivNegLogLik_hessian_lower_of_indivHessianEvent {n m L : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) {θs : EuclideanSpace ℝ (Fin n)} (hθs : θs ∈ ParamBall n)
    {D : IndivDataset n m L} (hhess : IndivHessianEvent D) {v : EuclideanSpace ℝ (Fin n)}
    (hv : ‖WithLp.ofLp (v - θs)‖ ≤ 1) {u : EuclideanSpace ℝ (Fin n)}
    (hu : ∑ i : Fin n, u i = 0) :
    (2 * (m : ℝ) * (L : ℝ) / n) / (2 * κ₂) * ‖u‖ ^ 2 ≤
      inner ℝ u (Matrix.toEuclideanLin
        (TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin n) ℝ)
          (indivNegLogLik F D) v) u) := by
  rw [inner_toEuclideanLin_hessian_indivNegLogLik hF D v u]
  have hθs_bd : ∀ i : Fin n, |θs i| ≤ 1 := ((mem_paramBall_iff).mp hθs).1
  have hv_bd : ∀ i : Fin n, |v i| ≤ 2 := fun i ↦ by
    have hdiff : |v i - θs i| ≤ 1 := by
      simpa only [Real.norm_eq_abs, PiLp.sub_apply] using
        (norm_le_pi_norm (WithLp.ofLp (v - θs)) i).trans hv
    have htri : |v i| ≤ |v i - θs i| + |θs i| := by
      simpa only [sub_add_cancel] using abs_add_le (v i - θs i) (θs i)
    linarith [hθs_bd i]
  have hcurv : ∀ (k : Fin m) (l : Fin L), 1 / κ₂ ≤
      deriv (deriv (pairLoss F (D k l).2)) (v (D k l).1.fst - v (D k l).1.snd) := fun k l ↦ by
    have hpair : |v (D k l).1.fst - v (D k l).1.snd| ≤ 4 :=
      (abs_sub _ _).trans (by linarith [hv_bd (D k l).1.fst, hv_bd (D k l).1.snd])
    exact (inv_lt_deriv2_pairLoss hF (D k l).2 hpair).le
  have hsum_le : (1 / κ₂) * ∑ k : Fin m, ∑ l : Fin L,
      (u (D k l).1.fst - u (D k l).1.snd) ^ 2 ≤
      ∑ k : Fin m, ∑ l : Fin L,
        deriv (deriv (pairLoss F (D k l).2)) (v (D k l).1.fst - v (D k l).1.snd) *
          (u (D k l).1.fst - u (D k l).1.snd) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun l _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (hcurv k l) (sq_nonneg _)
  have hlow := mul_le_mul_of_nonneg_left (hhess u hu) (div_nonneg zero_le_one hF.κ₂_pos.le)
  exact ((by ring : (1 / κ₂) * (((m : ℝ) * (L : ℝ) / n) * ‖u‖ ^ 2) =
    (2 * (m : ℝ) * (L : ℝ) / n) / (2 * κ₂) * ‖u‖ ^ 2) ▸ hlow).trans hsum_le

/-! ### 2. Matrix Chernoff Concentration for `IndivHessianEvent` (Lemma 7.4) -/

private lemma integral_indivSingleLaw_matrix {n : ℕ} {d : Type*} [Fintype d] [DecidableEq d]
    {ρ : Fin n → Fin n → ℝ} (hρ : IsPairwiseProbMatrix ρ)
    (A : Pair n → Matrix d d ℝ) :
    ∫ c : Pair n × Bool, A c.1 ∂(indivSingleLaw ρ) =
      (Fintype.card (Pair n) : ℝ)⁻¹ • ∑ e : Pair n, A e := by
  let q : ℝ := (Fintype.card (Pair n) : ℝ)⁻¹
  have hq : 0 ≤ q := inv_nonneg.mpr (Nat.cast_nonneg _)
  have isFin := fun (w : ℝ) (x : Pair n × Bool) ↦
    (⟨by simp [Measure.dirac_apply' _ MeasurableSet.univ, ENNReal.ofReal_lt_top]⟩ :
      IsFiniteMeasure (ENNReal.ofReal w • Measure.dirac x))
  let ν : Pair n → Measure (Pair n × Bool) := fun e ↦
    ENNReal.ofReal (q * ρ e.fst e.snd) • Measure.dirac (e, true) +
    ENNReal.ofReal (q * (1 - ρ e.fst e.snd)) • Measure.dirac (e, false)
  have hterm : ∀ e : Pair n, IsFiniteMeasure (ν e) ∧
      ∫ c : Pair n × Bool, A c.1 ∂(ν e) = q • A e := fun e ↦ by
    have _ := isFin (q * ρ e.fst e.snd) (e, true)
    have _ := isFin (q * (1 - ρ e.fst e.snd)) (e, false)
    refine ⟨inferInstance, ?_⟩
    rw [show ν e = _ from rfl, integral_add_measure Integrable.of_finite Integrable.of_finite]
    simp only [integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal (mul_nonneg hq (hρ.nonneg _ _)),
      ENNReal.toReal_ofReal (mul_nonneg hq (sub_nonneg.mpr (hρ.le_one _ _)))]
    rw [← add_smul]
    congr 1; ring
  have hsum : ∀ s : Finset (Pair n),
      IsFiniteMeasure (∑ e ∈ s, ν e) ∧
        ∫ c : Pair n × Bool, A c.1 ∂(∑ e ∈ s, ν e) =
          ∑ e ∈ s, ∫ c : Pair n × Bool, A c.1 ∂(ν e) := by
    intro s; classical induction s using Finset.induction_on with
    | empty => exact ⟨by rw [Finset.sum_empty]; infer_instance, by simp⟩
    | insert a s ha ih =>
      have _ := (hterm a).1; obtain ⟨_, hs⟩ := ih
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact ⟨inferInstance, by
        rw [integral_add_measure Integrable.of_finite Integrable.of_finite, hs]⟩
  rw [indivSingleLaw_def, (hsum Finset.univ).2]
  simp_rw [fun e ↦ (hterm e).2, ← Finset.smul_sum]
  rfl

/-- Unweighted multigraph Laplacian lower-spectral step of **Lemma 7.4** (`lem:spectrum`): when
$88 n \log n \le m L$, the unweighted multigraph Laplacian satisfies
$\lambda_2(L_{\mathcal{G}}) \ge m L / n = S / 2$ with probability at least $1 - n^{-10}$. See
`indivNegLogLik_hessian_spectrum_concentration` for the combined two-sided likelihood Hessian
bound. -/
theorem indivHessian_concentration {n m L : ℕ} {ρ : Fin n → Fin n → ℝ} (hn : 2 ≤ n)
    (hm : 1 ≤ m) (hL : 1 ≤ L) (hmL : 88 * (n : ℝ) * Real.log n ≤ (m * L : ℝ))
    (hρ : IsPairwiseProbMatrix ρ) :
    (indivDataMeasure m L ρ).real { D | ¬ IndivHessianEvent D } ≤ (n : ℝ) ^ (-10 : ℤ) := by
  have _ : Nonempty (Fin (Module.finrank ℝ (onesPerpSubspace n))) :=
    nonempty_finrank_onesPerpSubspace hn
  have _ := isProbabilityMeasure_indivSingleLaw hn hρ
  have _ := isProbabilityMeasure_indivDataMeasure (m := m) (L := L) hn hρ
  let d := Module.finrank ℝ (onesPerpSubspace n)
  let eCurry := MeasurableEquiv.piCurry fun (_ : Fin m) (_ : Fin L) ↦ Pair n × Bool
  let μπ : Measure (((_ : Fin m) × Fin L) → Pair n × Bool) :=
    Measure.pi fun _ : (_ : Fin m) × Fin L ↦ indivSingleLaw ρ
  have hmp : MeasurePreserving eCurry μπ (indivDataMeasure m L ρ) := by
    rw [indivDataMeasure_def]; simp_rw [indivUserLaw_def]
    exact TauCeti.measurePreserving_piCurry fun (_ : Fin m) (_ : Fin L) ↦ indivSingleLaw ρ
  let φ : Pair n × Bool → Matrix (Fin d) (Fin d) ℝ :=
    fun c ↦ Matrix.vecMulVec (pairDiffBasisVec c.1) (pairDiffBasisVec c.1)
  let X : (_ : Fin m) × Fin L →
      (((_ : Fin m) × Fin L) → Pair n × Bool) → Matrix (Fin d) (Fin d) ℝ :=
    fun p ω ↦ φ (ω p)
  have hX_ind : iIndepFun X μπ := iIndepFun_pi fun _ ↦ Measurable.of_discrete.aemeasurable
  have hX_meas : ∀ p, AEMeasurable (X p) μπ := fun p ↦
    ((Measurable.of_discrete (f := φ)).comp (measurable_pi_apply p)).aemeasurable
  have hX_psd : ∀ p ∈ (Finset.univ : Finset ((_ : Fin m) × Fin L)),
      ∀ᵐ ω ∂μπ, (X p ω).PosSemidef := fun p _ ↦
    Filter.Eventually.of_forall fun ω ↦ posSemidef_vecMulVec_pairDiffBasisVec (ω p).1
  have hX_bdd : ∀ p ∈ (Finset.univ : Finset ((_ : Fin m) × Fin L)),
      ∀ᵐ ω ∂μπ, ‖X p ω‖ ≤ (2 : ℝ) := fun p _ ↦
    Filter.Eventually.of_forall fun ω ↦ norm_vecMulVec_pairDiffBasisVec_le hn (ω p).1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn]
  have hX_mean : ∑ p : (_ : Fin m) × Fin L, ∫ ω, X p ω ∂μπ =
      (2 * (m : ℝ) * (L : ℝ) / ((n : ℝ) - 1)) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    have hterm : ∀ p : (_ : Fin m) × Fin L, ∫ ω, X p ω ∂μπ =
        ((Fintype.card (Pair n) : ℝ)⁻¹ * (n : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ) := fun p ↦ by
      change ∫ ω, φ (Function.eval p ω) ∂μπ = _
      rw [← integral_map (measurable_pi_apply p).aemeasurable
          (Measurable.of_discrete (f := φ)).aestronglyMeasurable,
        (measurePreserving_eval (fun _ ↦ indivSingleLaw ρ) p).map_eq,
        integral_indivSingleLaw_matrix hρ
          (fun e ↦ Matrix.vecMulVec (pairDiffBasisVec e) (pairDiffBasisVec e)),
        sum_pair_vecMulVec_pairDiffBasisVec_eq hn, smul_smul]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_sigma, Fintype.card_fin,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, card_pair_real]
    congr 1; push_cast; field_simp [hn_pos.ne', hn1_pos.ne']
  set S : ℝ := 2 * (m : ℝ) * (L : ℝ) / n
  have hS_pos : 0 < S := by positivity
  have hS_le : S ≤ 2 * (m : ℝ) * (L : ℝ) / ((n : ℝ) - 1) :=
    div_le_div_of_nonneg_left (by positivity) hn1_pos (by linarith)
  have hμ_min : S ≤ (∑ p : (_ : Fin m) × Fin L, ∫ ω, X p ω ∂μπ).lambdaMin := by
    rw [hX_mean, Matrix.isSymm_one.lambdaMin_smul (by positivity), Matrix.lambdaMin_one, mul_one]
    exact hS_le
  have hchernoff := Matrix.matrix_chernoff_lambdaMin_le (μ := μπ)
    hX_ind hX_meas hX_psd (by norm_num : (0 : ℝ) < 2) hX_bdd hμ_min
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hsub : eCurry ⁻¹' { D : IndivDataset n m L | ¬ IndivHessianEvent D } ⊆
      { ω : ((_ : Fin m) × Fin L) → Pair n × Bool |
        (∑ p : (_ : Fin m) × Fin L, X p ω).lambdaMin ≤ (1 - 1 / 2) * S } := by
    intro ω hω; simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hω ⊢
    by_contra! hlt; apply hω; intro u hu
    have hquad := le_quadForm_of_smul_one_le_sum_vecMulVec hn Finset.univ
      (fun _ : (_ : Fin m) × Fin L ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one) (fun p ↦ (ω p).1)
      (μ := (m : ℝ) * (L : ℝ) / n) (by
        simp only [one_smul]; dsimp only [X, φ, S] at hlt
        exact (by ring : (m : ℝ) * (L : ℝ) / n = (1 - 1 / 2) * (2 * (m : ℝ) * (L : ℝ) / n)) ▸
          hlt.le) u hu
    simp only [one_mul] at hquad
    refine hquad.trans_eq ?_
    rw [Fintype.sum_sigma]
    rfl
  have hrate : (1 / 8 : ℝ) ≤ Matrix.chernoffLowerRate (1 / 2) := by
    rw [Matrix.chernoffLowerRate_def]
    have hlog2 : Real.log 2 ≤ 3 / 4 := by linarith [Real.log_two_lt_d9]
    rw [show (1 - (1 / 2 : ℝ)) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]; linarith
  have hS_ge : 176 * Real.log n ≤ S := (le_div_iff₀ hn_pos).mpr (by linarith)
  have hexp_le : -(S / 2) * Matrix.chernoffLowerRate (1 / 2) ≤ -((11 : ℝ) * Real.log n) := by
    have h2 := mul_le_mul_of_nonneg_left hrate (by positivity : 0 ≤ S / 2)
    linarith
  have htail : (Fintype.card (Fin d) : ℝ) *
      Real.exp (-(S / 2) * Matrix.chernoffLowerRate (1 / 2)) ≤ (n : ℝ) ^ (-10 : ℤ) := by
    have hmul := mul_le_mul (card_finrank_onesPerpSubspace_le (n := n))
      (Real.exp_le_exp.mpr hexp_le) (Real.exp_pos _).le hn_pos.le
    refine hmul.trans_eq ?_
    rw [show -((11 : ℝ) * Real.log n) = -(((11 : ℕ) : ℝ) * Real.log n) by ring, Real.exp_neg,
      Real.exp_nat_mul, Real.exp_log hn_pos, show (-10 : ℤ) = 1 + (-(11 : ℤ)) by norm_num,
      zpow_add₀ hn_pos.ne', zpow_one, zpow_neg]
    norm_cast
  have hmeas_eq : (indivDataMeasure m L ρ).real { D | ¬ IndivHessianEvent D } =
      μπ.real (eCurry ⁻¹' { D | ¬ IndivHessianEvent D }) := by
    rw [← hmp.map_eq, measureReal_def, eCurry.map_apply, ← measureReal_def]
  rw [hmeas_eq]
  exact (measureReal_mono hsub).trans (hchernoff.trans htail)

/-- Combined individual-DP degree and Laplacian spectral regularity concentration (`A₀` and
`IndivHessianEvent`) with failure probability at most `3 * n ^ (-9)` when
`120 * n * log n ≤ m * L`. -/
theorem indivSpectrum_concentration {n m L : ℕ} {ρ : Fin n → Fin n → ℝ} (hn : 2 ≤ n)
    (hm : 1 ≤ m) (hL : 1 ≤ L) (hmL : 120 * (n : ℝ) * Real.log n ≤ (m * L : ℝ))
    (hρ : IsPairwiseProbMatrix ρ) :
    (indivDataMeasure m L ρ).real { D | ¬ (IndivDegreeEvent D ∧ IndivHessianEvent D) } ≤
      3 * (n : ℝ) ^ (-9 : ℤ) := by
  have _ := isProbabilityMeasure_indivDataMeasure (m := m) (L := L) hn hρ
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_nn : 0 ≤ Real.log n := (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).le
  have hmL88 : 88 * (n : ℝ) * Real.log n ≤ (m * L : ℝ) := by
    nlinarith [mul_nonneg hn_pos.le hlog_nn]
  have hdeg := indivDegree_concentration hn hm hL hmL hρ
  have hhess := indivHessian_concentration hn hm hL hmL88 hρ
  have hhess9 : (n : ℝ) ^ (-10 : ℤ) ≤ (n : ℝ) ^ (-9 : ℤ) := by
    have hpow : (n : ℝ) ^ (9 : ℤ) ≤ (n : ℝ) ^ (10 : ℤ) := by
      norm_cast; exact Nat.pow_le_pow_right (by omega) (by norm_num)
    simpa only [zpow_neg] using inv_anti₀ (by positivity) hpow
  have hsub : { D : IndivDataset n m L | ¬ (IndivDegreeEvent D ∧ IndivHessianEvent D) } ⊆
      { D | ¬ IndivDegreeEvent D } ∪ { D | ¬ IndivHessianEvent D } := fun D hD ↦ by
    simpa only [Set.mem_union, Set.mem_ofPred_eq, not_and_or] using hD
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by linarith))

/-- **Lemma 7.4** (`\label{lem:spectrum}`, `7_Proofs_Individual_Privacy.tex:277-292`): with
probability at least $1 - 3 n^{-10}$ under $120 n \log n \le m L$, simultaneously for all
$v \in \mathbb{R}^n$ with $\|v - \theta^*\|_\infty \le 1$, the negative log-likelihood Hessian
$\nabla^2 \mathcal{L}(v; D)$ satisfies
$\frac{S}{2 \kappa_2} \|u\|_2^2 \le u^\top \nabla^2 \mathcal{L}(v; D) u$ for all
$u \in \mathbf{1}^\perp$ and
$u^\top \nabla^2 \mathcal{L}(v; D) u \le 3 \kappa_2 S \|u\|_2^2$ for all $u \in \mathbb{R}^n$,
where $S = 2 m L / n$. -/
theorem indivNegLogLik_hessian_spectrum_concentration {n m L : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (hn : 2 ≤ n) (hm : 1 ≤ m) (hL : 1 ≤ L)
    (hmL : 120 * (n : ℝ) * Real.log n ≤ (m * L : ℝ))
    {θs : EuclideanSpace ℝ (Fin n)} (hθs : θs ∈ ParamBall n) :
    (indivDataMeasure m L (parametricProbMatrix F θs)).real
      { D | ¬ (∀ v : EuclideanSpace ℝ (Fin n), ‖WithLp.ofLp (v - θs)‖ ≤ 1 →
          (∀ u : EuclideanSpace ℝ (Fin n), ∑ i : Fin n, u i = 0 →
            (2 * (m : ℝ) * (L : ℝ) / n) / (2 * κ₂) * ‖u‖ ^ 2 ≤
              inner ℝ u (Matrix.toEuclideanLin
                (TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin n) ℝ)
                  (indivNegLogLik F D) v) u)) ∧
          (∀ u : EuclideanSpace ℝ (Fin n),
            inner ℝ u (Matrix.toEuclideanLin
              (TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin n) ℝ)
                (indivNegLogLik F D) v) u) ≤
              3 * κ₂ * (2 * (m : ℝ) * (L : ℝ) / n) * ‖u‖ ^ 2)) } ≤
      3 * (n : ℝ) ^ (-10 : ℤ) := by
  have hρ := isPairwiseProbMatrix_parametric hF θs
  have _ := isProbabilityMeasure_indivDataMeasure (m := m) (L := L) hn hρ
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_nn : 0 ≤ Real.log n := (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).le
  have hmL88 : 88 * (n : ℝ) * Real.log n ≤ (m * L : ℝ) := by
    nlinarith [mul_nonneg hn_pos.le hlog_nn]
  have hdeg := indivDegree_concentration_ten hn hm hL hmL hρ
  have hhess := indivHessian_concentration hn hm hL hmL88 hρ
  have hsub : { D : IndivDataset n m L |
        ¬ (∀ v : EuclideanSpace ℝ (Fin n), ‖WithLp.ofLp (v - θs)‖ ≤ 1 →
          (∀ u : EuclideanSpace ℝ (Fin n), ∑ i : Fin n, u i = 0 →
            (2 * (m : ℝ) * (L : ℝ) / n) / (2 * κ₂) * ‖u‖ ^ 2 ≤
              inner ℝ u (Matrix.toEuclideanLin
                (TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin n) ℝ)
                  (indivNegLogLik F D) v) u)) ∧
          (∀ u : EuclideanSpace ℝ (Fin n),
            inner ℝ u (Matrix.toEuclideanLin
              (TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin n) ℝ)
                (indivNegLogLik F D) v) u) ≤
              3 * κ₂ * (2 * (m : ℝ) * (L : ℝ) / n) * ‖u‖ ^ 2)) } ⊆
      { D | ¬ IndivDegreeEvent D } ∪ { D | ¬ IndivHessianEvent D } := fun D hD ↦ by
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
    exact hD fun v hv ↦
      ⟨fun u hu ↦ indivNegLogLik_hessian_lower_of_indivHessianEvent hF hθs hnot.2 hv hu,
        fun u ↦ indivNegLogLik_hessian_upper_of_indivDegreeEvent hF hnot.1 (by omega) v u⟩
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by linarith))

end Papers.arxiv_2507_09388
