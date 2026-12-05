module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Alonso-Gutiérrez, Javier Martín
   Goñi, Joscha Prochno, "Limit theorems for the distance between two random points in
   $l_p^n$-balls", arXiv:2512.24367, https://arxiv.org/abs/2512.24367v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24367.Defs
public import Papers.arxiv_2512_24367.GeneralizedGaussian
public import Papers.arxiv_2512_24367.Preliminaries
public import Papers.arxiv_2512_24367.SchechtmanZinn

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Uniform.Basic
import TauCeti.Probability.StrongLaw

/-!
# Schechtman–Zinn Couplings and SLLN Limits for Distances in $l_p^n$-Balls

Coupling constructions and strong law of large numbers limits supporting Section 4.1 (`CLT for
l_p^n-balls`, lines 818–940) of `20261026_distance.tex` (`arXiv:2512.24367v2`):

1. Canonical infinite-product coordinate space `genGaussianPairSeqMeasure` and deterministic
   reverse-triangle perturbation bound `abs_norm_sub_sub_norm_sub_smul_le`.
2. Strong law of large numbers limits for $p$-generalized Gaussian coordinate sums
   (`ae_tendsto_lpNorm_rpow_fst`, `ae_tendsto_lpNorm_rpow_snd`, `ae_tendsto_l2Norm_snd`,
   `ae_tendsto_lpNorm_ratio`) and unscaled boundary asymptotic equivalence
   `asympEquiv_lpSphere_unscaled`.
3. Joint Schechtman–Zinn boundary coupling `genGaussianPairSeqMeasure_map_vecPair`.
4. Exponential/Taylor remainder bound `abs_exp_neg_div_sub_linear_le`, almost sure radial power
   limits $U^{1/(n+1)}, U'^{1/(n+1)} \to 1$, unscaled solid-ball asymptotic equivalence
   `asympEquiv_lpBall_unscaled`, and Schechtman–Zinn joint solid-ball coupling
   `ballCouplingMeasure_map_ballPair`.

## Main declarations

- `Papers.arxiv_2512_24367.genGaussianPairSeqMeasure`,
  `Papers.arxiv_2512_24367.genGaussianVecFst`,
  `Papers.arxiv_2512_24367.genGaussianVecSnd`.
- `Papers.arxiv_2512_24367.abs_norm_sub_sub_norm_sub_smul_le`,
  `Papers.arxiv_2512_24367.ae_tendsto_lpNorm_rpow_fst`,
  `Papers.arxiv_2512_24367.ae_tendsto_lpNorm_rpow_snd`,
  `Papers.arxiv_2512_24367.ae_tendsto_l2Norm_snd`,
  `Papers.arxiv_2512_24367.ae_tendsto_lpNorm_ratio`,
  `Papers.arxiv_2512_24367.asympEquiv_lpSphere_unscaled`,
  `Papers.arxiv_2512_24367.genGaussianPairSeqMeasure_map_vecPair`.
- `Papers.arxiv_2512_24367.ballCouplingMeasure`,
  `Papers.arxiv_2512_24367.abs_exp_neg_div_sub_linear_le`,
  `Papers.arxiv_2512_24367.ae_tendsto_unif_rpow_inv_fst`,
  `Papers.arxiv_2512_24367.ae_tendsto_unif_rpow_inv_snd`,
  `Papers.arxiv_2512_24367.asympEquiv_lpBall_unscaled`,
  `Papers.arxiv_2512_24367.ballCouplingMeasure_map_ballPair`.

## Source correspondence

- `20261026_distance.tex` (`arXiv:2512.24367v2`):
  - Section 4.1 (lines 818–940): `genGaussianPairSeqMeasure`, `genGaussianVecFst`,
    `genGaussianVecSnd`, `abs_norm_sub_sub_norm_sub_smul_le`, `ae_tendsto_lpNorm_rpow_fst`,
    `ae_tendsto_lpNorm_rpow_snd`, `ae_tendsto_l2Norm_snd`, `ae_tendsto_lpNorm_ratio`,
    `asympEquiv_lpSphere_unscaled`, `genGaussianPairSeqMeasure_map_vecPair`,
    `ballCouplingMeasure`, `abs_exp_neg_div_sub_linear_le`, `ae_tendsto_unif_rpow_inv_fst`,
    `ae_tendsto_unif_rpow_inv_snd`, `asympEquiv_lpBall_unscaled`,
    `ballCouplingMeasure_map_ballPair`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology WithLp
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace

namespace Papers.arxiv_2512_24367

/-! ### 1. Canonical Pair Sequence Space and Deterministic Perturbation Bound -/

/-- Canonical probability measure on `ℕ → ℝ × ℝ` with i.i.d. coordinate pairs $(g_i, g_i')$
distributed according to `genGaussianMeasure p`. -/
def genGaussianPairSeqMeasure (p : ℝ) : Measure (ℕ → ℝ × ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ (genGaussianMeasure p).prod (genGaussianMeasure p))

/-- Definitional expansion of `genGaussianPairSeqMeasure`. -/
theorem genGaussianPairSeqMeasure_def (p : ℝ) :
    genGaussianPairSeqMeasure p =
      Measure.infinitePi (fun _ : ℕ ↦ (genGaussianMeasure p).prod (genGaussianMeasure p)) := by
  unfold genGaussianPairSeqMeasure; rfl

/-- `genGaussianPairSeqMeasure p` is a probability measure for $1 \le p$. -/
theorem isProbabilityMeasure_genGaussianPairSeqMeasure {p : ℝ} (hp : 1 ≤ p) :
    IsProbabilityMeasure (genGaussianPairSeqMeasure p) := by
  have : IsProbabilityMeasure (genGaussianMeasure p) :=
    isProbabilityMeasure_genGaussianMeasure hp
  rw [genGaussianPairSeqMeasure_def]
  infer_instance

/-- First $p$-generalized Gaussian vector $G^{(n+1)} = (g_0, \dots, g_n) \in \mathbb{R}^{n+1}$
extracted from an i.i.d. coordinate pair sequence. -/
def genGaussianVecFst (n : ℕ) (ω : ℕ → ℝ × ℝ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (fun i : Fin (n + 1) ↦ (ω i.1).1)

/-- Definitional expansion of `genGaussianVecFst`. -/
theorem genGaussianVecFst_def (n : ℕ) (ω : ℕ → ℝ × ℝ) :
    genGaussianVecFst n ω = WithLp.toLp 2 (fun i : Fin (n + 1) ↦ (ω i.1).1) := by
  unfold genGaussianVecFst; rfl

/-- Second $p$-generalized Gaussian vector $G'^{(n+1)} = (g'_0, \dots, g'_n) \in \mathbb{R}^{n+1}$
extracted from an i.i.d. coordinate pair sequence. -/
def genGaussianVecSnd (n : ℕ) (ω : ℕ → ℝ × ℝ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (fun i : Fin (n + 1) ↦ (ω i.1).2)

/-- Definitional expansion of `genGaussianVecSnd`. -/
theorem genGaussianVecSnd_def (n : ℕ) (ω : ℕ → ℝ × ℝ) :
    genGaussianVecSnd n ω = WithLp.toLp 2 (fun i : Fin (n + 1) ↦ (ω i.1).2) := by
  unfold genGaussianVecSnd; rfl

private lemma measurable_genGaussianVecFst (n : ℕ) : Measurable (genGaussianVecFst n) :=
  (WithLp.measurable_toLp 2 (Fin (n + 1) → ℝ)).comp
    (Measurable.of_eval fun i ↦ measurable_fst.comp (measurable_pi_apply i.1))

private lemma measurable_genGaussianVecSnd (n : ℕ) : Measurable (genGaussianVecSnd n) :=
  (WithLp.measurable_toLp 2 (Fin (n + 1) → ℝ)).comp
    (Measurable.of_eval fun i ↦ measurable_snd.comp (measurable_pi_apply i.1))

/-- Deterministic reverse-triangle perturbation inequality
$\bigl|\|G - G'\|_2 - \|G - a G'\|_2\bigr| \le |1 - a|\,\|G'\|_2$ (`20261026_distance.tex`,
Section 4.1). -/
theorem abs_norm_sub_sub_norm_sub_smul_le {n : ℕ} (a : ℝ)
    (G G' : EuclideanSpace ℝ (Fin (n + 1))) :
    |‖G - G'‖ - ‖G - a • G'‖| ≤ |1 - a| * ‖G'‖ := by
  have hdiff : (G - G') - (G - a • G') = (a - 1) • G' := by
    rw [sub_smul, one_smul]; abel
  calc
    |‖G - G'‖ - ‖G - a • G'‖| ≤ ‖(G - G') - (G - a • G')‖ := abs_norm_sub_norm_le _ _
    _ = ‖(a - 1) • G'‖ := by rw [hdiff]
    _ = |a - 1| * ‖G'‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ = |1 - a| * ‖G'‖ := by rw [abs_sub_comm]

/-! ### 2. SLLN Limits and Boundary Asymptotic Equivalence -/

private lemma integral_prod_of_mul {p : ℝ} (hp : 1 ≤ p) (f g : ℝ → ℝ) :
    ∫ q : ℝ × ℝ, f q.1 * g q.2 ∂((genGaussianMeasure p).prod (genGaussianMeasure p)) =
      (∫ x : ℝ, f x ∂genGaussianMeasure p) * (∫ y : ℝ, g y ∂genGaussianMeasure p) := by
  have : IsProbabilityMeasure (genGaussianMeasure p) :=
    isProbabilityMeasure_genGaussianMeasure hp
  exact integral_prod_mul f g

private lemma integral_abs_rpow_fst_pair {p : ℝ} (hp : 1 ≤ p) {α : ℝ} (hα : 0 ≤ α) :
    ∫ q : ℝ × ℝ, |q.1| ^ α ∂((genGaussianMeasure p).prod (genGaussianMeasure p)) =
      p ^ (α / p) * momentRatio p α := by
  have : IsProbabilityMeasure (genGaussianMeasure p) :=
    isProbabilityMeasure_genGaussianMeasure hp
  simpa [integral_const, probReal_univ, one_smul, integral_abs_rpow_genGaussian hp hα] using
    integral_prod_of_mul hp (fun x : ℝ ↦ |x| ^ α) (fun _ : ℝ ↦ (1 : ℝ))

private lemma integral_abs_rpow_snd_pair {p : ℝ} (hp : 1 ≤ p) {α : ℝ} (hα : 0 ≤ α) :
    ∫ q : ℝ × ℝ, |q.2| ^ α ∂((genGaussianMeasure p).prod (genGaussianMeasure p)) =
      p ^ (α / p) * momentRatio p α := by
  have : IsProbabilityMeasure (genGaussianMeasure p) :=
    isProbabilityMeasure_genGaussianMeasure hp
  simpa [integral_const, probReal_univ, one_smul, integral_abs_rpow_genGaussian hp hα] using
    integral_prod_of_mul hp (fun _ : ℝ ↦ (1 : ℝ)) (fun y : ℝ ↦ |y| ^ α)

private lemma integrable_abs_rpow_fst_pair {p : ℝ} (hp : 1 ≤ p) {α : ℝ} (hα : 0 ≤ α) :
    Integrable (fun q : ℝ × ℝ ↦ |q.1| ^ α)
      ((genGaussianMeasure p).prod (genGaussianMeasure p)) := by
  have : IsProbabilityMeasure (genGaussianMeasure p) :=
    isProbabilityMeasure_genGaussianMeasure hp
  exact (integrable_abs_rpow_genGaussian hp hα).comp_fst (ν := genGaussianMeasure p)

private lemma integrable_abs_rpow_snd_pair {p : ℝ} (hp : 1 ≤ p) {α : ℝ} (hα : 0 ≤ α) :
    Integrable (fun q : ℝ × ℝ ↦ |q.2| ^ α)
      ((genGaussianMeasure p).prod (genGaussianMeasure p)) := by
  have : IsProbabilityMeasure (genGaussianMeasure p) :=
    isProbabilityMeasure_genGaussianMeasure hp
  exact (integrable_abs_rpow_genGaussian hp hα).comp_snd (μ := genGaussianMeasure p)

private lemma ae_tendsto_slln_rpow {p r m : ℝ} (hp : 1 ≤ p) (hm_pos : 0 < m)
    {f : ℝ × ℝ → ℝ} (hf_int : Integrable f ((genGaussianMeasure p).prod (genGaussianMeasure p)))
    (hf_mean : ∫ q : ℝ × ℝ, f q ∂((genGaussianMeasure p).prod (genGaussianMeasure p)) = m) :
    ∀ᵐ ω ∂genGaussianPairSeqMeasure p,
      Tendsto (fun n : ℕ ↦
        (((n + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), f (ω i)) ^ r))
        atTop (nhds (m ^ r)) := by
  have : IsProbabilityMeasure (genGaussianMeasure p) :=
    isProbabilityMeasure_genGaussianMeasure hp
  have hslln := TauCeti.Probability.strong_law_ae_infinitePi
    ((genGaussianMeasure p).prod (genGaussianMeasure p)) hf_int
  rw [hf_mean] at hslln
  filter_upwards [hslln] with ω hω
  exact ((hω.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
    simp [smul_eq_mul]).rpow_const (Or.inl hm_pos.ne')

/-- Strong law limit $\bigl(\frac{1}{n+1} \sum_{i=0}^n |g_i|^p\bigr)^{1/p} \to 1$ almost surely
under `genGaussianPairSeqMeasure p` for $1 \le p$. -/
theorem ae_tendsto_lpNorm_rpow_fst {p : ℝ} (hp : 1 ≤ p) :
    ∀ᵐ ω ∂genGaussianPairSeqMeasure p,
      Tendsto (fun n : ℕ ↦
        (((n + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), |(ω i).1| ^ p) ^ (1 / p)))
        atTop (nhds 1) := by
  have hp0 : 0 < p := by linarith
  have hmean :
      ∫ q : ℝ × ℝ, |q.1| ^ p ∂((genGaussianMeasure p).prod (genGaussianMeasure p)) = 1 := by
    rw [integral_abs_rpow_fst_pair hp hp0.le, momentRatio_self hp, div_self hp0.ne',
      Real.rpow_one, mul_one_div_cancel hp0.ne']
  simpa only [Real.one_rpow] using
    ae_tendsto_slln_rpow (r := 1 / p) hp zero_lt_one (integrable_abs_rpow_fst_pair hp hp0.le) hmean

/-- Strong law limit $\bigl(\frac{1}{n+1} \sum_{i=0}^n |g'_i|^p\bigr)^{1/p} \to 1$ almost surely
under `genGaussianPairSeqMeasure p` for $1 \le p$. -/
theorem ae_tendsto_lpNorm_rpow_snd {p : ℝ} (hp : 1 ≤ p) :
    ∀ᵐ ω ∂genGaussianPairSeqMeasure p,
      Tendsto (fun n : ℕ ↦
        (((n + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), |(ω i).2| ^ p) ^ (1 / p)))
        atTop (nhds 1) := by
  have hp0 : 0 < p := by linarith
  have hmean :
      ∫ q : ℝ × ℝ, |q.2| ^ p ∂((genGaussianMeasure p).prod (genGaussianMeasure p)) = 1 := by
    rw [integral_abs_rpow_snd_pair hp hp0.le, momentRatio_self hp, div_self hp0.ne',
      Real.rpow_one, mul_one_div_cancel hp0.ne']
  simpa only [Real.one_rpow] using
    ae_tendsto_slln_rpow (r := 1 / p) hp zero_lt_one (integrable_abs_rpow_snd_pair hp hp0.le) hmean

/-- Strong law limit
$\bigl(\frac{1}{n+1} \sum_{i=0}^n |g'_i|^2\bigr)^{1/2} \to p^{1/p} \sqrt{M_p(2)}$ almost surely
under `genGaussianPairSeqMeasure p` for $1 \le p$. -/
theorem ae_tendsto_l2Norm_snd {p : ℝ} (hp : 1 ≤ p) :
    ∀ᵐ ω ∂genGaussianPairSeqMeasure p,
      Tendsto (fun n : ℕ ↦
        (((n + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), |(ω i).2| ^ 2) ^ (1 / 2 : ℝ)))
        atTop (nhds (p ^ (1 / p) * Real.sqrt (momentRatio p 2))) := by
  have hp0 : 0 < p := by linarith
  have hm2 : 0 < momentRatio p 2 := momentRatio_pos hp (by norm_num)
  have hm_pos : 0 < p ^ (2 / p) * momentRatio p 2 := mul_pos (Real.rpow_pos_of_pos hp0 _) hm2
  have hlim_eq : (p ^ (2 / p) * momentRatio p 2) ^ (1 / 2 : ℝ) =
      p ^ (1 / p) * Real.sqrt (momentRatio p 2) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hp0.le _) hm2.le,
      ← Real.rpow_mul hp0.le, ← Real.sqrt_eq_rpow]
    congr 2; ring
  have hbase := ae_tendsto_slln_rpow (r := 1 / 2) hp hm_pos
    (integrable_abs_rpow_snd_pair hp (by norm_num : (0 : ℝ) ≤ 2))
    (integral_abs_rpow_snd_pair hp (by norm_num : (0 : ℝ) ≤ 2))
  rw [hlim_eq] at hbase
  filter_upwards [hbase] with ω hω
  exact hω.congr fun n ↦ by simp only [Real.rpow_two]

private lemma lpNorm_toLp_eq {p : ℝ} (hp : 0 < p) (n : ℕ) (x : ℕ → ℝ) :
    lpNorm p (WithLp.toLp 2 (fun i : Fin (n + 1) ↦ x i.1)) =
      (n + 1 : ℝ) ^ (1 / p) *
        (((n + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), |x i| ^ p) ^ (1 / p)) := by
  have hn0 : (0 : ℝ) < n + 1 := by positivity
  rw [lpNorm_def hp]; dsimp only [WithLp.ofLp_toLp]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ |x i| ^ p) (n + 1),
    ← Real.mul_rpow hn0.le (mul_nonneg (inv_nonneg.mpr hn0.le)
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p)),
    mul_inv_cancel_left₀ hn0.ne']

private lemma lpNorm_genGaussianVecFst_eq {p : ℝ} (hp : 0 < p) (n : ℕ) (ω : ℕ → ℝ × ℝ) :
    lpNorm p (genGaussianVecFst n ω) =
      (n + 1 : ℝ) ^ (1 / p) *
        (((n + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), |(ω i).1| ^ p) ^ (1 / p)) :=
  lpNorm_toLp_eq hp n fun i ↦ (ω i).1

private lemma lpNorm_genGaussianVecSnd_eq {p : ℝ} (hp : 0 < p) (n : ℕ) (ω : ℕ → ℝ × ℝ) :
    lpNorm p (genGaussianVecSnd n ω) =
      (n + 1 : ℝ) ^ (1 / p) *
        (((n + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), |(ω i).2| ^ p) ^ (1 / p)) :=
  lpNorm_toLp_eq hp n fun i ↦ (ω i).2

private lemma norm_genGaussianVecSnd_eq (n : ℕ) (ω : ℕ → ℝ × ℝ) :
    (n + 1 : ℝ) ^ (-(1 / 2 : ℝ)) * ‖genGaussianVecSnd n ω‖ =
      (((n + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), |(ω i).2| ^ 2) ^ (1 / 2 : ℝ)) := by
  have hn0 : (0 : ℝ) < n + 1 := by positivity
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_rpow]
  dsimp only [genGaussianVecSnd, WithLp.ofLp_toLp]
  simp_rw [Real.norm_eq_abs]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ |(ω i).2| ^ 2) (n + 1),
    Real.rpow_neg hn0.le, ← Real.inv_rpow hn0.le,
    ← Real.mul_rpow (inv_nonneg.mpr hn0.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

private lemma rpow_div_lpNorm_fst {p : ℝ} (hp : 0 < p) (n : ℕ) (ω : ℕ → ℝ × ℝ) :
    (n + 1 : ℝ) ^ (1 / p - 1 / 2) / lpNorm p (genGaussianVecFst n ω) =
      (((n + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), |(ω i).1| ^ p) ^ (1 / p))⁻¹ *
        (n + 1 : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hn0 : (0 : ℝ) < n + 1 := by positivity
  rw [lpNorm_genGaussianVecFst_eq hp, div_eq_mul_inv ((n + 1 : ℝ) ^ (1 / p - 1 / 2)),
    mul_inv_rev, ← mul_assoc, ← Real.rpow_neg hn0.le,
    mul_right_comm ((n + 1 : ℝ) ^ (1 / p - 1 / 2)), ← Real.rpow_add hn0]
  have hexp_eq : (1 / p - 1 / 2) + -(1 / p) = -(1 / 2 : ℝ) := by ring
  rw [hexp_eq]; ring

/-- Almost sure convergence $A_n = \|G^{(n+1)}\|_p / \|G'^{(n+1)}\|_p \to 1$ under
`genGaussianPairSeqMeasure p` for $1 \le p$. -/
theorem ae_tendsto_lpNorm_ratio {p : ℝ} (hp : 1 ≤ p) :
    ∀ᵐ ω ∂genGaussianPairSeqMeasure p,
      Tendsto (fun n : ℕ ↦
        lpNorm p (genGaussianVecFst n ω) / lpNorm p (genGaussianVecSnd n ω))
        atTop (nhds 1) := by
  have hp0 : 0 < p := by linarith
  filter_upwards [ae_tendsto_lpNorm_rpow_fst hp, ae_tendsto_lpNorm_rpow_snd hp] with ω h1 h2
  have hdiv : Tendsto (fun n : ℕ ↦
      (((n + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), |(ω i).1| ^ p) ^ (1 / p)) /
        (((n + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), |(ω i).2| ^ p) ^ (1 / p)))
      atTop (nhds 1) := by
    convert h1.div h2 one_ne_zero using 1; norm_num
  refine hdiv.congr' ?_
  filter_upwards [h2.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n _
  have hn_pos : (0 : ℝ) < (n + 1 : ℝ) ^ (1 / p) := Real.rpow_pos_of_pos (by positivity) _
  rw [lpNorm_genGaussianVecFst_eq hp0, lpNorm_genGaussianVecSnd_eq hp0,
    mul_div_mul_left _ _ hn_pos.ne']

private lemma abs_unscaled_radialProj_diff_le (p : ℝ) (n : ℕ) (u₁ u₂ : ℝ) (hu₁ : 0 < u₁)
    (G G' : EuclideanSpace ℝ (Fin (n + 1))) (hG : 0 < lpNorm p G) :
    |normDist p (n + 1) (u₁ • radialProj p G) (u₂ • radialProj p G') -
      u₁ * (((n + 1 : ℝ) ^ (1 / p - 1 / 2) / lpNorm p G) * ‖G - G'‖)| ≤
    u₁ * ((n + 1 : ℝ) ^ (1 / p - 1 / 2) / lpNorm p G) *
      |1 - (u₂ / u₁) * (lpNorm p G / lpNorm p G')| * ‖G'‖ := by
  have hn0 : (0 : ℝ) < n + 1 := by positivity
  let A := (u₂ / u₁) * (lpNorm p G / lpNorm p G')
  have hproj_diff :
      u₁ • radialProj p G - u₂ • radialProj p G' = (u₁ / lpNorm p G) • (G - A • G') := by
    rw [radialProj_def, radialProj_def, smul_smul, smul_smul, smul_sub, smul_smul]
    congr 2; dsimp only [A]; rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    calc
      u₂ * (lpNorm p G')⁻¹
          = (u₁ * u₁⁻¹) * ((lpNorm p G)⁻¹ * lpNorm p G) * u₂ * (lpNorm p G')⁻¹ := by
              rw [mul_inv_cancel₀ hu₁.ne', inv_mul_cancel₀ hG.ne']; ring
      _ = u₁ * (lpNorm p G)⁻¹ * (u₂ * u₁⁻¹ * (lpNorm p G * (lpNorm p G')⁻¹)) := by ring
  have hnorm_proj :
      normDist p (n + 1) (u₁ • radialProj p G) (u₂ • radialProj p G') =
        u₁ * ((n + 1 : ℝ) ^ (1 / p - 1 / 2) / lpNorm p G) * ‖G - A • G'‖ := by
    rw [normDist_def, hproj_diff, norm_smul, Real.norm_of_nonneg (div_nonneg hu₁.le hG.le)]
    push_cast; ring
  have hc_nn : 0 ≤ u₁ * ((n + 1 : ℝ) ^ (1 / p - 1 / 2) / lpNorm p G) :=
    mul_nonneg hu₁.le (div_nonneg (Real.rpow_nonneg hn0.le _) hG.le)
  calc
    |normDist p (n + 1) (u₁ • radialProj p G) (u₂ • radialProj p G') -
        u₁ * (((n + 1 : ℝ) ^ (1 / p - 1 / 2) / lpNorm p G) * ‖G - G'‖)|
        = |(u₁ * ((n + 1 : ℝ) ^ (1 / p - 1 / 2) / lpNorm p G)) *
            (‖G - A • G'‖ - ‖G - G'‖)| := by rw [hnorm_proj]; ring_nf
    _ = (u₁ * ((n + 1 : ℝ) ^ (1 / p - 1 / 2) / lpNorm p G)) *
          |‖G - G'‖ - ‖G - A • G'‖| := by rw [abs_mul, abs_of_nonneg hc_nn, abs_sub_comm]
    _ ≤ (u₁ * ((n + 1 : ℝ) ^ (1 / p - 1 / 2) / lpNorm p G)) * (|1 - A| * ‖G'‖) :=
        mul_le_mul_of_nonneg_left (abs_norm_sub_sub_norm_sub_smul_le A G G') hc_nn
    _ = u₁ * ((n + 1 : ℝ) ^ (1 / p - 1 / 2) / lpNorm p G) * |1 - A| * ‖G'‖ := by ring

/-- **Asymptotic equivalence in distribution on the $l_p^{n+1}$-sphere $\partial B_p^{n+1}$**
(`20261026_distance.tex`, Section 4.1):
$$\mathrm{dist}_p\Bigl(\frac{G}{\|G\|_p}, \frac{G'}{\|G'\|_p}\Bigr) \overset{d}{\sim}
\frac{(n+1)^{1/p - 1/2}}{\|G\|_p}\|G - G'\|_2.$$ -/
theorem asympEquiv_lpSphere_unscaled {p : ℝ} (hp : 1 ≤ p) :
    AsympEquivInDist atTop (fun _ : ℕ ↦ genGaussianPairSeqMeasure p)
      (fun n ω ↦ normDist p (n + 1) (radialProj p (genGaussianVecFst n ω))
        (radialProj p (genGaussianVecSnd n ω)))
      (fun n ω ↦ ((n + 1 : ℝ) ^ (1 / p - 1 / 2) / lpNorm p (genGaussianVecFst n ω)) *
        ‖genGaussianVecFst n ω - genGaussianVecSnd n ω‖) := by
  have hp0 : 0 < p := by linarith
  have : IsProbabilityMeasure (genGaussianPairSeqMeasure p) :=
    isProbabilityMeasure_genGaussianPairSeqMeasure hp
  refine asympEquivInDist_of_ae_tendsto (fun n ↦ ?_) (fun n ↦ ?_) ?_
  · simp_rw [normDist_def]
    exact (measurable_const.mul
      (((measurable_radialProj p (n + 1)).comp (measurable_genGaussianVecFst n)).sub
        ((measurable_radialProj p (n + 1)).comp
          (measurable_genGaussianVecSnd n))).norm).aemeasurable
  · exact ((measurable_const.div
      ((measurable_lpNorm p (n + 1)).comp (measurable_genGaussianVecFst n))).mul
      ((measurable_genGaussianVecFst n).sub (measurable_genGaussianVecSnd n)).norm).aemeasurable
  filter_upwards [ae_tendsto_lpNorm_rpow_fst hp, ae_tendsto_l2Norm_snd hp,
    ae_tendsto_lpNorm_ratio hp] with ω h1 h_l2 hratio
  have h1_inv : Tendsto (fun n : ℕ ↦
      (((n + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), |(ω i).1| ^ p) ^ (1 / p))⁻¹)
      atTop (nhds 1) := by simpa only [inv_one] using h1.inv₀ one_ne_zero
  have h1_sub : Tendsto (fun n : ℕ ↦
      |1 - lpNorm p (genGaussianVecFst n ω) / lpNorm p (genGaussianVecSnd n ω)|)
      atTop (nhds 0) := by
    simpa only [sub_self, abs_zero] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hratio).abs
  have hprod_tendsto : Tendsto (fun n : ℕ ↦
      (((n + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), |(ω i).1| ^ p) ^ (1 / p))⁻¹ *
        |1 - lpNorm p (genGaussianVecFst n ω) / lpNorm p (genGaussianVecSnd n ω)| *
        (((n + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), |(ω i).2| ^ 2) ^ (1 / 2 : ℝ)))
      atTop (nhds (1 * 0 * (p ^ (1 / p) * Real.sqrt (momentRatio p 2)))) :=
    (h1_inv.mul h1_sub).mul h_l2
  rw [one_mul, zero_mul] at hprod_tendsto
  refine squeeze_zero_norm' ?_ hprod_tendsto
  filter_upwards [h1.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hn1
  rw [Real.norm_eq_abs, abs_abs]
  have hn_p : (0 : ℝ) < (n + 1 : ℝ) ^ (1 / p) := Real.rpow_pos_of_pos (by positivity) _
  have hG_pos : 0 < lpNorm p (genGaussianVecFst n ω) := by
    rw [lpNorm_genGaussianVecFst_eq hp0]; exact mul_pos hn_p (by linarith)
  have hbound := abs_unscaled_radialProj_diff_le p n 1 1 zero_lt_one
    (genGaussianVecFst n ω) (genGaussianVecSnd n ω) hG_pos
  simp only [one_smul, one_mul, div_one] at hbound
  have hrhs : (n + 1 : ℝ) ^ (1 / p - 1 / 2) / lpNorm p (genGaussianVecFst n ω) *
      |1 - lpNorm p (genGaussianVecFst n ω) / lpNorm p (genGaussianVecSnd n ω)| *
      ‖genGaussianVecSnd n ω‖ =
      (((n + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), |(ω i).1| ^ p) ^ (1 / p))⁻¹ *
        |1 - lpNorm p (genGaussianVecFst n ω) / lpNorm p (genGaussianVecSnd n ω)| *
        (((n + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), |(ω i).2| ^ 2) ^ (1 / 2 : ℝ)) := by
    rw [rpow_div_lpNorm_fst hp0, ← norm_genGaussianVecSnd_eq]; ring
  rwa [← hrhs]

/-! ### 3. Joint Schechtman–Zinn Boundary Coupling -/

private lemma map_pi_genGaussian_prod_split {p : ℝ} (hp : 1 ≤ p) (m : ℕ) :
    (Measure.pi (fun _ : Fin m ↦ (genGaussianMeasure p).prod (genGaussianMeasure p))).map
        (fun w : Fin m → ℝ × ℝ ↦ ((fun i ↦ (w i).1), (fun i ↦ (w i).2))) =
      (Measure.pi (fun _ : Fin m ↦ genGaussianMeasure p)).prod
        (Measure.pi (fun _ : Fin m ↦ genGaussianMeasure p)) := by
  have : IsProbabilityMeasure (genGaussianMeasure p) :=
    isProbabilityMeasure_genGaussianMeasure hp
  let φ : (Fin m → ℝ × ℝ) → (Fin m → ℝ) × (Fin m → ℝ) :=
    fun w ↦ ((fun i ↦ (w i).1), (fun i ↦ (w i).2))
  have hφ : Measurable φ :=
    (Measurable.of_eval fun i ↦ measurable_fst.comp (measurable_pi_apply i)).prodMk
      (Measurable.of_eval fun i ↦ measurable_snd.comp (measurable_pi_apply i))
  symm
  refine Measure.prod_eq_generateFrom
    (μ := Measure.pi fun _ : Fin m ↦ genGaussianMeasure p)
    (ν := Measure.pi fun _ : Fin m ↦ genGaussianMeasure p)
    generateFrom_pi generateFrom_pi isPiSystem_pi isPiSystem_pi
    (Measure.FiniteSpanningSetsIn.pi fun _ ↦ (genGaussianMeasure p).toFiniteSpanningSetsIn)
    (Measure.FiniteSpanningSetsIn.pi fun _ ↦ (genGaussianMeasure p).toFiniteSpanningSetsIn) ?_
  rintro _ hs _ ht
  rcases hs with ⟨A, hA, rfl⟩
  rcases ht with ⟨B, hB, rfl⟩
  have hA' : ∀ i : Fin m, MeasurableSet (A i) := fun i ↦ hA i (Set.mem_univ i)
  have hB' : ∀ i : Fin m, MeasurableSet (B i) := fun i ↦ hB i (Set.mem_univ i)
  rw [Measure.map_apply hφ ((MeasurableSet.univ_pi hA').prod (MeasurableSet.univ_pi hB'))]
  have hpre : φ ⁻¹' (Set.univ.pi A ×ˢ Set.univ.pi B) = Set.univ.pi (fun i ↦ A i ×ˢ B i) := by
    ext w
    simp only [φ, Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, forall_true_left]
    exact ⟨fun ⟨ha, hb⟩ i ↦ ⟨ha i, hb i⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩
  rw [hpre, Measure.pi_pi, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ Measure.prod_prod (A i) (B i)

/-- **Joint Schechtman–Zinn Gaussian pair coupling**: the first $n + 1$ coordinate pairs of
`genGaussianPairSeqMeasure p` push forward to `(genGaussianVecMeasure p (n + 1)).prod
(genGaussianVecMeasure p (n + 1))`. -/
theorem genGaussianPairSeqMeasure_map_vecPair {p : ℝ} (hp : 1 ≤ p) (n : ℕ) :
    (genGaussianPairSeqMeasure p).map
        (fun ω : ℕ → ℝ × ℝ ↦ (genGaussianVecFst n ω, genGaussianVecSnd n ω)) =
      (genGaussianVecMeasure p (n + 1)).prod (genGaussianVecMeasure p (n + 1)) := by
  have : IsProbabilityMeasure (genGaussianMeasure p) := isProbabilityMeasure_genGaussianMeasure hp
  let e := (WithLp.equiv 2 (Fin (n + 1) → ℝ)).symm
  have he : Measurable e := WithLp.measurable_toLp 2 (Fin (n + 1) → ℝ)
  let ψ : (Fin (n + 1) → ℝ × ℝ) → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) :=
    fun w ↦ ((fun i ↦ (w i).1), (fun i ↦ (w i).2))
  have hψ : Measurable ψ :=
    (Measurable.of_eval fun i ↦ measurable_fst.comp (measurable_pi_apply i)).prodMk
      (Measurable.of_eval fun i ↦ measurable_snd.comp (measurable_pi_apply i))
  have hsub :
      (genGaussianPairSeqMeasure p).map (fun ω : ℕ → ℝ × ℝ ↦ fun i : Fin (n + 1) ↦ ω i.1) =
        Measure.pi (fun _ : Fin (n + 1) ↦ (genGaussianMeasure p).prod (genGaussianMeasure p)) := by
    rw [genGaussianPairSeqMeasure_def, Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective,
      Measure.infinitePi_eq_pi]
  have hcoord :
      (genGaussianPairSeqMeasure p).map (fun ω : ℕ → ℝ × ℝ ↦
        ((fun i : Fin (n + 1) ↦ (ω i.1).1), (fun i : Fin (n + 1) ↦ (ω i.1).2))) =
      (Measure.pi (fun _ : Fin (n + 1) ↦ genGaussianMeasure p)).prod
        (Measure.pi (fun _ : Fin (n + 1) ↦ genGaussianMeasure p)) := by
    have hcomp :
        (fun ω : ℕ → ℝ × ℝ ↦
          ((fun i : Fin (n + 1) ↦ (ω i.1).1), (fun i : Fin (n + 1) ↦ (ω i.1).2))) =
        ψ ∘ (fun ω : ℕ → ℝ × ℝ ↦ fun i : Fin (n + 1) ↦ ω i.1) := rfl
    rw [hcomp, ← Measure.map_map hψ (Measurable.of_eval fun i ↦ measurable_pi_apply i.1),
      hsub, map_pi_genGaussian_prod_split hp]
  have hcomp2 :
      (fun ω : ℕ → ℝ × ℝ ↦ (genGaussianVecFst n ω, genGaussianVecSnd n ω)) =
        Prod.map e e ∘ (fun ω : ℕ → ℝ × ℝ ↦
          ((fun i : Fin (n + 1) ↦ (ω i.1).1), (fun i : Fin (n + 1) ↦ (ω i.1).2))) := rfl
  have hcoord_meas :
      Measurable (fun ω : ℕ → ℝ × ℝ ↦
        ((fun i : Fin (n + 1) ↦ (ω i.1).1), (fun i : Fin (n + 1) ↦ (ω i.1).2))) :=
    (Measurable.of_eval fun i ↦ measurable_fst.comp (measurable_pi_apply i.1)).prodMk
      (Measurable.of_eval fun i ↦ measurable_snd.comp (measurable_pi_apply i.1))
  rw [hcomp2, ← Measure.map_map (he.prodMap he) hcoord_meas, hcoord,
    ← Measure.map_prod_map _ _ he he, genGaussianVecMeasure_def]

/-! ### 4. Solid Ball Equivalence and Coupling -/

/-- Canonical coupling measure on `(ℝ × ℝ) × (ℕ → ℝ × ℝ)` combining two independent
$\mathrm{Unif}([0, 1])$ radial variables $(U, U')$ with an independent i.i.d. sequence of
$p$-generalized Gaussian coordinate pairs. -/
def ballCouplingMeasure (p : ℝ) : Measure ((ℝ × ℝ) × (ℕ → ℝ × ℝ)) :=
  ((TauCeti.Probability.uniformMeasure 0 1).prod
    (TauCeti.Probability.uniformMeasure 0 1)).prod (genGaussianPairSeqMeasure p)

/-- Definitional expansion of `ballCouplingMeasure`. -/
theorem ballCouplingMeasure_def (p : ℝ) :
    ballCouplingMeasure p =
      ((TauCeti.Probability.uniformMeasure 0 1).prod
        (TauCeti.Probability.uniformMeasure 0 1)).prod (genGaussianPairSeqMeasure p) := by
  unfold ballCouplingMeasure; rfl

/-- `ballCouplingMeasure p` is a probability measure for $1 \le p$. -/
theorem isProbabilityMeasure_ballCouplingMeasure {p : ℝ} (hp : 1 ≤ p) :
    IsProbabilityMeasure (ballCouplingMeasure p) := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  have : IsProbabilityMeasure (genGaussianPairSeqMeasure p) :=
    isProbabilityMeasure_genGaussianPairSeqMeasure hp
  rw [ballCouplingMeasure_def]; infer_instance

/-- Second-order Taylor bound for $e^{-e/(n+1)}$ (`20261026_distance.tex`, Section 4.1, lines
928–938):
$$\left|e^{-e/(n+1)} - \left(1 - \frac{e}{n+1}\right)\right| \le \frac{e^2}{2(n+1)^2}$$
for every $e \ge 0$ and $n \in \mathbb{N}$. -/
theorem abs_exp_neg_div_sub_linear_le {e : ℝ} (he : 0 ≤ e) (n : ℕ) :
    |Real.exp (-e / (n + 1 : ℝ)) - (1 - e / (n + 1 : ℝ))| ≤ e ^ 2 / (2 * (n + 1 : ℝ) ^ 2) := by
  have hn0 : (0 : ℝ) < n + 1 := by positivity
  let x : ℝ := -e / (n + 1 : ℝ)
  have hx : x ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr he) hn0.le
  have hlow : 0 ≤ Real.exp x - (1 + x) := by linarith [Real.add_one_le_exp x]
  let h : ℝ → ℝ := fun t ↦ Real.exp t - 1 - t - t ^ 2 / 2
  have hderiv : ∀ t : ℝ, HasDerivAt h (Real.exp t - 1 - t) t := fun t ↦ by
    have hd1 : HasDerivAt (fun s : ℝ ↦ Real.exp s - 1 - s) (Real.exp t - 1) t := by
      convert ((Real.hasDerivAt_exp t).sub_const (1 : ℝ)).sub (hasDerivAt_id t) using 1
      ext s; simp
    have hd2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      simpa using (hasDerivAt_pow 2 t).div_const 2
    exact hd1.sub hd2
  have hmono : MonotoneOn h (Set.Iic 0) :=
    monotoneOn_of_deriv_nonneg (convex_Iic 0) (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt) fun t _ ↦ by
        rw [(hderiv t).deriv]; linarith [Real.add_one_le_exp t]
  have hup : Real.exp x - (1 + x) ≤ x ^ 2 / 2 := by
    have hle0 : h x ≤ h 0 := hmono hx (Set.mem_Iic.mpr le_rfl) hx
    dsimp only [h] at hle0
    simp only [Real.exp_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div] at hle0
    linarith
  have h1x : 1 - e / (n + 1 : ℝ) = 1 + x := by dsimp only [x]; ring
  have hx2 : x ^ 2 / 2 = e ^ 2 / (2 * (n + 1 : ℝ) ^ 2) := by
    dsimp only [x]; field_simp [hn0.ne']
  rw [h1x, abs_of_nonneg hlow, ← hx2]; exact hup

private lemma ae_fst_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure ν]
    {Q : α → Prop} (hQ : ∀ᵐ x ∂μ, Q x) :
    ∀ᵐ z : α × β ∂(μ.prod ν), Q z.1 :=
  (⟨measurable_fst.aemeasurable, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩ :
    QuasiMeasurePreserving Prod.fst (μ.prod ν) μ).ae hQ

private lemma ae_snd_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] (ν : Measure β) [SFinite ν]
    {Q : β → Prop} (hQ : ∀ᵐ y ∂ν, Q y) :
    ∀ᵐ z : α × β ∂(μ.prod ν), Q z.2 :=
  (⟨measurable_snd.aemeasurable, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩ :
    QuasiMeasurePreserving Prod.snd (μ.prod ν) ν).ae hQ

private lemma ae_mem_Ioc_unif01_ballCoupling {p : ℝ} (hp : 1 ≤ p) :
    ∀ᵐ ξ ∂ballCouplingMeasure p, ξ.1.1 ∈ Set.Ioc (0 : ℝ) 1 ∧ ξ.1.2 ∈ Set.Ioc (0 : ℝ) 1 := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  have : IsProbabilityMeasure (genGaussianPairSeqMeasure p) :=
    isProbabilityMeasure_genGaussianPairSeqMeasure hp
  let u01 := TauCeti.Probability.uniformMeasure 0 1
  have hae1 : ∀ᵐ u ∂u01, u ∈ Set.Ioc (0 : ℝ) 1 := TauCeti.Probability.ae_mem_Ioc_uniformMeasure
  rw [ballCouplingMeasure_def]
  exact ae_fst_prod (u01.prod u01) (genGaussianPairSeqMeasure p)
    ((ae_fst_prod u01 u01 hae1).and (ae_snd_prod u01 u01 hae1))

private lemma tendsto_rpow_inv_of_pos {u : ℝ} (hu : 0 < u) :
    Tendsto (fun n : ℕ ↦ u ^ ((n + 1 : ℝ)⁻¹)) atTop (nhds 1) := by
  have h0 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹)) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hexp := Real.continuous_exp.continuousAt.tendsto.comp
    (by simpa only [zero_mul] using h0.mul_const (Real.log u))
  rw [Real.exp_zero] at hexp
  refine hexp.congr fun n ↦ ?_
  dsimp only [Function.comp_def]; rw [Real.rpow_def_of_pos hu, mul_comm]

/-- Almost sure convergence $U^{1/(n+1)} \to 1$ under `ballCouplingMeasure p`. -/
theorem ae_tendsto_unif_rpow_inv_fst {p : ℝ} (hp : 1 ≤ p) :
    ∀ᵐ ξ ∂ballCouplingMeasure p,
      Tendsto (fun n : ℕ ↦ ξ.1.1 ^ ((n + 1 : ℝ)⁻¹)) atTop (nhds 1) :=
  (ae_mem_Ioc_unif01_ballCoupling hp).mono fun _ hξ ↦ tendsto_rpow_inv_of_pos hξ.1.1

/-- Almost sure convergence $U'^{1/(n+1)} \to 1$ under `ballCouplingMeasure p`. -/
theorem ae_tendsto_unif_rpow_inv_snd {p : ℝ} (hp : 1 ≤ p) :
    ∀ᵐ ξ ∂ballCouplingMeasure p,
      Tendsto (fun n : ℕ ↦ ξ.1.2 ^ ((n + 1 : ℝ)⁻¹)) atTop (nhds 1) :=
  (ae_mem_Ioc_unif01_ballCoupling hp).mono fun _ hξ ↦ tendsto_rpow_inv_of_pos hξ.2.1

/-- **Asymptotic equivalence in distribution on the solid $l_p^{n+1}$-ball $B_p^{n+1}$**
(`20261026_distance.tex`, Section 4.1):
$$\mathrm{dist}_p\Bigl(U^{1/(n+1)}\frac{G}{\|G\|_p},
U'^{1/(n+1)}\frac{G'}{\|G'\|_p}\Bigr) \overset{d}{\sim}
U^{1/(n+1)}\frac{(n+1)^{1/p - 1/2}}{\|G\|_p}\|G - G'\|_2.$$ -/
theorem asympEquiv_lpBall_unscaled {p : ℝ} (hp : 1 ≤ p) :
    AsympEquivInDist atTop (fun _ : ℕ ↦ ballCouplingMeasure p)
      (fun n ξ ↦ normDist p (n + 1)
        ((ξ.1.1 ^ ((n + 1 : ℝ)⁻¹)) • radialProj p (genGaussianVecFst n ξ.2))
        ((ξ.1.2 ^ ((n + 1 : ℝ)⁻¹)) • radialProj p (genGaussianVecSnd n ξ.2)))
      (fun n ξ ↦ (ξ.1.1 ^ ((n + 1 : ℝ)⁻¹)) *
        (((n + 1 : ℝ) ^ (1 / p - 1 / 2) / lpNorm p (genGaussianVecFst n ξ.2)) *
          ‖genGaussianVecFst n ξ.2 - genGaussianVecSnd n ξ.2‖)) := by
  have hp0 : 0 < p := by linarith
  have : IsProbabilityMeasure (genGaussianPairSeqMeasure p) :=
    isProbabilityMeasure_genGaussianPairSeqMeasure hp
  have : IsProbabilityMeasure (ballCouplingMeasure p) :=
    isProbabilityMeasure_ballCouplingMeasure hp
  refine asympEquivInDist_of_ae_tendsto (fun n ↦ ?_) (fun n ↦ ?_) ?_
  · simp_rw [normDist_def]
    exact (measurable_const.mul
      ((((measurable_fst.comp measurable_fst).pow_const _).smul
        ((measurable_radialProj p (n + 1)).comp
          ((measurable_genGaussianVecFst n).comp measurable_snd))).sub
        (((measurable_snd.comp measurable_fst).pow_const _).smul
          ((measurable_radialProj p (n + 1)).comp
            ((measurable_genGaussianVecSnd n).comp measurable_snd)))).norm).aemeasurable
  · exact (((measurable_fst.comp measurable_fst).pow_const _).mul
      ((measurable_const.div ((measurable_lpNorm p (n + 1)).comp
        ((measurable_genGaussianVecFst n).comp measurable_snd))).mul
        (((measurable_genGaussianVecFst n).comp measurable_snd).sub
          ((measurable_genGaussianVecSnd n).comp measurable_snd)).norm)).aemeasurable
  let u01 := TauCeti.Probability.uniformMeasure 0 1
  have hae_seq := ae_snd_prod (u01.prod u01) (genGaussianPairSeqMeasure p)
    ((ae_tendsto_lpNorm_rpow_fst hp).and
      ((ae_tendsto_l2Norm_snd hp).and (ae_tendsto_lpNorm_ratio hp)))
  filter_upwards [ae_mem_Ioc_unif01_ballCoupling hp, ae_tendsto_unif_rpow_inv_fst hp,
    ae_tendsto_unif_rpow_inv_snd hp, hae_seq] with ξ hξ hU1 hU2 ⟨h1, h_l2, hratio⟩
  have hA_tendsto : Tendsto (fun n : ℕ ↦
      (ξ.1.2 ^ ((n + 1 : ℝ)⁻¹) / ξ.1.1 ^ ((n + 1 : ℝ)⁻¹)) *
        (lpNorm p (genGaussianVecFst n ξ.2) / lpNorm p (genGaussianVecSnd n ξ.2)))
      atTop (nhds 1) := by
    simpa only [Pi.div_apply, div_one, one_mul] using (hU2.div hU1 one_ne_zero).mul hratio
  have h1_inv : Tendsto (fun n : ℕ ↦
      (((n + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), |(ξ.2 i).1| ^ p) ^ (1 / p))⁻¹)
      atTop (nhds 1) := by simpa only [inv_one] using h1.inv₀ one_ne_zero
  have hA_sub : Tendsto (fun n : ℕ ↦
      |1 - (ξ.1.2 ^ ((n + 1 : ℝ)⁻¹) / ξ.1.1 ^ ((n + 1 : ℝ)⁻¹)) *
        (lpNorm p (genGaussianVecFst n ξ.2) / lpNorm p (genGaussianVecSnd n ξ.2))|)
      atTop (nhds 0) := by
    simpa only [sub_self, abs_zero] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hA_tendsto).abs
  have hprod_tendsto : Tendsto (fun n : ℕ ↦
      (ξ.1.1 ^ ((n + 1 : ℝ)⁻¹)) *
        (((n + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), |(ξ.2 i).1| ^ p) ^ (1 / p))⁻¹ *
        |1 - (ξ.1.2 ^ ((n + 1 : ℝ)⁻¹) / ξ.1.1 ^ ((n + 1 : ℝ)⁻¹)) *
          (lpNorm p (genGaussianVecFst n ξ.2) / lpNorm p (genGaussianVecSnd n ξ.2))| *
        (((n + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), |(ξ.2 i).2| ^ 2) ^ (1 / 2 : ℝ)))
      atTop (nhds (1 * 1 * 0 * (p ^ (1 / p) * Real.sqrt (momentRatio p 2)))) :=
    ((hU1.mul h1_inv).mul hA_sub).mul h_l2
  rw [one_mul, one_mul, zero_mul] at hprod_tendsto
  refine squeeze_zero_norm' ?_ hprod_tendsto
  filter_upwards [h1.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hn1
  rw [Real.norm_eq_abs, abs_abs]
  have hn_p : (0 : ℝ) < (n + 1 : ℝ) ^ (1 / p) := Real.rpow_pos_of_pos (by positivity) _
  have hG_pos : 0 < lpNorm p (genGaussianVecFst n ξ.2) := by
    rw [lpNorm_genGaussianVecFst_eq hp0]; exact mul_pos hn_p (by linarith)
  have hbound := abs_unscaled_radialProj_diff_le p n (ξ.1.1 ^ ((n + 1 : ℝ)⁻¹))
    (ξ.1.2 ^ ((n + 1 : ℝ)⁻¹)) (Real.rpow_pos_of_pos hξ.1.1 _)
    (genGaussianVecFst n ξ.2) (genGaussianVecSnd n ξ.2) hG_pos
  have hrhs : (ξ.1.1 ^ ((n + 1 : ℝ)⁻¹)) *
      ((n + 1 : ℝ) ^ (1 / p - 1 / 2) / lpNorm p (genGaussianVecFst n ξ.2)) *
      |1 - (ξ.1.2 ^ ((n + 1 : ℝ)⁻¹) / ξ.1.1 ^ ((n + 1 : ℝ)⁻¹)) *
        (lpNorm p (genGaussianVecFst n ξ.2) / lpNorm p (genGaussianVecSnd n ξ.2))| *
      ‖genGaussianVecSnd n ξ.2‖ =
      (ξ.1.1 ^ ((n + 1 : ℝ)⁻¹)) *
        (((n + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), |(ξ.2 i).1| ^ p) ^ (1 / p))⁻¹ *
        |1 - (ξ.1.2 ^ ((n + 1 : ℝ)⁻¹) / ξ.1.1 ^ ((n + 1 : ℝ)⁻¹)) *
          (lpNorm p (genGaussianVecFst n ξ.2) / lpNorm p (genGaussianVecSnd n ξ.2))| *
        (((n + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), |(ξ.2 i).2| ^ 2) ^ (1 / 2 : ℝ)) := by
    rw [rpow_div_lpNorm_fst hp0, ← norm_genGaussianVecSnd_eq]; ring
  rwa [← hrhs]

/-- **Joint Schechtman–Zinn solid-ball coupling**: under `ballCouplingMeasure p`, the radially
scaled projections $(U^{1/(n+1)} G / \|G\|_p, U'^{1/(n+1)} G' / \|G'\|_p)$ have law
`(lpBallUniformMeasure p (n + 1)).prod (lpBallUniformMeasure p (n + 1))`. -/
theorem ballCouplingMeasure_map_ballPair {p : ℝ} (hp : 1 ≤ p) (n : ℕ) :
    (ballCouplingMeasure p).map
        (fun ξ : (ℝ × ℝ) × (ℕ → ℝ × ℝ) ↦
          ((ξ.1.1 ^ ((n + 1 : ℝ)⁻¹)) • radialProj p (genGaussianVecFst n ξ.2),
           (ξ.1.2 ^ ((n + 1 : ℝ)⁻¹)) • radialProj p (genGaussianVecSnd n ξ.2))) =
      (lpBallUniformMeasure p (n + 1)).prod (lpBallUniformMeasure p (n + 1)) := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  have : IsProbabilityMeasure (genGaussianPairSeqMeasure p) :=
    isProbabilityMeasure_genGaussianPairSeqMeasure hp
  have : IsProbabilityMeasure (genGaussianVecMeasure p (n + 1)) :=
    isProbabilityMeasure_genGaussianVecMeasure hp (n + 1)
  have : IsProbabilityMeasure (lpBallUniformMeasure p (n + 1)) :=
    isProbabilityMeasure_lpBallUniformMeasure hp (by omega : 1 ≤ n + 1)
  let σ : ((ℝ × ℝ) × (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))) →
      (ℝ × EuclideanSpace ℝ (Fin (n + 1))) × (ℝ × EuclideanSpace ℝ (Fin (n + 1))) :=
    fun z ↦ ((z.1.1, z.2.1), (z.1.2, z.2.2))
  have hσ_meas : Measurable σ :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  have hreshuffle :
      (((TauCeti.Probability.uniformMeasure 0 1).prod (TauCeti.Probability.uniformMeasure 0 1)).prod
        ((genGaussianVecMeasure p (n + 1)).prod (genGaussianVecMeasure p (n + 1)))).map σ =
      ((TauCeti.Probability.uniformMeasure 0 1).prod (genGaussianVecMeasure p (n + 1))).prod
        ((TauCeti.Probability.uniformMeasure 0 1).prod (genGaussianVecMeasure p (n + 1))) := by
    symm
    refine Measure.prod_eq_generateFrom
      (μ := (TauCeti.Probability.uniformMeasure 0 1).prod (genGaussianVecMeasure p (n + 1)))
      (ν := (TauCeti.Probability.uniformMeasure 0 1).prod (genGaussianVecMeasure p (n + 1)))
      generateFrom_prod generateFrom_prod isPiSystem_prod isPiSystem_prod
      (Measure.FiniteSpanningSetsIn.prod
        (TauCeti.Probability.uniformMeasure 0 1).toFiniteSpanningSetsIn
        (genGaussianVecMeasure p (n + 1)).toFiniteSpanningSetsIn)
      (Measure.FiniteSpanningSetsIn.prod
        (TauCeti.Probability.uniformMeasure 0 1).toFiniteSpanningSetsIn
        (genGaussianVecMeasure p (n + 1)).toFiniteSpanningSetsIn) ?_
    rintro _ ⟨A₁, hA₁, B₁, hB₁, rfl⟩ _ ⟨A₂, hA₂, B₂, hB₂, rfl⟩
    rw [Measure.map_apply hσ_meas ((hA₁.prod hB₁).prod (hA₂.prod hB₂))]
    have hpre : σ ⁻¹' ((A₁ ×ˢ B₁) ×ˢ (A₂ ×ˢ B₂)) = (A₁ ×ˢ A₂) ×ˢ (B₁ ×ˢ B₂) := by
      ext z; simp only [σ, Set.mem_preimage, Set.mem_prod]; tauto
    rw [hpre, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
      Measure.prod_prod, Measure.prod_prod]
    ring
  let φ : ℝ × EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun q ↦ (q.1 ^ ((n + 1 : ℝ)⁻¹)) • radialProj p q.2
  have hφ : Measurable φ :=
    (measurable_fst.pow_const _).smul ((measurable_radialProj p (n + 1)).comp measurable_snd)
  have hvec_meas :
      Measurable (fun ω : ℕ → ℝ × ℝ ↦ (genGaussianVecFst n ω, genGaussianVecSnd n ω)) :=
    (measurable_genGaussianVecFst n).prodMk (measurable_genGaussianVecSnd n)
  have hcomp :
      (fun ξ : (ℝ × ℝ) × (ℕ → ℝ × ℝ) ↦
        ((ξ.1.1 ^ ((n + 1 : ℝ)⁻¹)) • radialProj p (genGaussianVecFst n ξ.2),
         (ξ.1.2 ^ ((n + 1 : ℝ)⁻¹)) • radialProj p (genGaussianVecSnd n ξ.2))) =
      Prod.map φ φ ∘ (σ ∘ Prod.map id
        (fun ω : ℕ → ℝ × ℝ ↦ (genGaussianVecFst n ω, genGaussianVecSnd n ω))) := rfl
  have hsz' :
      ((TauCeti.Probability.uniformMeasure 0 1).prod (genGaussianVecMeasure p (n + 1))).map φ =
        lpBallUniformMeasure p (n + 1) := by
    convert schechtman_zinn_ball hp (by omega : 1 ≤ n + 1) using 2; push_cast; rfl
  rw [hcomp,
    ← Measure.map_map (hφ.prodMap hφ) (hσ_meas.comp (measurable_id.prodMap hvec_meas)),
    ← Measure.map_map hσ_meas (measurable_id.prodMap hvec_meas),
    ballCouplingMeasure_def, ← Measure.map_prod_map _ _ measurable_id hvec_meas,
    Measure.map_id, genGaussianPairSeqMeasure_map_vecPair hp n,
    hreshuffle, ← Measure.map_prod_map _ _ hφ hφ]
  exact congrArg₂ Measure.prod hsz' hsz'

end Papers.arxiv_2512_24367
