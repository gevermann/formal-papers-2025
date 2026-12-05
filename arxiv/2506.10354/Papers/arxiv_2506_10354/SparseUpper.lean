module

public import Mathlib.Analysis.Convex.Hull
public import Papers.arxiv_2506_10354.ConvexUpper
public import Papers.arxiv_2506_10354.MinimaxRateLower
import PaperLib.Statistics.HighDimensional.SparsePacking
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Integral
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Sparse ($p = 0$) and Weakly-Sparse ($p \in (0, 1)$) MLE Risk Bounds and $\ell_1$ Local Width

Establishes the non-convex MLE upper bounds (`prop:mle-risk-bound-sparse`) and $\ell_1$ local
Gaussian width bound from Section 4 and Appendix A.3 of `arXiv:2506.10354`:
- the sparse Gaussian maximal inequality (`lem:maximal-ineq-norm`,
  `integral_iSup_norm_sq_stdGaussian_le`),
- the $p = 0$ hard-sparse MLE upper bound and two-sided minimax rate
  (`mleRisk_hardSparseBall_le`, `minimaxMSE_hardSparseBall_upper`, `eqn_minimax_risk_p_zero`),
- the weakly-sparse localized set $\mathcal{C}_d(p, \varepsilon)$, supremum $\Phi_{p, \varepsilon}$,
  complexity $\varepsilon_p(\sigma)^2$, and $p$-convex hull (`localSparseSet`, `localSparseSup`,
  `epsSparseSq`, `pConvHull`),
- the weakly-sparse MLE and general measurable argmin bound (`lem:weak-sparse-upper-mle-bound`),
- coordinate-sorting block decompositions proving `lem:bound-on-loc-complexity` and the $\ell_1$
  local Gaussian width bound `gaussianWidthSet_closedBall_inter_unitLpBall_one_sq_le`,
- the $p \in (0, 1)$ MLE and argmin risk upper bounds (`prop:mle-risk-bound-sparse`(ii)).

Note on intermediate source typos corrected in the formalization: `main.tex:1096` writes
`\|x\|_0 \leq \varepsilon` for `\|x\|_2 \leq \varepsilon` in defining $\mathcal{C}_d(p,
\varepsilon)$, `main.tex:1384` writes `\|\hat{\theta} - \theta^\star\|_2^2 \leq \varepsilon`
for `\|\hat{\theta} - \theta^\star\|_2 \leq \varepsilon`, and `main.tex:2120` omits a factor of
`2` in `2 s \log(e d / (2 s))`; the statements themselves hold as written.

## Main declarations

- `Papers.«arxiv-2506.10354».integral_iSup_norm_sq_stdGaussian_le`
- `Papers.«arxiv-2506.10354».supRisk_argmin_hardSparseBall_le`, `mleRisk_hardSparseBall_le`,
  `minimaxMSE_hardSparseBall_upper`, `eqn_minimax_risk_p_zero`
- `Papers.«arxiv-2506.10354».localSparseSet`, `localSparseSup`, `epsSparseSq`, `pConvHull`
- `Papers.«arxiv-2506.10354».supRisk_argmin_unitLpBall_le_epsSparseSq_min`,
  `mleRisk_unitLpBall_le_epsSparseSq_min`
- `Papers.«arxiv-2506.10354».localSparseSet_inclusions`, `second_moment_localSparseSup_bounds`
- `Papers.«arxiv-2506.10354».gaussianWidthSet_closedBall_inter_unitLpBall_one_sq_le`,
  `gaussianWidthSet_closedBall_inter_unitLpBall_one_le`
- `Papers.«arxiv-2506.10354».epsSparseSq_le`,
  `supRisk_argmin_unitLpBall_le_of_lt_one`, `mleRisk_unitLpBall_le_of_lt_one`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2506.10354`):
- Section 4.1 (`main.tex:1045`, $\ell_1$ local Gaussian width; `prop:mle-risk-bound-sparse`),
- Section 4.2 (`sec:proof-of-weakly-sparse-case`, `lem:weak-sparse-upper-mle-bound`,
  `lem:bound-on-loc-complexity`),
- Section A.3 (`sec:proof-of-hard-sparse-case`, `lem:maximal-ineq-norm`).

## Formalization notes

None.
-/

open scoped ENNReal NNReal RealInnerProductSpace Pointwise
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2506_10354

open Convex (lpNorm lpNorm_nonneg lpNorm_neg lpNorm_ofReal_rpow_eq_sum)

public section

/-! ### Shared Private Helpers -/

private lemma bddAbove_inner_of_subset {d : ℕ} {T : Set (EuclideanSpace ℝ (Fin d))} {R : ℝ}
    (hT : T ⊆ Metric.closedBall 0 R) (ξ : EuclideanSpace ℝ (Fin d)) :
    BddAbove ((fun t ↦ ⟪t, ξ⟫) '' T) :=
  ⟨R * ‖ξ‖, fun _ ⟨t, ht, h⟩ ↦ h ▸ (real_inner_le_norm t ξ).trans (mul_le_mul_of_nonneg_right
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hT ht) (norm_nonneg ξ))⟩

private def blockRestrict {d : ℕ} (S : Finset (Fin d)) (y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦ if i ∈ S then y i else 0

private lemma blockRestrict_apply {d : ℕ} (S : Finset (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    blockRestrict S y i = if i ∈ S then y i else 0 := rfl

private lemma blockRestrict_mem {d s : ℕ} {S : Finset (Fin d)} (hS : S.card ≤ s)
    (y : EuclideanSpace ℝ (Fin d)) :
    blockRestrict S y ∈ hardSparseBall d s := by
  rw [mem_hardSparseBall_iff]
  refine (Finset.card_le_card fun i hi ↦ ?_).trans hS
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  by_contra hiS
  exact hi (by rw [blockRestrict_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hiS])

private lemma norm_sq_blockRestrict {d : ℕ} (S : Finset (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖blockRestrict S x‖ ^ 2 = ∑ i ∈ S, |x i| ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_subset (Finset.subset_univ S)]
  · exact Finset.sum_congr rfl fun i hi ↦ by simp [Real.norm_eq_abs, blockRestrict_apply, hi]
  · intro i _ hi; simp [blockRestrict_apply, hi]

private lemma inner_blockRestrict_left {d : ℕ} (S : Finset (Fin d))
    (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪blockRestrict S x, y⟫ = ∑ i ∈ S, x i * y i := by
  rw [PiLp.inner_apply, ← Finset.sum_subset (Finset.subset_univ S)]
  · exact Finset.sum_congr rfl fun i hi ↦ by
      simp [RCLike.inner_apply, conj_trivial, blockRestrict_apply, hi, mul_comm]
  · intro i _ hi; simp [RCLike.inner_apply, conj_trivial, blockRestrict_apply, hi]

private lemma norm_sub_sq_le_two_mul_inner {d : ℕ} {θhat θ : EuclideanSpace ℝ (Fin d)}
    (σ : ℝ) (ξ : EuclideanSpace ℝ (Fin d))
    (hopt : ‖(θ + σ • ξ) - θhat‖ ≤ ‖(θ + σ • ξ) - θ‖) :
    ‖θhat - θ‖ ^ 2 ≤ 2 * σ * ⟪ξ, θhat - θ⟫ := by
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hopt 2
  rw [show (θ + σ • ξ) - θhat = σ • ξ - (θhat - θ) by abel,
    show (θ + σ • ξ) - θ = σ • ξ by abel, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs] at hsq
  linarith [real_inner_comm ξ (θhat - θ),
    show ⟪σ • ξ, θhat - θ⟫ = σ * ⟪ξ, θhat - θ⟫ by rw [inner_smul_left, conj_trivial]]

private lemma memLp_two_of_lipschitzWith {d : ℕ} {K : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : LipschitzWith K f) :
    MemLp f 2 (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hid := ProbabilityTheory.IsGaussian.memLp_id
    (stdGaussian (EuclideanSpace ℝ (Fin d))) 2 ENNReal.ofNat_ne_top
  refine ((memLp_const |f 0|).add (hid.norm.const_mul (K : ℝ))).mono'
    hf.continuous.aestronglyMeasurable (.of_forall fun ξ ↦ ?_)
  have hlip : |f ξ - f 0| ≤ (K : ℝ) * ‖ξ‖ := by
    simpa [Real.dist_eq, dist_zero_right] using hf.dist_le_mul ξ 0
  dsimp only [Pi.add_apply, id_eq]; rw [Real.norm_eq_abs]
  linarith [show |f ξ| ≤ |f 0| + |f ξ - f 0| from by
    simpa [add_sub_cancel] using abs_add_le (f 0) (f ξ - f 0)]

private lemma one_le_mul_rpow_of_neg_two_div_le {d : ℕ} (hd : 1 ≤ d) {p σ : ℝ} (hp0 : 0 < p)
    (hσ : 0 < σ) (hlo : (d : ℝ) ^ (-(2 / p)) ≤ σ ^ 2) : 1 ≤ (d : ℝ) * σ ^ p := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hd_pos.le _) hlo (by positivity : 0 ≤ p / 2)
  rw [← Real.rpow_mul hd_pos.le, show -(2 / p) * (p / 2) = -1 by field_simp [hp0.ne'],
    Real.rpow_neg_one, ← Real.rpow_natCast σ 2, ← Real.rpow_mul hσ.le, Nat.cast_ofNat,
    show (2 : ℝ) * (p / 2) = p by ring] at h1
  exact (mul_inv_cancel₀ hd_pos.ne').symm.trans_le (mul_le_mul_of_nonneg_left h1 hd_pos.le)

private lemma log_exp_mul_d_rpow_ge_one {d : ℕ} (hd : 1 ≤ d) {p σ : ℝ} (hp0 : 0 < p) (hσ : 0 < σ)
    (hlo : (d : ℝ) ^ (-(2 / p)) ≤ σ ^ 2) :
    1 ≤ Real.log (Real.exp 1 * (d : ℝ) * σ ^ p) := by
  have hdp := one_le_mul_rpow_of_neg_two_div_le hd hp0 hσ hlo
  rw [mul_assoc, Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
  linarith [Real.log_nonneg hdp]

/-! ### Sparse Gaussian Maximal Inequality (`lem:maximal-ineq-norm`) -/

private lemma sum_sq_le_iSup_card_le {d k : ℕ} {S : Finset (Fin d)} (hS : S.card ≤ k)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    ∑ i ∈ S, (ξ i) ^ 2 ≤
      ⨆ (T : Finset (Fin d)) (_ : T.card ≤ k), ∑ i ∈ T, (ξ i) ^ 2 := by
  have hbdd : BddAbove (Set.range fun T : Finset (Fin d) ↦
      ⨆ (_ : T.card ≤ k), ∑ i ∈ T, (ξ i) ^ 2) := (Set.finite_range _).bddAbove
  have hin : (⨆ (_ : S.card ≤ k), ∑ i ∈ S, (ξ i) ^ 2) = ∑ i ∈ S, (ξ i) ^ 2 := by
    have : Nonempty (S.card ≤ k) := ⟨hS⟩; exact ciSup_const
  exact hin ▸ le_ciSup hbdd S

private lemma iSup_card_le_le_of {d k : ℕ} {ξ : EuclideanSpace ℝ (Fin d)} {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ S : Finset (Fin d), S.card ≤ k → ∑ i ∈ S, (ξ i) ^ 2 ≤ B) :
    (⨆ (S : Finset (Fin d)) (_ : S.card ≤ k), ∑ i ∈ S, (ξ i) ^ 2) ≤ B := by
  refine ciSup_le fun S ↦ ?_
  by_cases hS : S.card ≤ k
  · have : Nonempty (S.card ≤ k) := ⟨hS⟩; simpa [ciSup_const] using hB S hS
  · have : IsEmpty (S.card ≤ k) := ⟨hS⟩; simpa [Real.iSup_of_isEmpty] using hB0

private lemma iSup_card_le_nonneg {d k : ℕ} (ξ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ ⨆ (S : Finset (Fin d)) (_ : S.card ≤ k), ∑ i ∈ S, (ξ i) ^ 2 := by
  have h0 : (∅ : Finset (Fin d)).card ≤ k := by simp
  simpa using sum_sq_le_iSup_card_le h0 ξ

private lemma iSup_card_le_eq_sup'_powersetCard {d k : ℕ} (hkd : k ≤ d)
    (hne : (Finset.univ.powersetCard k : Finset (Finset (Fin d))).Nonempty)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    (⨆ (S : Finset (Fin d)) (_ : S.card ≤ k), ∑ i ∈ S, (ξ i) ^ 2) =
      (Finset.univ.powersetCard k).sup' hne fun S ↦ ∑ i ∈ S, (ξ i) ^ 2 := by
  apply le_antisymm
  · refine iSup_card_le_le_of (Finset.le_sup'_of_le _ hne.choose_spec
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) fun S hS ↦ ?_
    obtain ⟨T, hST, hTk⟩ := Finset.exists_superset_card_eq hS (by simpa using hkd)
    have hT : T ∈ (Finset.univ.powersetCard k : Finset (Finset (Fin d))) :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hTk⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hST fun _ _ _ ↦ sq_nonneg _).trans
      (Finset.le_sup' (fun U : Finset (Fin d) ↦ ∑ i ∈ U, (ξ i) ^ 2) hT)
  · exact Finset.sup'_le hne _ fun S hS ↦
      sum_sq_le_iSup_card_le (Finset.mem_powersetCard.mp hS).2.le ξ

private lemma integrable_iSup_card_le_stdGaussian {d k : ℕ} :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        ⨆ (S : Finset (Fin d)) (_ : S.card ≤ k), ∑ i ∈ S, (ξ i) ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin d))
  have hint_norm : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ‖ξ‖ ^ 2) μ := by
    simpa using (ProbabilityTheory.IsGaussian.memLp_id μ 2 ENNReal.ofNat_ne_top).norm.integrable_sq
  have hmeas : Measurable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      ⨆ (S : Finset (Fin d)) (_ : S.card ≤ k), ∑ i ∈ S, (ξ i) ^ 2) :=
    Measurable.iSup fun S ↦ Measurable.iSup fun _ ↦ Finset.measurable_sum S fun i _ ↦
      ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.pow_const 2)
  refine hint_norm.mono' hmeas.aestronglyMeasurable (.of_forall fun ξ ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (iSup_card_le_nonneg ξ)]
  refine iSup_card_le_le_of (sq_nonneg _) fun S _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  exact (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans_eq
    (Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs])

/-- **Lemma `lem:maximal-ineq-norm`**: for $1 \le k \le d$ and
$\xi \sim \mathsf{N}(0, I_d)$,
$\mathbb{E}[\max_{|S| \le k, S \subset [d]} \|\xi_S\|_2^2] \le 6 k \log(e d / k)$. -/
theorem integral_iSup_norm_sq_stdGaussian_le {d k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d) :
    ∫ ξ : EuclideanSpace ℝ (Fin d),
        (⨆ (S : Finset (Fin d)) (_ : S.card ≤ k), ∑ i ∈ S, (ξ i) ^ 2)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) ≤
      6 * (k : ℝ) * Real.log (Real.exp 1 * (d : ℝ) / (k : ℝ)) := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin d))
  let M : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ ↦
    ⨆ (S : Finset (Fin d)) (_ : S.card ≤ k), ∑ i ∈ S, (ξ i) ^ 2
  let P : Finset (Finset (Fin d)) := Finset.univ.powersetCard k
  have hP_ne : P.Nonempty := Finset.powersetCard_nonempty.mpr (by simpa using hkd)
  have hM_eq : ∀ ξ, M ξ = P.sup' hP_ne fun S ↦ ∑ i ∈ S, (ξ i) ^ 2 :=
    fun ξ ↦ iSup_card_le_eq_sup'_powersetCard hkd hP_ne ξ
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ ↦ (1 / 4 : ℝ) * M ξ
  have hf_int : Integrable f μ := integrable_iSup_card_le_stdGaussian.const_mul _
  have hterm : ∀ S ∈ P,
      Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        Real.exp ((1 / 4 : ℝ) * ∑ i ∈ S, (ξ i) ^ 2)) μ ∧
      ∫ ξ : EuclideanSpace ℝ (Fin d),
        Real.exp ((1 / 4 : ℝ) * ∑ i ∈ S, (ξ i) ^ 2) ∂μ = (2 : ℝ) ^ ((k : ℝ) / 2) := by
    intro S hS
    have hSk : S.card = k := (Finset.mem_powersetCard.mp hS).2
    let w : Fin d → ℝ := fun i ↦ if i ∈ S then 1 else 0
    let π := Measure.pi fun _ : Fin d ↦ gaussianReal (0 : ℝ) 1
    have hmem : (1 / 4 : ℝ) ∈ integrableExpSet (fun c : Fin d → ℝ ↦ ∑ j, w j * c j ^ 2) π :=
      (TauCeti.Probability.mem_integrableExpSet_sum_mul_sq_pi_gaussianReal_iff w (1 / 4)).mpr
        fun j ↦ by dsimp [w]; split_ifs <;> norm_num
    have hmgf := TauCeti.Probability.mgf_sum_mul_sq_pi_gaussianReal (ι := Fin d) (w := w)
      (t := (1 / 4 : ℝ)) fun j ↦ by dsimp [w]; split_ifs <;> norm_num
    have hsum_w : ∀ c : Fin d → ℝ, ∑ j : Fin d, w j * c j ^ 2 = ∑ i ∈ S, c i ^ 2 := fun c ↦ by
      simp [w, Finset.sum_ite_mem]
    have hexp_int : Integrable (fun c : Fin d → ℝ ↦
        Real.exp ((1 / 4 : ℝ) * ∑ i ∈ S, c i ^ 2)) π := by
      simpa [integrableExpSet, hsum_w] using hmem
    have hμ_map : μ = π.map (WithLp.toLp 2) := ProbabilityTheory.map_pi_eq_stdGaussian.symm
    have hm_toLp : Measurable (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) :=
      WithLp.measurable_toLp 2 _
    have hm_exp : Measurable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        Real.exp ((1 / 4 : ℝ) * ∑ i ∈ S, (ξ i) ^ 2)) :=
      ((Finset.measurable_sum S fun i _ ↦
        (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.pow_const 2).const_mul _).exp
    have hint_μ : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        Real.exp ((1 / 4 : ℝ) * ∑ i ∈ S, (ξ i) ^ 2)) μ := by
      rw [hμ_map]
      exact (integrable_map_measure hm_exp.aestronglyMeasurable hm_toLp.aemeasurable).mpr hexp_int
    have hprod : ∏ j : Fin d, (1 - 2 * (1 / 4 : ℝ) * w j) ^ (-1 / 2 : ℝ) =
        (2 : ℝ) ^ ((k : ℝ) / 2) := by
      have hfac : ∀ j : Fin d, (1 - 2 * (1 / 4 : ℝ) * w j) ^ (-1 / 2 : ℝ) =
          if j ∈ S then (2 : ℝ) ^ (1 / 2 : ℝ) else 1 := fun j ↦ by
        dsimp [w]; split_ifs
        · rw [show 1 - 2 * (1 / 4 : ℝ) * 1 = (2 : ℝ)⁻¹ by norm_num,
            show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num,
            Real.inv_rpow zero_le_two, Real.rpow_neg (by positivity), inv_inv]
        · norm_num
      simp_rw [hfac, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, hSk,
        ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 2 : ℝ)) k, ← Real.rpow_mul zero_le_two]
      congr 1; ring
    refine ⟨hint_μ, ?_⟩
    rw [hμ_map, integral_map hm_toLp.aemeasurable hm_exp.aestronglyMeasurable]
    change ∫ c : Fin d → ℝ, Real.exp ((1 / 4 : ℝ) * ∑ i ∈ S, c i ^ 2) ∂π = _
    simp_rw [← hsum_w]
    exact hmgf.trans hprod
  have hexp_le : ∀ ξ : EuclideanSpace ℝ (Fin d),
      Real.exp (f ξ) ≤ ∑ S ∈ P, Real.exp ((1 / 4 : ℝ) * ∑ i ∈ S, (ξ i) ^ 2) := fun ξ ↦ by
    dsimp [f]; rw [hM_eq ξ]
    obtain ⟨S, hS, hmax⟩ := P.exists_mem_eq_sup' hP_ne fun S ↦ ∑ i ∈ S, (ξ i) ^ 2
    rw [hmax]
    exact Finset.single_le_sum (f := fun S ↦ Real.exp ((1 / 4 : ℝ) * ∑ i ∈ S, (ξ i) ^ 2))
      (fun _ _ ↦ Real.exp_nonneg _) hS
  have hsum_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      ∑ S ∈ P, Real.exp ((1 / 4 : ℝ) * ∑ i ∈ S, (ξ i) ^ 2)) μ :=
    integrable_finsetSum P fun S hS ↦ (hterm S hS).1
  have hf_cont : Continuous f := by
    have heq : f = fun ξ ↦ (1 / 4 : ℝ) * P.sup' hP_ne fun S ↦ ∑ i ∈ S, (ξ i) ^ 2 :=
      funext fun ξ ↦ by dsimp [f]; rw [hM_eq ξ]
    rw [heq]; fun_prop
  have hexp_f_int : Integrable (fun ξ ↦ Real.exp (f ξ)) μ :=
    hsum_int.mono' (Real.continuous_exp.comp hf_cont).aestronglyMeasurable (.of_forall fun ξ ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact hexp_le ξ)
  have hjensen := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (.of_forall fun _ ↦ Set.mem_univ _) hf_int hexp_f_int
  have hbound_int : ∫ ξ, Real.exp (f ξ) ∂μ ≤ (d.choose k : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2) := by
    refine (integral_mono hexp_f_int hsum_int hexp_le).trans_eq ?_
    rw [integral_finsetSum P fun S hS ↦ (hterm S hS).1]
    simp_rw [Finset.sum_congr rfl fun S hS ↦ (hterm S hS).2, Finset.sum_const, nsmul_eq_mul]
    rw [show P.card = d.choose k by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (lt_of_lt_of_le hk1 hkd)
  have hch_le : (d.choose k : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2) ≤
      (Real.exp 1 * (d : ℝ) / (k : ℝ)) ^ k * (2 : ℝ) ^ ((k : ℝ) / 2) :=
    mul_le_mul_of_nonneg_right (ProbabilityTheory.choose_le_exp_mul_div_pow hk1) (by positivity)
  have hlog := Real.log_le_log (Real.exp_pos _) (hjensen.trans (hbound_int.trans hch_le))
  rw [Real.log_exp, Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_rpow zero_lt_two, show ∫ ξ, f ξ ∂μ = (1 / 4 : ℝ) * ∫ ξ, M ξ ∂μ from
    integral_const_mul _ _] at hlog
  have hlog_ge1 : 1 ≤ Real.log (Real.exp 1 * (d : ℝ) / (k : ℝ)) := by
    refine (Real.le_log_iff_exp_le (by positivity)).mpr ?_
    rw [mul_div_assoc, le_mul_iff_one_le_right (Real.exp_pos 1), one_le_div hk_pos]
    exact_mod_cast hkd
  have hlog2 : 2 * Real.log 2 ≤ 2 * Real.log (Real.exp 1 * (d : ℝ) / (k : ℝ)) := by
    linarith [Real.log_two_lt_d9]
  nlinarith [mul_le_mul_of_nonneg_left hlog2 hk_pos.le]

/-! ### Hard-Sparse MLE Risk Bound and Minimax Rate ($p = 0$, `prop:mle-risk-bound-sparse`(i)) -/

/-- General measurable argmin bound on `hardSparseBall d s`: if every `θhat y` lies in
`hardSparseBall d s` and minimizes `‖y - θ‖`, then
`supRisk θhat (hardSparseBall d s) σ ≤ 48 σ^2 s log(e d / s)`. -/
theorem supRisk_argmin_hardSparseBall_le {d s : ℕ} (hs1 : 1 ≤ s) (hsd : s ≤ d) (σ : ℝ)
    {θhat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hmeas : Measurable θhat)
    (hmem : ∀ y, θhat y ∈ hardSparseBall d s)
    (hmin : ∀ y, ∀ θ ∈ hardSparseBall d s, ‖y - θhat y‖ ≤ ‖y - θ‖) :
    supRisk θhat (hardSparseBall d s) σ ≤
      ENNReal.ofReal (48 * σ ^ 2 * (s : ℝ) * Real.log (Real.exp 1 * (d : ℝ) / (s : ℝ))) := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin d))
  let k : ℕ := min (2 * s) d
  have hk1 : 1 ≤ k := le_min (by omega) (by omega)
  have hkd : k ≤ d := min_le_right _ _
  let M : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ ↦
    ⨆ (S : Finset (Fin d)) (_ : S.card ≤ k), ∑ i ∈ S, (ξ i) ^ 2
  rw [supRisk_def]; refine iSup₂_le fun θ hθ ↦ ?_
  rw [estimatorRisk_eq_lintegral_stdGaussian hmeas θ σ]
  have hpt : ∀ ξ : EuclideanSpace ℝ (Fin d),
      ‖θhat (θ + σ • ξ) - θ‖ ^ 2 ≤ 4 * σ ^ 2 * M ξ := fun ξ ↦ by
    let Δ := θhat (θ + σ • ξ) - θ
    have hvar := norm_sub_sq_le_two_mul_inner σ ξ (hmin (θ + σ • ξ) θ hθ)
    let S : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ Δ i ≠ 0
    have hS_sub : S ⊆ (Finset.univ.filter fun i : Fin d ↦ θhat (θ + σ • ξ) i ≠ 0) ∪
        (Finset.univ.filter fun i : Fin d ↦ θ i ≠ 0) := by
      intro i hi
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
      by_contra hnone; push Not at hnone
      exact hi (by change θhat (θ + σ • ξ) i - θ i = 0; rw [hnone.1, hnone.2, sub_zero])
    have hS_card : S.card ≤ k := by
      refine le_min ((Finset.card_le_card hS_sub).trans ((Finset.card_union_le _ _).trans ?_))
        (by simpa using Finset.card_le_univ S)
      exact (add_le_add (mem_hardSparseBall_iff.mp (hmem _)) (mem_hardSparseBall_iff.mp hθ)).trans
        (by omega)
    have hcs : ⟪ξ, Δ⟫ ^ 2 ≤ (∑ i ∈ S, (ξ i) ^ 2) * ‖Δ‖ ^ 2 := by
      have hin : ⟪ξ, Δ⟫ = ∑ i ∈ S, ξ i * Δ i := by
        rw [PiLp.inner_apply, ← Finset.sum_subset (Finset.subset_univ S)]
        · exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
        · intro i _ hi; simp [show Δ i = 0 by simpa [S] using hi]
      rw [hin]
      refine (Finset.sum_mul_sq_le_sq_mul_sq S ξ Δ).trans
        (mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      rw [EuclideanSpace.norm_sq_eq]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        fun _ _ _ ↦ sq_nonneg _).trans_eq
        (Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs])
    have hsq4 : ‖Δ‖ ^ 2 * ‖Δ‖ ^ 2 ≤ (4 * σ ^ 2 * (∑ i ∈ S, (ξ i) ^ 2)) * ‖Δ‖ ^ 2 := calc
      ‖Δ‖ ^ 2 * ‖Δ‖ ^ 2 = (‖Δ‖ ^ 2) ^ 2 := (sq _).symm
      _ ≤ (2 * σ * ⟪ξ, Δ⟫) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hvar 2
      _ = 4 * σ ^ 2 * ⟪ξ, Δ⟫ ^ 2 := by ring
      _ ≤ 4 * σ ^ 2 * ((∑ i ∈ S, (ξ i) ^ 2) * ‖Δ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = (4 * σ ^ 2 * ∑ i ∈ S, (ξ i) ^ 2) * ‖Δ‖ ^ 2 := by ring
    by_cases hΔ0 : ‖Δ‖ = 0
    · change ‖Δ‖ ^ 2 ≤ _; rw [hΔ0, sq, mul_zero]
      exact mul_nonneg (by positivity) (iSup_card_le_nonneg ξ)
    · exact (le_of_mul_le_mul_right hsq4 (sq_pos_of_ne_zero hΔ0)).trans
        (mul_le_mul_of_nonneg_left (sum_sq_le_iSup_card_le hS_card ξ) (by positivity))
  have hint : Integrable (fun ξ ↦ 4 * σ ^ 2 * M ξ) μ :=
    integrable_iSup_card_le_stdGaussian.const_mul _
  have hmax_le := integral_iSup_norm_sq_stdGaussian_le hk1 hkd
  have hk_log : (k : ℝ) * Real.log (Real.exp 1 * (d : ℝ) / (k : ℝ)) ≤
      2 * (s : ℝ) * Real.log (Real.exp 1 * (d : ℝ) / (s : ℝ)) := by
    have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (lt_of_lt_of_le hs1 hsd)
    rcases le_or_gt (2 * s) d with h2s | h2s
    · have hk_eq : (k : ℝ) = 2 * (s : ℝ) := by dsimp [k]; rw [min_eq_left h2s]; push_cast; rfl
      rw [hk_eq]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
        (div_le_div_of_nonneg_left (by positivity) hs_pos (by linarith))) (by positivity)
    · have hk_eq : (k : ℝ) = (d : ℝ) := by dsimp [k]; rw [min_eq_right h2s.le]
      rw [hk_eq, mul_div_cancel_right₀ _ hd_pos.ne', Real.log_exp, mul_one]
      have hlog1 : 1 ≤ Real.log (Real.exp 1 * (d : ℝ) / (s : ℝ)) := by
        refine (Real.le_log_iff_exp_le (by positivity)).mpr ?_
        rw [mul_div_assoc, le_mul_iff_one_le_right (Real.exp_pos 1), one_le_div hs_pos]
        exact_mod_cast hsd
      exact (by exact_mod_cast h2s.le : (d : ℝ) ≤ 2 * s).trans
        (le_mul_of_one_le_right (by positivity) hlog1)
  calc ∫⁻ ξ, ENNReal.ofReal (‖θhat (θ + σ • ξ) - θ‖ ^ 2) ∂μ
      ≤ ∫⁻ ξ, ENNReal.ofReal (4 * σ ^ 2 * M ξ) ∂μ :=
        lintegral_mono fun ξ ↦ ENNReal.ofReal_le_ofReal (hpt ξ)
    _ = ENNReal.ofReal (4 * σ ^ 2 * ∫ ξ, M ξ ∂μ) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hint
          (.of_forall fun ξ ↦ mul_nonneg (by positivity) (iSup_card_le_nonneg ξ)),
          integral_const_mul]
    _ ≤ ENNReal.ofReal (48 * σ ^ 2 * (s : ℝ) * Real.log (Real.exp 1 * (d : ℝ) / (s : ℝ))) :=
        ENNReal.ofReal_le_ofReal <| by
          have h1 := mul_le_mul_of_nonneg_left hmax_le (show 0 ≤ 4 * σ ^ 2 by positivity)
          have h2 := mul_le_mul_of_nonneg_left hk_log (show 0 ≤ 24 * σ ^ 2 by positivity)
          linarith [show 4 * σ ^ 2 * (6 * (k : ℝ) * Real.log (Real.exp 1 * (d : ℝ) / (k : ℝ))) =
            24 * σ ^ 2 * ((k : ℝ) * Real.log (Real.exp 1 * (d : ℝ) / (k : ℝ))) by ring]

/-- **Proposition `prop:mle-risk-bound-sparse`(i)** ($p = 0$):
for $1 \le s \le d$ and $\sigma \in \mathbb{R}$,
$\mathcal{R}^{\mathsf{MLE}}(\mathsf{B}_0^d(s), \sigma) \le 48 \sigma^2 s \log(e d / s)$. -/
theorem mleRisk_hardSparseBall_le {d s : ℕ} (hs1 : 1 ≤ s) (hsd : s ≤ d) (σ : ℝ) :
    mleRisk (hardSparseBall d s) σ ≤
      ENNReal.ofReal (48 * σ ^ 2 * (s : ℝ) * Real.log (Real.exp 1 * (d : ℝ) / (s : ℝ))) := by
  have hne : (hardSparseBall d s).Nonempty := ⟨0, zero_mem_hardSparseBall⟩
  have hcl : IsClosed (hardSparseBall d s) := hardSparseBall_def d s ▸ isClosed_lpBall d 0 s
  rw [mleRisk_def]
  exact supRisk_argmin_hardSparseBall_le hs1 hsd σ (measurable_mleProj _)
    (mleProj_mem hne hcl) (norm_sub_mleProj_le hne hcl)

/-- Minimax upper bound for the hard-sparse ball `hardSparseBall d s` (`eqn:minimax-risk-p-0`). -/
theorem minimaxMSE_hardSparseBall_upper {d s : ℕ} (hs1 : 1 ≤ s) (hsd : s ≤ d) (σ : ℝ) :
    minimaxMSE (hardSparseBall d s) σ ≤
      ENNReal.ofReal (48 * σ ^ 2 * (s : ℝ) * Real.log (Real.exp 1 * (d : ℝ) / (s : ℝ))) :=
  (minimaxMSE_le_mleRisk _ σ).trans (mleRisk_hardSparseBall_le hs1 hsd σ)

/-- Two-sided minimax rate for the hard-sparse ball `hardSparseBall d s`
(`eqn:minimax-risk-p-0`):
$\frac{1}{868} \sigma^2 s \log(e d / s) \le \mathcal{M}(\mathsf{B}_0^d(s), \sigma) \le
48 \sigma^2 s \log(e d / s)$. -/
theorem eqn_minimax_risk_p_zero {d s : ℕ} (hs1 : 1 ≤ s) (hsd : s ≤ d) {σ : ℝ} (hσ : 0 < σ) :
    ENNReal.ofReal ((1 / 868 : ℝ) * (σ ^ 2 * (s : ℝ) * Real.log (Real.exp 1 * d / s))) ≤
        minimaxMSE (hardSparseBall d s) σ ∧
      minimaxMSE (hardSparseBall d s) σ ≤
        ENNReal.ofReal (48 * σ ^ 2 * (s : ℝ) * Real.log (Real.exp 1 * (d : ℝ) / (s : ℝ))) :=
  ⟨minimaxMSE_hardSparseBall_lower hs1 hsd hσ, minimaxMSE_hardSparseBall_upper hs1 hsd σ⟩

/-! ### Weakly-Sparse Localization Objects ($p \in (0, 1)$) -/

/-- The localized weakly-sparse set $\mathcal{C}_d(p, \varepsilon) =
\{x \in \mathbb{R}^d : \|x\|_p^p \le 2, \, \|x\|_2 \le \varepsilon\}$. -/
def localSparseSet (d : ℕ) (p ε : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | lpNorm (ENNReal.ofReal p) x ^ p ≤ 2 ∧ ‖x‖ ≤ ε}

lemma localSparseSet_def (d : ℕ) (p ε : ℝ) :
    localSparseSet d p ε = {x | lpNorm (ENNReal.ofReal p) x ^ p ≤ 2 ∧ ‖x‖ ≤ ε} := by rfl

@[simp]
lemma mem_localSparseSet_iff {d : ℕ} {p ε : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ localSparseSet d p ε ↔ lpNorm (ENNReal.ofReal p) x ^ p ≤ 2 ∧ ‖x‖ ≤ ε := by rfl

lemma neg_localSparseSet (d : ℕ) (p ε : ℝ) : -localSparseSet d p ε = localSparseSet d p ε := by
  ext x; simp [Set.mem_neg]

lemma zero_mem_localSparseSet {d : ℕ} {p : ℝ} (hp : 0 < p) {ε : ℝ} (hε : 0 ≤ ε) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ localSparseSet d p ε := by
  simp [Real.zero_rpow hp.ne', hε]

lemma localSparseSet_subset_closedBall (d : ℕ) (p ε : ℝ) :
    localSparseSet d p ε ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ε := fun _ hx ↦ by
  simpa [Metric.mem_closedBall, dist_zero_right] using (mem_localSparseSet_iff.mp hx).2

/-- The localized Gaussian supremum $\Phi_{p, \varepsilon}(\xi) =
\sup_{x \in \mathcal{C}_d(p, \varepsilon)} \langle x, \xi \rangle$. -/
noncomputable def localSparseSup {d : ℕ} (p ε : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  localSupremum (localSparseSet d p ε) ξ

lemma localSparseSup_def {d : ℕ} (p ε : ℝ) :
    localSparseSup (d := d) p ε = fun ξ ↦ localSupremum (localSparseSet d p ε) ξ := by rfl

@[simp]
lemma localSparseSup_apply {d : ℕ} (p ε : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    localSparseSup p ε ξ = localSupremum (localSparseSet d p ε) ξ := by rfl

lemma localSparseSup_nonneg {d : ℕ} {p : ℝ} (hp : 0 < p) {ε : ℝ} (hε : 0 ≤ ε)
    (ξ : EuclideanSpace ℝ (Fin d)) : 0 ≤ localSparseSup p ε ξ :=
  localSparseSup_apply p ε ξ ▸ localSupremum_nonneg_of_zero_mem
    (zero_mem_localSparseSet hp hε) (localSparseSet_subset_closedBall d p ε) ξ

lemma lipschitzWith_localSparseSup {d : ℕ} (p : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    LipschitzWith ⟨ε, hε⟩ (localSparseSup (d := d) p ε) :=
  lipschitzWith_localSupremum_of_subset_closedBall hε (localSparseSet_subset_closedBall d p ε)

lemma memLp_two_localSparseSup {d : ℕ} (p : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    MemLp (localSparseSup (d := d) p ε) 2 (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
  memLp_two_of_lipschitzWith (lipschitzWith_localSparseSup p hε)

/-- The weakly-sparse variational complexity
$[\varepsilon_p(\sigma)]^2 = \inf_{\varepsilon > 0} \{\varepsilon^2 +
\frac{\sigma^2}{\varepsilon^2} \mathbb{E}[\Phi_{p, \varepsilon}(\xi)^2]\}$. -/
noncomputable def epsSparseSq (d : ℕ) (p σ : ℝ) : ℝ :=
  sInf {v : ℝ | ∃ ε > 0, v = ε ^ 2 + (σ ^ 2 / ε ^ 2) *
    ∫ ξ, (localSparseSup (d := d) p ε ξ) ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))}

lemma epsSparseSq_def (d : ℕ) (p σ : ℝ) :
    epsSparseSq d p σ = sInf {v : ℝ | ∃ ε > 0, v = ε ^ 2 + (σ ^ 2 / ε ^ 2) *
      ∫ ξ, (localSparseSup (d := d) p ε ξ) ^ 2
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))} := by rfl

/-- The $p$-th order convex hull $\mathrm{conv}_p(T)$ of a set $T$, consisting of sums
$\sum_{j=1}^m \lambda_j t_j$ with $t_j \in T$, $\lambda_j \ge 0$, and
$\sum_{j=1}^m \lambda_j^p = 1$. -/
def pConvHull {E : Type*} [AddCommMonoid E] [Module ℝ E] (p : ℝ) (T : Set E) : Set E :=
  {x | ∃ (m : ℕ) (lam : Fin m → ℝ) (t : Fin m → E),
    (∀ j, 0 ≤ lam j) ∧ (∑ j : Fin m, lam j ^ p = 1) ∧ (∀ j, t j ∈ T) ∧
      x = ∑ j : Fin m, lam j • t j}

lemma pConvHull_def {E : Type*} [AddCommMonoid E] [Module ℝ E] (p : ℝ) (T : Set E) :
    pConvHull p T = {x | ∃ (m : ℕ) (lam : Fin m → ℝ) (t : Fin m → E),
      (∀ j, 0 ≤ lam j) ∧ (∑ j : Fin m, lam j ^ p = 1) ∧ (∀ j, t j ∈ T) ∧
        x = ∑ j : Fin m, lam j • t j} := by rfl

@[simp]
lemma mem_pConvHull_iff {E : Type*} [AddCommMonoid E] [Module ℝ E] {p : ℝ} {T : Set E} {x : E} :
    x ∈ pConvHull p T ↔ ∃ (m : ℕ) (lam : Fin m → ℝ) (t : Fin m → E),
      (∀ j, 0 ≤ lam j) ∧ (∑ j : Fin m, lam j ^ p = 1) ∧ (∀ j, t j ∈ T) ∧
        x = ∑ j : Fin m, lam j • t j := by rfl

lemma subset_pConvHull {E : Type*} [AddCommMonoid E] [Module ℝ E] (p : ℝ) (T : Set E) :
    T ⊆ pConvHull p T := fun t ht ↦
  ⟨1, fun _ ↦ 1, fun _ ↦ t, fun _ ↦ zero_le_one, by simp, fun _ ↦ ht, by simp⟩

/-! ### Weakly-Sparse MLE and Argmin Bound (`lem:weak-sparse-upper-mle-bound`) -/

/-- **Lemma `lem:weak-sparse-upper-mle-bound`** (general measurable argmin selector form):
for $p \in (0, 1)$, any measurable selector $\hat{\theta}$ taking values in $\mathsf{B}_p^d$
and minimizing $\|y - \theta\|_2$ over $\mathsf{B}_p^d$ satisfies
$\sup_{\theta^\star \in \mathsf{B}_p^d} \mathbb{E}[\|\hat{\theta}(Y) - \theta^\star\|_2^2] \le
4 \min\{\sigma^2 d, \, 1, \, \varepsilon_p(\sigma)^2\}$. -/
theorem supRisk_argmin_unitLpBall_le_epsSparseSq_min {d : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (σ : ℝ) {θhat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hmeas : Measurable θhat)
    (hmem : ∀ y, θhat y ∈ unitLpBall d (ENNReal.ofReal p))
    (hmin : ∀ y, ∀ θ ∈ unitLpBall d (ENNReal.ofReal p), ‖y - θhat y‖ ≤ ‖y - θ‖) :
    supRisk θhat (unitLpBall d (ENNReal.ofReal p)) σ ≤
      ENNReal.ofReal (4 * min (σ ^ 2 * (d : ℝ)) (min 1 (epsSparseSq d p σ))) := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin d))
  have hp0_e : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hp2_e : ENNReal.ofReal p ≤ 2 := by
    rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hnoise : supRisk θhat (unitLpBall d (ENNReal.ofReal p)) σ ≤
      ENNReal.ofReal (4 * (σ ^ 2 * (d : ℝ))) := by
    rw [supRisk_def]; refine iSup₂_le fun θ hθ ↦ ?_
    rw [estimatorRisk_eq_lintegral_stdGaussian hmeas θ σ]
    calc ∫⁻ ξ, ENNReal.ofReal (‖θhat (θ + σ • ξ) - θ‖ ^ 2) ∂μ
        ≤ ∫⁻ ξ, ENNReal.ofReal (4 * σ ^ 2) * ENNReal.ofReal (‖ξ‖ ^ 2) ∂μ :=
          lintegral_mono fun ξ ↦ by
            have htri : ‖θhat (θ + σ • ξ) - θ‖ ≤ 2 * ‖σ • ξ‖ := by
              have hopt := hmin (θ + σ • ξ) θ hθ
              rw [show (θ + σ • ξ) - θ = σ • ξ by abel] at hopt
              calc ‖θhat (θ + σ • ξ) - θ‖
                  = ‖(σ • ξ) - ((θ + σ • ξ) - θhat (θ + σ • ξ))‖ := by congr 1; abel
                _ ≤ ‖σ • ξ‖ + ‖(θ + σ • ξ) - θhat (θ + σ • ξ)‖ := norm_sub_le _ _
                _ ≤ ‖σ • ξ‖ + ‖σ • ξ‖ := add_le_add_right hopt _
                _ = 2 * ‖σ • ξ‖ := (two_mul _).symm
            have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
            rw [mul_pow, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hsq
            rw [← ENNReal.ofReal_mul (by positivity)]
            exact ENNReal.ofReal_le_ofReal (hsq.trans_eq (by ring))
      _ = ENNReal.ofReal (4 * σ ^ 2) * ∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ 2) ∂μ :=
          lintegral_const_mul _ ((continuous_norm.pow 2).measurable.ennreal_ofReal)
      _ = ENNReal.ofReal (4 * (σ ^ 2 * (d : ℝ))) := by
          rw [lintegral_ofReal_norm_sq_stdGaussian, ← ENNReal.ofReal_natCast d,
            ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have hdiam : supRisk θhat (unitLpBall d (ENNReal.ofReal p)) σ ≤ ENNReal.ofReal (4 * 1) := by
    rw [supRisk_def]; refine iSup₂_le fun θ hθ ↦ ?_; rw [estimatorRisk_def]
    refine (lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal ?_).trans_eq
      (by rw [lintegral_const, measure_univ, mul_one])
    have h1 := (norm_le_lpNorm_of_le_two hp0_e hp2_e (θhat y)).trans
      (mem_unitLpBall_iff.mp (hmem y))
    have h2 := (norm_le_lpNorm_of_le_two hp0_e hp2_e θ).trans (mem_unitLpBall_iff.mp hθ)
    exact (pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sub_le (θhat y) θ).trans (by linarith : ‖θhat y‖ + ‖θ‖ ≤ 2)) 2).trans_eq
      (by norm_num)
  let S : Set ℝ := {v : ℝ | ∃ ε > 0, v = ε ^ 2 + (σ ^ 2 / ε ^ 2) *
    ∫ ξ, (localSparseSup (d := d) p ε ξ) ^ 2 ∂μ}
  have hS_ne : S.Nonempty := ⟨_, 1, zero_lt_one, rfl⟩
  have hS_bd : ∀ v ∈ S, supRisk θhat (unitLpBall d (ENNReal.ofReal p)) σ ≤
      ENNReal.ofReal (4 * v) := by
    rintro v ⟨ε, hε, rfl⟩
    rw [supRisk_def]; refine iSup₂_le fun θ hθ ↦ ?_
    rw [estimatorRisk_eq_lintegral_stdGaussian hmeas θ σ]
    have hint_sq := (memLp_two_localSparseSup (d := d) p hε.le).integrable_sq
    have hint_rhs : Integrable (fun ξ ↦
        4 * (ε ^ 2 + (σ ^ 2 / ε ^ 2) * (localSparseSup (d := d) p ε ξ) ^ 2)) μ :=
      ((integrable_const _).add (hint_sq.const_mul _)).const_mul _
    have hpt : ∀ ξ : EuclideanSpace ℝ (Fin d), ‖θhat (θ + σ • ξ) - θ‖ ^ 2 ≤
        4 * (ε ^ 2 + (σ ^ 2 / ε ^ 2) * (localSparseSup (d := d) p ε ξ) ^ 2) := fun ξ ↦ by
      let Δ := θhat (θ + σ • ξ) - θ
      rcases le_or_gt ‖Δ‖ ε with hle | hgt
      · have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
        have hn := mul_nonneg (by positivity : 0 ≤ σ ^ 2 / ε ^ 2) (sq_nonneg (localSparseSup p ε ξ))
        nlinarith [sq_nonneg ε]
      · have hΔ_pos : 0 < ‖Δ‖ := lt_trans hε hgt
        have hvar := norm_sub_sq_le_two_mul_inner σ ξ (hmin (θ + σ • ξ) θ hθ)
        let u : EuclideanSpace ℝ (Fin d) := (ε / ‖Δ‖) • Δ
        have hu_norm : ‖u‖ ≤ ε := by
          dsimp [u]
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg hε.le hΔ_pos.le),
            div_mul_cancel₀ _ hΔ_pos.ne']
        have hu_p : lpNorm (ENNReal.ofReal p) u ^ p ≤ 2 := by
          have hscp : (ε / ‖Δ‖) ^ p ≤ 1 := Real.rpow_le_one (div_nonneg hε.le hΔ_pos.le)
            ((div_le_one hΔ_pos).mpr hgt.le) hp0.le
          have hΔ_p : lpNorm (ENNReal.ofReal p) Δ ^ p ≤ 2 := by
            have hadd := lpNorm_rpow_add_le hp0 hp1.le (θhat (θ + σ • ξ)) (-θ)
            rw [← sub_eq_add_neg, lpNorm_neg] at hadd
            have h1p := Real.rpow_le_one (lpNorm_nonneg _ _)
              (mem_unitLpBall_iff.mp (hmem (θ + σ • ξ))) hp0.le
            have h2p := Real.rpow_le_one (lpNorm_nonneg _ _) (mem_unitLpBall_iff.mp hθ) hp0.le
            exact hadd.trans (by linarith)
          dsimp [u]
          rw [lpNorm_smul_of_ne_zero hp0_e, abs_of_nonneg (div_nonneg hε.le hΔ_pos.le),
            Real.mul_rpow (div_nonneg hε.le hΔ_pos.le) (lpNorm_nonneg _ _)]
          exact (mul_le_mul hscp hΔ_p (Real.rpow_nonneg (lpNorm_nonneg _ _) _) zero_le_one).trans_eq
            (one_mul 2)
        have habs : |⟪u, ξ⟫| ≤ localSparseSup p ε ξ :=
          localSparseSup_apply p ε ξ ▸ abs_inner_le_localSupremum_of_neg_eq
            (neg_localSparseSet d p ε) (localSparseSet_subset_closedBall d p ε)
            (mem_localSparseSet_iff.mpr ⟨hu_p, hu_norm⟩) ξ
        have hstep : ‖Δ‖ ^ 2 ≤ (2 * |σ| * (‖Δ‖ / ε)) * localSparseSup p ε ξ := by
          have hin : ⟪ξ, Δ⟫ = (‖Δ‖ / ε) * ⟪u, ξ⟫ := by
            dsimp [u]; rw [inner_smul_left, conj_trivial, real_inner_comm]
            field_simp [hε.ne', hΔ_pos.ne']
          calc ‖Δ‖ ^ 2 ≤ 2 * σ * ((‖Δ‖ / ε) * ⟪u, ξ⟫) := hin ▸ hvar
            _ ≤ |2 * σ * (‖Δ‖ / ε)| * |⟪u, ξ⟫| :=
                (le_abs_self _).trans (by rw [← abs_mul]; ring_nf; rfl)
            _ = (2 * |σ| * (‖Δ‖ / ε)) * |⟪u, ξ⟫| := by
                rw [abs_mul, abs_mul, abs_two, abs_of_nonneg (div_nonneg hΔ_pos.le hε.le)]
            _ ≤ (2 * |σ| * (‖Δ‖ / ε)) * localSparseSup p ε ξ :=
                mul_le_mul_of_nonneg_left habs (by positivity)
        have hlin : ‖Δ‖ ≤ 2 * (|σ| / ε) * localSparseSup p ε ξ :=
          le_of_mul_le_mul_left ((sq ‖Δ‖).symm.trans_le (hstep.trans_eq (by ring))) hΔ_pos
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hlin 2
        rw [mul_pow, mul_pow, div_pow, sq_abs] at hsq
        nlinarith [sq_nonneg ε]
    calc ∫⁻ ξ, ENNReal.ofReal (‖θhat (θ + σ • ξ) - θ‖ ^ 2) ∂μ
        ≤ ∫⁻ ξ, ENNReal.ofReal
            (4 * (ε ^ 2 + (σ ^ 2 / ε ^ 2) * (localSparseSup (d := d) p ε ξ) ^ 2)) ∂μ :=
          lintegral_mono fun ξ ↦ ENNReal.ofReal_le_ofReal (hpt ξ)
      _ = ENNReal.ofReal
            (4 * (ε ^ 2 + (σ ^ 2 / ε ^ 2) * ∫ ξ, (localSparseSup (d := d) p ε ξ) ^ 2 ∂μ)) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hint_rhs (.of_forall fun _ ↦ by positivity),
            integral_const_mul, integral_add (integrable_const _) (hint_sq.const_mul _),
            integral_const, probReal_univ, one_smul, integral_const_mul]
  have hne_top : supRisk θhat (unitLpBall d (ENNReal.ofReal p)) σ ≠ ⊤ :=
    let ⟨v₀, hv₀⟩ := hS_ne; ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hS_bd v₀ hv₀)
  have heps : supRisk θhat (unitLpBall d (ENNReal.ofReal p)) σ ≤
      ENNReal.ofReal (4 * epsSparseSq d p σ) := by
    have hcsInf : (supRisk θhat (unitLpBall d (ENNReal.ofReal p)) σ).toReal / 4 ≤
        epsSparseSq d p σ := by
      rw [epsSparseSq_def]; refine le_csInf hS_ne fun v hv ↦ ?_
      have hle_r := (ENNReal.toReal_le_toReal hne_top ENNReal.ofReal_ne_top).mpr (hS_bd v hv)
      have hv_nn : 0 ≤ v := by rcases hv with ⟨ε, _, rfl⟩; positivity
      rw [ENNReal.toReal_ofReal (by positivity)] at hle_r; linarith
    exact (ENNReal.ofReal_toReal hne_top).symm.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
  rw [mul_min_of_nonneg _ _ (by norm_num), mul_min_of_nonneg _ _ (by norm_num),
    ENNReal.ofReal_min, ENNReal.ofReal_min]
  exact le_min hnoise (le_min hdiam heps)

/-- **Lemma `lem:weak-sparse-upper-mle-bound`** (MLE projection specialization):
for $p \in (0, 1)$, $\mathcal{R}^{\mathsf{MLE}}(\mathsf{B}_p^d, \sigma) \le
4 \min\{\sigma^2 d, \, 1, \, \varepsilon_p(\sigma)^2\}$. -/
theorem mleRisk_unitLpBall_le_epsSparseSq_min {d : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (σ : ℝ) :
    mleRisk (unitLpBall d (ENNReal.ofReal p)) σ ≤
      ENNReal.ofReal (4 * min (σ ^ 2 * (d : ℝ)) (min 1 (epsSparseSq d p σ))) := by
  have hne : (unitLpBall d (ENNReal.ofReal p)).Nonempty := ⟨0, zero_mem_unitLpBall _⟩
  have hcl : IsClosed (unitLpBall d (ENNReal.ofReal p)) :=
    unitLpBall_def _ _ ▸ isClosed_lpBall d (ENNReal.ofReal p) 1
  rw [mleRisk_def]
  exact supRisk_argmin_unitLpBall_le_epsSparseSq_min hp0 hp1 σ (measurable_mleProj _)
    (mleProj_mem hne hcl) (norm_sub_mleProj_le hne hcl)

/-! ### Coordinate Sorting, Block Decomposition, and `lem:bound-on-loc-complexity` -/

private lemma blockCount_bounds {d s : ℕ} (hs1 : 1 ≤ s) (hsd : s ≤ d) :
    let m := (d + s - 1) / s
    1 ≤ m ∧ (m - 1) * s < d ∧ d ≤ m * s := by
  intro m
  have hm1 : 1 ≤ m := Nat.div_pos (by omega) hs1
  have hlt : d + s - 1 < s * (m + 1) := Nat.lt_mul_div_succ (d + s - 1) hs1
  have hdm : d ≤ m * s := by
    have : s * (m + 1) = m * s + s := by ring
    omega
  have hm_lt : (m - 1) * s < d := by
    have hle : m * s ≤ d + s - 1 := Nat.div_mul_le_self (d + s - 1) s
    have hmul : m * s = (m - 1) * s + s := by
      conv_lhs => rw [← Nat.sub_add_cancel hm1, Nat.add_mul, one_mul]
    have hd1 : 1 ≤ d := le_trans hs1 hsd
    rw [hmul] at hle; omega
  exact ⟨hm1, hm_lt, hdm⟩

private lemma sortedBlock_sum_norm_le_lpNorm_rpow {d s : ℕ} (hs1 : 1 ≤ s) (hsd : s ≤ d)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (x : EuclideanSpace ℝ (Fin d)) :
    let m := (d + s - 1) / s
    let perm := Tuple.sortDesc fun i : Fin d ↦ |x i|
    let I : Fin m → Finset (Fin d) := fun k ↦
      (Finset.univ.filter fun j : Fin d ↦ (j : ℕ) / s = (k : ℕ)).image perm
    (∀ k : Fin m, (I k).card ≤ s) ∧
    (∑ k : Fin m, blockRestrict (I k) x = x) ∧
    (∑ k : Fin m, ‖blockRestrict (I k) x‖) ≤
      ‖x‖ + ‖x‖ ^ (1 - p) * (s : ℝ) ^ (p / 2 - 1) * ∑ i : Fin d, |x i| ^ p := by
  intro m perm I
  obtain ⟨hm1, hm_lt, hdm⟩ := blockCount_bounds hs1 hsd
  have hanti : Antitone fun j : Fin d ↦ |x (perm j)| := Tuple.antitone_sortDesc fun i ↦ |x i|
  have hI_card : ∀ k : Fin m, (I k).card ≤ s := fun k ↦ by
    refine Finset.card_image_le.trans ?_
    have hinj : Set.InjOn (fun j : Fin d ↦ (j : ℕ) % s)
        (Finset.univ.filter fun j : Fin d ↦ (j : ℕ) / s = (k : ℕ) : Finset (Fin d)) := by
      intro a ha b hb hab
      dsimp only at hab
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
      ext; rw [← Nat.div_add_mod a s, ← Nat.div_add_mod b s, ha, hb, hab]
    have hmap : ((Finset.univ.filter fun j : Fin d ↦ (j : ℕ) / s = (k : ℕ)).image
        (fun j : Fin d ↦ ⟨(j : ℕ) % s, Nat.mod_lt j hs1⟩ : Fin d → Fin s)).card ≤ s :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin s)
    exact (Finset.card_image_of_injOn fun a ha b hb h ↦
      hinj ha hb (congrArg Fin.val h)).symm.le.trans hmap
  have hI_full : ∀ k : Fin m, (k : ℕ) + 1 < m → (I k).card = s := fun k hk ↦ by
    have hk_lt : (k : ℕ) * s + s ≤ d := by
      have : ((k : ℕ) + 1) * s ≤ (m - 1) * s := Nat.mul_le_mul_right s (by omega)
      linarith
    have hbij : (Finset.univ.filter fun j : Fin d ↦ (j : ℕ) / s = (k : ℕ)).card = s :=
      Finset.card_eq_of_equiv_fin (Equiv.ofBijective
        (fun j ↦ ⟨(j.1 : ℕ) % s, Nat.mod_lt j.1 hs1⟩) ⟨fun a b h ↦ by
          dsimp only at h
          have hmod : (a.1 : ℕ) % s = (b.1 : ℕ) % s := congrArg Fin.val h
          have ha := (Finset.mem_filter.mp a.2).2; have hb := (Finset.mem_filter.mp b.2).2
          ext; rw [← Nat.div_add_mod a.1 s, ← Nat.div_add_mod b.1 s, ha, hb, hmod],
          fun r ↦ ⟨⟨⟨(k : ℕ) * s + r.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa using show ((k : ℕ) * s + (r : ℕ)) / s = (k : ℕ) by
              rw [Nat.mul_comm, Nat.mul_add_div hs1, Nat.div_eq_of_lt r.2, add_zero]⟩⟩,
            by ext; simp [Nat.mod_eq_of_lt r.2]⟩⟩)
    rw [Finset.card_image_of_injective _ perm.injective, hbij]
  have hI_disj : Pairwise (fun k₁ k₂ : Fin m ↦ Disjoint (I k₁) (I k₂)) := fun k₁ k₂ hne ↦ by
    dsimp only; rw [Finset.disjoint_left]; intro i hi₁ hi₂
    rcases Finset.mem_image.mp hi₁ with ⟨j₁, hj₁, rfl⟩
    rcases Finset.mem_image.mp hi₂ with ⟨j₂, hj₂, heq⟩
    have hj : j₂ = j₁ := perm.injective heq; subst hj
    exact hne (Fin.ext ((Finset.mem_filter.mp hj₁).2.symm.trans (Finset.mem_filter.mp hj₂).2))
  have hI_cover : Finset.univ.biUnion I = (Finset.univ : Finset (Fin d)) := by
    ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    let j := perm.symm i
    exact ⟨⟨(j : ℕ) / s, (Nat.div_lt_iff_lt_mul hs1).mpr (lt_of_lt_of_le j.2 hdm)⟩,
      Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
        perm.apply_symm_apply i⟩⟩
  have hsum_vec : ∑ k : Fin m, blockRestrict (I k) x = x := by
    ext i; rw [WithLp.ofLp_sum, Finset.sum_apply]
    obtain ⟨k₀, -, hk₀⟩ := Finset.mem_biUnion.mp (hI_cover ▸ Finset.mem_univ i)
    rw [Finset.sum_eq_single k₀]
    · simp [blockRestrict_apply, hk₀]
    · intro k _ hk; simp [blockRestrict_apply, Finset.disjoint_left.mp (hI_disj hk.symm) hk₀]
    · intro h; exact absurd (Finset.mem_univ k₀) h
  have hblock_le : ∀ k : Fin m, ‖blockRestrict (I k) x‖ ≤ ‖x‖ := fun k ↦ by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg x)]
    refine Real.sqrt_le_sqrt ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_le_sum fun i _ ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, blockRestrict_apply]
      split_ifs <;> simp [sq_nonneg]
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
  have hstep_p : ∀ (k : Fin m) (hk : (k : ℕ) + 1 < m),
      ‖blockRestrict (I ⟨(k : ℕ) + 1, hk⟩) x‖ ^ p ≤
        (s : ℝ) ^ (p / 2 - 1) * ∑ j ∈ I k, |x j| ^ p := fun k hk ↦ by
    let k' : Fin m := ⟨(k : ℕ) + 1, hk⟩
    have havg : ∀ i ∈ I k', |x i| ^ p ≤ (∑ j ∈ I k, |x j| ^ p) / (s : ℝ) := fun i hi ↦ by
      rcases Finset.mem_image.mp hi with ⟨a, ha, rfl⟩
      have ha_k : (a : ℕ) / s = (k : ℕ) + 1 := (Finset.mem_filter.mp ha).2
      have hsum_le : ∑ _ ∈ I k, |x (perm a)| ^ p ≤ ∑ j ∈ I k, |x j| ^ p :=
        Finset.sum_le_sum fun j hj ↦ by
          rcases Finset.mem_image.mp hj with ⟨b, hb, rfl⟩
          have hb_k : (b : ℕ) / s = (k : ℕ) := (Finset.mem_filter.mp hb).2
          have hba : b ≤ a := by
            change (b : ℕ) ≤ (a : ℕ)
            have h1 := Nat.div_mul_le_self (a : ℕ) s
            have h2 := Nat.lt_mul_div_succ (b : ℕ) hs1
            rw [ha_k] at h1; rw [hb_k, mul_comm s] at h2; omega
          exact Real.rpow_le_rpow (abs_nonneg _) (hanti hba) hp0.le
      rw [Finset.sum_const, nsmul_eq_mul, hI_full k hk] at hsum_le
      exact (le_div_iff₀ hs_pos).mpr (by linarith)
    have hsq : ‖blockRestrict (I k') x‖ ^ 2 ≤
        (s : ℝ) * ((∑ j ∈ I k, |x j| ^ p) / (s : ℝ)) ^ (2 / p) := by
      rw [norm_sq_blockRestrict]
      have hterm : ∀ i ∈ I k', |x i| ^ 2 ≤ ((∑ j ∈ I k, |x j| ^ p) / (s : ℝ)) ^ (2 / p) :=
        fun i hi ↦ by
          have := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) (havg i hi)
            (by positivity : 0 ≤ (2 : ℝ) / p)
          rwa [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hp0.ne',
            show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast] at this
      exact (Finset.sum_le_sum hterm).trans (by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hI_card k') (by positivity))
    have hrpow := Real.rpow_le_rpow (sq_nonneg _) hsq (by positivity : 0 ≤ p / 2)
    rw [← Real.rpow_natCast (‖blockRestrict (I k') x‖) 2,
      ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat, show 2 * (p / 2) = p by ring,
      Real.mul_rpow hs_pos.le (Real.rpow_nonneg (by positivity) _),
      ← Real.rpow_mul (by positivity : 0 ≤ (∑ j ∈ I k, |x j| ^ p) / (s : ℝ)),
      show (2 / p) * (p / 2) = 1 by field_simp [hp0.ne'], Real.rpow_one] at hrpow
    refine hrpow.trans_eq ?_
    rw [div_eq_mul_inv _ (s : ℝ), ← Real.rpow_neg_one (s : ℝ), mul_left_comm,
      ← Real.rpow_add hs_pos, mul_comm, ← sub_eq_add_neg]
  have hsum_tail : ∑ k : Fin m, ‖blockRestrict (I k) x‖ ≤
      ‖x‖ + ‖x‖ ^ (1 - p) * (s : ℝ) ^ (p / 2 - 1) * ∑ i : Fin d, |x i| ^ p := by
    let k0 : Fin m := ⟨0, hm1⟩
    rw [← Finset.add_sum_erase Finset.univ (fun k ↦ ‖blockRestrict (I k) x‖)
      (Finset.mem_univ k0)]
    refine add_le_add (hblock_le k0) ?_
    have hsplit : ∀ k ∈ Finset.univ.erase k0, ‖blockRestrict (I k) x‖ ≤
        ‖x‖ ^ (1 - p) * ((s : ℝ) ^ (p / 2 - 1) *
          ∑ j ∈ I ⟨(k : ℕ) - 1, by omega⟩, |x j| ^ p) := fun k hk ↦ by
      have hk_ne : k ≠ k0 := (Finset.mem_erase.mp hk).1
      have hk_pos : 0 < (k : ℕ) := Nat.pos_of_ne_zero fun h0 ↦ hk_ne (Fin.ext h0)
      have h1 : ‖blockRestrict (I k) x‖ ≤
          ‖x‖ ^ (1 - p) * ‖blockRestrict (I k) x‖ ^ p := by
        by_cases h0 : ‖blockRestrict (I k) x‖ = 0
        · rw [h0]; positivity
        · calc ‖blockRestrict (I k) x‖
              = ‖blockRestrict (I k) x‖ ^ (1 - p + p) := by rw [sub_add_cancel, Real.rpow_one]
            _ = ‖blockRestrict (I k) x‖ ^ (1 - p) * ‖blockRestrict (I k) x‖ ^ p :=
                Real.rpow_add (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)) _ _
            _ ≤ ‖x‖ ^ (1 - p) * ‖blockRestrict (I k) x‖ ^ p :=
                mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow (norm_nonneg _) (hblock_le k) (sub_nonneg.mpr hp1))
                  (Real.rpow_nonneg (norm_nonneg _) p)
      have hk_lt : (k : ℕ) - 1 + 1 < m := by omega
      have h2 := hstep_p ⟨(k : ℕ) - 1, by omega⟩ hk_lt
      rw [show (⟨(k : ℕ) - 1 + 1, hk_lt⟩ : Fin m) = k by ext; exact Nat.sub_add_cancel hk_pos]
        at h2
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (norm_nonneg _) _))
    refine (Finset.sum_le_sum hsplit).trans ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have hinj : Set.InjOn (fun k : Fin m ↦ (⟨(k : ℕ) - 1, by omega⟩ : Fin m))
        (Finset.univ.erase k0 : Finset (Fin m)) := fun a ha b hb hab ↦ by
      have ha0 : 0 < (a : ℕ) := Nat.pos_of_ne_zero fun h0 ↦ (Finset.mem_erase.mp ha).1 (Fin.ext h0)
      have hb0 : 0 < (b : ℕ) := Nat.pos_of_ne_zero fun h0 ↦ (Finset.mem_erase.mp hb).1 (Fin.ext h0)
      ext; have := congrArg Fin.val hab; simp at this; omega
    have hsum_img : ∑ k ∈ Finset.univ.erase k0, ∑ j ∈ I ⟨(k : ℕ) - 1, by omega⟩, |x j| ^ p ≤
        ∑ i : Fin d, |x i| ^ p := by
      rw [← Finset.sum_image (g := fun k : Fin m ↦ (⟨(k : ℕ) - 1, by omega⟩ : Fin m))
        (f := fun k ↦ ∑ j ∈ I k, |x j| ^ p) hinj]
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _).trans_eq ?_
      rw [← Finset.sum_biUnion (fun a _ b _ hab ↦ hI_disj hab), hI_cover]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_img
      (Real.rpow_nonneg hs_pos.le _)) (Real.rpow_nonneg (norm_nonneg _) _)).trans_eq
      (mul_assoc _ _ _).symm
  exact ⟨hI_card, hsum_vec, hsum_tail⟩

private lemma mem_smul_convexHull_of_decomp {d m s : ℕ} {R : ℝ} (hR : 0 < R)
    {I : Fin m → Finset (Fin d)} (hI : ∀ k, (I k).card ≤ s)
    {x : EuclideanSpace ℝ (Fin d)} (hsum : ∑ k : Fin m, blockRestrict (I k) x = x)
    (hnorm : ∑ k : Fin m, ‖blockRestrict (I k) x‖ ≤ R) :
    x ∈ R • convexHull ℝ (hardSparseBall d s ∩ Metric.closedBall 0 1) := by
  let T := hardSparseBall d s ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1
  have h0T : (0 : EuclideanSpace ℝ (Fin d)) ∈ T :=
    ⟨zero_mem_hardSparseBall, Metric.mem_closedBall_self zero_le_one⟩
  let xk : Fin m → EuclideanSpace ℝ (Fin d) := fun k ↦ blockRestrict (I k) x
  let w : Option (Fin m) → ℝ := fun | some k => ‖xk k‖ / R | none => 1 - (∑ k, ‖xk k‖) / R
  let z : Option (Fin m) → EuclideanSpace ℝ (Fin d) :=
    fun | some k => if ‖xk k‖ = 0 then 0 else (‖xk k‖)⁻¹ • xk k | none => 0
  have hw0 : ∀ a, 0 ≤ w a := fun a ↦ by
    cases a with
    | none => exact sub_nonneg.mpr ((div_le_one hR).mpr hnorm)
    | some k => exact div_nonneg (norm_nonneg _) hR.le
  have hw1 : ∑ a : Option (Fin m), w a = 1 := by
    rw [Fintype.sum_option, ← Finset.sum_div]; dsimp [w]; ring
  have hz : ∀ a, z a ∈ T := fun a ↦ by
    cases a with
    | none => exact h0T
    | some k =>
      dsimp [z]; split_ifs with h0
      · exact h0T
      · refine ⟨mem_hardSparseBall_iff.mpr ((Finset.card_le_card fun i hi ↦ ?_).trans
            (mem_hardSparseBall_iff.mp (blockRestrict_mem (hI k) x))), ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          intro hxk0; apply hi; change (‖xk k‖)⁻¹ * xk k i = 0; rw [hxk0, mul_zero]
        · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg
            (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ h0]
  have hcomb : ∑ a : Option (Fin m), w a • z a = R⁻¹ • x := by
    rw [Fintype.sum_option]; dsimp [w, z]; rw [smul_zero, zero_add, ← hsum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with h0
    · have hxk0 : blockRestrict (I k) x = 0 := norm_eq_zero.mp h0
      rw [h0, zero_div, zero_smul, hxk0, smul_zero]
    · rw [smul_smul, div_eq_mul_inv, mul_comm ‖xk k‖ R⁻¹, mul_assoc, mul_inv_cancel₀ h0, mul_one]
  refine Set.mem_smul_set.mpr ⟨R⁻¹ • x, mem_convexHull_of_exists_fintype w z hw0 hw1 hz hcomb, ?_⟩
  rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]

private lemma localSupremum_le_mul_of_subset_smul_convexHull {d : ℕ}
    {B T : Set (EuclideanSpace ℝ (Fin d))} {R : ℝ} (hR : 0 ≤ R)
    (h0B : (0 : EuclideanSpace ℝ (Fin d)) ∈ B)
    (hT : T ⊆ Metric.closedBall 0 1) (hinc : B ⊆ R • convexHull ℝ T)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    localSupremum B ξ ≤ R * localSupremum T ξ := by
  have hconv_eq : localSupremum (convexHull ℝ T) ξ = localSupremum T ξ := by
    rcases T.eq_empty_or_nonempty with rfl | hne
    · simp [localSupremum_def]
    · refine le_antisymm ?_ ?_
      · rw [localSupremum_def]; refine csSup_le (hne.convexHull.image _) ?_
        rintro _ ⟨x, hx, rfl⟩
        have hconv : Convex ℝ {y : EuclideanSpace ℝ (Fin d) | ⟪y, ξ⟫ ≤ localSupremum T ξ} :=
          fun x hx y hy a b ha hb hab ↦ by
            simp only [Set.mem_ofPred_eq, inner_add_left, inner_smul_left, conj_trivial] at hx hy ⊢
            exact (add_le_add (mul_le_mul_of_nonneg_left hx ha)
              (mul_le_mul_of_nonneg_left hy hb)).trans_eq (by rw [← add_mul, hab, one_mul])
        refine convexHull_min (fun t ht ↦ ?_) hconv hx
        exact localSupremum_def T ξ ▸ le_csSup (bddAbove_inner_of_subset hT ξ) ⟨t, ht, rfl⟩
      · have hcb : convexHull ℝ T ⊆ Metric.closedBall 0 1 :=
          convexHull_min hT (convex_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
        rw [localSupremum_def, localSupremum_def]
        exact csSup_le_csSup (bddAbove_inner_of_subset hcb ξ) (hne.image _)
          (Set.image_mono (subset_convexHull ℝ T))
  have hbd_rhs : R • convexHull ℝ T ⊆ Metric.closedBall 0 R := by
    rintro _ ⟨y, hy, rfl⟩
    have hy_bd : ‖y‖ ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using
        (convexHull_min hT (convex_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) hy
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hR]
    exact (mul_le_mul_of_nonneg_left hy_bd hR).trans_eq (mul_one R)
  rw [← hconv_eq, ← localSupremum_smul_of_nonneg hR (convexHull ℝ T) ξ,
    localSupremum_def, localSupremum_def]
  exact csSup_le_csSup (bddAbove_inner_of_subset hbd_rhs ξ)
    (Set.Nonempty.image _ ⟨0, h0B⟩) (Set.image_mono hinc)

private lemma localSupremum_sparseBall_sq_eq {d s : ℕ} (ξ : EuclideanSpace ℝ (Fin d)) :
    localSupremum (hardSparseBall d s ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) ξ ^ 2 =
      ⨆ (S : Finset (Fin d)) (_ : S.card ≤ s), ∑ i ∈ S, (ξ i) ^ 2 := by
  let T := hardSparseBall d s ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1
  let M := ⨆ (S : Finset (Fin d)) (_ : S.card ≤ s), ∑ i ∈ S, (ξ i) ^ 2
  have h0T : (0 : EuclideanSpace ℝ (Fin d)) ∈ T :=
    ⟨zero_mem_hardSparseBall, Metric.mem_closedBall_self zero_le_one⟩
  have hT_bd : T ⊆ Metric.closedBall 0 1 := Set.inter_subset_right
  have hsup_nn : 0 ≤ localSupremum T ξ := localSupremum_nonneg_of_zero_mem h0T hT_bd ξ
  apply le_antisymm
  · have hle : localSupremum T ξ ≤ Real.sqrt M := by
      rw [localSupremum_def]; refine csSup_le (Set.Nonempty.image _ ⟨0, h0T⟩) ?_
      rintro _ ⟨t, ⟨ht_s, ht_b⟩, rfl⟩
      let S := Finset.univ.filter fun i : Fin d ↦ t i ≠ 0
      have hSc : S.card ≤ s := mem_hardSparseBall_iff.mp ht_s
      have htn : ‖t‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using ht_b
      have hcs : ⟪t, ξ⟫ ^ 2 ≤ M := by
        have hin : ⟪t, ξ⟫ = ∑ i ∈ S, t i * ξ i := by
          rw [PiLp.inner_apply, ← Finset.sum_subset (Finset.subset_univ S)]
          · exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
          · intro i _ hi; simp [show t i = 0 by simpa [S] using hi]
        rw [hin]
        calc (∑ i ∈ S, t i * ξ i) ^ 2
            ≤ (∑ i ∈ S, (t i) ^ 2) * (∑ i ∈ S, (ξ i) ^ 2) := Finset.sum_mul_sq_le_sq_mul_sq S t ξ
          _ ≤ ‖t‖ ^ 2 * M := by
              refine mul_le_mul ?_ (sum_sq_le_iSup_card_le hSc ξ)
                (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
              rw [EuclideanSpace.norm_sq_eq]
              exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
                fun _ _ _ ↦ sq_nonneg _).trans_eq
                (Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs])
          _ ≤ 1 ^ 2 * M :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) htn 2)
                (iSup_card_le_nonneg ξ)
          _ = M := by ring
      exact (le_abs_self _).trans (Real.abs_le_sqrt hcs)
    exact (pow_le_pow_left₀ hsup_nn hle 2).trans_eq (Real.sq_sqrt (iSup_card_le_nonneg ξ))
  · refine iSup_card_le_le_of (sq_nonneg _) fun S hS ↦ ?_
    by_cases h0 : ∑ i ∈ S, (ξ i) ^ 2 = 0
    · rw [h0]; exact sq_nonneg _
    · have hpos : 0 < ∑ i ∈ S, (ξ i) ^ 2 :=
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm h0)
      let r := Real.sqrt (∑ i ∈ S, (ξ i) ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
      let u : EuclideanSpace ℝ (Fin d) := r⁻¹ • blockRestrict S ξ
      have hu_mem : u ∈ T := by
        have hu_sub : (Finset.univ.filter fun i : Fin d ↦ u i ≠ 0) ⊆ S := fun i hi ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          by_contra hiS; exact hi (by simp [u, blockRestrict_apply, hiS])
        refine ⟨mem_hardSparseBall_iff.mpr ((Finset.card_le_card hu_sub).trans hS), ?_⟩
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg
          (inv_nonneg.mpr hr_pos.le)]
        have hnorm : ‖blockRestrict S ξ‖ = r := by
          rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_blockRestrict]; simp [r, sq_abs]
        rw [hnorm, inv_mul_cancel₀ hr_pos.ne']
      have hu_in : ⟪u, ξ⟫ = r := by
        dsimp [u]; rw [inner_smul_left, conj_trivial, inner_blockRestrict_left]
        have hsum_eq : ∑ i ∈ S, ξ i * ξ i = r ^ 2 := by
          rw [Real.sq_sqrt hpos.le]; exact Finset.sum_congr rfl fun i _ ↦ (sq _).symm
        rw [hsum_eq, sq, ← mul_assoc, inv_mul_cancel₀ hr_pos.ne', one_mul]
      have hle : r ≤ localSupremum T ξ := by
        rw [← hu_in, localSupremum_def]
        exact le_csSup (bddAbove_inner_of_subset hT_bd ξ) ⟨u, hu_mem, rfl⟩
      rw [← Real.sq_sqrt hpos.le]; exact pow_le_pow_left₀ hr_pos.le hle 2

/-- **Lemma `lem:bound-on-loc-complexity`** (inclusions):
for $d \ge 1$, $p \in (0, 1)$, $d^{-(2-p)/(2p)} \le \varepsilon \le 1$, and
$s = \lceil \varepsilon^{-2p/(2-p)} \rceil$,
$\varepsilon \, \mathrm{conv}_p(\mathsf{B}_0^d(s) \cap \mathsf{B}_2^d) \subseteq
\mathcal{C}_d(p, \varepsilon) \subseteq
3 \varepsilon \, \mathrm{conv}(\mathsf{B}_0^d(s) \cap \mathsf{B}_2^d)$. -/
theorem localSparseSet_inclusions {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {ε : ℝ} (hε_lo : (d : ℝ) ^ (-(2 - p) / (2 * p)) ≤ ε) (hε_hi : ε ≤ 1) :
    let s := Nat.ceil (ε ^ (-(2 * p) / (2 - p)))
    ε • pConvHull p (hardSparseBall d s ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) ⊆
        localSparseSet d p ε ∧
      localSparseSet d p ε ⊆
        (3 * ε) • convexHull ℝ
          (hardSparseBall d s ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  intro s
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hε_pos : 0 < ε := lt_of_lt_of_le (Real.rpow_pos_of_pos hd_pos _) hε_lo
  have hp0_e : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have h2p_pos : 0 < 2 - p := by linarith
  have hexp_ge1 : 1 ≤ ε ^ (-(2 * p) / (2 - p)) := by
    simpa using Real.rpow_le_rpow_of_nonpos hε_pos hε_hi
      (div_nonpos_of_nonpos_of_nonneg (by linarith : -(2 * p) ≤ 0) h2p_pos.le)
  have hexp_le_d : ε ^ (-(2 * p) / (2 - p)) ≤ (d : ℝ) := by
    have hpow := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hd_pos _) hε_lo
      (div_nonpos_of_nonpos_of_nonneg (by linarith : -(2 * p) ≤ 0) h2p_pos.le)
    refine hpow.trans_eq ?_
    rw [← Real.rpow_mul hd_pos.le, show (-(2 - p) / (2 * p)) * (-(2 * p) / (2 - p)) = 1 by
      field_simp [hp0.ne', h2p_pos.ne'], Real.rpow_one]
  have hs1 : 1 ≤ s := Nat.one_le_ceil_iff.mpr (by linarith)
  have hsd : s ≤ d := Nat.ceil_le.mpr hexp_le_d
  constructor
  · rintro _ ⟨y, hy, rfl⟩
    rcases mem_pConvHull_iff.mp hy with ⟨m, lam, t, hlam0, hlam1, ht, rfl⟩
    have hlam_le1 : ∀ j : Fin m, lam j ≤ 1 := fun j ↦ by
      by_contra! hgt
      have h1 : lam j ^ p ≤ 1 := by
        simpa [hlam1] using Finset.single_le_sum (fun i _ ↦ Real.rpow_nonneg (hlam0 i) p)
          (Finset.mem_univ j)
      linarith [Real.one_rpow p ▸ Real.rpow_lt_rpow zero_le_one hgt hp0]
    have hlam_sum : ∑ j : Fin m, lam j ≤ 1 := by
      simpa only [Real.rpow_one] using
        (Finset.sum_le_sum fun j _ ↦ Real.rpow_le_rpow_of_exponent_ge' (hlam0 j) (hlam_le1 j)
          hp0.le hp1.le).trans_eq hlam1
    have hnorm : ‖ε • ∑ j : Fin m, lam j • t j‖ ≤ ε := by
      rw [norm_smul, Real.norm_of_nonneg hε_pos.le]
      refine mul_le_of_le_one_right hε_pos.le ((norm_sum_le _ _).trans
        ((Finset.sum_le_sum fun j _ ↦ ?_).trans hlam_sum))
      rw [norm_smul, Real.norm_of_nonneg (hlam0 j)]
      exact mul_le_of_le_one_right (hlam0 j)
        (by simpa [Metric.mem_closedBall, dist_zero_right] using (ht j).2)
    have hrpow_sum : ∀ (k : ℕ) (f : Fin k → EuclideanSpace ℝ (Fin d)),
        lpNorm (ENNReal.ofReal p) (∑ j : Fin k, f j) ^ p ≤
          ∑ j : Fin k, lpNorm (ENNReal.ofReal p) (f j) ^ p := fun k ↦ by
      induction k with
      | zero => intro f; simp [Real.zero_rpow hp0.ne']
      | succ n ih =>
        intro f; rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        exact (lpNorm_rpow_add_le hp0 hp1.le _ _).trans (add_le_add (ih _) le_rfl)
    have ht_p : ∀ j : Fin m, lpNorm (ENNReal.ofReal p) (t j) ^ p ≤ (s : ℝ) ^ ((2 - p) / 2) :=
      fun j ↦ by
        rw [lpNorm_ofReal_rpow_eq_sum hp0]
        let S := Finset.univ.filter fun i : Fin d ↦ t j i ≠ 0
        have hSc : S.card ≤ s := mem_hardSparseBall_iff.mp (ht j).1
        have hsumS : ∑ i : Fin d, |t j i| ^ p = ∑ i ∈ S, |t j i| ^ p :=
          (Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ by
            simp [show t j i = 0 by simpa [S] using hi, Real.zero_rpow hp0.ne']).symm
        have hconj : (2 / p).HolderConjugate (2 / (2 - p)) := Real.holderConjugate_iff.mpr
          ⟨(one_lt_div hp0).mpr (by linarith), by field_simp [hp0.ne', h2p_pos.ne']; ring⟩
        have hholder := Real.inner_le_Lp_mul_Lq S (fun i ↦ |t j i| ^ p) (fun _ ↦ (1 : ℝ)) hconj
        simp only [mul_one, abs_one, Real.one_rpow, Finset.sum_const, nsmul_eq_mul] at hholder
        have hpow_eq : ∀ i ∈ S, |(|t j i| ^ p)| ^ (2 / p) = |t j i| ^ 2 := fun i _ ↦ by
          rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
            ← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hp0.ne',
            show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
        rw [Finset.sum_congr rfl hpow_eq] at hholder
        have hsum_t2 : ∑ i ∈ S, |t j i| ^ 2 ≤ 1 := by
          have hn2 : ‖t j‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using (ht j).2
          refine le_trans ?_ (by nlinarith [norm_nonneg (t j)] : ‖t j‖ ^ 2 ≤ 1)
          rw [EuclideanSpace.norm_sq_eq]
          exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
            fun _ _ _ ↦ sq_nonneg _).trans_eq
            (Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs])
        rw [show (1 : ℝ) / (2 / p) = p / 2 by field_simp [hp0.ne'],
          show (1 : ℝ) / (2 / (2 - p)) = (2 - p) / 2 by field_simp [h2p_pos.ne']] at hholder
        refine hsumS.symm ▸ hholder.trans ?_
        exact (mul_le_mul (Real.rpow_le_one (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsum_t2
          (by positivity)) (Real.rpow_le_rpow (Nat.cast_nonneg _)
          (Nat.cast_le.mpr hSc : (S.card : ℝ) ≤ s) (by positivity))
          (Real.rpow_nonneg (Nat.cast_nonneg _) _) zero_le_one).trans_eq (one_mul _)
    have hs_pow : (s : ℝ) ^ ((2 - p) / 2) ≤ 2 * ε ^ (-p) := by
      have hs_le : (s : ℝ) ≤ 2 * ε ^ (-(2 * p) / (2 - p)) := by
        linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ ε ^ (-(2 * p) / (2 - p)))]
      have hpow := Real.rpow_le_rpow (Nat.cast_nonneg s) hs_le (by positivity : 0 ≤ (2 - p) / 2)
      rw [Real.mul_rpow zero_le_two (Real.rpow_nonneg hε_pos.le _),
        ← Real.rpow_mul hε_pos.le, show (-(2 * p) / (2 - p)) * ((2 - p) / 2) = -p by
          field_simp [h2p_pos.ne']] at hpow
      exact hpow.trans (mul_le_mul_of_nonneg_right
        ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : (2 - p) / 2 ≤ 1)).trans_eq
          (Real.rpow_one 2)) (Real.rpow_nonneg hε_pos.le _))
    have hp_bound : lpNorm (ENNReal.ofReal p) (ε • ∑ j : Fin m, lam j • t j) ^ p ≤ 2 := by
      rw [Finset.smul_sum]; refine (hrpow_sum m _).trans ?_
      have hterm : ∀ j : Fin m, lpNorm (ENNReal.ofReal p) (ε • lam j • t j) ^ p ≤
          lam j ^ p * (ε ^ p * (2 * ε ^ (-p))) := fun j ↦ by
        rw [smul_smul, lpNorm_smul_of_ne_zero hp0_e,
          abs_of_nonneg (mul_nonneg hε_pos.le (hlam0 j)),
          Real.mul_rpow (mul_nonneg hε_pos.le (hlam0 j)) (lpNorm_nonneg _ _),
          Real.mul_rpow hε_pos.le (hlam0 j)]
        exact (mul_le_mul_of_nonneg_left ((ht_p j).trans hs_pow)
          (mul_nonneg (Real.rpow_nonneg hε_pos.le p) (Real.rpow_nonneg (hlam0 j) p))).trans_eq
          (by ring)
      refine (Finset.sum_le_sum fun j _ ↦ hterm j).trans ?_
      rw [← Finset.sum_mul, hlam1, one_mul, ← mul_assoc, mul_comm (ε ^ p) 2, mul_assoc,
        ← Real.rpow_add hε_pos, add_neg_cancel, Real.rpow_zero, mul_one]
    exact mem_localSparseSet_iff.mpr ⟨hp_bound, hnorm⟩
  · intro x hx
    obtain ⟨hp_x, hn_x⟩ := mem_localSparseSet_iff.mp hx
    obtain ⟨hI_card, hsum_vec, hsum_tail⟩ :=
      sortedBlock_sum_norm_le_lpNorm_rpow hs1 hsd hp0 hp1.le x
    have hsp : (s : ℝ) ^ (p / 2 - 1) ≤ ε ^ p := by
      have hpow := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hε_pos _)
        (Nat.le_ceil (ε ^ (-(2 * p) / (2 - p)))) (by linarith : p / 2 - 1 ≤ 0)
      refine hpow.trans_eq ?_; rw [← Real.rpow_mul hε_pos.le]
      congr 1; field_simp [h2p_pos.ne']; ring
    have hsum_x : ∑ i : Fin d, |x i| ^ p ≤ 2 := lpNorm_ofReal_rpow_eq_sum hp0 x ▸ hp_x
    have h1 : ‖x‖ ^ (1 - p) ≤ ε ^ (1 - p) :=
      Real.rpow_le_rpow (norm_nonneg x) hn_x (sub_nonneg.mpr hp1.le)
    refine mem_smul_convexHull_of_decomp (by positivity : 0 < 3 * ε) hI_card hsum_vec
      (hsum_tail.trans ?_)
    calc ‖x‖ + ‖x‖ ^ (1 - p) * (s : ℝ) ^ (p / 2 - 1) * ∑ i : Fin d, |x i| ^ p
        ≤ ε + ε ^ (1 - p) * ε ^ p * 2 := by gcongr
      _ = 3 * ε := by rw [← Real.rpow_add hε_pos, sub_add_cancel, Real.rpow_one]; ring

/-- **Lemma `lem:bound-on-loc-complexity`** (second-moment bounds):
for $d \ge 1$, $p \in (0, 1)$, $d^{-(2-p)/(2p)} \le \varepsilon \le 1$, and
$s = \lceil \varepsilon^{-2p/(2-p)} \rceil$,
$\varepsilon^2 \mathbb{E}[\max_{|S| \le s} \|\xi_S\|_2^2] \le
\mathbb{E}[\Phi_{p, \varepsilon}(\xi)^2] \le
9 \varepsilon^2 \mathbb{E}[\max_{|S| \le s} \|\xi_S\|_2^2]$. -/
theorem second_moment_localSparseSup_bounds {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) {ε : ℝ} (hε_lo : (d : ℝ) ^ (-(2 - p) / (2 * p)) ≤ ε) (hε_hi : ε ≤ 1) :
    let s := Nat.ceil (ε ^ (-(2 * p) / (2 - p)))
    let μ := stdGaussian (EuclideanSpace ℝ (Fin d))
    ε ^ 2 * ∫ ξ, (⨆ (S : Finset (Fin d)) (_ : S.card ≤ s), ∑ i ∈ S, (ξ i) ^ 2) ∂μ ≤
        ∫ ξ, (localSparseSup (d := d) p ε ξ) ^ 2 ∂μ ∧
      ∫ ξ, (localSparseSup (d := d) p ε ξ) ^ 2 ∂μ ≤
        9 * ε ^ 2 * ∫ ξ, (⨆ (S : Finset (Fin d)) (_ : S.card ≤ s), ∑ i ∈ S, (ξ i) ^ 2) ∂μ := by
  intro s μ
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hε_pos : 0 < ε := lt_of_lt_of_le (Real.rpow_pos_of_pos hd_pos _) hε_lo
  obtain ⟨hlo_inc, hhi_inc⟩ := localSparseSet_inclusions hd hp0 hp1 hε_lo hε_hi
  let T := hardSparseBall d s ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1
  have hT_bd : T ⊆ Metric.closedBall 0 1 := Set.inter_subset_right
  have h0T : (0 : EuclideanSpace ℝ (Fin d)) ∈ T :=
    ⟨zero_mem_hardSparseBall, Metric.mem_closedBall_self zero_le_one⟩
  have hpt_lo : ∀ ξ, ε * localSupremum T ξ ≤ localSparseSup p ε ξ := fun ξ ↦ by
    rw [localSparseSup_apply, ← localSupremum_smul_of_nonneg hε_pos.le T ξ,
      localSupremum_def, localSupremum_def]
    exact csSup_le_csSup (bddAbove_inner_of_subset (localSparseSet_subset_closedBall d p ε) ξ)
      (Set.Nonempty.image _ ⟨0, ⟨0, h0T, smul_zero ε⟩⟩)
      (Set.image_mono ((Set.smul_set_mono (subset_pConvHull p T)).trans hlo_inc))
  have hpt_hi : ∀ ξ, localSparseSup p ε ξ ≤ (3 * ε) * localSupremum T ξ := fun ξ ↦
    localSparseSup_apply p ε ξ ▸ localSupremum_le_mul_of_subset_smul_convexHull
      (by positivity) (zero_mem_localSparseSet hp0 hε_pos.le) hT_bd hhi_inc ξ
  have hint_M : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      ⨆ (S : Finset (Fin d)) (_ : S.card ≤ s), ∑ i ∈ S, (ξ i) ^ 2) μ :=
    integrable_iSup_card_le_stdGaussian
  have hint_Phi := (memLp_two_localSparseSup (d := d) p hε_pos.le).integrable_sq
  have hT_nn := localSupremum_nonneg_of_zero_mem h0T hT_bd
  have hsq_lo : ∀ ξ, ε ^ 2 * (⨆ (S : Finset (Fin d)) (_ : S.card ≤ s), ∑ i ∈ S, (ξ i) ^ 2) ≤
      (localSparseSup (d := d) p ε ξ) ^ 2 := fun ξ ↦ by
    rw [← localSupremum_sparseBall_sq_eq ξ, ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hε_pos.le (hT_nn ξ)) (hpt_lo ξ) 2
  have hsq_hi : ∀ ξ, (localSparseSup (d := d) p ε ξ) ^ 2 ≤
      9 * ε ^ 2 * (⨆ (S : Finset (Fin d)) (_ : S.card ≤ s), ∑ i ∈ S, (ξ i) ^ 2) := fun ξ ↦ by
    rw [← localSupremum_sparseBall_sq_eq ξ, show 9 * ε ^ 2 * localSupremum T ξ ^ 2 =
      ((3 * ε) * localSupremum T ξ) ^ 2 by ring]
    exact pow_le_pow_left₀ (localSparseSup_nonneg hp0 hε_pos.le ξ) (hpt_hi ξ) 2
  refine ⟨?_, ?_⟩
  · simpa only [integral_const_mul] using integral_mono (hint_M.const_mul _) hint_Phi hsq_lo
  · simpa only [integral_const_mul] using integral_mono hint_Phi (hint_M.const_mul _) hsq_hi

/-! ### Local Gaussian Width of the Unit $\ell_1$ Ball (Section 4.1, `main.tex:1045`) -/

/-- Local Gaussian width squared bound for the unit $\ell_1$ ball (`main.tex:1045`, Section 4.1):
for $d \ge 1$ and $d^{-1/2} \le \varepsilon \le 1$,
$w(\varepsilon \mathsf{B}_2^d \cap \mathsf{B}_1^d)^2 \le 48 \log(e d \varepsilon^2)$. -/
theorem gaussianWidthSet_closedBall_inter_unitLpBall_one_sq_le {d : ℕ} (hd : 1 ≤ d) {ε : ℝ}
    (hε_lo : (d : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ε) (hε_hi : ε ≤ 1) :
    gaussianWidthSet (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ε ∩ unitLpBall d 1) ^ 2 ≤
      48 * Real.log (Real.exp 1 * (d : ℝ) * ε ^ 2) := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin d))
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hε_pos : 0 < ε := lt_of_lt_of_le (Real.rpow_pos_of_pos hd_pos _) hε_lo
  have hεm2_ge1 : 1 ≤ ε ^ (-2 : ℝ) := by
    simpa using Real.rpow_le_rpow_of_nonpos hε_pos hε_hi (by norm_num : (-2 : ℝ) ≤ 0)
  have hεm2_le_d : ε ^ (-2 : ℝ) ≤ (d : ℝ) := by
    have hpow := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hd_pos _) hε_lo
      (by norm_num : (-2 : ℝ) ≤ 0)
    refine hpow.trans_eq ?_
    rw [← Real.rpow_mul hd_pos.le, show -(1 / 2 : ℝ) * (-2 : ℝ) = 1 by norm_num, Real.rpow_one]
  let s : ℕ := Nat.ceil (ε ^ (-2 : ℝ))
  have hs1 : 1 ≤ s := Nat.one_le_ceil_iff.mpr (by linarith)
  have hsd : s ≤ d := Nat.ceil_le.mpr hεm2_le_d
  let T := hardSparseBall d s ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1
  have hT_bd : T ⊆ Metric.closedBall 0 1 := Set.inter_subset_right
  have h0T : (0 : EuclideanSpace ℝ (Fin d)) ∈ T :=
    ⟨zero_mem_hardSparseBall, Metric.mem_closedBall_self zero_le_one⟩
  have hinc : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ε ∩ unitLpBall d 1 ⊆
      (2 * ε) • convexHull ℝ T := by
    intro x ⟨hx_ball, hx_l1⟩
    have hxn : ‖x‖ ≤ ε := by simpa [Metric.mem_closedBall, dist_zero_right] using hx_ball
    have hx1 : ∑ i : Fin d, |x i| ^ (1 : ℝ) ≤ 1 := by
      have h := mem_unitLpBall_iff.mp hx_l1
      rw [← ENNReal.ofReal_one, ← Real.rpow_one (lpNorm (ENNReal.ofReal 1) x),
        lpNorm_ofReal_rpow_eq_sum zero_lt_one] at h
      simpa using h
    obtain ⟨hI_card, hsum_vec, hsum_tail⟩ :=
      sortedBlock_sum_norm_le_lpNorm_rpow hs1 hsd zero_lt_one le_rfl x
    rw [sub_self, Real.rpow_zero, one_mul] at hsum_tail
    have hsm : (s : ℝ) ^ ((1 : ℝ) / 2 - 1) ≤ ε := by
      have h1 : (s : ℝ) ^ ((1 : ℝ) / 2 - 1) ≤ (ε ^ (-2 : ℝ)) ^ ((1 : ℝ) / 2 - 1) :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hε_pos _) (Nat.le_ceil _) (by norm_num)
      refine h1.trans_eq ?_
      rw [← Real.rpow_mul hε_pos.le, show (-2 : ℝ) * (1 / 2 - 1) = 1 by norm_num, Real.rpow_one]
    refine mem_smul_convexHull_of_decomp (by positivity : 0 < 2 * ε) hI_card hsum_vec
      (hsum_tail.trans ?_)
    calc ‖x‖ + (s : ℝ) ^ ((1 : ℝ) / 2 - 1) * ∑ i : Fin d, |x i| ^ (1 : ℝ)
        ≤ ε + ε * 1 := by gcongr
      _ = 2 * ε := by ring
  let B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ε ∩ unitLpBall d 1
  have h0B : (0 : EuclideanSpace ℝ (Fin d)) ∈ B :=
    ⟨Metric.mem_closedBall_self hε_pos.le, zero_mem_unitLpBall 1⟩
  have hw_nn : 0 ≤ gaussianWidthSet B := gaussianWidthSet_eq_integral_localSupremum B ▸
    integral_nonneg (localSupremum_nonneg_of_zero_mem h0B Set.inter_subset_left)
  have hint_B := (memLp_two_of_lipschitzWith
    (lipschitzWith_localSupremum_of_subset_closedBall hε_pos.le
      (Set.inter_subset_left : B ⊆ _))).integrable one_le_two
  have hint_T := (memLp_two_of_lipschitzWith
    (lipschitzWith_localSupremum_of_subset_closedBall zero_le_one hT_bd)).integrable one_le_two
  have hw_le : gaussianWidthSet B ≤ (2 * ε) * gaussianWidthSet T := by
    rw [gaussianWidthSet_eq_integral_localSupremum, gaussianWidthSet_eq_integral_localSupremum,
      ← integral_const_mul]
    exact integral_mono hint_B (hint_T.const_mul _) fun ξ ↦
      localSupremum_le_mul_of_subset_smul_convexHull (by positivity) h0B hT_bd hinc ξ
  have hwT_sq : gaussianWidthSet T ^ 2 ≤
      6 * (s : ℝ) * Real.log (Real.exp 1 * (d : ℝ) / (s : ℝ)) := by
    have hnegT : -T = T := by
      dsimp [T]; rw [Set.inter_neg, hardSparseBall_def, neg_lpBall]
      ext x; simp [Metric.mem_closedBall, dist_zero_right]
    have hjensen := (second_moment_localSupremum_le ⟨0, h0T⟩
      (Metric.isBounded_closedBall.subset hT_bd) hnegT).1
    have hint_T2 := (memLp_two_of_lipschitzWith
      (lipschitzWith_localSupremum_of_subset_closedBall zero_le_one hT_bd)).integrable_sq
    exact hjensen.trans ((integral_mono hint_T2 integrable_iSup_card_le_stdGaussian fun ξ ↦
      (localSupremum_sparseBall_sq_eq ξ).le).trans (integral_iSup_norm_sq_stdGaussian_le hs1 hsd))
  have hs_le : (s : ℝ) ≤ 2 * ε ^ (-2 : ℝ) := by
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ ε ^ (-2 : ℝ))]
  have hlog_le : Real.log (Real.exp 1 * (d : ℝ) / (s : ℝ)) ≤
      Real.log (Real.exp 1 * (d : ℝ) * ε ^ 2) := by
    refine Real.log_le_log (by positivity) ?_
    rw [show Real.exp 1 * (d : ℝ) * ε ^ 2 = Real.exp 1 * (d : ℝ) / ε ^ (-2 : ℝ) by
      rw [Real.rpow_neg hε_pos.le, div_inv_eq_mul,
        show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]]
    exact div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hε_pos _) (Nat.le_ceil _)
  have hlog_nn : 0 ≤ Real.log (Real.exp 1 * (d : ℝ) / (s : ℝ)) :=
    Real.log_nonneg ((one_le_div (Nat.cast_pos.mpr hs1)).mpr (le_trans (by exact_mod_cast hsd)
      (le_mul_of_one_le_left (Nat.cast_nonneg d) (by linarith [Real.exp_one_gt_d9]))))
  calc gaussianWidthSet B ^ 2
      ≤ 4 * ε ^ 2 * gaussianWidthSet T ^ 2 :=
        (pow_le_pow_left₀ hw_nn hw_le 2).trans_eq (by ring)
    _ ≤ 4 * ε ^ 2 * (6 * (2 * ε ^ (-2 : ℝ)) * Real.log (Real.exp 1 * (d : ℝ) * ε ^ 2)) := by
        have h1 := hwT_sq.trans (mul_le_mul (mul_le_mul_of_nonneg_left hs_le (by norm_num))
          hlog_le hlog_nn (by positivity))
        gcongr
    _ = 48 * Real.log (Real.exp 1 * (d : ℝ) * ε ^ 2) := by
        have hpow : ε ^ 2 * ε ^ (-2 : ℝ) = 1 := by
          rw [← Real.rpow_natCast ε 2, ← Real.rpow_add hε_pos, Nat.cast_ofNat,
            add_neg_cancel, Real.rpow_zero]
        linear_combination 48 * Real.log (Real.exp 1 * (d : ℝ) * ε ^ 2) * hpow

/-- Local Gaussian width bound for the unit $\ell_1$ ball (`main.tex:1045`, Section 4.1):
for $d \ge 1$ and $d^{-1/2} \le \varepsilon \le 1$,
$w(\varepsilon \mathsf{B}_2^d \cap \mathsf{B}_1^d) \le 7 \sqrt{\log(e d \varepsilon^2)}$. -/
theorem gaussianWidthSet_closedBall_inter_unitLpBall_one_le {d : ℕ} (hd : 1 ≤ d) {ε : ℝ}
    (hε_lo : (d : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ε) (hε_hi : ε ≤ 1) :
    gaussianWidthSet (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ε ∩ unitLpBall d 1) ≤
      7 * Real.sqrt (Real.log (Real.exp 1 * (d : ℝ) * ε ^ 2)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h1 : (d : ℝ) * ε ^ 2 ≥ 1 := by
    have := pow_le_pow_left₀ (Real.rpow_nonneg hd_pos.le _) hε_lo 2
    rw [← Real.rpow_natCast ((d : ℝ) ^ _), ← Real.rpow_mul hd_pos.le, Nat.cast_ofNat,
      show -(1 / 2 : ℝ) * 2 = -1 by norm_num, Real.rpow_neg_one] at this
    exact (mul_inv_cancel₀ hd_pos.ne').symm.trans_le (mul_le_mul_of_nonneg_left this hd_pos.le)
  have hlog_nn : 0 ≤ Real.log (Real.exp 1 * (d : ℝ) * ε ^ 2) := by
    rw [mul_assoc]; exact Real.log_nonneg (le_trans (by linarith [Real.exp_one_gt_d9])
      (le_mul_of_one_le_right (Real.exp_pos 1).le h1))
  have hsq49 := (gaussianWidthSet_closedBall_inter_unitLpBall_one_sq_le hd hε_lo hε_hi).trans
    (mul_le_mul_of_nonneg_right (by norm_num : (48 : ℝ) ≤ 49) hlog_nn)
  rw [show (49 : ℝ) * Real.log (Real.exp 1 * (d : ℝ) * ε ^ 2) =
    (7 * Real.sqrt (Real.log (Real.exp 1 * (d : ℝ) * ε ^ 2))) ^ 2 by
      rw [mul_pow, Real.sq_sqrt hlog_nn]; norm_num] at hsq49
  exact (Real.le_sqrt_of_sq_le hsq49).trans_eq
    (Real.sqrt_sq (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))

/-! ### Proposition `prop:mle-risk-bound-sparse`(ii) ($p \in (0, 1)$) -/

private lemma log_exp_mul_d_rpow_le {d : ℕ} (hd : 1 ≤ d) {p σ : ℝ} (hp0 : 0 < p) (hσ : 0 < σ)
    (hhi : σ ^ 2 ≤ (1 + Real.log (d : ℝ))⁻¹) :
    Real.log (Real.exp 1 * (d : ℝ) * σ ^ p) ≤ 1 + Real.log (d : ℝ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hlogd : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd)
  have hσ_le1 : σ ≤ 1 := by nlinarith [hhi.trans (inv_le_one_of_one_le₀ (by linarith))]
  rw [mul_assoc, Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp,
    Real.log_mul hd_pos.ne' (Real.rpow_pos_of_pos hσ p).ne']
  linarith [Real.log_nonpos (Real.rpow_nonneg hσ.le p) (Real.rpow_le_one hσ.le hσ_le1 hp0.le)]

private lemma epsSparseSq_le_mid_raw {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {σ : ℝ} (hσ : 0 < σ) (hlo : (d : ℝ) ^ (-(2 / p)) ≤ σ ^ 2)
    (hhi : σ ^ 2 ≤ (1 + Real.log (d : ℝ))⁻¹) :
    epsSparseSq d p σ ≤
      (517 / 4 : ℝ) * (σ ^ 2 * Real.log (Real.exp 1 * (d : ℝ) * σ ^ p)) ^ (1 - p / 2) := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin d))
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hdp_ge1 := one_le_mul_rpow_of_neg_two_div_le hd hp0 hσ hlo
  let u := Real.log (Real.exp 1 * (d : ℝ) * σ ^ p)
  have hu_ge1 : 1 ≤ u := log_exp_mul_d_rpow_ge_one hd hp0 hσ hlo
  have hlogd : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd)
  have hu_le : u ≤ 1 + Real.log (d : ℝ) := log_exp_mul_d_rpow_le hd hp0 hσ hhi
  let τ := σ * Real.sqrt u
  have hτ_ge_σ : σ ≤ τ := le_mul_of_one_le_right hσ.le (Real.one_le_sqrt.mpr hu_ge1)
  have hτ_pos : 0 < τ := lt_of_lt_of_le hσ hτ_ge_σ
  have hτ2 : τ ^ 2 = σ ^ 2 * u := by dsimp [τ]; rw [mul_pow, Real.sq_sqrt (by linarith)]
  have hτ_le1 : τ ≤ 1 := by
    nlinarith [hτ2 ▸ (mul_le_mul hhi hu_le (by linarith)
      (inv_nonneg.mpr (by linarith))).trans_eq (inv_mul_cancel₀ (by linarith))]
  let ε := τ ^ (1 - p / 2)
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos hτ_pos _
  have hε_hi : ε ≤ 1 := Real.rpow_le_one hτ_pos.le hτ_le1 (by linarith)
  have h2p_pos : 0 < 2 - p := by linarith
  have hε_pow : ε ^ (-(2 * p) / (2 - p)) = τ ^ (-p) := by
    dsimp [ε]; rw [← Real.rpow_mul hτ_pos.le]; congr 1; field_simp [h2p_pos.ne']
  have hτmp_ge1 : 1 ≤ τ ^ (-p) := by
    simpa using Real.rpow_le_rpow_of_nonpos hτ_pos hτ_le1 (by linarith : -p ≤ 0)
  have hτmp_le_d : τ ^ (-p) ≤ (d : ℝ) := by
    refine (Real.rpow_le_rpow_of_nonpos hσ hτ_ge_σ (by linarith : -p ≤ 0)).trans ?_
    rw [Real.rpow_neg hσ.le, inv_le_comm₀ (Real.rpow_pos_of_pos hσ p) hd_pos]
    rwa [← div_le_iff₀' hd_pos, one_div] at hdp_ge1
  have hε_lo : (d : ℝ) ^ (-(2 - p) / (2 * p)) ≤ ε := by
    have hpow := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hτ_pos _) hτmp_le_d
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity) : -(2 - p) / (2 * p) ≤ 0)
    rwa [← Real.rpow_mul hτ_pos.le, show (-p) * (-(2 - p) / (2 * p)) = 1 - p / 2 by
      field_simp [hp0.ne']] at hpow
  let s : ℕ := Nat.ceil (ε ^ (-(2 * p) / (2 - p)))
  have hs1 : 1 ≤ s := Nat.one_le_ceil_iff.mpr (by linarith [hε_pow])
  have hsd : s ≤ d := Nat.ceil_le.mpr (hε_pow.symm ▸ hτmp_le_d)
  have hs_ge : τ ^ (-p) ≤ (s : ℝ) := hε_pow ▸ Nat.le_ceil _
  have hs_le : (s : ℝ) ≤ 2 * τ ^ (-p) := by
    dsimp [s]; rw [hε_pow]; linarith [Nat.ceil_lt_add_one (Real.rpow_nonneg hτ_pos.le (-p))]
  have hmom := (second_moment_localSparseSup_bounds hd hp0 hp1 hε_lo hε_hi).2
  have hmax := integral_iSup_norm_sq_stdGaussian_le hs1 hsd
  have hbdd : BddBelow {v : ℝ | ∃ ε > 0, v = ε ^ 2 + (σ ^ 2 / ε ^ 2) *
      ∫ ξ, (localSparseSup (d := d) p ε ξ) ^ 2 ∂μ} :=
    ⟨0, fun _ ⟨_, _, hv⟩ ↦ by rw [hv]; positivity⟩
  have heps_1 : epsSparseSq d p σ ≤ ε ^ 2 + 54 * σ ^ 2 * (s : ℝ) *
      Real.log (Real.exp 1 * (d : ℝ) / (s : ℝ)) := by
    rw [epsSparseSq_def]
    refine (csInf_le hbdd ⟨ε, hε_pos, rfl⟩).trans ((add_le_add_right
      (mul_le_mul_of_nonneg_left (hmom.trans (mul_le_mul_of_nonneg_left hmax (by positivity)))
        (by positivity)) _).trans_eq ?_)
    field_simp [hε_pos.ne']; ring
  have hs_log : (s : ℝ) * Real.log (Real.exp 1 * (d : ℝ) / (s : ℝ)) ≤
      2 * τ ^ (-p) * Real.log (Real.exp 1 * (d : ℝ) * τ ^ p) := by
    have hlog_le : Real.log (Real.exp 1 * (d : ℝ) / (s : ℝ)) ≤
        Real.log (Real.exp 1 * (d : ℝ) * τ ^ p) := by
      refine Real.log_le_log (by positivity) ?_
      rw [show Real.exp 1 * (d : ℝ) * τ ^ p = Real.exp 1 * (d : ℝ) / τ ^ (-p) by
        rw [Real.rpow_neg hτ_pos.le, div_inv_eq_mul]]
      exact div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hτ_pos _) hs_ge
    have hlog_nn : 0 ≤ Real.log (Real.exp 1 * (d : ℝ) / (s : ℝ)) :=
      Real.log_nonneg ((one_le_div (Nat.cast_pos.mpr hs1)).mpr (le_trans (by exact_mod_cast hsd)
        (le_mul_of_one_le_left (Nat.cast_nonneg d) (by linarith [Real.exp_one_gt_d9]))))
    exact mul_le_mul hs_le hlog_le hlog_nn (by positivity)
  have hlog_u : Real.log (Real.exp 1 * (d : ℝ) * τ ^ p) ≤ (19 / 16 : ℝ) * u := by
    have heq : Real.exp 1 * (d : ℝ) * τ ^ p = (Real.exp 1 * (d : ℝ) * σ ^ p) * u ^ (p / 2) := by
      dsimp [τ]; rw [Real.mul_rpow hσ.le (Real.sqrt_nonneg u), Real.sqrt_eq_rpow,
        ← Real.rpow_mul (by linarith), show (1 / 2 : ℝ) * p = p / 2 by ring]; ring
    rw [heq, Real.log_mul (by positivity) (Real.rpow_pos_of_pos (by linarith) _).ne',
      Real.log_rpow (by linarith)]
    have hlu : Real.log u ≤ (3 / 8 : ℝ) * u := by
      have hsub := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < u) (Real.exp_pos 1))
      rw [Real.log_div (by linarith) (Real.exp_pos 1).ne', Real.log_exp] at hsub
      have hinv : u / Real.exp 1 ≤ (3 / 8 : ℝ) * u := by
        rw [div_eq_mul_inv, mul_comm]
        exact mul_le_mul_of_nonneg_right ((inv_le_comm₀ (Real.exp_pos 1) (by norm_num)).mpr
          (by linarith [Real.exp_one_gt_d9])) (by linarith)
      linarith
    nlinarith [mul_le_mul_of_nonneg_right (by linarith : p / 2 ≤ 1 / 2) (Real.log_nonneg hu_ge1)]
  have hτ_eq1 : ε ^ 2 = τ ^ (2 - p) := by
    dsimp [ε]; rw [← Real.rpow_natCast (τ ^ _), ← Real.rpow_mul hτ_pos.le, Nat.cast_ofNat]
    congr 1; ring
  have hτ_eq2 : (σ ^ 2 * u) ^ (1 - p / 2) = τ ^ (2 - p) := by
    rw [← hτ2, ← Real.rpow_natCast τ 2, ← Real.rpow_mul hτ_pos.le, Nat.cast_ofNat]; congr 1; ring
  have hτ2p : σ ^ 2 * τ ^ (-p) * u = τ ^ (2 - p) := by
    rw [mul_right_comm, ← hτ2, ← Real.rpow_natCast τ 2, ← Real.rpow_add hτ_pos, Nat.cast_ofNat,
      sub_eq_add_neg]
  calc epsSparseSq d p σ
      ≤ ε ^ 2 + 54 * σ ^ 2 * ((s : ℝ) * Real.log (Real.exp 1 * (d : ℝ) / (s : ℝ))) := by linarith
    _ ≤ ε ^ 2 + 54 * σ ^ 2 * (2 * τ ^ (-p) * ((19 / 16 : ℝ) * u)) := by
        have := hs_log.trans (mul_le_mul_of_nonneg_left hlog_u (by positivity)); gcongr
    _ = (517 / 4 : ℝ) * (σ ^ 2 * u) ^ (1 - p / 2) := by
        linear_combination hτ_eq1 + (108 * (19 / 16 : ℝ)) * hτ2p - (517 / 4 : ℝ) * hτ_eq2

/-- Bound on the variational complexity $\varepsilon_p(\sigma)^2$ in the intermediate noise regime
for $p \in (0, 1)$ (`ineq:upper-bound-on-fixed-point-mid-p`):
$\varepsilon_p(\sigma)^2 \le 270 \, \mathfrak{m}_{d, p}(\sigma)$. -/
theorem epsSparseSq_le {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {σ : ℝ}
    (hσ : 0 < σ) (hlo : (d : ℝ) ^ (-(2 / p)) ≤ σ ^ 2) (hhi : σ ^ 2 ≤ (1 + Real.log (d : ℝ))⁻¹) :
    epsSparseSq d p σ ≤ 270 * controlFn d (ENNReal.ofReal p) σ := by
  have hp_lt2 : ENNReal.ofReal p < 2 := by
    rw [← ENNReal.ofReal_ofNat]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by linarith)
  have hraw := epsSparseSq_le_mid_raw hd hp0 hp1 hσ hlo hhi
  have hu_ge1 := log_exp_mul_d_rpow_ge_one hd hp0 hσ hlo
  rcases lt_or_ge (σ ^ 2) (1 + Real.log (d : ℝ))⁻¹ with hlt | heq
  · rw [controlFn_mid_noise hp_lt2 (by simpa [ENNReal.toReal_ofReal hp0.le] using hlo) hlt,
      ENNReal.toReal_ofReal hp0.le]
    have hnn := Real.rpow_nonneg (mul_nonneg (sq_nonneg σ) (by linarith)) (1 - p / 2)
    linarith
  · rw [controlFn_high_noise hp_lt2 heq, mul_one]
    have hlogd : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd)
    have hu_le := log_exp_mul_d_rpow_le hd hp0 hσ hhi
    have hprod : σ ^ 2 * Real.log (Real.exp 1 * (d : ℝ) * σ ^ p) ≤ 1 :=
      (mul_le_mul hhi hu_le (by linarith) (inv_nonneg.mpr (by linarith))).trans_eq
        (inv_mul_cancel₀ (by linarith))
    have hrpow := Real.rpow_le_one (mul_nonneg (sq_nonneg σ) (by linarith)) hprod
      (by linarith : 0 ≤ 1 - p / 2)
    linarith

/-- **Proposition `prop:mle-risk-bound-sparse`(ii)** ($p \in (0, 1)$, general argmin form):
for $d \ge 1$, $p \in (0, 1)$, and $\sigma > 0$, any measurable argmin selector $\hat{\theta}$
over $\mathsf{B}_p^d$ satisfies
$\sup_{\theta^\star \in \mathsf{B}_p^d} \mathbb{E}[\|\hat{\theta}(Y) - \theta^\star\|_2^2] \le
540 \, \mathfrak{m}_{d, p}(\sigma)$. -/
theorem supRisk_argmin_unitLpBall_le_of_lt_one {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) {σ : ℝ} (hσ : 0 < σ)
    {θhat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hmeas : Measurable θhat)
    (hmem : ∀ y, θhat y ∈ unitLpBall d (ENNReal.ofReal p))
    (hmin : ∀ y, ∀ θ ∈ unitLpBall d (ENNReal.ofReal p), ‖y - θhat y‖ ≤ ‖y - θ‖) :
    supRisk θhat (unitLpBall d (ENNReal.ofReal p)) σ ≤
      ENNReal.ofReal (540 * controlFn d (ENNReal.ofReal p) σ) := by
  have hbase := supRisk_argmin_unitLpBall_le_epsSparseSq_min hp0 hp1 σ hmeas hmem hmin
  have hp_lt2 : ENNReal.ofReal p < 2 := by
    rw [← ENNReal.ofReal_ofNat]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by linarith)
  refine hbase.trans (ENNReal.ofReal_le_ofReal ?_)
  by_cases hhi : (1 + Real.log (d : ℝ))⁻¹ ≤ σ ^ 2
  · rw [controlFn_high_noise hp_lt2 hhi, mul_one]
    linarith [min_le_right (σ ^ 2 * (d : ℝ)) (min 1 (epsSparseSq d p σ)),
      min_le_left (1 : ℝ) (epsSparseSq d p σ)]
  · push Not at hhi
    by_cases hlo : σ ^ 2 < (d : ℝ) ^ (-(2 / p))
    · rw [controlFn_low_noise hp_lt2 hhi (by simpa [ENNReal.toReal_ofReal hp0.le] using hlo)]
      nlinarith [min_le_left (σ ^ 2 * (d : ℝ)) (min 1 (epsSparseSq d p σ)),
        mul_nonneg (sq_nonneg σ) (Nat.cast_nonneg d)]
    · push Not at hlo
      rw [controlFn_mid_noise hp_lt2 (by simpa [ENNReal.toReal_ofReal hp0.le] using hlo) hhi,
        ENNReal.toReal_ofReal hp0.le]
      have h1 : min (σ ^ 2 * (d : ℝ)) (min 1 (epsSparseSq d p σ)) ≤ epsSparseSq d p σ :=
        (min_le_right _ _).trans (min_le_right _ _)
      have hu_ge1 := log_exp_mul_d_rpow_ge_one hd hp0 hσ hlo
      have hnn := Real.rpow_nonneg (mul_nonneg (sq_nonneg σ) (by linarith)) (1 - p / 2)
      have hraw := epsSparseSq_le_mid_raw hd hp0 hp1 hσ hlo hhi.le
      linarith

/-- **Proposition `prop:mle-risk-bound-sparse`(ii)** ($p \in (0, 1)$, MLE):
for $d \ge 1$, $p \in (0, 1)$, and $\sigma > 0$,
$\mathcal{R}^{\mathsf{MLE}}(\mathsf{B}_p^d, \sigma) \le 540 \, \mathfrak{m}_{d, p}(\sigma)$. -/
theorem mleRisk_unitLpBall_le_of_lt_one {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) {σ : ℝ} (hσ : 0 < σ) :
    mleRisk (unitLpBall d (ENNReal.ofReal p)) σ ≤
      ENNReal.ofReal (540 * controlFn d (ENNReal.ofReal p) σ) := by
  have hne : (unitLpBall d (ENNReal.ofReal p)).Nonempty := ⟨0, zero_mem_unitLpBall _⟩
  have hcl : IsClosed (unitLpBall d (ENNReal.ofReal p)) :=
    unitLpBall_def _ _ ▸ isClosed_lpBall d (ENNReal.ofReal p) 1
  rw [mleRisk_def]
  exact supRisk_argmin_unitLpBall_le_of_lt_one hd hp0 hp1 hσ (measurable_mleProj _)
    (mleProj_mem hne hcl) (norm_sub_mleProj_le hne hcl)

end

end Papers.arxiv_2506_10354
