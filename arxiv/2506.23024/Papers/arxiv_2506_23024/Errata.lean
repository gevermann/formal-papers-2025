module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jerry Liu, Yasa Baig, Denise Hui Jean Lee, Rajat Vadiraj Dwaraknath, Atri Rudra, and Chris Ré,
"BWLer: Barycentric Weight Layer Elucidates a Precision-Conditioning Tradeoff for PINNs",
arXiv:2506.23024 (v1), https://arxiv.org/abs/2506.23024v1. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2506_23024.InterpolationTheory
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Analysis.Matrix.PosDef

/-!
# Almost-Sure Gram Convergence and Interpolation Discrepancy Counterexamples

Formalizes almost-sure spectral-norm convergence of the empirical Chebyshev–Gauss–Lobatto (CGL)
value Gram matrix under uniform sampling on `[-1, 1]`, together with counterexamples on canonical
interpolation carriers for the statement and proof discrepancies in Section 4.2 and Appendix D.1 of
`arXiv:2506.23024v1`: (1) almost-sure convergence `empiricalGram N M → populationGram N` under
`Measure.infinitePi (fun _ : ℕ ↦ uniformIccMeasure)`; (2) Note 1 (`N = 1`: `populationGram 1`
entries `1 / 3, 1 / 6` and `condNumSq (populationGram 1) = 3 ≠ 2`); (3) Note 2 (`N = 1, M = 2,
x̃ = ![0, 0], ε = 1 / 4`: `‖G - populationGram 1‖ ≤ ε` with `¬ G.PosDef`); and (4) Note 3
(nonzero least-squares bias at `N = 1, M = 2` and non-contraction for unscaled step size `η`).

## Main declarations

* `isProbabilityMeasure_infinitePi_uniformIccMeasure`, `tendsto_empiricalGram_populationGram_ae`.
* `barycentricBasis_one_zero`, `barycentricBasis_one_one`, `lebesgueConstant_one`,
  `populationGram_one_entries`, `populationGram_one_eigenvalues`,
  `populationGram_one_not_diagonal_and_condNumSq`.
* `not_loewner_sandwich_of_opNorm_sub_le`, `not_bwler_interpolation_formal_unrepaired`,
  `not_leastSquaresGD_unscaled_eta_contraction`,
  `not_bwler_interpolation_formal_unscaled_eta_zero_bias`.

## Source correspondence

* `sections/appendix/theory/interpolation.tex`
  (`arXiv:2506.23024v1`, Appendix D.1): Definition D.2 (a.s. limit & Note 1), Lemma D.3 (Note 2),
  Theorem D.4 / Eq. (†) (Note 3), Corollary D.5.
-/

public section

namespace Papers.arxiv_2506_23024

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator Polynomial Topology

/-! ### Section 1: Almost-Sure Spectral-Norm Convergence of Empirical Gram Matrices -/

section AlmostSureGramConvergence

/-- The countable i.i.d. uniform product measure
`Measure.infinitePi (fun _ : ℕ ↦ uniformIccMeasure)` on `ℕ → ℝ` is a probability measure. -/
theorem isProbabilityMeasure_infinitePi_uniformIccMeasure :
    IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ ↦ uniformIccMeasure) := by
  have _ : IsProbabilityMeasure uniformIccMeasure := isProbabilityMeasure_uniformIccMeasure
  infer_instance

private lemma norm_sub_le_of_loewner_sandwich {p : ℕ} (hp : 1 ≤ p)
    {S G : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) (hG : G.IsSymm) {δ : ℝ} (hδ : 0 ≤ δ)
    (hlo : (1 - δ) • S ≤ G) (hhi : G ≤ (1 + δ) • S) : ‖G - S‖ ≤ δ * ‖S‖ := by
  have _ : Nonempty (Fin p) := ⟨⟨0, by omega⟩⟩
  have hS_symm : S.IsSymm := Matrix.isHermitian_iff_isSymm.mp hS.isHermitian
  have hGS_symm : (G - S).IsSymm := hG.sub hS_symm
  have hS_le : S ≤ ‖S‖ • (1 : Matrix (Fin p) (Fin p) ℝ) :=
    (hS_symm.lambdaMax_le_iff_le_smul_one ‖S‖).mp hS.posSemidef.lambdaMax_eq_norm.le
  have hδS : δ • S ≤ (δ * ‖S‖) • (1 : Matrix (Fin p) (Fin p) ℝ) := by
    rw [Matrix.le_iff, mul_smul, ← smul_sub]; exact (Matrix.le_iff.mp hS_le).smul hδ
  have h1 : G - S ≤ δ • S := by rw [Matrix.le_iff] at hhi ⊢; convert hhi using 1; module
  have h2 : -(G - S) ≤ δ • S := by rw [Matrix.le_iff] at hlo ⊢; convert hlo using 1; module
  exact (hGS_symm.norm_le_iff_lambdaMax_le (δ * ‖S‖)).mpr
    ⟨(hGS_symm.lambdaMax_le_iff_le_smul_one _).mpr (h1.trans hδS),
      (hGS_symm.neg.lambdaMax_le_iff_le_smul_one _).mpr (h2.trans hδS)⟩

private lemma isClosed_posSemidef_mat {p : ℕ} :
    IsClosed {A : Matrix (Fin p) (Fin p) ℝ | A.PosSemidef} := by
  rw [show {A : Matrix (Fin p) (Fin p) ℝ | A.PosSemidef} =
      {A : Matrix (Fin p) (Fin p) ℝ | A.IsHermitian} ∩
        ⋂ v : Fin p → ℝ, {A : Matrix (Fin p) (Fin p) ℝ | 0 ≤ star v ⬝ᵥ A *ᵥ v} by
    ext A; simp [Matrix.posSemidef_iff_dotProduct_mulVec]]
  refine (isClosed_eq continuous_id.matrix_conjTranspose continuous_id).inter
    (isClosed_iInter fun v ↦ ?_)
  let φ : Matrix (Fin p) (Fin p) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun A ↦ v ⬝ᵥ A *ᵥ v
      map_add' := fun _ _ ↦ by simp [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun _ _ ↦ by simp [Matrix.smul_mulVec, dotProduct_smul] }
  simpa [φ] using isClosed_le continuous_const φ.toContinuousLinearMap.continuous

private lemma measurableSet_loewner_event (N M : ℕ)
    (S : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (δ : ℝ) :
    MeasurableSet {x : Fin M → ℝ | (1 - δ) • S ≤ empiricalGram N M x ∧
      empiricalGram N M x ≤ (1 + δ) • S} := by
  have hcont : Continuous (empiricalGram N M) := continuous_matrix fun j k ↦ by
    simp only [empiricalGram_apply]
    exact continuous_const.mul (continuous_finsetSum _ fun i _ ↦
      ((continuous_barycentricBasis N j).comp (continuous_apply i)).mul
        ((continuous_barycentricBasis N k).comp (continuous_apply i)))
  exact ((isClosed_posSemidef_mat.preimage (continuous_id.sub continuous_const)).inter
    (isClosed_posSemidef_mat.preimage (continuous_const.sub continuous_id))).measurableSet.preimage
    hcont.measurable

private lemma lebesgueConstant_pos_aux (N : ℕ) : 0 < lebesgueConstant N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hb : barycentricBasis 0 0 0 = 1 := by simpa using barycentricBasis_sum_eq_one 0 0
    have h0 : lebesgueFunction 0 0 = 1 := by simp [lebesgueFunction_def, hb]
    linarith [h0 ▸ lebesgueFunction_le_lebesgueConstant 0 ⟨by norm_num, by norm_num⟩]
  · exact zero_lt_one.trans_le (one_le_lebesgueConstant hN)

private lemma ae_eventually_loewner_sandwich (N : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let μSeq : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ uniformIccMeasure
    let S := populationGram N
    ∀ᵐ ω ∂μSeq, ∀ᶠ M in Filter.atTop,
      (1 - δ) • S ≤ empiricalGram N M (fun i : Fin M ↦ ω i) ∧
        empiricalGram N M (fun i : Fin M ↦ ω i) ≤ (1 + δ) • S := by
  have _ : IsProbabilityMeasure uniformIccMeasure := isProbabilityMeasure_uniformIccMeasure
  let μSeq : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ uniformIccMeasure
  have _ : IsProbabilityMeasure μSeq := inferInstance
  let S := populationGram N; have hS : S.PosDef := populationGram_posDef N
  let K : ℝ := S.lambdaMin⁻¹ * (lebesgueConstant N) ^ 2
  have hK : 0 < K := mul_pos (inv_pos.mpr (one_le_condNumSq_of_posDef (Nat.succ_pos N) hS).1)
    (sq_pos_of_pos (lebesgueConstant_pos_aux N))
  let c : ℝ := Matrix.chernoffUpperRate δ / K
  have hc : 0 < c := div_pos (Matrix.chernoffUpperRate_pos hδ0) hK
  let r : ℝ := Real.exp (-c)
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc)
  let bad : ℕ → Set (ℕ → ℝ) := fun M ↦
    {ω | ¬ ((1 - δ) • S ≤ empiricalGram N M (fun i : Fin M ↦ ω i) ∧
      empiricalGram N M (fun i : Fin M ↦ ω i) ≤ (1 + δ) • S)}
  have hbad_bound : ∀ M : ℕ, μSeq (bad M) ≤ ENNReal.ofReal (2 * ((N + 1 : ℕ) : ℝ) * r ^ M) := by
    intro M; rcases Nat.eq_zero_or_pos M with rfl | hM
    · exact prob_le_one.trans (ENNReal.ofReal_one.symm ▸
        ENNReal.ofReal_le_ofReal (by rw [pow_zero]; push_cast; linarith))
    · let μM : Measure (Fin M → ℝ) := Measure.pi fun _ ↦ uniformIccMeasure
      have _ : IsProbabilityMeasure μM := inferInstance
      let Gev : Set (Fin M → ℝ) :=
        {x | (1 - δ) • S ≤ empiricalGram N M x ∧ empiricalGram N M x ≤ (1 + δ) • S}
      have hG_meas : MeasurableSet Gev := measurableSet_loewner_event N M S δ
      let proj : (ℕ → ℝ) → (Fin M → ℝ) := fun ω i ↦ ω i
      have hmap : μSeq.map proj = μM := by
        dsimp [μSeq, proj, μM]
        rw [Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective, Measure.infinitePi_eq_pi]
      have hbad_eq : μSeq (bad M) = μM Gevᶜ := by
        rw [← hmap, Measure.map_apply (Measurable.of_eval (f := proj) fun i ↦
          measurable_pi_apply (i : ℕ)) hG_meas.compl]; rfl
      have hae_icc : ∀ i : Fin M, ∀ᵐ x ∂μM, x i ∈ Set.Icc (-1 : ℝ) 1 := fun i ↦ by
        refine (measurePreserving_eval (fun _ : Fin M ↦ uniformIccMeasure)
          i).quasiMeasurePreserving.ae ?_
        rw [ae_iff, uniformIccMeasure_def, smul_apply,
          show {a : ℝ | ¬ a ∈ Set.Icc (-1 : ℝ) 1} = (Set.Icc (-1 : ℝ) 1)ᶜ from rfl,
          Measure.restrict_apply' measurableSet_Icc, Set.compl_inter_self, measure_empty, smul_zero]
      have hX_bdd : ∀ i : Fin M, ∀ᵐ x ∂μM, ‖whitenedRankOne N S (x i)‖ ≤ K := fun i ↦ by
        filter_upwards [hae_icc i] with x hx; exact l2_opNorm_whitenedRankOne_le N hS hx
      have hW_cont : Continuous (whitenedRankOne N S) := by
        rw [show whitenedRankOne N S = fun x ↦ CFC.sqrt S⁻¹ *
            Matrix.vecMulVec (interpRow N x) (interpRow N x) * CFC.sqrt S⁻¹ from
          _root_.funext (whitenedRankOne_def N S)]
        exact (continuous_const.mul (continuous_matrix fun j k ↦
          (continuous_barycentricBasis N j).mul (continuous_barycentricBasis N k))).mul
          continuous_const
      have hX_mean : ∀ i : Fin M, ∫ x, whitenedRankOne N S (x i) ∂μM = 1 := fun i ↦
        (integral_map (measurable_pi_apply i).aemeasurable
          hW_cont.aestronglyMeasurable).symm.trans <| by
          rw [(measurePreserving_eval (fun _ : Fin M ↦ uniformIccMeasure) i).map_eq]
          exact integral_whitened_interpRow_uniformIcc N
      have hcher := empiricalGram_chernoff_loewner_of_indep hM hS
        (iIndepFun_pi fun _ ↦ aemeasurable_id)
        (fun i ↦ (measurable_pi_apply i).aemeasurable) hK hX_bdd hX_mean hδ0 hδ1
      dsimp only [id] at hcher
      have hgood : 1 - 2 * ((N + 1 : ℕ) : ℝ) *
          Real.exp (-(M : ℝ) * Matrix.chernoffUpperRate δ / K) ≤ μM.real Gev :=
        hcher.trans (measureReal_mono fun _ hx ↦ ⟨hx.1, hx.2.1⟩)
      have hcompl_real : μM.real Gevᶜ ≤ 2 * ((N + 1 : ℕ) : ℝ) * r ^ M := by
        rw [probReal_compl_eq_one_sub hG_meas]
        have hexp_eq : Real.exp (-(M : ℝ) * Matrix.chernoffUpperRate δ / K) = r ^ M := by
          dsimp [r, c]; rw [← Real.exp_nat_mul]; congr 1; ring
        rw [hexp_eq] at hgood; linarith
      rw [hbad_eq, ← ENNReal.ofReal_toReal (measure_ne_top μM Gevᶜ)]
      exact ENNReal.ofReal_le_ofReal hcompl_real
  have hsum_real : Summable (fun M : ℕ ↦ 2 * ((N + 1 : ℕ) : ℝ) * r ^ M) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le hr_lt).mul_left _
  have htsum_ne_top : (∑' M : ℕ, μSeq (bad M)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (ENNReal.ofReal_tsum_of_nonneg (fun M ↦ by positivity) hsum_real ▸ tsum_le_tsum hbad_bound)
  filter_upwards [MeasureTheory.ae_eventually_notMem htsum_ne_top] with ω hω
  exact hω.mono fun _ hM ↦ not_not.mp hM

/-- **Almost-sure spectral-norm convergence of the empirical Gram matrix**: under i.i.d. uniform
sampling `Measure.infinitePi (fun _ : ℕ ↦ uniformIccMeasure)` on `[-1, 1]`,
`empiricalGram N M (fun i : Fin M ↦ ω i)` converges to `populationGram N` in spectral operator norm
as `M → ∞` almost surely. -/
theorem tendsto_empiricalGram_populationGram_ae (N : ℕ) :
    let μSeq : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ uniformIccMeasure
    ∀ᵐ ω ∂μSeq, Filter.Tendsto (fun M : ℕ ↦ empiricalGram N M (fun i : Fin M ↦ ω i))
      Filter.atTop (nhds (populationGram N)) := by
  let μSeq : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ uniformIccMeasure
  let S := populationGram N; have hS : S.PosDef := populationGram_posDef N
  have hall : ∀ᵐ ω ∂μSeq, ∀ k : ℕ, ∀ᶠ M in Filter.atTop,
      (1 - 1 / ((k : ℝ) + 2)) • S ≤ empiricalGram N M (fun i : Fin M ↦ ω i) ∧
        empiricalGram N M (fun i : Fin M ↦ ω i) ≤ (1 + 1 / ((k : ℝ) + 2)) • S :=
    ae_all_iff.mpr fun k ↦ ae_eventually_loewner_sandwich N
      (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 2))
      ((div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k]))
  filter_upwards [hall] with ω hω
  rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨k, hk⟩ := exists_nat_gt (‖S‖ / ε)
  have hδS_lt : (1 / ((k : ℝ) + 2)) * ‖S‖ < ε := by
    rw [one_div_mul_eq_div, div_lt_iff₀ (by positivity)]
    have h1 : ‖S‖ < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hk; linarith
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (hω k)
  refine ⟨M₀, fun M hM ↦ ?_⟩; rw [dist_eq_norm]; obtain ⟨hlo, hhi⟩ := hM₀ M hM
  exact (norm_sub_le_of_loewner_sandwich (Nat.succ_pos N) hS
    (empiricalGram_isSymm N M (fun i : Fin M ↦ ω i)) (by positivity) hlo hhi).trans_lt hδS_lt

end AlmostSureGramConvergence

/-! ### Section 2: Degree-One Basis, Lebesgue Constant, and Erratum 1 Disproof -/

section Erratum1PopulationGram

/-- Explicit affine formula `barycentricBasis 1 0 x = (1 + x) / 2` on `ℝ`. -/
theorem barycentricBasis_one_zero (x : ℝ) : barycentricBasis 1 0 x = (1 + x) / 2 := by
  let p : ℝ[X] := Polynomial.C (1 / 2 : ℝ) * (1 + Polynomial.X)
  have hp_deg : p.natDegree ≤ 1 := Polynomial.natDegree_mul_le.trans (by
    rw [Polynomial.natDegree_C, zero_add]; exact (Polynomial.natDegree_add_le _ _).trans (by simp))
  have hp0 : p.eval (cglNode 1 0) = 1 := by simp [p, cglNode_zero]; norm_num
  have hp1 : p.eval (cglNode 1 1) = 0 := by
    have hc1 : cglNode 1 1 = -1 := cglNode_last (N := 1) le_rfl; simp [p, hc1]
  have hexact := barycentricEval_exact_poly 1 hp_deg x
  rw [barycentricEval_eq_sum, Fin.sum_univ_two, hp0, hp1] at hexact
  simpa [p, div_eq_inv_mul, add_comm] using hexact

/-- Explicit affine formula `barycentricBasis 1 1 x = (1 - x) / 2` on `ℝ`. -/
theorem barycentricBasis_one_one (x : ℝ) : barycentricBasis 1 1 x = (1 - x) / 2 := by
  have hsum := barycentricBasis_sum_eq_one 1 x
  rw [Fin.sum_univ_two, barycentricBasis_one_zero] at hsum; linarith

/-- For `N = 1`, the CGL Lebesgue constant on `[-1, 1]` equals `1`. -/
theorem lebesgueConstant_one : lebesgueConstant 1 = 1 := by
  refine le_antisymm ?_ (one_le_lebesgueConstant le_rfl)
  rw [lebesgueConstant_def]
  refine csSup_le ⟨lebesgueFunction 1 0, 0, ⟨by norm_num, by norm_num⟩, rfl⟩ fun y ⟨x, hx, hy⟩ ↦ ?_
  rw [← hy, lebesgueFunction_def, Fin.sum_univ_two, barycentricBasis_one_zero,
    barycentricBasis_one_one, abs_of_nonneg (by linarith [hx.1]),
    abs_of_nonneg (by linarith [hx.2])]; linarith

private lemma integral_quad_neg_one_one (a b c : ℝ) :
    ∫ x in (-1 : ℝ)..1, (a * x ^ 2 + b * x + c) = (2 / 3 : ℝ) * a + 2 * c := by
  let F : ℝ → ℝ := fun x ↦ a * (x ^ 3 / 3) + b * (x ^ 2 / 2) + c * x
  have hderiv : ∀ x ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt F (a * x ^ 2 + b * x + c) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ a * (t ^ 3 / 3)) (a * x ^ 2) x := by
      convert ((hasDerivAt_pow 3 x).div_const (3 : ℝ)).const_mul a using 1; ring
    have h2 : HasDerivAt (fun t : ℝ ↦ b * (t ^ 2 / 2)) (b * x) x := by
      convert ((hasDerivAt_pow 2 x).div_const (2 : ℝ)).const_mul b using 1; ring
    exact (h1.add h2).add (by simpa using (hasDerivAt_id x).const_mul c)
  have hint : IntervalIntegrable (fun x : ℝ ↦ a * x ^ 2 + b * x + c) volume (-1) 1 :=
    (((continuous_const.mul (continuous_pow 2)).add
      (continuous_const.mul continuous_id)).add continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; dsimp [F]; ring

/-- **Exact rational entries of `populationGram 1` (Erratum 1)**:
`populationGram 1 = Matrix.of ![![1 / 3, 1 / 6], ![1 / 6, 1 / 3]]`. -/
theorem populationGram_one_entries :
    populationGram 1 0 0 = 1 / 3 ∧ populationGram 1 0 1 = 1 / 6 ∧
      populationGram 1 1 0 = 1 / 6 ∧ populationGram 1 1 1 = 1 / 3 := by
  have h00 : populationGram 1 0 0 = 1 / 3 := by
    rw [populationGram_apply, show (fun x : ℝ ↦ barycentricBasis 1 0 x * barycentricBasis 1 0 x) =
        fun x : ℝ ↦ (1 / 4 : ℝ) * x ^ 2 + (1 / 2 : ℝ) * x + (1 / 4 : ℝ) by
      ext x; rw [barycentricBasis_one_zero]; ring, integral_quad_neg_one_one]; ring
  have h01 : populationGram 1 0 1 = 1 / 6 := by
    rw [populationGram_apply, show (fun x : ℝ ↦ barycentricBasis 1 0 x * barycentricBasis 1 1 x) =
        fun x : ℝ ↦ (-1 / 4 : ℝ) * x ^ 2 + (0 : ℝ) * x + (1 / 4 : ℝ) by
      ext x; rw [barycentricBasis_one_zero, barycentricBasis_one_one]; ring,
      integral_quad_neg_one_one]; ring
  have h10 : populationGram 1 1 0 = 1 / 6 := by
    simpa [Matrix.transpose_apply, h01] using congrFun (congrFun (populationGram_isSymm 1).eq 0) 1
  have h11 : populationGram 1 1 1 = 1 / 3 := by
    rw [populationGram_apply, show (fun x : ℝ ↦ barycentricBasis 1 1 x * barycentricBasis 1 1 x) =
        fun x : ℝ ↦ (1 / 4 : ℝ) * x ^ 2 + (-1 / 2 : ℝ) * x + (1 / 4 : ℝ) by
      ext x; rw [barycentricBasis_one_one]; ring, integral_quad_neg_one_one]; ring
  exact ⟨h00, h01, h10, h11⟩

private lemma bisymm_fin_two_lambda {A : Matrix (Fin 2) (Fin 2) ℝ} {a b : ℝ}
    (h00 : A 0 0 = a) (h01 : A 0 1 = b) (h10 : A 1 0 = b) (h11 : A 1 1 = a) :
    A.IsSymm ∧ A.lambdaMax = max (a + b) (a - b) ∧ A.lambdaMin = min (a + b) (a - b) := by
  have hsym : A.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.transpose_apply, h00, h01, h10, h11]
  have hquad : ∀ u : Fin 2 → ℝ, u ⬝ᵥ (A *ᵥ u) =
      ((a + b) / 2) * (u 0 + u 1) ^ 2 + ((a - b) / 2) * (u 0 - u 1) ^ 2 := fun u ↦ by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, h00, h01, h10, h11]; ring
  have hnorm_id : ∀ u : Fin 2 → ℝ, u ⬝ᵥ u = ((u 0 + u 1) ^ 2 + (u 0 - u 1) ^ 2) / 2 := fun u ↦ by
    simp only [dotProduct, Fin.sum_univ_two]; ring
  have hmax_le : A.lambdaMax ≤ max (a + b) (a - b) := by
    rw [hsym.lambdaMax_le_iff_le_smul_one, Matrix.le_iff]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.smul _ |>.sub hsym)) fun u ↦ ?_
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, hquad u, hnorm_id u]
    nlinarith [le_max_left (a + b) (a - b), le_max_right (a + b) (a - b),
      sq_nonneg (u 0 + u 1), sq_nonneg (u 0 - u 1)]
  have hmax_ge : max (a + b) (a - b) ≤ A.lambdaMax := by
    have hhi := Matrix.le_iff.mp ((hsym.lambdaMax_le_iff_le_smul_one A.lambdaMax).mp le_rfl)
    have hv1 := hhi.re_dotProduct_nonneg ![1, 1]; have hv2 := hhi.re_dotProduct_nonneg ![1, -1]
    simp only [RCLike.re_to_real, star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, hquad, hnorm_id,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hv1 hv2
    exact max_le (by linarith) (by linarith)
  have hmin_ge : min (a + b) (a - b) ≤ A.lambdaMin := by
    rw [hsym.le_lambdaMin_iff_smul_one_le, Matrix.le_iff]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr (hsym.sub (Matrix.isSymm_one.smul _))) fun u ↦ ?_
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, hquad u, hnorm_id u]
    nlinarith [min_le_left (a + b) (a - b), min_le_right (a + b) (a - b),
      sq_nonneg (u 0 + u 1), sq_nonneg (u 0 - u 1)]
  have hmin_le : A.lambdaMin ≤ min (a + b) (a - b) := by
    have hlo := Matrix.le_iff.mp ((hsym.le_lambdaMin_iff_smul_one_le A.lambdaMin).mp le_rfl)
    have hv1 := hlo.re_dotProduct_nonneg ![1, 1]; have hv2 := hlo.re_dotProduct_nonneg ![1, -1]
    simp only [RCLike.re_to_real, star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, hquad, hnorm_id,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hv1 hv2
    exact le_min (by linarith) (by linarith)
  exact ⟨hsym, le_antisymm hmax_le hmax_ge, le_antisymm hmin_le hmin_ge⟩

/-- Extremal eigenvalues of `populationGram 1`: `lambdaMax = 1 / 2` and `lambdaMin = 1 / 6`. -/
theorem populationGram_one_eigenvalues :
    (populationGram 1).lambdaMax = 1 / 2 ∧ (populationGram 1).lambdaMin = 1 / 6 := by
  obtain ⟨h00, h01, h10, h11⟩ := populationGram_one_entries
  obtain ⟨-, hmax, hmin⟩ := bisymm_fin_two_lambda h00 h01 h10 h11
  exact ⟨hmax.trans (by norm_num), hmin.trans (by norm_num)⟩

/-- **Disproof of diagonal Clenshaw–Curtis formula and `κ²(G_pop) = 2` (Erratum 1)**:
at `N = 1`, `populationGram 1` has nonzero off-diagonal entry `populationGram 1 0 1 = 1 / 6 ≠ 0`,
diagonal entry `1 / 3 ≠ π / 2`, and squared spectral condition number `3 ≠ 2`. -/
theorem populationGram_one_not_diagonal_and_condNumSq :
    populationGram 1 0 1 ≠ 0 ∧ populationGram 1 0 0 ≠ Real.pi / 2 ∧
      condNumSq (populationGram 1) = 3 ∧ condNumSq (populationGram 1) ≠ 2 := by
  obtain ⟨h00, h01, -, -⟩ := populationGram_one_entries
  obtain ⟨hmax, hmin⟩ := populationGram_one_eigenvalues
  have hcond : condNumSq (populationGram 1) = 3 := by rw [condNumSq_def, hmax, hmin]; norm_num
  refine ⟨by rw [h01]; norm_num, ?_, hcond, by rw [hcond]; norm_num⟩
  rw [h00]; linarith [Real.pi_gt_three]

end Erratum1PopulationGram

/-! ### Section 3: Additive Spectral Norm vs. Multiplicative Loewner Sandwich (Erratum 2) -/

/-- **Disproof of unwhitened additive-to-multiplicative Loewner implication (Erratum 2)**:
at `N = 1, M = 2, x̃ = ![0, 0] ⊂ [-1, 1]`, and `ε = 1 / 4 ∈ (0, 1 / 2)`, `G = empiricalGram 1 2 x̃`
has all entries `1 / 4` and satisfies `‖G - populationGram 1‖ ≤ ε`, yet `¬ G.PosDef` and
`¬ ((1 - ε) • populationGram 1 ≤ G)`. -/
theorem not_loewner_sandwich_of_opNorm_sub_le :
    let xTilde : Fin 2 → ℝ := ![0, 0]; let G := empiricalGram 1 2 xTilde
    let S := populationGram 1; let ε : ℝ := 1 / 4
    0 < ε ∧ ε < 1 / 2 ∧ (∀ i, xTilde i ∈ Set.Icc (-1 : ℝ) 1) ∧
      (G 0 0 = 1 / 4 ∧ G 0 1 = 1 / 4 ∧ G 1 0 = 1 / 4 ∧ G 1 1 = 1 / 4) ∧
      ‖G - S‖ ≤ ε ∧ ¬ ((1 - ε) • S ≤ G) ∧ ¬ G.PosDef := by
  let xTilde : Fin 2 → ℝ := ![0, 0]; let ε : ℝ := 1 / 4
  let G : Matrix (Fin 2) (Fin 2) ℝ := empiricalGram 1 2 xTilde
  let S : Matrix (Fin 2) (Fin 2) ℝ := populationGram 1
  have hb0 : barycentricBasis 1 0 0 = 1 / 2 := by rw [barycentricBasis_one_zero]; norm_num
  have hb1 : barycentricBasis 1 1 0 = 1 / 2 := by rw [barycentricBasis_one_one]; norm_num
  have hG : ∀ j k : Fin 2, G j k = 1 / 4 := fun j k ↦ by
    fin_cases j <;> fin_cases k <;>
      simp [G, xTilde, empiricalGram_apply, Fin.sum_univ_two, hb0, hb1] <;> norm_num
  obtain ⟨hS00, hS01, hS10, hS11⟩ := populationGram_one_entries
  obtain ⟨hGS_symm, hGS_max, -⟩ := bisymm_fin_two_lambda (A := G - S) (a := -1 / 12) (b := 1 / 12)
    (by simp [S, hG 0 0, hS00]; norm_num) (by simp [S, hG 0 1, hS01]; norm_num)
    (by simp [S, hG 1 0, hS10]; norm_num) (by simp [S, hG 1 1, hS11]; norm_num)
  obtain ⟨-, hnegGS_max, -⟩ := bisymm_fin_two_lambda (A := -(G - S)) (a := 1 / 12) (b := -1 / 12)
    (by simp [S, hG 0 0, hS00]; norm_num) (by simp [S, hG 0 1, hS01]; norm_num)
    (by simp [S, hG 1 0, hS10]; norm_num) (by simp [S, hG 1 1, hS11]; norm_num)
  have hnorm : ‖G - S‖ ≤ ε := (hGS_symm.norm_le_iff_lambdaMax_le ε).mpr
    ⟨by rw [hGS_max]; norm_num [ε], by rw [hnegGS_max]; norm_num [ε]⟩
  have hnot_pd : ¬ G.PosDef := by
    intro hpd; let v : Fin 2 → ℝ := ![1, -1]
    have hpos := hpd.dotProduct_mulVec_pos (x := v) (fun h ↦ by simpa [v] using congrFun h 0)
    have hzero : star v ⬝ᵥ (G *ᵥ v) = 0 := by
      simp only [v, star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, hG]; norm_num
    linarith
  exact ⟨by norm_num [ε], by norm_num [ε], fun i ↦ by fin_cases i <;> simp,
    ⟨hG 0 0, hG 0 1, hG 1 0, hG 1 1⟩, hnorm, fun hlo ↦ hnot_pd (posDef_of_loewner_sandwich
      (populationGram_posDef 1) (empiricalGram_isSymm 1 2 xTilde) (by norm_num [ε]) hlo), hnot_pd⟩

/-! ### Section 4: Least-Squares Bias and Unscaled Step-Size Disproofs (Erratum 3) -/

/-- **Disproof of the bias-free two-term interpolation bound (Erratum 3a)**:
at `N = 1`, `M = 2`, `x̃ = ![9 / 10, 1] ⊂ [-1, 1]`, `ρ = 2`, `F(z) = 2 z^2 - 1` (`T_2`), and
`M_f = 17 / 8`, `(Lᵀ L).PosDef` holds and the paper's unscaled step size `1 / λ_max(Lᵀ L)`
coincides with the optimal scaled step size `M / (2 λ_max(Lᵀ L))`, yet nonzero least-squares
approximation bias causes `|f(-1) - p_1^{(t)}(-1)|` to strictly exceed the two-term bound
`2 M_f / (ρ^N - 1) + ‖θ⋆‖₂ Λ_N exp(-t / κ²(L))` for sufficiently large `t`. -/
theorem not_bwler_interpolation_formal_unrepaired :
    let xTilde : Fin 2 → ℝ := ![9 / 10, 1]; let F : ℂ → ℂ := fun z ↦ 2 * z ^ 2 - 1
    let M_f : ℝ := 17 / 8; let f : ℝ → ℝ := fun x ↦ 2 * x ^ 2 - 1
    let θStar : Fin 2 → ℝ := fun j ↦ f (cglNode 1 j); let L := interpMatrix 1 2 xTilde
    let yTilde : Fin 2 → ℝ := fun i ↦ f (xTilde i)
    (1 : ℝ) < 2 ∧ DifferentiableOn ℂ F (Complex.bernsteinEllipse 2) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, (F (x : ℂ)).im = 0) ∧
      (∀ z ∈ Complex.bernsteinEllipse 2, ‖F z‖ ≤ M_f) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, f x = (F (x : ℂ)).re) ∧
      (∀ i, xTilde i ∈ Set.Icc (-1 : ℝ) 1) ∧ (Lᵀ * L).PosDef ∧
      (1 : ℝ) / (Lᵀ * L).lambdaMax = (2 : ℝ) / (2 * (Lᵀ * L).lambdaMax) ∧
      ∃ t : ℕ, 2 * M_f / ((2 : ℝ) ^ (1 : ℕ) - 1) +
          ‖WithLp.toLp 2 θStar‖ * lebesgueConstant 1 * Real.exp (-(t : ℝ) / matCondSq L) <
        |f (-1) - barycentricEval 1 (leastSquaresGD 2 L yTilde (1 / (Lᵀ * L).lambdaMax) 0 t)
          (-1)| := by
  let xTilde : Fin 2 → ℝ := ![9 / 10, 1]; let F : ℂ → ℂ := fun z ↦ 2 * z ^ 2 - 1
  let M_f : ℝ := 17 / 8; let f : ℝ → ℝ := fun x ↦ 2 * x ^ 2 - 1
  let θStar : Fin 2 → ℝ := fun j ↦ f (cglNode 1 j); let yTilde : Fin 2 → ℝ := fun i ↦ f (xTilde i)
  let L : Matrix (Fin 2) (Fin 2) ℝ := interpMatrix 1 2 xTilde
  have hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse 2) := fun _ _ ↦
    (((differentiableAt_id.pow 2).const_mul 2).sub
      (differentiableAt_const 1)).differentiableWithinAt
  have hF_real : ∀ x ∈ Set.Icc (-1 : ℝ) 1, (F (x : ℂ)).im = 0 := fun x _ ↦ by
    rw [show F (x : ℂ) = ((2 * x ^ 2 - 1 : ℝ) : ℂ) by dsimp [F]; push_cast; ring, Complex.ofReal_im]
  have hF_re : ∀ x ∈ Set.Icc (-1 : ℝ) 1, f x = (F (x : ℂ)).re := fun x _ ↦ by
    rw [show F (x : ℂ) = ((2 * x ^ 2 - 1 : ℝ) : ℂ) by dsimp [F]; push_cast; ring, Complex.ofReal_re]
  have hF_bound : ∀ z ∈ Complex.bernsteinEllipse 2, ‖F z‖ ≤ M_f := fun z hz ↦ by
    rw [← show (Polynomial.Chebyshev.T ℂ (2 : ℕ)).eval z = F z by
      simp [F, Polynomial.Chebyshev.T_two]]
    exact (norm_chebyshevT_bernsteinEllipse_le (by norm_num : (1 : ℝ) < 2) 2 hz).trans
      (by norm_num [M_f])
  have hxIcc : ∀ i, xTilde i ∈ Set.Icc (-1 : ℝ) 1 := fun i ↦ by
    fin_cases i; · simp [xTilde]; norm_num
    · simp [xTilde]
  have hL : L 0 0 = 19 / 20 ∧ L 0 1 = 1 / 20 ∧ L 1 0 = 1 ∧ L 1 1 = 0 :=
    ⟨by simp [L, xTilde, interpMatrix_apply, barycentricBasis_one_zero]; norm_num,
     by simp [L, xTilde, interpMatrix_apply, barycentricBasis_one_one]; norm_num,
     by simp [L, xTilde, interpMatrix_apply, barycentricBasis_one_zero],
     by simp [L, xTilde, interpMatrix_apply, barycentricBasis_one_one]⟩
  obtain ⟨hL00, hL01, hL10, hL11⟩ := hL
  have hInj : Function.Injective L.mulVec := by
    intro u v huv; have hr1 := congrFun huv 1; have hr0 := congrFun huv 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hL00, hL01, hL10, hL11] at hr1 hr0
    ext j; fin_cases j <;> dsimp <;> linarith
  have hPD : (Lᵀ * L).PosDef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.conjTranspose_mul_self L hInj
  have heta : (1 : ℝ) / (Lᵀ * L).lambdaMax = (2 : ℝ) / (2 * (Lᵀ * L).lambdaMax) := by ring
  let θHat : Fin 2 → ℝ := ![1, -33 / 5]
  have hLw : L *ᵥ θHat = yTilde := by
    ext i; fin_cases i <;> simp [θHat, yTilde, f, xTilde, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, hL00, hL01, hL10, hL11] <;> norm_num
  have hbary_hat : barycentricEval 1 θHat (-1) = -33 / 5 := by
    rw [← cglNode_last (N := 1) le_rfl, barycentricEval_node]; simp [θHat]
  have hκ_pos : 0 < matCondSq L := by
    rw [matCondSq_def]; linarith [(one_le_condNumSq_of_posDef (by omega) hPD).2]
  let A_sum : ℝ := lebesgueConstant 1 * ‖WithLp.toLp 2 θHat‖ +
    ‖WithLp.toLp 2 θStar‖ * lebesgueConstant 1
  have hC_pos : 0 < A_sum + 1 := by
    dsimp [A_sum]; have h1 := one_le_lebesgueConstant (N := 1) le_rfl; positivity
  obtain ⟨t, ht⟩ := exists_nat_gt ((A_sum + 1) * matCondSq L)
  have hu_gt : A_sum + 1 < (t : ℝ) / matCondSq L := (lt_div_iff₀ hκ_pos).mpr ht
  have hexp_le : Real.exp (-(t : ℝ) / matCondSq L) ≤ 1 / ((t : ℝ) / matCondSq L + 1) := by
    rw [neg_div, Real.exp_neg, one_div]
    exact inv_anti₀ (by linarith) (Real.add_one_le_exp ((t : ℝ) / matCondSq L))
  have hprod_lt : A_sum * Real.exp (-(t : ℝ) / matCondSq L) < 1 := by
    refine (mul_le_mul (by linarith) hexp_le (Real.exp_nonneg _) hC_pos.le).trans_lt ?_
    rw [mul_one_div]; exact (div_lt_one (by linarith)).mpr (by linarith)
  have hopt := leastSquaresGD_norm_sub_le_optimal (by omega) (by omega) L hPD yTilde 0 θHat
    (congrArg Lᵀ.mulVec hLw) t
  have hgd_dist : ‖WithLp.toLp 2 (leastSquaresGD 2 L yTilde (1 / (Lᵀ * L).lambdaMax) 0 t - θHat)‖ ≤
      Real.exp (-(t : ℝ) / matCondSq L) * ‖WithLp.toLp 2 θHat‖ := by
    rw [heta, matCondSq_def, condNumSq_def, ← show ‖WithLp.toLp 2 ((0 : Fin 2 → ℝ) - θHat)‖ =
      ‖WithLp.toLp 2 θHat‖ by rw [zero_sub, WithLp.toLp_neg, norm_neg]]; exact hopt.1.trans hopt.2
  have hbary_dist : |barycentricEval 1 (leastSquaresGD 2 L yTilde (1 / (Lᵀ * L).lambdaMax) 0 t)
        (-1) - (-33 / 5)| ≤
      lebesgueConstant 1 * ‖WithLp.toLp 2 θHat‖ * Real.exp (-(t : ℝ) / matCondSq L) := by
    rw [← hbary_hat]; exact (abs_barycentricEval_sub_le 1 _ θHat ⟨by norm_num, by norm_num⟩).trans
      ((mul_le_mul_of_nonneg_left hgd_dist (zero_le_one.trans
        (one_le_lebesgueConstant le_rfl))).trans_eq (by ring))
  refine ⟨by norm_num, hF_diff, hF_real, hF_bound, hF_re, hxIcc, hPD, heta, t, ?_⟩
  change 2 * M_f / ((2 : ℝ) ^ (1 : ℕ) - 1) +
      ‖WithLp.toLp 2 θStar‖ * lebesgueConstant 1 * Real.exp (-(t : ℝ) / matCondSq L) <
    |f (-1) - barycentricEval 1 (leastSquaresGD 2 L yTilde (1 / (Lᵀ * L).lambdaMax) 0 t) (-1)|
  have htri := abs_sub_le (f (-1))
    (barycentricEval 1 (leastSquaresGD 2 L yTilde (1 / (Lᵀ * L).lambdaMax) 0 t) (-1))
    (barycentricEval 1 θHat (-1))
  rw [show f (-1) = 1 by dsimp [f]; norm_num, hbary_hat, show |(1 : ℝ) - -33 / 5| = 38 / 5 by
    norm_num] at htri
  rw [show 2 * M_f / ((2 : ℝ) ^ (1 : ℕ) - 1) = 17 / 4 by dsimp [M_f]; norm_num]
  dsimp [A_sum] at hprod_lt; linarith

/-- **Disproof of gradient-descent contraction for unscaled step size (Erratum 3b)**:
for `M = 1, p = 1, A = 1, b = ![1], θ⋆ = ![1]`, `(Aᵀ A).PosDef` and `A *ᵥ θ⋆ = b` hold, yet
`η = 1 / λ_max(Aᵀ A) = 1` gives `‖θ^{(1)} - θ⋆‖₂ = 1 > exp(-1 / κ²(A)) ‖θ⋆‖₂`. -/
theorem not_leastSquaresGD_unscaled_eta_contraction :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1; let b : Fin 1 → ℝ := ![1]
    let θStar : Fin 1 → ℝ := ![1]; let η : ℝ := 1 / (Aᵀ * A).lambdaMax
    (Aᵀ * A).PosDef ∧ A *ᵥ θStar = b ∧
      ‖WithLp.toLp 2 (leastSquaresGD 1 A b η 0 1 - θStar)‖ = 1 ∧
      Real.exp (-(1 : ℝ) / matCondSq A) * ‖WithLp.toLp 2 θStar‖ <
        ‖WithLp.toLp 2 (leastSquaresGD 1 A b η 0 1 - θStar)‖ := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1; let b : Fin 1 → ℝ := ![1]
  let θStar : Fin 1 → ℝ := ![1]; let η : ℝ := 1 / (Aᵀ * A).lambdaMax
  have hATA : Aᵀ * A = 1 := by simp [A]
  have hκ : matCondSq A = 1 := by
    rw [matCondSq_def, hATA, condNumSq_def, Matrix.lambdaMax_one, Matrix.lambdaMin_one, div_one]
  have hnorm_one : ‖WithLp.toLp 2 (![1] : Fin 1 → ℝ)‖ = 1 := by
    have hsq := EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 (![1] : Fin 1 → ℝ))
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero, one_pow] at hsq
    nlinarith [norm_nonneg (WithLp.toLp 2 (![1] : Fin 1 → ℝ))]
  have hdiff : leastSquaresGD 1 A b η 0 1 - θStar = ![1] := by
    have heta : η = 1 := by simp [η, hATA, Matrix.lambdaMax_one]
    ext i; fin_cases i; simp [leastSquaresGD_succ, leastSquaresGD_zero, leastSquaresGrad_def,
      heta, A, b, θStar]; norm_num
  have hgd_norm : ‖WithLp.toLp 2 (leastSquaresGD 1 A b η 0 1 - θStar)‖ = 1 := hdiff ▸ hnorm_one
  refine ⟨by rw [hATA]; exact Matrix.PosDef.one, Matrix.one_mulVec θStar, hgd_norm, ?_⟩
  change Real.exp (-(1 : ℝ) / matCondSq A) * ‖WithLp.toLp 2 θStar‖ <
    ‖WithLp.toLp 2 (leastSquaresGD 1 A b η 0 1 - θStar)‖
  rw [hgd_norm, hκ, hnorm_one, mul_one, show -(1 : ℝ) / 1 = -1 by norm_num]
  exact Real.exp_lt_one_iff.mpr (by norm_num)

/-- **Zero-bias degree-`1` disproof for unscaled step size (Erratum 3b on `interpMatrix`)**:
at `N = 1, M = 4, x̃ = ![1, 1, -1, -1]`, and `f(x) = 1` (`F(z) = 1, ρ = 100, M_f = 1`),
`(Lᵀ L).PosDef` and `L *ᵥ θ⋆ = ỹ` hold, yet `η = 1 / λ_max(Lᵀ L) = 1 / 2` violates both the
contraction claim at `t = 1` and the supremum bound at `t = 2, x = 1`. -/
theorem not_bwler_interpolation_formal_unscaled_eta_zero_bias :
    let xTilde : Fin 4 → ℝ := ![1, 1, -1, -1]; let L := interpMatrix 1 4 xTilde
    let F : ℂ → ℂ := fun _ ↦ 1; let f : ℝ → ℝ := fun _ ↦ 1
    let θStar : Fin 2 → ℝ := fun j ↦ f (cglNode 1 j); let yTilde : Fin 4 → ℝ := fun i ↦ f (xTilde i)
    let η : ℝ := 1 / (Lᵀ * L).lambdaMax
    (∀ i, xTilde i ∈ Set.Icc (-1 : ℝ) 1) ∧ (Lᵀ * L).PosDef ∧ L *ᵥ θStar = yTilde ∧
      DifferentiableOn ℂ F (Complex.bernsteinEllipse 100) ∧
      (∀ z ∈ Complex.bernsteinEllipse 100, ‖F z‖ ≤ (1 : ℝ)) ∧
      Real.exp (-(1 : ℝ) / matCondSq L) * ‖WithLp.toLp 2 θStar‖ <
        ‖WithLp.toLp 2 (leastSquaresGD 4 L yTilde η 0 1 - θStar)‖ ∧
      2 * (1 : ℝ) / ((100 : ℝ) ^ (1 : ℕ) - 1) +
          ‖WithLp.toLp 2 θStar‖ * lebesgueConstant 1 * Real.exp (-(2 : ℝ) / matCondSq L) <
        |f 1 - barycentricEval 1 (leastSquaresGD 4 L yTilde η 0 2) 1| := by
  let xTilde : Fin 4 → ℝ := ![1, 1, -1, -1]; let F : ℂ → ℂ := fun _ ↦ 1; let f : ℝ → ℝ := fun _ ↦ 1
  let L : Matrix (Fin 4) (Fin 2) ℝ := interpMatrix 1 4 xTilde
  let θStar : Fin 2 → ℝ := fun j ↦ f (cglNode 1 j); let yTilde : Fin 4 → ℝ := fun i ↦ f (xTilde i)
  let η : ℝ := 1 / (Lᵀ * L).lambdaMax
  have hLTL : Lᵀ * L = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext j k; fin_cases j <;> fin_cases k <;> simp [L, xTilde, Matrix.mul_apply, Fin.sum_univ_four,
      interpMatrix_apply, barycentricBasis_one_zero, barycentricBasis_one_one] <;> norm_num
  have hExact : L *ᵥ θStar = yTilde := by
    ext i; rw [interpMatrix_mulVec_eq_barycentricEval, barycentricEval_eq_sum]
    simpa [θStar, f] using barycentricBasis_sum_eq_one 1 (xTilde i)
  have hmax : (Lᵀ * L).lambdaMax = 2 := by
    rw [hLTL, Matrix.isSymm_one.lambdaMax_smul (by norm_num), Matrix.lambdaMax_one, mul_one]
  have hmin : (Lᵀ * L).lambdaMin = 2 := by
    rw [hLTL, Matrix.isSymm_one.lambdaMin_smul (by norm_num), Matrix.lambdaMin_one, mul_one]
  have heta : η = 1 / 2 := by simp [η, hmax]
  have hκ : matCondSq L = 1 := by rw [matCondSq_def, condNumSq_def, hmax, hmin]; norm_num
  have hgrad_eq : ∀ θ : Fin 2 → ℝ, leastSquaresGrad 4 L yTilde θ = θ - θStar := fun θ ↦ by
    rw [leastSquaresGrad_def, ← hExact, ← Matrix.mulVec_sub, Matrix.mulVec_mulVec, hLTL,
      Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul]; norm_num
  have hgd1 : leastSquaresGD 4 L yTilde η 0 1 = (1 / 2 : ℝ) • θStar := by
    rw [leastSquaresGD_succ, leastSquaresGD_zero, hgrad_eq, heta]; module
  have hgd2 : leastSquaresGD 4 L yTilde η 0 2 = (3 / 4 : ℝ) • θStar := by
    rw [leastSquaresGD_succ, hgd1, hgrad_eq, heta]; module
  have hθ_sq : ‖WithLp.toLp 2 θStar‖ ^ 2 = 2 := by
    have hsq := EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 θStar)
    simp only [Fin.sum_univ_two, θStar, f, one_pow] at hsq; linarith
  have hθ_pos : 0 < ‖WithLp.toLp 2 θStar‖ := by nlinarith [norm_nonneg (WithLp.toLp 2 θStar)]
  have hθ_lt : ‖WithLp.toLp 2 θStar‖ < 3 / 2 := by nlinarith [norm_nonneg (WithLp.toLp 2 θStar)]
  have hgd1_norm : ‖WithLp.toLp 2 (leastSquaresGD 4 L yTilde η 0 1 - θStar)‖ =
      (1 / 2 : ℝ) * ‖WithLp.toLp 2 θStar‖ := by
    rw [show leastSquaresGD 4 L yTilde η 0 1 - θStar = (-1 / 2 : ℝ) • θStar by rw [hgd1]; module,
      WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]; norm_num
  have hbary2 : barycentricEval 1 (leastSquaresGD 4 L yTilde η 0 2) 1 = 3 / 4 := by
    rw [← cglNode_zero 1, barycentricEval_node, hgd2]; simp [θStar, f]
  have hexp_neg2 : Real.exp (-2 : ℝ) < 1 / 7 := by
    rw [Real.exp_neg, one_div]; refine inv_strictAnti₀ (by norm_num) ?_
    rw [show (2 : ℝ) = (2 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    nlinarith [Real.exp_one_gt_d9]
  refine ⟨fun i ↦ by fin_cases i <;> simp, hLTL ▸ Matrix.PosDef.one.smul (by norm_num),
    hExact, differentiableOn_const 1, fun _ _ ↦ by simp, ?_, ?_⟩
  · change Real.exp (-(1 : ℝ) / matCondSq L) * ‖WithLp.toLp 2 θStar‖ <
      ‖WithLp.toLp 2 (leastSquaresGD 4 L yTilde η 0 1 - θStar)‖
    rw [hgd1_norm, hκ, show -(1 : ℝ) / 1 = -1 by norm_num]
    exact mul_lt_mul_of_pos_right Real.exp_neg_one_lt_half hθ_pos
  · change 2 * (1 : ℝ) / ((100 : ℝ) ^ (1 : ℕ) - 1) +
        ‖WithLp.toLp 2 θStar‖ * lebesgueConstant 1 * Real.exp (-(2 : ℝ) / matCondSq L) <
      |f 1 - barycentricEval 1 (leastSquaresGD 4 L yTilde η 0 2) 1|
    rw [hbary2, lebesgueConstant_one, hκ, mul_one, show -(2 : ℝ) / 1 = -2 by norm_num,
      show f 1 = 1 from rfl, show |(1 : ℝ) - 3 / 4| = 1 / 4 by norm_num]
    linarith [mul_lt_mul'' hθ_lt hexp_neg2 (norm_nonneg _) (Real.exp_nonneg _)]

end Papers.arxiv_2506_23024
