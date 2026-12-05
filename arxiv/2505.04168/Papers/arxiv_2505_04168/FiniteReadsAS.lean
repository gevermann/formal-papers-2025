module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Warren, Anton Afanassiev, Forest
   Kobayashi, Young-Heon Kim, Geoffrey Schiebinger, "Principal Curves In Metric Spaces And The
   Space Of Probability Measures", arXiv:2505.04168, https://arxiv.org/abs/2505.04168v2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_04168.FiniteReads
import PaperLib.Probability.Concentration.BoundedDifferences
import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProductMeasure
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Map
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Empirical
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Measurable

/-!
# Almost-Sure Finite-Reads Consistency on the Standard Simplex

Formalization of Proposition `prop:finite-reads`, Part (2) (`arXiv:2505.04168v2`,
`main.tex:913-933, 2200-2221`) on the canonical Euclidean `L²` standard simplex
`Optimization.stdSimplex (Fin d)` under standard Lean axioms:
1. McDiarmid bounded-differences concentration for empirical `W₁` batch sampling
   (`measureReal_wassersteinOne_batchEmp_ge_le`, `main.tex:2202-2206`).
2. Conditional McDiarmid and Hoeffding concentration for multinomial finite-reads noise
   (`measureReal_wassersteinOne_noisyBatch_ge_le`, `main.tex:2209-2218`).
3. Full almost-sure weak-* convergence `Λ̂_{N,M,R} ⇀* Λ` (`finite_reads_converges_ae`)
   without subsequence extraction under `M N ≥ C * (log N)^q` (`C > 0`, `q > 1`) and
   `M N / RTotal N → 0`.
-/

public section

namespace Papers.arxiv_2505_04168

open Filter MeasureTheory ProbabilityTheory Set Topology TauCeti
open TauCeti.Probability (empiricalMeasure empiricalMeasureOfFintype empiricalMeasure_toMeasure
  empiricalMeasureOfFintype_toMeasure)
open scoped ENNReal NNReal Topology

/-! ### 1. McDiarmid Concentration for Empirical `W₁` on the Standard Simplex -/

section BatchConcentration

private lemma hasBoundedDifferences_wassersteinOne_simplex {d : ℕ}
    [CompactSpace (Optimization.stdSimplex (Fin d))]
    (ν : ProbabilityMeasure (Optimization.stdSimplex (Fin d))) {k : ℕ} (hk : 0 < k) :
    let _ : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
    HasBoundedDifferences
      (fun x : Fin k → Optimization.stdSimplex (Fin d) ↦
        (wassersteinEDist 1 ν.toMeasure (empiricalMeasureOfFintype x).toMeasure).toReal)
      (fun _ ↦ Real.sqrt 2 / k) := by
  intro _
  let hW := WassersteinCompact.homeomorphProbabilityMeasureOfCompact
    1 (Optimization.stdSimplex (Fin d)) ENNReal.one_ne_top
  rw [hasBoundedDifferences_iff]
  intro i x x' hxx'
  have hf_eq (z : Fin k → Optimization.stdSimplex (Fin d)) :
      (wassersteinEDist 1 ν.toMeasure (empiricalMeasureOfFintype z).toMeasure).toReal =
        dist (hW.symm ν) (WassersteinCompact.empiricalWasserstein 1 z) := by
    rw [WassersteinSpace.dist_def,
      WassersteinCompact.homeomorphProbabilityMeasureOfCompact_symm_apply,
      WassersteinSpace.coe_mk, WassersteinCompact.coe_empiricalWasserstein]
  rw [hf_eq x, hf_eq x', dist_comm (hW.symm ν), dist_comm (hW.symm ν)]
  refine (abs_dist_sub_le _ _ _).trans <|
    (WassersteinCompact.dist_empiricalWasserstein_one_le x x').trans ?_
  rw [Fintype.card_fin, Finset.sum_eq_single i (fun j _ hji ↦ by rw [hxx' j hji, dist_self])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  exact (mul_le_mul_of_nonneg_left (dist_stdSimplex_le_sqrt_two _ _) (by positivity)).trans_eq
    (by ring)

private lemma neg_two_mul_sq_div_sum_sqrt_two_div {k : ℕ} (hk : 0 < k) (t : ℝ) :
    -2 * t ^ 2 / ∑ _ : Fin k, (Real.sqrt 2 / k) ^ 2 = -(k : ℝ) * t ^ 2 := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, div_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp [hk_ne]

/-- **McDiarmid concentration for `W₁(μ_n, μ̂_n^M)` on `Optimization.stdSimplex (Fin d)`**:
for any `ε > 0`, there exists `M₀ > 0` such that whenever `M N ≥ M₀` and `0 ≤ t`,
`P{W₁(μ_n, μ̂_{N,n}) ≥ ε + t} ≤ exp (-M_N * t²)`. -/
theorem measureReal_wassersteinOne_batchEmp_ge_le {d : ℕ}
    (Λ : ProbabilityMeasure (ProbabilityMeasure (Optimization.stdSimplex (Fin d))))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {M : ℕ → ℕ} (hM : ∀ N, 0 < M N)
    (μ : ℕ → Ω → ProbabilityMeasure (Optimization.stdSimplex (Fin d)))
    (hμ_meas : ∀ i, Measurable (μ i))
    (X : (N : ℕ) → Fin N → Fin (M N) → Ω → Optimization.stdSimplex (Fin d))
    (hX_meas : ∀ N n m, Measurable (X N n m))
    (hX_joint : ∀ N, 0 < N → ∀ n : Fin N,
      P.map (fun ω ↦ (μ n ω, fun m ↦ X N n m ω)) =
        (Λ : Measure _) ⊗ₘ TauCeti.MeasureTheory.iidBlockKernel (M N))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ N, 0 < N → M₀ ≤ M N → ∀ n : Fin N, ∀ {t : ℝ}, 0 ≤ t →
      P.real {ω | ε + t ≤
          (wassersteinEDist 1 (μ n ω).toMeasure (batchEmp hM X N n ω).toMeasure).toReal} ≤
        Real.exp (-(M N : ℝ) * t ^ 2) := by
  let V := Optimization.stdSimplex (Fin d)
  have _ : CompactSpace V := isCompact_iff_compactSpace.1 Optimization.isCompact_stdSimplex
  obtain ⟨M₀, hM₀_pos, hunif⟩ :=
    WassersteinCompact.tendsto_uniform_integral_wassersteinOne_empiricalMeasure (V := V) hε
  refine ⟨M₀, hM₀_pos, fun N hN hMN n t ht ↦ ?_⟩
  have hm : 0 < M N := hM N
  have _ : Nonempty (Fin (M N)) := Fin.pos_iff_nonempty.mp hm
  have _ : NeZero (M N) := ⟨hm.ne'⟩
  let F : ProbabilityMeasure V × (Fin (M N) → V) → ℝ := fun p ↦
    (wassersteinEDist 1 p.1.toMeasure (empiricalMeasureOfFintype p.2).toMeasure).toReal
  have hF_meas : Measurable F := ((TauCeti.measurable_wassersteinEDist 1).comp
    (measurable_fst.prodMk (TauCeti.Probability.measurable_empiricalMeasureOfFintype.comp
      measurable_snd))).ennreal_toReal
  let S : Set (ProbabilityMeasure V × (Fin (M N) → V)) := {p | ε + t ≤ F p}
  have hS_meas : MeasurableSet S := measurableSet_le measurable_const hF_meas
  let φ : Ω → ProbabilityMeasure V × (Fin (M N) → V) := fun ω ↦ (μ n ω, fun m ↦ X N n m ω)
  have hφ_meas : Measurable φ := (hμ_meas n).prodMk (Measurable.of_eval (hX_meas N n))
  have hpre : {ω | ε + t ≤
      (wassersteinEDist 1 (μ n ω).toMeasure (batchEmp hM X N n ω).toMeasure).toReal} = φ ⁻¹' S := by
    ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, F, φ, batchEmp_apply]
  have hker_le (ν : ProbabilityMeasure V) :
      (TauCeti.MeasureTheory.iidBlockKernel (M N) ν) (Prod.mk ν ⁻¹' S) ≤
        ENNReal.ofReal (Real.exp (-(M N : ℝ) * t ^ 2)) := by
    let Ppi := Measure.pi (fun _ : Fin (M N) ↦ (ν : Measure V))
    have hmean : ∫ x', F (ν, x') ∂Ppi ≤ ε :=
      hunif (M N) hMN (Ω := Fin (M N) → V) Ppi ν (fun m x ↦ x m)
        (ProbabilityTheory.iIndepFun_pi (fun _ ↦ aemeasurable_id))
        fun m ↦ (MeasureTheory.measurePreserving_eval
          (fun _ : Fin (M N) ↦ (ν : Measure V)) m).hasLaw
    have hsub : Prod.mk ν ⁻¹' S ⊆ {x | t ≤ F (ν, x) - ∫ x', F (ν, x') ∂Ppi} := fun x hx ↦ by
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, S] at hx ⊢; linarith
    have htail :=
      (hasBoundedDifferences_wassersteinOne_simplex ν hm).measureReal_sub_integral_ge_le
        (fun _ : Fin (M N) ↦ (ν : Measure V))
        (hF_meas.comp (measurable_const.prodMk measurable_id)) ht
    rw [neg_two_mul_sq_div_sum_sqrt_two_div hm t] at htail
    rw [TauCeti.MeasureTheory.iidBlockKernel_apply, ProbabilityMeasure.toMeasure_pi]
    change Ppi (Prod.mk ν ⁻¹' S) ≤ _
    exact (measure_mono hsub).trans <|
      (ofReal_measureReal (measure_ne_top _ _)).symm.trans_le (ENNReal.ofReal_le_ofReal htail)
  rw [hpre, Measure.real_def, ← Measure.map_apply hφ_meas hS_meas, hX_joint N hN n,
    Measure.compProd_apply hS_meas]
  exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le <|
    (lintegral_mono hker_le).trans_eq (by simp)

end BatchConcentration

/-! ### 2. Conditional McDiarmid and Hoeffding Concentration for Multinomial Read Noise -/

section NoiseConcentration

private lemma hasBoundedDifferences_meanDist_simplex {d k : ℕ}
    (x : Fin k → Optimization.stdSimplex (Fin d)) :
    HasBoundedDifferences
      (fun y : Fin k → Optimization.stdSimplex (Fin d) ↦ (k : ℝ)⁻¹ * ∑ m : Fin k, dist (y m) (x m))
      (fun _ ↦ Real.sqrt 2 / k) := by
  rw [hasBoundedDifferences_iff]
  intro i y y' hyy'
  rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.sum_eq_single i
    (fun m _ hmi ↦ by rw [hyy' m hmi, sub_self]) (fun hi ↦ absurd (Finset.mem_univ i) hi),
    abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ)⁻¹)]
  exact (mul_le_mul_of_nonneg_left
    ((abs_dist_sub_le (y i) (y' i) (x i)).trans (dist_stdSimplex_le_sqrt_two _ _))
    (by positivity)).trans_eq (by ring)

private lemma integral_meanDist_multinomialReadBlock_le {d k : ℕ} [NeZero d] (hk : 0 < k)
    {r_thr : ℝ} (hr_thr : 0 < r_thr)
    (r : Fin k → ℕ) (x : Fin k → Optimization.stdSimplex (Fin d)) :
    ∫ y, ((k : ℝ)⁻¹ * ∑ m : Fin k, dist (y m) (x m))
        ∂(Measure.pi fun m : Fin k ↦ (multinomialReadMeasure (r m) (x m)).toMeasure) ≤
      Real.sqrt 2 * ((k : ℝ)⁻¹ * ∑ m : Fin k, if (r m : ℝ) ≤ r_thr then (1 : ℝ) else 0) +
        1 / Real.sqrt r_thr := by
  let μpi := Measure.pi fun m : Fin k ↦ (multinomialReadMeasure (r m) (x m)).toMeasure
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hd_int (m : Fin k) : Integrable (fun y : Fin k → Optimization.stdSimplex (Fin d) ↦
      dist (y m) (x m)) μpi :=
    Integrable.of_bound
      (((continuous_apply m).dist continuous_const).measurable).aestronglyMeasurable
      (Real.sqrt 2) (ae_of_all _ fun _ ↦ by
        rw [Real.norm_of_nonneg dist_nonneg]; exact dist_stdSimplex_le_sqrt_two _ _)
  have hterm (m : Fin k) : ∫ y, dist (y m) (x m) ∂μpi ≤
      Real.sqrt 2 * (if (r m : ℝ) ≤ r_thr then (1 : ℝ) else 0) + 1 / Real.sqrt r_thr := by
    rw [show ∫ y, dist (y m) (x m) ∂μpi =
        ∫ w, dist w (x m) ∂(multinomialReadMeasure (r m) (x m) : Measure _) by
      have heval : Measurable (Function.eval m :
          (Fin k → Optimization.stdSimplex (Fin d)) → Optimization.stdSimplex (Fin d)) :=
        measurable_pi_apply m
      rw [← (MeasureTheory.measurePreserving_eval
        (fun j : Fin k ↦ (multinomialReadMeasure (r j) (x j)).toMeasure) m).map_eq,
        integral_map heval.aemeasurable (f := fun w ↦ dist w (x m))
          (continuous_id.dist continuous_const).measurable.aestronglyMeasurable]]
    by_cases hrm : (r m : ℝ) ≤ r_thr
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hrm h, mul_one]
      have hle : ∫ w, dist w (x m) ∂(multinomialReadMeasure (r m) (x m) : Measure _) ≤
          Real.sqrt 2 :=
        (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ dist_nonneg) (integrable_const (Real.sqrt 2))
          (ae_of_all _ fun _ ↦ dist_stdSimplex_le_sqrt_two _ _)).trans_eq (by simp)
      linarith [show (0 : ℝ) ≤ 1 / Real.sqrt r_thr by positivity]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrm, mul_zero, zero_add]
      have hlt : r_thr < (r m : ℝ) := lt_of_not_ge hrm
      exact (integral_dist_multinomialReadMeasure_le (Nat.cast_pos.1 (hr_thr.trans hlt)) _).trans <|
        div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.2 hr_thr) (Real.sqrt_le_sqrt hlt.le)
  rw [integral_const_mul, integral_finsetSum _ fun m _ ↦ hd_int m]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ hterm m)
    (by positivity)).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  field_simp [hk_pos.ne']

private lemma measureReal_lowReadFrac_ge_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {k : ℕ} (hk : 0 < k)
    (R : Ω → Fin k → ℕ) (hR_meas : ∀ m, Measurable (fun ω ↦ R ω m))
    (hR_indep : iIndepFun (fun m ω ↦ R ω m) P)
    (r_thr p : ℝ) (hp : ∀ m : Fin k, P.real {ω | (R ω m : ℝ) ≤ r_thr} ≤ p)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | p + t ≤ (k : ℝ)⁻¹ * ∑ m : Fin k, if (R ω m : ℝ) ≤ r_thr then (1 : ℝ) else 0} ≤
      Real.exp (-2 * (k : ℝ) * t ^ 2) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  let Z : Fin k → Ω → ℝ := fun m ω ↦ if (R ω m : ℝ) ≤ r_thr then (1 : ℝ) else 0
  have hZ_meas (m : Fin k) : Measurable (Z m) :=
    Measurable.ite (measurableSet_le (Measurable.of_discrete.comp (hR_meas m)) measurable_const)
      measurable_const measurable_const
  have hZ_indep : iIndepFun Z P :=
    hR_indep.comp (fun _ r ↦ if (r : ℝ) ≤ r_thr then (1 : ℝ) else 0)
      (fun _ ↦ Measurable.of_discrete)
  have hZ_mean (m : Fin k) : ∫ ω, Z m ω ∂P ≤ p := by
    let B : Set Ω := {ω | (R ω m : ℝ) ≤ r_thr}
    have hB_meas : MeasurableSet B :=
      measurableSet_le (Measurable.of_discrete.comp (hR_meas m)) measurable_const
    have hZ_eq : Z m = B.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; by_cases h : (R ω m : ℝ) ≤ r_thr <;> simp [Z, B, h]
    rw [hZ_eq, integral_indicator_const (1 : ℝ) hB_meas, smul_eq_mul, mul_one]; exact hp m
  let Zc : Fin k → Ω → ℝ := fun m ω ↦ Z m ω - ∫ ω', Z m ω' ∂P
  have hsub :
      {ω | p + t ≤ (k : ℝ)⁻¹ * ∑ m : Fin k, if (R ω m : ℝ) ≤ r_thr then (1 : ℝ) else 0} ⊆
        {ω | (k : ℝ) * t ≤ ∑ m ∈ Finset.univ, Zc m ω} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hmul : (k : ℝ) * (p + t) ≤ ∑ m : Fin k, Z m ω := by
      have := mul_le_mul_of_nonneg_left hω hk_pos.le
      rwa [mul_inv_cancel_left₀ hk_pos.ne'] at this
    have hsum_mean : ∑ m : Fin k, ∫ ω', Z m ω' ∂P ≤ (k : ℝ) * p :=
      (Finset.sum_le_sum fun m _ ↦ hZ_mean m).trans_eq (by simp)
    simp only [Zc, Finset.sum_sub_distrib]; linarith
  have hhoeff := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
    (hZ_indep.comp (fun m x ↦ x - ∫ ω', Z m ω' ∂P) (fun _ ↦ measurable_id.sub measurable_const))
    (fun m (_ : m ∈ (Finset.univ : Finset (Fin k))) ↦
      ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (a := 0) (b := 1) (hZ_meas m).aemeasurable
        (ae_of_all P fun ω ↦ Set.mem_Icc.2
          (by dsimp only [Z]; split_ifs <;> constructor <;> norm_num)))
    (mul_nonneg hk_pos.le ht)
  refine (measureReal_mono hsub (measure_ne_top P _)).trans (hhoeff.trans_eq ?_)
  congr 1
  simp only [sub_zero, nnNorm_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_div,
    NNReal.coe_one, NNReal.coe_ofNat]
  field_simp [hk_pos.ne']

/-- **Exponential concentration for finite-reads noise `W₁(μ̂_{N,n}, μ̃_{N,n})`**:
combining coordinatewise bounded differences under `multinomialReadBlockKernel` with Hoeffding's
inequality on the independent low-read cell indicators gives
`P{W₁(μ̂_{N,n}, μ̃_{N,n}) ≥ √(M_N / (c * R_N)) + √2 * tail_N + (√2 + 1) * t} ≤ 2 * exp (-M_N * t²)`
for every `0 ≤ t`. -/
theorem measureReal_wassersteinOne_noisyBatch_ge_le {d : ℕ} [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {M RTotal : ℕ → ℕ} (hM : ∀ N, 0 < M N) (hRTotal : ∀ N, 0 < RTotal N)
    (X Y : (N : ℕ) → Fin N → Fin (M N) → Ω → Optimization.stdSimplex (Fin d))
    (hX_meas : ∀ N n m, Measurable (X N n m))
    (hY_meas : ∀ N n m, Measurable (Y N n m))
    (R : (N : ℕ) → Fin N → Ω → Fin (M N) → ℕ)
    (hR_meas : ∀ N n m, Measurable (fun ω ↦ R N n ω m))
    (hR_indep : ∀ N, 0 < N → ∀ n : Fin N, iIndepFun (fun m ω ↦ R N n ω m) P)
    (hY_block : ∀ N, 0 < N → ∀ n : Fin N,
      P.map (fun ω ↦ ((R N n ω, fun m ↦ X N n m ω), fun m ↦ Y N n m ω)) =
        (P.map (fun ω ↦ (R N n ω, fun m ↦ X N n m ω))) ⊗ₘ
          multinomialReadBlockKernel (M N))
    {c : ℝ} (hc : 0 < c) {N : ℕ} (hN : 0 < N) (n : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | Real.sqrt ((M N : ℝ) / (c * RTotal N)) +
        Real.sqrt 2 * (⨆ n' : Fin N, ⨆ m' : Fin (M N),
          P.real {ω' | (R N n' ω' m' : ℝ) ≤ c * ((RTotal N : ℝ) / (M N : ℝ))}) +
        (Real.sqrt 2 + 1) * t ≤
      (wassersteinEDist 1 (batchEmp hM X N n ω).toMeasure
        (batchEmp hM Y N n ω).toMeasure).toReal} ≤
      2 * Real.exp (-(M N : ℝ) * t ^ 2) := by
  let V := Optimization.stdSimplex (Fin d)
  have _ : CompactSpace V := isCompact_iff_compactSpace.1 Optimization.isCompact_stdSimplex
  have _ := isMarkovKernel_multinomialReadBlockKernel (d := d) (M N)
  have hm : 0 < M N := hM N
  have _ : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  have _ : Nonempty (Fin (M N)) := Fin.pos_iff_nonempty.mp hm
  have hM_pos : (0 : ℝ) < M N := Nat.cast_pos.2 hm
  have hR_pos : (0 : ℝ) < RTotal N := Nat.cast_pos.2 (hRTotal N)
  let r_thr : ℝ := c * ((RTotal N : ℝ) / (M N : ℝ))
  have hr_thr : 0 < r_thr := by positivity
  have hsqrt_eq : 1 / Real.sqrt r_thr = Real.sqrt ((M N : ℝ) / (c * RTotal N)) := by
    rw [← Real.sqrt_one, ← Real.sqrt_div zero_le_one]
    congr 1; dsimp only [r_thr]; field_simp [hc.ne', hM_pos.ne', hR_pos.ne']
  let tail : ℝ := ⨆ n' : Fin N, ⨆ m' : Fin (M N), P.real {ω' | (R N n' ω' m' : ℝ) ≤ r_thr}
  let lowFrac : (Fin (M N) → ℕ) → ℝ := fun r ↦
    (M N : ℝ)⁻¹ * ∑ m : Fin (M N), if (r m : ℝ) ≤ r_thr then (1 : ℝ) else 0
  let meanDist : (Fin (M N) → V) → (Fin (M N) → V) → ℝ := fun x y ↦
    (M N : ℝ)⁻¹ * ∑ m : Fin (M N), dist (y m) (x m)
  let S_cond : Set (((Fin (M N) → ℕ) × (Fin (M N) → V)) × (Fin (M N) → V)) :=
    {p | Real.sqrt 2 * lowFrac p.1.1 + 1 / Real.sqrt r_thr + t ≤ meanDist p.1.2 p.2}
  have hS_cond_meas : MeasurableSet S_cond := by
    have hlow : Measurable lowFrac := (Finset.measurable_sum Finset.univ fun m _ ↦
      Measurable.ite (measurableSet_le (Measurable.of_discrete.comp (measurable_pi_apply m))
        measurable_const) measurable_const measurable_const).const_mul _
    have hmean : Measurable (fun p : ((Fin (M N) → ℕ) × (Fin (M N) → V)) × (Fin (M N) → V) ↦
        meanDist p.1.2 p.2) := (Finset.measurable_sum Finset.univ fun m _ ↦
      (((continuous_apply m).comp continuous_snd).dist
        ((continuous_apply m).comp (continuous_snd.comp continuous_fst))).measurable).const_mul _
    exact measurableSet_le
      (((hlow.comp (measurable_fst.comp measurable_fst)).const_mul (Real.sqrt 2)).add
        measurable_const |>.add measurable_const) hmean
  let ψ : Ω → ((Fin (M N) → ℕ) × (Fin (M N) → V)) × (Fin (M N) → V) :=
    fun ω ↦ ((R N n ω, fun m ↦ X N n m ω), fun m ↦ Y N n m ω)
  have hq_meas : Measurable (fun ω ↦ (R N n ω, fun m ↦ X N n m ω)) :=
    (Measurable.of_eval (hR_meas N n)).prodMk (Measurable.of_eval (hX_meas N n))
  have hψ_meas : Measurable ψ := hq_meas.prodMk (Measurable.of_eval (hY_meas N n))
  have hcond_prob : P.real (ψ ⁻¹' S_cond) ≤ Real.exp (-(M N : ℝ) * t ^ 2) := by
    have hker_le (q : (Fin (M N) → ℕ) × (Fin (M N) → V)) :
        (multinomialReadBlockKernel (M N) q) (Prod.mk q ⁻¹' S_cond) ≤
          ENNReal.ofReal (Real.exp (-(M N : ℝ) * t ^ 2)) := by
      let μq := Measure.pi fun m : Fin (M N) ↦ (multinomialReadMeasure (q.1 m) (q.2 m)).toMeasure
      have hmean_le := integral_meanDist_multinomialReadBlock_le hm hr_thr q.1 q.2
      have hsub : Prod.mk q ⁻¹' S_cond ⊆
          {y | t ≤ meanDist q.2 y - ∫ y', meanDist q.2 y' ∂μq} := fun y hy ↦ by
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, S_cond] at hy ⊢; linarith
      have htail := (hasBoundedDifferences_meanDist_simplex q.2).measureReal_sub_integral_ge_le
        (fun m : Fin (M N) ↦ (multinomialReadMeasure (q.1 m) (q.2 m)).toMeasure)
        ((Finset.measurable_sum Finset.univ fun m _ ↦
          ((continuous_apply m).dist continuous_const).measurable).const_mul _) ht
      rw [neg_two_mul_sq_div_sum_sqrt_two_div hm t] at htail
      rw [multinomialReadBlockKernel_apply]
      change μq (Prod.mk q ⁻¹' S_cond) ≤ _
      exact (measure_mono hsub).trans <|
        (ofReal_measureReal (measure_ne_top _ _)).symm.trans_le (ENNReal.ofReal_le_ofReal htail)
    rw [Measure.real_def, ← Measure.map_apply hψ_meas hS_cond_meas, hY_block N hN n,
      Measure.compProd_apply hS_cond_meas]
    have _ : IsProbabilityMeasure (P.map fun ω ↦ (R N n ω, fun m ↦ X N n m ω)) :=
      (Measure.isProbabilityMeasure_map_iff hq_meas.aemeasurable).2 inferInstance
    exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le <|
      (lintegral_mono hker_le).trans_eq (by simp)
  have hlow_prob : P.real {ω | tail + t ≤ lowFrac (R N n ω)} ≤ Real.exp (-2 * (M N : ℝ) * t ^ 2) :=
    measureReal_lowReadFrac_ge_le P hm (R N n) (hR_meas N n) (hR_indep N hN n) r_thr tail
      (fun m ↦ le_ciSup_of_le (Finite.bddAbove_range _) n <|
        le_ciSup_of_le (Finite.bddAbove_range _) m le_rfl) ht
  have hw_le (ω : Ω) : (wassersteinEDist 1 (batchEmp hM X N n ω).toMeasure
      (batchEmp hM Y N n ω).toMeasure).toReal ≤
        meanDist (fun m ↦ X N n m ω) (fun m ↦ Y N n m ω) := by
    rw [show (wassersteinEDist 1 (batchEmp hM X N n ω).toMeasure
          (batchEmp hM Y N n ω).toMeasure).toReal =
        dist (WassersteinCompact.empiricalWasserstein 1 (fun m ↦ Y N n m ω))
          (WassersteinCompact.empiricalWasserstein 1 (fun m ↦ X N n m ω)) by
      rw [dist_comm, WassersteinSpace.dist_def, WassersteinCompact.coe_empiricalWasserstein,
        WassersteinCompact.coe_empiricalWasserstein, batchEmp_apply, batchEmp_apply]]
    simpa only [Fintype.card_fin, meanDist] using
      WassersteinCompact.dist_empiricalWasserstein_one_le
        (fun m : Fin (M N) ↦ Y N n m ω) (fun m : Fin (M N) ↦ X N n m ω)
  have hsub :
      {ω | Real.sqrt ((M N : ℝ) / (c * RTotal N)) + Real.sqrt 2 * tail + (Real.sqrt 2 + 1) * t ≤
          (wassersteinEDist 1 (batchEmp hM X N n ω).toMeasure
            (batchEmp hM Y N n ω).toMeasure).toReal} ⊆
        {ω | tail + t ≤ lowFrac (R N n ω)} ∪ ψ ⁻¹' S_cond := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_preimage, S_cond, ψ] at hω ⊢
    by_cases hlow : tail + t ≤ lowFrac (R N n ω)
    · exact Or.inl hlow
    · right
      have hmul : Real.sqrt 2 * lowFrac (R N n ω) ≤ Real.sqrt 2 * (tail + t) :=
        mul_le_mul_of_nonneg_left (lt_of_not_ge hlow).le (Real.sqrt_nonneg 2)
      linarith [hw_le ω, hsqrt_eq]
  have hexp_le : Real.exp (-2 * (M N : ℝ) * t ^ 2) ≤ Real.exp (-(M N : ℝ) * t ^ 2) :=
    Real.exp_le_exp.2 (by nlinarith [hM_pos, sq_nonneg t])
  exact ((measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_union_le _ _)).trans <|
    (add_le_add hlow_prob hcond_prob).trans (by linarith)

end NoiseConcentration

/-! ### 3. Full Almost-Sure Weak-* Consistency (`prop:finite-reads`, Part 2) -/

section AlmostSureConsistency

private lemma tendsto_nat_atTop_of_log_rpow_rate {M : ℕ → ℕ}
    (hM_rate : ∃ C : ℝ, 0 < C ∧ ∃ q : ℝ, 1 < q ∧ ∃ N₀ : ℕ,
      ∀ N ≥ N₀, C * (Real.log N) ^ q ≤ (M N : ℝ)) :
    Tendsto M atTop atTop := by
  obtain ⟨C, hC, q, hq, N₀, hN₀⟩ := hM_rate
  exact tendsto_natCast_atTop_iff.1 <| tendsto_atTop_mono' atTop ((eventually_ge_atTop N₀).mono hN₀)
    (((tendsto_rpow_atTop (zero_lt_one.trans hq)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_mul_atTop hC)

private lemma wassersteinOne_simplex_space_props (d : ℕ)
    [CompactSpace (Optimization.stdSimplex (Fin d))] :
    CompactSpace (WassersteinSpace 1 (Optimization.stdSimplex (Fin d))) ∧
      SecondCountableTopology (WassersteinSpace 1 (Optimization.stdSimplex (Fin d))) ∧
      BorelSpace (WassersteinSpace 1 (Optimization.stdSimplex (Fin d))) :=
  ⟨WassersteinCompact.compactSpace_wassersteinSpace ENNReal.one_ne_top,
    secondCountableTopology_wassersteinSpace ENNReal.one_ne_top,
    borelSpace_wassersteinSpace ENNReal.one_ne_top⟩

private lemma dist_simplexW1_eq {d : ℕ} [CompactSpace (Optimization.stdSimplex (Fin d))]
    (α β : ProbabilityMeasure (Optimization.stdSimplex (Fin d))) :
    let hW := WassersteinCompact.homeomorphProbabilityMeasureOfCompact
      1 (Optimization.stdSimplex (Fin d)) ENNReal.one_ne_top
    (wassersteinEDist 1 α.toMeasure β.toMeasure).toReal = dist (hW.symm α) (hW.symm β) := by
  intro hW
  rw [WassersteinSpace.dist_def,
    WassersteinCompact.homeomorphProbabilityMeasureOfCompact_symm_apply,
    WassersteinCompact.homeomorphProbabilityMeasureOfCompact_symm_apply,
    WassersteinSpace.coe_mk, WassersteinSpace.coe_mk]

private lemma ae_eventually_notMem_of_summable_measureReal {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {E : ℕ → Set Ω} (hE : Summable fun N ↦ P.real (E N)) :
    ∀ᵐ ω ∂P, ∀ᶠ N in atTop, ω ∉ E N := by
  have hae : ∀ᵐ ω ∂P, ω ∉ limsup E atTop := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using
      ProbabilityTheory.measure_limsup_eq_zero_of_summable_measureReal hE
  filter_upwards [hae] with ω hω
  rw [limsup_eq_iInf_iSup_of_nat] at hω
  change ¬ (ω ∈ ⨅ n, ⨆ i ≥ n, E i) at hω
  simp only [iInf_eq_iInter, iSup_eq_iUnion, mem_iInter, mem_iUnion, not_forall, not_exists] at hω
  exact eventually_atTop.2 hω

private lemma empPop_wassersteinOne_tendsto_ae {d : ℕ}
    [CompactSpace (Optimization.stdSimplex (Fin d))]
    (Λ : ProbabilityMeasure (ProbabilityMeasure (Optimization.stdSimplex (Fin d))))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (μ : ℕ → Ω → ProbabilityMeasure (Optimization.stdSimplex (Fin d)))
    (hμ_meas : ∀ i, Measurable (μ i)) (hμ_indep : iIndepFun μ P)
    (hμ_law : ∀ i, P.map (μ i) = (Λ : Measure _)) :
    let hW := WassersteinCompact.homeomorphProbabilityMeasureOfCompact
      1 (Optimization.stdSimplex (Fin d)) ENNReal.one_ne_top
    ∀ᵐ ω ∂P, Tendsto (fun N ↦ (wassersteinEDist 1
      (if hN : 0 < N then
          let _ : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
          empiricalMeasureOfFintype (fun n : Fin N ↦ hW.symm (μ n ω))
        else diracProba (hW.symm (μ 0 ω))).toMeasure
      (Λ.map hW.symm).toMeasure).toReal) atTop (𝓝 0) := by
  let hW := WassersteinCompact.homeomorphProbabilityMeasureOfCompact
    1 (Optimization.stdSimplex (Fin d)) ENNReal.one_ne_top
  obtain ⟨_, _, _⟩ := wassersteinOne_simplex_space_props d
  let μW : ℕ → Ω → WassersteinSpace 1 (Optimization.stdSimplex (Fin d)) := fun i ω ↦ hW.symm (μ i ω)
  let ΛW := Λ.map hW.symm
  have hsymm_meas : Measurable hW.symm := hW.symm.continuous.measurable
  have hae := TauCeti.tendsto_wassersteinEDist_empiricalMeasure_ae (p := 1) one_ne_zero
    ENNReal.one_ne_top (WassersteinCompact.hasFiniteMoment_of_compactSpace 1 ΛW)
    (hμ_indep.comp (fun _ ↦ hW.symm) (fun _ ↦ hsymm_meas)) fun i ↦
      ⟨(hsymm_meas.comp (hμ_meas i)).aemeasurable, by
        change P.map (hW.symm ∘ μ i) = (Λ : Measure _).map hW.symm
        rw [← Measure.map_map hsymm_meas (hμ_meas i), hμ_law i]⟩
  filter_upwards [hae] with ω hω
  have hshift : Tendsto (fun k : ℕ ↦ (wassersteinEDist 1
      (empiricalMeasure (fun i ↦ μW i ω) k).toMeasure ΛW.toMeasure).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hω
  rw [← tendsto_add_atTop_iff_nat 1]
  refine hshift.congr fun k ↦ ?_
  have _ : Nonempty (Fin (k + 1)) := Fin.pos_iff_nonempty.mp (Nat.succ_pos k)
  simp only [Nat.succ_pos, ↓reduceDIte]
  congr 2
  rw [empiricalMeasure_toMeasure, empiricalMeasureOfFintype_toMeasure, Fintype.card_fin]
  exact (Fin.sum_univ_eq_sum_range
    (fun i : ℕ ↦ ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ • Measure.dirac (μW i ω)) (k + 1)).symm

private lemma wassersteinOne_empirical_map_le_of_forall_le {d N : ℕ}
    [CompactSpace (Optimization.stdSimplex (Fin d))] (hN : 0 < N)
    (α β : Fin N → ProbabilityMeasure (Optimization.stdSimplex (Fin d))) {ε : ℝ}
    (h : ∀ n : Fin N, (wassersteinEDist 1 (α n).toMeasure (β n).toMeasure).toReal ≤ ε) :
    let _ : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
    let hW := WassersteinCompact.homeomorphProbabilityMeasureOfCompact
      1 (Optimization.stdSimplex (Fin d)) ENNReal.one_ne_top
    (wassersteinEDist 1
      (empiricalMeasureOfFintype (fun n : Fin N ↦ hW.symm (β n))).toMeasure
      (empiricalMeasureOfFintype (fun n : Fin N ↦ hW.symm (α n))).toMeasure).toReal ≤ ε := by
  intro _ hW
  obtain ⟨_, _, _⟩ := wassersteinOne_simplex_space_props d
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.2 hN
  rw [show (wassersteinEDist 1
        (empiricalMeasureOfFintype (fun n : Fin N ↦ hW.symm (β n))).toMeasure
        (empiricalMeasureOfFintype (fun n : Fin N ↦ hW.symm (α n))).toMeasure).toReal =
      dist (WassersteinCompact.empiricalWasserstein 1 (fun n : Fin N ↦ hW.symm (β n)))
        (WassersteinCompact.empiricalWasserstein 1 (fun n : Fin N ↦ hW.symm (α n))) by
    rw [WassersteinSpace.dist_def, WassersteinCompact.coe_empiricalWasserstein,
      WassersteinCompact.coe_empiricalWasserstein]]
  refine (WassersteinCompact.dist_empiricalWasserstein_one_le _ _).trans ?_
  simp only [Fintype.card_fin]
  refine (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (g := fun _ : Fin N ↦ ε) fun n _ ↦ ?_) (by positivity)).trans_eq
    (by simp [Finset.sum_const, hN_real.ne'])
  rw [dist_comm, ← dist_simplexW1_eq]
  exact h n

/-- **Finite-reads almost-sure weak-* consistency (`prop:finite-reads`, Part 2,
`main.tex:930-931, 2200-2221`)**: on the canonical Euclidean standard simplex
`Optimization.stdSimplex (Fin d)`, if `M N ≥ C * (log N)^q` eventually for some `C > 0` and
`q > 1`, `M N / RTotal N → 0`, the read counts `R N n ω m` are independent across cells `m` and
satisfy uniform low-read tail concentration, and each noisy batch `Y N n` has conditional block
law `multinomialReadBlockKernel (M N)` given `(R N n, X N n)`, then the three-level empirical
measure `Λ̂_{N,M,R}` converges weakly almost surely to `Λ` without passing to a subsequence. -/
theorem finite_reads_converges_ae {d : ℕ} [NeZero d]
    (Λ : ProbabilityMeasure (ProbabilityMeasure (Optimization.stdSimplex (Fin d))))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {M RTotal : ℕ → ℕ} (hM : ∀ N, 0 < M N)
    (hM_rate : ∃ C : ℝ, 0 < C ∧ ∃ q : ℝ, 1 < q ∧ ∃ N₀ : ℕ,
      ∀ N ≥ N₀, C * (Real.log N) ^ q ≤ (M N : ℝ))
    (hRTotal : ∀ N, 0 < RTotal N)
    (hMR_lim : Tendsto (fun N ↦ (M N : ℝ) / (RTotal N : ℝ)) atTop (𝓝 0))
    (μ : ℕ → Ω → ProbabilityMeasure (Optimization.stdSimplex (Fin d)))
    (hμ_meas : ∀ i, Measurable (μ i)) (hμ_indep : iIndepFun μ P)
    (hμ_law : ∀ i, P.map (μ i) = (Λ : Measure _))
    (X : (N : ℕ) → Fin N → Fin (M N) → Ω → Optimization.stdSimplex (Fin d))
    (hX_meas : ∀ N n m, Measurable (X N n m))
    (hX_joint : ∀ N, 0 < N → ∀ n : Fin N,
      P.map (fun ω ↦ (μ n ω, fun m ↦ X N n m ω)) =
        (Λ : Measure _) ⊗ₘ TauCeti.MeasureTheory.iidBlockKernel (M N))
    (R : (N : ℕ) → Fin N → Ω → Fin (M N) → ℕ)
    (hR_meas : ∀ N n m, Measurable (fun ω ↦ R N n ω m))
    {c : ℝ} (hc : 0 < c)
    (hR_unif : Tendsto (fun N ↦ ⨆ n : Fin N, ⨆ m : Fin (M N),
      P.real {ω | (R N n ω m : ℝ) ≤ c * ((RTotal N : ℝ) / (M N : ℝ))}) atTop (𝓝 0))
    (hR_indep : ∀ N, 0 < N → ∀ n : Fin N, iIndepFun (fun m ω ↦ R N n ω m) P)
    (Y : (N : ℕ) → Fin N → Fin (M N) → Ω → Optimization.stdSimplex (Fin d))
    (hY_meas : ∀ N n m, Measurable (Y N n m))
    (hY_block : ∀ N, 0 < N → ∀ n : Fin N,
      P.map (fun ω ↦ ((R N n ω, fun m ↦ X N n m ω), fun m ↦ Y N n m ω)) =
        (P.map (fun ω ↦ (R N n ω, fun m ↦ X N n m ω))) ⊗ₘ
          multinomialReadBlockKernel (M N)) :
    let _ : CompactSpace (Optimization.stdSimplex (Fin d)) :=
      isCompact_iff_compactSpace.1 Optimization.isCompact_stdSimplex
    ∀ᵐ ω ∂P, Tendsto (fun N ↦ noisyEmp hM Y N ω) atTop (𝓝 Λ) := by
  intro _
  let V := Optimization.stdSimplex (Fin d)
  let hW := WassersteinCompact.homeomorphProbabilityMeasureOfCompact 1 V ENNReal.one_ne_top
  obtain ⟨_, _, _⟩ := wassersteinOne_simplex_space_props d
  let hW2 := WassersteinCompact.homeomorphProbabilityMeasureOfCompact
    1 (WassersteinSpace 1 V) ENNReal.one_ne_top
  have hsymm_meas : Measurable hW.symm := hW.symm.continuous.measurable
  let popW (N : ℕ) (ω : Ω) := if hN : 0 < N then
    let _ : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
    empiricalMeasureOfFintype (fun n : Fin N ↦ hW.symm (μ n ω))
  else diracProba (hW.symm (μ 0 ω))
  let empYW (N : ℕ) (ω : Ω) := (noisyEmp hM Y N ω).map hW.symm
  let ΛW := Λ.map hW.symm
  have hM_top : Tendsto M atTop atTop := tendsto_nat_atTop_of_log_rpow_rate hM_rate
  obtain ⟨C, hC, q, hq, N₀, hN₀⟩ := hM_rate
  let noiseBias : ℕ → ℝ := fun N ↦ Real.sqrt ((M N : ℝ) / (c * RTotal N)) + Real.sqrt 2 *
    (⨆ n' : Fin N, ⨆ m' : Fin (M N),
      P.real {ω | (R N n' ω m' : ℝ) ≤ c * ((RTotal N : ℝ) / (M N : ℝ))})
  have hbias_lim : Tendsto noiseBias atTop (𝓝 0) := by
    have hsqrt_lim : Tendsto (fun N ↦ Real.sqrt ((M N : ℝ) / (c * RTotal N))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N ↦ ((M N : ℝ) / (RTotal N : ℝ)) / c) atTop (𝓝 0) := by
        simpa using hMR_lim.div_const c
      have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
      rw [Real.sqrt_zero] at h2
      refine h2.congr fun N ↦ ?_
      simp only [Function.comp_def, div_div, mul_comm]
    simpa [noiseBias] using hsqrt_lim.add (hR_unif.const_mul (Real.sqrt 2))
  have hae_gap_eps (ε : ℝ) (hε : 0 < ε) : ∀ᵐ ω ∂P, ∀ᶠ N in atTop,
      (wassersteinEDist 1 (empYW N ω).toMeasure (popW N ω).toMeasure).toReal ≤ ε := by
    obtain ⟨M₀, _, hM₀⟩ := measureReal_wassersteinOne_batchEmp_ge_le Λ P hM μ hμ_meas X hX_meas
      hX_joint (show 0 < ε / 4 by positivity)
    let w (α β : ProbabilityMeasure V) : ℝ := (wassersteinEDist 1 α.toMeasure β.toMeasure).toReal
    let t₁ : ℝ := ε / 4; let t₂ : ℝ := ε / (4 * (Real.sqrt 2 + 1)); let c' : ℝ := C * t₂ ^ 2
    have ht₁_pos : 0 < t₁ := by positivity
    have ht₂_pos : 0 < t₂ := by positivity
    have hc' : 0 < c' := by positivity
    have ht₂_le_t₁ : t₂ ≤ t₁ :=
      div_le_div_of_nonneg_left hε.le (by positivity) (by nlinarith [Real.sqrt_nonneg 2])
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 <| (eventually_ge_atTop (max N₀ 3)).and <|
      (Filter.tendsto_atTop.1 hM_top M₀).and
        (hbias_lim.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 4 by positivity)))
    let E : ℕ → Set Ω := fun N ↦
      if _ : 0 < N then ⋃ n : Fin N, {ω | ε ≤ w (μ n ω) (batchEmp hM Y N n ω)} else ∅
    have hE_eq {N : ℕ} (hN : 0 < N) :
        E N = ⋃ n : Fin N, {ω | ε ≤ w (μ n ω) (batchEmp hM Y N n ω)} := by
      dsimp only [E]; split_ifs; rfl
    have hE_prob (N : ℕ) (hN : N₁ ≤ N) :
        P.real (E N) ≤ 3 * ((N : ℝ) * Real.exp (-c' * (Real.log N) ^ q)) := by
      obtain ⟨hN_max, hMN, hbias⟩ := hN₁ N hN
      have hN_pos : 0 < N := lt_of_lt_of_le (by omega) ((le_max_right _ _).trans hN_max)
      have hM_ge : C * (Real.log N) ^ q ≤ (M N : ℝ) := hN₀ N ((le_max_left _ _).trans hN_max)
      rw [hE_eq hN_pos]
      refine (measureReal_iUnion_fintype_le _).trans ?_
      have hterm (n : Fin N) : P.real {ω | ε ≤ w (μ n ω) (batchEmp hM Y N n ω)} ≤
          3 * Real.exp (-c' * (Real.log N) ^ q) := by
        have hsub : {ω | ε ≤ w (μ n ω) (batchEmp hM Y N n ω)} ⊆
            {ω | ε / 4 + t₁ ≤ w (μ n ω) (batchEmp hM X N n ω)} ∪
            {ω | noiseBias N + (Real.sqrt 2 + 1) * t₂ ≤
              w (batchEmp hM X N n ω) (batchEmp hM Y N n ω)} := fun ω hω ↦ by
          simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
          have h2 : (Real.sqrt 2 + 1) * t₂ = ε / 4 := by
            dsimp only [t₂]; have hpos : (Real.sqrt 2 + 1 : ℝ) ≠ 0 := by positivity
            field_simp [hpos]
          have htri : w (μ n ω) (batchEmp hM Y N n ω) ≤
              w (μ n ω) (batchEmp hM X N n ω) + w (batchEmp hM X N n ω) (batchEmp hM Y N n ω) := by
            dsimp only [w]
            rw [dist_simplexW1_eq, dist_simplexW1_eq, dist_simplexW1_eq]; exact dist_triangle _ _ _
          by_contra! hboth; dsimp only [t₁] at hboth; linarith [hboth.1, hboth.2]
        have hb1 := hM₀ N hN_pos hMN n ht₁_pos.le
        have hb2 := measureReal_wassersteinOne_noisyBatch_ge_le P hM hRTotal X Y hX_meas hY_meas
          R hR_meas hR_indep hY_block hc hN_pos n ht₂_pos.le
        have hexp1 : Real.exp (-(M N : ℝ) * t₁ ^ 2) ≤ Real.exp (-(M N : ℝ) * t₂ ^ 2) :=
          Real.exp_le_exp.2 (by
            have hsq : t₂ ^ 2 ≤ t₁ ^ 2 := by nlinarith [ht₂_pos, ht₂_le_t₁]
            nlinarith [show (0 : ℝ) ≤ M N from Nat.cast_nonneg _])
        have hexp2 : Real.exp (-(M N : ℝ) * t₂ ^ 2) ≤ Real.exp (-c' * (Real.log N) ^ q) :=
          Real.exp_le_exp.2 (by
            have hmul := mul_le_mul_of_nonneg_right hM_ge (sq_nonneg t₂)
            dsimp only [c']; linarith)
        exact ((measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_union_le _ _)).trans
          ((add_le_add hb1 hb2).trans (by linarith))
      exact (Finset.sum_le_sum fun n _ ↦ hterm n).trans_eq
        (by simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring)
    have hE_summ : Summable (fun N : ℕ ↦ P.real (E N)) := by
      rw [← summable_nat_add_iff N₁]
      exact Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
        (fun k ↦ hE_prob (k + N₁) (Nat.le_add_left N₁ k))
        (((summable_nat_mul_exp_neg_log_rpow hc' hq).mul_left 3).comp_injective
          fun _ _ h ↦ by omega)
    filter_upwards [ae_eventually_notMem_of_summable_measureReal P hE_summ] with ω hω
    refine (hω.and (eventually_gt_atTop 0)).mono fun N ⟨hnotE, hN_pos⟩ ↦ ?_
    rw [hE_eq hN_pos] at hnotE
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnotE
    have _ : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN_pos
    have hYw : empYW N ω =
        empiricalMeasureOfFintype (fun n : Fin N ↦ hW.symm (batchEmp hM Y N n ω)) := by
      dsimp only [empYW]
      rw [noisyEmp_of_pos hM Y hN_pos ω,
        TauCeti.Probability.map_empiricalMeasureOfFintype hsymm_meas]; rfl
    have hpop : popW N ω = empiricalMeasureOfFintype (fun n : Fin N ↦ hW.symm (μ n ω)) := by
      simp only [popW, hN_pos, ↓reduceDIte]
    rw [hYw, hpop]
    exact wassersteinOne_empirical_map_le_of_forall_le hN_pos (fun n ↦ μ n ω)
      (fun n ↦ batchEmp hM Y N n ω) fun n ↦ (hnotE n).le
  have hae_pop : ∀ᵐ ω ∂P, Tendsto (fun N ↦
      (wassersteinEDist 1 (popW N ω).toMeasure ΛW.toMeasure).toReal) atTop (𝓝 0) :=
    empPop_wassersteinOne_tendsto_ae Λ P μ hμ_meas hμ_indep hμ_law
  have hae_gap_all := ae_all_iff.2 fun k : ℕ ↦ hae_gap_eps ((k + 1 : ℕ) : ℝ)⁻¹ (by positivity)
  have hdist2 (α β : ProbabilityMeasure (WassersteinSpace 1 V)) :
      (wassersteinEDist 1 α.toMeasure β.toMeasure).toReal = dist (hW2.symm α) (hW2.symm β) := by
    rw [WassersteinSpace.dist_def,
      WassersteinCompact.homeomorphProbabilityMeasureOfCompact_symm_apply,
      WassersteinCompact.homeomorphProbabilityMeasureOfCompact_symm_apply,
      WassersteinSpace.coe_mk, WassersteinSpace.coe_mk]
  filter_upwards [hae_pop, hae_gap_all] with ω hω_pop hω_gap
  have hgap_lim : Tendsto (fun N ↦
      (wassersteinEDist 1 (empYW N ω).toMeasure (popW N ω).toMeasure).toReal) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro δ hδ
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    refine (hω_gap k).mono fun N hN ↦ ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
    exact hN.trans_lt (by push_cast; simpa only [one_div] using hk)
  have hW_lim : Tendsto (fun N ↦
      (wassersteinEDist 1 (empYW N ω).toMeasure ΛW.toMeasure).toReal) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hgap_lim.add hω_pop) (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
      (Eventually.of_forall fun N ↦ by
        rw [hdist2 (empYW N ω) ΛW, hdist2 (empYW N ω) (popW N ω), hdist2 (popW N ω) ΛW]
        exact dist_triangle _ _ _)
  have hconvW : Tendsto (fun N ↦ empYW N ω) atTop (𝓝 ΛW) := by
    have hW2_lim : Tendsto (fun N ↦ hW2.symm (empYW N ω)) atTop (𝓝 (hW2.symm ΛW)) :=
      Metric.tendsto_nhds.2 fun δ hδ ↦
        (hW_lim.eventually (gt_mem_nhds hδ)).mono fun N hN ↦ by rwa [← hdist2]
    have hconv := (WassersteinCompact.tendsto_wassersteinSpace_iff_tendsto_probabilityMeasure
      (X := WassersteinSpace 1 V) ENNReal.one_ne_top).1 hW2_lim
    have hsub (ν : ProbabilityMeasure (WassersteinSpace 1 V)) :
        (hW2.symm ν : ProbabilityMeasure _) = ν := by
      dsimp only [hW2]
      rw [WassersteinCompact.homeomorphProbabilityMeasureOfCompact_symm_apply,
        WassersteinSpace.coe_mk]
    simp_rw [hsub] at hconv; exact hconv
  have hmap_id (ν : ProbabilityMeasure (ProbabilityMeasure V)) : (ν.map hW.symm).map hW = ν := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      Measure.map_map hW.continuous.measurable hsymm_meas]
    simp [Function.comp_def]
  simpa [Function.comp_def, empYW, ΛW, hmap_id] using
    (ProbabilityMeasure.continuous_map hW.continuous).tendsto ΛW |>.comp hconvW

end AlmostSureConsistency

end Papers.arxiv_2505_04168
