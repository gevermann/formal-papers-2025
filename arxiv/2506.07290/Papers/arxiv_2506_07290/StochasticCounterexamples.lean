module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Alcala, Yat Tin Chow, Mahesh Sunkula,
   "Stochastic Moving Anchor Algorithms and a Popov's Scheme with Moving Anchor",
   arXiv:2506.07290, https://arxiv.org/abs/2506.07290. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_07290.StochasticConvergence
public import Papers.arxiv_2506_07290.PopovSeparationWitness

/-!
# Stochastic Moving-Anchor EAG-V: Counterexamples

2D counterexamples to unguarded Section 4 claims in Alcala, Chow, and Sunkula
(`arXiv:2506.07290v1`), using standard Lean axioms:
- `planarSkewMultOracle`, `theorem_4_9_step_one_lyapunov_pathwise_counterexample`: refutes
  `V_k ≤ V_0 + sum(k - 1)` in Theorem 4.9 (`main.tex` line 627).
- `almostBilinearLocOracle`, `theorem_4_9_pathwise_lyapunov_counterexample_all_hyps`: refutes
  `V_1(ω) ≤ V_0 + sum(0)` in Theorem 4.9 (`main.tex` line 627) under all standing hypotheses.

## Formalization notes

In `arXiv:2506.07290v1`, Theorem 4.9 (`main.tex` line 627) applies the conditional expectation
bound pathwise, which fails with positive probability even under all standing hypotheses.
-/

public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology
namespace Papers.arxiv_2506_07290
section Counterexamples

/-- Concrete 2-component multiplicative stochastic oracle on `EuclideanSpace ℝ (Fin 2)` with
`G = GameTheory.planarSkew`, `G_0 = 2 • G`, `G_1 = 0`, `R = √2`, `C_G ≡ 2`, and `K_G_bar = 4`. -/
def planarSkewMultOracle : StochasticOracle (EuclideanSpace ℝ (Fin 2)) 2 where
  G := GameTheory.planarSkew; comp i z := if i = 0 then (2 : ℝ) • GameTheory.planarSkew z else 0
  R := Real.sqrt 2; compLip i := if i = 0 then 2 else 0; C_G _ := 2; C_G_bar := 2
  hN_pos := (by norm_num); hR_pos := Real.sqrt_pos.mpr (by norm_num)
  hmono := GameTheory.isMonotoneOperatorOn_planarSkew Set.univ
  hlip z₁ z₂ := by
    have h1 := GameTheory.lipschitzWith_one_planarSkew.dist_le_mul z₁ z₂
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul] at h1
    nlinarith [Real.one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 2), norm_nonneg (z₁ - z₂)]
  hunbiased z := by rw [Fin.sum_univ_two]; simp [smul_smul]
  hCG_ge_one _ := (by norm_num); hCG_le_bar _ := le_rfl; hCG_bar_le_N := le_rfl
  hsecond_moment z := by
    rw [Fin.sum_univ_two]; simp only [Fin.isValue, ↓reduceIte, one_ne_zero, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, norm_smul, Real.norm_ofNat,
      mul_pow]
    have h1 : ‖GameTheory.planarSkew z‖ ≤ 1 * ‖z‖ := by simp
    nlinarith [norm_nonneg (GameTheory.planarSkew z), norm_nonneg z]
  hcompLip_nonneg i := (by fin_cases i <;> norm_num)
  hcomp_lip i z₁ z₂ := by
    fin_cases i
    · simpa [dist_eq_norm, ← smul_sub, norm_smul] using mul_le_mul_of_nonneg_left
        (GameTheory.lipschitzWith_one_planarSkew.dist_le_mul z₁ z₂) (by norm_num : (0 : ℝ) ≤ 2)
    · simp
  hR_eq_sqrt := (by rw [Fin.sum_univ_two]; norm_num)

private lemma planarSkew_norm_sq (w : EuclideanSpace ℝ (Fin 2)) :
    ‖GameTheory.planarSkew w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, GameTheory.planarSkew_apply_zero,
    GameTheory.planarSkew_apply_one]; ring

private lemma lp2_norm_sq (a b : ℝ) : ‖WithLp.toLp 2 ![a, b]‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp

/-- **Counterexample to the pathwise Lyapunov inequality in Theorem 4.9's proof (`main.tex`
line 627)**: on `planarSkewMultOracle` (`N = 2`, `R = √2`, `K_G_bar = 4`) at `z = (1, 0)`,
`z̄ = (0, -10)`, `z^* = 0` with `α₀ = 1 / 4`, `c₀ = 1`, `δ_k = 1 / 1000`, and `(0, 1, 0)`,
`V_0 + sum(0) < V_1(0, 1, 0)`. -/
theorem theorem_4_9_step_one_lyapunov_pathwise_counterexample :
    let O := planarSkewMultOracle; let α₀ : ℝ := 1 / 4; let c₀ : ℝ := 1
    let δ : ℕ → ℝ := fun _ ↦ 1 / 1000; let α := eagvAlpha O.R α₀
    let A := eagvA α stdBeta; let B := eagvB stdBeta; let c := eagvC c₀ δ
    let γ := stochEagvGamma O.K_G_bar B c δ
    let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let zBar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -10]
    let zn := stochEagvNext O.comp (α 0) (stdBeta 0) z zBar 0 1
    let zbn := stochEagvAnchorNext O.comp (γ 0) zBar zn 0
    α₀ ∈ Set.Ioo 0 (eagvEta O.R O.K_G_bar) ∧
      eagvLyapunov O.G 0 A B c 0 z zBar +
          stochEagvVarError O α₀ c₀ δ z zBar (fun _ (_ : Unit) ↦ (0, 1, 0)) 0 () <
        eagvLyapunov O.G 0 A B c 1 zn zbn := by
  intro O α₀ c₀ δ α A B c γ z zBar zn zbn
  have hR_eq : O.R = Real.sqrt 2 := rfl
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hR_sq : O.R ^ 2 = 2 := hsq2
  refine ⟨⟨by norm_num, ?_⟩, ?_⟩
  · have heta : eagvEta O.R O.K_G_bar = 3 / (8 * Real.sqrt 2) := by
      rw [StochasticOracle.K_G_bar_def]; dsimp only [O, planarSkewMultOracle]; rw [eagvEta_def]
      rw [show Real.sqrt (((2 : ℕ) : ℝ) * 2) = 2 by
        norm_num; rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
        show (4 : ℝ) * Real.sqrt 2 * 2 = 8 * Real.sqrt 2 by ring]
      exact min_eq_left ((div_le_div_iff₀ (by positivity) (by positivity)).mpr
        (by nlinarith [Real.sqrt_nonneg 2]))
    rw [heta, lt_div_iff₀ (by positivity)]
    refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
    dsimp only [α₀]; rw [mul_pow, mul_pow, hsq2]; norm_num
  have hα0 : α 0 = 1 / 4 := eagvAlpha_zero O.R α₀
  have hα1 : α 1 = 5 / 21 := by
    dsimp only [α]; rw [eagvAlpha_succ, eagvAlpha_zero, hR_sq]; norm_num
  have hγ0 : γ 0 = 1 / 2000 := by
    dsimp only [γ, B, c, O, c₀, δ]; rw [stochEagvGamma_def, StochasticOracle.K_G_bar_def,
      eagvC_succ, eagvC_zero, show eagvB stdBeta 1 = 2 by rw [eagvB_stdBeta]; norm_num]
    dsimp only [planarSkewMultOracle]; norm_num
  have hzh0 : stochEagvHalf O.comp (α 0) (stdBeta 0) z zBar 0 =
      WithLp.toLp 2 ![1 / 2, -(11 / 2 : ℝ)] := by
    ext i; fin_cases i <;>
      simp [stochEagvHalf_def, hα0, stdBeta_def, O, planarSkewMultOracle, z, zBar] <;> norm_num
  have hzh1 : stochEagvHalf O.comp (α 0) (stdBeta 0) z zBar 1 = WithLp.toLp 2 ![1 / 2, -5] := by
    ext i; fin_cases i <;>
      simp [stochEagvHalf_def, hα0, stdBeta_def, O, planarSkewMultOracle, z, zBar] <;> norm_num
  have hzn_eq : zn = WithLp.toLp 2 ![1 / 2, -5] := by
    dsimp only [zn]; rw [stochEagvNext_def]; ext i; fin_cases i <;>
      simp [hα0, stdBeta_def, O, planarSkewMultOracle, z, zBar] <;> norm_num
  have hzbn_eq : zbn = WithLp.toLp 2 ![1 / 200, -(19999 / 2000 : ℝ)] := by
    dsimp only [zbn]; rw [stochEagvAnchorNext_def, hγ0, hzn_eq]; ext i; fin_cases i <;>
      simp [O, planarSkewMultOracle, zBar] <;> norm_num
  have hvar : ∀ w, oracleVar O w = ‖GameTheory.planarSkew w‖ ^ 2 := fun w ↦ by
    rw [oracleVar_def, Fin.sum_univ_two]; dsimp only [O, planarSkewMultOracle]
    simp [show (2 : ℝ) • GameTheory.planarSkew w - GameTheory.planarSkew w =
      GameTheory.planarSkew w by module]; ring
  have hV0 : eagvLyapunov O.G 0 A B c 0 z zBar = 441 / 4 := by
    dsimp only [A, B, c, O]; rw [eagvLyapunov_def, eagvA_stdBeta, hα0, eagvB_zero, eagvC_zero]
    dsimp only [planarSkewMultOracle]; rw [planarSkew_norm_sq, zero_sub, norm_neg,
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.inner_eq_star_dotProduct]
    simp [z, zBar, dotProduct, Fin.sum_univ_two]; norm_num
  have hsum0 : stochEagvVarError O α₀ c₀ δ z zBar (fun _ (_ : Unit) ↦ (0, 1, 0)) 0 () =
      (227 / 32) * Real.sqrt 2 := by
    rw [stochEagvVarError_def, stochEagvHalfCondVar_def, stochEagvTrajectory_def,
      stochEagvIter_zero, Fin.sum_univ_two, hvar, hvar, hvar, hzh0, hzh1, planarSkew_norm_sq,
      planarSkew_norm_sq, planarSkew_norm_sq, stdBeta_def, hR_eq, eagvA_stdBeta, eagvAlpha_zero]
    simp [α₀, z]; ring
  have hV1 : eagvLyapunov O.G 0 A B c 1 zn zbn = (5 / 7) * (101 / 4) + 2 * (19899 / 4000) +
      (1000 / 1001) * ((1 / 200 : ℝ) ^ 2 + (-(19999 / 2000 : ℝ)) ^ 2) := by
    dsimp only [A, B, c, δ, O]; rw [eagvLyapunov_def, eagvA_stdBeta, hα1, eagvB_stdBeta,
      eagvC_succ, eagvC_zero]; dsimp only [planarSkewMultOracle]
    rw [planarSkew_norm_sq, zero_sub, norm_neg, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.inner_eq_star_dotProduct, hzn_eq, hzbn_eq]
    simp [dotProduct, Fin.sum_univ_two]; norm_num
  rw [hV0, hsum0, hV1]; nlinarith

private noncomputable abbrev locG := almostBilinearOp (3 / 4)
private def locNoise (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, (3 / 4 : ℝ) * max 0 (‖z‖ - 17 / 20)]
private lemma norm_locNoise (z : EuclideanSpace ℝ (Fin 2)) :
    ‖locNoise z‖ = (3 / 4 : ℝ) * max 0 (‖z‖ - 17 / 20) := by
  rw [← Real.sqrt_sq (norm_nonneg _), locNoise, lp2_norm_sq, zero_pow two_ne_zero, zero_add]
  exact Real.sqrt_sq (by positivity)
private lemma locNoise_zero {z : EuclideanSpace ℝ (Fin 2)} (hz : ‖z‖ ≤ 17 / 20) :
    locNoise z = 0 := by
  rw [← norm_eq_zero, norm_locNoise, max_eq_left (sub_nonpos.mpr hz), mul_zero]
private lemma norm_locG (z : EuclideanSpace ℝ (Fin 2)) : ‖locG z‖ = (5 / 4 : ℝ) * ‖z‖ := by
  rw [norm_almostBilinearOp, show Real.sqrt ((3 / 4 : ℝ) ^ 2 + 1) = 5 / 4 by
    rw [show (3 / 4 : ℝ) ^ 2 + 1 = (5 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
private lemma lip_locG (z₁ z₂ : EuclideanSpace ℝ (Fin 2)) :
    ‖locG z₁ - locG z₂‖ ≤ (5 / 4 : ℝ) * ‖z₁ - z₂‖ := by
  rw [show locG z₁ - locG z₂ = locG (z₁ - z₂) by
    ext i; fin_cases i <;> simp [PiLp.sub_apply] <;> ring, norm_locG]

/-- Concrete 2-component localized-noise stochastic oracle on `EuclideanSpace ℝ (Fin 2)` with
`G = almostBilinearOp (3 / 4)`, perturbation `locNoise z = (0, (3 / 4) * max 0 (‖z‖ - 17 / 20))`,
`R = 2`, `C_G z = if ‖z‖ ≤ 17 / 20 then 1 else 34 / 25`, `C_G_bar = 34 / 25`,
`K_G_bar = 68 / 25`. -/
def almostBilinearLocOracle : StochasticOracle (EuclideanSpace ℝ (Fin 2)) 2 where
  G := locG; comp i z := if i = 0 then locG z + locNoise z else locG z - locNoise z
  R := 2; compLip _ := 2; C_G z := if ‖z‖ ≤ 17 / 20 then 1 else 34 / 25; C_G_bar := 34 / 25
  hN_pos := (by norm_num); hR_pos := (by norm_num)
  hmono := isMonotoneOperatorOn_almostBilinearOp (by norm_num)
  hlip z₁ z₂ := by have h1 := lip_locG z₁ z₂; nlinarith [norm_nonneg (z₁ - z₂)]
  hunbiased z := by
    rw [Fin.sum_univ_two]; simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
    ext i; fin_cases i <;> simp [PiLp.smul_apply, smul_eq_mul, PiLp.add_apply] <;> ring
  hCG_ge_one _ := (by split_ifs <;> norm_num); hCG_le_bar _ := (by split_ifs <;> norm_num)
  hCG_bar_le_N := (by norm_num)
  hsecond_moment z := by
    rw [Fin.sum_univ_two]; simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
    rw [show (↑(2 : ℕ) : ℝ)⁻¹ * (‖locG z + locNoise z‖ ^ 2 + ‖locG z - locNoise z‖ ^ 2) =
      ‖locG z‖ ^ 2 + ‖locNoise z‖ ^ 2 by rw [norm_add_sq_real, norm_sub_sq_real]; push_cast; ring]
    by_cases hz : ‖z‖ ≤ 17 / 20
    · simp [hz, locNoise_zero hz]
    · simp only [hz, ↓reduceIte]
      have hG : ‖locG z‖ ^ 2 = (25 / 16 : ℝ) * ‖z‖ ^ 2 := by rw [norm_locG, mul_pow]; norm_num
      have hf : ‖locNoise z‖ ^ 2 ≤ (9 / 16 : ℝ) * ‖z‖ ^ 2 := by
        rw [norm_locNoise, max_eq_right (sub_pos.mpr (lt_of_not_ge hz)).le, mul_pow]
        nlinarith [norm_nonneg z]
      nlinarith
  hcompLip_nonneg _ := (by norm_num)
  hcomp_lip i z₁ z₂ := by
    have hG := lip_locG z₁ z₂
    have hf : ‖locNoise z₁ - locNoise z₂‖ ≤ (3 / 4 : ℝ) * ‖z₁ - z₂‖ := by
      have hsub : ‖locNoise z₁ - locNoise z₂‖ =
          (3 / 4 : ℝ) * |max 0 (‖z₁‖ - 17 / 20) - max 0 (‖z₂‖ - 17 / 20)| := by
        rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        simp only [locNoise, PiLp.sub_apply, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          zero_add, ← mul_sub, mul_pow, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (3 / 4) ^ 2),
          Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 4), Real.sqrt_sq_eq_abs]
      have hmax :
          |max (0 : ℝ) (‖z₁‖ - 17 / 20) - max 0 (‖z₂‖ - 17 / 20)| ≤ |‖z₁‖ - ‖z₂‖| := by
        rcases le_total (‖z₁‖ - 17 / 20) 0 with h1 | h1 <;>
          rcases le_total (‖z₂‖ - 17 / 20) 0 with h2 | h2
        · simp [max_eq_left h1, max_eq_left h2]
        · simp only [max_eq_left h1, max_eq_right h2, zero_sub, abs_neg, abs_of_nonneg h2]
          exact le_trans (by linarith) (neg_le_abs _)
        · simp only [max_eq_right h1, max_eq_left h2, sub_zero, abs_of_nonneg h1]
          exact le_trans (by linarith) (le_abs_self _)
        · simp only [max_eq_right h1, max_eq_right h2]; exact le_of_eq (by ring_nf)
      exact hsub ▸
        mul_le_mul_of_nonneg_left (hmax.trans (abs_norm_sub_norm_le z₁ z₂)) (by norm_num)
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · simp only [↓reduceIte]; rw [show (locG z₁ + locNoise z₁) - (locG z₂ + locNoise z₂) =
        (locG z₁ - locG z₂) + (locNoise z₁ - locNoise z₂) by abel]
      exact (norm_add_le _ _).trans (by linarith)
    · simp only [one_ne_zero, ↓reduceIte]; rw [show (locG z₁ - locNoise z₁) -
        (locG z₂ - locNoise z₂) = (locG z₁ - locG z₂) - (locNoise z₁ - locNoise z₂) by abel]
      exact (norm_sub_le _ _).trans (by linarith)
  hR_eq_sqrt := (by
    rw [Fin.sum_univ_two]; norm_num
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])

private lemma locComp0 (z : EuclideanSpace ℝ (Fin 2)) :
    almostBilinearLocOracle.comp 0 z = locG z + locNoise z := rfl
private lemma locComp1 (z : EuclideanSpace ℝ (Fin 2)) :
    almostBilinearLocOracle.comp 1 z = locG z - locNoise z := by
  change (if (1 : Fin 2) = 0 then locG z + locNoise z else locG z - locNoise z) = _; simp
private lemma locK_G_bar : almostBilinearLocOracle.K_G_bar = 68 / 25 := by
  rw [StochasticOracle.K_G_bar_def]; norm_num [almostBilinearLocOracle]
private noncomputable def shiftedDelta (k : ℕ) : ℝ := benchmarkDelta (k + 999)
private lemma shiftedDelta_pos (k : ℕ) : 0 < shiftedDelta k := benchmarkDelta_pos (k + 999)
private noncomputable abbrev locC : ℕ → ℝ := eagvC 400 shiftedDelta
private noncomputable abbrev locAlpha : ℕ → ℝ := eagvAlpha 2 (1 / 20)
private noncomputable abbrev locGamma : ℕ → ℝ :=
  stochEagvGamma almostBilinearLocOracle.K_G_bar (eagvB stdBeta) locC shiftedDelta
private noncomputable abbrev locZ0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
private noncomputable abbrev locTraj {Ω : Type*} (idx : ℕ → Ω → Fin 2 × Fin 2 × Fin 2) :
    ℕ → Ω → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  stochEagvTrajectory almostBilinearLocOracle (1 / 20) 400 shiftedDelta locZ0 locZ0 idx

private lemma eagvCInf_shiftedDelta_ge : 399 ≤ eagvCInf 400 shiftedDelta := by
  have hprod : ∀ m : ℕ, (∏ j ∈ Finset.range m, (1 + shiftedDelta j)) =
      (1001 / 1000 : ℝ) * (((m : ℝ) + 1000) / ((m : ℝ) + 1001)) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, ih, shiftedDelta, benchmarkDelta_def]
      have h1 : (0 : ℝ) < m + 1000 := by positivity
      have h2 : (0 : ℝ) < m + 1001 := by positivity
      have h3 : (0 : ℝ) < m + 1002 := by positivity
      push_cast; field_simp; ring
  refine ge_of_tendsto (tendsto_eagvC (c₀ := 400) (by norm_num) fun k ↦ (shiftedDelta_pos k).le)
    (Filter.Eventually.of_forall fun k ↦ ?_)
  rw [eagvC_eq_div_prod, hprod]
  have hden_pos : 0 < (1001 / 1000 : ℝ) * (((k : ℝ) + 1000) / ((k : ℝ) + 1001)) := by positivity
  have hden_le : (1001 / 1000 : ℝ) * (((k : ℝ) + 1000) / ((k : ℝ) + 1001)) ≤ 1001 / 1000 :=
    mul_le_of_le_one_right (by norm_num) ((div_le_one (by positivity)).mpr (by linarith))
  exact (show (399 : ℝ) ≤ 400 / (1001 / 1000) by norm_num).trans
    (div_le_div_of_nonneg_left (by norm_num) hden_pos hden_le)

private lemma locC_ge (k : ℕ) : 399 ≤ locC k := eagvCInf_shiftedDelta_ge.trans
  (eagvCInf_le_eagvC (by norm_num) (fun j ↦ (shiftedDelta_pos j).le) k)

private lemma locAlpha_mem (k : ℕ) : locAlpha k ∈ Set.Icc (49 / 1000 : ℝ) (1 / 20) :=
  ⟨(by norm_num : (49 / 1000 : ℝ) ≤ _).trans ((normal_alpha_lemma (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (1 / 20 : ℝ) ∈ Set.Ioo 0 (3 / (4 * 2)))).2.1.trans
    (eagvAlpha_mem_Icc (by norm_num) (by norm_num) k).1),
   (eagvAlpha_mem_Icc (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (1 / 20 : ℝ) ∈ Set.Ioo 0 (3 / (4 * 2))) k).2⟩

private lemma conformal_contract_le {p q r : ℝ} (hr : 0 ≤ r)
    (hquad : (p + (3 / 4 : ℝ) * q) ^ 2 + q ^ 2 ≤ r ^ 2) (u : EuclideanSpace ℝ (Fin 2)) :
    ‖p • u + q • locG u‖ ≤ r * ‖u‖ := by
  have hsq_eq : ‖p • u + q • locG u‖ ^ 2 = ((p + (3 / 4 : ℝ) * q) ^ 2 + q ^ 2) * ‖u‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      almostBilinearOp_apply_zero, almostBilinearOp_apply_one, Fin.isValue]; ring
  have hsq : ‖p • u + q • locG u‖ ^ 2 ≤ (r * ‖u‖) ^ 2 := by
    rw [hsq_eq, mul_pow]; exact mul_le_mul_of_nonneg_right hquad (sq_nonneg _)
  nlinarith [norm_nonneg (p • u + q • locG u), mul_nonneg hr (norm_nonneg u)]

private lemma norm_locOracle_comp (i : Fin 2) (z : EuclideanSpace ℝ (Fin 2)) :
    ‖almostBilinearLocOracle.comp i z‖ ≤ 2 * ‖z‖ := by
  have hf : ‖locNoise z‖ ≤ (3 / 4 : ℝ) * ‖z‖ := by
    rw [norm_locNoise]; exact mul_le_mul_of_nonneg_left
      (max_le (norm_nonneg z) (sub_le_self _ (by norm_num))) (by norm_num)
  have hG := norm_locG z; obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · rw [locComp0]; exact (norm_add_le _ _).trans (by linarith)
  · rw [locComp1]; exact (norm_sub_le _ _).trans (by linarith)

private lemma locComp_sub_norm (i : Fin 2) (u : EuclideanSpace ℝ (Fin 2)) :
    ‖almostBilinearLocOracle.comp i u - locG u‖ = ‖locNoise u‖ := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · rw [locComp0, add_sub_cancel_left]
  · rw [locComp1, sub_sub_cancel_left, norm_neg]

private lemma locHalf_norm_le {α β : ℝ} (hα_lo : 49 / 1000 ≤ α) (hα_hi : α ≤ 1 / 20)
    (hβ_lo : 0 ≤ β) (hβ_hi : β ≤ 1 / 2) (z zBar : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    ‖stochEagvHalf almostBilinearLocOracle.comp α β z zBar i‖ ≤
      (1 - β) * (97 / 100) * ‖z‖ + β * ‖zBar‖ + (1 / 20) * ‖locNoise z‖ := by
  have hlin : ‖(1 - β) • z - α • locG z‖ ≤ (1 - β) * (97 / 100) * ‖z‖ := by
    rw [sub_eq_add_neg, ← neg_smul]
    refine conformal_contract_le (mul_nonneg (by linarith) (by norm_num)) ?_ z
    have h1b : (1 - β) ^ 2 ≤ 1 - β := by nlinarith
    have hα2 : α ^ 2 ≤ 1 / 400 := by nlinarith
    nlinarith
  rw [show stochEagvHalf almostBilinearLocOracle.comp α β z zBar i =
      ((1 - β) • z - α • locG z) + β • zBar - α • (almostBilinearLocOracle.comp i z - locG z) by
    rw [stochEagvHalf_def]; module]
  have h1 := (norm_add_le ((1 - β) • z - α • locG z) (β • zBar)).trans (add_le_add hlin le_rfl)
  rw [norm_smul, Real.norm_of_nonneg hβ_lo] at h1
  have h2 : ‖α • (almostBilinearLocOracle.comp i z - locG z)‖ = α * ‖locNoise z‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith), locComp_sub_norm]
  have h3 := norm_sub_le ((1 - β) • z - α • locG z + β • zBar)
    (α • (almostBilinearLocOracle.comp i z - locG z))
  rw [h2] at h3; nlinarith [norm_nonneg (locNoise z)]

private lemma locNext_norm_le {α β : ℝ} (hα_lo : 49 / 1000 ≤ α) (hα_hi : α ≤ 1 / 20)
    (hβ_lo : 0 ≤ β) (hβ_hi : β ≤ 1 / 2) (z zBar : EuclideanSpace ℝ (Fin 2)) (i₁ i₂ : Fin 2) :
    ‖stochEagvNext almostBilinearLocOracle.comp α β z zBar i₁ i₂‖ ≤
      (1 - β) * (97 / 100) * ‖z‖ + β * (97 / 100) * ‖zBar‖ + (1 / 320) * ‖locNoise z‖ +
        (1 / 20) * ‖locNoise (stochEagvHalf almostBilinearLocOracle.comp α β z zBar i₁)‖ := by
  set zh := stochEagvHalf almostBilinearLocOracle.comp α β z zBar i₁
  set d₁ := almostBilinearLocOracle.comp i₁ z - locG z
  set d₂ := almostBilinearLocOracle.comp i₂ zh - locG zh
  have hid : stochEagvNext almostBilinearLocOracle.comp α β z zBar i₁ i₂ =
      (((1 - β - 25 / 16 * α ^ 2) • z + (-α * (1 - β - 3 / 2 * α)) • locG z) +
        β • (zBar - α • locG zBar)) + ((α ^ 2) • locG d₁ - α • d₂) := by
    have hzh : zh = (1 - β) • z + β • zBar - α • locG z - α • d₁ := by
      dsimp only [zh, d₁]; rw [stochEagvHalf_def]; module
    have hcomp₂ : almostBilinearLocOracle.comp i₂ zh = locG zh + d₂ := (add_sub_cancel _ _).symm
    rw [stochEagvNext_def]; change z + β • (zBar - z) - α • almostBilinearLocOracle.comp i₂ zh = _
    rw [hcomp₂, hzh]; ext j; revert j; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        almostBilinearOp_apply_zero, almostBilinearOp_apply_one] <;> ring
  have hz_term : ‖(1 - β - 25 / 16 * α ^ 2) • z + (-α * (1 - β - 3 / 2 * α)) • locG z‖ ≤
      (1 - β) * (97 / 100) * ‖z‖ := by
    refine conformal_contract_le (mul_nonneg (by linarith) (by norm_num)) ?_ z
    have h1b : 1 / 2 ≤ 1 - β := by linarith
    have hpq1 : 0 ≤ 1 - β - 25 / 16 * α ^ 2 + 3 / 4 * (-α * (1 - β - 3 / 2 * α)) := by nlinarith
    have hpq2 : 1 - β - 25 / 16 * α ^ 2 + 3 / 4 * (-α * (1 - β - 3 / 2 * α)) ≤
        (964 / 1000) * (1 - β) := by nlinarith
    have hq1 : -(1 / 20) * (1 - β) ≤ -α * (1 - β - 3 / 2 * α) := by nlinarith
    have hq2 : -α * (1 - β - 3 / 2 * α) ≤ 0 := by nlinarith
    nlinarith
  have hzb_term : ‖zBar - α • locG zBar‖ ≤ (97 / 100) * ‖zBar‖ := by
    rw [show zBar - α • locG zBar = (1 : ℝ) • zBar + (-α) • locG zBar by module]
    exact conformal_contract_le (by norm_num) (by nlinarith) zBar
  have h12 := norm_add_le ((1 - β - 25 / 16 * α ^ 2) • z + (-α * (1 - β - 3 / 2 * α)) • locG z)
    (β • (zBar - α • locG zBar))
  have h34 := norm_sub_le ((α ^ 2) • locG d₁) (α • d₂)
  rw [norm_smul, Real.norm_of_nonneg hβ_lo] at h12
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (sq_nonneg α), Real.norm_of_nonneg (by linarith),
    norm_locG, locComp_sub_norm, locComp_sub_norm] at h34
  have hα2_le : α ^ 2 ≤ 1 / 400 := by nlinarith
  have hlin12 : ‖((1 - β - 25 / 16 * α ^ 2) • z + (-α * (1 - β - 3 / 2 * α)) • locG z) +
      β • (zBar - α • locG zBar)‖ ≤ (1 - β) * (97 / 100) * ‖z‖ + β * (97 / 100) * ‖zBar‖ := by
    nlinarith [norm_nonneg zBar]
  have hrem34 : ‖(α ^ 2) • locG d₁ - α • d₂‖ ≤
      (1 / 320) * ‖locNoise z‖ + (1 / 20) * ‖locNoise zh‖ := by
    nlinarith [norm_nonneg (locNoise z), norm_nonneg (locNoise zh)]
  rw [hid]; exact (norm_add_le _ _).trans (by linarith)

private lemma locGamma_bounds {k : ℕ} (hk : k ≤ 13) :
    0 ≤ locGamma k ∧ locGamma k ≤ 1 / 200000 := by
  have hc1 := locC_ge (k + 1); have hδp := shiftedDelta_pos k
  have hkr : (k : ℝ) ≤ 13 := by exact_mod_cast hk
  have hδ_le : shiftedDelta k ≤ 1 / 1002000 := by
    rw [shiftedDelta, benchmarkDelta_def, one_div_le (by positivity) (by norm_num)]
    push_cast; nlinarith
  have hinv : (1002001 : ℝ) ≤ 1 + 1 / shiftedDelta k := by
    linarith [one_div_le_one_div_of_le hδp hδ_le,
      show (1 : ℝ) / (1 / 1002000) = 1002000 by norm_num]
  change 0 ≤ stochEagvGamma almostBilinearLocOracle.K_G_bar (eagvB stdBeta) locC shiftedDelta k ∧
    stochEagvGamma almostBilinearLocOracle.K_G_bar (eagvB stdBeta) locC shiftedDelta k ≤ _
  rw [stochEagvGamma_def, eagvB_stdBeta, locK_G_bar]
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩; push_cast; nlinarith

private lemma locPhase1_invariant {Ω : Type*} (idx : ℕ → Ω → Fin 2 × Fin 2 × Fin 2) (ω : Ω) :
    ∀ k ≤ 14, ‖(locTraj idx k ω).1‖ ≤ 1 - (k : ℝ) / 90 ∧
      ‖(locTraj idx k ω).2‖ ≤ 1 + (k : ℝ) / 100000 := by
  have hsteps : ∀ {k : ℕ}, k ≤ 13 →
      ((1 - stdBeta k) * (97 / 100) * (1 - (k : ℝ) / 90) + stdBeta k * (1 + (k : ℝ) / 100000) +
          (1 / 20) * ((3 / 4) * max 0 ((1 - (k : ℝ) / 90) - 17 / 20)) ≤ 1 - (k : ℝ) / 90) ∧
      ((1 - stdBeta k) * (97 / 100) * (1 - (k : ℝ) / 90) +
          stdBeta k * (97 / 100) * (1 + (k : ℝ) / 100000) +
          (17 / 320) * ((3 / 4) * max 0 ((1 - (k : ℝ) / 90) - 17 / 20)) ≤
        1 - ((k : ℝ) + 1) / 90) := fun {k} hk ↦ by
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hkr : (k : ℝ) ≤ 13 := by exact_mod_cast hk
    have hkn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [stdBeta_def, ← mul_le_mul_iff_right₀ hk2, ← mul_le_mul_iff_right₀ hk2]
    rcases le_total ((1 - (k : ℝ) / 90) - 17 / 20) 0 with hm | hm <;>
      [rw [max_eq_left hm]; rw [max_eq_right hm]] <;> constructor <;> field_simp <;> nlinarith
  intro k hk; induction k with
  | zero =>
    have hz0 : ‖locZ0‖ = 1 := by rw [← Real.sqrt_sq (norm_nonneg _), lp2_norm_sq]; norm_num
    simp [locTraj, stochEagvTrajectory_def, hz0]
  | succ k ih =>
    have hk_le : k ≤ 13 := Nat.lt_succ_iff.mp hk
    obtain ⟨ihz, ihzb⟩ := ih (Nat.le_succ_of_le hk_le); obtain ⟨hα_lo, hα_hi⟩ := locAlpha_mem k
    have hβ_lo := (stdBeta_mem_Ioo k).1.le; have hβ_hi := stdBeta_le_half k
    set st := locTraj idx k ω
    set zh := stochEagvHalf almostBilinearLocOracle.comp (locAlpha k) (stdBeta k) st.1 st.2
      (idx k ω).1
    set zn := stochEagvNext almostBilinearLocOracle.comp (locAlpha k) (stdBeta k) st.1 st.2
      (idx k ω).1 (idx k ω).2.1
    have hnz : ‖locNoise st.1‖ ≤ (3 / 4 : ℝ) * max 0 ((1 - (k : ℝ) / 90) - 17 / 20) := by
      rw [norm_locNoise]; gcongr
    have hzh_le : ‖zh‖ ≤ 1 - (k : ℝ) / 90 := by
      have h1 := locHalf_norm_le hα_lo hα_hi hβ_lo hβ_hi st.1 st.2 (idx k ω).1
      nlinarith [ihz, ihzb, hnz, (hsteps hk_le).1]
    have hnzh : ‖locNoise zh‖ ≤ (3 / 4 : ℝ) * max 0 ((1 - (k : ℝ) / 90) - 17 / 20) := by
      rw [norm_locNoise]; gcongr
    have hzn_le : ‖zn‖ ≤ 1 - ((k : ℝ) + 1) / 90 := by
      have h2 := locNext_norm_le hα_lo hα_hi hβ_lo hβ_hi st.1 st.2 (idx k ω).1 (idx k ω).2.1
      nlinarith [ihz, ihzb, hnz, hnzh, (hsteps hk_le).2]
    dsimp only [locTraj]; rw [stochEagvTrajectory_def, stochEagvIter_succ]
    refine ⟨by push_cast; exact hzn_le, ?_⟩
    change ‖stochEagvAnchorNext almostBilinearLocOracle.comp (locGamma k) st.2 zn (idx k ω).2.2‖ ≤ _
    rw [stochEagvAnchorNext_def]; refine (norm_add_le _ _).trans ?_
    obtain ⟨hγ_nn, hγ_le⟩ := locGamma_bounds hk_le
    rw [norm_smul, Real.norm_of_nonneg hγ_nn]
    have hzn1 : ‖zn‖ ≤ 1 :=
      hzn_le.trans (by linarith [show (0 : ℝ) ≤ ((k : ℝ) + 1) / 90 by positivity])
    have hcomp_zn : ‖almostBilinearLocOracle.comp (idx k ω).2.2 zn‖ ≤ 2 :=
      (norm_locOracle_comp (idx k ω).2.2 zn).trans (by linarith)
    push_cast; nlinarith [norm_nonneg (almostBilinearLocOracle.comp (idx k ω).2.2 zn)]

private lemma locPhase2_invariant {Ω : Type*} (idx : ℕ → Ω → Fin 2 × Fin 2 × Fin 2) (ω : Ω) :
    ∀ m : ℕ, ‖(locTraj idx (14 + m) ω).1‖ ≤ 17 / 20 ∧
      stochEagvLyapunovProc almostBilinearLocOracle 0 (1 / 20) 400 shiftedDelta
        locZ0 locZ0 idx (14 + m) ω ≤ 440 ∧
      (∀ i₁ : Fin 2, ‖stochEagvHalf almostBilinearLocOracle.comp (locAlpha (14 + m))
        (stdBeta (14 + m)) (locTraj idx (14 + m) ω).1 (locTraj idx (14 + m) ω).2 i₁‖ ≤
          17 / 20) := by
  have hzb_bound : ∀ {k : ℕ} {z zBar : EuclideanSpace ℝ (Fin 2)},
      eagvLyapunov locG 0 (eagvA locAlpha stdBeta) (eagvB stdBeta) locC k z zBar ≤ 440 →
        ‖zBar‖ ≤ 11 / 10 := fun {k z zBar} hV ↦ by
    have hα := (locAlpha_mem k).1; have hc := locC_ge k
    rw [eagvLyapunov_def, eagvA_stdBeta, eagvB_stdBeta, zero_sub, norm_neg, inner_sub_right] at hV
    have hmono : 0 ≤ inner ℝ (locG z) z := by
      have hm := isMonotoneOperatorOn_almostBilinearOp (by norm_num : (0 : ℝ) ≤ 3 / 4)
        z (Set.mem_univ z) 0 (Set.mem_univ 0)
      rwa [(almostBilinearOp_eq_zero_iff (3 / 4) 0).mpr rfl, sub_zero, sub_zero] at hm
    set A := locAlpha k * ((k : ℝ) + 1) * ((k : ℝ) + 2) / 2; set B := (k : ℝ) + 1
    have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
    have hBcs := mul_le_mul_of_nonneg_left (real_inner_le_norm (locG z) zBar) hB_nn
    have hBmono := mul_nonneg hB_nn hmono
    have hdisc : B ^ 2 ≤ 84 * A := by
      dsimp only [A, B]; have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k; nlinarith
    have h4A : 0 ≤ (4 * A) * (A * ‖locG z‖ ^ 2 - B * (‖locG z‖ * ‖zBar‖) + 21 * ‖zBar‖ ^ 2) := by
      rw [show (4 * A) * (A * ‖locG z‖ ^ 2 - B * (‖locG z‖ * ‖zBar‖) + 21 * ‖zBar‖ ^ 2) =
          (2 * A * ‖locG z‖ - B * ‖zBar‖) ^ 2 + (84 * A - B ^ 2) * ‖zBar‖ ^ 2 by ring]
      exact add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hdisc) (sq_nonneg _))
    have hquad := nonneg_of_mul_nonneg_right h4A (by dsimp only [A]; positivity)
    nlinarith [sq_nonneg ‖zBar‖, norm_nonneg zBar]
  have half_le : ∀ {k : ℕ} {st : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)},
      14 ≤ k → ‖st.1‖ ≤ 17 / 20 →
      eagvLyapunov locG 0 (eagvA locAlpha stdBeta) (eagvB stdBeta) locC k st.1 st.2 ≤ 440 →
      ∀ i₁ : Fin 2, ‖stochEagvHalf almostBilinearLocOracle.comp (locAlpha k)
        (stdBeta k) st.1 st.2 i₁‖ ≤ 17 / 20 := fun {k} {st} hk hz hV i₁ ↦ by
    obtain ⟨hα_lo, hα_hi⟩ := locAlpha_mem k; have hzb_le := hzb_bound hV
    have hβ_hi : stdBeta k ≤ 1 / 16 := by
      rw [stdBeta_def]; exact one_div_le_one_div_of_le (by norm_num)
        (by exact_mod_cast (by omega : 16 ≤ k + 2))
    have h1 := locHalf_norm_le hα_lo hα_hi (stdBeta_mem_Ioo k).1.le (hβ_hi.trans (by norm_num))
      st.1 st.2 i₁
    rw [locNoise_zero hz, norm_zero, mul_zero, add_zero] at h1
    have h2 : (1 - stdBeta k) * (97 / 100) * ‖st.1‖ + stdBeta k * ‖st.2‖ ≤ 17 / 20 := by
      have h1b : 0 ≤ 1 - stdBeta k := by linarith
      have hst1 := mul_le_mul_of_nonneg_left hz
        (mul_nonneg h1b (by norm_num : (0 : ℝ) ≤ 97 / 100))
      have hst2 := mul_le_mul_of_nonneg_left hzb_le (stdBeta_mem_Ioo k).1.le
      nlinarith
    exact h1.trans h2
  intro m; induction m with
  | zero =>
    have h14 := locPhase1_invariant idx ω 14 le_rfl; set st14 := locTraj idx 14 ω
    have hz14 : ‖st14.1‖ ≤ 17 / 20 := h14.1.trans (by norm_num)
    have hzb14 : ‖st14.2‖ ≤ 1001 / 1000 := h14.2.trans (by norm_num)
    have hV14 : stochEagvLyapunovProc almostBilinearLocOracle 0 (1 / 20) 400 shiftedDelta
        locZ0 locZ0 idx 14 ω ≤ 440 := by
      rw [stochEagvLyapunovProc_def, eagvLyapunov_def, eagvA_stdBeta, eagvB_stdBeta, zero_sub,
        norm_neg]
      have hG14 : ‖almostBilinearLocOracle.G st14.1‖ ≤ 17 / 16 := by
        change ‖locG st14.1‖ ≤ 17 / 16; rw [norm_locG]; linarith
      have hα14 : eagvAlpha almostBilinearLocOracle.R (1 / 20) 14 ≤ 1 / 20 := (locAlpha_mem 14).2
      have hc14 : locC 14 ≤ 400 := by
        simpa [eagvC_zero] using eagvC_antitone (by norm_num : (0 : ℝ) ≤ 400)
          (fun j ↦ (shiftedDelta_pos j).le) (Nat.zero_le 14)
      have hc14_nn :=
        eagvC_nonneg (by norm_num : (0 : ℝ) ≤ 400) (fun j ↦ (shiftedDelta_pos j).le) 14
      have hin : inner ℝ (almostBilinearLocOracle.G st14.1) (st14.1 - st14.2) ≤
          (17 / 16 : ℝ) * (17 / 20 + 1001 / 1000) := (real_inner_le_norm _ _).trans
        (mul_le_mul hG14 ((norm_sub_le _ _).trans (by linarith)) (norm_nonneg _) (by norm_num))
      nlinarith [norm_nonneg (almostBilinearLocOracle.G st14.1), norm_nonneg st14.2]
    exact ⟨hz14, hV14, half_le le_rfl hz14 (by rwa [stochEagvLyapunovProc_def] at hV14)⟩
  | succ m ih =>
    set k := 14 + m; obtain ⟨ihz, ihV, ihzh⟩ := ih; obtain ⟨hα_lo, hα_hi⟩ := locAlpha_mem k
    set st := locTraj idx k ω
    have ihV' : eagvLyapunov locG 0 (eagvA locAlpha stdBeta) (eagvB stdBeta) locC k st.1 st.2 ≤
        440 := by rw [stochEagvLyapunovProc_def] at ihV; exact ihV
    have hzb_le := hzb_bound ihV'
    have hβ_hi : stdBeta k ≤ 1 / 16 := by
      rw [stdBeta_def]; exact one_div_le_one_div_of_le (by norm_num)
        (by exact_mod_cast (by omega : 16 ≤ k + 2))
    set zh := stochEagvHalf almostBilinearLocOracle.comp (locAlpha k) (stdBeta k) st.1 st.2
      (idx k ω).1
    set zn := stochEagvNext almostBilinearLocOracle.comp (locAlpha k) (stdBeta k) st.1 st.2
      (idx k ω).1 (idx k ω).2.1
    have hnz := locNoise_zero ihz; have hnzh := locNoise_zero (ihzh (idx k ω).1)
    have hzn_le : ‖zn‖ ≤ 17 / 20 := by
      have h1 := locNext_norm_le hα_lo hα_hi (stdBeta_mem_Ioo k).1.le
        (hβ_hi.trans (by norm_num)) st.1 st.2 (idx k ω).1 (idx k ω).2.1
      rw [hnz, hnzh, norm_zero, mul_zero, mul_zero, add_zero, add_zero] at h1
      have h1b : 0 ≤ 1 - stdBeta k := by linarith
      have hst1 := mul_le_mul_of_nonneg_left ihz
        (mul_nonneg h1b (by norm_num : (0 : ℝ) ≤ 97 / 100))
      have hst2 := mul_le_mul_of_nonneg_left hzb_le
        (mul_nonneg (stdBeta_mem_Ioo k).1.le (by norm_num : (0 : ℝ) ≤ 97 / 100))
      nlinarith
    have hnzn := locNoise_zero hzn_le
    have hcomp_eq : ∀ i u, locNoise u = 0 → almostBilinearLocOracle.comp i u = locG u :=
      fun i u hu ↦ by
        obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        · rw [locComp0, hu, add_zero]
        · rw [locComp1, hu, sub_zero]
    have hα_eq := eagvGenAlpha_stdBeta_eq_eagvAlpha (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (1 / 20 : ℝ) ∈ Set.Ioo 0 _) k
    have hst_succ : locTraj idx (k + 1) ω = (detEagvNext locG (eagvGenAlpha 2 (1 / 20) stdBeta)
          stdBeta k st.1 st.2, detEagvAnchorNext locG locGamma k (detEagvNext locG
            (eagvGenAlpha 2 (1 / 20) stdBeta) stdBeta k st.1 st.2) st.2) := by
      have hzh_det : zh = detEagvHalf locG (eagvGenAlpha 2 (1 / 20) stdBeta) stdBeta k st.1 st.2 :=
        by dsimp only [zh]; rw [stochEagvHalf_def, detEagvHalf_def, hα_eq, hcomp_eq _ _ hnz]
      have hzn_det : zn = detEagvNext locG (eagvGenAlpha 2 (1 / 20) stdBeta) stdBeta k st.1 st.2 :=
        by dsimp only [zn]; rw [stochEagvNext_def, detEagvNext_def, hα_eq, ← hzh_det,
          hcomp_eq _ _ hnzh]
      dsimp only [locTraj]; rw [stochEagvTrajectory_def, stochEagvIter_succ]
      change (zn, stochEagvAnchorNext almostBilinearLocOracle.comp (locGamma k) st.2 zn _) = _
      rw [stochEagvAnchorNext_def, detEagvAnchorNext_def, ← hzn_det, hcomp_eq _ _ hnzn]
    have hγ_mem : locGamma k ∈ Set.Icc 0 (eagvGamma (eagvB stdBeta) locC shiftedDelta k) := by
      have hB := eagvB_pos (fun j ↦ (stdBeta_mem_Ioo j).2) (k + 1)
      have hc := eagvC_pos (by norm_num : (0 : ℝ) < 400) (fun j ↦ (shiftedDelta_pos j).le) (k + 1)
      have hδp := shiftedDelta_pos k
      change stochEagvGamma almostBilinearLocOracle.K_G_bar (eagvB stdBeta) locC shiftedDelta k ∈ _
      rw [stochEagvGamma_def, eagvGamma_def, locK_G_bar]
      exact ⟨by positivity, div_le_div_of_nonneg_left hB.le (by positivity)
        (by nlinarith [show 0 < 1 + 1 / shiftedDelta k by positivity])⟩
    have hdec := eagvLyapunov_succ_le_of_gamma_mem_Icc (G := locG) (R := 2) (α₀ := 1 / 20)
      (c₀ := 400) (β := stdBeta) (δ := shiftedDelta) (γ := locGamma) (k := k) (by norm_num)
      stdBeta_mem_Ioo (by rw [hα_eq]; exact eagvAlpha_mem_Ioo_inv (by norm_num) (by norm_num) k)
      (by norm_num) shiftedDelta_pos hγ_mem (isMonotoneOperatorOn_almostBilinearOp (by norm_num))
      (fun z₁ z₂ ↦ (lip_locG z₁ z₂).trans (by nlinarith [norm_nonneg (z₁ - z₂)])) 0 st.1 st.2
    have hA_eq : eagvA (eagvGenAlpha 2 (1 / 20) stdBeta) stdBeta = eagvA locAlpha stdBeta := by
      ext j; rw [eagvA_def, eagvGenAlpha_stdBeta_eq_eagvAlpha (by norm_num) (by norm_num) j,
        eagvA_def]
    have hV_succ : stochEagvLyapunovProc almostBilinearLocOracle 0 (1 / 20) 400 shiftedDelta
        locZ0 locZ0 idx (k + 1) ω ≤ 440 := by
      rw [stochEagvLyapunovProc_def]; dsimp only [locTraj] at hst_succ; rw [hst_succ]
      change eagvLyapunov locG 0 (eagvA locAlpha stdBeta) (eagvB stdBeta) locC (k + 1) _ _ ≤ 440
      rw [← hA_eq]; exact hdec.trans (by rw [hA_eq]; exact ihV')
    have hz_succ : (locTraj idx (k + 1) ω).1 = zn := by
      dsimp only [locTraj]; rw [stochEagvTrajectory_def, stochEagvIter_succ]; rfl
    rw [show 14 + (m + 1) = k + 1 by omega]
    exact ⟨by rw [hz_succ]; exact hzn_le, hV_succ, half_le (by omega)
      (by rw [hz_succ]; exact hzn_le) (by rwa [stochEagvLyapunovProc_def] at hV_succ)⟩

private lemma loc_summabilityCondition {Ω : Type*} (idx : ℕ → Ω → Fin 2 × Fin 2 × Fin 2) :
    SatisfiesSummabilityCondition almostBilinearLocOracle (1 / 20) 400 shiftedDelta
      locZ0 locZ0 idx 25000 25000 := by
  have hCG_eq : ∀ z, ‖z‖ ≤ 17 / 20 → almostBilinearLocOracle.C_G z = 1 := fun z hz ↦
    ite_eq_left_iff.mpr fun h ↦ (h hz).elim
  have hCG_sub : ∀ z, almostBilinearLocOracle.C_G z - 1 ≤ (9 / 25 : ℝ) := fun z ↦ by
    change (if ‖z‖ ≤ 17 / 20 then (1 : ℝ) else 34 / 25) - 1 ≤ (9 / 25 : ℝ)
    split_ifs <;> norm_num
  have hpow : ∀ k : ℕ, k < 14 → ((k : ℝ) + 1) ^ 4 ≤ 14 ^ 4 := fun k hk ↦ by
    have : (k : ℝ) + 1 ≤ 14 := by exact_mod_cast Nat.succ_le_of_lt hk
    gcongr
  refine ⟨by norm_num, by norm_num, fun k ω ↦ ?_, fun k ω ↦ ?_⟩
  · dsimp only; by_cases hk : k < 14
    · have h14 := locPhase1_invariant idx ω k hk.le; set z := (locTraj idx k ω).1
      have hG : ‖almostBilinearLocOracle.G z‖ ≤ 5 / 4 := by
        change ‖locG z‖ ≤ 5 / 4; rw [norm_locG]; nlinarith [h14.1, Nat.cast_nonneg (α := ℝ) k]
      have hG2 : ‖almostBilinearLocOracle.G z‖ ^ 2 ≤ (25 / 16 : ℝ) := by
        nlinarith [norm_nonneg (almostBilinearLocOracle.G z)]
      exact (mul_le_mul (hCG_sub z) hG2 (sq_nonneg _) (by norm_num)).trans
        ((le_div_iff₀ (by positivity)).mpr (by nlinarith [hpow k hk]))
    · obtain ⟨m, rfl⟩ : ∃ m, k = 14 + m := ⟨k - 14, by omega⟩
      rw [hCG_eq _ (locPhase2_invariant idx ω m).1, sub_self, zero_mul]; positivity
  · dsimp only; by_cases hk : k < 14
    · have h14 := locPhase1_invariant idx ω k hk.le; obtain ⟨hα_lo, hα_hi⟩ := locAlpha_mem k
      set st := locTraj idx k ω
      have hterm : ∀ i₁ : Fin 2,
          (almostBilinearLocOracle.C_G (stochEagvHalf almostBilinearLocOracle.comp (locAlpha k)
            (stdBeta k) st.1 st.2 i₁) - 1) *
            ‖almostBilinearLocOracle.G (stochEagvHalf almostBilinearLocOracle.comp (locAlpha k)
              (stdBeta k) st.1 st.2 i₁)‖ ^ 2 ≤ 9 / 16 := fun i₁ ↦ by
        set zh := stochEagvHalf almostBilinearLocOracle.comp (locAlpha k) (stdBeta k) st.1 st.2 i₁
        have hz1 : ‖st.1‖ ≤ 1 :=
          h14.1.trans (by linarith [show (0 : ℝ) ≤ (k : ℝ) / 90 by positivity])
        have hkr : (k : ℝ) ≤ 14 := by exact_mod_cast hk.le
        have hzb1 : ‖st.2‖ ≤ 1001 / 1000 := h14.2.trans (by linarith)
        have hnz : ‖locNoise st.1‖ ≤ 9 / 80 := by
          rw [norm_locNoise]
          linarith [max_le (by norm_num : (0 : ℝ) ≤ 3 / 20)
            (by linarith : ‖st.1‖ - 17 / 20 ≤ 3 / 20)]
        have hβ_lo := (stdBeta_mem_Ioo k).1.le; have hβ_hi := stdBeta_le_half k
        have h1β : 0 ≤ 1 - stdBeta k := by linarith
        have hzh_le : ‖zh‖ ≤ 1 := by
          have h1 := locHalf_norm_le hα_lo hα_hi hβ_lo hβ_hi st.1 st.2 i₁; nlinarith
        have hG : ‖almostBilinearLocOracle.G zh‖ ≤ 5 / 4 := by
          change ‖locG zh‖ ≤ 5 / 4; rw [norm_locG]; linarith
        have hG2 : ‖almostBilinearLocOracle.G zh‖ ^ 2 ≤ (25 / 16 : ℝ) := by
          nlinarith [norm_nonneg (almostBilinearLocOracle.G zh)]
        have hsub' : almostBilinearLocOracle.C_G zh - 1 ≤ (9 / 25 : ℝ) := hCG_sub zh
        nlinarith [sq_nonneg ‖almostBilinearLocOracle.G zh‖]
      have hR : almostBilinearLocOracle.R = 2 := rfl; rw [hR, Fin.sum_univ_two]
      exact (by linarith [hterm 0, hterm 1] : _ ≤ (9 / 16 : ℝ)).trans
        ((le_div_iff₀ (by positivity)).mpr (by nlinarith [hpow k hk]))
    · obtain ⟨m, rfl⟩ : ∃ m, k = 14 + m := ⟨k - 14, by omega⟩
      have hR : almostBilinearLocOracle.R = 2 := rfl
      rw [Fin.sum_univ_two, hR, hCG_eq _ ((locPhase2_invariant idx ω m).2.2 0),
        hCG_eq _ ((locPhase2_invariant idx ω m).2.2 1)]; norm_num; positivity

private lemma locV1_gt {zn zbn : EuclideanSpace ℝ (Fin 2)} (hzn0 : zn 0 = 15387 / 16000)
    (hzn1_lo : 422 / 10000 < zn 1) (hzn1_hi : zn 1 < 423 / 10000)
    (hzb0_lo : 1 - 1 / 100000000 ≤ zbn 0) (hzb0_hi : zbn 0 ≤ 1 + 1 / 100000000)
    (hzb1_lo : -(1 / 100000000) ≤ zbn 1) (hzb1_hi : zbn 1 ≤ 1 / 100000000) :
    400 + 5 / 64 + 4 / 10000 < eagvLyapunov almostBilinearLocOracle.G 0
      (eagvA (eagvAlpha almostBilinearLocOracle.R (1 / 20)) stdBeta) (eagvB stdBeta)
      (eagvC 400 shiftedDelta) 1 zn zbn := by
  have hc1_ge : 400 - 1 / 2500 ≤ eagvC 400 shiftedDelta 1 := by
    rw [eagvC_succ, eagvC_zero, show shiftedDelta 0 = 1 / 1002000 by
      rw [shiftedDelta, benchmarkDelta_def]; norm_num]; norm_num
  have hα1_eq : eagvAlpha almostBilinearLocOracle.R (1 / 20) 1 = 74 / 1485 := by
    rw [show eagvAlpha almostBilinearLocOracle.R (1 / 20) 1 = eagvAlpha 2 (1 / 20) 1 from rfl,
      eagvAlpha_succ, eagvAlpha_zero]; norm_num
  rw [eagvLyapunov_def]; have hG : almostBilinearLocOracle.G zn = locG zn := rfl
  rw [hG, eagvA_stdBeta, eagvB_stdBeta, hα1_eq, zero_sub, norm_neg,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp only [almostBilinearOp_apply_zero, almostBilinearOp_apply_one, PiLp.sub_apply,
    star_trivial, Fin.isValue, Nat.cast_one]
  rw [show (1 : ℝ) + 1 = 2 by norm_num, show (1 : ℝ) + 2 = 3 by norm_num, hzn0]
  have ht1 : (2164 / 10000 : ℝ) ≤ (74 / 1485 : ℝ) * 2 * 3 / 2 *
      ((3 / 4 * (15387 / 16000) + zn 1) ^ 2 + (-(15387 / 16000) + 3 / 4 * zn 1) ^ 2) := by
    have hsq : (25 / 16 : ℝ) * ((15387 / 16000) ^ 2 + (422 / 10000 : ℝ) ^ 2) ≤
        (3 / 4 * (15387 / 16000) + zn 1) ^ 2 + (-(15387 / 16000) + 3 / 4 * zn 1) ^ 2 := by
      rw [show (3 / 4 * (15387 / 16000) + zn 1) ^ 2 + (-(15387 / 16000) + 3 / 4 * zn 1) ^ 2 =
        (25 / 16 : ℝ) * ((15387 / 16000) ^ 2 + zn 1 ^ 2) by ring]
      nlinarith
    have hnum : (2164 / 10000 : ℝ) ≤
        (74 / 1485 : ℝ) * 2 * 3 / 2 *
          ((25 / 16 : ℝ) * ((15387 / 16000) ^ 2 + (422 / 10000 : ℝ) ^ 2)) := by
      norm_num
    nlinarith
  have hp1 : -(586 / 10000 : ℝ) ≤
      2 * ((15387 / 16000 - zbn 0) * (3 / 4 * (15387 / 16000) + zn 1)) := by
    have h1 : (15387 / 16000 - zbn 0) * (3 / 4 * (15387 / 16000) + zn 1) ≥
        (15387 / 16000 - (1 + 1 / 100000000)) * (3 / 4 * (15387 / 16000) + 423 / 10000) := by
      nlinarith
    linarith
  have hp2 : -(787 / 10000 : ℝ) ≤
      2 * ((zn 1 - zbn 1) * (-(15387 / 16000) + 3 / 4 * zn 1)) := by
    have h2 : (zn 1 - zbn 1) * (-(15387 / 16000) + 3 / 4 * zn 1) ≥
        (423 / 10000 + 1 / 100000000) * (-(15387 / 16000) + 3 / 4 * (422 / 10000)) := by
      nlinarith
    linarith
  have hzb_sq : (1 - 1 / 100000000 : ℝ) ^ 2 ≤ zbn 0 ^ 2 + zbn 1 ^ 2 := by
    nlinarith [sq_nonneg (zbn 1)]
  have ht3 : (399 + 9995 / 10000 : ℝ) ≤ eagvC 400 shiftedDelta 1 * (zbn 0 ^ 2 + zbn 1 ^ 2) :=
    le_trans (by norm_num) (mul_le_mul hc1_ge hzb_sq (by positivity) (by linarith))
  linarith

/-- **Full-standing-hypotheses counterexample to the pathwise Lyapunov step in Theorem 4.9**:
for `almostBilinearLocOracle` (`N = 2`, `R = 2`, `K_G_bar = 68 / 25`) on ANY probability space
`(Ω, mΩ, μ)` with an i.i.d. uniform triple process `idx`, EVERY standing hypothesis of Theorem 4.9
holds (`α₀ = 1 / 20`, `c₀ = 400`, `δ_k = benchmarkDelta (k + 999)`, `1 ≤ c_∞ * α_∞`, `O.G 0 = 0`,
`z₀ = z̄₀ = (1, 0) ≠ 0`, Condition 4.1 with `C₁ = C₂ = 25000`), yet `V_1(ω) ≤ V_0 + sum(0)`
fails with probability at least `1 / 8 > 0`. -/
theorem theorem_4_9_pathwise_lyapunov_counterexample_all_hyps
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {idx : ℕ → Ω → Fin 2 × Fin 2 × Fin 2} (hidx : IsIIDUniformTriples idx μ) :
    let O := almostBilinearLocOracle; let z₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let α₀ : ℝ := 1 / 20; let c₀ : ℝ := 400; let δ : ℕ → ℝ := fun k ↦ benchmarkDelta (k + 999)
    α₀ ∈ Set.Ioo 0 (eagvEta O.R O.K_G_bar) ∧ 0 < c₀ ∧ (∀ k, 0 < δ k) ∧
      Summable (fun k ↦ Real.log (1 + δ k)) ∧
      1 ≤ eagvCInf c₀ δ * eagvAlphaInf O.R α₀ ∧ O.G 0 = 0 ∧ z₀ ≠ 0 ∧
      SatisfiesSummabilityCondition O α₀ c₀ δ z₀ z₀ idx 25000 25000 ∧
      ¬ (∀ᵐ ω ∂μ, stochEagvLyapunovProc O 0 α₀ c₀ δ z₀ z₀ idx 1 ω ≤
          stochEagvLyapunovProc O 0 α₀ c₀ δ z₀ z₀ idx 0 ω +
            stochEagvVarError O α₀ c₀ δ z₀ z₀ idx 0 ω) := by
  intro O z₀ α₀ c₀ δ
  have heta : α₀ ∈ Set.Ioo 0 (eagvEta O.R O.K_G_bar) := by
    have hR : O.R = 2 := rfl; rw [show O.K_G_bar = 68 / 25 from locK_G_bar, hR, eagvEta_def]
    refine ⟨by norm_num, lt_min ?_ ?_⟩ <;>
      · rw [lt_div_iff₀ (by positivity)]; refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
        dsimp only [α₀]; rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hcα : 1 ≤ eagvCInf c₀ δ * eagvAlphaInf O.R α₀ := by
    have hc : 399 ≤ eagvCInf 400 shiftedDelta := eagvCInf_shiftedDelta_ge
    have hα : 49 / 1000 ≤ eagvAlphaInf 2 (1 / 20) := by
      have h := (normal_alpha_lemma (by norm_num : (0 : ℝ) < 2)
        (by norm_num : (1 / 20 : ℝ) ∈ Set.Ioo 0 (3 / (4 * 2)))).2.1
      linarith [show (49 / 1000 : ℝ) ≤ (1 - (3 / 4) * (((1 / 20 : ℝ) * 2) ^ 2 /
        (1 - ((1 / 20 : ℝ) * 2) ^ 2))) * (1 / 20) by norm_num]
    change 1 ≤ eagvCInf 400 shiftedDelta * eagvAlphaInf 2 (1 / 20); nlinarith
  refine ⟨heta, by norm_num, shiftedDelta_pos,
    by simpa [δ] using (summable_nat_add_iff 999).mpr summable_log_one_add_benchmarkDelta,
    hcα, by ext i; change locG 0 i = 0; fin_cases i <;> simp,
    fun h ↦ by simpa [z₀] using congrArg (fun x ↦ x 0) h, loc_summabilityCondition idx, ?_⟩
  intro h_ae
  have hmeas_pos : μ {ω : Ω | idx 0 ω = (0, 0, 0)} ≠ 0 := by
    rw [show μ {ω : Ω | idx 0 ω = (0, 0, 0)} = (Measure.map (idx 0) μ) {(0, 0, 0)} from
      (Measure.map_apply (hidx.measurable 0) (MeasurableSet.singleton _)).symm,
      hidx.map_eq_uniformOn 0, uniformOn_univ,
      Measure.count_singleton' (MeasurableSet.singleton _)]; simp
  have hne : ({ω : Ω | idx 0 ω = (0, 0, 0)} ∩
      {ω : Ω | stochEagvLyapunovProc O 0 α₀ c₀ δ z₀ z₀ idx 1 ω ≤
        stochEagvLyapunovProc O 0 α₀ c₀ δ z₀ z₀ idx 0 ω +
          stochEagvVarError O α₀ c₀ δ z₀ z₀ idx 0 ω}).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hmeas_pos (measure_mono_null (show {ω : Ω | idx 0 ω = (0, 0, 0)} ⊆
      {ω : Ω | ¬ (stochEagvLyapunovProc O 0 α₀ c₀ δ z₀ z₀ idx 1 ω ≤
        stochEagvLyapunovProc O 0 α₀ c₀ δ z₀ z₀ idx 0 ω +
          stochEagvVarError O α₀ c₀ δ z₀ z₀ idx 0 ω)} from
      fun ω hω hle ↦ Set.notMem_empty ω (hemp ▸ ⟨hω, hle⟩)) (ae_iff.mp h_ae))
  obtain ⟨ω, hω_idx, hω_le⟩ := hne; change idx 0 ω = (0, 0, 0) at hω_idx
  change stochEagvLyapunovProc O 0 α₀ c₀ δ z₀ z₀ idx 1 ω ≤ _ at hω_le
  have hz0_norm : ‖z₀‖ = 1 := by
    dsimp only [z₀]; rw [← Real.sqrt_sq (norm_nonneg _), lp2_norm_sq]; norm_num
  have hnz0 : locNoise z₀ = WithLp.toLp 2 ![0, 9 / 80] := by
    ext i; fin_cases i <;> simp [locNoise, hz0_norm]; norm_num
  set zh0 := stochEagvHalf O.comp α₀ (stdBeta 0) z₀ z₀ 0
  set zh1 := stochEagvHalf O.comp α₀ (stdBeta 0) z₀ z₀ 1
  have hzh0_eq : zh0 = WithLp.toLp 2 ![77 / 80, 71 / 1600] := by
    dsimp only [zh0]; rw [stochEagvHalf_def, locComp0, stdBeta_def]
    ext i; fin_cases i <;> simp [α₀, z₀, hnz0] <;> norm_num
  have hzh1_eq : zh1 = WithLp.toLp 2 ![77 / 80, 89 / 1600] := by
    dsimp only [zh1]; rw [stochEagvHalf_def, locComp1, stdBeta_def]
    ext i; fin_cases i <;> simp [α₀, z₀, hnz0] <;> norm_num
  have hzh0_lo : (15416 / 16000 : ℝ) < ‖zh0‖ := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg zh0)
    (by rw [hzh0_eq, lp2_norm_sq]; norm_num)
  have hzh0_hi : ‖zh0‖ < 15417 / 16000 := lt_of_pow_lt_pow_left₀ 2 (by norm_num)
    (by rw [hzh0_eq, lp2_norm_sq]; norm_num)
  have hzh1_hi : ‖zh1‖ < 15426 / 16000 := lt_of_pow_lt_pow_left₀ 2 (by norm_num)
    (by rw [hzh1_eq, lp2_norm_sq]; norm_num)
  have hV0_eq : stochEagvLyapunovProc O 0 α₀ c₀ δ z₀ z₀ idx 0 ω = 400 + 5 / 64 := by
    rw [stochEagvLyapunovProc_def, stochEagvTrajectory_def, stochEagvIter_zero, eagvLyapunov_def,
      eagvA_stdBeta, eagvB_stdBeta, eagvAlpha_zero, eagvC_zero, sub_self, inner_zero_right,
      mul_zero, add_zero, zero_sub, norm_neg, hz0_norm]
    have hG : ‖O.G z₀‖ ^ 2 = 25 / 16 := by
      change ‖locG z₀‖ ^ 2 = 25 / 16; rw [norm_locG, hz0_norm]; norm_num
    rw [hG]; norm_num [α₀, c₀]
  have hvar : ∀ w, oracleVar O w = ‖locNoise w‖ ^ 2 := fun w ↦ by
    rw [oracleVar_def, Fin.sum_univ_two, locComp0, locComp1]
    have hG : O.G w = locG w := rfl
    rw [hG, add_sub_cancel_left, sub_sub_cancel_left, norm_neg]; ring
  have hsum0_le : stochEagvVarError O α₀ c₀ δ z₀ z₀ idx 0 ω ≤ 3 / 10000 := by
    rw [stochEagvVarError_def, stochEagvHalfCondVar_def, stochEagvTrajectory_def,
      stochEagvIter_zero, Fin.sum_univ_two, hvar, hvar, hvar, eagvA_stdBeta, eagvAlpha_zero,
      show stochEagvHalf O.comp α₀ (stdBeta 0) z₀ z₀ 0 = zh0 from rfl,
      show stochEagvHalf O.comp α₀ (stdBeta 0) z₀ z₀ 1 = zh1 from rfl, stdBeta_def]
    have hvz : ‖locNoise z₀‖ ^ 2 = 81 / 6400 := by rw [hnz0, lp2_norm_sq]; norm_num
    have hv0 : ‖locNoise zh0‖ ^ 2 ≤ (3 / 4 * (15417 / 16000 - 17 / 20)) ^ 2 := by
      rw [norm_locNoise, max_eq_right (by linarith)]; nlinarith [norm_nonneg zh0]
    have hv1 : ‖locNoise zh1‖ ^ 2 ≤ (3 / 4 * (15426 / 16000 - 17 / 20)) ^ 2 := by
      have hm1 : max (0 : ℝ) (‖zh1‖ - 17 / 20) ≤ 15426 / 16000 - 17 / 20 :=
        max_le (by norm_num) (by linarith)
      rw [norm_locNoise]; nlinarith [norm_nonneg zh1, le_max_left (0 : ℝ) (‖zh1‖ - 17 / 20)]
    have hR : O.R = 2 := rfl; rw [hR]
    simp only [Nat.cast_zero, zero_add]; norm_num [α₀]; linarith
  set zn := (stochEagvTrajectory O α₀ c₀ δ z₀ z₀ idx 1 ω).1
  set zbn := (stochEagvTrajectory O α₀ c₀ δ z₀ z₀ idx 1 ω).2
  set y2 : ℝ := (3 / 4 : ℝ) * (‖zh0‖ - 17 / 20)
  have hzn_eq : zn = z₀ - α₀ • (locG zh0 + locNoise zh0) := by
    dsimp only [zn]; rw [stochEagvTrajectory_def, stochEagvIter_succ, stochEagvIter_zero, hω_idx]
    dsimp only; rw [stochEagvNext_def, eagvAlpha_zero, sub_self, smul_zero, add_zero]
    exact congrArg (z₀ - α₀ • ·) (locComp0 zh0)
  have hzn_0 : zn 0 = 15387 / 16000 := by
    have hn0 : (locNoise zh0) 0 = 0 := rfl
    rw [hzn_eq, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.add_apply,
      almostBilinearOp_apply_zero, hn0, hzh0_eq]; norm_num [z₀, α₀]
  have hzn_1_eq : zn 1 = -(1 / 20 : ℝ) * (-(77 / 80) + 3 / 4 * (71 / 1600) + y2) := by
    have hn1 : (locNoise zh0) 1 = y2 := by
      simp [locNoise, y2, max_eq_right (by linarith : 0 ≤ ‖zh0‖ - 17 / 20)]
    rw [hzn_eq, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.add_apply,
      almostBilinearOp_apply_one, hn1, hzh0_eq]; norm_num [z₀, α₀]
  have hzn1_lo : 422 / 10000 < zn 1 := by rw [hzn_1_eq]; dsimp only [y2]; linarith
  have hzn1_hi : zn 1 < 423 / 10000 := by rw [hzn_1_eq]; dsimp only [y2]; linarith
  have hzbn_close : ‖zbn - z₀‖ ≤ 1 / 100000000 := by
    have hγ_le : locGamma 0 ≤ 1 / 200000000 := by
      change stochEagvGamma almostBilinearLocOracle.K_G_bar (eagvB stdBeta) locC shiftedDelta 0 ≤ _
      rw [stochEagvGamma_def, eagvB_stdBeta, locK_G_bar,
        show shiftedDelta 0 = 1 / 1002000 by rw [shiftedDelta, benchmarkDelta_def]; norm_num]
      have hc1 : 399 ≤ locC 1 := locC_ge 1
      have hpos : 0 < locC 1 * (68 / 25) * (1 + 1 / (1 / 1002000)) := by nlinarith
      rw [div_le_iff₀ hpos]; push_cast; nlinarith
    have hzbn_eq : zbn - z₀ = locGamma 0 • O.comp (idx 0 ω).2.2 zn := by
      dsimp only [zbn, zn]; rw [stochEagvTrajectory_def, stochEagvIter_succ, stochEagvIter_zero]
      dsimp only; rw [stochEagvAnchorNext_def, add_sub_cancel_left]; rfl
    have hzn_le : ‖zn‖ ≤ 1 := (locPhase1_invariant idx ω 1 (by omega)).1.trans (by norm_num)
    rw [hzbn_eq, norm_smul, Real.norm_of_nonneg (locGamma_bounds (by omega)).1]
    have hcomp : ‖O.comp (idx 0 ω).2.2 zn‖ ≤ 2 := (norm_locOracle_comp _ zn).trans (by linarith)
    nlinarith [norm_nonneg (O.comp (idx 0 ω).2.2 zn)]
  have hzb_coord : ∀ j : Fin 2, |zbn j - z₀ j| ≤ 1 / 100000000 := fun j ↦ by
    have h1 := PiLp.norm_apply_le (zbn - z₀) j
    rw [PiLp.sub_apply, Real.norm_eq_abs] at h1; exact h1.trans hzbn_close
  have hzb0_lo : 1 - 1 / 100000000 ≤ zbn 0 := by
    have h0 := abs_sub_le_iff.mp (by simpa [z₀] using hzb_coord 0); linarith
  have hzb0_hi : zbn 0 ≤ 1 + 1 / 100000000 := by
    have h0 := abs_sub_le_iff.mp (by simpa [z₀] using hzb_coord 0); linarith
  have hzb1_lo : -(1 / 100000000) ≤ zbn 1 := (abs_le.mp (by simpa [z₀] using hzb_coord 1)).1
  have hzb1_hi : zbn 1 ≤ 1 / 100000000 := (abs_le.mp (by simpa [z₀] using hzb_coord 1)).2
  have hV1_ge : 400 + 5 / 64 + 4 / 10000 < stochEagvLyapunovProc O 0 α₀ c₀ δ z₀ z₀ idx 1 ω := by
    rw [stochEagvLyapunovProc_def]
    exact locV1_gt hzn_0 hzn1_lo hzn1_hi hzb0_lo hzb0_hi hzb1_lo hzb1_hi
  linarith

end Counterexamples
end Papers.arxiv_2506_07290
end
