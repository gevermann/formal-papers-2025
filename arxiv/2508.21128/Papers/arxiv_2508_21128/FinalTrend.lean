module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiyin Zhang, Florian Pein, Idris A. Eckley,
   "Detection of collective and point anomalies in the presence of trend and seasonality",
   arXiv:2508.21128 (v1), https://arxiv.org/abs/2508.21128. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_21128.Model
public import Papers.arxiv_2508_21128.VarianceAndDiff
public import Papers.arxiv_2508_21128.SamplingAndDeterminant
public import Papers.arxiv_2508_21128.NoiseAndMissCp
public import Papers.arxiv_2508_21128.MatrixAndTrendSingle
public import Papers.arxiv_2508_21128.CostAndFinalTrend

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Positivity

/-!
# Final Anomaly Localization and Polynomial Trend Estimation (`Propositions 2–3`)

This module formalizes the penalized CAPA localization guarantee (`Proposition 3`) and final
`O(σ₀² log n)` trend estimation bound
(`Proposition 2`) of Zhang, Pein, and Eckley
(`arXiv:2508.21128v1`, Section 8.3) under standard Lean axioms, covering both direct series on
`Fin n` (`Setting 1(a)`) and lag-`D` differenced series on `Fin (n - D)` (`Setting 1(b)`).

Uses repaired `capaCost` (`sigmaHat ^ 2`) and `SegmentLengthTrendAssump` (`μ k ^ 2`) per
`## Formalization Notes` in `README.md`.
-/

public section

namespace Papers.arxiv_2508_21128

open Filter MeasureTheory Polynomial ProbabilityTheory Real
open scoped BigOperators ENNReal Matrix NNReal Topology

/-! ### Deterministic Localization and Final Trend Estimation -/

section DeterministicLocalizationAndTrend

/-- Deterministic localization of the selected collective anomaly partition inside
`goodAnomalySet A κ` via penalized CAPA selection over `B_grid × D_grid × Fin J`. -/
theorem proposition_withinSetB_det {m n d_max J : ℕ} [NeZero J] (hn : 0 < n)
    (B_grid D_grid : Finset ℕ) (hB : B_grid.Nonempty) (hD : D_grid.Nonempty)
    (U_choice : (B : ℕ) → (d : ℕ) → Fin J → Finset (Fin m))
    (X_deg : (d : ℕ) → Matrix (Fin m) (Fin (d + 1)) ℝ)
    {κ_col : Type*} [Fintype κ_col] (X_max : Matrix (Fin m) κ_col ℝ)
    (hX_const : ∀ (S : Finset (Fin m)) (c : ℝ), WithLp.toLp 2 (fun _ : S ↦ c) ∈ colSpan X_max S)
    (hX_poly : ∀ (S : Finset (Fin m)) (β : Fin (d_max + 1) → ℝ),
      WithLp.toLp 2 (fun l : S ↦
        ∑ j : Fin (d_max + 1), β j * ((l.1.1 + 1 : ℝ) / (n : ℝ)) ^ (j.1 : ℕ)) ∈ colSpan X_max S)
    (hX_to_poly : ∀ β : κ_col → ℝ, ∃ γ : Fin (d_max + 1) → ℝ, ∀ l : Fin m,
      (X_max *ᵥ β) l = ∑ j : Fin (d_max + 1), γ j * ((l.1 + 1 : ℝ) / (n : ℝ)) ^ (j.1 : ℕ))
    (hX_deg_poly : ∀ d ∈ D_grid, ∀ β : Fin (d + 1) → ℝ, ∃ γ : Fin (d_max + 1) → ℝ, ∀ l : Fin m,
      (X_deg d *ᵥ β) l = ∑ j : Fin (d_max + 1), γ j * ((l.1 + 1 : ℝ) / (n : ℝ)) ^ (j.1 : ℕ))
    {A : AnomalyPartition m} {μ : Fin A.K → ℝ} {T W e Y : Fin m → ℝ}
    {σ₀ sigmaHat C₁ C₄ C₅ C₆ C₁₃ C₁₄ lamColl δ : ℝ}
    (hσ₀ : 0 < σ₀) (hC₄_pos : 0 < C₄) (hC₅_ge : C₄ ≤ C₅)
    (hσ_lo : C₄ * σ₀ ≤ sigmaHat) (hσ_hi : sigmaHat ≤ C₅ * σ₀)
    (hC₁₃ : 0 ≤ C₁₃) (hC₁₄ : 0 ≤ C₁₄) (hC₆ : 0 ≤ C₆) (hlam : 0 < lamColl) (hδ : 0 < δ)
    (hC₁ : (lamColl * C₅ ^ 2 + 2) / missCpConst d_max ≤ C₁) (hlog1 : 1 ≤ Real.log n)
    {B₀ q₀ : ℕ} {j₀ : Fin J} (hB₀ : B₀ ∈ B_grid) (hq₀ : q₀ ∈ D_grid)
    (hlogδ : diffCostsLogDeltaThresh A.K q₀ C₁₃ C₁₄ C₄ C₅ C₆ lamColl σ₀ ≤ (Real.log n) ^ δ)
    (hY : ∀ l : Fin m, Y l = A.signal μ l + T l + W l + e l)
    (hT_poly : ∃ β : Fin (d_max + 1) → ℝ, ∀ l : Fin m,
      T l = ∑ j : Fin (d_max + 1), β j * ((l.1 + 1 : ℝ) / (n : ℝ)) ^ (j.1 : ℕ))
    (hTtilde_err : ∑ l : Fin m,
      (l2TrendEstimate (X_deg q₀) (U_choice B₀ q₀ j₀) Y l - T l) ^ 2 ≤
        C₁₄ * σ₀ ^ 2 * Real.log n)
    (hW_sum : ∑ l : Fin m, W l ^ 2 ≤ C₆ * σ₀ ^ 2 * Real.log n)
    (hnoise : ∀ S, (∃ a b, S = segSet m a b) →
      noiseProjQuad X_max S e ≤ C₁₃ * σ₀ ^ 2 * Real.log n)
    (hμ_ne : ∀ j : Fin A.K, μ j ≠ 0)
    (hκ_gaps : ∀ j : Fin A.K,
      let κ_j := kappaBoundNat C₁ σ₀ (μ j) δ n d_max
      3 * κ_j ≤ A.stop j - A.start j ∧
        3 * κ_j ≤ A.gapStop j.1 - A.gapStart j.1 ∧
        3 * κ_j ≤ A.gapStop (j.1 + 1) - A.gapStart (j.1 + 1)) :
    (selectTrendAndAnomalies B_grid D_grid hB hD U_choice X_deg Y lamColl δ sigmaHat n).2.1 ∈
      goodAnomalySet A (fun j ↦ kappaBound C₁ σ₀ (μ j) δ n d_max) := by
  let res := selectTrendAndAnomalies B_grid D_grid hB hD U_choice X_deg Y lamColl δ sigmaHat n
  let T_cand := l2TrendEstimate (X_deg q₀) (U_choice B₀ q₀ j₀) Y
  have hσ_nn : 0 ≤ sigmaHat := (mul_nonneg hC₄_pos.le hσ₀.le).trans hσ_lo
  have hsel := selectTrendAndAnomalies_fst_le B_grid D_grid hB hD U_choice X_deg Y
    lamColl δ sigmaHat n hσ_nn hn hB₀ hq₀ j₀
  have hmin := capaMinimizer_le (Y - T_cand) lamColl δ sigmaHat n A μ
  have hcost_le : capaCost (Y - res.1) res.2.1 res.2.2 lamColl δ sigmaHat n ≤
      capaCost (Y - T_cand) A μ lamColl δ sigmaHat n + (q₀ : ℝ) * sigmaHat * Real.log n := by
    dsimp only [res, T_cand] at hsel hmin ⊢; rw [trendSelectObj_def] at hsel
    linarith only [hsel, hmin]
  obtain ⟨B_hat, _, d_hat, hd_hat, j_hat, hres1⟩ :=
    selectTrendAndAnomalies_fst_mem B_grid D_grid hB hD U_choice X_deg Y lamColl δ sigmaHat n
  have hThat_poly : ∃ γ : Fin (d_max + 1) → ℝ, ∀ l : Fin m,
      res.1 l = ∑ j : Fin (d_max + 1), γ j * ((l.1 + 1 : ℝ) / (n : ℝ)) ^ (j.1 : ℕ) := by
    dsimp only [res]; rw [hres1, l2TrendEstimate_def]; exact hX_deg_poly d_hat hd_hat _
  have hTcand_poly : ∃ γ : Fin (d_max + 1) → ℝ, ∀ l : Fin m,
      T_cand l = ∑ j : Fin (d_max + 1), γ j * ((l.1 + 1 : ℝ) / (n : ℝ)) ^ (j.1 : ℕ) := by
    dsimp only [T_cand]; rw [l2TrendEstimate_def]; exact hX_deg_poly q₀ hq₀ _
  by_contra hnotB
  have hgt := lemma_differenceCosts hn X_max hX_const hX_poly hX_to_poly hσ₀ hC₄_pos hC₅_ge
    hσ_lo hσ_hi hC₁₃ hC₁₄ hC₆ hlam hδ hC₁ hlog1 hlogδ hY hT_poly hThat_poly hTcand_poly
    hTtilde_err hW_sum hnoise hμ_ne hκ_gaps res.2.2 hnotB
  linarith only [hcost_le, hgt]

/-- Explicit closed-form `O(σ₀² log n)` error constant for the selected polynomial trend. -/
noncomputable def finalTrendConst (K_bound q_pen d_max : ℕ) (C₁₃ C₁₄ C₅ C₆ σ₀ : ℝ) : ℝ :=
  let c_lin := Real.sqrt ((4 * (K_bound : ℝ) + 1) * C₁₃) + Real.sqrt C₆
  let c_rhs := 2 * Real.sqrt (C₁₃ * C₁₄) + 2 * Real.sqrt (C₆ * C₁₄) + C₁₄ +
    (q_pen : ℝ) * C₅ / σ₀
  let c_tot := 4 * c_lin ^ 2 + 2 * c_rhs
  let c_lag := ((d_max : ℝ) + 1) ^ 2 *
    (24 * ((K_bound : ℝ) + 1) * ((d_max : ℝ) + 1)) ^ (2 * d_max + 1)
  c_lag * c_tot

lemma finalTrendConst_def (K_bound q_pen d_max : ℕ) (C₁₃ C₁₄ C₅ C₆ σ₀ : ℝ) :
    finalTrendConst K_bound q_pen d_max C₁₃ C₁₄ C₅ C₆ σ₀ =
      let c_lin := Real.sqrt ((4 * (K_bound : ℝ) + 1) * C₁₃) + Real.sqrt C₆
      let c_rhs := 2 * Real.sqrt (C₁₃ * C₁₄) + 2 * Real.sqrt (C₆ * C₁₄) + C₁₄ +
        (q_pen : ℝ) * C₅ / σ₀
      let c_tot := 4 * c_lin ^ 2 + 2 * c_rhs
      let c_lag := ((d_max : ℝ) + 1) ^ 2 *
        (24 * ((K_bound : ℝ) + 1) * ((d_max : ℝ) + 1)) ^ (2 * d_max + 1)
      c_lag * c_tot := by rfl

lemma finalTrendConst_mono_K {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) (q_pen d_max : ℕ)
    {C₁₃ C₁₄ C₅ C₆ σ₀ : ℝ} (hC₁₃ : 0 ≤ C₁₃) (hC₁₄ : 0 ≤ C₁₄) (hC₅ : 0 ≤ C₅) (_hC₆ : 0 ≤ C₆)
    (hσ₀ : 0 < σ₀) :
    finalTrendConst K₁ q_pen d_max C₁₃ C₁₄ C₅ C₆ σ₀ ≤
      finalTrendConst K₂ q_pen d_max C₁₃ C₁₄ C₅ C₆ σ₀ := by
  rw [finalTrendConst_def, finalTrendConst_def]; dsimp only
  have hK_r : (K₁ : ℝ) ≤ (K₂ : ℝ) := Nat.cast_le.mpr hK
  have hsq_le : Real.sqrt ((4 * (K₁ : ℝ) + 1) * C₁₃) ≤
      Real.sqrt ((4 * (K₂ : ℝ) + 1) * C₁₃) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by linarith) hC₁₃)
  have hlin_le : (Real.sqrt ((4 * (K₁ : ℝ) + 1) * C₁₃) + Real.sqrt C₆) ^ 2 ≤
      (Real.sqrt ((4 * (K₂ : ℝ) + 1) * C₁₃) + Real.sqrt C₆) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have htot1_nn : 0 ≤ 4 * (Real.sqrt ((4 * (K₁ : ℝ) + 1) * C₁₃) + Real.sqrt C₆) ^ 2 +
      2 * (2 * Real.sqrt (C₁₃ * C₁₄) + 2 * Real.sqrt (C₆ * C₁₄) + C₁₄ +
        (q_pen : ℝ) * C₅ / σ₀) := by positivity
  have hbase_le : 24 * ((K₁ : ℝ) + 1) * ((d_max : ℝ) + 1) ≤
      24 * ((K₂ : ℝ) + 1) * ((d_max : ℝ) + 1) := by nlinarith
  have hpow_le : (24 * ((K₁ : ℝ) + 1) * ((d_max : ℝ) + 1)) ^ (2 * d_max + 1) ≤
      (24 * ((K₂ : ℝ) + 1) * ((d_max : ℝ) + 1)) ^ (2 * d_max + 1) :=
    pow_le_pow_left₀ (by positivity) hbase_le _
  have hlag_le : ((d_max : ℝ) + 1) ^ 2 *
        (24 * ((K₁ : ℝ) + 1) * ((d_max : ℝ) + 1)) ^ (2 * d_max + 1) ≤
      ((d_max : ℝ) + 1) ^ 2 *
        (24 * ((K₂ : ℝ) + 1) * ((d_max : ℝ) + 1)) ^ (2 * d_max + 1) :=
    mul_le_mul_of_nonneg_left hpow_le (by positivity)
  exact mul_le_mul hlag_le (by linarith) htot1_nn (by positivity)

private lemma natDegree_poly_of_coeff {d_max : ℕ} (γ : Fin (d_max + 1) → ℝ) :
    let P : ℝ[X] := ∑ j : Fin (d_max + 1), Polynomial.C (γ j) * Polynomial.X ^ (j.1 : ℕ)
    P.natDegree ≤ d_max ∧ ∀ x : ℝ, P.eval x = ∑ j : Fin (d_max + 1), γ j * x ^ (j.1 : ℕ) := by
  intro P
  refine ⟨(Polynomial.natDegree_sum_le _ _).trans
    (Finset.sup_le fun j _ ↦ (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
      (Nat.le_of_lt_succ j.2)),
    fun x ↦ by dsimp [P]; rw [← Polynomial.coe_evalRingHom, map_sum]; simp⟩

private lemma sum_segSet_nat_eq_Ico' {m a b : ℕ} (hbm : b ≤ m) (g : ℕ → ℝ) :
    (∑ l ∈ segSet m a b, g l.1) = ∑ l ∈ Finset.Ico a b, g l :=
  Finset.sum_bij (fun l _ ↦ l.1) (fun l hl ↦ Finset.mem_Ico.mpr ((mem_segSet m a b l).mp hl))
    (fun _ _ _ _ h ↦ Fin.ext h) (fun x hx ↦ ⟨⟨x, lt_of_lt_of_le (Finset.mem_Ico.mp hx).2 hbm⟩,
      (mem_segSet _ _ _ _).mpr (Finset.mem_Ico.mp hx), rfl⟩) (fun _ _ ↦ rfl)

private lemma not_mem_of_outside {m a b : ℕ} (B : AnomalyPartition m)
    (hout : ∀ u : Fin B.K, B.stop u ≤ a ∨ b ≤ B.start u) :
    ∀ l ∈ segSet m a b, ¬ B.mem l := fun l hl hm ↦ by
  rw [mem_segSet] at hl; obtain ⟨u, hu1, hu2⟩ := (B.mem_def l).mp hm
  rcases hout u with h | h <;> omega

private lemma start_mono_of_le {m : ℕ} (B : AnomalyPartition m) {u v : Fin B.K} (huv : u.1 ≤ v.1) :
    B.start u ≤ B.start v := by
  rcases eq_or_lt_of_le huv with heq | hlt
  · exact le_of_eq (congrArg B.start (Fin.ext heq))
  · exact (B.lt_of u).le.trans (B.start_lt_stop_of_lt (Fin.mk_lt_mk.mpr hlt))

private lemma stop_mono_of_le {m : ℕ} (B : AnomalyPartition m) {u v : Fin B.K} (huv : u.1 ≤ v.1) :
    B.stop u ≤ B.stop v := by
  rcases eq_or_lt_of_le huv with heq | hlt
  · exact le_of_eq (congrArg B.stop (Fin.ext heq))
  · exact (B.start_lt_stop_of_lt (Fin.mk_lt_mk.mpr hlt)).trans (B.lt_of v).le

private lemma segSet_const_sq_sum {m a b : ℕ} (hbm : b ≤ m) {f : Fin m → ℝ} {c : ℝ}
    (hf : ∀ l ∈ segSet m a b, f l = c) :
    ∑ l ∈ segSet m a b, f l ^ 2 = ((b - a : ℕ) : ℝ) * c ^ 2 := by
  rw [Finset.sum_congr rfl fun l hl ↦ by rw [hf l hl],
    sum_segSet_nat_eq_Ico' hbm (fun _ ↦ c ^ 2), Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]

private lemma sum_mul_le_sqrt_prod {ι : Type*} (s : Finset ι) (u v : ι → ℝ) {A B SL : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hSL : 0 ≤ SL)
    (hu : ∑ l ∈ s, u l ^ 2 ≤ A * SL) (hv : ∑ l ∈ s, v l ^ 2 ≤ B * SL) :
    ∑ l ∈ s, u l * v l ≤ Real.sqrt (A * B) * SL := by
  have hsq : (∑ l ∈ s, u l * v l) ^ 2 ≤ (Real.sqrt (A * B) * SL) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hA hB)]
    exact (Finset.sum_mul_sq_le_sq_mul_sq s u v).trans
      ((mul_le_mul hu hv (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)).trans_eq
        (by ring))
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

private lemma abs_sum_mul_le_sqrt_sum {ι : Type*} (s : Finset ι) (u v : ι → ℝ) {A SL Q : ℝ}
    (hA : 0 ≤ A) (hSL : 0 ≤ SL) (hQ : 0 ≤ Q)
    (hu : ∑ l ∈ s, u l ^ 2 ≤ A * SL) (hv : ∑ l ∈ s, v l ^ 2 ≤ Q) :
    |∑ l ∈ s, u l * v l| ≤ Real.sqrt A * Real.sqrt SL * Real.sqrt Q := by
  have hsq : (∑ l ∈ s, u l * v l) ^ 2 ≤ (Real.sqrt A * Real.sqrt SL * Real.sqrt Q) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hSL, Real.sq_sqrt hQ]
    exact (Finset.sum_mul_sq_le_sq_mul_sq s u v).trans
      (mul_le_mul hu hv (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (by positivity))

private lemma sq_sum_le_double {m : ℕ} (S : Finset (Fin m)) (a b : Fin m → ℝ) :
    ∑ l ∈ S, a l ^ 2 ≤ 2 * (∑ l ∈ S, (a l - b l) ^ 2) + 2 * (∑ l ∈ S, b l ^ 2) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun l _ ↦ by nlinarith [sq_nonneg (a l - 2 * b l)]

private lemma eval_finset_sum_poly {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (x : ℝ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma poly_sum_sq_le_of_clean_seg {m n d u v K : ℕ} (hn : 0 < n)
    {p : ℝ[X]} (hp : p.natDegree ≤ d) (huv : u ≤ v) (hvm : v ≤ m)
    (hm_gap : m ≤ 6 * (K + 1) * (v - u)) (hm_big : 12 * (K + 1) * (d + 1) ≤ m)
    {Q_tot : ℝ} (hQ_nn : 0 ≤ Q_tot)
    (hseg : ∑ l ∈ segSet m u v, (p.eval (((l.1 + 1 : ℕ) : ℝ) / (n : ℝ))) ^ 2 ≤ Q_tot) :
    ∑ l : Fin m, (p.eval (((l.1 + 1 : ℕ) : ℝ) / (n : ℝ))) ^ 2 ≤
      ((d : ℝ) + 1) ^ 2 * (24 * ((K : ℝ) + 1) * ((d : ℝ) + 1)) ^ (2 * d + 1) * Q_tot := by
  have hvu_ge : 2 * (d + 1) ≤ v - u := by nlinarith
  let s : ℕ := (v - u) / (2 * (d + 1))
  have hs_pos : 0 < s := Nat.div_pos hvu_ge (by positivity)
  have hs_pos_r : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hvu_lt : v - u < 2 * (d + 1) * (s + 1) :=
    Nat.lt_mul_div_succ (v - u) (by positivity : 0 < 2 * (d + 1))
  have hm_le_s : m ≤ 24 * (K + 1) * (d + 1) * s := by
    have h1 : s + 1 ≤ 2 * s := by omega
    have h2 : v - u ≤ 4 * (d + 1) * s := by nlinarith
    nlinarith
  have hm_div_s : (m : ℝ) / (s : ℝ) ≤ 24 * ((K : ℝ) + 1) * ((d : ℝ) + 1) := by
    rw [div_le_iff₀ hs_pos_r]
    exact_mod_cast (by simpa [mul_assoc, mul_comm, mul_left_comm] using hm_le_s :
      m ≤ 24 * (K + 1) * (d + 1) * s)
  let f : Fin m → ℝ := fun l ↦ (p.eval (((l.1 + 1 : ℕ) : ℝ) / (n : ℝ))) ^ 2
  let blk : Fin (d + 1) → Finset (Fin m) := fun j ↦
    segSet m (u + 2 * j.1 * s) (u + (2 * j.1 + 1) * s)
  have hblk_sub : ∀ j : Fin (d + 1), blk j ⊆ segSet m u v := fun j ↦ by
    have htop : u + (2 * j.1 + 1) * s ≤ v := by
      have hj : 2 * j.1 + 1 ≤ 2 * (d + 1) := by omega
      have hmul : (2 * j.1 + 1) * s ≤ v - u :=
        (Nat.mul_le_mul_right s hj).trans (by rw [mul_comm]; exact Nat.div_mul_le_self (v - u) _)
      omega
    exact segSet_subset_segSet (Nat.le_add_right u _) htop
  have hblk_card : ∀ j : Fin (d + 1), (blk j).card = s := fun j ↦ by
    have htop : u + (2 * j.1 + 1) * s ≤ m := by
      have hj : 2 * j.1 + 1 ≤ 2 * (d + 1) := by omega
      have hmul : (2 * j.1 + 1) * s ≤ v - u :=
        (Nat.mul_le_mul_right s hj).trans (by rw [mul_comm]; exact Nat.div_mul_le_self (v - u) _)
      omega
    have hbij : (blk j).card = (Finset.Ico (u + 2 * j.1 * s) (u + (2 * j.1 + 1) * s)).card :=
      Finset.card_bij (fun l _ ↦ l.1)
        (fun l hl ↦ Finset.mem_Ico.mpr ((mem_segSet _ _ _ l).mp hl))
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun x hx ↦ ⟨⟨x, lt_of_lt_of_le (Finset.mem_Ico.mp hx).2 htop⟩,
          (mem_segSet _ _ _ _).mpr (Finset.mem_Ico.mp hx), rfl⟩)
    rw [hbij, Nat.card_Ico,
      show u + (2 * j.1 + 1) * s = (u + 2 * j.1 * s) + s by ring, Nat.add_sub_cancel_left]
  have hpick : ∀ j : Fin (d + 1), ∃ lj ∈ blk j, ∀ l ∈ blk j, f lj ≤ f l := fun j ↦
    Finset.exists_min_image (blk j) f (Finset.card_pos.mp (by rw [hblk_card j]; exact hs_pos))
  choose idx hidx_mem hidx_min using hpick
  have hidx_val : ∀ j : Fin (d + 1), f (idx j) ≤ Q_tot / (s : ℝ) := fun j ↦ by
    have hsum_blk : (s : ℝ) * f (idx j) ≤ ∑ l ∈ blk j, f l := by
      calc (s : ℝ) * f (idx j) = ∑ _l ∈ blk j, f (idx j) := by
            rw [Finset.sum_const, hblk_card j, nsmul_eq_mul]
        _ ≤ ∑ l ∈ blk j, f l := Finset.sum_le_sum fun l hl ↦ hidx_min j l hl
    have hle_seg : ∑ l ∈ blk j, f l ≤ Q_tot :=
      (Finset.sum_le_sum_of_subset_of_nonneg (hblk_sub j) fun _ _ _ ↦ sq_nonneg _).trans hseg
    rw [le_div_iff₀' hs_pos_r]; linarith only [hsum_blk, hle_seg]
  let x : Fin (d + 1) → ℝ := fun j ↦ (((idx j).1 + 1 : ℕ) : ℝ) / (n : ℝ)
  have hx_sep : ∀ j k : Fin (d + 1), j ≠ k → (s : ℝ) / (n : ℝ) ≤ |x j - x k| := fun j k hjk ↦ by
    have hj := (mem_segSet _ _ _ (idx j)).mp (hidx_mem j)
    have hk := (mem_segSet _ _ _ (idx k)).mp (hidx_mem k)
    have hnat : s ≤ (idx j).1 - (idx k).1 ∨ s ≤ (idx k).1 - (idx j).1 := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hlt | hlt
      · right
        have hstep : (2 * j.1 + 1) * s + s ≤ 2 * k.1 * s := by
          have : 2 * j.1 + 2 ≤ 2 * k.1 := by omega
          calc (2 * j.1 + 1) * s + s = (2 * j.1 + 2) * s := by ring
            _ ≤ 2 * k.1 * s := Nat.mul_le_mul_right s this
        omega
      · left
        have hstep : (2 * k.1 + 1) * s + s ≤ 2 * j.1 * s := by
          have : 2 * k.1 + 2 ≤ 2 * j.1 := by omega
          calc (2 * k.1 + 1) * s + s = (2 * k.1 + 2) * s := by ring
            _ ≤ 2 * j.1 * s := Nat.mul_le_mul_right s this
        omega
    have hdiff : x j - x k = (((idx j).1 : ℝ) - ((idx k).1 : ℝ)) / (n : ℝ) := by
      dsimp only [x]; push_cast; ring
    rw [hdiff, abs_div, abs_of_pos hn_pos_r]
    refine div_le_div_of_nonneg_right ?_ hn_pos_r.le
    rcases hnat with h | h
    · have h1 : (idx k).1 + s ≤ (idx j).1 := by omega
      have h1R : ((idx k).1 : ℝ) + (s : ℝ) ≤ ((idx j).1 : ℝ) := by exact_mod_cast h1
      exact (by linarith only [h1R] : (s : ℝ) ≤ ((idx j).1 : ℝ) - ((idx k).1 : ℝ)).trans
        (le_abs_self _)
    · have h1 : (idx j).1 + s ≤ (idx k).1 := by omega
      have h1R : ((idx j).1 : ℝ) + (s : ℝ) ≤ ((idx k).1 : ℝ) := by exact_mod_cast h1
      rw [abs_sub_comm]
      exact (by linarith only [h1R] : (s : ℝ) ≤ ((idx k).1 : ℝ) - ((idx j).1 : ℝ)).trans
        (le_abs_self _)
  have hx_inj : Function.Injective x := fun j k hjk ↦ by
    by_contra hne
    have hpos : (0 : ℝ) < (s : ℝ) / (n : ℝ) := div_pos hs_pos_r hn_pos_r
    have hsep := hx_sep j k hne
    rw [hjk, sub_self, abs_zero] at hsep
    linarith only [hpos, hsep]
  let L : Fin (d + 1) → ℝ[X] := fun k ↦
    ∏ j ∈ Finset.univ.erase k, Polynomial.C ((x k - x j)⁻¹) * (Polynomial.X - Polynomial.C (x j))
  have hL_deg : ∀ k : Fin (d + 1), (L k).natDegree ≤ d := fun k ↦ by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    have h1 : ∀ j ∈ Finset.univ.erase k,
        (Polynomial.C ((x k - x j)⁻¹) * (Polynomial.X - Polynomial.C (x j))).natDegree ≤ 1 :=
      fun j _ ↦ Polynomial.natDegree_mul_le.trans (by
        rw [Polynomial.natDegree_C, zero_add]
        exact (Polynomial.natDegree_sub_le _ _).trans (by simp [Polynomial.natDegree_X]))
    exact (Finset.sum_le_sum h1).trans_eq (by
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]; simp)
  have hp_lag : p = ∑ k : Fin (d + 1), Polynomial.C (p.eval (x k)) * L k := by
    let q : ℝ[X] := ∑ k : Fin (d + 1), Polynomial.C (p.eval (x k)) * L k
    have hq_deg : q.natDegree ≤ d :=
      (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun k _ ↦
        Polynomial.natDegree_mul_le.trans (by
          rw [Polynomial.natDegree_C, zero_add]; exact hL_deg k))
    have hdiff_deg : (p - q).natDegree < Fintype.card (Fin (d + 1)) := by
      rw [Fintype.card_fin]
      exact lt_of_le_of_lt ((Polynomial.natDegree_sub_le p q).trans (max_le hp hq_deg))
        (Nat.lt_succ_self d)
    have hev : ∀ i : Fin (d + 1), (p - q).eval (x i) = 0 := fun i ↦ by
      rw [Polynomial.eval_sub, sub_eq_zero]
      dsimp only [q]; rw [eval_finset_sum_poly, Finset.sum_eq_single i]
      · rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
        have h1 : ∏ j ∈ Finset.univ.erase i,
            (Polynomial.C ((x i - x j)⁻¹) * (Polynomial.X - Polynomial.C (x j))).eval (x i) = 1 :=
          Finset.prod_eq_one fun j hj ↦ by
            have hne : x i - x j ≠ 0 := sub_ne_zero.mpr (hx_inj.ne (Finset.ne_of_mem_erase hj).symm)
            simp [hne]
        rw [h1, mul_one]
      · intro k _ hki
        rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
        have h0 : ∏ j ∈ Finset.univ.erase k,
            (Polynomial.C ((x k - x j)⁻¹) * (Polynomial.X - Polynomial.C (x j))).eval (x i) = 0 :=
          Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hki.symm, Finset.mem_univ i⟩) (by simp)
        rw [h0, mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    exact sub_eq_zero.mp
      (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (p - q) hx_inj hev hdiff_deg)
  have hpt : ∀ l : Fin m, f l ≤
      ((d : ℝ) + 1) ^ 2 * ((m : ℝ) / (s : ℝ)) ^ (2 * d) * (Q_tot / (s : ℝ)) := fun l ↦ by
    let z : ℝ := ((l.1 + 1 : ℕ) : ℝ) / (n : ℝ)
    have hL_bd : ∀ k : Fin (d + 1), |(L k).eval z| ≤ ((m : ℝ) / (s : ℝ)) ^ d := fun k ↦ by
      rw [Polynomial.eval_prod, Finset.abs_prod]
      have hterm : ∀ j ∈ Finset.univ.erase k,
          |(Polynomial.C ((x k - x j)⁻¹) * (Polynomial.X - Polynomial.C (x j))).eval z| ≤
            (m : ℝ) / (s : ℝ) := fun j hj ↦ by
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
          abs_mul, abs_inv]
        rw [inv_mul_eq_div]
        have hsep : (s : ℝ) / (n : ℝ) ≤ |x k - x j| :=
          hx_sep k j (Finset.ne_of_mem_erase hj).symm
        have hnum : |z - x j| ≤ (m : ℝ) / (n : ℝ) := by
          have hd : z - x j = (((l.1 : ℝ) - ((idx j).1 : ℝ))) / (n : ℝ) := by
            dsimp only [z, x]; push_cast; ring
          rw [hd, abs_div, abs_of_pos hn_pos_r]
          refine div_le_div_of_nonneg_right ?_ hn_pos_r.le
          have hl_lt : (l.1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast l.2.le
          have hj_lt : ((idx j).1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (idx j).2.le
          have hl_nn : (0 : ℝ) ≤ (l.1 : ℝ) := Nat.cast_nonneg _
          have hj_nn : (0 : ℝ) ≤ ((idx j).1 : ℝ) := Nat.cast_nonneg _
          rw [abs_le]; constructor <;> linarith
        have hpos_sep : 0 < (s : ℝ) / (n : ℝ) := div_pos hs_pos_r hn_pos_r
        have hpos_den : 0 < |x k - x j| := hpos_sep.trans_le hsep
        rw [div_le_div_iff₀ hpos_den hs_pos_r]
        have h1 := mul_le_mul hnum hsep hpos_sep.le (by positivity)
        have h2 : (m : ℝ) / (n : ℝ) * ((s : ℝ) / (n : ℝ)) =
            (m : ℝ) * (s : ℝ) / ((n : ℝ) ^ 2) := by ring
        have h3 : (s : ℝ) / (n : ℝ) * |z - x j| ≤ (m : ℝ) / (n : ℝ) * |x k - x j| := by
          calc (s : ℝ) / (n : ℝ) * |z - x j| ≤ |x k - x j| * ((m : ℝ) / (n : ℝ)) :=
                mul_le_mul hsep hnum (abs_nonneg _) hpos_den.le
            _ = (m : ℝ) / (n : ℝ) * |x k - x j| := mul_comm _ _
        have h4 := mul_le_mul_of_nonneg_left h3 hn_pos_r.le
        field_simp [hn_pos_r.ne'] at h4
        linarith only [h4]
      exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) hterm).trans_eq (by
        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]
        simp)
    have heval_z : |p.eval z| ≤ ∑ k : Fin (d + 1), |p.eval (x k)| * ((m : ℝ) / (s : ℝ)) ^ d := by
      conv_lhs => rw [hp_lag]
      rw [eval_finset_sum_poly]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [Polynomial.eval_mul, Polynomial.eval_C, abs_mul]
      exact mul_le_mul_of_nonneg_left (hL_bd k) (abs_nonneg _)
    have hcs : (∑ k : Fin (d + 1), |p.eval (x k)|) ^ 2 ≤
        ((d : ℝ) + 1) * ∑ k : Fin (d + 1), f (idx k) := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (d + 1)))
        (fun _ ↦ (1 : ℝ)) (fun k ↦ |p.eval (x k)|)
      simpa [f, x, sq_abs, Finset.sum_const, Fintype.card_fin] using h1
    have hsum_f : ∑ k : Fin (d + 1), f (idx k) ≤ ((d : ℝ) + 1) * (Q_tot / (s : ℝ)) :=
      (Finset.sum_le_sum fun k _ ↦ hidx_val k).trans_eq (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring)
    have hpow2 : (((m : ℝ) / (s : ℝ)) ^ d) ^ 2 = ((m : ℝ) / (s : ℝ)) ^ (2 * d) := by
      rw [← pow_mul, mul_comm]
    change (p.eval z) ^ 2 ≤ _
    rw [← sq_abs (p.eval z)]
    have hsq1 := pow_le_pow_left₀ (abs_nonneg _) heval_z 2
    rw [← Finset.sum_mul, mul_pow, hpow2] at hsq1
    calc |p.eval z| ^ 2 ≤ (∑ k : Fin (d + 1), |p.eval (x k)|) ^ 2 *
          ((m : ℝ) / (s : ℝ)) ^ (2 * d) := hsq1
      _ ≤ (((d : ℝ) + 1) * (((d : ℝ) + 1) * (Q_tot / (s : ℝ)))) *
          ((m : ℝ) / (s : ℝ)) ^ (2 * d) :=
        mul_le_mul_of_nonneg_right (hcs.trans (mul_le_mul_of_nonneg_left hsum_f (by positivity)))
          (by positivity)
      _ = ((d : ℝ) + 1) ^ 2 * ((m : ℝ) / (s : ℝ)) ^ (2 * d) * (Q_tot / (s : ℝ)) := by ring
  calc ∑ l : Fin m, f l
      ≤ ∑ _l : Fin m, ((d : ℝ) + 1) ^ 2 * ((m : ℝ) / (s : ℝ)) ^ (2 * d) * (Q_tot / (s : ℝ)) :=
        Finset.sum_le_sum fun l _ ↦ hpt l
    _ = ((d : ℝ) + 1) ^ 2 * ((m : ℝ) / (s : ℝ)) ^ (2 * d + 1) * Q_tot := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          pow_succ ((m : ℝ) / (s : ℝ))]
        field_simp [hs_pos_r.ne']
    _ ≤ ((d : ℝ) + 1) ^ 2 * (24 * ((K : ℝ) + 1) * ((d : ℝ) + 1)) ^ (2 * d + 1) * Q_tot := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hQ_nn
        exact pow_le_pow_left₀ (by positivity) hm_div_s _

/-- Constructive deterministic `O(σ₀² log n)` estimation bound for any candidate polynomial trend
`T_hat` whose CAPA partition `Ahat` lies in `goodAnomalySet A κ` and achieves penalized CAPA cost
at most `capaCost (Y - T_tilde) A μ + q_pen * sigmaHat * log n`. -/
theorem proposition_goodFinalTrendEstimate_det {m n d_max q_pen : ℕ} (hn : 0 < n)
    {κ_col : Type*} (X_max : Matrix (Fin m) κ_col ℝ)
    (hX_const : ∀ (S : Finset (Fin m)) (c : ℝ), WithLp.toLp 2 (fun _ : S ↦ c) ∈ colSpan X_max S)
    (hX_poly : ∀ (S : Finset (Fin m)) (β : Fin (d_max + 1) → ℝ),
      WithLp.toLp 2 (fun l : S ↦
        ∑ j : Fin (d_max + 1), β j * ((l.1.1 + 1 : ℝ) / (n : ℝ)) ^ (j.1 : ℕ)) ∈ colSpan X_max S)
    {A Ahat : AnomalyPartition m} {μ : Fin A.K → ℝ} {μhat : Fin Ahat.K → ℝ}
    {T T_hat T_tilde W e Y : Fin m → ℝ}
    {σ₀ sigmaHat C₁ C₅ C₆ C₁₃ C₁₄ lamColl δ : ℝ}
    (hσ₀ : 0 < σ₀) (_hC₅ : 0 ≤ C₅) (hσ_hi : sigmaHat ≤ C₅ * σ₀)
    (hC₁₃ : 0 ≤ C₁₃) (hC₁₄ : 0 ≤ C₁₄) (hC₆ : 0 ≤ C₆) (hlog1 : 1 ≤ Real.log n)
    (hY : ∀ l : Fin m, Y l = A.signal μ l + T l + W l + e l)
    (hT_poly : ∃ β : Fin (d_max + 1) → ℝ, ∀ l : Fin m,
      T l = ∑ j : Fin (d_max + 1), β j * ((l.1 + 1 : ℝ) / (n : ℝ)) ^ (j.1 : ℕ))
    (hThat_poly : ∃ βhat : Fin (d_max + 1) → ℝ, ∀ l : Fin m,
      T_hat l = ∑ j : Fin (d_max + 1), βhat j * ((l.1 + 1 : ℝ) / (n : ℝ)) ^ (j.1 : ℕ))
    (hTtilde_poly : ∃ βtilde : Fin (d_max + 1) → ℝ, ∀ l : Fin m,
      T_tilde l = ∑ j : Fin (d_max + 1), βtilde j * ((l.1 + 1 : ℝ) / (n : ℝ)) ^ (j.1 : ℕ))
    (hTtilde_err : ∑ l : Fin m, (T_tilde l - T l) ^ 2 ≤ C₁₄ * σ₀ ^ 2 * Real.log n)
    (hW_sum : ∑ l : Fin m, W l ^ 2 ≤ C₆ * σ₀ ^ 2 * Real.log n)
    (hnoise : ∀ S, (∃ a b, S = segSet m a b) →
      noiseProjQuad X_max S e ≤ C₁₃ * σ₀ ^ 2 * Real.log n)
    (hκ_gaps : ∀ j : Fin A.K,
      let κ_j := kappaBoundNat C₁ σ₀ (μ j) δ n d_max
      3 * κ_j ≤ A.stop j - A.start j ∧
        3 * κ_j ≤ A.gapStop j.1 - A.gapStart j.1 ∧
        3 * κ_j ≤ A.gapStop (j.1 + 1) - A.gapStart (j.1 + 1))
    (hA_half : 2 * A.totalLength ≤ m)
    (hm_big : 12 * (A.K + 1) * (d_max + 1) ≤ m)
    (hgood : Ahat ∈ goodAnomalySet A (fun j ↦ kappaBound C₁ σ₀ (μ j) δ n d_max))
    (hcost : capaCost (Y - T_hat) Ahat μhat lamColl δ sigmaHat n ≤
      capaCost (Y - T_tilde) A μ lamColl δ sigmaHat n + (q_pen : ℝ) * sigmaHat * Real.log n) :
    ∑ l : Fin m, (T_hat l - T l) ^ 2 ≤
      finalTrendConst A.K q_pen d_max C₁₃ C₁₄ C₅ C₆ σ₀ * σ₀ ^ 2 * Real.log n := by
  let κ_seg : Fin A.K → ℕ := fun j ↦ kappaBoundNat C₁ σ₀ (μ j) δ n d_max
  obtain ⟨hK, hb_err⟩ := (mem_goodAnomalySet_iff A _ Ahat).mp hgood
  have hb_nat : ∀ k : Fin A.K,
      let k' : Fin Ahat.K := k.cast hK.symm
      A.start k < Ahat.start k' + κ_seg k ∧ Ahat.start k' < A.start k + κ_seg k ∧
        A.stop k < Ahat.stop k' + κ_seg k ∧ Ahat.stop k' < A.stop k + κ_seg k := fun k ↦ by
    intro k'; obtain ⟨h1, h2⟩ := hb_err k
    rw [← kappaBoundNat_cast_eq C₁ σ₀ (μ k) δ n d_max] at h1 h2
    obtain ⟨h1l, h1r⟩ := abs_lt.mp h1; obtain ⟨h2l, h2r⟩ := abs_lt.mp h2
    exact ⟨by exact_mod_cast (by linarith : (A.start k : ℝ) < (Ahat.start k' + κ_seg k : ℝ)),
      by exact_mod_cast (by linarith : (Ahat.start k' : ℝ) < (A.start k + κ_seg k : ℝ)),
      by exact_mod_cast (by linarith : (A.stop k : ℝ) < (Ahat.stop k' + κ_seg k : ℝ)),
      by exact_mod_cast (by linarith : (Ahat.stop k' : ℝ) < (A.stop k + κ_seg k : ℝ))⟩
  let S_pts : Finset ℕ := insert 0 (insert m
    ((Finset.univ.image (formalCp A)) ∪ (Finset.univ.image (formalCp Ahat))))
  have hS0 : 0 ∈ S_pts := Finset.mem_insert_self _ _
  have hSm : m ∈ S_pts := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hS_le_m : ∀ x ∈ S_pts, x ≤ m := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Nat.zero_le m
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact le_rfl
      · rcases Finset.mem_union.mp hx with hx | hx <;> obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
        · exact formalCp_le_m A r
        · exact formalCp_le_m Ahat r
  have hS_pos : 0 < S_pts.card := Finset.card_pos.mpr ⟨0, hS0⟩
  have hS_card_le : S_pts.card ≤ 4 * A.K + 2 := by
    let U := Finset.univ.image (formalCp A) ∪ Finset.univ.image (formalCp Ahat)
    have h1 : S_pts.card ≤ 1 + (insert m U).card :=
      (Finset.card_insert_le 0 (insert m U)).trans_eq (add_comm _ 1)
    have h2 : (insert m U).card ≤ 1 + U.card :=
      (Finset.card_insert_le m U).trans_eq (add_comm _ 1)
    have h3 : U.card ≤ (Finset.univ.image (formalCp A)).card +
        (Finset.univ.image (formalCp Ahat)).card := Finset.card_union_le _ _
    have h4 : (Finset.univ.image (formalCp A)).card ≤ 2 * A.K :=
      Finset.card_image_le.trans_eq (Fintype.card_fin _)
    have h5 : (Finset.univ.image (formalCp Ahat)).card ≤ 2 * A.K :=
      (Finset.card_image_le.trans_eq (Fintype.card_fin _)).trans_eq (by rw [hK])
    omega
  let N_pts : ℕ := S_pts.card - 1
  have hN_le : N_pts ≤ 4 * A.K + 1 := by dsimp [N_pts]; omega
  let e_pts := S_pts.orderEmbOfFin rfl
  let p : ℕ → ℕ := fun r ↦ e_pts ⟨min r N_pts, by dsimp [N_pts]; omega⟩
  have hp0 : p 0 = 0 := by
    obtain ⟨j, hj⟩ : 0 ∈ Set.range e_pts := by rw [Finset.range_orderEmbOfFin]; exact hS0
    have hle : e_pts ⟨0, hS_pos⟩ ≤ 0 :=
      le_trans (e_pts.monotone (Fin.mk_le_mk.mpr (Nat.zero_le j.1))) hj.le
    have h0' : p 0 = e_pts ⟨0, hS_pos⟩ := congrArg e_pts (Fin.ext (Nat.zero_min N_pts))
    omega
  have hp_last : p N_pts = m := by
    obtain ⟨j, hj⟩ : m ∈ Set.range e_pts := by rw [Finset.range_orderEmbOfFin]; exact hSm
    have hge : m ≤ e_pts ⟨N_pts, by dsimp [N_pts]; omega⟩ :=
      le_trans hj.symm.le
        (e_pts.monotone (Fin.mk_le_mk.mpr (by have := j.2; dsimp [N_pts]; omega)))
    have hle : e_pts ⟨N_pts, by dsimp [N_pts]; omega⟩ ≤ m :=
      hS_le_m _ (S_pts.orderEmbOfFin_mem rfl _)
    have hN' : p N_pts = e_pts ⟨N_pts, by dsimp [N_pts]; omega⟩ :=
      congrArg e_pts (Fin.ext (min_self N_pts))
    omega
  have hp_mono : ∀ r < N_pts, p r ≤ p (r + 1) := fun r hr ↦
    e_pts.monotone (Fin.mk_le_mk.mpr (by omega))
  have hp_le_m : ∀ r, p r ≤ m := fun r ↦ hS_le_m _ (S_pts.orderEmbOfFin_mem rfl _)
  have hdiff_const : ∀ r < N_pts,
      ∃ c : ℝ, ∀ l ∈ segSet m (p r) (p (r + 1)), A.signal μ l - Ahat.signal μhat l = c := by
    intro r hr
    have hno : ∀ {B : AnomalyPartition m} (hsub : ∀ idx : Fin (2 * B.K), formalCp B idx ∈ S_pts)
        (idx : Fin (2 * B.K)), ¬ (p r < formalCp B idx ∧ formalCp B idx < p (r + 1)) := by
      intro B hsub idx ⟨h1, h2⟩
      obtain ⟨j, hj⟩ : formalCp B idx ∈ Set.range e_pts := by
        rw [Finset.range_orderEmbOfFin]; exact hsub idx
      rw [← hj] at h1 h2; dsimp only [p] at h1 h2
      rcases le_or_gt j.1 r with hle | hgt
      · have hle' := e_pts.monotone (show j ≤ ⟨min r N_pts, by dsimp [N_pts]; omega⟩ from
          Fin.mk_le_mk.mpr (Nat.le_min.mpr ⟨hle, by have := j.2; dsimp [N_pts]; omega⟩))
        exact absurd (lt_of_lt_of_le h1 hle') (lt_irrefl _)
      · have hle' := e_pts.monotone (show ⟨min (r + 1) N_pts, by dsimp [N_pts]; omega⟩ ≤ j from
          Fin.mk_le_mk.mpr ((Nat.min_le_left (r + 1) N_pts).trans hgt))
        exact absurd (lt_of_le_of_lt hle' h2) (lt_irrefl _)
    obtain ⟨θ₁, hθ₁⟩ := signal_const_of_no_formalCp A μ (hp_le_m (r + 1))
      (hno fun idx ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))))
    obtain ⟨θ₂, hθ₂⟩ := signal_const_of_no_formalCp Ahat μhat (hp_le_m (r + 1))
      (hno fun idx ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))))
    exact ⟨θ₁ - θ₂, fun l hl ↦ by rw [hθ₁ l hl, hθ₂ l hl]⟩
  let Δ_tot : Fin m → ℝ := fun l ↦ T l - T_hat l + A.signal μ l - Ahat.signal μhat l
  let Q_tot : ℝ := ∑ l : Fin m, Δ_tot l ^ 2
  have hQ_tot_nn : 0 ≤ Q_tot := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hlog0 : 0 < Real.log n := by linarith only [hlog1]
  have hSL : 0 ≤ σ₀ ^ 2 * Real.log n := mul_nonneg (sq_nonneg σ₀) hlog0.le
  obtain ⟨βT, hβT⟩ := hT_poly; obtain ⟨βhat, hβhat⟩ := hThat_poly
  obtain ⟨βtilde, hβtilde⟩ := hTtilde_poly
  let c_lin : ℝ := Real.sqrt ((4 * (A.K : ℝ) + 1) * C₁₃) + Real.sqrt C₆
  let c_rhs : ℝ := 2 * Real.sqrt (C₁₃ * C₁₄) + 2 * Real.sqrt (C₆ * C₁₄) + C₁₄ +
    (q_pen : ℝ) * C₅ / σ₀
  let c_tot : ℝ := 4 * c_lin ^ 2 + 2 * c_rhs
  have hQ_tot_le : Q_tot ≤ c_tot * σ₀ ^ 2 * Real.log n := by
    have hdata_le : ∑ l : Fin m, ((Y - T_hat) l - Ahat.signal μhat l) ^ 2 ≤
        ∑ l : Fin m, ((Y - T_tilde) l - A.signal μ l) ^ 2 +
          (q_pen : ℝ) * sigmaHat * Real.log n := by
      rw [capaCost_def, capaCost_def, hK] at hcost; linarith only [hcost]
    have hlhs_exp : ∑ l : Fin m, ((Y - T_hat) l - Ahat.signal μhat l) ^ 2 =
        (∑ l : Fin m, (e l + W l) ^ 2) + 2 * (∑ l : Fin m, e l * Δ_tot l) +
          2 * (∑ l : Fin m, W l * Δ_tot l) + Q_tot := by
      dsimp only [Q_tot]; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ by simp only [Pi.sub_apply, hY l, Δ_tot]; ring
    let R : Fin m → ℝ := T - T_tilde
    have hrhs_exp : ∑ l : Fin m, ((Y - T_tilde) l - A.signal μ l) ^ 2 ≤
        (∑ l : Fin m, (e l + W l) ^ 2) +
          (2 * Real.sqrt (C₁₃ * C₁₄) + 2 * Real.sqrt (C₆ * C₁₄) + C₁₄) * σ₀ ^ 2 * Real.log n := by
      let S_all : Finset (Fin m) := segSet m 0 m
      have hS_univ : S_all = Finset.univ := segSet_eq_univ m
      have hR_mem : WithLp.toLp 2 (fun l : S_all ↦ R l.1) ∈ colSpan X_max S_all := by
        rw [show (fun l : S_all ↦ R l.1) = fun l : S_all ↦ ∑ j : Fin (d_max + 1),
          (βT j - βtilde j) * ((l.1.1 + 1 : ℝ) / n) ^ (j.1 : ℕ) from funext fun l ↦ by
            simp only [R, Pi.sub_apply, hβT l.1, hβtilde l.1, ← Finset.sum_sub_distrib, sub_mul]]
        exact hX_poly S_all _
      have hR_sum : ∑ l : Fin m, R l ^ 2 ≤ C₁₄ * σ₀ ^ 2 * Real.log n :=
        (Finset.sum_congr rfl fun l _ ↦ by dsimp [R]; ring).trans_le hTtilde_err
      have heR : ∑ l : Fin m, e l * R l ≤ Real.sqrt (C₁₃ * C₁₄) * σ₀ ^ 2 * Real.log n := by
        have habs := abs_sum_mul_le_sqrt_noiseProjQuad X_max S_all hR_mem e
        have hs1 : Real.sqrt (noiseProjQuad X_max S_all e) ≤
            Real.sqrt C₁₃ * Real.sqrt (σ₀ ^ 2 * Real.log n) := by
          rw [← Real.sqrt_mul hC₁₃]
          exact Real.sqrt_le_sqrt (by linarith only [hnoise S_all ⟨0, m, rfl⟩])
        have hs2 : Real.sqrt (∑ l ∈ S_all, R l ^ 2) ≤
            Real.sqrt C₁₄ * Real.sqrt (σ₀ ^ 2 * Real.log n) := by
          rw [← Real.sqrt_mul hC₁₄, hS_univ]; exact Real.sqrt_le_sqrt (by linarith only [hR_sum])
        have hS_eq : ∑ l : Fin m, e l * R l = ∑ l ∈ S_all, e l * R l := by rw [hS_univ]
        rw [hS_eq]; refine (le_abs_self _).trans (habs.trans ((mul_le_mul hs1 hs2
          (Real.sqrt_nonneg _) (by positivity)).trans_eq ?_))
        rw [show (Real.sqrt C₁₃ * Real.sqrt (σ₀ ^ 2 * Real.log n)) *
            (Real.sqrt C₁₄ * Real.sqrt (σ₀ ^ 2 * Real.log n)) =
          (Real.sqrt C₁₃ * Real.sqrt C₁₄) * (Real.sqrt (σ₀ ^ 2 * Real.log n)) ^ 2 by ring,
          Real.sq_sqrt hSL, ← Real.sqrt_mul hC₁₃]; ring
      have hWR : ∑ l : Fin m, W l * R l ≤ Real.sqrt (C₆ * C₁₄) * σ₀ ^ 2 * Real.log n := by
        rw [mul_assoc]
        exact sum_mul_le_sqrt_prod Finset.univ W R hC₆ hC₁₄ hSL
          (by linarith only [hW_sum]) (by linarith only [hR_sum])
      have hid : ∑ l : Fin m, ((Y - T_tilde) l - A.signal μ l) ^ 2 =
          (∑ l : Fin m, (e l + W l) ^ 2) + 2 * (∑ l : Fin m, e l * R l) +
            2 * (∑ l : Fin m, W l * R l) + ∑ l : Fin m, R l ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun l _ ↦ by simp only [Pi.sub_apply, hY l, R]; ring
      rw [hid]; linarith only [heR, hWR, hR_sum]
    have hpen_le : (q_pen : ℝ) * sigmaHat * Real.log n ≤
        ((q_pen : ℝ) * C₅ / σ₀) * σ₀ ^ 2 * Real.log n := by
      have h1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hσ_hi (Nat.cast_nonneg q_pen)) hlog0.le
      have h2 : (q_pen : ℝ) * (C₅ * σ₀) * Real.log n =
          ((q_pen : ℝ) * C₅ / σ₀) * σ₀ ^ 2 * Real.log n := by field_simp [hσ₀.ne']
      linarith only [h1, h2]
    have he_cross : |∑ l : Fin m, e l * Δ_tot l| ≤
        Real.sqrt ((4 * (A.K : ℝ) + 1) * C₁₃) * Real.sqrt (σ₀ ^ 2 * Real.log n) *
          Real.sqrt Q_tot := by
      rw [sum_univ_eq_sum_range_segSet _ N_pts p hp0 hp_last hp_mono]
      have hseg_abs : ∀ r ∈ Finset.range N_pts,
          |∑ l ∈ segSet m (p r) (p (r + 1)), e l * Δ_tot l| ≤
            Real.sqrt (C₁₃ * σ₀ ^ 2 * Real.log n) *
              Real.sqrt (∑ l ∈ segSet m (p r) (p (r + 1)), Δ_tot l ^ 2) := fun r hr ↦ by
        obtain ⟨c, hc⟩ := hdiff_const r (Finset.mem_range.mp hr)
        let S := segSet m (p r) (p (r + 1))
        have hmem : WithLp.toLp 2 (fun l : S ↦ Δ_tot l.1) ∈ colSpan X_max S := by
          have hpoly_diff : WithLp.toLp 2 (fun l : S ↦ T l.1 - T_hat l.1) ∈ colSpan X_max S := by
            rw [show (fun l : S ↦ T l.1 - T_hat l.1) = fun l : S ↦ ∑ j : Fin (d_max + 1),
              (βT j - βhat j) * ((l.1.1 + 1 : ℝ) / n) ^ (j.1 : ℕ) from funext fun l ↦ by
                simp only [hβT l.1, hβhat l.1, ← Finset.sum_sub_distrib, sub_mul]]
            exact hX_poly S _
          rw [show WithLp.toLp 2 (fun l : S ↦ Δ_tot l.1) =
              WithLp.toLp 2 (fun l : S ↦ T l.1 - T_hat l.1) + WithLp.toLp 2 (fun _ : S ↦ c) by
            ext l; simp only [WithLp.ofLp_add, Pi.add_apply, Δ_tot]; linarith [hc l.1 l.2]]
          exact Submodule.add_mem _ hpoly_diff (hX_const S c)
        exact (abs_sum_mul_le_sqrt_noiseProjQuad X_max S hmem e).trans
          (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hnoise S ⟨_, _, rfl⟩))
            (Real.sqrt_nonneg _))
      have hsum_sqrt : (∑ r ∈ Finset.range N_pts,
            Real.sqrt (∑ l ∈ segSet m (p r) (p (r + 1)), Δ_tot l ^ 2)) ^ 2 ≤
          (4 * (A.K : ℝ) + 1) * Q_tot := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N_pts)
          (fun _ ↦ (1 : ℝ)) (fun r ↦ Real.sqrt (∑ l ∈ segSet m (p r) (p (r + 1)), Δ_tot l ^ 2))
        simp only [one_mul, mul_one, one_pow, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul] at hcs
        refine hcs.trans (mul_le_mul (by exact_mod_cast hN_le) ?_
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))
        rw [show Q_tot = ∑ r ∈ Finset.range N_pts,
            ∑ l ∈ segSet m (p r) (p (r + 1)), Δ_tot l ^ 2 from
          sum_univ_eq_sum_range_segSet _ N_pts p hp0 hp_last hp_mono]
        exact Finset.sum_le_sum fun r _ ↦
          (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).le
      have hsqrt_le : ∑ r ∈ Finset.range N_pts,
            Real.sqrt (∑ l ∈ segSet m (p r) (p (r + 1)), Δ_tot l ^ 2) ≤
          Real.sqrt (4 * (A.K : ℝ) + 1) * Real.sqrt Q_tot := by
        rw [← Real.sqrt_mul (by positivity)]
        exact (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)).symm.trans_le
          (Real.sqrt_le_sqrt hsum_sqrt)
      calc |∑ r ∈ Finset.range N_pts, ∑ l ∈ segSet m (p r) (p (r + 1)), e l * Δ_tot l|
          ≤ ∑ r ∈ Finset.range N_pts, |∑ l ∈ segSet m (p r) (p (r + 1)), e l * Δ_tot l| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r ∈ Finset.range N_pts, Real.sqrt (C₁₃ * σ₀ ^ 2 * Real.log n) *
              Real.sqrt (∑ l ∈ segSet m (p r) (p (r + 1)), Δ_tot l ^ 2) :=
            Finset.sum_le_sum hseg_abs
        _ = Real.sqrt (C₁₃ * σ₀ ^ 2 * Real.log n) * ∑ r ∈ Finset.range N_pts,
              Real.sqrt (∑ l ∈ segSet m (p r) (p (r + 1)), Δ_tot l ^ 2) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ Real.sqrt (C₁₃ * σ₀ ^ 2 * Real.log n) *
              (Real.sqrt (4 * (A.K : ℝ) + 1) * Real.sqrt Q_tot) :=
            mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _)
        _ = Real.sqrt ((4 * (A.K : ℝ) + 1) * C₁₃) * Real.sqrt (σ₀ ^ 2 * Real.log n) *
              Real.sqrt Q_tot := by
            rw [show C₁₃ * σ₀ ^ 2 * Real.log n = C₁₃ * (σ₀ ^ 2 * Real.log n) by ring,
              Real.sqrt_mul hC₁₃, Real.sqrt_mul (by positivity : 0 ≤ 4 * (A.K : ℝ) + 1)]; ring
    have hW_cross : |∑ l : Fin m, W l * Δ_tot l| ≤
        Real.sqrt C₆ * Real.sqrt (σ₀ ^ 2 * Real.log n) * Real.sqrt Q_tot :=
      abs_sum_mul_le_sqrt_sum Finset.univ W Δ_tot hC₆ hSL hQ_tot_nn
        (by linarith only [hW_sum]) le_rfl
    have hquad : Q_tot - 2 * c_lin * Real.sqrt (σ₀ ^ 2 * Real.log n) * Real.sqrt Q_tot ≤
        c_rhs * (σ₀ ^ 2 * Real.log n) := by
      have he_lo := neg_le_of_abs_le he_cross; have hW_lo := neg_le_of_abs_le hW_cross
      dsimp only [c_lin, c_rhs]
      linarith only [hdata_le, hlhs_exp, hrhs_exp, hpen_le, he_lo, hW_lo]
    have hyoung : 2 * c_lin * Real.sqrt (σ₀ ^ 2 * Real.log n) * Real.sqrt Q_tot ≤
        (1 / 2) * Q_tot + 2 * c_lin ^ 2 * (σ₀ ^ 2 * Real.log n) := by
      have hsq := sq_nonneg ((1 / Real.sqrt 2) * Real.sqrt Q_tot -
        Real.sqrt 2 * c_lin * Real.sqrt (σ₀ ^ 2 * Real.log n))
      have h1 : ((1 / Real.sqrt 2) * Real.sqrt Q_tot) ^ 2 = (1 / 2) * Q_tot := by
        rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hQ_tot_nn]
      have h2 : (Real.sqrt 2 * c_lin * Real.sqrt (σ₀ ^ 2 * Real.log n)) ^ 2 =
          2 * c_lin ^ 2 * (σ₀ ^ 2 * Real.log n) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hSL]
      have h3 : 2 * ((1 / Real.sqrt 2) * Real.sqrt Q_tot) *
          (Real.sqrt 2 * c_lin * Real.sqrt (σ₀ ^ 2 * Real.log n)) =
          2 * c_lin * Real.sqrt (σ₀ ^ 2 * Real.log n) * Real.sqrt Q_tot := by
        have hrt : (1 / Real.sqrt 2) * Real.sqrt 2 = 1 :=
          one_div_mul_cancel (Real.sqrt_ne_zero'.mpr (by norm_num))
        calc 2 * ((1 / Real.sqrt 2) * Real.sqrt Q_tot) *
              (Real.sqrt 2 * c_lin * Real.sqrt (σ₀ ^ 2 * Real.log n))
            = 2 * ((1 / Real.sqrt 2) * Real.sqrt 2) * c_lin *
                Real.sqrt (σ₀ ^ 2 * Real.log n) * Real.sqrt Q_tot := by ring
          _ = _ := by rw [hrt]; ring
      nlinarith only [hsq, h1, h2, h3]
    dsimp only [c_tot]; linarith only [hquad, hyoung]
  let P_poly : ℝ[X] := ∑ j : Fin (d_max + 1),
    Polynomial.C (βhat j - βT j) * Polynomial.X ^ (j.1 : ℕ)
  obtain ⟨hdegP, hevalP⟩ := natDegree_poly_of_coeff (fun j ↦ βhat j - βT j)
  have hP_eq : ∀ l : Fin m, P_poly.eval (((l.1 + 1 : ℕ) : ℝ) / n) = T_hat l - T l := fun l ↦ by
    rw [hevalP]; simp only [Nat.cast_add, Nat.cast_one, hβhat l, hβT l,
      ← Finset.sum_sub_distrib, sub_mul]
  let δA : Fin m → ℝ := fun l ↦ A.signal μ l - Ahat.signal μhat l
  have hP_sub_δA : ∀ l : Fin m,
      (P_poly.eval (((l.1 + 1 : ℕ) : ℝ) / n) - δA l) ^ 2 = Δ_tot l ^ 2 := fun l ↦ by
    rw [hP_eq l]; dsimp only [δA, Δ_tot]; ring
  let b_min (k : Fin A.K) : ℕ := min (A.start k) (Ahat.start (k.cast hK.symm))
  let e_max (k : Fin A.K) : ℕ := max (A.stop k) (Ahat.stop (k.cast hK.symm))
  have hbe_ord : ∀ k : Fin A.K, b_min k ≤ e_max k ∧ e_max k ≤ m := fun k ↦ by
    have hklt := (A.lt_of k).le
    exact ⟨(min_le_left _ _).trans (hklt.trans (le_max_left _ _)),
      max_le (A.stop_le k) (Ahat.stop_le _)⟩
  have hbe_disj : ∀ k : Fin A.K, ∀ hk : k.1 + 1 < A.K, e_max k ≤ b_min ⟨k.1 + 1, hk⟩ := by
    intro k hk
    let kn : Fin A.K := ⟨k.1 + 1, hk⟩
    obtain ⟨_, _, _, h4k⟩ := hb_nat k
    obtain ⟨h1n, _, _, _⟩ := hb_nat kn
    obtain ⟨_, _, hgrk⟩ := hκ_gaps k
    obtain ⟨_, hgln, _⟩ := hκ_gaps kn
    have hgs_k : A.gapStart (k.1 + 1) = A.stop k := by simpa using A.gapStart_succ k.2
    have hgt_k : A.gapStop (k.1 + 1) = A.start kn := A.gapStop_lt hk
    rw [hgt_k, hgs_k] at hgrk hgln
    have hordA : A.stop k ≤ A.start kn :=
      A.start_lt_stop_of_lt (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k.1))
    have hordAh : Ahat.stop (k.cast hK.symm) ≤ Ahat.start (kn.cast hK.symm) :=
      Ahat.start_lt_stop_of_lt (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k.1))
    dsimp only [e_max, b_min, κ_seg, kn] at h4k h1n hgrk hgln hordA hordAh ⊢
    exact max_le (le_min hordA (by omega)) (le_min (by omega) hordAh)
  have hbe_len : ∀ k : Fin A.K, 3 * (e_max k - b_min k) ≤ 5 * (A.stop k - A.start k) := fun k ↦ by
    obtain ⟨h1, _, _, h4⟩ := hb_nat k
    obtain ⟨hlen, _, _⟩ := hκ_gaps k
    have hklt := (A.lt_of k).le
    dsimp only [b_min, e_max, κ_seg] at h1 h4 ⊢
    have hlo : A.start k ≤ min (A.start k) (Ahat.start (k.cast hK.symm)) +
        kappaBoundNat C₁ σ₀ (μ k) δ n d_max := by omega
    have hhi : max (A.stop k) (Ahat.stop (k.cast hK.symm)) ≤
        A.stop k + kappaBoundNat C₁ σ₀ (μ k) δ n d_max :=
      max_le (Nat.le_add_right _ _) (by omega)
    omega
  let gapL (r : Fin (A.K + 1)) : ℕ := if hr : 0 < r.1 then e_max ⟨r.1 - 1, by omega⟩ else 0
  let gapR (r : Fin (A.K + 1)) : ℕ := if hr : r.1 < A.K then b_min ⟨r.1, hr⟩ else m
  have hgap_ord : ∀ r : Fin (A.K + 1), gapL r ≤ gapR r ∧ gapR r ≤ m := fun r ↦ by
    dsimp only [gapL, gapR]
    split_ifs with h1 h2 h2
    · have hprev : (⟨r.1 - 1, by omega⟩ : Fin A.K).1 + 1 < A.K := by dsimp; omega
      have hdisj := hbe_disj ⟨r.1 - 1, by omega⟩ hprev
      have hkn : (⟨(⟨r.1 - 1, by omega⟩ : Fin A.K).1 + 1, hprev⟩ : Fin A.K) = ⟨r.1, h2⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hkn] at hdisj
      exact ⟨hdisj, (hbe_ord ⟨r.1, h2⟩).1.trans (hbe_ord ⟨r.1, h2⟩).2⟩
    · exact ⟨(hbe_ord ⟨r.1 - 1, by omega⟩).2, le_rfl⟩
    · exact ⟨Nat.zero_le _, (hbe_ord ⟨r.1, h2⟩).1.trans (hbe_ord ⟨r.1, h2⟩).2⟩
    · exact ⟨Nat.zero_le m, le_rfl⟩
  have hsum_part : (∑ r : Fin (A.K + 1), (gapR r - gapL r)) +
      (∑ k : Fin A.K, (e_max k - b_min k)) = m := by
    have haux : ∀ t : ℕ, (ht : t ≤ A.K) →
        (∑ r : Fin (t + 1), (gapR ⟨r.1, by omega⟩ - gapL ⟨r.1, by omega⟩)) +
          (∑ k : Fin t, (e_max ⟨k.1, by omega⟩ - b_min ⟨k.1, by omega⟩)) =
          gapR ⟨t, by omega⟩ := by
      intro t; induction t with
      | zero =>
        intro _
        simp [gapL]
      | succ t ih =>
        intro ht
        have hsplit1 : ∑ r : Fin (t + 2), (gapR ⟨r.1, by omega⟩ - gapL ⟨r.1, by omega⟩) =
            (∑ r : Fin (t + 1), (gapR ⟨r.1, by omega⟩ - gapL ⟨r.1, by omega⟩)) +
              (gapR ⟨t + 1, by omega⟩ - gapL ⟨t + 1, by omega⟩) :=
          Fin.sum_univ_castSucc (fun r : Fin (t + 2) ↦
            gapR ⟨r.1, by omega⟩ - gapL ⟨r.1, by omega⟩)
        have hsplit2 : ∑ k : Fin (t + 1), (e_max ⟨k.1, by omega⟩ - b_min ⟨k.1, by omega⟩) =
            (∑ k : Fin t, (e_max ⟨k.1, by omega⟩ - b_min ⟨k.1, by omega⟩)) +
              (e_max ⟨t, by omega⟩ - b_min ⟨t, by omega⟩) :=
          Fin.sum_univ_castSucc (fun k : Fin (t + 1) ↦
            e_max ⟨k.1, by omega⟩ - b_min ⟨k.1, by omega⟩)
        rw [hsplit1, hsplit2]
        have ih' := ih (Nat.le_of_succ_le ht)
        have hstep_R : gapR ⟨t, by omega⟩ = b_min ⟨t, by omega⟩ := by
          dsimp only [gapR]; simp [show t < A.K by omega]
        have hstep_L : gapL ⟨t + 1, by omega⟩ = e_max ⟨t, by omega⟩ := by
          dsimp only [gapL]; simp
        have hord1 := (hbe_ord ⟨t, by omega⟩).1
        have hord2 := (hgap_ord ⟨t + 1, by omega⟩).1
        rw [hstep_L] at hord2 ⊢
        omega
    have hfull := haux A.K le_rfl
    have htop : gapR ⟨A.K, Nat.lt_succ_self A.K⟩ = m := by dsimp only [gapR]; simp
    simpa [htop] using hfull
  have hsum_be : 3 * (∑ k : Fin A.K, (e_max k - b_min k)) ≤ 5 * A.totalLength := by
    rw [AnomalyPartition.totalLength_def, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦ hbe_len k
  have hsum_gaps : m ≤ 6 * (∑ r : Fin (A.K + 1), (gapR r - gapL r)) := by omega
  have hex_gap : ∃ r : Fin (A.K + 1), m ≤ 6 * (A.K + 1) * (gapR r - gapL r) := by
    by_contra hnone
    push Not at hnone
    have hlt : ∑ r : Fin (A.K + 1), 6 * (A.K + 1) * (gapR r - gapL r) <
        ∑ _r : Fin (A.K + 1), m :=
      Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := Fin (A.K + 1))) fun r _ ↦ hnone r
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlt
    have hge : (A.K + 1) * m ≤ 6 * (A.K + 1) * ∑ r : Fin (A.K + 1), (gapR r - gapL r) := by
      calc (A.K + 1) * m ≤ (A.K + 1) * (6 * ∑ r : Fin (A.K + 1), (gapR r - gapL r)) :=
            Nat.mul_le_mul_left (A.K + 1) hsum_gaps
        _ = 6 * (A.K + 1) * ∑ r : Fin (A.K + 1), (gapR r - gapL r) := by ring
    omega
  obtain ⟨r₀, hr₀_len⟩ := hex_gap
  have hzero_r₀ : ∀ l ∈ segSet m (gapL r₀) (gapR r₀), δA l = 0 := fun l hl ↦ by
    have hnoA := not_mem_of_outside A (fun u ↦ by
      rcases lt_or_ge u.1 r₀.1 with hur | hru
      · left
        have hrpos : 0 < r₀.1 := Nat.lt_of_le_of_lt (Nat.zero_le u.1) hur
        have hgl : gapL r₀ = e_max ⟨r₀.1 - 1, by omega⟩ := by
          dsimp only [gapL]; simp [hrpos]
        rw [hgl]
        exact (stop_mono_of_le A (by dsimp; omega)).trans (le_max_left _ _)
      · right
        have hrlt : r₀.1 < A.K := lt_of_le_of_lt hru u.2
        have hgr : gapR r₀ = b_min ⟨r₀.1, hrlt⟩ := by
          dsimp only [gapR]; simp [hrlt]
        rw [hgr]
        exact (min_le_left _ _).trans (start_mono_of_le A hru)) l hl
    have hnoAh := not_mem_of_outside Ahat (fun u' ↦ by
      rcases lt_or_ge u'.1 r₀.1 with hur | hru
      · left
        have hrpos : 0 < r₀.1 := Nat.lt_of_le_of_lt (Nat.zero_le u'.1) hur
        have hgl : gapL r₀ = e_max ⟨r₀.1 - 1, by omega⟩ := by
          dsimp only [gapL]; simp [hrpos]
        rw [hgl]
        exact (stop_mono_of_le Ahat (by simp only [Fin.val_cast]; omega)).trans (le_max_right _ _)
      · right
        have hrlt : r₀.1 < A.K := by have := u'.2; omega
        have hgr : gapR r₀ = b_min ⟨r₀.1, hrlt⟩ := by
          dsimp only [gapR]; simp [hrlt]
        rw [hgr]
        exact (min_le_right _ _).trans
          (start_mono_of_le Ahat (by simp only [Fin.val_cast]; exact hru))) l hl
    dsimp only [δA]; rw [A.signal_of_not_mem μ hnoA, Ahat.signal_of_not_mem μhat hnoAh, sub_zero]
  have hseg_sum : ∑ l ∈ segSet m (gapL r₀) (gapR r₀),
      (P_poly.eval (((l.1 + 1 : ℕ) : ℝ) / (n : ℝ))) ^ 2 ≤ Q_tot := by
    have hcongr : ∑ l ∈ segSet m (gapL r₀) (gapR r₀),
          (P_poly.eval (((l.1 + 1 : ℕ) : ℝ) / (n : ℝ))) ^ 2 =
        ∑ l ∈ segSet m (gapL r₀) (gapR r₀), Δ_tot l ^ 2 :=
      Finset.sum_congr rfl fun l hl ↦ by
        rw [← hP_sub_δA l, hzero_r₀ l hl, sub_zero]
    rw [hcongr]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  have hpoly_all := poly_sum_sq_le_of_clean_seg hn hdegP (hgap_ord r₀).1 (hgap_ord r₀).2
    hr₀_len hm_big hQ_tot_nn hseg_sum
  have hT_eq : ∑ l : Fin m, (T_hat l - T l) ^ 2 =
      ∑ l : Fin m, (P_poly.eval (((l.1 + 1 : ℕ) : ℝ) / (n : ℝ))) ^ 2 :=
    Finset.sum_congr rfl fun l _ ↦ by rw [hP_eq l]
  have hc_lag_nn : 0 ≤ ((d_max : ℝ) + 1) ^ 2 *
      (24 * ((A.K : ℝ) + 1) * ((d_max : ℝ) + 1)) ^ (2 * d_max + 1) := by positivity
  calc ∑ l : Fin m, (T_hat l - T l) ^ 2
      = ∑ l : Fin m, (P_poly.eval (((l.1 + 1 : ℕ) : ℝ) / (n : ℝ))) ^ 2 := hT_eq
    _ ≤ ((d_max : ℝ) + 1) ^ 2 *
          (24 * ((A.K : ℝ) + 1) * ((d_max : ℝ) + 1)) ^ (2 * d_max + 1) * Q_tot := hpoly_all
    _ ≤ ((d_max : ℝ) + 1) ^ 2 *
          (24 * ((A.K : ℝ) + 1) * ((d_max : ℝ) + 1)) ^ (2 * d_max + 1) *
          (c_tot * σ₀ ^ 2 * Real.log n) := mul_le_mul_of_nonneg_left hQ_tot_le hc_lag_nn
    _ = finalTrendConst A.K q_pen d_max C₁₃ C₁₄ C₅ C₆ σ₀ * σ₀ ^ 2 * Real.log n := by
          rw [finalTrendConst_def]; ring

end DeterministicLocalizationAndTrend

end Papers.arxiv_2508_21128
