module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhrajyoty Roy, Abhik Ghosh, Ayanendranath
   Basu, "Robust Rank Estimation for Noisy Matrices", arXiv:2510.19583 (v1),
   https://arxiv.org/abs/2510.19583. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19583.ConsistencyZeroConstruct

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Fourth-Moment Energy and Quadratic Residual Concentration Under Pure Noise

Proves the non-asymptotic concentration bounds for the score-projected row-$i$ responses
$y_i = \sum_j \psi_\alpha(E_{ij}) v_j$, their fourth-power sum $\sum_i y_i^4$, the score energy
$S_y = \sum_{i=1}^{n-1} y_i^2$, and the row-wise quadratic score residuals
$\sum_j q_\alpha(E_{ij}) v_j^2$ used in the rank-zero DICMR disproof for Roy, Ghosh, and Basu,
*"Robust Rank Estimation for Noisy Matrices"*, arXiv:2510.19583v1, under standard Lean axioms.

## Main declarations

* `integral_rowScoreY_pow_four_le`: conditional-fourth-moment bound $\mathbb{E}[y_i^4] \le 3 M_W^4$
  for $i \ne 0$.
* `prob_sum_rowScoreY_pow_four_ge_le`: Markov tail bound on $\sum_i y_i^4 \ge n^{5/4}$.
* `prob_rowScoreEnergy_abs_diff_le`: second-moment concentration on
  $|S_y - (n - 1) c_2(\alpha)|$.
* `prob_exists_rowResidual_ge_le`: union concentration bound on
  $\max_{i \ne 0} \bigl|\sum_j q_\alpha(E_{ij}) v_j^2\bigr|$ on $\{S_v \ge \frac{1}{2} p
  c_2(\alpha)\}$.
-/

public section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2510_19583

private lemma integrable_finsetSum_energy {Ω ι : Type*} [MeasurableSpace Ω] (s : Finset ι)
    {P : Measure Ω} {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show (fun ω ↦ ∑ i ∈ (∅ : Finset ι), f i ω) = (0 : Ω → ℝ) from
      funext fun _ ↦ Finset.sum_empty]
    exact integrable_zero Ω ℝ P
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finsetSum_energy {Ω ι : Type*} [MeasurableSpace Ω] (s : Finset ι)
    {P : Measure Ω} {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finsetSum_energy s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma rowZeroUnitV_as_fn {n p : ℕ} (hn : 0 < n) (α : ℝ)
    (T₀ : Finset (Fin n × Fin p)) (hmem : ∀ k : Fin p, (⟨0, hn⟩, k) ∈ T₀) :
    ∃ ψ : Fin p → (T₀ → ℝ) → ℝ, (∀ j, Measurable (ψ j)) ∧
      ∀ (E : Fin n × Fin p → ℝ) (j : Fin p),
        rowZeroUnitV α (fun i k ↦ E (i, k)) j = ψ j fun t ↦ E t.1 := by
  let svFn (f : T₀ → ℝ) : ℝ := ∑ k : Fin p, (gaussScoreW α (f ⟨(⟨0, hn⟩, k), hmem k⟩)) ^ 2
  let ψ (j : Fin p) (f : T₀ → ℝ) : ℝ :=
    if 0 < svFn f then gaussScoreW α (f ⟨(⟨0, hn⟩, j), hmem j⟩) / Real.sqrt (svFn f)
    else if j.1 = 0 then 1 else 0
  have hgw := measurable_gaussScoreW α
  have hsv_m : Measurable svFn := Finset.measurable_sum _ fun k _ ↦
    (hgw.comp (measurable_pi_apply (⟨(⟨0, hn⟩, k), hmem k⟩ : T₀))).pow_const 2
  refine ⟨ψ, fun j ↦ Measurable.ite (measurableSet_lt measurable_const hsv_m)
    ((hgw.comp (measurable_pi_apply (⟨(⟨0, hn⟩, j), hmem j⟩ : T₀))).div hsv_m.sqrt)
    measurable_const, fun E j ↦ ?_⟩
  have hsv_eq : svFn (fun t ↦ E t.1) = rowZeroEnergy α (fun i k ↦ E (i, k)) :=
    (rowZeroEnergy_eq hn α (fun i k ↦ E (i, k))).symm
  dsimp only [ψ]
  rw [rowZeroUnitV_def, hsv_eq]
  by_cases hsv : 0 < rowZeroEnergy α (fun i k ↦ E (i, k))
  · have hpair : 0 < n ∧ 0 < rowZeroEnergy α (fun i k ↦ E (i, k)) := ⟨hn, hsv⟩
    simp only [hpair, and_self, ↓reduceDIte, ↓reduceIte]
  · simp only [hsv, and_false, ↓reduceDIte, ↓reduceIte]

private lemma rowZeroUnitV_sq_on_good_as_fn {n p : ℕ} (hn : 0 < n) (α : ℝ)
    (T₀ : Finset (Fin n × Fin p)) (hmem : ∀ k : Fin p, (⟨0, hn⟩, k) ∈ T₀) :
    ∃ ψ : Fin p → (T₀ → ℝ) → ℝ, (∀ j, Measurable (ψ j)) ∧
      ∀ (E : Fin n × Fin p → ℝ) (j : Fin p),
        (if (1 / 2 : ℝ) * (p : ℝ) * gaussScoreW_const α ≤
            rowZeroEnergy α (fun i k ↦ E (i, k)) then
          (rowZeroUnitV α (fun i k ↦ E (i, k)) j) ^ 2 else 0) = ψ j fun t ↦ E t.1 := by
  obtain ⟨ψv, hψv_m, hψv_eq⟩ := rowZeroUnitV_as_fn hn α T₀ hmem
  let svFn (f : T₀ → ℝ) : ℝ := ∑ k : Fin p, (gaussScoreW α (f ⟨(⟨0, hn⟩, k), hmem k⟩)) ^ 2
  have hgw := measurable_gaussScoreW α
  have hsv_m : Measurable svFn := Finset.measurable_sum _ fun k _ ↦
    (hgw.comp (measurable_pi_apply (⟨(⟨0, hn⟩, k), hmem k⟩ : T₀))).pow_const 2
  let ψ (j : Fin p) (f : T₀ → ℝ) : ℝ :=
    if (1 / 2 : ℝ) * (p : ℝ) * gaussScoreW_const α ≤ svFn f then (ψv j f) ^ 2 else 0
  refine ⟨ψ, fun j ↦ Measurable.ite (measurableSet_le measurable_const hsv_m)
    ((hψv_m j).pow_const 2) measurable_const, fun E j ↦ ?_⟩
  have hsv_eq : svFn (fun t ↦ E t.1) = rowZeroEnergy α (fun i k ↦ E (i, k)) :=
    (rowZeroEnergy_eq hn α (fun i k ↦ E (i, k))).symm
  dsimp only [ψ]; rw [hsv_eq, hψv_eq]

private lemma integral_comp_gaussianReal_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P) {φ : ℝ → ℝ} (hφ : Measurable φ) :
    ∫ ω, φ (X ω) ∂P = ∫ z : ℝ, φ z * gaussianPDFReal 0 1 z := by
  change ∫ ω, (φ ∘ X) ω ∂P = _
  rw [hX.integral_comp hφ.aestronglyMeasurable, gaussianReal_of_var_ne_zero 0 one_ne_zero,
    gaussianPDF_def, integral_withDensity_eq_integral_toReal_smul
      (measurable_gaussianPDFReal 0 1).ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (gaussianPDFReal_zero_one_pos z).le, smul_eq_mul, mul_comm]

/-- Fourth-moment bound $\mathbb{E}[y_i^4] \le 3 M_W^4$ for every $i \ne 0$. -/
theorem integral_rowScoreY_pow_four_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n p : ℕ} (hp : p ≠ 0) {α : ℝ} (hα : 0 < α)
    {E : Fin n × Fin p → Ω → ℝ} (hE_meas : ∀ idx, Measurable (E idx))
    (hindep : iIndepFun E P) (hlaw : ∀ idx, HasLaw (E idx) (gaussianReal 0 1) P)
    (i : Fin n) (hi0 : i.1 ≠ 0) :
    ∫ ω, (rowScoreY α (fun i' j ↦ E (i', j) ω) i) ^ 4 ∂P ≤
      3 * ((1 + 2 / α) * (2 * Real.pi) ^ (-α / 2)) ^ 4 := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h ↦ by subst h; exact Fin.elim0 i
  let T₀ : Finset (Fin n × Fin p) := Finset.image (fun j : Fin p ↦ (⟨0, hn⟩, j)) Finset.univ
  have hmem (k : Fin p) : (⟨0, hn⟩, k) ∈ T₀ :=
    Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
  obtain ⟨ψv, hψv_m, hψv_eq⟩ := rowZeroUnitV_as_fn hn α T₀ hmem
  have hgw := measurable_gaussScoreW α
  have hmean : ∀ j : Fin p, ∫ ω, gaussScoreW α (E (i, j) ω) ∂P = 0 := fun j ↦
    (integral_comp_gaussianReal_eq (hlaw (i, j)) hgw).trans (integral_gaussScoreW_eq_zero (α := α))
  have h4 := integral_sum_mul_pow_four_le hindep hE_meas T₀ (row := fun j : Fin p ↦ (i, j))
    (fun j₁ j₂ h ↦ (Prod.ext_iff.mp h).2)
    (fun j hmem' ↦ by
      rcases Finset.mem_image.mp hmem' with ⟨k, _, hk⟩
      exact hi0 (congrArg Fin.val (Prod.ext_iff.mp hk).1.symm))
    hgw (abs_gaussScoreW_le hα) hmean
    (B := fun j ω ↦ rowZeroUnitV α (fun i' k ↦ E (i', k) ω) j)
    (fun j ↦ ⟨ψv j, hψv_m j, fun ω ↦ hψv_eq (fun t ↦ E t ω) j⟩)
    (S_B := 1) zero_le_one (fun ω ↦ (sum_sq_rowZeroUnitV hp α _).le)
  have heq : (fun ω ↦ (rowScoreY α (fun i' j ↦ E (i', j) ω) i) ^ 4) =
      fun ω ↦ (∑ j : Fin p, gaussScoreW α (E (i, j) ω) *
        rowZeroUnitV α (fun i' k ↦ E (i', k) ω) j) ^ 4 := funext fun ω ↦ by
    rw [rowScoreY_ne_zero α _ hi0]
  rw [heq]; simpa only [one_pow, mul_one] using h4

/-- Markov concentration bound for $\sum_{i} y_i^4 \ge n^{5/4}$. -/
theorem prob_sum_rowScoreY_pow_four_ge_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n p : ℕ} (hn : n ≠ 0) (hp : p ≠ 0) {α : ℝ} (hα : 0 < α)
    {E : Fin n × Fin p → Ω → ℝ} (hE_meas : ∀ idx, Measurable (E idx))
    (hindep : iIndepFun E P) (hlaw : ∀ idx, HasLaw (E idx) (gaussianReal 0 1) P) :
    let M_W := (1 + 2 / α) * (2 * Real.pi) ^ (-α / 2)
    P.real {ω | (n : ℝ) ^ ((5 : ℝ) / 4) ≤
      ∑ i : Fin n, (rowScoreY α (fun i' j ↦ E (i', j) ω) i) ^ 4} ≤
      3 * M_W ^ 4 * (n : ℝ) ^ (-(1 : ℝ) / 4) := by
  dsimp only
  let M_W := (1 + 2 / α) * (2 * Real.pi) ^ (-α / 2)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hn0 : 0 < n := Nat.pos_of_ne_zero hn
  have hgw := measurable_gaussScoreW α
  let T₀ : Finset (Fin n × Fin p) := Finset.image (fun j : Fin p ↦ (⟨0, hn0⟩, j)) Finset.univ
  have hmem (k : Fin p) : (⟨0, hn0⟩, k) ∈ T₀ :=
    Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
  obtain ⟨ψv, hψv_m, hψv_eq⟩ := rowZeroUnitV_as_fn hn0 α T₀ hmem
  have hv_m (j : Fin p) : Measurable (fun ω ↦ rowZeroUnitV α (fun i' k ↦ E (i', k) ω) j) := by
    rw [funext fun ω ↦ hψv_eq (fun t ↦ E t ω) j]
    exact (hψv_m j).comp (Measurable.of_eval fun t ↦ hE_meas t.1)
  have hy_m (i : Fin n) : Measurable (fun ω ↦ rowScoreY α (fun i' j ↦ E (i', j) ω) i) := by
    by_cases hi0 : i.1 = 0
    · rw [funext fun ω ↦ rowScoreY_zero α _ hi0]; exact measurable_const
    · simp_rw [show (fun ω ↦ rowScoreY α (fun i' j ↦ E (i', j) ω) i) =
          fun ω ↦ ∑ j : Fin p, gaussScoreW α (E (i, j) ω) *
            rowZeroUnitV α (fun i' k ↦ E (i', k) ω) j from
        funext fun ω ↦ rowScoreY_ne_zero α _ hi0]
      exact Finset.measurable_sum _ fun j _ ↦ (hgw.comp (hE_meas (i, j))).mul (hv_m j)
  have hy_bd (i : Fin n) (ω : Ω) :
      |rowScoreY α (fun i' j ↦ E (i', j) ω) i| ≤ (p : ℝ) * M_W := by
    rw [rowScoreY_def]; split_ifs with hi0
    · rw [abs_zero]; positivity
    · calc |∑ j : Fin p, gaussScoreW α (E (i, j) ω) *
              rowZeroUnitV α (fun i' k ↦ E (i', k) ω) j|
          ≤ ∑ j : Fin p, |gaussScoreW α (E (i, j) ω) *
              rowZeroUnitV α (fun i' k ↦ E (i', k) ω) j| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin p, M_W := Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul]
            have hv1 : |rowZeroUnitV α (fun i' k ↦ E (i', k) ω) j| ≤ 1 := by
              rw [← Real.sqrt_sq_eq_abs]
              exact Real.sqrt_le_one.mpr ((Finset.single_le_sum (f := fun k ↦
                (rowZeroUnitV α (fun i' k' ↦ E (i', k') ω) k) ^ 2) (fun _ _ ↦ sq_nonneg _)
                (Finset.mem_univ j)).trans (sum_sq_rowZeroUnitV hp α _).le)
            exact (mul_le_mul (abs_gaussScoreW_le hα _) hv1 (abs_nonneg _)
              (by positivity)).trans_eq (mul_one _)
        _ = (p : ℝ) * M_W := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hy4_int (i : Fin n) :
      Integrable (fun ω ↦ (rowScoreY α (fun i' j ↦ E (i', j) ω) i) ^ 4) P :=
    Integrable.of_bound ((hy_m i).pow_const 4).aestronglyMeasurable (((p : ℝ) * M_W) ^ 4)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hy_bd i ω) 4)
  let S : Ω → ℝ := fun ω ↦ ∑ i : Fin n, (rowScoreY α (fun i' j ↦ E (i', j) ω) i) ^ 4
  have hS_int : Integrable S P := integrable_finsetSum_energy _ fun i _ ↦ hy4_int i
  have hS_mean : ∫ ω, S ω ∂P ≤ (n : ℝ) * (3 * M_W ^ 4) := by
    calc ∫ ω, S ω ∂P
        = ∑ i : Fin n, ∫ ω, (rowScoreY α (fun i' j ↦ E (i', j) ω) i) ^ 4 ∂P :=
          integral_finsetSum_energy _ fun i _ ↦ hy4_int i
      _ ≤ ∑ _ : Fin n, 3 * M_W ^ 4 := Finset.sum_le_sum fun i _ ↦ by
          by_cases hi0 : i.1 = 0
          · simp_rw [rowScoreY_zero α _ hi0]; norm_num; positivity
          · exact integral_rowScoreY_pow_four_le hp hα hE_meas hindep hlaw i hi0
      _ = (n : ℝ) * (3 * M_W ^ 4) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hmk := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
    hS_int ((n : ℝ) ^ ((5 : ℝ) / 4))
  have h54 : (0 : ℝ) < (n : ℝ) ^ ((5 : ℝ) / 4) := Real.rpow_pos_of_pos hn_pos _
  rw [← le_div_iff₀' h54] at hmk
  refine hmk.trans ((div_le_div_of_nonneg_right hS_mean h54.le).trans_eq ?_)
  calc (n : ℝ) * (3 * M_W ^ 4) / (n : ℝ) ^ ((5 : ℝ) / 4)
      = 3 * M_W ^ 4 * ((n : ℝ) / (n : ℝ) ^ ((5 : ℝ) / 4)) := by ring
    _ = 3 * M_W ^ 4 * ((n : ℝ) ^ ((1 : ℝ) - (5 : ℝ) / 4)) := by
        rw [Real.rpow_sub hn_pos, Real.rpow_one]
    _ = 3 * M_W ^ 4 * (n : ℝ) ^ (-(1 : ℝ) / 4) := by congr 2; norm_num

/-- Exact second moment and pairwise orthogonality for `y_i^2 - c₂` (`i ≠ 0`), yielding the
concentration bound on `rowScoreEnergy`. -/
theorem prob_rowScoreEnergy_abs_diff_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n p : ℕ} (hn : 2 ≤ n) (hp : p ≠ 0) {α : ℝ} (hα : 0 < α)
    {E : Fin n × Fin p → Ω → ℝ} (hE_meas : ∀ idx, Measurable (E idx))
    (hindep : iIndepFun E P) (hlaw : ∀ idx, HasLaw (E idx) (gaussianReal 0 1) P)
    {ε : ℝ} (hε : 0 < ε) :
    let M_W := (1 + 2 / α) * (2 * Real.pi) ^ (-α / 2)
    let c₂ := gaussScoreW_const α
    P.real {ω | ε * ((n - 1 : ℕ) : ℝ) * c₂ ≤
      |rowScoreEnergy α (fun i j ↦ E (i, j) ω) - ((n - 1 : ℕ) : ℝ) * c₂|} ≤
      3 * M_W ^ 4 / (((n - 1 : ℕ) : ℝ) * c₂ ^ 2 * ε ^ 2) := by
  dsimp only
  let M_W := (1 + 2 / α) * (2 * Real.pi) ^ (-α / 2)
  let c₂ := gaussScoreW_const α
  have hc₂ : 0 < c₂ := gaussScoreW_const_pos (by linarith : -1 / 2 < α)
  have hn_pos : 0 < n := by omega
  have hgw := measurable_gaussScoreW α
  let T₀ : Finset (Fin n × Fin p) := Finset.image (fun j : Fin p ↦ (⟨0, hn_pos⟩, j)) Finset.univ
  have hmem (k : Fin p) : (⟨0, hn_pos⟩, k) ∈ T₀ :=
    Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
  obtain ⟨ψv, hψv_m, hψv_eq⟩ := rowZeroUnitV_as_fn hn_pos α T₀ hmem
  have hv_m (j : Fin p) : Measurable (fun ω ↦ rowZeroUnitV α (fun i' k ↦ E (i', k) ω) j) := by
    rw [funext fun ω ↦ hψv_eq (fun t ↦ E t ω) j]
    exact (hψv_m j).comp (Measurable.of_eval fun t ↦ hE_meas t.1)
  have hy_m (i : Fin n) : Measurable (fun ω ↦ rowScoreY α (fun i' j ↦ E (i', j) ω) i) := by
    by_cases hi0 : i.1 = 0
    · rw [funext fun ω ↦ rowScoreY_zero α _ hi0]; exact measurable_const
    · simp_rw [show (fun ω ↦ rowScoreY α (fun i' j ↦ E (i', j) ω) i) =
          fun ω ↦ ∑ j : Fin p, gaussScoreW α (E (i, j) ω) *
            rowZeroUnitV α (fun i' k ↦ E (i', k) ω) j from
        funext fun ω ↦ rowScoreY_ne_zero α _ hi0]
      exact Finset.measurable_sum _ fun j _ ↦ (hgw.comp (hE_meas (i, j))).mul (hv_m j)
  have hv_bd (j : Fin p) (ω : Ω) : |rowZeroUnitV α (fun i' k ↦ E (i', k) ω) j| ≤ 1 := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_one.mpr ((Finset.single_le_sum (f := fun k ↦
      (rowZeroUnitV α (fun i' k' ↦ E (i', k') ω) k) ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ j)).trans (sum_sq_rowZeroUnitV hp α _).le)
  have hy_bd (i : Fin n) (ω : Ω) :
      |rowScoreY α (fun i' j ↦ E (i', j) ω) i| ≤ (p : ℝ) * M_W := by
    rw [rowScoreY_def]; split_ifs with hi0
    · rw [abs_zero]; positivity
    · calc |∑ j : Fin p, gaussScoreW α (E (i, j) ω) *
              rowZeroUnitV α (fun i' k ↦ E (i', k) ω) j|
          ≤ ∑ j : Fin p, |gaussScoreW α (E (i, j) ω) *
              rowZeroUnitV α (fun i' k ↦ E (i', k) ω) j| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin p, M_W := Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul]
            exact (mul_le_mul (abs_gaussScoreW_le hα _) (hv_bd j ω) (abs_nonneg _)
              (by positivity)).trans_eq (mul_one _)
        _ = (p : ℝ) * M_W := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hW_mean (idx : Fin n × Fin p) : ∫ ω, gaussScoreW α (E idx ω) ∂P = 0 :=
    (integral_comp_gaussianReal_eq (hlaw idx) hgw).trans (integral_gaussScoreW_eq_zero (α := α))
  have hW_sq_mean (idx : Fin n × Fin p) : ∫ ω, (gaussScoreW α (E idx ω)) ^ 2 ∂P = c₂ :=
    (integral_comp_gaussianReal_eq (hlaw idx) (hgw.pow_const 2)).trans
      (integral_gaussScoreW_sq_eq (by linarith : -1 / 2 < α))
  let Z : Fin n → Ω → ℝ := fun i ω ↦ (rowScoreY α (fun i' j ↦ E (i', j) ω) i) ^ 2 - c₂
  let M_Z : ℝ := ((p : ℝ) * M_W) ^ 2 + c₂
  have hZ_m (i : Fin n) : Measurable (Z i) := ((hy_m i).pow_const 2).sub measurable_const
  have hZ_bd (i : Fin n) (ω : Ω) : |Z i ω| ≤ M_Z :=
    (abs_sub _ _).trans (add_le_add (by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hy_bd i ω) 2) (le_of_eq (abs_of_pos hc₂)))
  have hZ_int (i : Fin n) : Integrable (Z i) P :=
    Integrable.of_bound (hZ_m i).aestronglyMeasurable M_Z (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; exact hZ_bd i ω)
  have hy_cross_g (i : Fin n) (hi0 : i.1 ≠ 0) {g : Ω → ℝ}
      (U₀ : Finset (Fin n × Fin p)) (hT₀U : T₀ ⊆ U₀) (hU₀_disj : ∀ j : Fin p, (i, j) ∉ U₀)
      (ψg : (U₀ → ℝ) → ℝ) (hψg_m : Measurable ψg) (hψg_eq : ∀ ω, g ω = ψg fun t ↦ E t.1 ω)
      (Mg : ℝ) (hMg : ∀ ω, |g ω| ≤ Mg) :
      ∫ ω, (rowScoreY α (fun i' j ↦ E (i', j) ω) i) ^ 2 * g ω ∂P = c₂ * ∫ ω, g ω ∂P := by
    have hg_m : Measurable g := by
      rw [show g = fun ω ↦ ψg fun t ↦ E t.1 ω from funext hψg_eq]
      exact hψg_m.comp (Measurable.of_eval fun t ↦ hE_meas t.1)
    let T_ij (j₁ j₂ : Fin p) (ω : Ω) : ℝ :=
      gaussScoreW α (E (i, j₁) ω) * gaussScoreW α (E (i, j₂) ω) *
        (rowZeroUnitV α (fun i' m ↦ E (i', m) ω) j₁ *
         rowZeroUnitV α (fun i' m ↦ E (i', m) ω) j₂ * g ω)
    have hT_int (j₁ j₂ : Fin p) : Integrable (T_ij j₁ j₂) P := by
      have hm := (((hgw.comp (hE_meas (i, j₁))).mul (hgw.comp (hE_meas (i, j₂)))).mul
        (((hv_m j₁).mul (hv_m j₂)).mul hg_m))
      refine Integrable.of_bound hm.aestronglyMeasurable (M_W ^ 2 * Mg)
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs]
      dsimp only [T_ij]; rw [abs_mul, abs_mul, abs_mul, abs_mul]
      have h12 := mul_le_mul (abs_gaussScoreW_le hα (E (i, j₁) ω))
        (abs_gaussScoreW_le hα (E (i, j₂) ω)) (abs_nonneg _) (by positivity)
      have hvv := mul_le_mul (hv_bd j₁ ω) (hv_bd j₂ ω) (abs_nonneg _) zero_le_one
      have hvvg := mul_le_mul hvv (hMg ω) (abs_nonneg _) (by positivity)
      exact (mul_le_mul h12 hvvg (by positivity) (by positivity)).trans_eq (by ring)
    have heq_sum : (fun ω ↦ (rowScoreY α (fun i' j ↦ E (i', j) ω) i) ^ 2 * g ω) =
        fun ω ↦ ∑ j₁ : Fin p, ∑ j₂ : Fin p, T_ij j₁ j₂ ω := funext fun ω ↦ by
      simp only [rowScoreY_ne_zero α _ hi0, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
      dsimp only [T_ij]; ring
    have h_off (j₁ j₂ : Fin p) (hne : j₁ ≠ j₂) : ∫ ω, T_ij j₁ j₂ ω ∂P = 0 := by
      let S₁ : Finset (Fin n × Fin p) := {(i, j₁)}
      let U₁ : Finset (Fin n × Fin p) := U₀ ∪ {(i, j₂)}
      have hdisj : Disjoint S₁ U₁ := by
        rw [Finset.disjoint_singleton_left, Finset.mem_union, not_or]
        exact ⟨hU₀_disj j₁, fun h ↦ hne (Prod.ext_iff.mp (Finset.mem_singleton.mp h)).2⟩
      have hind := hindep.indepFun_finset S₁ U₁ hdisj hE_meas
      let gL : (S₁ → ℝ) → ℝ := fun f ↦ gaussScoreW α (f ⟨(i, j₁), Finset.mem_singleton_self _⟩)
      have hm_T0 : Measurable (fun (f : U₁ → ℝ) (t : T₀) ↦
          f ⟨t.1, Finset.mem_union_left _ (hT₀U t.2)⟩) :=
        Measurable.of_eval fun _ ↦ measurable_pi_apply _
      have hm_U0 : Measurable (fun (f : U₁ → ℝ) (t : U₀) ↦
          f ⟨t.1, Finset.mem_union_left _ t.2⟩) :=
        Measurable.of_eval fun _ ↦ measurable_pi_apply _
      let gR : (U₁ → ℝ) → ℝ := fun f ↦
        gaussScoreW α (f ⟨(i, j₂), Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩) *
          (ψv j₁ (fun t ↦ f ⟨t.1, Finset.mem_union_left _ (hT₀U t.2)⟩) *
           ψv j₂ (fun t ↦ f ⟨t.1, Finset.mem_union_left _ (hT₀U t.2)⟩) *
           ψg (fun t ↦ f ⟨t.1, Finset.mem_union_left _ t.2⟩))
      have hgL_m : Measurable gL := hgw.comp (measurable_pi_apply _)
      have hgR_m : Measurable gR := (hgw.comp (measurable_pi_apply _)).mul
        ((((hψv_m j₁).comp hm_T0).mul ((hψv_m j₂).comp hm_T0)).mul (hψg_m.comp hm_U0))
      have heq_f : T_ij j₁ j₂ = fun ω ↦ (gL ∘ fun ω (s : S₁) ↦ E s.1 ω) ω *
          (gR ∘ fun ω (u : U₁) ↦ E u.1 ω) ω := funext fun ω ↦ by
        dsimp [T_ij, Function.comp_def, gL, gR]
        rw [hψv_eq (fun t ↦ E t ω) j₁, hψv_eq (fun t ↦ E t ω) j₂, hψg_eq ω]; ring
      have hgL_w : (fun ω ↦ (gL ∘ fun ω (s : S₁) ↦ E s.1 ω) ω) =
          fun ω ↦ gaussScoreW α (E (i, j₁) ω) := rfl
      rw [heq_f, (hind.comp hgL_m hgR_m).integral_fun_mul_eq_mul_integral
        (hgw.comp (hE_meas (i, j₁))).aestronglyMeasurable
        (hgR_m.comp (Measurable.of_eval fun u ↦ hE_meas u.1)).aestronglyMeasurable,
        hgL_w, hW_mean (i, j₁), zero_mul]
    have h_diag (j : Fin p) :
        ∫ ω, T_ij j j ω ∂P =
          c₂ * ∫ ω, (rowZeroUnitV α (fun i' m ↦ E (i', m) ω) j) ^ 2 * g ω ∂P := by
      let S₁ : Finset (Fin n × Fin p) := {(i, j)}
      have hdisj : Disjoint S₁ U₀ := Finset.disjoint_singleton_left.mpr (hU₀_disj j)
      have hind := hindep.indepFun_finset S₁ U₀ hdisj hE_meas
      let gL : (S₁ → ℝ) → ℝ :=
        fun f ↦ (gaussScoreW α (f ⟨(i, j), Finset.mem_singleton_self _⟩)) ^ 2
      have hm_T0 : Measurable (fun (f : U₀ → ℝ) (t : T₀) ↦ f ⟨t.1, hT₀U t.2⟩) :=
        Measurable.of_eval fun _ ↦ measurable_pi_apply _
      let gR : (U₀ → ℝ) → ℝ := fun f ↦ (ψv j (fun t ↦ f ⟨t.1, hT₀U t.2⟩)) ^ 2 * ψg f
      have hgL_m : Measurable gL := (hgw.comp (measurable_pi_apply _)).pow_const 2
      have hgR_m : Measurable gR := (((hψv_m j).comp hm_T0).pow_const 2).mul hψg_m
      have heq_f : T_ij j j = fun ω ↦ (gL ∘ fun ω (s : S₁) ↦ E s.1 ω) ω *
          (gR ∘ fun ω (u : U₀) ↦ E u.1 ω) ω := funext fun ω ↦ by
        dsimp [T_ij, Function.comp_def, gL, gR]
        rw [hψv_eq (fun t ↦ E t ω) j, hψg_eq ω]; ring
      have heq_gR : (fun ω ↦ (gR ∘ fun ω (u : U₀) ↦ E u.1 ω) ω) =
          fun ω ↦ (rowZeroUnitV α (fun i' m ↦ E (i', m) ω) j) ^ 2 * g ω := funext fun ω ↦ by
        dsimp [Function.comp_def, gR]; rw [hψv_eq (fun t ↦ E t ω) j, hψg_eq ω]
      rw [heq_f, (hind.comp hgL_m hgR_m).integral_fun_mul_eq_mul_integral
        ((hgw.comp (hE_meas (i, j))).pow_const 2).aestronglyMeasurable
        (hgR_m.comp (Measurable.of_eval fun u ↦ hE_meas u.1)).aestronglyMeasurable,
        show (fun ω ↦ (gL ∘ fun ω (s : S₁) ↦ E s.1 ω) ω) =
          fun ω ↦ (gaussScoreW α (E (i, j) ω)) ^ 2 from rfl, hW_sq_mean (i, j), heq_gR]
    rw [heq_sum, integral_finsetSum_energy _ fun j₁ _ ↦
      integrable_finsetSum_energy _ fun j₂ _ ↦ hT_int j₁ j₂]
    simp_rw [integral_finsetSum_energy _ fun j₂ _ ↦ hT_int _ j₂]
    have hdiag_sum :
        (∑ j₁ : Fin p, ∑ j₂ : Fin p, ∫ ω, T_ij j₁ j₂ ω ∂P) =
          ∑ j : Fin p, c₂ * ∫ ω, (rowZeroUnitV α (fun i' m ↦ E (i', m) ω) j) ^ 2 * g ω ∂P := by
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      rw [Finset.sum_eq_single j₁ (fun j₂ _ hne ↦ h_off j₁ j₂ hne.symm)
        (fun hm ↦ absurd (Finset.mem_univ j₁) hm), h_diag j₁]
    rw [hdiag_sum, ← Finset.mul_sum]
    have hvg_int (j : Fin p) :
        Integrable (fun ω ↦ (rowZeroUnitV α (fun i' m ↦ E (i', m) ω) j) ^ 2 * g ω) P :=
      Integrable.of_bound (((hv_m j).pow_const 2).mul hg_m).aestronglyMeasurable Mg
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact (mul_le_mul (pow_le_one₀ (abs_nonneg _) (hv_bd j ω)) (hMg ω) (abs_nonneg _)
            zero_le_one).trans_eq (one_mul _))
    rw [← integral_finsetSum_energy _ fun j _ ↦ hvg_int j]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [← Finset.sum_mul, sum_sq_rowZeroUnitV hp α _, one_mul]
  have hZ_mean (i : Fin n) (hi0 : i.1 ≠ 0) : ∫ ω, Z i ω ∂P = 0 := by
    have hT₀_disj (j : Fin p) : (i, j) ∉ T₀ := fun h ↦ by
      rcases Finset.mem_image.mp h with ⟨m, _, hm⟩
      exact hi0 (congrArg Fin.val (Prod.ext_iff.mp hm).1.symm)
    have hy2 := hy_cross_g i hi0 (g := fun _ ↦ (1 : ℝ)) T₀ Finset.Subset.rfl hT₀_disj
      (fun _ ↦ 1) measurable_const (fun _ ↦ rfl) 1 (fun _ ↦ by norm_num)
    simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at hy2
    rw [show Z i = fun ω ↦ (rowScoreY α (fun i' j ↦ E (i', j) ω) i) ^ 2 - c₂ from rfl,
      integral_sub (Integrable.of_bound ((hy_m i).pow_const 2).aestronglyMeasurable
        (((p : ℝ) * M_W) ^ 2) (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hy_bd i ω) 2)) (integrable_const c₂),
      hy2, integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]
  have hZ_off (i k : Fin n) (hi0 : i.1 ≠ 0) (hk0 : k.1 ≠ 0) (hik : i ≠ k) :
      ∫ ω, Z i ω * Z k ω ∂P = 0 := by
    let U₀ := T₀ ∪ Finset.image (fun j : Fin p ↦ (k, j)) Finset.univ
    have hm_T0 : Measurable (fun (f : U₀ → ℝ) (t : T₀) ↦
        f ⟨t.1, Finset.mem_union_left _ t.2⟩) := Measurable.of_eval fun _ ↦ measurable_pi_apply _
    have hmem_k (j : Fin p) : (k, j) ∈ U₀ :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
    let ψZk (f : U₀ → ℝ) : ℝ :=
      (∑ j : Fin p, gaussScoreW α (f ⟨(k, j), hmem_k j⟩) *
        ψv j (fun t ↦ f ⟨t.1, Finset.mem_union_left _ t.2⟩)) ^ 2 - c₂
    have hψZk_m : Measurable ψZk :=
      ((Finset.measurable_sum _ fun j _ ↦
        (hgw.comp (measurable_pi_apply (⟨(k, j), hmem_k j⟩ : U₀))).mul
          ((hψv_m j).comp hm_T0)).pow_const 2).sub measurable_const
    have hψZk_eq : ∀ ω, Z k ω = ψZk fun t ↦ E t.1 ω := fun ω ↦ by
      dsimp only [Z, ψZk]; rw [rowScoreY_ne_zero α _ hk0]
      congr 2; exact Finset.sum_congr rfl fun j _ ↦ by rw [hψv_eq (fun t ↦ E t ω) j]
    have hU₀_disj (j : Fin p) : (i, j) ∉ U₀ := fun h ↦ by
      rw [Finset.mem_union] at h
      rcases h with h | h
      · rcases Finset.mem_image.mp h with ⟨m, _, hm⟩
        exact hi0 (congrArg Fin.val (Prod.ext_iff.mp hm).1.symm)
      · rcases Finset.mem_image.mp h with ⟨m, _, hm⟩
        exact hik (Prod.ext_iff.mp hm).1.symm
    have hyZ := hy_cross_g i hi0 (g := Z k) U₀ Finset.subset_union_left hU₀_disj
      ψZk hψZk_m hψZk_eq M_Z (hZ_bd k)
    have hZ_int_prod :
        Integrable (fun ω ↦ (rowScoreY α (fun i' j ↦ E (i', j) ω) i) ^ 2 * Z k ω) P :=
      Integrable.of_bound (((hy_m i).pow_const 2).mul (hZ_m k)).aestronglyMeasurable
        (((p : ℝ) * M_W) ^ 2 * M_Z) (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hy_bd i ω) 2) (hZ_bd k ω)
            (abs_nonneg _) (by positivity))
    have heq_sub : (fun ω ↦ Z i ω * Z k ω) =
        fun ω ↦ (rowScoreY α (fun i' j ↦ E (i', j) ω) i) ^ 2 * Z k ω - c₂ * Z k ω :=
      funext fun ω ↦ by dsimp [Z]; ring
    rw [heq_sub, integral_sub hZ_int_prod ((hZ_int k).const_mul c₂), integral_const_mul,
      hyZ, hZ_mean k hk0, mul_zero, sub_self]
  let idxNz := Finset.univ.filter fun i : Fin n ↦ i.1 ≠ 0
  have hcard : (idxNz.card : ℝ) = ((n - 1 : ℕ) : ℝ) := by
    have hfilt : idxNz = Finset.univ.erase ⟨0, hn_pos⟩ := by
      ext i; simp only [idxNz, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        ne_eq, Fin.ext_iff, and_true]
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hZ_sq_le (i : Fin n) (hi : i ∈ idxNz) : ∫ ω, (Z i ω) ^ 2 ∂P ≤ 3 * M_W ^ 4 := by
    have hi0 : i.1 ≠ 0 := (Finset.mem_filter.mp hi).2
    have h4 := integral_rowScoreY_pow_four_le hp hα hE_meas hindep hlaw i hi0
    have hy4_i : Integrable (fun ω ↦ (rowScoreY α (fun i' j ↦ E (i', j) ω) i) ^ 4) P :=
      Integrable.of_bound ((hy_m i).pow_const 4).aestronglyMeasurable (((p : ℝ) * M_W) ^ 4)
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hy_bd i ω) 4)
    have hy2_i : Integrable (fun ω ↦ (rowScoreY α (fun i' j ↦ E (i', j) ω) i) ^ 2) P :=
      Integrable.of_bound ((hy_m i).pow_const 2).aestronglyMeasurable (((p : ℝ) * M_W) ^ 2)
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hy_bd i ω) 2)
    have hy2_m : ∫ ω, (rowScoreY α (fun i' j ↦ E (i', j) ω) i) ^ 2 ∂P = c₂ := by
      have h0 := hZ_mean i hi0
      rw [show Z i = fun ω ↦ (rowScoreY α (fun i' j ↦ E (i', j) ω) i) ^ 2 - c₂ from rfl,
        integral_sub hy2_i (integrable_const c₂), integral_const, probReal_univ, smul_eq_mul,
        one_mul] at h0
      linarith
    have heq : (fun ω ↦ (Z i ω) ^ 2) = fun ω ↦
        ((rowScoreY α (fun i' j ↦ E (i', j) ω) i) ^ 4 -
          2 * c₂ * (rowScoreY α (fun i' j ↦ E (i', j) ω) i) ^ 2) + c₂ ^ 2 :=
      funext fun ω ↦ by dsimp [Z]; ring
    have h42_i : Integrable (fun ω ↦ (rowScoreY α (fun i' j ↦ E (i', j) ω) i) ^ 4 -
        2 * c₂ * (rowScoreY α (fun i' j ↦ E (i', j) ω) i) ^ 2) P :=
      hy4_i.sub (hy2_i.const_mul _)
    have hy2_c :
        Integrable (fun ω ↦ 2 * c₂ * (rowScoreY α (fun i' j ↦ E (i', j) ω) i) ^ 2) P :=
      hy2_i.const_mul _
    rw [heq, integral_add h42_i (integrable_const _), integral_sub hy4_i hy2_c,
      integral_const_mul, hy2_m, integral_const, probReal_univ, smul_eq_mul, one_mul]
    nlinarith [sq_nonneg c₂]
  let S : Ω → ℝ := fun ω ↦ ∑ i ∈ idxNz, Z i ω
  have hZ_prod_int (a b : Fin n) : Integrable (fun ω ↦ Z a ω * Z b ω) P :=
    Integrable.of_bound ((hZ_m a).mul (hZ_m b)).aestronglyMeasurable (M_Z ^ 2)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (hZ_bd a ω) (hZ_bd b ω) (abs_nonneg _)
          ((abs_nonneg _).trans (hZ_bd a ω))).trans_eq (sq M_Z).symm)
  have hS_sq_int : Integrable (fun ω ↦ (S ω) ^ 2) P := by
    have heq : (fun ω ↦ (S ω) ^ 2) = fun ω ↦ ∑ a ∈ idxNz, ∑ b ∈ idxNz, Z a ω * Z b ω :=
      funext fun ω ↦ by
        dsimp [S]; rw [sq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.mul_sum _ _ _
    rw [heq]; exact integrable_finsetSum_energy _ fun a _ ↦ integrable_finsetSum_energy _ fun b _ ↦
      hZ_prod_int a b
  have hS_sq_mean : ∫ ω, (S ω) ^ 2 ∂P ≤ ((n - 1 : ℕ) : ℝ) * (3 * M_W ^ 4) := by
    have heq : (fun ω ↦ (S ω) ^ 2) = fun ω ↦ ∑ a ∈ idxNz, ∑ b ∈ idxNz, Z a ω * Z b ω :=
      funext fun ω ↦ by
        dsimp [S]; rw [sq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.mul_sum _ _ _
    rw [heq, integral_finsetSum_energy _ fun a _ ↦ integrable_finsetSum_energy _ fun b _ ↦
      hZ_prod_int a b]
    simp_rw [integral_finsetSum_energy _ fun b _ ↦ hZ_prod_int _ b]
    have hdiag (a : Fin n) (ha : a ∈ idxNz) :
        (∑ b ∈ idxNz, ∫ ω, Z a ω * Z b ω ∂P) ≤ 3 * M_W ^ 4 := by
      rw [Finset.sum_eq_single a (fun b hb hba ↦ hZ_off a b (Finset.mem_filter.mp ha).2
        (Finset.mem_filter.mp hb).2 hba.symm) (fun hm ↦ absurd ha hm)]
      simp_rw [← sq]; exact hZ_sq_le a ha
    refine (Finset.sum_le_sum hdiag).trans_eq ?_
    simp only [Finset.sum_const, nsmul_eq_mul, hcard]
  have hS_eq (ω : Ω) :
      S ω = rowScoreEnergy α (fun i j ↦ E (i, j) ω) - ((n - 1 : ℕ) : ℝ) * c₂ := by
    have h0_split : rowScoreEnergy α (fun i j ↦ E (i, j) ω) =
        ∑ i ∈ idxNz, (rowScoreY α (fun i' j ↦ E (i', j) ω) i) ^ 2 := by
      rw [rowScoreEnergy_def, ← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (p := fun i : Fin n ↦ i.1 ≠ 0)]
      have hz0 : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i.1 ≠ 0),
          (rowScoreY α (fun i' j ↦ E (i', j) ω) i) ^ 2) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hi0 : i.1 = 0 := not_ne_iff.mp (Finset.mem_filter.mp hi).2
          rw [rowScoreY_zero α _ hi0]; norm_num
      rw [hz0, add_zero]
    rw [h0_split]; dsimp [S, Z]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
  have hnm1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hthresh : (0 : ℝ) < ε * ((n - 1 : ℕ) : ℝ) * c₂ := by positivity
  have hsub : {ω | ε * ((n - 1 : ℕ) : ℝ) * c₂ ≤
      |rowScoreEnergy α (fun i j ↦ E (i, j) ω) - ((n - 1 : ℕ) : ℝ) * c₂|} ⊆
      {ω | (ε * ((n - 1 : ℕ) : ℝ) * c₂) ^ 2 ≤ (S ω) ^ 2} := by
    intro ω hω; rw [Set.mem_ofPred_eq] at hω ⊢
    calc (ε * ((n - 1 : ℕ) : ℝ) * c₂) ^ 2 ≤ |S ω| ^ 2 :=
          pow_le_pow_left₀ hthresh.le (hS_eq ω ▸ hω) 2
      _ = (S ω) ^ 2 := sq_abs _
  have hmk := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun ω ↦ sq_nonneg (S ω))
    hS_sq_int ((ε * ((n - 1 : ℕ) : ℝ) * c₂) ^ 2)
  refine (measureReal_mono hsub (measure_ne_top P _)).trans ?_
  rw [← le_div_iff₀' (sq_pos_of_pos hthresh)] at hmk
  refine (hmk.trans (div_le_div_of_nonneg_right hS_sq_mean (sq_pos_of_pos hthresh).le)).trans_eq ?_
  change (((n - 1 : ℕ) : ℝ) * (3 * M_W ^ 4)) / (ε * ((n - 1 : ℕ) : ℝ) * c₂) ^ 2 =
    3 * M_W ^ 4 / (((n - 1 : ℕ) : ℝ) * c₂ ^ 2 * ε ^ 2)
  field_simp [hnm1.ne', hc₂.ne', hε.ne']

/-- Explicit-bound union concentration bound on row-wise quadratic score residuals
$\left|\sum_j q_\alpha(E_{ij}) v_j^2\right| < p^{-1/8}$ for all $i \ne 0$ on
$\{S_v \ge \frac{1}{2} p c_2(\alpha)\}$. -/
theorem prob_exists_rowResidual_ge_le_of_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n p : ℕ} (hn : n ≠ 0) (hp : p ≠ 0) {α : ℝ} (hα : 0 < α)
    {E : Fin n × Fin p → Ω → ℝ} (hE_meas : ∀ idx, Measurable (E idx))
    (hindep : iIndepFun E P) (hlaw : ∀ idx, HasLaw (E idx) (gaussianReal 0 1) P)
    {M_Q : ℝ} (hM_Q : 0 < M_Q) (hQ_bd : ∀ z : ℝ, |gaussScoreQ α z| ≤ M_Q) :
    let M_W := (1 + 2 / α) * (2 * Real.pi) ^ (-α / 2)
    let c₂ := gaussScoreW_const α
    P.real {ω | (1 / 2 : ℝ) * (p : ℝ) * c₂ ≤ rowZeroEnergy α (fun i j ↦ E (i, j) ω) ∧
      ∃ i : Fin n, i.1 ≠ 0 ∧ (p : ℝ) ^ (-(1 : ℝ) / 8) ≤
        |∑ j : Fin p, gaussScoreQ α (E (i, j) ω) *
          (rowZeroUnitV α (fun i' k ↦ E (i', k) ω) j) ^ 2|} ≤
      (12 * M_Q ^ 4 * M_W ^ 4 / c₂ ^ 2) * (n : ℝ) * (p : ℝ) ^ (-(3 : ℝ) / 2) := by
  let M_W := (1 + 2 / α) * (2 * Real.pi) ^ (-α / 2)
  let c₂ := gaussScoreW_const α
  have hc₂ : 0 < c₂ := gaussScoreW_const_pos (by linarith : -1 / 2 < α)
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)
  let T₀ : Finset (Fin n × Fin p) := Finset.image (fun j : Fin p ↦ (⟨0, hn_pos⟩, j)) Finset.univ
  have hmem (k : Fin p) : (⟨0, hn_pos⟩, k) ∈ T₀ :=
    Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
  obtain ⟨ψB, hψB_m, hψB_eq⟩ := rowZeroUnitV_sq_on_good_as_fn hn_pos α T₀ hmem
  have hgq := measurable_gaussScoreQ α
  have hq_mean (idx : Fin n × Fin p) : ∫ ω, gaussScoreQ α (E idx ω) ∂P = 0 :=
    (integral_comp_gaussianReal_eq (hlaw idx) hgq).trans
      (integral_gaussScoreQ_eq_zero (by linarith : -1 < α))
  let S_B : ℝ := 2 * M_W ^ 2 / ((p : ℝ) * c₂)
  have hS_B : 0 ≤ S_B := by dsimp [S_B]; positivity
  let B (j : Fin p) (ω : Ω) : ℝ :=
    if (1 / 2 : ℝ) * (p : ℝ) * gaussScoreW_const α ≤
        rowZeroEnergy α (fun i' k ↦ E (i', k) ω) then
      (rowZeroUnitV α (fun i' k ↦ E (i', k) ω) j) ^ 2
    else 0
  have hB_sum (ω : Ω) : ∑ j : Fin p, (B j ω) ^ 2 ≤ S_B := by
    by_cases hg0 : (1 / 2 : ℝ) * (p : ℝ) * gaussScoreW_const α ≤
        rowZeroEnergy α (fun i' k ↦ E (i', k) ω)
    · have hsv_pos : 0 < rowZeroEnergy α (fun i' k ↦ E (i', k) ω) :=
        lt_of_lt_of_le (by positivity) hg0
      have hv2 (j : Fin p) : (rowZeroUnitV α (fun i' k ↦ E (i', k) ω) j) ^ 2 ≤ S_B := by
        rw [rowZeroUnitV_eq_of_pos hn_pos _ _ hsv_pos j, div_pow, Real.sq_sqrt hsv_pos.le]
        have hnum : (gaussScoreW α (E (⟨0, hn_pos⟩, j) ω)) ^ 2 ≤ M_W ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_gaussScoreW_le hα _) 2
        refine (div_le_div₀ (by positivity) hnum (by positivity) hg0).trans_eq ?_
        dsimp [S_B, c₂]; field_simp [hp_pos.ne', hc₂.ne']
      have hterm (j : Fin p) :
          (B j ω) ^ 2 ≤ S_B * (rowZeroUnitV α (fun i' k ↦ E (i', k) ω) j) ^ 2 := by
        dsimp only [B]; simp only [hg0, ↓reduceIte]; rw [sq]
        exact mul_le_mul_of_nonneg_right (hv2 j) (sq_nonneg _)
      exact (Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq (by
        rw [← Finset.mul_sum, sum_sq_rowZeroUnitV hp α _, mul_one])
    · have hz (j : Fin p) : B j ω = 0 := by dsimp [B]; simp only [hg0, ↓reduceIte]
      simp_rw [hz, sq, mul_zero, Finset.sum_const_zero]; exact hS_B
  have hi_prob (i : Fin n) (hi0 : i.1 ≠ 0) :
      P.real {ω | (1 / 2 : ℝ) * (p : ℝ) * c₂ ≤ rowZeroEnergy α (fun i' k ↦ E (i', k) ω) ∧
        (p : ℝ) ^ (-(1 : ℝ) / 8) ≤ |∑ j : Fin p, gaussScoreQ α (E (i, j) ω) *
          (rowZeroUnitV α (fun i' k ↦ E (i', k) ω) j) ^ 2|} ≤
        (12 * M_Q ^ 4 * M_W ^ 4 / c₂ ^ 2) * (p : ℝ) ^ (-(3 : ℝ) / 2) := by
    let R : Ω → ℝ := fun ω ↦ ∑ j : Fin p, gaussScoreQ α (E (i, j) ω) * B j ω
    have h4 := integral_sum_mul_pow_four_le hindep hE_meas T₀ (row := fun j : Fin p ↦ (i, j))
      (fun j₁ j₂ h ↦ (Prod.ext_iff.mp h).2)
      (fun j hmem' ↦ by
        rcases Finset.mem_image.mp hmem' with ⟨k, _, hk⟩
        exact hi0 (congrArg Fin.val (Prod.ext_iff.mp hk).1.symm))
      hgq hQ_bd (fun j ↦ hq_mean (i, j))
      (B := B) (fun j ↦ ⟨ψB j, hψB_m j, fun ω ↦ hψB_eq (fun t ↦ E t ω) j⟩) hS_B hB_sum
    have hB_m (j : Fin p) : Measurable (B j) := by
      dsimp only [B]
      rw [funext fun ω ↦ hψB_eq (fun t ↦ E t ω) j]
      exact (hψB_m j).comp (Measurable.of_eval fun t ↦ hE_meas t.1)
    have hR_m : Measurable R := Finset.measurable_sum _ fun j _ ↦
      (hgq.comp (hE_meas (i, j))).mul (hB_m j)
    have hR_bd (ω : Ω) : |R ω| ≤ (p : ℝ) * M_Q := by
      calc |R ω| ≤ ∑ j : Fin p, |gaussScoreQ α (E (i, j) ω) * B j ω| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin p, M_Q := Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul]
            have hB1 : |B j ω| ≤ 1 := by
              dsimp only [B]; split_ifs
              · rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
                have h1 : |rowZeroUnitV α (fun i' k ↦ E (i', k) ω) j| ≤ 1 := by
                  rw [← Real.sqrt_sq_eq_abs]
                  exact Real.sqrt_le_one.mpr ((Finset.single_le_sum (f := fun k ↦
                    (rowZeroUnitV α (fun i' k' ↦ E (i', k') ω) k) ^ 2) (fun _ _ ↦ sq_nonneg _)
                    (Finset.mem_univ j)).trans (sum_sq_rowZeroUnitV hp α _).le)
                exact pow_le_one₀ (abs_nonneg _) h1
              · rw [abs_zero]; exact zero_le_one
            exact (mul_le_mul (hQ_bd _) hB1 (abs_nonneg _) hM_Q.le).trans_eq (mul_one _)
        _ = (p : ℝ) * M_Q := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hR4_int : Integrable (fun ω ↦ (R ω) ^ 4) P :=
      Integrable.of_bound (hR_m.pow_const 4).aestronglyMeasurable (((p : ℝ) * M_Q) ^ 4)
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hR_bd ω) 4)
    have hsub : {ω | (1 / 2 : ℝ) * (p : ℝ) * c₂ ≤ rowZeroEnergy α (fun i' k ↦ E (i', k) ω) ∧
        (p : ℝ) ^ (-(1 : ℝ) / 8) ≤ |∑ j : Fin p, gaussScoreQ α (E (i, j) ω) *
          (rowZeroUnitV α (fun i' k ↦ E (i', k) ω) j) ^ 2|} ⊆
        {ω | (p : ℝ) ^ (-(1 : ℝ) / 2) ≤ (R ω) ^ 4} := by
      intro ω hω; rw [Set.mem_ofPred_eq] at hω ⊢
      have hReq : R ω = ∑ j : Fin p, gaussScoreQ α (E (i, j) ω) *
          (rowZeroUnitV α (fun i' k ↦ E (i', k) ω) j) ^ 2 := by
        dsimp [R, B]; exact Finset.sum_congr rfl fun j _ ↦ by
          have hg0 : (1 / 2 : ℝ) * (p : ℝ) * gaussScoreW_const α ≤
              rowZeroEnergy α (fun i' k ↦ E (i', k) ω) := hω.1
          simp only [hg0, ↓reduceIte]
      have h4_pow : ((p : ℝ) ^ (-(1 : ℝ) / 8)) ^ 4 = (p : ℝ) ^ (-(1 : ℝ) / 2) := by
        rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hp_pos.le]; congr 1; norm_num
      have hR4 : |R ω| ^ 4 = (R ω) ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
      rw [← h4_pow, ← hR4, hReq]
      exact pow_le_pow_left₀ (Real.rpow_nonneg hp_pos.le _) hω.2 4
    have hmk := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ ↦ by positivity)
      hR4_int ((p : ℝ) ^ (-(1 : ℝ) / 2))
    have hpm12 : 0 < (p : ℝ) ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos hp_pos _
    rw [← le_div_iff₀' hpm12] at hmk
    refine (measureReal_mono hsub (measure_ne_top P _)).trans
      ((hmk.trans (div_le_div_of_nonneg_right h4 hpm12.le)).trans_eq ?_)
    dsimp [S_B]
    have hpp : (p : ℝ) ^ (2 : ℝ) * (p : ℝ) ^ (-(1 : ℝ) / 2) = (p : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [← Real.rpow_add hp_pos]; congr 1; norm_num
    have hp32 : ((p : ℝ) ^ ((3 : ℝ) / 2))⁻¹ = (p : ℝ) ^ (-(3 : ℝ) / 2) := by
      rw [← Real.rpow_neg hp_pos.le]; congr 1; ring
    calc 3 * M_Q ^ 4 * (2 * M_W ^ 2 / ((p : ℝ) * c₂)) ^ 2 / (p : ℝ) ^ (-(1 : ℝ) / 2)
        = (12 * M_Q ^ 4 * M_W ^ 4 / c₂ ^ 2) *
            (((p : ℝ) ^ (2 : ℝ) * (p : ℝ) ^ (-(1 : ℝ) / 2))⁻¹) := by
          rw [Real.rpow_two]; field_simp [hp_pos.ne', hc₂.ne']; ring
      _ = (12 * M_Q ^ 4 * M_W ^ 4 / c₂ ^ 2) * (p : ℝ) ^ (-(3 : ℝ) / 2) := by rw [hpp, hp32]
  let B_i (i : Fin n) : Set Ω :=
    if i.1 = 0 then ∅ else
      {ω | (1 / 2 : ℝ) * (p : ℝ) * c₂ ≤ rowZeroEnergy α (fun i' k ↦ E (i', k) ω) ∧
        (p : ℝ) ^ (-(1 : ℝ) / 8) ≤ |∑ j : Fin p, gaussScoreQ α (E (i, j) ω) *
          (rowZeroUnitV α (fun i' k ↦ E (i', k) ω) j) ^ 2|}
  have hsub_u :
      {ω | (1 / 2 : ℝ) * (p : ℝ) * c₂ ≤ rowZeroEnergy α (fun i j ↦ E (i, j) ω) ∧
        ∃ i : Fin n, i.1 ≠ 0 ∧ (p : ℝ) ^ (-(1 : ℝ) / 8) ≤
          |∑ j : Fin p, gaussScoreQ α (E (i, j) ω) *
            (rowZeroUnitV α (fun i' k ↦ E (i', k) ω) j) ^ 2|} ⊆ ⋃ i : Fin n, B_i i := by
    rintro ω ⟨h1, i, hi0, h2⟩
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    dsimp [B_i]; simp only [hi0, ↓reduceIte]; exact ⟨h1, h2⟩
  refine ((measureReal_mono hsub_u (measure_ne_top P _)).trans
    (measureReal_iUnion_fintype_le B_i)).trans ?_
  have hsum_le : (∑ i : Fin n, P.real (B_i i)) ≤
      ∑ _ : Fin n, (12 * M_Q ^ 4 * M_W ^ 4 / c₂ ^ 2) * (p : ℝ) ^ (-(3 : ℝ) / 2) :=
    Finset.sum_le_sum fun i _ ↦ by
      dsimp [B_i]; split_ifs with hi0
      · simp only [measureReal_empty]; positivity
      · exact hi_prob i hi0
  refine hsum_le.trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Union concentration bound on row-wise quadratic score residuals
$\left|\sum_j q_\alpha(E_{ij}) v_j^2\right| < p^{-1/8}$ for all $i \ne 0$ on
$\{S_v \ge \frac{1}{2} p c_2(\alpha)\}$. -/
theorem prob_exists_rowResidual_ge_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n p : ℕ} (hn : n ≠ 0) (hp : p ≠ 0) {α : ℝ} (hα : 0 < α)
    {E : Fin n × Fin p → Ω → ℝ} (hE_meas : ∀ idx, Measurable (E idx))
    (hindep : iIndepFun E P) (hlaw : ∀ idx, HasLaw (E idx) (gaussianReal 0 1) P) :
    let M_W := (1 + 2 / α) * (2 * Real.pi) ^ (-α / 2)
    let c₂ := gaussScoreW_const α
    ∃ M_Q : ℝ, 0 < M_Q ∧
      P.real {ω | (1 / 2 : ℝ) * (p : ℝ) * c₂ ≤ rowZeroEnergy α (fun i j ↦ E (i, j) ω) ∧
        ∃ i : Fin n, i.1 ≠ 0 ∧ (p : ℝ) ^ (-(1 : ℝ) / 8) ≤
          |∑ j : Fin p, gaussScoreQ α (E (i, j) ω) *
            (rowZeroUnitV α (fun i' k ↦ E (i', k) ω) j) ^ 2|} ≤
        (12 * M_Q ^ 4 * M_W ^ 4 / c₂ ^ 2) * (n : ℝ) * (p : ℝ) ^ (-(3 : ℝ) / 2) := by
  obtain ⟨M_Q, hM_Q, hQ_bd⟩ := exists_bound_gaussScoreQ hα
  exact ⟨M_Q, hM_Q,
    prob_exists_rowResidual_ge_le_of_bound hn hp hα hE_meas hindep hlaw hM_Q hQ_bd⟩

end Papers.arxiv_2510_19583
