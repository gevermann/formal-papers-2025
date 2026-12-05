module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melanie Birke, Tim Greger, "Bias Reduction
   for nonparametric Estimators applied to functional Data Analysis", arXiv:2511.16389 (v1),
   https://arxiv.org/abs/2511.16389. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_16389.AsymptoticNormalityHelpers
public import Papers.arxiv_2511_16389.UniformConcentration

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Probability.Independence.Integration

/-!
# Helper Lemmas for Asymptotic Variance of Bias-Reduced Functional Estimators

This module proves the leave-one-out Bernstein denominator replacement lemma and the conditional
variance main-term convergence (`condVar_term_tendsto`) used in the proof of Theorem 3.8 /
Appendix Theorem 3.7 (`\label{TheoVar}`) of Melanie Birke and Tim Greger, *Bias Reduction for
nonparametric Estimators applied to functional Data Analysis* (`arXiv:2511.16389v1`), under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2511.16389».tendsto_poly_mul_exp_neg_atTop`: polynomial-times-exponential decay
  along sequences tending to `+∞`.
- `Papers.«arxiv-2511.16389».variance_le_integral_sub_sq`: variance optimality of the mean
  ($\mathrm{Var}(Z) \le \mathbb{E}[(Z - c)^2]$).
- `Papers.«arxiv-2511.16389».sum_sq_fin_le`: finite Cauchy-Schwarz bound
  $(\sum_{i=1}^B v_i)^2 \le B \sum_{i=1}^B v_i^2$.
- `Papers.«arxiv-2511.16389».condVar_term_tendsto`: convergence of the normalized conditional
  variance term to `asymNormVarFactor K τ₀ C g` (Appendix A.2, lines 808--854).
-/

public section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped Asymptotics ENNReal NNReal

namespace Papers.arxiv_2511_16389

section Helpers

private lemma tendsto_sum_finset' {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using tendsto_const_nhds
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma exp_neg_mul_le_inv {x : ℝ} (hx : 0 < x) :
    Real.exp (-x) ≤ x⁻¹ ∧ x * Real.exp (-x) ≤ 1 := by
  have h1 : x ≤ Real.exp x := (lt_add_one x).le.trans (Real.add_one_le_exp x)
  rw [Real.exp_neg]
  exact ⟨inv_anti₀ hx h1, (mul_inv_le_iff₀ (Real.exp_pos x)).mpr (by simpa using h1)⟩

/-- Polynomial-times-exponential decay along any sequence tending to `+∞`. -/
theorem tendsto_poly_mul_exp_neg_atTop {c : ℝ} (hc : 0 < c) {u : ℕ → ℝ}
    (hu : Tendsto u atTop atTop) :
    Tendsto (fun n ↦ Real.exp (-(c * u n))) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ u n * Real.exp (-(c * u n))) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ u n ^ 2 * Real.exp (-(c * u n))) atTop (𝓝 0) := by
  have hcu : Tendsto (fun n ↦ c * u n) atTop atTop := Tendsto.const_mul_atTop hc hu
  have hinv : Tendsto (fun n ↦ (c * u n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hcu
  have hpos : ∀ᶠ n in atTop, 0 < u n := hu.eventually (Filter.eventually_gt_atTop (1 : ℝ)) |>.mono
    fun _ h ↦ zero_lt_one.trans h
  refine ⟨?_, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv
      (.of_forall fun _ ↦ (Real.exp_pos _).le) ?_
    filter_upwards [hpos] with n hun
    exact (exp_neg_mul_le_inv (mul_pos hc hun)).1
  · have hup : Tendsto (fun n ↦ (4 / c) * (c * u n)⁻¹) atTop (𝓝 0) := by
      simpa using hinv.const_mul (4 / c)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (hpos.mono fun _ hun ↦ mul_nonneg hun.le (Real.exp_pos _).le) ?_
    filter_upwards [hpos] with n hun
    have hx : 0 < c * u n / 2 := by positivity
    obtain ⟨he1, he2⟩ := exp_neg_mul_le_inv hx
    have hsplit : u n * Real.exp (-(c * u n)) =
        (2 / c) * ((c * u n / 2) * Real.exp (-(c * u n / 2))) *
          Real.exp (-(c * u n / 2)) := by
      have hexp : Real.exp (-(c * u n / 2)) * Real.exp (-(c * u n / 2)) =
          Real.exp (-(c * u n)) := by rw [← Real.exp_add]; congr 1; ring
      calc u n * Real.exp (-(c * u n))
          = (2 / c) * (c * u n / 2) *
              (Real.exp (-(c * u n / 2)) * Real.exp (-(c * u n / 2))) := by
            rw [hexp]; field_simp [hc.ne']
        _ = _ := by ring
    rw [hsplit]
    calc (2 / c) * ((c * u n / 2) * Real.exp (-(c * u n / 2))) *
            Real.exp (-(c * u n / 2))
        ≤ (2 / c) * 1 * (c * u n / 2)⁻¹ := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left he2 (by positivity)) he1
            (Real.exp_pos _).le (by positivity)
      _ = (4 / c) * (c * u n)⁻¹ := by field_simp [hc.ne', hun.ne']; ring
  · have hup : Tendsto (fun n ↦ (27 / c ^ 2) * (c * u n)⁻¹) atTop (𝓝 0) := by
      simpa using hinv.const_mul (27 / c ^ 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) ?_
    filter_upwards [hpos] with n hun
    have hx : 0 < c * u n / 3 := by positivity
    obtain ⟨he1, he2⟩ := exp_neg_mul_le_inv hx
    have hsplit : u n ^ 2 * Real.exp (-(c * u n)) =
        (9 / c ^ 2) * ((c * u n / 3) * Real.exp (-(c * u n / 3))) ^ 2 *
          Real.exp (-(c * u n / 3)) := by
      have hexp : Real.exp (-(c * u n / 3)) ^ 2 * Real.exp (-(c * u n / 3)) =
          Real.exp (-(c * u n)) := by
        rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      calc u n ^ 2 * Real.exp (-(c * u n))
          = (9 / c ^ 2) * (c * u n / 3) ^ 2 *
              (Real.exp (-(c * u n / 3)) ^ 2 * Real.exp (-(c * u n / 3))) := by
            rw [hexp]; field_simp [hc.ne']; ring
        _ = _ := by ring
    rw [hsplit]
    have hsq1 : ((c * u n / 3) * Real.exp (-(c * u n / 3))) ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (by positivity) he2 2
    calc (9 / c ^ 2) * ((c * u n / 3) * Real.exp (-(c * u n / 3))) ^ 2 *
            Real.exp (-(c * u n / 3))
        ≤ (9 / c ^ 2) * 1 * (c * u n / 3)⁻¹ := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hsq1 (by positivity)) he1
            (Real.exp_pos _).le (by positivity)
      _ = (27 / c ^ 2) * (c * u n)⁻¹ := by field_simp [hc.ne', hun.ne']; ring

/-- Second-moment optimality of the expectation: `Var[Z; P] ≤ ∫ ω, (Z ω - c) ^ 2 ∂P`. -/
theorem variance_le_integral_sub_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : MemLp Z 2 P) (c : ℝ) :
    Var[Z; P] ≤ ∫ ω, (Z ω - c) ^ 2 ∂P := by
  let Z' : Ω → ℝ := fun ω ↦ Z ω - c
  have hZ' : MemLp Z' 2 P := hZ.sub (memLp_const c)
  have hmean : ∫ ω, Z' ω ∂P = (∫ ω, Z ω ∂P) - c := by
    dsimp [Z']
    rw [integral_sub (hZ.integrable one_le_two) (integrable_const c), integral_const,
      probReal_univ, one_smul]
  have hcent : (fun ω ↦ (Z ω - ∫ x, Z x ∂P) ^ 2) = fun ω ↦ (Z' ω - ∫ x, Z' x ∂P) ^ 2 := by
    ext ω; dsimp [Z']; rw [hmean]; ring
  rw [variance_eq_integral hZ.aemeasurable, hcent]
  set μ' : ℝ := ∫ ω', Z' ω' ∂P
  have hlin : Integrable (fun ω ↦ 2 * μ' * Z' ω - μ' ^ 2) P :=
    ((hZ'.integrable one_le_two).const_mul _).sub (integrable_const _)
  have hlin_val : ∫ ω, (2 * μ' * Z' ω - μ' ^ 2) ∂P = μ' ^ 2 := by
    rw [integral_sub ((hZ'.integrable one_le_two).const_mul _) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, one_smul]
    ring
  have hexp : (fun ω ↦ (Z' ω - μ') ^ 2) = fun ω ↦ Z' ω ^ 2 - (2 * μ' * Z' ω - μ' ^ 2) := by
    ext ω; ring
  rw [hexp, integral_sub hZ'.integrable_sq hlin, hlin_val]
  linarith [sq_nonneg μ']

/-- Finite Cauchy-Schwarz inequality `(∑ i : Fin B, v i) ^ 2 ≤ B * ∑ i : Fin B, v i ^ 2`. -/
theorem sum_sq_fin_le {B : ℕ} (v : Fin B → ℝ) :
    (∑ i : Fin B, v i) ^ 2 ≤ (B : ℝ) * ∑ i : Fin B, v i ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin B))
    (fun _ ↦ (1 : ℝ)) v
  simpa using hcs

private lemma indep_head_tail {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → E} {Y : ℕ → Ω → ℝ}
    (hX_meas : ∀ k, Measurable (X k)) (hY_meas : ∀ k, Measurable (Y k))
    (hindep : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P) (m : ℕ) :
    (X 0) ⟂ᵢ[P] (fun ω (j : Fin m) ↦ X (j.1 + 1) ω) := by
  let emb : Fin m ↪ ℕ := ⟨fun j ↦ j.1 + 1, fun a b h ↦ Fin.ext (Nat.add_right_cancel h)⟩
  let s₀ : Finset ℕ := {0}
  let s₁ : Finset ℕ := Finset.univ.map emb
  have hdisj : Disjoint s₀ s₁ := Finset.disjoint_singleton_left.mpr (by simp [s₁, emb])
  have hind := hindep.indepFun_finset s₀ s₁ hdisj fun k ↦ (hX_meas k).prodMk (hY_meas k)
  let φ₀ : (s₀ → E × ℝ) → E := fun f ↦ (f ⟨0, Finset.mem_singleton_self 0⟩).1
  let φ₁ : (s₁ → E × ℝ) → (Fin m → E) := fun f j ↦
    (f ⟨j.1 + 1, Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩).1
  have hφ₀ : Measurable φ₀ := measurable_fst.comp (measurable_pi_apply _)
  have hφ₁ : Measurable φ₁ :=
    Measurable.of_eval fun j ↦ measurable_fst.comp (measurable_pi_apply _)
  exact hind.comp hφ₀ hφ₁

private lemma kernel_tail_sum_var_le {E Ω : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ}
    {X' : Fin m → Ω → E} {X₀ : Ω → E}
    (hX'_meas : ∀ j, Measurable (X' j)) (hX₀ : Measurable X₀)
    (hX'_id : ∀ j, IdentDistrib (X' j) X₀ P P) (hX'_indep : iIndepFun X' P)
    {K : ℝ → ℝ} (hK : IsOneSidedKernel K) {χ : E} {r : ℝ} (hr : 0 < r) :
    Integrable (fun ω ↦ ((∑ j : Fin m, K (‖X' j ω - χ‖ / r)) -
        (m : ℝ) * ∫ ω', K (‖X₀ ω' - χ‖ / r) ∂P) ^ 2) P ∧
      ∫ ω, ((∑ j : Fin m, K (‖X' j ω - χ‖ / r)) -
          (m : ℝ) * ∫ ω', K (‖X₀ ω' - χ‖ / r) ∂P) ^ 2 ∂P ≤
        (m : ℝ) * K 0 ^ 2 * smallBallProb P X₀ χ r := by
  let gX : E → ℝ := fun x ↦ K (‖x - χ‖ / r)
  have hgX_meas : Measurable gX :=
    hK.measurable.comp (((continuous_sub_right χ).norm.measurable).div_const _)
  let μ : ℝ := ∫ ω', gX (X₀ ω') ∂P
  have hμ_bds := integral_kernel_bounds_smallBallProb (P := P) (χ := χ) hX₀ hK hr
  have hμ_nn : 0 ≤ μ :=
    (mul_nonneg hK.2.2.1.le (smallBallProb_nonneg P X₀ χ r)).trans hμ_bds.1
  let V' : Fin m → Ω → ℝ := fun j ω ↦ gX (X' j ω) - μ
  have hV'_indep : iIndepFun V' P :=
    hX'_indep.comp (fun _ x ↦ gX x - μ) fun _ ↦ hgX_meas.sub measurable_const
  have hV'_L2 : ∀ j : Fin m, MemLp (V' j) 2 P := fun j ↦
    MemLp.of_bound ((hgX_meas.comp (hX'_meas j)).sub measurable_const).aestronglyMeasurable
      (K 0 + μ) (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact abs_le.mpr
          ⟨by linarith only [hK.nonneg (‖X' j ω - χ‖ / r), hK.pos_zero],
           by linarith only [hK.le_zero (‖X' j ω - χ‖ / r), hμ_nn]⟩)
  have hV'_mean : ∀ j : Fin m, ∫ ω, V' j ω ∂P = 0 := fun j ↦ by
    have hgi : Integrable (fun ω ↦ gX (X' j ω)) P :=
      Integrable.of_bound (hgX_meas.comp (hX'_meas j)).aestronglyMeasurable (K 0)
        (.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (hK.nonneg _)]; exact hK.le_zero _)
    have hid_eq : ∫ a, gX (X' j a) ∂P = μ := ((hX'_id j).comp hgX_meas).integral_eq
    rw [show V' j = fun ω ↦ gX (X' j ω) - μ from rfl, integral_sub hgi (integrable_const μ),
      hid_eq, integral_const, probReal_univ, one_smul, sub_self]
  have hsub_eq : (fun ω ↦ (∑ j : Fin m, gX (X' j ω)) - (m : ℝ) * μ) =
      fun ω ↦ ∑ j : Fin m, V' j ω := by
    ext ω; simp [V', Finset.sum_sub_distrib]
  refine ⟨(hsub_eq ▸ memLp_finsetSum Finset.univ fun j _ ↦ hV'_L2 j).integrable_sq, ?_⟩
  have hpair : ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → ∫ ω, V' j₁ ω * V' j₂ ω ∂P = 0 := fun j₁ j₂ hne ↦ by
    rw [(hV'_indep.indepFun hne).integral_fun_mul_eq_mul_integral
      (hV'_L2 j₁).aestronglyMeasurable (hV'_L2 j₂).aestronglyMeasurable, hV'_mean j₁, zero_mul]
  have hexp : (fun ω ↦ ((∑ j : Fin m, gX (X' j ω)) - (m : ℝ) * μ) ^ 2) =
      fun ω ↦ ∑ j₁ : Fin m, ∑ j₂ : Fin m, V' j₁ ω * V' j₂ ω := by
    ext ω; rw [congrFun hsub_eq ω, sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
  have hint_jj : ∀ j₁ j₂ : Fin m, Integrable (fun ω ↦ V' j₁ ω * V' j₂ ω) P :=
    fun j₁ j₂ ↦ (hV'_L2 j₁).integrable_mul (hV'_L2 j₂)
  change ∫ ω, ((∑ j : Fin m, gX (X' j ω)) - (m : ℝ) * μ) ^ 2 ∂P ≤
    (m : ℝ) * K 0 ^ 2 * smallBallProb P X₀ χ r
  rw [hexp, integral_finsetSum _ fun j₁ _ ↦ integrable_finsetSum _ fun j₂ _ ↦ hint_jj j₁ j₂]
  have hdiag : ∑ j₁ : Fin m, ∫ ω, ∑ j₂ : Fin m, V' j₁ ω * V' j₂ ω ∂P =
      ∑ j : Fin m, ∫ ω, V' j ω ^ 2 ∂P := Finset.sum_congr rfl fun j _ ↦ by
    rw [integral_finsetSum _ fun j₂ _ ↦ hint_jj j j₂,
      Finset.sum_eq_single j (fun j₂ _ hne ↦ hpair j j₂ hne.symm) (by simp)]
    exact integral_congr_ae (.of_forall fun ω ↦ (sq (V' j ω)).symm)
  rw [hdiag]
  have hj_le : ∀ j : Fin m, ∫ ω, V' j ω ^ 2 ∂P ≤ K 0 ^ 2 * smallBallProb P X₀ χ r := fun j ↦ by
    have hgi : Integrable (fun ω ↦ gX (X' j ω)) P :=
      Integrable.of_bound (hgX_meas.comp (hX'_meas j)).aestronglyMeasurable (K 0)
        (.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (hK.nonneg _)]; exact hK.le_zero _)
    have hgi2 : Integrable (fun ω ↦ gX (X' j ω) ^ 2) P :=
      Integrable.of_bound ((hgX_meas.pow_const 2).comp (hX'_meas j)).aestronglyMeasurable
        (K 0 ^ 2) (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (hK.nonneg _) (hK.le_zero _) 2)
    have hlin : Integrable (fun ω ↦ 2 * μ * gX (X' j ω) - μ ^ 2) P :=
      (hgi.const_mul _).sub (integrable_const _)
    have hid_eq1 : ∫ a, gX (X' j a) ∂P = μ := ((hX'_id j).comp hgX_meas).integral_eq
    have hid_eq2 : ∫ a, gX (X' j a) ^ 2 ∂P = ∫ a, gX (X₀ a) ^ 2 ∂P :=
      ((hX'_id j).comp (hgX_meas.pow_const 2)).integral_eq
    have hlin_val : ∫ ω, (2 * μ * gX (X' j ω) - μ ^ 2) ∂P = μ ^ 2 := by
      rw [integral_sub (hgi.const_mul _) (integrable_const _), integral_const_mul,
        hid_eq1, integral_const, probReal_univ, one_smul]
      ring
    have hveq : (fun ω ↦ V' j ω ^ 2) =
        fun ω ↦ gX (X' j ω) ^ 2 - (2 * μ * gX (X' j ω) - μ ^ 2) := by
      ext ω; dsimp [V']; ring
    rw [hveq, integral_sub hgi2 hlin, hlin_val, hid_eq2]
    linarith only [sq_nonneg μ, hμ_bds.2.2]
  exact (Finset.sum_le_sum fun j _ ↦ hj_le j).trans_eq (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc])

private lemma single_bandwidth_good_event_bound {E Ω : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} (hm1 : 1 ≤ m)
    {X0 X₀ : Ω → E} {S' : Ω → ℝ}
    (hX0_meas : Measurable X0) (hX₀ : Measurable X₀) (hX0_id : IdentDistrib X0 X₀ P P)
    (hS'_meas : Measurable S') (hind_X0_S' : X0 ⟂ᵢ[P] S')
    {K : ℝ → ℝ} (hK : IsOneSidedKernel K) {χ : E} {r : ℝ} (hr : 0 < r)
    (hL : 0 < smallBallProb P X₀ χ r)
    (hS'_sub_int : Integrable (fun ω ↦ (S' ω - (m : ℝ) * ∫ ω', K (‖X₀ ω' - χ‖ / r) ∂P) ^ 2) P)
    (hS'_var : ∫ ω, (S' ω - (m : ℝ) * ∫ ω', K (‖X₀ ω' - χ‖ / r) ∂P) ^ 2 ∂P ≤
      (m : ℝ) * K 0 ^ 2 * smallBallProb P X₀ χ r)
    {Δ : Ω → ℝ} (hΔ_sq_int : Integrable (fun ω ↦ Δ ω ^ 2) P)
    (hΔ_eq_on : ∀ ω, 0 < K (‖X0 ω - χ‖ / r) + S' ω →
      Δ ω = ((m + 1 : ℕ) : ℝ) * K (‖X0 ω - χ‖ / r) / (K (‖X0 ω - χ‖ / r) + S' ω) -
        K (‖X0 ω - χ‖ / r) / ∫ ω', K (‖X₀ ω' - χ‖ / r) ∂P) :
    smallBallProb P X₀ χ r *
        ∫ ω, ({ω' | S' ω' ≤ (m : ℝ) * (∫ u, K (‖X₀ u - χ‖ / r) ∂P) / 2}ᶜ).indicator
          (fun ω' ↦ Δ ω' ^ 2) ω ∂P ≤
      (32 * K 0 ^ 4 / K 1 ^ 4) *
        (((((m + 1 : ℕ) : ℝ) * smallBallProb P X₀ χ r) ^ 2)⁻¹ +
          (((m + 1 : ℕ) : ℝ) * smallBallProb P X₀ χ r)⁻¹) := by
  have hK1_pos : 0 < K 1 := hK.2.2.1
  have hn_pos : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  let L : ℝ := smallBallProb P X₀ χ r
  let gX : E → ℝ := fun x ↦ K (‖x - χ‖ / r)
  have hgX_meas : Measurable gX :=
    hK.measurable.comp (((continuous_sub_right χ).norm.measurable).div_const _)
  let μ : ℝ := ∫ ω', gX (X₀ ω') ∂P
  have hμ_bds := integral_kernel_bounds_smallBallProb (P := P) (χ := χ) hX₀ hK hr
  have hμ_pos : 0 < μ := (mul_pos hK1_pos hL).trans_le hμ_bds.1
  let B' : Set Ω := {ω | S' ω ≤ (m : ℝ) * μ / 2}
  have hB'_meas : MeasurableSet B' := measurableSet_le hS'_meas measurable_const
  let c_good : ℝ := 32 / (((m + 1 : ℕ) : ℝ) ^ 2 * μ ^ 4)
  have hc_good_nn : 0 ≤ c_good :=
    div_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (pow_nonneg hμ_pos.le 4))
  have hpw_good : ∀ ω, B'ᶜ.indicator (fun ω' ↦ Δ ω' ^ 2) ω ≤
      c_good * (gX (X0 ω) ^ 2 * (K 0 ^ 2 + (S' ω - (m : ℝ) * μ) ^ 2)) := fun ω ↦ by
    by_cases hω : ω ∈ B'ᶜ
    · rw [Set.indicator_of_mem hω]
      have hS'_gt : (m : ℝ) * μ / 2 < S' ω := lt_of_not_ge hω
      have hm_half : ((m + 1 : ℕ) : ℝ) / 2 ≤ (m : ℝ) := by
        push_cast; linarith [show (1 : ℝ) ≤ (m : ℝ) from Nat.one_le_cast.mpr hm1]
      set Sω : ℝ := gX (X0 ω) + S' ω
      have hS_gt : ((m + 1 : ℕ) : ℝ) * μ / 4 < Sω := by
        have hquarter : ((m + 1 : ℕ) : ℝ) * μ / 4 ≤ (m : ℝ) * μ / 2 := by
          nlinarith only [hm_half, hμ_pos]
        linarith only [hquarter, hS'_gt, show (0 : ℝ) ≤ gX (X0 ω) from hK.nonneg _]
      have hS_pos : 0 < Sω :=
        (div_pos (mul_pos hn_pos hμ_pos) (by norm_num)).trans hS_gt
      have hΔ_eq : Δ ω = gX (X0 ω) * (((m + 1 : ℕ) : ℝ) * μ - Sω) / (Sω * μ) := by
        rw [hΔ_eq_on ω hS_pos]
        change ((m + 1 : ℕ) : ℝ) * gX (X0 ω) / Sω - gX (X0 ω) / μ =
          gX (X0 ω) * (((m + 1 : ℕ) : ℝ) * μ - Sω) / (Sω * μ)
        field_simp [hS_pos.ne', hμ_pos.ne']
      have hnum_le : |((m + 1 : ℕ) : ℝ) * μ - Sω| ≤ K 0 + |S' ω - (m : ℝ) * μ| := by
        have hid_n : ((m + 1 : ℕ) : ℝ) * μ - Sω = (μ - gX (X0 ω)) - (S' ω - (m : ℝ) * μ) := by
          dsimp only [Sω]; push_cast; ring
        rw [hid_n]
        refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
        have hμ_le_K0 : μ ≤ K 0 := hμ_bds.2.1.trans
          (mul_le_of_le_one_right hK.pos_zero.le (smallBallProb_le_one P X₀ χ r))
        rw [abs_le]
        exact ⟨by linarith only [hK.le_zero (‖X0 ω - χ‖ / r), hμ_pos],
          by linarith only [hK.nonneg (‖X0 ω - χ‖ / r), hμ_le_K0]⟩
      have habs_Δ : |Δ ω| ≤
          (4 * gX (X0 ω) / (((m + 1 : ℕ) : ℝ) * μ ^ 2)) * (K 0 + |S' ω - (m : ℝ) * μ|) := by
        rw [hΔ_eq, abs_div, abs_mul, abs_of_nonneg (hK.nonneg _),
          abs_of_pos (mul_pos hS_pos hμ_pos)]
        have hden_ge : (((m + 1 : ℕ) : ℝ) * μ ^ 2) / 4 ≤ Sω * μ := by
          nlinarith only [hS_gt, hμ_pos]
        calc gX (X0 ω) * |((m + 1 : ℕ) : ℝ) * μ - Sω| / (Sω * μ)
            ≤ gX (X0 ω) * (K 0 + |S' ω - (m : ℝ) * μ|) / ((((m + 1 : ℕ) : ℝ) * μ ^ 2) / 4) :=
              div_le_div₀ (mul_nonneg (hK.nonneg _) (add_nonneg hK.pos_zero.le (abs_nonneg _)))
                (mul_le_mul_of_nonneg_left hnum_le (hK.nonneg _))
                (div_pos (mul_pos hn_pos (sq_pos_of_pos hμ_pos)) (by norm_num)) hden_ge
          _ = (4 * gX (X0 ω) / (((m + 1 : ℕ) : ℝ) * μ ^ 2)) *
                (K 0 + |S' ω - (m : ℝ) * μ|) := by ring
      have hsq_Δ := pow_le_pow_left₀ (abs_nonneg _) habs_Δ 2
      rw [sq_abs, mul_pow] at hsq_Δ
      have h2ab : (K 0 + |S' ω - (m : ℝ) * μ|) ^ 2 ≤ 2 * (K 0 ^ 2 + (S' ω - (m : ℝ) * μ) ^ 2) := by
        have hsqa : |S' ω - (m : ℝ) * μ| ^ 2 = (S' ω - (m : ℝ) * μ) ^ 2 := sq_abs _
        nlinarith only [hsqa, sq_nonneg (K 0 - |S' ω - (m : ℝ) * μ|)]
      calc Δ ω ^ 2 ≤ (4 * gX (X0 ω) / (((m + 1 : ℕ) : ℝ) * μ ^ 2)) ^ 2 *
              (2 * (K 0 ^ 2 + (S' ω - (m : ℝ) * μ) ^ 2)) :=
            hsq_Δ.trans (mul_le_mul_of_nonneg_left h2ab (sq_nonneg _))
        _ = c_good * (gX (X0 ω) ^ 2 * (K 0 ^ 2 + (S' ω - (m : ℝ) * μ) ^ 2)) := by
            dsimp only [c_good]; ring
    · rw [Set.indicator_of_notMem hω]
      exact mul_nonneg hc_good_nn
        (mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  have hind_good : (fun ω ↦ gX (X0 ω) ^ 2) ⟂ᵢ[P]
      (fun ω ↦ K 0 ^ 2 + (S' ω - (m : ℝ) * μ) ^ 2) :=
    hind_X0_S'.comp (hgX_meas.pow_const 2)
      (measurable_const.add ((measurable_id.sub measurable_const).pow_const 2))
  have hint_g0_sq : Integrable (fun ω ↦ gX (X0 ω) ^ 2) P :=
    Integrable.of_bound ((hgX_meas.pow_const 2).comp hX0_meas).aestronglyMeasurable (K 0 ^ 2)
      (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (hK.nonneg _) (hK.le_zero _) 2)
  have hint_S'_sq : Integrable (fun ω ↦ K 0 ^ 2 + (S' ω - (m : ℝ) * μ) ^ 2) P :=
    (integrable_const _).add hS'_sub_int
  have hint_prod_good : Integrable (fun ω ↦ gX (X0 ω) ^ 2 *
      (K 0 ^ 2 + (S' ω - (m : ℝ) * μ) ^ 2)) P :=
    (hint_S'_sq.const_mul (K 0 ^ 2)).mono'
      (hint_g0_sq.aestronglyMeasurable.mul hint_S'_sq.aestronglyMeasurable)
      (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _)))]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (hK.nonneg _) (hK.le_zero _) 2)
          (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  have hg0_le : ∫ ω, gX (X0 ω) ^ 2 ∂P ≤ K 0 ^ 2 * L := by
    have hid0 : ∫ ω, gX (X0 ω) ^ 2 ∂P = ∫ ω, gX (X₀ ω) ^ 2 ∂P :=
      (hX0_id.comp (hgX_meas.pow_const 2)).integral_eq
    rw [hid0]
    exact hμ_bds.2.2
  have hS'_le : ∫ ω, (K 0 ^ 2 + (S' ω - (m : ℝ) * μ) ^ 2) ∂P ≤
      K 0 ^ 2 * (1 + (((m + 1 : ℕ) : ℝ) * L)) := by
    rw [integral_add (integrable_const _) hS'_sub_int, integral_const, probReal_univ, one_smul]
    have hm_le : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_succ m)
    calc K 0 ^ 2 + ∫ ω, (S' ω - (m : ℝ) * μ) ^ 2 ∂P
        ≤ K 0 ^ 2 + (m : ℝ) * K 0 ^ 2 * L := add_le_add le_rfl hS'_var
      _ ≤ K 0 ^ 2 + ((m + 1 : ℕ) : ℝ) * K 0 ^ 2 * L :=
          add_le_add le_rfl
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm_le (sq_nonneg _)) hL.le)
      _ = K 0 ^ 2 * (1 + (((m + 1 : ℕ) : ℝ) * L)) := by ring
  have hprod_nn : 0 ≤ (K 0 ^ 2 * L) * (K 0 ^ 2 * (1 + (((m + 1 : ℕ) : ℝ) * L))) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) hL.le)
      (mul_nonneg (sq_nonneg _) (add_nonneg zero_le_one (mul_nonneg hn_pos.le hL.le)))
  have hi : ∫ ω, B'ᶜ.indicator (fun ω' ↦ Δ ω' ^ 2) ω ∂P ≤
      c_good * ((K 0 ^ 2 * L) * (K 0 ^ 2 * (1 + (((m + 1 : ℕ) : ℝ) * L)))) := by
    calc ∫ ω, B'ᶜ.indicator (fun ω' ↦ Δ ω' ^ 2) ω ∂P
        ≤ ∫ ω, c_good * (gX (X0 ω) ^ 2 * (K 0 ^ 2 + (S' ω - (m : ℝ) * μ) ^ 2)) ∂P :=
          integral_mono (hΔ_sq_int.indicator hB'_meas.compl) (hint_prod_good.const_mul _) hpw_good
      _ = c_good * ((∫ ω, gX (X0 ω) ^ 2 ∂P) *
            ∫ ω, (K 0 ^ 2 + (S' ω - (m : ℝ) * μ) ^ 2) ∂P) := by
          rw [integral_const_mul, hind_good.integral_fun_mul_eq_mul_integral
            hint_g0_sq.aestronglyMeasurable hint_S'_sq.aestronglyMeasurable]
      _ ≤ c_good * ((K 0 ^ 2 * L) * (K 0 ^ 2 * (1 + (((m + 1 : ℕ) : ℝ) * L)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hg0_le hS'_le
              (integral_nonneg fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
              (mul_nonneg (sq_nonneg _) hL.le))
            hc_good_nn
  have hμ4 : (K 1 * L) ^ 4 ≤ μ ^ 4 :=
    pow_le_pow_left₀ (mul_nonneg hK1_pos.le hL.le) hμ_bds.1 4
  change L * ∫ ω, B'ᶜ.indicator (fun ω' ↦ Δ ω' ^ 2) ω ∂P ≤ _
  calc L * ∫ ω, B'ᶜ.indicator (fun ω' ↦ Δ ω' ^ 2) ω ∂P
      ≤ L * ((32 / (((m + 1 : ℕ) : ℝ) ^ 2 * (K 1 * L) ^ 4)) *
          ((K 0 ^ 2 * L) * (K 0 ^ 2 * (1 + (((m + 1 : ℕ) : ℝ) * L))))) := by
        refine mul_le_mul_of_nonneg_left (hi.trans ?_) hL.le
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left (by norm_num)
            (mul_pos (sq_pos_of_pos hn_pos) (pow_pos (mul_pos hK1_pos hL) 4))
            (mul_le_mul_of_nonneg_left hμ4 (sq_nonneg _)))
          hprod_nn
    _ = (32 * K 0 ^ 4 / K 1 ^ 4) *
          (((((m + 1 : ℕ) : ℝ) * L) ^ 2)⁻¹ + (((m + 1 : ℕ) : ℝ) * L)⁻¹) := by
        have hL_ne : L ≠ 0 := hL.ne'
        have hK1_ne : K 1 ≠ 0 := hK1_pos.ne'
        have hn_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := hn_pos.ne'
        field_simp

/-- Single-bandwidth $L^2$ convergence of the normalized sample weight at index $0$ to the
deterministic-denominator oracle weight. -/
private lemma single_bandwidth_weight_diff_sq_tendsto_zero {E Ω : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E} {Y : ℕ → Ω → ℝ}
    (hX_meas : ∀ k, Measurable (X k)) (hY_meas : ∀ k, Measurable (Y k))
    (hindep : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P)
    {X₀ : Ω → E} {Y₀ : Ω → ℝ} (hX₀ : Measurable X₀)
    (hid : ∀ k, IdentDistrib (fun ω ↦ (X k ω, Y k ω)) (fun ω ↦ (X₀ ω, Y₀ ω)) P P)
    {K : ℝ → ℝ} (hK : IsOneSidedKernel K) {χ : E} {h : ℕ → ℝ}
    (hb : BandwidthSmallBallCond P X₀ χ h) :
    Tendsto (fun n : ℕ ↦
      if hn : 1 ≤ n then
        smallBallProb P X₀ χ (h n) *
          ∫ ω, ((if ∑ l : Fin n, K (‖X l ω - χ‖ / h n) = 0 then (0 : ℝ)
              else (n : ℝ) * K (‖X (⟨0, hn⟩ : Fin n) ω - χ‖ / h n) /
                ∑ l : Fin n, K (‖X l ω - χ‖ / h n)) -
            K (‖X (⟨0, hn⟩ : Fin n) ω - χ‖ / h n) /
              (∫ ω', K (‖X₀ ω' - χ‖ / h n) ∂P)) ^ 2 ∂P
      else 0) atTop (𝓝 0) := by
  have hK0_pos : 0 < K 0 := hK.pos_zero
  have hK1_pos : 0 < K 1 := hK.2.2.1
  let cB : ℝ := K 1 ^ 2 / (8 * (K 0 ^ 2 + K 0 * K 1 / 6))
  have hcB_pos : 0 < cB := by dsimp [cB]; positivity
  obtain ⟨hexp0, _, hexp2⟩ := tendsto_poly_mul_exp_neg_atTop (half_pos hcB_pos) hb.2.2.2
  have hinv1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) * smallBallProb P X₀ χ (h n))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hb.2.2.2
  have hinv2 :
      Tendsto (fun n : ℕ ↦ (((n : ℝ) * smallBallProb P X₀ χ (h n)) ^ 2)⁻¹) atTop (𝓝 0) := by
    simpa only [inv_pow, zero_pow two_ne_zero] using hinv1.pow 2
  have hupper : Tendsto (fun n : ℕ ↦
      2 * ((n : ℝ) * smallBallProb P X₀ χ (h n)) ^ 2 *
          Real.exp (-((cB / 2) * ((n : ℝ) * smallBallProb P X₀ χ (h n)))) +
        2 * (K 0 / K 1) ^ 2 *
          Real.exp (-((cB / 2) * ((n : ℝ) * smallBallProb P X₀ χ (h n)))) +
        (32 * K 0 ^ 4 / K 1 ^ 4) *
          ((((n : ℝ) * smallBallProb P X₀ χ (h n)) ^ 2)⁻¹ +
            ((n : ℝ) * smallBallProb P X₀ χ (h n))⁻¹)) atTop (𝓝 0) := by
    have t1 : Tendsto (fun n : ℕ ↦ 2 * (((n : ℝ) * smallBallProb P X₀ χ (h n)) ^ 2 *
        Real.exp (-((cB / 2) * ((n : ℝ) * smallBallProb P X₀ χ (h n)))))) atTop (𝓝 0) := by
      simpa only [mul_zero] using hexp2.const_mul 2
    have t2 : Tendsto (fun n : ℕ ↦ 2 * (K 0 / K 1) ^ 2 *
        Real.exp (-((cB / 2) * ((n : ℝ) * smallBallProb P X₀ χ (h n))))) atTop (𝓝 0) := by
      simpa only [mul_zero] using hexp0.const_mul (2 * (K 0 / K 1) ^ 2)
    have t3 : Tendsto (fun n : ℕ ↦ (32 * K 0 ^ 4 / K 1 ^ 4) *
        ((((n : ℝ) * smallBallProb P X₀ χ (h n)) ^ 2)⁻¹ +
          ((n : ℝ) * smallBallProb P X₀ χ (h n))⁻¹)) atTop (𝓝 0) := by
      simpa only [add_zero, mul_zero] using (hinv2.add hinv1).const_mul (32 * K 0 ^ 4 / K 1 ^ 4)
    have hsum := (t1.add t2).add t3
    simp only [add_zero] at hsum
    exact hsum.congr fun _ ↦ by ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (.of_forall fun n ↦ by
      split_ifs
      · exact mul_nonneg (smallBallProb_nonneg _ _ _ _) (integral_nonneg fun _ ↦ sq_nonneg _)
      · exact le_rfl) ?_
  filter_upwards [hb.eventually_smallBallProb_pos, eventually_ge_atTop (2 : ℕ)]
    with n ⟨_, hL⟩ hn2
  have hn1 : 1 ≤ n := by omega
  simp only [hn1, ↓reduceDIte]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hh : 0 < h (m + 1) := hb.1 (m + 1)
  set L : ℝ := smallBallProb P X₀ χ (h (m + 1))
  let gX : E → ℝ := fun x ↦ K (‖x - χ‖ / h (m + 1))
  have hgX_meas : Measurable gX :=
    hK.measurable.comp (((continuous_sub_right χ).norm.measurable).div_const _)
  let μ : ℝ := ∫ ω', gX (X₀ ω') ∂P
  have hμ_bds := integral_kernel_bounds_smallBallProb (P := P) (χ := χ) hX₀ hK hh
  have hμ_pos : 0 < μ := (mul_pos hK1_pos hL).trans_le hμ_bds.1
  have hX_id : ∀ k, IdentDistrib (X k) X₀ P P := fun k ↦ (hid k).comp measurable_fst
  let X' : Fin m → Ω → E := fun j ↦ X (j.1 + 1)
  have hX'_meas : ∀ j : Fin m, Measurable (X' j) := fun j ↦ hX_meas (j.1 + 1)
  have hX'_id : ∀ j : Fin m, IdentDistrib (X' j) X₀ P P := fun j ↦ hX_id (j.1 + 1)
  have hX'_indep : iIndepFun X' P :=
    (hindep.precomp (fun (a b : Fin m) (hab : a.1 + 1 = b.1 + 1) ↦
      Fin.ext (Nat.add_right_cancel hab))).comp
      (fun _ p ↦ p.1) (fun _ ↦ measurable_fst)
  have hind_0_tail : (X 0) ⟂ᵢ[P] (fun ω j ↦ X' j ω) :=
    indep_head_tail hX_meas hY_meas hindep m
  let S' : Ω → ℝ := fun ω ↦ ∑ j : Fin m, gX (X' j ω)
  have hS'_meas_fn : Measurable (fun f : Fin m → E ↦ ∑ j : Fin m, gX (f j)) :=
    Finset.measurable_sum Finset.univ fun j _ ↦ hgX_meas.comp (measurable_pi_apply j)
  have hS'_meas : Measurable S' := hS'_meas_fn.comp (Measurable.of_eval hX'_meas)
  have hind_X0_S' : (X 0) ⟂ᵢ[P] S' := hind_0_tail.comp measurable_id hS'_meas_fn
  let S : Ω → ℝ := fun ω ↦ ∑ l : Fin (m + 1), gX (X l ω)
  have hS_split : ∀ ω, S ω = gX (X 0 ω) + S' ω := fun ω ↦ Fin.sum_univ_succ fun l ↦ gX (X l ω)
  let Δ : Ω → ℝ := fun ω ↦
    (if S ω = 0 then (0 : ℝ) else ((m + 1 : ℕ) : ℝ) * gX (X 0 ω) / S ω) - gX (X 0 ω) / μ
  have hΔ_meas : Measurable Δ := by
    have hS_m : Measurable S :=
      Finset.measurable_sum Finset.univ fun l _ ↦ hgX_meas.comp (hX_meas l)
    exact (Measurable.ite (measurableSet_eq_fun hS_m measurable_const) measurable_const
      (((hgX_meas.comp (hX_meas 0)).const_mul _).div hS_m)).sub
      ((hgX_meas.comp (hX_meas 0)).div_const μ)
  have hΔ_bdd : ∃ M_Δ, ∀ ω, |Δ ω| ≤ M_Δ := ⟨((m + 1 : ℕ) : ℝ) + K 0 / μ, fun ω ↦ by
    dsimp [Δ]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · split_ifs with hS0
      · rw [abs_zero]; positivity
      · have hS_pos : 0 < S ω :=
          lt_of_le_of_ne (Finset.sum_nonneg fun l _ ↦ hK.nonneg _) (Ne.symm hS0)
        rw [abs_of_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hK.nonneg _)) hS_pos.le),
          mul_div_assoc]
        refine mul_le_of_le_one_right (Nat.cast_nonneg _) ((div_le_one hS_pos).mpr ?_)
        rw [hS_split ω]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ hK.nonneg _)
    · rw [abs_of_nonneg (div_nonneg (hK.nonneg _) hμ_pos.le)]
      exact div_le_div_of_nonneg_right (hK.le_zero _) hμ_pos.le⟩
  obtain ⟨M_Δ, hM_Δ⟩ := hΔ_bdd
  have hΔ_sq_int : Integrable (fun ω ↦ Δ ω ^ 2) P :=
    Integrable.of_bound (hΔ_meas.pow_const 2).aestronglyMeasurable (M_Δ ^ 2)
      (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hM_Δ ω) 2)
  let B' : Set Ω := {ω | S' ω ≤ (m : ℝ) * μ / 2}
  have hB'_meas : MeasurableSet B' := measurableSet_le hS'_meas measurable_const
  have hsplit_int : ∫ ω, Δ ω ^ 2 ∂P =
      (∫ ω, B'.indicator (fun ω' ↦ Δ ω' ^ 2) ω ∂P) +
        ∫ ω, B'ᶜ.indicator (fun ω' ↦ Δ ω' ^ 2) ω ∂P := by
    rw [← integral_add (hΔ_sq_int.indicator hB'_meas) (hΔ_sq_int.indicator hB'_meas.compl)]
    exact integral_congr_ae (.of_forall fun ω ↦ by
      by_cases hω : ω ∈ B' <;> simp [hω])
  -- Bound on B'
  let ball0 : Set Ω := {ω | ‖X 0 ω - χ‖ ≤ h (m + 1)}
  have hball0_meas : MeasurableSet ball0 :=
    measurableSet_le ((continuous_sub_right χ).norm.measurable.comp (hX_meas 0)) measurable_const
  let C_bad : ℝ := 2 * (((m + 1 : ℕ) : ℝ) ^ 2 + (K 0 / (K 1 * L)) ^ 2)
  have hpw_bad : ∀ ω, B'.indicator (fun ω' ↦ Δ ω' ^ 2) ω ≤
      C_bad * (ball0.indicator 1 ω * B'.indicator 1 ω) := fun ω ↦ by
    by_cases hωB : ω ∈ B'
    · rw [Set.indicator_of_mem hωB, Set.indicator_of_mem hωB, Pi.one_apply, mul_one]
      by_cases hω0 : ω ∈ ball0
      · rw [Set.indicator_of_mem hω0, Pi.one_apply, mul_one]
        dsimp [Δ, C_bad]
        set a : ℝ := if S ω = 0 then (0 : ℝ) else ((m + 1 : ℕ) : ℝ) * gX (X 0 ω) / S ω
        set b : ℝ := gX (X 0 ω) / μ
        have ha : |a| ≤ ((m + 1 : ℕ) : ℝ) := by
          dsimp [a]
          split_ifs with hS0
          · rw [abs_zero]; positivity
          · have hS_pos : 0 < S ω :=
              lt_of_le_of_ne (Finset.sum_nonneg fun l _ ↦ hK.nonneg _) (Ne.symm hS0)
            rw [abs_of_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hK.nonneg _)) hS_pos.le),
              mul_div_assoc]
            refine mul_le_of_le_one_right (Nat.cast_nonneg _) ((div_le_one hS_pos).mpr ?_)
            rw [hS_split ω]
            exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ hK.nonneg _)
        have hb_le : |b| ≤ K 0 / (K 1 * L) := by
          dsimp [b]
          rw [abs_of_nonneg (div_nonneg (hK.nonneg _) hμ_pos.le)]
          exact div_le_div₀ hK0_pos.le (hK.le_zero _) (mul_pos hK1_pos hL) hμ_bds.1
        have ha2 : a ^ 2 ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
        have hb2 : b ^ 2 ≤ (K 0 / (K 1 * L)) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb_le 2
        nlinarith [sq_nonneg (a + b)]
      · have hgt : ‖X 0 ω - χ‖ / h (m + 1) ∉ Set.Icc (0 : ℝ) 1 := fun hm ↦
          hω0 ((div_le_one hh).mp hm.2)
        have hg0 : gX (X 0 ω) = 0 := hK.1 _ hgt
        simp [Set.indicator_of_notMem hω0, Δ, hg0]
    · rw [Set.indicator_of_notMem hωB, Set.indicator_of_notMem hωB, mul_zero, mul_zero]
  have hind_ind : (ball0.indicator (1 : Ω → ℝ)) ⟂ᵢ[P] (B'.indicator (1 : Ω → ℝ)) := by
    let ψ₀ : E → ℝ := {x | ‖x - χ‖ ≤ h (m + 1)}.indicator 1
    let ψ₁ : ℝ → ℝ := (Set.Iic ((m : ℝ) * μ / 2)).indicator 1
    have hψ₀ : Measurable ψ₀ :=
      measurable_const.indicator
        (measurableSet_le (continuous_sub_right χ).norm.measurable measurable_const)
    have hψ₁ : Measurable ψ₁ := measurable_const.indicator measurableSet_Iic
    have he0 : ball0.indicator (1 : Ω → ℝ) = ψ₀ ∘ X 0 := by
      ext ω; by_cases hω : ‖X 0 ω - χ‖ ≤ h (m + 1) <;> simp [ball0, ψ₀, hω]
    have he1 : B'.indicator (1 : Ω → ℝ) = ψ₁ ∘ S' := by
      ext ω; by_cases hω : S' ω ≤ (m : ℝ) * μ / 2 <;> simp [B', ψ₁, hω]
    rw [he0, he1]
    exact hind_X0_S'.comp hψ₀ hψ₁
  have hint_b0 : Integrable (ball0.indicator (1 : Ω → ℝ)) P :=
    (integrable_const 1).indicator hball0_meas
  have hint_B' : Integrable (B'.indicator (1 : Ω → ℝ)) P :=
    (integrable_const 1).indicator hB'_meas
  have hint_prod_bad : Integrable (fun ω ↦ ball0.indicator (1 : Ω → ℝ) ω *
      B'.indicator (1 : Ω → ℝ) ω) P :=
    Integrable.of_bound (hint_b0.aestronglyMeasurable.mul hint_B'.aestronglyMeasurable) 1
      (.of_forall fun ω ↦ by
        by_cases h1 : ω ∈ ball0 <;> by_cases h2 : ω ∈ B' <;> simp [h1, h2])
  have hball0_int : ∫ ω, ball0.indicator (1 : Ω → ℝ) ω ∂P = L := by
    have h1 : ∫ ω, ({x : E | ‖x - χ‖ ≤ h (m + 1)}.indicator (1 : E → ℝ)) (X 0 ω) ∂P =
        ∫ ω, ({x : E | ‖x - χ‖ ≤ h (m + 1)}.indicator (1 : E → ℝ)) (X₀ ω) ∂P :=
      ((hX_id 0).comp (measurable_const.indicator
        (measurableSet_le (continuous_sub_right χ).norm.measurable measurable_const))).integral_eq
    have heq0 : ball0.indicator (1 : Ω → ℝ) =
        fun ω ↦ ({x : E | ‖x - χ‖ ≤ h (m + 1)}.indicator (1 : E → ℝ)) (X 0 ω) := by
      ext ω; by_cases hω : ‖X 0 ω - χ‖ ≤ h (m + 1) <;> simp [ball0, hω]
    have heqX : ∀ ω, ({x : E | ‖x - χ‖ ≤ h (m + 1)}.indicator (1 : E → ℝ)) (X₀ ω) =
        ({ω' | ‖X₀ ω' - χ‖ ≤ h (m + 1)} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) ω := fun ω ↦ by
      by_cases hω : ‖X₀ ω - χ‖ ≤ h (m + 1) <;> simp [hω]
    have hbm : MeasurableSet ({ω | ‖X₀ ω - χ‖ ≤ h (m + 1)} : Set Ω) :=
      measurableSet_le (((continuous_sub_right χ).norm.measurable).comp hX₀) measurable_const
    rw [heq0, h1]
    simp_rw [heqX]
    rw [integral_indicator hbm, setIntegral_const, smul_eq_mul, mul_one]
    rfl
  have hB'_prob : P.real B' ≤
      Real.exp (-((cB / 2) * (((m + 1 : ℕ) : ℝ) * L))) := by
    have hbern := prob_sum_kernel_le_half_mean_le (χ := χ) hX'_meas hX'_indep hX₀ hX'_id hK hh
    refine hbern.trans (Real.exp_le_exp.mpr ?_)
    have hm_half : ((m + 1 : ℕ) : ℝ) / 2 ≤ (m : ℝ) := by
      push_cast; linarith [show (1 : ℝ) ≤ (m : ℝ) from Nat.one_le_cast.mpr hm1]
    change -cB * ((m : ℝ) * L) ≤ -((cB / 2) * (((m + 1 : ℕ) : ℝ) * L))
    rw [neg_mul, neg_le_neg_iff]
    calc (cB / 2) * (((m + 1 : ℕ) : ℝ) * L)
        = cB * ((((m + 1 : ℕ) : ℝ) / 2) * L) := by ring
      _ ≤ cB * ((m : ℝ) * L) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm_half hL.le) hcB_pos.le
  have hbad_bound : L * ∫ ω, B'.indicator (fun ω' ↦ Δ ω' ^ 2) ω ∂P ≤
      2 * (((m + 1 : ℕ) : ℝ) * L) ^ 2 * Real.exp (-((cB / 2) * (((m + 1 : ℕ) : ℝ) * L))) +
        2 * (K 0 / K 1) ^ 2 * Real.exp (-((cB / 2) * (((m + 1 : ℕ) : ℝ) * L))) := by
    have hi : ∫ ω, B'.indicator (fun ω' ↦ Δ ω' ^ 2) ω ∂P ≤
        C_bad * (L * P.real B') := by
      calc ∫ ω, B'.indicator (fun ω' ↦ Δ ω' ^ 2) ω ∂P
          ≤ ∫ ω, C_bad * (ball0.indicator (1 : Ω → ℝ) ω * B'.indicator (1 : Ω → ℝ) ω) ∂P :=
            integral_mono (hΔ_sq_int.indicator hB'_meas) (hint_prod_bad.const_mul C_bad) hpw_bad
        _ = C_bad * ((∫ ω, ball0.indicator (1 : Ω → ℝ) ω ∂P) *
              ∫ ω, B'.indicator (1 : Ω → ℝ) ω ∂P) := by
            rw [integral_const_mul, hind_ind.integral_fun_mul_eq_mul_integral
              hint_b0.aestronglyMeasurable hint_B'.aestronglyMeasurable]
        _ = C_bad * (L * P.real B') := by
            rw [hball0_int, integral_indicator hB'_meas]
            simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one]
    calc L * ∫ ω, B'.indicator (fun ω' ↦ Δ ω' ^ 2) ω ∂P
        ≤ L * (C_bad * (L * P.real B')) := mul_le_mul_of_nonneg_left hi hL.le
      _ = (2 * (((m + 1 : ℕ) : ℝ) * L) ^ 2 + 2 * (K 0 / K 1) ^ 2) * P.real B' := by
          dsimp [C_bad]
          have hL_ne : L ≠ 0 := hL.ne'
          have hK1_ne : K 1 ≠ 0 := hK1_pos.ne'
          field_simp
      _ ≤ (2 * (((m + 1 : ℕ) : ℝ) * L) ^ 2 + 2 * (K 0 / K 1) ^ 2) *
            Real.exp (-((cB / 2) * (((m + 1 : ℕ) : ℝ) * L))) :=
          mul_le_mul_of_nonneg_left hB'_prob
            (add_nonneg (mul_nonneg zero_le_two (sq_nonneg _))
              (mul_nonneg zero_le_two (sq_nonneg _)))
      _ = _ := by ring
  -- Bound on B'ᶜ
  obtain ⟨hS'_sub_int, hS'_var⟩ :=
    kernel_tail_sum_var_le hX'_meas hX₀ hX'_id hX'_indep hK hh
  have hgood_bound : L * ∫ ω, B'ᶜ.indicator (fun ω' ↦ Δ ω' ^ 2) ω ∂P ≤
      (32 * K 0 ^ 4 / K 1 ^ 4) *
        (((((m + 1 : ℕ) : ℝ) * L) ^ 2)⁻¹ + (((m + 1 : ℕ) : ℝ) * L)⁻¹) :=
    single_bandwidth_good_event_bound hm1 (hX_meas 0) hX₀ (hX_id 0) hS'_meas hind_X0_S'
      hK hh hL hS'_sub_int hS'_var hΔ_sq_int fun ω hpos ↦ by
        dsimp only [Δ, gX, μ]
        rw [hS_split ω]
        dsimp only [gX]
        simp only [hpos.ne', ↓reduceIte]
  have hgoal_eq : (∫ ω, ((if ∑ l : Fin (m + 1), K (‖X l ω - χ‖ / h (m + 1)) = 0 then (0 : ℝ)
        else ((m + 1 : ℕ) : ℝ) * K (‖X (⟨0, hn1⟩ : Fin (m + 1)) ω - χ‖ / h (m + 1)) /
          ∑ l : Fin (m + 1), K (‖X l ω - χ‖ / h (m + 1))) -
      K (‖X (⟨0, hn1⟩ : Fin (m + 1)) ω - χ‖ / h (m + 1)) /
        (∫ ω', K (‖X₀ ω' - χ‖ / h (m + 1)) ∂P)) ^ 2 ∂P) = ∫ ω, Δ ω ^ 2 ∂P := rfl
  rw [hgoal_eq, hsplit_int, mul_add]
  linarith only [hbad_bound, hgood_bound]

/-- Convergence of the normalized conditional-variance term in `Var[∑ k, G_{n,k} Φ_n(Y_k)]`
to `asymNormVarFactor K τ₀ C g` (Appendix A.2, lines 808--854). -/
theorem condVar_term_tendsto {B : ℕ} (hB : 0 < B) {E Ω : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E} {Y : ℕ → Ω → ℝ}
    (hX_meas : ∀ k, Measurable (X k)) (hY_meas : ∀ k, Measurable (Y k))
    (hindep : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P)
    {X₀ : Ω → E} {Y₀ : Ω → ℝ} (hX₀ : Measurable X₀)
    (hid : ∀ k, IdentDistrib (fun ω ↦ (X k ω, Y k ω)) (fun ω ↦ (X₀ ω, Y₀ ω)) P P)
    {K : ℝ → ℝ} (hK : IsOneSidedKernel K) {C g : Fin B → ℝ} (hC : ∀ i, 1 ≤ C i)
    {D : ℕ → E → ℝ} (hD_meas : ∀ n, Measurable (D n))
    {χ : E} {h₀ : ℕ → ℝ} (hb : BandwidthSmallBallCond P X₀ χ h₀) {τ₀ : ℝ → ℝ}
    (hτ : ∀ i : Fin B, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n ↦ smallBallRatio P X₀ χ (C i * h₀ n) s) atTop (𝓝 (τ₀ s)))
    (hD_lower : ∃ cD > 0, ∀ᶠ n in atTop, cD ≤ D n χ)
    (hD_cont : ∀ ε > 0, ∃ δ > 0, ∀ᶠ n in atTop, ∀ x, ‖x - χ‖ ≤ δ → |D n x - D n χ| ≤ ε * D n χ) :
    Tendsto (fun n : ℕ ↦
      if hn : 1 ≤ n then
        ((n : ℝ) * smallBallProb P X₀ χ (h₀ n) / D n χ) *
          ((n : ℝ) * ∫ ω, biasReducedKernelWeight K C g (h₀ n) n X χ ⟨0, hn⟩ ω ^ 2 *
            D n (X (⟨0, hn⟩ : Fin n) ω) ∂P)
      else 0) atTop (𝓝 (asymNormVarFactor K τ₀ C g)) := by
  have hC_pos : ∀ i, 0 < C i := fun i ↦ zero_lt_one.trans_le (hC i)
  let Cmax : ℝ := Finset.univ.sup' ⟨⟨0, hB⟩, Finset.mem_univ _⟩ C
  have hCmax : ∀ i, C i ≤ Cmax := fun i ↦ Finset.le_sup' C (Finset.mem_univ i)
  have hCmax_pos : 0 < Cmax := (hC_pos ⟨0, hB⟩).trans_le (hCmax ⟨0, hB⟩)
  let μK : ℕ → Fin B → ℝ := fun n i ↦ ∫ ω', K (‖X₀ ω' - χ‖ / (C i * h₀ n)) ∂P
  have hX_id0 : IdentDistrib (X 0) X₀ P P := (hid 0).comp measurable_fst
  obtain ⟨hor_lim, hΓ_nn⟩ := oracle_kernel_second_moment_tendsto hB hX₀ hK hC g hb hτ
  -- Step 1: L(h₀ n) * ∫ ((n : ℝ) * G_0 - W_n(X 0))^2 → 0
  let Ediff : ℕ → ℝ := fun n ↦
    if hn : 1 ≤ n then
      smallBallProb P X₀ χ (h₀ n) *
        ∫ ω, ((n : ℝ) * biasReducedKernelWeight K C g (h₀ n) n X χ ⟨0, hn⟩ ω -
          oracleRowWeight K C g (μK n) (h₀ n) χ (X 0 ω)) ^ 2 ∂P
    else 0
  have hEdiff_zero : Tendsto Ediff atTop (𝓝 0) := by
    have hsum_i : Tendsto (fun n : ℕ ↦
        (B : ℝ) * ∑ i : Fin B, g i ^ 2 *
          (if hn : 1 ≤ n then
            smallBallProb P X₀ χ (C i * h₀ n) *
              ∫ ω, ((if ∑ l : Fin n, K (‖X l ω - χ‖ / (C i * h₀ n)) = 0 then (0 : ℝ)
                  else (n : ℝ) * K (‖X (⟨0, hn⟩ : Fin n) ω - χ‖ / (C i * h₀ n)) /
                    ∑ l : Fin n, K (‖X l ω - χ‖ / (C i * h₀ n))) -
                K (‖X (⟨0, hn⟩ : Fin n) ω - χ‖ / (C i * h₀ n)) / μK n i) ^ 2 ∂P
          else 0)) atTop (𝓝 0) := by
      have hi_lim : ∀ i : Fin B, Tendsto (fun n : ℕ ↦ g i ^ 2 *
          (if hn : 1 ≤ n then
            smallBallProb P X₀ χ (C i * h₀ n) *
              ∫ ω, ((if ∑ l : Fin n, K (‖X l ω - χ‖ / (C i * h₀ n)) = 0 then (0 : ℝ)
                  else (n : ℝ) * K (‖X (⟨0, hn⟩ : Fin n) ω - χ‖ / (C i * h₀ n)) /
                    ∑ l : Fin n, K (‖X l ω - χ‖ / (C i * h₀ n))) -
                K (‖X (⟨0, hn⟩ : Fin n) ω - χ‖ / (C i * h₀ n)) / μK n i) ^ 2 ∂P
          else 0)) atTop (𝓝 0) := fun i ↦ by
        have h1 := single_bandwidth_weight_diff_sq_tendsto_zero hX_meas hY_meas hindep hX₀ hid hK
          (bandwidthSmallBallCond_mul_const hb (hC i))
        simpa using h1.const_mul (g i ^ 2)
      have h2 := tendsto_sum_finset' Finset.univ fun i _ ↦ hi_lim i
      simpa using h2.const_mul (B : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_i
      (.of_forall fun n ↦ by
        dsimp [Ediff]; split_ifs
        · exact mul_nonneg (smallBallProb_nonneg _ _ _ _) (integral_nonneg fun _ ↦ sq_nonneg _)
        · exact le_rfl) ?_
    filter_upwards [hb.eventually_smallBallProb_pos] with n ⟨hn1, hL⟩
    dsimp only [Ediff]
    simp only [hn1, ↓reduceDIte]
    let d_i : Fin B → Ω → ℝ := fun i ω ↦
      (if ∑ l : Fin n, K (‖X l ω - χ‖ / (C i * h₀ n)) = 0 then (0 : ℝ)
        else (n : ℝ) * K (‖X (⟨0, hn1⟩ : Fin n) ω - χ‖ / (C i * h₀ n)) /
          ∑ l : Fin n, K (‖X l ω - χ‖ / (C i * h₀ n))) -
      K (‖X (⟨0, hn1⟩ : Fin n) ω - χ‖ / (C i * h₀ n)) / μK n i
    have hd_meas : ∀ i : Fin B, Measurable (d_i i) := fun i ↦ by
      have hgX_m : Measurable (fun x : E ↦ K (‖x - χ‖ / (C i * h₀ n))) :=
        hK.measurable.comp (((continuous_sub_right χ).norm.measurable).div_const _)
      have hS_m : Measurable (fun ω ↦ ∑ l : Fin n, K (‖X l ω - χ‖ / (C i * h₀ n))) :=
        Finset.measurable_sum Finset.univ fun l _ ↦ hgX_m.comp (hX_meas l)
      exact (Measurable.ite (measurableSet_eq_fun hS_m measurable_const) measurable_const
        (((hgX_m.comp (hX_meas 0)).const_mul _).div hS_m)).sub
        ((hgX_m.comp (hX_meas 0)).div_const _)
    have hd_int : ∀ i : Fin B, Integrable (fun ω ↦ d_i i ω ^ 2) P := fun i ↦ by
      have hLi : 0 < smallBallProb P X₀ χ (C i * h₀ n) :=
        hL.trans_le (smallBallProb_mono P X₀ χ (by nlinarith [hC i, hb.1 n]))
      have hμ_pos : 0 < μK n i := (mul_pos hK.2.2.1 hLi).trans_le
        (integral_kernel_bounds_smallBallProb (P := P) (χ := χ) hX₀ hK
          (mul_pos (hC_pos i) (hb.1 n))).1
      refine Integrable.of_bound ((hd_meas i).pow_const 2).aestronglyMeasurable
        (((n : ℝ) + K 0 / μK n i) ^ 2) (.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add ?_ ?_)) 2
      · split_ifs with hS0
        · simp
        · have hSp : 0 < ∑ l : Fin n, K (‖X l ω - χ‖ / (C i * h₀ n)) :=
            lt_of_le_of_ne (Finset.sum_nonneg fun l _ ↦ hK.nonneg _) (Ne.symm hS0)
          rw [abs_of_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hK.nonneg _)) hSp.le),
            mul_div_assoc]
          exact mul_le_of_le_one_right (Nat.cast_nonneg _) ((div_le_one hSp).mpr
            (Finset.single_le_sum (f := fun l : Fin n ↦ K (‖X l ω - χ‖ / (C i * h₀ n)))
              (fun _ _ ↦ hK.nonneg _) (Finset.mem_univ (⟨0, hn1⟩ : Fin n))))
      · rw [abs_of_nonneg (div_nonneg (hK.nonneg _) hμ_pos.le)]
        exact div_le_div_of_nonneg_right (hK.le_zero _) hμ_pos.le
    have hdiff_eq : ∀ ω,
        (n : ℝ) * biasReducedKernelWeight K C g (h₀ n) n X χ ⟨0, hn1⟩ ω -
          oracleRowWeight K C g (μK n) (h₀ n) χ (X 0 ω) =
        ∑ i : Fin B, g i * d_i i ω := fun ω ↦ by
      rw [biasReducedKernelWeight_apply, oracleRowWeight_apply, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [d_i]
      split_ifs <;> ring
    have hG_int : Integrable (fun ω ↦ (∑ i : Fin B, g i * d_i i ω) ^ 2) P := by
      refine (integrable_finsetSum Finset.univ fun i _ ↦
        (hd_int i).const_mul ((B : ℝ) * g i ^ 2)).mono'
        ((Finset.measurable_sum Finset.univ fun i _ ↦
          measurable_const.mul (hd_meas i)).pow_const 2).aestronglyMeasurable
        (.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      refine (sum_sq_fin_le fun i ↦ g i * d_i i ω).trans ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ by ring_nf; exact le_rfl
    simp_rw [hdiff_eq]
    calc smallBallProb P X₀ χ (h₀ n) * ∫ ω, (∑ i : Fin B, g i * d_i i ω) ^ 2 ∂P
        ≤ smallBallProb P X₀ χ (h₀ n) *
            ∫ ω, ((B : ℝ) * ∑ i : Fin B, g i ^ 2 * d_i i ω ^ 2) ∂P := by
          refine mul_le_mul_of_nonneg_left
            (integral_mono hG_int
              ((integrable_finsetSum Finset.univ fun i _ ↦ (hd_int i).const_mul (g i ^ 2))
                |>.const_mul (B : ℝ)) fun ω ↦ ?_)
            hL.le
          dsimp only
          refine (sum_sq_fin_le fun i ↦ g i * d_i i ω).trans_eq ?_
          congr 1
          exact Finset.sum_congr rfl fun i _ ↦ mul_pow (g i) (d_i i ω) 2
      _ = (B : ℝ) * ∑ i : Fin B, g i ^ 2 *
            (smallBallProb P X₀ χ (h₀ n) * ∫ ω, d_i i ω ^ 2 ∂P) := by
          rw [integral_const_mul,
            integral_finsetSum Finset.univ fun i _ ↦ (hd_int i).const_mul (g i ^ 2)]
          have hsum_int : (∑ i : Fin B, ∫ ω, g i ^ 2 * d_i i ω ^ 2 ∂P) =
              ∑ i : Fin B, g i ^ 2 * ∫ ω, d_i i ω ^ 2 ∂P :=
            Finset.sum_congr rfl fun i _ ↦ integral_const_mul (g i ^ 2) _
          rw [hsum_int, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
      _ ≤ (B : ℝ) * ∑ i : Fin B, g i ^ 2 *
            (smallBallProb P X₀ χ (C i * h₀ n) * ∫ ω, d_i i ω ^ 2 ∂P) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (Nat.cast_nonneg B)
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (smallBallProb_mono P X₀ χ (by nlinarith [hC i, hb.1 n]))
              (integral_nonneg fun _ ↦ sq_nonneg _))
            (sq_nonneg _)
  -- Step 2: Imid n = L(h₀ n) * ∫ ((n : ℝ) * G_0)^2 → asymNormVarFactor K τ₀ C g
  let Imid : ℕ → ℝ := fun n ↦
    if hn : 1 ≤ n then
      smallBallProb P X₀ χ (h₀ n) *
        ∫ ω, ((n : ℝ) * biasReducedKernelWeight K C g (h₀ n) n X χ ⟨0, hn⟩ ω) ^ 2 ∂P
    else 0
  have hImid_lim : Tendsto Imid atTop (𝓝 (asymNormVarFactor K τ₀ C g)) := by
    let Ior : ℕ → ℝ := fun n ↦
      smallBallProb P X₀ χ (h₀ n) *
        ∫ ω, oracleRowWeight K C g (μK n) (h₀ n) χ (X₀ ω) ^ 2 ∂P
    suffices hdiff0 : Tendsto (fun n ↦ Imid n - Ior n) atTop (𝓝 0) by
      have h1 := hdiff0.add hor_lim
      rw [zero_add] at h1
      exact h1.congr fun n ↦ by dsimp only [Ior, μK]; ring
    have hupper_cs : Tendsto (fun n ↦
        Real.sqrt (Ediff n) * Real.sqrt (2 * Ediff n + 8 * Ior n)) atTop (𝓝 0) := by
      have hs1 : Tendsto (fun n ↦ Real.sqrt (Ediff n)) atTop (𝓝 0) :=
        (Real.continuous_sqrt.tendsto' 0 0 Real.sqrt_zero).comp hEdiff_zero
      have hs2 : Tendsto (fun n ↦ Real.sqrt (2 * Ediff n + 8 * Ior n)) atTop
          (𝓝 (Real.sqrt (2 * 0 + 8 * asymNormVarFactor K τ₀ C g))) :=
        (Real.continuous_sqrt.tendsto _).comp ((hEdiff_zero.const_mul 2).add (hor_lim.const_mul 8))
      simpa using hs1.mul hs2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using hupper_cs.neg) hupper_cs ?_ ?_
    · filter_upwards [hb.eventually_smallBallProb_pos] with n ⟨hn1, hL⟩
      suffices habs : |Imid n - Ior n| ≤
          Real.sqrt (Ediff n) * Real.sqrt (2 * Ediff n + 8 * Ior n) from
        neg_le_of_abs_le habs
      dsimp only [Imid, Ior, Ediff]
      simp only [hn1, ↓reduceDIte]
      let Wn : Ω → ℝ := fun ω ↦ (n : ℝ) * biasReducedKernelWeight K C g (h₀ n) n X χ ⟨0, hn1⟩ ω
      let Wor : Ω → ℝ := fun ω ↦ oracleRowWeight K C g (μK n) (h₀ n) χ (X 0 ω)
      have hWn_L2 : MemLp Wn 2 P :=
        MemLp.of_bound ((measurable_biasReducedKernelWeight hK.measurable C g (h₀ n) n hX_meas χ
          ⟨0, hn1⟩).const_mul _).aestronglyMeasurable ((n : ℝ) * ∑ i : Fin B, |g i|)
          (.of_forall fun ω ↦ by
            dsimp only [Wn]; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
            exact mul_le_mul_of_nonneg_left
              (abs_biasReducedKernelWeight_le hK.nonneg C g (h₀ n) n X χ ⟨0, hn1⟩ ω)
              (Nat.cast_nonneg _))
      have hμ_ge : ∀ i : Fin B, K 1 * smallBallProb P X₀ χ (h₀ n) ≤ μK n i := fun i ↦
        (mul_le_mul_of_nonneg_left
          (smallBallProb_mono P X₀ χ (by nlinarith [hC i, hb.1 n])) hK.2.2.1.le).trans
          (integral_kernel_bounds_smallBallProb (P := P) (χ := χ) hX₀ hK
            (mul_pos (hC_pos i) (hb.1 n))).1
      have hWor_L2 : MemLp Wor 2 P :=
        MemLp.of_bound ((measurable_oracleRowWeight hK.measurable C g (μK n) (h₀ n) χ).comp
          (hX_meas 0)).aestronglyMeasurable
          ((∑ i : Fin B, |g i|) * (K 0 / (K 1 * smallBallProb P X₀ χ (h₀ n))))
          (.of_forall fun ω ↦ by
            dsimp only [Wor]; rw [Real.norm_eq_abs]
            exact abs_oracleRowWeight_le hK g hL hμ_ge (h₀ n) χ (X 0 ω))
      have hWor_eq : ∫ ω, Wor ω ^ 2 ∂P = ∫ ω, oracleRowWeight K C g (μK n) (h₀ n) χ (X₀ ω) ^ 2 ∂P :=
        IdentDistrib.integral_eq
          (hX_id0.comp ((measurable_oracleRowWeight hK.measurable C g (μK n) (h₀ n) χ).pow_const 2))
      rw [← hWor_eq, ← mul_sub, abs_mul, abs_of_pos hL,
        ← integral_sub hWn_L2.integrable_sq hWor_L2.integrable_sq]
      have hpq : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr (by norm_num)
      have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
      have hcs := integral_mul_norm_le_Lp_mul_Lq hpq
        (h2 ▸ (hWn_L2.sub hWor_L2)) (h2 ▸ (hWn_L2.add hWor_L2))
      simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow] at hcs
      have hint_diff : |∫ ω, (Wn ω ^ 2 - Wor ω ^ 2) ∂P| ≤
          Real.sqrt (∫ ω, (Wn ω - Wor ω) ^ 2 ∂P) *
            Real.sqrt (∫ ω, (Wn ω + Wor ω) ^ 2 ∂P) := by
        calc |∫ ω, (Wn ω ^ 2 - Wor ω ^ 2) ∂P|
            ≤ ∫ ω, |Wn ω ^ 2 - Wor ω ^ 2| ∂P := by
              have hni : ‖∫ ω, (Wn ω ^ 2 - Wor ω ^ 2) ∂P‖ ≤
                  ∫ ω, ‖Wn ω ^ 2 - Wor ω ^ 2‖ ∂P := norm_integral_le_integral_norm _
              simpa only [Real.norm_eq_abs] using hni
          _ = ∫ ω, |Wn ω - Wor ω| * |Wn ω + Wor ω| ∂P :=
              integral_congr_ae (.of_forall fun ω ↦ by
                dsimp only; rw [← abs_mul]; congr 1; ring)
          _ ≤ _ := hcs
      have hsum_le : ∫ ω, (Wn ω + Wor ω) ^ 2 ∂P ≤
          2 * (∫ ω, (Wn ω - Wor ω) ^ 2 ∂P) + 8 * ∫ ω, Wor ω ^ 2 ∂P := by
        have hsub2_int : Integrable (fun ω ↦ 2 * (Wn ω - Wor ω) ^ 2) P :=
          (hWn_L2.sub hWor_L2).integrable_sq.const_mul 2
        have hWor2_int : Integrable (fun ω ↦ 8 * Wor ω ^ 2) P :=
          hWor_L2.integrable_sq.const_mul 8
        calc ∫ ω, (Wn ω + Wor ω) ^ 2 ∂P
            ≤ ∫ ω, (2 * (Wn ω - Wor ω) ^ 2 + 8 * Wor ω ^ 2) ∂P :=
              integral_mono (hWn_L2.add hWor_L2).integrable_sq (hsub2_int.add hWor2_int) fun ω ↦ by
                dsimp only [Pi.add_apply]; nlinarith [sq_nonneg ((Wn ω - Wor ω) - 2 * Wor ω)]
          _ = 2 * (∫ ω, (Wn ω - Wor ω) ^ 2 ∂P) + 8 * ∫ ω, Wor ω ^ 2 ∂P := by
              rw [integral_add hsub2_int hWor2_int, integral_const_mul, integral_const_mul]
      calc smallBallProb P X₀ χ (h₀ n) * |∫ ω, (Wn ω ^ 2 - Wor ω ^ 2) ∂P|
          ≤ smallBallProb P X₀ χ (h₀ n) *
              (Real.sqrt (∫ ω, (Wn ω - Wor ω) ^ 2 ∂P) *
                Real.sqrt (2 * (∫ ω, (Wn ω - Wor ω) ^ 2 ∂P) + 8 * ∫ ω, Wor ω ^ 2 ∂P)) :=
            mul_le_mul_of_nonneg_left
              (hint_diff.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum_le)
                (Real.sqrt_nonneg _))) hL.le
        _ = Real.sqrt (smallBallProb P X₀ χ (h₀ n) * ∫ ω, (Wn ω - Wor ω) ^ 2 ∂P) *
              Real.sqrt (2 * (smallBallProb P X₀ χ (h₀ n) * ∫ ω, (Wn ω - Wor ω) ^ 2 ∂P) +
                8 * (smallBallProb P X₀ χ (h₀ n) * ∫ ω, Wor ω ^ 2 ∂P)) := by
            have hL_sq : smallBallProb P X₀ χ (h₀ n) =
                Real.sqrt (smallBallProb P X₀ χ (h₀ n)) *
                  Real.sqrt (smallBallProb P X₀ χ (h₀ n)) :=
              (Real.mul_self_sqrt hL.le).symm
            nth_rw 1 [hL_sq]
            rw [show Real.sqrt (smallBallProb P X₀ χ (h₀ n)) *
                Real.sqrt (smallBallProb P X₀ χ (h₀ n)) *
                (Real.sqrt (∫ ω, (Wn ω - Wor ω) ^ 2 ∂P) *
                  Real.sqrt (2 * (∫ ω, (Wn ω - Wor ω) ^ 2 ∂P) + 8 * ∫ ω, Wor ω ^ 2 ∂P)) =
              (Real.sqrt (smallBallProb P X₀ χ (h₀ n)) *
                Real.sqrt (∫ ω, (Wn ω - Wor ω) ^ 2 ∂P)) *
              (Real.sqrt (smallBallProb P X₀ χ (h₀ n)) *
                Real.sqrt (2 * (∫ ω, (Wn ω - Wor ω) ^ 2 ∂P) + 8 * ∫ ω, Wor ω ^ 2 ∂P)) by ring,
              ← Real.sqrt_mul hL.le, ← Real.sqrt_mul hL.le]
            congr 2; ring
    · filter_upwards [hb.eventually_smallBallProb_pos] with n ⟨hn1, hL⟩
      suffices habs : |Imid n - Ior n| ≤
          Real.sqrt (Ediff n) * Real.sqrt (2 * Ediff n + 8 * Ior n) from
        le_of_abs_le habs
      dsimp only [Imid, Ior, Ediff]
      simp only [hn1, ↓reduceDIte]
      let Wn : Ω → ℝ := fun ω ↦ (n : ℝ) * biasReducedKernelWeight K C g (h₀ n) n X χ ⟨0, hn1⟩ ω
      let Wor : Ω → ℝ := fun ω ↦ oracleRowWeight K C g (μK n) (h₀ n) χ (X 0 ω)
      have hWn_L2 : MemLp Wn 2 P :=
        MemLp.of_bound ((measurable_biasReducedKernelWeight hK.measurable C g (h₀ n) n hX_meas χ
          ⟨0, hn1⟩).const_mul _).aestronglyMeasurable ((n : ℝ) * ∑ i : Fin B, |g i|)
          (.of_forall fun ω ↦ by
            dsimp only [Wn]; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
            exact mul_le_mul_of_nonneg_left
              (abs_biasReducedKernelWeight_le hK.nonneg C g (h₀ n) n X χ ⟨0, hn1⟩ ω)
              (Nat.cast_nonneg _))
      have hμ_ge : ∀ i : Fin B, K 1 * smallBallProb P X₀ χ (h₀ n) ≤ μK n i := fun i ↦
        (mul_le_mul_of_nonneg_left
          (smallBallProb_mono P X₀ χ (by nlinarith [hC i, hb.1 n])) hK.2.2.1.le).trans
          (integral_kernel_bounds_smallBallProb (P := P) (χ := χ) hX₀ hK
            (mul_pos (hC_pos i) (hb.1 n))).1
      have hWor_L2 : MemLp Wor 2 P :=
        MemLp.of_bound ((measurable_oracleRowWeight hK.measurable C g (μK n) (h₀ n) χ).comp
          (hX_meas 0)).aestronglyMeasurable
          ((∑ i : Fin B, |g i|) * (K 0 / (K 1 * smallBallProb P X₀ χ (h₀ n))))
          (.of_forall fun ω ↦ by
            dsimp only [Wor]; rw [Real.norm_eq_abs]
            exact abs_oracleRowWeight_le hK g hL hμ_ge (h₀ n) χ (X 0 ω))
      have hWor_eq : ∫ ω, Wor ω ^ 2 ∂P = ∫ ω, oracleRowWeight K C g (μK n) (h₀ n) χ (X₀ ω) ^ 2 ∂P :=
        IdentDistrib.integral_eq
          (hX_id0.comp ((measurable_oracleRowWeight hK.measurable C g (μK n) (h₀ n) χ).pow_const 2))
      rw [← hWor_eq, ← mul_sub, abs_mul, abs_of_pos hL,
        ← integral_sub hWn_L2.integrable_sq hWor_L2.integrable_sq]
      have hpq : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr (by norm_num)
      have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
      have hcs := integral_mul_norm_le_Lp_mul_Lq hpq
        (h2 ▸ (hWn_L2.sub hWor_L2)) (h2 ▸ (hWn_L2.add hWor_L2))
      simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow] at hcs
      have hint_diff : |∫ ω, (Wn ω ^ 2 - Wor ω ^ 2) ∂P| ≤
          Real.sqrt (∫ ω, (Wn ω - Wor ω) ^ 2 ∂P) *
            Real.sqrt (∫ ω, (Wn ω + Wor ω) ^ 2 ∂P) := by
        calc |∫ ω, (Wn ω ^ 2 - Wor ω ^ 2) ∂P|
            ≤ ∫ ω, |Wn ω ^ 2 - Wor ω ^ 2| ∂P := by
              have hni : ‖∫ ω, (Wn ω ^ 2 - Wor ω ^ 2) ∂P‖ ≤
                  ∫ ω, ‖Wn ω ^ 2 - Wor ω ^ 2‖ ∂P := norm_integral_le_integral_norm _
              simpa only [Real.norm_eq_abs] using hni
          _ = ∫ ω, |Wn ω - Wor ω| * |Wn ω + Wor ω| ∂P :=
              integral_congr_ae (.of_forall fun ω ↦ by
                dsimp only; rw [← abs_mul]; congr 1; ring)
          _ ≤ _ := hcs
      have hsum_le : ∫ ω, (Wn ω + Wor ω) ^ 2 ∂P ≤
          2 * (∫ ω, (Wn ω - Wor ω) ^ 2 ∂P) + 8 * ∫ ω, Wor ω ^ 2 ∂P := by
        have hsub2_int : Integrable (fun ω ↦ 2 * (Wn ω - Wor ω) ^ 2) P :=
          (hWn_L2.sub hWor_L2).integrable_sq.const_mul 2
        have hWor2_int : Integrable (fun ω ↦ 8 * Wor ω ^ 2) P :=
          hWor_L2.integrable_sq.const_mul 8
        calc ∫ ω, (Wn ω + Wor ω) ^ 2 ∂P
            ≤ ∫ ω, (2 * (Wn ω - Wor ω) ^ 2 + 8 * Wor ω ^ 2) ∂P :=
              integral_mono (hWn_L2.add hWor_L2).integrable_sq (hsub2_int.add hWor2_int) fun ω ↦ by
                dsimp only [Pi.add_apply]; nlinarith [sq_nonneg ((Wn ω - Wor ω) - 2 * Wor ω)]
          _ = 2 * (∫ ω, (Wn ω - Wor ω) ^ 2 ∂P) + 8 * ∫ ω, Wor ω ^ 2 ∂P := by
              rw [integral_add hsub2_int hWor2_int, integral_const_mul, integral_const_mul]
      calc smallBallProb P X₀ χ (h₀ n) * |∫ ω, (Wn ω ^ 2 - Wor ω ^ 2) ∂P|
          ≤ smallBallProb P X₀ χ (h₀ n) *
              (Real.sqrt (∫ ω, (Wn ω - Wor ω) ^ 2 ∂P) *
                Real.sqrt (2 * (∫ ω, (Wn ω - Wor ω) ^ 2 ∂P) + 8 * ∫ ω, Wor ω ^ 2 ∂P)) :=
            mul_le_mul_of_nonneg_left
              (hint_diff.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum_le)
                (Real.sqrt_nonneg _))) hL.le
        _ = Real.sqrt (smallBallProb P X₀ χ (h₀ n) * ∫ ω, (Wn ω - Wor ω) ^ 2 ∂P) *
              Real.sqrt (2 * (smallBallProb P X₀ χ (h₀ n) * ∫ ω, (Wn ω - Wor ω) ^ 2 ∂P) +
                8 * (smallBallProb P X₀ χ (h₀ n) * ∫ ω, Wor ω ^ 2 ∂P)) := by
            have hL_sq : smallBallProb P X₀ χ (h₀ n) =
                Real.sqrt (smallBallProb P X₀ χ (h₀ n)) *
                  Real.sqrt (smallBallProb P X₀ χ (h₀ n)) :=
              (Real.mul_self_sqrt hL.le).symm
            nth_rw 1 [hL_sq]
            rw [show Real.sqrt (smallBallProb P X₀ χ (h₀ n)) *
                Real.sqrt (smallBallProb P X₀ χ (h₀ n)) *
                (Real.sqrt (∫ ω, (Wn ω - Wor ω) ^ 2 ∂P) *
                  Real.sqrt (2 * (∫ ω, (Wn ω - Wor ω) ^ 2 ∂P) + 8 * ∫ ω, Wor ω ^ 2 ∂P)) =
              (Real.sqrt (smallBallProb P X₀ χ (h₀ n)) *
                Real.sqrt (∫ ω, (Wn ω - Wor ω) ^ 2 ∂P)) *
              (Real.sqrt (smallBallProb P X₀ χ (h₀ n)) *
                Real.sqrt (2 * (∫ ω, (Wn ω - Wor ω) ^ 2 ∂P) + 8 * ∫ ω, Wor ω ^ 2 ∂P)) by ring,
              ← Real.sqrt_mul hL.le, ← Real.sqrt_mul hL.le]
            congr 2; ring
  -- Step 3: Replace D n (X 0 ω) with D n χ via local continuity on ‖x - χ‖ ≤ Cmax * h₀ n
  obtain ⟨cD, hcD_pos, hD_ev⟩ := hD_lower
  suffices hD_diff : Tendsto (fun n : ℕ ↦
      (if hn : 1 ≤ n then
        ((n : ℝ) * smallBallProb P X₀ χ (h₀ n) / D n χ) *
          ((n : ℝ) * ∫ ω, biasReducedKernelWeight K C g (h₀ n) n X χ ⟨0, hn⟩ ω ^ 2 *
            D n (X (⟨0, hn⟩ : Fin n) ω) ∂P)
      else 0) - Imid n) atTop (𝓝 0) by
    simpa using hD_diff.add hImid_lim
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η : ℝ := ε / (2 * (asymNormVarFactor K τ₀ C g + 1))
  have hη_pos : 0 < η := div_pos hε (by positivity)
  obtain ⟨δ, hδ_pos, hD_loc⟩ := hD_cont η hη_pos
  have hImid_lt : ∀ᶠ n in atTop, Imid n < asymNormVarFactor K τ₀ C g + 1 :=
    (tendsto_order.mp hImid_lim).2 _ (lt_add_one _)
  filter_upwards [hb.eventually_smallBallProb_pos, hD_ev, hD_loc, hImid_lt,
    eventually_atTop.mpr (Metric.tendsto_atTop.mp hb.2.1 (δ / Cmax) (by positivity))]
    with n ⟨hn1, hL⟩ hDn_pos hDn_loc hIm_lt hh_lt
  have hD_pos : 0 < D n χ := hcD_pos.trans_le hDn_pos
  have hh₀ : 0 < h₀ n := hb.1 n
  have hCh_le : Cmax * h₀ n ≤ δ := by
    have hd : dist (h₀ n) 0 < δ / Cmax := hh_lt
    rw [Real.dist_eq, sub_zero, abs_of_pos hh₀, lt_div_iff₀' hCmax_pos] at hd
    exact hd.le
  rw [Real.dist_eq, sub_zero]
  dsimp only [Imid]
  simp only [hn1, ↓reduceDIte]
  let G0 : Ω → ℝ := biasReducedKernelWeight K C g (h₀ n) n X χ ⟨0, hn1⟩
  have hG0_meas : Measurable G0 :=
    measurable_biasReducedKernelWeight hK.measurable C g (h₀ n) n hX_meas χ ⟨0, hn1⟩
  have hG0_bdd : ∀ ω, |G0 ω| ≤ ∑ i : Fin B, |g i| :=
    abs_biasReducedKernelWeight_le hK.nonneg C g (h₀ n) n X χ ⟨0, hn1⟩
  have hG0_sq_int : Integrable (fun ω ↦ G0 ω ^ 2) P :=
    Integrable.of_bound (hG0_meas.pow_const 2).aestronglyMeasurable ((∑ i : Fin B, |g i|) ^ 2)
      (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hG0_bdd ω) 2)
  have hG0D_int : Integrable (fun ω ↦ G0 ω ^ 2 * D n (X 0 ω)) P := by
    refine Integrable.of_bound
      ((hG0_meas.pow_const 2).mul ((hD_meas n).comp (hX_meas 0))).aestronglyMeasurable
      ((∑ i : Fin B, |g i|) ^ 2 * ((1 + η) * D n χ)) (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    by_cases hω : ‖X 0 ω - χ‖ ≤ Cmax * h₀ n
    · have hd1 := hDn_loc (X 0 ω) (hω.trans hCh_le)
      have hD_le : |D n (X 0 ω)| ≤ (1 + η) * D n χ := by
        linarith [abs_sub_abs_le_abs_sub (D n (X 0 ω)) (D n χ), abs_of_pos hD_pos]
      refine mul_le_mul ?_ hD_le (abs_nonneg _) (sq_nonneg _)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hG0_bdd ω) 2
    · push Not at hω
      have hg0 : G0 ω = 0 :=
        biasReducedKernelWeight_eq_zero_of_gt hK hC_pos g hh₀ hCmax n X χ ⟨0, hn1⟩ ω hω
      rw [hg0, zero_pow two_ne_zero, zero_mul]
      positivity
  have hcomb : ((n : ℝ) * smallBallProb P X₀ χ (h₀ n) / D n χ) *
        ((n : ℝ) * ∫ ω, G0 ω ^ 2 * D n (X 0 ω) ∂P) -
      smallBallProb P X₀ χ (h₀ n) * ∫ ω, ((n : ℝ) * G0 ω) ^ 2 ∂P =
      ((n : ℝ) ^ 2 * smallBallProb P X₀ χ (h₀ n) / D n χ) *
        ∫ ω, G0 ω ^ 2 * (D n (X 0 ω) - D n χ) ∂P := by
    have hsub_eq : (fun ω ↦ G0 ω ^ 2 * (D n (X 0 ω) - D n χ)) =
        fun ω ↦ G0 ω ^ 2 * D n (X 0 ω) - D n χ * G0 ω ^ 2 := by ext ω; ring
    have hmul_sq : ∫ ω, ((n : ℝ) * G0 ω) ^ 2 ∂P = (n : ℝ) ^ 2 * ∫ ω, G0 ω ^ 2 ∂P := by
      simp_rw [mul_pow]; exact integral_const_mul _ _
    rw [hsub_eq, integral_sub hG0D_int (hG0_sq_int.const_mul (D n χ)), integral_const_mul, hmul_sq]
    have hD_ne : D n χ ≠ 0 := hD_pos.ne'
    field_simp
  change |((n : ℝ) * smallBallProb P X₀ χ (h₀ n) / D n χ) *
      ((n : ℝ) * ∫ ω, G0 ω ^ 2 * D n (X 0 ω) ∂P) -
    smallBallProb P X₀ χ (h₀ n) * ∫ ω, ((n : ℝ) * G0 ω) ^ 2 ∂P| < ε
  rw [hcomb, abs_mul, abs_of_nonneg (by positivity)]
  have hint_le : |∫ ω, G0 ω ^ 2 * (D n (X 0 ω) - D n χ) ∂P| ≤
      (η * D n χ) * ∫ ω, G0 ω ^ 2 ∂P := by
    have hsub_int : Integrable (fun ω ↦ G0 ω ^ 2 * (D n (X 0 ω) - D n χ)) P :=
      (hG0D_int.sub (hG0_sq_int.const_mul (D n χ))).congr (.of_forall fun ω ↦ by dsimp; ring)
    calc |∫ ω, G0 ω ^ 2 * (D n (X 0 ω) - D n χ) ∂P|
        ≤ ∫ ω, |G0 ω ^ 2 * (D n (X 0 ω) - D n χ)| ∂P := by
          have hni : ‖∫ ω, G0 ω ^ 2 * (D n (X 0 ω) - D n χ) ∂P‖ ≤
              ∫ ω, ‖G0 ω ^ 2 * (D n (X 0 ω) - D n χ)‖ ∂P := norm_integral_le_integral_norm _
          simpa only [Real.norm_eq_abs] using hni
      _ ≤ ∫ ω, (η * D n χ) * G0 ω ^ 2 ∂P := by
          refine integral_mono hsub_int.norm (hG0_sq_int.const_mul _) fun ω ↦ ?_
          dsimp only
          rw [abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm]
          by_cases hω : ‖X 0 ω - χ‖ ≤ Cmax * h₀ n
          · exact mul_le_mul_of_nonneg_right (hDn_loc (X 0 ω) (hω.trans hCh_le)) (sq_nonneg _)
          · push Not at hω
            have hg0 : G0 ω = 0 :=
              biasReducedKernelWeight_eq_zero_of_gt hK hC_pos g hh₀ hCmax n X χ ⟨0, hn1⟩ ω hω
            simp [hg0]
      _ = (η * D n χ) * ∫ ω, G0 ω ^ 2 ∂P := integral_const_mul _ _
  have hmul_sq : smallBallProb P X₀ χ (h₀ n) * ((n : ℝ) ^ 2 * ∫ ω, G0 ω ^ 2 ∂P) =
      smallBallProb P X₀ χ (h₀ n) * ∫ ω, ((n : ℝ) * G0 ω) ^ 2 ∂P := by
    simp_rw [mul_pow]; rw [integral_const_mul]
  have hIm_eq : smallBallProb P X₀ χ (h₀ n) * ∫ ω, ((n : ℝ) * G0 ω) ^ 2 ∂P = Imid n := by
    dsimp only [Imid, G0]; simp only [hn1, ↓reduceDIte]
  calc ((n : ℝ) ^ 2 * smallBallProb P X₀ χ (h₀ n) / D n χ) *
        |∫ ω, G0 ω ^ 2 * (D n (X 0 ω) - D n χ) ∂P|
      ≤ ((n : ℝ) ^ 2 * smallBallProb P X₀ χ (h₀ n) / D n χ) *
          ((η * D n χ) * ∫ ω, G0 ω ^ 2 ∂P) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = η * (smallBallProb P X₀ χ (h₀ n) * ((n : ℝ) ^ 2 * ∫ ω, G0 ω ^ 2 ∂P)) := by
        have hD_ne : D n χ ≠ 0 := hD_pos.ne'
        field_simp
    _ = η * Imid n := by rw [hmul_sq, hIm_eq]
    _ ≤ η * (asymNormVarFactor K τ₀ C g + 1) :=
        mul_le_mul_of_nonneg_left hIm_lt.le hη_pos.le
    _ = ε / 2 := by
        have hfac_ne : asymNormVarFactor K τ₀ C g + 1 ≠ 0 := by linarith only [hΓ_nn]
        dsimp only [η]
        field_simp
    _ < ε := half_lt_self hε


end Helpers

end Papers.arxiv_2511_16389
