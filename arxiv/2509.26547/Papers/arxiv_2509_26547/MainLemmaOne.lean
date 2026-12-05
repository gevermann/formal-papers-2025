module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Tolsa, "Riesz transforms and the
   BAUPP and BWGL criteria for uniform rectifiability", arXiv:2509.26547v1,
   https://arxiv.org/abs/2509.26547v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_26547.MainLemmaOneBounds

/-!
# Lemma 1: Uniform Lower Bound on Cylinder Riesz Means for arXiv:2509.26547

This module completes the formalization of Lemma `lem1` from Section 2 of Xavier Tolsa's paper
*Riesz transforms and the BAUP and BWGL criteria for uniform rectifiability* (`arXiv:2509.26547`,
lines 438–560): thin-boundary dyadic-annuli collar bounds (`\eqref{eqfuf4}`) and the assembly of
`lemma1` and `lemma1_unrotated`.

## Main declarations

* `Papers.«arxiv-2509.26547».lemma1`: uniform lower bound $\tau(n, C) > 0$ on
  $\|m_{P_t}(T_{\Phi_*\mu, \varepsilon_{\mathrm{tr}}}^n \mathbf{1}_{B(\Phi x_R, 4\ell(R))}) -
  m_{P_b}(T_{\Phi_*\mu, \varepsilon_{\mathrm{tr}}}^n \mathbf{1}_{B(\Phi x_R, 4\ell(R))})\|$
  in rotated coordinates.
* `Papers.«arxiv-2509.26547».lemma1_unrotated`: equivalent lower bound on the unrotated cylinders
  $\Phi^{-1}(P_t)$ and $\Phi^{-1}(P_b)$ with respect to $\mu$.

## Source correspondence

* `BAUP-BWGL.tex` (`arXiv:2509.26547`, Lemma `lem1`, lines
  438–560).

## Formalization notes

Minor typographical slips (such as `S_b` at line 521) are noted in
`README.md#formalization-notes`.
-/

public section

open Set Filter Metric MeasureTheory Measure
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2509_26547

private lemma mem_cube_ball_iff {m : ℕ} {E : Set (EuclideanSpace ℝ (Fin m))}
    {D : DavidSemmesLattice m E} {Q : D.Cube} {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ Q.ball ↔ dist x Q.center < 2 * Q.sideLength := Metric.mem_ball

/-! ### 1. Thin-Boundary Dyadic-Annuli Collar Bound -/

section ThinBoundaryCollar

private lemma exists_nat_log_dyadic_bracket {b : ℕ} (hb : 1 < b) {x : ℝ} (hx : 1 ≤ x) :
    ∃ k : ℕ, k ≤ Nat.log b (Nat.floor x) ∧ (b : ℝ) ^ k ≤ x ∧ x < (b : ℝ) ^ (k + 1) := by
  have hm_pos : 0 < Nat.floor x := Nat.floor_pos.mpr hx
  exact ⟨Nat.log b (Nat.floor x), le_rfl,
    (by exact_mod_cast Nat.pow_log_le_self b hm_pos.ne' : (b : ℝ) ^ _ ≤ _).trans
      (Nat.floor_le (by linarith)),
    (Nat.lt_floor_add_one x).trans_le (by exact_mod_cast Nat.lt_pow_succ_log_self hb _)⟩

private lemma nat_log_two_floor_add_one_le_two_sqrt {x : ℝ} (hx : 1 ≤ x) :
    ((Nat.log 2 (Nat.floor x) : ℝ) + 1) ≤ 2 * x ^ ((1 / 2 : ℝ)) := by
  have hquad_pow : ∀ k : ℕ, (k + 1) ^ 2 ≤ 4 * 2 ^ k := fun k ↦ by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rcases k with _ | _ | k
      · norm_num
      · norm_num
      · have hmul : (k + 4) ^ 2 ≤ 2 * (k + 3) ^ 2 :=
          calc (k + 4) ^ 2 ≤ (k + 4) ^ 2 + (k ^ 2 + 4 * k + 2) := Nat.le_add_right _ _
            _ = 2 * (k + 3) ^ 2 := by ring
        calc (k + 1 + 1 + 1 + 1) ^ 2 = (k + 4) ^ 2 := by ring
          _ ≤ 2 * (k + 3) ^ 2 := hmul
          _ = 2 * (k + 1 + 1 + 1) ^ 2 := by ring
          _ ≤ 2 * (4 * 2 ^ (k + 1 + 1)) := Nat.mul_le_mul_left 2 ih
          _ = 4 * 2 ^ (k + 1 + 1 + 1) := by ring
  set k := Nat.log 2 (Nat.floor x)
  have hk_pow : (2 : ℝ) ^ k ≤ x :=
    (by exact_mod_cast Nat.pow_log_le_self 2 (Nat.floor_pos.mpr hx).ne' : (2 : ℝ) ^ k ≤ _).trans
      (Nat.floor_le (by linarith))
  have hsq : ((k : ℝ) + 1) ^ 2 ≤ 4 * x := by
    have hnat : ((k + 1) ^ 2 : ℝ) ≤ (4 * 2 ^ k : ℝ) := by exact_mod_cast hquad_pow k
    nlinarith
  calc ((k : ℝ) + 1) = (((k : ℝ) + 1) ^ 2) ^ ((1 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast ((k : ℝ) + 1) 2, ← Real.rpow_mul (by positivity)]; norm_num
    _ ≤ (4 * x) ^ ((1 / 2 : ℝ)) := Real.rpow_le_rpow (by positivity) hsq (by norm_num)
    _ = 2 * x ^ ((1 / 2 : ℝ)) := by
        rw [Real.mul_rpow (by positivity) (by linarith),
          show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
          ← Real.rpow_mul (by positivity)]; norm_num

private lemma lintegral_biUnion_range_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (S : Set α) (B : ℕ → Set α) (K : ℕ) (hcov : S ⊆ ⋃ k ∈ Finset.range (K + 1), B k)
    (f : α → ℝ≥0∞) {M : ℝ} (_hM : 0 ≤ M)
    (hsh : ∀ k : ℕ, ∫⁻ x in B k, f x ∂μ ≤ ENNReal.ofReal M) :
    ∫⁻ x in S, f x ∂μ ≤ ENNReal.ofReal (((K : ℝ) + 1) * M) := by
  have hrec : ∀ m : ℕ,
      ∫⁻ x in (⋃ k ∈ Finset.range (m + 1), B k), f x ∂μ ≤
        ((m : ℝ≥0∞) + 1) * ENNReal.ofReal M := by
    intro m; induction m with
    | zero => simpa using hsh 0
    | succ m ih =>
      have hU : (⋃ k ∈ Finset.range (m + 1 + 1), B k) =
          (⋃ k ∈ Finset.range (m + 1), B k) ∪ B (m + 1) := by
        rw [Finset.range_add_one, Finset.set_biUnion_insert, Set.union_comm]
      rw [hU]
      refine (lintegral_union_le f (⋃ k ∈ Finset.range (m + 1), B k) (B (m + 1))).trans ?_
      refine (add_le_add ih (hsh (m + 1))).trans_eq ?_
      push_cast; ring
  refine (lintegral_mono_set hcov).trans ((hrec K).trans_eq ?_)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one,
    ← ENNReal.ofReal_mul (by positivity)]

private lemma lintegral_iUnion_geom_half_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (S : Set α) (B : ℕ → Set α) (hcov : S ⊆ ⋃ k : ℕ, B k) (f : α → ℝ≥0∞) {M : ℝ} (hM : 0 ≤ M)
    (hsh : ∀ k : ℕ, ∫⁻ x in B k, f x ∂μ ≤ ENNReal.ofReal M * (ENNReal.ofReal (1 / 2 : ℝ)) ^ k) :
    ∫⁻ x in S, f x ∂μ ≤ ENNReal.ofReal (2 * M) := by
  refine ((lintegral_mono_set hcov).trans (lintegral_iUnion_le _ _)).trans ?_
  refine (tsum_le_tsum hsh).trans_eq ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
    show (1 - ENNReal.ofReal (1 / 2 : ℝ))⁻¹ = ENNReal.ofReal 2 by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num),
        ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 1 - 1 / 2)]; norm_num,
    ← ENNReal.ofReal_mul hM]
  congr 1; ring

private lemma pointwise_collar_bound_of_slab_diff {n : ℕ} {A ε_tr h d : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    (hug : HasUpperGrowth n A μ) (_hε_tr : 0 < ε_tr) (hh : 0 < h) (hd : 0 < d)
    {S : Set (EuclideanSpace ℝ (Fin (n + 1)))} {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hS_dist : ∀ y ∈ S, d ≤ ‖x - y‖)
    (hS_vert : ∀ y ∈ S, |x (Fin.last n) - y (Fin.last n)| ≤ h) :
    |truncatedRieszCoord n μ ε_tr (S.indicator 1) (Fin.last n) x| ≤
      if h < d then (2 * (2 : ℝ) ^ n * A) * (h / d)
      else (4 * (2 : ℝ) ^ n * A) * (h / d) ^ ((1 / 2 : ℝ)) := by
  have hA : 0 < A := hug.1
  let E := {y : EuclideanSpace ℝ (Fin (n + 1)) | ε_tr < dist x y}
  have hEm : MeasurableSet E := measurableSet_dist_gt x ε_tr
  have hsub_compl : S ∩ E ⊆ (Metric.ball x d)ᶜ := fun y ⟨hyS, _⟩ hball ↦ by
    rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hball; linarith [hS_dist y hyS]
  have htail : ∀ {R : ℝ} (hR : 0 < R),
      ∫⁻ y in (Metric.ball x R)ᶜ,
        ENNReal.ofReal (min h ‖x - y‖ * ‖x - y‖ ^ (-(n : ℝ) - 1)) ∂μ ≤
        ENNReal.ofReal ((2 * (2 : ℝ) ^ n * A) * (h / R)) := fun {R} hR ↦ by
    calc ∫⁻ y in (Metric.ball x R)ᶜ,
          ENNReal.ofReal (min h ‖x - y‖ * ‖x - y‖ ^ (-(n : ℝ) - 1)) ∂μ
        ≤ ∫⁻ y in (Metric.ball x R)ᶜ, ENNReal.ofReal (h * ‖x - y‖ ^ (-(n : ℝ) - 1)) ∂μ :=
          setLIntegral_mono' measurableSet_ball.compl fun _ _ ↦ ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg (norm_nonneg _) _))
      _ = ENNReal.ofReal h *
            ∫⁻ y in (Metric.ball x R)ᶜ, ENNReal.ofReal (‖x - y‖ ^ (-(n : ℝ) - 1)) ∂μ := by
          simp_rw [ENNReal.ofReal_mul hh.le]; exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal h * ENNReal.ofReal (2 * (2 : ℝ) ^ n * A * R⁻¹) :=
          mul_le_mul_right (setLIntegral_rpow_neg_succ_le hug x hR) _
      _ = ENNReal.ofReal ((2 * (2 : ℝ) ^ n * A) * (h / R)) := by
          rw [← ENNReal.ofReal_mul hh.le, div_eq_mul_inv]; congr 1; ring
  have hle1 : ∫⁻ y in E, ‖(S.indicator (1 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y) *
        rieszCoordKernel n (Fin.last n) (x - y)‖ₑ ∂μ ≤
      ∫⁻ y in (Metric.ball x d)ᶜ,
        ENNReal.ofReal (min h ‖x - y‖ * ‖x - y‖ ^ (-(n : ℝ) - 1)) ∂μ := by
    rw [← lintegral_indicator hEm, ← lintegral_indicator measurableSet_ball.compl]
    refine lintegral_mono fun y ↦ ?_
    by_cases hyE : y ∈ E
    · rw [Set.indicator_of_mem hyE]
      by_cases hyS : y ∈ S
      · rw [Set.indicator_of_mem (hsub_compl ⟨hyS, hyE⟩), ← ofReal_norm, Real.norm_eq_abs,
          Set.indicator_of_mem hyS, Pi.one_apply, one_mul]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [rieszCoordKernel_eq_mul, PiLp.sub_apply, abs_mul,
          abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), mul_comm]
        exact mul_le_mul_of_nonneg_right (le_min (hS_vert y hyS)
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) (Fin.last n)))
          (Real.rpow_nonneg (norm_nonneg _) _)
      · simp [hyS]
    · rw [Set.indicator_of_notMem hyE]; exact bot_le
  have hmaj : |truncatedRieszCoord n μ ε_tr (S.indicator 1) (Fin.last n) x| ≤
      ENNReal.toReal (∫⁻ y in (Metric.ball x d)ᶜ,
        ENNReal.ofReal (min h ‖x - y‖ * ‖x - y‖ ^ (-(n : ℝ) - 1)) ∂μ) := by
    rw [truncatedRieszCoord_apply]
    have h1 := eNorm_integral_le_lintegral_eNorm
      (fun y ↦ (S.indicator (1 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y) *
        rieszCoordKernel n (Fin.last n) (x - y)) (μ := μ.restrict E)
    rw [← ofReal_norm, Real.norm_eq_abs] at h1
    exact ((ENNReal.ofReal_le_iff_le_toReal
      ((hle1.trans_lt ((htail hd).trans_lt ENNReal.ofReal_lt_top)).ne)).mp h1).trans
      (ENNReal.toReal_mono ((htail hd).trans_lt ENNReal.ofReal_lt_top).ne hle1)
  split_ifs with hhd
  · exact hmaj.trans ((ENNReal.toReal_mono ENNReal.ofReal_ne_top (htail hd)).trans_eq
      (ENNReal.toReal_ofReal (by positivity)))
  · push Not at hhd
    have hfar_h : ∫⁻ y in (Metric.ball x h)ᶜ,
        ENNReal.ofReal (min h ‖x - y‖ * ‖x - y‖ ^ (-(n : ℝ) - 1)) ∂μ ≤
        ENNReal.ofReal (2 * (2 : ℝ) ^ n * A) := by simpa [div_self hh.ne'] using htail hh
    let K₀ := Nat.log 2 (Nat.floor (h / d))
    let B_sh : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1))) := fun k ↦
      {y | (2 : ℝ) ^ k * d ≤ ‖x - y‖ ∧ ‖x - y‖ < (2 : ℝ) ^ (k + 1) * d}
    have hcov_ann : Metric.ball x h \ Metric.ball x d ⊆
        ⋃ k ∈ Finset.range (K₀ + 1), B_sh k := by
      intro y ⟨hyh, hyd⟩
      have hge : d ≤ ‖x - y‖ := by rwa [Metric.mem_ball, not_lt, dist_comm, dist_eq_norm] at hyd
      have hlt : ‖x - y‖ < h := by rwa [Metric.mem_ball, dist_comm, dist_eq_norm] at hyh
      obtain ⟨k, hkle_log, hlo, hhi⟩ :=
        exists_nat_log_dyadic_bracket (by norm_num : 1 < 2) ((one_le_div hd).mpr hge)
      have hk_le : k ≤ K₀ :=
        hkle_log.trans (Nat.log_mono_right
          (Nat.floor_mono ((div_le_div_iff_of_pos_right hd).mpr hlt.le)))
      refine mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le), ?_, ?_⟩
      · rwa [le_div_iff₀ hd] at hlo
      · rwa [div_lt_iff₀ hd] at hhi
    have hann_bound : ∫⁻ y in Metric.ball x h \ Metric.ball x d,
        ENNReal.ofReal (min h ‖x - y‖ * ‖x - y‖ ^ (-(n : ℝ) - 1)) ∂μ ≤
        ENNReal.ofReal (((K₀ : ℝ) + 1) * ((2 : ℝ) ^ n * A)) := by
      refine lintegral_biUnion_range_le _ _ K₀ hcov_ann _ (by positivity) fun k ↦ ?_
      have hnm : Measurable fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ ‖x - y‖ :=
        (continuous_const.sub continuous_id).norm.measurable
      have hBm : MeasurableSet (B_sh k) :=
        (measurableSet_le measurable_const hnm).inter (measurableSet_lt hnm measurable_const)
      have hmeas : μ (B_sh k) ≤ ENNReal.ofReal (A * ((2 : ℝ) ^ (k + 1) * d) ^ n) :=
        (measure_mono fun y hy ↦ by rw [Metric.mem_ball, dist_comm, dist_eq_norm]; exact hy.2).trans
          (hug.2 x ((2 : ℝ) ^ (k + 1) * d) (by positivity))
      refine (setLIntegral_mono'
        (g := fun _ ↦ ENNReal.ofReal (((2 : ℝ) ^ k * d) ^ (-(n : ℝ)))) hBm fun y hy ↦
        ENNReal.ofReal_le_ofReal ?_).trans ?_
      · have hxy_pos : 0 < ‖x - y‖ := lt_of_lt_of_le (by positivity) hy.1
        calc min h ‖x - y‖ * ‖x - y‖ ^ (-(n : ℝ) - 1) ≤ ‖x - y‖ * ‖x - y‖ ^ (-(n : ℝ) - 1) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hxy_pos.le _)
          _ = ‖x - y‖ ^ (-(n : ℝ)) := by
              rw [mul_comm, ← Real.rpow_add_one hxy_pos.ne']; congr 1; ring
          _ ≤ ((2 : ℝ) ^ k * d) ^ (-(n : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hy.1
                (by linarith [Nat.cast_nonneg (α := ℝ) n])
      · rw [setLIntegral_const]; refine (mul_le_mul_right hmeas _).trans_eq ?_
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
        rw [Real.rpow_neg (by positivity), Real.rpow_natCast, mul_pow, mul_pow, mul_inv,
          show ((2 : ℝ) ^ (k + 1)) ^ n = (2 : ℝ) ^ n * ((2 : ℝ) ^ k) ^ n by ring]
        field_simp [(by positivity : ((2 : ℝ) ^ k) ^ n ≠ 0), (by positivity : d ^ n ≠ 0)]
    have htot_enn : ∫⁻ y in (Metric.ball x d)ᶜ,
        ENNReal.ofReal (min h ‖x - y‖ * ‖x - y‖ ^ (-(n : ℝ) - 1)) ∂μ ≤
        ENNReal.ofReal ((4 * (2 : ℝ) ^ n * A) * (h / d) ^ ((1 / 2 : ℝ))) := by
      have hsplit : (Metric.ball x d)ᶜ ⊆ (Metric.ball x h \ Metric.ball x d) ∪ (Metric.ball x h)ᶜ :=
        fun y hy ↦ by
          by_cases hyh : y ∈ Metric.ball x h
          · exact Or.inl ⟨hyh, hy⟩
          · exact Or.inr hyh
      refine ((lintegral_mono_set hsplit).trans (lintegral_union_le _ _ _)).trans
        ((add_le_add hann_bound hfar_h).trans ?_)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; refine ENNReal.ofReal_le_ofReal ?_
      have h1_le_hd : 1 ≤ h / d := (one_le_div hd).mpr hhd
      have hlog := nat_log_two_floor_add_one_le_two_sqrt h1_le_hd
      have h1_rpow : 1 ≤ (h / d) ^ ((1 / 2 : ℝ)) := Real.one_le_rpow h1_le_hd (by norm_num)
      dsimp [K₀] at hlog ⊢
      have hmul_c : ((Nat.log 2 (Nat.floor (h / d)) : ℝ) + 1) * ((2 : ℝ) ^ n * A) ≤
          (2 * (h / d) ^ ((1 / 2 : ℝ))) * ((2 : ℝ) ^ n * A) :=
        mul_le_mul_of_nonneg_right hlog (by positivity)
      have hmul_2 : 2 * (2 : ℝ) ^ n * A ≤ (2 * (h / d) ^ ((1 / 2 : ℝ))) * ((2 : ℝ) ^ n * A) :=
        calc 2 * (2 : ℝ) ^ n * A = (2 * 1) * ((2 : ℝ) ^ n * A) := by ring
          _ ≤ (2 * (h / d) ^ ((1 / 2 : ℝ))) * ((2 : ℝ) ^ n * A) := by gcongr
      linarith
    exact hmaj.trans ((ENNReal.toReal_mono ENNReal.ofReal_ne_top htot_enn).trans_eq
      (ENNReal.toReal_ofReal (by positivity)))

private lemma real_measure_cylinder_shell_le {n : ℕ} {C : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} (hμ : IsADRegularMeasureWith n C μ)
    {D : DavidSemmesLattice (n + 1) μ.support} {Q : D.Cube}
    {m N : ℕ} {δ ε₁ : ℝ} (cfg : CylinderPair n C μ D Q m N δ ε₁)
    {P : ClosedCylinder n}
    (hP_c : P.axisCenter = (cfg.Φ (Q.ancestor cfg.j).center).initCoords ∧ P.radius = cfg.r)
    (hP_ball : P.carrier ⊆
      Metric.ball (cfg.Φ (Q.ancestor cfg.j).center) (4 * (Q.ancestor cfg.j).sideLength))
    (hP_meas : C⁻¹ * (1 / 16 : ℝ) ^ n * cfg.r ^ n ≤ (Measure.map cfg.Φ μ).real P.carrier)
    {s : ℝ} (hs : 0 < s) :
    let μ_rot := Measure.map cfg.Φ μ
    let c := (cfg.Φ (Q.ancestor cfg.j).center).initCoords
    let C_shell := 200 * ((8 : ℝ) ^ (n + 1) * C) * (12 : ℝ) ^ n * C * (16 : ℝ) ^ n
    μ_rot.real {x ∈ P.carrier | cfg.r - dist x.initCoords c ≤ s} ≤
      C_shell * (s / cfg.r) * μ_rot.real P.carrier := by
  intro μ_rot c C_shell
  have hC := hμ.pos_constant; have hr_pos : 0 < cfg.r := cfg.r_pos
  set s_j := (Q.ancestor cfg.j).sideLength; have hs_j : 0 < s_j := (Q.ancestor cfg.j).sideLength_pos
  have hsub : {x ∈ P.carrier | cfg.r - dist x.initCoords c ≤ s} ⊆
      Metric.closedBall (cfg.Φ (Q.ancestor cfg.j).center) (5 * s_j) ∩
        {y | |dist y.initCoords c - cfg.r| ≤ s} := by
    intro x ⟨hxP, hxs⟩
    refine ⟨Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) (hP_ball hxP)), ?_⟩
    have hx_dist := (ClosedCylinder.mem_carrier_iff.mp hxP).1
    rw [hP_c.1, hP_c.2] at hx_dist
    rw [Set.mem_ofPred_eq, abs_le]
    exact ⟨by linarith, by linarith⟩
  have hreal1 : μ_rot.real {x ∈ P.carrier | cfg.r - dist x.initCoords c ≤ s} ≤
      200 * ((8 : ℝ) ^ (n + 1) * C) * (6 * s_j) ^ n / s_j * s := by
    rw [Measure.real,
      ← ENNReal.toReal_ofReal (by positivity :
        0 ≤ 200 * ((8 : ℝ) ^ (n + 1) * C) * (6 * s_j) ^ n / s_j * s)]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono hsub).trans (cfg.hthin s hs))
  have hsj_le_r : s_j ≤ (8 / 5 : ℝ) * cfg.r := by linarith [cfg.hr_lo]
  have hpow6 : (6 * s_j) ^ n / s_j ≤ (12 : ℝ) ^ n * (cfg.r ^ n / cfg.r) := by
    cases n with
    | zero =>
      simp only [pow_zero, one_div, one_mul]
      rw [inv_le_inv₀ hs_j hr_pos]; exact cfg.hr_hi.trans (by linarith)
    | succ k =>
      have h1 : (6 * s_j) ^ (k + 1) / s_j = (6 : ℝ) ^ (k + 1) * s_j ^ k := by
        rw [mul_pow, pow_succ]; field_simp [hs_j.ne']; ring
      have h2 : (12 : ℝ) ^ (k + 1) * (cfg.r ^ (k + 1) / cfg.r) =
          (12 : ℝ) ^ (k + 1) * cfg.r ^ k := by
        rw [pow_succ]; field_simp [hr_pos.ne']; ring
      rw [h1, h2]
      calc (6 : ℝ) ^ (k + 1) * s_j ^ k ≤ (6 : ℝ) ^ (k + 1) * (2 * cfg.r) ^ k :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs_j.le (by linarith) k) (by positivity)
        _ ≤ (6 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1) * cfg.r ^ k := by
            rw [mul_pow, pow_succ (2 : ℝ) k]
            have hkp : 0 < (6 : ℝ) ^ (k + 1) * (2 : ℝ) ^ k * cfg.r ^ k := by positivity
            linarith
        _ = (12 : ℝ) ^ (k + 1) * cfg.r ^ k := by rw [← mul_pow]; norm_num
  have hrn_le : cfg.r ^ n ≤ C * (16 : ℝ) ^ n * μ_rot.real P.carrier := by
    rw [one_div, inv_pow] at hP_meas
    have hmul : (C * (16 : ℝ) ^ n) * (C⁻¹ * ((16 : ℝ) ^ n)⁻¹ * cfg.r ^ n) = cfg.r ^ n := by
      field_simp [hC.ne', (by positivity : (16 : ℝ) ^ n ≠ 0)]
    exact (mul_le_mul_of_nonneg_left hP_meas (by positivity)).trans_eq' hmul
  calc μ_rot.real {x ∈ P.carrier | cfg.r - dist x.initCoords c ≤ s}
      ≤ 200 * ((8 : ℝ) ^ (n + 1) * C) * ((6 * s_j) ^ n / s_j) * s := by
          simpa [mul_div_assoc] using hreal1
    _ ≤ 200 * ((8 : ℝ) ^ (n + 1) * C) * ((12 : ℝ) ^ n * (cfg.r ^ n / cfg.r)) * s := by gcongr
    _ = 200 * ((8 : ℝ) ^ (n + 1) * C) * (12 : ℝ) ^ n * cfg.r ^ n * (s / cfg.r) := by ring
    _ ≤ 200 * ((8 : ℝ) ^ (n + 1) * C) * (12 : ℝ) ^ n *
          (C * (16 : ℝ) ^ n * μ_rot.real P.carrier) * (s / cfg.r) := by gcongr
    _ = C_shell * (s / cfg.r) * μ_rot.real P.carrier := by dsimp [C_shell]; ring

private lemma abs_setMean_truncatedRieszCoord_collar_le {n : ℕ} {C : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} (hn : 1 ≤ n) (hμ : IsADRegularMeasureWith n C μ)
    {D : DavidSemmesLattice (n + 1) μ.support} {Q : D.Cube}
    {m N : ℕ} {δ ε₁ ε_tr : ℝ} (cfg : CylinderPair n C μ D Q m N δ ε₁)
    (hε₁_pos : 0 < ε₁) (hε₁_max : ε₁ ≤ lemma1MaxEps n C N) (hε_tr_pos : 0 < ε_tr)
    {P : ClosedCylinder n}
    (hP_c : P.axisCenter = (cfg.Φ (Q.ancestor cfg.j).center).initCoords ∧ P.radius = cfg.r)
    (hP_z : P.zMax - P.zMin ≤ 6 * (ε₁ * (Q.ancestor (cfg.j + N)).sideLength))
    (hP_ball : P.carrier ⊆
      Metric.ball (cfg.Φ (Q.ancestor cfg.j).center) (4 * (Q.ancestor cfg.j).sideLength))
    (hP_meas : C⁻¹ * (1 / 16 : ℝ) ^ n * cfg.r ^ n ≤ (Measure.map cfg.Φ μ).real P.carrier ∧
      (Measure.map cfg.Φ μ).real P.carrier ≤ (8 : ℝ) ^ (n + 1) * C * (8 * cfg.r) ^ n ∧
      0 < (Measure.map cfg.Φ μ).real P.carrier ∧ (Measure.map cfg.Φ μ) P.carrier ≠ ⊤)
    {S_out : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hSout_sub : S_out ⊆ horizontalSlab n P.zMin P.zMax \ P.carrier) :
    |setMean (Measure.map cfg.Φ μ) P.carrier
        (truncatedRieszCoord n (Measure.map cfg.Φ μ) ε_tr (S_out.indicator 1) (Fin.last n))| ≤
      (lemma1CollarConst n C / 2) * ((2 : ℝ) ^ N * ε₁) ^ ((1 / 2 : ℝ)) := by
  classical
  set μ_rot := Measure.map cfg.Φ μ; have hC := hμ.pos_constant; set A := (8 : ℝ) ^ (n + 1) * C
  have hug : HasUpperGrowth n A μ_rot :=
    measure_map_hasUpperGrowth (hμ.hasUpperGrowth (hμ.ediam_support_pos hn)) cfg.Φ
  set s_j := (Q.ancestor cfg.j).sideLength; set s_jN := (Q.ancestor (cfg.j + N)).sideLength
  set h := 6 * (ε₁ * s_jN); set c := (cfg.Φ (Q.ancestor cfg.j).center).initCoords
  have hs_j : 0 < s_j := (Q.ancestor cfg.j).sideLength_pos
  have hs_jN : 0 < s_jN := (Q.ancestor (cfg.j + N)).sideLength_pos
  have hh_pos : 0 < h := by positivity
  have hr_pos : 0 < cfg.r := cfg.r_pos
  have hsjN_eq_j : s_jN = s_j * (2 : ℝ) ^ N := by
    dsimp [s_jN, s_j]
    rw [ancestor_sideLength_sub Q (Nat.le_add_right cfg.j N), Nat.add_sub_cancel_left]
  have h2N_eps := two_pow_mul_eps_le_one_sixteenth hε₁_max
  have hh_le_r : h ≤ cfg.r := by have := cfg.hr_lo; dsimp [h]; rw [hsjN_eq_j]; nlinarith
  have hh_div_r : h / cfg.r ≤ 16 * ((2 : ℝ) ^ N * ε₁) := by
    rw [div_le_iff₀ hr_pos]; have := cfg.hr_lo; dsimp [h]; rw [hsjN_eq_j]
    have hmul : (6 : ℝ) * (ε₁ * (s_j * (2 : ℝ) ^ N)) ≤ 10 * (2 ^ N * ε₁ * s_j) := by
      have hpos : 0 ≤ (2 : ℝ) ^ N * ε₁ * s_j := by positivity
      linarith
    have hr_mul : 10 * (2 ^ N * ε₁ * s_j) ≤ 16 * (2 ^ N * ε₁) * cfg.r := by
      calc 10 * ((2 : ℝ) ^ N * ε₁ * s_j) = (2 ^ N * ε₁) * (16 * ((5 / 8 : ℝ) * s_j)) := by ring
        _ ≤ (2 ^ N * ε₁) * (16 * cfg.r) := by gcongr
        _ = 16 * (2 ^ N * ε₁) * cfg.r := by ring
    exact hmul.trans hr_mul
  let d : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun x ↦ cfg.r - dist x.initCoords c
  have hd_meas : Measurable d :=
    measurable_const.sub
      (EuclideanSpace.lipschitzWith_initCoords.continuous.dist continuous_const).measurable
  set C_shell := 200 * A * (12 : ℝ) ^ n * C * (16 : ℝ) ^ n
  have hC_shell_pos : 0 < C_shell := by positivity
  have hshell : ∀ s : ℝ, 0 < s →
      μ_rot.real {x ∈ P.carrier | d x ≤ s} ≤ C_shell * (s / cfg.r) * μ_rot.real P.carrier :=
    fun s hs ↦ real_measure_cylinder_shell_le hμ cfg hP_c hP_ball hP_meas.1 hs
  have hshell_band : ∀ lo hi : ℝ, 0 < hi →
      μ_rot {x ∈ P.carrier | lo < d x ∧ d x ≤ hi} ≤
        ENNReal.ofReal (C_shell * (hi / cfg.r) * μ_rot.real P.carrier) := by
    intro lo hi hhi
    have hfin_k : μ_rot {x ∈ P.carrier | d x ≤ hi} ≠ ⊤ :=
      ne_top_of_le_ne_top hP_meas.2.2.2 (measure_mono fun _ hx ↦ hx.1)
    have hsub_band : {x ∈ P.carrier | lo < d x ∧ d x ≤ hi} ⊆ {x ∈ P.carrier | d x ≤ hi} :=
      fun _ hx ↦ ⟨hx.1, hx.2.2⟩
    refine (measure_mono hsub_band).trans ?_
    rw [← ENNReal.ofReal_toReal hfin_k]; exact ENNReal.ofReal_le_ofReal (hshell hi hhi)
  have hzero_null : μ_rot {x ∈ P.carrier | d x = 0} = 0 := by
    have hfin0 : μ_rot {x ∈ P.carrier | d x = 0} ≠ ⊤ :=
      ne_top_of_le_ne_top hP_meas.2.2.2 (measure_mono fun _ hx ↦ hx.1)
    have hreal0 : μ_rot.real {x ∈ P.carrier | d x = 0} = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun ε₀ hε₀ ↦ ?_) ENNReal.toReal_nonneg
      obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (C_shell * μ_rot.real P.carrier / ε₀) one_lt_two
      have hfin_k : μ_rot {x ∈ P.carrier | d x ≤ (1 / 2 : ℝ) ^ k * cfg.r} ≠ ⊤ :=
        ne_top_of_le_ne_top hP_meas.2.2.2 (measure_mono fun _ hx ↦ hx.1)
      have hle_k : μ_rot.real {x ∈ P.carrier | d x = 0} ≤
          μ_rot.real {x ∈ P.carrier | d x ≤ (1 / 2 : ℝ) ^ k * cfg.r} := by
        rw [Measure.real, Measure.real]
        exact ENNReal.toReal_mono hfin_k
          (measure_mono fun x ⟨hxP, hxd⟩ ↦ ⟨hxP, by rw [hxd]; positivity⟩)
      have hsh_k := hshell ((1 / 2 : ℝ) ^ k * cfg.r) (by positivity)
      rw [show ((1 / 2 : ℝ) ^ k * cfg.r) / cfg.r = ((2 : ℝ) ^ k)⁻¹ by
        rw [mul_div_cancel_right₀ _ hr_pos.ne', one_div, inv_pow]] at hsh_k
      have hbound : C_shell * ((2 : ℝ) ^ k)⁻¹ * μ_rot.real P.carrier ≤ ε₀ := by
        have h1 : C_shell * μ_rot.real P.carrier < (2 : ℝ) ^ k * ε₀ := (div_lt_iff₀ hε₀).mp hk
        calc C_shell * ((2 : ℝ) ^ k)⁻¹ * μ_rot.real P.carrier
            = (C_shell * μ_rot.real P.carrier) / (2 : ℝ) ^ k := by ring
          _ ≤ ε₀ := (div_le_iff₀ (by positivity)).mpr (by linarith)
      linarith
    rwa [Measure.real, ENNReal.toReal_eq_zero_iff, or_iff_left hfin0] at hreal0
  have hd_nonneg_on : ∀ x ∈ P.carrier, 0 ≤ d x := fun x hxP ↦ by
    have h1 := ClosedCylinder.mem_carrier_iff.mp hxP
    rw [hP_c.1, hP_c.2] at h1; dsimp [d]; linarith [h1.1]
  have hd_le_r_on : ∀ x ∈ P.carrier, d x ≤ cfg.r := fun x _ ↦ by
    dsimp [d]; linarith [dist_nonneg (x := x.initCoords) (y := c)]
  have hS_dist : ∀ x ∈ P.carrier, ∀ y ∈ S_out, d x ≤ ‖x - y‖ := fun x _ y hyS ↦ by
    have hy_not_P := (hSout_sub hyS).2; have hy_slab := (hSout_sub hyS).1
    rw [ClosedCylinder.mem_carrier_iff, hP_c.1, hP_c.2, not_and_or] at hy_not_P
    have hy_far : cfg.r < dist y.initCoords c := by
      rcases hy_not_P with h1 | h2
      · exact lt_of_not_ge h1
      · exact absurd (mem_horizontalSlab_iff.mp hy_slab) h2
    have hinit_le : dist x.initCoords y.initCoords ≤ ‖x - y‖ := by
      rw [← dist_eq_norm, dist_comm x.initCoords y.initCoords, dist_comm x y]
      simpa using EuclideanSpace.lipschitzWith_initCoords.dist_le_mul y x
    dsimp [d]
    linarith [dist_triangle y.initCoords x.initCoords c, dist_comm y.initCoords x.initCoords]
  have hS_vert : ∀ x ∈ P.carrier, ∀ y ∈ S_out, |x (Fin.last n) - y (Fin.last n)| ≤ h :=
    fun x hxP y hyS ↦ by
      have hx_mem := ClosedCylinder.mem_carrier_iff.mp hxP
      have hy_mem := mem_horizontalSlab_iff.mp (hSout_sub hyS).1
      rw [abs_le]; constructor <;> linarith [hx_mem.2.1, hx_mem.2.2, hy_mem.1, hy_mem.2, hP_z]
  let g := truncatedRieszCoord n μ_rot ε_tr (S_out.indicator 1) (Fin.last n)
  let E₁ := {x ∈ P.carrier | 0 < d x ∧ d x ≤ h}; let E₂ := {x ∈ P.carrier | h < d x}
  have hI₁ : ∫⁻ x in E₁, ‖g x‖ₑ ∂μ_rot ≤
      ENNReal.ofReal (16 * (2 : ℝ) ^ n * A * C_shell * (h / cfg.r) * μ_rot.real P.carrier) := by
    let A₁ : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1))) := fun k ↦
      {x ∈ P.carrier | (1 / 4 : ℝ) ^ (k + 1) * h < d x ∧ d x ≤ (1 / 4 : ℝ) ^ k * h}
    have hcov₁ : E₁ ⊆ ⋃ k : ℕ, A₁ k := fun x ⟨hxP, hdx_pos, hdx_le⟩ ↦ by
      obtain ⟨k, _, hlo, hhi⟩ :=
        exists_nat_log_dyadic_bracket (by norm_num : 1 < 4) ((one_le_div hdx_pos).mpr hdx_le)
      refine mem_iUnion.mpr ⟨k, hxP, ?_, ?_⟩
      · rw [div_lt_iff₀ hdx_pos] at hhi
        have h1 : (1 / 4 : ℝ) ^ (k + 1) * h <
            (1 / 4 : ℝ) ^ (k + 1) * ((4 : ℝ) ^ (k + 1) * d x) := by
          refine mul_lt_mul_of_pos_left ?_ (by positivity)
          exact_mod_cast hhi
        have h4inv : (1 / 4 : ℝ) ^ (k + 1) * (4 : ℝ) ^ (k + 1) = 1 := by rw [← mul_pow]; norm_num
        calc (1 / 4 : ℝ) ^ (k + 1) * h
            < (1 / 4 : ℝ) ^ (k + 1) * ((4 : ℝ) ^ (k + 1) * d x) := h1
          _ = ((1 / 4 : ℝ) ^ (k + 1) * (4 : ℝ) ^ (k + 1)) * d x := by ring
          _ = d x := by rw [h4inv, one_mul]
      · rw [le_div_iff₀ hdx_pos] at hlo
        have h1 : (1 / 4 : ℝ) ^ k * ((4 : ℝ) ^ k * d x) ≤ (1 / 4 : ℝ) ^ k * h := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact_mod_cast hlo
        have h4inv : (1 / 4 : ℝ) ^ k * (4 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
        calc d x = ((1 / 4 : ℝ) ^ k * (4 : ℝ) ^ k) * d x := by rw [h4inv, one_mul]
          _ = (1 / 4 : ℝ) ^ k * ((4 : ℝ) ^ k * d x) := by ring
          _ ≤ (1 / 4 : ℝ) ^ k * h := h1
    have h2_eq : 16 * (2 : ℝ) ^ n * A * C_shell * (h / cfg.r) * μ_rot.real P.carrier =
        2 * (8 * (2 : ℝ) ^ n * A * C_shell * (h / cfg.r) * μ_rot.real P.carrier) := by ring
    rw [h2_eq]
    have hP_pos := hP_meas.2.2.1
    refine lintegral_iUnion_geom_half_le E₁ A₁ hcov₁ _ (by positivity) fun k ↦ ?_
    have hA₁m : MeasurableSet (A₁ k) := P.measurableSet_carrier.inter
      ((measurableSet_lt measurable_const hd_meas).inter
        (measurableSet_le hd_meas measurable_const))
    refine (setLIntegral_mono'
      (g := fun _ ↦ ENNReal.ofReal ((4 * (2 : ℝ) ^ n * A) * (2 * (2 : ℝ) ^ k))) hA₁m
      fun x hx ↦ ?_).trans ?_
    · have hdx_pos : 0 < d x := lt_trans (by positivity) hx.2.1
      have hdx_le_h : d x ≤ h :=
        hx.2.2.trans (mul_le_of_le_one_left hh_pos.le (pow_le_one₀ (by norm_num) (by norm_num)))
      have hpt := pointwise_collar_bound_of_slab_diff hug hε_tr_pos hh_pos hdx_pos
        (hS_dist x hx.1) (hS_vert x hx.1)
      rw [ite_eq_right (not_lt.mpr hdx_le_h)] at hpt; rw [← ofReal_norm, Real.norm_eq_abs]
      refine ENNReal.ofReal_le_ofReal (hpt.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
      have hhd_le : h / d x ≤ (4 : ℝ) ^ (k + 1) := by
        rw [div_le_iff₀ hdx_pos]
        have h4inv : (4 : ℝ) ^ (k + 1) * (1 / 4 : ℝ) ^ (k + 1) = 1 := by rw [← mul_pow]; norm_num
        have hmul :=
          mul_le_mul_of_nonneg_left hx.2.1.le (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ (k + 1))
        calc h = ((4 : ℝ) ^ (k + 1) * (1 / 4 : ℝ) ^ (k + 1)) * h := by rw [h4inv, one_mul]
          _ = (4 : ℝ) ^ (k + 1) * ((1 / 4 : ℝ) ^ (k + 1) * h) := by ring
          _ ≤ (4 : ℝ) ^ (k + 1) * d x := hmul
      calc (h / d x) ^ ((1 / 2 : ℝ)) ≤ ((4 : ℝ) ^ (k + 1)) ^ ((1 / 2 : ℝ)) :=
            Real.rpow_le_rpow (by positivity) hhd_le (by norm_num)
        _ = 2 * (2 : ℝ) ^ k := by
            rw [show (4 : ℝ) ^ (k + 1) = (2 * (2 : ℝ) ^ k) ^ (2 : ℝ) by
              rw [Real.rpow_two, mul_pow, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, pow_add,
                pow_one, ← pow_mul, ← pow_mul, mul_comm 2 k]; ring,
              ← Real.rpow_mul (by positivity)]
            norm_num
    · rw [setLIntegral_const]
      refine (mul_le_mul_right (hshell_band _ _ (by positivity)) _).trans_eq ?_
      rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have h4_eq : (1 / 4 : ℝ) ^ k = (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k := by
        rw [← mul_pow]; norm_num
      have h2_cancel : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
      calc ((4 * (2 : ℝ) ^ n * A) * (2 * (2 : ℝ) ^ k)) *
            (C_shell * (((1 / 4 : ℝ) ^ k * h) / cfg.r) * μ_rot.real P.carrier)
          = 8 * (2 : ℝ) ^ n * A * C_shell * (h / cfg.r) * μ_rot.real P.carrier *
              (((2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k) * (1 / 2 : ℝ) ^ k) := by rw [h4_eq]; ring
        _ = 8 * (2 : ℝ) ^ n * A * C_shell * (h / cfg.r) * μ_rot.real P.carrier *
              (1 / 2 : ℝ) ^ k := by rw [h2_cancel, one_mul]
  have hI₂ : ∫⁻ x in E₂, ‖g x‖ₑ ∂μ_rot ≤
      ENNReal.ofReal (8 * (2 : ℝ) ^ n * A * C_shell * (h / cfg.r) ^ ((1 / 2 : ℝ)) *
        μ_rot.real P.carrier) := by
    let K₂ := Nat.log 2 (Nat.floor (cfg.r / h))
    let A₂ : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1))) := fun k ↦
      {x ∈ P.carrier | h < d x ∧ (2 : ℝ) ^ k * h ≤ d x ∧ d x < (2 : ℝ) ^ (k + 1) * h}
    have hcov₂ : E₂ ⊆ ⋃ k ∈ Finset.range (K₂ + 1), A₂ k := fun x ⟨hxP, hdx_gt⟩ ↦ by
      obtain ⟨k, hkle_log, hlo, hhi⟩ :=
        exists_nat_log_dyadic_bracket (by norm_num : 1 < 2) ((one_le_div hh_pos).mpr hdx_gt.le)
      have hk_le : k ≤ K₂ :=
        hkle_log.trans (Nat.log_mono_right
          (Nat.floor_mono ((div_le_div_iff_of_pos_right hh_pos).mpr (hd_le_r_on x hxP))))
      refine mem_iUnion₂.mpr
        ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le), hxP, hdx_gt, ?_, ?_⟩
      · rwa [le_div_iff₀ hh_pos] at hlo
      · rwa [div_lt_iff₀ hh_pos] at hhi
    have hP_pos := hP_meas.2.2.1
    have hann₂ : ∫⁻ x in E₂, ‖g x‖ₑ ∂μ_rot ≤
        ENNReal.ofReal (((K₂ : ℝ) + 1) *
          (4 * (2 : ℝ) ^ n * A * C_shell * (h / cfg.r) * μ_rot.real P.carrier)) := by
      refine lintegral_biUnion_range_le E₂ A₂ K₂ hcov₂ (fun x ↦ ‖g x‖ₑ) (by positivity) fun k ↦ ?_
      have hA₂m : MeasurableSet (A₂ k) := P.measurableSet_carrier.inter
        ((measurableSet_lt measurable_const hd_meas).inter
          ((measurableSet_le measurable_const hd_meas).inter
            (measurableSet_lt hd_meas measurable_const)))
      refine (setLIntegral_mono'
        (g := fun _ ↦ ENNReal.ofReal (2 * (2 : ℝ) ^ n * A * (1 / (2 : ℝ) ^ k))) hA₂m
        fun x hx ↦ ?_).trans ?_
      · have hdx_pos : 0 < d x := lt_trans hh_pos hx.2.1
        have hpt := pointwise_collar_bound_of_slab_diff hug hε_tr_pos hh_pos hdx_pos
          (hS_dist x hx.1) (hS_vert x hx.1)
        rw [ite_eq_left hx.2.1] at hpt; rw [← ofReal_norm, Real.norm_eq_abs]
        refine ENNReal.ofReal_le_ofReal ?_
        have hhd_le : h / d x ≤ 1 / (2 : ℝ) ^ k := by
          rw [div_le_div_iff₀ hdx_pos (by positivity), one_mul, mul_comm]
          exact hx.2.2.1
        calc |g x| ≤ (2 * (2 : ℝ) ^ n * A) * (h / d x) := hpt
          _ ≤ 2 * (2 : ℝ) ^ n * A * (1 / (2 : ℝ) ^ k) := by gcongr
      · rw [setLIntegral_const]
        have hfin_u : μ_rot {x ∈ P.carrier | d x ≤ (2 : ℝ) ^ (k + 1) * h} ≠ ⊤ :=
          ne_top_of_le_ne_top hP_meas.2.2.2 (measure_mono fun _ hx ↦ hx.1)
        have hsub : A₂ k ⊆ {x ∈ P.carrier | d x ≤ (2 : ℝ) ^ (k + 1) * h} :=
          fun x hx ↦ ⟨hx.1, hx.2.2.2.le⟩
        have hle_band : μ_rot (A₂ k) ≤
            ENNReal.ofReal (C_shell * (((2 : ℝ) ^ (k + 1) * h) / cfg.r) *
              μ_rot.real P.carrier) := by
          refine (measure_mono hsub).trans ?_
          rw [← ENNReal.ofReal_toReal hfin_u]
          exact ENNReal.ofReal_le_ofReal (hshell ((2 : ℝ) ^ (k + 1) * h) (by positivity))
        refine (mul_le_mul_right hle_band _).trans_eq ?_
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
        rw [pow_succ']; field_simp [(by positivity : (2 : ℝ) ^ k ≠ 0), hr_pos.ne']; ring
    refine hann₂.trans (ENNReal.ofReal_le_ofReal ?_)
    have hlog := nat_log_two_floor_add_one_le_two_sqrt ((one_le_div hh_pos).mpr hh_le_r)
    have hsqrt_cancel :
        (cfg.r / h) ^ ((1 / 2 : ℝ)) * (h / cfg.r) = (h / cfg.r) ^ ((1 / 2 : ℝ)) := by
      calc (cfg.r / h) ^ ((1 / 2 : ℝ)) * (h / cfg.r)
          = (h / cfg.r) ^ (-(1 / 2 : ℝ)) * (h / cfg.r) ^ (1 : ℝ) := by
              rw [← inv_div h cfg.r, Real.inv_rpow (by positivity),
                ← Real.rpow_neg (by positivity), Real.rpow_one]
        _ = (h / cfg.r) ^ (-(1 / 2 : ℝ) + 1) :=
            (Real.rpow_add (div_pos hh_pos hr_pos) _ _).symm
        _ = (h / cfg.r) ^ ((1 / 2 : ℝ)) := by norm_num
    dsimp [K₂] at hlog ⊢
    calc ((Nat.log 2 (Nat.floor (cfg.r / h)) : ℝ) + 1) *
          (4 * (2 : ℝ) ^ n * A * C_shell * (h / cfg.r) * μ_rot.real P.carrier)
        ≤ (2 * (cfg.r / h) ^ ((1 / 2 : ℝ))) *
            (4 * (2 : ℝ) ^ n * A * C_shell * (h / cfg.r) * μ_rot.real P.carrier) :=
          mul_le_mul_of_nonneg_right hlog (by positivity)
      _ = 8 * (2 : ℝ) ^ n * A * C_shell * (h / cfg.r) ^ ((1 / 2 : ℝ)) * μ_rot.real P.carrier := by
          rw [← hsqrt_cancel]; ring
  have hP_cov : P.carrier ⊆ {x ∈ P.carrier | d x = 0} ∪ (E₁ ∪ E₂) := fun x hxP ↦ by
    rcases eq_or_lt_of_le (hd_nonneg_on x hxP) with hzero | hpos
    · exact Or.inl ⟨hxP, hzero.symm⟩
    · by_cases hle : d x ≤ h
      · exact Or.inr (Or.inl ⟨hxP, hpos, hle⟩)
      · exact Or.inr (Or.inr ⟨hxP, not_le.mp hle⟩)
  have hhr_le_sqrt : h / cfg.r ≤ (h / cfg.r) ^ ((1 / 2 : ℝ)) :=
    (Real.rpow_one _).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_ge (by positivity) ((div_le_one hr_pos).mpr hh_le_r)
        (by norm_num))
  have hsqrt_eps : (h / cfg.r) ^ ((1 / 2 : ℝ)) ≤ 4 * ((2 : ℝ) ^ N * ε₁) ^ ((1 / 2 : ℝ)) :=
    (Real.rpow_le_rpow (by positivity) hh_div_r (by norm_num)).trans_eq
      (by rw [Real.mul_rpow (by positivity) (by positivity),
        show (16 : ℝ) = (4 : ℝ) ^ (2 : ℝ) by norm_num,
        ← Real.rpow_mul (by positivity)]; norm_num)
  have hP_pos := hP_meas.2.2.1
  have htot_enn : ∫⁻ x in P.carrier, ‖g x‖ₑ ∂μ_rot ≤
      ENNReal.ofReal ((lemma1CollarConst n C / 2) *
        ((2 : ℝ) ^ N * ε₁) ^ ((1 / 2 : ℝ)) * μ_rot.real P.carrier) := by
    calc ∫⁻ x in P.carrier, ‖g x‖ₑ ∂μ_rot
        ≤ ∫⁻ x in {x ∈ P.carrier | d x = 0} ∪ (E₁ ∪ E₂), ‖g x‖ₑ ∂μ_rot :=
          lintegral_mono_set hP_cov
      _ ≤ ∫⁻ x in {x ∈ P.carrier | d x = 0}, ‖g x‖ₑ ∂μ_rot +
            ∫⁻ x in E₁ ∪ E₂, ‖g x‖ₑ ∂μ_rot := lintegral_union_le _ _ _
      _ ≤ ∫⁻ x in {x ∈ P.carrier | d x = 0}, ‖g x‖ₑ ∂μ_rot +
            (∫⁻ x in E₁, ‖g x‖ₑ ∂μ_rot + ∫⁻ x in E₂, ‖g x‖ₑ ∂μ_rot) :=
          add_le_add le_rfl (lintegral_union_le _ _ _)
      _ = ∫⁻ x in E₁, ‖g x‖ₑ ∂μ_rot + ∫⁻ x in E₂, ‖g x‖ₑ ∂μ_rot := by
          rw [setLIntegral_measure_zero _ _ hzero_null, zero_add]
      _ ≤ ENNReal.ofReal (16 * (2 : ℝ) ^ n * A * C_shell * (h / cfg.r) * μ_rot.real P.carrier +
            8 * (2 : ℝ) ^ n * A * C_shell * (h / cfg.r) ^ ((1 / 2 : ℝ)) *
              μ_rot.real P.carrier) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity)]
          exact add_le_add hI₁ hI₂
      _ ≤ ENNReal.ofReal ((lemma1CollarConst n C / 2) *
            ((2 : ℝ) ^ N * ε₁) ^ ((1 / 2 : ℝ)) * μ_rot.real P.carrier) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [lemma1CollarConst_def]; dsimp only [A, C_shell]
          have hc_pos : 0 < (2 : ℝ) ^ n * ((8 : ℝ) ^ (n + 1) * C) *
              (200 * ((8 : ℝ) ^ (n + 1) * C) * (12 : ℝ) ^ n * C * (16 : ℝ) ^ n) *
              μ_rot.real P.carrier := by positivity
          calc 16 * (2 : ℝ) ^ n * ((8 : ℝ) ^ (n + 1) * C) *
                  (200 * ((8 : ℝ) ^ (n + 1) * C) * (12 : ℝ) ^ n * C * (16 : ℝ) ^ n) *
                  (h / cfg.r) * μ_rot.real P.carrier +
                8 * (2 : ℝ) ^ n * ((8 : ℝ) ^ (n + 1) * C) *
                  (200 * ((8 : ℝ) ^ (n + 1) * C) * (12 : ℝ) ^ n * C * (16 : ℝ) ^ n) *
                  (h / cfg.r) ^ ((1 / 2 : ℝ)) * μ_rot.real P.carrier
              ≤ 16 * (2 : ℝ) ^ n * ((8 : ℝ) ^ (n + 1) * C) *
                    (200 * ((8 : ℝ) ^ (n + 1) * C) * (12 : ℝ) ^ n * C * (16 : ℝ) ^ n) *
                    (h / cfg.r) ^ ((1 / 2 : ℝ)) * μ_rot.real P.carrier +
                  8 * (2 : ℝ) ^ n * ((8 : ℝ) ^ (n + 1) * C) *
                    (200 * ((8 : ℝ) ^ (n + 1) * C) * (12 : ℝ) ^ n * C * (16 : ℝ) ^ n) *
                    (h / cfg.r) ^ ((1 / 2 : ℝ)) * μ_rot.real P.carrier := by gcongr
            _ = 24 * ((h / cfg.r) ^ ((1 / 2 : ℝ))) *
                  ((2 : ℝ) ^ n * ((8 : ℝ) ^ (n + 1) * C) *
                    (200 * ((8 : ℝ) ^ (n + 1) * C) * (12 : ℝ) ^ n * C * (16 : ℝ) ^ n) *
                    μ_rot.real P.carrier) := by ring
            _ ≤ 24 * (4 * ((2 : ℝ) ^ N * ε₁) ^ ((1 / 2 : ℝ))) *
                  ((2 : ℝ) ^ n * ((8 : ℝ) ^ (n + 1) * C) *
                    (200 * ((8 : ℝ) ^ (n + 1) * C) * (12 : ℝ) ^ n * C * (16 : ℝ) ^ n) *
                    μ_rot.real P.carrier) := by gcongr
            _ = _ := by ring
  have hcol_nn : 0 ≤ lemma1CollarConst n C := by rw [lemma1CollarConst_def]; positivity
  rw [setMean_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hP_pos),
    inv_mul_le_iff₀ hP_pos, mul_comm]
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ?_
  rw [← Real.norm_eq_abs, ofReal_norm]; exact (eNorm_integral_le_lintegral_eNorm _).trans htot_enn

end ThinBoundaryCollar

/-! ### 2. Main Lemma 1 Theorem (Rotated and Original Coordinates) -/

section MainTheorem

private lemma setMean_truncatedRieszCoord_five_split {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} [IsFiniteMeasureOnCompacts μ]
    {ε_tr : ℝ} (hε_tr_pos : 0 < ε_tr)
    {P S₁ S₂ S₃ S₄ S₅ : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hPm : MeasurableSet P) (hPm_fin : μ P < ⊤)
    (h1m : MeasurableSet S₁) (h1b : Bornology.IsBounded S₁)
    (h2m : MeasurableSet S₂) (h2b : Bornology.IsBounded S₂)
    (h3m : MeasurableSet S₃) (h3b : Bornology.IsBounded S₃)
    (h4m : MeasurableSet S₄) (h4b : Bornology.IsBounded S₄)
    (h5m : MeasurableSet S₅) (h5b : Bornology.IsBounded S₅)
    {M : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hdecomp : ∀ x, truncatedRieszCoord n μ ε_tr (M.indicator 1) (Fin.last n) x =
      truncatedRieszCoord n μ ε_tr (S₁.indicator 1) (Fin.last n) x +
      truncatedRieszCoord n μ ε_tr (S₂.indicator 1) (Fin.last n) x +
      truncatedRieszCoord n μ ε_tr (S₃.indicator 1) (Fin.last n) x +
      truncatedRieszCoord n μ ε_tr (S₄.indicator 1) (Fin.last n) x +
      truncatedRieszCoord n μ ε_tr (S₅.indicator 1) (Fin.last n) x) :
    setMean μ P (truncatedRieszCoord n μ ε_tr (M.indicator 1) (Fin.last n)) =
      setMean μ P (truncatedRieszCoord n μ ε_tr (S₁.indicator 1) (Fin.last n)) +
      setMean μ P (truncatedRieszCoord n μ ε_tr (S₂.indicator 1) (Fin.last n)) +
      setMean μ P (truncatedRieszCoord n μ ε_tr (S₃.indicator 1) (Fin.last n)) +
      setMean μ P (truncatedRieszCoord n μ ε_tr (S₄.indicator 1) (Fin.last n)) +
      setMean μ P (truncatedRieszCoord n μ ε_tr (S₅.indicator 1) (Fin.last n)) := by
  have hi1 := integrableOn_truncatedRieszCoord_indicator hε_tr_pos (Fin.last n) h1m h1b hPm hPm_fin
  have hi2 := integrableOn_truncatedRieszCoord_indicator hε_tr_pos (Fin.last n) h2m h2b hPm hPm_fin
  have hi3 := integrableOn_truncatedRieszCoord_indicator hε_tr_pos (Fin.last n) h3m h3b hPm hPm_fin
  have hi4 := integrableOn_truncatedRieszCoord_indicator hε_tr_pos (Fin.last n) h4m h4b hPm hPm_fin
  have hi5 := integrableOn_truncatedRieszCoord_indicator hε_tr_pos (Fin.last n) h5m h5b hPm hPm_fin
  have hfun : truncatedRieszCoord n μ ε_tr (M.indicator 1) (Fin.last n) =
      truncatedRieszCoord n μ ε_tr (S₁.indicator 1) (Fin.last n) +
      truncatedRieszCoord n μ ε_tr (S₂.indicator 1) (Fin.last n) +
      truncatedRieszCoord n μ ε_tr (S₃.indicator 1) (Fin.last n) +
      truncatedRieszCoord n μ ε_tr (S₄.indicator 1) (Fin.last n) +
      truncatedRieszCoord n μ ε_tr (S₅.indicator 1) (Fin.last n) := funext hdecomp
  rw [hfun, setMean_add (((hi1.add hi2).add hi3).add hi4) hi5,
    setMean_add ((hi1.add hi2).add hi3) hi4, setMean_add (hi1.add hi2) hi3, setMean_add hi1 hi2]

/-- **Lemma 1 (`BAUP-BWGL.tex`, Lemma `lem1`)**: for any two-cylinder configuration $(P_t, P_b)$
at a plateau ancestor cube $Q^{(j)}$ ($j + N < m$), when $N \ge \mathrm{lemma1MinN}(n, C)$,
$0 < \varepsilon_1 \le \varepsilon_{\max}(n, C, N)$ with $256 \cdot 2^m \varepsilon_1 \le \delta$,
and $\varepsilon_{\mathrm{tr}} > 0$ is below the inner-face clearance, the normalized Riesz
means of $\mathbf{1}_{B(\Phi x_R, 4\ell(R))}$ on $P_t$ and $P_b$ with respect to $\Phi_*\mu$
differ by at least $\tau(n, C) = \mathrm{lemma1LowerConst}(n, C) > 0$. -/
theorem lemma1 {n : ℕ} {C : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    (hn : 1 ≤ n) (hμ : IsADRegularMeasureWith n C μ)
    {D : DavidSemmesLattice (n + 1) μ.support} {R Q : D.Cube}
    {m N : ℕ} {δ ε₁ ε_tr : ℝ}
    (cfg : CylinderPair n C μ D Q m N δ ε₁)
    (hN : lemma1MinN n C ≤ N)
    (hε₁_pos : 0 < ε₁)
    (hε₁_max : ε₁ ≤ lemma1MaxEps n C N)
    (hε₁_m : 256 * (2 : ℝ) ^ m * ε₁ ≤ δ)
    (hR_scale : ENNReal.ofReal (8 * R.sideLength) ≤ Metric.ediam μ.support)
    (hm_desc : (Q.ancestor m).IsDescendantOf R)
    (hε_tr_pos : 0 < ε_tr)
    (hε_tr_small : 4 * ε_tr ≤
      (5 / (6 * (bauppPlaneCountBound n C + 1 : ℝ))) * ε₁ *
        (Q.ancestor (cfg.j + N)).sideLength) :
    lemma1LowerConst n C ≤
      ‖setMean (Measure.map cfg.Φ μ) cfg.P_t.carrier
          (truncatedRieszTransform n (Measure.map cfg.Φ μ) ε_tr
            ((Metric.ball (cfg.Φ R.center) (4 * R.sideLength)).indicator 1)) -
        setMean (Measure.map cfg.Φ μ) cfg.P_b.carrier
          (truncatedRieszTransform n (Measure.map cfg.Φ μ) ε_tr
            ((Metric.ball (cfg.Φ R.center) (4 * R.sideLength)).indicator 1))‖ := by
  classical
  set μ_rot := Measure.map cfg.Φ μ
  have : IsFiniteMeasureOnCompacts μ_rot :=
    isFiniteMeasureOnCompacts_map_linearIsometryEquiv hμ.isFiniteMeasureOnCompacts cfg.Φ
  have hC := hμ.pos_constant; have hN3 : 3 ≤ N := (three_le_lemma1MinN n C).trans hN
  set s_jN := (Q.ancestor (cfg.j + N)).sideLength; set h_step := ε₁ * s_jN
  let K := bauppPlaneCountBound n C; have hK_pos : (0 : ℝ) < (K + 1 : ℝ) := by positivity
  have hε_tr_le_hstep : ε_tr ≤ h_step := by
    have h1 : (5 / (6 * (K + 1 : ℝ))) * ε₁ * s_jN ≤ h_step := by
      dsimp [h_step]; rw [mul_assoc]
      exact mul_le_of_le_one_left
        (mul_nonneg hε₁_pos.le (Q.ancestor (cfg.j + N)).sideLength_nonneg)
        ((div_le_one (by positivity)).mpr (by linarith))
    dsimp [K] at h1; linarith
  have hscale_m : ENNReal.ofReal (2 * (Q.ancestor m).sideLength) ≤ Metric.ediam μ.support := by
    refine (ENNReal.ofReal_le_ofReal ?_).trans hR_scale
    obtain ⟨d_anc, hd_lev, _⟩ := DavidSemmesLattice.Cube.isDescendantOf_iff.mp hm_desc
    have hsm_le : (Q.ancestor m).sideLength ≤ R.sideLength := by
      change twoScale (Q.ancestor m).level ≤ twoScale R.level; exact twoScale_anti (by omega)
    nlinarith [(Q.ancestor m).sideLength_pos]
  let A := Metric.ball (cfg.Φ R.center) (4 * R.sideLength)
  let B_big := Metric.ball (cfg.Φ (Q.ancestor (cfg.j + N)).center) (2 * s_jN)
  have hBbig_sub_A : B_big ⊆ A := by
    intro y hy
    have hjN_anc_m : (Q.ancestor (cfg.j + N)).IsDescendantOf (Q.ancestor m) := by
      refine DavidSemmesLattice.Cube.isDescendantOf_iff.mpr ⟨m - (cfg.j + N), ?_, ?_⟩
      · simp only [DavidSemmesLattice.Cube.ancestor_level]; have := cfg.hj; omega
      · simp only [DavidSemmesLattice.Cube.ancestor_center]
        have hlev : (Q.ancestor m).level + ↑(m - (cfg.j + N)) = Q.level - ↑(cfg.j + N) := by
          simp only [DavidSemmesLattice.Cube.ancestor_level]; have := cfg.hj; omega
        rw [← hlev, ← D.anc_add (Q.ancestor m).level (m - (cfg.j + N)) (cfg.j + N) Q.center,
          Nat.sub_add_cancel (by have := cfg.hj; omega),
          DavidSemmesLattice.Cube.ancestor_level]
    have hjN_desc : (Q.ancestor (cfg.j + N)).IsDescendantOf R :=
      DavidSemmesLattice.Cube.isDescendantOf_trans hjN_anc_m hm_desc
    have hc_mem := R.carrier_subset_ball_div_sixteen
      (DavidSemmesLattice.Cube.carrier_subset_of_isDescendantOf hjN_desc
        (Q.ancestor (cfg.j + N)).center_mem_carrier)
    obtain ⟨d_anc, hd_lev, _⟩ := DavidSemmesLattice.Cube.isDescendantOf_iff.mp hjN_desc
    have hs_le : s_jN ≤ R.sideLength / 2 := by
      by_cases h0 : d_anc = 0
      · exfalso; have h2 := DavidSemmesLattice.Cube.isDescendantOf_iff.mp hm_desc
        rcases h2 with ⟨d2, hd2_lev, _⟩
        simp only [DavidSemmesLattice.Cube.ancestor_level] at hd_lev hd2_lev
        have := cfg.hj; omega
      · have : R.level + 1 ≤ (Q.ancestor (cfg.j + N)).level := by omega
        have h2 : s_jN ≤ twoScale (R.level + 1) := twoScale_anti this
        rw [twoScale_succ] at h2; exact h2
    rw [Metric.mem_ball, ← cfg.Φ.dist_map] at hc_mem
    rw [Metric.mem_ball] at hy ⊢
    linarith [dist_triangle y (cfg.Φ (Q.ancestor (cfg.j + N)).center) (cfg.Φ R.center),
      R.sideLength_pos]
  let M_in := A ∩ B_big; let M_ext := A \ B_big
  have hMin_m : MeasurableSet M_in := measurableSet_ball.inter measurableSet_ball
  have hMext_m : MeasurableSet M_ext := measurableSet_ball.diff measurableSet_ball
  have hMin_b : Bornology.IsBounded M_in := Metric.isBounded_ball.subset Set.inter_subset_left
  have hMext_b : Bornology.IsBounded M_ext := Metric.isBounded_ball.subset Set.sdiff_subset
  let d_diff := fun S : Set (EuclideanSpace ℝ (Fin (n + 1))) ↦
    setMean μ_rot cfg.P_t.carrier (truncatedRieszTransform n μ_rot ε_tr (S.indicator 1)) -
    setMean μ_rot cfg.P_b.carrier (truncatedRieszTransform n μ_rot ε_tr (S.indicator 1))
  have hmean_split : d_diff A = d_diff M_in + d_diff M_ext := by
    have hind : A.indicator (1 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =
        M_in.indicator 1 + M_ext.indicator 1 := by
      ext y; simp only [Set.indicator_apply, Pi.add_apply, M_in, M_ext, Set.mem_inter_iff,
        Set.mem_sdiff]
      by_cases hyA : y ∈ A <;> by_cases hyB : y ∈ B_big <;> simp [hyA, hyB]
    have hT_split : ∀ x, truncatedRieszTransform n μ_rot ε_tr (A.indicator 1) x =
        truncatedRieszTransform n μ_rot ε_tr (M_in.indicator 1) x +
        truncatedRieszTransform n μ_rot ε_tr (M_ext.indicator 1) x := fun x ↦ by
      rw [hind]; exact truncatedRieszTransform_add
        (integrableOn_indicator_smul_rieszLayerKernel hε_tr_pos hMin_m hMin_b x)
        (integrableOn_indicator_smul_rieszLayerKernel hε_tr_pos hMext_m hMext_b x)
    have hsm_split : ∀ P : Set (EuclideanSpace ℝ (Fin (n + 1))), μ_rot P < ⊤ →
        setMean μ_rot P (truncatedRieszTransform n μ_rot ε_tr (A.indicator 1)) =
        setMean μ_rot P (truncatedRieszTransform n μ_rot ε_tr (M_in.indicator 1)) +
        setMean μ_rot P (truncatedRieszTransform n μ_rot ε_tr (M_ext.indicator 1)) :=
      fun P hP_fin ↦ by
        rw [funext hT_split]; exact setMean_add
          (integrableOn_truncatedRieszTransform_indicator hε_tr_pos hMin_m hMin_b hP_fin)
          (integrableOn_truncatedRieszTransform_indicator hε_tr_pos hMext_m hMext_b hP_fin)
    dsimp [d_diff]
    rw [hsm_split cfg.P_t.carrier cfg.hmeas_P_t.2.2.2.lt_top,
      hsm_split cfg.P_b.carrier cfg.hmeas_P_b.2.2.2.lt_top]
    abel
  have hext_bound : ‖d_diff M_ext‖ ≤ lemma1ExtConst n C * (2 : ℝ) ^ (-(N : ℤ)) :=
    norm_setMean_sub_truncatedRieszTransform_sdiff_le hn hμ cfg hN3
      ((two_pow_mul_eps_le_one_sixteenth hε₁_max).trans (by norm_num)) hε_tr_pos hε_tr_le_hstep
  have hPt_sub_Min : cfg.P_t.carrier ⊆ M_in := fun y hy ↦ by
    have hy4 : y ∈ Metric.ball (cfg.Φ (Q.ancestor cfg.j).center)
        (4 * (Q.ancestor cfg.j).sideLength) := cfg.hP_t_ball hy
    have hyB : y ∈ B_big := by
      have hy4' : cfg.Φ.symm y ∈
          Metric.ball (Q.ancestor cfg.j).center (4 * (Q.ancestor cfg.j).sideLength) := by
        rw [Metric.mem_ball, ← cfg.Φ.dist_map, cfg.Φ.apply_symm_apply]
        exact Metric.mem_ball.mp hy4
      have h1 := cfg.four_ball_ancestor_j_subset_ball_ancestor_add hN3 hy4'
      rw [mem_cube_ball_iff] at h1
      dsimp only [B_big]
      rw [Metric.mem_ball, ← cfg.Φ.symm.dist_map, cfg.Φ.symm_apply_apply]
      exact h1
    exact ⟨hBbig_sub_A hyB, hyB⟩
  have hPb_sub_Min : cfg.P_b.carrier ⊆ M_in := fun y hy ↦ by
    have hy4 : y ∈ Metric.ball (cfg.Φ (Q.ancestor cfg.j).center)
        (4 * (Q.ancestor cfg.j).sideLength) := cfg.hP_b_ball hy
    have hyB : y ∈ B_big := by
      have hy4' : cfg.Φ.symm y ∈
          Metric.ball (Q.ancestor cfg.j).center (4 * (Q.ancestor cfg.j).sideLength) := by
        rw [Metric.mem_ball, ← cfg.Φ.dist_map, cfg.Φ.apply_symm_apply]
        exact Metric.mem_ball.mp hy4
      have h1 := cfg.four_ball_ancestor_j_subset_ball_ancestor_add hN3 hy4'
      rw [mem_cube_ball_iff] at h1
      dsimp only [B_big]
      rw [Metric.mem_ball, ← cfg.Φ.symm.dist_map, cfg.Φ.symm_apply_apply]
      exact h1
    exact ⟨hBbig_sub_A hyB, hyB⟩
  let S_t_out := (M_in ∩ horizontalSlab n cfg.z_t' cfg.z_t) \ cfg.P_t.carrier
  let S_i := M_in ∩ openHorizontalSlab n cfg.z_b' cfg.z_t'
  let S_b_out := (M_in ∩ horizontalSlab n cfg.z_b cfg.z_b') \ cfg.P_b.carrier
  let N_null := M_in \ (cfg.P_t.carrier ∪ S_t_out ∪ S_i ∪ S_b_out ∪ cfg.P_b.carrier)
  have hSto_m : MeasurableSet S_t_out :=
    (hMin_m.inter (measurableSet_horizontalSlab n cfg.z_t' cfg.z_t)).diff
      cfg.P_t.measurableSet_carrier
  have hSi_m : MeasurableSet S_i :=
    hMin_m.inter (measurableSet_openHorizontalSlab n cfg.z_b' cfg.z_t')
  have hSbo_m : MeasurableSet S_b_out :=
    (hMin_m.inter (measurableSet_horizontalSlab n cfg.z_b cfg.z_b')).diff
      cfg.P_b.measurableSet_carrier
  have hNn_m : MeasurableSet N_null :=
    hMin_m.diff
      ((((cfg.P_t.measurableSet_carrier.union hSto_m).union hSi_m).union hSbo_m).union
        cfg.P_b.measurableSet_carrier)
  have hN_null_zero : μ_rot N_null = 0 := by
    refine measure_mono_null (fun y hy ↦ ?_)
      (measure_map_compl_image_support cfg.Φ)
    rintro ⟨w, hwS, rfl⟩
    have hwB : w ∈ (Q.ancestor (cfg.j + N)).ball := by
      have hyB : cfg.Φ w ∈ B_big := hy.1.2
      rw [mem_cube_ball_iff]
      rw [Metric.mem_ball, cfg.Φ.dist_map] at hyB; exact hyB
    have hmem_img : cfg.Φ w ∈ cfg.Φ '' (μ.support ∩ (Q.ancestor (cfg.j + N)).ball) :=
      ⟨w, ⟨hwS, hwB⟩, rfl⟩
    have hslab := mem_horizontalSlab_iff.mp (cfg.hslab_supp hmem_img)
    obtain ⟨hgap_t, hgap_b⟩ := cfg.hface_gap (cfg.Φ w) hmem_img
    have hstep_pos : 0 < h_step :=
      mul_pos hε₁_pos (Q.ancestor (cfg.j + N)).sideLength_pos
    have hgap_pos : 0 < (5 / (6 * (K + 1 : ℝ))) * h_step := by positivity
    have hne_t : (cfg.Φ w) (Fin.last n) ≠ cfg.z_t' := fun heq ↦ by
      rw [heq, sub_self, abs_zero] at hgap_t; linarith
    have hne_b : (cfg.Φ w) (Fin.last n) ≠ cfg.z_b' := fun heq ↦ by
      rw [heq, sub_self, abs_zero] at hgap_b; linarith
    apply hy.2; simp only [Set.mem_union]
    by_cases ht : cfg.z_t' ≤ (cfg.Φ w) (Fin.last n)
    · by_cases hPt : cfg.Φ w ∈ cfg.P_t.carrier
      · exact Or.inl (Or.inl (Or.inl (Or.inl hPt)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr
          ⟨⟨hy.1, mem_horizontalSlab_iff.mpr ⟨ht, hslab.2⟩⟩, hPt⟩)))
    · push Not at ht; by_cases hb : cfg.z_b' < (cfg.Φ w) (Fin.last n)
      · exact Or.inl (Or.inl (Or.inr ⟨hy.1, mem_openHorizontalSlab_iff.mpr ⟨hb, ht⟩⟩))
      · push Not at hb; by_cases hPb : cfg.Φ w ∈ cfg.P_b.carrier
        · exact Or.inr hPb
        · exact Or.inl (Or.inr ⟨⟨hy.1, mem_horizontalSlab_iff.mpr ⟨hslab.1, hb⟩⟩, hPb⟩)
  have hMin_decomp : M_in.indicator (1 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =
      cfg.P_t.carrier.indicator 1 + S_t_out.indicator 1 + S_i.indicator 1 +
        S_b_out.indicator 1 + cfg.P_b.carrier.indicator 1 + N_null.indicator 1 := by
    ext y; simp only [Pi.add_apply]
    by_cases hyM : y ∈ M_in
    · have hPt_Si : y ∈ cfg.P_t.carrier → y ∉ S_i := fun h1 h2 ↦ by
        have hm := ClosedCylinder.mem_carrier_iff.mp h1; rw [cfg.hP_t_z.1] at hm
        linarith [hm.2.1, (mem_openHorizontalSlab_iff.mp h2.2).2]
      have hPt_Sbo : y ∈ cfg.P_t.carrier → y ∉ S_b_out := fun h1 h2 ↦ by
        have hm := ClosedCylinder.mem_carrier_iff.mp h1; rw [cfg.hP_t_z.1] at hm
        linarith [hm.2.1, (mem_horizontalSlab_iff.mp h2.1.2).2, cfg.hz_order.2.1]
      have hPt_Pb : y ∈ cfg.P_t.carrier → y ∉ cfg.P_b.carrier := fun h1 h2 ↦ by
        have hm1 := ClosedCylinder.mem_carrier_iff.mp h1; rw [cfg.hP_t_z.1] at hm1
        have hm2 := ClosedCylinder.mem_carrier_iff.mp h2; rw [cfg.hP_b_z.2] at hm2
        linarith [hm1.2.1, hm2.2.2, cfg.hz_order.2.1]
      have hSto_Pb : y ∈ S_t_out → y ∉ cfg.P_b.carrier := fun h1 h2 ↦ by
        have hm := ClosedCylinder.mem_carrier_iff.mp h2; rw [cfg.hP_b_z.2] at hm
        linarith [(mem_horizontalSlab_iff.mp h1.1.2).1, hm.2.2, cfg.hz_order.2.1]
      have hSi_Pb : y ∈ S_i → y ∉ cfg.P_b.carrier := fun h1 h2 ↦ by
        have hm := ClosedCylinder.mem_carrier_iff.mp h2; rw [cfg.hP_b_z.2] at hm
        linarith [(mem_openHorizontalSlab_iff.mp h1.2).1, hm.2.2]
      rw [Set.indicator_of_mem hyM, Pi.one_apply]
      by_cases h1 : y ∈ cfg.P_t.carrier
      · have h2 : y ∉ S_t_out := fun h ↦ h.2 h1
        have h6 : y ∉ N_null := fun h ↦ h.2 (by simp [h1])
        rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2,
          Set.indicator_of_notMem (hPt_Si h1), Set.indicator_of_notMem (hPt_Sbo h1),
          Set.indicator_of_notMem (hPt_Pb h1), Set.indicator_of_notMem h6, Pi.one_apply]
        norm_num
      · by_cases h2 : y ∈ S_t_out
        · have h3 : y ∉ S_i := fun h ↦
            not_lt.mpr (mem_horizontalSlab_iff.mp h2.1.2).1
              (mem_openHorizontalSlab_iff.mp h.2).2
          have h4 : y ∉ S_b_out := fun h ↦ by
            linarith [(mem_horizontalSlab_iff.mp h2.1.2).1,
              (mem_horizontalSlab_iff.mp h.1.2).2, cfg.hz_order.2.1]
          have h6 : y ∉ N_null := fun h ↦ h.2 (by simp [h2])
          rw [Set.indicator_of_notMem h1, Set.indicator_of_mem h2,
            Set.indicator_of_notMem h3, Set.indicator_of_notMem h4,
            Set.indicator_of_notMem (hSto_Pb h2), Set.indicator_of_notMem h6, Pi.one_apply]
          norm_num
        · by_cases h3 : y ∈ S_i
          · have h4 : y ∉ S_b_out := fun h ↦
              not_lt.mpr (mem_horizontalSlab_iff.mp h.1.2).2
                (mem_openHorizontalSlab_iff.mp h3.2).1
            have h6 : y ∉ N_null := fun h ↦ h.2 (by simp [h3])
            rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2,
              Set.indicator_of_mem h3, Set.indicator_of_notMem h4,
              Set.indicator_of_notMem (hSi_Pb h3), Set.indicator_of_notMem h6, Pi.one_apply]
            norm_num
          · by_cases h4 : y ∈ S_b_out
            · have h5 : y ∉ cfg.P_b.carrier := h4.2
              have h6 : y ∉ N_null := fun h ↦ h.2 (by simp [h4])
              rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2,
                Set.indicator_of_notMem h3, Set.indicator_of_mem h4,
                Set.indicator_of_notMem h5, Set.indicator_of_notMem h6, Pi.one_apply]
              norm_num
            · by_cases h5 : y ∈ cfg.P_b.carrier
              · have h6 : y ∉ N_null := fun h ↦ h.2 (by simp [h5])
                rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2,
                  Set.indicator_of_notMem h3, Set.indicator_of_notMem h4,
                  Set.indicator_of_mem h5, Set.indicator_of_notMem h6, Pi.one_apply]
                norm_num
              · have h6 : y ∈ N_null := ⟨hyM, by simp [h1, h2, h3, h4, h5]⟩
                rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2,
                  Set.indicator_of_notMem h3, Set.indicator_of_notMem h4,
                  Set.indicator_of_notMem h5, Set.indicator_of_mem h6, Pi.one_apply]
                norm_num
    · have h1 : y ∉ cfg.P_t.carrier := fun h ↦ hyM (hPt_sub_Min h)
      have h2 : y ∉ S_t_out := fun h ↦ hyM h.1.1
      have h3 : y ∉ S_i := fun h ↦ hyM h.1
      have h4 : y ∉ S_b_out := fun h ↦ hyM h.1.1
      have h5 : y ∉ cfg.P_b.carrier := fun h ↦ hyM (hPb_sub_Min h)
      have h6 : y ∉ N_null := fun h ↦ hyM h.1
      rw [Set.indicator_of_notMem hyM, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2,
        Set.indicator_of_notMem h3, Set.indicator_of_notMem h4, Set.indicator_of_notMem h5,
        Set.indicator_of_notMem h6]; norm_num
  let Tn := fun f ↦ truncatedRieszCoord n μ_rot ε_tr f (Fin.last n)
  have hproj_diff : (d_diff M_in) (Fin.last n) =
      setMean μ_rot cfg.P_t.carrier (Tn (M_in.indicator 1)) -
        setMean μ_rot cfg.P_b.carrier (Tn (M_in.indicator 1)) := by
    have hproj_one : ∀ P : Set (EuclideanSpace ℝ (Fin (n + 1))),
        MeasurableSet P → μ_rot P < ⊤ →
        (setMean μ_rot P
          (truncatedRieszTransform n μ_rot ε_tr (M_in.indicator 1))) (Fin.last n) =
        setMean μ_rot P (Tn (M_in.indicator 1)) := fun P hPm hP_fin ↦ by
      have hL := continuousLinearMap_setMean
        (EuclideanSpace.proj (Fin.last n) : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)
        (integrableOn_truncatedRieszTransform_indicator hε_tr_pos hMin_m hMin_b hP_fin)
      change (EuclideanSpace.proj (Fin.last n))
        (setMean μ_rot P (truncatedRieszTransform n μ_rot ε_tr (M_in.indicator 1))) = _
      rw [hL, setMean_apply, setMean_apply]
      congr 1; exact setIntegral_congr_fun hPm fun x _ ↦
        truncatedRieszTransform_coord
          (integrableOn_indicator_smul_rieszLayerKernel hε_tr_pos hMin_m hMin_b x) (Fin.last n)
    dsimp only [d_diff]
    rw [PiLp.sub_apply,
      hproj_one cfg.P_t.carrier cfg.P_t.measurableSet_carrier cfg.hmeas_P_t.2.2.2.lt_top,
      hproj_one cfg.P_b.carrier cfg.P_b.measurableSet_carrier cfg.hmeas_P_b.2.2.2.lt_top]
  have hPt_b := Metric.isBounded_ball.subset cfg.hP_t_ball
  have hPb_b := Metric.isBounded_ball.subset cfg.hP_b_ball
  have hTn_decomp : ∀ x, Tn (M_in.indicator 1) x =
      Tn (cfg.P_t.carrier.indicator 1) x + Tn (S_t_out.indicator 1) x +
        Tn (S_i.indicator 1) x + Tn (S_b_out.indicator 1) x +
        Tn (cfg.P_b.carrier.indicator 1) x := fun x ↦ by
    have hNn_zero : truncatedRieszCoord n μ_rot ε_tr (N_null.indicator 1) (Fin.last n) x = 0 := by
      rw [truncatedRieszCoord_apply]
      have heq_fn : (fun y ↦ N_null.indicator (1 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y *
            rieszCoordKernel n (Fin.last n) (x - y)) =
          N_null.indicator (fun y ↦ rieszCoordKernel n (Fin.last n) (x - y)) := by
        ext y; by_cases hy : y ∈ N_null <;> simp [hy]
      rw [heq_fn, setIntegral_indicator hNn_m]
      exact setIntegral_measure_zero _ (measure_mono_null Set.inter_subset_right hN_null_zero)
    have hadd_ker : ∀ {f₁ f₂ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ},
        IntegrableOn (fun y ↦ f₁ y * rieszCoordKernel n (Fin.last n) (x - y))
          {y | ε_tr < dist x y} μ_rot →
        IntegrableOn (fun y ↦ f₂ y * rieszCoordKernel n (Fin.last n) (x - y))
          {y | ε_tr < dist x y} μ_rot →
        IntegrableOn (fun y ↦ (f₁ + f₂) y * rieszCoordKernel n (Fin.last n) (x - y))
          {y | ε_tr < dist x y} μ_rot := fun hf₁ hf₂ ↦
      (hf₁.add hf₂).congr_fun (fun _ _ ↦ (add_mul _ _ _).symm) (measurableSet_dist_gt x ε_tr)
    have hi1 := integrableOn_indicator_mul_rieszCoordKernel (μ := μ_rot) hε_tr_pos (Fin.last n)
      cfg.P_t.measurableSet_carrier hPt_b x
    have hi2 := integrableOn_indicator_mul_rieszCoordKernel (μ := μ_rot) hε_tr_pos (Fin.last n)
      hSto_m (hMin_b.subset (Set.sdiff_subset.trans Set.inter_subset_left)) x
    have hi3 := integrableOn_indicator_mul_rieszCoordKernel (μ := μ_rot) hε_tr_pos (Fin.last n)
      hSi_m (hMin_b.subset Set.inter_subset_left) x
    have hi4 := integrableOn_indicator_mul_rieszCoordKernel (μ := μ_rot) hε_tr_pos (Fin.last n)
      hSbo_m (hMin_b.subset (Set.sdiff_subset.trans Set.inter_subset_left)) x
    have hi5 := integrableOn_indicator_mul_rieszCoordKernel (μ := μ_rot) hε_tr_pos (Fin.last n)
      cfg.P_b.measurableSet_carrier hPb_b x
    have hi6 := integrableOn_indicator_mul_rieszCoordKernel (μ := μ_rot) hε_tr_pos (Fin.last n)
      hNn_m (hMin_b.subset Set.sdiff_subset) x
    have hi12 := hadd_ker hi1 hi2
    have hi123 := hadd_ker hi12 hi3
    have hi1234 := hadd_ker hi123 hi4
    have hi12345 := hadd_ker hi1234 hi5
    dsimp only [Tn]
    rw [hMin_decomp, truncatedRieszCoord_add hi12345 hi6, truncatedRieszCoord_add hi1234 hi5,
      truncatedRieszCoord_add hi123 hi4, truncatedRieszCoord_add hi12 hi3,
      truncatedRieszCoord_add hi1 hi2, hNn_zero, add_zero]
  have hpos_Pt : ∀ {S : Set (EuclideanSpace ℝ (Fin (n + 1)))},
      (∀ y ∈ S, y (Fin.last n) ≤ cfg.z_t') →
      0 ≤ setMean μ_rot cfg.P_t.carrier (Tn (S.indicator 1)) := by
    intro S hyS; rw [setMean_apply, smul_eq_mul]
    refine mul_nonneg (inv_nonneg.mpr cfg.hmeas_P_t.2.2.1.le)
      (setIntegral_nonneg cfg.P_t.measurableSet_carrier fun x hxP ↦ ?_)
    have hx_m := ClosedCylinder.mem_carrier_iff.mp hxP; rw [cfg.hP_t_z.1] at hx_m
    dsimp only [Tn]; rw [truncatedRieszCoord_apply]
    refine setIntegral_nonneg (measurableSet_dist_gt x ε_tr) fun y _ ↦ ?_
    by_cases hy : y ∈ S
    · rw [Set.indicator_of_mem hy, Pi.one_apply, one_mul, rieszCoordKernel_eq_mul, PiLp.sub_apply]
      exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (by linarith [hx_m.2.1, hyS y hy])
    · simp [hy]
  have hneg_Pb : ∀ {S : Set (EuclideanSpace ℝ (Fin (n + 1)))},
      (∀ y ∈ S, cfg.z_b' ≤ y (Fin.last n)) →
      setMean μ_rot cfg.P_b.carrier (Tn (S.indicator 1)) ≤ 0 := by
    intro S hyS; rw [setMean_apply, smul_eq_mul]
    refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr cfg.hmeas_P_b.2.2.1.le)
      (setIntegral_nonpos cfg.P_b.measurableSet_carrier fun x hxP ↦ ?_)
    have hx_m := ClosedCylinder.mem_carrier_iff.mp hxP; rw [cfg.hP_b_z.2] at hx_m
    dsimp only [Tn]; rw [truncatedRieszCoord_apply]
    refine setIntegral_nonpos (measurableSet_dist_gt x ε_tr) fun y _ ↦ ?_
    by_cases hy : y ∈ S
    · rw [Set.indicator_of_mem hy, Pi.one_apply, one_mul, rieszCoordKernel_eq_mul, PiLp.sub_apply]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (norm_nonneg _) _)
        (by linarith [hx_m.2.2, hyS y hy])
    · simp [hy]
  have hself_t := setMean_truncatedRieszCoord_self_eq_zero (μ := μ_rot) hε_tr_pos (Fin.last n)
    cfg.P_t.measurableSet_carrier hPt_b
  have hself_b := setMean_truncatedRieszCoord_self_eq_zero (μ := μ_rot) hε_tr_pos (Fin.last n)
    cfg.P_b.measurableSet_carrier hPb_b
  obtain ⟨hopp_t, hopp_b⟩ := lemma1LowerConst_le_opposite_setMeans hμ cfg hN3 hε₁_pos hε₁_max hε₁_m
    hscale_m hε_tr_pos hε_tr_le_hstep
  have hcol_t := abs_setMean_truncatedRieszCoord_collar_le hn hμ cfg hε₁_pos hε₁_max hε_tr_pos
    ⟨cfg.hP_t_center, cfg.hP_t_radius⟩
    (by rw [cfg.hP_t_z.1, cfg.hP_t_z.2, ← mul_assoc]; exact cfg.hz_t_gap.2)
    cfg.hP_t_ball cfg.hmeas_P_t (S_out := S_t_out)
    (fun _ hy ↦ ⟨by rw [cfg.hP_t_z.1, cfg.hP_t_z.2]; exact hy.1.2, hy.2⟩)
  have hcol_b := abs_setMean_truncatedRieszCoord_collar_le hn hμ cfg hε₁_pos hε₁_max hε_tr_pos
    ⟨cfg.hP_b_center, cfg.hP_b_radius⟩
    (by rw [cfg.hP_b_z.1, cfg.hP_b_z.2, ← mul_assoc]; exact cfg.hz_b_gap.2)
    cfg.hP_b_ball cfg.hmeas_P_b (S_out := S_b_out)
    (fun _ hy ↦ ⟨by rw [cfg.hP_b_z.1, cfg.hP_b_z.2]; exact hy.1.2, hy.2⟩)
  have hmean_Pt_decomp := setMean_truncatedRieszCoord_five_split hε_tr_pos
    cfg.P_t.measurableSet_carrier cfg.hmeas_P_t.2.2.2.lt_top
    cfg.P_t.measurableSet_carrier hPt_b
    hSto_m (hMin_b.subset (Set.sdiff_subset.trans Set.inter_subset_left))
    hSi_m (hMin_b.subset Set.inter_subset_left)
    hSbo_m (hMin_b.subset (Set.sdiff_subset.trans Set.inter_subset_left))
    cfg.P_b.measurableSet_carrier hPb_b hTn_decomp
  have hmean_Pb_decomp := setMean_truncatedRieszCoord_five_split hε_tr_pos
    cfg.P_b.measurableSet_carrier cfg.hmeas_P_b.2.2.2.lt_top
    cfg.P_t.measurableSet_carrier hPt_b
    hSto_m (hMin_b.subset (Set.sdiff_subset.trans Set.inter_subset_left))
    hSi_m (hMin_b.subset Set.inter_subset_left)
    hSbo_m (hMin_b.subset (Set.sdiff_subset.trans Set.inter_subset_left))
    cfg.P_b.measurableSet_carrier hPb_b hTn_decomp
  have hMin_norm : 2 * lemma1LowerConst n C -
      lemma1CollarConst n C * ((2 : ℝ) ^ N * ε₁) ^ ((1 / 2 : ℝ)) ≤ ‖d_diff M_in‖ := by
    have hcoord_le : (d_diff M_in) (Fin.last n) ≤ ‖d_diff M_in‖ :=
      (le_abs_self _).trans
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (d_diff M_in) (Fin.last n))
    have hpos1 := hpos_Pt (S := S_i) (fun _ hy ↦ (mem_openHorizontalSlab_iff.mp hy.2).2.le)
    have hpos2 := hpos_Pt (S := S_b_out)
      (fun _ hy ↦ (mem_horizontalSlab_iff.mp hy.1.2).2.trans cfg.hz_order.2.1.le)
    have hneg1 := hneg_Pb (S := S_i) (fun _ hy ↦ (mem_openHorizontalSlab_iff.mp hy.2).1.le)
    have hneg2 := hneg_Pb (S := S_t_out)
      (fun _ hy ↦ cfg.hz_order.2.1.le.trans (mem_horizontalSlab_iff.mp hy.1.2).1)
    rw [hproj_diff, hmean_Pt_decomp, hmean_Pb_decomp, hself_t, hself_b] at hcoord_le
    have hct := (abs_le.mp hcol_t).1; have hcb := (abs_le.mp hcol_b).2
    dsimp [Tn] at hcoord_le hpos1 hpos2 hneg1 hneg2 hct hcb; linarith
  have htri : ‖d_diff M_in‖ ≤ ‖d_diff A‖ + ‖d_diff M_ext‖ := by
    rw [hmean_split]
    simpa [add_sub_cancel_right] using norm_add_le (d_diff M_in + d_diff M_ext) (-d_diff M_ext)
  have hext_half := extConst_mul_two_zpow_neg_le hC hN
  have hcol_half := collarConst_mul_rpow_half_le hC hε₁_pos hε₁_max
  change lemma1LowerConst n C ≤ ‖d_diff A‖; linarith

/-- **Lemma 1 (`BAUP-BWGL.tex`, Lemma `lem1`, unrotated coordinates)**: equivalent lower bound
for the normalized $\mu$-means of
$T_{\mu, \varepsilon_{\mathrm{tr}}}^n \mathbf{1}_{B(x_R, 4\ell(R))}$
on the unrotated cylinders $\Phi^{-1}(P_t)$ and $\Phi^{-1}(P_b)$. -/
theorem lemma1_unrotated {n : ℕ} {C : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    (hn : 1 ≤ n) (hμ : IsADRegularMeasureWith n C μ)
    {D : DavidSemmesLattice (n + 1) μ.support} {R Q : D.Cube}
    {m N : ℕ} {δ ε₁ ε_tr : ℝ}
    (cfg : CylinderPair n C μ D Q m N δ ε₁)
    (hN : lemma1MinN n C ≤ N)
    (hε₁_pos : 0 < ε₁)
    (hε₁_max : ε₁ ≤ lemma1MaxEps n C N)
    (hε₁_m : 256 * (2 : ℝ) ^ m * ε₁ ≤ δ)
    (hR_scale : ENNReal.ofReal (8 * R.sideLength) ≤ Metric.ediam μ.support)
    (hm_desc : (Q.ancestor m).IsDescendantOf R)
    (hε_tr_pos : 0 < ε_tr)
    (hε_tr_small : 4 * ε_tr ≤
      (5 / (6 * (bauppPlaneCountBound n C + 1 : ℝ))) * ε₁ *
        (Q.ancestor (cfg.j + N)).sideLength) :
    lemma1LowerConst n C ≤
      ‖setMean μ (cfg.Φ ⁻¹' cfg.P_t.carrier)
          (truncatedRieszTransform n μ ε_tr
            ((Metric.ball R.center (4 * R.sideLength)).indicator 1)) -
        setMean μ (cfg.Φ ⁻¹' cfg.P_b.carrier)
          (truncatedRieszTransform n μ ε_tr
            ((Metric.ball R.center (4 * R.sideLength)).indicator 1))‖ := by
  have : IsFiniteMeasureOnCompacts μ := hμ.isFiniteMeasureOnCompacts
  have : IsFiniteMeasureOnCompacts (Measure.map cfg.Φ μ) :=
    isFiniteMeasureOnCompacts_map_linearIsometryEquiv hμ.isFiniteMeasureOnCompacts cfg.Φ
  have hmain := lemma1 hn hμ cfg hN hε₁_pos hε₁_max hε₁_m hR_scale hm_desc hε_tr_pos hε_tr_small
  have hconj : ∀ x,
      truncatedRieszTransform n (Measure.map cfg.Φ μ) ε_tr
        ((Metric.ball (cfg.Φ R.center) (4 * R.sideLength)).indicator 1) (cfg.Φ x) =
      cfg.Φ (truncatedRieszTransform n μ ε_tr
        ((Metric.ball R.center (4 * R.sideLength)).indicator 1) x) := fun x ↦ by
    have hfn_eq : (fun z ↦ ((Metric.ball R.center (4 * R.sideLength)).indicator
          (1 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)) (cfg.Φ.symm z)) =
        (Metric.ball (cfg.Φ R.center) (4 * R.sideLength)).indicator 1 := by
      ext y
      have hmem : cfg.Φ.symm y ∈ Metric.ball R.center (4 * R.sideLength) ↔
          y ∈ Metric.ball (cfg.Φ R.center) (4 * R.sideLength) := by
        rw [Metric.mem_ball, Metric.mem_ball, ← cfg.Φ.dist_map, cfg.Φ.apply_symm_apply]
      by_cases hy : y ∈ Metric.ball (cfg.Φ R.center) (4 * R.sideLength)
      · rw [Set.indicator_of_mem (hmem.mpr hy), Set.indicator_of_mem hy]; rfl
      · rw [Set.indicator_of_notMem (mt hmem.mp hy), Set.indicator_of_notMem hy]
    rw [← hfn_eq, ← truncatedRieszTransform_map_linearIsometryEquiv μ ε_tr cfg.Φ
      ((Metric.ball R.center (4 * R.sideLength)).indicator 1) x]
  have hmean_eq : ∀ (P : ClosedCylinder n) (hPm : MeasurableSet P.carrier)
      (hP_fin : (Measure.map cfg.Φ μ) P.carrier < ⊤),
      setMean (Measure.map cfg.Φ μ) P.carrier
        (truncatedRieszTransform n (Measure.map cfg.Φ μ) ε_tr
          ((Metric.ball (cfg.Φ R.center) (4 * R.sideLength)).indicator 1)) =
      cfg.Φ (setMean μ (cfg.Φ ⁻¹' P.carrier)
        (truncatedRieszTransform n μ ε_tr
          ((Metric.ball R.center (4 * R.sideLength)).indicator 1))) := fun P hPm hP_fin ↦ by
    have hint_rot : IntegrableOn
        (truncatedRieszTransform n (Measure.map cfg.Φ μ) ε_tr
          ((Metric.ball (cfg.Φ R.center) (4 * R.sideLength)).indicator 1))
        P.carrier (Measure.map cfg.Φ μ) :=
      integrableOn_truncatedRieszTransform_indicator hε_tr_pos measurableSet_ball
        Metric.isBounded_ball hP_fin
    have hf_eq : (fun x ↦ cfg.Φ.symm (truncatedRieszTransform n (Measure.map cfg.Φ μ) ε_tr
        ((Metric.ball (cfg.Φ R.center) (4 * R.sideLength)).indicator 1) (cfg.Φ x))) =
        truncatedRieszTransform n μ ε_tr
          ((Metric.ball R.center (4 * R.sideLength)).indicator 1) := by
      ext x; rw [hconj x, cfg.Φ.symm_apply_apply]
    rw [setMean_map_linearIsometryEquiv cfg.Φ hPm hint_rot, hf_eq]
  rw [hmean_eq cfg.P_t cfg.P_t.measurableSet_carrier cfg.hmeas_P_t.2.2.2.lt_top,
    hmean_eq cfg.P_b cfg.P_b.measurableSet_carrier cfg.hmeas_P_b.2.2.2.lt_top,
    ← map_sub, cfg.Φ.norm_map] at hmain
  exact hmain

end MainTheorem

end Papers.arxiv_2509_26547
