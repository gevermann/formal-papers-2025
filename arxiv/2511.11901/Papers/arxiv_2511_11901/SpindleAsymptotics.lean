module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kostiantyn Drach, Kateryna Tatarko, "A
   solution to Bezdek’s conjecture", arXiv:2511.11901v2, https://arxiv.org/abs/2511.11901v2, DOI:
   https://doi.org/10.1090/proc/17860. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11901.TheoremB

import PaperLib.Geometry.Convex.MixedVolume.KubotaFormula

/-!
# Quantitative Spindle Mean-Width Bounds and the $\lambda \to 0^+$ Linhart Limit

Strict Linhart gap for convex bodies with nonempty interior, quantitative two-sided $V_1$ bounds for
$\lambda$-convex spindles, recovery of `2 * R` as $\lambda \to 0^+$, and planar strictness
witnesses for K. Drach and K. Tatarko, *A solution to Bezdek's conjecture*
(`BezdekConjecture.tex`, Section 1 lines 248–253).

## Main declarations

- `two_mul_circumradius_lt_intrinsicVolume_one_of_nonempty_interior`,
  `two_mul_circumradius_lt_spindle_le_intrinsicVolume_one`,
  `intrinsicVolume_one_spindleBody_bounds`,
  `tendsto_intrinsicVolume_one_spindleBody_nhdsWithin_zero`,
  `unitBall_spindle_finTwo_strict_witness`.

## Source correspondence

Source paper: `BezdekConjecture.tex`, Section 1 (lines 248–253) and
Section 4 (`\label{ThmBProof}`).

-/
public section
noncomputable section

open Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2511_11901

section WithDim

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "S₁" => Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1

/-! ### Private Helpers -/

private lemma coe_vadd_symmSegment_eq_segment (p q : E) :
    ((((1 / 2 : ℝ) • (p + q)) +ᵥ
      ConvexBody.symmSegment ((1 / 2 : ℝ) • (p - q)) : ConvexBody E) : Set E) =
      segment ℝ p q := by
  rw [ConvexBody.coe_vadd, ConvexBody.coe_symmSegment, segment_eq_image]
  ext x; simp only [mem_vadd_set, mem_image, mem_Icc, vadd_eq_add]; constructor
  · rintro ⟨_, ⟨s, ⟨hs1, hs2⟩, rfl⟩, rfl⟩
    exact ⟨(1 - s) / 2, ⟨by linarith, by linarith⟩, by module⟩
  · rintro ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
    exact ⟨(1 - 2 * θ) • ((1 / 2 : ℝ) • (p - q)),
      ⟨1 - 2 * θ, ⟨by linarith, by linarith⟩, rfl⟩, by module⟩
private lemma intrinsicVolume_one_symmSegment (v : E) :
    (ConvexBody.symmSegment v).intrinsicVolume 1 = 2 * ‖v‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · rw [Subsingleton.elim v 0, norm_zero, mul_zero, ConvexBody.intrinsicVolume_def]; simp
  · rw [intrinsicVolume_one_eq_integral hn1]
    have hfun : (fun u : S₁ ↦ (ConvexBody.symmSegment v).innerSupportFun u.1) =
        fun u : S₁ ↦ |⟪u.1, v⟫| :=
      funext fun u ↦ by rw [ConvexBody.innerSupportFun_symmSegment, real_inner_comm]
    rw [hfun, ConvexBody.integral_abs_inner_toSphere v]
    field_simp [(ConvexBody.unitBallVol_pos (n - 1)).ne']

private lemma continuous_innerSupportFun_sphere (K : ConvexBody E) :
    Continuous fun u : S₁ ↦ K.innerSupportFun u.1 :=
  (K.continuous_supportFun_closedBall.comp (Continuous.subtype_mk
    ((InnerProductSpace.toDual ℝ _).continuous.comp continuous_subtype_val)
    fun u ↦ by simp [norm_eq_of_mem_sphere u])).congr
    fun u ↦ (K.innerSupportFun_eq_supportFun_toDual u.1).symm
private lemma integrable_sphere_of_continuous {f : S₁ → ℝ} (hf : Continuous f) :
    Integrable f (volume : Measure E).toSphere :=
  let _ : CompactSpace S₁ := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
private lemma norm_smul_add_orth_sq {e w : E} (he : ‖e‖ = 1) (hwe : ⟪w, e⟫ = 0) (a : ℝ) :
    ‖a • e + w‖ ^ 2 = a ^ 2 + ‖w‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_comm w e, hwe, mul_zero, mul_zero,
    add_zero, norm_smul, Real.norm_eq_abs, he, mul_one, sq_abs]

/-- For `2 ≤ n`, every convex body `K ⊆ ℝⁿ` with nonempty interior satisfies the strict Linhart
inequality `2 * circumradius K < K.intrinsicVolume 1` (since no segment has nonempty interior in
dimension at least `2`). -/
theorem two_mul_circumradius_lt_intrinsicVolume_one_of_nonempty_interior (hn : 2 ≤ n)
    {K : ConvexBody E} (hK_int : (interior (K : Set E)).Nonempty) :
    2 * circumradius K < K.intrinsicVolume 1 := by
  refine lt_of_le_of_ne (linhart_circumradius_le_intrinsicVolume_one K) fun heq ↦ ?_
  obtain ⟨p, q, hseg⟩ :=
    (linhart_intrinsicVolume_one_eq_two_mul_circumradius_iff K).mp heq.symm
  let m : E := (1 / 2 : ℝ) • (p + q); let v : E := (1 / 2 : ℝ) • (p - q)
  have hW_pos : 0 < Module.finrank ℝ (ℝ ∙ v)ᗮ := by
    have hsum := (ℝ ∙ v).finrank_add_finrank_orthogonal
    have hle1 : Module.finrank ℝ (ℝ ∙ v) ≤ 1 :=
      (finrank_span_le_card ({v} : Set E)).trans (by simp)
    rw [finrank_euclideanSpace_fin] at hsum; omega
  have : Nontrivial (ℝ ∙ v)ᗮ := Module.nontrivial_of_finrank_pos hW_pos
  obtain ⟨w, hw⟩ := exists_ne (0 : (ℝ ∙ v)ᗮ)
  have hw_pos : 0 < ‖(w : E)‖ := norm_pos_iff.mpr (Subtype.coe_ne_coe.mpr hw)
  obtain ⟨x₀, hx₀⟩ := hK_int
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
  have horth_mem {y : E} (hy : y ∈ (K : Set E)) : ⟪y - m, (w : E)⟫ = 0 := by
    rw [hseg, ← coe_vadd_symmSegment_eq_segment p q, ConvexBody.coe_vadd,
      ConvexBody.coe_symmSegment] at hy
    obtain ⟨_, ⟨s, _, rfl⟩, rfl⟩ := hy; change ⟪(m + s • v) - m, (w : E)⟫ = 0
    rw [add_sub_cancel_left, real_inner_smul_left,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.2, mul_zero]
  let y : E := x₀ + ((ε / 2) / ‖(w : E)‖) • (w : E)
  have hyK : y ∈ (K : Set E) := hball <| by
    rw [Metric.mem_ball, dist_eq_norm,
      show y - x₀ = ((ε / 2) / ‖(w : E)‖) • (w : E) by simp only [y]; abel,
      norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hw_pos.ne']; linarith
  have hdiff : ⟪y - x₀, (w : E)⟫ = 0 := by
    rw [show y - x₀ = (y - m) - (x₀ - m) by abel, inner_sub_left, horth_mem hyK,
      horth_mem (interior_subset hx₀), sub_self]
  rw [show y - x₀ = ((ε / 2) / ‖(w : E)‖) • (w : E) by simp only [y]; abel,
    real_inner_smul_left, real_inner_self_eq_norm_sq] at hdiff
  linarith [show 0 < ((ε / 2) / ‖(w : E)‖) * ‖(w : E)‖ ^ 2 by positivity]
/-- **Strict sharpening of Linhart's inequality on $\lambda$-convex bodies**: for `2 ≤ n`,
`0 < lam`, any $\lambda$-convex body `K` and $\lambda$-convex spindle `S` with
`circumradius K = circumradius S`, we have
`2 * circumradius K < S.intrinsicVolume 1 ∧ S.intrinsicVolume 1 ≤ K.intrinsicVolume 1`. -/
theorem two_mul_circumradius_lt_spindle_le_intrinsicVolume_one (hn : 2 ≤ n) {lam : ℝ}
    (hlam : 0 < lam) {K S : ConvexBody E} (hK : IsLambdaConvexBody lam K)
    (hS : IsLambdaSpindle lam S) (hcirc : circumradius K = circumradius S) :
    2 * circumradius K < S.intrinsicVolume 1 ∧ S.intrinsicVolume 1 ≤ K.intrinsicVolume 1 :=
  ⟨hcirc ▸ two_mul_circumradius_lt_intrinsicVolume_one_of_nonempty_interior hn hS.1.1,
    (reverse_circumradius_meanWidth hn hlam hK hS hcirc).1⟩
private lemma spindleBody_centered_inner_le {lam : ℝ} (hlam : 0 < lam) {p q : E}
    (hpq_pos : 0 < dist p q) (hpq : dist p q ≤ 2 / lam) {x : E}
    (hxS : x ∈ spindleBody lam p q hlam hpq) (u : S₁) :
    let m : E := (1 / 2 : ℝ) • (p + q); let v : E := (1 / 2 : ℝ) • (p - q)
    let d : ℝ := dist p q / 2; let ρ : ℝ := 1 / lam - Real.sqrt ((1 / lam) ^ 2 - d ^ 2)
    ⟪x - m, u.1⟫ ≤ |⟪v, u.1⟫| + ρ ∧ 0 ≤ ρ ∧ ρ ≤ lam * dist p q ^ 2 / 4 := by
  intro m v d ρ
  set R_lam : ℝ := 1 / lam; have hR_pos : 0 < R_lam := one_div_pos.mpr hlam
  have hd_pos : 0 < d := half_pos hpq_pos
  have hd_le : d ≤ R_lam := by
    dsimp only [d, R_lam]; linarith [show 2 / lam = 2 * (1 / lam) by ring]
  let e : E := d⁻¹ • v
  have hv_norm : ‖v‖ = d := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm]; dsimp only [d]; ring
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le), hv_norm,
      inv_mul_cancel₀ hd_pos.ne']
  have hv_eq : v = d • e := by simp [e, smul_smul, mul_inv_cancel₀ hd_pos.ne']
  have hp_m : p - m = d • e := by rw [← hv_eq]; simp only [m, v]; module
  have hq_m : q - m = -(d • e) := by rw [← hv_eq]; simp only [m, v]; module
  set s : ℝ := Real.sqrt (R_lam ^ 2 - d ^ 2)
  have hs_sq : s ^ 2 = R_lam ^ 2 - d ^ 2 := Real.sq_sqrt (by nlinarith)
  have hρ_nn : 0 ≤ ρ := sub_nonneg.mpr <| by
    dsimp only [ρ, R_lam] at *; conv_rhs => rw [← Real.sqrt_sq hR_pos.le]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hρ_le : ρ ≤ lam * dist p q ^ 2 / 4 := by
    have hid : ρ * (R_lam + s) = d ^ 2 := by dsimp only [ρ, R_lam, s] at *; nlinarith [hs_sq]
    have h1 : ρ * R_lam ≤ d ^ 2 := by nlinarith [hρ_nn, Real.sqrt_nonneg (R_lam ^ 2 - d ^ 2), hid]
    have h2 : ρ ≤ lam * d ^ 2 := by
      have := mul_le_mul_of_nonneg_left h1 hlam.le
      rwa [show lam * (ρ * R_lam) = ρ by dsimp only [R_lam]; field_simp [hlam.ne']] at this
    exact h2.trans_eq (by dsimp only [d]; ring)
  set α : ℝ := ⟪x - m, e⟫; let w : E := (x - m) - α • e
  have hwe : ⟪w, e⟫ = 0 := by simp [w, α, inner_sub_left, real_inner_smul_left, he_norm]
  have hα_abs : |α| ≤ d := by
    have hside (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) : sgn * α ≤ d := by
      have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
      let z₀ : E := m - (sgn * (R_lam - d)) • e
      have hpz₀ : dist p z₀ ≤ 1 / lam := by
        rw [dist_eq_norm, show p - z₀ = (d + sgn * (R_lam - d)) • e by
          calc p - z₀ = (p - m) + (sgn * (R_lam - d)) • e := by simp only [z₀]; abel
            _ = (d + sgn * (R_lam - d)) • e := by rw [hp_m, add_smul],
          norm_smul, he_norm, mul_one, Real.norm_eq_abs, abs_le]
        rcases hsgn with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
      have hqz₀ : dist q z₀ ≤ 1 / lam := by
        rw [dist_eq_norm, show q - z₀ = (-d + sgn * (R_lam - d)) • e by
          calc q - z₀ = (q - m) + (sgn * (R_lam - d)) • e := by simp only [z₀]; abel
            _ = (-d + sgn * (R_lam - d)) • e := by rw [hq_m, add_smul, neg_smul],
          norm_smul, he_norm, mul_one, Real.norm_eq_abs, abs_le]
        rcases hsgn with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
      have hxz₀ : ‖x - z₀‖ ≤ R_lam := by
        rw [← dist_eq_norm]; exact mem_spindleBody.mp hxS z₀ hpz₀ hqz₀
      have hcs : ⟪x - z₀, sgn • e⟫ ≤ R_lam := (real_inner_le_norm (x - z₀) (sgn • e)).trans
        (by rw [norm_smul, Real.norm_eq_abs, hsgn_abs, he_norm, one_mul, mul_one]; exact hxz₀)
      have hcalc : ⟪x - z₀, sgn • e⟫ = sgn * α + (R_lam - d) := by
        have hsgn_sq : sgn * sgn = 1 := by rcases hsgn with rfl | rfl <;> norm_num
        rw [real_inner_smul_right,
          show x - z₀ = (x - m) + (sgn * (R_lam - d)) • e by simp only [z₀]; abel,
          inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he_norm, one_pow,
          mul_one]; dsimp only [α]
        linear_combination (R_lam - d) * hsgn_sq
      linarith
    exact abs_le.mpr ⟨by linarith [hside (-1) (Or.inr rfl)], by linarith [hside 1 (Or.inl rfl)]⟩
  have hw_le : ‖w‖ ≤ ρ := by
    by_cases hw0 : w = 0; · rw [hw0, norm_zero]; exact hρ_nn
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    let u_w : E := ‖w‖⁻¹ • w
    have huw_norm : ‖u_w‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
    have heuw : ⟪e, u_w⟫ = 0 := by rw [real_inner_comm, real_inner_smul_left, hwe, mul_zero]
    let z₃ : E := m - s • u_w
    have hpqz₃ (c_d : ℝ) (hcd : |c_d| = d) : dist (m + c_d • e) z₃ ≤ 1 / lam := by
      rw [dist_eq_norm]; refine (sq_le_sq₀ (norm_nonneg _) hR_pos.le).mp ?_
      have ho : ⟪c_d • e, u_w⟫ = 0 := by rw [real_inner_smul_left, heuw, mul_zero]
      rw [show m + c_d • e - z₃ = s • u_w + c_d • e by simp only [z₃]; abel,
        norm_smul_add_orth_sq huw_norm ho, norm_smul, Real.norm_eq_abs, hcd, he_norm, mul_one,
        hs_sq]; linarith
    have hp_eq' : p = m + d • e := by rw [← hp_m]; abel
    have hq_eq' : q = m + (-d) • e := by rw [neg_smul, ← hq_m]; abel
    have hxz₃ : ‖x - z₃‖ ≤ R_lam := by
      rw [← dist_eq_norm]
      exact mem_spindleBody.mp hxS z₃ (hp_eq' ▸ hpqz₃ d (abs_of_pos hd_pos))
        (hq_eq' ▸ hpqz₃ (-d) (by rw [abs_neg, abs_of_pos hd_pos]))
    have hcs : ⟪x - z₃, u_w⟫ ≤ R_lam :=
      (real_inner_le_norm (x - z₃) u_w).trans (by rw [huw_norm, mul_one]; exact hxz₃)
    have hxz₃_eq : x - z₃ = α • e + (‖w‖ + s) • u_w := by
      have hw_eq : w = ‖w‖ • u_w := by
        dsimp only [u_w]; rw [smul_smul, mul_inv_cancel₀ hw_pos.ne', one_smul]
      have hws : w + s • u_w = (‖w‖ + s) • u_w := by
        conv_lhs => rw [hw_eq]
        exact (add_smul _ _ _).symm
      calc x - z₃ = α • e + (w + s • u_w) := by simp only [z₃, w]; abel
        _ = α • e + (‖w‖ + s) • u_w := by rw [hws]
    have hcalc : ⟪x - z₃, u_w⟫ = ‖w‖ + s := by
      rw [hxz₃_eq, inner_add_left, real_inner_smul_left, heuw, mul_zero, zero_add,
        real_inner_smul_left, real_inner_self_eq_norm_sq, huw_norm, one_pow, mul_one]
    dsimp only [ρ, R_lam, s] at *; linarith
  have hdecomp : x - m = (α / d) • v + w := by
    rw [hv_eq, smul_smul, div_mul_cancel₀ α hd_pos.ne']; simp [w]
  have hαd : |α / d| ≤ 1 := by rw [abs_div, abs_of_pos hd_pos, div_le_one hd_pos]; exact hα_abs
  have h1 : ⟪(α / d) • v, u.1⟫ ≤ |⟪v, u.1⟫| := by
    rw [real_inner_smul_left]
    exact (le_abs_self _).trans ((abs_mul _ _).trans_le
      (by simpa using mul_le_mul_of_nonneg_right hαd (abs_nonneg _)))
  have h2 : ⟪w, u.1⟫ ≤ ρ :=
    (real_inner_le_norm w u.1).trans (by rw [norm_eq_of_mem_sphere u, mul_one]; exact hw_le)
  exact ⟨by rw [hdecomp, inner_add_left]; linarith, hρ_nn, hρ_le⟩

/-- Quantitative two-sided bounds on the first intrinsic volume of `spindleBody lam p q` (`1 ≤ n`,
`0 < lam`, `dist p q ≤ 2 / lam`), sandwiching it between Linhart's bound `dist p q` and
`dist p q + (lam * dist p q ^ 2 / 4) * V_1(B)`. -/
theorem intrinsicVolume_one_spindleBody_bounds (hn : 1 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    (p q : E) (hpq : dist p q ≤ 2 / lam) :
    dist p q ≤ (spindleBody lam p q hlam hpq).intrinsicVolume 1 ∧
      (spindleBody lam p q hlam hpq).intrinsicVolume 1 ≤
        dist p q + (lam * dist p q ^ 2 / 4) * (ConvexBody.unitBall n).intrinsicVolume 1 := by
  set S := spindleBody lam p q hlam hpq
  have hlo : dist p q ≤ S.intrinsicVolume 1 := by
    have h := linhart_circumradius_le_intrinsicVolume_one S
    rw [circumradius_spindleBody hlam hpq] at h; linarith
  refine ⟨hlo, ?_⟩
  rcases (dist_nonneg : 0 ≤ dist p q).eq_or_lt with hd0 | hpq_pos
  · have hp_eq : p = q := dist_eq_zero.mp hd0.symm; subst hp_eq
    have hseg : (S : Set E) = segment ℝ p p := by rw [coe_spindleBody_self hlam p hpq, segment_same]
    rw [intrinsicVolume_one_eq_of_coe_eq_segment hseg, dist_self]; norm_num
  · set m : E := (1 / 2 : ℝ) • (p + q); set v : E := (1 / 2 : ℝ) • (p - q)
    set ρ : ℝ := 1 / lam - Real.sqrt ((1 / lam) ^ 2 - (dist p q / 2) ^ 2)
    let S₀ : ConvexBody E := (-m) +ᵥ S
    have hpS : p ∈ S := mem_spindleBody.mpr fun _ h1 _ ↦ h1
    have hρ_le : ρ ≤ lam * dist p q ^ 2 / 4 :=
      (spindleBody_centered_inner_le hlam hpq_pos hpq hpS
        ⟨EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ), by simp⟩).2.2
    have hpt (u : S₁) : S₀.innerSupportFun u.1 ≤
        (ConvexBody.symmSegment v).innerSupportFun u.1 +
          ρ * (ConvexBody.unitBall n).innerSupportFun u.1 := by
      rw [ConvexBody.innerSupportFun_symmSegment, ConvexBody.innerSupportFun_unitBall,
        norm_eq_of_mem_sphere u, mul_one]
      refine S₀.innerSupportFun_le_iff.mpr fun y hy ↦ ?_
      obtain ⟨x, hxS, rfl⟩ := (ConvexBody.coe_vadd (-m) S ▸ hy : y ∈ (-m) +ᵥ (S : Set E))
      change ⟪-m + x, u.1⟫ ≤ _; rw [show -m + x = x - m by abel]
      exact (spindleBody_centered_inner_le hlam hpq_pos hpq hxS u).1
    have h1 := integrable_sphere_of_continuous
      (continuous_innerSupportFun_sphere (ConvexBody.symmSegment v))
    have h2 := integrable_sphere_of_continuous
      (continuous_innerSupportFun_sphere (ConvexBody.unitBall n))
    have hint_le : ∫ u : S₁, S₀.innerSupportFun u.1 ∂(volume : Measure E).toSphere ≤
        (∫ u : S₁, (ConvexBody.symmSegment v).innerSupportFun u.1 ∂(volume : Measure E).toSphere) +
        ρ * ∫ u : S₁, (ConvexBody.unitBall n).innerSupportFun u.1
          ∂(volume : Measure E).toSphere := by
      rw [← integral_const_mul, ← integral_add h1 (h2.const_mul ρ)]
      exact integral_mono (integrable_sphere_of_continuous (continuous_innerSupportFun_sphere S₀))
        (h1.add (h2.const_mul ρ)) hpt
    have hV1_le : S.intrinsicVolume 1 ≤
        (ConvexBody.symmSegment v).intrinsicVolume 1 +
          ρ * (ConvexBody.unitBall n).intrinsicVolume 1 := by
      rw [← ConvexBody.intrinsicVolume_vadd 1 (-m) S, intrinsicVolume_one_eq_integral hn S₀,
        intrinsicVolume_one_eq_integral hn (ConvexBody.symmSegment v),
        intrinsicVolume_one_eq_integral hn (ConvexBody.unitBall n)]
      have hm := mul_le_mul_of_nonneg_left hint_le
        (one_div_nonneg.mpr (ConvexBody.unitBallVol_pos (n - 1)).le)
      linarith
    have hv_seg : (ConvexBody.symmSegment v).intrinsicVolume 1 = dist p q := by
      rw [intrinsicVolume_one_symmSegment, norm_smul, Real.norm_of_nonneg (by positivity),
        ← dist_eq_norm]; ring
    linarith [mul_le_mul_of_nonneg_right hρ_le
      (ConvexBody.intrinsicVolume_nonneg 1 (ConvexBody.unitBall n))]

/-- **Asymptotic recovery of Linhart's bound (`λ → 0⁺`)**: for `1 ≤ n` and any vertices `p, q ∈ ℝⁿ`,
`0 < lam ∧ dist p q ≤ 2 / lam` holds eventually as `lam → 0⁺`, and
`V_1(spindleBody lam p q)` converges to `dist p q` (`= 2 * circumradius`). -/
theorem tendsto_intrinsicVolume_one_spindleBody_nhdsWithin_zero (hn : 1 ≤ n) (p q : E) :
    (∀ᶠ lam : ℝ in 𝓝[>] 0, 0 < lam ∧ dist p q ≤ 2 / lam) ∧
      Tendsto (fun lam : ℝ ↦
          if h : 0 < lam ∧ dist p q ≤ 2 / lam then
            (spindleBody lam p q h.1 h.2).intrinsicVolume 1
          else dist p q)
        (𝓝[>] 0) (𝓝 (dist p q)) := by
  have hev_lt : ∀ᶠ lam : ℝ in 𝓝[>] 0, lam * dist p q < 2 :=
    nhdsWithin_le_nhds ((isOpen_lt (continuous_id.mul continuous_const)
      continuous_const).mem_nhds (by simp))
  have hev : ∀ᶠ lam : ℝ in 𝓝[>] 0, 0 < lam ∧ dist p q ≤ 2 / lam := by
    filter_upwards [self_mem_nhdsWithin, hev_lt] with lam hlam hlt
    exact ⟨hlam, (le_div_iff₀ hlam).mpr (by linarith)⟩
  refine ⟨hev, ?_⟩
  let U : ℝ → ℝ := fun lam ↦
    dist p q + (lam * dist p q ^ 2 / 4) * (ConvexBody.unitBall n).intrinsicVolume 1
  have hU_cont : Continuous U := by dsimp only [U]; fun_prop
  have hU_lim : Tendsto U (𝓝[>] 0) (𝓝 (dist p q)) := by
    have h0 : U 0 = dist p q := by simp [U]
    exact h0 ▸ hU_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU_lim ?_ ?_
  · filter_upwards [hev] with lam h
    rw [dite_eq_left h]; exact (intrinsicVolume_one_spindleBody_bounds hn h.1 p q h.2).1
  · filter_upwards [hev] with lam h
    rw [dite_eq_left h]; exact (intrinsicVolume_one_spindleBody_bounds hn h.1 p q h.2).2

end WithDim

/-! ### Section 4: Concrete Non-Vacuity, Strictness, and Equality Witnesses in $\mathbb{R}^2$ -/

section Witnesses

/-- Concrete strict-inequality witness in `ℝ²` (`lam = 1`, `R = 1 / 2`):
`K = (1 / 2) • ConvexBody.unitBall 2` and `S = spindleBody 1 ((1 / 2) • e₀) (-(1 / 2) • e₀)`
satisfy `IsLambdaConvexBody 1 K`, `IsLambdaSpindle 1 S`, `circumradius K = 1 / 2`,
`circumradius S = 1 / 2`, `¬ IsLambdaSpindle 1 K`, the strict Linhart inequality
`2 * circumradius S < S.intrinsicVolume 1`, and the strict reverse-circumradius inequalities
`S.intrinsicVolume 1 < K.intrinsicVolume 1` and `meanWidth S < meanWidth K`. -/
theorem unitBall_spindle_finTwo_strict_witness :
    let e₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      ⟨EuclideanSpace.single 0 (1 : ℝ), by simp⟩
    let p : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • e₀.1
    let hpq : dist p (-p) ≤ 2 / (1 : ℝ) := by
      rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ p, norm_smul, Real.norm_of_nonneg two_pos.le]
      simp [p, norm_smul, norm_eq_of_mem_sphere e₀]
    let K : ConvexBody (EuclideanSpace ℝ (Fin 2)) := (1 / 2 : ℝ) • ConvexBody.unitBall 2
    let S : ConvexBody (EuclideanSpace ℝ (Fin 2)) := spindleBody 1 p (-p) zero_lt_one hpq
    IsLambdaConvexBody 1 K ∧ IsLambdaSpindle 1 S ∧
      circumradius K = 1 / 2 ∧ circumradius S = 1 / 2 ∧
      ¬ IsLambdaSpindle 1 K ∧
      2 * circumradius S < S.intrinsicVolume 1 ∧
      S.intrinsicVolume 1 < K.intrinsicVolume 1 ∧
      meanWidth S < meanWidth K := by
  intro e₀ p hpq K S
  have hK_coe : (K : Set (EuclideanSpace ℝ (Fin 2))) = Metric.closedBall 0 (1 / 2) := by
    ext x; simp only [K, ConvexBody.coe_smul, ConvexBody.coe_unitBall, mem_smul_set,
      Metric.mem_closedBall, dist_zero_right]
    refine ⟨fun ⟨y, hy, hxy⟩ ↦ ?_, fun hx ↦ ⟨(2 : ℝ) • x, ?_, by module⟩⟩
    · rw [← hxy, norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
    · rw [norm_smul, Real.norm_of_nonneg two_pos.le]; linarith
  have hcirc_B : circumradius (ConvexBody.unitBall 2) = 1 :=
    lambdaDual_unitBall_finTwo_witness.2.1
  have hcirc_K : circumradius K = 1 / 2 := by
    dsimp only [K]; rw [circumradius_smul (by norm_num : (0 : ℝ) < 1 / 2), hcirc_B, mul_one]
  have hK_ball : ∃ z : EuclideanSpace ℝ (Fin 2), (K : Set _) ⊆ Metric.closedBall z (1 / 1) :=
    exists_subset_closedBall_iff_circumradius_le.mpr (by rw [hcirc_K]; norm_num)
  have hK_dual_self : lambdaDual 1 K zero_lt_one hK_ball = K := by
    apply SetLike.coe_injective; ext y
    change y ∈ lambdaDual 1 K zero_lt_one hK_ball ↔ y ∈ (K : Set _)
    rw [mem_lambdaDual_iff_subset_closedBall, hK_coe]
    refine ⟨fun hsub ↦ mem_closedBall_zero_iff.mpr ?_, fun hy x hx ↦ ?_⟩
    · by_cases hy0 : y = 0; · rw [hy0, norm_zero]; norm_num
      have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      let w : EuclideanSpace ℝ (Fin 2) := -((1 / 2 : ℝ) / ‖y‖) • y
      have hw : w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_neg,
          abs_of_pos (by positivity), div_mul_cancel₀ _ hpos.ne']
      have hwy : ‖w - y‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hsub hw
      rw [show w - y = -((1 + (1 / 2) / ‖y‖) • y) by simp only [w]; module, norm_neg,
        norm_smul, Real.norm_of_nonneg (by positivity), add_mul, one_mul,
        div_mul_cancel₀ _ hpos.ne'] at hwy
      linarith
    · rw [Metric.mem_closedBall, dist_eq_norm, div_one]
      exact (norm_sub_le x y).trans (by
        linarith [mem_closedBall_zero_iff.mp hx, mem_closedBall_zero_iff.mp hy])
  have hK_body : IsLambdaConvexBody 1 K := hK_dual_self ▸
    isLambdaConvexBody_lambdaDual_of_circumradius_lt zero_lt_one hK_ball (by rw [hcirc_K]; norm_num)
  have hS_sp : IsLambdaSpindle 1 S := spindleBody_finTwo_witness.1
  have hcirc_S : circumradius S = 1 / 2 := lambdaDual_lensBody_finTwo_witness.2.2.2.1
  have hnot_sp : ¬ IsLambdaSpindle 1 K := fun hK_sp ↦ by
    have hK_lens : IsLambdaLens 1 K := by
      have h := (isLambdaSpindle_iff_lambdaDual_isLambdaLens (by decide) zero_lt_one hK_body
        (by rw [hcirc_K]; norm_num)).mp hK_sp
      rwa [hK_dual_self] at h
    obtain ⟨hr0, hr1, o, e, hK_eq_lens⟩ :=
      exists_lensBody_of_isLambdaLens (by decide) zero_lt_one hK_lens
    have hinr_K : inradius K = 1 / 2 := by
      have h := inradius_lambdaDual_add_circumradius (by decide : 1 ≤ 2) zero_lt_one hK_ball
      rw [hK_dual_self, hcirc_K, div_one] at h; linarith
    have ho : o = 0 := by
      obtain ⟨_, _, huniq⟩ := existsUnique_inscribed_ball_of_isLambdaConvexBody (by decide)
        zero_lt_one hK_body
      have hsub_o : Metric.closedBall o (inradius K) ⊆ (K : Set _) := fun z hz ↦ by
        rw [hK_eq_lens]; exact closedBall_subset_lensBody zero_lt_one hr0 hr1 o e hz
      exact (huniq o hsub_o).trans (huniq 0 (by rw [hinr_K, hK_coe])).symm
    have hK_lens0 : K = lensBody 1 0 e (1 / 2) zero_lt_one (by norm_num) (by norm_num) := by
      rw [hK_eq_lens]; apply SetLike.coe_injective; simp [coe_lensBody, ho, hinr_K]
    let u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      ⟨WithLp.toLp 2 ![-(e.1 1), e.1 0], by
        rw [mem_sphere_zero_iff_norm]
        refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
        have he_sq : ‖e.1‖ ^ 2 = 1 := by rw [norm_eq_of_mem_sphere e, one_pow]
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
          Fin.sum_univ_two] at he_sq ⊢
        simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
          neg_sq] at he_sq ⊢
        linarith⟩
    have hue : ⟪u.1, e.1⟫ = 0 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [u]; ring
    have hsuppK : K.innerSupportFun u.1 = 1 / 2 := by
      dsimp only [K]; rw [ConvexBody.innerSupportFun_smul (by norm_num : (0 : ℝ) ≤ 1 / 2),
        ConvexBody.innerSupportFun_unitBall, norm_eq_of_mem_sphere u, mul_one]
    have hsuppL : K.innerSupportFun u.1 = Real.sqrt (3 / 4) := by
      rw [hK_lens0, innerSupportFun_lensBody_zero zero_lt_one (by norm_num) (by norm_num) e u,
        Metric.antipodalDist_eq_arccos_abs_inner, hue, abs_zero, Real.arccos_zero,
        lensSupportProfile_of_cos_lt (by rw [Real.cos_pi_div_two]; norm_num),
        Real.sin_pi_div_two, mul_one]
      congr 1; norm_num
    have hsq := congrArg (· ^ 2) (hsuppK.symm.trans hsuppL)
    rw [Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq
  obtain ⟨hV_le, hV_iff⟩ := reverse_circumradius_meanWidth (by decide) zero_lt_one hK_body hS_sp
    (hcirc_K.trans hcirc_S.symm)
  obtain ⟨hw_le, hw_iff⟩ := meanWidth_ge_of_isLambdaSpindle (by decide) zero_lt_one hK_body hS_sp
    (hcirc_K.trans hcirc_S.symm)
  exact ⟨hK_body, hS_sp, hcirc_K, hcirc_S, hnot_sp,
    two_mul_circumradius_lt_intrinsicVolume_one_of_nonempty_interior (by decide) hS_sp.1.1,
    lt_of_le_of_ne hV_le (fun h ↦ hnot_sp (hV_iff.mp h.symm)),
    lt_of_le_of_ne hw_le (fun h ↦ hnot_sp (hw_iff.mp h.symm))⟩


end Witnesses
end Papers.arxiv_2511_11901
end
