module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey G. Bobkov, Friedrich Götze, "On
   Subgradients of Convex Functions and Orlicz Pseudo-Norms for Vector-Valued Functions",
   arXiv:2512.00184 (v3), https://arxiv.org/abs/2512.00184. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_00184.PseudoNorms

import Mathlib.Analysis.MeanInequalities
import Mathlib.Basic.Real.ConjExponents
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# One-Dimensional Power Functions $L(x) = |x|^p$ (Example 8.3)

This module formalizes Example 8.3 of Sergey G. Bobkov and Friedrich Götze, *On Subgradients of
Convex Functions and Orlicz Pseudo-Norms for Vector-Valued Functions* (`arXiv:2512.00184v3`,
`Orlicz-norms6-Revision2.tex`, lines 1224–1238).

## Main declarations

- `Papers.arxiv_2512_00184.example_8_3_extLegendre`: conjugate transform
  $L^*(x) = (q p^{q - 1})^{-1} |x|^q$ of $L(x) = |x|^p$ for $1 < p < \infty$ and $q = p / (p - 1)$.
- `Papers.arxiv_2512_00184.example_8_3_luxemburg`: $\|u\|_L = \|u\|_p$.
- `Papers.arxiv_2512_00184.example_8_3_luxemburg_conjugate`:
  $\|u\|_{L^*} = p^{-1/p} q^{-1/q} \|u\|_q$.
- `Papers.arxiv_2512_00184.example_8_3_orlicz`: eq. (8.4),
  $|u|_L = p^{1/p} q^{1/q} \|u\|_p = p^{1/p} q^{1/q} \|u\|_L$.
-/

open MeasureTheory Filter Topology ENNReal Real
open scoped InnerProductSpace NNReal RealInnerProductSpace

public section

namespace Papers.arxiv_2512_00184

section Example83

private lemma conjExponent_relations {p : ℝ} (hp : 1 < p) :
    let q := p / (p - 1)
    1 < q ∧ p.HolderConjugate q ∧ (q - 1) * p = q ∧ p - 1 = p / q := by
  intro q
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  have hconj : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  have hq : 1 < q := hconj.symm.lt
  have hqp : (q - 1) * p = q := by
    dsimp only [q]
    field_simp [hp1_pos.ne']
    ring
  have hpq : p - 1 = p / q := by
    dsimp only [q]
    field_simp [hp1_pos.ne', hp_pos.ne']
  exact ⟨hq, hconj, hqp, hpq⟩

private lemma enorm_rpow_eq_ofReal_abs {p : ℝ} (hp_pos : 0 < p) (x : ℝ) :
    ‖x‖ₑ ^ p = ENNReal.ofReal (|x| ^ p) := by
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg x) hp_pos.le]

private lemma ofReal_abs_smul_rpow {p : ℝ} (hp_pos : 0 < p) (c : ℝ≥0) (hc : 0 < c) (x : ℝ) :
    ENNReal.ofReal (|(c : ℝ)⁻¹ • x| ^ p) = ((c : ℝ≥0∞) ^ p)⁻¹ * ENNReal.ofReal (|x| ^ p) := by
  have hc_inv_nn : (0 : ℝ) ≤ (c : ℝ)⁻¹ := inv_nonneg.mpr c.2
  have hinv_pow : ((c : ℝ)⁻¹) ^ p = ((c : ℝ) ^ p)⁻¹ := Real.inv_rpow c.2 p
  have hcoe1 : ENNReal.ofReal ((c : ℝ) ^ p) = (c : ℝ≥0∞) ^ p := by
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg c) hp_pos.le]
  have hcoe : ENNReal.ofReal (((c : ℝ)⁻¹) ^ p) = ((c : ℝ≥0∞) ^ p)⁻¹ := by
    rw [hinv_pow, ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos (by exact_mod_cast hc) p), hcoe1]
  rw [smul_eq_mul, abs_mul, abs_of_nonneg hc_inv_nn,
    Real.mul_rpow hc_inv_nn (abs_nonneg x),
    ENNReal.ofReal_mul (Real.rpow_nonneg hc_inv_nn p), hcoe]

/-- **Example 8.3 (conjugate transform)**: for $L(x) = |x|^p$ on $\mathbb{R}$ ($1 < p < \infty$)
and $q = p / (p - 1)$, $L^*(x) = (q p^{q - 1})^{-1} |x|^q$
(`Orlicz-norms6-Revision2.tex`, line 1228). -/
theorem example_8_3_extLegendre {p : ℝ} (hp : 1 < p) (x : ℝ) :
    let q := p / (p - 1)
    extLegendre (fun y : ℝ ↦ ENNReal.ofReal (|y| ^ p)) x =
      ENNReal.ofReal ((q * p ^ (q - 1))⁻¹ * |x| ^ q) := by
  intro q
  obtain ⟨hq, hconj, hqp, _⟩ := conjExponent_relations hp
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hq_pos : 0 < q := zero_lt_one.trans hq
  rw [extLegendre_def]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun y ↦ ?_
    rw [← ENNReal.ofReal_sub _ (Real.rpow_nonneg (abs_nonneg y) p)]
    refine ENNReal.ofReal_le_ofReal ?_
    set a : ℝ := |y| * p ^ (1 / p)
    set b : ℝ := |x| * p ^ (-(1 / p))
    have hyoung : |a| * |b| ≤ |a| ^ p / p + |b| ^ q / q := by
      simpa [q] using Real.young_inequality |a| |b| hconj
    rw [abs_of_nonneg (by positivity : 0 ≤ a), abs_of_nonneg (by positivity : 0 ≤ b)] at hyoung
    have hab : x * y ≤ a * b := by
      calc x * y ≤ |x * y| := le_abs_self _
        _ = |x| * |y| := abs_mul x y
        _ = a * b := by
          dsimp only [a, b]
          rw [mul_mul_mul_comm, mul_comm |y| |x|, ← Real.rpow_add hp_pos,
            add_neg_cancel, Real.rpow_zero, mul_one]
    have ha_pow : a ^ p / p = |y| ^ p := by
      dsimp only [a]
      rw [Real.mul_rpow (abs_nonneg y) (Real.rpow_nonneg hp_pos.le _),
        ← Real.rpow_mul hp_pos.le, one_div_mul_cancel hp_pos.ne', Real.rpow_one,
        mul_div_cancel_right₀ _ hp_pos.ne']
    have hb_pow : b ^ q / q = (q * p ^ (q - 1))⁻¹ * |x| ^ q := by
      dsimp only [b]
      rw [Real.mul_rpow (abs_nonneg x) (Real.rpow_nonneg hp_pos.le _),
        ← Real.rpow_mul hp_pos.le]
      have hexp : -(1 / p) * q = -(q - 1) := by
        have h1 : (1 / p) * q = q - 1 := by
          rw [one_div, inv_mul_eq_div, div_eq_iff hp_pos.ne']
          linarith [hqp]
        linarith
      rw [hexp, Real.rpow_neg hp_pos.le, div_eq_mul_inv, mul_comm, ← mul_assoc, mul_inv]
      ring
    have hxy : ⟪x, y⟫ = x * y := by simp [mul_comm]
    rw [hxy]
    linarith
  · rcases eq_or_ne x 0 with rfl | hx_ne
    · refine le_iSup_of_le 0 ?_
      simp [Real.zero_rpow hq_pos.ne', Real.zero_rpow hp_pos.ne']
    · set y₀ : ℝ := if 0 ≤ x then (|x| / p) ^ (q - 1) else -((|x| / p) ^ (q - 1))
      have hy₀_abs : |y₀| = (|x| / p) ^ (q - 1) := by
        dsimp only [y₀]
        split_ifs <;>
          simp [abs_of_nonneg (Real.rpow_nonneg (div_nonneg (abs_nonneg x) hp_pos.le) _)]
      have hxy₀ : x * y₀ = |x| * (|x| / p) ^ (q - 1) := by
        dsimp only [y₀]
        split_ifs with hx_nonneg
        · rw [abs_of_nonneg hx_nonneg]
        · push Not at hx_nonneg
          rw [abs_of_neg hx_nonneg]
          ring
      refine le_iSup_of_le y₀ ?_
      rw [← ENNReal.ofReal_sub _ (Real.rpow_nonneg (abs_nonneg y₀) p)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hxy_inner : ⟪x, y₀⟫ = x * y₀ := by simp [mul_comm]
      rw [hxy_inner, hxy₀, hy₀_abs, ← Real.rpow_mul (div_nonneg (abs_nonneg x) hp_pos.le), hqp,
        Real.div_rpow (abs_nonneg x) hp_pos.le (q - 1),
        Real.div_rpow (abs_nonneg x) hp_pos.le q]
      have hp_rel : p ^ q = p ^ (q - 1) * p := by
        conv_lhs => rw [show q = (q - 1) + 1 by ring, Real.rpow_add hp_pos, Real.rpow_one]
      have hq_inv : 1 - p⁻¹ = q⁻¹ := by
        have h := hconj.inv_add_inv_eq_one
        linarith
      have h_id : |x| * (|x| ^ (q - 1) / p ^ (q - 1)) - |x| ^ q / p ^ q =
          (q * p ^ (q - 1))⁻¹ * |x| ^ q := by
        calc |x| * (|x| ^ (q - 1) / p ^ (q - 1)) - |x| ^ q / p ^ q
            = (|x| * |x| ^ (q - 1)) / p ^ (q - 1) - |x| ^ q / (p ^ (q - 1) * p) := by
              rw [mul_div_assoc, hp_rel]
          _ = |x| ^ q / p ^ (q - 1) - (|x| ^ q / p ^ (q - 1)) * p⁻¹ := by
              have hx_pow : |x| * |x| ^ (q - 1) = |x| ^ q := by
                conv_lhs =>
                  lhs
                  rw [← Real.rpow_one |x|]
                rw [← Real.rpow_add (abs_pos.mpr hx_ne), show 1 + (q - 1) = q by ring]
              rw [hx_pow]
              simp only [div_eq_mul_inv, mul_inv, mul_assoc]
          _ = (|x| ^ q / p ^ (q - 1)) * (1 - p⁻¹) := by ring
          _ = (|x| ^ q / p ^ (q - 1)) * q⁻¹ := by rw [hq_inv]
          _ = (q * p ^ (q - 1))⁻¹ * |x| ^ q := by
              rw [mul_inv, div_eq_mul_inv]
              ring
      exact h_id.ge

/-- **Example 8.3 (Luxemburg norm for $L(x) = |x|^p$)**: for $1 < p < \infty$ and measurable
$u : \Omega \to \mathbb{R}$, $\|u\|_L = \|u\|_p$ (`Orlicz-norms6-Revision2.tex`, line 1232). -/
theorem example_8_3_luxemburg {Ω : Type*} [MeasurableSpace Ω] {p : ℝ} (hp : 1 < p)
    (μ : Measure Ω) {u : Ω → ℝ} (hu : Measurable u) :
    luxemburgPseudoNorm (fun x : ℝ ↦ ENNReal.ofReal (|x| ^ p)) μ u =
      eLpNorm u (ENNReal.ofReal p) μ := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp_ne_zero : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hp_ne_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_eLpNorm' hp_ne_zero hp_ne_top hu.aestronglyMeasurable,
    eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp_pos.le, luxemburgPseudoNorm_def]
  set I : ℝ≥0∞ := ∫⁻ ω, ‖u ω‖ₑ ^ p ∂μ
  have hI_eq : I = ∫⁻ ω, ENNReal.ofReal (|u ω| ^ p) ∂μ :=
    lintegral_congr fun ω ↦ enorm_rpow_eq_ofReal_abs hp_pos (u ω)
  refine le_antisymm ?_ ?_
  · rcases eq_top_or_lt_top (I ^ (1 / p)) with htop | hlt
    · rw [htop]
      exact le_top
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      set c : ℝ≥0 := (I ^ (1 / p)).toNNReal + ε
      have hc_pos : 0 < c := add_pos_of_nonneg_of_pos (NNReal.coe_nonneg _) hε
      have hIp_le_c : I ^ (1 / p) ≤ (c : ℝ≥0∞) := by
        have hcoe : ((I ^ (1 / p)).toNNReal : ℝ≥0∞) = I ^ (1 / p) :=
          ENNReal.coe_toNNReal hlt.ne
        rw [← hcoe, ENNReal.coe_add]
        exact le_self_add
      have hint_le : ∫⁻ ω, ENNReal.ofReal (|(c : ℝ)⁻¹ • u ω| ^ p) ∂μ ≤ 1 := by
        simp_rw [ofReal_abs_smul_rpow hp_pos c hc_pos]
        rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr
          (ENNReal.rpow_pos (by exact_mod_cast hc_pos) ENNReal.coe_ne_top).ne'), ← hI_eq]
        have hI_le_cp : I ≤ (c : ℝ≥0∞) ^ p := by
          have h := ENNReal.rpow_le_rpow hIp_le_c hp_pos.le
          rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one] at h
        exact (ENNReal.inv_mul_le_iff
          (ENNReal.rpow_pos (by exact_mod_cast hc_pos) ENNReal.coe_ne_top).ne'
          (ENNReal.rpow_ne_top_of_nonneg hp_pos.le ENNReal.coe_ne_top)).mpr
          (by simpa [mul_one] using hI_le_cp)
      have hle_c : (⨅ (c : ℝ≥0) (_ : 0 < c)
          (_ : ∫⁻ ω, ENNReal.ofReal (|(c : ℝ)⁻¹ • u ω| ^ p) ∂μ ≤ 1), (c : ℝ≥0∞)) ≤ (c : ℝ≥0∞) :=
        iInf₂_le_of_le c hc_pos (iInf_le_of_le hint_le le_rfl)
      have hc_eq : (c : ℝ≥0∞) = I ^ (1 / p) + (ε : ℝ≥0∞) := by
        rw [ENNReal.coe_add, ENNReal.coe_toNNReal hlt.ne]
      rwa [hc_eq] at hle_c
  · refine le_iInf₂ fun c hc ↦ le_iInf fun hint ↦ ?_
    simp_rw [ofReal_abs_smul_rpow hp_pos c hc] at hint
    rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr
      (ENNReal.rpow_pos (by exact_mod_cast hc) ENNReal.coe_ne_top).ne'), ← hI_eq] at hint
    have hI_le_cp : I ≤ (c : ℝ≥0∞) ^ p := by
      have h := (ENNReal.inv_mul_le_iff
        (ENNReal.rpow_pos (by exact_mod_cast hc) ENNReal.coe_ne_top).ne'
        (ENNReal.rpow_ne_top_of_nonneg hp_pos.le ENNReal.coe_ne_top)).mp hint
      simpa [mul_one] using h
    have h := ENNReal.rpow_le_rpow hI_le_cp (one_div_nonneg.mpr hp_pos.le)
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one] at h

/-- **Example 8.3 (conjugate Luxemburg norm)**: for $L(x) = |x|^p$ on $\mathbb{R}$
($1 < p < \infty$), $q = p / (p - 1)$, and measurable $u : \Omega \to \mathbb{R}$,
$\|u\|_{L^*} = p^{-1/p} q^{-1/q} \|u\|_q$ (`Orlicz-norms6-Revision2.tex`, line 1233). -/
theorem example_8_3_luxemburg_conjugate {Ω : Type*} [MeasurableSpace Ω] {p : ℝ} (hp : 1 < p)
    (μ : Measure Ω) {u : Ω → ℝ} (hu : Measurable u) :
    let q := p / (p - 1)
    luxemburgPseudoNorm (extLegendre (fun x : ℝ ↦ ENNReal.ofReal (|x| ^ p))) μ u =
      ENNReal.ofReal (p ^ (-(1 / p)) * q ^ (-(1 / q))) * eLpNorm u (ENNReal.ofReal q) μ := by
  intro q
  obtain ⟨hq, hconj, hqp, _⟩ := conjExponent_relations hp
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hq_pos : 0 < q := zero_lt_one.trans hq
  set κ : ℝ := (q * p ^ (q - 1))⁻¹
  set α : ℝ := p ^ (-(1 / p)) * q ^ (-(1 / q))
  have hα_pos : 0 < α :=
    mul_pos (Real.rpow_pos_of_pos hp_pos _) (Real.rpow_pos_of_pos hq_pos _)
  have hα_pow : α ^ q = κ := by
    dsimp only [α, κ]
    rw [Real.mul_rpow (Real.rpow_nonneg hp_pos.le _) (Real.rpow_nonneg hq_pos.le _),
      ← Real.rpow_mul hp_pos.le, ← Real.rpow_mul hq_pos.le]
    have h1 : -(1 / p) * q = -(q - 1) := by
      have h : (1 / p) * q = q - 1 := by
        rw [one_div, inv_mul_eq_div, div_eq_iff hp_pos.ne']
        linarith [hqp]
      linarith
    have h2 : -(1 / q) * q = -1 := by
      rw [neg_mul, one_div_mul_cancel hq_pos.ne']
    rw [h1, h2, Real.rpow_neg hp_pos.le, Real.rpow_neg_one, mul_comm, mul_inv]
  have hleg_eq : extLegendre (fun x : ℝ ↦ ENNReal.ofReal (|x| ^ p)) =
      fun x : ℝ ↦ ENNReal.ofReal (|α * x| ^ q) := by
    ext x
    rw [example_8_3_extLegendre hp x, abs_mul, abs_of_nonneg hα_pos.le,
      Real.mul_rpow hα_pos.le (abs_nonneg x), hα_pow]
  rw [hleg_eq]
  have h_scale : luxemburgPseudoNorm (fun x : ℝ ↦ ENNReal.ofReal (|α * x| ^ q)) μ u =
      luxemburgPseudoNorm (fun x : ℝ ↦ ENNReal.ofReal (|x| ^ q)) μ (α • u) := by
    simp only [luxemburgPseudoNorm_def, Pi.smul_apply, smul_eq_mul]
    refine iInf_congr fun c ↦ iInf_congr fun _ ↦ ?_
    have hpt : ∀ ω, |α * ((c : ℝ)⁻¹ * u ω)| ^ q = |(c : ℝ)⁻¹ * (α * u ω)| ^ q := fun ω ↦ by
      ring_nf
    simp_rw [hpt]
  rw [h_scale,
    luxemburgPseudoNorm_smul_of_nonneg (by simp [Real.zero_rpow hq_pos.ne']) μ u hα_pos.le,
    example_8_3_luxemburg hq μ hu]

/-- Hölder's inequality for `eLpNorm` on `ℝ≥0∞` for measurable functions. -/
private lemma lintegral_enorm_mul_le_eLpNorm_mul_eLpNorm {Ω : Type*} [MeasurableSpace Ω]
    {p q : ℝ} (hpq : p.HolderConjugate q) (μ : Measure Ω) {u v : Ω → ℝ}
    (hu : Measurable u) (hv : Measurable v) :
    ∫⁻ ω, ‖u ω‖ₑ * ‖v ω‖ₑ ∂μ ≤ eLpNorm u (ENNReal.ofReal p) μ * eLpNorm v (ENNReal.ofReal q) μ := by
  have hp_pos : 0 < p := hpq.pos
  have hq_pos : 0 < q := hpq.symm.pos
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hq_ne0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq_pos).ne'
  set A : ℝ≥0∞ := eLpNorm u (ENNReal.ofReal p) μ
  set B : ℝ≥0∞ := eLpNorm v (ENNReal.ofReal q) μ
  have hA_eq : A = (∫⁻ ω, ‖u ω‖ₑ ^ p ∂μ) ^ (1 / p) := by
    dsimp only [A]
    rw [eLpNorm_eq_eLpNorm' hp_ne0 ENNReal.ofReal_ne_top hu.aestronglyMeasurable,
      eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp_pos.le]
  have hB_eq : B = (∫⁻ ω, ‖v ω‖ₑ ^ q ∂μ) ^ (1 / q) := by
    dsimp only [B]
    rw [eLpNorm_eq_eLpNorm' hq_ne0 ENNReal.ofReal_ne_top hv.aestronglyMeasurable,
      eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hq_pos.le]
  rcases eq_or_ne A 0 with hA0 | hA_ne0
  · rw [hA0, zero_mul, nonpos_iff_eq_zero]
    have hint0 : ∫⁻ ω, ‖u ω‖ₑ ^ p ∂μ = 0 := by
      rw [hA_eq] at hA0
      have h := congrArg (· ^ p) hA0
      change ((∫⁻ ω, ‖u ω‖ₑ ^ p ∂μ) ^ (1 / p)) ^ p = 0 ^ p at h
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one,
        ENNReal.zero_rpow_of_pos hp_pos] at h
    have hae0 : ∀ᵐ ω ∂μ, ‖u ω‖ₑ = 0 := by
      have hae_pow : ∀ᵐ ω ∂μ, ‖u ω‖ₑ ^ p = 0 :=
        (lintegral_eq_zero_iff (hu.eNorm.pow_const p)).mp hint0
      filter_upwards [hae_pow] with ω hω
      exact (ENNReal.rpow_eq_zero_iff.mp hω).resolve_right (fun ⟨_, hneg⟩ ↦ by linarith) |>.1
    refine (lintegral_eq_zero_iff (hu.eNorm.mul hv.eNorm)).mpr ?_
    filter_upwards [hae0] with ω hω
    simp [hω]
  rcases eq_or_ne B 0 with hB0 | hB_ne0
  · rw [hB0, mul_zero, nonpos_iff_eq_zero]
    have hint0 : ∫⁻ ω, ‖v ω‖ₑ ^ q ∂μ = 0 := by
      rw [hB_eq] at hB0
      have h := congrArg (· ^ q) hB0
      change ((∫⁻ ω, ‖v ω‖ₑ ^ q ∂μ) ^ (1 / q)) ^ q = 0 ^ q at h
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one,
        ENNReal.zero_rpow_of_pos hq_pos] at h
    have hae0 : ∀ᵐ ω ∂μ, ‖v ω‖ₑ = 0 := by
      have hae_pow : ∀ᵐ ω ∂μ, ‖v ω‖ₑ ^ q = 0 :=
        (lintegral_eq_zero_iff (hv.eNorm.pow_const q)).mp hint0
      filter_upwards [hae_pow] with ω hω
      exact (ENNReal.rpow_eq_zero_iff.mp hω).resolve_right (fun ⟨_, hneg⟩ ↦ by linarith) |>.1
    refine (lintegral_eq_zero_iff (hu.eNorm.mul hv.eNorm)).mpr ?_
    filter_upwards [hae0] with ω hω
    simp [hω]
  rcases eq_top_or_lt_top A with hA_top | hA_top
  · rw [hA_top, ENNReal.top_mul hB_ne0]
    exact le_top
  rcases eq_top_or_lt_top B with hB_top | hB_top
  · rw [hB_top, ENNReal.mul_top hA_ne0]
    exact le_top
  have hAp : ∫⁻ ω, ‖u ω‖ₑ ^ p ∂μ = A ^ p := by
    rw [hA_eq, ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
  have hBq : ∫⁻ ω, ‖v ω‖ₑ ^ q ∂μ = B ^ q := by
    rw [hB_eq, ← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one]
  have hint_le := lintegral_mono (μ := μ) fun ω ↦
    ENNReal.young_inequality (‖u ω‖ₑ / A) (‖v ω‖ₑ / B) hpq
  have hlhs : ∫⁻ ω, (‖u ω‖ₑ / A) * (‖v ω‖ₑ / B) ∂μ =
      (∫⁻ ω, ‖u ω‖ₑ * ‖v ω‖ₑ ∂μ) / (A * B) := by
    have h_eq : ∀ ω, (‖u ω‖ₑ / A) * (‖v ω‖ₑ / B) = (A * B)⁻¹ * (‖u ω‖ₑ * ‖v ω‖ₑ) := fun ω ↦ by
      simp only [div_eq_mul_inv]
      rw [ENNReal.mul_inv (Or.inl hA_ne0) (Or.inl hA_top.ne)]
      ring
    simp_rw [h_eq]
    rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (mul_ne_zero hA_ne0 hB_ne0)),
      div_eq_mul_inv, mul_comm]
  have hrhs : ∫⁻ ω, ((‖u ω‖ₑ / A) ^ p / ENNReal.ofReal p +
      (‖v ω‖ₑ / B) ^ q / ENNReal.ofReal q) ∂μ = 1 := by
    simp_rw [div_eq_mul_inv]
    rw [lintegral_add_left' (by fun_prop),
      lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr hp_ne0),
      lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr hq_ne0)]
    have h1 : ∫⁻ ω, (‖u ω‖ₑ * A⁻¹) ^ p ∂μ = 1 := by
      simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, mul_comm _ ((A⁻¹) ^ p),
        ENNReal.inv_rpow]
      rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr
        (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hA_ne0) hA_top.ne).ne'), hAp,
        ENNReal.inv_mul_cancel (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hA_ne0) hA_top.ne).ne'
          (ENNReal.rpow_ne_top_of_nonneg hp_pos.le hA_top.ne)]
    have h2 : ∫⁻ ω, (‖v ω‖ₑ * B⁻¹) ^ q ∂μ = 1 := by
      simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le, mul_comm _ ((B⁻¹) ^ q),
        ENNReal.inv_rpow]
      rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr
        (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hB_ne0) hB_top.ne).ne'), hBq,
        ENNReal.inv_mul_cancel (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hB_ne0) hB_top.ne).ne'
          (ENNReal.rpow_ne_top_of_nonneg hq_pos.le hB_top.ne)]
    rw [h1, h2, ← ENNReal.ofReal_inv_of_pos hp_pos, ← ENNReal.ofReal_inv_of_pos hq_pos,
      one_mul, one_mul, ← ENNReal.ofReal_add (by positivity) (by positivity),
      hpq.inv_add_inv_eq_one, ENNReal.ofReal_one]
  rw [hlhs, hrhs] at hint_le
  simpa [one_mul] using (ENNReal.div_le_iff_le_mul (Or.inl (mul_ne_zero hA_ne0 hB_ne0))
    (Or.inl (ENNReal.mul_ne_top hA_top.ne hB_top.ne))).mp hint_le

/-- **Example 8.3 (Orlicz norm for $L(x) = |x|^p$)**: for $1 < p < \infty$, $q = p / (p - 1)$,
and measurable $u : \Omega \to \mathbb{R}$,
$|u|_L = p^{1/p} q^{1/q} \|u\|_p = p^{1/p} q^{1/q} \|u\|_L$
(`Orlicz-norms6-Revision2.tex`, eq. (8.4), lines 1236–1238). -/
theorem example_8_3_orlicz {Ω : Type*} [MeasurableSpace Ω] {p : ℝ} (hp : 1 < p)
    (μ : Measure Ω) [IsFiniteMeasure μ] {u : Ω → ℝ} (hu : Measurable u) :
    let q := p / (p - 1)
    orliczPseudoNorm (fun x : ℝ ↦ ENNReal.ofReal (|x| ^ p)) μ u =
      ENNReal.ofReal (p ^ (1 / p) * q ^ (1 / q)) *
        luxemburgPseudoNorm (fun x : ℝ ↦ ENNReal.ofReal (|x| ^ p)) μ u := by
  intro q
  obtain ⟨hq, hconj, hqp, _⟩ := conjExponent_relations hp
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hq_ne0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq_pos).ne'
  set C : ℝ := p ^ (1 / p) * q ^ (1 / q)
  have hC_pos : 0 < C :=
    mul_pos (Real.rpow_pos_of_pos hp_pos _) (Real.rpow_pos_of_pos hq_pos _)
  set Cinv : ℝ := p ^ (-(1 / p)) * q ^ (-(1 / q))
  have hC_inv : C * Cinv = 1 := by
    dsimp only [C, Cinv]
    rw [mul_mul_mul_comm, ← Real.rpow_add hp_pos, ← Real.rpow_add hq_pos,
      add_neg_cancel, add_neg_cancel, Real.rpow_zero, Real.rpow_zero, mul_one]
  set L : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (|x| ^ p)
  rw [example_8_3_luxemburg hp μ hu]
  set U : ℝ≥0∞ := eLpNorm u (ENNReal.ofReal p) μ
  refine le_antisymm ?_ ?_
  · rw [orliczPseudoNorm_def]
    refine iSup₂_le fun v hv ↦ iSup_le fun hv_norm ↦ ?_
    have hv_meas : Measurable v := by rwa [← BorelSpace.measurable_eq (α := ℝ)] at hv
    rw [example_8_3_luxemburg_conjugate hp μ hv_meas] at hv_norm
    have hv_q : eLpNorm v (ENNReal.ofReal q) μ ≤ ENNReal.ofReal C := by
      have hmul := mul_le_mul_right hv_norm (ENNReal.ofReal C)
      rw [mul_one, ← mul_assoc, ← ENNReal.ofReal_mul hC_pos.le, hC_inv,
        ENNReal.ofReal_one, one_mul] at hmul
      exact hmul
    calc ∫⁻ ω, ENNReal.ofReal ⟪u ω, v ω⟫ ∂μ
        ≤ ∫⁻ ω, ‖u ω‖ₑ * ‖v ω‖ₑ ∂μ := by
          refine lintegral_mono fun ω ↦ ?_
          rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
            ← ENNReal.ofReal_mul (abs_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hinner : ⟪u ω, v ω⟫ = u ω * v ω := by simp [mul_comm]
          rw [hinner]
          exact (le_abs_self _).trans_eq (abs_mul _ _)
      _ ≤ U * eLpNorm v (ENNReal.ofReal q) μ :=
          lintegral_enorm_mul_le_eLpNorm_mul_eLpNorm hconj μ hu hv_meas
      _ ≤ U * ENNReal.ofReal C := mul_le_mul_right hv_q _
      _ = ENNReal.ofReal C * U := mul_comm _ _
  · have h_finite : ∀ {w : Ω → ℝ}, Measurable w → eLpNorm w (ENNReal.ofReal p) μ < ∞ →
        ENNReal.ofReal C * eLpNorm w (ENNReal.ofReal p) μ ≤ orliczPseudoNorm L μ w := by
      intro w hw hw_top
      set W : ℝ≥0∞ := eLpNorm w (ENNReal.ofReal p) μ
      rcases eq_or_ne W 0 with hW0 | hW_ne0
      · simp [hW0]
      · set r : ℝ := W.toReal
        have hr_pos : 0 < r := ENNReal.toReal_pos hW_ne0 hw_top.ne
        have hW_int : ∫⁻ ω, ENNReal.ofReal (|w ω| ^ p) ∂μ = ENNReal.ofReal (r ^ p) := by
          have h1 : W = (∫⁻ ω, ‖w ω‖ₑ ^ p ∂μ) ^ (1 / p) := by
            dsimp only [W]
            rw [eLpNorm_eq_eLpNorm' hp_ne0 ENNReal.ofReal_ne_top hw.aestronglyMeasurable,
              eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp_pos.le]
          have h2 : ∫⁻ ω, ‖w ω‖ₑ ^ p ∂μ = W ^ p := by
            rw [h1, ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
          have h3 : ∫⁻ ω, ENNReal.ofReal (|w ω| ^ p) ∂μ = ∫⁻ ω, ‖w ω‖ₑ ^ p ∂μ :=
            lintegral_congr fun ω ↦ (enorm_rpow_eq_ofReal_abs hp_pos (w ω)).symm
          rw [h3, h2, ← ENNReal.ofReal_toReal hw_top.ne,
            ENNReal.ofReal_rpow_of_nonneg hr_pos.le hp_pos.le]
        let v : Ω → ℝ := fun ω ↦
          C * r ^ (1 - p) * (if 0 ≤ w ω then |w ω| ^ (p - 1) else -(|w ω| ^ (p - 1)))
        have hv_meas : Measurable v := by
          refine measurable_const.mul (Measurable.ite (measurableSet_le measurable_const hw) ?_ ?_)
          · exact (continuous_abs.measurable.comp hw).pow_const (p - 1)
          · exact ((continuous_abs.measurable.comp hw).pow_const (p - 1)).neg
        have hv_abs_q : ∀ ω, |v ω| ^ q = C ^ q * r ^ (-p) * |w ω| ^ p := by
          intro ω
          have hv_abs : |v ω| = C * r ^ (1 - p) * |w ω| ^ (p - 1) := by
            dsimp only [v]
            rw [abs_mul, abs_of_pos (mul_pos hC_pos (Real.rpow_pos_of_pos hr_pos _))]
            congr 1
            split_ifs <;> simp [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
          have hexp1 : (p - 1) * q = p := by linarith
          have hexp2 : (1 - p) * q = -p := by linarith
          rw [hv_abs, Real.mul_rpow (mul_nonneg hC_pos.le (Real.rpow_nonneg hr_pos.le _))
            (Real.rpow_nonneg (abs_nonneg _) _),
            Real.mul_rpow hC_pos.le (Real.rpow_nonneg hr_pos.le _),
            ← Real.rpow_mul hr_pos.le, ← Real.rpow_mul (abs_nonneg _), hexp1, hexp2]
        have hv_norm : luxemburgPseudoNorm (extLegendre L) μ v ≤ 1 := by
          rw [example_8_3_luxemburg_conjugate hp μ hv_meas,
            eLpNorm_eq_eLpNorm' hq_ne0 ENNReal.ofReal_ne_top hv_meas.aestronglyMeasurable,
            eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hq_pos.le]
          have hint_vq : ∫⁻ ω, ‖v ω‖ₑ ^ q ∂μ = ENNReal.ofReal (C ^ q) := by
            have hpt : ∀ ω, ‖v ω‖ₑ ^ q =
                ENNReal.ofReal (C ^ q * r ^ (-p)) * ENNReal.ofReal (|w ω| ^ p) := by
              intro ω
              rw [enorm_rpow_eq_ofReal_abs hq_pos (v ω), hv_abs_q ω,
                ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hC_pos.le _)
                  (Real.rpow_nonneg hr_pos.le _))]
            simp_rw [hpt]
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hW_int,
              ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hC_pos.le _)
                (Real.rpow_nonneg hr_pos.le _)),
              mul_assoc, ← Real.rpow_add hr_pos, neg_add_cancel, Real.rpow_zero, mul_one]
          have hCq_rpow : ENNReal.ofReal (C ^ q) ^ (1 / q) = ENNReal.ofReal C := by
            rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hC_pos.le q)
              (one_div_nonneg.mpr hq_pos.le), ← Real.rpow_mul hC_pos.le,
              mul_one_div_cancel hq_pos.ne', Real.rpow_one]
          rw [hint_vq, hCq_rpow,
            ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hp_pos.le _)
              (Real.rpow_nonneg hq_pos.le _)), mul_comm Cinv C, hC_inv, ENNReal.ofReal_one]
        have hwv : ∀ ω, ⟪w ω, v ω⟫ = C * r ^ (1 - p) * |w ω| ^ p := by
          intro ω
          have hinner : ⟪w ω, v ω⟫ = w ω * v ω := by simp [mul_comm]
          rw [hinner]
          dsimp only [v]
          have hsign : w ω * (if 0 ≤ w ω then |w ω| ^ (p - 1) else -(|w ω| ^ (p - 1))) =
              |w ω| ^ p := by
            rcases lt_trichotomy (w ω) 0 with hneg | h0 | hpos_w
            · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (not_le.mpr hneg h)),
                abs_of_neg hneg]
              have : -w ω * (-w ω) ^ (p - 1) = (-w ω) ^ p := by
                conv_lhs =>
                  lhs
                  rw [← Real.rpow_one (-w ω)]
                rw [← Real.rpow_add (neg_pos.mpr hneg)]
                ring_nf
              linarith
            · simp [h0, Real.zero_rpow hp_pos.ne']
            · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hpos_w.le)),
                abs_of_pos hpos_w]
              conv_lhs =>
                lhs
                rw [← Real.rpow_one (w ω)]
              rw [← Real.rpow_add hpos_w]
              ring_nf
          calc w ω * (C * r ^ (1 - p) *
                if 0 ≤ w ω then |w ω| ^ (p - 1) else -(|w ω| ^ (p - 1)))
              = C * r ^ (1 - p) *
                (w ω * if 0 ≤ w ω then |w ω| ^ (p - 1) else -(|w ω| ^ (p - 1))) := by ring
            _ = C * r ^ (1 - p) * |w ω| ^ p := by rw [hsign]
        have hint_wv : ∫⁻ ω, ENNReal.ofReal ⟪w ω, v ω⟫ ∂μ = ENNReal.ofReal C * W := by
          simp_rw [hwv, ENNReal.ofReal_mul (mul_nonneg hC_pos.le (Real.rpow_nonneg hr_pos.le _))]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hW_int,
            ← ENNReal.ofReal_mul (mul_nonneg hC_pos.le (Real.rpow_nonneg hr_pos.le _)),
            mul_assoc, ← Real.rpow_add hr_pos, sub_add_cancel, Real.rpow_one,
            ENNReal.ofReal_mul hC_pos.le, ENNReal.ofReal_toReal hw_top.ne]
        rw [← hint_wv, orliczPseudoNorm_def]
        exact le_iSup₂_of_le v hv_meas (le_iSup_of_le hv_norm le_rfl)
    rcases eq_top_or_lt_top U with hU_top | hU_lt
    · rw [hU_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC_pos).ne', top_le_iff]
      let uk : ℕ → Ω → ℝ := fun k ω ↦ if |u ω| ≤ (k : ℝ) then u ω else 0
      have huk_meas : ∀ k : ℕ, Measurable (uk k) := fun k ↦
        Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hu) measurable_const)
          hu measurable_const
      have huk_top : ∀ k : ℕ, eLpNorm (uk k) (ENNReal.ofReal p) μ < ∞ := by
        intro k
        refine (eLpNorm_le_of_ae_bound (huk_meas k).aestronglyMeasurable (C := (k : ℝ))
          (Eventually.of_forall fun ω ↦ ?_)).trans_lt ?_
        · dsimp only [uk, Real.norm_eq_abs]
          split_ifs with h
          · exact h
          · simp
        · exact ENNReal.mul_lt_top
            (ENNReal.rpow_lt_top_of_nonneg (by positivity) (measure_ne_top μ Set.univ))
            ENNReal.ofReal_lt_top
      have huk_mono_orlicz : ∀ k : ℕ, orliczPseudoNorm L μ (uk k) ≤ orliczPseudoNorm L μ u := by
        intro k
        rw [orliczPseudoNorm_def, orliczPseudoNorm_def]
        refine iSup₂_le fun v hv ↦ iSup_le fun hv_norm ↦ ?_
        have hv_meas : Measurable v := by rwa [← BorelSpace.measurable_eq (α := ℝ)] at hv
        let vk : Ω → ℝ := fun ω ↦ if |u ω| ≤ (k : ℝ) then v ω else 0
        have hvk_meas : Measurable vk :=
          Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hu) measurable_const)
            hv_meas measurable_const
        have hvk_norm : luxemburgPseudoNorm (extLegendre L) μ vk ≤ 1 := by
          refine le_trans ?_ hv_norm
          rw [luxemburgPseudoNorm_def, luxemburgPseudoNorm_def]
          refine iInf_mono fun c ↦ iInf_mono fun _ ↦ le_iInf fun hint ↦ ?_
          refine iInf_le_of_le ?_ le_rfl
          refine le_trans (lintegral_mono fun ω ↦ ?_) hint
          dsimp only [vk]
          split_ifs with h
          · exact le_rfl
          · rw [smul_zero, extLegendre_zero (by simp [L, Real.zero_rpow hp_pos.ne'])]
            exact bot_le
        have hint_eq : ∫⁻ ω, ENNReal.ofReal ⟪uk k ω, v ω⟫ ∂μ =
            ∫⁻ ω, ENNReal.ofReal ⟪u ω, vk ω⟫ ∂μ := by
          refine lintegral_congr fun ω ↦ ?_
          dsimp only [uk, vk]
          split_ifs <;> simp
        rw [hint_eq]
        exact le_iSup₂_of_le vk hvk_meas (le_iSup_of_le hvk_norm le_rfl)
      have huk_tendsto_top : Tendsto (fun k : ℕ ↦ eLpNorm (uk k) (ENNReal.ofReal p) μ)
          atTop (𝓝 ∞) := by
        have h_int_tendsto : Tendsto (fun k : ℕ ↦ ∫⁻ ω, ‖uk k ω‖ₑ ^ p ∂μ)
            atTop (𝓝 (∫⁻ ω, ‖u ω‖ₑ ^ p ∂μ)) := by
          refine lintegral_tendsto_of_tendsto_of_monotone
            (fun k ↦ ((huk_meas k).eNorm.pow_const p).aemeasurable)
            (Eventually.of_forall fun ω j k hjk ↦ ?_)
            (Eventually.of_forall fun ω ↦ ?_)
          · refine ENNReal.rpow_le_rpow ?_ hp_pos.le
            rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
            refine ENNReal.ofReal_le_ofReal ?_
            dsimp only [uk]
            split_ifs with hj hk
            · exact le_rfl
            · exfalso
              exact hk (hj.trans (Nat.cast_le.mpr hjk))
            · simp
            · exact le_rfl
          · obtain ⟨N, hN⟩ := exists_nat_ge |u ω|
            refine tendsto_atTop_of_eventually_const (i₀ := N) fun k hk ↦ ?_
            dsimp only [uk]
            rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h (hN.trans (Nat.cast_le.mpr hk))))]
        have h_int_top : ∫⁻ ω, ‖u ω‖ₑ ^ p ∂μ = ∞ := by
          by_contra hne
          have hlt : eLpNorm u (ENNReal.ofReal p) μ < ∞ := by
            rw [eLpNorm_eq_eLpNorm' hp_ne0 ENNReal.ofReal_ne_top hu.aestronglyMeasurable,
              eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp_pos.le]
            exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp_pos.le) hne
          exact hlt.ne hU_top
        rw [h_int_top] at h_int_tendsto
        have h_rpow : Tendsto (fun k : ℕ ↦ (∫⁻ ω, ‖uk k ω‖ₑ ^ p ∂μ) ^ (1 / p))
            atTop (𝓝 ∞) := by
          rw [ENNReal.tendsto_nhds_top_iff_nnreal]
          intro M
          filter_upwards [ENNReal.tendsto_nhds_top_iff_nnreal.mp h_int_tendsto (M ^ p)] with k hk
          rw [ENNReal.coe_rpow_of_nonneg _ hp_pos.le] at hk
          have h := ENNReal.rpow_lt_rpow hk (one_div_pos.mpr hp_pos)
          rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one] at h
        refine h_rpow.congr fun k ↦ ?_
        rw [eLpNorm_eq_eLpNorm' hp_ne0 ENNReal.ofReal_ne_top (huk_meas k).aestronglyMeasurable,
          eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp_pos.le]
      have h_prod_top : Tendsto
          (fun k : ℕ ↦ ENNReal.ofReal C * eLpNorm (uk k) (ENNReal.ofReal p) μ)
          atTop (𝓝 ∞) := by
        have hmul := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) huk_tendsto_top
          (Or.inr ENNReal.ofReal_ne_top)
        rwa [ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC_pos).ne'] at hmul
      exact eq_top_iff.mpr (le_of_tendsto' h_prod_top fun k ↦
        (h_finite (huk_meas k) (huk_top k)).trans (huk_mono_orlicz k))
    · exact h_finite hu hU_lt

end Example83

end Papers.arxiv_2512_00184
