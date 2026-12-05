module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher J. Lustri, Inês Aniceto,
   Panayotis G. Kevrekidis, "Borel-Padé exponential asymptotics for the discrete nonlinear
   Schrödinger model with next-to-nearest neighbour interactions", arXiv:2506.21120 (v1),
   https://arxiv.org/abs/2506.21120v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_21120.StabilityVariation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Far-Field Asymptotics of `variationV2`

This module formalizes the `z̃ → -∞` decay and the `z̃ → +∞` far-field asymptotic
`v₂(z̃) / e^{z̃ / β} → -1 / (4 √2 β)` from Section 5 of Lustri, Aniceto, and Kevrekidis
(`arXiv:2506.21120v1`).

## Main declarations

- `variationV2_tendsto_zero_atBot`, `variationV2_tendsto_asymptotic_atTop`: decay as `z̃ → -∞`
  and far-field asymptotic `-e^{z̃ / β} / (4 √2 β)` as `z̃ → +∞` (`\eqref{e:v1c}`, lines 631–638).

## Source correspondence

- `Main_ArXiv.tex`, Section 5 (`\eqref{e:v1c}`, lines 630–638).
-/

namespace Papers.arxiv_2506_21120

open Filter Topology MeasureTheory

public section

private lemma u2_mul_sech_bound {μ : ℝ} (hμ : -1 / 4 < μ) (s : ℝ) :
    |prefactorU2 μ s * Real.sech (s / beta μ)| ≤ 20 := by
  set u : ℝ := s / beta μ; have _hb := beta_pos hμ
  have hcosh2 : Real.cosh (2 * u) = 2 * (Real.cosh u) ^ 2 - 1 := by
    rw [two_mul, Real.cosh_add, ← sq, ← sq]; linarith [Real.cosh_sq_sub_sinh_sq u]
  have hsec_ch : Real.sech u * Real.cosh u = 1 :=
    (Real.sech_def u).symm ▸ inv_mul_cancel₀ (Real.cosh_pos u).ne'
  have hid : prefactorU2 μ s * Real.sech u =
      6 * (u * Real.sech u) * Real.sech u * Real.tanh u + 2 - 6 * (Real.sech u) ^ 2 := by
    rw [prefactorU2_def]; change Real.sech u * (6 * u * Real.tanh u + Real.cosh (2 * u) - 5) *
      Real.sech u = _; rw [hcosh2]; linear_combination 2 * (Real.sech u * Real.cosh u + 1) * hsec_ch
  have hu_sec : |u * Real.sech u| ≤ 2 := by
    rw [abs_mul, abs_of_pos (Real.sech_pos u)]
    exact (mul_le_mul_of_nonneg_left (sech_le_two_exp_neg_abs u) (abs_nonneg u)).trans
      (by nlinarith [abs_mul_exp_neg_abs_le_one u])
  have hs : |Real.sech u| ≤ 1 := by rw [abs_of_pos (Real.sech_pos u)]; exact Real.sech_le_one u
  have h1 : |6 * (u * Real.sech u) * Real.sech u * Real.tanh u| ≤ 12 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    exact (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hu_sec (by norm_num)) hs
      (abs_nonneg _) (by norm_num)) (abs_tanh_le_one u) (abs_nonneg _) (by norm_num)).trans_eq
      (by norm_num)
  have h3 : |6 * (Real.sech u) ^ 2| ≤ 6 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_pow, abs_of_pos (Real.sech_pos u)]
    nlinarith [Real.sech_pos u, Real.sech_le_one u]
  have ha : |6 * (u * Real.sech u) * Real.sech u * Real.tanh u + 2| ≤ 14 :=
    (abs_add_le _ 2).trans (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith)
  rw [hid]; exact (abs_sub _ _).trans (by linarith)

private lemma abs_integral_u2_mul_w1_le {μ : ℝ} (hμ : -1 / 4 < μ) (α a zt : ℝ) :
    |∫ s in a..zt, prefactorU2 μ s * ((s + α) * Real.sech (s / beta μ))| ≤
      40 * (1 + (|a| + |α|) ^ 2) * (zt ^ 2 + 1) := by
  have hbd : ∀ s ∈ Set.uIoc a zt,
      ‖prefactorU2 μ s * ((s + α) * Real.sech (s / beta μ))‖ ≤ 20 * (|a| + |zt| + |α|) := by
    intro s hs; have hm := Set.uIoc_subset_uIcc hs
    have hs_abs : |s| ≤ |a| + |zt| := abs_le.mpr
      ⟨(le_min (by linarith [neg_abs_le a, abs_nonneg zt])
        (by linarith [neg_abs_le zt, abs_nonneg a])).trans hm.1,
       hm.2.trans (max_le (by linarith [le_abs_self a, abs_nonneg zt])
        (by linarith [le_abs_self zt, abs_nonneg a]))⟩
    rw [Real.norm_eq_abs, show prefactorU2 μ s * ((s + α) * Real.sech (s / beta μ)) =
      (prefactorU2 μ s * Real.sech (s / beta μ)) * (s + α) by ring, abs_mul]
    exact mul_le_mul (u2_mul_sech_bound hμ s) ((abs_add_le s α).trans (by linarith))
      (abs_nonneg _) (by norm_num)
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd; rw [Real.norm_eq_abs] at hint
  have hsq : (|zt| + (|a| + |α|)) ^ 2 ≤ 2 * (zt ^ 2 + (|a| + |α|) ^ 2) := by
    rw [← sq_abs zt]; nlinarith [sq_nonneg (|zt| - (|a| + |α|))]
  have hprod : (|a| + |zt| + |α|) * |zt - a| ≤ (|zt| + (|a| + |α|)) ^ 2 := by
    rw [sq]; exact mul_le_mul (by linarith) ((abs_sub zt a).trans (by linarith [abs_nonneg α]))
      (abs_nonneg _) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left (hprod.trans hsq) (by norm_num : (0 : ℝ) ≤ 20),
    sq_nonneg (zt * (|a| + |α|))]

private lemma tendsto_exp_neg_atTop : Tendsto (fun u : ℝ ↦ Real.exp (-u)) atTop (nhds 0) := by
  simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0

private lemma poly_exp_tendsto_zero (a b : ℝ) :
    Tendsto (fun u : ℝ ↦ (a * u ^ 2 + b) * Real.exp (-u)) atTop (nhds 0) := by
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).const_mul a).add
    (tendsto_exp_neg_atTop.const_mul b)
  rw [mul_zero, mul_zero, add_zero] at h; exact h.congr fun u ↦ by ring

private lemma abs_prefactorU1_le (μ zt : ℝ) : |prefactorU1 μ zt| ≤ Real.exp (-|zt / beta μ|) := by
  rw [prefactorU1_def, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    abs_of_pos (Real.sech_pos _)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (abs_tanh_le_one _) (by norm_num))
    (sech_le_two_exp_neg_abs _) (Real.sech_pos _).le (by norm_num)).trans_eq (by ring)

private lemma exp_mul_abs_variationAntideriv_le (c : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    Real.exp v * |variationAntideriv c (-v) + 1 / 2| ≤
      2 * (v * Real.exp (-v)) + (1 + 2 * |c|) * Real.exp (-v) := by
  have hsec := (sech_le_two_exp_neg_abs v).trans_eq (by rw [abs_of_nonneg hv])
  have hexp_2v : Real.exp (-v) * Real.exp (-v) = Real.exp (-2 * v) := by
    rw [← Real.exp_add]; congr 1; ring
  have h1_tanh : |Real.tanh (-v) + 1| ≤ 2 * Real.exp (-2 * v) := by
    have hid : 1 - Real.tanh v = Real.exp (-v) * Real.sech v := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.sech_def, Real.cosh_eq, Real.sinh_eq]
      have hpos : (Real.exp v + Real.exp (-v)) / 2 ≠ 0 := by positivity
      field_simp; ring
    rw [Real.tanh_neg, show -Real.tanh v + 1 = 1 - Real.tanh v by ring, hid, abs_mul,
      abs_of_pos (Real.exp_pos _), abs_of_pos (Real.sech_pos _)]
    exact (mul_le_mul_of_nonneg_left hsec (Real.exp_pos _).le).trans_eq (by rw [← hexp_2v]; ring)
  have hsec_sq : (Real.sech (-v)) ^ 2 ≤ 4 * Real.exp (-2 * v) := by
    rw [Real.sech_neg]; exact (pow_le_pow_left₀ (Real.sech_pos _).le hsec 2).trans_eq
      (by rw [mul_pow, sq (Real.exp (-v)), hexp_2v]; norm_num)
  have ha : |(1 / 2 : ℝ) * (v * Real.sech (-v) ^ 2)| ≤ 2 * v * Real.exp (-2 * v) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      abs_of_nonneg (mul_nonneg hv (sq_nonneg _))]; nlinarith [mul_le_mul_of_nonneg_left hsec_sq hv]
  have hb' : |(1 / 2 : ℝ) * (Real.tanh (-v) + 1)| ≤ Real.exp (-2 * v) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
  have hc' : |(c / 2) * Real.sech (-v) ^ 2| ≤ 2 * |c| * Real.exp (-2 * v) := by
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_nonneg (sq_nonneg (Real.sech (-v)))]
    exact (mul_le_mul_of_nonneg_left hsec_sq (by positivity)).trans_eq (by ring)
  have hvar : |variationAntideriv c (-v) + 1 / 2| ≤ (2 * v + 1 + 2 * |c|) * Real.exp (-2 * v) := by
    rw [variationAntideriv_def, show -(1 / 2 : ℝ) * -v * Real.sech (-v) ^ 2 + 1 / 2 * Real.tanh (-v)
      - c / 2 * Real.sech (-v) ^ 2 + 1 / 2 = (1 / 2) * (v * Real.sech (-v) ^ 2) +
      (1 / 2) * (Real.tanh (-v) + 1) - (c / 2) * Real.sech (-v) ^ 2 by ring]
    exact ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add ha hb')) hc')).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_left hvar (Real.exp_pos v).le).trans_eq (by
    rw [← mul_assoc, mul_comm (Real.exp v), mul_assoc, show Real.exp v * Real.exp (-2 * v) =
      Real.exp (-v) by rw [← Real.exp_add]; congr 1; ring]; ring)

/-- Variation-of-parameters solution `v₂(z̃)` decays to `0` as `z̃ → -∞` (line 631). -/
theorem variationV2_tendsto_zero_atBot {μ : ℝ} (hμ : -1 / 4 < μ) (α a : ℝ) :
    Tendsto (variationV2 μ α a) atBot (nhds 0) := by
  have hb := beta_pos hμ; let C : ℝ := 1 / (2 * Real.sqrt 2 * (beta μ) ^ 3)
  let M : ℝ := 40 * (1 + (|a| + |α|) ^ 2)
  let f1 : ℝ → ℝ := fun s ↦ prefactorU1 μ s * ((s + α) * Real.sech (s / beta μ))
  let f2 : ℝ → ℝ := fun s ↦ prefactorU2 μ s * ((s + α) * Real.sech (s / beta μ))
  have ht1 : Tendsto (fun zt : ℝ ↦ C * prefactorU1 μ zt * ∫ s in a..zt, f2 s) atBot (nhds 0) := by
    have hlim := ((poly_exp_tendsto_zero ((beta μ) ^ 2) 1).comp
      (Filter.tendsto_neg_atBot_atTop.atTop_div_const hb)).const_mul (|C| * M)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by simpa [mul_zero] using hlim))
    filter_upwards [eventually_le_atBot (0 : ℝ)] with zt hzt
    have hU1 : |prefactorU1 μ zt| ≤ Real.exp (-(-zt / beta μ)) := (abs_prefactorU1_le μ zt).trans_eq
      (by rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg hzt hb.le), neg_neg,
        show zt / beta μ = -(-zt / beta μ) by ring])
    have hz_eq : zt ^ 2 + 1 = (beta μ) ^ 2 * (-zt / beta μ) ^ 2 + 1 := by field_simp [hb.ne']
    have hI2 : |∫ s in a..zt, f2 s| ≤ M * ((beta μ) ^ 2 * (-zt / beta μ) ^ 2 + 1) := by
      simpa [M, hz_eq] using abs_integral_u2_mul_w1_le hμ α a zt
    rw [Real.norm_eq_abs, abs_mul, abs_mul]; exact (mul_le_mul
      (mul_le_mul_of_nonneg_left hU1 (abs_nonneg C)) hI2 (abs_nonneg _) (by positivity)).trans_eq
      (by ring)
  have ht2 :
      Tendsto (fun zt : ℝ ↦ C * prefactorU2 μ zt * ∫ s in Set.Iic zt, f1 s) atBot (nhds 0) := by
    have hU2_lim : Tendsto (fun zt : ℝ ↦ prefactorU2 μ zt / Real.exp (-zt / beta μ)) atBot
        (nhds 1) := ((prefactorU2_tendsto_asymptotic_atTop hμ).comp
      Filter.tendsto_neg_atBot_atTop).congr fun zt ↦ by
        dsimp only [Function.comp_apply]
        rw [show prefactorU2 μ (-zt) = prefactorU2 μ zt by
          simp only [prefactorU2_def, neg_div, mul_neg, Real.sech_neg, Real.tanh_neg,
            Real.cosh_neg]; ring, neg_div]
    let K := C * ((beta μ) ^ 2 / 2)
    have htail : Tendsto (fun v : ℝ ↦ 2 * (v * Real.exp (-v)) +
        (1 + 2 * |α / beta μ|) * Real.exp (-v)) atTop (nhds 0) := by
      simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul 2).add
        (tendsto_exp_neg_atTop.const_mul (1 + 2 * |α / beta μ|))
    have hlim := (hU2_lim.abs.const_mul |K|).mul
      (htail.comp (Filter.tendsto_neg_atBot_atTop.atTop_div_const hb))
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by simpa [abs_one] using hlim))
    filter_upwards [eventually_le_atBot (0 : ℝ)] with zt hzt; set v : ℝ := -zt / beta μ
    have hI1 : ∫ s in Set.Iic zt, f1 s =
        ((beta μ) ^ 2 / 2) * (variationAntideriv (α / beta μ) (-v) + 1 / 2) := by
      simpa [v, f1, neg_div] using integral_Iic_u1_mul_w1 hμ α zt
    rw [hI1, show C * prefactorU2 μ zt * (((beta μ) ^ 2 / 2) *
        (variationAntideriv (α / beta μ) (-v) + 1 / 2)) = K * (prefactorU2 μ zt / Real.exp v) *
        (Real.exp v * (variationAntideriv (α / beta μ) (-v) + 1 / 2)) by
      have hexp0 := Real.exp_ne_zero v; dsimp [K]; field_simp]
    simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos v)]
    simpa [v, neg_div, K, abs_mul, mul_assoc] using mul_le_mul_of_nonneg_left
      (exp_mul_abs_variationAntideriv_le (α / beta μ) (div_nonneg (neg_nonneg.mpr hzt) hb.le))
      (mul_nonneg (abs_nonneg K) (abs_nonneg _))
  rw [← sub_zero (0 : ℝ)]
  exact (ht1.sub ht2).congr fun zt ↦ by simp only [variationV2_def, C, f1, f2]

/-- Far-field asymptotic `v₂(z̃) / e^{z̃ / β} → -1 / (4 √2 β)` as `z̃ → +∞` (lines 634, 638). -/
theorem variationV2_tendsto_asymptotic_atTop {μ : ℝ} (hμ : -1 / 4 < μ) (α a : ℝ) :
    Tendsto (fun zt : ℝ ↦ variationV2 μ α a zt / Real.exp (zt / beta μ))
      atTop (nhds (-1 / (4 * Real.sqrt 2 * beta μ))) := by
  have hb := beta_pos hμ; let C : ℝ := 1 / (2 * Real.sqrt 2 * (beta μ) ^ 3)
  let M : ℝ := 40 * (1 + (|a| + |α|) ^ 2)
  let f1 : ℝ → ℝ := fun s ↦ prefactorU1 μ s * ((s + α) * Real.sech (s / beta μ))
  let f2 : ℝ → ℝ := fun s ↦ prefactorU2 μ s * ((s + α) * Real.sech (s / beta μ))
  have ht1 : Tendsto (fun zt : ℝ ↦
      C * (prefactorU1 μ zt / Real.exp (zt / beta μ)) * ∫ s in a..zt, f2 s) atTop (nhds 0) := by
    have hlim := ((poly_exp_tendsto_zero ((beta μ) ^ 2 / 4) 1).comp
      ((tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_div_const hb)).const_mul
      (|C| * M)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by simpa [mul_zero] using hlim))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with zt hzt
    have hU1_bd : |prefactorU1 μ zt / Real.exp (zt / beta μ)| ≤ Real.exp (-(2 * zt / beta μ)) := by
      rw [abs_div, abs_of_pos (Real.exp_pos _)]
      refine (div_le_div_of_nonneg_right ((abs_prefactorU1_le μ zt).trans_eq
        (by rw [abs_of_nonneg (div_nonneg hzt hb.le)])) (Real.exp_pos _).le).trans_eq ?_
      rw [show -(2 * zt / beta μ) = -(zt / beta μ) + -(zt / beta μ) by ring, Real.exp_add,
        Real.exp_neg]; have hexp0 := Real.exp_ne_zero (zt / beta μ); field_simp
    have hz_eq : zt ^ 2 + 1 = (beta μ) ^ 2 / 4 * (2 * zt / beta μ) ^ 2 + 1 := by
      field_simp [hb.ne']; ring
    have hI2 : |∫ s in a..zt, f2 s| ≤ M * ((beta μ) ^ 2 / 4 * (2 * zt / beta μ) ^ 2 + 1) := by
      simpa [M, hz_eq] using abs_integral_u2_mul_w1_le hμ α a zt
    rw [Real.norm_eq_abs, abs_mul, abs_mul]; exact (mul_le_mul
      (mul_le_mul_of_nonneg_left hU1_bd (abs_nonneg C)) hI2 (abs_nonneg _) (by positivity)).trans_eq
      (by ring)
  have ht2 : Tendsto (fun zt : ℝ ↦ C * (prefactorU2 μ zt / Real.exp (zt / beta μ)) *
      ∫ s in Set.Iic zt, f1 s) atTop (nhds (1 / (4 * Real.sqrt 2 * beta μ))) := by
    have hI1_lim : Tendsto (fun zt : ℝ ↦ ∫ s in Set.Iic zt, f1 s) atTop
        (nhds ((beta μ) ^ 2 / 2)) := by
      have ht := (((variationAntideriv_tendsto_atTop (α / beta μ)).comp
        (tendsto_id.atTop_div_const hb)).add_const (1 / 2 : ℝ)).const_mul ((beta μ) ^ 2 / 2)
      rw [show ((beta μ) ^ 2 / 2) * (1 / 2 + 1 / 2) = (beta μ) ^ 2 / 2 by ring] at ht
      exact ht.congr fun zt ↦ (integral_Iic_u1_mul_w1 hμ α zt).symm
    have hprod := ((prefactorU2_tendsto_asymptotic_atTop hμ).const_mul C).mul hI1_lim
    rwa [show C * 1 * ((beta μ) ^ 2 / 2) = 1 / (4 * Real.sqrt 2 * beta μ) by
      have hb0 := hb.ne'; dsimp [C]; field_simp; ring] at hprod
  refine ((ht1.sub ht2).congr fun zt ↦ ?_).trans_eq (by ring)
  simp only [variationV2_def, C, f1, f2]; ring

end

end Papers.arxiv_2506_21120
