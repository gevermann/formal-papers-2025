module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Victory Idowu,
"On tail dependence parameters for non-continuous and autocorrelated margins",
arXiv:2502.01271 (v1), https://arxiv.org/abs/2502.01271.
Original paper copyright (c) 2025 Victory Idowu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv-2502.01271/README.md.
-/

public import PaperLib.Probability.Copula.GeneralSklar
public import Papers.arxiv_2502_01271.Preliminaries

/-!
# Counterexamples to Statement Discrepancies in Generalized Tail Dependence

This module formalizes counterexamples on canonical copula and probability-measure carriers for
three statement discrepancies documented in Victory Idowu, *On tail dependence parameters for
non-continuous and autocorrelated margins* (`arXiv:2502.01271v1`), covering cross-coordinate
endpoint inequalities in bivariate copula two-increasingness and volume, unconditional
well-definedness of generalized autocorrelation tail dependence (both non-existence of the `t → 1⁻`
limit on continuous margins and Sklar non-uniqueness on discontinuous margins), and asymptotic
divergence of the literal rescaled survival-volume bracket.

## Main declarations

* `Papers.«arxiv-2502.01271».indep_literal_two_increasing_neg`,
  `Papers.«arxiv-2502.01271».exists_literal_two_increasing_neg_of_diag_lt`,
  `Papers.«arxiv-2502.01271».exists_literal_two_increasing_neg_of_ne_frechetUpper`:
  negativity of the planar increment under `u₁ ≤ v₁` and `u₂ ≤ v₂` for `Copula.indep` and for every
  bivariate copula other than `Copula.frechetUpper`.
* `Papers.«arxiv-2502.01271».oscAux`, `Papers.«arxiv-2502.01271».oscCopulaDiag`,
  `Papers.«arxiv-2502.01271».isCopulaDiagonal_oscCopulaDiag`, `Papers.«arxiv-2502.01271».oscCopula`,
  `Papers.«arxiv-2502.01271».isSymmetric_oscCopula`,
  `Papers.«arxiv-2502.01271».tendsto_rectVol_div_iff_hasUpperTailDep`,
  `Papers.«arxiv-2502.01271».not_exists_tendsto_upperVol_oscCopula`,
  `Papers.«arxiv-2502.01271».not_exists_hasUpperTailDep_oscCopula`:
  oscillating copula diagonal, symmetric Fredricks–Nelsen realization, and non-existence of the
  upper-tail volume limit as `t → 1⁻`.
* `Papers.«arxiv-2502.01271».oscAutoSeq`,
  `Papers.«arxiv-2502.01271».oscAutoSeq_not_exists_upperVol_limit`,
  `Papers.«arxiv-2502.01271».exists_identDistrib_continuous_not_exists_upperVol_limit`,
  `Papers.«arxiv-2502.01271».exists_identDistrib_noncontinuous_two_sklarCopulas_ne_upperTailDep`:
  identically distributed sequence counterexamples for continuous atomless marginals (limit
  non-existence) and non-continuous discrete marginals (dependence on the choice of Sklar copula).
* `Papers.«arxiv-2502.01271».literalThm32Bracket`,
  `Papers.«arxiv-2502.01271».literalThm32Bracket_eq_mul_copula`,
  `Papers.«arxiv-2502.01271».tendsto_literalThm32Bracket_atTop`,
  `Papers.«arxiv-2502.01271».not_exists_tendsto_literalThm32Bracket_nhds`:
  exact algebraic reduction `x * C(1 - z / x, 1 - w / x)` and divergence to `+∞` as `x → ∞`.

## Source correspondence

* Section 2 (`\label{sec:c1b-copulatheory-taildependence}`), Definition 1 (`main.tex:72-81`) and
  Definition 2 (`main.tex:84-89`) of `arXiv:2502.01271v1`: `indep_literal_two_increasing_neg`,
  `exists_literal_two_increasing_neg_of_diag_lt`, and
  `exists_literal_two_increasing_neg_of_ne_frechetUpper`.
* Section 3 (`\label{sec:c1b-generalizedtail}`), Definition 6 (`main.tex:201-206`) and Lemma 3.2
  (`\label{lemma:c1b-autocorr}`, `main.tex:208-213`) of `arXiv:2502.01271v1`: `oscAux`,
  `oscCopulaDiag`, `isCopulaDiagonal_oscCopulaDiag`, `oscCopula`, `isSymmetric_oscCopula`,
  `tendsto_rectVol_div_iff_hasUpperTailDep`, `not_exists_tendsto_upperVol_oscCopula`,
  `not_exists_hasUpperTailDep_oscCopula`, `oscAutoSeq`,
  `oscAutoSeq_not_exists_upperVol_limit`,
  `exists_identDistrib_continuous_not_exists_upperVol_limit`, and
  `exists_identDistrib_noncontinuous_two_sklarCopulas_ne_upperTailDep`.
* Section 3 (`\label{sec:c1b-generalizedtail}`), Theorem 3.2 and Equations (7) and (9)
  (`\label{eq:c1b-prob1}`, `main.tex:215-239`) of `arXiv:2502.01271v1`: `literalThm32Bracket`,
  `literalThm32Bracket_eq_mul_copula`, `tendsto_literalThm32Bracket_atTop`, and
  `not_exists_tendsto_literalThm32Bracket_nhds`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Papers.arxiv_2502_01271

namespace Papers.arxiv_2502_01271

/-! ### 1. Cross-Coordinate Endpoint Inequalities in Copula Two-Increasingness -/

section LiteralTwoIncreasing

/-- The independence copula `Copula.indep` is symmetric, yet at the cross-ordered quadruple
`u₁ = 1 / 2`, `u₂ = 0`, `v₁ = 1 / 2`, `v₂ = 1` satisfying `u₁ ≤ v₁` and `u₂ ≤ v₂`, its planar
increment `C(u₂, v₂) - C(u₂, v₁) - C(u₁, v₂) + C(u₁, v₁)` equals `-1 / 4 < 0`. -/
theorem indep_literal_two_increasing_neg :
    Copula.indep.IsSymmetric ∧
      ∃ u₁ u₂ v₁ v₂ : unitInterval, u₁ ≤ v₁ ∧ u₂ ≤ v₂ ∧
        Copula.indep u₂ v₂ - Copula.indep u₂ v₁ - Copula.indep u₁ v₂ + Copula.indep u₁ v₁ =
          -(1 / 4 : ℝ) ∧
        Copula.indep u₂ v₂ - Copula.indep u₂ v₁ - Copula.indep u₁ v₂ + Copula.indep u₁ v₁ < 0 := by
  refine ⟨Copula.isSymmetric_indep, ⟨1 / 2, by norm_num, by norm_num⟩, 0,
    ⟨1 / 2, by norm_num, by norm_num⟩, 1, le_rfl, zero_le_one, ?_, ?_⟩ <;>
  · simp only [Copula.indep_apply, Icc.coe_zero, Icc.coe_one]; norm_num

/-- For every bivariate copula `C` (symmetric or not) and every point `w ∈ [0, 1]` where the
diagonal lies strictly below the identity (`C(w, w) < w`), setting `u₁ = w`, `u₂ = 0`, `v₁ = w`,
and `v₂ = 1` satisfies `u₁ ≤ v₁` and `u₂ ≤ v₂` while
`C(u₂, v₂) - C(u₂, v₁) - C(u₁, v₂) + C(u₁, v₁) < 0`. -/
theorem exists_literal_two_increasing_neg_of_diag_lt (C : Copula) {w : unitInterval}
    (hw : C w w < w) :
    ∃ u₁ u₂ v₁ v₂ : unitInterval, u₁ ≤ v₁ ∧ u₂ ≤ v₂ ∧
      C u₂ v₂ - C u₂ v₁ - C u₁ v₂ + C u₁ v₁ < 0 := by
  refine ⟨w, 0, w, 1, le_rfl, zero_le_one, ?_⟩
  rw [C.zero_left, C.zero_left, C.one_right]; linarith

/-- Every bivariate copula `C` distinct from `Copula.frechetUpper` admits `u₁, u₂, v₁, v₂ ∈ [0, 1]`
satisfying `u₁ ≤ v₁` and `u₂ ≤ v₂` such that `C(u₂, v₂) - C(u₂, v₁) - C(u₁, v₂) + C(u₁, v₁) < 0`. -/
theorem exists_literal_two_increasing_neg_of_ne_frechetUpper {C : Copula}
    (hC : C ≠ Copula.frechetUpper) :
    ∃ u₁ u₂ v₁ v₂ : unitInterval, u₁ ≤ v₁ ∧ u₂ ≤ v₂ ∧
      C u₂ v₂ - C u₂ v₁ - C u₁ v₂ + C u₁ v₁ < 0 := by
  have hdiag : ∃ w : unitInterval, C w w < w := by
    by_contra hnot; push Not at hnot; apply hC; ext u v
    rw [Copula.frechetUpper_apply]
    refine le_antisymm (C.le_frechetUpper u v) ?_
    rcases le_total u v with huv | hvu
    · calc min (u : ℝ) v = u := min_eq_left huv
        _ ≤ C u u := hnot u
        _ ≤ C u v := C.mono_right u huv
    · calc min (u : ℝ) v = v := min_eq_right hvu
        _ ≤ C v v := hnot v
        _ ≤ C u v := C.mono_left hvu v
  obtain ⟨w, hw⟩ := hdiag
  exact exists_literal_two_increasing_neg_of_diag_lt C hw

end LiteralTwoIncreasing

/-! ### 2. Generalized Autocorrelation Tail Dependence Counterexamples -/

section OscillatingCopulaAndAutocorrelation

/-- Auxiliary piecewise-smooth log-sinusoidal profile
`oscAux(s) = min(1, s * (5 / 4 + (1 / 4) * sin(log s)))` for `s > 0` and `0` for `s ≤ 0`. -/
def oscAux (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else min 1 (s * (5 / 4 + (1 / 4) * Real.sin (Real.log s)))

/-- Definitional unfolding of `ProbabilityTheory.oscAux`. -/
theorem oscAux_def (s : ℝ) :
    oscAux s = if s ≤ 0 then 0 else min 1 (s * (5 / 4 + (1 / 4) * Real.sin (Real.log s))) := (rfl)

/-- Oscillating copula diagonal `oscCopulaDiag(u) = 1 - oscAux(1 - u)` on `unitInterval`. -/
def oscCopulaDiag (u : unitInterval) : ℝ := 1 - oscAux (1 - (u : ℝ))

/-- Definitional unfolding of `ProbabilityTheory.oscCopulaDiag`. -/
theorem oscCopulaDiag_def (u : unitInterval) :
    oscCopulaDiag u = 1 - oscAux (1 - (u : ℝ)) := (rfl)

private def oscRaw (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else s * (5 / 4 + (1 / 4) * Real.sin (Real.log s))

private lemma oscAux_eq_min_oscRaw (s : ℝ) : oscAux s = min 1 (oscRaw s) := by
  rw [oscAux_def]; dsimp only [oscRaw]; split_ifs <;> [norm_num; rfl]

private lemma self_le_oscRaw {s : ℝ} (hs : 0 ≤ s) : s ≤ oscRaw s := by
  dsimp only [oscRaw]; split_ifs with hle
  · linarith
  · push Not at hle; nlinarith [Real.neg_one_le_sin (Real.log s)]

private lemma oscRaw_le_three_halves {s : ℝ} (hs : 0 ≤ s) : oscRaw s ≤ (3 / 2) * s := by
  dsimp only [oscRaw]; split_ifs with hle
  · linarith
  · push Not at hle; nlinarith [Real.sin_le_one (Real.log s)]

private lemma continuousOn_oscRaw : ContinuousOn oscRaw (Set.Ici 0) := by
  intro x (hx : 0 ≤ x)
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [ContinuousWithinAt, show oscRaw 0 = 0 by simp [oscRaw]]
    refine squeeze_zero' (g := fun y : ℝ ↦ (3 / 2) * y) ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with y (hy : 0 ≤ y) using hy.trans (self_le_oscRaw hy)
    · filter_upwards [self_mem_nhdsWithin] with y (hy : 0 ≤ y) using oscRaw_le_three_halves hy
    · simpa using (((by fun_prop : Continuous fun y : ℝ ↦ (3 / 2) * y)).tendsto 0).mono_left
        nhdsWithin_le_nhds
  · let f : ℝ → ℝ := fun y ↦ y * (5 / 4 + (1 / 4) * Real.sin (Real.log y))
    have hf_cont : ContinuousAt f x :=
      continuousAt_id.mul (continuousAt_const.add (continuousAt_const.mul
        (Real.continuous_sin.continuousAt.comp (Real.continuousAt_log hx_pos.ne'))))
    have hfeq : f =ᶠ[𝓝 x] oscRaw := by
      filter_upwards [Ioi_mem_nhds hx_pos] with y (hy : 0 < y); simp [oscRaw, not_le.mpr hy, f]
    exact (hf_cont.congr hfeq).continuousWithinAt

private lemma hasDerivAt_oscRaw {s : ℝ} (hs : 0 < s) :
    HasDerivAt oscRaw
      (5 / 4 + (1 / 4) * Real.sin (Real.log s) + (1 / 4) * Real.cos (Real.log s)) s := by
  let f : ℝ → ℝ := fun y ↦ y * (5 / 4 + (1 / 4) * Real.sin (Real.log y))
  have hsin : HasDerivAt (fun y ↦ Real.sin (Real.log y)) (Real.cos (Real.log s) * s⁻¹) s :=
    (Real.hasDerivAt_sin (Real.log s)).comp s (Real.hasDerivAt_log hs.ne')
  have hinner : HasDerivAt (fun y ↦ 5 / 4 + (1 / 4) * Real.sin (Real.log y))
      ((1 / 4) * (Real.cos (Real.log s) * s⁻¹)) s := (hsin.const_mul (1 / 4)).const_add (5 / 4)
  have hmul : HasDerivAt f
      (5 / 4 + (1 / 4) * Real.sin (Real.log s) + (1 / 4) * Real.cos (Real.log s)) s := by
    convert (hasDerivAt_id' s).mul hinner using 1; field_simp [hs.ne']
  have hfeq : oscRaw =ᶠ[𝓝 s] f := by
    filter_upwards [Ioi_mem_nhds hs] with y (hy : 0 < y); simp [oscRaw, not_le.mpr hy, f]
  exact hmul.congr_of_eventuallyEq hfeq

private lemma oscRaw_sub_bounds_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    0 ≤ oscRaw b - oscRaw a ∧ oscRaw b - oscRaw a ≤ 2 * (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · let f' : ℝ → ℝ :=
      fun x ↦ 5 / 4 + (1 / 4) * Real.sin (Real.log x) + (1 / 4) * Real.cos (Real.log x)
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope oscRaw f' hlt
      (continuousOn_oscRaw.mono fun x hx ↦ ha.trans hx.1)
      (fun x hx ↦ hasDerivAt_oscRaw (ha.trans_lt hx.1))
    have hba : 0 < b - a := sub_pos.mpr hlt
    have hd0 : 0 ≤ f' c := by
      dsimp only [f']; linarith [Real.neg_one_le_sin (Real.log c), Real.neg_one_le_cos (Real.log c)]
    have hd2 : f' c ≤ 2 := by
      dsimp only [f']; linarith [Real.sin_le_one (Real.log c), Real.cos_le_one (Real.log c)]
    rw [((eq_div_iff hba.ne').mp hc).symm]
    exact ⟨mul_nonneg hd0 hba.le, mul_le_mul_of_nonneg_right hd2 hba.le⟩

private lemma oscRaw_sub_bounds {a b : ℝ} (hab : a ≤ b) :
    0 ≤ oscRaw b - oscRaw a ∧ oscRaw b - oscRaw a ≤ 2 * (b - a) := by
  rcases le_or_gt b 0 with hb0 | hb_pos
  · simp only [oscRaw, hb0, hab.trans hb0, ↓reduceIte, sub_self]; exact ⟨le_rfl, by linarith⟩
  · rcases le_or_gt a 0 with ha0 | ha_pos
    · obtain ⟨h0, h2⟩ := oscRaw_sub_bounds_of_nonneg le_rfl hb_pos.le
      simp only [oscRaw, le_rfl, ↓reduceIte, sub_zero] at h0 h2
      simp only [oscRaw, ha0, ↓reduceIte, sub_zero]
      exact ⟨h0, h2.trans (by linarith)⟩
    · exact oscRaw_sub_bounds_of_nonneg ha_pos.le hab

private lemma monotone_oscAux : Monotone oscAux := fun a b hab ↦ by
  rw [oscAux_eq_min_oscRaw, oscAux_eq_min_oscRaw]
  exact min_le_min_left 1 (sub_nonneg.mp (oscRaw_sub_bounds hab).1)

private lemma oscAux_sub_le {a b : ℝ} (hab : a ≤ b) : oscAux b - oscAux a ≤ 2 * (b - a) := by
  rw [oscAux_eq_min_oscRaw, oscAux_eq_min_oscRaw]
  obtain ⟨hmono, hlip⟩ := oscRaw_sub_bounds hab
  rcases le_total 1 (oscRaw a) with h1a | ha1
  · rw [min_eq_left h1a, min_eq_left (h1a.trans (sub_nonneg.mp hmono))]; linarith
  · rw [min_eq_right ha1]; exact (sub_le_sub_right (min_le_right 1 (oscRaw b)) _).trans hlip

/-- The oscillating diagonal `oscCopulaDiag` satisfies all five axioms of a copula diagonal. -/
theorem isCopulaDiagonal_oscCopulaDiag : IsCopulaDiagonal oscCopulaDiag := by
  rw [isCopulaDiagonal_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [oscCopulaDiag_def, Icc.coe_zero, sub_zero, oscAux_def]
    simp only [show ¬ (1 : ℝ) ≤ 0 by norm_num, ↓reduceIte, Real.log_one, Real.sin_zero, mul_zero,
      add_zero, one_mul]
    norm_num
  · rw [oscCopulaDiag_def, Icc.coe_one, sub_self, oscAux_def]; simp
  · intro u; rw [oscCopulaDiag_def]
    have hle : 1 - (u : ℝ) ≤ oscAux (1 - (u : ℝ)) := by
      rw [oscAux_eq_min_oscRaw]
      exact le_min (sub_le_self 1 (unitInterval.nonneg u))
        (self_le_oscRaw (unitInterval.one_sub_nonneg u))
    linarith
  · intro u₁ u₂ hu; rw [oscCopulaDiag_def, oscCopulaDiag_def]
    linarith [monotone_oscAux (sub_le_sub_left (Subtype.coe_le_coe.mpr hu) 1)]
  · intro u₁ u₂ hu; rw [oscCopulaDiag_def, oscCopulaDiag_def]
    linarith [oscAux_sub_le (sub_le_sub_left (Subtype.coe_le_coe.mpr hu) 1)]

/-- Symmetric Fredricks–Nelsen copula reconstructed from `oscCopulaDiag`. -/
def oscCopula : Copula := Copula.fredricksNelsen oscCopulaDiag isCopulaDiagonal_oscCopulaDiag

/-- Definitional unfolding of `ProbabilityTheory.oscCopula`. -/
theorem oscCopula_def :
    oscCopula = Copula.fredricksNelsen oscCopulaDiag isCopulaDiagonal_oscCopulaDiag := (rfl)

/-- The Fredricks–Nelsen copula `oscCopula` is symmetric under coordinate transposition. -/
theorem isSymmetric_oscCopula : oscCopula.IsSymmetric :=
  Copula.isSymmetric_iff_swap_eq.mpr
    (oscCopula_def ▸ Copula.swap_fredricksNelsen oscCopulaDiag isCopulaDiagonal_oscCopulaDiag)

/-- For every bivariate copula `C` and real number `c`, left-sided convergence of the upper-right
rectangle-volume quotient `V_C([t, 1] × [t, 1]) / (1 - t)` to `c` as `t → 1⁻` is equivalent to
`C.HasUpperTailDep c`. -/
theorem tendsto_rectVol_div_iff_hasUpperTailDep (C : Copula) (c : ℝ) :
    Tendsto
      (fun t : ℝ ↦
        C.rectVol (Set.projIcc 0 1 zero_le_one t) 1 (Set.projIcc 0 1 zero_le_one t) 1 / (1 - t))
      (𝓝[<] 1) (𝓝 c) ↔ C.HasUpperTailDep c := by
  rw [Copula.hasUpperTailDep_iff_nhdsLT]
  refine tendsto_congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  rw [Set.projIcc_of_mem zero_le_one ⟨ht.1.le, ht.2.le⟩, Copula.rectVol_one_right_one_left,
    C.upperTailQuotient_of_mem_Ioo ht]
  congr 1; ring

private lemma oscCopula_upperVol_at_exp {E : ℝ} (hE : 1 ≤ E) :
    let t := 1 - Real.exp (-E)
    oscCopula.rectVol (Set.projIcc 0 1 zero_le_one t) 1 (Set.projIcc 0 1 zero_le_one t) 1 /
        (1 - t) = 3 / 4 - (1 / 4) * Real.sin (-E) := by
  intro t
  have hexp_pos : 0 < Real.exp (-E) := Real.exp_pos _
  have hexp_le : Real.exp (-E) ≤ 1 / 2 := by
    have h2 : (2 : ℝ) ≤ Real.exp E :=
      (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1).trans
        (Real.exp_le_exp.mpr hE)
    rw [Real.exp_neg, inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h2
  have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
  have h1mt : 1 - t = Real.exp (-E) := by dsimp [t]; ring
  have hdiag : oscCopula ⟨t, ht_mem⟩ ⟨t, ht_mem⟩ = oscCopulaDiag ⟨t, ht_mem⟩ := by
    rw [oscCopula_def, ← Copula.diagSection_apply, Copula.diagSection_fredricksNelsen]
  have hraw_le : oscRaw (Real.exp (-E)) ≤ 1 :=
    (oscRaw_le_three_halves hexp_pos.le).trans (by linarith)
  have haux : oscAux (Real.exp (-E)) = Real.exp (-E) * (5 / 4 + (1 / 4) * Real.sin (-E)) := by
    rw [oscAux_eq_min_oscRaw, min_eq_right hraw_le]
    simp [oscRaw, not_le.mpr hexp_pos, Real.log_exp]
  rw [Set.projIcc_of_mem zero_le_one ht_mem, Copula.rectVol_one_right_one_left, hdiag,
    oscCopulaDiag_def]
  change (1 - t - t + (1 - oscAux (1 - t))) / (1 - t) = 3 / 4 - (1 / 4) * Real.sin (-E)
  have hnum : 1 - t - t + (1 - oscAux (1 - t)) = 2 * (1 - t) - oscAux (1 - t) := by ring
  rw [hnum, h1mt, haux]; field_simp [hexp_pos.ne']; ring

private lemma tendsto_one_sub_exp_neg_nhdsLT {E : ℕ → ℝ} (hlim : Tendsto E atTop atTop) :
    Tendsto (fun n : ℕ ↦ 1 - Real.exp (-E n)) atTop (𝓝[<] 1) := by
  have hexp0 : Tendsto (fun n : ℕ ↦ Real.exp (-E n)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hlim)
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by simpa using tendsto_const_nhds.sub hexp0)
    (Eventually.of_forall fun n ↦ mem_Iio.mpr (by linarith [Real.exp_pos (-E n)]))

/-- The upper-right rectangle-volume quotient `V_C([t, 1] × [t, 1]) / (1 - t)` of the symmetric
copula `oscCopula` has no finite limit as `t → 1⁻`, taking value `1` along one sequence approaching
`1⁻` and `1 / 2` along another. -/
theorem not_exists_tendsto_upperVol_oscCopula :
    ¬ ∃ c : ℝ, Tendsto
      (fun t : ℝ ↦
        oscCopula.rectVol (Set.projIcc 0 1 zero_le_one t) 1 (Set.projIcc 0 1 zero_le_one t) 1 /
          (1 - t))
      (𝓝[<] 1) (𝓝 c) := by
  rintro ⟨c, hc⟩
  let E₁ : ℕ → ℝ := fun n ↦ 2 * Real.pi * ((n : ℝ) + 1) + Real.pi / 2
  let E₂ : ℕ → ℝ := fun n ↦ 2 * Real.pi * ((n : ℝ) + 1) - Real.pi / 2
  have hpi2 : 2 ≤ Real.pi := Real.two_le_pi
  have hlin : Tendsto (fun n : ℕ ↦ 2 * Real.pi * ((n : ℝ) + 1)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by positivity)
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hsub₁ := hc.comp (tendsto_one_sub_exp_neg_nhdsLT
    (tendsto_atTop_add_const_right atTop (Real.pi / 2) hlin))
  have hsub₂ := hc.comp (tendsto_one_sub_exp_neg_nhdsLT
    (tendsto_atTop_add_const_right atTop (-(Real.pi / 2)) hlin))
  have hev₁ : ∀ n : ℕ,
      oscCopula.rectVol (Set.projIcc 0 1 zero_le_one (1 - Real.exp (-E₁ n))) 1
        (Set.projIcc 0 1 zero_le_one (1 - Real.exp (-E₁ n))) 1 /
          (1 - (1 - Real.exp (-E₁ n))) = 1 := fun n ↦ by
    rw [oscCopula_upperVol_at_exp (by dsimp [E₁]; nlinarith [Nat.cast_nonneg (α := ℝ) n])]
    have hang : -E₁ n = -(Real.pi / 2) - (n + 1 : ℕ) * (2 * Real.pi) := by
      dsimp [E₁]; push_cast; ring
    rw [hang, Real.sin_sub_nat_mul_two_pi, Real.sin_neg, Real.sin_pi_div_two]; norm_num
  have hev₂ : ∀ n : ℕ,
      oscCopula.rectVol (Set.projIcc 0 1 zero_le_one (1 - Real.exp (-E₂ n))) 1
        (Set.projIcc 0 1 zero_le_one (1 - Real.exp (-E₂ n))) 1 /
          (1 - (1 - Real.exp (-E₂ n))) = 1 / 2 := fun n ↦ by
    rw [oscCopula_upperVol_at_exp (by dsimp [E₂]; nlinarith [Nat.cast_nonneg (α := ℝ) n])]
    have hang : -E₂ n = Real.pi / 2 - (n + 1 : ℕ) * (2 * Real.pi) := by
      dsimp [E₂]; push_cast; ring
    rw [hang, Real.sin_sub_nat_mul_two_pi, Real.sin_pi_div_two]; norm_num
  have hc1 : c = 1 := tendsto_nhds_unique hsub₁ (tendsto_const_nhds.congr fun n ↦ (hev₁ n).symm)
  have hc2 : c = 1 / 2 := tendsto_nhds_unique hsub₂ (tendsto_const_nhds.congr fun n ↦ (hev₂ n).symm)
  linarith

/-- Equivalently, the symmetric copula `oscCopula` admits no upper tail-dependence coefficient. -/
theorem not_exists_hasUpperTailDep_oscCopula : ¬ ∃ c : ℝ, oscCopula.HasUpperTailDep c := by
  rintro ⟨c, hc⟩
  exact not_exists_tendsto_upperVol_oscCopula
    ⟨c, (tendsto_rectVol_div_iff_hasUpperTailDep oscCopula c).mpr hc⟩

/-- Alternating coordinate projections `X_k(ω) = ω.1` for even `k` and `ω.2` for odd `k` on
`ℝ × ℝ`. -/
def oscAutoSeq (k : ℕ) (ω : ℝ × ℝ) : ℝ := if Even k then ω.1 else ω.2

/-- Definitional unfolding of `ProbabilityTheory.oscAutoSeq`. -/
theorem oscAutoSeq_def (k : ℕ) (ω : ℝ × ℝ) :
    oscAutoSeq k ω = if Even k then ω.1 else ω.2 := (rfl)

/-- Every coordinate variable `oscAutoSeq k` is Borel measurable on `ℝ × ℝ`. -/
@[fun_prop]
theorem measurable_oscAutoSeq (k : ℕ) : Measurable (oscAutoSeq k) := by
  have heq : oscAutoSeq k = if Even k then Prod.fst else Prod.snd :=
    funext fun ω ↦ by rw [oscAutoSeq_def]; split_ifs <;> rfl
  rw [heq]; split_ifs <;> [exact measurable_fst; exact measurable_snd]

/-- Under `oscCopula.measure`, every variable `oscAutoSeq k` has law `unitUniformMeasure`. -/
@[simp]
theorem map_oscAutoSeq_eq_unitUniformMeasure (k : ℕ) :
    oscCopula.measure.map (oscAutoSeq k) = unitUniformMeasure := by
  have heq : oscAutoSeq k = if Even k then Prod.fst else Prod.snd :=
    funext fun ω ↦ by rw [oscAutoSeq_def]; split_ifs <;> rfl
  rw [heq]; split_ifs <;> [exact oscCopula.fst_measure; exact oscCopula.snd_measure]

/-- Every variable `oscAutoSeq k` is identically distributed with `oscAutoSeq 1` under
`oscCopula.measure`. -/
theorem identDistrib_oscAutoSeq (k : ℕ) :
    IdentDistrib (oscAutoSeq k) (oscAutoSeq 1) oscCopula.measure oscCopula.measure :=
  ⟨(measurable_oscAutoSeq k).aemeasurable, (measurable_oscAutoSeq 1).aemeasurable,
    by rw [map_oscAutoSeq_eq_unitUniformMeasure, map_oscAutoSeq_eq_unitUniformMeasure]⟩

/-- Every marginal `oscCopula.measure.map (oscAutoSeq k)` is atomless (`NullSingletonClass`). -/
local instance instNullSingletonClassMapOscAutoSeq (k : ℕ) :
    NullSingletonClass (oscCopula.measure.map (oscAutoSeq k)) := by
  rw [map_oscAutoSeq_eq_unitUniformMeasure]; infer_instance

/-- Every pair pushforward `oscCopula.measure.map (fun ω ↦ (oscAutoSeq i ω, oscAutoSeq j ω))` is a
probability measure on `ℝ × ℝ`. -/
local instance instIsProbabilityMeasureMapOscAutoSeqPair (i j : ℕ) :
    IsProbabilityMeasure (oscCopula.measure.map fun ω ↦ (oscAutoSeq i ω, oscAutoSeq j ω)) :=
  (Measure.isProbabilityMeasure_map_iff
    ((measurable_oscAutoSeq i).prodMk (measurable_oscAutoSeq j)).aemeasurable).mpr inferInstance

private lemma map_swap_measure_of_isSymmetric {C : Copula} (hC : C.IsSymmetric) :
    C.measure.map Prod.swap = C.measure := by
  let _ : IsProbabilityMeasure (C.measure.map Prod.swap) :=
    (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).mpr inferInstance
  refine Copula.eq_measure_iff_jointCdf.mpr fun x y ↦ ?_
  have hpre : Prod.swap ⁻¹' (Set.Iic x ×ˢ Set.Iic y) = Set.Iic y ×ˢ Set.Iic x := by ext p; simp
  rw [jointCdf_def,
    map_measureReal_apply measurable_swap (measurableSet_Iic.prod measurableSet_Iic),
    hpre, ← jointCdf_def, C.jointCdf_measure, C.cdf_def, C.cdf_def,
    Copula.isSymmetric_iff.mp hC _ _]

/-- The unique Sklar copula of `(oscAutoSeq 1, oscAutoSeq 2)` under `oscCopula.measure` equals
`oscCopula`. -/
@[simp]
theorem sklarCopula_map_oscAutoSeq_one_two :
    sklarCopula (oscCopula.measure.map fun ω ↦ (oscAutoSeq 1 ω, oscAutoSeq 2 ω)) = oscCopula := by
  let π := oscCopula.measure.map fun ω ↦ (oscAutoSeq 1 ω, oscAutoSeq 2 ω)
  have hpair : (fun ω : ℝ × ℝ ↦ (oscAutoSeq 1 ω, oscAutoSeq 2 ω)) = Prod.swap := by
    ext ω <;> simp [oscAutoSeq_def]
  have hπ : π = oscCopula.measure := by
    dsimp only [π]; rw [hpair, map_swap_measure_of_isSymmetric isSymmetric_oscCopula]
  refine (eq_sklarCopula_of_jointCdf_eq π fun x y ↦ ?_).symm
  rw [hπ, oscCopula.jointCdf_measure, oscCopula.fst_measure, oscCopula.snd_measure,
    cdfUnit_unitUniformMeasure, cdfUnit_unitUniformMeasure, oscCopula.cdf_def]

/-- Under `oscCopula.measure`, the sequence `oscAutoSeq` consists of identically distributed
measurable random variables with continuous atomless marginal `unitUniformMeasure` and unique
symmetric Sklar copula `oscCopula` for `(oscAutoSeq 1, oscAutoSeq 2)`, yet neither the upper-tail
copula-volume limit nor the conditional-quantile auto-tail-dependence parameter at lag `1`
exists. -/
theorem oscAutoSeq_not_exists_upperVol_limit :
    let μ := oscCopula.measure
    IsProbabilityMeasure μ ∧
      (∀ k, Measurable (oscAutoSeq k)) ∧
      (∀ k, IdentDistrib (oscAutoSeq k) (oscAutoSeq 1) μ μ) ∧
      NullSingletonClass (μ.map (oscAutoSeq 1)) ∧
      sklarCopula (μ.map fun ω ↦ (oscAutoSeq 1 ω, oscAutoSeq 2 ω)) = oscCopula ∧
      (∀ C : Copula, IsSklarCopula C (μ.map fun ω ↦ (oscAutoSeq 1 ω, oscAutoSeq 2 ω)) ↔
        C = oscCopula) ∧
      (¬ ∃ c : ℝ, Tendsto
        (fun t : ℝ ↦
          (sklarCopula (μ.map fun ω ↦ (oscAutoSeq 1 ω, oscAutoSeq 2 ω))).rectVol
            (Set.projIcc 0 1 zero_le_one t) 1 (Set.projIcc 0 1 zero_le_one t) 1 / (1 - t))
        (𝓝[<] 1) (𝓝 c)) ∧
      ¬ ∃ c : ℝ, HasAutoTailDep μ oscAutoSeq 1 1 c := by
  refine ⟨inferInstance, measurable_oscAutoSeq, identDistrib_oscAutoSeq, inferInstance,
    sklarCopula_map_oscAutoSeq_one_two, fun C ↦ ?_, ?_, ?_⟩
  · rw [isSklarCopula_iff_eq_sklarCopula, sklarCopula_map_oscAutoSeq_one_two]
  · rw [sklarCopula_map_oscAutoSeq_one_two]; exact not_exists_tendsto_upperVol_oscCopula
  · rintro ⟨c, hc⟩
    rw [hasAutoTailDep_iff_hasCondUpperTailDep (identDistrib_oscAutoSeq 2),
      hasCondUpperTailDep_iff_hasUpperTailDep_sklarCopula oscCopula.measure
        (measurable_oscAutoSeq 1) (measurable_oscAutoSeq 2),
      sklarCopula_map_oscAutoSeq_one_two] at hc
    exact not_exists_hasUpperTailDep_oscCopula ⟨c, hc⟩

/-- Existential form of the continuous-marginal counterexample: there exist a probability measure
`μ` on `ℝ × ℝ` and an identically distributed sequence `X : ℕ → ℝ × ℝ → ℝ` with atomless marginal
`μ.map (X 1)` and unique Sklar copula `oscCopula` on `(X 1, X 2)` whose upper-tail volume quotient
has no limit as `t → 1⁻`. -/
theorem exists_identDistrib_continuous_not_exists_upperVol_limit :
    ∃ (μ : Measure (ℝ × ℝ)) (_ : IsProbabilityMeasure μ) (X : ℕ → ℝ × ℝ → ℝ),
      (∀ k, Measurable (X k)) ∧
      (∀ k, IdentDistrib (X k) (X 1) μ μ) ∧
      NullSingletonClass (μ.map (X 1)) ∧
      (∀ C : Copula, IsSklarCopula C (μ.map fun ω ↦ (X 1 ω, X 2 ω)) ↔ C = oscCopula) ∧
      ¬ ∃ c : ℝ, Tendsto
        (fun t : ℝ ↦
          oscCopula.rectVol (Set.projIcc 0 1 zero_le_one t) 1 (Set.projIcc 0 1 zero_le_one t) 1 /
            (1 - t))
        (𝓝[<] 1) (𝓝 c) := by
  refine ⟨oscCopula.measure, inferInstance, oscAutoSeq, measurable_oscAutoSeq,
    identDistrib_oscAutoSeq, inferInstance, fun C ↦ ?_, not_exists_tendsto_upperVol_oscCopula⟩
  rw [isSklarCopula_iff_eq_sklarCopula, sklarCopula_map_oscAutoSeq_one_two]

private lemma cdf_fst_bernoulliDiagCoupling_of_lt_zero {x : ℝ} (hx : x < 0) :
    cdf bernoulliDiagCoupling.fst x = 0 := by
  have hfst : bernoulliDiagCoupling.fst =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ) := by
    rw [Measure.fst, bernoulliDiagCoupling_def, Measure.map_map measurable_fst (by fun_prop)]
    exact Measure.map_id
  rw [cdf_eq_real, measureReal_def, hfst]
  simp [Measure.dirac_apply' _ measurableSet_Iic, not_le.mpr hx, show ¬ (1 : ℝ) ≤ x by linarith]

private lemma not_continuous_cdf_fst_bernoulliDiagCoupling :
    ¬ Continuous (cdf bernoulliDiagCoupling.fst) := by
  intro hcont
  let xₙ : ℕ → ℝ := fun n ↦ -1 / ((n : ℝ) + 1)
  have hdiv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hx_lim : Tendsto xₙ atTop (𝓝 0) := by simpa [xₙ, neg_div] using hdiv.neg
  have hev0 : ∀ n : ℕ, cdf bernoulliDiagCoupling.fst (xₙ n) = 0 := fun n ↦
    cdf_fst_bernoulliDiagCoupling_of_lt_zero
      (div_neg_of_neg_of_pos (by norm_num : (-1 : ℝ) < 0) (by positivity))
  have h0eq : (0 : ℝ) = cdf bernoulliDiagCoupling.fst 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦ (hev0 n).symm)
      ((hcont.tendsto 0).comp hx_lim)
  rw [cdf_fst_bernoulliDiagCoupling_zero] at h0eq
  norm_num at h0eq

/-- Non-continuous marginal Sklar non-uniqueness for lagged pairs: on `bernoulliDiagCoupling`, the
constant sequence `X_k(p) = p.1` consists of identically distributed measurable random variables
whose common marginal cumulative distribution function is discontinuous at `0` (with value `1 / 2`),
and for every index `i` and lag `h` there exist two symmetric bivariate Sklar copulas `C₁` and `C₂`
of `(X_i, X_{i+h})` (`Copula.frechetUpper` and a binary ordinal sum at `1 / 2` with `Copula.indep`)
having distinct upper-tail volume limits `1` and `0`. -/
theorem exists_identDistrib_noncontinuous_two_sklarCopulas_ne_upperTailDep :
    ∃ (μ : Measure (ℝ × ℝ)) (_ : IsProbabilityMeasure μ) (X : ℕ → ℝ × ℝ → ℝ),
      (∀ k, Measurable (X k)) ∧
      (∀ k, IdentDistrib (X k) (X 1) μ μ) ∧
      cdf (μ.map (X 1)) 0 = 1 / 2 ∧
      ¬ Continuous (cdf (μ.map (X 1))) ∧
      ∀ i h : ℕ, ∃ C₁ C₂ : Copula,
        C₁.IsSymmetric ∧ C₂.IsSymmetric ∧
        IsSklarCopula C₁ (μ.map fun ω ↦ (X i ω, X (i + h) ω)) ∧
        IsSklarCopula C₂ (μ.map fun ω ↦ (X i ω, X (i + h) ω)) ∧
        C₁.HasUpperTailDep 1 ∧ C₂.HasUpperTailDep 0 ∧
        Tendsto (fun t : ℝ ↦
          C₁.rectVol (Set.projIcc 0 1 zero_le_one t) 1 (Set.projIcc 0 1 zero_le_one t) 1 /
            (1 - t)) (𝓝[<] 1) (𝓝 1) ∧
        Tendsto (fun t : ℝ ↦
          C₂.rectVol (Set.projIcc 0 1 zero_le_one t) 1 (Set.projIcc 0 1 zero_le_one t) 1 /
            (1 - t)) (𝓝[<] 1) (𝓝 0) := by
  let X : ℕ → ℝ × ℝ → ℝ := fun _ p ↦ p.1
  have hmap1 : bernoulliDiagCoupling.map (X 1) = bernoulliDiagCoupling.fst := rfl
  have hpair (i h : ℕ) :
      bernoulliDiagCoupling.map (fun ω ↦ (X i ω, X (i + h) ω)) = bernoulliDiagCoupling := by
    dsimp only [X]; rw [bernoulliDiagCoupling_def, Measure.map_map (by fun_prop) (by fun_prop)]; rfl
  refine ⟨bernoulliDiagCoupling, inferInstance, X, fun _ ↦ measurable_fst,
    fun _ ↦ IdentDistrib.refl measurable_fst.aemeasurable,
    hmap1 ▸ cdf_fst_bernoulliDiagCoupling_zero,
    hmap1 ▸ not_continuous_cdf_fst_bernoulliDiagCoupling, fun i h ↦ ?_⟩
  let C₂ : Copula :=
    Copula.ordinalSumTwo ⟨1 / 2, by norm_num, by norm_num⟩ Copula.frechetUpper Copula.indep
  have htd₁ : Copula.frechetUpper.HasUpperTailDep 1 := Copula.hasUpperTailDep_frechetUpper
  have htd₂ : C₂.HasUpperTailDep 0 :=
    (Copula.hasUpperTailDep_ordinalSumTwo (by norm_num)).mpr Copula.hasUpperTailDep_indep
  refine ⟨Copula.frechetUpper, C₂, Copula.isSymmetric_frechetUpper,
    Copula.isSymmetric_frechetUpper.ordinalSumTwo Copula.isSymmetric_indep,
    (hpair i h).symm ▸ isSklarCopula_frechetUpper_bernoulliDiagCoupling,
    (hpair i h).symm ▸ isSklarCopula_ordinalSumTwo_bernoulliDiagCoupling,
    htd₁, htd₂,
    (tendsto_rectVol_div_iff_hasUpperTailDep Copula.frechetUpper 1).mpr htd₁,
    (tendsto_rectVol_div_iff_hasUpperTailDep C₂ 0).mpr htd₂⟩

end OscillatingCopulaAndAutocorrelation

/-! ### 3. Divergence of the Rescaled Survival-Volume Bracket Formula -/

section RescaledBracketDivergence

/-- The rescaled bracket expression
`x * (1 - z / x - w / x + V_C([1 - z / x, 1] × [1 - w / x, 1]))` associated with a bivariate copula
`C` and real parameters `w`, `z`, `x` (with unit-interval clamping via `Set.projIcc`). -/
def literalThm32Bracket (C : Copula) (w z x : ℝ) : ℝ :=
  x * (1 - z / x - w / x +
    C.rectVol (Set.projIcc 0 1 zero_le_one (1 - z / x)) 1
      (Set.projIcc 0 1 zero_le_one (1 - w / x)) 1)

/-- Definitional unfolding of `ProbabilityTheory.literalThm32Bracket`. -/
theorem literalThm32Bracket_def (C : Copula) (w z x : ℝ) :
    literalThm32Bracket C w z x =
      x * (1 - z / x - w / x +
        C.rectVol (Set.projIcc 0 1 zero_le_one (1 - z / x)) 1
          (Set.projIcc 0 1 zero_le_one (1 - w / x)) 1) := (rfl)

/-- For `0 ≤ w`, `0 ≤ z`, `0 < x`, and `max w z ≤ x`, the bracket `literalThm32Bracket C w z x`
simplifies identically to `x * C(1 - z / x, 1 - w / x)`. -/
theorem literalThm32Bracket_eq_mul_copula (C : Copula) {w z x : ℝ}
    (hw : 0 ≤ w) (hz : 0 ≤ z) (hx : 0 < x) (hmax : max w z ≤ x) :
    literalThm32Bracket C w z x =
      x * C ⟨1 - z / x, sub_nonneg.mpr ((div_le_one hx).mpr ((le_max_right w z).trans hmax)),
              sub_le_self 1 (div_nonneg hz hx.le)⟩
            ⟨1 - w / x, sub_nonneg.mpr ((div_le_one hx).mpr ((le_max_left w z).trans hmax)),
              sub_le_self 1 (div_nonneg hw hx.le)⟩ := by
  have hu_mem : 1 - z / x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr ((div_le_one hx).mpr ((le_max_right w z).trans hmax)),
      sub_le_self 1 (div_nonneg hz hx.le)⟩
  have hv_mem : 1 - w / x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr ((div_le_one hx).mpr ((le_max_left w z).trans hmax)),
      sub_le_self 1 (div_nonneg hw hx.le)⟩
  rw [literalThm32Bracket_def, Set.projIcc_of_mem zero_le_one hu_mem,
    Set.projIcc_of_mem zero_le_one hv_mem, Copula.rectVol_one_right_one_left]
  ring

/-- For every bivariate copula `C` and all `w > 0` and `z > 0`, `literalThm32Bracket C w z x`
diverges to `+∞` as `x → ∞`. -/
theorem tendsto_literalThm32Bracket_atTop (C : Copula) {w z : ℝ} (hw : 0 < w) (hz : 0 < z) :
    Tendsto (literalThm32Bracket C w z) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_
    (tendsto_atTop_add_const_right atTop (-(w + z)) tendsto_id)
  filter_upwards [eventually_ge_atTop (w + z)] with x hx
  have hx_pos : 0 < x := (add_pos hw hz).trans_le hx
  have hmax : max w z ≤ x := max_le (by linarith) (by linarith)
  rw [literalThm32Bracket_eq_mul_copula C hw.le hz.le hx_pos hmax]
  let u : unitInterval :=
    ⟨1 - z / x, sub_nonneg.mpr ((div_le_one hx_pos).mpr ((le_max_right w z).trans hmax)),
      sub_le_self 1 (div_nonneg hz.le hx_pos.le)⟩
  let v : unitInterval :=
    ⟨1 - w / x, sub_nonneg.mpr ((div_le_one hx_pos).mpr ((le_max_left w z).trans hmax)),
      sub_le_self 1 (div_nonneg hw.le hx_pos.le)⟩
  have hmul : x * ((1 - z / x) + (1 - w / x) - 1) ≤ x * C u v :=
    mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (C.frechetLower_le u v)) hx_pos.le
  have hsimp : x * ((1 - z / x) + (1 - w / x) - 1) = x + -(w + z) := by
    field_simp [hx_pos.ne']; ring
  dsimp only [id, u, v] at hmul ⊢
  linarith

/-- For every bivariate copula `C` and all `w > 0` and `z > 0`, `literalThm32Bracket C w z x` admits
no finite real limit as `x → ∞`. -/
theorem not_exists_tendsto_literalThm32Bracket_nhds (C : Copula) {w z : ℝ}
    (hw : 0 < w) (hz : 0 < z) :
    ¬ ∃ l : ℝ, Tendsto (literalThm32Bracket C w z) atTop (𝓝 l) := by
  rintro ⟨l, hl⟩
  have hlt : ∀ᶠ x in atTop, literalThm32Bracket C w z x < l + 1 :=
    hl.eventually (eventually_lt_nhds (lt_add_one l))
  have hge : ∀ᶠ x in atTop, l + 1 ≤ literalThm32Bracket C w z x :=
    (tendsto_literalThm32Bracket_atTop C hw hz).eventually (eventually_ge_atTop (l + 1))
  obtain ⟨x, hx_lt, hx_ge⟩ := (hlt.and hge).exists
  exact hx_lt.not_ge hx_ge

end RescaledBracketDivergence

end Papers.arxiv_2502_01271
