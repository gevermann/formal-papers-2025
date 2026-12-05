module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyukpyo Hong, Diego Rojas La Luz, Gheorghe
   Craciun, "Asymptotic Robustness in Biochemical Systems", arXiv:2505.21900,
   https://arxiv.org/abs/2505.21900. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_21900.FutileCycleUnmodifiedEquilibria

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Unmodified Futile Cycle: Complete 36-Entry Response Classification Table

This module establishes positivity of all dose-response curves, the five row-by-row asymptotic
response characterizations (`S`/`P`, `E`, `F`, `SE`, `PF`), the complete 36-entry steady-state
response table across all three parameter regimes, and a concrete intended-domain witness across all
regimes for the six-species unmodified phosphorylation--dephosphorylation futile cycle from Hong,
Rojas La Luz, and Craciun, *Asymptotic Robustness in Biochemical Systems* (`arXiv:2505.21900`),
under standard Lean axioms.

## Main declarations

- `futileUnmod_curve_pos`, `futileUnmod_curve0_aacr`, `futileUnmod_curve1_aacr`: asymptotic curve
  positivity and ratio limit lemmas.
- `futileCycleUnmodified_row_S_P`, `futileCycleUnmodified_row_E`,
  `futileCycleUnmodified_row_F`, `futileCycleUnmodified_row_SE`,
  `futileCycleUnmodified_row_PF`: exact limiting, divergent, and extinction classifications for each
  input row across all three parameter regimes.
- `futileCycleUnmodified_table_classification`: complete 36-entry steady-state response table
  across all three parameter regimes.
- `futileCycleUnmodified_intended_domain_witness`: concrete non-degenerate positive parameter and
  equilibrium witness on `FutileCycleRates.unitUnmodified` (`c = 1`) spanning all three regimes
  `c * T₂ < T₃`, `T₃ < c * T₂`, and `c * T₂ = T₃`.

## Source correspondence

From `supp_arXiv_251031.tex`:
- Section 2.1.1 (lines 318--399) and Table `tab:FutCyc-unmodified` (lines 417--438): complete
  36-entry steady-state response classification (`futileCycleUnmodified_table_classification`).

## Formalization Notes

None.
-/

public section

open Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace Papers.arxiv_2505_21900

attribute [local simp] ChemicalReactionNetwork.mem_complexes_source
/-! ### 1. Curve positivity and asymptotic ratio helpers -/

/-- Eventual strict positivity of all six coordinate dose-response curves for
`futileCycleUnmodifiedSys r`. -/
theorem futileUnmod_curve_pos
    {r : FutileCycleRates} (hr : r.IsPositiveUnmodified)
    {x₀ : EuclideanSpace ℝ (Fin 6)} (hx₀ : ∀ k, 0 < x₀ k) (i : Fin 6) :
    ∃ lam₀ : ℝ, ∀ lam > lam₀, ∀ j : Fin 6,
      0 < (futileCycleUnmodifiedSys r).doseResponseCurve i j x₀ lam := by
  have ha := futileA_pos hr; have hb := futileB_pos hr; have hc := futileC_pos hr
  obtain ⟨lam₀, hrel⟩ := futileCycleUnmodified_doseResponse_relations hr hx₀ i
  refine ⟨lam₀, fun lam hlam j ↦ ?_⟩
  obtain ⟨hu_mem, hx0, hx1, hx2, hx3, hx5, _⟩ := hrel lam hlam
  dsimp only at hu_mem hx0 hx1 hx2 hx3 hx5
  have h2pos : 0 < ⟪futileAlpha2, x₀⟫_ℝ + lam * futileAlpha2 i -
      (futileCycleUnmodifiedSys r).doseResponseCurve i 4 x₀ lam := by
    linarith [lt_of_lt_of_le hu_mem.2 (min_le_left _ _)]
  have h3pos : 0 < ⟪futileAlpha3, x₀⟫_ℝ + lam * futileAlpha3 i -
      futileC r * (futileCycleUnmodifiedSys r).doseResponseCurve i 4 x₀ lam := by
    have := (lt_div_iff₀ hc).mp (lt_of_lt_of_le hu_mem.2 (min_le_right _ _)); linarith
  fin_cases j <;> dsimp
  · rw [hx0]; exact div_pos hu_mem.1 (mul_pos ha h2pos)
  · rw [hx1]; exact div_pos (mul_pos hc hu_mem.1) (mul_pos hb h3pos)
  · rw [hx2]; exact h2pos
  · rw [hx3]; exact h3pos
  · exact hu_mem.1
  · rw [hx5]; exact mul_pos hc hu_mem.1

private lemma tendsto_zero_of_le_div_atTop {f g : ℝ → ℝ} (M : ℝ) {a : ℝ} (ha : 0 < a)
    (hg : Filter.Tendsto g Filter.atTop Filter.atTop) (h0 : ∀ᶠ lam in Filter.atTop, 0 ≤ f lam)
    (hle : ∀ᶠ lam in Filter.atTop, f lam ≤ M / (a * g lam)) :
    Filter.Tendsto f Filter.atTop (nhds 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop (hg.const_mul_atTop ha)) h0 hle

private lemma tendsto_atTop_of_add_const_le {f : ℝ → ℝ} (b : ℝ)
    (hle : ∀ᶠ lam in Filter.atTop, lam + b ≤ f lam) :
    Filter.Tendsto f Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_mono' _ hle
    (by simpa [add_comm] using Filter.tendsto_id.atTop_add (tendsto_const_nhds (x := b)))

private lemma tendsto_of_strictMonoOn_Ioo
    {h u : ℝ → ℝ} {M uStar : ℝ} (hmono : StrictMonoOn h (Set.Ioo 0 M))
    (huStar : uStar ∈ Set.Ioo 0 M) (hu_mem : ∀ᶠ lam in Filter.atTop, u lam ∈ Set.Ioo 0 M)
    (hlim : Filter.Tendsto (fun lam ↦ h (u lam)) Filter.atTop (nhds (h uStar))) :
    Filter.Tendsto u Filter.atTop (nhds uStar) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let u₁ : ℝ := max (uStar / 2) (uStar - ε)
  let u₂ : ℝ := min ((uStar + M) / 2) (uStar + ε)
  have hu₁_mem : u₁ ∈ Set.Ioo 0 M := ⟨lt_max_of_lt_left (half_pos huStar.1),
    lt_of_le_of_lt (max_le (by linarith [huStar.1]) (by linarith)) huStar.2⟩
  have hu₂_mem : u₂ ∈ Set.Ioo 0 M :=
    ⟨lt_of_lt_of_le huStar.1 (le_min (by linarith [huStar.2]) (by linarith)),
     lt_of_le_of_lt (min_le_left _ _) (by linarith [huStar.2])⟩
  have h1 := hmono hu₁_mem huStar (max_lt (half_lt_self huStar.1) (by linarith))
  have h2 := hmono huStar hu₂_mem (lt_min (by linarith [huStar.2]) (by linarith))
  obtain ⟨lam₀, hlam₀⟩ := eventually_atTop.1
    (hu_mem.and ((hlim.eventually (Ioi_mem_nhds h1)).and (hlim.eventually (Iio_mem_nhds h2))))
  refine ⟨lam₀, fun lam hlam ↦ ?_⟩
  obtain ⟨hum, hl1, hl2⟩ := hlam₀ lam hlam
  have hlt1 : u₁ < u lam := by
    by_contra hle; push Not at hle; exact (hmono.monotoneOn hum hu₁_mem hle).not_gt hl1
  have hlt2 : u lam < u₂ := by
    by_contra hle; push Not at hle; exact (hmono.monotoneOn hu₂_mem hum hle).not_gt hl2
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [le_max_right (uStar / 2) (uStar - ε)],
    by linarith [min_le_right ((uStar + M) / 2) (uStar + ε)]⟩

private lemma tendsto_atTop_div_nhds_zero {num den : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hnum : Filter.Tendsto num Filter.atTop (nhds L))
    (hden : Filter.Tendsto den Filter.atTop (nhds 0))
    (hden_pos : ∀ᶠ lam in Filter.atTop, 0 < den lam) :
    Filter.Tendsto (fun lam ↦ num lam / den lam) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop]; intro M
  let M' : ℝ := max M 1
  have hM' : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  filter_upwards [hnum.eventually (Ici_mem_nhds (half_lt_self hL)),
    hden.eventually (Iio_mem_nhds (div_pos (half_pos hL) hM')), hden_pos] with lam h1 h2 h3
  have hdiv : (L / 2) / ((L / 2) / M') ≤ num lam / den lam :=
    div_le_div₀ (le_trans (half_pos hL).le h1) h1 h3 h2.le
  have heq : (L / 2) / ((L / 2) / M') = M' := by field_simp
  linarith [le_max_left M 1]

private lemma tendsto_of_rat_add_lin_tendsto
    {v err : ℝ → ℝ} {k₁ k₂ M T₁ vStar : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hvStar : vStar ∈ Set.Ioo 0 M)
    (hspec : vStar / (k₁ * (M - vStar)) + k₂ * vStar = T₁)
    (hv_mem : ∀ᶠ lam in Filter.atTop, v lam ∈ Set.Ioo 0 M)
    (herr : Filter.Tendsto err Filter.atTop (nhds 0))
    (heq : ∀ᶠ lam in Filter.atTop, v lam / (k₁ * (M - v lam)) + k₂ * v lam = T₁ - err lam) :
    Filter.Tendsto v Filter.atTop (nhds vStar) := by
  let h : ℝ → ℝ := fun w ↦ w / (k₁ * (M - w)) + k₂ * w
  have hmono : StrictMonoOn h (Set.Ioo 0 M) := by
    intro w₁ ⟨_, hw₁⟩ w₂ ⟨_, hw₂⟩ hw₁₂
    have hm : w₁ / (k₁ * (M - w₁)) < w₂ / (k₁ * (M - w₂)) := by
      rw [div_lt_div_iff₀ (mul_pos hk₁ (sub_pos.mpr hw₁)) (mul_pos hk₁ (sub_pos.mpr hw₂))]
      have h1 : w₁ * (M - w₂) < w₂ * (M - w₁) := by nlinarith
      simpa [mul_comm, mul_assoc, mul_left_comm] using mul_lt_mul_of_pos_right h1 hk₁
    dsimp [h]; nlinarith
  have hlim : Filter.Tendsto (fun lam ↦ h (v lam)) Filter.atTop (nhds (h vStar)) := by
    have hsub : Filter.Tendsto (fun lam ↦ T₁ - err lam) Filter.atTop (nhds (h vStar)) := by
      dsimp [h]; rw [hspec]; simpa using (tendsto_const_nhds (x := T₁)).sub herr
    exact hsub.congr' (heq.mono fun _ h ↦ h.symm)
  exact tendsto_of_strictMonoOn_Ioo hmono hvStar hv_mem hlim

/-- Deduce aACR and the limiting value for `[S]` (`j = 0`) from the limits of `[SE]` and `[E]`. -/
theorem futileUnmod_curve0_aacr {r : FutileCycleRates} (hr : r.IsPositiveUnmodified)
    {x₀ : EuclideanSpace ℝ (Fin 6)} {i : Fin 6}
    (hdose : (futileCycleUnmodifiedSys r).HasWellDefinedDoseResponseAt i x₀)
    {Lu Le : ℝ} (hLu : 0 < Lu) (hLe : 0 < Le)
    (hu : Filter.Tendsto ((futileCycleUnmodifiedSys r).doseResponseCurve i 4 x₀)
      Filter.atTop (nhds Lu))
    (he : Filter.Tendsto ((futileCycleUnmodifiedSys r).doseResponseCurve i 2 x₀)
      Filter.atTop (nhds Le))
    (hrel : ∀ᶠ lam in Filter.atTop, (futileCycleUnmodifiedSys r).doseResponseCurve i 0 x₀ lam =
      (futileCycleUnmodifiedSys r).doseResponseCurve i 4 x₀ lam /
        (futileA r * (futileCycleUnmodifiedSys r).doseResponseCurve i 2 x₀ lam)) :
    (futileCycleUnmodifiedSys r).AdmitsAACRAt i 0 x₀ ∧
      Filter.Tendsto ((futileCycleUnmodifiedSys r).doseResponseCurve i 0 x₀) Filter.atTop
        (nhds (Lu / (futileA r * Le))) := by
  have ha := futileA_pos hr
  refine futileAdmitsAACRAt_of_tendsto hdose (div_pos hLu (mul_pos ha hLe)) ?_
  exact (hu.div (he.const_mul (futileA r)) (mul_pos ha hLe).ne').congr'
    (hrel.mono fun _ h ↦ h.symm)

/-- Deduce aACR and the limiting value for `[P]` (`j = 1`) from the limits of `[SE]` and `[F]`. -/
theorem futileUnmod_curve1_aacr {r : FutileCycleRates} (hr : r.IsPositiveUnmodified)
    {x₀ : EuclideanSpace ℝ (Fin 6)} {i : Fin 6}
    (hdose : (futileCycleUnmodifiedSys r).HasWellDefinedDoseResponseAt i x₀)
    {Lu Lf : ℝ} (hLu : 0 < Lu) (hLf : 0 < Lf)
    (hu : Filter.Tendsto ((futileCycleUnmodifiedSys r).doseResponseCurve i 4 x₀)
      Filter.atTop (nhds Lu))
    (hf : Filter.Tendsto ((futileCycleUnmodifiedSys r).doseResponseCurve i 3 x₀)
      Filter.atTop (nhds Lf))
    (hrel : ∀ᶠ lam in Filter.atTop, (futileCycleUnmodifiedSys r).doseResponseCurve i 1 x₀ lam =
      futileC r * (futileCycleUnmodifiedSys r).doseResponseCurve i 4 x₀ lam /
        (futileB r * (futileCycleUnmodifiedSys r).doseResponseCurve i 3 x₀ lam)) :
    (futileCycleUnmodifiedSys r).AdmitsAACRAt i 1 x₀ ∧
      Filter.Tendsto ((futileCycleUnmodifiedSys r).doseResponseCurve i 1 x₀) Filter.atTop
        (nhds (futileC r * Lu / (futileB r * Lf))) := by
  have hb := futileB_pos hr; have hc := futileC_pos hr
  refine futileAdmitsAACRAt_of_tendsto hdose (div_pos (mul_pos hc hLu) (mul_pos hb hLf)) ?_
  exact ((hu.const_mul (futileC r)).div (hf.const_mul (futileB r))
    (mul_pos hb hLf).ne').congr' (hrel.mono fun _ h ↦ h.symm)

private lemma tendsto_zero_of_eq_div_le_atTop {f num g : ℝ → ℝ} (M : ℝ) {a : ℝ} (ha : 0 < a)
    (hg : Filter.Tendsto g Filter.atTop Filter.atTop)
    (hf0 : ∀ᶠ lam in Filter.atTop, 0 ≤ f lam)
    (hnum : ∀ᶠ lam in Filter.atTop, num lam ≤ M)
    (heq : ∀ᶠ lam in Filter.atTop, f lam = num lam / (a * g lam)) :
    Filter.Tendsto f Filter.atTop (nhds 0) := by
  refine tendsto_zero_of_le_div_atTop M ha hg hf0 ?_
  filter_upwards [heq, hnum, hg.eventually_gt_atTop 0] with lam h1 h2 h3
  rw [h1]; exact div_le_div_of_nonneg_right h2 (mul_pos ha h3).le

/-! ### 2. Five row characterizations and full 36-entry response table -/

/-- Complete steady-state response characterization for input `i ∈ {S, P}` (`{0, 1}`) across all
three kinetic parameter regimes. -/
theorem futileCycleUnmodified_row_S_P
    {r : FutileCycleRates} (hr : r.IsPositiveUnmodified)
    {x₀ : EuclideanSpace ℝ (Fin 6)} (hx₀ : ∀ k, 0 < x₀ k)
    {i : Fin 6} (hi : i ∈ ({0, 1} : Finset (Fin 6))) :
    let sys := futileCycleUnmodifiedSys r
    let _T₁ := ⟪futileAlpha1, x₀⟫_ℝ; let T₂ := ⟪futileAlpha2, x₀⟫_ℝ; let T₃ := ⟪futileAlpha3, x₀⟫_ℝ
    let a := futileA r; let b := futileB r; let c := futileC r
    (sys.AdmitsAACRAt i 4 x₀ ∧
      Filter.Tendsto (sys.doseResponseCurve i 4 x₀) Filter.atTop (nhds (min T₂ (T₃ / c)))) ∧
    (sys.AdmitsAACRAt i 5 x₀ ∧
      Filter.Tendsto (sys.doseResponseCurve i 5 x₀) Filter.atTop (nhds (c * min T₂ (T₃ / c)))) ∧
    (c * T₂ < T₃ → sys.DivergesAt i 0 x₀ ∧
      (sys.AdmitsAACRAt i 1 x₀ ∧
        Filter.Tendsto (sys.doseResponseCurve i 1 x₀) Filter.atTop
          (nhds (c * T₂ / (b * (T₃ - c * T₂))))) ∧
      sys.ExtinctAt i 2 x₀ ∧
      (sys.AdmitsAACRAt i 3 x₀ ∧
        Filter.Tendsto (sys.doseResponseCurve i 3 x₀) Filter.atTop (nhds (T₃ - c * T₂))) ∧
      (sys.AdmitsAACRAt i 4 x₀ ∧
        Filter.Tendsto (sys.doseResponseCurve i 4 x₀) Filter.atTop (nhds T₂)) ∧
      (sys.AdmitsAACRAt i 5 x₀ ∧
        Filter.Tendsto (sys.doseResponseCurve i 5 x₀) Filter.atTop (nhds (c * T₂)))) ∧
    (T₃ < c * T₂ →
      (sys.AdmitsAACRAt i 0 x₀ ∧
        Filter.Tendsto (sys.doseResponseCurve i 0 x₀) Filter.atTop
          (nhds ((T₃ / c) / (a * (T₂ - T₃ / c))))) ∧
      sys.DivergesAt i 1 x₀ ∧
      (sys.AdmitsAACRAt i 2 x₀ ∧
        Filter.Tendsto (sys.doseResponseCurve i 2 x₀) Filter.atTop (nhds (T₂ - T₃ / c))) ∧
      sys.ExtinctAt i 3 x₀ ∧
      (sys.AdmitsAACRAt i 4 x₀ ∧
        Filter.Tendsto (sys.doseResponseCurve i 4 x₀) Filter.atTop (nhds (T₃ / c))) ∧
      (sys.AdmitsAACRAt i 5 x₀ ∧
        Filter.Tendsto (sys.doseResponseCurve i 5 x₀) Filter.atTop (nhds T₃))) ∧
    (c * T₂ = T₃ → sys.DivergesAt i 0 x₀ ∧ sys.DivergesAt i 1 x₀ ∧
      sys.ExtinctAt i 2 x₀ ∧ sys.ExtinctAt i 3 x₀ ∧
      (sys.AdmitsAACRAt i 4 x₀ ∧
        Filter.Tendsto (sys.doseResponseCurve i 4 x₀) Filter.atTop (nhds T₂)) ∧
      (sys.AdmitsAACRAt i 5 x₀ ∧
        Filter.Tendsto (sys.doseResponseCurve i 5 x₀) Filter.atTop (nhds T₃))) := by
  have ha := futileA_pos hr; have hb := futileB_pos hr; have hc := futileC_pos hr
  have hdose := futileCycleUnmodified_hasWellDefinedDoseResponse hr i x₀ hx₀
  obtain ⟨lam₀, hrel⟩ := futileCycleUnmodified_doseResponse_relations hr hx₀ i
  have ha2 : futileAlpha2 i = 0 := by fin_cases i <;> simp_all
  have ha3 : futileAlpha3 i = 0 := by fin_cases i <;> simp_all
  set T₂ := ⟪futileAlpha2, x₀⟫_ℝ; set T₃ := ⟪futileAlpha3, x₀⟫_ℝ
  have hT₂ := inner_pos_of_isPositiveConservationLaw
    (futileCycleUnmodifiedSys_isPositiveConservationLaw_2 r) hx₀
  have hT₃ := inner_pos_of_isPositiveConservationLaw
    (futileCycleUnmodifiedSys_isPositiveConservationLaw_3 r) hx₀
  set a := futileA r; set b := futileB r; set c := futileC r; set uStar := min T₂ (T₃ / c)
  have huStar_pos : 0 < uStar := lt_min hT₂ (div_pos hT₃ hc)
  obtain ⟨hu_aacr, hu_lim⟩ := futileCycleUnmodified_admitsAACRAt_S_P_SE_via_poly hr hx₀ hi
  have hpf_lim := (hu_lim.const_mul c).congr'
    ((Filter.eventually_gt_atTop lam₀).mono fun lam hlam ↦ (hrel lam hlam).2.2.2.2.2.1.symm)
  have he_lim : Filter.Tendsto ((futileCycleUnmodifiedSys r).doseResponseCurve i 2 x₀)
      Filter.atTop (nhds (T₂ - uStar)) := by
    refine ((tendsto_const_nhds (x := T₂)).sub hu_lim).congr'
      ((Filter.eventually_gt_atTop lam₀).mono fun lam hlam ↦ ?_)
    have h2 := (hrel lam hlam).2.2.2.1; dsimp only at h2
    simp only [ha2, mul_zero, add_zero] at h2; exact h2.symm
  have hf_lim : Filter.Tendsto ((futileCycleUnmodifiedSys r).doseResponseCurve i 3 x₀)
      Filter.atTop (nhds (T₃ - c * uStar)) := by
    refine ((tendsto_const_nhds (x := T₃)).sub (hu_lim.const_mul c)).congr'
      ((Filter.eventually_gt_atTop lam₀).mono fun lam hlam ↦ ?_)
    have h3 := (hrel lam hlam).2.2.2.2.1; dsimp only at h3
    simp only [ha3, mul_zero, add_zero] at h3; exact h3.symm
  have hrel0 : ∀ᶠ lam in Filter.atTop, (futileCycleUnmodifiedSys r).doseResponseCurve i 0 x₀ lam =
      (futileCycleUnmodifiedSys r).doseResponseCurve i 4 x₀ lam /
        (a * (futileCycleUnmodifiedSys r).doseResponseCurve i 2 x₀ lam) := by
    filter_upwards [Filter.eventually_gt_atTop lam₀] with lam hlam
    obtain ⟨_, hx0, _, hx2, _⟩ := hrel lam hlam
    dsimp only at hx0 hx2; simp only [ha2, mul_zero, add_zero] at hx0 hx2; rw [hx0, hx2]
  have hrel1 : ∀ᶠ lam in Filter.atTop, (futileCycleUnmodifiedSys r).doseResponseCurve i 1 x₀ lam =
      c * (futileCycleUnmodifiedSys r).doseResponseCurve i 4 x₀ lam /
        (b * (futileCycleUnmodifiedSys r).doseResponseCurve i 3 x₀ lam) := by
    filter_upwards [Filter.eventually_gt_atTop lam₀] with lam hlam
    obtain ⟨_, _, hx1, _, hx3, _⟩ := hrel lam hlam
    dsimp only at hx1 hx3; simp only [ha3, mul_zero, add_zero] at hx1 hx3; rw [hx1, hx3]
  have hs_div_of_eq : uStar = T₂ →
      Filter.Tendsto ((futileCycleUnmodifiedSys r).doseResponseCurve i 0 x₀)
        Filter.atTop Filter.atTop := by
    intro hu_eq
    have he0 : Filter.Tendsto
        (fun lam ↦ a * (futileCycleUnmodifiedSys r).doseResponseCurve i 2 x₀ lam)
        Filter.atTop (nhds 0) := by
      have h0 : a * (T₂ - uStar) = 0 := by rw [hu_eq]; ring
      simpa [h0] using he_lim.const_mul a
    have he_pos : ∀ᶠ lam in Filter.atTop,
        0 < a * (futileCycleUnmodifiedSys r).doseResponseCurve i 2 x₀ lam := by
      filter_upwards [Filter.eventually_gt_atTop lam₀] with lam hlam
      obtain ⟨hu_mem, _, _, hx2, _⟩ := hrel lam hlam
      dsimp only at hu_mem hx2; simp only [ha2, mul_zero, add_zero] at hu_mem hx2
      have h2pos : 0 < T₂ - (futileCycleUnmodifiedSys r).doseResponseCurve i 4 x₀ lam := by
        linarith [lt_of_lt_of_le hu_mem.2 (min_le_left _ _)]
      rw [hx2]; exact mul_pos ha h2pos
    exact (tendsto_atTop_div_nhds_zero huStar_pos hu_lim he0 he_pos).congr'
      (hrel0.mono fun _ h ↦ h.symm)
  have hp_div_of_eq : uStar = T₃ / c →
      Filter.Tendsto ((futileCycleUnmodifiedSys r).doseResponseCurve i 1 x₀)
        Filter.atTop Filter.atTop := by
    intro hu_eq
    have hcu_lim : Filter.Tendsto
        (fun lam ↦ c * (futileCycleUnmodifiedSys r).doseResponseCurve i 4 x₀ lam)
        Filter.atTop (nhds T₃) := by
      have hcu_eq : c * min T₂ (T₃ / c) = T₃ := by change c * uStar = T₃; rw [hu_eq]; field_simp
      rw [← hcu_eq]; exact hu_lim.const_mul c
    have hf0 : Filter.Tendsto
        (fun lam ↦ b * (futileCycleUnmodifiedSys r).doseResponseCurve i 3 x₀ lam)
        Filter.atTop (nhds 0) := by
      have h0 : b * (T₃ - c * uStar) = 0 := by rw [hu_eq]; field_simp; ring
      simpa [h0] using hf_lim.const_mul b
    have hf_pos : ∀ᶠ lam in Filter.atTop,
        0 < b * (futileCycleUnmodifiedSys r).doseResponseCurve i 3 x₀ lam := by
      filter_upwards [Filter.eventually_gt_atTop lam₀] with lam hlam
      obtain ⟨hu_mem, _, _, _, hx3, _⟩ := hrel lam hlam
      dsimp only at hu_mem hx3; simp only [ha3, mul_zero, add_zero] at hu_mem hx3
      have h3pos := (lt_div_iff₀ hc).mp (lt_of_lt_of_le hu_mem.2 (min_le_right _ _))
      rw [hx3]; exact mul_pos hb (by linarith)
    exact (tendsto_atTop_div_nhds_zero hT₃ hcu_lim hf0 hf_pos).congr'
      (hrel1.mono fun _ h ↦ h.symm)
  refine ⟨⟨hu_aacr, hu_lim⟩,
    futileAdmitsAACRAt_of_tendsto hdose (mul_pos hc huStar_pos) hpf_lim, ?_, ?_, ?_⟩
  · intro hlt
    have hu_eq : uStar = T₂ := min_eq_left ((lt_div_iff₀ hc).mpr (by linarith)).le
    have h3pos : 0 < T₃ - c * T₂ := sub_pos.mpr hlt
    exact ⟨(RationalReactionSystem.divergesAt_iff _ _ _ _).mpr ⟨hdose, hs_div_of_eq hu_eq⟩,
      futileUnmod_curve1_aacr hr hdose hT₂ h3pos (hu_eq ▸ hu_lim) (hu_eq ▸ hf_lim) hrel1,
      (RationalReactionSystem.extinctAt_iff _ _ _ _).mpr
        ⟨hdose, by rw [hu_eq, sub_self] at he_lim; exact he_lim⟩,
      futileAdmitsAACRAt_of_tendsto hdose h3pos (hu_eq ▸ hf_lim),
      futileAdmitsAACRAt_of_tendsto hdose hT₂ (hu_eq ▸ hu_lim),
      futileAdmitsAACRAt_of_tendsto hdose (mul_pos hc hT₂) (hu_eq ▸ hpf_lim)⟩
  · intro hlt
    have hlt' : T₃ / c < T₂ := (div_lt_iff₀ hc).mpr (by linarith)
    have hu_eq : uStar = T₃ / c := min_eq_right hlt'.le
    have h2pos : 0 < T₂ - T₃ / c := sub_pos.mpr hlt'
    have hcu_eq : c * uStar = T₃ := by rw [hu_eq]; field_simp
    exact ⟨futileUnmod_curve0_aacr hr hdose (div_pos hT₃ hc) h2pos
        (hu_eq ▸ hu_lim) (hu_eq ▸ he_lim) hrel0,
      (RationalReactionSystem.divergesAt_iff _ _ _ _).mpr ⟨hdose, hp_div_of_eq hu_eq⟩,
      futileAdmitsAACRAt_of_tendsto hdose h2pos (hu_eq ▸ he_lim),
      (RationalReactionSystem.extinctAt_iff _ _ _ _).mpr
        ⟨hdose, by rw [hcu_eq, sub_self] at hf_lim; exact hf_lim⟩,
      futileAdmitsAACRAt_of_tendsto hdose (div_pos hT₃ hc) (hu_eq ▸ hu_lim),
      futileAdmitsAACRAt_of_tendsto hdose hT₃ (hcu_eq ▸ hpf_lim)⟩
  · intro heq
    have heq' : T₂ = T₃ / c := (eq_div_iff hc.ne').mpr (by linarith)
    have hu_eq2 : uStar = T₂ := min_eq_left heq'.le
    have hcu_eq : c * uStar = T₃ := by rw [hu_eq2]; exact heq
    exact ⟨(RationalReactionSystem.divergesAt_iff _ _ _ _).mpr ⟨hdose, hs_div_of_eq hu_eq2⟩,
      (RationalReactionSystem.divergesAt_iff _ _ _ _).mpr
        ⟨hdose, hp_div_of_eq (hu_eq2.trans heq')⟩,
      (RationalReactionSystem.extinctAt_iff _ _ _ _).mpr
        ⟨hdose, by rw [hu_eq2, sub_self] at he_lim; exact he_lim⟩,
      (RationalReactionSystem.extinctAt_iff _ _ _ _).mpr
        ⟨hdose, by rw [hcu_eq, sub_self] at hf_lim; exact hf_lim⟩,
      futileAdmitsAACRAt_of_tendsto hdose hT₂ (hu_eq2 ▸ hu_lim),
      futileAdmitsAACRAt_of_tendsto hdose hT₃ (hcu_eq ▸ hpf_lim)⟩

/-- Complete steady-state response characterization for input `i = E` (`2`). -/
theorem futileCycleUnmodified_row_E
    {r : FutileCycleRates} (hr : r.IsPositiveUnmodified)
    {x₀ : EuclideanSpace ℝ (Fin 6)} (hx₀ : ∀ k, 0 < x₀ k) :
    let sys := futileCycleUnmodifiedSys r
    let T₁ := ⟪futileAlpha1, x₀⟫_ℝ; let T₃ := ⟪futileAlpha3, x₀⟫_ℝ
    let b := futileB r; let c := futileC r; let uE := futileUnmodLimE r T₁ T₃
    sys.ExtinctAt 2 0 x₀ ∧
    (sys.AdmitsAACRAt 2 1 x₀ ∧
      Filter.Tendsto (sys.doseResponseCurve 2 1 x₀) Filter.atTop
        (nhds (c * uE / (b * (T₃ - c * uE))))) ∧
    sys.DivergesAt 2 2 x₀ ∧
    (sys.AdmitsAACRAt 2 3 x₀ ∧
      Filter.Tendsto (sys.doseResponseCurve 2 3 x₀) Filter.atTop (nhds (T₃ - c * uE))) ∧
    (sys.AdmitsAACRAt 2 4 x₀ ∧
      Filter.Tendsto (sys.doseResponseCurve 2 4 x₀) Filter.atTop (nhds uE)) ∧
    (sys.AdmitsAACRAt 2 5 x₀ ∧
      Filter.Tendsto (sys.doseResponseCurve 2 5 x₀) Filter.atTop (nhds (c * uE))) := by
  have ha := futileA_pos hr; have hb := futileB_pos hr; have hc := futileC_pos hr
  have hdose := futileCycleUnmodified_hasWellDefinedDoseResponse hr 2 x₀ hx₀
  obtain ⟨lam₀, hrel⟩ := futileCycleUnmodified_doseResponse_relations hr hx₀ 2
  obtain ⟨lamP, hpos⟩ := futileUnmod_curve_pos hr hx₀ 2
  have ha1 : futileAlpha1 2 = 0 := by simp
  have ha2 : futileAlpha2 2 = 1 := by simp
  have ha3 : futileAlpha3 2 = 0 := by simp
  set T₁ := ⟪futileAlpha1, x₀⟫_ℝ; set T₂ := ⟪futileAlpha2, x₀⟫_ℝ; set T₃ := ⟪futileAlpha3, x₀⟫_ℝ
  have hT₁ := inner_pos_of_isPositiveConservationLaw
    (futileCycleUnmodifiedSys_isPositiveConservationLaw_1 r) hx₀
  have hT₃ := inner_pos_of_isPositiveConservationLaw
    (futileCycleUnmodifiedSys_isPositiveConservationLaw_3 r) hx₀
  set a := futileA r; set b := futileB r; set c := futileC r; set uE := futileUnmodLimE r T₁ T₃
  obtain ⟨huE_mem, huE_eq⟩ := futileUnmodLimE_spec hr hT₁ hT₃
  have h3pos : 0 < T₃ - c * uE := by linarith [(lt_div_iff₀ hc).mp huE_mem.2]
  let L0 := max lam₀ (max lamP T₁)
  have hu_bound : ∀ lam > L0,
      (futileCycleUnmodifiedSys r).doseResponseCurve 2 4 x₀ lam ∈ Set.Ioo 0 (T₃ / c) ∧
      (futileCycleUnmodifiedSys r).doseResponseCurve 2 4 x₀ lam < T₁ := by
    intro lam hlam
    obtain ⟨hu_mem, _, _, _, _, _, hsum⟩ := hrel lam (lt_of_le_of_lt (le_max_left _ _) hlam)
    dsimp only at hu_mem hsum
    simp only [ha1, ha2, ha3, mul_one, mul_zero, add_zero] at hu_mem hsum
    have h2pos : 0 < T₂ + lam - (futileCycleUnmodifiedSys r).doseResponseCurve 2 4 x₀ lam := by
      linarith [lt_of_lt_of_le hu_mem.2 (min_le_left _ _)]
    have h3pos' : 0 < T₃ - c * (futileCycleUnmodifiedSys r).doseResponseCurve 2 4 x₀ lam := by
      have := (lt_div_iff₀ hc).mp (lt_of_lt_of_le hu_mem.2 (min_le_right _ _)); linarith
    have ht1 := div_pos hu_mem.1 (mul_pos ha h2pos)
    have ht2 := div_pos (mul_pos hc hu_mem.1) (mul_pos hb h3pos')
    have hcu := mul_pos hc hu_mem.1
    exact ⟨⟨hu_mem.1, lt_of_lt_of_le hu_mem.2 (min_le_right _ _)⟩, by linarith⟩
  have he_lim : Filter.Tendsto ((futileCycleUnmodifiedSys r).doseResponseCurve 2 2 x₀)
      Filter.atTop Filter.atTop := by
    refine tendsto_atTop_of_add_const_le (T₂ - T₁)
      ((Filter.eventually_gt_atTop L0).mono fun lam hlam ↦ ?_)
    have hx2 := (hrel lam (lt_of_le_of_lt (le_max_left _ _) hlam)).2.2.2.1
    dsimp only at hx2; rw [ha2, mul_one] at hx2; linarith [(hu_bound lam hlam).2]
  have hs_lim : Filter.Tendsto ((futileCycleUnmodifiedSys r).doseResponseCurve 2 0 x₀)
      Filter.atTop (nhds 0) := by
    refine tendsto_zero_of_eq_div_le_atTop T₁ ha he_lim
      ((Filter.eventually_gt_atTop lamP).mono fun lam hlam ↦ (hpos lam hlam 0).le)
      ((Filter.eventually_gt_atTop L0).mono fun lam hlam ↦ (hu_bound lam hlam).2.le)
      ((Filter.eventually_gt_atTop lam₀).mono fun lam hlam ↦ ?_)
    obtain ⟨_, hx0, _, hx2, _⟩ := hrel lam hlam
    dsimp only at hx0 hx2; rw [ha2, mul_one] at hx0 hx2; rw [hx0, hx2]
  have hpf_lim : Filter.Tendsto ((futileCycleUnmodifiedSys r).doseResponseCurve 2 5 x₀)
      Filter.atTop (nhds (c * uE)) := by
    have hspec : (c * uE) / (b * (T₃ - c * uE)) + ((1 + c) / c) * (c * uE) = T₁ := by
      have : ((1 + c) / c) * (c * uE) = (1 + c) * uE := by field_simp
      linarith
    refine tendsto_of_rat_add_lin_tendsto hb (div_pos (by positivity) hc)
      ⟨mul_pos hc huE_mem.1, by linarith [(lt_div_iff₀ hc).mp huE_mem.2]⟩ hspec ?_ hs_lim ?_
    · filter_upwards [Filter.eventually_gt_atTop L0] with lam hlam
      have h5 : (futileCycleUnmodifiedSys r).doseResponseCurve 2 5 x₀ lam =
          c * (futileCycleUnmodifiedSys r).doseResponseCurve 2 4 x₀ lam :=
        (hrel lam (lt_of_le_of_lt (le_max_left _ _) hlam)).2.2.2.2.2.1
      rw [h5]; exact ⟨mul_pos hc (hu_bound lam hlam).1.1,
        by linarith [(lt_div_iff₀ hc).mp (hu_bound lam hlam).1.2]⟩
    · filter_upwards [Filter.eventually_gt_atTop lam₀] with lam hlam
      obtain ⟨_, hx0, _, _, _, hx5, hsum⟩ := hrel lam hlam
      dsimp only at hx0 hx5 hsum
      simp only [ha1, ha2, ha3, mul_one, mul_zero, add_zero] at hx0 hx5 hsum
      have heq : ((1 + c) / c) * (futileCycleUnmodifiedSys r).doseResponseCurve 2 5 x₀ lam =
          (1 + c) * (futileCycleUnmodifiedSys r).doseResponseCurve 2 4 x₀ lam := by
        rw [hx5]; field_simp
      rw [heq, hx5]; linarith
  have hu_lim : Filter.Tendsto ((futileCycleUnmodifiedSys r).doseResponseCurve 2 4 x₀)
      Filter.atTop (nhds uE) := by
    have hdiv : Filter.Tendsto
        (fun lam ↦ (futileCycleUnmodifiedSys r).doseResponseCurve 2 5 x₀ lam / c)
        Filter.atTop (nhds uE) := by simpa [mul_div_cancel_left₀ _ hc.ne'] using hpf_lim.div_const c
    refine hdiv.congr' ((Filter.eventually_gt_atTop lam₀).mono fun lam hlam ↦ ?_)
    have h5 : (futileCycleUnmodifiedSys r).doseResponseCurve 2 5 x₀ lam =
        c * (futileCycleUnmodifiedSys r).doseResponseCurve 2 4 x₀ lam :=
      (hrel lam hlam).2.2.2.2.2.1
    rw [h5]; field_simp
  have hf_lim : Filter.Tendsto ((futileCycleUnmodifiedSys r).doseResponseCurve 2 3 x₀)
      Filter.atTop (nhds (T₃ - c * uE)) := by
    refine ((tendsto_const_nhds (x := T₃)).sub hpf_lim).congr'
      ((Filter.eventually_gt_atTop lam₀).mono fun lam hlam ↦ ?_)
    obtain ⟨_, _, _, _, h3, h5, _⟩ := hrel lam hlam
    dsimp only at h3 h5; rw [ha3, mul_zero, add_zero] at h3; linarith
  have hrel1 : ∀ᶠ lam in Filter.atTop, (futileCycleUnmodifiedSys r).doseResponseCurve 2 1 x₀ lam =
      c * (futileCycleUnmodifiedSys r).doseResponseCurve 2 4 x₀ lam /
        (b * (futileCycleUnmodifiedSys r).doseResponseCurve 2 3 x₀ lam) := by
    filter_upwards [Filter.eventually_gt_atTop lam₀] with lam hlam
    obtain ⟨_, _, hx1, _, hx3, _⟩ := hrel lam hlam
    dsimp only at hx1 hx3; simp only [ha3, mul_zero, add_zero] at hx1 hx3; rw [hx1, hx3]
  exact ⟨(RationalReactionSystem.extinctAt_iff _ _ _ _).mpr ⟨hdose, hs_lim⟩,
    futileUnmod_curve1_aacr hr hdose huE_mem.1 h3pos hu_lim hf_lim hrel1,
    (RationalReactionSystem.divergesAt_iff _ _ _ _).mpr ⟨hdose, he_lim⟩,
    futileAdmitsAACRAt_of_tendsto hdose h3pos hf_lim,
    futileAdmitsAACRAt_of_tendsto hdose huE_mem.1 hu_lim,
    futileAdmitsAACRAt_of_tendsto hdose (mul_pos hc huE_mem.1) hpf_lim⟩

/-- Complete steady-state response characterization for input `i = F` (`3`). -/
theorem futileCycleUnmodified_row_F
    {r : FutileCycleRates} (hr : r.IsPositiveUnmodified)
    {x₀ : EuclideanSpace ℝ (Fin 6)} (hx₀ : ∀ k, 0 < x₀ k) :
    let sys := futileCycleUnmodifiedSys r
    let T₁ := ⟪futileAlpha1, x₀⟫_ℝ; let T₂ := ⟪futileAlpha2, x₀⟫_ℝ
    let a := futileA r; let c := futileC r; let uF := futileUnmodLimF r T₁ T₂
    (sys.AdmitsAACRAt 3 0 x₀ ∧
      Filter.Tendsto (sys.doseResponseCurve 3 0 x₀) Filter.atTop (nhds (uF / (a * (T₂ - uF))))) ∧
    sys.ExtinctAt 3 1 x₀ ∧
    (sys.AdmitsAACRAt 3 2 x₀ ∧
      Filter.Tendsto (sys.doseResponseCurve 3 2 x₀) Filter.atTop (nhds (T₂ - uF))) ∧
    sys.DivergesAt 3 3 x₀ ∧
    (sys.AdmitsAACRAt 3 4 x₀ ∧
      Filter.Tendsto (sys.doseResponseCurve 3 4 x₀) Filter.atTop (nhds uF)) ∧
    (sys.AdmitsAACRAt 3 5 x₀ ∧
      Filter.Tendsto (sys.doseResponseCurve 3 5 x₀) Filter.atTop (nhds (c * uF))) := by
  have ha := futileA_pos hr; have hb := futileB_pos hr; have hc := futileC_pos hr
  have hdose := futileCycleUnmodified_hasWellDefinedDoseResponse hr 3 x₀ hx₀
  obtain ⟨lam₀, hrel⟩ := futileCycleUnmodified_doseResponse_relations hr hx₀ 3
  obtain ⟨lamP, hpos⟩ := futileUnmod_curve_pos hr hx₀ 3
  have ha1 : futileAlpha1 3 = 0 := by simp
  have ha2 : futileAlpha2 3 = 0 := by simp
  have ha3 : futileAlpha3 3 = 1 := by simp
  set T₁ := ⟪futileAlpha1, x₀⟫_ℝ; set T₂ := ⟪futileAlpha2, x₀⟫_ℝ; set T₃ := ⟪futileAlpha3, x₀⟫_ℝ
  have hT₁ := inner_pos_of_isPositiveConservationLaw
    (futileCycleUnmodifiedSys_isPositiveConservationLaw_1 r) hx₀
  have hT₂ := inner_pos_of_isPositiveConservationLaw
    (futileCycleUnmodifiedSys_isPositiveConservationLaw_2 r) hx₀
  set a := futileA r; set b := futileB r; set c := futileC r; set uF := futileUnmodLimF r T₁ T₂
  obtain ⟨huF_mem, huF_eq⟩ := futileUnmodLimF_spec hr hT₁ hT₂
  have h2pos : 0 < T₂ - uF := sub_pos.mpr huF_mem.2
  let L0 := max lam₀ (max lamP T₁)
  have hu_bound : ∀ lam > L0,
      (futileCycleUnmodifiedSys r).doseResponseCurve 3 4 x₀ lam ∈ Set.Ioo 0 T₂ ∧
      c * (futileCycleUnmodifiedSys r).doseResponseCurve 3 4 x₀ lam < T₁ := by
    intro lam hlam
    obtain ⟨hu_mem, _, _, _, _, _, hsum⟩ := hrel lam (lt_of_le_of_lt (le_max_left _ _) hlam)
    dsimp only at hu_mem hsum
    simp only [ha1, ha2, ha3, mul_one, mul_zero, add_zero] at hu_mem hsum
    have h2pos' : 0 < T₂ - (futileCycleUnmodifiedSys r).doseResponseCurve 3 4 x₀ lam :=
      sub_pos.mpr (lt_of_lt_of_le hu_mem.2 (min_le_left _ _))
    have h3pos' : 0 < T₃ + lam - c * (futileCycleUnmodifiedSys r).doseResponseCurve 3 4 x₀ lam := by
      have := (lt_div_iff₀ hc).mp (lt_of_lt_of_le hu_mem.2 (min_le_right _ _)); linarith
    have ht1 := div_pos hu_mem.1 (mul_pos ha h2pos')
    have ht2 := div_pos (mul_pos hc hu_mem.1) (mul_pos hb h3pos')
    exact ⟨⟨hu_mem.1, lt_of_lt_of_le hu_mem.2 (min_le_left _ _)⟩, by linarith [hu_mem.1]⟩
  have hf_lim : Filter.Tendsto ((futileCycleUnmodifiedSys r).doseResponseCurve 3 3 x₀)
      Filter.atTop Filter.atTop := by
    refine tendsto_atTop_of_add_const_le (T₃ - T₁)
      ((Filter.eventually_gt_atTop L0).mono fun lam hlam ↦ ?_)
    have hx3 := (hrel lam (lt_of_le_of_lt (le_max_left _ _) hlam)).2.2.2.2.1
    dsimp only at hx3; rw [ha3, mul_one] at hx3; linarith [(hu_bound lam hlam).2]
  have hp_lim : Filter.Tendsto ((futileCycleUnmodifiedSys r).doseResponseCurve 3 1 x₀)
      Filter.atTop (nhds 0) := by
    refine tendsto_zero_of_eq_div_le_atTop T₁ hb hf_lim
      ((Filter.eventually_gt_atTop lamP).mono fun lam hlam ↦ (hpos lam hlam 1).le)
      ((Filter.eventually_gt_atTop L0).mono fun lam hlam ↦ (hu_bound lam hlam).2.le)
      ((Filter.eventually_gt_atTop lam₀).mono fun lam hlam ↦ ?_)
    obtain ⟨_, _, hx1, _, hx3, _⟩ := hrel lam hlam
    dsimp only at hx1 hx3; rw [ha3, mul_one] at hx1 hx3; rw [hx1, hx3]
  have hu_lim : Filter.Tendsto ((futileCycleUnmodifiedSys r).doseResponseCurve 3 4 x₀)
      Filter.atTop (nhds uF) := by
    refine tendsto_of_rat_add_lin_tendsto ha (by positivity) huF_mem huF_eq
      ((Filter.eventually_gt_atTop L0).mono fun lam hlam ↦ (hu_bound lam hlam).1) hp_lim ?_
    filter_upwards [Filter.eventually_gt_atTop lam₀] with lam hlam
    obtain ⟨_, _, hx1, _, _, _, hsum⟩ := hrel lam hlam
    dsimp only at hx1 hsum
    simp only [ha1, ha2, ha3, mul_one, mul_zero, add_zero] at hx1 hsum; linarith
  have hpf_lim := (hu_lim.const_mul c).congr'
    ((Filter.eventually_gt_atTop lam₀).mono fun lam hlam ↦ (hrel lam hlam).2.2.2.2.2.1.symm)
  have he_lim : Filter.Tendsto ((futileCycleUnmodifiedSys r).doseResponseCurve 3 2 x₀)
      Filter.atTop (nhds (T₂ - uF)) := by
    refine ((tendsto_const_nhds (x := T₂)).sub hu_lim).congr'
      ((Filter.eventually_gt_atTop lam₀).mono fun lam hlam ↦ ?_)
    have h2 := (hrel lam hlam).2.2.2.1; dsimp only at h2
    rw [ha2, mul_zero, add_zero] at h2; exact h2.symm
  have hrel0 : ∀ᶠ lam in Filter.atTop, (futileCycleUnmodifiedSys r).doseResponseCurve 3 0 x₀ lam =
      (futileCycleUnmodifiedSys r).doseResponseCurve 3 4 x₀ lam /
        (a * (futileCycleUnmodifiedSys r).doseResponseCurve 3 2 x₀ lam) := by
    filter_upwards [Filter.eventually_gt_atTop lam₀] with lam hlam
    obtain ⟨_, hx0, _, hx2, _⟩ := hrel lam hlam
    dsimp only at hx0 hx2; simp only [ha2, mul_zero, add_zero] at hx0 hx2; rw [hx0, hx2]
  exact ⟨futileUnmod_curve0_aacr hr hdose huF_mem.1 h2pos hu_lim he_lim hrel0,
    (RationalReactionSystem.extinctAt_iff _ _ _ _).mpr ⟨hdose, hp_lim⟩,
    futileAdmitsAACRAt_of_tendsto hdose h2pos he_lim,
    (RationalReactionSystem.divergesAt_iff _ _ _ _).mpr ⟨hdose, hf_lim⟩,
    futileAdmitsAACRAt_of_tendsto hdose huF_mem.1 hu_lim,
    futileAdmitsAACRAt_of_tendsto hdose (mul_pos hc huF_mem.1) hpf_lim⟩

/-- Complete steady-state response characterization for input `i = SE` (`4`). -/
theorem futileCycleUnmodified_row_SE
    {r : FutileCycleRates} (hr : r.IsPositiveUnmodified)
    {x₀ : EuclideanSpace ℝ (Fin 6)} (hx₀ : ∀ k, 0 < x₀ k) :
    let sys := futileCycleUnmodifiedSys r
    let T₃ := ⟪futileAlpha3, x₀⟫_ℝ; let c := futileC r
    sys.ExtinctAt 4 0 x₀ ∧ sys.DivergesAt 4 1 x₀ ∧
    sys.DivergesAt 4 2 x₀ ∧ sys.ExtinctAt 4 3 x₀ ∧
    (sys.AdmitsAACRAt 4 4 x₀ ∧
      Filter.Tendsto (sys.doseResponseCurve 4 4 x₀) Filter.atTop (nhds (T₃ / c))) ∧
    (sys.AdmitsAACRAt 4 5 x₀ ∧
      Filter.Tendsto (sys.doseResponseCurve 4 5 x₀) Filter.atTop (nhds T₃)) := by
  have ha := futileA_pos hr; have hb := futileB_pos hr; have hc := futileC_pos hr
  have hdose := futileCycleUnmodified_hasWellDefinedDoseResponse hr 4 x₀ hx₀
  obtain ⟨lam₀, hrel⟩ := futileCycleUnmodified_doseResponse_relations hr hx₀ 4
  obtain ⟨lamP, hpos⟩ := futileUnmod_curve_pos hr hx₀ 4
  have ha1 : futileAlpha1 4 = 1 := by simp
  have ha2 : futileAlpha2 4 = 1 := by simp
  have ha3 : futileAlpha3 4 = 0 := by simp
  set T₁ := ⟪futileAlpha1, x₀⟫_ℝ; set T₂ := ⟪futileAlpha2, x₀⟫_ℝ; set T₃ := ⟪futileAlpha3, x₀⟫_ℝ
  have hT₃ := inner_pos_of_isPositiveConservationLaw
    (futileCycleUnmodifiedSys_isPositiveConservationLaw_3 r) hx₀
  set a := futileA r; set b := futileB r; set c := futileC r
  let lam₁ : ℝ := max lam₀ (max lamP (T₃ / c))
  have hu_lt_c : ∀ lam > lam₁,
      (futileCycleUnmodifiedSys r).doseResponseCurve 4 4 x₀ lam < T₃ / c := by
    intro lam hlam
    have hu_mem := (hrel lam (lt_of_le_of_lt (le_max_left _ _) hlam)).1
    dsimp only at hu_mem; rw [ha3, mul_zero, add_zero] at hu_mem
    exact lt_of_lt_of_le hu_mem.2 (min_le_right _ _)
  have he_div : Filter.Tendsto ((futileCycleUnmodifiedSys r).doseResponseCurve 4 2 x₀)
      Filter.atTop Filter.atTop := by
    refine tendsto_atTop_of_add_const_le (T₂ - T₃ / c)
      ((Filter.eventually_gt_atTop lam₁).mono fun lam hlam ↦ ?_)
    have hx2 := (hrel lam (lt_of_le_of_lt (le_max_left _ _) hlam)).2.2.2.1
    dsimp only at hx2; rw [ha2, mul_one] at hx2; linarith [hu_lt_c lam hlam]
  have hs_lim : Filter.Tendsto ((futileCycleUnmodifiedSys r).doseResponseCurve 4 0 x₀)
      Filter.atTop (nhds 0) := by
    refine tendsto_zero_of_eq_div_le_atTop (T₃ / c) ha he_div
      ((Filter.eventually_gt_atTop lamP).mono fun lam hlam ↦ (hpos lam hlam 0).le)
      ((Filter.eventually_gt_atTop lam₁).mono fun lam hlam ↦ (hu_lt_c lam hlam).le)
      ((Filter.eventually_gt_atTop lam₀).mono fun lam hlam ↦ ?_)
    obtain ⟨_, hx0, _, hx2, _⟩ := hrel lam hlam
    dsimp only at hx0 hx2; rw [ha2, mul_one] at hx0 hx2; rw [hx0, hx2]
  have hp_div : Filter.Tendsto ((futileCycleUnmodifiedSys r).doseResponseCurve 4 1 x₀)
      Filter.atTop Filter.atTop := by
    obtain ⟨lam₂, hlam₂_mem⟩ := eventually_atTop.1 (hs_lim.eventually (Iio_mem_nhds zero_lt_one))
    refine tendsto_atTop_of_add_const_le (T₁ - 1 - ((1 + c) / c) * T₃)
      ((Filter.eventually_gt_atTop (max lam₁ lam₂)).mono fun lam hlam ↦ ?_)
    have hlam1 : lam₁ < lam := lt_of_le_of_lt (le_max_left _ _) hlam
    have hlam2 : lam₂ ≤ lam := (lt_of_le_of_lt (le_max_right _ _) hlam).le
    obtain ⟨_, hx0, hx1, _, _, _, hsum⟩ := hrel lam (lt_of_le_of_lt (le_max_left _ _) hlam1)
    dsimp only at hx0 hx1 hsum
    simp only [ha1, ha2, ha3, mul_one, mul_zero, add_zero] at hx0 hx1 hsum
    rw [← hx0, ← hx1] at hsum
    have hcu : c * (futileCycleUnmodifiedSys r).doseResponseCurve 4 4 x₀ lam < T₃ := by
      linarith [(lt_div_iff₀ hc).mp (hu_lt_c lam hlam1)]
    have h1c : (1 + c) * (futileCycleUnmodifiedSys r).doseResponseCurve 4 4 x₀ lam <
        ((1 + c) / c) * T₃ := by
      have hc_ne : c ≠ 0 := hc.ne'
      have heq2 : (1 + c) * (futileCycleUnmodifiedSys r).doseResponseCurve 4 4 x₀ lam =
          ((1 + c) / c) * (c * (futileCycleUnmodifiedSys r).doseResponseCurve 4 4 x₀ lam) := by
        field_simp
      rw [heq2]; exact mul_lt_mul_of_pos_left hcu (div_pos (by positivity) hc)
    have hs1 : (futileCycleUnmodifiedSys r).doseResponseCurve 4 0 x₀ lam < 1 := hlam₂_mem lam hlam2
    linarith
  have hf_lim : Filter.Tendsto ((futileCycleUnmodifiedSys r).doseResponseCurve 4 3 x₀)
      Filter.atTop (nhds 0) := by
    refine tendsto_zero_of_eq_div_le_atTop T₃ hb hp_div
      ((Filter.eventually_gt_atTop lamP).mono fun lam hlam ↦ (hpos lam hlam 3).le)
      ((Filter.eventually_gt_atTop lam₁).mono fun lam hlam ↦
        ((lt_div_iff₀ hc).mp (hu_lt_c lam hlam)).le)
      ((Filter.eventually_gt_atTop lam₀).mono fun lam hlam ↦ ?_)
    obtain ⟨hu_mem, _, hx1, _, hx3, _⟩ := hrel lam hlam
    dsimp only at hu_mem hx1 hx3; rw [ha3, mul_zero, add_zero] at hu_mem hx1 hx3
    have hu_ne := hu_mem.1.ne'
    rw [hx1, hx3]; field_simp
  have hpf_lim : Filter.Tendsto ((futileCycleUnmodifiedSys r).doseResponseCurve 4 5 x₀)
      Filter.atTop (nhds T₃) := by
    have hsub := (tendsto_const_nhds (x := T₃)).sub hf_lim; rw [sub_zero] at hsub
    refine hsub.congr' ((Filter.eventually_gt_atTop lam₀).mono fun lam hlam ↦ ?_)
    obtain ⟨_, _, _, _, h3, h5, _⟩ := hrel lam hlam
    dsimp only at h3 h5; rw [ha3, mul_zero, add_zero] at h3; linarith
  have hu_lim : Filter.Tendsto ((futileCycleUnmodifiedSys r).doseResponseCurve 4 4 x₀)
      Filter.atTop (nhds (T₃ / c)) :=
    (futileCycleUnmodified_admitsAACRAt_SE_SE_via_poly hr hx₀).2
  exact ⟨(RationalReactionSystem.extinctAt_iff _ _ _ _).mpr ⟨hdose, hs_lim⟩,
    (RationalReactionSystem.divergesAt_iff _ _ _ _).mpr ⟨hdose, hp_div⟩,
    (RationalReactionSystem.divergesAt_iff _ _ _ _).mpr ⟨hdose, he_div⟩,
    (RationalReactionSystem.extinctAt_iff _ _ _ _).mpr ⟨hdose, hf_lim⟩,
    futileAdmitsAACRAt_of_tendsto hdose (div_pos hT₃ hc) hu_lim,
    futileAdmitsAACRAt_of_tendsto hdose hT₃ hpf_lim⟩

/-- Complete steady-state response characterization for input `i = PF` (`5`). -/
theorem futileCycleUnmodified_row_PF
    {r : FutileCycleRates} (hr : r.IsPositiveUnmodified)
    {x₀ : EuclideanSpace ℝ (Fin 6)} (hx₀ : ∀ k, 0 < x₀ k) :
    let sys := futileCycleUnmodifiedSys r
    let T₂ := ⟪futileAlpha2, x₀⟫_ℝ; let c := futileC r
    sys.DivergesAt 5 0 x₀ ∧ sys.ExtinctAt 5 1 x₀ ∧
    sys.ExtinctAt 5 2 x₀ ∧ sys.DivergesAt 5 3 x₀ ∧
    (sys.AdmitsAACRAt 5 4 x₀ ∧
      Filter.Tendsto (sys.doseResponseCurve 5 4 x₀) Filter.atTop (nhds T₂)) ∧
    (sys.AdmitsAACRAt 5 5 x₀ ∧
      Filter.Tendsto (sys.doseResponseCurve 5 5 x₀) Filter.atTop (nhds (c * T₂))) := by
  have ha := futileA_pos hr; have hb := futileB_pos hr; have hc := futileC_pos hr
  have hdose := futileCycleUnmodified_hasWellDefinedDoseResponse hr 5 x₀ hx₀
  obtain ⟨lam₀, hrel⟩ := futileCycleUnmodified_doseResponse_relations hr hx₀ 5
  obtain ⟨lamP, hpos⟩ := futileUnmod_curve_pos hr hx₀ 5
  have ha1 : futileAlpha1 5 = 1 := by simp
  have ha2 : futileAlpha2 5 = 0 := by simp
  have ha3 : futileAlpha3 5 = 1 := by simp
  set T₁ := ⟪futileAlpha1, x₀⟫_ℝ; set T₂ := ⟪futileAlpha2, x₀⟫_ℝ; set T₃ := ⟪futileAlpha3, x₀⟫_ℝ
  have hT₂ := inner_pos_of_isPositiveConservationLaw
    (futileCycleUnmodifiedSys_isPositiveConservationLaw_2 r) hx₀
  set a := futileA r; set b := futileB r; set c := futileC r
  let lam₁ : ℝ := max lam₀ (max lamP (c * T₂))
  have hu_lt_2 : ∀ lam > lam₁,
      (futileCycleUnmodifiedSys r).doseResponseCurve 5 4 x₀ lam < T₂ := by
    intro lam hlam
    have hu_mem := (hrel lam (lt_of_le_of_lt (le_max_left _ _) hlam)).1
    dsimp only at hu_mem; rw [ha2, mul_zero, add_zero] at hu_mem
    exact lt_of_lt_of_le hu_mem.2 (min_le_left _ _)
  have hf_div : Filter.Tendsto ((futileCycleUnmodifiedSys r).doseResponseCurve 5 3 x₀)
      Filter.atTop Filter.atTop := by
    refine tendsto_atTop_of_add_const_le (T₃ - c * T₂)
      ((Filter.eventually_gt_atTop lam₁).mono fun lam hlam ↦ ?_)
    have hx3 := (hrel lam (lt_of_le_of_lt (le_max_left _ _) hlam)).2.2.2.2.1
    dsimp only at hx3; rw [ha3, mul_one] at hx3
    linarith [mul_le_mul_of_nonneg_left (hu_lt_2 lam hlam).le hc.le]
  have hp_lim : Filter.Tendsto ((futileCycleUnmodifiedSys r).doseResponseCurve 5 1 x₀)
      Filter.atTop (nhds 0) := by
    refine tendsto_zero_of_eq_div_le_atTop (c * T₂) hb hf_div
      ((Filter.eventually_gt_atTop lamP).mono fun lam hlam ↦ (hpos lam hlam 1).le)
      ((Filter.eventually_gt_atTop lam₁).mono fun lam hlam ↦
        (mul_le_mul_of_nonneg_left (hu_lt_2 lam hlam).le hc.le))
      ((Filter.eventually_gt_atTop lam₀).mono fun lam hlam ↦ ?_)
    obtain ⟨_, _, hx1, _, hx3, _⟩ := hrel lam hlam
    dsimp only at hx1 hx3; rw [ha3, mul_one] at hx1 hx3; rw [hx1, hx3]
  have hs_div : Filter.Tendsto ((futileCycleUnmodifiedSys r).doseResponseCurve 5 0 x₀)
      Filter.atTop Filter.atTop := by
    obtain ⟨lam₂, hlam₂_mem⟩ := eventually_atTop.1 (hp_lim.eventually (Iio_mem_nhds zero_lt_one))
    refine tendsto_atTop_of_add_const_le (T₁ - 1 - (1 + c) * T₂)
      ((Filter.eventually_gt_atTop (max lam₁ lam₂)).mono fun lam hlam ↦ ?_)
    have hlam1 : lam₁ < lam := lt_of_le_of_lt (le_max_left _ _) hlam
    have hlam2 : lam₂ ≤ lam := (lt_of_le_of_lt (le_max_right _ _) hlam).le
    obtain ⟨_, hx0, hx1, _, _, _, hsum⟩ := hrel lam (lt_of_le_of_lt (le_max_left _ _) hlam1)
    dsimp only at hx0 hx1 hsum
    simp only [ha1, ha2, ha3, mul_one, mul_zero, add_zero] at hx0 hx1 hsum
    rw [← hx0, ← hx1] at hsum
    have h1c : (1 + c) * (futileCycleUnmodifiedSys r).doseResponseCurve 5 4 x₀ lam <
        (1 + c) * T₂ := mul_lt_mul_of_pos_left (hu_lt_2 lam hlam1) (by positivity)
    have hp1 : (futileCycleUnmodifiedSys r).doseResponseCurve 5 1 x₀ lam < 1 := hlam₂_mem lam hlam2
    linarith
  have he_lim : Filter.Tendsto ((futileCycleUnmodifiedSys r).doseResponseCurve 5 2 x₀)
      Filter.atTop (nhds 0) := by
    refine tendsto_zero_of_eq_div_le_atTop T₂ ha hs_div
      ((Filter.eventually_gt_atTop lamP).mono fun lam hlam ↦ (hpos lam hlam 2).le)
      ((Filter.eventually_gt_atTop lam₁).mono fun lam hlam ↦ (hu_lt_2 lam hlam).le)
      ((Filter.eventually_gt_atTop lam₀).mono fun lam hlam ↦ ?_)
    obtain ⟨hu_mem, hx0, _, hx2, _⟩ := hrel lam hlam
    dsimp only at hu_mem hx0 hx2; rw [ha2, mul_zero, add_zero] at hu_mem hx0 hx2
    have hu_ne := hu_mem.1.ne'
    rw [hx0, hx2]; field_simp
  have hu_lim : Filter.Tendsto ((futileCycleUnmodifiedSys r).doseResponseCurve 5 4 x₀)
      Filter.atTop (nhds T₂) := by
    have hsub := (tendsto_const_nhds (x := T₂)).sub he_lim; rw [sub_zero] at hsub
    refine hsub.congr' ((Filter.eventually_gt_atTop lam₀).mono fun lam hlam ↦ ?_)
    have h2 := (hrel lam hlam).2.2.2.1; dsimp only at h2; rw [ha2, mul_zero, add_zero] at h2
    linarith
  have hpf_lim := (hu_lim.const_mul c).congr'
    ((Filter.eventually_gt_atTop lam₀).mono fun lam hlam ↦ (hrel lam hlam).2.2.2.2.2.1.symm)
  exact ⟨(RationalReactionSystem.divergesAt_iff _ _ _ _).mpr ⟨hdose, hs_div⟩,
    (RationalReactionSystem.extinctAt_iff _ _ _ _).mpr ⟨hdose, hp_lim⟩,
    (RationalReactionSystem.extinctAt_iff _ _ _ _).mpr ⟨hdose, he_lim⟩,
    (RationalReactionSystem.divergesAt_iff _ _ _ _).mpr ⟨hdose, hf_div⟩,
    futileAdmitsAACRAt_of_tendsto hdose hT₂ hu_lim,
    futileAdmitsAACRAt_of_tendsto hdose (mul_pos hc hT₂) hpf_lim⟩

/-- Complete 36-entry steady-state response classification for the unmodified futile cycle across
all input species `i : Fin 6`, output species `j : Fin 6`, positive rate constants `r`, positive
baseline concentrations `x₀`, and all three kinetic parameter regimes. -/
theorem futileCycleUnmodified_table_classification
    {r : FutileCycleRates} (hr : r.IsPositiveUnmodified)
    {x₀ : EuclideanSpace ℝ (Fin 6)} (hx₀ : ∀ k, 0 < x₀ k) :
    let sys := futileCycleUnmodifiedSys r
    let T₁ := ⟪futileAlpha1, x₀⟫_ℝ; let T₂ := ⟪futileAlpha2, x₀⟫_ℝ; let T₃ := ⟪futileAlpha3, x₀⟫_ℝ
    let a := futileA r; let b := futileB r; let c := futileC r
    let uE := futileUnmodLimE r T₁ T₃; let uF := futileUnmodLimF r T₁ T₂
    (∀ i ∈ ({0, 1} : Finset (Fin 6)),
      (sys.AdmitsAACRAt i 4 x₀ ∧
        Filter.Tendsto (sys.doseResponseCurve i 4 x₀) Filter.atTop (nhds (min T₂ (T₃ / c)))) ∧
      (sys.AdmitsAACRAt i 5 x₀ ∧
        Filter.Tendsto (sys.doseResponseCurve i 5 x₀) Filter.atTop (nhds (c * min T₂ (T₃ / c)))) ∧
      (c * T₂ < T₃ → sys.DivergesAt i 0 x₀ ∧
        (sys.AdmitsAACRAt i 1 x₀ ∧
          Filter.Tendsto (sys.doseResponseCurve i 1 x₀) Filter.atTop
            (nhds (c * T₂ / (b * (T₃ - c * T₂))))) ∧
        sys.ExtinctAt i 2 x₀ ∧
        (sys.AdmitsAACRAt i 3 x₀ ∧
          Filter.Tendsto (sys.doseResponseCurve i 3 x₀) Filter.atTop (nhds (T₃ - c * T₂))) ∧
        (sys.AdmitsAACRAt i 4 x₀ ∧
          Filter.Tendsto (sys.doseResponseCurve i 4 x₀) Filter.atTop (nhds T₂)) ∧
        (sys.AdmitsAACRAt i 5 x₀ ∧
          Filter.Tendsto (sys.doseResponseCurve i 5 x₀) Filter.atTop (nhds (c * T₂)))) ∧
      (T₃ < c * T₂ →
        (sys.AdmitsAACRAt i 0 x₀ ∧
          Filter.Tendsto (sys.doseResponseCurve i 0 x₀) Filter.atTop
            (nhds ((T₃ / c) / (a * (T₂ - T₃ / c))))) ∧
        sys.DivergesAt i 1 x₀ ∧
        (sys.AdmitsAACRAt i 2 x₀ ∧
          Filter.Tendsto (sys.doseResponseCurve i 2 x₀) Filter.atTop (nhds (T₂ - T₃ / c))) ∧
        sys.ExtinctAt i 3 x₀ ∧
        (sys.AdmitsAACRAt i 4 x₀ ∧
          Filter.Tendsto (sys.doseResponseCurve i 4 x₀) Filter.atTop (nhds (T₃ / c))) ∧
        (sys.AdmitsAACRAt i 5 x₀ ∧
          Filter.Tendsto (sys.doseResponseCurve i 5 x₀) Filter.atTop (nhds T₃))) ∧
      (c * T₂ = T₃ → sys.DivergesAt i 0 x₀ ∧ sys.DivergesAt i 1 x₀ ∧
        sys.ExtinctAt i 2 x₀ ∧ sys.ExtinctAt i 3 x₀ ∧
        (sys.AdmitsAACRAt i 4 x₀ ∧
          Filter.Tendsto (sys.doseResponseCurve i 4 x₀) Filter.atTop (nhds T₂)) ∧
        (sys.AdmitsAACRAt i 5 x₀ ∧
          Filter.Tendsto (sys.doseResponseCurve i 5 x₀) Filter.atTop (nhds T₃)))) ∧
    (sys.ExtinctAt 2 0 x₀ ∧
      (sys.AdmitsAACRAt 2 1 x₀ ∧
        Filter.Tendsto (sys.doseResponseCurve 2 1 x₀) Filter.atTop
          (nhds (c * uE / (b * (T₃ - c * uE))))) ∧
      sys.DivergesAt 2 2 x₀ ∧
      (sys.AdmitsAACRAt 2 3 x₀ ∧
        Filter.Tendsto (sys.doseResponseCurve 2 3 x₀) Filter.atTop (nhds (T₃ - c * uE))) ∧
      (sys.AdmitsAACRAt 2 4 x₀ ∧
        Filter.Tendsto (sys.doseResponseCurve 2 4 x₀) Filter.atTop (nhds uE)) ∧
      (sys.AdmitsAACRAt 2 5 x₀ ∧
        Filter.Tendsto (sys.doseResponseCurve 2 5 x₀) Filter.atTop (nhds (c * uE)))) ∧
    ((sys.AdmitsAACRAt 3 0 x₀ ∧
        Filter.Tendsto (sys.doseResponseCurve 3 0 x₀) Filter.atTop
          (nhds (uF / (a * (T₂ - uF))))) ∧
      sys.ExtinctAt 3 1 x₀ ∧
      (sys.AdmitsAACRAt 3 2 x₀ ∧
        Filter.Tendsto (sys.doseResponseCurve 3 2 x₀) Filter.atTop (nhds (T₂ - uF))) ∧
      sys.DivergesAt 3 3 x₀ ∧
      (sys.AdmitsAACRAt 3 4 x₀ ∧
        Filter.Tendsto (sys.doseResponseCurve 3 4 x₀) Filter.atTop (nhds uF)) ∧
      (sys.AdmitsAACRAt 3 5 x₀ ∧
        Filter.Tendsto (sys.doseResponseCurve 3 5 x₀) Filter.atTop (nhds (c * uF)))) ∧
    (sys.ExtinctAt 4 0 x₀ ∧ sys.DivergesAt 4 1 x₀ ∧
      sys.DivergesAt 4 2 x₀ ∧ sys.ExtinctAt 4 3 x₀ ∧
      (sys.AdmitsAACRAt 4 4 x₀ ∧
        Filter.Tendsto (sys.doseResponseCurve 4 4 x₀) Filter.atTop (nhds (T₃ / c))) ∧
      (sys.AdmitsAACRAt 4 5 x₀ ∧
        Filter.Tendsto (sys.doseResponseCurve 4 5 x₀) Filter.atTop (nhds T₃))) ∧
    (sys.DivergesAt 5 0 x₀ ∧ sys.ExtinctAt 5 1 x₀ ∧
      sys.ExtinctAt 5 2 x₀ ∧ sys.DivergesAt 5 3 x₀ ∧
      (sys.AdmitsAACRAt 5 4 x₀ ∧
        Filter.Tendsto (sys.doseResponseCurve 5 4 x₀) Filter.atTop (nhds T₂)) ∧
      (sys.AdmitsAACRAt 5 5 x₀ ∧
        Filter.Tendsto (sys.doseResponseCurve 5 5 x₀) Filter.atTop (nhds (c * T₂)))) :=
  ⟨fun _ hi ↦ futileCycleUnmodified_row_S_P hr hx₀ hi,
   futileCycleUnmodified_row_E hr hx₀,
   futileCycleUnmodified_row_F hr hx₀,
   futileCycleUnmodified_row_SE hr hx₀,
   futileCycleUnmodified_row_PF hr hx₀⟩

/-! ### 3. Concrete intended-domain witness across all three regimes -/

/-- Non-degenerate intended-domain witness instantiating `futileCycleUnmodifiedSys` on
`FutileCycleRates.unitUnmodified` (`c = 1`) with three concrete positive equilibria spanning all
three parameter regimes `c * T₂ < T₃`, `T₃ < c * T₂`, and `c * T₂ = T₃`. -/
theorem futileCycleUnmodified_intended_domain_witness :
    let r := FutileCycleRates.unitUnmodified
    let sys := futileCycleUnmodifiedSys r
    let x₁ : EuclideanSpace ℝ (Fin 6) := (WithLp.equiv 2 (Fin 6 → ℝ)).symm ![2, 1, 1, 2, 1, 1]
    let x₂ : EuclideanSpace ℝ (Fin 6) := (WithLp.equiv 2 (Fin 6 → ℝ)).symm ![1, 2, 2, 1, 1, 1]
    let x₃ : EuclideanSpace ℝ (Fin 6) := (WithLp.equiv 2 (Fin 6 → ℝ)).symm ![2, 2, 1, 1, 1, 1]
    r.IsPositiveUnmodified ∧ futileA r = 1 / 2 ∧ futileB r = 1 / 2 ∧ futileC r = 1 ∧
    (∀ j : Fin 6, ¬ sys.AdmitsACR j) ∧
    ((∀ k : Fin 6, 0 < x₁ k) ∧ sys.IsPositiveEquilibrium x₁ ∧
      futileC r * ⟪futileAlpha2, x₁⟫_ℝ < ⟪futileAlpha3, x₁⟫_ℝ ∧
      sys.DivergesAt 0 0 x₁ ∧ sys.AdmitsAACRAt 0 1 x₁ ∧ sys.ExtinctAt 0 2 x₁ ∧
      sys.AdmitsAACRAt 0 3 x₁ ∧ sys.AdmitsAACRAt 0 4 x₁ ∧ sys.AdmitsAACRAt 0 5 x₁) ∧
    ((∀ k : Fin 6, 0 < x₂ k) ∧ sys.IsPositiveEquilibrium x₂ ∧
      ⟪futileAlpha3, x₂⟫_ℝ < futileC r * ⟪futileAlpha2, x₂⟫_ℝ ∧
      sys.AdmitsAACRAt 0 0 x₂ ∧ sys.DivergesAt 0 1 x₂ ∧ sys.AdmitsAACRAt 0 2 x₂ ∧
      sys.ExtinctAt 0 3 x₂ ∧ sys.AdmitsAACRAt 0 4 x₂ ∧ sys.AdmitsAACRAt 0 5 x₂) ∧
    ((∀ k : Fin 6, 0 < x₃ k) ∧ sys.IsPositiveEquilibrium x₃ ∧
      futileC r * ⟪futileAlpha2, x₃⟫_ℝ = ⟪futileAlpha3, x₃⟫_ℝ ∧
      sys.DivergesAt 0 0 x₃ ∧ sys.DivergesAt 0 1 x₃ ∧ sys.ExtinctAt 0 2 x₃ ∧
      sys.ExtinctAt 0 3 x₃ ∧ sys.AdmitsAACRAt 0 4 x₃ ∧ sys.AdmitsAACRAt 0 5 x₃ ∧
      sys.AdmitsAACRAt 2 4 x₃ ∧ sys.AdmitsAACRAt 4 4 x₃ ∧
      0 < sys.doseResponseCurve 0 4 x₃ 1 ∧ sys.doseResponseCurve 0 4 x₃ 1 < 2) := by
  intro r sys x₁ x₂ x₃
  have hr : r.IsPositiveUnmodified := FutileCycleRates.unitUnmodified_isPositiveUnmodified
  have ha : futileA r = 1 / 2 := by
    rw [futileA_def]; change (1 : ℝ) / (1 + 1) = 1 / 2; norm_num
  have hb : futileB r = 1 / 2 := by
    rw [futileB_def]; change (1 : ℝ) / (1 + 1) = 1 / 2; norm_num
  have hc : futileC r = 1 := by
    rw [futileC_def]; change (1 : ℝ) / 1 = 1; norm_num
  have hx₁_pos : ∀ k : Fin 6, 0 < x₁ k := fun k ↦ by fin_cases k <;> norm_num [x₁]
  have hx₂_pos : ∀ k : Fin 6, 0 < x₂ k := fun k ↦ by fin_cases k <;> norm_num [x₂]
  have hx₃_pos : ∀ k : Fin 6, 0 < x₃ k := fun k ↦ by fin_cases k <;> norm_num [x₃]
  have hx₁_eq : sys.IsPositiveEquilibrium x₁ :=
    (futileCycleUnmodified_positiveEquilibrium_iff hr x₁).mpr (by
      rw [ha, hb, hc]; refine ⟨by norm_num [x₁], by norm_num [x₁], by norm_num [x₁], ?_, ?_, ?_⟩ <;>
        norm_num [x₁])
  have hx₂_eq : sys.IsPositiveEquilibrium x₂ :=
    (futileCycleUnmodified_positiveEquilibrium_iff hr x₂).mpr (by
      rw [ha, hb, hc]; refine ⟨by norm_num [x₂], by norm_num [x₂], by norm_num [x₂], ?_, ?_, ?_⟩ <;>
        norm_num [x₂])
  have hx₃_eq : sys.IsPositiveEquilibrium x₃ :=
    (futileCycleUnmodified_positiveEquilibrium_iff hr x₃).mpr (by
      rw [ha, hb, hc]; refine ⟨by norm_num [x₃], by norm_num [x₃], by norm_num [x₃], ?_, ?_, ?_⟩ <;>
        norm_num [x₃])
  have hreg₁ : futileC r * ⟪futileAlpha2, x₁⟫_ℝ < ⟪futileAlpha3, x₁⟫_ℝ := by
    rw [inner_futileAlpha2, inner_futileAlpha3, hc]; norm_num [x₁]
  have hreg₂ : ⟪futileAlpha3, x₂⟫_ℝ < futileC r * ⟪futileAlpha2, x₂⟫_ℝ := by
    rw [inner_futileAlpha2, inner_futileAlpha3, hc]; norm_num [x₂]
  have hreg₃ : futileC r * ⟪futileAlpha2, x₃⟫_ℝ = ⟪futileAlpha3, x₃⟫_ℝ := by
    rw [inner_futileAlpha2, inner_futileAlpha3, hc]; norm_num [x₃]
  have ht₁ := futileCycleUnmodified_table_classification hr hx₁_pos
  have ht₂ := futileCycleUnmodified_table_classification hr hx₂_pos
  have ht₃ := futileCycleUnmodified_table_classification hr hx₃_pos
  have hr₁ := (ht₁.1 0 (by simp)).2.2.1 hreg₁
  have hr₂ := (ht₂.1 0 (by simp)).2.2.2.1 hreg₂
  have hr₃ := (ht₃.1 0 (by simp)).2.2.2.2 hreg₃
  have hT₁' : 0 < ⟪futileAlpha1, x₃ + (1 : ℝ) • eUnit 0⟫_ℝ :=
    futile_inner_add_eUnit_pos (futileCycleUnmodifiedSys_isPositiveConservationLaw_1 r).2.1
      (inner_pos_of_isPositiveConservationLaw
        (futileCycleUnmodifiedSys_isPositiveConservationLaw_1 r) hx₃_pos) 0 zero_le_one
  have hT₂' : 0 < ⟪futileAlpha2, x₃ + (1 : ℝ) • eUnit 0⟫_ℝ :=
    futile_inner_add_eUnit_pos (futileCycleUnmodifiedSys_isPositiveConservationLaw_2 r).2.1
      (inner_pos_of_isPositiveConservationLaw
        (futileCycleUnmodifiedSys_isPositiveConservationLaw_2 r) hx₃_pos) 0 zero_le_one
  have hT₃' : 0 < ⟪futileAlpha3, x₃ + (1 : ℝ) • eUnit 0⟫_ℝ :=
    futile_inner_add_eUnit_pos (futileCycleUnmodifiedSys_isPositiveConservationLaw_3 r).2.1
      (inner_pos_of_isPositiveConservationLaw
        (futileCycleUnmodifiedSys_isPositiveConservationLaw_3 r) hx₃_pos) 0 zero_le_one
  obtain ⟨y, ⟨hy_eq, hy_mem⟩, hy_uniq⟩ :=
    futileCycleUnmodified_unique_posEquilibrium_of_pos hr hT₁' hT₂' hT₃'
  have hy_curve : sys.doseResponseCurve 0 4 x₃ 1 = y 4 :=
    sys.doseResponseCurve_eq_of_unique hy_eq hy_mem fun z hz1 hz2 ↦ hy_uniq z ⟨hz1, hz2⟩
  have hy_mem_Ioo := ((futileCycleUnmodified_positiveEquilibrium_on_class_iff hr hy_mem).mp hy_eq).1
  have hy_lt2 : y 4 < 2 := by
    have h2 : ⟪futileAlpha2, x₃ + (1 : ℝ) • eUnit 0⟫_ℝ = 2 := by
      rw [inner_add_right, inner_smul_right, inner_eUnit_right, inner_futileAlpha2]
      norm_num [x₃, futileAlpha2_apply]
    linarith [lt_of_lt_of_le hy_mem_Ioo.2 (min_le_left _ _)]
  exact ⟨hr, ha, hb, hc, fun j ↦ futileCycleUnmodified_not_admitsACR hr j,
    ⟨hx₁_pos, hx₁_eq, hreg₁, hr₁.1, hr₁.2.1.1, hr₁.2.2.1, hr₁.2.2.2.1.1,
      hr₁.2.2.2.2.1.1, hr₁.2.2.2.2.2.1⟩,
    ⟨hx₂_pos, hx₂_eq, hreg₂, hr₂.1.1, hr₂.2.1, hr₂.2.2.1.1, hr₂.2.2.2.1,
      hr₂.2.2.2.2.1.1, hr₂.2.2.2.2.2.1⟩,
    ⟨hx₃_pos, hx₃_eq, hreg₃, hr₃.1, hr₃.2.1, hr₃.2.2.1, hr₃.2.2.2.1,
      hr₃.2.2.2.2.1.1, hr₃.2.2.2.2.2.1, ht₃.2.1.2.2.2.2.1.1, ht₃.2.2.2.1.2.2.2.2.1.1,
      hy_curve ▸ hy_mem_Ioo.1, hy_curve ▸ hy_lt2⟩⟩

end Papers.arxiv_2505_21900
