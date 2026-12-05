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

public import Papers.arxiv_2505_21900.FutileCycleDefs

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Unmodified Futile Cycle: Positive Equilibria, Well-Definedness, and Polynomial Criteria

This module establishes the steady-state parameterization, existence and uniqueness of positive
equilibria in every positive conservation-law class, global well-definedness of dose-response
curves, absence of exact ACR, unconditional structural aACR consequences, and reduced-polynomial
aACR criteria for the six-species unmodified phosphorylation--dephosphorylation futile cycle from
Hong, Rojas La Luz, and Craciun, *Asymptotic Robustness in Biochemical Systems*
(`arXiv:2505.21900`), under standard Lean axioms.

## Main declarations

- `futileA_pos`, `futileB_pos`, `futileC_pos`, `futile_inner_add_eUnit_pos`,
  `futileAdmitsAACRAt_of_tendsto`: shared positivity and asymptotic limit wrappers.
- `futileCycleUnmodified_positiveEquilibrium_iff`,
  `futileCycleUnmodified_positiveEquilibrium_on_class_iff`,
  `futileCycleUnmodified_existsUnique_root`,
  `futileCycleUnmodified_unique_posEquilibrium_of_pos`,
  `futileCycleUnmodified_hasWellDefinedDoseResponse`, `futileCycleUnmodified_not_admitsACR`:
  exact equilibrium parameterization, global dose-response existence/uniqueness, and non-ACR.
- `futileCycleUnmodified_exists_admitsAACRAt_T1_uncond`,
  `futileCycleUnmodified_exists_admitsAACRAt_T2_uncond`,
  `futileCycleUnmodified_exists_admitsAACRAt_T3_uncond`: unconditional conservation-law aACR
  corollaries.
- `futileCycleUnmodified_doseResponse_relations`, `futileCycleUnmodified_E_poly_identity`,
  `futileCycleUnmodified_admitsAACRAt_S_P_SE_via_poly`,
  `futileCycleUnmodified_admitsAACRAt_E_SE_via_poly`,
  `futileCycleUnmodified_admitsAACRAt_E_F_via_poly`,
  `futileCycleUnmodified_admitsAACRAt_SE_SE_via_poly`: reduced-polynomial derivations of aACR
  limits.
- `futileUnmodLimE`, `futileUnmodLimE_spec`, `futileUnmodLimF`, `futileUnmodLimF_spec`:
  explicit quadratic root formulas for `[SE]` limits under `E(0) → ∞` and `F(0) → ∞`.

## Source correspondence

From `supp_arXiv_251031.tex`:
- Section 2.1.1 (lines 284--395): steady-state parameterization, polynomial derivations (applying
  Lemma 5.4 and Theorem 5.6), and limiting concentrations for the unmodified futile cycle.

From `main_arXiv_251031.tex`:
- Section 6 (lines 752--762): absence of exact ACR (`futileCycleUnmodified_not_admitsACR`).

## Formalization Notes

None.
-/

public section

open Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace Papers.arxiv_2505_21900

attribute [local simp] ChemicalReactionNetwork.mem_complexes_source
/-! ### 1. Positivity, limit, and quadratic root helpers -/

/-- Under `IsPositiveUnmodified`, the kinase affinity ratio `futileA r` is strictly positive. -/
theorem futileA_pos {r : FutileCycleRates} (hr : r.IsPositiveUnmodified) : 0 < futileA r := by
  obtain ⟨hk1, hkm1, hk2, _⟩ := hr
  rw [futileA_def]
  positivity

/-- Under `IsPositiveUnmodified`, the phosphatase affinity ratio `futileB r` is strictly
positive. -/
theorem futileB_pos {r : FutileCycleRates} (hr : r.IsPositiveUnmodified) : 0 < futileB r := by
  obtain ⟨_, _, _, hk3, hkm3, hk4, _⟩ := hr
  rw [futileB_def]
  positivity

/-- Under `IsPositiveUnmodified`, the catalytic turnover ratio `futileC r` is strictly positive. -/
theorem futileC_pos {r : FutileCycleRates} (hr : r.IsPositiveUnmodified) : 0 < futileC r := by
  obtain ⟨_, _, hk2, _, _, hk4, _⟩ := hr
  rw [futileC_def]
  positivity

/-- Adding a nonnegative multiple `lam • eUnit i` preserves strict positivity of a nonnegative
conservation-law inner product. -/
theorem futile_inner_add_eUnit_pos
    {α x₀ : EuclideanSpace ℝ (Fin 6)} (hα : ∀ k, 0 ≤ α k) (hx₀ : 0 < ⟪α, x₀⟫_ℝ)
    (i : Fin 6) {lam : ℝ} (hlam : 0 ≤ lam) : 0 < ⟪α, x₀ + lam • eUnit i⟫_ℝ := by
  rw [inner_add_right, inner_smul_right, inner_eUnit_right]
  linarith [mul_nonneg hlam (hα i)]

/-- Package well-definedness and convergence to a positive limit `L > 0` into `AdmitsAACRAt`
together with the limit statement. -/
theorem futileAdmitsAACRAt_of_tendsto {n : ℕ} {sys : RationalReactionSystem n}
    {i j : Fin n} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hdose : sys.HasWellDefinedDoseResponseAt i x₀) {L : ℝ} (hL : 0 < L)
    (hlim : Filter.Tendsto (sys.doseResponseCurve i j x₀) Filter.atTop (nhds L)) :
    sys.AdmitsAACRAt i j x₀ ∧ Filter.Tendsto (sys.doseResponseCurve i j x₀) Filter.atTop (nhds L) :=
  ⟨(sys.admitsAACRAt_iff i j x₀).mpr ⟨hdose, L, hL, hlim⟩, hlim⟩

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

private lemma negQuadRoot_eq_sub {A B D : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hdisc : 0 ≤ B ^ 2 - 4 * A * D) :
    2 * D / (B + Real.sqrt (B ^ 2 - 4 * A * D)) =
      (B - Real.sqrt (B ^ 2 - 4 * A * D)) / (2 * A) := by
  have hden : 0 < B + Real.sqrt (B ^ 2 - 4 * A * D) := by positivity
  set s := Real.sqrt (B ^ 2 - 4 * A * D)
  have hsq : s ^ 2 = B ^ 2 - 4 * A * D := Real.sq_sqrt hdisc
  rw [div_eq_div_iff hden.ne' (by positivity)]
  linear_combination hsq

private lemma negQuadRoot_spec {A B D : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hdisc : 0 ≤ B ^ 2 - 4 * A * D) :
    let u := 2 * D / (B + Real.sqrt (B ^ 2 - 4 * A * D))
    A * u ^ 2 - B * u + D = 0 := by
  intro u
  rw [show u = (B - Real.sqrt (B ^ 2 - 4 * A * D)) / (2 * A) from
    negQuadRoot_eq_sub hA hB hdisc]
  set s := Real.sqrt (B ^ 2 - 4 * A * D)
  have hsq : s ^ 2 = B ^ 2 - 4 * A * D := Real.sq_sqrt hdisc
  field_simp
  linear_combination hsq

private lemma negQuadRoot_lt {A B D u₀ : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hdisc : 0 ≤ B ^ 2 - 4 * A * D) (hu₀ : A * u₀ ^ 2 - B * u₀ + D < 0) :
    2 * D / (B + Real.sqrt (B ^ 2 - 4 * A * D)) < u₀ := by
  set u := 2 * D / (B + Real.sqrt (B ^ 2 - 4 * A * D))
  have hsub := negQuadRoot_eq_sub hA hB hdisc
  have hroot := negQuadRoot_spec hA hB hdisc
  have hlin : 2 * A * u - B = -Real.sqrt (B ^ 2 - 4 * A * D) := by
    dsimp [u]; rw [hsub]; field_simp; ring
  have hid : A * u₀ ^ 2 - B * u₀ + D = A * (u₀ - u) ^ 2 + (2 * A * u - B) * (u₀ - u) := by
    dsimp only at hroot
    change A * u ^ 2 - B * u + D = 0 at hroot
    linear_combination hroot
  by_contra hle; push Not at hle
  have h1 : 0 ≤ A * (u₀ - u) ^ 2 := mul_nonneg hA.le (sq_nonneg _)
  have h2 : 0 ≤ (2 * A * u - B) * (u₀ - u) := by
    rw [hlin]
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (Real.sqrt_nonneg _)) (sub_nonpos.mpr hle)
  linarith

/-! ### 2. Positive equilibria, dose-response well-definedness, and non-ACR -/

/-- Characterization of positive equilibria of `futileCycleUnmodifiedSys r` in terms of `x 4`
(`[SE]`), `x 2` (`[E]`), and `x 3` (`[F]`). -/
theorem futileCycleUnmodified_positiveEquilibrium_iff
    {r : FutileCycleRates} (hr : r.IsPositiveUnmodified) (x : EuclideanSpace ℝ (Fin 6)) :
    (futileCycleUnmodifiedSys r).IsPositiveEquilibrium x ↔
      0 < x 4 ∧ 0 < x 2 ∧ 0 < x 3 ∧ x 0 = x 4 / (futileA r * x 2) ∧
        x 1 = (futileC r * x 4) / (futileB r * x 3) ∧ x 5 = futileC r * x 4 := by
  have ha := futileA_pos hr; have hb := futileB_pos hr; have hc := futileC_pos hr
  obtain ⟨hk1, hkm1, hk2, hk3, hkm3, hk4, _⟩ := hr
  obtain ⟨c0, c1, c2, c3, c4, c5⟩ := futileCycleUnmodifiedCRN_massActionRHS_coords r x
  rw [futileCycleUnmodifiedSys_def,
    ChemicalReactionNetwork.isPositiveEquilibrium_toRationalReactionSystem_iff]
  constructor
  · rintro ⟨hx_pos, hx_rhs⟩
    have hc_eq : ∀ j : Fin 6,
        futileCycleUnmodifiedCRN.massActionRHS (futileCycleUnmodifiedRates r) x j = 0 :=
      fun j ↦ congr_arg (fun v : EuclideanSpace ℝ (Fin 6) ↦ v j) hx_rhs
    have h0 : -r.k1 * x 0 * x 2 + r.km1 * x 4 + r.k4 * x 5 = 0 := c0.symm.trans (hc_eq 0)
    have h2 : -r.k1 * x 0 * x 2 + (r.km1 + r.k2) * x 4 = 0 := c2.symm.trans (hc_eq 2)
    have h3 : -r.k3 * x 1 * x 3 + (r.km3 + r.k4) * x 5 = 0 := c3.symm.trans (hc_eq 3)
    have hx5 : x 5 = futileC r * x 4 := by rw [futileC_def]; field_simp; linarith
    have hx0 : x 0 = x 4 / (futileA r * x 2) := by
      rw [futileA_def]; have : x 2 ≠ 0 := (hx_pos 2).ne'; field_simp; linarith
    have hx5' : r.k4 * x 5 = r.k2 * x 4 := by linarith
    have hx1 : x 1 = (futileC r * x 4) / (futileB r * x 3) := by
      rw [futileB_def, futileC_def]; have : x 3 ≠ 0 := (hx_pos 3).ne'
      field_simp; linear_combination -r.k4 * h3 + (r.km3 + r.k4) * hx5'
    exact ⟨hx_pos 4, hx_pos 2, hx_pos 3, hx0, hx1, hx5⟩
  · rintro ⟨hx4, hx2, hx3, hx0, hx1, hx5⟩
    refine ⟨fun k ↦ ?_, ?_⟩
    · fin_cases k
      · change 0 < x 0; rw [hx0]; positivity
      · change 0 < x 1; rw [hx1]; positivity
      · exact hx2
      · exact hx3
      · exact hx4
      · change 0 < x 5; rw [hx5]; positivity
    · ext j; fin_cases j
      · change futileCycleUnmodifiedCRN.massActionRHS (futileCycleUnmodifiedRates r) x 0 = 0
        rw [c0, hx0, hx5, futileA_def, futileC_def]; field_simp; ring
      · change futileCycleUnmodifiedCRN.massActionRHS (futileCycleUnmodifiedRates r) x 1 = 0
        rw [c1, hx1, hx5, futileB_def, futileC_def]; field_simp; ring
      · change futileCycleUnmodifiedCRN.massActionRHS (futileCycleUnmodifiedRates r) x 2 = 0
        rw [c2, hx0, futileA_def]; field_simp; ring
      · change futileCycleUnmodifiedCRN.massActionRHS (futileCycleUnmodifiedRates r) x 3 = 0
        rw [c3, hx1, hx5, futileB_def, futileC_def]; field_simp; ring
      · change futileCycleUnmodifiedCRN.massActionRHS (futileCycleUnmodifiedRates r) x 4 = 0
        rw [c4, hx0, futileA_def]; field_simp; ring
      · change futileCycleUnmodifiedCRN.massActionRHS (futileCycleUnmodifiedRates r) x 5 = 0
        rw [c5, hx1, hx5, futileB_def, futileC_def]; field_simp; ring

/-- Characterization of positive equilibria of `futileCycleUnmodifiedSys r` inside the
stoichiometric compatibility class of `x₀` in terms of `u = x 4 ∈ (0, min T₂ (T₃ / c))`. -/
theorem futileCycleUnmodified_positiveEquilibrium_on_class_iff
    {r : FutileCycleRates} (hr : r.IsPositiveUnmodified) {x₀ x : EuclideanSpace ℝ (Fin 6)}
    (hx : x ∈ (futileCycleUnmodifiedSys r).stoichiometricCompatibilityClass x₀) :
    let T₁ := ⟪futileAlpha1, x₀⟫_ℝ
    let T₂ := ⟪futileAlpha2, x₀⟫_ℝ
    let T₃ := ⟪futileAlpha3, x₀⟫_ℝ
    let a := futileA r; let b := futileB r; let c := futileC r
    (futileCycleUnmodifiedSys r).IsPositiveEquilibrium x ↔
      x 4 ∈ Set.Ioo 0 (min T₂ (T₃ / c)) ∧ x 0 = x 4 / (a * (T₂ - x 4)) ∧
        x 1 = (c * x 4) / (b * (T₃ - c * x 4)) ∧ x 2 = T₂ - x 4 ∧
        x 3 = T₃ - c * x 4 ∧ x 5 = c * x 4 ∧
        x 4 / (a * (T₂ - x 4)) + (c * x 4) / (b * (T₃ - c * x 4)) + (1 + c) * x 4 = T₁ := by
  have hc := futileC_pos hr
  obtain ⟨h1, h2, h3⟩ :=
    (futileCycleUnmodified_mem_stoichiometricCompatibilityClass_iff r x₀ x).mp hx
  rw [inner_futileAlpha1] at h1; rw [inner_futileAlpha2] at h2; rw [inner_futileAlpha3] at h3
  rw [futileCycleUnmodified_positiveEquilibrium_iff hr x]
  constructor
  · rintro ⟨hx4, hx2, hx3, hx0, hx1, hx5⟩
    have hx2_eq : x 2 = ⟪futileAlpha2, x₀⟫_ℝ - x 4 := by linarith
    have hx3_eq : x 3 = ⟪futileAlpha3, x₀⟫_ℝ - futileC r * x 4 := by linarith
    have hlt2 : x 4 < ⟪futileAlpha2, x₀⟫_ℝ := by linarith
    have hlt3 : x 4 < ⟪futileAlpha3, x₀⟫_ℝ / futileC r := by rw [lt_div_iff₀ hc]; linarith
    have hx0_eq : x 0 = x 4 / (futileA r * (⟪futileAlpha2, x₀⟫_ℝ - x 4)) := by rw [hx0, hx2_eq]
    have hx1_eq : x 1 =
        (futileC r * x 4) / (futileB r * (⟪futileAlpha3, x₀⟫_ℝ - futileC r * x 4)) := by
      rw [hx1, hx3_eq]
    refine ⟨⟨hx4, lt_min hlt2 hlt3⟩, hx0_eq, hx1_eq, hx2_eq, hx3_eq, hx5, ?_⟩
    rw [← hx0_eq, ← hx1_eq]; linarith
  · rintro ⟨⟨hx4, hx_lt⟩, hx0, hx1, hx2, hx3, hx5, _⟩
    have hx2_pos : 0 < x 2 := by linarith [lt_of_lt_of_le hx_lt (min_le_left _ _)]
    have hx3_pos : 0 < x 3 := by
      have hlt3 := (lt_div_iff₀ hc).mp (lt_of_lt_of_le hx_lt (min_le_right _ _)); linarith
    exact ⟨hx4, hx2_pos, hx3_pos, by rw [hx0, hx2], by rw [hx1, hx3], hx5⟩

private lemma div_pos_gt_of_le {k T₁ T num gap : ℝ} (hk : 0 < k) (hT₁ : 0 < T₁) (hT : 0 < T)
    (hnum : T / 2 ≤ num) (hgap : gap ≤ T / (2 * (k * T₁ + 1))) (hgap_pos : 0 < gap) :
    T₁ < num / (k * gap) := by
  rw [lt_div_iff₀ (mul_pos hk hgap_pos)]
  have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgap hk.le) hT₁.le
  have heq : T₁ * (k * (T / (2 * (k * T₁ + 1)))) = (k * T₁ / (k * T₁ + 1)) * (T / 2) := by
    field_simp
  have hlt1 : k * T₁ / (k * T₁ + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
  nlinarith

/-- Existence and uniqueness of the positive steady-state parameter `u = [SE]` in
`(0, min T₂ (T₃ / c))` for any positive conservation totals `T₁, T₂, T₃ > 0`. -/
theorem futileCycleUnmodified_existsUnique_root
    {r : FutileCycleRates} (hr : r.IsPositiveUnmodified) {T₁ T₂ T₃ : ℝ}
    (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hT₃ : 0 < T₃) :
    ∃! u : ℝ, u ∈ Set.Ioo 0 (min T₂ (T₃ / futileC r)) ∧
      u / (futileA r * (T₂ - u)) + (futileC r * u) / (futileB r * (T₃ - futileC r * u)) +
        (1 + futileC r) * u = T₁ := by
  have ha := futileA_pos hr; have hb := futileB_pos hr; have hc := futileC_pos hr
  set a := futileA r; set b := futileB r; set c := futileC r
  let uMax : ℝ := min T₂ (T₃ / c)
  have huMax_pos : 0 < uMax := lt_min hT₂ (div_pos hT₃ hc)
  let g : ℝ → ℝ := fun u ↦ u / (a * (T₂ - u)) + (c * u) / (b * (T₃ - c * u)) + (1 + c) * u
  have hden2 : ∀ u < uMax, 0 < T₂ - u := fun u hu ↦
    by linarith [lt_of_lt_of_le hu (min_le_left T₂ (T₃ / c))]
  have hden3 : ∀ u < uMax, 0 < T₃ - c * u := fun u hu ↦ by
    have := (lt_div_iff₀ hc).mp (lt_of_lt_of_le hu (min_le_right T₂ (T₃ / c))); linarith
  have hg_cont : ContinuousOn g (Set.Ioo 0 uMax) := ContinuousOn.add (ContinuousOn.add
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun u hu ↦ (mul_pos ha (hden2 u hu.2)).ne')
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun u hu ↦ (mul_pos hb (hden3 u hu.2)).ne'))
    (by fun_prop)
  let δ : ℝ := min (uMax / 2) (min (T₂ / (2 * (a * T₁ + 1))) (T₃ / (2 * c * (b * T₁ + 1))))
  have hδ1 : 0 < uMax / 2 := by positivity
  have hδ2 : 0 < T₂ / (2 * (a * T₁ + 1)) := by positivity
  have hδ3 : 0 < T₃ / (2 * c * (b * T₁ + 1)) := by positivity
  have hδ_pos : 0 < δ := lt_min hδ1 (lt_min hδ2 hδ3)
  let uR : ℝ := uMax - δ
  have huR_half : uMax / 2 ≤ uR := by
    linarith [min_le_left (uMax / 2) (min (T₂ / (2 * (a * T₁ + 1))) (T₃ / (2 * c * (b * T₁ + 1))))]
  have huR_pos : 0 < uR := lt_of_lt_of_le hδ1 huR_half
  have huR_lt : uR < uMax := by linarith
  have hgR_gt : T₁ < g uR := by
    have h2pos := hden2 uR huR_lt; have h3pos := hden3 uR huR_lt
    have ht1 : 0 < uR / (a * (T₂ - uR)) := by positivity
    have ht2 : 0 < (c * uR) / (b * (T₃ - c * uR)) := by positivity
    have ht3 : 0 < (1 + c) * uR := by positivity
    rcases le_total T₂ (T₃ / c) with hle | hle
    · have huMax_eq : uMax = T₂ := min_eq_left hle
      have hgap : T₂ - uR ≤ T₂ / (2 * (a * T₁ + 1)) := by
        have h1 : δ ≤ T₂ / (2 * (a * T₁ + 1)) := le_trans (min_le_right _ _) (min_le_left _ _)
        dsimp [uR]; linarith
      have hdiv := div_pos_gt_of_le ha hT₁ hT₂ (by simpa [huMax_eq] using huR_half) hgap h2pos
      dsimp [g] at ht2 ht3 ⊢; linarith
    · have huMax_eq : uMax = T₃ / c := min_eq_right hle
      have hgap : T₃ - c * uR ≤ T₃ / (2 * (b * T₁ + 1)) := by
        have h1 : δ ≤ T₃ / (2 * c * (b * T₁ + 1)) :=
          le_trans (min_le_right _ _) (min_le_right _ _)
        have hmul := mul_le_mul_of_nonneg_left h1 hc.le
        have heq : c * (T₃ / (2 * c * (b * T₁ + 1))) = T₃ / (2 * (b * T₁ + 1)) := by
          field_simp
        have hcu : c * uMax = T₃ := by rw [huMax_eq]; field_simp
        dsimp [uR]; linarith
      have hcuR_ge : T₃ / 2 ≤ c * uR := by
        have hmul := mul_le_mul_of_nonneg_left huR_half hc.le
        have heq : c * (uMax / 2) = T₃ / 2 := by rw [huMax_eq]; field_simp
        linarith
      have hdiv := div_pos_gt_of_le hb hT₁ hT₃ hcuR_ge hgap h3pos
      dsimp [g] at ht1 ht3 ⊢; linarith
  let K : ℝ := 1 / (a * (T₂ / 2)) + c / (b * (T₃ / 2)) + (1 + c)
  have hK : 0 < K := by positivity
  let uL : ℝ := min (uR / 2) (T₁ / (2 * K))
  have huL1 : 0 < uR / 2 := by positivity
  have huL2 : 0 < T₁ / (2 * K) := by positivity
  have huL_pos : 0 < uL := lt_min huL1 huL2
  have huLR : uL < uR := lt_of_le_of_lt (min_le_left _ _) (half_lt_self huR_pos)
  have huL_lt : uL < uMax := lt_trans huLR huR_lt
  have hgL_lt : g uL < T₁ := by
    have huL_half : uL ≤ uMax / 2 := by linarith [min_le_left (uR / 2) (T₁ / (2 * K))]
    have h2ge : T₂ / 2 ≤ T₂ - uL := by linarith [min_le_left T₂ (T₃ / c)]
    have h3ge : T₃ / 2 ≤ T₃ - c * uL := by
      have h1 : uL ≤ (T₃ / c) / 2 := by linarith [min_le_right T₂ (T₃ / c)]
      have h2 := mul_le_mul_of_nonneg_left h1 hc.le
      have h3 : c * ((T₃ / c) / 2) = T₃ / 2 := by field_simp
      linarith
    have h2half : 0 < a * (T₂ / 2) := by positivity
    have h3half : 0 < b * (T₃ / 2) := by positivity
    have ht1 : uL / (a * (T₂ - uL)) ≤ (1 / (a * (T₂ / 2))) * uL := by
      rw [div_eq_mul_one_div uL, mul_comm uL]
      exact mul_le_mul_of_nonneg_right
        (one_div_le_one_div_of_le h2half (mul_le_mul_of_nonneg_left h2ge ha.le)) huL_pos.le
    have ht2 : (c * uL) / (b * (T₃ - c * uL)) ≤ (c / (b * (T₃ / 2))) * uL := by
      rw [div_eq_mul_one_div (c * uL), div_eq_mul_one_div c, mul_assoc c uL, mul_comm uL,
        ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (one_div_le_one_div_of_le h3half (mul_le_mul_of_nonneg_left h3ge hb.le)) hc.le)
        huL_pos.le
    have hKu : K * uL ≤ T₁ / 2 := by
      have : K * (T₁ / (2 * K)) = T₁ / 2 := by field_simp
      nlinarith [min_le_right (uR / 2) (T₁ / (2 * K))]
    dsimp [g, K] at ht1 ht2 hKu ⊢; linarith
  have hIcc_sub : Set.Icc uL uR ⊆ Set.Ioo 0 uMax :=
    fun u ⟨h1, h2⟩ ↦ ⟨lt_of_lt_of_le huL_pos h1, lt_of_le_of_lt h2 huR_lt⟩
  obtain ⟨u, hu_icc, hu_root⟩ :=
    intermediate_value_Icc huLR.le (hg_cont.mono hIcc_sub) ⟨hgL_lt.le, hgR_gt.le⟩
  refine ⟨u, ⟨hIcc_sub hu_icc, hu_root⟩, fun v ⟨hv_mem, hv_root⟩ ↦ ?_⟩
  have hstrict : StrictMonoOn g (Set.Ioo 0 uMax) := by
    intro w₁ ⟨_, hw₁_lt⟩ w₂ ⟨_, hw₂_lt⟩ hw₁₂
    have hm1 : w₁ / (a * (T₂ - w₁)) < w₂ / (a * (T₂ - w₂)) := by
      rw [div_lt_div_iff₀ (mul_pos ha (hden2 w₁ hw₁_lt)) (mul_pos ha (hden2 w₂ hw₂_lt))]
      have h1 : w₁ * (T₂ - w₂) < w₂ * (T₂ - w₁) := by nlinarith
      simpa [mul_comm, mul_assoc, mul_left_comm] using mul_lt_mul_of_pos_right h1 ha
    have hm2 : (c * w₁) / (b * (T₃ - c * w₁)) < (c * w₂) / (b * (T₃ - c * w₂)) := by
      rw [div_lt_div_iff₀ (mul_pos hb (hden3 w₁ hw₁_lt)) (mul_pos hb (hden3 w₂ hw₂_lt))]
      have h1 : w₁ * (T₃ - c * w₂) < w₂ * (T₃ - c * w₁) := by nlinarith
      simpa [mul_comm, mul_assoc, mul_left_comm] using mul_lt_mul_of_pos_right h1 (mul_pos hb hc)
    dsimp [g]; nlinarith
  exact hstrict.injOn hv_mem (hIcc_sub hu_icc) (hv_root.trans hu_root.symm)

/-- Existence and uniqueness of a positive steady state in every stoichiometric compatibility class
with positive conservation totals `T₁, T₂, T₃ > 0` for `futileCycleUnmodifiedSys r`. -/
theorem futileCycleUnmodified_unique_posEquilibrium_of_pos
    {r : FutileCycleRates} (hr : r.IsPositiveUnmodified) {y₀ : EuclideanSpace ℝ (Fin 6)}
    (hT₁ : 0 < ⟪futileAlpha1, y₀⟫_ℝ) (hT₂ : 0 < ⟪futileAlpha2, y₀⟫_ℝ)
    (hT₃ : 0 < ⟪futileAlpha3, y₀⟫_ℝ) :
    ∃! x : EuclideanSpace ℝ (Fin 6), (futileCycleUnmodifiedSys r).IsPositiveEquilibrium x ∧
      x ∈ (futileCycleUnmodifiedSys r).stoichiometricCompatibilityClass y₀ := by
  let T₁ := ⟪futileAlpha1, y₀⟫_ℝ
  let T₂ := ⟪futileAlpha2, y₀⟫_ℝ
  let T₃ := ⟪futileAlpha3, y₀⟫_ℝ
  let a := futileA r; let b := futileB r; let c := futileC r
  obtain ⟨u, ⟨⟨hu_pos, hu_lt⟩, hu_root⟩, hu_uniq⟩ :=
    futileCycleUnmodified_existsUnique_root hr hT₁ hT₂ hT₃
  let x : EuclideanSpace ℝ (Fin 6) := (WithLp.equiv 2 (Fin 6 → ℝ)).symm
    ![u / (a * (T₂ - u)), (c * u) / (b * (T₃ - c * u)), T₂ - u, T₃ - c * u, u, c * u]
  have hx_mem : x ∈ (futileCycleUnmodifiedSys r).stoichiometricCompatibilityClass y₀ := by
    rw [futileCycleUnmodified_mem_stoichiometricCompatibilityClass_iff,
      inner_futileAlpha1, inner_futileAlpha2, inner_futileAlpha3]
    refine ⟨?_, by simp [x, T₂], by simp [x, T₃]⟩
    simp only [x]; dsimp [a, b, c, T₁, T₂, T₃] at hu_root ⊢; linarith
  have hx_eq : (futileCycleUnmodifiedSys r).IsPositiveEquilibrium x :=
    (futileCycleUnmodified_positiveEquilibrium_on_class_iff hr hx_mem).mpr
      ⟨⟨hu_pos, hu_lt⟩, rfl, rfl, rfl, rfl, rfl, hu_root⟩
  refine ⟨x, ⟨hx_eq, hx_mem⟩, fun z ⟨hz_eq, hz_mem⟩ ↦ ?_⟩
  obtain ⟨hz4_mem, hz0, hz1, hz2, hz3, hz5, hz_sum⟩ :=
    (futileCycleUnmodified_positiveEquilibrium_on_class_iff hr hz_mem).mp hz_eq
  have hz4_eq : z 4 = u := hu_uniq (z 4) ⟨hz4_mem, hz_sum⟩
  ext k; fin_cases k <;> simp [x, T₂, T₃, a, b, c, hz0, hz1, hz2, hz3, hz4_eq, hz5]

/-- Global well-definedness of dose-response curves for `futileCycleUnmodifiedSys r` across all
positive baseline states `x₀ ∈ ℝ^6_{>0}` and all input species `i : Fin 6`. -/
theorem futileCycleUnmodified_hasWellDefinedDoseResponse
    {r : FutileCycleRates} (hr : r.IsPositiveUnmodified) (i : Fin 6) :
    (futileCycleUnmodifiedSys r).HasWellDefinedDoseResponse i := by
  rw [RationalReactionSystem.hasWellDefinedDoseResponse_iff]; intro x₀ hx₀
  rw [RationalReactionSystem.hasWellDefinedDoseResponseAt_iff]
  refine ⟨0, fun lam hlam ↦ futileCycleUnmodified_unique_posEquilibrium_of_pos hr
    (futile_inner_add_eUnit_pos (futileCycleUnmodifiedSys_isPositiveConservationLaw_1 r).2.1
      (inner_pos_of_isPositiveConservationLaw
        (futileCycleUnmodifiedSys_isPositiveConservationLaw_1 r) hx₀) i hlam.le)
    (futile_inner_add_eUnit_pos (futileCycleUnmodifiedSys_isPositiveConservationLaw_2 r).2.1
      (inner_pos_of_isPositiveConservationLaw
        (futileCycleUnmodifiedSys_isPositiveConservationLaw_2 r) hx₀) i hlam.le)
    (futile_inner_add_eUnit_pos (futileCycleUnmodifiedSys_isPositiveConservationLaw_3 r).2.1
      (inner_pos_of_isPositiveConservationLaw
        (futileCycleUnmodifiedSys_isPositiveConservationLaw_3 r) hx₀) i hlam.le)⟩

/-- No species `j : Fin 6` exhibits exact absolute concentration robustness (`AdmitsACR j`) in
`futileCycleUnmodifiedSys r`. -/
theorem futileCycleUnmodified_not_admitsACR
    {r : FutileCycleRates} (hr : r.IsPositiveUnmodified) (j : Fin 6) :
    ¬ (futileCycleUnmodifiedSys r).AdmitsACR j := by
  rw [RationalReactionSystem.admitsACR_iff]; rintro ⟨val, _, _, hconst⟩
  have ha := futileA_pos hr; have hb := futileB_pos hr; have hc := futileC_pos hr
  let a := futileA r; let b := futileB r; let c := futileC r
  let xA : EuclideanSpace ℝ (Fin 6) := (WithLp.equiv 2 (Fin 6 → ℝ)).symm
    ![1 / (a * 1), (c * 1) / (b * 1), 1, 1, 1, c * 1]
  let xB : EuclideanSpace ℝ (Fin 6) := (WithLp.equiv 2 (Fin 6 → ℝ)).symm
    ![2 / (a * (1 / 2)), (c * 2) / (b * (1 / 2)), 1 / 2, 1 / 2, 2, c * 2]
  have hxA : (futileCycleUnmodifiedSys r).IsPositiveEquilibrium xA :=
    (futileCycleUnmodified_positiveEquilibrium_iff hr xA).mpr
      ⟨zero_lt_one, zero_lt_one, zero_lt_one, rfl, rfl, rfl⟩
  have hxB : (futileCycleUnmodifiedSys r).IsPositiveEquilibrium xB :=
    (futileCycleUnmodified_positiveEquilibrium_iff hr xB).mpr
      ⟨zero_lt_two, one_half_pos, one_half_pos, rfl, rfl, rfl⟩
  have hEq : xA j = xB j := (hconst xA hxA).trans (hconst xB hxB).symm
  have ha_ne : a ≠ 0 := ha.ne'; have hb_ne : b ≠ 0 := hb.ne'; have hc_ne : c ≠ 0 := hc.ne'
  fin_cases j
  · have h0 : xA 0 = xB 0 := hEq; dsimp [xA, xB] at h0; field_simp at h0; norm_num at h0
  · have h1 : xA 1 = xB 1 := hEq; dsimp [xA, xB] at h1; field_simp at h1; nlinarith
  · have h2 : xA 2 = xB 2 := hEq; dsimp [xA, xB] at h2; norm_num at h2
  · have h3 : xA 3 = xB 3 := hEq; dsimp [xA, xB] at h3; norm_num at h3
  · have h4 : xA 4 = xB 4 := hEq; dsimp [xA, xB] at h4; norm_num at h4
  · have h5 : xA 5 = xB 5 := hEq; dsimp [xA, xB] at h5; linarith

/-! ### 3. Unconditional conservation-law aACR corollaries -/

/-- Unconditional conservation-law aACR corollary for `futileCycleUnmodifiedSys`: for input
`i ∈ {E, F}` (`{2, 3}`), at least one species in `Σ_{T₁} = {S, P, SE, PF}` (`{0, 1, 4, 5}`)
admits aACR with respect to `i`. -/
theorem futileCycleUnmodified_exists_admitsAACRAt_T1_uncond
    {r : FutileCycleRates} (hr : r.IsPositiveUnmodified)
    {i : Fin 6} (hi : i ∈ ({2, 3} : Finset (Fin 6)))
    {x₀ : EuclideanSpace ℝ (Fin 6)} (hx₀ : ∀ k, 0 < x₀ k) :
    ∃ j ∈ ({0, 1, 4, 5} : Finset (Fin 6)), (futileCycleUnmodifiedSys r).AdmitsAACRAt i j x₀ :=
  futileCycleUnmodified_exists_admitsAACRAt_T1 r hi hx₀
    (futileCycleUnmodified_hasWellDefinedDoseResponse hr i x₀ hx₀)

/-- Unconditional conservation-law aACR corollary for `futileCycleUnmodifiedSys`: for input
`i ∈ {S, P, F, PF}` (`{0, 1, 3, 5}`), at least one species in `Σ_{T₂} = {E, SE}` (`{2, 4}`)
admits aACR with respect to `i`. -/
theorem futileCycleUnmodified_exists_admitsAACRAt_T2_uncond
    {r : FutileCycleRates} (hr : r.IsPositiveUnmodified)
    {i : Fin 6} (hi : i ∈ ({0, 1, 3, 5} : Finset (Fin 6)))
    {x₀ : EuclideanSpace ℝ (Fin 6)} (hx₀ : ∀ k, 0 < x₀ k) :
    ∃ j ∈ ({2, 4} : Finset (Fin 6)), (futileCycleUnmodifiedSys r).AdmitsAACRAt i j x₀ :=
  futileCycleUnmodified_exists_admitsAACRAt_T2 r hi hx₀
    (futileCycleUnmodified_hasWellDefinedDoseResponse hr i x₀ hx₀)

/-- Unconditional conservation-law aACR corollary for `futileCycleUnmodifiedSys`: for input
`i ∈ {S, P, E, SE}` (`{0, 1, 2, 4}`), at least one species in `Σ_{T₃} = {F, PF}` (`{3, 5}`)
admits aACR with respect to `i`. -/
theorem futileCycleUnmodified_exists_admitsAACRAt_T3_uncond
    {r : FutileCycleRates} (hr : r.IsPositiveUnmodified)
    {i : Fin 6} (hi : i ∈ ({0, 1, 2, 4} : Finset (Fin 6)))
    {x₀ : EuclideanSpace ℝ (Fin 6)} (hx₀ : ∀ k, 0 < x₀ k) :
    ∃ j ∈ ({3, 5} : Finset (Fin 6)), (futileCycleUnmodifiedSys r).AdmitsAACRAt i j x₀ :=
  futileCycleUnmodified_exists_admitsAACRAt_T3 r hi hx₀
    (futileCycleUnmodified_hasWellDefinedDoseResponse hr i x₀ hx₀)

/-! ### 4. Reduced-polynomial derivations and explicit limits -/

private lemma admitsAACRAt_of_linear_poly
    {sys : RationalReactionSystem 6} {α : EuclideanSpace ℝ (Fin 6)}
    (hα : sys.IsPositiveConservationLaw α) {i j : Fin 6}
    (hi : i ∉ conservationSupport α) (hj : j ∈ conservationSupport α)
    {x₀ : EuclideanSpace ℝ (Fin 6)} (hdose : sys.HasWellDefinedDoseResponseAt i x₀)
    (q p₀ : Polynomial ℝ) (hq0 : q.eval 0 ≠ 0)
    (hroot : ∀ lam > (0 : ℝ),
      q.eval (sys.doseResponseCurve i j x₀ lam) * lam +
        p₀.eval (sys.doseResponseCurve i j x₀ lam) = 0) :
    sys.AdmitsAACRAt i j x₀ := by
  have hq_ne : q ≠ 0 := fun h ↦ hq0 (by simp [h])
  let P : Polynomial (Polynomial ℝ) := Polynomial.monomial 1 q + Polynomial.C p₀
  have hdeg0 : (Polynomial.C p₀).natDegree < (Polynomial.monomial 1 q).natDegree := by
    rw [Polynomial.natDegree_C, Polynomial.natDegree_monomial,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hq_ne)]
    exact zero_lt_one
  have hP_ne : P ≠ 0 := fun h ↦ by
    have hdeg := congrArg Polynomial.natDegree h
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hdeg0, Polynomial.natDegree_monomial,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hq_ne), Polynomial.natDegree_zero] at hdeg
    exact one_ne_zero hdeg
  have hlead : P.leadingCoeff = q := by
    rw [Polynomial.leadingCoeff, Polynomial.natDegree_add_eq_left_of_natDegree_lt hdeg0,
      Polynomial.coeff_add, Polynomial.coeff_C, ite_eq_right_iff.mpr (by omega), add_zero,
      Polynomial.natDegree_monomial, ite_eq_right_iff.mpr (fun h ↦ absurd h hq_ne),
      Polynomial.coeff_monomial, Finsupp.single_eq_same]
  refine admitsAACRAt_of_leadingCoeff_eval_zero_ne_zero sys i j x₀ hdose α hα hi hj P hP_ne
    ⟨0, fun lam hlam ↦ ?_⟩ (hlead ▸ hq0)
  dsimp [P]; rw [bivariateEval_add, bivariateEval_monomial, bivariateEval_C, pow_one]
  exact hroot lam hlam

/-- Steady-state parameterization along the dose-response curve of `futileCycleUnmodifiedSys r`
for all sufficiently large `lam`. -/
theorem futileCycleUnmodified_doseResponse_relations
    {r : FutileCycleRates} (hr : r.IsPositiveUnmodified)
    {x₀ : EuclideanSpace ℝ (Fin 6)} (hx₀ : ∀ k, 0 < x₀ k) (i : Fin 6) :
    let sys := futileCycleUnmodifiedSys r
    let T₁ : ℝ → ℝ := fun lam ↦ ⟪futileAlpha1, x₀⟫_ℝ + lam * futileAlpha1 i
    let T₂ : ℝ → ℝ := fun lam ↦ ⟪futileAlpha2, x₀⟫_ℝ + lam * futileAlpha2 i
    let T₃ : ℝ → ℝ := fun lam ↦ ⟪futileAlpha3, x₀⟫_ℝ + lam * futileAlpha3 i
    let a := futileA r; let b := futileB r; let c := futileC r
    ∃ lam₀ : ℝ, ∀ lam > lam₀,
      let u := sys.doseResponseCurve i 4 x₀ lam
      u ∈ Set.Ioo 0 (min (T₂ lam) (T₃ lam / c)) ∧
      sys.doseResponseCurve i 0 x₀ lam = u / (a * (T₂ lam - u)) ∧
      sys.doseResponseCurve i 1 x₀ lam = (c * u) / (b * (T₃ lam - c * u)) ∧
      sys.doseResponseCurve i 2 x₀ lam = T₂ lam - u ∧
      sys.doseResponseCurve i 3 x₀ lam = T₃ lam - c * u ∧
      sys.doseResponseCurve i 5 x₀ lam = c * u ∧
      u / (a * (T₂ lam - u)) + (c * u) / (b * (T₃ lam - c * u)) + (1 + c) * u = T₁ lam := by
  have hdose := futileCycleUnmodified_hasWellDefinedDoseResponse hr i x₀ hx₀
  obtain ⟨lam₁, hlam₁⟩ := (futileCycleUnmodifiedSys r).doseResponseVec_spec hdose
  refine ⟨max lam₁ 0, fun lam hlam ↦ ?_⟩
  obtain ⟨hx_eq, hx_mem⟩ := hlam₁ lam (lt_of_le_of_lt (le_max_left _ _) hlam)
  have h1 := (futileCycleUnmodifiedSys r).inner_doseResponseVec_eq_of_mem
    (futileCycleUnmodifiedSys_isPositiveConservationLaw_1 r).1 hx_mem
  have h2 := (futileCycleUnmodifiedSys r).inner_doseResponseVec_eq_of_mem
    (futileCycleUnmodifiedSys_isPositiveConservationLaw_2 r).1 hx_mem
  have h3 := (futileCycleUnmodifiedSys r).inner_doseResponseVec_eq_of_mem
    (futileCycleUnmodifiedSys_isPositiveConservationLaw_3 r).1 hx_mem
  obtain ⟨hu_mem, hx0, hx1, hx2, hx3, hx5, hsum⟩ :=
    (futileCycleUnmodified_positiveEquilibrium_on_class_iff hr hx_mem).mp hx_eq
  dsimp only at hu_mem hx0 hx1 hx2 hx3 hsum
  simp only [inner_add_right, inner_smul_right, inner_eUnit_right]
    at hu_mem hx0 hx1 hx2 hx3 hsum
  exact ⟨hu_mem, hx0, hx1, hx2, hx3, hx5, hsum⟩

private lemma futileUnmod_clear_denom {a b c u D2 D3 R : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (h2 : D2 ≠ 0) (h3 : D3 ≠ 0)
    (h : u / (a * D2) + (c * u) / (b * D3) + (1 + c) * u = R) :
    (1 / a) * u * D3 + (c / b) * u * D2 + (1 + c) * u * D2 * D3 - R * D2 * D3 = 0 := by
  have hmul := congrArg (· * (D2 * D3)) h
  have ht1 : u / (a * D2) * (D2 * D3) = (1 / a) * u * D3 := by field_simp
  have ht2 : (c * u) / (b * D3) * (D2 * D3) = (c / b) * u * D2 := by field_simp
  linarith [hmul, ht1, ht2]

/-- Polynomial identity satisfied by `u = [SE](lam)` and `[F](lam) = C₃ - c * u` for input `E`
(`i = 2`) and all `lam > 0`. -/
theorem futileCycleUnmodified_E_poly_identity
    {r : FutileCycleRates} (hr : r.IsPositiveUnmodified)
    {x₀ : EuclideanSpace ℝ (Fin 6)} (hx₀ : ∀ k, 0 < x₀ k) {lam : ℝ} (hlam : 0 < lam) :
    let sys := futileCycleUnmodifiedSys r
    let C₁ := ⟪futileAlpha1, x₀⟫_ℝ; let C₂ := ⟪futileAlpha2, x₀⟫_ℝ; let C₃ := ⟪futileAlpha3, x₀⟫_ℝ
    let a := futileA r; let b := futileB r; let c := futileC r
    let u := sys.doseResponseCurve 2 4 x₀ lam
    sys.doseResponseCurve 2 3 x₀ lam = C₃ - c * u ∧
      (1 / a) * u * (C₃ - c * u) + (c / b) * u * (C₂ + lam - u) +
        (1 + c) * u * (C₂ + lam - u) * (C₃ - c * u) - C₁ * (C₂ + lam - u) * (C₃ - c * u) = 0 := by
  have ha := futileA_pos hr; have hb := futileB_pos hr; have hc := futileC_pos hr
  have hC₁ := inner_pos_of_isPositiveConservationLaw
    (futileCycleUnmodifiedSys_isPositiveConservationLaw_1 r) hx₀
  have hC₂ := inner_pos_of_isPositiveConservationLaw
    (futileCycleUnmodifiedSys_isPositiveConservationLaw_2 r) hx₀
  have hC₃ := inner_pos_of_isPositiveConservationLaw
    (futileCycleUnmodifiedSys_isPositiveConservationLaw_3 r) hx₀
  obtain ⟨x, ⟨hx_eq, hx_mem⟩, huniq⟩ := futileCycleUnmodified_unique_posEquilibrium_of_pos hr
    (futile_inner_add_eUnit_pos (futileCycleUnmodifiedSys_isPositiveConservationLaw_1 r).2.1
      hC₁ 2 hlam.le)
    (futile_inner_add_eUnit_pos (futileCycleUnmodifiedSys_isPositiveConservationLaw_2 r).2.1
      hC₂ 2 hlam.le)
    (futile_inner_add_eUnit_pos (futileCycleUnmodifiedSys_isPositiveConservationLaw_3 r).2.1
      hC₃ 2 hlam.le)
  have hu : (futileCycleUnmodifiedSys r).doseResponseCurve 2 4 x₀ lam = x 4 :=
    (futileCycleUnmodifiedSys r).doseResponseCurve_eq_of_unique hx_eq hx_mem
      fun y hy1 hy2 ↦ huniq y ⟨hy1, hy2⟩
  have hf : (futileCycleUnmodifiedSys r).doseResponseCurve 2 3 x₀ lam = x 3 :=
    (futileCycleUnmodifiedSys r).doseResponseCurve_eq_of_unique hx_eq hx_mem
      fun y hy1 hy2 ↦ huniq y ⟨hy1, hy2⟩
  obtain ⟨hu_mem, _, _, _, hx3, _, hsum⟩ :=
    (futileCycleUnmodified_positiveEquilibrium_on_class_iff hr hx_mem).mp hx_eq
  simp only [inner_add_right, inner_smul_right, inner_eUnit_right] at hu_mem hx3 hsum
  have ha1 : futileAlpha1 2 = 0 := by simp
  have ha2 : futileAlpha2 2 = 1 := by simp
  have ha3 : futileAlpha3 2 = 0 := by simp
  simp only [ha1, ha2, ha3, mul_one, mul_zero, add_zero] at hu_mem hx3 hsum
  have h2ne : ⟪futileAlpha2, x₀⟫_ℝ + lam - x 4 ≠ 0 :=
    (sub_pos.mpr (lt_of_lt_of_le hu_mem.2 (min_le_left _ _))).ne'
  have h3ne : ⟪futileAlpha3, x₀⟫_ℝ - futileC r * x 4 ≠ 0 := by
    have := (lt_div_iff₀ hc).mp (lt_of_lt_of_le hu_mem.2 (min_le_right _ _)); linarith
  refine ⟨by rw [hf, hu, hx3], ?_⟩
  rw [hu]
  exact futileUnmod_clear_denom ha.ne' hb.ne' h2ne h3ne hsum

/-- Reduced-polynomial proof (`q(u) = (T₂ - u) * (T₃ - c * u)`) that `SE` admits aACR with respect
to `S` (`i = 0`) or `P` (`i = 1`), converging to `min T₂ (T₃ / c)`. -/
theorem futileCycleUnmodified_admitsAACRAt_S_P_SE_via_poly
    {r : FutileCycleRates} (hr : r.IsPositiveUnmodified)
    {x₀ : EuclideanSpace ℝ (Fin 6)} (hx₀ : ∀ k, 0 < x₀ k)
    {i : Fin 6} (hi : i ∈ ({0, 1} : Finset (Fin 6))) :
    let sys := futileCycleUnmodifiedSys r
    let T₂ := ⟪futileAlpha2, x₀⟫_ℝ; let T₃ := ⟪futileAlpha3, x₀⟫_ℝ; let c := futileC r
    sys.AdmitsAACRAt i 4 x₀ ∧
      Filter.Tendsto (sys.doseResponseCurve i 4 x₀) Filter.atTop (nhds (min T₂ (T₃ / c))) := by
  have ha := futileA_pos hr; have hb := futileB_pos hr; have hc := futileC_pos hr
  have hdose := futileCycleUnmodified_hasWellDefinedDoseResponse hr i x₀ hx₀
  obtain ⟨lam₀, hrel⟩ := futileCycleUnmodified_doseResponse_relations hr hx₀ i
  obtain ⟨lam₁, _, _, hcont, _⟩ :=
    doseResponseCurve_continuousOn_and_poly_eq_zero (futileCycleUnmodifiedSys r) i 4 x₀ hdose
  have ha1 : futileAlpha1 i = 1 := by fin_cases i <;> simp_all
  have ha2 : futileAlpha2 i = 0 := by fin_cases i <;> simp_all
  have ha3 : futileAlpha3 i = 0 := by fin_cases i <;> simp_all
  set T₁ := ⟪futileAlpha1, x₀⟫_ℝ; set T₂ := ⟪futileAlpha2, x₀⟫_ℝ; set T₃ := ⟪futileAlpha3, x₀⟫_ℝ
  have hT₂ := inner_pos_of_isPositiveConservationLaw
    (futileCycleUnmodifiedSys_isPositiveConservationLaw_2 r) hx₀
  have hT₃ := inner_pos_of_isPositiveConservationLaw
    (futileCycleUnmodifiedSys_isPositiveConservationLaw_3 r) hx₀
  set a := futileA r; set b := futileB r; set c := futileC r
  let q : Polynomial ℝ :=
    (Polynomial.C T₂ - Polynomial.X) * (Polynomial.C T₃ - Polynomial.C c * Polynomial.X)
  let p₀ : Polynomial ℝ :=
    Polynomial.C (1 / a) * Polynomial.X * (Polynomial.C T₃ - Polynomial.C c * Polynomial.X) +
    Polynomial.C (c / b) * Polynomial.X * (Polynomial.C T₂ - Polynomial.X) +
    (Polynomial.C (1 + c) * Polynomial.X - Polynomial.C T₁) *
      (Polynomial.C T₂ - Polynomial.X) * (Polynomial.C T₃ - Polynomial.C c * Polynomial.X)
  let P : Polynomial (Polynomial ℝ) := Polynomial.C p₀ + Polynomial.monomial 1 (-q)
  have hq_ne : -q ≠ 0 := by
    intro h
    have hev : (-q).eval 0 = -(T₂ * T₃) := by simp [q]
    have h0 : -(T₂ * T₃) = 0 := by rw [← hev, h, Polynomial.eval_zero]
    exact (neg_ne_zero.mpr (mul_pos hT₂ hT₃).ne') h0
  have hdeg0 : (Polynomial.C p₀).degree < (Polynomial.monomial 1 (-q)).degree := by
    calc
      (Polynomial.C p₀).degree ≤ (0 : ℕ) := Polynomial.degree_C_le
      _ < ((1 : ℕ) : WithBot ℕ) := by exact_mod_cast zero_lt_one
      _ = (Polynomial.monomial 1 (-q)).degree := (Polynomial.degree_monomial 1 hq_ne).symm
  have hP_ne : P ≠ 0 := by
    intro h
    have hdeg := congrArg Polynomial.degree h
    dsimp [P] at hdeg
    rw [add_comm, Polynomial.degree_add_eq_left_of_degree_lt hdeg0,
      Polynomial.degree_monomial 1 hq_ne] at hdeg
    exact absurd hdeg (by decide)
  have hlead : P.leadingCoeff = -q := by
    dsimp [P]
    rw [Polynomial.leadingCoeff_add_of_degree_lt hdeg0, Polynomial.leadingCoeff_monomial]
  let lam₂ : ℝ := max lam₀ lam₁
  have hcont₂ : ContinuousOn ((futileCycleUnmodifiedSys r).doseResponseCurve i 4 x₀)
      (Set.Ioi lam₂) :=
    hcont.mono (Set.Ioi_subset_Ioi (le_max_right _ _))
  have hroot₂ : ∀ lam > lam₂,
      bivariateEval P ((futileCycleUnmodifiedSys r).doseResponseCurve i 4 x₀ lam) lam = 0 := by
    intro lam hlam
    obtain ⟨hu_mem, _, _, _, _, _, hsum⟩ := hrel lam (lt_of_le_of_lt (le_max_left _ _) hlam)
    dsimp only at hu_mem hsum
    simp only [ha1, ha2, ha3, mul_one, mul_zero, add_zero] at hu_mem hsum
    set u := (futileCycleUnmodifiedSys r).doseResponseCurve i 4 x₀ lam
    have h2ne : T₂ - u ≠ 0 := (sub_pos.mpr (lt_of_lt_of_le hu_mem.2 (min_le_left _ _))).ne'
    have h3ne : T₃ - c * u ≠ 0 := by
      have := (lt_div_iff₀ hc).mp (lt_of_lt_of_le hu_mem.2 (min_le_right _ _)); linarith
    have hclear := futileUnmod_clear_denom ha.ne' hb.ne' h2ne h3ne hsum
    dsimp [P]
    rw [bivariateEval_add, bivariateEval_C, bivariateEval_monomial, pow_one]
    simp only [q, p₀, Polynomial.eval_neg, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
    linear_combination hclear
  have hnonneg : ∀ᶠ lam in Filter.atTop,
      0 ≤ (futileCycleUnmodifiedSys r).doseResponseCurve i 4 x₀ lam := by
    filter_upwards [Filter.eventually_gt_atTop lam₀] with lam hlam
    exact (hrel lam hlam).1.1.le
  have hbound : ∀ᶠ lam in Filter.atTop,
      (futileCycleUnmodifiedSys r).doseResponseCurve i 4 x₀ lam ≤ min T₂ (T₃ / c) := by
    filter_upwards [Filter.eventually_gt_atTop lam₀] with lam hlam
    have hu_mem := (hrel lam hlam).1
    dsimp only at hu_mem; simp only [ha2, ha3, mul_zero, add_zero] at hu_mem
    exact hu_mem.2.le
  obtain ⟨L, _, hL_q, hL_lim⟩ :=
    tendsto_real_of_eventually_nonneg_of_eventually_le hP_ne hcont₂ hroot₂ hnonneg hbound
  have hL_le : L ≤ min T₂ (T₃ / c) := le_of_tendsto hL_lim hbound
  have hL_root : (T₂ - L) * (T₃ - c * L) = 0 := by
    rw [hlead] at hL_q
    simpa [q] using hL_q
  have hL_eq : L = min T₂ (T₃ / c) := by
    rcases mul_eq_zero.mp hL_root with h2 | h3
    · have hL2 : L = T₂ := by linarith
      have hmin : T₂ ≤ T₃ / c := hL2 ▸ le_trans hL_le (min_le_right _ _)
      rw [hL2, min_eq_left hmin]
    · have hL3 : L = T₃ / c := (eq_div_iff hc.ne').mpr (by linarith)
      have hmin : T₃ / c ≤ T₂ := hL3 ▸ le_trans hL_le (min_le_left _ _)
      rw [hL3, min_eq_right hmin]
  rw [hL_eq] at hL_lim
  exact futileAdmitsAACRAt_of_tendsto hdose (lt_min hT₂ (div_pos hT₃ hc)) hL_lim

/-- Polynomial criterion proof that `SE` admits aACR with respect to `E` (`i = 2`). -/
theorem futileCycleUnmodified_admitsAACRAt_E_SE_via_poly
    {r : FutileCycleRates} (hr : r.IsPositiveUnmodified)
    {x₀ : EuclideanSpace ℝ (Fin 6)} (hx₀ : ∀ k, 0 < x₀ k) :
    (futileCycleUnmodifiedSys r).AdmitsAACRAt 2 4 x₀ := by
  have hdose := futileCycleUnmodified_hasWellDefinedDoseResponse hr 2 x₀ hx₀
  set C₁ := ⟪futileAlpha1, x₀⟫_ℝ; set C₂ := ⟪futileAlpha2, x₀⟫_ℝ; set C₃ := ⟪futileAlpha3, x₀⟫_ℝ
  have hC₁ := inner_pos_of_isPositiveConservationLaw
    (futileCycleUnmodifiedSys_isPositiveConservationLaw_1 r) hx₀
  have hC₃ := inner_pos_of_isPositiveConservationLaw
    (futileCycleUnmodifiedSys_isPositiveConservationLaw_3 r) hx₀
  let a := futileA r; let b := futileB r; let c := futileC r
  let q : Polynomial ℝ := Polynomial.C (c / b) * Polynomial.X +
    (Polynomial.C (1 + c) * Polynomial.X - Polynomial.C C₁) *
      (Polynomial.C C₃ - Polynomial.C c * Polynomial.X)
  let p₀ : Polynomial ℝ := Polynomial.C (1 / a) * Polynomial.X *
      (Polynomial.C C₃ - Polynomial.C c * Polynomial.X) +
    Polynomial.C (c / b) * Polynomial.X * (Polynomial.C C₂ - Polynomial.X) +
    (Polynomial.C (1 + c) * Polynomial.X - Polynomial.C C₁) *
      (Polynomial.C C₂ - Polynomial.X) * (Polynomial.C C₃ - Polynomial.C c * Polynomial.X)
  have hq0 : q.eval 0 ≠ 0 := by
    have hev : q.eval 0 = -(C₁ * C₃) := by simp [q]
    rw [hev]; exact neg_ne_zero.mpr (mul_pos hC₁ hC₃).ne'
  refine admitsAACRAt_of_linear_poly (futileCycleUnmodifiedSys_isPositiveConservationLaw_1 r)
    (i := 2) (j := 4) (by simp) (by simp) hdose q p₀ hq0 fun lam hlam ↦ ?_
  have hpoly := (futileCycleUnmodified_E_poly_identity hr hx₀ hlam).2
  simp only [q, p₀, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_C, Polynomial.eval_X]
  linear_combination hpoly

/-- Polynomial criterion proof that `F` admits aACR with respect to `E` (`i = 2`). -/
theorem futileCycleUnmodified_admitsAACRAt_E_F_via_poly
    {r : FutileCycleRates} (hr : r.IsPositiveUnmodified)
    {x₀ : EuclideanSpace ℝ (Fin 6)} (hx₀ : ∀ k, 0 < x₀ k) :
    (futileCycleUnmodifiedSys r).AdmitsAACRAt 2 3 x₀ := by
  have hb := futileB_pos hr; have hc := futileC_pos hr
  have hdose := futileCycleUnmodified_hasWellDefinedDoseResponse hr 2 x₀ hx₀
  set C₁ := ⟪futileAlpha1, x₀⟫_ℝ; set C₂ := ⟪futileAlpha2, x₀⟫_ℝ; set C₃ := ⟪futileAlpha3, x₀⟫_ℝ
  have hC₃ := inner_pos_of_isPositiveConservationLaw
    (futileCycleUnmodifiedSys_isPositiveConservationLaw_3 r) hx₀
  let a := futileA r; let b := futileB r; let c := futileC r
  let seExpr : Polynomial ℝ := (Polynomial.C C₃ - Polynomial.X) * Polynomial.C (1 / c)
  let q : Polynomial ℝ := Polynomial.C (1 / b) * (Polynomial.C C₃ - Polynomial.X) +
    (Polynomial.C ((1 + c) / c) * (Polynomial.C C₃ - Polynomial.X) - Polynomial.C C₁) * Polynomial.X
  let p₀ : Polynomial ℝ := Polynomial.C (1 / a) * seExpr * Polynomial.X +
    Polynomial.C (1 / b) * (Polynomial.C C₃ - Polynomial.X) * (Polynomial.C C₂ - seExpr) +
    (Polynomial.C ((1 + c) / c) * (Polynomial.C C₃ - Polynomial.X) - Polynomial.C C₁) *
      (Polynomial.C C₂ - seExpr) * Polynomial.X
  have hq0 : q.eval 0 ≠ 0 := by
    have hev : q.eval 0 = C₃ / b := by simp [q]; ring
    rw [hev]; exact (div_pos hC₃ hb).ne'
  refine admitsAACRAt_of_linear_poly (futileCycleUnmodifiedSys_isPositiveConservationLaw_3 r)
    (i := 2) (j := 3) (by simp) (by simp) hdose q p₀ hq0 fun lam hlam ↦ ?_
  obtain ⟨hf, hpoly⟩ := futileCycleUnmodified_E_poly_identity hr hx₀ hlam
  rw [hf]; simp only [q, p₀, seExpr, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_C, Polynomial.eval_X]
  set u := (futileCycleUnmodifiedSys r).doseResponseCurve 2 4 x₀ lam; have hc_ne : c ≠ 0 := hc.ne'
  have hse : (C₃ - (C₃ - c * u)) * (1 / c) = u := by field_simp; ring
  have h1 : (1 / b) * (C₃ - (C₃ - c * u)) = (c / b) * u := by ring
  have h2 : ((1 + c) / c) * (C₃ - (C₃ - c * u)) - C₁ = (1 + c) * u - C₁ := by field_simp; ring
  rw [hse, h1, h2]; linear_combination hpoly

/-- Polynomial and conservation-law proof (`q(u) = -(T₃ - c * u)`) that `SE` admits aACR with
respect to `SE` (`i = 4`), converging to `T₃ / c` via `[PF] = c * [SE]` and `futileAlpha3`. -/
theorem futileCycleUnmodified_admitsAACRAt_SE_SE_via_poly
    {r : FutileCycleRates} (hr : r.IsPositiveUnmodified)
    {x₀ : EuclideanSpace ℝ (Fin 6)} (hx₀ : ∀ k, 0 < x₀ k) :
    let sys := futileCycleUnmodifiedSys r
    let T₃ := ⟪futileAlpha3, x₀⟫_ℝ; let c := futileC r
    sys.AdmitsAACRAt 4 4 x₀ ∧
      Filter.Tendsto (sys.doseResponseCurve 4 4 x₀) Filter.atTop (nhds (T₃ / c)) := by
  have ha := futileA_pos hr; have hb := futileB_pos hr; have hc := futileC_pos hr
  have hdose := futileCycleUnmodified_hasWellDefinedDoseResponse hr 4 x₀ hx₀
  obtain ⟨lam₀, hrel⟩ := futileCycleUnmodified_doseResponse_relations hr hx₀ 4
  set C₁ := ⟪futileAlpha1, x₀⟫_ℝ; set C₂ := ⟪futileAlpha2, x₀⟫_ℝ; set C₃ := ⟪futileAlpha3, x₀⟫_ℝ
  have hC₃ := inner_pos_of_isPositiveConservationLaw
    (futileCycleUnmodifiedSys_isPositiveConservationLaw_3 r) hx₀
  set a := futileA r; set b := futileB r; set c := futileC r
  obtain ⟨L_pf, _, hL_pf_lim⟩ := tendsto_nonneg_of_mem_conservationSupport
    (futileCycleUnmodifiedSys r) futileAlpha3
    (futileCycleUnmodifiedSys_isPositiveConservationLaw_3 r) 4 5 (by simp) (by simp) x₀ hdose
  have hu_lim : Filter.Tendsto ((futileCycleUnmodifiedSys r).doseResponseCurve 4 4 x₀)
      Filter.atTop (nhds (L_pf / c)) := by
    refine (hL_pf_lim.div_const c).congr' ((Filter.eventually_gt_atTop lam₀).mono fun lam hlam ↦ ?_)
    have h5 := (hrel lam hlam).2.2.2.2.2.1
    rw [h5]; field_simp
  let q : Polynomial ℝ := -(Polynomial.C C₃ - Polynomial.C c * Polynomial.X)
  let p₁ : Polynomial ℝ := Polynomial.C (c / b) * Polynomial.X +
    (Polynomial.C (2 + c) * Polynomial.X - Polynomial.C (C₁ + C₂)) *
      (Polynomial.C C₃ - Polynomial.C c * Polynomial.X)
  let p₀ : Polynomial ℝ :=
    Polynomial.C (1 / a) * Polynomial.X * (Polynomial.C C₃ - Polynomial.C c * Polynomial.X) +
    Polynomial.C (c / b) * Polynomial.X * (Polynomial.C C₂ - Polynomial.X) +
    (Polynomial.C (1 + c) * Polynomial.X - Polynomial.C C₁) *
      (Polynomial.C C₂ - Polynomial.X) * (Polynomial.C C₃ - Polynomial.C c * Polynomial.X)
  let tail : Polynomial (Polynomial ℝ) := Polynomial.monomial 1 p₁ + Polynomial.C p₀
  let P : Polynomial (Polynomial ℝ) := tail + Polynomial.monomial 2 q
  have hq_ne : q ≠ 0 := by
    intro h
    have hev : q.eval 0 = -C₃ := by simp [q]
    have h0 : -C₃ = 0 := by rw [← hev, h, Polynomial.eval_zero]
    exact (neg_ne_zero.mpr hC₃.ne') h0
  have hdeg_tail : tail.degree < (Polynomial.monomial 2 q).degree := by
    have h1 : (Polynomial.monomial 1 p₁).degree ≤ (1 : ℕ) := Polynomial.degree_monomial_le 1 p₁
    have h0 : (Polynomial.C p₀).degree ≤ (1 : ℕ) :=
      Polynomial.degree_C_le.trans (by exact_mod_cast zero_le_one)
    calc
      tail.degree ≤ max (Polynomial.monomial 1 p₁).degree (Polynomial.C p₀).degree :=
        Polynomial.degree_add_le _ _
      _ ≤ (1 : ℕ) := max_le h1 h0
      _ < ((2 : ℕ) : WithBot ℕ) := by exact_mod_cast Nat.lt_succ_self 1
      _ = (Polynomial.monomial 2 q).degree := (Polynomial.degree_monomial 2 hq_ne).symm
  have hlead : P.leadingCoeff = q := by
    dsimp [P]
    rw [Polynomial.leadingCoeff_add_of_degree_lt hdeg_tail, Polynomial.leadingCoeff_monomial]
  have hroot : ∀ lam > lam₀,
      bivariateEval P ((futileCycleUnmodifiedSys r).doseResponseCurve 4 4 x₀ lam) lam = 0 := by
    intro lam hlam
    obtain ⟨hu_mem, _, _, _, _, _, hsum⟩ := hrel lam hlam
    dsimp only at hu_mem hsum
    have ha1 : futileAlpha1 4 = 1 := by simp
    have ha2 : futileAlpha2 4 = 1 := by simp
    have ha3 : futileAlpha3 4 = 0 := by simp
    simp only [ha1, ha2, ha3, mul_one, mul_zero, add_zero] at hu_mem hsum
    set u := (futileCycleUnmodifiedSys r).doseResponseCurve 4 4 x₀ lam
    have h2ne : C₂ + lam - u ≠ 0 :=
      (sub_pos.mpr (lt_of_lt_of_le hu_mem.2 (min_le_left _ _))).ne'
    have h3ne : C₃ - c * u ≠ 0 := by
      have := (lt_div_iff₀ hc).mp (lt_of_lt_of_le hu_mem.2 (min_le_right _ _)); linarith
    have hclear := futileUnmod_clear_denom ha.ne' hb.ne' h2ne h3ne hsum
    dsimp [P, tail]
    rw [bivariateEval_add, bivariateEval_add, bivariateEval_monomial, bivariateEval_C,
      bivariateEval_monomial, pow_one]
    simp only [q, p₁, p₀, Polynomial.eval_neg, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
    linear_combination hclear
  have hq_zero : q.eval (L_pf / c) = 0 := by
    rw [← hlead]
    exact leadingCoeff_eval_eq_zero_of_tendsto hroot hu_lim
  have hL_eq : L_pf / c = C₃ / c := by
    have hq_ev : -(C₃ - c * (L_pf / c)) = 0 := by simpa [q] using hq_zero
    have hc_ne : c ≠ 0 := hc.ne'
    field_simp at hq_ev ⊢; linarith
  rw [hL_eq] at hu_lim
  exact futileAdmitsAACRAt_of_tendsto hdose (div_pos hC₃ hc) hu_lim

/-- Exact limiting concentration of `[SE]` as `E(0) → ∞` in `futileCycleUnmodifiedSys r`. -/
def futileUnmodLimE (r : FutileCycleRates) (C₁ C₃ : ℝ) : ℝ :=
  let b := futileB r; let c := futileC r
  let A := b * c * (1 + c); let B := c + b * (1 + c) * C₃ + b * c * C₁; let D := b * C₁ * C₃
  2 * D / (B + Real.sqrt (B ^ 2 - 4 * A * D))

/-- Definitional expansion of `futileUnmodLimE`. -/
theorem futileUnmodLimE_def (r : FutileCycleRates) (C₁ C₃ : ℝ) :
    futileUnmodLimE r C₁ C₃ =
      2 * (futileB r * C₁ * C₃) /
        ((futileC r + futileB r * (1 + futileC r) * C₃ + futileB r * futileC r * C₁) +
          Real.sqrt
            ((futileC r + futileB r * (1 + futileC r) * C₃ + futileB r * futileC r * C₁) ^ 2 -
              4 * (futileB r * futileC r * (1 + futileC r)) * (futileB r * C₁ * C₃))) := by
  rw [futileUnmodLimE]

/-- Exact range and steady-state equation satisfied by `futileUnmodLimE r C₁ C₃`. -/
theorem futileUnmodLimE_spec
    {r : FutileCycleRates} (hr : r.IsPositiveUnmodified) {C₁ C₃ : ℝ} (hC₁ : 0 < C₁) (hC₃ : 0 < C₃) :
    let u := futileUnmodLimE r C₁ C₃
    u ∈ Set.Ioo 0 (C₃ / futileC r) ∧
      (futileC r * u) / (futileB r * (C₃ - futileC r * u)) + (1 + futileC r) * u = C₁ := by
  have hb := futileB_pos hr; have hc := futileC_pos hr
  set b := futileB r; set c := futileC r
  set A := b * c * (1 + c); set B := c + b * (1 + c) * C₃ + b * c * C₁; set D := b * C₁ * C₃
  have hA : 0 < A := by positivity
  have hB : 0 < B := by positivity
  have hdisc_pos : 0 < B ^ 2 - 4 * A * D := by
    have : B ^ 2 - 4 * A * D = (c + b * (1 + c) * C₃ - b * c * C₁) ^ 2 + 4 * b * c ^ 2 * C₁ := by
      dsimp [A, B, D]; ring
    rw [this]; positivity
  set u := futileUnmodLimE r C₁ C₃
  have hu_pos : 0 < u := by dsimp [u, futileUnmodLimE]; positivity
  have hu_lt : u < C₃ / c := by
    refine negQuadRoot_lt hA hB hdisc_pos.le ?_
    have hc_ne : c ≠ 0 := hc.ne'
    have heq : A * (C₃ / c) ^ 2 - B * (C₃ / c) + D = -C₃ := by dsimp [A, B, D]; field_simp; ring
    linarith
  have hquad : A * u ^ 2 - B * u + D = 0 := negQuadRoot_spec hA hB hdisc_pos.le
  have h3pos : 0 < C₃ - c * u := by rw [lt_div_iff₀ hc] at hu_lt; linarith
  refine ⟨⟨hu_pos, hu_lt⟩, ?_⟩
  have hden : b * (C₃ - c * u) ≠ 0 := mul_ne_zero hb.ne' h3pos.ne'
  field_simp; dsimp [A, B, D] at hquad; linear_combination -hquad

/-- Exact limiting concentration of `[SE]` as `F(0) → ∞` in `futileCycleUnmodifiedSys r`. -/
def futileUnmodLimF (r : FutileCycleRates) (C₁ C₂ : ℝ) : ℝ :=
  let a := futileA r; let c := futileC r
  let A := a * (1 + c); let B := 1 + a * (1 + c) * C₂ + a * C₁; let D := a * C₁ * C₂
  2 * D / (B + Real.sqrt (B ^ 2 - 4 * A * D))

/-- Definitional expansion of `futileUnmodLimF`. -/
theorem futileUnmodLimF_def (r : FutileCycleRates) (C₁ C₂ : ℝ) :
    futileUnmodLimF r C₁ C₂ =
      2 * (futileA r * C₁ * C₂) /
        ((1 + futileA r * (1 + futileC r) * C₂ + futileA r * C₁) +
          Real.sqrt
            ((1 + futileA r * (1 + futileC r) * C₂ + futileA r * C₁) ^ 2 -
              4 * (futileA r * (1 + futileC r)) * (futileA r * C₁ * C₂))) := by
  rw [futileUnmodLimF]

/-- Exact range and steady-state equation satisfied by `futileUnmodLimF r C₁ C₂`. -/
theorem futileUnmodLimF_spec
    {r : FutileCycleRates} (hr : r.IsPositiveUnmodified) {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    let u := futileUnmodLimF r C₁ C₂
    u ∈ Set.Ioo 0 C₂ ∧ u / (futileA r * (C₂ - u)) + (1 + futileC r) * u = C₁ := by
  have ha := futileA_pos hr; have hc := futileC_pos hr
  set a := futileA r; set c := futileC r
  set A := a * (1 + c); set B := 1 + a * (1 + c) * C₂ + a * C₁; set D := a * C₁ * C₂
  have hA : 0 < A := by positivity
  have hB : 0 < B := by positivity
  have hdisc_pos : 0 < B ^ 2 - 4 * A * D := by
    have : B ^ 2 - 4 * A * D = (1 + a * (1 + c) * C₂ - a * C₁) ^ 2 + 4 * a * C₁ := by
      dsimp [A, B, D]; ring
    rw [this]; positivity
  set u := futileUnmodLimF r C₁ C₂
  have hu_pos : 0 < u := by dsimp [u, futileUnmodLimF]; positivity
  have hu_lt : u < C₂ := by
    refine negQuadRoot_lt hA hB hdisc_pos.le ?_
    have heq : A * C₂ ^ 2 - B * C₂ + D = -C₂ := by dsimp [A, B, D]; ring
    linarith
  have hquad : A * u ^ 2 - B * u + D = 0 := negQuadRoot_spec hA hB hdisc_pos.le
  refine ⟨⟨hu_pos, hu_lt⟩, ?_⟩
  have hden : a * (C₂ - u) ≠ 0 := mul_ne_zero ha.ne' (sub_pos.mpr hu_lt).ne'
  field_simp; dsimp [A, B, D] at hquad; linear_combination -hquad

end Papers.arxiv_2505_21900
