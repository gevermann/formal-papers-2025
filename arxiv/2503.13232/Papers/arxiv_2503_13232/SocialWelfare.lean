module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jake Clarkson, Konstantin Avrachenkov,
   Eitan Altman, "Queues with inspection cost: To see or not to see?", arXiv:2503.13232 (v1),
   https://arxiv.org/abs/2503.13232, DOI: https://doi.org/10.1007/s11134-025-09940-7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_13232.EquilibriumExistence
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Equilibrium Social Welfare and Comparative Statics (Section 5.1–5.3 & Appendix C.1–C.2)

Formalizes the equilibrium social welfare `SW` (Section 5) and the first-order comparative
statics of Clarkson, Avrachenkov, and Altman (`arXiv:2503.13232v1`, Sections 5.1–5.3 and
Appendices C.1–C.2).

## Main declarations

- `equilStrategy`, `socialWelfare`, and `socialWelfare_eq_of_isNashEquilibrium`: evaluation of
  equilibrium customer utility across active actions (`SW = 0` when `P_B^* > 0`; `SW = U_I` when
  `P_I^* > 0`; `SW = U_J` when `P_J^* > 0`);
- `socialWelfare_green_region` (Section 5.1, `\eqref{eqn:SW_green_region}`): `SW = R - c_w/(μ-λ)` in
  the Green region (`P_J^* = 1`);
- `socialWelfare_blue_region` (Section 5.2): `SW = U_I(1, 0)` in the Blue region (`P_I^* = 1`),
  unit sensitivity `-∂SW/∂C_I = 1`, and sub-unit sensitivity
  `∂SW/∂R = (1 - ρ^{n_e}) / (1 - ρ^{n_e + 1}) ∈ (0, 1)` within the Blue region;
- `probQueueLt_one_zero_eq` and `blue_region_probQueueLt_tendsto_one` (Section 5.2): closed form
  for `P(Q < n_e)` under `(1, 0)` and its limit `1` as `R → ∞`;
- `lemma11_gen_quad` (Lemma 11, `lem:gen_quad`, Appendix C.1) and
  `noBalkQuadY_and_joinProb_mono`: increasing `a > 0` or `b > 0` in `a y^2 + b y + c = 0` (`c < 0`)
  strictly decreases the unique positive root `y^*` (and hence decreases `P_J^*` as `C_I` decreases
  and increases `P_J^*` as `R` increases without crossing `n_e`);
- `socialWelfare_cyan_decreasing_CI` (Section 5.3): in the Cyan region
  (`P_B^* = 0, P_I^*, P_J^* < 1`), decreasing `C_I` increases `SW` at rate strictly > `1`;
- `cyanSocialWelfareClosedForm`, `cyanSocialWelfare_eq_closedForm`, and
  `hasDerivAt_cyanSocialWelfareClosedForm` (`Appendix C.2`, `\eqref{eqn:V_I_nobalk_at_equil}`):
  closed-form social welfare and derivative in the Cyan region for fixed threshold `n = n_e`.

## Formalization Notes

- None in this module.
-/

public section

namespace Papers.arxiv_2503_13232

noncomputable section

/-- Unpacks standard positivity and traffic-intensity bounds from `IsValidBaseParams`. -/
lemma baseParams_props {lam mu R c_w : ℝ} (hb : IsValidBaseParams lam mu R c_w) :
    0 < lam ∧ lam < mu ∧ 0 < c_w ∧ 0 < mu ∧ c_w / mu < R ∧
      0 < trafficIntensity lam mu ∧ trafficIntensity lam mu < 1 := by
  have hp_raw := isValidBaseParams_iff.mp hb
  have hmu : 0 < mu := hb.mu_pos
  refine ⟨hp_raw.1, hp_raw.2.1, hp_raw.2.2.1, hmu, (div_lt_iff₀ hmu).2 hp_raw.2.2.2, ?_, ?_⟩
  · rw [trafficIntensity_apply]; exact div_pos hp_raw.1 hmu
  · rw [trafficIntensity_apply]; exact (div_lt_one hmu).2 hp_raw.2.1

/-- The unique symmetric Nash equilibrium strategy `(P_I^*, P_J^*)` for valid parameters
`(λ, μ, R, c_w, C_I)` (and `(0, 0)` outside the valid domain). -/
def equilStrategy (lam mu R c_w C_I : ℝ) : ℝ × ℝ :=
  @dite _ (IsValidParams lam mu R c_w C_I) (Classical.propDecidable _)
    (fun h ↦ Classical.choose (existsUnique_nashEquilibrium h))
    (fun _ ↦ (0, 0))

lemma equilStrategy_spec {lam mu R c_w C_I : ℝ} (hp : IsValidParams lam mu R c_w C_I) :
    IsNashEquilibrium lam mu R c_w C_I
      (equilStrategy lam mu R c_w C_I).1 (equilStrategy lam mu R c_w C_I).2 := by
  have hdef : equilStrategy lam mu R c_w C_I =
      Classical.choose (existsUnique_nashEquilibrium hp) := by
    unfold equilStrategy
    exact dite_eq_left hp
  rw [hdef]
  exact (Classical.choose_spec (existsUnique_nashEquilibrium hp)).1

lemma equilStrategy_eq_of_isNashEquilibrium {lam mu R c_w C_I P_I P_J : ℝ}
    (hp : IsValidParams lam mu R c_w C_I)
    (heq : IsNashEquilibrium lam mu R c_w C_I P_I P_J) :
    equilStrategy lam mu R c_w C_I = (P_I, P_J) := by
  have hspec := equilStrategy_spec hp
  obtain ⟨rfl, rfl⟩ := nashEquilibrium_unique hp.toBase hspec heq
  rfl

/-- Equilibrium customer utility (social welfare `SW`, Section 5):
`P_I^* * U_I(P_I^*, P_J^*) + P_J^* * U_J(P_I^*, P_J^*)` (since balkers earn `0`). -/
def socialWelfare (lam mu R c_w C_I : ℝ) : ℝ :=
  let q := equilStrategy lam mu R c_w C_I
  q.1 * utilityInspect lam mu R c_w C_I q.1 q.2 +
    q.2 * utilityJoin lam mu R c_w q.1 q.2

/-- Characterization of equilibrium social welfare (`Section 5`): for any Nash equilibrium
`(P_I, P_J)`, `SW` equals `P_I U_I + P_J U_J`, equals `U_X` whenever `P_X > 0` (`X ∈ {I, J}`),
equals `0` whenever `P_B > 0`, and is always non-negative. -/
theorem socialWelfare_eq_of_isNashEquilibrium {lam mu R c_w C_I P_I P_J : ℝ}
    (hp : IsValidParams lam mu R c_w C_I)
    (heq : IsNashEquilibrium lam mu R c_w C_I P_I P_J) :
    socialWelfare lam mu R c_w C_I =
      P_I * utilityInspect lam mu R c_w C_I P_I P_J +
        P_J * utilityJoin lam mu R c_w P_I P_J ∧
    (0 < P_I → socialWelfare lam mu R c_w C_I = utilityInspect lam mu R c_w C_I P_I P_J) ∧
    (0 < P_J → socialWelfare lam mu R c_w C_I = utilityJoin lam mu R c_w P_I P_J) ∧
    (0 < balkProb P_I P_J → socialWelfare lam mu R c_w C_I = 0) ∧
    0 ≤ socialWelfare lam mu R c_w C_I := by
  have hsw : socialWelfare lam mu R c_w C_I =
      P_I * utilityInspect lam mu R c_w C_I P_I P_J +
        P_J * utilityJoin lam mu R c_w P_I P_J := by
    dsimp only [socialWelfare]
    rw [equilStrategy_eq_of_isNashEquilibrium hp heq]
  have heq_raw := (isNashEquilibrium_def lam mu R c_w C_I P_I P_J).mp heq
  have hs := isValidStrategy_iff.mp heq_raw.1
  have hI_val : 0 < P_I →
      socialWelfare lam mu R c_w C_I = utilityInspect lam mu R c_w C_I P_I P_J := by
    intro hPI
    rw [hsw]
    obtain ⟨hUJ_le, hUI_ge⟩ := heq_raw.2.1 hPI
    rcases eq_or_lt_of_le hs.2.1 with rfl | hPJ
    · by_cases hB : 0 < balkProb P_I 0
      · have hUI0 : utilityInspect lam mu R c_w C_I P_I 0 = 0 :=
          le_antisymm (heq_raw.2.2.2 hB).1 hUI_ge
        simp [hUI0]
      · rw [balkProb_apply] at hB
        have hPI1 : P_I = 1 := by linarith
        rw [hPI1]; ring
    · obtain ⟨hUI_le, _⟩ := heq_raw.2.2.1 hPJ
      have heqU : utilityJoin lam mu R c_w P_I P_J = utilityInspect lam mu R c_w C_I P_I P_J :=
        le_antisymm hUJ_le hUI_le
      by_cases hB : 0 < balkProb P_I P_J
      · have hUI0 : utilityInspect lam mu R c_w C_I P_I P_J = 0 :=
          le_antisymm (heq_raw.2.2.2 hB).1 hUI_ge
        rw [heqU, hUI0]; ring
      · rw [balkProb_apply] at hB
        have hsum1 : P_I + P_J = 1 := by linarith
        rw [heqU]
        linear_combination utilityInspect lam mu R c_w C_I P_I P_J * hsum1
  have hJ_val : 0 < P_J →
      socialWelfare lam mu R c_w C_I = utilityJoin lam mu R c_w P_I P_J := by
    intro hPJ
    rw [hsw]
    obtain ⟨hUI_le, hUJ_ge⟩ := heq_raw.2.2.1 hPJ
    rcases eq_or_lt_of_le hs.1 with rfl | hPI
    · by_cases hB : 0 < balkProb 0 P_J
      · have hUJ0 : utilityJoin lam mu R c_w 0 P_J = 0 :=
          le_antisymm (heq_raw.2.2.2 hB).2 hUJ_ge
        simp [hUJ0]
      · rw [balkProb_apply] at hB
        have hPJ1 : P_J = 1 := by linarith
        rw [hPJ1]; ring
    · obtain ⟨hUJ_le, _⟩ := heq_raw.2.1 hPI
      have heqU : utilityJoin lam mu R c_w P_I P_J = utilityInspect lam mu R c_w C_I P_I P_J :=
        le_antisymm hUJ_le hUI_le
      by_cases hB : 0 < balkProb P_I P_J
      · have hUJ0 : utilityJoin lam mu R c_w P_I P_J = 0 :=
          le_antisymm (heq_raw.2.2.2 hB).2 hUJ_ge
        rw [heqU] at hUJ0
        rw [heqU, hUJ0]; ring
      · rw [balkProb_apply] at hB
        have hsum1 : P_I + P_J = 1 := by linarith
        rw [heqU]
        linear_combination utilityInspect lam mu R c_w C_I P_I P_J * hsum1
  have hB_val : 0 < balkProb P_I P_J → socialWelfare lam mu R c_w C_I = 0 := by
    intro hB
    obtain ⟨hUI_le, hUJ_le⟩ := heq_raw.2.2.2 hB
    rw [hsw]
    have h1 : P_I * utilityInspect lam mu R c_w C_I P_I P_J = 0 := by
      rcases eq_or_lt_of_le hs.1 with rfl | hPI
      · ring
      · have : utilityInspect lam mu R c_w C_I P_I P_J = 0 :=
          le_antisymm hUI_le (heq_raw.2.1 hPI).2
        rw [this, mul_zero]
    have h2 : P_J * utilityJoin lam mu R c_w P_I P_J = 0 := by
      rcases eq_or_lt_of_le hs.2.1 with rfl | hPJ
      · ring
      · have : utilityJoin lam mu R c_w P_I P_J = 0 :=
          le_antisymm hUJ_le (heq_raw.2.2.1 hPJ).2
        rw [this, mul_zero]
    linarith
  have hnonneg : 0 ≤ socialWelfare lam mu R c_w C_I := by
    rw [hsw]
    have h1 : 0 ≤ P_I * utilityInspect lam mu R c_w C_I P_I P_J := by
      rcases eq_or_lt_of_le hs.1 with rfl | hPI
      · norm_num
      · exact mul_nonneg hPI.le (heq_raw.2.1 hPI).2
    have h2 : 0 ≤ P_J * utilityJoin lam mu R c_w P_I P_J := by
      rcases eq_or_lt_of_le hs.2.1 with rfl | hPJ
      · norm_num
      · exact mul_nonneg hPJ.le (heq_raw.2.2.1 hPJ).2
    linarith
  exact ⟨hsw, hI_val, hJ_val, hB_val, hnonneg⟩

/-! ### Section 5.1: Green Region (`P_J^* = 1`) -/

/-- Green region social welfare (`Section 5.1`, `\eqref{eqn:SW_green_region}`): when
`R > c_w / (μ - λ)` and `C_{I,0}^1(R) ≤ C_I`, the equilibrium is `(0, 1)` with
`SW = R - c_w / (μ - λ)`; increasing `R` yields a unit increase in `SW`, while changing `C_I`
within the Green region leaves `SW` unchanged. -/
theorem socialWelfare_green_region {lam mu R c_w C_I : ℝ}
    (hp : IsValidParams lam mu R c_w C_I)
    (hS1 : c_w / (mu - lam) < R) (hCI : costNoInspect1 lam mu R c_w ≤ C_I) :
    socialWelfare lam mu R c_w C_I = R - c_w / (mu - lam) ∧
    (∀ R' : ℝ, R < R' →
      socialWelfare lam mu R' c_w C_I - socialWelfare lam mu R c_w C_I = R' - R) ∧
    (∀ C_I' : ℝ, costNoInspect1 lam mu R c_w ≤ C_I' →
      socialWelfare lam mu R c_w C_I' = socialWelfare lam mu R c_w C_I) := by
  obtain ⟨hlam, hlmu, hcw, hmu, hR_gt, _, _⟩ := baseParams_props hp.toBase
  have hCI0 : 0 ≤ C_I := (isValidParams_iff.mp hp).2
  have hform : ∀ {R0 C_I0 : ℝ}, IsValidParams lam mu R0 c_w C_I0 →
      c_w / (mu - lam) < R0 → costNoInspect1 lam mu R0 c_w ≤ C_I0 →
      socialWelfare lam mu R0 c_w C_I0 = R0 - c_w / (mu - lam) := by
    intro R0 C_I0 hp0 hR0 hCI0_le
    have hCI_no : costNoInspect lam mu R0 c_w ≤ C_I0 := by
      rwa [costNoInspect_def, ite_eq_right (not_le.mpr hR0)]
    have heq := ((proposition7_no_inspect_equilibrium hp0).2.1 hCI_no).1 hR0
    rw [(socialWelfare_eq_of_isNashEquilibrium hp0 heq).2.2.1 one_pos,
      utilityJoin_zero_left hp0.toBase zero_le_one le_rfl, mul_one]
  have hbase := hform hp hS1 hCI
  refine ⟨hbase, fun R' hR' ↦ ?_, fun C_I' hCI' ↦ ?_⟩
  · have hS1' : c_w / (mu - lam) < R' := lt_trans hS1 hR'
    have hR'_gt : c_w / mu < R' := lt_trans hR_gt hR'
    have hp' : IsValidParams lam mu R' c_w C_I :=
      isValidParams_iff.mpr ⟨isValidBaseParams_iff.mpr
        ⟨hlam, hlmu, hcw, (div_lt_iff₀ hmu).1 hR'_gt⟩, hCI0⟩
    have hanti := costNoInspect1_strictAntiOn hlam hlmu hcw hR_gt hR'_gt hR'
    rw [hform hp' hS1' (le_trans hanti.le hCI), hbase]
    ring
  · have hno1_nn : 0 ≤ costNoInspect1 lam mu R c_w := by
      rw [costNoInspect1_def, trafficIntensity_apply]
      have hml : 0 < mu - lam := sub_pos.mpr hlmu
      have hle := le_naorThreshold_add_one_mul hcw ((div_lt_iff₀ hmu).1 hR_gt)
      push_cast at hle
      have hdiff : 0 ≤ c_w * (naorThreshold mu R c_w : ℝ) / mu + c_w / (mu - lam) - R := by
        have h1 : R ≤ ((naorThreshold mu R c_w : ℝ) + 1) * c_w / mu := (le_div_iff₀ hmu).2 hle
        have h2 : c_w / mu ≤ c_w / (mu - lam) :=
          div_le_div_of_nonneg_left hcw.le hml (by linarith)
        linarith [show ((naorThreshold mu R c_w : ℝ) + 1) * c_w / mu =
          c_w * (naorThreshold mu R c_w : ℝ) / mu + c_w / mu by ring]
      exact mul_nonneg (pow_nonneg (div_nonneg hlam.le hmu.le) _) hdiff
    have hp' : IsValidParams lam mu R c_w C_I' :=
      isValidParams_iff.mpr ⟨hp.toBase, le_trans hno1_nn hCI'⟩
    rw [hform hp' hS1 hCI', hbase]

/-! ### Section 5.2: Blue Region (`P_I^* = 1`) -/

/-- Blue region social welfare (`Section 5.2`): when `C_I ≤ C_{I,1}(R)`, the equilibrium is `(1, 0)`
with `SW = U_I(1, 0)`; decreasing `C_I` yields a unit increase in `SW`, while any increase `R < R'`
remaining in the Blue region throughout `[R, R']` (for `C_I > 0`) preserves `n_e` and increases `SW`
by `((1 - ρ^{n_e}) / (1 - ρ^{n_e + 1})) * (R' - R)`, with
`0 < (1 - ρ^{n_e}) / (1 - ρ^{n_e + 1}) < 1`. -/
theorem socialWelfare_blue_region {lam mu R c_w C_I : ℝ}
    (hp : IsValidParams lam mu R c_w C_I) (hCI : C_I ≤ costAllInspect lam mu R c_w) :
    socialWelfare lam mu R c_w C_I = utilityInspect lam mu R c_w C_I 1 0 ∧
    (∀ C_I' : ℝ, 0 ≤ C_I' → C_I' ≤ C_I →
      socialWelfare lam mu R c_w C_I' - socialWelfare lam mu R c_w C_I = C_I - C_I') ∧
    (0 < C_I → ∀ R' : ℝ, R < R' →
      (∀ r : ℝ, R ≤ r → r ≤ R' → C_I ≤ costAllInspect lam mu r c_w) →
      let r := trafficIntensity lam mu
      let n := naorThreshold mu R c_w
      naorThreshold mu R' c_w = n ∧
      socialWelfare lam mu R' c_w C_I - socialWelfare lam mu R c_w C_I =
        (1 - r ^ n) / (1 - r ^ (n + 1)) * (R' - R) ∧
      0 < (1 - r ^ n) / (1 - r ^ (n + 1)) ∧
      (1 - r ^ n) / (1 - r ^ (n + 1)) < 1) := by
  have hb := hp.toBase
  obtain ⟨hlam, hlmu, hcw, hmu, hR_gt, hr_pos, hr1⟩ := baseParams_props hb
  have heq := (proposition8_all_inspect_equilibrium hp).1.1 hCI
  have hbase : socialWelfare lam mu R c_w C_I = utilityInspect lam mu R c_w C_I 1 0 :=
    (socialWelfare_eq_of_isNashEquilibrium hp heq).2.1 one_pos
  refine ⟨hbase, fun C_I' hCI0' hle' ↦ ?_, fun hCI_pos R' hR' hBlue_seg ↦ ?_⟩
  · have hp' : IsValidParams lam mu R c_w C_I' := isValidParams_iff.mpr ⟨hb, hCI0'⟩
    have heq' := (proposition8_all_inspect_equilibrium hp').1.1 (le_trans hle' hCI)
    rw [(socialWelfare_eq_of_isNashEquilibrium hp' heq').2.1 one_pos, hbase]
    rw [utilityInspect_def, utilityInspect_def]
    ring
  · dsimp only
    have hCI_R' : C_I ≤ costAllInspect lam mu R' c_w := hBlue_seg R' hR'.le le_rfl
    have hR'_gt : c_w / mu < R' := lt_trans hR_gt hR'
    have hRmu : c_w < R * mu := (div_lt_iff₀ hmu).1 hR_gt
    have hR'mu : c_w < R' * mu := (div_lt_iff₀ hmu).1 hR'_gt
    have hb' : IsValidBaseParams lam mu R' c_w :=
      isValidBaseParams_iff.mpr ⟨hlam, hlmu, hcw, hR'mu⟩
    have hp' : IsValidParams lam mu R' c_w C_I :=
      isValidParams_iff.mpr ⟨hb', (isValidParams_iff.mp hp).2⟩
    have hn_le : naorThreshold mu R c_w ≤ naorThreshold mu R' c_w := by
      have hmul_le : c_w * (naorThreshold mu R c_w : ℝ) < R' * mu := by
        have hlt1 := naorThreshold_mul_lt hcw hRmu
        have hlt2 : R * mu < R' * mu := (mul_lt_mul_iff_left₀ hmu).2 hR'
        linarith
      by_contra hlt
      have hsucc : naorThreshold mu R' c_w + 1 ≤ naorThreshold mu R c_w :=
        Nat.succ_le_of_lt (not_le.mp hlt)
      have hcast : ((naorThreshold mu R' c_w + 1 : ℕ) : ℝ) ≤ (naorThreshold mu R c_w : ℝ) :=
        Nat.cast_le.mpr hsucc
      have hle_b := le_naorThreshold_add_one_mul hcw hR'mu
      nlinarith
    have hn_eq : naorThreshold mu R' c_w = naorThreshold mu R c_w := by
      by_contra hne
      have hn_lt : naorThreshold mu R c_w < naorThreshold mu R' c_w :=
        lt_of_le_of_ne hn_le (Ne.symm hne)
      set k := naorThreshold mu R c_w + 1
      have hk_ge2 : 2 ≤ k := Nat.succ_le_succ (one_le_naorThreshold hcw hRmu)
      have hle_k : R ≤ (k : ℝ) * c_w / mu := by
        rw [le_div_iff₀ hmu]
        exact le_naorThreshold_add_one_mul hcw hRmu
      have hk_lt_R' : (k : ℝ) * c_w / mu < R' := by
        have hk_le : (k : ℝ) ≤ (naorThreshold mu R' c_w : ℝ) := Nat.cast_le.mpr hn_lt
        have hmul := naorThreshold_mul_lt hcw hR'mu
        exact (div_lt_iff₀ hmu).2 (by nlinarith)
      have hnot3 : ¬ (k : ℝ) * c_w / mu ≤ c_w * (2 / mu - 1 / (mu + lam)) := by
        have h2_le : (2 : ℝ) * c_w / mu ≤ (k : ℝ) * c_w / mu := by
          have : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk_ge2
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right this hcw.le) hmu.le
        have hlt_b := (scenario_thresholds_lt hb).2.1
        linarith
      have hCI_k := hBlue_seg ((k : ℝ) * c_w / mu) hle_k hk_lt_R'.le
      rw [costAllInspect_def, ite_eq_right hnot3] at hCI_k
      have hbk : IsValidBaseParams lam mu ((k : ℝ) * c_w / mu) c_w :=
        isValidBaseParams_iff.mpr ⟨hlam, hlmu, hcw, by
          rw [div_mul_cancel₀ _ hmu.ne']
          have : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
          nlinarith⟩
      have hzero_at_k := (costAllInspect12_nonneg_and_eq_zero_iff hbk).2.mpr ⟨k, hk_ge2, rfl⟩
      linarith
    have heq' := (proposition8_all_inspect_equilibrium hp').1.1 hCI_R'
    have hsw' := (socialWelfare_eq_of_isNashEquilibrium hp' heq').2.1 one_pos
    have hrn_lt1 : trafficIntensity lam mu ^ naorThreshold mu R c_w < 1 :=
      pow_lt_one₀ hr_pos.le hr1 (Nat.one_le_iff_ne_zero.mp (one_le_naorThreshold hcw hRmu))
    have hrn1_lt1 : trafficIntensity lam mu ^ (naorThreshold mu R c_w + 1) < 1 :=
      pow_lt_one₀ hr_pos.le hr1 (Nat.succ_ne_zero _)
    refine ⟨hn_eq, ?_, div_pos (sub_pos.mpr hrn_lt1) (sub_pos.mpr hrn1_lt1),
      (div_lt_one (sub_pos.mpr hrn1_lt1)).2 (by
        have : trafficIntensity lam mu ^ (naorThreshold mu R c_w + 1) <
            trafficIntensity lam mu ^ naorThreshold mu R c_w := by
          rw [pow_succ]; nlinarith [pow_pos hr_pos (naorThreshold mu R c_w)]
        linarith)⟩
    rw [hsw', hbase, utilityInspect_one_zero hb', utilityInspect_one_zero hb, hn_eq]
    set r := trafficIntensity lam mu
    set n := naorThreshold mu R c_w
    have hden : 1 - r ^ (n + 1) ≠ 0 := (sub_pos.mpr hrn1_lt1).ne'
    have h1r : 1 - r ≠ 0 := (sub_pos.mpr hr1).ne'
    field_simp [hden, h1r, hmu.ne']
    ring

/-- Closed form for `P(Q < n_e)` under the pure-inspection strategy `(P_I, P_J) = (1, 0)`
(`Section 5.2`). -/
lemma probQueueLt_one_zero_eq {lam mu R c_w : ℝ} (hp : IsValidBaseParams lam mu R c_w) :
    probQueueLt lam mu R c_w 1 0 (naorThreshold mu R c_w) =
      (1 - trafficIntensity lam mu ^ naorThreshold mu R c_w) /
        (1 - trafficIntensity lam mu ^ (naorThreshold mu R c_w + 1)) := by
  have hs : IsValidStrategy 1 0 := isValidStrategy_iff.mpr ⟨zero_le_one, le_rfl, by norm_num⟩
  rw [probQueueLt_threshold_eq hp hs]
  simp only [belowTrafficIntensity_apply, aboveTrafficIntensity_apply, trafficIntensity_apply,
    add_zero, one_mul, zero_mul, sub_zero]
  rw [pow_succ']

/-- Limiting behavior of the Blue-region `R`-sensitivity (`Section 5.2`):
for `0 < λ < μ` and `c_w > 0`, `(1 - ρ^n) / (1 - ρ^{n+1}) → 1` as `n → ∞`, and hence
`P(Q < n_e)` under `(P_I, P_J) = (1, 0)` tends to `1` as `R → ∞`. -/
theorem blue_region_probQueueLt_tendsto_one {lam mu c_w : ℝ}
    (hlam : 0 < lam) (hlmu : lam < mu) (hcw : 0 < c_w) :
    Filter.Tendsto (fun n : ℕ ↦ (1 - (lam / mu) ^ n) / (1 - (lam / mu) ^ (n + 1)))
        Filter.atTop (nhds 1) ∧
      Filter.Tendsto (fun R : ℝ ↦ probQueueLt lam mu R c_w 1 0 (naorThreshold mu R c_w))
        Filter.atTop (nhds 1) := by
  have hmu : 0 < mu := lt_trans hlam hlmu
  have hr0 : 0 ≤ lam / mu := div_nonneg hlam.le hmu.le
  have hr1 : lam / mu < 1 := (div_lt_one hmu).2 hlmu
  have htpow : Filter.Tendsto (fun n : ℕ ↦ (lam / mu) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  have htpow1 : Filter.Tendsto (fun n : ℕ ↦ (lam / mu) ^ (n + 1)) Filter.atTop (nhds 0) :=
    htpow.comp (Filter.tendsto_add_atTop_nat 1)
  have ht_ratio : Filter.Tendsto
      (fun n : ℕ ↦ (1 - (lam / mu) ^ n) / (1 - (lam / mu) ^ (n + 1)))
      Filter.atTop (nhds 1) := by
    have hnum : Filter.Tendsto (fun n : ℕ ↦ 1 - (lam / mu) ^ n) Filter.atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub htpow
    have hden : Filter.Tendsto (fun n : ℕ ↦ 1 - (lam / mu) ^ (n + 1))
        Filter.atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub htpow1
    convert hnum.div hden (by norm_num)
    norm_num
  refine ⟨ht_ratio, ?_⟩
  have ht_thresh : Filter.Tendsto (fun R ↦ naorThreshold mu R c_w) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro N
    refine ⟨((N + 1 : ℕ) : ℝ) * c_w / mu + 1, fun R hR ↦ ?_⟩
    rw [naorThreshold_def]
    have h1 : ((N + 1 : ℕ) : ℝ) < R * mu / c_w := by
      rw [lt_div_iff₀ hcw, ← div_lt_iff₀ hmu]
      linarith
    have h2 : N + 1 ≤ Nat.ceil (R * mu / c_w) := by
      by_contra hlt
      push Not at hlt
      have : R * mu / c_w ≤ (N : ℝ) := Nat.ceil_le.1 (Nat.le_of_lt_succ hlt)
      have : (N : ℝ) < ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self N
      linarith
    omega
  refine (ht_ratio.comp ht_thresh).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (c_w / mu)] with R hR
  have hp : IsValidBaseParams lam mu R c_w :=
    isValidBaseParams_iff.mpr ⟨hlam, hlmu, hcw, (div_lt_iff₀ hmu).1 hR⟩
  rw [probQueueLt_one_zero_eq hp, trafficIntensity_apply]
  rfl

/-! ### Section 5.3 & Appendix C.1: Lemma 11 (`lem:gen_quad`) -/

/-- Unique positive root `(-b + √(b^2 - 4 a c)) / (2 a)` of `a y^2 + b y + c = 0` for
`a > 0, b > 0, c < 0` (Lemma 11, `lem:gen_quad`). -/
def posQuadRoot (a b c : ℝ) : ℝ :=
  (-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)

lemma posQuadRoot_def (a b c : ℝ) :
    posQuadRoot a b c = (-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a) := by
  dsimp only [posQuadRoot]

/-- Lemma 11 (`lem:gen_quad`, Appendix C.1): for `a > 0, b > 0, c < 0`, `posQuadRoot a b c > 0`
is the unique positive root of `a y^2 + b y + c = 0`, and increasing `a` or `b`
(`δ_a, δ_b ≥ 0`, `δ_a + δ_b > 0`) strictly decreases the positive root. -/
theorem lemma11_gen_quad {a b c δ_a δ_b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : c < 0)
    (hda : 0 ≤ δ_a) (hdb : 0 ≤ δ_b) (hd_pos : 0 < δ_a + δ_b) :
    let y0 := posQuadRoot a b c
    let y1 := posQuadRoot (a + δ_a) (b + δ_b) c
    0 < y0 ∧
      a * y0 ^ 2 + b * y0 + c = 0 ∧
      (∀ y : ℝ, 0 < y → a * y ^ 2 + b * y + c = 0 → y = y0) ∧
      0 < y1 ∧ y1 < y0 := by
  have hprops : ∀ {A B : ℝ}, 0 < A → 0 < B →
      0 < posQuadRoot A B c ∧
        A * posQuadRoot A B c ^ 2 + B * posQuadRoot A B c + c = 0 ∧
        ∀ y : ℝ, 0 < y → A * y ^ 2 + B * y + c = 0 → y = posQuadRoot A B c := by
    intro A B hA hB
    have hrad : B ^ 2 < B ^ 2 - 4 * A * c := by nlinarith
    have hlt_sqrt : B < Real.sqrt (B ^ 2 - 4 * A * c) := by
      calc B = Real.sqrt (B ^ 2) := (Real.sqrt_sq hB.le).symm
        _ < Real.sqrt (B ^ 2 - 4 * A * c) := Real.sqrt_lt_sqrt (sq_nonneg _) hrad
    have hy_pos : 0 < posQuadRoot A B c := by
      rw [posQuadRoot_def]; exact div_pos (by linarith) (by linarith)
    have hroot : A * posQuadRoot A B c ^ 2 + B * posQuadRoot A B c + c = 0 := by
      rw [posQuadRoot_def]
      set S := Real.sqrt (B ^ 2 - 4 * A * c)
      have hS2 : S ^ 2 = B ^ 2 - 4 * A * c := Real.sq_sqrt (by nlinarith)
      have h2A : 2 * A ≠ 0 := by linarith
      field_simp [h2A]
      ring_nf
      rw [hS2]
      ring
    refine ⟨hy_pos, hroot, fun y hy hq ↦ ?_⟩
    set yS := posQuadRoot A B c
    have hdiff : (y - yS) * (A * (y + yS) + B) = 0 := by nlinarith
    have hfac_pos : 0 < A * (y + yS) + B := by nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hfac_pos.ne')
  obtain ⟨hy0_pos, hy0_root, hy0_uniq⟩ := hprops ha hb
  obtain ⟨hy1_pos, hy1_root, _⟩ := hprops (A := a + δ_a) (B := b + δ_b) (by linarith) (by linarith)
  dsimp only
  refine ⟨hy0_pos, hy0_root, hy0_uniq, hy1_pos, ?_⟩
  by_contra hle
  have hy0_le : posQuadRoot a b c ≤ posQuadRoot (a + δ_a) (b + δ_b) c := not_lt.mp hle
  generalize hy0 : posQuadRoot a b c = y0 at *
  generalize hy1 : posQuadRoot (a + δ_a) (b + δ_b) c = y1 at *
  simp only [sq] at hy0_root hy1_root
  have hy_sq : y0 * y0 ≤ y1 * y1 := mul_self_le_mul_self hy0_pos.le hy0_le
  have h1 : 0 < δ_a * (y0 * y0) + δ_b * y0 := by
    rcases eq_or_lt_of_le hda with rfl | hda_pos
    · have hdb_pos : 0 < δ_b := by linarith
      nlinarith
    · nlinarith [mul_pos hy0_pos hy0_pos]
  have h2 : a * (y0 * y0) + b * y0 ≤ a * (y1 * y1) + b * y1 := by nlinarith
  have h3 : δ_a * (y0 * y0) + δ_b * y0 ≤ δ_a * (y1 * y1) + δ_b * y1 := by nlinarith
  linarith

/-- Application of Lemma 11 (`Section 5.3`): for all `0 ≤ C_I < C_I'`, increasing `C_I` strictly
decreases `y^*` and strictly increases `P_J^*`, while for `0 < C_I`, increasing `R` without changing
`n_e` strictly decreases `y^*` and strictly increases `P_J^*`. -/
lemma noBalkQuadY_and_joinProb_mono {lam mu R c_w C_I : ℝ}
    (hp : IsValidParams lam mu R c_w C_I) :
    (∀ C_I' : ℝ, C_I < C_I' →
      noBalkQuadY lam mu R c_w C_I' < noBalkQuadY lam mu R c_w C_I ∧
      noBalkEquilJoinProb lam mu R c_w C_I < noBalkEquilJoinProb lam mu R c_w C_I') ∧
    (0 < C_I → ∀ R' : ℝ, R < R' → naorThreshold mu R' c_w = naorThreshold mu R c_w →
      noBalkQuadY lam mu R' c_w C_I < noBalkQuadY lam mu R c_w C_I ∧
      noBalkEquilJoinProb lam mu R c_w C_I < noBalkEquilJoinProb lam mu R' c_w C_I) := by
  have hb := hp.toBase
  obtain ⟨_, _, hcw, hmu, _, hr_pos, _⟩ := baseParams_props hb
  obtain ⟨hB_pos, hA_pos, hy_pos, hy_root, _⟩ := noBalkQuadY_props hp
  have hCI0 : 0 ≤ C_I := (isValidParams_iff.mp hp).2
  have hy_eq_pos : ∀ {R0 C_I0 : ℝ}, 0 < C_I0 →
      noBalkQuadY lam mu R0 c_w C_I0 =
        posQuadRoot (noBalkQuadCoeffA lam mu R0 c_w C_I0)
          (noBalkQuadCoeffB mu R0 c_w C_I0) (-c_w / mu) := by
    intro R0 C_I0 hC0
    rw [noBalkQuadY_def, posQuadRoot_def, ite_eq_right hC0.ne']
    ring_nf
  refine ⟨fun C_I' hCI' ↦ ?_, fun hCI_pos R' hR' hn_eq ↦ ?_⟩
  · have hCI'_pos : 0 < C_I' := lt_of_le_of_lt hCI0 hCI'
    have hp' : IsValidParams lam mu R c_w C_I' := isValidParams_iff.mpr ⟨hb, hCI'_pos.le⟩
    obtain ⟨hB'_pos, hA'_pos, hy'_pos, hy'_root, _⟩ := noBalkQuadY_props hp'
    have hAp' := hA'_pos hCI'_pos
    have hA_lt : noBalkQuadCoeffA lam mu R c_w C_I < noBalkQuadCoeffA lam mu R c_w C_I' := by
      have hfactor_pos : 0 <
          ((trafficIntensity lam mu ^ naorThreshold mu R c_w)⁻¹ - 1) /
            (1 - trafficIntensity lam mu) := by
        rw [noBalkQuadCoeffA_def, mul_div_assoc] at hAp'
        exact pos_of_mul_pos_right hAp' hCI'_pos.le
      rw [noBalkQuadCoeffA_def, noBalkQuadCoeffA_def]
      have hdiff : C_I' * ((trafficIntensity lam mu ^ naorThreshold mu R c_w)⁻¹ - 1) /
            (1 - trafficIntensity lam mu) -
          C_I * ((trafficIntensity lam mu ^ naorThreshold mu R c_w)⁻¹ - 1) /
            (1 - trafficIntensity lam mu) =
          (C_I' - C_I) * (((trafficIntensity lam mu ^ naorThreshold mu R c_w)⁻¹ - 1) /
            (1 - trafficIntensity lam mu)) := by ring
      linarith [mul_pos (sub_pos.mpr hCI') hfactor_pos]
    have hB_lt : noBalkQuadCoeffB mu R c_w C_I < noBalkQuadCoeffB mu R c_w C_I' := by
      rw [noBalkQuadCoeffB_def, noBalkQuadCoeffB_def]; linarith
    have hy'_lt : noBalkQuadY lam mu R c_w C_I' < noBalkQuadY lam mu R c_w C_I := by
      by_contra hle
      have hy_le : noBalkQuadY lam mu R c_w C_I ≤ noBalkQuadY lam mu R c_w C_I' := not_lt.mp hle
      generalize hy0 : noBalkQuadY lam mu R c_w C_I = y0 at *
      generalize hy1 : noBalkQuadY lam mu R c_w C_I' = y1 at *
      simp only [sq] at hy_root hy'_root
      have hy_sq : y0 * y0 ≤ y1 * y1 := mul_self_le_mul_self hy_pos.le hy_le
      have hq1 : noBalkQuadCoeffA lam mu R c_w C_I * (y0 * y0) +
          noBalkQuadCoeffB mu R c_w C_I * y0 <
          noBalkQuadCoeffA lam mu R c_w C_I' * (y0 * y0) +
            noBalkQuadCoeffB mu R c_w C_I' * y0 := by
        nlinarith [mul_pos hy_pos hy_pos]
      have hq2 : noBalkQuadCoeffA lam mu R c_w C_I' * (y0 * y0) +
          noBalkQuadCoeffB mu R c_w C_I' * y0 ≤
          noBalkQuadCoeffA lam mu R c_w C_I' * (y1 * y1) +
            noBalkQuadCoeffB mu R c_w C_I' * y1 := by nlinarith
      linarith
    refine ⟨hy'_lt, ?_⟩
    rw [noBalkEquilJoinProb_def, noBalkEquilJoinProb_def]
    exact div_lt_div_of_pos_right (by linarith) hr_pos
  · have hAp := hA_pos hCI_pos
    have hdA : noBalkQuadCoeffA lam mu R' c_w C_I - noBalkQuadCoeffA lam mu R c_w C_I = 0 := by
      rw [noBalkQuadCoeffA_def, noBalkQuadCoeffA_def, hn_eq]; ring
    have hdB : 0 < noBalkQuadCoeffB mu R' c_w C_I - noBalkQuadCoeffB mu R c_w C_I := by
      rw [noBalkQuadCoeffB_def, noBalkQuadCoeffB_def, hn_eq]; linarith
    have hc_neg : -c_w / mu < 0 := by
      rw [neg_div]; exact neg_lt_zero.mpr (div_pos hcw hmu)
    have h11 := (lemma11_gen_quad hAp hB_pos hc_neg hdA.ge hdB.le (by linarith)).2.2.2.2
    have heqA : noBalkQuadCoeffA lam mu R c_w C_I +
        (noBalkQuadCoeffA lam mu R' c_w C_I - noBalkQuadCoeffA lam mu R c_w C_I) =
        noBalkQuadCoeffA lam mu R' c_w C_I := by ring
    have heqB : noBalkQuadCoeffB mu R c_w C_I +
        (noBalkQuadCoeffB mu R' c_w C_I - noBalkQuadCoeffB mu R c_w C_I) =
        noBalkQuadCoeffB mu R' c_w C_I := by ring
    rw [heqA, heqB, ← hy_eq_pos hCI_pos, ← hy_eq_pos hCI_pos] at h11
    refine ⟨h11, ?_⟩
    rw [noBalkEquilJoinProb_def, noBalkEquilJoinProb_def]
    exact div_lt_div_of_pos_right (by linarith) hr_pos

/-! ### Section 5.3: Cyan Region Comparative Statics in `C_I` and Closed Form -/

/-- Decreasing `C_I` in the Cyan region (`Section 5.3`): when `(1 - P_J^*, P_J^*)` is the
no-balking interior Nash equilibrium (`costAllInspect12 < C_I < costNoInspect1`,
`0 ≤ U_I(1 - P_J^*, P_J^*)`), decreasing `C_I` to `C_I' ∈ [0, C_I)` yields a strictly greater
than unit increase in social welfare: `C_I - C_I' < SW(C_I') - SW(C_I)`. -/
theorem socialWelfare_cyan_decreasing_CI {lam mu R c_w C_I C_I' : ℝ}
    (hp : IsValidParams lam mu R c_w C_I)
    (hCI_lo : costAllInspect12 lam mu R c_w < C_I)
    (hCI_hi : C_I < costNoInspect1 lam mu R c_w)
    (hUI_nonneg : 0 ≤ utilityInspect lam mu R c_w C_I
      (1 - noBalkEquilJoinProb lam mu R c_w C_I) (noBalkEquilJoinProb lam mu R c_w C_I))
    (hCI0' : 0 ≤ C_I') (hCI'_lt : C_I' < C_I) :
    C_I - C_I' < socialWelfare lam mu R c_w C_I' - socialWelfare lam mu R c_w C_I := by
  have hb := hp.toBase
  obtain ⟨_, _, _, hmu, hR_gt, _, _⟩ := baseParams_props hb
  have hp' : IsValidParams lam mu R c_w C_I' := isValidParams_iff.mpr ⟨hb, hCI0'⟩
  obtain ⟨_, _, heq⟩ := noBalk_interior_isNashEquilibrium hp hCI_lo hCI_hi hUI_nonneg
  obtain ⟨_, _, hPJ_pos, hPJ_lt1⟩ := noBalkEquilJoinProb_bounds hp
  set P_J := noBalkEquilJoinProb lam mu R c_w C_I
  have hpos := hPJ_pos hCI_lo
  have hlt1 := hPJ_lt1 hCI_hi
  have hsw := (socialWelfare_eq_of_isNashEquilibrium hp heq).2.1 (sub_pos.mpr hlt1)
  have hs_mid : IsValidStrategy (1 - P_J) P_J :=
    isValidStrategy_iff.mpr ⟨sub_nonneg.mpr hlt1.le, hpos.le, by linarith⟩
  by_cases hCI'_all : C_I' ≤ costAllInspect12 lam mu R c_w
  · have hnot3 : ¬ R ≤ c_w * (2 / mu - 1 / (mu + lam)) := by
      intro hR3
      have hS3 := scenario3_iff.mpr ⟨hR_gt, hR3⟩
      have hUJ10_le : utilityJoin lam mu R c_w 1 0 ≤ 0 := (proposition6_scenario3_iff hb).1.2 hS3
      have hmJ := (lemma2_utilityJoin_mono hb
        (isValidStrategy_iff.mpr ⟨zero_le_one, le_rfl, by norm_num⟩) hpos).2.2
      rw [zero_add] at hmJ
      have hmJ' := hmJ hs_mid
      have hUI_eq_UJ := (((isNashEquilibrium_def lam mu R c_w C_I (1 - P_J) P_J).mp heq).2.2.1
        hpos).1
      linarith
    have hCI'_blue : C_I' ≤ costAllInspect lam mu R c_w := by
      rwa [costAllInspect_def, ite_eq_right hnot3]
    have heq' := (proposition8_all_inspect_equilibrium hp').1.1 hCI'_blue
    have hsw' := (socialWelfare_eq_of_isNashEquilibrium hp' heq').2.1 one_pos
    have hm' := (lemma2_utilityInspect_mono hb
      (isValidStrategy_iff.mpr ⟨zero_le_one, le_rfl, by norm_num⟩) hpos (C_I := C_I)).2.2
    rw [zero_add] at hm'
    have hm'' := hm' hs_mid
    rw [hsw', hsw]
    rw [utilityInspect_def, utilityInspect_def] at hm'' ⊢
    linarith
  · have hCI'_gt : costAllInspect12 lam mu R c_w < C_I' := not_le.mp hCI'_all
    obtain ⟨_, _, hPJ'_pos, hPJ'_lt1⟩ := noBalkEquilJoinProb_bounds hp'
    set P_J' := noBalkEquilJoinProb lam mu R c_w C_I'
    have hpos' := hPJ'_pos hCI'_gt
    have hlt1' := hPJ'_lt1 (lt_trans hCI'_lt hCI_hi)
    have hPJ'_lt_PJ : P_J' < P_J :=
      ((noBalkQuadY_and_joinProb_mono hp').1 C_I hCI'_lt).2
    have hs' : IsValidStrategy (1 - P_J') P_J' :=
      isValidStrategy_iff.mpr ⟨sub_nonneg.mpr hlt1'.le, hpos'.le, by linarith⟩
    have hm := (lemma2_utilityInspect_mono hb hs' (sub_pos.mpr hPJ'_lt_PJ) (C_I := C_I)).2.2
      (isValidStrategy_iff.mpr ⟨by linarith [hlt1], by linarith [hpos], by linarith⟩)
    have h1 : 1 - P_J' - (P_J - P_J') = 1 - P_J := by ring
    have h2 : P_J' + (P_J - P_J') = P_J := by ring
    rw [h1, h2] at hm
    have hUI'_nonneg : 0 ≤ utilityInspect lam mu R c_w C_I' (1 - P_J') P_J' := by
      rw [utilityInspect_def, utilityInspect_def] at hm
      rw [utilityInspect_def] at hUI_nonneg ⊢
      linarith
    obtain ⟨_, _, heq'⟩ :=
      noBalk_interior_isNashEquilibrium hp' hCI'_gt (lt_trans hCI'_lt hCI_hi) hUI'_nonneg
    have hsw' := (socialWelfare_eq_of_isNashEquilibrium hp' heq').2.1 (sub_pos.mpr hlt1')
    rw [hsw', hsw]
    rw [utilityInspect_def, utilityInspect_def] at hm ⊢
    linarith

/-- Closed-form social welfare `U_I(1 - P_J^*(R), P_J^*(R))` in the Cyan region for fixed
`n = n_e` (`Appendix C.2`, `\eqref{eqn:V_I_nobalk_at_equil}`). -/
def cyanSocialWelfareClosedForm (lam mu c_w C_I : ℝ) (n : ℕ) (R : ℝ) : ℝ :=
  let r := trafficIntensity lam mu
  let b := c_w * (1 + (n : ℝ) * r ^ (n + 1) - ((n : ℝ) + 1) * r ^ n) / (mu * (1 - r))
  let k := 2 * C_I * ((r ^ n)⁻¹ - 1)
  let f := 2 * k * c_w / (mu * (1 - r))
  let d := C_I - c_w * (n : ℝ) / mu
  (1 - r ^ n * (1 - k / (Real.sqrt ((R + d) ^ 2 + f) - R - d)))⁻¹ *
    (R * (1 - r ^ n) - b) - C_I

lemma cyanSocialWelfare_eq_closedForm {lam mu R c_w C_I : ℝ}
    (hp : IsValidParams lam mu R c_w C_I) (hCI_pos : 0 < C_I)
    (hPJ0 : 0 ≤ noBalkEquilJoinProb lam mu R c_w C_I)
    (hPJ1 : noBalkEquilJoinProb lam mu R c_w C_I ≤ 1) :
    utilityInspect lam mu R c_w C_I
        (1 - noBalkEquilJoinProb lam mu R c_w C_I) (noBalkEquilJoinProb lam mu R c_w C_I) =
      cyanSocialWelfareClosedForm lam mu c_w C_I (naorThreshold mu R c_w) R := by
  have hb := hp.toBase
  obtain ⟨_, _, hcw, hmu, hR_gt, hr_pos, hr1⟩ := baseParams_props hb
  rw [utilityInspect_noBalk hb hPJ0 hPJ1, cyanSocialWelfareClosedForm]
  set r := trafficIntensity lam mu
  set n := naorThreshold mu R c_w
  have hn1 : 1 ≤ n := one_le_naorThreshold hcw ((div_lt_iff₀ hmu).1 hR_gt)
  have hrn_pos : 0 < r ^ n := pow_pos hr_pos n
  have hrn_lt1 : r ^ n < 1 := pow_lt_one₀ hr_pos.le hr1 (by omega)
  have h1r : 1 - r ≠ 0 := (sub_pos.mpr hr1).ne'
  have hk_pos : 0 < 2 * C_I * ((r ^ n)⁻¹ - 1) :=
    mul_pos (by linarith) (sub_pos.mpr ((one_lt_inv₀ hrn_pos).2 hrn_lt1))
  have hy_eq : 1 - noBalkEquilJoinProb lam mu R c_w C_I * r =
      (1 - r) * (Real.sqrt ((R + (C_I - c_w * (n : ℝ) / mu)) ^ 2 +
        2 * (2 * C_I * ((r ^ n)⁻¹ - 1)) * c_w / (mu * (1 - r))) -
        R - (C_I - c_w * (n : ℝ) / mu)) / (2 * C_I * ((r ^ n)⁻¹ - 1)) := by
    rw [noBalkEquilJoinProb_def, div_mul_cancel₀ _ hr_pos.ne', sub_sub_cancel,
      noBalkQuadY_def, ite_eq_right hCI_pos.ne', noBalkQuadCoeffA_def, noBalkQuadCoeffB_def]
    set A := C_I * ((r ^ n)⁻¹ - 1) / (1 - r)
    set B := C_I + R - c_w * (n : ℝ) / mu
    have hB_eq : B = R + (C_I - c_w * (n : ℝ) / mu) := by dsimp only [B]; ring
    have hrad_eq : B ^ 2 + 4 * A * (c_w / mu) =
        (R + (C_I - c_w * (n : ℝ) / mu)) ^ 2 +
          2 * (2 * C_I * ((r ^ n)⁻¹ - 1)) * c_w / (mu * (1 - r)) := by
      rw [hB_eq]; dsimp only [A]; field_simp [h1r, hmu.ne']; ring
    rw [hrad_eq, hB_eq]
    dsimp only [A]
    field_simp [h1r, hk_pos.ne']
    ring
  rw [hy_eq]
  have hy_pos : 0 < 1 - noBalkEquilJoinProb lam mu R c_w C_I * r := by
    have : noBalkEquilJoinProb lam mu R c_w C_I * r ≤ r :=
      mul_le_of_le_one_left hr_pos.le hPJ1
    linarith
  have hS_pos : 0 < Real.sqrt ((R + (C_I - c_w * (n : ℝ) / mu)) ^ 2 +
      2 * (2 * C_I * ((r ^ n)⁻¹ - 1)) * c_w / (mu * (1 - r))) -
      R - (C_I - c_w * (n : ℝ) / mu) := by
    rw [hy_eq] at hy_pos
    exact pos_of_mul_pos_right (pos_of_mul_pos_left hy_pos (inv_pos.mpr hk_pos).le)
      (sub_pos.mpr hr1).le
  congr 2
  field_simp [h1r, hk_pos.ne', hS_pos.ne']

lemma hasDerivAt_cyanSocialWelfareClosedForm {lam mu c_w C_I : ℝ}
    (hlam : 0 < lam) (hlmu : lam < mu) (hcw : 0 < c_w) (hCI : 0 < C_I)
    {n : ℕ} (hn1 : 1 ≤ n) {R : ℝ} (hR : c_w * (n : ℝ) / mu < R) :
    let r := trafficIntensity lam mu
    let b := c_w * (1 + (n : ℝ) * r ^ (n + 1) - ((n : ℝ) + 1) * r ^ n) / (mu * (1 - r))
    let k := 2 * C_I * ((r ^ n)⁻¹ - 1)
    let f := 2 * k * c_w / (mu * (1 - r))
    let d := C_I - c_w * (n : ℝ) / mu
    let g := Real.sqrt ((R + d) ^ 2 + f)
    let den := 1 - r ^ n * (1 - k / (g - R - d))
    let num := (1 - r ^ n) * den - k * r ^ n * (R * (1 - r ^ n) - b) / (g * (g - R - d))
    HasDerivAt (cyanSocialWelfareClosedForm lam mu c_w C_I n) (num / den ^ 2) R := by
  dsimp only
  have hmu : 0 < mu := lt_trans hlam hlmu
  have hr_pos : 0 < trafficIntensity lam mu := by
    rw [trafficIntensity_apply]; exact div_pos hlam hmu
  have hr1 : trafficIntensity lam mu < 1 := by
    rw [trafficIntensity_apply]; exact (div_lt_one hmu).2 hlmu
  set r := trafficIntensity lam mu
  set b := c_w * (1 + (n : ℝ) * r ^ (n + 1) - ((n : ℝ) + 1) * r ^ n) / (mu * (1 - r))
  set k := 2 * C_I * ((r ^ n)⁻¹ - 1)
  set f := 2 * k * c_w / (mu * (1 - r))
  set d := C_I - c_w * (n : ℝ) / mu
  have hrn_pos : 0 < r ^ n := pow_pos hr_pos n
  have hrn_lt1 : r ^ n < 1 := pow_lt_one₀ hr_pos.le hr1 (by omega)
  have hk_pos : 0 < k := mul_pos (by linarith) (sub_pos.mpr ((one_lt_inv₀ hrn_pos).2 hrn_lt1))
  have hf_pos : 0 < f :=
    div_pos (mul_pos (mul_pos (by norm_num) hk_pos) hcw) (mul_pos hmu (sub_pos.mpr hr1))
  have hRd_pos : 0 < R + d := by dsimp only [d]; linarith
  have hrad_pos : 0 < (R + d) ^ 2 + f := by positivity
  set g := Real.sqrt ((R + d) ^ 2 + f)
  have hg_pos : 0 < g := Real.sqrt_pos.mpr hrad_pos
  have hg2 : g ^ 2 = (R + d) ^ 2 + f := Real.sq_sqrt hrad_pos.le
  have hg_gt_Rd : R + d < g := by
    calc R + d = Real.sqrt ((R + d) ^ 2) := (Real.sqrt_sq hRd_pos.le).symm
      _ < g := Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  have hS_pos : 0 < g - R - d := by linarith
  have hden_pos : 0 < 1 - r ^ n * (1 - k / (g - R - d)) := by
    have : 0 < r ^ n * (k / (g - R - d)) := mul_pos hrn_pos (div_pos hk_pos hS_pos)
    nlinarith
  have hd_inner : HasDerivAt (fun x ↦ (x + d) ^ 2 + f) (2 * (R + d)) R := by
    have h1 : HasDerivAt (fun x ↦ x + d) 1 R := (hasDerivAt_id' R).add_const d
    have h2 : HasDerivAt (fun x ↦ (x + d) ^ 2) ((2 : ℕ) * (R + d) ^ (2 - 1) * 1) R :=
      h1.pow 2
    simpa [mul_comm] using h2.add_const f
  have hd_g : HasDerivAt (fun x ↦ Real.sqrt ((x + d) ^ 2 + f)) ((R + d) / g) R := by
    have h1 := hd_inner.sqrt hrad_pos.ne'
    convert h1 using 1
    field_simp [hg_pos.ne']
    ring
  have hd_S : HasDerivAt (fun x ↦ Real.sqrt ((x + d) ^ 2 + f) - x - d) ((R + d) / g - 1) R :=
    (hd_g.sub (hasDerivAt_id' R)).sub_const d
  have hd_invS : HasDerivAt (fun x ↦ (Real.sqrt ((x + d) ^ 2 + f) - x - d)⁻¹)
      (-((R + d) / g - 1) / (g - R - d) ^ 2) R :=
    hd_S.inv hS_pos.ne'
  have hd_den : HasDerivAt
      (fun x ↦ 1 - r ^ n * (1 - k / (Real.sqrt ((x + d) ^ 2 + f) - x - d)))
      (k * r ^ n / (g * (g - R - d))) R := by
    have h1 : (fun x ↦ 1 - r ^ n * (1 - k / (Real.sqrt ((x + d) ^ 2 + f) - x - d))) =
        (fun x ↦ (1 - r ^ n) + (k * r ^ n) * (Real.sqrt ((x + d) ^ 2 + f) - x - d)⁻¹) := by
      ext x; ring
    rw [h1]
    have h2 := (hd_invS.const_mul (k * r ^ n)).const_add (1 - r ^ n)
    convert h2 using 1
    field_simp [hg_pos.ne', hS_pos.ne']
    ring
  have hd_inv_den : HasDerivAt
      (fun x ↦ (1 - r ^ n * (1 - k / (Real.sqrt ((x + d) ^ 2 + f) - x - d)))⁻¹)
      (-(k * r ^ n / (g * (g - R - d))) /
        (1 - r ^ n * (1 - k / (g - R - d))) ^ 2) R :=
    hd_den.inv hden_pos.ne'
  have hd_lin : HasDerivAt (fun x ↦ x * (1 - r ^ n) - b) (1 - r ^ n) R := by
    simpa using ((hasDerivAt_id' R).mul_const (1 - r ^ n)).sub_const b
  have hd_prod := (hd_inv_den.mul hd_lin).sub_const C_I
  have hfn : cyanSocialWelfareClosedForm lam mu c_w C_I n =
      fun x ↦ (1 - r ^ n * (1 - k / (Real.sqrt ((x + d) ^ 2 + f) - x - d)))⁻¹ *
        (x * (1 - r ^ n) - b) - C_I := by
    ext x; dsimp only [cyanSocialWelfareClosedForm]
  rw [hfn]
  convert hd_prod using 1
  change ((1 - r ^ n) * (1 - r ^ n * (1 - k / (g - R - d))) -
      k * r ^ n * (R * (1 - r ^ n) - b) / (g * (g - R - d))) /
    (1 - r ^ n * (1 - k / (g - R - d))) ^ 2 =
    -(k * r ^ n / (g * (g - R - d))) / (1 - r ^ n * (1 - k / (g - R - d))) ^ 2 *
      (R * (1 - r ^ n) - b) +
      (1 - r ^ n * (1 - k / (g - R - d)))⁻¹ * (1 - r ^ n)
  field_simp [hden_pos.ne', hg_pos.ne', hS_pos.ne']
  ring

end

end Papers.arxiv_2503_13232
