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

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2503_13232.BoundaryProperties

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Equilibrium Characterizations and Universal Existence and Uniqueness

Formalizes the equilibrium characterizations of Section 4 (`sec:find_eq`):
- Proposition 7 (`thm:no_toll`): no-inspection equilibria (`P_I^* = 0`) when `C_I ≥ C_{I,0}(R)`.
- Proposition 8 (`thm:all_toll`): full-inspection equilibrium (`P_I^* = 1, P_J^* = 0`) when
  `C_I ≤ C_{I,1}(R)`.
- Section 4.3 (`sec:somecusts`): the Scenario 1 / Scenario 2 no-balking quadratic
  (`\eqref{eqn:quad_simple}`) and its unique positive root `y^* = 1 - P_J^* ρ`, Corollary 9
  (`corol:bound_on_p*,1`), and Proposition 10 (`prop:pI,0:class`, with the sharp `C_{J,0}^3(R)`
  denominator `c_w * μ`).
- Universal existence and uniqueness (`existsUnique_nashEquilibrium`) of the symmetric Nash
  equilibrium across all valid parameters `IsValidParams`.

## Main declarations

- `proposition7_no_inspect_equilibrium`: Proposition 7 (`thm:no_toll`).
- `proposition8_all_inspect_equilibrium`: Proposition 8 (`thm:all_toll`).
- `all_inspect_equilibrium_of_CI_zero`: Zero-inspection-cost full-inspection equilibrium
  (`C_I = 0`).
- `noBalkQuadCoeffA`, `noBalkQuadCoeffB`, `noBalkQuadY`, `noBalkEquilJoinProb`,
  `noBalkQuadY_props`, `utilityDiff_noBalk_eq_zero_iff`, `scenario1_some_inspect_equilibrium`:
  Section 4.3 no-balking quadratic (`\eqref{eqn:quad_simple}`) and Scenario 1 interior equilibrium.
- `corollary9_scenario2_noBalk`: Corollary 9 (`corol:bound_on_p*,1`).
- `noBlindJoinEquilInspectProb`, `proposition10_scenario3_no_blind_join`: Proposition 10
  (`prop:pI,0:class`, sharp repair).
- `continuousOn_utilityInspect_valid`, `continuousOn_utilityJoin_valid`: Continuity of `U_I` and
  `U_J` on valid strategy pairs.
- `brown_equilibrium_payoffs_zero`: Interior three-strategy ("Brown") equilibrium payoff-zero
  characterization (`P_I, P_J, P_B > 0` iff `U_I = U_J = 0`).
- `existsUnique_nashEquilibrium`: Existence and uniqueness of a valid Nash equilibrium for all
  `IsValidParams lam mu R c_w C_I`.

## Source correspondence

- `PriceofInfo.tex`, Sections 4.1–4.3 (`sec:no_custs`,
  `sec:all_custs`, `sec:somecusts`), Proposition 7 (`thm:no_toll`), Proposition 8 (`thm:all_toll`),
  `\eqref{eqn:quad_simple}`, Corollary 9 (`corol:bound_on_p*,1`), and Proposition 10
  (`prop:pI,0:class`).

## Formalization Notes

- Proposition 10 (`prop:pI,0:class`) is proved with the dimensionally sharp upper threshold
  `costNoBlindJoin3 mu R c_w = (R * mu - c_w) * (2 * c_w - R * mu) / (c_w * mu)`. See
  `Papers/arxiv_2503_13232/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2503_13232

noncomputable section

private lemma isNashEquilibrium_mk {lam mu R c_w C_I P_I P_J : ℝ}
    (hs : IsValidStrategy P_I P_J)
    (hI : 0 < P_I →
      utilityJoin lam mu R c_w P_I P_J ≤ utilityInspect lam mu R c_w C_I P_I P_J ∧
      0 ≤ utilityInspect lam mu R c_w C_I P_I P_J)
    (hJ : 0 < P_J →
      utilityInspect lam mu R c_w C_I P_I P_J ≤ utilityJoin lam mu R c_w P_I P_J ∧
      0 ≤ utilityJoin lam mu R c_w P_I P_J)
    (hB : 0 < balkProb P_I P_J →
      utilityInspect lam mu R c_w C_I P_I P_J ≤ 0 ∧
      utilityJoin lam mu R c_w P_I P_J ≤ 0) :
    IsNashEquilibrium lam mu R c_w C_I P_I P_J :=
  (isNashEquilibrium_def lam mu R c_w C_I P_I P_J).mpr ⟨hs, hI, hJ, hB⟩

/-- Proposition 7 (`thm:no_toll`): for any valid parameters, `C_{I,0}(R) ≤ C_I` iff the unique
Nash equilibrium has `P_I^* = 0` — specifically `(0, 1)` when `R > c_w / (μ - λ)` (Scenario 1,
Table 1) and `(0, \tilde{P}_J)` when `R ≤ c_w / (μ - λ)` (Scenarios 2 and 3, Table 1). -/
theorem proposition7_no_inspect_equilibrium {lam mu R c_w C_I : ℝ}
    (hp : IsValidParams lam mu R c_w C_I) :
    (costNoInspect lam mu R c_w ≤ C_I ↔
      ∃ P_J : ℝ, IsNashEquilibrium lam mu R c_w C_I 0 P_J) ∧
    (costNoInspect lam mu R c_w ≤ C_I →
      ((c_w / (mu - lam) < R → IsNashEquilibrium lam mu R c_w C_I 0 1) ∧
       (R ≤ c_w / (mu - lam) →
         IsNashEquilibrium lam mu R c_w C_I 0 (blindJoinEquilNoInspect lam mu R c_w)))) ∧
    (costNoInspect lam mu R c_w ≤ C_I →
      ∀ P_I P_J : ℝ, IsNashEquilibrium lam mu R c_w C_I P_I P_J → P_I = 0) := by
  have hb := hp.toBase
  have hp_raw := isValidBaseParams_iff.mp hb
  have hml : 0 < mu - lam := sub_pos.mpr hp_raw.2.1
  obtain ⟨hPJ_pos, hPJ_le_iff, hUJ_eq0⟩ := blindJoinEquilNoInspect_props hb
  have hex_of_le : costNoInspect lam mu R c_w ≤ C_I →
      (c_w / (mu - lam) < R → IsNashEquilibrium lam mu R c_w C_I 0 1) ∧
      (R ≤ c_w / (mu - lam) →
        IsNashEquilibrium lam mu R c_w C_I 0 (blindJoinEquilNoInspect lam mu R c_w)) := by
    intro hCI
    rw [costNoInspect_def] at hCI
    refine ⟨fun hgt ↦ ?_, fun hle ↦ ?_⟩
    · rw [ite_eq_right (not_le.mpr hgt)] at hCI
      have hUI_le := (costNoInspect1_le_iff_utilityInspect_le_utilityJoin hb).1 hCI
      have hUJ_pos : 0 < utilityJoin lam mu R c_w 0 1 := by
        rw [utilityJoin_zero_left hb zero_le_one le_rfl, mul_one]
        linarith [(div_lt_iff₀ hml).1 hgt]
      have hs01 : IsValidStrategy 0 1 := isValidStrategy_iff.mpr ⟨le_rfl, zero_le_one, by norm_num⟩
      refine (isNashEquilibrium_def lam mu R c_w C_I 0 1).mpr
        ⟨hs01, fun h0 ↦ False.elim (lt_irrefl 0 h0),
          fun _ ↦ ⟨hUI_le, hUJ_pos.le⟩, fun hB ↦ ?_⟩
      rw [balkProb_apply] at hB
      linarith
    · rw [ite_eq_left hle] at hCI
      have hUI_le0 := (costNoInspect23_le_iff_utilityInspect_le_zero hb hle).1 hCI
      have hPJ_le1 : blindJoinEquilNoInspect lam mu R c_w ≤ 1 := hPJ_le_iff.2 hle
      have hUJ0 := hUJ_eq0 hPJ_le1
      have hs0PJ : IsValidStrategy 0 (blindJoinEquilNoInspect lam mu R c_w) :=
        isValidStrategy_iff.mpr ⟨le_rfl, hPJ_pos.le, by linarith⟩
      refine (isNashEquilibrium_def lam mu R c_w C_I 0 (blindJoinEquilNoInspect lam mu R c_w)).mpr
        ⟨hs0PJ, fun h0 ↦ False.elim (lt_irrefl 0 h0),
          fun _ ↦ ⟨by linarith, by linarith⟩, fun _ ↦ ⟨hUI_le0, by linarith⟩⟩
  have hle_of_eq : ∀ P_J : ℝ, IsNashEquilibrium lam mu R c_w C_I 0 P_J →
      costNoInspect lam mu R c_w ≤ C_I := by
    intro P_J heq
    have heq_raw := (isNashEquilibrium_def lam mu R c_w C_I 0 P_J).mp heq
    have hs_raw := isValidStrategy_iff.mp heq_raw.1
    rw [costNoInspect_def]
    split_ifs with hle
    · have hPJ_le1 : blindJoinEquilNoInspect lam mu R c_w ≤ 1 := hPJ_le_iff.2 hle
      have hPJ_eq : P_J = blindJoinEquilNoInspect lam mu R c_w := by
        have hpos_zero : 0 < utilityJoin lam mu R c_w 0 0 := by
          rw [utilityJoin_zero_left hb le_rfl zero_le_one]
          simp only [mul_zero, sub_zero]
          linarith [(div_lt_iff₀ hb.mu_pos).2 hp_raw.2.2.2]
        have hPJ_gt0 : 0 < P_J := by
          by_contra h0
          have hPJ0 : P_J = 0 := le_antisymm (not_lt.mp h0) hs_raw.2.1
          subst hPJ0
          have hB_pos : 0 < balkProb 0 0 := by rw [balkProb_apply]; norm_num
          linarith [(heq_raw.2.2.2 hB_pos).2]
        have hUJ_ge0 : 0 ≤ utilityJoin lam mu R c_w 0 P_J := (heq_raw.2.2.1 hPJ_gt0).2
        by_cases hPJ1 : P_J = 1
        · subst hPJ1
          have hB_eq : R - c_w / (mu - lam) ≥ 0 := by
            rw [utilityJoin_zero_left hb zero_le_one le_rfl, mul_one] at hUJ_ge0
            exact hUJ_ge0
          have hR_eq : R = c_w / (mu - lam) := le_antisymm hle (by linarith)
          rw [blindJoinEquilNoInspect_apply, hR_eq]
          field_simp [hml.ne', hb.reward_pos.ne', hp_raw.1.ne', hp_raw.2.2.1.ne']
          ring
        · have hB_pos : 0 < balkProb 0 P_J := by
            rw [balkProb_apply]
            have : P_J < 1 := lt_of_le_of_ne (by linarith [hs_raw.2.2]) hPJ1
            linarith
          have hUJ0' : utilityJoin lam mu R c_w 0 P_J = 0 :=
            le_antisymm (heq_raw.2.2.2 hB_pos).2 hUJ_ge0
          rw [utilityJoin_zero_left hb hs_raw.2.1 (by linarith [hs_raw.2.2]),
            sub_eq_zero] at hUJ0'
          rw [blindJoinEquilNoInspect_apply]
          have hden : mu - lam * P_J > 0 := by
            nlinarith [hs_raw.2.2, hp_raw.2.1, hp_raw.1]
          have hmul := (eq_div_iff hden.ne').mp hUJ0'
          field_simp [hb.reward_pos.ne', hp_raw.1.ne']
          linarith
      subst hPJ_eq
      rw [costNoInspect23_le_iff_utilityInspect_le_zero hb hle]
      have hUI_le_UJ := (heq_raw.2.2.1 hPJ_pos).1
      linarith [hUJ_eq0 hPJ_le1]
    · have hgt : c_w / (mu - lam) < R := not_le.mp hle
      have hS1 : Scenario1 lam mu R c_w := scenario1_iff.mpr hgt
      have hB0 := scenario1_eq_noBalk hb hS1 heq
      rw [balkProb_apply] at hB0
      have hPJ1 : P_J = 1 := by linarith
      subst hPJ1
      rw [costNoInspect1_le_iff_utilityInspect_le_utilityJoin hb]
      exact (heq_raw.2.2.1 one_pos).1
  refine ⟨⟨fun hCI ↦ ?_, fun ⟨P_J, heq⟩ ↦ hle_of_eq P_J heq⟩, hex_of_le,
    fun hCI P_I P_J heq ↦ ?_⟩
  · by_cases hle : R ≤ c_w / (mu - lam)
    · exact ⟨blindJoinEquilNoInspect lam mu R c_w, (hex_of_le hCI).2 hle⟩
    · exact ⟨1, (hex_of_le hCI).1 (not_le.mp hle)⟩
  · by_cases hle : R ≤ c_w / (mu - lam)
    · exact (nashEquilibrium_unique hb heq ((hex_of_le hCI).2 hle)).1
    · exact (nashEquilibrium_unique hb heq ((hex_of_le hCI).1 (not_le.mp hle))).1

/-- Proposition 8 (`thm:all_toll`): for any valid parameters, `C_I ≤ C_{I,1}(R)` iff `(1, 0)` is
the unique Nash equilibrium. -/
theorem proposition8_all_inspect_equilibrium {lam mu R c_w C_I : ℝ}
    (hp : IsValidParams lam mu R c_w C_I) :
    (C_I ≤ costAllInspect lam mu R c_w ↔
      IsNashEquilibrium lam mu R c_w C_I 1 0) ∧
    (C_I ≤ costAllInspect lam mu R c_w →
      ∀ P_I P_J : ℝ, IsNashEquilibrium lam mu R c_w C_I P_I P_J → P_I = 1 ∧ P_J = 0) := by
  have hb := hp.toBase
  have hp_raw := isValidBaseParams_iff.mp hb
  have hs10 : IsValidStrategy 1 0 := isValidStrategy_iff.mpr ⟨zero_le_one, le_rfl, by norm_num⟩
  have hiff : C_I ≤ costAllInspect lam mu R c_w ↔
      IsNashEquilibrium lam mu R c_w C_I 1 0 := by
    rw [costAllInspect_def]
    split_ifs with hR3
    · have hS3 : Scenario3 lam mu R c_w :=
        scenario3_iff.mpr ⟨(div_lt_iff₀ hb.mu_pos).2 hp_raw.2.2.2, hR3⟩
      obtain ⟨hUJ_iff, hne1⟩ := proposition6_scenario3_iff hb
      have hUJ_le0 : utilityJoin lam mu R c_w 1 0 ≤ 0 := hUJ_iff.2 hS3
      rw [le_costAllInspect3_iff_zero_le_utilityInspect hb (hne1 hS3)]
      constructor
      · intro hUI_ge0
        refine (isNashEquilibrium_def lam mu R c_w C_I 1 0).mpr ⟨hs10,
          fun _ ↦ ⟨le_trans hUJ_le0 hUI_ge0, hUI_ge0⟩,
          fun h0 ↦ False.elim (lt_irrefl 0 h0),
          fun hB ↦ ?_⟩
        rw [balkProb_apply] at hB
        linarith
      · intro heq
        exact (((isNashEquilibrium_def lam mu R c_w C_I 1 0).mp heq).2.1 one_pos).2
    · have hnotS3 : ¬ Scenario3 lam mu R c_w := fun h ↦ hR3 (scenario3_iff.mp h).2
      have hUJ_gt0 : 0 < utilityJoin lam mu R c_w 1 0 :=
        not_le.mp fun hle ↦ hnotS3 ((proposition6_scenario3_iff hb).1.1 hle)
      rw [le_costAllInspect12_iff_utilityJoin_le_utilityInspect hb]
      constructor
      · intro hle
        refine (isNashEquilibrium_def lam mu R c_w C_I 1 0).mpr ⟨hs10,
          fun _ ↦ ⟨hle, le_trans hUJ_gt0.le hle⟩,
          fun h0 ↦ False.elim (lt_irrefl 0 h0),
          fun hB ↦ ?_⟩
        rw [balkProb_apply] at hB
        linarith
      · intro heq
        exact (((isNashEquilibrium_def lam mu R c_w C_I 1 0).mp heq).2.1 one_pos).1
  refine ⟨hiff, fun hCI P_I P_J heq ↦ ?_⟩
  exact nashEquilibrium_unique hb heq (hiff.1 hCI)

/-- Zero-inspection-cost specialization of Proposition 8 (`sec:all_custs`): when `C_I = 0`,
`(1, 0)` is the unique Nash equilibrium under any valid base parameters. -/
theorem all_inspect_equilibrium_of_CI_zero {lam mu R c_w : ℝ}
    (hb : IsValidBaseParams lam mu R c_w) :
    IsNashEquilibrium lam mu R c_w 0 1 0 ∧
      ∀ P_I P_J : ℝ, IsNashEquilibrium lam mu R c_w 0 P_I P_J → P_I = 1 ∧ P_J = 0 := by
  have hp : IsValidParams lam mu R c_w 0 := isValidParams_iff.mpr ⟨hb, le_rfl⟩
  have hle : (0 : ℝ) ≤ costAllInspect lam mu R c_w := costAllInspect_nonneg hb
  have hprop := proposition8_all_inspect_equilibrium hp
  exact ⟨hprop.1.1 hle, hprop.2 hle⟩

/-- Quadratic coefficient `A = C_I * (ρ^{-n_e} - 1) / (1 - ρ)` in `\eqref{eqn:quad_simple}`. -/
def noBalkQuadCoeffA (lam mu R c_w C_I : ℝ) : ℝ :=
  let n := naorThreshold mu R c_w
  let r := trafficIntensity lam mu
  C_I * ((r ^ n)⁻¹ - 1) / (1 - r)

lemma noBalkQuadCoeffA_def (lam mu R c_w C_I : ℝ) :
    noBalkQuadCoeffA lam mu R c_w C_I =
      C_I * ((trafficIntensity lam mu ^ naorThreshold mu R c_w)⁻¹ - 1) /
        (1 - trafficIntensity lam mu) := by
  dsimp only [noBalkQuadCoeffA]

/-- Linear coefficient `B = C_I + R - c_w * n_e / μ` in `\eqref{eqn:quad_simple}`. -/
def noBalkQuadCoeffB (mu R c_w C_I : ℝ) : ℝ :=
  C_I + R - c_w * (naorThreshold mu R c_w : ℝ) / mu

lemma noBalkQuadCoeffB_def (mu R c_w C_I : ℝ) :
    noBalkQuadCoeffB mu R c_w C_I = C_I + R - c_w * (naorThreshold mu R c_w : ℝ) / mu := by
  dsimp only [noBalkQuadCoeffB]

/-- Positive root `y^*` of the Scenario 1 / Scenario 2 no-balking quadratic
`A * y^2 + B * y - c_w / μ = 0` (`\eqref{eqn:quad_simple}`, with `y^* = c_w / (μ * B)` when
`C_I = 0`). -/
def noBalkQuadY (lam mu R c_w C_I : ℝ) : ℝ :=
  let A := noBalkQuadCoeffA lam mu R c_w C_I
  let B := noBalkQuadCoeffB mu R c_w C_I
  if C_I = 0 then
    c_w / (mu * B)
  else
    (-B + Real.sqrt (B ^ 2 + 4 * A * (c_w / mu))) / (2 * A)

lemma noBalkQuadY_def (lam mu R c_w C_I : ℝ) :
    noBalkQuadY lam mu R c_w C_I =
      if C_I = 0 then
        c_w / (mu * noBalkQuadCoeffB mu R c_w C_I)
      else
        (-noBalkQuadCoeffB mu R c_w C_I +
          Real.sqrt (noBalkQuadCoeffB mu R c_w C_I ^ 2 +
            4 * noBalkQuadCoeffA lam mu R c_w C_I * (c_w / mu))) /
          (2 * noBalkQuadCoeffA lam mu R c_w C_I) := by
  dsimp only [noBalkQuadY]

/-- Candidate blind-joining probability `P_J^* = (1 - y^*) / ρ` from `\eqref{eqn:quad_simple}`. -/
def noBalkEquilJoinProb (lam mu R c_w C_I : ℝ) : ℝ :=
  (1 - noBalkQuadY lam mu R c_w C_I) / trafficIntensity lam mu

lemma noBalkEquilJoinProb_def (lam mu R c_w C_I : ℝ) :
    noBalkEquilJoinProb lam mu R c_w C_I =
      (1 - noBalkQuadY lam mu R c_w C_I) / trafficIntensity lam mu := by
  dsimp only [noBalkEquilJoinProb]

/-- Positivity of `A` (for `C_I > 0`), `B`, and `y^*`, and quadratic root identity
`A * (y^*)^2 + B * y^* - c_w / μ = 0` (`\eqref{eqn:quad_simple}`). -/
lemma noBalkQuadY_props {lam mu R c_w C_I : ℝ} (hp : IsValidParams lam mu R c_w C_I) :
    0 < noBalkQuadCoeffB mu R c_w C_I ∧
      (0 < C_I → 0 < noBalkQuadCoeffA lam mu R c_w C_I) ∧
      0 < noBalkQuadY lam mu R c_w C_I ∧
      noBalkQuadCoeffA lam mu R c_w C_I * noBalkQuadY lam mu R c_w C_I ^ 2 +
        noBalkQuadCoeffB mu R c_w C_I * noBalkQuadY lam mu R c_w C_I - c_w / mu = 0 ∧
      ∀ y : ℝ, 0 < y →
        noBalkQuadCoeffA lam mu R c_w C_I * y ^ 2 +
          noBalkQuadCoeffB mu R c_w C_I * y - c_w / mu = 0 →
        y = noBalkQuadY lam mu R c_w C_I := by
  have hb := hp.toBase
  have hp_raw := isValidBaseParams_iff.mp hb
  have hCI0 : 0 ≤ C_I := (isValidParams_iff.mp hp).2
  have hlam : 0 < lam := hp_raw.1
  have hlmu : lam < mu := hp_raw.2.1
  have hcw : 0 < c_w := hp_raw.2.2.1
  have hmu : 0 < mu := hb.mu_pos
  have hr_pos : 0 < lam / mu := div_pos hlam hmu
  have hr1 : lam / mu < 1 := (div_lt_one hmu).2 hlmu
  have hn1 : 1 ≤ naorThreshold mu R c_w := one_le_naorThreshold hcw hp_raw.2.2.2
  have hn_lt : c_w * (naorThreshold mu R c_w : ℝ) / mu < R := by
    have := naorThreshold_mul_lt hcw hp_raw.2.2.2
    exact (div_lt_iff₀ hmu).2 (by linarith)
  have hB_pos : 0 < noBalkQuadCoeffB mu R c_w C_I := by
    rw [noBalkQuadCoeffB_def]; linarith
  have hA_pos : 0 < C_I → 0 < noBalkQuadCoeffA lam mu R c_w C_I := by
    intro hCI
    rw [noBalkQuadCoeffA_def, trafficIntensity_apply]
    have hpow_lt1 : (lam / mu) ^ naorThreshold mu R c_w < 1 :=
      pow_lt_one₀ hr_pos.le hr1 (by omega)
    have hpow_pos : 0 < (lam / mu) ^ naorThreshold mu R c_w := pow_pos hr_pos _
    have hinv_gt1 : 1 < ((lam / mu) ^ naorThreshold mu R c_w)⁻¹ :=
      (one_lt_inv₀ hpow_pos).2 hpow_lt1
    exact div_pos (mul_pos hCI (sub_pos.mpr hinv_gt1)) (sub_pos.mpr hr1)
  have hA_nonneg : 0 ≤ noBalkQuadCoeffA lam mu R c_w C_I := by
    rcases eq_or_lt_of_le hCI0 with rfl | hpos
    · rw [noBalkQuadCoeffA_def]; simp
    · exact (hA_pos hpos).le
  have hyStar_pos : 0 < noBalkQuadY lam mu R c_w C_I := by
    rw [noBalkQuadY_def]
    split_ifs with h0
    · exact div_pos hcw (mul_pos hmu hB_pos)
    · have hAp := hA_pos (lt_of_le_of_ne hCI0 (Ne.symm h0))
      have hrad : noBalkQuadCoeffB mu R c_w C_I ^ 2 <
          noBalkQuadCoeffB mu R c_w C_I ^ 2 +
            4 * noBalkQuadCoeffA lam mu R c_w C_I * (c_w / mu) := by
        linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hAp) (div_pos hcw hmu)]
      have hlt_sqrt : noBalkQuadCoeffB mu R c_w C_I <
          Real.sqrt (noBalkQuadCoeffB mu R c_w C_I ^ 2 +
            4 * noBalkQuadCoeffA lam mu R c_w C_I * (c_w / mu)) := by
        calc noBalkQuadCoeffB mu R c_w C_I
            = Real.sqrt (noBalkQuadCoeffB mu R c_w C_I ^ 2) := (Real.sqrt_sq hB_pos.le).symm
          _ < Real.sqrt (noBalkQuadCoeffB mu R c_w C_I ^ 2 +
              4 * noBalkQuadCoeffA lam mu R c_w C_I * (c_w / mu)) :=
            Real.sqrt_lt_sqrt (sq_nonneg _) hrad
      exact div_pos (by linarith) (by linarith)
  have hyStar_root :
      noBalkQuadCoeffA lam mu R c_w C_I * noBalkQuadY lam mu R c_w C_I ^ 2 +
        noBalkQuadCoeffB mu R c_w C_I * noBalkQuadY lam mu R c_w C_I - c_w / mu = 0 := by
    rw [noBalkQuadY_def]
    split_ifs with h0
    · have hA0 : noBalkQuadCoeffA lam mu R c_w C_I = 0 := by
        rw [noBalkQuadCoeffA_def, h0]; simp
      rw [hA0, zero_mul, zero_add]
      field_simp [hmu.ne', hB_pos.ne']
      ring
    · have hAp := hA_pos (lt_of_le_of_ne hCI0 (Ne.symm h0))
      set A := noBalkQuadCoeffA lam mu R c_w C_I
      set B := noBalkQuadCoeffB mu R c_w C_I
      set S := Real.sqrt (B ^ 2 + 4 * A * (c_w / mu))
      have hS2 : S ^ 2 = B ^ 2 + 4 * A * (c_w / mu) := Real.sq_sqrt (by positivity)
      have h2A : 2 * A ≠ 0 := by linarith
      field_simp [h2A, hmu.ne']
      ring_nf
      rw [hS2]
      field_simp [hmu.ne']
      ring
  refine ⟨hB_pos, hA_pos, hyStar_pos, hyStar_root, fun y hy hroot ↦ ?_⟩
  set A := noBalkQuadCoeffA lam mu R c_w C_I
  set B := noBalkQuadCoeffB mu R c_w C_I
  set yStar := noBalkQuadY lam mu R c_w C_I
  have hdiff : (y - yStar) * (A * (y + yStar) + B) = 0 := by nlinarith
  have hfactor_pos : 0 < A * (y + yStar) + B := by nlinarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hfactor_pos.ne')

/-- Reduction of `U_{J-I}(1 - P_J, P_J)` to the quadratic `A * y^2 + B * y - c_w / μ` in
`y = 1 - P_J * ρ` (`\eqref{eqn:quad_simple}`). -/
lemma utilityDiff_noBalk_eq_quad {lam mu R c_w C_I P_J : ℝ}
    (hp : IsValidBaseParams lam mu R c_w) (hPJ0 : 0 ≤ P_J) (hPJ1 : P_J ≤ 1) :
    let r := trafficIntensity lam mu
    let n := naorThreshold mu R c_w
    let y := 1 - P_J * r
    utilityDiff lam mu R c_w C_I (1 - P_J) P_J =
      r ^ n * (1 - r) / (y * (y + (1 - r - y) * r ^ n)) *
        (noBalkQuadCoeffA lam mu R c_w C_I * y ^ 2 +
          noBalkQuadCoeffB mu R c_w C_I * y - c_w / mu) := by
  dsimp only
  have hs : IsValidStrategy (1 - P_J) P_J :=
    isValidStrategy_iff.mpr ⟨by linarith, hPJ0, by linarith⟩
  have hp_raw := isValidBaseParams_iff.mp hp
  have hmu : 0 < mu := hp.mu_pos
  have hr_pos : 0 < lam / mu := div_pos hp_raw.1 hmu
  have hr1 : lam / mu < 1 := (div_lt_one hmu).2 hp_raw.2.1
  rw [utilityDiff_eq hp hs, noBalkQuadCoeffA_def, noBalkQuadCoeffB_def]
  simp only [belowTrafficIntensity_apply, aboveTrafficIntensity_apply, trafficIntensity_apply,
    sub_add_cancel, one_mul]
  set r := lam / mu
  set n := naorThreshold mu R c_w
  have hy_pos : 0 < 1 - P_J * r := by
    have : P_J * r ≤ r := mul_le_of_le_one_left hr_pos.le hPJ1
    linarith
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hrn_pos : 0 < r ^ n := pow_pos hr_pos n
  have hden1 : 1 - P_J * r + (P_J * r - r) * r ^ n =
      1 - P_J * r + (1 - r - (1 - P_J * r)) * r ^ n := by ring
  have hden2_pos : 0 < 1 - P_J * r + (1 - r - (1 - P_J * r)) * r ^ n := by
    have hpow_le : r ^ n ≤ 1 := pow_le_one₀ hr_pos.le hr1.le
    have hmul_le : (r - P_J * r) * r ^ n ≤ r - P_J * r :=
      mul_le_of_le_one_right (by nlinarith) hpow_le
    linarith [hden1]
  rw [hden1]
  rw [mul_comm (1 - r - (1 - P_J * r)) (r ^ n)] at hden2_pos ⊢
  generalize hX : 1 - P_J * r = X at *
  generalize hY : X + r ^ n * (1 - r - X) = Y at *
  field_simp [hmu.ne', hy_pos.ne', hden2_pos.ne', h1r.ne', hrn_pos.ne']
  rw [← hY, ← hX]
  ring

/-- Equivalence `U_{J-I}(1 - P_J, P_J) = 0 ↔ P_J = P_J^*` for `P_J ∈ [0, 1]`
(Section 4.3, `\eqref{eqn:quad_simple}`). -/
lemma utilityDiff_noBalk_eq_zero_iff {lam mu R c_w C_I P_J : ℝ}
    (hp : IsValidParams lam mu R c_w C_I) (hPJ0 : 0 ≤ P_J) (hPJ1 : P_J ≤ 1) :
    utilityDiff lam mu R c_w C_I (1 - P_J) P_J = 0 ↔
      P_J = noBalkEquilJoinProb lam mu R c_w C_I := by
  have hb := hp.toBase
  have hp_raw := isValidBaseParams_iff.mp hb
  have hr_pos : 0 < trafficIntensity lam mu := by
    rw [trafficIntensity_apply]; exact div_pos hp_raw.1 hb.mu_pos
  have hr1 : trafficIntensity lam mu < 1 := by
    rw [trafficIntensity_apply]; exact (div_lt_one hb.mu_pos).2 hp_raw.2.1
  rw [utilityDiff_noBalk_eq_quad hb hPJ0 hPJ1]
  set r := trafficIntensity lam mu
  set n := naorThreshold mu R c_w
  set y := 1 - P_J * r
  have hy_pos : 0 < y := by
    have : P_J * r ≤ r := mul_le_of_le_one_left hr_pos.le hPJ1
    linarith
  have hden_pos : 0 < y * (y + (1 - r - y) * r ^ n) := by
    have hrn_pos : 0 < r ^ n := pow_pos hr_pos n
    have hpow_le : r ^ n ≤ 1 := pow_le_one₀ hr_pos.le hr1.le
    have hsub_y : 1 - r - y = -(r - P_J * r) := by change 1 - r - (1 - P_J * r) = _; ring
    have hmul_le : (r - P_J * r) * r ^ n ≤ r - P_J * r :=
      mul_le_of_le_one_right (by nlinarith) hpow_le
    have h2 : 0 < y + (1 - r - y) * r ^ n := by rw [hsub_y]; linarith
    exact mul_pos hy_pos h2
  have hpref_pos : 0 < r ^ n * (1 - r) / (y * (y + (1 - r - y) * r ^ n)) :=
    div_pos (mul_pos (pow_pos hr_pos n) (sub_pos.mpr hr1)) hden_pos
  rw [mul_eq_zero, or_iff_right hpref_pos.ne']
  obtain ⟨_, _, _, hyStar_root, hy_unique⟩ := noBalkQuadY_props hp
  constructor
  · intro hroot
    have hy_eq := hy_unique y hy_pos hroot
    rw [noBalkEquilJoinProb_def, ← hy_eq]
    change P_J = (1 - (1 - P_J * r)) / r
    field_simp [hr_pos.ne']
    ring
  · intro hPJ_eq
    have hy_eq : y = noBalkQuadY lam mu R c_w C_I := by
      change 1 - P_J * r = _
      rw [hPJ_eq, noBalkEquilJoinProb_def]
      change 1 - (1 - noBalkQuadY lam mu R c_w C_I) / r * r = _
      field_simp [hr_pos.ne']
      ring
    rwa [hy_eq]

/-- Bounds `0 < P_J^* < 1` when `C_{I,1}^{1,2}(R) < C_I < C_{I,0}^1(R)` (and endpoint values
`P_J^* = 0` at `C_I = C_{I,1}^{1,2}(R)` and `P_J^* = 1` at `C_I = C_{I,0}^1(R)`). -/
lemma noBalkEquilJoinProb_bounds {lam mu R c_w C_I : ℝ}
    (hp : IsValidParams lam mu R c_w C_I) :
    (C_I = costAllInspect12 lam mu R c_w → noBalkEquilJoinProb lam mu R c_w C_I = 0) ∧
    (C_I = costNoInspect1 lam mu R c_w → noBalkEquilJoinProb lam mu R c_w C_I = 1) ∧
    (costAllInspect12 lam mu R c_w < C_I → 0 < noBalkEquilJoinProb lam mu R c_w C_I) ∧
    (C_I < costNoInspect1 lam mu R c_w → noBalkEquilJoinProb lam mu R c_w C_I < 1) := by
  have hb := hp.toBase
  have hp_raw := isValidBaseParams_iff.mp hb
  have hr_pos : 0 < trafficIntensity lam mu := by
    rw [trafficIntensity_apply]; exact div_pos hp_raw.1 hb.mu_pos
  have hr1 : trafficIntensity lam mu < 1 := by
    rw [trafficIntensity_apply]; exact (div_lt_one hb.mu_pos).2 hp_raw.2.1
  obtain ⟨hB_pos, hA_pos, hyStar_pos, hyStar_root, _⟩ := noBalkQuadY_props hp
  have hCI0 : 0 ≤ C_I := (isValidParams_iff.mp hp).2
  have hA_nonneg : 0 ≤ noBalkQuadCoeffA lam mu R c_w C_I := by
    rcases eq_or_lt_of_le hCI0 with rfl | hpos
    · rw [noBalkQuadCoeffA_def]; simp
    · exact (hA_pos hpos).le
  set q := fun y : ℝ ↦
    noBalkQuadCoeffA lam mu R c_w C_I * y ^ 2 + noBalkQuadCoeffB mu R c_w C_I * y - c_w / mu
  have hq_mono : ∀ {y1 y2 : ℝ}, 0 ≤ y1 → 0 ≤ y2 → (y1 < y2 ↔ q y1 < q y2) := by
    intro y1 y2 hy1 hy2
    dsimp only [q]
    constructor
    · intro hlt
      have hdiff : (noBalkQuadCoeffA lam mu R c_w C_I * y2 ^ 2 +
          noBalkQuadCoeffB mu R c_w C_I * y2 - c_w / mu) -
          (noBalkQuadCoeffA lam mu R c_w C_I * y1 ^ 2 +
            noBalkQuadCoeffB mu R c_w C_I * y1 - c_w / mu) =
          (y2 - y1) * (noBalkQuadCoeffA lam mu R c_w C_I * (y1 + y2) +
            noBalkQuadCoeffB mu R c_w C_I) := by ring
      have hpos : 0 < (y2 - y1) * (noBalkQuadCoeffA lam mu R c_w C_I * (y1 + y2) +
          noBalkQuadCoeffB mu R c_w C_I) :=
        mul_pos (sub_pos.mpr hlt) (by nlinarith)
      linarith
    · intro hqlt
      by_contra hge
      have hle : y2 ≤ y1 := not_lt.mp hge
      have hdiff : (noBalkQuadCoeffA lam mu R c_w C_I * y1 ^ 2 +
          noBalkQuadCoeffB mu R c_w C_I * y1 - c_w / mu) -
          (noBalkQuadCoeffA lam mu R c_w C_I * y2 ^ 2 +
            noBalkQuadCoeffB mu R c_w C_I * y2 - c_w / mu) =
          (y1 - y2) * (noBalkQuadCoeffA lam mu R c_w C_I * (y1 + y2) +
            noBalkQuadCoeffB mu R c_w C_I) := by ring
      have hnonneg : 0 ≤ (y1 - y2) * (noBalkQuadCoeffA lam mu R c_w C_I * (y1 + y2) +
          noBalkQuadCoeffB mu R c_w C_I) :=
        mul_nonneg (sub_nonneg.mpr hle) (by nlinarith)
      linarith
  have hq1_sign :
      utilityDiff lam mu R c_w C_I 1 0 =
        trafficIntensity lam mu ^ naorThreshold mu R c_w * (1 - trafficIntensity lam mu) /
          (1 - trafficIntensity lam mu * trafficIntensity lam mu ^ naorThreshold mu R c_w) *
          q 1 := by
    have h0 := utilityDiff_noBalk_eq_quad (C_I := C_I) hb le_rfl zero_le_one
    dsimp only [q] at h0 ⊢
    simp only [zero_mul, sub_zero, one_mul, one_pow] at h0 ⊢
    convert h0 using 3
    ring
  have hq1r_sign :
      utilityDiff lam mu R c_w C_I 0 1 =
        trafficIntensity lam mu ^ naorThreshold mu R c_w * (1 - trafficIntensity lam mu) /
          ((1 - trafficIntensity lam mu) * (1 - trafficIntensity lam mu)) *
          q (1 - trafficIntensity lam mu) := by
    have h1 := utilityDiff_noBalk_eq_quad (C_I := C_I) hb zero_le_one le_rfl
    dsimp only at h1
    simp only [one_mul, sub_self, zero_mul, add_zero] at h1
    exact h1
  have hcoef1_pos : 0 < trafficIntensity lam mu ^ naorThreshold mu R c_w *
      (1 - trafficIntensity lam mu) /
      (1 - trafficIntensity lam mu * trafficIntensity lam mu ^ naorThreshold mu R c_w) := by
    have hpow_le : trafficIntensity lam mu ^ naorThreshold mu R c_w ≤ 1 :=
      pow_le_one₀ hr_pos.le hr1.le
    refine div_pos (mul_pos (pow_pos hr_pos _) (sub_pos.mpr hr1)) ?_
    nlinarith
  have hcoef1r_pos : 0 < trafficIntensity lam mu ^ naorThreshold mu R c_w *
      (1 - trafficIntensity lam mu) /
      ((1 - trafficIntensity lam mu) * (1 - trafficIntensity lam mu)) :=
    div_pos (mul_pos (pow_pos hr_pos _) (sub_pos.mpr hr1))
      (mul_pos (sub_pos.mpr hr1) (sub_pos.mpr hr1))
  refine ⟨fun hEq ↦ ?_, fun hEq ↦ ?_, fun hGt ↦ ?_, fun hLt ↦ ?_⟩
  · have hUD0 : utilityDiff lam mu R c_w C_I 1 0 = 0 := by
      have h1 := (le_costAllInspect12_iff_utilityJoin_le_utilityInspect (C_I := C_I) hb).1 hEq.le
      rw [utilityDiff_def]
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmid :
            C_I + (utilityInspect lam mu R c_w C_I 1 0 - utilityJoin lam mu R c_w 1 0) ≤
              costAllInspect12 lam mu R c_w := by
          rw [le_costAllInspect12_iff_utilityJoin_le_utilityInspect hb]
          rw [utilityInspect_def, utilityInspect_def]
          dsimp only
          linarith
        linarith
      · linarith
    exact (utilityDiff_noBalk_eq_zero_iff hp le_rfl zero_le_one).1 (by simpa using hUD0) |>.symm
  · have hUD0 : utilityDiff lam mu R c_w C_I 0 1 = 0 := by
      have h1 := (costNoInspect1_le_iff_utilityInspect_le_utilityJoin (C_I := C_I) hb).1 hEq.symm.le
      rw [utilityDiff_def]
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · linarith
      · have hmid : costNoInspect1 lam mu R c_w ≤
            C_I - (utilityJoin lam mu R c_w 0 1 - utilityInspect lam mu R c_w C_I 0 1) := by
          rw [costNoInspect1_le_iff_utilityInspect_le_utilityJoin hb]
          rw [utilityInspect_def, utilityInspect_def]
          dsimp only
          linarith
        linarith
    exact (utilityDiff_noBalk_eq_zero_iff hp zero_le_one le_rfl).1 (by simpa using hUD0) |>.symm
  · have hUD_pos : 0 < utilityDiff lam mu R c_w C_I 1 0 := by
      rw [utilityDiff_def]
      have hnot := mt (le_costAllInspect12_iff_utilityJoin_le_utilityInspect (C_I := C_I) hb).2
        (not_le.mpr hGt)
      linarith
    rw [hq1_sign] at hUD_pos
    have hq1_pos : 0 < q 1 := pos_of_mul_pos_right hUD_pos hcoef1_pos.le
    have hy_lt1 : noBalkQuadY lam mu R c_w C_I < 1 :=
      (hq_mono hyStar_pos.le zero_le_one).2 (by dsimp only [q]; linarith [hyStar_root])
    rw [noBalkEquilJoinProb_def]
    exact div_pos (sub_pos.mpr hy_lt1) hr_pos
  · have hUD_neg : utilityDiff lam mu R c_w C_I 0 1 < 0 := by
      rw [utilityDiff_def]
      have hnot := mt (costNoInspect1_le_iff_utilityInspect_le_utilityJoin (C_I := C_I) hb).2
        (not_le.mpr hLt)
      linarith
    rw [hq1r_sign] at hUD_neg
    have hq1r_neg : q (1 - trafficIntensity lam mu) < 0 :=
      neg_of_mul_neg_right hUD_neg hcoef1r_pos.le
    have hy_gt : 1 - trafficIntensity lam mu < noBalkQuadY lam mu R c_w C_I :=
      (hq_mono (sub_pos.mpr hr1).le hyStar_pos.le).2 (by dsimp only [q]; linarith [hyStar_root])
    rw [noBalkEquilJoinProb_def, div_lt_one hr_pos]
    linarith

/-- Any no-balking interior root `P_J^* ∈ (0, 1)` with `U_I(1 - P_J^*, P_J^*) ≥ 0` yields the
unique Nash equilibrium `(1 - P_J^*, P_J^*)` (Scenarios 1 and 2 Cyan region). -/
lemma noBalk_interior_isNashEquilibrium {lam mu R c_w C_I : ℝ}
    (hp : IsValidParams lam mu R c_w C_I)
    (hCI_lo : costAllInspect12 lam mu R c_w < C_I)
    (hCI_hi : C_I < costNoInspect1 lam mu R c_w)
    (hUI_nonneg : 0 ≤ utilityInspect lam mu R c_w C_I
      (1 - noBalkEquilJoinProb lam mu R c_w C_I) (noBalkEquilJoinProb lam mu R c_w C_I)) :
    let P_J := noBalkEquilJoinProb lam mu R c_w C_I
    0 < P_J ∧ P_J < 1 ∧ IsNashEquilibrium lam mu R c_w C_I (1 - P_J) P_J := by
  dsimp only
  obtain ⟨_, _, hPJ_pos, hPJ_lt1⟩ := noBalkEquilJoinProb_bounds hp
  have hpos := hPJ_pos hCI_lo
  have hlt1 := hPJ_lt1 hCI_hi
  have hUD0 := (utilityDiff_noBalk_eq_zero_iff hp hpos.le hlt1.le).2 rfl
  rw [utilityDiff_def] at hUD0
  have hs : IsValidStrategy (1 - noBalkEquilJoinProb lam mu R c_w C_I)
      (noBalkEquilJoinProb lam mu R c_w C_I) :=
    isValidStrategy_iff.mpr ⟨by linarith, hpos.le, by linarith⟩
  refine ⟨hpos, hlt1, isNashEquilibrium_mk hs
    (fun _ ↦ ⟨by linarith, hUI_nonneg⟩)
    (fun _ ↦ ⟨by linarith, by linarith⟩)
    (fun hB ↦ ?_)⟩
  rw [balkProb_apply] at hB
  linarith

/-- Scenario 1 interior equilibrium characterization (Section 4.3): in Scenario 1, when
`C_{I,1}^{1,2}(R) < C_I < C_{I,0}^1(R)`, `(1 - P_J^*, P_J^*)` is the unique Nash equilibrium and
`P_J^* ∈ (0, 1)`. -/
theorem scenario1_some_inspect_equilibrium {lam mu R c_w C_I : ℝ}
    (hp : IsValidParams lam mu R c_w C_I) (hS1 : Scenario1 lam mu R c_w)
    (hCI_lo : costAllInspect12 lam mu R c_w < C_I)
    (hCI_hi : C_I < costNoInspect1 lam mu R c_w) :
    let P_J := noBalkEquilJoinProb lam mu R c_w C_I
    0 < P_J ∧ P_J < 1 ∧
      IsNashEquilibrium lam mu R c_w C_I (1 - P_J) P_J ∧
      ∀ p_I p_J : ℝ, IsNashEquilibrium lam mu R c_w C_I p_I p_J →
        p_I = 1 - P_J ∧ p_J = P_J := by
  dsimp only
  have hb := hp.toBase
  obtain ⟨_, _, hPJ_pos, hPJ_lt1⟩ := noBalkEquilJoinProb_bounds hp
  have hpos := hPJ_pos hCI_lo
  have hlt1 := hPJ_lt1 hCI_hi
  have hs : IsValidStrategy (1 - noBalkEquilJoinProb lam mu R c_w C_I)
      (noBalkEquilJoinProb lam mu R c_w C_I) :=
    isValidStrategy_iff.mpr ⟨by linarith, hpos.le, by linarith⟩
  have hUJ_pos := (lemma5_scenario1_iff hb).2 hS1 _ _ hs
  have hUD0 := (utilityDiff_noBalk_eq_zero_iff hp hpos.le hlt1.le).2 rfl
  rw [utilityDiff_def] at hUD0
  obtain ⟨_, _, heq⟩ := noBalk_interior_isNashEquilibrium hp hCI_lo hCI_hi (by linarith)
  refine ⟨hpos, hlt1, heq, fun p_I p_J heq' ↦ nashEquilibrium_unique hb heq' heq⟩

/-- Corollary 9 (`corol:bound_on_p*,1`): in Scenario 2, whenever
`C_I ∈ (C_{I,1}^{1,2}(R), \widehat{C}_{B,0}^2(R))`, the unique Nash equilibrium has `P_B = 0` and
equals `(1 - P_J^*, P_J^*)` with `P_J^* ∈ (0, 1)`. -/
theorem corollary9_scenario2_noBalk {lam mu R c_w C_I : ℝ}
    (hp : IsValidParams lam mu R c_w C_I) (hS2 : Scenario2 lam mu R c_w)
    (hCI_lo : costAllInspect12 lam mu R c_w < C_I)
    (hCI_hi : C_I < costNoBalkBound lam mu R c_w) :
    let P_J := noBalkEquilJoinProb lam mu R c_w C_I
    0 < P_J ∧ P_J < 1 ∧
      IsNashEquilibrium lam mu R c_w C_I (1 - P_J) P_J ∧
      ∀ p_I p_J : ℝ, IsNashEquilibrium lam mu R c_w C_I p_I p_J →
        balkProb p_I p_J = 0 ∧ p_I = 1 - P_J ∧ p_J = P_J := by
  dsimp only
  have hb := hp.toBase
  have hp_raw := isValidBaseParams_iff.mp hb
  have hUI01_pos : 0 < utilityInspect lam mu R c_w C_I 0 1 :=
    (utilityInspect_zero_one_pos_iff hb).2 hCI_hi
  have hUJ01_le0 : utilityJoin lam mu R c_w 0 1 ≤ 0 := by
    rw [utilityJoin_zero_left hb zero_le_one le_rfl, mul_one]
    have hR_le := (scenario2_iff.mp hS2).2
    have hml : 0 < mu - lam := sub_pos.mpr hp_raw.2.1
    linarith
  have hCI_lt_no1 : C_I < costNoInspect1 lam mu R c_w := by
    by_contra hge
    have hUI_le_UJ := (costNoInspect1_le_iff_utilityInspect_le_utilityJoin hb).1 (not_lt.mp hge)
    linarith
  obtain ⟨_, _, hPJ_pos, hPJ_lt1⟩ := noBalkEquilJoinProb_bounds hp
  have hpos := hPJ_pos hCI_lo
  have hlt1 := hPJ_lt1 hCI_lt_no1
  set P_J := noBalkEquilJoinProb lam mu R c_w C_I
  have hs_mid : IsValidStrategy (1 - P_J) P_J :=
    isValidStrategy_iff.mpr ⟨by linarith, hpos.le, by linarith⟩
  have hs01 : IsValidStrategy 0 1 := isValidStrategy_iff.mpr ⟨le_rfl, zero_le_one, by norm_num⟩
  have hUI_gt : utilityInspect lam mu R c_w C_I 0 1 <
      utilityInspect lam mu R c_w C_I (1 - P_J) P_J := by
    set d := 1 - P_J
    have hd_pos : 0 < d := sub_pos.mpr hlt1
    have hs01' : IsValidStrategy ((1 - P_J) - d) (P_J + d) := by
      convert hs01 using 1 <;> ring
    have hm := (lemma2_utilityInspect_mono hb hs_mid hd_pos (C_I := C_I)).2.2 hs01'
    rw [show (1 - P_J) - d = 0 by ring, show P_J + d = 1 by ring] at hm
    exact hm
  obtain ⟨_, _, heq⟩ := noBalk_interior_isNashEquilibrium hp hCI_lo hCI_lt_no1
    (lt_trans hUI01_pos hUI_gt).le
  refine ⟨hpos, hlt1, heq, fun p_I p_J heq' ↦ ?_⟩
  obtain ⟨rfl, rfl⟩ := nashEquilibrium_unique hb heq' heq
  exact ⟨by rw [balkProb_apply]; ring, rfl, rfl⟩

/-- Scenario 3 partial-inspection equilibrium probability
`P_I^* = (R * μ - c_w - C_I * μ) / (C_I * λ)` (`\eqref{eqn:defn_PI*}`, Proposition 10). -/
def noBlindJoinEquilInspectProb (lam mu R c_w C_I : ℝ) : ℝ :=
  (R * mu - c_w - C_I * mu) / (C_I * lam)

lemma noBlindJoinEquilInspectProb_def (lam mu R c_w C_I : ℝ) :
    noBlindJoinEquilInspectProb lam mu R c_w C_I = (R * mu - c_w - C_I * mu) / (C_I * lam) := by
  dsimp only [noBlindJoinEquilInspectProb]

/-- For fixed `C_I > 0`, `P_I^*(R)` in `\eqref{eqn:defn_PI*}` is strictly increasing in `R`
(Section 4.3). -/
lemma noBlindJoinEquilInspectProb_strictMono {lam mu c_w C_I : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hCI : 0 < C_I) :
    StrictMono (fun R ↦ noBlindJoinEquilInspectProb lam mu R c_w C_I) := by
  intro R1 R2 h12
  simp only [noBlindJoinEquilInspectProb_def]
  exact div_lt_div_of_pos_right
    (sub_lt_sub_right (sub_lt_sub_right (mul_lt_mul_of_pos_right h12 hmu) c_w) (C_I * mu))
    (mul_pos hCI hlam)

/-- Proposition 10 (`prop:pI,0:class`, sharp repair): in Scenario 3, when
`C_{I,1}^3(R) ≤ C_I ≤ C_{J,0}^3(R)` (with `C_{J,0}^3(R) = (R μ - c_w)(2 c_w - R μ) / (c_w μ)`),
the unique Nash equilibrium is `(P_I^*, 0)` (equal to `(1, 0)` at `C_I = C_{I,1}^3(R)`, and with
`P_I^* ∈ (0, 1)` when `C_{I,1}^3(R) < C_I ≤ C_{J,0}^3(R)`). Conversely, for `P_I ∈ (0, 1)`,
`(P_I, 0)` is a Nash equilibrium iff `C_{I,1}^3(R) < C_I ≤ C_{J,0}^3(R)` and `P_I = P_I^*`. -/
theorem proposition10_scenario3_no_blind_join {lam mu R c_w C_I : ℝ}
    (hp : IsValidParams lam mu R c_w C_I) (hS3 : Scenario3 lam mu R c_w) :
    (costAllInspect3 lam mu R c_w < C_I ∧ C_I ≤ costNoBlindJoin3 mu R c_w →
      let P_I := noBlindJoinEquilInspectProb lam mu R c_w C_I
      0 < P_I ∧ P_I < 1 ∧ IsNashEquilibrium lam mu R c_w C_I P_I 0 ∧
        ∀ p_I p_J : ℝ, IsNashEquilibrium lam mu R c_w C_I p_I p_J → p_I = P_I ∧ p_J = 0) ∧
    (C_I = costAllInspect3 lam mu R c_w →
      noBlindJoinEquilInspectProb lam mu R c_w C_I = 1 ∧
        IsNashEquilibrium lam mu R c_w C_I 1 0) ∧
    (∀ P_I : ℝ, 0 < P_I → P_I < 1 →
      (IsNashEquilibrium lam mu R c_w C_I P_I 0 ↔
        costAllInspect3 lam mu R c_w < C_I ∧ C_I ≤ costNoBlindJoin3 mu R c_w ∧
          P_I = noBlindJoinEquilInspectProb lam mu R c_w C_I)) := by
  have hb := hp.toBase
  have hp_raw := isValidBaseParams_iff.mp hb
  have hlam : 0 < lam := hp_raw.1
  have hlmu : lam < mu := hp_raw.2.1
  have hcw : 0 < c_w := hp_raw.2.2.1
  have hmu : 0 < mu := hb.mu_pos
  have hmplus : 0 < mu + lam := add_pos hmu hlam
  have hn1 : naorThreshold mu R c_w = 1 := (proposition6_scenario3_iff hb).2 hS3
  have h2cw : R * mu < 2 * c_w := by
    have hR3 := (scenario3_iff.mp hS3).2
    have hlt := (scenario_thresholds_lt hb).2.1
    exact (lt_div_iff₀ hmu).1 (lt_of_le_of_lt hR3 hlt)
  have hCI1_pos : 0 < costAllInspect3 lam mu R c_w := by
    rw [costAllInspect3_apply]
    exact div_pos (sub_pos.mpr hp_raw.2.2.2) hmplus
  have hCJO_lt : costNoBlindJoin3 mu R c_w < (R * mu - c_w) / mu := by
    rw [costNoBlindJoin3_apply]
    have h1 : 2 * c_w - R * mu < c_w := by linarith [hp_raw.2.2.2]
    have h2 : (R * mu - c_w) * (2 * c_w - R * mu) < (R * mu - c_w) * c_w :=
      mul_lt_mul_of_pos_left h1 (sub_pos.mpr hp_raw.2.2.2)
    rw [div_lt_div_iff₀ (mul_pos hcw hmu) hmu]
    nlinarith
  have hchar : ∀ P_I : ℝ, 0 < P_I → P_I < 1 →
      (IsNashEquilibrium lam mu R c_w C_I P_I 0 ↔
        costAllInspect3 lam mu R c_w < C_I ∧ C_I ≤ costNoBlindJoin3 mu R c_w ∧
          P_I = noBlindJoinEquilInspectProb lam mu R c_w C_I) := by
    intro P_I hPI0 hPI1
    have hs : IsValidStrategy P_I 0 :=
      isValidStrategy_iff.mpr ⟨hPI0.le, le_rfl, by linarith⟩
    have hUI_form := utilityInspect_of_threshold_one hb hs hn1 (C_I := C_I)
    have hUJ_form := utilityJoin_of_threshold_one hb hs hn1
    dsimp only at hUI_form hUJ_form
    simp only [mul_zero, sub_zero, one_mul, add_zero, trafficIntensity_apply] at hUI_form hUJ_form
    have h1rPI : 0 < 1 + lam / mu * P_I := by positivity
    constructor
    · intro heq
      have heq_raw := (isNashEquilibrium_def lam mu R c_w C_I P_I 0).mp heq
      have hB_pos : 0 < balkProb P_I 0 := by rw [balkProb_apply]; linarith
      have hUI0 : utilityInspect lam mu R c_w C_I P_I 0 = 0 :=
        le_antisymm (heq_raw.2.2.2 hB_pos).1 (heq_raw.2.1 hPI0).2
      have hUJ_le0 : utilityJoin lam mu R c_w P_I 0 ≤ 0 := (heq_raw.2.2.2 hB_pos).2
      have hCI_pos : 0 < C_I := by
        rw [hUI_form] at hUI0
        have : 0 < (R - c_w / mu) * (1 / (1 + lam / mu * P_I)) :=
          mul_pos (sub_pos.mpr ((div_lt_iff₀ hmu).2 hp_raw.2.2.2)) (div_pos one_pos h1rPI)
        linarith
      have hPI_eq : P_I = noBlindJoinEquilInspectProb lam mu R c_w C_I := by
        rw [hUI_form] at hUI0
        rw [noBlindJoinEquilInspectProb_def]
        have hmul1 : (R - c_w / mu) = C_I * (1 + lam / mu * P_I) := by
          have h := sub_eq_zero.mp hUI0
          rw [mul_one_div, div_eq_iff h1rPI.ne'] at h
          exact h
        field_simp [hmu.ne', hCI_pos.ne', hlam.ne'] at hmul1 ⊢
        linarith
      have hlo : costAllInspect3 lam mu R c_w < C_I := by
        rw [hPI_eq, noBlindJoinEquilInspectProb_def, div_lt_one (mul_pos hCI_pos hlam)] at hPI1
        rw [costAllInspect3_apply, div_lt_iff₀ hmplus]
        linarith
      have hhi : C_I ≤ costNoBlindJoin3 mu R c_w := by
        rw [hUJ_form] at hUJ_le0
        have h1p : 1 + lam / mu * P_I = (R * mu - c_w) / (C_I * mu) := by
          rw [hPI_eq, noBlindJoinEquilInspectProb_def]
          field_simp [hmu.ne', hCI_pos.ne', hlam.ne']
          ring
        have hrp : lam / mu * P_I / (1 + lam / mu * P_I) = 1 - 1 / (1 + lam / mu * P_I) := by
          field_simp [h1rPI.ne']
          ring
        rw [hrp, h1p] at hUJ_le0
        have hrmc : 0 < R * mu - c_w := sub_pos.mpr hp_raw.2.2.2
        have hsimp : R - c_w / mu * (1 + (1 - 1 / ((R * mu - c_w) / (C_I * mu)))) =
            R - 2 * c_w / mu + c_w * C_I / (R * mu - c_w) := by
          field_simp [hmu.ne', hCI_pos.ne', hrmc.ne']
          ring
        rw [hsimp] at hUJ_le0
        rw [costNoBlindJoin3_apply, le_div_iff₀ (mul_pos hcw hmu)]
        have hmul := mul_le_mul_of_nonneg_right hUJ_le0 (mul_pos hmu hrmc).le
        have hexp : (R - 2 * c_w / mu + c_w * C_I / (R * mu - c_w)) * (mu * (R * mu - c_w)) =
            c_w * mu * C_I - (R * mu - c_w) * (2 * c_w - R * mu) := by
          field_simp [hmu.ne', hrmc.ne']
          ring
        rw [zero_mul, hexp] at hmul
        linarith
      exact ⟨hlo, hhi, hPI_eq⟩
    · rintro ⟨hlo, hhi, hPI_eq⟩
      have hCI_pos : 0 < C_I := lt_trans hCI1_pos hlo
      have hrmc : 0 < R * mu - c_w := sub_pos.mpr hp_raw.2.2.2
      have h1p : 1 + lam / mu * P_I = (R * mu - c_w) / (C_I * mu) := by
        rw [hPI_eq, noBlindJoinEquilInspectProb_def]
        field_simp [hmu.ne', hCI_pos.ne', hlam.ne']
        ring
      have hUI0 : utilityInspect lam mu R c_w C_I P_I 0 = 0 := by
        rw [hUI_form, h1p]
        field_simp [hmu.ne', hCI_pos.ne', hrmc.ne']
        ring
      have hUJ_le0 : utilityJoin lam mu R c_w P_I 0 ≤ 0 := by
        rw [hUJ_form]
        have hrp : lam / mu * P_I / (1 + lam / mu * P_I) = 1 - 1 / (1 + lam / mu * P_I) := by
          field_simp [h1rPI.ne']
          ring
        rw [hrp, h1p]
        have hsimp : R - c_w / mu * (1 + (1 - 1 / ((R * mu - c_w) / (C_I * mu)))) =
            (c_w * mu * C_I - (R * mu - c_w) * (2 * c_w - R * mu)) / (mu * (R * mu - c_w)) := by
          field_simp [hmu.ne', hCI_pos.ne', hrmc.ne']
          ring
        rw [hsimp]
        rw [costNoBlindJoin3_apply, le_div_iff₀ (mul_pos hcw hmu)] at hhi
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) (mul_pos hmu hrmc).le
      refine isNashEquilibrium_mk hs
        (fun _ ↦ ⟨by linarith, by linarith⟩)
        (fun h0 ↦ False.elim (lt_irrefl 0 h0))
        (fun _ ↦ ⟨by linarith, hUJ_le0⟩)
  refine ⟨fun ⟨hlo, hhi⟩ ↦ ?_, fun hEq ↦ ?_, hchar⟩
  · dsimp only
    have hCI_pos : 0 < C_I := lt_trans hCI1_pos hlo
    have hPI_pos : 0 < noBlindJoinEquilInspectProb lam mu R c_w C_I := by
      rw [noBlindJoinEquilInspectProb_def]
      have hCI_lt : C_I < (R * mu - c_w) / mu := lt_of_le_of_lt hhi hCJO_lt
      rw [lt_div_iff₀ hmu] at hCI_lt
      exact div_pos (by linarith) (mul_pos hCI_pos hlam)
    have hPI_lt1 : noBlindJoinEquilInspectProb lam mu R c_w C_I < 1 := by
      rw [noBlindJoinEquilInspectProb_def, div_lt_one (mul_pos hCI_pos hlam)]
      rw [costAllInspect3_apply, div_lt_iff₀ hmplus] at hlo
      linarith
    have heq := (hchar _ hPI_pos hPI_lt1).2 ⟨hlo, hhi, rfl⟩
    exact ⟨hPI_pos, hPI_lt1, heq, fun p_I p_J heq' ↦ nashEquilibrium_unique hb heq' heq⟩
  · have hPI1 : noBlindJoinEquilInspectProb lam mu R c_w C_I = 1 := by
      rw [hEq, noBlindJoinEquilInspectProb_def, costAllInspect3_apply]
      have hrmc : R * mu - c_w ≠ 0 := (sub_pos.mpr hp_raw.2.2.2).ne'
      field_simp [hmplus.ne', hlam.ne', hrmc]
      ring
    have hCI_le : C_I ≤ costAllInspect lam mu R c_w := by
      rw [costAllInspect_def, ite_eq_left (scenario3_iff.mp hS3).2, hEq]
    exact ⟨hPI1, (proposition8_all_inspect_equilibrium hp).1.1 hCI_le⟩

/-- Continuity of the inspection expected utility `U_I(P_I, P_J)` on the simplex of valid
strategy pairs `(P_I, P_J)`. -/
lemma continuousOn_utilityInspect_valid {lam mu R c_w C_I : ℝ}
    (hp : IsValidBaseParams lam mu R c_w) :
    ContinuousOn (fun q : ℝ × ℝ ↦ utilityInspect lam mu R c_w C_I q.1 q.2)
      {q : ℝ × ℝ | IsValidStrategy q.1 q.2} := by
  have hmu_ne : mu ≠ 0 := hp.mu_pos.ne'
  set f : ℝ × ℝ → ℝ := fun q ↦
    let n := naorThreshold mu R c_w
    let rL := (q.1 + q.2) * (lam / mu)
    let rU := q.2 * (lam / mu)
    (1 - rU) / (1 - rU - (rL - rU) * rL ^ n) *
      (R * (1 - rL ^ n) -
        c_w * (1 + (n : ℝ) * rL ^ (n + 1) - ((n : ℝ) + 1) * rL ^ n) / (mu * (1 - rL))) - C_I
  have hcont : ContinuousOn f {q : ℝ × ℝ | IsValidStrategy q.1 q.2} := by
    intro q hq
    have hs : IsValidStrategy q.1 q.2 := hq
    have hp_raw := isValidBaseParams_iff.mp hp
    have hs_raw := isValidStrategy_iff.mp hs
    have hr1 : lam / mu < 1 := (div_lt_one hp.mu_pos).2 hp_raw.2.1
    have hr0 : 0 ≤ lam / mu := div_nonneg hp_raw.1.le hp.mu_pos.le
    have h1rL : mu * (1 - (q.1 + q.2) * (lam / mu)) ≠ 0 := by
      refine mul_ne_zero hmu_ne ?_
      have : (q.1 + q.2) * (lam / mu) ≤ 1 * (lam / mu) :=
        mul_le_mul_of_nonneg_right hs_raw.2.2 hr0
      linarith
    have hden : 1 - q.2 * (lam / mu) -
        ((q.1 + q.2) * (lam / mu) - q.2 * (lam / mu)) *
          ((q.1 + q.2) * (lam / mu)) ^ naorThreshold mu R c_w ≠ 0 := by
      have hd := (denom_pos hp hs).ne'
      simpa only [belowTrafficIntensity_apply, aboveTrafficIntensity_apply] using hd
    refine ContinuousAt.continuousWithinAt ?_
    dsimp only [f]
    fun_prop (disch := first | exact hden | exact h1rL)
  refine hcont.congr fun q hq ↦ ?_
  rw [utilityInspect_eq hp hq]
  simp only [f, belowTrafficIntensity_apply, aboveTrafficIntensity_apply]

/-- Continuity of the blind-join expected utility `U_J(P_I, P_J)` on the simplex of valid
strategy pairs `(P_I, P_J)`. -/
lemma continuousOn_utilityJoin_valid {lam mu R c_w : ℝ}
    (hp : IsValidBaseParams lam mu R c_w) :
    ContinuousOn (fun q : ℝ × ℝ ↦ utilityJoin lam mu R c_w q.1 q.2)
      {q : ℝ × ℝ | IsValidStrategy q.1 q.2} := by
  have hmu_ne : mu ≠ 0 := hp.mu_pos.ne'
  set f : ℝ × ℝ → ℝ := fun q ↦
    let n := naorThreshold mu R c_w
    let rL := (q.1 + q.2) * (lam / mu)
    let rU := q.2 * (lam / mu)
    let rD := rL - rU
    let a := 2 - ((n : ℝ) + 2) * rL ^ n + (n : ℝ) * rL ^ (n + 1)
    let b := (1 - ((n : ℝ) + 1) * rL ^ n + (n : ℝ) * rL ^ (n + 1)) / (1 - rL)
    R - c_w * (1 - rL + rD * a + rD ^ 2 * b) / (mu * (1 - rU) * (1 - rU - rD * rL ^ n))
  have hcont : ContinuousOn f {q : ℝ × ℝ | IsValidStrategy q.1 q.2} := by
    intro q hq
    have hs : IsValidStrategy q.1 q.2 := hq
    have hp_raw := isValidBaseParams_iff.mp hp
    have hs_raw := isValidStrategy_iff.mp hs
    have hr1 : lam / mu < 1 := (div_lt_one hp.mu_pos).2 hp_raw.2.1
    have hr0 : 0 ≤ lam / mu := div_nonneg hp_raw.1.le hp.mu_pos.le
    have h1rL : 1 - (q.1 + q.2) * (lam / mu) ≠ 0 := by
      have : (q.1 + q.2) * (lam / mu) ≤ 1 * (lam / mu) :=
        mul_le_mul_of_nonneg_right hs_raw.2.2 hr0
      linarith
    have h1rU : 1 - q.2 * (lam / mu) ≠ 0 := by
      have : q.2 * (lam / mu) ≤ 1 * (lam / mu) :=
        mul_le_mul_of_nonneg_right (by linarith) hr0
      linarith
    have hden : 1 - q.2 * (lam / mu) -
        ((q.1 + q.2) * (lam / mu) - q.2 * (lam / mu)) *
          ((q.1 + q.2) * (lam / mu)) ^ naorThreshold mu R c_w ≠ 0 := by
      have hd := (denom_pos hp hs).ne'
      simpa only [belowTrafficIntensity_apply, aboveTrafficIntensity_apply] using hd
    have hprod : mu * (1 - q.2 * (lam / mu)) *
        (1 - q.2 * (lam / mu) -
          ((q.1 + q.2) * (lam / mu) - q.2 * (lam / mu)) *
            ((q.1 + q.2) * (lam / mu)) ^ naorThreshold mu R c_w) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hmu_ne h1rU) hden
    refine ContinuousAt.continuousWithinAt ?_
    dsimp only [f]
    fun_prop (disch := first | exact hprod | exact h1rL)
  refine hcont.congr fun q hq ↦ ?_
  rw [utilityJoin_eq hp hq]
  simp only [f, belowTrafficIntensity_apply, aboveTrafficIntensity_apply]

/-- Interior three-strategy ("Brown") equilibrium payoff-zero characterization (Section 4):
whenever `P_I > 0`, `P_J > 0`, and `P_B > 0`, `(P_I, P_J)` is a Nash equilibrium iff it is a
valid strategy pair with `U_I(P_I, P_J) = 0` and `U_J(P_I, P_J) = 0`. -/
theorem brown_equilibrium_payoffs_zero {lam mu R c_w C_I P_I P_J : ℝ}
    (hPI : 0 < P_I) (hPJ : 0 < P_J) (hPB : 0 < balkProb P_I P_J) :
    IsNashEquilibrium lam mu R c_w C_I P_I P_J ↔
      IsValidStrategy P_I P_J ∧
        utilityInspect lam mu R c_w C_I P_I P_J = 0 ∧
        utilityJoin lam mu R c_w P_I P_J = 0 := by
  constructor
  · intro heq
    obtain ⟨hs, hI, hJ, hB⟩ := (isNashEquilibrium_def lam mu R c_w C_I P_I P_J).mp heq
    exact ⟨hs, le_antisymm (hB hPB).1 (hI hPI).2, le_antisymm (hB hPB).2 (hJ hPJ).2⟩
  · rintro ⟨hs, hUI, hUJ⟩
    exact isNashEquilibrium_mk hs
      (fun _ ↦ ⟨by linarith, hUI.ge⟩)
      (fun _ ↦ ⟨by linarith, hUJ.ge⟩)
      (fun _ ↦ ⟨hUI.le, hUJ.le⟩)

/-- Helper for the interior three-strategy ("Brown") equilibrium `P_I, P_J, P_B > 0` solving
`U_I(P_I, P_J) = U_J(P_I, P_J) = 0` via 1D Intermediate Value Theorem along the implicit root
curve `p_I(p_J)` of `U_I(\cdot, p_J) = 0`. -/
private lemma exists_brown_equilibrium {lam mu R c_w C_I p0 : ℝ}
    (hp : IsValidParams lam mu R c_w C_I)
    (hR_le : R ≤ c_w / (mu - lam))
    (hCI_hi : C_I < costNoInspect23 mu R c_w)
    (hp0_nonneg : 0 ≤ p0)
    (hp0_lt_pT : p0 < blindJoinEquilNoInspect lam mu R c_w)
    (hUI_top_p0 : utilityInspect lam mu R c_w C_I (1 - p0) p0 ≤ 0)
    (hUJ_at_p0 : ∀ p_I : ℝ, 0 ≤ p_I → p_I ≤ 1 - p0 →
      utilityInspect lam mu R c_w C_I p_I p0 = 0 → 0 ≤ utilityJoin lam mu R c_w p_I p0) :
    ∃ P_I P_J : ℝ, IsNashEquilibrium lam mu R c_w C_I P_I P_J := by
  have hb := hp.toBase
  obtain ⟨hPJ_tilde_pos, hPJ_le_iff, hUJ_tilde0⟩ := blindJoinEquilNoInspect_props hb
  set pT := blindJoinEquilNoInspect lam mu R c_w
  have hpT_le1 : pT ≤ 1 := hPJ_le_iff.2 hR_le
  have hUI_0_pT_pos : 0 < utilityInspect lam mu R c_w C_I 0 pT := by
    by_contra hle
    exact not_le.mpr hCI_hi
      ((costNoInspect23_le_iff_utilityInspect_le_zero hb hR_le).2 (not_lt.mp hle))
  have hcont_UI := continuousOn_utilityInspect_valid (C_I := C_I) hb
  have hcont_UJ := continuousOn_utilityJoin_valid hb
  have hUI_seg_cont : ∀ p_J : ℝ, 0 ≤ p_J → p_J ≤ 1 →
      ContinuousOn (fun p_I ↦ utilityInspect lam mu R c_w C_I p_I p_J) (Set.Icc 0 (1 - p_J)) := by
    intro p_J hpJ0 hpJ1
    have hsub : Set.MapsTo (fun p_I : ℝ ↦ (p_I, p_J)) (Set.Icc 0 (1 - p_J))
        {q : ℝ × ℝ | IsValidStrategy q.1 q.2} := fun p_I hpI ↦
      isValidStrategy_iff.mpr ⟨hpI.1, hpJ0, by linarith [hpI.2]⟩
    exact hcont_UI.comp (continuous_id.prodMk continuous_const).continuousOn hsub
  have hUI_strictAnti : ∀ p_J : ℝ, 0 ≤ p_J → p_J ≤ 1 →
      StrictAntiOn (fun p_I ↦ utilityInspect lam mu R c_w C_I p_I p_J) (Set.Icc 0 (1 - p_J)) := by
    intro p_J hpJ0 hpJ1 a ha b hb_mem hab
    have hs_a : IsValidStrategy a p_J :=
      isValidStrategy_iff.mpr ⟨ha.1, hpJ0, by linarith [ha.2]⟩
    have hs_b : IsValidStrategy b p_J :=
      isValidStrategy_iff.mpr ⟨hb_mem.1, hpJ0, by linarith [hb_mem.2]⟩
    have hm := (lemma2_utilityInspect_mono hb hs_a (sub_pos.mpr hab) (C_I := C_I)).2.1
      (by convert hs_b using 1; ring)
    rwa [show a + (b - a) = b by ring] at hm
  have hex_root : ∀ p_J : ℝ, p_J ∈ Set.Icc p0 pT →
      ∃ p_I : ℝ, p_I ∈ Set.Icc 0 (1 - p_J) ∧ utilityInspect lam mu R c_w C_I p_I p_J = 0 := by
    intro p_J hpJ
    have hpJ0 : 0 ≤ p_J := le_trans hp0_nonneg hpJ.1
    have hpJ1 : p_J ≤ 1 := le_trans hpJ.2 hpT_le1
    have h0_pos : 0 < utilityInspect lam mu R c_w C_I 0 p_J := by
      rcases eq_or_lt_of_le hpJ.2 with rfl | hlt
      · exact hUI_0_pT_pos
      · have hs0 : IsValidStrategy 0 p_J := isValidStrategy_iff.mpr ⟨le_rfl, hpJ0, by linarith⟩
        have hm := (lemma2_utilityInspect_mono hb hs0 (sub_pos.mpr hlt) (C_I := C_I)).1
          (isValidStrategy_iff.mpr ⟨le_rfl, by linarith, by linarith⟩)
        rw [show p_J + (pT - p_J) = pT by ring] at hm
        linarith
    have htop_le0 : utilityInspect lam mu R c_w C_I (1 - p_J) p_J ≤ 0 := by
      rcases eq_or_lt_of_le hpJ.1 with rfl | hgt
      · exact hUI_top_p0
      · have hs0 : IsValidStrategy (1 - p0) p0 :=
          isValidStrategy_iff.mpr
            ⟨by linarith [le_trans hp0_lt_pT.le hpT_le1], hp0_nonneg, by linarith⟩
        have hm := (lemma2_utilityInspect_mono hb hs0 (sub_pos.mpr hgt) (C_I := C_I)).2.2
          (isValidStrategy_iff.mpr ⟨by linarith, by linarith, by linarith⟩)
        rw [show 1 - p0 - (p_J - p0) = 1 - p_J by ring, show p0 + (p_J - p0) = p_J by ring] at hm
        linarith
    have hivt := intermediate_value_Icc' (show (0 : ℝ) ≤ 1 - p_J by linarith)
      (hUI_seg_cont p_J hpJ0 hpJ1) ⟨htop_le0, h0_pos.le⟩
    rcases hivt with ⟨p_I, hpI_mem, hpI_eq⟩
    exact ⟨p_I, hpI_mem, hpI_eq⟩
  choose f hf_mem hf_eq using hex_root
  have hf_cont : ContinuousOn (fun p_J : ℝ ↦ if h : p_J ∈ Set.Icc p0 pT then f p_J h else 0)
      (Set.Icc p0 pT) := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    have hx0 : 0 ≤ x := le_trans hp0_nonneg hx.1
    have hx1 : x ≤ 1 := le_trans hx.2 hpT_le1
    set y := f x hx
    have hy_mem := hf_mem x hx
    have hy_eq : utilityInspect lam mu R c_w C_I y x = 0 := hf_eq x hx
    have hy_pos : 0 < y := by
      rcases eq_or_lt_of_le hy_mem.1 with hy0 | hpos
      · have h0_pos : 0 < utilityInspect lam mu R c_w C_I 0 x := by
          rcases eq_or_lt_of_le hx.2 with rfl | hlt
          · exact hUI_0_pT_pos
          · have hs0 : IsValidStrategy 0 x := isValidStrategy_iff.mpr ⟨le_rfl, hx0, by linarith⟩
            have hm := (lemma2_utilityInspect_mono hb hs0 (sub_pos.mpr hlt) (C_I := C_I)).1
              (isValidStrategy_iff.mpr ⟨le_rfl, by linarith, by linarith⟩)
            rw [show x + (pT - x) = pT by ring] at hm
            linarith
        dsimp only [y] at hy_eq
        rw [← hy0] at hy_eq
        linarith
      · exact hpos
    set y_lo := max 0 (y - ε / 2)
    have hylo_ge0 : 0 ≤ y_lo := le_max_left _ _
    have hylo_lt_y : y_lo < y := max_lt hy_pos (by linarith)
    have hylo_lt_top : y_lo < 1 - x := lt_of_lt_of_le hylo_lt_y hy_mem.2
    have hUI_ylo_pos : 0 < utilityInspect lam mu R c_w C_I y_lo x := by
      have hm := hUI_strictAnti x hx0 hx1 ⟨hylo_ge0, hylo_lt_top.le⟩ hy_mem hylo_lt_y
      linarith
    have hvalid_lo : (y_lo, x) ∈ {q : ℝ × ℝ | IsValidStrategy q.1 q.2} :=
      isValidStrategy_iff.mpr ⟨hylo_ge0, hx0, by linarith⟩
    obtain ⟨δ1, hδ1_pos, hδ1_ball⟩ :=
      Metric.continuousOn_iff.1 hcont_UI (y_lo, x) hvalid_lo
        (utilityInspect lam mu R c_w C_I y_lo x) hUI_ylo_pos
    have hlo_bound : ∃ δ_lo > 0, ∀ p_J : ℝ, (hpJ : p_J ∈ Set.Icc p0 pT) →
        dist p_J x < δ_lo → y - ε < f p_J hpJ := by
      refine ⟨min δ1 ((1 - x - y_lo) / 2), lt_min hδ1_pos (by linarith), fun p_J hpJ hdist ↦ ?_⟩
      have hdist1 : dist p_J x < δ1 := lt_of_lt_of_le hdist (min_le_left _ _)
      have hdist2 : dist p_J x < (1 - x - y_lo) / 2 := lt_of_lt_of_le hdist (min_le_right _ _)
      rw [Real.dist_eq, abs_lt] at hdist2
      have hpJ0 : 0 ≤ p_J := le_trans hp0_nonneg hpJ.1
      have hpJ1 : p_J ≤ 1 := le_trans hpJ.2 hpT_le1
      have hvalid_lo' : (y_lo, p_J) ∈ {q : ℝ × ℝ | IsValidStrategy q.1 q.2} :=
        isValidStrategy_iff.mpr ⟨hylo_ge0, hpJ0, by linarith⟩
      have hpair_dist : dist (y_lo, p_J) (y_lo, x) < δ1 := by
        rw [Prod.dist_eq, dist_self]
        exact max_lt hδ1_pos hdist1
      have hnear := hδ1_ball (y_lo, p_J) hvalid_lo' hpair_dist
      rw [Real.dist_eq, abs_lt] at hnear
      have hUI_pos' : 0 < utilityInspect lam mu R c_w C_I y_lo p_J := by linarith
      have hylo_lt_f : y_lo < f p_J hpJ := by
        by_contra hle
        have hle' : f p_J hpJ ≤ y_lo := not_lt.mp hle
        rcases eq_or_lt_of_le hle' with heq' | hlt'
        · rw [← heq'] at hUI_pos'; linarith [hf_eq p_J hpJ]
        · have hm := hUI_strictAnti p_J hpJ0 hpJ1 (hf_mem p_J hpJ)
            ⟨hylo_ge0, by linarith⟩ hlt'
          linarith [hf_eq p_J hpJ]
      have : y - ε / 2 ≤ y_lo := le_max_right _ _
      linarith
    have hhi_bound : ∃ δ_hi > 0, ∀ p_J : ℝ, (hpJ : p_J ∈ Set.Icc p0 pT) →
        dist p_J x < δ_hi → f p_J hpJ < y + ε := by
      by_cases hy_top : y = 1 - x
      · refine ⟨ε / 2, by linarith, fun p_J hpJ hdist ↦ ?_⟩
        rw [Real.dist_eq, abs_lt] at hdist
        linarith [(hf_mem p_J hpJ).2]
      · have hy_lt_top : y < 1 - x := lt_of_le_of_ne hy_mem.2 hy_top
        set y_hi := min ((y + (1 - x)) / 2) (y + ε / 2)
        have hy_lt_yhi : y < y_hi := lt_min (by linarith) (by linarith)
        have hyhi_lt_top : y_hi < 1 - x := lt_of_le_of_lt (min_le_left _ _) (by linarith)
        have hyhi_ge0 : 0 ≤ y_hi := le_trans hy_pos.le hy_lt_yhi.le
        have hUI_yhi_neg : utilityInspect lam mu R c_w C_I y_hi x < 0 := by
          have hm := hUI_strictAnti x hx0 hx1 hy_mem ⟨hyhi_ge0, hyhi_lt_top.le⟩ hy_lt_yhi
          linarith
        have hvalid_hi : (y_hi, x) ∈ {q : ℝ × ℝ | IsValidStrategy q.1 q.2} :=
          isValidStrategy_iff.mpr ⟨hyhi_ge0, hx0, by linarith⟩
        obtain ⟨δ2, hδ2_pos, hδ2_ball⟩ :=
          Metric.continuousOn_iff.1 hcont_UI (y_hi, x) hvalid_hi
            (-utilityInspect lam mu R c_w C_I y_hi x) (neg_pos.mpr hUI_yhi_neg)
        refine ⟨min δ2 ((1 - x - y_hi) / 2), lt_min hδ2_pos (by linarith), fun p_J hpJ hdist ↦ ?_⟩
        have hdist1 : dist p_J x < δ2 := lt_of_lt_of_le hdist (min_le_left _ _)
        have hdist2 : dist p_J x < (1 - x - y_hi) / 2 := lt_of_lt_of_le hdist (min_le_right _ _)
        rw [Real.dist_eq, abs_lt] at hdist2
        have hpJ0 : 0 ≤ p_J := le_trans hp0_nonneg hpJ.1
        have hpJ1 : p_J ≤ 1 := le_trans hpJ.2 hpT_le1
        have hvalid_hi' : (y_hi, p_J) ∈ {q : ℝ × ℝ | IsValidStrategy q.1 q.2} :=
          isValidStrategy_iff.mpr ⟨hyhi_ge0, hpJ0, by linarith⟩
        have hpair_dist : dist (y_hi, p_J) (y_hi, x) < δ2 := by
          rw [Prod.dist_eq, dist_self]
          exact max_lt hδ2_pos hdist1
        have hnear := hδ2_ball (y_hi, p_J) hvalid_hi' hpair_dist
        rw [Real.dist_eq, abs_lt] at hnear
        have hUI_neg' : utilityInspect lam mu R c_w C_I y_hi p_J < 0 := by linarith
        have hf_lt_yhi : f p_J hpJ < y_hi := by
          by_contra hge
          have hge' : y_hi ≤ f p_J hpJ := not_lt.mp hge
          rcases eq_or_lt_of_le hge' with heq' | hlt'
          · rw [heq'] at hUI_neg'; linarith [hf_eq p_J hpJ]
          · have hm := hUI_strictAnti p_J hpJ0 hpJ1 ⟨hyhi_ge0, by linarith⟩
              (hf_mem p_J hpJ) hlt'
            linarith [hf_eq p_J hpJ]
        have : y_hi ≤ y + ε / 2 := min_le_right _ _
        linarith
    obtain ⟨δ_lo, hδlo_pos, hlo⟩ := hlo_bound
    obtain ⟨δ_hi, hδhi_pos, hhi⟩ := hhi_bound
    refine ⟨min δ_lo δ_hi, lt_min hδlo_pos hδhi_pos, fun p_J hpJ hdist ↦ ?_⟩
    simp only [hx, hpJ, ↓reduceDIte, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hlo p_J hpJ (lt_of_lt_of_le hdist (min_le_left _ _))],
      by linarith [hhi p_J hpJ (lt_of_lt_of_le hdist (min_le_right _ _))]⟩
  set g : ℝ → ℝ := fun p_J ↦ if h : p_J ∈ Set.Icc p0 pT then f p_J h else 0
  have hg_maps : Set.MapsTo (fun p_J ↦ (g p_J, p_J)) (Set.Icc p0 pT)
      {q : ℝ × ℝ | IsValidStrategy q.1 q.2} := by
    intro p_J hpJ
    dsimp only
    have hg_eq : g p_J = f p_J hpJ := dite_eq_left hpJ
    rw [hg_eq]
    exact isValidStrategy_iff.mpr
      ⟨(hf_mem p_J hpJ).1, le_trans hp0_nonneg hpJ.1, by linarith [(hf_mem p_J hpJ).2]⟩
  have hcomp_cont : ContinuousOn (fun p_J ↦ utilityJoin lam mu R c_w (g p_J) p_J)
      (Set.Icc p0 pT) :=
    hcont_UJ.comp (hf_cont.prodMk continuousOn_id) hg_maps
  have hp0_mem : p0 ∈ Set.Icc p0 pT := ⟨le_rfl, hp0_lt_pT.le⟩
  have hpT_mem : pT ∈ Set.Icc p0 pT := ⟨hp0_lt_pT.le, le_rfl⟩
  have hg_p0_nonneg : 0 ≤ utilityJoin lam mu R c_w (g p0) p0 := by
    have hg_eq : g p0 = f p0 hp0_mem := dite_eq_left hp0_mem
    rw [hg_eq]
    exact hUJ_at_p0 (f p0 hp0_mem) (hf_mem p0 hp0_mem).1 (hf_mem p0 hp0_mem).2 (hf_eq p0 hp0_mem)
  have hg_pT_le0 : utilityJoin lam mu R c_w (g pT) pT ≤ 0 := by
    have hg_eq : g pT = f pT hpT_mem := dite_eq_left hpT_mem
    rw [hg_eq]
    have hmemT := hf_mem pT hpT_mem
    rcases eq_or_lt_of_le hmemT.1 with hf0 | hf_pos
    · rw [← hf0]
      exact (hUJ_tilde0 hpT_le1).le
    · have hs0 : IsValidStrategy 0 pT :=
        isValidStrategy_iff.mpr ⟨le_rfl, hPJ_tilde_pos.le, by linarith⟩
      have hm := (lemma2_utilityJoin_mono hb hs0 hf_pos).2.1
        (isValidStrategy_iff.mpr ⟨by linarith [hmemT.1], hPJ_tilde_pos.le, by linarith [hmemT.2]⟩)
      rw [zero_add] at hm
      linarith [hUJ_tilde0 hpT_le1]
  obtain ⟨P_J, hPJ_mem, hUJ_eq0⟩ := intermediate_value_Icc' hp0_lt_pT.le hcomp_cont
    ⟨hg_pT_le0, hg_p0_nonneg⟩
  dsimp only at hUJ_eq0
  have hg_PJ : g P_J = f P_J hPJ_mem := dite_eq_left hPJ_mem
  rw [hg_PJ] at hUJ_eq0
  set P_I := f P_J hPJ_mem
  have hmemJ := hf_mem P_J hPJ_mem
  have hUI_eq0 : utilityInspect lam mu R c_w C_I P_I P_J = 0 := hf_eq P_J hPJ_mem
  have hs_sol : IsValidStrategy P_I P_J :=
    isValidStrategy_iff.mpr ⟨hmemJ.1, le_trans hp0_nonneg hPJ_mem.1, by linarith [hmemJ.2]⟩
  exact ⟨P_I, P_J, isNashEquilibrium_mk hs_sol
    (fun _ ↦ ⟨by linarith, by linarith⟩)
    (fun _ ↦ ⟨by linarith, by linarith⟩)
    (fun _ ↦ ⟨by linarith, by linarith⟩)⟩

/-- Universal existence and uniqueness of the symmetric Nash equilibrium `(P_I^*, P_J^*)`
across all valid parameter tuples `(λ, μ, R, c_w, C_I)` (Section 4). -/
theorem existsUnique_nashEquilibrium {lam mu R c_w C_I : ℝ}
    (hp : IsValidParams lam mu R c_w C_I) :
    ∃! q : ℝ × ℝ, IsNashEquilibrium lam mu R c_w C_I q.1 q.2 := by
  have hb := hp.toBase
  have hp_raw := isValidBaseParams_iff.mp hb
  have hlam : 0 < lam := hp_raw.1
  have hlmu : lam < mu := hp_raw.2.1
  have hcw : 0 < c_w := hp_raw.2.2.1
  have hmu : 0 < mu := hb.mu_pos
  have hml : 0 < mu - lam := sub_pos.mpr hlmu
  have hex : ∃ P_I P_J : ℝ, IsNashEquilibrium lam mu R c_w C_I P_I P_J := by
    by_cases hCI_no : costNoInspect lam mu R c_w ≤ C_I
    · obtain ⟨P_J, heq⟩ := (proposition7_no_inspect_equilibrium hp).1.1 hCI_no
      exact ⟨0, P_J, heq⟩
    · have hCI_lt_no : C_I < costNoInspect lam mu R c_w := not_le.mp hCI_no
      by_cases hCI_all : C_I ≤ costAllInspect lam mu R c_w
      · exact ⟨1, 0, (proposition8_all_inspect_equilibrium hp).1.1 hCI_all⟩
      · have hCI_gt_all : costAllInspect lam mu R c_w < C_I := not_le.mp hCI_all
        by_cases hS1 : c_w / (mu - lam) < R
        · have hCI_lo : costAllInspect12 lam mu R c_w < C_I := by
            have hlt_b := (scenario_thresholds_lt hb).2.2
            have hnot3 : ¬ R ≤ c_w * (2 / mu - 1 / (mu + lam)) := not_le.mpr (lt_trans hlt_b hS1)
            rwa [costAllInspect_def, ite_eq_right hnot3] at hCI_gt_all
          have hCI_hi : C_I < costNoInspect1 lam mu R c_w := by
            rwa [costNoInspect_def, ite_eq_right (not_le.mpr hS1)] at hCI_lt_no
          obtain ⟨_, _, heq, _⟩ :=
            scenario1_some_inspect_equilibrium hp (scenario1_iff.mpr hS1) hCI_lo hCI_hi
          exact ⟨_, _, heq⟩
        · have hR_le : R ≤ c_w / (mu - lam) := not_lt.mp hS1
          have hCI_lt_no23 : C_I < costNoInspect23 mu R c_w := by
            rwa [costNoInspect_def, ite_eq_left hR_le] at hCI_lt_no
          obtain ⟨hPJ_tilde_pos, hPJ_le_iff, hUJ_tilde0⟩ := blindJoinEquilNoInspect_props hb
          set pT := blindJoinEquilNoInspect lam mu R c_w
          have hpT_le1 : pT ≤ 1 := hPJ_le_iff.2 hR_le
          have hUI_0_pT_pos : 0 < utilityInspect lam mu R c_w C_I 0 pT := by
            by_contra hle
            exact not_le.mpr hCI_lt_no23
              ((costNoInspect23_le_iff_utilityInspect_le_zero hb hR_le).2 (not_lt.mp hle))
          by_cases hUI10 : utilityInspect lam mu R c_w C_I 1 0 ≤ 0
          · have hUI00_pos : 0 < utilityInspect lam mu R c_w C_I 0 0 := by
              have hs00 : IsValidStrategy 0 0 :=
                isValidStrategy_iff.mpr ⟨le_rfl, le_rfl, by norm_num⟩
              have hm := (lemma2_utilityInspect_mono hb hs00 hPJ_tilde_pos (C_I := C_I)).1
                (isValidStrategy_iff.mpr ⟨le_rfl, by linarith, by linarith⟩)
              rw [zero_add] at hm
              linarith
            have hcont_UI := continuousOn_utilityInspect_valid (C_I := C_I) hb
            have hseg : ContinuousOn (fun p_I : ℝ ↦ utilityInspect lam mu R c_w C_I p_I 0)
                (Set.Icc 0 1) :=
              hcont_UI.comp (continuous_id.prodMk continuous_const).continuousOn
                (fun p_I hpI ↦ by
                  dsimp only [id]
                  exact isValidStrategy_iff.mpr ⟨hpI.1, le_rfl, by linarith [hpI.2]⟩)
            obtain ⟨pI0, hpI0_mem, hpI0_eq⟩ :=
              intermediate_value_Icc' zero_le_one hseg ⟨hUI10, hUI00_pos.le⟩
            by_cases hUJ_pI0 : utilityJoin lam mu R c_w pI0 0 ≤ 0
            · have hs_pI0 : IsValidStrategy pI0 0 :=
                isValidStrategy_iff.mpr ⟨hpI0_mem.1, le_rfl, by linarith [hpI0_mem.2]⟩
              exact ⟨pI0, 0, isNashEquilibrium_mk hs_pI0
                (fun _ ↦ ⟨by linarith, by linarith⟩)
                (fun h0 ↦ False.elim (lt_irrefl 0 h0))
                (fun _ ↦ ⟨by linarith, hUJ_pI0⟩)⟩
            · refine exists_brown_equilibrium hp hR_le hCI_lt_no23 le_rfl hPJ_tilde_pos
                (by simpa using hUI10) (fun p_I hpI0 hpI1 hUI_eq ↦ ?_)
              have hpI_eq_pI0 : p_I = pI0 := by
                by_contra hne
                rcases lt_or_gt_of_ne hne with hlt | hgt
                · have hs1 : IsValidStrategy p_I 0 :=
                    isValidStrategy_iff.mpr ⟨hpI0, le_rfl, by linarith⟩
                  have hm := (lemma2_utilityInspect_mono hb hs1 (sub_pos.mpr hlt) (C_I := C_I)).2.1
                    (isValidStrategy_iff.mpr ⟨by linarith, le_rfl, by linarith [hpI0_mem.2]⟩)
                  rw [show p_I + (pI0 - p_I) = pI0 by ring] at hm
                  linarith
                · have hs1 : IsValidStrategy pI0 0 :=
                    isValidStrategy_iff.mpr ⟨hpI0_mem.1, le_rfl, by linarith [hpI0_mem.2]⟩
                  have hm := (lemma2_utilityInspect_mono hb hs1 (sub_pos.mpr hgt) (C_I := C_I)).2.1
                    (isValidStrategy_iff.mpr ⟨by linarith, le_rfl, by linarith⟩)
                  rw [show pI0 + (p_I - pI0) = p_I by ring] at hm
                  linarith
              subst hpI_eq_pI0
              exact (not_le.mp hUJ_pI0).le
          · have hUI10_pos : 0 < utilityInspect lam mu R c_w C_I 1 0 := not_le.mp hUI10
            have hUJ10_gt_UI10 :
                utilityInspect lam mu R c_w C_I 1 0 < utilityJoin lam mu R c_w 1 0 := by
              by_contra hle
              have hs10 : IsValidStrategy 1 0 :=
                isValidStrategy_iff.mpr ⟨zero_le_one, le_rfl, by norm_num⟩
              have heq10 : IsNashEquilibrium lam mu R c_w C_I 1 0 :=
                isNashEquilibrium_mk hs10
                  (fun _ ↦ ⟨not_lt.mp hle, hUI10_pos.le⟩)
                  (fun h0 ↦ False.elim (lt_irrefl 0 h0))
                  (fun hB ↦ by rw [balkProb_apply] at hB; linarith)
              exact hCI_all ((proposition8_all_inspect_equilibrium hp).1.2 heq10)
            have hCI_lo : costAllInspect12 lam mu R c_w < C_I :=
              not_le.mp (mt (le_costAllInspect12_iff_utilityJoin_le_utilityInspect hb).1
                (not_le.mpr hUJ10_gt_UI10))
            have hCI_hi : C_I < costNoInspect1 lam mu R c_w := by
              have hR_gt : c_w / mu < R := (div_lt_iff₀ hmu).2 hp_raw.2.2.2
              have hB_gt : c_w / mu < c_w / (mu - lam) :=
                lt_of_lt_of_le hR_gt hR_le
              rcases eq_or_lt_of_le hR_le with rfl | hR_lt
              · rwa [costNoInspect1_eq_costNoInspect23_at_boundary hlam hlmu hcw]
              · have h23_lt := costNoInspect23_strictMonoOn hmu hcw hR_gt hB_gt hR_lt
                have h1_lt := costNoInspect1_strictAntiOn hlam hlmu hcw hR_gt hB_gt hR_lt
                have hag := costNoInspect1_eq_costNoInspect23_at_boundary hlam hlmu hcw
                linarith
            obtain ⟨_, _, hPJ_pos, hPJ_lt1⟩ := noBalkEquilJoinProb_bounds hp
            set P_J := noBalkEquilJoinProb lam mu R c_w C_I
            have hpos := hPJ_pos hCI_lo
            have hlt1 := hPJ_lt1 hCI_hi
            by_cases hUI_noBalk : 0 ≤ utilityInspect lam mu R c_w C_I (1 - P_J) P_J
            · obtain ⟨_, _, heq⟩ := noBalk_interior_isNashEquilibrium hp hCI_lo hCI_hi hUI_noBalk
              exact ⟨1 - P_J, P_J, heq⟩
            · have hUI_top_neg : utilityInspect lam mu R c_w C_I (1 - P_J) P_J < 0 :=
                not_le.mp hUI_noBalk
              have hUD_PJ0 : utilityDiff lam mu R c_w C_I (1 - P_J) P_J = 0 :=
                (utilityDiff_noBalk_eq_zero_iff hp hpos.le hlt1.le).2 rfl
              have hPJ_lt_pT : P_J < pT := by
                have hUD_0_pT_neg : utilityDiff lam mu R c_w C_I 0 pT < 0 := by
                  rw [utilityDiff_def]; linarith [hUJ_tilde0 hpT_le1]
                have hUD_top_pT_neg : utilityDiff lam mu R c_w C_I (1 - pT) pT < 0 := by
                  rcases eq_or_lt_of_le hpT_le1 with hpT1 | hpT_lt1
                  · rw [hpT1] at hUD_0_pT_neg
                    rw [hpT1, sub_self]
                    exact hUD_0_pT_neg
                  · have hs0T : IsValidStrategy 0 pT :=
                      isValidStrategy_iff.mpr ⟨le_rfl, hPJ_tilde_pos.le, by linarith⟩
                    have hm := corollary3_utilityDiff_mono_b_nonneg (C_I := C_I) hb hs0T
                      (sub_pos.mpr hpT_lt1)
                      (isValidStrategy_iff.mpr ⟨by linarith, hPJ_tilde_pos.le, by linarith⟩)
                    rw [zero_add] at hm
                    linarith
                by_contra hge
                rcases eq_or_lt_of_le (not_lt.mp hge) with heq' | hlt'
                · rw [← heq'] at hUD_PJ0; linarith
                · have hstopT : IsValidStrategy (1 - pT) pT :=
                    isValidStrategy_iff.mpr ⟨by linarith, hPJ_tilde_pos.le, by linarith⟩
                  have hm := corollary3_utilityDiff_mono_c (C_I := C_I) hb hstopT
                    (sub_pos.mpr hlt')
                    (isValidStrategy_iff.mpr ⟨by linarith, by linarith, by linarith⟩)
                  have h1 : 1 - pT - (P_J - pT) = 1 - P_J := by ring
                  have h2 : pT + (P_J - pT) = P_J := by ring
                  rw [h1, h2] at hm
                  linarith
              refine exists_brown_equilibrium hp hR_le hCI_lt_no23 hpos.le hPJ_lt_pT
                hUI_top_neg.le (fun p_I hpI0 hpI1 hUI_eq ↦ ?_)
              have hpI_lt_top : p_I < 1 - P_J := by
                rcases eq_or_lt_of_le hpI1 with rfl | hlt
                · linarith
                · exact hlt
              have hs_bot : IsValidStrategy p_I P_J :=
                isValidStrategy_iff.mpr ⟨hpI0, hpos.le, by linarith⟩
              have hm := corollary3_utilityDiff_mono_b_nonneg (C_I := C_I) hb hs_bot
                (sub_pos.mpr hpI_lt_top)
                (isValidStrategy_iff.mpr ⟨by linarith, hpos.le, by linarith⟩)
              have hsum : p_I + (1 - P_J - p_I) = 1 - P_J := by ring
              simp only [hsum, utilityDiff_def] at hm
              rw [utilityDiff_def] at hUD_PJ0
              linarith
  rcases hex with ⟨P_I, P_J, heq⟩
  refine ⟨(P_I, P_J), heq, fun ⟨p_I, p_J⟩ heq' ↦ ?_⟩
  obtain ⟨rfl, rfl⟩ := nashEquilibrium_unique hb heq' heq
  rfl

end

end Papers.arxiv_2503_13232
