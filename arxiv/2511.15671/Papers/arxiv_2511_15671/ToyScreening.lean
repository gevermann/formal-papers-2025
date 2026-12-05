module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihir Rao, "Information Efficiency of
   Scientific Automation", arXiv:2511.15671 (v1), https://arxiv.org/abs/2511.15671v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Papers.arxiv_2511_15671.PartitionLimits

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Toy Efficiency Model and Symmetric vs. Asymmetric Regime Analysis

Formalization of Section 6 ("Numerical Screening of Information-Work Efficiency") of Mihir Rao,
*Information Efficiency of Scientific Automation* (`arXiv:2511.15671v1`).

## Main declarations

- `Papers.arxiv_2511_15671.normalizedBudget`,
  `Papers.arxiv_2511_15671.toyEfficiency`,
  `Papers.arxiv_2511_15671.federatedCompression`,
  `Papers.arxiv_2511_15671.deltaEtaSpecGen`,
  `Papers.arxiv_2511_15671.deltaEtaFedGen`,
  `Papers.arxiv_2511_15671.deltaEtaFedSpec`: dimensionless work budget
  $\omega = \beta W_{\mathrm{tot}} / H_{\mathrm{gen}}$, toy efficiency law
  $\eta^{(\mathrm{str})}(\omega) = \min\{c_{\mathrm{str}}/\omega, 1/(1 + \alpha_{\mathrm{str}})\}$,
  federated compression law $c_{\mathrm{fed}}(N) = c_{\min} + (1 - c_{\min}) / N^\gamma$, and
  pairwise efficiency differences $\Delta\eta$.
- `Papers.arxiv_2511_15671.federatedCompression_one`,
  `Papers.arxiv_2511_15671.federatedCompression_gt_cMin`,
  `Papers.arxiv_2511_15671.federatedCompression_le_one`,
  `Papers.arxiv_2511_15671.federatedCompression_strictAntiOn`,
  `Papers.arxiv_2511_15671.tendsto_federatedCompression_atTop`: boundary values,
  monotonicity in $N \ge 1$, and large-$N$ limit
  $\lim_{N \to \infty} c_{\mathrm{fed}}(N) = c_{\min}$.
- `Papers.arxiv_2511_15671.symmetric_regime_ordering`,
  `Papers.arxiv_2511_15671.symmetric_regime_budgetLimited_eq`,
  `Papers.arxiv_2511_15671.symmetric_regime_priorLimited_strict`: symmetric
  outcome-entropy ordering
  $\eta_{\mathrm{gen}}(\omega) \ge \eta_{\mathrm{fed}}(\omega) \ge \eta_{\mathrm{spec}}(\omega)$.
- `Papers.arxiv_2511_15671.asymmetric_budgetLimited_ordering`,
  `Papers.arxiv_2511_15671.asymmetric_priorLimited_generalist_wins`,
  `Papers.arxiv_2511_15671.asymmetric_deltaEtaFedGen_sign_iff`,
  `Papers.arxiv_2511_15671.asymmetric_deltaEtaFedSpec_sign_iff`,
  `Papers.arxiv_2511_15671.asymmetric_federated_simultaneous_advantage`: asymmetric
  outcome-entropy regime ($\alpha_{\mathrm{gen}} > \alpha_{\mathrm{fed}} > \alpha_{\mathrm{spec}}$),
  exact $\Delta\eta = 0$ phase boundaries, and simultaneous dominance of federated specialization
  over both generalist and specialist architectures.

## Source correspondence

In `main.tex` (Section 6, lines 357-465):
- Subsection 6.1 ("Toy efficiency model", lines 361-407): `normalizedBudget`, `toyEfficiency`,
  `federatedCompression`, `deltaEtaSpecGen`, `deltaEtaFedGen`, `deltaEtaFedSpec`,
  `federatedCompression_one`, `federatedCompression_gt_cMin`, `federatedCompression_le_one`,
  `federatedCompression_strictAntiOn`, `tendsto_federatedCompression_atTop`.
- Subsection 6.2 ("Symmetric outcome-entropy regime", lines 408-430):
  `symmetric_regime_ordering`, `symmetric_regime_budgetLimited_eq`,
  `symmetric_regime_priorLimited_strict`.
- Subsection 6.3 ("Asymmetric outcome-entropy regime", lines 431-465 and Fig. 1):
  `asymmetric_budgetLimited_ordering`, `asymmetric_priorLimited_generalist_wins`,
  `asymmetric_deltaEtaFedGen_sign_iff`, `asymmetric_deltaEtaFedSpec_sign_iff`,
  `asymmetric_federated_simultaneous_advantage`, `asymmetric_benchmark_federated_advantage`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2511_15671

open Filter Topology

@[expose] public section
noncomputable section

/-! ### Toy Efficiency Model and Federated Compression Law -/

/-- Dimensionless work budget `ω = β W_{tot} / H_{gen}` normalized by generalist prior entropy. -/
def normalizedBudget (beta W_tot H_gen : ℝ) : ℝ :=
  beta * W_tot / H_gen

/-- Definitional unfolding of `normalizedBudget`. -/
lemma normalizedBudget_def (beta W_tot H_gen : ℝ) :
    normalizedBudget beta W_tot H_gen = beta * W_tot / H_gen := rfl

/-- Minimal toy efficiency law `η^{(str)}(ω) = min { c_{str} / ω, 1 / (1 + α_{str}) }`
(`eq:numeric-eta`). -/
def toyEfficiency (c alpha omega : ℝ) : ℝ :=
  min (c / omega) (1 / (1 + alpha))

/-- Definitional unfolding of `toyEfficiency`. -/
lemma toyEfficiency_def (c alpha omega : ℝ) :
    toyEfficiency c alpha omega = min (c / omega) (1 / (1 + alpha)) := rfl

/-- Federated effective prior-entropy compression law
`c_{fed}(N) = c_{min} + (1 - c_{min}) / N^γ` (`eq:c-fed`). -/
def federatedCompression (cMin gamma N : ℝ) : ℝ :=
  cMin + (1 - cMin) / N ^ gamma

/-- Definitional unfolding of `federatedCompression`. -/
lemma federatedCompression_def (cMin gamma N : ℝ) :
    federatedCompression cMin gamma N = cMin + (1 - cMin) / N ^ gamma := rfl

/-- Pairwise efficiency difference `Δη_{spec-gen} = η_{spec} - η_{gen}`. -/
def deltaEtaSpecGen (cSpec alphaGen alphaSpec omega : ℝ) : ℝ :=
  toyEfficiency cSpec alphaSpec omega - toyEfficiency 1 alphaGen omega

/-- Definitional unfolding of `deltaEtaSpecGen`. -/
lemma deltaEtaSpecGen_def (cSpec alphaGen alphaSpec omega : ℝ) :
    deltaEtaSpecGen cSpec alphaGen alphaSpec omega =
      toyEfficiency cSpec alphaSpec omega - toyEfficiency 1 alphaGen omega := rfl

/-- Pairwise efficiency difference `Δη_{fed-gen} = η_{fed} - η_{gen}`. -/
def deltaEtaFedGen (cMin gamma N alphaGen alphaFed omega : ℝ) : ℝ :=
  toyEfficiency (federatedCompression cMin gamma N) alphaFed omega -
    toyEfficiency 1 alphaGen omega

/-- Definitional unfolding of `deltaEtaFedGen`. -/
lemma deltaEtaFedGen_def (cMin gamma N alphaGen alphaFed omega : ℝ) :
    deltaEtaFedGen cMin gamma N alphaGen alphaFed omega =
      toyEfficiency (federatedCompression cMin gamma N) alphaFed omega -
        toyEfficiency 1 alphaGen omega := rfl

/-- Pairwise efficiency difference `Δη_{fed-spec} = η_{fed} - η_{spec}`. -/
def deltaEtaFedSpec (cMin gamma N cSpec alphaFed alphaSpec omega : ℝ) : ℝ :=
  toyEfficiency (federatedCompression cMin gamma N) alphaFed omega -
    toyEfficiency cSpec alphaSpec omega

/-- Definitional unfolding of `deltaEtaFedSpec`. -/
lemma deltaEtaFedSpec_def (cMin gamma N cSpec alphaFed alphaSpec omega : ℝ) :
    deltaEtaFedSpec cMin gamma N cSpec alphaFed alphaSpec omega =
      toyEfficiency (federatedCompression cMin gamma N) alphaFed omega -
        toyEfficiency cSpec alphaSpec omega := rfl

/-- At `N = 1`, `c_{fed}(1) = 1`, recovering the unpartitioned generalist factor. -/
@[simp] theorem federatedCompression_one (cMin gamma : ℝ) :
    federatedCompression cMin gamma 1 = 1 := by
  rw [federatedCompression_def, Real.one_rpow, div_one]
  ring

/-- For `c_{min} < 1` and `N > 0`, `c_{fed}(N) > c_{min}`. -/
theorem federatedCompression_gt_cMin {cMin gamma N : ℝ} (hc : cMin < 1) (hN : 0 < N) :
    cMin < federatedCompression cMin gamma N := by
  rw [federatedCompression_def]
  have hpos : 0 < (1 - cMin) / N ^ gamma :=
    div_pos (sub_pos.mpr hc) (Real.rpow_pos_of_pos hN gamma)
  linarith

/-- For `c_{min} ≤ 1`, `γ ≥ 0`, and `N ≥ 1`, `c_{fed}(N) ≤ 1`. -/
theorem federatedCompression_le_one {cMin gamma N : ℝ}
    (hc : cMin ≤ 1) (hgamma : 0 ≤ gamma) (hN : 1 ≤ N) :
    federatedCompression cMin gamma N ≤ 1 := by
  rw [federatedCompression_def]
  have hpow : 1 ≤ N ^ gamma := Real.one_le_rpow hN hgamma
  have hdiv : (1 - cMin) / N ^ gamma ≤ 1 - cMin :=
    div_le_self (sub_nonneg.mpr hc) hpow
  linarith

/-- For `c_{min} < 1` and `γ > 0`, `N ↦ c_{fed}(N)` is strictly decreasing on `[1, ∞)`. -/
theorem federatedCompression_strictAntiOn {cMin gamma : ℝ}
    (hc : cMin < 1) (hgamma : 0 < gamma) :
    StrictAntiOn (federatedCompression cMin gamma) (Set.Ici 1) := by
  intro N₁ hN₁ N₂ hN₂ hlt
  have hN₁_pos : 0 < N₁ := lt_of_lt_of_le zero_lt_one hN₁
  have hpow_lt : N₁ ^ gamma < N₂ ^ gamma := Real.rpow_lt_rpow hN₁_pos.le hlt hgamma
  have hpow_pos : 0 < N₁ ^ gamma := Real.rpow_pos_of_pos hN₁_pos gamma
  rw [federatedCompression_def, federatedCompression_def]
  have hdiv : (1 - cMin) / N₂ ^ gamma < (1 - cMin) / N₁ ^ gamma :=
    div_lt_div_of_pos_left (sub_pos.mpr hc) hpow_pos hpow_lt
  linarith

/-- In the large-partition limit `N → ∞` with `γ > 0`, `c_{fed}(N) → c_{min}`. -/
theorem tendsto_federatedCompression_atTop (cMin : ℝ) {gamma : ℝ} (hgamma : 0 < gamma) :
    Tendsto (federatedCompression cMin gamma) atTop (𝓝 cMin) := by
  have hdiv : Tendsto (fun N : ℝ ↦ (1 - cMin) / N ^ gamma) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hgamma)
  have hadd : Tendsto (fun N : ℝ ↦ cMin + (1 - cMin) / N ^ gamma) atTop (𝓝 (cMin + 0)) :=
    tendsto_const_nhds.add hdiv
  rw [add_zero] at hadd
  exact hadd

/-! ### Symmetric Outcome-Entropy Regime -/

/-- Universal efficiency ordering in the symmetric outcome-entropy regime
(`α_{gen} = α_{fed} = α_{spec} = α_{sym}`): when `c_{spec} ≤ c_{fed}(N) ≤ 1` and `ω > 0`,
`η_{gen}(ω) ≥ η_{fed}(ω) ≥ η_{spec}(ω)` for all `ω > 0`. -/
theorem symmetric_regime_ordering {cSpec cMin gamma N alphaSym omega : ℝ}
    (hspec_fed : cSpec ≤ federatedCompression cMin gamma N)
    (hfed_gen : federatedCompression cMin gamma N ≤ 1)
    (homega : 0 < omega) :
    toyEfficiency cSpec alphaSym omega ≤
      toyEfficiency (federatedCompression cMin gamma N) alphaSym omega ∧
    toyEfficiency (federatedCompression cMin gamma N) alphaSym omega ≤
      toyEfficiency 1 alphaSym omega := by
  rw [toyEfficiency_def, toyEfficiency_def, toyEfficiency_def]
  exact ⟨min_le_min (div_le_div_of_nonneg_right hspec_fed homega.le) le_rfl,
    min_le_min (div_le_div_of_nonneg_right hfed_gen homega.le) le_rfl⟩

/-- Budget-limited plateau in the symmetric regime (Section 6.2, line 418): when
`0 < ω ≤ c_{spec} (1 + α_{sym})` with `0 < c_{spec} ≤ c_{fed}(N) ≤ 1` and `0 ≤ α_{sym}`,
all three strategies achieve the identical ceiling `1 / (1 + α_{sym})`. -/
theorem symmetric_regime_budgetLimited_eq {cSpec cMin gamma N alphaSym omega : ℝ}
    (hspec_fed : cSpec ≤ federatedCompression cMin gamma N)
    (hfed_gen : federatedCompression cMin gamma N ≤ 1)
    (halpha : 0 ≤ alphaSym) (homega : 0 < omega)
    (hbudget : omega ≤ cSpec * (1 + alphaSym)) :
    toyEfficiency cSpec alphaSym omega = 1 / (1 + alphaSym) ∧
    toyEfficiency (federatedCompression cMin gamma N) alphaSym omega = 1 / (1 + alphaSym) ∧
    toyEfficiency 1 alphaSym omega = 1 / (1 + alphaSym) := by
  have h1a : 0 < 1 + alphaSym := by linarith
  have hspec_ceil : 1 / (1 + alphaSym) ≤ cSpec / omega := by
    rw [div_le_div_iff₀ h1a homega, one_mul]
    exact hbudget
  have hfed_ceil : 1 / (1 + alphaSym) ≤ federatedCompression cMin gamma N / omega :=
    hspec_ceil.trans (div_le_div_of_nonneg_right hspec_fed homega.le)
  have hgen_ceil : 1 / (1 + alphaSym) ≤ 1 / omega :=
    hfed_ceil.trans (div_le_div_of_nonneg_right hfed_gen homega.le)
  rw [toyEfficiency_def, toyEfficiency_def, toyEfficiency_def]
  exact ⟨min_eq_right hspec_ceil, min_eq_right hfed_ceil, min_eq_right hgen_ceil⟩

/-- Prior-limited strict separation in the symmetric regime (Section 6.2, line 420): when
`1 + α_{sym} ≤ ω` and `c_{spec} < c_{fed}(N) < 1`,
`η_{gen}(ω) > η_{fed}(ω) > η_{spec}(ω)`. -/
theorem symmetric_regime_priorLimited_strict {cSpec cMin gamma N alphaSym omega : ℝ}
    (hspec_fed : cSpec < federatedCompression cMin gamma N)
    (hfed_gen : federatedCompression cMin gamma N < 1)
    (halpha : 0 ≤ alphaSym) (hprior : 1 + alphaSym ≤ omega) :
    toyEfficiency cSpec alphaSym omega <
      toyEfficiency (federatedCompression cMin gamma N) alphaSym omega ∧
    toyEfficiency (federatedCompression cMin gamma N) alphaSym omega <
      toyEfficiency 1 alphaSym omega := by
  have h1a : 0 < 1 + alphaSym := by linarith
  have homega : 0 < omega := lt_of_lt_of_le h1a hprior
  have hgen_floor : 1 / omega ≤ 1 / (1 + alphaSym) :=
    div_le_div_of_nonneg_left zero_le_one h1a hprior
  have hfed_floor : federatedCompression cMin gamma N / omega ≤ 1 / (1 + alphaSym) :=
    (div_le_div_of_nonneg_right hfed_gen.le homega.le).trans hgen_floor
  have hspec_floor : cSpec / omega ≤ 1 / (1 + alphaSym) :=
    (div_le_div_of_nonneg_right hspec_fed.le homega.le).trans hfed_floor
  rw [toyEfficiency_def, toyEfficiency_def, toyEfficiency_def,
    min_eq_left hspec_floor, min_eq_left hfed_floor, min_eq_left hgen_floor]
  exact ⟨div_lt_div_of_pos_right hspec_fed homega, div_lt_div_of_pos_right hfed_gen homega⟩

/-! ### Asymmetric Outcome-Entropy Regime and Phase Boundaries -/

/-- Deep budget-limited ordering in the asymmetric regime (`α_{gen} > α_{fed} > α_{spec} ≥ 0`,
Section 6.3, line 441): for `0 < ω ≤ c_{spec} (1 + α_{spec})`,
`η_{spec}(ω) > η_{fed}(ω) > η_{gen}(ω)`. -/
theorem asymmetric_budgetLimited_ordering {cSpec cFed alphaGen alphaFed alphaSpec omega : ℝ}
    (halpha1 : 0 ≤ alphaSpec) (halpha2 : alphaSpec < alphaFed) (halpha3 : alphaFed < alphaGen)
    (hspec_fed : cSpec ≤ cFed) (hfed_gen : cFed ≤ 1)
    (homega : 0 < omega) (hbudget : omega ≤ cSpec * (1 + alphaSpec)) :
    toyEfficiency 1 alphaGen omega < toyEfficiency cFed alphaFed omega ∧
      toyEfficiency cFed alphaFed omega < toyEfficiency cSpec alphaSpec omega := by
  have h1s : 0 < 1 + alphaSpec := by linarith
  have h1f : 0 < 1 + alphaFed := by linarith
  have h1g : 0 < 1 + alphaGen := by linarith
  have hspec_ceil : 1 / (1 + alphaSpec) ≤ cSpec / omega := by
    rw [div_le_div_iff₀ h1s homega, one_mul]; exact hbudget
  have hfed_ceil : 1 / (1 + alphaFed) ≤ cFed / omega := by
    have h1 : 1 / (1 + alphaFed) ≤ 1 / (1 + alphaSpec) :=
      div_le_div_of_nonneg_left zero_le_one h1s (by linarith)
    exact h1.trans (hspec_ceil.trans (div_le_div_of_nonneg_right hspec_fed homega.le))
  have hgen_ceil : 1 / (1 + alphaGen) ≤ 1 / omega := by
    have h1 : 1 / (1 + alphaGen) ≤ 1 / (1 + alphaFed) :=
      div_le_div_of_nonneg_left zero_le_one h1f (by linarith)
    exact h1.trans (hfed_ceil.trans (div_le_div_of_nonneg_right hfed_gen homega.le))
  rw [toyEfficiency_def, toyEfficiency_def, toyEfficiency_def,
    min_eq_right hgen_ceil, min_eq_right hfed_ceil, min_eq_right hspec_ceil]
  exact ⟨div_lt_div_of_pos_left zero_lt_one h1f (by linarith),
    div_lt_div_of_pos_left zero_lt_one h1s (by linarith)⟩

/-- High-budget prior-limited reversal in the asymmetric regime (Section 6.3, line 443):
for `ω ≥ 1 + α_{gen}` and `c_{fed} < 1`, the generalist regains strictly higher efficiency
than the federated strategy: `η_{fed}(ω) < η_{gen}(ω) = 1 / ω`. -/
theorem asymmetric_priorLimited_generalist_wins {cFed alphaGen alphaFed omega : ℝ}
    (halpha : 0 ≤ alphaGen) (hfed_gen : cFed < 1) (hprior : 1 + alphaGen ≤ omega) :
    toyEfficiency cFed alphaFed omega < toyEfficiency 1 alphaGen omega ∧
      toyEfficiency 1 alphaGen omega = 1 / omega := by
  have h1g : 0 < 1 + alphaGen := by linarith
  have homega : 0 < omega := lt_of_lt_of_le h1g hprior
  have hgen_floor : 1 / omega ≤ 1 / (1 + alphaGen) :=
    div_le_div_of_nonneg_left zero_le_one h1g hprior
  rw [toyEfficiency_def, toyEfficiency_def, min_eq_left hgen_floor]
  refine ⟨lt_of_le_of_lt (min_le_left _ _) ?_, rfl⟩
  exact div_lt_div_of_pos_right hfed_gen homega

/-- Exact phase-boundary characterization (`Δη_{fed-gen} = 0` contour, Panel D of Fig. 1):
when `0 ≤ α_{fed} < α_{gen}` and `0 < c_{fed} < 1`, for every `ω > 0`:
- `Δη_{fed-gen}(ω) > 0 ↔ ω < c_{fed} (1 + α_{gen})`,
- `Δη_{fed-gen}(ω) = 0 ↔ ω = c_{fed} (1 + α_{gen})`,
- `Δη_{fed-gen}(ω) < 0 ↔ c_{fed} (1 + α_{gen}) < ω`. -/
theorem asymmetric_deltaEtaFedGen_sign_iff {cFed alphaGen alphaFed omega : ℝ}
    (halpha1 : 0 ≤ alphaFed) (halpha2 : alphaFed < alphaGen)
    (hc0 : 0 < cFed) (hc1 : cFed < 1) (homega : 0 < omega) :
    (0 < toyEfficiency cFed alphaFed omega - toyEfficiency 1 alphaGen omega ↔
        omega < cFed * (1 + alphaGen)) ∧
      (toyEfficiency cFed alphaFed omega - toyEfficiency 1 alphaGen omega = 0 ↔
        omega = cFed * (1 + alphaGen)) ∧
      (toyEfficiency cFed alphaFed omega - toyEfficiency 1 alphaGen omega < 0 ↔
        cFed * (1 + alphaGen) < omega) := by
  have h1f : 0 < 1 + alphaFed := by linarith
  have h1g : 0 < 1 + alphaGen := by linarith
  have hceil_lt : 1 / (1 + alphaGen) < 1 / (1 + alphaFed) :=
    div_lt_div_of_pos_left zero_lt_one h1f (by linarith)
  have hcrit_lt : cFed * (1 + alphaGen) < 1 + alphaGen := by nlinarith
  have hpos_iff :
      0 < toyEfficiency cFed alphaFed omega - toyEfficiency 1 alphaGen omega ↔
        omega < cFed * (1 + alphaGen) := by
    by_cases hreg : omega ≤ 1 + alphaGen
    · have hgen : toyEfficiency 1 alphaGen omega = 1 / (1 + alphaGen) := by
        rw [toyEfficiency_def, min_eq_right]
        rw [div_le_div_iff₀ h1g homega, one_mul]
        linarith
      rw [hgen, sub_pos, toyEfficiency_def, lt_min_iff, and_iff_left hceil_lt,
        div_lt_div_iff₀ h1g homega, one_mul]
    · push Not at hreg
      have hgen : toyEfficiency 1 alphaGen omega = 1 / omega := by
        rw [toyEfficiency_def, min_eq_left]
        exact div_le_div_of_nonneg_left zero_le_one h1g hreg.le
      have hfed_lt : toyEfficiency cFed alphaFed omega < 1 / omega :=
        lt_of_le_of_lt (by rw [toyEfficiency_def]; exact min_le_left _ _)
          (div_lt_div_of_pos_right hc1 homega)
      constructor
      · intro hpos; linarith
      · intro hlt; exfalso; linarith
  have hneg_iff :
      toyEfficiency cFed alphaFed omega - toyEfficiency 1 alphaGen omega < 0 ↔
        cFed * (1 + alphaGen) < omega := by
    by_cases hreg : omega ≤ 1 + alphaGen
    · have hgen : toyEfficiency 1 alphaGen omega = 1 / (1 + alphaGen) := by
        rw [toyEfficiency_def, min_eq_right]
        rw [div_le_div_iff₀ h1g homega, one_mul]
        linarith
      rw [hgen, sub_neg, toyEfficiency_def, min_lt_iff, or_iff_left hceil_lt.not_gt,
        div_lt_div_iff₀ homega h1g, one_mul]
    · push Not at hreg
      have hgen : toyEfficiency 1 alphaGen omega = 1 / omega := by
        rw [toyEfficiency_def, min_eq_left]
        exact div_le_div_of_nonneg_left zero_le_one h1g hreg.le
      have hfed_lt : toyEfficiency cFed alphaFed omega < 1 / omega :=
        lt_of_le_of_lt (by rw [toyEfficiency_def]; exact min_le_left _ _)
          (div_lt_div_of_pos_right hc1 homega)
      constructor
      · intro _; linarith
      · intro _; linarith
  refine ⟨hpos_iff, ?_, hneg_iff⟩
  constructor
  · intro heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd heq (hpos_iff.mpr hlt).ne'
    · exact absurd heq (hneg_iff.mpr hgt).ne
  · intro heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (hneg_iff.mp hlt).ne heq.symm
    · exact (hpos_iff.mp hgt).ne' heq.symm

/-- Exact phase-boundary characterization (`Δη_{fed-spec} = 0` contour, Panel F of Fig. 1):
when `0 ≤ α_{spec} < α_{fed}` and `0 < c_{min} < c_{fed}`, for every `ω > 0`:
- `Δη_{fed-spec}(ω) < 0 ↔ ω < c_{min} (1 + α_{fed})`,
- `Δη_{fed-spec}(ω) = 0 ↔ ω = c_{min} (1 + α_{fed})`,
- `Δη_{fed-spec}(ω) > 0 ↔ c_{min} (1 + α_{fed}) < ω`. -/
theorem asymmetric_deltaEtaFedSpec_sign_iff {cMin cFed alphaFed alphaSpec omega : ℝ}
    (halpha1 : 0 ≤ alphaSpec) (halpha2 : alphaSpec < alphaFed)
    (hc0 : 0 < cMin) (hc1 : cMin < cFed) (homega : 0 < omega) :
    (toyEfficiency cFed alphaFed omega - toyEfficiency cMin alphaSpec omega < 0 ↔
        omega < cMin * (1 + alphaFed)) ∧
      (toyEfficiency cFed alphaFed omega - toyEfficiency cMin alphaSpec omega = 0 ↔
        omega = cMin * (1 + alphaFed)) ∧
      (0 < toyEfficiency cFed alphaFed omega - toyEfficiency cMin alphaSpec omega ↔
        cMin * (1 + alphaFed) < omega) := by
  have h1s : 0 < 1 + alphaSpec := by linarith
  have h1f : 0 < 1 + alphaFed := by linarith
  have hceil_lt : 1 / (1 + alphaFed) < 1 / (1 + alphaSpec) :=
    div_lt_div_of_pos_left zero_lt_one h1s (by linarith)
  have hcrit_lt : cMin * (1 + alphaSpec) < cMin * (1 + alphaFed) := by nlinarith
  have hpos_iff :
      0 < toyEfficiency cFed alphaFed omega - toyEfficiency cMin alphaSpec omega ↔
        cMin * (1 + alphaFed) < omega := by
    by_cases hreg : omega ≤ cMin * (1 + alphaSpec)
    · have hspec : toyEfficiency cMin alphaSpec omega = 1 / (1 + alphaSpec) := by
        rw [toyEfficiency_def, min_eq_right]
        rw [div_le_div_iff₀ h1s homega, one_mul]
        exact hreg
      have hfed_lt : toyEfficiency cFed alphaFed omega < 1 / (1 + alphaSpec) :=
        lt_of_le_of_lt (by rw [toyEfficiency_def]; exact min_le_right _ _) hceil_lt
      constructor
      · intro hpos; linarith
      · intro hgt; exfalso; linarith
    · push Not at hreg
      have hspec : toyEfficiency cMin alphaSpec omega = cMin / omega := by
        rw [toyEfficiency_def, min_eq_left]
        rw [div_le_div_iff₀ homega h1s, one_mul]
        exact hreg.le
      have hcfed_gt : cMin / omega < cFed / omega := div_lt_div_of_pos_right hc1 homega
      rw [hspec, sub_pos, toyEfficiency_def, lt_min_iff, and_iff_right hcfed_gt,
        div_lt_div_iff₀ homega h1f, one_mul]
  have hneg_iff :
      toyEfficiency cFed alphaFed omega - toyEfficiency cMin alphaSpec omega < 0 ↔
        omega < cMin * (1 + alphaFed) := by
    by_cases hreg : omega ≤ cMin * (1 + alphaSpec)
    · have hspec : toyEfficiency cMin alphaSpec omega = 1 / (1 + alphaSpec) := by
        rw [toyEfficiency_def, min_eq_right]
        rw [div_le_div_iff₀ h1s homega, one_mul]
        exact hreg
      have hfed_lt : toyEfficiency cFed alphaFed omega < 1 / (1 + alphaSpec) :=
        lt_of_le_of_lt (by rw [toyEfficiency_def]; exact min_le_right _ _) hceil_lt
      constructor
      · intro _; linarith
      · intro _; linarith
    · push Not at hreg
      have hspec : toyEfficiency cMin alphaSpec omega = cMin / omega := by
        rw [toyEfficiency_def, min_eq_left]
        rw [div_le_div_iff₀ homega h1s, one_mul]
        exact hreg.le
      have hcfed_gt : cMin / omega < cFed / omega := div_lt_div_of_pos_right hc1 homega
      rw [hspec, sub_neg, toyEfficiency_def, min_lt_iff, or_iff_right hcfed_gt.not_gt,
        div_lt_div_iff₀ h1f homega, one_mul]
  refine ⟨hneg_iff, ?_, hpos_iff⟩
  constructor
  · intro heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd heq (hneg_iff.mpr hlt).ne
    · exact absurd heq (hpos_iff.mpr hgt).ne'
  · intro heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (hneg_iff.mp hlt).ne heq
    · exact (hpos_iff.mp hgt).ne' heq

/-- Simultaneous federated dominance window (Section 6.3, lines 443-446 and 464):
in the asymmetric regime `0 ≤ α_{spec} < α_{fed} < α_{gen}` with `0 < c_{min} < c_{fed} < 1`,
for every normalized budget `ω` in the open interval
`c_{min} (1 + α_{fed}) < ω < c_{fed} (1 + α_{gen})`,
federated specialization strictly outperforms both the generalist and the maximally focused
specialist simultaneously: `Δη_{fed-gen}(ω) > 0` and `Δη_{fed-spec}(ω) > 0`. -/
theorem asymmetric_federated_simultaneous_advantage
    {cMin gamma N alphaGen alphaFed alphaSpec omega : ℝ}
    (halpha1 : 0 ≤ alphaSpec) (halpha2 : alphaSpec < alphaFed) (halpha3 : alphaFed < alphaGen)
    (hc0 : 0 < cMin) (hc1 : cMin < 1) (hN : 1 < N) (hgamma : 0 < gamma)
    (hlow : cMin * (1 + alphaFed) < omega)
    (hhigh : omega < federatedCompression cMin gamma N * (1 + alphaGen)) :
    0 < deltaEtaFedGen cMin gamma N alphaGen alphaFed omega ∧
      0 < deltaEtaFedSpec cMin gamma N cMin alphaFed alphaSpec omega := by
  have h1f : 0 < 1 + alphaFed := by linarith
  have homega : 0 < omega := lt_trans (mul_pos hc0 h1f) hlow
  have hN_pos : 0 < N := lt_trans zero_lt_one hN
  have hcfed_gt : cMin < federatedCompression cMin gamma N :=
    federatedCompression_gt_cMin hc1 hN_pos
  have hcfed_le1 : federatedCompression cMin gamma N ≤ 1 :=
    federatedCompression_le_one hc1.le hgamma.le hN.le
  have hcfed_lt1 : federatedCompression cMin gamma N < 1 := by
    have hanti := federatedCompression_strictAntiOn hc1 hgamma
      (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hN.le) hN
    simpa [federatedCompression_one] using hanti
  have hfg := (asymmetric_deltaEtaFedGen_sign_iff
    (by linarith) halpha3 (lt_trans hc0 hcfed_gt) hcfed_lt1 homega).1.mpr hhigh
  have hfs := (asymmetric_deltaEtaFedSpec_sign_iff
    halpha1 halpha2 hc0 hcfed_gt homega).2.2.mpr hlow
  exact ⟨hfg, hfs⟩

/-- Instantiation on the numerical screening benchmark parameters of Section 6.1 (line 406):
`(α_{gen}, α_{fed}, α_{spec}) = (0.8, 0.4, 0.2)`, `c_{min} = 0.05`, `γ = 1`, `N = 2`, `ω = 0.5`,
verifying that federated specialization achieves strictly higher efficiency than both the
generalist (`Δη_{fed-gen} > 0`) and the maximally focused specialist (`Δη_{fed-spec} > 0`). -/
theorem asymmetric_benchmark_federated_advantage :
    0 < deltaEtaFedGen (5 / 100) 1 2 (8 / 10) (4 / 10) (1 / 2) ∧
      0 < deltaEtaFedSpec (5 / 100) 1 2 (5 / 100) (4 / 10) (2 / 10) (1 / 2) := by
  refine asymmetric_federated_simultaneous_advantage
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_
  rw [federatedCompression_def, Real.rpow_one]
  norm_num

end
end

end Papers.arxiv_2511_15671
