module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferdinand Verhulst, "A conceptual model for
   growth by Capital-Education investments", arXiv:2512.08594v1 (2025-12-09),
   https://arxiv.org/abs/2512.08594v1. Original paper copyright (c) 2025 Ferdinand Verhulst,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Analysis.ODE.LocalStability
public import PaperLib.Analysis.ODE.Observability
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import PaperLib.Analysis.ODE.PlanarStability
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2512_08594.Defs

import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Analysis.ODE.Bendixson
import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The Basic Capital–Education Growth Model and Stability (`arXiv:2512.08594v1`)

Analytical theory of Section 2 (`Econmodel.tex`, lines 179–320) of Ferdinand Verhulst,
*A conceptual model for growth by Capital-Education investments* (`arXiv:2512.08594v1`,
2025-12-09), formalized under standard Lean axioms.

## Main declarations

1. **Diminishing returns and sublinear scaling**:
   - `Papers.arxiv_2512_08594.basicField_eq_investment_sub_decay`,
     `Papers.arxiv_2512_08594.hasDerivAt_cobbDouglasOutput_education`,
     `Papers.arxiv_2512_08594.deriv_cobbDouglasOutput_education_pos`,
     `Papers.arxiv_2512_08594.strictConcaveOn_cobbDouglasOutput_education`,
     `Papers.arxiv_2512_08594.hasDerivAt_cobbDouglasOutput_capital`,
     `Papers.arxiv_2512_08594.deriv_cobbDouglasOutput_capital_pos`,
     `Papers.arxiv_2512_08594.strictConcaveOn_cobbDouglasOutput_capital`,
     `Papers.arxiv_2512_08594.cobbDouglasOutput_lt_mul_of_sum_lt_one`.
2. **Equal-decay invariant manifold**:
   - `Papers.arxiv_2512_08594.equalDecayManifold`,
     `Papers.arxiv_2512_08594.equalDecay_gap_eq_mul_exp`,
     `Papers.arxiv_2512_08594.isPositivelyInvariant_equalDecayManifold`.
3. **Interior/boundary equilibria and AK balanced-growth rays**:
   - `Papers.arxiv_2512_08594.equilOutput_eq`,
     `Papers.arxiv_2512_08594.isBasicEquilibrium_posQuadrant_iff_rpow`,
     `Papers.arxiv_2512_08594.isBasicEquilibrium_and_mem_posQuadrant_iff`,
     `Papers.arxiv_2512_08594.isBasicEquilibrium_nonneg_not_mem_posQuadrant_iff`,
     `Papers.arxiv_2512_08594.exists_posQuadrant_basicEquilibrium_of_add_eq_one_iff`,
     `Papers.arxiv_2512_08594.akBalancedRay_solves_and_grows`,
     `Papers.arxiv_2512_08594.akEqualDecayRay_solves_and_grows`.
4. **Fréchet linearization, saddle instability (`1 < α + β`), and global stability (`α + β < 1`)**:
   - `Papers.arxiv_2512_08594.hasFDerivAt_basicField_equilPoint`,
     `Papers.arxiv_2512_08594.planarDivergence_basicField_equilPoint`,
     `Papers.arxiv_2512_08594.not_isLyapunovStable_basicField_equilPoint_of_one_lt_add`,
     `Papers.arxiv_2512_08594.charpoly_basicJacobianMatrix_stableNode`,
     `Papers.arxiv_2512_08594.isLocallyAsymptoticallyStable_basicField_equilPoint`,
     `Papers.arxiv_2512_08594.exists_ball_localExpDecay_basicField_equilPoint`,
     `Papers.arxiv_2512_08594.existsUnique_globalForward_basicField`,
     `Papers.arxiv_2512_08594.tendsto_equilPoint_of_posQuadrant_trajectory`,
     `Papers.arxiv_2512_08594.tendsto_equilOutput_of_posQuadrant_trajectory`,
     `Papers.arxiv_2512_08594.isGloballyAsymptoticallyStableIn_posQuadrant_basicField`,
     `Papers.arxiv_2512_08594.isGloballyAsymptoticallyStableIn_benchmark`.

## Source correspondence

Corresponds to `arXiv:2512.08594v1` (`Econmodel.tex`, Section 2, lines 179–320):
* `\label{CB}`, `\label{sys1}` (lines 191–241):
  `basicField_eq_investment_sub_decay`, `strictConcaveOn_cobbDouglasOutput_education`,
  `strictConcaveOn_cobbDouglasOutput_capital`, `cobbDouglasOutput_lt_mul_of_sum_lt_one`.
* `\label{figE1}` (lines 243–247): `equalDecayManifold`, `equalDecay_gap_eq_mul_exp`,
  `isPositivelyInvariant_equalDecayManifold`.
* `\label{critpt}` and AK discussion (lines 248–280): `isBasicEquilibrium_posQuadrant_iff_rpow`,
  `isBasicEquilibrium_and_mem_posQuadrant_iff`,
  `exists_posQuadrant_basicEquilibrium_of_add_eq_one_iff`, `akBalancedRay_solves_and_grows`.
* `\label{lincrit}`, and stability analysis (lines 281–315):
  `hasFDerivAt_basicField_equilPoint`, `planarDivergence_basicField_equilPoint`,
  `not_isLyapunovStable_basicField_equilPoint_of_one_lt_add`,
  `charpoly_basicJacobianMatrix_stableNode`, `isLocallyAsymptoticallyStable_basicField_equilPoint`,
  `existsUnique_globalForward_basicField`, `tendsto_equilPoint_of_posQuadrant_trajectory`,
  `tendsto_equilOutput_of_posQuadrant_trajectory`,
  `isGloballyAsymptoticallyStableIn_posQuadrant_basicField`.

## Formalization Notes

None in the analytical model or stability theory of Section 2; see `EducationEffectiveness.lean`
and `README.md#formalization-notes` for the Figure 1 caption coordinate note.
-/

public section
namespace Papers.arxiv_2512_08594
open Filter Matrix Set Topology

/-! ### 1. Diminishing returns and sublinear scaling (`\label{CB}`, lines 191–198) -/

/-- Decomposition of `basicField` into gross investment minus proportional depreciation
(`I_k - δ_k * K`, `I_r - δ_r * E`). -/
theorem basicField_eq_investment_sub_decay (α β sK δK sR δR : ℝ) (p : ℝ × ℝ) :
    basicField α β sK δK sR δR p =
      (capitalInvestment sK (cobbDouglasOutput α β p.2 p.1) - δK * p.1,
       educationInvestment sR (cobbDouglasOutput α β p.2 p.1) - δR * p.2) := by
  rw [basicField_apply, capitalInvestment_def, educationInvestment_def]

/-- Partial derivative of `cobbDouglasOutput α β E K` with respect to education `E > 0`. -/
theorem hasDerivAt_cobbDouglasOutput_education {α β E K : ℝ} (hE : 0 < E) :
    HasDerivAt (fun E ↦ cobbDouglasOutput α β E K) (α * E ^ (α - 1) * K ^ β) E := by
  simp only [cobbDouglasOutput_def]; exact (Real.hasDerivAt_rpow_const (Or.inl hE.ne')).mul_const _

/-- Strictly positive marginal product of education when `0 < α`, `0 < E`, and `0 < K`. -/
theorem deriv_cobbDouglasOutput_education_pos {α β E K : ℝ}
    (hα : 0 < α) (hE : 0 < E) (hK : 0 < K) :
    0 < deriv (fun E ↦ cobbDouglasOutput α β E K) E := by
  rw [(hasDerivAt_cobbDouglasOutput_education hE).deriv]
  exact mul_pos (mul_pos hα (Real.rpow_pos_of_pos hE (α - 1))) (Real.rpow_pos_of_pos hK β)

/-- Partial derivative of `cobbDouglasOutput α β E K` with respect to capital `K > 0`. -/
theorem hasDerivAt_cobbDouglasOutput_capital {α β E K : ℝ} (hK : 0 < K) :
    HasDerivAt (fun K ↦ cobbDouglasOutput α β E K) (β * E ^ α * K ^ (β - 1)) K := by
  simp only [cobbDouglasOutput_def]
  simpa [mul_assoc, mul_left_comm, mul_comm] using
    (Real.hasDerivAt_rpow_const (Or.inl hK.ne')).const_mul (E ^ α)

/-- Strictly positive marginal product of physical capital when `0 < β`, `0 < E`, and `0 < K`. -/
theorem deriv_cobbDouglasOutput_capital_pos {α β E K : ℝ}
    (hβ : 0 < β) (hE : 0 < E) (hK : 0 < K) :
    0 < deriv (fun K ↦ cobbDouglasOutput α β E K) K := by
  rw [(hasDerivAt_cobbDouglasOutput_capital hK).deriv]
  exact mul_pos (mul_pos hβ (Real.rpow_pos_of_pos hE α)) (Real.rpow_pos_of_pos hK (β - 1))

/-- Strict concavity of output in education on `(0, ∞)` when `0 < α < 1` and `0 < K`. -/
theorem strictConcaveOn_cobbDouglasOutput_education {α β K : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hK : 0 < K) :
    StrictConcaveOn ℝ (Ioi 0) (fun E ↦ cobbDouglasOutput α β E K) := by
  obtain ⟨_, hsc⟩ := Real.strictConcaveOn_rpow hα₀ hα₁
  refine ⟨convex_Ioi 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hlt := hsc (Ioi_subset_Ici_self hx) (Ioi_subset_Ici_self hy) hxy ha hb hab
  simp only [cobbDouglasOutput_def, smul_eq_mul] at hlt ⊢
  linarith [mul_lt_mul_of_pos_right hlt (Real.rpow_pos_of_pos hK β)]

/-- Strict concavity of output in physical capital on `(0, ∞)` when `0 < β < 1` and `0 < E`. -/
theorem strictConcaveOn_cobbDouglasOutput_capital {α β E : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β < 1) (hE : 0 < E) :
    StrictConcaveOn ℝ (Ioi 0) (fun K ↦ cobbDouglasOutput α β E K) := by
  obtain ⟨_, hsc⟩ := Real.strictConcaveOn_rpow hβ₀ hβ₁
  refine ⟨convex_Ioi 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hlt := hsc (Ioi_subset_Ici_self hx) (Ioi_subset_Ici_self hy) hxy ha hb hab
  simp only [cobbDouglasOutput_def, smul_eq_mul] at hlt ⊢
  linarith [mul_lt_mul_of_pos_left hlt (Real.rpow_pos_of_pos hE α)]

/-- Sublinear joint scaling of output for `1 < c`, `0 < E, K`, and `α + β < 1`. -/
theorem cobbDouglasOutput_lt_mul_of_sum_lt_one {α β c E K : ℝ}
    (hc : 1 < c) (hE : 0 < E) (hK : 0 < K) (hαβ : α + β < 1) :
    cobbDouglasOutput α β (c * E) (c * K) < c * cobbDouglasOutput α β E K := by
  rw [cobbDouglasOutput_smul_of_pos (zero_lt_one.trans hc) hE.le hK.le]
  exact mul_lt_mul_of_pos_right (by simpa using Real.rpow_lt_rpow_of_exponent_lt hc hαβ)
    (cobbDouglasOutput_pos hE hK)

/-! ### 2. Equal-decay invariant manifold (`\label{figE1}`, lines 243–246) -/

/-- Linear manifold `{p : ℝ × ℝ | p.1 = (s_k / s_r) * p.2}` in `(K, E)` coordinates. -/
def equalDecayManifold (sK sR : ℝ) : Set (ℝ × ℝ) := {p | p.1 = (sK / sR) * p.2}
theorem equalDecayManifold_def (sK sR : ℝ) :
    equalDecayManifold sK sR = {p : ℝ × ℝ | p.1 = (sK / sR) * p.2} := by rfl
@[simp, grind =] theorem mem_equalDecayManifold_iff {sK sR : ℝ} {p : ℝ × ℝ} :
    p ∈ equalDecayManifold sK sR ↔ p.1 = (sK / sR) * p.2 := by rfl

/-- Exact exponential decay of `K(t) - (s_k / s_r) * E(t)` when `s_r ≠ 0` and `δ_k = δ_r`. -/
theorem equalDecay_gap_eq_mul_exp {α β sK δK sR δR : ℝ} {γ : ℝ → ℝ × ℝ}
    (hsR : sR ≠ 0) (hδ : δK = δR)
    (hγ : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt γ (basicField α β sK δK sR δR (γ t)) (Ici 0) t) :
    ∀ t ≥ 0, (γ t).1 - (sK / sR) * (γ t).2 =
      ((γ 0).1 - (sK / sR) * (γ 0).2) * Real.exp (-δK * t) := by
  let z : ℝ → ℝ := fun t ↦ (γ t).1 - (sK / sR) * (γ t).2
  refine ODE.eq_mul_exp_of_hasDerivWithinAt_mul (c := -δK) (y := z) fun t ht ↦ ?_
  have halg : (basicField α β sK δK sR δR (γ t)).1 -
      (sK / sR) * (basicField α β sK δK sR δR (γ t)).2 = -δK * z t := by
    simp only [basicField_fst, basicField_snd, z, ← hδ]
    linear_combination -(cobbDouglasOutput α β (γ t).2 (γ t).1) * (div_mul_cancel₀ sK hsR)
  exact halg ▸ ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hγ t ht)).sub
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hγ t ht)).const_mul _)

/-- Forward invariance of `equalDecayManifold` along forward trajectories when `s_r ≠ 0` and
`δ_k = δ_r`. -/
theorem mem_equalDecayManifold_of_hasDerivWithinAt {α β sK δK sR δR : ℝ} {γ : ℝ → ℝ × ℝ}
    (hsR : sR ≠ 0) (hδ : δK = δR)
    (hγ : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt γ (basicField α β sK δK sR δR (γ t)) (Ici 0) t)
    (h0 : γ 0 ∈ equalDecayManifold sK sR) :
    ∀ t ≥ 0, γ t ∈ equalDecayManifold sK sR := fun t ht ↦ by
  have h := equalDecay_gap_eq_mul_exp hsR hδ hγ t ht
  rw [mem_equalDecayManifold_iff] at h0 ⊢; rw [h0, sub_self, zero_mul] at h; linarith

/-- Positive invariance of `equalDecayManifold` for `basicField` when `s_r ≠ 0` and `δ_k = δ_r`. -/
theorem isPositivelyInvariant_equalDecayManifold {α β sK δK sR δR : ℝ}
    (hsR : sR ≠ 0) (hδ : δK = δR) :
    ODE.IsPositivelyInvariant (basicField α β sK δK sR δR) (equalDecayManifold sK sR) :=
  ODE.isPositivelyInvariant_iff.mpr fun _ hγ h0 t ht ↦
    mem_equalDecayManifold_of_hasDerivWithinAt hsR hδ (fun _ hs ↦ hγ.hasDerivWithinAt hs) h0 t ht

/-! ### 3. Interior and boundary equilibria (`\label{critpt}`, lines 249–253) -/

/-- Closed-form power identity for the interior equilibrium National Product `equilOutput`. -/
theorem equilOutput_eq {α β sK δK sR δR : ℝ}
    (hsK : 0 < sK) (hδK : 0 < δK) (hsR : 0 < sR) (hδR : 0 < δR) :
    equilOutput α β sK δK sR δR = ((sR / δR) ^ α * (sK / δK) ^ β) ^ ((1 - α - β)⁻¹) := by
  rw [equilOutput_def, cobbDouglasOutput_def, equilEducation_def, equilCapital_def]
  set a := sR / δR; set b := sK / δK; have ha : 0 < a := div_pos hsR hδR
  have hb : 0 < b := div_pos hsK hδK
  rw [← Real.rpow_mul (mul_nonneg (Real.rpow_nonneg ha.le _) (Real.rpow_nonneg hb.le _)),
    ← Real.rpow_mul (mul_nonneg (Real.rpow_nonneg ha.le _) (Real.rpow_nonneg hb.le _))]
  simp only [Real.mul_rpow (Real.rpow_nonneg ha.le _) (Real.rpow_nonneg hb.le _),
    ← Real.rpow_mul ha.le, ← Real.rpow_mul hb.le]
  rw [mul_mul_mul_comm, ← Real.rpow_add ha, ← Real.rpow_add hb]; congr 2 <;> ring

private lemma rpow_inv_scale {a b q : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hq : q ≠ 0) :
    a * b ^ q⁻¹ = (a ^ q * b) ^ q⁻¹ := by
  rw [Real.mul_rpow (Real.rpow_nonneg ha.le q) hb, ← Real.rpow_mul ha.le, mul_inv_cancel₀ hq,
    Real.rpow_one]

/-- Equilibrium capital-to-output ratio `K₀ = (s_k / δ_k) * Y₀` when `1 - α - β ≠ 0`. -/
theorem equilCapital_eq_mul_equilOutput {α β sK δK sR δR : ℝ}
    (hsK : 0 < sK) (hδK : 0 < δK) (hsR : 0 < sR) (hδR : 0 < δR) (hq : 1 - α - β ≠ 0) :
    equilCapital α β sK δK sR δR = (sK / δK) * equilOutput α β sK δK sR δR := by
  have hrR : 0 < sR / δR := div_pos hsR hδR; have hrK : 0 < sK / δK := div_pos hsK hδK
  rw [equilOutput_eq hsK hδK hsR hδR, equilCapital_def,
    rpow_inv_scale hrK (mul_nonneg (Real.rpow_nonneg hrR.le _) (Real.rpow_nonneg hrK.le _)) hq]
  refine congrArg (· ^ (1 - α - β)⁻¹) ?_
  rw [show 1 - α = 1 - α - β + β by ring, Real.rpow_add hrK]; ring

/-- Equilibrium education-to-output ratio `E₀ = (s_r / δ_r) * Y₀` when `1 - α - β ≠ 0`. -/
theorem equilEducation_eq_mul_equilOutput {α β sK δK sR δR : ℝ}
    (hsK : 0 < sK) (hδK : 0 < δK) (hsR : 0 < sR) (hδR : 0 < δR) (hq : 1 - α - β ≠ 0) :
    equilEducation α β sK δK sR δR = (sR / δR) * equilOutput α β sK δK sR δR := by
  have hrR : 0 < sR / δR := div_pos hsR hδR; have hrK : 0 < sK / δK := div_pos hsK hδK
  rw [equilOutput_eq hsK hδK hsR hδR, equilEducation_def,
    rpow_inv_scale hrR (mul_nonneg (Real.rpow_nonneg hrR.le _) (Real.rpow_nonneg hrK.le _)) hq]
  refine congrArg (· ^ (1 - α - β)⁻¹) ?_
  rw [show 1 - β = 1 - α - β + α by ring, Real.rpow_add hrR]; ring

/-- Equilibrium capital-to-education ratio `K₀ / E₀ = (s_k / δ_k) / (s_r / δ_r)` when
`1 - α - β ≠ 0`. -/
theorem equilCapital_div_equilEducation {α β sK δK sR δR : ℝ}
    (hsK : 0 < sK) (hδK : 0 < δK) (hsR : 0 < sR) (hδR : 0 < δR) (hq : 1 - α - β ≠ 0) :
    equilCapital α β sK δK sR δR / equilEducation α β sK δK sR δR = (sK / δK) / (sR / δR) := by
  rw [equilCapital_eq_mul_equilOutput hsK hδK hsR hδR hq,
    equilEducation_eq_mul_equilOutput hsK hδK hsR hδR hq]
  exact mul_div_mul_right (sK / δK) (sR / δR) (equilOutput_pos hsK hδK hsR hδR).ne'

/-- Power-law characterization of positive-quadrant equilibria of `basicField`. -/
theorem isBasicEquilibrium_posQuadrant_iff_rpow {α β sK δK sR δR : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ posQuadrant) (hsK : 0 < sK) (hsR : 0 < sR) :
    IsBasicEquilibrium α β sK δK sR δR p ↔
      p.2 ^ α = (δK / sK) * p.1 ^ (1 - β) ∧ p.1 ^ β = (δR / sR) * p.2 ^ (1 - α) := by
  obtain ⟨hK, hE⟩ := mem_posQuadrant_iff.mp hp; rw [isBasicEquilibrium_iff, cobbDouglasOutput_def]
  have hK1 : p.1 ^ (1 - β) * p.1 ^ β = p.1 := by
    rw [← Real.rpow_add hK, sub_add_cancel, Real.rpow_one]
  have hE1 : p.2 ^ (1 - α) * p.2 ^ α = p.2 := by
    rw [← Real.rpow_add hE, sub_add_cancel, Real.rpow_one]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩⟩
  · apply mul_right_cancel₀ (Real.rpow_pos_of_pos hK β).ne'
    rw [mul_assoc, hK1, div_mul_eq_mul_div, eq_div_iff hsK.ne']; linarith
  · apply mul_right_cancel₀ (Real.rpow_pos_of_pos hE α).ne'
    rw [mul_assoc, hE1, div_mul_eq_mul_div, eq_div_iff hsR.ne']; linarith
  · rw [h1]; linear_combination (p.1 ^ (1 - β) * p.1 ^ β) * mul_div_cancel₀ δK hsK.ne' + δK * hK1
  · rw [h2]; linear_combination (p.2 ^ (1 - α) * p.2 ^ α) * mul_div_cancel₀ δR hsR.ne' + δR * hE1

/-- `equilPoint` is an equilibrium of `basicField` whenever `s_k, δ_k, s_r, δ_r > 0` and
`1 - α - β ≠ 0`. -/
theorem isBasicEquilibrium_equilPoint {α β sK δK sR δR : ℝ}
    (hsK : 0 < sK) (hδK : 0 < δK) (hsR : 0 < sR) (hδR : 0 < δR) (hq : 1 - α - β ≠ 0) :
    IsBasicEquilibrium α β sK δK sR δR (equilPoint α β sK δK sR δR) := by
  rw [isBasicEquilibrium_iff, equilPoint_fst, equilPoint_snd, ← equilOutput_def,
    equilCapital_eq_mul_equilOutput hsK hδK hsR hδR hq,
    equilEducation_eq_mul_equilOutput hsK hδK hsR hδR hq]
  exact ⟨by linear_combination -(equilOutput α β sK δK sR δR) * (mul_div_cancel₀ sK hδK.ne'),
    by linear_combination -(equilOutput α β sK δK sR δR) * (mul_div_cancel₀ sR hδR.ne')⟩

private lemma rpow_output_eq_of_isBasicEquilibrium {α β sK δK sR δR : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ posQuadrant) (hsK : 0 < sK) (hδK : 0 < δK) (hsR : 0 < sR) (hδR : 0 < δR)
    (heq : IsBasicEquilibrium α β sK δK sR δR p) :
    let Y := cobbDouglasOutput α β p.2 p.1
    p.1 = (sK / δK) * Y ∧ p.2 = (sR / δR) * Y ∧
      Y ^ (1 - α - β) = (sR / δR) ^ α * (sK / δK) ^ β := by
  obtain ⟨hK, hE⟩ := mem_posQuadrant_iff.mp hp; obtain ⟨h1, h2⟩ := isBasicEquilibrium_iff.mp heq
  let Y := cobbDouglasOutput α β p.2 p.1; have hY_pos : 0 < Y := cobbDouglasOutput_pos hE hK
  have hK_eq : p.1 = (sK / δK) * Y := by rw [div_mul_eq_mul_div, eq_div_iff hδK.ne']; linarith
  have hE_eq : p.2 = (sR / δR) * Y := by rw [div_mul_eq_mul_div, eq_div_iff hδR.ne']; linarith
  refine ⟨hK_eq, hE_eq, mul_right_cancel₀ (Real.rpow_pos_of_pos hY_pos (α + β)).ne' ?_⟩
  calc Y ^ (1 - α - β) * Y ^ (α + β) = Y := by
        rw [← Real.rpow_add hY_pos, show 1 - α - β + (α + β) = (1 : ℝ) by ring, Real.rpow_one]
    _ = ((sR / δR) * Y) ^ α * ((sK / δK) * Y) ^ β := by
        rw [← hK_eq, ← hE_eq, ← cobbDouglasOutput_def]
    _ = (sR / δR) ^ α * (sK / δK) ^ β * Y ^ (α + β) := by
        rw [Real.mul_rpow (div_pos hsR hδR).le hY_pos.le,
          Real.mul_rpow (div_pos hsK hδK).le hY_pos.le, Real.rpow_add hY_pos]; ring

/-- Uniqueness of `equilPoint` among positive-quadrant equilibria when `1 - α - β ≠ 0`. -/
theorem eq_equilPoint_of_isBasicEquilibrium {α β sK δK sR δR : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ posQuadrant) (hsK : 0 < sK) (hδK : 0 < δK) (hsR : 0 < sR) (hδR : 0 < δR)
    (hq : 1 - α - β ≠ 0) (heq : IsBasicEquilibrium α β sK δK sR δR p) :
    p = equilPoint α β sK δK sR δR := by
  obtain ⟨hK, hE⟩ := mem_posQuadrant_iff.mp hp
  obtain ⟨hK_eq, hE_eq, hY_pow⟩ := rpow_output_eq_of_isBasicEquilibrium hp hsK hδK hsR hδR heq
  have hY_eq : cobbDouglasOutput α β p.2 p.1 = equilOutput α β sK δK sR δR := by
    rw [equilOutput_eq hsK hδK hsR hδR, ← hY_pow, ← Real.rpow_mul (cobbDouglasOutput_pos hE hK).le,
      mul_inv_cancel₀ hq, Real.rpow_one]
  exact Prod.ext
    (by rw [equilPoint_fst, equilCapital_eq_mul_equilOutput hsK hδK hsR hδR hq, hK_eq, hY_eq])
    (by rw [equilPoint_snd, equilEducation_eq_mul_equilOutput hsK hδK hsR hδR hq, hE_eq, hY_eq])

/-- Complete characterization of positive-quadrant equilibria when `1 - α - β ≠ 0`. -/
theorem isBasicEquilibrium_and_mem_posQuadrant_iff {α β sK δK sR δR : ℝ} {p : ℝ × ℝ}
    (hsK : 0 < sK) (hδK : 0 < δK) (hsR : 0 < sR) (hδR : 0 < δR) (hq : 1 - α - β ≠ 0) :
    p ∈ posQuadrant ∧ IsBasicEquilibrium α β sK δK sR δR p ↔ p = equilPoint α β sK δK sR δR :=
  ⟨fun ⟨hp, heq⟩ ↦ eq_equilPoint_of_isBasicEquilibrium hp hsK hδK hsR hδR hq heq,
    fun h ↦ h ▸ ⟨equilPoint_mem_posQuadrant hsK hδK hsR hδR,
      isBasicEquilibrium_equilPoint hsK hδK hsR hδR hq⟩⟩

/-- On the boundary of the nonnegative quadrant, `(0, 0)` is the unique equilibrium. -/
theorem isBasicEquilibrium_nonneg_not_mem_posQuadrant_iff {α β sK δK sR δR : ℝ} {p : ℝ × ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hδK : 0 < δK) (hδR : 0 < δR)
    (hp₁ : 0 ≤ p.1) (hp₂ : 0 ≤ p.2) (hnot : p ∉ posQuadrant) :
    IsBasicEquilibrium α β sK δK sR δR p ↔ p = 0 := by
  refine ⟨fun heq ↦ ?_,
    fun h ↦ h ▸ (isBasicEquilibrium_def _ _ _ _ _ _ 0).mpr (basicField_zero hα hβ)⟩
  obtain ⟨h1, h2⟩ := isBasicEquilibrium_iff.mp heq
  rcases not_and_or.mp (mt mem_posQuadrant_iff.mpr hnot) with hK | hE
  · have hK0 : p.1 = 0 := le_antisymm (not_lt.mp hK) hp₁
    rw [hK0, cobbDouglasOutput_zero_right hβ, mul_zero, zero_sub, neg_eq_zero, mul_eq_zero] at h2
    exact Prod.ext hK0 (h2.resolve_left hδR.ne')
  · have hE0 : p.2 = 0 := le_antisymm (not_lt.mp hE) hp₂
    rw [hE0, cobbDouglasOutput_zero_left hα, mul_zero, zero_sub, neg_eq_zero, mul_eq_zero] at h1
    exact Prod.ext (h1.resolve_left hδK.ne') hE0

/-! ### 4. Boundary AK model `α + β = 1` (`Econmodel.tex`, lines 271–280) -/

/-- Knife-edge criterion for positive-quadrant equilibria when `α + β = 1`. -/
theorem exists_posQuadrant_basicEquilibrium_of_add_eq_one_iff {α β sK δK sR δR : ℝ}
    (hsK : 0 < sK) (hδK : 0 < δK) (hsR : 0 < sR) (hδR : 0 < δR) (hαβ : α + β = 1) :
    (∃ p ∈ posQuadrant, IsBasicEquilibrium α β sK δK sR δR p) ↔
      (sR / δR) ^ α * (sK / δK) ^ β = 1 := by
  refine ⟨fun ⟨p, hp, heq⟩ ↦ ?_, fun hrel ↦ ⟨(sK / δK, sR / δR),
    mem_posQuadrant_iff.mpr ⟨div_pos hsK hδK, div_pos hsR hδR⟩, ?_⟩⟩
  · obtain ⟨-, -, hY⟩ := rpow_output_eq_of_isBasicEquilibrium hp hsK hδK hsR hδR heq
    rw [show 1 - α - β = 0 by linarith, Real.rpow_zero] at hY; exact hY.symm
  · rw [isBasicEquilibrium_iff, cobbDouglasOutput_def]; dsimp only
    rw [hrel, mul_one, mul_one, mul_div_cancel₀ sK hδK.ne', mul_div_cancel₀ sR hδR.ne',
      sub_self, sub_self]; exact ⟨rfl, rfl⟩

/-- Nonexistence of positive-quadrant equilibria in the AK case `α + β = 1` off the knife-edge
locus `(s_r / δ_r) ^ α * (s_k / δ_k) ^ β = 1`. -/
theorem not_exists_posQuadrant_basicEquilibrium_of_add_eq_one {α β sK δK sR δR : ℝ}
    (hsK : 0 < sK) (hδK : 0 < δK) (hsR : 0 < sR) (hδR : 0 < δR) (hαβ : α + β = 1)
    (hne : (sR / δR) ^ α * (sK / δK) ^ β ≠ 1) :
    ¬ ∃ p ∈ posQuadrant, IsBasicEquilibrium α β sK δK sR δR p :=
  mt (exists_posQuadrant_basicEquilibrium_of_add_eq_one_iff hsK hδK hsR hδR hαβ).mp hne

/-- Balanced-growth exponential ray `t ↦ (r * E₀ * exp (g * t), E₀ * exp (g * t))`. -/
noncomputable def akBalancedRay (r E₀ g t : ℝ) : ℝ × ℝ :=
  (r * E₀ * Real.exp (g * t), E₀ * Real.exp (g * t))
theorem akBalancedRay_def (r E₀ g t : ℝ) :
    akBalancedRay r E₀ g t = (r * E₀ * Real.exp (g * t), E₀ * Real.exp (g * t)) := by rfl
@[simp, grind =] theorem akBalancedRay_fst (r E₀ g t : ℝ) :
    (akBalancedRay r E₀ g t).1 = r * E₀ * Real.exp (g * t) := by rfl
@[simp, grind =] theorem akBalancedRay_snd (r E₀ g t : ℝ) :
    (akBalancedRay r E₀ g t).2 = E₀ * Real.exp (g * t) := by rfl

/-- Perpetual exponential growth along `akBalancedRay` in the AK regime `α + β = 1` when `0 < g`. -/
theorem akBalancedRay_solves_and_grows {α β sK δK sR δR r E₀ g : ℝ}
    (hαβ : α + β = 1) (hr : 0 < r) (hE₀ : 0 < E₀) (hg : 0 < g)
    (hgK : sK * r ^ (β - 1) - δK = g) (hgR : sR * r ^ β - δR = g) :
    (∀ t : ℝ, akBalancedRay r E₀ g t ∈ posQuadrant) ∧
      (∀ t : ℝ, HasDerivAt (akBalancedRay r E₀ g)
        (basicField α β sK δK sR δR (akBalancedRay r E₀ g t)) t) ∧
      (∀ t : ℝ, cobbDouglasOutput α β (akBalancedRay r E₀ g t).2 (akBalancedRay r E₀ g t).1 =
        cobbDouglasOutput α β E₀ (r * E₀) * Real.exp (g * t)) ∧
      Tendsto (fun t ↦ cobbDouglasOutput α β (akBalancedRay r E₀ g t).2
        (akBalancedRay r E₀ g t).1) atTop atTop := by
  have hY_scale : ∀ t : ℝ,
      cobbDouglasOutput α β (akBalancedRay r E₀ g t).2 (akBalancedRay r E₀ g t).1 =
        cobbDouglasOutput α β E₀ (r * E₀) * Real.exp (g * t) := fun t ↦ by
    rw [akBalancedRay_fst, akBalancedRay_snd,
      show r * E₀ * Real.exp (g * t) = Real.exp (g * t) * (r * E₀) by ring,
      show E₀ * Real.exp (g * t) = Real.exp (g * t) * E₀ by ring,
      cobbDouglasOutput_smul_of_pos (Real.exp_pos (g * t)) hE₀.le (mul_pos hr hE₀).le,
      hαβ, Real.rpow_one, mul_comm]
  refine ⟨fun t ↦ mem_posQuadrant_iff.mpr
    ⟨mul_pos (mul_pos hr hE₀) (Real.exp_pos _), mul_pos hE₀ (Real.exp_pos _)⟩,
    fun t ↦ ?_, hY_scale, ?_⟩
  · have hexp : HasDerivAt (fun s ↦ Real.exp (g * s)) (Real.exp (g * t) * g) t := by
      simpa only [mul_one] using ((hasDerivAt_id' t).const_mul g).exp
    have hY : cobbDouglasOutput α β (akBalancedRay r E₀ g t).2 (akBalancedRay r E₀ g t).1 =
        r ^ β * E₀ * Real.exp (g * t) := by
      rw [hY_scale t, cobbDouglasOutput_def, Real.mul_rpow hr.le hE₀.le,
        show E₀ ^ α * (r ^ β * E₀ ^ β) = r ^ β * (E₀ ^ α * E₀ ^ β) by ring,
        ← Real.rpow_add hE₀, hαβ, Real.rpow_one]
    have hr_pow : r ^ (β - 1) * r = r ^ β := by rw [← Real.rpow_add_one hr.ne', sub_add_cancel]
    have heq1 : r * E₀ * (Real.exp (g * t) * g) =
        (basicField α β sK δK sR δR (akBalancedRay r E₀ g t)).1 := by
      rw [basicField_fst, hY, akBalancedRay_fst]
      linear_combination -r * E₀ * Real.exp (g * t) * hgK + sK * E₀ * Real.exp (g * t) * hr_pow
    have heq2 : E₀ * (Real.exp (g * t) * g) =
        (basicField α β sK δK sR δR (akBalancedRay r E₀ g t)).2 := by
      rw [basicField_snd, hY, akBalancedRay_snd]; linear_combination -E₀ * Real.exp (g * t) * hgR
    exact (heq1 ▸ hexp.const_mul (r * E₀)).prodMk (heq2 ▸ hexp.const_mul E₀)
  · simp only [hY_scale]
    exact Filter.Tendsto.const_mul_atTop (cobbDouglasOutput_pos hE₀ (mul_pos hr hE₀))
      (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hg))

/-- Explicit AK balanced-growth ray along the equal-decay line `K / E = s_k / s_r` when
`δ_k = δ_r < s_k ^ β * s_r ^ α`. -/
theorem akEqualDecayRay_solves_and_grows {α β sK δK sR δR E₀ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β = 1) (hsK : 0 < sK) (hsR : 0 < sR) (hδ : δK = δR)
    (hE₀ : 0 < E₀) (hg : δK < sK ^ β * sR ^ α) :
    let r := sK / sR; let g := sK ^ β * sR ^ α - δK
    (∀ t : ℝ, akBalancedRay r E₀ g t ∈ posQuadrant) ∧
      (∀ t : ℝ, HasDerivAt (akBalancedRay r E₀ g)
        (basicField α β sK δK sR δR (akBalancedRay r E₀ g t)) t) ∧
      (∀ t : ℝ, cobbDouglasOutput α β (akBalancedRay r E₀ g t).2 (akBalancedRay r E₀ g t).1 =
        cobbDouglasOutput α β E₀ (r * E₀) * Real.exp (g * t)) ∧
      Tendsto (fun t ↦ cobbDouglasOutput α β (akBalancedRay r E₀ g t).2
        (akBalancedRay r E₀ g t).1) atTop atTop := by
  refine akBalancedRay_solves_and_grows hαβ (div_pos hsK hsR) hE₀ (sub_pos.mpr hg) ?_ ?_
  · rw [show β - 1 = -α by linarith, div_eq_mul_inv, Real.mul_rpow hsK.le (inv_pos.mpr hsR).le,
      Real.inv_rpow hsR.le, ← Real.rpow_neg hsR.le, neg_neg, ← mul_assoc,
      ← Real.rpow_one_add' hsK.le (by linarith : 1 + -α ≠ 0), show 1 + -α = β by linarith]
  · rw [← hδ, Real.div_rpow hsK.le hsR.le, show sR * (sK ^ β / sR ^ β) = sK ^ β * (sR * sR ^ (-β))
      by rw [Real.rpow_neg hsR.le]; ring, ← Real.rpow_one_add' hsR.le (by linarith : 1 + -β ≠ 0),
      show 1 + -β = α by linarith]

/-! ### 5. Smoothness, Fréchet linearization, and divergence -/

/-- Pointwise smoothness (`ContDiffAt ℝ (⊤ : ℕ∞)`) of `basicField` at `p ∈ posQuadrant`. -/
theorem contDiffAt_basicField (α β sK δK sR δR : ℝ) {p : ℝ × ℝ} (hp : p ∈ posQuadrant) :
    ContDiffAt ℝ (⊤ : ℕ∞) (basicField α β sK δK sR δR) p := by
  obtain ⟨hK, hE⟩ := mem_posQuadrant_iff.mp hp
  rw [basicField_def]; simp only [cobbDouglasOutput_def]
  have hY : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ ↦ q.2 ^ α * q.1 ^ β) p :=
    ((Real.contDiffAt_rpow_const_of_ne hE.ne').comp p contDiffAt_snd).mul
      ((Real.contDiffAt_rpow_const_of_ne hK.ne').comp p contDiffAt_fst)
  exact ((contDiffAt_const.mul hY).sub (contDiffAt_const.mul contDiffAt_fst)).prodMk
    ((contDiffAt_const.mul hY).sub (contDiffAt_const.mul contDiffAt_snd))

/-- Smoothness (`ContDiffOn ℝ (⊤ : ℕ∞)`) of `basicField` on `posQuadrant`. -/
theorem contDiffOn_basicField (α β sK δK sR δR : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (basicField α β sK δK sR δR) posQuadrant :=
  fun _ hp ↦ (contDiffAt_basicField α β sK δK sR δR hp).contDiffWithinAt

private lemma hasFDerivAt_cobbDouglasOutput_prod (α β : ℝ) {p : ℝ × ℝ} (hp : p ∈ posQuadrant) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ cobbDouglasOutput α β q.2 q.1)
      ((p.2 ^ α) • ((β * p.1 ^ (β - 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
        (p.1 ^ β) • ((α * p.2 ^ (α - 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
  obtain ⟨hK, hE⟩ := mem_posQuadrant_iff.mp hp
  have hdE := (Real.hasDerivAt_rpow_const (p := α) (Or.inl hE.ne')).comp_hasFDerivAt p
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have hdK := (Real.hasDerivAt_rpow_const (p := β) (Or.inl hK.ne')).comp_hasFDerivAt p
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  rw [show (fun q : ℝ × ℝ ↦ cobbDouglasOutput α β q.2 q.1) =
    ((fun q : ℝ × ℝ ↦ q.2 ^ α) * (fun q : ℝ × ℝ ↦ q.1 ^ β)) by ext; exact cobbDouglasOutput_def ..]
  exact hdE.mul hdK

private lemma equil_partial_identities {α β sK δK sR δR : ℝ}
    (hsK : 0 < sK) (hδK : 0 < δK) (hsR : 0 < sR) (hδR : 0 < δR) (hq : 1 - α - β ≠ 0) :
    equilEducation α β sK δK sR δR ^ α * (β * equilCapital α β sK δK sR δR ^ (β - 1)) =
        β * (δK / sK) ∧
      equilCapital α β sK δK sR δR ^ β * (α * equilEducation α β sK δK sR δR ^ (α - 1)) =
        α * (δR / sR) := by
  have hK_eq := equilCapital_eq_mul_equilOutput hsK hδK hsR hδR hq
  have hE_eq := equilEducation_eq_mul_equilOutput hsK hδK hsR hδR hq
  have hY_def : equilEducation α β sK δK sR δR ^ α * equilCapital α β sK δK sR δR ^ β =
      equilOutput α β sK δK sR δR := by rw [equilOutput_def, cobbDouglasOutput_def]
  set K₀ := equilCapital α β sK δK sR δR; set E₀ := equilEducation α β sK δK sR δR
  have hK₀ : 0 < K₀ := equilCapital_pos hsK hδK hsR hδR
  have hE₀ : 0 < E₀ := equilEducation_pos hsK hδK hsR hδR
  refine ⟨mul_right_cancel₀ hK₀.ne' ?_, mul_right_cancel₀ hE₀.ne' ?_⟩
  · calc E₀ ^ α * (β * K₀ ^ (β - 1)) * K₀ = β * (E₀ ^ α * (K₀ ^ (β - 1) * K₀)) := by ring
      _ = β * equilOutput α β sK δK sR δR := by
          rw [← Real.rpow_add_one hK₀.ne', sub_add_cancel, hY_def]
      _ = β * (δK / sK) * K₀ := by rw [hK_eq]; field_simp
  · calc K₀ ^ β * (α * E₀ ^ (α - 1)) * E₀ = α * ((E₀ ^ (α - 1) * E₀) * K₀ ^ β) := by ring
      _ = α * equilOutput α β sK δK sR δR := by
          rw [← Real.rpow_add_one hE₀.ne', sub_add_cancel, hY_def]
      _ = α * (δR / sR) * E₀ := by rw [hE_eq]; field_simp

/-- Fréchet derivative of `basicField` at `equilPoint` via `basicJacobianMatrix`. -/
theorem hasFDerivAt_basicField_equilPoint {α β sK δK sR δR : ℝ}
    (hsK : 0 < sK) (hδK : 0 < δK) (hsR : 0 < sR) (hδR : 0 < δR) (hq : 1 - α - β ≠ 0) :
    HasFDerivAt (basicField α β sK δK sR δR)
      (ODE.prodMatrixCLM (basicJacobianMatrix α β sK δK sR δR))
      (equilPoint α β sK δK sR δR) := by
  have hdY := hasFDerivAt_cobbDouglasOutput_prod α β
    (equilPoint_mem_posQuadrant (α := α) (β := β) hsK hδK hsR hδR)
  obtain ⟨hYK, hYE⟩ := equil_partial_identities hsK hδK hsR hδR hq
  have hfst : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ)
      (equilPoint α β sK δK sR δR) := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have hsnd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ)
      (equilPoint α β sK δK sR δR) := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  rw [basicField_def]
  refine (((hdY.const_mul sK).sub (hfst.const_mul δK)).prodMk
    ((hdY.const_mul sR).sub (hsnd.const_mul δR))).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ Prod.ext ?_ ?_ <;>
    simp only [ContinuousLinearMap.prod_apply, sub_apply, smul_apply, add_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ODE.prodMatrixCLM_apply,
      equilPoint_fst, equilPoint_snd, basicJacobianMatrix_apply_zero_zero,
      basicJacobianMatrix_apply_zero_one, basicJacobianMatrix_apply_one_zero,
      basicJacobianMatrix_apply_one_one, smul_eq_mul] <;>
    (rw [← mul_assoc (equilEducation .. ^ α), ← mul_assoc (equilCapital .. ^ β), hYK, hYE]
     field_simp; ring)

/-- Closed-form trace `(β - 1) * δ_k + (α - 1) * δ_r` of `basicJacobianMatrix`. -/
theorem trace_basicJacobianMatrix (α β sK δK sR δR : ℝ) :
    (basicJacobianMatrix α β sK δK sR δR).trace = (β - 1) * δK + (α - 1) * δR := by
  rw [Matrix.trace_fin_two, basicJacobianMatrix_apply_zero_zero, basicJacobianMatrix_apply_one_one]

/-- Strict negativity of the trace of `basicJacobianMatrix` when `α < 1`, `β < 1`, and
`δ_k, δ_r > 0`. -/
theorem trace_basicJacobianMatrix_neg {α β sK δK sR δR : ℝ}
    (hα : α < 1) (hβ : β < 1) (hδK : 0 < δK) (hδR : 0 < δR) :
    (basicJacobianMatrix α β sK δK sR δR).trace < 0 := by
  rw [trace_basicJacobianMatrix]
  exact add_neg (mul_neg_of_neg_of_pos (sub_neg.mpr hβ) hδK)
    (mul_neg_of_neg_of_pos (sub_neg.mpr hα) hδR)

/-- Planar divergence of `basicField` at `equilPoint` equals the trace of `basicJacobianMatrix`. -/
theorem planarDivergence_basicField_equilPoint {α β sK δK sR δR : ℝ}
    (hsK : 0 < sK) (hδK : 0 < δK) (hsR : 0 < sR) (hδR : 0 < δR) (hq : 1 - α - β ≠ 0) :
    ODE.planarDivergence (fun K E ↦ (basicField α β sK δK sR δR (K, E)).1)
      (fun K E ↦ (basicField α β sK δK sR δR (K, E)).2)
      (equilCapital α β sK δK sR δR) (equilEducation α β sK δK sR δR) =
      (basicJacobianMatrix α β sK δK sR δR).trace := by
  obtain ⟨hYK, hYE⟩ := equil_partial_identities hsK hδK hsR hδR hq
  set K₀ := equilCapital α β sK δK sR δR; set E₀ := equilEducation α β sK δK sR δR
  have hd1 : HasDerivAt (fun K ↦ (basicField α β sK δK sR δR (K, E₀)).1) ((β - 1) * δK) K₀ := by
    simp only [basicField_fst]
    refine (((hasDerivAt_cobbDouglasOutput_capital (equilCapital_pos hsK hδK hsR hδR)).const_mul
      sK).sub ((hasDerivAt_id' K₀).const_mul δK)).congr_deriv ?_
    rw [show β * E₀ ^ α * K₀ ^ (β - 1) = E₀ ^ α * (β * K₀ ^ (β - 1)) by ring, hYK]; field_simp
  have hd2 : HasDerivAt (fun E ↦ (basicField α β sK δK sR δR (K₀, E)).2) ((α - 1) * δR) E₀ := by
    simp only [basicField_snd]
    refine (((hasDerivAt_cobbDouglasOutput_education (equilEducation_pos hsK hδK hsR hδR)).const_mul
      sR).sub ((hasDerivAt_id' E₀).const_mul δR)).congr_deriv ?_
    rw [show α * E₀ ^ (α - 1) * K₀ ^ β = K₀ ^ β * (α * E₀ ^ (α - 1)) by ring, hYE]; field_simp
  rw [ODE.planarDivergence_eq_add hd1 hd2, trace_basicJacobianMatrix]

/-- Closed-form determinant `(1 - α - β) * δ_r * δ_k` of `basicJacobianMatrix` when
`s_k ≠ 0` and `s_r ≠ 0`. -/
theorem det_basicJacobianMatrix {α β sK δK sR δR : ℝ} (hsK : sK ≠ 0) (hsR : sR ≠ 0) :
    (basicJacobianMatrix α β sK δK sR δR).det = (1 - α - β) * δR * δK := by
  rw [Matrix.det_fin_two, basicJacobianMatrix_apply_zero_zero, basicJacobianMatrix_apply_zero_one,
    basicJacobianMatrix_apply_one_zero, basicJacobianMatrix_apply_one_one]; field_simp; ring

/-! ### 6. Eigenvalue dichotomy, nonlinear stability, and global convergence (lines 298–315) -/

/-- Sum-of-squares identity for the characteristic discriminant `trace² - 4 * det` of
`basicJacobianMatrix`. -/
theorem discriminant_basicJacobianMatrix_eq {α β sK δK sR δR : ℝ} (hsK : sK ≠ 0) (hsR : sR ≠ 0) :
    (basicJacobianMatrix α β sK δK sR δR).trace ^ 2 -
        4 * (basicJacobianMatrix α β sK δK sR δR).det =
      ((β - 1) * δK - (α - 1) * δR) ^ 2 + 4 * α * β * δK * δR := by
  rw [trace_basicJacobianMatrix, det_basicJacobianMatrix hsK hsR]; ring

/-- Strict positivity of the characteristic discriminant of `basicJacobianMatrix` for positive
elasticities and decay rates. -/
theorem discriminant_basicJacobianMatrix_pos {α β sK δK sR δR : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hδK : 0 < δK) (hδR : 0 < δR) (hsK : sK ≠ 0) (hsR : sR ≠ 0) :
    0 < (basicJacobianMatrix α β sK δK sR δR).trace ^ 2 -
      4 * (basicJacobianMatrix α β sK δK sR δR).det := by
  rw [discriminant_basicJacobianMatrix_eq hsK hsR]
  have hpos : 0 < 4 * α * β * δK * δR := by positivity
  nlinarith [sq_nonneg ((β - 1) * δK - (α - 1) * δR)]

/-- Negative determinant of `basicJacobianMatrix` in the increasing-returns regime `1 < α + β`. -/
theorem det_basicJacobianMatrix_neg_of_one_lt_add {α β sK δK sR δR : ℝ}
    (hαβ : 1 < α + β) (hδK : 0 < δK) (hδR : 0 < δR) (hsK : sK ≠ 0) (hsR : sR ≠ 0) :
    (basicJacobianMatrix α β sK δK sR δR).det < 0 := by
  rw [det_basicJacobianMatrix hsK hsR]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hδR) hδK

/-- Saddle-point characteristic roots (one strictly positive real root and one strictly negative
real root) of `basicJacobianMatrix` when `1 < α + β`. -/
theorem exists_pos_and_neg_charpoly_roots_of_one_lt_add {α β sK δK sR δR : ℝ}
    (hαβ : 1 < α + β) (hδK : 0 < δK) (hδR : 0 < δR) (hsK : sK ≠ 0) (hsR : sR ≠ 0) :
    let M := basicJacobianMatrix α β sK δK sR δR
    (∃ r_pos : ℝ, 0 < r_pos ∧ (M.map Complex.ofReal).charpoly.eval (r_pos : ℂ) = 0) ∧
      (∃ r_neg : ℝ, r_neg < 0 ∧ (M.map Complex.ofReal).charpoly.eval (r_neg : ℂ) = 0) := by
  intro M
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 < 0 :=
    Matrix.det_fin_two M ▸ det_basicJacobianMatrix_neg_of_one_lt_add hαβ hδK hδR hsK hsR
  obtain ⟨r_pos, hr_pos, hroot_pos⟩ := ODE.exists_pos_of_isPlanarCharRoot_of_det_neg hdet
  obtain ⟨r_neg, hr_neg, hroot_neg⟩ := ODE.exists_neg_of_isPlanarCharRoot_of_det_neg hdet
  exact ⟨⟨r_pos, hr_pos, (ODE.isPlanarCharRoot_iff_charpoly M (r_pos : ℂ)).mpr hroot_pos⟩,
    ⟨r_neg, hr_neg, (ODE.isPlanarCharRoot_iff_charpoly M (r_neg : ℂ)).mpr hroot_neg⟩⟩

/-- Failure of Hurwitz stability for `basicJacobianMatrix` when `1 < α + β`. -/
theorem not_isHurwitzStable_basicJacobianMatrix_of_one_lt_add {α β sK δK sR δR : ℝ}
    (hαβ : 1 < α + β) (hδK : 0 < δK) (hδR : 0 < δR) (hsK : sK ≠ 0) (hsR : sR ≠ 0) :
    ¬ (basicJacobianMatrix α β sK δK sR δR).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_fin_two_iff]; rintro ⟨-, hdet⟩
  linarith [det_basicJacobianMatrix_neg_of_one_lt_add hαβ hδK hδR hsK hsR]

/-- Nonlinear Lyapunov instability of `equilPoint` for `basicField` when `1 < α + β`. -/
theorem not_isLyapunovStable_basicField_equilPoint_of_one_lt_add {α β sK δK sR δR : ℝ}
    (hαβ : 1 < α + β) (hsK : 0 < sK) (hδK : 0 < δK) (hsR : 0 < sR) (hδR : 0 < δR) :
    ¬ ODE.IsLyapunovStable (basicField α β sK δK sR δR) (equilPoint α β sK δK sR δR) := by
  have hq : 1 - α - β ≠ 0 := by linarith
  exact ODE.not_isLyapunovStable_of_contDiffAt_det_neg
    ((isBasicEquilibrium_def ..).mp (isBasicEquilibrium_equilPoint hsK hδK hsR hδR hq))
    ((contDiffAt_basicField α β sK δK sR δR (equilPoint_mem_posQuadrant hsK hδK hsR hδR)).of_le
      (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)))
    (hasFDerivAt_basicField_equilPoint hsK hδK hsR hδR hq)
    (det_basicJacobianMatrix_neg_of_one_lt_add hαβ hδK hδR hsK.ne' hsR.ne')

/-- Positive determinant of `basicJacobianMatrix` in the diminishing-returns regime `α + β < 1`. -/
theorem det_basicJacobianMatrix_pos_of_add_lt_one {α β sK δK sR δR : ℝ}
    (hαβ : α + β < 1) (hδK : 0 < δK) (hδR : 0 < δR) (hsK : sK ≠ 0) (hsR : sR ≠ 0) :
    0 < (basicJacobianMatrix α β sK δK sR δR).det := by
  rw [det_basicJacobianMatrix hsK hsR]; exact mul_pos (mul_pos (by linarith) hδR) hδK

/-- Hurwitz stability of `basicJacobianMatrix` when `0 < α`, `0 < β`, and `α + β < 1`. -/
theorem isHurwitzStable_basicJacobianMatrix {α β sK δK sR δR : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1)
    (hδK : 0 < δK) (hδR : 0 < δR) (hsK : sK ≠ 0) (hsR : sR ≠ 0) :
    (basicJacobianMatrix α β sK δK sR δR).IsHurwitzStable :=
  (Matrix.isHurwitzStable_fin_two_iff _).mpr
    ⟨trace_basicJacobianMatrix_neg (by linarith) (by linarith) hδK hδR,
      det_basicJacobianMatrix_pos_of_add_lt_one hαβ hδK hδR hsK hsR⟩

/-- Stable-node eigenvalue classification: two distinct strictly negative real roots. -/
theorem charpoly_basicJacobianMatrix_stableNode {α β sK δK sR δR : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1)
    (hδK : 0 < δK) (hδR : 0 < δR) (hsK : sK ≠ 0) (hsR : sR ≠ 0) :
    let M := basicJacobianMatrix α β sK δK sR δR
    let s : ℝ := Real.sqrt (M.trace ^ 2 - 4 * M.det)
    let r₁ : ℝ := (M.trace + s) / 2; let r₂ : ℝ := (M.trace - s) / 2
    r₂ < r₁ ∧ r₁ < 0 ∧ r₂ < 0 ∧
      ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔ μ = (r₁ : ℂ) ∨ μ = (r₂ : ℂ) :=
  ODE.charpoly_finTwo_stableNode
    (trace_basicJacobianMatrix_neg (by linarith) (by linarith) hδK hδR)
    (det_basicJacobianMatrix_pos_of_add_lt_one hαβ hδK hδR hsK hsR)
    (by linarith [discriminant_basicJacobianMatrix_pos hα hβ hδK hδR hsK hsR])

/-- Nonlinear local asymptotic stability of `equilPoint` when `0 < α`, `0 < β`, and `α + β < 1`. -/
theorem isLocallyAsymptoticallyStable_basicField_equilPoint {α β sK δK sR δR : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1)
    (hsK : 0 < sK) (hδK : 0 < δK) (hsR : 0 < sR) (hδR : 0 < δR) :
    ODE.IsLocallyAsymptoticallyStable (basicField α β sK δK sR δR)
      (equilPoint α β sK δK sR δR) := by
  have hq : 1 - α - β ≠ 0 := by linarith
  exact ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz
    ((isBasicEquilibrium_def ..).mp (isBasicEquilibrium_equilPoint hsK hδK hsR hδR hq))
    (hasFDerivAt_basicField_equilPoint hsK hδK hsR hδR hq)
    (trace_basicJacobianMatrix_neg (by linarith) (by linarith) hδK hδR)
    (det_basicJacobianMatrix_pos_of_add_lt_one hαβ hδK hδR hsK.ne' hsR.ne')

private def prodFinTwoEquiv : (ℝ × ℝ) ≃L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearEquiv.equivOfInverse
    (ContinuousLinearMap.pi fun i : Fin 2 ↦
      if i = 0 then ContinuousLinearMap.fst ℝ ℝ ℝ else ContinuousLinearMap.snd ℝ ℝ ℝ)
    ((ContinuousLinearMap.proj (0 : Fin 2)).prod (ContinuousLinearMap.proj (1 : Fin 2)))
    (fun ⟨_, _⟩ ↦ rfl) (fun y ↦ by ext i; fin_cases i <;> rfl)

private lemma isHurwitzStable_prodMatrixCLM_iff (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (ODE.prodMatrixCLM M).IsHurwitzStable ↔ M.IsHurwitzStable := by
  have hconj : LinearMap.toContinuousLinearMap M.mulVecLin =
      (prodFinTwoEquiv : (ℝ × ℝ) →L[ℝ] (Fin 2 → ℝ)).comp
        ((ODE.prodMatrixCLM M).comp (prodFinTwoEquiv.symm : (Fin 2 → ℝ) →L[ℝ] (ℝ × ℝ))) := by
    ext v i; fin_cases i <;>
      simp [prodFinTwoEquiv, ODE.prodMatrixCLM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [← Matrix.isHurwitzStable_toContinuousLinearMap_mulVecLin_iff, hconj,
    ContinuousLinearMap.isHurwitzStable_conj_iff prodFinTwoEquiv (ODE.prodMatrixCLM M)]

/-- Local quantitative exponential decay near `equilPoint` when `0 < α, β` and `α + β < 1`. -/
theorem exists_ball_localExpDecay_basicField_equilPoint {α β sK δK sR δR r : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1)
    (hsK : 0 < sK) (hδK : 0 < δK) (hsR : 0 < sR) (hδR : 0 < δR) (hr : 0 < r) :
    ∃ δ ∈ Ioo (0 : ℝ) r, ∃ C ≥ (1 : ℝ), ∃ μ > (0 : ℝ),
      ∀ γ : ℝ → ℝ × ℝ, ContinuousOn γ (Ici 0) →
        (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt γ (basicField α β sK δK sR δR (γ t)) (Ici 0) t) →
        ‖γ 0 - equilPoint α β sK δK sR δR‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖γ t - equilPoint α β sK δK sR δR‖ < r ∧
          ‖γ t - equilPoint α β sK δK sR δR‖ ≤
            C * Real.exp (-μ * t) * ‖γ 0 - equilPoint α β sK δK sR δR‖ := by
  have hq : 1 - α - β ≠ 0 := by linarith
  exact ODE.exists_ball_localExpDecay_of_hasFDerivAt_isHurwitzStable hr
    ((isBasicEquilibrium_def ..).mp (isBasicEquilibrium_equilPoint hsK hδK hsR hδR hq))
    (hasFDerivAt_basicField_equilPoint hsK hδK hsR hδR hq)
    ((isHurwitzStable_prodMatrixCLM_iff _).mpr
      (isHurwitzStable_basicJacobianMatrix hα hβ hαβ hδK hδR hsK.ne' hsR.ne'))

/-! #### Coupled Bernoulli barriers and global forward convergence on `posQuadrant` -/

private lemma not_deriv_neg_of_neg_before {T tstar : ℝ} {f f' : ℝ → ℝ}
    (htstar : tstar ∈ Ioo 0 T) (hdf : HasDerivWithinAt f (f' tstar) (Ico 0 T) tstar)
    (h0 : f tstar = 0) (hneg : ∀ s ∈ Ico 0 tstar, f s < 0) (hdec : f' tstar < 0) : False := by
  have hslope : Tendsto (slope f tstar) (𝓝[<] tstar) (𝓝 (f' tstar)) :=
    (hasDerivAt_iff_tendsto_slope.mp (hdf.hasDerivAt (Ico_mem_nhds htstar.1 htstar.2))).mono_left
      (nhdsWithin_mono tstar fun _ (hr : _ < tstar) ↦ ne_of_lt hr)
  obtain ⟨s, hs_lt, hs_Ioo⟩ :=
    ((hslope.eventually (Iio_mem_nhds hdec)).and (Ioo_mem_nhdsLT htstar.1)).exists
  have hge : 0 ≤ slope f tstar s := slope_def_field f tstar s ▸
    div_nonneg_of_nonpos (by linarith [hneg s ⟨hs_Ioo.1.le, hs_Ioo.2⟩]) (sub_nonpos.mpr hs_Ioo.2.le)
  linarith

private lemma coupled_neg_of_deriv_neg_at_zero {T : ℝ} {f₁ f₂ f₁' f₂' : ℝ → ℝ}
    (hd₁ : ∀ s ∈ Ico 0 T, HasDerivWithinAt f₁ (f₁' s) (Ico 0 T) s)
    (hd₂ : ∀ s ∈ Ico 0 T, HasDerivWithinAt f₂ (f₂' s) (Ico 0 T) s)
    (h0₁ : f₁ 0 < 0) (h0₂ : f₂ 0 < 0)
    (hdec₁ : ∀ s ∈ Ioo 0 T, f₁ s = 0 → f₂ s ≤ 0 → f₁' s < 0)
    (hdec₂ : ∀ s ∈ Ioo 0 T, f₂ s = 0 → f₁ s ≤ 0 → f₂' s < 0) :
    ∀ t ∈ Ico 0 T, f₁ t < 0 ∧ f₂ t < 0 := fun t ht ↦ by
  by_contra hnot; let m : ℝ → ℝ := fun s ↦ f₁ s ⊔ f₂ s
  have hsub : Icc 0 t ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hc₁ : ContinuousOn f₁ (Icc 0 t) := fun s hs ↦ (hd₁ s (hsub hs)).continuousWithinAt.mono hsub
  have hc₂ : ContinuousOn f₂ (Icc 0 t) := fun s hs ↦ (hd₂ s (hsub hs)).continuousWithinAt.mono hsub
  have hcm : ContinuousOn m (Icc 0 t) := hc₁.sup hc₂
  have hmt : 0 ≤ m t := (not_and_or.mp hnot).elim
    (fun h ↦ (not_lt.mp h).trans (le_max_left _ _)) (fun h ↦ (not_lt.mp h).trans (le_max_right _ _))
  let tstar : ℝ := sInf {s ∈ Icc 0 t | 0 ≤ m s}
  have hmem : tstar ∈ {s ∈ Icc 0 t | 0 ≤ m s} :=
    (hcm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csInf_mem
      ⟨t, ⟨ht.1, le_rfl⟩, hmt⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
  have ht_pos : 0 < tstar :=
    lt_of_le_of_ne hmem.1.1 fun h ↦ by linarith [max_lt h0₁ h0₂, show 0 ≤ m 0 from h ▸ hmem.2]
  have ht_Ioo : tstar ∈ Ioo 0 T := ⟨ht_pos, hmem.1.2.trans_lt ht.2⟩
  have hneg : ∀ s ∈ Ico 0 tstar, f₁ s < 0 ∧ f₂ s < 0 := fun s hs ↦ by
    have hlt : m s < 0 := not_le.mp fun hge ↦
      (not_le_of_gt hs.2) (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, hge⟩)
    exact ⟨(le_max_left _ _).trans_lt hlt, (le_max_right _ _).trans_lt hlt⟩
  have htend : Tendsto m (𝓝[<] tstar) (𝓝 (m tstar)) := (hcm tstar hmem.1).mono_left
    (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT ht_pos) fun s hs ↦
      ⟨hs.1.le, hs.2.le.trans hmem.1.2⟩))
  have hm_eq : m tstar = 0 := le_antisymm (le_of_tendsto htend
    (mem_of_superset (Ioo_mem_nhdsLT ht_pos) fun s hs ↦
      (max_lt (hneg s ⟨hs.1.le, hs.2⟩).1 (hneg s ⟨hs.1.le, hs.2⟩).2).le)) hmem.2
  rcases max_choice (f₁ tstar) (f₂ tstar) with hc | hc
  · exact not_deriv_neg_of_neg_before ht_Ioo (hd₁ tstar ⟨ht_pos.le, ht_Ioo.2⟩) (hc.symm.trans hm_eq)
      (fun s hs ↦ (hneg s hs).1)
      (hdec₁ tstar ht_Ioo (hc.symm.trans hm_eq) ((le_max_right _ _).trans hm_eq.le))
  · exact not_deriv_neg_of_neg_before ht_Ioo (hd₂ tstar ⟨ht_pos.le, ht_Ioo.2⟩) (hc.symm.trans hm_eq)
      (fun s hs ↦ (hneg s hs).2)
      (hdec₂ tstar ht_Ioo (hc.symm.trans hm_eq) ((le_max_left _ _).trans hm_eq.le))

private noncomputable def affExp (r a t : ℝ) : ℝ := 1 + a * Real.exp (-r * t)
private lemma hasDerivAt_affExp (r a t : ℝ) :
    HasDerivAt (affExp r a) (r * (1 - affExp r a t)) t := by
  have hexp : HasDerivAt (fun s ↦ Real.exp (-r * s)) (Real.exp (-r * t) * (-r)) t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (-r)).exp
  exact ((hexp.const_mul a).const_add 1).congr_deriv (by dsimp [affExp]; ring)

private lemma hasDerivWithinAt_qpow_ratio {S : Set ℝ} {g : ℝ → ℝ} {C₀ Y₀ sC δ p₁ p₂ q v s : ℝ}
    (hC₀ : 0 < C₀) (hus : 0 < g s / C₀) (hvs : 0 ≤ v) (hpq : q - 1 + p₂ = -p₁)
    (heq : sC * Y₀ - δ * C₀ = 0)
    (hdg : HasDerivWithinAt g (sC * (v ^ p₁ * (g s / C₀) ^ p₂ * Y₀) - δ * g s) S s) :
    HasDerivWithinAt (fun t ↦ (g t / C₀) ^ q)
      (q * δ * ((v / (g s / C₀)) ^ p₁ - (g s / C₀) ^ q)) S s := by
  have hdu : HasDerivWithinAt (fun t ↦ g t / C₀) (δ * (v ^ p₁ * (g s / C₀) ^ p₂ - g s / C₀)) S s :=
    (by rw [div_eq_iff hC₀.ne']
        linear_combination v ^ p₁ * (g s / C₀) ^ p₂ * heq + δ * div_mul_cancel₀ (g s) hC₀.ne' :
      (sC * (v ^ p₁ * (g s / C₀) ^ p₂ * Y₀) - δ * g s) / C₀ =
        δ * (v ^ p₁ * (g s / C₀) ^ p₂ - g s / C₀)) ▸ hdg.div_const C₀
  refine ((Real.hasDerivAt_rpow_const (Or.inl hus.ne')).comp_hasDerivWithinAt s hdu).congr_deriv ?_
  have hpow : (g s / C₀) ^ (q - 1) * (v ^ p₁ * (g s / C₀) ^ p₂ - g s / C₀) =
      (v / (g s / C₀)) ^ p₁ - (g s / C₀) ^ q := by
    rw [mul_sub, ← Real.rpow_add_one hus.ne', sub_add_cancel, Real.div_rpow hvs hus.le,
      div_eq_mul_inv (v ^ p₁), ← Real.rpow_neg hus.le, mul_left_comm ((g s / C₀) ^ (q - 1)),
      ← Real.rpow_add hus, hpq]
  linear_combination q * δ * hpow

private lemma qpow_deriv_basicField {α β sK δK sR δR T : ℝ} {γ : ℝ → ℝ × ℝ}
    (hq : 0 < 1 - α - β) (hsK : 0 < sK) (hδK : 0 < δK) (hsR : 0 < sR) (hδR : 0 < δR)
    (hγ : ∀ s ∈ Ico 0 T, γ s ∈ posQuadrant ∧
      HasDerivWithinAt γ (basicField α β sK δK sR δR (γ s)) (Ico 0 T) s) :
    let K₀ := equilCapital α β sK δK sR δR; let E₀ := equilEducation α β sK δK sR δR
    let q := 1 - α - β; let u := fun s ↦ (γ s).1 / K₀; let v := fun s ↦ (γ s).2 / E₀
    ∀ s ∈ Ico 0 T, 0 < u s ∧ 0 < v s ∧
      HasDerivWithinAt (fun t ↦ u t ^ q) (q * δK * ((v s / u s) ^ α - u s ^ q)) (Ico 0 T) s ∧
      HasDerivWithinAt (fun t ↦ v t ^ q) (q * δR * ((u s / v s) ^ β - v s ^ q)) (Ico 0 T) s := by
  intro K₀ E₀ q u v s hs
  have hK₀ : 0 < K₀ := equilCapital_pos hsK hδK hsR hδR
  have hE₀ : 0 < E₀ := equilEducation_pos hsK hδK hsR hδR
  obtain ⟨hpos, hds⟩ := hγ s hs; obtain ⟨hKs, hEs⟩ := mem_posQuadrant_iff.mp hpos
  have hus : 0 < u s := div_pos hKs hK₀; have hvs : 0 < v s := div_pos hEs hE₀
  have hY : cobbDouglasOutput α β (γ s).2 (γ s).1 =
      v s ^ α * u s ^ β * equilOutput α β sK δK sR δR := by
    rw [cobbDouglasOutput_def, equilOutput_def, cobbDouglasOutput_def,
      ← div_mul_cancel₀ (γ s).1 hK₀.ne', ← div_mul_cancel₀ (γ s).2 hE₀.ne',
      Real.mul_rpow hvs.le hE₀.le, Real.mul_rpow hus.le hK₀.le]; ring
  obtain ⟨heqK, heqE⟩ := isBasicEquilibrium_iff.mp
    (isBasicEquilibrium_equilPoint hsK hδK hsR hδR hq.ne')
  rw [equilPoint_fst, equilPoint_snd, ← equilOutput_def] at heqK heqE
  have hd1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s hds
  have hd2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s hds
  dsimp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Function.comp_def]
    at hd1 hd2
  rw [basicField_fst, hY] at hd1; rw [basicField_snd, hY, mul_comm (v s ^ α)] at hd2
  exact ⟨hus, hvs,
    hasDerivWithinAt_qpow_ratio hK₀ hus hvs.le (by dsimp [q]; ring) heqK hd1,
    hasDerivWithinAt_qpow_ratio hE₀ hvs hus.le (by dsimp [q]; ring) heqE hd2⟩

private lemma qpow_contact_upper {q p δ c u v W : ℝ}
    (hq : 0 < q) (hp : 0 < p) (hδ : 0 < δ) (hc : c < δ) (hu : 0 < u) (hv : 0 < v)
    (hW : 1 < W) (hu_eq : u ^ q - W = 0) (hv_le : v ^ q - W ≤ 0) :
    q * δ * ((v / u) ^ p - u ^ q) - q * c * (1 - W) < 0 := by
  have hvu : v ≤ u := le_of_not_gt fun h ↦
    not_lt_of_ge (by linarith : v ^ q ≤ u ^ q) (Real.rpow_lt_rpow hu.le h hq)
  have hrat : (v / u) ^ p ≤ 1 :=
    Real.rpow_le_one (div_nonneg hv.le hu.le) ((div_le_one hu).mpr hvu) hp.le
  rw [sub_eq_zero.mp hu_eq]
  linarith [mul_nonpos_of_nonneg_of_nonpos (mul_pos hq hδ).le (by linarith : (v / u) ^ p - 1 ≤ 0),
    mul_pos (mul_pos hq (sub_pos.mpr hc)) (sub_pos.mpr hW)]

private lemma qpow_contact_lower {q p δ c u v W : ℝ}
    (hq : 0 < q) (hp : 0 < p) (hδ : 0 < δ) (hc : c < δ) (hu : 0 < u) (hv : 0 < v)
    (hW : W < 1) (hu_eq : W - u ^ q = 0) (hv_le : W - v ^ q ≤ 0) :
    q * c * (1 - W) - q * δ * ((v / u) ^ p - u ^ q) < 0 := by
  have huv : u ≤ v := le_of_not_gt fun h ↦
    not_lt_of_ge (by linarith : u ^ q ≤ v ^ q) (Real.rpow_lt_rpow hv.le h hq)
  have hrat : 1 ≤ (v / u) ^ p := Real.one_le_rpow ((one_le_div hu).mpr huv) hp.le
  rw [(sub_eq_zero.mp hu_eq).symm]
  linarith [mul_nonneg (mul_pos hq hδ).le (sub_nonneg.mpr hrat),
    mul_pos (mul_pos hq (sub_pos.mpr hc)) (sub_pos.mpr hW)]

private noncomputable def qpowLo (α β sK δK sR δR : ℝ) (p₀ : ℝ × ℝ) : ℝ :=
  min (1 / 2) (min (((p₀.1 / equilCapital α β sK δK sR δR) ^ (1 - α - β)) / 2)
    (((p₀.2 / equilEducation α β sK δK sR δR) ^ (1 - α - β)) / 2))
private noncomputable def qpowHi (α β sK δK sR δR : ℝ) (p₀ : ℝ × ℝ) : ℝ :=
  max 2 (max (((p₀.1 / equilCapital α β sK δK sR δR) ^ (1 - α - β)) + 1)
    (((p₀.2 / equilEducation α β sK δK sR δR) ^ (1 - α - β)) + 1))
private lemma qpowLo_pos {α β sK δK sR δR : ℝ} {p₀ : ℝ × ℝ}
    (hsK : 0 < sK) (hδK : 0 < δK) (hsR : 0 < sR) (hδR : 0 < δR) (hp₀ : p₀ ∈ posQuadrant) :
    0 < qpowLo α β sK δK sR δR p₀ := by
  obtain ⟨hK, hE⟩ := mem_posQuadrant_iff.mp hp₀
  exact lt_min (by positivity) (lt_min
    (half_pos (Real.rpow_pos_of_pos (div_pos hK (equilCapital_pos hsK hδK hsR hδR)) _))
    (half_pos (Real.rpow_pos_of_pos (div_pos hE (equilEducation_pos hsK hδK hsR hδR)) _)))

private lemma bernoulli_envelope_Ico {α β sK δK sR δR T : ℝ} {p₀ : ℝ × ℝ} {γ : ℝ → ℝ × ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1)
    (hsK : 0 < sK) (hδK : 0 < δK) (hsR : 0 < sR) (hδR : 0 < δR)
    (hp₀ : p₀ ∈ posQuadrant) (hγ0 : γ 0 = p₀)
    (hγ : ∀ s ∈ Ico 0 T, γ s ∈ posQuadrant ∧
      HasDerivWithinAt γ (basicField α β sK δK sR δR (γ s)) (Ico 0 T) s) :
    let K₀ := equilCapital α β sK δK sR δR; let E₀ := equilEducation α β sK δK sR δR
    let wLo := qpowLo α β sK δK sR δR p₀; let wHi := qpowHi α β sK δK sR δR p₀
    let q := 1 - α - β; let c := min δK δR / 2
    ∀ t ∈ Ico 0 T,
      (affExp (q * c) (wLo - 1) t < ((γ t).1 / K₀) ^ q ∧
        ((γ t).1 / K₀) ^ q < affExp (q * c) (wHi - 1) t ∧
        affExp (q * c) (wLo - 1) t < ((γ t).2 / E₀) ^ q ∧
        ((γ t).2 / E₀) ^ q < affExp (q * c) (wHi - 1) t) ∧
      (wLo ^ q⁻¹ * K₀ ≤ (γ t).1 ∧ (γ t).1 ≤ wHi ^ q⁻¹ * K₀ ∧
        wLo ^ q⁻¹ * E₀ ≤ (γ t).2 ∧ (γ t).2 ≤ wHi ^ q⁻¹ * E₀) := by
  intro K₀ E₀ wLo wHi q c; obtain ⟨hK_init, hE_init⟩ := mem_posQuadrant_iff.mp hp₀
  have hK₀ : 0 < K₀ := equilCapital_pos hsK hδK hsR hδR
  have hE₀ : 0 < E₀ := equilEducation_pos hsK hδK hsR hδR
  have hwLo_pos : 0 < wLo := qpowLo_pos hsK hδK hsR hδR hp₀
  have hwLo_lt : wLo < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hwHi_gt : 1 < wHi := (by norm_num : (1 : ℝ) < 2).trans_le (le_max_left _ _)
  have hq : 0 < q := by dsimp [q]; linarith
  have hc_pos : 0 < c := half_pos (lt_min hδK hδR)
  have hc_lt_K : c < δK := (half_lt_self (lt_min hδK hδR)).trans_le (min_le_left _ _)
  have hc_lt_R : c < δR := (half_lt_self (lt_min hδK hδR)).trans_le (min_le_right _ _)
  have hnorm := qpow_deriv_basicField hq hsK hδK hsR hδR hγ
  let u : ℝ → ℝ := fun s ↦ (γ s).1 / K₀; let v : ℝ → ℝ := fun s ↦ (γ s).2 / E₀
  have hU0_pos : 0 < (p₀.1 / K₀) ^ q := Real.rpow_pos_of_pos (div_pos hK_init hK₀) q
  have hV0_pos : 0 < (p₀.2 / E₀) ^ q := Real.rpow_pos_of_pos (div_pos hE_init hE₀) q
  have hW_bds : ∀ s ≥ (0 : ℝ),
      (wLo ≤ affExp (q * c) (wLo - 1) s ∧ affExp (q * c) (wLo - 1) s < 1) ∧
      (1 < affExp (q * c) (wHi - 1) s ∧ affExp (q * c) (wHi - 1) s ≤ wHi) := fun s hs ↦ by
    have hexp_pos : 0 < Real.exp (-(q * c) * s) := Real.exp_pos _
    have hexp_le : Real.exp (-(q * c) * s) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_pos hq hc_pos).le) hs)
    dsimp [affExp]; exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
  have hup := coupled_neg_of_deriv_neg_at_zero
    (f₁ := fun s ↦ u s ^ q - affExp (q * c) (wHi - 1) s)
    (f₂ := fun s ↦ v s ^ q - affExp (q * c) (wHi - 1) s)
    (fun s hs ↦ (hnorm s hs).2.2.1.sub (hasDerivAt_affExp _ _ s).hasDerivWithinAt)
    (fun s hs ↦ (hnorm s hs).2.2.2.sub (hasDerivAt_affExp _ _ s).hasDerivWithinAt)
    (by dsimp [u, affExp, wHi, qpowHi]; rw [hγ0, mul_zero, Real.exp_zero, mul_one, add_sub_cancel]
        exact sub_neg.mpr ((lt_add_one _).trans_le ((le_max_left _ _).trans (le_max_right _ _))))
    (by dsimp [v, affExp, wHi, qpowHi]; rw [hγ0, mul_zero, Real.exp_zero, mul_one, add_sub_cancel]
        exact sub_neg.mpr ((lt_add_one _).trans_le ((le_max_right _ _).trans (le_max_right _ _))))
    (fun s hs hu_eq hv_le ↦ qpow_contact_upper hq hα hδK hc_lt_K (hnorm s ⟨hs.1.le, hs.2⟩).1
      (hnorm s ⟨hs.1.le, hs.2⟩).2.1 (hW_bds s hs.1.le).2.1 hu_eq hv_le)
    (fun s hs hv_eq hu_le ↦ qpow_contact_upper hq hβ hδR hc_lt_R (hnorm s ⟨hs.1.le, hs.2⟩).2.1
      (hnorm s ⟨hs.1.le, hs.2⟩).1 (hW_bds s hs.1.le).2.1 hv_eq hu_le)
  have hlow := coupled_neg_of_deriv_neg_at_zero
    (f₁ := fun s ↦ affExp (q * c) (wLo - 1) s - u s ^ q)
    (f₂ := fun s ↦ affExp (q * c) (wLo - 1) s - v s ^ q)
    (fun s hs ↦ (hasDerivAt_affExp _ _ s).hasDerivWithinAt.sub (hnorm s hs).2.2.1)
    (fun s hs ↦ (hasDerivAt_affExp _ _ s).hasDerivWithinAt.sub (hnorm s hs).2.2.2)
    (by dsimp [u, affExp, wLo, qpowLo]; rw [hγ0, mul_zero, Real.exp_zero, mul_one, add_sub_cancel]
        exact sub_neg.mpr (((min_le_right _ _).trans (min_le_left _ _)).trans_lt
          (half_lt_self hU0_pos)))
    (by dsimp [v, affExp, wLo, qpowLo]; rw [hγ0, mul_zero, Real.exp_zero, mul_one, add_sub_cancel]
        exact sub_neg.mpr (((min_le_right _ _).trans (min_le_right _ _)).trans_lt
          (half_lt_self hV0_pos)))
    (fun s hs hu_eq hv_le ↦ qpow_contact_lower hq hα hδK hc_lt_K (hnorm s ⟨hs.1.le, hs.2⟩).1
      (hnorm s ⟨hs.1.le, hs.2⟩).2.1 (hW_bds s hs.1.le).1.2 hu_eq hv_le)
    (fun s hs hv_eq hu_le ↦ qpow_contact_lower hq hβ hδR hc_lt_R (hnorm s ⟨hs.1.le, hs.2⟩).2.1
      (hnorm s ⟨hs.1.le, hs.2⟩).1 (hW_bds s hs.1.le).1.2 hv_eq hu_le)
  intro t ht; obtain ⟨hus, hvs, -, -⟩ := hnorm t ht
  obtain ⟨⟨hb_le, _⟩, ⟨_, hB_ge⟩⟩ := hW_bds t ht.1
  have hu_gt := sub_neg.mp (hlow t ht).1; have hu_lt := sub_neg.mp (hup t ht).1
  have hv_gt := sub_neg.mp (hlow t ht).2; have hv_lt := sub_neg.mp (hup t ht).2
  have box_of : ∀ {x C₀ : ℝ}, 0 < C₀ → 0 ≤ x / C₀ → wLo ≤ (x / C₀) ^ q → (x / C₀) ^ q ≤ wHi →
      wLo ^ q⁻¹ * C₀ ≤ x ∧ x ≤ wHi ^ q⁻¹ * C₀ := fun {x C₀} hC hu h1 h2 ↦ by
    have hinv : ((x / C₀) ^ q) ^ q⁻¹ = x / C₀ := by
      rw [← Real.rpow_mul hu, mul_inv_cancel₀ hq.ne', Real.rpow_one]
    exact ⟨(le_div_iff₀ hC).mp (hinv ▸ Real.rpow_le_rpow hwLo_pos.le h1 (inv_pos.mpr hq).le),
      (div_le_iff₀ hC).mp (hinv ▸
        Real.rpow_le_rpow (Real.rpow_nonneg hu q) h2 (inv_pos.mpr hq).le)⟩
  obtain ⟨hK1, hK2⟩ := box_of hK₀ hus.le (hb_le.trans hu_gt.le) (hu_lt.le.trans hB_ge)
  obtain ⟨hE1, hE2⟩ := box_of hE₀ hvs.le (hb_le.trans hv_gt.le) (hv_lt.le.trans hB_ge)
  exact ⟨⟨hu_gt, hu_lt, hv_gt, hv_lt⟩, ⟨hK1, hK2, hE1, hE2⟩⟩

/-- Global forward existence and uniqueness on `posQuadrant` when `0 < α, β` and `α + β < 1`. -/
theorem existsUnique_globalForward_basicField {α β sK δK sR δR : ℝ} {p₀ : ℝ × ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1)
    (hsK : 0 < sK) (hδK : 0 < δK) (hsR : 0 < sR) (hδR : 0 < δR) (hp₀ : p₀ ∈ posQuadrant) :
    ∃ γ : ℝ → ℝ × ℝ, γ 0 = p₀ ∧
      (∀ t ∈ Ici (0 : ℝ), γ t ∈ posQuadrant ∧
        HasDerivAt γ (basicField α β sK δK sR δR (γ t)) t) ∧
      ∀ δ : ℝ → ℝ × ℝ, δ 0 = p₀ →
        (∀ t ∈ Ici (0 : ℝ), δ t ∈ posQuadrant ∧
          HasDerivWithinAt δ (basicField α β sK δK sR δR (δ t)) (Ici 0) t) →
        EqOn δ γ (Ici 0) := by
  let K₀ := equilCapital α β sK δK sR δR; let E₀ := equilEducation α β sK δK sR δR
  let b := qpowLo α β sK δK sR δR p₀ ^ (1 - α - β)⁻¹
  let B := qpowHi α β sK δK sR δR p₀ ^ (1 - α - β)⁻¹
  have hb_pos : 0 < b := Real.rpow_pos_of_pos (qpowLo_pos hsK hδK hsR hδR hp₀) _
  let box : Set (ℝ × ℝ) := Icc (b * K₀) (B * K₀) ×ˢ Icc (b * E₀) (B * E₀)
  have hbox_sub : box ⊆ posQuadrant := fun p hp ↦ mem_posQuadrant_iff.mpr
    ⟨(mul_pos hb_pos (equilCapital_pos hsK hδK hsR hδR)).trans_le hp.1.1,
      (mul_pos hb_pos (equilEducation_pos hsK hδK hsR hδR)).trans_le hp.2.1⟩
  have hc1 : ContDiffOn ℝ 1 (basicField α β sK δK sR δR) posQuadrant :=
    (contDiffOn_basicField α β sK δK sR δR).of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
  obtain ⟨γ, hγ0, hγ_sol, hγ_uniq⟩ := ODE.existsUnique_globalForward_of_compactTrapping
    isOpen_posQuadrant hc1 hp₀ (isCompact_Icc.prod isCompact_Icc) hbox_sub
    (fun T δ _ hδ0 hδ t ht ↦ by
      have hb' := (bernoulli_envelope_Ico hα hβ hαβ hsK hδK hsR hδR hp₀ hδ0
        (fun s hs ↦ ⟨(hδ s hs).1, (hδ s hs).2.mono Ico_subset_Ici_self⟩) t ht).2
      exact ⟨⟨hb'.1, hb'.2.1⟩, ⟨hb'.2.2.1, hb'.2.2.2⟩⟩)
  exact ⟨γ, hγ0, fun t ht ↦ ⟨(hγ_sol t ht).1, (hγ_sol t ht).2.2⟩, hγ_uniq⟩

private lemma tendsto_one_of_qpow_sandwich {f : ℝ → ℝ} {q r a b : ℝ}
    (hq : 0 < q) (hr : 0 < r) (hf_pos : ∀ t ≥ 0, 0 ≤ f t)
    (hbd : ∀ t ≥ 0, affExp r a t ≤ f t ^ q ∧ f t ^ q ≤ affExp r b t) :
    Tendsto f atTop (𝓝 1) := by
  have haff : ∀ c : ℝ, Tendsto (affExp r c) atTop (𝓝 1) := fun c ↦ by
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-r * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hr))
    change Tendsto (fun t : ℝ ↦ 1 + c * Real.exp (-r * t)) atTop (𝓝 1)
    simpa only [mul_zero, add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add (hexp.const_mul c)
  have hq_lim := tendsto_of_tendsto_of_tendsto_of_le_of_le' (haff a) (haff b)
    (eventually_atTop.mpr ⟨0, fun t ht ↦ (hbd t ht).1⟩)
    (eventually_atTop.mpr ⟨0, fun t ht ↦ (hbd t ht).2⟩)
  have hcont : ContinuousAt (fun x : ℝ ↦ x ^ q⁻¹) 1 :=
    (Real.contDiffAt_rpow_const_of_ne (x := 1) (p := q⁻¹) (n := (1 : ℕ∞)) one_ne_zero).continuousAt
  have hcomp : Tendsto (fun t ↦ (f t ^ q) ^ q⁻¹) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.one_rpow] using hcont.tendsto.comp hq_lim
  exact hcomp.congr' (eventually_atTop.mpr ⟨0, fun t ht ↦ by
    rw [← Real.rpow_mul (hf_pos t ht), mul_inv_cancel₀ hq.ne', Real.rpow_one]⟩)

/-- Global convergence of positive-quadrant trajectories to `equilPoint` as `t → +∞`. -/
theorem tendsto_equilPoint_of_posQuadrant_trajectory {α β sK δK sR δR : ℝ} {γ : ℝ → ℝ × ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1)
    (hsK : 0 < sK) (hδK : 0 < δK) (hsR : 0 < sR) (hδR : 0 < δR)
    (hγ : ∀ t ∈ Ici (0 : ℝ), γ t ∈ posQuadrant ∧
      HasDerivWithinAt γ (basicField α β sK δK sR δR (γ t)) (Ici 0) t) :
    Tendsto γ atTop (𝓝 (equilPoint α β sK δK sR δR)) := by
  have hp₀ : γ 0 ∈ posQuadrant := (hγ 0 (le_rfl : (0 : ℝ) ∈ Ici 0)).1
  let K₀ := equilCapital α β sK δK sR δR; let E₀ := equilEducation α β sK δK sR δR
  have hK₀ : 0 < K₀ := equilCapital_pos hsK hδK hsR hδR
  have hE₀ : 0 < E₀ := equilEducation_pos hsK hδK hsR hδR
  have hq : 0 < 1 - α - β := by linarith
  have hqc : 0 < (1 - α - β) * (min δK δR / 2) := mul_pos hq (half_pos (lt_min hδK hδR))
  have h_all := fun t (ht : 0 ≤ t) ↦ (bernoulli_envelope_Ico (T := t + 1) hα hβ hαβ hsK hδK hsR hδR
    hp₀ rfl (fun s hs ↦ ⟨(hγ s hs.1).1, (hγ s hs.1).2.mono Ico_subset_Ici_self⟩) t
    ⟨ht, by linarith⟩).1
  have hu_lim := tendsto_one_of_qpow_sandwich hq hqc
    (fun t ht ↦ (div_pos (mem_posQuadrant_iff.mp (hγ t ht).1).1 hK₀).le)
    (fun t ht ↦ ⟨(h_all t ht).1.le, (h_all t ht).2.1.le⟩)
  have hv_lim := tendsto_one_of_qpow_sandwich hq hqc
    (fun t ht ↦ (div_pos (mem_posQuadrant_iff.mp (hγ t ht).1).2 hE₀).le)
    (fun t ht ↦ ⟨(h_all t ht).2.2.1.le, (h_all t ht).2.2.2.le⟩)
  rw [equilPoint_def]; change Tendsto γ atTop (𝓝 (K₀, E₀))
  exact (by simpa only [div_mul_cancel₀ _ hK₀.ne', one_mul] using hu_lim.mul_const K₀ :
    Tendsto (fun t ↦ (γ t).1) atTop (𝓝 K₀)).prodMk_nhds
    (by simpa only [div_mul_cancel₀ _ hE₀.ne', one_mul] using hv_lim.mul_const E₀)

/-- Global convergence of National Product `Y(t)` to `equilOutput` along `posQuadrant` orbits. -/
theorem tendsto_equilOutput_of_posQuadrant_trajectory {α β sK δK sR δR : ℝ} {γ : ℝ → ℝ × ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1)
    (hsK : 0 < sK) (hδK : 0 < δK) (hsR : 0 < sR) (hδR : 0 < δR)
    (hγ : ∀ t ∈ Ici (0 : ℝ), γ t ∈ posQuadrant ∧
      HasDerivWithinAt γ (basicField α β sK δK sR δR (γ t)) (Ici 0) t) :
    Tendsto (fun t ↦ cobbDouglasOutput α β (γ t).2 (γ t).1) atTop
      (𝓝 (equilOutput α β sK δK sR δR)) := by
  have hcont := (hasFDerivAt_cobbDouglasOutput_prod α β
    (equilPoint_mem_posQuadrant (α := α) (β := β) hsK hδK hsR hδR)).continuousAt
  simpa only [Function.comp_def, equilPoint_fst, equilPoint_snd, ← equilOutput_def] using
    hcont.tendsto.comp (tendsto_equilPoint_of_posQuadrant_trajectory hα hβ hαβ hsK hδK hsR hδR hγ)

/-- Positive forward invariance of `posQuadrant` for `basicField` when `0 < α, β` and
`α + β < 1`. -/
theorem isPositivelyInvariant_posQuadrant_basicField {α β sK δK sR δR : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1)
    (hsK : 0 < sK) (hδK : 0 < δK) (hsR : 0 < sR) (hδR : 0 < δR) :
    ODE.IsPositivelyInvariant (basicField α β sK δK sR δR) posQuadrant := by
  rw [ODE.isPositivelyInvariant_iff]
  intro γ hγ hp₀ t ht; by_contra hnot
  let T : ℝ := sInf {s ∈ Icc 0 t | γ s ∈ posQuadrantᶜ}
  have hmem : T ∈ {s ∈ Icc 0 t | γ s ∈ posQuadrantᶜ} :=
    ((hγ.continuousOn.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed
      isClosed_Icc isOpen_posQuadrant.isClosed_compl).csInf_mem ⟨t, ⟨ht, le_rfl⟩, hnot⟩
      ⟨0, fun _ hs ↦ hs.1.1⟩
  have hT_pos : 0 < T := lt_of_le_of_ne hmem.1.1 fun h ↦ hmem.2 (h ▸ hp₀)
  have hin : ∀ s ∈ Ico 0 T, γ s ∈ posQuadrant := fun s hs ↦ by
    by_contra hs_out
    exact (not_le_of_gt hs.2)
      (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, hs_out⟩)
  have henv := fun s (hs : s ∈ Ico 0 T) ↦ (bernoulli_envelope_Ico hα hβ hαβ hsK hδK hsR hδR hp₀ rfl
    (fun r hr ↦ ⟨hin r hr, (hγ.hasDerivWithinAt hr.1).mono Ico_subset_Ici_self⟩) s hs).2
  have hγ_tend : Tendsto γ (𝓝[<] T) (𝓝 (γ T)) := (hγ.continuousOn T hmem.1.1).mono_left
    (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT hT_pos) fun s hs ↦ hs.1.le))
  have hb_pos : 0 < qpowLo α β sK δK sR δR (γ 0) ^ (1 - α - β)⁻¹ :=
    Real.rpow_pos_of_pos (qpowLo_pos hsK hδK hsR hδR hp₀) _
  exact hmem.2 (mem_posQuadrant_iff.mpr
    ⟨(mul_pos hb_pos (equilCapital_pos hsK hδK hsR hδR)).trans_le
        (ge_of_tendsto ((continuous_fst.tendsto _).comp hγ_tend)
          (mem_of_superset (Ioo_mem_nhdsLT hT_pos) fun s hs ↦ (henv s ⟨hs.1.le, hs.2⟩).1)),
      (mul_pos hb_pos (equilEducation_pos hsK hδK hsR hδR)).trans_le
        (ge_of_tendsto ((continuous_snd.tendsto _).comp hγ_tend)
          (mem_of_superset (Ioo_mem_nhdsLT hT_pos) fun s hs ↦ (henv s ⟨hs.1.le, hs.2⟩).2.2.1))⟩)

/-- Global asymptotic stability of `equilPoint` in `posQuadrant` for `basicField`. -/
theorem isGloballyAsymptoticallyStableIn_posQuadrant_basicField {α β sK δK sR δR : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1)
    (hsK : 0 < sK) (hδK : 0 < δK) (hsR : 0 < sR) (hδR : 0 < δR) :
    ODE.IsGloballyAsymptoticallyStableIn (basicField α β sK δK sR δR) posQuadrant
      (equilPoint α β sK δK sR δR) := by
  have hlas := isLocallyAsymptoticallyStable_basicField_equilPoint hα hβ hαβ hsK hδK hsR hδR
  have hinv := isPositivelyInvariant_posQuadrant_basicField hα hβ hαβ hsK hδK hsR hδR
  rw [ODE.isGloballyAsymptoticallyStableIn_iff]
  exact ⟨equilPoint_mem_posQuadrant hsK hδK hsR hδR, hlas.isLyapunovStable, fun γ hγ hp₀ ↦
    tendsto_equilPoint_of_posQuadrant_trajectory hα hβ hαβ hsK hδK hsR hδR
      fun t ht ↦ ⟨hinv γ hγ hp₀ t ht, hγ.hasDerivWithinAt ht⟩⟩

/-- Concrete benchmark specialization verifying global asymptotic stability of `equilPoint` in
`posQuadrant` at the benchmark parameters `α = 0.2, β = 0.35, s_k = 0.4, δ_k = 0.15, s_r = 0.1,
δ_r = 0.25`. -/
theorem isGloballyAsymptoticallyStableIn_benchmark :
    ODE.IsGloballyAsymptoticallyStableIn
      (basicField benchmarkAlpha benchmarkBeta benchmarkSK benchmarkDeltaK
        benchmarkSR benchmarkDeltaR)
      posQuadrant
      (equilPoint benchmarkAlpha benchmarkBeta benchmarkSK benchmarkDeltaK
        benchmarkSR benchmarkDeltaR) :=
  isGloballyAsymptoticallyStableIn_posQuadrant_basicField
    (by rw [benchmarkAlpha_def]; norm_num)
    (by rw [benchmarkBeta_def]; norm_num)
    (by rw [benchmarkAlpha_def, benchmarkBeta_def]; norm_num)
    (by rw [benchmarkSK_def]; norm_num)
    (by rw [benchmarkDeltaK_def]; norm_num)
    (by rw [benchmarkSR_def]; norm_num)
    (by rw [benchmarkDeltaR_def]; norm_num)

end Papers.arxiv_2512_08594
