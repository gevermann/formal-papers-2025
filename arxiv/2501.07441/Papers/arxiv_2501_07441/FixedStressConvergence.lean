module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yury Zabegaev, Inga Berre, Eirik
   Keilegavlen, Kundan Kumar, "An Efficient Preconditioner for Mixed-Dimensional Contact
   Poromechanics Based on the Fixed Stress Splitting Scheme", arXiv:2501.07441,
   https://arxiv.org/abs/2501.07441, DOI: https://doi.org/10.1137/25m1731253. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_07441.ContactContraction
public import Papers.arxiv_2501_07441.FixedStressFlow

/-!
# Fixed-Stress Contraction, Geometric Convergence, and Physical Coercivity

This module formalizes the repaired coercivity conditions (`assumption:coercivity` and
`corollary:1`), the main coupled fixed-stress contraction theorem (`theorem:convergence`),
geometric energy decay and strong Cauchy convergence in complete spaces, the physical
zero-mismatch corollary, Erratum D2 counterexamples, and a concrete joint `[Nontrivial]` witness
from Section 5.2 of Zabegaev–Berre–Keilegavlen–Kumar (`arXiv:2501.07441`).

## Main declarations

- `Poromechanics.CoercivityCondition`, `Poromechanics.coercivityCondition_iff_jump_nonneg`,
  `Poromechanics.PhysicalCoercivityCondition`, `Poromechanics.corollary1_physical_coercivity_iff`,
  `Poromechanics.erratumD_assumption5_extra_lam_counterexample`,
  `Poromechanics.erratumD_corollary1_missing_lam_counterexample`: repaired coercivity conditions
  and Erratum D2 dimensional `λ` counterexamples.
- `Poromechanics.theorem1_full_energy_estimate`, `Poromechanics.theorem1_fixedStress_contraction`,
  `Poromechanics.theorem1_geometric_energy_decay`, `Poromechanics.theorem1_iterative_convergence`,
  `Poromechanics.corollary1_fixedStress_contraction`: Theorem 1 and Corollary 1.
- `Poromechanics.exists_joint_theorem1_contraction_witness`: joint `[Nontrivial]` active sliding
  witness on `EuclideanSpace ℝ (Fin 2)` over `(ℝ, Measure.dirac 0)`.

## Source correspondence

- `main.tex`: Section 5.2 (`assumption:1`–`assumption:coercivity`,
  `eq:convergence_condition`, `theorem:convergence`, `corollary:1`).

## Formalization Notes

- **Erratum D2** (`main.tex`, Section 5.2, `eq:convergence_condition`, line 769, and `corollary:1`,
  line 1035): dimensional `λ` factors in the contact and storage coercivity bounds (see
  `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2501_07441.Poromechanics

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace
section Coercivity

/-- Repaired fixed-stress coercivity condition relating shear stiffness `G`, Korn–trace constant
`D`, Lamé parameter `lam`, matrix storage `invM + c_f * φ₀`, fracture compressibility `c_fc`,
Biot coefficient `α`, and the linearized contact bound constant `C_contact`:
`(lam / (c_fc * α^2)) * (invM + c_f * φ₀) + 2 * C_contact ≤ 4 * G * D`. -/
def CoercivityCondition (G D lam invM c_f φ₀ c_fc α C_contact : ℝ) : Prop :=
  lam / (c_fc * α ^ 2) * (invM + c_f * φ₀) + 2 * C_contact ≤ 4 * G * D

@[simp, grind =]
theorem coercivityCondition_iff (G D lam invM c_f φ₀ c_fc α C_contact : ℝ) :
    CoercivityCondition G D lam invM c_f φ₀ c_fc α C_contact ↔
      lam / (c_fc * α ^ 2) * (invM + c_f * φ₀) + 2 * C_contact ≤ 4 * G * D :=
  Iff.rfl

/-- Exact equivalence between `Poromechanics.CoercivityCondition` and nonnegativity of the jump
dissipation coefficient `4 * G * D * lam - 1 / χ^2 - 2 * lam * C_contact` appearing in the
coupled fixed-stress energy inequality. -/
theorem coercivityCondition_iff_jump_nonneg {G D lam invM c_f φ₀ a₀ α C_contact : ℝ}
    (hlam : 0 < lam) (hα : 0 < α) (hstor : 0 < invM + c_f * φ₀)
    (ha₀ : 0 < a₀) (hcf : 0 < c_f) :
    CoercivityCondition G D lam invM c_f φ₀ (fsCfc a₀ c_f) α C_contact ↔
      0 ≤ 4 * G * D * lam - 1 / fsChi invM α c_f φ₀ lam a₀ ^ 2 - 2 * lam * C_contact := by
  rw [coercivityCondition_iff, inv_fsChi_sq_eq hlam hα hstor ha₀ hcf]
  have hfac :
      4 * G * D * lam - lam ^ 2 * (invM + c_f * φ₀) / (fsCfc a₀ c_f * α ^ 2) -
          2 * lam * C_contact =
        lam * (4 * G * D -
          (lam / (fsCfc a₀ c_f * α ^ 2) * (invM + c_f * φ₀) + 2 * C_contact)) := by
    ring
  rw [hfac, mul_nonneg_iff_of_pos_left hlam, sub_nonneg]

/-- Repaired physical zero-mismatch coercivity condition (`ε = 0`):
`(lam / (2 * c_fc * α^2)) * (invM + c_f * φ₀) + (1 + F * yMax / yMin) / betaBMin ≤ 2 * G * D`. -/
def PhysicalCoercivityCondition
    (G D lam invM c_f φ₀ c_fc α F yMax yMin betaBMin : ℝ) : Prop :=
  lam / (2 * c_fc * α ^ 2) * (invM + c_f * φ₀) + (1 + F * yMax / yMin) / betaBMin ≤ 2 * G * D

@[simp, grind =]
theorem physicalCoercivityCondition_iff
    (G D lam invM c_f φ₀ c_fc α F yMax yMin betaBMin : ℝ) :
    PhysicalCoercivityCondition G D lam invM c_f φ₀ c_fc α F yMax yMin betaBMin ↔
      lam / (2 * c_fc * α ^ 2) * (invM + c_f * φ₀) +
        (1 + F * yMax / yMin) / betaBMin ≤ 2 * G * D :=
  Iff.rfl

/-- Equivalence between `Poromechanics.PhysicalCoercivityCondition` and
`Poromechanics.CoercivityCondition` specialized to zero Coulomb mismatch (`epsBound = 0`) for
nonzero `betaBMin` and `yMin`. -/
theorem corollary1_physical_coercivity_iff
    {G D lam invM c_f φ₀ c_fc α F yMax yMin betaBMin : ℝ}
    (hβ : betaBMin ≠ 0) (hy : yMin ≠ 0) (c : ℝ) :
    PhysicalCoercivityCondition G D lam invM c_f φ₀ c_fc α F yMax yMin betaBMin ↔
      CoercivityCondition G D lam invM c_f φ₀ c_fc α
        (contactBoundConst betaBMin yMin c 0 F yMax) := by
  rw [physicalCoercivityCondition_iff, coercivityCondition_iff,
    contactBoundConst_zero_mismatch_eq hβ hy c F yMax]
  have hhalf :
      lam / (2 * c_fc * α ^ 2) * (invM + c_f * φ₀) =
        (lam / (c_fc * α ^ 2) * (invM + c_f * φ₀)) / 2 := by
    ring
  rw [hhalf]
  constructor <;> intro h <;> linarith

/-- Counterexample showing that placing an extraneous factor of `lam` on the contact term
`2 * lam * C_contact` fails to guarantee nonnegativity of the jump dissipation coefficient when
`0 < lam < 1`: for positive parameters with `lam = 1 / 2`, the literal inequality holds with
equality (`17 / 8 ≤ 17 / 8`) while `4 * G * D * lam - 1 / χ^2 - 2 * lam * C_contact = -1 < 0`. -/
theorem erratumD_assumption5_extra_lam_counterexample :
    ∃ (G D lam invM c_f φ₀ a₀ α C_contact : ℝ),
      0 < G ∧ 0 < D ∧ 0 < lam ∧ 0 < invM ∧ 0 < c_f ∧ 0 < φ₀ ∧ 0 < a₀ ∧ 0 < α ∧ 0 < C_contact ∧
      lam / (fsCfc a₀ c_f * α ^ 2) * (invM + c_f * φ₀) + 2 * lam * C_contact ≤ 4 * G * D ∧
      4 * G * D * lam - 1 / fsChi invM α c_f φ₀ lam a₀ ^ 2 - 2 * lam * C_contact < 0 := by
  refine ⟨17 / 32, 1, 1 / 2, 1 / 8, 1 / 8, 1, 8, 1, 2,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_, ?_⟩
  · rw [fsCfc_def]; norm_num
  · rw [inv_fsChi_sq_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      fsCfc_def]
    norm_num

/-- Counterexample showing that dropping the factor `lam` from the storage term in the
zero-mismatch coercivity condition fails when `lam > 1`: for positive parameters with `lam = 4`,
the literal inequality holds (`3 / 2 ≤ 3 / 2`) while
`4 * G * D * lam - 1 / χ^2 - 2 * lam * C_contact = -12 < 0`. -/
theorem erratumD_corollary1_missing_lam_counterexample :
    ∃ (G D lam invM c_f φ₀ a₀ α F yMax yMin betaBMin c : ℝ),
      0 < G ∧ 0 < D ∧ 0 < lam ∧ 0 < invM ∧ 0 < c_f ∧ 0 < φ₀ ∧ 0 < a₀ ∧ 0 < α ∧
      0 < F ∧ 0 < yMax ∧ 0 < yMin ∧ 0 < betaBMin ∧ 0 < c ∧
      1 / (2 * fsCfc a₀ c_f * α ^ 2) * (invM + c_f * φ₀) +
          (1 + F * yMax / yMin) / betaBMin ≤ 2 * G * D ∧
      4 * G * D * lam - 1 / fsChi invM α c_f φ₀ lam a₀ ^ 2 -
          2 * lam * contactBoundConst betaBMin yMin c 0 F yMax < 0 := by
  refine ⟨3 / 4, 1, 4, 1 / 2, 1 / 2, 1, 2, 1, 1, 1, 1, 2, 1,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · rw [fsCfc_def]; norm_num
  · rw [inv_fsChi_sq_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      fsCfc_def, contactBoundConst_zero_mismatch]
    norm_num

end Coercivity

/-! ### 4. Coupled Fixed-Stress Contraction, Geometric Convergence, and Physical Corollary -/

section Contraction

variable {HΩ Hz Hζ E : Type*}
  [NormedAddCommGroup HΩ] [InnerProductSpace ℝ HΩ]
  [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz]
  [NormedAddCommGroup Hζ] [InnerProductSpace ℝ Hζ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

@[simp, grind =]
theorem volumetricStressRate_sub (α lam : ℝ) (dp₁ dp₂ ddivU₁ ddivU₂ : HΩ) :
    volumetricStressRate α lam (dp₁ - dp₂) (ddivU₁ - ddivU₂) =
      volumetricStressRate α lam dp₁ ddivU₁ - volumetricStressRate α lam dp₂ ddivU₂ := by
  rw [volumetricStressRate_def, volumetricStressRate_def, volumetricStressRate_def,
    smul_sub, smul_sub]
  abel

@[simp, grind =]
theorem fractureStressRate_sub (χ γ_c : ℝ) (dpc₁ dpc₂ duN₁ duN₂ : HΩ) :
    fractureStressRate χ γ_c (dpc₁ - dpc₂) (duN₁ - duN₂) =
      fractureStressRate χ γ_c dpc₁ duN₁ - fractureStressRate χ γ_c dpc₂ duN₂ := by
  rw [fractureStressRate_def, fractureStressRate_def, fractureStressRate_def, ← smul_sub]
  congr 1
  rw [smul_sub]
  abel

section CoupledStep

variable {C : Type*} [MeasurableSpace C] {μ : Measure C}
  {invM α c_f φ₀ lam a₀ G D t c F betaBMin yMax : ℝ}
  (hG : 0 < G) (hlam : 0 < lam) (hα : 0 < α) (hstor : 0 < invM + c_f * φ₀)
  (ha₀ : 0 < a₀) (hcf : 0 < c_f) (ht : 0 ≤ t)
  (hc : 0 < c) (hF : 0 ≤ F) (hβmin : 0 < betaBMin) (hymax0 : 0 ≤ yMax)
  (A_z : Hz →L[ℝ] Hz) (hAz_symm : ∀ u v, ⟪A_z u, v⟫_ℝ = ⟪u, A_z v⟫_ℝ)
  (A_ζ : Hζ →L[ℝ] Hζ) (hAζ_symm : ∀ u v, ⟪A_ζ u, v⟫_ℝ = ⟪u, A_ζ v⟫_ℝ)
  {dp₂ ddivU₂ divZ₂ dp₁ ddivU₁ : ℝ → HΩ} {z₂ dz₂ : ℝ → Hz}
  {dpc₂ duN₂ dpc₁ duN₁ divZeta₂ jumpZ₂ dlamN₂ : ℝ → Lp ℝ 2 μ} {ζ₂ dζ₂ : ℝ → Hζ}
  {duT₂ dlamT₂ : ℝ → Lp E 2 μ} {epsNormSq : ℝ → ℝ}
  {b0 eps betaB : ℝ → C → ℝ} {isClosed : ℝ → C → Prop} [∀ τ x, Decidable (isClosed τ x)]
  {y uT0 : ℝ → C → E}
  (hz₀ : z₂ 0 = 0) (hζ₀ : ζ₂ 0 = 0)
  (hdz : ∀ τ ∈ Icc (0 : ℝ) t, HasDerivAt z₂ (dz₂ τ) τ)
  (hdζ : ∀ τ ∈ Icc (0 : ℝ) t, HasDerivAt ζ₂ (dζ₂ τ) τ)
  (hmass : ∀ τ ∈ Icc (0 : ℝ) t,
    α ^ 2 * fsBeta invM α c_f φ₀ lam * ‖dp₂ τ‖ ^ 2 + ⟪divZ₂ τ, dp₂ τ⟫_ℝ =
      (α / lam) * ⟪volumetricStressRate α lam (dp₁ τ) (ddivU₁ τ), dp₂ τ⟫_ℝ)
  (hdarcy : ∀ τ ∈ Icc (0 : ℝ) t,
    ⟪A_z (dz₂ τ), z₂ τ⟫_ℝ = ⟪dp₂ τ, divZ₂ τ⟫_ℝ - ⟪dpc₂ τ, jumpZ₂ τ⟫_ℝ)
  (hfmass : ∀ τ ∈ Icc (0 : ℝ) t,
    fsBetaC invM α c_f φ₀ lam a₀ * ‖dpc₂ τ‖ ^ 2 +
        (1 / 12) * ⟪divZeta₂ τ, dpc₂ τ⟫_ℝ - ⟪jumpZ₂ τ, dpc₂ τ⟫_ℝ =
      ⟪fsGammaC invM α c_f φ₀ lam a₀ • dpc₁ τ - duN₁ τ, dpc₂ τ⟫_ℝ)
  (hfdarcy : ∀ τ ∈ Icc (0 : ℝ) t,
    ⟪A_ζ (dζ₂ τ), ζ₂ τ⟫_ℝ = ⟪dpc₂ τ, divZeta₂ τ⟫_ℝ)
  (helast : ∀ τ ∈ Icc (0 : ℝ) t,
    2 * G * epsNormSq τ + lam * ‖ddivU₂ τ‖ ^ 2 - α * ⟪dp₂ τ, ddivU₂ τ⟫_ℝ -
      ⟪dpc₂ τ, duN₂ τ⟫_ℝ -
      (∫ x, (dlamN₂ τ x * duN₂ τ x + ⟪dlamT₂ τ x, duT₂ τ x⟫_ℝ) ∂μ) = 0)
  (hkorn : ∀ τ ∈ Icc (0 : ℝ) t, D * (‖duN₂ τ‖ ^ 2 + ‖duT₂ τ‖ ^ 2) ≤ epsNormSq τ)
  (hβ : ∀ τ ∈ Icc (0 : ℝ) t, ∀ᵐ x ∂μ, betaBMin ≤ betaB τ x)
  (hstick : ∀ τ ∈ Icc (0 : ℝ) t, ∀ᵐ x ∂μ, ‖y τ x‖ < b0 τ x → uT0 τ x = 0)
  (hN : ∀ τ ∈ Icc (0 : ℝ) t, ∀ᵐ x ∂μ,
    linearizedNormalComp c (betaB τ x) (isClosed τ x) (dlamN₂ τ x) (duN₂ τ x) = 0)
  (hT : ∀ τ ∈ Icc (0 : ℝ) t, ∀ᵐ x ∂μ,
    linearizedTangentialComp c F (b0 τ x) (eps τ x) (y τ x) (uT0 τ x)
      (dlamT₂ τ x) (duT₂ τ x) (dlamN₂ τ x) = 0)
  (hi_dp₂ : IntervalIntegrable (fun τ ↦ ‖α • dp₂ τ‖ ^ 2) volume 0 t)
  (hi_dz₂ : IntervalIntegrable (fun τ ↦ ⟪A_z (dz₂ τ), z₂ τ⟫_ℝ) volume 0 t)
  (hi_dpc₂ : IntervalIntegrable (fun τ ↦ ‖dpc₂ τ‖ ^ 2) volume 0 t)
  (hi_dζ₂ : IntervalIntegrable (fun τ ↦ ⟪A_ζ (dζ₂ τ), ζ₂ τ⟫_ℝ) volume 0 t)
  (hi_dσv₁ : IntervalIntegrable
    (fun τ ↦ ‖volumetricStressRate α lam (dp₁ τ) (ddivU₁ τ)‖ ^ 2) volume 0 t)
  (hi_dσf₁ : IntervalIntegrable
    (fun τ ↦ ‖fractureStressRate (fsChi invM α c_f φ₀ lam a₀)
      (fsGammaC invM α c_f φ₀ lam a₀) (dpc₁ τ) (duN₁ τ)‖ ^ 2) volume 0 t)
  (hi_frac_cross : IntervalIntegrable
    (fun τ ↦ ⟪fsGammaC invM α c_f φ₀ lam a₀ • dpc₁ τ - duN₁ τ, dpc₂ τ⟫_ℝ) volume 0 t)
  (hi_duN₂ : IntervalIntegrable (fun τ ↦ ‖duN₂ τ‖ ^ 2) volume 0 t)
  (hi_duT₂ : IntervalIntegrable (fun τ ↦ ‖duT₂ τ‖ ^ 2) volume 0 t)
  (hi_ddivU₂ : IntervalIntegrable (fun τ ↦ ‖ddivU₂ τ‖ ^ 2) volume 0 t)
  (hi_mat_cross : IntervalIntegrable (fun τ ↦ α * ⟪dp₂ τ, ddivU₂ τ⟫_ℝ) volume 0 t)
  (hi_frac_elast : IntervalIntegrable (fun τ ↦ ⟪dpc₂ τ, duN₂ τ⟫_ℝ) volume 0 t)
  (hi_contact : IntervalIntegrable
    (fun τ ↦ ∫ x, (dlamN₂ τ x * duN₂ τ x + ⟪dlamT₂ τ x, duT₂ τ x⟫_ℝ) ∂μ) volume 0 t)

include hG hlam hα hstor ha₀ hcf ht hc hF hβmin hymax0 hAz_symm hAζ_symm hz₀ hζ₀ hdz hdζ
  hmass hdarcy hfmass hfdarcy helast hkorn hβ hstick hN hT hi_dp₂ hi_dz₂ hi_dpc₂ hi_dζ₂
  hi_dσv₁ hi_dσf₁ hi_frac_cross hi_duN₂ hi_duT₂ hi_ddivU₂ hi_mat_cross hi_frac_elast hi_contact

/-- Full coupled fixed-stress flow–elasticity–contact energy estimate on an arbitrary fracture
measure space `(C, μ)` with fracture `L^2` spaces `Lp ℝ 2 μ` and `Lp E 2 μ`: combining
`Poromechanics.lemma1_girault_contact_estimate` and `Poromechanics.lemma2_contact_L2` absorbs
the linearized contact pairing into the jump dissipation term on the left-hand side. -/
theorem theorem1_full_energy_estimate {yPlusEpsMin epsBound : ℝ}
    (hymin : 0 < yPlusEpsMin) (heps0 : 0 ≤ epsBound)
    (hslide : ∀ τ ∈ Icc (0 : ℝ) t, ∀ᵐ x ∂μ,
      0 < b0 τ x → b0 τ x ≤ ‖y τ x‖ →
        yPlusEpsMin ≤ ‖y τ x‖ + eps τ x ∧ ‖y τ x‖ ≤ yMax ∧ -eps τ x ≤ epsBound) :
    (∫ τ in (0 : ℝ)..t, ‖volumetricStressRate α lam (dp₂ τ) (ddivU₂ τ)‖ ^ 2) +
        lam ^ 2 * (∫ τ in (0 : ℝ)..t, ‖ddivU₂ τ‖ ^ 2) +
        (1 / fsBeta invM α c_f φ₀ lam) * ⟪A_z (z₂ t), z₂ t⟫_ℝ +
        (1 / (12 * fsBeta invM α c_f φ₀ lam)) * ⟪A_ζ (ζ₂ t), ζ₂ t⟫_ℝ +
        (∫ τ in (0 : ℝ)..t,
          ‖fractureStressRate (fsChi invM α c_f φ₀ lam a₀)
            (fsGammaC invM α c_f φ₀ lam a₀) (dpc₂ τ) (duN₂ τ)‖ ^ 2) +
        (4 * G * D * lam - 1 / fsChi invM α c_f φ₀ lam a₀ ^ 2 -
          2 * lam * contactBoundConst betaBMin yPlusEpsMin c epsBound F yMax) *
          ((∫ τ in (0 : ℝ)..t, ‖duN₂ τ‖ ^ 2) + (∫ τ in (0 : ℝ)..t, ‖duT₂ τ‖ ^ 2)) ≤
      (1 / (fsBeta invM α c_f φ₀ lam ^ 2 * lam ^ 2)) *
          (∫ τ in (0 : ℝ)..t, ‖volumetricStressRate α lam (dp₁ τ) (ddivU₁ τ)‖ ^ 2) +
        (fsChi invM α c_f φ₀ lam a₀ ^ 2 /
          (fsBetaC invM α c_f φ₀ lam a₀ * fsBeta invM α c_f φ₀ lam)) *
          (∫ τ in (0 : ℝ)..t,
            ‖fractureStressRate (fsChi invM α c_f φ₀ lam a₀)
              (fsGammaC invM α c_f φ₀ lam a₀) (dpc₁ τ) (duN₁ τ)‖ ^ 2) := by
  set C_c := contactBoundConst betaBMin yPlusEpsMin c epsBound F yMax
  have h1 := lemma1_girault_contact_estimate hG hlam hα hstor ha₀ hcf ht
    A_z hAz_symm A_ζ hAζ_symm hz₀ hζ₀ hdz hdζ hmass hdarcy hfmass hfdarcy
    helast hkorn hi_dp₂ hi_dz₂ hi_dpc₂ hi_dζ₂ hi_dσv₁ hi_dσf₁ hi_frac_cross
    hi_duN₂ hi_duT₂ hi_ddivU₂ hi_mat_cross hi_frac_elast hi_contact
  have hcontact_int :
      ∫ τ in (0 : ℝ)..t, (∫ x, (dlamN₂ τ x * duN₂ τ x + ⟪dlamT₂ τ x, duT₂ τ x⟫_ℝ) ∂μ) ≤
        C_c * ((∫ τ in (0 : ℝ)..t, ‖duN₂ τ‖ ^ 2) + (∫ τ in (0 : ℝ)..t, ‖duT₂ τ‖ ^ 2)) := by
    have hmono :
        ∫ τ in (0 : ℝ)..t, (∫ x, (dlamN₂ τ x * duN₂ τ x + ⟪dlamT₂ τ x, duT₂ τ x⟫_ℝ) ∂μ) ≤
          ∫ τ in (0 : ℝ)..t, (C_c * (‖duN₂ τ‖ ^ 2 + ‖duT₂ τ‖ ^ 2)) := by
      refine intervalIntegral.integral_mono_on ht hi_contact
        ((hi_duN₂.add hi_duT₂).const_mul C_c) (fun τ hτ ↦ ?_)
      exact lemma2_contact_L2 hc hF hβmin hymin heps0 hymax0
        (hβ τ hτ) (hstick τ hτ) (hslide τ hτ) (hN τ hτ) (hT τ hτ)
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi_duN₂ hi_duT₂] at hmono
    exact hmono
  have hT_nonneg : 0 ≤ ∫ τ in (0 : ℝ)..t, ‖duT₂ τ‖ ^ 2 :=
    intervalIntegral.integral_nonneg ht (fun _ _ ↦ sq_nonneg _)
  have hinvχ_nonneg : 0 ≤ 1 / fsChi invM α c_f φ₀ lam a₀ ^ 2 := by positivity
  have h2lam : 2 * lam *
      (∫ τ in (0 : ℝ)..t, (∫ x, (dlamN₂ τ x * duN₂ τ x + ⟪dlamT₂ τ x, duT₂ τ x⟫_ℝ) ∂μ)) ≤
      2 * lam * (C_c * ((∫ τ in (0 : ℝ)..t, ‖duN₂ τ‖ ^ 2) +
        (∫ τ in (0 : ℝ)..t, ‖duT₂ τ‖ ^ 2))) :=
    mul_le_mul_of_nonneg_left hcontact_int (by positivity)
  have hdrop : 0 ≤ (1 / fsChi invM α c_f φ₀ lam a₀ ^ 2) * (∫ τ in (0 : ℝ)..t, ‖duT₂ τ‖ ^ 2) :=
    mul_nonneg hinvχ_nonneg hT_nonneg
  nlinarith

/-- One-step fixed-stress contraction theorem: under positive physical parameters, nonnegative
permeability quadratic forms, and `Poromechanics.CoercivityCondition`, the contraction factor
`q = 1 / (β^2 λ^2)` lies strictly in `(0, 1)` and bounds the combined matrix volumetric stress,
fracture stress, divergence, and jump dissipation energies of the new iterate by `q` times the
previous iterate's combined stress energy. -/
theorem theorem1_fixedStress_contraction {yPlusEpsMin epsBound : ℝ}
    (hymin : 0 < yPlusEpsMin) (heps0 : 0 ≤ epsBound)
    (hAz_nonneg : 0 ≤ ⟪A_z (z₂ t), z₂ t⟫_ℝ)
    (hAζ_nonneg : 0 ≤ ⟪A_ζ (ζ₂ t), ζ₂ t⟫_ℝ)
    (hcoerc : CoercivityCondition G D lam invM c_f φ₀ (fsCfc a₀ c_f) α
      (contactBoundConst betaBMin yPlusEpsMin c epsBound F yMax))
    (hslide : ∀ τ ∈ Icc (0 : ℝ) t, ∀ᵐ x ∂μ,
      0 < b0 τ x → b0 τ x ≤ ‖y τ x‖ →
        yPlusEpsMin ≤ ‖y τ x‖ + eps τ x ∧ ‖y τ x‖ ≤ yMax ∧ -eps τ x ≤ epsBound) :
    (0 < 1 / (fsBeta invM α c_f φ₀ lam ^ 2 * lam ^ 2) ∧
      1 / (fsBeta invM α c_f φ₀ lam ^ 2 * lam ^ 2) < 1) ∧
    ((∫ τ in (0 : ℝ)..t, ‖volumetricStressRate α lam (dp₂ τ) (ddivU₂ τ)‖ ^ 2) +
        (∫ τ in (0 : ℝ)..t,
          ‖fractureStressRate (fsChi invM α c_f φ₀ lam a₀)
            (fsGammaC invM α c_f φ₀ lam a₀) (dpc₂ τ) (duN₂ τ)‖ ^ 2) +
        lam ^ 2 * (∫ τ in (0 : ℝ)..t, ‖ddivU₂ τ‖ ^ 2) +
        (4 * G * D * lam - 1 / fsChi invM α c_f φ₀ lam a₀ ^ 2 -
          2 * lam * contactBoundConst betaBMin yPlusEpsMin c epsBound F yMax) *
          ((∫ τ in (0 : ℝ)..t, ‖duN₂ τ‖ ^ 2) + (∫ τ in (0 : ℝ)..t, ‖duT₂ τ‖ ^ 2)) ≤
      (1 / (fsBeta invM α c_f φ₀ lam ^ 2 * lam ^ 2)) *
        ((∫ τ in (0 : ℝ)..t, ‖volumetricStressRate α lam (dp₁ τ) (ddivU₁ τ)‖ ^ 2) +
          (∫ τ in (0 : ℝ)..t,
            ‖fractureStressRate (fsChi invM α c_f φ₀ lam a₀)
              (fsGammaC invM α c_f φ₀ lam a₀) (dpc₁ τ) (duN₁ τ)‖ ^ 2))) ∧
    ((∫ τ in (0 : ℝ)..t, ‖volumetricStressRate α lam (dp₂ τ) (ddivU₂ τ)‖ ^ 2) +
        (∫ τ in (0 : ℝ)..t,
          ‖fractureStressRate (fsChi invM α c_f φ₀ lam a₀)
            (fsGammaC invM α c_f φ₀ lam a₀) (dpc₂ τ) (duN₂ τ)‖ ^ 2) ≤
      (1 / (fsBeta invM α c_f φ₀ lam ^ 2 * lam ^ 2)) *
        ((∫ τ in (0 : ℝ)..t, ‖volumetricStressRate α lam (dp₁ τ) (ddivU₁ τ)‖ ^ 2) +
          (∫ τ in (0 : ℝ)..t,
            ‖fractureStressRate (fsChi invM α c_f φ₀ lam a₀)
              (fsGammaC invM α c_f φ₀ lam a₀) (dpc₁ τ) (duN₁ τ)‖ ^ 2))) := by
  have hfull := theorem1_full_energy_estimate hG hlam hα hstor ha₀ hcf ht hc hF hβmin hymax0
    A_z hAz_symm A_ζ hAζ_symm hz₀ hζ₀ hdz hdζ hmass hdarcy hfmass hfdarcy helast hkorn
    hβ hstick hN hT hi_dp₂ hi_dz₂ hi_dpc₂ hi_dζ₂ hi_dσv₁ hi_dσf₁ hi_frac_cross
    hi_duN₂ hi_duT₂ hi_ddivU₂ hi_mat_cross hi_frac_elast hi_contact hymin heps0 hslide
  have hq := inv_fsBeta_sq_lam_sq_lt_one hlam hα hstor
  have hfac_eq := fsChi_sq_div_fsBetaC_mul_fsBeta_eq hlam hα hstor ha₀ hcf
  have hβpos := fsBeta_pos hlam hα hstor
  have hjump_coeff :
      0 ≤ 4 * G * D * lam - 1 / fsChi invM α c_f φ₀ lam a₀ ^ 2 -
        2 * lam * contactBoundConst betaBMin yPlusEpsMin c epsBound F yMax :=
    (coercivityCondition_iff_jump_nonneg hlam hα hstor ha₀ hcf).mp hcoerc
  have hAz_term : 0 ≤ (1 / fsBeta invM α c_f φ₀ lam) * ⟪A_z (z₂ t), z₂ t⟫_ℝ :=
    mul_nonneg (one_div_nonneg.mpr hβpos.le) hAz_nonneg
  have hAζ_term : 0 ≤ (1 / (12 * fsBeta invM α c_f φ₀ lam)) * ⟪A_ζ (ζ₂ t), ζ₂ t⟫_ℝ :=
    mul_nonneg (one_div_nonneg.mpr (by positivity)) hAζ_nonneg
  have hdiv_nonneg : 0 ≤ lam ^ 2 * (∫ τ in (0 : ℝ)..t, ‖ddivU₂ τ‖ ^ 2) :=
    mul_nonneg (sq_nonneg lam) (intervalIntegral.integral_nonneg ht (fun _ _ ↦ sq_nonneg _))
  have hduN_nonneg : 0 ≤ ∫ τ in (0 : ℝ)..t, ‖duN₂ τ‖ ^ 2 :=
    intervalIntegral.integral_nonneg ht (fun _ _ ↦ sq_nonneg _)
  have hduT_nonneg : 0 ≤ ∫ τ in (0 : ℝ)..t, ‖duT₂ τ‖ ^ 2 :=
    intervalIntegral.integral_nonneg ht (fun _ _ ↦ sq_nonneg _)
  have hjump_nonneg :
      0 ≤ (4 * G * D * lam - 1 / fsChi invM α c_f φ₀ lam a₀ ^ 2 -
          2 * lam * contactBoundConst betaBMin yPlusEpsMin c epsBound F yMax) *
        ((∫ τ in (0 : ℝ)..t, ‖duN₂ τ‖ ^ 2) + (∫ τ in (0 : ℝ)..t, ‖duT₂ τ‖ ^ 2)) :=
    mul_nonneg hjump_coeff (add_nonneg hduN_nonneg hduT_nonneg)
  rw [hfac_eq] at hfull
  exact ⟨hq, by linarith, by linarith⟩

/-- Physical zero-mismatch fixed-stress contraction corollary: when the Coulomb mismatch vanishes
almost everywhere on the sliding set (`eps = 0`), the repaired physical coercivity condition
`Poromechanics.PhysicalCoercivityCondition` implies contraction of the fixed-stress splitting
scheme. -/
theorem corollary1_fixedStress_contraction {yMin : ℝ}
    (hymin : 0 < yMin)
    (hAz_nonneg : 0 ≤ ⟪A_z (z₂ t), z₂ t⟫_ℝ)
    (hAζ_nonneg : 0 ≤ ⟪A_ζ (ζ₂ t), ζ₂ t⟫_ℝ)
    (hphys : PhysicalCoercivityCondition G D lam invM c_f φ₀ (fsCfc a₀ c_f) α F yMax yMin betaBMin)
    (hslide : ∀ τ ∈ Icc (0 : ℝ) t, ∀ᵐ x ∂μ,
      0 < b0 τ x → b0 τ x ≤ ‖y τ x‖ →
        yMin ≤ ‖y τ x‖ ∧ ‖y τ x‖ ≤ yMax ∧ eps τ x = 0) :
    (0 < 1 / (fsBeta invM α c_f φ₀ lam ^ 2 * lam ^ 2) ∧
      1 / (fsBeta invM α c_f φ₀ lam ^ 2 * lam ^ 2) < 1) ∧
    ((∫ τ in (0 : ℝ)..t, ‖volumetricStressRate α lam (dp₂ τ) (ddivU₂ τ)‖ ^ 2) +
        (∫ τ in (0 : ℝ)..t,
          ‖fractureStressRate (fsChi invM α c_f φ₀ lam a₀)
            (fsGammaC invM α c_f φ₀ lam a₀) (dpc₂ τ) (duN₂ τ)‖ ^ 2) ≤
      (1 / (fsBeta invM α c_f φ₀ lam ^ 2 * lam ^ 2)) *
        ((∫ τ in (0 : ℝ)..t, ‖volumetricStressRate α lam (dp₁ τ) (ddivU₁ τ)‖ ^ 2) +
          (∫ τ in (0 : ℝ)..t,
            ‖fractureStressRate (fsChi invM α c_f φ₀ lam a₀)
              (fsGammaC invM α c_f φ₀ lam a₀) (dpc₁ τ) (duN₁ τ)‖ ^ 2))) := by
  have hcoerc : CoercivityCondition G D lam invM c_f φ₀ (fsCfc a₀ c_f) α
      (contactBoundConst betaBMin yMin c 0 F yMax) :=
    (corollary1_physical_coercivity_iff hβmin.ne' hymin.ne' c).mp hphys
  have hslide' : ∀ τ ∈ Icc (0 : ℝ) t, ∀ᵐ x ∂μ,
      0 < b0 τ x → b0 τ x ≤ ‖y τ x‖ →
        yMin ≤ ‖y τ x‖ + eps τ x ∧ ‖y τ x‖ ≤ yMax ∧ -eps τ x ≤ 0 := by
    intro τ hτ
    filter_upwards [hslide τ hτ] with x hx hb hle
    obtain ⟨h1, h2, h0⟩ := hx hb hle
    rw [h0, add_zero, neg_zero]
    exact ⟨h1, h2, le_rfl⟩
  have hthm := theorem1_fixedStress_contraction hG hlam hα hstor ha₀ hcf ht hc hF hβmin hymax0
    A_z hAz_symm A_ζ hAζ_symm hz₀ hζ₀ hdz hdζ hmass hdarcy hfmass hfdarcy helast hkorn
    hβ hstick hN hT hi_dp₂ hi_dz₂ hi_dpc₂ hi_dζ₂ hi_dσv₁ hi_dσf₁ hi_frac_cross
    hi_duN₂ hi_duT₂ hi_ddivU₂ hi_mat_cross hi_frac_elast hi_contact
    hymin le_rfl hAz_nonneg hAζ_nonneg hcoerc hslide'
  exact ⟨hthm.1, hthm.2.2⟩

end CoupledStep

end Contraction

/-! ### 5. Inductive Geometric Energy Decay and Strong Convergence in Complete Spaces -/

section IterativeConvergence

variable {HΩ HC HJ : Type*}
  [NormedAddCommGroup HΩ] [InnerProductSpace ℝ HΩ]
  [NormedAddCommGroup HC] [InnerProductSpace ℝ HC]
  [NormedAddCommGroup HJ]

/-- Inductive geometric decay of the combined matrix and fracture volumetric stress increment
energies under the fixed-stress contraction factor `q = 1 / (β^2 λ^2)`. -/
theorem theorem1_geometric_energy_decay
    {invM α c_f φ₀ lam a₀ : ℝ}
    (hlam : 0 < lam) (hα : 0 < α) (hstor : 0 < invM + c_f * φ₀)
    {dp ddivU : ℕ → HΩ} {dpc duN : ℕ → HC}
    (hstep : ∀ k : ℕ,
      ‖volumetricStressRate α lam (dp (k + 2)) (ddivU (k + 2)) -
          volumetricStressRate α lam (dp (k + 1)) (ddivU (k + 1))‖ ^ 2 +
        ‖fractureStressRate (fsChi invM α c_f φ₀ lam a₀)
            (fsGammaC invM α c_f φ₀ lam a₀) (dpc (k + 2)) (duN (k + 2)) -
          fractureStressRate (fsChi invM α c_f φ₀ lam a₀)
            (fsGammaC invM α c_f φ₀ lam a₀) (dpc (k + 1)) (duN (k + 1))‖ ^ 2 ≤
      (1 / (fsBeta invM α c_f φ₀ lam ^ 2 * lam ^ 2)) *
        (‖volumetricStressRate α lam (dp (k + 1)) (ddivU (k + 1)) -
            volumetricStressRate α lam (dp k) (ddivU k)‖ ^ 2 +
          ‖fractureStressRate (fsChi invM α c_f φ₀ lam a₀)
              (fsGammaC invM α c_f φ₀ lam a₀) (dpc (k + 1)) (duN (k + 1)) -
            fractureStressRate (fsChi invM α c_f φ₀ lam a₀)
              (fsGammaC invM α c_f φ₀ lam a₀) (dpc k) (duN k)‖ ^ 2))
    (k : ℕ) :
    ‖volumetricStressRate α lam (dp (k + 1)) (ddivU (k + 1)) -
        volumetricStressRate α lam (dp k) (ddivU k)‖ ^ 2 +
      ‖fractureStressRate (fsChi invM α c_f φ₀ lam a₀)
          (fsGammaC invM α c_f φ₀ lam a₀) (dpc (k + 1)) (duN (k + 1)) -
        fractureStressRate (fsChi invM α c_f φ₀ lam a₀)
          (fsGammaC invM α c_f φ₀ lam a₀) (dpc k) (duN k)‖ ^ 2 ≤
    (1 / (fsBeta invM α c_f φ₀ lam ^ 2 * lam ^ 2)) ^ k *
      (‖volumetricStressRate α lam (dp 1) (ddivU 1) -
          volumetricStressRate α lam (dp 0) (ddivU 0)‖ ^ 2 +
        ‖fractureStressRate (fsChi invM α c_f φ₀ lam a₀)
            (fsGammaC invM α c_f φ₀ lam a₀) (dpc 1) (duN 1) -
          fractureStressRate (fsChi invM α c_f φ₀ lam a₀)
            (fsGammaC invM α c_f φ₀ lam a₀) (dpc 0) (duN 0)‖ ^ 2) := by
  set q : ℝ := 1 / (fsBeta invM α c_f φ₀ lam ^ 2 * lam ^ 2)
  have hq_nonneg : 0 ≤ q := (inv_fsBeta_sq_lam_sq_lt_one hlam hα hstor).1.le
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ ≤ q * _ := hstep k
      _ ≤ q * (q ^ k * _) := mul_le_mul_of_nonneg_left ih hq_nonneg
      _ = q ^ (k + 1) * _ := by ring

/-- Strong geometric convergence of the fixed-stress iterates in complete spaces: when the
one-step contraction inequality controls the matrix volumetric stress rate `σv`, fracture stress
rate `σf`, divergence rate `ddivU`, and (with strict coercivity `0 < c_jump`) displacement jump
rate `du`, all four sequences are Cauchy and converge geometrically with ratio
`r = 1 / (β λ) ∈ (0, 1)` to limits in their respective complete spaces. -/
theorem theorem1_iterative_convergence
    [CompleteSpace HΩ] [CompleteSpace HC] [CompleteSpace HJ]
    {invM α c_f φ₀ lam a₀ c_jump : ℝ}
    (hlam : 0 < lam) (hα : 0 < α) (hstor : 0 < invM + c_f * φ₀) (hjump : 0 < c_jump)
    {dp ddivU : ℕ → HΩ} {dpc duN : ℕ → HC} {du : ℕ → HJ}
    (hstep : ∀ k : ℕ,
      ‖volumetricStressRate α lam (dp (k + 2)) (ddivU (k + 2)) -
          volumetricStressRate α lam (dp (k + 1)) (ddivU (k + 1))‖ ^ 2 +
        ‖fractureStressRate (fsChi invM α c_f φ₀ lam a₀)
            (fsGammaC invM α c_f φ₀ lam a₀) (dpc (k + 2)) (duN (k + 2)) -
          fractureStressRate (fsChi invM α c_f φ₀ lam a₀)
            (fsGammaC invM α c_f φ₀ lam a₀) (dpc (k + 1)) (duN (k + 1))‖ ^ 2 +
        lam ^ 2 * ‖ddivU (k + 2) - ddivU (k + 1)‖ ^ 2 +
        c_jump * ‖du (k + 2) - du (k + 1)‖ ^ 2 ≤
      (1 / (fsBeta invM α c_f φ₀ lam ^ 2 * lam ^ 2)) *
        (‖volumetricStressRate α lam (dp (k + 1)) (ddivU (k + 1)) -
            volumetricStressRate α lam (dp k) (ddivU k)‖ ^ 2 +
          ‖fractureStressRate (fsChi invM α c_f φ₀ lam a₀)
              (fsGammaC invM α c_f φ₀ lam a₀) (dpc (k + 1)) (duN (k + 1)) -
            fractureStressRate (fsChi invM α c_f φ₀ lam a₀)
              (fsGammaC invM α c_f φ₀ lam a₀) (dpc k) (duN k)‖ ^ 2)) :
    let σv : ℕ → HΩ := fun k ↦ volumetricStressRate α lam (dp k) (ddivU k)
    let σf : ℕ → HC := fun k ↦
      fractureStressRate (fsChi invM α c_f φ₀ lam a₀)
        (fsGammaC invM α c_f φ₀ lam a₀) (dpc k) (duN k)
    let r : ℝ := 1 / (fsBeta invM α c_f φ₀ lam * lam)
    let E₀ : ℝ := Real.sqrt (‖σv 1 - σv 0‖ ^ 2 + ‖σf 1 - σf 0‖ ^ 2)
    (0 < r ∧ r < 1) ∧
    CauchySeq σv ∧ CauchySeq σf ∧ CauchySeq ddivU ∧ CauchySeq du ∧
    (∃ σv_lim : HΩ, Tendsto σv atTop (𝓝 σv_lim) ∧
      ∀ k, ‖σv k - σv_lim‖ ≤ E₀ * r ^ k / (1 - r)) ∧
    (∃ σf_lim : HC, Tendsto σf atTop (𝓝 σf_lim) ∧
      ∀ k, ‖σf k - σf_lim‖ ≤ E₀ * r ^ k / (1 - r)) ∧
    (∃ ddivU_lim : HΩ, Tendsto ddivU atTop (𝓝 ddivU_lim) ∧
      ∀ k, ‖ddivU k - ddivU_lim‖ ≤ max ‖ddivU 0 - ddivU 1‖ (E₀ / lam) * r ^ k / (1 - r)) ∧
    (∃ du_lim : HJ, Tendsto du atTop (𝓝 du_lim) ∧
      ∀ k, ‖du k - du_lim‖ ≤
        max ‖du 0 - du 1‖ (E₀ / Real.sqrt c_jump) * r ^ k / (1 - r)) := by
  intro σv σf r E₀
  have h1lt : 1 < lam * fsBeta invM α c_f φ₀ lam := one_lt_lam_mul_fsBeta hlam hα hstor
  have hβlam_pos : 0 < fsBeta invM α c_f φ₀ lam * lam := by linarith
  have hr_pos : 0 < r := one_div_pos.mpr hβlam_pos
  have hr_lt : r < 1 := (div_lt_one hβlam_pos).mpr (by linarith)
  have hq_eq : 1 / (fsBeta invM α c_f φ₀ lam ^ 2 * lam ^ 2) = r ^ 2 := by
    dsimp only [r]
    ring
  have hE0_nonneg : 0 ≤ E₀ := Real.sqrt_nonneg _
  have hE0_sq : E₀ ^ 2 = ‖σv 1 - σv 0‖ ^ 2 + ‖σf 1 - σf 0‖ ^ 2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hstep_stress : ∀ k : ℕ,
      ‖σv (k + 2) - σv (k + 1)‖ ^ 2 + ‖σf (k + 2) - σf (k + 1)‖ ^ 2 ≤
        (1 / (fsBeta invM α c_f φ₀ lam ^ 2 * lam ^ 2)) *
          (‖σv (k + 1) - σv k‖ ^ 2 + ‖σf (k + 1) - σf k‖ ^ 2) := by
    intro k
    have hk := hstep k
    have hdiv : 0 ≤ lam ^ 2 * ‖ddivU (k + 2) - ddivU (k + 1)‖ ^ 2 := by positivity
    have hdu : 0 ≤ c_jump * ‖du (k + 2) - du (k + 1)‖ ^ 2 :=
      mul_nonneg hjump.le (sq_nonneg _)
    linarith
  have hdecay : ∀ k : ℕ,
      ‖σv (k + 1) - σv k‖ ^ 2 + ‖σf (k + 1) - σf k‖ ^ 2 ≤ (E₀ * r ^ k) ^ 2 := by
    intro k
    have hd := theorem1_geometric_energy_decay hlam hα hstor hstep_stress k
    rw [hq_eq, ← hE0_sq] at hd
    have heq : (r ^ 2) ^ k * E₀ ^ 2 = (E₀ * r ^ k) ^ 2 := by ring
    linarith
  have hdist_σv : ∀ k : ℕ, dist (σv k) (σv (k + 1)) ≤ E₀ * r ^ k := by
    intro k
    rw [dist_eq_norm, norm_sub_rev]
    have hsq : ‖σv (k + 1) - σv k‖ ^ 2 ≤ (E₀ * r ^ k) ^ 2 := by
      have := hdecay k
      nlinarith [sq_nonneg ‖σf (k + 1) - σf k‖]
    exact le_of_sq_le_sq hsq (mul_nonneg hE0_nonneg (pow_nonneg hr_pos.le k))
  have hdist_σf : ∀ k : ℕ, dist (σf k) (σf (k + 1)) ≤ E₀ * r ^ k := by
    intro k
    rw [dist_eq_norm, norm_sub_rev]
    have hsq : ‖σf (k + 1) - σf k‖ ^ 2 ≤ (E₀ * r ^ k) ^ 2 := by
      have := hdecay k
      nlinarith [sq_nonneg ‖σv (k + 1) - σv k‖]
    exact le_of_sq_le_sq hsq (mul_nonneg hE0_nonneg (pow_nonneg hr_pos.le k))
  have hdist_div : ∀ k : ℕ,
      dist (ddivU k) (ddivU (k + 1)) ≤ max ‖ddivU 0 - ddivU 1‖ (E₀ / lam) * r ^ k := by
    intro k
    cases k with
    | zero =>
      rw [pow_zero, mul_one, dist_eq_norm]
      exact le_max_left _ _
    | succ m =>
      rw [dist_eq_norm, norm_sub_rev]
      have hk := hstep m
      have hdm := hdecay m
      have hlam_sq : lam ^ 2 * ‖ddivU (m + 2) - ddivU (m + 1)‖ ^ 2 ≤
          r ^ 2 * (E₀ * r ^ m) ^ 2 := by
        rw [hq_eq] at hk
        have hnonneg_stress :
            0 ≤ ‖σv (m + 2) - σv (m + 1)‖ ^ 2 + ‖σf (m + 2) - σf (m + 1)‖ ^ 2 := by positivity
        have hnonneg_du : 0 ≤ c_jump * ‖du (m + 2) - du (m + 1)‖ ^ 2 :=
          mul_nonneg hjump.le (sq_nonneg _)
        have hmul : r ^ 2 * (‖σv (m + 1) - σv m‖ ^ 2 + ‖σf (m + 1) - σf m‖ ^ 2) ≤
            r ^ 2 * (E₀ * r ^ m) ^ 2 :=
          mul_le_mul_of_nonneg_left hdm (sq_nonneg r)
        linarith
      have hsq : ‖ddivU (m + 2) - ddivU (m + 1)‖ ^ 2 ≤ (E₀ / lam * r ^ (m + 1)) ^ 2 := by
        have hrew : (E₀ / lam * r ^ (m + 1)) ^ 2 = r ^ 2 * (E₀ * r ^ m) ^ 2 / lam ^ 2 := by
          rw [pow_succ']
          ring
        rw [hrew, le_div_iff₀' (sq_pos_of_pos hlam)]
        exact hlam_sq
      have hbound : ‖ddivU (m + 2) - ddivU (m + 1)‖ ≤ E₀ / lam * r ^ (m + 1) :=
        le_of_sq_le_sq hsq (mul_nonneg (div_nonneg hE0_nonneg hlam.le) (pow_nonneg hr_pos.le _))
      exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hr_pos.le _))
  have hdist_du : ∀ k : ℕ,
      dist (du k) (du (k + 1)) ≤ max ‖du 0 - du 1‖ (E₀ / Real.sqrt c_jump) * r ^ k := by
    intro k
    cases k with
    | zero =>
      rw [pow_zero, mul_one, dist_eq_norm]
      exact le_max_left _ _
    | succ m =>
      rw [dist_eq_norm, norm_sub_rev]
      have hk := hstep m
      have hdm := hdecay m
      have hc_sq : c_jump * ‖du (m + 2) - du (m + 1)‖ ^ 2 ≤ r ^ 2 * (E₀ * r ^ m) ^ 2 := by
        rw [hq_eq] at hk
        have hnonneg_stress :
            0 ≤ ‖σv (m + 2) - σv (m + 1)‖ ^ 2 + ‖σf (m + 2) - σf (m + 1)‖ ^ 2 := by positivity
        have hnonneg_div : 0 ≤ lam ^ 2 * ‖ddivU (m + 2) - ddivU (m + 1)‖ ^ 2 := by positivity
        have hmul : r ^ 2 * (‖σv (m + 1) - σv m‖ ^ 2 + ‖σf (m + 1) - σf m‖ ^ 2) ≤
            r ^ 2 * (E₀ * r ^ m) ^ 2 :=
          mul_le_mul_of_nonneg_left hdm (sq_nonneg r)
        linarith
      have hsqrt_pos : 0 < Real.sqrt c_jump := Real.sqrt_pos.mpr hjump
      have hsq : ‖du (m + 2) - du (m + 1)‖ ^ 2 ≤ (E₀ / Real.sqrt c_jump * r ^ (m + 1)) ^ 2 := by
        have hrew :
            (E₀ / Real.sqrt c_jump * r ^ (m + 1)) ^ 2 = r ^ 2 * (E₀ * r ^ m) ^ 2 / c_jump := by
          have hsqc : Real.sqrt c_jump ^ 2 = c_jump := Real.sq_sqrt hjump.le
          rw [mul_pow, div_pow, hsqc, pow_succ']
          ring
        rw [hrew, le_div_iff₀' hjump]
        exact hc_sq
      have hbound : ‖du (m + 2) - du (m + 1)‖ ≤ E₀ / Real.sqrt c_jump * r ^ (m + 1) :=
        le_of_sq_le_sq hsq
          (mul_nonneg (div_nonneg hE0_nonneg hsqrt_pos.le) (pow_nonneg hr_pos.le _))
      exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hr_pos.le _))
  have hcauchy_σv : CauchySeq σv := cauchySeq_of_le_geometric r E₀ hr_lt hdist_σv
  have hcauchy_σf : CauchySeq σf := cauchySeq_of_le_geometric r E₀ hr_lt hdist_σf
  have hcauchy_div : CauchySeq ddivU :=
    cauchySeq_of_le_geometric r (max ‖ddivU 0 - ddivU 1‖ (E₀ / lam)) hr_lt hdist_div
  have hcauchy_du : CauchySeq du :=
    cauchySeq_of_le_geometric r (max ‖du 0 - du 1‖ (E₀ / Real.sqrt c_jump)) hr_lt hdist_du
  obtain ⟨σv_lim, hσv_lim⟩ := cauchySeq_tendsto_of_complete hcauchy_σv
  obtain ⟨σf_lim, hσf_lim⟩ := cauchySeq_tendsto_of_complete hcauchy_σf
  obtain ⟨div_lim, hdiv_lim⟩ := cauchySeq_tendsto_of_complete hcauchy_div
  obtain ⟨du_lim, hdu_lim⟩ := cauchySeq_tendsto_of_complete hcauchy_du
  refine ⟨⟨hr_pos, hr_lt⟩, hcauchy_σv, hcauchy_σf, hcauchy_div, hcauchy_du,
    ⟨σv_lim, hσv_lim, fun k ↦ ?_⟩,
    ⟨σf_lim, hσf_lim, fun k ↦ ?_⟩,
    ⟨div_lim, hdiv_lim, fun k ↦ ?_⟩,
    ⟨du_lim, hdu_lim, fun k ↦ ?_⟩⟩
  · simpa only [dist_eq_norm] using dist_le_of_le_geometric_of_tendsto r E₀ hr_lt hdist_σv hσv_lim k
  · simpa only [dist_eq_norm] using dist_le_of_le_geometric_of_tendsto r E₀ hr_lt hdist_σf hσf_lim k
  · simpa only [dist_eq_norm] using
      dist_le_of_le_geometric_of_tendsto r _ hr_lt hdist_div hdiv_lim k
  · simpa only [dist_eq_norm] using
      dist_le_of_le_geometric_of_tendsto r _ hr_lt hdist_du hdu_lim k

end IterativeConvergence

/-! ### 6. Joint `[Nontrivial]` Verification Witness -/

section Witness

/-- Joint non-vacuity witness on `[Nontrivial]` carriers (`C = ℝ` with nontrivial finite measure
`μ = Measure.dirac 0`, tangential space `EuclideanSpace ℝ (Fin 2)`, and active sliding contact
state with Barton–Bandis normal compliance): simultaneously satisfies all physical positivity,
PDE, Korn–trace, linearized normal and tangential complementarity, zero-mismatch sliding, and
physical coercivity hypotheses of `Poromechanics.theorem1_fixedStress_contraction` and
`Poromechanics.corollary1_fixedStress_contraction` with strictly nonzero fields. -/
theorem exists_joint_theorem1_contraction_witness :
    let μ : Measure ℝ := Measure.dirac 0
    ∃ (invM α c_f φ₀ lam a₀ G D t c F duMax kn betaBMin yMin yMax : ℝ)
      (A_z : ℝ →L[ℝ] ℝ) (A_ζ : ℝ →L[ℝ] ℝ)
      (dp₂ ddivU₂ divZ₂ dp₁ ddivU₁ z₂ dz₂ ζ₂ dζ₂ epsNormSq : ℝ → ℝ)
      (dpc₂ duN₂ dpc₁ duN₁ divZeta₂ jumpZ₂ dlamN₂ : ℝ → Lp ℝ 2 μ)
      (duT₂ dlamT₂ : ℝ → Lp (EuclideanSpace ℝ (Fin 2)) 2 μ)
      (lamN0 : ℝ → ℝ → ℝ)
      (lamT0 uT0 : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)),
      0 < G ∧ 0 < D ∧ 0 < lam ∧ 0 < α ∧ 0 < invM + c_f * φ₀ ∧ 0 < a₀ ∧ 0 < c_f ∧ 0 < t ∧
      0 < c ∧ 0 < F ∧ 0 < duMax ∧ 0 < kn ∧ 0 < betaBMin ∧ 0 < yMin ∧ 0 < yMax ∧
      (∀ u v, ⟪A_z u, v⟫_ℝ = ⟪u, A_z v⟫_ℝ) ∧
      (∀ u v, ⟪A_ζ u, v⟫_ℝ = ⟪u, A_ζ v⟫_ℝ) ∧
      0 ≤ ⟪A_z (z₂ t), z₂ t⟫_ℝ ∧
      0 ≤ ⟪A_ζ (ζ₂ t), ζ₂ t⟫_ℝ ∧
      PhysicalCoercivityCondition G D lam invM c_f φ₀ (fsCfc a₀ c_f) α F yMax yMin betaBMin ∧
      z₂ 0 = 0 ∧ ζ₂ 0 = 0 ∧
      (∀ τ ∈ Icc (0 : ℝ) t, HasDerivAt z₂ (dz₂ τ) τ) ∧
      (∀ τ ∈ Icc (0 : ℝ) t, HasDerivAt ζ₂ (dζ₂ τ) τ) ∧
      (∀ τ ∈ Icc (0 : ℝ) t,
        α ^ 2 * fsBeta invM α c_f φ₀ lam * ‖dp₂ τ‖ ^ 2 + ⟪divZ₂ τ, dp₂ τ⟫_ℝ =
          (α / lam) * ⟪volumetricStressRate α lam (dp₁ τ) (ddivU₁ τ), dp₂ τ⟫_ℝ) ∧
      (∀ τ ∈ Icc (0 : ℝ) t,
        ⟪A_z (dz₂ τ), z₂ τ⟫_ℝ = ⟪dp₂ τ, divZ₂ τ⟫_ℝ - ⟪dpc₂ τ, jumpZ₂ τ⟫_ℝ) ∧
      (∀ τ ∈ Icc (0 : ℝ) t,
        fsBetaC invM α c_f φ₀ lam a₀ * ‖dpc₂ τ‖ ^ 2 +
            (1 / 12) * ⟪divZeta₂ τ, dpc₂ τ⟫_ℝ - ⟪jumpZ₂ τ, dpc₂ τ⟫_ℝ =
          ⟪fsGammaC invM α c_f φ₀ lam a₀ • dpc₁ τ - duN₁ τ, dpc₂ τ⟫_ℝ) ∧
      (∀ τ ∈ Icc (0 : ℝ) t,
        ⟪A_ζ (dζ₂ τ), ζ₂ τ⟫_ℝ = ⟪dpc₂ τ, divZeta₂ τ⟫_ℝ) ∧
      (∀ τ ∈ Icc (0 : ℝ) t,
        2 * G * epsNormSq τ + lam * ‖ddivU₂ τ‖ ^ 2 - α * ⟪dp₂ τ, ddivU₂ τ⟫_ℝ -
          ⟪dpc₂ τ, duN₂ τ⟫_ℝ -
          (∫ x, (dlamN₂ τ x * duN₂ τ x + ⟪dlamT₂ τ x, duT₂ τ x⟫_ℝ) ∂μ) = 0) ∧
      (∀ τ ∈ Icc (0 : ℝ) t, D * (‖duN₂ τ‖ ^ 2 + ‖duT₂ τ‖ ^ 2) ≤ epsNormSq τ) ∧
      (∀ τ ∈ Icc (0 : ℝ) t, ∀ᵐ x ∂μ,
        betaBMin ≤ Elasticity.bartonBandisCompliance duMax kn (lamN0 τ x)) ∧
      (∀ τ ∈ Icc (0 : ℝ) t, ∀ᵐ x ∂μ,
        ‖contactAuxY c (lamT0 τ x) (uT0 τ x)‖ < -F * lamN0 τ x → uT0 τ x = 0) ∧
      (∀ τ ∈ Icc (0 : ℝ) t, ∀ᵐ x ∂μ,
        0 < -F * lamN0 τ x → -F * lamN0 τ x ≤ ‖contactAuxY c (lamT0 τ x) (uT0 τ x)‖ →
          yMin ≤ ‖contactAuxY c (lamT0 τ x) (uT0 τ x)‖ ∧
            ‖contactAuxY c (lamT0 τ x) (uT0 τ x)‖ ≤ yMax ∧
            coulombMismatch F (lamN0 τ x) (lamT0 τ x) = 0) ∧
      (∀ τ ∈ Icc (0 : ℝ) t, ∀ᵐ x ∂μ,
        linearizedNormalComp c (Elasticity.bartonBandisCompliance duMax kn (lamN0 τ x)) True
          (dlamN₂ τ x) (duN₂ τ x) = 0) ∧
      (∀ τ ∈ Icc (0 : ℝ) t, ∀ᵐ x ∂μ,
        linearizedTangentialComp c F (-F * lamN0 τ x)
          (coulombMismatch F (lamN0 τ x) (lamT0 τ x))
          (contactAuxY c (lamT0 τ x) (uT0 τ x)) (uT0 τ x)
          (dlamT₂ τ x) (duT₂ τ x) (dlamN₂ τ x) = 0) ∧
      dp₂ t ≠ 0 ∧ duN₂ t ≠ 0 ∧ duT₂ t ≠ 0 ∧ dlamN₂ t ≠ 0 ∧ dlamT₂ t ≠ 0 := by
  intro μ
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he1 : ‖e1‖ = 1 := by simp [e1]
  have hμuniv : μ Set.univ ≠ ⊤ := by simp [μ]
  let mkR : ℝ → Lp ℝ 2 μ := fun a ↦ indicatorConstLp 2 MeasurableSet.univ hμuniv a
  let mkE : EuclideanSpace ℝ (Fin 2) → Lp (EuclideanSpace ℝ (Fin 2)) 2 μ :=
    fun v ↦ indicatorConstLp 2 MeasurableSet.univ hμuniv v
  have hmkR_inner : ∀ a b : ℝ, ⟪mkR a, mkR b⟫_ℝ = a * b := fun a b ↦ by
    dsimp only [mkR]
    rw [L2.inner_indicatorConstLp_indicatorConstLp MeasurableSet.univ MeasurableSet.univ]
    simp [μ, mul_comm]
  have hmkR_norm_sq : ∀ a : ℝ, ‖mkR a‖ ^ 2 = a ^ 2 := fun a ↦ by
    rw [← real_inner_self_eq_norm_sq, hmkR_inner, sq]
  have hmkE_inner : ∀ u v : EuclideanSpace ℝ (Fin 2), ⟪mkE u, mkE v⟫_ℝ = ⟪u, v⟫_ℝ := fun u v ↦ by
    dsimp only [mkE]
    rw [L2.inner_indicatorConstLp_indicatorConstLp MeasurableSet.univ MeasurableSet.univ]
    simp [μ]
  have hmkE_norm_sq : ∀ v : EuclideanSpace ℝ (Fin 2), ‖mkE v‖ ^ 2 = ‖v‖ ^ 2 := fun v ↦ by
    rw [← real_inner_self_eq_norm_sq, hmkE_inner, real_inner_self_eq_norm_sq]
  have hmkR_ae : ∀ a : ℝ, ∀ᵐ x ∂μ, mkR a x = a := fun a ↦ by
    filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := μ) (hs := MeasurableSet.univ)
      (hμs := hμuniv) (c := a)] with x hx
    rw [show mkR a x = indicatorConstLp 2 MeasurableSet.univ hμuniv a x from rfl, hx]; simp
  have hmkE_ae : ∀ v : EuclideanSpace ℝ (Fin 2), ∀ᵐ x ∂μ, mkE v x = v := fun v ↦ by
    filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := μ) (hs := MeasurableSet.univ)
      (hμs := hμuniv) (c := v)] with x hx
    rw [show mkE v x = indicatorConstLp 2 MeasurableSet.univ hμuniv v x from rfl, hx]; simp
  have hy_eq : contactAuxY 1 ((2 : ℝ) • e1) e1 = (3 : ℝ) • e1 := by
    rw [contactAuxY_def, ← add_smul]; norm_num
  have hy_norm : ‖contactAuxY 1 ((2 : ℝ) • e1) e1‖ = 3 := by
    rw [hy_eq, norm_smul, he1]; norm_num
  have heps_eq : coulombMismatch 1 (-2) ((2 : ℝ) • e1) = 0 := by
    rw [coulombMismatch_def, norm_smul, he1]; norm_num
  have hβ_eq : Elasticity.bartonBandisCompliance 2 1 (-2) = 1 / 4 := by
    rw [Elasticity.bartonBandisCompliance_def]; norm_num
  refine ⟨1, 1, 1, 1, 1, 1, 5, 1, 1, 1, 1, 2, 1, 1 / 4, 3, 3,
    ContinuousLinearMap.id ℝ ℝ, ContinuousLinearMap.id ℝ ℝ,
    (fun _ ↦ 1), (fun _ ↦ 1), (fun τ ↦ τ), (fun τ ↦ 3 + τ), (fun _ ↦ 0),
    (fun τ ↦ τ), (fun _ ↦ 1), (fun τ ↦ τ), (fun _ ↦ 1), (fun _ ↦ 2),
    (fun _ ↦ mkR 12), (fun _ ↦ mkR 1), (fun τ ↦ mkR (36 + τ / 72)), (fun _ ↦ mkR 0),
    (fun τ ↦ mkR (τ / 12)), (fun _ ↦ mkR 0), (fun _ ↦ mkR 4),
    (fun _ ↦ mkE e1), (fun _ ↦ mkE ((4 : ℝ) • e1)),
    (fun _ _ ↦ -2), (fun _ _ ↦ (2 : ℝ) • e1), (fun _ _ ↦ e1), ?_⟩
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, fun _ _ ↦ by simp [mul_comm], fun _ _ ↦ by simp [mul_comm],
    by simp, by simp, by rw [physicalCoercivityCondition_iff, fsCfc_def]; norm_num,
    rfl, rfl, fun τ _ ↦ hasDerivAt_id τ, fun τ _ ↦ hasDerivAt_id τ, ?_, ?_, ?_, ?_, ?_, ?_,
    fun _ _ ↦ Eventually.of_forall fun _ ↦ by rw [hβ_eq],
    fun _ _ ↦ Eventually.of_forall fun _ hlt ↦ by rw [hy_norm] at hlt; norm_num at hlt,
    fun _ _ ↦ Eventually.of_forall fun _ _ _ ↦ by
      rw [hy_norm, heps_eq]; exact ⟨le_rfl, le_rfl, rfl⟩,
    ?_, ?_, by norm_num, ?_, ?_, ?_, ?_⟩
  · intro τ _
    simp only [fsBeta_eq, volumetricStressRate_def, Real.norm_eq_abs, abs_one,
      RCLike.inner_apply, conj_trivial, smul_eq_mul]; ring
  · intro τ _
    rw [hmkR_inner]; simp only [ContinuousLinearMap.id_apply, RCLike.inner_apply, conj_trivial]
    ring
  · intro τ _
    rw [hmkR_norm_sq, hmkR_inner, hmkR_inner, inner_sub_left, real_inner_smul_left,
      hmkR_inner, hmkR_inner]
    simp only [fsBetaC_eq, fsGammaC_eq]; ring
  · intro τ _
    rw [hmkR_inner]; simp only [ContinuousLinearMap.id_apply, RCLike.inner_apply, conj_trivial]
    ring
  · intro τ _
    have hpair : ∫ x, (mkR 4 x * mkR 1 x + ⟪mkE ((4 : ℝ) • e1) x, mkE e1 x⟫_ℝ) ∂μ = 8 := by
      have hae : (fun x ↦ mkR 4 x * mkR 1 x + ⟪mkE ((4 : ℝ) • e1) x, mkE e1 x⟫_ℝ) =ᵐ[μ]
          fun _ ↦ (8 : ℝ) := by
        filter_upwards [hmkR_ae 4, hmkR_ae 1, hmkE_ae ((4 : ℝ) • e1), hmkE_ae e1] with
          x h4 h1 h4e h1e
        rw [h4, h1, h4e, h1e, real_inner_smul_left, real_inner_self_eq_norm_sq, he1]; norm_num
      rw [integral_congr_ae hae, integral_const]; simp [μ]
    rw [hmkR_inner, hpair]
    simp only [Real.norm_eq_abs, abs_one, RCLike.inner_apply, conj_trivial]; norm_num
  · intro τ _; rw [hmkR_norm_sq, hmkE_norm_sq, he1]; norm_num
  · intro τ _
    filter_upwards [hmkR_ae 4, hmkR_ae 1] with x h4 h1
    rw [h4, h1, hβ_eq, linearizedNormalComp_true]; norm_num
  · intro τ _
    filter_upwards [hmkR_ae 4, hmkE_ae ((4 : ℝ) • e1), hmkE_ae e1] with x h4 h4e h1e
    rw [h4, h4e, h1e, linearizedTangentialComp_of_le (by norm_num) (by rw [hy_norm]; norm_num),
      hy_norm, heps_eq, hy_eq]
    simp only [mul_zero, zero_smul, zero_add, add_zero, smul_smul]; norm_num
  · intro h; have := congrArg (fun f : Lp ℝ 2 μ ↦ ‖f‖ ^ 2) h; rw [hmkR_norm_sq] at this
    norm_num at this
  · intro h; have := congrArg (fun f : Lp (EuclideanSpace ℝ (Fin 2)) 2 μ ↦ ‖f‖ ^ 2) h
    rw [hmkE_norm_sq, he1] at this; norm_num at this
  · intro h; have := congrArg (fun f : Lp ℝ 2 μ ↦ ‖f‖ ^ 2) h; rw [hmkR_norm_sq] at this
    norm_num at this
  · intro h; have := congrArg (fun f : Lp (EuclideanSpace ℝ (Fin 2)) 2 μ ↦ ‖f‖ ^ 2) h
    rw [hmkE_norm_sq, norm_smul, he1] at this; norm_num at this

end Witness

end Papers.arxiv_2501_07441.Poromechanics
