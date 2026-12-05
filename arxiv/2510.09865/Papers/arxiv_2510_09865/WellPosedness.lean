module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fredy Maglorio Sobrado Suárez, Gilson Tumelero, Jackson Luchesi, Marieli Musial Tumelero, and
Santos Richard Wieller Sanguino Bejarano, "Analyticity for Double Wall Carbon Nanotubes Modeled as
Timoshenko Beams with Kelvin-Voigt and Intermediate Damping", arXiv:2510.09865 (v1),
https://arxiv.org/abs/2510.09865v1. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2510_09865.Operator
public import PaperLib.Analysis.SectorialCalculus.IteratedOrbit
public import TauCeti.Analysis.Semigroups.CauchyProblem.Basic

import TauCeti.Analysis.Semigroups.CauchyProblem.Uniqueness
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Lax–Milgram Resolvent Solvability, Semigroup Generation, and Cauchy Regularity for DWCNTs

Formalizes the potential Hilbert space, Lax–Milgram variational solvability, elliptic regularity
and surjectivity of $\mathbb{B}$, $0 \in \rho(\mathbb{B})$, $C_0$-contraction semigroup
generation, mild and classical Cauchy well-posedness, the exact energy-dissipation derivative
law, and higher-order regularity in iterated domains $\mathrm{dom}(\mathbb{B}^k)$ for the coupled
Double-Wall Carbon Nanotube (DWCNT) Timoshenko system under standard Lean axioms.

## Main declarations

* Potential space and Lax–Milgram: `potentialSubspace`, `PotentialSpace`, `PotentialSpace.mk'`,
  `PotentialSpace.inner_eq`, `PotentialSpace.norm_sq_eq`, `PotentialSpace.instCompleteSpace`,
  `laxMilgramLinear`, `laxMilgramFunctional`, `laxMilgramFunctional_apply`,
  `exists_norm_laxMilgramFunctional_le`, `existsUnique_potential_laxMilgram`.
* Resolvent at zero and generation: `dwcntOperator_surjective`,
  `exists_norm_sq_le_dwcntOperator`, `zero_mem_resolventSet_dwcntOperator`, `dwcntSemigroup`,
  `isComplexLinear_dwcntSemigroup`, `complexGenerator_dwcntSemigroup`, `generator_dwcntSemigroup`.
* Cauchy well-posedness, energy decay, and regularity: `dwcntSemigroup_isMildSolution`,
  `exists_unique_mildSolution_dwcnt`, `dwcntSemigroup_mem_domainPow`, `dwcntSemigroup_mem_domain`,
  `dwcntSemigroup_isClassicalSolution`, `hasDerivWithinAt_totalEnergy_dwcntSemigroup`,
  `antitoneOn_totalEnergy_dwcntSemigroup`, `totalEnergy_dwcntSemigroup_le`,
  `dwcntSemigroup_iteratedDomain_contDiffOn`, `dwcntSemigroup_contDiffOn`,
  `physical_dwcnt_wellPosedness_witness`.

## Source correspondence

* `NanoarXiv10102025.tex` (`arXiv:2510.09865v1`), Section 2
  (Cauchy regularity theorem following `\label{TLiuZ}`) and Section 3: `\label{Energia01}`,
  `\label{pv 1}`–`\label{pv 2}`,
  `\label{pvf 1}`–`\label{pvf 4}`, `\label{lax-milgran}`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_09865

open Filter IntervalLaplacian Set TauCeti.Semigroups Topology
open scoped BigOperators InnerProductSpace LinearPMap Real

/-! ### 1. Potential Space and Lax–Milgram Variational Solvability -/

private lemma re_inner_sub_swap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x y : E) : (⟪x, y⟫_ℂ - ⟪y, x⟫_ℂ).re = 0 := by
  rw [Complex.sub_re, ← inner_conj_symm x y, Complex.conj_re, sub_self]

private lemma re_inner_self_eq_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x : E) : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm

/-- Closed zero-velocity potential configuration submodule of `EnergyPhaseSpace p`, canonically
isomorphic to $[\mathrm{dom}(A^{1/2}) \times \mathrm{dom}(A_*^{1/2})]^2$. -/
def potentialSubspace (p : NanotubeCoefficients) : Submodule ℂ (EnergyPhaseSpace p) where
  carrier := {U | U.uDot = 0 ∧ U.vDot = 0 ∧ U.yDot = 0 ∧ U.zDot = 0}
  zero_mem' := ⟨zero_uDot, zero_vDot, zero_yDot, zero_zDot⟩
  add_mem' h₁ h₂ := ⟨by simp [h₁.1, h₂.1], by simp [h₁.2.1, h₂.2.1],
    by simp [h₁.2.2.1, h₂.2.2.1], by simp [h₁.2.2.2, h₂.2.2.2]⟩
  smul_mem' _ _ h := ⟨by simp [h.1], by simp [h.2.1], by simp [h.2.2.1], by simp [h.2.2.2]⟩

/-- Potential Hilbert space $[\mathrm{dom}(A^{1/2}) \times \mathrm{dom}(A_*^{1/2})]^2$ endowed with
the strongly coercive Timoshenko sesquilinear form. -/
abbrev PotentialSpace (p : NanotubeCoefficients) : Type := ↥(potentialSubspace p)

namespace PotentialSpace

section MkAPI

variable (p : NanotubeCoefficients) (u : (dirichletRpow p (1 / 2)).domain)
  (v : (neumannRpow p (1 / 2)).domain) (y : (dirichletRpow p (1 / 2)).domain)
  (z : (neumannRpow p (1 / 2)).domain)

/-- Constructs an element of `PotentialSpace p` from $(u, v, y, z) \in [\mathrm{dom}(A^{1/2})
\times \mathrm{dom}(A_*^{1/2})]^2$. -/
def mk' : PotentialSpace p := ⟨⟨u, 0, v, 0, y, 0, z, 0⟩, rfl, rfl, rfl, rfl⟩

@[simp, grind =] lemma mk'_u : (mk' p u v y z).1.u = u := by rfl
@[simp, grind =] lemma mk'_v : (mk' p u v y z).1.v = v := by rfl
@[simp, grind =] lemma mk'_y : (mk' p u v y z).1.y = y := by rfl
@[simp, grind =] lemma mk'_z : (mk' p u v y z).1.z = z := by rfl

end MkAPI

/-- Explicit five-term sesquilinear inner product formula on `PotentialSpace p`. -/
theorem inner_eq {p : NanotubeCoefficients} (W₁ W₂ : PotentialSpace p) :
    ⟪W₁, W₂⟫_ℂ =
      (p.κ₁ : ℂ) * ⟪uxMinusV p W₁.1, uxMinusV p W₂.1⟫_ℂ +
      (p.κ₂ : ℂ) * ⟪yxMinusZ p W₁.1, yxMinusZ p W₂.1⟫_ℂ +
      (p.m : ℂ) * ⟪yMinusU p W₁.1, yMinusU p W₂.1⟫_ℂ +
      (p.b₁ : ℂ) * ⟪neumannRpow p (1 / 2) W₁.1.v, neumannRpow p (1 / 2) W₂.1.v⟫_ℂ +
      (p.b₂ : ℂ) * ⟪neumannRpow p (1 / 2) W₁.1.z, neumannRpow p (1 / 2) W₂.1.z⟫_ℂ := by
  change ⟪W₁.1, W₂.1⟫_ℂ = _
  rw [Papers.arxiv_2510_09865.inner_eq, W₁.2.1, W₁.2.2.1, W₁.2.2.2.1, W₁.2.2.2.2]; simp

/-- Strong coercivity norm identity on `PotentialSpace p`. -/
theorem norm_sq_eq {p : NanotubeCoefficients} (W : PotentialSpace p) :
    ‖W‖ ^ 2 =
      p.κ₁ * ‖uxMinusV p W.1‖ ^ 2 + p.κ₂ * ‖yxMinusZ p W.1‖ ^ 2 +
      p.m * ‖yMinusU p W.1‖ ^ 2 + p.b₁ * ‖neumannRpow p (1 / 2) W.1.v‖ ^ 2 +
      p.b₂ * ‖neumannRpow p (1 / 2) W.1.z‖ ^ 2 := by
  change ‖W.1‖ ^ 2 = _
  rw [Papers.arxiv_2510_09865.norm_sq_eq, W.2.1, W.2.2.1, W.2.2.2.1, W.2.2.2.2]; simp

/-- Hilbert-space completeness of `PotentialSpace p` as a closed subspace of `EnergyPhaseSpace p`.
-/
instance instCompleteSpace (p : NanotubeCoefficients) : CompleteSpace (PotentialSpace p) := by
  have hc {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (L : EnergyPhaseSpace p →ₗ[ℂ] E)
      (C : ℝ) (hL : ∀ U, ‖L U‖ ≤ C * ‖U‖) : IsClosed {U | L U = 0} :=
    isClosed_eq (L.mkContinuous C hL).continuous continuous_const
  exact ((hc { toFun := EnergyPhaseSpace.uDot, map_add' := add_uDot, map_smul' := smul_uDot }
      _ norm_uDot_le).inter <|
    (hc { toFun := EnergyPhaseSpace.vDot, map_add' := add_vDot, map_smul' := smul_vDot }
      _ norm_vDot_le).inter <|
    (hc { toFun := EnergyPhaseSpace.yDot, map_add' := add_yDot, map_smul' := smul_yDot }
      _ norm_yDot_le).inter <|
    hc { toFun := EnergyPhaseSpace.zDot, map_add' := add_zDot, map_smul' := smul_zDot }
      _ norm_zDot_le).completeSpace_coe

end PotentialSpace

private def neumannRpowOfHalf {p : NanotubeCoefficients} {σ : ℝ} (hσ : σ ≤ 1 / 2)
    (v : (neumannRpow p (1 / 2)).domain) : intervalZeroMeanL2 0 p.l p.hl :=
  neumannRpow p σ ⟨(v : intervalZeroMeanL2 0 p.l p.hl), neumannRpow_domain_le p hσ v.2⟩

private lemma neumannRpowOfHalf_add {p : NanotubeCoefficients} {σ : ℝ} (hσ : σ ≤ 1 / 2)
    (v₁ v₂ : (neumannRpow p (1 / 2)).domain) :
    neumannRpowOfHalf hσ (v₁ + v₂) = neumannRpowOfHalf hσ v₁ + neumannRpowOfHalf hσ v₂ := by
  rw [neumannRpowOfHalf, neumannRpowOfHalf, neumannRpowOfHalf,
    show (⟨((v₁ + v₂ : (neumannRpow p (1 / 2)).domain) : _),
      neumannRpow_domain_le p hσ (v₁ + v₂).2⟩ : (neumannRpow p σ).domain) =
      ⟨(v₁ : _), neumannRpow_domain_le p hσ v₁.2⟩ +
      ⟨(v₂ : _), neumannRpow_domain_le p hσ v₂.2⟩ from Subtype.ext rfl,
    (neumannRpow p σ).map_add]

private lemma neumannRpowOfHalf_smul {p : NanotubeCoefficients} {σ : ℝ} (hσ : σ ≤ 1 / 2)
    (c : ℂ) (v : (neumannRpow p (1 / 2)).domain) :
    neumannRpowOfHalf hσ (c • v) = c • neumannRpowOfHalf hσ v := by
  rw [neumannRpowOfHalf, neumannRpowOfHalf,
    show (⟨((c • v : (neumannRpow p (1 / 2)).domain) : _),
      neumannRpow_domain_le p hσ (c • v).2⟩ : (neumannRpow p σ).domain) =
      c • ⟨(v : _), neumannRpow_domain_le p hσ v.2⟩ from Subtype.ext rfl,
    (neumannRpow p σ).map_smul]

private def laxMilgramApply (p : NanotubeCoefficients) {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (F : EnergyPhaseSpace p) (W : PotentialSpace p) : ℂ :=
  -(p.γ₁ : ℂ) * ⟪uxMinusV p F, uxMinusV p W.1⟫_ℂ -
  (p.γ₃ : ℂ) * ⟪yxMinusZ p F, yxMinusZ p W.1⟫_ℂ -
  (p.γ₂ : ℂ) * ⟪neumannRpowOfHalf (show α / 2 ≤ 1 / 2 by linarith [hα.2]) F.v,
    neumannRpowOfHalf (show α / 2 ≤ 1 / 2 by linarith [hα.2]) W.1.v⟫_ℂ -
  (p.γ₄ : ℂ) * ⟪neumannRpowOfHalf (show β / 2 ≤ 1 / 2 by linarith [hβ.2]) F.z,
    neumannRpowOfHalf (show β / 2 ≤ 1 / 2 by linarith [hβ.2]) W.1.z⟫_ℂ -
  (p.ρ₁ : ℂ) * ⟪F.uDot, (W.1.u : intervalL2 0 p.l)⟫_ℂ -
  (p.ρ₂ : ℂ) * ⟪F.vDot, (W.1.v : intervalZeroMeanL2 0 p.l p.hl)⟫_ℂ -
  (p.ρ₃ : ℂ) * ⟪F.yDot, (W.1.y : intervalL2 0 p.l)⟫_ℂ -
  (p.ρ₄ : ℂ) * ⟪F.zDot, (W.1.z : intervalZeroMeanL2 0 p.l p.hl)⟫_ℂ

/-- Algebraic complex-linear variational right-hand side map $\mathcal{L}_F$ on `PotentialSpace p`.
-/
def laxMilgramLinear (p : NanotubeCoefficients) (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (β : ℝ) (hβ : β ∈ Set.Icc (0 : ℝ) 1) (F : EnergyPhaseSpace p) :
    PotentialSpace p →ₗ[ℂ] ℂ where
  toFun := laxMilgramApply p hα hβ F
  map_add' W₁ W₂ := by
    rw [laxMilgramApply, laxMilgramApply, laxMilgramApply,
      Submodule.coe_add W₁ W₂, add_u, add_v, add_y, add_z,
      (uxMinusV p).map_add, (yxMinusZ p).map_add,
      neumannRpowOfHalf_add, neumannRpowOfHalf_add]
    simp only [Submodule.coe_add, inner_add_right]; ring
  map_smul' c W := by
    rw [RingHom.id_apply, laxMilgramApply, laxMilgramApply,
      Submodule.coe_smul_of_tower c W, smul_u, smul_v, smul_y, smul_z,
      (uxMinusV p).map_smul, (yxMinusZ p).map_smul,
      neumannRpowOfHalf_smul, neumannRpowOfHalf_smul]
    simp only [Submodule.coe_smul_of_tower, inner_smul_right, smul_eq_mul]; ring

private lemma norm_mul_inner_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {c K M nF nW : ℝ} (hc : 0 ≤ c) (hK : 0 ≤ K) (hnF : 0 ≤ nF) {x y : E}
    (hx : ‖x‖ ≤ K * nF) (hy : ‖y‖ ≤ M * nW) :
    ‖(c : ℂ) * ⟪x, y⟫_ℂ‖ ≤ (c * K * M) * nF * nW := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc]
  calc c * ‖⟪x, y⟫_ℂ‖ ≤ c * (‖x‖ * ‖y‖) :=
        mul_le_mul_of_nonneg_left (norm_inner_le_norm x y) hc
    _ ≤ c * ((K * nF) * (M * nW)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hx hy (norm_nonneg y) (mul_nonneg hK hnF)) hc
    _ = (c * K * M) * nF * nW := by ring

private lemma exists_laxMilgram_bound (p : NanotubeCoefficients) {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    ∃ C > 0, ∀ (F : EnergyPhaseSpace p) (W : PotentialSpace p),
      ‖laxMilgramLinear p α hα β hβ F W‖ ≤ C * ‖F‖ * ‖W‖ := by
  let ca := ((Real.pi / (p.l - 0)) ^ 2) ^ (α / 2 - 1 / 2)
  let cb := ((Real.pi / (p.l - 0)) ^ 2) ^ (β / 2 - 1 / 2)
  let cu := (p.l / Real.pi) * (Real.sqrt p.κ₁⁻¹ + (p.l / Real.pi) * Real.sqrt p.b₁⁻¹)
  let cv := (p.l / Real.pi) * Real.sqrt p.b₁⁻¹
  let cy := (p.l / Real.pi) * (Real.sqrt p.κ₂⁻¹ + (p.l / Real.pi) * Real.sqrt p.b₂⁻¹)
  let cz := (p.l / Real.pi) * Real.sqrt p.b₂⁻¹
  have hpl : 0 ≤ p.l / Real.pi := div_nonneg p.hl.le Real.pi_pos.le
  have hca : 0 ≤ ca := Real.rpow_nonneg (spectralGap_pos p).le _
  have hcb : 0 ≤ cb := Real.rpow_nonneg (spectralGap_pos p).le _
  have hcu : 0 ≤ cu := by positivity
  have hcv : 0 ≤ cv := by positivity
  have hcy : 0 ≤ cy := by positivity
  have hcz : 0 ≤ cz := by positivity
  refine ⟨p.γ₁ * Real.sqrt p.κ₁⁻¹ * Real.sqrt p.κ₁⁻¹ +
    p.γ₃ * Real.sqrt p.κ₂⁻¹ * Real.sqrt p.κ₂⁻¹ +
    p.γ₂ * (ca * Real.sqrt p.b₁⁻¹) * (ca * Real.sqrt p.b₁⁻¹) +
    p.γ₄ * (cb * Real.sqrt p.b₂⁻¹) * (cb * Real.sqrt p.b₂⁻¹) +
    p.ρ₁ * Real.sqrt p.ρ₁⁻¹ * cu + p.ρ₂ * Real.sqrt p.ρ₂⁻¹ * cv +
    p.ρ₃ * Real.sqrt p.ρ₃⁻¹ * cy + p.ρ₄ * Real.sqrt p.ρ₄⁻¹ * cz + 1,
    by have := p.hγ₁; have := p.hγ₂; have := p.hγ₃; have := p.hγ₄;
       have := p.hρ₁; have := p.hρ₂; have := p.hρ₃; have := p.hρ₄; positivity,
    fun F W ↦ ?_⟩
  have hv (U : EnergyPhaseSpace p) :
      ‖neumannRpowOfHalf (show α / 2 ≤ 1 / 2 by linarith [hα.2]) U.v‖ ≤
        (ca * Real.sqrt p.b₁⁻¹) * ‖U‖ := by
    simpa only [neumannRpowOfHalf, mul_assoc] using
      (norm_neumannRpow_le_of_le p (by linarith [hα.2]) U.v).trans
        (mul_le_mul_of_nonneg_left (norm_neumannHalf_v_le U) hca)
  have hz (U : EnergyPhaseSpace p) :
      ‖neumannRpowOfHalf (show β / 2 ≤ 1 / 2 by linarith [hβ.2]) U.z‖ ≤
        (cb * Real.sqrt p.b₂⁻¹) * ‖U‖ := by
    simpa only [neumannRpowOfHalf, mul_assoc] using
      (norm_neumannRpow_le_of_le p (by linarith [hβ.2]) U.z).trans
        (mul_le_mul_of_nonneg_left (norm_neumannHalf_z_le U) hcb)
  have ht1 := norm_mul_inner_le p.hγ₁.le (Real.sqrt_nonneg _) (norm_nonneg F)
    (norm_uxMinusV_le F) (norm_uxMinusV_le W.1)
  have ht2 := norm_mul_inner_le p.hγ₃.le (Real.sqrt_nonneg _) (norm_nonneg F)
    (norm_yxMinusZ_le F) (norm_yxMinusZ_le W.1)
  have ht3 := norm_mul_inner_le p.hγ₂.le (mul_nonneg hca (Real.sqrt_nonneg _)) (norm_nonneg F)
    (hv F) (hv W.1)
  have ht4 := norm_mul_inner_le p.hγ₄.le (mul_nonneg hcb (Real.sqrt_nonneg _)) (norm_nonneg F)
    (hz F) (hz W.1)
  have ht5 := norm_mul_inner_le p.hρ₁.le (Real.sqrt_nonneg _) (norm_nonneg F)
    (norm_uDot_le F) (norm_u_le W.1)
  have ht6 := norm_mul_inner_le p.hρ₂.le (Real.sqrt_nonneg _) (norm_nonneg F)
    (norm_vDot_le F) (norm_v_le W.1)
  have ht7 := norm_mul_inner_le p.hρ₃.le (Real.sqrt_nonneg _) (norm_nonneg F)
    (norm_yDot_le F) (norm_y_le W.1)
  have ht8 := norm_mul_inner_le p.hρ₄.le (Real.sqrt_nonneg _) (norm_nonneg F)
    (norm_zDot_le F) (norm_z_le W.1)
  have htri (a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ : ℂ) :
      ‖-a₁ - a₂ - a₃ - a₄ - a₅ - a₆ - a₇ - a₈‖ ≤
        ‖a₁‖ + ‖a₂‖ + ‖a₃‖ + ‖a₄‖ + ‖a₅‖ + ‖a₆‖ + ‖a₇‖ + ‖a₈‖ := by
    have g₁ := norm_sub_le (-a₁ - a₂ - a₃ - a₄ - a₅ - a₆ - a₇) a₈
    have g₂ := norm_sub_le (-a₁ - a₂ - a₃ - a₄ - a₅ - a₆) a₇
    have g₃ := norm_sub_le (-a₁ - a₂ - a₃ - a₄ - a₅) a₆
    have g₄ := norm_sub_le (-a₁ - a₂ - a₃ - a₄) a₅
    have g₅ := norm_sub_le (-a₁ - a₂ - a₃) a₄
    have g₆ := norm_sub_le (-a₁ - a₂) a₃
    have g₇ := norm_sub_le (-a₁) a₂
    rw [norm_neg] at g₇; linarith
  have hW : ‖W.1‖ = ‖W‖ := rfl
  rw [hW] at ht1 ht2 ht3 ht4 ht5 ht6 ht7 ht8
  change ‖laxMilgramApply p hα hβ F W‖ ≤ _; unfold laxMilgramApply; rw [neg_mul]
  exact (htri _ _ _ _ _ _ _ _).trans (by linarith [mul_nonneg (norm_nonneg F) (norm_nonneg W)])

/-- Continuous complex-linear variational right-hand side functional $\mathcal{L}_F$ on
`PotentialSpace p` associated with $F \in \mathcal{H}$ for $\alpha, \beta \in [0, 1]$. -/
def laxMilgramFunctional (p : NanotubeCoefficients) (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (β : ℝ) (hβ : β ∈ Set.Icc (0 : ℝ) 1) (F : EnergyPhaseSpace p) :
    StrongDual ℂ (PotentialSpace p) :=
  { laxMilgramLinear p α hα β hβ F with
    cont := by
      obtain ⟨C, _, hC⟩ := exists_laxMilgram_bound p hα hβ
      exact ((laxMilgramLinear p α hα β hβ F).mkContinuous (C * ‖F‖) (hC F)).continuous }

@[simp, grind =]
theorem laxMilgramFunctional_apply (p : NanotubeCoefficients) (α : ℝ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (β : ℝ) (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (F : EnergyPhaseSpace p) (W : PotentialSpace p) :
    laxMilgramFunctional p α hα β hβ F W =
      -(p.γ₁ : ℂ) * ⟪uxMinusV p F, uxMinusV p W.1⟫_ℂ -
      (p.γ₃ : ℂ) * ⟪yxMinusZ p F, yxMinusZ p W.1⟫_ℂ -
      (p.γ₂ : ℂ) * ⟪neumannRpow p (α / 2)
          ⟨(F.v : _), neumannRpow_domain_le p (by linarith [hα.2]) F.v.2⟩,
        neumannRpow p (α / 2)
          ⟨(W.1.v : _), neumannRpow_domain_le p (by linarith [hα.2]) W.1.v.2⟩⟫_ℂ -
      (p.γ₄ : ℂ) * ⟪neumannRpow p (β / 2)
          ⟨(F.z : _), neumannRpow_domain_le p (by linarith [hβ.2]) F.z.2⟩,
        neumannRpow p (β / 2)
          ⟨(W.1.z : _), neumannRpow_domain_le p (by linarith [hβ.2]) W.1.z.2⟩⟫_ℂ -
      (p.ρ₁ : ℂ) * ⟪F.uDot, (W.1.u : intervalL2 0 p.l)⟫_ℂ -
      (p.ρ₂ : ℂ) * ⟪F.vDot, (W.1.v : intervalZeroMeanL2 0 p.l p.hl)⟫_ℂ -
      (p.ρ₃ : ℂ) * ⟪F.yDot, (W.1.y : intervalL2 0 p.l)⟫_ℂ -
      (p.ρ₄ : ℂ) * ⟪F.zDot, (W.1.z : intervalZeroMeanL2 0 p.l p.hl)⟫_ℂ := by rfl

/-- Continuity bound $|\mathcal{L}_F(W^*)| \le C \|F\|_{\mathcal{H}} \|W^*\|$ on
`PotentialSpace p`. -/
theorem exists_norm_laxMilgramFunctional_le (p : NanotubeCoefficients) {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    ∃ C > 0, ∀ (F : EnergyPhaseSpace p) (W : PotentialSpace p),
      ‖laxMilgramFunctional p α hα β hβ F W‖ ≤ C * ‖F‖ * ‖W‖ :=
  exists_laxMilgram_bound p hα hβ

/-- **Lax–Milgram / Fréchet–Riesz variational solvability** on `PotentialSpace p`: for every
$F \in \mathcal{H}$, there exists a unique $W \in \mathrm{PotentialSpace}\,p$ satisfying
$\langle W, W^* \rangle = \mathcal{L}_F(W^*)$ for all $W^* \in \mathrm{PotentialSpace}\,p$. -/
theorem existsUnique_potential_laxMilgram (p : NanotubeCoefficients) {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) (F : EnergyPhaseSpace p) :
    ∃! W : PotentialSpace p, ∀ Wstar : PotentialSpace p,
      ⟪W, Wstar⟫_ℂ = laxMilgramFunctional p α hα β hβ F Wstar := by
  refine ⟨(InnerProductSpace.toDual ℂ (PotentialSpace p)).symm
    (laxMilgramFunctional p α hα β hβ F), fun _ ↦ InnerProductSpace.toDual_symm_apply,
    fun W' hW' ↦ sub_eq_zero.mp <| inner_self_eq_zero (𝕜 := ℂ) |>.mp ?_⟩
  rw [inner_sub_left, hW', InnerProductSpace.toDual_symm_apply, sub_self]

/-! ### 2. Elliptic Regularity, Surjectivity, and `0 ∈ ρ(B)` -/

private lemma neumannRpow_mk_zero (p : NanotubeCoefficients) (s : ℝ)
    (h : (0 : intervalZeroMeanL2 0 p.l p.hl) ∈ (neumannRpow p s).domain) :
    neumannRpow p s ⟨0, h⟩ = 0 := by
  rw [show (⟨0, h⟩ : (neumannRpow p s).domain) = 0 from Subtype.ext rfl, LinearPMap.map_zero]

private lemma dirichlet_reg_of_test {p : NanotubeCoefficients} (κ γ : ℂ)
    (u Fu : (dirichletRpow p (1 / 2)).domain) (v Fv : (neumannRpow p (1 / 2)).domain)
    (m_term FuDot : intervalL2 0 p.l)
    (htest : ∀ φ : (dirichletRpow p (1 / 2)).domain,
      ⟪κ • (dirichletDeriv p u - v) + γ • (dirichletDeriv p Fu - Fv), dirichletDeriv p φ⟫_ℂ +
        ⟪m_term, (φ : intervalL2 0 p.l)⟫_ℂ = -⟪FuDot, (φ : intervalL2 0 p.l)⟫_ℂ) :
    ∃ hcomb : κ • (u : intervalL2 0 p.l) + γ • Fu ∈ (dirichletOp p).domain,
      dirichletOp p ⟨κ • (u : intervalL2 0 p.l) + γ • Fu, hcomb⟩ =
        -κ • neumannDeriv p v - γ • neumannDeriv p Fv - m_term - FuDot :=
  mem_dirichletLaplacian1D_domain_and_eq_of_forall_inner_deriv 0 p.l p.hl
    (κ • u + γ • Fu) (-κ • neumannDeriv p v - γ • neumannDeriv p Fv - m_term - FuDot)
    (fun φ ↦ by
      have ht := congrArg (starRingEnd ℂ) (htest φ)
      simp only [map_add, map_neg, map_mul, inner_add_left, inner_smul_left,
        Complex.conj_conj, inner_conj_symm] at ht
      change ⟪dirichletDeriv p φ, dirichletDeriv p (κ • u + γ • Fu)⟫_ℂ = _
      rw [(dirichletDeriv p).map_add, (dirichletDeriv p).map_smul, (dirichletDeriv p).map_smul]
      simp only [inner_add_right, inner_sub_right, inner_smul_right]
      rw [inner_neumannDeriv_right, inner_neumannDeriv_right]
      simp only [inner_sub_right] at ht ⊢; linear_combination ht)

private lemma neumann_reg_of_test {p : NanotubeCoefficients} {σ : ℝ} (hσ : σ ≤ 1)
    (b γr κ γs : ℂ) (v Fv : (neumannRpow p (1 / 2)).domain)
    (u Fu : (dirichletRpow p (1 / 2)).domain) (FvDot : intervalZeroMeanL2 0 p.l p.hl)
    (hmem : neumannRpow p (σ - 1) ⟨(Fv : _), neumannRpow_domain_le p (by linarith) Fv.2⟩ ∈
      (neumannRpow p (1 / 2)).domain)
    (htest : ∀ ψ : (neumannRpow p (1 / 2)).domain,
      -⟪κ • (dirichletDeriv p u - v) + γs • (dirichletDeriv p Fu - Fv),
          (ψ : intervalZeroMeanL2 0 p.l p.hl)⟫_ℂ +
        ⟪b • neumannRpow p (1 / 2) v, neumannRpow p (1 / 2) ψ⟫_ℂ =
        -⟪γr • neumannRpow p (σ / 2) ⟨(Fv : _), neumannRpow_domain_le p (by linarith) Fv.2⟩,
            neumannRpow p (σ / 2) ⟨(ψ : _), neumannRpow_domain_le p (by linarith) ψ.2⟩⟫_ℂ -
          ⟪FvDot, (ψ : intervalZeroMeanL2 0 p.l p.hl)⟫_ℂ) :
    ∃ hcomb : b • (v : intervalZeroMeanL2 0 p.l p.hl) +
        γr • neumannRpow p (σ - 1) ⟨(Fv : _), neumannRpow_domain_le p (by linarith) Fv.2⟩ ∈
        (neumannOp p).domain,
      neumannOp p ⟨b • (v : intervalZeroMeanL2 0 p.l p.hl) +
        γr • neumannRpow p (σ - 1) ⟨(Fv : _), neumannRpow_domain_le p (by linarith) Fv.2⟩,
        hcomb⟩ =
        κ • (dirichletDeriv p u - v) + γs • (dirichletDeriv p Fu - Fv) - FvDot := by
  let w : (neumannRpow p (1 / 2)).domain :=
    ⟨neumannRpow p (σ - 1) ⟨(Fv : _), neumannRpow_domain_le p (by linarith) Fv.2⟩, hmem⟩
  exact mem_neumannZeroMeanLaplacian1D_domain_and_eq_of_forall_inner_deriv 0 p.l p.hl
    (b • v + γr • w)
    (κ • (dirichletDeriv p u - v) + γs • (dirichletDeriv p Fu - Fv) - FvDot)
    (fun ψ ↦ by
      obtain ⟨hmem_ψ, hsplit⟩ := inner_neumannHalf_rpow_sub_one hσ ψ Fv
      have ht := congrArg (starRingEnd ℂ) (htest ψ)
      simp only [map_add, map_sub, map_neg, map_mul, inner_smul_left,
        Complex.conj_conj, inner_conj_symm] at ht
      rw [inner_neumannZeroMeanDeriv1D 0 p.l p.hl]
      change ⟪neumannRpow p (1 / 2) ψ, neumannRpow p (1 / 2) (b • v + γr • w)⟫_ℂ = _
      rw [show w = ⟨_, hmem_ψ⟩ from Subtype.ext rfl,
        (neumannRpow p (1 / 2)).map_add, (neumannRpow p (1 / 2)).map_smul,
        (neumannRpow p (1 / 2)).map_smul, inner_add_right, inner_smul_right, inner_smul_right,
        hsplit]
      simp only [inner_add_right, inner_sub_right, inner_smul_right] at ht ⊢
      linear_combination ht)

/-- Surjectivity of `dwcntOperator p α β` onto `EnergyPhaseSpace p` for $\alpha, \beta \in [0, 1]$
via variational elliptic regularity. -/
theorem dwcntOperator_surjective (p : NanotubeCoefficients) {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) (F : EnergyPhaseSpace p) :
    ∃ U : (dwcntOperator p α β).domain, dwcntOperator p α β U = F := by
  let W : PotentialSpace p := (InnerProductSpace.toDual ℂ (PotentialSpace p)).symm
    (laxMilgramFunctional p α hα β hβ F)
  have hvar (Wstar : PotentialSpace p) :
      ⟪W, Wstar⟫_ℂ = laxMilgramFunctional p α hα β hβ F Wstar :=
    InnerProductSpace.toDual_symm_apply
  obtain ⟨hu_comb, hu_eq⟩ := dirichlet_reg_of_test (p.κ₁ : ℂ) (p.γ₁ : ℂ) W.1.u F.u W.1.v F.v
    (-(p.m : ℂ) • ((W.1.y : intervalL2 0 p.l) - (W.1.u : intervalL2 0 p.l)))
    ((p.ρ₁ : ℂ) • F.uDot) (fun φ ↦ by
      have ht := hvar (PotentialSpace.mk' p φ 0 0 0)
      rw [PotentialSpace.inner_eq, laxMilgramFunctional_apply] at ht
      simp only [uxMinusV_apply, yxMinusZ_apply, yMinusU_apply, PotentialSpace.mk'_u,
        PotentialSpace.mk'_v, PotentialSpace.mk'_y, PotentialSpace.mk'_z,
        LinearPMap.map_zero, Submodule.coe_zero, neumannRpow_mk_zero, map_zero, sub_zero,
        zero_sub, inner_zero_right, inner_neg_right, mul_zero, add_zero] at ht
      simp only [inner_add_left, inner_smul_left, map_neg, Complex.conj_ofReal]
      linear_combination ht)
  obtain ⟨hy_comb, hy_eq⟩ := dirichlet_reg_of_test (p.κ₂ : ℂ) (p.γ₃ : ℂ) W.1.y F.y W.1.z F.z
    ((p.m : ℂ) • ((W.1.y : intervalL2 0 p.l) - (W.1.u : intervalL2 0 p.l)))
    ((p.ρ₃ : ℂ) • F.yDot) (fun φ ↦ by
      have ht := hvar (PotentialSpace.mk' p 0 0 φ 0)
      rw [PotentialSpace.inner_eq, laxMilgramFunctional_apply] at ht
      simp only [uxMinusV_apply, yxMinusZ_apply, yMinusU_apply, PotentialSpace.mk'_u,
        PotentialSpace.mk'_v, PotentialSpace.mk'_y, PotentialSpace.mk'_z,
        LinearPMap.map_zero, Submodule.coe_zero, neumannRpow_mk_zero, map_zero, sub_zero,
        inner_zero_right, mul_zero, zero_add, add_zero] at ht
      simp only [inner_add_left, inner_smul_left, Complex.conj_ofReal]
      linear_combination ht)
  have hFv_sub : (F.v : intervalZeroMeanL2 0 p.l p.hl) ∈ (neumannRpow p (α - 1)).domain :=
    neumannRpow_domain_le p (by linarith [hα.2]) F.v.2
  obtain ⟨hmem_v, _⟩ := inner_neumannHalf_rpow_sub_one hα.2 F.v F.v
  obtain ⟨hv_comb, hv_eq⟩ := neumann_reg_of_test hα.2 (p.b₁ : ℂ) (p.γ₂ : ℂ) (p.κ₁ : ℂ) (p.γ₁ : ℂ)
    W.1.v F.v W.1.u F.u ((p.ρ₂ : ℂ) • F.vDot) hmem_v (fun ψ ↦ by
      have ht := hvar (PotentialSpace.mk' p 0 ψ 0 0)
      rw [PotentialSpace.inner_eq, laxMilgramFunctional_apply] at ht
      simp only [uxMinusV_apply, yxMinusZ_apply, yMinusU_apply, PotentialSpace.mk'_u,
        PotentialSpace.mk'_v, PotentialSpace.mk'_y, PotentialSpace.mk'_z,
        LinearPMap.map_zero, Submodule.coe_zero, neumannRpow_mk_zero, map_zero, sub_zero,
        zero_sub, inner_zero_right, inner_neg_right, mul_zero, add_zero] at ht
      simp only [inner_add_left, inner_smul_left, Complex.conj_ofReal]
      linear_combination ht)
  have hFz_sub : (F.z : intervalZeroMeanL2 0 p.l p.hl) ∈ (neumannRpow p (β - 1)).domain :=
    neumannRpow_domain_le p (by linarith [hβ.2]) F.z.2
  obtain ⟨hmem_z, _⟩ := inner_neumannHalf_rpow_sub_one hβ.2 F.z F.z
  obtain ⟨hz_comb, hz_eq⟩ := neumann_reg_of_test hβ.2 (p.b₂ : ℂ) (p.γ₄ : ℂ) (p.κ₂ : ℂ) (p.γ₃ : ℂ)
    W.1.z F.z W.1.y F.y ((p.ρ₄ : ℂ) • F.zDot) hmem_z (fun ψ ↦ by
      have ht := hvar (PotentialSpace.mk' p 0 0 0 ψ)
      rw [PotentialSpace.inner_eq, laxMilgramFunctional_apply] at ht
      simp only [uxMinusV_apply, yxMinusZ_apply, yMinusU_apply, PotentialSpace.mk'_u,
        PotentialSpace.mk'_v, PotentialSpace.mk'_y, PotentialSpace.mk'_z,
        LinearPMap.map_zero, Submodule.coe_zero, neumannRpow_mk_zero, map_zero, sub_zero,
        zero_sub, inner_zero_right, inner_neg_right, mul_zero, add_zero, zero_add] at ht
      simp only [inner_add_left, inner_smul_left, Complex.conj_ofReal]
      linear_combination ht)
  let U : EnergyPhaseSpace p := ⟨W.1.u, F.u.1, W.1.v, F.v.1, W.1.y, F.y.1, W.1.z, F.z.1⟩
  have hU : U ∈ (dwcntOperator p α β).domain := by
    rw [mem_dwcntOperator_domain_iff]
    exact ⟨F.u.2, F.v.2, hFv_sub, F.y.2, F.z.2, hFz_sub, hu_comb, hy_comb, hv_comb, hz_comb⟩
  refine ⟨⟨U, hU⟩, EnergyPhaseSpace.ext
    (dwcntOperator_apply_u ⟨U, hU⟩) ?_
    (dwcntOperator_apply_v ⟨U, hU⟩) ?_
    (dwcntOperator_apply_y ⟨U, hU⟩) ?_
    (dwcntOperator_apply_z ⟨U, hU⟩) ?_⟩
  · rw [dwcntOperator_apply_uDot, show (⟨_, dwcntOperator_u_comb_mem ⟨U, hU⟩⟩ :
      (dirichletOp p).domain) = ⟨_, hu_comb⟩ from Subtype.ext rfl,
      show dirichletOp p ⟨_, hu_comb⟩ = _ from hu_eq,
      show (⟨U.vDot, dwcntOperator_vDot_mem ⟨U, hU⟩⟩ : (neumannRpow p (1 / 2)).domain) = F.v from
        Subtype.ext rfl, yMinusU_apply]
    dsimp only [U]
    rw [show -(-(p.κ₁ : ℂ) • neumannDeriv p W.1.v - (p.γ₁ : ℂ) • neumannDeriv p F.v -
        -(p.m : ℂ) • (W.1.y.1 - W.1.u.1) - (p.ρ₁ : ℂ) • F.uDot) -
        (p.κ₁ : ℂ) • neumannDeriv p W.1.v - (p.γ₁ : ℂ) • neumannDeriv p F.v +
        (p.m : ℂ) • (W.1.y.1 - W.1.u.1) = (p.ρ₁ : ℂ) • F.uDot by module,
      smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr p.hρ₁.ne'), one_smul]
  · rw [dwcntOperator_apply_vDot, show (⟨_, dwcntOperator_v_comb_mem ⟨U, hU⟩⟩ :
      (neumannOp p).domain) = ⟨_, hv_comb⟩ from Subtype.ext rfl,
      show neumannOp p ⟨_, hv_comb⟩ = _ from hv_eq,
      show (⟨U.uDot, dwcntOperator_uDot_mem ⟨U, hU⟩⟩ : (dirichletRpow p (1 / 2)).domain) = F.u from
        Subtype.ext rfl, uxMinusV_apply]
    dsimp only [U]
    rw [show -((p.κ₁ : ℂ) • (dirichletDeriv p W.1.u - W.1.v.1) +
        (p.γ₁ : ℂ) • (dirichletDeriv p F.u - F.v.1) - (p.ρ₂ : ℂ) • F.vDot) +
        (p.κ₁ : ℂ) • (dirichletDeriv p W.1.u - W.1.v.1) +
        (p.γ₁ : ℂ) • (dirichletDeriv p F.u - F.v.1) = (p.ρ₂ : ℂ) • F.vDot by module,
      smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr p.hρ₂.ne'), one_smul]
  · rw [dwcntOperator_apply_yDot, show (⟨_, dwcntOperator_y_comb_mem ⟨U, hU⟩⟩ :
      (dirichletOp p).domain) = ⟨_, hy_comb⟩ from Subtype.ext rfl,
      show dirichletOp p ⟨_, hy_comb⟩ = _ from hy_eq,
      show (⟨U.zDot, dwcntOperator_zDot_mem ⟨U, hU⟩⟩ : (neumannRpow p (1 / 2)).domain) = F.z from
        Subtype.ext rfl, yMinusU_apply]
    dsimp only [U]
    rw [show -(-(p.κ₂ : ℂ) • neumannDeriv p W.1.z - (p.γ₃ : ℂ) • neumannDeriv p F.z -
        (p.m : ℂ) • (W.1.y.1 - W.1.u.1) - (p.ρ₃ : ℂ) • F.yDot) -
        (p.κ₂ : ℂ) • neumannDeriv p W.1.z - (p.γ₃ : ℂ) • neumannDeriv p F.z -
        (p.m : ℂ) • (W.1.y.1 - W.1.u.1) = (p.ρ₃ : ℂ) • F.yDot by module,
      smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr p.hρ₃.ne'), one_smul]
  · rw [dwcntOperator_apply_zDot, show (⟨_, dwcntOperator_z_comb_mem ⟨U, hU⟩⟩ :
      (neumannOp p).domain) = ⟨_, hz_comb⟩ from Subtype.ext rfl,
      show neumannOp p ⟨_, hz_comb⟩ = _ from hz_eq,
      show (⟨U.yDot, dwcntOperator_yDot_mem ⟨U, hU⟩⟩ : (dirichletRpow p (1 / 2)).domain) = F.y from
        Subtype.ext rfl, yxMinusZ_apply]
    dsimp only [U]
    rw [show -((p.κ₂ : ℂ) • (dirichletDeriv p W.1.y - W.1.z.1) +
        (p.γ₃ : ℂ) • (dirichletDeriv p F.y - F.z.1) - (p.ρ₄ : ℂ) • F.zDot) +
        (p.κ₂ : ℂ) • (dirichletDeriv p W.1.y - W.1.z.1) +
        (p.γ₃ : ℂ) • (dirichletDeriv p F.y - F.z.1) = (p.ρ₄ : ℂ) • F.zDot by module,
      smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr p.hρ₄.ne'), one_smul]

/-- Inverse energy bound $\|U\|_{\mathcal{H}}^2 \le C \|\mathbb{B} U\|_{\mathcal{H}}^2$ for all
$U \in \mathrm{dom}(\mathbb{B})$ when $\alpha, \beta \in [0, 1]$. -/
theorem exists_norm_sq_le_dwcntOperator (p : NanotubeCoefficients) {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    ∃ C > 0, ∀ U : (dwcntOperator p α β).domain,
      ‖(U : EnergyPhaseSpace p)‖ ^ 2 ≤ C * ‖dwcntOperator p α β U‖ ^ 2 := by
  obtain ⟨K, hK, hLM⟩ := exists_norm_laxMilgramFunctional_le p hα hβ
  let cu := (p.l / Real.pi) * (Real.sqrt p.κ₁⁻¹ + (p.l / Real.pi) * Real.sqrt p.b₁⁻¹)
  let cv := (p.l / Real.pi) * Real.sqrt p.b₁⁻¹
  let cy := (p.l / Real.pi) * (Real.sqrt p.κ₂⁻¹ + (p.l / Real.pi) * Real.sqrt p.b₂⁻¹)
  let cz := (p.l / Real.pi) * Real.sqrt p.b₂⁻¹
  refine ⟨K ^ 2 + p.ρ₁ * cu ^ 2 + p.ρ₂ * cv ^ 2 + p.ρ₃ * cy ^ 2 + p.ρ₄ * cz ^ 2 + 1,
    by have := p.hρ₁; have := p.hρ₂; have := p.hρ₃; have := p.hρ₄; positivity, fun U ↦ ?_⟩
  let F := dwcntOperator p α β U
  let W : PotentialSpace p := PotentialSpace.mk' p U.1.u U.1.v U.1.y U.1.z
  have hvar : ⟪W, W⟫_ℂ = laxMilgramFunctional p α hα β hβ F W := by
    have h1 := congrArg (starRingEnd ℂ) (inner_dwcntOperator_uDot_right U W.1.u)
    have h2 := congrArg (starRingEnd ℂ) (inner_dwcntOperator_vDot_right hα.2 U W.1.v)
    have h3 := congrArg (starRingEnd ℂ) (inner_dwcntOperator_yDot_right U W.1.y)
    have h4 := congrArg (starRingEnd ℂ) (inner_dwcntOperator_zDot_right hβ.2 U W.1.z)
    simp only [map_add, map_sub, map_neg, map_mul, Complex.conj_ofReal, inner_conj_symm]
      at h1 h2 h3 h4
    rw [PotentialSpace.inner_eq, laxMilgramFunctional_apply]
    simp only [F, W, PotentialSpace.mk'_u, PotentialSpace.mk'_v, PotentialSpace.mk'_y,
      PotentialSpace.mk'_z, uxMinusV_apply, yxMinusZ_apply, yMinusU_apply, dwcntOperator_apply_u,
      dwcntOperator_apply_v, dwcntOperator_apply_y, dwcntOperator_apply_z, inner_sub_left,
      inner_sub_right] at h1 h2 h3 h4 ⊢
    linear_combination h1 + h2 + h3 + h4
  have hW_norm : ‖W‖ ≤ K * ‖F‖ := by
    by_cases hW0 : ‖W‖ = 0
    · rw [hW0]; exact mul_nonneg hK.le (norm_nonneg _)
    · refine le_of_mul_le_mul_right ?_ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hW0))
      calc ‖W‖ * ‖W‖ = ‖W‖ ^ 2 := (sq ‖W‖).symm
        _ = ‖⟪W, W⟫_ℂ‖ := by rw [inner_self_eq_norm_sq_to_K]; simp
        _ = ‖laxMilgramFunctional p α hα β hβ F W‖ := by rw [hvar]
        _ ≤ (K * ‖F‖) * ‖W‖ := hLM F W
  have hW_sq : ‖W‖ ^ 2 ≤ K ^ 2 * ‖F‖ ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hW_norm 2
  have huF : ‖U.1.uDot‖ ^ 2 ≤ cu ^ 2 * ‖F‖ ^ 2 := by
    simpa only [F, cu, dwcntOperator_apply_u, mul_pow] using
      pow_le_pow_left₀ (norm_nonneg _) (norm_u_le F) 2
  have hvF : ‖U.1.vDot‖ ^ 2 ≤ cv ^ 2 * ‖F‖ ^ 2 := by
    simpa only [F, cv, dwcntOperator_apply_v, mul_pow] using
      pow_le_pow_left₀ (norm_nonneg _) (norm_v_le F) 2
  have hyF : ‖U.1.yDot‖ ^ 2 ≤ cy ^ 2 * ‖F‖ ^ 2 := by
    simpa only [F, cy, dwcntOperator_apply_y, mul_pow] using
      pow_le_pow_left₀ (norm_nonneg _) (norm_y_le F) 2
  have hzF : ‖U.1.zDot‖ ^ 2 ≤ cz ^ 2 * ‖F‖ ^ 2 := by
    simpa only [F, cz, dwcntOperator_apply_z, mul_pow] using
      pow_le_pow_left₀ (norm_nonneg _) (norm_z_le F) 2
  have hsplit : ‖U.1‖ ^ 2 = ‖W‖ ^ 2 + p.ρ₁ * ‖U.1.uDot‖ ^ 2 + p.ρ₂ * ‖U.1.vDot‖ ^ 2 +
      p.ρ₃ * ‖U.1.yDot‖ ^ 2 + p.ρ₄ * ‖U.1.zDot‖ ^ 2 := by
    rw [norm_sq_eq, PotentialSpace.norm_sq_eq]
    simp only [W, uxMinusV_apply, yxMinusZ_apply, yMinusU_apply, PotentialSpace.mk'_u,
      PotentialSpace.mk'_v, PotentialSpace.mk'_y, PotentialSpace.mk'_z]; ring
  rw [hsplit]
  nlinarith [mul_le_mul_of_nonneg_left huF p.hρ₁.le, mul_le_mul_of_nonneg_left hvF p.hρ₂.le,
    mul_le_mul_of_nonneg_left hyF p.hρ₃.le, mul_le_mul_of_nonneg_left hzF p.hρ₄.le, sq_nonneg ‖F‖]

/-- Zero belongs to the resolvent set of `dwcntOperator p α β` whenever $\alpha, \beta \in [0, 1]$.
-/
theorem zero_mem_resolventSet_dwcntOperator (p : NanotubeCoefficients) {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    (0 : ℂ) ∈ (dwcntOperator p α β).resolventSet := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_sq_le_dwcntOperator p hα hβ
  let negB : (dwcntOperator p α β).domain →ₗ[ℂ] EnergyPhaseSpace p := -(dwcntOperator p α β).toFun
  have hbij : Function.Bijective negB := by
    refine ⟨fun U₁ U₂ h ↦ ?_, fun F ↦ ?_⟩
    · have h0 : dwcntOperator p α β (U₁ - U₂) = 0 := by
        rw [(dwcntOperator p α β).map_sub, sub_eq_zero]; exact neg_inj.mp h
      have hsq := hbound (U₁ - U₂)
      rw [h0, norm_zero, zero_pow two_ne_zero, mul_zero] at hsq
      exact sub_eq_zero.mp <| Subtype.ext <|
        norm_eq_zero.mp <| sq_eq_zero_iff.mp <| le_antisymm hsq (sq_nonneg _)
    · obtain ⟨U, hU⟩ := dwcntOperator_surjective p hα hβ (-F)
      exact ⟨U, by change -dwcntOperator p α β U = F; rw [hU, neg_neg]⟩
  let e : (dwcntOperator p α β).domain ≃ₗ[ℂ] EnergyPhaseSpace p := LinearEquiv.ofBijective negB hbij
  let Rlin : EnergyPhaseSpace p →ₗ[ℂ] EnergyPhaseSpace p :=
    (dwcntOperator p α β).domain.subtype.comp e.symm.toLinearMap
  have hR_bound (F : EnergyPhaseSpace p) : ‖Rlin F‖ ≤ Real.sqrt C * ‖F‖ := by
    have happ : dwcntOperator p α β (e.symm F) = -F :=
      neg_eq_iff_eq_neg.mp (e.apply_symm_apply F)
    refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) ?_
    rw [mul_pow, Real.sq_sqrt hC.le, ← norm_neg F, ← happ]
    exact hbound (e.symm F)
  let R : EnergyPhaseSpace p →L[ℂ] EnergyPhaseSpace p := Rlin.mkContinuous (Real.sqrt C) hR_bound
  refine LinearPMap.mem_resolventSet_iff.mpr ⟨R,
    { mem_domain := fun F ↦ (e.symm F).2
      smul_sub_apply := fun F ↦ by
        rw [zero_smul, zero_sub,
          show (⟨R F, (e.symm F).2⟩ : (dwcntOperator p α β).domain) = e.symm F from Subtype.ext rfl]
        exact e.apply_symm_apply F
      apply_smul_sub := fun U ↦ by
        rw [zero_smul, zero_sub]
        change ((e.symm (e U)) : EnergyPhaseSpace p) = (U : EnergyPhaseSpace p)
        rw [e.symm_apply_apply] }⟩

/-! ### 3. Contraction Semigroup Generation, Well-Posedness, Energy Decay, and Orbit Regularity -/

private lemma exists_dwcntSemigroup (p : NanotubeCoefficients) (α : ℝ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (β : ℝ) (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (S : ContractionSemigroup (EnergyPhaseSpace p))
      (hS : S.toStronglyContinuousSemigroup.IsComplexLinear),
      S.toStronglyContinuousSemigroup.complexGenerator hS = dwcntOperator p α β :=
  liu_zheng_contraction_generation (dense_dwcntOperator_domain p α β)
    (re_inner_dwcntOperator_nonpos p hα hβ) (zero_mem_resolventSet_dwcntOperator p hα hβ)

/-- Contraction $C_0$-semigroup $S(t) = e^{t\mathbb{B}}$ on `EnergyPhaseSpace p` generated by
`dwcntOperator p α β` for $\alpha, \beta \in [0, 1]$. -/
def dwcntSemigroup (p : NanotubeCoefficients) (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (β : ℝ) (hβ : β ∈ Set.Icc (0 : ℝ) 1) : ContractionSemigroup (EnergyPhaseSpace p) :=
  (exists_dwcntSemigroup p α hα β hβ).choose

/-- Complex-linearity of `dwcntSemigroup p α hα β hβ`. -/
theorem isComplexLinear_dwcntSemigroup (p : NanotubeCoefficients) (α : ℝ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (β : ℝ) (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    (dwcntSemigroup p α hα β hβ).toStronglyContinuousSemigroup.IsComplexLinear :=
  (exists_dwcntSemigroup p α hα β hβ).choose_spec.choose

/-- The complex infinitesimal generator of `dwcntSemigroup p α hα β hβ` is `dwcntOperator p α β`.
-/
@[simp]
theorem complexGenerator_dwcntSemigroup (p : NanotubeCoefficients) (α : ℝ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (β : ℝ) (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    (dwcntSemigroup p α hα β hβ).toStronglyContinuousSemigroup.complexGenerator
      (isComplexLinear_dwcntSemigroup p α hα β hβ) = dwcntOperator p α β :=
  (exists_dwcntSemigroup p α hα β hβ).choose_spec.choose_spec

/-- The underlying real infinitesimal generator of `dwcntSemigroup` is
`(dwcntOperator p α β).restrictScalars ℝ`. -/
theorem generator_dwcntSemigroup (p : NanotubeCoefficients) (α : ℝ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (β : ℝ) (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    (dwcntSemigroup p α hα β hβ).toStronglyContinuousSemigroup.generator =
      (dwcntOperator p α β).restrictScalars ℝ := by
  rw [← (dwcntSemigroup p α hα β hβ).toStronglyContinuousSemigroup.complexGenerator_restrictScalars
    (isComplexLinear_dwcntSemigroup p α hα β hβ), complexGenerator_dwcntSemigroup]

/-- Every orbit of `dwcntSemigroup` is a mild ("weak") solution of the abstract DWCNT Cauchy
problem on $[0, \infty)$. -/
theorem dwcntSemigroup_isMildSolution (p : NanotubeCoefficients) {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) (U₀ : EnergyPhaseSpace p) :
    IsMildSolution ((dwcntOperator p α β).restrictScalars ℝ) U₀
      (fun t ↦ (dwcntSemigroup p α hα β hβ).toStronglyContinuousSemigroup.realOperator t U₀) := by
  rw [← generator_dwcntSemigroup p α hα β hβ]
  exact (dwcntSemigroup p α hα β hβ).toStronglyContinuousSemigroup.isMildSolution_realOperator U₀

/-- **Existence and uniqueness of mild ("weak") Cauchy solutions**: for every $U_0 \in \mathcal{H}$,
$t \mapsto e^{t\mathbb{B}} U_0$ is the unique mild solution in $C([0, \infty), \mathcal{H})$ of
$\frac{d}{dt} U(t) = \mathbb{B} U(t)$, $U(0) = U_0$. -/
theorem exists_unique_mildSolution_dwcnt (p : NanotubeCoefficients) {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) (U₀ : EnergyPhaseSpace p) :
    ContinuousOn
        (fun t ↦ (dwcntSemigroup p α hα β hβ).toStronglyContinuousSemigroup.realOperator t U₀)
        (Set.Ici 0) ∧
      IsMildSolution ((dwcntOperator p α β).restrictScalars ℝ) U₀
        (fun t ↦ (dwcntSemigroup p α hα β hβ).toStronglyContinuousSemigroup.realOperator t U₀) ∧
      ∀ V : ℝ → EnergyPhaseSpace p,
        IsMildSolution ((dwcntOperator p α β).restrictScalars ℝ) U₀ V →
          Set.EqOn V
            (fun t ↦ (dwcntSemigroup p α hα β hβ).toStronglyContinuousSemigroup.realOperator t U₀)
            (Set.Ici 0) := by
  have hmild := dwcntSemigroup_isMildSolution p hα hβ U₀
  refine ⟨hmild.continuousOn, hmild, fun V hV ↦ ?_⟩
  rw [← generator_dwcntSemigroup p α hα β hβ] at hV hmild
  exact hV.unique hmild

/-- Semigroup invariance of the $k$-th iterated operator domain $\mathrm{dom}(\mathbb{B}^k)$. -/
theorem dwcntSemigroup_mem_domainPow (p : NanotubeCoefficients) {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) (k : ℕ)
    {U₀ : EnergyPhaseSpace p} (hU₀ : U₀ ∈ (dwcntOperator p α β).domainPow k) (t : ℝ) :
    (dwcntSemigroup p α hα β hβ).toStronglyContinuousSemigroup.realOperator t U₀ ∈
      (dwcntOperator p α β).domainPow k := by
  rw [← complexGenerator_dwcntSemigroup p α hα β hβ] at hU₀ ⊢
  exact (dwcntSemigroup p α hα β hβ).toStronglyContinuousSemigroup.realOperator_mem_complexDomainPow
    (isComplexLinear_dwcntSemigroup p α hα β hβ) k hU₀

/-- Semigroup invariance of $\mathrm{dom}(\mathbb{B})$ for initial data in
$\mathrm{dom}(\mathbb{B})$. -/
theorem dwcntSemigroup_mem_domain (p : NanotubeCoefficients) {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    {U₀ : EnergyPhaseSpace p} (hU₀ : U₀ ∈ (dwcntOperator p α β).domain) (t : ℝ) :
    (dwcntSemigroup p α hα β hβ).toStronglyContinuousSemigroup.realOperator t U₀ ∈
      (dwcntOperator p α β).domain := by
  have h1 : U₀ ∈ (dwcntOperator p α β).domainPow 1 := by rwa [LinearPMap.domainPow_one]
  exact LinearPMap.domainPow_succ_le_domain _ 0 (dwcntSemigroup_mem_domainPow p hα hβ 1 h1 t)

/-- Classical Cauchy solution property and uniqueness on $[0, \infty)$ for initial data
$U_0 \in \mathrm{dom}(\mathbb{B})$. -/
theorem dwcntSemigroup_isClassicalSolution (p : NanotubeCoefficients) {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    {U₀ : EnergyPhaseSpace p} (hU₀ : U₀ ∈ (dwcntOperator p α β).domain) :
    IsClassicalSolution ((dwcntOperator p α β).restrictScalars ℝ) U₀
      (fun t ↦ (dwcntSemigroup p α hα β hβ).toStronglyContinuousSemigroup.realOperator t U₀) ∧
      ∀ V : ℝ → EnergyPhaseSpace p,
        IsClassicalSolution ((dwcntOperator p α β).restrictScalars ℝ) U₀ V →
          Set.EqOn V
            (fun t ↦ (dwcntSemigroup p α hα β hβ).toStronglyContinuousSemigroup.realOperator t U₀)
            (Set.Ici 0) := by
  let S := (dwcntSemigroup p α hα β hβ).toStronglyContinuousSemigroup
  have hdom : U₀ ∈ S.domain := by
    rw [← S.generator_domain, generator_dwcntSemigroup p α hα β hβ,
      LinearPMap.mem_restrictScalars_domain]; exact hU₀
  have hcl := S.isClassicalSolution_realOperator ⟨U₀, hdom⟩
  refine ⟨generator_dwcntSemigroup p α hα β hβ ▸ hcl, fun V hV ↦ ?_⟩
  rw [← generator_dwcntSemigroup p α hα β hβ] at hV; exact hV.unique hcl

/-- Exact energy dissipation derivative along classical DWCNT trajectories on $[0, \infty)$. -/
theorem hasDerivWithinAt_totalEnergy_dwcntSemigroup (p : NanotubeCoefficients) {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    {U₀ : EnergyPhaseSpace p} (hU₀ : U₀ ∈ (dwcntOperator p α β).domain) {t : ℝ} (ht : 0 ≤ t) :
    let U := fun s ↦ (dwcntSemigroup p α hα β hβ).toStronglyContinuousSemigroup.realOperator s U₀
    let hUt := dwcntSemigroup_mem_domain p hα hβ hU₀ t
    HasDerivWithinAt (fun s ↦ totalEnergy p (U s))
      (-p.γ₁ * ‖dirichletDeriv p ⟨(U t).uDot, dwcntOperator_uDot_mem ⟨U t, hUt⟩⟩ -
          (U t).vDot‖ ^ 2 -
        p.γ₂ * ‖neumannRpow p (α / 2)
          ⟨(U t).vDot, neumannRpow_domain_le p (by linarith [hα.2])
            (dwcntOperator_vDot_mem ⟨U t, hUt⟩)⟩‖ ^ 2 -
        p.γ₃ * ‖dirichletDeriv p ⟨(U t).yDot, dwcntOperator_yDot_mem ⟨U t, hUt⟩⟩ -
          (U t).zDot‖ ^ 2 -
        p.γ₄ * ‖neumannRpow p (β / 2)
          ⟨(U t).zDot, neumannRpow_domain_le p (by linarith [hβ.2])
            (dwcntOperator_zDot_mem ⟨U t, hUt⟩)⟩‖ ^ 2)
      (Set.Ici 0) t := by
  intro U hUt
  rw [← re_inner_dwcntOperator p hα hβ ⟨U t, hUt⟩, hasDerivWithinAt_iff_tendsto_slope]
  have hcl := (dwcntSemigroup_isClassicalSolution p hα hβ hU₀).1
  have hderiv : HasDerivWithinAt U (dwcntOperator p α β ⟨U t, hUt⟩) (Set.Ici 0) t := by
    simpa [LinearPMap.restrictScalars_apply] using hcl.hasDerivWithinAt ht
  have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hderiv
  have hcont : Tendsto (fun s ↦ U s + U t) (𝓝[Set.Ici 0 \ {t}] t) (𝓝 (U t + U t)) :=
    ((hcl.continuousOn t ht).mono Set.sdiff_subset).add tendsto_const_nhds
  have hlim : Tendsto (fun s ↦ (1 / 2 : ℝ) * (⟪slope U t s, U s + U t⟫_ℂ).re)
      (𝓝[Set.Ici 0 \ {t}] t)
      (𝓝 ((1 / 2 : ℝ) * (⟪dwcntOperator p α β ⟨U t, hUt⟩, U t + U t⟫_ℂ).re)) :=
    (Complex.continuous_re.continuousAt.tendsto.comp (hslope.inner hcont)).const_mul (1 / 2 : ℝ)
  rw [show (1 / 2 : ℝ) * (⟪dwcntOperator p α β ⟨U t, hUt⟩, U t + U t⟫_ℂ).re =
      (⟪dwcntOperator p α β ⟨U t, hUt⟩, U t⟫_ℂ).re by rw [inner_add_right, Complex.add_re]; ring]
    at hlim
  refine hlim.congr fun s ↦ ?_
  rw [slope_def_field, slope_def_module, totalEnergy_apply, totalEnergy_apply,
    ← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hsq : ‖U s‖ ^ 2 - ‖U t‖ ^ 2 = (⟪U s - U t, U s + U t⟫_ℂ).re := by
    rw [inner_sub_left, inner_add_right, inner_add_right, Complex.sub_re, Complex.add_re,
      Complex.add_re, re_inner_self_eq_norm_sq, re_inner_self_eq_norm_sq]
    have hsym := re_inner_sub_swap (U s) (U t)
    rw [Complex.sub_re] at hsym; linarith
  rw [← hsq]; ring

/-- Total mechanical energy is non-increasing along every DWCNT semigroup orbit on $[0, \infty)$.
-/
theorem antitoneOn_totalEnergy_dwcntSemigroup (p : NanotubeCoefficients) {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) (U₀ : EnergyPhaseSpace p) :
    AntitoneOn
      (fun t ↦ totalEnergy p
        ((dwcntSemigroup p α hα β hβ).toStronglyContinuousSemigroup.realOperator t U₀))
      (Set.Ici 0) := by
  intro s hs t ht hst
  dsimp only
  let S := dwcntSemigroup p α hα β hβ
  have hnorm : ‖S.toStronglyContinuousSemigroup.realOperator t U₀‖ ≤
      ‖S.toStronglyContinuousSemigroup.realOperator s U₀‖ := by
    rw [show S.toStronglyContinuousSemigroup.realOperator t U₀ =
      S.toStronglyContinuousSemigroup.realOperator (t - s)
        (S.toStronglyContinuousSemigroup.realOperator s U₀) by
      rw [← S.toStronglyContinuousSemigroup.realOperator_add_apply (t - s) s
        (sub_nonneg.mpr hst) hs, sub_add_cancel]]
    exact (ContinuousLinearMap.le_opNorm _ _).trans <|
      (mul_le_mul_of_nonneg_right (S.contracting_real (t - s)) (norm_nonneg _)).trans_eq (one_mul _)
  rw [totalEnergy_apply, totalEnergy_apply]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (by norm_num)

/-- Energy dissipation bound $\mathfrak{E}(U(t)) \le \mathfrak{E}(U_0)$ for all $t \ge 0$ and all
$U_0 \in \mathcal{H}$. -/
theorem totalEnergy_dwcntSemigroup_le (p : NanotubeCoefficients) {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (U₀ : EnergyPhaseSpace p) {t : ℝ} (ht : 0 ≤ t) :
    totalEnergy p ((dwcntSemigroup p α hα β hβ).toStronglyContinuousSemigroup.realOperator t U₀) ≤
      totalEnergy p U₀ := by
  simpa only [StronglyContinuousSemigroup.realOperator_zero_apply] using
    antitoneOn_totalEnergy_dwcntSemigroup p hα hβ U₀ (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht

private lemma contDiffOn_iteratedDomain_congr {p : NanotubeCoefficients}
    {G B : EnergyPhaseSpace p →ₗ.[ℂ] EnergyPhaseSpace p} (hGB : G = B) {k j : ℕ}
    {f : ℝ → EnergyPhaseSpace p} (hfG : ∀ t, f t ∈ G.domainPow j) (hfB : ∀ t, f t ∈ B.domainPow j)
    (hc : ContDiffOn ℝ (k - j : ℕ) (fun t ↦ (⟨f t, hfG t⟩ : G.IteratedDomainSpace j))
      (Set.Ici 0)) :
    ContDiffOn ℝ (k - j : ℕ) (fun t ↦ (⟨f t, hfB t⟩ : B.IteratedDomainSpace j)) (Set.Ici 0) := by
  subst hGB; exact hc

/-- **Higher-order Cauchy regularity in iterated operator domains**: for any $j \le k$ and initial
datum $U_0 \in \mathrm{dom}(\mathbb{B}^k)$, the DWCNT semigroup orbit belongs to
$C^{k - j}([0, \infty), \mathrm{dom}(\mathbb{B}^j))$. -/
theorem dwcntSemigroup_iteratedDomain_contDiffOn (p : NanotubeCoefficients) {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) {k j : ℕ} (hj : j ≤ k)
    {U₀ : EnergyPhaseSpace p} (hU₀ : U₀ ∈ (dwcntOperator p α β).domainPow k) :
    ContDiffOn ℝ (k - j : ℕ)
      (fun t : ℝ ↦
        (⟨(dwcntSemigroup p α hα β hβ).toStronglyContinuousSemigroup.realOperator t U₀,
          LinearPMap.domainPow_antitone _ hj (dwcntSemigroup_mem_domainPow p hα hβ k hU₀ t)⟩ :
          (dwcntOperator p α β).IteratedDomainSpace j))
      (Set.Ici 0) := by
  let S := (dwcntSemigroup p α hα β hβ).toStronglyContinuousSemigroup
  let hS := isComplexLinear_dwcntSemigroup p α hα β hβ
  have hU₀G : U₀ ∈ (S.complexGenerator hS).domainPow k := by
    rwa [complexGenerator_dwcntSemigroup p α hα β hβ]
  exact contDiffOn_iteratedDomain_congr (complexGenerator_dwcntSemigroup p α hα β hβ)
    (fun t ↦ S.realOperator_mem_complexDomainPow hS j (LinearPMap.domainPow_antitone _ hj hU₀G))
    (fun t ↦ LinearPMap.domainPow_antitone _ hj (dwcntSemigroup_mem_domainPow p hα hβ k hU₀ t))
    (S.realOperator_iteratedDomain_contDiffOn hS hj hU₀G)

/-- Ambient $C^k([0, \infty), \mathcal{H})$ regularity of the DWCNT semigroup orbit for
$U_0 \in \mathrm{dom}(\mathbb{B}^k)$. -/
theorem dwcntSemigroup_contDiffOn (p : NanotubeCoefficients) {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) (k : ℕ)
    {U₀ : EnergyPhaseSpace p} (hU₀ : U₀ ∈ (dwcntOperator p α β).domainPow k) :
    ContDiffOn ℝ k
      (fun t : ℝ ↦ (dwcntSemigroup p α hα β hβ).toStronglyContinuousSemigroup.realOperator t U₀)
      (Set.Ici 0) := by
  rw [← complexGenerator_dwcntSemigroup p α hα β hβ] at hU₀
  exact (dwcntSemigroup p α hα β hβ).toStronglyContinuousSemigroup
    |>.realOperator_contDiffOn_of_mem_complexDomainPow
      (isComplexLinear_dwcntSemigroup p α hα β hβ) k hU₀

/-- Concrete non-vacuity sanity witness on `NanotubeCoefficients.physical` at
$\alpha = \beta = 1/2$: zero lies in the resolvent set of $\mathbb{B}$ and the generated
contraction semigroup has complex infinitesimal generator $\mathbb{B}$. -/
theorem physical_dwcnt_wellPosedness_witness :
    let p := NanotubeCoefficients.physical
    let hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    (0 : ℂ) ∈ (dwcntOperator p (1 / 2) (1 / 2)).resolventSet ∧
      (dwcntSemigroup p (1 / 2) hhalf (1 / 2) hhalf).toStronglyContinuousSemigroup.complexGenerator
        (isComplexLinear_dwcntSemigroup p (1 / 2) hhalf (1 / 2) hhalf) =
          dwcntOperator p (1 / 2) (1 / 2) :=
  ⟨zero_mem_resolventSet_dwcntOperator _ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩,
    complexGenerator_dwcntSemigroup _ _ _ _ _⟩

end Papers.arxiv_2510_09865
