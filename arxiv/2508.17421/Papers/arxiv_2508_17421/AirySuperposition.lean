module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Colin Rogers and Adriana C. Briozzo,
"Moving boundary problems with Ermakov symmetry reduction: nonlinear superposition principle
and reciprocal transformation applications", arXiv:2508.17421,
https://arxiv.org/abs/2508.17421v2 (DOI: 10.46298/ocnmp.16483). Original paper copyright (c) 2025
Colin Rogers and Adriana C. Briozzo, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2508_17421.SymmetryReduction

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Classical Ermakov Reduction, Pinney Nonlinear Superposition, and Airy Profiles

Formalization of the classical Ermakov scaling `ε = -(3/2)^{1/3}`, Pinney nonlinear superposition
principle (`\label{reduction}`, Eqs. (6)–(9)), repaired Airy symmetry profile (Eq. (10)), and
counterexample disproof of the unamended positive-exponent Airy formula from Section 2
(Eqs. (6)–(10), `lines 213–232`) of Colin Rogers and Adriana C. Briozzo, *Moving boundary problems
with Ermakov symmetry reduction: nonlinear superposition principle and reciprocal transformation
applications* (`arXiv:2508.17421v2`, `OCNMP__3_.tex`).

## Main declarations

* `Papers.arxiv_2508_17421.ermakovScalingEps`,
  `Papers.arxiv_2508_17421.ermakovCouplingConst`,
  `Papers.arxiv_2508_17421.isZetaReducedSol_zero_iff_isErmakovSol`,
  `Papers.arxiv_2508_17421.wronskian_ne_zero_iff_linearIndependent_of_isHillLinearSol`,
  `Papers.arxiv_2508_17421.isZetaReducedSol_zero_ermakovSuperposition`,
  `Papers.arxiv_2508_17421.isZetaReducedSol_zero_ermakovSuperposition_of_linearIndependent`,
  `Papers.arxiv_2508_17421.isZetaReducedSolOn_zero_ermakovSuperposition`,
  `Papers.arxiv_2508_17421.isZetaReducedSol_zero_ermakovSuperposition_at`,
  `Papers.arxiv_2508_17421.isModulatedThirdOrderPDESolOn_ermakovSuperposition`: cube-root
  scaling `ε = -(3/2)^{1/3}` reducing `\label{zeta}` (`ζ = 0`) to `Ψ_{zz} + (z/2) Ψ = k^* Ψ^{-3}`
  and Pinney's nonlinear superposition principle.
* `Papers.arxiv_2508_17421.airySymmetryProfile`,
  `Papers.arxiv_2508_17421.isZetaReducedSol_zero_airySymmetryProfile`,
  `Papers.arxiv_2508_17421.isZetaReducedSolOn_zero_airySymmetryProfile`,
  `Papers.arxiv_2508_17421.isReducedThirdOrderODESol_airySymmetryProfile`,
  `Papers.arxiv_2508_17421.isModulatedThirdOrderPDESolOn_airySymmetryProfile`,
  `Papers.arxiv_2508_17421.exists_posDef_airySymmetryProfile_eq_at`: repaired Airy superposition
  profile and prescribed-value solvability.
* `Papers.arxiv_2508_17421.printedAirySymmetryProfile`,
  `Papers.arxiv_2508_17421.isErmakovSol_printedAirySymmetryProfile_one_zero_one`,
  `Papers.arxiv_2508_17421.not_isErmakovSolOn_printedAirySymmetryProfile_one_zero_one`,
  `Papers.arxiv_2508_17421.not_isZetaReducedSolOn_zero_printedAirySymmetryProfile_one_zero_one`:
  Section 2 exponent counterexample refuting the unamended positive-exponent Airy formula on
  `(0, γ)`.
-/

public section

namespace Papers.arxiv_2508_17421

open Filter Set
open scoped ContDiff Topology

/-! ### 1. Classical Ermakov Reduction (`ζ = 0`) and Pinney Superposition -/

/-- Cube-root spatial scaling constant `ε = -(3 / 2)^{1 / 3}` mapping `\label{zeta}` (`ζ = 0`)
via `ξ = ε z` to `Ψ_{zz} + (z / 2) Ψ = k^* Ψ^{-3}`. -/
noncomputable def ermakovScalingEps : ℝ := -((3 / 2 : ℝ) ^ (1 / 3 : ℝ))

/-- Definitional unfolding of `Papers.arxiv_2508_17421.ermakovScalingEps`. -/
theorem ermakovScalingEps_def :
    ermakovScalingEps = -((3 / 2 : ℝ) ^ (1 / 3 : ℝ)) := by rfl

/-- Strict negativity of `Papers.arxiv_2508_17421.ermakovScalingEps`. -/
theorem ermakovScalingEps_neg : ermakovScalingEps < 0 := by
  rw [ermakovScalingEps_def]
  exact neg_lt_zero.mpr (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 2) (1 / 3 : ℝ))

/-- Nonvanishing of `Papers.arxiv_2508_17421.ermakovScalingEps`. -/
theorem ermakovScalingEps_ne_zero : ermakovScalingEps ≠ 0 := ermakovScalingEps_neg.ne

/-- Cube identity `ermakovScalingEps ^ 3 = -3 / 2`. -/
@[simp, grind =] theorem ermakovScalingEps_pow_three : ermakovScalingEps ^ 3 = -3 / 2 := by
  rw [ermakovScalingEps_def, Odd.neg_pow (by decide : Odd 3),
    ← Real.rpow_natCast ((3 / 2 : ℝ) ^ (1 / 3 : ℝ)) 3,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 2),
    show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num, Real.rpow_one]
  norm_num

/-- Uniqueness of the real cube-root scaling constant: any `ε : ℝ` satisfying `ε ^ 3 = -3 / 2`
equals `Papers.arxiv_2508_17421.ermakovScalingEps`. -/
theorem ermakovScalingEps_eq_of_pow_three {ε : ℝ} (h : ε ^ 3 = -3 / 2) :
    ε = ermakovScalingEps :=
  (by decide : Odd 3).strictMono_pow.injective (h.trans ermakovScalingEps_pow_three.symm)

/-- Rescaled Ermakov coupling constant `k^*(λ) = λ ε^2 / 3`. -/
noncomputable def ermakovCouplingConst (lam : ℝ) : ℝ := lam * ermakovScalingEps ^ 2 / 3

/-- Definitional unfolding of `Papers.arxiv_2508_17421.ermakovCouplingConst`. -/
theorem ermakovCouplingConst_def :
    ermakovCouplingConst = fun lam ↦ lam * ermakovScalingEps ^ 2 / 3 := by rfl

@[simp, grind =] theorem ermakovCouplingConst_apply (lam : ℝ) :
    ermakovCouplingConst lam = lam * ermakovScalingEps ^ 2 / 3 := by rfl

/-- Sign preservation `0 < ermakovCouplingConst lam ↔ 0 < lam`. -/
theorem ermakovCouplingConst_pos_iff {lam : ℝ} : 0 < ermakovCouplingConst lam ↔ 0 < lam := by
  rw [ermakovCouplingConst_apply, mul_div_assoc]
  exact mul_pos_iff_of_pos_right
    (div_pos (sq_pos_of_ne_zero ermakovScalingEps_ne_zero) zero_lt_three)

/-- **Subset equivalence between `Papers.arxiv_2508_17421.IsZetaReducedSolOn` (`ζ = 0`) and
`ODE.IsErmakovSolOn`** under `ξ = ermakovScalingEps * z`. -/
theorem isZetaReducedSolOn_zero_iff_isErmakovSolOn {lam : ℝ} {Ψ : ℝ → ℝ} {I : Set ℝ} :
    IsZetaReducedSolOn lam 0 Ψ I ↔
      ODE.IsErmakovSolOn (fun z ↦ z / 2) (ermakovCouplingConst lam)
        (fun z ↦ Ψ (ermakovScalingEps * z)) {z : ℝ | ermakovScalingEps * z ∈ I} := by
  have heps : ermakovScalingEps ≠ 0 := ermakovScalingEps_ne_zero
  have hderiv1 : deriv (fun w ↦ Ψ (ermakovScalingEps * w)) =
      fun w ↦ ermakovScalingEps * deriv Ψ (ermakovScalingEps * w) :=
    funext fun w ↦ by simpa [smul_eq_mul] using deriv_comp_mul_left ermakovScalingEps Ψ w
  rw [isZetaReducedSolOn_iff, ODE.isErmakovSolOn_iff]
  constructor
  · intro h z hz
    obtain ⟨hne, hd0, hd1, hode⟩ := h (ermakovScalingEps * z) hz
    refine ⟨hne, (diffAt_comp_mul_const_iff heps).mpr hd0,
      hderiv1 ▸ ((diffAt_comp_mul_const_iff heps).mpr hd1).const_mul ermakovScalingEps, ?_⟩
    rw [deriv2_comp_mul_const, ermakovCouplingConst_apply,
      show deriv (deriv Ψ) (ermakovScalingEps * z) =
        (1 / 3) * (ermakovScalingEps * z) * Ψ (ermakovScalingEps * z) +
          (lam / 3) * (Ψ (ermakovScalingEps * z)) ^ (-3 : ℤ) by linarith]
    linear_combination (1 / 3) * z * Ψ (ermakovScalingEps * z) * ermakovScalingEps_pow_three
  · intro h ξ hξ
    let z := ξ / ermakovScalingEps
    have hz_eq : ermakovScalingEps * z = ξ := mul_div_cancel₀ ξ heps
    obtain ⟨hne, hd0, hd1, hode⟩ := h z (by simpa [hz_eq] using hξ)
    rw [hderiv1] at hd1
    have hd0' := (diffAt_comp_mul_const_iff heps).mp hd0
    have hd1' := (diffAt_comp_mul_const_iff heps).mp ((diffAt_const_mul_iff heps).mp hd1)
    rw [deriv2_comp_mul_const, ermakovCouplingConst_apply] at hode
    have hmul : ermakovScalingEps ^ 2 *
        (deriv (deriv Ψ) (ermakovScalingEps * z) -
          (1 / 3) * (ermakovScalingEps * z) * Ψ (ermakovScalingEps * z) -
          (lam / 3) * (Ψ (ermakovScalingEps * z)) ^ (-3 : ℤ)) = 0 := by
      linear_combination
        hode - (1 / 3) * z * Ψ (ermakovScalingEps * z) * ermakovScalingEps_pow_three
    have hode' := (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 heps)
    rw [hz_eq] at hne hd0' hd1' hode'
    exact ⟨hne, hd0', hd1', hode'⟩

/-- **Open-interval equivalence between `Papers.arxiv_2508_17421.IsZetaReducedSolOn` (`ζ = 0`)
on `(α, β)` and `ODE.IsErmakovSolOn` on `(β / ε, α / ε)`.** -/
theorem isZetaReducedSolOn_zero_Ioo_iff_isErmakovSolOn {lam α β : ℝ} {Ψ : ℝ → ℝ} :
    IsZetaReducedSolOn lam 0 Ψ (Set.Ioo α β) ↔
      ODE.IsErmakovSolOn (fun z ↦ z / 2) (ermakovCouplingConst lam)
        (fun z ↦ Ψ (ermakovScalingEps * z))
        (Set.Ioo (β / ermakovScalingEps) (α / ermakovScalingEps)) := by
  rw [isZetaReducedSolOn_zero_iff_isErmakovSolOn]
  have hset : {z : ℝ | ermakovScalingEps * z ∈ Set.Ioo α β} =
      Set.Ioo (β / ermakovScalingEps) (α / ermakovScalingEps) := by
    ext z
    change α < ermakovScalingEps * z ∧ ermakovScalingEps * z < β ↔
      β / ermakovScalingEps < z ∧ z < α / ermakovScalingEps
    rw [mul_comm ermakovScalingEps z, ← lt_div_iff_of_neg ermakovScalingEps_neg,
      ← div_lt_iff_of_neg ermakovScalingEps_neg, and_comm]
  rw [hset]

/-- **Global equivalence between `Papers.arxiv_2508_17421.IsZetaReducedSol` (`ζ = 0`) and
`ODE.IsErmakovSol`.** -/
theorem isZetaReducedSol_zero_iff_isErmakovSol {lam : ℝ} {Ψ : ℝ → ℝ} :
    IsZetaReducedSol lam 0 Ψ ↔
      ODE.IsErmakovSol (fun z ↦ z / 2) (ermakovCouplingConst lam)
        (fun z ↦ Ψ (ermakovScalingEps * z)) := by
  rw [← isZetaReducedSolOn_univ, isZetaReducedSolOn_zero_iff_isErmakovSolOn,
    show {z : ℝ | ermakovScalingEps * z ∈ (Set.univ : Set ℝ)} = Set.univ by ext; simp,
    ODE.isErmakovSolOn_univ]

/-- Inverse-scaling form of the global Ermakov equivalence. -/
theorem isErmakovSol_iff_isZetaReducedSol_zero_div {lam : ℝ} {Φ : ℝ → ℝ} :
    ODE.IsErmakovSol (fun z ↦ z / 2) (ermakovCouplingConst lam) Φ ↔
      IsZetaReducedSol lam 0 (fun ξ ↦ Φ (ξ / ermakovScalingEps)) := by
  rw [isZetaReducedSol_zero_iff_isErmakovSol]
  have hcomp : (fun z ↦ Φ (ermakovScalingEps * z / ermakovScalingEps)) = Φ := by
    ext z; rw [mul_div_cancel_left₀ z ermakovScalingEps_ne_zero]
  rw [hcomp]

/-- **General Pinney nonlinear superposition for the `ζ = 0` symmetry reduction.** -/
theorem isZetaReducedSol_zero_ermakovSuperposition {lam c₁ c₂ c₃ : ℝ} {Ω₁ Ω₂ : ℝ → ℝ}
    (h₁ : ODE.IsHillLinearSol (fun z ↦ z / 2) Ω₁) (h₂ : ODE.IsHillLinearSol (fun z ↦ z / 2) Ω₂)
    (hpos : ∀ z : ℝ, 0 < ODE.ermakovQuadForm c₁ c₂ c₃ Ω₁ Ω₂ z)
    (hW : Ω₁ 0 * deriv Ω₂ 0 - deriv Ω₁ 0 * Ω₂ 0 ≠ 0)
    (hdet : c₁ * c₃ - c₂ ^ 2 =
      ermakovCouplingConst lam / (Ω₁ 0 * deriv Ω₂ 0 - deriv Ω₁ 0 * Ω₂ 0) ^ 2) :
    IsZetaReducedSol lam 0
      (fun ξ ↦ ODE.ermakovSuperposition c₁ c₂ c₃ Ω₁ Ω₂ (ξ / ermakovScalingEps)) :=
  isErmakovSol_iff_isZetaReducedSol_zero_div.mp
    (ODE.isErmakovSol_ermakovSuperposition_of_wronskian h₁ h₂ hpos hW hdet)

/-- For global solutions `Ω₁, Ω₂` of the auxiliary linear equation `Ω'' + (z / 2) Ω = 0`,
nonvanishing of their Wronskian at `0` is equivalent to `ℝ`-linear independence. -/
theorem wronskian_ne_zero_iff_linearIndependent_of_isHillLinearSol {Ω₁ Ω₂ : ℝ → ℝ}
    (h₁ : ODE.IsHillLinearSol (fun z ↦ z / 2) Ω₁)
    (h₂ : ODE.IsHillLinearSol (fun z ↦ z / 2) Ω₂) :
    Ω₁ 0 * deriv Ω₂ 0 - deriv Ω₁ 0 * Ω₂ 0 ≠ 0 ↔ LinearIndependent ℝ ![Ω₁, Ω₂] := by
  constructor
  · intro hW
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 : c 0 * Ω₁ 0 + c 1 * Ω₂ 0 = 0 := by
      simpa [Fin.sum_univ_two] using congr_fun hc 0
    have hd_fun : (fun z ↦ c 0 * Ω₁ z + c 1 * Ω₂ z) = fun _ ↦ 0 := by
      ext z
      simpa [Fin.sum_univ_two] using congr_fun hc z
    have hd0_at : HasDerivAt (fun z ↦ c 0 * Ω₁ z + c 1 * Ω₂ z)
        (c 0 * deriv Ω₁ 0 + c 1 * deriv Ω₂ 0) 0 :=
      ((h₁ 0).1.hasDerivAt.const_mul (c 0)).add ((h₂ 0).1.hasDerivAt.const_mul (c 1))
    have hd0 : c 0 * deriv Ω₁ 0 + c 1 * deriv Ω₂ 0 = 0 := by
      have hzero : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 0 := hasDerivAt_const 0 0
      rw [← hd_fun] at hzero
      exact hd0_at.unique hzero
    have hc0 : c 0 = 0 := (mul_eq_zero.mp (by
      linear_combination deriv Ω₂ 0 * h0 - Ω₂ 0 * hd0)).resolve_right hW
    have hc1 : c 1 = 0 := (mul_eq_zero.mp (by
      linear_combination Ω₁ 0 * hd0 - deriv Ω₁ 0 * h0)).resolve_right hW
    intro i
    fin_cases i
    · exact hc0
    · exact hc1
  · intro hli
    by_contra hW
    obtain ⟨a, b, hab, h0, hd0⟩ : ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
        a * Ω₁ 0 + b * Ω₂ 0 = 0 ∧ a * deriv Ω₁ 0 + b * deriv Ω₂ 0 = 0 := by
      by_cases h1 : Ω₁ 0 = 0
      · by_cases h1' : deriv Ω₁ 0 = 0
        · exact ⟨1, 0, Or.inl one_ne_zero, by simp [h1], by simp [h1']⟩
        · exact ⟨-deriv Ω₂ 0, deriv Ω₁ 0, Or.inr h1', by linear_combination -hW, by ring⟩
      · exact ⟨-Ω₂ 0, Ω₁ 0, Or.inr h1, by ring, by linear_combination hW⟩
    let Ω : ℝ → ℝ := fun z ↦ a * Ω₁ z + b * Ω₂ z
    have hΩ : ODE.IsHillLinearSol (fun z ↦ z / 2) Ω := (h₁.const_mul a).add (h₂.const_mul b)
    let s : ℝ := ODE.airyErmakovScale
    have hs_ne : s ≠ 0 := ODE.airyErmakovScale_ne_zero
    have hs3 : s ^ 3 = -1 / 2 := ODE.airyErmakovScale_pow_three
    let y : ℝ → ℝ := fun x ↦ Ω (x / s)
    have hy_at : ∀ x : ℝ, HasDerivAt y (deriv Ω (x / s) / s) x := fun x ↦ by
      have h1 := (hΩ.differentiable (x / s)).hasDerivAt.comp x ((hasDerivAt_id' x).div_const s)
      exact h1.congr_deriv (by ring)
    have hy : Differentiable ℝ y := fun x ↦ (hy_at x).differentiableAt
    have hy_deriv : deriv y = fun x ↦ deriv Ω (x / s) / s := funext fun x ↦ (hy_at x).deriv
    have hy'_at : ∀ x : ℝ, HasDerivAt (deriv y) (x * y x) x := fun x ↦ by
      rw [hy_deriv]
      have h2 := ((hΩ.differentiable_deriv (x / s)).hasDerivAt.comp x
        ((hasDerivAt_id' x).div_const s)).div_const s
      refine h2.congr_deriv ?_
      rw [hΩ.deriv_deriv_eq (x / s)]
      have hdiv : -(x / s / 2) * Ω (x / s) * (1 / s) / s = -(x * y x) / (2 * s ^ 3) := by
        dsimp only [y]; field_simp [hs_ne]
      rw [hdiv, hs3]; ring
    have hy' : Differentiable ℝ (deriv y) := fun x ↦ (hy'_at x).differentiableAt
    have hode_y : ∀ x : ℝ, deriv (deriv y) x = x * y x := fun x ↦ (hy'_at x).deriv
    have hy0 : y 0 = 0 := by simpa only [y, Ω, zero_div] using h0
    have hdΩ0 : deriv Ω 0 = 0 := by
      have hd := ((h₁ 0).1.hasDerivAt.const_mul a).add ((h₂ 0).1.hasDerivAt.const_mul b)
      exact hd.deriv.trans hd0
    have hy'0 : deriv y 0 = 0 := by rw [hy_deriv]; dsimp only; rw [zero_div, hdΩ0, zero_div]
    have hy_zero : ∀ x : ℝ, y x = 0 := fun x ↦ by
      have hrep := Real.eq_mul_airyAi_add_mul_airyBi_of_deriv_deriv_eq hy hy' hode_y x
      simpa [hy0, hy'0] using hrep
    have hΩ_zero : ∀ z : ℝ, Ω z = 0 := fun z ↦ by
      simpa [y, mul_div_cancel_left₀ z hs_ne] using hy_zero (s * z)
    have hcomb : ∑ i : Fin 2, (![a, b] i) • (![Ω₁, Ω₂] i) = 0 := by
      ext z
      simp only [Finset.sum_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      exact hΩ_zero z
    have hc := (Fintype.linearIndependent_iff.mp hli) ![a, b] hcomb
    rcases hab with ha | hb
    · exact ha (by simpa using hc 0)
    · exact hb (by simpa using hc 1)

/-- **General Pinney nonlinear superposition for the `ζ = 0` symmetry reduction** assuming linear
independence of `Ω₁, Ω₂` directly as in Eq. (8) (`line 220` of `OCNMP__3_.tex`). -/
theorem isZetaReducedSol_zero_ermakovSuperposition_of_linearIndependent
    {lam c₁ c₂ c₃ : ℝ} {Ω₁ Ω₂ : ℝ → ℝ}
    (h₁ : ODE.IsHillLinearSol (fun z ↦ z / 2) Ω₁) (h₂ : ODE.IsHillLinearSol (fun z ↦ z / 2) Ω₂)
    (hpos : ∀ z : ℝ, 0 < ODE.ermakovQuadForm c₁ c₂ c₃ Ω₁ Ω₂ z)
    (hli : LinearIndependent ℝ ![Ω₁, Ω₂])
    (hdet : c₁ * c₃ - c₂ ^ 2 =
      ermakovCouplingConst lam / (Ω₁ 0 * deriv Ω₂ 0 - deriv Ω₁ 0 * Ω₂ 0) ^ 2) :
    IsZetaReducedSol lam 0
      (fun ξ ↦ ODE.ermakovSuperposition c₁ c₂ c₃ Ω₁ Ω₂ (ξ / ermakovScalingEps)) :=
  isZetaReducedSol_zero_ermakovSuperposition h₁ h₂ hpos
    ((wronskian_ne_zero_iff_linearIndependent_of_isHillLinearSol h₁ h₂).mpr hli) hdet

/-- **Open-set Pinney nonlinear superposition for the `ζ = 0` symmetry reduction.** Applies for
general `lam, c₁, c₂, c₃ : ℝ` (including `lam ≤ 0`) on any open set `I ⊆ ℝ` where the quadratic
form `ODE.ermakovQuadForm c₁ c₂ c₃ Ω₁ Ω₂ (ξ / ermakovScalingEps)` is strictly positive. -/
theorem isZetaReducedSolOn_zero_ermakovSuperposition {lam c₁ c₂ c₃ : ℝ} {Ω₁ Ω₂ : ℝ → ℝ}
    {I : Set ℝ} (hI : IsOpen I)
    (h₁ : ODE.IsHillLinearSol (fun z ↦ z / 2) Ω₁) (h₂ : ODE.IsHillLinearSol (fun z ↦ z / 2) Ω₂)
    (hpos : ∀ ξ ∈ I, 0 < ODE.ermakovQuadForm c₁ c₂ c₃ Ω₁ Ω₂ (ξ / ermakovScalingEps))
    (hW : Ω₁ 0 * deriv Ω₂ 0 - deriv Ω₁ 0 * Ω₂ 0 ≠ 0)
    (hdet : c₁ * c₃ - c₂ ^ 2 =
      ermakovCouplingConst lam / (Ω₁ 0 * deriv Ω₂ 0 - deriv Ω₁ 0 * Ω₂ 0) ^ 2) :
    IsZetaReducedSolOn lam 0
      (fun ξ ↦ ODE.ermakovSuperposition c₁ c₂ c₃ Ω₁ Ω₂ (ξ / ermakovScalingEps)) I := by
  rw [isZetaReducedSolOn_zero_iff_isErmakovSolOn]
  have hcomp : (fun z ↦ ODE.ermakovSuperposition c₁ c₂ c₃ Ω₁ Ω₂
      (ermakovScalingEps * z / ermakovScalingEps)) = ODE.ermakovSuperposition c₁ c₂ c₃ Ω₁ Ω₂ := by
    ext z; rw [mul_div_cancel_left₀ z ermakovScalingEps_ne_zero]
  rw [hcomp]
  let S : Set ℝ := {z : ℝ | ermakovScalingEps * z ∈ I}
  have hS : IsOpen S := hI.preimage (continuous_const.mul continuous_id)
  refine ODE.isErmakovSolOn_ermakovSuperposition hS (h₁.isHillLinearSolOn S)
    (h₂.isHillLinearSolOn S) (fun z hz ↦ ?_) (fun z _ ↦ ?_)
  · simpa only [mul_div_cancel_left₀ z ermakovScalingEps_ne_zero] using
      hpos (ermakovScalingEps * z) hz
  · rw [ODE.wronskian_eq_of_isHillLinearSol h₁ h₂ z 0, hdet,
      div_mul_cancel₀ _ (pow_ne_zero 2 hW)]

/-- **General Pinney nonlinear superposition for the `ζ = 0` symmetry reduction** normalized at
an arbitrary base point `z₀ : ℝ`. -/
theorem isZetaReducedSol_zero_ermakovSuperposition_at {lam c₁ c₂ c₃ z₀ : ℝ} {Ω₁ Ω₂ : ℝ → ℝ}
    (h₁ : ODE.IsHillLinearSol (fun z ↦ z / 2) Ω₁) (h₂ : ODE.IsHillLinearSol (fun z ↦ z / 2) Ω₂)
    (hpos : ∀ z : ℝ, 0 < ODE.ermakovQuadForm c₁ c₂ c₃ Ω₁ Ω₂ z)
    (hW : Ω₁ z₀ * deriv Ω₂ z₀ - deriv Ω₁ z₀ * Ω₂ z₀ ≠ 0)
    (hdet : c₁ * c₃ - c₂ ^ 2 =
      ermakovCouplingConst lam / (Ω₁ z₀ * deriv Ω₂ z₀ - deriv Ω₁ z₀ * Ω₂ z₀) ^ 2) :
    IsZetaReducedSol lam 0
      (fun ξ ↦ ODE.ermakovSuperposition c₁ c₂ c₃ Ω₁ Ω₂ (ξ / ermakovScalingEps)) := by
  have hW_eq : Ω₁ 0 * deriv Ω₂ 0 - deriv Ω₁ 0 * Ω₂ 0 =
      Ω₁ z₀ * deriv Ω₂ z₀ - deriv Ω₁ z₀ * Ω₂ z₀ :=
    ODE.wronskian_eq_of_isHillLinearSol h₁ h₂ 0 z₀
  exact isZetaReducedSol_zero_ermakovSuperposition h₁ h₂ hpos (hW_eq ▸ hW) (hW_eq ▸ hdet)

/-- Positive-definite specialization of
`Papers.arxiv_2508_17421.isZetaReducedSol_zero_ermakovSuperposition` when `0 < c₁` and
`0 < lam`. -/
theorem isZetaReducedSol_zero_ermakovSuperposition_of_pos {lam c₁ c₂ c₃ : ℝ} {Ω₁ Ω₂ : ℝ → ℝ}
    (h₁ : ODE.IsHillLinearSol (fun z ↦ z / 2) Ω₁) (h₂ : ODE.IsHillLinearSol (fun z ↦ z / 2) Ω₂)
    (hc₁ : 0 < c₁) (hlam : 0 < lam) (hW : Ω₁ 0 * deriv Ω₂ 0 - deriv Ω₁ 0 * Ω₂ 0 ≠ 0)
    (hdet : c₁ * c₃ - c₂ ^ 2 =
      ermakovCouplingConst lam / (Ω₁ 0 * deriv Ω₂ 0 - deriv Ω₁ 0 * Ω₂ 0) ^ 2) :
    IsZetaReducedSol lam 0
      (fun ξ ↦ ODE.ermakovSuperposition c₁ c₂ c₃ Ω₁ Ω₂ (ξ / ermakovScalingEps)) :=
  isErmakovSol_iff_isZetaReducedSol_zero_div.mp
    (ODE.isErmakovSol_ermakovSuperposition_of_pos_of_wronskian h₁ h₂ hc₁
      (ermakovCouplingConst_pos_iff.mpr hlam) hW hdet)

/-- **General Pinney nonlinear superposition for the reduced third-order ODE.** -/
theorem isReducedThirdOrderODESol_ermakovSuperposition {lam c₁ c₂ c₃ : ℝ} {Ω₁ Ω₂ : ℝ → ℝ}
    (h₁ : ODE.IsHillLinearSol (fun z ↦ z / 2) Ω₁) (h₂ : ODE.IsHillLinearSol (fun z ↦ z / 2) Ω₂)
    (hpos : ∀ z : ℝ, 0 < ODE.ermakovQuadForm c₁ c₂ c₃ Ω₁ Ω₂ z)
    (hW : Ω₁ 0 * deriv Ω₂ 0 - deriv Ω₁ 0 * Ω₂ 0 ≠ 0)
    (hdet : c₁ * c₃ - c₂ ^ 2 =
      ermakovCouplingConst lam / (Ω₁ 0 * deriv Ω₂ 0 - deriv Ω₁ 0 * Ω₂ 0) ^ 2) :
    IsReducedThirdOrderODESol lam
      (fun ξ ↦ ODE.ermakovSuperposition c₁ c₂ c₃ Ω₁ Ω₂ (ξ / ermakovScalingEps)) :=
  (isZetaReducedSol_zero_ermakovSuperposition h₁ h₂ hpos hW hdet).isReducedThirdOrderODESol

/-- **General Pinney nonlinear superposition for the temporally modulated PDE** (`μ = -2`). -/
theorem isModulatedThirdOrderPDESolOn_ermakovSuperposition {lam a c₁ c₂ c₃ : ℝ} {Ω₁ Ω₂ : ℝ → ℝ}
    (h₁ : ODE.IsHillLinearSol (fun z ↦ z / 2) Ω₁) (h₂ : ODE.IsHillLinearSol (fun z ↦ z / 2) Ω₂)
    (hpos : ∀ z : ℝ, 0 < ODE.ermakovQuadForm c₁ c₂ c₃ Ω₁ Ω₂ z)
    (hW : Ω₁ 0 * deriv Ω₂ 0 - deriv Ω₁ 0 * Ω₂ 0 ≠ 0)
    (hdet : c₁ * c₃ - c₂ ^ 2 =
      ermakovCouplingConst lam / (Ω₁ 0 * deriv Ω₂ 0 - deriv Ω₁ 0 * Ω₂ 0) ^ 2) :
    IsModulatedThirdOrderPDESolOn lam a (-2)
      (ermakovSimilarityAnsatz a
        (fun ξ ↦ ODE.ermakovSuperposition c₁ c₂ c₃ Ω₁ Ω₂ (ξ / ermakovScalingEps)))
      {p : ℝ × ℝ | 0 < p.2 + a} :=
  (isZetaReducedSol_zero_ermakovSuperposition h₁ h₂ hpos hW hdet)
    |>.isModulatedThirdOrderPDESolOn_ermakovSimilarityAnsatz

/-! ### 2. Airy Symmetry Profile and Source Erratum Counterexample -/

/-- Exact cube-root simplification `-2^{-1 / 3} / ermakovScalingEps = 3^{-1 / 3}`. -/
theorem neg_two_rpow_neg_third_div_ermakovScalingEps :
    -((2 : ℝ) ^ (-1 / 3 : ℝ)) / ermakovScalingEps = (3 : ℝ) ^ (-1 / 3 : ℝ) := by
  rw [ermakovScalingEps_def, neg_div_neg_eq,
    Real.div_rpow (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (0 : ℝ) ≤ 2) (1 / 3 : ℝ),
    div_div_eq_mul_div, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    show (-1 / 3 : ℝ) + 1 / 3 = 0 by norm_num, Real.rpow_zero, one_div,
    ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), show -(1 / 3 : ℝ) = -1 / 3 by norm_num]

/-- Identifies `ODE.airyErmakovScale * (ξ / ermakovScalingEps)` with
`-2^{-1 / 3} * ξ / ermakovScalingEps`. -/
theorem airyErmakovScale_mul_div_ermakovScalingEps (ξ : ℝ) :
    ODE.airyErmakovScale * (ξ / ermakovScalingEps) =
      -(2 : ℝ) ^ (-1 / 3 : ℝ) * ξ / ermakovScalingEps := by
  rw [ODE.airyErmakovScale_def, mul_div_assoc]

/-- Repaired Airy symmetry profile
`Ψ(ξ) = √(c₁ Ai(-2^{-1/3} ξ / ε)^2 + 2 c₂ Ai(-2^{-1/3} ξ / ε) Bi(-2^{-1/3} ξ / ε) +
c₃ Bi(-2^{-1/3} ξ / ε)^2)`. -/
noncomputable def airySymmetryProfile (c₁ c₂ c₃ : ℝ) (ξ : ℝ) : ℝ :=
  Real.sqrt
    (c₁ * Real.airyAi (-(2 : ℝ) ^ (-1 / 3 : ℝ) * ξ / ermakovScalingEps) ^ 2 +
      2 * c₂ * Real.airyAi (-(2 : ℝ) ^ (-1 / 3 : ℝ) * ξ / ermakovScalingEps) *
        Real.airyBi (-(2 : ℝ) ^ (-1 / 3 : ℝ) * ξ / ermakovScalingEps) +
      c₃ * Real.airyBi (-(2 : ℝ) ^ (-1 / 3 : ℝ) * ξ / ermakovScalingEps) ^ 2)

/-- Definitional unfolding of `Papers.arxiv_2508_17421.airySymmetryProfile`. -/
theorem airySymmetryProfile_def (c₁ c₂ c₃ : ℝ) :
    airySymmetryProfile c₁ c₂ c₃ = fun ξ ↦ Real.sqrt
      (c₁ * Real.airyAi (-(2 : ℝ) ^ (-1 / 3 : ℝ) * ξ / ermakovScalingEps) ^ 2 +
        2 * c₂ * Real.airyAi (-(2 : ℝ) ^ (-1 / 3 : ℝ) * ξ / ermakovScalingEps) *
          Real.airyBi (-(2 : ℝ) ^ (-1 / 3 : ℝ) * ξ / ermakovScalingEps) +
        c₃ * Real.airyBi (-(2 : ℝ) ^ (-1 / 3 : ℝ) * ξ / ermakovScalingEps) ^ 2) := by rfl

@[simp, grind =] theorem airySymmetryProfile_apply (c₁ c₂ c₃ ξ : ℝ) :
    airySymmetryProfile c₁ c₂ c₃ ξ = Real.sqrt
      (c₁ * Real.airyAi (-(2 : ℝ) ^ (-1 / 3 : ℝ) * ξ / ermakovScalingEps) ^ 2 +
        2 * c₂ * Real.airyAi (-(2 : ℝ) ^ (-1 / 3 : ℝ) * ξ / ermakovScalingEps) *
          Real.airyBi (-(2 : ℝ) ^ (-1 / 3 : ℝ) * ξ / ermakovScalingEps) +
        c₃ * Real.airyBi (-(2 : ℝ) ^ (-1 / 3 : ℝ) * ξ / ermakovScalingEps) ^ 2) := by rfl

/-- Identifies `Papers.arxiv_2508_17421.airySymmetryProfile` with `ODE.ermakovSuperposition`
in the scaled Airy basis evaluated at `ξ / ermakovScalingEps`. -/
theorem airySymmetryProfile_eq_ermakovSuperposition (c₁ c₂ c₃ ξ : ℝ) :
    airySymmetryProfile c₁ c₂ c₃ ξ = ODE.ermakovSuperposition c₁ c₂ c₃ ODE.airyErmakovAi
      ODE.airyErmakovBi (ξ / ermakovScalingEps) := by
  rw [airySymmetryProfile_apply, ODE.ermakovSuperposition_apply, ODE.ermakovQuadForm_apply,
    ODE.airyErmakovAi_apply, ODE.airyErmakovBi_apply, airyErmakovScale_mul_div_ermakovScalingEps]

/-- Evaluates `Papers.arxiv_2508_17421.airySymmetryProfile` at `ermakovScalingEps * z`. -/
theorem airySymmetryProfile_mul_ermakovScalingEps (c₁ c₂ c₃ z : ℝ) :
    airySymmetryProfile c₁ c₂ c₃ (ermakovScalingEps * z) =
      ODE.ermakovSuperposition c₁ c₂ c₃ ODE.airyErmakovAi ODE.airyErmakovBi z := by
  rw [airySymmetryProfile_eq_ermakovSuperposition,
    mul_div_cancel_left₀ z ermakovScalingEps_ne_zero]

/-- Smoothness (`ContDiff ℝ ∞`) of `Papers.arxiv_2508_17421.airySymmetryProfile` when
`0 < c₁` and `0 < c₁ * c₃ - c₂ ^ 2`. -/
theorem contDiff_airySymmetryProfile {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (hdet : 0 < c₁ * c₃ - c₂ ^ 2) :
    ContDiff ℝ ∞ (airySymmetryProfile c₁ c₂ c₃) := by
  rw [funext (airySymmetryProfile_eq_ermakovSuperposition c₁ c₂ c₃)]
  exact (ODE.contDiff_ermakovSuperposition ODE.contDiff_airyErmakovAi ODE.contDiff_airyErmakovBi
    fun z ↦ ODE.ermakovQuadForm_pos hc₁ hdet
      (ODE.airyErmakovAi_ne_zero_or_airyErmakovBi_ne_zero z)).comp
    (contDiff_id.div_const ermakovScalingEps)

/-- Global strict positivity of `Papers.arxiv_2508_17421.airySymmetryProfile` when `0 < c₁` and
`0 < c₁ * c₃ - c₂ ^ 2`. -/
theorem airySymmetryProfile_pos {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (hdet : 0 < c₁ * c₃ - c₂ ^ 2)
    (ξ : ℝ) : 0 < airySymmetryProfile c₁ c₂ c₃ ξ := by
  rw [airySymmetryProfile_eq_ermakovSuperposition]
  exact ODE.ermakovSuperposition_pos hc₁ hdet
    (ODE.airyErmakovAi_ne_zero_or_airyErmakovBi_ne_zero (ξ / ermakovScalingEps))

/-- **Airy symmetry reduction theorem for `\label{zeta}` (`ζ = 0`).** Whenever `0 < c₁`,
`0 < c₁ * c₃ - c₂ ^ 2`, and
`c₁ * c₃ - c₂ ^ 2 = ermakovCouplingConst lam / (airyErmakovScale / π)^2`,
`Papers.arxiv_2508_17421.airySymmetryProfile c₁ c₂ c₃` solves `IsZetaReducedSol lam 0`
globally on `ℝ`. -/
theorem isZetaReducedSol_zero_airySymmetryProfile {lam c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁)
    (hdet_pos : 0 < c₁ * c₃ - c₂ ^ 2)
    (hdet : c₁ * c₃ - c₂ ^ 2 = ermakovCouplingConst lam / (ODE.airyErmakovScale / Real.pi) ^ 2) :
    IsZetaReducedSol lam 0 (airySymmetryProfile c₁ c₂ c₃) := by
  rw [isZetaReducedSol_zero_iff_isErmakovSol,
    funext (airySymmetryProfile_mul_ermakovScalingEps c₁ c₂ c₃)]
  have hW : ODE.airyErmakovScale / Real.pi ≠ 0 :=
    div_ne_zero ODE.airyErmakovScale_ne_zero Real.pi_ne_zero
  exact ODE.isErmakovSol_ermakovSuperposition_airy hc₁ hdet_pos
    (by rw [hdet, div_mul_cancel₀ _ (pow_ne_zero 2 hW)])

/-- **Open-set Airy symmetry reduction theorem for `\label{zeta}` (`ζ = 0`, Eq. (10)).**
Applies for general `lam, c₁, c₂, c₃ : ℝ` (including `lam ≤ 0`) on any open set `I ⊆ ℝ` where
`ODE.ermakovQuadForm c₁ c₂ c₃ ODE.airyErmakovAi ODE.airyErmakovBi (ξ / ermakovScalingEps)` stays
strictly positive. -/
theorem isZetaReducedSolOn_zero_airySymmetryProfile {lam c₁ c₂ c₃ : ℝ} {I : Set ℝ}
    (hI : IsOpen I)
    (hpos : ∀ ξ ∈ I,
      0 < ODE.ermakovQuadForm c₁ c₂ c₃ ODE.airyErmakovAi ODE.airyErmakovBi (ξ / ermakovScalingEps))
    (hdet : c₁ * c₃ - c₂ ^ 2 = ermakovCouplingConst lam / (ODE.airyErmakovScale / Real.pi) ^ 2) :
    IsZetaReducedSolOn lam 0 (airySymmetryProfile c₁ c₂ c₃) I := by
  have heq : airySymmetryProfile c₁ c₂ c₃ = fun ξ ↦
      ODE.ermakovSuperposition c₁ c₂ c₃ ODE.airyErmakovAi ODE.airyErmakovBi
        (ξ / ermakovScalingEps) :=
    funext (airySymmetryProfile_eq_ermakovSuperposition c₁ c₂ c₃)
  rw [heq]
  have hW0 : ODE.airyErmakovAi 0 * deriv ODE.airyErmakovBi 0 -
      deriv ODE.airyErmakovAi 0 * ODE.airyErmakovBi 0 = ODE.airyErmakovScale / Real.pi :=
    ODE.wronskian_airyErmakovAi_airyErmakovBi 0
  exact isZetaReducedSolOn_zero_ermakovSuperposition hI ODE.isHillLinearSol_airyErmakovAi
    ODE.isHillLinearSol_airyErmakovBi hpos
    (hW0 ▸ div_ne_zero ODE.airyErmakovScale_ne_zero Real.pi_ne_zero) (hW0 ▸ hdet)

/-- **Airy symmetry reduction theorem for `\label{ecc}` (reduced third-order ODE).** -/
theorem isReducedThirdOrderODESol_airySymmetryProfile {lam c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁)
    (hdet_pos : 0 < c₁ * c₃ - c₂ ^ 2)
    (hdet : c₁ * c₃ - c₂ ^ 2 = ermakovCouplingConst lam / (ODE.airyErmakovScale / Real.pi) ^ 2) :
    IsReducedThirdOrderODESol lam (airySymmetryProfile c₁ c₂ c₃) :=
  (isZetaReducedSol_zero_airySymmetryProfile hc₁ hdet_pos hdet).isReducedThirdOrderODESol

/-- **Airy symmetry solution of the temporally modulated third-order PDE (`μ = -2`).** -/
theorem isModulatedThirdOrderPDESolOn_airySymmetryProfile {lam a c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁)
    (hdet_pos : 0 < c₁ * c₃ - c₂ ^ 2)
    (hdet : c₁ * c₃ - c₂ ^ 2 = ermakovCouplingConst lam / (ODE.airyErmakovScale / Real.pi) ^ 2) :
    IsModulatedThirdOrderPDESolOn lam a (-2)
      (ermakovSimilarityAnsatz a (airySymmetryProfile c₁ c₂ c₃)) {p : ℝ × ℝ | 0 < p.2 + a} :=
  (isZetaReducedSol_zero_airySymmetryProfile hc₁ hdet_pos hdet)
    |>.isModulatedThirdOrderPDESolOn_ermakovSimilarityAnsatz

/-- **Prescribed-value solvability for `Papers.arxiv_2508_17421.airySymmetryProfile`.** For any
`0 < lam`, `ξ₀ : ℝ`, and `0 < ψ₀`, there exist `(c₁, c₂, c₃)` with `0 < c₁` and Pinney
determinant `ermakovCouplingConst lam / (airyErmakovScale / π)^2` such that
`airySymmetryProfile c₁ c₂ c₃` is smooth, everywhere strictly positive, solves
`IsZetaReducedSol lam 0`, and equals `ψ₀` at `ξ₀`. -/
theorem exists_posDef_airySymmetryProfile_eq_at {lam ξ₀ ψ₀ : ℝ} (hlam : 0 < lam) (hψ₀ : 0 < ψ₀) :
    ∃ c₁ c₂ c₃ : ℝ, 0 < c₁ ∧
      c₁ * c₃ - c₂ ^ 2 = ermakovCouplingConst lam / (ODE.airyErmakovScale / Real.pi) ^ 2 ∧
      ContDiff ℝ ∞ (airySymmetryProfile c₁ c₂ c₃) ∧
      (∀ ξ : ℝ, 0 < airySymmetryProfile c₁ c₂ c₃ ξ) ∧
      IsZetaReducedSol lam 0 (airySymmetryProfile c₁ c₂ c₃) ∧
      airySymmetryProfile c₁ c₂ c₃ ξ₀ = ψ₀ := by
  have hk : 0 < ermakovCouplingConst lam := ermakovCouplingConst_pos_iff.mpr hlam
  obtain ⟨c₁, c₂, c₃, hc₁, hdet, _, _, _, hval⟩ :=
    ODE.exists_posDef_airy_ermakovSuperposition_eq_at (z₀ := ξ₀ / ermakovScalingEps) hk hψ₀
  have hW : ODE.airyErmakovScale / Real.pi ≠ 0 :=
    div_ne_zero ODE.airyErmakovScale_ne_zero Real.pi_ne_zero
  have hdet_pos : 0 < c₁ * c₃ - c₂ ^ 2 := hdet ▸ div_pos hk (sq_pos_of_ne_zero hW)
  exact ⟨c₁, c₂, c₃, hc₁, hdet, contDiff_airySymmetryProfile hc₁ hdet_pos,
    airySymmetryProfile_pos hc₁ hdet_pos,
    isZetaReducedSol_zero_airySymmetryProfile hc₁ hdet_pos hdet,
    (airySymmetryProfile_eq_ermakovSuperposition c₁ c₂ c₃ ξ₀).trans hval⟩

/-- Unamended positive-exponent Airy superposition profile
`Ψ_{\mathrm{print}}(ξ) = √(c₁ Ai(-2^{1/3} ξ / ε)^2 + 2 c₂ Ai(-2^{1/3} ξ / ε) Bi(-2^{1/3} ξ / ε) +
c₃ Bi(-2^{1/3} ξ / ε)^2)` as printed on line 230 (Eq. (10)) of Section 2. -/
noncomputable def printedAirySymmetryProfile (c₁ c₂ c₃ : ℝ) (ξ : ℝ) : ℝ :=
  Real.sqrt
    (c₁ * Real.airyAi (-(2 : ℝ) ^ (1 / 3 : ℝ) * ξ / ermakovScalingEps) ^ 2 +
      2 * c₂ * Real.airyAi (-(2 : ℝ) ^ (1 / 3 : ℝ) * ξ / ermakovScalingEps) *
        Real.airyBi (-(2 : ℝ) ^ (1 / 3 : ℝ) * ξ / ermakovScalingEps) +
      c₃ * Real.airyBi (-(2 : ℝ) ^ (1 / 3 : ℝ) * ξ / ermakovScalingEps) ^ 2)

/-- Definitional unfolding of `Papers.arxiv_2508_17421.printedAirySymmetryProfile`. -/
theorem printedAirySymmetryProfile_def (c₁ c₂ c₃ : ℝ) :
    printedAirySymmetryProfile c₁ c₂ c₃ = fun ξ ↦ Real.sqrt
      (c₁ * Real.airyAi (-(2 : ℝ) ^ (1 / 3 : ℝ) * ξ / ermakovScalingEps) ^ 2 +
        2 * c₂ * Real.airyAi (-(2 : ℝ) ^ (1 / 3 : ℝ) * ξ / ermakovScalingEps) *
          Real.airyBi (-(2 : ℝ) ^ (1 / 3 : ℝ) * ξ / ermakovScalingEps) +
        c₃ * Real.airyBi (-(2 : ℝ) ^ (1 / 3 : ℝ) * ξ / ermakovScalingEps) ^ 2) := by rfl

@[simp, grind =] theorem printedAirySymmetryProfile_apply (c₁ c₂ c₃ ξ : ℝ) :
    printedAirySymmetryProfile c₁ c₂ c₃ ξ = Real.sqrt
      (c₁ * Real.airyAi (-(2 : ℝ) ^ (1 / 3 : ℝ) * ξ / ermakovScalingEps) ^ 2 +
        2 * c₂ * Real.airyAi (-(2 : ℝ) ^ (1 / 3 : ℝ) * ξ / ermakovScalingEps) *
          Real.airyBi (-(2 : ℝ) ^ (1 / 3 : ℝ) * ξ / ermakovScalingEps) +
        c₃ * Real.airyBi (-(2 : ℝ) ^ (1 / 3 : ℝ) * ξ / ermakovScalingEps) ^ 2) := by rfl

private noncomputable def printedScale : ℝ := -((2 : ℝ) ^ (1 / 3 : ℝ))

private lemma printedScale_pow_three : printedScale ^ 3 = -2 := by
  rw [printedScale, Odd.neg_pow (by decide : Odd 3),
    ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 3 : ℝ)) 3,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num, Real.rpow_one]

private lemma printedScale_sq : printedScale ^ 2 = (2 : ℝ) ^ (2 / 3 : ℝ) := by
  rw [printedScale, neg_sq, ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 3 : ℝ)) 2,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    show (1 / 3 : ℝ) * (2 : ℕ) = 2 / 3 by norm_num]

private lemma isHillLinearSol_two_mul_comp_printedScale {F : ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (hode : ∀ x : ℝ, deriv (deriv F) x = x * F x) :
    ODE.IsHillLinearSol (fun z ↦ 2 * z) (fun z ↦ F (printedScale * z)) := by
  obtain ⟨hdF, hF'⟩ := contDiff_infty_iff_deriv.mp hF
  have hdF' : Differentiable ℝ (deriv F) := (contDiff_infty_iff_deriv.mp hF').1
  have h1 : deriv (fun w ↦ F (printedScale * w)) =
      fun w ↦ printedScale * deriv F (printedScale * w) :=
    funext fun w ↦ by simpa [smul_eq_mul] using deriv_comp_mul_left printedScale F w
  intro z
  refine ⟨(hdF (printedScale * z)).comp z (differentiableAt_id.const_mul printedScale),
    h1 ▸ ((hdF' (printedScale * z)).comp z
      (differentiableAt_id.const_mul printedScale)).const_mul printedScale, ?_⟩
  rw [deriv2_comp_mul_const, hode (printedScale * z)]
  linear_combination z * F (printedScale * z) * printedScale_pow_three

private lemma printedAiry_one_zero_one_eq_superposition :
    printedAirySymmetryProfile 1 0 1 = fun ξ ↦ ODE.ermakovSuperposition 1 0 1
      (fun z ↦ Real.airyAi (printedScale * z)) (fun z ↦ Real.airyBi (printedScale * z))
      (ξ / ermakovScalingEps) := by
  ext ξ
  rw [printedAirySymmetryProfile_apply, ODE.ermakovSuperposition_apply, ODE.ermakovQuadForm_apply,
    printedScale, mul_div_assoc]

/-- Smoothness (`ContDiff ℝ ∞`) of `Papers.arxiv_2508_17421.printedAirySymmetryProfile 1 0 1`
on `ℝ`. -/
theorem contDiff_printedAirySymmetryProfile_one_zero_one :
    ContDiff ℝ ∞ (printedAirySymmetryProfile 1 0 1) := by
  have hAi : ContDiff ℝ ∞ (fun z ↦ Real.airyAi (printedScale * z)) :=
    Real.contDiff_airyAi.comp (contDiff_const.mul contDiff_id)
  have hBi : ContDiff ℝ ∞ (fun z ↦ Real.airyBi (printedScale * z)) :=
    Real.contDiff_airyBi.comp (contDiff_const.mul contDiff_id)
  rw [printedAiry_one_zero_one_eq_superposition]
  exact (ODE.contDiff_ermakovSuperposition (c₁ := 1) (c₂ := 0) (c₃ := 1) hAi hBi fun z ↦
    ODE.ermakovQuadForm_pos zero_lt_one (by norm_num)
      (Real.airyAi_ne_zero_or_airyBi_ne_zero (printedScale * z))).comp
    (contDiff_id.div_const ermakovScalingEps)

/-- Global strict positivity of `Papers.arxiv_2508_17421.printedAirySymmetryProfile 1 0 1` on
`ℝ`. -/
theorem printedAirySymmetryProfile_one_zero_one_pos (ξ : ℝ) :
    0 < printedAirySymmetryProfile 1 0 1 ξ := by
  rw [congr_fun printedAiry_one_zero_one_eq_superposition ξ]
  exact ODE.ermakovSuperposition_pos zero_lt_one (by norm_num)
    (Real.airyAi_ne_zero_or_airyBi_ne_zero (printedScale * (ξ / ermakovScalingEps)))

/-- Under `ξ = ermakovScalingEps * z`,
`Papers.arxiv_2508_17421.printedAirySymmetryProfile 1 0 1` solves
`Ψ_{zz} + 2 z Ψ = (2^{2 / 3} / π^2) Ψ^{-3}` (potential `2 z` rather than `z / 2`). -/
theorem isErmakovSol_printedAirySymmetryProfile_one_zero_one :
    ODE.IsErmakovSol (fun z ↦ 2 * z) ((2 : ℝ) ^ (2 / 3 : ℝ) / Real.pi ^ 2)
      (fun z ↦ printedAirySymmetryProfile 1 0 1 (ermakovScalingEps * z)) := by
  let Ω₁ : ℝ → ℝ := fun z ↦ Real.airyAi (printedScale * z)
  let Ω₂ : ℝ → ℝ := fun z ↦ Real.airyBi (printedScale * z)
  have h₁ := isHillLinearSol_two_mul_comp_printedScale Real.contDiff_airyAi Real.deriv_deriv_airyAi
  have h₂ := isHillLinearSol_two_mul_comp_printedScale Real.contDiff_airyBi Real.deriv_deriv_airyBi
  have hpos : ∀ z : ℝ, 0 < ODE.ermakovQuadForm 1 0 1 Ω₁ Ω₂ z := fun z ↦
    ODE.ermakovQuadForm_pos zero_lt_one (by norm_num)
      (Real.airyAi_ne_zero_or_airyBi_ne_zero (printedScale * z))
  have hk : ∀ z : ℝ, ((1 : ℝ) * 1 - 0 ^ 2) * (Ω₁ z * deriv Ω₂ z - deriv Ω₁ z * Ω₂ z) ^ 2 =
      (2 : ℝ) ^ (2 / 3 : ℝ) / Real.pi ^ 2 := by
    intro z
    have hd₁ : deriv Ω₁ z = printedScale * deriv Real.airyAi (printedScale * z) := by
      simpa [Ω₁, smul_eq_mul] using deriv_comp_mul_left printedScale Real.airyAi z
    have hd₂ : deriv Ω₂ z = printedScale * deriv Real.airyBi (printedScale * z) := by
      simpa [Ω₂, smul_eq_mul] using deriv_comp_mul_left printedScale Real.airyBi z
    have hW : Ω₁ z * deriv Ω₂ z - deriv Ω₁ z * Ω₂ z = printedScale / Real.pi := by
      rw [hd₁, hd₂, div_eq_mul_inv]
      linear_combination printedScale * Real.wronskian_airyAi_airyBi (printedScale * z)
    rw [hW, div_pow, printedScale_sq]; ring
  have heq : (fun z ↦ printedAirySymmetryProfile 1 0 1 (ermakovScalingEps * z)) =
      ODE.ermakovSuperposition 1 0 1 Ω₁ Ω₂ := by
    ext z; rw [congr_fun printedAiry_one_zero_one_eq_superposition (ermakovScalingEps * z),
      mul_div_cancel_left₀ z ermakovScalingEps_ne_zero]
  exact heq ▸ ODE.isErmakovSol_ermakovSuperposition h₁ h₂ hpos hk

/-- **Non-solvability of `\label{reduction}` for
`Papers.arxiv_2508_17421.printedAirySymmetryProfile 1 0 1`.** On any nonempty open interval
`(z₁, z₂)` (`z₁ < z₂`) and for any `kStar : ℝ`, the rescaled profile
`z ↦ printedAirySymmetryProfile 1 0 1 (ermakovScalingEps * z)` does not solve
`Ψ_{zz} + (z / 2) Ψ = kStar Ψ^{-3}`. -/
theorem not_isErmakovSolOn_printedAirySymmetryProfile_one_zero_one {z₁ z₂ : ℝ}
    (hz : z₁ < z₂) (kStar : ℝ) :
    ¬ ODE.IsErmakovSolOn (fun z ↦ z / 2) kStar
        (fun z ↦ printedAirySymmetryProfile 1 0 1 (ermakovScalingEps * z)) (Set.Ioo z₁ z₂) := by
  intro hsol
  let Φ : ℝ → ℝ := fun z ↦ printedAirySymmetryProfile 1 0 1 (ermakovScalingEps * z)
  let K₀ : ℝ := (2 : ℝ) ^ (2 / 3 : ℝ) / Real.pi ^ 2
  let C : ℝ := K₀ - kStar
  have hK₀_pos : 0 < K₀ :=
    div_pos (Real.rpow_pos_of_pos zero_lt_two _) (sq_pos_of_ne_zero Real.pi_ne_zero)
  have hΦ_smooth : ContDiff ℝ ∞ Φ :=
    contDiff_printedAirySymmetryProfile_one_zero_one.comp (contDiff_const.mul contDiff_id)
  obtain ⟨hdΦ, hΦ'⟩ := contDiff_infty_iff_deriv.mp hΦ_smooth
  have hdΦ' : Differentiable ℝ (deriv Φ) := (contDiff_infty_iff_deriv.mp hΦ').1
  have hΦ_pos : ∀ z : ℝ, 0 < Φ z := fun z ↦
    printedAirySymmetryProfile_one_zero_one_pos (ermakovScalingEps * z)
  have hmod : ODE.IsErmakovSol (fun z ↦ 2 * z) K₀ Φ :=
    isErmakovSol_printedAirySymmetryProfile_one_zero_one
  have hE1 : ∀ w ∈ Set.Ioo z₁ z₂, 3 * w * (Φ w) ^ 4 = 2 * C := by
    intro w hw
    have h1 := (ODE.isErmakovSol_iff.mp hmod w).2.2
    have h2 := (ODE.isErmakovSolOn_iff.mp hsol w hw).2.2
    have hne := (hΦ_pos w).ne'
    rw [zpow_neg, zpow_ofNat] at h1 h2
    have hmul := congrArg (fun r ↦ 2 * (Φ w) ^ 3 * r)
      (show (3 / 2 : ℝ) * w * Φ w = C * ((Φ w) ^ 3)⁻¹ by dsimp only [C]; linarith)
    field_simp [hne] at hmul; linarith
  have hE2 : ∀ w ∈ Set.Ioo z₁ z₂, Φ w + 4 * w * deriv Φ w = 0 := by
    intro w hw
    have hev : (fun y ↦ 3 * y * (Φ y) ^ 4) =ᶠ[𝓝 w] fun _ ↦ 2 * C := by
      filter_upwards [isOpen_Ioo.mem_nhds hw] with y hy using hE1 y hy
    have hp1 : HasDerivAt (fun y : ℝ ↦ 3 * y) 3 w := by simpa using (hasDerivAt_id w).const_mul 3
    have hd_lhs : HasDerivAt (fun y ↦ 3 * y * (Φ y) ^ 4)
        (3 * (Φ w) ^ 3 * (Φ w + 4 * w * deriv Φ w)) w :=
      ((hp1.mul ((hdΦ w).hasDerivAt.pow 4)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (by simp only [Nat.add_one_sub_one, Nat.cast_ofNat, Pi.pow_apply]; ring)
    have hzero := (((hasDerivAt_const w (2 * C)).congr_of_eventuallyEq hev).unique hd_lhs).symm
    exact (mul_eq_zero.mp hzero).resolve_left (mul_pos zero_lt_three (pow_pos (hΦ_pos w) 3)).ne'
  have hE3 : ∀ z ∈ Set.Ioo z₁ z₂, 5 * deriv Φ z + 4 * z * deriv (deriv Φ) z = 0 := by
    intro z hz_mem
    have hev : (fun y ↦ Φ y + 4 * y * deriv Φ y) =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hz_mem] with y hy using hE2 y hy
    have hp : HasDerivAt (fun y : ℝ ↦ 4 * y) 4 z := by simpa using (hasDerivAt_id z).const_mul 4
    have hd_lhs : HasDerivAt (fun y ↦ Φ y + 4 * y * deriv Φ y)
        (5 * deriv Φ z + 4 * z * deriv (deriv Φ) z) z :=
      (((hdΦ z).hasDerivAt.add (hp.mul (hdΦ' z).hasDerivAt)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    exact (((hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq hev).unique hd_lhs).symm
  have hpoly : ∀ z ∈ Set.Ioo z₁ z₂, (64 * C - 48 * K₀) * z ^ 3 + 10 * C = 0 := by
    intro z hz_mem
    have he1 := hE1 z hz_mem; have he2 := hE2 z hz_mem; have he3 := hE3 z hz_mem
    have h1 := (ODE.isErmakovSol_iff.mp hmod z).2.2; rw [zpow_neg, zpow_ofNat] at h1
    have he4 : (deriv (deriv Φ) z + 2 * z * Φ z) * (Φ z) ^ 3 = K₀ := by
      rw [h1.2, mul_assoc, inv_mul_cancel₀ (pow_ne_zero 3 (hΦ_pos z).ne'), mul_one]
    linear_combination
      48 * z ^ 3 * he4 - 3 * z * (Φ z) ^ 3 * (4 * z * he3 - 5 * he2) - (32 * z ^ 3 + 5) * he1
  let w₁ : ℝ := (2 * z₁ + z₂) / 3; let w₂ : ℝ := (z₁ + 2 * z₂) / 3
  have hcube_lt : w₁ ^ 3 < w₂ ^ 3 :=
    Odd.strictMono_pow (by decide : Odd 3) (by dsimp [w₁, w₂]; linarith)
  have hp1 := hpoly w₁ ⟨by dsimp [w₁]; linarith, by dsimp [w₁]; linarith⟩
  have hp2 := hpoly w₂ ⟨by dsimp [w₂]; linarith, by dsimp [w₂]; linarith⟩
  have hdiff : (64 * C - 48 * K₀) * (w₂ ^ 3 - w₁ ^ 3) = 0 := by linear_combination hp2 - hp1
  have hcoeff : 64 * C - 48 * K₀ = 0 :=
    (mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hcube_lt.ne')
  rw [hcoeff, zero_mul, zero_add] at hp1
  have hC : C = 0 := by linarith
  rw [hC] at hcoeff; linarith

/-- **Exponent counterexample for line 230 (Eq. (10)) of Section 2.** For every `0 < γ` and
`lam : ℝ`, `Papers.arxiv_2508_17421.printedAirySymmetryProfile 1 0 1` does not satisfy
`IsZetaReducedSolOn lam 0` on `Set.Ioo 0 γ`. -/
theorem not_isZetaReducedSolOn_zero_printedAirySymmetryProfile_one_zero_one {γ : ℝ}
    (hγ : 0 < γ) (lam : ℝ) :
    ¬ IsZetaReducedSolOn lam 0 (printedAirySymmetryProfile 1 0 1) (Set.Ioo 0 γ) := by
  rw [isZetaReducedSolOn_zero_Ioo_iff_isErmakovSolOn]
  have hlt : γ / ermakovScalingEps < 0 / ermakovScalingEps :=
    (div_lt_div_right_of_neg ermakovScalingEps_neg).mpr hγ
  exact not_isErmakovSolOn_printedAirySymmetryProfile_one_zero_one hlt (ermakovCouplingConst lam)

end Papers.arxiv_2508_17421
