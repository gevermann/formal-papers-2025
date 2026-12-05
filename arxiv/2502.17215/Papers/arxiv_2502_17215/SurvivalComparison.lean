module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shital Saha, Suchandan Kayal, "Multivariate
   R\'enyi inaccuracy measures based on copulas: properties and application", arXiv:2502.17215v1,
   https://arxiv.org/abs/2502.17215. Original paper copyright (c) 2025 Shital Saha, Suchandan
   Kayal, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17215.Survival

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Constructions.UnitInterval

/-!
# Comparison Theorems for Multivariate Survival Copula Rényi Inaccuracy (Propositions 4.3–4.7)

This module formalizes Propositions 4.3–4.7 of Saha and Kayal's *Multivariate Rényi inaccuracy
measures based on copulas: properties and application*:

1. **Proposition 4.3 (`prop4_3_partA`, `prop4_3_partB`)**: comparison under proportional reversed
   / survival hazard rate marginals on the first argument (`H̄_i = F̄_i^{α_i}`, `Ĉ_Z = Ĉ_X`).
2. **Proposition 4.4 (`prop4_4_of_one_lt`, `prop4_4_repaired_of_lt_one`,
   `prop4_4_counterexample`)**: comparison under `Ḡ_i = F̄_i^{α_i}`, `H̄_i = F̄_i^{β_i}`,
   `α_i ≤ β_i` on the second argument, witnessing the reversed inequality in the compiled source for
   `0 < γ < 1` and proving the sharp repair `SCRI_γ(X, Y) ≤ SCRI_γ(X, Z)`.
3. **Proposition 4.5 (`prop4_5_of_one_lt`, `prop4_5_of_lt_one`)**: comparison under upper-orthant
   order `X ≤_{UO} Y` in the second argument (`SCRI_γ(Z, X) ≥ SCRI_γ(Z, Y)` for all `γ ≠ 1`).
4. **Proposition 4.6 (`prop4_6`)**: comparison under `X ≤_{UO} Y` with identical marginals
   `X_i =_{st} Y_i` in the first argument.
5. **Proposition 4.7 (`prop4_7_A`, `prop4_7_B`, `prop4_7_C_repaired`, `prop4_7_C_counterexample`,
   `prop4_7_D_repaired`, `prop4_7_D_i_counterexample`, `prop4_7_D_counterexample`)**:
   three-vector upper-orthant order bounds, witnessing and repairing the source discrepancies in
   `(C)(ii)`, `(D)(i)`, and `(D)(ii)`.

## Main declarations

* `Papers.«arxiv-2502.17215».prop4_3_partA`, `Papers.«arxiv-2502.17215».prop4_3_partB`.
* `Papers.«arxiv-2502.17215».prop4_4_of_one_lt`,
  `Papers.«arxiv-2502.17215».prop4_4_repaired_of_lt_one`,
  `Papers.«arxiv-2502.17215».prop4_4_counterexample`.
* `Papers.«arxiv-2502.17215».prop4_5_of_one_lt`,
  `Papers.«arxiv-2502.17215».prop4_5_of_lt_one`, `Papers.«arxiv-2502.17215».prop4_6`.
* `Papers.«arxiv-2502.17215».prop4_7_A`, `Papers.«arxiv-2502.17215».prop4_7_B`,
  `Papers.«arxiv-2502.17215».prop4_7_C_repaired`,
  `Papers.«arxiv-2502.17215».prop4_7_C_counterexample`,
  `Papers.«arxiv-2502.17215».prop4_7_D_repaired`,
  `Papers.«arxiv-2502.17215».prop4_7_D_i_counterexample`,
  `Papers.«arxiv-2502.17215».prop4_7_D_counterexample`.

## Source correspondence

* Proposition 4.3 (`eq4.10`, `eq4.11`): `prop4_3_partA`, `prop4_3_partB`.
* Proposition 4.4: `prop4_4_of_one_lt`, `prop4_4_repaired_of_lt_one`, `prop4_4_counterexample`.
* Proposition 4.5 (`eq4.12`, `eq4.13`, `eq4.16*`, `eq4.17*`): `prop4_5_of_one_lt`,
  `prop4_5_of_lt_one`.
* Proposition 4.6 (`eq4.14`–`eq4.17`): `prop4_6`.
* Proposition 4.7: `prop4_7_A`, `prop4_7_B`, `prop4_7_C_repaired`, `prop4_7_C_counterexample`,
  `prop4_7_D_repaired`, `prop4_7_D_i_counterexample`, `prop4_7_D_counterexample`.

## Formalization notes

* **Proposition 4.4(B)**: for `0 < γ < 1` and `α_i ≤ β_i`, the source claims
  `SCRI_γ(X, Y) ≥ SCRI_γ(X, Z)`, whereas the true inequality is `SCRI_γ(X, Y) ≤ SCRI_γ(X, Z)`
  (`prop4_4_counterexample`, `prop4_4_repaired_of_lt_one`).
* **Proposition 4.7(C)(ii), (D)(i), and (D)(ii)**: `(C)(ii)` prints
  `SCRI(X, Z) ≤ min{SCRI(X, Z), SCRI(Z, Y)}` instead of
  `SCRI(X, Y) ≤ min{SCRI(X, Z), SCRI(Z, Y)}`; `(D)(i)` prints
  `SCRI(Z, Y) ≥ SCRI(X, Y) ≥ SCRI(X, Z)` instead of `SCRI(X, Y) ≥ max{SCRI(X, Z), SCRI(Z, Y)}`;
  and `(D)(ii)` prints `SCRI(X, Y) ≥ max{SCRI(X, Z), SCRI(Z, Y)}` instead of
  `SCRI(X, Z) ≤ SCRI(X, Y) ≤ SCRI(Z, Y)` (`prop4_7_C_counterexample`, `prop4_7_C_repaired`,
  `prop4_7_D_i_counterexample`, `prop4_7_D_counterexample`, `prop4_7_D_repaired`).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval

namespace Papers.arxiv_2502_17215

private lemma survivalSklarCopula_nonneg' {d : ℕ} (μ : Measure (Fin d → ℝ))
    [IsProbabilityMeasure μ] [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    (u : Fin d → unitInterval) : 0 ≤ survivalSklarCopula μ u := by
  cases d with
  | zero =>
    rw [survivalSklarCopula_apply, hyperrectVol_def,
      show (Finset.univ : Finset (Finset (Fin 0))) = {∅} by decide, Finset.sum_singleton]
    simp [multivariateSklarCopula_apply]
  | succ n => exact (survivalSklarCopula μ).nonneg u

/-! ### 1. Proposition 4.3: Survival PRHR Comparison in the First Argument -/

private lemma prop4_3_setup {d : ℕ} {γ : ℝ} {α : Fin d → ℝ} (hα : ∀ i, 0 < α i)
    (μ ν ρ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ν.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ρ.map (fun x ↦ x i))]
    (hSeq : survivalSklarCopula μ = survivalSklarCopula ρ)
    (hprhr : ∀ (i : Fin d) (t : ℝ),
      survivalFun (ρ.map fun y ↦ y i) t = survivalFun (μ.map fun y ↦ y i) t ^ α i)
    (hintZ : Integrable (fun u : Fin d → unitInterval ↦
      survivalSklarCopula ρ u *
        survivalSklarCopula ν (fun i ↦ survivalUnit (ν.map fun y ↦ y i)
          (genInvSurvival (survivalFun (ρ.map fun y ↦ y i)) (u i))) ^ (γ - 1)) volume)
    (hposZ : 0 < cubeRenyiIntegral γ (survivalSklarCopula ρ)
      (fun u ↦ survivalSklarCopula ν (fun i ↦ survivalUnit (ν.map fun y ↦ y i)
        (genInvSurvival (survivalFun (ρ.map fun y ↦ y i)) (u i))))) :
    let K : (Fin d → unitInterval) → ℝ := fun u ↦ survivalSklarCopula ν
      (fun i ↦ survivalUnit (ν.map fun y ↦ y i)
        (genInvSurvival (survivalFun (μ.map fun y ↦ y i)) (u i)))
    let L : (Fin d → unitInterval) → ℝ := fun p ↦ (∏ i : Fin d, (p i : ℝ) ^ (α i - 1)) *
      survivalSklarCopula μ (fun i ↦ rpowUnit (α i) (p i))
    let prodα : ℝ := ∏ i : Fin d, α i
    0 < prodα ∧ Real.log prodα = ∑ i : Fin d, Real.log (α i) ∧
      scri γ ρ ν = cubeRenyiInaccuracy γ (fun p ↦ prodα * L p) K ∧
      Integrable (fun p : Fin d → unitInterval ↦ L p * K p ^ (γ - 1)) volume ∧
      0 < cubeRenyiIntegral γ L K := by
  intro K L prodα
  have hprodα_pos : 0 < prodα := Finset.prod_pos fun i _ ↦ hα i
  have hlog_sum : Real.log prodα = ∑ i : Fin d, Real.log (α i) :=
    Real.log_prod fun i _ ↦ (hα i).ne'
  have hΦ_meas : AEStronglyMeasurable (fun u : Fin d → unitInterval ↦
      survivalSklarCopula ρ u * survivalSklarCopula ν (fun i ↦ survivalUnit (ν.map fun y ↦ y i)
        (genInvSurvival (survivalFun (ρ.map fun y ↦ y i)) (u i))) ^ (γ - 1)) volume :=
    hintZ.aestronglyMeasurable
  have hcongr_ae : (fun p : Fin d → unitInterval ↦
      (∏ i : Fin d, α i * (p i : ℝ) ^ (α i - 1)) *
        (survivalSklarCopula ρ (fun i ↦ rpowUnit (α i) (p i)) *
          survivalSklarCopula ν (fun i ↦ survivalUnit (ν.map fun y ↦ y i)
            (genInvSurvival (survivalFun (ρ.map fun y ↦ y i))
              (rpowUnit (α i) (p i)))) ^ (γ - 1))) =ᵐ[volume]
      (fun p : Fin d → unitInterval ↦ (prodα * L p) * K p ^ (γ - 1)) := by
    filter_upwards [ae_mem_Ioo_pi_unitInterval (d := d)] with p hp
    have hq_eq (i : Fin d) :
        genInvSurvival (survivalFun (ρ.map fun y ↦ y i)) (rpowUnit (α i) (p i)) =
          genInvSurvival (survivalFun (μ.map fun y ↦ y i)) (p i) := by
      rw [coe_rpowUnit_of_nonneg (hα i).le]
      exact (genInvSurvival_of_survivalFun_eq_rpow (hα i) (Real.rpow_pos_of_pos (hp i).1 _)
        (hprhr i)).trans (by rw [Real.rpow_rpow_inv (hp i).1.le (hα i).ne'])
    have hK_arg : (fun i : Fin d ↦ survivalUnit (ν.map fun y ↦ y i)
        (genInvSurvival (survivalFun (ρ.map fun y ↦ y i)) (rpowUnit (α i) (p i)))) =
        (fun i : Fin d ↦ survivalUnit (ν.map fun y ↦ y i)
          (genInvSurvival (survivalFun (μ.map fun y ↦ y i)) (p i))) :=
      funext fun i ↦ by rw [hq_eq i]
    rw [← hSeq, hK_arg, Finset.prod_mul_distrib]
    dsimp only [L, K, prodα]; ring
  have hZ_eq : scri γ ρ ν = cubeRenyiInaccuracy γ (fun p ↦ prodα * L p) K := by
    rw [scri_def, cubeRenyiInaccuracy_def, cubeRenyiInaccuracy_def, cubeRenyiIntegral_def,
      cubeRenyiIntegral_def, integral_cube_comp_rpow hα hΦ_meas]
    congr 2; exact integral_congr_ae hcongr_ae
  have hint_prodL :
      Integrable (fun p : Fin d → unitInterval ↦ (prodα * L p) * K p ^ (γ - 1)) volume :=
    ((integrable_cube_comp_rpow_iff hα hΦ_meas).mp hintZ).congr hcongr_ae
  have hint_L : Integrable (fun p : Fin d → unitInterval ↦ L p * K p ^ (γ - 1)) volume := by
    refine (hint_prodL.const_mul prodα⁻¹).congr (ae_of_all _ fun p ↦ ?_)
    dsimp only
    rw [← mul_assoc (prodα⁻¹), ← mul_assoc (prodα⁻¹), inv_mul_cancel₀ hprodα_pos.ne', one_mul]
  have hpos_L : 0 < cubeRenyiIntegral γ L K := by
    have heq_pos :
        cubeRenyiIntegral γ (fun p ↦ prodα * L p) K = prodα * cubeRenyiIntegral γ L K := by
      rw [cubeRenyiIntegral_def, cubeRenyiIntegral_def, ← integral_const_mul]
      congr 1; ext p; ring
    have hpos_prodL : 0 < cubeRenyiIntegral γ (fun p ↦ prodα * L p) K := by
      rw [cubeRenyiIntegral_def, ← integral_congr_ae hcongr_ae,
        ← integral_cube_comp_rpow hα hΦ_meas]
      rw [cubeRenyiIntegral_def] at hposZ
      exact hposZ
    rw [heq_pos] at hpos_prodL
    exact pos_of_mul_pos_right hpos_prodL hprodα_pos.le
  exact ⟨hprodα_pos, hlog_sum, hZ_eq, hint_L, hpos_L⟩

/-- Lower bound on `SCRI_γ(Z, Y)` when `Ĉ_X = Ĉ_Z` and `H̄_i = F̄_i^{α_i}`,
for `(γ > 1, α_i ≥ 1)` or `(γ < 1, α_i ≤ 1)`:
`SCRI_γ(X, Y) + ψ(γ) ∑_i log α_i ≤ SCRI_γ(Z, Y)`. -/
theorem prop4_3_partA {d : ℕ} {γ : ℝ} {α : Fin d → ℝ} (hα : ∀ i, 0 < α i)
    (hcase : (1 < γ ∧ ∀ i, 1 ≤ α i) ∨ (γ < 1 ∧ ∀ i, α i ≤ 1))
    (μ ν ρ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ν.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ρ.map (fun x ↦ x i))]
    (hSeq : survivalSklarCopula μ = survivalSklarCopula ρ)
    (hprhr : ∀ (i : Fin d) (t : ℝ),
      survivalFun (ρ.map fun y ↦ y i) t = survivalFun (μ.map fun y ↦ y i) t ^ α i)
    (hintX : γ < 1 → Integrable (fun u : Fin d → unitInterval ↦
      survivalSklarCopula μ u *
        survivalSklarCopula ν (fun i ↦ survivalUnit (ν.map fun y ↦ y i)
          (genInvSurvival (survivalFun (μ.map fun y ↦ y i)) (u i))) ^ (γ - 1)) volume)
    (hintZ : γ < 1 → Integrable (fun u : Fin d → unitInterval ↦
      survivalSklarCopula ρ u *
        survivalSklarCopula ν (fun i ↦ survivalUnit (ν.map fun y ↦ y i)
          (genInvSurvival (survivalFun (ρ.map fun y ↦ y i)) (u i))) ^ (γ - 1)) volume)
    (hposX : 0 < cubeRenyiIntegral γ (survivalSklarCopula μ)
      (fun u ↦ survivalSklarCopula ν (fun i ↦ survivalUnit (ν.map fun y ↦ y i)
        (genInvSurvival (survivalFun (μ.map fun y ↦ y i)) (u i)))))
    (hposZ : 0 < cubeRenyiIntegral γ (survivalSklarCopula ρ)
      (fun u ↦ survivalSklarCopula ν (fun i ↦ survivalUnit (ν.map fun y ↦ y i)
        (genInvSurvival (survivalFun (ρ.map fun y ↦ y i)) (u i))))) :
    scri γ μ ν + renyiFactor γ * ∑ i : Fin d, Real.log (α i) ≤ scri γ ρ ν := by
  have hintX' : Integrable (fun u : Fin d → unitInterval ↦
      survivalSklarCopula μ u *
        survivalSklarCopula ν (fun i ↦ survivalUnit (ν.map fun y ↦ y i)
          (genInvSurvival (survivalFun (μ.map fun y ↦ y i)) (u i))) ^ (γ - 1)) volume :=
    hcase.elim (fun h ↦ integrable_scri_of_one_lt h.1 μ ν) (fun h ↦ hintX h.1)
  have hintZ' : Integrable (fun u : Fin d → unitInterval ↦
      survivalSklarCopula ρ u *
        survivalSklarCopula ν (fun i ↦ survivalUnit (ν.map fun y ↦ y i)
          (genInvSurvival (survivalFun (ρ.map fun y ↦ y i)) (u i))) ^ (γ - 1)) volume :=
    hcase.elim (fun h ↦ integrable_scri_of_one_lt h.1 ρ ν) (fun h ↦ hintZ h.1)
  obtain ⟨hprodα_pos, hlog_sum, hZ_eq, hint_L, hpos_L⟩ :=
    prop4_3_setup hα μ ν ρ hSeq hprhr hintZ' hposZ
  rw [hZ_eq, ← hlog_sum, scri_def]
  rcases hcase with ⟨hγ, hα1⟩ | ⟨hγ, hα1⟩
  · have hle : ∀ᵐ p : Fin d → unitInterval ∂volume,
        (∏ i : Fin d, (p i : ℝ) ^ (α i - 1)) *
          survivalSklarCopula μ (fun i ↦ rpowUnit (α i) (p i)) ≤
        survivalSklarCopula μ p := by
      filter_upwards [ae_mem_Ioo_pi_unitInterval (d := d)] with p hp
      have hprod_le : (∏ i : Fin d, (p i : ℝ) ^ (α i - 1)) ≤ 1 :=
        Finset.prod_le_one₀ (fun i _ ↦ Real.rpow_nonneg (hp i).1.le _) fun i _ ↦
          Real.rpow_le_one (hp i).1.le (p i).2.2 (sub_nonneg.mpr (hα1 i))
      have hC_le : survivalSklarCopula μ (fun i ↦ rpowUnit (α i) (p i)) ≤
          survivalSklarCopula μ p :=
        (survivalSklarCopula μ).mono fun i ↦ rpowUnit_le_self (hα1 i) (p i)
      exact (mul_le_of_le_one_left (survivalSklarCopula_nonneg' μ _) hprod_le).trans hC_le
    exact cubeRenyiInaccuracy_add_log_le_of_one_lt hγ hprodα_pos hint_L hintX' hpos_L
      (ae_of_all _ fun _ ↦ survivalSklarCopula_nonneg' ν _) hle
  · have hle : ∀ᵐ p : Fin d → unitInterval ∂volume,
        survivalSklarCopula μ p ≤
          (∏ i : Fin d, (p i : ℝ) ^ (α i - 1)) *
            survivalSklarCopula μ (fun i ↦ rpowUnit (α i) (p i)) := by
      filter_upwards [ae_mem_Ioo_pi_unitInterval (d := d)] with p hp
      have hprod_ge : 1 ≤ ∏ i : Fin d, (p i : ℝ) ^ (α i - 1) :=
        Finset.one_le_prod₀ fun i _ ↦
          Real.one_le_rpow_of_pos_of_le_one_of_nonpos (hp i).1 (p i).2.2 (sub_nonpos.mpr (hα1 i))
      have hC_ge : survivalSklarCopula μ p ≤
          survivalSklarCopula μ (fun i ↦ rpowUnit (α i) (p i)) :=
        (survivalSklarCopula μ).mono fun i ↦ self_le_rpowUnit (hα i).le (hα1 i) (p i)
      exact hC_ge.trans (le_mul_of_one_le_left (survivalSklarCopula_nonneg' μ _) hprod_ge)
    exact cubeRenyiInaccuracy_add_log_le_of_lt_one hγ hprodα_pos hintX' hint_L hposX
      (ae_of_all _ fun _ ↦ survivalSklarCopula_nonneg' ν _) hle

/-- Upper bound on `SCRI_γ(Z, Y)` when `Ĉ_X = Ĉ_Z` and `H̄_i = F̄_i^{α_i}`,
for `(γ > 1, α_i ≤ 1)` or `(γ < 1, α_i ≥ 1)`:
`SCRI_γ(Z, Y) ≤ SCRI_γ(X, Y) + ψ(γ) ∑_i log α_i`. -/
theorem prop4_3_partB {d : ℕ} {γ : ℝ} {α : Fin d → ℝ} (hα : ∀ i, 0 < α i)
    (hcase : (1 < γ ∧ ∀ i, α i ≤ 1) ∨ (γ < 1 ∧ ∀ i, 1 ≤ α i))
    (μ ν ρ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ν.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ρ.map (fun x ↦ x i))]
    (hSeq : survivalSklarCopula μ = survivalSklarCopula ρ)
    (hprhr : ∀ (i : Fin d) (t : ℝ),
      survivalFun (ρ.map fun y ↦ y i) t = survivalFun (μ.map fun y ↦ y i) t ^ α i)
    (hintX : γ < 1 → Integrable (fun u : Fin d → unitInterval ↦
      survivalSklarCopula μ u *
        survivalSklarCopula ν (fun i ↦ survivalUnit (ν.map fun y ↦ y i)
          (genInvSurvival (survivalFun (μ.map fun y ↦ y i)) (u i))) ^ (γ - 1)) volume)
    (hintZ : γ < 1 → Integrable (fun u : Fin d → unitInterval ↦
      survivalSklarCopula ρ u *
        survivalSklarCopula ν (fun i ↦ survivalUnit (ν.map fun y ↦ y i)
          (genInvSurvival (survivalFun (ρ.map fun y ↦ y i)) (u i))) ^ (γ - 1)) volume)
    (hposX : 0 < cubeRenyiIntegral γ (survivalSklarCopula μ)
      (fun u ↦ survivalSklarCopula ν (fun i ↦ survivalUnit (ν.map fun y ↦ y i)
        (genInvSurvival (survivalFun (μ.map fun y ↦ y i)) (u i)))))
    (hposZ : 0 < cubeRenyiIntegral γ (survivalSklarCopula ρ)
      (fun u ↦ survivalSklarCopula ν (fun i ↦ survivalUnit (ν.map fun y ↦ y i)
        (genInvSurvival (survivalFun (ρ.map fun y ↦ y i)) (u i))))) :
    scri γ ρ ν ≤ scri γ μ ν + renyiFactor γ * ∑ i : Fin d, Real.log (α i) := by
  have hintX' : Integrable (fun u : Fin d → unitInterval ↦
      survivalSklarCopula μ u *
        survivalSklarCopula ν (fun i ↦ survivalUnit (ν.map fun y ↦ y i)
          (genInvSurvival (survivalFun (μ.map fun y ↦ y i)) (u i))) ^ (γ - 1)) volume :=
    hcase.elim (fun h ↦ integrable_scri_of_one_lt h.1 μ ν) (fun h ↦ hintX h.1)
  have hintZ' : Integrable (fun u : Fin d → unitInterval ↦
      survivalSklarCopula ρ u *
        survivalSklarCopula ν (fun i ↦ survivalUnit (ν.map fun y ↦ y i)
          (genInvSurvival (survivalFun (ρ.map fun y ↦ y i)) (u i))) ^ (γ - 1)) volume :=
    hcase.elim (fun h ↦ integrable_scri_of_one_lt h.1 ρ ν) (fun h ↦ hintZ h.1)
  obtain ⟨hprodα_pos, hlog_sum, hZ_eq, hint_L, hpos_L⟩ :=
    prop4_3_setup hα μ ν ρ hSeq hprhr hintZ' hposZ
  rw [hZ_eq, ← hlog_sum, scri_def]
  rcases hcase with ⟨hγ, hα1⟩ | ⟨hγ, hα1⟩
  · have hle : ∀ᵐ p : Fin d → unitInterval ∂volume,
        survivalSklarCopula μ p ≤
          (∏ i : Fin d, (p i : ℝ) ^ (α i - 1)) *
            survivalSklarCopula μ (fun i ↦ rpowUnit (α i) (p i)) := by
      filter_upwards [ae_mem_Ioo_pi_unitInterval (d := d)] with p hp
      have hprod_ge : 1 ≤ ∏ i : Fin d, (p i : ℝ) ^ (α i - 1) :=
        Finset.one_le_prod₀ fun i _ ↦
          Real.one_le_rpow_of_pos_of_le_one_of_nonpos (hp i).1 (p i).2.2 (sub_nonpos.mpr (hα1 i))
      have hC_ge : survivalSklarCopula μ p ≤
          survivalSklarCopula μ (fun i ↦ rpowUnit (α i) (p i)) :=
        (survivalSklarCopula μ).mono fun i ↦ self_le_rpowUnit (hα i).le (hα1 i) (p i)
      exact hC_ge.trans (le_mul_of_one_le_left (survivalSklarCopula_nonneg' μ _) hprod_ge)
    exact cubeRenyiInaccuracy_le_add_log_of_one_lt hγ hprodα_pos hintX' hint_L hposX
      (ae_of_all _ fun _ ↦ survivalSklarCopula_nonneg' ν _) hle
  · have hle : ∀ᵐ p : Fin d → unitInterval ∂volume,
        (∏ i : Fin d, (p i : ℝ) ^ (α i - 1)) *
          survivalSklarCopula μ (fun i ↦ rpowUnit (α i) (p i)) ≤
        survivalSklarCopula μ p := by
      filter_upwards [ae_mem_Ioo_pi_unitInterval (d := d)] with p hp
      have hprod_le : (∏ i : Fin d, (p i : ℝ) ^ (α i - 1)) ≤ 1 :=
        Finset.prod_le_one₀ (fun i _ ↦ Real.rpow_nonneg (hp i).1.le _) fun i _ ↦
          Real.rpow_le_one (hp i).1.le (p i).2.2 (sub_nonneg.mpr (hα1 i))
      have hC_le : survivalSklarCopula μ (fun i ↦ rpowUnit (α i) (p i)) ≤
          survivalSklarCopula μ p :=
        (survivalSklarCopula μ).mono fun i ↦ rpowUnit_le_self (hα1 i) (p i)
      exact (mul_le_of_le_one_left (survivalSklarCopula_nonneg' μ _) hprod_le).trans hC_le
    exact cubeRenyiInaccuracy_le_add_log_of_lt_one hγ hprodα_pos hint_L hintX' hpos_L
      (ae_of_all _ fun _ ↦ survivalSklarCopula_nonneg' ν _) hle

/-! ### 2. Propositions 4.4 and 4.5: Second-Argument Survival PRHR and `UO` Order -/

private lemma prop4_4_pointwise {d : ℕ} {α β : Fin d → ℝ} (hαβ : ∀ i, α i ≤ β i)
    (μ ν ρ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ν.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ρ.map (fun x ↦ x i))]
    (hSeq : survivalSklarCopula ρ = survivalSklarCopula ν)
    (hG : ∀ (i : Fin d) (t : ℝ),
      survivalFun (ν.map fun y ↦ y i) t = survivalFun (μ.map fun y ↦ y i) t ^ α i)
    (hH : ∀ (i : Fin d) (t : ℝ),
      survivalFun (ρ.map fun y ↦ y i) t = survivalFun (μ.map fun y ↦ y i) t ^ β i) :
    ∀ᵐ u : Fin d → unitInterval ∂volume,
      survivalSklarCopula ρ (fun i ↦ survivalUnit (ρ.map fun y ↦ y i)
        (genInvSurvival (survivalFun (μ.map fun y ↦ y i)) (u i))) ≤
      survivalSklarCopula ν (fun i ↦ survivalUnit (ν.map fun y ↦ y i)
        (genInvSurvival (survivalFun (μ.map fun y ↦ y i)) (u i))) := by
  filter_upwards [ae_mem_Ioo_pi_unitInterval (d := d)] with u hu
  rw [hSeq]
  refine (survivalSklarCopula ν).mono fun i ↦ ?_
  rw [← Subtype.coe_le_coe, coe_survivalUnit, coe_survivalUnit, hH, hG]
  have _ : IsProbabilityMeasure (μ.map (fun y : Fin d → ℝ ↦ y i)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).mpr inferInstance
  rw [survivalFun_def, show survivalFun (μ.map fun y ↦ y i) = fun s ↦
      1 - cdf (μ.map fun y ↦ y i) s from funext (survivalFun_def _), genInvSurvival_one_sub_cdf,
    Measure.cdf_quantile_of_noAtoms _ (sub_pos.mpr (hu i).2) (sub_lt_self 1 (hu i).1),
    show 1 - (1 - (u i : ℝ)) = (u i : ℝ) by ring]
  exact Real.rpow_le_rpow_of_exponent_ge (hu i).1 (u i).2.2 (hαβ i)

/-- Monotonicity of `SCRI_γ(X, ·)` under proportional survival marginals `Ḡ_i = F̄_i^{α_i}`,
`H̄_i = F̄_i^{β_i}` with `α_i ≤ β_i` and `Ĉ_Z = Ĉ_Y` when `γ > 1`: `SCRI_γ(X, Y) ≤ SCRI_γ(X, Z)`. -/
theorem prop4_4_of_one_lt {d : ℕ} {γ : ℝ} (hγ : 1 < γ) {α β : Fin d → ℝ}
    (hαβ : ∀ i, α i ≤ β i)
    (μ ν ρ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ν.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ρ.map (fun x ↦ x i))]
    (hSeq : survivalSklarCopula ρ = survivalSklarCopula ν)
    (hG : ∀ (i : Fin d) (t : ℝ),
      survivalFun (ν.map fun y ↦ y i) t = survivalFun (μ.map fun y ↦ y i) t ^ α i)
    (hH : ∀ (i : Fin d) (t : ℝ),
      survivalFun (ρ.map fun y ↦ y i) t = survivalFun (μ.map fun y ↦ y i) t ^ β i) :
    scri γ μ ν ≤ scri γ μ ρ := by
  have hintY := integrable_scri_of_one_lt hγ μ ν
  have hintZ := integrable_scri_of_one_lt hγ μ ρ
  have hposZ := cubeRenyiIntegral_scri_pos_of_survivalFun_rpow γ μ ρ hH hintZ
  rw [scri_def, scri_def]
  exact cubeRenyiInaccuracy_le_of_right_le_of_one_lt hγ hintZ hintY hposZ
    (ae_of_all _ fun _ ↦ survivalSklarCopula_nonneg' μ _)
    (ae_of_all _ fun _ ↦ survivalSklarCopula_nonneg' ρ _)
    (prop4_4_pointwise hαβ μ ν ρ hSeq hG hH)

/-- Monotonicity of `SCRI_γ(X, ·)` under proportional survival marginals `Ḡ_i = F̄_i^{α_i}`,
`H̄_i = F̄_i^{β_i}` with `α_i ≤ β_i` and `Ĉ_Z = Ĉ_Y` when `γ < 1`: `SCRI_γ(X, Y) ≤ SCRI_γ(X, Z)`. -/
theorem prop4_4_repaired_of_lt_one {d : ℕ} {γ : ℝ} (hγ : γ < 1) {α β : Fin d → ℝ}
    (hαβ : ∀ i, α i ≤ β i)
    (μ ν ρ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ν.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ρ.map (fun x ↦ x i))]
    (hSeq : survivalSklarCopula ρ = survivalSklarCopula ν)
    (hG : ∀ (i : Fin d) (t : ℝ),
      survivalFun (ν.map fun y ↦ y i) t = survivalFun (μ.map fun y ↦ y i) t ^ α i)
    (hH : ∀ (i : Fin d) (t : ℝ),
      survivalFun (ρ.map fun y ↦ y i) t = survivalFun (μ.map fun y ↦ y i) t ^ β i)
    (hintY : Integrable (fun u : Fin d → unitInterval ↦
      survivalSklarCopula μ u *
        survivalSklarCopula ν (fun i ↦ survivalUnit (ν.map fun y ↦ y i)
          (genInvSurvival (survivalFun (μ.map fun y ↦ y i)) (u i))) ^ (γ - 1)) volume)
    (hintZ : Integrable (fun u : Fin d → unitInterval ↦
      survivalSklarCopula μ u *
        survivalSklarCopula ρ (fun i ↦ survivalUnit (ρ.map fun y ↦ y i)
          (genInvSurvival (survivalFun (μ.map fun y ↦ y i)) (u i))) ^ (γ - 1)) volume)
    (hposZ_ae : ∀ᵐ u : Fin d → unitInterval ∂volume,
      0 < survivalSklarCopula ρ (fun i ↦ survivalUnit (ρ.map fun y ↦ y i)
        (genInvSurvival (survivalFun (μ.map fun y ↦ y i)) (u i)))) :
    scri γ μ ν ≤ scri γ μ ρ := by
  have hposY := cubeRenyiIntegral_scri_pos_of_survivalFun_rpow γ μ ν hG hintY
  rw [scri_def, scri_def]
  exact cubeRenyiInaccuracy_le_of_right_le_of_lt_one hγ hintZ hintY hposY
    (ae_of_all _ fun _ ↦ survivalSklarCopula_nonneg' μ _)
    hposZ_ae (prop4_4_pointwise hαβ μ ν ρ hSeq hG hH)

private lemma upperOrthant_right_kernel_le {d : ℕ} (μ ν ρ : Measure (Fin d → ℝ))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ν.map (fun x ↦ x i))]
    (hXY : UpperOrthantLe μ ν) :
    ∀ u : Fin d → unitInterval,
      survivalSklarCopula μ (fun i ↦ survivalUnit (μ.map fun y ↦ y i)
        (genInvSurvival (survivalFun (ρ.map fun y ↦ y i)) (u i))) ≤
      survivalSklarCopula ν (fun i ↦ survivalUnit (ν.map fun y ↦ y i)
        (genInvSurvival (survivalFun (ρ.map fun y ↦ y i)) (u i))) := by
  intro u
  let x : Fin d → ℝ := fun i ↦ genInvSurvival (survivalFun (ρ.map fun y ↦ y i)) (u i)
  rw [← jointSurvivalPi_eq_survivalSklarCopula μ x, ← jointSurvivalPi_eq_survivalSklarCopula ν x]
  rw [upperOrthantLe_def] at hXY
  exact hXY x

/-- Second-argument upper-orthant antitone bound for `γ > 1`: if `X ≤_{UO} Y`, then
`SCRI_γ(Z, Y) ≤ SCRI_γ(Z, X)`. -/
theorem prop4_5_of_one_lt {d : ℕ} {γ : ℝ} (hγ : 1 < γ)
    (μ ν ρ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ν.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ρ.map (fun x ↦ x i))]
    (hXY : UpperOrthantLe μ ν)
    (hposX : 0 < cubeRenyiIntegral γ (survivalSklarCopula ρ)
      (fun u ↦ survivalSklarCopula μ (fun i ↦ survivalUnit (μ.map fun y ↦ y i)
        (genInvSurvival (survivalFun (ρ.map fun y ↦ y i)) (u i))))) :
    scri γ ρ ν ≤ scri γ ρ μ := by
  have hintX := integrable_scri_of_one_lt hγ ρ μ
  have hintY := integrable_scri_of_one_lt hγ ρ ν
  rw [scri_def, scri_def]
  exact cubeRenyiInaccuracy_le_of_right_le_of_one_lt hγ hintX hintY hposX
    (ae_of_all _ fun _ ↦ survivalSklarCopula_nonneg' ρ _)
    (ae_of_all _ fun _ ↦ survivalSklarCopula_nonneg' μ _)
    (ae_of_all _ (upperOrthant_right_kernel_le μ ν ρ hXY))

/-- Second-argument upper-orthant antitone bound for `γ < 1`: if `X ≤_{UO} Y`, then
`SCRI_γ(Z, Y) ≤ SCRI_γ(Z, X)`. -/
theorem prop4_5_of_lt_one {d : ℕ} {γ : ℝ} (hγ : γ < 1)
    (μ ν ρ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ν.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ρ.map (fun x ↦ x i))]
    (hXY : UpperOrthantLe μ ν)
    (hintX : Integrable (fun u : Fin d → unitInterval ↦
      survivalSklarCopula ρ u *
        survivalSklarCopula μ (fun i ↦ survivalUnit (μ.map fun y ↦ y i)
          (genInvSurvival (survivalFun (ρ.map fun y ↦ y i)) (u i))) ^ (γ - 1)) volume)
    (hintY : Integrable (fun u : Fin d → unitInterval ↦
      survivalSklarCopula ρ u *
        survivalSklarCopula ν (fun i ↦ survivalUnit (ν.map fun y ↦ y i)
          (genInvSurvival (survivalFun (ρ.map fun y ↦ y i)) (u i))) ^ (γ - 1)) volume)
    (hposY : 0 < cubeRenyiIntegral γ (survivalSklarCopula ρ)
      (fun u ↦ survivalSklarCopula ν (fun i ↦ survivalUnit (ν.map fun y ↦ y i)
        (genInvSurvival (survivalFun (ρ.map fun y ↦ y i)) (u i)))))
    (hposX_ae : ∀ᵐ u : Fin d → unitInterval ∂volume,
      0 < survivalSklarCopula μ (fun i ↦ survivalUnit (μ.map fun y ↦ y i)
        (genInvSurvival (survivalFun (ρ.map fun y ↦ y i)) (u i)))) :
    scri γ ρ ν ≤ scri γ ρ μ := by
  rw [scri_def, scri_def]
  exact cubeRenyiInaccuracy_le_of_right_le_of_lt_one hγ hintX hintY hposY
    (ae_of_all _ fun _ ↦ survivalSklarCopula_nonneg' ρ _)
    hposX_ae (ae_of_all _ (upperOrthant_right_kernel_le μ ν ρ hXY))

/-! ### 3. Propositions 4.6 and 4.7: First-Argument and Three-Vector `UO` Order Bounds -/

/-- First-argument upper-orthant comparison under identical univariate marginals: if `X ≤_{UO} Y`
and `X_i =_{st} Y_i` for all `i`, then `SCRI_γ(Y, Z) ≤ SCRI_γ(X, Z)` for `γ > 1` and
`SCRI_γ(X, Z) ≤ SCRI_γ(Y, Z)` for `γ < 1`. -/
theorem prop4_6 {d : ℕ} {γ : ℝ}
    (μ ν ρ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ν.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ρ.map (fun x ↦ x i))]
    (hXY : UpperOrthantLe μ ν) (hmarg : ∀ i : Fin d, μ.map (fun x ↦ x i) = ν.map (fun x ↦ x i))
    (hintX : γ < 1 → Integrable (fun u : Fin d → unitInterval ↦
      survivalSklarCopula μ u *
        survivalSklarCopula ρ (fun i ↦ survivalUnit (ρ.map fun y ↦ y i)
          (genInvSurvival (survivalFun (μ.map fun y ↦ y i)) (u i))) ^ (γ - 1)) volume)
    (hintY : γ < 1 → Integrable (fun u : Fin d → unitInterval ↦
      survivalSklarCopula ν u *
        survivalSklarCopula ρ (fun i ↦ survivalUnit (ρ.map fun y ↦ y i)
          (genInvSurvival (survivalFun (ν.map fun y ↦ y i)) (u i))) ^ (γ - 1)) volume)
    (hposX : 0 < cubeRenyiIntegral γ (survivalSklarCopula μ)
      (fun u ↦ survivalSklarCopula ρ (fun i ↦ survivalUnit (ρ.map fun y ↦ y i)
        (genInvSurvival (survivalFun (μ.map fun y ↦ y i)) (u i))))) :
    (1 < γ → scri γ ν ρ ≤ scri γ μ ρ) ∧ (γ < 1 → scri γ μ ρ ≤ scri γ ν ρ) := by
  have hKeq (u : Fin d → unitInterval) :
      survivalSklarCopula ρ (fun i ↦ survivalUnit (ρ.map fun y ↦ y i)
        (genInvSurvival (survivalFun (μ.map fun y ↦ y i)) (u i))) =
      survivalSklarCopula ρ (fun i ↦ survivalUnit (ρ.map fun y ↦ y i)
        (genInvSurvival (survivalFun (ν.map fun y ↦ y i)) (u i))) := by
    congr 2; ext i; rw [hmarg i]
  have hle : ∀ u : Fin d → unitInterval, survivalSklarCopula μ u ≤ survivalSklarCopula ν u :=
    hXY.survivalSklarCopula_le_of_map_eval_eq hmarg
  rw [scri_def, scri_def]
  simp_rw [← hKeq]
  refine ⟨fun hγ ↦ ?_, fun hγ ↦ ?_⟩
  · have hintX' := integrable_scri_of_one_lt hγ μ ρ
    have hintY' := integrable_scri_of_one_lt hγ ν ρ
    simp_rw [← hKeq] at hintY'
    exact cubeRenyiInaccuracy_le_of_left_le_of_one_lt hγ hintX' hintY' hposX
      (ae_of_all _ fun _ ↦ survivalSklarCopula_nonneg' ρ _) (ae_of_all _ hle)
  · have hintX' := hintX hγ
    have hintY' := hintY hγ
    simp_rw [← hKeq] at hintY'
    exact cubeRenyiInaccuracy_le_of_left_le_of_lt_one hγ hintX' hintY' hposX
      (ae_of_all _ fun _ ↦ survivalSklarCopula_nonneg' ρ _) (ae_of_all _ hle)

private lemma cubeRenyiIntegral_scri_pos_of_uo_left {d : ℕ} {γ : ℝ}
    {μ ν ρ : Measure (Fin d → ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ν.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ρ.map (fun x ↦ x i))]
    (hXY : UpperOrthantLe μ ν) (hmarg : ∀ i : Fin d, μ.map (fun x ↦ x i) = ν.map (fun x ↦ x i))
    (hintX : Integrable (fun u : Fin d → unitInterval ↦
      survivalSklarCopula μ u *
        survivalSklarCopula ρ (fun i ↦ survivalUnit (ρ.map fun y ↦ y i)
          (genInvSurvival (survivalFun (μ.map fun y ↦ y i)) (u i))) ^ (γ - 1)) volume)
    (hintY : Integrable (fun u : Fin d → unitInterval ↦
      survivalSklarCopula ν u *
        survivalSklarCopula ρ (fun i ↦ survivalUnit (ρ.map fun y ↦ y i)
          (genInvSurvival (survivalFun (ν.map fun y ↦ y i)) (u i))) ^ (γ - 1)) volume)
    (hposX : 0 < cubeRenyiIntegral γ (survivalSklarCopula μ)
      (fun u ↦ survivalSklarCopula ρ (fun i ↦ survivalUnit (ρ.map fun y ↦ y i)
        (genInvSurvival (survivalFun (μ.map fun y ↦ y i)) (u i))))) :
    0 < cubeRenyiIntegral γ (survivalSklarCopula ν)
      (fun u ↦ survivalSklarCopula ρ (fun i ↦ survivalUnit (ρ.map fun y ↦ y i)
        (genInvSurvival (survivalFun (ν.map fun y ↦ y i)) (u i)))) := by
  have hle := hXY.survivalSklarCopula_le_of_map_eval_eq hmarg
  rw [cubeRenyiIntegral_def] at hposX ⊢
  refine hposX.trans_le (integral_mono hintX hintY fun u ↦ ?_)
  have hKeq : survivalSklarCopula ρ (fun i ↦ survivalUnit (ρ.map fun y ↦ y i)
      (genInvSurvival (survivalFun (μ.map fun y ↦ y i)) (u i))) =
      survivalSklarCopula ρ (fun i ↦ survivalUnit (ρ.map fun y ↦ y i)
        (genInvSurvival (survivalFun (ν.map fun y ↦ y i)) (u i))) := by
    congr 2; ext i; rw [hmarg i]
  rw [hKeq]
  exact mul_le_mul_of_nonneg_right (hle u) (Real.rpow_nonneg (survivalSklarCopula_nonneg' ρ _) _)

/-- Three-vector upper-orthant bounds when `Z ≤_{UO} Y`, `Z ≤_{UO} X`, and `Z_i =_{st} X_i`:
`SCRI_γ(X, Y) ≤ min(SCRI_γ(X, Z), SCRI_γ(Z, Y))` for `γ > 1`, and
`SCRI_γ(Z, Y) ≤ SCRI_γ(X, Y) ≤ SCRI_γ(X, Z)` for `γ < 1`. -/
theorem prop4_7_A {d : ℕ} {γ : ℝ}
    (μ ν ρ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ν.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ρ.map (fun x ↦ x i))]
    (hZY : UpperOrthantLe ρ ν) (hZX : UpperOrthantLe ρ μ)
    (hmarg : ∀ i : Fin d, ρ.map (fun x ↦ x i) = μ.map (fun x ↦ x i))
    (hintXY : γ < 1 → Integrable (fun u : Fin d → unitInterval ↦ survivalSklarCopula μ u *
      survivalSklarCopula ν (fun i ↦ survivalUnit (ν.map fun y ↦ y i)
        (genInvSurvival (survivalFun (μ.map fun y ↦ y i)) (u i))) ^ (γ - 1)) volume)
    (hintZY : γ < 1 → Integrable (fun u : Fin d → unitInterval ↦ survivalSklarCopula ρ u *
      survivalSklarCopula ν (fun i ↦ survivalUnit (ν.map fun y ↦ y i)
        (genInvSurvival (survivalFun (ρ.map fun y ↦ y i)) (u i))) ^ (γ - 1)) volume)
    (hintXZ : γ < 1 → Integrable (fun u : Fin d → unitInterval ↦ survivalSklarCopula μ u *
      survivalSklarCopula ρ (fun i ↦ survivalUnit (ρ.map fun y ↦ y i)
        (genInvSurvival (survivalFun (μ.map fun y ↦ y i)) (u i))) ^ (γ - 1)) volume)
    (hposZY : 0 < cubeRenyiIntegral γ (survivalSklarCopula ρ)
      (fun u ↦ survivalSklarCopula ν (fun i ↦ survivalUnit (ν.map fun y ↦ y i)
        (genInvSurvival (survivalFun (ρ.map fun y ↦ y i)) (u i)))))
    (hposNZ_ae : γ < 1 → ∀ᵐ u : Fin d → unitInterval ∂volume,
      0 < survivalSklarCopula ρ (fun i ↦ survivalUnit (ρ.map fun y ↦ y i)
        (genInvSurvival (survivalFun (μ.map fun y ↦ y i)) (u i)))) :
    (1 < γ → scri γ μ ν ≤ min (scri γ μ ρ) (scri γ ρ ν)) ∧
      (γ < 1 → scri γ ρ ν ≤ scri γ μ ν ∧ scri γ μ ν ≤ scri γ μ ρ) := by
  refine ⟨fun hγ ↦ ?_, fun hγ ↦ ?_⟩
  · have hposXZ := cubeRenyiIntegral_scri_pos_of_map_eval_eq γ (fun i ↦ (hmarg i).symm)
      (integrable_scri_of_one_lt hγ μ ρ)
    exact le_min (prop4_5_of_one_lt hγ ρ ν μ hZY hposXZ)
      ((prop4_6 ρ μ ν hZX hmarg (fun _ ↦ by linarith) (fun _ ↦ by linarith) hposZY).1 hγ)
  · have hposXY :=
      cubeRenyiIntegral_scri_pos_of_uo_left hZX hmarg (hintZY hγ) (hintXY hγ) hposZY
    exact ⟨(prop4_6 ρ μ ν hZX hmarg hintZY hintXY hposZY).2 hγ,
      prop4_5_of_lt_one hγ ρ ν μ hZY (hintXZ hγ) (hintXY hγ) hposXY (hposNZ_ae hγ)⟩

/-- Three-vector upper-orthant bounds when `X ≤_{UO} Z ≤_{UO} Y` and `Z_i =_{st} Y_i`:
`SCRI_γ(Y, Z) ≤ SCRI_γ(Y, X) ≤ SCRI_γ(Z, X)` for `γ > 1`, and
`max(SCRI_γ(Y, Z), SCRI_γ(Z, X)) ≤ SCRI_γ(Y, X)` for `γ < 1`. -/
theorem prop4_7_B {d : ℕ} {γ : ℝ}
    (μ ν ρ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ν.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ρ.map (fun x ↦ x i))]
    (hXZ : UpperOrthantLe μ ρ) (hZY : UpperOrthantLe ρ ν)
    (hmarg : ∀ i : Fin d, ρ.map (fun x ↦ x i) = ν.map (fun x ↦ x i))
    (hintYX : γ < 1 → Integrable (fun u : Fin d → unitInterval ↦ survivalSklarCopula ν u *
      survivalSklarCopula μ (fun i ↦ survivalUnit (μ.map fun y ↦ y i)
        (genInvSurvival (survivalFun (ν.map fun y ↦ y i)) (u i))) ^ (γ - 1)) volume)
    (hintYZ : γ < 1 → Integrable (fun u : Fin d → unitInterval ↦ survivalSklarCopula ν u *
      survivalSklarCopula ρ (fun i ↦ survivalUnit (ρ.map fun y ↦ y i)
        (genInvSurvival (survivalFun (ν.map fun y ↦ y i)) (u i))) ^ (γ - 1)) volume)
    (hintZX : γ < 1 → Integrable (fun u : Fin d → unitInterval ↦ survivalSklarCopula ρ u *
      survivalSklarCopula μ (fun i ↦ survivalUnit (μ.map fun y ↦ y i)
        (genInvSurvival (survivalFun (ρ.map fun y ↦ y i)) (u i))) ^ (γ - 1)) volume)
    (hposZX : 0 < cubeRenyiIntegral γ (survivalSklarCopula ρ)
      (fun u ↦ survivalSklarCopula μ (fun i ↦ survivalUnit (μ.map fun y ↦ y i)
        (genInvSurvival (survivalFun (ρ.map fun y ↦ y i)) (u i)))))
    (hposNX_ae : γ < 1 → ∀ᵐ u : Fin d → unitInterval ∂volume,
      0 < survivalSklarCopula μ (fun i ↦ survivalUnit (μ.map fun y ↦ y i)
        (genInvSurvival (survivalFun (ν.map fun y ↦ y i)) (u i)))) :
    (1 < γ → scri γ ν ρ ≤ scri γ ν μ ∧ scri γ ν μ ≤ scri γ ρ μ) ∧
      (γ < 1 → max (scri γ ν ρ) (scri γ ρ μ) ≤ scri γ ν μ) := by
  refine ⟨fun hγ ↦ ?_, fun hγ ↦ ?_⟩
  · have hposYX := cubeRenyiIntegral_scri_pos_of_uo_left hZY hmarg
      (integrable_scri_of_one_lt hγ ρ μ) (integrable_scri_of_one_lt hγ ν μ) hposZX
    exact ⟨prop4_5_of_one_lt hγ μ ρ ν hXZ hposYX,
      (prop4_6 ρ ν μ hZY hmarg (fun _ ↦ by linarith) (fun _ ↦ by linarith) hposZX).1 hγ⟩
  · have hposYZ :=
      cubeRenyiIntegral_scri_pos_of_map_eval_eq γ (fun i ↦ (hmarg i).symm) (hintYZ hγ)
    exact max_le (prop4_5_of_lt_one hγ μ ρ ν hXZ (hintYX hγ) (hintYZ hγ) hposYZ (hposNX_ae hγ))
      ((prop4_6 ρ ν μ hZY hmarg hintZX hintYX hposZX).2 hγ)

/-- Three-vector upper-orthant bounds when `X ≤_{UO} Z ≤_{UO} Y` and `Z_i =_{st} X_i`:
`SCRI_γ(Z, Y) ≤ SCRI_γ(X, Y) ≤ SCRI_γ(X, Z)` for `γ > 1`, and
`SCRI_γ(X, Y) ≤ min(SCRI_γ(X, Z), SCRI_γ(Z, Y))` for `γ < 1`. -/
theorem prop4_7_C_repaired {d : ℕ} {γ : ℝ}
    (μ ν ρ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ν.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ρ.map (fun x ↦ x i))]
    (hXZ : UpperOrthantLe μ ρ) (hZY : UpperOrthantLe ρ ν)
    (hmarg : ∀ i : Fin d, μ.map (fun x ↦ x i) = ρ.map (fun x ↦ x i))
    (hintXY : γ < 1 → Integrable (fun u : Fin d → unitInterval ↦ survivalSklarCopula μ u *
      survivalSklarCopula ν (fun i ↦ survivalUnit (ν.map fun y ↦ y i)
        (genInvSurvival (survivalFun (μ.map fun y ↦ y i)) (u i))) ^ (γ - 1)) volume)
    (hintZY : γ < 1 → Integrable (fun u : Fin d → unitInterval ↦ survivalSklarCopula ρ u *
      survivalSklarCopula ν (fun i ↦ survivalUnit (ν.map fun y ↦ y i)
        (genInvSurvival (survivalFun (ρ.map fun y ↦ y i)) (u i))) ^ (γ - 1)) volume)
    (hintXZ : γ < 1 → Integrable (fun u : Fin d → unitInterval ↦ survivalSklarCopula μ u *
      survivalSklarCopula ρ (fun i ↦ survivalUnit (ρ.map fun y ↦ y i)
        (genInvSurvival (survivalFun (μ.map fun y ↦ y i)) (u i))) ^ (γ - 1)) volume)
    (hposXY : 0 < cubeRenyiIntegral γ (survivalSklarCopula μ)
      (fun u ↦ survivalSklarCopula ν (fun i ↦ survivalUnit (ν.map fun y ↦ y i)
        (genInvSurvival (survivalFun (μ.map fun y ↦ y i)) (u i)))))
    (hposNZ_ae : γ < 1 → ∀ᵐ u : Fin d → unitInterval ∂volume,
      0 < survivalSklarCopula ρ (fun i ↦ survivalUnit (ρ.map fun y ↦ y i)
        (genInvSurvival (survivalFun (μ.map fun y ↦ y i)) (u i)))) :
    (1 < γ → scri γ ρ ν ≤ scri γ μ ν ∧ scri γ μ ν ≤ scri γ μ ρ) ∧
      (γ < 1 → scri γ μ ν ≤ min (scri γ μ ρ) (scri γ ρ ν)) := by
  refine ⟨fun hγ ↦ ?_,
    fun hγ ↦ le_min (prop4_5_of_lt_one hγ ρ ν μ hZY (hintXZ hγ) (hintXY hγ) hposXY (hposNZ_ae hγ))
      ((prop4_6 μ ρ ν hXZ hmarg hintXY hintZY hposXY).2 hγ)⟩
  have hposXZ :=
    cubeRenyiIntegral_scri_pos_of_map_eval_eq γ hmarg (integrable_scri_of_one_lt hγ μ ρ)
  exact ⟨(prop4_6 μ ρ ν hXZ hmarg (fun _ ↦ by linarith) (fun _ ↦ by linarith) hposXY).1 hγ,
    prop4_5_of_one_lt hγ ρ ν μ hZY hposXZ⟩

/-- Three-vector upper-orthant bounds when `Y ≤_{UO} Z`, `X ≤_{UO} Z`, and `Z_i =_{st} X_i`:
`max(SCRI_γ(X, Z), SCRI_γ(Z, Y)) ≤ SCRI_γ(X, Y)` for `γ > 1`, and
`SCRI_γ(X, Z) ≤ SCRI_γ(X, Y) ≤ SCRI_γ(Z, Y)` for `γ < 1`. -/
theorem prop4_7_D_repaired {d : ℕ} {γ : ℝ}
    (μ ν ρ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ν.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ρ.map (fun x ↦ x i))]
    (hYZ : UpperOrthantLe ν ρ) (hXZ : UpperOrthantLe μ ρ)
    (hmarg : ∀ i : Fin d, μ.map (fun x ↦ x i) = ρ.map (fun x ↦ x i))
    (hintXY : γ < 1 → Integrable (fun u : Fin d → unitInterval ↦ survivalSklarCopula μ u *
      survivalSklarCopula ν (fun i ↦ survivalUnit (ν.map fun y ↦ y i)
        (genInvSurvival (survivalFun (μ.map fun y ↦ y i)) (u i))) ^ (γ - 1)) volume)
    (hintZY : γ < 1 → Integrable (fun u : Fin d → unitInterval ↦ survivalSklarCopula ρ u *
      survivalSklarCopula ν (fun i ↦ survivalUnit (ν.map fun y ↦ y i)
        (genInvSurvival (survivalFun (ρ.map fun y ↦ y i)) (u i))) ^ (γ - 1)) volume)
    (hintXZ : γ < 1 → Integrable (fun u : Fin d → unitInterval ↦ survivalSklarCopula μ u *
      survivalSklarCopula ρ (fun i ↦ survivalUnit (ρ.map fun y ↦ y i)
        (genInvSurvival (survivalFun (μ.map fun y ↦ y i)) (u i))) ^ (γ - 1)) volume)
    (hposXY : 0 < cubeRenyiIntegral γ (survivalSklarCopula μ)
      (fun u ↦ survivalSklarCopula ν (fun i ↦ survivalUnit (ν.map fun y ↦ y i)
        (genInvSurvival (survivalFun (μ.map fun y ↦ y i)) (u i)))))
    (hposNY_ae : γ < 1 → ∀ᵐ u : Fin d → unitInterval ∂volume,
      0 < survivalSklarCopula ν (fun i ↦ survivalUnit (ν.map fun y ↦ y i)
        (genInvSurvival (survivalFun (μ.map fun y ↦ y i)) (u i)))) :
    (1 < γ → max (scri γ μ ρ) (scri γ ρ ν) ≤ scri γ μ ν) ∧
      (γ < 1 → scri γ μ ρ ≤ scri γ μ ν ∧ scri γ μ ν ≤ scri γ ρ ν) := by
  refine ⟨fun hγ ↦ max_le (prop4_5_of_one_lt hγ ν ρ μ hYZ hposXY)
      ((prop4_6 μ ρ ν hXZ hmarg (fun _ ↦ by linarith) (fun _ ↦ by linarith) hposXY).1 hγ),
    fun hγ ↦ ?_⟩
  have hposXZ := cubeRenyiIntegral_scri_pos_of_map_eval_eq γ hmarg (hintXZ hγ)
  exact ⟨prop4_5_of_lt_one hγ ν ρ μ hYZ (hintXY hγ) (hintXZ hγ) hposXZ (hposNY_ae hγ),
    (prop4_6 μ ρ ν hXZ hmarg hintXY hintZY hposXY).2 hγ⟩

/-! ### 4. Counterexamples to Source Discrepancies in Propositions 4.4(B), 4.7(C)(ii), and
4.7(D)(ii) -/

private lemma scri_half_indep_indep :
    scri (1 / 2 : ℝ) (MultivariateCopula.indep 2).measure (MultivariateCopula.indep 2).measure =
      2 * Real.log (4 / 9 : ℝ) := by
  let μ := (MultivariateCopula.indep 2).measure
  let g : ℝ → ℝ → ℝ := fun u v ↦ u ^ (1 / 2 : ℝ) * v ^ (1 / 2 : ℝ)
  have hg_int : Integrable (fun u : Fin 2 → unitInterval ↦ g (u 0) (u 1)) volume := by
    have hmp := (volume_preserving_finTwoArrow unitInterval).symm
    have h0 : Integrable (fun p : unitInterval ↦ (p : ℝ) ^ (1 / 2 : ℝ)) volume := by
      rw [integrable_unitInterval_iff_integrableOn_Ioc (f := fun t : ℝ ↦ t ^ (1 / 2 : ℝ)),
        ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have hprod : Integrable (fun p : unitInterval × unitInterval ↦
        (p.1 : ℝ) ^ (1 / 2 : ℝ) * (p.2 : ℝ) ^ (1 / 2 : ℝ)) volume := h0.mul_prod h0
    have heq : (fun p : unitInterval × unitInterval ↦
        (p.1 : ℝ) ^ (1 / 2 : ℝ) * (p.2 : ℝ) ^ (1 / 2 : ℝ)) =
        (fun u : Fin 2 → unitInterval ↦ g (u 0) (u 1)) ∘
          ⇑(MeasurableEquiv.finTwoArrow (α := unitInterval)).symm := by
      ext p; simp [MeasurableEquiv.finTwoArrow, g]
    rw [heq] at hprod
    exact (hmp.integrable_comp_emb
      (MeasurableEquiv.finTwoArrow (α := unitInterval)).symm.measurableEmbedding).mp hprod
  rw [scri_self_eq_scre, scre_def, cubeRenyiInaccuracy_def, cubeRenyiIntegral_def]
  have hcongr : (fun u : Fin 2 → unitInterval ↦
      survivalSklarCopula μ u * survivalSklarCopula μ u ^ ((1 / 2 : ℝ) - 1)) =ᵐ[volume]
      (fun u : Fin 2 → unitInterval ↦ g (u 0) (u 1)) := by
    filter_upwards [ae_mem_Ioo_pi_unitInterval (d := 2)] with u hu
    have hS : survivalSklarCopula μ = MultivariateCopula.indep 2 := by
      rw [survivalSklarCopula_def, show multivariateSklarCopula μ = MultivariateCopula.indep 2 by
        simp [μ], MultivariateCopula.survival_indep]
    rw [hS, MultivariateCopula.indep_apply, Fin.prod_univ_two]
    have hp0 : 0 < (u 0 : ℝ) := (hu 0).1
    have hp1 : 0 < (u 1 : ℝ) := (hu 1).1
    calc (u 0 : ℝ) * (u 1 : ℝ) * ((u 0 : ℝ) * (u 1 : ℝ)) ^ ((1 / 2 : ℝ) - 1)
        = ((u 0 : ℝ) * (u 1 : ℝ)) ^ (1 : ℝ) * ((u 0 : ℝ) * (u 1 : ℝ)) ^ ((1 / 2 : ℝ) - 1) := by
            rw [Real.rpow_one]
      _ = ((u 0 : ℝ) * (u 1 : ℝ)) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_add (mul_pos hp0 hp1)]; ring_nf
      _ = g (u 0) (u 1) := Real.mul_rpow hp0.le hp1.le
  rw [integral_congr_ae hcongr, integral_cube_two hg_int]
  have hrpow_half : ∫ t in (0 : ℝ)..1, t ^ (1 / 2 : ℝ) = 2 / 3 := by
    rw [_root_.integral_rpow (Or.inl (by norm_num))]
    norm_num
  have hinner (x : ℝ) : ∫ y in (0 : ℝ)..1, g x y = x ^ (1 / 2 : ℝ) * (2 / 3) := by
    simp only [g, intervalIntegral.integral_const_mul, hrpow_half]
  have houter : ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, g x y = 4 / 9 := by
    simp_rw [hinner, intervalIntegral.integral_mul_const, hrpow_half]
    norm_num
  rw [houter, renyiFactor_def]
  norm_num

private lemma scri_half_indep_beta12 {ν : Measure (Fin 2 → ℝ)} [IsProbabilityMeasure ν]
    [∀ i : Fin 2, NullSingletonClass (ν.map fun x ↦ x i)]
    (hν_eq : ν = Measure.pi fun _ : Fin 2 ↦ beta12Measure) :
    scri (1 / 2 : ℝ) (MultivariateCopula.indep 2).measure ν = 0 := by
  let μ := (MultivariateCopula.indep 2).measure
  rw [scri_def, cubeRenyiInaccuracy_def, cubeRenyiIntegral_def]
  have hcongr : (fun u : Fin 2 → unitInterval ↦
      survivalSklarCopula μ u * survivalSklarCopula ν
        (fun i ↦ survivalUnit (ν.map fun y ↦ y i)
          (genInvSurvival (survivalFun (μ.map fun y ↦ y i)) (u i))) ^ ((1 / 2 : ℝ) - 1)) =ᵐ[volume]
      (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [ae_mem_Ioo_pi_unitInterval (d := 2)] with u hu
    have hSμ : survivalSklarCopula μ = MultivariateCopula.indep 2 := by
      rw [survivalSklarCopula_def, show multivariateSklarCopula μ = MultivariateCopula.indep 2 by
        simp [μ], MultivariateCopula.survival_indep]
    have hSν : survivalSklarCopula ν = MultivariateCopula.indep 2 := by
      have _ : IsProbabilityMeasure beta12Measure := beta12Measure_isProbability
      have _ : NullSingletonClass beta12Measure := beta12Measure_nullSingleton
      subst hν_eq
      rw [survivalSklarCopula_def, multivariateSklarCopula_pi, MultivariateCopula.survival_indep]
    have hq (i : Fin 2) :
        (survivalUnit (ν.map fun y ↦ y i)
          (genInvSurvival (survivalFun (μ.map fun y ↦ y i)) (u i)) : ℝ) = (u i : ℝ) ^ 2 := by
      have hmapν : ν.map (fun y : Fin 2 → ℝ ↦ y i) = beta12Measure := by
        have _ : IsProbabilityMeasure beta12Measure := beta12Measure_isProbability
        rw [hν_eq]
        change (Measure.pi fun _ : Fin 2 ↦ beta12Measure).map (Function.eval i) = beta12Measure
        rw [Measure.pi_map_eval, Finset.prod_eq_one (fun _ _ ↦ measure_univ), one_smul]
      have hmapμ : μ.map (fun y : Fin 2 → ℝ ↦ y i) = unitUniformMeasure :=
        (MultivariateCopula.indep 2).map_eval_measure i
      rw [coe_survivalUnit, hmapν, hmapμ, survivalFun_beta12Measure, survivalFun_def,
        show survivalFun unitUniformMeasure = fun s ↦ 1 - cdf unitUniformMeasure s from
          funext (survivalFun_def _), genInvSurvival_one_sub_cdf,
        Measure.cdf_quantile_of_noAtoms _ (sub_pos.mpr (hu i).2) (sub_lt_self 1 (hu i).1)]
      norm_num
    rw [hSμ, hSν, MultivariateCopula.indep_apply, MultivariateCopula.indep_apply,
      Fin.prod_univ_two, Fin.prod_univ_two, hq 0, hq 1]
    have hp0 : 0 < (u 0 : ℝ) := (hu 0).1
    have hp1 : 0 < (u 1 : ℝ) := (hu 1).1
    have hsq : (u 0 : ℝ) ^ 2 * (u 1 : ℝ) ^ 2 = ((u 0 : ℝ) * (u 1 : ℝ)) ^ (2 : ℝ) := by
      rw [Real.rpow_two]; ring
    rw [hsq, ← Real.rpow_mul (mul_pos hp0 hp1).le,
      show (2 : ℝ) * ((1 / 2 : ℝ) - 1) = -1 by norm_num, Real.rpow_neg_one]
    exact mul_inv_cancel₀ (mul_pos hp0 hp1).ne'
  rw [integral_congr_ae hcongr, integral_const]
  simp [Measure.real]

/-- Counterexample showing that for `X = Z = (indep 2).measure` and `Y = (Beta(1, 2))^2` at
`γ = 1 / 2`, we have `Ḡ_i = F̄_i^1`, `H̄_i = F̄_i^2`, and `Ĉ_Y = Ĉ_Z`, while
`SCRI_{1/2}(X, Z) = 2 log(4/9) < 0 = SCRI_{1/2}(X, Y)`. -/
theorem prop4_4_counterexample :
    ∃ (μ ν ρ : Measure (Fin 2 → ℝ)) (_ : IsProbabilityMeasure μ) (_ : IsProbabilityMeasure ν)
      (_ : IsProbabilityMeasure ρ)
      (_ : ∀ i : Fin 2, NullSingletonClass (μ.map (fun x ↦ x i)))
      (_ : ∀ i : Fin 2, NullSingletonClass (ν.map (fun x ↦ x i)))
      (_ : ∀ i : Fin 2, NullSingletonClass (ρ.map (fun x ↦ x i))),
      survivalSklarCopula ρ = survivalSklarCopula ν ∧
      (∀ (i : Fin 2) (t : ℝ),
        survivalFun (ν.map fun y ↦ y i) t = survivalFun (μ.map fun y ↦ y i) t ^ (1 : ℝ)) ∧
      (∀ (i : Fin 2) (t : ℝ),
        survivalFun (ρ.map fun y ↦ y i) t = survivalFun (μ.map fun y ↦ y i) t ^ (2 : ℝ)) ∧
      scri (1 / 2 : ℝ) μ ν < scri (1 / 2 : ℝ) μ ρ := by
  have _ : IsProbabilityMeasure beta12Measure := beta12Measure_isProbability
  have _ : NullSingletonClass beta12Measure := beta12Measure_nullSingleton
  let μ := (MultivariateCopula.indep 2).measure
  let ρ := Measure.pi (fun _ : Fin 2 ↦ beta12Measure)
  refine ⟨μ, μ, ρ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ?_, fun i t ↦ by simp, fun i t ↦ ?_, ?_⟩
  · have h1 : survivalSklarCopula μ = MultivariateCopula.indep 2 := by simp [μ]
    have h2 : survivalSklarCopula ρ = MultivariateCopula.indep 2 := by simp [ρ]
    rw [h1, h2]
  · have hmapρ : ρ.map (fun y : Fin 2 → ℝ ↦ y i) = beta12Measure := by
      change (Measure.pi fun _ : Fin 2 ↦ beta12Measure).map (Function.eval i) = beta12Measure
      rw [Measure.pi_map_eval, Finset.prod_eq_one (fun _ _ ↦ measure_univ), one_smul]
    have hmapμ : μ.map (fun y : Fin 2 → ℝ ↦ y i) = unitUniformMeasure :=
      (MultivariateCopula.indep 2).map_eval_measure i
    rw [hmapρ, hmapμ, survivalFun_beta12Measure]
  · rw [scri_half_indep_indep, scri_half_indep_beta12 rfl]
    exact mul_neg_of_pos_of_neg (by norm_num) (Real.log_neg (by norm_num) (by norm_num))

private def oneSubSqMeasure : Measure ℝ :=
  unitUniformMeasure.map (fun t : ℝ ↦ 1 - t ^ 2)

private lemma oneSubSqMeasure_isProbability : IsProbabilityMeasure oneSubSqMeasure :=
  (Measure.isProbabilityMeasure_map_iff
    (measurable_const.sub (measurable_id.pow_const 2)).aemeasurable).mpr inferInstance

private lemma oneSubSqMeasure_nullSingleton : NullSingletonClass oneSubSqMeasure := by
  have hm : Measurable (fun t : ℝ ↦ 1 - t ^ 2) :=
    measurable_const.sub (measurable_id.pow_const 2)
  refine ⟨fun x ↦ ?_⟩
  rw [oneSubSqMeasure, Measure.map_apply hm (measurableSet_singleton x)]
  have hsub : (fun t : ℝ ↦ 1 - t ^ 2) ⁻¹' {x} ⊆
      ({Real.sqrt (1 - x), -Real.sqrt (1 - x)} : Set ℝ) := by
    intro t ht
    rw [Set.mem_preimage, Set.mem_singleton_iff] at ht
    have hsq : t ^ 2 = 1 - x := by linarith
    have hnn : 0 ≤ 1 - x := by rw [← hsq]; exact sq_nonneg t
    rcases eq_or_eq_neg_of_sq_eq_sq t (Real.sqrt (1 - x))
        (by rw [hsq, Real.sq_sqrt hnn]) with h | h
    · exact Or.inl h
    · exact Or.inr (Set.mem_singleton_iff.mpr h)
  exact measure_mono_null hsub ((Set.toFinite _).measure_zero _)

private lemma unitUniformMeasure_real_Ioc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    unitUniformMeasure.real (Set.Ioc a b) = b - a := by
  have hsdiff : Set.Iic b \ Set.Iic a = Set.Ioc a b := by
    ext z; simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_Ioc]
    exact ⟨fun h ↦ ⟨not_le.mp h.2, h.1⟩, fun h ↦ ⟨h.2, not_le.mpr h.1⟩⟩
  rw [← hsdiff, measureReal_sdiff (Set.Iic_subset_Iic.mpr hab) measurableSet_Iic,
    ← cdf_eq_real, ← cdf_eq_real, cdf_unitUniformMeasure, cdf_unitUniformMeasure,
    min_eq_left hb, max_eq_right (ha.trans hab), min_eq_left (hab.trans hb), max_eq_right ha]

private lemma survivalFun_oneSubSqMeasure (t : ℝ) :
    survivalFun oneSubSqMeasure t = survivalFun unitUniformMeasure t ^ (1 / 2 : ℝ) := by
  have _ : IsProbabilityMeasure oneSubSqMeasure := oneSubSqMeasure_isProbability
  have hm : Measurable (fun z : ℝ ↦ 1 - z ^ 2) :=
    measurable_const.sub (measurable_id.pow_const 2)
  rw [survivalFun_eq_measureReal_Ioi, oneSubSqMeasure,
    map_measureReal_apply hm measurableSet_Ioi]
  have hIoc1 : unitUniformMeasure.real (Set.Ioc (0 : ℝ) 1) = 1 := by
    rw [unitUniformMeasure_real_Ioc le_rfl zero_le_one le_rfl]; norm_num
  have hIoc_null : unitUniformMeasure (Set.Ioc (0 : ℝ) 1)ᶜ = 0 := by
    have h1 : unitUniformMeasure (Set.Ioc (0 : ℝ) 1) = 1 := by
      have hr : unitUniformMeasure.real (Set.Ioc (0 : ℝ) 1) = 1 := hIoc1
      rw [measureReal_def] at hr
      exact (ENNReal.toReal_eq_one_iff _).mp hr
    rw [measure_compl measurableSet_Ioc (measure_ne_top _ _), h1]; simp
  rcases lt_or_ge t 0 with ht0 | ht0
  · have hpre : Set.Ioc (0 : ℝ) 1 ⊆ (fun z : ℝ ↦ 1 - z ^ 2) ⁻¹' Set.Ioi t := by
      intro z hz; simp only [Set.mem_preimage, Set.mem_Ioi]
      have h1 : z ^ 2 ≤ 1 := by nlinarith [hz.1, hz.2]
      linarith
    have h1 : unitUniformMeasure.real ((fun z : ℝ ↦ 1 - z ^ 2) ⁻¹' Set.Ioi t) = 1 :=
      le_antisymm measureReal_le_one
        (calc (1 : ℝ) = unitUniformMeasure.real (Set.Ioc 0 1) := hIoc1.symm
          _ ≤ unitUniformMeasure.real ((fun z : ℝ ↦ 1 - z ^ 2) ⁻¹' Set.Ioi t) :=
            measureReal_mono hpre)
    have hU : survivalFun unitUniformMeasure t = 1 := by
      rw [survivalFun_def, cdf_unitUniformMeasure, min_eq_left (ht0.le.trans zero_le_one),
        max_eq_left ht0.le]; norm_num
    rw [h1, hU, Real.one_rpow]
  · rcases le_or_gt 1 t with ht1 | ht1
    · have hpre : (fun z : ℝ ↦ 1 - z ^ 2) ⁻¹' Set.Ioi t = ∅ :=
        Set.eq_empty_of_forall_notMem fun z hz ↦ by
          simp only [Set.mem_preimage, Set.mem_Ioi] at hz; nlinarith [sq_nonneg z]
      have hU : survivalFun unitUniformMeasure t = 0 := by
        rw [survivalFun_def, cdf_unitUniformMeasure, min_eq_right ht1, max_eq_right zero_le_one]
        norm_num
      rw [hpre, measureReal_empty, hU, Real.zero_rpow (by norm_num)]
    · let r := Real.sqrt (1 - t)
      have hr0 : 0 < r := Real.sqrt_pos.mpr (sub_pos.mpr ht1)
      have hr1 : r ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith⟩
      have hpre_eq : ((fun z : ℝ ↦ 1 - z ^ 2) ⁻¹' Set.Ioi t) ∩ Set.Ioc (0 : ℝ) 1 =
          Set.Ioo 0 r := by
        ext z; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi, Set.mem_Ioc,
          Set.mem_Ioo]
        constructor
        · rintro ⟨hz, hz0, _⟩
          have hz_sq : z ^ 2 < 1 - t := by linarith
          exact ⟨hz0, Real.lt_sqrt_of_sq_lt hz_sq⟩
        · rintro ⟨hz0, hzr⟩
          refine ⟨?_, hz0, hzr.le.trans hr1⟩
          have hz_sq : z ^ 2 < r ^ 2 := sq_lt_sq' (by linarith) hzr
          rw [Real.sq_sqrt (sub_pos.mpr ht1).le] at hz_sq; linarith
      have hIoo_eq :
          unitUniformMeasure.real (Set.Ioo 0 r) = unitUniformMeasure.real (Set.Ioc 0 r) := by
        refine measureReal_eq_measureReal_of_null_sdiff Set.Ioo_subset_Ioc_self ?_
        have hs : Set.Ioc 0 r \ Set.Ioo 0 r = {r} := by
          ext z; simp only [Set.mem_sdiff, Set.mem_Ioc, Set.mem_Ioo, Set.mem_singleton_iff]
          exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ le_antisymm h2 (not_lt.mp (fun hc ↦ h3 ⟨h1, hc⟩)),
            fun h ↦ ⟨⟨h.symm ▸ hr0, h.le⟩, fun ⟨_, hc⟩ ↦ hc.ne h⟩⟩
        rw [hs, measureReal_def, measure_singleton]; simp
      have hreal : unitUniformMeasure.real ((fun z : ℝ ↦ 1 - z ^ 2) ⁻¹' Set.Ioi t) = r := by
        have hres : unitUniformMeasure.real ((fun z : ℝ ↦ 1 - z ^ 2) ⁻¹' Set.Ioi t) =
            unitUniformMeasure.real (((fun z : ℝ ↦ 1 - z ^ 2) ⁻¹' Set.Ioi t) ∩ Set.Ioc 0 1) := by
          refine (measureReal_eq_measureReal_of_null_sdiff Set.inter_subset_left ?_).symm
          rw [measureReal_eq_zero_iff]
          have hsub : ((fun z : ℝ ↦ 1 - z ^ 2) ⁻¹' Set.Ioi t) \
              (((fun z : ℝ ↦ 1 - z ^ 2) ⁻¹' Set.Ioi t) ∩ Set.Ioc 0 1) ⊆
              (Set.Ioc (0 : ℝ) 1)ᶜ := fun z ⟨h1, h2⟩ hc ↦ h2 ⟨h1, hc⟩
          exact measure_mono_null hsub hIoc_null
        rw [hres, hpre_eq, hIoo_eq, unitUniformMeasure_real_Ioc le_rfl hr0.le hr1, sub_zero]
      have hU : survivalFun unitUniformMeasure t = 1 - t := by
        rw [survivalFun_def, cdf_unitUniformMeasure, min_eq_left ht1.le, max_eq_right ht0]
      rw [hreal, hU]
      exact Real.sqrt_eq_rpow (1 - t)

/-- Counterexample showing that for `X = Z = (indep 2).measure` and `Y = oneSubSqMeasure^2` at
`γ = 1 / 2`, `X ≤_{UO} Z ≤_{UO} Y` and `Z_i =_{st} X_i` hold while
`min(SCRI_{1/2}(X, Z), SCRI_{1/2}(Z, Y)) = 2 log(16/49) < 2 log(4/9) = SCRI_{1/2}(X, Z)`. -/
theorem prop4_7_C_counterexample :
    ∃ (μ ν ρ : Measure (Fin 2 → ℝ)) (_ : IsProbabilityMeasure μ) (_ : IsProbabilityMeasure ν)
      (_ : IsProbabilityMeasure ρ)
      (_ : ∀ i : Fin 2, NullSingletonClass (μ.map (fun x ↦ x i)))
      (_ : ∀ i : Fin 2, NullSingletonClass (ν.map (fun x ↦ x i)))
      (_ : ∀ i : Fin 2, NullSingletonClass (ρ.map (fun x ↦ x i))),
      UpperOrthantLe μ ρ ∧ UpperOrthantLe ρ ν ∧
      (∀ i : Fin 2, ρ.map (fun x ↦ x i) = μ.map (fun x ↦ x i)) ∧
      min (scri (1 / 2 : ℝ) μ ρ) (scri (1 / 2 : ℝ) ρ ν) < scri (1 / 2 : ℝ) μ ρ := by
  have _ : IsProbabilityMeasure oneSubSqMeasure := oneSubSqMeasure_isProbability
  have _ : NullSingletonClass oneSubSqMeasure := oneSubSqMeasure_nullSingleton
  let μ := (MultivariateCopula.indep 2).measure
  let ν := Measure.pi (fun _ : Fin 2 ↦ oneSubSqMeasure)
  have hUO : UpperOrthantLe μ ν := by
    rw [upperOrthantLe_def]
    intro x
    rw [jointSurvivalPi_eq_survivalSklarCopula, jointSurvivalPi_eq_survivalSklarCopula]
    have hSμ : survivalSklarCopula μ = MultivariateCopula.indep 2 := by simp [μ]
    have hSν : survivalSklarCopula ν = MultivariateCopula.indep 2 := by simp [ν]
    rw [hSμ, hSν, MultivariateCopula.indep_apply, MultivariateCopula.indep_apply,
      Fin.prod_univ_two, Fin.prod_univ_two]
    have hle (i : Fin 2) :
        (survivalUnit (μ.map fun y ↦ y i) (x i) : ℝ) ≤
          (survivalUnit (ν.map fun y ↦ y i) (x i) : ℝ) := by
      have hmapν : ν.map (fun y : Fin 2 → ℝ ↦ y i) = oneSubSqMeasure := by
        change (Measure.pi fun _ : Fin 2 ↦ oneSubSqMeasure).map (Function.eval i) =
          oneSubSqMeasure
        rw [Measure.pi_map_eval, Finset.prod_eq_one (fun _ _ ↦ measure_univ), one_smul]
      have hmapμ : μ.map (fun y : Fin 2 → ℝ ↦ y i) = unitUniformMeasure :=
        (MultivariateCopula.indep 2).map_eval_measure i
      rw [coe_survivalUnit, coe_survivalUnit, hmapν, hmapμ, survivalFun_oneSubSqMeasure]
      exact Real.self_le_rpow_of_le_one (survivalFun_nonneg _ _) (survivalFun_le_one _ _)
        (by norm_num)
    exact mul_le_mul (hle 0) (hle 1) (unitInterval.nonneg _) (unitInterval.nonneg _)
  have hscri_μν : scri (1 / 2 : ℝ) μ ν = 2 * Real.log (16 / 49 : ℝ) := by
    let g : ℝ → ℝ → ℝ := fun u v ↦ u ^ (3 / 4 : ℝ) * v ^ (3 / 4 : ℝ)
    have hg_int : Integrable (fun u : Fin 2 → unitInterval ↦ g (u 0) (u 1)) volume := by
      have hmp := (volume_preserving_finTwoArrow unitInterval).symm
      have h0 : Integrable (fun p : unitInterval ↦ (p : ℝ) ^ (3 / 4 : ℝ)) volume := by
        rw [integrable_unitInterval_iff_integrableOn_Ioc (f := fun t : ℝ ↦ t ^ (3 / 4 : ℝ)),
          ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
        exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      have hprod : Integrable (fun p : unitInterval × unitInterval ↦
          (p.1 : ℝ) ^ (3 / 4 : ℝ) * (p.2 : ℝ) ^ (3 / 4 : ℝ)) volume := h0.mul_prod h0
      have heq : (fun p : unitInterval × unitInterval ↦
          (p.1 : ℝ) ^ (3 / 4 : ℝ) * (p.2 : ℝ) ^ (3 / 4 : ℝ)) =
          (fun u : Fin 2 → unitInterval ↦ g (u 0) (u 1)) ∘
            ⇑(MeasurableEquiv.finTwoArrow (α := unitInterval)).symm := by
        ext p; simp [MeasurableEquiv.finTwoArrow, g]
      rw [heq] at hprod
      exact (hmp.integrable_comp_emb
        (MeasurableEquiv.finTwoArrow (α := unitInterval)).symm.measurableEmbedding).mp hprod
    rw [scri_def, cubeRenyiInaccuracy_def, cubeRenyiIntegral_def]
    have hcongr : (fun u : Fin 2 → unitInterval ↦
        survivalSklarCopula μ u * survivalSklarCopula ν
          (fun i ↦ survivalUnit (ν.map fun y ↦ y i)
            (genInvSurvival (survivalFun (μ.map fun y ↦ y i)) (u i))) ^
            ((1 / 2 : ℝ) - 1)) =ᵐ[volume]
        (fun u : Fin 2 → unitInterval ↦ g (u 0) (u 1)) := by
      filter_upwards [ae_mem_Ioo_pi_unitInterval (d := 2)] with u hu
      have hSμ : survivalSklarCopula μ = MultivariateCopula.indep 2 := by simp [μ]
      have hSν : survivalSklarCopula ν = MultivariateCopula.indep 2 := by simp [ν]
      have hq (i : Fin 2) :
          (survivalUnit (ν.map fun y ↦ y i)
            (genInvSurvival (survivalFun (μ.map fun y ↦ y i)) (u i)) : ℝ) =
            (u i : ℝ) ^ (1 / 2 : ℝ) := by
        have hmapν : ν.map (fun y : Fin 2 → ℝ ↦ y i) = oneSubSqMeasure := by
          change (Measure.pi fun _ : Fin 2 ↦ oneSubSqMeasure).map (Function.eval i) =
            oneSubSqMeasure
          rw [Measure.pi_map_eval, Finset.prod_eq_one (fun _ _ ↦ measure_univ), one_smul]
        have hmapμ : μ.map (fun y : Fin 2 → ℝ ↦ y i) = unitUniformMeasure :=
          (MultivariateCopula.indep 2).map_eval_measure i
        rw [coe_survivalUnit, hmapν, hmapμ, survivalFun_oneSubSqMeasure, survivalFun_def,
          show survivalFun unitUniformMeasure = fun s ↦ 1 - cdf unitUniformMeasure s from
            funext (survivalFun_def _), genInvSurvival_one_sub_cdf,
          Measure.cdf_quantile_of_noAtoms _ (sub_pos.mpr (hu i).2) (sub_lt_self 1 (hu i).1)]
        norm_num
      rw [hSμ, hSν, MultivariateCopula.indep_apply, MultivariateCopula.indep_apply,
        Fin.prod_univ_two, Fin.prod_univ_two, hq 0, hq 1]
      have hp0 : 0 < (u 0 : ℝ) := (hu 0).1
      have hp1 : 0 < (u 1 : ℝ) := (hu 1).1
      have hmul : ((u 0 : ℝ) ^ (1 / 2 : ℝ) * (u 1 : ℝ) ^ (1 / 2 : ℝ)) ^ ((1 / 2 : ℝ) - 1) =
          (u 0 : ℝ) ^ (-1 / 4 : ℝ) * (u 1 : ℝ) ^ (-1 / 4 : ℝ) := by
        rw [Real.mul_rpow (Real.rpow_nonneg hp0.le _) (Real.rpow_nonneg hp1.le _),
          ← Real.rpow_mul hp0.le, ← Real.rpow_mul hp1.le]
        norm_num
      rw [hmul]
      calc (u 0 : ℝ) * (u 1 : ℝ) * ((u 0 : ℝ) ^ (-1 / 4 : ℝ) * (u 1 : ℝ) ^ (-1 / 4 : ℝ))
          = ((u 0 : ℝ) ^ (1 : ℝ) * (u 0 : ℝ) ^ (-1 / 4 : ℝ)) *
              ((u 1 : ℝ) ^ (1 : ℝ) * (u 1 : ℝ) ^ (-1 / 4 : ℝ)) := by
              rw [Real.rpow_one, Real.rpow_one]; ring
        _ = g (u 0) (u 1) := by
              rw [← Real.rpow_add hp0, ← Real.rpow_add hp1]; dsimp only [g]; norm_num
    rw [integral_congr_ae hcongr, integral_cube_two hg_int]
    have hrpow_34 : ∫ t in (0 : ℝ)..1, t ^ (3 / 4 : ℝ) = 4 / 7 := by
      rw [_root_.integral_rpow (Or.inl (by norm_num))]
      norm_num
    have hinner (x : ℝ) : ∫ y in (0 : ℝ)..1, g x y = x ^ (3 / 4 : ℝ) * (4 / 7) := by
      simp only [g, intervalIntegral.integral_const_mul, hrpow_34]
    have houter : ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, g x y = 16 / 49 := by
      simp_rw [hinner, intervalIntegral.integral_mul_const, hrpow_34]
      norm_num
    rw [houter, renyiFactor_def]
    norm_num
  refine ⟨μ, ν, μ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, upperOrthantLe_refl _, hUO, fun _ ↦ rfl, ?_⟩
  refine lt_of_le_of_lt (min_le_right _ _) ?_
  rw [hscri_μν, scri_half_indep_indep]
  have hlog : Real.log (16 / 49 : ℝ) < Real.log (4 / 9 : ℝ) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  linarith

/-- Counterexample showing that for `X = Y = (indep 2).measure` and `Z = (frechetUpper 2).measure`
at `γ = 2`, we have `Y ≤_{UO} Z`, `X ≤_{UO} Z`, and `Z_i =_{st} X_i`, while
`SCRI_2(Z, Y) = log(15 / 2) < log 9 = SCRI_2(X, Y)`. -/
theorem prop4_7_D_i_counterexample :
    ∃ (μ ν ρ : Measure (Fin 2 → ℝ)) (_ : IsProbabilityMeasure μ) (_ : IsProbabilityMeasure ν)
      (_ : IsProbabilityMeasure ρ)
      (_ : ∀ i : Fin 2, NullSingletonClass (μ.map (fun x ↦ x i)))
      (_ : ∀ i : Fin 2, NullSingletonClass (ν.map (fun x ↦ x i)))
      (_ : ∀ i : Fin 2, NullSingletonClass (ρ.map (fun x ↦ x i))),
      UpperOrthantLe ν ρ ∧ UpperOrthantLe μ ρ ∧
      (∀ i : Fin 2, ρ.map (fun x ↦ x i) = μ.map (fun x ↦ x i)) ∧
      scri 2 ρ ν < scri 2 μ ν := by
  let μ := (MultivariateCopula.indep 2).measure
  let ρ := (MultivariateCopula.frechetUpper 2).measure
  have hmarg : ∀ i : Fin 2, ρ.map (fun x ↦ x i) = μ.map (fun x ↦ x i) := fun i ↦ by
    rw [(MultivariateCopula.frechetUpper 2).map_eval_measure i,
      (MultivariateCopula.indep 2).map_eval_measure i]
  have hUO : UpperOrthantLe μ ρ := by
    rw [upperOrthantLe_def]
    intro x
    rw [jointSurvivalPi_eq_survivalSklarCopula, jointSurvivalPi_eq_survivalSklarCopula]
    have hSμ : survivalSklarCopula μ = MultivariateCopula.indep 2 := by simp [μ]
    have hSρ : survivalSklarCopula ρ = MultivariateCopula.frechetUpper 2 := by simp [ρ]
    have harg : (fun i : Fin 2 ↦ survivalUnit (ρ.map fun y ↦ y i) (x i)) =
        (fun i : Fin 2 ↦ survivalUnit (μ.map fun y ↦ y i) (x i)) := by
      ext i; rw [hmarg i]
    rw [hSμ, hSρ, harg]
    exact (MultivariateCopula.indep 2).le_frechetUpper _
  have hscri_ρμ : scri 2 ρ μ = Real.log (15 / 2 : ℝ) := by
    let gM : ℝ → ℝ → ℝ := fun u v ↦ min u v * (u ^ (1 : ℝ) * v ^ (1 : ℝ))
    have hSρ : survivalSklarCopula ρ = MultivariateCopula.frechetUpper 2 := by simp [ρ]
    have hSμ : survivalSklarCopula μ = MultivariateCopula.indep 2 := by simp [μ]
    have hg_int : Integrable (fun u : Fin 2 → unitInterval ↦ gM (u 0) (u 1)) volume :=
      (Continuous.integrable_of_hasCompactSupport
        ((((continuous_subtype_val.comp (continuous_apply 0)).min
            (continuous_subtype_val.comp (continuous_apply 1))).mul
          (((continuous_subtype_val.comp (continuous_apply 0)).pow 1).mul
            ((continuous_subtype_val.comp (continuous_apply 1)).pow 1))))
        (HasCompactSupport.of_compactSpace _)).congr (ae_of_all _ fun u ↦ by simp [gM])
    rw [scri_eq_of_map_eval_eq 2 hmarg, cubeRenyiInaccuracy_def,
      cubeRenyiIntegral_def, hSρ, hSμ]
    have hcongr : (fun u : Fin 2 → unitInterval ↦
        MultivariateCopula.frechetUpper 2 u *
          MultivariateCopula.indep 2 u ^ ((2 : ℝ) - 1)) =ᵐ[volume]
        (fun u : Fin 2 → unitInterval ↦ gM (u 0) (u 1)) := by
      filter_upwards [ae_mem_Ioo_pi_unitInterval (d := 2)] with u _
      have hM : MultivariateCopula.frechetUpper 2 u = min (u 0 : ℝ) (u 1 : ℝ) := by
        rw [MultivariateCopula.frechetUpper_apply]
        refine le_antisymm ?_ ?_
        · exact le_min (Finset.inf'_le _ (Finset.mem_univ 0))
            (Finset.inf'_le _ (Finset.mem_univ 1))
        · exact (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun i _ ↦ by
            fin_cases i
            · exact min_le_left _ _
            · exact min_le_right _ _
      rw [hM, MultivariateCopula.indep_apply, Fin.prod_univ_two]
      dsimp only [gM]; norm_num
    rw [integral_congr_ae hcongr, integral_cube_two hg_int,
      frechetUpper_bivariate_integral_eq (r := 1) (s := 1) (by norm_num) (by norm_num),
      renyiFactor_def]
    norm_num [← Real.log_inv]
  have hscri_μμ : scri 2 μ μ = Real.log (9 : ℝ) := by
    let gI : ℝ → ℝ → ℝ := fun u v ↦ u ^ 2 * v ^ 2
    have hg_int : Integrable (fun u : Fin 2 → unitInterval ↦ gI (u 0) (u 1)) volume :=
      Continuous.integrable_of_hasCompactSupport
        (((continuous_subtype_val.comp (continuous_apply 0)).pow 2).mul
          ((continuous_subtype_val.comp (continuous_apply 1)).pow 2))
        (HasCompactSupport.of_compactSpace _)
    rw [scri_self_eq_scre, scre_def, cubeRenyiInaccuracy_def, cubeRenyiIntegral_def]
    have hcongr : (fun u : Fin 2 → unitInterval ↦
        survivalSklarCopula μ u * survivalSklarCopula μ u ^ ((2 : ℝ) - 1)) =ᵐ[volume]
        (fun u : Fin 2 → unitInterval ↦ gI (u 0) (u 1)) := by
      filter_upwards [ae_mem_Ioo_pi_unitInterval (d := 2)] with u _
      have hSμ : survivalSklarCopula μ = MultivariateCopula.indep 2 := by simp [μ]
      rw [hSμ, MultivariateCopula.indep_apply, Fin.prod_univ_two]
      dsimp only [gI]; norm_num; ring
    rw [integral_congr_ae hcongr, integral_cube_two hg_int]
    have hsq : ∫ t in (0 : ℝ)..1, t ^ 2 = 1 / 3 := by norm_num
    have hinner (x : ℝ) : ∫ y in (0 : ℝ)..1, gI x y = x ^ 2 * (1 / 3) := by
      simp only [gI, intervalIntegral.integral_const_mul, hsq]
    have houter : ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, gI x y = 1 / 9 := by
      simp_rw [hinner, intervalIntegral.integral_mul_const, hsq]; norm_num
    rw [houter, renyiFactor_def]
    norm_num [← Real.log_inv]
  refine ⟨μ, μ, ρ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hUO, hUO, hmarg, ?_⟩
  rw [hscri_ρμ, hscri_μμ]
  exact Real.log_lt_log (by norm_num) (by norm_num)

/-- Counterexample showing that for `X = Y = (indep 2).measure` and `Z = (frechetUpper 2).measure`
at `γ = 1 / 2`, we have `Y ≤_{UO} Z`, `X ≤_{UO} Z`, and `Z_i =_{st} X_i`, while
`SCRI_{1/2}(X, Y) = 2 log(4/9) < 2 log(2/3) = max(SCRI_{1/2}(X, Z), SCRI_{1/2}(Z, Y))`. -/
theorem prop4_7_D_counterexample :
    ∃ (μ ν ρ : Measure (Fin 2 → ℝ)) (_ : IsProbabilityMeasure μ) (_ : IsProbabilityMeasure ν)
      (_ : IsProbabilityMeasure ρ)
      (_ : ∀ i : Fin 2, NullSingletonClass (μ.map (fun x ↦ x i)))
      (_ : ∀ i : Fin 2, NullSingletonClass (ν.map (fun x ↦ x i)))
      (_ : ∀ i : Fin 2, NullSingletonClass (ρ.map (fun x ↦ x i))),
      UpperOrthantLe ν ρ ∧ UpperOrthantLe μ ρ ∧
      (∀ i : Fin 2, ρ.map (fun x ↦ x i) = μ.map (fun x ↦ x i)) ∧
      scri (1 / 2 : ℝ) μ ν < max (scri (1 / 2 : ℝ) μ ρ) (scri (1 / 2 : ℝ) ρ ν) := by
  let μ := (MultivariateCopula.indep 2).measure
  let ρ := (MultivariateCopula.frechetUpper 2).measure
  have hmarg : ∀ i : Fin 2, ρ.map (fun x ↦ x i) = μ.map (fun x ↦ x i) := fun i ↦ by
    rw [(MultivariateCopula.frechetUpper 2).map_eval_measure i,
      (MultivariateCopula.indep 2).map_eval_measure i]
  have hUO : UpperOrthantLe μ ρ := by
    rw [upperOrthantLe_def]
    intro x
    rw [jointSurvivalPi_eq_survivalSklarCopula, jointSurvivalPi_eq_survivalSklarCopula]
    have hSμ : survivalSklarCopula μ = MultivariateCopula.indep 2 := by simp [μ]
    have hSρ : survivalSklarCopula ρ = MultivariateCopula.frechetUpper 2 := by simp [ρ]
    have harg : (fun i : Fin 2 ↦ survivalUnit (ρ.map fun y ↦ y i) (x i)) =
        (fun i : Fin 2 ↦ survivalUnit (μ.map fun y ↦ y i) (x i)) := by
      ext i; rw [hmarg i]
    rw [hSμ, hSρ, harg]
    exact (MultivariateCopula.indep 2).le_frechetUpper _
  have hscri_ρμ : scri (1 / 2 : ℝ) ρ μ = 2 * Real.log (2 / 3 : ℝ) := by
    let gM : ℝ → ℝ → ℝ := fun u v ↦ min u v * (u ^ (-1 / 2 : ℝ) * v ^ (-1 / 2 : ℝ))
    have hSρ : survivalSklarCopula ρ = MultivariateCopula.frechetUpper 2 := by simp [ρ]
    have hSμ : survivalSklarCopula μ = MultivariateCopula.indep 2 := by simp [μ]
    have hg_int : Integrable (fun u : Fin 2 → unitInterval ↦ gM (u 0) (u 1)) volume := by
      have h0 : Integrable (fun p : unitInterval ↦ (p : ℝ) ^ (-1 / 2 : ℝ)) volume := by
        rw [integrable_unitInterval_iff_integrableOn_Ioc (f := fun t : ℝ ↦ t ^ (-1 / 2 : ℝ)),
          ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
        exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      have hmp := (volume_preserving_finTwoArrow unitInterval).symm
      have hprod : Integrable (fun p : unitInterval × unitInterval ↦
          (p.1 : ℝ) ^ (-1 / 2 : ℝ) * (p.2 : ℝ) ^ (-1 / 2 : ℝ)) volume := h0.mul_prod h0
      have heq : (fun p : unitInterval × unitInterval ↦
          (p.1 : ℝ) ^ (-1 / 2 : ℝ) * (p.2 : ℝ) ^ (-1 / 2 : ℝ)) =
          (fun u : Fin 2 → unitInterval ↦
            (u 0 : ℝ) ^ (-1 / 2 : ℝ) * (u 1 : ℝ) ^ (-1 / 2 : ℝ)) ∘
            ⇑(MeasurableEquiv.finTwoArrow (α := unitInterval)).symm := by
        ext p; simp [MeasurableEquiv.finTwoArrow]
      rw [heq] at hprod
      have hint_rpow : Integrable (fun u : Fin 2 → unitInterval ↦
          (u 0 : ℝ) ^ (-1 / 2 : ℝ) * (u 1 : ℝ) ^ (-1 / 2 : ℝ)) volume :=
        (hmp.integrable_comp_emb
          (MeasurableEquiv.finTwoArrow (α := unitInterval)).symm.measurableEmbedding).mp hprod
      have hmeas : AEStronglyMeasurable (fun u : Fin 2 → unitInterval ↦ gM (u 0) (u 1)) volume :=
        ((continuous_subtype_val.comp (continuous_apply 0)).min
          (continuous_subtype_val.comp (continuous_apply 1))).aestronglyMeasurable.mul
          hint_rpow.aestronglyMeasurable
      refine hint_rpow.mono' hmeas (ae_of_all _ fun u ↦ ?_)
      have hb0 : 0 ≤ min (u 0 : ℝ) (u 1 : ℝ) := le_min (u 0).2.1 (u 1).2.1
      have hb1 : min (u 0 : ℝ) (u 1 : ℝ) ≤ 1 := min_le_of_left_le (u 0).2.2
      have hp : 0 ≤ (u 0 : ℝ) ^ (-1 / 2 : ℝ) * (u 1 : ℝ) ^ (-1 / 2 : ℝ) :=
        mul_nonneg (Real.rpow_nonneg (u 0).2.1 _) (Real.rpow_nonneg (u 1).2.1 _)
      rw [Real.norm_of_nonneg (mul_nonneg hb0 hp)]
      exact mul_le_of_le_one_left hp hb1
    rw [scri_eq_of_map_eval_eq (1 / 2 : ℝ) hmarg, cubeRenyiInaccuracy_def,
      cubeRenyiIntegral_def, hSρ, hSμ]
    have hcongr : (fun u : Fin 2 → unitInterval ↦
        MultivariateCopula.frechetUpper 2 u *
          MultivariateCopula.indep 2 u ^ ((1 / 2 : ℝ) - 1)) =ᵐ[volume]
        (fun u : Fin 2 → unitInterval ↦ gM (u 0) (u 1)) := by
      filter_upwards [ae_mem_Ioo_pi_unitInterval (d := 2)] with u hu
      have hM : MultivariateCopula.frechetUpper 2 u = min (u 0 : ℝ) (u 1 : ℝ) := by
        rw [MultivariateCopula.frechetUpper_apply]
        refine le_antisymm ?_ ?_
        · exact le_min (Finset.inf'_le _ (Finset.mem_univ 0))
            (Finset.inf'_le _ (Finset.mem_univ 1))
        · exact (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun i _ ↦ by
            fin_cases i
            · exact min_le_left _ _
            · exact min_le_right _ _
      rw [hM, MultivariateCopula.indep_apply, Fin.prod_univ_two,
        Real.mul_rpow (hu 0).1.le (hu 1).1.le]
      dsimp only [gM]; norm_num
    rw [integral_congr_ae hcongr, integral_cube_two hg_int,
      frechetUpper_bivariate_integral_eq (r := -1 / 2) (s := -1 / 2) (by norm_num) (by norm_num),
      renyiFactor_def]
    norm_num
  refine ⟨μ, μ, ρ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hUO, hUO, hmarg, ?_⟩
  rw [scri_half_indep_indep, hscri_ρμ]
  refine lt_of_lt_of_le ?_ (le_max_right _ _)
  have hlog : Real.log (4 / 9 : ℝ) < Real.log (2 / 3 : ℝ) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  linarith

end Papers.arxiv_2502_17215
