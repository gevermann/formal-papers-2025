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

public import Papers.arxiv_2502_17215.Cumulative

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Constructions.UnitInterval

/-!
# Comparison Theorems for Multivariate Cumulative Copula Rényi Inaccuracy (Propositions 3.2–3.6)

This module formalizes Propositions 3.2–3.6 of Saha and Kayal, *Multivariate Rényi inaccuracy
measures based on copulas: properties and application* (arXiv:2502.17215v1):

1. **Proposition 3.2 (`prop3_2_partA`, `prop3_2_partB`)**: comparison under PRHR marginals on the
   first argument (`H_i = F_i^{α_i}`, `C_Z = C_X`).
2. **Proposition 3.3 (`prop3_3_of_one_lt`, `prop3_3_repaired_of_lt_one`,
   `prop3_3_counterexample`)**: comparison under PRHR marginals on the second argument
   (`G_i = F_i^{α_i}`, `H_i = F_i^{β_i}`, `α_i ≤ β_i`), witnessing the reversed inequality in
   the compiled source for `0 < γ < 1` and proving the sharp repair
   `CCRI_γ(X, Y) ≤ CCRI_γ(X, Z)`.
3. **Proposition 3.4 (`prop3_4_of_one_lt`, `prop3_4_repaired_of_lt_one`,
   `prop3_4_counterexample`)**: comparison under lower-orthant order `X ≤_{LO} Y` in the second
   argument, witnessing the reversed inequality in the compiled source for `0 < γ < 1` and proving
   the sharp repair `CCRI_γ(Z, X) ≤ CCRI_γ(Z, Y)`.
4. **Proposition 3.5 (`prop3_5`)**: comparison under `X ≤_{LO} Y` with identical marginals
   `X_i =_{st} Y_i` in the first argument.
5. **Proposition 3.6 (`prop3_6_A`, `prop3_6_B`, `prop3_6_C_repaired`, `prop3_6_C_counterexample`,
   `prop3_6_D_repaired`, `prop3_6_D_i_counterexample`, `prop3_6_D_counterexample`)**:
   three-vector lower-orthant order bounds, witnessing and repairing the source discrepancies in
   `(C)(ii)`, `(D)(i)`, and `(D)(ii)`.

## Main declarations

* `Papers.«arxiv-2502.17215».prop3_2_partA`, `Papers.«arxiv-2502.17215».prop3_2_partB`.
* `Papers.«arxiv-2502.17215».prop3_3_of_one_lt`,
  `Papers.«arxiv-2502.17215».prop3_3_repaired_of_lt_one`,
  `Papers.«arxiv-2502.17215».prop3_3_counterexample`.
* `Papers.«arxiv-2502.17215».prop3_4_of_one_lt`,
  `Papers.«arxiv-2502.17215».prop3_4_repaired_of_lt_one`,
  `Papers.«arxiv-2502.17215».prop3_4_counterexample`.
* `Papers.«arxiv-2502.17215».prop3_5`.
* `Papers.«arxiv-2502.17215».prop3_6_A`, `Papers.«arxiv-2502.17215».prop3_6_B`,
  `Papers.«arxiv-2502.17215».prop3_6_C_repaired`,
  `Papers.«arxiv-2502.17215».prop3_6_C_counterexample`,
  `Papers.«arxiv-2502.17215».prop3_6_D_repaired`,
  `Papers.«arxiv-2502.17215».prop3_6_D_i_counterexample`,
  `Papers.«arxiv-2502.17215».prop3_6_D_counterexample`.

## Source correspondence

* Proposition 3.2 (`eq3.8`, `eq3.9`): `prop3_2_partA`, `prop3_2_partB`.
* Proposition 3.3: `prop3_3_of_one_lt`, `prop3_3_repaired_of_lt_one`, `prop3_3_counterexample`.
* Proposition 3.4: `prop3_4_of_one_lt`, `prop3_4_repaired_of_lt_one`, `prop3_4_counterexample`.
* Proposition 3.5: `prop3_5`.
* Proposition 3.6: `prop3_6_A`, `prop3_6_B`, `prop3_6_C_repaired`, `prop3_6_C_counterexample`,
  `prop3_6_D_repaired`, `prop3_6_D_i_counterexample`, `prop3_6_D_counterexample`.

## Formalization notes

* **Proposition 3.3(B)**: for `0 < γ < 1` and `α_i ≤ β_i`, the source claims
  `CCRI_γ(X, Y) ≥ CCRI_γ(X, Z)`, whereas `γ - 1 < 0` flips the kernel inequality while `ψ(γ) > 0`
  preserves it, giving `CCRI_γ(X, Y) ≤ CCRI_γ(X, Z)` (`prop3_3_counterexample`,
  `prop3_3_repaired_of_lt_one`).
* **Proposition 3.4(B)**: for `0 < γ < 1` and `X ≤_{LO} Y`, the source claims
  `CCRI_γ(Z, X) ≥ CCRI_γ(Z, Y)`, whereas the true inequality is `CCRI_γ(Z, X) ≤ CCRI_γ(Z, Y)`
  (`prop3_4_counterexample`, `prop3_4_repaired_of_lt_one`).
* **Proposition 3.6(C)(ii), (D)(i), and (D)(ii)**: `(C)(ii)` prints
  `CCRI(X, Z) ≥ max{CCRI(X, Z), CCRI(Z, Y)}` instead of
  `CCRI(X, Y) ≥ max{CCRI(X, Z), CCRI(Z, Y)}`; `(D)(i)` and `(D)(ii)` swap the `γ > 1` and
  `0 < γ < 1` conclusions (`prop3_6_C_counterexample`, `prop3_6_C_repaired`,
  `prop3_6_D_i_counterexample`, `prop3_6_D_counterexample`, `prop3_6_D_repaired`).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval

namespace Papers.arxiv_2502_17215

private lemma multivariateSklarCopula_nonneg' {d : ℕ} (μ : Measure (Fin d → ℝ))
    [IsProbabilityMeasure μ] [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    (u : Fin d → unitInterval) : 0 ≤ multivariateSklarCopula μ u := by
  rw [multivariateSklarCopula_apply]; exact measureReal_nonneg

/-! ### 1. Proposition 3.2: Source PRHR Comparison -/

private lemma prop3_2_setup {d : ℕ} {γ : ℝ} {α : Fin d → ℝ} (hα : ∀ i, 0 < α i)
    (μ ν ρ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ν.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ρ.map (fun x ↦ x i))]
    (hCeq : multivariateSklarCopula μ = multivariateSklarCopula ρ)
    (hprhr : ∀ (i : Fin d) (t : ℝ),
      cdf (ρ.map fun y ↦ y i) t = cdf (μ.map fun y ↦ y i) t ^ α i)
    (hintZ : Integrable (fun u : Fin d → unitInterval ↦
      multivariateSklarCopula ρ u *
        multivariateSklarCopula ν (fun i ↦ cdfUnit (ν.map fun y ↦ y i)
          ((ρ.map fun y ↦ y i).quantile (u i))) ^ (γ - 1)) volume)
    (hposZ : 0 < cubeRenyiIntegral γ (multivariateSklarCopula ρ)
      (fun u ↦ multivariateSklarCopula ν (fun i ↦ cdfUnit (ν.map fun y ↦ y i)
        ((ρ.map fun y ↦ y i).quantile (u i))))) :
    let K : (Fin d → unitInterval) → ℝ := fun u ↦ multivariateSklarCopula ν
      (fun i ↦ cdfUnit (ν.map fun y ↦ y i) ((μ.map fun y ↦ y i).quantile (u i)))
    let L : (Fin d → unitInterval) → ℝ := fun p ↦ (∏ i : Fin d, (p i : ℝ) ^ (α i - 1)) *
      multivariateSklarCopula μ (fun i ↦ rpowUnit (α i) (p i))
    let prodα : ℝ := ∏ i : Fin d, α i
    0 < prodα ∧ Real.log prodα = ∑ i : Fin d, Real.log (α i) ∧
      ccri γ ρ ν = cubeRenyiInaccuracy γ (fun p ↦ prodα * L p) K ∧
      Integrable (fun p : Fin d → unitInterval ↦ L p * K p ^ (γ - 1)) volume ∧
      0 < cubeRenyiIntegral γ L K := by
  intro K L prodα
  have hprodα_pos : 0 < prodα := Finset.prod_pos fun i _ ↦ hα i
  have hlog_sum : Real.log prodα = ∑ i : Fin d, Real.log (α i) :=
    Real.log_prod fun i _ ↦ (hα i).ne'
  have hΦ_meas : AEStronglyMeasurable (fun u : Fin d → unitInterval ↦
      multivariateSklarCopula ρ u * multivariateSklarCopula ν (fun i ↦ cdfUnit (ν.map fun y ↦ y i)
        ((ρ.map fun y ↦ y i).quantile (u i))) ^ (γ - 1)) volume := hintZ.aestronglyMeasurable
  have hcongr_ae : (fun p : Fin d → unitInterval ↦
      (∏ i : Fin d, α i * (p i : ℝ) ^ (α i - 1)) *
        (multivariateSklarCopula ρ (fun i ↦ rpowUnit (α i) (p i)) *
          multivariateSklarCopula ν (fun i ↦ cdfUnit (ν.map fun y ↦ y i)
            ((ρ.map fun y ↦ y i).quantile (rpowUnit (α i) (p i)))) ^ (γ - 1))) =ᵐ[volume]
      (fun p : Fin d → unitInterval ↦ (prodα * L p) * K p ^ (γ - 1)) := by
    filter_upwards [ae_mem_Ioo_pi_unitInterval (d := d)] with p hp
    have hq_eq (i : Fin d) :
        (ρ.map fun y ↦ y i).quantile (rpowUnit (α i) (p i)) =
          (μ.map fun y ↦ y i).quantile (p i) := by
      rw [coe_rpowUnit_of_nonneg (hα i).le]
      exact (quantile_of_cdf_eq_rpow (hα i) (Real.rpow_pos_of_pos (hp i).1 _) (hprhr i)).trans
        (by rw [Real.rpow_rpow_inv (hp i).1.le (hα i).ne'])
    have hK_arg : (fun i : Fin d ↦ cdfUnit (ν.map fun y ↦ y i)
        ((ρ.map fun y ↦ y i).quantile (rpowUnit (α i) (p i)))) =
        (fun i : Fin d ↦ cdfUnit (ν.map fun y ↦ y i)
          ((μ.map fun y ↦ y i).quantile (p i))) := funext fun i ↦ by rw [hq_eq i]
    rw [← hCeq, hK_arg, Finset.prod_mul_distrib]
    dsimp only [L, K, prodα]; ring
  have hZ_eq : ccri γ ρ ν = cubeRenyiInaccuracy γ (fun p ↦ prodα * L p) K := by
    rw [ccri_def, cubeRenyiInaccuracy_def, cubeRenyiInaccuracy_def, cubeRenyiIntegral_def,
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

/-- Lower bound on `CCRI_γ(Z, Y)` when `C_X = C_Z` and `H_i = F_i^{α_i}`,
for `(γ > 1, α_i ≥ 1)` or `(γ < 1, α_i ≤ 1)`:
`CCRI_γ(X, Y) + ψ(γ) ∑_i log α_i ≤ CCRI_γ(Z, Y)`. -/
theorem prop3_2_partA {d : ℕ} {γ : ℝ} {α : Fin d → ℝ} (hα : ∀ i, 0 < α i)
    (hcase : (1 < γ ∧ ∀ i, 1 ≤ α i) ∨ (γ < 1 ∧ ∀ i, α i ≤ 1))
    (μ ν ρ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ν.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ρ.map (fun x ↦ x i))]
    (hCeq : multivariateSklarCopula μ = multivariateSklarCopula ρ)
    (hprhr : ∀ (i : Fin d) (t : ℝ),
      cdf (ρ.map fun y ↦ y i) t = cdf (μ.map fun y ↦ y i) t ^ α i)
    (hintX : γ < 1 → Integrable (fun u : Fin d → unitInterval ↦
      multivariateSklarCopula μ u *
        multivariateSklarCopula ν (fun i ↦ cdfUnit (ν.map fun y ↦ y i)
          ((μ.map fun y ↦ y i).quantile (u i))) ^ (γ - 1)) volume)
    (hintZ : γ < 1 → Integrable (fun u : Fin d → unitInterval ↦
      multivariateSklarCopula ρ u *
        multivariateSklarCopula ν (fun i ↦ cdfUnit (ν.map fun y ↦ y i)
          ((ρ.map fun y ↦ y i).quantile (u i))) ^ (γ - 1)) volume)
    (hposX : 0 < cubeRenyiIntegral γ (multivariateSklarCopula μ)
      (fun u ↦ multivariateSklarCopula ν (fun i ↦ cdfUnit (ν.map fun y ↦ y i)
        ((μ.map fun y ↦ y i).quantile (u i)))))
    (hposZ : 0 < cubeRenyiIntegral γ (multivariateSklarCopula ρ)
      (fun u ↦ multivariateSklarCopula ν (fun i ↦ cdfUnit (ν.map fun y ↦ y i)
        ((ρ.map fun y ↦ y i).quantile (u i))))) :
    ccri γ μ ν + renyiFactor γ * ∑ i : Fin d, Real.log (α i) ≤ ccri γ ρ ν := by
  have hintX' : Integrable (fun u : Fin d → unitInterval ↦
      multivariateSklarCopula μ u *
        multivariateSklarCopula ν (fun i ↦ cdfUnit (ν.map fun y ↦ y i)
          ((μ.map fun y ↦ y i).quantile (u i))) ^ (γ - 1)) volume :=
    hcase.elim (fun h ↦ integrable_ccri_of_one_lt h.1 μ ν) (fun h ↦ hintX h.1)
  have hintZ' : Integrable (fun u : Fin d → unitInterval ↦
      multivariateSklarCopula ρ u *
        multivariateSklarCopula ν (fun i ↦ cdfUnit (ν.map fun y ↦ y i)
          ((ρ.map fun y ↦ y i).quantile (u i))) ^ (γ - 1)) volume :=
    hcase.elim (fun h ↦ integrable_ccri_of_one_lt h.1 ρ ν) (fun h ↦ hintZ h.1)
  obtain ⟨hprodα_pos, hlog_sum, hZ_eq, hint_L, hpos_L⟩ :=
    prop3_2_setup hα μ ν ρ hCeq hprhr hintZ' hposZ
  rw [hZ_eq, ← hlog_sum, ccri_def]
  rcases hcase with ⟨hγ, hα1⟩ | ⟨hγ, hα1⟩
  · have hle : ∀ᵐ p : Fin d → unitInterval ∂volume,
        (∏ i : Fin d, (p i : ℝ) ^ (α i - 1)) *
          multivariateSklarCopula μ (fun i ↦ rpowUnit (α i) (p i)) ≤
        multivariateSklarCopula μ p := by
      filter_upwards [ae_mem_Ioo_pi_unitInterval (d := d)] with p hp
      have hprod_le : (∏ i : Fin d, (p i : ℝ) ^ (α i - 1)) ≤ 1 :=
        Finset.prod_le_one₀ (fun i _ ↦ Real.rpow_nonneg (hp i).1.le _) fun i _ ↦
          Real.rpow_le_one (hp i).1.le (p i).2.2 (sub_nonneg.mpr (hα1 i))
      have hC_le : multivariateSklarCopula μ (fun i ↦ rpowUnit (α i) (p i)) ≤
          multivariateSklarCopula μ p :=
        (multivariateSklarCopula μ).mono fun i ↦ rpowUnit_le_self (hα1 i) (p i)
      exact (mul_le_of_le_one_left (multivariateSklarCopula_nonneg' μ _) hprod_le).trans hC_le
    exact cubeRenyiInaccuracy_add_log_le_of_one_lt hγ hprodα_pos hint_L hintX' hpos_L
      (ae_of_all _ fun _ ↦ multivariateSklarCopula_nonneg' ν _) hle
  · have hle : ∀ᵐ p : Fin d → unitInterval ∂volume,
        multivariateSklarCopula μ p ≤ (∏ i : Fin d, (p i : ℝ) ^ (α i - 1)) *
          multivariateSklarCopula μ (fun i ↦ rpowUnit (α i) (p i)) := by
      filter_upwards [ae_mem_Ioo_pi_unitInterval (d := d)] with p hp
      have hprod_ge : 1 ≤ ∏ i : Fin d, (p i : ℝ) ^ (α i - 1) :=
        Finset.one_le_prod₀ fun i _ ↦
          Real.one_le_rpow_of_pos_of_le_one_of_nonpos (hp i).1 (p i).2.2 (sub_nonpos.mpr (hα1 i))
      have hC_ge : multivariateSklarCopula μ p ≤
          multivariateSklarCopula μ (fun i ↦ rpowUnit (α i) (p i)) :=
        (multivariateSklarCopula μ).mono fun i ↦ self_le_rpowUnit (hα i).le (hα1 i) (p i)
      exact hC_ge.trans (le_mul_of_one_le_left (multivariateSklarCopula_nonneg' μ _) hprod_ge)
    exact cubeRenyiInaccuracy_add_log_le_of_lt_one hγ hprodα_pos hintX' hint_L hposX
      (ae_of_all _ fun _ ↦ multivariateSklarCopula_nonneg' ν _) hle

/-- Upper bound on `CCRI_γ(Z, Y)` when `C_X = C_Z` and `H_i = F_i^{α_i}`,
for `(γ > 1, α_i ≤ 1)` or `(γ < 1, α_i ≥ 1)`:
`CCRI_γ(Z, Y) ≤ CCRI_γ(X, Y) + ψ(γ) ∑_i log α_i`. -/
theorem prop3_2_partB {d : ℕ} {γ : ℝ} {α : Fin d → ℝ} (hα : ∀ i, 0 < α i)
    (hcase : (1 < γ ∧ ∀ i, α i ≤ 1) ∨ (γ < 1 ∧ ∀ i, 1 ≤ α i))
    (μ ν ρ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ν.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ρ.map (fun x ↦ x i))]
    (hCeq : multivariateSklarCopula μ = multivariateSklarCopula ρ)
    (hprhr : ∀ (i : Fin d) (t : ℝ),
      cdf (ρ.map fun y ↦ y i) t = cdf (μ.map fun y ↦ y i) t ^ α i)
    (hintX : γ < 1 → Integrable (fun u : Fin d → unitInterval ↦
      multivariateSklarCopula μ u *
        multivariateSklarCopula ν (fun i ↦ cdfUnit (ν.map fun y ↦ y i)
          ((μ.map fun y ↦ y i).quantile (u i))) ^ (γ - 1)) volume)
    (hintZ : γ < 1 → Integrable (fun u : Fin d → unitInterval ↦
      multivariateSklarCopula ρ u *
        multivariateSklarCopula ν (fun i ↦ cdfUnit (ν.map fun y ↦ y i)
          ((ρ.map fun y ↦ y i).quantile (u i))) ^ (γ - 1)) volume)
    (hposX : 0 < cubeRenyiIntegral γ (multivariateSklarCopula μ)
      (fun u ↦ multivariateSklarCopula ν (fun i ↦ cdfUnit (ν.map fun y ↦ y i)
        ((μ.map fun y ↦ y i).quantile (u i)))))
    (hposZ : 0 < cubeRenyiIntegral γ (multivariateSklarCopula ρ)
      (fun u ↦ multivariateSklarCopula ν (fun i ↦ cdfUnit (ν.map fun y ↦ y i)
        ((ρ.map fun y ↦ y i).quantile (u i))))) :
    ccri γ ρ ν ≤ ccri γ μ ν + renyiFactor γ * ∑ i : Fin d, Real.log (α i) := by
  have hintX' : Integrable (fun u : Fin d → unitInterval ↦
      multivariateSklarCopula μ u *
        multivariateSklarCopula ν (fun i ↦ cdfUnit (ν.map fun y ↦ y i)
          ((μ.map fun y ↦ y i).quantile (u i))) ^ (γ - 1)) volume :=
    hcase.elim (fun h ↦ integrable_ccri_of_one_lt h.1 μ ν) (fun h ↦ hintX h.1)
  have hintZ' : Integrable (fun u : Fin d → unitInterval ↦
      multivariateSklarCopula ρ u *
        multivariateSklarCopula ν (fun i ↦ cdfUnit (ν.map fun y ↦ y i)
          ((ρ.map fun y ↦ y i).quantile (u i))) ^ (γ - 1)) volume :=
    hcase.elim (fun h ↦ integrable_ccri_of_one_lt h.1 ρ ν) (fun h ↦ hintZ h.1)
  obtain ⟨hprodα_pos, hlog_sum, hZ_eq, hint_L, hpos_L⟩ :=
    prop3_2_setup hα μ ν ρ hCeq hprhr hintZ' hposZ
  rw [hZ_eq, ← hlog_sum, ccri_def]
  rcases hcase with ⟨hγ, hα1⟩ | ⟨hγ, hα1⟩
  · have hle : ∀ᵐ p : Fin d → unitInterval ∂volume,
        multivariateSklarCopula μ p ≤ (∏ i : Fin d, (p i : ℝ) ^ (α i - 1)) *
          multivariateSklarCopula μ (fun i ↦ rpowUnit (α i) (p i)) := by
      filter_upwards [ae_mem_Ioo_pi_unitInterval (d := d)] with p hp
      have hprod_ge : 1 ≤ ∏ i : Fin d, (p i : ℝ) ^ (α i - 1) :=
        Finset.one_le_prod₀ fun i _ ↦
          Real.one_le_rpow_of_pos_of_le_one_of_nonpos (hp i).1 (p i).2.2 (sub_nonpos.mpr (hα1 i))
      have hC_ge : multivariateSklarCopula μ p ≤
          multivariateSklarCopula μ (fun i ↦ rpowUnit (α i) (p i)) :=
        (multivariateSklarCopula μ).mono fun i ↦ self_le_rpowUnit (hα i).le (hα1 i) (p i)
      exact hC_ge.trans (le_mul_of_one_le_left (multivariateSklarCopula_nonneg' μ _) hprod_ge)
    exact cubeRenyiInaccuracy_le_add_log_of_one_lt hγ hprodα_pos hintX' hint_L hposX
      (ae_of_all _ fun _ ↦ multivariateSklarCopula_nonneg' ν _) hle
  · have hle : ∀ᵐ p : Fin d → unitInterval ∂volume,
        (∏ i : Fin d, (p i : ℝ) ^ (α i - 1)) *
          multivariateSklarCopula μ (fun i ↦ rpowUnit (α i) (p i)) ≤
        multivariateSklarCopula μ p := by
      filter_upwards [ae_mem_Ioo_pi_unitInterval (d := d)] with p hp
      have hprod_le : (∏ i : Fin d, (p i : ℝ) ^ (α i - 1)) ≤ 1 :=
        Finset.prod_le_one₀ (fun i _ ↦ Real.rpow_nonneg (hp i).1.le _) fun i _ ↦
          Real.rpow_le_one (hp i).1.le (p i).2.2 (sub_nonneg.mpr (hα1 i))
      have hC_le : multivariateSklarCopula μ (fun i ↦ rpowUnit (α i) (p i)) ≤
          multivariateSklarCopula μ p :=
        (multivariateSklarCopula μ).mono fun i ↦ rpowUnit_le_self (hα1 i) (p i)
      exact (mul_le_of_le_one_left (multivariateSklarCopula_nonneg' μ _) hprod_le).trans hC_le
    exact cubeRenyiInaccuracy_le_add_log_of_lt_one hγ hprodα_pos hint_L hintX' hpos_L
      (ae_of_all _ fun _ ↦ multivariateSklarCopula_nonneg' ν _) hle

/-! ### 2. Propositions 3.3 and 3.4 (Plus Counterexamples and Sharp Repairs for `0 < γ < 1`) -/

private lemma prop3_3_pointwise {d : ℕ} {α β : Fin d → ℝ} (hαβ : ∀ i, α i ≤ β i)
    (μ ν ρ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ν.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ρ.map (fun x ↦ x i))]
    (hCeq : multivariateSklarCopula ρ = multivariateSklarCopula ν)
    (hG : ∀ (i : Fin d) (t : ℝ), cdf (ν.map fun y ↦ y i) t = cdf (μ.map fun y ↦ y i) t ^ α i)
    (hH : ∀ (i : Fin d) (t : ℝ), cdf (ρ.map fun y ↦ y i) t = cdf (μ.map fun y ↦ y i) t ^ β i) :
    ∀ᵐ u : Fin d → unitInterval ∂volume,
      multivariateSklarCopula ρ (fun i ↦ cdfUnit (ρ.map fun y ↦ y i)
        ((μ.map fun y ↦ y i).quantile (u i))) ≤
      multivariateSklarCopula ν (fun i ↦ cdfUnit (ν.map fun y ↦ y i)
        ((μ.map fun y ↦ y i).quantile (u i))) := by
  filter_upwards [ae_mem_Ioo_pi_unitInterval (d := d)] with u hu
  rw [hCeq]
  refine (multivariateSklarCopula ν).mono fun i ↦ ?_
  rw [← Subtype.coe_le_coe, coe_cdfUnit, coe_cdfUnit, hH, hG]
  have _ : IsProbabilityMeasure (μ.map (fun y : Fin d → ℝ ↦ y i)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).mpr inferInstance
  rw [Measure.cdf_quantile_of_noAtoms _ (hu i).1 (hu i).2]
  exact Real.rpow_le_rpow_of_exponent_ge (hu i).1 (u i).2.2 (hαβ i)

/-- Monotonicity of `CCRI_γ(X, ·)` under PRHR marginals `G_i = F_i^{α_i}`, `H_i = F_i^{β_i}`
with `α_i ≤ β_i` and `C_Z = C_Y` when `γ > 1`: `CCRI_γ(X, Y) ≤ CCRI_γ(X, Z)`. -/
theorem prop3_3_of_one_lt {d : ℕ} {γ : ℝ} (hγ : 1 < γ) {α β : Fin d → ℝ}
    (hαβ : ∀ i, α i ≤ β i)
    (μ ν ρ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ν.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ρ.map (fun x ↦ x i))]
    (hCeq : multivariateSklarCopula ρ = multivariateSklarCopula ν)
    (hG : ∀ (i : Fin d) (t : ℝ), cdf (ν.map fun y ↦ y i) t = cdf (μ.map fun y ↦ y i) t ^ α i)
    (hH : ∀ (i : Fin d) (t : ℝ), cdf (ρ.map fun y ↦ y i) t = cdf (μ.map fun y ↦ y i) t ^ β i) :
    ccri γ μ ν ≤ ccri γ μ ρ := by
  have hintY := integrable_ccri_of_one_lt hγ μ ν
  have hintZ := integrable_ccri_of_one_lt hγ μ ρ
  have hposZ := cubeRenyiIntegral_ccri_pos_of_cdf_rpow γ μ ρ hH hintZ
  rw [ccri_def, ccri_def]
  exact cubeRenyiInaccuracy_le_of_right_le_of_one_lt hγ hintZ hintY hposZ
    (ae_of_all _ fun _ ↦ multivariateSklarCopula_nonneg' μ _)
    (ae_of_all _ fun _ ↦ multivariateSklarCopula_nonneg' ρ _)
    (prop3_3_pointwise hαβ μ ν ρ hCeq hG hH)

/-- Monotonicity of `CCRI_γ(X, ·)` under PRHR marginals `G_i = F_i^{α_i}`, `H_i = F_i^{β_i}`
with `α_i ≤ β_i` and `C_Z = C_Y` when `γ < 1`: `CCRI_γ(X, Y) ≤ CCRI_γ(X, Z)`. -/
theorem prop3_3_repaired_of_lt_one {d : ℕ} {γ : ℝ} (hγ : γ < 1) {α β : Fin d → ℝ}
    (hαβ : ∀ i, α i ≤ β i)
    (μ ν ρ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ν.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ρ.map (fun x ↦ x i))]
    (hCeq : multivariateSklarCopula ρ = multivariateSklarCopula ν)
    (hG : ∀ (i : Fin d) (t : ℝ), cdf (ν.map fun y ↦ y i) t = cdf (μ.map fun y ↦ y i) t ^ α i)
    (hH : ∀ (i : Fin d) (t : ℝ), cdf (ρ.map fun y ↦ y i) t = cdf (μ.map fun y ↦ y i) t ^ β i)
    (hintY : Integrable (fun u : Fin d → unitInterval ↦
      multivariateSklarCopula μ u *
        multivariateSklarCopula ν (fun i ↦ cdfUnit (ν.map fun y ↦ y i)
          ((μ.map fun y ↦ y i).quantile (u i))) ^ (γ - 1)) volume)
    (hintZ : Integrable (fun u : Fin d → unitInterval ↦
      multivariateSklarCopula μ u *
        multivariateSklarCopula ρ (fun i ↦ cdfUnit (ρ.map fun y ↦ y i)
          ((μ.map fun y ↦ y i).quantile (u i))) ^ (γ - 1)) volume)
    (hposZ_ae : ∀ᵐ u : Fin d → unitInterval ∂volume,
      0 < multivariateSklarCopula ρ (fun i ↦ cdfUnit (ρ.map fun y ↦ y i)
        ((μ.map fun y ↦ y i).quantile (u i)))) :
    ccri γ μ ν ≤ ccri γ μ ρ := by
  have hposY := cubeRenyiIntegral_ccri_pos_of_cdf_rpow γ μ ν hG hintY
  rw [ccri_def, ccri_def]
  exact cubeRenyiInaccuracy_le_of_right_le_of_lt_one hγ hintZ hintY hposY
    (ae_of_all _ fun _ ↦ multivariateSklarCopula_nonneg' μ _)
    hposZ_ae (prop3_3_pointwise hαβ μ ν ρ hCeq hG hH)

private lemma lowerOrthant_right_kernel_le {d : ℕ} (μ ν ρ : Measure (Fin d → ℝ))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ν.map (fun x ↦ x i))]
    (hXY : LowerOrthantLe μ ν) :
    ∀ u : Fin d → unitInterval,
      multivariateSklarCopula ν (fun i ↦ cdfUnit (ν.map fun y ↦ y i)
        ((ρ.map fun y ↦ y i).quantile (u i))) ≤
      multivariateSklarCopula μ (fun i ↦ cdfUnit (μ.map fun y ↦ y i)
        ((ρ.map fun y ↦ y i).quantile (u i))) := by
  intro u
  let x : Fin d → ℝ := fun i ↦ (ρ.map fun y ↦ y i).quantile (u i)
  rw [← measureReal_Iic_eq_multivariateSklarCopula ν x,
    ← measureReal_Iic_eq_multivariateSklarCopula μ x]
  rw [lowerOrthantLe_def] at hXY
  have hx := hXY x
  rw [jointCdfPi_def, jointCdfPi_def] at hx
  exact hx

/-- Second-argument lower-orthant monotonicity for `γ > 1`: if `X ≤_{LO} Y`, then
`CCRI_γ(Z, X) ≤ CCRI_γ(Z, Y)`. -/
theorem prop3_4_of_one_lt {d : ℕ} {γ : ℝ} (hγ : 1 < γ)
    (μ ν ρ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ν.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ρ.map (fun x ↦ x i))]
    (hXY : LowerOrthantLe μ ν)
    (hposY : 0 < cubeRenyiIntegral γ (multivariateSklarCopula ρ)
      (fun u ↦ multivariateSklarCopula ν (fun i ↦ cdfUnit (ν.map fun y ↦ y i)
        ((ρ.map fun y ↦ y i).quantile (u i))))) :
    ccri γ ρ μ ≤ ccri γ ρ ν := by
  have hintX := integrable_ccri_of_one_lt hγ ρ μ
  have hintY := integrable_ccri_of_one_lt hγ ρ ν
  rw [ccri_def, ccri_def]
  exact cubeRenyiInaccuracy_le_of_right_le_of_one_lt hγ hintY hintX hposY
    (ae_of_all _ fun _ ↦ multivariateSklarCopula_nonneg' ρ _)
    (ae_of_all _ fun _ ↦ multivariateSklarCopula_nonneg' ν _)
    (ae_of_all _ (lowerOrthant_right_kernel_le μ ν ρ hXY))

/-- Second-argument lower-orthant monotonicity for `γ < 1`: if `X ≤_{LO} Y`, then
`CCRI_γ(Z, X) ≤ CCRI_γ(Z, Y)`. -/
theorem prop3_4_repaired_of_lt_one {d : ℕ} {γ : ℝ} (hγ : γ < 1)
    (μ ν ρ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ν.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ρ.map (fun x ↦ x i))]
    (hXY : LowerOrthantLe μ ν)
    (hintX : Integrable (fun u : Fin d → unitInterval ↦
      multivariateSklarCopula ρ u *
        multivariateSklarCopula μ (fun i ↦ cdfUnit (μ.map fun y ↦ y i)
          ((ρ.map fun y ↦ y i).quantile (u i))) ^ (γ - 1)) volume)
    (hintY : Integrable (fun u : Fin d → unitInterval ↦
      multivariateSklarCopula ρ u *
        multivariateSklarCopula ν (fun i ↦ cdfUnit (ν.map fun y ↦ y i)
          ((ρ.map fun y ↦ y i).quantile (u i))) ^ (γ - 1)) volume)
    (hposX : 0 < cubeRenyiIntegral γ (multivariateSklarCopula ρ)
      (fun u ↦ multivariateSklarCopula μ (fun i ↦ cdfUnit (μ.map fun y ↦ y i)
        ((ρ.map fun y ↦ y i).quantile (u i)))))
    (hposY_ae : ∀ᵐ u : Fin d → unitInterval ∂volume,
      0 < multivariateSklarCopula ν (fun i ↦ cdfUnit (ν.map fun y ↦ y i)
        ((ρ.map fun y ↦ y i).quantile (u i)))) :
    ccri γ ρ μ ≤ ccri γ ρ ν := by
  rw [ccri_def, ccri_def]
  exact cubeRenyiInaccuracy_le_of_right_le_of_lt_one hγ hintY hintX hposX
    (ae_of_all _ fun _ ↦ multivariateSklarCopula_nonneg' ρ _)
    hposY_ae (ae_of_all _ (lowerOrthant_right_kernel_le μ ν ρ hXY))

/-! ### 3. Proposition 3.5 and Proposition 3.6 -/

/-- First-argument lower-orthant comparison under identical univariate marginals: if `X ≤_{LO} Y`
and `X_i =_{st} Y_i` for all `i`, then `CCRI_γ(X, Z) ≤ CCRI_γ(Y, Z)` for `γ > 1` and
`CCRI_γ(Y, Z) ≤ CCRI_γ(X, Z)` for `γ < 1`. -/
theorem prop3_5 {d : ℕ} {γ : ℝ}
    (μ ν ρ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ν.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ρ.map (fun x ↦ x i))]
    (hXY : LowerOrthantLe μ ν) (hmarg : ∀ i : Fin d, μ.map (fun x ↦ x i) = ν.map (fun x ↦ x i))
    (hintX : γ < 1 → Integrable (fun u : Fin d → unitInterval ↦
      multivariateSklarCopula μ u *
        multivariateSklarCopula ρ (fun i ↦ cdfUnit (ρ.map fun y ↦ y i)
          ((μ.map fun y ↦ y i).quantile (u i))) ^ (γ - 1)) volume)
    (hintY : γ < 1 → Integrable (fun u : Fin d → unitInterval ↦
      multivariateSklarCopula ν u *
        multivariateSklarCopula ρ (fun i ↦ cdfUnit (ρ.map fun y ↦ y i)
          ((ν.map fun y ↦ y i).quantile (u i))) ^ (γ - 1)) volume)
    (hposY : 0 < cubeRenyiIntegral γ (multivariateSklarCopula ν)
      (fun u ↦ multivariateSklarCopula ρ (fun i ↦ cdfUnit (ρ.map fun y ↦ y i)
        ((ν.map fun y ↦ y i).quantile (u i))))) :
    (1 < γ → ccri γ μ ρ ≤ ccri γ ν ρ) ∧ (γ < 1 → ccri γ ν ρ ≤ ccri γ μ ρ) := by
  have hC_le : ∀ u : Fin d → unitInterval,
      multivariateSklarCopula ν u ≤ multivariateSklarCopula μ u :=
    hXY.sklarCopula_le_of_map_eval_eq hmarg
  have hK_eq (u : Fin d → unitInterval) : multivariateSklarCopula ρ
      (fun i ↦ cdfUnit (ρ.map fun y ↦ y i) ((μ.map fun y ↦ y i).quantile (u i))) =
      multivariateSklarCopula ρ
        (fun i ↦ cdfUnit (ρ.map fun y ↦ y i) ((ν.map fun y ↦ y i).quantile (u i))) := by
    congr 2; ext i; rw [hmarg i]
  rw [ccri_def, ccri_def]
  simp_rw [← hK_eq] at hposY ⊢
  refine ⟨fun hγ ↦ ?_, fun hγ ↦ ?_⟩
  · have hintX' := integrable_ccri_of_one_lt hγ μ ρ
    have hintY' := integrable_ccri_of_one_lt hγ ν ρ
    simp_rw [← hK_eq] at hintY'
    exact cubeRenyiInaccuracy_le_of_left_le_of_one_lt hγ hintY' hintX' hposY
      (ae_of_all _ fun _ ↦ multivariateSklarCopula_nonneg' ρ _) (ae_of_all _ hC_le)
  · have hintX' := hintX hγ
    have hintY' := hintY hγ
    simp_rw [← hK_eq] at hintY'
    exact cubeRenyiInaccuracy_le_of_left_le_of_lt_one hγ hintY' hintX' hposY
      (ae_of_all _ fun _ ↦ multivariateSklarCopula_nonneg' ρ _) (ae_of_all _ hC_le)

/-- Three-vector lower-orthant bounds when `Z ≤_{LO} Y`, `Z ≤_{LO} X`, and `Z_i =_{st} X_i`:
`max(CCRI_γ(X, Z), CCRI_γ(Z, Y)) ≤ CCRI_γ(X, Y)` for `γ > 1`, and
`CCRI_γ(X, Z) ≤ CCRI_γ(X, Y) ≤ CCRI_γ(Z, Y)` for `γ < 1`. -/
theorem prop3_6_A {d : ℕ} {γ : ℝ}
    (μ ν ρ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ν.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ρ.map (fun x ↦ x i))]
    (hZY : LowerOrthantLe ρ ν) (hZX : LowerOrthantLe ρ μ)
    (hmarg : ∀ i : Fin d, ρ.map (fun x ↦ x i) = μ.map (fun x ↦ x i))
    (hintXY : γ < 1 → Integrable (fun u : Fin d → unitInterval ↦ multivariateSklarCopula μ u *
      multivariateSklarCopula ν (fun i ↦ cdfUnit (ν.map fun y ↦ y i)
        ((μ.map fun y ↦ y i).quantile (u i))) ^ (γ - 1)) volume)
    (hintZY : γ < 1 → Integrable (fun u : Fin d → unitInterval ↦ multivariateSklarCopula ρ u *
      multivariateSklarCopula ν (fun i ↦ cdfUnit (ν.map fun y ↦ y i)
        ((ρ.map fun y ↦ y i).quantile (u i))) ^ (γ - 1)) volume)
    (hintXZ : γ < 1 → Integrable (fun u : Fin d → unitInterval ↦ multivariateSklarCopula μ u *
      multivariateSklarCopula ρ (fun i ↦ cdfUnit (ρ.map fun y ↦ y i)
        ((μ.map fun y ↦ y i).quantile (u i))) ^ (γ - 1)) volume)
    (hposXY : 0 < cubeRenyiIntegral γ (multivariateSklarCopula μ)
      (fun u ↦ multivariateSklarCopula ν (fun i ↦ cdfUnit (ν.map fun y ↦ y i)
        ((μ.map fun y ↦ y i).quantile (u i)))))
    (hposNY_ae : γ < 1 → ∀ᵐ u : Fin d → unitInterval ∂volume,
      0 < multivariateSklarCopula ν (fun i ↦ cdfUnit (ν.map fun y ↦ y i)
        ((μ.map fun y ↦ y i).quantile (u i)))) :
    (1 < γ → max (ccri γ μ ρ) (ccri γ ρ ν) ≤ ccri γ μ ν) ∧
      (γ < 1 → ccri γ μ ρ ≤ ccri γ μ ν ∧ ccri γ μ ν ≤ ccri γ ρ ν) := by
  refine ⟨fun hγ ↦ max_le
      (prop3_4_of_one_lt hγ ρ ν μ hZY hposXY)
      ((prop3_5 ρ μ ν hZX hmarg (fun _ ↦ by linarith) (fun _ ↦ by linarith) hposXY).1 hγ),
    fun hγ ↦ ?_⟩
  have hposXZ :=
    cubeRenyiIntegral_ccri_pos_of_map_eval_eq γ (fun i ↦ (hmarg i).symm) (hintXZ hγ)
  exact ⟨prop3_4_repaired_of_lt_one hγ ρ ν μ hZY (hintXZ hγ) (hintXY hγ) hposXZ (hposNY_ae hγ),
    (prop3_5 ρ μ ν hZX hmarg hintZY hintXY hposXY).2 hγ⟩

/-- Three-vector lower-orthant bounds when `X ≤_{LO} Z ≤_{LO} Y` and `Z_i =_{st} Y_i`:
`CCRI_γ(Z, X) ≤ CCRI_γ(Y, X) ≤ CCRI_γ(Y, Z)` for `γ > 1`, and
`CCRI_γ(Y, X) ≤ min(CCRI_γ(Y, Z), CCRI_γ(Z, X))` for `γ < 1`. -/
theorem prop3_6_B {d : ℕ} {γ : ℝ}
    (μ ν ρ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ν.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ρ.map (fun x ↦ x i))]
    (hXZ : LowerOrthantLe μ ρ) (hZY : LowerOrthantLe ρ ν)
    (hmarg : ∀ i : Fin d, ρ.map (fun x ↦ x i) = ν.map (fun x ↦ x i))
    (hintYX : γ < 1 → Integrable (fun u : Fin d → unitInterval ↦ multivariateSklarCopula ν u *
      multivariateSklarCopula μ (fun i ↦ cdfUnit (μ.map fun y ↦ y i)
        ((ν.map fun y ↦ y i).quantile (u i))) ^ (γ - 1)) volume)
    (hintZX : γ < 1 → Integrable (fun u : Fin d → unitInterval ↦ multivariateSklarCopula ρ u *
      multivariateSklarCopula μ (fun i ↦ cdfUnit (μ.map fun y ↦ y i)
        ((ρ.map fun y ↦ y i).quantile (u i))) ^ (γ - 1)) volume)
    (hintYZ : γ < 1 → Integrable (fun u : Fin d → unitInterval ↦ multivariateSklarCopula ν u *
      multivariateSklarCopula ρ (fun i ↦ cdfUnit (ρ.map fun y ↦ y i)
        ((ν.map fun y ↦ y i).quantile (u i))) ^ (γ - 1)) volume)
    (hposYX : 0 < cubeRenyiIntegral γ (multivariateSklarCopula ν)
      (fun u ↦ multivariateSklarCopula μ (fun i ↦ cdfUnit (μ.map fun y ↦ y i)
        ((ν.map fun y ↦ y i).quantile (u i)))))
    (hposNZ_ae : γ < 1 → ∀ᵐ u : Fin d → unitInterval ∂volume,
      0 < multivariateSklarCopula ρ (fun i ↦ cdfUnit (ρ.map fun y ↦ y i)
        ((ν.map fun y ↦ y i).quantile (u i)))) :
    (1 < γ → ccri γ ρ μ ≤ ccri γ ν μ ∧ ccri γ ν μ ≤ ccri γ ν ρ) ∧
      (γ < 1 → ccri γ ν μ ≤ min (ccri γ ν ρ) (ccri γ ρ μ)) := by
  refine ⟨fun hγ ↦ ?_, fun hγ ↦ le_min
      (prop3_4_repaired_of_lt_one hγ μ ρ ν hXZ (hintYX hγ) (hintYZ hγ) hposYX (hposNZ_ae hγ))
      ((prop3_5 ρ ν μ hZY hmarg hintZX hintYX hposYX).2 hγ)⟩
  have hposYZ := cubeRenyiIntegral_ccri_pos_of_map_eval_eq γ (fun i ↦ (hmarg i).symm)
    (integrable_ccri_of_one_lt hγ ν ρ)
  exact ⟨(prop3_5 ρ ν μ hZY hmarg (fun _ ↦ by linarith) (fun _ ↦ by linarith) hposYX).1 hγ,
    prop3_4_of_one_lt hγ μ ρ ν hXZ hposYZ⟩

private lemma cubeRenyiIntegral_ccri_pos_of_lo_left {d : ℕ} {γ : ℝ}
    {μ ν ρ : Measure (Fin d → ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ν.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ρ.map (fun x ↦ x i))]
    (hXZ : LowerOrthantLe μ ρ) (hmarg : ∀ i : Fin d, μ.map (fun x ↦ x i) = ρ.map (fun x ↦ x i))
    (hintZY : Integrable (fun u : Fin d → unitInterval ↦
      multivariateSklarCopula ρ u *
        multivariateSklarCopula ν (fun i ↦ cdfUnit (ν.map fun y ↦ y i)
          ((ρ.map fun y ↦ y i).quantile (u i))) ^ (γ - 1)) volume)
    (hintXY : Integrable (fun u : Fin d → unitInterval ↦
      multivariateSklarCopula μ u *
        multivariateSklarCopula ν (fun i ↦ cdfUnit (ν.map fun y ↦ y i)
          ((μ.map fun y ↦ y i).quantile (u i))) ^ (γ - 1)) volume)
    (hposZY : 0 < cubeRenyiIntegral γ (multivariateSklarCopula ρ)
      (fun u ↦ multivariateSklarCopula ν (fun i ↦ cdfUnit (ν.map fun y ↦ y i)
        ((ρ.map fun y ↦ y i).quantile (u i))))) :
    0 < cubeRenyiIntegral γ (multivariateSklarCopula μ)
      (fun u ↦ multivariateSklarCopula ν (fun i ↦ cdfUnit (ν.map fun y ↦ y i)
        ((μ.map fun y ↦ y i).quantile (u i)))) := by
  have hle := hXZ.sklarCopula_le_of_map_eval_eq hmarg
  rw [cubeRenyiIntegral_def] at hposZY ⊢
  refine hposZY.trans_le (integral_mono hintZY hintXY fun u ↦ ?_)
  have hKeq : multivariateSklarCopula ν (fun i ↦ cdfUnit (ν.map fun y ↦ y i)
      ((ρ.map fun y ↦ y i).quantile (u i))) =
      multivariateSklarCopula ν (fun i ↦ cdfUnit (ν.map fun y ↦ y i)
        ((μ.map fun y ↦ y i).quantile (u i))) := by
    congr 2; ext i; rw [hmarg i]
  rw [hKeq]
  exact mul_le_mul_of_nonneg_right (hle u)
    (Real.rpow_nonneg (multivariateSklarCopula_nonneg' ν _) _)

/-- Three-vector lower-orthant bounds when `X ≤_{LO} Z ≤_{LO} Y` and `Z_i =_{st} X_i`:
`CCRI_γ(X, Z) ≤ CCRI_γ(X, Y) ≤ CCRI_γ(Z, Y)` for `γ > 1`, and
`max(CCRI_γ(X, Z), CCRI_γ(Z, Y)) ≤ CCRI_γ(X, Y)` for `γ < 1`. -/
theorem prop3_6_C_repaired {d : ℕ} {γ : ℝ}
    (μ ν ρ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ν.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ρ.map (fun x ↦ x i))]
    (hXZ : LowerOrthantLe μ ρ) (hZY : LowerOrthantLe ρ ν)
    (hmarg : ∀ i : Fin d, μ.map (fun x ↦ x i) = ρ.map (fun x ↦ x i))
    (hintXY : γ < 1 → Integrable (fun u : Fin d → unitInterval ↦ multivariateSklarCopula μ u *
      multivariateSklarCopula ν (fun i ↦ cdfUnit (ν.map fun y ↦ y i)
        ((μ.map fun y ↦ y i).quantile (u i))) ^ (γ - 1)) volume)
    (hintZY : γ < 1 → Integrable (fun u : Fin d → unitInterval ↦ multivariateSklarCopula ρ u *
      multivariateSklarCopula ν (fun i ↦ cdfUnit (ν.map fun y ↦ y i)
        ((ρ.map fun y ↦ y i).quantile (u i))) ^ (γ - 1)) volume)
    (hintXZ : γ < 1 → Integrable (fun u : Fin d → unitInterval ↦ multivariateSklarCopula μ u *
      multivariateSklarCopula ρ (fun i ↦ cdfUnit (ρ.map fun y ↦ y i)
        ((μ.map fun y ↦ y i).quantile (u i))) ^ (γ - 1)) volume)
    (hposZY : 0 < cubeRenyiIntegral γ (multivariateSklarCopula ρ)
      (fun u ↦ multivariateSklarCopula ν (fun i ↦ cdfUnit (ν.map fun y ↦ y i)
        ((ρ.map fun y ↦ y i).quantile (u i)))))
    (hposNY_ae : γ < 1 → ∀ᵐ u : Fin d → unitInterval ∂volume,
      0 < multivariateSklarCopula ν (fun i ↦ cdfUnit (ν.map fun y ↦ y i)
        ((μ.map fun y ↦ y i).quantile (u i)))) :
    (1 < γ → ccri γ μ ρ ≤ ccri γ μ ν ∧ ccri γ μ ν ≤ ccri γ ρ ν) ∧
      (γ < 1 → max (ccri γ μ ρ) (ccri γ ρ ν) ≤ ccri γ μ ν) := by
  refine ⟨fun hγ ↦ ?_, fun hγ ↦ ?_⟩
  · have hposXY := cubeRenyiIntegral_ccri_pos_of_lo_left hXZ hmarg
      (integrable_ccri_of_one_lt hγ ρ ν) (integrable_ccri_of_one_lt hγ μ ν) hposZY
    exact ⟨prop3_4_of_one_lt hγ ρ ν μ hZY hposXY,
      (prop3_5 μ ρ ν hXZ hmarg (fun _ ↦ by linarith) (fun _ ↦ by linarith) hposZY).1 hγ⟩
  · have hposXZ := cubeRenyiIntegral_ccri_pos_of_map_eval_eq γ hmarg (hintXZ hγ)
    exact max_le
      (prop3_4_repaired_of_lt_one hγ ρ ν μ hZY (hintXZ hγ) (hintXY hγ) hposXZ (hposNY_ae hγ))
      ((prop3_5 μ ρ ν hXZ hmarg hintXY hintZY hposZY).2 hγ)

/-- Three-vector lower-orthant bounds when `Y ≤_{LO} Z`, `X ≤_{LO} Z`, and `Z_i =_{st} X_i`:
`CCRI_γ(X, Y) ≤ min{CCRI_γ(X, Z), CCRI_γ(Z, Y)}` for `γ > 1`, and
`CCRI_γ(Z, Y) ≤ CCRI_γ(X, Y) ≤ CCRI_γ(X, Z)` for `γ < 1`. -/
theorem prop3_6_D_repaired {d : ℕ} {γ : ℝ}
    (μ ν ρ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ν.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ρ.map (fun x ↦ x i))]
    (hYZ : LowerOrthantLe ν ρ) (hXZ : LowerOrthantLe μ ρ)
    (hmarg : ∀ i : Fin d, μ.map (fun x ↦ x i) = ρ.map (fun x ↦ x i))
    (hintXY : γ < 1 → Integrable (fun u : Fin d → unitInterval ↦ multivariateSklarCopula μ u *
      multivariateSklarCopula ν (fun i ↦ cdfUnit (ν.map fun y ↦ y i)
        ((μ.map fun y ↦ y i).quantile (u i))) ^ (γ - 1)) volume)
    (hintZY : γ < 1 → Integrable (fun u : Fin d → unitInterval ↦ multivariateSklarCopula ρ u *
      multivariateSklarCopula ν (fun i ↦ cdfUnit (ν.map fun y ↦ y i)
        ((ρ.map fun y ↦ y i).quantile (u i))) ^ (γ - 1)) volume)
    (hintXZ : γ < 1 → Integrable (fun u : Fin d → unitInterval ↦ multivariateSklarCopula μ u *
      multivariateSklarCopula ρ (fun i ↦ cdfUnit (ρ.map fun y ↦ y i)
        ((μ.map fun y ↦ y i).quantile (u i))) ^ (γ - 1)) volume)
    (hposZY : 0 < cubeRenyiIntegral γ (multivariateSklarCopula ρ)
      (fun u ↦ multivariateSklarCopula ν (fun i ↦ cdfUnit (ν.map fun y ↦ y i)
        ((ρ.map fun y ↦ y i).quantile (u i)))))
    (hposNZ_ae : γ < 1 → ∀ᵐ u : Fin d → unitInterval ∂volume,
      0 < multivariateSklarCopula ρ (fun i ↦ cdfUnit (ρ.map fun y ↦ y i)
        ((μ.map fun y ↦ y i).quantile (u i)))) :
    (1 < γ → ccri γ μ ν ≤ min (ccri γ μ ρ) (ccri γ ρ ν)) ∧
      (γ < 1 → ccri γ ρ ν ≤ ccri γ μ ν ∧ ccri γ μ ν ≤ ccri γ μ ρ) := by
  refine ⟨fun hγ ↦ ?_, fun hγ ↦ ?_⟩
  · have hposXZ :=
      cubeRenyiIntegral_ccri_pos_of_map_eval_eq γ hmarg (integrable_ccri_of_one_lt hγ μ ρ)
    exact le_min (prop3_4_of_one_lt hγ ν ρ μ hYZ hposXZ)
      ((prop3_5 μ ρ ν hXZ hmarg (fun _ ↦ by linarith) (fun _ ↦ by linarith) hposZY).1 hγ)
  · have hposXY :=
      cubeRenyiIntegral_ccri_pos_of_lo_left hXZ hmarg (hintZY hγ) (hintXY hγ) hposZY
    exact ⟨(prop3_5 μ ρ ν hXZ hmarg hintXY hintZY hposZY).2 hγ,
      prop3_4_repaired_of_lt_one hγ ν ρ μ hYZ (hintXY hγ) (hintXZ hγ) hposXY (hposNZ_ae hγ)⟩

/-! ### 4. Counterexamples to Source Discrepancies in Propositions 3.3(B)–3.6(D)(ii) -/

private lemma ccri_half_indep_indep :
    ccri (1 / 2 : ℝ) (MultivariateCopula.indep 2).measure (MultivariateCopula.indep 2).measure =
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
  rw [ccri_self_eq_ccre, ccre_def, cubeRenyiInaccuracy_def, cubeRenyiIntegral_def]
  have hcongr : (fun u : Fin 2 → unitInterval ↦
      multivariateSklarCopula μ u * multivariateSklarCopula μ u ^ ((1 / 2 : ℝ) - 1)) =ᵐ[volume]
      (fun u : Fin 2 → unitInterval ↦ g (u 0) (u 1)) := by
    filter_upwards [ae_mem_Ioo_pi_unitInterval (d := 2)] with u hu
    have hC : multivariateSklarCopula μ = MultivariateCopula.indep 2 := by simp [μ]
    rw [hC, MultivariateCopula.indep_apply, Fin.prod_univ_two]
    have hpos0 : 0 < (u 0 : ℝ) := (hu 0).1
    have hpos1 : 0 < (u 1 : ℝ) := (hu 1).1
    have hpos_prod : 0 < (u 0 : ℝ) * (u 1 : ℝ) := mul_pos hpos0 hpos1
    calc (u 0 : ℝ) * (u 1 : ℝ) * ((u 0 : ℝ) * (u 1 : ℝ)) ^ ((1 / 2 : ℝ) - 1)
        = ((u 0 : ℝ) * (u 1 : ℝ)) ^ (1 : ℝ) * ((u 0 : ℝ) * (u 1 : ℝ)) ^ ((1 / 2 : ℝ) - 1) := by
            rw [Real.rpow_one]
      _ = ((u 0 : ℝ) * (u 1 : ℝ)) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_add hpos_prod]; ring_nf
      _ = g (u 0) (u 1) := Real.mul_rpow hpos0.le hpos1.le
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

private lemma ccri_half_indep_beta21 {ν : Measure (Fin 2 → ℝ)} [IsProbabilityMeasure ν]
    [∀ i : Fin 2, NullSingletonClass (ν.map fun x ↦ x i)]
    (hν_eq : ν = Measure.pi fun _ : Fin 2 ↦ beta21Measure) :
    ccri (1 / 2 : ℝ) (MultivariateCopula.indep 2).measure ν = 0 := by
  let μ := (MultivariateCopula.indep 2).measure
  rw [ccri_def, cubeRenyiInaccuracy_def, cubeRenyiIntegral_def]
  have hcongr : (fun u : Fin 2 → unitInterval ↦
      multivariateSklarCopula μ u * multivariateSklarCopula ν
        (fun i ↦ cdfUnit (ν.map fun y ↦ y i) ((μ.map fun y ↦ y i).quantile (u i))) ^
          ((1 / 2 : ℝ) - 1)) =ᵐ[volume] (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [ae_mem_Ioo_pi_unitInterval (d := 2)] with u hu
    have hCμ : multivariateSklarCopula μ = MultivariateCopula.indep 2 := by simp [μ]
    have hCν : multivariateSklarCopula ν = MultivariateCopula.indep 2 := by
      have _ : IsProbabilityMeasure beta21Measure := beta21Measure_isProbability
      have _ : NullSingletonClass beta21Measure := beta21Measure_nullSingleton
      subst hν_eq; exact multivariateSklarCopula_pi _
    have hq (i : Fin 2) :
        (cdfUnit (ν.map fun y ↦ y i) ((μ.map fun y ↦ y i).quantile (u i)) : ℝ) = (u i : ℝ) ^ 2 := by
      have hmapν : ν.map (fun y : Fin 2 → ℝ ↦ y i) = beta21Measure := by
        have _ : IsProbabilityMeasure beta21Measure := beta21Measure_isProbability
        rw [hν_eq]
        change (Measure.pi fun _ : Fin 2 ↦ beta21Measure).map (Function.eval i) = beta21Measure
        rw [Measure.pi_map_eval, Finset.prod_eq_one (fun _ _ ↦ measure_univ), one_smul]
      have hmapμ : μ.map (fun y : Fin 2 → ℝ ↦ y i) = unitUniformMeasure :=
        (MultivariateCopula.indep 2).map_eval_measure i
      rw [coe_cdfUnit, hmapν, hmapμ, cdf_beta21Measure,
        Measure.cdf_quantile_of_noAtoms _ (hu i).1 (hu i).2]
      norm_num
    rw [hCμ, hCν, MultivariateCopula.indep_apply, MultivariateCopula.indep_apply,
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

private lemma indep_le_LO_beta21 {ν : Measure (Fin 2 → ℝ)} [IsProbabilityMeasure ν]
    [∀ i : Fin 2, NullSingletonClass (ν.map fun x ↦ x i)]
    (hν_eq : ν = Measure.pi fun _ : Fin 2 ↦ beta21Measure) :
    LowerOrthantLe (MultivariateCopula.indep 2).measure ν := by
  have _ : IsProbabilityMeasure beta21Measure := beta21Measure_isProbability
  have _ : NullSingletonClass beta21Measure := beta21Measure_nullSingleton
  rw [lowerOrthantLe_def]
  intro x
  rw [jointCdfPi_def, jointCdfPi_def, measureReal_Iic_eq_multivariateSklarCopula,
    measureReal_Iic_eq_multivariateSklarCopula]
  have hCμ : multivariateSklarCopula (MultivariateCopula.indep 2).measure =
      MultivariateCopula.indep 2 := by simp
  have hCν : multivariateSklarCopula ν = MultivariateCopula.indep 2 := by
    subst hν_eq; exact multivariateSklarCopula_pi _
  rw [hCμ, hCν, MultivariateCopula.indep_apply, MultivariateCopula.indep_apply,
    Fin.prod_univ_two, Fin.prod_univ_two]
  have hle (i : Fin 2) :
      (cdfUnit (ν.map fun y ↦ y i) (x i) : ℝ) ≤
        (cdfUnit ((MultivariateCopula.indep 2).measure.map fun y ↦ y i) (x i) : ℝ) := by
    have hmapν : ν.map (fun y : Fin 2 → ℝ ↦ y i) = beta21Measure := by
      rw [hν_eq]
      change (Measure.pi fun _ : Fin 2 ↦ beta21Measure).map (Function.eval i) = beta21Measure
      rw [Measure.pi_map_eval, Finset.prod_eq_one (fun _ _ ↦ measure_univ), one_smul]
    have hmapμ : (MultivariateCopula.indep 2).measure.map (fun y : Fin 2 → ℝ ↦ y i) =
        unitUniformMeasure := (MultivariateCopula.indep 2).map_eval_measure i
    rw [coe_cdfUnit, coe_cdfUnit, hmapν, hmapμ, cdf_beta21Measure]
    have hc0 : 0 ≤ cdf unitUniformMeasure (x i) := cdf_nonneg _ _
    have hc1 : cdf unitUniformMeasure (x i) ≤ 1 := cdf_le_one _ _
    simpa only [Real.rpow_two, pow_one] using pow_le_pow_of_le_one hc0 hc1 (by norm_num : 1 ≤ 2)
  exact mul_le_mul (hle 0) (hle 1) (unitInterval.nonneg _) (unitInterval.nonneg _)

/-- Counterexample showing that for `X = Z = (indep 2).measure` and `Y = (Beta(2, 1))^2` at
`γ = 1 / 2`, we have `G_i = F_i^1`, `H_i = F_i^2`, and `C_Y = C_Z`, while
`CCRI_{1/2}(X, Z) = 2 log(4/9) < 0 = CCRI_{1/2}(X, Y)`. -/
theorem prop3_3_counterexample :
    ∃ (μ ν ρ : Measure (Fin 2 → ℝ)) (_ : IsProbabilityMeasure μ) (_ : IsProbabilityMeasure ν)
      (_ : IsProbabilityMeasure ρ)
      (_ : ∀ i : Fin 2, NullSingletonClass (μ.map (fun x ↦ x i)))
      (_ : ∀ i : Fin 2, NullSingletonClass (ν.map (fun x ↦ x i)))
      (_ : ∀ i : Fin 2, NullSingletonClass (ρ.map (fun x ↦ x i))),
      multivariateSklarCopula ρ = multivariateSklarCopula ν ∧
      (∀ (i : Fin 2) (t : ℝ), cdf (ν.map fun y ↦ y i) t = cdf (μ.map fun y ↦ y i) t ^ (1 : ℝ)) ∧
      (∀ (i : Fin 2) (t : ℝ), cdf (ρ.map fun y ↦ y i) t = cdf (μ.map fun y ↦ y i) t ^ (2 : ℝ)) ∧
      ccri (1 / 2 : ℝ) μ ν < ccri (1 / 2 : ℝ) μ ρ := by
  have _ : IsProbabilityMeasure beta21Measure := beta21Measure_isProbability
  have _ : NullSingletonClass beta21Measure := beta21Measure_nullSingleton
  let μ := (MultivariateCopula.indep 2).measure
  let ρ := Measure.pi (fun _ : Fin 2 ↦ beta21Measure)
  refine ⟨μ, μ, ρ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ?_, fun i t ↦ by simp, fun i t ↦ ?_, ?_⟩
  · have h1 : multivariateSklarCopula μ = MultivariateCopula.indep 2 := by simp [μ]
    have h2 : multivariateSklarCopula ρ = MultivariateCopula.indep 2 := by simp [ρ]
    rw [h1, h2]
  · have hmapρ : ρ.map (fun y : Fin 2 → ℝ ↦ y i) = beta21Measure := by
      change (Measure.pi fun _ : Fin 2 ↦ beta21Measure).map (Function.eval i) = beta21Measure
      rw [Measure.pi_map_eval, Finset.prod_eq_one (fun _ _ ↦ measure_univ), one_smul]
    have hmapμ : μ.map (fun y : Fin 2 → ℝ ↦ y i) = unitUniformMeasure :=
      (MultivariateCopula.indep 2).map_eval_measure i
    rw [hmapρ, hmapμ, cdf_beta21Measure]
  · rw [ccri_half_indep_indep, ccri_half_indep_beta21 rfl]
    exact mul_neg_of_pos_of_neg (by norm_num) (Real.log_neg (by norm_num) (by norm_num))

/-- Counterexample showing that for `X = (indep 2).measure` and `Y = (Beta(2, 1))^2` at `γ = 1 / 2`,
`X ≤_{LO} Y` holds while `CCRI_{1/2}(X, X) = 2 log(4/9) < 0 = CCRI_{1/2}(X, Y)`. -/
theorem prop3_4_counterexample :
    ∃ (μ ν ρ : Measure (Fin 2 → ℝ)) (_ : IsProbabilityMeasure μ) (_ : IsProbabilityMeasure ν)
      (_ : IsProbabilityMeasure ρ)
      (_ : ∀ i : Fin 2, NullSingletonClass (μ.map (fun x ↦ x i)))
      (_ : ∀ i : Fin 2, NullSingletonClass (ν.map (fun x ↦ x i)))
      (_ : ∀ i : Fin 2, NullSingletonClass (ρ.map (fun x ↦ x i))),
      LowerOrthantLe μ ν ∧ ccri (1 / 2 : ℝ) ρ μ < ccri (1 / 2 : ℝ) ρ ν := by
  have _ : IsProbabilityMeasure beta21Measure := beta21Measure_isProbability
  have _ : NullSingletonClass beta21Measure := beta21Measure_nullSingleton
  let μ := (MultivariateCopula.indep 2).measure
  let ν := Measure.pi (fun _ : Fin 2 ↦ beta21Measure)
  refine ⟨μ, ν, μ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, indep_le_LO_beta21 rfl, ?_⟩
  rw [ccri_half_indep_indep, ccri_half_indep_beta21 rfl]
  exact mul_neg_of_pos_of_neg (by norm_num) (Real.log_neg (by norm_num) (by norm_num))

/-- Counterexample showing that for `X = Z = (indep 2).measure` and `Y = (Beta(2, 1))^2` at
`γ = 1 / 2`, `X ≤_{LO} Z ≤_{LO} Y` and `Z_i =_{st} X_i` hold while
`CCRI_{1/2}(X, Z) = 2 log(4/9) < 0 = max(CCRI_{1/2}(X, Z), CCRI_{1/2}(Z, Y))`. -/
theorem prop3_6_C_counterexample :
    ∃ (μ ν ρ : Measure (Fin 2 → ℝ)) (_ : IsProbabilityMeasure μ) (_ : IsProbabilityMeasure ν)
      (_ : IsProbabilityMeasure ρ)
      (_ : ∀ i : Fin 2, NullSingletonClass (μ.map (fun x ↦ x i)))
      (_ : ∀ i : Fin 2, NullSingletonClass (ν.map (fun x ↦ x i)))
      (_ : ∀ i : Fin 2, NullSingletonClass (ρ.map (fun x ↦ x i))),
      LowerOrthantLe μ ρ ∧ LowerOrthantLe ρ ν ∧
      (∀ i : Fin 2, ρ.map (fun x ↦ x i) = μ.map (fun x ↦ x i)) ∧
      ccri (1 / 2 : ℝ) μ ρ < max (ccri (1 / 2 : ℝ) μ ρ) (ccri (1 / 2 : ℝ) ρ ν) := by
  have _ : IsProbabilityMeasure beta21Measure := beta21Measure_isProbability
  have _ : NullSingletonClass beta21Measure := beta21Measure_nullSingleton
  let μ := (MultivariateCopula.indep 2).measure
  let ν := Measure.pi (fun _ : Fin 2 ↦ beta21Measure)
  refine ⟨μ, ν, μ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, lowerOrthantLe_refl _, indep_le_LO_beta21 rfl, fun _ ↦ rfl, ?_⟩
  refine lt_max_of_lt_right ?_
  rw [ccri_half_indep_indep, ccri_half_indep_beta21 rfl]
  exact mul_neg_of_pos_of_neg (by norm_num) (Real.log_neg (by norm_num) (by norm_num))

/-- Counterexample showing that for `X = (frechetUpper 2).measure` and `Y = Z = (indep 2).measure`
at `γ = 2`, we have `Y ≤_{LO} Z`, `X ≤_{LO} Z`, and `Z_i =_{st} X_i`, while
`CCRI_2(X, Y) = log(15 / 2) < log 9 = CCRI_2(Z, Y)`. -/
theorem prop3_6_D_i_counterexample :
    ∃ (μ ν ρ : Measure (Fin 2 → ℝ)) (_ : IsProbabilityMeasure μ) (_ : IsProbabilityMeasure ν)
      (_ : IsProbabilityMeasure ρ)
      (_ : ∀ i : Fin 2, NullSingletonClass (μ.map (fun x ↦ x i)))
      (_ : ∀ i : Fin 2, NullSingletonClass (ν.map (fun x ↦ x i)))
      (_ : ∀ i : Fin 2, NullSingletonClass (ρ.map (fun x ↦ x i))),
      LowerOrthantLe ν ρ ∧ LowerOrthantLe μ ρ ∧
      (∀ i : Fin 2, ρ.map (fun x ↦ x i) = μ.map (fun x ↦ x i)) ∧
      ccri 2 μ ν < ccri 2 ρ ν := by
  let μ := (MultivariateCopula.frechetUpper 2).measure
  let ρ := (MultivariateCopula.indep 2).measure
  have hmarg : ∀ i : Fin 2, ρ.map (fun x ↦ x i) = μ.map (fun x ↦ x i) := fun i ↦ by
    rw [(MultivariateCopula.indep 2).map_eval_measure i,
      (MultivariateCopula.frechetUpper 2).map_eval_measure i]
  have hLO : LowerOrthantLe μ ρ := by
    rw [lowerOrthantLe_def]
    intro x
    rw [jointCdfPi_def, jointCdfPi_def, measureReal_Iic_eq_multivariateSklarCopula,
      measureReal_Iic_eq_multivariateSklarCopula]
    have hCμ : multivariateSklarCopula μ = MultivariateCopula.frechetUpper 2 := by simp [μ]
    have hCρ : multivariateSklarCopula ρ = MultivariateCopula.indep 2 := by simp [ρ]
    have harg : (fun i : Fin 2 ↦ cdfUnit (ρ.map fun y ↦ y i) (x i)) =
        (fun i : Fin 2 ↦ cdfUnit (μ.map fun y ↦ y i) (x i)) := by
      ext i; rw [hmarg i]
    rw [hCμ, hCρ, harg]
    exact (MultivariateCopula.indep 2).le_frechetUpper _
  have hccri_μρ : ccri 2 μ ρ = Real.log (15 / 2 : ℝ) := by
    let gM : ℝ → ℝ → ℝ := fun u v ↦ min u v * (u ^ (1 : ℝ) * v ^ (1 : ℝ))
    have hCμ : multivariateSklarCopula μ = MultivariateCopula.frechetUpper 2 := by simp [μ]
    have hCρ : multivariateSklarCopula ρ = MultivariateCopula.indep 2 := by simp [ρ]
    have hg_int : Integrable (fun u : Fin 2 → unitInterval ↦ gM (u 0) (u 1)) volume :=
      (Continuous.integrable_of_hasCompactSupport
        ((((continuous_subtype_val.comp (continuous_apply 0)).min
            (continuous_subtype_val.comp (continuous_apply 1))).mul
          (((continuous_subtype_val.comp (continuous_apply 0)).pow 1).mul
            ((continuous_subtype_val.comp (continuous_apply 1)).pow 1))))
        (HasCompactSupport.of_compactSpace _)).congr (ae_of_all _ fun u ↦ by simp [gM])
    rw [ccri_eq_of_map_eval_eq 2 (fun i ↦ (hmarg i).symm), cubeRenyiInaccuracy_def,
      cubeRenyiIntegral_def, hCμ, hCρ]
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
  have hccri_ρρ : ccri 2 ρ ρ = Real.log (9 : ℝ) := by
    let gI : ℝ → ℝ → ℝ := fun u v ↦ u ^ 2 * v ^ 2
    have hg_int : Integrable (fun u : Fin 2 → unitInterval ↦ gI (u 0) (u 1)) volume :=
      Continuous.integrable_of_hasCompactSupport
        (((continuous_subtype_val.comp (continuous_apply 0)).pow 2).mul
          ((continuous_subtype_val.comp (continuous_apply 1)).pow 2))
        (HasCompactSupport.of_compactSpace _)
    rw [ccri_self_eq_ccre, ccre_def, cubeRenyiInaccuracy_def, cubeRenyiIntegral_def]
    have hcongr : (fun u : Fin 2 → unitInterval ↦
        multivariateSklarCopula ρ u * multivariateSklarCopula ρ u ^ ((2 : ℝ) - 1)) =ᵐ[volume]
        (fun u : Fin 2 → unitInterval ↦ gI (u 0) (u 1)) := by
      filter_upwards [ae_mem_Ioo_pi_unitInterval (d := 2)] with u _
      have hCρ : multivariateSklarCopula ρ = MultivariateCopula.indep 2 := by simp [ρ]
      rw [hCρ, MultivariateCopula.indep_apply, Fin.prod_univ_two]
      dsimp only [gI]; norm_num; ring
    rw [integral_congr_ae hcongr, integral_cube_two hg_int]
    have hsq : ∫ t in (0 : ℝ)..1, t ^ 2 = 1 / 3 := by norm_num
    have hinner (x : ℝ) : ∫ y in (0 : ℝ)..1, gI x y = x ^ 2 * (1 / 3) := by
      simp only [gI, intervalIntegral.integral_const_mul, hsq]
    have houter : ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, gI x y = 1 / 9 := by
      simp_rw [hinner, intervalIntegral.integral_mul_const, hsq]; norm_num
    rw [houter, renyiFactor_def]
    norm_num [← Real.log_inv]
  refine ⟨μ, ρ, ρ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, lowerOrthantLe_refl _, hLO, hmarg, ?_⟩
  rw [hccri_μρ, hccri_ρρ]
  exact Real.log_lt_log (by norm_num) (by norm_num)

/-- Counterexample showing that for `X = (frechetUpper 2).measure` and `Y = Z = (indep 2).measure`
at `γ = 1 / 2`, we have `Y ≤_{LO} Z`, `X ≤_{LO} Z`, and `Z_i =_{st} X_i`, while
`min(CCRI_{1/2}(X, Z), CCRI_{1/2}(Z, Y)) = 2 log(4/9) < 2 log(2/3) = CCRI_{1/2}(X, Y)`. -/
theorem prop3_6_D_counterexample :
    ∃ (μ ν ρ : Measure (Fin 2 → ℝ)) (_ : IsProbabilityMeasure μ) (_ : IsProbabilityMeasure ν)
      (_ : IsProbabilityMeasure ρ)
      (_ : ∀ i : Fin 2, NullSingletonClass (μ.map (fun x ↦ x i)))
      (_ : ∀ i : Fin 2, NullSingletonClass (ν.map (fun x ↦ x i)))
      (_ : ∀ i : Fin 2, NullSingletonClass (ρ.map (fun x ↦ x i))),
      LowerOrthantLe ν ρ ∧ LowerOrthantLe μ ρ ∧
      (∀ i : Fin 2, ρ.map (fun x ↦ x i) = μ.map (fun x ↦ x i)) ∧
      min (ccri (1 / 2 : ℝ) μ ρ) (ccri (1 / 2 : ℝ) ρ ν) < ccri (1 / 2 : ℝ) μ ν := by
  let μ := (MultivariateCopula.frechetUpper 2).measure
  let ρ := (MultivariateCopula.indep 2).measure
  have hmarg : ∀ i : Fin 2, ρ.map (fun x ↦ x i) = μ.map (fun x ↦ x i) := fun i ↦ by
    rw [(MultivariateCopula.indep 2).map_eval_measure i,
      (MultivariateCopula.frechetUpper 2).map_eval_measure i]
  have hLO : LowerOrthantLe μ ρ := by
    rw [lowerOrthantLe_def]
    intro x
    rw [jointCdfPi_def, jointCdfPi_def, measureReal_Iic_eq_multivariateSklarCopula,
      measureReal_Iic_eq_multivariateSklarCopula]
    have hCμ : multivariateSklarCopula μ = MultivariateCopula.frechetUpper 2 := by simp [μ]
    have hCρ : multivariateSklarCopula ρ = MultivariateCopula.indep 2 := by simp [ρ]
    have harg : (fun i : Fin 2 ↦ cdfUnit (ρ.map fun y ↦ y i) (x i)) =
        (fun i : Fin 2 ↦ cdfUnit (μ.map fun y ↦ y i) (x i)) := by
      ext i; rw [hmarg i]
    rw [hCμ, hCρ, harg]
    exact (MultivariateCopula.indep 2).le_frechetUpper _
  have hccri_μρ : ccri (1 / 2 : ℝ) μ ρ = 2 * Real.log (2 / 3 : ℝ) := by
    let gM : ℝ → ℝ → ℝ := fun u v ↦ min u v * (u ^ (-1 / 2 : ℝ) * v ^ (-1 / 2 : ℝ))
    have hCμ : multivariateSklarCopula μ = MultivariateCopula.frechetUpper 2 := by simp [μ]
    have hCρ : multivariateSklarCopula ρ = MultivariateCopula.indep 2 := by simp [ρ]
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
    rw [ccri_eq_of_map_eval_eq (1 / 2 : ℝ) (fun i ↦ (hmarg i).symm), cubeRenyiInaccuracy_def,
      cubeRenyiIntegral_def, hCμ, hCρ]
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
  refine ⟨μ, ρ, ρ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, lowerOrthantLe_refl _, hLO, hmarg, ?_⟩
  rw [hccri_μρ, ccri_half_indep_indep]
  refine lt_of_le_of_lt (min_le_right _ _) ?_
  have hlog : Real.log (4 / 9 : ℝ) < Real.log (2 / 3 : ℝ) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  linarith

end Papers.arxiv_2502_17215
