module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tewodros Amdeberhan, Mircea Merca, "From
   crank to congruences", arXiv:2505.19991, https://arxiv.org/abs/2505.19991. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.ModularForms.Basic
public import Papers.arxiv_2505_19991.EtaModularity
public import Papers.arxiv_2505_19991.EtaTrunc
public import TauCeti.NumberTheory.ModularForms.QExpansion.Basic

import Mathlib.NumberTheory.ModularForms.QExpansion
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import TauCeti.NumberTheory.ModularForms.HeckeSlash.UpperTri.QExpansion
import TauCeti.NumberTheory.ModularForms.SturmBound

/-!
# Analytic-to-Formal `q`-Expansion and Sturm-Bound Engine

This module bridges the canonical `ModularForm.etaQuotient` modular forms of `EtaModularity` to
formal power series `ModularForm.etaQuotientSeries` in `ℤ⟦X⟧` via
`ModularForm.etaQuotient_qExpansion_eq`, `ModularForm.qExpansion_mul_coe`,
`HeckeRing.GL2.qExpansion_coeff_heckeSlashUpperTri'`, and Sturm's finite-jet bound
`ModularForm.sturm_bound_finiteIndex_SL2Z` for Tewodros Amdeberhan and Mircea Merca, *From crank
to congruences* (`arXiv:2505.19991v1`), proved in Lean with standard Lean axioms:

1. **Analytic `q`-expansions of eta-quotients**: `etaQuot_qExpansion_intCast`,
   `etaQuotU5_qExpansion_intCast`, and `etaQuotU7Mul_qExpansion_intCast`.
2. **Sturm-bound equality criterion**: `T_mem_Gamma0` and `eq_of_qExpansion_intCast_trunc_SL2Z`.

## Main declarations

* `Papers.arxiv_2505_19991.T_mem_Gamma0`,
  `Papers.arxiv_2505_19991.etaQuot_qExpansion_intCast`,
  `Papers.arxiv_2505_19991.etaQuotU5_qExpansion_intCast`,
  `Papers.arxiv_2505_19991.etaQuotU7Mul_qExpansion_intCast`,
  `Papers.arxiv_2505_19991.eq_of_qExpansion_intCast_trunc_SL2Z`.

## Source correspondence

Supports the modular-form identity and `U_p` dissection proofs in Sections 1--6 of
`main.tex` (`arXiv:2505.19991v1`).
-/

public section

namespace Papers.arxiv_2505_19991

open Complex Matrix Matrix.SpecialLinearGroup ModularForm CongruenceSubgroup
open UpperHalfPlane hiding I
open scoped BigOperators MatrixGroups ModularForm PowerSeries

/-- Membership of the translation matrix `ModularGroup.T` in `Γ₀(N)`. -/
lemma T_mem_Gamma0 (N : ℕ) : ModularGroup.T ∈ Gamma0 N := by
  rw [Gamma0_mem]; change ((0 : ℤ) : ZMod N) = 0; simp

/-- `q`-expansion at cusp `∞` of a modular form whose underlying function is
`ModularForm.etaQuotient r N`. -/
lemma etaQuot_qExpansion_intCast (r : ℕ → ℤ) (N v : ℕ)
    (hv : ∑ d ∈ N.divisors, (d : ℤ) * r d = 24 * (v : ℤ))
    (k : ℤ) {𝒢 : Subgroup (GL (Fin 2) ℝ)} (f : ModularForm 𝒢 k)
    (hf : ⇑f = ModularForm.etaQuotient r N) :
    qExpansion 1 f =
      PowerSeries.map (Int.castRingHom ℂ) (ModularForm.etaQuotientSeries r N v) := by
  rw [hf]
  exact ModularForm.etaQuotient_qExpansion_eq hv

/-- `q`-expansion at cusp `∞` of `etaQuotU5FormGammaChi5` in terms of `PowerSeries.dissect 5 0`. -/
lemma etaQuotU5_qExpansion_intCast (r : Fin 4 → ℤ) (k : ℤ)
    (hN : ModularForm.IsNewmanEtaQuotient (etaExp d10Vec r) 10 k)
    (u : ℕ) (hu_ne : u ≠ 0) (huN : u ∣ 10)
    (hdisc : ModularForm.etaQuotientDisc (etaExp d10Vec r) 10 k = 5 * (u : ℤ) ^ 2)
    (hlig : ∀ c ∈ (10 : ℕ).divisors, 0 ≤ ModularForm.ligozatCuspOrder (etaExp d10Vec r) 10 c)
    (s : ℕ)
    (hs : ∑ d ∈ (10 : ℕ).divisors, (d : ℤ) * etaExp d10Vec r d = 24 * (s : ℤ)) :
    qExpansion 1 (etaQuotU5FormGammaChi5 r k hN u hu_ne huN hdisc hlig) =
      PowerSeries.map (Int.castRingHom ℂ)
        (PowerSeries.dissect 5 0 (ModularForm.etaQuotientSeries (etaExp d10Vec r) 10 s)) := by
  let f := etaQuotFormGammaChi5 r k hN u hu_ne huN hdisc hlig
  ext m
  change (qExpansion 1 (HeckeRing.GL2.heckeSlashUpperTri k 5 f)).coeff m = _
  rw [HeckeRing.GL2.qExpansion_coeff_heckeSlashUpperTri' k 5
      one_mem_strictPeriods_GammaChi5 (by decide) f m,
    etaQuot_qExpansion_intCast (etaExp d10Vec r) 10 s hs k f coe_etaQuotFormGammaChi5,
    PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_dissect, add_zero]

/-- `q`-expansion at `∞` of `etaQuotU7MulFormGamma0_14` via `ModularForm.qExpansion_mul_coe` and
`PowerSeries.dissect 7 0`. -/
lemma etaQuotU7Mul_qExpansion_intCast (r₁ r₂ : Fin 4 → ℤ) (k₁ k₂ : ℤ)
    (hN₁ : ModularForm.IsNewmanEtaQuotient (etaExp d14Vec r₁) 14 k₁)
    (hN₂ : ModularForm.IsNewmanEtaQuotient (etaExp d14Vec r₂) 14 k₂)
    (u₁ u₂ : ℕ) (hu₁_ne : u₁ ≠ 0) (hu₂_ne : u₂ ≠ 0) (hu₁N : u₁ ∣ 14) (hu₂N : u₂ ∣ 14)
    (hdisc₁ : ModularForm.etaQuotientDisc (etaExp d14Vec r₁) 14 k₁ = (-7) * (u₁ : ℤ) ^ 2)
    (hdisc₂ : ModularForm.etaQuotientDisc (etaExp d14Vec r₂) 14 k₂ = (-7) * (u₂ : ℤ) ^ 2)
    (hlig₁ : ∀ c ∈ (14 : ℕ).divisors, 0 ≤ ModularForm.ligozatCuspOrder (etaExp d14Vec r₁) 14 c)
    (hlig₂ : ∀ c ∈ (14 : ℕ).divisors, 0 ≤ ModularForm.ligozatCuspOrder (etaExp d14Vec r₂) 14 c)
    (s₁ s₂ : ℕ)
    (hs₁ : ∑ d ∈ (14 : ℕ).divisors, (d : ℤ) * etaExp d14Vec r₁ d = 24 * (s₁ : ℤ))
    (hs₂ : ∑ d ∈ (14 : ℕ).divisors, (d : ℤ) * etaExp d14Vec r₂ d = 24 * (s₂ : ℤ)) :
    qExpansion 1 (etaQuotU7MulFormGamma0_14 r₁ r₂ k₁ k₂ hN₁ hN₂ u₁ u₂ hu₁_ne hu₂_ne
        hu₁N hu₂N hdisc₁ hdisc₂ hlig₁ hlig₂) =
      PowerSeries.map (Int.castRingHom ℂ)
        (PowerSeries.dissect 7 0 (ModularForm.etaQuotientSeries (etaExp d14Vec r₁) 14 s₁) *
          ModularForm.etaQuotientSeries (etaExp d14Vec r₂) 14 s₂) := by
  let f₁ := etaQuotFormGammaChi7 r₁ k₁ hN₁ u₁ hu₁_ne hu₁N hdisc₁ hlig₁
  let U₁ := etaQuotU7FormGammaChi7 r₁ k₁ hN₁ u₁ hu₁_ne hu₁N hdisc₁ hlig₁
  let f₂ := etaQuotFormGammaChi7 r₂ k₂ hN₂ u₂ hu₂_ne hu₂N hdisc₂ hlig₂
  have hU₁ : qExpansion 1 U₁ = PowerSeries.map (Int.castRingHom ℂ)
      (PowerSeries.dissect 7 0 (ModularForm.etaQuotientSeries (etaExp d14Vec r₁) 14 s₁)) := by
    ext m
    change (qExpansion 1 (HeckeRing.GL2.heckeSlashUpperTri k₁ 7 f₁)).coeff m = _
    rw [HeckeRing.GL2.qExpansion_coeff_heckeSlashUpperTri' k₁ 7
        one_mem_strictPeriods_GammaChi7 (by decide) f₁ m,
      etaQuot_qExpansion_intCast (etaExp d14Vec r₁) 14 s₁ hs₁ k₁ f₁ coe_etaQuotFormGammaChi7,
      PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_dissect, add_zero]
  have hf₂ : qExpansion 1 f₂ = PowerSeries.map (Int.castRingHom ℂ)
      (ModularForm.etaQuotientSeries (etaExp d14Vec r₂) 14 s₂) :=
    etaQuot_qExpansion_intCast (etaExp d14Vec r₂) 14 s₂ hs₂ k₂ f₂ coe_etaQuotFormGammaChi7
  have hcoe : ⇑(etaQuotU7MulFormGamma0_14 r₁ r₂ k₁ k₂ hN₁ hN₂ u₁ u₂ hu₁_ne hu₂_ne
      hu₁N hu₂N hdisc₁ hdisc₂ hlig₁ hlig₂) = (⇑U₁ * ⇑f₂ : ℍ → ℂ) := by
    rw [coe_etaQuotU7MulFormGamma0_14, coe_etaQuotU7FormGammaChi7, coe_etaQuotFormGammaChi7]
  rw [hcoe, ModularForm.qExpansion_mul_coe one_pos one_mem_strictPeriods_GammaChi7 U₁ f₂,
    hU₁, hf₂, ← map_mul]

/-- Sturm-bound equality for two finite-index modular forms with integral `q`-expansions. -/
lemma eq_of_qExpansion_intCast_trunc_SL2Z {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    (hw1 : (Γ.map (mapGL ℝ)).strictWidthInfty = 1)
    {k : ℤ} (f g : ModularForm (Γ.map (mapGL ℝ)) k)
    {F G : ℤ⟦X⟧}
    (hf : qExpansion 1 f = PowerSeries.map (Int.castRingHom ℂ) F)
    (hg : qExpansion 1 g = PowerSeries.map (Int.castRingHom ℂ) G)
    (h1mem : (1 : ℝ) ∈ (Γ.map (mapGL ℝ)).strictPeriods)
    (B : ℕ) (hB : (k * Γ.index).toNat / 12 < B)
    (htrunc : PowerSeries.trunc B F = PowerSeries.trunc B G) :
    F = G := by
  have hsub : qExpansion (Γ.map (mapGL ℝ)).strictWidthInfty ⇑(f - g) =
      PowerSeries.map (Int.castRingHom ℂ) (F - G) := by
    rw [hw1, FunLike.coe_sub, ModularForm.qExpansion_sub one_pos h1mem f g, hf, hg, map_sub]
  have hord : (((k * Γ.index).toNat / 12 : ℕ) : ℕ∞) <
      (qExpansion (Γ.map (mapGL ℝ)).strictWidthInfty (f - g)).order := by
    refine lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self _)
      (PowerSeries.nat_le_order _ _ fun i hi ↦ ?_)
    change ((qExpansion (Γ.map (mapGL ℝ)).strictWidthInfty ⇑(f - g)).coeff i) = 0
    rw [hsub, PowerSeries.coeff_map, map_sub,
      PowerSeries.coeff_eq_of_trunc_eq htrunc ((Nat.lt_succ_iff.mp hi).trans_lt hB),
      sub_self, map_zero]
  have hfg : f - g = 0 := ModularForm.sturm_bound_finiteIndex_SL2Z (f - g) hord
  have hfg0 : (⇑(f - g) : ℍ → ℂ) = 0 := by rw [hfg]; rfl
  have hq0 : qExpansion 1 ⇑(f - g) = 0 := by
    rw [hfg0, UpperHalfPlane.qExpansion_zero]
  rw [← hw1, hsub] at hq0
  ext n
  have hn := congrArg (PowerSeries.coeff n) hq0
  rw [PowerSeries.coeff_map, map_zero, map_sub] at hn
  exact sub_eq_zero.mp (Int.cast_injective (by simpa using hn))

end Papers.arxiv_2505_19991
