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

public import PaperLib.NumberTheory.ModularForms.EtaQuotient
public import PaperLib.NumberTheory.ModularForms.EtaQuotientCusp
public import Mathlib.NumberTheory.ModularForms.Basic
public import Papers.arxiv_2505_19991.EtaTrunc
public import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.UpperTri.Sum

import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ModularGroup
import TauCeti.NumberTheory.Modular.ConjugateTranslation
import TauCeti.NumberTheory.ModularForms.Basic
import TauCeti.NumberTheory.ModularForms.HeckeSlash.UpperTri.Cusps
import TauCeti.NumberTheory.ModularForms.HeckeSlash.UpperTri.Holomorphic
import TauCeti.NumberTheory.ModularForms.HeckeSlash.UpperTri.Invariance

/-!
# Congruence Subgroup Modularity and Ligozat Boundedness for Eta-Quotients

This module instantiates the canonical `ModularForm.etaQuotient`, `ModularForm.IsNewmanEtaQuotient`,
`ModularForm.ligozatCuspOrder`, and `TauCeti.kroneckerSym` infrastructure from `PaperLib` and
`TauCeti` on the level-10 and level-14 eta-quotients used in `arXiv:2505.19991v1` ("From crank to
congruences" by T. Amdeberhan and M. Merca), proved in Lean with standard Lean axioms:

1. **Congruence subgroups and indices**: exact indices `[SL₂(ℤ) : Γ₀(10)] = 18`,
   `[SL₂(ℤ) : Γ₀(14)] = 24`, `[SL₂(ℤ) : GammaChi5] = 36` (kernel of `TauCeti.kroneckerSym 5` on
   `Γ₀(10)`), and `[SL₂(ℤ) : GammaChi7] = 48` (kernel of `TauCeti.kroneckerSym (-7)` on
   `Γ₀(14)`).
2. **Kronecker-twist Newman transformation**: extension `etaQuotient_slash_Gamma0_kronecker_sq` of
   `ModularForm.etaQuotient_slash_of_pos_odd_d` and `ModularForm.etaQuotient_slash_T` to
   discriminants `D₀ * u ^ 2` with `u ∣ N` (`D = 5, 20` at level `10`; `D = -7, -28` at level
   `14`).
3. **Bundled `ModularForm` constructors**: `etaQuotFormGamma0_10`, `etaQuotFormGammaChi5`,
   `etaQuotU5FormGammaChi5`, `etaQuotFormGamma0_14`, `etaQuotFormGammaChi7`,
   `etaQuotU7FormGammaChi7`, and `etaQuotU7MulFormGamma0_14`.

## Main declarations

* `Papers.arxiv_2505_19991.GammaChi5`, `Papers.arxiv_2505_19991.GammaChi7`.
* `Papers.arxiv_2505_19991.d10Vec`, `Papers.arxiv_2505_19991.d14Vec`.
* `Papers.arxiv_2505_19991.etaQuotFormGamma0_10`,
  `Papers.arxiv_2505_19991.etaQuotFormGammaChi5`,
  `Papers.arxiv_2505_19991.etaQuotU5FormGammaChi5`,
  `Papers.arxiv_2505_19991.etaQuotFormGamma0_14`,
  `Papers.arxiv_2505_19991.etaQuotFormGammaChi7`,
  `Papers.arxiv_2505_19991.etaQuotU7FormGammaChi7`,
  `Papers.arxiv_2505_19991.etaQuotU7MulFormGamma0_14`.

## Source correspondence

Supports the modular eta identities and Hecke `U_p` arguments of Sections 1--7 of
`main.tex` (`arXiv:2505.19991v1`).
-/

public section

namespace Papers.arxiv_2505_19991

open Complex Filter Function Matrix Matrix.SpecialLinearGroup ModularForm CongruenceSubgroup
open UpperHalfPlane hiding I
open scoped BigOperators Manifold MatrixGroups ModularForm Real Topology

/-! ### Part 1: Congruence Subgroup Indices and Kronecker Character Kernels -/

/-- Index `[SL₂(ℤ) : Γ₀(10)] = 18`. -/
lemma index_Gamma0_10 : (Gamma0 10).index = 18 := by
  rw [show (10 : ℕ) = 2 * 5 from rfl, Gamma0_index_mul_of_coprime (by decide),
    Gamma0_prime_index 2 Nat.prime_two, Gamma0_prime_index 5 (by decide)]

/-- Index `[SL₂(ℤ) : Γ₀(14)] = 24`. -/
lemma index_Gamma0_14 : (Gamma0 14).index = 24 := by
  rw [show (14 : ℕ) = 2 * 7 from rfl, Gamma0_index_mul_of_coprime (by decide),
    Gamma0_prime_index 2 Nat.prime_two, Gamma0_prime_index 7 (by decide)]

private lemma isCoprime_dvd_gamma0_one_one {N : ℕ} {D : ℤ} (hDN : D ∣ (N : ℤ))
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) : IsCoprime D (γ 1 1) := by
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using γ.det_coe
  obtain ⟨t, ht⟩ := hDN.trans (mem_Gamma0_iff_dvd.mp hγ)
  exact ⟨-(γ 0 1 * t), γ 0 0, by linear_combination hdet + γ 0 1 * ht⟩

private lemma kroneckerSym_gamma0_sq {N : ℕ} {D : ℤ} (hDN : D ∣ (N : ℤ))
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) :
    TauCeti.kroneckerSym D (γ 1 1) * TauCeti.kroneckerSym D (γ 1 1) = 1 := by
  have hgcd : D.gcd (γ 1 1) = 1 :=
    Int.isCoprime_iff_gcd_eq_one.mp (isCoprime_dvd_gamma0_one_one hDN hγ)
  have hne : TauCeti.kroneckerSym D (γ 1 1) ≠ 0 := by
    rwa [ne_eq, TauCeti.kroneckerSym_eq_zero_iff, not_not]
  rcases TauCeti.kroneckerSym_trichotomy D (γ 1 1) with h0 | h1 | h1
  · exact absurd h0 hne
  · simp [h1]
  · simp [h1]

private def kroneckerGamma0Hom {N : ℕ} (D₀ : ℤ)
    (hD₀_mod : D₀ ≡ 0 [ZMOD 4] ∨ D₀ ≡ 1 [ZMOD 4]) (hD₀_ne : D₀ ≠ -1)
    (hDN : D₀ ∣ (N : ℤ)) : ↥(Gamma0 N) →* ℤˣ where
  toFun γ :=
    ⟨TauCeti.kroneckerSym D₀ ((γ : SL(2, ℤ)) 1 1),
      TauCeti.kroneckerSym D₀ ((γ : SL(2, ℤ)) 1 1),
      kroneckerSym_gamma0_sq hDN γ.2, kroneckerSym_gamma0_sq hDN γ.2⟩
  map_one' := Units.ext <| by
    change TauCeti.kroneckerSym D₀ 1 = 1
    exact TauCeti.kroneckerSym_one_right D₀
  map_mul' a b := Units.ext <| by
    change TauCeti.kroneckerSym D₀ (((a : SL(2, ℤ)) * (b : SL(2, ℤ))) 1 1) =
      TauCeti.kroneckerSym D₀ ((a : SL(2, ℤ)) 1 1) *
        TauCeti.kroneckerSym D₀ ((b : SL(2, ℤ)) 1 1)
    have hmul : (((a : SL(2, ℤ)) * (b : SL(2, ℤ))) 1 1) =
        (a : SL(2, ℤ)) 1 0 * (b : SL(2, ℤ)) 0 1 + (a : SL(2, ℤ)) 1 1 * (b : SL(2, ℤ)) 1 1 := by
      simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    have hmod : (((a : SL(2, ℤ)) * (b : SL(2, ℤ))) 1 1) % D₀ =
        ((a : SL(2, ℤ)) 1 1 * (b : SL(2, ℤ)) 1 1) % D₀ := by
      refine Int.modEq_iff_dvd.mpr ?_
      rw [hmul, sub_add_cancel_right]
      exact dvd_neg.mpr (dvd_mul_of_dvd_left (hDN.trans (mem_Gamma0_iff_dvd.mp a.2)) _)
    rw [TauCeti.kroneckerSym_mod_right' hD₀_mod hmod,
      TauCeti.kroneckerSym_mul_right_of_ne_neg_one hD₀_ne]

private def chi5Hom : ↥(Gamma0 10) →* ℤˣ :=
  kroneckerGamma0Hom 5 (by decide) (by decide) (by decide)

private lemma chi5Hom_val {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 10) :
    (chi5Hom ⟨γ, hγ⟩ : ℤˣ).val = TauCeti.kroneckerSym 5 (γ 1 1) := rfl

/-- Kernel of the quadratic Kronecker character `(5 / ·)` inside `Γ₀(10)`. -/
def GammaChi5 : Subgroup SL(2, ℤ) where
  carrier := {γ | ∃ hγ : γ ∈ Gamma0 10, chi5Hom ⟨γ, hγ⟩ = 1}
  one_mem' := ⟨one_mem _, map_one chi5Hom⟩
  mul_mem' := fun {a b} ⟨ha, hca⟩ ⟨hb, hcb⟩ ↦
    ⟨mul_mem ha hb, by change chi5Hom (⟨a, ha⟩ * ⟨b, hb⟩) = 1; rw [map_mul, hca, hcb, one_mul]⟩
  inv_mem' := fun {a} ⟨ha, hca⟩ ↦
    ⟨inv_mem ha, by change chi5Hom ⟨a, ha⟩⁻¹ = 1; rw [map_inv, hca, inv_one]⟩

private lemma GammaChi5_le_Gamma0_10 : GammaChi5 ≤ Gamma0 10 := fun _ ⟨hγ, _⟩ ↦ hγ

private lemma Gamma1_10_le_GammaChi5 : Gamma1 10 ≤ GammaChi5 := fun γ hγ ↦ by
  obtain ⟨h0, h1⟩ := mem_Gamma1_iff.mp hγ
  refine ⟨h0, Units.ext ?_⟩
  rw [chi5Hom_val, Units.val_one]
  have hdvd : (5 : ℤ) ∣ 1 - γ 1 1 :=
    (by decide : (5 : ℤ) ∣ 10).trans (Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ _).mp
      (by simpa using h1)))
  rw [TauCeti.kroneckerSym_mod_right' (by decide) (Int.modEq_iff_dvd.mpr hdvd),
    TauCeti.kroneckerSym_one_right]

instance instFiniteIndexGammaChi5 : GammaChi5.FiniteIndex :=
  Subgroup.finiteIndex_of_le Gamma1_10_le_GammaChi5

private lemma T_mem_GammaChi5 : ModularGroup.T ∈ GammaChi5 :=
  Gamma1_10_le_GammaChi5 (by have h := T_zpow_mem_Gamma1 10 1; rwa [zpow_one] at h)

/-- Cusp width `1` at `∞` for `GammaChi5`. -/
lemma strictWidthInfty_GammaChi5 :
    Subgroup.strictWidthInfty (GammaChi5.map (mapGL ℝ)) = 1 :=
  Subgroup.strictWidthInfty_eq_one_of_T_mem T_mem_GammaChi5

/-- Strict period `1` for `GammaChi5`. -/
lemma one_mem_strictPeriods_GammaChi5 :
    (1 : ℝ) ∈ (GammaChi5.map (mapGL ℝ)).strictPeriods := by
  change (1 : ℝ) ∈ (GammaChi5 : Subgroup (GL (Fin 2) ℝ)).strictPeriods
  rw [Subgroup.strictPeriods_eq_zmultiples_one_of_T_mem T_mem_GammaChi5]
  exact AddSubgroup.mem_zmultiples 1

/-- Index `[SL₂(ℤ) : GammaChi5] = 36`. -/
lemma index_GammaChi5 : GammaChi5.index = 36 := by
  have hsub : GammaChi5.subgroupOf (Gamma0 10) = chi5Hom.ker := by
    ext ⟨γ, hγ⟩; exact ⟨fun ⟨_, hc⟩ ↦ hc, fun hc ↦ ⟨hγ, hc⟩⟩
  have hsurj : Function.Surjective chi5Hom := fun u ↦ by
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one _⟩
    · let g : SL(2, ℤ) := ⟨!![3, -1; 10, -3], by decide⟩
      have hg : g ∈ Gamma0 10 := by rw [mem_Gamma0_iff_dvd]; decide
      refine ⟨⟨g, hg⟩, Units.ext ?_⟩
      rw [chi5Hom_val hg, Units.val_neg, Units.val_one]
      change TauCeti.kroneckerSym 5 (-3) = -1
      rw [TauCeti.kroneckerSym_mod_right' (by decide) (by decide : (-3 : ℤ) % 5 = 2 % 5),
        TauCeti.kroneckerSym_two_right]
      decide
  have hrel : GammaChi5.relIndex (Gamma0 10) = 2 := by
    rw [Subgroup.relIndex, hsub, Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj,
      Subgroup.card_top, Nat.card_eq_fintype_card]; decide
  rw [← Subgroup.relIndex_mul_index GammaChi5_le_Gamma0_10, hrel, index_Gamma0_10]

private def chi7Hom : ↥(Gamma0 14) →* ℤˣ :=
  kroneckerGamma0Hom (-7) (by decide) (by decide) (by decide)

private lemma chi7Hom_val {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 14) :
    (chi7Hom ⟨γ, hγ⟩ : ℤˣ).val = TauCeti.kroneckerSym (-7) (γ 1 1) := rfl

/-- Kernel of the quadratic Kronecker character `(-7 / ·)` inside `Γ₀(14)`. -/
def GammaChi7 : Subgroup SL(2, ℤ) where
  carrier := {γ | ∃ hγ : γ ∈ Gamma0 14, chi7Hom ⟨γ, hγ⟩ = 1}
  one_mem' := ⟨one_mem _, map_one chi7Hom⟩
  mul_mem' := fun {a b} ⟨ha, hca⟩ ⟨hb, hcb⟩ ↦
    ⟨mul_mem ha hb, by change chi7Hom (⟨a, ha⟩ * ⟨b, hb⟩) = 1; rw [map_mul, hca, hcb, one_mul]⟩
  inv_mem' := fun {a} ⟨ha, hca⟩ ↦
    ⟨inv_mem ha, by change chi7Hom ⟨a, ha⟩⁻¹ = 1; rw [map_inv, hca, inv_one]⟩

private lemma GammaChi7_le_Gamma0_14 : GammaChi7 ≤ Gamma0 14 := fun _ ⟨hγ, _⟩ ↦ hγ

private lemma Gamma1_14_le_GammaChi7 : Gamma1 14 ≤ GammaChi7 := fun γ hγ ↦ by
  obtain ⟨h0, h1⟩ := mem_Gamma1_iff.mp hγ
  refine ⟨h0, Units.ext ?_⟩
  rw [chi7Hom_val, Units.val_one]
  have hdvd : (-7 : ℤ) ∣ 1 - γ 1 1 :=
    (by decide : (-7 : ℤ) ∣ 14).trans (Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ _).mp
      (by simpa using h1)))
  rw [TauCeti.kroneckerSym_mod_right' (by decide) (Int.modEq_iff_dvd.mpr hdvd),
    TauCeti.kroneckerSym_one_right]

instance instFiniteIndexGammaChi7 : GammaChi7.FiniteIndex :=
  Subgroup.finiteIndex_of_le Gamma1_14_le_GammaChi7

private lemma T_mem_GammaChi7 : ModularGroup.T ∈ GammaChi7 :=
  Gamma1_14_le_GammaChi7 (by have h := T_zpow_mem_Gamma1 14 1; rwa [zpow_one] at h)

/-- Cusp width `1` at `∞` for `GammaChi7`. -/
lemma strictWidthInfty_GammaChi7 :
    Subgroup.strictWidthInfty (GammaChi7.map (mapGL ℝ)) = 1 :=
  Subgroup.strictWidthInfty_eq_one_of_T_mem T_mem_GammaChi7

/-- Strict period `1` for `GammaChi7`. -/
lemma one_mem_strictPeriods_GammaChi7 :
    (1 : ℝ) ∈ (GammaChi7.map (mapGL ℝ)).strictPeriods := by
  change (1 : ℝ) ∈ (GammaChi7 : Subgroup (GL (Fin 2) ℝ)).strictPeriods
  rw [Subgroup.strictPeriods_eq_zmultiples_one_of_T_mem T_mem_GammaChi7]
  exact AddSubgroup.mem_zmultiples 1

/-- Index `[SL₂(ℤ) : GammaChi7] = 48`. -/
lemma index_GammaChi7 : GammaChi7.index = 48 := by
  have hsub : GammaChi7.subgroupOf (Gamma0 14) = chi7Hom.ker := by
    ext ⟨γ, hγ⟩; exact ⟨fun ⟨_, hc⟩ ↦ hc, fun hc ↦ ⟨hγ, hc⟩⟩
  have hsurj : Function.Surjective chi7Hom := fun u ↦ by
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one _⟩
    · refine ⟨Gamma0.negOne 14, Units.ext ?_⟩
      rw [chi7Hom_val, Units.val_neg, Units.val_one]
      change TauCeti.kroneckerSym (-7) ((Gamma0.negOne 14 : SL(2, ℤ)) 1 1) = -1
      rw [Gamma0.coe_negOne]
      simp [TauCeti.kroneckerSym_neg_one_right]
  have hrel : GammaChi7.relIndex (Gamma0 14) = 2 := by
    rw [Subgroup.relIndex, hsub, Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj,
      Subgroup.card_top, Nat.card_eq_fintype_card]; decide
  rw [← Subgroup.relIndex_mul_index GammaChi7_le_Gamma0_14, hrel, index_Gamma0_14]

/-! ### Part 2: Divisor Vectors and Kronecker-Twist Modularity -/

/-- Divisor vector `(1, 2, 5, 10)` for level-10 eta-quotients. -/
@[expose] def d10Vec : Fin 4 → ℕ := ![1, 2, 5, 10]

lemma d10Vec_injective : Function.Injective d10Vec := by
  intro a b h; fin_cases a <;> fin_cases b <;> simp_all [d10Vec]

lemma d10Vec_dvd (i : Fin 4) : d10Vec i ∣ 10 := by
  fin_cases i <;> decide

/-- Divisor vector `(1, 2, 7, 14)` for level-14 eta-quotients. -/
@[expose] def d14Vec : Fin 4 → ℕ := ![1, 2, 7, 14]

lemma d14Vec_injective : Function.Injective d14Vec := by
  intro a b h; fin_cases a <;> fin_cases b <;> simp_all [d14Vec]

lemma d14Vec_dvd (i : Fin 4) : d14Vec i ∣ 14 := by
  fin_cases i <;> decide

private lemma sum_etaExp_divisors {M : Type*} [AddCommMonoid M] {N : ℕ} (hN : N ≠ 0)
    (d : Fin 4 → ℕ) (hd_inj : Function.Injective d) (hd_dvd : ∀ i, d i ∣ N)
    (r : Fin 4 → ℤ) (g : ℕ → ℤ → M) (hg0 : ∀ m, g m 0 = 0) :
    ∑ m ∈ N.divisors, g m (etaExp d r m) = ∑ i : Fin 4, g (d i) (r i) := by
  have himg_sub : Finset.image d Finset.univ ⊆ N.divisors := by
    intro m hm
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hm
    exact Nat.mem_divisors.mpr ⟨hd_dvd i, hN⟩
  have hzero : ∀ m ∈ N.divisors, m ∉ Finset.image d Finset.univ → g m (etaExp d r m) = 0 :=
    fun m _ hnot ↦ by rw [etaExp_apply_of_not_mem r hnot, hg0]
  rw [← Finset.sum_subset himg_sub hzero, Finset.sum_image (fun a _ b _ h ↦ hd_inj h)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [etaExp_apply_of_injective hd_inj r i]

private lemma prod_etaExp_divisors {M : Type*} [CommMonoid M] {N : ℕ} (hN : N ≠ 0)
    (d : Fin 4 → ℕ) (hd_inj : Function.Injective d) (hd_dvd : ∀ i, d i ∣ N)
    (r : Fin 4 → ℤ) (h : ℕ → ℤ → M) (hh0 : ∀ m, h m 0 = 1) :
    ∏ m ∈ N.divisors, h m (etaExp d r m) = ∏ i : Fin 4, h (d i) (r i) := by
  have himg_sub : Finset.image d Finset.univ ⊆ N.divisors := by
    intro m hm
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hm
    exact Nat.mem_divisors.mpr ⟨hd_dvd i, hN⟩
  have hone : ∀ m ∈ N.divisors, m ∉ Finset.image d Finset.univ → h m (etaExp d r m) = 1 :=
    fun m _ hnot ↦ by rw [etaExp_apply_of_not_mem r hnot, hh0]
  rw [← Finset.prod_subset himg_sub hone, Finset.prod_image (fun a _ b _ h ↦ hd_inj h)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [etaExp_apply_of_injective hd_inj r i]

lemma sum_mul_etaExp {N : ℕ} (hN : N ≠ 0) (d : Fin 4 → ℕ) (hd_inj : Function.Injective d)
    (hd_dvd : ∀ i, d i ∣ N) (r : Fin 4 → ℤ) :
    ∑ m ∈ N.divisors, (m : ℤ) * etaExp d r m = ∑ i : Fin 4, (d i : ℤ) * r i :=
  sum_etaExp_divisors hN d hd_inj hd_dvd r (fun m x ↦ (m : ℤ) * x) (fun _ ↦ mul_zero _)

lemma etaQuotientDisc_etaExp {N : ℕ} (hN : N ≠ 0) (d : Fin 4 → ℕ)
    (hd_inj : Function.Injective d) (hd_dvd : ∀ i, d i ∣ N) (r : Fin 4 → ℤ) (k : ℤ) :
    ModularForm.etaQuotientDisc (etaExp d r) N k =
      (-1 : ℤ) ^ k.natAbs * ∏ i : Fin 4, if r i % 2 = 1 then (d i : ℤ) else 1 := by
  rw [ModularForm.etaQuotientDisc_def]
  congr 1
  exact prod_etaExp_divisors hN d hd_inj hd_dvd r
    (fun m x ↦ if x % 2 = 1 then (m : ℤ) else 1) (fun _ ↦ by simp)

lemma isNewmanEtaQuotient_of_etaExp {N : ℕ} (hN : N ≠ 0) (d : Fin 4 → ℕ)
    (hd_inj : Function.Injective d) (hd_dvd : ∀ i, d i ∣ N) (r : Fin 4 → ℤ) (k : ℤ)
    (hk : ∑ i : Fin 4, r i = 2 * k)
    (hmul : (24 : ℤ) ∣ ∑ i : Fin 4, (d i : ℤ) * r i)
    (hdiv : (24 : ℤ) ∣ ∑ i : Fin 4, ((N / d i : ℕ) : ℤ) * r i) :
    ModularForm.IsNewmanEtaQuotient (etaExp d r) N k where
  level_ne_zero := hN
  sum_eq := by
    rw [sum_etaExp_divisors hN d hd_inj hd_dvd r (fun _ x ↦ x) (fun _ ↦ rfl)]
    exact hk
  dvd_sum_mul := by rw [sum_mul_etaExp hN d hd_inj hd_dvd r]; exact hmul
  dvd_sum_div := by
    rw [sum_etaExp_divisors hN d hd_inj hd_dvd r (fun m x ↦ ((N / m : ℕ) : ℤ) * x)
      (fun _ ↦ mul_zero _)]
    exact hdiv

lemma ligozatCuspOrder_nonneg_of_etaExp {N : ℕ} (hN : 0 < N) (d : Fin 4 → ℕ)
    (hd_inj : Function.Injective d) (hd_dvd : ∀ i, d i ∣ N) (r : Fin 4 → ℤ)
    (hlig : ∀ c : Fin (N + 1), c.val ∣ N →
      (0 : ℤ) ≤ ∑ i : Fin 4, ((N / d i * Nat.gcd (d i) c.val ^ 2 : ℕ) : ℤ) * r i)
    (c : ℕ) (hc : c ∈ N.divisors) :
    0 ≤ ModularForm.ligozatCuspOrder (etaExp d r) N c := by
  have hc_dvd : c ∣ N := Nat.dvd_of_mem_divisors hc
  have hz : (0 : ℚ) ≤
      ((∑ i : Fin 4, ((N / d i * Nat.gcd (d i) c ^ 2 : ℕ) : ℤ) * r i : ℤ) : ℚ) := by
    exact_mod_cast hlig ⟨c, Nat.lt_succ_of_le (Nat.le_of_dvd hN hc_dvd)⟩ hc_dvd
  rw [ModularForm.ligozatCuspOrder_def,
    sum_etaExp_divisors hN.ne' d hd_inj hd_dvd r
      (fun m x ↦ ((Nat.gcd m c : ℚ) ^ 2 / (24 * (m : ℚ))) * (x : ℚ))
      (fun m ↦ by simp)]
  have hN_pos : (0 : ℚ) < 24 * N := by positivity
  have hsum : (∑ i : Fin 4, ((Nat.gcd (d i) c : ℚ) ^ 2 / (24 * (d i : ℚ))) * (r i : ℚ)) =
      (24 * (N : ℚ))⁻¹ *
        ((∑ i : Fin 4, ((N / d i * Nat.gcd (d i) c ^ 2 : ℕ) : ℤ) * r i : ℤ) : ℚ) := by
    rw [Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdi_ne : (d i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_dvd_of_pos (hd_dvd i) hN).ne'
    have hq : ((N / d i * Nat.gcd (d i) c ^ 2 : ℕ) : ℚ) * (d i : ℚ) =
        (N : ℚ) * ((d i).gcd c : ℚ) ^ 2 := by
      exact_mod_cast calc
        (N / d i * (d i).gcd c ^ 2) * d i = (N / d i * d i) * (d i).gcd c ^ 2 := by ring
        _ = N * (d i).gcd c ^ 2 := by rw [Nat.div_mul_cancel (hd_dvd i)]
    rw [Int.cast_mul, Int.cast_natCast, div_mul_eq_mul_div, inv_mul_eq_div,
      div_eq_div_iff (by positivity) hN_pos.ne']
    calc ((d i).gcd c : ℚ) ^ 2 * (r i : ℚ) * (24 * (N : ℚ))
        = 24 * ((N : ℚ) * ((d i).gcd c : ℚ) ^ 2) * (r i : ℚ) := by ring
      _ = 24 * (((N / d i * Nat.gcd (d i) c ^ 2 : ℕ) : ℚ) * (d i : ℚ)) * (r i : ℚ) := by
          rw [← hq]
      _ = ((N / d i * Nat.gcd (d i) c ^ 2 : ℕ) : ℚ) * (r i : ℚ) * (24 * (d i : ℚ)) := by ring
  rw [hsum]; exact mul_nonneg (inv_nonneg.mpr hN_pos.le) hz

private lemma exists_right_shift_pos_odd_d {N : ℕ} {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N)
    (hc : 0 < γ 1 0) :
    ∃ j : ℤ, 0 < (γ * ModularGroup.T ^ j) 1 0 ∧ 0 < (γ * ModularGroup.T ^ j) 1 1 ∧
      Odd ((γ * ModularGroup.T ^ j) 1 1) ∧ (γ * ModularGroup.T ^ j) ∈ Gamma0 N ∧
      ((γ * ModularGroup.T ^ j) 1 1 : ZMod N) = (γ 1 1 : ZMod N) := by
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using γ.det_coe
  have hpar : Odd (γ 1 1) ∨ Odd (γ 1 0) := by
    by_contra h
    push Not at h
    have he := (h.1.mul_left (γ 0 0)).sub (h.2.mul_left (γ 0 1))
    rw [hdet] at he
    exact Int.not_even_one he
  set m : ℤ := (γ 1 1).natAbs + 1
  classical
  set j : ℤ := if Odd (γ 1 1) then 2 * m else 2 * m + 1
  have hmul : (γ * ModularGroup.T ^ j) 1 0 = γ 1 0 ∧
      (γ * ModularGroup.T ^ j) 1 1 = γ 1 1 + j * γ 1 0 :=
    ⟨by simp [Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_T_zpow],
      by simp [Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_T_zpow]; ring⟩
  refine ⟨j, hmul.1 ▸ hc, ?_, ?_, ?_, ?_⟩
  · rw [hmul.2]
    have h1 : (γ 1 1).natAbs + 1 ≤ j := by dsimp only [j, m]; split_ifs <;> omega
    have h2 : -(γ 1 1) ≤ (γ 1 1).natAbs := by omega
    nlinarith
  · rw [hmul.2]
    dsimp only [j]
    by_cases hd : Odd (γ 1 1)
    · rw [ite_eq_left hd]; obtain ⟨t, ht⟩ := hd; exact ⟨t + m * γ 1 0, by linear_combination ht⟩
    · rw [ite_eq_right hd]
      exact (Int.not_odd_iff_even.mp hd).add_odd
        ((show Odd (2 * m + 1) from ⟨m, rfl⟩).mul (hpar.resolve_left hd))
  · rw [mem_Gamma0_iff_dvd, hmul.1]; exact mem_Gamma0_iff_dvd.mp hγ
  · rw [hmul.2]; obtain ⟨t, ht⟩ := mem_Gamma0_iff_dvd.mp hγ; rw [ht]; push_cast; simp

private lemma etaQuotient_slash_Gamma0_kronecker_sq {r : ℕ → ℤ} {N : ℕ} {k D₀ : ℤ} {u : ℕ}
    (hN : ModularForm.IsNewmanEtaQuotient r N k)
    (hD₀_mod : D₀ ≡ 0 [ZMOD 4] ∨ D₀ ≡ 1 [ZMOD 4]) (hD₀_ne : D₀ ≠ -1)
    (hD₀N : D₀ ∣ (N : ℤ)) (hu_ne : u ≠ 0) (huN : u ∣ N)
    (hdisc : ModularForm.etaQuotientDisc r N k = D₀ * (u : ℤ) ^ 2)
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) :
    (ModularForm.etaQuotient r N ∣[k] γ) =
      (TauCeti.kroneckerSym D₀ (γ 1 1) : ℂ) • ModularForm.etaQuotient r N := by
  have hprod_pos : 0 < ∏ d ∈ N.divisors, if r d % 2 = 1 then (d : ℤ) else 1 := by
    refine Finset.prod_pos fun d hd ↦ ?_
    split_ifs
    · exact Int.natCast_pos.mpr (Nat.pos_of_mem_divisors hd)
    · exact one_pos
  have hu2_pos : (0 : ℤ) < (u : ℤ) ^ 2 := pow_pos (Int.natCast_pos.mpr (Nat.pos_of_ne_zero hu_ne)) 2
  have hD₀_sign : TauCeti.kroneckerSym D₀ (-1) = (-1 : ℤ) ^ k.natAbs := by
    rw [TauCeti.kroneckerSym_neg_one_right]
    have hdeq : D₀ * (u : ℤ) ^ 2 = (-1 : ℤ) ^ k.natAbs *
        ∏ d ∈ N.divisors, if r d % 2 = 1 then (d : ℤ) else 1 := by
      rw [← ModularForm.etaQuotientDisc_def, hdisc]
    rcases Int.even_or_odd k with hk | hk
    · have he : Even k.natAbs := Int.natAbs_even.mpr hk
      rw [he.neg_one_pow, one_mul] at hdeq
      have hpos : 0 < D₀ := by nlinarith
      rw [he.neg_one_pow, ite_eq_right hpos.not_gt]
    · have ho : Odd k.natAbs := Int.natAbs_odd.mpr hk
      rw [ho.neg_one_pow, neg_one_mul] at hdeq
      have hneg : D₀ < 0 := by nlinarith
      rw [ho.neg_one_pow, ite_eq_left hneg]
  have hD₀_neg_one_zpow : ((-1 : ℂ) ^ k) = (TauCeti.kroneckerSym D₀ (-1) : ℂ) := by
    rw [hD₀_sign]
    rcases Int.even_or_odd k with hk | hk
    · rw [hk.neg_one_zpow, (Int.natAbs_even.mpr hk).neg_one_pow, Int.cast_one]
    · rw [hk.neg_one_zpow, (Int.natAbs_odd.mpr hk).neg_one_pow, Int.cast_neg, Int.cast_one]
  have hTj (j : ℤ) :
      (ModularForm.etaQuotient r N ∣[k] (ModularGroup.T ^ j)) = ModularForm.etaQuotient r N :=
    TauCeti.ModularForm.SL_slash_zpow_eq_self_of_slash_eq (ModularForm.etaQuotient_slash_T hN) j
  have hpos_case (A : SL(2, ℤ)) (hA : A ∈ Gamma0 N) (hcA : 0 < A 1 0) :
      (ModularForm.etaQuotient r N ∣[k] A) =
        (TauCeti.kroneckerSym D₀ (A 1 1) : ℂ) • ModularForm.etaQuotient r N := by
    obtain ⟨j, hc', hd_pos', hd_odd', hA', hmodN⟩ := exists_right_shift_pos_odd_d hA hcA
    have hslash := ModularForm.etaQuotient_slash_of_pos_odd_d hN hA' hc' hd_pos' hd_odd'
    have hcop_u : (u : ℤ).gcd ((A * ModularGroup.T ^ j) 1 1) = 1 :=
      Int.isCoprime_iff_gcd_eq_one.mp
        (isCoprime_dvd_gamma0_one_one (Int.natCast_dvd_natCast.mpr huN) hA')
    have hkron_eq :
        jacobiSym (ModularForm.etaQuotientDisc r N k) ((A * ModularGroup.T ^ j) 1 1).natAbs =
          TauCeti.kroneckerSym D₀ (A 1 1) := by
      rw [← TauCeti.kroneckerSym_eq_jacobiSym _ (Int.natAbs_odd.mpr hd_odd'),
        Int.natAbs_of_nonneg hd_pos'.le, hdisc,
        TauCeti.kroneckerSym_mul_sq (Int.natCast_ne_zero.mpr hu_ne) hcop_u]
      refine TauCeti.kroneckerSym_mod_right' hD₀_mod (Int.modEq_iff_dvd.mpr ?_)
      have hN_dvd : (N : ℤ) ∣ A 1 1 - (A * ModularGroup.T ^ j) 1 1 :=
        Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ _).mp hmodN.symm).symm
      exact hD₀N.trans hN_dvd
    rw [hkron_eq] at hslash
    calc ModularForm.etaQuotient r N ∣[k] A
        = (ModularForm.etaQuotient r N ∣[k] (A * ModularGroup.T ^ j)) ∣[k]
            (ModularGroup.T ^ (-j)) := by
          rw [← SlashAction.slash_mul, mul_assoc, ← _root_.zpow_add, add_neg_cancel, zpow_zero,
            mul_one]
      _ = ((TauCeti.kroneckerSym D₀ (A 1 1) : ℂ) • ModularForm.etaQuotient r N) ∣[k]
            (ModularGroup.T ^ (-j)) := by rw [hslash]
      _ = (TauCeti.kroneckerSym D₀ (A 1 1) : ℂ) • ModularForm.etaQuotient r N := by
          rw [ModularForm.SL_smul_slash, hTj (-j)]
  rcases lt_trichotomy (γ 1 0) 0 with hc | hc | hc
  · have hpos := hpos_case (-γ)
      (by rw [mem_Gamma0_iff_dvd]; simpa using (mem_Gamma0_iff_dvd.mp hγ).neg_right)
      (by simpa using neg_pos.mpr hc)
    rw [TauCeti.ModularForm.SL_slash_neg] at hpos
    have hkd : TauCeti.kroneckerSym D₀ ((-γ) 1 1) =
        TauCeti.kroneckerSym D₀ (-1) * TauCeti.kroneckerSym D₀ (γ 1 1) := by
      have : (-γ) 1 1 = (-1) * γ 1 1 := by simp
      rw [this, TauCeti.kroneckerSym_mul_right_of_ne_neg_one hD₀_ne]
    rw [hkd, Int.cast_mul, ← hD₀_neg_one_zpow, mul_smul] at hpos
    exact (smul_right_inj (zpow_ne_zero k (by norm_num : (-1 : ℂ) ≠ 0))).mp hpos
  · rcases TauCeti.ModularGroup.eq_T_zpow_or_eq_neg_T_zpow_of_c_eq_zero hc with h | h
    · have h11 : γ 1 1 = 1 := by rw [h]; simp [ModularGroup.coe_T_zpow]
      rw [h11, TauCeti.kroneckerSym_one_right, Int.cast_one, one_smul, h]; exact hTj _
    · have h11 : γ 1 1 = -1 := by rw [h]; simp [ModularGroup.coe_T_zpow]
      rw [h11, ← hD₀_neg_one_zpow, h, TauCeti.ModularForm.SL_slash_neg, hTj]
  · exact hpos_case γ hγ hc

/-! ### Part 3: Bundled `ModularForm` Constructors on Levels `10` and `14` -/

/-- Construct a weight-`k` modular form on `Γ₀(10)` from a level-10 Newman eta-quotient. -/
@[expose] noncomputable def etaQuotFormGamma0_10 (r : Fin 4 → ℤ) (k : ℤ)
    (hN : ModularForm.IsNewmanEtaQuotient (etaExp d10Vec r) 10 k)
    (hsq : IsSquare (ModularForm.etaQuotientDisc (etaExp d10Vec r) 10 k))
    (hlig : ∀ c ∈ (10 : ℕ).divisors, 0 ≤ ModularForm.ligozatCuspOrder (etaExp d10Vec r) 10 c) :
    ModularForm ((Gamma0 10).map (mapGL ℝ)) k where
  toFun := ModularForm.etaQuotient (etaExp d10Vec r) 10
  slash_action_eq' _ hγ := by
    obtain ⟨γ, hg, rfl⟩ := hγ
    exact ModularForm.etaQuotient_slash_Gamma0_of_isSquare hN hsq hg
  holo' := ModularForm.etaQuotient_mdifferentiable (etaExp d10Vec r) 10
  bdd_at_cusps' {c} hc := by
    have : (Gamma0 10).FiniteIndex := CongruenceSubgroup.instFiniteIndexGamma0 10
    have hcSL : IsCusp c 𝒮ℒ :=
      (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z ((Gamma0 10).map (mapGL ℝ))).mp hc
    exact ModularForm.etaQuotient_isBoundedAt_cusps hN.sum_eq hlig hcSL

@[simp] lemma coe_etaQuotFormGamma0_10 {r k hN hsq hlig} :
    ⇑(etaQuotFormGamma0_10 r k hN hsq hlig) = ModularForm.etaQuotient (etaExp d10Vec r) 10 := rfl

/-- Construct a weight-`k` modular form on `GammaChi5` from a level-10 `χ₅` eta-quotient. -/
@[expose] noncomputable def etaQuotFormGammaChi5 (r : Fin 4 → ℤ) (k : ℤ)
    (hN : ModularForm.IsNewmanEtaQuotient (etaExp d10Vec r) 10 k)
    (u : ℕ) (hu_ne : u ≠ 0) (huN : u ∣ 10)
    (hdisc : ModularForm.etaQuotientDisc (etaExp d10Vec r) 10 k = 5 * (u : ℤ) ^ 2)
    (hlig : ∀ c ∈ (10 : ℕ).divisors, 0 ≤ ModularForm.ligozatCuspOrder (etaExp d10Vec r) 10 c) :
    ModularForm (GammaChi5.map (mapGL ℝ)) k where
  toFun := ModularForm.etaQuotient (etaExp d10Vec r) 10
  slash_action_eq' _ hγ := by
    obtain ⟨γ, ⟨hg0, hchi⟩, rfl⟩ := hγ
    have hs := etaQuotient_slash_Gamma0_kronecker_sq hN (by decide) (by decide) (by decide)
      hu_ne huN hdisc hg0
    have hk : TauCeti.kroneckerSym 5 (γ 1 1) = 1 :=
      (chi5Hom_val hg0).symm.trans (congrArg Units.val hchi)
    rw [hk, Int.cast_one, one_smul] at hs
    change ModularForm.etaQuotient (etaExp d10Vec r) 10 ∣[k] γ = _
    exact hs
  holo' := ModularForm.etaQuotient_mdifferentiable (etaExp d10Vec r) 10
  bdd_at_cusps' {c} hc :=
    ModularForm.etaQuotient_isBoundedAt_cusps hN.sum_eq hlig
      ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z (GammaChi5.map (mapGL ℝ))).mp hc)

@[simp] lemma coe_etaQuotFormGammaChi5 {r k hN u hu_ne huN hdisc hlig} :
    ⇑(etaQuotFormGammaChi5 r k hN u hu_ne huN hdisc hlig) =
      ModularForm.etaQuotient (etaExp d10Vec r) 10 := rfl

private lemma etaQuotU5_slash_action (r : Fin 4 → ℤ) (k : ℤ)
    (hN : ModularForm.IsNewmanEtaQuotient (etaExp d10Vec r) 10 k)
    (u : ℕ) (hu_ne : u ≠ 0) (huN : u ∣ 10)
    (hdisc : ModularForm.etaQuotientDisc (etaExp d10Vec r) 10 k = 5 * (u : ℤ) ^ 2)
    {x : GL (Fin 2) ℝ} (hx : x ∈ GammaChi5.map (mapGL ℝ)) :
    (HeckeRing.GL2.heckeSlashUpperTri k 5 (ModularForm.etaQuotient (etaExp d10Vec r) 10)) ∣[k] x =
      HeckeRing.GL2.heckeSlashUpperTri k 5 (ModularForm.etaQuotient (etaExp d10Vec r) 10) := by
  obtain ⟨γ, ⟨hγ0, hchi⟩, rfl⟩ := hx
  rw [← ModularForm.rat_slash_mapGL]
  have hU := HeckeRing.GL2.heckeSlashUpperTri_slash_mapGL_of_mem_Gamma0
    (f := ModularForm.etaQuotient (etaExp d10Vec r) 10) (u := 1) k (by decide : 5 ∣ 10)
    hγ0 fun δ hδ hdd ↦ by
      rw [ModularForm.rat_slash_mapGL]
      change ModularForm.etaQuotient (etaExp d10Vec r) 10 ∣[k] (δ : SL(2, ℤ)) =
        (1 : ℂ) • ModularForm.etaQuotient (etaExp d10Vec r) 10
      rw [etaQuotient_slash_Gamma0_kronecker_sq hN (by decide) (by decide) (by decide)
        hu_ne huN hdisc hδ]
      have hmod : δ 1 1 % 5 = γ 1 1 % 5 :=
        Int.modEq_iff_dvd.mpr ((by decide : (5 : ℤ) ∣ 10).trans
          (Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ _).mp hdd)))
      have hk : TauCeti.kroneckerSym 5 (δ 1 1) = 1 :=
        (TauCeti.kroneckerSym_mod_right' (by decide) hmod).trans
          ((chi5Hom_val hγ0).symm.trans (congrArg Units.val hchi))
      rw [hk, Int.cast_one]
  simpa only [one_smul] using hU

private lemma etaQuotU5_holo (r : Fin 4 → ℤ) (k : ℤ) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ)
      (HeckeRing.GL2.heckeSlashUpperTri k 5 (ModularForm.etaQuotient (etaExp d10Vec r) 10)) :=
  HeckeRing.GL2.mdifferentiable_heckeSlashUpperTri k 5
    (ModularForm.etaQuotient_mdifferentiable (etaExp d10Vec r) 10)

private lemma etaQuotU5_bdd (r : Fin 4 → ℤ) (k : ℤ)
    (hN : ModularForm.IsNewmanEtaQuotient (etaExp d10Vec r) 10 k)
    (hlig : ∀ c ∈ (10 : ℕ).divisors, 0 ≤ ModularForm.ligozatCuspOrder (etaExp d10Vec r) 10 c)
    {c : OnePoint ℝ} (hc : IsCusp c (GammaChi5.map (mapGL ℝ))) :
    c.IsBoundedAt
      (HeckeRing.GL2.heckeSlashUpperTri k 5 (ModularForm.etaQuotient (etaExp d10Vec r) 10)) k :=
  HeckeRing.GL2.isBoundedAt_heckeSlashUpperTri k 5
    (fun _ hc' ↦ ModularForm.etaQuotient_isBoundedAt_cusps hN.sum_eq hlig
      ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z (GammaChi5.map (mapGL ℝ))).mp hc')) hc

/-- Image of a level-10 `GammaChi5` eta-quotient under `U₅`, bundled on `GammaChi5`. -/
@[expose] noncomputable def etaQuotU5FormGammaChi5 (r : Fin 4 → ℤ) (k : ℤ)
    (hN : ModularForm.IsNewmanEtaQuotient (etaExp d10Vec r) 10 k)
    (u : ℕ) (hu_ne : u ≠ 0) (huN : u ∣ 10)
    (hdisc : ModularForm.etaQuotientDisc (etaExp d10Vec r) 10 k = 5 * (u : ℤ) ^ 2)
    (hlig : ∀ c ∈ (10 : ℕ).divisors, 0 ≤ ModularForm.ligozatCuspOrder (etaExp d10Vec r) 10 c) :
    ModularForm (GammaChi5.map (mapGL ℝ)) k where
  toFun := HeckeRing.GL2.heckeSlashUpperTri k 5 (ModularForm.etaQuotient (etaExp d10Vec r) 10)
  slash_action_eq' _ hγ := by exact etaQuotU5_slash_action r k hN u hu_ne huN hdisc hγ
  holo' := by exact etaQuotU5_holo r k
  bdd_at_cusps' hc := by exact etaQuotU5_bdd r k hN hlig hc

@[simp] lemma coe_etaQuotU5FormGammaChi5 {r k hN u hu_ne huN hdisc hlig} :
    ⇑(etaQuotU5FormGammaChi5 r k hN u hu_ne huN hdisc hlig) =
      HeckeRing.GL2.heckeSlashUpperTri k 5 (ModularForm.etaQuotient (etaExp d10Vec r) 10) := rfl

/-- Construct a weight-`k` modular form on `Γ₀(14)` from a level-14 Newman eta-quotient. -/
@[expose] noncomputable def etaQuotFormGamma0_14 (r : Fin 4 → ℤ) (k : ℤ)
    (hN : ModularForm.IsNewmanEtaQuotient (etaExp d14Vec r) 14 k)
    (hsq : IsSquare (ModularForm.etaQuotientDisc (etaExp d14Vec r) 14 k))
    (hlig : ∀ c ∈ (14 : ℕ).divisors, 0 ≤ ModularForm.ligozatCuspOrder (etaExp d14Vec r) 14 c) :
    ModularForm ((Gamma0 14).map (mapGL ℝ)) k where
  toFun := ModularForm.etaQuotient (etaExp d14Vec r) 14
  slash_action_eq' _ hγ := by
    obtain ⟨γ, hg, rfl⟩ := hγ
    exact ModularForm.etaQuotient_slash_Gamma0_of_isSquare hN hsq hg
  holo' := ModularForm.etaQuotient_mdifferentiable (etaExp d14Vec r) 14
  bdd_at_cusps' {c} hc := by
    have : (Gamma0 14).FiniteIndex := CongruenceSubgroup.instFiniteIndexGamma0 14
    exact ModularForm.etaQuotient_isBoundedAt_cusps hN.sum_eq hlig
      ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z ((Gamma0 14).map (mapGL ℝ))).mp hc)

@[simp] lemma coe_etaQuotFormGamma0_14 {r k hN hsq hlig} :
    ⇑(etaQuotFormGamma0_14 r k hN hsq hlig) = ModularForm.etaQuotient (etaExp d14Vec r) 14 := rfl

/-- Construct a weight-`k` modular form on `GammaChi7` from a level-14 `χ₇` eta-quotient. -/
@[expose] noncomputable def etaQuotFormGammaChi7 (r : Fin 4 → ℤ) (k : ℤ)
    (hN : ModularForm.IsNewmanEtaQuotient (etaExp d14Vec r) 14 k)
    (u : ℕ) (hu_ne : u ≠ 0) (huN : u ∣ 14)
    (hdisc : ModularForm.etaQuotientDisc (etaExp d14Vec r) 14 k = (-7) * (u : ℤ) ^ 2)
    (hlig : ∀ c ∈ (14 : ℕ).divisors, 0 ≤ ModularForm.ligozatCuspOrder (etaExp d14Vec r) 14 c) :
    ModularForm (GammaChi7.map (mapGL ℝ)) k where
  toFun := ModularForm.etaQuotient (etaExp d14Vec r) 14
  slash_action_eq' _ hγ := by
    obtain ⟨γ, ⟨hg0, hchi⟩, rfl⟩ := hγ
    have hs := etaQuotient_slash_Gamma0_kronecker_sq hN (by decide) (by decide) (by decide)
      hu_ne huN hdisc hg0
    have hk : TauCeti.kroneckerSym (-7) (γ 1 1) = 1 :=
      (chi7Hom_val hg0).symm.trans (congrArg Units.val hchi)
    rw [hk, Int.cast_one, one_smul] at hs
    change ModularForm.etaQuotient (etaExp d14Vec r) 14 ∣[k] γ = _
    exact hs
  holo' := ModularForm.etaQuotient_mdifferentiable (etaExp d14Vec r) 14
  bdd_at_cusps' {c} hc :=
    ModularForm.etaQuotient_isBoundedAt_cusps hN.sum_eq hlig
      ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z (GammaChi7.map (mapGL ℝ))).mp hc)

@[simp] lemma coe_etaQuotFormGammaChi7 {r k hN u hu_ne huN hdisc hlig} :
    ⇑(etaQuotFormGammaChi7 r k hN u hu_ne huN hdisc hlig) =
      ModularForm.etaQuotient (etaExp d14Vec r) 14 := rfl

private lemma etaQuotU7_slash_action (r : Fin 4 → ℤ) (k : ℤ)
    (hN : ModularForm.IsNewmanEtaQuotient (etaExp d14Vec r) 14 k)
    (u : ℕ) (hu_ne : u ≠ 0) (huN : u ∣ 14)
    (hdisc : ModularForm.etaQuotientDisc (etaExp d14Vec r) 14 k = (-7) * (u : ℤ) ^ 2)
    {x : GL (Fin 2) ℝ} (hx : x ∈ GammaChi7.map (mapGL ℝ)) :
    (HeckeRing.GL2.heckeSlashUpperTri k 7 (ModularForm.etaQuotient (etaExp d14Vec r) 14)) ∣[k] x =
      HeckeRing.GL2.heckeSlashUpperTri k 7 (ModularForm.etaQuotient (etaExp d14Vec r) 14) := by
  obtain ⟨γ, ⟨hγ0, hchi⟩, rfl⟩ := hx
  rw [← ModularForm.rat_slash_mapGL]
  have hU := HeckeRing.GL2.heckeSlashUpperTri_slash_mapGL_of_mem_Gamma0
    (f := ModularForm.etaQuotient (etaExp d14Vec r) 14) (u := 1) k (by decide : 7 ∣ 14)
    hγ0 fun δ hδ hdd ↦ by
      rw [ModularForm.rat_slash_mapGL]
      change ModularForm.etaQuotient (etaExp d14Vec r) 14 ∣[k] (δ : SL(2, ℤ)) =
        (1 : ℂ) • ModularForm.etaQuotient (etaExp d14Vec r) 14
      rw [etaQuotient_slash_Gamma0_kronecker_sq hN (by decide) (by decide) (by decide)
        hu_ne huN hdisc hδ]
      have hmod : δ 1 1 % (-7) = γ 1 1 % (-7) :=
        Int.modEq_iff_dvd.mpr ((by decide : (-7 : ℤ) ∣ 14).trans
          (Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ _).mp hdd)))
      have hk : TauCeti.kroneckerSym (-7) (δ 1 1) = 1 :=
        (TauCeti.kroneckerSym_mod_right' (by decide) hmod).trans
          ((chi7Hom_val hγ0).symm.trans (congrArg Units.val hchi))
      rw [hk, Int.cast_one]
  simpa only [one_smul] using hU

private lemma etaQuotU7_holo (r : Fin 4 → ℤ) (k : ℤ) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ)
      (HeckeRing.GL2.heckeSlashUpperTri k 7 (ModularForm.etaQuotient (etaExp d14Vec r) 14)) :=
  HeckeRing.GL2.mdifferentiable_heckeSlashUpperTri k 7
    (ModularForm.etaQuotient_mdifferentiable (etaExp d14Vec r) 14)

private lemma etaQuotU7_bdd (r : Fin 4 → ℤ) (k : ℤ)
    (hN : ModularForm.IsNewmanEtaQuotient (etaExp d14Vec r) 14 k)
    (hlig : ∀ c ∈ (14 : ℕ).divisors, 0 ≤ ModularForm.ligozatCuspOrder (etaExp d14Vec r) 14 c)
    {c : OnePoint ℝ} (hc : IsCusp c (GammaChi7.map (mapGL ℝ))) :
    c.IsBoundedAt
      (HeckeRing.GL2.heckeSlashUpperTri k 7 (ModularForm.etaQuotient (etaExp d14Vec r) 14)) k :=
  HeckeRing.GL2.isBoundedAt_heckeSlashUpperTri k 7
    (fun _ hc' ↦ ModularForm.etaQuotient_isBoundedAt_cusps hN.sum_eq hlig
      ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z (GammaChi7.map (mapGL ℝ))).mp hc')) hc

/-- Image of a level-14 `GammaChi7` eta-quotient under `U₇`, bundled on `GammaChi7`. -/
@[expose] noncomputable def etaQuotU7FormGammaChi7 (r : Fin 4 → ℤ) (k : ℤ)
    (hN : ModularForm.IsNewmanEtaQuotient (etaExp d14Vec r) 14 k)
    (u : ℕ) (hu_ne : u ≠ 0) (huN : u ∣ 14)
    (hdisc : ModularForm.etaQuotientDisc (etaExp d14Vec r) 14 k = (-7) * (u : ℤ) ^ 2)
    (hlig : ∀ c ∈ (14 : ℕ).divisors, 0 ≤ ModularForm.ligozatCuspOrder (etaExp d14Vec r) 14 c) :
    ModularForm (GammaChi7.map (mapGL ℝ)) k where
  toFun := HeckeRing.GL2.heckeSlashUpperTri k 7 (ModularForm.etaQuotient (etaExp d14Vec r) 14)
  slash_action_eq' _ hγ := by exact etaQuotU7_slash_action r k hN u hu_ne huN hdisc hγ
  holo' := by exact etaQuotU7_holo r k
  bdd_at_cusps' hc := by exact etaQuotU7_bdd r k hN hlig hc

@[simp] lemma coe_etaQuotU7FormGammaChi7 {r k hN u hu_ne huN hdisc hlig} :
    ⇑(etaQuotU7FormGammaChi7 r k hN u hu_ne huN hdisc hlig) =
      HeckeRing.GL2.heckeSlashUpperTri k 7 (ModularForm.etaQuotient (etaExp d14Vec r) 14) := rfl

private lemma etaQuotU7Mul_slash_action (r₁ r₂ : Fin 4 → ℤ) (k₁ k₂ : ℤ)
    (hN₁ : ModularForm.IsNewmanEtaQuotient (etaExp d14Vec r₁) 14 k₁)
    (hN₂ : ModularForm.IsNewmanEtaQuotient (etaExp d14Vec r₂) 14 k₂)
    (u₁ u₂ : ℕ) (hu₁_ne : u₁ ≠ 0) (hu₂_ne : u₂ ≠ 0) (hu₁N : u₁ ∣ 14) (hu₂N : u₂ ∣ 14)
    (hdisc₁ : ModularForm.etaQuotientDisc (etaExp d14Vec r₁) 14 k₁ = (-7) * (u₁ : ℤ) ^ 2)
    (hdisc₂ : ModularForm.etaQuotientDisc (etaExp d14Vec r₂) 14 k₂ = (-7) * (u₂ : ℤ) ^ 2)
    {x : GL (Fin 2) ℝ} (hx : x ∈ (Gamma0 14).map (mapGL ℝ)) :
    (HeckeRing.GL2.heckeSlashUpperTri k₁ 7 (ModularForm.etaQuotient (etaExp d14Vec r₁) 14) *
        ModularForm.etaQuotient (etaExp d14Vec r₂) 14) ∣[k₁ + k₂] x =
      HeckeRing.GL2.heckeSlashUpperTri k₁ 7 (ModularForm.etaQuotient (etaExp d14Vec r₁) 14) *
        ModularForm.etaQuotient (etaExp d14Vec r₂) 14 := by
  obtain ⟨γ, hγ0, rfl⟩ := hx
  have hs1 : HeckeRing.GL2.heckeSlashUpperTri k₁ 7
        (ModularForm.etaQuotient (etaExp d14Vec r₁) 14) ∣[k₁] mapGL ℝ γ =
      (TauCeti.kroneckerSym (-7) (γ 1 1) : ℂ) •
        HeckeRing.GL2.heckeSlashUpperTri k₁ 7
          (ModularForm.etaQuotient (etaExp d14Vec r₁) 14) := by
    rw [← ModularForm.rat_slash_mapGL]
    refine HeckeRing.GL2.heckeSlashUpperTri_slash_mapGL_of_mem_Gamma0 k₁ (by decide : 7 ∣ 14) hγ0
      fun δ hδ hdd ↦ ?_
    rw [ModularForm.rat_slash_mapGL]
    change ModularForm.etaQuotient (etaExp d14Vec r₁) 14 ∣[k₁] (δ : SL(2, ℤ)) =
      (TauCeti.kroneckerSym (-7) (γ 1 1) : ℂ) • ModularForm.etaQuotient (etaExp d14Vec r₁) 14
    rw [etaQuotient_slash_Gamma0_kronecker_sq hN₁ (by decide) (by decide) (by decide)
      hu₁_ne hu₁N hdisc₁ hδ]
    have hmod : δ 1 1 % (-7) = γ 1 1 % (-7) :=
      Int.modEq_iff_dvd.mpr ((by decide : (-7 : ℤ) ∣ 14).trans
        (Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ _).mp hdd)))
    rw [TauCeti.kroneckerSym_mod_right' (by decide) hmod]
  have hs2 : ModularForm.etaQuotient (etaExp d14Vec r₂) 14 ∣[k₂] mapGL ℝ γ =
      (TauCeti.kroneckerSym (-7) (γ 1 1) : ℂ) •
        ModularForm.etaQuotient (etaExp d14Vec r₂) 14 := by
    change ModularForm.etaQuotient (etaExp d14Vec r₂) 14 ∣[k₂] (γ : SL(2, ℤ)) = _
    exact etaQuotient_slash_Gamma0_kronecker_sq hN₂ (by decide) (by decide) (by decide)
      hu₂_ne hu₂N hdisc₂ hγ0
  have hmul : (HeckeRing.GL2.heckeSlashUpperTri k₁ 7
        (ModularForm.etaQuotient (etaExp d14Vec r₁) 14) *
        ModularForm.etaQuotient (etaExp d14Vec r₂) 14) ∣[k₁ + k₂] mapGL ℝ γ =
      (HeckeRing.GL2.heckeSlashUpperTri k₁ 7
        (ModularForm.etaQuotient (etaExp d14Vec r₁) 14) ∣[k₁] mapGL ℝ γ) *
        (ModularForm.etaQuotient (etaExp d14Vec r₂) 14 ∣[k₂] mapGL ℝ γ) := by
    ext τ
    change ((HeckeRing.GL2.heckeSlashUpperTri k₁ 7
        (ModularForm.etaQuotient (etaExp d14Vec r₁) 14) *
        ModularForm.etaQuotient (etaExp d14Vec r₂) 14) ∣[k₁ + k₂] (γ : SL(2, ℤ))) τ =
      (HeckeRing.GL2.heckeSlashUpperTri k₁ 7
        (ModularForm.etaQuotient (etaExp d14Vec r₁) 14) ∣[k₁] (γ : SL(2, ℤ))) τ *
        (ModularForm.etaQuotient (etaExp d14Vec r₂) 14 ∣[k₂] (γ : SL(2, ℤ))) τ
    simp only [ModularForm.SL_slash_apply, Pi.mul_apply, neg_add_rev]
    rw [show -k₂ + -k₁ = (-k₁) + (-k₂) by ring, zpow_add₀ (denom_ne_zero γ τ)]; ring
  have hsq : (TauCeti.kroneckerSym (-7) (γ 1 1) : ℂ) *
      (TauCeti.kroneckerSym (-7) (γ 1 1) : ℂ) = 1 := by
    exact_mod_cast kroneckerSym_gamma0_sq (by decide : (-7 : ℤ) ∣ 14) hγ0
  rw [hmul, hs1, hs2, smul_mul_assoc, mul_smul_comm, smul_smul, hsq, one_smul]

private lemma etaQuotU7Mul_holo (r₁ r₂ : Fin 4 → ℤ) (k₁ : ℤ) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ)
      (HeckeRing.GL2.heckeSlashUpperTri k₁ 7 (ModularForm.etaQuotient (etaExp d14Vec r₁) 14) *
        ModularForm.etaQuotient (etaExp d14Vec r₂) 14) :=
  (HeckeRing.GL2.mdifferentiable_heckeSlashUpperTri k₁ 7
    (ModularForm.etaQuotient_mdifferentiable (etaExp d14Vec r₁) 14)).mul
    (ModularForm.etaQuotient_mdifferentiable (etaExp d14Vec r₂) 14)

private lemma etaQuotU7Mul_bdd (r₁ r₂ : Fin 4 → ℤ) (k₁ k₂ : ℤ)
    (hN₁ : ModularForm.IsNewmanEtaQuotient (etaExp d14Vec r₁) 14 k₁)
    (hN₂ : ModularForm.IsNewmanEtaQuotient (etaExp d14Vec r₂) 14 k₂)
    (hlig₁ : ∀ c ∈ (14 : ℕ).divisors, 0 ≤ ModularForm.ligozatCuspOrder (etaExp d14Vec r₁) 14 c)
    (hlig₂ : ∀ c ∈ (14 : ℕ).divisors, 0 ≤ ModularForm.ligozatCuspOrder (etaExp d14Vec r₂) 14 c)
    {c : OnePoint ℝ} (hc : IsCusp c ((Gamma0 14).map (mapGL ℝ))) :
    c.IsBoundedAt
      (HeckeRing.GL2.heckeSlashUpperTri k₁ 7 (ModularForm.etaQuotient (etaExp d14Vec r₁) 14) *
        ModularForm.etaQuotient (etaExp d14Vec r₂) 14) (k₁ + k₂) := by
  have : (Gamma0 14).FiniteIndex := CongruenceSubgroup.instFiniteIndexGamma0 14
  have hcSL : IsCusp c 𝒮ℒ :=
    (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z ((Gamma0 14).map (mapGL ℝ))).mp hc
  have h1 := HeckeRing.GL2.isBoundedAt_heckeSlashUpperTri k₁ 7
    (fun _ hc' ↦ ModularForm.etaQuotient_isBoundedAt_cusps hN₁.sum_eq hlig₁
      ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z ((Gamma0 14).map (mapGL ℝ))).mp hc')) hc
  have h2 := ModularForm.etaQuotient_isBoundedAt_cusps hN₂.sum_eq hlig₂ hcSL
  rw [OnePoint.isBoundedAt_iff_forall_SL2Z hcSL] at h1 h2 ⊢
  intro γ hγ
  have hslash : ((HeckeRing.GL2.heckeSlashUpperTri k₁ 7
        (ModularForm.etaQuotient (etaExp d14Vec r₁) 14) *
        ModularForm.etaQuotient (etaExp d14Vec r₂) 14) ∣[k₁ + k₂] γ) =
      (HeckeRing.GL2.heckeSlashUpperTri k₁ 7
        (ModularForm.etaQuotient (etaExp d14Vec r₁) 14) ∣[k₁] γ) *
        (ModularForm.etaQuotient (etaExp d14Vec r₂) 14 ∣[k₂] γ) := by
    ext τ; simp only [ModularForm.SL_slash_apply, Pi.mul_apply, neg_add_rev]
    rw [show -k₂ + -k₁ = (-k₁) + (-k₂) by ring, zpow_add₀ (denom_ne_zero γ τ)]; ring
  rw [hslash]; exact (h1 γ hγ).mul (h2 γ hγ)

/-- Product of `U₇` of a `χ₇`-nebentypus eta-quotient and a second `χ₇`-nebentypus eta-quotient,
yielding a modular form on `Γ₀(14)` of weight `k₁ + k₂`. -/
@[expose] noncomputable def etaQuotU7MulFormGamma0_14 (r₁ r₂ : Fin 4 → ℤ) (k₁ k₂ : ℤ)
    (hN₁ : ModularForm.IsNewmanEtaQuotient (etaExp d14Vec r₁) 14 k₁)
    (hN₂ : ModularForm.IsNewmanEtaQuotient (etaExp d14Vec r₂) 14 k₂)
    (u₁ u₂ : ℕ) (hu₁_ne : u₁ ≠ 0) (hu₂_ne : u₂ ≠ 0) (hu₁N : u₁ ∣ 14) (hu₂N : u₂ ∣ 14)
    (hdisc₁ : ModularForm.etaQuotientDisc (etaExp d14Vec r₁) 14 k₁ = (-7) * (u₁ : ℤ) ^ 2)
    (hdisc₂ : ModularForm.etaQuotientDisc (etaExp d14Vec r₂) 14 k₂ = (-7) * (u₂ : ℤ) ^ 2)
    (hlig₁ : ∀ c ∈ (14 : ℕ).divisors, 0 ≤ ModularForm.ligozatCuspOrder (etaExp d14Vec r₁) 14 c)
    (hlig₂ : ∀ c ∈ (14 : ℕ).divisors, 0 ≤ ModularForm.ligozatCuspOrder (etaExp d14Vec r₂) 14 c) :
    ModularForm ((Gamma0 14).map (mapGL ℝ)) (k₁ + k₂) where
  toFun := HeckeRing.GL2.heckeSlashUpperTri k₁ 7 (ModularForm.etaQuotient (etaExp d14Vec r₁) 14) *
    ModularForm.etaQuotient (etaExp d14Vec r₂) 14
  slash_action_eq' _ hγ := by
    exact etaQuotU7Mul_slash_action r₁ r₂ k₁ k₂ hN₁ hN₂ u₁ u₂ hu₁_ne hu₂_ne hu₁N hu₂N
      hdisc₁ hdisc₂ hγ
  holo' := by exact etaQuotU7Mul_holo r₁ r₂ k₁
  bdd_at_cusps' hc := by exact etaQuotU7Mul_bdd r₁ r₂ k₁ k₂ hN₁ hN₂ hlig₁ hlig₂ hc

@[simp] lemma coe_etaQuotU7MulFormGamma0_14
    {r₁ r₂ k₁ k₂ hN₁ hN₂ u₁ u₂ hu₁_ne hu₂_ne hu₁N hu₂N hdisc₁ hdisc₂ hlig₁ hlig₂} :
    ⇑(etaQuotU7MulFormGamma0_14 r₁ r₂ k₁ k₂ hN₁ hN₂ u₁ u₂ hu₁_ne hu₂_ne hu₁N hu₂N
        hdisc₁ hdisc₂ hlig₁ hlig₂) =
      HeckeRing.GL2.heckeSlashUpperTri k₁ 7 (ModularForm.etaQuotient (etaExp d14Vec r₁) 14) *
        ModularForm.etaQuotient (etaExp d14Vec r₂) 14 := rfl

end Papers.arxiv_2505_19991

end
