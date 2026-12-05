module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I.D. Shkredov, "On common energies and
   sumsets II", arXiv:2502.20702, https://arxiv.org/abs/2502.20702, DOI:
   https://doi.org/10.1016/j.disc.2026.115296. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.CommonEnergy
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Combinatorics.Additive.SchoenBSG

/-!
# Introductory Energy Criteria and Common Energy Ratio Chains

Formalization of the introductory criteria and common energy ratio inequalities from
`main.tex` (Sections 1–2):

1. The common energy ratio ordering chain
   `disjointAddCommonEnergyRatio A ≤ addCommonEnergyRatio A 2 ≤ addCommonEnergyRatio A T ≤ σ[A]`
   for `2 ≤ T`, together with a strict-separation witness on `{0, 1, 2} : Finset ℤ`.
2. Polynomial Balog–Szemerédi–Gowers criterion
(`Papers.arxiv_2502_20702.balog_szemeredi_gowers_rpow_forward`,
   `Papers.arxiv_2502_20702.balog_szemeredi_gowers_rpow_backward`,
   `Papers.arxiv_2502_20702.balog_szemeredi_gowers_intr`) with
   explicit exponents `C₂ ≤ 8 * C₁` and `C₁ ≤ 5 * C₂`.
3. Shkredov's large-subset common energy criterion
(`Papers.arxiv_2502_20702.card_add_self_to_subset_energy`,
   `Papers.arxiv_2502_20702.addCommonEnergyRatio_two_le_of_card_add_self_le`,
   `Papers.arxiv_2502_20702.card_add_self_to_ratio_energy`,
   `Papers.arxiv_2502_20702.card_add_self_le_of_subset_energy`,
   `Papers.arxiv_2502_20702.addConst_le_poly_addCommonEnergyRatio_two`,
   `Papers.arxiv_2502_20702.addCommonEnergyRatio_two_poly_equiv_addConst`,
   `Papers.arxiv_2502_20702.shkredov_common_energy_criterion`)
   proving polynomial equivalence between `σ[A]` and `addCommonEnergyRatio A 2` under standard Lean
   axioms.
4. Source erratum counterexamples (`Papers.arxiv_2502_20702.erratum_sh_pre_intr_zmod3`,
   `Papers.arxiv_2502_20702.erratum_sh_pre_intr_pair_int`) and concrete witnesses on `ℤ`.

## Main declarations

* `Papers.arxiv_2502_20702.addCommonEnergyRatio_chain`: monotonicity chain from
  `disjointAddCommonEnergyRatio A`
  through `addCommonEnergyRatio A 2` and `addCommonEnergyRatio A T` (`2 ≤ T`) to `(σ[A] : ℝ)`.
* `Papers.arxiv_2502_20702.balog_szemeredi_gowers_rpow_forward`,
  `Papers.arxiv_2502_20702.balog_szemeredi_gowers_rpow_backward`,
  `Papers.arxiv_2502_20702.balog_szemeredi_gowers_intr`: quantitative and uniform
  Balog–Szemerédi–Gowers
  `K ^ C` equivalences for sumsets.
* `Papers.arxiv_2502_20702.card_add_self_to_subset_energy`,
  `Papers.arxiv_2502_20702.addCommonEnergyRatio_two_le_of_card_add_self_le`,
  `Papers.arxiv_2502_20702.card_add_self_to_ratio_energy`,
  `Papers.arxiv_2502_20702.card_add_self_le_of_subset_energy`: forward and converse large-subset
  common energy
  bounds relating `#(A + A) / #A` and `E[X, Y]` for `#A / 2 ≤ #X`.
* `Papers.arxiv_2502_20702.addConst_le_poly_addCommonEnergyRatio_two`,
  `Papers.arxiv_2502_20702.addCommonEnergyRatio_two_poly_equiv_addConst`,
  `Papers.arxiv_2502_20702.shkredov_common_energy_criterion`: polynomial equivalence between
  `σ[A]` and
  `addCommonEnergyRatio A 2`, and the repaired uniform equivalence matching the introduction.
* `Papers.arxiv_2502_20702.erratum_sh_pre_intr_zmod3`,
  `Papers.arxiv_2502_20702.erratum_sh_pre_intr_pair_int`: disproofs showing
  that the omitted constant `c₂ < 1` in the introduction criterion cannot be dropped at `K = 1`.
* `Papers.arxiv_2502_20702.addCommonEnergyRatio_chain_witness_int`,
  `Papers.arxiv_2502_20702.balog_szemeredi_gowers_intr_witness_int`,
  `Papers.arxiv_2502_20702.shkredov_common_energy_criterion_witness_int`: concrete non-vacuity
  witnesses on `ℤ`.

## Source correspondence

* `main.tex` (Sections `\label{sec:intr}` and `\label{sec:def}`):
  - `\label{def:A+B_intr}`: pointwise `HAdd.hAdd` on `Finset`.
  - `\label{def:common_energy_intr}`: `Finset.addEnergy` (`E[A, B]`).
  - `\label{f:energy_CS}`: `Finset.le_card_add_mul_addEnergy`.
  - `\label{def:doubling}`: `Finset.addConst` (`σ[A]`).
  - `\label{f:Pl-R}`: `Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add`.
  - `\label{sec:def}` (`\mathcal{E}_T[A]`, `\mathcal{E}_*[A]`, and chain for `T ≥ 2`):
    `Finset.addCommonEnergyRatio`, `Finset.disjointAddCommonEnergyRatio`,
    `Papers.arxiv_2502_20702.addCommonEnergyRatio_chain`,
    `Papers.arxiv_2502_20702.addCommonEnergyRatio_chain_witness_int`.
  - `\label{t:BSzG_intr}`:
    `Papers.arxiv_2502_20702.balog_szemeredi_gowers_rpow_forward`,
    `Papers.arxiv_2502_20702.balog_szemeredi_gowers_rpow_backward`,
    `Papers.arxiv_2502_20702.balog_szemeredi_gowers_intr`,
    `Papers.arxiv_2502_20702.balog_szemeredi_gowers_intr_witness_int`.
  - `\label{t:sh_pre_intr}` (`\label{eq:intr}` and Section 2 `\mathcal{D}[A]`–`\mathcal{E}_2[A]`
    equivalence): `Papers.arxiv_2502_20702.card_add_self_to_subset_energy`,
    `Papers.arxiv_2502_20702.addCommonEnergyRatio_two_le_of_card_add_self_le`,
    `Papers.arxiv_2502_20702.card_add_self_to_ratio_energy`,
    `Papers.arxiv_2502_20702.card_add_self_le_of_subset_energy`,
    `Papers.arxiv_2502_20702.addConst_le_poly_addCommonEnergyRatio_two`,
    `Papers.arxiv_2502_20702.addCommonEnergyRatio_two_poly_equiv_addConst`,
    `Papers.arxiv_2502_20702.shkredov_common_energy_criterion`,
    `Papers.arxiv_2502_20702.shkredov_common_energy_criterion_witness_int`.

## Formalization Notes

1. In `\label{t:sh_pre_intr}`, the forward direction claims
   `#(A + A) ≤ c₁ * K ^ C₁ * #A` implies `E[X, Y] ≥ #X * #Y ^ 2 / K ^ C₂` for all
   `X, Y ⊆ A` with `#X ≥ #A / 2`, omitting the multiplicative constant `c₂ = (2 * c₁)⁻¹`
   (which cannot be absorbed into `K ^ C₂` when `K = 1`). Specifically:
   - Taking `A = univ : Finset (ZMod 3)`, `K = 1` (`#(A + A) = #A`), and `X = Y = {0, 1}` gives
     `#X ≥ #A / 2` and `E[X, Y] = 6 < 8 = #X * #Y ^ 2 / K ^ C₂` for all `C₁, C₂ : ℝ`
     (`Papers.arxiv_2502_20702.erratum_sh_pre_intr_zmod3`).
   - Even on `ℤ` with `A = {0, 1}`, `K = 1` (`#(A + A) = 3 ≤ 2 * #A`), `X = {0}`, `Y = {0, 1}`
     gives `E[X, Y] = 2 < 4 = #X * #Y ^ 2 / K ^ C₂` for all `C₁, C₂ : ℝ`
     (`Papers.arxiv_2502_20702.erratum_sh_pre_intr_pair_int`).
-/

@[expose] public section

open scoped Pointwise Combinatorics.Additive

namespace Papers.arxiv_2502_20702

open Finset

/-! ### 1. Common Energy Ratio Ordering Chain -/

section EnergyChain

/-- In an additive commutative group, for any `2 ≤ T`, the disjoint common energy ratio,
scale-`2` common energy ratio, scale-`T` common energy ratio, and doubling constant satisfy
`disjointAddCommonEnergyRatio A ≤ addCommonEnergyRatio A 2 ≤ addCommonEnergyRatio A T ≤ σ[A]`. -/
theorem addCommonEnergyRatio_chain {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) {T : ℝ} (hT : 2 ≤ T) :
    disjointAddCommonEnergyRatio A ≤ addCommonEnergyRatio A 2 ∧
      addCommonEnergyRatio A 2 ≤ addCommonEnergyRatio A T ∧
      addCommonEnergyRatio A T ≤ (σ[A] : ℝ) :=
  ⟨disjointAddCommonEnergyRatio_le_two A,
    addCommonEnergyRatio_mono (by norm_num) hT,
    addCommonEnergyRatio_le_addConst A T⟩

end EnergyChain

/-! ### 2. Polynomial Balog–Szemerédi–Gowers Criterion -/

section BalogSzemerediGowersIntr

/-- Forward polynomial Balog–Szemerédi–Gowers theorem for sumsets: if `0 < c₁`, `0 ≤ C₁`,
`1 ≤ K`, and `c₁ * (#A : ℝ) ^ 3 / K ^ C₁ ≤ (E[A] : ℝ)` in an additive commutative group, then
there exists `A' ⊆ A` with `#(A' + A') ≤ (4096 / c₁ ^ 4) ^ 2 * K ^ (8 * C₁) * #A` and
`(c₁ / 4) * (#A / K ^ (8 * C₁)) ≤ #A'`. -/
theorem balog_szemeredi_gowers_rpow_forward {c₁ C₁ : ℝ} (hc₁ : 0 < c₁) (hC₁ : 0 ≤ C₁)
    {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) {K : ℝ} (hK : 1 ≤ K)
    (hE : c₁ * (#A : ℝ) ^ 3 / K ^ C₁ ≤ (E[A] : ℝ)) :
    ∃ A' ⊆ A, (#(A' + A') : ℝ) ≤ (4096 / c₁ ^ 4) ^ 2 * K ^ (8 * C₁) * (#A : ℝ) ∧
      (c₁ / 4) * ((#A : ℝ) / K ^ (8 * C₁)) ≤ (#A' : ℝ) := by
  by_cases hAne : A.Nonempty
  · have hKpos : 0 < K := by linarith
    have hApos : (0 : ℝ) < #A := Nat.cast_pos.2 hAne.card_pos
    have hKC₁_pos : 0 < K ^ C₁ := Real.rpow_pos_of_pos hKpos C₁
    have hE_cube : (E[A] : ℝ) ≤ (#A : ℝ) ^ 3 := by
      exact_mod_cast addEnergy_self_le_card_cube A
    have hdiv_le : c₁ * (#A : ℝ) ^ 3 / K ^ C₁ ≤ (#A : ℝ) ^ 3 := hE.trans hE_cube
    have hc₁_le : c₁ ≤ K ^ C₁ := by
      have h1 : c₁ * (#A : ℝ) ^ 3 ≤ (#A : ℝ) ^ 3 * K ^ C₁ :=
        (div_le_iff₀ hKC₁_pos).1 hdiv_le
      have h2 : (#A : ℝ) ^ 3 * c₁ ≤ (#A : ℝ) ^ 3 * K ^ C₁ := by linarith
      exact le_of_mul_le_mul_left h2 (by positivity)
    let M : ℝ := K ^ C₁ / c₁
    have hM_ge1 : 1 ≤ M := (one_le_div hc₁).2 hc₁_le
    have hE_M : (#A : ℝ) ^ 3 / M ≤ (E[A] : ℝ) := by
      have hMeq : (#A : ℝ) ^ 3 / M = c₁ * (#A : ℝ) ^ 3 / K ^ C₁ := by
        dsimp [M]
        field_simp [hc₁.ne', hKC₁_pos.ne']
      rwa [hMeq]
    obtain ⟨A', hA'A, hA'_lb, hA'_ub⟩ :=
      schoen_balog_szemeredi_gowers_add hM_ge1 hAne hE_M
    have hK8 : (K ^ C₁) ^ 8 = K ^ (8 * C₁) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hKpos.le]
      congr 1
      ring
    have hK8pos : 0 < K ^ (8 * C₁) := Real.rpow_pos_of_pos hKpos (8 * C₁)
    have hK_mono : K ^ C₁ ≤ K ^ (8 * C₁) :=
      Real.rpow_le_rpow_of_exponent_le hK (by linarith)
    refine ⟨A', hA'A, ?_, ?_⟩
    · have hcoeff : (4096 * M ^ 4) ^ 2 = (4096 / c₁ ^ 4) ^ 2 * K ^ (8 * C₁) := by
        dsimp [M]
        calc (4096 * (K ^ C₁ / c₁) ^ 4) ^ 2
            = (4096 / c₁ ^ 4) ^ 2 * (K ^ C₁) ^ 8 := by ring
          _ = (4096 / c₁ ^ 4) ^ 2 * K ^ (8 * C₁) := by rw [hK8]
      have hA'_le_A : (#A' : ℝ) ≤ (#A : ℝ) := by exact_mod_cast card_le_card hA'A
      calc (#(A' + A') : ℝ) ≤ (4096 * M ^ 4) ^ 2 * (#A' : ℝ) := hA'_ub
        _ = (4096 / c₁ ^ 4) ^ 2 * K ^ (8 * C₁) * (#A' : ℝ) := by rw [hcoeff]
        _ ≤ (4096 / c₁ ^ 4) ^ 2 * K ^ (8 * C₁) * (#A : ℝ) := by gcongr
    · have h1 : (c₁ / 4) * ((#A : ℝ) / K ^ (8 * C₁)) ≤ (c₁ / 4) * ((#A : ℝ) / K ^ C₁) := by
        gcongr
      have h2 : (c₁ / 4) * ((#A : ℝ) / K ^ C₁) = (#A : ℝ) / (4 * M) := by
        dsimp [M]
        field_simp [hc₁.ne', hKC₁_pos.ne']
      exact h1.trans (h2 ▸ hA'_lb)
  · rw [not_nonempty_iff_eq_empty.1 hAne]
    exact ⟨∅, Subset.rfl, by simp, by simp⟩

/-- Converse polynomial Balog–Szemerédi–Gowers bound for sumsets: if `0 < c₂, c₃`, `1 ≤ K`,
and `A` contains `A' ⊆ A` with `#(A' + A') ≤ c₂ * K ^ C₂ * #A` and
`c₃ * (#A / K ^ C₂) ≤ #A'`, then `(c₃ ^ 4 / c₂) * (#A ^ 3 / K ^ (5 * C₂)) ≤ (E[A] : ℝ)`. -/
theorem balog_szemeredi_gowers_rpow_backward {c₂ c₃ C₂ : ℝ} (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) {K : ℝ} (hK : 1 ≤ K)
    (hsub : ∃ A' ⊆ A, (#(A' + A') : ℝ) ≤ c₂ * K ^ C₂ * (#A : ℝ) ∧
      c₃ * ((#A : ℝ) / K ^ C₂) ≤ (#A' : ℝ)) :
    (c₃ ^ 4 / c₂) * ((#A : ℝ) ^ 3 / K ^ (5 * C₂)) ≤ (E[A] : ℝ) := by
  by_cases hAne : A.Nonempty
  · obtain ⟨A', hA'A, hAA', hA'lb⟩ := hsub
    have hKpos : 0 < K := by linarith
    have hApos : (0 : ℝ) < #A := Nat.cast_pos.2 hAne.card_pos
    have hKC₂_pos : 0 < K ^ C₂ := Real.rpow_pos_of_pos hKpos C₂
    have hK5 : (K ^ C₂) ^ 5 = K ^ (5 * C₂) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hKpos.le]
      congr 1
      ring
    have hCS : (#A' : ℝ) ^ 4 ≤ (#(A' + A') : ℝ) * (E[A'] : ℝ) := by
      have hnat : #A' ^ 2 * #A' ^ 2 ≤ #(A' + A') * E[A', A'] :=
        le_card_add_mul_addEnergy A' A'
      have hreal : (#A' : ℝ) ^ 2 * (#A' : ℝ) ^ 2 ≤ (#(A' + A') : ℝ) * (E[A'] : ℝ) := by
        exact_mod_cast hnat
      linarith [show (#A' : ℝ) ^ 4 = (#A' : ℝ) ^ 2 * (#A' : ℝ) ^ 2 by ring]
    have hEmono : (E[A'] : ℝ) ≤ (E[A] : ℝ) := by
      exact_mod_cast addEnergy_mono hA'A hA'A
    have hpow4 : (c₃ * ((#A : ℝ) / K ^ C₂)) ^ 4 ≤ (#A' : ℝ) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hA'lb 4
    have hchain : (c₃ * ((#A : ℝ) / K ^ C₂)) ^ 4 ≤ c₂ * K ^ C₂ * (#A : ℝ) * (E[A] : ℝ) :=
      hpow4.trans (hCS.trans (mul_le_mul hAA' hEmono (Nat.cast_nonneg _) (by positivity)))
    have hden_pos : 0 < c₂ * K ^ C₂ * (#A : ℝ) := by positivity
    have hdiv := (div_le_iff₀ hden_pos).2 (by linarith : (c₃ * ((#A : ℝ) / K ^ C₂)) ^ 4 ≤
      (E[A] : ℝ) * (c₂ * K ^ C₂ * (#A : ℝ)))
    have heq : (c₃ * ((#A : ℝ) / K ^ C₂)) ^ 4 / (c₂ * K ^ C₂ * (#A : ℝ)) =
        (c₃ ^ 4 / c₂) * ((#A : ℝ) ^ 3 / K ^ (5 * C₂)) := by
      rw [← hK5]
      field_simp [hc₂.ne', hKC₂_pos.ne', hApos.ne']
    exact heq ▸ hdiv
  · rw [not_nonempty_iff_eq_empty.1 hAne]
    simp

/-- Uniform polynomial Balog–Szemerédi–Gowers equivalence for sumsets: large additive energy
`c₁ * #A ^ 3 / K ^ C₁ ≤ E[A]` is uniformly equivalent to the existence of a subset `A' ⊆ A` with
`#(A' + A') ≤ c₂ * K ^ C₂ * #A` and `c₃ * #A / K ^ C₂ ≤ #A'`, with `C₂ ≤ 8 * C₁` and
`C₁ ≤ 5 * C₂`. -/
theorem balog_szemeredi_gowers_intr :
    (∀ {c₁ C₁ : ℝ}, 0 < c₁ → 0 ≤ C₁ →
      ∃ C₂ c₂ c₃ : ℝ, 0 < c₂ ∧ 0 < c₃ ∧ 0 ≤ C₂ ∧ C₂ ≤ 8 * C₁ ∧
        ∀ {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) {K : ℝ},
          1 ≤ K → c₁ * (#A : ℝ) ^ 3 / K ^ C₁ ≤ (E[A] : ℝ) →
          ∃ A' ⊆ A, (#(A' + A') : ℝ) ≤ c₂ * K ^ C₂ * (#A : ℝ) ∧
            c₃ * ((#A : ℝ) / K ^ C₂) ≤ (#A' : ℝ)) ∧
    (∀ {c₂ c₃ C₂ : ℝ}, 0 < c₂ → 0 < c₃ → 0 ≤ C₂ →
      ∃ C₁ c₁ : ℝ, 0 < c₁ ∧ 0 ≤ C₁ ∧ C₁ ≤ 5 * C₂ ∧
        ∀ {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) {K : ℝ},
          1 ≤ K →
          (∃ A' ⊆ A, (#(A' + A') : ℝ) ≤ c₂ * K ^ C₂ * (#A : ℝ) ∧
            c₃ * ((#A : ℝ) / K ^ C₂) ≤ (#A' : ℝ)) →
          c₁ * ((#A : ℝ) ^ 3 / K ^ C₁) ≤ (E[A] : ℝ)) := by
  refine ⟨fun {c₁ C₁} hc₁ hC₁ ↦ ?_, fun {c₂ c₃ C₂} hc₂ hc₃ hC₂ ↦ ?_⟩
  · refine ⟨8 * C₁, (4096 / c₁ ^ 4) ^ 2, c₁ / 4, by positivity, by positivity,
      by positivity, le_rfl, fun {G} _ _ A {K} hK hE ↦
      balog_szemeredi_gowers_rpow_forward hc₁ hC₁ A hK hE⟩
  · refine ⟨5 * C₂, c₃ ^ 4 / c₂, by positivity, by positivity, le_rfl,
      fun {G} _ _ A {K} hK hsub ↦ balog_szemeredi_gowers_rpow_backward hc₂ hc₃ A hK hsub⟩

end BalogSzemerediGowersIntr

/-! ### 3. Shkredov's Large-Subset Common Energy Criterion -/

section CommonEnergyCriteria

/-- From sumset doubling `#(A + A) ≤ M * #A` (`0 ≤ M`), the scale-`2` common energy ratio
satisfies `addCommonEnergyRatio A 2 ≤ M`. -/
theorem addCommonEnergyRatio_two_le_of_card_add_self_le
    {G : Type*} [AddCommGroup G] [DecidableEq G] {A : Finset G} {M : ℝ}
    (hM : 0 ≤ M) (hAA : (#(A + A) : ℝ) ≤ M * (#A : ℝ)) :
    addCommonEnergyRatio A 2 ≤ M := by
  by_cases hAne : A.Nonempty
  · have hApos : (0 : ℝ) < #A := Nat.cast_pos.2 hAne.card_pos
    have hσ : (σ[A] : ℝ) ≤ M := by
      rw [cast_addConst]
      exact (div_le_iff₀ hApos).2 hAA
    exact (addCommonEnergyRatio_le_addConst A 2).trans hσ
  · rw [not_nonempty_iff_eq_empty.1 hAne, addCommonEnergyRatio_empty]
    exact hM

/-- Ratio-energy form of the forward large-subset bound: `#(A + A) ≤ c₁ * K ^ C₁ * #A` implies
`#X ^ 2 * #Y ^ 2 / (#A * c₁ * K ^ C₁) ≤ E[X, Y]` for all `X, Y ⊆ A` with `#A / 2 ≤ #X`,
proved via `addCommonEnergyRatio A 2 ≤ σ[A]`. -/
theorem card_add_self_to_ratio_energy {c₁ C₁ : ℝ} (hc₁ : 0 < c₁)
    {G : Type*} [AddCommGroup G] [DecidableEq G] {A : Finset G} {K : ℝ} (hK : 0 < K)
    (hAA : (#(A + A) : ℝ) ≤ c₁ * K ^ C₁ * (#A : ℝ)) :
    ∀ X ⊆ A, ∀ Y ⊆ A, (#A : ℝ) / 2 ≤ (#X : ℝ) →
      (#X : ℝ) ^ 2 * (#Y : ℝ) ^ 2 / ((#A : ℝ) * c₁ * K ^ C₁) ≤ (E[X, Y] : ℝ) := by
  intro X hXA Y hYA hXhalf
  have hKC₁_pos : 0 < K ^ C₁ := Real.rpow_pos_of_pos hK C₁
  have hM_nonneg : 0 ≤ c₁ * K ^ C₁ := by positivity
  have hratio : addCommonEnergyRatio A 2 ≤ c₁ * K ^ C₁ :=
    addCommonEnergyRatio_two_le_of_card_add_self_le hM_nonneg hAA
  by_cases hAne : A.Nonempty
  · have hApos : (0 : ℝ) < #A := Nat.cast_pos.2 hAne.card_pos
    have hcard := card_pow_mul_le_addCommonEnergyRatio hXA hYA hXhalf
    have hmul : (#X : ℝ) ^ 2 * (#Y : ℝ) ^ 2 ≤ ((#A : ℝ) * c₁ * K ^ C₁) * (E[X, Y] : ℝ) := by
      calc (#X : ℝ) ^ 2 * (#Y : ℝ) ^ 2
          ≤ addCommonEnergyRatio A 2 * (#A : ℝ) * (E[X, Y] : ℝ) := hcard
        _ ≤ (c₁ * K ^ C₁) * (#A : ℝ) * (E[X, Y] : ℝ) := by gcongr
        _ = ((#A : ℝ) * c₁ * K ^ C₁) * (E[X, Y] : ℝ) := by ring
    exact (div_le_iff₀ (by positivity)).2 (by linarith)
  · have hA0 : A = ∅ := not_nonempty_iff_eq_empty.1 hAne
    subst hA0
    rw [subset_empty.1 hXA, subset_empty.1 hYA]
    simp

/-- Forward large-subset common energy bound: if `0 < c₁`, `0 < K`, and
`#(A + A) ≤ c₁ * K ^ C₁ * #A`, then for all `X, Y ⊆ A` with `#A / 2 ≤ #X` one has
`(2 * c₁)⁻¹ * (#X * #Y ^ 2 / K ^ C₁) ≤ E[X, Y]`. -/
theorem card_add_self_to_subset_energy {c₁ C₁ : ℝ} (hc₁ : 0 < c₁)
    {G : Type*} [AddCommGroup G] [DecidableEq G] {A : Finset G} {K : ℝ} (hK : 0 < K)
    (hAA : (#(A + A) : ℝ) ≤ c₁ * K ^ C₁ * (#A : ℝ)) :
    ∀ X ⊆ A, ∀ Y ⊆ A, (#A : ℝ) / 2 ≤ (#X : ℝ) →
      (2 * c₁)⁻¹ * ((#X : ℝ) * (#Y : ℝ) ^ 2 / K ^ C₁) ≤ (E[X, Y] : ℝ) := by
  intro X hXA Y hYA hXhalf
  by_cases hXne : X.Nonempty
  · have hAne : A.Nonempty := hXne.mono hXA
    have hApos : (0 : ℝ) < #A := Nat.cast_pos.2 hAne.card_pos
    have hXpos : (0 : ℝ) < #X := Nat.cast_pos.2 hXne.card_pos
    have hKC₁_pos : 0 < K ^ C₁ := Real.rpow_pos_of_pos hK C₁
    have hratio := card_add_self_to_ratio_energy hc₁ hK hAA X hXA Y hYA hXhalf
    have hAle : (#A : ℝ) ≤ 2 * (#X : ℝ) := by linarith
    have hstep : (2 * c₁)⁻¹ * ((#X : ℝ) * (#Y : ℝ) ^ 2 / K ^ C₁) ≤
        (#X : ℝ) ^ 2 * (#Y : ℝ) ^ 2 / ((#A : ℝ) * c₁ * K ^ C₁) := by
      have h1 : (#X : ℝ) ^ 2 * (#Y : ℝ) ^ 2 / ((2 * (#X : ℝ)) * c₁ * K ^ C₁) ≤
          (#X : ℝ) ^ 2 * (#Y : ℝ) ^ 2 / ((#A : ℝ) * c₁ * K ^ C₁) := by
        gcongr
      have heq : (2 * c₁)⁻¹ * ((#X : ℝ) * (#Y : ℝ) ^ 2 / K ^ C₁) =
          (#X : ℝ) ^ 2 * (#Y : ℝ) ^ 2 / ((2 * (#X : ℝ)) * c₁ * K ^ C₁) := by
        field_simp [hc₁.ne', hKC₁_pos.ne', hXpos.ne']
      exact heq ▸ h1
    exact hstep.trans hratio
  · rw [not_nonempty_iff_eq_empty.1 hXne]
    simp

private lemma exists_greedy_vadd_cover_aux {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A Y₀ : Finset G) (hY₀ : Y₀.Nonempty) {T : ℝ} (hT : 0 < T) :
    ∀ (n : ℕ) (S : Finset G),
      #(A \ (Y₀ ∪ (A ∩ (S + Y₀)))) ≤ n →
      (#S : ℝ) * ((#Y₀ : ℝ) / T) ≤ (#((Y₀ ∪ (A ∩ (S + Y₀))) \ Y₀) : ℝ) →
      ∃ S' : Finset G,
        (#S' : ℝ) * ((#Y₀ : ℝ) / T) ≤ (#((Y₀ ∪ (A ∩ (S' + Y₀))) \ Y₀) : ℝ) ∧
        ∀ x : G, (#((A \ (Y₀ ∪ (A ∩ (S' + Y₀)))) ∩ (x +ᵥ Y₀)) : ℝ) ≤ (#Y₀ : ℝ) / T := by
  intro n
  have hθpos : 0 < (#Y₀ : ℝ) / T := div_pos (Nat.cast_pos.2 hY₀.card_pos) hT
  induction n with
  | zero =>
    intro S hn hinv
    refine ⟨S, hinv, fun x ↦ ?_⟩
    have hempty : A \ (Y₀ ∪ (A ∩ (S + Y₀))) = ∅ := card_eq_zero.1 (Nat.eq_zero_of_le_zero hn)
    simpa [hempty] using hθpos.le
  | succ n ih =>
    intro S hn hinv
    let Y := Y₀ ∪ (A ∩ (S + Y₀))
    change #(A \ Y) ≤ n + 1 at hn
    by_cases hex : ∃ x : G, (#Y₀ : ℝ) / T < (#((A \ Y) ∩ (x +ᵥ Y₀)) : ℝ)
    · obtain ⟨x, hx⟩ := hex
      have hinter_pos : 0 < #((A \ Y) ∩ (x +ᵥ Y₀)) := by
        rw [← @Nat.cast_pos ℝ]
        exact hθpos.trans hx
      have hx_not : x ∉ S := fun hxS ↦ by
        obtain ⟨z, hz⟩ := card_pos.1 hinter_pos
        rw [mem_inter, mem_sdiff] at hz
        exact hz.1.2 (mem_union_right _ (mem_inter.2 ⟨hz.1.1, vadd_finset_subset_add hxS hz.2⟩))
      let S₁ := insert x S
      let Y₁ := Y₀ ∪ (A ∩ (S₁ + Y₀))
      have hS₁Y₀ : S₁ + Y₀ = (x +ᵥ Y₀) ∪ (S + Y₀) := by
        dsimp only [S₁]
        rw [insert_eq, union_add, singleton_add]
      have hY₁_eq : Y₁ = Y ∪ ((A \ Y) ∩ (x +ᵥ Y₀)) := by
        ext z; simp only [Y₁, Y, hS₁Y₀, mem_union, mem_inter, mem_sdiff]; tauto
      have hsdiff_eq : A \ Y₁ = (A \ Y) \ (x +ᵥ Y₀) := by
        ext z; simp only [hY₁_eq, mem_sdiff, mem_union, mem_inter]; tauto
      have hcard_rem : #(A \ Y₁) ≤ n := by
        have hpart := card_sdiff_add_card_inter (A \ Y) (x +ᵥ Y₀)
        rw [hsdiff_eq]; omega
      have hdisj : Disjoint (Y \ Y₀) ((A \ Y) ∩ (x +ᵥ Y₀)) := by
        rw [disjoint_left]; intro z hz₁ hz₂
        exact (mem_sdiff.1 (mem_inter.1 hz₂).1).2 (mem_sdiff.1 hz₁).1
      have hsdiff₁ : Y₁ \ Y₀ = (Y \ Y₀) ∪ ((A \ Y) ∩ (x +ᵥ Y₀)) := by
        ext z; simp only [hY₁_eq, mem_sdiff, mem_union, mem_inter]
        constructor
        · rintro ⟨hzY | ⟨⟨hzA, hznY⟩, hzx⟩, hznY₀⟩
          · exact Or.inl ⟨hzY, hznY₀⟩
          · exact Or.inr ⟨⟨hzA, hznY⟩, hzx⟩
        · rintro (⟨hzY, hznY₀⟩ | ⟨⟨hzA, hznY⟩, hzx⟩)
          · exact ⟨Or.inl hzY, hznY₀⟩
          · refine ⟨Or.inr ⟨⟨hzA, hznY⟩, hzx⟩, fun hzY₀ ↦ hznY (mem_union_left _ hzY₀)⟩
      refine ih S₁ hcard_rem ?_
      change (#S₁ : ℝ) * ((#Y₀ : ℝ) / T) ≤ (#(Y₁ \ Y₀) : ℝ)
      rw [card_insert_of_notMem hx_not, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      have hcard_union : (#(Y₁ \ Y₀) : ℝ) =
          (#(Y \ Y₀) : ℝ) + (#((A \ Y) ∩ (x +ᵥ Y₀)) : ℝ) := by
        exact_mod_cast (by rw [hsdiff₁, card_union_of_disjoint hdisj])
      linarith
    · push Not at hex
      exact ⟨S, hinv, hex⟩

private lemma exists_greedy_vadd_cover {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A Y₀ : Finset G} (hY₀A : Y₀ ⊆ A) (hY₀ : Y₀.Nonempty) {T : ℝ} (hT : 0 < T) :
    ∃ U Y : Finset G,
      Y₀ ⊆ Y ∧ Y ⊆ A ∧ Y ⊆ Y₀ + U ∧
      (#U : ℝ) ≤ T * (#A : ℝ) / (#Y₀ : ℝ) + 1 ∧
      ∀ x : G, (#((A \ Y) ∩ (x +ᵥ Y₀)) : ℝ) ≤ (#Y₀ : ℝ) / T := by
  obtain ⟨S, hinv, hcov⟩ :=
    exists_greedy_vadd_cover_aux A Y₀ hY₀ hT #(A \ Y₀) ∅ (by simp) (by simp)
  let Y := Y₀ ∪ (A ∩ (S + Y₀))
  let U := insert (0 : G) S
  have hY₀Y : Y₀ ⊆ Y := subset_union_left
  have hYA : Y ⊆ A := union_subset hY₀A inter_subset_left
  have hYU : Y ⊆ Y₀ + U := fun y hy ↦ by
    rcases mem_union.1 hy with hy₀ | hyS
    · exact mem_add.2 ⟨y, hy₀, 0, mem_insert_self 0 S, add_zero y⟩
    · exact add_subset_add_left (subset_insert 0 S) (add_comm S Y₀ ▸ (mem_inter.1 hyS).2)
  have hY₀pos : (0 : ℝ) < #Y₀ := Nat.cast_pos.2 hY₀.card_pos
  have hS_le : (#S : ℝ) ≤ T * (#A : ℝ) / (#Y₀ : ℝ) := by
    have hsub : (#(Y \ Y₀) : ℝ) ≤ (#A : ℝ) := by
      exact_mod_cast card_le_card (sdiff_subset.trans hYA)
    have h1 : (#S : ℝ) * ((#Y₀ : ℝ) / T) ≤ (#A : ℝ) := hinv.trans hsub
    have h2 := mul_le_mul_of_nonneg_right h1 hT.le
    have h3 : (#S : ℝ) * ((#Y₀ : ℝ) / T) * T = (#S : ℝ) * (#Y₀ : ℝ) := by field_simp [hT.ne']
    exact (le_div_iff₀ hY₀pos).2 (by linarith)
  have hU_le : (#U : ℝ) ≤ T * (#A : ℝ) / (#Y₀ : ℝ) + 1 := by
    have hcard : (#U : ℝ) ≤ (#S : ℝ) + 1 := by exact_mod_cast card_insert_le 0 S
    linarith
  exact ⟨U, Y, hY₀Y, hYA, hYU, hU_le, hcov⟩

private lemma mul_div_rpow_le_of_div_le (a b : ℝ) {c₂ KC₂ M₁ : ℝ} (ha : 0 ≤ a)
    (hc₂ : 0 < c₂) (hKC₂ : 0 < KC₂) (hM₁ : KC₂ / c₂ ≤ M₁) :
    a * b ^ 2 / M₁ ≤ c₂ * (a * b ^ 2 / KC₂) := by
  have hdivpos : 0 < KC₂ / c₂ := div_pos hKC₂ hc₂
  calc a * b ^ 2 / M₁ ≤ a * b ^ 2 / (KC₂ / c₂) :=
        div_le_div_of_nonneg_left (by positivity) hdivpos hM₁
    _ = c₂ * (a * b ^ 2 / KC₂) := by field_simp [hc₂.ne', hKC₂.ne']

/-- Converse large-subset common energy bound: if `0 < c₂`, `0 ≤ C₂`, `1 ≤ K`, and every pair
`X, Y ⊆ A` with `#A / 2 ≤ #X` satisfies `c₂ * (#X * #Y ^ 2 / K ^ C₂) ≤ E[X, Y]`, then
`#(A + A) ≤ 69632 ^ 8 * (max 1 c₂⁻¹) ^ 50 * K ^ (50 * C₂) * #A`. -/
theorem card_add_self_le_of_subset_energy {c₂ C₂ : ℝ} (hc₂ : 0 < c₂) (hC₂ : 0 ≤ C₂)
    {G : Type*} [AddCommGroup G] [DecidableEq G] {A : Finset G} {K : ℝ} (hK : 1 ≤ K)
    (hE : ∀ X ⊆ A, ∀ Y ⊆ A, (#A : ℝ) / 2 ≤ (#X : ℝ) →
      c₂ * ((#X : ℝ) * (#Y : ℝ) ^ 2 / K ^ C₂) ≤ (E[X, Y] : ℝ)) :
    (#(A + A) : ℝ) ≤ (69632 : ℝ) ^ 8 * (max 1 c₂⁻¹) ^ 50 * K ^ (50 * C₂) * (#A : ℝ) := by
  by_cases hA0 : #A = 0
  · rw [card_eq_zero.1 hA0]
    simp
  by_cases hA1 : #A = 1
  · obtain ⟨a, rfl⟩ := card_eq_one.1 hA1
    have hKpos : 0 < K := by linarith
    have hmax1 : (1 : ℝ) ≤ max 1 c₂⁻¹ := le_max_left _ _
    have hpow50 : (1 : ℝ) ≤ (max 1 c₂⁻¹) ^ 50 := one_le_pow₀ hmax1
    have hKrpow : (1 : ℝ) ≤ K ^ (50 * C₂) := by
      calc (1 : ℝ) = K ^ (0 : ℝ) := (Real.rpow_zero K).symm
        _ ≤ K ^ (50 * C₂) := Real.rpow_le_rpow_of_exponent_le hK (by positivity)
    have h69 : (1 : ℝ) ≤ (69632 : ℝ) ^ 8 := by norm_num
    simp only [singleton_add_singleton, card_singleton, Nat.cast_one, mul_one]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h69 hpow50) hKrpow
  have hAne : A.Nonempty := card_pos.1 (Nat.pos_of_ne_zero hA0)
  have hKpos : 0 < K := by linarith
  have hApos : (0 : ℝ) < #A := Nat.cast_pos.2 hAne.card_pos
  have hKC₂_pos : 0 < K ^ C₂ := Real.rpow_pos_of_pos hKpos C₂
  have hKC₂_ge1 : 1 ≤ K ^ C₂ := by
    calc (1 : ℝ) = K ^ (0 : ℝ) := (Real.rpow_zero K).symm
      _ ≤ K ^ C₂ := Real.rpow_le_rpow_of_exponent_le hK hC₂
  let M₁ : ℝ := max 1 (K ^ C₂ / c₂)
  have hM₁_ge1 : 1 ≤ M₁ := le_max_left _ _
  have hM₁_pos : 0 < M₁ := by linarith
  have hdiv_le_M₁ : K ^ C₂ / c₂ ≤ M₁ := le_max_right _ _
  have hM₁_le : M₁ ≤ max 1 c₂⁻¹ * K ^ C₂ := by
    refine max_le ?_ ?_
    · calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ max 1 c₂⁻¹ * K ^ C₂ := mul_le_mul (le_max_left _ _) hKC₂_ge1 zero_le_one (by positivity)
    · calc K ^ C₂ / c₂ = c₂⁻¹ * K ^ C₂ := by ring
        _ ≤ max 1 c₂⁻¹ * K ^ C₂ := mul_le_mul_of_nonneg_right (le_max_right _ _) hKC₂_pos.le
  have hEA_lb : (#A : ℝ) ^ 3 / M₁ ≤ (E[A] : ℝ) := by
    have hAA := hE A Subset.rfl A Subset.rfl (by linarith)
    have hmul := mul_div_rpow_le_of_div_le (#A : ℝ) (#A : ℝ) hApos.le hc₂ hKC₂_pos hdiv_le_M₁
    have hcube : (#A : ℝ) ^ 3 / M₁ = (#A : ℝ) * (#A : ℝ) ^ 2 / M₁ := by ring
    exact (hcube ▸ hmul).trans hAA
  obtain ⟨A', hA'A, hA'_lb, hA'A'_ub⟩ :=
    schoen_balog_szemeredi_gowers_add hM₁_ge1 hAne hEA_lb
  have hA'pos : (0 : ℝ) < #A' := lt_of_lt_of_le (by positivity) hA'_lb
  have hA'ne : A'.Nonempty := card_pos.1 (Nat.cast_pos.1 hA'pos)
  obtain ⟨U, Y, hA'Y, hYA, hYU, hU_le, hcov⟩ :=
    exists_greedy_vadd_cover hA'A hA'ne (T := 4 * M₁) (by positivity)
  have hU_bound : (#U : ℝ) ≤ 17 * M₁ ^ 2 := by
    have hA_le_A' : (#A : ℝ) ≤ 4 * M₁ * (#A' : ℝ) := by
      linarith [(div_le_iff₀ (by positivity : 0 < 4 * M₁)).1 hA'_lb]
    have h1 : 4 * M₁ * (#A : ℝ) / (#A' : ℝ) ≤ 16 * M₁ ^ 2 := by
      refine (div_le_iff₀ hA'pos).2 ?_
      calc 4 * M₁ * (#A : ℝ) ≤ 4 * M₁ * (4 * M₁ * (#A' : ℝ)) :=
            mul_le_mul_of_nonneg_left hA_le_A' (by positivity)
        _ = 16 * M₁ ^ 2 * (#A' : ℝ) := by ring
    have hM₁_sq : 1 ≤ M₁ ^ 2 := one_le_pow₀ hM₁_ge1
    linarith
  have hYhalf : (#A : ℝ) / 2 ≤ (#Y : ℝ) := by
    by_contra! hYlt
    let Z := A \ Y
    have hZY : (#Z : ℝ) + (#Y : ℝ) = (#A : ℝ) := by
      exact_mod_cast card_sdiff_add_card_eq_card hYA
    have hZhalf : (#A : ℝ) / 2 ≤ (#Z : ℝ) := by linarith
    have hZpos : (0 : ℝ) < #Z := lt_of_lt_of_le (by positivity) hZhalf
    have hEZA'_lb : (#Z : ℝ) * (#A' : ℝ) ^ 2 / M₁ ≤ (E[Z, A'] : ℝ) := by
      have h1 := hE Z sdiff_subset A' hA'A hZhalf
      have h2 := mul_div_rpow_le_of_div_le (#Z : ℝ) (#A' : ℝ) hZpos.le hc₂ hKC₂_pos hdiv_le_M₁
      exact h2.trans h1
    have hcut := card_addEnergy_sub_le_of_inter_vadd (A := Z) (B := A') (X := ∅)
      (θ := (#A' : ℝ) / (4 * M₁)) fun x ↦ by simpa [Z] using hcov x
    have hEZA'_ub : (E[Z, A'] : ℝ) ≤ (#Z : ℝ) * (#A' : ℝ) ^ 2 / (4 * M₁) := by
      simp only [empty_add, inter_empty, card_empty, Nat.cast_zero, mul_zero, zero_mul] at hcut
      linarith [show ((#A' : ℝ) / (4 * M₁)) * (#Z : ℝ) * (#A' : ℝ) =
        (#Z : ℝ) * (#A' : ℝ) ^ 2 / (4 * M₁) by ring]
    have hpos_term : 0 < (#Z : ℝ) * (#A' : ℝ) ^ 2 / M₁ := by positivity
    linarith [show (#Z : ℝ) * (#A' : ℝ) ^ 2 / (4 * M₁) =
      (1 / 4 : ℝ) * ((#Z : ℝ) * (#A' : ℝ) ^ 2 / M₁) by ring]
  have hY_doub : (#(Y + Y) : ℝ) ≤ (69632 : ℝ) ^ 2 * M₁ ^ 12 * (#Y : ℝ) := by
    have hsub : Y + Y ⊆ (A' + A') + (U + U) :=
      (add_subset_add hYU hYU).trans_eq (add_add_add_comm A' U A' U)
    have hnat : #(Y + Y) ≤ #(A' + A') * #U ^ 2 := by
      calc #(Y + Y) ≤ #((A' + A') + (U + U)) := card_le_card hsub
        _ ≤ #(A' + A') * #(U + U) := card_add_le
        _ ≤ #(A' + A') * (#U * #U) := Nat.mul_le_mul_left _ card_add_le
        _ = #(A' + A') * #U ^ 2 := by rw [sq]
    have hreal : (#(Y + Y) : ℝ) ≤ (#(A' + A') : ℝ) * (#U : ℝ) ^ 2 := by
      exact_mod_cast hnat
    have hA'_le_Y : (#A' : ℝ) ≤ (#Y : ℝ) := by exact_mod_cast card_le_card hA'Y
    calc (#(Y + Y) : ℝ) ≤ (#(A' + A') : ℝ) * (#U : ℝ) ^ 2 := hreal
      _ ≤ ((4096 * M₁ ^ 4) ^ 2 * (#A' : ℝ)) * (17 * M₁ ^ 2) ^ 2 := by gcongr
      _ = (69632 : ℝ) ^ 2 * M₁ ^ 12 * (#A' : ℝ) := by ring
      _ ≤ (69632 : ℝ) ^ 2 * M₁ ^ 12 * (#Y : ℝ) := by gcongr
  have hYne : Y.Nonempty := hA'ne.mono hA'Y
  have hYpos : (0 : ℝ) < #Y := Nat.cast_pos.2 hYne.card_pos
  obtain ⟨S, hSA, -, hSYcard, hAcov⟩ := ruzsa_covering_direct_add (A := A) (B := Y) hYne
  have hSne : S.Nonempty := by
    obtain ⟨a, ha⟩ := hAne
    obtain ⟨s, hs, _⟩ := mem_add.1 (hAcov ha)
    exact ⟨s, hs⟩
  have hSpos : (0 : ℝ) < #S := Nat.cast_pos.2 hSne.card_pos
  have hEYS : E[Y, S] = #Y * #S := by
    rw [addEnergy_comm, addEnergy_eq_card_mul_of_card_add_eq hSYcard, mul_comm]
  have hS_le : (#S : ℝ) ≤ M₁ := by
    have h1 := hE Y hYA S hSA hYhalf
    have h2 := mul_div_rpow_le_of_div_le (#Y : ℝ) (#S : ℝ) hYpos.le hc₂ hKC₂_pos hdiv_le_M₁
    have hYS : (E[Y, S] : ℝ) = (#Y : ℝ) * (#S : ℝ) := by exact_mod_cast hEYS
    have h3 : (#Y : ℝ) * (#S : ℝ) ^ 2 / M₁ ≤ (#Y : ℝ) * (#S : ℝ) := h2.trans (h1.trans_eq hYS)
    have h4 : (#Y : ℝ) * (#S : ℝ) * (#S : ℝ) ≤ (#Y : ℝ) * (#S : ℝ) * M₁ := by
      have hmul := (div_le_iff₀ hM₁_pos).1 h3
      linarith
    exact le_of_mul_le_mul_left h4 (mul_pos hYpos hSpos)
  have hAA_sub : A + A ⊆ (S + S) + (2 • Y - 2 • Y) := by
    have h1 : A + A ⊆ (S + (Y - Y)) + (S + (Y - Y)) := add_subset_add hAcov hAcov
    refine h1.trans_eq ?_
    rw [two_nsmul, add_add_add_comm]
    congr 1
    ext x
    simp only [mem_add, mem_sub]
    constructor
    · rintro ⟨_, ⟨y₁, hy₁, y₂, hy₂, rfl⟩, _, ⟨y₃, hy₃, y₄, hy₄, rfl⟩, rfl⟩
      exact ⟨y₁ + y₃, ⟨y₁, hy₁, y₃, hy₃, rfl⟩, y₂ + y₄, ⟨y₂, hy₂, y₄, hy₄, rfl⟩,
        add_sub_add_comm y₁ y₃ y₂ y₄⟩
    · rintro ⟨_, ⟨y₁, hy₁, y₃, hy₃, rfl⟩, _, ⟨y₂, hy₂, y₄, hy₄, rfl⟩, rfl⟩
      exact ⟨y₁ - y₂, ⟨y₁, hy₁, y₂, hy₂, rfl⟩, y₃ - y₄, ⟨y₃, hy₃, y₄, hy₄, rfl⟩,
        (add_sub_add_comm y₁ y₃ y₂ y₄).symm⟩
  have hcard_AA : (#(A + A) : ℝ) ≤ (#S : ℝ) ^ 2 * (#(2 • Y - 2 • Y) : ℝ) := by
    have hnat : #(A + A) ≤ #S ^ 2 * #(2 • Y - 2 • Y) := by
      calc #(A + A) ≤ #((S + S) + (2 • Y - 2 • Y)) := card_le_card hAA_sub
        _ ≤ #(S + S) * #(2 • Y - 2 • Y) := card_add_le
        _ ≤ (#S * #S) * #(2 • Y - 2 • Y) := Nat.mul_le_mul_right _ card_add_le
        _ = #S ^ 2 * #(2 • Y - 2 • Y) := by rw [sq]
    exact_mod_cast hnat
  have hPR : (#(2 • Y - 2 • Y) : ℝ) ≤ (69632 : ℝ) ^ 8 * M₁ ^ 48 * (#Y : ℝ) := by
    have hq0 : (#(2 • Y - 2 • Y) : ℚ≥0) ≤
        ((#(Y + Y) : ℚ≥0) / (#Y : ℚ≥0)) ^ 4 * (#Y : ℚ≥0) := by
      simpa only [show 2 + 2 = 4 by rfl] using
        pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hYne Y 2 2
    have hq : (#(2 • Y - 2 • Y) : ℝ) ≤ ((#(Y + Y) : ℝ) / (#Y : ℝ)) ^ 4 * (#Y : ℝ) := by
      have hcast := NNRat.cast_le (K := ℝ).2 hq0
      simpa only [← NNRat.coe_castHom, map_mul, map_pow, map_div₀, map_natCast] using hcast
    have hdivK : (#(Y + Y) : ℝ) / (#Y : ℝ) ≤ (69632 : ℝ) ^ 2 * M₁ ^ 12 :=
      (div_le_iff₀ hYpos).2 hY_doub
    have hpow : ((#(Y + Y) : ℝ) / (#Y : ℝ)) ^ 4 ≤ ((69632 : ℝ) ^ 2 * M₁ ^ 12) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hdivK 4
    calc (#(2 • Y - 2 • Y) : ℝ) ≤ ((#(Y + Y) : ℝ) / (#Y : ℝ)) ^ 4 * (#Y : ℝ) := hq
      _ ≤ ((69632 : ℝ) ^ 2 * M₁ ^ 12) ^ 4 * (#Y : ℝ) :=
          mul_le_mul_of_nonneg_right hpow hYpos.le
      _ = (69632 : ℝ) ^ 8 * M₁ ^ 48 * (#Y : ℝ) := by ring
  have hM₁_50 : M₁ ^ 50 ≤ (max 1 c₂⁻¹) ^ 50 * K ^ (50 * C₂) := by
    have hK50 : (K ^ C₂) ^ 50 = K ^ (50 * C₂) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hKpos.le]
      congr 1
      ring
    calc M₁ ^ 50 ≤ (max 1 c₂⁻¹ * K ^ C₂) ^ 50 := pow_le_pow_left₀ hM₁_pos.le hM₁_le 50
      _ = (max 1 c₂⁻¹) ^ 50 * (K ^ C₂) ^ 50 := by rw [mul_pow]
      _ = (max 1 c₂⁻¹) ^ 50 * K ^ (50 * C₂) := by rw [hK50]
  have hY_le_A : (#Y : ℝ) ≤ (#A : ℝ) := by exact_mod_cast card_le_card hYA
  calc (#(A + A) : ℝ) ≤ (#S : ℝ) ^ 2 * (#(2 • Y - 2 • Y) : ℝ) := hcard_AA
    _ ≤ M₁ ^ 2 * ((69632 : ℝ) ^ 8 * M₁ ^ 48 * (#Y : ℝ)) := by gcongr
    _ = (69632 : ℝ) ^ 8 * M₁ ^ 50 * (#Y : ℝ) := by ring
    _ ≤ (69632 : ℝ) ^ 8 * ((max 1 c₂⁻¹) ^ 50 * K ^ (50 * C₂)) * (#A : ℝ) := by gcongr
    _ = (69632 : ℝ) ^ 8 * (max 1 c₂⁻¹) ^ 50 * K ^ (50 * C₂) * (#A : ℝ) := by ring

/-- Explicit polynomial bound on the doubling constant `σ[A]` in terms of the scale-`2` common
energy ratio `addCommonEnergyRatio A 2`. -/
theorem addConst_le_poly_addCommonEnergyRatio_two
    {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) :
    (σ[A] : ℝ) ≤ (69632 : ℝ) ^ 8 * (max 1 (2 * addCommonEnergyRatio A 2)) ^ 50 := by
  by_cases hAne : A.Nonempty
  · have hApos : (0 : ℝ) < #A := Nat.cast_pos.2 hAne.card_pos
    let M : ℝ := addCommonEnergyRatio A 2
    have hM_ge1 : 1 ≤ M := one_le_addCommonEnergyRatio hAne (by norm_num)
    have hMpos : 0 < M := by linarith
    have hc₂ : 0 < (2 * M)⁻¹ := by positivity
    have hE : ∀ X ⊆ A, ∀ Y ⊆ A, (#A : ℝ) / 2 ≤ (#X : ℝ) →
        (2 * M)⁻¹ * ((#X : ℝ) * (#Y : ℝ) ^ 2 / (1 : ℝ) ^ (0 : ℝ)) ≤ (E[X, Y] : ℝ) := by
      intro X hXA Y hYA hXhalf
      rw [Real.rpow_zero, div_one]
      by_cases hXne : X.Nonempty
      · have hXpos : (0 : ℝ) < #X := Nat.cast_pos.2 hXne.card_pos
        have hcard := card_pow_mul_le_addCommonEnergyRatio hXA hYA hXhalf
        have hAle : (#A : ℝ) ≤ 2 * (#X : ℝ) := by linarith
        have hmul : (#X : ℝ) ^ 2 * (#Y : ℝ) ^ 2 ≤ (2 * M) * (#X : ℝ) * (E[X, Y] : ℝ) := by
          calc (#X : ℝ) ^ 2 * (#Y : ℝ) ^ 2
              ≤ M * (#A : ℝ) * (E[X, Y] : ℝ) := hcard
            _ ≤ M * (2 * (#X : ℝ)) * (E[X, Y] : ℝ) := by gcongr
            _ = (2 * M) * (#X : ℝ) * (E[X, Y] : ℝ) := by ring
        have hcancel : (#X : ℝ) * (#Y : ℝ) ^ 2 ≤ (2 * M) * (E[X, Y] : ℝ) := by
          refine le_of_mul_le_mul_left ?_ hXpos
          linarith
        exact (inv_mul_le_iff₀ (by positivity : 0 < 2 * M)).2 hcancel
      · rw [not_nonempty_iff_eq_empty.1 hXne]
        simp
    have hAA := card_add_self_le_of_subset_energy hc₂ le_rfl (K := 1) le_rfl hE
    rw [inv_inv, mul_zero, Real.rpow_zero, mul_one] at hAA
    rw [cast_addConst]
    exact (div_le_iff₀ hApos).2 hAA
  · rw [not_nonempty_iff_eq_empty.1 hAne, addConst_empty_left, NNRat.cast_zero]
    positivity

/-- Polynomial equivalence between the scale-`2` common energy ratio `addCommonEnergyRatio A 2`
and the doubling constant `σ[A]`. -/
theorem addCommonEnergyRatio_two_poly_equiv_addConst
    {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) :
    addCommonEnergyRatio A 2 ≤ (σ[A] : ℝ) ∧
      (σ[A] : ℝ) ≤ (69632 : ℝ) ^ 8 * (max 1 (2 * addCommonEnergyRatio A 2)) ^ 50 :=
  ⟨addCommonEnergyRatio_le_addConst A 2, addConst_le_poly_addCommonEnergyRatio_two A⟩

/-- Repaired uniform Shkredov large-subset common energy criterion: `#(A + A) ≤ c₁ * K ^ C₁ * #A`
is uniformly equivalent to `∀ X, Y ⊆ A, #A / 2 ≤ #X → c₂ * (#X * #Y ^ 2 / K ^ C₂) ≤ E[X, Y]`,
with uniform constants `c₂ = (2 * c₁)⁻¹`, `C₂ ≤ C₁`, and `C₁ ≤ 50 * C₂`. -/
theorem shkredov_common_energy_criterion :
    (∀ {c₁ C₁ : ℝ}, 0 < c₁ → 0 ≤ C₁ →
      ∃ C₂ c₂ : ℝ, 0 < c₂ ∧ 0 ≤ C₂ ∧ C₂ ≤ C₁ ∧
        ∀ {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) {K : ℝ},
          1 ≤ K → (#(A + A) : ℝ) ≤ c₁ * K ^ C₁ * (#A : ℝ) →
          ∀ X ⊆ A, ∀ Y ⊆ A, (#A : ℝ) / 2 ≤ (#X : ℝ) →
            c₂ * ((#X : ℝ) * (#Y : ℝ) ^ 2 / K ^ C₂) ≤ (E[X, Y] : ℝ)) ∧
    (∀ {c₂ C₂ : ℝ}, 0 < c₂ → 0 ≤ C₂ →
      ∃ C₁ c₁ : ℝ, 0 < c₁ ∧ 0 ≤ C₁ ∧ C₁ ≤ 50 * C₂ ∧
        ∀ {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) {K : ℝ},
          1 ≤ K →
          (∀ X ⊆ A, ∀ Y ⊆ A, (#A : ℝ) / 2 ≤ (#X : ℝ) →
            c₂ * ((#X : ℝ) * (#Y : ℝ) ^ 2 / K ^ C₂) ≤ (E[X, Y] : ℝ)) →
          (#(A + A) : ℝ) ≤ c₁ * K ^ C₁ * (#A : ℝ)) := by
  refine ⟨fun {c₁ C₁} hc₁ hC₁ ↦ ?_, fun {c₂ C₂} hc₂ hC₂ ↦ ?_⟩
  · refine ⟨C₁, (2 * c₁)⁻¹, by positivity, hC₁, le_rfl, fun {G} _ _ A {K} hK hAA ↦
      card_add_self_to_subset_energy hc₁ (by linarith) hAA⟩
  · refine ⟨50 * C₂, (69632 : ℝ) ^ 8 * (max 1 c₂⁻¹) ^ 50, ?_, by positivity, le_rfl,
      fun {G} _ _ A {K} hK hE ↦ card_add_self_le_of_subset_energy hc₂ hC₂ hK hE⟩
    have hmax : (1 : ℝ) ≤ max 1 c₂⁻¹ := le_max_left _ _
    positivity

end CommonEnergyCriteria

/-! ### 4. Source Discrepancy Counterexamples and Concrete Witnesses -/

section ErrataAndWitnesses

/-- Source erratum counterexample on `ZMod 3`: for `A = univ : Finset (ZMod 3)` and `K = 1`,
`#(A + A) = #A = 3 ≤ 1 * K ^ C₁ * #A`, while `X = Y = {0, 1}` satisfies `#A / 2 ≤ #X` and
`E[X, Y] = 6 < 8 = #X * #Y ^ 2 / K ^ C₂` for every `C₁, C₂ : ℝ`. -/
theorem erratum_sh_pre_intr_zmod3 (C₁ C₂ : ℝ) :
    let A : Finset (ZMod 3) := univ
    let K : ℝ := 1
    let X : Finset (ZMod 3) := {0, 1}
    let Y : Finset (ZMod 3) := {0, 1}
    (#(A + A) : ℝ) ≤ 1 * K ^ C₁ * (#A : ℝ) ∧ X ⊆ A ∧ Y ⊆ A ∧
      (#A : ℝ) / 2 ≤ (#X : ℝ) ∧ (E[X, Y] : ℝ) < (#X : ℝ) * (#Y : ℝ) ^ 2 / K ^ C₂ := by
  let A : Finset (ZMod 3) := univ
  let K : ℝ := 1
  let X : Finset (ZMod 3) := {0, 1}
  let Y : Finset (ZMod 3) := {0, 1}
  have hAcard : #A = 3 := by decide
  have hAAcard : #(A + A) = 3 := by decide
  have hXcard : #X = 2 := by decide
  have hYcard : #Y = 2 := by decide
  have hE : E[X, Y] = 6 := by decide
  dsimp only
  refine ⟨?_, subset_univ X, subset_univ Y, ?_, ?_⟩
  · rw [show #((univ : Finset (ZMod 3)) + univ) = 3 from hAAcard,
      show #(univ : Finset (ZMod 3)) = 3 from hAcard, Real.one_rpow]
    norm_num
  · rw [show #(univ : Finset (ZMod 3)) = 3 from hAcard,
      show #({0, 1} : Finset (ZMod 3)) = 2 from hXcard]
    norm_num
  · rw [show E[({0, 1} : Finset (ZMod 3)), {0, 1}] = 6 from hE,
      show #({0, 1} : Finset (ZMod 3)) = 2 from hXcard, Real.one_rpow]
    norm_num

/-- Source erratum counterexample on `ℤ`: for `A = {0, 1} : Finset ℤ` and `K = 1`,
`#(A + A) = 3 ≤ 2 * K ^ C₁ * #A`, while `X = {0}` and `Y = {0, 1}` satisfy `#A / 2 ≤ #X` and
`E[X, Y] = 2 < 4 = #X * #Y ^ 2 / K ^ C₂` for every `C₁, C₂ : ℝ`. -/
theorem erratum_sh_pre_intr_pair_int (C₁ C₂ : ℝ) :
    let A : Finset ℤ := {0, 1}
    let K : ℝ := 1
    let X : Finset ℤ := {0}
    let Y : Finset ℤ := {0, 1}
    (#(A + A) : ℝ) ≤ 2 * K ^ C₁ * (#A : ℝ) ∧ X ⊆ A ∧ Y ⊆ A ∧
      (#A : ℝ) / 2 ≤ (#X : ℝ) ∧ (E[X, Y] : ℝ) < (#X : ℝ) * (#Y : ℝ) ^ 2 / K ^ C₂ := by
  let A : Finset ℤ := {0, 1}
  let K : ℝ := 1
  let X : Finset ℤ := {0}
  let Y : Finset ℤ := {0, 1}
  have hAcard : #A = 2 := by decide
  have hAAcard : #(A + A) = 3 := by decide
  have hXcard : #X = 1 := by decide
  have hYcard : #Y = 2 := by decide
  have hE : E[X, Y] = 2 := by decide
  dsimp only
  refine ⟨?_, by decide, by decide, ?_, ?_⟩
  · rw [show #(({0, 1} : Finset ℤ) + {0, 1}) = 3 from hAAcard,
      show #({0, 1} : Finset ℤ) = 2 from hAcard, Real.one_rpow]
    norm_num
  · rw [show #({0, 1} : Finset ℤ) = 2 from hAcard,
      show #({0} : Finset ℤ) = 1 from hXcard]
    norm_num
  · rw [show E[({0} : Finset ℤ), {0, 1}] = 2 from hE,
      show #({0} : Finset ℤ) = 1 from hXcard,
      show #({0, 1} : Finset ℤ) = 2 from hYcard, Real.one_rpow]
    norm_num

/-- Concrete strict-separation witness on `A = {0, 1, 2} : Finset ℤ` at `T = 4` for
`Papers.arxiv_2502_20702.addCommonEnergyRatio_chain`: `2 / 3 < 3 / 2 < 5 / 3`. -/
theorem addCommonEnergyRatio_chain_witness_int :
    let A : Finset ℤ := {0, 1, 2}
    let T : ℝ := 4
    2 ≤ T ∧
      disjointAddCommonEnergyRatio A ≤ addCommonEnergyRatio A 2 ∧
      addCommonEnergyRatio A 2 ≤ addCommonEnergyRatio A T ∧
      addCommonEnergyRatio A T ≤ (σ[A] : ℝ) ∧
      disjointAddCommonEnergyRatio A < addCommonEnergyRatio A 2 ∧
      addCommonEnergyRatio A 2 < (σ[A] : ℝ) := by
  let A : Finset ℤ := {0, 1, 2}
  have hchain := addCommonEnergyRatio_chain A (by norm_num : (2 : ℝ) ≤ 4)
  have hdisj : disjointAddCommonEnergyRatio A = 2 / 3 :=
    disjointAddCommonEnergyRatio_zero_one_two_int
  have h2 : addCommonEnergyRatio A 2 = 3 / 2 := addCommonEnergyRatio_zero_one_two_int
  have hσ : (σ[A] : ℝ) = 5 / 3 := by
    rw [cast_addConst, show #(A + A) = 5 by decide, show #A = 3 by decide]
    norm_num
  refine ⟨by norm_num, hchain.1, hchain.2.1, hchain.2.2, ?_, ?_⟩
  · linarith
  · linarith

/-- Concrete non-vacuity witness on `A = {0, 1, 2} : Finset ℤ` at `K = 2` for both directions
of `Papers.arxiv_2502_20702.balog_szemeredi_gowers_intr`. -/
theorem balog_szemeredi_gowers_intr_witness_int :
    let A : Finset ℤ := {0, 1, 2}
    let K : ℝ := 2
    (#A : ℝ) ^ 3 / K ^ (1 : ℝ) ≤ (E[A] : ℝ) ∧
    (∃ A' ⊆ A, (#(A' + A') : ℝ) ≤ (4096 : ℝ) ^ 2 * K ^ (8 : ℝ) * (#A : ℝ) ∧
      (1 / 4 : ℝ) * ((#A : ℝ) / K ^ (8 : ℝ)) ≤ (#A' : ℝ)) ∧
    (∃ A' ⊆ A, (#(A' + A') : ℝ) ≤ 2 * K ^ (1 : ℝ) * (#A : ℝ) ∧
      1 * ((#A : ℝ) / K ^ (1 : ℝ)) ≤ (#A' : ℝ)) ∧
    ((1 : ℝ) ^ 4 / 2) * ((#A : ℝ) ^ 3 / K ^ (5 : ℝ)) ≤ (E[A] : ℝ) := by
  let A : Finset ℤ := {0, 1, 2}
  let K : ℝ := 2
  have hAcard : #A = 3 := by decide
  have hAAcard : #(A + A) = 5 := by decide
  have hE : E[A] = 19 := by decide
  have hfwd_hyp : 1 * (#A : ℝ) ^ 3 / K ^ (1 : ℝ) ≤ (E[A] : ℝ) := by
    rw [hAcard, hE]
    norm_num [K]
  have hfwd := balog_szemeredi_gowers_rpow_forward (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) ≤ 1) A (by norm_num : (1 : ℝ) ≤ K) hfwd_hyp
  have hbwd_hyp : ∃ A' ⊆ A, (#(A' + A') : ℝ) ≤ 2 * K ^ (1 : ℝ) * (#A : ℝ) ∧
      1 * ((#A : ℝ) / K ^ (1 : ℝ)) ≤ (#A' : ℝ) := by
    refine ⟨A, Subset.rfl, ?_, ?_⟩
    · rw [hAAcard, hAcard]
      norm_num [K]
    · rw [hAcard]
      norm_num [K]
  have hbwd := balog_szemeredi_gowers_rpow_backward (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 1) A (by norm_num : (1 : ℝ) ≤ K) hbwd_hyp
  dsimp only [A, K] at hfwd_hyp hfwd hbwd_hyp hbwd ⊢
  refine ⟨?_, ?_, hbwd_hyp, ?_⟩
  · simpa only [one_mul] using hfwd_hyp
  · simpa only [one_pow, div_one, mul_one] using hfwd
  · simpa only [show (5 : ℝ) * 1 = 5 by norm_num] using hbwd

/-- Concrete non-vacuity witness on `A = {0, 1, 2} : Finset ℤ` at `K = 2` for both directions
of `Papers.arxiv_2502_20702.shkredov_common_energy_criterion`. -/
theorem shkredov_common_energy_criterion_witness_int :
    let A : Finset ℤ := {0, 1, 2}
    let K : ℝ := 2
    (#(A + A) : ℝ) ≤ 1 * K ^ (1 : ℝ) * (#A : ℝ) ∧
    (∀ X ⊆ A, ∀ Y ⊆ A, (#A : ℝ) / 2 ≤ (#X : ℝ) →
      (1 / 2 : ℝ) * ((#X : ℝ) * (#Y : ℝ) ^ 2 / K ^ (1 : ℝ)) ≤ (E[X, Y] : ℝ)) ∧
    (#(A + A) : ℝ) ≤ (69632 : ℝ) ^ 8 * (max 1 (1 / 2 : ℝ)⁻¹) ^ 50 * K ^ (50 : ℝ) * (#A : ℝ) := by
  let A : Finset ℤ := {0, 1, 2}
  let K : ℝ := 2
  have hAA : (#(A + A) : ℝ) ≤ 1 * K ^ (1 : ℝ) * (#A : ℝ) := by
    rw [show #(A + A) = 5 by decide, show #A = 3 by decide]
    norm_num [K]
  have hsub : ∀ X ⊆ A, ∀ Y ⊆ A, (#A : ℝ) / 2 ≤ (#X : ℝ) →
      (1 / 2 : ℝ) * ((#X : ℝ) * (#Y : ℝ) ^ 2 / K ^ (1 : ℝ)) ≤ (E[X, Y] : ℝ) := by
    simpa only [show (2 * (1 : ℝ))⁻¹ = 1 / 2 by norm_num] using
      card_add_self_to_subset_energy (by norm_num : (0 : ℝ) < 1)
        (by norm_num : (0 : ℝ) < K) hAA
  have hback := card_add_self_le_of_subset_energy (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ K) hsub
  dsimp only
  exact ⟨hAA, hsub, by simpa only [show (50 : ℝ) * 1 = 50 by norm_num] using hback⟩

end ErrataAndWitnesses

end Papers.arxiv_2502_20702
