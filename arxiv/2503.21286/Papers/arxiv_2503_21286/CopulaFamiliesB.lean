module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subarna Bhattacharjee, Aninda Kumar Nanda,
   Subhashree Patra, "Use of copula functions in error assessment due to deviation from
   dependence assumption", arXiv:2503.21286v1, https://arxiv.org/abs/2503.21286. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_21286.Foundations
public import PaperLib.Probability.Copula.Archimedean.Families
public import PaperLib.Probability.Copula.Archimedean.AliMikhailHaq
public import PaperLib.Statistics.Survival.LikelihoodRatio

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Copula Families B: Marshall–Olkin, Ali–Mikhail–Haq, and Fischer–Hinzmann Copulas

This module formalizes Sections 3.7–3.9 of `arXiv:2503.21286` on genuine copulas (`Copula`,
`MultivariateCopula d`) and dependent component lifetime models (`DependentComponentModel`).

## Source correspondence

- `\label{minl1}`, `\label{minl2}`: `monotoneOn_finset_inf'`, `antitoneOn_finset_inf'`,
  `monotoneOn_min`, `antitoneOn_min`.
- Section 3.7 (Marshall–Olkin `C_8`, Examples 3.4–3.5, Lemmas 3.1–3.2, Theorems 3.8–3.9,
  Remark 3.3, Corollary 3.1): `marshallOlkinFun`, `marshallOlkinCopula`,
  `marshallOlkinCopula_not_radiallySymmetric`, `theorem_3_7_marshallOlkin_parallel`,
  `theorem_3_7_marshallOlkin_series`, `theorem_3_7_survivalMarshallOlkin_series`,
  `theorem_3_7_survivalMarshallOlkin_parallel`, `example_3_7_1_marshallOlkin_bivExp`,
  `example_3_7_2_blockBasu_bivExp`.
- Section 3.8 (Ali–Mikhail–Haq `C_9`, Theorem 3.10): `amhFun`, `amhFun_div_prod_antitoneOn`,
  `amhFun_div_prod_monotoneOn`, `theorem_3_8_amh_pos`, `theorem_3_8_amh_neg`.
- Section 3.9 (Fischer–Hinzmann `C_{10}`, Theorems 3.11–3.12): `fischerHinzmannFun`,
  `fischerHinzmannOneCopula`, `theorem_3_9_fischerHinzmannOne`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2503_21286

/-! ### 1. Shared Monotonicity, Concavity-Ratio, and Multivariate Product Helpers -/

section SharedHelpers

/-- Pointwise finite infimum of monotone functions on `s` is monotone on `s`. -/
theorem monotoneOn_finset_inf' {ι : Type*} {S : Finset ι} (hS : S.Nonempty)
    {s : Set ℝ} {f : ι → ℝ → ℝ} (hf : ∀ i ∈ S, MonotoneOn (f i) s) :
    MonotoneOn (fun t ↦ S.inf' hS fun i ↦ f i t) s := by
  intro x hx y hy hxy
  rw [Finset.le_inf'_iff]
  intro i hi
  exact (Finset.inf'_le (fun j ↦ f j x) hi).trans (hf i hi hx hy hxy)

/-- Pointwise finite infimum of antitone functions on `s` is antitone on `s`. -/
theorem antitoneOn_finset_inf' {ι : Type*} {S : Finset ι} (hS : S.Nonempty)
    {s : Set ℝ} {f : ι → ℝ → ℝ} (hf : ∀ i ∈ S, AntitoneOn (f i) s) :
    AntitoneOn (fun t ↦ S.inf' hS fun i ↦ f i t) s := by
  intro x hx y hy hxy
  rw [Finset.le_inf'_iff]
  intro i hi
  exact (Finset.inf'_le (fun j ↦ f j y) hi).trans (hf i hi hx hy hxy)

/-- Pointwise minimum of two monotone functions on `s` is monotone on `s`. -/
theorem monotoneOn_min {s : Set ℝ} {f g : ℝ → ℝ} (hf : MonotoneOn f s) (hg : MonotoneOn g s) :
    MonotoneOn (fun t ↦ min (f t) (g t)) s :=
  fun _ hx _ hy hxy ↦ min_le_min (hf hx hy hxy) (hg hx hy hxy)

/-- Pointwise minimum of two antitone functions on `s` is antitone on `s`. -/
theorem antitoneOn_min {s : Set ℝ} {f g : ℝ → ℝ} (hf : AntitoneOn f s) (hg : AntitoneOn g s) :
    AntitoneOn (fun t ↦ min (f t) (g t)) s :=
  fun _ hx _ hy hxy ↦ min_le_min (hf hx hy hxy) (hg hx hy hxy)

/-- Ratio `(min_i u_i(t)) / ∏_i u_i(t)` is antitone on `s` when each `u_i` is positive and
monotone on `s`. -/
theorem min_div_prod_antitoneOn {d : ℕ} [NeZero d] {s : Set ℝ} {u : Fin d → ℝ → ℝ}
    (hpos : ∀ i, ∀ t ∈ s, 0 < u i t) (hmono : ∀ i, MonotoneOn (u i) s) :
    AntitoneOn
      (fun t ↦ (Finset.univ.inf' Finset.univ_nonempty fun i ↦ u i t) / ∏ i : Fin d, u i t) s := by
  intro x hx y hy hxy
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i ↦ u i x)
  have hprod_x : ∏ i : Fin d, u i x = u k x * ∏ i ∈ Finset.univ.erase k, u i x :=
    (Finset.mul_prod_erase Finset.univ (fun i ↦ u i x) (Finset.mem_univ k)).symm
  have hprod_y : ∏ i : Fin d, u i y = u k y * ∏ i ∈ Finset.univ.erase k, u i y :=
    (Finset.mul_prod_erase Finset.univ (fun i ↦ u i y) (Finset.mem_univ k)).symm
  have hPx_pos : 0 < ∏ i ∈ Finset.univ.erase k, u i x :=
    Finset.prod_pos fun i _ ↦ hpos i x hx
  have hPy_pos : 0 < ∏ i ∈ Finset.univ.erase k, u i y :=
    Finset.prod_pos fun i _ ↦ hpos i y hy
  have hle_prod : ∏ i ∈ Finset.univ.erase k, u i x ≤ ∏ i ∈ Finset.univ.erase k, u i y :=
    Finset.prod_le_prod₀ (fun i _ ↦ (hpos i x hx).le) fun i _ ↦ hmono i hx hy hxy
  have hk_y : Finset.univ.inf' Finset.univ_nonempty (fun i ↦ u i y) ≤ u k y :=
    Finset.inf'_le (fun i ↦ u i y) (Finset.mem_univ k)
  calc (Finset.univ.inf' Finset.univ_nonempty fun i ↦ u i y) / ∏ i : Fin d, u i y
      ≤ u k y / ∏ i : Fin d, u i y :=
        div_le_div_of_nonneg_right hk_y (hprod_y ▸ (mul_pos (hpos k y hy) hPy_pos).le)
    _ = 1 / ∏ i ∈ Finset.univ.erase k, u i y := by
        rw [hprod_y, div_mul_eq_div_div, div_self (hpos k y hy).ne']
    _ ≤ 1 / ∏ i ∈ Finset.univ.erase k, u i x := one_div_le_one_div_of_le hPx_pos hle_prod
    _ = u k x / (u k x * ∏ i ∈ Finset.univ.erase k, u i x) := by
        rw [div_mul_eq_div_div, div_self (hpos k x hx).ne']
    _ = (Finset.univ.inf' Finset.univ_nonempty fun i ↦ u i x) / ∏ i : Fin d, u i x := by
        rw [hk, ← hprod_x]

/-- Ratio `(min_i u_i(t)) / ∏_i u_i(t)` is monotone on `s` when each `u_i` is positive and
antitone on `s`. -/
theorem min_div_prod_monotoneOn {d : ℕ} [NeZero d] {s : Set ℝ} {u : Fin d → ℝ → ℝ}
    (hpos : ∀ i, ∀ t ∈ s, 0 < u i t) (hanti : ∀ i, AntitoneOn (u i) s) :
    MonotoneOn
      (fun t ↦ (Finset.univ.inf' Finset.univ_nonempty fun i ↦ u i t) / ∏ i : Fin d, u i t) s := by
  intro x hx y hy hxy
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i ↦ u i y)
  have hprod_x : ∏ i : Fin d, u i x = u k x * ∏ i ∈ Finset.univ.erase k, u i x :=
    (Finset.mul_prod_erase Finset.univ (fun i ↦ u i x) (Finset.mem_univ k)).symm
  have hprod_y : ∏ i : Fin d, u i y = u k y * ∏ i ∈ Finset.univ.erase k, u i y :=
    (Finset.mul_prod_erase Finset.univ (fun i ↦ u i y) (Finset.mem_univ k)).symm
  have hPx_pos : 0 < ∏ i ∈ Finset.univ.erase k, u i x :=
    Finset.prod_pos fun i _ ↦ hpos i x hx
  have hPy_pos : 0 < ∏ i ∈ Finset.univ.erase k, u i y :=
    Finset.prod_pos fun i _ ↦ hpos i y hy
  have hle_prod : ∏ i ∈ Finset.univ.erase k, u i y ≤ ∏ i ∈ Finset.univ.erase k, u i x :=
    Finset.prod_le_prod₀ (fun i _ ↦ (hpos i y hy).le) fun i _ ↦ hanti i hx hy hxy
  have hk_x : Finset.univ.inf' Finset.univ_nonempty (fun i ↦ u i x) ≤ u k x :=
    Finset.inf'_le (fun i ↦ u i x) (Finset.mem_univ k)
  calc (Finset.univ.inf' Finset.univ_nonempty fun i ↦ u i x) / ∏ i : Fin d, u i x
      ≤ u k x / ∏ i : Fin d, u i x :=
        div_le_div_of_nonneg_right hk_x (hprod_x ▸ (mul_pos (hpos k x hx) hPx_pos).le)
    _ = 1 / ∏ i ∈ Finset.univ.erase k, u i x := by
        rw [hprod_x, div_mul_eq_div_div, div_self (hpos k x hx).ne']
    _ ≤ 1 / ∏ i ∈ Finset.univ.erase k, u i y := one_div_le_one_div_of_le hPy_pos hle_prod
    _ = u k y / (u k y * ∏ i ∈ Finset.univ.erase k, u i y) := by
        rw [div_mul_eq_div_div, div_self (hpos k y hy).ne']
    _ = (Finset.univ.inf' Finset.univ_nonempty fun i ↦ u i y) / ∏ i : Fin d, u i y := by
        rw [hk, ← hprod_y]

private lemma survival_equivBivariate_symm (C : Copula) :
    (MultivariateCopula.equivBivariate.symm C).survival =
      MultivariateCopula.equivBivariate.symm C.survival := by
  apply MultivariateCopula.equivBivariate.injective
  rw [MultivariateCopula.equivBivariate_survival, OrderIso.apply_symm_apply,
    OrderIso.apply_symm_apply]

private lemma concaveOn_min {s : Set ℝ} {f g : ℝ → ℝ}
    (hf : ConcaveOn ℝ s f) (hg : ConcaveOn ℝ s g) :
    ConcaveOn ℝ s (fun x ↦ min (f x) (g x)) :=
  ⟨hf.1, fun _ hx _ hy _ _ ha hb hab ↦ le_min
    ((add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hb)).trans (hf.2 hx hy ha hb hab))
    ((add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) ha)
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)).trans (hg.2 hx hy ha hb hab))⟩

private lemma parallelCopulaRatio_antitoneOn_of_slope_anti
    (M : DependentComponentModel 2) (C : Copula)
    (hcop : M.copula = MultivariateCopula.equivBivariate.symm C)
    (h1 : ∀ v : unitInterval, 0 < (v : ℝ) →
      AntitoneOn (fun x : ℝ ↦ (C.cdf x v - C.cdf 0 v) / x) (Set.Ioc 0 1))
    (h2 : ∀ u : unitInterval, 0 < (u : ℝ) →
      AntitoneOn (fun y : ℝ ↦ (C.cdf u y - C.cdf u 0) / y) (Set.Ioc 0 1)) :
    AntitoneOn M.parallelCopulaRatio
      {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin 2, cdf (M.marginal i) t} := by
  intro s hs t ht hst
  simp only [Set.mem_ofPred_eq, Fin.prod_univ_two] at hs ht
  have hsu : 0 < cdf (M.marginal 0) s ∧ 0 < cdf (M.marginal 1) s :=
    ⟨pos_of_mul_pos_left hs.2 (cdf_nonneg _ _), pos_of_mul_pos_right hs.2 (cdf_nonneg _ _)⟩
  have htu : 0 < cdf (M.marginal 0) t ∧ 0 < cdf (M.marginal 1) t :=
    ⟨pos_of_mul_pos_left ht.2 (cdf_nonneg _ _), pos_of_mul_pos_right ht.2 (cdf_nonneg _ _)⟩
  let u₀ := cdfUnit (M.marginal 0) s
  let v₀ := cdfUnit (M.marginal 1) s
  let u₁ := cdfUnit (M.marginal 0) t
  let v₁ := cdfUnit (M.marginal 1) t
  have hu₀ : (u₀ : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨by simpa [u₀] using hsu.1, unitInterval.le_one _⟩
  have hv₀ : (v₀ : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨by simpa [v₀] using hsu.2, unitInterval.le_one _⟩
  have hu₁ : (u₁ : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨by simpa [u₁] using htu.1, unitInterval.le_one _⟩
  have hv₁ : (v₁ : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨by simpa [v₁] using htu.2, unitInterval.le_one _⟩
  have hu_le : (u₀ : ℝ) ≤ u₁ := by simpa [u₀, u₁] using monotone_cdf (M.marginal 0) hst
  have hv_le : (v₀ : ℝ) ≤ v₁ := by simpa [v₀, v₁] using monotone_cdf (M.marginal 1) hst
  have step1 : C u₁ v₀ / ((u₁ : ℝ) * v₀) ≤ C u₀ v₀ / ((u₀ : ℝ) * v₀) := by
    have hs1 := h1 v₀ hv₀.1 hu₀ hu₁ hu_le
    dsimp only at hs1
    have hz : C.cdf 0 v₀ = 0 := C.cdf_of_nonpos_left le_rfl v₀
    rw [hz, sub_zero, sub_zero, C.cdf_coe, C.cdf_coe] at hs1
    calc C u₁ v₀ / ((u₁ : ℝ) * v₀) = (C u₁ v₀ / u₁) / v₀ := by rw [div_div]
      _ ≤ (C u₀ v₀ / u₀) / v₀ := div_le_div_of_nonneg_right hs1 hv₀.1.le
      _ = C u₀ v₀ / ((u₀ : ℝ) * v₀) := by rw [div_div]
  have step2 : C u₁ v₁ / ((u₁ : ℝ) * v₁) ≤ C u₁ v₀ / ((u₁ : ℝ) * v₀) := by
    have hs2 := h2 u₁ hu₁.1 hv₀ hv₁ hv_le
    dsimp only at hs2
    have hz : C.cdf u₁ 0 = 0 := C.cdf_of_nonpos_right u₁ le_rfl
    rw [hz, sub_zero, sub_zero, C.cdf_coe, C.cdf_coe] at hs2
    calc C u₁ v₁ / ((u₁ : ℝ) * v₁) = (C u₁ v₁ / v₁) / u₁ := by rw [mul_comm (u₁ : ℝ), div_div]
      _ ≤ (C u₁ v₀ / v₀) / u₁ := div_le_div_of_nonneg_right hs2 hu₁.1.le
      _ = C u₁ v₀ / ((u₁ : ℝ) * v₀) := by rw [mul_comm (u₁ : ℝ), div_div]
  simp only [DependentComponentModel.parallelCopulaRatio_apply, hcop, Fin.prod_univ_two,
    MultivariateCopula.equivBivariate_symm_apply]
  simpa only [u₀, v₀, u₁, v₁, coe_cdfUnit] using step2.trans step1

private lemma seriesSurvivalCopulaRatio_monotoneOn_of_slope_anti
    (M : DependentComponentModel 2) (C : Copula)
    (hcop : M.copula = MultivariateCopula.equivBivariate.symm C)
    (h1 : ∀ v : unitInterval, (v : ℝ) < 1 →
      AntitoneOn (fun x : ℝ ↦ (C.cdf 1 v - C.cdf x v) / (1 - x)) (Set.Ico 0 1))
    (h2 : ∀ u : unitInterval, (u : ℝ) < 1 →
      AntitoneOn (fun y : ℝ ↦ (C.cdf u 1 - C.cdf u y) / (1 - y)) (Set.Ico 0 1)) :
    MonotoneOn M.seriesSurvivalCopulaRatio
      {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin 2, survivalFun (M.marginal i) t} := by
  intro s hs t ht hst
  simp only [Set.mem_ofPred_eq, Fin.prod_univ_two] at hs ht
  have hs_pos : 0 < survivalFun (M.marginal 0) s ∧ 0 < survivalFun (M.marginal 1) s :=
    ⟨pos_of_mul_pos_left hs.2 (survivalFun_nonneg _ _),
      pos_of_mul_pos_right hs.2 (survivalFun_nonneg _ _)⟩
  have ht_pos : 0 < survivalFun (M.marginal 0) t ∧ 0 < survivalFun (M.marginal 1) t :=
    ⟨pos_of_mul_pos_left ht.2 (survivalFun_nonneg _ _),
      pos_of_mul_pos_right ht.2 (survivalFun_nonneg _ _)⟩
  let u₀ := cdfUnit (M.marginal 0) s
  let v₀ := cdfUnit (M.marginal 1) s
  let u₁ := cdfUnit (M.marginal 0) t
  let v₁ := cdfUnit (M.marginal 1) t
  have hu₀ : (u₀ : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨unitInterval.nonneg _, by
    simpa [u₀, survivalFun_def] using hs_pos.1⟩
  have hv₀ : (v₀ : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨unitInterval.nonneg _, by
    simpa [v₀, survivalFun_def] using hs_pos.2⟩
  have hu₁ : (u₁ : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨unitInterval.nonneg _, by
    simpa [u₁, survivalFun_def] using ht_pos.1⟩
  have hv₁ : (v₁ : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨unitInterval.nonneg _, by
    simpa [v₁, survivalFun_def] using ht_pos.2⟩
  have hu_le : (u₀ : ℝ) ≤ u₁ := by simpa [u₀, u₁] using monotone_cdf (M.marginal 0) hst
  have hv_le : (v₀ : ℝ) ≤ v₁ := by simpa [v₀, v₁] using monotone_cdf (M.marginal 1) hst
  have hform1 (x y : unitInterval) (hx : (x : ℝ) < 1) (hy : (y : ℝ) < 1) :
      C.survival (unitInterval.symm x) (unitInterval.symm y) / ((1 - (x : ℝ)) * (1 - y)) =
        (1 - (C.cdf 1 y - C.cdf x y) / (1 - x)) / (1 - y) := by
    rw [Copula.survival_apply, unitInterval.coe_symm_eq, unitInterval.coe_symm_eq,
      unitInterval.symm_symm, unitInterval.symm_symm, C.cdf_of_one_le_left le_rfl,
      Set.projIcc_val, C.cdf_coe]
    have hx0 : (1 - (x : ℝ)) ≠ 0 := (sub_pos.mpr hx).ne'
    have hy0 : (1 - (y : ℝ)) ≠ 0 := (sub_pos.mpr hy).ne'
    field_simp [hx0, hy0]; ring
  have hform2 (x y : unitInterval) (hx : (x : ℝ) < 1) (hy : (y : ℝ) < 1) :
      C.survival (unitInterval.symm x) (unitInterval.symm y) / ((1 - (x : ℝ)) * (1 - y)) =
        (1 - (C.cdf x 1 - C.cdf x y) / (1 - y)) / (1 - x) := by
    rw [Copula.survival_apply, unitInterval.coe_symm_eq, unitInterval.coe_symm_eq,
      unitInterval.symm_symm, unitInterval.symm_symm, C.cdf_of_one_le_right _ le_rfl,
      Set.projIcc_val, C.cdf_coe]
    have hx0 : (1 - (x : ℝ)) ≠ 0 := (sub_pos.mpr hx).ne'
    have hy0 : (1 - (y : ℝ)) ≠ 0 := (sub_pos.mpr hy).ne'
    field_simp [hx0, hy0]; ring
  have step1 :
      C.survival (unitInterval.symm u₀) (unitInterval.symm v₀) / ((1 - (u₀ : ℝ)) * (1 - v₀)) ≤
        C.survival (unitInterval.symm u₁) (unitInterval.symm v₀) / ((1 - (u₁ : ℝ)) * (1 - v₀)) := by
    rw [hform1 u₀ v₀ hu₀.2 hv₀.2, hform1 u₁ v₀ hu₁.2 hv₀.2]
    refine div_le_div_of_nonneg_right (sub_le_sub_left (h1 v₀ hv₀.2 hu₀ hu₁ hu_le) 1) ?_
    exact sub_nonneg.mpr hv₀.2.le
  have step2 :
      C.survival (unitInterval.symm u₁) (unitInterval.symm v₀) / ((1 - (u₁ : ℝ)) * (1 - v₀)) ≤
        C.survival (unitInterval.symm u₁) (unitInterval.symm v₁) / ((1 - (u₁ : ℝ)) * (1 - v₁)) := by
    rw [hform2 u₁ v₀ hu₁.2 hv₀.2, hform2 u₁ v₁ hu₁.2 hv₁.2]
    refine div_le_div_of_nonneg_right (sub_le_sub_left (h2 u₁ hu₁.2 hv₀ hv₁ hv_le) 1) ?_
    exact sub_nonneg.mpr hu₁.2.le
  simp only [DependentComponentModel.seriesSurvivalCopulaRatio_apply, hcop,
    survival_equivBivariate_symm, Fin.prod_univ_two,
    MultivariateCopula.equivBivariate_symm_apply, survivalFun_def]
  simpa only [u₀, v₀, u₁, v₁, coe_cdfUnit] using step1.trans step2

end SharedHelpers

/-! ### 2. Section 3.7: Marshall–Olkin Copula and Bivariate Exponential -/

section MarshallOlkin

/-- Multivariate Marshall–Olkin copula expression
`(∏ i, u_i) * min_i u_i^{-α_i}` (with negative exponent `-α_i`). -/
def marshallOlkinFun (d : ℕ) [NeZero d] (α : Fin d → ℝ) (u : Fin d → unitInterval) : ℝ :=
  (∏ i : Fin d, (u i : ℝ)) *
    Finset.univ.inf' Finset.univ_nonempty fun i ↦ (u i : ℝ) ^ (-α i)

/-- Definitional expansion of `marshallOlkinFun`. -/
theorem marshallOlkinFun_def (d : ℕ) [NeZero d] (α : Fin d → ℝ) (u : Fin d → unitInterval) :
    marshallOlkinFun d α u =
      (∏ i : Fin d, (u i : ℝ)) *
        Finset.univ.inf' Finset.univ_nonempty fun i ↦ (u i : ℝ) ^ (-α i) := by rfl

/-- Pointwise evaluation of `marshallOlkinFun`. -/
@[simp, grind =]
theorem marshallOlkinFun_apply (d : ℕ) [NeZero d] (α : Fin d → ℝ) (u : Fin d → unitInterval) :
    marshallOlkinFun d α u =
      (∏ i : Fin d, (u i : ℝ)) *
        Finset.univ.inf' Finset.univ_nonempty fun i ↦ (u i : ℝ) ^ (-α i) := by rfl

/-- On `{u | ∀ i, 0 < u i}`, `marshallOlkinFun d α u / ∏ i, u i` simplifies to
`min_i u_i^{-α_i}`. -/
theorem marshallOlkinFun_div_prod_eq {d : ℕ} [NeZero d] (α : Fin d → ℝ)
    {u : Fin d → unitInterval} (hu : ∀ i, 0 < (u i : ℝ)) :
    marshallOlkinFun d α u / ∏ i : Fin d, (u i : ℝ) =
      Finset.univ.inf' Finset.univ_nonempty fun i ↦ (u i : ℝ) ^ (-α i) := by
  have hprod : 0 < ∏ i : Fin d, (u i : ℝ) := Finset.prod_pos fun i _ ↦ hu i
  rw [marshallOlkinFun_apply, mul_div_cancel_left₀ _ hprod.ne']

/-- For `∀ i, 0 ≤ α i`, `u ↦ marshallOlkinFun d α u / ∏ i, u i` is coordinatewise antitone on
the strictly positive orthant `{u | ∀ i, 0 < u i}`. -/
theorem marshallOlkinFun_div_prod_antitoneOn {d : ℕ} [NeZero d] (α : Fin d → ℝ)
    (hα : ∀ i, 0 ≤ α i) :
    AntitoneOn (fun u : Fin d → unitInterval ↦ marshallOlkinFun d α u / ∏ i : Fin d, (u i : ℝ))
      {u : Fin d → unitInterval | ∀ i, 0 < (u i : ℝ)} := by
  intro u hu v hv huv
  dsimp only
  rw [marshallOlkinFun_div_prod_eq α hu, marshallOlkinFun_div_prod_eq α hv, Finset.le_inf'_iff]
  intro i hi
  exact (Finset.inf'_le (fun j ↦ (v j : ℝ) ^ (-α j)) hi).trans
    (Real.rpow_le_rpow_of_nonpos (hu i) (huv i) (neg_nonpos.mpr (hα i)))

private lemma marshallOlkin_branch1_le {u₁ u₂ v₁ v₂ α₁ α₂ : ℝ}
    (hα₁ : α₁ ∈ Set.Icc (0 : ℝ) 1) (hα₂ : α₂ ∈ Set.Icc (0 : ℝ) 1)
    (hu₁ : 0 < u₁) (hu : u₁ ≤ u₂) (hv₁ : 0 < v₁) (hv : v₁ ≤ v₂)
    (hcmp : u₁ * v₁ ^ (1 - α₂) ≤ u₁ ^ (1 - α₁) * v₁) :
    u₁ * (v₂ ^ (1 - α₂) - v₁ ^ (1 - α₂)) ≤ u₂ ^ (1 - α₁) * (v₂ - v₁) := by
  have hv₂ : 0 < v₂ := hv₁.trans_le hv
  have h1 : (v₂ ^ (1 - α₂) - v₁ ^ (1 - α₂)) * v₁ ^ α₂ ≤ v₂ - v₁ := by
    rw [sub_mul, ← Real.rpow_add hv₁, show (1 - α₂) + α₂ = 1 by ring, Real.rpow_one]
    have hpow : v₁ ^ α₂ ≤ v₂ ^ α₂ := Real.rpow_le_rpow hv₁.le hv hα₂.1
    have hmul : v₂ ^ (1 - α₂) * v₁ ^ α₂ ≤ v₂ ^ (1 - α₂) * v₂ ^ α₂ :=
      mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hv₂.le _)
    rw [← Real.rpow_add hv₂, show (1 - α₂) + α₂ = 1 by ring, Real.rpow_one] at hmul
    linarith
  have h2 : u₁ * v₁ ^ (-α₂) ≤ u₁ ^ (1 - α₁) := by
    have hdiv := div_le_div_of_nonneg_right hcmp hv₁.le
    rw [mul_div_assoc, ← Real.rpow_sub_one hv₁.ne', show (1 - α₂) - 1 = -α₂ by ring,
      mul_div_cancel_right₀ _ hv₁.ne'] at hdiv
    exact hdiv
  have h3 : u₁ ^ (1 - α₁) ≤ u₂ ^ (1 - α₁) :=
    Real.rpow_le_rpow hu₁.le hu (sub_nonneg.mpr hα₁.2)
  have h5 : v₂ ^ (1 - α₂) - v₁ ^ (1 - α₂) ≤ (v₂ - v₁) * v₁ ^ (-α₂) := by
    have hp := div_le_div_of_nonneg_right h1 (Real.rpow_pos_of_pos hv₁ α₂).le
    rw [mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hv₁ α₂).ne', div_eq_mul_inv,
      ← Real.rpow_neg hv₁.le] at hp
    exact hp
  calc u₁ * (v₂ ^ (1 - α₂) - v₁ ^ (1 - α₂))
      ≤ u₁ * ((v₂ - v₁) * v₁ ^ (-α₂)) := mul_le_mul_of_nonneg_left h5 hu₁.le
    _ = (u₁ * v₁ ^ (-α₂)) * (v₂ - v₁) := by ring
    _ ≤ u₂ ^ (1 - α₁) * (v₂ - v₁) :=
        mul_le_mul_of_nonneg_right (h2.trans h3) (sub_nonneg.mpr hv)

private lemma marshallOlkin_rectVol_left {u₁ u₂ v₁ v₂ α₁ α₂ : ℝ}
    (hα₁ : α₁ ∈ Set.Icc (0 : ℝ) 1) (hα₂ : α₂ ∈ Set.Icc (0 : ℝ) 1)
    (hu₁ : 0 < u₁) (hu : u₁ ≤ u₂) (hv₁ : 0 < v₁) (hv : v₁ ≤ v₂)
    (h22 : u₂ ^ (1 - α₁) * v₂ ≤ u₂ * v₂ ^ (1 - α₂)) :
    0 ≤ min (u₂ ^ (1 - α₁) * v₂) (u₂ * v₂ ^ (1 - α₂)) -
      min (u₂ ^ (1 - α₁) * v₁) (u₂ * v₁ ^ (1 - α₂)) -
      min (u₁ ^ (1 - α₁) * v₂) (u₁ * v₂ ^ (1 - α₂)) +
      min (u₁ ^ (1 - α₁) * v₁) (u₁ * v₁ ^ (1 - α₂)) := by
  let g₁ (x y : ℝ) : ℝ := x ^ (1 - α₁) * y
  let g₂ (x y : ℝ) : ℝ := x * y ^ (1 - α₂)
  have hu₂ : 0 ≤ u₂ := hu₁.le.trans hu
  have hv₂ : 0 < v₂ := hv₁.trans_le hv
  have h21 : g₁ u₂ v₁ ≤ g₂ u₂ v₁ := by
    dsimp only [g₁, g₂] at h22 ⊢
    calc u₂ ^ (1 - α₁) * v₁ = (u₂ ^ (1 - α₁) * v₂) * (v₁ / v₂) := by field_simp [hv₂.ne']
      _ ≤ (u₂ * v₂ ^ (1 - α₂)) * (v₁ / v₂) :=
          mul_le_mul_of_nonneg_right h22 (div_nonneg hv₁.le hv₂.le)
      _ = u₂ * v₁ * v₂ ^ (-α₂) := by
          have hsub : v₂ ^ (1 - α₂) / v₂ = v₂ ^ (-α₂) := by
            rw [← Real.rpow_sub_one hv₂.ne', show (1 - α₂) - 1 = -α₂ by ring]
          calc u₂ * v₂ ^ (1 - α₂) * (v₁ / v₂)
              = u₂ * v₁ * (v₂ ^ (1 - α₂) / v₂) := by ring
            _ = u₂ * v₁ * v₂ ^ (-α₂) := by rw [hsub]
      _ ≤ u₂ * v₁ * v₁ ^ (-α₂) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hv₁ hv (neg_nonpos.mpr hα₂.1))
            (mul_nonneg hu₂ hv₁.le)
      _ = u₂ * v₁ ^ (1 - α₂) := by
          rw [mul_assoc, show (1 - α₂ : ℝ) = 1 + -α₂ by ring, Real.rpow_add hv₁,
            Real.rpow_one]
  change 0 ≤ min (g₁ u₂ v₂) (g₂ u₂ v₂) - min (g₁ u₂ v₁) (g₂ u₂ v₁) -
    min (g₁ u₁ v₂) (g₂ u₁ v₂) + min (g₁ u₁ v₁) (g₂ u₁ v₁)
  rw [min_eq_left h22, min_eq_left h21]
  rcases le_total (g₁ u₁ v₁) (g₂ u₁ v₁) with h11 | h11
  · rw [min_eq_left h11]
    have hg₁ : g₁ u₁ v₂ - g₁ u₁ v₁ ≤ g₁ u₂ v₂ - g₁ u₂ v₁ := by
      have : 0 ≤ (u₂ ^ (1 - α₁) - u₁ ^ (1 - α₁)) * (v₂ - v₁) :=
        mul_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hu₁.le hu (sub_nonneg.mpr hα₁.2)))
          (sub_nonneg.mpr hv)
      dsimp only [g₁]; linarith
    have hm : min (g₁ u₁ v₂) (g₂ u₁ v₂) ≤ g₁ u₁ v₂ := min_le_left _ _
    linarith [min_eq_left h22]
  · have h12 : g₂ u₁ v₂ ≤ g₁ u₁ v₂ := by
      dsimp only [g₁, g₂] at h11 ⊢
      calc u₁ * v₂ ^ (1 - α₂) = (u₁ * v₁ ^ (1 - α₂)) * (v₂ / v₁) ^ (1 - α₂) := by
            rw [mul_assoc, ← Real.mul_rpow hv₁.le (div_nonneg hv₂.le hv₁.le),
              mul_div_cancel₀ _ hv₁.ne']
        _ ≤ (u₁ ^ (1 - α₁) * v₁) * (v₂ / v₁) ^ (1 - α₂) :=
            mul_le_mul_of_nonneg_right h11 (Real.rpow_nonneg (div_nonneg hv₂.le hv₁.le) _)
        _ = u₁ ^ (1 - α₁) * v₂ * (v₁ / v₂) ^ α₂ := by
            rw [Real.div_rpow hv₂.le hv₁.le, Real.div_rpow hv₁.le hv₂.le]
            have hpow_v1 : v₁ ^ α₂ * v₁ ^ (1 - α₂) = v₁ := by
              rw [← Real.rpow_add hv₁, show α₂ + (1 - α₂) = 1 by ring, Real.rpow_one]
            have hpow_v2 : v₂ ^ α₂ * v₂ ^ (1 - α₂) = v₂ := by
              rw [← Real.rpow_add hv₂, show α₂ + (1 - α₂) = 1 by ring, Real.rpow_one]
            field_simp [(Real.rpow_pos_of_pos hv₁ (1 - α₂)).ne',
              (Real.rpow_pos_of_pos hv₂ α₂).ne']
            calc v₁ * v₂ ^ (1 - α₂) * v₂ ^ α₂ = v₁ * (v₂ ^ α₂ * v₂ ^ (1 - α₂)) := by ring
              _ = v₁ * v₂ := by rw [hpow_v2]
              _ = v₂ * (v₁ ^ α₂ * v₁ ^ (1 - α₂)) := by rw [hpow_v1]; ring
              _ = v₁ ^ (1 - α₂) * v₂ * v₁ ^ α₂ := by ring
        _ ≤ u₁ ^ (1 - α₁) * v₂ * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Real.rpow_nonneg hu₁.le _) hv₂.le)
            exact Real.rpow_le_one (div_nonneg hv₁.le hv₂.le) ((div_le_one hv₂).mpr hv) hα₂.1
        _ = u₁ ^ (1 - α₁) * v₂ := mul_one _
    rw [min_eq_right h11, min_eq_right h12]
    have hbr := marshallOlkin_branch1_le hα₁ hα₂ hu₁ hu hv₁ hv h11
    dsimp only [g₁, g₂] at *; linarith

private lemma marshallOlkin_rectVol_aux {u₁ u₂ v₁ v₂ α₁ α₂ : ℝ}
    (hα₁ : α₁ ∈ Set.Icc (0 : ℝ) 1) (hα₂ : α₂ ∈ Set.Icc (0 : ℝ) 1)
    (hu₁ : 0 ≤ u₁) (hu : u₁ ≤ u₂) (hv₁ : 0 ≤ v₁) (hv : v₁ ≤ v₂) :
    0 ≤ min (u₂ ^ (1 - α₁) * v₂) (u₂ * v₂ ^ (1 - α₂)) -
      min (u₂ ^ (1 - α₁) * v₁) (u₂ * v₁ ^ (1 - α₂)) -
      min (u₁ ^ (1 - α₁) * v₂) (u₁ * v₂ ^ (1 - α₂)) +
      min (u₁ ^ (1 - α₁) * v₁) (u₁ * v₁ ^ (1 - α₂)) := by
  rcases hu₁.eq_or_lt with rfl | hu₁_pos
  · have hmin0 (v : ℝ) (hv0 : 0 ≤ v) :
        min ((0 : ℝ) ^ (1 - α₁) * v) ((0 : ℝ) * v ^ (1 - α₂)) = 0 := by
      rw [zero_mul]; exact min_eq_right (mul_nonneg (Real.rpow_nonneg le_rfl _) hv0)
    rw [hmin0 v₂ (hv₁.trans hv), hmin0 v₁ hv₁, sub_zero, add_zero, sub_nonneg]
    exact min_le_min
      (mul_le_mul_of_nonneg_left hv (Real.rpow_nonneg (le_trans le_rfl hu) _))
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hv₁ hv (sub_nonneg.mpr hα₂.2)) hu)
  · rcases hv₁.eq_or_lt with rfl | hv₁_pos
    · have hmin0 (u : ℝ) (hu0 : 0 ≤ u) :
          min (u ^ (1 - α₁) * (0 : ℝ)) (u * (0 : ℝ) ^ (1 - α₂)) = 0 := by
        rw [mul_zero]; exact min_eq_left (mul_nonneg hu0 (Real.rpow_nonneg le_rfl _))
      rw [hmin0 u₂ (hu₁_pos.le.trans hu), hmin0 u₁ hu₁_pos.le, sub_zero, add_zero, sub_nonneg]
      exact min_le_min
        (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hu₁_pos.le hu (sub_nonneg.mpr hα₁.2)) hv)
        (mul_le_mul_of_nonneg_right hu (Real.rpow_nonneg hv _))
    · rcases le_total (u₂ ^ (1 - α₁) * v₂) (u₂ * v₂ ^ (1 - α₂)) with h22 | h22
      · exact marshallOlkin_rectVol_left hα₁ hα₂ hu₁_pos hu hv₁_pos hv h22
      · have hsymm := marshallOlkin_rectVol_left hα₂ hα₁ hv₁_pos hv hu₁_pos hu
          (by simpa [mul_comm] using h22)
        have hperm : min (v₂ ^ (1 - α₂) * u₂) (v₂ * u₂ ^ (1 - α₁)) -
              min (v₂ ^ (1 - α₂) * u₁) (v₂ * u₁ ^ (1 - α₁)) -
              min (v₁ ^ (1 - α₂) * u₂) (v₁ * u₂ ^ (1 - α₁)) +
              min (v₁ ^ (1 - α₂) * u₁) (v₁ * u₁ ^ (1 - α₁)) =
            min (u₂ ^ (1 - α₁) * v₂) (u₂ * v₂ ^ (1 - α₂)) -
              min (u₂ ^ (1 - α₁) * v₁) (u₂ * v₁ ^ (1 - α₂)) -
              min (u₁ ^ (1 - α₁) * v₂) (u₁ * v₂ ^ (1 - α₂)) +
              min (u₁ ^ (1 - α₁) * v₁) (u₁ * v₁ ^ (1 - α₂)) := by
          simp only [min_comm, mul_comm]; ring
        linarith

/-- The bivariate **Marshall–Olkin copula**
`C^{MO}_{α₁, α₂}(u, v) = min(u^{1 - α₁} v, u v^{1 - α₂})` for `α₁, α₂ ∈ [0, 1]`. -/
def marshallOlkinCopula (α₁ α₂ : ℝ) (hα₁ : α₁ ∈ Set.Icc (0 : ℝ) 1)
    (hα₂ : α₂ ∈ Set.Icc (0 : ℝ) 1) : Copula where
  toFun u v := min ((u : ℝ) ^ (1 - α₁) * (v : ℝ)) ((u : ℝ) * (v : ℝ) ^ (1 - α₂))
  zero_right' u := by
    simp only [Set.Icc.coe_zero, mul_zero]
    exact min_eq_left (mul_nonneg (unitInterval.nonneg u) (Real.rpow_nonneg le_rfl _))
  zero_left' v := by
    simp only [Set.Icc.coe_zero, zero_mul]
    exact min_eq_right (mul_nonneg (Real.rpow_nonneg le_rfl _) (unitInterval.nonneg v))
  one_right' u := by
    simp only [Set.Icc.coe_one, mul_one, Real.one_rpow]
    rcases (unitInterval.nonneg u).eq_or_lt with hu0 | hu_pos
    · rw [← hu0]
      exact min_eq_right (Real.rpow_nonneg le_rfl _)
    · have hle : (u : ℝ) ≤ (u : ℝ) ^ (1 - α₁) := by
        simpa using Real.rpow_le_rpow_of_exponent_ge hu_pos (unitInterval.le_one u)
          (by linarith [hα₁.1] : 1 - α₁ ≤ 1)
      exact min_eq_right hle
  one_left' v := by
    simp only [Set.Icc.coe_one, one_mul, Real.one_rpow]
    rcases (unitInterval.nonneg v).eq_or_lt with hv0 | hv_pos
    · rw [← hv0]
      exact min_eq_left (Real.rpow_nonneg le_rfl _)
    · have hle : (v : ℝ) ≤ (v : ℝ) ^ (1 - α₂) := by
        simpa using Real.rpow_le_rpow_of_exponent_ge hv_pos (unitInterval.le_one v)
          (by linarith [hα₂.1] : 1 - α₂ ≤ 1)
      exact min_eq_left hle
  rectVol_nonneg' _ _ _ _ hu hv :=
    marshallOlkin_rectVol_aux hα₁ hα₂ (unitInterval.nonneg _) hu (unitInterval.nonneg _) hv

/-- Definitional unfolding of `marshallOlkinCopula`. -/
theorem marshallOlkinCopula_def (α₁ α₂ : ℝ) (hα₁ : α₁ ∈ Set.Icc (0 : ℝ) 1)
    (hα₂ : α₂ ∈ Set.Icc (0 : ℝ) 1) (u v : unitInterval) :
    marshallOlkinCopula α₁ α₂ hα₁ hα₂ u v =
      min ((u : ℝ) ^ (1 - α₁) * (v : ℝ)) ((u : ℝ) * (v : ℝ) ^ (1 - α₂)) := by
  rw [← Copula.toFun_eq_coe]; rfl

/-- Pointwise evaluation of `marshallOlkinCopula`. -/
@[simp, grind =]
theorem marshallOlkinCopula_apply (α₁ α₂ : ℝ) (hα₁ : α₁ ∈ Set.Icc (0 : ℝ) 1)
    (hα₂ : α₂ ∈ Set.Icc (0 : ℝ) 1) (u v : unitInterval) :
    marshallOlkinCopula α₁ α₂ hα₁ hα₂ u v =
      min ((u : ℝ) ^ (1 - α₁) * (v : ℝ)) ((u : ℝ) * (v : ℝ) ^ (1 - α₂)) := by
  rw [← Copula.toFun_eq_coe]; rfl

/-- Agreement of `marshallOlkinCopula` with `marshallOlkinFun 2 ![α₁, α₂]` for `u, v ∈ (0, 1]`. -/
theorem marshallOlkinCopula_eq_marshallOlkinFun (α₁ α₂ : ℝ) (hα₁ : α₁ ∈ Set.Icc (0 : ℝ) 1)
    (hα₂ : α₂ ∈ Set.Icc (0 : ℝ) 1) {u v : unitInterval} (hu : 0 < (u : ℝ)) (hv : 0 < (v : ℝ)) :
    marshallOlkinCopula α₁ α₂ hα₁ hα₂ u v = marshallOlkinFun 2 ![α₁, α₂] ![u, v] := by
  rw [marshallOlkinCopula_apply, marshallOlkinFun_apply, Fin.prod_univ_two]
  have hinf :
      (Finset.univ.inf' Finset.univ_nonempty fun i : Fin 2 ↦ (![u, v] i : ℝ) ^ (-![α₁, α₂] i)) =
        min ((u : ℝ) ^ (-α₁)) ((v : ℝ) ^ (-α₂)) := by
    have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    simp [huniv]
  rw [hinf]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [mul_min_of_nonneg _ _ (mul_pos hu hv).le]
  congr 1
  · calc (u : ℝ) ^ (1 - α₁) * (v : ℝ)
        = ((u : ℝ) ^ (1 : ℝ) * (u : ℝ) ^ (-α₁)) * (v : ℝ) := by
          rw [← Real.rpow_add hu, show (1 : ℝ) + -α₁ = 1 - α₁ by ring]
      _ = (u : ℝ) * (v : ℝ) * (u : ℝ) ^ (-α₁) := by rw [Real.rpow_one]; ring
  · calc (u : ℝ) * (v : ℝ) ^ (1 - α₂)
        = (u : ℝ) * ((v : ℝ) ^ (1 : ℝ) * (v : ℝ) ^ (-α₂)) := by
          rw [← Real.rpow_add hv, show (1 : ℝ) + -α₂ = 1 - α₂ by ring]
      _ = (u : ℝ) * (v : ℝ) * (v : ℝ) ^ (-α₂) := by rw [Real.rpow_one]; ring

/-- At `α₁ = α₂ = 0`, `marshallOlkinCopula` reduces to `Copula.indep`. -/
@[simp]
theorem marshallOlkinCopula_zero_zero (h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1) :
    marshallOlkinCopula 0 0 h0 h0 = Copula.indep := by
  ext u v; simp [marshallOlkinCopula_apply]

/-- At `α₁ = α₂ = 1`, `marshallOlkinCopula` reduces to `Copula.frechetUpper`. -/
@[simp]
theorem marshallOlkinCopula_one_one (h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1) :
    marshallOlkinCopula 1 1 h1 h1 = Copula.frechetUpper := by
  ext u v; simp [marshallOlkinCopula_apply, min_comm]

/-- A generic Marshall–Olkin copula is not radially symmetric, refuting the radial-symmetry
claim for Marshall–Olkin copulas in the source paper. -/
theorem marshallOlkinCopula_not_radiallySymmetric :
    ¬ (marshallOlkinCopula (1 / 2) (1 / 2) (by norm_num) (by norm_num)).IsRadiallySymmetric := by
  intro hrad
  rw [Copula.isRadiallySymmetric_iff_forall] at hrad
  let q : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  have hval := hrad q q
  rw [Copula.survival_apply, marshallOlkinCopula_apply, marshallOlkinCopula_apply] at hval
  have hq : (q : ℝ) = 1 / 4 := rfl
  have hsq : ((unitInterval.symm q : unitInterval) : ℝ) = 3 / 4 := by
    rw [unitInterval.coe_symm_eq, hq]; norm_num
  rw [hq, hsq] at hval
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hhalf, mul_comm (3 / 4 : ℝ) _, min_self, mul_comm (1 / 4 : ℝ) _, min_self] at hval
  have h4 : (1 / 4 : ℝ) ^ (1 / 2 : ℝ) = 1 / 2 := by
    rw [← Real.sqrt_eq_rpow]
    have h : (1 / 4 : ℝ) = (1 / 2) ^ 2 := by norm_num
    rw [h, Real.sqrt_sq (by norm_num)]
  have h34 : (3 / 4 : ℝ) ^ (1 / 2 : ℝ) = √(3 / 4) := (Real.sqrt_eq_rpow _).symm
  rw [h4, h34] at hval
  have hsq34 : √(3 / 4 : ℝ) * √(3 / 4 : ℝ) = 3 / 4 := Real.mul_self_sqrt (by norm_num)
  nlinarith

private lemma swap_marshallOlkinCopula (α₁ α₂ : ℝ) (hα₁ : α₁ ∈ Set.Icc (0 : ℝ) 1)
    (hα₂ : α₂ ∈ Set.Icc (0 : ℝ) 1) :
    (marshallOlkinCopula α₁ α₂ hα₁ hα₂).swap = marshallOlkinCopula α₂ α₁ hα₂ hα₁ := by
  ext u v; simp [marshallOlkinCopula_apply, min_comm, mul_comm]

private lemma marshallOlkinCopula_concaveOn_left (α₁ α₂ : ℝ) (hα₁ : α₁ ∈ Set.Icc (0 : ℝ) 1)
    (hα₂ : α₂ ∈ Set.Icc (0 : ℝ) 1) (v : unitInterval) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1)
      (fun x : ℝ ↦ (marshallOlkinCopula α₁ α₂ hα₁ hα₂).cdf x v) := by
  have heq : EqOn (fun x : ℝ ↦ (marshallOlkinCopula α₁ α₂ hα₁ hα₂).cdf x v)
      (fun x : ℝ ↦ min (x ^ (1 - α₁) * (v : ℝ)) (x * (v : ℝ) ^ (1 - α₂))) (Set.Icc 0 1) := by
    intro x hx
    dsimp only
    rw [Copula.cdf_of_mem_Icc _ hx v.2, marshallOlkinCopula_apply]
  refine ConcaveOn.congr (concaveOn_min ?_ ?_) (fun x hx ↦ (heq hx).symm)
  · have hr := (Real.concaveOn_rpow (sub_nonneg.mpr hα₁.2) (by linarith [hα₁.1])).subset
      Set.Icc_subset_Ici_self (convex_Icc 0 1)
    refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hmul := mul_le_mul_of_nonneg_right (hr.2 hx hy ha hb hab) (unitInterval.nonneg v)
    simp only [smul_eq_mul] at hmul ⊢
    linarith
  · refine ⟨convex_Icc 0 1, fun x _ y _ a b _ _ _ ↦ ?_⟩
    simp only [smul_eq_mul]; nlinarith

private lemma marshallOlkinCopula_concaveOn_right (α₁ α₂ : ℝ) (hα₁ : α₁ ∈ Set.Icc (0 : ℝ) 1)
    (hα₂ : α₂ ∈ Set.Icc (0 : ℝ) 1) (u : unitInterval) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1)
      (fun y : ℝ ↦ (marshallOlkinCopula α₁ α₂ hα₁ hα₂).cdf u y) := by
  have h := marshallOlkinCopula_concaveOn_left α₂ α₁ hα₂ hα₁ u
  refine h.congr fun y hy ↦ ?_
  dsimp only
  rw [Copula.cdf_of_mem_Icc _ hy u.2, Copula.cdf_of_mem_Icc _ u.2 hy,
    ← Copula.swap_apply, swap_marshallOlkinCopula]

private lemma survival_concaveOn_left (C : Copula) (v : unitInterval)
    (hc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun x : ℝ ↦ C.cdf (1 - x) (unitInterval.symm v))) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun x : ℝ ↦ C.survival.cdf x v) := by
  have heq : EqOn (fun x : ℝ ↦ C.survival.cdf x v)
      (fun x : ℝ ↦ x + (v : ℝ) - 1 + C.cdf (1 - x) (unitInterval.symm v)) (Set.Icc 0 1) := by
    intro x hx
    have h1x : 1 - x ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hx.2, by linarith [hx.1]⟩
    dsimp only
    rw [Copula.cdf_of_mem_Icc _ hx v.2, Copula.survival_apply, unitInterval.coe_symm_eq,
      Copula.cdf_def, Set.projIcc_of_mem zero_le_one h1x, ← unitInterval.coe_symm_eq v,
      Set.projIcc_val]
    congr 2
  refine ConcaveOn.congr ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
    (fun x hx ↦ (heq hx).symm)
  simp only [smul_eq_mul]
  have hc2 := hc.2 hx hy ha hb hab
  simp only [smul_eq_mul] at hc2
  nlinarith [show a * (x + (v : ℝ) - 1) + b * (y + (v : ℝ) - 1) = a * x + b * y + (v : ℝ) - 1 by
    linear_combination ((v : ℝ) - 1) * hab]

private lemma survival_concaveOn_right (C : Copula) (u : unitInterval)
    (hc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun y : ℝ ↦ C.cdf (unitInterval.symm u) (1 - y))) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun y : ℝ ↦ C.survival.cdf u y) := by
  have h := survival_concaveOn_left C.swap u ?_
  · refine h.congr fun y hy ↦ ?_
    dsimp only
    rw [Copula.cdf_of_mem_Icc _ hy u.2, Copula.cdf_of_mem_Icc _ u.2 hy,
      ← Copula.swap_survival, Copula.swap_apply]
  · refine hc.congr fun y hy ↦ ?_
    have hy' : 1 - y ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hy.2, by linarith [hy.1]⟩
    dsimp only
    rw [Copula.cdf_of_mem_Icc _ (unitInterval.symm u).2 hy',
      Copula.cdf_of_mem_Icc _ hy' (unitInterval.symm u).2, Copula.swap_apply]

private lemma concaveOn_comp_one_sub {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) f) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun x ↦ f (1 - x)) := by
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h1x : 1 - x ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hx.2, by linarith [hx.1]⟩
  have h1y : 1 - y ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hy.2, by linarith [hy.1]⟩
  have hlin : 1 - (a * x + b * y) = a * (1 - x) + b * (1 - y) := by
    rw [show a = 1 - b by linarith]; ring
  simp only [smul_eq_mul, hlin]
  exact hf.2 h1x h1y ha hb hab

private lemma antitoneOn_slope_zero_of_concaveOn {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) f) :
    AntitoneOn (fun x : ℝ ↦ (f x - f 0) / x) (Set.Ioc 0 1) := by
  refine (hf.antitoneOn_slope_gt (x := 0) ⟨le_rfl, zero_le_one⟩).mono
    (fun x (hx : x ∈ Set.Ioc 0 1) ↦ ⟨⟨hx.1.le, hx.2⟩, hx.1⟩) |>.congr fun x _ ↦ ?_
  rw [slope_def_field, sub_zero]

private lemma antitoneOn_slope_one_of_concaveOn {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) f) :
    AntitoneOn (fun x : ℝ ↦ (f 1 - f x) / (1 - x)) (Set.Ico 0 1) := by
  refine (hf.antitoneOn_slope_lt (x := 1) ⟨zero_le_one, le_rfl⟩).mono
    (fun x (hx : x ∈ Set.Ico 0 1) ↦ ⟨⟨hx.1, hx.2.le⟩, hx.2⟩) |>.congr fun x _ ↦ ?_
  rw [slope_def_field, ← neg_div_neg_eq, neg_sub, neg_sub]

/-- For a bivariate `DependentComponentModel 2` with `marshallOlkinCopula`, the parallel copula
ratio `C(u(t)) / ∏ u_i(t)` is antitone on `{t ≥ 0 | 0 < ∏ u_i(t)}`. -/
theorem parallelCopulaRatio_marshallOlkin_antitoneOn (M : DependentComponentModel 2)
    {α₁ α₂ : ℝ} (hα₁ : α₁ ∈ Set.Icc (0 : ℝ) 1) (hα₂ : α₂ ∈ Set.Icc (0 : ℝ) 1)
    (hcop : M.copula =
      MultivariateCopula.equivBivariate.symm (marshallOlkinCopula α₁ α₂ hα₁ hα₂)) :
    AntitoneOn M.parallelCopulaRatio
      {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin 2, cdf (M.marginal i) t} :=
  parallelCopulaRatio_antitoneOn_of_slope_anti M (marshallOlkinCopula α₁ α₂ hα₁ hα₂) hcop
    (fun v _ ↦ antitoneOn_slope_zero_of_concaveOn
      (marshallOlkinCopula_concaveOn_left α₁ α₂ hα₁ hα₂ v))
    (fun u _ ↦ antitoneOn_slope_zero_of_concaveOn
      (marshallOlkinCopula_concaveOn_right α₁ α₂ hα₁ hα₂ u))

/-- For a bivariate `DependentComponentModel 2` with `marshallOlkinCopula`, the series survival
copula ratio `Ĉ(û(t)) / ∏ û_i(t)` is monotone on `{t ≥ 0 | 0 < ∏ û_i(t)}`. -/
theorem seriesSurvivalCopulaRatio_marshallOlkin_monotoneOn (M : DependentComponentModel 2)
    {α₁ α₂ : ℝ} (hα₁ : α₁ ∈ Set.Icc (0 : ℝ) 1) (hα₂ : α₂ ∈ Set.Icc (0 : ℝ) 1)
    (hcop : M.copula =
      MultivariateCopula.equivBivariate.symm (marshallOlkinCopula α₁ α₂ hα₁ hα₂)) :
    MonotoneOn M.seriesSurvivalCopulaRatio
      {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin 2, survivalFun (M.marginal i) t} :=
  seriesSurvivalCopulaRatio_monotoneOn_of_slope_anti M (marshallOlkinCopula α₁ α₂ hα₁ hα₂) hcop
    (fun v _ ↦ antitoneOn_slope_one_of_concaveOn
      (marshallOlkinCopula_concaveOn_left α₁ α₂ hα₁ hα₂ v))
    (fun u _ ↦ antitoneOn_slope_one_of_concaveOn
      (marshallOlkinCopula_concaveOn_right α₁ α₂ hα₁ hα₂ u))

/-- Parallel system stochastic ordering for `marshallOlkinCopula`:
`T_P^D ≤_rhr T_P^I` and `T_P^D ≤_st T_P^I`. -/
theorem theorem_3_7_marshallOlkin_parallel (M : DependentComponentModel 2)
    {α₁ α₂ : ℝ} (hα₁ : α₁ ∈ Set.Icc (0 : ℝ) 1) (hα₂ : α₂ ∈ Set.Icc (0 : ℝ) 1)
    (hcop : M.copula =
      MultivariateCopula.equivBivariate.symm (marshallOlkinCopula α₁ α₂ hα₁ hα₂)) :
    RevHazardRateLe M.parallelLaw M.parallelIndepLaw ∧
      StochOrderLe M.parallelLaw M.parallelIndepLaw :=
  theorem_2_2_parallel_rhr_decr M (parallelCopulaRatio_marshallOlkin_antitoneOn M hα₁ hα₂ hcop)

/-- Series system stochastic ordering for `marshallOlkinCopula`:
`T_S^I ≤_hr T_S^D`, `T_S^I ≤_st T_S^D` (under `cdf (M.marginal i) 0 = 0`), and `T_S^I ≤_mrl`. -/
theorem theorem_3_7_marshallOlkin_series (M : DependentComponentModel 2)
    {α₁ α₂ : ℝ} (hα₁ : α₁ ∈ Set.Icc (0 : ℝ) 1) (hα₂ : α₂ ∈ Set.Icc (0 : ℝ) 1)
    (hcop : M.copula =
      MultivariateCopula.equivBivariate.symm (marshallOlkinCopula α₁ α₂ hα₁ hα₂)) :
    HazardRateLe M.seriesIndepLaw M.seriesLaw ∧
      ((∀ i, cdf (M.marginal i) 0 = 0) → StochOrderLe M.seriesIndepLaw M.seriesLaw) ∧
      (Integrable id M.seriesIndepLaw → Integrable id M.seriesLaw →
        0 < survivalFun M.seriesLaw 0 → MrlOrderLe M.seriesIndepLaw M.seriesLaw) :=
  theorem_2_3_series_hr_incr M
    (seriesSurvivalCopulaRatio_marshallOlkin_monotoneOn M hα₁ hα₂ hcop)

/-- When the survival copula is `marshallOlkinCopula α₁ α₂` (as in the bivariate Marshall–Olkin
exponential model), `M.seriesSurvivalCopulaRatio` is monotone on `{t ≥ 0 | 0 < ∏ û_i(t)}`. -/
theorem seriesSurvivalCopulaRatio_survivalMarshallOlkin_monotoneOn (M : DependentComponentModel 2)
    {α₁ α₂ : ℝ} (hα₁ : α₁ ∈ Set.Icc (0 : ℝ) 1) (hα₂ : α₂ ∈ Set.Icc (0 : ℝ) 1)
    (hsurv : M.copula.survival =
      MultivariateCopula.equivBivariate.symm (marshallOlkinCopula α₁ α₂ hα₁ hα₂)) :
    MonotoneOn M.seriesSurvivalCopulaRatio
      {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin 2, survivalFun (M.marginal i) t} := by
  have heq : ∀ t ∈ {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin 2, survivalFun (M.marginal i) t},
      M.seriesSurvivalCopulaRatio t =
        min ((survivalFun (M.marginal 0) t) ^ (-α₁)) ((survivalFun (M.marginal 1) t) ^ (-α₂)) := by
    intro t ht
    simp only [Set.mem_ofPred_eq, Fin.prod_univ_two] at ht
    have h0 : 0 < survivalFun (M.marginal 0) t := pos_of_mul_pos_left ht.2 (survivalFun_nonneg _ _)
    have h1 : 0 < survivalFun (M.marginal 1) t := pos_of_mul_pos_right ht.2 (survivalFun_nonneg _ _)
    simp only [DependentComponentModel.seriesSurvivalCopulaRatio_apply, hsurv,
      MultivariateCopula.equivBivariate_symm_apply, Fin.prod_univ_two, M.coe_symm_cdfUnit,
      marshallOlkinCopula_apply]
    rw [div_eq_mul_inv, min_mul_of_nonneg _ _ (inv_nonneg.mpr (mul_pos h0 h1).le),
      ← div_eq_mul_inv, ← div_eq_mul_inv]
    congr 1
    · rw [mul_div_mul_right _ _ h1.ne', ← Real.rpow_sub_one h0.ne', show (1 - α₁) - 1 = -α₁ by ring]
    · rw [mul_div_mul_left _ _ h0.ne', ← Real.rpow_sub_one h1.ne', show (1 - α₂) - 1 = -α₂ by ring]
  refine (monotoneOn_min ?_ ?_).congr (fun t ht ↦ (heq t ht).symm)
  · intro _ _ t ht hst
    simp only [Set.mem_ofPred_eq, Fin.prod_univ_two] at ht
    exact Real.rpow_le_rpow_of_nonpos (pos_of_mul_pos_left ht.2 (survivalFun_nonneg _ _))
      (antitone_survivalFun (M.marginal 0) hst) (neg_nonpos.mpr hα₁.1)
  · intro _ _ t ht hst
    simp only [Set.mem_ofPred_eq, Fin.prod_univ_two] at ht
    exact Real.rpow_le_rpow_of_nonpos (pos_of_mul_pos_right ht.2 (survivalFun_nonneg _ _))
      (antitone_survivalFun (M.marginal 1) hst) (neg_nonpos.mpr hα₂.1)

/-- When the survival copula is `marshallOlkinCopula α₁ α₂`, the underlying copula is
`(marshallOlkinCopula α₁ α₂).survival` and `M.parallelCopulaRatio` is antitone on
`{t ≥ 0 | 0 < ∏ u_i(t)}`. -/
theorem parallelCopulaRatio_survivalMarshallOlkin_antitoneOn (M : DependentComponentModel 2)
    {α₁ α₂ : ℝ} (hα₁ : α₁ ∈ Set.Icc (0 : ℝ) 1) (hα₂ : α₂ ∈ Set.Icc (0 : ℝ) 1)
    (hsurv : M.copula.survival =
      MultivariateCopula.equivBivariate.symm (marshallOlkinCopula α₁ α₂ hα₁ hα₂)) :
    AntitoneOn M.parallelCopulaRatio
      {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin 2, cdf (M.marginal i) t} := by
  have hcop : M.copula =
      MultivariateCopula.equivBivariate.symm (marshallOlkinCopula α₁ α₂ hα₁ hα₂).survival := by
    rw [← M.copula.survival_survival, hsurv, survival_equivBivariate_symm]
  exact parallelCopulaRatio_antitoneOn_of_slope_anti M
    (marshallOlkinCopula α₁ α₂ hα₁ hα₂).survival hcop
    (fun v _ ↦ antitoneOn_slope_zero_of_concaveOn (survival_concaveOn_left _ v
      (concaveOn_comp_one_sub (marshallOlkinCopula_concaveOn_left α₁ α₂ hα₁ hα₂ _))))
    (fun u _ ↦ antitoneOn_slope_zero_of_concaveOn (survival_concaveOn_right _ u
      (concaveOn_comp_one_sub (marshallOlkinCopula_concaveOn_right α₁ α₂ hα₁ hα₂ _))))

/-- Series system ordering when the survival copula is `marshallOlkinCopula α₁ α₂`:
`T_S^I ≤_hr T_S^D`, `T_S^I ≤_st T_S^D`, and `T_S^I ≤_mrl T_S^D`. -/
theorem theorem_3_7_survivalMarshallOlkin_series (M : DependentComponentModel 2)
    {α₁ α₂ : ℝ} (hα₁ : α₁ ∈ Set.Icc (0 : ℝ) 1) (hα₂ : α₂ ∈ Set.Icc (0 : ℝ) 1)
    (hsurv : M.copula.survival =
      MultivariateCopula.equivBivariate.symm (marshallOlkinCopula α₁ α₂ hα₁ hα₂)) :
    HazardRateLe M.seriesIndepLaw M.seriesLaw ∧
      ((∀ i, cdf (M.marginal i) 0 = 0) → StochOrderLe M.seriesIndepLaw M.seriesLaw) ∧
      (Integrable id M.seriesIndepLaw → Integrable id M.seriesLaw →
        0 < survivalFun M.seriesLaw 0 → MrlOrderLe M.seriesIndepLaw M.seriesLaw) :=
  theorem_2_3_series_hr_incr M
    (seriesSurvivalCopulaRatio_survivalMarshallOlkin_monotoneOn M hα₁ hα₂ hsurv)

/-- Parallel system ordering when the survival copula is `marshallOlkinCopula α₁ α₂`:
`T_P^D ≤_rhr T_P^I` and `T_P^D ≤_st T_P^I`. -/
theorem theorem_3_7_survivalMarshallOlkin_parallel (M : DependentComponentModel 2)
    {α₁ α₂ : ℝ} (hα₁ : α₁ ∈ Set.Icc (0 : ℝ) 1) (hα₂ : α₂ ∈ Set.Icc (0 : ℝ) 1)
    (hsurv : M.copula.survival =
      MultivariateCopula.equivBivariate.symm (marshallOlkinCopula α₁ α₂ hα₁ hα₂)) :
    RevHazardRateLe M.parallelLaw M.parallelIndepLaw ∧
      StochOrderLe M.parallelLaw M.parallelIndepLaw :=
  theorem_2_2_parallel_rhr_decr M
    (parallelCopulaRatio_survivalMarshallOlkin_antitoneOn M hα₁ hα₂ hsurv)

/-- Joint survival function of the bivariate Marshall–Olkin exponential distribution:
`exp(-λ₁ t₁ - λ₂ t₂ - λ₁₂ max(t₁, t₂))`. -/
def marshallOlkinBivExpSurvival (lam1 lam2 lam12 t1 t2 : ℝ) : ℝ :=
  Real.exp (-lam1 * t1 - lam2 * t2 - lam12 * max t1 t2)

/-- Exact representation of the bivariate Marshall–Olkin exponential survival function via
`marshallOlkinCopula` with marginal survival functions `exp(-(λᵢ + λ₁₂) tᵢ)` and parameters
`αᵢ = λ₁₂ / (λᵢ + λ₁₂)`. -/
theorem example_3_7_1_marshallOlkin_bivExp {lam1 lam2 lam12 t1 t2 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h12 : 0 ≤ lam12) (ht1 : 0 ≤ t1) (ht2 : 0 ≤ t2) :
    let α₁ := lam12 / (lam1 + lam12)
    let α₂ := lam12 / (lam2 + lam12)
    let hα₁ : α₁ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg h12 (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
    let hα₂ : α₂ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg h12 (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
    let u₁ : unitInterval := ⟨Real.exp (-(lam1 + lam12) * t1), Real.exp_nonneg _,
      Real.exp_le_one_iff.mpr (by nlinarith)⟩
    let u₂ : unitInterval := ⟨Real.exp (-(lam2 + lam12) * t2), Real.exp_nonneg _,
      Real.exp_le_one_iff.mpr (by nlinarith)⟩
    marshallOlkinBivExpSurvival lam1 lam2 lam12 t1 t2 =
      marshallOlkinCopula α₁ α₂ hα₁ hα₂ u₁ u₂ := by
  intro α₁ α₂ hα₁ hα₂ u₁ u₂
  rw [marshallOlkinCopula_apply]
  have h1a : 1 - α₁ = lam1 / (lam1 + lam12) := by
    dsimp [α₁]; field_simp [(by linarith : lam1 + lam12 ≠ 0)]; ring
  have h2a : 1 - α₂ = lam2 / (lam2 + lam12) := by
    dsimp [α₂]; field_simp [(by linarith : lam2 + lam12 ≠ 0)]; ring
  have hp1 : (u₁ : ℝ) ^ (1 - α₁) * (u₂ : ℝ) = Real.exp (-lam1 * t1 - lam2 * t2 - lam12 * t2) := by
    dsimp [u₁, u₂]; rw [h1a, ← Real.exp_mul, ← Real.exp_add]; congr 1
    field_simp [(by linarith : lam1 + lam12 ≠ 0)]; ring
  have hp2 : (u₁ : ℝ) * (u₂ : ℝ) ^ (1 - α₂) = Real.exp (-lam1 * t1 - lam2 * t2 - lam12 * t1) := by
    dsimp [u₁, u₂]; rw [h2a, ← Real.exp_mul, ← Real.exp_add]; congr 1
    field_simp [(by linarith : lam2 + lam12 ≠ 0)]; ring
  rw [hp1, hp2, marshallOlkinBivExpSurvival]
  rcases le_total t1 t2 with h | h
  · rw [max_eq_right h, min_eq_left (Real.exp_le_exp.mpr (by nlinarith))]
  · rw [max_eq_left h, min_eq_right (Real.exp_le_exp.mpr (by nlinarith))]

/-- Joint survival function of the Block–Basu bivariate exponential mixture distribution. -/
def blockBasuBivExpSurvival (lam1 lam2 lam12 t1 t2 : ℝ) : ℝ :=
  let lamStar := lam1 + lam2 + lam12
  (lamStar / (lam1 + lam2)) * Real.exp (-lam1 * t1 - lam2 * t2 - lam12 * max t1 t2) -
    (lam12 / (lam1 + lam2)) * Real.exp (-lamStar * max t1 t2)

/-- Block–Basu survival representation as an affine combination of `marshallOlkinCopula` and
`Copula.frechetUpper` evaluated at exponential marginals. -/
theorem example_3_7_2_blockBasu_bivExp {lam1 lam2 lam12 t1 t2 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h12 : 0 ≤ lam12) (ht1 : 0 ≤ t1) (ht2 : 0 ≤ t2) :
    let lamStar := lam1 + lam2 + lam12
    let θ := lamStar / (lam1 + lam2)
    let α₁ := lam12 / (lam1 + lam12)
    let α₂ := lam12 / (lam2 + lam12)
    let hα₁ : α₁ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg h12 (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
    let hα₂ : α₂ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg h12 (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
    let u₁ : unitInterval := ⟨Real.exp (-(lam1 + lam12) * t1), Real.exp_nonneg _,
      Real.exp_le_one_iff.mpr (by nlinarith)⟩
    let u₂ : unitInterval := ⟨Real.exp (-(lam2 + lam12) * t2), Real.exp_nonneg _,
      Real.exp_le_one_iff.mpr (by nlinarith)⟩
    let w₁ : unitInterval := ⟨Real.exp (-lamStar * t1), Real.exp_nonneg _,
      Real.exp_le_one_iff.mpr (by nlinarith)⟩
    let w₂ : unitInterval := ⟨Real.exp (-lamStar * t2), Real.exp_nonneg _,
      Real.exp_le_one_iff.mpr (by nlinarith)⟩
    blockBasuBivExpSurvival lam1 lam2 lam12 t1 t2 =
      θ * marshallOlkinCopula α₁ α₂ hα₁ hα₂ u₁ u₂ +
        (1 - θ) * Copula.frechetUpper w₁ w₂ := by
  intro lamStar θ α₁ α₂ hα₁ hα₂ u₁ u₂ w₁ w₂
  rw [← example_3_7_1_marshallOlkin_bivExp h1 h2 h12 ht1 ht2, Copula.frechetUpper_apply]
  dsimp only [blockBasuBivExpSurvival, marshallOlkinBivExpSurvival, lamStar, θ, w₁, w₂]
  have hmin : min (Real.exp (-(lam1 + lam2 + lam12) * t1))
      (Real.exp (-(lam1 + lam2 + lam12) * t2)) =
      Real.exp (-(lam1 + lam2 + lam12) * max t1 t2) := by
    rcases le_total t1 t2 with h | h
    · rw [max_eq_right h, min_eq_right (Real.exp_le_exp.mpr (by nlinarith))]
    · rw [max_eq_left h, min_eq_left (Real.exp_le_exp.mpr (by nlinarith))]
  have h1θ : 1 - (lam1 + lam2 + lam12) / (lam1 + lam2) = -(lam12 / (lam1 + lam2)) := by
    field_simp [(by linarith : lam1 + lam2 ≠ 0)]; ring
  rw [hmin, h1θ]; ring

end MarshallOlkin

/-! ### 3. Section 3.8: Ali–Mikhail–Haq (`C_9`) -/

section AMH

/-- Multivariate Ali–Mikhail–Haq expression
`(1 - α) (∏ u_i) / (∏ (1 - α + α u_i) - α ∏ u_i)` (`α ∈ [-1, 1)`; at `α = 1`, `/ 0` yields `0`). -/
def amhFun (d : ℕ) (α : ℝ) (u : Fin d → unitInterval) : ℝ :=
  (1 - α) * (∏ i : Fin d, (u i : ℝ)) /
    (∏ i : Fin d, (1 - α + α * (u i : ℝ)) - α * ∏ i : Fin d, (u i : ℝ))

/-- Definitional expansion of `amhFun`. -/
theorem amhFun_def (d : ℕ) (α : ℝ) (u : Fin d → unitInterval) :
    amhFun d α u = (1 - α) * (∏ i : Fin d, (u i : ℝ)) /
      (∏ i : Fin d, (1 - α + α * (u i : ℝ)) - α * ∏ i : Fin d, (u i : ℝ)) := by rfl

/-- Pointwise evaluation of `amhFun`. -/
@[simp, grind =]
theorem amhFun_apply (d : ℕ) (α : ℝ) (u : Fin d → unitInterval) :
    amhFun d α u = (1 - α) * (∏ i : Fin d, (u i : ℝ)) /
      (∏ i : Fin d, (1 - α + α * (u i : ℝ)) - α * ∏ i : Fin d, (u i : ℝ)) := by rfl

/-- For `d = 2` and `α ∈ [-1, 1)`, `amhFun 2 α ![u, v]` agrees with
`Copula.aliMikhailHaq (-α) _ u v`. -/
theorem amhFun_two_eq_aliMikhailHaq {α : ℝ} (hα : α ∈ Set.Ico (-1 : ℝ) 1)
    (hneg : -α ∈ Set.Icc (-1 : ℝ) 1) (u v : unitInterval) :
    amhFun 2 α ![u, v] = Copula.aliMikhailHaq (-α) hneg u v := by
  rw [amhFun_apply, Copula.aliMikhailHaq_apply, Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hden : (1 - α + α * (u : ℝ)) * (1 - α + α * (v : ℝ)) - α * ((u : ℝ) * v) =
      (1 - α) * (1 + -α * (1 - (u : ℝ)) * (1 - (v : ℝ))) := by ring
  rw [hden, mul_div_mul_left _ _ (sub_ne_zero.mpr hα.2.ne')]

private def prefixVec {d : ℕ} (u v : Fin d → unitInterval) (n : ℕ) : Fin d → unitInterval :=
  fun i ↦ if i.val < n then v i else u i

private lemma amhDenom_step_sign {d : ℕ} {α : ℝ} (hα : α ∈ Set.Icc (-1 : ℝ) 1)
    {u v : Fin d → unitInterval} (huv : u ≤ v) :
    ∃ c ≥ 0, (∏ i : Fin d, (1 - α + α * (v i : ℝ)) - α * ∏ i : Fin d, (v i : ℝ)) -
      (∏ i : Fin d, (1 - α + α * (u i : ℝ)) - α * ∏ i : Fin d, (u i : ℝ)) = α * c := by
  let D (w : Fin d → unitInterval) : ℝ :=
    ∏ i : Fin d, (1 - α + α * (w i : ℝ)) - α * ∏ i : Fin d, (w i : ℝ)
  have hstep : ∀ n ≤ d, ∃ c ≥ 0, D (prefixVec u v n) - D u = α * c := fun n ↦ by
    induction n with
    | zero =>
      intro _; refine ⟨0, le_rfl, ?_⟩
      have h0 : prefixVec u v 0 = u := by ext i; simp [prefixVec]
      rw [h0, sub_self, mul_zero]
    | succ k ih =>
      intro hk
      obtain ⟨c, hc0, hc⟩ := ih (Nat.le_of_succ_le hk)
      have hk_lt : k < d := hk
      let w := prefixVec u v k
      let k' : Fin d := ⟨k, hk_lt⟩
      have hpre : prefixVec u v (k + 1) = Function.update w k' (v k') := by
        ext i; rcases eq_or_ne i k' with rfl | hne
        · simp [prefixVec, w, k']
        · have hv : i.val ≠ k := fun h ↦ hne (Fin.ext h)
          simp [prefixVec, w, k', hne, show i.val < k + 1 ↔ i.val < k by omega]
      have hself : w = Function.update w k' (u k') := by
        ext i; rcases eq_or_ne i k' with rfl | hne <;> simp [prefixVec, w, k', *]
      have hA (t : unitInterval) :
          ∏ i : Fin d, (1 - α + α * (Function.update w k' t i : ℝ)) =
            (1 - α + α * (t : ℝ)) * ∏ j ∈ Finset.univ.erase k', (1 - α + α * (w j : ℝ)) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k'), Function.update_self]
        congr 1; exact Finset.prod_congr rfl fun j hj ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      have hB (t : unitInterval) :
          ∏ i : Fin d, (Function.update w k' t i : ℝ) =
            (t : ℝ) * ∏ j ∈ Finset.univ.erase k', (w j : ℝ) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k'), Function.update_self]
        congr 1; exact Finset.prod_congr rfl fun j hj ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      let Δ := ((v k' : ℝ) - u k') *
        (∏ j ∈ Finset.univ.erase k', (1 - α + α * (w j : ℝ)) -
          ∏ j ∈ Finset.univ.erase k', (w j : ℝ))
      have hΔ : 0 ≤ Δ := by
        refine mul_nonneg (sub_nonneg.mpr (huv k')) (sub_nonneg.mpr ?_)
        exact Finset.prod_le_prod₀ (fun j _ ↦ unitInterval.nonneg _) fun j _ ↦ by
          have : 0 ≤ (1 - α) * (1 - (w j : ℝ)) :=
            mul_nonneg (sub_nonneg.mpr hα.2) (unitInterval.one_sub_nonneg _)
          linarith
      refine ⟨c + Δ, add_nonneg hc0 hΔ, ?_⟩
      have hdiff : D (prefixVec u v (k + 1)) - D w = α * Δ := by
        dsimp only [D]
        conv_lhs =>
          arg 1; rw [hpre]
        conv_lhs =>
          arg 2; rw [hself]
        rw [hA (v k'), hA (u k'), hB (v k'), hB (u k')]
        dsimp only [Δ]; ring
      linarith
  have hd : prefixVec u v d = v := by ext i; simp [prefixVec, i.isLt]
  simpa only [D, hd] using hstep d le_rfl

/-- For `α ∈ [0, 1]` and any dimension `d`, `u ↦ amhFun d α u / ∏ i, u i` is coordinatewise
antitone on `{u | ∀ i, 0 < u i}`. -/
theorem amhFun_div_prod_antitoneOn (d : ℕ) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    AntitoneOn (fun u : Fin d → unitInterval ↦ amhFun d α u / ∏ i : Fin d, (u i : ℝ))
      {u : Fin d → unitInterval | ∀ i, 0 < (u i : ℝ)} := by
  intro u hu v hv huv
  rcases hα.2.eq_or_lt with rfl | hα_lt
  · simp [amhFun_apply]
  · have hpu : 0 < ∏ i : Fin d, (u i : ℝ) := Finset.prod_pos fun i _ ↦ hu i
    have hpv : 0 < ∏ i : Fin d, (v i : ℝ) := Finset.prod_pos fun i _ ↦ hv i
    have hdu : 0 < ∏ i : Fin d, (1 - α + α * (u i : ℝ)) - α * ∏ i : Fin d, (u i : ℝ) := by
      have hprod_le : ∏ i : Fin d, (u i : ℝ) ≤ ∏ i : Fin d, (1 - α + α * (u i : ℝ)) :=
        Finset.prod_le_prod₀ (fun i _ ↦ (hu i).le) fun i _ ↦ by
          have : 0 ≤ (1 - α) * (1 - (u i : ℝ)) :=
            mul_nonneg (sub_nonneg.mpr hα_lt.le) (unitInterval.one_sub_nonneg _)
          linarith
      nlinarith [hα.1]
    obtain ⟨c, hc0, hc⟩ := amhDenom_step_sign ⟨by linarith [hα.1], hα_lt.le⟩ huv
    dsimp only
    have hsimp (w : Fin d → unitInterval) (hw : 0 < ∏ i : Fin d, (w i : ℝ)) :
        amhFun d α w / ∏ i : Fin d, (w i : ℝ) =
          (1 - α) / (∏ i : Fin d, (1 - α + α * (w i : ℝ)) - α * ∏ i : Fin d, (w i : ℝ)) := by
      rw [amhFun_apply, div_right_comm, mul_div_cancel_right₀ _ hw.ne']
    rw [hsimp v hpv, hsimp u hpu]
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr hα_lt.le) hdu
      (by linarith [mul_nonneg hα.1 hc0])

/-- For `α ∈ [-1, 0]` and any dimension `d`, `u ↦ amhFun d α u / ∏ i, u i` is coordinatewise
monotone on `{u | ∀ i, 0 < u i}`. -/
theorem amhFun_div_prod_monotoneOn (d : ℕ) {α : ℝ} (hα : α ∈ Set.Icc (-1 : ℝ) 0) :
    MonotoneOn (fun u : Fin d → unitInterval ↦ amhFun d α u / ∏ i : Fin d, (u i : ℝ))
      {u : Fin d → unitInterval | ∀ i, 0 < (u i : ℝ)} := by
  intro u hu v hv huv
  have hpu : 0 < ∏ i : Fin d, (u i : ℝ) := Finset.prod_pos fun i _ ↦ hu i
  have hpv : 0 < ∏ i : Fin d, (v i : ℝ) := Finset.prod_pos fun i _ ↦ hv i
  have hdv : 0 < ∏ i : Fin d, (1 - α + α * (v i : ℝ)) - α * ∏ i : Fin d, (v i : ℝ) := by
    have h1_le : 1 ≤ ∏ i : Fin d, (1 - α + α * (v i : ℝ)) :=
      Finset.one_le_prod₀ fun i _ ↦ by nlinarith [hα.2, unitInterval.one_sub_nonneg (v i)]
    have h2 : 0 ≤ -α * ∏ i : Fin d, (v i : ℝ) := mul_nonneg (neg_nonneg.mpr hα.2) hpv.le
    linarith
  obtain ⟨c, hc0, hc⟩ := amhDenom_step_sign ⟨hα.1, by linarith [hα.2]⟩ huv
  dsimp only
  have hsimp (w : Fin d → unitInterval) (hw : 0 < ∏ i : Fin d, (w i : ℝ)) :
      amhFun d α w / ∏ i : Fin d, (w i : ℝ) =
        (1 - α) / (∏ i : Fin d, (1 - α + α * (w i : ℝ)) - α * ∏ i : Fin d, (w i : ℝ)) := by
    rw [amhFun_apply, div_right_comm, mul_div_cancel_right₀ _ hw.ne']
  rw [hsimp u hpu, hsimp v hpv]
  exact div_le_div_of_nonneg_left (by linarith [hα.2]) hdv
    (by linarith [mul_nonpos_of_nonpos_of_nonneg hα.2 hc0])

private lemma amh_parallel_eq (M : DependentComponentModel 2) {α : ℝ}
    (hneg : -α ∈ Set.Icc (-1 : ℝ) 1)
    (hcop : M.copula = MultivariateCopula.equivBivariate.symm (Copula.aliMikhailHaq (-α) hneg))
    {t : ℝ} (ht : 0 < ∏ i : Fin 2, cdf (M.marginal i) t) :
    M.parallelCopulaRatio t =
      1 / (1 - α * (1 - cdf (M.marginal 0) t) * (1 - cdf (M.marginal 1) t)) := by
  rw [Fin.prod_univ_two] at ht
  have h0 : 0 < cdf (M.marginal 0) t := pos_of_mul_pos_left ht (cdf_nonneg _ _)
  have h1 : 0 < cdf (M.marginal 1) t := pos_of_mul_pos_right ht (cdf_nonneg _ _)
  simp only [DependentComponentModel.parallelCopulaRatio_apply, hcop,
    MultivariateCopula.equivBivariate_symm_apply, Copula.aliMikhailHaq_apply, coe_cdfUnit,
    Fin.prod_univ_two]
  rw [neg_mul, neg_mul, ← sub_eq_add_neg, div_div, mul_comm (1 - α * _ * _) _,
    ← div_div, div_self (mul_pos h0 h1).ne']

/-- For `α ∈ [0, 1]` and `Copula.aliMikhailHaq (-α)`, `M.parallelCopulaRatio` is antitone on
`{t ≥ 0 | 0 < ∏ u_i(t)}`. -/
theorem parallelCopulaRatio_amh_antitoneOn (M : DependentComponentModel 2)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (hneg : -α ∈ Set.Icc (-1 : ℝ) 1)
    (hcop : M.copula = MultivariateCopula.equivBivariate.symm (Copula.aliMikhailHaq (-α) hneg)) :
    AntitoneOn M.parallelCopulaRatio
      {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin 2, cdf (M.marginal i) t} := by
  intro s hs t ht hst
  simp only [Set.mem_ofPred_eq] at hs ht
  rw [amh_parallel_eq M hneg hcop hs.2, amh_parallel_eq M hneg hcop ht.2]
  have hs0 : 0 < cdf (M.marginal 0) s := by
    rw [Fin.prod_univ_two] at hs; exact pos_of_mul_pos_left hs.2 (cdf_nonneg _ _)
  have hden_s : 0 < 1 - α * (1 - cdf (M.marginal 0) s) * (1 - cdf (M.marginal 1) s) := by
    have hlt : (1 - cdf (M.marginal 0) s) * (1 - cdf (M.marginal 1) s) < 1 :=
      (mul_le_mul_of_nonneg_left (sub_le_self 1 (cdf_nonneg _ _))
        (sub_nonneg.mpr (cdf_le_one _ _))).trans_lt (by linarith)
    have hmul : α * ((1 - cdf (M.marginal 0) s) * (1 - cdf (M.marginal 1) s)) < 1 :=
      (mul_le_of_le_one_left (mul_nonneg (sub_nonneg.mpr (cdf_le_one _ _))
        (sub_nonneg.mpr (cdf_le_one _ _))) hα.2).trans_lt hlt
    linarith
  have hprod : (1 - cdf (M.marginal 0) t) * (1 - cdf (M.marginal 1) t) ≤
      (1 - cdf (M.marginal 0) s) * (1 - cdf (M.marginal 1) s) :=
    mul_le_mul (sub_le_sub_left (monotone_cdf _ hst) 1) (sub_le_sub_left (monotone_cdf _ hst) 1)
      (sub_nonneg.mpr (cdf_le_one _ _)) (sub_nonneg.mpr (cdf_le_one _ _))
  exact one_div_le_one_div_of_le hden_s (by nlinarith [hα.1])

/-- For `α ∈ [-1, 0]` and `Copula.aliMikhailHaq (-α)`, `M.parallelCopulaRatio` is monotone on
`{t ≥ 0 | 0 < ∏ u_i(t)}`. -/
theorem parallelCopulaRatio_amh_monotoneOn (M : DependentComponentModel 2)
    {α : ℝ} (hα : α ∈ Set.Icc (-1 : ℝ) 0) (hneg : -α ∈ Set.Icc (-1 : ℝ) 1)
    (hcop : M.copula = MultivariateCopula.equivBivariate.symm (Copula.aliMikhailHaq (-α) hneg)) :
    MonotoneOn M.parallelCopulaRatio
      {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin 2, cdf (M.marginal i) t} := by
  intro s hs t ht hst
  simp only [Set.mem_ofPred_eq] at hs ht
  rw [amh_parallel_eq M hneg hcop hs.2, amh_parallel_eq M hneg hcop ht.2]
  have hden_t : 0 < 1 - α * (1 - cdf (M.marginal 0) t) * (1 - cdf (M.marginal 1) t) := by
    have h0 : 0 ≤ 1 - cdf (M.marginal 0) t := sub_nonneg.mpr (cdf_le_one _ _)
    have h1 : 0 ≤ 1 - cdf (M.marginal 1) t := sub_nonneg.mpr (cdf_le_one _ _)
    nlinarith [hα.2, mul_nonneg h0 h1]
  have hprod : (1 - cdf (M.marginal 0) t) * (1 - cdf (M.marginal 1) t) ≤
      (1 - cdf (M.marginal 0) s) * (1 - cdf (M.marginal 1) s) :=
    mul_le_mul (sub_le_sub_left (monotone_cdf _ hst) 1) (sub_le_sub_left (monotone_cdf _ hst) 1)
      (sub_nonneg.mpr (cdf_le_one _ _)) (sub_nonneg.mpr (cdf_le_one _ _))
  exact one_div_le_one_div_of_le hden_t (by nlinarith [hα.2])

private lemma amh_den_eq_one_of_mem {α x y : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) (h0 : 1 - α * x * y = 0) :
    α = 1 ∧ x = 1 ∧ y = 1 := by
  have hxy : x * y ≤ 1 := (mul_le_mul_of_nonneg_left hy.2 hx.1).trans (by linarith [hx.2])
  have h1 : α * (x * y) = 1 := by linarith
  have hα_eq : α = 1 := le_antisymm hα.2 (by nlinarith [hα.1, mul_nonneg hx.1 hy.1])
  have hxy_eq : x * y = 1 := by rw [hα_eq, one_mul] at h1; exact h1
  refine ⟨hα_eq, le_antisymm hx.2 (by nlinarith [hx.1, hy.1, hy.2]),
    le_antisymm hy.2 (by nlinarith [hx.1, hx.2, hy.1])⟩

private lemma amh_survival_ratio_eval {α : ℝ} (hneg : -α ∈ Set.Icc (-1 : ℝ) 1)
    {u v : unitInterval} (hp : 0 < 1 + (-α) * (u : ℝ) * v) (hpu : 0 < (u : ℝ) * v) :
    (Copula.aliMikhailHaq (-α) hneg).survival u v / ((u : ℝ) * v) =
      (1 - α * ((u : ℝ) + v - 1)) / (1 - α * (u : ℝ) * v) := by
  rw [Copula.survival_aliMikhailHaq_apply hneg hp, div_right_comm, mul_div_cancel_left₀ _ hpu.ne']
  congr 1 <;> ring

private lemma amh_survival_ratio_diff {α u' u v' v : ℝ} (hα : α ∈ Set.Icc (-1 : ℝ) 1)
    (hu'0 : 0 ≤ u') (hu'u : u' ≤ u) (hu1 : u ≤ 1)
    (hv'0 : 0 ≤ v') (hv'v : v' ≤ v) (hv1 : v ≤ 1)
    (hduv : 0 < 1 - α * u * v) (hdu'v' : 0 < 1 - α * u' * v') :
    ∃ c ≥ 0, (1 - α * (u' + v' - 1)) / (1 - α * u' * v') -
      (1 - α * (u + v - 1)) / (1 - α * u * v) = α * c := by
  have hdu'v : 0 < 1 - α * u' * v := by
    by_cases h0 : 1 - α * u' * v = 0
    · exfalso
      rcases le_or_gt 0 α with hα0 | hα0
      · obtain ⟨rfl, rfl, rfl⟩ := amh_den_eq_one_of_mem ⟨hα0, hα.2⟩
          ⟨hu'0, hu'u.trans hu1⟩ ⟨hv'0.trans hv'v, hv1⟩ h0
        have : u = 1 := le_antisymm hu1 hu'u; subst this; linarith
      · have : α * (u' * v) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hα0.le
          (mul_nonneg hu'0 (hv'0.trans hv'v))
        linarith
    · have hle : α * u' * v ≤ 1 := by
        rcases le_or_gt 0 α with hα0 | hα0
        · rw [mul_assoc]
          exact (mul_le_of_le_one_left (mul_nonneg hu'0 (hv'0.trans hv'v)) hα.2).trans
            ((mul_le_mul_of_nonneg_left hv1 hu'0).trans (by linarith [hu'u.trans hu1]))
        · have : α * (u' * v) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hα0.le
            (mul_nonneg hu'0 (hv'0.trans hv'v))
          linarith
      exact lt_of_le_of_ne (sub_nonneg.mpr hle) (Ne.symm h0)
  let c1 := (u - u') * (1 - v) * (1 - α * v) / ((1 - α * u * v) * (1 - α * u' * v))
  let c2 := (v - v') * (1 - u') * (1 - α * u') / ((1 - α * u' * v) * (1 - α * u' * v'))
  have hc1 : 0 ≤ c1 := div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hu'u)
    (sub_nonneg.mpr hv1)) (by nlinarith [hα.1, hα.2, hv'0.trans hv'v])) (mul_pos hduv hdu'v).le
  have hc2 : 0 ≤ c2 := div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hv'v)
    (sub_nonneg.mpr (hu'u.trans hu1))) (by nlinarith [hα.1, hα.2])) (mul_pos hdu'v hdu'v').le
  refine ⟨c1 + c2, add_nonneg hc1 hc2, ?_⟩
  have h1 : (1 - α * (u' + v - 1)) / (1 - α * u' * v) -
      (1 - α * (u + v - 1)) / (1 - α * u * v) = α * c1 := by
    rw [div_sub_div _ _ hdu'v.ne' hduv.ne']; dsimp [c1]
    rw [show (1 - α * (u' + v - 1)) * (1 - α * u * v) -
        (1 - α * u' * v) * (1 - α * (u + v - 1)) =
        α * ((u - u') * (1 - v) * (1 - α * v)) by ring,
      mul_comm (1 - α * u' * v) (1 - α * u * v), mul_div_assoc]
  have h2 : (1 - α * (u' + v' - 1)) / (1 - α * u' * v') -
      (1 - α * (u' + v - 1)) / (1 - α * u' * v) = α * c2 := by
    rw [div_sub_div _ _ hdu'v'.ne' hdu'v.ne']; dsimp [c2]
    rw [show (1 - α * (u' + v' - 1)) * (1 - α * u' * v) -
        (1 - α * u' * v') * (1 - α * (u' + v - 1)) =
        α * ((v - v') * (1 - u') * (1 - α * u')) by ring,
      mul_comm (1 - α * u' * v') (1 - α * u' * v), mul_div_assoc]
  linarith

/-- For `α ∈ [0, 1]` and `Copula.aliMikhailHaq (-α)`, `M.seriesSurvivalCopulaRatio` is
monotone on `{t ≥ 0 | 0 < ∏ û_i(t)}`. -/
theorem seriesSurvivalCopulaRatio_amh_monotoneOn (M : DependentComponentModel 2)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (hneg : -α ∈ Set.Icc (-1 : ℝ) 1)
    (hcop : M.copula = MultivariateCopula.equivBivariate.symm (Copula.aliMikhailHaq (-α) hneg)) :
    MonotoneOn M.seriesSurvivalCopulaRatio
      {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin 2, survivalFun (M.marginal i) t} := by
  intro s hs t ht hst
  simp only [Set.mem_ofPred_eq, Fin.prod_univ_two] at hs ht
  let u := unitInterval.symm (cdfUnit (M.marginal 0) s)
  let v := unitInterval.symm (cdfUnit (M.marginal 1) s)
  let u' := unitInterval.symm (cdfUnit (M.marginal 0) t)
  let v' := unitInterval.symm (cdfUnit (M.marginal 1) t)
  have hu'u : (u' : ℝ) ≤ u := by
    simpa only [u, u', M.coe_symm_cdfUnit] using antitone_survivalFun (M.marginal 0) hst
  have hv'v : (v' : ℝ) ≤ v := by
    simpa only [v, v', M.coe_symm_cdfUnit] using antitone_survivalFun (M.marginal 1) hst
  have hgoal : M.seriesSurvivalCopulaRatio s ≤ M.seriesSurvivalCopulaRatio t ↔
      (Copula.aliMikhailHaq (-α) hneg).survival u v / ((u : ℝ) * v) ≤
        (Copula.aliMikhailHaq (-α) hneg).survival u' v' / ((u' : ℝ) * v') := by
    simp only [DependentComponentModel.seriesSurvivalCopulaRatio_apply, hcop,
      survival_equivBivariate_symm, Fin.prod_univ_two,
      MultivariateCopula.equivBivariate_symm_apply]
    simp only [u, v, u', v', M.coe_symm_cdfUnit]
  rw [hgoal]
  have hden_pos (x y : unitInterval) (h0 : 1 - α * (x : ℝ) * y ≠ 0) :
      0 < 1 + (-α) * (x : ℝ) * y := by
    have hxy : (x : ℝ) * y ≤ 1 :=
      (mul_le_mul_of_nonneg_left y.2.2 x.2.1).trans (by linarith [x.2.2])
    have hle : α * (x : ℝ) * y ≤ 1 := by
      rw [mul_assoc]; exact (mul_le_of_le_one_right hα.1 hxy).trans hα.2
    linarith [lt_of_le_of_ne (sub_nonneg.mpr hle) h0.symm]
  by_cases hduv : 1 - α * (u : ℝ) * v = 0
  · obtain ⟨_, hu1, hv1⟩ := amh_den_eq_one_of_mem hα u.2 v.2 hduv
    rw [show u = 1 from Subtype.ext hu1, show v = 1 from Subtype.ext hv1,
      Copula.one_left, Set.Icc.coe_one, mul_one, div_one]
    by_cases hdu'v' : 1 - α * (u' : ℝ) * v' = 0
    · obtain ⟨_, hu'1, hv'1⟩ := amh_den_eq_one_of_mem hα u'.2 v'.2 hdu'v'
      rw [show u' = 1 from Subtype.ext hu'1, show v' = 1 from Subtype.ext hv'1,
        Copula.one_left, Set.Icc.coe_one, mul_one, div_one]
    · have hp := hden_pos u' v' hdu'v'
      have hprod' : 0 < (u' : ℝ) * v' := by simpa only [u', v', M.coe_symm_cdfUnit] using ht.2
      rw [amh_survival_ratio_eval hneg hp hprod', le_div_iff₀ (by linarith [hp])]
      have : 0 ≤ α * (1 - (u' : ℝ)) * (1 - (v' : ℝ)) :=
        mul_nonneg (mul_nonneg hα.1 (unitInterval.one_sub_nonneg u'))
          (unitInterval.one_sub_nonneg v')
      linarith
  · by_cases hdu'v' : 1 - α * (u' : ℝ) * v' = 0
    · exfalso
      obtain ⟨hα1, hu'1, hv'1⟩ := amh_den_eq_one_of_mem hα u'.2 v'.2 hdu'v'
      exact hduv (by
        rw [hα1, le_antisymm u.2.2 (hu'1 ▸ hu'u), le_antisymm v.2.2 (hv'1 ▸ hv'v)]; norm_num)
    · have hp1 := hden_pos u v hduv
      have hp2 := hden_pos u' v' hdu'v'
      have hpu : 0 < (u : ℝ) * v := by simpa only [u, v, M.coe_symm_cdfUnit] using hs.2
      have hpu' : 0 < (u' : ℝ) * v' := by simpa only [u', v', M.coe_symm_cdfUnit] using ht.2
      rw [amh_survival_ratio_eval hneg hp1 hpu, amh_survival_ratio_eval hneg hp2 hpu']
      obtain ⟨c, hc0, hc⟩ := amh_survival_ratio_diff ⟨by linarith [hα.1], hα.2⟩
        u'.2.1 hu'u u.2.2 v'.2.1 hv'v v.2.2 (by linarith) (by linarith)
      linarith [mul_nonneg hα.1 hc0]

/-- For `α ∈ [-1, 0]` and `Copula.aliMikhailHaq (-α)`, `M.seriesSurvivalCopulaRatio` is
antitone on `{t ≥ 0 | 0 < ∏ û_i(t)}`. -/
theorem seriesSurvivalCopulaRatio_amh_antitoneOn (M : DependentComponentModel 2)
    {α : ℝ} (hα : α ∈ Set.Icc (-1 : ℝ) 0) (hneg : -α ∈ Set.Icc (-1 : ℝ) 1)
    (hcop : M.copula = MultivariateCopula.equivBivariate.symm (Copula.aliMikhailHaq (-α) hneg)) :
    AntitoneOn M.seriesSurvivalCopulaRatio
      {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin 2, survivalFun (M.marginal i) t} := by
  intro s hs t ht hst
  simp only [Set.mem_ofPred_eq, Fin.prod_univ_two] at hs ht
  let u := unitInterval.symm (cdfUnit (M.marginal 0) s)
  let v := unitInterval.symm (cdfUnit (M.marginal 1) s)
  let u' := unitInterval.symm (cdfUnit (M.marginal 0) t)
  let v' := unitInterval.symm (cdfUnit (M.marginal 1) t)
  have hu'u : (u' : ℝ) ≤ u := by
    simpa only [u, u', M.coe_symm_cdfUnit] using antitone_survivalFun (M.marginal 0) hst
  have hv'v : (v' : ℝ) ≤ v := by
    simpa only [v, v', M.coe_symm_cdfUnit] using antitone_survivalFun (M.marginal 1) hst
  have hgoal : M.seriesSurvivalCopulaRatio t ≤ M.seriesSurvivalCopulaRatio s ↔
      (Copula.aliMikhailHaq (-α) hneg).survival u' v' / ((u' : ℝ) * v') ≤
        (Copula.aliMikhailHaq (-α) hneg).survival u v / ((u : ℝ) * v) := by
    simp only [DependentComponentModel.seriesSurvivalCopulaRatio_apply, hcop,
      survival_equivBivariate_symm, Fin.prod_univ_two,
      MultivariateCopula.equivBivariate_symm_apply]
    simp only [u, v, u', v', M.coe_symm_cdfUnit]
  rw [hgoal]
  have hp1 : 0 < 1 + (-α) * (u : ℝ) * v := by
    nlinarith [hα.2, mul_nonneg (unitInterval.nonneg u) (unitInterval.nonneg v)]
  have hp2 : 0 < 1 + (-α) * (u' : ℝ) * v' := by
    nlinarith [hα.2, mul_nonneg (unitInterval.nonneg u') (unitInterval.nonneg v')]
  have hpu : 0 < (u : ℝ) * v := by simpa only [u, v, M.coe_symm_cdfUnit] using hs.2
  have hpu' : 0 < (u' : ℝ) * v' := by simpa only [u', v', M.coe_symm_cdfUnit] using ht.2
  rw [amh_survival_ratio_eval hneg hp1 hpu, amh_survival_ratio_eval hneg hp2 hpu']
  obtain ⟨c, hc0, hc⟩ := amh_survival_ratio_diff ⟨hα.1, by linarith [hα.2]⟩
    u'.2.1 hu'u u.2.2 v'.2.1 hv'v v.2.2 (by linarith) (by linarith)
  linarith [mul_nonpos_of_nonpos_of_nonneg hα.2 hc0]

/-- Parallel and series stochastic orderings for `Copula.aliMikhailHaq (-α)` when `α ∈ [0, 1]`. -/
theorem theorem_3_8_amh_pos (M : DependentComponentModel 2)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (hneg : -α ∈ Set.Icc (-1 : ℝ) 1)
    (hcop : M.copula = MultivariateCopula.equivBivariate.symm (Copula.aliMikhailHaq (-α) hneg)) :
    (RevHazardRateLe M.parallelLaw M.parallelIndepLaw ∧
      StochOrderLe M.parallelLaw M.parallelIndepLaw) ∧
    (HazardRateLe M.seriesIndepLaw M.seriesLaw ∧
      ((∀ i, cdf (M.marginal i) 0 = 0) → StochOrderLe M.seriesIndepLaw M.seriesLaw) ∧
      (Integrable id M.seriesIndepLaw → Integrable id M.seriesLaw →
        0 < survivalFun M.seriesLaw 0 → MrlOrderLe M.seriesIndepLaw M.seriesLaw)) :=
  ⟨theorem_2_2_parallel_rhr_decr M (parallelCopulaRatio_amh_antitoneOn M hα hneg hcop),
   theorem_2_3_series_hr_incr M (seriesSurvivalCopulaRatio_amh_monotoneOn M hα hneg hcop)⟩

/-- Parallel and series stochastic orderings for `Copula.aliMikhailHaq (-α)` when `α ∈ [-1, 0]`. -/
theorem theorem_3_8_amh_neg (M : DependentComponentModel 2)
    {α : ℝ} (hα : α ∈ Set.Icc (-1 : ℝ) 0) (hneg : -α ∈ Set.Icc (-1 : ℝ) 1)
    (hcop : M.copula = MultivariateCopula.equivBivariate.symm (Copula.aliMikhailHaq (-α) hneg)) :
    (RevHazardRateLe M.parallelIndepLaw M.parallelLaw ∧
      StochOrderLe M.parallelIndepLaw M.parallelLaw) ∧
    (HazardRateLe M.seriesLaw M.seriesIndepLaw ∧
      ((∀ i, cdf (M.marginal i) 0 = 0) → StochOrderLe M.seriesLaw M.seriesIndepLaw) ∧
      (Integrable id M.seriesLaw → Integrable id M.seriesIndepLaw →
        0 < survivalFun M.seriesIndepLaw 0 → MrlOrderLe M.seriesLaw M.seriesIndepLaw)) :=
  ⟨theorem_2_2_parallel_rhr_incr M (parallelCopulaRatio_amh_monotoneOn M hα hneg hcop),
   theorem_2_3_series_hr_decr M (seriesSurvivalCopulaRatio_amh_antitoneOn M hα hneg hcop)⟩

end AMH

/-! ### 4. Section 3.9: Fischer and Hinzmann's Copulas (`C_{10}`) -/

section FischerHinzmann

/-- Fischer–Hinzmann power-mean family expression
`((α min_i u_i)^m + ((1 - α) ∏_i u_i)^m)^{1/m}`. -/
def fischerHinzmannFun (d : ℕ) [NeZero d] (α m : ℝ) (u : Fin d → unitInterval) : ℝ :=
  ((α * Finset.univ.inf' Finset.univ_nonempty fun i ↦ (u i : ℝ)) ^ m +
    ((1 - α) * ∏ i : Fin d, (u i : ℝ)) ^ m) ^ (1 / m)

/-- Definitional expansion of `fischerHinzmannFun`. -/
theorem fischerHinzmannFun_def (d : ℕ) [NeZero d] (α m : ℝ) (u : Fin d → unitInterval) :
    fischerHinzmannFun d α m u =
      ((α * Finset.univ.inf' Finset.univ_nonempty fun i ↦ (u i : ℝ)) ^ m +
        ((1 - α) * ∏ i : Fin d, (u i : ℝ)) ^ m) ^ (1 / m) := by rfl

/-- Pointwise evaluation of `fischerHinzmannFun`. -/
@[simp, grind =]
theorem fischerHinzmannFun_apply (d : ℕ) [NeZero d] (α m : ℝ) (u : Fin d → unitInterval) :
    fischerHinzmannFun d α m u =
      ((α * Finset.univ.inf' Finset.univ_nonempty fun i ↦ (u i : ℝ)) ^ m +
        ((1 - α) * ∏ i : Fin d, (u i : ℝ)) ^ m) ^ (1 / m) := by rfl

/-- For `α ∈ [0, 1]` and `0 < m`, `u ↦ fischerHinzmannFun d α m u / ∏ i, u_i` is
coordinatewise antitone on `{u | ∀ i, 0 < u_i}`. -/
theorem fischerHinzmannFun_div_prod_antitoneOn (d : ℕ) [NeZero d] {α m : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hm : 0 < m) :
    AntitoneOn (fun u : Fin d → unitInterval ↦ fischerHinzmannFun d α m u / ∏ i : Fin d, (u i : ℝ))
      {u : Fin d → unitInterval | ∀ i, 0 < (u i : ℝ)} := by
  have hratio : AntitoneOn (fun u : Fin d → unitInterval ↦
        (Finset.univ.inf' Finset.univ_nonempty fun i ↦ (u i : ℝ)) / ∏ i : Fin d, (u i : ℝ))
      {u : Fin d → unitInterval | ∀ i, 0 < (u i : ℝ)} := fun u hu v hv huv ↦ by
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i ↦ (u i : ℝ))
    have hpx : ∏ i : Fin d, (u i : ℝ) = (u k : ℝ) * ∏ i ∈ Finset.univ.erase k, (u i : ℝ) :=
      (Finset.mul_prod_erase Finset.univ (fun i ↦ (u i : ℝ)) (Finset.mem_univ k)).symm
    have hpy : ∏ i : Fin d, (v i : ℝ) = (v k : ℝ) * ∏ i ∈ Finset.univ.erase k, (v i : ℝ) :=
      (Finset.mul_prod_erase Finset.univ (fun i ↦ (v i : ℝ)) (Finset.mem_univ k)).symm
    have hPx : 0 < ∏ i ∈ Finset.univ.erase k, (u i : ℝ) := Finset.prod_pos fun i _ ↦ hu i
    have hle : ∏ i ∈ Finset.univ.erase k, (u i : ℝ) ≤ ∏ i ∈ Finset.univ.erase k, (v i : ℝ) :=
      Finset.prod_le_prod₀ (fun i _ ↦ (hu i).le) fun i _ ↦ huv i
    dsimp only
    calc (Finset.univ.inf' Finset.univ_nonempty fun i ↦ (v i : ℝ)) / ∏ i : Fin d, (v i : ℝ)
        ≤ (v k : ℝ) / ∏ i : Fin d, (v i : ℝ) := div_le_div_of_nonneg_right
          (Finset.inf'_le _ (Finset.mem_univ k)) (Finset.prod_pos fun i _ ↦ hv i).le
      _ = 1 / ∏ i ∈ Finset.univ.erase k, (v i : ℝ) := by
          rw [hpy, div_mul_eq_div_div, div_self (hv k).ne']
      _ ≤ 1 / ∏ i ∈ Finset.univ.erase k, (u i : ℝ) := one_div_le_one_div_of_le hPx hle
      _ = (Finset.univ.inf' Finset.univ_nonempty fun i ↦ (u i : ℝ)) / ∏ i : Fin d, (u i : ℝ) := by
          rw [hk, hpx, div_mul_eq_div_div, div_self (hu k).ne']
  have heq (u : Fin d → unitInterval) (hu : ∀ i, 0 < (u i : ℝ)) :
      fischerHinzmannFun d α m u / ∏ i : Fin d, (u i : ℝ) =
        ((α * ((Finset.univ.inf' Finset.univ_nonempty fun i ↦ (u i : ℝ)) /
          ∏ i : Fin d, (u i : ℝ))) ^ m + (1 - α) ^ m) ^ (1 / m) := by
    have hp : 0 < ∏ i : Fin d, (u i : ℝ) := Finset.prod_pos fun i _ ↦ hu i
    have hinf_nn : 0 ≤ Finset.univ.inf' Finset.univ_nonempty fun i ↦ (u i : ℝ) :=
      (Finset.le_inf'_iff _ _).mpr fun i _ ↦ unitInterval.nonneg _
    have h1 : ((α * ((Finset.univ.inf' Finset.univ_nonempty fun i ↦ (u i : ℝ)) /
          ∏ i : Fin d, (u i : ℝ))) ^ m + (1 - α) ^ m) * (∏ i : Fin d, (u i : ℝ)) ^ m =
        (α * Finset.univ.inf' Finset.univ_nonempty fun i ↦ (u i : ℝ)) ^ m +
          ((1 - α) * ∏ i : Fin d, (u i : ℝ)) ^ m := by
      rw [add_mul, ← Real.mul_rpow (mul_nonneg hα.1 (div_nonneg hinf_nn hp.le)) hp.le,
        ← Real.mul_rpow (sub_nonneg.mpr hα.2) hp.le]
      congr 2; rw [mul_div_assoc', div_mul_cancel₀ _ hp.ne']
    have hpow_nn : 0 ≤ (α * ((Finset.univ.inf' Finset.univ_nonempty fun i ↦ (u i : ℝ)) /
        ∏ i : Fin d, (u i : ℝ))) ^ m + (1 - α) ^ m := add_nonneg
      (Real.rpow_nonneg (mul_nonneg hα.1 (div_nonneg hinf_nn hp.le)) m)
      (Real.rpow_nonneg (sub_nonneg.mpr hα.2) m)
    rw [fischerHinzmannFun_apply, div_eq_iff hp.ne']
    conv_lhs => rw [← h1]
    rw [Real.mul_rpow hpow_nn (Real.rpow_nonneg hp.le m), ← Real.rpow_mul hp.le,
      mul_one_div_cancel hm.ne', Real.rpow_one]
  intro u hu v hv huv
  dsimp only
  rw [heq u hu, heq v hv]
  have hbase : α * ((Finset.univ.inf' Finset.univ_nonempty fun i ↦ (u i : ℝ)) /
        ∏ i : Fin d, (u i : ℝ)) ≥ α * ((Finset.univ.inf' Finset.univ_nonempty fun i ↦ (v i : ℝ)) /
        ∏ i : Fin d, (v i : ℝ)) := mul_le_mul_of_nonneg_left (hratio hu hv huv) hα.1
  have hv_nn : 0 ≤ α * ((Finset.univ.inf' Finset.univ_nonempty fun i ↦ (v i : ℝ)) /
      ∏ i : Fin d, (v i : ℝ)) := mul_nonneg hα.1 (div_nonneg
    ((Finset.le_inf'_iff _ _).mpr fun i _ ↦ unitInterval.nonneg _)
    (Finset.prod_pos fun i _ ↦ hv i).le)
  have hadd_nn : 0 ≤ (α * ((Finset.univ.inf' Finset.univ_nonempty fun i ↦ (v i : ℝ)) /
      ∏ i : Fin d, (v i : ℝ))) ^ m + (1 - α) ^ m :=
    add_nonneg (Real.rpow_nonneg hv_nn m) (Real.rpow_nonneg (sub_nonneg.mpr hα.2) m)
  exact Real.rpow_le_rpow hadd_nn
    (add_le_add (Real.rpow_le_rpow hv_nn hbase hm.le) le_rfl) (one_div_nonneg.mpr hm.le)

/-- Multivariate `m = 1` Fischer–Hinzmann copula `α M + (1 - α) Π` for `d ≥ 1` (`[NeZero d]`)
and `α : unitInterval`. -/
def fischerHinzmannOneCopula (d : ℕ) [NeZero d] (α : unitInterval) : MultivariateCopula d :=
  MultivariateCopula.mix (unitInterval.symm α)
    (MultivariateCopula.frechetUpper d) (MultivariateCopula.indep d)

/-- Definitional expansion of `fischerHinzmannOneCopula`. -/
theorem fischerHinzmannOneCopula_def (d : ℕ) [NeZero d] (α : unitInterval) :
    fischerHinzmannOneCopula d α = MultivariateCopula.mix (unitInterval.symm α)
      (MultivariateCopula.frechetUpper d) (MultivariateCopula.indep d) := by rfl

/-- Pointwise evaluation of `fischerHinzmannOneCopula`. -/
@[simp, grind =]
theorem fischerHinzmannOneCopula_apply (d : ℕ) [NeZero d] (α : unitInterval)
    (u : Fin d → unitInterval) :
    fischerHinzmannOneCopula d α u =
      (α : ℝ) * (Finset.univ.inf' Finset.univ_nonempty fun i ↦ (u i : ℝ)) +
        (1 - (α : ℝ)) * ∏ i : Fin d, (u i : ℝ) := by
  rw [fischerHinzmannOneCopula_def, MultivariateCopula.mix_apply,
    MultivariateCopula.frechetUpper_apply, MultivariateCopula.indep_apply,
    unitInterval.coe_symm_eq, sub_sub_cancel]

/-- Agreement of `fischerHinzmannOneCopula` with `fischerHinzmannFun d α 1`. -/
theorem fischerHinzmannOneCopula_eq_fischerHinzmannFun (d : ℕ) [NeZero d] (α : unitInterval)
    (u : Fin d → unitInterval) :
    fischerHinzmannOneCopula d α u = fischerHinzmannFun d α 1 u := by
  rw [fischerHinzmannOneCopula_apply, fischerHinzmannFun_apply, div_one,
    Real.rpow_one, Real.rpow_one, Real.rpow_one]

/-- Every `m = 1` Fischer–Hinzmann copula is radially symmetric in any dimension `d ≥ 1`. -/
theorem isRadiallySymmetric_fischerHinzmannOneCopula (d : ℕ) [NeZero d] (α : unitInterval) :
    IsRadiallySymmetric (fischerHinzmannOneCopula d α) := by
  rw [isRadiallySymmetric_iff, fischerHinzmannOneCopula_def, MultivariateCopula.survival_mix,
    MultivariateCopula.survival_frechetUpper, MultivariateCopula.survival_indep]

/-- Parallel and series ratio monotonicities and stochastic orderings for `fischerHinzmannOneCopula`
in arbitrary dimension `d ≥ 1` and for arbitrary marginals. -/
theorem theorem_3_9_fischerHinzmannOne {d : ℕ} [NeZero d] (M : DependentComponentModel d)
    (α : unitInterval) (hcop : M.copula = fischerHinzmannOneCopula d α) :
    AntitoneOn M.parallelCopulaRatio
      {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, cdf (M.marginal i) t} ∧
    MonotoneOn M.seriesSurvivalCopulaRatio
      {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, survivalFun (M.marginal i) t} ∧
    (RevHazardRateLe M.parallelLaw M.parallelIndepLaw ∧
      StochOrderLe M.parallelLaw M.parallelIndepLaw) ∧
    (HazardRateLe M.seriesIndepLaw M.seriesLaw ∧
      ((∀ i, cdf (M.marginal i) 0 = 0) → StochOrderLe M.seriesIndepLaw M.seriesLaw) ∧
      (Integrable id M.seriesIndepLaw → Integrable id M.seriesLaw →
        0 < survivalFun M.seriesLaw 0 → MrlOrderLe M.seriesIndepLaw M.seriesLaw)) := by
  have hpar_eq : ∀ t ∈ {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, cdf (M.marginal i) t},
      M.parallelCopulaRatio t =
        (α : ℝ) * ((Finset.univ.inf' Finset.univ_nonempty fun i : Fin d ↦ cdf (M.marginal i) t) /
          ∏ i : Fin d, cdf (M.marginal i) t) + (1 - (α : ℝ)) := by
    intro t ht
    simp only [Set.mem_ofPred_eq] at ht
    simp only [DependentComponentModel.parallelCopulaRatio_apply, hcop,
      fischerHinzmannOneCopula_apply, coe_cdfUnit]
    rw [add_div, mul_div_assoc, mul_div_cancel_right₀ _ ht.2.ne']
  have hser_eq : ∀ t ∈ {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, survivalFun (M.marginal i) t},
      M.seriesSurvivalCopulaRatio t =
        (α : ℝ) * ((Finset.univ.inf' Finset.univ_nonempty
            fun i : Fin d ↦ survivalFun (M.marginal i) t) /
          ∏ i : Fin d, survivalFun (M.marginal i) t) + (1 - (α : ℝ)) := by
    intro t ht
    simp only [Set.mem_ofPred_eq] at ht
    have hsurv : M.copula.survival = fischerHinzmannOneCopula d α := by
      rw [hcop]; exact (isRadiallySymmetric_iff.mp
        (isRadiallySymmetric_fischerHinzmannOneCopula d α))
    simp only [DependentComponentModel.seriesSurvivalCopulaRatio_apply, hsurv,
      fischerHinzmannOneCopula_apply, M.coe_symm_cdfUnit]
    rw [add_div, mul_div_assoc, mul_div_cancel_right₀ _ ht.2.ne']
  have hpar_anti : AntitoneOn M.parallelCopulaRatio
      {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, cdf (M.marginal i) t} := by
    refine AntitoneOn.congr (fun s hs t ht hst ↦ ?_) (fun t ht ↦ (hpar_eq t ht).symm)
    have hpos : ∀ i, ∀ x ∈ {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, cdf (M.marginal i) t},
        0 < cdf (M.marginal i) x := fun i x hx ↦ by
      have hp : cdf (M.marginal i) x * ∏ j ∈ Finset.univ.erase i, cdf (M.marginal j) x > 0 := by
        simpa only [Finset.mul_prod_erase Finset.univ (fun j ↦ cdf (M.marginal j) x)
          (Finset.mem_univ i)] using hx.2
      exact pos_of_mul_pos_left hp (Finset.prod_nonneg fun _ _ ↦ cdf_nonneg _ _)
    have hm := min_div_prod_antitoneOn hpos (fun i _ _ _ _ h ↦ monotone_cdf (M.marginal i) h)
      hs ht hst
    dsimp only at hm ⊢
    linarith [mul_le_mul_of_nonneg_left hm (unitInterval.nonneg α)]
  have hser_mono : MonotoneOn M.seriesSurvivalCopulaRatio
      {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, survivalFun (M.marginal i) t} := by
    refine MonotoneOn.congr (fun s hs t ht hst ↦ ?_) (fun t ht ↦ (hser_eq t ht).symm)
    have hpos : ∀ i, ∀ x ∈ {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, survivalFun (M.marginal i) t},
        0 < survivalFun (M.marginal i) x := fun i x hx ↦ by
      have hp : (survivalFun (M.marginal i) x) *
          ∏ j ∈ Finset.univ.erase i, survivalFun (M.marginal j) x > 0 := by
        simpa only [Finset.mul_prod_erase Finset.univ (fun j ↦ survivalFun (M.marginal j) x)
          (Finset.mem_univ i)] using hx.2
      exact pos_of_mul_pos_left hp (Finset.prod_nonneg fun _ _ ↦ survivalFun_nonneg _ _)
    have hm := min_div_prod_monotoneOn hpos
      (fun i _ _ _ _ h ↦ antitone_survivalFun (M.marginal i) h) hs ht hst
    dsimp only at hm ⊢
    linarith [mul_le_mul_of_nonneg_left hm (unitInterval.nonneg α)]
  exact ⟨hpar_anti, hser_mono,
    theorem_2_2_parallel_rhr_decr M hpar_anti, theorem_2_3_series_hr_incr M hser_mono⟩

end FischerHinzmann
/-! ### 5. Benchmark Sanity Checks on Exponential Marginals -/
section Benchmarks

/-- Benchmark non-vacuity sanity check: `DependentComponentModel 2` with `expMeasure 1`
marginals and `marshallOlkinCopula`, `Copula.aliMikhailHaq`, and `fischerHinzmannOneCopula`
satisfies all hypotheses and conclusions of the Section 3.7–3.9 ordering theorems. -/
theorem benchmark_exp1_mo_amh_fh :
    ∃ (M_mo M_amh M_fh : DependentComponentModel 2),
      (∀ i, M_mo.marginal i = expMeasure 1) ∧ (∀ i, M_amh.marginal i = expMeasure 1) ∧
      (∀ i, M_fh.marginal i = expMeasure 1) ∧
      M_mo.copula = MultivariateCopula.equivBivariate.symm
        (marshallOlkinCopula (1 / 2) (1 / 3) (by norm_num) (by norm_num)) ∧
      M_amh.copula = MultivariateCopula.equivBivariate.symm
        (Copula.aliMikhailHaq (-(1 / 2)) (by norm_num)) ∧
      M_fh.copula = fischerHinzmannOneCopula 2 ⟨1 / 2, by norm_num, by norm_num⟩ ∧
      RevHazardRateLe M_mo.parallelLaw M_mo.parallelIndepLaw ∧
      HazardRateLe M_amh.seriesIndepLaw M_amh.seriesLaw ∧
      HazardRateLe M_fh.seriesIndepLaw M_fh.seriesLaw := by
  have hprob : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  have hsupp : expMeasure (1 : ℝ) (Set.Iio 0) = 0 :=
    measure_mono_null (fun _ hx ↦ not_lt.mpr (le_of_lt hx))
      (ae_iff.mp (TauCeti.Probability.ae_pos_expMeasure 1))
  let M_mo : DependentComponentModel 2 := ⟨fun _ ↦ expMeasure 1, fun _ ↦ hprob, fun _ ↦ hsupp,
    MultivariateCopula.equivBivariate.symm
      (marshallOlkinCopula (1 / 2) (1 / 3) (by norm_num) (by norm_num))⟩
  let M_amh : DependentComponentModel 2 := ⟨fun _ ↦ expMeasure 1, fun _ ↦ hprob, fun _ ↦ hsupp,
    MultivariateCopula.equivBivariate.symm (Copula.aliMikhailHaq (-(1 / 2)) (by norm_num))⟩
  let M_fh : DependentComponentModel 2 := ⟨fun _ ↦ expMeasure 1, fun _ ↦ hprob, fun _ ↦ hsupp,
    fischerHinzmannOneCopula 2 ⟨1 / 2, by norm_num, by norm_num⟩⟩
  exact ⟨M_mo, M_amh, M_fh, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, rfl, rfl, rfl,
    (theorem_3_7_marshallOlkin_parallel M_mo (by norm_num) (by norm_num) rfl).1,
    (theorem_3_8_amh_pos M_amh (α := 1 / 2) (by norm_num) (by norm_num) rfl).2.1,
    (theorem_3_9_fischerHinzmannOne M_fh ⟨1 / 2, by norm_num, by norm_num⟩ rfl).2.2.2.1⟩

end Benchmarks

end Papers.arxiv_2503_21286
