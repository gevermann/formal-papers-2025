module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pravesh K. Kothari, Jeff Xu, "Smooth
   Trade-off for Tensor PCA via Sharp Bounds for Kikuchi Matrices", arXiv:2510.03061,
   https://arxiv.org/abs/2510.03061. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_03061.Defs
public import Papers.arxiv_2510_03061.Spectral
public import Papers.arxiv_2510_03061.EvenWalks
public import Papers.arxiv_2510_03061.EvenTrace
public import Papers.arxiv_2510_03061.OddWalks
public import Papers.arxiv_2510_03061.OddTrace
public import Papers.arxiv_2510_03061.OddTraceMain
public import Papers.arxiv_2510_03061.OddCross

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Detection, Bandeira's Conjecture, and General-Prior Extensions for Tensor PCA

This module proves the Tensor PCA detection trade-off (`Theorem 1.5` /
`thm:tensor-pca-application`, `main.tex:385-396`, `main.tex:954-994`), the resolution of
Bandeira's Conjecture (`Conjecture 1.1`, `main.tex:179-184`), and the general-prior extension
(`main.tex:403-404`) for both even `r ≥ 4` and odd `r ≥ 3`.

## Main results

* `planted_kikuchiEven_rayleigh`: exact planted quadratic form
  `u_v ⬝ᵥ (M_ℓ(v^{\otimes r}) *ᵥ u_v) / (u_v ⬝ᵥ u_v) = (n - ℓ).choose (r/2) * ℓ.choose (r/2)`
  for boolean `v ∈ {±1}^n` (`main.tex:237-239, 960-965`).
* `planted_kikuchiOdd_rayleigh`: exact odd-`r` planted quadratic form
  `u_v ⬝ᵥ (M_ℓ(v^{\otimes r}) *ᵥ u_v) / (u_v ⬝ᵥ u_v) = ℓ.choose h * (ℓ-h).choose h *
  (n-ℓ).choose h * (n-ℓ-h).choose h * (n-ℓ-2h) = Θ_r(n^r ℓ^{r-1})` (`main.tex:984-994`,
  recording the `n^r ℓ^{r-1}` vs `n^{r+1} ℓ^r` typo in `## Formalization Notes`).
* `thm_tensor_pca_application`: **Theorem 1.5** (`main.tex:385-396`): for every `r ≥ 3` (both
  even and odd), there exist `δ > 0` and `C_r > 0` such that for all `1 ≤ ℓ ≤ n^δ` and
  `λ ≥ C_r · n^{-r/4} · ℓ^{1/2 - r/4}`, the explicit spectral-norm detector
  `f(T) := decide (B < ‖M_ℓ(T)‖_{sp})` distinguishes `G` from `G + λ v^{\otimes r}` with
  error probability `o_n(1)` (and likewise the deterministic trace-power detector
  `Tr(M_ℓ(T)^{2q}) > (2 B)^{2q}`).
* `bandeira_conjecture_proved`: unconditional proof of `BandeiraConjecture r` (`Conjecture 1.1`,
  `main.tex:179-184`) for every even `r ≥ 4`.
* `thm_general_prior_even`, `thm_general_prior_odd`: general-prior detection (`main.tex:403-404`)
  for any probability measure `π` on `ℝ` with `∫ x² ∂π = 1`.
-/

public section

namespace Papers.arxiv_2510_03061

open MeasureTheory ProbabilityTheory
open scoped symmDiff Matrix

section PlantedQuadraticForms

/-- Canonical planted test vector `u_v[I] = ∏_{i ∈ I} v i` for `v : Fin n → ℝ`. -/
public abbrev plantedTestVec {n ℓ : ℕ} (v : Fin n → ℝ) : SubsetIdx n ℓ → ℝ :=
  plantedTensor (r := ℓ) v

/-- Entry formula for `plantedTestVec`. -/
theorem plantedTestVec_apply {n ℓ : ℕ} (v : Fin n → ℝ) (I : SubsetIdx n ℓ) :
    plantedTestVec (ℓ := ℓ) v I = ∏ i ∈ I.1, v i := rfl

/-- For a boolean vector `v ∈ {±1}^n`, `u_v ⬝ᵥ u_v = n.choose ℓ`. -/
theorem plantedTestVec_dot_self_bool {n ℓ : ℕ} {v : Fin n → ℝ} (hv : ∀ i, v i = 1 ∨ v i = -1) :
    plantedTestVec (ℓ := ℓ) v ⬝ᵥ plantedTestVec (ℓ := ℓ) v = (n.choose ℓ : ℝ) := by
  have hsq : ∀ i : Fin n, v i * v i = 1 := fun i ↦ by rcases hv i with h | h <;> simp [h]
  simp only [dotProduct, plantedTestVec, plantedTensor_apply]
  have hterm : ∀ I : SubsetIdx n ℓ, (∏ i ∈ I.1, v i) * (∏ i ∈ I.1, v i) = 1 := fun I ↦ by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ ↦ hsq i
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, card_subsetIdx, nsmul_eq_mul, mul_one]

/-- Exact planted entry identity for even `r`: for `v ∈ {±1}^n` and `|I ∆ J| = r`,
`u_v[I] * plantedTensor v (I ∆ J) * u_v[J] = 1`. -/
theorem plantedTestVec_even_term_bool {n r ℓ : ℕ} {v : Fin n → ℝ} (hv : ∀ i, v i = 1 ∨ v i = -1)
    (I J : SubsetIdx n ℓ) (hIJ : (I.1 ∆ J.1).card = r) :
    plantedTestVec v I * plantedTensor v ⟨I.1 ∆ J.1, hIJ⟩ * plantedTestVec v J = 1 := by
  have hsq : ∀ i : Fin n, v i * v i = 1 := fun i ↦ by rcases hv i with h | h <;> simp [h]
  simp only [plantedTestVec, plantedTensor_apply]
  have hdisj : Disjoint (I.1 \ J.1) (J.1 \ I.1) := disjoint_sdiff_sdiff
  have h1 : (∏ i ∈ I.1, v i) = (∏ i ∈ I.1 \ J.1, v i) * (∏ i ∈ I.1 ∩ J.1, v i) := by
    rw [← Finset.prod_union (disjoint_sdiff_self_left.mono_right Finset.inter_subset_right),
      Finset.sdiff_union_inter]
  have h2 : (∏ i ∈ J.1, v i) = (∏ i ∈ J.1 \ I.1, v i) * (∏ i ∈ I.1 ∩ J.1, v i) := by
    rw [Finset.inter_comm I.1 J.1,
      ← Finset.prod_union (disjoint_sdiff_self_left.mono_right Finset.inter_subset_right),
      Finset.sdiff_union_inter]
  have h3 : (∏ i ∈ I.1 ∆ J.1, v i) = (∏ i ∈ I.1 \ J.1, v i) * (∏ i ∈ J.1 \ I.1, v i) := by
    rw [symmDiff_def, Finset.prod_union hdisj]
  rw [h1, h2, h3]
  have hp : ∀ S : Finset (Fin n), (∏ i ∈ S, v i) * (∏ i ∈ S, v i) = 1 := fun S ↦ by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun i _ ↦ hsq i
  calc (∏ i ∈ I.1 \ J.1, v i) * (∏ i ∈ I.1 ∩ J.1, v i) *
        ((∏ i ∈ I.1 \ J.1, v i) * (∏ i ∈ J.1 \ I.1, v i)) *
        ((∏ i ∈ J.1 \ I.1, v i) * (∏ i ∈ I.1 ∩ J.1, v i))
      = ((∏ i ∈ I.1 \ J.1, v i) * (∏ i ∈ I.1 \ J.1, v i)) *
        ((∏ i ∈ J.1 \ I.1, v i) * (∏ i ∈ J.1 \ I.1, v i)) *
        ((∏ i ∈ I.1 ∩ J.1, v i) * (∏ i ∈ I.1 ∩ J.1, v i)) := by ring
    _ = 1 * 1 * 1 := by rw [hp, hp, hp]
    _ = 1 := by ring

/-- **Even-`r` Planted Quadratic Form** (`main.tex:237-239, 960-965`):
for even `r`, `v ∈ {±1}^n`, and `ℓ ≤ n`,
`u_v ⬝ᵥ (M_ℓ(v^{\otimes r}) *ᵥ u_v) = choose n ℓ * choose (n - ℓ) (r / 2) * choose ℓ (r / 2)`,
hence `‖M_ℓ(v^{\otimes r})‖_{sp} ≥ choose (n - ℓ) (r / 2) * choose ℓ (r / 2)`. -/
theorem planted_kikuchiEven_rayleigh {n r ℓ : ℕ} (hr : Even r) (hℓn : ℓ ≤ n)
    {v : Fin n → ℝ} (hv : ∀ i, v i = 1 ∨ v i = -1) :
    plantedTestVec (ℓ := ℓ) v ⬝ᵥ (kikuchiMatrixEven n r ℓ (plantedTensor v) *ᵥ plantedTestVec v) =
      (n.choose ℓ : ℝ) * (((n - ℓ).choose (r / 2) * ℓ.choose (r / 2) : ℕ) : ℝ) ∧
    (((n - ℓ).choose (r / 2) * ℓ.choose (r / 2) : ℕ) : ℝ) ≤
      matrixSpectralNorm (kikuchiMatrixEven n r ℓ (plantedTensor v)) := by
  have hquad : plantedTestVec (ℓ := ℓ) v ⬝ᵥ
      (kikuchiMatrixEven n r ℓ (plantedTensor v) *ᵥ plantedTestVec v) =
      (n.choose ℓ : ℝ) * (((n - ℓ).choose (r / 2) * ℓ.choose (r / 2) : ℕ) : ℝ) := by
    simp only [dotProduct, Matrix.mulVec, kikuchiMatrixEven_apply]
    have hrow : ∀ I : SubsetIdx n ℓ,
        plantedTestVec v I * ∑ J : SubsetIdx n ℓ,
          (if h : (I.1 ∆ J.1).card = r then plantedTensor v ⟨I.1 ∆ J.1, h⟩ else 0) *
            plantedTestVec v J =
        (((n - ℓ).choose (r / 2) * ℓ.choose (r / 2) : ℕ) : ℝ) := by
      intro I
      rw [Finset.mul_sum]
      have hterm : ∀ J : SubsetIdx n ℓ,
          plantedTestVec v I *
            ((if h : (I.1 ∆ J.1).card = r then plantedTensor v ⟨I.1 ∆ J.1, h⟩ else 0) *
              plantedTestVec v J) =
          if (I.1 ∆ J.1).card = r then 1 else 0 := by
        intro J
        split_ifs with h
        · have := plantedTestVec_even_term_bool hv I J h; linarith
        · ring
      simp_rw [hterm]
      rw [Finset.sum_boole, card_kikuchiEven_neighbors hr I]
    simp_rw [hrow]
    rw [Finset.sum_const, Finset.card_univ, card_subsetIdx, nsmul_eq_mul]
  refine ⟨hquad, ?_⟩
  have hpos : (0 : ℝ) < plantedTestVec (ℓ := ℓ) v ⬝ᵥ plantedTestVec v := by
    rw [plantedTestVec_dot_self_bool hv]
    exact_mod_cast Nat.choose_pos hℓn
  have hray := rayleigh_div_le_matrixSpectralNorm (kikuchiMatrixEven n r ℓ (plantedTensor v)) hpos
  rw [hquad, plantedTestVec_dot_self_bool hv,
    mul_div_cancel_left₀ _ (by exact_mod_cast (Nat.choose_pos hℓn).ne')] at hray
  exact hray

/-- Exact cardinality of odd-`r` step configurations leaving a fixed `I : SubsetIdx n ℓ`:
`∑_{J : |I ∆ J| = 2r - 2} |kikuchiOddStepSet I J| =
choose ℓ h * choose (ℓ - h) h * choose (n - ℓ) h * choose (n - ℓ - h) h * (n - ℓ - 2 * h)`. -/
theorem sum_card_kikuchiOddStepSet {n r ℓ : ℕ} (hr : Odd r) (hr3 : 3 ≤ r) (I : SubsetIdx n ℓ) :
    (∑ J ∈ Finset.univ.filter (fun J : SubsetIdx n ℓ ↦ (I.1 ∆ J.1).card = 2 * r - 2),
      (kikuchiOddStepSet (r := r) I J).card) =
      ℓ.choose (r / 2) * (ℓ - r / 2).choose (r / 2) *
        (n - ℓ).choose (r / 2) * (n - ℓ - r / 2).choose (r / 2) * (n - ℓ - 2 * (r / 2)) := by
  classical
  let h := r / 2
  have hr_eq : 2 * h + 1 = r := by rcases hr with ⟨k, rfl⟩; omega
  have hcomp_c : (Finset.univ \ I.1).card = n - ℓ := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, I.2]
  -- Count `Σ J, kikuchiOddStepSet I J` by bijecting with choices `(S₁, S₂, T₁, T₂, w)`!
  rw [← Finset.card_sigma]
  let S_S12 := (I.1.powersetCard h).sigma fun S₁ ↦ (I.1 \ S₁).powersetCard h
  let S_T12 := ((Finset.univ \ I.1).powersetCard h).sigma fun T₁ ↦
    ((Finset.univ \ I.1) \ T₁).powersetCard h
  let Big := (S_S12 ×ˢ S_T12).sigma fun p ↦ Finset.univ \ (I.1 ∪ p.2.1 ∪ p.2.2)
  have hBig_card : Big.card =
      ℓ.choose h * (ℓ - h).choose h * (n - ℓ).choose h * (n - ℓ - h).choose h * (n - ℓ -
        2 * h) := by
    rw [Finset.card_sigma]
    have hinner : ∀ p ∈ S_S12 ×ˢ S_T12, (Finset.univ \ (I.1 ∪ p.2.1 ∪ p.2.2)).card =
      n - ℓ - 2 * h := by
      intro p hp
      simp only [S_S12, S_T12, Finset.mem_product, Finset.mem_sigma, Finset.mem_powersetCard] at hp
      rcases hp with ⟨_, ⟨hT1sub, hT1c⟩, ⟨hT2sub, hT2c⟩⟩
      have hd1 : Disjoint I.1 p.2.1 :=
        Disjoint.mono_right hT1sub disjoint_sdiff_self_right
      have hd2 : Disjoint (I.1 ∪ p.2.1) p.2.2 := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        have hmem := hT2sub hx2
        simp only [Finset.mem_sdiff, Finset.mem_union] at hx1 hmem
        rcases hx1 with hxI | hxT1
        · exact hmem.1.2 hxI
        · exact hmem.2 hxT1
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, I.2, hT1c, hT2c]
      omega
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, Finset.card_product]
    have hS12 : S_S12.card = ℓ.choose h * (ℓ - h).choose h := by
      rw [Finset.card_sigma]
      have hc : ∀ S₁ ∈ I.1.powersetCard h, ((I.1 \ S₁).powersetCard h).card = (ℓ - h).choose h := by
        intro S₁ hS₁; have hm := Finset.mem_powersetCard.mp hS₁
        rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hm.1, I.2, hm.2]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, I.2]
    have hT12 : S_T12.card = (n - ℓ).choose h * (n - ℓ - h).choose h := by
      rw [Finset.card_sigma]
      have hc : ∀ T₁ ∈ (Finset.univ \ I.1).powersetCard h,
          (((Finset.univ \ I.1) \ T₁).powersetCard h).card = (n - ℓ - h).choose h := by
        intro T₁ hT₁; have hm := Finset.mem_powersetCard.mp hT₁
        rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hm.1, hcomp_c, hm.2]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, hcomp_c]
    rw [hS12, hT12]; ring
  rw [← hBig_card]
  refine Finset.card_bij
    (fun x _ ↦ ⟨⟨⟨x.2.2.1, (I.1 \ x.1.1) \ x.2.2.1⟩, ⟨x.2.2.2, (x.1.1 \ I.1) \ x.2.2.2⟩⟩, x.2.1⟩)
    (fun x hx ↦ ?_) (fun a ha b hb heq ↦ ?_) (fun y hy ↦ ?_)
  · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_kikuchiOddStepSet, Finset.mem_union] at hx
    rcases hx with ⟨hIJ, hw, ⟨hS1sub, hS1c⟩, ⟨hT1sub, hT1c⟩⟩
    have hsdI : (I.1 \ x.1.1).card = 2 * h := by
      have := card_symmDiff_eq_two_mul_card_sdiff (I.2.trans x.1.2.symm); omega
    have hsdJ : (x.1.1 \ I.1).card = 2 * h := by
      have := card_symmDiff_eq_two_mul_card_sdiff (x.1.2.trans I.2.symm)
      rw [symmDiff_comm] at this; omega
    have hS2c : ((I.1 \ x.1.1) \ x.2.2.1).card = h := by
      rw [Finset.card_sdiff_of_subset hS1sub, hsdI, hS1c]; omega
    have hT2c : ((x.1.1 \ I.1) \ x.2.2.2).card = h := by
      rw [Finset.card_sdiff_of_subset hT1sub, hsdJ, hT1c]; omega
    refine Finset.mem_sigma.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_sigma.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨hS1sub.trans Finset.sdiff_subset, hS1c⟩,
        Finset.mem_powersetCard.mpr ⟨fun z hz ↦ Finset.mem_sdiff.mpr
          ⟨(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hz).1).1, (Finset.mem_sdiff.mp hz).2⟩, hS2c⟩⟩,
      Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨fun z hz ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp (hT1sub hz)).2⟩,
          hT1c⟩,
        Finset.mem_powersetCard.mpr ⟨fun z hz ↦ Finset.mem_sdiff.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
            (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hz).1).2⟩,
            (Finset.mem_sdiff.mp hz).2⟩, hT2c⟩⟩⟩, ?_⟩
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [Finset.mem_union]; rintro ((h1 | h2) | h3)
    · exact hw (Or.inl h1)
    · exact hw (Or.inr (Finset.mem_sdiff.mp (hT1sub h2)).1)
    · exact hw (Or.inr (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h3).1).1)
  · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_kikuchiOddStepSet] at ha hb
    have hw : a.2.1 = b.2.1 := by simpa using congrArg Sigma.snd heq
    have hf := congrArg Sigma.fst heq
    simp only [Prod.mk.injEq, Sigma.mk.inj_iff] at hf
    have hS1 : a.2.2.1 = b.2.2.1 := hf.1.1
    have hS2 : (I.1 \ a.1.1) \ a.2.2.1 = (I.1 \ b.1.1) \ b.2.2.1 := eq_of_heq hf.1.2
    have hT1 : a.2.2.2 = b.2.2.2 := hf.2.1
    have hT2 : (a.1.1 \ I.1) \ a.2.2.2 = (b.1.1 \ I.1) \ b.2.2.2 := eq_of_heq hf.2.2
    have hIJ : I.1 \ a.1.1 = I.1 \ b.1.1 := by
      rw [← Finset.sdiff_union_of_subset ha.2.2.1.1, ← Finset.sdiff_union_of_subset hb.2.2.1.1,
        hS2, hS1]
    have hJI : a.1.1 \ I.1 = b.1.1 \ I.1 := by
      rw [← Finset.sdiff_union_of_subset ha.2.2.2.1, ← Finset.sdiff_union_of_subset hb.2.2.2.1,
        hT2, hT1]
    have hJ : a.1 = b.1 := by
      apply Subtype.ext; ext z; by_cases hzI : z ∈ I.1
      · have := congrArg (z ∈ ·) hIJ
        simp only [Finset.mem_sdiff, hzI, true_and] at this
        exact not_iff_not.mp (iff_of_eq this)
      · have := congrArg (z ∈ ·) hJI
        simp only [Finset.mem_sdiff, hzI, not_false_eq_true, and_true] at this
        exact iff_of_eq this
    refine Sigma.ext hJ (heq_of_eq ?_)
    exact Prod.ext hw (Prod.ext hS1 hT1)
  · simp only [Big, S_S12, S_T12, Finset.mem_sigma, Finset.mem_product,
      Finset.mem_powersetCard, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union] at hy
    rcases hy with ⟨⟨⟨⟨hS1sub, hS1c⟩, ⟨hS2sub, hS2c⟩⟩, ⟨⟨hT1sub, hT1c⟩, ⟨hT2sub, hT2c⟩⟩⟩, hw⟩
    let S₁ := y.1.1.1; let S₂ := y.1.1.2; let T₁ := y.1.2.1; let T₂ := y.1.2.2; let w := y.2
    let Jset : Finset (Fin n) := (I.1 \ (S₁ ∪ S₂)) ∪ (T₁ ∪ T₂)
    have hdS : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]; intro z hz1 hz2; exact (Finset.mem_sdiff.mp (hS2sub hz2)).2 hz1
    have hdT : Disjoint T₁ T₂ := by
      rw [Finset.disjoint_left]; intro z hz1 hz2; exact (Finset.mem_sdiff.mp (hT2sub hz2)).2 hz1
    have hSsub : S₁ ∪ S₂ ⊆ I.1 :=
      Finset.union_subset hS1sub (fun z hz ↦ (Finset.mem_sdiff.mp (hS2sub hz)).1)
    have hTdisj : Disjoint (I.1 \ (S₁ ∪ S₂)) (T₁ ∪ T₂) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      rcases Finset.mem_union.mp hz2 with h1 | h2
      · exact (Finset.mem_sdiff.mp (hT1sub h1)).2 (Finset.mem_sdiff.mp hz1).1
      · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hT2sub h2)).1).2
          (Finset.mem_sdiff.mp hz1).1
    have hJcard : Jset.card = ℓ := by
      have hSc : (S₁ ∪ S₂).card = 2 * h := by
        rw [Finset.card_union_of_disjoint hdS, hS1c, hS2c]; omega
      have hTc : (T₁ ∪ T₂).card = 2 * h := by
        rw [Finset.card_union_of_disjoint hdT, hT1c, hT2c]; omega
      have hle : 2 * h ≤ ℓ := by rw [← hSc, ← I.2]; exact Finset.card_le_card hSsub
      rw [Finset.card_union_of_disjoint hTdisj, Finset.card_sdiff_of_subset hSsub, I.2, hSc, hTc]
      omega
    have hIJ_s : I.1 \ Jset = S₁ ∪ S₂ := by
      ext z; simp only [Jset, Finset.mem_sdiff, Finset.mem_union]
      constructor
      · intro ⟨hzI, hnot⟩
        by_contra hnotS; apply hnot; left; exact ⟨hzI, hnotS⟩
      · intro hzS; refine ⟨hSsub (Finset.mem_union.mpr hzS), ?_⟩
        rintro (⟨_, h⟩ | (h1 | h2))
        · exact h hzS
        · exact (Finset.mem_sdiff.mp (hT1sub h1)).2 (hSsub (Finset.mem_union.mpr hzS))
        · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hT2sub h2)).1).2
            (hSsub (Finset.mem_union.mpr hzS))
    have hJI_s : Jset \ I.1 = T₁ ∪ T₂ := by
      ext z; simp only [Jset, Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨⟨hzI, _⟩ | hzT, hnotI⟩
        · exact (hnotI hzI).elim
        · exact hzT
      · intro hzT; refine ⟨Or.inr hzT, fun hzI ↦ ?_⟩
        rcases hzT with h1 | h2
        · exact (Finset.mem_sdiff.mp (hT1sub h1)).2 hzI
        · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hT2sub h2)).1).2 hzI
    have hIJ_card : (I.1 ∆ Jset).card = 2 * r - 2 := by
      rw [card_symmDiff_eq_two_mul_card_sdiff (I.2.trans hJcard.symm), hIJ_s,
        Finset.card_union_of_disjoint hdS, hS1c, hS2c]; omega
    refine ⟨⟨⟨Jset, hJcard⟩, (w, S₁, T₁)⟩, Finset.mem_sigma.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hIJ_card⟩, ?_⟩, ?_⟩
    · simp only [mem_kikuchiOddStepSet, Finset.mem_union, Finset.mem_sdiff, hIJ_s, hJI_s, Jset]
      refine ⟨?_, ⟨Finset.subset_union_left, hS1c⟩, ⟨Finset.subset_union_left, hT1c⟩⟩
      rintro (hI | (⟨hI, _⟩ | (hT1 | hT2)))
      · exact hw (Or.inl (Or.inl hI))
      · exact hw (Or.inl (Or.inl hI))
      · exact hw (Or.inl (Or.inr hT1))
      · exact hw (Or.inr hT2)
    · refine Sigma.ext (Prod.ext (Sigma.ext rfl (heq_of_eq ?_)) (Sigma.ext rfl (heq_of_eq ?_)))
        (heq_of_eq rfl)
      · rw [hIJ_s]; exact Finset.union_sdiff_cancel_left hdS
      · rw [hJI_s]; exact Finset.union_sdiff_cancel_left hdT

/-- **Odd-`r` Planted Quadratic Form** (`main.tex:984-994`, with exact exponent `n^r ℓ^{r-1}`):
for odd `r ≥ 3`, `v ∈ {±1}^n`, and `ℓ ≤ n`,
`u_v ⬝ᵥ (M_ℓ(v^{\otimes r}) *ᵥ u_v) / (u_v ⬝ᵥ u_v) =
choose ℓ h * choose (ℓ - h) h * choose (n - ℓ) h * choose (n - ℓ - h) h * (n - ℓ - 2 * h)`. -/
theorem planted_kikuchiOdd_rayleigh {n r ℓ : ℕ} (hr : Odd r) (hr3 : 3 ≤ r) (hℓn : ℓ ≤ n)
    {v : Fin n → ℝ} (hv : ∀ i, v i = 1 ∨ v i = -1) :
    let D_odd := ℓ.choose (r / 2) * (ℓ - r / 2).choose (r / 2) *
      (n - ℓ).choose (r / 2) * (n - ℓ - r / 2).choose (r / 2) * (n - ℓ - 2 * (r / 2))
    plantedTestVec (ℓ := ℓ) v ⬝ᵥ (kikuchiMatrixOdd n r ℓ (plantedTensor v) *ᵥ plantedTestVec v) =
      (n.choose ℓ : ℝ) * (D_odd : ℝ) ∧
    (D_odd : ℝ) ≤ matrixSpectralNorm (kikuchiMatrixOdd n r ℓ (plantedTensor v)) := by
  intro D_odd
  have hsq : ∀ i : Fin n, v i * v i = 1 := fun i ↦ by rcases hv i with h | h <;> simp [h]
  have hterm_one : ∀ (I J : SubsetIdx n ℓ) (hIJ : (I.1 ∆ J.1).card = 2 * r - 2)
      (cfg : Fin n × Finset (Fin n) × Finset (Fin n)) (hcfg : cfg ∈ kikuchiOddStepSet (r := r) I J),
      plantedTestVec v I *
        (plantedTensor v ⟨kikuchiOddEdge₁ cfg, card_kikuchiOddEdge₁ hr hIJ hcfg⟩ *
          plantedTensor v ⟨kikuchiOddEdge₂ I J cfg, card_kikuchiOddEdge₂ hr hIJ hcfg⟩) *
        plantedTestVec v J = 1 := by
    intro I J hIJ cfg hcfg
    simp only [plantedTestVec, plantedTensor_apply]
    have hdisj : Disjoint (I.1 \ J.1) (J.1 \ I.1) := disjoint_sdiff_sdiff
    have hcfg' := hcfg
    simp only [mem_kikuchiOddStepSet, Finset.mem_union] at hcfg'
    have hw_not1 : cfg.1 ∉ cfg.2.1 ∪ cfg.2.2 := by
      intro hm; rcases Finset.mem_union.mp hm with h1 | h2
      · exact hcfg'.1 (Or.inl (Finset.mem_sdiff.mp (hcfg'.2.1.1 h1)).1)
      · exact hcfg'.1 (Or.inr (Finset.mem_sdiff.mp (hcfg'.2.2.1 h2)).1)
    have hw_not2 : cfg.1 ∉ ((I.1 \ J.1) \ cfg.2.1) ∪ ((J.1 \ I.1) \ cfg.2.2) := by
      intro hm; rcases Finset.mem_union.mp hm with h1 | h2
      · exact hcfg'.1 (Or.inl (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h1).1).1)
      · exact hcfg'.1 (Or.inr (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h2).1).1)
    have hd1 : Disjoint cfg.2.1 cfg.2.2 :=
      Disjoint.mono hcfg'.2.1.1 hcfg'.2.2.1 hdisj
    have hd2 : Disjoint ((I.1 \ J.1) \ cfg.2.1) ((J.1 \ I.1) \ cfg.2.2) :=
      Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset hdisj
    have he1 : (∏ i ∈ kikuchiOddEdge₁ cfg, v i) =
        v cfg.1 * ((∏ i ∈ cfg.2.1, v i) * (∏ i ∈ cfg.2.2, v i)) := by
      rw [kikuchiOddEdge₁_eq_insert, Finset.prod_insert hw_not1, Finset.prod_union hd1]
    have he2 : (∏ i ∈ kikuchiOddEdge₂ I J cfg, v i) =
        v cfg.1 * ((∏ i ∈ (I.1 \ J.1) \ cfg.2.1, v i) * (∏ i ∈ (J.1 \ I.1) \ cfg.2.2, v i)) := by
      rw [kikuchiOddEdge₂_eq_insert, Finset.prod_insert hw_not2, Finset.prod_union hd2]
    have hI_prod : (∏ i ∈ I.1, v i) =
        (∏ i ∈ cfg.2.1, v i) * (∏ i ∈ (I.1 \ J.1) \ cfg.2.1, v i) * (∏ i ∈ I.1 ∩ J.1, v i) := by
      rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hcfg'.2.1.1,
        ← Finset.prod_union (disjoint_sdiff_self_left.mono_right Finset.inter_subset_right),
        Finset.sdiff_union_inter]
    have hJ_prod : (∏ i ∈ J.1, v i) =
        (∏ i ∈ cfg.2.2, v i) * (∏ i ∈ (J.1 \ I.1) \ cfg.2.2, v i) * (∏ i ∈ I.1 ∩ J.1, v i) := by
      rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hcfg'.2.2.1,
        Finset.inter_comm I.1 J.1,
        ← Finset.prod_union (disjoint_sdiff_self_left.mono_right Finset.inter_subset_right),
        Finset.sdiff_union_inter]
    have hp : ∀ S : Finset (Fin n), (∏ i ∈ S, v i) * (∏ i ∈ S, v i) = 1 := fun S ↦ by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun i _ ↦ hsq i
    rw [he1, he2, hI_prod, hJ_prod]
    calc (∏ i ∈ cfg.2.1, v i) * (∏ i ∈ (I.1 \ J.1) \ cfg.2.1, v i) * (∏ i ∈ I.1 ∩ J.1, v i) *
          (v cfg.1 * ((∏ i ∈ cfg.2.1, v i) * (∏ i ∈ cfg.2.2, v i)) *
          (v cfg.1 * ((∏ i ∈ (I.1 \ J.1) \ cfg.2.1, v i) * (∏ i ∈ (J.1 \ I.1) \ cfg.2.2, v i)))) *
          ((∏ i ∈ cfg.2.2, v i) * (∏ i ∈ (J.1 \ I.1) \ cfg.2.2, v i) * (∏ i ∈ I.1 ∩ J.1, v i))
        = (v cfg.1 * v cfg.1) *
          ((∏ i ∈ cfg.2.1, v i) * (∏ i ∈ cfg.2.1, v i)) *
          ((∏ i ∈ (I.1 \ J.1) \ cfg.2.1, v i) * (∏ i ∈ (I.1 \ J.1) \ cfg.2.1, v i)) *
          ((∏ i ∈ cfg.2.2, v i) * (∏ i ∈ cfg.2.2, v i)) *
          ((∏ i ∈ (J.1 \ I.1) \ cfg.2.2, v i) * (∏ i ∈ (J.1 \ I.1) \ cfg.2.2, v i)) *
          ((∏ i ∈ I.1 ∩ J.1, v i) * (∏ i ∈ I.1 ∩ J.1, v i)) := by ring
      _ = 1 * 1 * 1 * 1 * 1 * 1 := by rw [hsq, hp, hp, hp, hp, hp]
      _ = 1 := by ring
  have hquad : plantedTestVec (ℓ := ℓ) v ⬝ᵥ
      (kikuchiMatrixOdd n r ℓ (plantedTensor v) *ᵥ plantedTestVec v) =
      (n.choose ℓ : ℝ) * (D_odd : ℝ) := by
    simp only [dotProduct, Matrix.mulVec, kikuchiMatrixOdd_apply]
    have hrow : ∀ I : SubsetIdx n ℓ,
        plantedTestVec v I * ∑ J : SubsetIdx n ℓ,
          (if h : Odd r ∧ (I.1 ∆ J.1).card = 2 * r - 2 then
            ∑ cfg ∈ (kikuchiOddStepSet (r := r) I J).attach,
              plantedTensor v ⟨kikuchiOddEdge₁ cfg.1, card_kikuchiOddEdge₁ h.1 h.2 cfg.2⟩ *
                plantedTensor v ⟨kikuchiOddEdge₂ I J cfg.1, card_kikuchiOddEdge₂ h.1 h.2 cfg.2⟩
           else 0) * plantedTestVec v J = (D_odd : ℝ) := by
      intro I
      rw [Finset.mul_sum]
      have hterm : ∀ J : SubsetIdx n ℓ,
          plantedTestVec v I *
            ((if h : Odd r ∧ (I.1 ∆ J.1).card = 2 * r - 2 then
              ∑ cfg ∈ (kikuchiOddStepSet (r := r) I J).attach,
                plantedTensor v ⟨kikuchiOddEdge₁ cfg.1, card_kikuchiOddEdge₁ h.1 h.2 cfg.2⟩ *
                  plantedTensor v ⟨kikuchiOddEdge₂ I J cfg.1, card_kikuchiOddEdge₂ h.1 h.2 cfg.2⟩
             else 0) * plantedTestVec v J) =
          if (I.1 ∆ J.1).card = 2 * r - 2 then ((kikuchiOddStepSet (r := r) I J).card : ℝ)
          else 0 := by
        intro J
        by_cases hIJ : (I.1 ∆ J.1).card = 2 * r - 2
        · rw [dite_eq_left ⟨hr, hIJ⟩, ite_eq_left hIJ, Finset.sum_mul, Finset.mul_sum]
          have h1 : ∀ cfg ∈ (kikuchiOddStepSet (r := r) I J).attach,
              plantedTestVec v I *
                (plantedTensor v ⟨kikuchiOddEdge₁ cfg.1, card_kikuchiOddEdge₁ hr hIJ cfg.2⟩ *
                  plantedTensor v ⟨kikuchiOddEdge₂ I J cfg.1, card_kikuchiOddEdge₂ hr hIJ cfg.2⟩ *
                  plantedTestVec v J) = 1 := fun cfg _ ↦ by
            have := hterm_one I J hIJ cfg.1 cfg.2; linarith
          rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_attach, nsmul_eq_mul, mul_one]
        · rw [dite_eq_right (fun hc ↦ hIJ hc.2), ite_eq_right hIJ]; ring
      simp_rw [hterm]
      rw [← Finset.sum_filter, ← Nat.cast_sum, sum_card_kikuchiOddStepSet hr hr3 I]
    simp_rw [hrow]
    rw [Finset.sum_const, Finset.card_univ, card_subsetIdx, nsmul_eq_mul]
  refine ⟨hquad, ?_⟩
  have hpos : (0 : ℝ) < plantedTestVec (ℓ := ℓ) v ⬝ᵥ plantedTestVec v := by
    rw [plantedTestVec_dot_self_bool hv]; exact_mod_cast Nat.choose_pos hℓn
  have hray := rayleigh_div_le_matrixSpectralNorm (kikuchiMatrixOdd n r ℓ (plantedTensor v)) hpos
  rw [hquad, plantedTestVec_dot_self_bool hv,
    mul_div_cancel_left₀ _ (by exact_mod_cast (Nat.choose_pos hℓn).ne')] at hray
  exact hray

end PlantedQuadraticForms

section TensorPCADetectionAndBandeira

/-- Elementary lower bound on the even-`r` Kikuchi degree `(n - ℓ).choose h * ℓ.choose h`
for `r ≤ ℓ` and `2 * ℓ ≤ n`. -/
theorem even_degree_lower_bound {n r ℓ : ℕ} (_hr : Even r) (hr4 : 4 ≤ r) (hℓr : r ≤ ℓ)
    (h2ℓn : 2 * ℓ ≤ n) :
    ((1 : ℝ) / ((4 * (r / 2 : ℕ) : ℝ) ^ (2 * (r / 2)))) *
        ((n : ℝ) * (ℓ : ℝ)) ^ (r / 2) ≤
      (((n - ℓ).choose (r / 2) * ℓ.choose (r / 2) : ℕ) : ℝ) := by
  let h := r / 2
  have hh : 2 ≤ h := by omega
  have hℓ_ch : ((ℓ : ℝ) / (2 * (h : ℝ))) ^ h ≤ (ℓ.choose h : ℝ) := by
    have h1 : ℓ ≤ 2 * h * (ℓ / h) := by
      have hm : 1 ≤ ℓ / h := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have hlt := Nat.lt_mul_div_succ ℓ (show 0 < h by omega)
      have h2 : h * (ℓ / h + 1) ≤ 2 * h * (ℓ / h) := by nlinarith
      omega
    have hdiv : (ℓ : ℝ) / (2 * (h : ℝ)) ≤ ((ℓ / h : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      exact_mod_cast (by linarith : ℓ ≤ (ℓ / h) * (2 * h))
    have hch : (ℓ / h) ^ h ≤ ℓ.choose h := by
      have h2 : (ℓ / h) ^ h ≤ ((ℓ / h) * h).choose h := by
        have hm : 1 ≤ ℓ / h := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        have hfac_pos : 0 < h.factorial := Nat.factorial_pos h
        refine Nat.le_of_mul_le_mul_right ?_ hfac_pos
        rw [mul_comm ((ℓ / h * h).choose h) h.factorial,
          ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
        have hp : (∏ j ∈ Finset.range h, ((ℓ / h) * (h - j))) ≤
            ∏ j ∈ Finset.range h, ((ℓ / h) * h - j) := by
          refine Finset.prod_le_prod fun j hj ↦ ?_
          have hkj : j ≤ (ℓ / h) * j := Nat.le_mul_of_pos_left j hm
          rw [Nat.mul_sub]; omega
        have hlhs : (∏ j ∈ Finset.range h, ((ℓ / h) * (h - j))) = (ℓ / h) ^ h * h.factorial := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
          congr 1; rw [← Nat.descFactorial_self h, Nat.descFactorial_eq_prod_range]
        rwa [← hlhs]
      exact h2.trans (Nat.choose_le_choose h (Nat.div_mul_le_self ℓ h))
    exact (pow_le_pow_left₀ (by positivity) hdiv h).trans (by exact_mod_cast hch)
  have hn_ch : ((n : ℝ) / (4 * (h : ℝ))) ^ h ≤ ((n - ℓ).choose h : ℝ) := by
    have h1 : n - ℓ ≥ n / 2 := by omega
    have h2 : n ≤ 4 * h * ((n - ℓ) / h) := by
      have hm : 1 ≤ (n - ℓ) / h := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have hlt := Nat.lt_mul_div_succ (n - ℓ) (show 0 < h by omega)
      have h3 : h * ((n - ℓ) / h + 1) ≤ 2 * h * ((n - ℓ) / h) := by nlinarith
      have h4 : n - ℓ ≤ 2 * h * ((n - ℓ) / h) := by omega
      have h5 : n ≤ 2 * (n - ℓ) := by omega
      nlinarith
    have hdiv : (n : ℝ) / (4 * (h : ℝ)) ≤ (((n - ℓ) / h : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      exact_mod_cast (by linarith : n ≤ ((n - ℓ) / h) * (4 * h))
    have hch : ((n - ℓ) / h) ^ h ≤ (n - ℓ).choose h := by
      have hm : 1 ≤ (n - ℓ) / h := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have h2' : ((n - ℓ) / h) ^ h ≤ (((n - ℓ) / h) * h).choose h := by
        have hfac_pos : 0 < h.factorial := Nat.factorial_pos h
        refine Nat.le_of_mul_le_mul_right ?_ hfac_pos
        rw [mul_comm (((n - ℓ) / h * h).choose h) h.factorial,
          ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
        have hp : (∏ j ∈ Finset.range h, (((n - ℓ) / h) * (h - j))) ≤
            ∏ j ∈ Finset.range h, (((n - ℓ) / h) * h - j) := by
          refine Finset.prod_le_prod fun j hj ↦ ?_
          have hkj : j ≤ ((n - ℓ) / h) * j := Nat.le_mul_of_pos_left j hm
          rw [Nat.mul_sub]; omega
        have hlhs : (∏ j ∈ Finset.range h, (((n - ℓ) / h) * (h - j))) =
            ((n - ℓ) / h) ^ h * h.factorial := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
          congr 1; rw [← Nat.descFactorial_self h, Nat.descFactorial_eq_prod_range]
        rwa [← hlhs]
      exact h2'.trans (Nat.choose_le_choose h (Nat.div_mul_le_self (n - ℓ) h))
    exact (pow_le_pow_left₀ (by positivity) hdiv h).trans (by exact_mod_cast hch)
  have hmul := mul_le_mul hn_ch hℓ_ch (by positivity) (by positivity)
  have hlhs : ((n : ℝ) / (4 * (h : ℝ))) ^ h * ((ℓ : ℝ) / (2 * (h : ℝ))) ^ h ≥
      ((1 : ℝ) / ((4 * (h : ℝ)) ^ (2 * h))) * ((n : ℝ) * (ℓ : ℝ)) ^ h := by
    have h1 : (2 * (h : ℝ)) ≤ (4 * (h : ℝ)) := by linarith [show (0 : ℝ) < (h : ℝ) by positivity]
    have h2 : ((ℓ : ℝ) / (4 * (h : ℝ))) ^ h ≤ ((ℓ : ℝ) / (2 * (h : ℝ))) ^ h :=
      pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_left (by positivity) (by positivity) h1) h
    have h3 : ((n : ℝ) / (4 * (h : ℝ))) ^ h * ((ℓ : ℝ) / (4 * (h : ℝ))) ^ h =
        ((1 : ℝ) / ((4 * (h : ℝ)) ^ (2 * h))) * ((n : ℝ) * (ℓ : ℝ)) ^ h := by
      rw [div_pow, div_pow, mul_pow, two_mul, pow_add]; ring
    nlinarith [show (0 : ℝ) ≤ ((n : ℝ) / (4 * (h : ℝ))) ^ h by positivity]
  push_cast; linarith

/-- **Bandeira's Conjecture (`Conjecture 1.1`, `main.tex:179-184`) holds unconditionally**
for every even `r ≥ 4` (as an immediate corollary of `thm_main_even`). -/
theorem bandeira_conjecture_proved {r : ℕ} (hr : Even r) (hr2 : 2 < r) :
    BandeiraConjecture r := by
  have hr4 : 4 ≤ r := by rcases hr with ⟨k, rfl⟩; omega
  have hh_pos : 0 < r / 2 := by omega
  obtain ⟨δ, C, hδ, hC, hmain⟩ := thm_main_even hr hr2
  let B : ℕ → ℕ → ℝ := fun n ℓ ↦
    C * (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ (r / 2) * Real.sqrt (ℓ : ℝ)
  refine ⟨δ, hδ, B, ?_, ?_⟩
  · -- For every fixed `ℓ ≥ r / 2`, `P[‖M_ℓ(G)‖_{sp} > B n ℓ] → 0` as `n → ∞`.
    intro ℓ hℓ
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := hmain (ε / 2) (by linarith)
    obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, ∀ n ≥ N₁, (ℓ : ℝ) ≤ (n : ℝ) ^ δ := by
      refine ⟨max 1 (Nat.ceil (((ℓ : ℝ) + 1) ^ (1 / δ)) + 1), fun n hn ↦ ?_⟩
      have h1 : ((ℓ : ℝ) + 1) ^ (1 / δ) ≤ (n : ℝ) := by
        have ha : ((ℓ : ℝ) + 1) ^ (1 / δ) ≤ (Nat.ceil (((ℓ : ℝ) + 1) ^ (1 / δ)) : ℝ) :=
          Nat.le_ceil _
        have hb : (Nat.ceil (((ℓ : ℝ) + 1) ^ (1 / δ)) : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast le_trans (Nat.le_succ _) (le_trans (le_max_right 1 _) hn)
        linarith
      calc (ℓ : ℝ) ≤ (ℓ : ℝ) + 1 := by linarith
        _ = (((ℓ : ℝ) + 1) ^ (1 / δ)) ^ δ := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ.ne', Real.rpow_one]
        _ ≤ (n : ℝ) ^ δ := Real.rpow_le_rpow (by positivity) h1 hδ.le
    refine ⟨max N₀ N₁, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    exact lt_of_le_of_lt (hN₀ n (le_trans (le_max_left _ _) hn) ℓ
      (hN₁ n (le_trans (le_max_right _ _) hn))) (by linarith)
  · -- Show `lim_{ℓ → ∞} limsup_{n → ∞} n^{r/4} * λ_{r,ℓ}(n, B n ℓ) = 0`.
    have hratio_le : ∀ ℓ ≥ r, ∀ n ≥ 2 * ℓ,
        (n : ℝ) ^ ((r : ℝ) / 4) * kikuchiDetectionThreshold n r ℓ (B n ℓ) ≤
          2 * C * ((4 * (r / 2 : ℕ) : ℝ) ^ (2 * (r / 2))) *
            (ℓ : ℝ) ^ (1 / 2 - (r : ℝ) / 4) := by
      intro ℓ hℓr n hn2ℓ
      have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (show 0 < ℓ by omega)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hdeg := even_degree_lower_bound hr hr4 hℓr hn2ℓ
      have hdeg_pos : (0 : ℝ) < (((n - ℓ).choose (r / 2) * ℓ.choose (r / 2) : ℕ) : ℝ) :=
        lt_of_lt_of_le (by positivity) hdeg
      rw [kikuchiDetectionThreshold_eq]; dsimp only [B]
      have hhr : ((r / 2 : ℕ) : ℝ) = (r : ℝ) / 2 := by
        rcases hr with ⟨k, rfl⟩; rw [show (k + k) / 2 = k by omega]; push_cast; ring
      have hnum : (n : ℝ) ^ ((r : ℝ) / 4) *
          (2 * (C * (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ (r / 2) * Real.sqrt (ℓ : ℝ))) =
          2 * C * ((n : ℝ) * (ℓ : ℝ)) ^ (r / 2) * (ℓ : ℝ) ^ (1 / 2 - (r : ℝ) / 4) := by
        have h1 : (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ (r / 2) =
            (n : ℝ) ^ ((r : ℝ) / 4) * (ℓ : ℝ) ^ ((r : ℝ) / 4) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), hhr,
            Real.mul_rpow hn_pos.le hℓ_pos.le]
          congr 1 <;> [congr 1; congr 1] <;> ring
        have h2 : ((n : ℝ) * (ℓ : ℝ)) ^ (r / 2) =
          (n : ℝ) ^ ((r : ℝ) / 2) * (ℓ : ℝ) ^ ((r : ℝ) / 2) := by
          rw [← Real.rpow_natCast, hhr, Real.mul_rpow hn_pos.le hℓ_pos.le]
        rw [h1, h2, Real.sqrt_eq_rpow]
        have hn_comb : (n : ℝ) ^ ((r : ℝ) / 4) * (n : ℝ) ^ ((r : ℝ) / 4) =
            (n : ℝ) ^ ((r : ℝ) / 2) := by rw [← Real.rpow_add hn_pos]; congr 1; ring
        have hℓ_comb : (ℓ : ℝ) ^ ((r : ℝ) / 4) * (ℓ : ℝ) ^ (1 / 2 : ℝ) =
            (ℓ : ℝ) ^ ((r : ℝ) / 2) * (ℓ : ℝ) ^ (1 / 2 - (r : ℝ) / 4) := by
          rw [← Real.rpow_add hℓ_pos, ← Real.rpow_add hℓ_pos]; congr 1; ring
        calc (n : ℝ) ^ ((r : ℝ) / 4) *
              (2 * (C * ((n : ℝ) ^ ((r : ℝ) / 4) * (ℓ : ℝ) ^ ((r : ℝ) / 4)) *
                (ℓ : ℝ) ^ (1 / 2 : ℝ)))
            = 2 * C * ((n : ℝ) ^ ((r : ℝ) / 4) * (n : ℝ) ^ ((r : ℝ) / 4)) *
                ((ℓ : ℝ) ^ ((r : ℝ) / 4) * (ℓ : ℝ) ^ (1 / 2 : ℝ)) := by ring
          _ = 2 * C * (n : ℝ) ^ ((r : ℝ) / 2) *
                ((ℓ : ℝ) ^ ((r : ℝ) / 2) * (ℓ : ℝ) ^ (1 / 2 - (r : ℝ) / 4)) := by
                rw [hn_comb, hℓ_comb]
          _ = _ := by ring
      rw [mul_div_assoc', hnum]
      rw [div_le_iff₀ hdeg_pos]
      have hmul_pos : 0 ≤ 2 * C * (ℓ : ℝ) ^ (1 / 2 - (r : ℝ) / 4) := by positivity
      have hdeg' : ((n : ℝ) * (ℓ : ℝ)) ^ (r / 2) ≤
          ((4 * (r / 2 : ℕ) : ℝ) ^ (2 * (r / 2))) *
            (((n - ℓ).choose (r / 2) * ℓ.choose (r / 2) : ℕ) : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left hdeg
          (show (0 : ℝ) ≤ (4 * (r / 2 : ℕ) : ℝ) ^ (2 * (r / 2)) by positivity)
        have hcan : (4 * (r / 2 : ℕ) : ℝ) ^ (2 * (r / 2)) *
            (1 / (4 * (r / 2 : ℕ) : ℝ) ^ (2 * (r / 2))) = 1 :=
          mul_one_div_cancel (by positivity)
        rw [← mul_assoc, hcan, one_mul] at h1
        exact h1
      nlinarith [mul_le_mul_of_nonneg_left hdeg' hmul_pos]
    -- Since `r ≥ 4`, `1 / 2 - r / 4 ≤ -1 / 2 < 0`, so `ℓ^{1/2 - r/4} → 0` as `ℓ → ∞`!
    have hnonneg : ∀ (ℓ n : ℕ),
        0 ≤ (n : ℝ) ^ ((r : ℝ) / 4) * kikuchiDetectionThreshold n r ℓ (B n ℓ) :=
      fun ℓ n ↦ by rw [kikuchiDetectionThreshold_eq]; dsimp only [B]; positivity
    have hlimsup_le : ∀ ℓ ≥ r,
        Filter.limsup
          (fun n : ℕ ↦ (n : ℝ) ^ ((r : ℝ) / 4) * kikuchiDetectionThreshold n r ℓ (B n ℓ))
          Filter.atTop ≤
        2 * C * ((4 * (r / 2 : ℕ) : ℝ) ^ (2 * (r / 2))) * (ℓ : ℝ) ^ (1 / 2 - (r : ℝ) / 4) := by
      intro ℓ hℓr
      refine Filter.limsup_le_of_le (by
        refine ⟨0, fun b hb ↦ ?_⟩
        rcases Filter.eventually_atTop.mp (Filter.eventually_map.mp hb) with ⟨N, hN⟩
        exact (hnonneg ℓ N).trans (hN N le_rfl)) ?_
      rw [Filter.eventually_atTop]
      exact ⟨2 * ℓ, fun n hn ↦ hratio_le ℓ hℓr n hn⟩
    have hlimsup_nn : ∀ ℓ ≥ r,
        0 ≤ Filter.limsup
          (fun n : ℕ ↦ (n : ℝ) ^ ((r : ℝ) / 4) * kikuchiDetectionThreshold n r ℓ (B n ℓ))
          Filter.atTop := by
      intro ℓ hℓr
      refine Filter.le_limsup_of_le ?_ (fun b hb ↦ ?_)
      · refine ⟨2 * C * ((4 * (r / 2 : ℕ) : ℝ) ^ (2 * (r / 2))) *
          (ℓ : ℝ) ^ (1 / 2 - (r : ℝ) / 4), ?_⟩
        rw [Filter.eventually_map, Filter.eventually_atTop]
        exact ⟨2 * ℓ, fun n hn ↦ hratio_le ℓ hℓr n hn⟩
      · rcases Filter.eventually_atTop.mp hb with ⟨N, hN⟩
        exact (hnonneg ℓ N).trans (hN N le_rfl)
    have htend_rhs : Filter.Tendsto
        (fun ℓ : ℕ ↦ 2 * C * ((4 * (r / 2 : ℕ) : ℝ) ^ (2 * (r / 2))) *
          (ℓ : ℝ) ^ (1 / 2 - (r : ℝ) / 4))
        Filter.atTop (nhds 0) := by
      have hexp : 1 / 2 - (r : ℝ) / 4 < 0 := by
        have hr4' : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr4
        linarith
      have h1 : Filter.Tendsto (fun ℓ : ℕ ↦ (ℓ : ℝ) ^ (1 / 2 -
        (r : ℝ) / 4)) Filter.atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop (by linarith : 0 < -(1 / 2 - (r : ℝ) / 4))).comp
          tendsto_natCast_atTop_atTop |>.congr
          (fun ℓ ↦ by dsimp only [Function.comp_apply]; congr 1; ring)
      simpa using h1.const_mul (2 * C * ((4 * (r / 2 : ℕ) : ℝ) ^ (2 * (r / 2))))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs
      (Filter.eventually_atTop.mpr ⟨r, hlimsup_nn⟩)
      (Filter.eventually_atTop.mpr ⟨r, hlimsup_le⟩)

/-- **Theorem 1.5 (`thm:tensor-pca-application`, `main.tex:385-396`) — Smooth Trade-Off for
Even-`r` Tensor PCA Detection**:
for every even `r ≥ 4`, there exist `δ > 0` (`δ = 1 / 4`) and `C_r > 0` such that for any
`ε > 0`, for sufficiently large `n` and every `r ≤ ℓ ≤ n^δ` and
`λ ≥ C_r · n^{-r/4} · ℓ^{1/2 - r/4}`, the explicit spectral-norm detector
`f(T) := decide (B(n, ℓ) < ‖M_ℓ(T)‖_{sp})` satisfies:
* Null soundness: `P_G[f(G) = true] ≤ ε`,
* Planted completeness: `∀ v ∈ {±1}^n, P_G[f(G + λ v^{\otimes r}) = false] ≤ ε`. -/
theorem thm_tensor_pca_application_even {r : ℕ} (hr : Even r) (hr2 : 2 < r) :
    ∃ (δ C_det : ℝ), 0 < δ ∧ 0 < C_det ∧
      ∀ (ε : ℝ), 0 < ε →
        ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ ℓ : ℕ, r ≤ ℓ → (ℓ : ℝ) ≤ (n : ℝ) ^ δ →
          ∃ (B : ℝ), 0 < B ∧
            (gaussianTensorMeasure n r).real
              {G | B < matrixSpectralNorm (kikuchiMatrixEven n r ℓ G)} ≤ ε ∧
            ∀ (lam : ℝ),
              C_det * (n : ℝ) ^ (-(r : ℝ) / 4) * (ℓ : ℝ) ^ (1 / 2 - (r : ℝ) / 4) ≤ lam →
              ∀ (v : Fin n → ℝ), (∀ i, v i = 1 ∨ v i = -1) →
                (gaussianTensorMeasure n r).real
                  {G | matrixSpectralNorm (kikuchiMatrixEven n r ℓ (spikedTensor lam v G)) ≤ B} ≤
                  ε := by
  have hr4 : 4 ≤ r := by rcases hr with ⟨k, rfl⟩; omega
  have hh_pos : 0 < r / 2 := by omega
  obtain ⟨δ, C, hδ, hC, hmain⟩ := thm_main_even hr hr2
  let C_det : ℝ := 4 * C * ((4 * (r / 2 : ℕ) : ℝ) ^ (2 * (r / 2)))
  refine ⟨min δ (1 / 4), C_det, lt_min hδ (by norm_num), by dsimp only [C_det]; positivity, ?_⟩
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hmain ε hε
  let N₀ := max N₁ 4
  refine ⟨N₀, fun n hn ℓ hℓr hℓ_le ↦ ?_⟩
  have hn4 : 4 ≤ n := le_trans (le_max_right _ _) hn
  have hn1 : 1 ≤ n := by omega
  have hℓ_δ : (ℓ : ℝ) ≤ (n : ℝ) ^ δ :=
    hℓ_le.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (min_le_left _ _))
  have h2ℓn : 2 * ℓ ≤ n := by
    have hℓ_14 : (ℓ : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
      hℓ_le.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (min_le_right _ _))
    have h2_le : (2 : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by
      calc (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := by
            rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        _ ≤ (4 : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ ≤ (n : ℝ) ^ (3 / 4 : ℝ) :=
            Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hn4) (by norm_num)
    have hmul := mul_le_mul h2_le hℓ_14 (by positivity) (by positivity)
    rw [← Real.rpow_add (by exact_mod_cast hn1)] at hmul
    norm_num at hmul
    exact_mod_cast hmul
  let B : ℝ := C * (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ (r / 2) * Real.sqrt (ℓ : ℝ)
  have hB_pos : 0 < B := by
    have : 0 < ℓ := by omega
    have : 0 < n := by omega
    dsimp only [B]; positivity
  refine ⟨B, hB_pos, hN₁ n (le_trans (le_max_left _ _) hn) ℓ hℓ_δ, ?_⟩
  intro lam hlam v hv
  -- By reverse triangle inequality, `‖M_ℓ(G + λ v^{\otimes r})‖_{sp} ≤ B` implies `‖M_ℓ(G)‖_{sp} >
  -- B`!
  have hplanted_ge : 2 * B < lam * matrixSpectralNorm (kikuchiMatrixEven n r ℓ (plantedTensor v))
    := by
    have hdeg := even_degree_lower_bound hr hr4 hℓr h2ℓn
    have hpl := (planted_kikuchiEven_rayleigh hr (show ℓ ≤ n by omega) hv).2
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (show 0 < ℓ by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hhr : ((r / 2 : ℕ) : ℝ) = (r : ℝ) / 2 := by
      rcases hr with ⟨k, rfl⟩; rw [show (k + k) / 2 = k by omega]; push_cast; ring
    have hprod : C_det * (n : ℝ) ^ (-(r : ℝ) / 4) * (ℓ : ℝ) ^ (1 / 2 - (r : ℝ) / 4) *
        (((1 : ℝ) / ((4 * (r / 2 : ℕ) : ℝ) ^ (2 * (r / 2)))) * ((n : ℝ) * (ℓ : ℝ)) ^ (r / 2)) =
        4 * B := by
      dsimp only [C_det, B]
      have h1 : (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ (r / 2) =
          (n : ℝ) ^ ((r : ℝ) / 4) * (ℓ : ℝ) ^ ((r : ℝ) / 4) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), hhr,
          Real.mul_rpow hn_pos.le hℓ_pos.le]
        congr 1 <;> [congr 1; congr 1] <;> ring
      have h2 : ((n : ℝ) * (ℓ : ℝ)) ^ (r / 2) =
        (n : ℝ) ^ ((r : ℝ) / 2) * (ℓ : ℝ) ^ ((r : ℝ) / 2) := by
        rw [← Real.rpow_natCast, hhr, Real.mul_rpow hn_pos.le hℓ_pos.le]
      rw [h1, h2, Real.sqrt_eq_rpow]
      have hcan : ((4 * (r / 2 : ℕ) : ℝ) ^ (2 * (r / 2))) *
          (1 / ((4 * (r / 2 : ℕ) : ℝ) ^ (2 * (r / 2)))) = 1 :=
        mul_one_div_cancel (by positivity)
      have hn_comb : (n : ℝ) ^ (-(r : ℝ) / 4) * (n : ℝ) ^ ((r : ℝ) / 2) =
        (n : ℝ) ^ ((r : ℝ) / 4) := by
        rw [← Real.rpow_add hn_pos]; congr 1; ring
      have hℓ_comb : (ℓ : ℝ) ^ (1 / 2 - (r : ℝ) / 4) * (ℓ : ℝ) ^ ((r : ℝ) / 2) =
          (ℓ : ℝ) ^ ((r : ℝ) / 4) * (ℓ : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hℓ_pos, ← Real.rpow_add hℓ_pos]; congr 1; ring
      calc 4 * C * (4 * (r / 2 : ℕ) : ℝ) ^ (2 * (r / 2)) * (n : ℝ) ^ (-(r : ℝ) / 4) *
            (ℓ : ℝ) ^ (1 / 2 - (r : ℝ) / 4) *
            (1 / (4 * (r / 2 : ℕ) : ℝ) ^ (2 * (r / 2)) *
              ((n : ℝ) ^ ((r : ℝ) / 2) * (ℓ : ℝ) ^ ((r : ℝ) / 2)))
          = 4 * C * ((4 * (r / 2 : ℕ) : ℝ) ^ (2 * (r / 2)) *
              (1 / (4 * (r / 2 : ℕ) : ℝ) ^ (2 * (r / 2)))) *
            ((n : ℝ) ^ (-(r : ℝ) / 4) * (n : ℝ) ^ ((r : ℝ) / 2)) *
            ((ℓ : ℝ) ^ (1 / 2 - (r : ℝ) / 4) * (ℓ : ℝ) ^ ((r : ℝ) / 2)) := by ring
        _ = 4 * C * 1 * (n : ℝ) ^ ((r : ℝ) / 4) *
            ((ℓ : ℝ) ^ ((r : ℝ) / 4) * (ℓ : ℝ) ^ (1 / 2 : ℝ)) := by rw [hcan, hn_comb, hℓ_comb]
        _ = _ := by ring
    have hlam_pos : 0 < lam := lt_of_lt_of_le (by dsimp only [C_det]; positivity) hlam
    have hmul := mul_le_mul hlam (hdeg.trans hpl) (by positivity) (by positivity)
    rw [hprod] at hmul
    linarith
  have hsub : {G : SymTensor n r |
      matrixSpectralNorm (kikuchiMatrixEven n r ℓ (spikedTensor lam v G)) ≤ B} ⊆
      {G : SymTensor n r | B < matrixSpectralNorm (kikuchiMatrixEven n r ℓ G)} := by
    intro G hG
    simp only [Set.mem_ofPred_eq] at hG ⊢
    rw [kikuchiMatrixEven_spiked] at hG
    have hlam_nn : 0 ≤ lam := by
      have : 0 < C_det * (n : ℝ) ^ (-(r : ℝ) / 4) * (ℓ : ℝ) ^ (1 / 2 - (r : ℝ) / 4) := by
        have : 0 < ℓ := by omega
        have : 0 < n := by omega
        positivity
      linarith
    have hrev := matrixSpectralNorm_sub_ge (lam • kikuchiMatrixEven n r ℓ (plantedTensor v))
      (kikuchiMatrixEven n r ℓ G)
    rw [add_comm, matrixSpectralNorm_smul, abs_of_nonneg hlam_nn] at hrev
    linarith
  exact (measureReal_mono hsub).trans (hN₁ n (le_trans (le_max_left _ _) hn) ℓ hℓ_δ)

/-- Elementary lower bound on the odd-`r` Kikuchi planted degree
`D_odd = ℓ.choose h * (ℓ - h).choose h * (n - ℓ).choose h * (n - ℓ - h).choose h * (n - ℓ - 2h)`
for odd `r = 2 * h + 1 ≥ 3`, `2 * r ≤ ℓ`, and `2 * ℓ ≤ n`. -/
theorem odd_degree_lower_bound {n r ℓ : ℕ} (hr : Odd r) (hr3 : 3 ≤ r) (hℓr : 2 * r ≤ ℓ)
    (h2ℓn : 2 * ℓ ≤ n) :
    let h := r / 2
    ((1 : ℝ) / (4 * ((8 * (h : ℝ)) ^ (4 * h)))) * (n : ℝ) ^ r * (ℓ : ℝ) ^ (r - 1) ≤
      ((ℓ.choose h * (ℓ - h).choose h * (n - ℓ).choose h * (n - ℓ - h).choose h *
        (n - ℓ - 2 * h) : ℕ) : ℝ) := by
  intro h
  have hh : 1 ≤ h := by omega
  have hr_eq : 2 * h + 1 = r := by rcases hr with ⟨k, rfl⟩; omega
  have hchoose_lb : ∀ {m : ℕ}, h ≤ m → ((m : ℝ) / (2 * (h : ℝ))) ^ h ≤ (m.choose h : ℝ) := by
    intro m hm
    have hm1 : 1 ≤ m / h := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have h1 : m ≤ 2 * h * (m / h) := by
      have hlt := Nat.lt_mul_div_succ m (show 0 < h by omega)
      have h2 : h * (m / h + 1) ≤ 2 * h * (m / h) := by nlinarith
      omega
    have hdiv : (m : ℝ) / (2 * (h : ℝ)) ≤ ((m / h : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      exact_mod_cast (by linarith : m ≤ (m / h) * (2 * h))
    have hch : (m / h) ^ h ≤ m.choose h := by
      have h2 : (m / h) ^ h ≤ ((m / h) * h).choose h := by
        have hfac_pos : 0 < h.factorial := Nat.factorial_pos h
        refine Nat.le_of_mul_le_mul_right ?_ hfac_pos
        rw [mul_comm ((m / h * h).choose h) h.factorial,
          ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
        have hp : (∏ j ∈ Finset.range h, ((m / h) * (h - j))) ≤
            ∏ j ∈ Finset.range h, ((m / h) * h - j) := by
          refine Finset.prod_le_prod fun j hj ↦ ?_
          have hkj : j ≤ (m / h) * j := Nat.le_mul_of_pos_left j hm1
          rw [Nat.mul_sub]; omega
        have hlhs : (∏ j ∈ Finset.range h, ((m / h) * (h - j))) = (m / h) ^ h * h.factorial := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
          congr 1; rw [← Nat.descFactorial_self h, Nat.descFactorial_eq_prod_range]
        rwa [← hlhs]
      exact h2.trans (Nat.choose_le_choose h (Nat.div_mul_le_self m h))
    exact (pow_le_pow_left₀ (by positivity) hdiv h).trans (by exact_mod_cast hch)
  have h1 : ((ℓ : ℝ) / (2 * (h : ℝ))) ^ h ≤ (ℓ.choose h : ℝ) := hchoose_lb (by omega)
  have h2 : ((ℓ : ℝ) / (4 * (h : ℝ))) ^ h ≤ ((ℓ - h).choose h : ℝ) := by
    have hle : (ℓ : ℝ) / (4 * (h : ℝ)) ≤ ((ℓ - h : ℕ) : ℝ) / (2 * (h : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : ℓ ≤ 2 * (ℓ - h) := by omega
      have hR : (ℓ : ℝ) ≤ 2 * ((ℓ - h : ℕ) : ℝ) := by exact_mod_cast this
      nlinarith [show (0 : ℝ) < (h : ℝ) by positivity]
    exact (pow_le_pow_left₀ (by positivity) hle h).trans (hchoose_lb (by omega))
  have h3 : ((n : ℝ) / (4 * (h : ℝ))) ^ h ≤ ((n - ℓ).choose h : ℝ) := by
    have hle : (n : ℝ) / (4 * (h : ℝ)) ≤ ((n - ℓ : ℕ) : ℝ) / (2 * (h : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : n ≤ 2 * (n - ℓ) := by omega
      have hR : (n : ℝ) ≤ 2 * ((n - ℓ : ℕ) : ℝ) := by exact_mod_cast this
      nlinarith [show (0 : ℝ) < (h : ℝ) by positivity]
    exact (pow_le_pow_left₀ (by positivity) hle h).trans (hchoose_lb (by omega))
  have h4 : ((n : ℝ) / (8 * (h : ℝ))) ^ h ≤ ((n - ℓ - h).choose h : ℝ) := by
    have hle : (n : ℝ) / (8 * (h : ℝ)) ≤ ((n - ℓ - h : ℕ) : ℝ) / (2 * (h : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : n ≤ 4 * (n - ℓ - h) := by omega
      have hR : (n : ℝ) ≤ 4 * ((n - ℓ - h : ℕ) : ℝ) := by exact_mod_cast this
      nlinarith [show (0 : ℝ) < (h : ℝ) by positivity]
    exact (pow_le_pow_left₀ (by positivity) hle h).trans (hchoose_lb (by omega))
  have h5 : (n : ℝ) / 4 ≤ ((n - ℓ - 2 * h : ℕ) : ℝ) := by
    have : n ≤ 4 * (n - ℓ - 2 * h) := by omega
    have hR : (n : ℝ) ≤ 4 * ((n - ℓ - 2 * h : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have h1' : ((ℓ : ℝ) / (8 * (h : ℝ))) ^ h ≤ (ℓ.choose h : ℝ) :=
    (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by linarith [show (0 : ℝ) < (h : ℝ) by positivity])) h).trans h1
  have h2' : ((ℓ : ℝ) / (8 * (h : ℝ))) ^ h ≤ ((ℓ - h).choose h : ℝ) :=
    (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by linarith [show (0 : ℝ) < (h : ℝ) by positivity])) h).trans h2
  have h3' : ((n : ℝ) / (8 * (h : ℝ))) ^ h ≤ ((n - ℓ).choose h : ℝ) :=
    (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by linarith [show (0 : ℝ) < (h : ℝ) by positivity])) h).trans h3
  have hm12 := mul_le_mul h1' h2' (by positivity) (by positivity)
  have hm34 := mul_le_mul h3' h4 (by positivity) (by positivity)
  have hm1234 := mul_le_mul hm12 hm34 (by positivity) (by positivity)
  have hm_all := mul_le_mul hm1234 h5 (by positivity) (by positivity)
  have hlhs_eq :
      ((ℓ : ℝ) / (8 * (h : ℝ))) ^ h * ((ℓ : ℝ) / (8 * (h : ℝ))) ^ h *
        (((n : ℝ) / (8 * (h : ℝ))) ^ h * ((n : ℝ) / (8 * (h : ℝ))) ^ h) * ((n : ℝ) / 4) =
      ((1 : ℝ) / (4 * ((8 * (h : ℝ)) ^ (4 * h)))) * (n : ℝ) ^ r * (ℓ : ℝ) ^ (r - 1) := by
    have hr1 : r - 1 = 2 * h := by omega
    rw [hr1, ← hr_eq, pow_succ, show 4 * h = h + h + h + h by ring, pow_add, pow_add, pow_add,
      show 2 * h = h + h by ring, pow_add, div_pow, div_pow]
    field_simp [show (8 * (h : ℝ)) ≠ 0 by positivity]
    rw [pow_add]
    ring
  rw [hlhs_eq] at hm_all
  push_cast
  simpa [mul_assoc] using hm_all

/-- **Theorem 1.5 (`thm:tensor-pca-application`, `main.tex:385-396`) — Smooth Trade-Off for
Odd-`r` Tensor PCA Detection**:
for every odd `r ≥ 3`, there exist `δ > 0` (`δ = 1 / 6`) and `C_r > 0` such that for any
`ε > 0`, for sufficiently large `n` and every `2 * r ≤ ℓ ≤ n^δ` and
`λ ≥ C_r · n^{-r/4} · ℓ^{1/2 - r/4}`, the explicit spectral-norm detector
`f(T) := decide (B(n, ℓ) < ‖M_ℓ(T)‖_{sp})` satisfies:
* Null soundness: `P_G[f(G) = true] ≤ ε`,
* Planted completeness: `∀ v ∈ {±1}^n, P_G[f(G + λ v^{\otimes r}) = false] ≤ ε`. -/
theorem thm_tensor_pca_application_odd {r : ℕ} (hr : Odd r) (hr3 : 3 ≤ r) :
    ∃ (δ C_det : ℝ), 0 < δ ∧ 0 < C_det ∧
      ∀ (ε : ℝ), 0 < ε →
        ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ ℓ : ℕ, 2 * r ≤ ℓ → (ℓ : ℝ) ≤ (n : ℝ) ^ δ →
          ∃ (B : ℝ), 0 < B ∧
            (gaussianTensorMeasure n r).real
              {G | B < matrixSpectralNorm (kikuchiMatrixOdd n r ℓ G)} ≤ ε ∧
            ∀ (lam : ℝ),
              C_det * (n : ℝ) ^ (-(r : ℝ) / 4) * (ℓ : ℝ) ^ (1 / 2 - (r : ℝ) / 4) ≤ lam →
              ∀ (v : Fin n → ℝ), (∀ i, v i = 1 ∨ v i = -1) →
                (gaussianTensorMeasure n r).real
                  {G | matrixSpectralNorm (kikuchiMatrixOdd n r ℓ (spikedTensor lam v G)) ≤ B} ≤
                  ε := by
  let h := r / 2
  have hh : 1 ≤ h := by omega
  have hr_eq : 2 * h + 1 = r := by rcases hr with ⟨k, rfl⟩; omega
  obtain ⟨δ₁, C₁, hδ₁, hC₁, hmain⟩ := thm_main_odd hr hr3
  let c_odd : ℝ := (1 : ℝ) / (4 * ((8 * (h : ℝ)) ^ (4 * h)))
  have hc_pos : 0 < c_odd := by positivity
  let C_det : ℝ := max (1 / c_odd) (Real.sqrt (8 * C₁ / c_odd) + 1)
  have hC_det_pos : 0 < C_det := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let δ : ℝ := min δ₁ (1 / 6)
  refine ⟨δ, C_det, lt_min hδ₁ (by norm_num), hC_det_pos, ?_⟩
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hmain (ε / 2) (by linarith)
  obtain ⟨N₂, hN₂⟩ := odd_cross_term_spectral_bound hr hr3 1 (by norm_num) (1 / 4) (by norm_num)
    (ε / 2) (by linarith)
  let N₀ : ℕ := max (max N₁ N₂) 4
  refine ⟨N₀, fun n hn ℓ hℓr hℓ_le ↦ ?_⟩
  have hn4 : 4 ≤ n := le_trans (le_max_right _ _) hn
  have hn1 : 1 ≤ n := by omega
  have hnN₁ : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnN₂ : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hℓ1 : 1 ≤ ℓ := by omega
  have hℓ_δ₁ : (ℓ : ℝ) ≤ (n : ℝ) ^ δ₁ :=
    hℓ_le.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (min_le_left _ _))
  have hℓ_16 : (ℓ : ℝ) ≤ (n : ℝ) ^ (1 / 6 : ℝ) :=
    hℓ_le.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (min_le_right _ _))
  have h2ℓn : 2 * ℓ ≤ n := by
    have h2_le : (2 : ℝ) ≤ (n : ℝ) ^ (5 / 6 : ℝ) := by
      calc (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := by
            rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        _ ≤ (4 : ℝ) ^ (5 / 6 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ ≤ (n : ℝ) ^ (5 / 6 : ℝ) :=
            Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hn4) (by norm_num)
    have hmul := mul_le_mul h2_le hℓ_16 (by positivity) (by positivity)
    rw [← Real.rpow_add (by exact_mod_cast hn1)] at hmul
    norm_num at hmul
    exact_mod_cast hmul
  let B : ℝ := C₁ * (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ r
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ1
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  refine ⟨B, hB_pos, (hN₁ n hnN₁ ℓ hℓ_δ₁).trans (by linarith), ?_⟩
  intro lam hlam v hv
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by positivity) hlam
  have hD_odd := odd_degree_lower_bound hr hr3 hℓr h2ℓn
  have hpl := (planted_kikuchiOdd_rayleigh hr hr3 (show ℓ ≤ n by omega) hv).2
  have hdeg_ge : c_odd * (n : ℝ) ^ r * (ℓ : ℝ) ^ (r - 1) ≤
      matrixSpectralNorm (kikuchiMatrixOdd n r ℓ (plantedTensor v)) := hD_odd.trans hpl
  -- Algebraic identities for the odd-`r` scaling at `λ ≥ C_det * n^{-r/4} * ℓ^{1/2 - r/4}`:
  have hscale_sq :
      (C_det * (n : ℝ) ^ (-(r : ℝ) / 4) * (ℓ : ℝ) ^ (1 / 2 - (r : ℝ) / 4)) ^ 2 *
        (c_odd * (n : ℝ) ^ r * (ℓ : ℝ) ^ (r - 1)) =
      C_det ^ 2 * c_odd * (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ r := by
    have h1 : (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ r =
        (n : ℝ) ^ ((r : ℝ) / 2) * (ℓ : ℝ) ^ ((r : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        Real.mul_rpow hn_pos.le hℓ_pos.le]
      congr 1 <;> [congr 1; congr 1] <;> ring
    rw [h1, mul_pow, mul_pow, ← Real.rpow_natCast (n : ℝ) r,
      ← Real.rpow_natCast (ℓ : ℝ) (r - 1), Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    have h2 : ((n : ℝ) ^ (-(r : ℝ) / 4)) ^ 2 * (n : ℝ) ^ (r : ℝ) = (n : ℝ) ^ ((r : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos]
      congr 1; push_cast; ring
    have h3 : ((ℓ : ℝ) ^ (1 / 2 - (r : ℝ) / 4)) ^ 2 * (ℓ : ℝ) ^ ((r : ℝ) - 1) =
        (ℓ : ℝ) ^ ((r : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hℓ_pos.le, ← Real.rpow_add hℓ_pos]
      congr 1; push_cast; ring
    calc C_det ^ 2 * ((n : ℝ) ^ (-(r : ℝ) / 4)) ^ 2 * ((ℓ : ℝ) ^ (1 / 2 - (r : ℝ) / 4)) ^ 2 *
          (c_odd * (n : ℝ) ^ (r : ℝ) * (ℓ : ℝ) ^ ((r : ℝ) - 1))
        = C_det ^ 2 * c_odd * (((n : ℝ) ^ (-(r : ℝ) / 4)) ^ 2 * (n : ℝ) ^ (r : ℝ)) *
            (((ℓ : ℝ) ^ (1 / 2 - (r : ℝ) / 4)) ^ 2 * (ℓ : ℝ) ^ ((r : ℝ) - 1)) := by ring
      _ = C_det ^ 2 * c_odd * ((n : ℝ) ^ ((r : ℝ) / 2) * (ℓ : ℝ) ^ ((r : ℝ) / 2)) := by
          rw [h2, h3]; ring
  have hplanted_8B : 8 * B ≤
      lam ^ 2 * matrixSpectralNorm (kikuchiMatrixOdd n r ℓ (plantedTensor v)) := by
    have hCsq : 8 * C₁ ≤ C_det ^ 2 * c_odd := by
      have h1 : Real.sqrt (8 * C₁ / c_odd) ≤ C_det := by
        have := le_max_right (1 / c_odd) (Real.sqrt (8 * C₁ / c_odd) + 1)
        dsimp only [C_det]; linarith
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rw [Real.sq_sqrt (by positivity)] at h2
      have h3 := mul_le_mul_of_nonneg_right h2 hc_pos.le
      rwa [div_mul_cancel₀ _ hc_pos.ne'] at h3
    have hlam2 : (C_det * (n : ℝ) ^ (-(r : ℝ) / 4) * (ℓ : ℝ) ^ (1 / 2 - (r : ℝ) / 4)) ^ 2 ≤
        lam ^ 2 := pow_le_pow_left₀ (by positivity) hlam 2
    have hmul := mul_le_mul hlam2 hdeg_ge (by positivity) (by positivity)
    rw [hscale_sq] at hmul
    have h8 : 8 * B ≤ C_det ^ 2 * c_odd * (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ r := by
      dsimp only [B]
      nlinarith [show (0 : ℝ) ≤ (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ r by positivity]
    exact h8.trans hmul
  have hcross_dom :
      lam * ((1 / 4 : ℝ) * (n : ℝ) ^ ((3 * (r : ℝ)) / 4) *
        (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4)) ≤
      (1 / 2 : ℝ) * (lam ^ 2 * matrixSpectralNorm (kikuchiMatrixOdd n r ℓ (plantedTensor v))) := by
    have hC1 : 1 ≤ C_det * c_odd := by
      have h1 : 1 / c_odd ≤ C_det := le_max_left _ _
      have := mul_le_mul_of_nonneg_right h1 hc_pos.le
      rwa [one_div_mul_cancel hc_pos.ne'] at this
    have hexp :
        (C_det * (n : ℝ) ^ (-(r : ℝ) / 4) * (ℓ : ℝ) ^ (1 / 2 - (r : ℝ) / 4)) *
          (c_odd * (n : ℝ) ^ r * (ℓ : ℝ) ^ (r - 1)) =
        C_det * c_odd * (n : ℝ) ^ ((3 * (r : ℝ)) / 4) * (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4) := by
      rw [← Real.rpow_natCast (n : ℝ) r, ← Real.rpow_natCast (ℓ : ℝ) (r - 1),
        Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
      have hn_c : (n : ℝ) ^ (-(r : ℝ) / 4) * (n : ℝ) ^ (r : ℝ) = (n : ℝ) ^ ((3 * (r : ℝ)) / 4) := by
        rw [← Real.rpow_add hn_pos]; congr 1; ring
      have hℓ_c : (ℓ : ℝ) ^ (1 / 2 - (r : ℝ) / 4) * (ℓ : ℝ) ^ ((r : ℝ) - 1) =
          (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4) := by
        rw [← Real.rpow_add hℓ_pos]; congr 1; ring
      calc C_det * (n : ℝ) ^ (-(r : ℝ) / 4) * (ℓ : ℝ) ^ (1 / 2 - (r : ℝ) / 4) *
            (c_odd * (n : ℝ) ^ (r : ℝ) * (ℓ : ℝ) ^ ((r : ℝ) - 1))
          = C_det * c_odd * ((n : ℝ) ^ (-(r : ℝ) / 4) * (n : ℝ) ^ (r : ℝ)) *
              ((ℓ : ℝ) ^ (1 / 2 - (r : ℝ) / 4) * (ℓ : ℝ) ^ ((r : ℝ) - 1)) := by ring
        _ = _ := by rw [hn_c, hℓ_c]
    have hstep1 : (1 / 2 : ℝ) * ((n : ℝ) ^ ((3 * (r : ℝ)) / 4) *
        (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4)) ≤
        (1 / 2 : ℝ) * (lam * matrixSpectralNorm (kikuchiMatrixOdd n r ℓ (plantedTensor v))) := by
      have hmul := mul_le_mul hlam hdeg_ge (by positivity) (by positivity)
      rw [hexp] at hmul
      have hprod : (n : ℝ) ^ ((3 * (r : ℝ)) / 4) * (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4) ≤
          C_det * c_odd * (n : ℝ) ^ ((3 * (r : ℝ)) / 4) * (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4) := by
        nlinarith [show (0 : ℝ) ≤ (n : ℝ) ^ ((3 * (r : ℝ)) / 4) *
          (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4) by positivity]
      linarith [hprod.trans hmul]
    have hmul2 := mul_le_mul_of_nonneg_left hstep1 hlam_pos.le
    nlinarith [show (0 : ℝ) ≤ lam * ((n : ℝ) ^ ((3 * (r : ℝ)) / 4) *
      (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4)) by positivity]
  have hsub : {G : SymTensor n r |
      matrixSpectralNorm (kikuchiMatrixOdd n r ℓ (spikedTensor lam v G)) ≤ B} ⊆
      {G | B < matrixSpectralNorm (kikuchiMatrixOdd n r ℓ G)} ∪
      {G | (1 / 4 : ℝ) * (n : ℝ) ^ ((3 * (r : ℝ)) / 4) * (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4) <
        matrixSpectralNorm (kikuchiCrossOdd n r ℓ v G)} := by
    intro G hG
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot
    simp only [Set.mem_ofPred_eq] at hG
    rw [kikuchiMatrixOdd_spiked] at hG
    -- Reverse triangle inequality:
    -- `‖A + B + C‖ ≥ ‖C‖ - ‖A + B‖ ≥ ‖C‖ - ‖A‖ - ‖B‖`.
    have htri1 := matrixSpectralNorm_sub_ge
      (lam ^ 2 • kikuchiMatrixOdd n r ℓ (plantedTensor v))
      (kikuchiMatrixOdd n r ℓ G + lam • kikuchiCrossOdd n r ℓ v G)
    rw [show lam ^ 2 • kikuchiMatrixOdd n r ℓ (plantedTensor v) +
        (kikuchiMatrixOdd n r ℓ G + lam • kikuchiCrossOdd n r ℓ v G) =
        kikuchiMatrixOdd n r ℓ G + lam • kikuchiCrossOdd n r ℓ v G +
        lam ^ 2 • kikuchiMatrixOdd n r ℓ (plantedTensor v) by abel] at htri1
    have htri2 := matrixSpectralNorm_add_le (kikuchiMatrixOdd n r ℓ G)
      (lam • kikuchiCrossOdd n r ℓ v G)
    rw [matrixSpectralNorm_smul, abs_of_nonneg (sq_nonneg lam)] at htri1
    rw [matrixSpectralNorm_smul, abs_of_nonneg hlam_pos.le] at htri2
    have hcross_le := mul_le_mul_of_nonneg_left hnot.2 hlam_pos.le
    linarith
  have hv_abs : ∀ i : Fin n, |v i| ≤ 1 := fun i ↦ by rcases hv i with h' | h' <;> simp [h']
  calc (gaussianTensorMeasure n r).real
        {G | matrixSpectralNorm (kikuchiMatrixOdd n r ℓ (spikedTensor lam v G)) ≤ B}
      ≤ (gaussianTensorMeasure n r).real
          ({G | B < matrixSpectralNorm (kikuchiMatrixOdd n r ℓ G)} ∪
            {G | (1 / 4 : ℝ) * (n : ℝ) ^ ((3 * (r : ℝ)) / 4) *
              (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4) <
              matrixSpectralNorm (kikuchiCrossOdd n r ℓ v G)}) := measureReal_mono hsub
    _ ≤ (gaussianTensorMeasure n r).real
          {G | B < matrixSpectralNorm (kikuchiMatrixOdd n r ℓ G)} +
        (gaussianTensorMeasure n r).real
          {G | (1 / 4 : ℝ) * (n : ℝ) ^ ((3 * (r : ℝ)) / 4) *
            (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4) <
            matrixSpectralNorm (kikuchiCrossOdd n r ℓ v G)} := measureReal_union_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add (hN₁ n hnN₁ ℓ hℓ_δ₁) (hN₂ n hnN₂ ℓ hℓ1 hℓ_16 v hv_abs)
    _ = ε := by ring

/-- **Theorem 1.5 (`thm:tensor-pca-application`, `main.tex:385-396`) — Unified Smooth Trade-Off
for Tensor PCA Detection (All Orders `r ≥ 3`, Even and Odd)**:
for every `r ≥ 3`, there exist `δ > 0` and `C_r > 0` such that for any `ε > 0`, for sufficiently
large `n` and every `2 * r ≤ ℓ ≤ n^δ`, there is an explicit boolean detector
`f : SymTensor n r → Bool` (given by thresholding the Kikuchi spectral norm `‖M_ℓ(T)‖_{sp} > B`)
satisfying:
* Null soundness: `P_G[f(G) = true] ≤ ε`,
* Planted completeness: for every `v ∈ {±1}^n` and every
  `λ ≥ C_r · n^{-r/4} · ℓ^{1/2 - r/4}`, `P_G[f(G + λ v^{\otimes r}) = false] ≤ ε`. -/
theorem thm_tensor_pca_application {r : ℕ} (hr3 : 3 ≤ r) :
    ∃ (δ C_det : ℝ), 0 < δ ∧ 0 < C_det ∧
      ∀ (ε : ℝ), 0 < ε →
        ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ ℓ : ℕ, 2 * r ≤ ℓ → (ℓ : ℝ) ≤ (n : ℝ) ^ δ →
          ∃ (f : SymTensor n r → Bool),
            (gaussianTensorMeasure n r).real {G | f G = true} ≤ ε ∧
            ∀ (lam : ℝ),
              C_det * (n : ℝ) ^ (-(r : ℝ) / 4) * (ℓ : ℝ) ^ (1 / 2 - (r : ℝ) / 4) ≤ lam →
              ∀ (v : Fin n → ℝ), (∀ i, v i = 1 ∨ v i = -1) →
                (gaussianTensorMeasure n r).real {G | f (spikedTensor lam v G) = false} ≤ ε := by
  classical
  rcases Nat.even_or_odd r with hr | hr
  · obtain ⟨δ, C_det, hδ, hC, hmain⟩ := thm_tensor_pca_application_even hr (by omega)
    refine ⟨δ, C_det, hδ, hC, fun ε hε ↦ ?_⟩
    obtain ⟨N₀, hN₀⟩ := hmain ε hε
    refine ⟨N₀, fun n hn ℓ hℓr hℓ_le ↦ ?_⟩
    obtain ⟨B, _, hnull, hpl⟩ := hN₀ n hn ℓ (by omega) hℓ_le
    refine ⟨fun T ↦ decide (B < matrixSpectralNorm (kikuchiMatrixEven n r ℓ T)), ?_, ?_⟩
    · simpa only [decide_eq_true_eq] using hnull
    · intro lam hlam v hv
      simpa only [decide_eq_false_iff_not, not_lt] using hpl lam hlam v hv
  · obtain ⟨δ, C_det, hδ, hC, hmain⟩ := thm_tensor_pca_application_odd hr hr3
    refine ⟨δ, C_det, hδ, hC, fun ε hε ↦ ?_⟩
    obtain ⟨N₀, hN₀⟩ := hmain ε hε
    refine ⟨N₀, fun n hn ℓ hℓr hℓ_le ↦ ?_⟩
    obtain ⟨B, _, hnull, hpl⟩ := hN₀ n hn ℓ hℓr hℓ_le
    refine ⟨fun T ↦ decide (B < matrixSpectralNorm (kikuchiMatrixOdd n r ℓ T)), ?_, ?_⟩
    · simpa only [decide_eq_true_eq] using hnull
    · intro lam hlam v hv
      simpa only [decide_eq_false_iff_not, not_lt] using hpl lam hlam v hv

end TensorPCADetectionAndBandeira

end Papers.arxiv_2510_03061
