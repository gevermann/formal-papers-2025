module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. V. Gryshchuk, S. A. Plaksa, "A
   hypercomplex method for solving piecewise continuous biharmonic problem in domains with
   corner points", arXiv:2504.17351, https://arxiv.org/abs/2504.17351. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17351.KernelOmega2BdryBounds
public import Papers.arxiv_2504_17351.KernelOmega2RegBounds
public import Papers.arxiv_2504_17351.SchwarzCornerBounds
public import Papers.arxiv_2504_17351.SingularIntegralCorner
public import Papers.arxiv_2504_17351.SingularIntegralPiecewise

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Lemma 10: Kernel Estimates and Singular Integral Consequences

This module formalizes Lemma 10 of S. V. Gryshchuk and S. A.
Plaksa, "A hypercomplex method for solving piecewise continuous biharmonic problem in domains
with corner points" (`arXiv:2504.17351v1`), under standard Lean axioms.

Combining the `Ω₁` bounds (`KernelBounds.lean`), the boundary `Ω₂` bounds
(`KernelOmega2BdryBounds.lean`), the regular remainder `Ω₂,reg` bounds
(`KernelOmega2RegBounds.lean`), the cancellation-kernel limits and corner bounds
(`SchwarzCornerBounds.lean`), and Lemmas 1–3 (`SingularIntegralPiecewise.lean`,
`SingularIntegralCorner.lean`), we establish:
1. Exponent and circle-integrability properties under conditions (a)–(c) of Lemma 10.
2. Global and local modulus and two-point difference bounds for `kernelOmega1`, boundary bounds
   for `kernelOmega2`, and global and local bounds for `kernelOmega2Reg` (`Erratum 3`).
3. All three singular-integral conclusions (boundary limits along `𝓝[ball 0 1] Z₀`, continuity on
   `sphere 0 1 \ cornerSet X`, and corner growth bounds of order `(mathcalR X Z) ^ (-γ j)` on
   `closedDiskAt (ball 0 1) (r₀ / 4) (X j)`) for both `kernelOmega1` and `kernelOmega2`.

## Main declarations

* `lemma10Gamma`, `lemma10GammaPrime`, `lemma10BetaTop`, `lemma10BetaZero`,
  `lemma10_exponent_props`: corner exponents `γ_j = (β_j + 1) α_j`, `γ_j'`, `β`, and `β₀`.
* `circleIntegrable_of_isInClassK`, `circleIntegrable_pullbackDensity_mul_deriv`,
  `intervalIntegrable_biharmonicBoundaryDensity_of_isInClassK`: circle and interval integrability
  of corner-weighted densities and boundary differentials.
* `lemma10_kernelOmega1_bounds`, `lemma10_kernelOmega2_and_reg_bounds`: kernel bounds of Lemma 10
  parts 1 and 2 for `Ω₁`, boundary `Ω₂`, and `Ω₂,reg`.
* `lemma10_singularIntegral_kernelOmega1`, `lemma10_singularIntegral_kernelOmega2`: boundary
  limits, boundary continuity, and near-corner growth bounds for `cauchyCircleIntegral` and
  `cauchyBoundaryPV` of `Ω₁` and `Ω₂`.

## Source correspondence

Formalizes Lemma 10 (`\label{BikhIntToInequaliS}`, `\eqref{sumAjBj}`–`\eqref{Dob-drob-oz-2}`) and
its singular-integral consequences in `main.tex`
(`arXiv:2504.17351v1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2504_17351

open Complex Complex.BiharmonicAlgebra Filter MeasureTheory Metric Set Topology
open scoped Interval Real

/-! ### Section 1: Lemma 10 Exponents and Parameter Relations -/

section ExponentParams

/-- Corner singularity exponent `γ_j = (β_j + 1) α_j` in Lemma 10. -/
def lemma10Gamma {m : ℕ} (β α : Fin m → ℝ) (j : Fin m) : ℝ := (β j + 1) * α j

theorem lemma10Gamma_def {m : ℕ} (β α : Fin m → ℝ) :
    lemma10Gamma β α = fun j ↦ (β j + 1) * α j := by rfl

@[simp, grind =]
theorem lemma10Gamma_apply {m : ℕ} (β α : Fin m → ℝ) (j : Fin m) :
    lemma10Gamma β α j = (β j + 1) * α j := by rfl

/-- Auxiliary local exponent `γ_j' = -β_j` if `β_j < 0`, and `0` if `0 ≤ β_j` (`main.tex:1537`). -/
def lemma10GammaPrime {m : ℕ} (β : Fin m → ℝ) (j : Fin m) : ℝ :=
  if β j < 0 then -β j else 0

theorem lemma10GammaPrime_def {m : ℕ} (β : Fin m → ℝ) :
    lemma10GammaPrime β = fun j ↦ if β j < 0 then -β j else 0 := by rfl

@[simp, grind =]
theorem lemma10GammaPrime_apply {m : ℕ} (β : Fin m → ℝ) (j : Fin m) :
    lemma10GammaPrime β j = if β j < 0 then -β j else 0 := by rfl

/-- Global exponent `β` in Lemma 10 part 1 (`main.tex:1529-1531`). -/
def lemma10BetaTop {m : ℕ} (hm : 0 < m) (β α : Fin m → ℝ) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm))
    (fun j ↦ lemma10Gamma β α j + lemma10GammaPrime β j)

theorem lemma10BetaTop_def {m : ℕ} (hm : 0 < m) (β α : Fin m → ℝ) :
    lemma10BetaTop hm β α =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm))
        (fun j ↦ lemma10Gamma β α j + lemma10GammaPrime β j) := by rfl

/-- Global difference exponent `β₀ = max {0, -β_1, ..., -β_m}` in Lemma 10 (`main.tex:1532`). -/
def lemma10BetaZero {m : ℕ} (hm : 0 < m) (β : Fin m → ℝ) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm))
    (lemma10GammaPrime β)

theorem lemma10BetaZero_def {m : ℕ} (hm : 0 < m) (β : Fin m → ℝ) :
    lemma10BetaZero hm β =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm))
        (lemma10GammaPrime β) := by rfl

/-- Algebraic inequalities satisfied by the Lemma 10 exponents `γ`, `γ'`, `β_top`, and `β₀`. -/
theorem lemma10_exponent_props {m : ℕ} (hm : 0 < m) {β α : Fin m → ℝ}
    (hβ : ∀ j, β j ∈ Ioc (-1 : ℝ) 1) (hα_pos : ∀ j, 0 < α j)
    (hα_lt : ∀ j, α j < if β j < 0 then 1 else 1 / (β j + 1)) :
    (∀ j, 0 < lemma10Gamma β α j) ∧
      (∀ j, 0 ≤ lemma10GammaPrime β j) ∧
      (∀ j, lemma10GammaPrime β j = max 0 (-β j)) ∧
      (∀ j, lemma10Gamma β α j + lemma10GammaPrime β j < 1) ∧
      (∀ j, lemma10Gamma β α j < 1) ∧
      0 < lemma10BetaTop hm β α ∧
      lemma10BetaTop hm β α < 1 ∧
      0 ≤ lemma10BetaZero hm β ∧
      (∀ j, lemma10Gamma β α j + max 0 (-β j) ≤ lemma10BetaTop hm β α) ∧
      (∀ j, max 0 (-β j) ≤ lemma10BetaZero hm β) ∧
      (∀ j, -1 < β j - lemma10Gamma β α j) := by
  have hγ_pos : ∀ j, 0 < lemma10Gamma β α j := fun j ↦
    mul_pos (by linarith [(hβ j).1]) (hα_pos j)
  have hγ'_nn : ∀ j, 0 ≤ lemma10GammaPrime β j := fun j ↦ by
    rw [lemma10GammaPrime_apply]; split_ifs with h <;> linarith
  have hγ'_max : ∀ j, lemma10GammaPrime β j = max 0 (-β j) := fun j ↦ by
    rw [lemma10GammaPrime_apply]; split_ifs with h
    · exact (max_eq_right (by linarith)).symm
    · exact (max_eq_left (by linarith [not_lt.mp h])).symm
  have hsum_lt : ∀ j, lemma10Gamma β α j + lemma10GammaPrime β j < 1 := fun j ↦ by
    have hβ1 : 0 < β j + 1 := by linarith [(hβ j).1]
    have hlt := hα_lt j
    rw [lemma10Gamma_apply, lemma10GammaPrime_apply]
    split_ifs with h
    · rw [ite_eq_left_iff.mpr (fun h' ↦ absurd h h')] at hlt; nlinarith
    · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' h)] at hlt
      have hmul : (β j + 1) * α j < (β j + 1) * (1 / (β j + 1)) :=
        mul_lt_mul_of_pos_left hlt hβ1
      rw [mul_one_div_cancel hβ1.ne'] at hmul; linarith
  have hγ_lt : ∀ j, lemma10Gamma β α j < 1 := fun j ↦ by linarith [hγ'_nn j, hsum_lt j]
  let j₀ : Fin m := ⟨0, hm⟩
  have htop_le : ∀ j, lemma10Gamma β α j + max 0 (-β j) ≤ lemma10BetaTop hm β α := fun j ↦ by
    rw [← hγ'_max j, lemma10BetaTop_def]
    exact Finset.le_sup' (fun k ↦ lemma10Gamma β α k + lemma10GammaPrime β k) (Finset.mem_univ j)
  have hzero_le : ∀ j, max 0 (-β j) ≤ lemma10BetaZero hm β := fun j ↦ by
    rw [← hγ'_max j, lemma10BetaZero_def]
    exact Finset.le_sup' (lemma10GammaPrime β) (Finset.mem_univ j)
  have htop_pos : 0 < lemma10BetaTop hm β α :=
    lt_of_lt_of_le (by linarith [hγ_pos j₀, hγ'_nn j₀, hγ'_max j₀]) (htop_le j₀)
  have htop_lt : lemma10BetaTop hm β α < 1 := by
    rw [lemma10BetaTop_def, Finset.sup'_lt_iff]
    exact fun j _ ↦ hsum_lt j
  have hzero_nn : 0 ≤ lemma10BetaZero hm β :=
    (le_max_left 0 (-β j₀)).trans (hzero_le j₀)
  have hdiff_gt : ∀ j, -1 < β j - lemma10Gamma β α j := fun j ↦ by
    have h1 : lemma10Gamma β α j + (-β j) ≤ lemma10Gamma β α j + max 0 (-β j) :=
      add_le_add le_rfl (le_max_right 0 (-β j))
    have h2 : lemma10Gamma β α j + max 0 (-β j) < 1 := by rw [← hγ'_max j]; exact hsum_lt j
    linarith
  exact ⟨hγ_pos, hγ'_nn, hγ'_max, hsum_lt, hγ_lt, htop_pos, htop_lt, hzero_nn, htop_le,
    hzero_le, hdiff_gt⟩

end ExponentParams

/-! ### Section 2: Circle and Interval Integrability for Class `K{γ_j}` -/

section PullbackIntegrability

private lemma aestronglyMeasurable_circleMap_on_sdiff {m : ℕ} {X : Fin m → ℂ}
    {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E]
    {f : ℂ → E} (hf : ContinuousOn f (sphere (0 : ℂ) 1 \ cornerSet X)) :
    AEStronglyMeasurable (fun θ ↦ f (circleMap 0 1 θ)) volume := by
  let U : Set ℝ := circleMap 0 1 ⁻¹' (cornerSet X)ᶜ
  have hU_open : IsOpen U :=
    ((Set.finite_range X).isClosed.isOpen_compl).preimage (continuous_circleMap 0 1)
  have hU_ae : ∀ᵐ θ ∂volume, θ ∈ U :=
    ((Set.finite_range X).countable.preimage_circleMap 0 one_ne_zero).ae_notMem volume
  have hfU : ContinuousOn (fun θ ↦ f (circleMap 0 1 θ)) U :=
    hf.comp (continuous_circleMap 0 1).continuousOn
      fun θ hθ ↦ ⟨circleMap_mem_sphere 0 zero_le_one θ, hθ⟩
  have hmU : AEStronglyMeasurable (fun θ ↦ f (circleMap 0 1 θ)) (volume.restrict U) :=
    hfU.aestronglyMeasurable hU_open.measurableSet
  have hvol : (volume : Measure ℝ).restrict U = volume :=
    (Measure.restrict_congr_set (ae_eq_univ.mpr hU_ae)).trans Measure.restrict_univ
  exact hvol ▸ hmU

private lemma circleIntegrable_prod_rpow_neg_of_lt_one {m : ℕ} (hm : 0 < m)
    {X : Fin m → ℂ} (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1) (hX_inj : Function.Injective X)
    {p : Fin m → ℝ} (hp_lt : ∀ j, p j < 1) :
    ∃ C ≥ 0, CircleIntegrable (fun S ↦ C * ∑ j : Fin m, ‖S - X j‖ ^ (-(max 0 (p j)))) 0 1 ∧
      ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X,
        ∏ j : Fin m, ‖S - X j‖ ^ (-(p j)) ≤ C * ∑ j : Fin m, ‖S - X j‖ ^ (-(max 0 (p j))) := by
  let q : Fin m → ℝ := fun j ↦ max 0 (p j)
  have hq_nn : ∀ j, 0 ≤ q j := fun j ↦ le_max_left 0 (p j)
  have hq_lt : ∀ j, q j < 1 := fun j ↦ max_lt zero_lt_one (hp_lt j)
  let K_pos : ℝ := ∏ j : Fin m, max (2 ^ (-(p j))) 1
  have hK_pos : 0 < K_pos := Finset.prod_pos fun _ _ ↦ zero_lt_one.trans_le (le_max_right _ _)
  have hR₀_pos : 0 < mathcalR0 X := mathcalR0_pos hX_inj
  let M_sep : ℝ := ∏ l : Fin m, max ((mathcalR0 X / 2) ^ (-(q l))) 1
  have hM_nn : 0 ≤ M_sep := Finset.prod_nonneg fun _ _ ↦ zero_le_one.trans (le_max_right _ _)
  let C : ℝ := K_pos * (2 * M_sep)
  have hsum_ci := circleIntegrable_finset_sum (fun j S ↦ ‖S - X j‖ ^ (-(q j)))
    fun j ↦ circleIntegrable_norm_sub_rpow_neg (hX j) (hq_nn j) (hq_lt j)
  refine ⟨C, by positivity, hsum_ci.1.const_mul C, fun S hS ↦ ?_⟩
  have hfac : ∀ j : Fin m, ‖S - X j‖ ^ (-(p j)) ≤
      max (2 ^ (-(p j))) 1 * ‖S - X j‖ ^ (-(q j)) := fun j ↦ by
    have hpos : 0 < ‖S - X j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hS.2 ⟨j, h.symm⟩)
    have hle2 : ‖S - X j‖ ≤ 2 := by
      linarith [norm_sub_le S (X j), mem_sphere_zero_iff_norm.mp hS.1,
        mem_sphere_zero_iff_norm.mp (hX j)]
    rcases le_total 0 (p j) with hp | hp
    · rw [show q j = p j from max_eq_right hp]
      calc ‖S - X j‖ ^ (-(p j)) = 1 * ‖S - X j‖ ^ (-(p j)) := (one_mul _).symm
        _ ≤ max (2 ^ (-(p j))) 1 * ‖S - X j‖ ^ (-(p j)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hpos.le _)
    · rw [show q j = 0 from max_eq_left hp, neg_zero, Real.rpow_zero, mul_one]
      exact (Real.rpow_le_rpow hpos.le hle2 (neg_nonneg.mpr hp)).trans (le_max_left _ _)
  have hprod1 : ∏ j, ‖S - X j‖ ^ (-(p j)) ≤ K_pos * ∏ j, ‖S - X j‖ ^ (-(q j)) :=
    (prod_le_prod_nn' Finset.univ (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      fun j _ ↦ hfac j).trans_eq Finset.prod_mul_distrib
  have hprod2 : ∏ j, ‖S - X j‖ ^ (-(q j)) ≤ (2 * M_sep) * ∑ j, ‖S - X j‖ ^ (-(q j)) := by
    have hRS : 0 < mathcalR X S := (mathcalR_pos_iff hm S).mpr hS.2
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin m, mathcalR X S = ‖S - X j₀‖ := by
      by_contra hnot; push Not at hnot
      exact lt_irrefl _ (lt_mathcalR_of_mem_sdiff_cornerNbhd hm ⟨Set.mem_singleton S, fun hmem ↦ by
        obtain ⟨k, hk⟩ := mem_cornerNbhd_iff.mp hmem
        exact hnot k (le_antisymm (mathcalR_le_norm_sub X S k) (mem_closedDiskAt_iff.mp hk).2)⟩)
    have hother : ∏ l ∈ Finset.univ.erase j₀, ‖S - X l‖ ^ (-(q l)) ≤ M_sep := by
      have h1 : ∏ l ∈ Finset.univ.erase j₀, ‖S - X l‖ ^ (-(q l)) ≤
          ∏ l ∈ Finset.univ.erase j₀, max ((mathcalR0 X / 2) ^ (-(q l))) 1 := by
        refine prod_le_prod_nn' _ (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) fun l hl ↦ ?_
        have hlj : l ≠ j₀ := (Finset.mem_erase.mp hl).1
        have hdist := mathcalR0_le_dist X hlj.symm
        have htri : ‖X j₀ - X l‖ ≤ ‖S - X j₀‖ + ‖S - X l‖ := by
          rw [show X j₀ - X l = (S - X l) - (S - X j₀) by ring, add_comm]; exact norm_sub_le _ _
        have hle : mathcalR X S ≤ ‖S - X l‖ := mathcalR_le_norm_sub X S l
        exact (Real.rpow_le_rpow_of_nonpos (half_pos hR₀_pos) (by linarith)
          (neg_nonpos.mpr (hq_nn l))).trans (le_max_left _ _)
      refine h1.trans ?_
      dsimp only [M_sep]
      rw [← Finset.prod_erase_mul Finset.univ
        (fun l ↦ max ((mathcalR0 X / 2) ^ (-(q l))) 1) (Finset.mem_univ j₀)]
      exact le_mul_of_one_le_right
        (Finset.prod_nonneg fun _ _ ↦ zero_le_one.trans (le_max_right _ _)) (le_max_right _ _)
    have hsingle : ‖S - X j₀‖ ^ (-(q j₀)) ≤ ∑ j, ‖S - X j‖ ^ (-(q j)) :=
      Finset.single_le_sum (f := fun j ↦ ‖S - X j‖ ^ (-(q j)))
        (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (Finset.mem_univ j₀)
    rw [← Finset.mul_prod_erase Finset.univ (fun l ↦ ‖S - X l‖ ^ (-(q l))) (Finset.mem_univ j₀)]
    calc ‖S - X j₀‖ ^ (-(q j₀)) * ∏ l ∈ Finset.univ.erase j₀, ‖S - X l‖ ^ (-(q l))
        ≤ (∑ j, ‖S - X j‖ ^ (-(q j))) * M_sep :=
          mul_le_mul hsingle hother
            (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
            (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      _ ≤ (2 * M_sep) * ∑ j : Fin m, ‖S - X j‖ ^ (-(q j)) := by
          have hs_nn : 0 ≤ ∑ j : Fin m, ‖S - X j‖ ^ (-(q j)) :=
            Finset.sum_nonneg (s := Finset.univ)
              fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
          nlinarith [hs_nn, hM_nn]
  calc ∏ j, ‖S - X j‖ ^ (-(p j))
      ≤ K_pos * ∏ j, ‖S - X j‖ ^ (-(q j)) := hprod1
    _ ≤ K_pos * ((2 * M_sep) * ∑ j, ‖S - X j‖ ^ (-(q j))) :=
        mul_le_mul_of_nonneg_left hprod2 hK_pos.le
    _ = C * ∑ j, ‖S - X j‖ ^ (-(q j)) := by dsimp only [C]; ring

/-- Every function `ψ` in `IsInClassK X γ` is `AEStronglyMeasurable` along `circleMap 0 1` and
`CircleIntegrable` on `C(0, 1)`. -/
theorem circleIntegrable_of_isInClassK {m : ℕ} (hm : 0 < m)
    {X : Fin m → ℂ} (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1) (hX_inj : Function.Injective X)
    {γ : Fin m → ℝ} {ψ : ℂ → ℝ} (hψ : IsInClassK X γ ψ) :
    AEStronglyMeasurable (fun θ ↦ ψ (circleMap 0 1 θ)) volume ∧ CircleIntegrable ψ 0 1 := by
  obtain ⟨hγ_lt, hψ_cont, c_ψ, hc_ψ_nn, hψ_bd⟩ := (isInClassK_iff X γ ψ).mp hψ
  have hmeas := aestronglyMeasurable_circleMap_on_sdiff hψ_cont
  obtain ⟨C, _, hmaj_ci, hmaj_le⟩ := circleIntegrable_prod_rpow_neg_of_lt_one hm hX hX_inj hγ_lt
  have hmaj : CircleIntegrable (fun S ↦ c_ψ * (C * ∑ j : Fin m, ‖S - X j‖ ^ (-(max 0 (γ j)))))
      0 1 := hmaj_ci.const_mul c_ψ
  have hci : CircleIntegrable ψ 0 1 := hmaj.mono_fun' hmeas.restrict (ae_restrict_of_ae (by
    filter_upwards [ae_circleMap_notMem_cornerSet X] with θ hθ
    have hS : circleMap 0 1 θ ∈ sphere (0 : ℂ) 1 \ cornerSet X :=
      ⟨circleMap_mem_sphere 0 zero_le_one θ, hθ⟩
    rw [Real.norm_eq_abs]
    exact (hψ_bd _ hS).trans (mul_le_mul_of_nonneg_left (hmaj_le _ hS) hc_ψ_nn)))
  exact ⟨hmeas, hci⟩

/-- Circle integrability of `S ↦ (ψ S : ℂ) * σ'Γ S` when `ψ ∈ IsInClassK X γ` and
`γ j - β j < 1`. -/
theorem circleIntegrable_pullbackDensity_mul_deriv {m : ℕ} (hm : 0 < m)
    {X : Fin m → ℂ} (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1) (hX_inj : Function.Injective X)
    {σ σ'Γ : ℂ → ℂ} {β γ : Fin m → ℝ} {c₁ : ℝ}
    (hσ'Γ_cont : ContinuousOn σ'Γ (sphere (0 : ℂ) 1 \ cornerSet X))
    (h_deriv_bound : ∀ Z ∈ closedBall (0 : ℂ) 1 \ cornerSet X,
      ‖Complex.derivExt σ σ'Γ Z‖ ≤ c₁ * ∏ j, ‖Z - X j‖ ^ (β j))
    (hγβ_lt : ∀ j, γ j - β j < 1) {ψ : ℂ → ℝ} (hψ : IsInClassK X γ ψ) :
    AEStronglyMeasurable (fun θ ↦ (ψ (circleMap 0 1 θ) : ℂ) * σ'Γ (circleMap 0 1 θ)) volume ∧
      CircleIntegrable (fun S ↦ (ψ S : ℂ) * σ'Γ S) 0 1 := by
  obtain ⟨_, hψ_cont, c_ψ, hc_ψ_nn, hψ_bd⟩ := (isInClassK_iff X γ ψ).mp hψ
  have hcont : ContinuousOn (fun S ↦ (ψ S : ℂ) * σ'Γ S) (sphere (0 : ℂ) 1 \ cornerSet X) :=
    (Complex.continuous_ofReal.comp_continuousOn hψ_cont).mul hσ'Γ_cont
  have hmeas := aestronglyMeasurable_circleMap_on_sdiff hcont
  obtain ⟨C, _, hmaj_ci, hmaj_le⟩ :=
    circleIntegrable_prod_rpow_neg_of_lt_one hm hX hX_inj hγβ_lt
  have hc₁_nn : 0 ≤ max c₁ 0 := le_max_right c₁ 0
  have hmaj : CircleIntegrable
      (fun S ↦ (c_ψ * max c₁ 0) * (C * ∑ j : Fin m, ‖S - X j‖ ^ (-(max 0 (γ j - β j))))) 0 1 :=
    hmaj_ci.const_mul (c_ψ * max c₁ 0)
  refine ⟨hmeas, circleIntegrable_of_norm_bound hmeas hmaj ?_⟩
  filter_upwards [ae_circleMap_notMem_cornerSet X] with θ hθ
  set S := circleMap 0 1 θ
  have hS : S ∈ sphere (0 : ℂ) 1 \ cornerSet X := ⟨circleMap_mem_sphere 0 zero_le_one θ, hθ⟩
  have hσ'_bd : ‖σ'Γ S‖ ≤ max c₁ 0 * ∏ j, ‖S - X j‖ ^ (β j) := by
    have h1 := h_deriv_bound S ⟨sphere_subset_closedBall hS.1, hS.2⟩
    rw [Complex.derivExt_of_mem_sphere hS.1] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _))
  have hprod_eq : (∏ j, ‖S - X j‖ ^ (-(γ j))) * (∏ j, ‖S - X j‖ ^ (β j)) =
      ∏ j, ‖S - X j‖ ^ (-(γ j - β j)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hpos : 0 < ‖S - X j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hS.2 ⟨j, h.symm⟩)
    rw [← Real.rpow_add hpos]; congr 1; ring
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc |ψ S| * ‖σ'Γ S‖
      ≤ (c_ψ * ∏ j, ‖S - X j‖ ^ (-(γ j))) * (max c₁ 0 * ∏ j, ‖S - X j‖ ^ (β j)) :=
        mul_le_mul (hψ_bd S hS) hσ'_bd (norm_nonneg _) (by positivity)
    _ = (c_ψ * max c₁ 0) * ((∏ j, ‖S - X j‖ ^ (-(γ j))) * (∏ j, ‖S - X j‖ ^ (β j))) := by ring
    _ = (c_ψ * max c₁ 0) * ∏ j, ‖S - X j‖ ^ (-(γ j - β j)) := by rw [hprod_eq]
    _ ≤ (c_ψ * max c₁ 0) * (C * ∑ j, ‖S - X j‖ ^ (-(max 0 (γ j - β j)))) :=
        mul_le_mul_of_nonneg_left (hmaj_le S hS) (by positivity)

/-- Interval integrability on `0..(2 * π)` of the hypercomplex boundary density differential in
`biharmonicCauchyIntegral` when `pullbackDensity φ₁ σ` and `pullbackDensity φ₃ σ` belong to
`IsInClassK X γ` with `γ_j - β_j < 1`. -/
theorem intervalIntegrable_biharmonicBoundaryDensity_of_isInClassK {m : ℕ} (hm : 0 < m)
    {X : Fin m → ℂ} (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1) (hX_inj : Function.Injective X)
    {σ σ'Γ : ℂ → ℂ} {β γ : Fin m → ℝ} {c₁ : ℝ} {φ₁ φ₃ : ℂ → ℝ}
    (hσ'Γ_cont : ContinuousOn σ'Γ (sphere (0 : ℂ) 1 \ cornerSet X))
    (h_deriv_bound : ∀ Z ∈ closedBall (0 : ℂ) 1 \ cornerSet X,
      ‖Complex.derivExt σ σ'Γ Z‖ ≤ c₁ * ∏ j, ‖Z - X j‖ ^ (β j))
    (hγβ_lt : ∀ j, γ j - β j < 1)
    (hψ₁ : IsInClassK X γ (pullbackDensity φ₁ σ))
    (hψ₃ : IsInClassK X γ (pullbackDensity φ₃ σ)) :
    IntervalIntegrable
      (fun θ ↦ biharmonicBoundaryDensity φ₁ φ₃ (σ (circleMap 0 1 θ)) *
        ofPlane (σ'Γ (circleMap 0 1 θ) * (circleMap 0 1 θ * Complex.I)))
      volume 0 (2 * Real.pi) := by
  obtain ⟨_, hψ₁_cont, _⟩ := (isInClassK_iff X γ _).mp hψ₁
  obtain ⟨_, hψ₃_cont, _⟩ := (isInClassK_iff X γ _).mp hψ₃
  have hci₁ := (circleIntegrable_pullbackDensity_mul_deriv hm hX hX_inj hσ'Γ_cont
    h_deriv_bound hγβ_lt hψ₁).2
  have hci₃ := (circleIntegrable_pullbackDensity_mul_deriv hm hX hX_inj hσ'Γ_cont
    h_deriv_bound hγβ_lt hψ₃).2
  have hcont_fn : ContinuousOn (fun S : ℂ ↦
      biharmonicBoundaryDensity φ₁ φ₃ (σ S) * ofPlane (σ'Γ S * (S * Complex.I)))
      (sphere (0 : ℂ) 1 \ cornerSet X) := by
    have hdens : ContinuousOn (fun S : ℂ ↦ biharmonicBoundaryDensity φ₁ φ₃ (σ S))
        (sphere (0 : ℂ) 1 \ cornerSet X) := by
      rw [show (fun S : ℂ ↦ biharmonicBoundaryDensity φ₁ φ₃ (σ S)) =
          fun S ↦ pullbackDensity φ₁ σ S • e₁ + pullbackDensity φ₃ σ S • e₂ from funext fun S ↦ by
        rw [← pullbackBiharmonicDensity_eq_biharmonicBoundaryDensity,
          pullbackBiharmonicDensity_apply] ]
      exact (hψ₁_cont.smul continuousOn_const).add (hψ₃_cont.smul continuousOn_const)
    exact hdens.mul (ofPlane.continuous.comp_continuousOn
      (hσ'Γ_cont.mul (continuousOn_id.mul continuousOn_const)))
  have hmeas : AEStronglyMeasurable
      (fun θ ↦ biharmonicBoundaryDensity φ₁ φ₃ (σ (circleMap 0 1 θ)) *
        ofPlane (σ'Γ (circleMap 0 1 θ) * (circleMap 0 1 θ * Complex.I))) volume := by
    let U : Set ℝ := circleMap 0 1 ⁻¹' (cornerSet X)ᶜ
    have hU_open : IsOpen U :=
      ((Set.finite_range X).isClosed.isOpen_compl).preimage (continuous_circleMap 0 1)
    have hU_ae : ∀ᵐ θ ∂volume, θ ∈ U :=
      ((Set.finite_range X).countable.preimage_circleMap 0 one_ne_zero).ae_notMem volume
    have hfU : ContinuousOn
        (fun θ ↦ biharmonicBoundaryDensity φ₁ φ₃ (σ (circleMap 0 1 θ)) *
          ofPlane (σ'Γ (circleMap 0 1 θ) * (circleMap 0 1 θ * Complex.I))) U :=
      hcont_fn.comp (continuous_circleMap 0 1).continuousOn
        fun θ hθ ↦ ⟨circleMap_mem_sphere 0 zero_le_one θ, hθ⟩
    have hvol : (volume : Measure ℝ).restrict U = volume :=
      (Measure.restrict_congr_set (ae_eq_univ.mpr hU_ae)).trans Measure.restrict_univ
    exact hvol ▸ hfU.aestronglyMeasurable hU_open.measurableSet
  let K_alg : ℝ := 6 * (‖e₁‖ + ‖e₂‖) * (‖e₁‖ + ‖ρ‖)
  have hK_nn : 0 ≤ K_alg := by positivity
  have hmaj : CircleIntegrable (fun S ↦
      K_alg * (‖(pullbackDensity φ₁ σ S : ℂ) * σ'Γ S‖ +
        ‖(pullbackDensity φ₃ σ S : ℂ) * σ'Γ S‖)) 0 1 :=
    (hci₁.norm.add hci₃.norm).const_mul K_alg
  have hci_tot : CircleIntegrable (fun S ↦
      biharmonicBoundaryDensity φ₁ φ₃ (σ S) * ofPlane (σ'Γ S * (S * Complex.I))) 0 1 := by
    refine hmaj.mono_fun' hmeas.restrict (ae_restrict_of_ae ?_)
    filter_upwards [ae_circleMap_notMem_cornerSet X] with θ _
    set S := circleMap 0 1 θ
    have hS : S ∈ sphere (0 : ℂ) 1 := circleMap_mem_sphere 0 zero_le_one θ
    have hS_norm : ‖S‖ = 1 := mem_sphere_zero_iff_norm.mp hS
    have hdens_norm : ‖biharmonicBoundaryDensity φ₁ φ₃ (σ S)‖ ≤
        (‖e₁‖ + ‖e₂‖) * (|pullbackDensity φ₁ σ S| + |pullbackDensity φ₃ σ S|) := by
      rw [← pullbackBiharmonicDensity_eq_biharmonicBoundaryDensity, pullbackBiharmonicDensity_apply]
      calc ‖pullbackDensity φ₁ σ S • e₁ + pullbackDensity φ₃ σ S • e₂‖
          ≤ ‖pullbackDensity φ₁ σ S • e₁‖ + ‖pullbackDensity φ₃ σ S • e₂‖ := norm_add_le _ _
        _ = |pullbackDensity φ₁ σ S| * ‖e₁‖ + |pullbackDensity φ₃ σ S| * ‖e₂‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ (‖e₁‖ + ‖e₂‖) * (|pullbackDensity φ₁ σ S| + |pullbackDensity φ₃ σ S|) := by
            nlinarith [norm_nonneg e₁, norm_nonneg e₂, abs_nonneg (pullbackDensity φ₁ σ S),
              abs_nonneg (pullbackDensity φ₃ σ S)]
    have hcdim_norm : ‖circleDerivIm σ'Γ S‖ ≤ ‖σ'Γ S‖ := by
      have hzp : ‖S ^ (-2 : ℤ)‖ = 1 := by rw [norm_zpow, hS_norm, one_zpow]
      rw [circleDerivIm_apply, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
      calc ‖σ'Γ S + starRingEnd ℂ (σ'Γ S) * S ^ (-2 : ℤ)‖ / 2
          ≤ (‖σ'Γ S‖ + ‖starRingEnd ℂ (σ'Γ S) * S ^ (-2 : ℤ)‖) / 2 :=
            div_le_div_of_nonneg_right (norm_add_le _ _) zero_le_two
        _ = ‖σ'Γ S‖ := by rw [norm_mul, Complex.norm_conj, hzp, mul_one]; ring
    have hlift_norm : ‖ofPlane (σ'Γ S * (S * Complex.I))‖ ≤ 2 * (‖e₁‖ + ‖ρ‖) * ‖σ'Γ S‖ := by
      rw [ofPlane_mul_I_eq_smul_conformalLiftDeriv hS, norm_smul, norm_mul, hS_norm,
        Complex.norm_I, mul_one, one_mul, conformalLiftDeriv_apply]
      calc ‖σ'Γ S • e₁ - ((Complex.I / 2) * circleDerivIm σ'Γ S) • ρ‖
          ≤ ‖σ'Γ S • e₁‖ + ‖((Complex.I / 2) * circleDerivIm σ'Γ S) • ρ‖ := norm_sub_le _ _
        _ = ‖σ'Γ S‖ * ‖e₁‖ + (1 / 2) * ‖circleDerivIm σ'Γ S‖ * ‖ρ‖ := by
            rw [norm_smul, norm_smul, norm_mul, norm_div, Complex.norm_I, Complex.norm_ofNat]
        _ ≤ 2 * (‖e₁‖ + ‖ρ‖) * ‖σ'Γ S‖ := by
            nlinarith [norm_nonneg (σ'Γ S), norm_nonneg e₁, norm_nonneg ρ]
    calc ‖biharmonicBoundaryDensity φ₁ φ₃ (σ S) * ofPlane (σ'Γ S * (S * Complex.I))‖
        ≤ 3 * ‖biharmonicBoundaryDensity φ₁ φ₃ (σ S)‖ *
            ‖ofPlane (σ'Γ S * (S * Complex.I))‖ :=
          Complex.BiharmonicAlgebra.norm_mul_le _ _
      _ ≤ 3 * ((‖e₁‖ + ‖e₂‖) * (|pullbackDensity φ₁ σ S| + |pullbackDensity φ₃ σ S|)) *
            (2 * (‖e₁‖ + ‖ρ‖) * ‖σ'Γ S‖) := by
          gcongr
      _ = K_alg * (‖(pullbackDensity φ₁ σ S : ℂ) * σ'Γ S‖ +
            ‖(pullbackDensity φ₃ σ S : ℂ) * σ'Γ S‖) := by
          dsimp only [K_alg]
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
          ring
  exact hci_tot

end PullbackIntegrability

/-! ### Section 3: Lemma 10 Kernel Bounds and Singular Integral Consequences -/

section Lemma10

/-- Near-corner bound for `cauchyCircleIntegral Ω Z` on `closedDiskAt (ball 0 1) (r₀ / 4) (X j)`
obtained by splitting `Ω` along `‖S - X j‖ ≤ mathcalR0 X / 2` and combining Lemma 3
(`exists_bound_circleIntegral_near_corner_general`) with the global bound of Lemma 10 part 1. -/
theorem near_corner_bound_of_local_and_global {m : ℕ} (hm : 0 < m)
    {X : Fin m → ℂ} (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1) (hX_inj : Function.Injective X)
    {Ω : ℂ → ℂ → ℂ}
    (hΩ_meas : ∀ Z ∈ ball (0 : ℂ) 1,
      AEStronglyMeasurable (fun θ ↦ Ω (circleMap 0 1 θ) Z) volume)
    {r₀ c_glob c_loc β_top : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < mathcalR0 X / 4)
    (hβ_top_nn : 0 ≤ β_top) (hβ_top_lt : β_top < 1)
    {γ γ' : Fin m → ℝ} (hγ_pos : ∀ j, 0 < γ j) (hγ'_nn : ∀ j, 0 ≤ γ' j)
    (hγγ'_lt : ∀ j, γ j + γ' j < 1)
    {ω₁ ω₁' : ℝ → ℝ} (hω₁_pos : ∀ η > 0, 0 < ω₁ η)
    (hω₁'_pos : ∀ η > 0, 0 < ω₁' η) (hω₁'_mono : MonotoneOn ω₁' (Ioi 0))
    (hω₁'_int : IntervalIntegrable (fun η ↦ ω₁' η / η) volume 0 2)
    (hω₁'_dini : ∃ C_d > 0, ∀ ε ∈ Ioo 0 (r₀ / 2), ∫ η in (0 : ℝ)..ε, ω₁' η / η ≤ C_d * ω₁' ε)
    (h_glob : ∀ Z ∈ closedBall (0 : ℂ) 1 \ cornerSet X, ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      S ≠ Z → ‖Ω S Z‖ ≤ (c_glob / (mathcalR X S) ^ β_top) *
        min (cornerModulus X r₀ ω₁ ω₁' Z ‖S - Z‖ /
          cornerModulus X r₀ ω₁ ω₁' Z (mathcalR X Z / 2)) 1)
    (h_loc_pt : ∀ j : Fin m,
      ∀ S ∈ closedDiskAt (sphere (0 : ℂ) 1) (mathcalR0 X / 2) (X j) \ cornerSet X,
      ∀ Z ∈ closedDiskAt (closedBall (0 : ℂ) 1) r₀ (X j) \ cornerSet X, S ≠ Z →
        ‖Ω S Z‖ ≤ c_loc * ((max (mathcalR X S) (mathcalR X Z)) ^ (γ' j) /
          (mathcalR X S) ^ (γ j + γ' j)) *
          min (cornerModulus X r₀ ω₁ ω₁' Z ‖S - Z‖ /
            cornerModulus X r₀ ω₁ ω₁' Z (mathcalR X Z / 2)) 1)
    (h_loc_diff : ∀ j : Fin m, ∀ Z₀ ∈ closedDiskAt (sphere (0 : ℂ) 1) r₀ (X j) \ {X j},
      ∀ Z ∈ closedDiskAt (closedBall (0 : ℂ) 1) (mathcalR X Z₀ / 4) Z₀,
      ∀ S ∈ closedDiskAt (sphere (0 : ℂ) 1) (mathcalR X Z₀ / 2) Z₀,
      2 * ‖Z - Z₀‖ ≤ ‖S - Z₀‖ →
        ‖Ω S Z - Ω S Z₀‖ ≤ c_loc * (1 / (mathcalR X Z₀) ^ (γ j)) * (‖Z - Z₀‖ / ‖S - Z₀‖)) :
    ∃ C ≥ 0, ∀ j : Fin m, ∀ Z ∈ closedDiskAt (ball (0 : ℂ) 1) (r₀ / 4) (X j),
      CircleIntegrable (fun S ↦ Ω S Z / (S - Z)) 0 1 ∧
        ‖cauchyCircleIntegral Ω Z‖ ≤ C / (mathcalR X Z) ^ (γ j) := by
  let r₀' : ℝ := r₀ / 2
  have hr₀'_pos : 0 < r₀' := half_pos hr₀_pos
  have hr₀'_lt : r₀' < mathcalR0 X / 4 := by dsimp [r₀']; linarith
  have hR₀_pos : 0 < mathcalR0 X := mathcalR0_pos hX_inj
  have hR₀_le2 : mathcalR0 X ≤ 2 := mathcalR0_le_two hX
  have hr₀_le_half : r₀ ≤ 1 / 2 := by linarith
  have hc_loc_nn : 0 ≤ c_loc := by
    let j₀ : Fin m := ⟨0, hm⟩
    let Z₀ : ℂ := (1 - r₀') • X j₀
    have hX_norm : ‖X j₀‖ = 1 := mem_sphere_zero_iff_norm.mp (hX j₀)
    have hr₀'_lt1 : r₀' < 1 := by linarith
    have hZ₀_mem : Z₀ ∈ closedDiskAt (closedBall (0 : ℂ) 1) r₀ (X j₀) \ cornerSet X := by
      refine ⟨⟨?_, ?_⟩, fun ⟨k, hk⟩ ↦ ?_⟩
      · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith), hX_norm, mul_one]
        linarith
      · rw [show Z₀ - X j₀ = (-r₀') • X j₀ by simp [Z₀, Complex.real_smul]; ring,
          norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hr₀'_pos, hX_norm, mul_one]
        dsimp [r₀']; linarith
      · have h1 := mem_sphere_zero_iff_norm.mp (hX k)
        rw [hk, norm_smul, Real.norm_of_nonneg (by linarith), hX_norm, mul_one] at h1
        linarith
    let t₀ : ℝ := min (r₀ / 2) 1
    have ht₀_pos : 0 < t₀ := lt_min (half_pos hr₀_pos) zero_lt_one
    have ht₀_le1 : t₀ ≤ 1 := min_le_right _ _
    let θ₀ : ℝ := (X j₀).arg
    have hθ₀ : circleMap 0 1 θ₀ = X j₀ := by
      simpa [circleMap_zero, hX_norm] using Complex.norm_mul_exp_arg_mul_I (X j₀)
    let S₀ : ℂ := circleMap 0 1 (θ₀ + t₀)
    have hS₀_sph : S₀ ∈ sphere (0 : ℂ) 1 := circleMap_mem_sphere 0 zero_le_one _
    have hS₀_up : ‖S₀ - X j₀‖ ≤ t₀ := by
      rw [← hθ₀]
      simpa [dist_eq_norm, Real.dist_eq, add_sub_cancel_left, abs_of_pos ht₀_pos] using
        (lipschitzWith_circleMap 0 1).dist_le_mul (θ₀ + t₀) θ₀
    have hS₀_low : (2 / Real.pi) * t₀ ≤ ‖S₀ - X j₀‖ := by
      rw [← hθ₀]
      dsimp only [S₀]
      rw [circleMap_zero, circleMap_zero, Complex.ofReal_one, one_mul, one_mul,
        show Complex.exp (((θ₀ + t₀ : ℝ) : ℂ) * Complex.I) -
          Complex.exp ((θ₀ : ℝ) * Complex.I) =
          Complex.exp ((θ₀ : ℝ) * Complex.I) *
            (Complex.exp ((t₀ : ℂ) * Complex.I) - 1) by
          rw [Complex.ofReal_add, add_mul, Complex.exp_add]; ring,
        norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_eq_sqrt_sq_add_sq,
        Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re,
        Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.one_im, sub_zero]
      have hcos : Real.cos t₀ = 1 - 2 * Real.sin (t₀ / 2) ^ 2 := by
        have h2 := Real.cos_two_mul' (t₀ / 2); rw [show 2 * (t₀ / 2) = t₀ by ring] at h2
        linarith [Real.cos_sq_add_sin_sq (t₀ / 2)]
      have hsin : Real.sin t₀ = 2 * Real.sin (t₀ / 2) * Real.cos (t₀ / 2) := by
        simpa [show 2 * (t₀ / 2) = t₀ by ring] using Real.sin_two_mul (t₀ / 2)
      rw [show (Real.cos t₀ - 1) ^ 2 + Real.sin t₀ ^ 2 = (2 * Real.sin (t₀ / 2)) ^ 2 by
          rw [hcos, hsin]; nlinarith [Real.cos_sq_add_sin_sq (t₀ / 2)],
        Real.sqrt_sq (mul_nonneg zero_le_two (Real.sin_nonneg_of_nonneg_of_le_pi
          (by positivity) (by linarith [Real.pi_gt_three])))]
      linarith [Real.mul_le_sin (by positivity : 0 ≤ t₀ / 2)
        (by linarith [Real.pi_gt_three] : t₀ / 2 ≤ Real.pi / 2)]
    have hS₀_pos : 0 < ‖S₀ - X j₀‖ := lt_of_lt_of_le (by positivity) hS₀_low
    have hS₀_le_R0 : ‖S₀ - X j₀‖ ≤ mathcalR0 X / 2 :=
      hS₀_up.trans ((min_le_left _ _).trans (by linarith))
    have hS₀_not : S₀ ∉ cornerSet X := fun ⟨k, hk⟩ ↦ by
      rcases eq_or_ne k j₀ with rfl | hkj
      · rw [hk, sub_self, norm_zero] at hS₀_pos; exact lt_irrefl 0 hS₀_pos
      · have hdist := mathcalR0_le_dist X hkj.symm; rw [hk, norm_sub_rev] at hdist; linarith
    have hS₀_ne : S₀ ≠ Z₀ := fun heq ↦ by
      have h1 := mem_sphere_zero_iff_norm.mp hS₀_sph
      rw [heq, norm_smul, Real.norm_of_nonneg (by linarith), hX_norm, mul_one] at h1
      linarith
    have hbd := h_loc_pt j₀ S₀ ⟨⟨hS₀_sph, hS₀_le_R0⟩, hS₀_not⟩ Z₀ hZ₀_mem hS₀_ne
    have hRS₀ : 0 < mathcalR X S₀ := (mathcalR_pos_iff hm S₀).mpr hS₀_not
    have hRZ₀ : 0 < mathcalR X Z₀ := (mathcalR_pos_iff hm Z₀).mpr hZ₀_mem.2
    have hcmZ₀ : 0 < cornerModulus X r₀ ω₁ ω₁' Z₀ (mathcalR X Z₀ / 2) := by
      rw [cornerModulus_apply]; split_ifs
      · exact hω₁'_pos _ (half_pos hRZ₀)
      · exact add_pos (hω₁_pos _ (half_pos hRZ₀)) (hω₁'_pos _ (half_pos hRZ₀))
    have hcmSZ₀ : 0 < cornerModulus X r₀ ω₁ ω₁' Z₀ ‖S₀ - Z₀‖ := by
      have hpos : 0 < ‖S₀ - Z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hS₀_ne)
      rw [cornerModulus_apply]; split_ifs
      · exact hω₁'_pos _ hpos
      · exact add_pos (hω₁_pos _ hpos) (hω₁'_pos _ hpos)
    have hmin_pos : 0 < min (cornerModulus X r₀ ω₁ ω₁' Z₀ ‖S₀ - Z₀‖ /
        cornerModulus X r₀ ω₁ ω₁' Z₀ (mathcalR X Z₀ / 2)) 1 :=
      lt_min (div_pos hcmSZ₀ hcmZ₀) zero_lt_one
    have hfac_pos : 0 < ((max (mathcalR X S₀) (mathcalR X Z₀)) ^ (γ' j₀) /
        (mathcalR X S₀) ^ (γ j₀ + γ' j₀)) * min (cornerModulus X r₀ ω₁ ω₁' Z₀ ‖S₀ - Z₀‖ /
        cornerModulus X r₀ ω₁ ω₁' Z₀ (mathcalR X Z₀ / 2)) 1 :=
      mul_pos (div_pos (Real.rpow_pos_of_pos (lt_max_of_lt_left hRS₀) _)
        (Real.rpow_pos_of_pos hRS₀ _)) hmin_pos
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hbd.trans_eq (by ring))) hfac_pos
  have hc_glob_nn : 0 ≤ c_glob := by
    let j₀ : Fin m := ⟨0, hm⟩
    let Z₀ : ℂ := (1 - r₀') • X j₀
    have hX_norm : ‖X j₀‖ = 1 := mem_sphere_zero_iff_norm.mp (hX j₀)
    have hZ₀_mem : Z₀ ∈ closedBall (0 : ℂ) 1 \ cornerSet X := by
      refine ⟨mem_closedBall_zero_iff.mpr ?_, fun ⟨k, hk⟩ ↦ ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (by linarith), hX_norm, mul_one]; linarith
      · have h1 := mem_sphere_zero_iff_norm.mp (hX k)
        rw [hk, norm_smul, Real.norm_of_nonneg (by linarith), hX_norm, mul_one] at h1; linarith
    obtain ⟨S₀, hS₀⟩ := sphere_sdiff_cornerSet_nonempty X
    have hS₀_ne : S₀ ≠ Z₀ := fun heq ↦ by
      have h1 := mem_sphere_zero_iff_norm.mp hS₀.1
      rw [heq, norm_smul, Real.norm_of_nonneg (by linarith), hX_norm, mul_one] at h1; linarith
    have hbd := h_glob Z₀ hZ₀_mem S₀ hS₀ hS₀_ne
    have hRS₀ : 0 < mathcalR X S₀ := (mathcalR_pos_iff hm S₀).mpr hS₀.2
    have hRZ₀ : 0 < mathcalR X Z₀ := (mathcalR_pos_iff hm Z₀).mpr hZ₀_mem.2
    have hcmZ₀ : 0 < cornerModulus X r₀ ω₁ ω₁' Z₀ (mathcalR X Z₀ / 2) := by
      rw [cornerModulus_apply]; split_ifs
      · exact hω₁'_pos _ (half_pos hRZ₀)
      · exact add_pos (hω₁_pos _ (half_pos hRZ₀)) (hω₁'_pos _ (half_pos hRZ₀))
    have hcmSZ₀ : 0 < cornerModulus X r₀ ω₁ ω₁' Z₀ ‖S₀ - Z₀‖ := by
      have hpos : 0 < ‖S₀ - Z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hS₀_ne)
      rw [cornerModulus_apply]; split_ifs
      · exact hω₁'_pos _ hpos
      · exact add_pos (hω₁_pos _ hpos) (hω₁'_pos _ hpos)
    have hmin_pos : 0 < min (cornerModulus X r₀ ω₁ ω₁' Z₀ ‖S₀ - Z₀‖ /
        cornerModulus X r₀ ω₁ ω₁' Z₀ (mathcalR X Z₀ / 2)) 1 :=
      lt_min (div_pos hcmSZ₀ hcmZ₀) zero_lt_one
    have hbd' : 0 ≤ c_glob * (min (cornerModulus X r₀ ω₁ ω₁' Z₀ ‖S₀ - Z₀‖ /
        cornerModulus X r₀ ω₁ ω₁' Z₀ (mathcalR X Z₀ / 2)) 1 / (mathcalR X S₀) ^ β_top) :=
      (norm_nonneg _).trans (hbd.trans_eq (by ring))
    exact nonneg_of_mul_nonneg_left hbd'
      (div_pos hmin_pos (Real.rpow_pos_of_pos hRS₀ _))
  let ω₁'' : ℝ → ℝ := fun η ↦ if 0 < η then ω₁' η else 0
  have hω₁''_pos : ∀ η > 0, 0 < ω₁'' η := fun η hη ↦ by simp [ω₁'', hη, hω₁'_pos η hη]
  have hω₁''_mono : MonotoneOn ω₁'' (Ioi 0) := fun x hx y hy hxy ↦ by
    simp [ω₁'', hx.out, hy.out, hω₁'_mono hx hy hxy]
  have hω₁''_int : IntervalIntegrable (fun η ↦ ω₁'' η / η) volume 0 2 :=
    hω₁'_int.congr fun η hη ↦ by rw [uIoc_of_le (by norm_num)] at hη; simp [ω₁'', hη.1]
  have hω₁''_dini' :
      ∃ C_d > 0, ∀ ε ∈ Ioo 0 (r₀' / 2), ∫ η in (0 : ℝ)..ε, ω₁'' η / η ≤ C_d * ω₁'' ε := by
    obtain ⟨C_d, hCd, hd⟩ := hω₁'_dini
    refine ⟨C_d, hCd, fun ε hε ↦ ?_⟩
    have heq : ∫ η in (0 : ℝ)..ε, ω₁'' η / η = ∫ η in (0 : ℝ)..ε, ω₁' η / η :=
      intervalIntegral.integral_congr fun η hη ↦ by
        rw [uIcc_of_le hε.1.le] at hη
        by_cases h0 : η = 0
        · simp [h0]
        · have hpos : 0 < η := lt_of_le_of_ne hη.1 (Ne.symm h0)
          simp [ω₁'', hpos]
    rw [heq]; dsimp only [ω₁'']; rw [ite_eq_left hε.1]
    exact hd ε ⟨hε.1, hε.2.trans (by dsimp [r₀']; linarith)⟩
  let Ω_near : Fin m → ℂ → ℂ → ℂ := fun j₀ S Z ↦
    if ‖S - X j₀‖ ≤ mathcalR0 X / 2 ∧ ‖Z - X j₀‖ ≤ (3 / 4 : ℝ) * r₀ then zeroDiag Ω S Z else 0
  have h_near_all : ∀ j₀ : Fin m, ∃ C ≥ 0, ∀ Z ∈ closedDiskAt (ball (0 : ℂ) 1) (r₀' / 2) (X j₀),
      CircleIntegrable (fun S ↦ Ω_near j₀ S Z / (S - Z)) 0 1 ∧
      ‖∮ S in C(0, 1), Ω_near j₀ S Z / (S - Z)‖ ≤ C / (mathcalR X Z) ^ (γ j₀) := by
    intro j₀
    have hΩj_meas : ∀ Z ∈ ball (0 : ℂ) 1,
        AEStronglyMeasurable (fun θ ↦ Ω_near j₀ (circleMap 0 1 θ) Z) volume := by
      intro Z hZ
      have hz_m := aestronglyMeasurable_zeroDiag_circleMap (hΩ_meas Z hZ)
      by_cases hZ_in : ‖Z - X j₀‖ ≤ (3 / 4 : ℝ) * r₀
      · let A : Set ℝ := {θ : ℝ | ‖circleMap 0 1 θ - X j₀‖ ≤ mathcalR0 X / 2}
        have hset : MeasurableSet A :=
          (isClosed_le ((continuous_circleMap 0 1).sub continuous_const).norm
            continuous_const).measurableSet
        refine (hz_m.indicator hset).congr (ae_of_all _ fun θ ↦ ?_)
        by_cases hcond : ‖circleMap 0 1 θ - X j₀‖ ≤ mathcalR0 X / 2
        · have hmem : θ ∈ A := hcond
          rw [Set.indicator_of_mem hmem]
          dsimp only [Ω_near]; rw [ite_eq_left ⟨hcond, hZ_in⟩]
        · have hnot : θ ∉ A := hcond
          rw [Set.indicator_of_notMem hnot]
          dsimp only [Ω_near]; rw [ite_eq_right fun h ↦ hcond h.1]
      · refine (aestronglyMeasurable_const (b := (0 : ℂ))).congr (ae_of_all _ fun θ ↦ ?_)
        dsimp only [Ω_near]; rw [ite_eq_right fun h ↦ hZ_in h.2]
    have hΩj_dom : ∀ j : Fin m, ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X,
        ∀ Z ∈ closedDiskAt (ball (0 : ℂ) 1) r₀' (X j),
        ‖Ω_near j₀ S Z‖ ≤ c_loc * ((max (mathcalR X S) (mathcalR X Z)) ^ (γ' j) /
          (mathcalR X S) ^ (γ j + γ' j)) := by
      intro j S hS Z hZ
      have hZ_not : Z ∉ cornerSet X := fun ⟨k, hk⟩ ↦ by
        have hk1 : ‖Z‖ = 1 := by rw [← hk]; exact mem_sphere_zero_iff_norm.mp (hX k)
        linarith [mem_ball_zero_iff.mp hZ.1]
      have hSZ : S ≠ Z :=
        ne_of_mem_of_not_mem hS.1 (Set.disjoint_right.mp Metric.sphere_disjoint_ball hZ.1)
      have hRS_pos : 0 < mathcalR X S := (mathcalR_pos_iff hm S).mpr hS.2
      have hrhs_nn : 0 ≤ c_loc * ((max (mathcalR X S) (mathcalR X Z)) ^ (γ' j) /
          (mathcalR X S) ^ (γ j + γ' j)) :=
        mul_nonneg hc_loc_nn (div_nonneg (Real.rpow_nonneg
          (le_max_of_le_left (mathcalR_nonneg X S)) _) (Real.rpow_nonneg hRS_pos.le _))
      dsimp only [Ω_near]
      split_ifs with hcond
      · have hjj : j = j₀ := by
          by_contra hne
          have hdist := mathcalR0_le_dist X hne
          have htri : ‖X j - X j₀‖ ≤ ‖Z - X j‖ + ‖Z - X j₀‖ := by
            rw [show X j - X j₀ = (Z - X j₀) - (Z - X j) by ring, add_comm]; exact norm_sub_le _ _
          linarith [hZ.2, hcond.2]
        subst hjj
        rw [zeroDiag_of_ne Ω hSZ]
        have hZ_mem : Z ∈ closedDiskAt (closedBall (0 : ℂ) 1) r₀ (X j) \ cornerSet X :=
          ⟨⟨ball_subset_closedBall hZ.1, hZ.2.trans (half_le_self hr₀_pos.le)⟩, hZ_not⟩
        exact (h_loc_pt j S ⟨⟨hS.1, hcond.1⟩, hS.2⟩ Z hZ_mem hSZ).trans
          (mul_le_of_le_one_right hrhs_nn (min_le_right _ _))
      · simpa only [norm_zero] using hrhs_nn
    have hΩj_bdry : ∀ j : Fin m, ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X,
        ∀ T ∈ closedDiskAt (sphere (0 : ℂ) 1) r₀' (X j) \ {X j},
        ‖Ω_near j₀ S T‖ ≤ c_loc * ((max (mathcalR X S) (mathcalR X T)) ^ (γ' j) /
          (mathcalR X S) ^ (γ j + γ' j)) * min (ω₁'' ‖S - T‖ / ω₁'' (mathcalR X T / 2)) 1 := by
      intro j S hS T hT
      have hRT_eq := mathcalR_eq_norm_sub_of_lt
        (show ‖T - X j‖ < mathcalR0 X / 2 by linarith [hT.1.2])
      have hT_not : T ∉ cornerSet X := fun ⟨k, hk⟩ ↦ by
        rcases eq_or_ne k j with rfl | hkj
        · exact hT.2 hk.symm
        · have := hRT_eq.2 k hkj; rw [hk, sub_self, norm_zero] at this; linarith
      have hRT_pos : 0 < mathcalR X T := hRT_eq.1 ▸ norm_pos_iff.mpr (sub_ne_zero.mpr hT.2)
      have hRS_pos : 0 < mathcalR X S := (mathcalR_pos_iff hm S).mpr hS.2
      have hRT_le : mathcalR X T ≤ r₀ / 2 := hRT_eq.1 ▸ hT.1.2
      have hrhs_base_nn : 0 ≤ c_loc * ((max (mathcalR X S) (mathcalR X T)) ^ (γ' j) /
          (mathcalR X S) ^ (γ j + γ' j)) :=
        mul_nonneg hc_loc_nn (div_nonneg (Real.rpow_nonneg
          (le_max_of_le_left (mathcalR_nonneg X S)) _) (Real.rpow_nonneg hRS_pos.le _))
      by_cases hST : S = T
      · subst hST
        have hmin_nn : 0 ≤ min (ω₁'' ‖S - S‖ / ω₁'' (mathcalR X S / 2)) 1 := by
          simp [ω₁'']
        dsimp only [Ω_near]; split_ifs
        · rw [zeroDiag_self, norm_zero]; exact mul_nonneg hrhs_base_nn hmin_nn
        · rw [norm_zero]; exact mul_nonneg hrhs_base_nn hmin_nn
      · have hST_pos : 0 < ‖S - T‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hST)
        have hmin_nn : 0 ≤ min (ω₁'' ‖S - T‖ / ω₁'' (mathcalR X T / 2)) 1 :=
          le_min (div_nonneg (hω₁''_pos _ hST_pos).le (hω₁''_pos _ (half_pos hRT_pos)).le)
            zero_le_one
        have hcm_eq : cornerModulus X r₀ ω₁ ω₁' T ‖S - T‖ /
            cornerModulus X r₀ ω₁ ω₁' T (mathcalR X T / 2) =
            ω₁'' ‖S - T‖ / ω₁'' (mathcalR X T / 2) := by
          rw [cornerModulus_of_le _ _ _ _ hRT_le, cornerModulus_of_le _ _ _ _ hRT_le]
          simp [ω₁'', hST_pos, half_pos hRT_pos]
        dsimp only [Ω_near]; split_ifs with hcond
        · have hjj : j = j₀ := by
            by_contra hne
            have := hRT_eq.2 j₀ (Ne.symm hne); linarith [hcond.2]
          subst hjj
          rw [zeroDiag_of_ne Ω hST]
          have hT_mem : T ∈ closedDiskAt (closedBall (0 : ℂ) 1) r₀ (X j) \ cornerSet X :=
            ⟨⟨sphere_subset_closedBall hT.1.1, hT.1.2.trans (half_le_self hr₀_pos.le)⟩, hT_not⟩
          have hpt := h_loc_pt j S ⟨⟨hS.1, hcond.1⟩, hS.2⟩ T hT_mem hST
          rwa [hcm_eq] at hpt
        · rw [norm_zero]; exact mul_nonneg hrhs_base_nn hmin_nn
    have hΩj_diff : ∀ j : Fin m, ∀ Z₀ ∈ closedDiskAt (sphere (0 : ℂ) 1) r₀' (X j) \ {X j},
        ∀ Z ∈ closedDiskAt (closedBall (0 : ℂ) 1) (mathcalR X Z₀ / 4) Z₀,
        ∀ S ∈ closedDiskAt (sphere (0 : ℂ) 1) (mathcalR X Z₀ / 2) Z₀,
        2 * ‖Z - Z₀‖ ≤ ‖S - Z₀‖ →
          ‖Ω_near j₀ S Z - Ω_near j₀ S Z₀‖ ≤
            c_loc * (1 / (mathcalR X Z₀) ^ (γ j)) * (‖Z - Z₀‖ / ‖S - Z₀‖) := by
      intro j Z₀ hZ₀ Z hZ S hS h2
      have hRZ₀ := mathcalR_eq_norm_sub_of_lt
        (show ‖Z₀ - X j‖ < mathcalR0 X / 2 by linarith [hZ₀.1.2])
      have hRZ₀_pos : 0 < mathcalR X Z₀ := hRZ₀.1 ▸ norm_pos_iff.mpr (sub_ne_zero.mpr hZ₀.2)
      have hrhs_nn : 0 ≤ c_loc * (1 / (mathcalR X Z₀) ^ (γ j)) * (‖Z - Z₀‖ / ‖S - Z₀‖) :=
        mul_nonneg (mul_nonneg hc_loc_nn (div_nonneg zero_le_one
          (Real.rpow_nonneg hRZ₀_pos.le _))) (div_nonneg (norm_nonneg _) (norm_nonneg _))
      by_cases hj_eq : j = j₀
      · subst hj_eq
        have hZ₀_cond : ‖Z₀ - X j‖ ≤ (3 / 4 : ℝ) * r₀ := by
          have := hZ₀.1.2; dsimp [r₀'] at this; linarith
        have hZ_cond : ‖Z - X j‖ ≤ (3 / 4 : ℝ) * r₀ := by
          have htri : ‖Z - X j‖ ≤ ‖Z - Z₀‖ + ‖Z₀ - X j‖ := by
            rw [show Z - X j = (Z - Z₀) + (Z₀ - X j) by ring]; exact norm_add_le _ _
          have hZ_le : ‖Z - Z₀‖ ≤ r₀' / 4 := by linarith [hZ.2, hRZ₀.1, hZ₀.1.2]
          have hZ₀_half : ‖Z₀ - X j‖ ≤ r₀ / 2 := hZ₀.1.2
          have hZ_q : ‖Z - Z₀‖ ≤ r₀ / 8 := by dsimp [r₀'] at hZ_le; linarith
          linarith
        have hS_cond : ‖S - X j‖ ≤ mathcalR0 X / 2 := by
          have htri : ‖S - X j‖ ≤ ‖S - Z₀‖ + ‖Z₀ - X j‖ := by
            rw [show S - X j = (S - Z₀) + (Z₀ - X j) by ring]; exact norm_add_le _ _
          have hS_le : ‖S - Z₀‖ ≤ r₀' / 2 := by linarith [hS.2, hRZ₀.1, hZ₀.1.2]
          have hZ₀_half : ‖Z₀ - X j‖ ≤ r₀ / 2 := hZ₀.1.2
          have hS_q : ‖S - Z₀‖ ≤ r₀ / 4 := by dsimp [r₀'] at hS_le; linarith
          linarith
        have hZ₀_r₀ : Z₀ ∈ closedDiskAt (sphere (0 : ℂ) 1) r₀ (X j) \ {X j} :=
          ⟨⟨hZ₀.1.1, hZ₀.1.2.trans (half_le_self hr₀_pos.le)⟩, hZ₀.2⟩
        by_cases hSZ₀ : S = Z₀
        · have hZZ₀ : Z = Z₀ := by
            rw [hSZ₀, sub_self, norm_zero] at h2
            exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith [norm_nonneg (Z - Z₀)]))
          subst hSZ₀; subst hZZ₀; simp
        · have hSZ : S ≠ Z := sub_ne_zero.mp (norm_pos_iff.mp (by
            have htri := norm_add_le (S - Z) (Z - Z₀)
            rw [show (S - Z) + (Z - Z₀) = S - Z₀ by ring] at htri
            have hpos : 0 < ‖S - Z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hSZ₀)
            linarith))
          simp only [Ω_near, hS_cond, hZ_cond, hZ₀_cond, and_self, ↓reduceIte,
            zeroDiag_of_ne Ω hSZ, zeroDiag_of_ne Ω hSZ₀]
          exact h_loc_diff j Z₀ hZ₀_r₀ Z hZ S hS h2
      · have hZ₀_not : ¬ (‖Z₀ - X j₀‖ ≤ (3 / 4 : ℝ) * r₀) := by
          have hdist := mathcalR0_le_dist X hj_eq
          have htri : ‖X j - X j₀‖ ≤ ‖Z₀ - X j‖ + ‖Z₀ - X j₀‖ := by
            rw [show X j - X j₀ = (Z₀ - X j₀) - (Z₀ - X j) by ring, add_comm]; exact norm_sub_le _ _
          have hZ₀_half : ‖Z₀ - X j‖ ≤ r₀ / 2 := hZ₀.1.2
          linarith
        have hZ_not : ¬ (‖Z - X j₀‖ ≤ (3 / 4 : ℝ) * r₀) := by
          have hdist := mathcalR0_le_dist X hj_eq
          have htri1 : ‖X j - X j₀‖ ≤ ‖Z - X j‖ + ‖Z - X j₀‖ := by
            rw [show X j - X j₀ = (Z - X j₀) - (Z - X j) by ring, add_comm]; exact norm_sub_le _ _
          have htri2 : ‖Z - X j‖ ≤ ‖Z - Z₀‖ + ‖Z₀ - X j‖ := by
            rw [show Z - X j = (Z - Z₀) + (Z₀ - X j) by ring]; exact norm_add_le _ _
          have hZ_le : ‖Z - Z₀‖ ≤ r₀ / 8 := by
            have := hZ.2; rw [hRZ₀.1] at this; have := hZ₀.1.2; dsimp [r₀'] at this; linarith
          have hZ₀_half : ‖Z₀ - X j‖ ≤ r₀ / 2 := hZ₀.1.2
          linarith
        simp only [Ω_near, hZ_not, hZ₀_not, and_false, ↓reduceIte, sub_self, norm_zero]
        simpa only [one_div] using hrhs_nn
    obtain ⟨C, hC_nn, hC⟩ := exists_bound_circleIntegral_near_corner_general hm hX hΩj_meas
      hr₀'_pos hr₀'_lt hγ_pos hγ'_nn hγγ'_lt hω₁''_pos hω₁''_mono hω₁''_int hω₁''_dini'
      hΩj_dom hΩj_bdry hΩj_diff
    exact ⟨C, hC_nn, fun Z hZ ↦ hC j₀ Z hZ⟩
  choose C_near hCn_nn hCn using h_near_all
  have hsum_ci := circleIntegrable_sum_rpow_neg hX hβ_top_nn hβ_top_lt
  let I_sum : ℝ := ∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ k : Fin m, ‖circleMap 0 1 θ - X k‖ ^ (-β_top)
  have hI_nn : 0 ≤ I_sum := intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  let C_far_j : Fin m → ℝ := fun j ↦ (4 / mathcalR0 X) * c_glob * I_sum * (r₀ / 4) ^ (γ j)
  have hCf_nn : ∀ j, 0 ≤ C_far_j j := fun j ↦ by
    dsimp [C_far_j]; positivity
  let C_tot : ℝ := (2 * Real.pi)⁻¹ * (∑ j : Fin m, (C_near j + C_far_j j))
  have hCtot_nn : 0 ≤ C_tot :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ add_nonneg (hCn_nn j) (hCf_nn j))
  refine ⟨C_tot, hCtot_nn, fun j Z hZ ↦ ?_⟩
  have hZ_ball : Z ∈ ball (0 : ℂ) 1 := hZ.1
  have hZ_r0 : ‖Z - X j‖ ≤ r₀ / 4 := hZ.2
  have hZ_r0' : ‖Z - X j‖ ≤ (3 / 4 : ℝ) * r₀ := by linarith
  have hZ_not : Z ∉ cornerSet X := fun ⟨k, hk⟩ ↦ by
    have hk1 : ‖Z‖ = 1 := by rw [← hk]; exact mem_sphere_zero_iff_norm.mp (hX k)
    linarith [mem_ball_zero_iff.mp hZ_ball]
  have hZ_near : Z ∈ closedDiskAt (ball (0 : ℂ) 1) (r₀' / 2) (X j) :=
    ⟨hZ_ball, by dsimp [r₀']; linarith⟩
  have hRZ_eq : mathcalR X Z = ‖Z - X j‖ :=
    (mathcalR_eq_norm_sub_of_lt (by linarith : ‖Z - X j‖ < mathcalR0 X / 2)).1
  have hRZ_pos : 0 < mathcalR X Z := (mathcalR_pos_iff hm Z).mpr hZ_not
  obtain ⟨hci_near, hbd_near⟩ := hCn j Z hZ_near
  let Ω_far_j : ℂ → ℂ := fun S ↦ if mathcalR0 X / 2 < ‖S - X j‖ then zeroDiag Ω S Z else 0
  have hfar_meas : AEStronglyMeasurable (fun θ ↦ Ω_far_j (circleMap 0 1 θ) / (circleMap 0 1 θ - Z))
      volume := by
    have hz_m := aestronglyMeasurable_zeroDiag_circleMap (hΩ_meas Z hZ_ball)
    have hden_m : AEStronglyMeasurable (fun θ ↦ circleMap 0 1 θ - Z) volume :=
      ((continuous_circleMap 0 1).sub continuous_const).aestronglyMeasurable
    have hq_m : AEStronglyMeasurable (fun θ ↦ zeroDiag Ω (circleMap 0 1 θ) Z /
        (circleMap 0 1 θ - Z)) volume :=
      (hz_m.aemeasurable.div hden_m.aemeasurable).aestronglyMeasurable
    let B : Set ℝ := {θ : ℝ | mathcalR0 X / 2 < ‖circleMap 0 1 θ - X j‖}
    have hset : MeasurableSet B :=
      (isOpen_lt continuous_const
        ((continuous_circleMap 0 1).sub continuous_const).norm).measurableSet
    refine (hq_m.indicator hset).congr (ae_of_all _ fun θ ↦ ?_)
    by_cases hcond : mathcalR0 X / 2 < ‖circleMap 0 1 θ - X j‖
    · have hmem : θ ∈ B := hcond
      rw [Set.indicator_of_mem hmem]
      dsimp only [Ω_far_j]; rw [ite_eq_left hcond]
    · have hnot : θ ∉ B := hcond
      rw [Set.indicator_of_notMem hnot]
      dsimp only [Ω_far_j]; rw [ite_eq_right hcond, zero_div]
  have hmaj_far : CircleIntegrable (fun S ↦ ((4 / mathcalR0 X) * c_glob) *
      ∑ k : Fin m, ‖S - X k‖ ^ (-β_top)) 0 1 := hsum_ci.1.const_mul _
  have hae_far : ∀ᵐ θ ∂volume,
      ‖Ω_far_j (circleMap 0 1 θ) / (circleMap 0 1 θ - Z)‖ ≤
        ((4 / mathcalR0 X) * c_glob) * ∑ k : Fin m, ‖circleMap 0 1 θ - X k‖ ^ (-β_top) := by
    filter_upwards [ae_circleMap_notMem_cornerSet X] with θ hθ
    set S := circleMap 0 1 θ
    have hS_sph : S ∈ sphere (0 : ℂ) 1 := circleMap_mem_sphere 0 zero_le_one θ
    have hS_mem : S ∈ sphere (0 : ℂ) 1 \ cornerSet X := ⟨hS_sph, hθ⟩
    have hSZ : S ≠ Z :=
      ne_of_mem_of_not_mem hS_sph (Set.disjoint_right.mp Metric.sphere_disjoint_ball hZ_ball)
    have hsum_nn : 0 ≤ ∑ k : Fin m, ‖S - X k‖ ^ (-β_top) :=
      Finset.sum_nonneg (s := Finset.univ) fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    dsimp only [Ω_far_j]
    split_ifs with hgt
    · have hSZ_lb : mathcalR0 X / 4 ≤ ‖S - Z‖ := by
        have htri : ‖S - X j‖ ≤ ‖S - Z‖ + ‖Z - X j‖ := by
          rw [show S - X j = (S - Z) + (Z - X j) by ring]; exact norm_add_le _ _
        linarith
      rw [zeroDiag_of_ne Ω hSZ, norm_div]
      have hgl := h_glob Z ⟨ball_subset_closedBall hZ_ball, hZ_not⟩ S hS_mem hSZ
      have hRS_pos : 0 < mathcalR X S := (mathcalR_pos_iff hm S).mpr hθ
      have hmin_le1 : min (cornerModulus X r₀ ω₁ ω₁' Z ‖S - Z‖ /
          cornerModulus X r₀ ω₁ ω₁' Z (mathcalR X Z / 2)) 1 ≤ 1 := min_le_right _ _
      have hω_nn : 0 ≤ c_glob / (mathcalR X S) ^ β_top :=
        div_nonneg hc_glob_nn (Real.rpow_nonneg hRS_pos.le _)
      have hR_le_sum : (mathcalR X S) ^ (-β_top) ≤ ∑ k : Fin m, ‖S - X k‖ ^ (-β_top) :=
        mathcalR_rpow_neg_le_sum hm S
      have hbd_S : ‖Ω S Z‖ ≤ c_glob * ∑ k : Fin m, ‖S - X k‖ ^ (-β_top) := by
        calc ‖Ω S Z‖ ≤ (c_glob / (mathcalR X S) ^ β_top) * 1 :=
              hgl.trans (mul_le_mul_of_nonneg_left hmin_le1 hω_nn)
          _ = c_glob * (mathcalR X S) ^ (-β_top) := by
              rw [mul_one, Real.rpow_neg hRS_pos.le, div_eq_mul_inv]
          _ ≤ c_glob * ∑ k : Fin m, ‖S - X k‖ ^ (-β_top) :=
              mul_le_mul_of_nonneg_left hR_le_sum hc_glob_nn
      calc ‖Ω S Z‖ / ‖S - Z‖
          ≤ (c_glob * ∑ k : Fin m, ‖S - X k‖ ^ (-β_top)) / (mathcalR0 X / 4) :=
            div_le_div₀ (by positivity) hbd_S (by positivity) hSZ_lb
        _ = ((4 / mathcalR0 X) * c_glob) * ∑ k : Fin m, ‖S - X k‖ ^ (-β_top) := by ring
    · rw [zero_div, norm_zero]
      exact mul_nonneg (by positivity) hsum_nn
  have hci_far : CircleIntegrable (fun S ↦ Ω_far_j S / (S - Z)) 0 1 :=
    circleIntegrable_of_norm_bound hfar_meas hmaj_far hae_far
  have hsplit : (fun S ↦ Ω S Z / (S - Z)) =
      fun S ↦ Ω_near j S Z / (S - Z) + Ω_far_j S / (S - Z) := by
    ext S; dsimp only [Ω_near, Ω_far_j]
    by_cases hS : ‖S - X j‖ ≤ mathcalR0 X / 2
    · have hnot : ¬ (mathcalR0 X / 2 < ‖S - X j‖) := not_lt.mpr hS
      rw [ite_eq_left ⟨hS, hZ_r0'⟩, ite_eq_right hnot, zero_div, add_zero, zeroDiag_div_sub]
    · have hgt : mathcalR0 X / 2 < ‖S - X j‖ := lt_of_not_ge hS
      rw [ite_eq_right (fun h ↦ hS h.1), ite_eq_left hgt, zero_div, zero_add, zeroDiag_div_sub]
  have hci_tot : CircleIntegrable (fun S ↦ Ω S Z / (S - Z)) 0 1 :=
    hsplit ▸ hci_near.fun_add hci_far
  refine ⟨hci_tot, ?_⟩
  have hbd_far_raw :
      ‖∮ S in C(0, 1), Ω_far_j S / (S - Z)‖ ≤ (4 / mathcalR0 X) * c_glob * I_sum := by
    calc ‖∮ S in C(0, 1), Ω_far_j S / (S - Z)‖
        ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ((4 / mathcalR0 X) * c_glob) * ∑ k : Fin m, ‖circleMap 0 1 θ - X k‖ ^ (-β_top) :=
          norm_circleIntegral_le_of_ae_bound hci_far hmaj_far hae_far
      _ = (4 / mathcalR0 X) * c_glob * I_sum := by
          rw [intervalIntegral.integral_const_mul, mul_assoc]
  have hbd_far : ‖∮ S in C(0, 1), Ω_far_j S / (S - Z)‖ ≤ C_far_j j / (mathcalR X Z) ^ (γ j) := by
    have hrpow_le : (mathcalR X Z) ^ (γ j) ≤ (r₀ / 4) ^ (γ j) :=
      Real.rpow_le_rpow hRZ_pos.le (hRZ_eq ▸ hZ_r0) (hγ_pos j).le
    have hR_pos_pow : 0 < (mathcalR X Z) ^ (γ j) := Real.rpow_pos_of_pos hRZ_pos (γ j)
    calc ‖∮ S in C(0, 1), Ω_far_j S / (S - Z)‖
        ≤ (4 / mathcalR0 X) * c_glob * I_sum := hbd_far_raw
      _ ≤ ((4 / mathcalR0 X) * c_glob * I_sum) * ((r₀ / 4) ^ (γ j) / (mathcalR X Z) ^ (γ j)) :=
          le_mul_of_one_le_right (by positivity) ((one_le_div hR_pos_pow).mpr hrpow_le)
      _ = C_far_j j / (mathcalR X Z) ^ (γ j) := by dsimp [C_far_j]; ring
  have hbd_sum : ‖∮ S in C(0, 1), Ω S Z / (S - Z)‖ ≤
      (C_near j + C_far_j j) / (mathcalR X Z) ^ (γ j) := by
    rw [hsplit, circleIntegral.integral_add hci_near hci_far]
    calc ‖(∮ S in C(0, 1), Ω_near j S Z / (S - Z)) + ∮ S in C(0, 1), Ω_far_j S / (S - Z)‖
        ≤ ‖∮ S in C(0, 1), Ω_near j S Z / (S - Z)‖ +
            ‖∮ S in C(0, 1), Ω_far_j S / (S - Z)‖ := norm_add_le _ _
      _ ≤ C_near j / (mathcalR X Z) ^ (γ j) + C_far_j j / (mathcalR X Z) ^ (γ j) :=
          add_le_add hbd_near hbd_far
      _ = (C_near j + C_far_j j) / (mathcalR X Z) ^ (γ j) := by ring
  have hsingle : C_near j + C_far_j j ≤ ∑ k : Fin m, (C_near k + C_far_j k) :=
    Finset.single_le_sum (f := fun k ↦ C_near k + C_far_j k)
      (fun k _ ↦ add_nonneg (hCn_nn k) (hCf_nn k)) (Finset.mem_univ j)
  rw [cauchyCircleIntegral_apply, norm_smul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  calc (2 * Real.pi)⁻¹ * ‖∮ S in C(0, 1), Ω S Z / (S - Z)‖
      ≤ (2 * Real.pi)⁻¹ * ((C_near j + C_far_j j) / (mathcalR X Z) ^ (γ j)) :=
        mul_le_mul_of_nonneg_left hbd_sum (by positivity)
    _ ≤ (2 * Real.pi)⁻¹ * ((∑ k : Fin m, (C_near k + C_far_j k)) / (mathcalR X Z) ^ (γ j)) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hsingle (Real.rpow_nonneg hRZ_pos.le _)) (by positivity)
    _ = C_tot / (mathcalR X Z) ^ (γ j) := by dsimp [C_tot]; ring

/-- **Lemma 10 (`\label{BikhIntToInequaliS}`, parts 1 and 2 for `Ω₁`)**: under conditions (a)–(c)
of Lemma 10, `kernelOmega1` satisfies both the global bounds (`β_top`, `β₀`, `cornerModulus`) and
local corner bounds (`γ`, `γ'`, `ω₁'`) near every `X j`. -/
theorem lemma10_kernelOmega1_bounds {m : ℕ} (hm : 0 < m)
    {X : Fin m → ℂ} (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1) (hX_inj : Function.Injective X)
    {σ σ'Γ : ℂ → ℂ} {β α : Fin m → ℝ} {r₀ c₁ c₂ : ℝ} {ω₁ ω₁' : ℝ → ℝ}
    (hσ_cont : ContinuousOn σ (closedBall (0 : ℂ) 1))
    (hσ_diff : DifferentiableOn ℂ σ (ball (0 : ℂ) 1))
    (hσ_inj : Set.InjOn σ (closedBall (0 : ℂ) 1))
    (hσ'Γ_deriv : ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      HasDerivWithinAt σ (σ'Γ T) (sphere (0 : ℂ) 1 \ cornerSet X) T)
    (hσ'Γ_cont : ContinuousOn σ'Γ (sphere (0 : ℂ) 1 \ cornerSet X))
    (hσ'Γ_ne : ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X, σ'Γ T ≠ 0)
    (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < mathcalR0 X / 4) (hβ : ∀ j, β j ∈ Ioc (-1 : ℝ) 1)
    (h_deriv_bound : ∀ Z ∈ closedBall (0 : ℂ) 1 \ cornerSet X,
      ‖Complex.derivExt σ σ'Γ Z‖ ≤ c₁ * ∏ j, ‖Z - X j‖ ^ (β j))
    (hc₂ : 0 < c₂)
    (h_loc_low : ∀ j : Fin m, ∀ Z ∈ closedDiskAt (closedBall (0 : ℂ) 1) r₀ (X j) \ cornerSet X,
      ∀ S ∈ closedDiskAt (sphere (0 : ℂ) 1) (2 * r₀) (X j) \ cornerSet X, S ≠ Z →
        c₂ * (‖S - X j‖ + ‖Z - X j‖) ^ (β j) ≤ ‖conformalQuot σ S Z‖)
    (hω₁_pos : ∀ η > 0, 0 < ω₁ η) (hω₁_mono : MonotoneOn ω₁ (Ioi 0))
    (hω₁_sub : IsSubadditiveOnPos ω₁) (hω₁'_pos : ∀ η > 0, 0 < ω₁' η)
    (hω₁'_mono : MonotoneOn ω₁' (Ioi 0)) (hω₁'_sub : IsSubadditiveOnPos ω₁')
    (h_mod_near : NearModBound X σ σ'Γ β r₀ c₁ ω₁')
    (h_mod_far : FarModBound X σ σ'Γ β r₀ c₁ ω₁)
    (hα_pos : ∀ j, 0 < α j) (hα_lt : ∀ j, α j < if β j < 0 then 1 else 1 / (β j + 1))
    {φ : ℂ → ℝ} (hφ : SatisfiesCornerProductBound (σ '' ball (0 : ℂ) 1) (fun j ↦ σ (X j)) α φ) :
    let γ := lemma10Gamma β α
    let γ' := lemma10GammaPrime β
    let β_top := lemma10BetaTop hm β α
    let β₀ := lemma10BetaZero hm β
    let ψ := pullbackDensity φ σ
    IsInClassK X γ ψ ∧
      (∃ C_glob ≥ 0,
        (∀ Z ∈ closedBall (0 : ℂ) 1 \ cornerSet X, ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X,
          S ≠ Z → ‖kernelOmega1 ψ σ σ'Γ S Z‖ ≤ (C_glob / (mathcalR X S) ^ β_top) *
            min (cornerModulus X r₀ ω₁ ω₁' Z ‖S - Z‖ /
              cornerModulus X r₀ ω₁ ω₁' Z (mathcalR X Z / 2)) 1) ∧
        (∀ Z₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X,
          ∀ Z ∈ closedBall (0 : ℂ) 1 \ cornerSet X, ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X,
          2 * ‖Z - Z₀‖ ≤ ‖S - Z₀‖ → S ≠ Z₀ →
          ‖kernelOmega1 ψ σ σ'Γ S Z - kernelOmega1 ψ σ σ'Γ S Z₀‖ ≤
            (C_glob / ((mathcalR X S) ^ β_top * (mathcalR X Z₀) ^ β₀)) *
              min (cornerModulus X r₀ ω₁ ω₁' Z₀ ‖S - Z₀‖ /
                cornerModulus X r₀ ω₁ ω₁' Z₀ (mathcalR X Z₀ / 2)) 1 *
              (‖Z - Z₀‖ / ‖S - Z₀‖))) ∧
      (∃ C_loc ≥ 0,
        (∀ j : Fin m, ∀ S ∈ closedDiskAt (sphere (0 : ℂ) 1) (mathcalR0 X / 2) (X j) \ cornerSet X,
          ∀ Z ∈ closedDiskAt (closedBall (0 : ℂ) 1) r₀ (X j) \ cornerSet X, S ≠ Z →
          ‖kernelOmega1 ψ σ σ'Γ S Z‖ ≤
            C_loc * ((max (mathcalR X S) (mathcalR X Z)) ^ (γ' j) /
              (mathcalR X S) ^ (γ j + γ' j)) *
              min (cornerModulus X r₀ ω₁ ω₁' Z ‖S - Z‖ /
                cornerModulus X r₀ ω₁ ω₁' Z (mathcalR X Z / 2)) 1) ∧
        (∀ j : Fin m, ∀ Z₀ ∈ closedDiskAt (sphere (0 : ℂ) 1) r₀ (X j) \ {X j},
          ∀ Z ∈ closedDiskAt (closedBall (0 : ℂ) 1) (mathcalR X Z₀ / 4) Z₀,
          ∀ S ∈ closedDiskAt (sphere (0 : ℂ) 1) (mathcalR X Z₀ / 2) Z₀,
          2 * ‖Z - Z₀‖ ≤ ‖S - Z₀‖ →
          ‖kernelOmega1 ψ σ σ'Γ S Z - kernelOmega1 ψ σ σ'Γ S Z₀‖ ≤
            C_loc * (1 / (mathcalR X Z₀) ^ (γ j)) * (‖Z - Z₀‖ / ‖S - Z₀‖))) := by
  intro γ γ' β_top β₀ ψ
  have hpb := pullbackDensity_isInClassK_of_satisfiesCornerProductBound hX hσ_cont hσ_diff hσ_inj
    hσ'Γ_deriv hσ'Γ_cont hσ'Γ_ne hr₀_pos hr₀_lt hc₂ h_loc_low hβ hα_pos hα_lt hφ
  obtain ⟨_, _, _, hψ_K⟩ := hpb
  obtain ⟨hγ_pos, _, _, _, _, _, _, _, htop_le, hzero_le, _⟩ :=
    lemma10_exponent_props hm hβ hα_pos hα_lt
  obtain ⟨_, _, c_ψ, _, hψ_bd⟩ := (isInClassK_iff X γ ψ).mp hψ_K
  have hγ_nn : ∀ k, 0 ≤ γ k := fun k ↦ (hγ_pos k).le
  have hglob := exists_bound_kernelOmega1_global (ψ := ψ) hm hX hX_inj hσ_cont hσ_diff hσ_inj
    hσ'Γ_deriv hσ'Γ_cont hσ'Γ_ne hr₀_pos hr₀_lt hβ h_deriv_bound hc₂ h_loc_low hω₁_pos hω₁_mono
    hω₁_sub hω₁'_pos hω₁'_mono hω₁'_sub h_mod_near h_mod_far hγ_nn htop_le hzero_le hψ_bd
  have hloc := exists_bound_kernelOmega1_local (ψ := ψ) hm hX hX_inj hσ_cont hσ_diff hσ_inj
    hσ'Γ_deriv hσ'Γ_cont hσ'Γ_ne hr₀_pos hr₀_lt hβ h_deriv_bound hc₂ h_loc_low hω₁_pos hω₁_mono
    hω₁_sub hω₁'_pos hω₁'_mono hω₁'_sub h_mod_near h_mod_far hγ_nn hψ_bd
  exact ⟨hψ_K, hglob, hloc⟩

/-- **Lemma 10 (`\label{BikhIntToInequaliS}`, parts 1 and 2 for `Ω₂` and `Ω₂,reg`)**: under
conditions (a)–(c) of Lemma 10, `kernelOmega2` satisfies the boundary modulus and two-point
difference bounds on `sphere 0 1 \ cornerSet X`, and `kernelOmega2Reg` satisfies both the
global and local interior-and-boundary bounds. -/
theorem lemma10_kernelOmega2_and_reg_bounds {m : ℕ} (hm : 0 < m)
    {X : Fin m → ℂ} (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1) (hX_inj : Function.Injective X)
    {σ σ'Γ : ℂ → ℂ} {β α : Fin m → ℝ} {r₀ c₁ c₂ : ℝ} {ω₁ ω₁' : ℝ → ℝ}
    (hσ_cont : ContinuousOn σ (closedBall (0 : ℂ) 1))
    (hσ_diff : DifferentiableOn ℂ σ (ball (0 : ℂ) 1))
    (hσ_inj : Set.InjOn σ (closedBall (0 : ℂ) 1))
    (hσ'Γ_deriv : ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      HasDerivWithinAt σ (σ'Γ T) (sphere (0 : ℂ) 1 \ cornerSet X) T)
    (hσ'Γ_cont : ContinuousOn σ'Γ (sphere (0 : ℂ) 1 \ cornerSet X))
    (hσ'Γ_ne : ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X, σ'Γ T ≠ 0)
    (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < mathcalR0 X / 4) (hβ : ∀ j, β j ∈ Ioc (-1 : ℝ) 1)
    (h_deriv_bound : ∀ Z ∈ closedBall (0 : ℂ) 1 \ cornerSet X,
      ‖Complex.derivExt σ σ'Γ Z‖ ≤ c₁ * ∏ j, ‖Z - X j‖ ^ (β j))
    (hc₂ : 0 < c₂)
    (h_loc_low : ∀ j : Fin m, ∀ Z ∈ closedDiskAt (closedBall (0 : ℂ) 1) r₀ (X j) \ cornerSet X,
      ∀ S ∈ closedDiskAt (sphere (0 : ℂ) 1) (2 * r₀) (X j) \ cornerSet X, S ≠ Z →
        c₂ * (‖S - X j‖ + ‖Z - X j‖) ^ (β j) ≤ ‖conformalQuot σ S Z‖)
    (hω₁_pos : ∀ η > 0, 0 < ω₁ η) (hω₁_mono : MonotoneOn ω₁ (Ioi 0))
    (hω₁_sub : IsSubadditiveOnPos ω₁) (hω₁'_pos : ∀ η > 0, 0 < ω₁' η)
    (hω₁'_mono : MonotoneOn ω₁' (Ioi 0)) (hω₁'_sub : IsSubadditiveOnPos ω₁')
    (h_mod_near : NearModBound X σ σ'Γ β r₀ c₁ ω₁')
    (h_mod_far : FarModBound X σ σ'Γ β r₀ c₁ ω₁)
    (hα_pos : ∀ j, 0 < α j) (hα_lt : ∀ j, α j < if β j < 0 then 1 else 1 / (β j + 1))
    {φ : ℂ → ℝ} (hφ : SatisfiesCornerProductBound (σ '' ball (0 : ℂ) 1) (fun j ↦ σ (X j)) α φ) :
    let γ := lemma10Gamma β α
    let γ' := lemma10GammaPrime β
    let β_top := lemma10BetaTop hm β α
    let β₀ := lemma10BetaZero hm β
    let ψ := pullbackDensity φ σ
    (∃ C_bdry ≥ 0,
      (∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X, ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X, S ≠ T →
        ‖kernelOmega2 ψ σ σ'Γ S T‖ ≤ (C_bdry / (mathcalR X S) ^ β_top) *
          min (cornerModulus X r₀ ω₁ ω₁' T ‖S - T‖ /
            cornerModulus X r₀ ω₁ ω₁' T (mathcalR X T / 2)) 1) ∧
      (∀ Z₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X,
        ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X, ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X,
        2 * ‖T - Z₀‖ ≤ ‖S - Z₀‖ → S ≠ Z₀ →
        ‖kernelOmega2 ψ σ σ'Γ S T - kernelOmega2 ψ σ σ'Γ S Z₀‖ ≤
          (C_bdry / ((mathcalR X S) ^ β_top * (mathcalR X Z₀) ^ β₀)) *
            min (cornerModulus X r₀ ω₁ ω₁' Z₀ ‖S - Z₀‖ /
              cornerModulus X r₀ ω₁ ω₁' Z₀ (mathcalR X Z₀ / 2)) 1 *
            (‖T - Z₀‖ / ‖S - Z₀‖))) ∧
      (∃ C_glob ≥ 0,
        (∀ Z ∈ closedBall (0 : ℂ) 1 \ cornerSet X, ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X,
          S ≠ Z → ‖kernelOmega2Reg ψ σ σ'Γ S Z‖ ≤ (C_glob / (mathcalR X S) ^ β_top) *
            min (cornerModulus X r₀ ω₁ ω₁' Z ‖S - Z‖ /
              cornerModulus X r₀ ω₁ ω₁' Z (mathcalR X Z / 2)) 1) ∧
        (∀ Z₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X,
          ∀ Z ∈ closedBall (0 : ℂ) 1 \ cornerSet X, ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X,
          2 * ‖Z - Z₀‖ ≤ ‖S - Z₀‖ → S ≠ Z₀ →
          ‖kernelOmega2Reg ψ σ σ'Γ S Z - kernelOmega2Reg ψ σ σ'Γ S Z₀‖ ≤
            (C_glob / ((mathcalR X S) ^ β_top * (mathcalR X Z₀) ^ β₀)) *
              min (cornerModulus X r₀ ω₁ ω₁' Z₀ ‖S - Z₀‖ /
                cornerModulus X r₀ ω₁ ω₁' Z₀ (mathcalR X Z₀ / 2)) 1 *
              (‖Z - Z₀‖ / ‖S - Z₀‖))) ∧
      (∃ C_loc ≥ 0,
        (∀ j : Fin m, ∀ S ∈ closedDiskAt (sphere (0 : ℂ) 1) (mathcalR0 X / 2) (X j) \ cornerSet X,
          ∀ Z ∈ closedDiskAt (closedBall (0 : ℂ) 1) r₀ (X j) \ cornerSet X, S ≠ Z →
          ‖kernelOmega2Reg ψ σ σ'Γ S Z‖ ≤
            C_loc * ((max (mathcalR X S) (mathcalR X Z)) ^ (γ' j) /
              (mathcalR X S) ^ (γ j + γ' j)) *
              min (cornerModulus X r₀ ω₁ ω₁' Z ‖S - Z‖ /
                cornerModulus X r₀ ω₁ ω₁' Z (mathcalR X Z / 2)) 1) ∧
        (∀ j : Fin m, ∀ Z₀ ∈ closedDiskAt (sphere (0 : ℂ) 1) r₀ (X j) \ {X j},
          ∀ Z ∈ closedDiskAt (closedBall (0 : ℂ) 1) (mathcalR X Z₀ / 4) Z₀,
          ∀ S ∈ closedDiskAt (sphere (0 : ℂ) 1) (mathcalR X Z₀ / 2) Z₀,
          2 * ‖Z - Z₀‖ ≤ ‖S - Z₀‖ →
          ‖kernelOmega2Reg ψ σ σ'Γ S Z - kernelOmega2Reg ψ σ σ'Γ S Z₀‖ ≤
            C_loc * (1 / (mathcalR X Z₀) ^ (γ j)) * (‖Z - Z₀‖ / ‖S - Z₀‖))) := by
  intro γ γ' β_top β₀ ψ
  have hpb := pullbackDensity_isInClassK_of_satisfiesCornerProductBound hX hσ_cont hσ_diff hσ_inj
    hσ'Γ_deriv hσ'Γ_cont hσ'Γ_ne hr₀_pos hr₀_lt hc₂ h_loc_low hβ hα_pos hα_lt hφ
  obtain ⟨_, _, _, hψ_K⟩ := hpb
  obtain ⟨hγ_pos, _, _, _, _, _, _, _, htop_le, hzero_le, _⟩ :=
    lemma10_exponent_props hm hβ hα_pos hα_lt
  obtain ⟨_, _, c_ψ, _, hψ_bd⟩ := (isInClassK_iff X γ ψ).mp hψ_K
  have hγ_nn : ∀ k, 0 ≤ γ k := fun k ↦ (hγ_pos k).le
  have hbdry := exists_bound_kernelOmega2_bdry (ψ := ψ) hm hX hX_inj hσ_cont hσ_diff hσ_inj
    hσ'Γ_deriv hσ'Γ_cont hσ'Γ_ne hr₀_pos hr₀_lt hβ h_deriv_bound hc₂ h_loc_low hω₁_pos hω₁_mono
    hω₁_sub hω₁'_pos hω₁'_mono hω₁'_sub h_mod_near h_mod_far hγ_nn htop_le hzero_le hψ_bd
  have hglob := exists_bound_kernelOmega2Reg_global (ψ := ψ) hm hX hX_inj hσ_cont hσ_diff hσ_inj
    hσ'Γ_deriv hσ'Γ_cont hσ'Γ_ne hr₀_pos hr₀_lt hβ h_deriv_bound hc₂ h_loc_low hω₁_pos hω₁_mono
    hω₁_sub hω₁'_pos hω₁'_mono hω₁'_sub h_mod_near h_mod_far hγ_nn htop_le hzero_le hψ_bd
  have hloc := exists_bound_kernelOmega2Reg_local (ψ := ψ) hm hX hX_inj hσ_cont hσ_diff hσ_inj
    hσ'Γ_deriv hσ'Γ_cont hσ'Γ_ne hr₀_pos hr₀_lt hβ h_deriv_bound hc₂ h_loc_low hω₁_pos hω₁_mono
    hω₁_sub hω₁'_pos hω₁'_mono hω₁'_sub h_mod_near h_mod_far hγ_nn hψ_bd
  exact ⟨hbdry, hglob, hloc⟩

end Lemma10

end Papers.arxiv_2504_17351
