module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takumi Fujiyama, Yoshihiro Kanno,
   "Second-order cone programming for distributionally robust compliance optimization of trusses
   considering input distribution uncertainty", arXiv:2504.01678,
   https://arxiv.org/abs/2504.01678, DOI: https://doi.org/10.1007/s11081-025-10049-2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_01678.PhiDivergence

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# KDE Distribution Uncertainty Set and Slater Strong Duality

This module formalizes the KDE distributionally uncertainty set from Section 2.1 and the Slater
strong duality reduction from Section 2.2 of Fujiyama and Kanno (`arXiv:2504.01678`) under
standard Lean axioms:

- `kdeDistributionSet`: the set `\mathcal{P}_{\mathcal{W}_\phi^\tau}` of weighted KDE
  probability measures (`\eqref{KDE-based DUS}`, `2.tex:57`), together with
  `sSup_expectation_kdeDistributionSet_eq` (`\eqref{Main}` = `\eqref{Main_weight}`,
  `2.tex:60-69`).
- `exists_droDual_eq_max`: Section 2.2 Slater strong duality (`2.tex:99-116`) via geometric
  Hahn–Banach separation, proving attainment of the dual optimum over `\lambda \ge 0`,
  `\eta \in \mathbb{R}`.
- `sSup_weightUncertaintySet_eq_iInf_droDualObj` (`\eqref{one-step}`, `2.tex:120-123`),
  `sSup_weightUncertaintySet_eq_iInf_droDualSlackObj` (`2.tex:140-144`), and the epigraph
  equivalence `forall_weightUncertaintySet_sum_mul_le_iff`.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_01678

open MeasureTheory Filter Set BigOperators ProbabilityTheory
open scoped Topology

/-! ### Section 2.1: KDE Distribution Uncertainty Set and Expectation Equivalence -/

section KDEDistributionSet

/-- Distributionally uncertainty set `P_{W_φ^τ}` of weighted KDE probability measures
(`2.tex:57`, `\eqref{KDE-based DUS}`). -/
def kdeDistributionSet {n : ℕ} (k : ℝ → ℝ) (h : ℝ) (φ : ℝ → EReal) (w₀ : Fin n → ℝ) (τ : ℝ)
    (c : Fin n → ℝ) : Set (Measure ℝ) :=
  (fun w ↦ weightedKDEMeasure k h w c) '' weightUncertaintySet φ w₀ τ

/-- Unfolding formula for `kdeDistributionSet`. -/
lemma kdeDistributionSet_def {n : ℕ} (k : ℝ → ℝ) (h : ℝ) (φ : ℝ → EReal) (w₀ : Fin n → ℝ)
    (τ : ℝ) (c : Fin n → ℝ) :
    kdeDistributionSet k h φ w₀ τ c =
      (fun w ↦ weightedKDEMeasure k h w c) '' weightUncertaintySet φ w₀ τ := by
  rfl

/-- Membership characterization for `kdeDistributionSet`. -/
@[simp, grind =]
lemma mem_kdeDistributionSet_iff {n : ℕ} (k : ℝ → ℝ) (h : ℝ) (φ : ℝ → EReal) (w₀ : Fin n → ℝ)
    (τ : ℝ) (c : Fin n → ℝ) (P : Measure ℝ) :
    P ∈ kdeDistributionSet k h φ w₀ τ c ↔
      ∃ w ∈ weightUncertaintySet φ w₀ τ, weightedKDEMeasure k h w c = P := by
  exact Iff.rfl

/-- Every measure in `kdeDistributionSet` is a Borel probability measure under `IsPaperKernel k`
and `0 < h`. -/
theorem isProbabilityMeasure_of_mem_kdeDistributionSet {n : ℕ} {k : ℝ → ℝ} (hk : IsPaperKernel k)
    {h : ℝ} (hh : 0 < h) {φ : ℝ → EReal} {w₀ : Fin n → ℝ} {τ : ℝ} {c : Fin n → ℝ}
    {P : Measure ℝ} (hP : P ∈ kdeDistributionSet k h φ w₀ τ c) :
    IsProbabilityMeasure P := by
  obtain ⟨w, hw, rfl⟩ := (mem_kdeDistributionSet_iff k h φ w₀ τ c P).mp hP
  exact isProbabilityMeasure_weightedKDEMeasure hk hh
    ((mem_weightUncertaintySet_iff φ w₀ τ w).mp hw).1 c

/-- Equivalence of worst-case expectations over the KDE distributionally uncertainty set
`\eqref{Main}` and the weight uncertainty set `\eqref{Main_weight}` (`2.tex:60-69`). -/
theorem sSup_expectation_kdeDistributionSet_eq {n : ℕ} {k : ℝ → ℝ} (hk : IsPaperKernel k)
    {h : ℝ} (hh : 0 < h) (φ : ℝ → EReal) (w₀ : Fin n → ℝ) (τ : ℝ) (c : Fin n → ℝ) :
    sSup ((fun P ↦ ∫ y, y ∂P) '' kdeDistributionSet k h φ w₀ τ c) =
      sSup ((fun w ↦ ∑ i, w i * c i) '' weightUncertaintySet φ w₀ τ) := by
  rw [kdeDistributionSet_def, Set.image_image]
  exact sSup_expectation_weightedKDEMeasure_eq hk hh
    (fun _ hw ↦ ((mem_weightUncertaintySet_iff φ w₀ τ _).mp hw).1) c

end KDEDistributionSet

/-! ### Section 2.2: Slater Strong Duality and Single-Stage Reduction -/

section SlaterDuality

private lemma mem_weightUncertaintySet_ne_top {n : ℕ} {φ : ℝ → EReal} (hφ : IsDivGenerator φ)
    {w₀ : Fin n → ℝ} (hw₀_pos : ∀ i, 0 < w₀ i) {τ : ℝ} {w : Fin n → ℝ}
    (hw : w ∈ weightUncertaintySet φ w₀ τ) (i : Fin n) : φ (w i / w₀ i) ≠ ⊤ := by
  have hle := ((mem_weightUncertaintySet_iff φ w₀ τ w).mp hw).2
  rw [phiDivergenceVec_apply] at hle
  obtain ⟨r, hr⟩ := eq_coe_of_sum_le_coe
    (fun j ↦ phiPerspective_ne_bot hφ (w j) (hw₀_pos j).le) hle i
  intro htop
  rw [phiPerspective_of_pos _ _ (hw₀_pos i), htop, EReal.coe_mul_top_of_pos (hw₀_pos i)] at hr
  exact EReal.coe_ne_top r hr.symm

private lemma isDivGenerator_convex_toReal_pair {φ : ℝ → EReal} (hφ : IsDivGenerator φ)
    {x y a b : ℝ} (hx : φ x ≠ ⊤) (hy : φ y ≠ ⊤) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    φ (a * x + b * y) ≠ ⊤ ∧
      (φ (a * x + b * y)).toReal ≤ a * (φ x).toReal + b * (φ y).toReal := by
  have hep := hφ.convex_epigraph
    (show (x, (φ x).toReal) ∈ _ from (EReal.coe_toReal hx (hφ.ne_bot x)).symm.le)
    (show (y, (φ y).toReal) ∈ _ from (EReal.coe_toReal hy (hφ.ne_bot y)).symm.le)
    ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul] at hep
  have hntop : φ (a * x + b * y) ≠ ⊤ := (hep.trans_lt (EReal.coe_lt_top _)).ne
  refine ⟨hntop, ?_⟩
  rwa [(EReal.coe_toReal hntop (hφ.ne_bot _)).symm, EReal.coe_le_coe_iff] at hep

private lemma droDualObj_zero_eq_of_conjugate_eq {n : ℕ} {φ : ℝ → EReal} {w₀ : Fin n → ℝ}
    (hw₀ : IsProbDist w₀) (τ : ℝ) (c : Fin n → ℝ) (eta : ℝ)
    (hconj : ∀ i, conjugatePerspective φ 0 (c i - eta) = ((c i - eta : ℝ) : EReal)) :
    droDualObj φ w₀ τ c 0 eta = ((∑ i, w₀ i * c i : ℝ) : EReal) := by
  rw [droDualObj_apply]
  have hterm : ∀ i, (w₀ i : EReal) * conjugatePerspective φ 0 (c i - eta) =
      ((w₀ i * (c i - eta) : ℝ) : EReal) := fun i ↦ by
    rw [hconj i, ← EReal.coe_mul]
  simp_rw [hterm, ← coe_sum_eq_sum_coe, ← EReal.coe_add]
  congr 1
  have hsum : ∑ i, w₀ i * (c i - eta) = ∑ i, w₀ i * c i - (∑ i, w₀ i) * eta := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [hsum, hw₀.sum_eq_one, one_mul, mul_zero, zero_add]
  ring

private lemma exists_droDual_eq_max_of_forall_lt_one_eq_top {n : ℕ} {φ : ℝ → EReal}
    (hφ : IsDivGenerator φ) (hleft : ∀ t < (1 : ℝ), φ t = ⊤) {w₀ : Fin n → ℝ}
    (hw₀ : IsProbDist w₀) (hw₀_pos : ∀ i, 0 < w₀ i) {τ : ℝ} (hτ : 0 < τ) (c : Fin n → ℝ) :
    ∃ (lam eta : ℝ), 0 ≤ lam ∧
      ((sSup ((fun w ↦ ∑ i, w i * c i) '' weightUncertaintySet φ w₀ τ) : ℝ) : EReal) =
        droDualObj φ w₀ τ c lam eta := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hsum := hw₀.sum_eq_one
    rw [hempty, Finset.sum_empty] at hsum
    norm_num at hsum
  have hw_eq : ∀ w ∈ weightUncertaintySet φ w₀ τ, w = w₀ := fun w hwW ↦ by
    have hwP : IsProbDist w := ((mem_weightUncertaintySet_iff φ w₀ τ w).mp hwW).1
    have hle : ∀ i, w₀ i ≤ w i := fun i ↦ by
      have hntop := mem_weightUncertaintySet_ne_top hφ hw₀_pos hwW i
      have hge1 : 1 ≤ w i / w₀ i := le_of_not_gt fun hlt ↦ hntop (hleft _ hlt)
      exact (one_le_div (hw₀_pos i)).mp hge1
    ext i
    by_contra hne'
    have hlt := Finset.sum_lt_sum (fun j _ ↦ hle j)
      ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hle i) (Ne.symm hne')⟩
    linarith [hw₀.sum_eq_one, hwP.sum_eq_one]
  have hS_eq : sSup ((fun w ↦ ∑ i, w i * c i) '' weightUncertaintySet φ w₀ τ) =
      ∑ i, w₀ i * c i := by
    refine le_antisymm ?_ ?_
    · refine csSup_le (Set.image_nonempty.mpr
        ⟨w₀, mem_weightUncertaintySet_self hφ.map_one hw₀ hτ.le⟩) ?_
      rintro _ ⟨w, hwW, rfl⟩
      rw [hw_eq w hwW]
    · exact le_csSup ⟨∑ i, w₀ i * c i, by rintro _ ⟨w, hwW, rfl⟩; rw [hw_eq w hwW]⟩
        ⟨w₀, mem_weightUncertaintySet_self hφ.map_one hw₀ hτ.le, rfl⟩
  let eta : ℝ := Finset.univ.sup' hne c
  refine ⟨0, eta, le_rfl, ?_⟩
  rw [hS_eq, droDualObj_zero_eq_of_conjugate_eq hw₀ τ c eta]
  intro i
  rw [conjugatePerspective_zero]
  refine le_antisymm (iSup_le fun t ↦ ?_) ?_
  · have ht1 : 1 ≤ t.1 := le_of_not_gt fun hlt ↦ t.2.2 (hleft t.1 hlt)
    have hci : c i - eta ≤ 0 := sub_nonpos.mpr (Finset.le_sup' c (Finset.mem_univ i))
    have hle : t.1 * (c i - eta) ≤ c i - eta :=
      (mul_le_mul_of_nonpos_right ht1 hci).trans_eq (one_mul _)
    exact EReal.coe_le_coe_iff.mpr hle
  · have h1 : (1 : ℝ) ∈ {t : ℝ | 0 ≤ t ∧ φ t ≠ ⊤} :=
      ⟨zero_le_one, by rw [hφ.map_one]; exact EReal.zero_ne_top⟩
    simpa only [one_mul] using le_iSup
      (fun t : {t : ℝ // 0 ≤ t ∧ φ t ≠ ⊤} ↦ ((t.1 * (c i - eta) : ℝ) : EReal)) ⟨1, h1⟩

private lemma exists_droDual_eq_max_of_forall_gt_one_eq_top {n : ℕ} {φ : ℝ → EReal}
    (hφ : IsDivGenerator φ) (hright : ∀ t > (1 : ℝ), φ t = ⊤) {w₀ : Fin n → ℝ}
    (hw₀ : IsProbDist w₀) (hw₀_pos : ∀ i, 0 < w₀ i) {τ : ℝ} (hτ : 0 < τ) (c : Fin n → ℝ) :
    ∃ (lam eta : ℝ), 0 ≤ lam ∧
      ((sSup ((fun w ↦ ∑ i, w i * c i) '' weightUncertaintySet φ w₀ τ) : ℝ) : EReal) =
        droDualObj φ w₀ τ c lam eta := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hsum := hw₀.sum_eq_one
    rw [hempty, Finset.sum_empty] at hsum
    norm_num at hsum
  have hw_eq : ∀ w ∈ weightUncertaintySet φ w₀ τ, w = w₀ := fun w hwW ↦ by
    have hwP : IsProbDist w := ((mem_weightUncertaintySet_iff φ w₀ τ w).mp hwW).1
    have hle : ∀ i, w i ≤ w₀ i := fun i ↦ by
      have hntop := mem_weightUncertaintySet_ne_top hφ hw₀_pos hwW i
      have hle1 : w i / w₀ i ≤ 1 := le_of_not_gt fun hgt ↦ hntop (hright _ hgt)
      exact (div_le_one (hw₀_pos i)).mp hle1
    ext i
    by_contra hne'
    have hlt := Finset.sum_lt_sum (fun j _ ↦ hle j)
      ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hle i) hne'⟩
    linarith [hw₀.sum_eq_one, hwP.sum_eq_one]
  have hS_eq : sSup ((fun w ↦ ∑ i, w i * c i) '' weightUncertaintySet φ w₀ τ) =
      ∑ i, w₀ i * c i := by
    refine le_antisymm ?_ ?_
    · refine csSup_le (Set.image_nonempty.mpr
        ⟨w₀, mem_weightUncertaintySet_self hφ.map_one hw₀ hτ.le⟩) ?_
      rintro _ ⟨w, hwW, rfl⟩
      rw [hw_eq w hwW]
    · exact le_csSup ⟨∑ i, w₀ i * c i, by rintro _ ⟨w, hwW, rfl⟩; rw [hw_eq w hwW]⟩
        ⟨w₀, mem_weightUncertaintySet_self hφ.map_one hw₀ hτ.le, rfl⟩
  let eta : ℝ := Finset.univ.inf' hne c
  refine ⟨0, eta, le_rfl, ?_⟩
  rw [hS_eq, droDualObj_zero_eq_of_conjugate_eq hw₀ τ c eta]
  intro i
  rw [conjugatePerspective_zero]
  refine le_antisymm (iSup_le fun t ↦ ?_) ?_
  · have ht1 : t.1 ≤ 1 := le_of_not_gt fun hgt ↦ t.2.2 (hright t.1 hgt)
    have hci : 0 ≤ c i - eta := sub_nonneg.mpr (Finset.inf'_le c (Finset.mem_univ i))
    have hle : t.1 * (c i - eta) ≤ c i - eta :=
      (mul_le_mul_of_nonneg_right ht1 hci).trans_eq (one_mul _)
    exact EReal.coe_le_coe_iff.mpr hle
  · have h1 : (1 : ℝ) ∈ {t : ℝ | 0 ≤ t ∧ φ t ≠ ⊤} :=
      ⟨zero_le_one, by rw [hφ.map_one]; exact EReal.zero_ne_top⟩
    simpa only [one_mul] using le_iSup
      (fun t : {t : ℝ // 0 ≤ t ∧ φ t ≠ ⊤} ↦ ((t.1 * (c i - eta) : ℝ) : EReal)) ⟨1, h1⟩

/-- Section 2.2 Slater strong duality (`2.tex:99-116`, `\eqref{one-step}`): when
`IsDivGenerator φ`, `IsProbDist w₀`, `∀ i, 0 < w₀ i`, and `0 < τ`, the worst-case expectation
over `weightUncertaintySet φ w₀ τ` is attained by dual multipliers `lam ≥ 0` and `eta : ℝ`. -/
theorem exists_droDual_eq_max {n : ℕ} {φ : ℝ → EReal} (hφ : IsDivGenerator φ)
    {w₀ : Fin n → ℝ} (hw₀ : IsProbDist w₀) (hw₀_pos : ∀ i, 0 < w₀ i) {τ : ℝ} (hτ : 0 < τ)
    (c : Fin n → ℝ) :
    ∃ (lam eta : ℝ), 0 ≤ lam ∧
      ((sSup ((fun w ↦ ∑ i, w i * c i) '' weightUncertaintySet φ w₀ τ) : ℝ) : EReal) =
        droDualObj φ w₀ τ c lam eta := by
  by_cases hleft : ∃ t₁ < (1 : ℝ), φ t₁ ≠ ⊤
  · by_cases hright : ∃ t₂ > (1 : ℝ), φ t₂ ≠ ⊤
    · obtain ⟨t₁, ht₁_lt, ht₁_top⟩ := hleft
      obtain ⟨t₂, ht₂_gt, ht₂_top⟩ := hright
      have ht₁_nn : 0 ≤ t₁ := by
        by_contra! hlt
        exact ht₁_top (hφ.eq_top_of_neg hlt)
      let C : Set (Fin n → ℝ) := {w | IsProbDist w ∧ ∀ i, φ (w i / w₀ i) ≠ ⊤}
      let W : Set (Fin n → ℝ) := weightUncertaintySet φ w₀ τ
      have hw₀_mem_C : w₀ ∈ C :=
        ⟨hw₀, fun i ↦ by rw [div_self (hw₀_pos i).ne', hφ.map_one]; exact EReal.zero_ne_top⟩
      have hw_mem_C : ∀ {w}, w ∈ W → w ∈ C := fun {w} hwW ↦
        ⟨((mem_weightUncertaintySet_iff φ w₀ τ w).mp hwW).1,
          mem_weightUncertaintySet_ne_top hφ hw₀_pos hwW⟩
      have hC_conv : Convex ℝ C := fun w₁ hw₁ w₂ hw₂ a b ha hb hab ↦
        ⟨isProbDist_iff.mpr
          ⟨fun i ↦ add_nonneg (mul_nonneg ha (hw₁.1.nonneg i)) (mul_nonneg hb (hw₂.1.nonneg i)),
            by
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
                ← Finset.mul_sum, hw₁.1.sum_eq_one, hw₂.1.sum_eq_one, mul_one, hab]⟩,
          fun i ↦ by
            have hconv := (isDivGenerator_convex_toReal_pair hφ (hw₁.2 i) (hw₂.2 i) ha hb hab).1
            rwa [show a * (w₁ i / w₀ i) + b * (w₂ i / w₀ i) = (a • w₁ + b • w₂) i / w₀ i by
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring] at hconv⟩
      have hW_ne : W.Nonempty := ⟨w₀, mem_weightUncertaintySet_self hφ.map_one hw₀ hτ.le⟩
      have hS_ne : ((fun w ↦ ∑ i, w i * c i) '' W).Nonempty := hW_ne.image _
      have hS_bdd : BddAbove ((fun w ↦ ∑ i, w i * c i) '' W) :=
        ⟨∑ i, |c i|, by
          rintro _ ⟨w, hw, rfl⟩
          have hwP : IsProbDist w := ((mem_weightUncertaintySet_iff φ w₀ τ w).mp hw).1
          exact Finset.sum_le_sum fun i _ ↦ by
            calc w i * c i ≤ w i * |c i| := mul_le_mul_of_nonneg_left (le_abs_self _) (hwP.nonneg i)
              _ ≤ 1 * |c i| := mul_le_mul_of_nonneg_right (hwP.le_one i) (abs_nonneg _)
              _ = |c i| := one_mul _⟩
      let M : ℝ := sSup ((fun w ↦ ∑ i, w i * c i) '' W)
      let φℝ : ℝ → ℝ := fun t ↦ (φ t).toReal
      have hφℝ_eq : ∀ {t : ℝ}, φ t ≠ ⊤ → φ t = (φℝ t : EReal) := fun {t} ht ↦
        (EReal.coe_toReal ht (hφ.ne_bot t)).symm
      let g : (Fin n → ℝ) → ℝ := fun w ↦ ∑ i, w₀ i * φℝ (w i / w₀ i) - τ
      have hg_conv : ConvexOn ℝ C g := by
        refine ⟨hC_conv, fun w₁ hw₁ w₂ hw₂ a b ha hb hab ↦ ?_⟩
        simp only [g, smul_eq_mul, Pi.add_apply, Pi.smul_apply]
        have hsum : ∑ i, w₀ i * φℝ ((a * w₁ i + b * w₂ i) / w₀ i) ≤
            a * ∑ i, w₀ i * φℝ (w₁ i / w₀ i) + b * ∑ i, w₀ i * φℝ (w₂ i / w₀ i) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hi := (isDivGenerator_convex_toReal_pair hφ (hw₁.2 i) (hw₂.2 i) ha hb hab).2
          rw [show a * (w₁ i / w₀ i) + b * (w₂ i / w₀ i) = (a * w₁ i + b * w₂ i) / w₀ i by ring]
            at hi
          exact (mul_le_mul_of_nonneg_left hi (hw₀_pos i).le).trans_eq (by ring)
        calc ∑ i, w₀ i * φℝ ((a * w₁ i + b * w₂ i) / w₀ i) - τ
            ≤ (a * ∑ i, w₀ i * φℝ (w₁ i / w₀ i) + b * ∑ i, w₀ i * φℝ (w₂ i / w₀ i)) -
                (a + b) * τ := by
              rw [hab, one_mul]; exact sub_le_sub_right hsum τ
          _ = a * (∑ i, w₀ i * φℝ (w₁ i / w₀ i) - τ) +
                b * (∑ i, w₀ i * φℝ (w₂ i / w₀ i) - τ) := by ring
      have hw_mem_W_iff : ∀ {w : Fin n → ℝ}, w ∈ C → (w ∈ W ↔ g w ≤ 0) := fun {w} hwC ↦ by
        have hdiv : phiDivergenceVec φ w w₀ = ((∑ i, w₀ i * φℝ (w i / w₀ i) : ℝ) : EReal) := by
          rw [phiDivergenceVec_apply, coe_sum_eq_sum_coe]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [phiPerspective_of_pos _ _ (hw₀_pos i), hφℝ_eq (hwC.2 i), ← EReal.coe_mul]
        rw [mem_weightUncertaintySet_iff, hdiv, EReal.coe_le_coe_iff]
        exact ⟨fun ⟨_, h⟩ ↦ sub_nonpos.mpr h, fun h ↦ ⟨hwC.1, sub_nonpos.mp h⟩⟩
      let A : Set (ℝ × ℝ) := {q : ℝ × ℝ | ∃ w ∈ C, g w ≤ q.1 ∧ M - ∑ i, w i * c i ≤ q.2}
      let K : Set (ℝ × ℝ) := Set.Iio (0 : ℝ) ×ˢ Set.Iio (0 : ℝ)
      have hA_conv : Convex ℝ A := by
        rintro ⟨u₁, r₁⟩ ⟨w₁, hw₁, hg₁, hf₁⟩ ⟨u₂, r₂⟩ ⟨w₂, hw₂, hg₂, hf₂⟩ a b ha hb hab
        refine ⟨a • w₁ + b • w₂, hC_conv hw₁ hw₂ ha hb hab, ?_, ?_⟩
        · have hgc := hg_conv.2 hw₁ hw₂ ha hb hab
          simp only [smul_eq_mul] at hgc
          exact hgc.trans (add_le_add (mul_le_mul_of_nonneg_left hg₁ ha)
            (mul_le_mul_of_nonneg_left hg₂ hb))
        · change M - ∑ i, (a • w₁ + b • w₂) i * c i ≤ a * r₁ + b * r₂
          have hlin : M - ∑ i, (a • w₁ + b • w₂) i * c i =
              a * (M - ∑ i, w₁ i * c i) + b * (M - ∑ i, w₂ i * c i) := by
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
              mul_assoc, ← Finset.mul_sum]
            calc M - (a * ∑ i, w₁ i * c i + b * ∑ i, w₂ i * c i)
                = (a + b) * M - (a * ∑ i, w₁ i * c i + b * ∑ i, w₂ i * c i) := by
                  rw [hab, one_mul]
              _ = a * (M - ∑ i, w₁ i * c i) + b * (M - ∑ i, w₂ i * c i) := by ring
          rw [hlin]
          exact add_le_add (mul_le_mul_of_nonneg_left hf₁ ha) (mul_le_mul_of_nonneg_left hf₂ hb)
      have hdisj : Disjoint K A :=
        Set.disjoint_left.mpr fun ⟨u, r⟩ ⟨hu, hr⟩ ⟨w, hwC, hgw, hfw⟩ ↦ by
          have hwW : w ∈ W := (hw_mem_W_iff hwC).mpr (hgw.trans (le_of_lt hu))
          have hwM : ∑ i, w i * c i ≤ M := le_csSup hS_bdd ⟨w, hwW, rfl⟩
          have hr' : r < 0 := hr
          linarith
      obtain ⟨Ψ, α, hΨK, hΨA⟩ := geometric_hahn_banach_open
        ((convex_Iio 0).prod (convex_Iio 0)) (isOpen_Iio.prod isOpen_Iio) hA_conv hdisj
      have hα_nonneg : 0 ≤ α := by
        by_contra! hα_neg
        have hcont : Continuous (fun ε : ℝ ↦ Ψ (-ε, -ε)) :=
          Ψ.continuous.comp (continuous_neg.prodMk continuous_neg)
        have h0 : Ψ (-(0 : ℝ), -(0 : ℝ)) = 0 := by
          rw [neg_zero, ← Prod.zero_eq_mk, map_zero]
        have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, Ψ (-ε, -ε) ≤ α := by
          filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
          exact (hΨK (-ε, -ε) ⟨neg_lt_zero.mpr hε, neg_lt_zero.mpr hε⟩).le
        linarith [le_of_tendsto ((hcont.tendsto' 0 0 h0).mono_left nhdsWithin_le_nhds) hev]
      have hα_nonpos : α ≤ 0 := by
        by_contra! hα_pos
        have hcont : Continuous (fun ε : ℝ ↦ Ψ (0, ε)) :=
          Ψ.continuous.comp (continuous_const.prodMk continuous_id)
        have h0 : Ψ (0, (0 : ℝ)) = 0 := map_zero Ψ
        have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, α ≤ Ψ (0, ε) := by
          filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
          obtain ⟨_, ⟨w, hwW, rfl⟩, hMw⟩ := exists_lt_of_lt_csSup hS_ne (sub_lt_self M hε)
          have hwC : w ∈ C := hw_mem_C hwW
          exact hΨA (0, ε) ⟨w, hwC, (hw_mem_W_iff hwC).mp hwW, by linarith⟩
        linarith [ge_of_tendsto ((hcont.tendsto' 0 0 h0).mono_left nhdsWithin_le_nhds) hev]
      have hα0 : α = 0 := le_antisymm hα_nonpos hα_nonneg
      subst hα0
      set μ : ℝ := Ψ (1, 0)
      set μ₀ : ℝ := Ψ (0, 1)
      have hΨ_decomp : ∀ u r : ℝ, Ψ (u, r) = μ * u + μ₀ * r := fun u r ↦ by
        have hur : ((u, r) : ℝ × ℝ) = u • ((1 : ℝ), (0 : ℝ)) + r • ((0 : ℝ), (1 : ℝ)) := by
          ext <;> simp
        rw [hur, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
      have hμ_nn : 0 ≤ μ := by
        by_contra! hμ_neg
        let R := (|μ₀| + 1) / (-μ) + 1
        have hneg : 0 < -μ := neg_pos.mpr hμ_neg
        have hR : 0 < R := by dsimp [R]; positivity
        have hlt := hΨK (-R, -1) ⟨neg_lt_zero.mpr hR, by norm_num⟩
        rw [hΨ_decomp] at hlt
        have hμ₀ : -|μ₀| ≤ μ₀ * (-1) := by linarith [le_abs_self μ₀]
        have hm : μ * (-R) = (|μ₀| + 1) + (-μ) := by
          rw [show μ * (-R) = (-μ) * R by ring]; simp only [R]
          rw [mul_add, mul_div_cancel₀ _ hneg.ne', mul_one]
        rw [hm] at hlt
        linarith
      have hμ₀_pos : 0 < μ₀ := by
        have hμ₀_nn : 0 ≤ μ₀ := by
          by_contra! hμ₀_neg
          let R := (|μ| + 1) / (-μ₀) + 1
          have hneg : 0 < -μ₀ := neg_pos.mpr hμ₀_neg
          have hR : 0 < R := by dsimp [R]; positivity
          have hlt := hΨK (-1, -R) ⟨by norm_num, neg_lt_zero.mpr hR⟩
          rw [hΨ_decomp] at hlt
          have hμ : -|μ| ≤ μ * (-1) := by linarith [le_abs_self μ]
          have hm : μ₀ * (-R) = (|μ| + 1) + (-μ₀) := by
            rw [show μ₀ * (-R) = (-μ₀) * R by ring]; simp only [R]
            rw [mul_add, mul_div_cancel₀ _ hneg.ne', mul_one]
          rw [hm] at hlt
          linarith
        refine lt_of_le_of_ne hμ₀_nn fun h0 ↦ ?_
        have hΨ_ne : μ ≠ 0 := fun hμ0 ↦ by
          have hlt := hΨK (-1, -1) ⟨by norm_num, by norm_num⟩
          rw [hΨ_decomp, hμ0, ← h0] at hlt; simp at hlt
        have hμ_pos : 0 < μ := lt_of_le_of_ne hμ_nn hΨ_ne.symm
        have hgw₀ : g w₀ = -τ := by
          simp only [g, div_self (hw₀_pos _).ne', show φℝ 1 = 0 by simp [φℝ, hφ.map_one],
            mul_zero, Finset.sum_const_zero, zero_sub]
        have hge := hΨA (g w₀, M - ∑ i, w₀ i * c i) ⟨w₀, hw₀_mem_C, le_rfl, le_rfl⟩
        rw [hΨ_decomp, ← h0, hgw₀, zero_mul, add_zero] at hge
        linarith [mul_pos hμ_pos hτ]
      set lam : ℝ := μ / μ₀
      have hlam_nn : 0 ≤ lam := div_nonneg hμ_nn hμ₀_pos.le
      let Cnn : Set (Fin n → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ ∀ i, φ (w i / w₀ i) ≠ ⊤}
      let F : (Fin n → ℝ) → ℝ := fun w ↦ ∑ i, w i * c i - lam * ∑ i, w₀ i * φℝ (w i / w₀ i)
      have hF_le : ∀ w ∈ C, F w ≤ M - lam * τ := fun w hwC ↦ by
        have hge := hΨA (g w, M - ∑ i, w i * c i) ⟨w, hwC, le_rfl, le_rfl⟩
        rw [hΨ_decomp] at hge
        have hdiv := mul_le_mul_of_nonneg_left hge (inv_nonneg.mpr hμ₀_pos.le)
        rw [mul_zero, mul_add, inv_mul_cancel_left₀ hμ₀_pos.ne'] at hdiv
        have hlam_eq : μ₀⁻¹ * (μ * g w) = lam * g w := by simp only [lam, div_eq_mul_inv]; ring
        rw [hlam_eq] at hdiv
        dsimp only [F, g] at hdiv ⊢
        linarith
      have hF_conc : ∀ w₁ ∈ Cnn, ∀ w₂ ∈ Cnn, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
          a * F w₁ + b * F w₂ ≤ F (a • w₁ + b • w₂) := fun w₁ hw₁ w₂ hw₂ a b ha hb hab ↦ by
        have hsum_conv : ∑ i, w₀ i * φℝ ((a * w₁ i + b * w₂ i) / w₀ i) ≤
            a * ∑ i, w₀ i * φℝ (w₁ i / w₀ i) + b * ∑ i, w₀ i * φℝ (w₂ i / w₀ i) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hi := (isDivGenerator_convex_toReal_pair hφ (hw₁.2 i) (hw₂.2 i) ha hb hab).2
          rw [show a * (w₁ i / w₀ i) + b * (w₂ i / w₀ i) = (a * w₁ i + b * w₂ i) / w₀ i by ring]
            at hi
          exact (mul_le_mul_of_nonneg_left hi (hw₀_pos i).le).trans_eq (by ring)
        have hlin : ∑ i, (a • w₁ + b • w₂) i * c i =
            a * ∑ i, w₁ i * c i + b * ∑ i, w₂ i * c i := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
            mul_assoc, ← Finset.mul_sum]
        simp only [F, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hlin ⊢
        rw [hlin]
        nlinarith [mul_le_mul_of_nonneg_left hsum_conv hlam_nn]
      let H : Set (ℝ × ℝ) := {q : ℝ × ℝ | ∃ w ∈ Cnn, ∑ i, w i = q.1 ∧ q.2 ≤ F w}
      have hH_conv : Convex ℝ H := by
        rintro ⟨s₁, r₁⟩ ⟨w₁, hw₁, hs₁, hr₁⟩ ⟨s₂, r₂⟩ ⟨w₂, hw₂, hs₂, hr₂⟩ a b ha hb hab
        dsimp only at hs₁ hr₁ hs₂ hr₂
        refine ⟨a • w₁ + b • w₂,
          ⟨fun i ↦ add_nonneg (mul_nonneg ha (hw₁.1 i)) (mul_nonneg hb (hw₂.1 i)),
            fun i ↦ by
              have hc := (isDivGenerator_convex_toReal_pair hφ (hw₁.2 i) (hw₂.2 i) ha hb hab).1
              rwa [show a * (w₁ i / w₀ i) + b * (w₂ i / w₀ i) = (a • w₁ + b • w₂) i / w₀ i by
                simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring] at hc⟩,
          ?_, ?_⟩
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Pi.add_apply, Pi.smul_apply,
            Finset.sum_add_distrib, ← Finset.mul_sum, hs₁, hs₂]
        · exact (add_le_add (mul_le_mul_of_nonneg_left hr₁ ha)
            (mul_le_mul_of_nonneg_left hr₂ hb)).trans (hF_conc w₁ hw₁ w₂ hw₂ a b ha hb hab)
      let B₀ : ℝ := max (φℝ t₁) (φℝ t₂)
      let L₀ : ℝ := -t₂ * |∑ i, w₀ i * c i| - lam * max B₀ 0 - 1
      have hL₀_lt : L₀ - 1 < M - lam * τ := by
        have hFw₀ : F w₀ ≤ M - lam * τ := hF_le w₀ hw₀_mem_C
        have hFw₀_eq : F w₀ = ∑ i, w₀ i * c i := by
          simp only [F, div_self (hw₀_pos _).ne', show φℝ 1 = 0 by simp [φℝ, hφ.map_one],
            mul_zero, Finset.sum_const_zero, sub_zero]
        have habs : -|∑ i, w₀ i * c i| ≤ ∑ i, w₀ i * c i := neg_abs_le _
        have hneg_abs : -t₂ * |∑ i, w₀ i * c i| ≤ -|∑ i, w₀ i * c i| := by
          nlinarith [abs_nonneg (∑ i, w₀ i * c i), ht₂_gt]
        have hlam_max : 0 ≤ lam * max B₀ 0 := mul_nonneg hlam_nn (le_max_right _ _)
        dsimp [L₀]
        linarith
      have hbox_sub : (Set.Ioo t₁ t₂ ×ˢ Set.Iio L₀) ⊆ H := by
        rintro ⟨t, r⟩ ⟨⟨ht1, ht2⟩, hr⟩
        have ht_nn : 0 ≤ t := by linarith
        have hdiff_pos : 0 < t₂ - t₁ := by linarith
        have ha : 0 ≤ (t₂ - t) / (t₂ - t₁) := div_nonneg (by linarith) hdiff_pos.le
        have hb : 0 ≤ (t - t₁) / (t₂ - t₁) := div_nonneg (by linarith) hdiff_pos.le
        have hab : (t₂ - t) / (t₂ - t₁) + (t - t₁) / (t₂ - t₁) = 1 := by
          field_simp [hdiff_pos.ne']; ring
        have ht_eq : (t₂ - t) / (t₂ - t₁) * t₁ + (t - t₁) / (t₂ - t₁) * t₂ = t := by
          field_simp [hdiff_pos.ne']; ring
        have hconv := isDivGenerator_convex_toReal_pair hφ ht₁_top ht₂_top ha hb hab
        rw [ht_eq] at hconv
        refine ⟨t • w₀,
          ⟨fun i ↦ mul_nonneg ht_nn (hw₀.nonneg i), fun i ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ (hw₀_pos i).ne']
            exact hconv.1⟩,
          ?_, ?_⟩
        · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hw₀.sum_eq_one, mul_one]
        · have hφ_bound : φℝ t ≤ B₀ := by
            have h1 : (t₂ - t) / (t₂ - t₁) * φℝ t₁ ≤ (t₂ - t) / (t₂ - t₁) * B₀ :=
              mul_le_mul_of_nonneg_left (le_max_left _ _) ha
            have h2 : (t - t₁) / (t₂ - t₁) * φℝ t₂ ≤ (t - t₁) / (t₂ - t₁) * B₀ :=
              mul_le_mul_of_nonneg_left (le_max_right _ _) hb
            calc φℝ t ≤ (t₂ - t) / (t₂ - t₁) * φℝ t₁ + (t - t₁) / (t₂ - t₁) * φℝ t₂ := hconv.2
              _ ≤ (t₂ - t) / (t₂ - t₁) * B₀ + (t - t₁) / (t₂ - t₁) * B₀ := add_le_add h1 h2
              _ = B₀ := by rw [← add_mul, hab, one_mul]
          have hFt : F (t • w₀) = t * (∑ i, w₀ i * c i) - lam * φℝ t := by
            simp only [F, Pi.smul_apply, smul_eq_mul]
            have h1 : ∑ i, t * w₀ i * c i = t * ∑ i, w₀ i * c i := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
            have h2 : ∑ i, w₀ i * φℝ (t * w₀ i / w₀ i) = φℝ t := by
              have hdiv : ∀ i, w₀ i * φℝ (t * w₀ i / w₀ i) = w₀ i * φℝ t := fun i ↦ by
                rw [mul_div_cancel_right₀ _ (hw₀_pos i).ne']
              simp_rw [hdiv, ← Finset.sum_mul, hw₀.sum_eq_one, one_mul]
            rw [h1, h2]
          have hbound_t : -t₂ * |∑ i, w₀ i * c i| ≤ t * ∑ i, w₀ i * c i := by
            have habs : |t * ∑ i, w₀ i * c i| ≤ t₂ * |∑ i, w₀ i * c i| := by
              rw [abs_mul, abs_of_nonneg ht_nn]
              exact mul_le_mul_of_nonneg_right ht2.le (abs_nonneg _)
            linarith [neg_abs_le (t * ∑ i, w₀ i * c i)]
          have hbound_phi : lam * φℝ t ≤ lam * max B₀ 0 :=
            mul_le_mul_of_nonneg_left (hφ_bound.trans (le_max_left _ _)) hlam_nn
          have hr' : r < L₀ := hr
          dsimp [L₀] at hr'
          linarith
      have hq₀_int : ((1 : ℝ), L₀ - 1) ∈ interior H :=
        interior_maximal hbox_sub (isOpen_Ioo.prod isOpen_Iio)
          ⟨⟨ht₁_lt, ht₂_gt⟩, by simp only [Set.mem_Iio]; linarith⟩
      have hp_not_int : ((1 : ℝ), M - lam * τ) ∉ interior H := by
        intro hmem
        obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp isOpen_interior _ hmem
        have hmem2 : ((1 : ℝ), M - lam * τ + δ / 2) ∈ interior H := by
          refine hδ_ball ?_
          rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq,
            show M - lam * τ + δ / 2 - (M - lam * τ) = δ / 2 by ring,
            abs_of_pos (half_pos hδ_pos)]
          exact half_lt_self hδ_pos
        obtain ⟨w, hwCnn, hw_sum, hwF⟩ := interior_subset hmem2
        have hwC : w ∈ C := ⟨isProbDist_iff.mpr ⟨hwCnn.1, hw_sum⟩, hwCnn.2⟩
        linarith [hF_le w hwC]
      obtain ⟨Φ, hΦ⟩ := geometric_hahn_banach_open_point hH_conv.interior isOpen_interior hp_not_int
      have hΦ_H : ∀ q ∈ H, Φ q ≤ Φ (1, M - lam * τ) := fun q hq ↦ by
        have hcont : Continuous (fun ε : ℝ ↦ Φ (q + ε • (((1 : ℝ), L₀ - 1) - q))) :=
          Φ.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
        have h0 : Φ (q + (0 : ℝ) • (((1 : ℝ), L₀ - 1) - q)) = Φ q := by simp
        have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0,
            Φ (q + ε • (((1 : ℝ), L₀ - 1) - q)) ≤ Φ (1, M - lam * τ) := by
          filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
          exact (hΦ _ (hH_conv.add_smul_sub_mem_interior hq hq₀_int ⟨hε.1, hε.2.le⟩)).le
        exact le_of_tendsto ((hcont.tendsto' 0 _ h0).mono_left nhdsWithin_le_nhds) hev
      set eta₁ : ℝ := Φ (1, 0)
      set β : ℝ := Φ (0, 1)
      have hΦ_decomp : ∀ t r : ℝ, Φ (t, r) = eta₁ * t + β * r := fun t r ↦ by
        have htr : ((t, r) : ℝ × ℝ) = t • ((1 : ℝ), (0 : ℝ)) + r • ((0 : ℝ), (1 : ℝ)) := by
          ext <;> simp
        rw [htr, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
      have hβ_pos : 0 < β := by
        have hlt := hΦ ((1 : ℝ), L₀ - 1) hq₀_int
        rw [hΦ_decomp, hΦ_decomp] at hlt
        have hdiff : 0 < β * ((M - lam * τ) - (L₀ - 1)) := by linarith
        exact pos_of_mul_pos_left hdiff (sub_pos.mpr hL₀_lt).le
      set eta : ℝ := -eta₁ / β
      have hdual_le : droDualObj φ w₀ τ c lam eta ≤ (M : EReal) := by
        rw [droDualObj_apply]
        have hforall : ∀ t : Fin n → {t : ℝ // 0 ≤ t ∧ φ t ≠ ⊤},
            ∑ i, (w₀ i : EReal) *
              ((((t i).1 * (c i - eta) : ℝ) : EReal) - (lam : EReal) * φ (t i).1) ≤
              ((M - (τ * lam + eta) : ℝ) : EReal) := by
          intro t
          let w : Fin n → ℝ := fun i ↦ w₀ i * (t i).1
          have hw_nn : ∀ i, 0 ≤ w i := fun i ↦ mul_nonneg (hw₀_pos i).le (t i).2.1
          have hw_ntop : ∀ i, φ (w i / w₀ i) ≠ ⊤ := fun i ↦ by
            simp only [w, mul_div_cancel_left₀ _ (hw₀_pos i).ne']
            exact (t i).2.2
          have hle := hΦ_H (∑ i, w i, F w) ⟨w, ⟨hw_nn, hw_ntop⟩, rfl, le_rfl⟩
          rw [hΦ_decomp, hΦ_decomp] at hle
          have hdiv := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hβ_pos.le)
          rw [mul_add, mul_add, inv_mul_cancel_left₀ hβ_pos.ne',
            inv_mul_cancel_left₀ hβ_pos.ne'] at hdiv
          have heta_eq : β⁻¹ * (eta₁ * ∑ i, w i) = -eta * ∑ i, w i := by
            simp only [eta]; field_simp [hβ_pos.ne']
          have heta1_eq : β⁻¹ * (eta₁ * 1) = -eta := by
            simp only [eta]; field_simp [hβ_pos.ne']
          rw [heta_eq, heta1_eq] at hdiv
          have hterm_eq : ∀ i, (w₀ i : EReal) *
              ((((t i).1 * (c i - eta) : ℝ) : EReal) - (lam : EReal) * φ (t i).1) =
              ((w₀ i * ((t i).1 * (c i - eta) - lam * φℝ (t i).1) : ℝ) : EReal) := fun i ↦ by
            rw [hφℝ_eq (t i).2.2, ← EReal.coe_mul, ← EReal.coe_sub, ← EReal.coe_mul]
          simp_rw [hterm_eq, ← coe_sum_eq_sum_coe, EReal.coe_le_coe_iff]
          have hw_eq : ∀ i, w₀ i * ((t i).1 * (c i - eta) - lam * φℝ (t i).1) =
              w i * c i - lam * (w₀ i * φℝ (w i / w₀ i)) - eta * w i := fun i ↦ by
            simp only [w, mul_div_cancel_left₀ _ (hw₀_pos i).ne']; ring
          simp_rw [hw_eq, Finset.sum_sub_distrib, ← Finset.mul_sum]
          change ∑ i, w i * c i - lam * ∑ i, w₀ i * φℝ (w i / w₀ i) - eta * ∑ i, w i ≤
            M - (τ * lam + eta)
          dsimp only [F] at hdiv
          linarith
        let _ : Nonempty {t : ℝ // 0 ≤ t ∧ φ t ≠ ⊤} :=
          ⟨⟨1, zero_le_one, by rw [hφ.map_one]; exact EReal.zero_ne_top⟩⟩
        have hsup := sum_coe_mul_iSup_le_of_forall (fun i ↦ (hw₀_pos i).le)
          (fun i (u : {t : ℝ // 0 ≤ t ∧ φ t ≠ ⊤}) ↦
            ((u.1 * (c i - eta) : ℝ) : EReal) - (lam : EReal) * φ u.1)
          (fun i u ↦ by
            rw [hφℝ_eq u.2.2, ← EReal.coe_mul, ← EReal.coe_sub]
            exact EReal.coe_ne_bot _)
          hforall
        have hle_sum : ∑ i, (w₀ i : EReal) * conjugatePerspective φ lam (c i - eta) ≤
            ((M - (τ * lam + eta) : ℝ) : EReal) := by
          simpa only [conjugatePerspective_apply] using hsup
        refine (add_le_add le_rfl hle_sum).trans ?_
        rw [← EReal.coe_add, add_sub_cancel]
      have hM_le : (M : EReal) ≤ droDualObj φ w₀ τ c lam eta := by
        by_contra! hlt
        have hne_top : droDualObj φ w₀ τ c lam eta ≠ ⊤ := ne_of_lt (lt_of_lt_of_le hlt le_top)
        have hne_bot : droDualObj φ w₀ τ c lam eta ≠ ⊥ := by
          rw [droDualObj_apply, ← droDualSlackObj_apply]
          exact droDualSlackObj_ne_bot (by rw [hφ.map_one]; exact EReal.zero_ne_top)
            (hφ.ne_bot 1) (fun i ↦ (hw₀_pos i).le) τ lam eta (fun i ↦ c i - eta)
        let D : ℝ := (droDualObj φ w₀ τ c lam eta).toReal
        have hD_eq : (D : EReal) = droDualObj φ w₀ τ c lam eta :=
          EReal.coe_toReal hne_top hne_bot
        rw [← hD_eq, EReal.coe_lt_coe_iff] at hlt
        obtain ⟨_, ⟨w, hwW, rfl⟩, hw_gt⟩ := exists_lt_of_lt_csSup hS_ne hlt
        have hweak := sum_mul_le_droDualObj hφ hw₀_pos hwW c hlam_nn eta
        rw [← hD_eq, EReal.coe_le_coe_iff] at hweak
        linarith
      exact ⟨lam, eta, hlam_nn, le_antisymm hM_le hdual_le⟩
    · push Not at hright
      exact exists_droDual_eq_max_of_forall_gt_one_eq_top hφ hright hw₀ hw₀_pos hτ c
  · push Not at hleft
    exact exists_droDual_eq_max_of_forall_lt_one_eq_top hφ hleft hw₀ hw₀_pos hτ c

/-- Section 2.2 strong duality without slack variables (`\eqref{one-step}`, `2.tex:120-123`). -/
theorem sSup_weightUncertaintySet_eq_iInf_droDualObj {n : ℕ} {φ : ℝ → EReal}
    (hφ : IsDivGenerator φ) {w₀ : Fin n → ℝ} (hw₀ : IsProbDist w₀)
    (hw₀_pos : ∀ i, 0 < w₀ i) {τ : ℝ} (hτ : 0 < τ) (c : Fin n → ℝ) :
    ((sSup ((fun w ↦ ∑ i, w i * c i) '' weightUncertaintySet φ w₀ τ) : ℝ) : EReal) =
      ⨅ (p : {p : ℝ × ℝ // 0 ≤ p.1}), droDualObj φ w₀ τ c p.1.1 p.1.2 := by
  obtain ⟨lam, eta, hlam, heq⟩ := exists_droDual_eq_max hφ hw₀ hw₀_pos hτ c
  refine le_antisymm ?_ ?_
  · refine le_iInf fun p ↦ ?_
    rw [heq]
    have hW_ne : (weightUncertaintySet φ w₀ τ).Nonempty :=
      ⟨w₀, mem_weightUncertaintySet_self hφ.map_one hw₀ hτ.le⟩
    have hd_bot : droDualObj φ w₀ τ c p.1.1 p.1.2 ≠ ⊥ := by
      rw [droDualObj_apply, ← droDualSlackObj_apply]
      exact droDualSlackObj_ne_bot (by rw [hφ.map_one]; exact EReal.zero_ne_top)
        (hφ.ne_bot 1) (fun i ↦ (hw₀_pos i).le) τ _ _ _
    rcases eq_or_ne (droDualObj φ w₀ τ c p.1.1 p.1.2) ⊤ with htop | hntop
    · rw [htop]; exact le_top
    · let B : ℝ := (droDualObj φ w₀ τ c p.1.1 p.1.2).toReal
      have hB : (B : EReal) = droDualObj φ w₀ τ c p.1.1 p.1.2 :=
        EReal.coe_toReal hntop hd_bot
      rw [← heq, ← hB, EReal.coe_le_coe_iff]
      refine csSup_le (hW_ne.image _) ?_
      rintro _ ⟨w, hwW, rfl⟩
      have hweak := sum_mul_le_droDualObj hφ hw₀_pos hwW c p.2 p.1.2
      rwa [← hB, EReal.coe_le_coe_iff] at hweak
  · exact iInf_le_of_le ⟨(lam, eta), hlam⟩ heq.symm.le

/-- Section 2.2 strong duality with epigraph slack variables (`2.tex:140-144`). -/
theorem sSup_weightUncertaintySet_eq_iInf_droDualSlackObj {n : ℕ} {φ : ℝ → EReal}
    (hφ : IsDivGenerator φ) {w₀ : Fin n → ℝ} (hw₀ : IsProbDist w₀)
    (hw₀_pos : ∀ i, 0 < w₀ i) {τ : ℝ} (hτ : 0 < τ) (c : Fin n → ℝ) :
    ((sSup ((fun w ↦ ∑ i, w i * c i) '' weightUncertaintySet φ w₀ τ) : ℝ) : EReal) =
      ⨅ (p : {q : (ℝ × ℝ) × (Fin n → ℝ) // 0 ≤ q.1.1 ∧ ∀ i, c i - q.1.2 ≤ q.2 i}),
        droDualSlackObj φ w₀ τ p.1.1.1 p.1.1.2 p.1.2 := by
  obtain ⟨lam, eta, hlam, heq⟩ := exists_droDual_eq_max hφ hw₀ hw₀_pos hτ c
  refine le_antisymm ?_ ?_
  · refine le_iInf fun p ↦ ?_
    rw [heq]
    have hW_ne : (weightUncertaintySet φ w₀ τ).Nonempty :=
      ⟨w₀, mem_weightUncertaintySet_self hφ.map_one hw₀ hτ.le⟩
    have hd_bot : droDualSlackObj φ w₀ τ p.1.1.1 p.1.1.2 p.1.2 ≠ ⊥ :=
      droDualSlackObj_ne_bot (by rw [hφ.map_one]; exact EReal.zero_ne_top)
        (hφ.ne_bot 1) (fun i ↦ (hw₀_pos i).le) _ _ _ _
    rcases eq_or_ne (droDualSlackObj φ w₀ τ p.1.1.1 p.1.1.2 p.1.2) ⊤ with htop | hntop
    · rw [htop]; exact le_top
    · let B : ℝ := (droDualSlackObj φ w₀ τ p.1.1.1 p.1.1.2 p.1.2).toReal
      have hB : (B : EReal) = droDualSlackObj φ w₀ τ p.1.1.1 p.1.1.2 p.1.2 :=
        EReal.coe_toReal hntop hd_bot
      rw [← heq, ← hB, EReal.coe_le_coe_iff]
      refine csSup_le (hW_ne.image _) ?_
      rintro _ ⟨w, hwW, rfl⟩
      have hweak := sum_mul_le_droDualSlackObj hφ hw₀_pos hwW c p.2.1 p.1.1.2 p.2.2
      rwa [← hB, EReal.coe_le_coe_iff] at hweak
  · have hmem : 0 ≤ lam ∧ ∀ i, c i - eta ≤ (fun j ↦ c j - eta) i := ⟨hlam, fun _ ↦ le_rfl⟩
    refine iInf_le_of_le ⟨((lam, eta), fun i ↦ c i - eta), hmem⟩ ?_
    rw [heq, droDualObj_apply, droDualSlackObj_apply]

/-- Epigraph dual characterization of worst-case linear upper bounds over
`weightUncertaintySet φ w₀ τ`. -/
theorem forall_weightUncertaintySet_sum_mul_le_iff {n : ℕ} {φ : ℝ → EReal}
    (hφ : IsDivGenerator φ) {w₀ : Fin n → ℝ} (hw₀ : IsProbDist w₀)
    (hw₀_pos : ∀ i, 0 < w₀ i) {τ : ℝ} (hτ : 0 < τ) (c : Fin n → ℝ) (B : ℝ) :
    (∀ w ∈ weightUncertaintySet φ w₀ τ, ∑ i, w i * c i ≤ B) ↔
      ∃ (lam eta : ℝ) (ι : Fin n → ℝ), 0 ≤ lam ∧ (∀ i, c i - eta ≤ ι i) ∧
        droDualSlackObj φ w₀ τ lam eta ι ≤ (B : EReal) := by
  constructor
  · intro hall
    have hW_ne : (weightUncertaintySet φ w₀ τ).Nonempty :=
      ⟨w₀, mem_weightUncertaintySet_self hφ.map_one hw₀ hτ.le⟩
    have hS_le : sSup ((fun w ↦ ∑ i, w i * c i) '' weightUncertaintySet φ w₀ τ) ≤ B :=
      csSup_le (hW_ne.image _) (by rintro _ ⟨w, hw, rfl⟩; exact hall w hw)
    obtain ⟨lam, eta, hlam, heq⟩ := exists_droDual_eq_max hφ hw₀ hw₀_pos hτ c
    refine ⟨lam, eta, fun i ↦ c i - eta, hlam, fun _ ↦ le_rfl, ?_⟩
    rw [droDualSlackObj_apply, ← droDualObj_apply, ← heq, EReal.coe_le_coe_iff]
    exact hS_le
  · rintro ⟨lam, eta, ι, hlam, hι, hle⟩ w hw
    have hweak := sum_mul_le_droDualSlackObj hφ hw₀_pos hw c hlam eta hι
    exact EReal.coe_le_coe_iff.mp (hweak.trans hle)

end SlaterDuality

end Papers.arxiv_2504_01678

end

end
