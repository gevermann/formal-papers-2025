module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Young Kun Ko, "Unifying the Landscape of
   Super-Logarithmic Dynamic Cell-Probe Lower Bounds", arXiv:2510.17717,
   https://arxiv.org/abs/2510.17717. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_17717.CombinatorialLB
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `ℓ₁` Closeness and Low Correlation Claims (`arxiv-2510.17717`, Section 3.2)

Formalizes Claims `cl:s_l_1` (`main.tex:786-821`) and `cl:low_correlation` (`main.tex:853-935`)
of Young Kun Ko, *Unifying the Landscape of Super-Logarithmic Dynamic Cell-Probe Lower Bounds*.

## Main results

* `Papers.arxiv_2510_17717.cl_s_l_1`:
  `E_{Z, ρ_J | G=1, E₂}[‖S_{ρ_J}|_{Z, ρ_J, G=1, E₂} - μS‖₁] ≤ 5 √((C + l) / |Q₁|) + 100 δ_err`.
* `Papers.arxiv_2510_17717.cl_low_correlation`:
  `I(S_{ρ_J}; T | Z, ρ_J, B_{ρ_J}, G=1, E₂) ≤ 4 C / l + 25 √δ_err`.
-/

public section

namespace Papers.arxiv_2510_17717

open Cslib.Probability Cslib.Probability.PMF Finset
open scoped BigOperators ENNReal

/-! ### Claim `cl:s_l_1` (`main.tex:786-821`) -/

/-- **Claim (`cl:s_l_1`, `main.tex:786-821`, sharp `|Q₁|` denominator)**:
Conditioning further on `G_{ρ_J} = 1` (which fails with probability `≤ 10 δ_err` given `E₂`),
`E_{Z, ρ_J | G=1, E₂}[‖S_{ρ_J}|_{Z, ρ_J, G=1, E₂} - μS‖₁] ≤ 5 √((C + l) / |Q₁|) + 100 δ_err`. -/
theorem cl_s_l_1 {m l C : ℕ} {Q₁ : Finset (Fin m)} {α τ : Type}
    [Fintype α] [Fintype τ]
    (hl1 : 1 ≤ l) (hl4 : 4 * l ≤ Q₁.card)
    (μS : PMF α) (μT : PMF τ) (Ψ : Fin m → α → τ → ℝ)
    (M : (Fin m → α) → τ → Fin (2 ^ C))
    (E₂ : Finset (Fin m → α)) (Q₂ : (Fin m → α) → Finset (Fin m))
    {η δ_err : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hδ90 : 90 * δ_err ≤ 1)
    (hE₂ : (9 / 10 : ℝ) ≤ ∑ sVec ∈ E₂, (PMF.pi (fun _ : Fin m => μS) sVec).toReal)
    (hQ₂_sub : ∀ sVec ∈ E₂, Q₂ sVec ⊆ Q₁)
    (hQ₂_card : ∀ sVec ∈ E₂, (1 - 10 * δ_err) * (Q₁.card : ℝ) ≤ ((Q₂ sVec).card : ℝ)) :
    let ν := combBasePMF (by omega : l ≤ Q₁.card) hl1 μS μT hη0 hη1
    let hE₂_supp := comb_E2_support_nonempty (by omega : l ≤ Q₁.card) hl1 μS μT E₂ hη0 hη1
      (by linarith)
    let νE := ν.filter {ω | ω.1 ∈ E₂} hE₂_supp
    let hG_supp := comb_G_support_nonempty (by omega : l ≤ Q₁.card) hl1 μS μT E₂ Q₂ hη0 hη1
      hE₂_supp hQ₂_sub (fun sVec hs => Finset.card_pos.mp (by
        have hpos : (0 : ℝ) < (Q₂ sVec).card :=
          lt_of_lt_of_le (mul_pos (by linarith) (Nat.cast_pos.mpr (by omega))) (hQ₂_card sVec hs)
        exact_mod_cast hpos))
    let νG := νE.filter {ω | gCurVal Q₂ ω = true} hG_supp
    let Zq : CombOmega m Q₁ l α τ → ZTuple m l C α × Fin m :=
      fun ω => (zVal μT Ψ M Q₂ ω, qVal ω)
    ∑ zq, ((νG.map Zq) zq).toReal *
        l1Dist (conditionalSnd (νG.map fun ω => (Zq ω, sVal ω)) zq) μS ≤
      5 * Real.sqrt (((C : ℝ) + (l : ℝ)) / (Q₁.card : ℝ)) + 100 * δ_err := by
  classical
  intro ν hE₂_supp νE hG_supp νG Zq
  have hlQ : l ≤ Q₁.card := by omega
  have hGfalse : (νE.toOuterMeasure {ω | gCurVal Q₂ ω = true}ᶜ).toReal ≤ 10 * δ_err :=
    combFilteredPMF_prob_G_false_le hlQ hl1 μS μT E₂ Q₂ hη0 hη1 (by linarith) hQ₂_sub hQ₂_card
  have hterm1_pt (zq : ZTuple m l C α × Fin m) (hzG : (νG.map Zq) zq ≠ 0) :
      l1Dist (conditionalSnd (νG.map fun ω => (Zq ω, sVal ω)) zq)
        (conditionalSnd (νE.map fun ω => (Zq ω, sVal ω)) zq) ≤
      2 * ((conditionalSnd (νE.map fun ω => (Zq ω, ω)) zq).toOuterMeasure
        {ω | gCurVal Q₂ ω = true}ᶜ).toReal := by
    have hzE : (νE.map Zq) zq ≠ 0 := by
      intro h0
      have hle : (νG.map Zq) zq = 0 := by
        rw [PMF.map_apply, tsum_fintype]
        refine Finset.sum_eq_zero fun ω _ => ?_
        by_cases h1 : zq = Zq ω
        · have hω0 : νE ω = 0 :=
            le_antisymm (by have h := le_map_apply νE Zq ω; rwa [← h1, h0] at h) bot_le
          have hG0 : νG ω = 0 := by
            by_cases hm : ω ∈ {ω | gCurVal Q₂ ω = true}
            · dsimp only [νG]; rw [pmf_filter_apply_of_mem νE hG_supp hm, hω0, ENNReal.zero_div]
            · exact pmf_filter_apply_of_notMem νE hG_supp hm
          simp [hG0]
        · simp [h1]
      exact hzG hle
    set νEz := conditionalSnd (νE.map fun ω => (Zq ω, ω)) zq
    have hGz_supp : ∃ ω ∈ {ω : CombOmega m Q₁ l α τ | gCurVal Q₂ ω = true}, ω ∈ νEz.support := by
      have hs : zq ∈ (νG.map Zq).support := hzG
      rw [PMF.support_map] at hs
      obtain ⟨ω, hωG, hZ⟩ := hs
      obtain ⟨hGω, hωE⟩ := (PMF.mem_support_filter_iff hG_supp).mp hωG
      refine ⟨ω, hGω, ?_⟩
      rw [PMF.mem_support_iff]
      dsimp only [νEz]
      rw [conditionalSnd_map_prodMk_apply νE Zq hzE ω, ite_eq_left hZ]
      exact ENNReal.div_ne_zero.mpr ⟨hωE, PMF.apply_ne_top _ _⟩
    have hcondG : conditionalSnd (νG.map fun ω => (Zq ω, sVal ω)) zq =
        (νEz.filter {ω | gCurVal Q₂ ω = true} hGz_supp).map sVal := by
      rw [← conditionalSnd_map_prodMk_map νG Zq sVal hzG]
      congr 1
      ext ω
      rw [conditionalSnd_map_prodMk_apply νG Zq hzG ω]
      by_cases h1 : Zq ω = zq <;> by_cases h2 : gCurVal Q₂ ω = true
      · rw [ite_eq_left h1, pmf_filter_apply_of_mem νEz hGz_supp h2]
        dsimp only [νEz, νG]
        rw [conditionalSnd_map_prodMk_apply νE Zq hzE ω, ite_eq_left h1,
          pmf_filter_apply_of_mem νE hG_supp h2]
        have hE_ne : νE.toOuterMeasure {ω | gCurVal Q₂ ω = true} ≠ 0 := by
          obtain ⟨ω', hG', hS'⟩ := hG_supp
          exact ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hS') (by
            rw [PMF.toOuterMeasure_apply]
            exact le_trans (le_of_eq (Set.indicator_of_mem hG' _).symm)
              (le_tsum (f := Set.indicator {ω | gCurVal Q₂ ω = true} (⇑νE)) ω')))
        have hE_top : νE.toOuterMeasure {ω | gCurVal Q₂ ω = true} ≠ ⊤ := toOuterMeasure_ne_top _ _
        have hmapG : (νG.map Zq) zq =
            (∑ ω' : CombOmega m Q₁ l α τ,
              if zq = Zq ω' ∧ gCurVal Q₂ ω' = true then νE ω' else 0) /
              νE.toOuterMeasure {ω | gCurVal Q₂ ω = true} := by
          rw [PMF.map_apply, tsum_fintype, ENNReal.sum_div]
          refine Finset.sum_congr rfl fun ω' _ => by
            by_cases ha : zq = Zq ω' <;> by_cases hb : gCurVal Q₂ ω' = true
            · dsimp only [νG]; rw [ite_eq_left ha, ite_eq_left ⟨ha, hb⟩,
                pmf_filter_apply_of_mem νE hG_supp hb]
            · dsimp only [νG]; simp [ha, hb, pmf_filter_apply_of_notMem νE hG_supp hb]
            · simp [ha]
            · simp [ha]
        have hmeasZ : νEz.toOuterMeasure {ω | gCurVal Q₂ ω = true} =
            (∑ ω' : CombOmega m Q₁ l α τ,
              if zq = Zq ω' ∧ gCurVal Q₂ ω' = true then νE ω' else 0) /
              (νE.map Zq) zq := by
          rw [PMF.toOuterMeasure_apply, tsum_fintype, ENNReal.sum_div]
          refine Finset.sum_congr rfl fun ω' _ => by
            by_cases ha : zq = Zq ω' <;> by_cases hb : gCurVal Q₂ ω' = true
            · rw [Set.indicator_of_mem hb]
              dsimp only [νEz]
              rw [conditionalSnd_map_prodMk_apply νE Zq hzE ω',
                ite_eq_left ha.symm, ite_eq_left ⟨ha, hb⟩]
            · rw [Set.indicator_of_notMem hb]; simp [ha, hb]
            · rw [Set.indicator_of_mem hb]
              dsimp only [νEz]
              rw [conditionalSnd_map_prodMk_apply νE Zq hzE ω']
              simp [ha, Ne.symm ha]
            · rw [Set.indicator_of_notMem hb]; simp [ha, hb]
        change (νE ω / νE.toOuterMeasure {ω | gCurVal Q₂ ω = true}) / (νG.map Zq) zq =
          (νE ω / (νE.map Zq) zq) / νEz.toOuterMeasure {ω | gCurVal Q₂ ω = true}
        rw [hmapG, hmeasZ, ennreal_div_div_div_cancel_right _ _ hE_ne hE_top,
          ennreal_div_div_div_cancel_right _ _ hzE (PMF.apply_ne_top _ _)]
      · dsimp only [νG]
        rw [ite_eq_left h1, pmf_filter_apply_of_notMem νE hG_supp h2, ENNReal.zero_div,
          pmf_filter_apply_of_notMem νEz hGz_supp h2]
      · rw [ite_eq_right h1, ENNReal.zero_div, pmf_filter_apply_of_mem νEz hGz_supp h2]
        dsimp only [νEz]
        rw [conditionalSnd_map_prodMk_apply νE Zq hzE ω, ite_eq_right h1,
          ENNReal.zero_div, ENNReal.zero_div]
      · rw [ite_eq_right h1, ENNReal.zero_div, pmf_filter_apply_of_notMem νEz hGz_supp h2]
    have hcondE : conditionalSnd (νE.map fun ω => (Zq ω, sVal ω)) zq = νEz.map sVal :=
      (conditionalSnd_map_prodMk_map νE Zq sVal hzE).symm
    rw [hcondG, hcondE, l1Dist_eq_two_mul_dist]
    have hdpi := dist_map_le (νEz.filter {ω | gCurVal Q₂ ω = true} hGz_supp) νEz sVal
    have hfilt := l1Dist_filter_le νEz {ω | gCurVal Q₂ ω = true} hGz_supp
    rw [l1Dist_eq_two_mul_dist] at hfilt
    linarith
  let s1 (zq : ZTuple m l C α × Fin m) : ℝ :=
    2 * ((conditionalSnd (νE.map fun ω => (Zq ω, ω)) zq).toOuterMeasure
      {ω | gCurVal Q₂ ω = true}ᶜ).toReal
  let s2 (zq : ZTuple m l C α × Fin m) : ℝ :=
    l1Dist (conditionalSnd (νE.map fun ω => (Zq ω, sVal ω)) zq) μS
  have hs1_bd (ω : CombOmega m Q₁ l α τ) : |s1 (Zq ω)| ≤ 2 := by
    dsimp only [s1]
    rw [abs_of_nonneg (mul_nonneg (by norm_num) ENNReal.toReal_nonneg)]
    have hle : ((conditionalSnd (νE.map fun ω' => (Zq ω', ω')) (Zq ω)).toOuterMeasure
        {ω' | gCurVal Q₂ ω' = true}ᶜ).toReal ≤ 1 := by
      have h1 : (conditionalSnd (νE.map fun ω' => (Zq ω', ω')) (Zq ω)).toOuterMeasure
          {ω' | gCurVal Q₂ ω' = true}ᶜ ≤ 1 := by
        calc _ ≤ (conditionalSnd (νE.map fun ω' => (Zq ω', ω')) (Zq ω)).toOuterMeasure Set.univ :=
              (conditionalSnd _ _).toOuterMeasure.mono (Set.subset_univ _)
          _ = 1 := by rw [PMF.toOuterMeasure_apply, Set.indicator_univ, PMF.tsum_coe]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h1)
    linarith
  have hs2_bd (ω : CombOmega m Q₁ l α τ) : |s2 (Zq ω)| ≤ 2 := by
    dsimp only [s2]
    rw [abs_of_nonneg (l1Dist_nonneg _ _)]
    exact l1Dist_le_two _ _
  have htri :
      ∑ zq, ((νG.map Zq) zq).toReal *
          l1Dist (conditionalSnd (νG.map fun ω => (Zq ω, sVal ω)) zq) μS ≤
        (∑ zq, ((νG.map Zq) zq).toReal * s1 zq) + (∑ zq, ((νG.map Zq) zq).toReal * s2 zq) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun zq _ => ?_
    by_cases hzG : (νG.map Zq) zq = 0
    · simp [hzG]
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left
      ((l1Dist_triangle _ (conditionalSnd (νE.map fun ω => (Zq ω, sVal ω)) zq) _).trans
        (add_le_add (hterm1_pt zq hzG) le_rfl)) ENNReal.toReal_nonneg
  have hE1 : ∑ zq, ((νG.map Zq) zq).toReal * s1 zq ≤ 60 * δ_err := by
    have hmapG : ∑ zq, ((νG.map Zq) zq).toReal * s1 zq = ∑ ω, (νG ω).toReal * s1 (Zq ω) :=
      sum_map_mul νG Zq s1
    have hmapE : ∑ zq, ((νE.map Zq) zq).toReal * s1 zq = ∑ ω, (νE ω).toReal * s1 (Zq ω) :=
      sum_map_mul νE Zq s1
    have hf := expect_filter_le_expect_add νE {ω | gCurVal Q₂ ω = true} hG_supp
      (fun ω => s1 (Zq ω)) hs1_bd
    have htot1 : ∑ zq, ((νE.map Zq) zq).toReal * s1 zq =
        2 * (νE.toOuterMeasure {ω | gCurVal Q₂ ω = true}ᶜ).toReal := by
      dsimp only [s1]
      have hstep (zq : ZTuple m l C α × Fin m) :
          ((νE.map Zq) zq).toReal *
            (2 * ((conditionalSnd (νE.map fun ω => (Zq ω, ω)) zq).toOuterMeasure
              {ω | gCurVal Q₂ ω = true}ᶜ).toReal) =
          2 * ∑ ω, if Zq ω = zq ∧ gCurVal Q₂ ω ≠ true then (νE ω).toReal else 0 := by
        by_cases hz : (νE.map Zq) zq = 0
        · simp only [hz, ENNReal.toReal_zero, zero_mul]
          symm; rw [mul_eq_zero]; right
          refine Finset.sum_eq_zero fun ω _ => ?_
          split_ifs with h
          · have hω0 : νE ω = 0 :=
              le_antisymm (by have hl := le_map_apply νE Zq ω; rwa [h.1, hz] at hl) bot_le
            simp [hω0]
          · rfl
        rw [PMF.toOuterMeasure_apply, tsum_fintype,
          ENNReal.toReal_sum (fun x _ => ne_top_of_le_ne_top (PMF.apply_ne_top _ x)
            (Set.indicator_le_self _ _ x)), mul_left_comm, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases h1 : Zq ω = zq <;> by_cases h2 : gCurVal Q₂ ω = true
        · rw [Set.indicator_of_notMem (by simp [h2]), ENNReal.toReal_zero, mul_zero]
          simp [h1, h2]
        · rw [Set.indicator_of_mem (by simp [h2]),
            conditionalSnd_map_prodMk_apply νE Zq hz ω, ite_eq_left h1,
            ← ENNReal.toReal_mul, ENNReal.mul_div_cancel hz (PMF.apply_ne_top _ _)]
          simp [h1, h2]
        · rw [Set.indicator_of_notMem (by simp [h2]), ENNReal.toReal_zero, mul_zero]
          simp [h1]
        · rw [Set.indicator_of_mem (by simp [h2]),
            conditionalSnd_map_prodMk_apply νE Zq hz ω, ite_eq_right h1,
            ENNReal.zero_div, ENNReal.toReal_zero, mul_zero]
          simp [h1]
      simp_rw [hstep, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm, PMF.toOuterMeasure_apply, tsum_fintype,
        ENNReal.toReal_sum (fun x _ => ne_top_of_le_ne_top (PMF.apply_ne_top _ x)
          (Set.indicator_le_self _ _ x))]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Finset.sum_eq_single (Zq ω)]
      · by_cases h : gCurVal Q₂ ω = true
        · rw [Set.indicator_of_notMem (by simp [h]), ENNReal.toReal_zero]; simp [h]
        · rw [Set.indicator_of_mem (by simp [h])]; simp [h]
      · intro z' _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    linarith
  have hE2 : ∑ zq, ((νG.map Zq) zq).toReal * s2 zq ≤
      5 * Real.sqrt (((C : ℝ) + (l : ℝ)) / (Q₁.card : ℝ)) + 40 * δ_err := by
    have hmapG : ∑ zq, ((νG.map Zq) zq).toReal * s2 zq = ∑ ω, (νG ω).toReal * s2 (Zq ω) :=
      sum_map_mul νG Zq s2
    have hmapE : ∑ zq, ((νE.map Zq) zq).toReal * s2 zq = ∑ ω, (νE ω).toReal * s2 (Zq ω) :=
      sum_map_mul νE Zq s2
    have hf := expect_filter_le_expect_add νE {ω | gCurVal Q₂ ω = true} hG_supp
      (fun ω => s2 (Zq ω)) hs2_bd
    have hkl := cl_little_info_s hl1 hl4 μS μT Ψ M E₂ Q₂ hη0 hη1 hE₂
    have hsub_supp (zq : ZTuple m l C α × Fin m) (hz : (νE.map Zq) zq ≠ 0) :
        (conditionalSnd (νE.map fun ω => (Zq ω, sVal ω)) zq).support ⊆ μS.support := by
      intro s hs
      have hsup := support_conditionalSnd_subset_map_snd
        (νE.map fun ω => (Zq ω, sVal ω)) (by
          have : (νE.map fun ω => (Zq ω, sVal ω)).map Prod.fst = νE.map Zq := by
            rw [PMF.map_comp]; rfl
          rwa [this]) hs
      have hsub : (νE.map sVal).support ⊆ μS.support := by
        intro x hx
        rw [← combBasePMF_map_sVal hlQ hl1 μS μT hη0 hη1]
        rw [PMF.support_map] at hx ⊢
        obtain ⟨ω, hω, rfl⟩ := hx
        exact ⟨ω, ((PMF.mem_support_filter_iff hE₂_supp).mp hω).2, rfl⟩
      have hsndE : (νE.map fun ω => (Zq ω, sVal ω)).map Prod.snd = νE.map sVal := by
        rw [PMF.map_comp]; rfl
      exact hsub (hsndE ▸ hsup)
    have hpinsk : ∑ zq, ((νE.map Zq) zq).toReal * s2 zq ≤
        2 * Real.sqrt (5 * ((C : ℝ) + (l : ℝ)) / (Q₁.card : ℝ)) := by
      have hpt (zq : ZTuple m l C α × Fin m) :
          ((νE.map Zq) zq).toReal * s2 zq ≤
            ((νE.map Zq) zq).toReal *
              (2 * Real.sqrt (if (νE.map Zq) zq = 0 then 0 else
                klDivBits (conditionalSnd (νE.map fun ω => (Zq ω, sVal ω)) zq) μS)) := by
        by_cases hz : (νE.map Zq) zq = 0
        · simp [hz]
        rw [ite_eq_right hz]
        exact mul_le_mul_of_nonneg_left
          (l1Dist_le_two_sqrt_klDivBits (hsub_supp zq hz)) ENNReal.toReal_nonneg
      have hnn (zq : ZTuple m l C α × Fin m) :
          0 ≤ (if (νE.map Zq) zq = 0 then 0 else
            klDivBits (conditionalSnd (νE.map fun ω => (Zq ω, sVal ω)) zq) μS) := by
        split_ifs with hz
        · exact le_rfl
        · exact klDivBits_nonneg (hsub_supp zq hz)
      calc ∑ zq, ((νE.map Zq) zq).toReal * s2 zq
          ≤ ∑ zq, ((νE.map Zq) zq).toReal *
              (2 * Real.sqrt (if (νE.map Zq) zq = 0 then 0 else
                klDivBits (conditionalSnd (νE.map fun ω => (Zq ω, sVal ω)) zq) μS)) :=
            Finset.sum_le_sum fun zq _ => hpt zq
        _ = 2 * ∑ zq, ((νE.map Zq) zq).toReal *
              Real.sqrt (if (νE.map Zq) zq = 0 then 0 else
                klDivBits (conditionalSnd (νE.map fun ω => (Zq ω, sVal ω)) zq) μS) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun zq _ => by ring
        _ ≤ 2 * Real.sqrt (∑ zq, ((νE.map Zq) zq).toReal *
              (if (νE.map Zq) zq = 0 then 0 else
                klDivBits (conditionalSnd (νE.map fun ω => (Zq ω, sVal ω)) zq) μS)) :=
            mul_le_mul_of_nonneg_left (sum_mul_sqrt_le_sqrt_sum _ _ hnn) (by norm_num)
        _ ≤ 2 * Real.sqrt (5 * ((C : ℝ) + (l : ℝ)) / (Q₁.card : ℝ)) := by
            refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
            have heq : ∑ zq, ((νE.map Zq) zq).toReal *
                  (if (νE.map Zq) zq = 0 then 0 else
                    klDivBits (conditionalSnd (νE.map fun ω => (Zq ω, sVal ω)) zq) μS) =
                ∑ zq, ((νE.map Zq) zq).toReal *
                  klDivBits (conditionalSnd (νE.map fun ω => (Zq ω, sVal ω)) zq) μS := by
              refine Finset.sum_congr rfl fun zq _ => by
                by_cases hz : (νE.map Zq) zq = 0
                · simp [hz]
                · rw [ite_eq_right hz]
            rw [heq]; exact hkl
    have h25 : 2 * Real.sqrt (5 * ((C : ℝ) + (l : ℝ)) / (Q₁.card : ℝ)) ≤
        5 * Real.sqrt (((C : ℝ) + (l : ℝ)) / (Q₁.card : ℝ)) := by
      have hsq : 2 * Real.sqrt (5 * (((C : ℝ) + (l : ℝ)) / (Q₁.card : ℝ))) =
          (2 * Real.sqrt 5) * Real.sqrt (((C : ℝ) + (l : ℝ)) / (Q₁.card : ℝ)) := by
        rw [Real.sqrt_mul (by norm_num)]; ring
      rw [mul_div_assoc, hsq]
      have hle5 : 2 * Real.sqrt 5 ≤ 5 := by
        have : (2 * Real.sqrt 5) ^ 2 ≤ (5 : ℝ) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith [Real.sqrt_nonneg 5]
      exact mul_le_mul_of_nonneg_right hle5 (Real.sqrt_nonneg _)
    linarith
  linarith

/-! ### Claim `cl:low_correlation` (`main.tex:853-935`) -/

/-- **Claim (`cl:low_correlation`, `main.tex:853-935`)**:
Conditioned on `G_{ρ_J} = 1` and `E₂ = 1`, the conditional mutual information between `S_{ρ_J}`
and `T` given `(Z, ρ_J, B_{ρ_J})` satisfies
`I(S_{ρ_J}; T | Z, ρ_J, B_{ρ_J}, G=1, E₂=1) ≤ 4 C / l + 25 √δ_err`.
(Matches `4 C / l + 25 / n` for `δ_err = 1 / n²` unconditionally without any bound on `|τ|`.) -/
theorem cl_low_correlation {m l C : ℕ} {Q₁ : Finset (Fin m)} {α τ : Type}
    [Fintype α] [Fintype τ]
    (hl1 : 1 ≤ l) (hl4 : 4 * l ≤ Q₁.card)
    (μS : PMF α) (μT : PMF τ) (Ψ : Fin m → α → τ → ℝ)
    (M : (Fin m → α) → τ → Fin (2 ^ C))
    (E₂ : Finset (Fin m → α)) (Q₂ : (Fin m → α) → Finset (Fin m))
    {η δ_err : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hδ90 : 90 * δ_err ≤ 1)
    (hE₂ : (9 / 10 : ℝ) ≤ ∑ sVec ∈ E₂, (PMF.pi (fun _ : Fin m => μS) sVec).toReal)
    (hQ₂_sub : ∀ sVec ∈ E₂, Q₂ sVec ⊆ Q₁)
    (hQ₂_card : ∀ sVec ∈ E₂, (1 - 10 * δ_err) * (Q₁.card : ℝ) ≤ ((Q₂ sVec).card : ℝ)) :
    let ν := combBasePMF (by omega : l ≤ Q₁.card) hl1 μS μT hη0 hη1
    let hE₂_supp := comb_E2_support_nonempty (by omega : l ≤ Q₁.card) hl1 μS μT E₂ hη0 hη1
      (by linarith)
    let νE := ν.filter {ω | ω.1 ∈ E₂} hE₂_supp
    let hG_supp := comb_G_support_nonempty (by omega : l ≤ Q₁.card) hl1 μS μT E₂ Q₂ hη0 hη1
      hE₂_supp hQ₂_sub (fun sVec hs => Finset.card_pos.mp (by
        have hpos : (0 : ℝ) < (Q₂ sVec).card :=
          lt_of_lt_of_le (mul_pos (by linarith) (Nat.cast_pos.mpr (by omega))) (hQ₂_card sVec hs)
        exact_mod_cast hpos))
    let νG := νE.filter {ω | gCurVal Q₂ ω = true} hG_supp
    let Zq : CombOmega m Q₁ l α τ → ZTuple m l C α × Fin m :=
      fun ω => (zVal μT Ψ M Q₂ ω, qVal ω)
    let Bcur : CombOmega m Q₁ l α τ → Bool := fun ω => bVal μT Ψ M ω (qVal ω)
    condMutualInfo (νG.map fun ω => ((Zq ω, Bcur ω), sVal ω, ω.2.1)) ≤
      4 * (C : ℝ) / (l : ℝ) + 25 * Real.sqrt δ_err := by
  classical
  intro ν hE₂_supp νE hG_supp νG Zq Bcur
  have hlQ : l ≤ Q₁.card := by omega
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr (by omega)
  have hE_ne : ν.toOuterMeasure {ω | ω.1 ∈ E₂} ≠ 0 := by
    have hpos : 0 < (ν.toOuterMeasure {ω | ω.1 ∈ E₂}).toReal := by
      rw [combBasePMF_prob_E2 hlQ hl1 μS μT E₂ hη0 hη1]; linarith
    intro h0; rw [h0, ENNReal.toReal_zero] at hpos; exact lt_irrefl 0 hpos
  have hE_top : ν.toOuterMeasure {ω | ω.1 ∈ E₂} ≠ ⊤ := toOuterMeasure_ne_top _ _
  -- Step 1: Drop `Bcur` from conditioning into the left variable:
  -- `I_{νG}(S; T | Zq, Bcur) ≤ I_{νG}((S, Bcur); T | Zq)`.
  have hstep1 :
      condMutualInfo (νG.map fun ω => ((Zq ω, Bcur ω), sVal ω, ω.2.1)) ≤
        condMutualInfo (νG.map fun ω => (Zq ω, (sVal ω, Bcur ω), ω.2.1)) := by
    rw [fact_chain_rule νG sVal (fun ω => ω.2.1) Zq Bcur]
    linarith [condMutualInfo_nonneg (νG.map fun ω => (Zq ω, Bcur ω, ω.2.1))]
  -- Step 2: Remove conditioning on `G = true` via `Pr_{νE}[G = true] ≥ 1/2`:
  -- `I_{νG}((S, Bcur); T | Zq) ≤ 2 * (I_{νE}((S, Bcur); T | Zq) + H_{νE}(G))`.
  have hGfalse : (νE.toOuterMeasure {ω | gCurVal Q₂ ω = true}ᶜ).toReal ≤ 10 * δ_err :=
    combFilteredPMF_prob_G_false_le hlQ hl1 μS μT E₂ Q₂ hη0 hη1 (by linarith) hQ₂_sub hQ₂_card
  have hGtrue_ge : (1 / 2 : ℝ) ≤ (νE.toOuterMeasure {ω | gCurVal Q₂ ω = true}).toReal := by
    have hsumr := toOuterMeasure_toReal_add_compl νE {ω | gCurVal Q₂ ω = true}
    linarith
  have hstep2 :
      condMutualInfo (νG.map fun ω => (Zq ω, (sVal ω, Bcur ω), ω.2.1)) ≤
        2 * condMutualInfo (νE.map fun ω => (Zq ω, (sVal ω, Bcur ω), ω.2.1)) +
          2 * entropy (νE.map (gCurVal Q₂)) := by
    have hfil := prob_mul_condMutualInfo_filter_le νE (fun ω => (Zq ω, gCurVal Q₂ ω))
      (fun ω => (sVal ω, Bcur ω)) (fun ω => ω.2.1) (fun p => p.2 = true) hG_supp
    have hsame : condMutualInfo (νG.map fun ω => ((Zq ω, gCurVal Q₂ ω), (sVal ω, Bcur ω), ω.2.1)) =
        condMutualInfo (νG.map fun ω => (Zq ω, (sVal ω, Bcur ω), ω.2.1)) := by
      rw [condMutualInfo_map, condMutualInfo_map]
      have htrue : ∀ ω ∈ νG.support, gCurVal Q₂ ω = true := fun ω hω =>
        ((PMF.mem_support_filter_iff hG_supp).mp hω).1
      have e1 := entropy_map_eq_of_comp νG (F := Zq) (G := fun ω => (Zq ω, gCurVal Q₂ ω))
        (e := fun z => (z, true)) (fun _ _ h => (Prod.mk.inj h).1)
        (fun ω hω => Prod.ext rfl (htrue ω hω))
      have e2 := entropy_map_eq_of_comp νG (F := fun ω => (Zq ω, (sVal ω, Bcur ω)))
        (G := fun ω => ((Zq ω, gCurVal Q₂ ω), (sVal ω, Bcur ω)))
        (e := fun p => ((p.1, true), p.2))
        (fun _ _ h => Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).1 (Prod.mk.inj h).2)
        (fun ω hω => Prod.ext (Prod.ext rfl (htrue ω hω)) rfl)
      have e3 := entropy_map_eq_of_comp νG (F := fun ω => (Zq ω, ω.2.1))
        (G := fun ω => ((Zq ω, gCurVal Q₂ ω), ω.2.1))
        (e := fun p => ((p.1, true), p.2))
        (fun _ _ h => Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).1 (Prod.mk.inj h).2)
        (fun ω hω => Prod.ext (Prod.ext rfl (htrue ω hω)) rfl)
      have e4 := entropy_map_eq_of_comp νG (F := fun ω => (Zq ω, (sVal ω, Bcur ω), ω.2.1))
        (G := fun ω => ((Zq ω, gCurVal Q₂ ω), (sVal ω, Bcur ω), ω.2.1))
        (e := fun p => ((p.1, true), p.2))
        (fun _ _ h => Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).1 (Prod.mk.inj h).2)
        (fun ω hω => Prod.ext (Prod.ext rfl (htrue ω hω)) rfl)
      linarith
    rw [hsame] at hfil
    have hnn := condMutualInfo_nonneg (νG.map fun ω => (Zq ω, (sVal ω, Bcur ω), ω.2.1))
    have hhalf : (1 / 2 : ℝ) * condMutualInfo (νG.map fun ω => (Zq ω, (sVal ω, Bcur ω), ω.2.1)) ≤
        condMutualInfo (νE.map fun ω => ((Zq ω, gCurVal Q₂ ω), (sVal ω, Bcur ω), ω.2.1)) :=
      (mul_le_mul_of_nonneg_right hGtrue_ge hnn).trans hfil
    have hdrop := condMutualInfo_le_add_entropy_of_cond νE Zq (gCurVal Q₂)
      (fun ω => (sVal ω, Bcur ω)) (fun ω => ω.2.1)
    linarith
  -- Step 3: Bound `2 * H_{νE}(G) ≤ 25 * √δ_err`.
  have hHG : 2 * entropy (νE.map (gCurVal Q₂)) ≤ 25 * Real.sqrt δ_err := by
    have hf_eq : ((νE.map (gCurVal Q₂)) false).toReal =
        (νE.toOuterMeasure {ω | gCurVal Q₂ ω = true}ᶜ).toReal := by
      rw [PMF.map_apply, PMF.toOuterMeasure_apply, tsum_fintype, tsum_fintype]
      congr 1
      refine Finset.sum_congr rfl fun ω _ => ?_
      cases h : gCurVal Q₂ ω
      · rw [Set.indicator_of_mem (by simp [h])]; simp
      · rw [Set.indicator_of_notMem (by simp [h])]; simp
    have hf_le : ((νE.map (gCurVal Q₂)) false).toReal ≤ 1 / 2 := by rw [hf_eq]; linarith
    have hbin := binary_entropy_le_three_sqrt (νE.map (gCurVal Q₂)) hf_le
    rw [hf_eq] at hbin
    calc 2 * entropy (νE.map (gCurVal Q₂))
        ≤ 2 * (3 * Real.sqrt (νE.toOuterMeasure {ω | gCurVal Q₂ ω = true}ᶜ).toReal) :=
          mul_le_mul_of_nonneg_left hbin (by norm_num)
      _ ≤ 6 * Real.sqrt (10 * δ_err) := by
          have := Real.sqrt_le_sqrt hGfalse; linarith
      _ = (6 * Real.sqrt 10) * Real.sqrt δ_err := by rw [Real.sqrt_mul (by norm_num)]; ring
      _ ≤ 25 * Real.sqrt δ_err := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg δ_err)
          have h10 : Real.sqrt 10 ≤ 4 := by rw [Real.sqrt_le_iff]; norm_num
          linarith
  -- Step 4: Bound `I_{νE}((S, Bcur); T | Zq) ≤ C / l` via prefix telescoping.
  have htele : condMutualInfo (νE.map fun ω => (Zq ω, (sVal ω, Bcur ω), ω.2.1)) ≤
      (C : ℝ) / (l : ℝ) := by
    -- Step 4a: Reveal full `ρ` via `fact_chain_rule_mono` (since `T ⊥ ρ | Zq`).
    have hrev_rho :
        condMutualInfo (νE.map fun ω => (Zq ω, (sVal ω, Bcur ω), ω.2.1)) ≤
          condMutualInfo (νE.map fun ω => ((Zq ω, ω.2.2.1), (sVal ω, Bcur ω), ω.2.1)) := by
      refine fact_chain_rule_mono νE (fun ω => (sVal ω, Bcur ω)) (fun ω => ω.2.1) Zq
        (fun ω => ω.2.2.1) ?_
      rw [condMutualInfo_eq_expect_mutualInfo]
      refine Finset.sum_eq_zero fun zq _ => ?_
      by_cases hz : (νE.map Zq) zq = 0
      · simp [hz]
      set νz := conditionalSnd (νE.map fun ω => (Zq ω, ω)) zq
      have hmi0 : mutualInfo (νz.map fun ω => (ω.2.1, ω.2.2.1)) = 0 := by
        rcases zq with ⟨⟨msg0, j0, r0, g0, b0, sp0⟩, q0⟩
        let PRho (ρ : SeqEmb m Q₁ l) : Prop :=
          (fun a => if a.1 < j0.1 then some (ρ.1 a) else none) = r0 ∧ ρ.1 j0 = q0
        let PSTC (sVec : Fin m → α) (t : τ) (coin : Fin m → Bool) : Prop :=
          sVec ∈ E₂ ∧ M sVec t = msg0 ∧
          (fun a => (r0 a).map fun q' => decide (q' ∈ Q₂ sVec)) = g0 ∧
          (fun a => (r0 a).map fun q' => xor (optGuess μT Ψ M sVec (M sVec t) q') (coin q')) = b0 ∧
          (fun a => (r0 a).map sVec) = sp0
        have hcond_split (ω : CombOmega m Q₁ l α τ) :
            (Zq ω = ((msg0, j0, r0, g0, b0, sp0), q0) ∧ ω.1 ∈ E₂) ↔
            (ω.2.2.2.1 = j0 ∧ PRho ω.2.2.1) ∧ PSTC ω.1 ω.2.1 ω.2.2.2.2 := by
          constructor
          · rintro ⟨hZ, hE⟩
            have hm := (Prod.mk.inj (Prod.mk.inj hZ).1).1
            have hj := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hZ).1).2).1
            have hr := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hZ).1).2).2).1
            have hg :=
              (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hZ).1).2).2).2).1
            have hb := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj
              (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hZ).1).2).2).2).2).1
            have hs := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj
              (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hZ).1).2).2).2).2).2
            have hq := (Prod.mk.inj hZ).2
            refine ⟨⟨hj, by simpa [hj] using hr,
              by simpa [qVal_apply, hj] using hq⟩, hE, hm, ?_, ?_, ?_⟩
            · rw [← hg, ← hr]; funext a; dsimp only; split_ifs <;> rfl
            · rw [← hb, ← hr]; funext a; dsimp only; split_ifs <;> rfl
            · rw [← hs, ← hr]; funext a; dsimp only; split_ifs <;> rfl
          · rintro ⟨⟨hj, hr, hq⟩, hE, hm, hg, hb, hs⟩
            dsimp only [Zq]
            rw [zVal_apply, qVal_apply]
            refine ⟨Prod.ext (Prod.ext hm (Prod.ext hj (Prod.ext (by simpa [hj] using hr)
              (Prod.ext ?_ (Prod.ext ?_ ?_))))) (by simpa [hj] using hq), hE⟩
            · rw [← hg, ← hr]; funext a; dsimp only; rw [hj]; split_ifs <;> rfl
            · rw [← hb, ← hr]; funext a; dsimp only
              simp only [bVal_apply]; rw [hj]; split_ifs <;> rfl
            · rw [← hs, ← hr]; funext a; dsimp only; rw [hj]; split_ifs <;> rfl
        let wT (t : τ) : ℝ≥0∞ :=
          ∑ sVec : Fin m → α, ∑ coin : Fin m → Bool,
            if PSTC sVec t coin then
              PMF.pi (fun _ : Fin m => μS) sVec * μT t *
                (Fintype.card (SeqEmb m Q₁ l) : ℝ≥0∞)⁻¹ * (l : ℝ≥0∞)⁻¹ *
                iidBernoulli m η hη0 hη1 coin
            else 0
        let wR (ρ : SeqEmb m Q₁ l) : ℝ≥0∞ := if PRho ρ then 1 else 0
        set c := ν.toOuterMeasure {ω | ω.1 ∈ E₂} * (νE.map Zq) ((msg0, j0, r0, g0, b0, sp0), q0)
        refine mutualInfo_eq_zero_of_factor_mul (c := c) _
          (mul_ne_zero hE_ne hz) (ENNReal.mul_ne_top hE_top (PMF.apply_ne_top _ _)) wT wR
          fun t ρ => ?_
        rw [PMF.map_apply, tsum_fintype, Finset.mul_sum]
        have hstep (ω : CombOmega m Q₁ l α τ) :
            c * (if (t, ρ) = (ω.2.1, ω.2.2.1) then νz ω else 0) =
              if ω.2.1 = t ∧ ω.2.2.1 = ρ ∧ Zq ω = ((msg0, j0, r0, g0, b0, sp0), q0) ∧ ω.1 ∈ E₂
              then ν ω else 0 := by
          dsimp only [νz]
          rw [conditionalSnd_map_prodMk_apply νE Zq hz ω]
          by_cases htr : (t, ρ) = (ω.2.1, ω.2.2.1)
          · have ht : ω.2.1 = t := (Prod.mk.inj htr).1.symm
            have hr : ω.2.2.1 = ρ := (Prod.mk.inj htr).2.symm
            rw [ite_eq_left htr]
            by_cases hZ : Zq ω = ((msg0, j0, r0, g0, b0, sp0), q0)
            · rw [ite_eq_left hZ]
              by_cases hE : ω.1 ∈ E₂
              · dsimp only [c, νE]
                rw [ite_eq_left ⟨ht, hr, hZ, hE⟩, pmf_filter_apply_of_mem ν hE₂_supp hE]
                rw [mul_assoc, ENNReal.mul_div_cancel hz (PMF.apply_ne_top _ _),
                  ENNReal.mul_div_cancel hE_ne hE_top]
              · dsimp only [νE]
                simp [ht, hr, hZ, hE, pmf_filter_apply_of_notMem ν hE₂_supp hE]
            · simp [hZ]
          · have hne : ¬ (ω.2.1 = t ∧ ω.2.2.1 = ρ ∧
                Zq ω = ((msg0, j0, r0, g0, b0, sp0), q0) ∧ ω.1 ∈ E₂) :=
              fun h => htr (Prod.ext h.1.symm h.2.1.symm)
            rw [ite_eq_right htr, mul_zero, ite_eq_right hne]
        rw [Finset.sum_congr rfl fun ω _ => by convert hstep ω]
        simp_rw [hcond_split]
        simp only [Fintype.sum_prod_type]
        calc ∑ sVec, ∑ t', ∑ ρ', ∑ j', ∑ coin,
              (if t' = t ∧ ρ' = ρ ∧ (j' = j0 ∧ PRho ρ') ∧ PSTC sVec t' coin
                then ν (sVec, t', ρ', j', coin) else 0)
            = ∑ sVec, ∑ coin,
                (if PRho ρ ∧ PSTC sVec t coin then ν (sVec, t, ρ, j0, coin) else 0) := by
              refine Finset.sum_congr rfl fun sVec _ => ?_
              rw [Finset.sum_eq_single t]
              · rw [Finset.sum_eq_single ρ]
                · rw [Finset.sum_eq_single j0]
                  · refine Finset.sum_congr rfl fun coin _ => by simp
                  · intro j' _ hne; exact Finset.sum_eq_zero fun coin _ => by simp [hne]
                  · intro h; exact absurd (Finset.mem_univ j0) h
                · intro ρ' _ hne
                  exact Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun coin _ => by
                    simp [hne]
                · intro h; exact absurd (Finset.mem_univ ρ) h
              · intro t' _ hne
                exact Finset.sum_eq_zero fun ρ' _ => Finset.sum_eq_zero fun j' _ =>
                  Finset.sum_eq_zero fun coin _ => by simp [hne]
              · intro h; exact absurd (Finset.mem_univ t) h
          _ = wT t * wR ρ := by
              dsimp only [wT, wR]
              by_cases hP : PRho ρ
              · simp only [hP, true_and, ↓reduceIte, mul_one, ν, combBasePMF_apply]
              · simp [hP]
      rw [hmi0, mul_zero]
    -- Step 4b: Re-index `(Zq, ρ)` to `(J, ((ρ, M), X_{<J}))` and enlarge `(S, Bcur)` to `X_J`.
    let X (ω : CombOmega m Q₁ l α τ) (a : Fin l) : α × Bool × Bool :=
      (ω.1 (ω.2.2.1.1 a), bVal μT Ψ M ω (ω.2.2.1.1 a), decide (ω.2.2.1.1 a ∈ Q₂ ω.1))
    let F (j : Fin l) (ω : CombOmega m Q₁ l α τ) :
        (SeqEmb m Q₁ l × Fin (2 ^ C)) × (Fin l → Option (α × Bool × Bool)) :=
      ((ω.2.2.1, M ω.1 ω.2.1), fun a : Fin l => if a.1 < j.1 then some (X ω a) else none)
    let W (ω : CombOmega m Q₁ l α τ) := (ω.2.2.2.1, F ω.2.2.2.1 ω)
    have hreindex :
        condMutualInfo (νE.map fun ω => ((Zq ω, ω.2.2.1), (sVal ω, Bcur ω), ω.2.1)) =
          condMutualInfo (νE.map fun ω => (W ω, (sVal ω, Bcur ω), ω.2.1)) := by
      let enc : Fin l × ((SeqEmb m Q₁ l × Fin (2 ^ C)) × (Fin l → Option (α × Bool × Bool))) →
          (ZTuple m l C α × Fin m) × SeqEmb m Q₁ l :=
        fun ⟨j, ⟨ρ, msg⟩, px⟩ =>
          (((msg, j,
              fun a => if a.1 < j.1 then some (ρ.1 a) else none,
              fun a => (px a).map (·.2.2),
              fun a => (px a).map (·.2.1),
              fun a => (px a).map (·.1)), ρ.1 j), ρ)
      have henc_inj : Function.Injective enc := by
        rintro ⟨j1, ⟨ρ1, m1⟩, px1⟩ ⟨j2, ⟨ρ2, m2⟩, px2⟩ h
        have hρ : ρ1 = ρ2 := (Prod.mk.inj h).2
        have hZ := (Prod.mk.inj (Prod.mk.inj h).1).1
        have hm : m1 = m2 := (Prod.mk.inj hZ).1
        have hj : j1 = j2 := (Prod.mk.inj (Prod.mk.inj hZ).2).1
        have hg := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hZ).2).2).2).1
        have hb :=
          (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hZ).2).2).2).2).1
        have hs :=
          (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hZ).2).2).2).2).2
        refine Prod.ext hj (Prod.ext (Prod.ext hρ hm) (funext fun a => ?_))
        have hga := congrFun hg a
        have hba := congrFun hb a
        have hsa := congrFun hs a
        cases h1 : px1 a <;> cases h2 : px2 a
        · dsimp only; rw [h1, h2]
        · simp [h1, h2] at hsa
        · simp [h1, h2] at hsa
        · rename_i v1 v2
          simp only [h1, h2, Option.map_some, Option.some.injEq] at hsa hba hga
          dsimp only; rw [h1, h2]
          exact congrArg some (Prod.ext hsa (Prod.ext hba hga))
      have henc_eq (ω : CombOmega m Q₁ l α τ) : enc (W ω) = (Zq ω, ω.2.2.1) := by
        dsimp only [enc, W, F, X, Zq]
        rw [zVal_apply, qVal_apply]
        refine Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl
          (Prod.ext ?_ (Prod.ext ?_ ?_))))) rfl) rfl <;>
          (funext a; dsimp only; split_ifs <;> rfl)
      rw [condMutualInfo_map, condMutualInfo_map]
      have e1 := entropy_map_eq_of_comp νE (F := W) (G := fun ω => (Zq ω, ω.2.2.1))
        (e := enc) henc_inj (fun ω _ => (henc_eq ω).symm)
      have e2 := entropy_map_eq_of_comp νE (F := fun ω => (W ω, (sVal ω, Bcur ω)))
        (G := fun ω => ((Zq ω, ω.2.2.1), (sVal ω, Bcur ω)))
        (e := Prod.map enc id) (henc_inj.prodMap Function.injective_id)
        (fun ω _ => Prod.ext (henc_eq ω).symm rfl)
      have e3 := entropy_map_eq_of_comp νE (F := fun ω => (W ω, ω.2.1))
        (G := fun ω => ((Zq ω, ω.2.2.1), ω.2.1))
        (e := Prod.map enc id) (henc_inj.prodMap Function.injective_id)
        (fun ω _ => Prod.ext (henc_eq ω).symm rfl)
      have e4 := entropy_map_eq_of_comp νE (F := fun ω => (W ω, (sVal ω, Bcur ω), ω.2.1))
        (G := fun ω => ((Zq ω, ω.2.2.1), (sVal ω, Bcur ω), ω.2.1))
        (e := Prod.map enc id) (henc_inj.prodMap Function.injective_id)
        (fun ω _ => Prod.ext (henc_eq ω).symm rfl)
      linarith
    have henlarge :
        condMutualInfo (νE.map fun ω => (W ω, (sVal ω, Bcur ω), ω.2.1)) ≤
          condMutualInfo (νE.map fun ω => (W ω, X ω ω.2.2.2.1, ω.2.1)) :=
      condMutualInfo_le_of_comp_left νE W (fun ω => X ω ω.2.2.2.1) (fun ω => ω.2.1)
        (fun _ x => (x.1, x.2.1))
    -- Step 4c: Average over uniform independent `J : Fin l`.
    have havg :
        condMutualInfo (νE.map fun ω => (W ω, X ω ω.2.2.2.1, ω.2.1)) =
          (l : ℝ)⁻¹ * ∑ j : Fin l, condMutualInfo (νE.map fun ω => (F j ω, X ω j, ω.2.1)) := by
      have hl_ne : (l : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : l ≠ 0)
      have hνE_j (sVec : Fin m → α) (t : τ) (ρ : SeqEmb m Q₁ l) (j₁ j₂ : Fin l)
          (coin : Fin m → Bool) :
          νE (sVec, t, ρ, j₁, coin) = νE (sVec, t, ρ, j₂, coin) := by
        by_cases hE : sVec ∈ E₂
        · dsimp only [νE]
          rw [pmf_filter_apply_of_mem ν hE₂_supp (show (sVec, t, ρ, j₁,
            coin) ∈ {ω | ω.1 ∈ E₂} from hE),
            pmf_filter_apply_of_mem ν hE₂_supp (show (sVec, t, ρ, j₂,
              coin) ∈ {ω | ω.1 ∈ E₂} from hE),
            combBasePMF_apply, combBasePMF_apply]
        · dsimp only [νE]
          rw [pmf_filter_apply_of_notMem ν hE₂_supp (show (sVec, t, ρ, j₁,
            coin) ∉ {ω | ω.1 ∈ E₂} from hE),
            pmf_filter_apply_of_notMem ν hE₂_supp (show (sVec, t, ρ, j₂,
              coin) ∉ {ω | ω.1 ∈ E₂} from hE)]
      have hsum_j (j : Fin l) (g : (Fin m → α) → τ → SeqEmb m Q₁ l → (Fin m → Bool) → ℝ≥0∞) :
          ∑ ω : CombOmega m Q₁ l α τ, g ω.1 ω.2.1 ω.2.2.1 ω.2.2.2.2 * νE ω =
            (l : ℝ≥0∞) * ∑ ω : CombOmega m Q₁ l α τ,
              if ω.2.2.2.1 = j then g ω.1 ω.2.1 ω.2.2.1 ω.2.2.2.2 * νE ω else 0 := by
        simp only [Fintype.sum_prod_type]
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun sVec _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ρ _ => ?_
        have hrhs : ∑ j' : Fin l, ∑ coin : Fin m → Bool,
              (if j' = j then g sVec t ρ coin * νE (sVec, t, ρ, j', coin) else 0) =
            ∑ coin : Fin m → Bool, g sVec t ρ coin * νE (sVec, t, ρ, j, coin) := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro j' _ hne; exact Finset.sum_eq_zero fun coin _ => by simp [hne]
          · intro h; exact absurd (Finset.mem_univ j) h
        rw [hrhs]
        rw [Finset.sum_congr rfl (fun j' _ => Finset.sum_congr rfl fun coin _ => by
          rw [hνE_j sVec t ρ j' j coin])]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [condMutualInfo_eq_expect_mutualInfo, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [condMutualInfo_eq_expect_mutualInfo, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      have hprob_w : (νE.map (F j)) w = (l : ℝ≥0∞) * (νE.map W) (j, w) := by
        rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
        have h1 := hsum_j j (fun sVec t ρ coin =>
          if w = F j (sVec, t, ρ, j, coin) then 1 else 0)
        have hlhs : ∑ ω : CombOmega m Q₁ l α τ, (if w = F j ω then νE ω else 0) =
            ∑ ω : CombOmega m Q₁ l α τ,
              (if w = F j (ω.1, ω.2.1, ω.2.2.1, j, ω.2.2.2.2) then 1 else 0) * νE ω := by
          refine Finset.sum_congr rfl fun ⟨sVec, t, ρ, j', coin⟩ _ => by
            dsimp only [F, X]; simp only [bVal_apply]; split_ifs <;> simp
        have hrhs : ∑ ω : CombOmega m Q₁ l α τ,
              (if ω.2.2.2.1 = j then
                (if w = F j (ω.1, ω.2.1, ω.2.2.1, j, ω.2.2.2.2) then 1 else 0) * νE ω else 0) =
            ∑ ω : CombOmega m Q₁ l α τ, (if (j, w) = W ω then νE ω else 0) := by
          refine Finset.sum_congr rfl fun ⟨sVec, t, ρ, j', coin⟩ _ => ?_
          by_cases hj' : j' = j
          · subst hj'
            by_cases hw : w = F j' (sVec, t, ρ, j', coin)
            · simp [W, hw]
            · have hne : (j', w) ≠ W (sVec, t, ρ, j', coin) := fun h => hw (Prod.mk.inj h).2
              simp [hw, hne]
          · have hne : (j, w) ≠ W (sVec, t, ρ, j', coin) := fun h => hj' (Prod.mk.inj h).1.symm
            simp [hj', hne]
        calc _ = ∑ ω : CombOmega m Q₁ l α τ,
                (if w = F j (ω.1, ω.2.1, ω.2.2.1, j, ω.2.2.2.2) then 1 else 0) * νE ω := by
                convert hlhs
          _ = (l : ℝ≥0∞) * ∑ ω : CombOmega m Q₁ l α τ,
                (if ω.2.2.2.1 = j then
                  (if w = F j (ω.1, ω.2.1, ω.2.2.1, j, ω.2.2.2.2) then 1 else 0) * νE ω
                else 0) := h1
          _ = _ := by convert congrArg ((l : ℝ≥0∞) * ·) hrhs
      have hprob_r : ((νE.map W) (j, w)).toReal = (l : ℝ)⁻¹ * ((νE.map (F j)) w).toReal := by
        rw [hprob_w, ENNReal.toReal_mul, ENNReal.toReal_natCast, ← mul_assoc,
          inv_mul_cancel₀ hl_pos.ne', one_mul]
      rw [hprob_r, mul_assoc]
      congr 1
      by_cases hw : (νE.map (F j)) w = 0
      · simp [hw]
      have hjw : (νE.map W) (j, w) ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hprob_w; exact hw hprob_w
      congr 2
      ext ⟨x, t⟩
      rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
      simp_rw [conditionalSnd_map_prodMk_apply νE W hjw,
        conditionalSnd_map_prodMk_apply νE (F j) hw]
      have hnum1 : ∑ ω : CombOmega m Q₁ l α τ,
            (if (x, t) = (X ω ω.2.2.2.1, ω.2.1) then
              (if W ω = (j, w) then νE ω else 0) / (νE.map W) (j, w) else 0) =
          (∑ ω : CombOmega m Q₁ l α τ,
            if ω.2.2.2.1 = j then
              (if (x, t) = (X (ω.1, ω.2.1, ω.2.2.1, j, ω.2.2.2.2) j, ω.2.1) ∧
                  F j (ω.1, ω.2.1, ω.2.2.1, j, ω.2.2.2.2) = w then 1 else 0) * νE ω
            else 0) / (νE.map W) (j, w) := by
        rw [ENNReal.sum_div]
        refine Finset.sum_congr rfl fun ⟨sVec, t', ρ, j', coin⟩ _ => ?_
        by_cases hj' : j' = j
        · subst hj'
          by_cases h1 : (x, t) = (X (sVec, t', ρ, j', coin) j', t') <;>
            by_cases h2 : F j' (sVec, t', ρ, j', coin) = w
          · simp [W, h1, h2]
          · have hne : W (sVec, t', ρ, j', coin) ≠ (j', w) := fun h => h2 (Prod.mk.inj h).2
            simp [h1, h2, hne]
          · simp [W, h1, h2]
          · simp [W, h1, h2]
        · have hne : W (sVec, t', ρ, j', coin) ≠ (j, w) := fun h => hj' (Prod.mk.inj h).1
          simp [hj', hne]
      have hnum2 : ∑ ω : CombOmega m Q₁ l α τ,
            (if (x, t) = (X ω j, ω.2.1) then
              (if F j ω = w then νE ω else 0) / (νE.map (F j)) w else 0) =
          (∑ ω : CombOmega m Q₁ l α τ,
            (if (x, t) = (X (ω.1, ω.2.1, ω.2.2.1, j, ω.2.2.2.2) j, ω.2.1) ∧
                F j (ω.1, ω.2.1, ω.2.2.1, j, ω.2.2.2.2) = w then 1 else 0) * νE ω) /
            (νE.map (F j)) w := by
        rw [ENNReal.sum_div]
        refine Finset.sum_congr rfl fun ⟨sVec, t', ρ, j', coin⟩ _ => ?_
        change (if (x, t) = (X (sVec, t', ρ, j, coin) j, t') then
            (if F j (sVec, t', ρ, j, coin) = w then νE (sVec, t', ρ, j', coin) else 0) /
              (νE.map (F j)) w else 0) =
          (if (x, t) = (X (sVec, t', ρ, j, coin) j, t') ∧ F j (sVec, t', ρ, j, coin) = w
            then 1 else 0) * νE (sVec, t', ρ, j', coin) / (νE.map (F j)) w
        by_cases h1 : (x, t) = (X (sVec, t', ρ, j, coin) j, t')
        · by_cases h2 : F j (sVec, t', ρ, j, coin) = w
          · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h1, h2⟩, one_mul]
          · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (fun h => h2 h.2), zero_mul]
        · rw [ite_eq_right h1, ite_eq_right (fun h => h1 h.1), zero_mul, ENNReal.zero_div]
      have hs := hsum_j j (fun sVec t' ρ coin =>
        if (x, t) = (X (sVec, t', ρ, j, coin) j, t') ∧ F j (sVec, t', ρ, j, coin) = w
        then 1 else 0)
      calc _ = (∑ ω : CombOmega m Q₁ l α τ,
              if ω.2.2.2.1 = j then
                (if (x, t) = (X (ω.1, ω.2.1, ω.2.2.1, j, ω.2.2.2.2) j, ω.2.1) ∧
                    F j (ω.1, ω.2.1, ω.2.2.1, j, ω.2.2.2.2) = w then 1 else 0) * νE ω
              else 0) / (νE.map W) (j, w) := by convert hnum1
        _ = (∑ ω : CombOmega m Q₁ l α τ,
              (if (x, t) = (X (ω.1, ω.2.1, ω.2.2.1, j, ω.2.2.2.2) j, ω.2.1) ∧
                  F j (ω.1, ω.2.1, ω.2.2.1, j, ω.2.2.2.2) = w then 1 else 0) * νE ω) /
              (νE.map (F j)) w := by
              rw [hprob_w, hs, ENNReal.mul_div_mul_left _ _ hl_ne (ENNReal.natCast_ne_top _)]
        _ = _ := by convert hnum2.symm
    -- Step 4d: Telescope with `condMutualInfo_prefix_telescope` and bound `I_{νE}(X; T | ρ, M) ≤
    -- C`.
    have htelescope := condMutualInfo_prefix_telescope νE (fun ω => (ω.2.2.1, M ω.1 ω.2.1))
      X (fun ω => ω.2.1)
    have hX_le_C :
        condMutualInfo (νE.map fun ω => ((ω.2.2.1, M ω.1 ω.2.1), X ω, ω.2.1)) ≤ (C : ℝ) := by
      -- Data processing: given `(ρ, M)`, `X` is a deterministic function of `(coin, sVec)`.
      let fX : (SeqEmb m Q₁ l × Fin (2 ^ C)) → ((Fin m → Bool) × (Fin m → α)) →
          (Fin l → α × Bool × Bool) := fun ⟨ρ, msg⟩ ⟨coin, sVec⟩ a =>
        (sVec (ρ.1 a), xor (optGuess μT Ψ M sVec msg (ρ.1 a)) (coin (ρ.1 a)),
          decide (ρ.1 a ∈ Q₂ sVec))
      have hdp : condMutualInfo (νE.map fun ω => ((ω.2.2.1, M ω.1 ω.2.1), X ω, ω.2.1)) ≤
          condMutualInfo (νE.map fun ω => ((ω.2.2.1, M ω.1 ω.2.1), (ω.2.2.2.2, ω.1), ω.2.1)) :=
        condMutualInfo_le_of_comp_left νE (fun ω => (ω.2.2.1, M ω.1 ω.2.1))
          (fun ω => (ω.2.2.2.2, ω.1)) (fun ω => ω.2.1) fX
      have hsplit := fact_chain_rule νE (fun ω => ω.2.2.2.2) (fun ω => ω.2.1)
        (fun ω => (ω.2.2.1, M ω.1 ω.2.1)) (fun ω => ω.1)
      -- Show `I_{νE}(coin; T | (ρ, M), sVec) = 0` via `mutualInfo_eq_zero_of_factor_mul`.
      have hcoin0 : condMutualInfo (νE.map fun ω =>
          (((ω.2.2.1, M ω.1 ω.2.1), ω.1), ω.2.2.2.2, ω.2.1)) = 0 := by
        rw [condMutualInfo_eq_expect_mutualInfo]
        refine Finset.sum_eq_zero fun ⟨⟨ρ0, msg0⟩, sVec0⟩ _ => ?_
        by_cases hz : (νE.map fun ω => ((ω.2.2.1, M ω.1 ω.2.1), ω.1)) ((ρ0, msg0), sVec0) = 0
        · simp [hz]
        set νz := conditionalSnd
          (νE.map fun ω => (((ω.2.2.1, M ω.1 ω.2.1), ω.1), ω)) ((ρ0, msg0), sVec0)
        have hmi0 : mutualInfo (νz.map fun ω => (ω.2.2.2.2, ω.2.1)) = 0 := by
          set c := ν.toOuterMeasure {ω | ω.1 ∈ E₂} *
            (νE.map fun ω => ((ω.2.2.1, M ω.1 ω.2.1), ω.1)) ((ρ0, msg0), sVec0)
          let fC (coin : Fin m → Bool) : ℝ≥0∞ := iidBernoulli m η hη0 hη1 coin
          let gT (t : τ) : ℝ≥0∞ :=
            if sVec0 ∈ E₂ ∧ M sVec0 t = msg0 then
              PMF.pi (fun _ : Fin m => μS) sVec0 * μT t *
                (Fintype.card (SeqEmb m Q₁ l) : ℝ≥0∞)⁻¹
            else 0
          refine mutualInfo_eq_zero_of_factor_mul (c := c) _
            (mul_ne_zero hE_ne hz) (ENNReal.mul_ne_top hE_top (PMF.apply_ne_top _ _)) fC gT
            fun coin t => ?_
          rw [PMF.map_apply, tsum_fintype, Finset.mul_sum]
          have hstep (ω : CombOmega m Q₁ l α τ) :
              c * (if (coin, t) = (ω.2.2.2.2, ω.2.1) then νz ω else 0) =
                if ω.1 = sVec0 ∧ ω.2.1 = t ∧ ω.2.2.1 = ρ0 ∧ ω.2.2.2.2 = coin ∧
                    M sVec0 t = msg0 ∧ sVec0 ∈ E₂
                then ν ω else 0 := by
            dsimp only [νz]
            rw [conditionalSnd_map_prodMk_apply νE
              (fun ω => ((ω.2.2.1, M ω.1 ω.2.1), ω.1)) hz ω]
            by_cases hct : (coin, t) = (ω.2.2.2.2, ω.2.1)
            · have hc' : ω.2.2.2.2 = coin := (Prod.mk.inj hct).1.symm
              have ht' : ω.2.1 = t := (Prod.mk.inj hct).2.symm
              rw [ite_eq_left hct]
              by_cases hW : ((ω.2.2.1, M ω.1 ω.2.1), ω.1) = ((ρ0, msg0), sVec0)
              · have hs' : ω.1 = sVec0 := (Prod.mk.inj hW).2
                have hρ' : ω.2.2.1 = ρ0 := (Prod.mk.inj (Prod.mk.inj hW).1).1
                have hm' : M sVec0 t = msg0 := by
                  rw [← hs', ← ht']; exact (Prod.mk.inj (Prod.mk.inj hW).1).2
                rw [ite_eq_left hW]
                by_cases hE : sVec0 ∈ E₂
                · have hE' : ω.1 ∈ E₂ := hs' ▸ hE
                  dsimp only [c, νE]
                  rw [ite_eq_left ⟨hs', ht', hρ', hc', hm', hE⟩,
                    pmf_filter_apply_of_mem ν hE₂_supp hE']
                  rw [mul_assoc, ENNReal.mul_div_cancel hz (PMF.apply_ne_top _ _),
                    ENNReal.mul_div_cancel hE_ne hE_top]
                · have hE' : ω.1 ∉ E₂ := hs' ▸ hE
                  dsimp only [νE]
                  simp [hE, pmf_filter_apply_of_notMem ν hE₂_supp hE']
              · have hne : ¬ (ω.1 = sVec0 ∧ ω.2.1 = t ∧ ω.2.2.1 = ρ0 ∧ ω.2.2.2.2 = coin ∧
                    M sVec0 t = msg0 ∧ sVec0 ∈ E₂) := fun h => hW (by
                  rw [h.1, h.2.1, h.2.2.1, h.2.2.2.2.1])
                rw [ite_eq_right hW, ENNReal.zero_div, mul_zero, ite_eq_right hne]
            · have hne : ¬ (ω.1 = sVec0 ∧ ω.2.1 = t ∧ ω.2.2.1 = ρ0 ∧ ω.2.2.2.2 = coin ∧
                  M sVec0 t = msg0 ∧ sVec0 ∈ E₂) :=
                fun h => hct (Prod.ext h.2.2.2.1.symm h.2.1.symm)
              rw [ite_eq_right hct, mul_zero, ite_eq_right hne]
          rw [Finset.sum_congr rfl fun ω _ => by convert hstep ω]
          simp only [Fintype.sum_prod_type]
          rw [Finset.sum_eq_single sVec0]
          · rw [Finset.sum_eq_single t]
            · rw [Finset.sum_eq_single ρ0]
              · have hj_sum : ∑ j' : Fin l, ∑ c' : Fin m → Bool,
                    (if sVec0 = sVec0 ∧ t = t ∧ ρ0 = ρ0 ∧ c' = coin ∧
                        M sVec0 t = msg0 ∧ sVec0 ∈ E₂
                      then ν (sVec0, t, ρ0, j', c') else 0) =
                    ∑ _j' : Fin l,
                      if sVec0 ∈ E₂ ∧ M sVec0 t = msg0 then
                        PMF.pi (fun _ : Fin m => μS) sVec0 * μT t *
                          (Fintype.card (SeqEmb m Q₁ l) : ℝ≥0∞)⁻¹ * (l : ℝ≥0∞)⁻¹ *
                          iidBernoulli m η hη0 hη1 coin else 0 := by
                  refine Finset.sum_congr rfl fun j' _ => ?_
                  rw [Finset.sum_eq_single coin]
                  · by_cases hEM : sVec0 ∈ E₂ ∧ M sVec0 t = msg0
                    · simp [hEM, ν, combBasePMF_apply]
                    · rw [ite_eq_right (fun h => hEM ⟨h.2.2.2.2.2, h.2.2.2.2.1⟩),
                        ite_eq_right hEM]
                  · intro c' _ hne; simp [hne]
                  · intro h; exact absurd (Finset.mem_univ coin) h
                rw [hj_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                have hl_ne : (l : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : l ≠ 0)
                dsimp only [fC, gT]
                by_cases hEM : sVec0 ∈ E₂ ∧ M sVec0 t = msg0
                · rw [ite_eq_left hEM, ite_eq_left hEM]
                  calc (l : ℝ≥0∞) * (PMF.pi (fun _ : Fin m => μS) sVec0 * μT t *
                          (Fintype.card (SeqEmb m Q₁ l) : ℝ≥0∞)⁻¹ * (l : ℝ≥0∞)⁻¹ *
                          iidBernoulli m η hη0 hη1 coin)
                      = ((l : ℝ≥0∞) * (l : ℝ≥0∞)⁻¹) * (iidBernoulli m η hη0 hη1 coin *
                          (PMF.pi (fun _ : Fin m => μS) sVec0 * μT t *
                            (Fintype.card (SeqEmb m Q₁ l) : ℝ≥0∞)⁻¹)) := by ring
                    _ = _ := by
                        rw [ENNReal.mul_inv_cancel hl_ne (ENNReal.natCast_ne_top _), one_mul]
                · simp [hEM]
              · intro ρ' _ hne
                exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hne]
              · intro h; exact absurd (Finset.mem_univ ρ0) h
            · intro t' _ hne
              exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
                Finset.sum_eq_zero fun _ _ => by simp [hne]
            · intro h; exact absurd (Finset.mem_univ t) h
          · intro s' _ hne
            exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
              Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hne]
          · intro h; exact absurd (Finset.mem_univ sVec0) h
        rw [hmi0, mul_zero]
      -- Bound `I_{νE}(sVec; T | ρ, M) ≤ C` via two chain rules on `I_{νE}((T, M); sVec | ρ)`.
      have hsVec_le_C :
          condMutualInfo (νE.map fun ω => ((ω.2.2.1, M ω.1 ω.2.1), ω.1, ω.2.1)) ≤ (C : ℝ) := by
        rw [condMutualInfo_symm]
        have hcr1 := fact_chain_rule νE (fun ω => ω.2.1) (fun ω => ω.1)
          (fun ω => ω.2.2.1) (fun ω => M ω.1 ω.2.1)
        have hcr2 := fact_chain_rule νE (fun ω => M ω.1 ω.2.1) (fun ω => ω.1)
          (fun ω => ω.2.2.1) (fun ω => ω.2.1)
        have hswap_TM :
            condMutualInfo (νE.map fun ω => (ω.2.2.1, (ω.2.1, M ω.1 ω.2.1), ω.1)) =
            condMutualInfo (νE.map fun ω => (ω.2.2.1, (M ω.1 ω.2.1, ω.2.1), ω.1)) := by
          rw [condMutualInfo_symm, condMutualInfo_symm νE _ (fun ω => (M ω.1 ω.2.1, ω.2.1))]
          exact condMutualInfo_map_congr νE (fun ω => ω.2.2.1) (fun ω => ω.1)
            (e := Prod.swap) Prod.swap_injective (fun _ _ => rfl)
        have hM_nn := condMutualInfo_nonneg
          (νE.map fun ω => (ω.2.2.1, M ω.1 ω.2.1, ω.1))
        -- `I_{νE}(T; sVec | ρ) = 0`: under `νE`, `sVec ⊥ T | ρ`!
        have hT_indep : condMutualInfo (νE.map fun ω => (ω.2.2.1, ω.2.1, ω.1)) = 0 := by
          rw [condMutualInfo_eq_expect_mutualInfo]
          refine Finset.sum_eq_zero fun ρ0 _ => ?_
          by_cases hz : (νE.map fun ω => ω.2.2.1) ρ0 = 0
          · simp [hz]
          set νz := conditionalSnd (νE.map fun ω => (ω.2.2.1, ω)) ρ0
          have hmi0 : mutualInfo (νz.map fun ω => (ω.2.1, ω.1)) = 0 := by
            set c := ν.toOuterMeasure {ω | ω.1 ∈ E₂} * (νE.map fun ω => ω.2.2.1) ρ0
            let fT (t : τ) : ℝ≥0∞ := μT t
            let gS (sVec : Fin m → α) : ℝ≥0∞ :=
              if sVec ∈ E₂ then
                PMF.pi (fun _ : Fin m => μS) sVec * (Fintype.card (SeqEmb m Q₁ l) : ℝ≥0∞)⁻¹
              else 0
            refine mutualInfo_eq_zero_of_factor_mul (c := c) _
              (mul_ne_zero hE_ne hz) (ENNReal.mul_ne_top hE_top (PMF.apply_ne_top _ _)) fT gS
              fun t sVec => ?_
            rw [PMF.map_apply, tsum_fintype, Finset.mul_sum]
            have hstep (ω : CombOmega m Q₁ l α τ) :
                c * (if (t, sVec) = (ω.2.1, ω.1) then νz ω else 0) =
                  if ω.1 = sVec ∧ ω.2.1 = t ∧ ω.2.2.1 = ρ0 ∧ sVec ∈ E₂ then ν ω else 0 := by
              dsimp only [νz]
              rw [conditionalSnd_map_prodMk_apply νE (fun ω => ω.2.2.1) hz ω]
              by_cases hts : (t, sVec) = (ω.2.1, ω.1)
              · have ht' : ω.2.1 = t := (Prod.mk.inj hts).1.symm
                have hs' : ω.1 = sVec := (Prod.mk.inj hts).2.symm
                rw [ite_eq_left hts]
                by_cases hρ' : ω.2.2.1 = ρ0
                · rw [ite_eq_left hρ']
                  by_cases hE : sVec ∈ E₂
                  · have hE' : ω.1 ∈ E₂ := hs' ▸ hE
                    dsimp only [c, νE]
                    rw [ite_eq_left ⟨hs', ht', hρ', hE⟩, pmf_filter_apply_of_mem ν hE₂_supp hE']
                    rw [mul_assoc, ENNReal.mul_div_cancel hz (PMF.apply_ne_top _ _),
                      ENNReal.mul_div_cancel hE_ne hE_top]
                  · have hE' : ω.1 ∉ E₂ := hs' ▸ hE
                    dsimp only [νE]
                    simp [hE, pmf_filter_apply_of_notMem ν hE₂_supp hE']
                · simp [hρ']
              · have hne : ¬ (ω.1 = sVec ∧ ω.2.1 = t ∧ ω.2.2.1 = ρ0 ∧ sVec ∈ E₂) :=
                  fun h => hts (Prod.ext h.2.1.symm h.1.symm)
                rw [ite_eq_right hts, mul_zero, ite_eq_right hne]
            rw [Finset.sum_congr rfl fun ω _ => by convert hstep ω]
            simp only [Fintype.sum_prod_type]
            rw [Finset.sum_eq_single sVec]
            · rw [Finset.sum_eq_single t]
              · rw [Finset.sum_eq_single ρ0]
                · by_cases hE : sVec ∈ E₂
                  · simp only [hE, and_self, ↓reduceIte, ν, combBasePMF_apply]
                    have hc1 : ∑ coin : Fin m → Bool, iidBernoulli m η hη0 hη1 coin = 1 := by
                      have h := (iidBernoulli m η hη0 hη1).tsum_coe
                      rwa [tsum_fintype] at h
                    have hsum_j : ∑ _j' : Fin l, ∑ coin : Fin m → Bool,
                          PMF.pi (fun _ : Fin m => μS) sVec * μT t *
                            (Fintype.card (SeqEmb m Q₁ l) : ℝ≥0∞)⁻¹ * (l : ℝ≥0∞)⁻¹ *
                            iidBernoulli m η hη0 hη1 coin =
                        (l : ℝ≥0∞) * (PMF.pi (fun _ : Fin m => μS) sVec * μT t *
                          (Fintype.card (SeqEmb m Q₁ l) : ℝ≥0∞)⁻¹ * (l : ℝ≥0∞)⁻¹) := by
                      have hinner : ∑ coin : Fin m → Bool,
                            PMF.pi (fun _ : Fin m => μS) sVec * μT t *
                              (Fintype.card (SeqEmb m Q₁ l) : ℝ≥0∞)⁻¹ * (l : ℝ≥0∞)⁻¹ *
                              iidBernoulli m η hη0 hη1 coin =
                          PMF.pi (fun _ : Fin m => μS) sVec * μT t *
                            (Fintype.card (SeqEmb m Q₁ l) : ℝ≥0∞)⁻¹ * (l : ℝ≥0∞)⁻¹ := by
                        rw [← Finset.mul_sum, hc1, mul_one]
                      simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                        nsmul_eq_mul]
                    rw [hsum_j]
                    have hl_ne : (l : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : l ≠ 0)
                    dsimp only [fT, gS]
                    simp only [hE, ↓reduceIte]
                    calc (l : ℝ≥0∞) * (PMF.pi (fun _ : Fin m => μS) sVec * μT t *
                            (Fintype.card (SeqEmb m Q₁ l) : ℝ≥0∞)⁻¹ * (l : ℝ≥0∞)⁻¹)
                        = ((l : ℝ≥0∞) * (l : ℝ≥0∞)⁻¹) * (μT t *
                            (PMF.pi (fun _ : Fin m => μS) sVec *
                              (Fintype.card (SeqEmb m Q₁ l) : ℝ≥0∞)⁻¹)) := by ring
                      _ = _ := by
                          rw [ENNReal.mul_inv_cancel hl_ne (ENNReal.natCast_ne_top _), one_mul]
                  · simp [hE, fT, gS]
                · intro ρ' _ hne
                  exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hne]
                · intro h; exact absurd (Finset.mem_univ ρ0) h
              · intro t' _ hne
                exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
                  Finset.sum_eq_zero fun _ _ => by simp [hne]
              · intro h; exact absurd (Finset.mem_univ t) h
            · intro s' _ hne
              exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
                Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hne]
            · intro h; exact absurd (Finset.mem_univ sVec) h
          rw [hmi0, mul_zero]
        -- `I_{νE}(M; sVec | (ρ, T)) ≤ H_{νE}(M) ≤ C`.
        have hM_le_C :
            condMutualInfo (νE.map fun ω => ((ω.2.2.1, ω.2.1), M ω.1 ω.2.1, ω.1)) ≤ (C : ℝ) := by
          have hcm := condMutualInfo_map νE (fun ω => (ω.2.2.1, ω.2.1))
            (fun ω => M ω.1 ω.2.1) (fun ω => ω.1)
          have hce1 : conditionalEntropy (νE.map fun ω => ((ω.2.2.1, ω.2.1), M ω.1 ω.2.1)) ≤
              entropy (νE.map fun ω => M ω.1 ω.2.1) := by
            have := conditionalEntropy_le_entropy_map_snd
              (νE.map fun ω => ((ω.2.2.1, ω.2.1), M ω.1 ω.2.1))
            have hm : (νE.map fun ω => ((ω.2.2.1, ω.2.1), M ω.1 ω.2.1)).map Prod.snd =
                νE.map fun ω => M ω.1 ω.2.1 := by rw [PMF.map_comp]; rfl
            rwa [hm] at this
          have hce2 : 0 ≤ conditionalEntropy
              (νE.map fun ω => (((ω.2.2.1, ω.2.1), ω.1), M ω.1 ω.2.1)) :=
            conditionalEntropy_nonneg _
          have hdef1 : entropy (νE.map fun ω => ((ω.2.2.1, ω.2.1), M ω.1 ω.2.1)) -
                entropy (νE.map fun ω => (ω.2.2.1, ω.2.1)) =
              conditionalEntropy (νE.map fun ω => ((ω.2.2.1, ω.2.1), M ω.1 ω.2.1)) := by
            rw [conditionalEntropy]
            have hf : (νE.map fun ω => ((ω.2.2.1, ω.2.1), M ω.1 ω.2.1)).map Prod.fst =
                νE.map fun ω => (ω.2.2.1, ω.2.1) := by rw [PMF.map_comp]; rfl
            rw [hf]
          have hdef2 : entropy (νE.map fun ω => ((ω.2.2.1, ω.2.1), M ω.1 ω.2.1, ω.1)) -
                entropy (νE.map fun ω => ((ω.2.2.1, ω.2.1), ω.1)) =
              conditionalEntropy (νE.map fun ω => (((ω.2.2.1, ω.2.1), ω.1), M ω.1 ω.2.1)) := by
            rw [conditionalEntropy]
            have hf : (νE.map fun ω => (((ω.2.2.1, ω.2.1), ω.1), M ω.1 ω.2.1)).map Prod.fst =
                νE.map fun ω => ((ω.2.2.1, ω.2.1), ω.1) := by rw [PMF.map_comp]; rfl
            have hre := entropy_map_eq_of_comp νE
              (F := fun ω => ((ω.2.2.1, ω.2.1), M ω.1 ω.2.1, ω.1))
              (G := fun ω => (((ω.2.2.1, ω.2.1), ω.1), M ω.1 ω.2.1))
              (e := fun p => ((p.1, p.2.2), p.2.1))
              (fun _ _ h => Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).1
                (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj (Prod.mk.inj h).1).2))
              (fun _ _ => rfl)
            rw [hf, hre]
          have hlog : entropy (νE.map fun ω => M ω.1 ω.2.1) ≤ (C : ℝ) := by
            have := entropy_le_log_card (νE.map fun ω => M ω.1 ω.2.1)
            rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
              Real.logb_self_eq_one (by norm_num), mul_one] at this
            exact this
          linarith
        linarith
      linarith
    calc condMutualInfo (νE.map fun ω => (Zq ω, (sVal ω, Bcur ω), ω.2.1))
        ≤ condMutualInfo (νE.map fun ω => ((Zq ω, ω.2.2.1), (sVal ω, Bcur ω), ω.2.1)) := hrev_rho
      _ = condMutualInfo (νE.map fun ω => (W ω, (sVal ω, Bcur ω), ω.2.1)) := hreindex
      _ ≤ condMutualInfo (νE.map fun ω => (W ω, X ω ω.2.2.2.1, ω.2.1)) := henlarge
      _ = (l : ℝ)⁻¹ * ∑ j : Fin l, condMutualInfo (νE.map fun ω => (F j ω, X ω j, ω.2.1)) := havg
      _ = (l : ℝ)⁻¹ * condMutualInfo (νE.map fun ω => ((ω.2.2.1, M ω.1 ω.2.1), X ω, ω.2.1)) := by
          rw [htelescope]
      _ ≤ (l : ℝ)⁻¹ * (C : ℝ) := mul_le_mul_of_nonneg_left hX_le_C (inv_nonneg.mpr hl_pos.le)
      _ = (C : ℝ) / (l : ℝ) := by rw [div_eq_inv_mul]
  have hCl_nn : 0 ≤ (C : ℝ) / (l : ℝ) := div_nonneg (Nat.cast_nonneg C) hl_pos.le
  have h24 : 2 * ((C : ℝ) / (l : ℝ)) ≤ 4 * (C : ℝ) / (l : ℝ) := by
    rw [mul_div_assoc]; linarith
  linarith

end Papers.arxiv_2510_17717
