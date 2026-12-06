module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xianrui Zhang, "Differentiation theorems for
   BV functions of several variables, and applications", arXiv:2505.01300 (October 2025 revision),
   https://arxiv.org/abs/2505.01300. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original author
   is implied. See README.md. -/

public import Papers.arxiv_2505_01300.FundamentalTheorem

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Characterization of Joint Absolute Continuity and Equality Criteria

This module establishes the equality characterizations in the Lebesgue differentiation bounds for
jointly monotone and Hardy-Krause bounded variation functions, together with the total-variation
formulation of joint absolute continuity.

## Main declarations

* `Papers.arxiv_2505_01300.IsJointMonotoneOn.integral_jointDeriv_eq_of_sub_rect`,
  `Papers.arxiv_2505_01300.IsJointMonotoneOn.isJointAbsContinuousOn_iff_integral_jointDeriv_eq`.
* `Papers.arxiv_2505_01300.isJointAbsContinuousOn_iff_eTotalVariation`,
  `Papers.arxiv_2505_01300.IsJointAbsContinuousOn.totalVariation_left`,
  `Papers.arxiv_2505_01300.IsJointBVOn.isJointAbsContinuousOn_iff_totalVariation_left`.
* `Papers.arxiv_2505_01300.IsJointBVOn.isJointAbsContinuousOn_iff_integral_abs_jointDeriv_eq`.

## Source correspondence

Formalized from `main.tex` (Section 1, Corollary 1.3 and remark
at lines 141–148, Corollary 1.6 at lines 171–176; Section 2.3 at lines 574–630; Section 2.6,
Lemma 2.4 and Proof of Corollary 1.6 at lines 755–841).
-/

public section

open Filter Set MeasureTheory
open scoped Topology BoxIntegral ENNReal Function

namespace Papers.arxiv_2505_01300

section CorollariesAndTotalVariation

variable {n : ℕ}

/-! ### Characterization of absolute continuity via derivatives and total variation -/

private lemma volume_Icc_lt_top'' (a b : Fin n → ℝ) : volume (Icc a b) < ⊤ := by
  rw [Real.volume_Icc_pi]
  exact ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top

/-- If `f` is jointly monotone increasing on `Icc a b` (`a ≤ b`) and
`∫ x in Icc a b, jointDeriv f x = jointIncrement f a b`, then the same equality holds on every
sub-rectangle `Icc c d ⊆ Icc a b` (`c ≤ d`). -/
theorem IsJointMonotoneOn.integral_jointDeriv_eq_of_sub_rect {f : (Fin n → ℝ) → ℝ}
    {a b c d : Fin n → ℝ} (hf : IsJointMonotoneOn f (Icc a b)) (hab : a ≤ b)
    (heq : ∫ x in Icc a b, jointDeriv f x = jointIncrement f a b)
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    ∫ x in Icc c d, jointDeriv f x = jointIncrement f c d := by
  have hint : IntegrableOn (jointDeriv f) (Icc a b) volume := hf.integrableOn_jointDeriv
  let G : (Fin n → ℝ) → ℝ := fun y ↦ ∫ u in Icc a y, jointDeriv f u
  let H : (Fin n → ℝ) → ℝ := fun y ↦ jointIncrement f a y - G y
  have hH_inc : ∀ u v, u ∈ Icc a b → v ∈ Icc a b → u ≤ v →
      jointIncrement H u v = jointIncrement f u v - ∫ z in Icc u v, jointDeriv f z := by
    intro u v hu hv huv
    have hH_def : H = (fun y ↦ jointIncrement f a y) - G := rfl
    rw [hH_def, jointIncrement_sub, jointIncrement_jointIncrement_left,
      jointIncrement_setIntegral_Icc_of_integrableOn hint hu hv huv]
  have hH_mono : IsJointMonotoneOn H (Icc a b) := by
    rw [isJointMonotoneOn_iff]
    intro u v hu hv huv
    rw [hH_inc u v hu hv huv, sub_nonneg]
    have hf_uv : IsJointMonotoneOn f (Icc u v) := hf.mono (Icc_subset_Icc hu.1 hv.2)
    exact hf_uv.integral_jointDeriv_le huv
  have hH_tot : totalVariation H a b = 0 := by
    rw [hH_mono.totalVariation_eq hab Subset.rfl,
      hH_inc a b (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab, heq, sub_self]
  have hH_bv : IsJointBVOn H a b := hH_mono.isJointBVOn hab Subset.rfl
  have hc_mem : c ∈ Icc a b := ⟨hac, hcd.trans hdb⟩
  have hd_mem : d ∈ Icc a b := ⟨hac.trans hcd, hdb⟩
  have hcd_le : 0 ≤ jointIncrement H c d := hH_mono.nonneg hc_mem hd_mem hcd
  have hcd_ge : jointIncrement H c d ≤ 0 := by
    have htv_le : totalVariation H c d ≤ totalVariation H a b :=
      totalVariation_mono_rect hH_bv hac hdb
    rw [hH_tot] at htv_le
    exact (le_abs_self _).trans
      ((jointIncrement_abs_le_totalVariation (hH_bv.mono_rect hac hdb) hcd).trans htv_le)
  have hcd_zero : jointIncrement H c d = 0 := le_antisymm hcd_ge hcd_le
  rw [hH_inc c d hc_mem hd_mem hcd] at hcd_zero
  linarith

/-- A jointly monotone increasing function `f` on `Icc a b` (`a ≤ b`) is jointly absolutely
continuous on `Icc a b` if and only if `∫ x in Icc a b, jointDeriv f x = jointIncrement f a b`.
-/
theorem IsJointMonotoneOn.isJointAbsContinuousOn_iff_integral_jointDeriv_eq
    {f : (Fin n → ℝ) → ℝ} {a b : Fin n → ℝ} (hf : IsJointMonotoneOn f (Icc a b))
    (hab : a ≤ b) :
    IsJointAbsContinuousOn f a b ↔ ∫ x in Icc a b, jointDeriv f x = jointIncrement f a b := by
  refine ⟨fun h ↦ h.integral_jointDeriv_eq hab, fun heq ↦ ?_⟩
  have hint : IntegrableOn (jointDeriv f) (Icc a b) volume := hf.integrableOn_jointDeriv
  have hG_ac : IsJointAbsContinuousOn (fun y ↦ ∫ u in Icc a y, jointDeriv f u) a b :=
    isJointAbsContinuousOn_setIntegral_Icc hint
  rw [isJointAbsContinuousOn_iff] at hG_ac ⊢
  intro ε hε
  obtain ⟨δ, hδ, hspec⟩ := hG_ac ε hε
  refine ⟨δ, hδ, fun m c d hcd hsub hdisj hvol ↦ ?_⟩
  have heq_sub : ∀ k, jointIncrement f (c k) (d k) =
      jointIncrement (fun y ↦ ∫ u in Icc a y, jointDeriv f u) (c k) (d k) := by
    intro k
    have hck := hsub k (left_mem_Icc.mpr (hcd k))
    have hdk := hsub k (right_mem_Icc.mpr (hcd k))
    rw [jointIncrement_setIntegral_Icc_of_integrableOn hint hck hdk (hcd k),
      hf.integral_jointDeriv_eq_of_sub_rect hab heq hck.1 (hcd k) hdk.2]
  simp_rw [heq_sub]
  exact hspec m c d hcd hsub hdisj hvol

/-- Without requiring bounded variation upfront, `f` is jointly absolutely continuous on `Icc a b`
if and only if for every `ε > 0` there exists `δ > 0` such that the sum of
`eTotalVariation f (c k) (d k)` over any finite interior-disjoint sub-rectangle family of total
volume `< δ` is strictly less than `ENNReal.ofReal ε`. -/
theorem isJointAbsContinuousOn_iff_eTotalVariation (f : (Fin n → ℝ) → ℝ) (a b : Fin n → ℝ) :
    IsJointAbsContinuousOn f a b ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ (m : ℕ) (c d : Fin m → Fin n → ℝ),
          (∀ k, c k ≤ d k) →
          (∀ k, Icc (c k) (d k) ⊆ Icc a b) →
          Pairwise (Disjoint on fun k ↦ interior (Icc (c k) (d k))) →
          ∑ k : Fin m, volume.real (Icc (c k) (d k)) < δ →
          ∑ k : Fin m, eTotalVariation f (c k) (d k) < ENNReal.ofReal ε := by
  constructor
  · intro hf ε hε
    have hbv_ab : IsJointBVOn f a b := hf.isJointBVOn
    rw [isJointAbsContinuousOn_iff] at hf
    obtain ⟨δ, hδ, hspec⟩ := hf (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun m c d hcd hsub hdisj hvol ↦ ?_⟩
    let halfBound := ENNReal.ofReal (ε / 2)
    have hle_sum : ∑ k : Fin m, eTotalVariation f (c k) (d k) ≤ halfBound := by
      refine ENNReal.le_of_forall_pos_le_add fun r hr htop ↦ ?_
      cases m with
      | zero => simp
      | succ m₀ =>
        have hstep : ∀ k : Fin (m₀ + 1), ∀ η : ℝ, 0 < η →
            ∃ (p : ℕ) (u v : Fin p → Fin n → ℝ),
              (∀ j, u j ≤ v j) ∧
              (∀ j, Icc (u j) (v j) ⊆ Icc (c k) (d k)) ∧
              Pairwise (Disjoint on fun j ↦ interior (Icc (u j) (v j))) ∧
              eTotalVariation f (c k) (d k) ≤
                (∑ j : Fin p, ENNReal.ofReal |jointIncrement f (u j) (v j)|) +
                  ENNReal.ofReal η := by
          intro k η hη
          have hbv : IsJointBVOn f (c k) (d k) :=
            hbv_ab.mono_rect (hsub k (left_mem_Icc.mpr (hcd k))).1
              (hsub k (right_mem_Icc.mpr (hcd k))).2
          have hfin : eTotalVariation f (c k) (d k) ≠ ⊤ := hbv.eTotalVariation_ne_top
          by_cases hz : eTotalVariation f (c k) (d k) = 0
          · exact ⟨0, Fin.elim0, Fin.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0,
              fun j ↦ j.elim0, by rw [hz]; exact zero_le⟩
          · have hlt : (eTotalVariation f (c k) (d k)).toReal - η <
                (eTotalVariation f (c k) (d k)).toReal := sub_lt_self _ hη
            have hlt_enn : ENNReal.ofReal ((eTotalVariation f (c k) (d k)).toReal - η) <
                eTotalVariation f (c k) (d k) := by
              have htoReal_pos : 0 < (eTotalVariation f (c k) (d k)).toReal :=
                ENNReal.toReal_pos hz hfin
              calc
                ENNReal.ofReal ((eTotalVariation f (c k) (d k)).toReal - η)
                    < ENNReal.ofReal (eTotalVariation f (c k) (d k)).toReal :=
                  ENNReal.ofReal_lt_ofReal_iff htoReal_pos |>.mpr hlt
                _ = eTotalVariation f (c k) (d k) := ENNReal.ofReal_toReal hfin
            have hlt_sup : ENNReal.ofReal ((eTotalVariation f (c k) (d k)).toReal - η) <
                ⨆ (p : ℕ) (u : Fin p → Fin n → ℝ) (v : Fin p → Fin n → ℝ)
                  (_ : ∀ j, u j ≤ v j) (_ : ∀ j, Icc (u j) (v j) ⊆ Icc (c k) (d k))
                  (_ : Pairwise (Disjoint on fun j ↦ interior (Icc (u j) (v j)))),
                  ∑ j : Fin p, ENNReal.ofReal |jointIncrement f (u j) (v j)| := by
              simpa only [← eTotalVariation_eq_iSup_pairwiseDisjoint_interior] using hlt_enn
            obtain ⟨p, hp⟩ := lt_iSup_iff.mp hlt_sup
            obtain ⟨u, hu⟩ := lt_iSup_iff.mp hp
            obtain ⟨v, hv⟩ := lt_iSup_iff.mp hu
            obtain ⟨huv, h1⟩ := lt_iSup_iff.mp hv
            obtain ⟨huv_sub, h2⟩ := lt_iSup_iff.mp h1
            obtain ⟨huv_disj, h3⟩ := lt_iSup_iff.mp h2
            refine ⟨p, u, v, huv, huv_sub, huv_disj, ?_⟩
            rw [← ENNReal.ofReal_toReal hfin]
            have hle_add : (eTotalVariation f (c k) (d k)).toReal ≤
                (∑ j : Fin p, |jointIncrement f (u j) (v j)|) + η := by
              rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _] at h3
              have h3_le : (eTotalVariation f (c k) (d k)).toReal - η ≤
                  ∑ j : Fin p, |jointIncrement f (u j) (v j)| := by
                by_cases hnn : 0 ≤ (eTotalVariation f (c k) (d k)).toReal - η
                · have hsum_pos : 0 < ∑ j : Fin p, |jointIncrement f (u j) (v j)| := by
                    by_contra h0
                    have hle0 : ∑ j : Fin p, |jointIncrement f (u j) (v j)| = 0 :=
                      le_antisymm (not_lt.mp h0) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
                    rw [hle0, ENNReal.ofReal_zero] at h3
                    exact h3.not_ge zero_le
                  exact ((ENNReal.ofReal_lt_ofReal_iff hsum_pos).mp h3).le
                · have hneg : (eTotalVariation f (c k) (d k)).toReal - η ≤ 0 := (not_le.mp hnn).le
                  exact hneg.trans (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
              linarith
            calc
              ENNReal.ofReal (eTotalVariation f (c k) (d k)).toReal
                  ≤ ENNReal.ofReal ((∑ j : Fin p, |jointIncrement f (u j) (v j)|) + η) :=
                  ENNReal.ofReal_le_ofReal hle_add
              _ = (∑ j : Fin p, ENNReal.ofReal |jointIncrement f (u j) (v j)|) +
                    ENNReal.ofReal η := by
                  rw [ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hη.le,
                    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _]
        let η : ℝ := min (r : ℝ) 1 / (m₀ + 1 : ℝ)
        have hη_pos : 0 < η := div_pos (lt_min hr zero_lt_one) (by positivity)
        choose p u v huv huv_sub huv_disj happrox using fun k ↦ hstep k η hη_pos
        let κ := Σ k : Fin (m₀ + 1), Fin (p k)
        let K := Fintype.card κ
        let e : Fin K ≃ κ := (Fintype.equivFin κ).symm
        let uAll : Fin K → Fin n → ℝ := fun q ↦ u (e q).1 (e q).2
        let vAll : Fin K → Fin n → ℝ := fun q ↦ v (e q).1 (e q).2
        have huvAll : ∀ q, uAll q ≤ vAll q := fun q ↦ huv (e q).1 (e q).2
        have hsubAll : ∀ q, Icc (uAll q) (vAll q) ⊆ Icc a b := fun q ↦
          (huv_sub (e q).1 (e q).2).trans (hsub (e q).1)
        have hdisjAll : Pairwise (Disjoint on fun q ↦ interior (Icc (uAll q) (vAll q))) := by
          intro q₁ q₂ hne
          have he_ne : e q₁ ≠ e q₂ := fun h ↦ hne (e.injective h)
          by_cases hk : (e q₁).1 = (e q₂).1
          · rcases hq₁ : e q₁ with ⟨k₁, j₁⟩
            rcases hq₂ : e q₂ with ⟨k₂, j₂⟩
            rw [hq₁, hq₂] at hk he_ne
            dsimp only at hk
            subst hk
            have hj_ne : j₁ ≠ j₂ := fun h ↦ he_ne (congrArg (Sigma.mk k₁) h)
            change Disjoint (interior (Icc (u (e q₁).1 (e q₁).2) (v (e q₁).1 (e q₁).2)))
              (interior (Icc (u (e q₂).1 (e q₂).2) (v (e q₂).1 (e q₂).2)))
            rw [hq₁, hq₂]
            exact huv_disj k₁ hj_ne
          · exact (hdisj hk).mono (interior_mono (huv_sub _ _)) (interior_mono (huv_sub _ _))
        have hvolAll : ∑ q : Fin K, volume.real (Icc (uAll q) (vAll q)) < δ := by
          have hsum_split : (∑ q : Fin K, volume.real (Icc (uAll q) (vAll q))) =
              ∑ k : Fin (m₀ + 1), ∑ j : Fin (p k), volume.real (Icc (u k j) (v k j)) := by
            have hsig := Fintype.sum_sigma
              (fun kj : κ ↦ volume.real (Icc (u kj.1 kj.2) (v kj.1 kj.2)))
            rw [← hsig]
            exact Fintype.sum_equiv e (fun q ↦ volume.real (Icc (uAll q) (vAll q)))
              (fun kj ↦ volume.real (Icc (u kj.1 kj.2) (v kj.1 kj.2))) (fun _ ↦ rfl)
          have hvol_k : ∀ k : Fin (m₀ + 1),
              ∑ j : Fin (p k), volume.real (Icc (u k j) (v k j)) ≤
                volume.real (Icc (c k) (d k)) := by
            intro k
            rw [← measureReal_iUnion_Icc_eq_sum (u k) (v k) (huv_disj k)]
            exact measureReal_mono (iUnion_subset (huv_sub k)) (volume_Icc_lt_top'' _ _).ne
          rw [hsum_split]
          exact (Finset.sum_le_sum fun k _ ↦ hvol_k k).trans_lt hvol
        have hinc_all := hspec K uAll vAll huvAll hsubAll hdisjAll hvolAll
        have hsum_inc_eq : ∑ q : Fin K, ENNReal.ofReal |jointIncrement f (uAll q) (vAll q)| =
            ∑ k : Fin (m₀ + 1), ∑ j : Fin (p k),
              ENNReal.ofReal |jointIncrement f (u k j) (v k j)| := by
          have hsig := Fintype.sum_sigma
            (fun kj : κ ↦ ENNReal.ofReal |jointIncrement f (u kj.1 kj.2) (v kj.1 kj.2)|)
          rw [← hsig]
          exact Fintype.sum_equiv e
            (fun q ↦ ENNReal.ofReal |jointIncrement f (uAll q) (vAll q)|)
            (fun kj ↦ ENNReal.ofReal |jointIncrement f (u kj.1 kj.2) (v kj.1 kj.2)|)
            (fun _ ↦ rfl)
        have hsum_inc_le : ∑ k : Fin (m₀ + 1), ∑ j : Fin (p k),
              ENNReal.ofReal |jointIncrement f (u k j) (v k j)| ≤ halfBound := by
          rw [← hsum_inc_eq, ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _]
          exact ENNReal.ofReal_le_ofReal hinc_all.le
        have htot_r : ∑ _ : Fin (m₀ + 1), ENNReal.ofReal η ≤ (r : ℝ≥0∞) := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          have hη_le : ((m₀ + 1 : ℕ) : ℝ) * η ≤ (r : ℝ) := by
            dsimp only [η]
            have hne : ((m₀ + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            have hcast : (m₀ + 1 : ℝ) = ((m₀ + 1 : ℕ) : ℝ) := by norm_cast
            rw [hcast, mul_div_cancel₀ _ hne]
            exact min_le_left _ _
          exact (ENNReal.ofReal_le_ofReal hη_le).trans_eq ENNReal.ofReal_coe_nnreal
        calc
          ∑ k : Fin (m₀ + 1), eTotalVariation f (c k) (d k)
              ≤ ∑ k : Fin (m₀ + 1),
                  ((∑ j : Fin (p k), ENNReal.ofReal |jointIncrement f (u k j) (v k j)|) +
                    ENNReal.ofReal η) :=
              Finset.sum_le_sum fun k _ ↦ happrox k
          _ = (∑ k : Fin (m₀ + 1), ∑ j : Fin (p k),
                  ENNReal.ofReal |jointIncrement f (u k j) (v k j)|) +
                ∑ _ : Fin (m₀ + 1), ENNReal.ofReal η :=
              Finset.sum_add_distrib
          _ ≤ halfBound + r := add_le_add hsum_inc_le htot_r
    exact hle_sum.trans_lt (ENNReal.ofReal_lt_ofReal_iff hε |>.mpr (half_lt_self hε))
  · intro h
    rw [isJointAbsContinuousOn_iff]
    intro ε hε
    obtain ⟨δ, hδ, hspec⟩ := h ε hε
    refine ⟨δ, hδ, fun m c d hcd hsub hdisj hvol ↦ ?_⟩
    have hlt := hspec m c d hcd hsub hdisj hvol
    have hle : ∑ k : Fin m, ENNReal.ofReal |jointIncrement f (c k) (d k)| ≤
        ∑ k : Fin m, eTotalVariation f (c k) (d k) :=
      Finset.sum_le_sum fun k _ ↦ ofReal_abs_jointIncrement_le_eTotalVariation f (hcd k)
    have hlt_ofReal : ENNReal.ofReal (∑ k : Fin m, |jointIncrement f (c k) (d k)|) <
        ENNReal.ofReal ε := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _]
      exact hle.trans_lt hlt
    exact (ENNReal.ofReal_lt_ofReal_iff hε).mp hlt_ofReal

/-- If `f` is jointly absolutely continuous on `Icc a b`, then `x ↦ totalVariation f a x` is
also jointly absolutely continuous on `Icc a b`. -/
theorem IsJointAbsContinuousOn.totalVariation_left {f : (Fin n → ℝ) → ℝ} {a b : Fin n → ℝ}
    (hf : IsJointAbsContinuousOn f a b) :
    IsJointAbsContinuousOn (fun x ↦ totalVariation f a x) a b := by
  have hbv : IsJointBVOn f a b := hf.isJointBVOn
  have hext := (isJointAbsContinuousOn_iff_eTotalVariation f a b).mp hf
  rw [isJointAbsContinuousOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, hspec⟩ := hext ε hε
  refine ⟨δ, hδ, fun m c d hcd hsub hdisj hvol ↦ ?_⟩
  have hinc_eq : ∀ k : Fin m,
      |jointIncrement (fun x ↦ totalVariation f a x) (c k) (d k)| =
        totalVariation f (c k) (d k) := by
    intro k
    have hck := hsub k (left_mem_Icc.mpr (hcd k))
    have hdk := hsub k (right_mem_Icc.mpr (hcd k))
    rw [jointIncrement_totalVariation_left hbv hck.1 (hcd k) hdk.2,
      abs_of_nonneg (totalVariation_nonneg f (c k) (d k))]
  simp_rw [hinc_eq]
  have hlt := hspec m c d hcd hsub hdisj hvol
  have hfin : ∀ k ∈ (Finset.univ : Finset (Fin m)), eTotalVariation f (c k) (d k) ≠ ⊤ := fun k _ ↦
    ((Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ k)).trans_lt
      (hlt.trans ENNReal.ofReal_lt_top)).ne
  have htoReal : ∑ k : Fin m, totalVariation f (c k) (d k) =
      (∑ k : Fin m, eTotalVariation f (c k) (d k)).toReal := by
    simp only [totalVariation_def]
    exact (ENNReal.toReal_sum hfin).symm
  rw [htoReal, ← ENNReal.toReal_ofReal hε.le]
  exact ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hlt

/-- For a function `f` of bounded variation on `Icc a b`, `f` is jointly absolutely continuous on
`Icc a b` if and only if `x ↦ totalVariation f a x` is jointly absolutely continuous on `Icc a b`.
-/
theorem IsJointBVOn.isJointAbsContinuousOn_iff_totalVariation_left {f : (Fin n → ℝ) → ℝ}
    {a b : Fin n → ℝ} (hf : IsJointBVOn f a b) :
    IsJointAbsContinuousOn f a b ↔
      IsJointAbsContinuousOn (fun x ↦ totalVariation f a x) a b := by
  refine ⟨fun h ↦ h.totalVariation_left, fun hg ↦ ?_⟩
  rw [isJointAbsContinuousOn_iff] at hg ⊢
  intro ε hε
  obtain ⟨δ, hδ, hspec⟩ := hg ε hε
  refine ⟨δ, hδ, fun m c d hcd hsub hdisj hvol ↦ ?_⟩
  have hlt := hspec m c d hcd hsub hdisj hvol
  have hle : ∀ k : Fin m, |jointIncrement f (c k) (d k)| ≤
      |jointIncrement (fun x ↦ totalVariation f a x) (c k) (d k)| := by
    intro k
    have hck := hsub k (left_mem_Icc.mpr (hcd k))
    have hdk := hsub k (right_mem_Icc.mpr (hcd k))
    rw [jointIncrement_totalVariation_left hf hck.1 (hcd k) hdk.2,
      abs_of_nonneg (totalVariation_nonneg f (c k) (d k))]
    exact jointIncrement_abs_le_totalVariation (hf.mono_rect hck.1 hdk.2) (hcd k)
  exact (Finset.sum_le_sum fun k _ ↦ hle k).trans_lt hlt

/-- For a function `f` of Hardy-Krause bounded variation on `Icc a b`, `f` is jointly absolutely
continuous on `Icc a b` if and only if
`∫ x in Icc a b, |jointDeriv f x| = totalVariation f a b`. -/
theorem IsJointBVOn.isJointAbsContinuousOn_iff_integral_abs_jointDeriv_eq
    {f : (Fin n → ℝ) → ℝ} {a b : Fin n → ℝ} (hf : IsJointBVOn f a b) :
    IsJointAbsContinuousOn f a b ↔ ∫ x in Icc a b, |jointDeriv f x| = totalVariation f a b := by
  by_cases hab : a ≤ b
  · constructor
    · intro hac
      refine le_antisymm hf.integral_abs_jointDeriv_le_totalVariation ?_
      have hf_int : IntegrableOn (jointDeriv f) (Icc a b) volume := hf.integrableOn_jointDeriv
      have hrect : ∀ u v : Fin n → ℝ, u ∈ Icc a b → v ∈ Icc a b → u ≤ v →
          ∫ x in Icc u v, jointDeriv f x = jointIncrement f u v := by
        intro u v hu hv huv
        exact (hac.mono_rect hu.1 hv.2).integral_jointDeriv_eq huv
      have h_le_ofReal :
          eTotalVariation f a b ≤ ENNReal.ofReal (∫ x in Icc a b, |jointDeriv f x|) := by
        rw [eTotalVariation_eq_iSup_pairwiseDisjoint_interior]
        refine iSup_le fun m ↦ iSup_le fun c ↦ iSup_le fun d ↦
          iSup_le fun hcd ↦ iSup_le fun hsub ↦ iSup_le fun hdisj ↦ ?_
        have hsum_le : ∑ k : Fin m, |jointIncrement f (c k) (d k)| ≤
            ∫ x in Icc a b, |jointDeriv f x| := by
          have hcell : ∀ k : Fin m,
              |jointIncrement f (c k) (d k)| ≤ ∫ x in Icc (c k) (d k), |jointDeriv f x| := by
            intro k
            have hck := hsub k (left_mem_Icc.mpr (hcd k))
            have hdk := hsub k (right_mem_Icc.mpr (hcd k))
            rw [← hrect (c k) (d k) hck hdk (hcd k)]
            exact Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
          have hcongr_k : ∀ k : Fin m,
              ∫ x in Icc (c k) (d k), |jointDeriv f x| =
                ∫ x in interior (Icc (c k) (d k)), |jointDeriv f x| := by
            intro k
            refine setIntegral_congr_set ?_
            rw [ae_eq_set]
            refine ⟨volume_Icc_sdiff_interior (c k) (d k), ?_⟩
            rw [Set.sdiff_eq_empty.mpr interior_subset, measure_empty]
          have hsum_int :
              ∑ k : Fin m, ∫ x in Icc (c k) (d k), |jointDeriv f x| =
                ∫ x in ⋃ k : Fin m, interior (Icc (c k) (d k)), |jointDeriv f x| := by
            simp_rw [hcongr_k]
            rw [← integral_iUnion_fintype (fun _ ↦ measurableSet_interior) hdisj
              (fun k ↦ IntegrableOn.mono_set hf_int.abs (interior_subset.trans (hsub k)))]
          have hmono_int :
              ∫ x in ⋃ k : Fin m, interior (Icc (c k) (d k)), |jointDeriv f x| ≤
                ∫ x in Icc a b, |jointDeriv f x| :=
            setIntegral_mono_set hf_int.abs (ae_of_all _ fun _ ↦ abs_nonneg _)
              (Eventually.of_forall fun _ hx ↦
                (iUnion_subset fun k ↦ interior_subset.trans (hsub k)) hx)
          exact (Finset.sum_le_sum fun k _ ↦ hcell k).trans (hsum_int.trans_le hmono_int)
        rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _]
        exact ENNReal.ofReal_le_ofReal hsum_le
      rw [totalVariation_def]
      exact ENNReal.toReal_le_of_le_ofReal (integral_nonneg fun _ ↦ abs_nonneg _) h_le_ofReal
    · intro heq
      rw [hf.isJointAbsContinuousOn_iff_totalVariation_left]
      let g : (Fin n → ℝ) → ℝ := fun x ↦ totalVariation f a x
      have hg_mono : IsJointMonotoneOn g (Icc a b) := isJointMonotoneOn_totalVariation_left hf
      rw [hg_mono.isJointAbsContinuousOn_iff_integral_jointDeriv_eq hab]
      have hge : jointIncrement g a b ≤ ∫ x in Icc a b, jointDeriv g x := by
        rw [jointIncrement_totalVariation_left hf le_rfl hab le_rfl, ← heq]
        exact integral_mono_ae hf.integrableOn_jointDeriv.abs hg_mono.integrableOn_jointDeriv
          hf.ae_abs_jointDeriv_le
      exact le_antisymm (hg_mono.integral_jointDeriv_le hab) hge
  · have hnot : ¬∀ i, a i < b i := fun h ↦ hab (fun i ↦ (h i).le)
    rw [Set.Icc_eq_empty hab, setIntegral_empty, totalVariation_eq_zero_of_not_lt f hnot]
    exact iff_of_true (isJointAbsContinuousOn_of_not_lt f hnot) rfl

end CorollariesAndTotalVariation

end Papers.arxiv_2505_01300
