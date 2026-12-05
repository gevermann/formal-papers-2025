module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mattia Morbello, "Moduli space of
   connections on rational irregular curves", arXiv:2511.04561,
   https://arxiv.org/abs/2511.04561. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2511.04561/README.md.
-/

public import Papers.arxiv_2511_04561.ThreefoldBlowup

import all Papers.arxiv_2511_04561.BlowupSurfacesF1
import all Papers.arxiv_2511_04561.CurveBlowups
import all Papers.arxiv_2511_04561.ExtensionBundle
import all Papers.arxiv_2511_04561.ThreefoldBlowup
import all Papers.arxiv_2511_04561.ThreefoldContraction
import Mathlib.Tactic.LinearCombination

/-!
# Special Surface Fiber over `t = 0` of `BlowupThreefoldXTilde` (`Theorem 4.25 (ii)`)

Constructs the shared surface-blow-up and divisor-exclusion helpers together with the genuine
full-preimage surface fiber equivalences over `t = 0` for the unpunctured blow-up
`BlowupThreefoldXTilde κ` and `CompactModuliSpace κ` over `ℙ¹_ℂ` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Shared surface-blow-up and divisor-exclusion helpers:**
   `blowupCurveEquivSurface`, `notMem_strictWX_of_chart`, `bl4F1Proj_notMem_centers_of_proj_ne`.
2. **Fiber over `t = 0` (`Theorem 4.25 (ii)`):**
   `stratumA0 κ`, `stratumB01 κ`, `fiberZero_eq_union`, `stratumA0_inter_stratumB01_nonempty`,
   `xTildeA0EquivBl4F1 : xTildeA0 κ ≃ Bl4F1 0 (-κ.κ₀) (-β_+) (-β_-)`, and
   `xTildeB01EquivBl2InfNearF1 : xTildeB01 κ ≃ Bl2InfNearF1 0 (-1) 0 κ.κ₁`.
-/

public section

open Complex Matrix
open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2511_04561

noncomputable section

/-! ### 0. Shared Surface-Blow-up and Divisor-Exclusion Helpers -/

/-- Unified bijection builder identifying a full strict-transform surface `S ⊆ X̃` over a
rational curve `C ⊆ M̃` with a blown-up Hirzebruch surface `B → HirzebruchSurface 1` whose
blow-up centers lie on the fibers over `p1Zero` and `p1Inf`. -/
def blowupCurveEquivSurface {κ : SpectralData} {B : Type}
    (S : Set (BlowupThreefoldXTilde κ)) (C : Set BlowupMTilde)
    (bProj : B → HirzebruchSurface 1) (bProj_surj : Function.Surjective bProj)
    (bProj_inj : ∀ x₁ x₂ : B, bProj x₁ = bProj x₂ →
      hirzebruchProj (bProj x₁) ≠ p1Zero → hirzebruchProj (bProj x₁) ≠ p1Inf → x₁ = x₂)
    (eH : {x₀ : CompactThreefoldX // compactThreefoldProj x₀ ∈ C} ≃ HirzebruchSurface 1)
    (hSC : ∀ x ∈ S, compactThreefoldProj (xTildeProj x) ∈ C)
    (hOff : ∀ x : S,
      hirzebruchProj (eH ⟨xTildeProj x.1, hSC x.1 x.2⟩) ≠ p1Zero →
      hirzebruchProj (eH ⟨xTildeProj x.1, hSC x.1 x.2⟩) ≠ p1Inf →
      compactThreefoldProj (xTildeProj x.1) ∉ mtQ0 ∪ mtQ1 ∪ mtQInf ∪ mtAInf)
    (hBack : ∀ h : HirzebruchSurface 1,
      hirzebruchProj h ≠ p1Zero → hirzebruchProj h ≠ p1Inf →
      ∃ hx : compactThreefoldProj (eH.symm h).1 ∉ mtQ0 ∪ mtQ1 ∪ mtQInf ∪ mtAInf,
        Quotient.mk (xTildeSetoid κ) (.plain ⟨(eH.symm h).1, hx⟩) ∈ S)
    (eZero : {x : S // hirzebruchProj (eH ⟨xTildeProj x.1, hSC x.1 x.2⟩) = p1Zero} ≃
      {b : B // hirzebruchProj (bProj b) = p1Zero})
    (eInf : {x : S // hirzebruchProj (eH ⟨xTildeProj x.1, hSC x.1 x.2⟩) = p1Inf} ≃
      {b : B // hirzebruchProj (bProj b) = p1Inf}) : S ≃ B :=
  let toF (x : S) : B := by
    classical
    exact if hz : hirzebruchProj (eH ⟨xTildeProj x.1, hSC x.1 x.2⟩) = p1Zero then
      (eZero ⟨x, hz⟩).1
    else if hi : hirzebruchProj (eH ⟨xTildeProj x.1, hSC x.1 x.2⟩) = p1Inf then
      (eInf ⟨x, hi⟩).1
    else (bProj_surj (eH ⟨xTildeProj x.1, hSC x.1 x.2⟩)).choose
  let invF (b : B) : S := by
    classical
    exact if hz : hirzebruchProj (bProj b) = p1Zero then (eZero.symm ⟨b, hz⟩).1
    else if hi : hirzebruchProj (bProj b) = p1Inf then (eInf.symm ⟨b, hi⟩).1
    else ⟨Quotient.mk (xTildeSetoid κ) (.plain ⟨(eH.symm (bProj b)).1,
      (hBack (bProj b) hz hi).choose⟩), (hBack (bProj b) hz hi).choose_spec⟩
  { toFun := toF
    invFun := invF
    left_inv x := by
      classical
      by_cases hz : hirzebruchProj (eH ⟨xTildeProj x.1, hSC x.1 x.2⟩) = p1Zero
      · have hto : toF x = (eZero ⟨x, hz⟩).1 := by
          dsimp only [toF]; exact dite_eq_left_of_eq_true (eq_true hz)
        rw [hto]; dsimp only [invF]
        rw [dite_eq_left_of_eq_true (eq_true (eZero ⟨x, hz⟩).2)]
        exact congrArg Subtype.val (eZero.left_inv ⟨x, hz⟩)
      · by_cases hi : hirzebruchProj (eH ⟨xTildeProj x.1, hSC x.1 x.2⟩) = p1Inf
        · have hto : toF x = (eInf ⟨x, hi⟩).1 := by
            dsimp only [toF]
            rw [dite_eq_right_of_eq_false (eq_false hz), dite_eq_left_of_eq_true (eq_true hi)]
          rw [hto]; dsimp only [invF]
          rw [dite_eq_right_of_eq_false (eq_false (fun h0 ↦
              p1Zero_ne_p1Inf (h0.symm.trans (eInf ⟨x, hi⟩).2))),
            dite_eq_left_of_eq_true (eq_true (eInf ⟨x, hi⟩).2)]
          exact congrArg Subtype.val (eInf.left_inv ⟨x, hi⟩)
        · set b := (bProj_surj (eH ⟨xTildeProj x.1, hSC x.1 x.2⟩)).choose
          have hb : bProj b = eH ⟨xTildeProj x.1, hSC x.1 x.2⟩ :=
            (bProj_surj (eH ⟨xTildeProj x.1, hSC x.1 x.2⟩)).choose_spec
          have hto : toF x = b := by
            dsimp only [toF]
            rw [dite_eq_right_of_eq_false (eq_false hz), dite_eq_right_of_eq_false (eq_false hi)]
          rw [hto]; dsimp only [invF]
          rw [dite_eq_right_of_eq_false (eq_false (by rw [hb]; exact hz)),
            dite_eq_right_of_eq_false (eq_false (by rw [hb]; exact hi))]
          apply Subtype.ext
          have hproj_eq : xTildeProj (Quotient.mk (xTildeSetoid κ)
              (.plain ⟨(eH.symm (bProj b)).1, (hBack (bProj b) (by rw [hb]; exact hz)
                (by rw [hb]; exact hi)).choose⟩)) = xTildeProj x.1 :=
            calc xTildeProj (Quotient.mk (xTildeSetoid κ)
                  (.plain ⟨(eH.symm (bProj b)).1, (hBack (bProj b) (by rw [hb]; exact hz)
                    (by rw [hb]; exact hi)).choose⟩))
                = (eH.symm (bProj b)).1 := by rw [xTildeProj_mk, xTildePreProj_plain]
              _ = (eH.symm (eH ⟨xTildeProj x.1, hSC x.1 x.2⟩)).1 :=
                congrArg (fun h ↦ (eH.symm h).1) hb
              _ = xTildeProj x.1 := by rw [Equiv.symm_apply_apply]
          exact xTildeProj_inj_of_notMem_centers hproj_eq (by rw [hproj_eq]; exact hOff x hz hi)
    right_inv b := by
      classical
      by_cases hz : hirzebruchProj (bProj b) = p1Zero
      · have hinv : invF b = (eZero.symm ⟨b, hz⟩).1 := by
          dsimp only [invF]; exact dite_eq_left_of_eq_true (eq_true hz)
        rw [hinv]; dsimp only [toF]
        rw [dite_eq_left_of_eq_true (eq_true (eZero.symm ⟨b, hz⟩).2)]
        exact congrArg Subtype.val (eZero.right_inv ⟨b, hz⟩)
      · by_cases hi : hirzebruchProj (bProj b) = p1Inf
        · have hinv : invF b = (eInf.symm ⟨b, hi⟩).1 := by
            dsimp only [invF]
            rw [dite_eq_right_of_eq_false (eq_false hz), dite_eq_left_of_eq_true (eq_true hi)]
          rw [hinv]; dsimp only [toF]
          rw [dite_eq_right_of_eq_false (eq_false (fun h0 ↦
              p1Zero_ne_p1Inf (h0.symm.trans (eInf.symm ⟨b, hi⟩).2))),
            dite_eq_left_of_eq_true (eq_true (eInf.symm ⟨b, hi⟩).2)]
          exact congrArg Subtype.val (eInf.right_inv ⟨b, hi⟩)
        · have hinv : invF b = ⟨Quotient.mk (xTildeSetoid κ)
              (.plain ⟨(eH.symm (bProj b)).1, (hBack (bProj b) hz hi).choose⟩),
              (hBack (bProj b) hz hi).choose_spec⟩ := by
            dsimp only [invF]
            rw [dite_eq_right_of_eq_false (eq_false hz), dite_eq_right_of_eq_false (eq_false hi)]
          rw [hinv]; dsimp only [toF]
          have heq : eH ⟨xTildeProj (Quotient.mk (xTildeSetoid κ)
              (.plain ⟨(eH.symm (bProj b)).1, (hBack (bProj b) hz hi).choose⟩)),
              hSC _ (hBack (bProj b) hz hi).choose_spec⟩ = bProj b := by
            have hsub : (⟨xTildeProj (Quotient.mk (xTildeSetoid κ)
                (.plain ⟨(eH.symm (bProj b)).1, (hBack (bProj b) hz hi).choose⟩)),
                hSC _ (hBack (bProj b) hz hi).choose_spec⟩ :
                {x₀ // compactThreefoldProj x₀ ∈ C}) = eH.symm (bProj b) :=
              Subtype.ext (by dsimp only; rw [xTildeProj_mk, xTildePreProj_plain])
            rw [hsub, Equiv.apply_symm_apply]
          rw [dite_eq_right_of_eq_false (eq_false (by rw [heq]; exact hz)),
            dite_eq_right_of_eq_false (eq_false (by rw [heq]; exact hi))]
          refine bProj_inj _ b ((bProj_surj _).choose_spec.trans heq) ?_ ?_ <;>
            rw [(bProj_surj _).choose_spec.trans heq] <;> assumption }

/-- Chart-level exclusion from the strict transform `strictWX κ` of the infinity section. -/
theorem notMem_strictWX_of_chart {κ : SpectralData} {x : BlowupThreefoldXTilde κ}
    (j : ExtChart) {y : BlowupMTilde} (hyj : y ∈ extChartOpen j) {z : P1Point} (hz : z ≠ p1Inf)
    (hx : xTildeProj x = Quotient.mk compactThreefoldSetoid ⟨j, ⟨y, hyj⟩, z⟩) :
    x ∉ strictWX κ := by
  rintro ⟨y', hy'⟩; rw [hx] at hy'
  have hy_eq : y' = y := by
    have h := congrArg compactThreefoldProj hy'
    rw [compactThreefoldProj_mk, compactThreefoldProj_infinitySectionX] at h; exact h
  subst hy_eq; rw [infinitySectionX_eq_mk j hyj] at hy'
  obtain ⟨_, hze⟩ := Quotient.exact hy'
  dsimp only at hze; rw [extCocycle_self, scaleP1First_one] at hze; exact hz hze

/-- Away from the fibers over `p1Zero` and `p1Inf`, the projection of `Bl4F1` avoids all four
blow-up centers. -/
theorem bl4F1Proj_notMem_centers_of_proj_ne {a₁ a₂ b₁ b₂ : ℂ} {x : Bl4F1 a₁ a₂ b₁ b₂}
    (h0 : hirzebruchProj (bl4F1Proj x) ≠ p1Zero)
    (hi : hirzebruchProj (bl4F1Proj x) ≠ p1Inf) :
    bl4F1Proj x ∉
      ({Quotient.mk (hirzebruchSetoid 1) ((false, 0), mkP1 ![1, a₁] (mkP1_one_w_ne_zero a₁)),
        Quotient.mk (hirzebruchSetoid 1) ((false, 0), mkP1 ![1, a₂] (mkP1_one_w_ne_zero a₂)),
        Quotient.mk (hirzebruchSetoid 1) ((true, 0), mkP1 ![1, b₁] (mkP1_one_w_ne_zero b₁)),
        Quotient.mk (hirzebruchSetoid 1) ((true, 0), mkP1 ![1, b₂] (mkP1_one_w_ne_zero b₂))} :
        Set (HirzebruchSurface 1)) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  exact ⟨fun h ↦ h0 (by rw [h, hirzebruchProj_mk_false, p1Zero_def]),
    fun h ↦ h0 (by rw [h, hirzebruchProj_mk_false, p1Zero_def]),
    fun h ↦ hi (by rw [h, hirzebruchProj_mk_true, p1Inf_def]),
    fun h ↦ hi (by rw [h, hirzebruchProj_mk_true, p1Inf_def])⟩

private theorem plain_notMem_divisor {κ : SpectralData} (a : XTildeChartPlain)
    (hW : a.x ∉ Set.range infinitySectionX) :
    Quotient.mk (xTildeSetoid κ) (.plain a) ∉ okamotoThreefoldDivisorSet κ := by
  have hmem : ∀ {z : BlowupMTilde}, compactThreefoldProj (xTildeProj (Quotient.mk (xTildeSetoid κ)
      (.plain a))) = z → z ∉ mtQ0 ∪ mtQ1 ∪ mtQInf ∪ mtAInf :=
    fun heq ↦ heq ▸ by rw [xTildeProj_mk, xTildePreProj_plain]; exact a.hx
  simp only [okamotoThreefoldDivisorSet_def, Set.mem_union, not_or]
  refine ⟨⟨⟨⟨⟨⟨fun ⟨y, hy⟩ ↦ hW ⟨y, by rwa [xTildeProj_mk, xTildePreProj_plain] at hy⟩, ?_⟩,
    ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rintro (⟨b, hb, hbQ, _⟩ | ⟨b, hb, hbQ, _⟩)
    · exact hmem (by rw [hb, xTildeProj_mk, xTildePreProj_q0Fin, compactThreefoldProj_mk])
        (.inl (.inl (.inl hbQ)))
    · exact hmem (by rw [hb, xTildeProj_mk, xTildePreProj_q0Inf, compactThreefoldProj_mk])
        (.inl (.inl (.inl hbQ)))
  · rintro (⟨b, hb, hbQI, _⟩ | ⟨b, hb, hbQI, _⟩)
    · exact hmem (by rw [hb, xTildeProj_mk, xTildePreProj_qInfFin, compactThreefoldProj_mk])
        (.inl (.inr hbQI))
    · exact hmem (by rw [hb, xTildeProj_mk, xTildePreProj_qInfInf, compactThreefoldProj_mk])
        (.inl (.inr hbQI))
  · rintro ⟨b, hb, hbQ1, _⟩
    exact hmem (by rw [hb, xTildeProj_mk, xTildePreProj_q1, compactThreefoldProj_mk])
      (.inl (.inl (.inr hbQ1)))
  · rintro ⟨b, hb, hbQ1, _⟩
    exact hmem (by rw [hb, xTildeProj_mk, xTildePreProj_q1, compactThreefoldProj_mk])
      (.inl (.inl (.inr hbQ1)))
  · rintro ⟨b, hb, hbQ1, _⟩
    exact hmem (by rw [hb, xTildeProj_mk, xTildePreProj_q1, compactThreefoldProj_mk])
      (.inl (.inl (.inr hbQ1)))
  · rintro ⟨b, hb, hbAI, _⟩
    exact hmem (by rw [hb, xTildeProj_mk, xTildePreProj_aInf, compactThreefoldProj_mk]) (.inr hbAI)

/-! ### 1. Fiber over `t = 0`: `π⁻¹(0) = 𝒜₀ ∪ ℬ₀¹` (`Theorem 4.25 (ii)`) -/

/-- Full strict-transform surface `𝒜₀ ⊆ BlowupThreefoldXTilde κ` (`π⁻¹(A₀)` in `X̃`,
genuine `Bl₄(𝔽₁)`). -/
abbrev xTildeA0 (κ : SpectralData) : Type :=
  {x : BlowupThreefoldXTilde κ // compactThreefoldProj (xTildeProj x) ∈ mtA0}

/-- Full strict-transform surface `ℬ₀¹ ⊆ BlowupThreefoldXTilde κ` (`π⁻¹(B₀¹)` in `X̃`,
genuine `Bl₂₊₂(𝔽₁)`). -/
abbrev xTildeB01 (κ : SpectralData) : Type :=
  {x : BlowupThreefoldXTilde κ // compactThreefoldProj (xTildeProj x) ∈ mtB01}

/-- Stratum `𝒜₀ ⊆ π⁻¹(0)` inside `CompactModuliSpace κ`. -/
def stratumA0 (κ : SpectralData) : Set (CompactModuliSpace κ) :=
  {x | compactThreefoldProj (xTildeProj x.1) ∈ mtA0}

theorem stratumA0_def (κ : SpectralData) :
    stratumA0 κ = {x | compactThreefoldProj (xTildeProj x.1) ∈ mtA0} := by rfl

/-- Stratum `ℬ₀¹ ⊆ π⁻¹(0)` inside `CompactModuliSpace κ`. -/
def stratumB01 (κ : SpectralData) : Set (CompactModuliSpace κ) :=
  {x | compactThreefoldProj (xTildeProj x.1) ∈ mtB01}

theorem stratumB01_def (κ : SpectralData) :
    stratumB01 κ = {x | compactThreefoldProj (xTildeProj x.1) ∈ mtB01} := by rfl

private theorem mt_t_zero_mem_A0_or_B01 {y : BlowupMTilde} (ht : y.t = p1Zero) :
    y ∈ mtA0 ∨ y ∈ mtB01 := by
  obtain ⟨ht0, ht1⟩ := bsP1Zero_rep ht
  by_cases hq : y.q = p1One
  · exact Or.inr ⟨ht, hq⟩
  · left
    have hqsub : y.q.rep 0 - y.q.rep 1 ≠ 0 :=
      fun h ↦ hq (bsEq_p1One (sub_eq_zero.mp h))
    have hh1 := bsM_h1_rep y; rw [ht0, zero_mul, zero_mul] at hh1
    have hu0 : y.u.rep 0 = 0 := (mul_eq_zero.mp hh1.symm).resolve_left (mul_ne_zero ht1 hqsub)
    have hh2 := bsM_h2_rep y; rw [ht0, zero_mul, zero_mul] at hh2
    have hv0 : y.v.rep 0 = 0 := (mul_eq_zero.mp hh2.symm).resolve_left (mul_ne_zero ht1 hqsub)
    exact ⟨ht, bsEq_p1Zero hu0, bsEq_p1Zero hv0⟩

/-- **Special fiber over `t = 0` (`Theorem 4.25 (ii)`):** `π⁻¹(0) = 𝒜₀ ∪ ℬ₀¹`. -/
theorem fiberZero_eq_union (κ : SpectralData) :
    (moduliFibration (κ := κ)) ⁻¹' {p1Zero} = stratumA0 κ ∪ stratumB01 κ := by
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union,
    moduliFibration_def, xTildeFibration_def, stratumA0_def, stratumB01_def]
  exact ⟨mt_t_zero_mem_A0_or_B01, fun h ↦ h.elim (fun hA ↦ hA.1) (fun hB ↦ hB.1)⟩

/-- Nonempty geometric intersection `𝒜₀ ∩ ℬ₀¹ ≠ ∅` in `CompactModuliSpace κ`. -/
theorem stratumA0_inter_stratumB01_nonempty (κ : SpectralData) :
    (stratumA0 κ ∩ stratumB01 κ).Nonempty := by
  let y := mtB01EquivP1.symm p1Zero
  have hyB01 : y.1 ∈ mtB01 := y.2
  have hyv : y.1.v = p1Zero := mtB01EquivP1.apply_symm_apply p1Zero
  have hyu : y.1.u = p1Zero := by
    have hq01 : y.1.q.rep 0 = y.1.q.rep 1 := (bsP1One_rep hyB01.2).1
    have hq1 : y.1.q.rep 1 ≠ 0 := hq01 ▸ (bsP1One_rep hyB01.2).2
    have hh3 := bsM_h3_rep y.1; rw [hq01, (bsP1Zero_rep hyv).1] at hh3
    simp only [zero_mul] at hh3
    exact bsEq_p1Zero ((mul_eq_zero.mp ((mul_eq_zero.mp hh3).resolve_right
      hq1)).resolve_right (bsP1Zero_rep hyv).2)
  have hyA0 : y.1 ∈ mtA0 := ⟨hyB01.1, hyu, hyv⟩
  have hnot_centers : compactThreefoldProj (zeroSectionX y.1) ∉ mtQ0 ∪ mtQ1 ∪ mtQInf ∪ mtAInf := by
    rw [compactThreefoldProj_zeroSectionX]; simp only [Set.mem_union, not_or]
    exact ⟨⟨⟨fun h ↦ p1Zero_ne_p1One (h.1.symm.trans hyB01.2),
        fun h ↦ p1Zero_ne_p1Inf (hyv.symm.trans h.2.2)⟩,
      fun h ↦ p1One_ne_p1Inf (hyB01.2.symm.trans h.1)⟩,
      fun h ↦ p1Zero_ne_p1Inf (hyA0.1.symm.trans h.1)⟩
  have hnotW : zeroSectionX y.1 ∉ Set.range infinitySectionX := by
    rintro ⟨y', hy'⟩
    have hyeq : y.1 = y' := by
      have h := congrArg compactThreefoldProj hy'
      rw [compactThreefoldProj_zeroSectionX,
        compactThreefoldProj_infinitySectionX] at h; exact h.symm
    exact zeroSectionX_ne_infinitySectionX y.1
      (hy'.symm.trans (congrArg infinitySectionX hyeq.symm))
  let a : XTildeChartPlain := ⟨zeroSectionX y.1, hnot_centers⟩
  refine ⟨⟨Quotient.mk (xTildeSetoid κ) (.plain a), plain_notMem_divisor a hnotW⟩, ?_, ?_⟩ <;>
    [change compactThreefoldProj (xTildeProj _) ∈ mtA0;
      change compactThreefoldProj (xTildeProj _) ∈ mtB01] <;>
    rw [xTildeProj_mk, xTildePreProj_plain, compactThreefoldProj_zeroSectionX]
  exacts [hyA0, hyB01]

private theorem mtA0EquivP1_eq_iff {y : mtA0} {p : P1Point} :
    mtA0EquivP1 y = p ↔ (y.1.q.rep 0 - y.1.q.rep 1) * p.rep 1 = y.1.q.rep 1 * p.rep 0 := by
  obtain ⟨c, hc, hrep⟩ := bsRep_mkP1 _ (shiftSub_ne_zero y.1.q)
  have h0 : (mtA0EquivP1 y).rep 0 = c * (y.1.q.rep 0 - y.1.q.rep 1) := by
    change (mkP1 _ (shiftSub_ne_zero y.1.q)).rep 0 = _; simpa using congrFun hrep 0
  have h1 : (mtA0EquivP1 y).rep 1 = c * y.1.q.rep 1 := by
    change (mkP1 _ (shiftSub_ne_zero y.1.q)).rep 1 = _; simpa using congrFun hrep 1
  rw [bsP1_eq_iff_cross, h0, h1]
  exact ⟨fun h ↦ mul_left_cancel₀ hc (by linear_combination h), fun h ↦ by linear_combination c * h⟩

private theorem hirz_a0_proj_cases {x₀ : CompactThreefoldX}
    (hx : compactThreefoldProj x₀ ∈ mtA0) :
    (hirzebruchProj (hirzebruchShiftBase 1 (surfaceA0EquivHirzebruch1 ⟨x₀, hx⟩)) = p1Zero ↔
      (compactThreefoldProj x₀).q = p1Zero) ∧
    (hirzebruchProj (hirzebruchShiftBase 1 (surfaceA0EquivHirzebruch1 ⟨x₀, hx⟩)) = p1Inf ↔
      (compactThreefoldProj x₀).q = p1Inf) := by
  rw [hirzebruchProj_shiftBase_eq_p1Zero_iff, hirzebruchProj_shiftBase_eq_p1Inf_iff,
    surfaceA0EquivHirzebruch1_props.1 ⟨x₀, hx⟩, mtA0EquivP1_eq_iff, mtA0EquivP1_eq_iff]
  refine ⟨?_, ?_⟩
  · obtain ⟨c, hc, hr⟩ := bsRep_mkP1 ![-1, 1] (mkP1_z_one_ne_zero (-1))
    have h0 : (mkP1 ![-1, 1] (mkP1_z_one_ne_zero (-1))).rep 0 = -c := by simpa using congrFun hr 0
    have h1 : (mkP1 ![-1, 1] (mkP1_z_one_ne_zero (-1))).rep 1 = c := by simpa using congrFun hr 1
    rw [h0, h1]; exact ⟨fun h ↦ bsEq_p1Zero (mul_left_cancel₀ hc (by linear_combination h)),
      fun h ↦ by rw [(bsP1Zero_rep h).1]; ring⟩
  · obtain ⟨h1, h0⟩ := bsP1Inf_rep rfl; rw [h1, mul_zero, zero_eq_mul]
    exact ⟨fun h ↦ bsEq_p1Inf (h.resolve_right h0), fun h ↦ Or.inl (bsP1Inf_rep h).1⟩

private theorem mtA0_notMem_centers_of {y : BlowupMTilde} (hy : y ∈ mtA0)
    (hq0 : y.q ≠ p1Zero) (hqi : y.q ≠ p1Inf) : y ∉ mtQ0 ∪ mtQ1 ∪ mtQInf ∪ mtAInf := by
  simp only [Set.mem_union, not_or]
  exact ⟨⟨⟨fun h ↦ hq0 h.1, fun h ↦ p1Zero_ne_p1Inf (hy.2.1.symm.trans h.2.1)⟩,
    fun h ↦ hqi h.1⟩, fun h ↦ p1Zero_ne_p1Inf (hy.1.symm.trans h.1)⟩

private theorem a0_at_zero_exists {κ : SpectralData} {x : BlowupThreefoldXTilde κ}
    (hx : compactThreefoldProj (xTildeProj x) ∈ mtA0)
    (hq : (compactThreefoldProj (xTildeProj x)).q = p1Zero) :
    ∃ a : XTildeChartQ0Fin κ, x = Quotient.mk (xTildeSetoid κ) (.q0Fin a) ∧
      a.y ∈ mtA0 ∧ a.y.q = p1Zero := by
  have hQ0 : compactThreefoldProj (xTildeProj x) ∈ mtQ0 := ⟨hq, hx.2.2⟩
  induction x using Quotient.ind with | _ s =>
  rcases s with a | a | a | a | a | a | a
  · exact ⟨a, rfl, hx, hq⟩
  · exact absurd hx (fun h ↦ a.hy.2 (Or.inl (Or.inl h)))
  · exact absurd hQ0 (fun h ↦ a.hy.2 (Or.inl (Or.inl h)))
  · exact absurd hx (fun h ↦ a.hy.2 (Or.inl (Or.inl h)))
  · exact absurd (Or.inl (Or.inl hx)) a.hy.1
  · exact absurd (Or.inl (Or.inl hx)) a.hy
  · exact absurd hQ0 (fun h ↦ a.hx (Or.inl (Or.inl (Or.inl h))))

private theorem a0_at_inf_exists {κ : SpectralData} {x : BlowupThreefoldXTilde κ}
    (hx : compactThreefoldProj (xTildeProj x) ∈ mtA0)
    (hq : (compactThreefoldProj (xTildeProj x)).q = p1Inf) :
    ∃ a : XTildeChartQInfFin κ, x = Quotient.mk (xTildeSetoid κ) (.qInfFin a) ∧
      a.y ∈ mtA0 ∧ a.y.q = p1Inf := by
  have hQI : compactThreefoldProj (xTildeProj x) ∈ mtQInf := ⟨hq, hx.2.1⟩
  induction x using Quotient.ind with | _ s =>
  rcases s with a | a | a | a | a | a | a
  · exact absurd hQI (fun h ↦ a.hy.2 (Or.inl (Or.inl h)))
  · exact absurd hx (fun h ↦ a.hy.2 (Or.inl (Or.inl h)))
  · exact ⟨a, rfl, hx, hq⟩
  · exact absurd hx (fun h ↦ a.hy.2 (Or.inl (Or.inl h)))
  · exact absurd (Or.inl (Or.inl hx)) a.hy.1
  · exact absurd (Or.inl (Or.inl hx)) a.hy
  · exact absurd hQI (fun h ↦ a.hx (Or.inl (Or.inr h)))

/-- The point of `mtA0` sent to `[-1 : 1]` under `mtA0EquivP1` has `q = p1Zero` (`A₀ ∩ Q⁰`). -/
theorem a0_zero_pt_eq :
    (mtA0EquivP1.symm (mkP1 ![-1, 1] (mkP1_z_one_ne_zero (-1)))).1.q = p1Zero := by
  have hy := mtA0EquivP1_eq_iff.mp
    (mtA0EquivP1.apply_symm_apply (mkP1 ![-1, 1] (mkP1_z_one_ne_zero (-1))))
  obtain ⟨c, hc, hr⟩ := bsRep_mkP1 ![-1, 1] (mkP1_z_one_ne_zero (-1))
  have h0 : (mkP1 ![-1, 1] (mkP1_z_one_ne_zero (-1))).rep 0 = -c := by simpa using congrFun hr 0
  have h1 : (mkP1 ![-1, 1] (mkP1_z_one_ne_zero (-1))).rep 1 = c := by simpa using congrFun hr 1
  rw [h0, h1] at hy; exact bsEq_p1Zero (mul_left_cancel₀ hc (by linear_combination hy))

/-- The point of `mtA0` sent to `p1Inf` under `mtA0EquivP1` has `q = p1Inf` (`A₀ ∩ Q^∞`). -/
theorem a0_inf_pt_eq : (mtA0EquivP1.symm p1Inf).1.q = p1Inf := by
  have hy := mtA0EquivP1_eq_iff.mp (mtA0EquivP1.apply_symm_apply p1Inf)
  rw [(bsP1Inf_rep rfl).1, mul_zero, zero_eq_mul] at hy
  exact bsEq_p1Inf (hy.resolve_right (bsP1Inf_rep rfl).2)

private def a0AtZeroChart (κ : SpectralData)
    (c : {c : Bl4F1FinChart 0 (-κ.κ₀) // c.z = 0}) : XTildeChartQ0Fin κ :=
  let y := mtA0EquivP1.symm (mkP1 ![-1, 1] (mkP1_z_one_ne_zero (-1)))
  have hyq : y.1.q = p1Zero := a0_zero_pt_eq
  have hnot : y.1 ∉ mtQInf ∪ mtBInf0 ∪ mtBInfInf := by
    simp only [Set.mem_union, not_or]
    exact ⟨⟨fun h ↦ p1Zero_ne_p1Inf (hyq.symm.trans h.1),
        fun h ↦ p1Zero_ne_p1Inf (y.2.1.symm.trans h.1)⟩,
      fun h ↦ p1Zero_ne_p1Inf (y.2.1.symm.trans h.1)⟩
  ⟨y.1, ⟨mtQ0_subset_extChartOpen_c0 ⟨hyq, y.2.2.2⟩, hnot⟩,
    scaleP1First (-1) (swapP1 c.1.p), c.1.e1, c.1.e2,
    (by
      simpa using bsBl_inc_to_neg_swapP1 (s := 0) (bsP1Zero_rep hyq).1 c.2
        (by simpa using c.1.inc1)),
    bsBl_inc_to_neg_swapP1 (bsP1Zero_rep hyq).1 c.2 c.1.inc2⟩

private def a0AtInfChart (κ : SpectralData)
    (d : {d : Bl4F1InfChart (-inftyBranchPlus κ) (-inftyBranchMinus κ) // d.w = 0}) :
    XTildeChartQInfFin κ :=
  let y := mtA0EquivP1.symm p1Inf
  have hyq : y.1.q = p1Inf := a0_inf_pt_eq
  have hnot : y.1 ∉ mtQ0 ∪ mtBInf0 ∪ mtBInfInf := by
    simp only [Set.mem_union, not_or]
    exact ⟨⟨fun h ↦ p1Zero_ne_p1Inf (h.1.symm.trans hyq),
        fun h ↦ p1Zero_ne_p1Inf (y.2.1.symm.trans h.1)⟩,
      fun h ↦ p1Zero_ne_p1Inf (y.2.1.symm.trans h.1)⟩
  ⟨y.1, ⟨mtQInf_subset_extChartOpen_c0 ⟨hyq, y.2.2.1⟩, hnot⟩, swapP1 d.1.p, d.1.f1, d.1.f2,
    bsBl_inc_to_swapP1 (bsP1Inf_rep hyq).1 d.2 (by simpa using d.1.inc1),
    bsBl_inc_to_swapP1 (bsP1Inf_rep hyq).1 d.2 (by simpa using d.1.inc2)⟩

/-- Explicit full-preimage surface isomorphism
`xTildeA0 κ ≃ Bl4F1 0 (-κ.κ₀) (-inftyBranchPlus κ) (-inftyBranchMinus κ)`
(`Bl₄(𝔽₁)` with two centers over `A₀ ∩ Q⁰` and two centers over `A₀ ∩ Q^∞`). -/
def xTildeA0EquivBl4F1 (κ : SpectralData) :
    xTildeA0 κ ≃ Bl4F1 0 (-κ.κ₀) (-inftyBranchPlus κ) (-inftyBranchMinus κ) :=
  let eH := surfaceA0EquivHirzebruch1.trans (hirzebruchShiftBase 1)
  let S := {x : BlowupThreefoldXTilde κ | compactThreefoldProj (xTildeProj x) ∈ mtA0}
  let eZeroChart : {x : S // hirzebruchProj (eH ⟨xTildeProj x.1, x.2⟩) = p1Zero} ≃
      {c : Bl4F1FinChart 0 (-κ.κ₀) // c.z = 0} :=
    { toFun x :=
        let a := (a0_at_zero_exists x.1.2 ((hirz_a0_proj_cases x.1.2).1.mp x.2)).choose
        have ha := (a0_at_zero_exists x.1.2 ((hirz_a0_proj_cases x.1.2).1.mp x.2)).choose_spec
        ⟨⟨0, swapP1 (scaleP1First (-1) a.z), a.eQ0Plus, a.eQ0Minus,
          (by
            simpa using bsNeg_swapP1_inc_to_bl (s := 0) (bsP1Zero_rep ha.2.2).1
              (bsP1Zero_rep ha.2.2).2 (by simpa using a.inc_Q0Plus)),
          bsNeg_swapP1_inc_to_bl (bsP1Zero_rep ha.2.2).1 (bsP1Zero_rep ha.2.2).2
            a.inc_Q0Minus⟩, rfl⟩
      invFun c :=
        ⟨⟨Quotient.mk (xTildeSetoid κ) (.q0Fin (a0AtZeroChart κ c)),
            by rw [Set.mem_ofPred_eq, xTildeProj_mk, xTildePreProj_q0Fin, compactThreefoldProj_mk]
               exact (mtA0EquivP1.symm _).2⟩,
          (hirz_a0_proj_cases _).1.mpr (by
            rw [xTildeProj_mk, xTildePreProj_q0Fin, compactThreefoldProj_mk]; exact a0_zero_pt_eq)⟩
      left_inv x := by
        rcases x with ⟨⟨x, hx⟩, h0⟩
        set a := (a0_at_zero_exists hx ((hirz_a0_proj_cases hx).1.mp h0)).choose
        have ha := (a0_at_zero_exists hx ((hirz_a0_proj_cases hx).1.mp h0)).choose_spec
        apply Subtype.ext; apply Subtype.ext; dsimp only
        have hy_eq : (mtA0EquivP1.symm (mkP1 ![-1, 1] (mkP1_z_one_ne_zero (-1)))).1 = a.y := by
          have hm := congrArg Subtype.val (mtA0EquivP1.left_inv ⟨a.y, ha.2.1⟩)
          have heq : mtA0EquivP1 ⟨a.y, ha.2.1⟩ = mkP1 ![-1, 1] (mkP1_z_one_ne_zero (-1)) := by
            rw [mtA0EquivP1_eq_iff]
            obtain ⟨c, _, hr⟩ := bsRep_mkP1 ![-1, 1] (mkP1_z_one_ne_zero (-1))
            have h0' : (mkP1 ![-1, 1] (mkP1_z_one_ne_zero (-1))).rep 0 = -c := by
              simpa using congrFun hr 0
            have h1' : (mkP1 ![-1, 1] (mkP1_z_one_ne_zero (-1))).rep 1 = c := by
              simpa using congrFun hr 1
            rw [h0', h1', (bsP1Zero_rep ha.2.2).1]; ring
          change (mtA0EquivP1.symm (mtA0EquivP1 ⟨a.y, ha.2.1⟩)).1 = a.y at hm
          rw [heq] at hm; exact hm
        have hzeq : scaleP1First (-1) (swapP1 (swapP1 (scaleP1First (-1) a.z))) = a.z := by
          rw [swapP1_involutive, scaleP1First_mul (by norm_num) (by norm_num), neg_mul_neg, one_mul,
            scaleP1First_one]
        conv_rhs => rw [ha.1]
        exact congrArg (fun u ↦ Quotient.mk (xTildeSetoid κ) (.q0Fin u))
          (XTildeChartQ0Fin.ext hy_eq hzeq rfl rfl)
      right_inv c := by
        rcases c with ⟨c, hz⟩; dsimp only
        let a₀ := a0AtZeroChart κ ⟨c, hz⟩
        have hyA : a₀.y ∈ mtA0 := (mtA0EquivP1.symm _).2
        have haeq := (xTilde_q0Fin_unique ⟨a0_zero_pt_eq, hyA.2.2⟩
          (a0_at_zero_exists (x := Quotient.mk (xTildeSetoid κ) (.q0Fin a₀))
            (by rw [xTildeProj_mk, xTildePreProj_q0Fin, compactThreefoldProj_mk]; exact hyA)
            (by rw [xTildeProj_mk, xTildePreProj_q0Fin,
              compactThreefoldProj_mk]; exact a0_zero_pt_eq)).choose_spec.1).symm
        have hpeq : swapP1 (scaleP1First (-1) (scaleP1First (-1) (swapP1 c.p))) = c.p := by
          rw [scaleP1First_mul (by norm_num) (by norm_num), neg_mul_neg, one_mul, scaleP1First_one,
            swapP1_involutive]
        apply Subtype.ext; refine Bl4F1FinChart.ext hz.symm
          (by dsimp only; rw [haeq]; exact hpeq) (by dsimp only; rw [haeq]; rfl)
          (by dsimp only; rw [haeq]; rfl) }
  let eInfChart : {x : S // hirzebruchProj (eH ⟨xTildeProj x.1, x.2⟩) = p1Inf} ≃
      {d : Bl4F1InfChart (-inftyBranchPlus κ) (-inftyBranchMinus κ) // d.w = 0} :=
    { toFun x :=
        let a := (a0_at_inf_exists x.1.2 ((hirz_a0_proj_cases x.1.2).2.mp x.2)).choose
        have ha := (a0_at_inf_exists x.1.2 ((hirz_a0_proj_cases x.1.2).2.mp x.2)).choose_spec
        ⟨⟨0, swapP1 a.z, a.eQInfPlus, a.eQInfMinus,
          bsSwapP1_inc_to_bl (bsP1Inf_rep ha.2.2).1 (bsP1Inf_rep ha.2.2).2 a.inc_QInfPlus,
          bsSwapP1_inc_to_bl (bsP1Inf_rep ha.2.2).1 (bsP1Inf_rep ha.2.2).2 a.inc_QInfMinus⟩, rfl⟩
      invFun d :=
        ⟨⟨Quotient.mk (xTildeSetoid κ) (.qInfFin (a0AtInfChart κ d)),
            by rw [Set.mem_ofPred_eq, xTildeProj_mk, xTildePreProj_qInfFin,
                 compactThreefoldProj_mk]; exact (mtA0EquivP1.symm p1Inf).2⟩,
          (hirz_a0_proj_cases _).2.mpr (by
            rw [xTildeProj_mk, xTildePreProj_qInfFin, compactThreefoldProj_mk]
            exact a0_inf_pt_eq)⟩
      left_inv x := by
        rcases x with ⟨⟨x, hx⟩, hi⟩
        set a := (a0_at_inf_exists hx ((hirz_a0_proj_cases hx).2.mp hi)).choose
        have ha := (a0_at_inf_exists hx ((hirz_a0_proj_cases hx).2.mp hi)).choose_spec
        apply Subtype.ext; apply Subtype.ext; dsimp only
        have hy_eq : (mtA0EquivP1.symm p1Inf).1 = a.y := by
          have hm := congrArg Subtype.val (mtA0EquivP1.left_inv ⟨a.y, ha.2.1⟩)
          have heq : mtA0EquivP1 ⟨a.y, ha.2.1⟩ = p1Inf := by
            rw [mtA0EquivP1_eq_iff, (bsP1Inf_rep rfl).1, (bsP1Inf_rep ha.2.2).1]; simp
          change (mtA0EquivP1.symm (mtA0EquivP1 ⟨a.y, ha.2.1⟩)).1 = a.y at hm
          rw [heq] at hm; exact hm
        conv_rhs => rw [ha.1]
        exact congrArg (fun u ↦ Quotient.mk (xTildeSetoid κ) (.qInfFin u))
          (XTildeChartQInfFin.ext hy_eq (swapP1_involutive a.z) rfl rfl)
      right_inv d := by
        rcases d with ⟨d, hw⟩; dsimp only
        let a₀ := a0AtInfChart κ ⟨d, hw⟩
        have hyA : a₀.y ∈ mtA0 := (mtA0EquivP1.symm p1Inf).2
        have haeq := (xTilde_qInfFin_unique ⟨a0_inf_pt_eq, hyA.2.1⟩
          (a0_at_inf_exists (x := Quotient.mk (xTildeSetoid κ) (.qInfFin a₀))
            (by rw [xTildeProj_mk, xTildePreProj_qInfFin, compactThreefoldProj_mk]; exact hyA)
            (by rw [xTildeProj_mk, xTildePreProj_qInfFin,
              compactThreefoldProj_mk]; exact a0_inf_pt_eq)).choose_spec.1).symm
        apply Subtype.ext; refine Bl4F1InfChart.ext hw.symm
          (by dsimp only; rw [haeq]; exact swapP1_involutive d.p)
          (by dsimp only; rw [haeq]; rfl) (by dsimp only; rw [haeq]; rfl) }
  blowupCurveEquivSurface S mtA0 bl4F1Proj
    (bl4F1Proj_surjective 0 (-κ.κ₀) (-inftyBranchPlus κ) (-inftyBranchMinus κ))
    (fun _ _ hp h0 hi ↦
      bl4F1Proj_inj_of_notMem_centers hp (bl4F1Proj_notMem_centers_of_proj_ne h0 hi))
    eH (fun _ hx ↦ hx)
    (fun x h0 hi ↦ mtA0_notMem_centers_of x.2
      (fun hq0 ↦ h0 ((hirz_a0_proj_cases x.2).1.mpr hq0))
      (fun hqi ↦ hi ((hirz_a0_proj_cases x.2).2.mpr hqi)))
    (fun h h0 hi ↦ by
      set x₀ := eH.symm h
      have hnq0 : (compactThreefoldProj x₀.1).q ≠ p1Zero := fun hq0 ↦ h0 <| by
        have hb := (hirz_a0_proj_cases x₀.2).1.mpr hq0; simpa [eH, x₀] using hb
      have hnqi : (compactThreefoldProj x₀.1).q ≠ p1Inf := fun hqi ↦ hi <| by
        have hb := (hirz_a0_proj_cases x₀.2).2.mpr hqi; simpa [eH, x₀] using hb
      refine ⟨mtA0_notMem_centers_of x₀.2 hnq0 hnqi, ?_⟩
      rw [Set.mem_ofPred_eq, xTildeProj_mk, xTildePreProj_plain]; exact x₀.2)
    (eZeroChart.trans
      (bl4F1ZeroFiberEquiv 0 (-κ.κ₀) (-inftyBranchPlus κ) (-inftyBranchMinus κ)).symm)
    (eInfChart.trans
      (bl4F1InfFiberEquiv 0 (-κ.κ₀) (-inftyBranchPlus κ) (-inftyBranchMinus κ)).symm)

/-- On `mtB01`, membership in `mtQ1` is equivalent to `y.v = p1Inf` (`B₀¹ ∩ Q¹`). -/
theorem mtB01_mem_Q1_iff_v_eq_p1Inf {y : BlowupMTilde} (hy : y ∈ mtB01) :
    y ∈ mtQ1 ↔ y.v = p1Inf := by
  refine ⟨fun h ↦ h.2.2, fun hv ↦ ?_⟩
  have hq01 : y.q.rep 0 = y.q.rep 1 := (bsP1One_rep hy.2).1
  have hq1 : y.q.rep 1 ≠ 0 := hq01 ▸ (bsP1One_rep hy.2).2
  have hh3 := bsM_h3_rep y; rw [hq01, (bsP1Inf_rep hv).1, mul_zero, zero_mul] at hh3
  exact ⟨hy.2, bsEq_p1Inf ((mul_eq_zero.mp ((mul_eq_zero.mp hh3.symm).resolve_right
    hq1)).resolve_left (bsP1Inf_rep hv).2), hv⟩

private theorem mtB01_v_ne_p1Inf_notMem_centers {y : BlowupMTilde} (hy : y ∈ mtB01)
    (hv : y.v ≠ p1Inf) : y ∉ mtQ0 ∪ mtQ1 ∪ mtQInf ∪ mtAInf := by
  simp only [Set.mem_union, not_or]
  exact ⟨⟨⟨fun h ↦ p1Zero_ne_p1One (h.1.symm.trans hy.2), fun h ↦ hv h.2.2⟩,
    fun h ↦ p1One_ne_p1Inf (hy.2.symm.trans h.1)⟩,
    fun h ↦ p1Zero_ne_p1Inf (hy.1.symm.trans h.1)⟩

private theorem hirz_b01_proj_cases {x₀ : CompactThreefoldX}
    (hx : compactThreefoldProj x₀ ∈ mtB01) :
    (hirzebruchProj (hirzebruchSwapBase (surfaceB01EquivHirzebruch1 ⟨x₀, hx⟩)) = p1Zero ↔
      (compactThreefoldProj x₀).v = p1Inf) ∧
    (hirzebruchProj (hirzebruchSwapBase (surfaceB01EquivHirzebruch1 ⟨x₀, hx⟩)) = p1Inf ↔
      (compactThreefoldProj x₀).v = p1Zero) := by
  rw [hirzebruchProj_swapBase, surfaceB01EquivHirzebruch1_props.1 ⟨x₀, hx⟩]
  change (swapP1 (compactThreefoldProj x₀).v = p1Zero ↔ _) ∧
    (swapP1 (compactThreefoldProj x₀).v = p1Inf ↔ _)
  exact ⟨⟨fun h ↦ by rw [← swapP1_involutive (compactThreefoldProj x₀).v, h, swapP1_p1Zero],
      fun h ↦ by rw [h, swapP1_p1Inf]⟩,
    ⟨fun h ↦ by rw [← swapP1_involutive (compactThreefoldProj x₀).v, h, swapP1_p1Inf],
      fun h ↦ by rw [h, swapP1_p1Zero]⟩⟩

private theorem b01_at_inf_exists {κ : SpectralData} {x : BlowupThreefoldXTilde κ}
    (hx : compactThreefoldProj (xTildeProj x) ∈ mtB01)
    (hv : (compactThreefoldProj (xTildeProj x)).v = p1Inf) :
    ∃ a : XTildeChartQ1 κ, x = Quotient.mk (xTildeSetoid κ) (.q1 a) ∧
      a.y ∈ mtB01 ∧ a.y.v = p1Inf := by
  have hQ1 : compactThreefoldProj (xTildeProj x) ∈ mtQ1 := (mtB01_mem_Q1_iff_v_eq_p1Inf hx).mpr hv
  induction x using Quotient.ind with | _ s =>
  rcases s with a | a | a | a | a | a | a
  · exact absurd (Or.inl (Or.inr hQ1)) a.hy.1
  · exact absurd (Or.inl (Or.inr hQ1)) a.hy.1
  · exact absurd (Or.inl (Or.inr hQ1)) a.hy.1
  · exact absurd (Or.inl (Or.inr hQ1)) a.hy.1
  · exact ⟨a, rfl, hx, hv⟩
  · rcases a.hyDom with ⟨hnot, _⟩ | hAI
    · exact absurd hQ1 hnot
    · exact absurd (hx.1.symm.trans hAI.1) p1Zero_ne_p1Inf
  · exact absurd hQ1 (fun h ↦ a.hx (Or.inl (Or.inl (Or.inr h))))

private def b01AtInfChart (κ : SpectralData)
    (c : {c : Bl2InfNearF1FinChart 0 (-1) 0 κ.κ₁ // c.z = 0}) : XTildeChartQ1 κ :=
  let y := mtB01EquivP1.symm p1Inf
  have hyv : y.1.v = p1Inf := mtB01EquivP1.apply_symm_apply p1Inf
  have hnot : y.1 ∉ mtAInf ∪ mtBInfInf := fun h ↦
    p1Zero_ne_p1Inf (y.2.1.symm.trans (h.elim (fun hA ↦ hA.1) (fun hB ↦ hB.1)))
  have hv1 : y.1.v.rep 1 = 0 := (bsP1Inf_rep hyv).1
  have h11p : y.1.v.rep 1 * c.1.e10.rep 0 * c.1.e11.rep 1 =
      y.1.v.rep 0 * c.1.e10.rep 1 * c.1.e11.rep 0 := by
    have h := c.1.inc11; rw [c.2] at h; simp only [zero_mul, sub_zero] at h
    rw [hv1, zero_mul, zero_mul]; linear_combination y.1.v.rep 0 * h
  have h11m : y.1.v.rep 1 * c.1.e20.rep 0 * c.1.e21.rep 1 =
      y.1.v.rep 0 * (c.1.e20.rep 1 - κ.κ₁ * c.1.e20.rep 0) * c.1.e21.rep 0 := by
    have h := c.1.inc21; rw [c.2] at h; simp only [zero_mul] at h
    rw [hv1, zero_mul, zero_mul]; linear_combination y.1.v.rep 0 * h
  ⟨y.1, ⟨mtB01_chart_T y (bsP1Inf_rep hyv).2, hnot⟩,
    swapP1 c.1.p, c.1.e10, c.1.e11, c.1.e20, c.1.e21,
    (by simpa using bsBl_inc_to_swapP1 (s := 0) hv1 c.2 (by simpa using c.1.inc10)), h11p,
    (by simpa using bsBl_inc_to_swapP1 (s := 1) hv1 c.2 (by simpa using c.1.inc20)), h11m⟩

/-- Explicit full-preimage surface isomorphism `xTildeB01 κ ≃ Bl2InfNearF1 0 (-1) 0 κ.κ₁`
(`Bl₂₊₂(𝔽₁)` with 2+2 iterated blow-up centers along `B₀¹ ∩ Q¹`). -/
def xTildeB01EquivBl2InfNearF1 (κ : SpectralData) :
    xTildeB01 κ ≃ Bl2InfNearF1 0 (-1) 0 κ.κ₁ :=
  let eH := surfaceB01EquivHirzebruch1.trans hirzebruchSwapBase
  let S := {x : BlowupThreefoldXTilde κ | compactThreefoldProj (xTildeProj x) ∈ mtB01}
  let eZeroChart : {x : S // hirzebruchProj (eH ⟨xTildeProj x.1, x.2⟩) = p1Zero} ≃
      {c : Bl2InfNearF1FinChart 0 (-1) 0 κ.κ₁ // c.z = 0} :=
    { toFun x :=
        let a := (b01_at_inf_exists x.1.2 ((hirz_b01_proj_cases x.1.2).1.mp x.2)).choose
        have ha := (b01_at_inf_exists x.1.2 ((hirz_b01_proj_cases x.1.2).1.mp x.2)).choose_spec
        have hv1 := (bsP1Inf_rep ha.2.2).1; have hv0 := (bsP1Inf_rep ha.2.2).2
        have hinc11 : (0 : ℂ) * a.e10Plus.rep 0 * a.e11Plus.rep 1 =
            (a.e10Plus.rep 1 - 0 * a.e10Plus.rep 0) * a.e11Plus.rep 0 := by
          have h := a.inc_11Plus; rw [hv1, zero_mul, zero_mul, mul_assoc, zero_eq_mul] at h
          simpa using (h.resolve_left hv0).symm
        have hinc21 : (0 : ℂ) * a.e10Minus.rep 0 * a.e11Minus.rep 1 =
            (a.e10Minus.rep 1 - κ.κ₁ * a.e10Minus.rep 0) * a.e11Minus.rep 0 := by
          have h := a.inc_11Minus; rw [hv1, zero_mul, zero_mul, mul_assoc, zero_eq_mul] at h
          simpa using (h.resolve_left hv0).symm
        ⟨⟨0, swapP1 a.z, a.e10Plus, a.e11Plus, a.e10Minus, a.e11Minus,
          (by simpa using bsSwapP1_inc_to_bl (s := 0) hv1 hv0 (by simpa using a.inc_10Plus)),
          hinc11,
          bsSwapP1_inc_to_bl hv1 hv0 (by simpa using a.inc_10Minus), hinc21⟩, rfl⟩
      invFun c :=
        let y := mtB01EquivP1.symm p1Inf
        ⟨⟨Quotient.mk (xTildeSetoid κ) (.q1 (b01AtInfChart κ c)),
            by rw [Set.mem_ofPred_eq, xTildeProj_mk, xTildePreProj_q1, compactThreefoldProj_mk]
               exact y.2⟩,
          (hirz_b01_proj_cases _).1.mpr (by
            rw [xTildeProj_mk, xTildePreProj_q1, compactThreefoldProj_mk]
            exact mtB01EquivP1.apply_symm_apply p1Inf)⟩
      left_inv x := by
        rcases x with ⟨⟨x, hx⟩, h0⟩
        set a := (b01_at_inf_exists hx ((hirz_b01_proj_cases hx).1.mp h0)).choose
        have ha := (b01_at_inf_exists hx ((hirz_b01_proj_cases hx).1.mp h0)).choose_spec
        apply Subtype.ext; apply Subtype.ext; dsimp only
        have hy_eq : (mtB01EquivP1.symm p1Inf).1 = a.y := by
          have hm := congrArg Subtype.val (mtB01EquivP1.left_inv ⟨a.y, ha.2.1⟩)
          change (mtB01EquivP1.symm a.y.v).1 = a.y at hm; rw [ha.2.2] at hm; exact hm
        conv_rhs => rw [ha.1]
        exact congrArg (fun u ↦ Quotient.mk (xTildeSetoid κ) (.q1 u))
          (XTildeChartQ1.ext hy_eq (swapP1_involutive a.z) rfl rfl rfl rfl)
      right_inv c := by
        rcases c with ⟨c, hz⟩; dsimp only
        have hyB := (mtB01EquivP1.symm p1Inf).2
        have hyv : (mtB01EquivP1.symm p1Inf).1.v = p1Inf := mtB01EquivP1.apply_symm_apply p1Inf
        let a₀ := b01AtInfChart κ ⟨c, hz⟩
        have haeq := (xTilde_q1_unique ((mtB01_mem_Q1_iff_v_eq_p1Inf hyB).mpr hyv)
          (b01_at_inf_exists (x := Quotient.mk (xTildeSetoid κ) (.q1 a₀))
            (by rw [xTildeProj_mk, xTildePreProj_q1, compactThreefoldProj_mk]; exact hyB)
            (by rw [xTildeProj_mk, xTildePreProj_q1,
              compactThreefoldProj_mk]; exact hyv)).choose_spec.1).symm
        apply Subtype.ext; refine Bl2InfNearF1FinChart.ext hz.symm
          (by dsimp only; rw [haeq]; exact swapP1_involutive c.p)
          (by dsimp only; rw [haeq]; rfl) (by dsimp only; rw [haeq]; rfl)
          (by dsimp only; rw [haeq]; rfl) (by dsimp only; rw [haeq]; rfl) }
  let eInfChart : {x : S // hirzebruchProj (eH ⟨xTildeProj x.1, x.2⟩) = p1Inf} ≃
      {d : Bl2InfNearF1InfChart // d.w = 0} :=
    { toFun x := ⟨⟨0, hirzInfFiberCoord (eH ⟨xTildeProj x.1.1, x.1.2⟩)⟩, rfl⟩
      invFun d :=
        let h := Quotient.mk (hirzebruchSetoid 1) ((true, 0), d.1.p)
        let x₀ := eH.symm h
        have hv0 : (compactThreefoldProj x₀.1).v = p1Zero :=
          (hirz_b01_proj_cases x₀.2).2.mp (by
            rw [← Equiv.trans_apply surfaceB01EquivHirzebruch1 hirzebruchSwapBase x₀]
            exact (congrArg hirzebruchProj (eH.apply_symm_apply h)).trans
              (by rw [hirzebruchProj_mk_true, p1Inf_def]))
        have hnot := mtB01_v_ne_p1Inf_notMem_centers x₀.2 (hv0.symm ▸ p1Zero_ne_p1Inf)
        ⟨⟨Quotient.mk (xTildeSetoid κ) (.plain ⟨x₀.1, hnot⟩),
            by rw [Set.mem_ofPred_eq, xTildeProj_mk, xTildePreProj_plain]; exact x₀.2⟩,
          (hirz_b01_proj_cases _).2.mpr (by rw [xTildeProj_mk, xTildePreProj_plain]; exact hv0)⟩
      left_inv x := by
        rcases x with ⟨⟨x, hx⟩, hi⟩
        have hv0 := (hirz_b01_proj_cases hx).2.mp hi
        have hnot := mtB01_v_ne_p1Inf_notMem_centers hx (hv0.symm ▸ p1Zero_ne_p1Inf)
        apply Subtype.ext; apply Subtype.ext; dsimp only
        refine xTildeProj_inj_of_notMem_centers ?_ ?_
        · rw [xTildeProj_mk, xTildePreProj_plain]
          exact congrArg Subtype.val
            (eH.symm_apply_eq.mpr (hirz_eq_mk_true_zero_of_proj_inf hi).symm)
        · rw [xTildeProj_mk, xTildePreProj_plain]; dsimp only
          rw [congrArg Subtype.val
            (eH.symm_apply_eq.mpr (hirz_eq_mk_true_zero_of_proj_inf hi).symm)]; exact hnot
      right_inv d := by
        rcases d with ⟨d, hw⟩; apply Subtype.ext; apply Bl2InfNearF1InfChart.ext hw.symm; dsimp only
        set h := Quotient.mk (hirzebruchSetoid 1) ((true, 0), d.p)
        refine (congrArg hirzInfFiberCoord ?_).trans (hirzInfFiberCoord_mk_true_zero d.p)
        refine (congrArg eH (Subtype.ext ?_)).trans (eH.apply_symm_apply h)
        dsimp only; rw [xTildeProj_mk, xTildePreProj_plain] }
  blowupCurveEquivSurface S mtB01 bl2InfNearF1Proj
    (bl2InfNearF1Proj_surjective 0 (-1) 0 κ.κ₁)
    (fun _ _ hp h0 _ ↦ bl2InfNearF1Proj_inj_of_notMem_centers hp
      (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          exact ⟨fun h ↦ h0 (by rw [h, hirzebruchProj_mk_false, p1Zero_def]),
            fun h ↦ h0 (by rw [h, hirzebruchProj_mk_false, p1Zero_def])⟩))
    eH (fun _ hx ↦ hx)
    (fun x h0 _ ↦ mtB01_v_ne_p1Inf_notMem_centers x.2
      (fun hinf ↦ h0 ((hirz_b01_proj_cases x.2).1.mpr hinf)))
    (fun h h0 _ ↦ by
      have hnv : (compactThreefoldProj (eH.symm h).1).v ≠ p1Inf := fun hinf ↦ h0 <| by
        have hb := (hirz_b01_proj_cases (eH.symm h).2).1.mpr hinf; simpa [eH] using hb
      refine ⟨mtB01_v_ne_p1Inf_notMem_centers (eH.symm h).2 hnv, ?_⟩
      rw [Set.mem_ofPred_eq, xTildeProj_mk, xTildePreProj_plain]; exact (eH.symm h).2)
    (eZeroChart.trans (bl2InfNearF1ZeroFiberEquiv 0 (-1) 0 κ.κ₁).symm)
    (eInfChart.trans (bl2InfNearF1InfFiberEquiv 0 (-1) 0 κ.κ₁).symm)

end

end Papers.arxiv_2511_04561
