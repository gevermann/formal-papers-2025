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

public import Papers.arxiv_2504_01678.ExtensionModel
public import PaperLib.Optimization.Conic.SecondOrderCone

/-!
# Modified $\chi^2$ Divergence, Proposition 4 Repair, and SOCP Reformulation

This module formalizes Section 3.3 and Appendix A.2 of Fujiyama and Kanno (`arXiv:2504.01678`)
under standard Lean axioms:

- `modifiedChiSqPhi` (`3.tex:200-205`): modified $\chi^2$ divergence generator `(t - 1)^2` on
  `[0, ∞)` and `⊤` on `(-∞, 0)`, with `isDivGenerator_modifiedChiSqPhi`, continuity on `[0, ∞)`
  (`continuousOn_modifiedChiSqPhi_toReal`), and closed-form conjugate
  `fenchelConjugate_modifiedChiSqPhi` (`\eqref{modiefied_conjugate}`, `3.tex:208`).
- Proposition 4 (`\label{nes_suf_condition}`, `3.tex:211-226`, `9_appendix.tex:55-68`):
  - `not_modifiedChiSq_conj_le_iff_socp_paper`: erratum witness at `y = 0, z = 0` showing that the
    literal second-order cone constraint `z + 1 ≥ ‖[z - 1, a]‖` fails.
  - `modifiedChiSq_conj_add_one_le_iff_socp` and `modifiedChiSq_conj_le_iff_socp`: repaired sharp
    second-order cone characterizations.
  - `conjugatePerspective_modifiedChiSqPhi_le_iff_socp`: homogenized perspective SOCP equivalence
    for all `0 ≤ lam`.
- `ExtensionModifiedVariables`, `extensionModifiedFeasible`, `extensionModifiedObj`
  (`\eqref{Extension_Modified}`, `3.tex:233-257`), together with the epigraph and optimal-value
  equivalences to `\eqref{Extension}`, `\eqref{DRO_Compliance}`, and `\eqref{ECVaR}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_01678

open Filter Set BigOperators ProbabilityTheory

/-! ### Section 3.3: Modified $\chi^2$ Divergence Generator and Fenchel Conjugate -/

section ModifiedChiSqPhi

/-- Modified $\chi^2$ divergence generator (`3.tex:200-205`):
`φ(t) = (t - 1)^2` for `t ≥ 0` and `⊤` for `t < 0`. -/
def modifiedChiSqPhi (t : ℝ) : EReal :=
  if 0 ≤ t then (((t - 1) ^ 2 : ℝ) : EReal) else ⊤

/-- Unfolding formula for `modifiedChiSqPhi`. -/
lemma modifiedChiSqPhi_def :
    modifiedChiSqPhi = fun t ↦ if 0 ≤ t then (((t - 1) ^ 2 : ℝ) : EReal) else ⊤ := by rfl

/-- Pointwise evaluation of `modifiedChiSqPhi`. -/
@[simp, grind =]
lemma modifiedChiSqPhi_apply (t : ℝ) :
    modifiedChiSqPhi t = if 0 ≤ t then (((t - 1) ^ 2 : ℝ) : EReal) else ⊤ := by rfl

/-- Nonnegativity of `modifiedChiSqPhi`. -/
lemma modifiedChiSqPhi_nonneg (t : ℝ) : 0 ≤ modifiedChiSqPhi t := by
  rw [modifiedChiSqPhi_apply]
  split_ifs
  · exact EReal.coe_nonneg.mpr (sq_nonneg _)
  · exact le_top

/-- Finiteness of `modifiedChiSqPhi` on `0 ≤ t`. -/
lemma modifiedChiSqPhi_ne_top {t : ℝ} (ht : 0 ≤ t) : modifiedChiSqPhi t ≠ ⊤ := by
  rw [modifiedChiSqPhi_apply, ite_eq_left_iff.mpr fun h ↦ absurd ht h]
  exact EReal.coe_ne_top _

/-- `modifiedChiSqPhi t = 0 ↔ t = 1` for `0 ≤ t`. -/
lemma modifiedChiSqPhi_eq_zero_iff {t : ℝ} (ht : 0 ≤ t) :
    modifiedChiSqPhi t = 0 ↔ t = 1 := by
  rw [modifiedChiSqPhi_apply, ite_eq_left_iff.mpr fun h ↦ absurd ht h, EReal.coe_eq_zero,
    sq_eq_zero_iff, sub_eq_zero]

/-- Continuity of `t ↦ (modifiedChiSqPhi t).toReal` on `[0, ∞)`. -/
theorem continuousOn_modifiedChiSqPhi_toReal :
    ContinuousOn (fun t ↦ (modifiedChiSqPhi t).toReal) (Set.Ici 0) := by
  have heq : Set.EqOn (fun t ↦ (modifiedChiSqPhi t).toReal) (fun t ↦ (t - 1) ^ 2) (Set.Ici 0) :=
    fun t ht ↦ by
      dsimp only
      rw [modifiedChiSqPhi_apply, ite_eq_left_iff.mpr fun h ↦ absurd (Set.mem_Ici.mp ht) h,
        EReal.toReal_coe]
  exact (by fun_prop : ContinuousOn (fun t : ℝ ↦ (t - 1) ^ 2) (Set.Ici 0)).congr heq

/-- `modifiedChiSqPhi` is a valid $\phi$-divergence generator (`IsDivGenerator`). -/
theorem isDivGenerator_modifiedChiSqPhi : IsDivGenerator modifiedChiSqPhi := by
  rw [isDivGenerator_iff]
  refine ⟨by simp [modifiedChiSqPhi_apply], fun t ht ↦ ?_, fun t ↦ ?_, ?_⟩
  · rw [modifiedChiSqPhi_apply, ite_eq_right_iff.mpr fun h ↦ absurd ht h.not_gt]
  · rw [modifiedChiSqPhi_apply]; split_ifs
    · exact EReal.coe_ne_bot _
    · simp
  rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul, modifiedChiSqPhi_apply] at h₁ h₂ ⊢
  have hx₁ : 0 ≤ x₁ := by
    by_contra! hlt
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlt)] at h₁
    exact not_lt_of_ge h₁ (EReal.coe_lt_top y₁)
  have hx₂ : 0 ≤ x₂ := by
    by_contra! hlt
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlt)] at h₂
    exact not_lt_of_ge h₂ (EReal.coe_lt_top y₂)
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hx₁ h, EReal.coe_le_coe_iff] at h₁
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hx₂ h, EReal.coe_le_coe_iff] at h₂
  rw [ite_eq_left_iff.mpr fun h ↦ absurd (add_nonneg (mul_nonneg ha hx₁) (mul_nonneg hb hx₂)) h,
    EReal.coe_le_coe_iff]
  have hsq : (a * x₁ + b * x₂ - 1) ^ 2 ≤ a * (x₁ - 1) ^ 2 + b * (x₂ - 1) ^ 2 := by
    have hdiff : a * (x₁ - 1) ^ 2 + b * (x₂ - 1) ^ 2 - (a * x₁ + b * x₂ - 1) ^ 2 =
        a * b * (x₁ - x₂) ^ 2 := by
      have h1 : a * x₁ + b * x₂ - 1 = a * (x₁ - 1) + b * (x₂ - 1) := by
        calc a * x₁ + b * x₂ - 1 = a * x₁ + b * x₂ - (a + b) := by rw [hab]
          _ = a * (x₁ - 1) + b * (x₂ - 1) := by ring
      rw [h1]
      calc a * (x₁ - 1) ^ 2 + b * (x₂ - 1) ^ 2 - (a * (x₁ - 1) + b * (x₂ - 1)) ^ 2
          = (a + b) * (a * (x₁ - 1) ^ 2 + b * (x₂ - 1) ^ 2) -
              (a * (x₁ - 1) + b * (x₂ - 1)) ^ 2 := by rw [hab, one_mul]
        _ = a * b * (x₁ - x₂) ^ 2 := by ring
    nlinarith [mul_nonneg ha hb, sq_nonneg (x₁ - x₂)]
  nlinarith

/-- Conjugate formula `\eqref{modiefied_conjugate}` (`3.tex:208`):
`φ*(s) = (1 / 4) * (max (s + 2) 0)^2 - 1`. -/
theorem fenchelConjugate_modifiedChiSqPhi (s : ℝ) :
    TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) modifiedChiSqPhi s =
      (((1 / 4) * (max (s + 2) 0) ^ 2 - 1 : ℝ) : EReal) := by
  rw [TauCeti.fenchelConjugate_apply]
  simp_rw [LinearMap.mul_apply']
  refine le_antisymm (iSup_le fun t ↦ ?_) ?_
  · rcases lt_or_ge t 0 with ht | ht
    · rw [modifiedChiSqPhi_apply, ite_eq_right_iff.mpr fun h ↦ absurd ht h.not_gt, EReal.sub_top]
      exact bot_le
    · rw [modifiedChiSqPhi_apply, ite_eq_left_iff.mpr fun h ↦ absurd ht h, ← EReal.coe_sub,
        EReal.coe_le_coe_iff]
      rcases le_or_gt 0 (s + 2) with hs | hs
      · rw [max_eq_left hs]
        have hid : t * s - (t - 1) ^ 2 = (1 / 4) * (s + 2) ^ 2 - 1 - (t - (s + 2) / 2) ^ 2 := by
          ring
        linarith [sq_nonneg (t - (s + 2) / 2)]
      · rw [max_eq_right hs.le]
        have hid : t * s - (t - 1) ^ 2 = t * (s + 2) - t ^ 2 - 1 := by ring
        have hts : t * (s + 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht hs.le
        have hsq := sq_nonneg t
        norm_num
        linarith
  · rcases le_or_gt 0 (s + 2) with hs | hs
    · refine le_iSup_of_le ((s + 2) / 2) ?_
      rw [modifiedChiSqPhi_apply, ite_eq_left_iff.mpr fun h ↦ absurd (by linarith) h,
        max_eq_left hs, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      ring_nf; exact le_rfl
    · refine le_iSup_of_le 0 ?_
      rw [modifiedChiSqPhi_apply, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h,
        max_eq_right hs.le, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      ring_nf; exact le_rfl

/-- Perspective closure of `modifiedChiSqPhi` at `lam = 0`. -/
theorem conjugatePerspective_modifiedChiSqPhi_zero_le_iff (s z : ℝ) :
    conjugatePerspective modifiedChiSqPhi 0 s ≤ (z : EReal) ↔ s ≤ 0 ∧ 0 ≤ z := by
  rw [conjugatePerspective_zero]
  constructor
  · intro hle
    have h0 := (le_iSup (fun t : {t : ℝ // 0 ≤ t ∧ modifiedChiSqPhi t ≠ ⊤} ↦
      ((t.1 * s : ℝ) : EReal)) ⟨0, le_rfl, modifiedChiSqPhi_ne_top le_rfl⟩).trans hle
    rw [zero_mul, EReal.coe_zero, EReal.coe_nonneg] at h0
    have hs : s ≤ 0 := by
      by_contra! hs_pos
      set t₀ : ℝ := (z + 1) / s + 1
      have ht₀ : 0 ≤ t₀ := by
        have : 0 ≤ z + 1 := by linarith
        positivity
      have hbad := (le_iSup (fun t : {t : ℝ // 0 ≤ t ∧ modifiedChiSqPhi t ≠ ⊤} ↦
        ((t.1 * s : ℝ) : EReal)) ⟨t₀, ht₀, modifiedChiSqPhi_ne_top ht₀⟩).trans hle
      rw [EReal.coe_le_coe_iff] at hbad
      have : t₀ * s = z + 1 + s := by dsimp [t₀]; field_simp [hs_pos.ne']
      linarith
    exact ⟨hs, h0⟩
  · rintro ⟨hs, hz⟩
    refine iSup_le fun t ↦ ?_
    rw [EReal.coe_le_coe_iff]
    exact (mul_nonpos_of_nonneg_of_nonpos t.2.1 hs).trans hz

end ModifiedChiSqPhi

/-! ### Section 3.3 & Appendix A.2: Proposition 4 Erratum, Repair, and Perspective SOCP -/

section Proposition4SOCP

/-- Membership characterization for the 2D Lorentz second-order cone
`ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))`. -/
theorem mem_secondOrderCone_fin2_iff (a b c : ℝ) :
    WithLp.toLp 2 (a, (!₂[b, c] : EuclideanSpace ℝ (Fin 2))) ∈
        ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) ↔
      0 ≤ a ∧ b ^ 2 + c ^ 2 ≤ a ^ 2 := by
  rw [ProperCone.mem_secondOrderCone_iff]
  simp only [WithLp.toLp_snd, WithLp.toLp_fst]
  have hnorm : ‖(!₂[b, c] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = b ^ 2 + c ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
  constructor
  · intro hle
    refine ⟨(norm_nonneg _).trans hle, ?_⟩
    rw [← hnorm]
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  · rintro ⟨ha, hsq⟩
    rw [← hnorm] at hsq
    exact (sq_le_sq₀ (norm_nonneg _) ha).mp hsq

/-- Erratum witness for Proposition 4 (`\label{nes_suf_condition}`, `3.tex:215-225` and
`9_appendix.tex:59-67`): the literal cone constraint `z + 1 ≥ ‖![z - 1, a]‖` fails at
`y = 0, z = 0` (which satisfies `0 ≥ φ*(0) = 0`, yet `1 ≥ √(1 + a^2)` fails for `a ≥ 2`). -/
theorem not_modifiedChiSq_conj_le_iff_socp_paper :
    ¬ ∀ y z : ℝ, ((1 / 4) * (max (y + 2) 0) ^ 2 - 1 ≤ z ↔
      ∃ a : ℝ, WithLp.toLp 2 (z + 1, (!₂[z - 1, a] : EuclideanSpace ℝ (Fin 2))) ∈
        ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) ∧ y + 2 ≤ a ∧ 0 ≤ a) := by
  intro hall
  obtain ⟨a, ha_cone, ha_ge, _⟩ := (hall 0 0).mp (by norm_num)
  rw [mem_secondOrderCone_fin2_iff] at ha_cone
  nlinarith [ha_cone.2, ha_ge]

/-- Shifted Proposition 4 SOCP characterization (`(1 / 4) * (max (y + 2) 0)^2 ≤ z`). -/
theorem modifiedChiSq_conj_add_one_le_iff_socp (y z : ℝ) :
    (1 / 4) * (max (y + 2) 0) ^ 2 ≤ z ↔
      ∃ a : ℝ, WithLp.toLp 2 (z + 1, (!₂[z - 1, a] : EuclideanSpace ℝ (Fin 2))) ∈
        ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) ∧ y + 2 ≤ a ∧ 0 ≤ a := by
  have hs : ∀ a : ℝ,
      WithLp.toLp 2 (z + 1, (!₂[z - 1, a] : EuclideanSpace ℝ (Fin 2))) ∈
        ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) ↔ a ^ 2 / 4 ≤ z := fun a ↦ by
    rw [mem_secondOrderCone_fin2_iff]
    constructor
    · rintro ⟨_, hsq⟩; linarith
    · intro hz
      have hznn : 0 ≤ z := (div_nonneg (sq_nonneg a) (by norm_num)).trans hz
      exact ⟨by linarith, by linarith⟩
  simp_rw [hs]
  constructor
  · intro hle
    refine ⟨max (y + 2) 0, by linarith, le_max_left _ _, le_max_right _ _⟩
  · rintro ⟨a, ha_le, hy, ha0⟩
    have hm : max (y + 2) 0 ≤ a := max_le hy ha0
    have hsq : (max (y + 2) 0) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (le_max_right _ _) hm 2
    linarith

/-- Repaired Proposition 4 (`\label{nes_suf_condition}`, `3.tex:211-226`; `9_appendix.tex:55-68`):
replacing `(z + 1, ![z - 1, a])` by `(z + 2, ![z, a])` gives the exact equivalence for
`z ≥ (1 / 4) * (max (y + 2) 0)^2 - 1`. -/
theorem modifiedChiSq_conj_le_iff_socp (y z : ℝ) :
    (1 / 4) * (max (y + 2) 0) ^ 2 - 1 ≤ z ↔
      ∃ a : ℝ, WithLp.toLp 2 (z + 2, (!₂[z, a] : EuclideanSpace ℝ (Fin 2))) ∈
        ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) ∧ y + 2 ≤ a ∧ 0 ≤ a := by
  have h := modifiedChiSq_conj_add_one_le_iff_socp y (z + 1)
  have h1 : (1 / 4 : ℝ) * (max (y + 2) 0) ^ 2 ≤ z + 1 ↔
      (1 / 4 : ℝ) * (max (y + 2) 0) ^ 2 - 1 ≤ z := by constructor <;> intro <;> linarith
  have h2 : z + 1 + 1 = z + 2 := by ring
  have h3 : z + 1 - 1 = z := by ring
  rwa [h1, h2, h3] at h

/-- Homogenized SOCP characterization of `conjugatePerspective modifiedChiSqPhi` for all
`0 ≤ lam`. -/
theorem conjugatePerspective_modifiedChiSqPhi_le_iff_socp {lam : ℝ} (hlam : 0 ≤ lam) (s z : ℝ) :
    conjugatePerspective modifiedChiSqPhi lam s ≤ ((z - lam : ℝ) : EReal) ↔
      ∃ y : ℝ, WithLp.toLp 2 (z + lam, (!₂[z - lam, y] : EuclideanSpace ℝ (Fin 2))) ∈
        ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) ∧ s + 2 * lam ≤ y ∧ 0 ≤ y := by
  rcases eq_or_lt_of_le hlam with rfl | hpos
  · rw [conjugatePerspective_modifiedChiSqPhi_zero_le_iff, sub_zero]
    simp_rw [mul_zero, add_zero, mem_secondOrderCone_fin2_iff]
    constructor
    · rintro ⟨hs, hz⟩
      exact ⟨0, ⟨hz, by simp⟩, hs, le_rfl⟩
    · rintro ⟨y, ⟨hz, hsq⟩, hsy, hy0⟩
      have hyz : y ^ 2 ≤ 0 := by linarith
      have hy_zero : y = 0 := sq_eq_zero_iff.mp (le_antisymm hyz (sq_nonneg y))
      subst hy_zero
      exact ⟨hsy, hz⟩
  · rw [conjugatePerspective_of_pos (fun _ ht ↦ isDivGenerator_modifiedChiSqPhi.eq_top_of_neg ht)
        hpos s,
      fenchelConjugate_modifiedChiSqPhi (s / lam), ← EReal.coe_mul, EReal.coe_le_coe_iff]
    have h1 : lam * ((1 / 4) * (max (s / lam + 2) 0) ^ 2 - 1) ≤ z - lam ↔
        (1 / 4) * (max (s / lam + 2) 0) ^ 2 ≤ z / lam := by
      constructor
      · intro h
        have h' : lam * ((1 / 4) * (max (s / lam + 2) 0) ^ 2) ≤ z := by linarith
        exact (le_div_iff₀' hpos).mpr h'
      · intro h
        have h' : lam * ((1 / 4) * (max (s / lam + 2) 0) ^ 2) ≤ z := (le_div_iff₀' hpos).mp h
        linarith
    rw [h1, modifiedChiSq_conj_add_one_le_iff_socp (s / lam) (z / lam)]
    simp_rw [mem_secondOrderCone_fin2_iff]
    constructor
    · rintro ⟨a, ⟨hza, hsq⟩, hsa, ha0⟩
      have hzl : 0 ≤ z + lam := by
        have := mul_nonneg hpos.le hza
        rwa [mul_add, mul_div_cancel₀ _ hpos.ne', mul_one] at this
      refine ⟨lam * a, ⟨hzl, ?_⟩, ?_, mul_nonneg hpos.le ha0⟩
      · have hsq' : lam ^ 2 * ((z / lam - 1) ^ 2 + a ^ 2) ≤ lam ^ 2 * (z / lam + 1) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (sq_nonneg lam)
        have hl1 : lam ^ 2 * ((z / lam - 1) ^ 2 + a ^ 2) = (z - lam) ^ 2 + (lam * a) ^ 2 := by
          field_simp [hpos.ne']
        have hl2 : lam ^ 2 * (z / lam + 1) ^ 2 = (z + lam) ^ 2 := by
          field_simp [hpos.ne']
        linarith
      · have hm := mul_le_mul_of_nonneg_left hsa hpos.le
        rw [mul_add, mul_div_cancel₀ _ hpos.ne', mul_comm lam 2] at hm
        exact hm
    · rintro ⟨y, ⟨hzl, hsq⟩, hsy, hy0⟩
      have hza : 0 ≤ z / lam + 1 := by
        have := div_nonneg hzl hpos.le
        rwa [add_div, div_self hpos.ne'] at this
      refine ⟨y / lam, ⟨hza, ?_⟩, ?_, div_nonneg hy0 hpos.le⟩
      · have hsq' : (lam ^ 2)⁻¹ * ((z - lam) ^ 2 + y ^ 2) ≤ (lam ^ 2)⁻¹ * (z + lam) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr (sq_nonneg lam))
        have hl1 : (lam ^ 2)⁻¹ * ((z - lam) ^ 2 + y ^ 2) =
            (z / lam - 1) ^ 2 + (y / lam) ^ 2 := by
          field_simp [hpos.ne']
        have hl2 : (lam ^ 2)⁻¹ * (z + lam) ^ 2 = (z / lam + 1) ^ 2 := by
          field_simp [hpos.ne']
        linarith
      · rw [le_div_iff₀' hpos, mul_add, mul_div_cancel₀ _ hpos.ne', mul_comm lam 2]
        exact hsy

end Proposition4SOCP

/-! ### Section 3.3: `\eqref{Extension_Modified}` and End-to-End DRO Equivalences -/

section ExtensionModifiedSOCP

/-- Decision variables for the modified $\chi^2$ SOCP reformulation `\eqref{Extension_Modified}`
(`3.tex:257`). -/
@[ext]
structure ExtensionModifiedVariables (m n : ℕ) where
  /-- Cross-sectional areas of the `m` truss bars. -/
  x : Fin m → ℝ
  /-- CVaR auxiliary threshold `α`. -/
  α : ℝ
  /-- Divergence multiplier `λ₁` for the CVaR constraint. -/
  lam₁ : ℝ
  /-- Divergence multiplier `λ₂` for the objective. -/
  lam₂ : ℝ
  /-- Simplex multiplier `η₁` for the CVaR constraint. -/
  η₁ : ℝ
  /-- Simplex multiplier `η₂` for the objective. -/
  η₂ : ℝ
  /-- Epigraph slack vector `ι₁` for the CVaR constraint. -/
  ι₁ : Fin n → ℝ
  /-- Epigraph slack vector `ι₂` for the objective. -/
  ι₂ : Fin n → ℝ
  /-- Auxiliary positive-part vector `y₁`. -/
  y₁ : Fin n → ℝ
  /-- Auxiliary positive-part vector `y₂`. -/
  y₂ : Fin n → ℝ
  /-- SOCP auxiliary vector `z₁`. -/
  z₁ : Fin n → ℝ
  /-- SOCP auxiliary vector `z₂`. -/
  z₂ : Fin n → ℝ

/-- Feasible set for `\eqref{Extension_Modified}` (`3.tex:235-255`). -/
def extensionModifiedFeasible {m d n : ℕ} (T : StructuralTruss m d) (k : ℝ → ℝ) (h : ℝ)
    (w₀ : Fin n → ℝ) (τ γ ν : ℝ) (ξ : Fin n → EuclideanSpace ℝ (Fin d))
    (v : ExtensionModifiedVariables m n) : Prop :=
  v.x ∈ T.admissibleSet ∧ (∀ i, T.compliance v.x (ξ i) ≠ ⊤) ∧
    0 ≤ v.lam₁ ∧ 0 ≤ v.lam₂ ∧ (∀ i, 0 ≤ v.y₁ i) ∧ (∀ i, 0 ≤ v.y₂ i) ∧
    (∀ i, WithLp.toLp 2 (v.z₂ i + v.lam₂, (!₂[v.z₂ i - v.lam₂, v.y₂ i] :
      EuclideanSpace ℝ (Fin 2))) ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
    (∀ i, v.ι₂ i + 2 * v.lam₂ ≤ v.y₂ i) ∧
    (∀ i, (T.compliance v.x (ξ i)).toReal - v.η₂ ≤ v.ι₂ i) ∧
    (τ - 1) * v.lam₁ + v.η₁ + ∑ i, w₀ i * v.z₁ i ≤ (1 - γ) * (ν - v.α) ∧
    (∀ i, WithLp.toLp 2 (v.z₁ i + v.lam₁, (!₂[v.z₁ i - v.lam₁, v.y₁ i] :
      EuclideanSpace ℝ (Fin 2))) ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
    (∀ i, v.ι₁ i + 2 * v.lam₁ ≤ v.y₁ i) ∧
    (∀ i, upsilonKernel k h ((T.compliance v.x (ξ i)).toReal - v.α) - v.η₁ ≤ v.ι₁ i)

/-- Unfolding formula for `extensionModifiedFeasible`. -/
lemma extensionModifiedFeasible_def {m d n : ℕ} (T : StructuralTruss m d) (k : ℝ → ℝ)
    (h : ℝ) (w₀ : Fin n → ℝ) (τ γ ν : ℝ) (ξ : Fin n → EuclideanSpace ℝ (Fin d)) :
    extensionModifiedFeasible T k h w₀ τ γ ν ξ = fun v ↦
      v.x ∈ T.admissibleSet ∧ (∀ i, T.compliance v.x (ξ i) ≠ ⊤) ∧
        0 ≤ v.lam₁ ∧ 0 ≤ v.lam₂ ∧ (∀ i, 0 ≤ v.y₁ i) ∧ (∀ i, 0 ≤ v.y₂ i) ∧
        (∀ i, WithLp.toLp 2 (v.z₂ i + v.lam₂, (!₂[v.z₂ i - v.lam₂, v.y₂ i] :
          EuclideanSpace ℝ (Fin 2))) ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
        (∀ i, v.ι₂ i + 2 * v.lam₂ ≤ v.y₂ i) ∧
        (∀ i, (T.compliance v.x (ξ i)).toReal - v.η₂ ≤ v.ι₂ i) ∧
        (τ - 1) * v.lam₁ + v.η₁ + ∑ i, w₀ i * v.z₁ i ≤ (1 - γ) * (ν - v.α) ∧
        (∀ i, WithLp.toLp 2 (v.z₁ i + v.lam₁, (!₂[v.z₁ i - v.lam₁, v.y₁ i] :
          EuclideanSpace ℝ (Fin 2))) ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
        (∀ i, v.ι₁ i + 2 * v.lam₁ ≤ v.y₁ i) ∧
        (∀ i, upsilonKernel k h ((T.compliance v.x (ξ i)).toReal - v.α) - v.η₁ ≤ v.ι₁ i) := by
  rfl

/-- Characterization of `extensionModifiedFeasible`. -/
@[simp, grind =]
lemma extensionModifiedFeasible_iff {m d n : ℕ} (T : StructuralTruss m d) (k : ℝ → ℝ)
    (h : ℝ) (w₀ : Fin n → ℝ) (τ γ ν : ℝ) (ξ : Fin n → EuclideanSpace ℝ (Fin d))
    (v : ExtensionModifiedVariables m n) :
    extensionModifiedFeasible T k h w₀ τ γ ν ξ v ↔
      v.x ∈ T.admissibleSet ∧ (∀ i, T.compliance v.x (ξ i) ≠ ⊤) ∧
        0 ≤ v.lam₁ ∧ 0 ≤ v.lam₂ ∧ (∀ i, 0 ≤ v.y₁ i) ∧ (∀ i, 0 ≤ v.y₂ i) ∧
        (∀ i, WithLp.toLp 2 (v.z₂ i + v.lam₂, (!₂[v.z₂ i - v.lam₂, v.y₂ i] :
          EuclideanSpace ℝ (Fin 2))) ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
        (∀ i, v.ι₂ i + 2 * v.lam₂ ≤ v.y₂ i) ∧
        (∀ i, (T.compliance v.x (ξ i)).toReal - v.η₂ ≤ v.ι₂ i) ∧
        (τ - 1) * v.lam₁ + v.η₁ + ∑ i, w₀ i * v.z₁ i ≤ (1 - γ) * (ν - v.α) ∧
        (∀ i, WithLp.toLp 2 (v.z₁ i + v.lam₁, (!₂[v.z₁ i - v.lam₁, v.y₁ i] :
          EuclideanSpace ℝ (Fin 2))) ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
        (∀ i, v.ι₁ i + 2 * v.lam₁ ≤ v.y₁ i) ∧
        (∀ i, upsilonKernel k h ((T.compliance v.x (ξ i)).toReal - v.α) - v.η₁ ≤ v.ι₁ i) := by
  exact Iff.rfl

/-- Objective function of `\eqref{Extension_Modified}` (`3.tex:234`). -/
def extensionModifiedObj {m n : ℕ} (w₀ : Fin n → ℝ) (τ : ℝ)
    (v : ExtensionModifiedVariables m n) : ℝ :=
  (τ - 1) * v.lam₂ + v.η₂ + ∑ i, w₀ i * v.z₂ i

/-- Unfolding formula for `extensionModifiedObj`. -/
lemma extensionModifiedObj_def {m n : ℕ} (w₀ : Fin n → ℝ) (τ : ℝ) :
    extensionModifiedObj (m := m) w₀ τ =
      fun v ↦ (τ - 1) * v.lam₂ + v.η₂ + ∑ i, w₀ i * v.z₂ i := by rfl

/-- Evaluation formula for `extensionModifiedObj`. -/
@[simp, grind =]
lemma extensionModifiedObj_apply {m n : ℕ} (w₀ : Fin n → ℝ) (τ : ℝ)
    (v : ExtensionModifiedVariables m n) :
    extensionModifiedObj w₀ τ v = (τ - 1) * v.lam₂ + v.η₂ + ∑ i, w₀ i * v.z₂ i := by rfl

private lemma droDualSlackObj_modifiedChiSq_le_iff {n : ℕ} {w₀ : Fin n → ℝ}
    (hw₀ : IsProbDist w₀) (hw₀_pos : ∀ i, 0 < w₀ i) (τ : ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (eta : ℝ) (ι : Fin n → ℝ) (B : ℝ) :
    droDualSlackObj modifiedChiSqPhi w₀ τ lam eta ι ≤ (B : EReal) ↔
      ∃ y z : Fin n → ℝ, (∀ i, 0 ≤ y i) ∧
        (∀ i, WithLp.toLp 2 (z i + lam, (!₂[z i - lam, y i] : EuclideanSpace ℝ (Fin 2))) ∈
          ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
        (∀ i, ι i + 2 * lam ≤ y i) ∧ (τ - 1) * lam + eta + ∑ i, w₀ i * z i ≤ B := by
  have h1_top : modifiedChiSqPhi 1 ≠ ⊤ := modifiedChiSqPhi_ne_top zero_le_one
  have h1_bot := isDivGenerator_modifiedChiSqPhi.ne_bot 1
  constructor
  · intro hle
    rw [droDualSlackObj_apply] at hle
    have hle' : ∑ i, (w₀ i : EReal) * conjugatePerspective modifiedChiSqPhi lam (ι i) ≤
        ((B - (τ * lam + eta) : ℝ) : EReal) := by
      have hadd := add_le_add (le_refl ((-(τ * lam + eta) : ℝ) : EReal)) hle
      rwa [← add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, zero_add,
        ← EReal.coe_add, add_comm, ← sub_eq_add_neg] at hadd
    have hterm_bot : ∀ i, (w₀ i : EReal) * conjugatePerspective modifiedChiSqPhi lam (ι i) ≠ ⊥ :=
      fun i hbot ↦ conjugatePerspective_ne_bot h1_top h1_bot lam (ι i)
        ((erealMulOrderIso (hw₀_pos i)).injective
          (by simpa only [erealMulOrderIso_apply] using
            hbot.trans (EReal.coe_mul_bot_of_pos (hw₀_pos i)).symm))
    choose s hs using fun i ↦ eq_coe_of_sum_le_coe hterm_bot hle' i
    have hfin : ∀ i, ∃ c : ℝ, conjugatePerspective modifiedChiSqPhi lam (ι i) = (c : EReal) ∧
        s i = w₀ i * c := fun i ↦ by
      have h := hs i
      have hne_top : conjugatePerspective modifiedChiSqPhi lam (ι i) ≠ ⊤ := fun htop ↦ by
        rw [htop, EReal.coe_mul_top_of_pos (hw₀_pos i)] at h
        exact EReal.coe_ne_top _ h.symm
      have hc :=
        (EReal.coe_toReal hne_top (conjugatePerspective_ne_bot h1_top h1_bot lam (ι i))).symm
      rw [hc, ← EReal.coe_mul, EReal.coe_eq_coe_iff] at h
      exact ⟨_, hc, h.symm⟩
    choose c hc hsc using hfin
    have hsocp : ∀ i, ∃ yi : ℝ, WithLp.toLp 2 ((c i + lam) + lam,
        (!₂[(c i + lam) - lam, yi] : EuclideanSpace ℝ (Fin 2))) ∈
        ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) ∧
        ι i + 2 * lam ≤ yi ∧ 0 ≤ yi := fun i ↦
      (conjugatePerspective_modifiedChiSqPhi_le_iff_socp hlam (ι i) (c i + lam)).mp
        (by rw [add_sub_cancel_right, hc i])
    choose y hy_cone hy_ge hy0 using hsocp
    refine ⟨y, fun i ↦ c i + lam, hy0, hy_cone, hy_ge, ?_⟩
    simp only [hs, ← coe_sum_eq_sum_coe, EReal.coe_le_coe_iff] at hle'
    have hsum_w : ∑ i, w₀ i * (c i + lam) = (∑ i, s i) + lam := by
      calc ∑ i, w₀ i * (c i + lam) = ∑ i, (s i + w₀ i * lam) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hsc i]; ring
        _ = (∑ i, s i) + (∑ i, w₀ i) * lam := by rw [Finset.sum_add_distrib, Finset.sum_mul]
        _ = (∑ i, s i) + lam := by rw [hw₀.sum_eq_one, one_mul]
    linarith
  · rintro ⟨y, z, hy0, hy_cone, hy_ge, hsum⟩
    have hterm : ∀ i, (w₀ i : EReal) * conjugatePerspective modifiedChiSqPhi lam (ι i) ≤
        ((w₀ i * (z i - lam) : ℝ) : EReal) := fun i ↦ by
      have hc := (conjugatePerspective_modifiedChiSqPhi_le_iff_socp hlam (ι i) (z i)).mpr
        ⟨y i, hy_cone i, hy_ge i, hy0 i⟩
      have hm := mul_le_mul_of_nonneg_left hc (EReal.coe_nonneg.mpr (hw₀_pos i).le)
      rwa [← EReal.coe_mul] at hm
    rw [droDualSlackObj_apply]
    refine (add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ hterm i)).trans ?_
    rw [← coe_sum_eq_sum_coe, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hsum_w : ∑ i, w₀ i * (z i - lam) = (∑ i, w₀ i * z i) - lam := by
      calc ∑ i, w₀ i * (z i - lam) = ∑ i, (w₀ i * z i - w₀ i * lam) :=
            Finset.sum_congr rfl fun i _ ↦ by ring
        _ = (∑ i, w₀ i * z i) - (∑ i, w₀ i) * lam := by
            rw [Finset.sum_sub_distrib, Finset.sum_mul]
        _ = (∑ i, w₀ i * z i) - lam := by rw [hw₀.sum_eq_one, one_mul]
    linarith

/-- Epigraph equivalence between `\eqref{Extension}` (with `modifiedChiSqPhi`) and
`\eqref{Extension_Modified}` (`3.tex:231-256`). -/
theorem extension_modifiedChiSq_epigraph_iff_extensionModified {m d n : ℕ}
    {T : StructuralTruss m d} {k : ℝ → ℝ} {h : ℝ} {w₀ : Fin n → ℝ} (hw₀ : IsProbDist w₀)
    (hw₀_pos : ∀ i, 0 < w₀ i) (τ γ ν : ℝ) (ξ : Fin n → EuclideanSpace ℝ (Fin d))
    (v : ExtensionVariables m n) (r : ℝ) :
    (extensionFeasible T k h modifiedChiSqPhi w₀ τ γ ν ξ v ∧
      extensionObj modifiedChiSqPhi w₀ τ v ≤ (r : EReal)) ↔
    ∃ y₁ y₂ z₁ z₂,
      let vm : ExtensionModifiedVariables m n :=
        ⟨v.x, v.α, v.lam₁, v.lam₂, v.η₁, v.η₂, v.ι₁, v.ι₂, y₁, y₂, z₁, z₂⟩
      extensionModifiedFeasible T k h w₀ τ γ ν ξ vm ∧ extensionModifiedObj w₀ τ vm ≤ r := by
  simp only [extensionFeasible_iff, extensionObj_apply, extensionModifiedFeasible_iff,
    extensionModifiedObj_apply]
  constructor
  · rintro ⟨⟨hx, hcomp, hlam₁, hlam₂, hι₂, hι₁, hslack₁⟩, hslack₂⟩
    obtain ⟨y₁, z₁, hy₁0, hy₁_cone, hy₁_ge, hsum₁⟩ :=
      (droDualSlackObj_modifiedChiSq_le_iff hw₀ hw₀_pos τ hlam₁ v.η₁ v.ι₁
        ((1 - γ) * (ν - v.α))).mp hslack₁
    obtain ⟨y₂, z₂, hy₂0, hy₂_cone, hy₂_ge, hsum₂⟩ :=
      (droDualSlackObj_modifiedChiSq_le_iff hw₀ hw₀_pos τ hlam₂ v.η₂ v.ι₂ r).mp hslack₂
    exact ⟨y₁, y₂, z₁, z₂, ⟨hx, hcomp, hlam₁, hlam₂, hy₁0, hy₂0, hy₂_cone, hy₂_ge, hι₂,
      hsum₁, hy₁_cone, hy₁_ge, hι₁⟩, hsum₂⟩
  · rintro ⟨y₁, y₂, z₁, z₂, ⟨hx, hcomp, hlam₁, hlam₂, hy₁0, hy₂0, hy₂_cone, hy₂_ge, hι₂,
      hsum₁, hy₁_cone, hy₁_ge, hι₁⟩, hsum₂⟩
    have hslack₁ := (droDualSlackObj_modifiedChiSq_le_iff hw₀ hw₀_pos τ hlam₁ v.η₁ v.ι₁
      ((1 - γ) * (ν - v.α))).mpr ⟨y₁, z₁, hy₁0, hy₁_cone, hy₁_ge, hsum₁⟩
    have hslack₂ := (droDualSlackObj_modifiedChiSq_le_iff hw₀ hw₀_pos τ hlam₂ v.η₂ v.ι₂ r).mpr
      ⟨y₂, z₂, hy₂0, hy₂_cone, hy₂_ge, hsum₂⟩
    exact ⟨⟨hx, hcomp, hlam₁, hlam₂, hι₂, hι₁, hslack₁⟩, hslack₂⟩

/-- Optimal-value equality between `\eqref{Extension}` (with `modifiedChiSqPhi`) and
`\eqref{Extension_Modified}` (`3.tex:231-256`). -/
theorem iInf_extension_modifiedChiSq_eq_iInf_extensionModified {m d n : ℕ}
    {T : StructuralTruss m d} {k : ℝ → ℝ} {h : ℝ} {w₀ : Fin n → ℝ} (hw₀ : IsProbDist w₀)
    (hw₀_pos : ∀ i, 0 < w₀ i) (τ γ ν : ℝ) (ξ : Fin n → EuclideanSpace ℝ (Fin d)) :
    ⨅ (v : {v : ExtensionVariables m n //
        extensionFeasible T k h modifiedChiSqPhi w₀ τ γ ν ξ v}),
        extensionObj modifiedChiSqPhi w₀ τ v.1 =
      ⨅ (v : {v : ExtensionModifiedVariables m n //
        extensionModifiedFeasible T k h w₀ τ γ ν ξ v}),
        ((extensionModifiedObj w₀ τ v.1 : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun vm ↦ ?_
    let v : ExtensionVariables m n :=
      ⟨vm.1.x, vm.1.α, vm.1.lam₁, vm.1.lam₂, vm.1.η₁, vm.1.η₂, vm.1.ι₁, vm.1.ι₂⟩
    have hepi := (extension_modifiedChiSq_epigraph_iff_extensionModified hw₀ hw₀_pos τ γ ν ξ v
      (extensionModifiedObj w₀ τ vm.1)).mpr
      ⟨vm.1.y₁, vm.1.y₂, vm.1.z₁, vm.1.z₂, vm.2, le_rfl⟩
    exact iInf_le_of_le ⟨v, hepi.1⟩ hepi.2
  · refine le_iInf fun v ↦ ?_
    rcases eq_or_ne (extensionObj modifiedChiSqPhi w₀ τ v.1) ⊤ with htop | hntop
    · rw [htop]; exact le_top
    · have hnbot : extensionObj modifiedChiSqPhi w₀ τ v.1 ≠ ⊥ := by
        rw [extensionObj_apply]
        exact droDualSlackObj_ne_bot (modifiedChiSqPhi_ne_top zero_le_one)
          (isDivGenerator_modifiedChiSqPhi.ne_bot 1) (fun i ↦ (hw₀_pos i).le) τ _ _ _
      have hr : ((extensionObj modifiedChiSqPhi w₀ τ v.1).toReal : EReal) =
          extensionObj modifiedChiSqPhi w₀ τ v.1 := EReal.coe_toReal hntop hnbot
      obtain ⟨y₁, y₂, z₁, z₂, hvm_feas, hvm_obj⟩ :=
        (extension_modifiedChiSq_epigraph_iff_extensionModified hw₀ hw₀_pos τ γ ν ξ v.1
          (extensionObj modifiedChiSqPhi w₀ τ v.1).toReal).mp ⟨v.2, hr.symm.le⟩
      exact iInf_le_of_le ⟨⟨v.1.x, v.1.α, v.1.lam₁, v.1.lam₂, v.1.η₁, v.1.η₂,
        v.1.ι₁, v.1.ι₂, y₁, y₂, z₁, z₂⟩, hvm_feas⟩
        ((EReal.coe_le_coe_iff.mpr hvm_obj).trans hr.le)

/-- End-to-end epigraph equivalence between `\eqref{DRO_Compliance}` (with `modifiedChiSqPhi`)
and the SOCP formulation `\eqref{Extension_Modified}`. -/
theorem droCompliance_modifiedChiSq_epigraph_iff_extensionModified {m d n : ℕ}
    {T : StructuralTruss m d} {k : ℝ → ℝ} {h : ℝ} {w₀ : Fin n → ℝ} (hw₀ : IsProbDist w₀)
    (hw₀_pos : ∀ i, 0 < w₀ i) {τ : ℝ} (hτ : 0 < τ) (γ ν : ℝ)
    (ξ : Fin n → EuclideanSpace ℝ (Fin d)) (x : Fin m → ℝ) (α r : ℝ) :
    (droComplianceFeasible T k h modifiedChiSqPhi w₀ τ γ ν ξ x α ∧
      droComplianceObj T modifiedChiSqPhi w₀ τ ξ x ≤ r) ↔
    ∃ vm : ExtensionModifiedVariables m n, vm.x = x ∧ vm.α = α ∧
      extensionModifiedFeasible T k h w₀ τ γ ν ξ vm ∧ extensionModifiedObj w₀ τ vm ≤ r := by
  have h1 := droCompliance_epigraph_iff_extension (T := T) (k := k) (h := h)
    isDivGenerator_modifiedChiSqPhi hw₀ hw₀_pos hτ γ ν ξ x α (r : EReal)
  rw [EReal.coe_le_coe_iff] at h1
  rw [h1]
  constructor
  · rintro ⟨lam₁, lam₂, η₁, η₂, ι₁, ι₂, hv_feas, hv_obj⟩
    obtain ⟨y₁, y₂, z₁, z₂, hvm_feas, hvm_obj⟩ :=
      (extension_modifiedChiSq_epigraph_iff_extensionModified hw₀ hw₀_pos τ γ ν ξ
        ⟨x, α, lam₁, lam₂, η₁, η₂, ι₁, ι₂⟩ r).mp ⟨hv_feas, hv_obj⟩
    exact ⟨⟨x, α, lam₁, lam₂, η₁, η₂, ι₁, ι₂, y₁, y₂, z₁, z₂⟩, rfl, rfl, hvm_feas, hvm_obj⟩
  · rintro ⟨vm, rfl, rfl, hvm_feas, hvm_obj⟩
    refine ⟨vm.lam₁, vm.lam₂, vm.η₁, vm.η₂, vm.ι₁, vm.ι₂, ?_⟩
    exact (extension_modifiedChiSq_epigraph_iff_extensionModified hw₀ hw₀_pos τ γ ν ξ
      ⟨vm.x, vm.α, vm.lam₁, vm.lam₂, vm.η₁, vm.η₂, vm.ι₁, vm.ι₂⟩ r).mpr
      ⟨vm.y₁, vm.y₂, vm.z₁, vm.z₂, hvm_feas, hvm_obj⟩

/-- End-to-end optimal-value equality between `\eqref{DRO_Compliance}` (with `modifiedChiSqPhi`)
and the SOCP formulation `\eqref{Extension_Modified}`. -/
theorem iInf_droCompliance_modifiedChiSq_eq_iInf_extensionModified {m d n : ℕ}
    {T : StructuralTruss m d} {k : ℝ → ℝ} {h : ℝ} {w₀ : Fin n → ℝ} (hw₀ : IsProbDist w₀)
    (hw₀_pos : ∀ i, 0 < w₀ i) {τ : ℝ} (hτ : 0 < τ) (γ ν : ℝ)
    (ξ : Fin n → EuclideanSpace ℝ (Fin d)) :
    ⨅ (p : {p : (Fin m → ℝ) × ℝ //
        droComplianceFeasible T k h modifiedChiSqPhi w₀ τ γ ν ξ p.1 p.2}),
        ((droComplianceObj T modifiedChiSqPhi w₀ τ ξ p.1.1 : ℝ) : EReal) =
      ⨅ (v : {v : ExtensionModifiedVariables m n //
        extensionModifiedFeasible T k h w₀ τ γ ν ξ v}),
        ((extensionModifiedObj w₀ τ v.1 : ℝ) : EReal) :=
  (iInf_droCompliance_eq_iInf_extension isDivGenerator_modifiedChiSqPhi
    hw₀ hw₀_pos hτ γ ν ξ).trans
    (iInf_extension_modifiedChiSq_eq_iInf_extensionModified hw₀ hw₀_pos τ γ ν ξ)

/-- End-to-end feasibility equivalence between `\eqref{ECVaR}` (with `modifiedChiSqPhi`) and
`\eqref{Extension_Modified}`. -/
theorem droECVaRFeasible_modifiedChiSq_iff {m d n : ℕ} {T : StructuralTruss m d}
    {k : ℝ → ℝ} (hk : IsPaperKernel k) {h : ℝ} (hh : 0 < h) {w₀ : Fin n → ℝ}
    (hw₀ : IsProbDist w₀) (hw₀_pos : ∀ i, 0 < w₀ i) {τ : ℝ} (hτ : 0 < τ)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1) (ν : ℝ) (ξ : Fin n → EuclideanSpace ℝ (Fin d))
    (x : Fin m → ℝ) :
    droECVaRFeasible T k h modifiedChiSqPhi w₀ τ γ ν ξ x ↔
      ∃ v : ExtensionModifiedVariables m n,
        v.x = x ∧ extensionModifiedFeasible T k h w₀ τ γ ν ξ v := by
  rw [droECVaRFeasible_iff_exists_droComplianceFeasible hk hh isDivGenerator_modifiedChiSqPhi
    hw₀ hτ.le hγ ν ξ x]
  constructor
  · rintro ⟨α, hfeas⟩
    obtain ⟨vm, hvmx, _, hvm_feas, _⟩ :=
      (droCompliance_modifiedChiSq_epigraph_iff_extensionModified hw₀ hw₀_pos hτ γ ν ξ x α
        (droComplianceObj T modifiedChiSqPhi w₀ τ ξ x)).mp ⟨hfeas, le_rfl⟩
    exact ⟨vm, hvmx, hvm_feas⟩
  · rintro ⟨v, rfl, hv_feas⟩
    have h := (droCompliance_modifiedChiSq_epigraph_iff_extensionModified hw₀ hw₀_pos hτ γ ν ξ
      v.x v.α (extensionModifiedObj w₀ τ v)).mpr ⟨v, rfl, rfl, hv_feas, le_rfl⟩
    exact ⟨v.α, h.1⟩

/-- End-to-end feasibility equivalence between `\eqref{ECVaR}` (with `modifiedChiSqPhi`) and
`\eqref{Extension_Modified}` over the full paper confidence-level interval `γ ∈ [0, 1)`
(`Set.Ico 0 1`, `3.tex:69`) whenever the smoothing kernel `k` has lower-bounded support
(`∀ y < -M, k y = 0`). -/
theorem droECVaRFeasible_modifiedChiSq_Ico_iff {m d n : ℕ} {T : StructuralTruss m d}
    {k : ℝ → ℝ} (hk : IsPaperKernel k) {M : ℝ} (hkM : ∀ y < -M, k y = 0) {h : ℝ} (hh : 0 < h)
    {w₀ : Fin n → ℝ} (hw₀ : IsProbDist w₀) (hw₀_pos : ∀ i, 0 < w₀ i) {τ : ℝ} (hτ : 0 < τ)
    {γ : ℝ} (hγ : γ ∈ Set.Ico 0 1) (ν : ℝ) (ξ : Fin n → EuclideanSpace ℝ (Fin d))
    (x : Fin m → ℝ) :
    droECVaRFeasible T k h modifiedChiSqPhi w₀ τ γ ν ξ x ↔
      ∃ v : ExtensionModifiedVariables m n,
        v.x = x ∧ extensionModifiedFeasible T k h w₀ τ γ ν ξ v := by
  rw [droECVaRFeasible_Ico_iff_exists_droComplianceFeasible hk hkM hh
    isDivGenerator_modifiedChiSqPhi hw₀ hτ.le hγ ν ξ x]
  constructor
  · rintro ⟨α, hfeas⟩
    obtain ⟨vm, hvmx, _, hvm_feas, _⟩ :=
      (droCompliance_modifiedChiSq_epigraph_iff_extensionModified hw₀ hw₀_pos hτ γ ν ξ x α
        (droComplianceObj T modifiedChiSqPhi w₀ τ ξ x)).mp ⟨hfeas, le_rfl⟩
    exact ⟨vm, hvmx, hvm_feas⟩
  · rintro ⟨v, rfl, hv_feas⟩
    have h := (droCompliance_modifiedChiSq_epigraph_iff_extensionModified hw₀ hw₀_pos hτ γ ν ξ
      v.x v.α (extensionModifiedObj w₀ τ v)).mpr ⟨v, rfl, rfl, hv_feas, le_rfl⟩
    exact ⟨v.α, h.1⟩

end ExtensionModifiedSOCP

end Papers.arxiv_2504_01678

end

end
