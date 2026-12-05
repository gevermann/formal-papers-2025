module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sun-Moon Yoon, Hyun-Young Park, Seung-Hyun
   Nam, Si-Hyeon Lee, "Fundamental Limit of Discrete Distribution Estimation under
   Utility-Optimized Local Differential Privacy", arXiv:2509.24173 (v1),
   https://arxiv.org/abs/2509.24173, DOI: https://doi.org/10.1109/TIFS.2026.3696567. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_24173.BlockDesignDefs
public import Papers.arxiv_2509_24173.Defs
public import Papers.arxiv_2509_24173.ExtremalAndFisher
public import Papers.arxiv_2509_24173.ExtremalScores
public import Papers.arxiv_2509_24173.ExtremalULDP
public import Papers.arxiv_2509_24173.InverseTrace
public import Papers.arxiv_2509_24173.SaddleClosedForm
public import Papers.arxiv_2509_24173.SaddlePointOpt
public import Papers.arxiv_2509_24173.SubspaceDecomp
public import Papers.arxiv_2509_24173.UniformCRLB
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# ULDP Converse Bound and Optimal LDP Privacy-Utility Trade-off

This module formalizes the converse bound for $(v, \epsilon)$-ULDP discrete distribution
estimation (Proposition 9) and the exact optimal $\epsilon$-LDP privacy-utility trade-off achieved
by block design schemes (Theorem 2, eq. (13)) from `arXiv:2509.24173v1` under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2509_24173.iInf_uldpObjectiveENNReal_le_optPUT_of_mem_Ioo`,
  `Papers.arxiv_2509_24173.iInf_uldpObjectiveENNReal_le_optPUT`,
  `Papers.arxiv_2509_24173.prop_convPart`,
  `Papers.arxiv_2509_24173.uldpObjective_saddle_le_optPUT`,
  `Papers.arxiv_2509_24173.exists_saddlePoint_uldpObjective_le_optPUT`:
  Proposition 9 (`prop:ConvPart`) and the saddle-point converse lower bound on $M^*(w, v, \epsilon)$
  for all $1 \le v < w$ and $\epsilon > 0$.
- `Papers.arxiv_2509_24173.extremalLDPMech`,
  `Papers.arxiv_2509_24173.extremalLDPSet`,
  `Papers.arxiv_2509_24173.isCompact_extremalLDPSet`,
  `Papers.arxiv_2509_24173.extremalLDPSet_degrades`,
  `Papers.arxiv_2509_24173.trace_fisherMatrix_extremalLDPMech_unif`,
  `Papers.arxiv_2509_24173.bdError_le_trInv_fisherMatrix_extremalLDPMech`:
  compact class of extremal $\epsilon$-LDP mechanisms, statistical degradation of all
  $\epsilon$-LDP mechanisms, and Fisher information trace lower bound at the uniform distribution.
- `Papers.arxiv_2509_24173.optPUT_self_le_bdError`,
  `Papers.arxiv_2509_24173.bdError_le_optPUT_self`,
  `Papers.arxiv_2509_24173.optPUT_self_eq_bdError_of_mem`,
  `Papers.arxiv_2509_24173.optPUT_self_eq_min_bdError`:
  Theorem 2 eq. (13) (`thm:BD_opt`), $M^*(v, v, \epsilon) = \min_{k \in [v-1]}
  R^{\mathrm{BD}}(v, k, \epsilon)$, for $v \ge 2$ and $\epsilon > 0$.

## Source correspondence

Anchored to `main.tex` (`arXiv:2509.24173v1`):

- Section V-C, Proposition 9 (`\label{prop:ConvPart}`, lines 690–724):
  `iInf_uldpObjectiveENNReal_le_optPUT_of_mem_Ioo`, `iInf_uldpObjectiveENNReal_le_optPUT`,
  `prop_convPart`, `uldpObjective_saddle_le_optPUT`, `exists_saddlePoint_uldpObjective_le_optPUT`.
- Section III-C, Theorem 2 (`\label{thm:BD_opt}`, eq. (13), lines 368–387):
  `optPUT_self_le_bdError`, `bdError_le_optPUT_self`, `optPUT_self_eq_bdError_of_mem`,
  `optPUT_self_eq_min_bdError`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2509_24173

/-! ### Section 1: Proposition 9 (Converse Bound for ULDP) -/

private lemma ennreal_le_of_forall_pos_one_add_mul {a b : ℝ≥0∞}
    (h : ∀ δ : ℝ, 0 < δ → a ≤ ENNReal.ofReal (1 + δ) * b) :
    a ≤ b := by
  rcases eq_or_ne b ⊤ with rfl | hb_top
  · exact le_top
  rcases eq_or_ne b 0 with rfl | hb0
  · simpa using h 1 zero_lt_one
  refine ENNReal.le_of_forall_pos_le_add fun c hc _ ↦ ?_
  have hb_pos : 0 < b.toReal := ENNReal.toReal_pos hb0 hb_top
  have hc_pos : (0 : ℝ) < c := NNReal.coe_pos.mpr hc
  have h1 := h ((c : ℝ) / b.toReal) (div_pos hc_pos hb_pos)
  have heq : ENNReal.ofReal (1 + (c : ℝ) / b.toReal) * b = b + c := by
    calc ENNReal.ofReal (1 + (c : ℝ) / b.toReal) * b
        = ENNReal.ofReal (1 + (c : ℝ) / b.toReal) * ENNReal.ofReal b.toReal := by
            rw [ENNReal.ofReal_toReal hb_top]
      _ = ENNReal.ofReal ((1 + (c : ℝ) / b.toReal) * b.toReal) :=
            (ENNReal.ofReal_mul (by positivity)).symm
      _ = ENNReal.ofReal (b.toReal + (c : ℝ)) := by congr 1; field_simp [hb_pos.ne']
      _ = b + c := by
            rw [ENNReal.ofReal_add hb_pos.le hc_pos.le, ENNReal.ofReal_toReal hb_top,
              ENNReal.ofReal_coe_nnreal]
  rwa [heq] at h1

private lemma iInf_le_mul_of_pointwise {ι : Type*} {s : Set ι} {f g : ι → ℝ≥0∞} {c : ℝ}
    (hc : 0 < c) (hfg : ∀ x ∈ s, f x ≤ ENNReal.ofReal c * g x) :
    (⨅ x ∈ s, f x) ≤ ENNReal.ofReal c * (⨅ x ∈ s, g x) := by
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  have hct : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hle : (ENNReal.ofReal c)⁻¹ * (⨅ x ∈ s, f x) ≤ ⨅ x ∈ s, g x := by
    refine le_iInf₂ fun x hx ↦ ?_
    calc (ENNReal.ofReal c)⁻¹ * (⨅ y ∈ s, f y)
        ≤ (ENNReal.ofReal c)⁻¹ * f x := mul_le_mul_right (iInf₂_le x hx) _
      _ ≤ (ENNReal.ofReal c)⁻¹ * (ENNReal.ofReal c * g x) := mul_le_mul_right (hfg x hx) _
      _ = g x := by rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hct, one_mul]
  calc (⨅ x ∈ s, f x)
      = ENNReal.ofReal c * ((ENNReal.ofReal c)⁻¹ * (⨅ x ∈ s, f x)) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel hc0 hct, one_mul]
    _ ≤ ENNReal.ofReal c * (⨅ x ∈ s, g x) := mul_le_mul_right hle _

/-- Interior converse bound: for $1 \le v < w$, $\epsilon > 0$, and $\alpha \in (0, 1)$,
$\inf_{t \in \Delta_v} M(\alpha, t) \le M^*(w, v, \epsilon)$. -/
theorem iInf_uldpObjectiveENNReal_le_optPUT_of_mem_Ioo {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w)
    {ε α : ℝ} (hε : 0 < ε) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (⨅ t ∈ probSimplex v, uldpObjectiveENNReal w v ε α t) ≤ optPUT w v ε := by
  have hcr := unifAsympCRLB_fin (w := w) (by omega)
    (isCompact_extremalULDPSet hv hε.le)
    (fun Q hQ ↦ isMechanism_of_mem_extremalULDPSet hv hvw hε.le hQ)
    (fun m ↦ {Q : Fin w → Fin m → ℝ | IsULDPMechanism w v ε Q})
    (fun _ _ hQt ↦ extremalULDPSet_degrades hv hvw hε hQt)
  have hcr_at :
      (⨅ Q ∈ extremalULDPSet w v ε,
          trInv (fisherMatrix Q
            (subspaceONB (directionSubspace w) (finrank_directionSubspace w))
            (distPAlpha w v α))) ≤ optPUT w v ε := by
    rw [optPUT_def]; simp_rw [optPUTFinite_def]
    exact (le_iSup₂_of_le (distPAlpha w v α)
      (distPAlpha_mem_probSimplexInterior hv hvw hα.1 hα.2) le_rfl).trans hcr
  refine le_trans ?_ hcr_at
  refine le_iInf₂ fun Q hQ ↦ ?_
  rcases mem_extremalULDPSet_iff.mp hQ with ⟨γ, hγ, rfl⟩
  refine iInf₂_le_of_le (tOfExtremal v ε γ) (tOfExtremal_mem_stdSimplex hv hε.le hγ) ?_
  exact uldpObjectiveENNReal_le_trInv_fisherMatrix_of_onb hv hvw hε hα.1.le hα.2 hγ
    (subspaceONB_mem _ _) (dotProduct_subspaceONB _ _)

private lemma uldpObjectiveENNReal_zero_le_mul {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w)
    {ε α' : ℝ} (hε : 0 < ε) (hα' : α' ∈ Set.Ioo (0 : ℝ) 1) {t : Fin v → ℝ}
    (ht : t ∈ probSimplex v) :
    uldpObjectiveENNReal w v ε 0 t ≤
      ENNReal.ofReal (1 - α')⁻¹ * uldpObjectiveENNReal w v ε α' t := by
  have h1α'_pos : 0 < 1 - α' := sub_pos.mpr hα'.2
  have hinv_ge : 1 ≤ (1 - α')⁻¹ := (one_le_inv₀ h1α'_pos).mpr (by linarith [hα'.1])
  have hexp_pos : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr (by omega)
  have hwv_pos : (0 : ℝ) < (w : ℝ) - v := sub_pos.mpr (Nat.cast_lt.mpr hvw)
  have hwv1_nn : (0 : ℝ) ≤ (w : ℝ) - v - 1 := by
    have : (v : ℝ) + 1 ≤ w := by exact_mod_cast hvw
    linarith
  by_cases hsing : ∃ hv2 : 2 ≤ v, t = simplexPointMass v ⟨v - 1, by omega⟩
  · rcases hsing with ⟨hv2, rfl⟩
    rw [uldpObjectiveENNReal_pointMass_last w v ε 0 hv2,
      uldpObjectiveENNReal_pointMass_last w v ε α' hv2,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (inv_pos.mpr h1α'_pos)).ne']
  · have ht_ne : ∀ h : 2 ≤ v, t ≠ simplexPointMass v ⟨v - 1, by omega⟩ :=
      fun h heq ↦ hsing ⟨h, heq⟩
    rw [uldpObjectiveENNReal_of_ne w v ε 0 t ht_ne, uldpObjectiveENNReal_of_ne w v ε α' t ht_ne,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr h1α'_pos.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [uldpObjective_def, uldpObjective_def, mul_add, mul_add]
    have hM1 : uldpM1 v ε 0 t ≤ (1 - α')⁻¹ * uldpM1 v ε α' t := by
      rw [uldpM1_def, uldpM1_def]
      split_ifs with hv1
      · simp
      · have hv2 : 2 ≤ v := by omega
        have hd_pos : 0 < uldpDenom1 v ε α' t :=
          (uldpDenom1_pos_iff hv2 ht hε hα'.1.le).mpr (ht_ne hv2)
        have hd_le : uldpDenom1 v ε α' t ≤ uldpDenom1 v ε 0 t := by
          rw [uldpDenom1_def, uldpDenom1_def]
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (ht.nonneg i)
          have hk_le : (i.1 + 1 : ℝ) ≤ v := by exact_mod_cast i.2
          have hvk_nn : 0 ≤ (v : ℝ) - (i.1 + 1 : ℝ) := sub_nonneg.mpr hk_le
          have h0_pos : 0 < 0 * (i.1 + 1 : ℝ) * (Real.exp ε - 1) + (v : ℝ) := by simp [hv_pos]
          have h2_pos : 0 < (i.1 + 1 : ℝ) * Real.exp ε + (v : ℝ) - (i.1 + 1 : ℝ) := by
            nlinarith [Real.one_lt_exp_iff.mpr hε]
          refine div_le_div_of_nonneg_left (mul_nonneg (by positivity) hvk_nn)
            (mul_pos h0_pos h2_pos) ?_
          refine mul_le_mul_of_nonneg_right ?_ h2_pos.le
          have : 0 ≤ α' * (i.1 + 1 : ℝ) * (Real.exp ε - 1) :=
            mul_nonneg (mul_nonneg hα'.1.le (by positivity)) hexp_pos.le
          linarith
        have hle1 : (v - 1 : ℝ) ^ 2 / ((v : ℝ) * (Real.exp ε - 1) ^ 2 * uldpDenom1 v ε 0 t) ≤
            (v - 1 : ℝ) ^ 2 / ((v : ℝ) * (Real.exp ε - 1) ^ 2 * uldpDenom1 v ε α' t) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
            (mul_le_mul_of_nonneg_left hd_le (by positivity))
        exact hle1.trans (le_mul_of_one_le_left (by positivity) hinv_ge)
    have hM2 : uldpM2 w v ε 0 t ≤ (1 - α')⁻¹ * uldpM2 w v ε α' t := by
      rw [uldpM2_def, uldpM2_def]
      have hd2_pos := uldpDenom2_pos ht hε
      exact le_of_eq (by field_simp [hwv_pos.ne', hexp_pos.ne', hd2_pos.ne', h1α'_pos.ne']; ring)
    have hM3 : uldpM3 w v ε 0 t ≤ (1 - α')⁻¹ * uldpM3 w v ε α' t := by
      rw [uldpM3_def, uldpM3_def]
      have hd3_pos := uldpDenom3_pos ht hε hα'.1.le
      have hd3_le : uldpDenom3 v ε α' t ≤ uldpDenom3 v ε 0 t := by
        rw [uldpDenom3_def, uldpDenom3_def]
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (ht.nonneg i)
        have h0_pos : 0 < 0 * (i.1 + 1 : ℝ) * (Real.exp ε - 1) + (v : ℝ) := by simp [hv_pos]
        refine div_le_div_of_nonneg_left (by positivity) h0_pos ?_
        have : 0 ≤ α' * (i.1 + 1 : ℝ) * (Real.exp ε - 1) :=
          mul_nonneg (mul_nonneg hα'.1.le (by positivity)) hexp_pos.le
        linarith
      have hmul : (1 - α')⁻¹ * ((w : ℝ) * (1 - α') /
          ((v : ℝ) * ((w : ℝ) - v) * (Real.exp ε - 1) * uldpDenom3 v ε α' t)) =
          (w : ℝ) * (1 - 0) /
            ((v : ℝ) * ((w : ℝ) - v) * (Real.exp ε - 1) * uldpDenom3 v ε α' t) := by
        field_simp [hv_pos.ne', hwv_pos.ne', hexp_pos.ne', hd3_pos.ne', h1α'_pos.ne']; ring
      rw [hmul]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hd3_le (by positivity))
    linarith

private lemma uldpObjectiveENNReal_one_le_mul {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w)
    {ε α' : ℝ} (hε : 0 < ε) (hα' : α' ∈ Set.Ioo (0 : ℝ) 1) {t : Fin v → ℝ}
    (ht : t ∈ probSimplex v) :
    uldpObjectiveENNReal w v ε 1 t ≤
      ENNReal.ofReal (1 + (1 - α') * (Real.exp ε - 1)) * uldpObjectiveENNReal w v ε α' t := by
  have hexp_pos : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have hα'_pos : 0 < α' := hα'.1
  have h1α'_pos : 0 < 1 - α' := sub_pos.mpr hα'.2
  set c : ℝ := 1 + (1 - α') * (Real.exp ε - 1)
  have hc_pos : 0 < c := by positivity
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr (by omega)
  have hwv_pos : (0 : ℝ) < (w : ℝ) - v := sub_pos.mpr (Nat.cast_lt.mpr hvw)
  have hwv1_nn : (0 : ℝ) ≤ (w : ℝ) - v - 1 := by
    have : (v : ℝ) + 1 ≤ w := by exact_mod_cast hvw
    linarith
  by_cases hsing : ∃ hv2 : 2 ≤ v, t = simplexPointMass v ⟨v - 1, by omega⟩
  · rcases hsing with ⟨hv2, rfl⟩
    rw [uldpObjectiveENNReal_pointMass_last w v ε 1 hv2,
      uldpObjectiveENNReal_pointMass_last w v ε α' hv2,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_pos).ne']
  · have ht_ne : ∀ h : 2 ≤ v, t ≠ simplexPointMass v ⟨v - 1, by omega⟩ :=
      fun h heq ↦ hsing ⟨h, heq⟩
    rw [uldpObjectiveENNReal_of_ne w v ε 1 t ht_ne, uldpObjectiveENNReal_of_ne w v ε α' t ht_ne,
      ← ENNReal.ofReal_mul hc_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [uldpObjective_def, uldpObjective_def]
    have hM2_one : uldpM2 w v ε 1 t = 0 := by rw [uldpM2_def]; simp
    have hM3_one : uldpM3 w v ε 1 t = 0 := by rw [uldpM3_def]; simp
    have hM2_nn : 0 ≤ uldpM2 w v ε α' t := by
      rw [uldpM2_def]; have := (uldpDenom2_pos ht hε).le; positivity
    have hM3_nn : 0 ≤ uldpM3 w v ε α' t := by
      rw [uldpM3_def]; have := (uldpDenom3_pos ht hε hα'.1.le).le; positivity
    have hM1 : uldpM1 v ε 1 t ≤ c * uldpM1 v ε α' t := by
      rw [uldpM1_def, uldpM1_def]
      split_ifs with hv1
      · simp
      · have hv2 : 2 ≤ v := by omega
        have hd1_pos : 0 < uldpDenom1 v ε 1 t :=
          (uldpDenom1_pos_iff hv2 ht hε zero_le_one).mpr (ht_ne hv2)
        have hdα_pos : 0 < uldpDenom1 v ε α' t :=
          (uldpDenom1_pos_iff hv2 ht hε hα'.1.le).mpr (ht_ne hv2)
        have hd_le : uldpDenom1 v ε α' t ≤ c * uldpDenom1 v ε 1 t := by
          rw [uldpDenom1_def, uldpDenom1_def, Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [← mul_left_comm]
          refine mul_le_mul_of_nonneg_left ?_ (ht.nonneg i)
          have hk_le : (i.1 + 1 : ℝ) ≤ v := by exact_mod_cast i.2
          have hvk_nn : 0 ≤ (v : ℝ) - (i.1 + 1 : ℝ) := sub_nonneg.mpr hk_le
          have hA1 : 0 < 1 * (i.1 + 1 : ℝ) * (Real.exp ε - 1) + (v : ℝ) := by positivity
          have hAα : 0 < α' * (i.1 + 1 : ℝ) * (Real.exp ε - 1) + (v : ℝ) := by positivity
          have hB : 0 < (i.1 + 1 : ℝ) * Real.exp ε + (v : ℝ) - (i.1 + 1 : ℝ) := by
            nlinarith [Real.one_lt_exp_iff.mpr hε]
          have hfac : 1 * (i.1 + 1 : ℝ) * (Real.exp ε - 1) + (v : ℝ) ≤
              c * (α' * (i.1 + 1 : ℝ) * (Real.exp ε - 1) + (v : ℝ)) := by
            dsimp only [c]
            have h1 : 0 ≤ (1 - α') * α' * (i.1 + 1 : ℝ) * (Real.exp ε - 1) ^ 2 := by positivity
            have h2 : 0 ≤ (1 - α') * ((v : ℝ) - (i.1 + 1 : ℝ)) * (Real.exp ε - 1) := by positivity
            linarith
          rw [← mul_div_assoc, div_le_div_iff₀ (mul_pos hAα hB) (mul_pos hA1 hB)]
          nlinarith [mul_nonneg (show (0 : ℝ) ≤ (i.1 + 1 : ℝ) * ((v : ℝ) - (i.1 + 1 : ℝ)) by
            positivity) hB.le]
        have hstep : (v - 1 : ℝ) ^ 2 / ((v : ℝ) * (Real.exp ε - 1) ^ 2 * uldpDenom1 v ε 1 t) ≤
            (v - 1 : ℝ) ^ 2 / ((v : ℝ) * (Real.exp ε - 1) ^ 2 * (uldpDenom1 v ε α' t / c)) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
            (mul_le_mul_of_nonneg_left ((div_le_iff₀ hc_pos).mpr (by linarith)) (by positivity))
        refine hstep.trans_eq ?_
        field_simp [hv_pos.ne', hexp_pos.ne', hdα_pos.ne', hc_pos.ne']
    rw [hM2_one, hM3_one, add_zero, add_zero]
    nlinarith

/-- Full closed-interval converse bound: for $1 \le v < w$, $\epsilon > 0$, and
$\alpha \in [0, 1]$, $\inf_{t \in \Delta_v} M(\alpha, t) \le M^*(w, v, \epsilon)$. -/
theorem iInf_uldpObjectiveENNReal_le_optPUT {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w)
    {ε α : ℝ} (hε : 0 < ε) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (⨅ t ∈ probSimplex v, uldpObjectiveENNReal w v ε α t) ≤ optPUT w v ε := by
  rcases hα.1.eq_or_lt with rfl | hα0
  · refine ennreal_le_of_forall_pos_one_add_mul fun δ hδ ↦ ?_
    let α' : ℝ := δ / (1 + δ)
    have hα'_mem : α' ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨div_pos hδ (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
    have hinv : (1 - α')⁻¹ = 1 + δ := by
      dsimp only [α']; field_simp [show (1 : ℝ) + δ ≠ 0 by linarith]; ring
    calc (⨅ t ∈ probSimplex v, uldpObjectiveENNReal w v ε 0 t)
        ≤ ENNReal.ofReal (1 - α')⁻¹ *
            (⨅ t ∈ probSimplex v, uldpObjectiveENNReal w v ε α' t) :=
          iInf_le_mul_of_pointwise (inv_pos.mpr (sub_pos.mpr hα'_mem.2))
            fun t ht ↦ uldpObjectiveENNReal_zero_le_mul hv hvw hε hα'_mem ht
      _ ≤ ENNReal.ofReal (1 + δ) * optPUT w v ε := by
          rw [hinv]
          exact mul_le_mul_right
            (iInf_uldpObjectiveENNReal_le_optPUT_of_mem_Ioo hv hvw hε hα'_mem) _
  · rcases hα.2.eq_or_lt with rfl | hα1
    · refine ennreal_le_of_forall_pos_one_add_mul fun δ hδ ↦ ?_
      have hE_pos : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
      let η : ℝ := min (1 / 2) (δ / (Real.exp ε - 1))
      have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hδ hE_pos)
      have hη_lt : η < 1 := (min_le_left _ _).trans_lt (by norm_num)
      let α' : ℝ := 1 - η
      have hα'_mem : α' ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [α']; linarith, by dsimp [α']; linarith⟩
      have hfac_pos : 0 < 1 + (1 - α') * (Real.exp ε - 1) := by
        have : 0 < 1 - α' := sub_pos.mpr hα'_mem.2; positivity
      have hfac_le : 1 + (1 - α') * (Real.exp ε - 1) ≤ 1 + δ := by
        have hsub : 1 - α' = η := by dsimp [α']; ring
        rw [hsub]
        have h1 : η * (Real.exp ε - 1) ≤ δ :=
          (mul_le_mul_of_nonneg_right (min_le_right _ _) hE_pos.le).trans_eq
            (div_mul_cancel₀ δ hE_pos.ne')
        linarith
      calc (⨅ t ∈ probSimplex v, uldpObjectiveENNReal w v ε 1 t)
          ≤ ENNReal.ofReal (1 + (1 - α') * (Real.exp ε - 1)) *
              (⨅ t ∈ probSimplex v, uldpObjectiveENNReal w v ε α' t) :=
            iInf_le_mul_of_pointwise hfac_pos
              fun t ht ↦ uldpObjectiveENNReal_one_le_mul hv hvw hε hα'_mem ht
        _ ≤ ENNReal.ofReal (1 + δ) * optPUT w v ε :=
            mul_le_mul (ENNReal.ofReal_le_ofReal hfac_le)
              (iInf_uldpObjectiveENNReal_le_optPUT_of_mem_Ioo hv hvw hε hα'_mem)
              zero_le zero_le
    · exact iInf_uldpObjectiveENNReal_le_optPUT_of_mem_Ioo hv hvw hε ⟨hα0, hα1⟩

/-- **Proposition 9 (`prop:ConvPart`)**: for every $1 \le v < w$ and $\epsilon > 0$,
$\sup_{\alpha \in [0, 1]} \inf_{t \in \Delta_v} M(\alpha, t) \le M^*(w, v, \epsilon)$. -/
theorem prop_convPart {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w) {ε : ℝ} (hε : 0 < ε) :
    (⨆ α ∈ Set.Icc (0 : ℝ) 1, ⨅ t ∈ probSimplex v, uldpObjectiveENNReal w v ε α t) ≤
      optPUT w v ε :=
  iSup₂_le fun _ hα ↦ iInf_uldpObjectiveENNReal_le_optPUT hv hvw hε hα

/-- Saddle-point converse bound: at any saddle point $(\alpha^*, t^*)$ of `uldpObjective`,
$M(\alpha^*, t^*) \le M^*(w, v, \epsilon)$. -/
theorem uldpObjective_saddle_le_optPUT {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w)
    {ε αStar : ℝ} {tStar : Fin v → ℝ} (hε : 0 < ε)
    (hs : IsUldpSaddlePoint w v ε αStar tStar) :
    ENNReal.ofReal (uldpObjective w v ε αStar tStar) ≤ optPUT w v ε := by
  rw [← iSup_iInf_uldpObjectiveENNReal_eq_of_saddlePoint hv hvw hε hs]
  exact prop_convPart hv hvw hε

/-- Existential saddle-point converse: for $1 \le v < w$ and $\epsilon > 0$, there exists a saddle
point $(\alpha^*, t^*)$ with $M(\alpha^*, t^*) \le M^*(w, v, \epsilon)$. -/
theorem exists_saddlePoint_uldpObjective_le_optPUT {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (αStar : ℝ) (tStar : Fin v → ℝ),
      IsUldpSaddlePoint w v ε αStar tStar ∧
        ENNReal.ofReal (uldpObjective w v ε αStar tStar) ≤ optPUT w v ε := by
  obtain ⟨αStar, tStar, hs⟩ := exists_saddlePoint_uldpObjective hv hvw hε
  exact ⟨αStar, tStar, hs, uldpObjective_saddle_le_optPUT hv hvw hε hs⟩

/-! ### Section 2: Extremal LDP Mechanisms and Theorem 2 Eq. (13) -/

/-- Extremal $\epsilon$-LDP mechanism parameterized by $\gamma : \mathrm{ProtOut}\,v \to \mathbb{R}$
mapping $x \in [v]$ to $y \in \mathrm{ProtOut}\,v$ with probability $\gamma(y) e^\epsilon$ if
$x \in y$ and $\gamma(y)$ if $x \notin y$. -/
noncomputable def extremalLDPMech (v : ℕ) (ε : ℝ) (γ : ProtOut v → ℝ)
    (x : Fin v) (y : ProtOut v) : ℝ :=
  γ y * if x ∈ y.1 then Real.exp ε else 1

/-- Definitional unfolding of `extremalLDPMech`. -/
lemma extremalLDPMech_def (v : ℕ) (ε : ℝ) (γ : ProtOut v → ℝ) :
    extremalLDPMech v ε γ = fun x y ↦ γ y * if x ∈ y.1 then Real.exp ε else 1 := by rfl

/-- Evaluation of `extremalLDPMech`. -/
@[simp, grind =]
lemma extremalLDPMech_apply (v : ℕ) (ε : ℝ) (γ : ProtOut v → ℝ)
    (x : Fin v) (y : ProtOut v) :
    extremalLDPMech v ε γ x y = γ y * if x ∈ y.1 then Real.exp ε else 1 := by rfl

/-- Under `IsExtremalULDPGamma v v ε γ`, `extremalLDPMech v ε γ` is a valid privacy mechanism. -/
theorem isMechanism_extremalLDPMech {v : ℕ} {ε : ℝ} {γ : ProtOut v → ℝ}
    (hγ : IsExtremalULDPGamma v v ε γ) :
    IsMechanism (extremalLDPMech v ε γ) := by
  obtain ⟨hγ_nn, hγ_row⟩ := isExtremalULDPGamma_iff.mp hγ
  rw [isMechanism_iff]
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [extremalLDPMech_apply]
    exact mul_nonneg (hγ_nn y) (by split_ifs <;> [exact (Real.exp_pos ε).le; exact zero_le_one])
  · rw [← hγ_row x]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [extremalLDPMech_apply]; split_ifs <;> ring

/-- Under `IsExtremalULDPGamma v v ε γ` and $0 \le \epsilon$, `extremalLDPMech v ε γ` is an
$\epsilon$-LDP mechanism. -/
theorem isLDPMechanism_extremalLDPMech {v : ℕ} {ε : ℝ} (hε : 0 ≤ ε) {γ : ProtOut v → ℝ}
    (hγ : IsExtremalULDPGamma v v ε γ) :
    IsLDPMechanism v ε (extremalLDPMech v ε γ) := by
  have hγ_nn := (isExtremalULDPGamma_iff.mp hγ).1
  rw [isLDPMechanism_iff]
  refine ⟨isMechanism_extremalLDPMech hγ, fun x x' y ↦ ?_⟩
  have hexp1 : 1 ≤ Real.exp ε := Real.one_le_exp hε
  have hγy := hγ_nn y
  have h1 : extremalLDPMech v ε γ x y ≤ Real.exp ε * γ y := by
    rw [extremalLDPMech_apply]
    split_ifs <;> [exact (mul_comm _ _).le; (rw [mul_one]; exact le_mul_of_one_le_left hγy hexp1)]
  have h2 : γ y ≤ extremalLDPMech v ε γ x' y := by
    rw [extremalLDPMech_apply]
    split_ifs <;> [exact le_mul_of_one_le_right hγy hexp1; simp]
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos ε).le)

/-- The set of all extremal $\epsilon$-LDP mechanisms on `Fin v`. -/
def extremalLDPSet (v : ℕ) (ε : ℝ) : Set (Fin v → ProtOut v → ℝ) :=
  {Q | ∃ γ : ProtOut v → ℝ, IsExtremalULDPGamma v v ε γ ∧ Q = extremalLDPMech v ε γ}

/-- Definitional unfolding of `extremalLDPSet`. -/
lemma extremalLDPSet_def (v : ℕ) (ε : ℝ) :
    extremalLDPSet v ε =
      {Q | ∃ γ : ProtOut v → ℝ, IsExtremalULDPGamma v v ε γ ∧ Q = extremalLDPMech v ε γ} := by
  rfl

/-- Membership characterization for `extremalLDPSet`. -/
@[simp, grind =]
lemma mem_extremalLDPSet_iff {v : ℕ} {ε : ℝ} {Q : Fin v → ProtOut v → ℝ} :
    Q ∈ extremalLDPSet v ε ↔
      ∃ γ : ProtOut v → ℝ, IsExtremalULDPGamma v v ε γ ∧ Q = extremalLDPMech v ε γ := by rfl

/-- Every mechanism in `extremalLDPSet v ε` is a valid privacy mechanism. -/
lemma isMechanism_of_mem_extremalLDPSet {v : ℕ} {ε : ℝ} {Q : Fin v → ProtOut v → ℝ}
    (hQ : Q ∈ extremalLDPSet v ε) :
    IsMechanism Q := by
  rcases hQ with ⟨γ, hγ, rfl⟩
  exact isMechanism_extremalLDPMech hγ

/-- Compactness of `extremalLDPSet v ε` for $1 \le v$ and $0 \le \epsilon$. -/
theorem isCompact_extremalLDPSet {v : ℕ} (hv : 1 ≤ v) {ε : ℝ} (hε : 0 ≤ ε) :
    IsCompact (extremalLDPSet v ε) := by
  have himg : extremalLDPSet v ε = extremalLDPMech v ε '' extremalULDPGammaSet v v ε := by
    ext Q
    simp only [Set.mem_image, mem_extremalULDPGammaSet_iff, mem_extremalLDPSet_iff]
    exact ⟨fun ⟨γ, hγ, h⟩ ↦ ⟨γ, hγ, h.symm⟩, fun ⟨γ, hγ, h⟩ ↦ ⟨γ, hγ, h.symm⟩⟩
  rw [himg]
  have hcont : Continuous (extremalLDPMech v ε) :=
    continuous_pi fun x ↦ continuous_pi fun y ↦ (continuous_apply y).mul continuous_const
  exact (isCompact_extremalULDPGammaSet hv hε).image hcont

private lemma exists_protOut_conic_decomp {v : ℕ} (hv : 1 ≤ v) {ε : ℝ} (hε : 0 < ε)
    (q : Fin v → ℝ) (hq_nonneg : ∀ x : Fin v, 0 ≤ q x)
    (hq_le : ∀ x x' : Fin v, q x ≤ Real.exp ε * q x') :
    ∃ c : ProtOut v → ℝ,
      (∀ y : ProtOut v, 0 ≤ c y) ∧
      ∀ x : Fin v, q x = ∑ y : ProtOut v, c y * if x ∈ y.1 then Real.exp ε else 1 := by
  classical
  obtain ⟨c0, hc0_nn, hc0_eq⟩ := exists_conic_staircaseVec hv hε q hq_nonneg hq_le
  let yU : ProtOut v := protOutUniv v hv
  let c : ProtOut v → ℝ := fun y ↦ c0 y.1 + if y = yU then Real.exp (-ε) * c0 ∅ else 0
  refine ⟨c, fun y ↦ add_nonneg (hc0_nn y.1) (by
    split_ifs <;> [exact mul_nonneg (Real.exp_pos _).le (hc0_nn ∅); exact le_rfl]), fun x ↦ ?_⟩
  rw [hc0_eq x]
  have hsplit : ∑ z : Finset (Fin v), c0 z * staircaseVec v ε z x =
      c0 ∅ * staircaseVec v ε ∅ x +
        ∑ z ∈ Finset.univ.erase (∅ : Finset (Fin v)), c0 z * staircaseVec v ε z x :=
    (Finset.add_sum_erase Finset.univ (fun z ↦ c0 z * staircaseVec v ε z x)
      (Finset.mem_univ ∅)).symm
  have hbij : ∑ z ∈ Finset.univ.erase (∅ : Finset (Fin v)), c0 z * staircaseVec v ε z x =
      ∑ y : ProtOut v, c0 y.1 * staircaseVec v ε y.1 x := by
    refine (Finset.sum_bij (fun (y : ProtOut v) _ ↦ y.1) ?_ ?_ ?_ fun _ _ ↦ rfl).symm
    · intro y _; exact Finset.mem_erase.mpr ⟨y.2.ne_empty, Finset.mem_univ _⟩
    · intro y₁ _ y₂ _ h; exact Subtype.ext h
    · intro z hz
      exact ⟨⟨z, Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hz).1⟩,
        Finset.mem_univ _, rfl⟩
  rw [hsplit, hbij]
  simp_rw [c, add_mul, Finset.sum_add_distrib]
  have htail : (∑ y : ProtOut v,
        (if y = yU then Real.exp (-ε) * c0 ∅ else 0) * if x ∈ y.1 then Real.exp ε else 1) =
      c0 ∅ * staircaseVec v ε ∅ x := by
    rw [Finset.sum_eq_single yU]
    · simp only [↓reduceIte, yU, protOutUniv_val, Finset.mem_univ, staircaseVec_apply,
        Finset.notMem_empty, mul_one, Real.exp_neg]
      field_simp [(Real.exp_pos ε).ne']
    · intro y _ hy; simp [hy]
    · intro h; exact absurd (Finset.mem_univ yU) h
  rw [htail, add_comm]
  congr 1
  exact Finset.sum_congr rfl fun y _ ↦ by rw [staircaseVec_apply]

/-- Extremal $\epsilon$-LDP degradation: for $1 \le v$ and $\epsilon > 0$, `extremalLDPSet v ε`
statistically degrades every $\epsilon$-LDP mechanism on `Fin v`. -/
theorem extremalLDPSet_degrades {v : ℕ} (hv : 1 ≤ v) {ε : ℝ} (hε : 0 < ε)
    {Ytilde : Type*} [Fintype Ytilde] {Qtilde : Fin v → Ytilde → ℝ}
    (hQt : IsLDPMechanism v ε Qtilde) :
    ∃ Q ∈ extremalLDPSet v ε, Degrades Q Qtilde := by
  classical
  obtain ⟨hmech, hldp⟩ := isLDPMechanism_iff.mp hQt
  have hcol : ∀ yt : Ytilde, ∃ c : ProtOut v → ℝ,
      (∀ y, 0 ≤ c y) ∧
      ∀ x : Fin v, Qtilde x yt = ∑ y : ProtOut v, c y * if x ∈ y.1 then Real.exp ε else 1 :=
    fun yt ↦ exists_protOut_conic_decomp hv hε (fun x ↦ Qtilde x yt)
      (fun x ↦ hmech.nonneg x yt) (fun x x' ↦ hldp x x' yt)
  let γcol : Ytilde → ProtOut v → ℝ := fun yt ↦ (hcol yt).choose
  have hγcol_nn : ∀ yt y, 0 ≤ γcol yt y := fun yt ↦ (hcol yt).choose_spec.1
  have hQ_eq : ∀ yt x, Qtilde x yt =
      ∑ y : ProtOut v, γcol yt y * if x ∈ y.1 then Real.exp ε else 1 :=
    fun yt ↦ (hcol yt).choose_spec.2
  let γ : ProtOut v → ℝ := fun y ↦ ∑ yt : Ytilde, γcol yt y
  have hγ_nn : ∀ y : ProtOut v, 0 ≤ γ y := fun y ↦ Finset.sum_nonneg fun yt _ ↦ hγcol_nn yt y
  have hγ : IsExtremalULDPGamma v v ε γ := by
    rw [isExtremalULDPGamma_iff]
    refine ⟨hγ_nn, fun x ↦ ?_⟩
    calc ∑ y : ProtOut v, γ y * (1 + (Real.exp ε - 1) * if x ∈ y.1 then 1 else 0)
        = ∑ y : ProtOut v, ∑ yt : Ytilde, γcol yt y * if x ∈ y.1 then Real.exp ε else 1 :=
          Finset.sum_congr rfl fun y _ ↦ by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun yt _ ↦ by split_ifs <;> ring
      _ = ∑ yt : Ytilde, ∑ y : ProtOut v, γcol yt y * if x ∈ y.1 then Real.exp ε else 1 :=
          Finset.sum_comm
      _ = ∑ yt : Ytilde, Qtilde x yt := Finset.sum_congr rfl fun yt _ ↦ (hQ_eq yt x).symm
      _ = 1 := hmech.sum_eq_one x
  by_cases hne : Nonempty Ytilde
  swap
  · have : IsEmpty Ytilde := not_nonempty_iff.mp hne
    have h0 := hmech.sum_eq_one ⟨0, hv⟩
    simp at h0
  obtain ⟨yt₀⟩ := hne
  let pmf₀ : Ytilde → ℝ := fun yt ↦ if yt = yt₀ then 1 else 0
  let T : ProtOut v → Ytilde → ℝ := fun y yt ↦ if γ y = 0 then pmf₀ yt else γcol yt y / γ y
  have hT_kern : InformationTheory.IsDiscreteMarkovKernel T := by
    rw [InformationTheory.isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
    refine ⟨fun y yt ↦ ?_, fun y ↦ ?_⟩
    · dsimp only [T, pmf₀]
      split_ifs
      · exact zero_le_one
      · exact le_rfl
      · exact div_nonneg (hγcol_nn yt y) (hγ_nn y)
    · dsimp only [T]
      by_cases hy0 : γ y = 0
      · simp [hy0, pmf₀]
      · simp only [hy0, ↓reduceIte, ← Finset.sum_div]; exact div_self hy0
  refine ⟨extremalLDPMech v ε γ, ⟨γ, hγ, rfl⟩, ?_⟩
  rw [degrades_def]
  refine ⟨T, hT_kern, fun x yt ↦ ?_⟩
  rw [hQ_eq yt x]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [extremalLDPMech_apply]; dsimp only [T]
  by_cases hy0 : γ y = 0
  · have hycol0 : γcol yt y = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun yt' _ ↦ hγcol_nn yt' y).mp hy0 yt (Finset.mem_univ yt)
    simp only [hy0, ↓reduceIte, hycol0, zero_mul]
  · simp only [hy0, ↓reduceIte]; field_simp [hy0]

private lemma sum_fin_ite_mem_real {v : ℕ} (s : Finset (Fin v)) (a b : ℝ) :
    (∑ x : Fin v, if x ∈ s then a else b) =
      (s.card : ℝ) * a + ((v : ℝ) - (s.card : ℝ)) * b := by
  have hcard : (s.card : ℝ) + ((Finset.univ.filter (fun x : Fin v ↦ x ∉ s)).card : ℝ) =
      (v : ℝ) := by
    have h := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin v)) (· ∈ s)
      (fun _ ↦ (1 : ℝ))
    simpa [Finset.filter_mem_eq_inter] using h
  have hc : ((Finset.univ.filter (fun x : Fin v ↦ x ∉ s)).card : ℝ) = (v : ℝ) - (s.card : ℝ) := by
    linarith
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
    Finset.filter_mem_eq_inter, Finset.univ_inter, hc]

private lemma sum_sq_dotProduct_directionSubspace_onb {v : ℕ} (hv : 1 ≤ v) (z : Fin v → ℝ) :
    let B := subspaceONB (directionSubspace v) (finrank_directionSubspace v)
    ∑ j : Fin (v - 1), (dotProduct z (B j)) ^ 2 =
      ∑ x : Fin v, (z x - (∑ x' : Fin v, z x') / (v : ℝ)) ^ 2 := by
  intro B
  have hv_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let c : ℝ := (∑ x' : Fin v, z x') / (v : ℝ)
  let z' : Fin v → ℝ := fun x ↦ z x - c
  have hz'_mem : z' ∈ directionSubspace v := by
    rw [mem_directionSubspace]
    simp only [z', Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, c]
    field_simp [hv_ne]; ring
  have hcongr : ∑ j : Fin (v - 1), (dotProduct z (B j)) ^ 2 =
      ∑ j : Fin (v - 1), (dotProduct z' (B j)) ^ 2 := by
    refine Finset.sum_congr rfl fun j _ ↦ congrArg (· ^ 2) ?_
    have h0 : ∑ x : Fin v, B j x = 0 := mem_directionSubspace.mp (subspaceONB_mem _ _ j)
    have hsub : dotProduct z' (B j) = dotProduct z (B j) - c * ∑ x : Fin v, B j x := by
      simp only [dotProduct, z', sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [hsub, h0, mul_zero, sub_zero]
  rw [hcongr]
  exact sum_sq_dotProduct_subspaceONB_of_mem (directionSubspace v)
    (finrank_directionSubspace v) hz'_mem

private lemma sum_protOut_gamma_mul_fn {v : ℕ} (hv : 1 ≤ v) {ε : ℝ} (hε : 0 ≤ ε)
    (γ : ProtOut v → ℝ) (g : ℝ → ℝ) :
    ∑ y : ProtOut v, γ y * g (y.1.card : ℝ) =
      ∑ j : Fin v,
        ((v : ℝ) / ((j.1 + 1 : ℝ) * Real.exp ε + (v : ℝ) - (j.1 + 1 : ℝ)) *
          tOfExtremal v ε γ j) * g (j.1 + 1 : ℝ) := by
  have hv_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpart : ∀ f : ProtOut v → ℝ,
      ∑ j : Fin v, ∑ y : ProtOut v, (if y.1.card = j.1 + 1 then f y else 0) =
        ∑ y : ProtOut v, f y := fun f ↦ by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hpos : 1 ≤ y.1.card := Finset.Nonempty.card_pos y.2
    have hle : y.1.card ≤ v := (Finset.card_le_univ y.1).trans (Fintype.card_fin v).le
    let j₀ : Fin v := ⟨y.1.card - 1, by omega⟩
    simp_rw [show ∀ j : Fin v, (y.1.card = j.1 + 1) ↔ j = j₀ from
      fun j ↦ by rw [Fin.ext_iff]; dsimp [j₀]; omega]
    simp
  rw [← hpart (fun y ↦ γ y * g (y.1.card : ℝ))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hd_pos : 0 < (j.1 + 1 : ℝ) * Real.exp ε + (v : ℝ) - (j.1 + 1 : ℝ) := by
    have hle : (j.1 + 1 : ℝ) ≤ v := by exact_mod_cast j.2
    nlinarith [Real.one_le_exp hε]
  rw [tOfExtremal_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  split_ifs with h
  · rw [show (y.1.card : ℝ) = (j.1 + 1 : ℝ) from by exact_mod_cast h]
    field_simp [hv_ne, hd_pos.ne']
  · simp

/-- Exact Fisher information trace of an extremal $\epsilon$-LDP mechanism at the uniform
distribution $P_{\mathrm{unif}}(x) = 1 / v$. -/
theorem trace_fisherMatrix_extremalLDPMech_unif {v : ℕ} (hv : 1 ≤ v) {ε : ℝ} (hε : 0 ≤ ε)
    {γ : ProtOut v → ℝ} (hγ : IsExtremalULDPGamma v v ε γ) :
    let Punif : Fin v → ℝ := fun _ ↦ 1 / (v : ℝ)
    let B := subspaceONB (directionSubspace v) (finrank_directionSubspace v)
    (fisherMatrix (extremalLDPMech v ε γ) B Punif).trace =
      ∑ j : Fin v, tOfExtremal v ε γ j *
        ((v : ℝ) * (j.1 + 1 : ℝ) * ((v : ℝ) - (j.1 + 1 : ℝ)) * (Real.exp ε - 1) ^ 2 /
          ((j.1 + 1 : ℝ) * Real.exp ε + (v : ℝ) - (j.1 + 1 : ℝ)) ^ 2) := by
  intro Punif B
  have hγ_nn := (isExtremalULDPGamma_iff.mp hγ).1
  have hv_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmarg : ∀ y : ProtOut v,
      outputMarginal (extremalLDPMech v ε γ) Punif y =
        γ y * ((y.1.card : ℝ) * Real.exp ε + (v : ℝ) - (y.1.card : ℝ)) / (v : ℝ) := fun y ↦ by
    rw [outputMarginal_apply]
    have hcongr : ∑ x : Fin v, Punif x * extremalLDPMech v ε γ x y =
        (1 / (v : ℝ)) * (γ y * ∑ x : Fin v, if x ∈ y.1 then Real.exp ε else 1) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      dsimp only [Punif]; rw [extremalLDPMech_apply]
    rw [hcongr, sum_fin_ite_mem_real y.1 (Real.exp ε) 1]; ring
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, fisherMatrix_apply, fisherInfo_apply, scoreDir_apply, ← sq]
  rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
  let g : ℝ → ℝ := fun k ↦
    k * ((v : ℝ) - k) * (Real.exp ε - 1) ^ 2 / (k * Real.exp ε + (v : ℝ) - k)
  have hterm : ∀ y : ProtOut v,
      outputMarginal (extremalLDPMech v ε γ) Punif y *
          ∑ j : Fin (v - 1), (dotProduct (scoreVec (extremalLDPMech v ε γ) Punif y) (B j)) ^ 2 =
        γ y * g (y.1.card : ℝ) := fun y ↦ by
    by_cases hγy : 0 < γ y
    · have hk_le : (y.1.card : ℝ) ≤ v := by
        exact_mod_cast (Finset.card_le_univ y.1).trans (Fintype.card_fin v).le
      have hd_pos : 0 < (y.1.card : ℝ) * Real.exp ε + (v : ℝ) - (y.1.card : ℝ) := by
        have hk_pos : (0 : ℝ) < y.1.card := Nat.cast_pos.mpr (Finset.Nonempty.card_pos y.2)
        nlinarith [Real.one_le_exp hε]
      rw [sum_sq_dotProduct_directionSubspace_onb hv]
      have hmean : (∑ x' : Fin v, scoreVec (extremalLDPMech v ε γ) Punif y x') / (v : ℝ) = 1 := by
        simp_rw [scoreVec_apply, hmarg y, extremalLDPMech_apply]
        rw [← Finset.sum_div, ← Finset.mul_sum, sum_fin_ite_mem_real y.1 (Real.exp ε) 1]
        field_simp [hv_ne, hγy.ne', hd_pos.ne']
        ring
      have hsq : ∀ x : Fin v,
          (scoreVec (extremalLDPMech v ε γ) Punif y x -
              (∑ x' : Fin v, scoreVec (extremalLDPMech v ε γ) Punif y x') / (v : ℝ)) ^ 2 =
            if x ∈ y.1 then
              (((v : ℝ) - (y.1.card : ℝ)) * (Real.exp ε - 1) /
                ((y.1.card : ℝ) * Real.exp ε + (v : ℝ) - (y.1.card : ℝ))) ^ 2
            else
              ((-(y.1.card : ℝ)) * (Real.exp ε - 1) /
                ((y.1.card : ℝ) * Real.exp ε + (v : ℝ) - (y.1.card : ℝ))) ^ 2 := fun x ↦ by
        rw [hmean, scoreVec_apply, hmarg y, extremalLDPMech_apply]
        set d : ℝ := (y.1.card : ℝ) * Real.exp ε + (v : ℝ) - (y.1.card : ℝ)
        split_ifs
        · refine congrArg (· ^ 2) ?_
          have h1 :
              γ y * Real.exp ε / (γ y * d / (v : ℝ)) - 1 = ((v : ℝ) * Real.exp ε - d) / d := by
            field_simp [hv_ne, hγy.ne', hd_pos.ne']
          rw [h1]; congr 1; dsimp only [d]; ring
        · refine congrArg (· ^ 2) ?_
          have h1 : γ y * 1 / (γ y * d / (v : ℝ)) - 1 = ((v : ℝ) - d) / d := by
            field_simp [hv_ne, hγy.ne', hd_pos.ne']
          rw [h1]; congr 1; dsimp only [d]; ring
      simp_rw [hsq]
      rw [sum_fin_ite_mem_real y.1, hmarg y]
      dsimp only [g]
      field_simp [hv_ne, hd_pos.ne']
      ring
    · have hγ0 : γ y = 0 := le_antisymm (not_lt.mp hγy) (hγ_nn y)
      rw [hmarg y, hγ0, zero_mul, zero_div, zero_mul, zero_mul]
  simp_rw [hterm]
  rw [sum_protOut_gamma_mul_fn hv hε γ g]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [g]
  have hd_pos : 0 < (j.1 + 1 : ℝ) * Real.exp ε + (v : ℝ) - (j.1 + 1 : ℝ) := by
    have hle : (j.1 + 1 : ℝ) ≤ v := by exact_mod_cast j.2
    nlinarith [Real.one_le_exp hε]
  field_simp [hd_pos.ne']

private lemma bdError_pos {v k : ℕ} (hk1 : 1 ≤ k) (hkv : k < v) {ε : ℝ} (hε : 0 < ε) :
    0 < bdError v k ε := by
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr (by omega)
  have hv1 : (0 : ℝ) < (v : ℝ) - 1 := by
    have : (1 : ℝ) < v := by exact_mod_cast (by omega : 1 < v)
    linarith
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hvk_pos : (0 : ℝ) < (v : ℝ) - k := sub_pos.mpr (Nat.cast_lt.mpr hkv)
  have hexp_pos : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have hK_pos : 0 < (k : ℝ) * Real.exp ε + (v : ℝ) - (k : ℝ) := by
    nlinarith [Real.one_lt_exp_iff.mpr hε]
  rw [bdError_def]
  positivity

/-- Inverse-trace lower bound for any extremal $\epsilon$-LDP mechanism at the uniform
distribution: for $v \ge 2$, $\epsilon > 0$, and $k^* \in K^*(v, \epsilon)$,
$R^{\mathrm{BD}}(v, k^*, \epsilon) \le \mathrm{tr}_{-1}(J_{P_{\mathrm{unif}}, Q})$. -/
theorem bdError_le_trInv_fisherMatrix_extremalLDPMech {v kStar : ℕ} (hv : 2 ≤ v)
    {ε : ℝ} (hε : 0 < ε) (hk : kStar ∈ bdOptimalKSet v ε) {γ : ProtOut v → ℝ}
    (hγ : IsExtremalULDPGamma v v ε γ) :
    let Punif : Fin v → ℝ := fun _ ↦ 1 / (v : ℝ)
    let B := subspaceONB (directionSubspace v) (finrank_directionSubspace v)
    ENNReal.ofReal (bdError v kStar ε) ≤ trInv (fisherMatrix (extremalLDPMech v ε γ) B Punif) := by
  intro Punif B
  set A := fisherMatrix (extremalLDPMech v ε γ) B Punif
  by_cases hpd : A.PosDef
  · have : Nonempty (Fin (v - 1)) := ⟨⟨0, by omega⟩⟩
    have htr_pos : 0 < A.trace := hpd.trace_pos
    have hk_icc := Finset.mem_Icc.mp hk.1
    have hbd_pos : 0 < bdError v kStar ε := bdError_pos hk_icc.1 (by omega) hε
    have hv1_pos : (0 : ℝ) < (v : ℝ) - 1 := by
      have : (1 : ℝ) < v := by exact_mod_cast (by omega : 1 < v)
      linarith
    have ht_mem := tOfExtremal_mem_stdSimplex (by omega : 1 ≤ v) hε.le hγ
    have htr_le : A.trace ≤ ((v : ℝ) - 1) ^ 2 / bdError v kStar ε := by
      rw [show A.trace = _ from trace_fisherMatrix_extremalLDPMech_unif (by omega) hε.le hγ]
      calc ∑ j : Fin v, tOfExtremal v ε γ j *
              ((v : ℝ) * (j.1 + 1 : ℝ) * ((v : ℝ) - (j.1 + 1 : ℝ)) * (Real.exp ε - 1) ^ 2 /
                ((j.1 + 1 : ℝ) * Real.exp ε + (v : ℝ) - (j.1 + 1 : ℝ)) ^ 2)
          ≤ ∑ j : Fin v, tOfExtremal v ε γ j * (((v : ℝ) - 1) ^ 2 / bdError v kStar ε) := by
            refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (ht_mem.nonneg j)
            by_cases hlast : j.1 + 1 = v
            · have hsub : (v : ℝ) - (j.1 + 1 : ℝ) = 0 := by
                have : (j.1 + 1 : ℝ) = v := by exact_mod_cast hlast
                linarith
              rw [hsub]; simp only [mul_zero, zero_mul, zero_div]
              exact div_nonneg (sq_nonneg _) hbd_pos.le
            · have hj_mem : j.1 + 1 ∈ Finset.Icc 1 (v - 1) :=
                Finset.mem_Icc.mpr ⟨by omega, by omega⟩
              have hj_bd_pos : 0 < bdError v (j.1 + 1) ε := bdError_pos (by omega) (by omega) hε
              have hinv_eq : (v : ℝ) * (j.1 + 1 : ℝ) * ((v : ℝ) - (j.1 + 1 : ℝ)) *
                    (Real.exp ε - 1) ^ 2 /
                    ((j.1 + 1 : ℝ) * Real.exp ε + (v : ℝ) - (j.1 + 1 : ℝ)) ^ 2 =
                  ((v : ℝ) - 1) ^ 2 / bdError v (j.1 + 1) ε := by
                rw [bdError_def]
                have hexp_ne : Real.exp ε - 1 ≠ 0 :=
                  (sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)).ne'
                have hv_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
                have hvk_ne : (v : ℝ) - (j.1 + 1 : ℝ) ≠ 0 := by
                  have : (j.1 + 1 : ℝ) < v := by exact_mod_cast (by omega : j.1 + 1 < v)
                  linarith
                have hK_ne : (j.1 + 1 : ℝ) * Real.exp ε + (v : ℝ) - (j.1 + 1 : ℝ) ≠ 0 := by
                  have hle : (j.1 + 1 : ℝ) ≤ v := by exact_mod_cast j.2
                  nlinarith [Real.one_lt_exp_iff.mpr hε]
                push_cast
                field_simp [hv_ne, hv1_pos.ne', hvk_ne, hexp_ne, hK_ne]
              rw [hinv_eq]
              exact div_le_div_of_nonneg_left (sq_nonneg _) hbd_pos (hk.2 (j.1 + 1) hj_mem)
        _ = ((v : ℝ) - 1) ^ 2 / bdError v kStar ε := by
            rw [← Finset.sum_mul, ht_mem.sum_eq_one, one_mul]
    have hbd_le : bdError v kStar ε ≤ (Fintype.card (Fin (v - 1)) : ℝ) ^ 2 / A.trace := by
      rw [Fintype.card_fin, Nat.cast_sub (by omega : 1 ≤ v), Nat.cast_one]
      have h1 : ((v : ℝ) - 1) ^ 2 / (((v : ℝ) - 1) ^ 2 / bdError v kStar ε) ≤
          ((v : ℝ) - 1) ^ 2 / A.trace :=
        div_le_div_of_nonneg_left (sq_nonneg _) htr_pos htr_le
      have h2 : ((v : ℝ) - 1) ^ 2 / (((v : ℝ) - 1) ^ 2 / bdError v kStar ε) =
          bdError v kStar ε := by
        field_simp [hv1_pos.ne', hbd_pos.ne']
      rwa [h2] at h1
    exact (ENNReal.ofReal_le_ofReal hbd_le).trans (div_sq_trace_le_trInv A)
  · rw [trInv_of_not_posDef hpd]; exact le_top

/-- Achievability upper bound for $\epsilon$-LDP: for $v \ge 2$, $1 \le k \le v - 1$, and
$\epsilon > 0$, $M^*(v, v, \epsilon) \le R^{\mathrm{BD}}(v, k, \epsilon)$. -/
theorem optPUT_self_le_bdError {v k : ℕ} (hv : 2 ≤ v) (hk : k ∈ Finset.Icc 1 (v - 1))
    {ε : ℝ} (hε : 0 < ε) :
    optPUT v v ε ≤ ENNReal.ofReal (bdError v k ε) := by
  have hk_icc := Finset.mem_Icc.mp hk
  have hkv : k < v := by omega
  have hbd := isBlockDesign_completeBlockDesign hk_icc.1 hkv.le
  have hb := one_le_completeBDBlocks hkv.le
  have huldp : IsULDPMechanism v v ε
      (bdMechanism (completeBlockDesign v k) (completeBDBlocks v k) (completeBDRep v k) ε) :=
    (isULDPMechanism_self_iff_isLDPMechanism v ε _).mpr
      (isLDPMechanism_bdMechanism hbd (by omega) hb hε.le)
  exact (optPUT_le_asymptoticError huldp (bdEstimator (completeBlockDesign v k) k ε)).trans_eq
    (asymptoticError_bdMechanism_eq hbd hb hk_icc.1 hkv hε)

/-- Converse lower bound for $\epsilon$-LDP: for $v \ge 2$, $\epsilon > 0$, and
$k^* \in K^*(v, \epsilon)$, $R^{\mathrm{BD}}(v, k^*, \epsilon) \le M^*(v, v, \epsilon)$. -/
theorem bdError_le_optPUT_self {v kStar : ℕ} (hv : 2 ≤ v) {ε : ℝ} (hε : 0 < ε)
    (hk : kStar ∈ bdOptimalKSet v ε) :
    ENNReal.ofReal (bdError v kStar ε) ≤ optPUT v v ε := by
  have hcr := unifAsympCRLB_fin (w := v) hv
    (isCompact_extremalLDPSet (by omega) hε.le)
    (fun Q hQ ↦ isMechanism_of_mem_extremalLDPSet hQ)
    (fun m ↦ {Q : Fin v → Fin m → ℝ | IsULDPMechanism v v ε Q})
    (fun _ _ hQt ↦ extremalLDPSet_degrades (by omega) hε
      ((isULDPMechanism_self_iff_isLDPMechanism v ε _).mp hQt))
  let Punif : Fin v → ℝ := fun _ ↦ 1 / (v : ℝ)
  have hv_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hPunif : Punif ∈ probSimplexInterior v := by
    rw [mem_probSimplexInterior_iff, mem_probSimplex_iff]
    refine ⟨⟨fun _ ↦ by positivity, ?_⟩, fun _ ↦ by positivity⟩
    simp only [Punif, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_one_div_cancel hv_ne
  have hcr_at :
      (⨅ Q ∈ extremalLDPSet v ε,
          trInv (fisherMatrix Q
            (subspaceONB (directionSubspace v) (finrank_directionSubspace v)) Punif)) ≤
        optPUT v v ε := by
    rw [optPUT_def]; simp_rw [optPUTFinite_def]
    exact (le_iSup₂_of_le Punif hPunif le_rfl).trans hcr
  refine le_trans ?_ hcr_at
  refine le_iInf₂ fun Q hQ ↦ ?_
  rcases mem_extremalLDPSet_iff.mp hQ with ⟨γ, hγ, rfl⟩
  exact bdError_le_trInv_fisherMatrix_extremalLDPMech hv hε hk hγ

/-- **Theorem 2 (`thm:BD_opt`, eq. (13)), optimal-$k^*$ form**: for $v \ge 2$, $\epsilon > 0$,
and any $k^* \in K^*(v, \epsilon)$, $M^*(v, v, \epsilon) = R^{\mathrm{BD}}(v, k^*, \epsilon)$. -/
theorem optPUT_self_eq_bdError_of_mem {v kStar : ℕ} (hv : 2 ≤ v) {ε : ℝ} (hε : 0 < ε)
    (hk : kStar ∈ bdOptimalKSet v ε) :
    optPUT v v ε = ENNReal.ofReal (bdError v kStar ε) :=
  le_antisymm (optPUT_self_le_bdError hv hk.1 hε) (bdError_le_optPUT_self hv hε hk)

/-- **Theorem 2 (`thm:BD_opt`, eq. (13))**: for $v \ge 2$ and $\epsilon > 0$,
$M^*(v, v, \epsilon) = \min_{k \in [v - 1]} R^{\mathrm{BD}}(v, k, \epsilon)$. -/
theorem optPUT_self_eq_min_bdError {v : ℕ} (hv : 2 ≤ v) {ε : ℝ} (hε : 0 < ε) :
    optPUT v v ε = ⨅ k ∈ Finset.Icc 1 (v - 1), ENNReal.ofReal (bdError v k ε) := by
  obtain ⟨kStar, hkStar⟩ := bdOptimalKSet_nonempty hv ε
  rw [optPUT_self_eq_bdError_of_mem hv hε hkStar]
  refine le_antisymm ?_ (iInf₂_le kStar hkStar.1)
  exact le_iInf₂ fun k hk ↦ ENNReal.ofReal_le_ofReal (hkStar.2 k hk)

end Papers.arxiv_2509_24173
