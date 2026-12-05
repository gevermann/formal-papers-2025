module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ekaterina A. Ladykova, Olga S. Rozanova,
   "On non-uniqueness in the option valuation problem", arXiv:2501.18721,
   https://arxiv.org/abs/2501.18721. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_18721.CEVConvolutionCauchy
public import Papers.arxiv_2501_18721.SublinearUniqueness

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Call-Option Non-Uniqueness Synthesis and Selection Criteria ($\alpha > 1$)

Formalization of Section 7 (and the Section 1 second-moment finite-variance threshold
$\alpha > 3/2$) of Ekaterina A. Ladykova and Olga S. Rozanova, *On non-uniqueness in the option
valuation problem* (`arXiv:2501.18721v1`):

1. **Finite-variance threshold $\alpha > 3/2$** (Section 1, `main.tex` L161): exact equivalence
   `IntegrableOn (fun η ↦ η ^ 2 * cevFundSol σ α t x η) (Set.Ioi 0) ↔ 3 / 2 < α` for
   $\alpha > 1$ (Heston--Loewenstein--Willard).
2. **One-parameter bubble continuum `cevCallFamily`** (Section 7, `main.tex` L456--462): infinitely
   many distinct `IsCEVClosedCauchySol σ α T (callPayoff K)` solutions for every $\alpha > 1$,
   satisfying the traditional boundary conditions `\eqref{BC_opt}` (`HasOptionBoundaryLimitsIoi`)
   whenever $c > 0$, while `cevConvolutionClosedCall` stays uniformly bounded at fixed $t > 0$
   and violates `\eqref{BC_opt}`.
3. **Selection criteria** (Section 7, `main.tex` L463--467): put-call parity against bounded put
   solutions (`cevCallFamily_one_eq_putCallParity`, `cev_call_eq_of_putCallParity_of_one_le`,
   `cev_put_eq_cevConvolutionCauchy_of_bounded`) and selection via `\eqref{SolE}` / sublinear
   difference (`cev_eq_cevConvolutionClosedCall_of_sublinear_diff`).

## Main declarations

- `Papers.arxiv_2501_18721.integrableOn_sq_mul_cevFundSol_iff_three_halves_lt`
- `Papers.arxiv_2501_18721.cevCallFamily`,
  `Papers.arxiv_2501_18721.cevCallFamily_isCEVClosedCauchySol`,
  `Papers.arxiv_2501_18721.cevCallFamily_strictMono_param`,
  `Papers.arxiv_2501_18721.cevConvolutionClosedCall_bdd_of_pos_time`,
  `Papers.arxiv_2501_18721.not_hasOptionBoundaryLimitsIoi_cevConvolutionClosedCall`,
  `Papers.arxiv_2501_18721.cevCallFamily_hasOptionBoundaryLimitsIoi`,
  `Papers.arxiv_2501_18721.cev_call_nonuniqueness_of_one_lt`.
- `Papers.arxiv_2501_18721.cevCallFamily_one_eq_putCallParity`,
  `Papers.arxiv_2501_18721.cev_call_eq_of_putCallParity_of_one_le`,
  `Papers.arxiv_2501_18721.cev_put_eq_cevConvolutionCauchy_of_bounded`,
  `Papers.arxiv_2501_18721.cev_eq_cevConvolutionClosedCall_of_sublinear_diff`.

## Source correspondence

- **Finite variance boundary for $\alpha > 1$** (Section 1,
  `main.tex` L161):
  `Papers.arxiv_2501_18721.integrableOn_sq_mul_cevFundSol_iff_three_halves_lt`.
- **Section 7 (Call-option non-uniqueness synthesis)**
  (`main.tex` L456--468):
  `Papers.arxiv_2501_18721.cevCallFamily`,
  `Papers.arxiv_2501_18721.cevCallFamily_isCEVClosedCauchySol`,
  `Papers.arxiv_2501_18721.cevCallFamily_hasOptionBoundaryLimitsIoi`,
  `Papers.arxiv_2501_18721.cev_call_nonuniqueness_of_one_lt`,
  `Papers.arxiv_2501_18721.cevCallFamily_one_eq_putCallParity`,
  `Papers.arxiv_2501_18721.cev_call_eq_of_putCallParity_of_one_le`,
  `Papers.arxiv_2501_18721.cev_eq_cevConvolutionClosedCall_of_sublinear_diff`.

## Formalization Notes

None (see `CEVConvolution.lean`, `CoxHobsonAndSingular.lean`, and `SubcriticalUniqueness.lean`
for source discrepancies referenced in Section 7).
-/

public section

noncomputable section

open scoped Topology

namespace Papers.arxiv_2501_18721

open Filter MeasureTheory Set

/-! ### 1. Finite Second-Moment (Variance) Threshold $\alpha > 3/2$ -/

/-- **Heston--Loewenstein--Willard finite-variance boundary (`main.tex` L161)**: for $\sigma > 0$,
$\alpha > 1$, $t > 0$, and $x > 0$, the CEV transition density $\bar{\mathcal{E}}_\alpha(t, x;
\cdot)$ has finite second moment $\int_0^\infty \eta^2\,\bar{\mathcal{E}}_\alpha(t, x; \eta)\,d\eta
< \infty$ if and only if $\alpha > 3/2$. -/
theorem integrableOn_sq_mul_cevFundSol_iff_three_halves_lt {σ α t x : ℝ}
    (hσ : 0 < σ) (hα : 1 < α) (ht : 0 < t) (hx : 0 < x) :
    IntegrableOn (fun η ↦ η ^ 2 * cevFundSol σ α t x η) (Set.Ioi 0) ↔ 3 / 2 < α := by
  set L := ((1 / (2 * t)) * (2 * t) ^ (-fellerNu α) *
      Real.exp (-fellerCoord σ α x / (2 * t)) / Real.Gamma (fellerNu α + 1)) *
    ((2 / (σ ^ 2 * (α - 1))) * (σ ^ 2 * (1 - α) ^ 2) ^ (-fellerNu α))
  have hν : 0 < fellerNu α := fellerNu_pos hα
  have hgam : 0 < Real.Gamma (fellerNu α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hA : 0 < σ ^ 2 * (1 - α) ^ 2 := mul_pos (sq_pos_of_pos hσ) (sq_pos_of_ne_zero (by linarith))
  have hL : 0 < L := by
    dsimp only [L]
    have h1 : 0 < 2 / (σ ^ 2 * (α - 1)) :=
      div_pos two_pos (mul_pos (sq_pos_of_pos hσ) (by linarith))
    have h2 : 0 < (σ ^ 2 * (1 - α) ^ 2) ^ (-fellerNu α) := Real.rpow_pos_of_pos hA _
    have h3 : 0 < (2 * t) ^ (-fellerNu α) := Real.rpow_pos_of_pos (by positivity) _
    have h4 : 0 < Real.exp (-fellerCoord σ α x / (2 * t)) := Real.exp_pos _
    positivity
  have hlim := tendsto_cevFundSol_mul_rpow_atTop_eta_of_one_lt hσ hα ht hx
  change Tendsto (fun η ↦ η ^ (2 * α) * cevFundSol σ α t x η) atTop (𝓝 L) at hlim
  obtain ⟨R₀, hR₀⟩ := Metric.tendsto_atTop.mp hlim (L / 2) (half_pos hL)
  set R : ℝ := max R₀ 1
  have hR : 0 < R := zero_lt_one.trans_le (le_max_right R₀ 1)
  have hbound : ∀ η > R, (L / 2) * η ^ (2 - 2 * α) ≤ η ^ 2 * cevFundSol σ α t x η ∧
      η ^ 2 * cevFundSol σ α t x η ≤ (3 * L / 2) * η ^ (2 - 2 * α) := by
    intro η hη
    have hη_pos : 0 < η := hR.trans hη
    have hdist := hR₀ η ((le_max_left R₀ 1).trans hη.le)
    rw [Real.dist_eq, abs_lt] at hdist
    have hpow_mul : η ^ 2 * cevFundSol σ α t x η =
        (η ^ (2 * α) * cevFundSol σ α t x η) * η ^ (2 - 2 * α) := by
      have hsq : η ^ 2 = η ^ (2 : ℝ) := (Real.rpow_natCast η 2).symm
      rw [hsq, mul_assoc, mul_comm (cevFundSol σ α t x η), ← mul_assoc,
        ← Real.rpow_add hη_pos, show 2 * α + (2 - 2 * α) = 2 by ring]
    rw [hpow_mul]
    have hp_nn : 0 ≤ η ^ (2 - 2 * α) := Real.rpow_nonneg hη_pos.le _
    exact ⟨mul_le_mul_of_nonneg_right (by linarith [hdist.1]) hp_nn,
      mul_le_mul_of_nonneg_right (by linarith [hdist.2]) hp_nn⟩
  have hmul_int := integrableOn_mul_cevFundSol_eta hσ hα.ne' ht hx
  have hmeas : AEStronglyMeasurable (fun η ↦ η ^ 2 * cevFundSol σ α t x η)
      (volume.restrict (Set.Ioi 0)) := by
    refine (measurable_id.aestronglyMeasurable.mul hmul_int.aestronglyMeasurable).congr
      (Eventually.of_forall fun η ↦ ?_)
    dsimp only [Pi.mul_apply, id_eq]; ring
  have hIoc_int : IntegrableOn (fun η ↦ η ^ 2 * cevFundSol σ α t x η) (Set.Ioc 0 R) := by
    refine (hmul_int.mono_set Set.Ioc_subset_Ioi_self).const_mul R |>.mono'
      (hmeas.mono_set Set.Ioc_subset_Ioi_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with η hη
    have hnn : 0 ≤ cevFundSol σ α t x η := (cevFundSol_pos hσ hα.ne' ht hx hη.1).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg η) hnn)]
    calc η ^ 2 * cevFundSol σ α t x η = η * (η * cevFundSol σ α t x η) := by ring
      _ ≤ R * (η * cevFundSol σ α t x η) :=
          mul_le_mul_of_nonneg_right hη.2 (mul_nonneg hη.1.le hnn)
  have htail : IntegrableOn (fun η ↦ η ^ (2 - 2 * α)) (Set.Ioi R) ↔ 3 / 2 < α := by
    rw [integrableOn_Ioi_rpow_iff hR]; constructor <;> intro h <;> linarith
  refine ⟨fun hint ↦ htail.mp ?_, fun hα32 ↦ ?_⟩
  · have hpow_meas : AEStronglyMeasurable (fun η : ℝ ↦ η ^ (2 - 2 * α))
        (volume.restrict (Set.Ioi R)) :=
      ((continuousOn_id.rpow_const fun η (hη : η ∈ Set.Ioi R) ↦
        Or.inl (hR.trans hη).ne').aestronglyMeasurable measurableSet_Ioi)
    have hpos_int : IntegrableOn (fun η ↦ (L / 2) * η ^ (2 - 2 * α)) (Set.Ioi R) :=
      (hint.mono_set (Set.Ioi_subset_Ioi hR.le)).mono' (hpow_meas.const_mul _) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with η (hη : R < η)
        have hη_pos : 0 < η := hR.trans hη
        rw [Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (half_pos hL).le (Real.rpow_nonneg hη_pos.le _))]
        exact (hbound η hη).1)
    exact IntegrableOn.congr_fun (hpos_int.const_mul (2 / L)) (fun η _ ↦ by
      field_simp [hL.ne']) measurableSet_Ioi
  · have hpow_int := (htail.mpr hα32).const_mul (3 * L / 2)
    have hIoiR : IntegrableOn (fun η ↦ η ^ 2 * cevFundSol σ α t x η) (Set.Ioi R) :=
      hpow_int.mono' (hmeas.mono_set (Set.Ioi_subset_Ioi hR.le)) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with η (hη : R < η)
        have hη_pos : 0 < η := hR.trans hη
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg η)
          (cevFundSol_pos hσ hα.ne' ht hx hη_pos).le)]
        exact (hbound η hη).2)
    rw [← Set.Ioc_union_Ioi_eq_Ioi hR.le]
    exact hIoc_int.union hIoiR

/-! ### 2. Section 7: Call-Option Non-Uniqueness Synthesis ($\alpha > 1$) -/

/-- One-parameter family of closed-half-line call-option CEV Cauchy solutions for $\alpha > 1$,
obtained by adding a financial bubble $c (x - \mathrm{cevIdSol}(\sigma, \alpha, t, x))$ to the
minimal convolution solution `cevConvolutionClosedCall σ α K`. -/
def cevCallFamily (σ α K c t x : ℝ) : ℝ :=
  cevConvolutionClosedCall σ α K t x + c * (x - cevIdSol σ α t x)

/-- Unfolding formula for `cevCallFamily`. -/
theorem cevCallFamily_def (σ α K c t x : ℝ) :
    cevCallFamily σ α K c t x =
      cevConvolutionClosedCall σ α K t x + c * (x - cevIdSol σ α t x) := by rfl

/-- Simp/grind unfolding formula for `cevCallFamily`. -/
@[simp, grind =]
theorem cevCallFamily_apply (σ α K c t x : ℝ) :
    cevCallFamily σ α K c t x =
      cevConvolutionClosedCall σ α K t x + c * (x - cevIdSol σ α t x) := by rfl

/-- At parameter $c = 0$, `cevCallFamily σ α K 0` equals `cevConvolutionClosedCall σ α K`. -/
theorem cevCallFamily_zero_param (σ α K t x : ℝ) :
    cevCallFamily σ α K 0 t x = cevConvolutionClosedCall σ α K t x := by simp

/-- Evaluation of `cevCallFamily` at $t \le 0$ recovers `callPayoff K x`. -/
theorem cevCallFamily_of_nonpos_time (σ α K c : ℝ) {t : ℝ} (ht : t ≤ 0) (x : ℝ) :
    cevCallFamily σ α K c t x = callPayoff K x := by
  simp [ht]

/-- Evaluation of `cevCallFamily` at the spatial boundary $x = 0$ vanishes for $K \ge 0$. -/
theorem cevCallFamily_zero_right {σ α K : ℝ} (hK : 0 ≤ K) (c t : ℝ) :
    cevCallFamily σ α K c t 0 = 0 := by
  by_cases ht : t ≤ 0
  · rw [cevCallFamily_of_nonpos_time _ _ _ _ ht, callPayoff_zero_right hK]
  · simp [ht]

/-- For $\sigma > 0$, $\alpha > 1$, $K \ge 0$, and every real parameter $c \in \mathbb{R}$,
`cevCallFamily σ α K c` is a closed-half-line classical CEV Cauchy solution with initial data
`callPayoff K` on $[0, T] \times [0, \infty)$. -/
theorem cevCallFamily_isCEVClosedCauchySol {σ α K : ℝ} (hσ : 0 < σ) (hα : 1 < α)
    (hK : 0 ≤ K) (c T : ℝ) :
    IsCEVClosedCauchySol σ α T (callPayoff K) (cevCallFamily σ α K c) := by
  obtain ⟨hCc, hCp, _⟩ :=
    isCEVClosedCauchySol_iff.mp (cevConvolutionClosedCall_isCEVClosedCauchySol hσ hα hK T)
  obtain ⟨hIc, hIp, _⟩ := isCEVClosedCauchySol_iff.mp (cevIdSol_isCEVClosedCauchySol hσ hα T)
  have hStat_pde : SolvesCEVPDEOn σ α (Set.Ioo 0 T) (fun _ x ↦ x) :=
    solvesCEVPDEOn_congr_pos (fun _ x _ ↦ by ring) (solvesCEVPDEOn_affine σ α (Set.Ioo 0 T) 0 1)
  refine isCEVClosedCauchySol_iff.mpr
    ⟨?_, ?_, fun x _ ↦ cevCallFamily_of_nonpos_time _ _ _ _ le_rfl x⟩
  · exact hCc.add (continuousOn_const.mul (continuousOn_snd.sub hIc))
  · exact hCp.add ((hStat_pde.sub hIp).const_mul c)

/-- Strict monotonicity of `cevCallFamily σ α K c t x` in the bubble parameter $c$ for $\alpha > 1$,
$t > 0$, and $x > 0$, exhibiting a continuum of distinct solutions. -/
theorem cevCallFamily_strictMono_param {σ α K c₁ c₂ t x : ℝ}
    (hα : 1 < α) (ht : 0 < t) (hx : 0 < x) (hc : c₁ < c₂) :
    cevCallFamily σ α K c₁ t x < cevCallFamily σ α K c₂ t x := by
  have hgap : 0 < x - cevIdSol σ α t x := sub_pos.mpr (cevIdSol_lt_self hα ht hx)
  rw [cevCallFamily_def, cevCallFamily_def]
  nlinarith

/-- Nonnegativity and uniform spatial boundedness of `cevConvolutionClosedCall` for fixed $t > 0$
across all $\alpha > 1$ (`main.tex` L386, L466). -/
theorem cevConvolutionClosedCall_bdd_of_pos_time {σ α K t x : ℝ}
    (hσ : 0 < σ) (hα : 1 < α) (hK : 0 ≤ K) (ht : 0 < t) (hx : 0 ≤ x) :
    0 ≤ cevConvolutionClosedCall σ α K t x ∧
      cevConvolutionClosedCall σ α K t x ≤
        (2 * fellerNu α ^ 2 / (σ ^ 2 * t)) ^ fellerNu α / Real.Gamma (fellerNu α + 1) := by
  have hν : 0 < fellerNu α := fellerNu_pos hα
  have hgam : 0 < Real.Gamma (fellerNu α + 1) := Real.Gamma_pos_of_pos (by linarith)
  rcases hx.eq_or_lt with rfl | hx_pos
  · have h0 : cevConvolutionClosedCall σ α K t 0 = 0 := by
      rw [cevConvolutionClosedCall_apply]; split_ifs <;> linarith
    rw [h0]
    exact ⟨le_rfl, by positivity⟩
  · have hpos : 0 ≤ cevConvolutionSol σ α (callPayoff K) t x := by
      rw [cevConvolutionSol_def]
      exact setIntegral_nonneg measurableSet_Ioi fun η hη ↦
        mul_nonneg (callPayoff_nonneg K η) (cevFundSol_pos hσ hα.ne' ht hx_pos hη).le
    have hmeas : AEStronglyMeasurable (callPayoff K) (volume.restrict (Set.Ioi 0)) :=
      (continuous_callPayoff K).continuousOn.aestronglyMeasurable measurableSet_Ioi
    have hbd : ∀ η > 0, |callPayoff K η| ≤ 0 + 1 * η := fun η hη ↦ by
      simpa only [zero_add, one_mul] using abs_callPayoff_le_self hK hη.le
    have hupper := cevConvolutionSol_bdd_of_one_lt hσ hα ht hx_pos hmeas hbd
    rw [zero_add, one_mul, abs_of_nonneg hpos] at hupper
    rw [cevConvolutionClosedCall_apply]
    simp only [not_le.mpr ht, not_le.mpr hx_pos, ↓reduceIte]
    exact ⟨hpos, hupper⟩

/-- For $\sigma > 0$, $\alpha > 1$, and $K \ge 0$, `cevConvolutionClosedCall σ α K` stays bounded
at $x = +\infty$ for every fixed $t > 0$ and therefore does not satisfy `\eqref{BC_opt}`
(`HasOptionBoundaryLimitsIoi`). -/
theorem not_hasOptionBoundaryLimitsIoi_cevConvolutionClosedCall {σ α K : ℝ}
    (hσ : 0 < σ) (hα : 1 < α) (hK : 0 ≤ K) :
    ¬ HasOptionBoundaryLimitsIoi (cevConvolutionClosedCall σ α K) := by
  intro hlim
  rw [hasOptionBoundaryLimitsIoi_iff] at hlim
  set M := (2 * fellerNu α ^ 2 / (σ ^ 2 * 1)) ^ fellerNu α / Real.Gamma (fellerNu α + 1)
  obtain ⟨x, hx1, hx2⟩ :=
    ((((hlim 1 one_pos).2).eventually_gt_atTop M).and (eventually_gt_atTop (0 : ℝ))).exists
  exact not_lt_of_ge (cevConvolutionClosedCall_bdd_of_pos_time hσ hα hK one_pos hx2.le).2 hx1

/-- For $\sigma > 0$, $\alpha > 1$, $K \ge 0$, and every strictly positive parameter $c > 0$,
`cevCallFamily σ α K c` satisfies the traditional option boundary conditions `\eqref{BC_opt}`
($U(t, 0^+) = 0$ and $U(t, +\infty) = +\infty$ for all $t > 0$). -/
theorem cevCallFamily_hasOptionBoundaryLimitsIoi {σ α K c : ℝ}
    (hσ : 0 < σ) (hα : 1 < α) (hK : 0 ≤ K) (hc : 0 < c) :
    HasOptionBoundaryLimitsIoi (cevCallFamily σ α K c) := by
  rw [hasOptionBoundaryLimitsIoi_iff]
  intro t ht
  have hCc := (isCEVClosedCauchySol_iff.mp
    (cevConvolutionClosedCall_isCEVClosedCauchySol hσ hα hK t)).1
  have hIdc := (isCEVClosedCauchySol_iff.mp (cevIdSol_isCEVClosedCauchySol hσ hα t)).1
  have hC0 : Tendsto (cevConvolutionClosedCall σ α K t) (𝓝[>] 0) (𝓝 0) := by
    have hcont := ((hCc.comp (continuousOn_const.prodMk continuousOn_id)
      fun y hy ↦ ⟨⟨ht.le, le_rfl⟩, hy⟩) 0 le_rfl).mono_left
      (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
    dsimp only [Function.comp_def, Function.uncurry, id_eq] at hcont
    rw [cevConvolutionClosedCall_apply] at hcont
    simp only [not_le.mpr ht, le_rfl, ↓reduceIte] at hcont
    exact hcont
  have hId0 : Tendsto (cevIdSol σ α t) (𝓝[>] 0) (𝓝 0) := by
    have hcont := ((hIdc.comp (continuousOn_const.prodMk continuousOn_id)
      fun y hy ↦ ⟨⟨ht.le, le_rfl⟩, hy⟩) 0 le_rfl).mono_left
      (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
    dsimp only [Function.comp_def, Function.uncurry, id_eq] at hcont
    rw [cevIdSol_zero_right] at hcont
    exact hcont
  have hzero : Tendsto (cevCallFamily σ α K c t) (𝓝[>] 0) (𝓝 0) := by
    have hid0 : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds continuousAt_id
    have hsum := hC0.add ((hid0.sub hId0).const_mul c)
    rw [sub_zero, mul_zero, add_zero] at hsum
    exact hsum.congr fun x ↦ (cevCallFamily_def σ α K c t x).symm
  set M := (2 * fellerNu α ^ 2 / (σ ^ 2 * t)) ^ fellerNu α / Real.Gamma (fellerNu α + 1)
  have hid_meas : AEStronglyMeasurable (id : ℝ → ℝ) (volume.restrict (Set.Ioi 0)) :=
    measurable_id.aestronglyMeasurable
  have hid_bd : ∀ η : ℝ, 0 < η → |id η| ≤ 0 + 1 * η := fun η hη ↦ by
    rw [id_eq, abs_of_pos hη, zero_add, one_mul]
  have hinf : Tendsto (cevCallFamily σ α K c t) atTop atTop := by
    refine tendsto_atTop_mono' atTop ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
      ((Filter.tendsto_atTop_add_const_right atTop (-M) tendsto_id).const_mul_atTop hc)
    have hC_nn := (cevConvolutionClosedCall_bdd_of_pos_time hσ hα hK ht hx.le).1
    have hId_bd : cevIdSol σ α t x ≤ M := by
      have hb := cevConvolutionSol_bdd_of_one_lt hσ hα ht hx hid_meas hid_bd
      rw [zero_add, one_mul, ← cevIdSol_eq_cevConvolutionSol hσ hα ht hx] at hb
      exact (le_abs_self _).trans hb
    dsimp only [Function.comp_def, cevCallFamily, id_eq]
    nlinarith
  exact ⟨hzero, hinf⟩

/-- **Section 7 Call-Option Non-Uniqueness Synthesis (`main.tex` L456--468)**: for all
$\sigma > 0$, $\alpha > 1$ (covering both $1 < \alpha \le 3/2$ and $\alpha > 3/2$), $K \ge 0$, and
$T > 0$, there exist strictly ordered closed-half-line call-option CEV Cauchy solutions $U_0, U_1,
U_2$ where $U_1$ and $U_2$ both satisfy the traditional option boundary conditions `\eqref{BC_opt}`,
and $(U_1(t, x) - U_0(t, x)) / x \to 1$ as $x \to +\infty$ (falling outside the sublinear
uniqueness class `\eqref{sublin}`). -/
theorem cev_call_nonuniqueness_of_one_lt {σ α K T : ℝ}
    (hσ : 0 < σ) (hα : 1 < α) (hK : 0 ≤ K) (_hT : 0 < T) :
    let U₀ := cevConvolutionClosedCall σ α K
    let U₁ := cevCallFamily σ α K 1
    let U₂ := cevCallFamily σ α K 2
    IsCEVClosedCauchySol σ α T (callPayoff K) U₀ ∧
      IsCEVClosedCauchySol σ α T (callPayoff K) U₁ ∧
      IsCEVClosedCauchySol σ α T (callPayoff K) U₂ ∧
      HasOptionBoundaryLimitsIoi U₁ ∧
      HasOptionBoundaryLimitsIoi U₂ ∧
      (∀ t > 0, ∀ x > 0, U₀ t x < U₁ t x ∧ U₁ t x < U₂ t x) ∧
      (∀ t > 0, Tendsto (fun x ↦ (U₁ t x - U₀ t x) / x) atTop (𝓝 1)) := by
  intro U₀ U₁ U₂
  refine ⟨cevConvolutionClosedCall_isCEVClosedCauchySol hσ hα hK T,
    cevCallFamily_isCEVClosedCauchySol hσ hα hK 1 T,
    cevCallFamily_isCEVClosedCauchySol hσ hα hK 2 T,
    cevCallFamily_hasOptionBoundaryLimitsIoi hσ hα hK one_pos,
    cevCallFamily_hasOptionBoundaryLimitsIoi hσ hα hK two_pos,
    fun t ht x hx ↦ ⟨?_, ?_⟩, fun t ht ↦ ?_⟩
  · simpa only [U₀, cevCallFamily_zero_param] using
      cevCallFamily_strictMono_param (σ := σ) (K := K) hα ht hx zero_lt_one
  · exact cevCallFamily_strictMono_param (σ := σ) (K := K) hα ht hx one_lt_two
  · have hid_bd : ∀ η > 0, |(id η : ℝ)| ≤ 0 + 1 * η := fun η hη ↦ by
      rw [id_eq, abs_of_pos hη, zero_add, one_mul]
    have h0 := (tendsto_cevConvolutionSol_div_rpow_atTop_of_one_lt hσ hα one_pos ht
      continuous_id.continuousOn hid_bd).congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ by
        rw [Real.rpow_one, ← cevIdSol_eq_cevConvolutionSol hσ hα ht hx])
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    rw [sub_zero] at h1
    refine h1.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
    dsimp only [U₁, U₀, cevCallFamily]
    rw [add_sub_cancel_left, one_mul, sub_div, div_self hx.ne']

/-- **Financial bubble and put-call parity identity (`main.tex` L463--466)**: for $\sigma > 0$,
$\alpha > 1$, $t \ge 0$, and $x > 0$, the call solution `cevCallFamily σ α K 1` satisfies
put-call parity $C(t, x) = (x - K) + P_{\mathrm{conv}}(t, x)$ against the bounded put convolution
solution `cevConvolutionCauchy σ α (putPayoff K)`. -/
theorem cevCallFamily_one_eq_putCallParity {σ α K t x : ℝ}
    (hσ : 0 < σ) (hα : 1 < α) (ht : 0 ≤ t) (hx : 0 < x) :
    cevCallFamily σ α K 1 t x = (x - K) + cevConvolutionCauchy σ α (putPayoff K) t x := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · rw [cevCallFamily_of_nonpos_time σ α K 1 le_rfl x, cevConvolutionCauchy_of_nonpos _ _ _ le_rfl]
    exact callPayoff_eq_sub_add_putPayoff K x
  · have h1 := integrableOn_cevFundSol_eta hσ hα.ne' ht_pos hx
    have h2 := integrableOn_mul_cevFundSol_eta hσ hα.ne' ht_pos hx
    have hput_int : IntegrableOn (fun η ↦ putPayoff K η * cevFundSol σ α t x η) (Set.Ioi 0) :=
      integrableOn_mul_cevFundSol_of_linearGrowth hσ hα.ne' ht_pos hx
        ((continuous_putPayoff K).continuousOn.aestronglyMeasurable measurableSet_Ioi)
        (A := max 0 K) (B := 0) fun η hη ↦ by
          rw [abs_of_nonneg (putPayoff_nonneg K η), zero_mul, add_zero]
          exact putPayoff_le_const hη.le
    have hcall_eq : cevConvolutionSol σ α (callPayoff K) t x =
        cevIdSol σ α t x - K + cevConvolutionSol σ α (putPayoff K) t x := by
      rw [cevConvolutionSol_def]
      have hfn : ∀ η : ℝ, callPayoff K η * cevFundSol σ α t x η =
          (η * cevFundSol σ α t x η - K * cevFundSol σ α t x η) +
            putPayoff K η * cevFundSol σ α t x η := fun η ↦ by
        rw [callPayoff_eq_sub_add_putPayoff K η]; ring
      simp_rw [hfn]
      have hid_int : (∫ η in Set.Ioi 0, η * cevFundSol σ α t x η) = cevIdSol σ α t x := by
        rw [cevIdSol_eq_cevConvolutionSol hσ hα ht_pos hx, cevConvolutionSol_def]
        rfl
      rw [integral_add (f := fun η ↦ η * cevFundSol σ α t x η - K * cevFundSol σ α t x η)
          (g := fun η ↦ putPayoff K η * cevFundSol σ α t x η) (h2.sub (h1.const_mul K)) hput_int,
        integral_sub (f := fun η ↦ η * cevFundSol σ α t x η)
          (g := fun η ↦ K * cevFundSol σ α t x η) h2 (h1.const_mul K),
        integral_const_mul, integral_cevFundSol_Ioi_eta_of_one_lt hσ hα ht_pos hx, mul_one,
        hid_int, cevConvolutionSol_def]
    rw [cevCallFamily_def, cevConvolutionClosedCall_apply, cevConvolutionCauchy_of_pos _ _ _ ht_pos,
      hcall_eq]
    simp only [not_le.mpr ht_pos, not_le.mpr hx, ↓reduceIte]
    ring

/-- **Put-call parity uniqueness (Heston--Loewenstein--Willard, `main.tex` L464)**: for
$\sigma > 0$ and $\alpha \ge 1$, any two call-option CEV Cauchy solutions coupled via put-call
parity $C_i(t, x) = (x - K) + P_i(t, x)$ to uniformly bounded put-option CEV Cauchy solutions
$P_i$ coincide everywhere on $[0, T] \times (0, \infty)$. -/
theorem cev_call_eq_of_putCallParity_of_one_le {σ α T K M₁ M₂ : ℝ}
    {C₁ C₂ P₁ P₂ : ℝ → ℝ → ℝ} (hσ : 0 < σ) (hα : 1 ≤ α)
    (hP₁ : IsCEVCauchySol σ α T (putPayoff K) P₁)
    (hP₂ : IsCEVCauchySol σ α T (putPayoff K) P₂)
    (hP₁_bd : ∀ t ∈ Set.Icc 0 T, ∀ x > 0, |P₁ t x| ≤ M₁)
    (hP₂_bd : ∀ t ∈ Set.Icc 0 T, ∀ x > 0, |P₂ t x| ≤ M₂)
    (hpar₁ : ∀ t ∈ Set.Icc 0 T, ∀ x > 0, C₁ t x = (x - K) + P₁ t x)
    (hpar₂ : ∀ t ∈ Set.Icc 0 T, ∀ x > 0, C₂ t x = (x - K) + P₂ t x) :
    ∀ t ∈ Set.Icc 0 T, ∀ x > 0, P₁ t x = P₂ t x ∧ C₁ t x = C₂ t x := by
  have hPeq := cev_eq_of_bounded_of_one_le hσ hα hP₁ hP₂ fun t ht x hx ↦
    (abs_sub _ _).trans (add_le_add (hP₁_bd t ht x hx) (hP₂_bd t ht x hx))
  intro t ht x hx
  refine ⟨hPeq t ht x hx, ?_⟩
  rw [hpar₁ t ht x hx, hpar₂ t ht x hx, hPeq t ht x hx]

/-- **Uniqueness of the bounded put convolution solution**: for $\sigma > 0$ and $\alpha > 1$, any
uniformly bounded classical CEV Cauchy solution with initial data `putPayoff K` coincides with
`cevConvolutionCauchy σ α (putPayoff K)` on $[0, T] \times (0, \infty)$. -/
theorem cev_put_eq_cevConvolutionCauchy_of_bounded {σ α T K M : ℝ} {P : ℝ → ℝ → ℝ}
    (hσ : 0 < σ) (hα : 1 < α) (hP : IsCEVCauchySol σ α T (putPayoff K) P)
    (hP_bd : ∀ t ∈ Set.Icc 0 T, ∀ x > 0, |P t x| ≤ M) :
    ∀ t ∈ Set.Icc 0 T, ∀ x > 0, P t x = cevConvolutionCauchy σ α (putPayoff K) t x := by
  have hΦ_cont : ContinuousOn (putPayoff K) (Set.Ioi 0) := (continuous_putPayoff K).continuousOn
  have hΦ_bd : ∀ η > 0, |putPayoff K η| ≤ max 0 K + 0 * η := fun η hη ↦ by
    rw [abs_of_nonneg (putPayoff_nonneg K η), zero_mul, add_zero]; exact putPayoff_le_const hη.le
  have hC := cevConvolutionCauchy_isCEVCauchySol hσ hα.ne' T hΦ_cont hΦ_bd
  refine cev_eq_of_bounded_of_one_le (M := M + max 0 K) hσ hα.le hP hC fun t ht x hx ↦ ?_
  have hC_bd : |cevConvolutionCauchy σ α (putPayoff K) t x| ≤ max 0 K := by
    rcases (Set.mem_Icc.mp ht).1.eq_or_lt with rfl | ht_pos
    · rw [cevConvolutionCauchy_of_nonpos _ _ _ le_rfl, abs_of_nonneg (putPayoff_nonneg K x)]
      exact putPayoff_le_const hx.le
    · rw [cevConvolutionCauchy_of_pos _ _ _ ht_pos]
      simpa only [zero_mul, add_zero] using abs_cevConvolutionSol_le_of_linearGrowth hσ hα.ne'
        ht_pos hx (hΦ_cont.aestronglyMeasurable measurableSet_Ioi) hΦ_bd
  exact (abs_sub _ _).trans (add_le_add (hP_bd t ht x hx) hC_bd)

/-- **Selection by `\eqref{SolE}` (`main.tex` L465--467)**: for $\sigma > 0$, $\alpha > 1$, and
$K \ge 0$, any closed-half-line call-option CEV Cauchy solution whose difference from
`cevConvolutionClosedCall σ α K` has uniformly sublinear growth (in particular, is uniformly
bounded on $[0, T] \times (0, \infty)$) coincides everywhere on $[0, T] \times [0, \infty)$ with
`cevConvolutionClosedCall σ α K`. -/
theorem cev_eq_cevConvolutionClosedCall_of_sublinear_diff {σ α T K : ℝ} {U : ℝ → ℝ → ℝ}
    (hσ : 0 < σ) (hα : 1 < α) (hK : 0 ≤ K)
    (hU : IsCEVClosedCauchySol σ α T (callPayoff K) U)
    (hsub : ∃ f : ℝ → ℝ, (∀ t ∈ Set.Icc 0 T, ∀ x > 0,
      |U t x - cevConvolutionClosedCall σ α K t x| ≤ f x) ∧
      Tendsto (fun x ↦ f x / x) atTop (𝓝 0)) :
    ∀ t ∈ Set.Icc 0 T, ∀ x ≥ 0, U t x = cevConvolutionClosedCall σ α K t x := by
  obtain ⟨f, hf_bd, hf_lim⟩ := hsub
  have hC := cevConvolutionClosedCall_isCEVClosedCauchySol hσ hα hK T
  have hdiff : IsCEVClosedCauchySol σ α T (fun _ ↦ 0)
      (fun t x ↦ U t x - cevConvolutionClosedCall σ α K t x) := by
    obtain ⟨hUc, hUp, hUi⟩ := isCEVClosedCauchySol_iff.mp hU
    obtain ⟨hCc, hCp, hCi⟩ := isCEVClosedCauchySol_iff.mp hC
    exact isCEVClosedCauchySol_iff.mpr
      ⟨hUc.sub hCc, hUp.sub hCp, fun x hx ↦ by rw [hUi x hx, hCi x hx, sub_self]⟩
  have hZ : IsCEVClosedCauchySol σ α T (fun _ ↦ 0) (fun _ _ ↦ 0) :=
    isCEVClosedCauchySol_iff.mpr
      ⟨continuousOn_const, solvesCEVPDEOn_congr_pos (fun _ _ _ ↦ by ring)
        (solvesCEVPDEOn_affine σ α (Set.Ioo 0 T) 0 0), fun _ _ ↦ rfl⟩
  have hzero := cev_eq_of_sublinear_closed_of_one_le hσ hα.le hdiff hZ
    ⟨f, fun t ht x hx ↦ by simpa only [sub_zero] using hf_bd t ht x hx, hf_lim⟩
    ⟨fun _ ↦ 0, fun _ _ _ _ ↦ by simp, by simp⟩
  intro t ht x hx
  exact sub_eq_zero.mp (by simpa only [sub_zero] using hzero t ht x hx)

end Papers.arxiv_2501_18721

end
