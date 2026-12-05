module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander I. Bufetov, Ilya I. Zavolokin,
   "On the Picard-Lindelöf Argument and the Banach-Caccioppoli Contraction Mapping Principle",
   arXiv:2512.24283, https://arxiv.org/abs/2512.24283. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24283.ComplexPicardBase
public import Papers.arxiv_2512_24283.RealVolterraJet

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Complex Jet-Vanishing Subspaces and Completeness

Formalization of Sections 4.2–4.3 of A. I. Bufetov and I. I. Zavolokin,
*On the Picard-Lindelöf Argument and the Banach-Caccioppoli Contraction Mapping Principle*
(`arXiv:2512.24283`, `Picard-301225.tex`, lines 380–448), over any
complex Banach space `E`:

1. **Jet-vanishing subspaces `H_j` and weighted metrics `d_j`** (Section 4.2,
   `\label{sup-j complex}`, `\label{sup-j complex-1}`): `OffCenterComplex`,
   `complexJetBound` (`C_j(F, z)`), `complexJetSubspace` (`H_j`), `complexJetDist` (`d_j`),
   Volterra ray comparison `norm_sub_le_volterra_of_mem_complexJetSubspace`,
   `bddAbove_complexJetDist`, `complexJetDist_le_jetBound`, `complexJetSubspace_antitone`,
   `complexJetDist_zero_eq_dist`, and `complexJetDist_le_mul_succ`.
2. **Completeness of `(H_j, d_j)`** (Section 4.3): `complexJetMetricSpace` and
   `completeSpace_complexJetSubspace`.
3. **Section 4.2 counterexample**: `complexJetDist_erratum_counterexample`.

## Main declarations

- `Papers.«arxiv-2512.24283».OffCenterComplex`,
  `Papers.«arxiv-2512.24283».nonempty_offCenterComplex`
- `Papers.«arxiv-2512.24283».complexJetBound`, `Papers.«arxiv-2512.24283».complexJetSubspace`,
  `Papers.«arxiv-2512.24283».complexJetDist`
- `Papers.«arxiv-2512.24283».complexJetDist_nonneg`,
  `Papers.«arxiv-2512.24283».bddAbove_complexJetBound_iff`,
  `Papers.«arxiv-2512.24283».complexJetBound_nonneg`
- `Papers.«arxiv-2512.24283».norm_complexPicardOp_sub_le_complexJetBound`,
  `Papers.«arxiv-2512.24283».complexJetSubspace_antitone`
- `Papers.«arxiv-2512.24283».norm_sub_le_volterra_of_mem_complexJetSubspace`,
  `Papers.«arxiv-2512.24283».bddAbove_complexJetDist`,
  `Papers.«arxiv-2512.24283».complexJetDist_le_jetBound`,
  `Papers.«arxiv-2512.24283».norm_sub_le_complexJetDist`
- `Papers.«arxiv-2512.24283».complexJetDist_zero_eq_dist`,
  `Papers.«arxiv-2512.24283».complexJetDist_le_mul_succ`
- `Papers.«arxiv-2512.24283».complexJetMetricSpace`,
  `Papers.«arxiv-2512.24283».completeSpace_complexJetSubspace`
- `Papers.«arxiv-2512.24283».complexJetDist_erratum_counterexample`

## Formalization notes

- In `Picard-301225.tex` (`arXiv:2512.24283v1`), Section 4.2 (lines 408–414), the complex Volterra
  resolvent expansion contains the same extra factor `L^j` before `(e^{L \alpha} - 1)` as in
  Section 3.2; the true factor is `e^{L \alpha}` (`complexJetDist_le_jetBound`,
  `complexJetDist_erratum_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2512_24283

open Filter Topology

section ComplexJetDefinitions

/-- Off-center complex disc domain `Metric.closedBall t₀ α \ {t₀}`. -/
abbrev OffCenterComplex (t₀ : ℂ) (α : ℝ) : Type :=
  {t : Metric.closedBall t₀ α // t.1 ≠ t₀}

/-- Nonemptiness of `OffCenterComplex t₀ α` when `0 < α`. -/
theorem nonempty_offCenterComplex {t₀ : ℂ} {α : ℝ} (hα : 0 < α) :
    Nonempty (OffCenterComplex t₀ α) :=
  ⟨⟨⟨t₀ + (α : ℂ), by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hα]⟩,
    by simp [hα.ne']⟩⟩

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {F : ℂ → E → E} {t₀ : ℂ} {z₀ : E} {a b L M : ℝ}

/-- The `j`-th complex jet-vanishing discrepancy
`C_j(F, z) = sup_{t ≠ t₀} ‖P z t - z t‖ / ‖t - t₀‖^j` (Section 4.2, line 382). -/
noncomputable def complexJetBound (hF : ComplexPicardHyp F t₀ z₀ a b L M) (j : ℕ)
    (z : ComplexPicardBase t₀ z₀ a b M) : ℝ :=
  ⨆ t : OffCenterComplex t₀ (picardRadius a b M),
    ‖complexPicardOp hF z t.1 - z t.1‖ / ‖t.1.1 - t₀‖ ^ j

/-- The `j`-th complex jet-vanishing subspace `H_j ⊆ H_0`: `H_0 = Set.univ` and `H_{j+1}`
consists of curves `z` for which `t ↦ ‖P z t - z t‖ / ‖t - t₀‖^(j+1)` is bounded on
`Metric.closedBall t₀ α \ {t₀}` (Section 4.2, `\label{sup-j complex}`, line 380). -/
def complexJetSubspace (hF : ComplexPicardHyp F t₀ z₀ a b L M) :
    ℕ → Set (ComplexPicardBase t₀ z₀ a b M)
  | 0 => Set.univ
  | j + 1 =>
    {z | BddAbove (Set.range fun t : OffCenterComplex t₀ (picardRadius a b M) ↦
      ‖complexPicardOp hF z t.1 - z t.1‖ / ‖t.1.1 - t₀‖ ^ (j + 1))}

end

/-- Weighted complex jet metric `d_j(z, w) = sup_{t ≠ t₀} ‖z t - w t‖ / ‖t - t₀‖^j`
(Section 4.2, `\label{sup-j complex-1}`, line 383). -/
noncomputable def complexJetDist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (t₀ : ℂ) (z₀ : E) (a b M : ℝ) (j : ℕ)
    (z w : ComplexPicardBase t₀ z₀ a b M) : ℝ :=
  ⨆ t : OffCenterComplex t₀ (picardRadius a b M),
    ‖z t.1 - w t.1‖ / ‖t.1.1 - t₀‖ ^ j

/-- Nonnegativity of `complexJetDist`. -/
theorem complexJetDist_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {t₀ : ℂ} {z₀ : E} {a b M : ℝ}
    (hα : 0 < picardRadius a b M) (j : ℕ) (z w : ComplexPicardBase t₀ z₀ a b M) :
    0 ≤ complexJetDist t₀ z₀ a b M j z w := by
  have : Nonempty (OffCenterComplex t₀ (picardRadius a b M)) := nonempty_offCenterComplex hα
  exact Real.iSup_nonneg fun t ↦ div_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) j)

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {F : ℂ → E → E} {t₀ : ℂ} {z₀ : E} {a b L M : ℝ}

/-- Characterization of `z ∈ complexJetSubspace hF j` via boundedness of jet quotients. -/
theorem bddAbove_complexJetBound_iff (hF : ComplexPicardHyp F t₀ z₀ a b L M) (j : ℕ)
    (z : ComplexPicardBase t₀ z₀ a b M) :
    BddAbove (Set.range fun t : OffCenterComplex t₀ (picardRadius a b M) ↦
      ‖complexPicardOp hF z t.1 - z t.1‖ / ‖t.1.1 - t₀‖ ^ j) ↔
      z ∈ complexJetSubspace hF j := by
  cases j with
  | zero =>
    simp only [pow_zero, div_one, complexJetSubspace, Set.mem_univ, iff_true]
    exact ⟨dist (complexPicardOp hF z) z,
      by rintro _ ⟨t, rfl⟩; exact (complexPicardOp hF z).norm_sub_le_dist z t.1⟩
  | succ j => rfl

/-- Nonnegativity of `complexJetBound hF j z`. -/
theorem complexJetBound_nonneg (hF : ComplexPicardHyp F t₀ z₀ a b L M) (j : ℕ)
    (z : ComplexPicardBase t₀ z₀ a b M) :
    0 ≤ complexJetBound hF j z := by
  have : Nonempty (OffCenterComplex t₀ (picardRadius a b M)) :=
    nonempty_offCenterComplex hF.picardRadius_pos
  exact Real.iSup_nonneg fun t ↦ div_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) j)

/-- Pointwise bound `‖P z t - z t‖ ≤ C_j(F, z) * ‖t - t₀‖^j` for `z ∈ H_j`. -/
theorem norm_complexPicardOp_sub_le_complexJetBound (hF : ComplexPicardHyp F t₀ z₀ a b L M) {j : ℕ}
    {z : ComplexPicardBase t₀ z₀ a b M} (hz : z ∈ complexJetSubspace hF j)
    (t : Metric.closedBall t₀ (picardRadius a b M)) :
    ‖complexPicardOp hF z t - z t‖ ≤ complexJetBound hF j z * ‖t.1 - t₀‖ ^ j := by
  by_cases ht : t.1 = t₀
  · rw [(complexPicardOp hF z).at_t₀ t ht, z.at_t₀ t ht, sub_self, norm_zero]
    exact mul_nonneg (complexJetBound_nonneg hF j z) (pow_nonneg (norm_nonneg _) j)
  · have hpos : 0 < ‖t.1 - t₀‖ ^ j := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ht)) j
    exact (div_le_iff₀ hpos).mp
      (le_ciSup ((bddAbove_complexJetBound_iff hF j z).mpr hz) ⟨t, ht⟩)

/-- The complex jet-vanishing subspaces `complexJetSubspace hF` form an antitone filtration
`H_{j+1} ⊆ H_j`. -/
theorem complexJetSubspace_antitone (hF : ComplexPicardHyp F t₀ z₀ a b L M) :
    Antitone (complexJetSubspace hF) := by
  refine antitone_nat_of_succ_le fun j z hz ↦ ?_
  cases j with
  | zero => exact Set.mem_univ z
  | succ j =>
    refine ⟨complexJetBound hF (j + 2) z * picardRadius a b M, ?_⟩
    rintro _ ⟨t, rfl⟩
    have hpos : 0 < ‖t.1.1 - t₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr t.2)
    have h2 : ‖complexPicardOp hF z t.1 - z t.1‖ / ‖t.1.1 - t₀‖ ^ (j + 1) ≤
        complexJetBound hF (j + 2) z * ‖t.1.1 - t₀‖ := by
      rw [div_le_iff₀ (pow_pos hpos (j + 1))]
      exact (norm_complexPicardOp_sub_le_complexJetBound hF hz t.1).trans_eq
        (by rw [pow_succ]; ring)
    exact h2.trans
      (mul_le_mul_of_nonneg_left (norm_sub_t₀_le_radius t.1) (complexJetBound_nonneg hF (j + 2) z))

/-- Pointwise Volterra resolvent bound along radial segments on `‖z t - w t‖` for `z, w ∈ H_j`
(Section 4.2, lines 399–412). -/
theorem norm_sub_le_volterra_of_mem_complexJetSubspace (hF : ComplexPicardHyp F t₀ z₀ a b L M)
    {j : ℕ} {z w : ComplexPicardBase t₀ z₀ a b M}
    (hz : z ∈ complexJetSubspace hF j) (hw : w ∈ complexJetSubspace hF j)
    (t : Metric.closedBall t₀ (picardRadius a b M)) :
    ‖z t - w t‖ ≤
      (complexJetBound hF j z + complexJetBound hF j w) * Real.exp (L * picardRadius a b M) *
        ‖t.1 - t₀‖ ^ j := by
  let hα := hF.picardRadius_pos
  let proj := complexBallProj t₀ (picardRadius a b M) hα
  let C : ℝ := complexJetBound hF j z + complexJetBound hF j w
  have hC : 0 ≤ C := add_nonneg (complexJetBound_nonneg hF j z) (complexJetBound_nonneg hF j w)
  by_cases ht : t.1 = t₀
  · rw [z.at_t₀ t ht, w.at_t₀ t ht, sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg hC (Real.exp_pos _).le) (pow_nonneg (norm_nonneg _) j)
  · set r : ℝ := ‖t.1 - t₀‖
    have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr ht)
    have hr_le_α : r ≤ picardRadius a b M := norm_sub_t₀_le_radius t
    let v : ℂ := ((1 / r : ℝ) : ℂ) • (t.1 - t₀)
    have hv_norm : ‖v‖ = 1 := by
      dsimp [v]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hr),
        one_div_mul_cancel hr.ne']
    let u : C(Set.Icc (0 : ℝ) r, ℝ) :=
      ⟨fun τ ↦ ‖z (proj (t₀ + (τ.1 : ℂ) • v)) - w (proj (t₀ + (τ.1 : ℂ) • v))‖,
        continuous_norm.comp
          ((z.toFun.continuous.comp ((continuous_complexBallProj t₀ (picardRadius a b M) hα).comp
            (continuous_const.add
              ((Complex.continuous_ofReal.comp continuous_subtype_val).smul continuous_const)))).sub
           (w.toFun.continuous.comp ((continuous_complexBallProj t₀ (picardRadius a b M) hα).comp
            (continuous_const.add
              ((Complex.continuous_ofReal.comp continuous_subtype_val).smul continuous_const)))))⟩
    have hu0 : 0 ≤ u ⟨0, Set.left_mem_Icc.mpr hr.le⟩ :=
      norm_nonneg (z (proj (t₀ + ((0 : ℝ) : ℂ) • v)) - w (proj (t₀ + ((0 : ℝ) : ℂ) • v)))
    have hray_coe : ∀ τ : Set.Icc (0 : ℝ) r,
        (proj (t₀ + (τ.1 : ℂ) • v)).1 = t₀ + (τ.1 : ℂ) • v := by
      intro τ
      refine complexBallProj_coe_of_mem_closedBall hα ?_
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg τ.2.1, hv_norm, mul_one]
      exact τ.2.2.trans hr_le_α
    have hu_ineq : ∀ τ : Set.Icc (0 : ℝ) r,
        u τ - L * ∫ s in (0 : ℝ)..τ.1, u (Set.projIcc 0 r hr.le s) ≤ C * τ.1 ^ j := by
      intro τ
      let pτ : Metric.closedBall t₀ (picardRadius a b M) := proj (t₀ + (τ.1 : ℂ) • v)
      have hpτ_norm : ‖pτ.1 - t₀‖ = τ.1 := by
        rw [hray_coe τ, add_sub_cancel_left, norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg τ.2.1, hv_norm, mul_one]
      have htri : ‖z pτ - w pτ‖ ≤
          ‖z pτ - complexPicardOp hF z pτ‖ + ‖complexPicardOp hF w pτ - w pτ‖ +
            ‖complexPicardOp hF z pτ - complexPicardOp hF w pτ‖ := by
        have h1 : z pτ - w pτ =
            (z pτ - complexPicardOp hF z pτ) + (complexPicardOp hF w pτ - w pτ) +
              (complexPicardOp hF z pτ - complexPicardOp hF w pτ) := by abel
        rw [h1]
        exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      have hjet_z : ‖z pτ - complexPicardOp hF z pτ‖ ≤ complexJetBound hF j z * τ.1 ^ j := by
        rw [norm_sub_rev, ← hpτ_norm]
        exact norm_complexPicardOp_sub_le_complexJetBound hF hz pτ
      have hjet_w : ‖complexPicardOp hF w pτ - w pτ‖ ≤ complexJetBound hF j w * τ.1 ^ j := by
        rw [← hpτ_norm]
        exact norm_complexPicardOp_sub_le_complexJetBound hF hw pτ
      have hp_le : ‖complexPicardOp hF z pτ - complexPicardOp hF w pτ‖ ≤
          L * ∫ s in (0 : ℝ)..τ.1, u (Set.projIcc 0 r hr.le s) := by
        rcases eq_or_lt_of_le τ.2.1 with hτ0 | hτ_pos
        · have hpτ_eq : pτ.1 = t₀ := by
            rw [hray_coe τ, ← hτ0]; simp
          rw [(complexPicardOp hF z).at_t₀ pτ hpτ_eq, (complexPicardOp hF w).at_t₀ pτ hpτ_eq,
            ← hτ0, intervalIntegral.integral_same, sub_self, norm_zero, mul_zero]
        · have hseg_cont : Continuous (fun s : ℝ ↦ t₀ + (s : ℂ) • (pτ.1 - t₀)) :=
            continuous_const.add
              ((Complex.continuous_ofReal.comp continuous_id).smul continuous_const)
          have hz_int : IntervalIntegrable
              (fun s : ℝ ↦ complexPicardIntegrand hF z (t₀ + (s : ℂ) • (pτ.1 - t₀)))
              MeasureTheory.volume 0 1 :=
            ((continuous_complexPicardComposed hF z).comp hseg_cont).intervalIntegrable 0 1
          have hw_int : IntervalIntegrable
              (fun s : ℝ ↦ complexPicardIntegrand hF w (t₀ + (s : ℂ) • (pτ.1 - t₀)))
              MeasureTheory.volume 0 1 :=
            ((continuous_complexPicardComposed hF w).comp hseg_cont).intervalIntegrable 0 1
          rw [complexPicardOp_apply_proj, complexPicardOp_apply_proj, add_sub_add_left_eq_sub,
            ← smul_sub, ← intervalIntegral.integral_sub hz_int hw_int, norm_smul, hpτ_norm]
          have hu_cont : Continuous (fun s : ℝ ↦ L * u (Set.projIcc 0 r hr.le (s * τ.1))) :=
            continuous_const.mul (u.continuous.comp
              ((continuous_projIcc (h := hr.le)).comp (continuous_id.mul continuous_const)))
          have hnorm_int : ‖∫ s in (0 : ℝ)..1,
              (complexPicardIntegrand hF z (t₀ + (s : ℂ) • (pτ.1 - t₀)) -
               complexPicardIntegrand hF w (t₀ + (s : ℂ) • (pτ.1 - t₀)))‖ ≤
              ∫ s in (0 : ℝ)..1, L * u (Set.projIcc 0 r hr.le (s * τ.1)) := by
            refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
              (Filter.Eventually.of_forall fun s hs ↦ ?_) (hu_cont.intervalIntegrable 0 1)
            have hbz := complexProj_mem_box hF z (t₀ + (s : ℂ) • (pτ.1 - t₀))
            have hbw := complexProj_mem_box hF w (t₀ + (s : ℂ) • (pτ.1 - t₀))
            have harg : t₀ + (s : ℂ) • (pτ.1 - t₀) = t₀ + ((s * τ.1 : ℝ) : ℂ) • v := by
              rw [hray_coe τ, add_sub_cancel_left, Complex.ofReal_mul, mul_smul]
            have hs_mem : s * τ.1 ∈ Set.Icc (0 : ℝ) r :=
              ⟨mul_nonneg hs.1.le τ.2.1,
                (mul_le_mul_of_nonneg_right hs.2 τ.2.1).trans ((one_mul _).trans_le τ.2.2)⟩
            have hproj_s : Set.projIcc 0 r hr.le (s * τ.1) = ⟨s * τ.1, hs_mem⟩ :=
              Set.projIcc_of_mem hr.le hs_mem
            have hu_eq : u (Set.projIcc 0 r hr.le (s * τ.1)) =
                ‖z (proj (t₀ + (s : ℂ) • (pτ.1 - t₀))) -
                 w (proj (t₀ + (s : ℂ) • (pτ.1 - t₀)))‖ := by
              rw [hproj_s, harg]
              rfl
            rw [hu_eq]
            exact hF.lipschitzOn _ hbz.1 _ hbz.2 _ hbw.2
          have hchg : τ.1 * ∫ s in (0 : ℝ)..1, u (Set.projIcc 0 r hr.le (s * τ.1)) =
              ∫ ρ in (0 : ℝ)..τ.1, u (Set.projIcc 0 r hr.le ρ) := by
            have href := intervalIntegral.integral_comp_mul_right
              (fun ρ : ℝ ↦ u (Set.projIcc 0 r hr.le ρ)) (a := (0 : ℝ)) (b := 1) hτ_pos.ne'
            simp only [zero_mul, one_mul, smul_eq_mul] at href
            rw [href, mul_inv_cancel_left₀ hτ_pos.ne']
          calc
            τ.1 * ‖∫ s in (0 : ℝ)..1, _‖
                ≤ τ.1 * ∫ s in (0 : ℝ)..1, L * u (Set.projIcc 0 r hr.le (s * τ.1)) :=
              mul_le_mul_of_nonneg_left hnorm_int τ.2.1
            _ = L * (τ.1 * ∫ s in (0 : ℝ)..1, u (Set.projIcc 0 r hr.le (s * τ.1))) := by
              rw [intervalIntegral.integral_const_mul]; ring
            _ = L * ∫ ρ in (0 : ℝ)..τ.1, u (Set.projIcc 0 r hr.le ρ) := by rw [hchg]
      have hu_val : u τ = ‖z pτ - w pτ‖ := rfl
      rw [hu_val]
      exact (sub_le_sub_right (htri.trans (add_le_add (add_le_add hjet_z hjet_w) hp_le)) _).trans_eq
        (by dsimp [C]; ring)
    have hbound := volterra_ray_bound hr hF.L_nonneg hC j u hu0 hu_ineq
    have hr_pt : t₀ + (r : ℂ) • v = t.1 := by
      change t₀ + (r : ℂ) • (((1 / r : ℝ) : ℂ) • (t.1 - t₀)) = t.1
      rw [← mul_smul, ← Complex.ofReal_mul, mul_one_div_cancel hr.ne', Complex.ofReal_one,
        one_smul, add_sub_cancel]
    have hproj_r : proj (t₀ + (r : ℂ) • v) = t := by
      refine Subtype.ext ?_
      rw [hr_pt]
      exact complexBallProj_coe_of_mem_closedBall hα t.2
    have hu_r : u ⟨r, Set.right_mem_Icc.mpr hr.le⟩ = ‖z t - w t‖ := by
      change ‖z (proj (t₀ + (r : ℂ) • v)) - w (proj (t₀ + (r : ℂ) • v))‖ = ‖z t - w t‖
      rw [hproj_r]
    rw [hu_r] at hbound
    exact hbound.trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr_le_α hF.L_nonneg)) hC)
        (pow_nonneg hr.le j))

/-- Boundedness of the weighted complex jet quotients `‖z t - w t‖ / ‖t - t₀‖^j` for
`z, w ∈ H_j`. -/
theorem bddAbove_complexJetDist (hF : ComplexPicardHyp F t₀ z₀ a b L M) (j : ℕ)
    {z w : ComplexPicardBase t₀ z₀ a b M}
    (hz : z ∈ complexJetSubspace hF j) (hw : w ∈ complexJetSubspace hF j) :
    BddAbove (Set.range fun t : OffCenterComplex t₀ (picardRadius a b M) ↦
      ‖z t.1 - w t.1‖ / ‖t.1.1 - t₀‖ ^ j) := by
  refine ⟨(complexJetBound hF j z + complexJetBound hF j w) * Real.exp (L * picardRadius a b M), ?_⟩
  rintro _ ⟨t, rfl⟩
  have hpos : 0 < ‖t.1.1 - t₀‖ ^ j := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr t.2)) j
  rw [div_le_iff₀ hpos]
  exact norm_sub_le_volterra_of_mem_complexJetSubspace hF hz hw t.1

/-- Quantitative Volterra resolvent bound on `complexJetDist`: for `z, w ∈ H_j`,
`d_j(z, w) ≤ (C_j(F, z) + C_j(F, w)) * exp(L * α)`. -/
theorem complexJetDist_le_jetBound (hF : ComplexPicardHyp F t₀ z₀ a b L M) (j : ℕ)
    {z w : ComplexPicardBase t₀ z₀ a b M}
    (hz : z ∈ complexJetSubspace hF j) (hw : w ∈ complexJetSubspace hF j) :
    complexJetDist t₀ z₀ a b M j z w ≤
      (complexJetBound hF j z + complexJetBound hF j w) * Real.exp (L * picardRadius a b M) := by
  have : Nonempty (OffCenterComplex t₀ (picardRadius a b M)) :=
    nonempty_offCenterComplex hF.picardRadius_pos
  refine ciSup_le fun t ↦ ?_
  have hpos : 0 < ‖t.1.1 - t₀‖ ^ j := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr t.2)) j
  rw [div_le_iff₀ hpos]
  exact norm_sub_le_volterra_of_mem_complexJetSubspace hF hz hw t.1

/-- Pointwise distance bound `‖z t - w t‖ ≤ d_j(z, w) * ‖t - t₀‖^j` for `z, w ∈ H_j`. -/
theorem norm_sub_le_complexJetDist (hF : ComplexPicardHyp F t₀ z₀ a b L M) {j : ℕ}
    {z w : ComplexPicardBase t₀ z₀ a b M}
    (hz : z ∈ complexJetSubspace hF j) (hw : w ∈ complexJetSubspace hF j)
    (t : Metric.closedBall t₀ (picardRadius a b M)) :
    ‖z t - w t‖ ≤ complexJetDist t₀ z₀ a b M j z w * ‖t.1 - t₀‖ ^ j := by
  by_cases ht : t.1 = t₀
  · rw [z.at_t₀ t ht, w.at_t₀ t ht, sub_self, norm_zero]
    exact mul_nonneg (complexJetDist_nonneg hF.picardRadius_pos j z w)
      (pow_nonneg (norm_nonneg _) j)
  · have hpos : 0 < ‖t.1 - t₀‖ ^ j := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ht)) j
    exact (div_le_iff₀ hpos).mp (le_ciSup (bddAbove_complexJetDist hF j hz hw) ⟨t, ht⟩)

end

end ComplexJetDefinitions

section ComplexHierarchyAndCompleteness

/-- Coincidence of the level-`0` complex jet metric `complexJetDist ... 0` with the uniform
metric on `ComplexPicardBase`. -/
theorem complexJetDist_zero_eq_dist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {t₀ : ℂ} {z₀ : E} {a b M : ℝ} (hα : 0 < picardRadius a b M)
    (z w : ComplexPicardBase t₀ z₀ a b M) :
    complexJetDist t₀ z₀ a b M 0 z w = dist z w := by
  have : Nonempty (OffCenterComplex t₀ (picardRadius a b M)) := nonempty_offCenterComplex hα
  have hle : complexJetDist t₀ z₀ a b M 0 z w ≤ dist z w := by
    refine ciSup_le fun t ↦ ?_
    simpa only [pow_zero, div_one] using z.norm_sub_le_dist w t.1
  have hge : dist z w ≤ complexJetDist t₀ z₀ a b M 0 z w := by
    refine ComplexPicardBase.dist_le_of_forall (complexJetDist_nonneg hα 0 z w) fun t ↦ ?_
    by_cases ht : t.1 = t₀
    · rw [z.at_t₀ t ht, w.at_t₀ t ht, sub_self, norm_zero]
      exact complexJetDist_nonneg hα 0 z w
    · have hbdd : BddAbove (Set.range fun s : OffCenterComplex t₀ (picardRadius a b M) ↦
          ‖z s.1 - w s.1‖ / ‖s.1.1 - t₀‖ ^ 0) :=
        ⟨dist z w, by
          rintro _ ⟨s, rfl⟩
          simpa only [pow_zero, div_one] using z.norm_sub_le_dist w s.1⟩
      have hsup := le_ciSup hbdd ⟨t, ht⟩
      simpa only [pow_zero, div_one, complexJetDist] using hsup
  exact le_antisymm hle hge

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {F : ℂ → E → E} {t₀ : ℂ} {z₀ : E} {a b L M : ℝ}

/-- Inclusion Lipschitz bound `d_j(z, w) ≤ α * d_{j+1}(z, w)` for `z, w ∈ H_{j+1}`
(Section 4.2, line 417). -/
theorem complexJetDist_le_mul_succ (hF : ComplexPicardHyp F t₀ z₀ a b L M) (j : ℕ)
    {z w : ComplexPicardBase t₀ z₀ a b M}
    (hz : z ∈ complexJetSubspace hF (j + 1)) (hw : w ∈ complexJetSubspace hF (j + 1)) :
    complexJetDist t₀ z₀ a b M j z w ≤
      picardRadius a b M * complexJetDist t₀ z₀ a b M (j + 1) z w := by
  have : Nonempty (OffCenterComplex t₀ (picardRadius a b M)) :=
    nonempty_offCenterComplex hF.picardRadius_pos
  refine ciSup_le fun t ↦ ?_
  have hpos : 0 < ‖t.1.1 - t₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr t.2)
  have h1 : ‖z t.1 - w t.1‖ / ‖t.1.1 - t₀‖ ^ j ≤
      complexJetDist t₀ z₀ a b M (j + 1) z w * ‖t.1.1 - t₀‖ := by
    rw [div_le_iff₀ (pow_pos hpos j)]
    exact (norm_sub_le_complexJetDist hF hz hw t.1).trans_eq (by rw [pow_succ]; ring)
  exact h1.trans ((mul_le_mul_of_nonneg_left (norm_sub_t₀_le_radius t.1)
    (complexJetDist_nonneg hF.picardRadius_pos (j + 1) z w)).trans_eq (mul_comm _ _))

/-- `MetricSpace` structure on each complex jet-vanishing subspace `complexJetSubspace hF j`
induced by `complexJetDist` (kept as a `def` rather than a global `instance` to avoid clashing
with the ambient subtype metric `Subtype.instMetricSpace`). -/
@[instance_reducible]
noncomputable def complexJetMetricSpace (hF : ComplexPicardHyp F t₀ z₀ a b L M)
    (j : ℕ) : MetricSpace (complexJetSubspace hF j) where
  dist z w := complexJetDist t₀ z₀ a b M j z.1 w.1
  dist_self z := by
    have : Nonempty (OffCenterComplex t₀ (picardRadius a b M)) :=
      nonempty_offCenterComplex hF.picardRadius_pos
    simp [complexJetDist]
  dist_comm z w := by simp only [complexJetDist, norm_sub_rev]
  dist_triangle x y z := by
    have : Nonempty (OffCenterComplex t₀ (picardRadius a b M)) :=
      nonempty_offCenterComplex hF.picardRadius_pos
    refine ciSup_le fun t ↦ ?_
    have hden : 0 < ‖t.1.1 - t₀‖ ^ j := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr t.2)) j
    calc
      ‖x.1 t.1 - z.1 t.1‖ / ‖t.1.1 - t₀‖ ^ j
          ≤ (‖x.1 t.1 - y.1 t.1‖ + ‖y.1 t.1 - z.1 t.1‖) / ‖t.1.1 - t₀‖ ^ j :=
        div_le_div_of_nonneg_right (norm_sub_le_norm_sub_add_norm_sub _ _ _) hden.le
      _ = ‖x.1 t.1 - y.1 t.1‖ / ‖t.1.1 - t₀‖ ^ j +
            ‖y.1 t.1 - z.1 t.1‖ / ‖t.1.1 - t₀‖ ^ j := add_div _ _ _
      _ ≤ complexJetDist t₀ z₀ a b M j x.1 y.1 + complexJetDist t₀ z₀ a b M j y.1 z.1 :=
        add_le_add (le_ciSup (bddAbove_complexJetDist hF j x.2 y.2) t)
          (le_ciSup (bddAbove_complexJetDist hF j y.2 z.2) t)
  eq_of_dist_eq_zero {z w} hzw := by
    ext t
    by_cases ht : t.1 = t₀
    · rw [z.1.at_t₀ t ht, w.1.at_t₀ t ht]
    · have hle : ‖z.1 t - w.1 t‖ ≤ 0 := by
        have h1 := norm_sub_le_complexJetDist hF z.2 w.2 t
        rwa [hzw, zero_mul] at h1
      exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

private lemma complexJetSubspace_dist_eq (hF : ComplexPicardHyp F t₀ z₀ a b L M) (j : ℕ)
    (z w : complexJetSubspace hF j) :
    @dist _ (complexJetMetricSpace hF j).toDist z w =
      complexJetDist t₀ z₀ a b M j z.1 w.1 := rfl

omit [CompleteSpace E] in
private lemma norm_segment_integral_lipschitz_le (hF : ComplexPicardHyp F t₀ z₀ a b L M)
    (z w : ComplexPicardBase t₀ z₀ a b M) {C : ℝ} {j : ℕ}
    (hzw : ∀ s : Metric.closedBall t₀ (picardRadius a b M), ‖z s - w s‖ ≤ C * ‖s.1 - t₀‖ ^ j)
    (t : Metric.closedBall t₀ (picardRadius a b M)) :
    ‖(t.1 - t₀) • ∫ u in (0 : ℝ)..1,
      (complexPicardIntegrand hF z (t₀ + (u : ℂ) • (t.1 - t₀)) -
       complexPicardIntegrand hF w (t₀ + (u : ℂ) • (t.1 - t₀)))‖ ≤
      (L / (j + 1 : ℝ)) * C * ‖t.1 - t₀‖ ^ (j + 1) := by
  let proj := complexBallProj t₀ (picardRadius a b M) hF.picardRadius_pos
  have hcont : Continuous (fun u : ℝ ↦ (L * C * ‖t.1 - t₀‖ ^ j) * u ^ j) :=
    continuous_const.mul (continuous_id.pow j)
  have hnorm_int : ‖∫ u in (0 : ℝ)..1,
      (complexPicardIntegrand hF z (t₀ + (u : ℂ) • (t.1 - t₀)) -
       complexPicardIntegrand hF w (t₀ + (u : ℂ) • (t.1 - t₀)))‖ ≤
      ∫ u in (0 : ℝ)..1, (L * C * ‖t.1 - t₀‖ ^ j) * u ^ j := by
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Filter.Eventually.of_forall fun u hu ↦ ?_) (hcont.intervalIntegrable 0 1)
    have hbz := complexProj_mem_box hF z (t₀ + (u : ℂ) • (t.1 - t₀))
    have hbw := complexProj_mem_box hF w (t₀ + (u : ℂ) • (t.1 - t₀))
    have hseg := complexSegment_mem_closedBall t ⟨hu.1.le, hu.2⟩
    have hproj_val := complexBallProj_coe_of_mem_closedBall hF.picardRadius_pos hseg
    have hpt_norm : ‖(proj (t₀ + (u : ℂ) • (t.1 - t₀))).1 - t₀‖ = u * ‖t.1 - t₀‖ := by
      change ‖(complexBallProj t₀ (picardRadius a b M) hF.picardRadius_pos
        (t₀ + (u : ℂ) • (t.1 - t₀))).1 - t₀‖ = u * ‖t.1 - t₀‖
      rw [hproj_val, add_sub_cancel_left, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hu.1.le]
    calc
      ‖complexPicardIntegrand hF z (t₀ + (u : ℂ) • (t.1 - t₀)) -
          complexPicardIntegrand hF w (t₀ + (u : ℂ) • (t.1 - t₀))‖
          ≤ L * ‖z (proj (t₀ + (u : ℂ) • (t.1 - t₀))) - w (proj (t₀ + (u : ℂ) • (t.1 - t₀)))‖ :=
        hF.lipschitzOn _ hbz.1 _ hbz.2 _ hbw.2
      _ ≤ L * (C * ‖(proj (t₀ + (u : ℂ) • (t.1 - t₀))).1 - t₀‖ ^ j) :=
        mul_le_mul_of_nonneg_left (hzw _) hF.L_nonneg
      _ = (L * C * ‖t.1 - t₀‖ ^ j) * u ^ j := by rw [hpt_norm, mul_pow]; ring
  have hpow1 : (∫ u in (0 : ℝ)..1, u ^ j) = 1 / (j + 1 : ℝ) := by
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦ x ^ (j + 1) / (j + 1 : ℝ)) (u ^ j) u := by
      intro u _
      have hne : (j : ℝ) + 1 ≠ 0 := by positivity
      have h1 := ((hasDerivAt_pow (j + 1) u).const_mul ((j + 1 : ℝ)⁻¹))
      convert h1 using 1
      · ext x; simp [div_eq_mul_inv, mul_comm]
      · rw [Nat.add_sub_cancel, Nat.cast_add_one]; field_simp
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_id.pow j).intervalIntegrable 0 1)
    simp only [one_pow, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
      zero_pow, zero_div, sub_zero] at hftc
    exact hftc
  have hpow_int : (∫ u in (0 : ℝ)..1, (L * C * ‖t.1 - t₀‖ ^ j) * u ^ j) =
      (L / (j + 1 : ℝ)) * C * ‖t.1 - t₀‖ ^ j := by
    rw [intervalIntegral.integral_const_mul, hpow1]
    ring
  rw [norm_smul]
  calc
    ‖t.1 - t₀‖ * ‖∫ u in (0 : ℝ)..1, _‖
        ≤ ‖t.1 - t₀‖ * ∫ u in (0 : ℝ)..1, (L * C * ‖t.1 - t₀‖ ^ j) * u ^ j :=
      mul_le_mul_of_nonneg_left hnorm_int (norm_nonneg _)
    _ = (L / (j + 1 : ℝ)) * C * ‖t.1 - t₀‖ ^ (j + 1) := by rw [hpow_int, pow_succ]; ring

private lemma norm_complexPicardOp_sub_le_div (hF : ComplexPicardHyp F t₀ z₀ a b L M) {j : ℕ}
    {z w : ComplexPicardBase t₀ z₀ a b M}
    (hz : z ∈ complexJetSubspace hF j) (hw : w ∈ complexJetSubspace hF j)
    (t : Metric.closedBall t₀ (picardRadius a b M)) :
    ‖complexPicardOp hF z t - complexPicardOp hF w t‖ ≤
      (L / (j + 1 : ℝ)) * complexJetDist t₀ z₀ a b M j z w * ‖t.1 - t₀‖ ^ (j + 1) := by
  have hseg_cont : Continuous (fun u : ℝ ↦ t₀ + (u : ℂ) • (t.1 - t₀)) :=
    continuous_const.add ((Complex.continuous_ofReal.comp continuous_id).smul continuous_const)
  have hz_int : IntervalIntegrable
      (fun u : ℝ ↦ complexPicardIntegrand hF z (t₀ + (u : ℂ) • (t.1 - t₀)))
      MeasureTheory.volume 0 1 :=
    ((continuous_complexPicardComposed hF z).comp hseg_cont).intervalIntegrable 0 1
  have hw_int : IntervalIntegrable
      (fun u : ℝ ↦ complexPicardIntegrand hF w (t₀ + (u : ℂ) • (t.1 - t₀)))
      MeasureTheory.volume 0 1 :=
    ((continuous_complexPicardComposed hF w).comp hseg_cont).intervalIntegrable 0 1
  rw [complexPicardOp_apply_proj, complexPicardOp_apply_proj, add_sub_add_left_eq_sub, ← smul_sub,
    ← intervalIntegral.integral_sub hz_int hw_int]
  exact norm_segment_integral_lipschitz_le hF z w (norm_sub_le_complexJetDist hF hz hw) t

private lemma abs_complexJetBound_sub_le (hF : ComplexPicardHyp F t₀ z₀ a b L M) (j : ℕ)
    {z w : ComplexPicardBase t₀ z₀ a b M}
    (hz : z ∈ complexJetSubspace hF j) (hw : w ∈ complexJetSubspace hF j) :
    |complexJetBound hF j z - complexJetBound hF j w| ≤
      (1 + picardRadius a b M * L) * complexJetDist t₀ z₀ a b M j z w := by
  have : Nonempty (OffCenterComplex t₀ (picardRadius a b M)) :=
    nonempty_offCenterComplex hF.picardRadius_pos
  have h1 : ∀ u v : ComplexPicardBase t₀ z₀ a b M,
      u ∈ complexJetSubspace hF j → v ∈ complexJetSubspace hF j →
      complexJetBound hF j u - complexJetBound hF j v ≤
        (1 + picardRadius a b M * L) * complexJetDist t₀ z₀ a b M j u v := by
    intro u v hu hv
    have hsup : complexJetBound hF j u ≤
        complexJetBound hF j v +
          (1 + picardRadius a b M * L) * complexJetDist t₀ z₀ a b M j u v := by
      refine ciSup_le fun t ↦ ?_
      have hden : 0 < ‖t.1.1 - t₀‖ ^ j := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr t.2)) j
      have htri : ‖complexPicardOp hF u t.1 - u t.1‖ ≤
          ‖complexPicardOp hF v t.1 - v t.1‖ + ‖u t.1 - v t.1‖ +
            ‖complexPicardOp hF u t.1 - complexPicardOp hF v t.1‖ := by
        have heq : complexPicardOp hF u t.1 - u t.1 =
            (complexPicardOp hF v t.1 - v t.1) + (v t.1 - u t.1) +
              (complexPicardOp hF u t.1 - complexPicardOp hF v t.1) := by abel
        have hvu : ‖v t.1 - u t.1‖ = ‖u t.1 - v t.1‖ := norm_sub_rev _ _
        rw [heq]
        exact ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)).trans_eq
          (by rw [hvu])
      have hdiv_le : L / (j + 1 : ℝ) ≤ L :=
        div_le_self hF.L_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j])
      have hp_t : ‖complexPicardOp hF u t.1 - complexPicardOp hF v t.1‖ ≤
          (picardRadius a b M * L * complexJetDist t₀ z₀ a b M j u v) * ‖t.1.1 - t₀‖ ^ j := by
        calc
          ‖complexPicardOp hF u t.1 - complexPicardOp hF v t.1‖
              ≤ (L / (j + 1 : ℝ)) * complexJetDist t₀ z₀ a b M j u v * ‖t.1.1 - t₀‖ ^ (j + 1) :=
            norm_complexPicardOp_sub_le_div hF hu hv t.1
          _ = ((L / (j + 1 : ℝ)) * ‖t.1.1 - t₀‖ * complexJetDist t₀ z₀ a b M j u v) *
                ‖t.1.1 - t₀‖ ^ j := by rw [pow_succ]; ring
          _ ≤ (picardRadius a b M * L * complexJetDist t₀ z₀ a b M j u v) * ‖t.1.1 - t₀‖ ^ j := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right ?_ (complexJetDist_nonneg hF.picardRadius_pos j u v))
              hden.le
            exact (mul_le_mul hdiv_le (norm_sub_t₀_le_radius t.1) (norm_nonneg _)
              hF.L_nonneg).trans_eq (mul_comm _ _)
      rw [div_le_iff₀ hden]
      calc
        ‖complexPicardOp hF u t.1 - u t.1‖
            ≤ ‖complexPicardOp hF v t.1 - v t.1‖ + ‖u t.1 - v t.1‖ +
                ‖complexPicardOp hF u t.1 - complexPicardOp hF v t.1‖ := htri
        _ ≤ complexJetBound hF j v * ‖t.1.1 - t₀‖ ^ j +
              complexJetDist t₀ z₀ a b M j u v * ‖t.1.1 - t₀‖ ^ j +
              (picardRadius a b M * L * complexJetDist t₀ z₀ a b M j u v) * ‖t.1.1 - t₀‖ ^ j :=
          add_le_add (add_le_add (norm_complexPicardOp_sub_le_complexJetBound hF hv t.1)
            (norm_sub_le_complexJetDist hF hu hv t.1)) hp_t
        _ = (complexJetBound hF j v +
              (1 + picardRadius a b M * L) * complexJetDist t₀ z₀ a b M j u v) *
              ‖t.1.1 - t₀‖ ^ j := by ring
    linarith
  rw [abs_le]
  refine ⟨?_, h1 z w hz hw⟩
  have h2 := h1 w z hw hz
  rw [show complexJetDist t₀ z₀ a b M j w z = complexJetDist t₀ z₀ a b M j z w from
    by simp only [complexJetDist, norm_sub_rev]] at h2
  linarith

private lemma dist_le_pow_mul_complexJetDist (hF : ComplexPicardHyp F t₀ z₀ a b L M) (j : ℕ)
    {z w : ComplexPicardBase t₀ z₀ a b M}
    (hz : z ∈ complexJetSubspace hF j) (hw : w ∈ complexJetSubspace hF j) :
    dist z w ≤ picardRadius a b M ^ j * complexJetDist t₀ z₀ a b M j z w := by
  induction j with
  | zero => rw [pow_zero, one_mul, complexJetDist_zero_eq_dist hF.picardRadius_pos]
  | succ j ih =>
    calc
      dist z w ≤ picardRadius a b M ^ j * complexJetDist t₀ z₀ a b M j z w :=
        ih (complexJetSubspace_antitone hF (Nat.le_succ j) hz)
          (complexJetSubspace_antitone hF (Nat.le_succ j) hw)
      _ ≤ picardRadius a b M ^ j *
            (picardRadius a b M * complexJetDist t₀ z₀ a b M (j + 1) z w) :=
        mul_le_mul_of_nonneg_left (complexJetDist_le_mul_succ hF j hz hw)
          (pow_nonneg hF.picardRadius_pos.le j)
      _ = picardRadius a b M ^ (j + 1) * complexJetDist t₀ z₀ a b M (j + 1) z w := by
        rw [pow_succ]; ring

/-- Completeness of every complex jet-vanishing subspace `complexJetSubspace hF j` under
`complexJetMetricSpace hF j` (Section 4.3, lines 429–448). -/
theorem completeSpace_complexJetSubspace (hF : ComplexPicardHyp F t₀ z₀ a b L M) (j : ℕ) :
    @CompleteSpace (complexJetSubspace hF j)
      (complexJetMetricSpace hF j).toUniformSpace := by
  refine @Metric.complete_of_cauchySeq_tendsto _
    (complexJetMetricSpace hF j).toPseudoMetricSpace fun u hu ↦ ?_
  have hu' : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      complexJetDist t₀ z₀ a b M j (u m).1 (u n).1 < ε :=
    (@Metric.cauchySeq_iff _ _
      (complexJetMetricSpace hF j).toPseudoMetricSpace).mp hu
  have hcauchy0 : CauchySeq (fun n ↦ (u n).1) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hu' (ε / (picardRadius a b M ^ j))
      (div_pos hε (pow_pos hF.picardRadius_pos j))
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have h1 := dist_le_pow_mul_complexJetDist hF j (u m).2 (u n).2
    calc
      dist (u m).1 (u n).1
          ≤ picardRadius a b M ^ j * complexJetDist t₀ z₀ a b M j (u m).1 (u n).1 := h1
      _ < picardRadius a b M ^ j * (ε / picardRadius a b M ^ j) :=
        mul_lt_mul_of_pos_left (hN m hm n hn) (pow_pos hF.picardRadius_pos j)
      _ = ε := mul_div_cancel₀ ε (pow_pos hF.picardRadius_pos j).ne'
  obtain ⟨z, hz_lim⟩ := cauchySeq_tendsto_of_complete hcauchy0
  have hC_cauchy : CauchySeq (fun n ↦ complexJetBound hF j (u n).1) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hpos : 0 < 1 + picardRadius a b M * L := by
      have := mul_nonneg hF.picardRadius_pos.le hF.L_nonneg
      linarith
    obtain ⟨N, hN⟩ := hu' (ε / (1 + picardRadius a b M * L)) (div_pos hε hpos)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [Real.dist_eq, abs_lt]
    have h1 := abs_complexJetBound_sub_le hF j (u m).2 (u n).2
    rw [abs_le] at h1
    have hd1 : (1 + picardRadius a b M * L) * complexJetDist t₀ z₀ a b M j (u m).1 (u n).1 < ε := by
      calc
        (1 + picardRadius a b M * L) * complexJetDist t₀ z₀ a b M j (u m).1 (u n).1
            < (1 + picardRadius a b M * L) * (ε / (1 + picardRadius a b M * L)) :=
          mul_lt_mul_of_pos_left (hN m hm n hn) hpos
        _ = ε := mul_div_cancel₀ ε hpos.ne'
    exact ⟨by linarith, by linarith⟩
  obtain ⟨C, hC_lim⟩ := cauchySeq_tendsto_of_complete hC_cauchy
  have hz_mem : z ∈ complexJetSubspace hF j := by
    rw [← bddAbove_complexJetBound_iff hF j z]
    refine ⟨C, ?_⟩
    rintro _ ⟨t, rfl⟩
    have hpos : 0 < ‖t.1.1 - t₀‖ ^ j := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr t.2)) j
    rw [div_le_iff₀ hpos]
    have hlim_lhs : Filter.Tendsto (fun n ↦ ‖complexPicardOp hF (u n).1 t.1 - (u n).1 t.1‖)
        Filter.atTop (nhds ‖complexPicardOp hF z t.1 - z t.1‖) := by
      have hP_cont : Continuous (complexPicardOp hF) :=
        (LipschitzWith.of_dist_le' (dist_complexPicardOp_le hF)).continuous
      have heval_pt : Continuous (fun w : ComplexPicardBase t₀ z₀ a b M ↦ w t.1) :=
        (continuous_eval_const t.1).comp continuous_induced_dom
      have hev1 : Filter.Tendsto (fun n ↦ complexPicardOp hF (u n).1 t.1)
          Filter.atTop (nhds (complexPicardOp hF z t.1)) :=
        ((heval_pt.comp hP_cont).tendsto z).comp hz_lim
      have hev2 : Filter.Tendsto (fun n ↦ (u n).1 t.1) Filter.atTop (nhds (z t.1)) :=
        (heval_pt.tendsto z).comp hz_lim
      exact (hev1.sub hev2).norm
    have hlim_rhs : Filter.Tendsto (fun n ↦ complexJetBound hF j (u n).1 * ‖t.1.1 - t₀‖ ^ j)
        Filter.atTop (nhds (C * ‖t.1.1 - t₀‖ ^ j)) :=
      hC_lim.mul_const _
    refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Filter.Eventually.of_forall fun n ↦ ?_)
    exact norm_complexPicardOp_sub_le_complexJetBound hF (u n).2 t.1
  refine ⟨⟨z, hz_mem⟩, ?_⟩
  rw [@Metric.tendsto_atTop _ _
    (complexJetMetricSpace hF j).toPseudoMetricSpace]
  intro ε hε
  obtain ⟨N, hN⟩ := hu' (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  change complexJetDist t₀ z₀ a b M j (u n).1 z < ε
  have hle : complexJetDist t₀ z₀ a b M j (u n).1 z ≤ ε / 2 := by
    have : Nonempty (OffCenterComplex t₀ (picardRadius a b M)) :=
      nonempty_offCenterComplex hF.picardRadius_pos
    refine ciSup_le fun t ↦ ?_
    have hpos : 0 < ‖t.1.1 - t₀‖ ^ j := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr t.2)) j
    rw [div_le_iff₀ hpos]
    have hlim_m : Filter.Tendsto (fun m ↦ ‖(u n).1 t.1 - (u m).1 t.1‖)
        Filter.atTop (nhds ‖(u n).1 t.1 - z t.1‖) := by
      have heval_pt : Continuous (fun w : ComplexPicardBase t₀ z₀ a b M ↦ w t.1) :=
        (continuous_eval_const t.1).comp continuous_induced_dom
      have hev : Filter.Tendsto (fun m ↦ (u m).1 t.1) Filter.atTop (nhds (z t.1)) :=
        (heval_pt.tendsto z).comp hz_lim
      exact (tendsto_const_nhds.sub hev).norm
    refine le_of_tendsto hlim_m (Filter.eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩)
    exact (norm_sub_le_complexJetDist hF (u n).2 (u m).2 t.1).trans
      (mul_le_mul_of_nonneg_right (hN n hn m hm).le hpos.le)
  linarith

end

end ComplexHierarchyAndCompleteness

section Section42Erratum

/-- Counterexample to the extra `L ^ j` factor in Section 4.2 of `Picard-301225.tex` (lines
408–414): with `j = 1`, `t₀ = 0`, `z₀ = 0`, `a = 1`, `b = 2`, `L = 1 / 10`, `M = 2`,
`F(t, z) = z / 10 + 1`, `z(t) = 10 * (exp(t / 10) - 1)`, and `w(t) = 0`, we have `z, w ∈ H_1`,
`C_1(F, z) + C_1(F, w) = 1`, and
`(C_1(F, z) + C_1(F, w)) * (1 + L ^ 1 * (exp(L * α) - 1)) < d_1(z, w)`. -/
theorem complexJetDist_erratum_counterexample :
    let F : ℂ → ℂ → ℂ := fun _ z ↦ z / 10 + 1
    ∃ (hF : ComplexPicardHyp F 0 (0 : ℂ) 1 2 (1 / 10) 2)
      (z w : ComplexPicardBase 0 (0 : ℂ) 1 2 2),
      z ∈ complexJetSubspace hF 1 ∧ w ∈ complexJetSubspace hF 1 ∧
        (complexJetBound hF 1 z + complexJetBound hF 1 w) *
          (1 + (1 / 10 : ℝ) ^ 1 * (Real.exp ((1 / 10 : ℝ) * picardRadius 1 2 2) - 1)) <
          complexJetDist 0 (0 : ℂ) 1 2 2 1 z w := by
  dsimp only
  have hrad : picardRadius 1 2 2 = 1 := by simp [picardRadius_def]
  have hexp_upper : Real.exp (1 / 10 : ℝ) ≤ 112 / 100 := by
    have hb := Real.exp_bound (x := (1 / 10 : ℝ)) (by norm_num) (n := 2) (by omega)
    rw [abs_le] at hb
    norm_num [Finset.sum_range_succ, Nat.factorial] at hb
    linarith [hb.2]
  have hexp_lower : (1105 / 1000 : ℝ) ≤ Real.exp (1 / 10 : ℝ) := by
    have hs := Real.sum_le_exp_of_nonneg (x := (1 / 10 : ℝ)) (by norm_num) 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at hs
    linarith
  have hdiff_F : DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ p.2 / 10 + 1)
      (Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 2) := by
    simpa only [div_eq_mul_inv] using
      ((differentiableOn_snd (𝕜 := ℂ) (E := ℂ) (F := ℂ)).mul_const ((10 : ℂ)⁻¹)).add_const 1
  have h10_norm : ‖(10 : ℂ)‖ = 10 := by norm_num
  have hF : ComplexPicardHyp (fun _ (z : ℂ) ↦ z / 10 + 1) 0 0 1 2 (1 / 10) 2 :=
    { a_pos := by norm_num
      b_pos := by norm_num
      L_nonneg := by norm_num
      M_pos := by norm_num
      continuousOn := ((continuous_snd.div_const (10 : ℂ)).add continuous_const).continuousOn
      differentiableOn := hdiff_F
      lipschitzOn := fun _ _ z₁ _ z₂ _ ↦ by
        have hsub : (z₁ / 10 + 1) - (z₂ / 10 + 1) = ((1 / 10 : ℝ) : ℂ) * (z₁ - z₂) := by
          push_cast; ring
        rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
      norm_le := fun _ _ z hz ↦ by
        rw [Metric.mem_closedBall, dist_zero_right] at hz
        calc
          ‖z / 10 + 1‖ ≤ ‖z / 10‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
          _ = ‖z‖ / 10 + 1 := by rw [norm_div, h10_norm, norm_one]
          _ ≤ 2 / 10 + 1 := by linarith
          _ ≤ 2 := by norm_num }
  let z : ComplexPicardBase 0 (0 : ℂ) 1 2 2 :=
    { toFun := ⟨fun t ↦ 10 * (Complex.exp (t.1 / 10) - 1),
        continuous_const.mul ((Complex.continuous_exp.comp
          (continuous_subtype_val.div_const (10 : ℂ))).sub continuous_const)⟩
      at_t₀ := fun t ht ↦ by
        change 10 * (Complex.exp (t.1 / 10) - 1) = 0
        simp [ht]
      mem_closedBall := fun t ↦ by
        have ht : ‖t.1‖ ≤ 1 := by simpa [hrad] using norm_sub_t₀_le_radius t
        have ht10_le : ‖t.1 / 10‖ ≤ 1 / 10 := by
          rw [norm_div, h10_norm]
          linarith
        have ht10 : ‖t.1 / 10‖ ≤ 1 := ht10_le.trans (by norm_num)
        change ‖10 * (Complex.exp (t.1 / 10) - 1) - 0‖ ≤ 2
        rw [sub_zero, norm_mul, h10_norm]
        have hexp1 : ‖Complex.exp (t.1 / 10) - 1‖ ≤ 2 * ‖t.1 / 10‖ :=
          Complex.norm_exp_sub_one_le ht10
        linarith
      differentiableOn := by
        have hdiff : Differentiable ℂ (fun t : ℂ ↦ 10 * (Complex.exp (t / 10) - 1)) :=
          ((Complex.differentiable_exp.comp
            (differentiable_id.div_const (10 : ℂ))).sub_const 1).const_mul 10
        refine hdiff.differentiableOn.congr fun t ht ↦ ?_
        exact extendClosedBall_coe _ ⟨t, Metric.ball_subset_closedBall ht⟩ }
  let w : ComplexPicardBase 0 (0 : ℂ) 1 2 2 := ComplexPicardBase.const (by norm_num)
  have hPz : complexPicardOp hF z = z := by
    ext t
    rw [complexPicardOp_apply]
    have hcongr : (∫ u in (0 : ℝ)..1,
          (z (complexBallProj 0 (picardRadius 1 2 2) hF.picardRadius_pos
            (0 + (u : ℂ) • (t.1 - 0))) / 10 + 1)) =
        ∫ u in (0 : ℝ)..1, Complex.exp ((u : ℂ) * (t.1 / 10)) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hu
      have hproj := complexBallProj_coe_of_mem_closedBall hF.picardRadius_pos
        (complexSegment_mem_closedBall t hu)
      have hz_val : z (complexBallProj 0 (picardRadius 1 2 2) hF.picardRadius_pos
          (0 + (u : ℂ) • (t.1 - 0))) =
          10 * (Complex.exp ((complexBallProj 0 (picardRadius 1 2 2) hF.picardRadius_pos
            (0 + (u : ℂ) • (t.1 - 0))).1 / 10) - 1) := rfl
      rw [hz_val, hproj]
      have harg : (0 + (u : ℂ) • (t.1 - 0)) / 10 = (u : ℂ) * (t.1 / 10) := by
        simp only [zero_add, sub_zero, smul_eq_mul]
        ring
      rw [harg]
      ring
    rw [hcongr]
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun r : ℝ ↦ 10 * Complex.exp ((r : ℂ) * (t.1 / 10)))
          (t.1 * Complex.exp ((u : ℂ) * (t.1 / 10))) u := by
      intro u _
      have h1 : HasDerivAt (fun r : ℝ ↦ (r : ℂ)) (1 : ℂ) u := Complex.ofRealCLM.hasDerivAt
      have h2 : HasDerivAt (fun r : ℝ ↦ (r : ℂ) * (t.1 / 10)) (t.1 / 10) u := by
        simpa using h1.mul_const (t.1 / 10)
      have h3 := ((Complex.hasDerivAt_exp ((u : ℂ) * (t.1 / 10))).scomp u h2).const_mul 10
      exact h3.congr_deriv (by simp [smul_eq_mul]; ring)
    have hcont_int : IntervalIntegrable
        (fun u : ℝ ↦ t.1 * Complex.exp ((u : ℂ) * (t.1 / 10))) MeasureTheory.volume 0 1 :=
      (continuous_const.mul (Complex.continuous_exp.comp
        (Complex.continuous_ofReal.mul continuous_const))).intervalIntegrable 0 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_int
    have hsmul : (t.1 - 0) • ∫ u in (0 : ℝ)..1, Complex.exp ((u : ℂ) * (t.1 / 10)) =
        ∫ u in (0 : ℝ)..1, t.1 * Complex.exp ((u : ℂ) * (t.1 / 10)) := by
      rw [sub_zero, smul_eq_mul, ← intervalIntegral.integral_const_mul]
    rw [hsmul, hftc]
    change 0 + (10 * Complex.exp ((1 : ℝ) * (t.1 / 10)) -
      10 * Complex.exp ((0 : ℝ) * (t.1 / 10))) = 10 * (Complex.exp (t.1 / 10) - 1)
    simp
    ring
  have hPw : ∀ t : Metric.closedBall (0 : ℂ) (picardRadius 1 2 2),
      complexPicardOp hF w t = t.1 := by
    intro t
    rw [complexPicardOp_apply]
    have hcongr : (∫ u in (0 : ℝ)..1,
          (w (complexBallProj 0 (picardRadius 1 2 2) hF.picardRadius_pos
            (0 + (u : ℂ) • (t.1 - 0))) / 10 + 1)) =
        ∫ _ in (0 : ℝ)..1, (1 : ℂ) := by
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [ComplexPicardBase.const_apply]
      norm_num
    rw [hcongr, intervalIntegral.integral_const]
    simp
  have hz_mem : z ∈ complexJetSubspace hF 1 := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t, rfl⟩
    dsimp only
    rw [hPz, sub_self, norm_zero, zero_div]
  have hw_mem : w ∈ complexJetSubspace hF 1 := by
    refine ⟨1, ?_⟩
    rintro _ ⟨t, rfl⟩
    dsimp only
    rw [hPw t.1, ComplexPicardBase.const_apply, sub_zero, show (0 + 1 : ℕ) = 1 from rfl, pow_one,
      div_self (norm_ne_zero_iff.mpr t.2)]
  have hCz : complexJetBound hF 1 z = 0 := by
    have : Nonempty (OffCenterComplex 0 (picardRadius 1 2 2)) :=
      nonempty_offCenterComplex hF.picardRadius_pos
    simp only [complexJetBound, hPz, sub_self, norm_zero, zero_div, ciSup_const]
  have hCw : complexJetBound hF 1 w = 1 := by
    have : Nonempty (OffCenterComplex 0 (picardRadius 1 2 2)) :=
      nonempty_offCenterComplex hF.picardRadius_pos
    have hconst : (fun t : OffCenterComplex 0 (picardRadius 1 2 2) ↦
        ‖complexPicardOp hF w t.1 - w t.1‖ / ‖t.1.1 - 0‖ ^ 1) = fun _ ↦ 1 := by
      ext t
      rw [hPw t.1, ComplexPicardBase.const_apply, sub_zero, pow_one,
        div_self (norm_ne_zero_iff.mpr t.2)]
    simp only [complexJetBound, hconst, ciSup_const]
  have hd_ge : 10 * (Real.exp (1 / 10 : ℝ) - 1) ≤ complexJetDist 0 (0 : ℂ) 1 2 2 1 z w := by
    let t₁ : OffCenterComplex 0 (picardRadius 1 2 2) :=
      ⟨⟨1, by rw [Metric.mem_closedBall, dist_zero_right, norm_one, hrad]⟩, by norm_num⟩
    have hle := le_ciSup (bddAbove_complexJetDist hF 1 hz_mem hw_mem) t₁
    have hw0 : w t₁.1 = 0 := ComplexPicardBase.const_apply (by norm_num) t₁.1
    have hz1 : z t₁.1 = 10 * (Complex.exp ((1 : ℂ) / 10) - 1) := rfl
    change ‖z t₁.1 - w t₁.1‖ / ‖t₁.1.1 - 0‖ ^ 1 ≤ complexJetDist 0 (0 : ℂ) 1 2 2 1 z w at hle
    rw [hz1, hw0, sub_zero] at hle
    have hreal : (10 : ℂ) * (Complex.exp ((1 : ℂ) / 10) - 1) =
        ((10 * (Real.exp (1 / 10 : ℝ) - 1) : ℝ) : ℂ) := by
      rw [show ((1 : ℂ) / 10) = (((1 / 10 : ℝ) : ℂ)) by push_cast; rfl,
        ← Complex.ofReal_exp]
      push_cast
      ring
    have hpos : 0 ≤ 10 * (Real.exp (1 / 10 : ℝ) - 1) := by linarith
    rw [hreal, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos] at hle
    simpa only [t₁, sub_zero, norm_one, one_pow, div_one] using hle
  refine ⟨hF, z, w, hz_mem, hw_mem, ?_⟩
  rw [hCz, hCw, hrad]
  linarith

end Section42Erratum

end Papers.arxiv_2512_24283
