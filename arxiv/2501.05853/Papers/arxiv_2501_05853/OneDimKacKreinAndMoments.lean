module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kovalyov,
   "Multidimensional moment problem and diagonal Schur algorithm",
   arXiv:2501.05853 (2025-01-10), https://arxiv.org/abs/2501.05853.
   Original paper copyright (c) 2025 Ivan Kovalyov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of CC BY 4.0, https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Analysis.CompletelyMonotone.SectorialStieltjes
public import Papers.arxiv_2501_05853.OneDimQuadratureSandwich
public import TauCeti.Analysis.Normed.Group.LocallyBounded

import Mathlib.Analysis.Complex.Conformal
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Complex.Conformal.Vitali

/-!
# Kac–Krein Stieltjes Convergents, Local Boundedness, and Monotone Moment Extraction

This module establishes the complex-analytic and measure-theoretic ingredients needed for the full
1D Stieltjes determinacy/indeterminacy theory (`arXiv:2501.05853v1`, Section 1–2):

## Main declarations (inside `namespace Papers.«arxiv-2501.05853»`)

* `isPreconnected_extNonnegReals`: preconnectedness of `TauCeti.extNonnegReals`.
* `isFiniteMeasure_of_representsKacKreinStieltjes_of_mul_im_le`: finiteness of representing
  measures from imaginary-axis boundedness `y * (V (I * y)).im ≤ B`.
* `stieltjesPlus_const_extNonnegReals`: nonvanishing of constant-atom `stieltjesPPlus` on
  `extNonnegReals`, Kac–Krein Stieltjes class membership, and finite `γ = 0` representing measures
  for finite even and odd convergents.
* `isLocallyBoundedOn_of_representsKacKreinStieltjes_neg_one_le`: uniform local boundedness on
  `extNonnegReals` for `γ = 0` Stieltjes transforms bounded at `-1`.
* `hasMoment_of_representsKacKreinStieltjes_of_tendsto_I_mul`,
  `hasMomentsUpTo1D_of_representsKacKreinStieltjes_of_hasInvPowerAsymptotic`,
  `norm_stieltjesTransform1D_sub_invPowerPartialSum_I_mul_le`: monotone-convergence moment
  extraction along `I * y` and uniform `I * y` remainder bounds.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_05853

open Asymptotics Complex Filter MeasureTheory Metric Polynomial Set Topology
open scoped ComplexConjugate ENNReal NNReal OnePoint

/-! ### 1. Domain Preconnectedness and Kac–Krein Property of Finite Convergents -/

section KacKreinConvergents

/-- `TauCeti.extNonnegReals` (`ℂ \ [0, ∞)`) is preconnected. -/
theorem isPreconnected_extNonnegReals : IsPreconnected TauCeti.extNonnegReals := by
  let L : Set ℂ := {z : ℂ | z.re < 0}
  let U : Set ℂ := {z : ℂ | 0 < z.im}
  let D : Set ℂ := {z : ℂ | z.im < 0}
  have hL : Convex ℝ L := convex_halfSpace_lt Complex.reLm.isLinear 0
  have hU : Convex ℝ U := convex_halfSpace_gt Complex.imLm.isLinear 0
  have hD : Convex ℝ D := convex_halfSpace_lt Complex.imLm.isLinear 0
  have hL_inter_U : (L ∩ U).Nonempty := ⟨-1 + I, by simp [L, U]⟩
  have hLU_conn : IsPreconnected (L ∪ U) := hL.isPreconnected.union' hL_inter_U hU.isPreconnected
  have hLU_inter_D : ((L ∪ U) ∩ D).Nonempty := ⟨-1 - I, Or.inl (by simp [L]), by simp [D]⟩
  have hLUD : (L ∪ U) ∪ D = TauCeti.extNonnegReals := by
    ext z
    simp only [Set.mem_union, Set.mem_ofPred_eq, TauCeti.mem_extNonnegReals_iff, L, U, D]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl h
      · exact Or.inr h.ne'
      · exact Or.inr h.ne
    · rintro (h | h)
      · exact Or.inl (Or.inl h)
      · rcases lt_or_gt_of_ne h with hlt | hgt
        · exact Or.inr hlt
        · exact Or.inl (Or.inr hgt)
  rw [← hLUD]
  exact hLU_conn.union' hLU_inter_D hD.isPreconnected

private def IsStieltjesTailPt (w : ℂ) (u : OnePoint ℂ) : Prop :=
  u = (∞ : OnePoint ℂ) ∨ ∃ z : ℂ, u = ↑z ∧ 0 ≤ z.im ∧ 0 ≤ (w * z).im

private lemma stepMatrixL_preserves_stieltjesTailPt {l : ℝ} (hl : 0 < l) {w : ℂ} (hw : 0 < w.im)
    {u : OnePoint ℂ} (hu : IsStieltjesTailPt w u) :
    IsStieltjesTailPt w (mobiusAct (stepMatrixL (Polynomial.C l) w) u) ∧
      mobiusAct (stepMatrixL (Polynomial.C l) w) u ≠ ((0 : ℂ) : OnePoint ℂ) := by
  rw [mobiusAct_stepMatrixL]
  have haeval : Polynomial.aeval w (Polynomial.C l) = (l : ℂ) := by simp
  rw [haeval]
  rcases hu with rfl | ⟨z, rfl, hzim, hwzim⟩
  · refine ⟨Or.inl (by simp), by simp⟩
  · rw [onePointAdd_coe]
    have hsum_im : 0 ≤ ((l : ℂ) + z).im := by simp [hzim]
    have hwsum_im : 0 ≤ (w * ((l : ℂ) + z)).im := by
      have h1 : w * ((l : ℂ) + z) = (l : ℂ) * w + w * z := by ring
      rw [h1, Complex.add_im, Complex.im_ofReal_mul]
      exact add_nonneg (mul_nonneg hl.le hw.le) hwzim
    have hne0 : ((l : ℂ) + z : OnePoint ℂ) ≠ ((0 : ℂ) : OnePoint ℂ) := by
      intro h0
      rw [OnePoint.coe_eq_coe] at h0
      have hwl : (w * ((l : ℂ) + z)).im = 0 := by rw [h0, mul_zero, Complex.zero_im]
      have hpos : 0 < (w * ((l : ℂ) + z)).im := by
        have h1 : w * ((l : ℂ) + z) = (l : ℂ) * w + w * z := by ring
        rw [h1, Complex.add_im, Complex.im_ofReal_mul]
        linarith [mul_pos hl hw]
      linarith
    exact ⟨Or.inr ⟨(l : ℂ) + z, rfl, hsum_im, hwsum_im⟩, hne0⟩

private lemma stepMatrixM_preserves_stieltjesTailPt {m : ℝ} (hm : 0 < m) {w : ℂ} (hw : 0 < w.im)
    {u : OnePoint ℂ} (hu : IsStieltjesTailPt w u) (hu0 : u ≠ ((0 : ℂ) : OnePoint ℂ)) :
    ∃ z : ℂ, mobiusAct (stepMatrixM (Polynomial.C m) w) u = ↑z ∧
      0 < z.im ∧ 0 ≤ (w * z).im := by
  have hu_closed : InClosedUHPOrInfty u := by
    rcases hu with rfl | ⟨z, rfl, hzim, _⟩
    · exact inClosedUHPOrInfty_infty
    · exact (inClosedUHPOrInfty_coe_iff z).mpr hzim
  obtain ⟨z, hz_eq, hzim, _⟩ := stepMatrixM_const_maps_to_openUHP_disc hm hw hu_closed hu0
  refine ⟨z, hz_eq, hzim, ?_⟩
  rw [mobiusAct_stepMatrixM] at hz_eq
  have haeval : Polynomial.aeval w (Polynomial.C m) = (m : ℂ) := by simp
  rw [haeval] at hz_eq
  have hwne : w ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_im] at hw; exact lt_irrefl 0 hw
  rcases hu with rfl | ⟨v, rfl, hvim, hwvim⟩
  · rw [onePointInv_infty, onePointAdd_coe, add_zero] at hz_eq
    have hne : -w * (m : ℂ) ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr hwne) (Complex.ofReal_ne_zero.mpr hm.ne')
    rw [onePointInv_coe_of_ne_zero hne, OnePoint.coe_eq_coe] at hz_eq
    rw [← hz_eq]
    have hmul : w * (-w * (m : ℂ))⁻¹ = ((-(m⁻¹) : ℝ) : ℂ) := by
      rw [Complex.ofReal_neg, Complex.ofReal_inv]
      field_simp [hwne, hm.ne']
    rw [hmul, Complex.ofReal_im]
  · have hv0 : v ≠ 0 := fun hv0' ↦ hu0 (by simp [hv0'])
    rw [onePointInv_coe_of_ne_zero hv0, onePointAdd_coe] at hz_eq
    set ξ : ℂ := -w * (m : ℂ) + v⁻¹
    have hξim : ξ.im ≤ -(m * w.im) := by
      have him_v : v⁻¹.im ≤ 0 := by
        rw [Complex.inv_im]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hvim) (Complex.normSq_nonneg v)
      have him_wm : (-w * (m : ℂ)).im = -(m * w.im) := by
        rw [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im]
        ring
      linarith [Complex.add_im (-w * (m : ℂ)) v⁻¹]
    have hξne : ξ ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_im] at hξim; linarith [mul_pos hm hw]
    rw [onePointInv_coe_of_ne_zero hξne, OnePoint.coe_eq_coe] at hz_eq
    have hden : -(m : ℂ) + (w * v)⁻¹ ≠ 0 := by
      intro h0
      apply hξne
      have hmul_w : w * (-(m : ℂ) + (w * v)⁻¹) = ξ := by
        dsimp only [ξ]; field_simp [hwne, hv0]
      rw [h0, mul_zero] at hmul_w
      exact hmul_w.symm
    have hwz : w * z = (-(m : ℂ) + (w * v)⁻¹)⁻¹ := by
      rw [← hz_eq]
      have hmul_w : w * (-(m : ℂ) + (w * v)⁻¹) = ξ := by
        dsimp only [ξ]; field_simp [hwne, hv0]
      exact (inv_eq_of_mul_eq_one_right (by
        calc
          (-(m : ℂ) + (w * v)⁻¹) * (w * ξ⁻¹) = (w * (-(m : ℂ) + (w * v)⁻¹)) * ξ⁻¹ := by ring
          _ = ξ * ξ⁻¹ := by rw [hmul_w]
          _ = 1 := mul_inv_cancel₀ hξne)).symm
    rw [hwz, Complex.inv_im]
    have him_den : (-(m : ℂ) + (w * v)⁻¹).im ≤ 0 := by
      rw [Complex.add_im, Complex.neg_im, Complex.ofReal_im, neg_zero, zero_add, Complex.inv_im]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hwvim) (Complex.normSq_nonneg _)
    exact div_nonneg (neg_nonneg.mpr him_den) (Complex.normSq_nonneg _)

private lemma mobiusAct_stepM_stepL_stieltjes {m l : ℝ} (hm : 0 < m) (hl : 0 < l) {w : ℂ}
    (hw : 0 < w.im) {u : OnePoint ℂ} (hu : IsStieltjesTailPt w u) :
    ∃ z : ℂ,
      mobiusAct (stepMatrixM (Polynomial.C m) w * stepMatrixL (Polynomial.C l) w) u = ↑z ∧
        0 < z.im ∧ 0 ≤ (w * z).im := by
  rw [mobiusAct_mul (by simp)]
  obtain ⟨hL, hL0⟩ := stepMatrixL_preserves_stieltjesTailPt hl hw hu
  exact stepMatrixM_preserves_stieltjesTailPt hm hw hL hL0

private lemma resolventMatrix_even_stieltjes_pos {mConst lConst : ℕ → ℝ}
    (hpos : ∀ j ≥ 1, 0 < mConst j ∧ 0 < lConst j) {w : ℂ} (hw : 0 < w.im)
    {N : ℕ} (hN : 1 ≤ N) {u : OnePoint ℂ} (hu : IsStieltjesTailPt w u) :
    ∃ z : ℂ, mobiusAct (resolventMatrix (fun r ↦ Polynomial.C (mConst r))
        (fun r ↦ Polynomial.C (lConst r)) (2 * N) w) u = ↑z ∧
      0 < z.im ∧ 0 ≤ (w * z).im := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
  clear hN
  induction k generalizing u mConst lConst hpos with
  | zero =>
    rw [show 2 * (0 + 1) = 2 * 0 + 2 by rfl, resolventMatrix_two_mul_add_two,
      resolventMatrix_two_mul_add_one, resolventMatrix_zero, one_mul]
    exact mobiusAct_stepM_stepL_stieltjes (hpos 1 le_rfl).1 (hpos 1 le_rfl).2 hw hu
  | succ k ih =>
    rw [show k + 1 + 1 = (k + 1) + 1 by rfl, resolventMatrix_even_succ_shift,
      mobiusAct_mul (by simp)]
    have hpos_sh : ∀ j ≥ 1, 0 < mConst (j + 1) ∧ 0 < lConst (j + 1) :=
      fun j hj ↦ hpos (j + 1) (by omega)
    obtain ⟨ζ, hζ_eq, hζim, hwζim⟩ := ih hpos_sh hu
    rw [hζ_eq]
    exact mobiusAct_stepM_stepL_stieltjes (hpos 1 le_rfl).1 (hpos 1 le_rfl).2 hw
      (Or.inr ⟨ζ, rfl, hζim.le, hwζim⟩)

private lemma resolventMatrix_odd_stieltjes_pos {mConst lConst : ℕ → ℝ}
    (hpos : ∀ j ≥ 1, 0 < mConst j ∧ 0 < lConst j) {w : ℂ} (hw : 0 < w.im)
    {N : ℕ} (hN : 1 ≤ N) :
    ∃ z : ℂ, mobiusAct (resolventMatrix (fun r ↦ Polynomial.C (mConst r))
        (fun r ↦ Polynomial.C (lConst r)) (2 * N - 1) w) ∞ = ↑z ∧
      0 < z.im ∧ 0 ≤ (w * z).im := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
  clear hN
  induction k generalizing mConst lConst hpos with
  | zero =>
    rw [show 2 * (0 + 1) - 1 = 2 * 0 + 1 by rfl, resolventMatrix_two_mul_add_one,
      resolventMatrix_zero, one_mul]
    exact stepMatrixM_preserves_stieltjesTailPt (hpos 1 le_rfl).1 hw (Or.inl rfl) (by simp)
  | succ k ih =>
    have hidx1 : 2 * (k + 1 + 1) - 1 = 2 * (k + 1) + 1 := by omega
    have hidx2 : 2 * k + 1 = 2 * (k + 1) - 1 := by omega
    rw [hidx1, resolventMatrix_odd_succ_shift, mobiusAct_mul (by simp)]
    have hpos_sh : ∀ j ≥ 1, 0 < mConst (j + 1) ∧ 0 < lConst (j + 1) :=
      fun j hj ↦ hpos (j + 1) (by omega)
    obtain ⟨ζ, hζ_eq, hζim, hwζim⟩ := ih hpos_sh
    rw [← hidx2] at hζ_eq
    rw [hζ_eq]
    exact mobiusAct_stepM_stepL_stieltjes (hpos 1 le_rfl).1 (hpos 1 le_rfl).2 hw
      (Or.inr ⟨ζ, rfl, hζim.le, hwζim⟩)

private lemma aeval_conj_real_poly (P : ℝ[X]) (w : ℂ) :
    Polynomial.aeval (conj w) P = conj (Polynomial.aeval w P) :=
  Polynomial.aeval_algHom_apply Complex.conjAe w P

private lemma aeval_ofReal_poly (P : ℝ[X]) (x : ℝ) :
    Polynomial.aeval (x : ℂ) P = ((Polynomial.eval x P : ℝ) : ℂ) := by
  simpa [Polynomial.aeval_def] using Polynomial.aeval_algHom_apply Complex.ofRealAm x P

private lemma stieltjesPPlus_conj_ne_zero {P : ℝ[X]} {w : ℂ}
    (hpos : ∀ z : ℂ, 0 < z.im → Polynomial.aeval z P ≠ 0) (hw : w.im < 0) :
    Polynomial.aeval w P ≠ 0 := by
  have hcw : 0 < (conj w).im := by simp [hw]
  have h1 := hpos (conj w) hcw
  rw [aeval_conj_real_poly P w] at h1
  exact fun h0 ↦ h1 (by simp [h0])

private lemma tendsto_aeval_div_pow_atTop {α : Type*} {ℱ : Filter α} {w : α → ℂ}
    (hw : Tendsto (fun x ↦ ‖w x‖) ℱ atTop) (R : ℝ[X]) {m : ℕ} (hm : R.natDegree ≤ m) :
    Tendsto (fun x ↦ Polynomial.aeval (w x) R / w x ^ m) ℱ (𝓝 (R.coeff m : ℂ)) := by
  have hsplit : ∀ z : ℂ, z ≠ 0 →
      Polynomial.aeval z R / z ^ m =
        (R.coeff m : ℂ) + ∑ k ∈ Finset.range m, (R.coeff k : ℂ) / z ^ (m - k) := by
    intro z hz0
    rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hm), Finset.sum_range_succ,
      add_div, Finset.sum_div]
    simp only [Algebra.smul_def, Complex.coe_algebraMap]
    rw [mul_div_cancel_right₀ _ (pow_ne_zero m hz0), add_comm]
    refine congrArg ((R.coeff m : ℂ) + ·) (Finset.sum_congr rfl fun k hk ↦ ?_)
    have hkm : k < m := Finset.mem_range.mp hk
    have hpow : z ^ m = z ^ k * z ^ (m - k) := by rw [← pow_add, Nat.add_sub_cancel' hkm.le]
    rw [hpow]
    field_simp [pow_ne_zero k hz0, pow_ne_zero (m - k) hz0]
  have hsum0 : Tendsto (fun x ↦
      ∑ k ∈ Finset.range m, (R.coeff k : ℂ) / w x ^ (m - k)) ℱ (𝓝 0) := by
    rw [show (0 : ℂ) = ∑ _ ∈ Finset.range m, (0 : ℂ) by simp]
    refine tendsto_finsetSum _ fun k hk ↦ ?_
    have hmk : 1 ≤ m - k := Nat.sub_pos_of_lt (Finset.mem_range.mp hk)
    have hpow0 : Tendsto (fun x ↦ ‖w x‖⁻¹ ^ (m - k)) ℱ (𝓝 (0 ^ (m - k))) :=
      (tendsto_inv_atTop_zero.comp hw).pow (m - k)
    rw [zero_pow (by omega)] at hpow0
    have hnorm : Tendsto (fun x ↦ ‖(R.coeff k : ℂ) / w x ^ (m - k)‖) ℱ (𝓝 0) := by
      simpa [norm_div, Complex.norm_real, norm_pow, div_eq_mul_inv, inv_pow] using
        hpow0.const_mul ‖(R.coeff k : ℂ)‖
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  have hlim : Tendsto (fun x ↦
      (R.coeff m : ℂ) + ∑ k ∈ Finset.range m, (R.coeff k : ℂ) / w x ^ (m - k)) ℱ
      (𝓝 (R.coeff m : ℂ)) := by simpa using tendsto_const_nhds.add hsum0
  refine hlim.congr' ?_
  filter_upwards [hw.eventually (eventually_ge_atTop (1 : ℝ))] with x hx1
  have hwx : w x ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hx1; linarith
  exact (hsplit (w x) hwx).symm

private lemma tendsto_mul_aeval_div_of_natDegree_lt {α : Type*} {ℱ : Filter α} {w : α → ℂ}
    (hw : Tendsto (fun x ↦ ‖w x‖) ℱ atTop) {P Q : ℝ[X]} (hP1 : 1 ≤ P.natDegree)
    (hQP : Q.natDegree < P.natDegree) :
    ∃ L : ℂ, Tendsto (fun x ↦ w x * (Polynomial.aeval (w x) Q / Polynomial.aeval (w x) P)) ℱ
      (𝓝 L) := by
  let d := P.natDegree
  have hPne : P ≠ 0 := fun h0 ↦ by simp [h0] at hP1
  have hlc : (P.leadingCoeff : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hPne)
  have hP_lim : Tendsto (fun x ↦ Polynomial.aeval (w x) P / w x ^ d) ℱ
      (𝓝 (P.leadingCoeff : ℂ)) := by
    rw [Polynomial.leadingCoeff]
    exact tendsto_aeval_div_pow_atTop hw P le_rfl
  have hQ_lim : Tendsto (fun x ↦ Polynomial.aeval (w x) Q / w x ^ (d - 1)) ℱ
      (𝓝 (Q.coeff (d - 1) : ℂ)) :=
    tendsto_aeval_div_pow_atTop hw Q (by omega)
  refine ⟨(Q.coeff (d - 1) : ℂ) / (P.leadingCoeff : ℂ), ?_⟩
  refine (hQ_lim.div hP_lim hlc).congr' ?_
  filter_upwards [hw.eventually (eventually_ge_atTop (1 : ℝ))] with x hx1
  have hwx : w x ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hx1; linarith
  have hd : d = (d - 1) + 1 := (Nat.sub_add_cancel hP1).symm
  have hpow_d : w x ^ d = w x ^ (d - 1) * w x := by
    conv_lhs => rw [hd, pow_succ]
  rw [Pi.div_apply, div_div_div_eq]
  calc
    Polynomial.aeval (w x) Q * w x ^ d / (w x ^ (d - 1) * Polynomial.aeval (w x) P) =
        (w x ^ (d - 1) * (w x * Polynomial.aeval (w x) Q)) /
          (w x ^ (d - 1) * Polynomial.aeval (w x) P) := by
      congr 1; rw [hpow_d]; ring
    _ = w x * (Polynomial.aeval (w x) Q / Polynomial.aeval (w x) P) := by
      rw [mul_div_mul_left _ _ (pow_ne_zero _ hwx), mul_div_assoc]

/-- If `RepresentsKacKreinStieltjes γ ν V` and `y * (V (I * y)).im` is bounded on `ℕ`, then `ν`
is a finite measure. -/
theorem isFiniteMeasure_of_representsKacKreinStieltjes_of_mul_im_le {γ : ℝ}
    {ν : Measure ℝ≥0} {V : ℂ → ℂ} (hrep : TauCeti.RepresentsKacKreinStieltjes γ ν V)
    {B : ℝ} (hB : ∀ n : ℕ, ((n : ℝ) + 1) * (V (I * ((n : ℂ) + 1))).im ≤ B) :
    IsFiniteMeasure ν := by
  let f : ℕ → ℝ≥0 → ℝ≥0∞ := fun n t ↦
    ENNReal.ofReal (((n : ℝ) + 1) ^ 2 / ((t : ℝ) ^ 2 + ((n : ℝ) + 1) ^ 2))
  have hf_meas : ∀ n : ℕ, AEMeasurable (f n) ν := fun n ↦ by
    have hcont : Continuous fun t : ℝ≥0 ↦
        ((n : ℝ) + 1) ^ 2 / ((t : ℝ) ^ 2 + ((n : ℝ) + 1) ^ 2) :=
      continuous_const.div (NNReal.continuous_coe.pow 2 |>.add continuous_const) fun t ↦ by
        have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        positivity
    exact (ENNReal.continuous_ofReal.comp hcont).aemeasurable
  have hf_mono : ∀ᵐ t ∂ν, Monotone fun n ↦ f n t := by
    refine Eventually.of_forall fun t n m hnm ↦ ENNReal.ofReal_le_ofReal ?_
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hle : (n : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hnm 1
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq : ((n : ℝ) + 1) ^ 2 ≤ ((m : ℝ) + 1) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (t : ℝ)]
  have hf_tend : ∀ᵐ t ∂ν, Tendsto (fun n ↦ f n t) atTop (𝓝 (1 : ℝ≥0∞)) := by
    refine Eventually.of_forall fun t ↦ ?_
    have h_ratio : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2 / ((t : ℝ) ^ 2 + ((n : ℝ) + 1) ^ 2))
        atTop (𝓝 1) := by
      have hsq_atTop : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2) atTop atTop :=
        (Filter.tendsto_pow_atTop (by omega : 2 ≠ 0)).comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h1 : Tendsto (fun n : ℕ ↦ (1 + (t : ℝ) ^ 2 / ((n : ℝ) + 1) ^ 2)⁻¹) atTop
          (𝓝 (1 + 0)⁻¹) :=
        Tendsto.inv₀ (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hsq_atTop))
          (by norm_num)
      simp only [add_zero, inv_one] at h1
      refine h1.congr fun n ↦ ?_
      have hn : ((n : ℝ) + 1) ^ 2 ≠ 0 := by positivity
      field_simp [hn]
      ring
    have hcomp := (ENNReal.continuous_ofReal.tendsto 1).comp h_ratio
    simpa [f, Function.comp_def] using hcomp
  have htend_int : Tendsto (fun n ↦ ∫⁻ t : ℝ≥0, f n t ∂ν) atTop
      (𝓝 (∫⁻ _ : ℝ≥0, (1 : ℝ≥0∞) ∂ν)) :=
    MeasureTheory.lintegral_tendsto_of_tendsto_of_monotone hf_meas hf_mono hf_tend
  have hle_B : ∀ n : ℕ, ∫⁻ t : ℝ≥0, f n t ∂ν ≤ ENNReal.ofReal B := fun n ↦ by
    have hy : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have him := hrep.mul_im_I_mul_eq hy
    have hmul_eq : I * (((n : ℝ) + 1 : ℝ) : ℂ) = I * ((n : ℂ) + 1) := by push_cast; ring
    rw [hmul_eq] at him
    have h_int : Integrable (fun t : ℝ≥0 ↦ ((n : ℝ) + 1) ^ 2 / ((t : ℝ) ^ 2 + ((n : ℝ) + 1) ^ 2))
        ν := by
      have hint_w := hrep.integrable_weight
      have hcont : Continuous (fun t : ℝ≥0 ↦
          ((n : ℝ) + 1) ^ 2 / ((t : ℝ) ^ 2 + ((n : ℝ) + 1) ^ 2)) :=
        continuous_const.div (NNReal.continuous_coe.pow 2 |>.add continuous_const) fun _ ↦ by
          positivity
      refine (hint_w.const_mul (((n : ℝ) + 1) ^ 2 + ((n : ℝ) + 1))).mono'
        hcont.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity), TauCeti.stieltjesWeight_apply, ← div_eq_mul_inv,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have h1y : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have h1y2 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
      have hy_le : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 + ((n : ℝ) + 1) := by linarith
      have hy_sq : ((n : ℝ) + 1) ^ 2 ≤ (t : ℝ) ^ 2 + ((n : ℝ) + 1) ^ 2 := by
        nlinarith [sq_nonneg (t : ℝ)]
      rcases le_or_gt (t : ℝ) 1 with ht1 | ht1
      · have h1t : (1 : ℝ) + (t : ℝ) ≤ ((n : ℝ) + 1) + 1 := by linarith
        calc
          ((n : ℝ) + 1) ^ 2 * (1 + (t : ℝ)) ≤ ((n : ℝ) + 1) ^ 2 * (((n : ℝ) + 1) + 1) :=
            mul_le_mul_of_nonneg_left h1t (by positivity)
          _ = ((n : ℝ) + 1) * (((n : ℝ) + 1) ^ 2 + ((n : ℝ) + 1)) := by ring
          _ ≤ ((n : ℝ) + 1) ^ 2 * (((n : ℝ) + 1) ^ 2 + ((n : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
          _ ≤ ((t : ℝ) ^ 2 + ((n : ℝ) + 1) ^ 2) * (((n : ℝ) + 1) ^ 2 + ((n : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right hy_sq (by positivity)
          _ = (((n : ℝ) + 1) ^ 2 + ((n : ℝ) + 1)) * ((t : ℝ) ^ 2 + ((n : ℝ) + 1) ^ 2) := by ring
      · have h1t : 1 + (t : ℝ) ≤ (t : ℝ) ^ 2 + ((n : ℝ) + 1) ^ 2 := by nlinarith
        exact mul_le_mul hy_le h1t (by positivity) (by positivity)
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal h_int
      (Eventually.of_forall fun _ ↦ by positivity), ← him]
    exact ENNReal.ofReal_le_ofReal (hB n)
  have huniv_le : ν univ ≤ ENNReal.ofReal B := by
    simpa using le_of_tendsto htend_int (Eventually.of_forall hle_B)
  exact ⟨lt_of_le_of_lt huniv_le ENNReal.ofReal_lt_top⟩

/-- Nonvanishing of constant-atom Stieltjes denominators $P_k^+$ on `TauCeti.extNonnegReals`,
Kac–Krein Stieltjes class membership, differentiability, conjugation symmetry, and finite `γ = 0`
representing measures for constant-atom even and odd convergents. -/
theorem stieltjesPlus_const_extNonnegReals {mConst lConst : ℕ → ℝ}
    (hpos : ∀ j ≥ 1, 0 < mConst j ∧ 0 < lConst j) {N : ℕ} (hN : 1 ≤ N) :
    let m := fun r ↦ Polynomial.C (mConst r)
    let l := fun r ↦ Polynomial.C (lConst r)
    let fEven : ℂ → ℂ := fun w ↦
      Polynomial.aeval w (stieltjesQPlus m l (2 * N)) /
        Polynomial.aeval w (stieltjesPPlus m l (2 * N))
    let fOdd : ℂ → ℂ := fun w ↦
      Polynomial.aeval w (stieltjesQPlus m l (2 * N - 1)) /
        Polynomial.aeval w (stieltjesPPlus m l (2 * N - 1))
    (∀ w ∈ TauCeti.extNonnegReals, Polynomial.aeval w (stieltjesPPlus m l (2 * N)) ≠ 0) ∧
      (∀ w ∈ TauCeti.extNonnegReals, Polynomial.aeval w (stieltjesPPlus m l (2 * N - 1)) ≠ 0) ∧
      TauCeti.IsKacKreinStieltjes fEven ∧
      TauCeti.IsKacKreinStieltjes fOdd ∧
      DifferentiableOn ℂ fEven TauCeti.extNonnegReals ∧
      DifferentiableOn ℂ fOdd TauCeti.extNonnegReals ∧
      (∀ z : ℂ, fEven (conj z) = conj (fEven z)) ∧
      (∀ z : ℂ, fOdd (conj z) = conj (fOdd z)) ∧
      (∃ ν : Measure ℝ≥0, IsFiniteMeasure ν ∧ TauCeti.RepresentsKacKreinStieltjes 0 ν fEven) ∧
      (∃ ν : Measure ℝ≥0, IsFiniteMeasure ν ∧ TauCeti.RepresentsKacKreinStieltjes 0 ν fOdd) := by
  intro m l fEven fOdd
  have hml : ∀ j ≥ 1, mConst j ≠ 0 ∧ lConst j ≠ 0 := fun j hj ↦
    ⟨(hpos j hj).1.ne', (hpos j hj).2.ne'⟩
  have hdeg := stieltjesPlus_const_natDegree hml
  have hPev_uhp : ∀ z : ℂ, 0 < z.im →
      Polynomial.aeval z (stieltjesPPlus m l (2 * N)) ≠ 0 := fun z hz h0 ↦ by
    obtain ⟨ζ, hζ, _⟩ := resolventMatrix_even_stieltjes_pos hpos hz hN
      (Or.inr ⟨0, rfl, le_rfl, by simp⟩)
    rw [resolventMatrix_even m l hN z, mobiusAct_coe_of_eq_zero (by simpa using h0)] at hζ
    exact OnePoint.infty_ne_coe ζ hζ
  have hPodd_uhp : ∀ z : ℂ, 0 < z.im →
      Polynomial.aeval z (stieltjesPPlus m l (2 * N - 1)) ≠ 0 := fun z hz h0 ↦ by
    obtain ⟨ζ, hζ, _⟩ := resolventMatrix_odd_stieltjes_pos hpos hz hN
    rw [resolventMatrix_odd m l hN z, mobiusAct_infty_of_eq_zero (by simpa using h0)] at hζ
    exact OnePoint.infty_ne_coe ζ hζ
  have hPev_ne : ∀ w ∈ TauCeti.extNonnegReals,
      Polynomial.aeval w (stieltjesPPlus m l (2 * N)) ≠ 0 := fun w hw ↦ by
    rcases TauCeti.mem_extNonnegReals_iff.mp hw with hre | him
    · by_cases him0 : w.im = 0
      · have hx : 0 < -w.re := neg_pos.mpr hre
        have hw_eq : w = ((-(-w.re) : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him0])
        have hpos_val := (stieltjesPPlus_eval_neg_pos hpos hx).1 N
        rw [hw_eq, aeval_ofReal_poly]
        intro h0
        have hre0 := congrArg Complex.re h0
        rw [Complex.ofReal_re, Complex.zero_re] at hre0
        linarith
      · exact (lt_or_gt_of_ne him0).elim (stieltjesPPlus_conj_ne_zero hPev_uhp) (hPev_uhp w)
    · exact (lt_or_gt_of_ne him).elim (stieltjesPPlus_conj_ne_zero hPev_uhp) (hPev_uhp w)
  have hPodd_ne : ∀ w ∈ TauCeti.extNonnegReals,
      Polynomial.aeval w (stieltjesPPlus m l (2 * N - 1)) ≠ 0 := fun w hw ↦ by
    rcases TauCeti.mem_extNonnegReals_iff.mp hw with hre | him
    · by_cases him0 : w.im = 0
      · have hx : 0 < -w.re := neg_pos.mpr hre
        have hw_eq : w = ((-(-w.re) : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him0])
        have hpos_val := (stieltjesPPlus_eval_neg_pos hpos hx).2 N hN
        rw [hw_eq, aeval_ofReal_poly]
        intro h0
        have hre0 := congrArg Complex.re h0
        rw [Complex.ofReal_re, Complex.zero_re] at hre0
        linarith
      · exact (lt_or_gt_of_ne him0).elim (stieltjesPPlus_conj_ne_zero hPodd_uhp) (hPodd_uhp w)
    · exact (lt_or_gt_of_ne him).elim (stieltjesPPlus_conj_ne_zero hPodd_uhp) (hPodd_uhp w)
  have hdiff_poly : ∀ P : ℝ[X], Differentiable ℂ (fun z : ℂ ↦ Polynomial.aeval z P) := fun P ↦ by
    simp_rw [Polynomial.aeval_eq_sum_range, Algebra.smul_def, Complex.coe_algebraMap]
    fun_prop
  have hdiff_of : ∀ (P Q : ℝ[X]), (∀ w ∈ TauCeti.extNonnegReals, Polynomial.aeval w P ≠ 0) →
      DifferentiableOn ℂ (fun w ↦ Polynomial.aeval w Q / Polynomial.aeval w P)
        TauCeti.extNonnegReals := fun P Q hP_ne w hw ↦
    ((hdiff_poly Q w).div (hdiff_poly P w) (hP_ne w hw)).differentiableWithinAt
  have hconj_of : ∀ (P Q : ℝ[X]) (z : ℂ),
      Polynomial.aeval (conj z) Q / Polynomial.aeval (conj z) P =
        conj (Polynomial.aeval z Q / Polynomial.aeval z P) := fun P Q z ↦ by
    rw [map_div₀, aeval_conj_real_poly, aeval_conj_real_poly]
  have hkk : ∀ (P Q : ℝ[X]) (hP_ne : ∀ w ∈ TauCeti.extNonnegReals, Polynomial.aeval w P ≠ 0)
      (hUHP : ∀ z : ℂ, 0 < z.im →
        0 ≤ (Polynomial.aeval z Q / Polynomial.aeval z P).im ∧
          0 ≤ (z * (Polynomial.aeval z Q / Polynomial.aeval z P)).im),
      TauCeti.IsKacKreinStieltjes (fun w ↦ Polynomial.aeval w Q / Polynomial.aeval w P) := by
    intro P Q hP_ne hUHP
    let f : ℂ → ℂ := fun w ↦ Polynomial.aeval w Q / Polynomial.aeval w P
    have hf_ana : AnalyticOnNhd ℂ f TauCeti.extNonnegReals :=
      (hdiff_of P Q hP_ne).analyticOnNhd TauCeti.isOpen_extNonnegReals
    refine TauCeti.isKacKreinStieltjes_iff.mpr ⟨TauCeti.isHerglotzNevanlinna_iff.mpr
      ⟨hf_ana.mono fun _ hz ↦ TauCeti.mem_extNonnegReals_of_im_ne_zero hz,
       fun z _ ↦ hconj_of P Q z, fun z hz ↦ (hUHP z hz).1⟩, hf_ana, fun z hz ↦ ?_⟩
    rcases lt_or_gt_of_ne hz with hneg | hpos_im
    · have hcw : 0 < (conj z).im := by simp [hneg]
      have hpos_num := (hUHP (conj z) hcw).2
      have hcw_eq : (conj z * f (conj z)).im = -(z * f z).im := by
        dsimp only [f]; rw [hconj_of P Q z, ← map_mul, Complex.conj_im]
      rw [hcw_eq] at hpos_num
      exact div_nonneg_of_nonpos (by linarith) hneg.le
    · exact div_nonneg (hUHP z hpos_im).2 hpos_im.le
  have hkk_ev : TauCeti.IsKacKreinStieltjes fEven :=
    hkk _ _ hPev_ne fun z hz ↦ by
      obtain ⟨ζ, hζ, hζim, hwζim⟩ := resolventMatrix_even_stieltjes_pos hpos hz hN
        (Or.inr ⟨0, rfl, le_rfl, by simp⟩)
      rw [resolventMatrix_even m l hN z, mobiusAct_coe_eq_div (by simpa using hPev_uhp z hz),
        OnePoint.coe_eq_coe] at hζ
      have hev_eq : Polynomial.aeval z (stieltjesQPlus m l (2 * N)) /
          Polynomial.aeval z (stieltjesPPlus m l (2 * N)) = ζ := by
        simpa using hζ
      rw [hev_eq]; exact ⟨hζim.le, hwζim⟩
  have hkk_odd : TauCeti.IsKacKreinStieltjes fOdd :=
    hkk _ _ hPodd_ne fun z hz ↦ by
      obtain ⟨ζ, hζ, hζim, hwζim⟩ := resolventMatrix_odd_stieltjes_pos hpos hz hN
      rw [resolventMatrix_odd m l hN z, mobiusAct_infty_eq_div (by simpa using hPodd_uhp z hz),
        OnePoint.coe_eq_coe] at hζ
      have hodd_eq : Polynomial.aeval z (stieltjesQPlus m l (2 * N - 1)) /
          Polynomial.aeval z (stieltjesPPlus m l (2 * N - 1)) = ζ := by
        simpa using hζ
      rw [hodd_eq]; exact ⟨hζim.le, hwζim⟩
  have hrep_of : ∀ (P Q : ℝ[X]) (hP1 : 1 ≤ P.natDegree) (hQP : Q.natDegree < P.natDegree)
      (hkk_f : TauCeti.IsKacKreinStieltjes (fun w ↦ Polynomial.aeval w Q / Polynomial.aeval w P)),
      ∃ ν : Measure ℝ≥0, IsFiniteMeasure ν ∧
        TauCeti.RepresentsKacKreinStieltjes 0 ν
          (fun w ↦ Polynomial.aeval w Q / Polynomial.aeval w P) := by
    intro P Q hP1 hQP hkk_f
    obtain ⟨γ, ν, hrep⟩ :=
      TauCeti.isKacKreinStieltjes_iff_exists_representsKacKreinStieltjes.mp hkk_f
    have hnorm_atBot : Tendsto (fun x : ℝ ↦ ‖(-x : ℂ)‖) atTop atTop :=
      tendsto_atTop_mono (fun x ↦ by simp [le_abs_self x]) tendsto_id
    obtain ⟨L_atBot, hL_atBot⟩ := tendsto_mul_aeval_div_of_natDegree_lt hnorm_atBot hP1 hQP
    have hf_atBot : Tendsto (fun x : ℝ ↦
        (Polynomial.aeval (-x : ℂ) Q / Polynomial.aeval (-x : ℂ) P).re) atTop (𝓝 0) := by
      have hinv0 : Tendsto (fun x : ℝ ↦ (-x : ℂ)⁻¹) atTop (𝓝 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
        simpa [Function.comp_def] using tendsto_inv_atTop_zero.comp hnorm_atBot
      have hmul0 : Tendsto (fun x : ℝ ↦ (-x : ℂ)⁻¹ *
          ((-x : ℂ) * (Polynomial.aeval (-x : ℂ) Q / Polynomial.aeval (-x : ℂ) P))) atTop
          (𝓝 (0 * L_atBot)) := hinv0.mul hL_atBot
      rw [zero_mul] at hmul0
      have hre0 : Tendsto (fun x : ℝ ↦ ((-x : ℂ)⁻¹ *
          ((-x : ℂ) * (Polynomial.aeval (-x : ℂ) Q / Polynomial.aeval (-x : ℂ) P))).re) atTop
          (𝓝 (0 : ℂ).re) := (Complex.continuous_re.tendsto 0).comp hmul0
      rw [Complex.zero_re] at hre0
      refine hre0.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hx0 : (-x : ℂ) ≠ 0 := by simp [hx.ne']
      rw [← mul_assoc, inv_mul_cancel₀ hx0, one_mul]
    have hf_atTop : Tendsto (fun x : ℝ ↦
        (Polynomial.aeval (x : ℂ) Q / Polynomial.aeval (x : ℂ) P).re) atBot (𝓝 γ) :=
      hrep.tendsto_re_atBot
    have hf_atBot' : Tendsto (fun x : ℝ ↦
        (Polynomial.aeval (x : ℂ) Q / Polynomial.aeval (x : ℂ) P).re) atBot (𝓝 0) := by
      simpa [Function.comp_def] using hf_atBot.comp tendsto_neg_atBot_atTop
    have hγ0 : γ = 0 := tendsto_nhds_unique hf_atTop hf_atBot'
    subst hγ0
    have hnorm_Iy : Tendsto (fun n : ℕ ↦ ‖I * ((n : ℂ) + 1)‖) atTop atTop := by
      have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      refine h1.congr fun n ↦ ?_
      rw [norm_mul, norm_I, one_mul, ← Complex.ofReal_one, ← Complex.ofReal_natCast,
        ← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    obtain ⟨L_Iy, hL_Iy⟩ := tendsto_mul_aeval_div_of_natDegree_lt hnorm_Iy hP1 hQP
    have him_tend : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) *
        (Polynomial.aeval (I * ((n : ℂ) + 1)) Q /
          Polynomial.aeval (I * ((n : ℂ) + 1)) P).im) atTop (𝓝 (-L_Iy).re) := by
      have h1 : Tendsto (fun n : ℕ ↦ (-(I * ((n : ℂ) + 1) *
          (Polynomial.aeval (I * ((n : ℂ) + 1)) Q /
            Polynomial.aeval (I * ((n : ℂ) + 1)) P))).re) atTop (𝓝 (-L_Iy).re) :=
        (Complex.continuous_re.tendsto (-L_Iy)).comp hL_Iy.neg
      refine h1.congr fun n ↦ ?_
      set ζ : ℂ := Polynomial.aeval (I * ((n : ℂ) + 1)) Q /
        Polynomial.aeval (I * ((n : ℂ) + 1)) P
      have hcast : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.neg_re, mul_assoc, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul,
        one_mul, zero_sub, neg_neg, Complex.im_ofReal_mul]
    obtain ⟨B, hB⟩ := him_tend.bddAbove_range
    exact ⟨ν, isFiniteMeasure_of_representsKacKreinStieltjes_of_mul_im_le hrep fun n ↦ hB ⟨n, rfl⟩,
      hrep⟩
  exact ⟨hPev_ne, hPodd_ne, hkk_ev, hkk_odd, hdiff_of _ _ hPev_ne, hdiff_of _ _ hPodd_ne,
    hconj_of _ _, hconj_of _ _,
    hrep_of _ _ (by rw [(hdeg.1 N).1]; exact hN) (by rw [(hdeg.1 N).1]; exact (hdeg.1 N).2.2 hN)
      hkk_ev,
    hrep_of _ _ (by rw [(hdeg.2 N hN).1]; exact hN)
      (by rw [(hdeg.2 N hN).1]; exact (hdeg.2 N hN).2.2) hkk_odd⟩

end KacKreinConvergents

/-! ### 2. Local Boundedness and Monotone-Convergence Moment Extraction -/

section MomentExtraction

/-- Uniform local boundedness on `TauCeti.extNonnegReals` for a family of `γ = 0` Stieltjes
transforms whose values at `-1` are uniformly bounded above. -/
theorem isLocallyBoundedOn_of_representsKacKreinStieltjes_neg_one_le {ι : Type*}
    (F : ι → ℂ → ℂ) (ν : ι → Measure ℝ≥0)
    (hrep : ∀ i, TauCeti.RepresentsKacKreinStieltjes 0 (ν i) (F i))
    {B : ℝ} (hB : ∀ i, (F i (-1)).re ≤ B) :
    TauCeti.IsLocallyBoundedOn F TauCeti.extNonnegReals := by
  rw [TauCeti.isLocallyBoundedOn_def]
  intro K hK_sub hK_comp
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · exact ⟨0, fun _ _ h ↦ False.elim h⟩
  obtain ⟨R₀, hR₀⟩ := hK_comp.isBounded.exists_norm_le
  set R : ℝ := max R₀ 1
  have hR1 : 1 ≤ R := le_max_right _ _
  have hR_le : ∀ z ∈ K, ‖z‖ ≤ R := fun z hz ↦ (hR₀ z hz).trans (le_max_left _ _)
  let S : Set (ℝ × ℂ) := Set.Icc 0 (2 * R) ×ˢ K
  have hS_comp : IsCompact S := isCompact_Icc.prod hK_comp
  obtain ⟨z₀, hz₀⟩ := hK_ne
  have hS_ne : S.Nonempty := ⟨(0, z₀), ⟨le_rfl, by linarith⟩, hz₀⟩
  have hcont : ContinuousOn (fun p : ℝ × ℂ ↦ ‖(p.1 : ℂ) - p.2‖) S :=
    ((Complex.continuous_ofReal.comp continuous_fst).sub continuous_snd).norm.continuousOn
  obtain ⟨p₀, hp₀, hp₀_min⟩ := hS_comp.exists_isMinOn hS_ne hcont
  set δ : ℝ := ‖(p₀.1 : ℂ) - p₀.2‖
  have hp₀_sub : (p₀.1 : ℂ) - p₀.2 ≠ 0 := by
    have ht0 : 0 ≤ p₀.1 := hp₀.1.1
    exact TauCeti.ofReal_sub_ne_zero_of_mem_extNonnegReals (hK_sub hp₀.2) ⟨p₀.1, ht0⟩
  have hδ_pos : 0 < δ := norm_pos_iff.mpr hp₀_sub
  set M : ℝ := max 3 ((2 * R + 1) / δ)
  have hM_nn : 0 ≤ M := le_trans (by norm_num) (le_max_left _ _)
  refine ⟨M * B, fun i z hz ↦ ?_⟩
  have hz_ext : z ∈ TauCeti.extNonnegReals := hK_sub hz
  have hFz_eq : F i z = ∫ t : ℝ≥0, (((t : ℝ) : ℂ) - z)⁻¹ ∂(ν i) := by
    simpa using (hrep i).eq_add_integral hz_ext
  have hker_int : Integrable (fun t : ℝ≥0 ↦ (((t : ℝ) : ℂ) - z)⁻¹) (ν i) :=
    TauCeti.integrable_sub_inv_of_mem_extNonnegReals (hrep i).integrable_weight hz_ext
  have hbound_t : ∀ t : ℝ≥0, ‖(((t : ℝ) : ℂ) - z)⁻¹‖ ≤ M * ((t : ℝ) + 1)⁻¹ := fun t ↦ by
    have htz_ne : ((t : ℝ) : ℂ) - z ≠ 0 :=
      TauCeti.ofReal_sub_ne_zero_of_mem_extNonnegReals hz_ext t
    have htz_pos : 0 < ‖((t : ℝ) : ℂ) - z‖ := norm_pos_iff.mpr htz_ne
    rw [norm_inv, ← div_eq_mul_inv, le_div_iff₀ (by linarith [t.coe_nonneg] : 0 < (t : ℝ) + 1),
      inv_mul_eq_div, div_le_iff₀ htz_pos]
    rcases le_or_gt (t : ℝ) (2 * R) with ht_le | ht_gt
    · have hmem : ((t : ℝ), z) ∈ S := ⟨⟨t.coe_nonneg, ht_le⟩, hz⟩
      have hδ_le : δ ≤ ‖((t : ℝ) : ℂ) - z‖ := hp₀_min hmem
      have hfrac : ((t : ℝ) + 1) / δ ≤ M :=
        (div_le_div_of_nonneg_right (by linarith) hδ_pos.le).trans (le_max_right _ _)
      calc
        (t : ℝ) + 1 = ((t : ℝ) + 1) / δ * δ := (div_mul_cancel₀ _ hδ_pos.ne').symm
        _ ≤ M * ‖((t : ℝ) : ℂ) - z‖ := mul_le_mul hfrac hδ_le hδ_pos.le hM_nn
    · have htri := norm_sub_norm_le ((t : ℝ) : ℂ) z
      rw [Complex.norm_real, Real.norm_of_nonneg t.coe_nonneg] at htri
      have hzR : ‖z‖ ≤ R := hR_le z hz
      have hhalf : (t : ℝ) / 2 ≤ ‖((t : ℝ) : ℂ) - z‖ := by linarith
      have h3M : (3 : ℝ) ≤ M := le_max_left _ _
      calc
        (t : ℝ) + 1 ≤ 3 * ((t : ℝ) / 2) := by linarith
        _ ≤ M * ‖((t : ℝ) : ℂ) - z‖ := mul_le_mul h3M hhalf (by linarith) hM_nn
  have hw_eq : (fun t : ℝ≥0 ↦ M * ((t : ℝ) + 1)⁻¹) = fun t ↦ M * TauCeti.stieltjesWeight t := by
    ext t; rw [TauCeti.stieltjesWeight_apply, add_comm]
  have hint_rhs : Integrable (fun t : ℝ≥0 ↦ M * ((t : ℝ) + 1)⁻¹) (ν i) := by
    rw [hw_eq]; exact (hrep i).integrable_weight.const_mul M
  have hnorm_le : ‖F i z‖ ≤ ∫ t : ℝ≥0, M * ((t : ℝ) + 1)⁻¹ ∂(ν i) := by
    rw [hFz_eq]
    refine (norm_integral_le_integral_norm _).trans ?_
    exact integral_mono hker_int.norm hint_rhs hbound_t
  have hneg1 : (F i (-1)).re = ∫ t : ℝ≥0, ((t : ℝ) + 1)⁻¹ ∂(ν i) := by
    simpa [sub_neg_eq_add] using (hrep i).re_ofReal_eq (by norm_num : (-1 : ℝ) < 0)
  calc
    ‖F i z‖ ≤ ∫ t : ℝ≥0, M * ((t : ℝ) + 1)⁻¹ ∂(ν i) := hnorm_le
    _ = M * (F i (-1)).re := by rw [integral_const_mul, ← hneg1]
    _ ≤ M * B := mul_le_mul_of_nonneg_left (hB i) hM_nn

private lemma invPowerPartialSum_below_ker_id (_s : ℕ → ℝ) (k : ℕ) {z : ℂ} (hz : z ≠ 0)
    (t : ℝ≥0) (hsub : ((t : ℝ) : ℂ) - z ≠ 0) :
    -(I * z) ^ 0 * 0 = 0 ∧
      z ^ k * ((((t : ℝ) : ℂ) - z)⁻¹ + ∑ j ∈ Finset.range k, ((t : ℝ) : ℂ) ^ j / z ^ (j + 1)) =
        ((t : ℝ) : ℂ) ^ k / (((t : ℝ) : ℂ) - z) := by
  refine ⟨by simp, ?_⟩
  set w : ℂ := ((t : ℝ) : ℂ) / z
  have h1w : 1 - w ≠ 0 := by
    dsimp only [w]
    intro h0
    apply hsub
    have := mul_eq_zero_of_right z h0
    field_simp [hz] at this ⊢
    linear_combination -this
  have hgeom : (1 - w)⁻¹ - ∑ j ∈ Finset.range k, w ^ j = w ^ k / (1 - w) := by
    rw [eq_div_iff h1w, sub_mul, inv_mul_cancel₀ h1w, geom_sum_mul_neg w k]; ring
  have hker : (((t : ℝ) : ℂ) - z)⁻¹ = -(1 / z) * (1 - w)⁻¹ := by
    rw [show ((t : ℝ) : ℂ) - z = -z * (1 - w) by dsimp only [w]; field_simp [hz]; ring, mul_inv]
    field_simp [hz]
  have hsum : (∑ j ∈ Finset.range k, ((t : ℝ) : ℂ) ^ j / z ^ (j + 1)) =
      (1 / z) * ∑ j ∈ Finset.range k, w ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [w]; rw [div_pow, pow_succ]; ring
  rw [hker, hsum, show -(1 / z) * (1 - w)⁻¹ + (1 / z) * ∑ j ∈ Finset.range k, w ^ j =
      -(1 / z) * ((1 - w)⁻¹ - ∑ j ∈ Finset.range k, w ^ j) by ring, hgeom]
  dsimp only [w]
  rw [div_pow, show ((t : ℝ) : ℂ) - z = -z * (1 - ((t : ℝ) : ℂ) / z) by field_simp [hz]; ring]
  field_simp [hz, h1w]

/-- **Monotone-convergence moment extraction along `I * y`**: given
`RepresentsKacKreinStieltjes 0 ν V`, all moments `< k` matching `s`, and convergence along
`n ↦ I * (n + 1)` of `(-(I * (n + 1)) ^ (k + 1) * (V (I * (n + 1)) - partialSum_{< k})).re` to
`s k`, the `k`-th moment is finite and equals `s k`. -/
theorem hasMoment_of_representsKacKreinStieltjes_of_tendsto_I_mul {ν : Measure ℝ≥0}
    {V : ℂ → ℂ} (hrep : TauCeti.RepresentsKacKreinStieltjes 0 ν V) {s : ℕ → ℝ} (k : ℕ)
    (hm : ∀ j < k, Integrable (fun t : ℝ≥0 ↦ (t : ℝ) ^ j) ν ∧ ∫ t : ℝ≥0, (t : ℝ) ^ j ∂ν = s j)
    (htend : Tendsto (fun n : ℕ ↦ (-(I * ((n : ℂ) + 1)) ^ (k + 1) *
      (V (I * ((n : ℂ) + 1)) -
        if k = 0 then 0 else invPowerPartialSum s (k - 1) (I * ((n : ℂ) + 1)))).re)
      atTop (𝓝 (s k))) :
    Integrable (fun t : ℝ≥0 ↦ (t : ℝ) ^ k) ν ∧ ∫ t : ℝ≥0, (t : ℝ) ^ k ∂ν = s k := by
  have hLHS : ∀ n : ℕ,
      (-(I * ((n : ℂ) + 1)) ^ (k + 1) *
        (V (I * ((n : ℂ) + 1)) -
          if k = 0 then 0 else invPowerPartialSum s (k - 1) (I * ((n : ℂ) + 1)))).re =
        ∫ t : ℝ≥0, (t : ℝ) ^ k * (((n : ℝ) + 1) ^ 2 / ((t : ℝ) ^ 2 + ((n : ℝ) + 1) ^ 2)) ∂ν ∧
      Integrable (fun t : ℝ≥0 ↦
        (t : ℝ) ^ k * (((n : ℝ) + 1) ^ 2 / ((t : ℝ) ^ 2 + ((n : ℝ) + 1) ^ 2))) ν := by
    intro n
    set y : ℝ := (n : ℝ) + 1
    have hy : 0 < y := by positivity
    set z : ℂ := I * (y : ℂ)
    have hzy : z = I * ((n : ℂ) + 1) := by dsimp [z, y]; push_cast; ring
    have hz_im : z.im = y := by dsimp [z]; simp
    have hz_ext : z ∈ TauCeti.extNonnegReals :=
      TauCeti.mem_extNonnegReals_of_im_ne_zero (by rw [hz_im]; exact hy.ne')
    have hz0 : z ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_im] at hz_im; linarith
    have hV_eq : V z = ∫ t : ℝ≥0, (((t : ℝ) : ℂ) - z)⁻¹ ∂ν := by
      simpa using hrep.eq_add_integral hz_ext
    have hint_ker : Integrable (fun t : ℝ≥0 ↦ (((t : ℝ) : ℂ) - z)⁻¹) ν :=
      TauCeti.integrable_sub_inv_of_mem_extNonnegReals hrep.integrable_weight hz_ext
    have hint_sum : ∀ j ∈ Finset.range k,
        Integrable (fun t : ℝ≥0 ↦ ((t : ℝ) : ℂ) ^ j / z ^ (j + 1)) ν := fun j hj ↦ by
      have hre_int := (hm j (Finset.mem_range.mp hj)).1
      have hc : (fun t : ℝ≥0 ↦ ((t : ℝ) : ℂ) ^ j / z ^ (j + 1)) =
          fun t : ℝ≥0 ↦ (((t : ℝ) ^ j : ℝ) : ℂ) / z ^ (j + 1) := by
        ext t; rw [Complex.ofReal_pow]
      rw [hc]
      exact hre_int.ofReal.div_const _
    have hpart_eq : (if k = 0 then (0 : ℂ) else invPowerPartialSum s (k - 1) z) =
        -∫ t : ℝ≥0, (∑ j ∈ Finset.range k, ((t : ℝ) : ℂ) ^ j / z ^ (j + 1)) ∂ν := by
      rw [integral_finsetSum _ hint_sum]
      split_ifs with hk0
      · subst hk0; simp
      · have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk0)
        rw [invPowerPartialSum_def, hk1, neg_inj]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp_rw [← Complex.ofReal_pow]
        rw [integral_div, integral_complex_ofReal, (hm j (Finset.mem_range.mp hj)).2]
    have hsub_eq : V z - (if k = 0 then 0 else invPowerPartialSum s (k - 1) z) =
        ∫ t : ℝ≥0, ((((t : ℝ) : ℂ) - z)⁻¹ +
          ∑ j ∈ Finset.range k, ((t : ℝ) : ℂ) ^ j / z ^ (j + 1)) ∂ν := by
      rw [hV_eq, hpart_eq, sub_neg_eq_add,
        ← integral_add hint_ker (integrable_finsetSum _ hint_sum)]
    have hmul_int : Integrable (fun t : ℝ≥0 ↦
        (-z ^ (k + 1)) * ((((t : ℝ) : ℂ) - z)⁻¹ +
          ∑ j ∈ Finset.range k, ((t : ℝ) : ℂ) ^ j / z ^ (j + 1))) ν := by
      have hcon : (fun t : ℝ≥0 ↦ (-z ^ (k + 1)) * ((((t : ℝ) : ℂ) - z)⁻¹ +
          ∑ j ∈ Finset.range k, ((t : ℝ) : ℂ) ^ j / z ^ (j + 1))) =
          fun t : ℝ≥0 ↦ (-z) * (((t : ℝ) : ℂ) ^ k / (((t : ℝ) : ℂ) - z)) := by
        ext t
        have htz := TauCeti.ofReal_sub_ne_zero_of_mem_extNonnegReals hz_ext t
        have hid := (invPowerPartialSum_below_ker_id s k hz0 t htz).2
        have hmul_assoc : -(z ^ (k + 1)) * ((((t : ℝ) : ℂ) - z)⁻¹ +
            ∑ j ∈ Finset.range k, ((t : ℝ) : ℂ) ^ j / z ^ (j + 1)) =
            (-z) * (z ^ k * ((((t : ℝ) : ℂ) - z)⁻¹ +
              ∑ j ∈ Finset.range k, ((t : ℝ) : ℂ) ^ j / z ^ (j + 1))) := by
          rw [pow_succ']; ring
        rw [hmul_assoc, hid]
      rw [hcon]
      cases k with
      | zero => simpa using hint_ker.const_mul (-z)
      | succ m =>
        have hcont : Continuous (fun t : ℝ≥0 ↦
            (-z) * (((t : ℝ) : ℂ) ^ (m + 1) / (((t : ℝ) : ℂ) - z))) :=
          continuous_const.mul ((Continuous.pow (Complex.continuous_ofReal.comp
            NNReal.continuous_coe) (m + 1)).div ((Complex.continuous_ofReal.comp
            NNReal.continuous_coe).sub continuous_const) fun t ↦
            TauCeti.ofReal_sub_ne_zero_of_mem_extNonnegReals hz_ext t)
        refine ((hm m (Nat.lt_succ_self m)).1.const_mul y).mono'
          hcont.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
        have ht_le : (t : ℝ) ≤ ‖((t : ℝ) : ℂ) - z‖ := by
          have hre_eq : (((t : ℝ) : ℂ) - z).re = (t : ℝ) := by simp [z]
          calc
            (t : ℝ) ≤ |(((t : ℝ) : ℂ) - z).re| := by rw [hre_eq]; exact le_abs_self _
            _ ≤ ‖((t : ℝ) : ℂ) - z‖ := Complex.abs_re_le_norm _
        have htz_pos : 0 < ‖((t : ℝ) : ℂ) - z‖ :=
          norm_pos_iff.mpr (TauCeti.ofReal_sub_ne_zero_of_mem_extNonnegReals hz_ext t)
        have hnorm_z : ‖-z‖ = y := by
          rw [norm_neg]; dsimp [z]; rw [norm_mul, norm_I, one_mul, Complex.norm_real,
            Real.norm_of_nonneg hy.le]
        rw [norm_mul, hnorm_z, norm_div, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg t.coe_nonneg, pow_succ]
        calc
          y * ((t : ℝ) ^ m * (t : ℝ) / ‖((t : ℝ) : ℂ) - z‖) =
              y * (t : ℝ) ^ m * ((t : ℝ) / ‖((t : ℝ) : ℂ) - z‖) := by ring
          _ ≤ y * (t : ℝ) ^ m * 1 :=
              mul_le_mul_of_nonneg_left ((div_le_one htz_pos).mpr ht_le)
                (mul_nonneg hy.le (pow_nonneg t.coe_nonneg m))
          _ = y * (t : ℝ) ^ m := mul_one _
    have hcon_re : (fun t : ℝ≥0 ↦
        ((-z ^ (k + 1)) * ((((t : ℝ) : ℂ) - z)⁻¹ +
          ∑ j ∈ Finset.range k, ((t : ℝ) : ℂ) ^ j / z ^ (j + 1))).re) =
        fun t : ℝ≥0 ↦ (t : ℝ) ^ k * (y ^ 2 / ((t : ℝ) ^ 2 + y ^ 2)) := by
      ext t
      have htz := TauCeti.ofReal_sub_ne_zero_of_mem_extNonnegReals hz_ext t
      have hid := (invPowerPartialSum_below_ker_id s k hz0 t htz).2
      have hmul_assoc : -(z ^ (k + 1)) * ((((t : ℝ) : ℂ) - z)⁻¹ +
          ∑ j ∈ Finset.range k, ((t : ℝ) : ℂ) ^ j / z ^ (j + 1)) =
          (-z) * (z ^ k * ((((t : ℝ) : ℂ) - z)⁻¹ +
            ∑ j ∈ Finset.range k, ((t : ℝ) : ℂ) ^ j / z ^ (j + 1))) := by
        rw [pow_succ']; ring
      rw [hmul_assoc, hid]
      have hnum_eq : (-z) * (((t : ℝ) : ℂ) ^ k / (((t : ℝ) : ℂ) - z)) =
          ((t : ℝ) ^ k : ℝ) * ((-z * (((t : ℝ) : ℂ) + z)) / ((t : ℝ) ^ 2 + y ^ 2 : ℝ)) := by
        have hden_eq : (((t : ℝ) : ℂ) - z) * (((t : ℝ) : ℂ) + z) = ((t : ℝ) ^ 2 + y ^ 2 : ℝ) := by
          dsimp [z]; push_cast
          calc
            ((t : ℂ) - I * (y : ℂ)) * ((t : ℂ) + I * (y : ℂ)) =
                (t : ℂ) ^ 2 - (I * I) * (y : ℂ) ^ 2 := by ring
            _ = (t : ℂ) ^ 2 + (y : ℂ) ^ 2 := by rw [Complex.I_mul_I]; ring
        have hden_ne : (((t : ℝ) ^ 2 + y ^ 2 : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast (by positivity : (t : ℝ) ^ 2 + y ^ 2 ≠ 0)
        rw [Complex.ofReal_pow]
        field_simp [htz, hden_ne]
        rw [← hden_eq]
        ring
      rw [hnum_eq, Complex.re_ofReal_mul]
      congr 1
      have hre_num : (-z * (((t : ℝ) : ℂ) + z)).re = y ^ 2 := by
        dsimp [z]; simp [Complex.mul_re]; ring
      rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.re_ofReal_mul, hre_num,
        mul_comm, ← div_eq_mul_inv]
    have hreal_int : Integrable (fun t : ℝ≥0 ↦
        (t : ℝ) ^ k * (y ^ 2 / ((t : ℝ) ^ 2 + y ^ 2))) ν := by
      rw [← hcon_re]; exact hmul_int.re
    refine ⟨?_, hreal_int⟩
    rw [← hzy, hsub_eq, show -(z ^ (k + 1)) * (∫ t : ℝ≥0, _ ∂ν) =
      (-z ^ (k + 1)) * (∫ t : ℝ≥0, _ ∂ν) by rfl, ← integral_const_mul,
      ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hmul_int]
    exact integral_congr_ae (Eventually.of_forall fun t ↦ congr_fun hcon_re t)
  let f : ℕ → ℝ≥0 → ℝ≥0∞ := fun n t ↦
    ENNReal.ofReal ((t : ℝ) ^ k * (((n : ℝ) + 1) ^ 2 / ((t : ℝ) ^ 2 + ((n : ℝ) + 1) ^ 2)))
  have hf_meas : ∀ n : ℕ, AEMeasurable (f n) ν := fun n ↦
    (ENNReal.continuous_ofReal.comp ((NNReal.continuous_coe.pow k).mul
      (continuous_const.div (NNReal.continuous_coe.pow 2 |>.add continuous_const) fun t ↦
        ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg (t : ℝ)) (by positivity))))).aemeasurable
  have hf_mono : ∀ᵐ t ∂ν, Monotone fun n ↦ f n t := by
    refine Eventually.of_forall fun t n m hnm ↦ ENNReal.ofReal_le_ofReal ?_
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg t.coe_nonneg k)
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hle : (n : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hnm 1
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq : ((n : ℝ) + 1) ^ 2 ≤ ((m : ℝ) + 1) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (t : ℝ)]
  have hf_tend : ∀ᵐ t ∂ν, Tendsto (fun n ↦ f n t) atTop (𝓝 (ENNReal.ofReal ((t : ℝ) ^ k))) := by
    refine Eventually.of_forall fun t ↦ ?_
    have h_ratio : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2 / ((t : ℝ) ^ 2 + ((n : ℝ) + 1) ^ 2))
        atTop (𝓝 1) := by
      have hsq_atTop : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2) atTop atTop :=
        (Filter.tendsto_pow_atTop (by omega : 2 ≠ 0)).comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h1 : Tendsto (fun n : ℕ ↦ (1 + (t : ℝ) ^ 2 / ((n : ℝ) + 1) ^ 2)⁻¹) atTop
          (𝓝 (1 + 0)⁻¹) :=
        Tendsto.inv₀ (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hsq_atTop))
          (by norm_num)
      simp only [add_zero, inv_one] at h1
      refine h1.congr fun n ↦ ?_
      have hn : ((n : ℝ) + 1) ^ 2 ≠ 0 := by positivity
      field_simp [hn]; ring
    have hmul_t : Tendsto (fun n : ℕ ↦
        (t : ℝ) ^ k * (((n : ℝ) + 1) ^ 2 / ((t : ℝ) ^ 2 + ((n : ℝ) + 1) ^ 2)))
        atTop (𝓝 ((t : ℝ) ^ k * 1)) := tendsto_const_nhds.mul h_ratio
    rw [mul_one] at hmul_t
    exact (ENNReal.continuous_ofReal.tendsto _).comp hmul_t
  have htend_lint : Tendsto (fun n ↦ ∫⁻ t : ℝ≥0, f n t ∂ν) atTop
      (𝓝 (∫⁻ t : ℝ≥0, ENNReal.ofReal ((t : ℝ) ^ k) ∂ν)) :=
    MeasureTheory.lintegral_tendsto_of_tendsto_of_monotone hf_meas hf_mono hf_tend
  have hlint_eq : ∀ n : ℕ, ∫⁻ t : ℝ≥0, f n t ∂ν =
      ENNReal.ofReal ((-(I * ((n : ℂ) + 1)) ^ (k + 1) *
        (V (I * ((n : ℂ) + 1)) -
          if k = 0 then 0 else invPowerPartialSum s (k - 1) (I * ((n : ℂ) + 1)))).re) := fun n ↦ by
    rw [(hLHS n).1]
    exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hLHS n).2
      (Eventually.of_forall fun t ↦ mul_nonneg (pow_nonneg t.coe_nonneg k) (by positivity))).symm
  have htend_rhs : Tendsto (fun n ↦ ∫⁻ t : ℝ≥0, f n t ∂ν) atTop (𝓝 (ENNReal.ofReal (s k))) := by
    simp_rw [hlint_eq]
    exact (ENNReal.continuous_ofReal.tendsto (s k)).comp htend
  have heq_lint : ∫⁻ t : ℝ≥0, ENNReal.ofReal ((t : ℝ) ^ k) ∂ν = ENNReal.ofReal (s k) :=
    tendsto_nhds_unique htend_lint htend_rhs
  have hs_nonneg : 0 ≤ s k := by
    refine ge_of_tendsto htend (Eventually.of_forall fun n ↦ ?_)
    rw [(hLHS n).1]
    exact integral_nonneg fun t ↦ mul_nonneg (pow_nonneg t.coe_nonneg k) (by positivity)
  have hint_k : Integrable (fun t : ℝ≥0 ↦ (t : ℝ) ^ k) ν := by
    refine ⟨(NNReal.continuous_coe.pow k).aestronglyMeasurable, ?_⟩
    change (∫⁻ t : ℝ≥0, ‖(t : ℝ) ^ k‖ₑ ∂ν) < ⊤
    have hcon_enorm : (fun t : ℝ≥0 ↦ ‖(t : ℝ) ^ k‖ₑ) =
        fun t : ℝ≥0 ↦ ENNReal.ofReal ((t : ℝ) ^ k) := by
      ext t; exact Real.eNorm_of_nonneg (pow_nonneg t.coe_nonneg k)
    rw [hcon_enorm, heq_lint]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint_k, ?_⟩
  have hofReal := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_k
    (Eventually.of_forall fun t ↦ pow_nonneg t.coe_nonneg k)
  rw [← hofReal] at heq_lint
  have htoReal := congrArg ENNReal.toReal heq_lint
  rw [ENNReal.toReal_ofReal (integral_nonneg fun t ↦ pow_nonneg t.coe_nonneg k),
    ENNReal.toReal_ofReal hs_nonneg] at htoReal
  exact htoReal

private lemma tendsto_I_mul_nontangentialFilter :
    Tendsto (fun y : ℝ ↦ I * (y : ℂ)) atTop (nontangentialFilter (Real.pi / 4)) := by
  have hpi0 : (0 : ℝ) < Real.pi / 4 := by positivity
  have hpipi : Real.pi / 4 < Real.pi / 2 := by linarith [Real.pi_pos]
  rw [nontangentialFilter_def]
  refine tendsto_inf.mpr ⟨tendsto_comap_iff.mpr (tendsto_id.congr' ?_), tendsto_principal.mpr ?_⟩
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr; simp [abs_of_nonneg hr]
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [mem_nontangentialSector_iff_norm_mul_sin_lt_im hpi0 hpipi]
    have hsin1 : Real.sin (Real.pi / 4) < 1 := Real.sin_pi_div_two ▸
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) le_rfl hpipi
    simp only [norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
      Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero, Complex.I_im,
      Complex.ofReal_re, one_mul, zero_add]
    nlinarith

/-- If `RepresentsKacKreinStieltjes 0 ν V` and `V` satisfies the order-`M` asymptotic expansion for
`s` along `nontangentialFilter (Real.pi / 4)`, then `ν` is finite and `HasMomentsUpTo1D ν s M`. -/
theorem hasMomentsUpTo1D_of_representsKacKreinStieltjes_of_hasInvPowerAsymptotic
    {ν : Measure ℝ≥0} {V : ℂ → ℂ} (hrep : TauCeti.RepresentsKacKreinStieltjes 0 ν V)
    {s : ℕ → ℝ} {M : ℕ} (hV : HasInvPowerAsymptotic (nontangentialFilter (Real.pi / 4)) id s M V) :
    IsFiniteMeasure ν ∧ HasMomentsUpTo1D ν s M := by
  have htend_step : ∀ k ≤ M, Tendsto (fun n : ℕ ↦ (-(I * ((n : ℂ) + 1)) ^ (k + 1) *
      (V (I * ((n : ℂ) + 1)) -
        if k = 0 then 0 else invPowerPartialSum s (k - 1) (I * ((n : ℂ) + 1)))).re)
      atTop (𝓝 (s k)) := by
    intro k hkM
    have hk_asymp := hasInvPowerAsymptotic_iff.mp
      (hV.mono (tendsto_norm_nontangentialFilter (Real.pi / 4)) hkM)
    have hk_comp := hk_asymp.comp_tendsto tendsto_I_mul_nontangentialFilter
    have hzero : Tendsto (fun y : ℝ ↦ -(I * (y : ℂ)) ^ (k + 1) *
        (V (I * (y : ℂ)) - invPowerPartialSum s k (I * (y : ℂ)))) atTop (𝓝 0) := by
      have hb0 := (Asymptotics.isLittleO_iff_tendsto' ?_).mp hk_comp
      · have hb0' : Tendsto (fun y : ℝ ↦
            -(((fun x ↦ V x - invPowerPartialSum s k (id x)) ∘ fun r : ℝ ↦ I * (r : ℂ)) y /
              ((fun x ↦ 1 / id x ^ (k + 1)) ∘ fun r : ℝ ↦ I * (r : ℂ)) y)) atTop (𝓝 0) := by
          simpa using hb0.neg
        refine hb0'.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
        have hIy : I * (y : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne')
        dsimp only [Function.comp_def, id_eq]
        rw [one_div, div_inv_eq_mul]
        ring
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy h0
        have hIy : I * (y : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne')
        simp [pow_ne_zero _ hIy] at h0
    have hsplit : Tendsto (fun y : ℝ ↦ -(I * (y : ℂ)) ^ (k + 1) *
        (V (I * (y : ℂ)) - if k = 0 then 0 else invPowerPartialSum s (k - 1) (I * (y : ℂ))))
        atTop (𝓝 (s k : ℂ)) := by
      have h1 : Tendsto (fun y : ℝ ↦ (s k : ℂ) + -(I * (y : ℂ)) ^ (k + 1) *
          (V (I * (y : ℂ)) - invPowerPartialSum s k (I * (y : ℂ))))
          atTop (𝓝 ((s k : ℂ) + 0)) := tendsto_const_nhds.add hzero
      rw [add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
      have hIy : I * (y : ℂ) ≠ 0 := mul_ne_zero I_ne_zero hyc
      cases k with
      | zero =>
        simp only [zero_add, pow_one, ↓reduceIte, sub_zero, invPowerPartialSum_zero]
        field_simp [hIy, hyc]; ring
      | succ k' =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, invPowerPartialSum_succ]
        field_simp [pow_ne_zero _ hIy]; ring
    have ht_nat : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hre_lim := ((Complex.continuous_re.tendsto (s k : ℂ)).comp hsplit).comp ht_nat
    simp only [Complex.ofReal_re, Function.comp_def] at hre_lim
    refine hre_lim.congr fun n ↦ ?_
    have hcast : (((n : ℝ) + 1 : ℝ) : ℂ) = (n : ℂ) + 1 := by push_cast; ring
    rw [hcast]
  have hmom : ∀ k ≤ M, Integrable (fun t : ℝ≥0 ↦ (t : ℝ) ^ k) ν ∧
      ∫ t : ℝ≥0, (t : ℝ) ^ k ∂ν = s k := by
    intro k hkM
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      exact hasMoment_of_representsKacKreinStieltjes_of_tendsto_I_mul hrep k
        (fun j hj ↦ ih j hj (hj.le.trans hkM)) (htend_step k hkM)
  have hint0 : Integrable (fun _ : ℝ≥0 ↦ (1 : ℝ)) ν := by
    simpa using (hmom 0 (Nat.zero_le M)).1
  have hfin : IsFiniteMeasure ν :=
    (MeasureTheory.integrable_const_iff_isFiniteMeasure (by norm_num : (1 : ℝ) ≠ 0)).mp hint0
  exact ⟨hfin, hasMomentsUpTo1D_iff.mpr hmom⟩

/-- Uniform `I * y` Stieltjes transform remainder bound of order `k` (`y > 0`):
`‖stieltjesTransform1D μ (I * y) - invPowerPartialSum s k (I * y)‖ ≤ s (k + 1) / y ^ (k + 2)`. -/
theorem norm_stieltjesTransform1D_sub_invPowerPartialSum_I_mul_le {μ : Measure ℝ≥0}
    [IsFiniteMeasure μ] {s : ℕ → ℝ} {k : ℕ} (hmom : HasMomentsUpTo1D μ s (k + 1))
    {y : ℝ} (hy : 0 < y) :
    ‖stieltjesTransform1D μ (I * (y : ℂ)) - invPowerPartialSum s k (I * (y : ℂ))‖ ≤
      s (k + 1) / y ^ (k + 2) := by
  set z : ℂ := I * (y : ℂ)
  have hz_im : z.im = y := by dsimp [z]; simp
  have hz_ext : z ∈ TauCeti.extNonnegReals :=
    TauCeti.mem_extNonnegReals_of_im_ne_zero (by rw [hz_im]; exact hy.ne')
  have hz0 : z ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_im] at hz_im; linarith
  have hnorm_z : ‖z‖ = y := by
    dsimp [z]; rw [norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hy.le]
  have hint_ker : Integrable (fun t : ℝ≥0 ↦ (((t : ℝ) : ℂ) - z)⁻¹) μ :=
    TauCeti.integrable_sub_inv_of_mem_extNonnegReals (TauCeti.integrable_stieltjesWeight μ) hz_ext
  have hm := hasMomentsUpTo1D_iff.mp hmom
  have hint_sum : ∀ j ∈ Finset.range (k + 1),
      Integrable (fun t : ℝ≥0 ↦ ((t : ℝ) : ℂ) ^ j / z ^ (j + 1)) μ := fun j hj ↦ by
    have hre_int := (hm j (Finset.mem_range.mp hj).le).1
    have hc : (fun t : ℝ≥0 ↦ ((t : ℝ) : ℂ) ^ j / z ^ (j + 1)) =
        fun t : ℝ≥0 ↦ (((t : ℝ) ^ j : ℝ) : ℂ) / z ^ (j + 1) := by
      ext t; rw [Complex.ofReal_pow]
    rw [hc]
    exact hre_int.ofReal.div_const _
  have hpart_eq : invPowerPartialSum s k z =
      -∫ t : ℝ≥0, (∑ j ∈ Finset.range (k + 1), ((t : ℝ) : ℂ) ^ j / z ^ (j + 1)) ∂μ := by
    rw [integral_finsetSum _ hint_sum, invPowerPartialSum_def, neg_inj]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp_rw [← Complex.ofReal_pow]
    rw [integral_div, integral_complex_ofReal, (hm j (Finset.mem_range.mp hj).le).2]
  have hdiff_eq : stieltjesTransform1D μ z - invPowerPartialSum s k z =
      (z ^ (k + 1))⁻¹ * ∫ t : ℝ≥0, (((t : ℝ) : ℂ) ^ (k + 1) / (((t : ℝ) : ℂ) - z)) ∂μ := by
    have hrem_int : Integrable (fun t : ℝ≥0 ↦
        ((t : ℝ) : ℂ) ^ (k + 1) / (((t : ℝ) : ℂ) - z)) μ := by
      have hcont : Continuous (fun t : ℝ≥0 ↦
          ((t : ℝ) : ℂ) ^ (k + 1) / (((t : ℝ) : ℂ) - z)) :=
        (Continuous.pow (Complex.continuous_ofReal.comp NNReal.continuous_coe) (k + 1)).div
          ((Complex.continuous_ofReal.comp NNReal.continuous_coe).sub continuous_const) fun t ↦
          TauCeti.ofReal_sub_ne_zero_of_mem_extNonnegReals hz_ext t
      refine ((hm (k + 1) le_rfl).1.div_const y).mono' hcont.aestronglyMeasurable
        (Eventually.of_forall fun t ↦ ?_)
      have hy_le : y ≤ ‖((t : ℝ) : ℂ) - z‖ := by
        have him_eq : (((t : ℝ) : ℂ) - z).im = -y := by simp [z]
        calc
          y = |(((t : ℝ) : ℂ) - z).im| := by rw [him_eq, abs_neg, abs_of_pos hy]
          _ ≤ ‖((t : ℝ) : ℂ) - z‖ := Complex.abs_im_le_norm _
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg t.coe_nonneg]
      exact div_le_div_of_nonneg_left (pow_nonneg t.coe_nonneg (k + 1)) hy hy_le
    rw [stieltjesTransform1D_apply, hpart_eq, sub_neg_eq_add,
      ← integral_add hint_ker (integrable_finsetSum _ hint_sum), ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    have htz := TauCeti.ofReal_sub_ne_zero_of_mem_extNonnegReals hz_ext t
    have hid := (invPowerPartialSum_below_ker_id s (k + 1) hz0 t htz).2
    dsimp only
    rw [← hid, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hz0), one_mul]
  rw [hdiff_eq, norm_mul, norm_inv, norm_pow, hnorm_z]
  have hnorm_int : ‖∫ t : ℝ≥0, (((t : ℝ) : ℂ) ^ (k + 1) / (((t : ℝ) : ℂ) - z)) ∂μ‖ ≤
      s (k + 1) / y := by
    refine (norm_integral_le_integral_norm _).trans ?_
    calc
      ∫ t : ℝ≥0, ‖((t : ℝ) : ℂ) ^ (k + 1) / (((t : ℝ) : ℂ) - z)‖ ∂μ ≤
          ∫ t : ℝ≥0, (t : ℝ) ^ (k + 1) / y ∂μ := by
        refine integral_mono ?_ ((hm (k + 1) le_rfl).1.div_const y) fun t ↦ ?_
        · have hcont : Continuous (fun t : ℝ≥0 ↦
              ((t : ℝ) : ℂ) ^ (k + 1) / (((t : ℝ) : ℂ) - z)) :=
            (Continuous.pow (Complex.continuous_ofReal.comp NNReal.continuous_coe) (k + 1)).div
              ((Complex.continuous_ofReal.comp NNReal.continuous_coe).sub continuous_const)
              fun t ↦ TauCeti.ofReal_sub_ne_zero_of_mem_extNonnegReals hz_ext t
          refine (((hm (k + 1) le_rfl).1.div_const y).mono' hcont.aestronglyMeasurable
            (Eventually.of_forall fun t ↦ ?_)).norm
          have hy_le : y ≤ ‖((t : ℝ) : ℂ) - z‖ := by
            have him_eq : (((t : ℝ) : ℂ) - z).im = -y := by simp [z]
            calc
              y = |(((t : ℝ) : ℂ) - z).im| := by rw [him_eq, abs_neg, abs_of_pos hy]
              _ ≤ ‖((t : ℝ) : ℂ) - z‖ := Complex.abs_im_le_norm _
          rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg t.coe_nonneg]
          exact div_le_div_of_nonneg_left (pow_nonneg t.coe_nonneg (k + 1)) hy hy_le
        · have hy_le : y ≤ ‖((t : ℝ) : ℂ) - z‖ := by
            have him_eq : (((t : ℝ) : ℂ) - z).im = -y := by simp [z]
            calc
              y = |(((t : ℝ) : ℂ) - z).im| := by rw [him_eq, abs_neg, abs_of_pos hy]
              _ ≤ ‖((t : ℝ) : ℂ) - z‖ := Complex.abs_im_le_norm _
          rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg t.coe_nonneg]
          exact div_le_div_of_nonneg_left (pow_nonneg t.coe_nonneg (k + 1)) hy hy_le
      _ = s (k + 1) / y := by rw [integral_div, (hm (k + 1) le_rfl).2]
  calc
    (y ^ (k + 1))⁻¹ * ‖∫ t : ℝ≥0, (((t : ℝ) : ℂ) ^ (k + 1) / (((t : ℝ) : ℂ) - z)) ∂μ‖ ≤
        (y ^ (k + 1))⁻¹ * (s (k + 1) / y) :=
      mul_le_mul_of_nonneg_left hnorm_int (inv_nonneg.mpr (pow_nonneg hy.le _))
    _ = s (k + 1) / y ^ (k + 2) := by rw [pow_succ]; ring

end MomentExtraction

end Papers.arxiv_2501_05853

end
end
