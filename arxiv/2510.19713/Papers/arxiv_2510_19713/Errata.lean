module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zehra Akbulut, Ilmar Gahramanov, Anıl
   Kahraman, Mustafa Mullahasanoglu, Yaren Yıldırım, "Bailey chain approach to 2d
   $\mathcal{N}=(0,2)$ dualities", arXiv:2510.19713 (v1), https://arxiv.org/abs/2510.19713.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19713.QuiverIntegral
import Papers.arxiv_2510_19713.Flipping
import PaperLib.NumberTheory.QSeries.ThetaIdentities
import TauCeti.Analysis.Contour.Cycle.Residue
import TauCeti.Analysis.Contour.Residue.Quotient

/-!
# Case-1 Source Discrepancy Counterexamples

This module formalizes concrete counterexamples refuting four literal formula discrepancies in
`main.tex` (`arXiv:2510.19713v1`) on genuine parameters and
cycles (repaired in `BaileyChain.lean`, `QuiverIntegral.lean`, and `Flipping.lean`):

1. **`erratum_N_integral_literal_false`** (`\eqref{N-integral}`, `main.tex:133–138`): refutes both
   the $(q;q)_\infty^{2N}/2^N$ prefactor for $N-1$ contour integrals (already at $N = 1$) and the
   right-hand side numerator product $\prod_{i=1}^N s_N^2$ in place of $\prod_{i=1}^N s_i^2$ (at
   $N = 2$).
2. **`erratum_Nfold_mOp_literal_false`** (`main.tex:221–225`): refutes the $N = 1$ identity
   omitting the $(q;q)_\infty^2 / 2$ factor on the right-hand side.
3. **`erratum_bailey_line177_false`** (`\eqref{defining}`, `main.tex:177`): refutes the
   $\beta'(x; ts) = I(s^{-1}) M(s)_{x;z} I(ts)\beta(z;t)$ rule against the consistent
   `I(t⁻¹)` rule of `main.tex:248`.
4. **`erratum_flipping_dx_literal_false`** (`\eqref{flippingequation}`, `\eqref{tilde1}`,
   `main.tex:310, 315–316`): refutes the `dx/(2πi x)` dummy-variable integral in
   `\eqref{flippingequation}` and the swapped `s ↔ s⁻¹` exponent in `\eqref{tilde1}`.

## Main declarations

* `Papers.arxiv_2510_19713.erratum_N_integral_literal_false`
* `Papers.arxiv_2510_19713.erratum_Nfold_mOp_literal_false`
* `Papers.arxiv_2510_19713.erratum_bailey_line177_false`
* `Papers.arxiv_2510_19713.erratum_flipping_dx_literal_false`

## Source correspondence

* `main.tex` (`arXiv:2510.19713v1`):
  - Lines 133–138: `erratum_N_integral_literal_false`.
  - Line 177: `erratum_bailey_line177_false`.
  - Lines 221–225: `erratum_Nfold_mOp_literal_false`.
  - Lines 310, 315–316:
    `erratum_flipping_dx_literal_false`.

## Formalization Notes

See `README.md#formalization-notes` for detailed documentation of all four Case-1 items.
-/

public section

open Complex Filter Topology Metric Set Function

namespace Papers.arxiv_2510_19713

section Helpers

private lemma ne_zpow_of_norm_mem_Ioo''' {q w : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hw : (‖q‖ < ‖w‖ ∧ ‖w‖ < 1) ∨ (1 < ‖w‖ ∧ ‖w‖ < ‖q‖⁻¹)) :
    ∀ k : ℤ, w ≠ q ^ k := by
  intro k hk
  rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
  · have hm : 1 ≤ (-k).toNat := by omega
    have hkeq : k = -((-k).toNat : ℤ) := by omega
    have hqm : ‖q‖ ^ (-k).toNat ≤ ‖q‖ := by
      calc ‖q‖ ^ (-k).toNat ≤ ‖q‖ ^ 1 := pow_le_pow_of_le_one hq0.le hq1.le hm
        _ = ‖q‖ := pow_one _
    have hle : ‖q‖⁻¹ ≤ ‖q ^ k‖ := by
      rw [hkeq, zpow_neg, zpow_natCast, norm_inv, norm_pow]
      exact (inv_le_inv₀ hq0 (pow_pos hq0 _)).mpr hqm
    rw [← hk] at hle
    rcases hw with ⟨_, h1⟩ | ⟨_, h2⟩
    · have h1le : 1 < ‖q‖⁻¹ := (one_lt_inv₀ hq0).mpr hq1
      linarith
    · linarith
  · simp only [zpow_zero] at hk
    rw [hk, norm_one] at hw
    rcases hw with ⟨_, h1⟩ | ⟨h2, _⟩ <;> linarith
  · have hm : 1 ≤ k.toNat := by omega
    have hkeq : k = (k.toNat : ℤ) := by omega
    have hqm : ‖q‖ ^ k.toNat ≤ ‖q‖ := by
      calc ‖q‖ ^ k.toNat ≤ ‖q‖ ^ 1 := pow_le_pow_of_le_one hq0.le hq1.le hm
        _ = ‖q‖ := pow_one _
    have hle : ‖q ^ k‖ ≤ ‖q‖ := by
      rw [hkeq, zpow_natCast, norm_pow]
      exact hqm
    rw [← hk] at hle
    rcases hw with ⟨h1, _⟩ | ⟨h2, _⟩ <;> linarith

private lemma norm_eulerSqHalf_one_div_100_lt_one :
    ‖eulerSqHalf (1 / 100 : ℂ)‖ < 1 := by
  have hqR0 : 0 ≤ (1 / 100 : ℝ) := by norm_num
  have hqR1 : ‖(1 / 100 : ℝ)‖ < 1 := by norm_num
  have hqC1 : ‖(1 / 100 : ℂ)‖ < 1 := by norm_num
  let fR : ℕ → ℝ := fun n ↦ 1 - (1 / 100 : ℝ) ^ (n + 1)
  have hmR : Multipliable fR := by
    convert TauCeti.multipliable_one_sub_pow_mul hqR1 (1 : ℝ) using 2 with n
    dsimp only [fR]
    ring
  have hle1 : ∏' n : ℕ, fR n ≤ 1 := by
    refine le_of_tendsto hmR.hasProd.tendsto_prod_nat (Eventually.of_forall fun k ↦ ?_)
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ]
      have hpow0 : 0 ≤ (1 / 100 : ℝ) ^ (k + 1) := pow_nonneg hqR0 _
      have hpow1 : (1 / 100 : ℝ) ^ (k + 1) ≤ 1 := pow_le_one₀ hqR0 (by norm_num)
      have hfk0 : 0 ≤ fR k := by dsimp only [fR]; linarith
      have hfk1 : fR k ≤ 1 := by dsimp only [fR]; linarith
      have hprod0 : 0 ≤ ∏ i ∈ Finset.range k, fR i := by
        refine Finset.prod_nonneg fun i _ ↦ ?_
        dsimp only [fR]
        have hp : (1 / 100 : ℝ) ^ (i + 1) ≤ 1 := pow_le_one₀ hqR0 (by norm_num)
        linarith
      nlinarith
  have hge0 : 0 ≤ ∏' n : ℕ, fR n := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hmR.hasProd.tendsto_prod_nat
      (Eventually.of_forall fun k ↦ Finset.prod_nonneg fun i _ ↦ ?_)
    dsimp only [fR]
    have hpow : (1 / 100 : ℝ) ^ (i + 1) ≤ 1 := pow_le_one₀ hqR0 (by norm_num)
    linarith
  have hmap : HasProd (fun n : ℕ ↦ (1 - (1 / 100 : ℂ) ^ (n + 1)))
      ((∏' n : ℕ, fR n : ℝ) : ℂ) := by
    have hm := hmR.hasProd.map Complex.ofRealHom Complex.continuous_ofReal
    refine hm.congr_fun fun n ↦ ?_
    simp [fR]
  have hqp_eq : TauCeti.qPochhammerInf (1 / 100 : ℂ) (1 / 100 : ℂ) =
      ((∏' n : ℕ, fR n : ℝ) : ℂ) := by
    rw [qPochhammerInf_eq_tprod_nat hqC1]
    refine (hmap.tprod_eq.symm.trans ?_).symm
    exact tprod_congr fun n ↦ by rw [← pow_succ']
  rw [eulerSqHalf_def, hqp_eq]
  have hreal : ((((∏' n : ℕ, fR n : ℝ) : ℂ) ^ 2 / 2 : ℂ)) =
      (((∏' n : ℕ, fR n) ^ 2 / 2 : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hreal, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hsq : (∏' n : ℕ, fR n) ^ 2 ≤ 1 := by nlinarith
  linarith

end Helpers

/-! ### Case-1 source discrepancy counterexample theorems -/

section ErrataCounterexamples

/-- Counterexample refuting the two literal typos in `\eqref{N-integral}` (`main.tex:133–138`):
1. The prefactor `(eulerSqHalf q) ^ N` (for $N - 1$ contour integrals) fails already at
   `N = 1` (`q = 1 / 100`, `s = ![2]`, `z₀ = 1 / 2`, `z₁ = 1 / 3`).
2. Even with the repaired `(eulerSqHalf q) ^ (N - 1)` prefactor, replacing `∏ i, s i ^ 2` by
   `∏ i, s (Fin.last (N - 1)) ^ 2` on the right-hand side (`main.tex:136`) fails at `N = 2`
   (`q = 1 / 100`, `s = ![3, 10]`). -/
theorem erratum_N_integral_literal_false :
    (let q : ℂ := 1 / 100
     let s : Fin 1 → ℂ := ![2]
     let z₀ : ℂ := 1 / 2
     let z₁ : ℂ := 1 / 3
     q ≠ 0 ∧ ‖q‖ < 1 ∧ (∀ i, s i ≠ 0) ∧ z₀ ≠ 0 ∧ z₁ ≠ 0 ∧
       eulerSqHalf q ^ 1 * quiverIntegral q 0 s (fun i ↦ i.elim0) z₀ z₁ ≠
         TauCeti.qTheta q (q / ∏ _ : Fin 1, s (Fin.last 0) ^ 2) /
           thetaBipm q (∏ i : Fin 1, s i) z₀ z₁) ∧
    (let q : ℂ := 1 / 100
     let s : Fin 2 → ℂ := ![3, 10]
     q ≠ 0 ∧ ‖q‖ < 1 ∧ (∀ i, s i ≠ 0) ∧
       TauCeti.qTheta q (q / ∏ i : Fin 2, s i ^ 2) ≠
         TauCeti.qTheta q (q / ∏ _ : Fin 2, s (Fin.last 1) ^ 2)) := by
  refine ⟨?_, ?_⟩
  · intro q s z₀ z₁
    have hq0 : q ≠ 0 := by norm_num [q]
    have hqn : ‖q‖ = 1 / 100 := by norm_num [q]
    have hqpos : 0 < ‖q‖ := by rw [hqn]; norm_num
    have hq1 : ‖q‖ < 1 := by rw [hqn]; norm_num
    have hs : ∀ i : Fin 1, s i ≠ 0 := fun i ↦ by fin_cases i; norm_num [s]
    have hz₀ : z₀ ≠ 0 := by norm_num [z₀]
    have hz₁ : z₁ ≠ 0 := by norm_num [z₁]
    refine ⟨hq0, hq1, hs, hz₀, hz₁, ?_⟩
    have hrep := quiver_N_integral_repaired hq0 hq1 0 s (fun i ↦ i.elim0) z₀ z₁ hs hz₀ hz₁
      (fun i ↦ i.elim0) (fun k ↦ k.elim0)
    simp only [Fin.last_zero, Fin.prod_univ_one] at hrep ⊢
    rw [pow_one, hrep]
    have hnum_ne : TauCeti.qTheta q (q / s 0 ^ 2) ≠ 0 := by
      refine TauCeti.qTheta_ne_zero hq1 fun k hk ↦ ?_
      have harg : ‖q / s 0 ^ 2‖ = 1 / 400 := by
        change ‖(1 / 100 : ℂ) / (![2] : Fin 1 → ℂ) 0 ^ 2‖ = 1 / 400
        norm_num
      rcases le_or_gt k 1 with hk1 | hk2
      · have hk_le : ‖q‖ ≤ ‖q ^ k‖ := by
          rcases le_or_gt k 0 with hk0 | hk_pos
          · have hge1 : 1 ≤ ‖q ^ k‖ := by
              have hnn : 0 ≤ -k := by omega
              lift -k to ℕ using hnn with m hm
              rw [show k = -(m : ℤ) by omega, zpow_neg, zpow_natCast, norm_inv, norm_pow]
              exact (one_le_inv₀ (pow_pos hqpos m)).mpr (pow_le_one₀ hqpos.le hq1.le)
            linarith
          · have hk_eq : k = 1 := by omega
            rw [hk_eq, zpow_one]
        have hnorm := congrArg norm hk
        rw [harg] at hnorm
        rw [hqn] at hk_le
        linarith
      · have hm : 2 ≤ k.toNat := by omega
        have hle2 : ‖q ^ k‖ ≤ ‖q‖ ^ 2 := by
          rw [show k = (k.toNat : ℤ) by omega, zpow_natCast, norm_pow]
          exact pow_le_pow_of_le_one hqpos.le hq1.le hm
        have hnorm := congrArg norm hk
        rw [harg] at hnorm
        rw [hqn] at hle2
        linarith
    have hden_ne : thetaBipm q (s 0) z₀ z₁ ≠ 0 := by
      have hne : ∀ w : ℂ, (‖q‖ < ‖w‖ ∧ ‖w‖ < 1) ∨ (1 < ‖w‖ ∧ ‖w‖ < ‖q‖⁻¹) →
          TauCeti.qTheta q w ≠ 0 := fun w hw ↦
        TauCeti.qTheta_ne_zero hq1 (ne_zpow_of_norm_mem_Ioo''' hqpos hq1 hw)
      rw [thetaBipm_eq_prod]
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_
      · exact hne _ (Or.inl (by norm_num [q, s, z₀, z₁, hqn]))
      · exact hne _ (Or.inr (by norm_num [q, s, z₀, z₁, hqn]))
      · exact hne _ (Or.inr (by norm_num [q, s, z₀, z₁, hqn]))
      · exact hne _ (Or.inr (by norm_num [q, s, z₀, z₁, hqn]))
    intro heq
    have hfrac_ne : TauCeti.qTheta q (q / s 0 ^ 2) / thetaBipm q (s 0) z₀ z₁ ≠ 0 :=
      div_ne_zero hnum_ne hden_ne
    have heul1 : eulerSqHalf q = 1 := mul_right_cancel₀ hfrac_ne (by simpa using heq)
    have hlt := norm_eulerSqHalf_one_div_100_lt_one
    change ‖eulerSqHalf q‖ < 1 at hlt
    rw [heul1, norm_one] at hlt
    exact lt_irrefl _ hlt
  · intro q s
    have hq0 : q ≠ 0 := by norm_num [q]
    have hqn : ‖q‖ = 1 / 100 := by norm_num [q]
    have hqpos : 0 < ‖q‖ := by rw [hqn]; norm_num
    have hq1 : ‖q‖ < 1 := by rw [hqn]; norm_num
    have hs : ∀ i : Fin 2, s i ≠ 0 := fun i ↦ by fin_cases i <;> norm_num [s]
    refine ⟨hq0, hq1, hs, ?_⟩
    have hne : TauCeti.qTheta q (q / ∏ i : Fin 2, s i ^ 2) ≠ 0 := by
      have harg : q / ∏ i : Fin 2, s i ^ 2 = 1 / 90000 := by
        simp only [Fin.prod_univ_two, s, q, Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num
      rw [harg]
      refine TauCeti.qTheta_ne_zero hq1 fun k hk ↦ ?_
      rcases lt_trichotomy k 2 with hlt2 | rfl | hgt2
      · have hle1 : k ≤ 1 := by omega
        have hk' : ‖q‖ ≤ ‖q ^ k‖ := by
          rcases le_or_gt k 0 with hk0 | hkpos
          · have hge1 : 1 ≤ ‖q ^ k‖ := by
              have hnn : 0 ≤ -k := by omega
              lift -k to ℕ using hnn with m hm
              rw [show k = -(m : ℤ) by omega, zpow_neg, zpow_natCast, norm_inv, norm_pow]
              exact (one_le_inv₀ (pow_pos hqpos m)).mpr (pow_le_one₀ hqpos.le hq1.le)
            linarith
          · have hk1 : k = 1 := by omega
            rw [hk1, zpow_one]
        rw [← hk, hqn] at hk'
        norm_num at hk'
      · norm_num [q] at hk
      · have hm : 3 ≤ k.toNat := by omega
        have hkeq : k = (k.toNat : ℤ) := by omega
        have hle3 : ‖q ^ k‖ ≤ ‖q‖ ^ 3 := by
          rw [hkeq, zpow_natCast, norm_pow]
          exact pow_le_pow_of_le_one hqpos.le hq1.le hm
        rw [← hk, hqn] at hle3
        norm_num at hle3
    have h0 : TauCeti.qTheta q (q / ∏ i : Fin 2, s (Fin.last 1) ^ 2) = 0 := by
      have harg : q / ∏ i : Fin 2, s (Fin.last 1) ^ 2 = q ^ (3 : ℤ) := by
        simp only [Fin.prod_univ_two]
        change (1 / 100 : ℂ) / ((![3, 10] : Fin 2 → ℂ) (Fin.last 1) ^ 2 *
          (![3, 10] : Fin 2 → ℂ) (Fin.last 1) ^ 2) = (1 / 100 : ℂ) ^ (3 : ℤ)
        norm_num
      rw [harg]
      exact TauCeti.qTheta_zpow_eq_zero hq1 hq0 3
    rw [h0]
    exact hne

/-- Counterexample refuting the literal `N = 1` equation `main.tex:221–225`, which omits the
`(q;q)_∞^2 / 2` prefactor on the right-hand side (`q = 1 / 100`, `s = ![1 / 2]`,
`C = ![circleCycle (I / 2) (1 / 10)]`, `z₀ = I`, `f = fun _ ↦ 1`). -/
theorem erratum_Nfold_mOp_literal_false :
    let q : ℂ := 1 / 100
    let s : Fin 1 → ℂ := ![1 / 2]
    let C : Fin 1 → TauCeti.Contour.Cycle := ![TauCeti.Contour.circleCycle (Complex.I / 2) (1 / 10)]
    let f : ℂ → ℂ := fun _ ↦ 1
    let z₀ : ℂ := Complex.I
    q ≠ 0 ∧ ‖q‖ < 1 ∧ (∀ i, s i ≠ 0) ∧ z₀ ≠ 0 ∧
      (eulerSqHalf q) ^ 1 * iterKernelInt q 1 s C f z₀ ≠
        TauCeti.qTheta q (q / ∏ i : Fin 1, s i ^ 2) *
          normContourInt (fun z₁ ↦ thetaPm q (z₁ ^ 2) /
            thetaBipm q (∏ i : Fin 1, s i) z₀ z₁ * f z₁) (C 0) := by
  intro q s C f z₀
  have hq0 : q ≠ 0 := by norm_num [q]
  have hqn : ‖q‖ = 1 / 100 := by norm_num [q]
  have hqpos : 0 < ‖q‖ := by rw [hqn]; norm_num
  have hq1 : ‖q‖ < 1 := by rw [hqn]; norm_num
  have hs : ∀ i : Fin 1, s i ≠ 0 := fun i ↦ by fin_cases i; norm_num [s]
  have hz₀ : z₀ ≠ 0 := Complex.I_ne_zero
  refine ⟨hq0, hq1, hs, hz₀, ?_⟩
  let p₀ : ℂ := Complex.I / 2
  let U : Set ℂ := Metric.ball p₀ (1 / 5)
  let c₀ : TauCeti.Contour.Cycle := C 0
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hp₀_norm : ‖p₀‖ = 1 / 2 := by
    simp [p₀, Complex.norm_I]
  have hU_ann : ∀ w ∈ U, 3 / 10 < ‖w‖ ∧ ‖w‖ < 7 / 10 ∧ w ≠ 0 := by
    intro w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hlo : 3 / 10 < ‖w‖ := by
      have htri := norm_sub_norm_le p₀ w
      rw [norm_sub_rev, hp₀_norm] at htri
      linarith
    have hhi : ‖w‖ < 7 / 10 := by
      have htri := norm_le_norm_sub_add w p₀
      rw [hp₀_norm] at htri
      linarith
    exact ⟨hlo, hhi, norm_pos_iff.mp (by linarith)⟩
  have hneg_p₀_not_U : ∀ w ∈ U, w ≠ -p₀ := by
    intro w hw heq
    rw [Metric.mem_ball, dist_eq_norm, heq, show -p₀ - p₀ = -Complex.I by simp [p₀]; ring,
      norm_neg, Complex.norm_I] at hw
    linarith
  let g : ℂ → ℂ := fun w ↦
    thetaPm q (w ^ 2) /
      (TauCeti.qTheta q (p₀ * w) * TauCeti.qTheta q (-p₀ * w) *
        TauCeti.qTheta q (-p₀ * w⁻¹)) / w
  let h : ℂ → ℂ := fun w ↦ TauCeti.qTheta q (p₀ * w⁻¹)
  have hfactors_ne : ∀ w ∈ U,
      TauCeti.qTheta q (p₀ * w) ≠ 0 ∧ TauCeti.qTheta q (-p₀ * w) ≠ 0 ∧
        TauCeti.qTheta q (-p₀ * w⁻¹) ≠ 0 := by
    intro w hw
    rcases hU_ann w hw with ⟨hlo, hhi, hw0⟩
    have hinv_lo : 10 / 7 < ‖w⁻¹‖ := by
      rw [norm_inv, lt_inv_comm₀ (by norm_num) (norm_pos_iff.mpr hw0)]
      linarith [show (10 / 7 : ℝ)⁻¹ = 7 / 10 by norm_num]
    have hinv_hi : ‖w⁻¹‖ < 10 / 3 := by
      rw [norm_inv, inv_lt_comm₀ (norm_pos_iff.mpr hw0) (by norm_num)]
      linarith [show (10 / 3 : ℝ)⁻¹ = 3 / 10 by norm_num]
    have hnp : ‖-p₀‖ = 1 / 2 := by rw [norm_neg, hp₀_norm]
    have hne_Ioo : ∀ z : ℂ, (‖q‖ < ‖z‖ ∧ ‖z‖ < 1) ∨ (1 < ‖z‖ ∧ ‖z‖ < ‖q‖⁻¹) →
        TauCeti.qTheta q z ≠ 0 := fun z hz ↦
      TauCeti.qTheta_ne_zero hq1 (ne_zpow_of_norm_mem_Ioo''' hqpos hq1 hz)
    refine ⟨hne_Ioo _ (Or.inl ?_), hne_Ioo _ (Or.inl ?_), ?_⟩
    · rw [norm_mul, hp₀_norm, hqn]; constructor <;> linarith
    · rw [norm_mul, hnp, hqn]; constructor <;> linarith
    · refine TauCeti.qTheta_ne_zero hq1 fun k hk ↦ ?_
      rcases eq_or_ne k 0 with rfl | hk0
      · rw [zpow_zero] at hk
        have heq : w = -p₀ := by
          rw [← one_mul w, ← hk, mul_assoc, inv_mul_cancel₀ hw0, mul_one]
        exact hneg_p₀_not_U w hw heq
      · rcases lt_trichotomy k 0 with hk_neg | hk_z | hk_pos
        · have hm : 1 ≤ (-k).toNat := by omega
          have hqm : ‖q‖ ^ (-k).toNat ≤ ‖q‖ := by
            calc ‖q‖ ^ (-k).toNat ≤ ‖q‖ ^ 1 := pow_le_pow_of_le_one hqpos.le hq1.le hm
              _ = ‖q‖ := pow_one _
          have hle : ‖q‖⁻¹ ≤ ‖q ^ k‖ := by
            rw [show k = -((-k).toNat : ℤ) by omega, zpow_neg, zpow_natCast, norm_inv, norm_pow]
            exact (inv_le_inv₀ hqpos (pow_pos hqpos _)).mpr hqm
          rw [← hk, norm_mul, hnp, hqn] at hle
          linarith
        · exact absurd hk_z hk0
        · have hm : 1 ≤ k.toNat := by omega
          have hqm : ‖q‖ ^ k.toNat ≤ ‖q‖ := by
            calc ‖q‖ ^ k.toNat ≤ ‖q‖ ^ 1 := pow_le_pow_of_le_one hqpos.le hq1.le hm
              _ = ‖q‖ := pow_one _
          have hle : ‖q ^ k‖ ≤ ‖q‖ := by
            rw [show k = (k.toNat : ℤ) by omega, zpow_natCast, norm_pow]
            exact hqm
          rw [← hk, norm_mul, hnp, hqn] at hle
          linarith
  have hp₀_in_U : p₀ ∈ U := Metric.mem_ball_self (by norm_num)
  have hp₀_ne : p₀ ≠ 0 := (hU_ann p₀ hp₀_in_U).2.2
  have hθp₀ : TauCeti.qTheta q (p₀ ^ 2) ≠ 0 := by
    refine TauCeti.qTheta_ne_zero hq1 fun k hk ↦
      ne_zpow_of_norm_mem_Ioo''' hqpos hq1 (Or.inl ?_) k hk
    rw [norm_pow, hp₀_norm, hqn]; constructor <;> norm_num
  have hθp₀i : TauCeti.qTheta q (p₀ ^ 2)⁻¹ ≠ 0 := by
    refine TauCeti.qTheta_ne_zero hq1 fun k hk ↦
      ne_zpow_of_norm_mem_Ioo''' hqpos hq1 (Or.inr ?_) k hk
    rw [norm_inv, norm_pow, hp₀_norm, hqn]; constructor <;> norm_num
  have hg_an : ∀ w ∈ U, AnalyticAt ℂ g w := fun w hw ↦ by
    have hw0 := (hU_ann w hw).2.2
    obtain ⟨h1, h2, h3⟩ := hfactors_ne w hw
    have hnum_an : AnalyticAt ℂ (fun z : ℂ ↦ thetaPm q (z ^ 2)) w := by
      have hf : (fun z : ℂ ↦ thetaPm q (z ^ 2)) =
          fun z ↦ TauCeti.qTheta q (z ^ 2) * TauCeti.qTheta q (z ^ 2)⁻¹ :=
        funext fun z ↦ thetaPm_def q (z ^ 2)
      rw [hf]
      have ha1 : AnalyticAt ℂ (fun z : ℂ ↦ z ^ 2) w := (analyticAt_id (𝕜 := ℂ)).pow 2
      have ha2 : AnalyticAt ℂ (fun z : ℂ ↦ (z ^ 2)⁻¹) w := ha1.inv (pow_ne_zero 2 hw0)
      exact (AnalyticAt.comp (g := TauCeti.qTheta q) (f := fun z : ℂ ↦ z ^ 2)
        ((TauCeti.differentiableOn_qTheta hq1).analyticAt
          (isOpen_compl_singleton.mem_nhds (pow_ne_zero 2 hw0))) ha1).mul
        (AnalyticAt.comp (g := TauCeti.qTheta q) (f := fun z : ℂ ↦ (z ^ 2)⁻¹)
          ((TauCeti.differentiableOn_qTheta hq1).analyticAt
            (isOpen_compl_singleton.mem_nhds (inv_ne_zero (pow_ne_zero 2 hw0)))) ha2)
    have hden_an : AnalyticAt ℂ
        (fun z ↦ TauCeti.qTheta q (p₀ * z) * TauCeti.qTheta q (-p₀ * z) *
          TauCeti.qTheta q (-p₀ * z⁻¹)) w :=
      ((analyticAt_qTheta_mul hq1 hp₀_ne hw0).mul
        (analyticAt_qTheta_mul hq1 (neg_ne_zero.mpr hp₀_ne) hw0)).mul
        (analyticAt_qTheta_mul_inv hq1 (neg_ne_zero.mpr hp₀_ne) hw0)
    exact ((hnum_an.div hden_an (mul_ne_zero (mul_ne_zero h1 h2) h3)).div
      analyticAt_id hw0)
  have hsplit : (fun w ↦ (thetaPm q (w ^ 2) / thetaBipm q (s 0) z₀ w * f w) / w) =
      fun w ↦ g w / h w := by
    funext w
    have hbipm : thetaBipm q (s 0) z₀ w =
        (TauCeti.qTheta q (p₀ * w) * TauCeti.qTheta q (-p₀ * w) *
          TauCeti.qTheta q (-p₀ * w⁻¹)) * TauCeti.qTheta q (p₀ * w⁻¹) := by
      rw [thetaBipm_eq_prod]
      have hp1 : s 0 * z₀ = p₀ := by simp [s, z₀, p₀]; ring
      have hp2 : s 0 * z₀⁻¹ = -p₀ := by simp [s, z₀, p₀]; ring
      rw [hp1, hp2]
      ring
    dsimp only [g, h, f]
    rw [hbipm, mul_one]
    ring
  have hf_diff : DifferentiableOn ℂ
      (fun w ↦ (thetaPm q (w ^ 2) / thetaBipm q (s 0) z₀ w * f w) / w) (U \ ({p₀} : Set ℂ)) := by
    intro w hw
    rw [hsplit]
    have hne_p₀ : w ≠ p₀ := by simpa using hw.2
    have hh_ne : h w ≠ 0 := by
      intro hh0
      obtain ⟨k, hk⟩ := (TauCeti.qTheta_eq_zero_iff hq1
        (mul_ne_zero hp₀_ne (inv_ne_zero (hU_ann w hw.1).2.2))).mp hh0
      rcases eq_or_ne k 0 with rfl | hk0
      · rw [zpow_zero] at hk
        exact hne_p₀ (by
          rw [← one_mul w, ← hk, mul_assoc, inv_mul_cancel₀ (hU_ann w hw.1).2.2, mul_one])
      · rcases lt_trichotomy k 0 with hk_neg | hk_z | hk_pos
        · have hm : 1 ≤ (-k).toNat := by omega
          have hqm : ‖q‖ ^ (-k).toNat ≤ ‖q‖ := by
            calc ‖q‖ ^ (-k).toNat ≤ ‖q‖ ^ 1 := pow_le_pow_of_le_one hqpos.le hq1.le hm
              _ = ‖q‖ := pow_one _
          have hle : ‖q‖⁻¹ ≤ ‖q ^ k‖ := by
            rw [show k = -((-k).toNat : ℤ) by omega, zpow_neg, zpow_natCast, norm_inv, norm_pow]
            exact (inv_le_inv₀ hqpos (pow_pos hqpos _)).mpr hqm
          rw [← hk, norm_mul, hp₀_norm, norm_inv, hqn] at hle
          have hlo := (hU_ann w hw.1).1
          have hw0 := (hU_ann w hw.1).2.2
          have hinv_hi : ‖w‖⁻¹ < 10 / 3 := by
            rw [inv_lt_comm₀ (norm_pos_iff.mpr hw0) (by norm_num)]
            linarith [show (10 / 3 : ℝ)⁻¹ = 3 / 10 by norm_num]
          linarith
        · exact absurd hk_z hk0
        · have hm : 1 ≤ k.toNat := by omega
          have hqm : ‖q‖ ^ k.toNat ≤ ‖q‖ := by
            calc ‖q‖ ^ k.toNat ≤ ‖q‖ ^ 1 := pow_le_pow_of_le_one hqpos.le hq1.le hm
              _ = ‖q‖ := pow_one _
          have hle : ‖q ^ k‖ ≤ ‖q‖ := by
            rw [show k = (k.toNat : ℤ) by omega, zpow_natCast, norm_pow]
            exact hqm
          rw [← hk, norm_mul, hp₀_norm, norm_inv, hqn] at hle
          have hhi := (hU_ann w hw.1).2.1
          have hw0 := (hU_ann w hw.1).2.2
          have hinv_lo : 10 / 7 < ‖w‖⁻¹ := by
            rw [lt_inv_comm₀ (by norm_num) (norm_pos_iff.mpr hw0)]
            linarith [show (10 / 7 : ℝ)⁻¹ = 7 / 10 by norm_num]
          linarith
    have hden_diff :=
      (analyticAt_qTheta_mul_inv hq1 hp₀_ne (hU_ann w hw.1).2.2).differentiableAt
    exact ((hg_an w hw.1).differentiableAt.div hden_diff hh_ne).differentiableWithinAt
  have hc₀_in : TauCeti.Contour.Cycle.IsIn c₀ U := by
    rw [TauCeti.Contour.Cycle.isIn_iff, show c₀ = TauCeti.Contour.circleCycle p₀ (1 / 10) from rfl,
      TauCeti.Contour.Cycle.trace_circleCycle, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
    intro w hw
    rw [Metric.mem_sphere] at hw
    rw [Metric.mem_ball]
    linarith
  have hc₀_null : TauCeti.Contour.Cycle.IsNullHomologous c₀ U := by
    rw [TauCeti.Contour.Cycle.isNullHomologous_iff]
    intro w hw
    rw [Metric.mem_ball, not_lt] at hw
    exact TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist
      (by norm_num) (by linarith)
  have hc₀_off : ∀ w ∈ ({p₀} : Finset ℂ), w ∉ c₀.trace := by
    intro w hw htr
    rw [Finset.mem_singleton.mp hw, show c₀ = TauCeti.Contour.circleCycle p₀ (1 / 10) from rfl,
      TauCeti.Contour.Cycle.trace_circleCycle, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10),
      Metric.mem_sphere, dist_self] at htr
    norm_num at htr
  have hmero : ∀ w ∈ ({p₀} : Finset ℂ), w ∈ U →
      MeromorphicAt (fun x ↦ (thetaPm q (x ^ 2) / thetaBipm q (s 0) z₀ x * f x) / x) w := by
    intro w hw _
    rw [Finset.mem_singleton.mp hw, hsplit]
    exact (hg_an p₀ hp₀_in_U).meromorphicAt.div
      (analyticAt_qTheta_mul_inv hq1 hp₀_ne hp₀_ne).meromorphicAt
  have hres := TauCeti.Contour.Cycle.classicalResidueTheorem_nullHomologous
    (S := {p₀}) hU_open (by simpa using hf_diff) hmero hc₀_in hc₀_off hc₀_null
  have hh_an : AnalyticAt ℂ h p₀ := analyticAt_qTheta_mul_inv hq1 hp₀_ne hp₀_ne
  have hh0 : h p₀ = 0 := by dsimp only [h]; rw [mul_inv_cancel₀ hp₀_ne, TauCeti.qTheta_one]
  have hh_d := deriv_qTheta_mul_inv_at_self hq1 hp₀_ne
  have hh'_ne : deriv h p₀ ≠ 0 := by
    rw [hh_d.deriv]
    exact mul_ne_zero (inv_ne_zero hp₀_ne) (pow_ne_zero 2 (TauCeti.tprod_one_sub_pow_ne_zero hq1))
  have hint_ne : normContourInt (fun z₁ ↦ thetaPm q (z₁ ^ 2) /
      thetaBipm q (∏ i : Fin 1, s i) z₀ z₁ * f z₁) c₀ ≠ 0 := by
    simp only [Fin.prod_univ_one]
    rw [normContourInt_def, hres, Finset.sum_singleton,
      show c₀ = TauCeti.Contour.circleCycle p₀ (1 / 10) from rfl,
      TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_one_of_dist_lt
        (by rw [dist_self]; norm_num),
      one_mul, ← mul_assoc, inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_mul, hsplit,
      TauCeti.Contour.residue_div_of_zero_deriv_ne_zero (hg_an p₀ hp₀_in_U) hh_an hh0 hh'_ne]
    obtain ⟨hf1, hf2, hf3⟩ := hfactors_ne p₀ hp₀_in_U
    have hg_ne : g p₀ ≠ 0 := by
      dsimp only [g]
      rw [thetaPm_def]
      exact div_ne_zero
        (div_ne_zero (mul_ne_zero hθp₀ hθp₀i) (mul_ne_zero (mul_ne_zero hf1 hf2) hf3)) hp₀_ne
    exact div_ne_zero hg_ne hh'_ne
  have hθs0_ne : TauCeti.qTheta q (s 0 ^ 2) ≠ 0 := by
    refine TauCeti.qTheta_ne_zero hq1 fun k hk ↦
      ne_zpow_of_norm_mem_Ioo''' hqpos hq1 (Or.inl ?_) k hk
    norm_num [s, hqn]
  have hiter_eq : iterKernelInt q 1 s C f z₀ =
      TauCeti.qTheta q (q / ∏ i : Fin 1, s i ^ 2) *
        normContourInt (fun z₁ ↦ thetaPm q (z₁ ^ 2) /
          thetaBipm q (∏ i : Fin 1, s i) z₀ z₁ * f z₁) c₀ := by
    rw [iterKernelInt_succ, Fin.prod_univ_one,
      TauCeti.qTheta_div_self hq1 hq0 (pow_ne_zero 2 (hs 0)), ← normContourInt_const_mul]
    exact normContourInt_congr fun z₁ _ ↦ by
      simp only [iterKernelInt_zero, Fin.prod_univ_one, f]
      ring
  rw [pow_one, hiter_eq]
  intro heq
  have hθdiv : TauCeti.qTheta q (q / ∏ i : Fin 1, s i ^ 2) ≠ 0 := by
    rw [Fin.prod_univ_one, TauCeti.qTheta_div_self hq1 hq0 (pow_ne_zero 2 (hs 0))]
    exact hθs0_ne
  have heul1 : eulerSqHalf q = 1 :=
    mul_right_cancel₀ (mul_ne_zero hθdiv hint_ne) (by simpa using heq)
  have hlt := norm_eulerSqHalf_one_div_100_lt_one
  change ‖eulerSqHalf q‖ < 1 at hlt
  rw [heul1, norm_one] at hlt
  exact lt_irrefl _ hlt

/-- Counterexample refuting the literal Bailey-lemma line `main.tex:177`
(`I(s⁻¹) M(s) I(ts) β(z;t)` in place of `I(t⁻¹) M(s) I(ts) β(z;t)` from `main.tex:248`). -/
theorem erratum_bailey_line177_false :
    let M : ℂ → (ℂ → ℂ) → ℂ → ℂ := fun t f z ↦ t * f z
    let I : ℂ → (ℂ → ℂ) → ℂ → ℂ := fun s f z ↦ s * f z
    let α : ℂ → ℂ → ℂ := fun _ _ ↦ 1
    let β : ℂ → ℂ → ℂ := fun t _ ↦ t
    let t : ℂ := 2
    let s : ℂ := 3
    let α' : ℂ → ℂ → ℂ := fun _ ↦ I s (α t)
    let β'_lit : ℂ → ℂ → ℂ := fun _ ↦ I s⁻¹ (M s (I (t * s) (β t)))
    OpCommutes M I ∧ IsBaileyPair M α β t ∧ t ≠ 0 ∧ s ≠ 0 ∧
      β'_lit (t * s) ≠ M (t * s) (α' (t * s)) := by
  intro M I α β t s α' β'_lit
  rw [opCommutes_def]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, by norm_num [t], by norm_num [s], ?_⟩
  · intro u hu f; funext z; simp only [I]; field_simp [hu]
  · intro f; funext z; simp [I]
  · intro u v _ _ f; funext z; simp only [I]; ring
  · intro u v f; funext z; simp only [M]; ring
  · intro u v f; funext z; simp only [I, M]; ring
  · rw [isBaileyPair_def]; funext z; simp [M, α, β]
  · intro h
    have h0 := congrFun h 0
    simp only [β'_lit, M, I, β, t, s] at h0
    norm_num at h0

/-- Counterexample refuting the literal `dx/(2πi x)` dummy-variable integral in
`\eqref{flippingequation}` (`main.tex:310`) and the swapped `s ↔ s⁻¹` redefinition rule in
`\eqref{tilde1}` (`main.tex:315–316` vs `\eqref{changeofvariables3}`, `main.tex:299–303`). -/
theorem erratum_flipping_dx_literal_false :
    (let q : ℂ := 1 / 100
     let s : ℂ := 3 / 2
     let p : ℂ := 2
     let t : ℂ := 2
     let x : ℂ := Complex.I
     let u : ℂ := 4 / 5
     let C := annulusCycle (1 / 5) (4 / 5)
     let a : Fin 4 → ℂ := ![p⁻¹ * x, p⁻¹ * x⁻¹, (s * t)⁻¹ * u, (s * t)⁻¹ * u⁻¹]
     let aTilde : Fin 4 → ℂ := ![(s * p)⁻¹ * x, (s * p)⁻¹ * x⁻¹, t⁻¹ * u, t⁻¹ * u⁻¹]
     ∀ z : ℂ,
       eulerSqHalf q * normContourInt (seedIntegrand q a) C ≠
         (TauCeti.qTheta q (q / (aTilde 0 * aTilde 1)) * TauCeti.qTheta q (aTilde 2 * aTilde 3) /
           (TauCeti.qTheta q (a 0 * a 1) * TauCeti.qTheta q (q / (a 2 * a 3)))) *
           (eulerSqHalf q * normContourInt (fun _ ↦ seedIntegrand q aTilde z) C)) ∧
    (let s : ℂ := 2
     let p : ℂ := 3
     let x : ℂ := 5
     (p⁻¹ * x) * s ≠ p⁻¹ * s⁻¹ * x) := by
  refine ⟨?_, ?_⟩
  · intro q s p t x u C a aTilde z
    have hconst : normContourInt (fun _ ↦ seedIntegrand q aTilde z) C = 0 := by
      rw [normContourInt_def, show (fun y : ℂ ↦ seedIntegrand q aTilde z / y) =
          fun y ↦ seedIntegrand q aTilde z / (y - 0) by funext y; simp,
        show C = annulusCycle (1 / 5) (4 / 5) from rfl, annulusCycle_def, map_sub]
      have hcauchy : ∀ r : ℝ, 0 < r →
          TauCeti.Contour.Cycle.integral (fun y ↦ seedIntegrand q aTilde z / (y - 0))
            (TauCeti.Contour.circleCycle 0 r) =
            2 * (Real.pi : ℂ) * Complex.I *
              (TauCeti.Contour.circleCycle 0 r).windingNumber 0 * seedIntegrand q aTilde z := by
        intro r hr
        refine TauCeti.Contour.Cycle.cauchyIntegralFormula_nullHomologous isOpen_univ
          (differentiableOn_const (c := seedIntegrand q aTilde z))
          (by rw [TauCeti.Contour.Cycle.isIn_iff]; simp)
          (TauCeti.Contour.Cycle.isNullHomologous_univ _) ?_
        rw [TauCeti.Contour.Cycle.trace_circleCycle, abs_of_pos hr, Metric.mem_sphere, dist_self]
        exact hr.ne
      rw [hcauchy (4 / 5) (by norm_num), hcauchy (1 / 5) (by norm_num),
        TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (by norm_num),
        TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (by norm_num)]
      simp
    rw [hconst, mul_zero, mul_zero]
    have hw := flipping_annulus_witness
    have hq0 : q ≠ 0 := hw.1
    have hq1 : ‖q‖ < 1 := hw.2.1
    have hsep₁ := hw.2.2.1
    have hprod₁ := hw.2.2.2.1
    have hC₁ := hw.2.2.2.2.2.2.1
    have ha0 : ∀ i : Fin 4, a i ≠ 0 := fun i ↦ by
      fin_cases i <;> simp [a, p, s, t, u, x]
    rw [decoration_equation hq0 hq1 ha0 hsep₁ hprod₁ hC₁]
    have hqn : ‖q‖ = 1 / 100 := by norm_num [q]
    have hqpos : 0 < ‖q‖ := by rw [hqn]; norm_num
    have hnum_ne : TauCeti.qTheta q (q / ∏ i : Fin 4, a i) ≠ 0 := by
      refine TauCeti.qTheta_ne_zero hq1 fun k hk ↦
        ne_zpow_of_norm_mem_Ioo''' hqpos hq1 (Or.inl ?_) k hk
      simp only [Fin.prod_univ_four, a, p, s, t, u, x, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      norm_num [q, hqn]
    have hP01 : TauCeti.qTheta q (a 0 * a 1) ≠ 0 :=
      TauCeti.qTheta_ne_zero hq1 fun k hk ↦ hprod₁ 0 1 (by decide) k hk
    have hP02 : TauCeti.qTheta q (a 0 * a 2) ≠ 0 :=
      TauCeti.qTheta_ne_zero hq1 fun k hk ↦ hprod₁ 0 2 (by decide) k hk
    have hP03 : TauCeti.qTheta q (a 0 * a 3) ≠ 0 :=
      TauCeti.qTheta_ne_zero hq1 fun k hk ↦ hprod₁ 0 3 (by decide) k hk
    have hP12 : TauCeti.qTheta q (a 1 * a 2) ≠ 0 :=
      TauCeti.qTheta_ne_zero hq1 fun k hk ↦ hprod₁ 1 2 (by decide) k hk
    have hP13 : TauCeti.qTheta q (a 1 * a 3) ≠ 0 :=
      TauCeti.qTheta_ne_zero hq1 fun k hk ↦ hprod₁ 1 3 (by decide) k hk
    have hP23 : TauCeti.qTheta q (a 2 * a 3) ≠ 0 :=
      TauCeti.qTheta_ne_zero hq1 fun k hk ↦ hprod₁ 2 3 (by decide) k hk
    exact div_ne_zero hnum_ne
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hP01 hP02) hP03) hP12) hP13)
        hP23)
  · intro s p x
    norm_num [s, p, x]

end ErrataCounterexamples

end Papers.arxiv_2510_19713

end
