module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Xin, Bingzhe Hou, "Topologically
   conjugate classification of diagonal operators", arXiv:2505.00577,
   https://arxiv.org/abs/2505.00577. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00577.Homeomorphism
public import Papers.arxiv_2505_00577.RotationConjugacy

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Topological Conjugate Classification of Diagonal Operators on $\ell^p$

Formalizes Theorem `TCCD`, its Section 3 Remark (Remark 3.4), Corollary `TCCD01`, Proposition
`NTC`, and the Section 3 Example from Yue Xin and Bingzhe Hou, *Topologically conjugate
classification of diagonal operators* (`arXiv:2505.00577`), Section 3.

## Main declarations

- `Papers.arxiv_2505_00577.isTopologicallyConjugate_two_smul_of_one_lt_iInf`: Theorem `TCCD`,
  proving that every bounded diagonal operator `D_{\mathfrak{W}}` on `\ell^p` (`1 ≤ p < ∞`) with
  `\inf_n |w_n| > 1` is topologically conjugate to `2 \mathbf{I}`.
- `Papers.arxiv_2505_00577.coordSqMap`, `Papers.arxiv_2505_00577.not_surjective_coordSq_on_lp`:
  Section 3 Remark (Remark 3.4), showing that the naive coordinatewise power map
  `x \mapsto \{(x_n / |x_n|) |x_n|^2\}` maps `\ell^p` into `\ell^p` but fails to be surjective
  onto `\ell^p` (`1 ≤ p < ∞`), so it cannot define a self-homeomorphism of `\ell^p`.
- `Papers.arxiv_2505_00577.isTopologicallyConjugate_half_smul_of_pos_iInf_of_iSup_lt_one`:
  Corollary `TCCD01`, proving that every bounded invertible diagonal operator `D_{\mathfrak{W}}` on
  `\ell^p` (`1 ≤ p < ∞`) with `\inf_n |w_n| > 0` and `\sup_n |w_n| < 1` is topologically conjugate
  to `\frac{1}{2} \mathbf{I}`.
- `Papers.arxiv_2505_00577.not_isTopologicallyConjugate_of_iInf_eq_one`: Proposition `NTC`,
  proving that no bounded diagonal operator with `\inf_n |w_n| = 1` is topologically conjugate to
  any bounded diagonal operator with `\inf_n |t_n| > 1`.
- `Papers.arxiv_2505_00577.example_not_isTopologicallyConjugate_two_smul`: Section 3 Example,
  showing that `D_{\{1 + 1/(n+1)\}}` and `2 \mathbf{I}` are not topologically conjugate.

## Source correspondence

- Theorem `TCCD` (`diagonal_operators.tex:544-557`):
  `isTopologicallyConjugate_two_smul_of_one_lt_iInf`.
- Section 3 Remark (Remark 3.4, `diagonal_operators.tex:559-569`): `coordSq_memℓp`, `coordSqMap`,
  `not_surjective_coordSq_on_lp`.
- Corollary `TCCD01` (`diagonal_operators.tex:574-576`):
  `isTopologicallyConjugate_half_smul_of_pos_iInf_of_iSup_lt_one`.
- Proposition `NTC` (`diagonal_operators.tex:580-611`):
  `not_isTopologicallyConjugate_of_iInf_eq_one`.
- Section 3 Example (`diagonal_operators.tex:613-615`):
  `example_not_isTopologicallyConjugate_two_smul`.
-/

@[expose] public section

namespace Papers.arxiv_2505_00577

open Filter Function Topology
open scoped ENNReal NNReal lp

/-! ### 1. Theorem `TCCD`: Classification when $\inf_n |w_n| > 1$ -/

section TheoremTCCD

private lemma bddBelow_range_norm (w : ℕ → ℂ) :
    BddBelow (Set.range fun n : ℕ ↦ ‖w n‖) :=
  ⟨0, by rintro _ ⟨n, rfl⟩; exact norm_nonneg _⟩

private lemma isTopologicallyConjugate_smul_id_of_one_lt
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    IsTopologicallyConjugate
      ((a : ℂ) • ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) p))
      ((b : ℂ) • ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) p)) := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hb0 : 0 < b := ha0.trans_le hab
  have hloga : 0 < Real.log a := Real.log_pos ha
  let c : ℝ := Real.log b / Real.log a
  have hc1 : 1 ≤ c := (one_le_div hloga).mpr (Real.log_le_log ha0 hab)
  have hs : IsValidExponentSeq (fun _ : ℕ ↦ c) :=
    ⟨fun _ ↦ hc1, ⟨c, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩⟩
  have hac : a ^ c = b := by
    dsimp [c]
    rw [Real.rpow_def_of_pos ha0, mul_div_cancel₀ _ hloga.ne', Real.exp_log hb0]
  have hw : BddAbove (Set.range fun _ : ℕ ↦ ‖((a ^ c : ℝ) : ℂ)‖) :=
    ⟨‖((a ^ c : ℝ) : ℂ)‖, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩
  have hsemi := isTopologicallyConjugate_rpow_smul_diagonalOp_absSeq hp hs ha0 hw
  have hdiag :
      diagonalOp p (fun _ : ℕ ↦ ((a ^ c : ℝ) : ℂ)) hw =
        (b : ℂ) • ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) p) := by
    have hseq : (fun _ : ℕ ↦ ((a ^ c : ℝ) : ℂ)) = fun _ : ℕ ↦ (b : ℂ) := by
      ext _; simp [hac]
    calc
      diagonalOp p (fun _ : ℕ ↦ ((a ^ c : ℝ) : ℂ)) hw
        = diagonalOp p (fun _ : ℕ ↦ (b : ℂ)) (by simp) := by
          ext x n; simp [diagonalOp_apply, hac]
      _ = (b : ℂ) • ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) p) :=
          (scalar_smul_id_eq_diagonalOp p (b : ℂ) _).symm
  rw [hdiag] at hsemi
  exact isTopologicallyConjugate_iff.mpr ⟨nonlinearHomeomorph p hp (fun _ ↦ c) hs, hsemi⟩

/-- **Theorem `TCCD`** (`arXiv:2505.00577`, Section 3): for `1 ≤ p < ∞`, every bounded diagonal
operator `D_{\mathfrak{W}}` on `\ell^p` satisfying `\inf_n |w_n| > 1` is topologically conjugate
to `2 \mathbf{I}`. -/
theorem isTopologicallyConjugate_two_smul_of_one_lt_iInf
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (w : ℕ → ℂ) (hw : BddAbove (Set.range fun n ↦ ‖w n‖))
    (hinf : 1 < ⨅ n : ℕ, ‖w n‖) :
    IsTopologicallyConjugate (diagonalOp p w hw)
      ((2 : ℂ) • ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) p)) := by
  set ρ : ℝ := ⨅ n : ℕ, ‖w n‖
  have hρ1 : 1 < ρ := hinf
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ1
  have hlogρ : 0 < Real.log ρ := Real.log_pos hρ1
  have hρ_le : ∀ n : ℕ, ρ ≤ ‖w n‖ := fun n ↦ ciInf_le (bddBelow_range_norm w) n
  have hw1 : ∀ n : ℕ, ‖w n‖ ≠ 1 := fun n ↦ (hρ1.trans_le (hρ_le n)).ne'
  let s : ℕ → ℝ := fun n ↦ Real.log ‖w n‖ / Real.log ρ
  obtain ⟨K, _, hK⟩ := exists_nonneg_upper_bound hw
  have hK_pos : 0 < K := (zero_lt_one.trans hρ1).trans_le ((hρ_le 0).trans (hK 0))
  have hs : IsValidExponentSeq s := by
    refine ⟨fun n ↦ ?_, ⟨Real.log K / Real.log ρ, ?_⟩⟩
    · exact (one_le_div hlogρ).mpr (Real.log_le_log hρ0 (hρ_le n))
    · rintro _ ⟨n, rfl⟩
      have hwn_pos : 0 < ‖w n‖ := hρ0.trans_le (hρ_le n)
      exact div_le_div_of_nonneg_right (Real.log_le_log hwn_pos (hK n)) hlogρ.le
  have hrpow : ∀ n : ℕ, ((ρ ^ (s n) : ℝ) : ℂ) = absSeq w n := by
    intro n
    have hwn_pos : 0 < ‖w n‖ := hρ0.trans_le (hρ_le n)
    rw [absSeq_apply]
    congr 1
    dsimp [s]
    rw [Real.rpow_def_of_pos hρ0, mul_div_cancel₀ _ hlogρ.ne', Real.exp_log hwn_pos]
  have hw_rpow : BddAbove (Set.range fun n ↦ ‖((ρ ^ (s n) : ℝ) : ℂ)‖) := by
    simpa only [hrpow] using bddAbove_norm_absSeq hw
  have hsemi_ρ := isTopologicallyConjugate_rpow_smul_diagonalOp_absSeq hp hs hρ0 hw_rpow
  have hdiag_abs :
      diagonalOp p (fun n ↦ ((ρ ^ (s n) : ℝ) : ℂ)) hw_rpow =
        diagonalOp p (absSeq w) (bddAbove_norm_absSeq hw) := by
    ext x n; simp [diagonalOp_apply, hrpow n]
  rw [hdiag_abs] at hsemi_ρ
  have h_ρ_abs :
      IsTopologicallyConjugate
        ((ρ : ℂ) • ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) p))
        (diagonalOp p (absSeq w) (bddAbove_norm_absSeq hw)) :=
    isTopologicallyConjugate_iff.mpr ⟨nonlinearHomeomorph p hp s hs, hsemi_ρ⟩
  have h_ρ_two :
      IsTopologicallyConjugate
        ((ρ : ℂ) • ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) p))
        ((2 : ℂ) • ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) p)) := by
    rcases le_or_gt ρ 2 with hle | hgt
    · exact isTopologicallyConjugate_smul_id_of_one_lt p hp hρ1 hle
    · exact (isTopologicallyConjugate_smul_id_of_one_lt p hp one_lt_two hgt.le).symm
  exact (isTopologicallyConjugate_diagonalOp_absSeq p hp w hw hw1).trans
    (h_ρ_abs.symm.trans h_ρ_two)

end TheoremTCCD

/-! ### 2. Section 3 Remark (Remark 3.4): Failure of naive coordinatewise powers on $\ell^p$ -/

section NaiveCoordinatePowerRemark

private lemma norm_coordSq (z : ℂ) :
    ‖unitPhase z * ((‖z‖ ^ (2 : ℝ) : ℝ) : ℂ)‖ = ‖z‖ ^ (2 : ℝ) := by
  by_cases hz : z = 0
  · simp [hz, Real.zero_rpow (two_ne_zero : (2 : ℝ) ≠ 0)]
  · rw [norm_mul, norm_unitPhase_of_ne_zero hz, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]

/-- For `1 ≤ p < ∞`, the coordinatewise square map `x \mapsto \{(x_n / |x_n|) |x_n|^2\}`
preserves `\ell^p` membership. -/
theorem coordSq_memℓp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (x : lp (fun _ : ℕ ↦ ℂ) p) :
    Memℓp (fun n : ℕ ↦ unitPhase (x n) * ((‖x n‖ ^ (2 : ℝ) : ℝ) : ℂ)) p := by
  have hp_ne : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos hp_ne hp
  refine memℓp_gen ?_
  refine Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (fun n ↦ ?_)
    (((lp.memℓp x).summable hp0).mul_left (‖x‖ ^ p.toReal))
  rw [norm_coordSq]
  have hle : ‖x n‖ ^ (2 : ℝ) ≤ ‖x‖ * ‖x n‖ := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
    exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm hp_ne x n) (norm_nonneg _)
  calc
    (‖x n‖ ^ (2 : ℝ)) ^ p.toReal ≤ (‖x‖ * ‖x n‖) ^ p.toReal :=
      Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hle hp0.le
    _ = ‖x‖ ^ p.toReal * ‖x n‖ ^ p.toReal := Real.mul_rpow (norm_nonneg _) (norm_nonneg _)

/-- The naive coordinatewise square map `x \mapsto \{(x_n / |x_n|) |x_n|^2\}` on `\ell^p`
(`1 ≤ p < ∞`), illustrating Section 3 Remark 3.4 of `arXiv:2505.00577`. -/
noncomputable def coordSqMap (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (x : lp (fun _ : ℕ ↦ ℂ) p) : lp (fun _ : ℕ ↦ ℂ) p :=
  ⟨fun n : ℕ ↦ unitPhase (x n) * ((‖x n‖ ^ (2 : ℝ) : ℝ) : ℂ), coordSq_memℓp hp x⟩

@[simp, grind =]
lemma coordSqMap_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (x : lp (fun _ : ℕ ↦ ℂ) p) (n : ℕ) :
    coordSqMap p hp x n = unitPhase (x n) * ((‖x n‖ ^ (2 : ℝ) : ℝ) : ℂ) := rfl

/-- **Section 3 Remark (Remark 3.4)** (`arXiv:2505.00577`, Section 3): unlike the
finite-dimensional case, the naive coordinatewise power map
`x \mapsto \{(x_n / |x_n|) |x_n|^{s_n}\}` fails to define a self-homeomorphism of `\ell^p`
(`1 ≤ p < ∞`). Remark 3.4 in the source comments that this naive map fails to be continuous on
`\ell^p`; for bounded exponents `s_n ≥ 1` (exemplified here by `s_n = 2`), `coordSqMap` maps
`\ell^p` into `\ell^p` (`coordSq_memℓp`), yet fails to be surjective onto `\ell^p`
(equivalently, its formal coordinatewise inverse with exponents `1 / s_n` does not map `\ell^p`
into `\ell^p`), since `y_n = (n + 1)^{-2/p}` lies in `\ell^p` while its formal coordinatewise
preimage has `|x_n|^p = (n + 1)^{-1}` (divergent harmonic series). -/
theorem not_surjective_coordSq_on_lp
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    ¬ Function.Surjective (coordSqMap p hp) := by
  intro hsurj
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  let ySeq : ℕ → ℂ := fun n ↦ ((((n : ℝ) + 1) ^ (-2 / p.toReal) : ℝ) : ℂ)
  have hy_norm : ∀ n : ℕ, ‖ySeq n‖ = ((n : ℝ) + 1) ^ (-2 / p.toReal) := by
    intro n
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    dsimp [ySeq]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hn_pos.le _)]
  have hy_mem : Memℓp ySeq p := by
    refine memℓp_gen ?_
    have hterm :
        (fun n : ℕ ↦ ‖ySeq n‖ ^ p.toReal) = fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-2 : ℝ) := by
      ext n
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [hy_norm n, ← Real.rpow_mul hn_pos.le, div_mul_cancel₀ _ hp0.ne']
    rw [hterm]
    have hsum0 : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-2 : ℝ)) :=
      Real.summable_nat_rpow.mpr (by norm_num)
    simpa only [Nat.cast_add_one] using (summable_nat_add_iff 1).mpr hsum0
  let y : lp (fun _ : ℕ ↦ ℂ) p := ⟨ySeq, hy_mem⟩
  obtain ⟨x, hx⟩ := hsurj y
  have hx_norm : ∀ n : ℕ, ‖x n‖ ^ p.toReal = ((n : ℝ) + 1)⁻¹ := by
    intro n
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hcoord : ‖coordSqMap p hp x n‖ = ‖y n‖ :=
      congrArg (fun u : lp (fun _ : ℕ ↦ ℂ) p ↦ ‖u n‖) hx
    rw [coordSqMap_apply, norm_coordSq] at hcoord
    change ‖x n‖ ^ (2 : ℝ) = ‖ySeq n‖ at hcoord
    rw [hy_norm n] at hcoord
    calc
      ‖x n‖ ^ p.toReal = (‖x n‖ ^ (2 : ℝ)) ^ (p.toReal / 2) := by
        rw [← Real.rpow_mul (norm_nonneg _)]
        congr 1
        ring
      _ = (((n : ℝ) + 1) ^ (-2 / p.toReal)) ^ (p.toReal / 2) := by rw [hcoord]
      _ = ((n : ℝ) + 1) ^ ((-2 / p.toReal) * (p.toReal / 2)) :=
        (Real.rpow_mul hn_pos.le _ _).symm
      _ = ((n : ℝ) + 1) ^ (-1 : ℝ) := by
        congr 1
        field_simp [hp0.ne']
      _ = ((n : ℝ) + 1)⁻¹ := Real.rpow_neg_one _
  have hsum_x : Summable (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) := by
    have hlp := (lp.memℓp x).summable hp0
    simpa only [hx_norm] using hlp
  have hsum_harm : Summable (fun n : ℕ ↦ (n : ℝ)⁻¹) :=
    (summable_nat_add_iff 1).mp (by simpa only [Nat.cast_add_one] using hsum_x)
  exact Real.not_summable_natCast_inv hsum_harm

end NaiveCoordinatePowerRemark

/-! ### 3. Corollary `TCCD01`: Contractive invertible diagonal operators -/

section CorollaryTCCD01

/-- **Corollary `TCCD01`** (`arXiv:2505.00577`, Section 3): for `1 ≤ p < ∞`, every bounded
invertible diagonal operator `D_{\mathfrak{W}}` on `\ell^p` satisfying `\inf_n |w_n| > 0` and
`\sup_n |w_n| < 1` is topologically conjugate to `\frac{1}{2} \mathbf{I}`. -/
theorem isTopologicallyConjugate_half_smul_of_pos_iInf_of_iSup_lt_one
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (w : ℕ → ℂ) (hw : BddAbove (Set.range fun n ↦ ‖w n‖))
    (hinf : 0 < ⨅ n : ℕ, ‖w n‖) (hsup : ⨆ n : ℕ, ‖w n‖ < 1) :
    IsTopologicallyConjugate (diagonalOp p w hw)
      (((1 / 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) p)) := by
  set m : ℝ := ⨅ n : ℕ, ‖w n‖
  set M : ℝ := ⨆ n : ℕ, ‖w n‖
  have hm0 : 0 < m := hinf
  have hM1 : M < 1 := hsup
  have hm_le : ∀ n : ℕ, m ≤ ‖w n‖ := fun n ↦ ciInf_le (bddBelow_range_norm w) n
  have hle_M : ∀ n : ℕ, ‖w n‖ ≤ M := fun n ↦ le_ciSup hw n
  have hM0 : 0 < M := hm0.trans_le ((hm_le 0).trans (hle_M 0))
  have hw_ne : ∀ n : ℕ, w n ≠ 0 := fun n ↦
    norm_ne_zero_iff.mp (hm0.trans_le (hm_le n)).ne'
  let wInv : ℕ → ℂ := fun n ↦ (w n)⁻¹
  have hwInv : BddAbove (Set.range fun n ↦ ‖wInv n‖) := by
    refine ⟨m⁻¹, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp [wInv]
    rw [norm_inv]
    exact inv_anti₀ hm0 (hm_le n)
  have hinv_inf : 1 < ⨅ n : ℕ, ‖wInv n‖ := by
    have h1M : 1 < M⁻¹ := (one_lt_inv₀ hM0).mpr hM1
    refine h1M.trans_le (le_ciInf fun n ↦ ?_)
    dsimp [wInv]
    rw [norm_inv]
    exact inv_anti₀ (hm0.trans_le (hm_le n)) (hle_M n)
  obtain ⟨h, hsemi⟩ := isTopologicallyConjugate_iff.mp
    (isTopologicallyConjugate_two_smul_of_one_lt_iInf p hp wInv hwInv hinv_inf)
  refine isTopologicallyConjugate_iff.mpr ⟨h, fun x ↦ ?_⟩
  have hinv_comp : diagonalOp p wInv hwInv (diagonalOp p w hw x) = x := by
    ext n
    simp only [diagonalOp_apply, wInv]
    rw [← mul_assoc, inv_mul_cancel₀ (hw_ne n), one_mul]
  have hstep : h x = (2 : ℂ) • h (diagonalOp p w hw x) := by
    have h0 := hsemi (diagonalOp p w hw x)
    rw [hinv_comp] at h0
    simpa only [smul_apply, ContinuousLinearMap.id_apply] using h0
  simp only [smul_apply, ContinuousLinearMap.id_apply]
  calc
    h (diagonalOp p w hw x) = (1 : ℂ) • h (diagonalOp p w hw x) := (one_smul _ _).symm
    _ = (((1 / 2 : ℝ) : ℂ) * (2 : ℂ)) • h (diagonalOp p w hw x) := by
        congr 1
        push_cast
        norm_num
    _ = ((1 / 2 : ℝ) : ℂ) • ((2 : ℂ) • h (diagonalOp p w hw x)) := mul_smul _ _ _
    _ = ((1 / 2 : ℝ) : ℂ) • h x := by rw [← hstep]

end CorollaryTCCD01

/-! ### 4. Proposition `NTC`: Necessity of $\inf_n |w_n| > 1$ -/

section PropositionNTC

private lemma norm_lp_single_one (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (n : ℕ) :
    ‖lp.single (E := fun _ : ℕ ↦ ℂ) p n 1‖ = 1 := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  have hrpow : ‖lp.single (E := fun _ : ℕ ↦ ℂ) p n 1‖ ^ p.toReal = 1 := by
    rw [lp.norm_rpow_eq_tsum hp0]
    have hcoord :
        ∀ m : ℕ, ‖(lp.single (E := fun _ : ℕ ↦ ℂ) p n 1) m‖ ^ p.toReal =
          if m = n then 1 else 0 := by
      intro m
      by_cases hm : m = n <;> simp [lp.single_apply, hm, Real.zero_rpow hp0.ne']
    simp only [hcoord, tsum_ite_eq n (fun _ : ℕ ↦ (1 : ℝ))]
  calc
    ‖lp.single (E := fun _ : ℕ ↦ ℂ) p n 1‖ =
        (‖lp.single (E := fun _ : ℕ ↦ ℂ) p n 1‖ ^ p.toReal) ^ (1 / p.toReal) := by
      rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
    _ = (1 : ℝ) ^ (1 / p.toReal) := by rw [hrpow]
    _ = 1 := Real.one_rpow _

private lemma diagonalOp_smul_lp_single (p : ℝ≥0∞) [Fact (1 ≤ p)] (w : ℕ → ℂ)
    (hw : BddAbove (Set.range fun n ↦ ‖w n‖)) (n : ℕ) (c : ℂ) :
    diagonalOp p w hw (c • lp.single (E := fun _ : ℕ ↦ ℂ) p n 1) =
      (w n * c) • lp.single (E := fun _ : ℕ ↦ ℂ) p n 1 := by
  ext m
  by_cases hm : m = n
  · subst hm
    simp [diagonalOp_apply, lp.single_apply, mul_comm]
  · simp [diagonalOp_apply, lp.single_apply, hm]

private lemma diagonalOp_iterate_smul_lp_single (p : ℝ≥0∞) [Fact (1 ≤ p)] (w : ℕ → ℂ)
    (hw : BddAbove (Set.range fun n ↦ ‖w n‖)) (k n : ℕ) (c : ℂ) :
    ((diagonalOp p w hw)^[k]) (c • lp.single (E := fun _ : ℕ ↦ ℂ) p n 1) =
      ((w n) ^ k * c) • lp.single (E := fun _ : ℕ ↦ ℂ) p n 1 := by
  ext m
  by_cases hm : m = n
  · subst hm
    simp [diagonalOp_iterate_apply, lp.single_apply, mul_comm]
  · simp [diagonalOp_iterate_apply, lp.single_apply, hm]

private lemma two_smul_id_iterate_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ)
    (y : lp (fun _ : ℕ ↦ ℂ) p) :
    (((2 : ℂ) • ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) p))^[k]) y = (2 : ℂ) ^ k • y := by
  induction k generalizing y with
  | zero => simp
  | succ k ih =>
    simp only [Function.iterate_succ', Function.comp_apply, ih, smul_apply,
      ContinuousLinearMap.id_apply, smul_smul, pow_succ']

private lemma exists_nat_lt_two_pow (M : ℝ) : ∃ k : ℕ, M < (2 : ℝ) ^ k := by
  have hlt : ∀ k : ℕ, (k : ℝ) < (2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ one_le_two
      rw [Nat.cast_add_one, pow_succ']
      linarith
  refine ⟨Nat.floor (max M 0) + 1, ?_⟩
  have h1 : M ≤ max M 0 := le_max_left M 0
  have h2 : max M 0 < ((Nat.floor (max M 0) + 1 : ℕ) : ℝ) := by
    simpa only [Nat.cast_add_one] using Nat.lt_floor_add_one (max M 0)
  exact (h1.trans_lt h2).trans (hlt _)

private lemma semiconj_two_smul_map_zero {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {w : ℕ → ℂ} {hw : BddAbove (Set.range fun n ↦ ‖w n‖)}
    {h : lp (fun _ : ℕ ↦ ℂ) p ≃ₜ lp (fun _ : ℕ ↦ ℂ) p}
    (hsemi : Function.Semiconj h (diagonalOp p w hw)
      ((2 : ℂ) • ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) p))) :
    h 0 = 0 := by
  have h0 : h (diagonalOp p w hw 0) =
      ((2 : ℂ) • ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) p)) (h 0) := hsemi 0
  rw [map_zero] at h0
  simp only [smul_apply, ContinuousLinearMap.id_apply] at h0
  have hsub : ((2 : ℂ) - 1) • h 0 = 0 := by
    rw [sub_smul, one_smul, ← h0, sub_self]
  have htwo1 : (2 : ℂ) - 1 = 1 := by norm_num
  rwa [htwo1, one_smul] at hsub

private theorem not_isTopologicallyConjugate_two_smul_of_iInf_eq_one
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (w : ℕ → ℂ) (hw : BddAbove (Set.range fun n ↦ ‖w n‖))
    (hw_inf : ⨅ n : ℕ, ‖w n‖ = 1) :
    ¬ IsTopologicallyConjugate (diagonalOp p w hw)
        ((2 : ℂ) • ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) p)) := by
  intro hconj
  obtain ⟨h, hsemi⟩ := isTopologicallyConjugate_iff.mp hconj
  have hh0 : h 0 = 0 := semiconj_two_smul_map_zero hsemi
  have hiter :
      ∀ (k : ℕ) (x : lp (fun _ : ℕ ↦ ℂ) p),
        ‖h (((diagonalOp p w hw)^[k]) x)‖ = (2 : ℝ) ^ k * ‖h x‖ := by
    intro k x
    have hk := semiconj_iterate hsemi k x
    rw [two_smul_id_iterate_apply] at hk
    rw [hk, norm_smul, norm_pow, Complex.norm_ofNat]
  by_cases hex : ∃ n : ℕ, ‖w n‖ = 1
  · obtain ⟨n₀, hn₀⟩ := hex
    let e : lp (fun _ : ℕ ↦ ℂ) p := lp.single (E := fun _ : ℕ ↦ ℂ) p n₀ 1
    let K : Set (lp (fun _ : ℕ ↦ ℂ) p) :=
      (fun z : ℂ ↦ z • e) '' Metric.sphere (0 : ℂ) 1
    have hK_compact : IsCompact K :=
      (isCompact_sphere (0 : ℂ) 1).image (continuous_id.smul continuous_const)
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp (hK_compact.image h.continuous).isBounded
    have heK : e ∈ K := ⟨1, by simp, one_smul _ e⟩
    have hK_inv : ∀ u ∈ K, diagonalOp p w hw u ∈ K := by
      rintro _ ⟨z, hz, rfl⟩
      have hz1 : ‖z‖ = 1 := by simpa using hz
      refine ⟨w n₀ * z, ?_, (diagonalOp_smul_lp_single p w hw n₀ z).symm⟩
      simp [hn₀, hz1]
    have hiterK : ∀ k : ℕ, ((diagonalOp p w hw)^[k]) e ∈ K := by
      intro k
      induction k with
      | zero => exact heK
      | succ k ih =>
        rw [Function.iterate_succ', Function.comp_apply]
        exact hK_inv _ ih
    have hhe_zero : h e = 0 := by
      by_contra hne
      have hhe_pos : 0 < ‖h e‖ := norm_pos_iff.mpr hne
      obtain ⟨k, hk⟩ := exists_nat_lt_two_pow (R / ‖h e‖)
      have hle : (2 : ℝ) ^ k * ‖h e‖ ≤ R := by
        rw [← hiter k e]
        exact hR _ ⟨((diagonalOp p w hw)^[k]) e, hiterK k, rfl⟩
      have hlt : R < (2 : ℝ) ^ k * ‖h e‖ := (div_lt_iff₀ hhe_pos).mp hk
      linarith
    have he_zero : e = 0 := h.injective (hhe_zero.trans hh0.symm)
    have hnorm1 := norm_lp_single_one p hp n₀
    change ‖e‖ = 1 at hnorm1
    rw [he_zero, norm_zero] at hnorm1
    exact zero_ne_one hnorm1
  · push Not at hex
    have hw_gt1 : ∀ n : ℕ, 1 < ‖w n‖ := fun n ↦
      lt_of_le_of_ne (hw_inf ▸ ciInf_le (bddBelow_range_norm w) n) (hex n).symm
    obtain ⟨r₁, hr₁_pos, hr₁⟩ :=
      Metric.continuousAt_iff.mp (h.continuous.continuousAt (x := 0)) 1 zero_lt_one
    let ε : ℝ := r₁ / 3
    have hε_pos : 0 < ε := by positivity
    have h2ε_lt : 2 * ε < r₁ := by dsimp [ε]; linarith
    have hball_eps : ∀ x : lp (fun _ : ℕ ↦ ℂ) p, ‖x‖ ≤ 2 * ε → ‖h x‖ < 1 := by
      intro x hx
      have hdist : dist x 0 < r₁ := by
        rw [dist_zero_right]
        exact hx.trans_lt h2ε_lt
      simpa [dist_zero_right, hh0] using hr₁ hdist
    have hh0_symm : h.symm 0 = 0 := h.injective (by simp [hh0])
    obtain ⟨r₂, hr₂_pos, hr₂⟩ :=
      Metric.continuousAt_iff.mp (h.symm.continuous.continuousAt (x := 0)) ε hε_pos
    let δ : ℝ := r₂ / 2
    have hδ_pos : 0 < δ := by positivity
    have hδ_lt : δ < r₂ := by dsimp [δ]; linarith
    have hball_delta : ∀ x : lp (fun _ : ℕ ↦ ℂ) p, ε ≤ ‖x‖ → δ < ‖h x‖ := by
      intro x hx
      by_contra hle
      push Not at hle
      have hdist : dist (h x) 0 < r₂ := by
        rw [dist_zero_right]
        exact hle.trans_lt hδ_lt
      have hlt := hr₂ hdist
      rw [hh0_symm, h.symm_apply_apply, dist_zero_right] at hlt
      linarith
    obtain ⟨k₀, hk₀⟩ := exists_nat_lt_two_pow (1 / δ)
    let k : ℕ := k₀ + 1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hk_two : 1 / δ < (2 : ℝ) ^ k :=
      hk₀.trans_le (pow_le_pow_right₀ one_le_two (Nat.le_succ k₀))
    have hroot_gt1 : (1 : ℝ) < (2 : ℝ) ^ (1 / (k : ℝ)) :=
      Real.one_lt_rpow one_lt_two (by positivity)
    have hinf_lt : ⨅ n : ℕ, ‖w n‖ < (2 : ℝ) ^ (1 / (k : ℝ)) := hw_inf.trans_lt hroot_gt1
    obtain ⟨n_k, hn_k⟩ := exists_lt_of_ciInf_lt hinf_lt
    have hwnk_pow : ‖w n_k‖ ^ k ≤ 2 := by
      have hpow_le : ‖w n_k‖ ^ k ≤ ((2 : ℝ) ^ (1 / (k : ℝ))) ^ k :=
        pow_le_pow_left₀ (norm_nonneg _) hn_k.le k
      refine hpow_le.trans_eq ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, one_div_mul_cancel hk_pos.ne',
        Real.rpow_one]
    let c_k : ℂ := (ε : ℂ)
    let x_k : lp (fun _ : ℕ ↦ ℂ) p := c_k • lp.single (E := fun _ : ℕ ↦ ℂ) p n_k 1
    have hck : ‖c_k‖ = ε := by
      dsimp [c_k]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε_pos]
    have hxk_norm : ‖x_k‖ = ε := by
      dsimp [x_k]
      rw [norm_smul, norm_lp_single_one p hp n_k, mul_one, hck]
    have hxk_iter_norm : ‖((diagonalOp p w hw)^[k]) x_k‖ ≤ 2 * ε := by
      dsimp [x_k]
      rw [diagonalOp_iterate_smul_lp_single, norm_smul, norm_lp_single_one p hp n_k, mul_one,
        norm_mul, norm_pow, hck]
      exact mul_le_mul_of_nonneg_right hwnk_pow hε_pos.le
    have hlt_one : ‖h (((diagonalOp p w hw)^[k]) x_k)‖ < 1 := hball_eps _ hxk_iter_norm
    have hgt_one : 1 < ‖h (((diagonalOp p w hw)^[k]) x_k)‖ := by
      rw [hiter k x_k]
      have hδ_lt' : δ < ‖h x_k‖ := hball_delta x_k (hxk_norm ▸ le_rfl)
      have h1_lt : 1 < (2 : ℝ) ^ k * δ := (div_lt_iff₀ hδ_pos).mp hk_two
      exact h1_lt.trans (mul_lt_mul_of_pos_left hδ_lt' (by positivity))
    linarith

/-- **Proposition `NTC`** (`arXiv:2505.00577`, Section 3): for `1 ≤ p < ∞`, if `D_{\mathfrak{W}}`
and `D_{\mathfrak{T}}` are bounded diagonal operators on `\ell^p` with `\inf_n |w_n| = 1` and
`\inf_n |t_n| > 1`, then `D_{\mathfrak{W}}` and `D_{\mathfrak{T}}` are not topologically
conjugate. -/
theorem not_isTopologicallyConjugate_of_iInf_eq_one
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (w : ℕ → ℂ) (hw : BddAbove (Set.range fun n ↦ ‖w n‖))
    (t : ℕ → ℂ) (ht : BddAbove (Set.range fun n ↦ ‖t n‖))
    (hw_inf : ⨅ n : ℕ, ‖w n‖ = 1) (ht_inf : 1 < ⨅ n : ℕ, ‖t n‖) :
    ¬ IsTopologicallyConjugate (diagonalOp p w hw) (diagonalOp p t ht) := by
  intro hwt
  have ht2 := isTopologicallyConjugate_two_smul_of_one_lt_iInf p hp t ht ht_inf
  exact not_isTopologicallyConjugate_two_smul_of_iInf_eq_one p hp w hw hw_inf (hwt.trans ht2)

end PropositionNTC

/-! ### 5. Section 3 Example: $w_n = 1 + 1/(n+1)$ -/

section SectionThreeExample

/-- **Section 3 Example** (`arXiv:2505.00577`, Section 3): for `1 ≤ p < ∞` and
`w_n = 1 + 1/(n + 1)`, `\inf_n |w_n| = 1`, so `D_{\mathfrak{W}}` is not topologically
conjugate to `2 \mathbf{I}` on `\ell^p`. -/
theorem example_not_isTopologicallyConjugate_two_smul
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    let w : ℕ → ℂ := fun n ↦ ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)
    have hw : BddAbove (Set.range fun n ↦ ‖w n‖) :=
      ⟨2, by
        rintro _ ⟨n, rfl⟩
        have hpos : (0 : ℝ) < 1 + 1 / ((n : ℝ) + 1) := by positivity
        simp only [w, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
        have h1 : 1 / ((n : ℝ) + 1) ≤ 1 :=
          div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
        linarith⟩
    ¬ IsTopologicallyConjugate (diagonalOp p w hw)
        ((2 : ℂ) • ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) p)) := by
  intro w hw
  let t : ℕ → ℂ := fun _ ↦ (2 : ℂ)
  have ht : BddAbove (Set.range fun n ↦ ‖t n‖) := ⟨2, by rintro _ ⟨_, rfl⟩; simp [t]⟩
  have hw_norm : ∀ n : ℕ, ‖w n‖ = 1 + 1 / ((n : ℝ) + 1) := by
    intro n
    dsimp [w]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hw_inf : ⨅ n : ℕ, ‖w n‖ = 1 := by
    refine le_antisymm ?_ (le_ciInf fun n ↦ ?_)
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let N : ℕ := Nat.floor (1 / ε) + 1
      have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have hN_gt : 1 / ε < (N : ℝ) + 1 := by
        have hfl : 1 / ε < (N : ℝ) := by
          simpa only [N, Nat.cast_add_one] using Nat.lt_floor_add_one (1 / ε)
        linarith
      have hdiv_lt : 1 / ((N : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ hN_pos]
        have h1 : 1 < ε * ((N : ℝ) + 1) := by
          have := (div_lt_iff₀ hε).mp hN_gt
          linarith
        linarith
      calc
        ⨅ n : ℕ, ‖w n‖ ≤ ‖w N‖ := ciInf_le (bddBelow_range_norm w) N
        _ = 1 + 1 / ((N : ℝ) + 1) := hw_norm N
        _ ≤ 1 + ε := by linarith
    · rw [hw_norm n]
      linarith [show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) by positivity]
  have ht_inf : 1 < ⨅ n : ℕ, ‖t n‖ := by
    have h2 : (2 : ℝ) ≤ ⨅ n : ℕ, ‖t n‖ := le_ciInf fun _ ↦ by simp [t]
    linarith
  have hnot := not_isTopologicallyConjugate_of_iInf_eq_one p hp w hw t ht hw_inf ht_inf
  have ht_eq :
      diagonalOp p t ht = (2 : ℂ) • ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) p) :=
    (scalar_smul_id_eq_diagonalOp p (2 : ℂ) ht).symm
  rwa [ht_eq] at hnot

end SectionThreeExample

end Papers.arxiv_2505_00577
