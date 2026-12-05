module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yu-Shin Huang, Chao Tian, Krishna Narayanan, and Lizhong Zheng, "Relatively-Secure LLM-Based
Steganography via Constrained Markov Decision Processes", arXiv:2502.01827 (v1),
https://arxiv.org/abs/2502.01827v1. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2502_01827.DiffSideCoupled

/-!
# Different-Side Optimal Policy (Theorem 3)

Closed-form and coupled optimal policy across all three budget regimes $[0, b_l')$, $[b_l', b_h']$,
and $(b_h', \infty)$ for the opposite-side transition quadrant $p_0 < \frac{1}{2} \le p_1$,
global optimality for $\mathbf{P2}$ and $\mathbf{P1}$, strict uniqueness, and instantiation on
`benchmarkDiffSideCMDP` (`arXiv:2502.01827v1`, Section III.B Theorem 3 `\label{thm:p0p1diffside}`
and Appendix B.2 `\label{pf:thm3}`).

## Main declarations

* `Papers.arxiv_2502_01827.diffSideOptimalAction`,
  `Papers.arxiv_2502_01827.diffSideOptimalAction_eq_of_mem_coupledSet`: piecewise closed-form
  and coupled optimal policy for $p_0 < \frac{1}{2} \le p_1$ (Eqs. (37)–(44)).
* `Papers.arxiv_2502_01827.diffSideOptimalAction_isP2Optimal`,
  `Papers.arxiv_2502_01827.diffSideOptimalAction_isP1Optimal`,
  `Papers.arxiv_2502_01827.diffSideOptimalAction_unique_of_pos`: global optimality for
  $\mathbf{P2}$ and $\mathbf{P1}$ and strict uniqueness.
* `Papers.arxiv_2502_01827.benchmarkDiffSideCMDP_optimal`: instantiation on
  `benchmarkDiffSideCMDP` (`p = (3/10, 9/10)`, `initDist = (4/5, 1/5)`, `γ = 1/2`).

## Source correspondence

* Section III.B, Theorem 3 (`\label{thm:p0p1diffside}`, Eqs. (37)–(44)): `diffSideOptimalAction`,
  `diffSideOptimalAction_eq_of_mem_coupledSet`, `diffSideOptimalAction_isP2Optimal`,
  `diffSideOptimalAction_isP1Optimal`, `diffSideOptimalAction_unique_of_pos`.
* Appendix B.2: KKT dual certificates for all three budget regimes.
* Section III.B, Figure 4(b): `benchmarkDiffSideCMDP_optimal`.

## Formalization Notes

In Appendix B.2 (lines 1313–1315 and 1367–1369), the intermediate dual multipliers $\alpha_1,
\beta_0, \beta_1$ omit the scaling factor $M = \mathrm{scaleM}(\mathrm{cmdp})$ present in the dual
certificate; see `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open MeasureTheory Set

namespace Papers.arxiv_2502_01827

/-! ### Theorem 3: Optimal Policy for Opposite-Side Transitions $p_0 < \frac{1}{2} \le p_1$ -/

section DiffSideTheorem3

/-- Optimal action pair `(a_0, a_1)` for $p_0 < \frac{1}{2} \le p_1$ across all three budget regimes
`[0, b_l')`, `[b_l', b_h']`, and `(b_h', ∞)` (Theorem 3, Eqs. (37)–(44)). -/
def diffSideOptimalAction (cmdp : TwoStateStegaCMDP) (b : ℝ) : Fin 2 → ℝ :=
  if b < diffSideLowThreshold cmdp then
    if |1 / 2 - cmdp.p 1| ≥ |1 / 2 - cmdp.p 0| then
      ![cmdp.p 0, eta1Minus cmdp b]
    else
      ![eta0Plus cmdp b, cmdp.p 1]
  else if b ≤ diffSideHighThreshold cmdp then
    @dite _ (diffSideCoupledSet cmdp b).Nonempty (Classical.propDecidable _)
      (fun h ↦ let q := Classical.choose h; ![q.1, q.2])
      (fun _ ↦ cmdp.p)
  else
    ![1 / 2, 1 / 2]

/-- Definitional unfolding of `diffSideOptimalAction`. -/
lemma diffSideOptimalAction_def (cmdp : TwoStateStegaCMDP) (b : ℝ) :
    diffSideOptimalAction cmdp b =
      if b < diffSideLowThreshold cmdp then
        if |1 / 2 - cmdp.p 1| ≥ |1 / 2 - cmdp.p 0| then
          ![cmdp.p 0, eta1Minus cmdp b]
        else
          ![eta0Plus cmdp b, cmdp.p 1]
      else if b ≤ diffSideHighThreshold cmdp then
        @dite _ (diffSideCoupledSet cmdp b).Nonempty (Classical.propDecidable _)
          (fun h ↦ let q := Classical.choose h; ![q.1, q.2])
          (fun _ ↦ cmdp.p)
      else
        ![1 / 2, 1 / 2] := rfl

/-- Characterization of `diffSideOptimalAction` on the coupled regime $b \in [b_l', b_h']$:
for any `q ∈ diffSideCoupledSet cmdp b`, `diffSideOptimalAction cmdp b = ![q.1, q.2]`. -/
theorem diffSideOptimalAction_eq_of_mem_coupledSet (cmdp : TwoStateStegaCMDP)
    (hp0 : cmdp.p 0 < 1 / 2) {b : ℝ} (hbl : diffSideLowThreshold cmdp ≤ b)
    (hbh : b ≤ diffSideHighThreshold cmdp) {q : ℝ × ℝ} (hq : q ∈ diffSideCoupledSet cmdp b) :
    diffSideOptimalAction cmdp b = ![q.1, q.2] := by
  have hne : (diffSideCoupledSet cmdp b).Nonempty := ⟨q, hq⟩
  rw [diffSideOptimalAction_def, ite_eq_right (not_lt.2 hbl), ite_eq_left hbh,
    dite_eq_left hne]
  have huniq := diffSideCoupledSet_subsingleton cmdp hp0 b (Classical.choose_spec hne) hq
  rw [huniq]

private theorem eta1Minus_diffSide_bounds (cmdp : TwoStateStegaCMDP)
    (hp0 : cmdp.p 0 < 1 / 2)
    {b : ℝ} (hb0 : 0 ≤ b) (hbl : b < diffSideLowThreshold cmdp)
    (hsum : 1 < cmdp.p 0 + cmdp.p 1) :
    psiOne cmdp < eta1Minus cmdp b ∧ eta1Minus cmdp b ≤ cmdp.p 1 ∧
      (0 < b → eta1Minus cmdp b < cmdp.p 1) ∧
      0 < 1 - cmdp.γ * cmdp.p 0 - cmdp.discountedInit 0 + cmdp.γ * (b / 2) := by
  obtain ⟨hmem, _⟩ := psiOne_spec cmdp hp0 hsum
  have hp0_pos : 0 < cmdp.p 0 := by linarith [(cmdp.hp 1).2]
  have hψ_lt_p1 : psiOne cmdp < cmdp.p 1 := by linarith [hmem.2]
  have hbl_eq : diffSideLowThreshold cmdp =
      2 * ((1 - cmdp.γ * cmdp.p 0 - cmdp.discountedInit 0) /
        (1 - cmdp.γ * cmdp.p 0 + cmdp.γ * psiOne cmdp)) * (cmdp.p 1 - psiOne cmdp) := by
    rw [diffSideLowThreshold_def, ite_eq_right (not_lt.2 hsum.le), ite_eq_left hsum]
  rw [hbl_eq] at hbl
  set A := 1 - cmdp.γ * cmdp.p 0 - cmdp.discountedInit 0
  have hA_nn : 0 ≤ A := by
    have h1 : cmdp.γ * cmdp.p 0 ≤ cmdp.γ := mul_le_of_le_one_right cmdp.hγ_nonneg (cmdp.hp 0).2
    have h2 : cmdp.discountedInit 0 ≤ 1 - cmdp.γ := cmdp.discountedInit_le_one_sub 0
    linarith
  have hden_ψ : 0 < 1 - cmdp.γ * cmdp.p 0 + cmdp.γ * psiOne cmdp := by
    have h1 : cmdp.γ * cmdp.p 0 ≤ cmdp.γ := mul_le_of_le_one_right cmdp.hγ_nonneg (cmdp.hp 0).2
    have h2 : 0 ≤ cmdp.γ * psiOne cmdp :=
      mul_nonneg cmdp.hγ_nonneg (by linarith [hmem.1, hp0])
    linarith [cmdp.hγ_lt_one]
  have hA_pos : 0 < A := by
    by_contra hA_le
    have hA0 : A = 0 := le_antisymm (not_lt.1 hA_le) hA_nn
    rw [hA0, zero_div, mul_zero, zero_mul] at hbl
    linarith
  have hden_pos : 0 < A + cmdp.γ * (b / 2) := by
    have : 0 ≤ cmdp.γ * (b / 2) := mul_nonneg cmdp.hγ_nonneg (by linarith)
    linarith
  have heta : eta1Minus cmdp b = (cmdp.p 1 * A - (b / 2) * (1 - cmdp.γ * cmdp.p 0)) /
      (A + cmdp.γ * (b / 2)) := by
    rw [eta1Minus_def]
    have h1 : -(1 - cmdp.γ * cmdp.p 0 - cmdp.discountedInit 0) - cmdp.γ * (b / 2) =
        -(A + cmdp.γ * (b / 2)) := by ring
    have h2 : (b / 2) * (1 - cmdp.γ * cmdp.p 0) -
        cmdp.p 1 * (1 - cmdp.γ * cmdp.p 0 - cmdp.discountedInit 0) =
        -(cmdp.p 1 * A - (b / 2) * (1 - cmdp.γ * cmdp.p 0)) := by ring
    rw [h1, h2, neg_div_neg_eq]
  rw [heta]
  refine ⟨?_, ?_, ?_, hden_pos⟩
  · rw [lt_div_iff₀ hden_pos]
    have hmul_b : (b / 2) * (1 - cmdp.γ * cmdp.p 0 + cmdp.γ * psiOne cmdp) <
        A * (cmdp.p 1 - psiOne cmdp) := by
      have hdiv_lt : b / 2 < (A / (1 - cmdp.γ * cmdp.p 0 + cmdp.γ * psiOne cmdp)) *
          (cmdp.p 1 - psiOne cmdp) := by linarith
      have h1 := mul_lt_mul_of_pos_right hdiv_lt hden_ψ
      have hne : 1 - cmdp.γ * cmdp.p 0 + cmdp.γ * psiOne cmdp ≠ 0 := hden_ψ.ne'
      calc
        (b / 2) * (1 - cmdp.γ * cmdp.p 0 + cmdp.γ * psiOne cmdp)
            < (A / (1 - cmdp.γ * cmdp.p 0 + cmdp.γ * psiOne cmdp)) * (cmdp.p 1 - psiOne cmdp) *
                (1 - cmdp.γ * cmdp.p 0 + cmdp.γ * psiOne cmdp) := h1
        _ = A * (cmdp.p 1 - psiOne cmdp) := by field_simp [hne]
    linarith
  · rw [div_le_iff₀ hden_pos]
    have hdiff : cmdp.p 1 * (A + cmdp.γ * (b / 2)) -
        (cmdp.p 1 * A - (b / 2) * (1 - cmdp.γ * cmdp.p 0)) =
        (b / 2) * (1 - cmdp.γ * cmdp.p 0 + cmdp.γ * cmdp.p 1) := by ring
    have hM : 0 < 1 - cmdp.γ * cmdp.p 0 + cmdp.γ * cmdp.p 1 := by
      have h1 : cmdp.γ * cmdp.p 0 ≤ cmdp.γ := mul_le_of_le_one_right cmdp.hγ_nonneg (cmdp.hp 0).2
      have h2 : 0 ≤ cmdp.γ * cmdp.p 1 := mul_nonneg cmdp.hγ_nonneg (cmdp.hp 1).1
      linarith [cmdp.hγ_lt_one]
    have hnn : 0 ≤ (b / 2) * (1 - cmdp.γ * cmdp.p 0 + cmdp.γ * cmdp.p 1) :=
      mul_nonneg (by linarith) hM.le
    linarith
  · intro hb_pos
    rw [div_lt_iff₀ hden_pos]
    have hdiff : cmdp.p 1 * (A + cmdp.γ * (b / 2)) -
        (cmdp.p 1 * A - (b / 2) * (1 - cmdp.γ * cmdp.p 0)) =
        (b / 2) * (1 - cmdp.γ * cmdp.p 0 + cmdp.γ * cmdp.p 1) := by ring
    have hM : 0 < 1 - cmdp.γ * cmdp.p 0 + cmdp.γ * cmdp.p 1 := by
      have h1 : cmdp.γ * cmdp.p 0 ≤ cmdp.γ := mul_le_of_le_one_right cmdp.hγ_nonneg (cmdp.hp 0).2
      have h2 : 0 ≤ cmdp.γ * cmdp.p 1 := mul_nonneg cmdp.hγ_nonneg (cmdp.hp 1).1
      linarith [cmdp.hγ_lt_one]
    have hpos : 0 < (b / 2) * (1 - cmdp.γ * cmdp.p 0 + cmdp.γ * cmdp.p 1) :=
      mul_pos (by linarith) hM
    linarith

private theorem eta0Plus_diffSide_bounds (cmdp : TwoStateStegaCMDP)
    (hp1 : 1 / 2 ≤ cmdp.p 1)
    {b : ℝ} (hb0 : 0 ≤ b) (hbl : b < diffSideLowThreshold cmdp)
    (hsum : cmdp.p 0 + cmdp.p 1 < 1) :
    cmdp.p 0 ≤ eta0Plus cmdp b ∧ (0 < b → cmdp.p 0 < eta0Plus cmdp b) ∧
      eta0Plus cmdp b < psiZero cmdp ∧
      0 < cmdp.discountedInit 0 + cmdp.γ * cmdp.p 1 + cmdp.γ * (b / 2) := by
  obtain ⟨hmem, _⟩ := psiZero_spec cmdp hp1 hsum
  have hp1_lt : cmdp.p 1 < 1 := by linarith [(cmdp.hp 0).1]
  have hp0_lt_ψ : cmdp.p 0 < psiZero cmdp := by linarith [hmem.1]
  have hbl_eq : diffSideLowThreshold cmdp =
      2 * ((cmdp.discountedInit 0 + cmdp.γ * cmdp.p 1) /
        (1 - cmdp.γ * psiZero cmdp + cmdp.γ * cmdp.p 1)) * (psiZero cmdp - cmdp.p 0) := by
    rw [diffSideLowThreshold_def, ite_eq_left hsum]
  rw [hbl_eq] at hbl
  set B := cmdp.discountedInit 0 + cmdp.γ * cmdp.p 1
  have hB_nn : 0 ≤ B :=
    add_nonneg (cmdp.discountedInit_nonneg 0) (mul_nonneg cmdp.hγ_nonneg (cmdp.hp 1).1)
  have hden_ψ : 0 < 1 - cmdp.γ * psiZero cmdp + cmdp.γ * cmdp.p 1 := by
    have h1 : cmdp.γ * psiZero cmdp ≤ cmdp.γ :=
      mul_le_of_le_one_right cmdp.hγ_nonneg (by linarith [hmem.2, (cmdp.hp 1).1])
    have h2 : 0 ≤ cmdp.γ * cmdp.p 1 := mul_nonneg cmdp.hγ_nonneg (cmdp.hp 1).1
    linarith [cmdp.hγ_lt_one]
  have hB_pos : 0 < B := by
    by_contra hB_le
    have hB0 : B = 0 := le_antisymm (not_lt.1 hB_le) hB_nn
    rw [hB0, zero_div, mul_zero, zero_mul] at hbl
    linarith
  have hden_pos : 0 < B + cmdp.γ * (b / 2) := by
    have : 0 ≤ cmdp.γ * (b / 2) := mul_nonneg cmdp.hγ_nonneg (by linarith)
    linarith
  have heta : eta0Plus cmdp b = ((b / 2) * (1 + cmdp.γ * cmdp.p 1) + cmdp.p 0 * B) /
      (B + cmdp.γ * (b / 2)) := by
    rw [eta0Plus_def]
    have h1 : cmdp.γ * cmdp.p 1 + cmdp.discountedInit 0 + cmdp.γ * (b / 2) =
        B + cmdp.γ * (b / 2) := by ring
    have h2 : cmdp.discountedInit 0 + cmdp.γ * cmdp.p 1 = B := rfl
    rw [h1, h2]
  rw [heta]
  have hM : 0 < 1 - cmdp.γ * cmdp.p 0 + cmdp.γ * cmdp.p 1 := by
    have h1 : cmdp.γ * cmdp.p 0 ≤ cmdp.γ := mul_le_of_le_one_right cmdp.hγ_nonneg (cmdp.hp 0).2
    have h2 : 0 ≤ cmdp.γ * cmdp.p 1 := mul_nonneg cmdp.hγ_nonneg (cmdp.hp 1).1
    linarith [cmdp.hγ_lt_one]
  refine ⟨?_, fun hb_pos ↦ ?_, ?_, hden_pos⟩
  · rw [le_div_iff₀ hden_pos]
    have hdiff : ((b / 2) * (1 + cmdp.γ * cmdp.p 1) + cmdp.p 0 * B) -
        cmdp.p 0 * (B + cmdp.γ * (b / 2)) =
        (b / 2) * (1 - cmdp.γ * cmdp.p 0 + cmdp.γ * cmdp.p 1) := by ring
    have hnn : 0 ≤ (b / 2) * (1 - cmdp.γ * cmdp.p 0 + cmdp.γ * cmdp.p 1) :=
      mul_nonneg (by linarith) hM.le
    linarith
  · rw [lt_div_iff₀ hden_pos]
    have hdiff : ((b / 2) * (1 + cmdp.γ * cmdp.p 1) + cmdp.p 0 * B) -
        cmdp.p 0 * (B + cmdp.γ * (b / 2)) =
        (b / 2) * (1 - cmdp.γ * cmdp.p 0 + cmdp.γ * cmdp.p 1) := by ring
    have hpos : 0 < (b / 2) * (1 - cmdp.γ * cmdp.p 0 + cmdp.γ * cmdp.p 1) :=
      mul_pos (by linarith) hM
    linarith
  · rw [div_lt_iff₀ hden_pos]
    have hmul_b : (b / 2) * (1 - cmdp.γ * psiZero cmdp + cmdp.γ * cmdp.p 1) <
        B * (psiZero cmdp - cmdp.p 0) := by
      have hdiv_lt : b / 2 < (B / (1 - cmdp.γ * psiZero cmdp + cmdp.γ * cmdp.p 1)) *
          (psiZero cmdp - cmdp.p 0) := by linarith
      have h1 := mul_lt_mul_of_pos_right hdiv_lt hden_ψ
      have hne : 1 - cmdp.γ * psiZero cmdp + cmdp.γ * cmdp.p 1 ≠ 0 := hden_ψ.ne'
      calc
        (b / 2) * (1 - cmdp.γ * psiZero cmdp + cmdp.γ * cmdp.p 1)
            < (B / (1 - cmdp.γ * psiZero cmdp + cmdp.γ * cmdp.p 1)) * (psiZero cmdp - cmdp.p 0) *
                (1 - cmdp.γ * psiZero cmdp + cmdp.γ * cmdp.p 1) := h1
        _ = B * (psiZero cmdp - cmdp.p 0) := by field_simp [hne]
    linarith

private theorem abs_half_sub_ge_iff_of_diffSide {p0 p1 : ℝ} (hp0 : p0 < 1 / 2) (hp1 : 1 / 2 ≤ p1) :
    |1 / 2 - p1| ≥ |1 / 2 - p0| ↔ 1 ≤ p0 + p1 := by
  rw [abs_of_nonpos (by linarith), abs_of_pos (by linarith)]
  constructor <;> intro h <;> linarith

private theorem neg_auxZ0_nonneg_of_diffSide (cmdp : TwoStateStegaCMDP)
    {a0 : ℝ} (ha0_pos : 0 < a0) (ha0_le : a0 ≤ 1 / 2)
    (hp1_ge : 1 / 2 ≤ cmdp.p 1) (hp1_lt : cmdp.p 1 < 1) :
    0 ≤ -auxZ0 cmdp a0 (cmdp.p 1) := by
  have hp1_pos : 0 < cmdp.p 1 := by linarith
  have ha0_lt : a0 < 1 := ha0_le.trans_lt (by norm_num)
  have h1a0 : 0 < 1 - a0 := sub_pos.2 ha0_lt
  have h1p1 : 0 < 1 - cmdp.p 1 := sub_pos.2 hp1_lt
  have hsplit : -auxZ0 cmdp a0 (cmdp.p 1) =
      cmdp.γ * (Real.log 2 - Real.binEntropy (cmdp.p 1)) +
        (1 - cmdp.γ + cmdp.γ * cmdp.p 1) * Real.log ((1 - a0) / a0) +
        cmdp.γ * Real.log ((1 / 2) / a0) := by
    rw [auxZ0_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog,
      Real.negMulLog, Real.log_div h1a0.ne' ha0_pos.ne', Real.log_div h1p1.ne' hp1_pos.ne',
      Real.log_div h1a0.ne' h1p1.ne', Real.log_div (by norm_num) ha0_pos.ne',
      one_div, Real.log_inv]
    ring
  rw [hsplit]
  have hlog1 : 0 ≤ Real.log ((1 - a0) / a0) :=
    Real.log_nonneg ((one_le_div ha0_pos).2 (by linarith))
  have hlog2 : 0 ≤ Real.log ((1 / 2) / a0) :=
    Real.log_nonneg ((one_le_div ha0_pos).2 ha0_le)
  have hc : 0 ≤ 1 - cmdp.γ + cmdp.γ * cmdp.p 1 := by
    have : 0 ≤ cmdp.γ * cmdp.p 1 := mul_nonneg cmdp.hγ_nonneg hp1_pos.le
    linarith [cmdp.hγ_lt_one]
  exact add_nonneg
    (add_nonneg (mul_nonneg cmdp.hγ_nonneg (sub_nonneg.2 Real.binEntropy_le_log_two))
      (mul_nonneg hc hlog1))
    (mul_nonneg cmdp.hγ_nonneg hlog2)

private theorem auxZ1_nonneg_of_diffSide (cmdp : TwoStateStegaCMDP)
    {a1 : ℝ} (hp0_pos : 0 < cmdp.p 0) (hp0_lt : cmdp.p 0 < 1 / 2)
    (ha1_ge : 1 / 2 ≤ a1) (ha1_lt : a1 < 1) :
    0 ≤ auxZ1 cmdp (cmdp.p 0) a1 := by
  have hp0_lt1 : cmdp.p 0 < 1 := hp0_lt.trans (by norm_num)
  have h1p0 : 0 < 1 - cmdp.p 0 := sub_pos.2 hp0_lt1
  have h1a1 : 0 < 1 - a1 := sub_pos.2 ha1_lt
  have ha1_pos : 0 < a1 := by linarith
  have hsplit : auxZ1 cmdp (cmdp.p 0) a1 =
      cmdp.γ * (Real.log 2 - Real.binEntropy (cmdp.p 0)) +
        (1 - cmdp.γ * cmdp.p 0) * Real.log (a1 / (1 - a1)) +
        cmdp.γ * Real.log ((1 / 2) / (1 - a1)) := by
    rw [auxZ1_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog,
      Real.negMulLog, Real.log_div h1p0.ne' hp0_pos.ne', Real.log_div h1a1.ne' ha1_pos.ne',
      Real.log_div h1p0.ne' h1a1.ne', Real.log_div ha1_pos.ne' h1a1.ne',
      Real.log_div (by norm_num) h1a1.ne', one_div, Real.log_inv]
    ring
  rw [hsplit]
  have hlog1 : 0 ≤ Real.log (a1 / (1 - a1)) :=
    Real.log_nonneg ((one_le_div h1a1).2 (by linarith))
  have hlog2 : 0 ≤ Real.log ((1 / 2) / (1 - a1)) :=
    Real.log_nonneg ((one_le_div h1a1).2 (by linarith))
  have hcoeff : 0 ≤ 1 - cmdp.γ * cmdp.p 0 := by
    have : cmdp.γ * cmdp.p 0 ≤ cmdp.γ := mul_le_of_le_one_right cmdp.hγ_nonneg hp0_lt1.le
    linarith [cmdp.hγ_lt_one]
  exact add_nonneg
    (add_nonneg (mul_nonneg cmdp.hγ_nonneg (sub_nonneg.2 Real.binEntropy_le_log_two))
      (mul_nonneg hcoeff hlog1))
    (mul_nonneg cmdp.hγ_nonneg hlog2)

private theorem diffSide_cert_regime1a (cmdp : TwoStateStegaCMDP)
    (hp0 : cmdp.p 0 < 1 / 2) (hp1 : 1 / 2 ≤ cmdp.p 1)
    {b : ℝ} (hb : 0 < b) (hbl : b < diffSideLowThreshold cmdp)
    (hcase : |1 / 2 - cmdp.p 1| ≥ |1 / 2 - cmdp.p 0|) :
    let a1 := eta1Minus cmdp b
    (∀ d' a', P2Feasible cmdp b d' a' →
      p2Objective d' a' ≤ p2Objective (visitationDist cmdp ![cmdp.p 0, a1]) ![cmdp.p 0, a1]) ∧
    (0 < visitationDist cmdp ![cmdp.p 0, a1] 0 →
      0 < visitationDist cmdp ![cmdp.p 0, a1] 1 →
      ∀ d' a', P2Feasible cmdp b d' a' →
        p2Objective d' a' = p2Objective (visitationDist cmdp ![cmdp.p 0, a1]) ![cmdp.p 0, a1] →
        d' = visitationDist cmdp ![cmdp.p 0, a1] ∧ a' = ![cmdp.p 0, a1]) := by
  have hsum_ge : 1 ≤ cmdp.p 0 + cmdp.p 1 := (abs_half_sub_ge_iff_of_diffSide hp0 hp1).1 hcase
  have hsum : 1 < cmdp.p 0 + cmdp.p 1 := by
    by_contra! hle
    have heq : cmdp.p 0 + cmdp.p 1 = 1 := le_antisymm hle hsum_ge
    have hbl0 : diffSideLowThreshold cmdp = 0 := by
      have h1 : ¬(cmdp.p 0 + cmdp.p 1 < 1) := by linarith
      have h2 : ¬(1 < cmdp.p 0 + cmdp.p 1) := by linarith
      rw [diffSideLowThreshold_def, ite_eq_right h1, ite_eq_right h2]
    linarith
  set a1 := eta1Minus cmdp b
  obtain ⟨hgt, _, hlt1, hden⟩ := eta1Minus_diffSide_bounds cmdp hp0 hb.le hbl hsum
  obtain ⟨hmem_ψ, hphi_ψ⟩ := psiOne_spec cmdp hp0 hsum
  have hp0_pos : 0 < cmdp.p 0 := by linarith [(cmdp.hp 1).2]
  have ha0_pos : 0 < cmdp.p 0 := hp0_pos
  have ha0_lt : cmdp.p 0 < 1 := hp0.trans (by norm_num)
  have ha1_ge : 1 / 2 ≤ a1 := by linarith [hmem_ψ.1, hp0]
  have ha1_pos : 0 < a1 := by linarith
  have ha1_lt : a1 < 1 := (hlt1 hb).trans_le (cmdp.hp 1).2
  have ha_mem : ∀ s, ![cmdp.p 0, a1] s ∈ Icc (0 : ℝ) 1 := fun s ↦ by
    fin_cases s <;> dsimp <;> exact ⟨by linarith, by linarith⟩
  have hd1 : 0 ≤ visitationDist cmdp ![cmdp.p 0, a1] 1 := visitationDist_nonneg cmdp ha_mem 1
  have hM := scaleM_pos cmdp
  have hz1 : 0 ≤ auxZ1 cmdp (cmdp.p 0) a1 :=
    auxZ1_nonneg_of_diffSide cmdp hp0_pos hp0 ha1_ge ha1_lt
  have hsum_z : 0 ≤ auxZ0 cmdp (cmdp.p 0) a1 + auxZ1 cmdp (cmdp.p 0) a1 := by
    rw [auxZ0_add_auxZ1_eq_neg_sub cmdp ⟨ha0_pos, ha0_lt⟩ ⟨ha1_pos, ha1_lt⟩, ← hphi_ψ]
    have hlt_phi := phiMinus_strictMonoOn cmdp hp0
      ⟨by linarith [hmem_ψ.1, hp0], hmem_ψ.2.trans_le (cmdp.hp 1).2⟩
      ⟨ha1_ge, ha1_lt⟩ hgt
    linarith
  have hdiff_z : 0 ≤ auxZ1 cmdp (cmdp.p 0) a1 - auxZ0 cmdp (cmdp.p 0) a1 := by
    rw [auxZ1_sub_auxZ0_eq]
    have hMden : 0 < 1 - cmdp.γ * cmdp.p 0 + cmdp.γ * cmdp.p 1 := by
      have := scaleM_pos cmdp; rw [scaleM_def] at this; exact one_div_pos.1 this
    have hlog1 : 0 ≤ Real.log ((1 - cmdp.p 0) / cmdp.p 0) :=
      Real.log_nonneg ((one_le_div ha0_pos).2 (by linarith))
    have hlog2 : Real.log ((1 - a1) / a1) ≤ 0 :=
      Real.log_nonpos (div_pos (sub_pos.2 ha1_lt) ha1_pos).le ((div_le_one ha1_pos).2 (by linarith))
    exact mul_nonneg hMden.le (by linarith)
  have hmax : max |scaleM cmdp * auxZ0 cmdp (cmdp.p 0) a1|
      |scaleM cmdp * auxZ1 cmdp (cmdp.p 0) a1| = scaleM cmdp * auxZ1 cmdp (cmdp.p 0) a1 := by
    rw [abs_of_nonneg (mul_nonneg hM.le hz1)]
    exact max_eq_right (abs_le.2 ⟨by nlinarith, by nlinarith⟩)
  have hvis : 1 - cmdp.γ * cmdp.p 0 + cmdp.γ * a1 ≠ 0 := by
    have h1 : cmdp.γ * cmdp.p 0 ≤ cmdp.γ := mul_le_of_le_one_right cmdp.hγ_nonneg (cmdp.hp 0).2
    have h2 : 0 ≤ cmdp.γ * a1 := mul_nonneg cmdp.hγ_nonneg ha1_pos.le
    linarith [cmdp.hγ_lt_one]
  have hmul := visitationDist_one_mul_sub_eta1Minus cmdp b hden.ne' hvis
  have hbudget : visitationDist cmdp ![cmdp.p 0, a1] 0 * stegaTV (cmdp.p 0) (cmdp.p 0) +
      visitationDist cmdp ![cmdp.p 0, a1] 1 * stegaTV (cmdp.p 1) a1 ≤ b := by
    rw [stegaTV_apply, stegaTV_apply, sub_self, abs_zero, mul_zero, mul_zero, zero_add,
      abs_of_nonpos (by linarith [hlt1 hb])]
    linarith
  have ha0 : -(scaleM cmdp * auxZ0 cmdp (cmdp.p 0) a1) *
      (visitationDist cmdp ![cmdp.p 0, a1] 0 * (cmdp.p 0 - cmdp.p 0)) =
      max |scaleM cmdp * auxZ0 cmdp (cmdp.p 0) a1| |scaleM cmdp * auxZ1 cmdp (cmdp.p 0) a1| *
        |visitationDist cmdp ![cmdp.p 0, a1] 0 * (cmdp.p 0 - cmdp.p 0)| := by simp
  have ha1 : -(scaleM cmdp * auxZ1 cmdp (cmdp.p 0) a1) *
      (visitationDist cmdp ![cmdp.p 0, a1] 1 * (a1 - cmdp.p 1)) =
      max |scaleM cmdp * auxZ0 cmdp (cmdp.p 0) a1| |scaleM cmdp * auxZ1 cmdp (cmdp.p 0) a1| *
        |visitationDist cmdp ![cmdp.p 0, a1] 1 * (a1 - cmdp.p 1)| := by
    rw [hmax, abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hd1 (by linarith [hlt1 hb]))]
    ring
  have hsl : max |scaleM cmdp * auxZ0 cmdp (cmdp.p 0) a1|
      |scaleM cmdp * auxZ1 cmdp (cmdp.p 0) a1| *
      (b / 2 - (|visitationDist cmdp ![cmdp.p 0, a1] 0 * (cmdp.p 0 - cmdp.p 0)| +
        |visitationDist cmdp ![cmdp.p 0, a1] 1 * (a1 - cmdp.p 1)|)) = 0 := by
    rw [hmax, sub_self, mul_zero, abs_zero, zero_add,
      abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hd1 (by linarith [hlt1 hb]))]
    have hzero : b / 2 - -(visitationDist cmdp ![cmdp.p 0, a1] 1 * (a1 - cmdp.p 1)) = 0 := by
      linarith
    rw [hzero, mul_zero]
  refine ⟨(p2_isMaxOn_of_dual_certificate cmdp ha0_pos ha0_lt ha1_pos ha1_lt
    hbudget ha0 ha1 hsl).2, fun hd0_pos hd1_pos ↦
    p2_unique_max_of_dual_certificate cmdp ha0_pos ha0_lt ha1_pos ha1_lt
      hd0_pos hd1_pos hbudget ha0 ha1 hsl⟩

private theorem diffSide_cert_regime1b (cmdp : TwoStateStegaCMDP)
    (hp1 : 1 / 2 ≤ cmdp.p 1)
    {b : ℝ} (hb : 0 < b) (hbl : b < diffSideLowThreshold cmdp)
    (hsum : cmdp.p 0 + cmdp.p 1 < 1) :
    let a0 := eta0Plus cmdp b
    (∀ d' a', P2Feasible cmdp b d' a' →
      p2Objective d' a' ≤ p2Objective (visitationDist cmdp ![a0, cmdp.p 1]) ![a0, cmdp.p 1]) ∧
    (0 < visitationDist cmdp ![a0, cmdp.p 1] 0 →
      0 < visitationDist cmdp ![a0, cmdp.p 1] 1 →
      ∀ d' a', P2Feasible cmdp b d' a' →
        p2Objective d' a' = p2Objective (visitationDist cmdp ![a0, cmdp.p 1]) ![a0, cmdp.p 1] →
        d' = visitationDist cmdp ![a0, cmdp.p 1] ∧ a' = ![a0, cmdp.p 1]) := by
  set a0 := eta0Plus cmdp b
  obtain ⟨_, hgt, hlt_ψ, hden⟩ := eta0Plus_diffSide_bounds cmdp hp1 hb.le hbl hsum
  obtain ⟨hmem_ψ, hphi_ψ⟩ := psiZero_spec cmdp hp1 hsum
  have hp1_lt : cmdp.p 1 < 1 := by linarith [(cmdp.hp 0).1]
  have ha0_pos : 0 < a0 := lt_of_le_of_lt (cmdp.hp 0).1 (hgt hb)
  have ha0_le : a0 ≤ 1 / 2 := by linarith [hlt_ψ, hmem_ψ.2, hp1]
  have ha0_lt : a0 < 1 := ha0_le.trans_lt (by norm_num)
  have ha1_pos : 0 < cmdp.p 1 := by linarith
  have ha1_lt : cmdp.p 1 < 1 := hp1_lt
  have ha_mem : ∀ s, ![a0, cmdp.p 1] s ∈ Icc (0 : ℝ) 1 := fun s ↦ by
    fin_cases s <;> dsimp <;> exact ⟨by linarith, by linarith⟩
  have hd0 : 0 ≤ visitationDist cmdp ![a0, cmdp.p 1] 0 := visitationDist_nonneg cmdp ha_mem 0
  have hM := scaleM_pos cmdp
  have hnz0 : 0 ≤ -auxZ0 cmdp a0 (cmdp.p 1) :=
    neg_auxZ0_nonneg_of_diffSide cmdp ha0_pos ha0_le hp1 hp1_lt
  have hsum_nz : 0 ≤ -auxZ0 cmdp a0 (cmdp.p 1) - auxZ1 cmdp a0 (cmdp.p 1) := by
    have h1 : auxZ0 cmdp a0 (cmdp.p 1) + auxZ1 cmdp a0 (cmdp.p 1) =
        -(phiPlus cmdp a0 - phiMinus cmdp (cmdp.p 1)) :=
      auxZ0_add_auxZ1_eq_neg_sub cmdp ⟨ha0_pos, ha0_lt⟩ ⟨ha1_pos, ha1_lt⟩
    have hlt_phi := phiPlus_strictAntiOn cmdp ⟨ha0_pos, ha0_le⟩
      ⟨(cmdp.hp 0).1.trans_lt hmem_ψ.1, by linarith [hmem_ψ.2, hp1]⟩ hlt_ψ
    linarith
  have hdiff_z : 0 ≤ auxZ1 cmdp a0 (cmdp.p 1) - auxZ0 cmdp a0 (cmdp.p 1) := by
    rw [auxZ1_sub_auxZ0_eq]
    have hMden : 0 < 1 - cmdp.γ * cmdp.p 0 + cmdp.γ * cmdp.p 1 := by
      have := scaleM_pos cmdp; rw [scaleM_def] at this; exact one_div_pos.1 this
    have hlog1 : 0 ≤ Real.log ((1 - a0) / a0) :=
      Real.log_nonneg ((one_le_div ha0_pos).2 (by linarith))
    have hlog2 : Real.log ((1 - cmdp.p 1) / cmdp.p 1) ≤ 0 :=
      Real.log_nonpos (div_pos (sub_pos.2 hp1_lt) ha1_pos).le ((div_le_one ha1_pos).2 (by linarith))
    exact mul_nonneg hMden.le (by linarith)
  have hmax : max |scaleM cmdp * auxZ0 cmdp a0 (cmdp.p 1)|
      |scaleM cmdp * auxZ1 cmdp a0 (cmdp.p 1)| = -(scaleM cmdp * auxZ0 cmdp a0 (cmdp.p 1)) := by
    have habs0 : |scaleM cmdp * auxZ0 cmdp a0 (cmdp.p 1)| =
        -(scaleM cmdp * auxZ0 cmdp a0 (cmdp.p 1)) :=
      abs_of_nonpos (by nlinarith)
    rw [habs0]
    exact max_eq_left (abs_le.2 ⟨by nlinarith, by nlinarith⟩)
  have hvis : 1 - cmdp.γ * a0 + cmdp.γ * cmdp.p 1 ≠ 0 := by
    have h1 : cmdp.γ * a0 ≤ cmdp.γ := mul_le_of_le_one_right cmdp.hγ_nonneg ha0_lt.le
    have h2 : 0 ≤ cmdp.γ * cmdp.p 1 := mul_nonneg cmdp.hγ_nonneg ha1_pos.le
    linarith [cmdp.hγ_lt_one]
  have hmul := visitationDist_zero_mul_eta0Plus_sub cmdp b hden.ne' hvis
  have hbudget : visitationDist cmdp ![a0, cmdp.p 1] 0 * stegaTV (cmdp.p 0) a0 +
      visitationDist cmdp ![a0, cmdp.p 1] 1 * stegaTV (cmdp.p 1) (cmdp.p 1) ≤ b := by
    rw [stegaTV_apply, stegaTV_apply, sub_self, abs_zero, mul_zero, mul_zero, add_zero,
      abs_of_pos (sub_pos.2 (hgt hb))]
    linarith
  have ha0 : -(scaleM cmdp * auxZ0 cmdp a0 (cmdp.p 1)) *
      (visitationDist cmdp ![a0, cmdp.p 1] 0 * (a0 - cmdp.p 0)) =
      max |scaleM cmdp * auxZ0 cmdp a0 (cmdp.p 1)| |scaleM cmdp * auxZ1 cmdp a0 (cmdp.p 1)| *
        |visitationDist cmdp ![a0, cmdp.p 1] 0 * (a0 - cmdp.p 0)| := by
    rw [hmax, abs_of_nonneg (mul_nonneg hd0 (sub_nonneg.2 (hgt hb).le))]
  have ha1 : -(scaleM cmdp * auxZ1 cmdp a0 (cmdp.p 1)) *
      (visitationDist cmdp ![a0, cmdp.p 1] 1 * (cmdp.p 1 - cmdp.p 1)) =
      max |scaleM cmdp * auxZ0 cmdp a0 (cmdp.p 1)| |scaleM cmdp * auxZ1 cmdp a0 (cmdp.p 1)| *
        |visitationDist cmdp ![a0, cmdp.p 1] 1 * (cmdp.p 1 - cmdp.p 1)| := by simp
  have hsl : max |scaleM cmdp * auxZ0 cmdp a0 (cmdp.p 1)|
      |scaleM cmdp * auxZ1 cmdp a0 (cmdp.p 1)| *
      (b / 2 - (|visitationDist cmdp ![a0, cmdp.p 1] 0 * (a0 - cmdp.p 0)| +
        |visitationDist cmdp ![a0, cmdp.p 1] 1 * (cmdp.p 1 - cmdp.p 1)|)) = 0 := by
    rw [hmax, sub_self, mul_zero, abs_zero, add_zero,
      abs_of_nonneg (mul_nonneg hd0 (sub_nonneg.2 (hgt hb).le))]
    have hzero : b / 2 - visitationDist cmdp ![a0, cmdp.p 1] 0 * (a0 - cmdp.p 0) = 0 := by linarith
    rw [hzero, mul_zero]
  refine ⟨(p2_isMaxOn_of_dual_certificate cmdp ha0_pos ha0_lt ha1_pos ha1_lt
    hbudget ha0 ha1 hsl).2, fun hd0_pos hd1_pos ↦
    p2_unique_max_of_dual_certificate cmdp ha0_pos ha0_lt ha1_pos ha1_lt
      hd0_pos hd1_pos hbudget ha0 ha1 hsl⟩

private theorem diffSide_cert_regime2 (cmdp : TwoStateStegaCMDP)
    {b a0 a1 : ℝ} (hq : (a0, a1) ∈ diffSideCoupledSet cmdp b) :
    (∀ d' a', P2Feasible cmdp b d' a' →
      p2Objective d' a' ≤ p2Objective (visitationDist cmdp ![a0, a1]) ![a0, a1]) ∧
    (0 < visitationDist cmdp ![a0, a1] 0 →
      0 < visitationDist cmdp ![a0, a1] 1 →
      ∀ d' a', P2Feasible cmdp b d' a' →
        p2Objective d' a' = p2Objective (visitationDist cmdp ![a0, a1]) ![a0, a1] →
        d' = visitationDist cmdp ![a0, a1] ∧ a' = ![a0, a1]) := by
  rw [mem_diffSideCoupledSet_iff] at hq
  rcases hq with ⟨ha0_cc, ha1_cc, ha0_oo, ha1_oo, hphi, hm⟩
  dsimp only at ha0_cc ha1_cc ha0_oo ha1_oo hphi hm
  have ha_mem : ∀ s, ![a0, a1] s ∈ Icc (0 : ℝ) 1 := fun s ↦ by
    fin_cases s <;> dsimp
    · exact ⟨ha0_oo.1.le, ha0_oo.2.le⟩
    · exact ⟨ha1_oo.1.le, ha1_oo.2.le⟩
  have hd0 : 0 ≤ visitationDist cmdp ![a0, a1] 0 := visitationDist_nonneg cmdp ha_mem 0
  have hd1 : 0 ≤ visitationDist cmdp ![a0, a1] 1 := visitationDist_nonneg cmdp ha_mem 1
  have hM := scaleM_pos cmdp
  have hz_opp : auxZ0 cmdp a0 a1 = -auxZ1 cmdp a0 a1 := by
    have hsum := auxZ0_add_auxZ1_eq_neg_sub cmdp ha0_oo ha1_oo
    rw [hphi, sub_self, neg_zero] at hsum
    linarith
  have hz1_nn : 0 ≤ auxZ1 cmdp a0 a1 := by
    have hdiff := auxZ1_sub_auxZ0_eq cmdp a0 a1
    rw [hz_opp] at hdiff
    have hMden : 0 < 1 - cmdp.γ * cmdp.p 0 + cmdp.γ * cmdp.p 1 := by
      have := scaleM_pos cmdp; rw [scaleM_def] at this; exact one_div_pos.1 this
    have hlog0 : 0 ≤ Real.log ((1 - a0) / a0) :=
      Real.log_nonneg ((one_le_div ha0_oo.1).2 (by linarith [ha0_cc.2]))
    have hlog1 : Real.log ((1 - a1) / a1) ≤ 0 :=
      Real.log_nonpos (div_pos (sub_pos.2 ha1_oo.2) ha1_oo.1).le
        ((div_le_one ha1_oo.1).2 (by linarith [ha1_cc.1]))
    have hprod : 0 ≤ 2 * auxZ1 cmdp a0 a1 := by
      calc
        0 ≤ (1 - cmdp.γ * cmdp.p 0 + cmdp.γ * cmdp.p 1) *
              (Real.log ((1 - a0) / a0) - Real.log ((1 - a1) / a1)) :=
            mul_nonneg hMden.le (by linarith)
        _ = auxZ1 cmdp a0 a1 - -auxZ1 cmdp a0 a1 := hdiff.symm
        _ = 2 * auxZ1 cmdp a0 a1 := by ring
    linarith
  have hmax : max |scaleM cmdp * auxZ0 cmdp a0 a1| |scaleM cmdp * auxZ1 cmdp a0 a1| =
      scaleM cmdp * auxZ1 cmdp a0 a1 := by
    rw [hz_opp, mul_neg, abs_neg, max_self, abs_of_nonneg (mul_nonneg hM.le hz1_nn)]
  have hbudget : visitationDist cmdp ![a0, a1] 0 * stegaTV (cmdp.p 0) a0 +
      visitationDist cmdp ![a0, a1] 1 * stegaTV (cmdp.p 1) a1 ≤ b := by
    rw [stegaTV_apply, stegaTV_apply, abs_of_nonneg (sub_nonneg.2 ha0_cc.1),
      abs_of_nonpos (sub_nonpos.2 ha1_cc.2)]
    rw [diffSideMargCost_def] at hm
    linarith
  have ha0 : -(scaleM cmdp * auxZ0 cmdp a0 a1) *
      (visitationDist cmdp ![a0, a1] 0 * (a0 - cmdp.p 0)) =
      max |scaleM cmdp * auxZ0 cmdp a0 a1| |scaleM cmdp * auxZ1 cmdp a0 a1| *
        |visitationDist cmdp ![a0, a1] 0 * (a0 - cmdp.p 0)| := by
    rw [hmax, hz_opp, abs_of_nonneg (mul_nonneg hd0 (sub_nonneg.2 ha0_cc.1))]
    ring
  have ha1 : -(scaleM cmdp * auxZ1 cmdp a0 a1) *
      (visitationDist cmdp ![a0, a1] 1 * (a1 - cmdp.p 1)) =
      max |scaleM cmdp * auxZ0 cmdp a0 a1| |scaleM cmdp * auxZ1 cmdp a0 a1| *
        |visitationDist cmdp ![a0, a1] 1 * (a1 - cmdp.p 1)| := by
    rw [hmax, abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hd1 (sub_nonpos.2 ha1_cc.2))]
    ring
  have hsl : max |scaleM cmdp * auxZ0 cmdp a0 a1| |scaleM cmdp * auxZ1 cmdp a0 a1| *
      (b / 2 - (|visitationDist cmdp ![a0, a1] 0 * (a0 - cmdp.p 0)| +
        |visitationDist cmdp ![a0, a1] 1 * (a1 - cmdp.p 1)|)) = 0 := by
    rw [hmax, abs_of_nonneg (mul_nonneg hd0 (sub_nonneg.2 ha0_cc.1)),
      abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hd1 (sub_nonpos.2 ha1_cc.2))]
    rw [diffSideMargCost_def] at hm
    have hzero : b / 2 - (visitationDist cmdp ![a0, a1] 0 * (a0 - cmdp.p 0) +
        -(visitationDist cmdp ![a0, a1] 1 * (a1 - cmdp.p 1))) = 0 := by linarith
    rw [hzero, mul_zero]
  refine ⟨(p2_isMaxOn_of_dual_certificate cmdp ha0_oo.1 ha0_oo.2 ha1_oo.1 ha1_oo.2
    hbudget ha0 ha1 hsl).2, fun hd0_pos hd1_pos ↦
    p2_unique_max_of_dual_certificate cmdp ha0_oo.1 ha0_oo.2 ha1_oo.1 ha1_oo.2
      hd0_pos hd1_pos hbudget ha0 ha1 hsl⟩

private theorem diffSide_cert_regime3 (cmdp : TwoStateStegaCMDP)
    (hp0 : cmdp.p 0 < 1 / 2) (hp1 : 1 / 2 ≤ cmdp.p 1)
    {b : ℝ} (hbh : diffSideHighThreshold cmdp ≤ b) :
    (∀ d' a', P2Feasible cmdp b d' a' →
      p2Objective d' a' ≤
        p2Objective (visitationDist cmdp ![1 / 2, 1 / 2]) ![1 / 2, 1 / 2]) ∧
    (0 < visitationDist cmdp ![1 / 2, 1 / 2] 0 →
      0 < visitationDist cmdp ![1 / 2, 1 / 2] 1 →
      ∀ d' a', P2Feasible cmdp b d' a' →
        p2Objective d' a' =
          p2Objective (visitationDist cmdp ![1 / 2, 1 / 2]) ![1 / 2, 1 / 2] →
        d' = visitationDist cmdp ![1 / 2, 1 / 2] ∧ a' = ![1 / 2, 1 / 2]) := by
  have hz0_eq : auxZ0 cmdp (1 / 2) (1 / 2) = 0 := by rw [auxZ0_def]; norm_num
  have hz1_eq : auxZ1 cmdp (1 / 2) (1 / 2) = 0 := by rw [auxZ1_def]; norm_num
  have hbudget : visitationDist cmdp ![1 / 2, 1 / 2] 0 * stegaTV (cmdp.p 0) (1 / 2) +
      visitationDist cmdp ![1 / 2, 1 / 2] 1 * stegaTV (cmdp.p 1) (1 / 2) ≤ b := by
    rw [stegaTV_apply, stegaTV_apply, visitationDist_zero, visitationDist_one]
    dsimp
    rw [abs_of_pos (by linarith), abs_of_nonpos (by linarith)]
    have hden_half : (1 : ℝ) - cmdp.γ * (1 / 2) + cmdp.γ * (1 / 2) = 1 := by ring
    rw [hden_half, div_one, div_one]
    rw [diffSideHighThreshold_def] at hbh
    linarith
  have hmax0 : max |scaleM cmdp * auxZ0 cmdp (1 / 2) (1 / 2)|
      |scaleM cmdp * auxZ1 cmdp (1 / 2) (1 / 2)| = 0 := by
    rw [hz0_eq, hz1_eq]
    simp
  have ha0 : -(scaleM cmdp * auxZ0 cmdp (1 / 2) (1 / 2)) *
      (visitationDist cmdp ![1 / 2, 1 / 2] 0 * (1 / 2 - cmdp.p 0)) =
      max |scaleM cmdp * auxZ0 cmdp (1 / 2) (1 / 2)|
        |scaleM cmdp * auxZ1 cmdp (1 / 2) (1 / 2)| *
        |visitationDist cmdp ![1 / 2, 1 / 2] 0 * (1 / 2 - cmdp.p 0)| := by
    rw [hmax0, hz0_eq]; ring
  have ha1 : -(scaleM cmdp * auxZ1 cmdp (1 / 2) (1 / 2)) *
      (visitationDist cmdp ![1 / 2, 1 / 2] 1 * (1 / 2 - cmdp.p 1)) =
      max |scaleM cmdp * auxZ0 cmdp (1 / 2) (1 / 2)|
        |scaleM cmdp * auxZ1 cmdp (1 / 2) (1 / 2)| *
        |visitationDist cmdp ![1 / 2, 1 / 2] 1 * (1 / 2 - cmdp.p 1)| := by
    rw [hmax0, hz1_eq]; ring
  have hsl : max |scaleM cmdp * auxZ0 cmdp (1 / 2) (1 / 2)|
      |scaleM cmdp * auxZ1 cmdp (1 / 2) (1 / 2)| *
      (b / 2 - (|visitationDist cmdp ![1 / 2, 1 / 2] 0 * (1 / 2 - cmdp.p 0)| +
        |visitationDist cmdp ![1 / 2, 1 / 2] 1 * (1 / 2 - cmdp.p 1)|)) = 0 := by
    rw [hmax0, zero_mul]
  refine ⟨(p2_isMaxOn_of_dual_certificate cmdp (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hbudget ha0 ha1 hsl).2, fun hd0_pos hd1_pos ↦
    p2_unique_max_of_dual_certificate cmdp (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hd0_pos hd1_pos hbudget ha0 ha1 hsl⟩

/-- Membership in `[0, 1]` of `diffSideOptimalAction cmdp b` for all $p_0 < \frac{1}{2} \le p_1$
and $b \ge 0$. -/
theorem diffSideOptimalAction_mem_Icc (cmdp : TwoStateStegaCMDP)
    (hp0 : cmdp.p 0 < 1 / 2) (hp1 : 1 / 2 ≤ cmdp.p 1) {b : ℝ} (hb : 0 ≤ b) (s : Fin 2) :
    diffSideOptimalAction cmdp b s ∈ Icc (0 : ℝ) 1 := by
  rw [diffSideOptimalAction_def]
  split_ifs with hbl hcase hbh hne
  · have hsum : 1 < cmdp.p 0 + cmdp.p 1 := by
      have hge := (abs_half_sub_ge_iff_of_diffSide hp0 hp1).1 hcase
      by_contra! hle
      have heq : cmdp.p 0 + cmdp.p 1 = 1 := le_antisymm hle hge
      have hbl0 : diffSideLowThreshold cmdp = 0 := by
        have h1 : ¬(cmdp.p 0 + cmdp.p 1 < 1) := by linarith
        have h2 : ¬(1 < cmdp.p 0 + cmdp.p 1) := by linarith
        rw [diffSideLowThreshold_def, ite_eq_right h1, ite_eq_right h2]
      linarith
    obtain ⟨hgt, hle, _⟩ := eta1Minus_diffSide_bounds cmdp hp0 hb hbl hsum
    obtain ⟨hmem_ψ, _⟩ := psiOne_spec cmdp hp0 hsum
    fin_cases s <;> dsimp
    · exact cmdp.hp 0
    · exact ⟨by linarith [hgt, hmem_ψ.1, hp0], hle.trans (cmdp.hp 1).2⟩
  · have hlt : cmdp.p 0 + cmdp.p 1 < 1 :=
      lt_of_not_ge ((abs_half_sub_ge_iff_of_diffSide hp0 hp1).not.1 hcase)
    obtain ⟨hge, _, hlt_ψ, _⟩ := eta0Plus_diffSide_bounds cmdp hp1 hb hbl hlt
    obtain ⟨hmem_ψ, _⟩ := psiZero_spec cmdp hp1 hlt
    fin_cases s <;> dsimp
    · exact ⟨(cmdp.hp 0).1.trans hge, by linarith [hlt_ψ, hmem_ψ.2, (cmdp.hp 1).1]⟩
    · exact cmdp.hp 1
  · rcases (mem_diffSideCoupledSet_iff _ _ _).1 (Classical.choose_spec hne) with
      ⟨_, _, h1_oo, h2_oo, _⟩
    fin_cases s <;> dsimp
    · exact ⟨h1_oo.1.le, h1_oo.2.le⟩
    · exact ⟨h2_oo.1.le, h2_oo.2.le⟩
  · exact cmdp.hp s
  · fin_cases s <;> norm_num

private theorem diffSideOptimalAction_budget_le (cmdp : TwoStateStegaCMDP)
    (hp0 : cmdp.p 0 < 1 / 2) (hp1 : 1 / 2 ≤ cmdp.p 1) {b : ℝ} (hb : 0 ≤ b) :
    visitationDist cmdp (diffSideOptimalAction cmdp b) 0 *
        stegaTV (cmdp.p 0) (diffSideOptimalAction cmdp b 0) +
      visitationDist cmdp (diffSideOptimalAction cmdp b) 1 *
        stegaTV (cmdp.p 1) (diffSideOptimalAction cmdp b 1) ≤ b := by
  rw [diffSideOptimalAction_def]
  split_ifs with hbl hcase hbh hne
  · have hsum : 1 < cmdp.p 0 + cmdp.p 1 := by
      have hge := (abs_half_sub_ge_iff_of_diffSide hp0 hp1).1 hcase
      by_contra! hle
      have heq : cmdp.p 0 + cmdp.p 1 = 1 := le_antisymm hle hge
      have hbl0 : diffSideLowThreshold cmdp = 0 := by
        have h1 : ¬(cmdp.p 0 + cmdp.p 1 < 1) := by linarith
        have h2 : ¬(1 < cmdp.p 0 + cmdp.p 1) := by linarith
        rw [diffSideLowThreshold_def, ite_eq_right h1, ite_eq_right h2]
      linarith
    obtain ⟨hgt, heta_le, _, hden⟩ := eta1Minus_diffSide_bounds cmdp hp0 hb hbl hsum
    obtain ⟨hmem_ψ, _⟩ := psiOne_spec cmdp hp0 hsum
    have hvis : 1 - cmdp.γ * cmdp.p 0 + cmdp.γ * eta1Minus cmdp b ≠ 0 := by
      have h1 : cmdp.γ * cmdp.p 0 ≤ cmdp.γ := mul_le_of_le_one_right cmdp.hγ_nonneg (cmdp.hp 0).2
      have h2 : 0 ≤ cmdp.γ * eta1Minus cmdp b :=
        mul_nonneg cmdp.hγ_nonneg (by linarith [hgt, hmem_ψ.1, hp0])
      linarith [cmdp.hγ_lt_one]
    have hmul := visitationDist_one_mul_sub_eta1Minus cmdp b hden.ne' hvis
    simp only [stegaTV_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [sub_self, abs_zero, mul_zero, mul_zero, zero_add, abs_of_nonpos (sub_nonpos.2 heta_le)]
    linarith
  · have hlt : cmdp.p 0 + cmdp.p 1 < 1 :=
      lt_of_not_ge ((abs_half_sub_ge_iff_of_diffSide hp0 hp1).not.1 hcase)
    obtain ⟨hge, _, hlt_ψ, hden⟩ := eta0Plus_diffSide_bounds cmdp hp1 hb hbl hlt
    obtain ⟨hmem_ψ, _⟩ := psiZero_spec cmdp hp1 hlt
    have hvis : 1 - cmdp.γ * eta0Plus cmdp b + cmdp.γ * cmdp.p 1 ≠ 0 := by
      have h1 : cmdp.γ * eta0Plus cmdp b ≤ cmdp.γ :=
        mul_le_of_le_one_right cmdp.hγ_nonneg (by linarith [hlt_ψ, hmem_ψ.2, (cmdp.hp 1).1])
      have h2 : 0 ≤ cmdp.γ * cmdp.p 1 := mul_nonneg cmdp.hγ_nonneg (cmdp.hp 1).1
      linarith [cmdp.hγ_lt_one]
    have hmul := visitationDist_zero_mul_eta0Plus_sub cmdp b hden.ne' hvis
    simp only [stegaTV_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [sub_self, abs_zero, mul_zero, mul_zero, add_zero, abs_of_nonneg (sub_nonneg.2 hge)]
    linarith
  · rcases (mem_diffSideCoupledSet_iff _ _ _).1 (Classical.choose_spec hne) with
      ⟨hq1, hq2, _, _, _, hm⟩
    simp only [stegaTV_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [abs_of_nonneg (sub_nonneg.2 hq1.1), abs_of_nonpos (sub_nonpos.2 hq2.2)]
    rw [diffSideMargCost_def] at hm
    linarith
  · simp only [stegaTV_apply, sub_self, abs_zero, mul_zero, add_zero]
    exact hb
  · have hbh_le : diffSideHighThreshold cmdp ≤ b := (not_le.1 hbh).le
    rw [stegaTV_apply, stegaTV_apply, visitationDist_zero, visitationDist_one]
    dsimp
    rw [abs_of_pos (by linarith), abs_of_nonpos (by linarith)]
    have hden_half : (1 : ℝ) - cmdp.γ * (1 / 2) + cmdp.γ * (1 / 2) = 1 := by ring
    rw [hden_half, div_one, div_one]
    rw [diffSideHighThreshold_def] at hbh_le
    linarith

/-- Primal $\mathbf{P2}$-feasibility of `(visitationDist cmdp a, a)` for
`a = diffSideOptimalAction cmdp b` whenever $p_0 < \frac{1}{2} \le p_1$ and $b \ge 0$. -/
theorem diffSideOptimalAction_p2Feasible (cmdp : TwoStateStegaCMDP)
    (hp0 : cmdp.p 0 < 1 / 2) (hp1 : 1 / 2 ≤ cmdp.p 1) {b : ℝ} (hb : 0 ≤ b) :
    P2Feasible cmdp b (visitationDist cmdp (diffSideOptimalAction cmdp b))
      (diffSideOptimalAction cmdp b) := by
  have ha_mem := diffSideOptimalAction_mem_Icc cmdp hp0 hp1 hb
  exact ⟨visitationDist_flow_eq cmdp ha_mem, visitationDist_sum_eq_one cmdp ha_mem,
    diffSideOptimalAction_budget_le cmdp hp0 hp1 hb, visitationDist_nonneg cmdp ha_mem, ha_mem⟩

private theorem diffSideOptimalAction_p2Objective_zero (cmdp : TwoStateStegaCMDP)
    (hp0 : cmdp.p 0 < 1 / 2) (hp1 : 1 / 2 ≤ cmdp.p 1) :
    p2Objective (visitationDist cmdp (diffSideOptimalAction cmdp 0))
        (diffSideOptimalAction cmdp 0) =
      p2Objective (visitationDist cmdp cmdp.p) cmdp.p := by
  have hfeas := diffSideOptimalAction_p2Feasible cmdp hp0 hp1 le_rfl
  set d := visitationDist cmdp (diffSideOptimalAction cmdp 0)
  set a := diffSideOptimalAction cmdp 0
  rcases hfeas with ⟨hflow, hsum, _, hd, _⟩
  have htv0 : d 0 * stegaTV (cmdp.p 0) (a 0) = 0 :=
    le_antisymm (by linarith [mul_nonneg (hd 1) (stegaTV_nonneg (cmdp.p 1) (a 1))])
      (mul_nonneg (hd 0) (stegaTV_nonneg (cmdp.p 0) (a 0)))
  have htv1 : d 1 * stegaTV (cmdp.p 1) (a 1) = 0 :=
    le_antisymm (by linarith [mul_nonneg (hd 0) (stegaTV_nonneg (cmdp.p 0) (a 0))])
      (mul_nonneg (hd 1) (stegaTV_nonneg (cmdp.p 1) (a 1)))
  have ha0 : a 0 = cmdp.p 0 ∨ d 0 = 0 := by
    rcases mul_eq_zero.1 htv0 with h | h
    · exact Or.inr h
    · exact Or.inl ((stegaTV_eq_zero_iff (cmdp.p 0) (a 0)).1 h)
  have ha1 : a 1 = cmdp.p 1 ∨ d 1 = 0 := by
    rcases mul_eq_zero.1 htv1 with h | h
    · exact Or.inr h
    · exact Or.inl ((stegaTV_eq_zero_iff (cmdp.p 1) (a 1)).1 h)
  have hda0 : a 0 * d 0 = cmdp.p 0 * d 0 := by rcases ha0 with h | h <;> simp [h]
  have hda1 : a 1 * d 1 = cmdp.p 1 * d 1 := by rcases ha1 with h | h <;> simp [h]
  have hflow_p : (1 - cmdp.γ * cmdp.p 0) * d 0 - cmdp.γ * cmdp.p 1 * d 1 =
      cmdp.discountedInit 0 := by
    linear_combination hflow + cmdp.γ * hda0 + cmdp.γ * hda1
  have hd_eq : d = visitationDist cmdp cmdp.p :=
    (p2_flow_iff_eq_visitationDist cmdp cmdp.hp).1 ⟨hflow_p, hsum⟩
  rw [p2Objective_def, p2Objective_def]
  have he0 : d 0 * Real.binEntropy (a 0) =
      visitationDist cmdp cmdp.p 0 * Real.binEntropy (cmdp.p 0) := by
    rcases ha0 with h | h
    · rw [h, hd_eq]
    · rw [hd_eq] at h; rw [hd_eq, h, zero_mul, zero_mul]
  have he1 : d 1 * Real.binEntropy (a 1) =
      visitationDist cmdp cmdp.p 1 * Real.binEntropy (cmdp.p 1) := by
    rcases ha1 with h | h
    · rw [h, hd_eq]
    · rw [hd_eq] at h; rw [hd_eq, h, zero_mul, zero_mul]
  rw [he0, he1]

/-- **Theorem 3**: when $p_0 < \frac{1}{2} \le p_1$ and $b \ge 0$, the
policy `diffSideOptimalAction cmdp b` and its induced visitation distribution are globally optimal
for $\mathbf{P2}$ across all three budget regimes `[0, b_l')`, `[b_l', b_h']`, and `(b_h', ∞)`. -/
theorem diffSideOptimalAction_isP2Optimal (cmdp : TwoStateStegaCMDP)
    (hp0 : cmdp.p 0 < 1 / 2) (hp1 : 1 / 2 ≤ cmdp.p 1) {b : ℝ} (hb : 0 ≤ b) :
    IsP2Optimal cmdp b (visitationDist cmdp (diffSideOptimalAction cmdp b))
      (diffSideOptimalAction cmdp b) := by
  have hfeas := diffSideOptimalAction_p2Feasible cmdp hp0 hp1 hb
  refine ⟨hfeas, fun d' a' hfeas' ↦ ?_⟩
  rcases hb.eq_or_lt with rfl | hb_pos
  · have hzero := p2_isMaxOn_zero_budget cmdp
    exact (hzero.2 d' a' hfeas').trans_eq (diffSideOptimalAction_p2Objective_zero cmdp hp0 hp1).symm
  · rw [diffSideOptimalAction_def]
    split_ifs with hbl hcase hbh hne
    · exact (diffSide_cert_regime1a cmdp hp0 hp1 hb_pos hbl hcase).1 d' a' hfeas'
    · have hlt : cmdp.p 0 + cmdp.p 1 < 1 :=
        lt_of_not_ge ((abs_half_sub_ge_iff_of_diffSide hp0 hp1).not.1 hcase)
      exact (diffSide_cert_regime1b cmdp hp1 hb_pos hbl hlt).1 d' a' hfeas'
    · exact (diffSide_cert_regime2 cmdp (Classical.choose_spec hne)).1 d' a' hfeas'
    · exfalso
      exact hne (exists_mem_diffSideCoupledSet cmdp hp0 hp1 (not_lt.1 hbl) hbh (Or.inl hb_pos))
    · exact (diffSide_cert_regime3 cmdp hp0 hp1 (not_le.1 hbh).le).1 d' a' hfeas'

/-- **Theorem 3** (`\label{thm:p0p1diffside}`, occupancy-measure form for $\mathbf{P1}$ and
stationary trajectory policy): when $p_0 < \frac{1}{2} \le p_1$ and $b \ge 0$, the deterministic
stationary policy `fun s ↦ Measure.dirac (diffSideOptimalAction cmdp b s)` induces an optimal
occupancy measure `occupancyOfPolicy` for $\mathbf{P1}$. -/
theorem diffSideOptimalAction_isP1Optimal (cmdp : TwoStateStegaCMDP)
    (hp0 : cmdp.p 0 < 1 / 2) (hp1 : 1 / 2 ≤ cmdp.p 1) {b : ℝ} (hb : 0 ≤ b) :
    IsP1Optimal cmdp b
      (occupancyOfPolicy cmdp (fun s ↦ Measure.dirac (diffSideOptimalAction cmdp b s))) := by
  rw [occupancyOfPolicy_dirac cmdp (diffSideOptimalAction_mem_Icc cmdp hp0 hp1 hb)]
  exact isP1Optimal_diracOccupancy cmdp (diffSideOptimalAction_isP2Optimal cmdp hp0 hp1 hb)

/-- Strict uniqueness of the optimal action pair in Theorem 3 whenever both states have positive
visitation frequency `0 < visitationDist cmdp (diffSideOptimalAction cmdp b) s`. -/
theorem diffSideOptimalAction_unique_of_pos (cmdp : TwoStateStegaCMDP)
    (hp0 : cmdp.p 0 < 1 / 2) (hp1 : 1 / 2 ≤ cmdp.p 1) {b : ℝ} (hb : 0 ≤ b)
    (hd0_pos : 0 < visitationDist cmdp (diffSideOptimalAction cmdp b) 0)
    (hd1_pos : 0 < visitationDist cmdp (diffSideOptimalAction cmdp b) 1)
    {d' a' : Fin 2 → ℝ} (hfeas' : P2Feasible cmdp b d' a')
    (heq' : p2Objective d' a' =
      p2Objective (visitationDist cmdp (diffSideOptimalAction cmdp b))
        (diffSideOptimalAction cmdp b)) :
    d' = visitationDist cmdp (diffSideOptimalAction cmdp b) ∧
      a' = diffSideOptimalAction cmdp b := by
  rcases hb.eq_or_lt with rfl | hb_pos
  · have hfeas := diffSideOptimalAction_p2Feasible cmdp hp0 hp1 le_rfl
    set a := diffSideOptimalAction cmdp 0
    have htv0 : visitationDist cmdp a 0 * stegaTV (cmdp.p 0) (a 0) = 0 :=
      le_antisymm
        (by linarith [mul_nonneg hd1_pos.le (stegaTV_nonneg (cmdp.p 1) (a 1)), hfeas.2.2.1])
        (mul_nonneg hd0_pos.le (stegaTV_nonneg (cmdp.p 0) (a 0)))
    have htv1 : visitationDist cmdp a 1 * stegaTV (cmdp.p 1) (a 1) = 0 :=
      le_antisymm
        (by linarith [mul_nonneg hd0_pos.le (stegaTV_nonneg (cmdp.p 0) (a 0)), hfeas.2.2.1])
        (mul_nonneg hd1_pos.le (stegaTV_nonneg (cmdp.p 1) (a 1)))
    have ha0 : a 0 = cmdp.p 0 :=
      (stegaTV_eq_zero_iff (cmdp.p 0) (a 0)).1 ((mul_eq_zero.1 htv0).resolve_left hd0_pos.ne')
    have ha1 : a 1 = cmdp.p 1 :=
      (stegaTV_eq_zero_iff (cmdp.p 1) (a 1)).1 ((mul_eq_zero.1 htv1).resolve_left hd1_pos.ne')
    have ha_eq : a = cmdp.p := by ext s; fin_cases s <;> simp [ha0, ha1]
    rw [ha_eq] at hd0_pos hd1_pos ⊢
    rcases hfeas' with ⟨hflow', hsum', htv', hd', ha'⟩
    have htv0' : d' 0 * stegaTV (cmdp.p 0) (a' 0) = 0 :=
      le_antisymm (by linarith [mul_nonneg (hd' 1) (stegaTV_nonneg (cmdp.p 1) (a' 1))])
        (mul_nonneg (hd' 0) (stegaTV_nonneg (cmdp.p 0) (a' 0)))
    have htv1' : d' 1 * stegaTV (cmdp.p 1) (a' 1) = 0 :=
      le_antisymm (by linarith [mul_nonneg (hd' 0) (stegaTV_nonneg (cmdp.p 0) (a' 0))])
        (mul_nonneg (hd' 1) (stegaTV_nonneg (cmdp.p 1) (a' 1)))
    have hda0 : a' 0 * d' 0 = cmdp.p 0 * d' 0 := by
      rcases mul_eq_zero.1 htv0' with h | h
      · simp [h]
      · simp [(stegaTV_eq_zero_iff (cmdp.p 0) (a' 0)).1 h]
    have hda1 : a' 1 * d' 1 = cmdp.p 1 * d' 1 := by
      rcases mul_eq_zero.1 htv1' with h | h
      · simp [h]
      · simp [(stegaTV_eq_zero_iff (cmdp.p 1) (a' 1)).1 h]
    have hflow_p : (1 - cmdp.γ * cmdp.p 0) * d' 0 - cmdp.γ * cmdp.p 1 * d' 1 =
        cmdp.discountedInit 0 := by
      linear_combination hflow' + cmdp.γ * hda0 + cmdp.γ * hda1
    have hd_eq : d' = visitationDist cmdp cmdp.p :=
      (p2_flow_iff_eq_visitationDist cmdp cmdp.hp).1 ⟨hflow_p, hsum'⟩
    refine ⟨hd_eq, ?_⟩
    have ha0' : a' 0 = cmdp.p 0 :=
      (stegaTV_eq_zero_iff (cmdp.p 0) (a' 0)).1
        ((mul_eq_zero.1 htv0').resolve_left (hd_eq ▸ hd0_pos).ne')
    have ha1' : a' 1 = cmdp.p 1 :=
      (stegaTV_eq_zero_iff (cmdp.p 1) (a' 1)).1
        ((mul_eq_zero.1 htv1').resolve_left (hd_eq ▸ hd1_pos).ne')
    ext s; fin_cases s <;> simp [ha0', ha1']
  · rw [diffSideOptimalAction_def] at hd0_pos hd1_pos heq' ⊢
    split_ifs at hd0_pos hd1_pos heq' ⊢ with hbl hcase hbh hne
    · exact (diffSide_cert_regime1a cmdp hp0 hp1 hb_pos hbl hcase).2
        hd0_pos hd1_pos d' a' hfeas' heq'
    · have hlt : cmdp.p 0 + cmdp.p 1 < 1 :=
        lt_of_not_ge ((abs_half_sub_ge_iff_of_diffSide hp0 hp1).not.1 hcase)
      exact (diffSide_cert_regime1b cmdp hp1 hb_pos hbl hlt).2
        hd0_pos hd1_pos d' a' hfeas' heq'
    · exact (diffSide_cert_regime2 cmdp (Classical.choose_spec hne)).2
        hd0_pos hd1_pos d' a' hfeas' heq'
    · exfalso
      exact hne (exists_mem_diffSideCoupledSet cmdp hp0 hp1 (not_lt.1 hbl) hbh (Or.inl hb_pos))
    · exact (diffSide_cert_regime3 cmdp hp0 hp1 (not_le.1 hbh).le).2
        hd0_pos hd1_pos d' a' hfeas' heq'

/-- Intended-domain instantiation on `benchmarkDiffSideCMDP` (`p = (3/10, 9/10)`,
`initDist = (4/5, 1/5)`, `γ = 1/2`): `diffSideHighThreshold = 27/50`, `1/20 < diffSideLowThreshold`,
`diffSideOptimalAction benchmarkDiffSideCMDP (1/20) = ![3/10, 307/370]`,
`diffSideOptimalAction benchmarkDiffSideCMDP (1/5)` is the unique element of
`diffSideCoupledSet benchmarkDiffSideCMDP (1/5)`, and
`diffSideOptimalAction benchmarkDiffSideCMDP (3/5) = ![1/2, 1/2]`. -/
theorem benchmarkDiffSideCMDP_optimal :
    diffSideHighThreshold benchmarkDiffSideCMDP = 27 / 50 ∧
      1 / 20 < diffSideLowThreshold benchmarkDiffSideCMDP ∧
      diffSideOptimalAction benchmarkDiffSideCMDP (1 / 20) = ![3 / 10, 307 / 370] ∧
      (∃! q, q ∈ diffSideCoupledSet benchmarkDiffSideCMDP (1 / 5) ∧
        diffSideOptimalAction benchmarkDiffSideCMDP (1 / 5) = ![q.1, q.2]) ∧
      diffSideOptimalAction benchmarkDiffSideCMDP (3 / 5) = ![1 / 2, 1 / 2] ∧
      ∀ b ≥ 0, IsP2Optimal benchmarkDiffSideCMDP b
        (visitationDist benchmarkDiffSideCMDP (diffSideOptimalAction benchmarkDiffSideCMDP b))
        (diffSideOptimalAction benchmarkDiffSideCMDP b) := by
  have hp0_eq : benchmarkDiffSideCMDP.p 0 = 3 / 10 := rfl
  have hp1_eq : benchmarkDiffSideCMDP.p 1 = 9 / 10 := rfl
  have hγ_eq : benchmarkDiffSideCMDP.γ = 1 / 2 := rfl
  have hp0 : benchmarkDiffSideCMDP.p 0 < 1 / 2 := by rw [hp0_eq]; norm_num
  have hp1 : (1 / 2 : ℝ) ≤ benchmarkDiffSideCMDP.p 1 := by rw [hp1_eq]; norm_num
  have hinit0 : benchmarkDiffSideCMDP.discountedInit 0 = 2 / 5 := by
    rw [TwoStateStegaCMDP.discountedInit_def, hγ_eq]
    have hi0 : benchmarkDiffSideCMDP.initProb 0 = 4 / 5 := by
      rw [TwoStateStegaCMDP.initProb_def]
      change (twoStatePMF (4 / 5) (by norm_num) 0).toReal = 4 / 5
      rw [twoStatePMF_apply_zero, ENNReal.toReal_ofReal (by norm_num)]
    rw [hi0]
    norm_num
  have hbh : diffSideHighThreshold benchmarkDiffSideCMDP = 27 / 50 := by
    rw [diffSideHighThreshold_def, hinit0, hp0_eq, hp1_eq, hγ_eq]
    norm_num
  have hsum_gt : 1 < benchmarkDiffSideCMDP.p 0 + benchmarkDiffSideCMDP.p 1 := by
    rw [hp0_eq, hp1_eq]; norm_num
  obtain ⟨hmem_ψ, hphi_ψ⟩ := psiOne_spec benchmarkDiffSideCMDP hp0 hsum_gt
  have hψ_ge : (7 / 10 : ℝ) ≤ psiOne benchmarkDiffSideCMDP := by
    have := hmem_ψ.1
    rw [hp0_eq] at this
    linarith
  have hψ_lt : psiOne benchmarkDiffSideCMDP < 4 / 5 := by
    by_contra! hle
    have h45_co : (4 / 5 : ℝ) ∈ Ico (1 / 2) 1 := by norm_num
    have hψ_co : psiOne benchmarkDiffSideCMDP ∈ Ico (1 / 2) 1 :=
      ⟨by linarith [hmem_ψ.1], hmem_ψ.2.trans_le (benchmarkDiffSideCMDP.hp 1).2⟩
    have hmono := (phiMinus_strictMonoOn benchmarkDiffSideCMDP hp0).monotoneOn h45_co hψ_co hle
    rw [hphi_ψ, hp0_eq] at hmono
    have h45_val : phiMinus benchmarkDiffSideCMDP (4 / 5) =
        -(2 / 5) * Real.log (1 / 4) - Real.log (1 / 5) := by
      rw [phiMinus_def, hp0_eq, hp1_eq, hγ_eq]
      ring_nf
    have h310_val : phiPlus benchmarkDiffSideCMDP (3 / 10) =
        (8 / 5) * Real.log (7 / 3) - Real.log (7 / 10) := by
      rw [phiPlus_def, hp0_eq, hp1_eq, hγ_eq]
      ring_nf
    have hphi_lt : phiPlus benchmarkDiffSideCMDP (3 / 10) <
        phiMinus benchmarkDiffSideCMDP (4 / 5) := by
      rw [h45_val, h310_val]
      have hlog1 : Real.log ((7 / 3 : ℝ) ^ 8 * (10 / 7) ^ 5) <
          Real.log ((4 : ℝ) ^ 2 * 5 ^ 5) :=
        Real.log_lt_log (by positivity) (by norm_num)
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog1
      have h14 : Real.log (1 / 4 : ℝ) = -Real.log 4 := by rw [one_div, Real.log_inv]
      have h15 : Real.log (1 / 5 : ℝ) = -Real.log 5 := by rw [one_div, Real.log_inv]
      have h710 : Real.log (7 / 10 : ℝ) = -Real.log (10 / 7) := by
        rw [← Real.log_inv, inv_div]
      rw [h14, h15, h710]
      linarith
    linarith
  have hnot_lt : ¬(benchmarkDiffSideCMDP.p 0 + benchmarkDiffSideCMDP.p 1 < 1) :=
    not_lt.2 hsum_gt.le
  set den : ℝ := 1 - (1 / 2 : ℝ) * (3 / 10) + (1 / 2) * psiOne benchmarkDiffSideCMDP
  have hden_pos : 0 < den := by dsimp [den]; linarith [hψ_ge]
  have h120_lt : (1 / 20 : ℝ) < diffSideLowThreshold benchmarkDiffSideCMDP := by
    rw [diffSideLowThreshold_def, ite_eq_right hnot_lt, ite_eq_left hsum_gt,
      hinit0, hp0_eq, hp1_eq, hγ_eq]
    change (1 / 20 : ℝ) <
      2 * ((1 - (1 / 2 : ℝ) * (3 / 10) - 2 / 5) / den) * (9 / 10 - psiOne benchmarkDiffSideCMDP)
    have hden_lt : den < 5 / 4 := by dsimp [den]; linarith
    have hnum_gt : (1 / 10 : ℝ) < 9 / 10 - psiOne benchmarkDiffSideCMDP := by linarith
    calc
      (1 / 20 : ℝ) < (9 / 10) * ((1 / 10 : ℝ) / (5 / 4)) := by norm_num
      _ < (9 / 10) * ((9 / 10 - psiOne benchmarkDiffSideCMDP) / (5 / 4)) := by gcongr
      _ ≤ (9 / 10) * ((9 / 10 - psiOne benchmarkDiffSideCMDP) / den) := by gcongr
      _ = 2 * ((1 - (1 / 2 : ℝ) * (3 / 10) - 2 / 5) / den) *
            (9 / 10 - psiOne benchmarkDiffSideCMDP) := by ring
  have hbl_lt : diffSideLowThreshold benchmarkDiffSideCMDP < 1 / 5 := by
    rw [diffSideLowThreshold_def, ite_eq_right hnot_lt, ite_eq_left hsum_gt,
      hinit0, hp0_eq, hp1_eq, hγ_eq]
    change 2 * ((1 - (1 / 2 : ℝ) * (3 / 10) - 2 / 5) / den) *
      (9 / 10 - psiOne benchmarkDiffSideCMDP) < 1 / 5
    have hden_ge : (6 / 5 : ℝ) ≤ den := by dsimp [den]; linarith
    have hnum_le : 9 / 10 - psiOne benchmarkDiffSideCMDP ≤ 1 / 5 := by linarith
    calc
      2 * ((1 - (1 / 2 : ℝ) * (3 / 10) - 2 / 5) / den) *
          (9 / 10 - psiOne benchmarkDiffSideCMDP)
          = (9 / 10) * ((9 / 10 - psiOne benchmarkDiffSideCMDP) / den) := by ring
      _ ≤ (9 / 10) * ((1 / 5 : ℝ) / den) := by gcongr
      _ ≤ (9 / 10) * ((1 / 5 : ℝ) / (6 / 5)) := by gcongr
      _ < 1 / 5 := by norm_num
  refine ⟨hbh, h120_lt, ?_, ?_, ?_, fun b hb ↦ diffSideOptimalAction_isP2Optimal _ hp0 hp1 hb⟩
  · have h2 : |1 / 2 - benchmarkDiffSideCMDP.p 1| ≥ |1 / 2 - benchmarkDiffSideCMDP.p 0| := by
      rw [hp0_eq, hp1_eq]; norm_num
    have heta : eta1Minus benchmarkDiffSideCMDP (1 / 20) = 307 / 370 := by
      rw [eta1Minus_def, hinit0, hp0_eq, hp1_eq, hγ_eq]
      norm_num
    rw [diffSideOptimalAction_def, ite_eq_left h120_lt, ite_eq_left h2, hp0_eq, heta]
  · obtain ⟨q, hq, huniq⟩ := diffSideCoupledSet_singleton benchmarkDiffSideCMDP hp0 hp1
      hbl_lt.le (by rw [hbh]; norm_num) (Or.inl (by norm_num))
    have heq_opt := diffSideOptimalAction_eq_of_mem_coupledSet benchmarkDiffSideCMDP hp0
      hbl_lt.le (by rw [hbh]; norm_num) hq
    exact ⟨q, ⟨hq, heq_opt⟩, fun q' ⟨hq', _⟩ ↦ huniq q' hq'⟩
  · have hnot_lt3 : ¬((3 / 5 : ℝ) < diffSideLowThreshold benchmarkDiffSideCMDP) := by linarith
    have hnot_le3 : ¬((3 / 5 : ℝ) ≤ diffSideHighThreshold benchmarkDiffSideCMDP) := by
      rw [hbh]; norm_num
    rw [diffSideOptimalAction_def, ite_eq_right hnot_lt3, ite_eq_right hnot_le3]

end DiffSideTheorem3

end Papers.arxiv_2502_01827
