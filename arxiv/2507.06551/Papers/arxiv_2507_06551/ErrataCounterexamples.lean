module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: He Liu, Xiongbo Zheng, Xiaole Li, Mingze
   Ji, "A Family of Block-Centered Schemes for Contaminant Transport Equations with Adsorption
   via Integral Method with Variational Limit", arXiv:2507.06551,
   https://arxiv.org/abs/2507.06551. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_06551.Defs
public import Papers.arxiv_2507_06551.VariationalLimit
public import Papers.arxiv_2507_06551.DirichletAndExamples
public import Papers.arxiv_2507_06551.DiscreteOperators

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Counterexamples for Source Discrepancies

Self-contained, compiling counterexamples demonstrating each mathematical discrepancy identified
in the manuscript (`arXiv:2507.06551`), proved under standard Lean axioms without unfolding any
definitions from imported project modules:

* **Erratum #1 (`erratum1_lemma41_unabsoluted_Ra`)**: Lemma 4.1 (`\label{lem-3.1}`,
  `Manuscript.tex:869`) writes $R_a = a_0 - 2 a_1 - 2 a_2$ without absolute values; at $m = 0$,
  $a_2 = 1/10$, $J = 5$, $h = 1$, and $C \equiv 1$, the standing stability criterion
  $a_0 - 2|a_1| - 2|a_2| > 0$ holds yet $\langle \mathcal{A} C, C \rangle = 5 < 11 =
  R_a \lVert C \rVert^2$.
* **Erratum #2 (`erratum2_*`)**: The $h^8$ truncation error coefficients in `\eqref{eq-opp}`
  (`Manuscript.tex:473`) and `\eqref{eq-op}` (`Manuscript.tex:547`) omit constant and $m^2$
  contributions from $\mathcal{H}$ and $\delta$, while `\eqref{A-2}` (`Manuscript.tex:1478`) and
  `\eqref{B-1}` (`Manuscript.tex:1490`) carry a spurious factor of $h$ and `\eqref{B-1}` omits
  $b_1$ in the cubic term.
* **Erratum #3 (`erratum3_hos4_parameter_swap`)**: In Section 5 (`Manuscript.tex:1231-1232`),
  the HOS4 parameter pairs $(9\sqrt{3/119}, 183/76160)$ and $(2\sqrt{6/7}, 1/70)$ from
  `Manuscript.tex:587-592` are swapped between $(m, a_2)$ and $(m^*, a_2^*)$, leaving non-zero
  $h^6$ error coefficients ($-11/17136$ and $11/32256$).
* **Erratum #4 (`erratum4_*`)**: Without an additional bound such as $m^2 < 7/2$, Theorem 4.2
  (`Manuscript.tex:951-1049`) fails even for $u \equiv D \equiv 1, \phi \equiv f \equiv 0$, as
  shown by an exponentially growing period-3 mode at $m = 3/\sqrt{2}, a_2 = 3/32$; omitting
  `\eqref{eq-dis2}` at $n = 0$ causes $O(h^{-2})$ flux blowup at $J = 2$; and $L_u := \max(u)$
  (`Manuscript.tex:985`) fails for negative velocities such as $u(x) = \cos(2\pi x) - 2$.
* **Erratum #5 (`erratum5_hos2d_left_boundary_index`)**: The left-boundary formula for
  $\hat{\delta} w_{i+\lambda}$ (`Manuscript.tex:795`) is indexed at $i = 0$ instead of $i = 1$
  when $\lambda = 0$, incurring $O(h)$ error against $w'(x_0)$.
-/

public section

namespace Papers.arxiv_2507_06551

open scoped BigOperators

/-! ### 1. Erratum #1: Un-absoluted Coercivity Radius in Lemma 4.1 -/

section Erratum1

/-- Literal un-absoluted coercivity constant $R_a = a_0 - 2 a_1 - 2 a_2$ stated in Lemma 4.1
(`\label{lem-3.1}`, `Manuscript.tex:869`). -/
noncomputable def literalRa (m a2 : ℝ) : ℝ := coeffA0 m a2 - 2 * coeffA1 m a2 - 2 * coeffA2 a2

theorem literalRa_def (m : ℝ) :
    literalRa m = fun a2 ↦ coeffA0 m a2 - 2 * coeffA1 m a2 - 2 * coeffA2 a2 := by rfl

@[simp, grind =]
theorem literalRa_apply (m a2 : ℝ) :
    literalRa m a2 = coeffA0 m a2 - 2 * coeffA1 m a2 - 2 * coeffA2 a2 := by rfl

/-- Counterexample to Lemma 4.1 (`\label{lem-3.1}`, `Manuscript.tex:869`) with un-absoluted
$R_a = a_0 - 2 a_1 - 2 a_2$: at $m = 0$, $a_2 = 1/10$, $J = 5$, $h = 1$, and $C \equiv 1$, the
standing stability criterion $a_0 - 2|a_1| - 2|a_2| > 0$ holds, yet
$\langle \mathcal{A} C, C \rangle = 5 < 11 = R_a \lVert C \rVert^2$. -/
theorem erratum1_lemma41_unabsoluted_Ra :
    let C : ZMod 5 → ℝ := fun _ ↦ 1
    0 < coercivityRadius 0 (1 / 10) ∧
      literalRa 0 (1 / 10) = 11 / 5 ∧
      gridInner 1 (avgOp 5 0 (1 / 10) C) C = 5 ∧
      gridNormSq 1 C = 5 ∧
      gridInner 1 (avgOp 5 0 (1 / 10) C) C < literalRa 0 (1 / 10) * gridNormSq 1 C := by
  dsimp only
  have hcr : 0 < coercivityRadius 0 (1 / 10) := by
    simp only [coercivityRadius_apply, coeffA0_apply, coeffA1_apply, coeffA2_apply]
    norm_num
  have hlra : literalRa 0 (1 / 10) = 11 / 5 := by
    simp only [literalRa_apply, coeffA0_apply, coeffA1_apply, coeffA2_apply]
    norm_num
  have hcard : (∑ _i : ZMod 5, (1 : ℝ)) = 5 := by
    simp [Finset.sum_const, Finset.card_univ, ZMod.card]
  have hinner : gridInner 1 (avgOp 5 0 (1 / 10) fun _ ↦ 1) (fun _ ↦ 1) = 5 := by
    simp only [gridInner_apply, avgOp_apply, coeffA0_apply, coeffA1_apply, coeffA2_apply]
    norm_num [hcard]
  have hnorm : gridNormSq 1 (fun _ : ZMod 5 ↦ (1 : ℝ)) = 5 := by
    simp only [gridNormSq_apply]
    norm_num [hcard]
  refine ⟨hcr, hlra, hinner, hnorm, ?_⟩
  rw [hlra, hinner, hnorm]
  norm_num

end Erratum1

/-! ### 2. Erratum #2: Truncation Error `h^8` Terms and Appendix A Expansions -/

section Erratum2

private lemma iteratedDeriv_mul_pow_at_zero (c : ℝ) (n k : ℕ) :
    iteratedDeriv n (fun x : ℝ ↦ c * x ^ k) 0 = if n = k then c * (k.factorial : ℝ) else 0 := by
  induction n generalizing c k with
  | zero =>
    simp only [iteratedDeriv_zero]
    cases k <;> simp
  | succ n ih =>
    rw [iteratedDeriv_succ']
    cases k with
    | zero =>
      have hc : (fun x : ℝ ↦ c * x ^ 0) = fun _ ↦ c := by ext x; simp
      have hd : deriv (fun _ : ℝ ↦ c) = fun _ ↦ 0 := by ext x; simp
      rw [hc, hd]
      have hz := ih 0 0
      simp
    | succ k =>
      have hd : deriv (fun x : ℝ ↦ c * x ^ (k + 1)) = fun x ↦ (c * ((k : ℝ) + 1)) * x ^ k := by
        ext x
        exact (((hasDerivAt_pow (k + 1) x).const_mul c).congr_deriv
          (by push_cast; ring)).deriv
      rw [hd, ih]
      split_ifs with h1 h2 h2
      · rw [Nat.factorial_succ]
        push_cast
        ring
      · omega
      · omega
      · rfl

private lemma iteratedDeriv_div_pow_at_zero (d : ℝ) (n k : ℕ) :
    iteratedDeriv n (fun x : ℝ ↦ x ^ k / d) 0 =
      if n = k then (k.factorial : ℝ) / d else 0 := by
  have heq : (fun x : ℝ ↦ x ^ k / d) = fun x ↦ d⁻¹ * x ^ k := by
    ext x; ring
  rw [heq, iteratedDeriv_mul_pow_at_zero]
  split_ifs <;> ring

/-- Counterexample to the $h^8$ term of `\eqref{eq-opp}` (`Manuscript.tex:473`): on
$w(x) = x^9 / 9!$, $v = w'$, $m = 0$, $a_2 = 0$, $h = 1$, $x = 0$, we have
$w^{(5)}(0) = w^{(7)}(0) = 0$ and $w^{(9)}(0) = 1$, yet
$\mathcal{A} v(0) - \mathcal{H} w(0) = 1/4320 \ne 0$. -/
theorem erratum2_eq_opp_h8 :
    let w : ℝ → ℝ := fun x ↦ x ^ 9 / 362880
    let v : ℝ → ℝ := fun x ↦ x ^ 8 / 40320
    deriv w = v ∧
      iteratedDeriv 5 w 0 = 0 ∧
      iteratedDeriv 7 w 0 = 0 ∧
      iteratedDeriv 9 w 0 = 1 ∧
      contAvgOp 0 0 v 1 0 - contNodeDiffOp 0 w 1 0 = 1 / 4320 ∧
      contAvgOp 0 0 v 1 0 - contNodeDiffOp 0 w 1 0 ≠
        ((3024 * (0 : ℝ) + (0 : ℝ) ^ 2) / 241920) * (1 : ℝ) ^ 8 * iteratedDeriv 9 w 0 := by
  dsimp only
  have hdw : deriv (fun x : ℝ ↦ x ^ 9 / 362880) = fun x ↦ x ^ 8 / 40320 := by
    ext x
    exact (((hasDerivAt_pow 9 x).div_const 362880).congr_deriv (by ring)).deriv
  have hd5 : iteratedDeriv 5 (fun x : ℝ ↦ x ^ 9 / 362880) 0 = 0 := by
    rw [iteratedDeriv_div_pow_at_zero]; norm_num
  have hd7 : iteratedDeriv 7 (fun x : ℝ ↦ x ^ 9 / 362880) 0 = 0 := by
    rw [iteratedDeriv_div_pow_at_zero]; norm_num
  have hd9 : iteratedDeriv 9 (fun x : ℝ ↦ x ^ 9 / 362880) 0 = 1 := by
    rw [iteratedDeriv_div_pow_at_zero]
    norm_num [Nat.factorial]
  have heval : contAvgOp 0 0 (fun x ↦ x ^ 8 / 40320) 1 0 -
      contNodeDiffOp 0 (fun x ↦ x ^ 9 / 362880) 1 0 = 1 / 4320 := by
    simp only [contAvgOp_apply, contNodeDiffOp_apply, coeffA0_apply, coeffA1_apply,
      coeffA2_apply, coeffD1_apply, coeffD2_apply]
    norm_num
  refine ⟨hdw, hd5, hd7, hd9, heval, ?_⟩
  rw [hd9, heval]
  norm_num

/-- Counterexample to the $h^8$ term of `\eqref{eq-op}` (`Manuscript.tex:547`): on
$w(x) = x^9 / 9!$, $v = w'$, $m = 0$, $a_2 = 0$, $h = 1$, $x = 0$, we have
$\mathcal{A} v(0) - \delta w(0) = 13/1474560 \ne 0$. -/
theorem erratum2_eq_op_h8 :
    let w : ℝ → ℝ := fun x ↦ x ^ 9 / 362880
    let v : ℝ → ℝ := fun x ↦ x ^ 8 / 40320
    deriv w = v ∧
      iteratedDeriv 5 w 0 = 0 ∧
      iteratedDeriv 7 w 0 = 0 ∧
      iteratedDeriv 9 w 0 = 1 ∧
      contAvgOp 0 0 v 1 0 - contStagDiffOp 0 w 1 0 = 13 / 1474560 ∧
      contAvgOp 0 0 v 1 0 - contStagDiffOp 0 w 1 0 ≠
        ((3024 * (0 : ℝ) + (0 : ℝ) ^ 2) / 241920) * (1 : ℝ) ^ 8 * iteratedDeriv 9 w 0 := by
  dsimp only
  have hdw : deriv (fun x : ℝ ↦ x ^ 9 / 362880) = fun x ↦ x ^ 8 / 40320 := by
    ext x
    exact (((hasDerivAt_pow 9 x).div_const 362880).congr_deriv (by ring)).deriv
  have hd5 : iteratedDeriv 5 (fun x : ℝ ↦ x ^ 9 / 362880) 0 = 0 := by
    rw [iteratedDeriv_div_pow_at_zero]; norm_num
  have hd7 : iteratedDeriv 7 (fun x : ℝ ↦ x ^ 9 / 362880) 0 = 0 := by
    rw [iteratedDeriv_div_pow_at_zero]; norm_num
  have hd9 : iteratedDeriv 9 (fun x : ℝ ↦ x ^ 9 / 362880) 0 = 1 := by
    rw [iteratedDeriv_div_pow_at_zero]
    norm_num [Nat.factorial]
  have heval : contAvgOp 0 0 (fun x ↦ x ^ 8 / 40320) 1 0 -
      contStagDiffOp 0 (fun x ↦ x ^ 9 / 362880) 1 0 = 13 / 1474560 := by
    simp only [contAvgOp_apply, contStagDiffOp_apply, coeffA0_apply, coeffA1_apply,
      coeffA2_apply, coeffB1_apply, coeffB2_apply]
    norm_num
  refine ⟨hdw, hd5, hd7, hd9, heval, ?_⟩
  rw [hd9, heval]
  norm_num

/-- Counterexample to `\eqref{A-2}` (`Manuscript.tex:1478`) showing the spurious factor of $h$:
on $w(x) = x$, $m = 0$, $h = 2$, $x = 0$, $\mathcal{H}(0) w(0) = 1 \ne 2$. -/
theorem erratum2_appA2_spurious_h :
    deriv id (0 : ℝ) = 1 ∧
      contNodeDiffOp 0 id 2 0 = 1 ∧
      (2 * coeffD1 0 + 4 * coeffD2 0) * deriv id 0 * 2 = 2 ∧
      contNodeDiffOp 0 id 2 0 ≠ (2 * coeffD1 0 + 4 * coeffD2 0) * deriv id 0 * 2 := by
  have hd : deriv id (0 : ℝ) = 1 := by simp
  have hop : contNodeDiffOp 0 id 2 0 = 1 := by
    simp only [contNodeDiffOp_apply, coeffD1_apply, coeffD2_apply, id_eq]
    norm_num
  have hlit : (2 * coeffD1 0 + 4 * coeffD2 0) * deriv id 0 * 2 = 2 := by
    rw [hd]
    simp only [coeffD1_apply, coeffD2_apply]
    norm_num
  refine ⟨hd, hop, hlit, ?_⟩
  rw [hop, hlit]
  norm_num

/-- Counterexample to `\eqref{B-1}` (`Manuscript.tex:1490`) showing the spurious factor of $h$
and missing $b_1$ coefficient in the cubic term: on $w(x) = x^3 / 6$, $m = 0$, $h = 2$, $x = 0$,
$\delta(0) w(0) = 0 \ne -1/24$. -/
theorem erratum2_appB1_spurious_h_and_missing_b1 :
    let w : ℝ → ℝ := fun x ↦ x ^ 3 / 6
    iteratedDeriv 3 w 0 = 1 ∧
      contStagDiffOp 0 w 2 0 = 0 ∧
      (9 / 8 * coeffB2 0 + 1 / 24) * iteratedDeriv 3 w 0 * 2 ^ 3 = -(1 / 24) ∧
      contStagDiffOp 0 w 2 0 ≠ (9 / 8 * coeffB2 0 + 1 / 24) * iteratedDeriv 3 w 0 * 2 ^ 3 := by
  dsimp only
  have hd3 : iteratedDeriv 3 (fun x : ℝ ↦ x ^ 3 / 6) 0 = 1 := by
    rw [iteratedDeriv_div_pow_at_zero]
    norm_num [Nat.factorial]
  have hop : contStagDiffOp 0 (fun x : ℝ ↦ x ^ 3 / 6) 2 0 = 0 := by
    simp only [contStagDiffOp_apply, coeffB1_apply, coeffB2_apply]
    norm_num
  have hlit : (9 / 8 * coeffB2 0 + 1 / 24) *
      iteratedDeriv 3 (fun x : ℝ ↦ x ^ 3 / 6) 0 * 2 ^ 3 = -(1 / 24) := by
    rw [hd3]
    simp only [coeffB2_apply]
    norm_num
  refine ⟨hd3, hop, hlit, ?_⟩
  rw [hop, hlit]
  norm_num

end Erratum2

/-! ### 3. Erratum #3: HOS4 Parameter Swap in Section 5 -/

section Erratum3

/-- Verification of the HOS4 parameter pairing (`Manuscript.tex:587-592` vs `1231-1232`):
`(hos4NodeM, hos4NodeA2)` cancels both the $h^4$ and $h^6$ node-centered error coefficients,
and `(hos4StagM, hos4StagA2)` cancels both the $h^4$ and $h^6$ staggered coefficients, whereas
the swapped pairs `(hos4StagM, hos4StagM^2 / 72 - 1 / 30)` and
`(hos4NodeM, hos4NodeM^2 / 288 - 3 / 640)` from `Manuscript.tex:1231-1232` leave non-zero $h^6$
coefficients $-11/17136$ and $11/32256$ respectively. -/
theorem erratum3_hos4_parameter_swap :
    let mSwapNode : ℝ := hos4StagM
    let a2SwapNode : ℝ := mSwapNode ^ 2 / 72 - 1 / 30
    let mSwapStag : ℝ := hos4NodeM
    let a2SwapStag : ℝ := mSwapStag ^ 2 / 288 - 3 / 640
    (1 / 30 + hos4NodeA2 - hos4NodeM ^ 2 / 72 = 0 ∧
        (15 + 630 * hos4NodeA2 - 7 * hos4NodeM ^ 2) / 3780 = 0) ∧
      (3 / 640 - hos4StagM ^ 2 / 288 + hos4StagA2 = 0 ∧
        (135 + 80640 * hos4StagA2 - 161 * hos4StagM ^ 2) / 483840 = 0) ∧
      (1 / 30 + a2SwapNode - mSwapNode ^ 2 / 72 = 0 ∧
        (15 + 630 * a2SwapNode - 7 * mSwapNode ^ 2) / 3780 = -(11 / 17136) ∧
        (15 + 630 * a2SwapNode - 7 * mSwapNode ^ 2) / 3780 ≠ 0) ∧
      (3 / 640 - mSwapStag ^ 2 / 288 + a2SwapStag = 0 ∧
        (135 + 80640 * a2SwapStag - 161 * mSwapStag ^ 2) / 483840 = 11 / 32256 ∧
        (135 + 80640 * a2SwapStag - 161 * mSwapStag ^ 2) / 483840 ≠ 0) := by
  dsimp only
  rw [hos4NodeA2_eq, hos4StagA2_eq, hos4NodeM_sq, hos4StagM_sq]
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num⟩⟩

end Erratum3

/-! ### 4. Erratum #4: Stability Blowup, Missing `\eqref{eq-dis2}` at `n = 0`, and `L_u := max(u)`
-/

section Erratum4

private noncomputable def blowupE1 : ZMod 3 → ℝ := fun r ↦ if r = 0 then 1 else -(1 / 2)

private noncomputable def blowupE2 : ZMod 3 → ℝ :=
  fun r ↦ if r = 0 then 0 else if r = 1 then 1 else -1

private noncomputable def blowupAB : ℕ → ℝ × ℝ
  | 0 => (1, 0)
  | n + 1 => let p := blowupAB n; (p.1 - 12 / 23 * p.2, p.2 + 9 / 23 * p.1)

private noncomputable def blowupMode (k : ℕ) (n : ℕ) (i : ZMod (3 * k)) : ℝ :=
  let p := blowupAB n
  let r := ZMod.castHom (dvd_mul_right 3 k) (ZMod 3) i
  p.1 * blowupE1 r + p.2 * blowupE2 r

private lemma blowupE_zero_sum (r : ZMod 3) :
    (blowupE1 (r - 1) + blowupE1 r + blowupE1 (r + 1) = 0) ∧
      (blowupE2 (r - 1) + blowupE2 r + blowupE2 (r + 1) = 0) := by
  rcases (by decide : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2) r with rfl | rfl | rfl <;>
    simp only [blowupE1, blowupE2, show (0 : ZMod 3) - 1 = 2 by decide,
      show (0 : ZMod 3) + 1 = 1 by decide, show (1 : ZMod 3) - 1 = 0 by decide,
      show (1 : ZMod 3) + 1 = 2 by decide, show (2 : ZMod 3) - 1 = 1 by decide,
      show (2 : ZMod 3) + 1 = 0 by decide, show (1 : ZMod 3) ≠ 0 by decide,
      show (2 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 1 by decide,
      ↓reduceIte] <;> norm_num

private lemma blowupE_rot (r : ZMod 3) :
    (blowupE1 (r + 1) - blowupE1 (r - 1) = -(3 / 2) * blowupE2 r) ∧
      (blowupE2 (r + 1) - blowupE2 (r - 1) = 2 * blowupE1 r) := by
  rcases (by decide : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2) r with rfl | rfl | rfl <;>
    simp only [blowupE1, blowupE2, show (0 : ZMod 3) - 1 = 2 by decide,
      show (0 : ZMod 3) + 1 = 1 by decide, show (1 : ZMod 3) - 1 = 0 by decide,
      show (1 : ZMod 3) + 1 = 2 by decide, show (2 : ZMod 3) - 1 = 1 by decide,
      show (2 : ZMod 3) + 1 = 0 by decide, show (1 : ZMod 3) ≠ 0 by decide,
      show (2 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 1 by decide,
      ↓reduceIte] <;> norm_num

private lemma blowupAB_norm_step (n : ℕ) :
    3 / 2 * (blowupAB (n + 1)).1 ^ 2 + 2 * (blowupAB (n + 1)).2 ^ 2 =
      (637 / 529 : ℝ) * (3 / 2 * (blowupAB n).1 ^ 2 + 2 * (blowupAB n).2 ^ 2) := by
  dsimp only [blowupAB]
  ring

private lemma blowupAB_norm_pow (n : ℕ) :
    3 / 2 * (blowupAB n).1 ^ 2 + 2 * (blowupAB n).2 ^ 2 =
      (637 / 529 : ℝ) ^ n * (3 / 2 : ℝ) := by
  induction n with
  | zero => simp [blowupAB]
  | succ n ih =>
    rw [blowupAB_norm_step, ih, pow_succ']
    ring

private lemma bernoulli_growth (r : ℝ) (hr : 0 ≤ r) (k : ℕ) :
    1 + (k : ℝ) * r ≤ (1 + r) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmul : (1 + (k : ℝ) * r) * (1 + r) ≤ (1 + r) ^ k * (1 + r) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have hsq : 0 ≤ (k : ℝ) * r ^ 2 := mul_nonneg (Nat.cast_nonneg k) (sq_nonneg r)
    push_cast
    rw [pow_succ]
    linarith

private lemma zmod_mul_sum_factor {k : ℕ} [NeZero (3 * k)] (g : ZMod 3 → ℝ) :
    ∑ i : ZMod (3 * k), g (ZMod.castHom (dvd_mul_right 3 k) (ZMod 3) i) =
      (k : ℝ) * ∑ r : ZMod 3, g r := by
  let π := ZMod.castHom (dvd_mul_right 3 k) (ZMod 3)
  let e : Fin k × ZMod 3 ≃ ZMod (3 * k) :=
    { toFun := fun ⟨q, r⟩ ↦ ((3 * q.val + r.val : ℕ) : ZMod (3 * k))
      invFun := fun i ↦
        (⟨i.val / 3, Nat.div_lt_of_lt_mul (by
          have hlt := ZMod.val_lt i; omega)⟩, (i.val : ZMod 3))
      left_inv := fun ⟨q, r⟩ ↦ by
        have hlt : 3 * q.val + r.val < 3 * k := by
          have hr : r.val < 3 := ZMod.val_lt r
          omega
        ext
        · dsimp only
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_add_div (by norm_num),
            Nat.div_eq_of_lt (ZMod.val_lt r), add_zero]
        · dsimp only
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
          simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
          have h3 : (3 : ZMod 3) = 0 := by decide
          rw [h3, zero_mul, zero_add, ZMod.natCast_zmod_val]
      right_inv := fun i ↦ by
        dsimp only
        rw [ZMod.val_natCast]
        have hmod : i.val % 3 + 3 * (i.val / 3) = i.val := Nat.mod_add_div i.val 3
        have hsum : 3 * (i.val / 3) + i.val % 3 = i.val := by omega
        calc ((3 * (i.val / 3) + i.val % 3 : ℕ) : ZMod (3 * k))
            = ((i.val : ℕ) : ZMod (3 * k)) := by rw [hsum]
          _ = i := ZMod.natCast_zmod_val i }
  have hpi : ∀ p : Fin k × ZMod 3, π (e p) = p.2 := fun ⟨q, r⟩ ↦ by
    change π (((3 * q.val + r.val : ℕ) : ZMod (3 * k))) = r
    rw [map_natCast, Nat.cast_add, Nat.cast_mul, show ((3 : ℕ) : ZMod 3) = 0 from
      ZMod.natCast_self 3, zero_mul, zero_add, ZMod.natCast_zmod_val]
  rw [← Fintype.sum_equiv e (fun p ↦ g (π (e p))) (fun i ↦ g (π i)) (fun _ ↦ rfl)]
  simp_rw [hpi]
  rw [Fintype.sum_prod_type]
  dsimp only
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma blowup_gridNormSq {k : ℕ} [NeZero (3 * k)] (hk : 1 ≤ k) (n : ℕ) :
    gridNormSq (1 / ((3 * k : ℕ) : ℝ)) (blowupMode k n) =
      (1 / 3 : ℝ) * (3 / 2 * (blowupAB n).1 ^ 2 + 2 * (blowupAB n).2 ^ 2) := by
  rw [gridNormSq_eq_sum_sq]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum := zmod_mul_sum_factor (k := k) (fun r ↦ ((blowupAB n).1 * blowupE1 r +
    (blowupAB n).2 * blowupE2 r) ^ 2)
  have heq : (∑ i : ZMod (3 * k), (blowupMode k n i) ^ 2) =
      (k : ℝ) * ∑ r : ZMod 3,
        ((blowupAB n).1 * blowupE1 r + (blowupAB n).2 * blowupE2 r) ^ 2 :=
    hsum
  have h3u : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  have h3 : (∑ r : ZMod 3, ((blowupAB n).1 * blowupE1 r + (blowupAB n).2 * blowupE2 r) ^ 2) =
      3 / 2 * (blowupAB n).1 ^ 2 + 2 * (blowupAB n).2 ^ 2 := by
    rw [h3u]
    have h01 : (0 : ZMod 3) ∉ ({1, 2} : Finset (ZMod 3)) := by decide
    have h12 : (1 : ZMod 3) ∉ ({2} : Finset (ZMod 3)) := by decide
    rw [Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_singleton]
    simp only [blowupE1, blowupE2, show (1 : ZMod 3) ≠ 0 by decide,
      show (2 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 1 by decide, ↓reduceIte]
    ring
  rw [heq, h3]
  push_cast
  field_simp

private lemma cast_zmod3_shifts {k : ℕ} (i : ZMod (3 * k)) :
    let π := ZMod.castHom (dvd_mul_right 3 k) (ZMod 3)
    π (i + 1) = π i + 1 ∧ π (i - 1) = π i - 1 ∧
      π (i + 2) = π i - 1 ∧ π (i - 2) = π i + 1 := by
  intro π
  have hp1 : π (i + 1) = π i + 1 := by rw [map_add, map_one]
  have hm1 : π (i - 1) = π i - 1 := by rw [map_sub, map_one]
  have h2_eq : (2 : ZMod (3 * k)) = 1 + 1 := by ring
  have h3_zero : (3 : ZMod 3) = 0 := by decide
  have hp2 : π (i + 2) = π i - 1 := by
    rw [h2_eq, map_add, map_add, map_one]
    linear_combination h3_zero
  have hm2 : π (i - 2) = π i + 1 := by
    rw [h2_eq, map_sub, map_add, map_one]
    linear_combination -h3_zero
  exact ⟨hp1, hm1, hp2, hm2⟩

private lemma nodeDiffOp_blowupMode {k : ℕ} (n : ℕ) (i : ZMod (3 * k)) :
    let m : ℝ := 3 / Real.sqrt 2
    let h : ℝ := 1 / ((3 * k : ℕ) : ℝ)
    let r := ZMod.castHom (dvd_mul_right 3 k) (ZMod 3) i
    nodeDiffOp (3 * k) m h (blowupMode k n) i =
      (3 / 16 * (-(3 / 2) * (blowupAB n).1 * blowupE2 r + 2 * (blowupAB n).2 * blowupE1 r)) /
        h := by
  dsimp only
  have hm_sq : (3 / Real.sqrt 2) ^ 2 = 9 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hsh := cast_zmod3_shifts i
  rw [nodeDiffOp_apply]
  congr 1
  simp only [coeffD1_apply, coeffD2_apply, hm_sq]
  dsimp only [blowupMode]
  rw [hsh.1, hsh.2.1, hsh.2.2.1, hsh.2.2.2]
  have hr1 := (blowupE_rot (ZMod.castHom (dvd_mul_right 3 k) (ZMod 3) i)).1
  have hr2 := (blowupE_rot (ZMod.castHom (dvd_mul_right 3 k) (ZMod 3) i)).2
  have hr1' : blowupE1 (ZMod.castHom (dvd_mul_right 3 k) (ZMod 3) i + 1) =
      blowupE1 (ZMod.castHom (dvd_mul_right 3 k) (ZMod 3) i - 1) -
        3 / 2 * blowupE2 (ZMod.castHom (dvd_mul_right 3 k) (ZMod 3) i) := by linarith
  have hr2' : blowupE2 (ZMod.castHom (dvd_mul_right 3 k) (ZMod 3) i + 1) =
      blowupE2 (ZMod.castHom (dvd_mul_right 3 k) (ZMod 3) i - 1) +
        2 * blowupE1 (ZMod.castHom (dvd_mul_right 3 k) (ZMod 3) i) := by linarith
  rw [hr1', hr2']
  ring

private lemma avgOp_timeDiff_blowupMode {k : ℕ} [NeZero (3 * k)] (n : ℕ) (i : ZMod (3 * k)) :
    let m : ℝ := 3 / Real.sqrt 2
    let a2 : ℝ := 3 / 32
    let h : ℝ := 1 / ((3 * k : ℕ) : ℝ)
    let r := ZMod.castHom (dvd_mul_right 3 k) (ZMod 3) i
    avgOp (3 * k) m a2 (timeDiff h (blowupMode k) n) i =
      (23 / 32 * (-(12 / 23) * (blowupAB n).2 * blowupE1 r +
        9 / 23 * (blowupAB n).1 * blowupE2 r)) / h := by
  dsimp only
  have hm_sq : (3 / Real.sqrt 2) ^ 2 = 9 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hsh := cast_zmod3_shifts i
  rw [avgOp_apply]
  simp only [timeDiff_apply, coeffA0_apply, coeffA1_apply, coeffA2_apply, hm_sq]
  have ha1 : (-48 * (3 / 32 : ℝ) + 9 / 2) / 12 = 0 := by norm_num
  have ha0 : (6 + 36 * (3 / 32 : ℝ) - 9 / 2) / 6 = 13 / 16 := by norm_num
  rw [ha1, ha0]
  have hh_ne : (1 / ((3 * k : ℕ) : ℝ)) ≠ 0 := by
    have hk_ne : (3 * k : ℕ) ≠ 0 := NeZero.ne (3 * k)
    positivity
  field_simp [hh_ne]
  dsimp only [blowupMode, blowupAB]
  rw [hsh.2.2.1, hsh.2.2.2]
  have hs1 := (blowupE_zero_sum (ZMod.castHom (dvd_mul_right 3 k) (ZMod 3) i)).1
  have hs2 := (blowupE_zero_sum (ZMod.castHom (dvd_mul_right 3 k) (ZMod 3) i)).2
  have hs1' : blowupE1 (ZMod.castHom (dvd_mul_right 3 k) (ZMod 3) i + 1) =
      -blowupE1 (ZMod.castHom (dvd_mul_right 3 k) (ZMod 3) i) -
        blowupE1 (ZMod.castHom (dvd_mul_right 3 k) (ZMod 3) i - 1) := by linarith
  have hs2' : blowupE2 (ZMod.castHom (dvd_mul_right 3 k) (ZMod 3) i + 1) =
      -blowupE2 (ZMod.castHom (dvd_mul_right 3 k) (ZMod 3) i) -
        blowupE2 (ZMod.castHom (dvd_mul_right 3 k) (ZMod 3) i - 1) := by linarith
  rw [hs1', hs2']
  ring

/-- Counterexample to Theorem 4.2 (`\label{thm-3.2}`, `Manuscript.tex:951-1049`) showing that
without an additional parameter condition such as $m^2 < 7/2$, even the standing condition
$R_a > 0$ together with `IsModelH3` and `IsModelH4` ($u \equiv D \equiv 1$,
$\phi \equiv f \equiv 0$) does not prevent exponential blowup: at $m = m^* = 3 / \sqrt{2}$,
$a_2 = a_2^* = 3/32$ (where $R_a = 5/8 > 0$), for every $\tau_0 > 0$ and $K > 0$ there is a grid
$J = 3k$ with $h = \Delta t = 1/(3k) \le \tau_0$ and an explicit period-3 solution $(C, Z)$ with
$Z \equiv 0$ such that $\lVert C^k \rVert^2 = (637/529)^k \lVert C^0 \rVert^2 >
K \lVert C^0 \rVert^2$. -/
theorem erratum4_stability_blowup_without_m_bound :
    let m : ℝ := 3 / Real.sqrt 2
    let a2 : ℝ := 3 / 32
    let u : ℝ → ℝ := fun _ ↦ 1
    let D : ℝ → ℝ := fun _ ↦ 1
    let φ : ℝ → ℝ := fun _ ↦ 0
    ∃ hm : 0 < coercivityRadius m a2,
      coercivityRadius m a2 = 5 / 8 ∧
        IsModelH3 1 1 1 u D ∧
        IsModelH4 φ ∧
        ∀ {τ₀ K : ℝ}, 0 < τ₀ → 0 < K →
          ∃ (k : ℕ) (_hNe : NeZero (3 * k)),
            let J : ℕ := 3 * k
            let h : ℝ := 1 / (J : ℝ)
            let dt : ℝ := h
            1 ≤ k ∧ h ≤ τ₀ ∧
              ∃ C Z : ℕ → ZMod J → ℝ,
                (∀ n i, Z n i = 0) ∧
                IsPeriodicSchemeSolution m a2 m h dt (avgInvOp J m a2 hm) φ
                  (fun i ↦ u (gridNode 1 J i.val)) (fun i ↦ D (gridCenter 1 J i.val))
                  (fun _ _ ↦ 0) C Z k ∧
                0 < gridNormSq h (C 0) ∧
                gridNormSq h (C k) + gridNormSq h (Z k) =
                  (637 / 529 : ℝ) ^ k * gridNormSq h (C 0) ∧
                K * (gridNormSq h (fun i ↦ psiFn φ (C 0 i)) + gridNormSq h (Z 0) +
                  ∑ _n ∈ Finset.range k, dt * gridNormSq h (fun _ : ZMod J ↦ (0 : ℝ))) <
                  gridNormSq h (C k) + gridNormSq h (Z k) := by
  dsimp only
  have hm_sq : (3 / Real.sqrt 2) ^ 2 = 9 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hcr_eq : coercivityRadius (3 / Real.sqrt 2) (3 / 32) = 5 / 8 := by
    simp only [coercivityRadius_apply, coeffA0_apply, coeffA1_apply, coeffA2_apply, hm_sq]
    norm_num
  have hm : 0 < coercivityRadius (3 / Real.sqrt 2) (3 / 32) := by linarith
  have hh3 : IsModelH3 1 1 1 (fun _ ↦ 1) (fun _ ↦ 1) := by
    rw [isModelH3_iff]
    exact ⟨by norm_num, le_rfl, fun _ ↦ rfl, contDiff_const, fun _ ↦ rfl,
      fun _ ↦ ⟨le_rfl, le_rfl⟩⟩
  have hh4 : IsModelH4 (fun _ : ℝ ↦ (0 : ℝ)) :=
    isModelH4_of_continuous_monotone continuous_const monotone_const rfl
  refine ⟨hm, hcr_eq, hh3, hh4, ?_⟩
  intro τ₀ K hτ₀ hK
  obtain ⟨k, hk_real⟩ := exists_nat_ge (max 1 (max (1 / τ₀) (K * (529 / 108))))
  have hk1 : 1 ≤ k := by
    have h1 : (1 : ℝ) ≤ (k : ℝ) := (le_max_left _ _).trans hk_real
    exact_mod_cast h1
  have hNe : NeZero (3 * k) := ⟨by omega⟩
  refine ⟨k, hNe, hk1, ?_, ?_⟩
  · have hkτ : 1 / τ₀ ≤ (k : ℝ) :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hk_real
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have h3k : 1 / τ₀ ≤ ((3 * k : ℕ) : ℝ) := by push_cast; linarith
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < ((3 * k : ℕ) : ℝ))]
    have hmul := mul_le_mul_of_nonneg_left h3k hτ₀.le
    rw [mul_div_cancel₀ _ hτ₀.ne'] at hmul
    exact hmul
  · refine ⟨blowupMode k, fun _ _ ↦ 0, fun _ _ ↦ rfl, ?_, ?_, ?_, ?_⟩
    · rw [isPeriodicSchemeSolution_iff]
      refine ⟨fun n _ ↦ ?_, fun n _ ↦ ?_⟩
      · rw [periodicSchemeEq1_iff]
        ext i
        have hi0 : (fun i : ZMod (3 * k) ↦ (1 : ℝ) * blowupMode k n i) = blowupMode k n := by
          ext j; ring
        have hphi : timeDiff (J := 3 * k) (1 / ((3 * k : ℕ) : ℝ)) (fun _ _ ↦ (0 : ℝ)) n = 0 := by
          ext j; simp [timeDiff_apply]
        have hstag : stagDiffCellToNodeOp (3 * k) (3 / Real.sqrt 2) (1 / ((3 * k : ℕ) : ℝ))
            (fun _ ↦ 0) = 0 := by
          ext j; simp [stagDiffCellToNodeOp_apply]
        have havg_f : avgOp (3 * k) (3 / Real.sqrt 2) (3 / 32) (fun _ ↦ (0 : ℝ)) = 0 := by
          ext j; simp [avgOp_apply]
        simp only [Pi.add_apply, Pi.neg_apply, hphi, map_zero, add_zero, hstag, havg_f, hi0]
        rw [avgOp_avgInvOp, avgOp_timeDiff_blowupMode n i, nodeDiffOp_blowupMode n i]
        ring
      · rw [periodicSchemeEq2_iff]
        ext i
        simp only [Pi.add_apply, Pi.zero_apply, stagDiffNodeToCellOp_apply, avgOp_apply,
          coeffB1_apply, coeffB2_apply, hm_sq]
        have hsh := cast_zmod3_shifts i
        dsimp only [blowupMode]
        rw [hsh.2.1, hsh.2.2.1]
        ring
    · rw [blowup_gridNormSq hk1 0, blowupAB_norm_pow 0]
      norm_num
    · rw [blowup_gridNormSq hk1 k, blowup_gridNormSq hk1 0, blowupAB_norm_pow k,
        blowupAB_norm_pow 0]
      have hzero : gridNormSq (1 / ((3 * k : ℕ) : ℝ)) (fun _ : ZMod (3 * k) ↦ (0 : ℝ)) = 0 := by
        simp [gridNormSq_apply]
      rw [hzero, add_zero, pow_zero, one_mul]
      ring
    · have hnorm0 : 0 < gridNormSq (1 / ((3 * k : ℕ) : ℝ)) (blowupMode k 0) := by
        rw [blowup_gridNormSq hk1 0, blowupAB_norm_pow 0]
        norm_num
      have hpsi : (fun i : ZMod (3 * k) ↦ psiFn (fun _ ↦ 0) (blowupMode k 0 i)) =
          blowupMode k 0 := by
        ext i; simp [psiFn_apply]
      have hzero : gridNormSq (1 / ((3 * k : ℕ) : ℝ)) (fun _ : ZMod (3 * k) ↦ (0 : ℝ)) = 0 := by
        simp [gridNormSq_apply]
      rw [hpsi, hzero, add_zero]
      simp only [mul_zero, Finset.sum_const_zero, add_zero]
      rw [blowup_gridNormSq hk1 k, blowup_gridNormSq hk1 0, blowupAB_norm_pow k,
        blowupAB_norm_pow 0, pow_zero, one_mul]
      have hK_lt : K < (637 / 529 : ℝ) ^ k := by
        have hkK : K * (529 / 108) ≤ (k : ℝ) :=
          ((le_max_right _ _).trans (le_max_right _ _)).trans hk_real
        have hbg := bernoulli_growth (108 / 529 : ℝ) (by norm_num) k
        rw [show (1 + 108 / 529 : ℝ) = 637 / 529 by norm_num] at hbg
        linarith
      nlinarith

/-- Counterexample showing that omitting `\eqref{eq-dis2}` at $n = 0$ in Theorem 4.2 causes
$O(h^{-2})$ flux blowup: for HOS1 ($m = \sqrt{2}/2$, $a_2 = 0$), $J = 2$, $u = 0$, $D = 1$,
$\phi = 0$, $f = 0$, $C^0 = (1, -1)$, $Z^0 = 0$, and $\Delta t = h^2$ ($h > 0$), a solution to
`\eqref{eq-dis1}` at $n = 0$ and `\eqref{eq-dis2}` at $n = 1$ exists (violating `\eqref{eq-dis2}`
at $n = 0$), and every such solution satisfies $Z^1 \ne 0$ and
$\lVert Z^1 \rVert^2 = \frac{3600}{28561 h^2} \lVert C^0 \rVert^2$. -/
theorem erratum4_missing_eq_dis2_at_zero {h : ℝ} (hh : 0 < h) :
    ∃ hm : 0 < coercivityRadius hos1M hos1A2,
      let C0 : ZMod 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
      let invA : (ZMod 2 → ℝ) →ₗ[ℝ] (ZMod 2 → ℝ) := avgInvOp 2 hos1M hos1A2 hm
      (∃ C Z : ℕ → ZMod 2 → ℝ,
        C 0 = C0 ∧ Z 0 = 0 ∧
          PeriodicSchemeEq1 hos1M hos1A2 hos1M h (h ^ 2) invA (fun _ ↦ 0) (fun _ _ ↦ 0)
            (fun _ _ ↦ 0) C Z 0 ∧
          PeriodicSchemeEq2 hos1M hos1A2 h (fun _ ↦ 1) (C 1) (Z 1) ∧
          ¬ PeriodicSchemeEq2 hos1M hos1A2 h (fun _ ↦ 1) (C 0) (Z 0)) ∧
      (∀ C Z : ℕ → ZMod 2 → ℝ,
        C 0 = C0 →
        PeriodicSchemeEq1 hos1M hos1A2 hos1M h (h ^ 2) invA (fun _ ↦ 0) (fun _ _ ↦ 0)
          (fun _ _ ↦ 0) C Z 0 →
        PeriodicSchemeEq2 hos1M hos1A2 h (fun _ ↦ 1) (C 1) (Z 1) →
        Z 1 ≠ 0 ∧ gridNormSq h (Z 1) = (3600 / (28561 * h ^ 2)) * gridNormSq h (C 0)) := by
  have hm : 0 < coercivityRadius hos1M hos1A2 := by
    rw [hos1_coercivityRadius]; norm_num
  refine ⟨hm, ?_⟩
  dsimp only
  have ha2 : hos1A2 = 0 := hos1A2_eq
  have hmsq : hos1M ^ 2 = 1 / 2 := hos1M_sq
  have h2_rules : (0 : ZMod 2) + 1 = 1 ∧ (0 : ZMod 2) - 1 = 1 ∧ (0 : ZMod 2) + 2 = 0 ∧
      (0 : ZMod 2) - 2 = 0 ∧ (1 : ZMod 2) + 1 = 0 ∧ (1 : ZMod 2) - 1 = 0 ∧
      (1 : ZMod 2) + 2 = 1 ∧ (1 : ZMod 2) - 2 = 1 := by decide
  have h01_ne : (1 : ZMod 2) ≠ 0 := by decide
  have hz2_all : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
  constructor
  · let C : ℕ → ZMod 2 → ℝ := fun n i ↦
      if n = 0 then (if i = 0 then 1 else -1)
      else if n = 1 then (if i = 0 then 25 / 169 else -(25 / 169)) else 0
    let Z : ℕ → ZMod 2 → ℝ := fun n i ↦
      if n = 1 then (if i = 0 then 60 / (169 * h) else -(60 / (169 * h))) else 0
    refine ⟨C, Z, rfl, rfl, ?_, ?_, ?_⟩
    · rw [periodicSchemeEq1_iff]
      have hnd0 : nodeDiffOp 2 hos1M h (fun i : ZMod 2 ↦ 0 * C 0 i) = 0 := by
        ext j; simp [nodeDiffOp_apply]
      have h00 : avgOp 2 hos1M hos1A2 (fun _ : ZMod 2 ↦ (0 : ℝ)) = 0 := by
        ext j; simp [avgOp_apply]
      rw [hnd0, map_zero, map_zero, neg_zero, zero_add, h00]
      ext i
      simp only [Pi.add_apply, Pi.zero_apply, avgOp_apply, timeDiff_apply,
        stagDiffCellToNodeOp_apply, coeffA0_apply, coeffA1_apply, coeffA2_apply,
        coeffB1_apply, coeffB2_apply, ha2, hmsq]
      rcases hz2_all i with rfl | rfl
      · simp only [h2_rules, C, Z, h01_ne, ↓reduceIte]; norm_num; field_simp; ring
      · simp only [h2_rules, C, Z, h01_ne, ↓reduceIte]; norm_num; field_simp; ring
    · rw [periodicSchemeEq2_iff]
      ext i
      simp only [Pi.add_apply, Pi.zero_apply, stagDiffNodeToCellOp_apply, avgOp_apply,
        coeffB1_apply, coeffB2_apply, coeffA0_apply, coeffA1_apply, coeffA2_apply, ha2, hmsq]
      rcases hz2_all i with rfl | rfl
      · simp only [h2_rules, C, Z, h01_ne, ↓reduceIte]; norm_num; field_simp; ring
      · simp only [h2_rules, C, Z, h01_ne, ↓reduceIte]; norm_num; field_simp; ring
    · intro heq0
      rw [periodicSchemeEq2_iff] at heq0
      have h0 := congrFun heq0 0
      simp only [Pi.add_apply, Pi.zero_apply, stagDiffNodeToCellOp_apply, avgOp_apply,
        coeffB1_apply, coeffB2_apply, coeffA0_apply, coeffA1_apply, coeffA2_apply, ha2, hmsq,
        h2_rules, C, Z, h01_ne, ↓reduceIte] at h0
      norm_num at h0
      exact hh.ne' h0
  · intro C Z hC0 heq1 heq2
    rw [periodicSchemeEq1_iff] at heq1
    rw [periodicSchemeEq2_iff] at heq2
    have hnd0 : nodeDiffOp 2 hos1M h (fun i : ZMod 2 ↦ 0 * C 0 i) = 0 := by
      ext j; simp [nodeDiffOp_apply]
    have h00 : avgOp 2 hos1M hos1A2 (fun _ : ZMod 2 ↦ (0 : ℝ)) = 0 := by
      ext j; simp [avgOp_apply]
    rw [hnd0, map_zero, map_zero, neg_zero, zero_add, h00] at heq1
    have h1_0 := congrFun heq1 0
    have h1_1 := congrFun heq1 1
    have h2_0 := congrFun heq2 0
    have h2_1 := congrFun heq2 1
    have hC00 : C 0 0 = 1 := by rw [hC0]; simp
    have hC01 : C 0 1 = -1 := by rw [hC0]; simp [h01_ne]
    simp only [Pi.add_apply, Pi.zero_apply, avgOp_apply, timeDiff_apply,
      stagDiffCellToNodeOp_apply, coeffA0_apply, coeffA1_apply, coeffA2_apply,
      coeffB1_apply, coeffB2_apply, ha2, hmsq, h2_rules, hC00, hC01] at h1_0 h1_1
    simp only [Pi.add_apply, Pi.zero_apply, stagDiffNodeToCellOp_apply, avgOp_apply,
      coeffB1_apply, coeffB2_apply, coeffA0_apply, coeffA1_apply, coeffA2_apply, ha2, hmsq,
      h2_rules] at h2_0 h2_1
    have hs1_0 : 11 / 12 * (C 1 0 - 1) + 1 / 12 * (C 1 1 - -1) +
        h * (Z 1 0 - Z 1 1) = 0 := by
      have hm1 := congrArg (· * h ^ 2) h1_0
      field_simp [hh.ne'] at hm1 ⊢
      linarith
    have hs1_1 : 11 / 12 * (C 1 1 - -1) + 1 / 12 * (C 1 0 - 1) +
        h * (Z 1 1 - Z 1 0) = 0 := by
      have hm2 := congrArg (· * h ^ 2) h1_1
      field_simp [hh.ne'] at hm2 ⊢
      linarith
    have hs2_0 : C 1 1 - C 1 0 + 11 / 12 * (h * Z 1 0) + 1 / 12 * (h * Z 1 1) = 0 := by
      have hm3 := congrArg (· * h) h2_0
      field_simp [hh.ne'] at hm3 ⊢
      linarith
    have hs2_1 : C 1 0 - C 1 1 + 11 / 12 * (h * Z 1 1) + 1 / 12 * (h * Z 1 0) = 0 := by
      have hm4 := congrArg (· * h) h2_1
      field_simp [hh.ne'] at hm4 ⊢
      linarith
    have hw0 : h * Z 1 0 = 60 / 169 := by linarith
    have hw1 : h * Z 1 1 = -(60 / 169) := by linarith
    have hz0 : Z 1 0 = 60 / (169 * h) := by
      rw [eq_div_iff (by positivity : 169 * h ≠ 0)]; linarith
    have hz1 : Z 1 1 = -(60 / (169 * h)) := by
      apply eq_of_sub_eq_zero; field_simp; linarith
    refine ⟨?_, ?_⟩
    · intro hz_eq
      have hz0' := congrFun hz_eq 0
      rw [hz0] at hz0'
      exact (by positivity : (0 : ℝ) < 60 / (169 * h)).ne' hz0'
    · have h2u : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
      have h01 : (0 : ZMod 2) ∉ ({1} : Finset (ZMod 2)) := by decide
      rw [gridNormSq_eq_sum_sq, gridNormSq_eq_sum_sq, h2u]
      simp only [Finset.sum_insert h01, Finset.sum_singleton]
      rw [hC00, hC01, hz0, hz1]
      field_simp
      ring

/-- Counterexample showing that $L_u := \max(u)$ in `Manuscript.tex:985` fails when $u$ takes
negative values: for $u(x) = \cos(2\pi x) - 2$, $u(0) = -1$ and $u(x) \le -1$ everywhere, yet
on $J = 4$ with HOS2 ($m = \sqrt{2}$) and $g = (0, 0, 1, 0)$,
$\lVert \mathcal{H}(u g) \rVert^2 = \frac{9}{2 h^2} \lVert g \rVert^2 >
\frac{(-1)^2 R_d}{h^2} \lVert g \rVert^2$. -/
theorem erratum4_Lu_max_u_sign {h : ℝ} (hh : 0 < h) :
    let u : ℝ → ℝ := fun x ↦ Real.cos (2 * Real.pi * x) - 2
    let g : ZMod 4 → ℝ := fun i ↦ if i = 2 then 1 else 0
    u 0 = -1 ∧
      (∀ x : ℝ, u x ≤ -1) ∧
      advectionBoundConst hos2M = 1 ∧
      gridNormSq h (nodeDiffOp 4 hos2M h (fun i ↦ u (gridNode 1 4 i.val) * g i)) =
        (9 / (2 * h ^ 2)) * gridNormSq h g ∧
      ((-1 : ℝ) ^ 2 * advectionBoundConst hos2M / h ^ 2) * gridNormSq h g <
        gridNormSq h (nodeDiffOp 4 hos2M h (fun i ↦ u (gridNode 1 4 i.val) * g i)) := by
  dsimp only
  have hu0 : Real.cos (2 * Real.pi * 0) - 2 = -1 := by simp; norm_num
  have hule : ∀ x : ℝ, Real.cos (2 * Real.pi * x) - 2 ≤ -1 := fun x ↦ by
    linarith [Real.cos_le_one (2 * Real.pi * x)]
  have hrd : advectionBoundConst hos2M = 1 := by
    simp only [advectionBoundConst_apply, coeffD1_apply, coeffD2_apply, hos2M_sq]
    norm_num
  have h4u : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
  have hm0 : (0 : ZMod 4) ∉ ({1, 2, 3} : Finset (ZMod 4)) := by decide
  have hm1 : (1 : ZMod 4) ∉ ({2, 3} : Finset (ZMod 4)) := by decide
  have hm2 : (2 : ZMod 4) ∉ ({3} : Finset (ZMod 4)) := by decide
  have h02 : (0 : ZMod 4) ≠ 2 := by decide
  have h12 : (1 : ZMod 4) ≠ 2 := by decide
  have h32 : (3 : ZMod 4) ≠ 2 := by decide
  have hgnorm : gridNormSq h (fun i : ZMod 4 ↦ if i = 2 then (1 : ℝ) else 0) = h := by
    rw [gridNormSq_eq_sum_sq, h4u, Finset.sum_insert hm0, Finset.sum_insert hm1,
      Finset.sum_insert hm2, Finset.sum_singleton]
    simp [h02, h12, h32]
  have hu2 : Real.cos (2 * Real.pi * gridNode 1 4 (2 : ZMod 4).val) - 2 = -3 := by
    rw [gridNode_apply]
    have hv : (2 : ZMod 4).val = 2 := by decide
    rw [hv]
    push_cast
    rw [show 2 * Real.pi * (2 * (1 / 4)) = Real.pi by ring, Real.cos_pi]
    norm_num
  have hlnorm : gridNormSq h (nodeDiffOp 4 hos2M h (fun i : ZMod 4 ↦
      (Real.cos (2 * Real.pi * gridNode 1 4 i.val) - 2) * if i = 2 then 1 else 0)) =
      (9 / (2 * h ^ 2)) * h := by
    rw [gridNormSq_eq_sum_sq, h4u, Finset.sum_insert hm0, Finset.sum_insert hm1,
      Finset.sum_insert hm2, Finset.sum_singleton]
    simp only [nodeDiffOp_apply, coeffD1_apply, coeffD2_apply, hos2M_sq]
    have h4 : (0 : ZMod 4) + 2 = 2 ∧ (0 : ZMod 4) + 1 = 1 ∧ (0 : ZMod 4) - 1 = 3 ∧
        (0 : ZMod 4) - 2 = 2 ∧ (1 : ZMod 4) + 2 = 3 ∧ (1 : ZMod 4) + 1 = 2 ∧
        (1 : ZMod 4) - 1 = 0 ∧ (1 : ZMod 4) - 2 = 3 ∧ (2 : ZMod 4) + 2 = 0 ∧
        (2 : ZMod 4) + 1 = 3 ∧ (2 : ZMod 4) - 1 = 1 ∧ (2 : ZMod 4) - 2 = 0 ∧
        (3 : ZMod 4) + 2 = 1 ∧ (3 : ZMod 4) + 1 = 0 ∧ (3 : ZMod 4) - 1 = 2 ∧
        (3 : ZMod 4) - 2 = 1 := by decide
    simp only [h4, h02, h12, h32, ↓reduceIte, mul_zero, mul_one, hu2]
    field_simp
    ring
  refine ⟨hu0, hule, hrd, ?_, ?_⟩
  · rw [hlnorm, hgnorm]
  · rw [hlnorm, hgnorm, hrd]
    have hdiv : (1 : ℝ) / h ^ 2 * h < 9 / (2 * h ^ 2) * h := by
      have hpos : 0 < h / h ^ 2 := div_pos hh (sq_pos_of_pos hh)
      nlinarith [show (1 : ℝ) / h ^ 2 * h = h / h ^ 2 by ring,
        show (9 : ℝ) / (2 * h ^ 2) * h = (9 / 2) * (h / h ^ 2) by ring]
    simpa [one_pow, one_mul] using hdiv

end Erratum4

/-! ### 5. Erratum #5: Dirichlet `HOS2-D` Left-Boundary Index (`Manuscript.tex:795`) -/

section Erratum5

/-- Counterexample to the left-boundary index of $\hat{\delta} w_{i+\lambda}$ in `HOS2-D`
(`Manuscript.tex:795`): for $w(x) = x^2 / 2$ and $h = 1/6$ (e.g. $J = 6$ on $[0, 1]$), the
literal formula at $\lambda = 0$ evaluates at $x_1 = h$ to $w'(x_1) = 1/6 \ne 0 = w'(x_0)$
(error $h = 1/6$, i.e. $O(h)$ rather than $O(h^4)$ when indexed at $i = 0$), and its difference
with the left-boundary cell average $\hat{\mathcal{A}}(w')_0 = w'(h/2) = 1/12$ is $1/12 = h/2$.
By contrast, the repaired `hos2dStagDiffCellToNodeHat` evaluates this stencil at $i = 1$, matching
`hos2dNodeAvg` of $w'$ at $i = 1$. -/
theorem erratum5_hos2d_left_boundary_index :
    let w : ℝ → ℝ := fun x ↦ x ^ 2 / 2
    let h : ℝ := 1 / 6
    let literalL795 : ℝ := (-10 * w (1 / 2 * h) + 15 * w (3 / 2 * h) -
      9 * w (5 / 2 * h) + 5 * w (7 / 2 * h) - w (9 / 2 * h)) / (8 * h)
    deriv w 0 = 0 ∧
      literalL795 = 1 / 6 ∧
      literalL795 ≠ deriv w 0 ∧
      hos2dAvgHat (J := 6) (by omega) (fun j ↦ deriv w (dirichletCenter 0 h j)) ⟨0, by omega⟩ =
        1 / 12 ∧
      literalL795 -
        hos2dAvgHat (J := 6) (by omega) (fun j ↦ deriv w (dirichletCenter 0 h j)) ⟨0, by omega⟩ =
        1 / 12 ∧
      hos2dStagDiffCellToNodeHat (J := 6) (by omega) h
          (fun j ↦ w (dirichletCenter 0 h j)) ⟨1, by omega⟩ =
        hos2dNodeAvg (J := 6) (fun j ↦ deriv w (dirichletNode 0 h j)) ⟨1, by omega⟩ := by
  dsimp only
  have hdw : ∀ x : ℝ, deriv (fun t : ℝ ↦ t ^ 2 / 2) x = x := fun x ↦
    (((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)).deriv
  simp_rw [hdw]
  refine ⟨trivial, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · simp only [hos2dAvgHat_apply, dirichletCenter_apply]
    norm_num
  · simp only [hos2dAvgHat_apply, dirichletCenter_apply]
    norm_num
  · simp only [hos2dStagDiffCellToNodeHat_apply, hos2dNodeAvg_apply, dirichletCenter_apply,
      dirichletNode_apply]
    norm_num

end Erratum5

end Papers.arxiv_2507_06551
