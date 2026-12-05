module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Alcalde, Giovanni Fantuzzi, Enrique
   Zuazua, "Exact Sequence Interpolation with Transformers", arXiv:2502.02270 (v4),
   https://arxiv.org/abs/2502.02270v4, DOI: https://doi.org/10.1007/s44439-026-00005-y. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_02270.Architecture
public import Papers.arxiv_2502_02270.Asymptotics

/-!
# Softmax Ball Collapse via Iterative ReLU Feed-Forward Blocks

This module formalizes, under standard Lean axioms, the multi-step ReLU feed-forward collapse
construction from Section 6.3 of Albert Alcalde, Giovanni Fantuzzi, and Enrique Zuazua,
*Exact Sequence Interpolation with Transformers* (`arXiv:2502.02270v4`). Starting from a
configuration where all primary tokens of sequence $j$ lie in a $\delta$-ball around
$(-\lambda_j) w \in \mathbb{R}_{>0}^d$ and all secondary leaders lie in $\delta$-balls in
$\mathbb{R}_{<0}^d$ with pairwise separated projections onto $w$, $N$ non-residual ($\eta = 0$)
feed-forward blocks paired with identity self-attention sequentially collapse the $N$ primary
balls to singletons while keeping all secondary leaders distinct and translating all resulting
representatives outside a prescribed norm ball.

## Main declarations

* `softmaxCollapseStepFF`, `evalToken_softmaxCollapseStepFF`,
  `evalToken_softmaxCollapseStepFF_eq_add_shift`: single-step non-residual ($\eta = 0$) width-3
  ReLU feed-forward layer collapsing $-\langle w, x \rangle \ge z_B$ to `sShift`, mapping
  $(z_A, z_B)$ affinely with flipped order along $w$, and translating $-\langle w, x \rangle \le
  z_A$ injectively along $w$.
* `evalToken_softmaxCollapseStepFF_of_ge`,
  `neg_inner_evalToken_softmaxCollapseStepFF_of_ge`,
  `evalToken_softmaxCollapseStepFF_of_mem_Ioo`,
  `evalToken_softmaxCollapseStepFF_mem_posOrthant_of_mem_Ioo`,
  `neg_inner_evalToken_softmaxCollapseStepFF_of_mem_Ioo`,
  `evalToken_softmaxCollapseStepFF_of_le`,
  `evalToken_softmaxCollapseStepFF_mem_negOrthant_of_le`,
  `neg_inner_evalToken_softmaxCollapseStepFF_of_le`: piecewise regional evaluations and orthant
  invariance on $[z_B, \infty)$, $(z_A, z_B)$, and $(-\infty, z_A]$.
* `exists_softmax_ball_collapse_transformer`: $N$-block width-4 low-rank/scalar transformer with
  temperature-independent identity self-attention collapsing the $N$ primary $\delta$-balls and
  separating all $m_j$ cluster representatives per sequence outside `Metric.closedBall 0 M_out`.
* `printedSoftmaxCollapseFF`, `evalToken_printedSoftmaxCollapseFF`,
  `not_exists_params_printedSoftmaxCollapseFF`: literal transcription of the displayed width-3
  matrix in Section 6.3 and proof that no choice of $s \in \mathbb{R}$ and $c, d_0 > 0$ can
  simultaneously collapse a positive-orthant ball $B_\delta(x_1)$ to $0$ and keep a
  negative-orthant leader $q_2$ in $\mathbb{R}_{<0}^d$.

## Source correspondence

* Section 6.3 (`sn-article.tex`, lines 1106–1161), Figure 8 (`\label{fig:FFcollapseStep}`,
  `figs/figure8.pdf`), and `\label{eq:deltaSepProjections}`: `softmaxCollapseStepFF`,
  `evalToken_softmaxCollapseStepFF`, regional evaluation lemmas, and
  `exists_softmax_ball_collapse_transformer` (completing the collapse substep for Theorem 1.8).
* Section 6.3 (`sn-article.tex`, lines 1117–1142): `printedSoftmaxCollapseFF`,
  `evalToken_printedSoftmaxCollapseFF`, and `not_exists_params_printedSoftmaxCollapseFF`.

## Formalization notes

In Section 6.3 of `arXiv:2502.02270v4` (`sn-article.tex`, lines 1117–1142), the displayed
width-3 matrix uses input rows $-w^\top$ with biases $(s + c, s, s - d_0)$ (written with $d$ for
$d_0$ in the display) and output columns $(-w, (c / d_0 + 1) w, -(c / (2 d_0)) w)$. Because
$-w^\top x + b_k$ activates for large rather than small values of $-\langle w, x \rangle$, the
resulting scalar multiplier of $w$ vanishes on $(-\infty, -s - c]$ and equals
$\frac{c}{2 d_0}(-\langle w, x \rangle + s - d_0) > 0$ on $(-s + d_0, \infty)$; consequently,
collapsing any open ball $B_\delta(x_1)$ around $x_1 \in \mathbb{R}_{>0}^d$ to $0$ forces
$-\langle w, x_1 \rangle \le -s - c$, which also maps every negative-orthant secondary leader
$q_2 \in \mathbb{R}_{<0}^d$ to $0 \notin \mathbb{R}_{<0}^d$
(`not_exists_params_printedSoftmaxCollapseFF`). Using input rows $+w^\top$ with positive
breakpoints $z_A < z_B$ (`softmaxCollapseStepFF`) realizes the exact piecewise linear profile
depicted in the right panel of Figure 8, and the main softmax
interpolation theorem (Theorem 1.8)
holds verbatim.
-/

@[expose] public section

open scoped RealInnerProductSpace Matrix BigOperators

namespace Papers.arxiv_2502_02270

/-! ### Coordinate, Orthant, and Inner-Product Helpers -/

private lemma abs_ofLp_le_norm {d : ℕ} (x : Token d) (c : Fin d) : |x.ofLp c| ≤ ‖x‖ := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  have hterm : (x.ofLp c) ^ 2 = ‖x.ofLp c‖ ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
  rw [hterm]
  exact Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖x.ofLp i‖) (Finset.mem_univ c)

private lemma inner_token_eq_sum {d : ℕ} (x y : Token d) :
    ⟪x, y⟫ = ∑ c : Fin d, x.ofLp c * y.ofLp c := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, mul_comm]

private lemma inner_self_eq_one_of_norm_eq_one {d : ℕ} {w : Token d} (hw : ‖w‖ = 1) :
    ⟪w, w⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, hw, one_pow]

private lemma abs_inner_le_of_norm_eq_one {d : ℕ} {w u : Token d} (hw : ‖w‖ = 1) :
    |⟪w, u⟫| ≤ ‖u‖ := by
  calc |⟪w, u⟫| ≤ ‖w‖ * ‖u‖ := abs_real_inner_le_norm w u
    _ = ‖u‖ := by rw [hw, one_mul]

private lemma neg_inner_pos_of_posOrthant {d : ℕ} [NeZero d] {w x : Token d}
    (hw : w ∈ negOrthant d) (hx : x ∈ posOrthant d) : 0 < -⟪w, x⟫ := by
  rw [neg_pos, inner_token_eq_sum]
  exact Finset.sum_neg (fun c _ ↦ mul_neg_of_neg_of_pos (hw c) (hx c)) Finset.univ_nonempty

private lemma neg_inner_neg_of_negOrthant {d : ℕ} [NeZero d] {w x : Token d}
    (hw : w ∈ negOrthant d) (hx : x ∈ negOrthant d) : -⟪w, x⟫ < 0 := by
  rw [neg_neg_iff_pos, inner_token_eq_sum]
  exact Finset.sum_pos (fun c _ ↦ mul_pos_of_neg_of_neg (hw c) (hx c)) Finset.univ_nonempty

private lemma smul_mem_posOrthant_of_neg {d : ℕ} {w : Token d} (hw : w ∈ negOrthant d)
    {α : ℝ} (hα : α < 0) : α • w ∈ posOrthant d := fun c ↦ by
  rw [PiLp.smul_apply, smul_eq_mul]; exact mul_pos_of_neg_of_neg hα (hw c)

private lemma smul_mem_negOrthant_of_pos {d : ℕ} {w : Token d} (hw : w ∈ negOrthant d)
    {α : ℝ} (hα : 0 < α) : α • w ∈ negOrthant d := fun c ↦ by
  rw [PiLp.smul_apply, smul_eq_mul]; exact mul_neg_of_pos_of_neg hα (hw c)

private lemma ff_evalToken_eq {d d' : ℕ} (p : FFLayer d d') (x : Token d) :
    p.evalToken x = p.η • x + matVec p.W (reluVec (matVec p.U x + p.b)) := rfl

private lemma ff_evalSeq_eq {d d' n : ℕ} (p : FFLayer d d') (X : TokenSeq d n) :
    p.evalSeq X = fun i ↦ p.evalToken (X i) := rfl

private lemma block_evalHardmax_eq {d d' n : ℕ} (B : TransformerBlock d d') (X : TokenSeq d n) :
    B.evalHardmax X = B.sa.evalHardmax (B.ff.evalSeq X) := rfl

private lemma block_evalSoftmax_eq {d d' n : ℕ} (τ : ℝ) (B : TransformerBlock d d')
    (X : TokenSeq d n) : B.evalSoftmax τ X = B.sa.evalSoftmax τ (B.ff.evalSeq X) := rfl

/-! ### Section 6.3 & Figure 8: Single-Step Width-3 ReLU Interval-Collapse Layer -/

/-- Non-residual (`η = 0`) width-3 ReLU feed-forward layer collapsing the half-space
`-⟪w, x⟫ ≥ zB` to `sShift`, mapping the interval `(zA, zB)` affinely with flipped order along
`w`, and translating `-⟪w, x⟫ ≤ zA` injectively along `w`. -/
noncomputable def softmaxCollapseStepFF {d : ℕ} (w : Token d) (zA zB c : ℝ)
    (sShift : Token d) : FFLayer d 3 where
  η := 0
  W := Matrix.of fun r (k : Fin 3) ↦
    if k = 0 then ((c / (zB - zA) + 1) * w.ofLp r)
    else if k = 1 then (-(c / (zB - zA)) * w.ofLp r)
    else sShift.ofLp r
  U := Matrix.of fun (k : Fin 3) cIdx ↦
    if k = 2 then 0 else w.ofLp cIdx
  b := WithLp.toLp 2 fun (k : Fin 3) ↦
    if k = 0 then zA else if k = 1 then zB else 1

/-- Closed-form token evaluation of `softmaxCollapseStepFF` in terms of `-⟪w, x⟫`. -/
theorem evalToken_softmaxCollapseStepFF {d : ℕ} (w : Token d) (zA zB c : ℝ)
    (sShift x : Token d) :
    (softmaxCollapseStepFF w zA zB c sShift).evalToken x =
      ((c / (zB - zA) + 1) * max 0 (zA - (-⟪w, x⟫)) -
        (c / (zB - zA)) * max 0 (zB - (-⟪w, x⟫))) • w + sShift := by
  have hwx : ∑ cIdx : Fin d, w.ofLp cIdx * x.ofLp cIdx = ⟪w, x⟫ :=
    (inner_token_eq_sum w x).symm
  rw [ff_evalToken_eq]
  ext r
  simp only [softmaxCollapseStepFF, zero_smul, zero_add, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, ofLp_matVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue,
    Matrix.of_apply, ofLp_reluVec]
  have h0 : (0 : Fin 3) ≠ 2 := by decide
  have h1 : (1 : Fin 3) ≠ 2 := by decide
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp only [↓reduceIte, h0, h1, h10, h20, h21, zero_mul, Finset.sum_const_zero, zero_add, hwx,
    show (0 : ℝ) ≤ 1 by norm_num, max_eq_right, mul_one, sub_neg_eq_add]
  rw [add_comm ⟪w, x⟫ zA, add_comm ⟪w, x⟫ zB]; ring

/-- Decomposing `softmaxCollapseStepFF` into its unshifted (`sShift = 0`) action plus `sShift`. -/
theorem evalToken_softmaxCollapseStepFF_eq_add_shift {d : ℕ} (w : Token d) (zA zB c : ℝ)
    (sShift x : Token d) :
    (softmaxCollapseStepFF w zA zB c sShift).evalToken x =
      (softmaxCollapseStepFF w zA zB c 0).evalToken x + sShift := by
  rw [evalToken_softmaxCollapseStepFF, evalToken_softmaxCollapseStepFF, add_zero]

/-- On the upper half-space `-⟪w, x⟫ ≥ zB` (with `zA ≤ zB`), `softmaxCollapseStepFF w zA zB c 0`
collapses `x` to `0`. -/
theorem evalToken_softmaxCollapseStepFF_of_ge {d : ℕ} {w : Token d} {zA zB c : ℝ} {x : Token d}
    (hzAB : zA ≤ zB) (hx : zB ≤ -⟪w, x⟫) :
    (softmaxCollapseStepFF w zA zB c 0).evalToken x = 0 := by
  rw [evalToken_softmaxCollapseStepFF, add_zero,
    max_eq_left (by linarith : zA - (-⟪w, x⟫) ≤ 0),
    max_eq_left (by linarith : zB - (-⟪w, x⟫) ≤ 0)]; simp

/-- On `-⟪w, x⟫ ≥ zB` (with `zA ≤ zB`), the collapsed output has zero projection `-⟪w, ·⟫ = 0`. -/
theorem neg_inner_evalToken_softmaxCollapseStepFF_of_ge {d : ℕ} {w : Token d} {zA zB c : ℝ}
    {x : Token d} (hzAB : zA ≤ zB) (hx : zB ≤ -⟪w, x⟫) :
    -⟪w, (softmaxCollapseStepFF w zA zB c 0).evalToken x⟫ = 0 := by
  rw [evalToken_softmaxCollapseStepFF_of_ge hzAB hx, inner_zero_right, neg_zero]

/-- On the open strip `zA < -⟪w, x⟫ < zB`, `softmaxCollapseStepFF w zA zB c 0` maps `x` affinely
along `w` with negative scalar coefficient `-(c / (zB - zA) * (zB - (-⟪w, x⟫)))`. -/
theorem evalToken_softmaxCollapseStepFF_of_mem_Ioo {d : ℕ} {w : Token d} {zA zB c : ℝ}
    {x : Token d} (hxA : zA < -⟪w, x⟫) (hxB : -⟪w, x⟫ < zB) :
    (softmaxCollapseStepFF w zA zB c 0).evalToken x =
      (-(c / (zB - zA) * (zB - (-⟪w, x⟫)))) • w := by
  rw [evalToken_softmaxCollapseStepFF, add_zero,
    max_eq_left (by linarith : zA - (-⟪w, x⟫) ≤ 0),
    max_eq_right (by linarith : 0 ≤ zB - (-⟪w, x⟫))]
  congr 1; ring

/-- When `w ∈ negOrthant d`, `0 < c`, and `zA < -⟪w, x⟫ < zB`, the image under
`softmaxCollapseStepFF w zA zB c 0` lies in `posOrthant d`. -/
theorem evalToken_softmaxCollapseStepFF_mem_posOrthant_of_mem_Ioo {d : ℕ} {w : Token d}
    {zA zB c : ℝ} {x : Token d} (hw : w ∈ negOrthant d) (hc : 0 < c)
    (hxA : zA < -⟪w, x⟫) (hxB : -⟪w, x⟫ < zB) :
    (softmaxCollapseStepFF w zA zB c 0).evalToken x ∈ posOrthant d := by
  rw [evalToken_softmaxCollapseStepFF_of_mem_Ioo hxA hxB]
  exact smul_mem_posOrthant_of_neg hw
    (neg_neg_iff_pos.mpr (mul_pos (div_pos hc (by linarith)) (by linarith)))

/-- For unit `w` and `0 < c`, `softmaxCollapseStepFF w zA zB c 0` maps `zA < -⟪w, x⟫ < zB` to a
strictly positive `-⟪w, ·⟫` value that decreases affinely with `-⟪w, x⟫` (flipping order). -/
theorem neg_inner_evalToken_softmaxCollapseStepFF_of_mem_Ioo {d : ℕ} {w : Token d}
    {zA zB c : ℝ} {x : Token d} (hw_norm : ‖w‖ = 1) (hc : 0 < c)
    (hxA : zA < -⟪w, x⟫) (hxB : -⟪w, x⟫ < zB) :
    -⟪w, (softmaxCollapseStepFF w zA zB c 0).evalToken x⟫ =
      (c / (zB - zA)) * (zB - (-⟪w, x⟫)) ∧
    0 < -⟪w, (softmaxCollapseStepFF w zA zB c 0).evalToken x⟫ := by
  have heq : -⟪w, (softmaxCollapseStepFF w zA zB c 0).evalToken x⟫ =
      (c / (zB - zA)) * (zB - (-⟪w, x⟫)) := by
    rw [evalToken_softmaxCollapseStepFF_of_mem_Ioo hxA hxB, real_inner_smul_right,
      inner_self_eq_one_of_norm_eq_one hw_norm, mul_one, neg_neg]
  exact ⟨heq, heq ▸ mul_pos (div_pos hc (by linarith)) (by linarith)⟩

/-- On the lower half-space `-⟪w, x⟫ ≤ zA` (with `zA < zB`), `softmaxCollapseStepFF w zA zB c 0`
evaluates to `((zA - c) - (-⟪w, x⟫)) • w`. -/
theorem evalToken_softmaxCollapseStepFF_of_le {d : ℕ} {w : Token d} {zA zB c : ℝ}
    {x : Token d} (hzAB : zA < zB) (hx : -⟪w, x⟫ ≤ zA) :
    (softmaxCollapseStepFF w zA zB c 0).evalToken x = ((zA - c) - (-⟪w, x⟫)) • w := by
  rw [evalToken_softmaxCollapseStepFF, add_zero,
    max_eq_right (by linarith : 0 ≤ zA - (-⟪w, x⟫)),
    max_eq_right (by linarith : 0 ≤ zB - (-⟪w, x⟫))]
  congr 1; field_simp [sub_ne_zero.mpr hzAB.ne']; ring

/-- When `w ∈ negOrthant d`, `0 < c < zA < zB`, and `-⟪w, x⟫ ≤ 0`,
`softmaxCollapseStepFF w zA zB c 0` maps `x` into `negOrthant d`. -/
theorem evalToken_softmaxCollapseStepFF_mem_negOrthant_of_le {d : ℕ} {w : Token d}
    {zA zB c : ℝ} {x : Token d} (hw : w ∈ negOrthant d) (hc : 0 < c) (hcA : c < zA)
    (hzAB : zA < zB) (hx : -⟪w, x⟫ ≤ 0) :
    (softmaxCollapseStepFF w zA zB c 0).evalToken x ∈ negOrthant d := by
  rw [evalToken_softmaxCollapseStepFF_of_le hzAB (by linarith)]
  exact smul_mem_negOrthant_of_pos hw (by linarith)

/-- For unit `w`, `0 < c < zA < zB`, and `-⟪w, x⟫ ≤ 0`, `softmaxCollapseStepFF w zA zB c 0`
shifts `-⟪w, x⟫` by `-(zA - c)` and keeps it strictly negative (`≤ -(zA - c) < 0`). -/
theorem neg_inner_evalToken_softmaxCollapseStepFF_of_le {d : ℕ} {w : Token d}
    {zA zB c : ℝ} {x : Token d} (hw_norm : ‖w‖ = 1) (hc : 0 < c) (hcA : c < zA)
    (hzAB : zA < zB) (hx : -⟪w, x⟫ ≤ 0) :
    -⟪w, (softmaxCollapseStepFF w zA zB c 0).evalToken x⟫ = (-⟪w, x⟫) - (zA - c) ∧
    -⟪w, (softmaxCollapseStepFF w zA zB c 0).evalToken x⟫ ≤ -(zA - c) ∧
    -(zA - c) < 0 := by
  have heq : -⟪w, (softmaxCollapseStepFF w zA zB c 0).evalToken x⟫ = (-⟪w, x⟫) - (zA - c) := by
    rw [evalToken_softmaxCollapseStepFF_of_le hzAB (by linarith), real_inner_smul_right,
      inner_self_eq_one_of_norm_eq_one hw_norm, mul_one]; ring
  exact ⟨heq, by linarith, by linarith⟩

/-! ### Section 6.3: Multi-Step $N$-Block Softmax Ball Collapse -/

private noncomputable def evalZeroSteps {d : ℕ} (w : Token d) :
    List (ℝ × ℝ × ℝ) → Token d → Token d
  | [], x => x
  | (zA, zB, c) :: rest, x =>
      evalZeroSteps w rest ((softmaxCollapseStepFF w zA zB c 0).evalToken x)

private noncomputable def collapseBlock {d : ℕ} (w : Token d) (zA zB c : ℝ)
    (sShift : Token d) : TransformerBlock d 4 :=
  ⟨(softmaxCollapseStepFF w zA zB c sShift).padWidth (by decide : 3 ≤ 4), SALayer.id d⟩

private lemma evalHardmax_collapseBlock {d n : ℕ} (w : Token d) (zA zB c : ℝ)
    (sShift : Token d) (X : TokenSeq d n) :
    (collapseBlock w zA zB c sShift).evalHardmax X =
      fun i ↦ (softmaxCollapseStepFF w zA zB c sShift).evalToken (X i) := by
  rw [collapseBlock, block_evalHardmax_eq, SALayer.evalHardmax_id, FFLayer.evalSeq_padWidth,
    ff_evalSeq_eq]

private lemma evalSoftmax_collapseBlock {d n : ℕ} (τ : ℝ) (w : Token d) (zA zB c : ℝ)
    (sShift : Token d) (X : TokenSeq d n) :
    (collapseBlock w zA zB c sShift).evalSoftmax τ X =
      (collapseBlock w zA zB c sShift).evalHardmax X := by
  rw [collapseBlock, block_evalSoftmax_eq, block_evalHardmax_eq, SALayer.evalSoftmax_id,
    SALayer.evalHardmax_id]

private lemma isLowRankOrScalar_collapseBlock {d : ℕ} (w : Token d) (zA zB c : ℝ)
    (sShift : Token d) : (collapseBlock w zA zB c sShift).IsLowRankOrScalar :=
  SALayer.isLowRankOrScalar_id d

private noncomputable def buildCollapseTransformer {d : ℕ} (w sShift : Token d) :
    List (ℝ × ℝ × ℝ) → Transformer d 4
  | [] => []
  | [(zA, zB, c)] => [collapseBlock w zA zB c sShift]
  | (zA, zB, c) :: next :: rest =>
      collapseBlock w zA zB c 0 :: buildCollapseTransformer w sShift (next :: rest)

private lemma length_buildCollapseTransformer {d : ℕ} (w sShift : Token d) :
    ∀ steps : List (ℝ × ℝ × ℝ), (buildCollapseTransformer w sShift steps).length = steps.length
  | [] => rfl
  | [(_zA, _zB, _c)] => rfl
  | (_zA, _zB, _c) :: next :: rest => by
      simp [buildCollapseTransformer, length_buildCollapseTransformer w sShift (next :: rest)]

private lemma isLowRankOrScalar_buildCollapseTransformer {d : ℕ} (w sShift : Token d) :
    ∀ steps : List (ℝ × ℝ × ℝ), (buildCollapseTransformer w sShift steps).IsLowRankOrScalar
  | [] => Transformer.isLowRankOrScalar_nil
  | [(zA, zB, c)] => by simp [buildCollapseTransformer, isLowRankOrScalar_collapseBlock]
  | (zA, zB, c) :: next :: rest => by
      simp [buildCollapseTransformer, isLowRankOrScalar_collapseBlock,
        isLowRankOrScalar_buildCollapseTransformer w sShift (next :: rest)]

private lemma evalSoftmax_buildCollapseTransformer {d n : ℕ} (τ : ℝ) (w sShift : Token d) :
    ∀ (steps : List (ℝ × ℝ × ℝ)) (X : TokenSeq d n),
      (buildCollapseTransformer w sShift steps).evalSoftmax τ X =
        (buildCollapseTransformer w sShift steps).evalHardmax X
  | [], _ => rfl
  | [(zA, zB, c)], X => by simp [buildCollapseTransformer, evalSoftmax_collapseBlock]
  | (zA, zB, c) :: next :: rest, X => by
      simp [buildCollapseTransformer, evalSoftmax_collapseBlock,
        evalSoftmax_buildCollapseTransformer τ w sShift (next :: rest)]

private lemma evalHardmax_buildCollapseTransformer {d n : ℕ} (w sShift : Token d) :
    ∀ (steps : List (ℝ × ℝ × ℝ)), steps ≠ [] → ∀ (X : TokenSeq d n),
      (buildCollapseTransformer w sShift steps).evalHardmax X =
        fun i ↦ evalZeroSteps w steps (X i) + sShift
  | [], hne, _ => absurd rfl hne
  | [(zA, zB, c)], _, X => by
      rw [buildCollapseTransformer, Transformer.evalHardmax_cons, Transformer.evalHardmax_nil,
        evalHardmax_collapseBlock]
      ext i cIdx
      rw [evalZeroSteps, evalZeroSteps, evalToken_softmaxCollapseStepFF_eq_add_shift]
  | (zA, zB, c) :: next :: rest, _, X => by
      rw [buildCollapseTransformer, Transformer.evalHardmax_cons,
        evalHardmax_buildCollapseTransformer w sShift (next :: rest) (List.cons_ne_nil _ _),
        evalHardmax_collapseBlock]; rfl

private lemma choose_collapse_step_params {ι : Type} (s_rem : Finset ι) (b_top : ι)
    (u v : ι → ℝ) (huv : ∀ b : ι, 0 < u b ∧ u b ≤ v b)
    (hv_lt_top : ∀ b ∈ s_rem, v b < u b_top) :
    ∃ zA zB c : ℝ, 0 < c ∧ c < zA ∧ zA < zB ∧ zB < u b_top ∧
      ∀ b ∈ s_rem, zA < u b ∧ v b < zB := by
  by_cases hs : s_rem.Nonempty
  · refine ⟨(s_rem.inf' hs u) / 2, (s_rem.sup' hs v + u b_top) / 2, (s_rem.inf' hs u) / 4, ?_⟩
    have hubot_pos : 0 < s_rem.inf' hs u := (Finset.lt_inf'_iff hs).mpr fun b _ ↦ (huv b).1
    have hvnext_lt : s_rem.sup' hs v < u b_top := (Finset.sup'_lt_iff hs).mpr hv_lt_top
    obtain ⟨b₀, hb₀⟩ := id hs
    have hbot_le_next : s_rem.inf' hs u ≤ s_rem.sup' hs v :=
      (Finset.inf'_le u hb₀).trans ((huv b₀).2.trans (Finset.le_sup' v hb₀))
    refine ⟨by linarith, by linarith, by linarith, by linarith, fun b hb ↦ ?_⟩
    have h1 : s_rem.inf' hs u ≤ u b := Finset.inf'_le u hb
    have h2 : v b ≤ s_rem.sup' hs v := Finset.le_sup' v hb
    exact ⟨by linarith, by linarith⟩
  · have htop_pos : 0 < u b_top := (huv b_top).1
    refine ⟨u b_top / 3, 2 * u b_top / 3, u b_top / 6,
      by linarith, by linarith, by linarith, by linarith, fun b hb ↦ ?_⟩
    exact False.elim (hs ⟨b, hb⟩)

private theorem exists_zero_collapse_steps {d : ℕ} {w : Token d} (hw_norm : ‖w‖ = 1) :
    ∀ (r : ℕ) {α ι : Type} [Fintype ι] (_hcard : Fintype.card ι = r)
      (pts : α → Token d) (u v : ι → ℝ),
      (∀ a : α, -⟪w, pts a⟫ ≤ 0) →
      Function.Injective (fun a : α ↦ -⟪w, pts a⟫) →
      (∀ b : ι, 0 < u b ∧ u b ≤ v b) →
      (∀ b₁ b₂ : ι, b₁ ≠ b₂ → v b₁ < u b₂ ∨ v b₂ < u b₁) →
      ∃ (steps : List (ℝ × ℝ × ℝ)) (rep : ι → Token d),
        steps.length = r ∧
        (∀ (b : ι) (x : Token d), -⟪w, x⟫ ∈ Set.Icc (u b) (v b) →
          evalZeroSteps w steps x = rep b) ∧
        (∀ s : α ⊕ ι,
          -⟪w, Sum.elim (fun a ↦ evalZeroSteps w steps (pts a)) rep s⟫ ≤ 0) ∧
        Function.Injective
          (fun s : α ⊕ ι ↦ -⟪w, Sum.elim (fun a ↦ evalZeroSteps w steps (pts a)) rep s⟫)
  | 0, α, ι, _, hcard, pts, _u, _v, hpts_neg, hpts_inj, _huv, _hsep => by
      have hempty : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard
      refine ⟨[], fun b ↦ isEmptyElim b, rfl, fun b ↦ isEmptyElim b, ?_, ?_⟩
      · rintro (a | b) <;> [exact hpts_neg a; exact isEmptyElim b]
      · rintro (a₁ | b₁) (a₂ | b₂) h
        · exact congrArg Sum.inl (hpts_inj h)
        · exact isEmptyElim b₂
        · exact isEmptyElim b₁
        · exact isEmptyElim b₁
  | k + 1, α, ι, _, hcard, pts, u, v, hpts_neg, hpts_inj, huv, hsep => by
      classical
      have huniv : (Finset.univ : Finset ι).Nonempty :=
        Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (by omega))
      obtain ⟨b_top, _, hb_top_max⟩ := Finset.exists_max_image Finset.univ u huniv
      let s_rem : Finset ι := Finset.univ.erase b_top
      have hv_lt_top : ∀ b ∈ s_rem, v b < u b_top := fun b hb ↦ by
        have hle : u b ≤ v b_top := (hb_top_max b (Finset.mem_univ b)).trans (huv b_top).2
        rcases hsep b b_top (Finset.ne_of_mem_erase hb) with hlt | hlt <;> [exact hlt; linarith]
      let ι' := {b : ι // b ≠ b_top}
      have hcard' : Fintype.card ι' = k := by
        rw [Fintype.card_subtype]
        have hfilt : (Finset.univ.filter fun b : ι ↦ b ≠ b_top) = s_rem := by
          ext b; simp [s_rem, eq_comm]
        rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ b_top), Finset.card_univ, hcard]
        omega
      obtain ⟨zA, zB, c, hc_pos, hcA, hzAB, hzB_top, hb_rem⟩ :=
        choose_collapse_step_params s_rem b_top u v huv hv_lt_top
      have hb_Ioo : ∀ b : ι', zA < u b.1 ∧ v b.1 < zB := fun b ↦
        hb_rem b.1 (Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩)
      let f := softmaxCollapseStepFF w zA zB c 0
      let pts' : Option α → Token d := fun o ↦ o.elim 0 (fun a ↦ f.evalToken (pts a))
      let slope : ℝ := c / (zB - zA)
      have hslope_pos : 0 < slope := div_pos hc_pos (sub_pos.mpr hzAB)
      let u' : ι' → ℝ := fun b ↦ slope * (zB - v b.1)
      let v' : ι' → ℝ := fun b ↦ slope * (zB - u b.1)
      have hpts'_eval : ∀ a : α, -⟪w, f.evalToken (pts a)⟫ = (-⟪w, pts a⟫) - (zA - c) :=
        fun a ↦ (neg_inner_evalToken_softmaxCollapseStepFF_of_le
          hw_norm hc_pos hcA hzAB (hpts_neg a)).1
      have hpts'_neg : ∀ o : Option α, -⟪w, pts' o⟫ ≤ 0 := by
        rintro (_ | a)
        · simp [pts']
        · simp only [pts', Option.elim_some, hpts'_eval a]; linarith [hpts_neg a]
      have hpts'_inj : Function.Injective (fun o : Option α ↦ -⟪w, pts' o⟫) := by
        rintro (_ | a₁) (_ | a₂) h
        · rfl
        · simp only [pts', Option.elim_none, Option.elim_some, inner_zero_right, neg_zero,
            hpts'_eval a₂] at h; linarith [hpts_neg a₂]
        · simp only [pts', Option.elim_some, Option.elim_none, inner_zero_right, neg_zero,
            hpts'_eval a₁] at h; linarith [hpts_neg a₁]
        · simp only [pts', Option.elim_some, hpts'_eval] at h
          exact congrArg some (hpts_inj (by linarith))
      have huv' : ∀ b : ι', 0 < u' b ∧ u' b ≤ v' b := fun b ↦
        ⟨mul_pos hslope_pos (sub_pos.mpr (hb_Ioo b).2),
          mul_le_mul_of_nonneg_left (sub_le_sub_left (huv b.1).2 zB) hslope_pos.le⟩
      have hsep' : ∀ b₁ b₂ : ι', b₁ ≠ b₂ → v' b₁ < u' b₂ ∨ v' b₂ < u' b₁ := fun b₁ b₂ hne ↦ by
        rcases hsep b₁.1 b₂.1 (Subtype.coe_ne_coe.mpr hne) with hlt | hlt
        · exact Or.inr (mul_lt_mul_of_pos_left (by linarith) hslope_pos)
        · exact Or.inl (mul_lt_mul_of_pos_left (by linarith) hslope_pos)
      obtain ⟨steps_rest, rep', hlen_rest, hcol_rest, hneg_rest, hinj_rest⟩ :=
        exists_zero_collapse_steps hw_norm k hcard' pts' u' v' hpts'_neg hpts'_inj huv' hsep'
      let steps := (zA, zB, c) :: steps_rest
      let rep : ι → Token d := fun b ↦
        if hb : b = b_top then evalZeroSteps w steps_rest 0 else rep' ⟨b, hb⟩
      let emb : α ⊕ ι → Option α ⊕ ι' := fun s ↦ match s with
        | Sum.inl a => Sum.inl (some a)
        | Sum.inr b => if hb : b = b_top then Sum.inl none else Sum.inr ⟨b, hb⟩
      have hemb_eq : ∀ s : α ⊕ ι,
          Sum.elim (fun a ↦ evalZeroSteps w steps (pts a)) rep s =
            Sum.elim (fun o ↦ evalZeroSteps w steps_rest (pts' o)) rep' (emb s) := by
        rintro (a | b) <;> [rfl; (dsimp only [emb, rep, Sum.elim_inr]; split_ifs <;> rfl)]
      have hemb_inj : Function.Injective emb := by
        rintro (a₁ | b₁) (a₂ | b₂) h
        · simp only [emb, Sum.inl.injEq, Option.some.injEq] at h; exact congrArg Sum.inl h
        · dsimp only [emb] at h; split_ifs at h; simp at h
        · dsimp only [emb] at h; split_ifs at h; simp at h
        · dsimp only [emb] at h
          by_cases hb₁ : b₁ = b_top <;> by_cases hb₂ : b₂ = b_top
          · exact congrArg Sum.inr (hb₁.trans hb₂.symm)
          · simp [hb₁, hb₂] at h
          · simp [hb₁, hb₂] at h
          · simp only [hb₁, hb₂, ↓reduceDIte, Sum.inr.injEq] at h
            exact congrArg Sum.inr (Subtype.ext_iff.mp h)
      refine ⟨steps, rep, by simp [steps, hlen_rest], ?_, fun s ↦ ?_, fun s₁ s₂ h ↦ ?_⟩
      · intro b x hx
        change evalZeroSteps w steps_rest (f.evalToken x) = rep b
        by_cases hb : b = b_top
        · subst hb
          have hf0 : f.evalToken x = 0 :=
            evalToken_softmaxCollapseStepFF_of_ge hzAB.le (hzB_top.le.trans hx.1)
          simp [rep, hf0]
        · have hxA : zA < -⟪w, x⟫ := lt_of_lt_of_le (hb_Ioo ⟨b, hb⟩).1 hx.1
          have hxB : -⟪w, x⟫ < zB := lt_of_le_of_lt hx.2 (hb_Ioo ⟨b, hb⟩).2
          have hfx : -⟪w, f.evalToken x⟫ = slope * (zB - (-⟪w, x⟫)) :=
            (neg_inner_evalToken_softmaxCollapseStepFF_of_mem_Ioo hw_norm hc_pos hxA hxB).1
          have hmem' : -⟪w, f.evalToken x⟫ ∈ Set.Icc (u' ⟨b, hb⟩) (v' ⟨b, hb⟩) := by
            rw [hfx]
            exact ⟨mul_le_mul_of_nonneg_left (sub_le_sub_left hx.2 zB) hslope_pos.le,
              mul_le_mul_of_nonneg_left (sub_le_sub_left hx.1 zB) hslope_pos.le⟩
          rw [hcol_rest ⟨b, hb⟩ (f.evalToken x) hmem']; simp [rep, hb]
      · rw [hemb_eq s]; exact hneg_rest (emb s)
      · dsimp only at h; rw [hemb_eq s₁, hemb_eq s₂] at h; exact hemb_inj (hinj_rest h)

private def clusterIdx (m : ℕ) (hm : 0 < m) {n : ℕ} (i : Fin n) : Fin m :=
  if hi : i.val < m then ⟨i.val, hi⟩ else ⟨0, hm⟩

/-- Existence of an `N`-block width-4 transformer with non-residual (`η = 0`) ReLU feed-forward
layers and identity self-attention collapsing the `N` primary `δ`-balls around `(-lamLead j) • w`
while keeping all `δ`-perturbed secondary leaders distinct, yielding `m j` globally distinct
representatives per sequence outside the norm ball `M_out`. -/
theorem exists_softmax_ball_collapse_transformer {d N : ℕ} [NeZero d] {n m : Fin N → ℕ}
    (hm : ∀ j : Fin N, 0 < m j)
    (hmn : ∀ j : Fin N, m j ≤ n j)
    {w : Token d} (hw_neg : w ∈ negOrthant d) (hw_norm : ‖w‖ = 1)
    {δ M_out : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M_out)
    {lamLead : Fin N → ℝ}
    (hlam_pos : ∀ j : Fin N, 2 * δ < lamLead j)
    (hlam_sep : ∀ ⦃j₁ j₂ : Fin N⦄, j₁ < j₂ → lamLead j₂ + 4 * δ ≤ lamLead j₁)
    {pLead : ∀ j : Fin N, Fin (m j) → Token d}
    (hp0 : ∀ j : Fin N, pLead j ⟨0, hm j⟩ = (-lamLead j) • w)
    (hpk_neg : ∀ (j : Fin N) (k : Fin (m j)), 0 < k.val →
      ∀ c : Fin d, (pLead j k).ofLp c < -2 * δ)
    (hp_sep : ∀ (p₁ p₂ : (j : Fin N) × Fin (m j)), p₁ ≠ p₂ →
      4 * δ ≤ |⟪w, pLead p₁.1 p₁.2 - pLead p₂.1 p₂.2⟫|)
    (Z : ∀ j : Fin N, TokenSeq d (n j))
    (hZ_primary : ∀ (j : Fin N) (i : Fin (n j)),
      (i.val = 0 ∨ m j ≤ i.val) → ‖Z j i - pLead j ⟨0, hm j⟩‖ < δ)
    (hZ_secondary : ∀ (j : Fin N) (i : Fin (n j)) (hi : i.val < m j),
      0 < i.val → ‖Z j i - pLead j ⟨i.val, hi⟩‖ < δ) :
    ∃ (T_col : Transformer d 4) (rep : ∀ j : Fin N, Fin (m j) → Token d),
      T_col.length = N ∧
      T_col.IsLowRankOrScalar ∧
      (∀ (τ : ℝ) (j : Fin N), T_col.evalSoftmax τ (Z j) = T_col.evalHardmax (Z j)) ∧
      (∀ j : Fin N, Set.range (T_col.evalHardmax (Z j)) = Set.range (rep j)) ∧
      Function.Injective (fun p : (j : Fin N) × Fin (m j) ↦ rep p.1 p.2) ∧
      (∀ (j : Fin N) (k : Fin (m j)), M_out < ‖rep j k‖) := by
  cases N with
  | zero =>
      exact ⟨[], fun j ↦ Fin.elim0 j, rfl, Transformer.isLowRankOrScalar_nil,
        fun _ j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, fun p ↦ Fin.elim0 p.1, fun j ↦ Fin.elim0 j⟩
  | succ N' =>
      let N := N' + 1
      let α := {p : (j : Fin N) × Fin (m j) // 0 < p.2.val}
      let secIdx : ∀ a : α, Fin (n a.1.1) := fun a ↦
        ⟨a.1.2.val, Nat.lt_of_lt_of_le a.1.2.isLt (hmn a.1.1)⟩
      let secToken : α → Token d := fun a ↦ Z a.1.1 (secIdx a)
      have hsec_ball : ∀ a : α, ‖secToken a - pLead a.1.1 a.1.2‖ < δ := fun a ↦ by
        simpa [secToken, secIdx] using hZ_secondary a.1.1 (secIdx a) a.1.2.isLt a.2
      have hsec_neg : ∀ a : α, -⟪w, secToken a⟫ ≤ 0 := fun a ↦ by
        refine (neg_inner_neg_of_negOrthant hw_neg fun c ↦ ?_).le
        have hdiff : |(secToken a - pLead a.1.1 a.1.2).ofLp c| < δ :=
          (abs_ofLp_le_norm _ c).trans_lt (hsec_ball a)
        rw [PiLp.sub_apply] at hdiff
        linarith [hpk_neg a.1.1 a.1.2 a.2 c, abs_lt.mp hdiff]
      have hsec_inj : Function.Injective (fun a : α ↦ -⟪w, secToken a⟫) := by
        intro a₁ a₂ heq; by_contra hne
        have hsep_p := hp_sep a₁.1 a₂.1 (Subtype.coe_ne_coe.mpr hne)
        have hzero : ⟪w, secToken a₁ - secToken a₂⟫ = 0 := by rw [inner_sub_right]; linarith
        have hdecomp : pLead a₁.1.1 a₁.1.2 - pLead a₂.1.1 a₂.1.2 =
            (secToken a₁ - secToken a₂) - (secToken a₁ - pLead a₁.1.1 a₁.1.2) +
              (secToken a₂ - pLead a₂.1.1 a₂.1.2) := by abel
        have hcs : |⟪w, pLead a₁.1.1 a₁.1.2 - pLead a₂.1.1 a₂.1.2⟫| < 2 * δ := by
          rw [hdecomp, inner_add_right, inner_sub_right, hzero, zero_sub]
          calc |-⟪w, secToken a₁ - pLead a₁.1.1 a₁.1.2⟫ +
                ⟪w, secToken a₂ - pLead a₂.1.1 a₂.1.2⟫|
              ≤ |-⟪w, secToken a₁ - pLead a₁.1.1 a₁.1.2⟫| +
                  |⟪w, secToken a₂ - pLead a₂.1.1 a₂.1.2⟫| := abs_add_le _ _
            _ ≤ ‖secToken a₁ - pLead a₁.1.1 a₁.1.2‖ +
                  ‖secToken a₂ - pLead a₂.1.1 a₂.1.2‖ := by
                rw [abs_neg]
                exact add_le_add (abs_inner_le_of_norm_eq_one hw_norm)
                  (abs_inner_le_of_norm_eq_one hw_norm)
            _ < 2 * δ := by linarith [hsec_ball a₁, hsec_ball a₂]
        linarith
      let u : Fin N → ℝ := fun j ↦ lamLead j - δ
      let v : Fin N → ℝ := fun j ↦ lamLead j + δ
      have huv : ∀ j : Fin N, 0 < u j ∧ u j ≤ v j := fun j ↦
        ⟨by linarith [hlam_pos j], by linarith⟩
      have hsep_uv : ∀ j₁ j₂ : Fin N, j₁ ≠ j₂ → v j₁ < u j₂ ∨ v j₂ < u j₁ := fun j₁ j₂ hne ↦ by
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · exact Or.inr (by dsimp [u, v]; linarith [hlam_sep hlt])
        · exact Or.inl (by dsimp [u, v]; linarith [hlam_sep hlt])
      obtain ⟨steps, rep_prim, hsteps_len, hcol_prim, hneg_all, hinj_all⟩ :=
        exists_zero_collapse_steps hw_norm N (Fintype.card_fin N) secToken u v
          hsec_neg hsec_inj huv hsep_uv
      have hsteps_ne : steps ≠ [] := fun hnil ↦ by
        rw [hnil] at hsteps_len; exact Nat.succ_ne_zero N' hsteps_len.symm
      let toSum : ((j : Fin N) × Fin (m j)) → α ⊕ Fin N := fun p ↦
        if hk : 0 < p.2.val then Sum.inl ⟨p, hk⟩ else Sum.inr p.1
      have htoSum_inj : Function.Injective toSum := by
        rintro ⟨j₁, k₁⟩ ⟨j₂, k₂⟩ h; dsimp only [toSum] at h
        by_cases hk₁ : 0 < k₁.val <;> by_cases hk₂ : 0 < k₂.val
        · simp only [hk₁, hk₂, ↓reduceDIte, Sum.inl.injEq] at h; exact Subtype.ext_iff.mp h
        · simp [hk₁, hk₂] at h
        · simp [hk₁, hk₂] at h
        · simp only [hk₁, hk₂, ↓reduceDIte, Sum.inr.injEq] at h; subst h
          exact congrArg (Sigma.mk j₁) (Fin.ext (by omega))
      let rep₀ : ∀ j : Fin N, Fin (m j) → Token d := fun j k ↦
        Sum.elim (fun a ↦ evalZeroSteps w steps (secToken a)) rep_prim (toSum ⟨j, k⟩)
      have hZ_eval₀ : ∀ (j : Fin N) (i : Fin (n j)),
          evalZeroSteps w steps (Z j i) = rep₀ j (clusterIdx (m j) (hm j) i) := fun j i ↦ by
        by_cases hsec : i.val < m j ∧ 0 < i.val
        · rcases hsec with ⟨hi, hi0⟩
          let a : α := ⟨⟨j, ⟨i.val, hi⟩⟩, hi0⟩
          have hsec_eq : Z j i = secToken a := rfl
          simp only [clusterIdx, hi, ↓reduceDIte, rep₀, toSum, hi0, Sum.elim_inl, hsec_eq, a]
        · have hprim : i.val = 0 ∨ m j ≤ i.val := by omega
          have hball := hZ_primary j i hprim
          have hdiff : |-⟪w, Z j i⟫ - lamLead j| < δ := by
            have hinner : -⟪w, Z j i⟫ - lamLead j = -⟪w, Z j i - pLead j ⟨0, hm j⟩⟫ := by
              rw [hp0 j, inner_sub_right, real_inner_smul_right,
                inner_self_eq_one_of_norm_eq_one hw_norm]; ring
            rw [hinner, abs_neg]
            exact (abs_inner_le_of_norm_eq_one hw_norm).trans_lt hball
          have hmem : -⟪w, Z j i⟫ ∈ Set.Icc (u j) (v j) :=
            ⟨by dsimp [u]; linarith [(abs_lt.mp hdiff).1],
              by dsimp [v]; linarith [(abs_lt.mp hdiff).2]⟩
          have hcl : clusterIdx (m j) (hm j) i = ⟨0, hm j⟩ := by
            ext; dsimp [clusterIdx]; split_ifs <;> [(simp; omega); simp]
          rw [hcl, hcol_prim j (Z j i) hmem]; simp [rep₀, toSum]
      let sShift : Token d := (M_out + 1) • w
      let T_col : Transformer d 4 := buildCollapseTransformer w sShift steps
      let rep : ∀ j : Fin N, Fin (m j) → Token d := fun j k ↦ rep₀ j k + sShift
      have hT_eval : ∀ (j : Fin N) (i : Fin (n j)),
          T_col.evalHardmax (Z j) i = rep j (clusterIdx (m j) (hm j) i) := fun j i ↦ by
        rw [evalHardmax_buildCollapseTransformer w sShift steps hsteps_ne (Z j)]
        dsimp only; rw [hZ_eval₀ j i]
      refine ⟨T_col, rep, by rw [length_buildCollapseTransformer, hsteps_len],
        isLowRankOrScalar_buildCollapseTransformer w sShift steps,
        fun τ j ↦ evalSoftmax_buildCollapseTransformer τ w sShift steps (Z j), ?_, ?_, ?_⟩
      · intro j; ext y; simp only [Set.mem_range]
        refine ⟨fun ⟨i, hi⟩ ↦ ⟨clusterIdx (m j) (hm j) i, (hT_eval j i).symm.trans hi⟩, ?_⟩
        rintro ⟨k, rfl⟩
        let i : Fin (n j) := ⟨k.val, Nat.lt_of_lt_of_le k.isLt (hmn j)⟩
        exact ⟨i, by rw [hT_eval j i]; simp [clusterIdx, i, k.isLt]⟩
      · intro p₁ p₂ heq
        have hinj₀ : toSum p₁ = toSum p₂ :=
          hinj_all (congrArg (fun x ↦ -⟪w, x⟫) (add_right_cancel heq))
        exact htoSum_inj hinj₀
      · intro j k
        have hrep₀_nonneg : 0 ≤ ⟪w, rep₀ j k⟫ := neg_nonpos.mp (hneg_all (toSum ⟨j, k⟩))
        have hinner_ge : M_out + 1 ≤ ⟪w, rep j k⟫ := by
          dsimp only [rep, sShift]
          rw [inner_add_right, real_inner_smul_right, inner_self_eq_one_of_norm_eq_one hw_norm,
            mul_one]; linarith
        have hpos_inner : 0 < ⟪w, rep j k⟫ :=
          lt_of_lt_of_le (add_pos_of_nonneg_of_pos hM zero_lt_one) hinner_ge
        have hnorm_ge : M_out + 1 ≤ ‖rep j k‖ :=
          calc M_out + 1 ≤ ⟪w, rep j k⟫ := hinner_ge
            _ = |⟪w, rep j k⟫| := (abs_of_pos hpos_inner).symm
            _ ≤ ‖rep j k‖ := abs_inner_le_of_norm_eq_one hw_norm
        linarith

/-! ### Section 6.3 Formalization Note: Impossibility for the Literal Displayed Matrix -/

/-- Literal non-residual (`η = 0`) width-3 ReLU feed-forward layer with output columns `-w`,
`(c / d₀ + 1) • w`, and `-(c / (2 * d₀)) • w`, input rows `-w`, and bias vector
`(s + c, s, s - d₀)`. -/
noncomputable def printedSoftmaxCollapseFF {d : ℕ} (w : Token d) (s c d₀ : ℝ) : FFLayer d 3 where
  η := 0
  W := Matrix.of fun r (k : Fin 3) ↦
    if k = 0 then -w.ofLp r
    else if k = 1 then (c / d₀ + 1) * w.ofLp r
    else -(c / (2 * d₀)) * w.ofLp r
  U := Matrix.of fun (_ : Fin 3) cIdx ↦ -w.ofLp cIdx
  b := WithLp.toLp 2 fun (k : Fin 3) ↦
    if k = 0 then s + c else if k = 1 then s else s - d₀

/-- Token-level evaluation of `printedSoftmaxCollapseFF` as a scalar multiple of `w`. -/
theorem evalToken_printedSoftmaxCollapseFF {d : ℕ} (w : Token d) (s c d₀ : ℝ) (x : Token d) :
    (printedSoftmaxCollapseFF w s c d₀).evalToken x =
      (-max 0 (-⟪w, x⟫ + s + c) +
        (c / d₀ + 1) * max 0 (-⟪w, x⟫ + s) -
        (c / (2 * d₀)) * max 0 (-⟪w, x⟫ + s - d₀)) • w := by
  have hwx : ∑ cIdx : Fin d, -w.ofLp cIdx * x.ofLp cIdx = -⟪w, x⟫ := by
    rw [inner_token_eq_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ neg_mul _ _
  rw [ff_evalToken_eq]
  ext r
  simp only [printedSoftmaxCollapseFF, zero_smul, zero_add, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, ofLp_matVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue,
    Matrix.of_apply, ofLp_reluVec]
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp only [↓reduceIte, h10, h20, h21, hwx]
  rw [← add_assoc (-⟪w, x⟫) s c, ← add_sub_assoc (-⟪w, x⟫) s d₀]; ring

private noncomputable def printedProfile (s c d₀ z : ℝ) : ℝ :=
  -max 0 (z + s + c) + (c / d₀ + 1) * max 0 (z + s) - (c / (2 * d₀)) * max 0 (z + s - d₀)

private lemma printedProfile_eq_zero_of_le {s c d₀ z : ℝ} (hc : 0 < c) (hd₀ : 0 < d₀)
    (hz : z ≤ -s - c) : printedProfile s c d₀ z = 0 := by
  unfold printedProfile
  rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]; ring

private lemma printedProfile_ne_zero_of_gt {s c d₀ z : ℝ} (hc : 0 < c) (hd₀ : 0 < d₀)
    (hz_lo : -s - c < z) (hz_ne : z ≠ -s + d₀) : printedProfile s c d₀ z ≠ 0 := by
  unfold printedProfile
  by_cases hz_mid : z ≤ -s
  · rw [max_eq_right (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
    linarith
  · push Not at hz_mid
    by_cases hz_hi : z < -s + d₀
    · rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_left (by linarith)]
      intro hzero
      have hprod : (-(z + s + c) + (c / d₀ + 1) * (z + s) - c / (2 * d₀) * 0) * d₀ =
          c * (z + s - d₀) := by field_simp [hd₀.ne']; ring
      have hneg : c * (z + s - d₀) < 0 := mul_neg_of_pos_of_neg hc (by linarith)
      rw [hzero, zero_mul] at hprod; linarith
    · have hz_gt : -s + d₀ < z := lt_of_le_of_ne (not_lt.mp hz_hi) hz_ne.symm
      rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
      intro hzero
      have hprod : (-(z + s + c) + (c / d₀ + 1) * (z + s) - c / (2 * d₀) * (z + s - d₀)) *
          (2 * d₀) = c * (z + s - d₀) := by field_simp [hd₀.ne']; ring
      have hpos : 0 < c * (z + s - d₀) := mul_pos hc (by linarith)
      rw [hzero, zero_mul] at hprod; linarith

/-- Under standing assumptions (`[NeZero d]`, unit `w ∈ negOrthant d`, primary leader
`x₁ ∈ posOrthant d`, secondary leader `q₂ ∈ negOrthant d`, and ball radius `δ > 0`), no choice of
`s : ℝ` and `c, d₀ > 0` allows the literal displayed matrix `printedSoftmaxCollapseFF` to
simultaneously collapse `Metric.ball x₁ δ` to `0` and keep `q₂` in `negOrthant d`. -/
theorem not_exists_params_printedSoftmaxCollapseFF {d : ℕ} [NeZero d]
    {w x₁ q₂ : Token d} {δ : ℝ}
    (hw_neg : w ∈ negOrthant d) (hw_norm : ‖w‖ = 1)
    (hx₁ : x₁ ∈ posOrthant d) (hq₂ : q₂ ∈ negOrthant d) (hδ : 0 < δ) :
    ¬ ∃ (s c d₀ : ℝ), 0 < c ∧ 0 < d₀ ∧
      (∀ x ∈ Metric.ball x₁ δ, (printedSoftmaxCollapseFF w s c d₀).evalToken x = 0) ∧
      (printedSoftmaxCollapseFF w s c d₀).evalToken q₂ ∈ negOrthant d := by
  rintro ⟨s, c, d₀, hc, hd₀, hball, hq₂_out⟩
  have hw_ne : w ≠ 0 := fun hw0 ↦ by simp [hw0] at hw_norm
  have hprof : ∀ x : Token d, (printedSoftmaxCollapseFF w s c d₀).evalToken x =
      printedProfile s c d₀ (-⟪w, x⟫) • w := fun x ↦ by
    rw [evalToken_printedSoftmaxCollapseFF]; rfl
  have hz₁_zero : printedProfile s c d₀ (-⟪w, x₁⟫) = 0 := by
    have h0 := hball x₁ (Metric.mem_ball_self hδ)
    rw [hprof] at h0; exact (smul_eq_zero.mp h0).resolve_right hw_ne
  let x₁' : Token d := x₁ - (δ / 2) • w
  have hx₁'_mem : x₁' ∈ Metric.ball x₁ δ := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : x₁' - x₁ = -((δ / 2) • w) := by simp [x₁']
    rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hδ), hw_norm, mul_one]
    linarith
  have hz₁'_zero : printedProfile s c d₀ (-⟪w, x₁'⟫) = 0 := by
    have h0 := hball x₁' hx₁'_mem
    rw [hprof] at h0; exact (smul_eq_zero.mp h0).resolve_right hw_ne
  have hz₁'_eq : -⟪w, x₁'⟫ = -⟪w, x₁⟫ + δ / 2 := by
    dsimp [x₁']
    rw [inner_sub_right, real_inner_smul_right, inner_self_eq_one_of_norm_eq_one hw_norm]; ring
  have hz₁_le : -⟪w, x₁⟫ ≤ -s - c := by
    by_contra hgt; push Not at hgt
    have hz₁_eq : -⟪w, x₁⟫ = -s + d₀ := by
      by_contra hne; exact printedProfile_ne_zero_of_gt hc hd₀ hgt hne hz₁_zero
    exact printedProfile_ne_zero_of_gt hc hd₀ (by linarith) (by linarith) hz₁'_zero
  have hz₁_pos : 0 < -⟪w, x₁⟫ := neg_inner_pos_of_posOrthant hw_neg hx₁
  have hzq₂_neg : -⟪w, q₂⟫ < 0 := neg_inner_neg_of_negOrthant hw_neg hq₂
  have hzq₂_zero : printedProfile s c d₀ (-⟪w, q₂⟫) = 0 :=
    printedProfile_eq_zero_of_le hc hd₀ (by linarith)
  rw [hprof, hzq₂_zero, zero_smul] at hq₂_out
  have h0_lt : (0 : Token d).ofLp 0 < 0 := hq₂_out 0
  simp at h0_lt

/-- Non-vacuity witness for `not_exists_params_printedSoftmaxCollapseFF` in $\mathbb{R}^2$: there
exist concrete unit $w \in \mathbb{R}_{<0}^2$, $x_1 \in \mathbb{R}_{>0}^2$,
$q_2 \in \mathbb{R}_{<0}^2$, and $\delta = 1 > 0$ satisfying all hypotheses of the impossibility
theorem. -/
theorem exists_witness_not_exists_params_printedSoftmaxCollapseFF :
    ∃ (w x₁ q₂ : Token 2) (δ : ℝ),
      w ∈ negOrthant 2 ∧ ‖w‖ = 1 ∧ x₁ ∈ posOrthant 2 ∧ q₂ ∈ negOrthant 2 ∧ 0 < δ ∧
      ¬ ∃ (s c d₀ : ℝ), 0 < c ∧ 0 < d₀ ∧
        (∀ x ∈ Metric.ball x₁ δ, (printedSoftmaxCollapseFF w s c d₀).evalToken x = 0) ∧
        (printedSoftmaxCollapseFF w s c d₀).evalToken q₂ ∈ negOrthant 2 := by
  let v : Token 2 := -onesVec 2
  have hv_neg : v ∈ negOrthant 2 := fun c ↦ by simp [v]
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have hc : v.ofLp 0 < 0 := hv_neg 0
    rw [h0] at hc; simp at hc
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let w : Token 2 := ‖v‖⁻¹ • v
  have hw_neg : w ∈ negOrthant 2 := fun c ↦ by
    simp only [w, PiLp.smul_apply, smul_eq_mul]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hv_pos) (hv_neg c)
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
  have hx₁ : onesVec 2 ∈ posOrthant 2 := fun c ↦ by simp
  exact ⟨w, onesVec 2, v, 1, hw_neg, hw_norm, hx₁, hv_neg, zero_lt_one,
    not_exists_params_printedSoftmaxCollapseFF hw_neg hw_norm hx₁ hv_neg zero_lt_one⟩

end Papers.arxiv_2502_02270

end
