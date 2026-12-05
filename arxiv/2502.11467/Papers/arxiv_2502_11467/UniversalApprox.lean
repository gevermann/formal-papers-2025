module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naoki Takeshita, Masaaki Imaizumi,
   "Approximation of Permutation Invariant Polynomials by Transformers: Efficient Construction
   in Column-Size", arXiv:2502.11467 (v1), https://arxiv.org/abs/2502.11467. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact
public import Papers.arxiv_2502_11467.RankNetworks

/-!
# Universal Approximation Theorem for Column-Symmetric Polynomials and Worked Examples

This module completes the formalization of `arXiv:2502.11467v1` (*Approximation of Permutation
Invariant Polynomials by Transformers: Efficient Construction in Column-Size* by Naoki Takeshita
and Masaaki Imaizumi), under standard Lean axioms, by composing the Transformer networks
$\mathrm{TF}_1$ and $\mathrm{TF}_2$ with a final column-wise linear combination layer to prove the
main universal approximation theorem (Theorem 1, `\label{th1}`) — including bounded hidden
dimensions (`HasBoundedHiddenDim`), at most one non-identity attention layer
(`HasAtMostOneAttnLayer`), explicit $n$-independent parameter count bounds (`paramCount`), and both
pointwise and `sSup` $L^\infty$ bounds — and verifying the concrete worked examples from
Section 3.1 (Example 1 and Example 2).

## Main declarations

- Section 8 composed monomial column-symmetric Transformer network:
  - `exists_composed_monomialColSym_transformerNetwork`
- Section 3 & Section 8 main universal approximation theorem (Theorem 1, `\label{th1}`):
  - `exists_transformer_approx_colSymmetricPoly_rescaled`
  - `exists_transformer_approx_colSymmetricPoly_le_onesMatrix`
  - `exists_transformer_approx_colSymmetricPoly`
  - `exists_transformer_approx_colSymmetricPoly_of_posSupportCoeffs`
- Section 3 $L^\infty$ supremum norm characterization and Theorem 1 `sSup` versions:
  - `sSup_abs_evalMatrixPoly_eq_onesMatrix`, `sSup_abs_evalMatrixPoly_le_one_iff`
  - `sSup_abs_evalMatrixPoly_sub_evalPadded_lt`
  - `exists_transformer_approx_colSymmetricPoly_sSup`
  - `exists_transformer_approx_colSymmetricPoly_of_posSupportCoeffs_sSup`
- Section 3.1 worked examples (Example 1 and Example 2) and intended-domain joint non-vacuity:
  - `ex1Exponents`, `ex1Poly`, `ex1NonConstPoly`, `ex1Poly_eq_one_add_ex1NonConstPoly`,
    `evalMatrixPoly_ex1Poly_ne_ex1NonConstPoly`, `isColSymmetricPoly_ex1Poly`,
    `isColSymmetricPoly_ex1NonConstPoly`, `totalDegree_ex1Poly_le`,
    `totalDegree_ex1NonConstPoly_le`, `hasNonnegCoeffs_ex1Poly`, `hasPosSupportCoeffs_ex1Poly`,
    `hasNonnegCoeffs_ex1NonConstPoly`, `hasPosSupportCoeffs_ex1NonConstPoly`,
    `evalMatrixPoly_ex1Poly_onesMatrix`, `evalMatrixPoly_ex1Poly_onesMatrix_le`,
    `evalMatrixPoly_ex1NonConstPoly_onesMatrix_le`, `ex1NonConstPoly_d2_n2_s2_eval`,
    `ex1_width_d2_s2`, `ex1_width_d2_s2_ne_sixteen`, `ex1_err_d2_n2_s2`,
    `exists_transformer_approx_ex1Poly`, `exists_transformer_approx_ex1NonConstPoly`
  - `ex2Poly`, `evalMatrixPoly_ex2Poly`, `isColSymmetricExactDegPoly_ex2Poly`,
    `hasPosSupportCoeffs_ex2Poly`, `evalMatrixPoly_ex2Poly_onesMatrix`,
    `sSup_abs_evalMatrixPoly_ex2Poly_eq_one`, `abs_evalMatrixPoly_ex2Poly_le_one`,
    `exists_transformer_approx_ex2Poly`

## Source correspondence

- Section 3 (`\label{sec3}`), Theorem 1 (`\label{th1}`), lines 233–243 of `main.tex`.
- Section 3.1, Example 1 and Example 2, lines 244–280 of `main.tex`.
- Section 8 (`\label{sec6}`), combining $\mathrm{TF}_1 \circ \mathrm{TF}_2$ and the output
  feed-forward layer to prove Theorem 1, lines 801–838 of `main.tex`.

## Formalization notes

- Section 3.1, Example 1 (`main.tex`, line 263): for $d = n = s = 2$, the paper evaluates the
  width bound $12 \cdot (2d)^s N$ as $16N$ (omitting the leading factor $12$; the exact value is
  $12 \cdot 4^2 N = 192N$, proved in `ex1_width_d2_s2` and `ex1_width_d2_s2_ne_sixteen`). In the
  same example (`main.tex`, lines 250–254), the explicit expansion of $f_1(\boldsymbol{X})$ for
  $d = n = s = 2$ lists the $14$ non-constant monomials of degree $1$ and $2$ while omitting the
  degree-$0$ constant term $1$; both $14$ and $15$ satisfy $\le \binom{6}{2} = 15 \le 25$.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_11467

open scoped BigOperators

/-! ## Section 8: Composed Monomial Column-Symmetric Transformer Network -/

/-- Composed single-head Transformer network $\mathrm{TF}_1 \circ \mathrm{TF}_2$ of width
$D \ge 12 (2d)^s N$, depth at most $(s - 1)(2L + 3) + 1 \le 2sL + 3s$, bounded hidden dimensions
($r \le D$, $m \le D$), and at most one non-identity attention layer whose $(n + 1)$-st output
column
simultaneously approximates all monomial column-symmetric polynomials
$m_{\boldsymbol{p}}(\boldsymbol{X})$ of rank $1 \le r \le s$ and total degree
$\sum_{k=1}^r |\boldsymbol{p}_k| \le s$ on $[0, 1]^{d \times n}$ within
$\frac{1}{2} 8^s N^{-L} m_{\boldsymbol{p}}(\boldsymbol{1}_{d \times n})$. -/
theorem exists_composed_monomialColSym_transformerNetwork {d n s N L D : ℕ}
    (hd : 0 < d) (hs : 0 < s) (hN : 0 < N) (hL : 0 < L)
    (hD : 12 * (2 * d) ^ s * N ≤ D) :
    ∃ (tf₁₂ : TransformerNetwork D)
      (tupleRow : ∀ r : ℕ, (Fin r → Fin d → ℕ) → Fin D),
      tf₁₂.width = D ∧
      tf₁₂.depth ≤ (s - 1) * (2 * L + 3) + 1 ∧
      tf₁₂.depth ≤ 2 * s * L + 3 * s ∧
      tf₁₂.IsSingleHead ∧
      tf₁₂.HasBoundedHiddenDim ∧
      tf₁₂.HasAtMostOneAttnLayer ∧
      ∀ (X : Matrix (Fin d) (Fin n) ℝ), InUnitCube X →
        ∀ r ∈ Finset.Icc 1 s, ∀ p ∈ rankedMultiIndexTuples d s r,
          matrixCol (tf₁₂.eval (padMatrix D X)) (Fin.last n) (tupleRow r p) =
            approxMonomialColSym N L X p ∧
          |approxMonomialColSym N L X p - monomialColSym p X| ≤
            ((8 : ℝ) ^ s / 2) * ((N : ℝ) ^ L)⁻¹ * monomialColSym p (onesMatrix d n) := by
  have hs_le_pow : s ≤ 2 ^ s := Nat.lt_two_pow_self.le
  have hD₁ : 12 * s * d ^ s * N ≤ D := by
    have hmul : 12 * s * d ^ s * N ≤ 12 * (2 * d) ^ s * N := by
      calc
        12 * s * d ^ s * N = (12 * N) * (s * d ^ s) := by ring
        _ ≤ (12 * N) * (2 ^ s * d ^ s) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hs_le_pow)
        _ = 12 * (2 * d) ^ s * N := by rw [← mul_pow]; ring
    exact le_trans hmul hD
  obtain ⟨tf₁, rowIdx₁, _, _, hDep₁, hSingle₁, hDim₁, hAttn₁, hNonImg₁, hEval₁⟩ :=
    exists_rankOne_monomialColSym_transformerNetwork (n := n) hd hs hN hL hD₁
  obtain ⟨tf₂, tupleRow, _, _, hDep₂, hPure₂, hSingle₂, hDim₂, hAttn₂, hEval₂⟩ :=
    exists_higherRank_monomialColSym_transformerNetwork (n := n) hd hN hL hD rowIdx₁
  let tf₁₂ : TransformerNetwork D := tf₁.comp tf₂
  have hDep₁₂ : tf₁₂.depth ≤ (s - 1) * (2 * L + 3) + 1 := by
    rw [TransformerNetwork.comp_depth]
    have hsum :
        ((s - 1) * (L + 1) + 1) + (s - 1) * (L + 2) = (s - 1) * (2 * L + 3) + 1 := by ring
    omega
  have hDep_main : tf₁₂.depth ≤ 2 * s * L + 3 * s := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hs
    have hbound : m * (2 * L + 3) + 1 ≤ 2 * (m + 1) * L + 3 * (m + 1) := by
      have : 2 * (m + 1) * L + 3 * (m + 1) = m * (2 * L + 3) + (2 * L + 3) := by ring
      omega
    simpa using le_trans hDep₁₂ hbound
  refine ⟨tf₁₂, tupleRow, TransformerNetwork.width_def _, hDep₁₂, hDep_main,
    hSingle₁.comp hSingle₂, hDim₁.comp hDim₂, hAttn₁.comp_isPureFF hPure₂, ?_⟩
  intro X hX r hr p hp
  have hcol :
      matrixCol (tf₁₂.eval (padMatrix D X)) (Fin.last n) =
        tf₂.evalCol (matrixCol (tf₁.eval (padMatrix D X)) (Fin.last n)) := by
    rw [TransformerNetwork.comp_eval, TransformerNetwork.matrixCol_eval_of_isPureFF hPure₂]
  have hu₁ : ∀ q ∈ boundedMultiIndices d s,
      matrixCol (tf₁.eval (padMatrix D X)) (Fin.last n) (rowIdx₁ q) =
        approxMonomialColSymRankOne N L X q :=
    fun q hq ↦ (hEval₁ X hX q hq).1
  have huNonImg : ∀ i : Fin D, i ∉ (boundedMultiIndices d s).image rowIdx₁ →
      matrixCol (tf₁.eval (padMatrix D X)) (Fin.last n) i = 0 :=
    fun i hi ↦ hNonImg₁ X i hi
  have hEval₂_rp := (hEval₂ X hX _ hu₁ huNonImg r hr p hp).1
  rw [hcol, hEval₂_rp]
  refine ⟨rfl, ?_⟩
  rw [Finset.mem_Icc] at hr
  rw [mem_rankedMultiIndexTuples_iff] at hp
  exact abs_approxMonomialColSym_sub_le_half_eight_pow hN hL hr.1 hr.2 p hp.1 hp.2 hX

/-! ## Section 8: Final Feed-Forward Output Layer and Theorem 1 -/

/-- Pure-feed-forward layer of width $D$ that overwrites coordinate $0$ of any column vector
$v \in \mathbb{R}^D$ with $c_0 + \sum_{l=0}^{D-1} w_l v_l$. -/
private def outputSumFF (D : ℕ) (c₀ : ℝ) (w : Fin D → ℝ) : FeedForwardLayer D where
  r := 4
  W1 := fun q l ↦
    if q = 0 then (if l.1 = 0 then 1 else 0)
    else if q = 1 then (if l.1 = 0 then -1 else 0)
    else if q = 2 then w l
    else -w l
  W2 := fun i q ↦
    if i.1 = 0 then
      if q = 0 then -1 else if q = 1 then 1 else if q = 2 then 1 else -1
    else 0
  b1 := fun q ↦ if q = 2 then c₀ else if q = 3 then -c₀ else 0
  b2 := 0

private theorem relu_sub_relu_neg_val (g : ℝ) : relu g - relu (-g) = g := by
  rcases le_total 0 g with hg | hg
  · rw [relu_of_nonneg hg, relu_of_nonpos (by linarith), sub_zero]
  · rw [relu_of_nonpos hg, relu_of_nonneg (by linarith), zero_sub, neg_neg]

private theorem outputSumFF_evalCol_zero {D : ℕ} (hD : 0 < D) (c₀ : ℝ) (w : Fin D → ℝ)
    (v : Fin D → ℝ) :
    (outputSumFF D c₀ w).evalCol v ⟨0, hD⟩ = c₀ + ∑ l : Fin D, w l * v l := by
  dsimp only [outputSumFF]
  rw [FeedForwardLayer.evalCol_def]
  simp only [Pi.add_apply, Pi.zero_apply, add_zero, Matrix.mulVec, dotProduct, vecRelu_apply,
    Fin.sum_univ_four]
  have h02 : (0 : Fin 4) ≠ 2 := by decide
  have h03 : (0 : Fin 4) ≠ 3 := by decide
  have h10 : (1 : Fin 4) ≠ 0 := by decide
  have h12 : (1 : Fin 4) ≠ 2 := by decide
  have h13 : (1 : Fin 4) ≠ 3 := by decide
  have h20 : (2 : Fin 4) ≠ 0 := by decide
  have h21 : (2 : Fin 4) ≠ 1 := by decide
  have h30 : (3 : Fin 4) ≠ 0 := by decide
  have h31 : (3 : Fin 4) ≠ 1 := by decide
  have h32 : (3 : Fin 4) ≠ 2 := by decide
  simp only [↓reduceIte, h02, h03, h10, h12, h13, h20, h21, h30, h31, h32,
    ite_mul, one_mul, neg_mul, zero_mul, add_zero, Finset.sum_neg_distrib]
  let idx₀ : Fin D := ⟨0, hD⟩
  have hsum0 : (∑ l : Fin D, if l.1 = 0 then v l else 0) = v idx₀ := by
    rw [Finset.sum_eq_single idx₀]
    · simp [idx₀]
    · intro l _ hne
      have hl0 : l.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
      simp [hl0]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ idx₀))
  have hsum1 : (∑ l : Fin D, if l.1 = 0 then -v l else 0) = -v idx₀ := by
    rw [Finset.sum_eq_single idx₀]
    · simp [idx₀]
    · intro l _ hne
      have hl0 : l.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
      simp [hl0]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ idx₀))
  rw [hsum0, hsum1]
  have hcancel : v idx₀ - relu (v idx₀) + relu (-v idx₀) = 0 := by
    linarith [relu_sub_relu_neg_val (v idx₀)]
  have hlin :
      relu ((∑ l : Fin D, w l * v l) + c₀) - relu (-(∑ l : Fin D, w l * v l) + -c₀) =
        c₀ + ∑ l : Fin D, w l * v l := by
    have hneg : -(∑ l : Fin D, w l * v l) + -c₀ = -((∑ l : Fin D, w l * v l) + c₀) := by ring
    rw [hneg, relu_sub_relu_neg_val]
    ring
  change v idx₀ + (-relu (v idx₀) + relu (-v idx₀) +
      relu ((∑ l : Fin D, w l * v l) + c₀) + -relu (-(∑ l : Fin D, w l * v l) + -c₀)) =
    c₀ + ∑ l : Fin D, w l * v l
  linarith

/-- Rescaled universal approximation theorem for any column-symmetric polynomial $P$ of degree at
most $s$ with non-negative coefficients: there exists a single-head Transformer network
$\mathrm{TF}$ of width $12 \cdot (2d)^s N$, depth at most $2sL + 3s$, bounded hidden dimensions,
at most one non-identity attention layer, and column-size-independent parameter count approximating
$P$ on $[0, 1]^{d \times n}$ within $\frac{1}{2} 8^s N^{-L} P(\boldsymbol{1}_{d \times n})$. -/
theorem exists_transformer_approx_colSymmetricPoly_rescaled {d n s N L : ℕ}
    (hd : 0 < d) (hs : 0 < s) (hN : 0 < N) (hL : 0 < L)
    (P : MvPolynomial (Fin d × Fin n) ℝ)
    (hSym : IsColSymmetricPoly P) (hDeg : P.totalDegree ≤ s)
    (hCoeff : HasNonnegCoeffs P) :
    ∃ tf : TransformerNetwork (12 * (2 * d) ^ s * N),
      tf.width = 12 * (2 * d) ^ s * N ∧
      tf.depth ≤ 2 * s * L + 3 * s ∧
      tf.IsSingleHead ∧
      tf.HasBoundedHiddenDim ∧
      tf.HasAtMostOneAttnLayer ∧
      tf.paramCount ≤
        (2 * s * L + 3 * s) *
          (6 * (12 * (2 * d) ^ s * N) ^ 2 + 2 * (12 * (2 * d) ^ s * N)) ∧
      ∀ (X : Matrix (Fin d) (Fin n) ℝ), InUnitCube X →
        |evalMatrixPoly P X - tf.evalPadded X| ≤
          ((8 : ℝ) ^ s / 2) * ((N : ℝ) ^ L)⁻¹ * evalMatrixPoly P (onesMatrix d n) := by
  classical
  let D : ℕ := 12 * (2 * d) ^ s * N
  have hpow_pos : 0 < (2 * d) ^ s := Nat.pow_pos (by omega)
  have hD_pos : 0 < D := by dsimp [D]; positivity
  obtain ⟨tf₁₂, tupleRow, _, hDep₁₂, _, hSingle₁₂, hDim₁₂, hAttn₁₂, hEval₁₂⟩ :=
    exists_composed_monomialColSym_transformerNetwork (D := D) (n := n) hd hs hN hL le_rfl
  obtain ⟨c₀, ι, _, r, c, p, hc₀, hc, hr_bounds, hp_deg, hp_sum, hExpand⟩ :=
    exists_nonneg_expansion_monomialColSym P hSym hDeg hCoeff
  let w : Fin D → ℝ := fun l ↦ ∑ i : ι, if tupleRow (r i) (p i) = l then c i else 0
  let tfOut : TransformerNetwork D :=
    { blocks := [TransformerBlock.ofFF (outputSumFF D c₀ w)] }
  have hPureOut : tfOut.IsPureFF := by
    rw [TransformerNetwork.isPureFF_def]
    intro tb htb
    simp only [tfOut, List.mem_singleton] at htb
    subst htb
    exact TransformerBlock.ofFF_attn _
  have hDimOut : tfOut.HasBoundedHiddenDim := by
    rw [TransformerNetwork.hasBoundedHiddenDim_def]
    intro tb htb
    simp only [tfOut, List.mem_singleton] at htb
    subst htb
    simp only [TransformerBlock.ofFF_ff, TransformerBlock.ofFF_attn]
    have h4_le_D : 4 ≤ D := by
      have hmul : 12 * 1 * 1 ≤ 12 * (2 * d) ^ s * N :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 12 hpow_pos) hN
      change 4 ≤ 12 * (2 * d) ^ s * N
      omega
    exact ⟨h4_le_D, AttentionLayer.id_m_le D⟩
  let tf : TransformerNetwork D := tf₁₂.comp tfOut
  have hDep_tf : tf.depth ≤ 2 * s * L + 3 * s := by
    rw [TransformerNetwork.comp_depth, TransformerNetwork.depth_def tfOut]
    dsimp [tfOut]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hs
    have h1 : m * (2 * L + 3) + 1 + 1 ≤ 2 * (m + 1) * L + 3 * (m + 1) := by
      have : 2 * (m + 1) * L + 3 * (m + 1) = m * (2 * L + 3) + (2 * L + 3) := by ring
      omega
    exact le_trans (Nat.add_le_add_right hDep₁₂ 1) h1
  have hSingle_tf : tf.IsSingleHead := hSingle₁₂.comp hPureOut.isSingleHead
  have hDim_tf : tf.HasBoundedHiddenDim := hDim₁₂.comp hDimOut
  have hAttn_tf : tf.HasAtMostOneAttnLayer := hAttn₁₂.comp_isPureFF hPureOut
  have hParam_tf :
      tf.paramCount ≤ (2 * s * L + 3 * s) * (6 * D ^ 2 + 2 * D) :=
    le_trans (TransformerNetwork.paramCount_le_of_hasBoundedHiddenDim hSingle_tf hDim_tf)
      (Nat.mul_le_mul_right _ hDep_tf)
  refine ⟨tf, TransformerNetwork.width_def _, hDep_tf, hSingle_tf, hDim_tf, hAttn_tf,
    hParam_tf, ?_⟩
  intro X hX
  have heval_eq :
      tf.evalPadded X = c₀ + ∑ i : ι, c i * approxMonomialColSym N L X (p i) := by
    rw [TransformerNetwork.evalPadded_eq tf X hD_pos, TransformerNetwork.comp_eval,
      ← matrixCol_apply (tfOut.eval (tf₁₂.eval (padMatrix D X))) (Fin.last n) ⟨0, hD_pos⟩,
      TransformerNetwork.matrixCol_eval_of_isPureFF hPureOut]
    simp only [tfOut, TransformerNetwork.evalCol_cons, TransformerNetwork.evalCol_nil,
      TransformerBlock.ofFF_ff]
    rw [outputSumFF_evalCol_zero hD_pos]
    congr 1
    let v := matrixCol (tf₁₂.eval (padMatrix D X)) (Fin.last n)
    have hswap :
        (∑ l : Fin D, w l * v l) = ∑ i : ι, c i * v (tupleRow (r i) (p i)) := by
      calc
        (∑ l : Fin D, w l * v l)
            = ∑ l : Fin D, ∑ i : ι,
                (if tupleRow (r i) (p i) = l then c i * v l else 0) := by
              refine Finset.sum_congr rfl (fun l _ ↦ ?_)
              dsimp [w]
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl (fun i _ ↦ ?_)
              split_ifs <;> ring
        _ = ∑ i : ι, ∑ l : Fin D,
              (if tupleRow (r i) (p i) = l then c i * v l else 0) := Finset.sum_comm
        _ = ∑ i : ι, c i * v (tupleRow (r i) (p i)) := by
              refine Finset.sum_congr rfl (fun i _ ↦ by simp)
    rw [hswap]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    have hr_mem : r i ∈ Finset.Icc 1 s :=
      Finset.mem_Icc.mpr ⟨(hr_bounds i).1, (hr_bounds i).2.1⟩
    have hp_mem : p i ∈ rankedMultiIndexTuples d s (r i) :=
      mem_rankedMultiIndexTuples_iff.mpr ⟨hp_deg i, hp_sum i⟩
    dsimp [v]
    rw [(hEval₁₂ X hX (r i) hr_mem (p i) hp_mem).1]
  rw [hExpand X, heval_eq]
  have hdiff :
      (c₀ + ∑ i : ι, c i * monomialColSym (p i) X) -
        (c₀ + ∑ i : ι, c i * approxMonomialColSym N L X (p i)) =
      ∑ i : ι, c i * (monomialColSym (p i) X - approxMonomialColSym N L X (p i)) := by
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ ↦ by ring)
  rw [hdiff]
  have hones_eq :
      evalMatrixPoly P (onesMatrix d n) =
        c₀ + ∑ i : ι, c i * monomialColSym (p i) (onesMatrix d n) :=
    hExpand (onesMatrix d n)
  have h8_nonneg : (0 : ℝ) ≤ ((8 : ℝ) ^ s / 2) * ((N : ℝ) ^ L)⁻¹ := by positivity
  calc
    |∑ i : ι, c i * (monomialColSym (p i) X - approxMonomialColSym N L X (p i))|
        ≤ ∑ i : ι, |c i * (monomialColSym (p i) X - approxMonomialColSym N L X (p i))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : ι, c i * |approxMonomialColSym N L X (p i) - monomialColSym (p i) X| := by
          refine Finset.sum_congr rfl (fun i _ ↦ ?_)
          rw [abs_mul, abs_of_nonneg (hc i), abs_sub_comm]
    _ ≤ ∑ i : ι,
          c i * (((8 : ℝ) ^ s / 2) * ((N : ℝ) ^ L)⁻¹ * monomialColSym (p i) (onesMatrix d n)) := by
          refine Finset.sum_le_sum (fun i _ ↦ ?_)
          have hr_mem : r i ∈ Finset.Icc 1 s :=
            Finset.mem_Icc.mpr ⟨(hr_bounds i).1, (hr_bounds i).2.1⟩
          have hp_mem : p i ∈ rankedMultiIndexTuples d s (r i) :=
            mem_rankedMultiIndexTuples_iff.mpr ⟨hp_deg i, hp_sum i⟩
          exact mul_le_mul_of_nonneg_left
            (hEval₁₂ X hX (r i) hr_mem (p i) hp_mem).2 (hc i)
    _ = ((8 : ℝ) ^ s / 2) * ((N : ℝ) ^ L)⁻¹ *
          (∑ i : ι, c i * monomialColSym (p i) (onesMatrix d n)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ ↦ by ring)
    _ ≤ ((8 : ℝ) ^ s / 2) * ((N : ℝ) ^ L)⁻¹ * evalMatrixPoly P (onesMatrix d n) := by
          rw [hones_eq]
          exact mul_le_mul_of_nonneg_left (by linarith) h8_nonneg

/-- Universal approximation theorem for column-symmetric polynomials $P$ of degree at most $s$
with non-negative coefficients satisfying $P(\boldsymbol{1}_{d \times n}) \le 1$: for any
$N, L \ge 1$, there exists a single-head Transformer network $\mathrm{TF}$ of width
$12 \cdot (2d)^s N$, depth at most $2sL + 3s$, bounded hidden dimensions, at most one non-identity
attention layer, and $n$-independent parameter count such that
$|P(\boldsymbol{X}) - \mathrm{TF}(\boldsymbol{X})| < 8^s N^{-L}$ for all
$\boldsymbol{X} \in [0, 1]^{d \times n}$. -/
theorem exists_transformer_approx_colSymmetricPoly_le_onesMatrix {d n s N L : ℕ}
    (hd : 0 < d) (hs : 0 < s) (hN : 0 < N) (hL : 0 < L)
    (P : MvPolynomial (Fin d × Fin n) ℝ)
    (hSym : IsColSymmetricPoly P) (hDeg : P.totalDegree ≤ s)
    (hCoeff : HasNonnegCoeffs P) (hNorm : evalMatrixPoly P (onesMatrix d n) ≤ 1) :
    ∃ tf : TransformerNetwork (12 * (2 * d) ^ s * N),
      tf.width = 12 * (2 * d) ^ s * N ∧
      tf.depth ≤ 2 * s * L + 3 * s ∧
      tf.IsSingleHead ∧
      tf.HasBoundedHiddenDim ∧
      tf.HasAtMostOneAttnLayer ∧
      tf.paramCount ≤
        (2 * s * L + 3 * s) *
          (6 * (12 * (2 * d) ^ s * N) ^ 2 + 2 * (12 * (2 * d) ^ s * N)) ∧
      ∀ (X : Matrix (Fin d) (Fin n) ℝ), InUnitCube X →
        |evalMatrixPoly P X - tf.evalPadded X| < (8 : ℝ) ^ s * ((N : ℝ) ^ L)⁻¹ := by
  obtain ⟨tf, hW, hDep, hSingle, hDim, hAttn, hParam, hBound⟩ :=
    exists_transformer_approx_colSymmetricPoly_rescaled hd hs hN hL P hSym hDeg hCoeff
  refine ⟨tf, hW, hDep, hSingle, hDim, hAttn, hParam, fun X hX ↦ ?_⟩
  have hpos : (0 : ℝ) < (8 : ℝ) ^ s * ((N : ℝ) ^ L)⁻¹ := by positivity
  have hhalf_nonneg : (0 : ℝ) ≤ ((8 : ℝ) ^ s / 2) * ((N : ℝ) ^ L)⁻¹ := by positivity
  calc
    |evalMatrixPoly P X - tf.evalPadded X|
        ≤ ((8 : ℝ) ^ s / 2) * ((N : ℝ) ^ L)⁻¹ * evalMatrixPoly P (onesMatrix d n) := hBound X hX
    _ ≤ ((8 : ℝ) ^ s / 2) * ((N : ℝ) ^ L)⁻¹ * 1 := mul_le_mul_of_nonneg_left hNorm hhalf_nonneg
    _ < (8 : ℝ) ^ s * ((N : ℝ) ^ L)⁻¹ := by linarith

/-- Main universal approximation theorem (Theorem 1, `\label{th1}`): for any column-symmetric
polynomial $P$ of degree at most $s$ with non-negative coefficients satisfying
$\max_{\boldsymbol{X} \in [0, 1]^{d \times n}} |P(\boldsymbol{X})| \le 1$, and any
$N, L \ge 1$, there exists a single-head Transformer network $\mathrm{TF}$ of width
$12 \cdot (2d)^s N$, depth at most $2sL + 3s$, bounded hidden dimensions, at most one non-identity
attention layer, and $n$-independent parameter count such that
$|P(\boldsymbol{X}) - \mathrm{TF}(\boldsymbol{X})| < 8^s N^{-L}$ for all
$\boldsymbol{X} \in [0, 1]^{d \times n}$. -/
theorem exists_transformer_approx_colSymmetricPoly {d n s N L : ℕ}
    (hd : 0 < d) (hs : 0 < s) (hN : 0 < N) (hL : 0 < L)
    (P : MvPolynomial (Fin d × Fin n) ℝ)
    (hSym : IsColSymmetricPoly P) (hDeg : P.totalDegree ≤ s)
    (hCoeff : HasNonnegCoeffs P)
    (hNorm : ∀ X : Matrix (Fin d) (Fin n) ℝ, InUnitCube X → |evalMatrixPoly P X| ≤ 1) :
    ∃ tf : TransformerNetwork (12 * (2 * d) ^ s * N),
      tf.width = 12 * (2 * d) ^ s * N ∧
      tf.depth ≤ 2 * s * L + 3 * s ∧
      tf.IsSingleHead ∧
      tf.HasBoundedHiddenDim ∧
      tf.HasAtMostOneAttnLayer ∧
      tf.paramCount ≤
        (2 * s * L + 3 * s) *
          (6 * (12 * (2 * d) ^ s * N) ^ 2 + 2 * (12 * (2 * d) ^ s * N)) ∧
      ∀ (X : Matrix (Fin d) (Fin n) ℝ), InUnitCube X →
        |evalMatrixPoly P X - tf.evalPadded X| < (8 : ℝ) ^ s * ((N : ℝ) ^ L)⁻¹ := by
  have hOnes : evalMatrixPoly P (onesMatrix d n) ≤ 1 := by
    have h1 := hNorm (onesMatrix d n) (onesMatrix_inUnitCube d n)
    have h2 : 0 ≤ evalMatrixPoly P (onesMatrix d n) :=
      evalMatrixPoly_nonneg_of_inUnitCube hCoeff (onesMatrix_inUnitCube d n)
    rwa [abs_of_nonneg h2] at h1
  exact exists_transformer_approx_colSymmetricPoly_le_onesMatrix
    hd hs hN hL P hSym hDeg hCoeff hOnes

/-- Main universal approximation theorem (Theorem 1, `\label{th1}`) stated with exact degree $s$
and strictly positive support coefficients (`HasPosSupportCoeffs`). -/
theorem exists_transformer_approx_colSymmetricPoly_of_posSupportCoeffs {d n s N L : ℕ}
    (hd : 0 < d) (hs : 0 < s) (hN : 0 < N) (hL : 0 < L)
    (P : MvPolynomial (Fin d × Fin n) ℝ)
    (hDegSym : IsColSymmetricExactDegPoly s P)
    (hPos : HasPosSupportCoeffs P)
    (hNorm : ∀ X : Matrix (Fin d) (Fin n) ℝ, InUnitCube X → |evalMatrixPoly P X| ≤ 1) :
    ∃ tf : TransformerNetwork (12 * (2 * d) ^ s * N),
      tf.width = 12 * (2 * d) ^ s * N ∧
      tf.depth ≤ 2 * s * L + 3 * s ∧
      tf.IsSingleHead ∧
      tf.HasBoundedHiddenDim ∧
      tf.HasAtMostOneAttnLayer ∧
      tf.paramCount ≤
        (2 * s * L + 3 * s) *
          (6 * (12 * (2 * d) ^ s * N) ^ 2 + 2 * (12 * (2 * d) ^ s * N)) ∧
      ∀ (X : Matrix (Fin d) (Fin n) ℝ), InUnitCube X →
        |evalMatrixPoly P X - tf.evalPadded X| < (8 : ℝ) ^ s * ((N : ℝ) ^ L)⁻¹ := by
  rw [isColSymmetricExactDegPoly_def] at hDegSym
  exact exists_transformer_approx_colSymmetricPoly hd hs hN hL P hDegSym.1 (le_of_eq hDegSym.2)
    ((hasNonnegCoeffs_iff_hasPosSupportCoeffs P).mpr hPos) hNorm

/-! ## Section 3: Supremum $L^\infty$ Norm Characterization and Theorem 1 -/

private theorem continuous_evalMatrixPoly {d n : ℕ} (P : MvPolynomial (Fin d × Fin n) ℝ) :
    Continuous (fun X : Matrix (Fin d) (Fin n) ℝ ↦ evalMatrixPoly P X) := by
  have heq : (fun X : Matrix (Fin d) (Fin n) ℝ ↦ evalMatrixPoly P X) =
      fun X ↦ ∑ e ∈ P.support, P.coeff e * ∏ ij ∈ e.support, (X ij.1 ij.2) ^ (e ij) := by
    ext X
    rw [evalMatrixPoly_def, MvPolynomial.eval_eq]
  rw [heq]
  refine continuous_finsetSum _ (fun e _ ↦ continuous_const.mul ?_)
  exact continuous_finsetProd _ (fun ij _ ↦ (continuous_id.matrix_elem ij.1 ij.2).pow (e ij))

private theorem continuous_padMatrix {d n D : ℕ} :
    Continuous (fun X : Matrix (Fin d) (Fin n) ℝ ↦ padMatrix D X) := by
  refine continuous_matrix (fun i j ↦ ?_)
  refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · simp_rw [padMatrix_last_col]
    exact continuous_const
  · by_cases hi : i.1 < d
    · have heq : (fun X : Matrix (Fin d) (Fin n) ℝ ↦ padMatrix D X i j'.castSucc) =
          fun X ↦ X ⟨i.1, hi⟩ j' := by
        ext X
        rw [← matrixCol_apply (padMatrix D X) j'.castSucc i, matrixCol_padMatrix_castSucc,
          padVec_apply_lt D _ i hi, matrixCol_apply]
      rw [heq]
      exact continuous_id.matrix_elem (⟨i.1, hi⟩ : Fin d) j'
    · have hge : d ≤ i.1 := Nat.not_lt.mp hi
      have heq : (fun X : Matrix (Fin d) (Fin n) ℝ ↦ padMatrix D X i j'.castSucc) =
          fun _ ↦ 0 := by
        ext X
        rw [← matrixCol_apply (padMatrix D X) j'.castSucc i, matrixCol_padMatrix_castSucc,
          padVec_apply_ge D _ i hge]
      rw [heq]
      exact continuous_const

private theorem continuous_colSoftmax {m : ℕ} :
    Continuous (fun A : Matrix (Fin m) (Fin m) ℝ ↦ colSoftmax A) := by
  refine continuous_matrix (fun j i ↦ ?_)
  simp_rw [colSoftmax_apply]
  have hden_pos : ∀ A : Matrix (Fin m) (Fin m) ℝ, 0 < ∑ l : Fin m, Real.exp (-A l i) :=
    fun A ↦ Finset.sum_pos (fun l _ ↦ Real.exp_pos _) ⟨j, Finset.mem_univ j⟩
  have hnum : Continuous (fun A : Matrix (Fin m) (Fin m) ℝ ↦ Real.exp (-A j i)) :=
    Real.continuous_exp.comp (continuous_id.matrix_elem j i).neg
  have hden : Continuous (fun A : Matrix (Fin m) (Fin m) ℝ ↦ ∑ l : Fin m, Real.exp (-A l i)) :=
    continuous_finsetSum _
      (fun l _ ↦ Real.continuous_exp.comp (continuous_id.matrix_elem l i).neg)
  exact hnum.div hden (fun A ↦ ne_of_gt (hden_pos A))

private theorem continuous_attentionHead_eval {d m n : ℕ} (head : AttentionHead d m) :
    Continuous (fun X : Matrix (Fin d) (Fin n) ℝ ↦ head.eval X) := by
  have hWK : Continuous (fun X : Matrix (Fin d) (Fin n) ℝ ↦ head.WK * X) :=
    continuous_const.matrix_mul continuous_id
  have hWQ : Continuous (fun X : Matrix (Fin d) (Fin n) ℝ ↦ head.WQ * X) :=
    continuous_const.matrix_mul continuous_id
  have hGram : Continuous
      (fun X : Matrix (Fin d) (Fin n) ℝ ↦ (head.WK * X).transpose * (head.WQ * X)) :=
    hWK.matrix_transpose.matrix_mul hWQ
  have hSoft : Continuous
      (fun X : Matrix (Fin d) (Fin n) ℝ ↦ colSoftmax ((head.WK * X).transpose * (head.WQ * X))) :=
    continuous_colSoftmax.comp hGram
  have hVal : Continuous (fun X : Matrix (Fin d) (Fin n) ℝ ↦ head.WO * head.WV * X) :=
    continuous_const.matrix_mul continuous_id
  have heq : (fun X : Matrix (Fin d) (Fin n) ℝ ↦ head.eval X) =
      fun X ↦ head.WO * head.WV * X * colSoftmax ((head.WK * X).transpose * (head.WQ * X)) := by
    ext X
    rw [AttentionHead.eval_def]
  rw [heq]
  exact hVal.matrix_mul hSoft

private theorem continuous_attentionLayer_eval {d n : ℕ} (attn : AttentionLayer d) :
    Continuous (fun X : Matrix (Fin d) (Fin n) ℝ ↦ attn.eval X) := by
  have heq : (fun X : Matrix (Fin d) (Fin n) ℝ ↦ attn.eval X) =
      fun X ↦ X + ∑ i : Fin attn.h, (attn.heads i).eval X := by
    ext X
    rw [AttentionLayer.eval_def]
  rw [heq]
  exact continuous_id.add
    (continuous_finsetSum _ (fun i _ ↦ continuous_attentionHead_eval (attn.heads i)))

private theorem continuous_matRelu {d n : ℕ} :
    Continuous (fun X : Matrix (Fin d) (Fin n) ℝ ↦ matRelu X) := by
  have heq : (fun X : Matrix (Fin d) (Fin n) ℝ ↦ matRelu X) =
      fun X i j ↦ max 0 (X i j) := by
    ext X i j
    rw [matRelu_apply, relu_def]
  rw [heq]
  exact continuous_matrix (fun i j ↦ continuous_const.max (continuous_id.matrix_elem i j))

private theorem continuous_feedForwardLayer_eval {d n : ℕ} (ff : FeedForwardLayer d) :
    Continuous (fun X : Matrix (Fin d) (Fin n) ℝ ↦ ff.eval X) := by
  have heq : (fun X : Matrix (Fin d) (Fin n) ℝ ↦ ff.eval X) =
      fun X ↦ X + ff.W2 * matRelu (ff.W1 * X + biasMatrix ff.b1) + biasMatrix ff.b2 := by
    ext X
    rw [FeedForwardLayer.eval_def]
  rw [heq]
  have hLin : Continuous (fun X : Matrix (Fin d) (Fin n) ℝ ↦ ff.W1 * X + biasMatrix ff.b1) :=
    (continuous_const.matrix_mul continuous_id).add continuous_const
  have hAct : Continuous
      (fun X : Matrix (Fin d) (Fin n) ℝ ↦ ff.W2 * matRelu (ff.W1 * X + biasMatrix ff.b1)) :=
    continuous_const.matrix_mul (continuous_matRelu.comp hLin)
  exact (continuous_id.add hAct).add continuous_const

private theorem continuous_transformerBlock_eval {d n : ℕ} (tb : TransformerBlock d) :
    Continuous (fun X : Matrix (Fin d) (Fin n) ℝ ↦ tb.eval X) := by
  have heq : (fun X : Matrix (Fin d) (Fin n) ℝ ↦ tb.eval X) =
      fun X ↦ tb.ff.eval (tb.attn.eval X) := by
    ext X
    rw [TransformerBlock.eval_def]
  rw [heq]
  exact (continuous_feedForwardLayer_eval tb.ff).comp (continuous_attentionLayer_eval tb.attn)

private theorem continuous_foldl_transformerBlock {d n : ℕ} (bs : List (TransformerBlock d))
    {α : Type*} [TopologicalSpace α] {f : α → Matrix (Fin d) (Fin n) ℝ} (hf : Continuous f) :
    Continuous (fun x ↦ bs.foldl (fun Y tb ↦ tb.eval Y) (f x)) := by
  induction bs generalizing f with
  | nil => exact hf
  | cons tb tbs ih =>
    simp only [List.foldl_cons]
    exact ih ((continuous_transformerBlock_eval tb).comp hf)

private theorem continuous_evalPadded {D d n : ℕ} (tf : TransformerNetwork D) (hD : 0 < D) :
    Continuous (fun X : Matrix (Fin d) (Fin n) ℝ ↦ tf.evalPadded X) := by
  have heq : (fun X : Matrix (Fin d) (Fin n) ℝ ↦ tf.evalPadded X) =
      fun X ↦
        (tf.blocks.foldl (fun Y tb ↦ tb.eval Y) (padMatrix D X)) ⟨0, hD⟩ (Fin.last n) := by
    ext X
    rw [TransformerNetwork.evalPadded_eq tf X hD, TransformerNetwork.eval_def]
  rw [heq]
  exact (continuous_foldl_transformerBlock tf.blocks continuous_padMatrix).matrix_elem
    ⟨0, hD⟩ (Fin.last n)

private theorem isCompact_inUnitCube (d n : ℕ) :
    IsCompact { X : Matrix (Fin d) (Fin n) ℝ | InUnitCube X } := by
  have hEq : { X : Matrix (Fin d) (Fin n) ℝ | InUnitCube X } = (Set.Icc (0 : ℝ) 1).matrix := by
    ext X
    simp only [Set.mem_ofPred_eq, inUnitCube_def, Set.mem_matrix, Set.mem_Icc]
  rw [hEq]
  exact isCompact_Icc.matrix

/-- For any matrix polynomial $P$ with non-negative coefficients, its $L^\infty$ supremum norm
over $[0, 1]^{d \times n}$ equals $P(\boldsymbol{1}_{d \times n})$ (Section 3, line 242). -/
theorem sSup_abs_evalMatrixPoly_eq_onesMatrix {d n : ℕ}
    {P : MvPolynomial (Fin d × Fin n) ℝ} (hCoeff : HasNonnegCoeffs P) :
    sSup { r : ℝ | ∃ X : Matrix (Fin d) (Fin n) ℝ, InUnitCube X ∧ r = |evalMatrixPoly P X| } =
      evalMatrixPoly P (onesMatrix d n) := by
  have hNonneg : 0 ≤ evalMatrixPoly P (onesMatrix d n) :=
    evalMatrixPoly_nonneg_of_inUnitCube hCoeff (onesMatrix_inUnitCube d n)
  have hMem :
      evalMatrixPoly P (onesMatrix d n) ∈
        { r : ℝ | ∃ X : Matrix (Fin d) (Fin n) ℝ, InUnitCube X ∧ r = |evalMatrixPoly P X| } :=
    ⟨onesMatrix d n, onesMatrix_inUnitCube d n, (abs_of_nonneg hNonneg).symm⟩
  have hBdd :
      BddAbove
        { r : ℝ | ∃ X : Matrix (Fin d) (Fin n) ℝ, InUnitCube X ∧ r = |evalMatrixPoly P X| } := by
    refine ⟨evalMatrixPoly P (onesMatrix d n), ?_⟩
    rintro r ⟨X, hX, rfl⟩
    exact abs_evalMatrixPoly_le_onesMatrix_of_inUnitCube hCoeff hX
  apply le_antisymm
  · refine csSup_le ⟨evalMatrixPoly P (onesMatrix d n), hMem⟩ ?_
    rintro r ⟨X, hX, rfl⟩
    exact abs_evalMatrixPoly_le_onesMatrix_of_inUnitCube hCoeff hX
  · exact le_csSup hBdd hMem

/-- Equivalence between the $L^\infty$ supremum bound on $[0, 1]^{d \times n}$ and the pointwise
bound for matrix polynomials with non-negative coefficients. -/
theorem sSup_abs_evalMatrixPoly_le_one_iff {d n : ℕ}
    {P : MvPolynomial (Fin d × Fin n) ℝ} (hCoeff : HasNonnegCoeffs P) :
    sSup { r : ℝ | ∃ X : Matrix (Fin d) (Fin n) ℝ, InUnitCube X ∧ r = |evalMatrixPoly P X| } ≤
        1 ↔
      ∀ X : Matrix (Fin d) (Fin n) ℝ, InUnitCube X → |evalMatrixPoly P X| ≤ 1 := by
  rw [sSup_abs_evalMatrixPoly_eq_onesMatrix hCoeff]
  constructor
  · intro hOnes X hX
    exact le_trans (abs_evalMatrixPoly_le_onesMatrix_of_inUnitCube hCoeff hX) hOnes
  · intro hPt
    have h1 := hPt (onesMatrix d n) (onesMatrix_inUnitCube d n)
    have h2 : 0 ≤ evalMatrixPoly P (onesMatrix d n) :=
      evalMatrixPoly_nonneg_of_inUnitCube hCoeff (onesMatrix_inUnitCube d n)
    rwa [abs_of_nonneg h2] at h1

/-- Any strict pointwise uniform error bound between `evalMatrixPoly P` and `tf.evalPadded` on the
compact hypercube $[0, 1]^{d \times n}$ implies the strict `sSup` $L^\infty$ bound, via
continuity and `IsCompact.exists_isMaxOn`. -/
theorem sSup_abs_evalMatrixPoly_sub_evalPadded_lt {d n D : ℕ}
    (P : MvPolynomial (Fin d × Fin n) ℝ) (tf : TransformerNetwork D) (hD : 0 < D) {ε : ℝ}
    (hBound : ∀ (X : Matrix (Fin d) (Fin n) ℝ), InUnitCube X →
      |evalMatrixPoly P X - tf.evalPadded X| < ε) :
    sSup { r : ℝ | ∃ X : Matrix (Fin d) (Fin n) ℝ, InUnitCube X ∧
        r = |evalMatrixPoly P X - tf.evalPadded X| } < ε := by
  let f : Matrix (Fin d) (Fin n) ℝ → ℝ := fun X ↦ |evalMatrixPoly P X - tf.evalPadded X|
  have hCont : Continuous f := ((continuous_evalMatrixPoly P).sub (continuous_evalPadded tf hD)).abs
  have hNonempty : ({ X : Matrix (Fin d) (Fin n) ℝ | InUnitCube X }).Nonempty :=
    ⟨onesMatrix d n, onesMatrix_inUnitCube d n⟩
  obtain ⟨X₀, hX₀, hMax⟩ :=
    (isCompact_inUnitCube d n).exists_isMaxOn hNonempty hCont.continuousOn
  have hLe :
      sSup { r : ℝ | ∃ X : Matrix (Fin d) (Fin n) ℝ, InUnitCube X ∧ r = f X } ≤ f X₀ := by
    refine csSup_le ⟨f (onesMatrix d n), onesMatrix d n, onesMatrix_inUnitCube d n, rfl⟩ ?_
    rintro r ⟨X, hX, rfl⟩
    exact hMax hX
  exact lt_of_le_of_lt hLe (hBound X₀ hX₀)

/-- Theorem 1 (`\label{th1}`) in $L^\infty$ supremum form: under
`sSup { ... |evalMatrixPoly P X| } ≤ 1`, there exists a single-head Transformer network of width
$12 \cdot (2d)^s N$, depth at most $2sL + 3s$, bounded hidden dimensions, at most one non-identity
attention layer, and $n$-independent parameter count achieving both pointwise and `sSup` $L^\infty$
error strictly less than $8^s N^{-L}$. -/
theorem exists_transformer_approx_colSymmetricPoly_sSup {d n s N L : ℕ}
    (hd : 0 < d) (hs : 0 < s) (hN : 0 < N) (hL : 0 < L)
    (P : MvPolynomial (Fin d × Fin n) ℝ)
    (hSym : IsColSymmetricPoly P) (hDeg : P.totalDegree ≤ s)
    (hCoeff : HasNonnegCoeffs P)
    (hNorm :
      sSup { r : ℝ | ∃ X : Matrix (Fin d) (Fin n) ℝ, InUnitCube X ∧ r = |evalMatrixPoly P X| } ≤
        1) :
    ∃ tf : TransformerNetwork (12 * (2 * d) ^ s * N),
      tf.width = 12 * (2 * d) ^ s * N ∧
      tf.depth ≤ 2 * s * L + 3 * s ∧
      tf.IsSingleHead ∧
      tf.HasBoundedHiddenDim ∧
      tf.HasAtMostOneAttnLayer ∧
      tf.paramCount ≤
        (2 * s * L + 3 * s) *
          (6 * (12 * (2 * d) ^ s * N) ^ 2 + 2 * (12 * (2 * d) ^ s * N)) ∧
      (∀ (X : Matrix (Fin d) (Fin n) ℝ), InUnitCube X →
        |evalMatrixPoly P X - tf.evalPadded X| < (8 : ℝ) ^ s * ((N : ℝ) ^ L)⁻¹) ∧
      sSup { r : ℝ | ∃ X : Matrix (Fin d) (Fin n) ℝ, InUnitCube X ∧
          r = |evalMatrixPoly P X - tf.evalPadded X| } < (8 : ℝ) ^ s * ((N : ℝ) ^ L)⁻¹ := by
  have hOnes : evalMatrixPoly P (onesMatrix d n) ≤ 1 := by
    rwa [← sSup_abs_evalMatrixPoly_eq_onesMatrix hCoeff]
  obtain ⟨tf, hW, hDep, hSingle, hDim, hAttn, hParam, hBound⟩ :=
    exists_transformer_approx_colSymmetricPoly_le_onesMatrix
      hd hs hN hL P hSym hDeg hCoeff hOnes
  have hD : 0 < 12 * (2 * d) ^ s * N := by positivity
  exact ⟨tf, hW, hDep, hSingle, hDim, hAttn, hParam, hBound,
    sSup_abs_evalMatrixPoly_sub_evalPadded_lt P tf hD hBound⟩

/-- Theorem 1 (`\label{th1}`) in $L^\infty$ supremum form with exact degree $s$ and strictly
positive support coefficients (`HasPosSupportCoeffs`). -/
theorem exists_transformer_approx_colSymmetricPoly_of_posSupportCoeffs_sSup {d n s N L : ℕ}
    (hd : 0 < d) (hs : 0 < s) (hN : 0 < N) (hL : 0 < L)
    (P : MvPolynomial (Fin d × Fin n) ℝ)
    (hDegSym : IsColSymmetricExactDegPoly s P)
    (hPos : HasPosSupportCoeffs P)
    (hNorm :
      sSup { r : ℝ | ∃ X : Matrix (Fin d) (Fin n) ℝ, InUnitCube X ∧ r = |evalMatrixPoly P X| } ≤
        1) :
    ∃ tf : TransformerNetwork (12 * (2 * d) ^ s * N),
      tf.width = 12 * (2 * d) ^ s * N ∧
      tf.depth ≤ 2 * s * L + 3 * s ∧
      tf.IsSingleHead ∧
      tf.HasBoundedHiddenDim ∧
      tf.HasAtMostOneAttnLayer ∧
      tf.paramCount ≤
        (2 * s * L + 3 * s) *
          (6 * (12 * (2 * d) ^ s * N) ^ 2 + 2 * (12 * (2 * d) ^ s * N)) ∧
      (∀ (X : Matrix (Fin d) (Fin n) ℝ), InUnitCube X →
        |evalMatrixPoly P X - tf.evalPadded X| < (8 : ℝ) ^ s * ((N : ℝ) ^ L)⁻¹) ∧
      sSup { r : ℝ | ∃ X : Matrix (Fin d) (Fin n) ℝ, InUnitCube X ∧
          r = |evalMatrixPoly P X - tf.evalPadded X| } < (8 : ℝ) ^ s * ((N : ℝ) ^ L)⁻¹ := by
  rw [isColSymmetricExactDegPoly_def] at hDegSym
  exact exists_transformer_approx_colSymmetricPoly_sSup hd hs hN hL P hDegSym.1
    (le_of_eq hDegSym.2) ((hasNonnegCoeffs_iff_hasPosSupportCoeffs P).mpr hPos) hNorm

/-! ## Section 3.1: Worked Examples 1 and 2 and Intended-Domain Joint Non-Vacuity -/

/-- The finite set of matrix monomial exponents $e \in \mathbb{N}^{d \times n}$ of total degree
$\sum_{i, j} e_{i, j} \le s$. -/
def ex1Exponents (d n s : ℕ) : Finset ((Fin d × Fin n) →₀ ℕ) :=
  (weakCompositionsLe (d * n) s).image
    (fun p ↦ Finsupp.equivFunOnFinite.symm (fun ij : Fin d × Fin n ↦ p (finProdFinEquiv ij)))

@[simp]
theorem mem_ex1Exponents_iff {d n s : ℕ} {e : (Fin d × Fin n) →₀ ℕ} :
    e ∈ ex1Exponents d n s ↔ (∑ ij : Fin d × Fin n, e ij) ≤ s := by
  simp only [ex1Exponents, Finset.mem_image, mem_weakCompositionsLe_iff]
  constructor
  · rintro ⟨p, hp, rfl⟩
    change (∑ ij : Fin d × Fin n, p (finProdFinEquiv ij)) ≤ s
    rw [Equiv.sum_comp finProdFinEquiv p]
    exact hp
  · intro hsum
    refine ⟨fun k : Fin (d * n) ↦ e (finProdFinEquiv.symm k), ?_, ?_⟩
    · rw [Equiv.sum_comp finProdFinEquiv.symm (fun ij ↦ e ij)]
      exact hsum
    · ext ij
      simp

/-- The Example 1 polynomial $f_1(\boldsymbol{X})$ consisting of all monomials of degree at most
$s$ in $d \times n$ variables, each with coefficient $1$. -/
def ex1Poly (d n s : ℕ) : MvPolynomial (Fin d × Fin n) ℝ :=
  ∑ e ∈ ex1Exponents d n s, MvPolynomial.monomial e (1 : ℝ)

/-- The non-constant part of $f_1(\boldsymbol{X})$ consisting of all monomials of degree
$1 \le \deg \le s$ with coefficient $1$ (matching the $14$-term displayed expansion at
$d = n = s = 2$). -/
def ex1NonConstPoly (d n s : ℕ) : MvPolynomial (Fin d × Fin n) ℝ :=
  ∑ e ∈ (ex1Exponents d n s).erase 0, MvPolynomial.monomial e (1 : ℝ)

/-- The Example 1 polynomial $f_1(\boldsymbol{X})$ is column-symmetric. -/
theorem isColSymmetricPoly_ex1Poly (d n s : ℕ) : IsColSymmetricPoly (ex1Poly d n s) := by
  rw [isColSymmetricPoly_def]
  intro σ
  let π : Equiv.Perm (Fin d × Fin n) := Equiv.prodCongr (Equiv.refl (Fin d)) σ
  have hmap : ∀ e : (Fin d × Fin n) →₀ ℕ,
      renameColPerm σ (MvPolynomial.monomial e (1 : ℝ)) =
        MvPolynomial.monomial (Finsupp.mapDomain π e) (1 : ℝ) := by
    intro e
    simp [renameColPerm_def, π, MvPolynomial.rename_monomial]
  rw [ex1Poly, renameColPerm_sum]
  simp_rw [hmap]
  refine Finset.sum_bij (fun (e : (Fin d × Fin n) →₀ ℕ) _ ↦ Finsupp.mapDomain π e)
    ?_ ?_ ?_ ?_
  · intro e he
    rw [mem_ex1Exponents_iff] at he ⊢
    have hsum : (∑ ij : Fin d × Fin n, Finsupp.mapDomain π e ij) =
        ∑ ij : Fin d × Fin n, e ij := by
      have hdom : ∀ ij : Fin d × Fin n, Finsupp.mapDomain π e ij = e (π.symm ij) :=
        fun ij ↦ Finsupp.mapDomain_equiv_apply e ij
      simp_rw [hdom]
      exact Equiv.sum_comp π.symm (fun ij ↦ e ij)
    omega
  · intro e₁ _ e₂ _ hEq
    ext ij
    have h1 := DFunLike.congr_fun hEq (π ij)
    simpa [Finsupp.mapDomain_equiv_apply] using h1
  · intro e' he'
    refine ⟨Finsupp.mapDomain π.symm e', ?_, ?_⟩
    · rw [mem_ex1Exponents_iff] at he' ⊢
      have hsum : (∑ ij : Fin d × Fin n, Finsupp.mapDomain π.symm e' ij) =
          ∑ ij : Fin d × Fin n, e' ij := by
        have hdom : ∀ ij : Fin d × Fin n, Finsupp.mapDomain π.symm e' ij = e' (π ij) :=
          fun ij ↦ Finsupp.mapDomain_equiv_apply e' ij
        simp_rw [hdom]
        exact Equiv.sum_comp π (fun ij ↦ e' ij)
      omega
    · ext ij
      simp [Finsupp.mapDomain_equiv_apply]
  · intro e _
    rfl

private theorem totalDegree_finset_sum_le {σ R : Type*} [CommSemiring R] {ι : Type*}
    (S : Finset ι) (f : ι → MvPolynomial σ R) (s : ℕ)
    (hf : ∀ i ∈ S, (f i).totalDegree ≤ s) :
    (∑ i ∈ S, f i).totalDegree ≤ s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (MvPolynomial.totalDegree_add _ _)
      (max_le (hf a (Finset.mem_insert_self a S))
        (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))))

/-- The total degree of $f_1(\boldsymbol{X})$ is at most $s$. -/
theorem totalDegree_ex1Poly_le (d n s : ℕ) : (ex1Poly d n s).totalDegree ≤ s := by
  rw [ex1Poly]
  refine totalDegree_finset_sum_le _ _ s (fun e he ↦ ?_)
  rw [mem_ex1Exponents_iff] at he
  refine le_trans (MvPolynomial.totalDegree_monomial_le e (1 : ℝ)) ?_
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
  exact he

private theorem coeff_ex1Poly (d n s : ℕ) (e : (Fin d × Fin n) →₀ ℕ) :
    (ex1Poly d n s).coeff e = if e ∈ ex1Exponents d n s then 1 else 0 := by
  rw [ex1Poly, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, eq_comm]
  by_cases he : e ∈ ex1Exponents d n s
  · simp only [he, ↓reduceIte]
    rw [Finset.sum_eq_single e]
    · simp
    · intro b _ hne
      simp [hne.symm]
    · intro hnot
      exact False.elim (hnot he)
  · simp only [he, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero (fun b hb ↦ ?_)
    have hne : e ≠ b := fun h ↦ he (h ▸ hb)
    simp [hne]

/-- All coefficients of $f_1(\boldsymbol{X})$ are non-negative. -/
theorem hasNonnegCoeffs_ex1Poly (d n s : ℕ) : HasNonnegCoeffs (ex1Poly d n s) := by
  rw [hasNonnegCoeffs_def]
  intro e
  rw [coeff_ex1Poly]
  split_ifs <;> norm_num

/-- Every monomial in the support of $f_1(\boldsymbol{X})$ has coefficient $1 > 0$. -/
theorem hasPosSupportCoeffs_ex1Poly (d n s : ℕ) : HasPosSupportCoeffs (ex1Poly d n s) :=
  (hasNonnegCoeffs_iff_hasPosSupportCoeffs (ex1Poly d n s)).mp (hasNonnegCoeffs_ex1Poly d n s)

private theorem card_ex1Exponents_eq_choose (d n s : ℕ) :
    (ex1Exponents d n s).card = Nat.choose (d * n + s) s := by
  rw [ex1Exponents, Finset.card_image_of_injective _ (fun p₁ p₂ hEq ↦ by
      ext k
      have h1 := DFunLike.congr_fun hEq (finProdFinEquiv.symm k)
      change p₁ (finProdFinEquiv (finProdFinEquiv.symm k)) =
        p₂ (finProdFinEquiv (finProdFinEquiv.symm k)) at h1
      simpa only [Equiv.apply_symm_apply] using h1),
    card_weakCompositionsLe_eq_choose, add_comm s (d * n), Nat.choose_symm_add]

/-- Evaluating $f_1(\boldsymbol{X})$ at $\boldsymbol{1}_{d \times n}$ yields $\binom{dn + s}{s}$. -/
theorem evalMatrixPoly_ex1Poly_onesMatrix (d n s : ℕ) :
    evalMatrixPoly (ex1Poly d n s) (onesMatrix d n) = (Nat.choose (d * n + s) s : ℝ) := by
  rw [ex1Poly, evalMatrixPoly_sum]
  have hterm : ∀ e ∈ ex1Exponents d n s,
      evalMatrixPoly (MvPolynomial.monomial e (1 : ℝ)) (onesMatrix d n) = 1 := by
    intro e _
    rw [evalMatrixPoly_def, MvPolynomial.eval_monomial]
    simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_ex1Exponents_eq_choose, nsmul_eq_mul,
    mul_one]

/-- Evaluating $f_1(\boldsymbol{X})$ at $\boldsymbol{1}_{d \times n}$ is bounded above by
$(dn + 1)^s$. -/
theorem evalMatrixPoly_ex1Poly_onesMatrix_le (d n s : ℕ) :
    evalMatrixPoly (ex1Poly d n s) (onesMatrix d n) ≤ ((d * n + 1 : ℕ) : ℝ) ^ s := by
  rw [evalMatrixPoly_ex1Poly_onesMatrix]
  exact_mod_cast choose_add_le_add_one_pow (d * n) s

/-- The polynomial $f_1(\boldsymbol{X})$ splits as $1$ plus its non-constant part
`ex1NonConstPoly d n s`. -/
theorem ex1Poly_eq_one_add_ex1NonConstPoly (d n s : ℕ) :
    ex1Poly d n s = 1 + ex1NonConstPoly d n s := by
  have h0 : (0 : (Fin d × Fin n) →₀ ℕ) ∈ ex1Exponents d n s := by
    rw [mem_ex1Exponents_iff]
    simp
  rw [ex1Poly, ← Finset.add_sum_erase _ _ h0, ex1NonConstPoly]
  simp

/-- At every matrix $\boldsymbol{X}$, `ex1Poly` (including the degree-$0$ constant term $1$) differs
from `ex1NonConstPoly` (the $14$-term non-constant expansion at $d = n = s = 2$). -/
theorem evalMatrixPoly_ex1Poly_ne_ex1NonConstPoly (d n s : ℕ) (X : Matrix (Fin d) (Fin n) ℝ) :
    evalMatrixPoly (ex1Poly d n s) X ≠ evalMatrixPoly (ex1NonConstPoly d n s) X := by
  rw [ex1Poly_eq_one_add_ex1NonConstPoly, evalMatrixPoly_add, evalMatrixPoly_one]
  linarith

/-- The non-constant Example 1 polynomial is column-symmetric. -/
theorem isColSymmetricPoly_ex1NonConstPoly (d n s : ℕ) :
    IsColSymmetricPoly (ex1NonConstPoly d n s) := by
  rw [isColSymmetricPoly_def]
  intro σ
  have h1 := (isColSymmetricPoly_def _).mp (isColSymmetricPoly_ex1Poly d n s) σ
  rw [ex1Poly_eq_one_add_ex1NonConstPoly, renameColPerm_add, renameColPerm_one] at h1
  exact add_left_cancel h1

/-- The total degree of the non-constant Example 1 polynomial is at most $s$. -/
theorem totalDegree_ex1NonConstPoly_le (d n s : ℕ) :
    (ex1NonConstPoly d n s).totalDegree ≤ s := by
  rw [ex1NonConstPoly]
  refine totalDegree_finset_sum_le _ _ s (fun e he ↦ ?_)
  have he' := mem_ex1Exponents_iff.mp (Finset.mem_of_mem_erase he)
  refine le_trans (MvPolynomial.totalDegree_monomial_le e (1 : ℝ)) ?_
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
  exact he'

/-- All coefficients of the non-constant Example 1 polynomial are non-negative. -/
theorem hasNonnegCoeffs_ex1NonConstPoly (d n s : ℕ) :
    HasNonnegCoeffs (ex1NonConstPoly d n s) := by
  rw [hasNonnegCoeffs_def]
  intro e
  rw [ex1NonConstPoly, MvPolynomial.coeff_sum]
  refine Finset.sum_nonneg (fun e' _ ↦ ?_)
  rw [MvPolynomial.coeff_monomial]
  split_ifs <;> norm_num

/-- Every monomial in the support of the non-constant Example 1 polynomial has coefficient
$1 > 0$. -/
theorem hasPosSupportCoeffs_ex1NonConstPoly (d n s : ℕ) :
    HasPosSupportCoeffs (ex1NonConstPoly d n s) :=
  (hasNonnegCoeffs_iff_hasPosSupportCoeffs _).mp (hasNonnegCoeffs_ex1NonConstPoly d n s)

/-- Evaluating the non-constant Example 1 polynomial at $\boldsymbol{1}_{d \times n}$ is bounded
above by $(dn + 1)^s$. -/
theorem evalMatrixPoly_ex1NonConstPoly_onesMatrix_le (d n s : ℕ) :
    evalMatrixPoly (ex1NonConstPoly d n s) (onesMatrix d n) ≤ ((d * n + 1 : ℕ) : ℝ) ^ s := by
  have h1 :
      evalMatrixPoly (ex1Poly d n s) (onesMatrix d n) =
        1 + evalMatrixPoly (ex1NonConstPoly d n s) (onesMatrix d n) := by
    rw [ex1Poly_eq_one_add_ex1NonConstPoly, evalMatrixPoly_add, evalMatrixPoly_one]
  linarith [evalMatrixPoly_ex1Poly_onesMatrix_le d n s]

/-- At $d = n = s = 2$, the non-constant Example 1 polynomial expands explicitly to the $14$-term
sum displayed in Section 3.1 of `main.tex`. -/
theorem ex1NonConstPoly_d2_n2_s2_eval (X : Matrix (Fin 2) (Fin 2) ℝ) :
    evalMatrixPoly (ex1NonConstPoly 2 2 2) X =
      X 0 0 + X 0 1 + X 1 0 + X 1 1 +
        (X 0 0) ^ 2 + (X 0 1) ^ 2 + (X 1 0) ^ 2 + (X 1 1) ^ 2 +
        X 0 0 * X 0 1 + X 0 0 * X 1 0 + X 0 0 * X 1 1 +
        X 0 1 * X 1 0 + X 0 1 * X 1 1 + X 1 0 * X 1 1 := by
  have hsum :
      evalMatrixPoly (ex1Poly 2 2 2) X =
        1 + evalMatrixPoly (ex1NonConstPoly 2 2 2) X := by
    have h0 : (0 : (Fin 2 × Fin 2) →₀ ℕ) ∈ ex1Exponents 2 2 2 := by
      rw [mem_ex1Exponents_iff]; simp
    rw [ex1Poly, ← Finset.add_sum_erase _ _ h0, evalMatrixPoly_add, ex1NonConstPoly,
      evalMatrixPoly_def, MvPolynomial.eval_monomial]
    simp
  have hfull :
      evalMatrixPoly (ex1Poly 2 2 2) X =
        1 + (X 0 0 + X 0 1 + X 1 0 + X 1 1 +
          (X 0 0) ^ 2 + (X 0 1) ^ 2 + (X 1 0) ^ 2 + (X 1 1) ^ 2 +
          X 0 0 * X 0 1 + X 0 0 * X 1 0 + X 0 0 * X 1 1 +
          X 0 1 * X 1 0 + X 0 1 * X 1 1 + X 1 0 * X 1 1) := by
    let g : ((Fin 2 × Fin 2) →₀ ℕ) → ℝ := fun e ↦
      evalMatrixPoly (MvPolynomial.monomial e (1 : ℝ)) X
    have hdeg0 :
        (∑ e ∈ (ex1Exponents 2 2 2).filter (fun e ↦ (∑ ij, e ij) = 0), g e) = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp [g, evalMatrixPoly_def, MvPolynomial.eval_monomial]
      · intro e he hne
        rw [Finset.mem_filter] at he
        exfalso
        apply hne
        ext ij
        have hij : e ij ≤ ∑ kl : Fin 2 × Fin 2, e kl :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ij)
        have h0ij : (0 : (Fin 2 × Fin 2) →₀ ℕ) ij = 0 := rfl
        omega
      · intro hnot
        exfalso
        apply hnot
        rw [Finset.mem_filter, mem_ex1Exponents_iff]
        simp
    let e00 : (Fin 2 × Fin 2) →₀ ℕ := Finsupp.single (0, 0) 1
    let e01 : (Fin 2 × Fin 2) →₀ ℕ := Finsupp.single (0, 1) 1
    let e10 : (Fin 2 × Fin 2) →₀ ℕ := Finsupp.single (1, 0) 1
    let e11 : (Fin 2 × Fin 2) →₀ ℕ := Finsupp.single (1, 1) 1
    let S₁ : Finset ((Fin 2 × Fin 2) →₀ ℕ) := {e00, e01, e10, e11}
    have hdeg1_eq : (ex1Exponents 2 2 2).filter (fun e ↦ (∑ ij, e ij) = 1) = S₁ := by
      ext e
      simp only [Finset.mem_filter, mem_ex1Exponents_iff, S₁, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨_, h1⟩
        have hex : ∃ ij : Fin 2 × Fin 2, e ij = 1 := by
          by_contra h
          push Not at h
          have hall0 : ∀ ij : Fin 2 × Fin 2, e ij = 0 := by
            intro ij
            have hle : e ij ≤ 1 := by
              have hij : e ij ≤ ∑ kl : Fin 2 × Fin 2, e kl :=
                Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ij)
              omega
            have hne1 := h ij
            omega
          simp [hall0] at h1
        rcases hex with ⟨⟨i, j⟩, hij⟩
        have hother : ∀ kl : Fin 2 × Fin 2, kl ≠ (i, j) → e kl = 0 := by
          intro kl hne
          have hpair : e (i, j) + e kl ≤ ∑ ab : Fin 2 × Fin 2, e ab := by
            have hsub : ({(i, j), kl} : Finset (Fin 2 × Fin 2)) ⊆ Finset.univ :=
              Finset.subset_univ _
            have hsum2 :
                (∑ ab ∈ ({(i, j), kl} : Finset (Fin 2 × Fin 2)), e ab) ≤
                  ∑ ab : Fin 2 × Fin 2, e ab :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ Nat.zero_le _)
            rw [Finset.sum_pair hne.symm] at hsum2
            exact hsum2
          omega
        have heq : e = Finsupp.single (i, j) 1 := by
          ext kl
          by_cases hkl : kl = (i, j)
          · subst hkl; simp [hij]
          · simp [hkl, hother kl hkl]
        fin_cases i <;> fin_cases j <;> simp [heq, e00, e01, e10, e11]
      · intro hmem
        rcases hmem with rfl | rfl | rfl | rfl <;> simp [e00, e01, e10, e11]
    have hdeg1 :
        (∑ e ∈ (ex1Exponents 2 2 2).filter (fun e ↦ (∑ ij, e ij) = 1), g e) =
          X 0 0 + X 0 1 + X 1 0 + X 1 1 := by
      rw [hdeg1_eq]
      dsimp [S₁]
      rw [Finset.sum_insert (by simp [e00, e01, e10, e11, Finsupp.ext_iff]),
        Finset.sum_insert (by simp [e01, e10, e11, Finsupp.ext_iff]),
        Finset.sum_insert (by simp [e10, e11, Finsupp.ext_iff]),
        Finset.sum_singleton]
      simp [g, e00, e01, e10, e11, evalMatrixPoly_def, MvPolynomial.eval_monomial,
        Fintype.prod_prod_type, Fin.prod_univ_two]
      ring
    let f00 : (Fin 2 × Fin 2) →₀ ℕ := Finsupp.single (0, 0) 2
    let f01 : (Fin 2 × Fin 2) →₀ ℕ := Finsupp.single (0, 1) 2
    let f10 : (Fin 2 × Fin 2) →₀ ℕ := Finsupp.single (1, 0) 2
    let f11 : (Fin 2 × Fin 2) →₀ ℕ := Finsupp.single (1, 1) 2
    let S₂ : Finset ((Fin 2 × Fin 2) →₀ ℕ) :=
      {f00, f01, f10, f11, e00 + e01, e00 + e10, e00 + e11, e01 + e10, e01 + e11, e10 + e11}
    have hdeg2_eq : (ex1Exponents 2 2 2).filter (fun e ↦ (∑ ij, e ij) = 2) = S₂ := by
      ext e
      simp only [Finset.mem_filter, mem_ex1Exponents_iff, S₂, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨_, h2⟩
        have hle2 : ∀ ij : Fin 2 × Fin 2, e ij ≤ 2 := by
          intro ij
          have hij : e ij ≤ ∑ kl : Fin 2 × Fin 2, e kl :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ij)
          omega
        have hsum4 : e (0, 0) + e (0, 1) + e (1, 0) + e (1, 1) = 2 := by
          simpa [Fintype.sum_prod_type, Fin.sum_univ_two, add_assoc] using h2
        have he00 := hle2 (0, 0)
        have he01 := hle2 (0, 1)
        have he10 := hle2 (1, 0)
        have he11 := hle2 (1, 1)
        have hdecomp :
            e = Finsupp.single (0, 0) (e (0, 0)) + Finsupp.single (0, 1) (e (0, 1)) +
              Finsupp.single (1, 0) (e (1, 0)) + Finsupp.single (1, 1) (e (1, 1)) := by
          ext ⟨i, j⟩
          fin_cases i <;> fin_cases j <;> simp
        rcases h00 : e (0, 0) with _ | _ | _ | k <;>
          rcases h01 : e (0, 1) with _ | _ | _ | k <;>
          rcases h10 : e (1, 0) with _ | _ | _ | k <;>
          rcases h11 : e (1, 1) with _ | _ | _ | k <;>
          try omega
        all_goals
          rw [hdecomp, h00, h01, h10, h11]
          simp [f00, f01, f10, f11, e00, e01, e10, e11]
      · intro hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [f00, f01, f10, f11, e00, e01, e10, e11, Fintype.sum_prod_type, Fin.sum_univ_two]
    have hdeg2 :
        (∑ e ∈ (ex1Exponents 2 2 2).filter (fun e ↦ (∑ ij, e ij) = 2), g e) =
          (X 0 0) ^ 2 + (X 0 1) ^ 2 + (X 1 0) ^ 2 + (X 1 1) ^ 2 +
            X 0 0 * X 0 1 + X 0 0 * X 1 0 + X 0 0 * X 1 1 +
            X 0 1 * X 1 0 + X 0 1 * X 1 1 + X 1 0 * X 1 1 := by
      rw [hdeg2_eq]
      dsimp [S₂]
      repeat'
        rw [Finset.sum_insert (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          repeat' constructor
          all_goals
            intro h
            have h00 := DFunLike.congr_fun h (0, 0)
            have h01 := DFunLike.congr_fun h (0, 1)
            have h10 := DFunLike.congr_fun h (1, 0)
            have h11 := DFunLike.congr_fun h (1, 1)
            simp [f00, f01, f10, f11, e00, e01, e10, e11] at h00 h01 h10 h11)]
      rw [Finset.sum_singleton]
      simp [g, f00, f01, f10, f11, e00, e01, e10, e11, evalMatrixPoly_def,
        MvPolynomial.eval_monomial, Fintype.prod_prod_type, Fin.prod_univ_two]
      ring
    have hpart :
        ex1Exponents 2 2 2 =
          (Finset.range 3).biUnion
            (fun k ↦ (ex1Exponents 2 2 2).filter (fun e ↦ (∑ ij, e ij) = k)) := by
      ext e
      simp only [mem_ex1Exponents_iff, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      exact ⟨fun h ↦ ⟨∑ ij, e ij, by omega, h, rfl⟩, fun ⟨_, _, h, _⟩ ↦ h⟩
    have hdisj :
        Set.PairwiseDisjoint (↑(Finset.range 3) : Set ℕ)
          (fun k ↦ (ex1Exponents 2 2 2).filter (fun e ↦ (∑ ij, e ij) = k)) := by
      intro k₁ _ k₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left, Finset.mem_filter]
      intro e h₁ h₂
      exact hne (h₁.2.symm.trans h₂.2)
    rw [ex1Poly, evalMatrixPoly_sum]
    change (∑ e ∈ ex1Exponents 2 2 2, g e) = _
    rw [hpart, Finset.sum_biUnion hdisj, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, hdeg0, hdeg1, hdeg2]
    ring
  linarith

/-- Exact width bound $12 \cdot (2d)^s N = 192 N$ for Example 1 at $d = s = 2$. -/
theorem ex1_width_d2_s2 (N : ℕ) : 12 * (2 * 2) ^ 2 * N = 192 * N := by ring

/-- For every $N \ge 1$, the width bound $12 \cdot (2d)^s N = 192 N$ at $d = s = 2$ differs from
the misprinted $16 N$ in Section 3.1 of `main.tex`. -/
theorem ex1_width_d2_s2_ne_sixteen {N : ℕ} (hN : 0 < N) :
    12 * (2 * 2) ^ 2 * N ≠ 16 * N := by omega

/-- Exact error-constant evaluation $(8(dn + 1))^s = 1600$ for Example 1 at $d = n = s = 2$. -/
theorem ex1_err_d2_n2_s2 : (8 * (2 * 2 + 1) : ℕ) ^ 2 = 1600 := by norm_num

/-- Transformer approximation bound for Example 1 ($f_1(\boldsymbol{X})$): for any
$d, n, s, N, L \ge 1$, there exists a single-head Transformer network of width
$12 \cdot (2d)^s N$, depth at most $2sL + 3s$, bounded hidden dimensions, at most one non-identity
attention layer, and $n$-independent parameter count approximating $f_1(\boldsymbol{X})$ on
$[0, 1]^{d \times n}$ within $(8(dn + 1))^s N^{-L}$ in both pointwise and `sSup` $L^\infty$
norms. -/
theorem exists_transformer_approx_ex1Poly {d n s N L : ℕ}
    (hd : 0 < d) (hs : 0 < s) (hN : 0 < N) (hL : 0 < L) :
    ∃ tf : TransformerNetwork (12 * (2 * d) ^ s * N),
      tf.width = 12 * (2 * d) ^ s * N ∧
      tf.depth ≤ 2 * s * L + 3 * s ∧
      tf.IsSingleHead ∧
      tf.HasBoundedHiddenDim ∧
      tf.HasAtMostOneAttnLayer ∧
      tf.paramCount ≤
        (2 * s * L + 3 * s) *
          (6 * (12 * (2 * d) ^ s * N) ^ 2 + 2 * (12 * (2 * d) ^ s * N)) ∧
      (∀ (X : Matrix (Fin d) (Fin n) ℝ), InUnitCube X →
        |evalMatrixPoly (ex1Poly d n s) X - tf.evalPadded X| <
          ((8 * (d * n + 1) : ℕ) : ℝ) ^ s * ((N : ℝ) ^ L)⁻¹) ∧
      sSup { r : ℝ | ∃ X : Matrix (Fin d) (Fin n) ℝ, InUnitCube X ∧
          r = |evalMatrixPoly (ex1Poly d n s) X - tf.evalPadded X| } <
        ((8 * (d * n + 1) : ℕ) : ℝ) ^ s * ((N : ℝ) ^ L)⁻¹ := by
  obtain ⟨tf, hW, hDep, hSingle, hDim, hAttn, hParam, hBound⟩ :=
    exists_transformer_approx_colSymmetricPoly_rescaled (n := n) hd hs hN hL
      (ex1Poly d n s) (isColSymmetricPoly_ex1Poly d n s)
      (totalDegree_ex1Poly_le d n s) (hasNonnegCoeffs_ex1Poly d n s)
  have hPt : ∀ (X : Matrix (Fin d) (Fin n) ℝ), InUnitCube X →
      |evalMatrixPoly (ex1Poly d n s) X - tf.evalPadded X| <
        ((8 * (d * n + 1) : ℕ) : ℝ) ^ s * ((N : ℝ) ^ L)⁻¹ := by
    intro X hX
    have h8_pos : (0 : ℝ) < (8 : ℝ) ^ s * ((N : ℝ) ^ L)⁻¹ := by positivity
    have hhalf_nonneg : (0 : ℝ) ≤ ((8 : ℝ) ^ s / 2) * ((N : ℝ) ^ L)⁻¹ := by positivity
    have hpow_dn_pos : (0 : ℝ) < ((d * n + 1 : ℕ) : ℝ) ^ s := by positivity
    calc
      |evalMatrixPoly (ex1Poly d n s) X - tf.evalPadded X|
          ≤ ((8 : ℝ) ^ s / 2) * ((N : ℝ) ^ L)⁻¹ *
              evalMatrixPoly (ex1Poly d n s) (onesMatrix d n) := hBound X hX
      _ ≤ ((8 : ℝ) ^ s / 2) * ((N : ℝ) ^ L)⁻¹ * (((d * n + 1 : ℕ) : ℝ) ^ s) :=
            mul_le_mul_of_nonneg_left (evalMatrixPoly_ex1Poly_onesMatrix_le d n s) hhalf_nonneg
      _ < (8 : ℝ) ^ s * ((N : ℝ) ^ L)⁻¹ * (((d * n + 1 : ℕ) : ℝ) ^ s) := by nlinarith
      _ = ((8 * (d * n + 1) : ℕ) : ℝ) ^ s * ((N : ℝ) ^ L)⁻¹ := by
            rw [Nat.cast_mul, mul_pow]
            ring
  have hD : 0 < 12 * (2 * d) ^ s * N := by positivity
  exact ⟨tf, hW, hDep, hSingle, hDim, hAttn, hParam, hPt,
    sSup_abs_evalMatrixPoly_sub_evalPadded_lt (ex1Poly d n s) tf hD hPt⟩

/-- Transformer approximation bound for the non-constant Example 1 polynomial
(`ex1NonConstPoly d n s`, matching the $14$-term expansion displayed in Section 3.1 of
`main.tex`): for any $d, n, s, N, L \ge 1$, there exists a single-head Transformer network of width
$12 \cdot (2d)^s N$, depth at most $2sL + 3s$, bounded hidden dimensions, at most one non-identity
attention layer, and $n$-independent parameter count approximating `ex1NonConstPoly d n s` on
$[0, 1]^{d \times n}$ within $(8(dn + 1))^s N^{-L}$ in both pointwise and `sSup` $L^\infty$
norms. -/
theorem exists_transformer_approx_ex1NonConstPoly {d n s N L : ℕ}
    (hd : 0 < d) (hs : 0 < s) (hN : 0 < N) (hL : 0 < L) :
    ∃ tf : TransformerNetwork (12 * (2 * d) ^ s * N),
      tf.width = 12 * (2 * d) ^ s * N ∧
      tf.depth ≤ 2 * s * L + 3 * s ∧
      tf.IsSingleHead ∧
      tf.HasBoundedHiddenDim ∧
      tf.HasAtMostOneAttnLayer ∧
      tf.paramCount ≤
        (2 * s * L + 3 * s) *
          (6 * (12 * (2 * d) ^ s * N) ^ 2 + 2 * (12 * (2 * d) ^ s * N)) ∧
      (∀ (X : Matrix (Fin d) (Fin n) ℝ), InUnitCube X →
        |evalMatrixPoly (ex1NonConstPoly d n s) X - tf.evalPadded X| <
          ((8 * (d * n + 1) : ℕ) : ℝ) ^ s * ((N : ℝ) ^ L)⁻¹) ∧
      sSup { r : ℝ | ∃ X : Matrix (Fin d) (Fin n) ℝ, InUnitCube X ∧
          r = |evalMatrixPoly (ex1NonConstPoly d n s) X - tf.evalPadded X| } <
        ((8 * (d * n + 1) : ℕ) : ℝ) ^ s * ((N : ℝ) ^ L)⁻¹ := by
  obtain ⟨tf, hW, hDep, hSingle, hDim, hAttn, hParam, hBound⟩ :=
    exists_transformer_approx_colSymmetricPoly_rescaled (n := n) hd hs hN hL
      (ex1NonConstPoly d n s) (isColSymmetricPoly_ex1NonConstPoly d n s)
      (totalDegree_ex1NonConstPoly_le d n s) (hasNonnegCoeffs_ex1NonConstPoly d n s)
  have hPt : ∀ (X : Matrix (Fin d) (Fin n) ℝ), InUnitCube X →
      |evalMatrixPoly (ex1NonConstPoly d n s) X - tf.evalPadded X| <
        ((8 * (d * n + 1) : ℕ) : ℝ) ^ s * ((N : ℝ) ^ L)⁻¹ := by
    intro X hX
    have h8_pos : (0 : ℝ) < (8 : ℝ) ^ s * ((N : ℝ) ^ L)⁻¹ := by positivity
    have hhalf_nonneg : (0 : ℝ) ≤ ((8 : ℝ) ^ s / 2) * ((N : ℝ) ^ L)⁻¹ := by positivity
    have hpow_dn_pos : (0 : ℝ) < ((d * n + 1 : ℕ) : ℝ) ^ s := by positivity
    calc
      |evalMatrixPoly (ex1NonConstPoly d n s) X - tf.evalPadded X|
          ≤ ((8 : ℝ) ^ s / 2) * ((N : ℝ) ^ L)⁻¹ *
              evalMatrixPoly (ex1NonConstPoly d n s) (onesMatrix d n) := hBound X hX
      _ ≤ ((8 : ℝ) ^ s / 2) * ((N : ℝ) ^ L)⁻¹ * (((d * n + 1 : ℕ) : ℝ) ^ s) :=
            mul_le_mul_of_nonneg_left
              (evalMatrixPoly_ex1NonConstPoly_onesMatrix_le d n s) hhalf_nonneg
      _ < (8 : ℝ) ^ s * ((N : ℝ) ^ L)⁻¹ * (((d * n + 1 : ℕ) : ℝ) ^ s) := by nlinarith
      _ = ((8 * (d * n + 1) : ℕ) : ℝ) ^ s * ((N : ℝ) ^ L)⁻¹ := by
            rw [Nat.cast_mul, mul_pow]
            ring
  have hD : 0 < 12 * (2 * d) ^ s * N := by positivity
  exact ⟨tf, hW, hDep, hSingle, hDim, hAttn, hParam, hPt,
    sSup_abs_evalMatrixPoly_sub_evalPadded_lt (ex1NonConstPoly d n s) tf hD hPt⟩

/-- The Example 2 degree-$4$ column-symmetric polynomial on $\mathbb{R}^{2 \times 3}$:
$f_2(\boldsymbol{X}) = \frac{1}{9}\bigl(x_{11}^2(x_{12}x_{22} + x_{13}x_{23}) +
x_{12}^2(x_{11}x_{21} + x_{13}x_{23}) + x_{13}^2(x_{11}x_{21} + x_{12}x_{22}) +
x_{11} + x_{12} + x_{13}\bigr)$. -/
def ex2Poly : MvPolynomial (Fin 2 × Fin 3) ℝ :=
  MvPolynomial.C (1 / 9 : ℝ) *
    ((MvPolynomial.X (0, 0)) ^ 2 *
        (MvPolynomial.X (0, 1) * MvPolynomial.X (1, 1) +
          MvPolynomial.X (0, 2) * MvPolynomial.X (1, 2)) +
      (MvPolynomial.X (0, 1)) ^ 2 *
        (MvPolynomial.X (0, 0) * MvPolynomial.X (1, 0) +
          MvPolynomial.X (0, 2) * MvPolynomial.X (1, 2)) +
      (MvPolynomial.X (0, 2)) ^ 2 *
        (MvPolynomial.X (0, 0) * MvPolynomial.X (1, 0) +
          MvPolynomial.X (0, 1) * MvPolynomial.X (1, 1)) +
      MvPolynomial.X (0, 0) + MvPolynomial.X (0, 1) + MvPolynomial.X (0, 2))

/-- Explicit matrix evaluation formula for $f_2(\boldsymbol{X})$. -/
theorem evalMatrixPoly_ex2Poly (X : Matrix (Fin 2) (Fin 3) ℝ) :
    evalMatrixPoly ex2Poly X =
      (1 / 9 : ℝ) *
        ((X 0 0) ^ 2 * (X 0 1 * X 1 1 + X 0 2 * X 1 2) +
          (X 0 1) ^ 2 * (X 0 0 * X 1 0 + X 0 2 * X 1 2) +
          (X 0 2) ^ 2 * (X 0 0 * X 1 0 + X 0 1 * X 1 1) +
          X 0 0 + X 0 1 + X 0 2) := by
  simp [ex2Poly]

private theorem isColSymmetricPoly_ex2Poly : IsColSymmetricPoly ex2Poly := by
  rw [isColSymmetricPoly_def]
  intro σ
  simp only [ex2Poly, renameColPerm_mul, renameColPerm_C, renameColPerm_add,
    renameColPerm_pow, renameColPerm_X]
  congr 1
  have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by
    intro x
    fin_cases x <;> simp
  have h0 := hfin3 (σ 0)
  have h1 := hfin3 (σ 1)
  have h2 := hfin3 (σ 2)
  have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  rcases h0 with h0 | h0 | h0 <;>
    rcases h1 with h1 | h1 | h1 <;>
    rcases h2 with h2 | h2 | h2 <;>
    simp only [h0, h1, h2] at h01 h02 h12 ⊢ <;>
    first
    | exact absurd rfl h01
    | exact absurd rfl h02
    | exact absurd rfl h12
    | ring

private def ex2Support : Finset ((Fin 2 × Fin 3) →₀ ℕ) :=
  {Finsupp.single (0, 0) 2 + Finsupp.single (0, 1) 1 + Finsupp.single (1, 1) 1,
   Finsupp.single (0, 0) 2 + Finsupp.single (0, 2) 1 + Finsupp.single (1, 2) 1,
   Finsupp.single (0, 1) 2 + Finsupp.single (0, 0) 1 + Finsupp.single (1, 0) 1,
   Finsupp.single (0, 1) 2 + Finsupp.single (0, 2) 1 + Finsupp.single (1, 2) 1,
   Finsupp.single (0, 2) 2 + Finsupp.single (0, 0) 1 + Finsupp.single (1, 0) 1,
   Finsupp.single (0, 2) 2 + Finsupp.single (0, 1) 1 + Finsupp.single (1, 1) 1,
   Finsupp.single (0, 0) 1,
   Finsupp.single (0, 1) 1,
   Finsupp.single (0, 2) 1}

private theorem ex2Poly_eq_sum_monomials :
    ex2Poly =
      MvPolynomial.monomial (Finsupp.single (0, 0) 2 + Finsupp.single (0, 1) 1 +
        Finsupp.single (1, 1) 1) (1 / 9 : ℝ) +
      MvPolynomial.monomial (Finsupp.single (0, 0) 2 + Finsupp.single (0, 2) 1 +
        Finsupp.single (1, 2) 1) (1 / 9 : ℝ) +
      MvPolynomial.monomial (Finsupp.single (0, 1) 2 + Finsupp.single (0, 0) 1 +
        Finsupp.single (1, 0) 1) (1 / 9 : ℝ) +
      MvPolynomial.monomial (Finsupp.single (0, 1) 2 + Finsupp.single (0, 2) 1 +
        Finsupp.single (1, 2) 1) (1 / 9 : ℝ) +
      MvPolynomial.monomial (Finsupp.single (0, 2) 2 + Finsupp.single (0, 0) 1 +
        Finsupp.single (1, 0) 1) (1 / 9 : ℝ) +
      MvPolynomial.monomial (Finsupp.single (0, 2) 2 + Finsupp.single (0, 1) 1 +
        Finsupp.single (1, 1) 1) (1 / 9 : ℝ) +
      MvPolynomial.monomial (Finsupp.single (0, 0) 1) (1 / 9 : ℝ) +
      MvPolynomial.monomial (Finsupp.single (0, 1) 1) (1 / 9 : ℝ) +
      MvPolynomial.monomial (Finsupp.single (0, 2) 1) (1 / 9 : ℝ) := by
  simp only [ex2Poly, MvPolynomial.X, MvPolynomial.monomial_pow,
    MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_add, mul_one,
    one_pow, Finsupp.smul_single, smul_eq_mul, add_assoc]

private theorem ex2Poly_support_subset : ex2Poly.support ⊆ ex2Support := by
  have hsupp_add :
      ∀ (p : MvPolynomial (Fin 2 × Fin 3) ℝ) (m : (Fin 2 × Fin 3) →₀ ℕ) (c : ℝ),
        p.support ⊆ ex2Support → m ∈ ex2Support →
        (p + MvPolynomial.monomial m c).support ⊆ ex2Support := by
    intro p m c hp hm
    refine Finset.Subset.trans MvPolynomial.support_add (Finset.union_subset hp ?_)
    intro x hx
    have hx' := MvPolynomial.support_monomial_subset hx
    simp only [Finset.mem_singleton] at hx'
    rwa [hx']
  rw [ex2Poly_eq_sum_monomials]
  repeat' refine hsupp_add _ _ _ ?_ (by simp [ex2Support])
  intro x hx
  have hx' := MvPolynomial.support_monomial_subset hx
  simp only [Finset.mem_singleton] at hx'
  subst hx'
  simp [ex2Support]

/-- The Example 2 polynomial $f_2(\boldsymbol{X})$ is column-symmetric of exact degree $4$. -/
theorem isColSymmetricExactDegPoly_ex2Poly : IsColSymmetricExactDegPoly 4 ex2Poly := by
  rw [isColSymmetricExactDegPoly_def]
  refine ⟨isColSymmetricPoly_ex2Poly, ?_⟩
  apply le_antisymm
  · rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
    intro e he
    have hmem := ex2Poly_support_subset he
    simp only [ex2Support, Finset.mem_insert, Finset.mem_singleton] at hmem
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Fintype.sum_prod_type, Fin.sum_univ_succ]
  · let e₀ : (Fin 2 × Fin 3) →₀ ℕ :=
      Finsupp.single (0, 0) 2 + Finsupp.single (0, 1) 1 + Finsupp.single (1, 1) 1
    have hcoeff_e₀ : ex2Poly.coeff e₀ = 1 / 9 := by
      rw [ex2Poly_eq_sum_monomials]
      simp only [e₀, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_monomial,
        Finsupp.ext_iff, Prod.forall, Fin.forall_fin_succ, Finsupp.single_apply]
      norm_num
    have hmem_e₀ : e₀ ∈ ex2Poly.support := by
      rw [MvPolynomial.mem_support_iff, hcoeff_e₀]
      norm_num
    have hdeg_e₀ : e₀.sum (fun _ m ↦ m) = 4 := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
      simp [e₀, Fintype.sum_prod_type, Fin.sum_univ_succ]
    calc
      4 = e₀.sum (fun _ m ↦ m) := hdeg_e₀.symm
      _ ≤ ex2Poly.totalDegree := MvPolynomial.le_totalDegree hmem_e₀

/-- Every term in the support of $f_2(\boldsymbol{X})$ has strictly positive coefficient $1 / 9$. -/
theorem hasPosSupportCoeffs_ex2Poly : HasPosSupportCoeffs ex2Poly := by
  rw [hasPosSupportCoeffs_def]
  intro e he
  have hmem := ex2Poly_support_subset he
  simp only [ex2Support, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · rw [ex2Poly_eq_sum_monomials]
      simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_monomial,
        Finsupp.ext_iff, Prod.forall, Fin.forall_fin_succ, Finsupp.single_apply]
      norm_num

/-- Evaluating $f_2(\boldsymbol{X})$ at $\boldsymbol{1}_{2 \times 3}$ yields $1$. -/
theorem evalMatrixPoly_ex2Poly_onesMatrix :
    evalMatrixPoly ex2Poly (onesMatrix 2 3) = 1 := by
  rw [evalMatrixPoly_ex2Poly]
  norm_num

/-- On $[0, 1]^{2 \times 3}$, $|f_2(\boldsymbol{X})| \le 1$. -/
theorem abs_evalMatrixPoly_ex2Poly_le_one (X : Matrix (Fin 2) (Fin 3) ℝ) (hX : InUnitCube X) :
    |evalMatrixPoly ex2Poly X| ≤ 1 := by
  calc
    |evalMatrixPoly ex2Poly X|
        ≤ evalMatrixPoly ex2Poly (onesMatrix 2 3) :=
          abs_evalMatrixPoly_le_onesMatrix_of_inUnitCube
            ((hasNonnegCoeffs_iff_hasPosSupportCoeffs ex2Poly).mpr hasPosSupportCoeffs_ex2Poly) hX
    _ = 1 := evalMatrixPoly_ex2Poly_onesMatrix

/-- The $L^\infty$ supremum norm of $f_2(\boldsymbol{X})$ over $[0, 1]^{2 \times 3}$ equals
$1$. -/
theorem sSup_abs_evalMatrixPoly_ex2Poly_eq_one :
    sSup { r : ℝ | ∃ X : Matrix (Fin 2) (Fin 3) ℝ, InUnitCube X ∧
        r = |evalMatrixPoly ex2Poly X| } = 1 := by
  rw [sSup_abs_evalMatrixPoly_eq_onesMatrix
      ((hasNonnegCoeffs_iff_hasPosSupportCoeffs ex2Poly).mpr hasPosSupportCoeffs_ex2Poly),
    evalMatrixPoly_ex2Poly_onesMatrix]

/-- Joint non-vacuity and Example 2 specialization of Theorem 1 (`\label{th1}`): for any
$N, L \ge 1$, there exists a single-head Transformer network $\mathrm{TF}$ of width
$12 \cdot 4^4 N = 3072 N$, depth at most $8L + 12$, bounded hidden dimensions, at most one
non-identity attention layer, and $n$-independent parameter count approximating
$f_2(\boldsymbol{X})$ on $[0, 1]^{2 \times 3}$ within $8^4 N^{-L} = 4096 N^{-L}$ in both
pointwise and `sSup` $L^\infty$ norms. -/
theorem exists_transformer_approx_ex2Poly {N L : ℕ} (hN : 0 < N) (hL : 0 < L) :
    ∃ tf : TransformerNetwork (3072 * N),
      tf.width = 3072 * N ∧
      tf.depth ≤ 8 * L + 12 ∧
      tf.IsSingleHead ∧
      tf.HasBoundedHiddenDim ∧
      tf.HasAtMostOneAttnLayer ∧
      tf.paramCount ≤ (8 * L + 12) * (6 * (3072 * N) ^ 2 + 2 * (3072 * N)) ∧
      (∀ (X : Matrix (Fin 2) (Fin 3) ℝ), InUnitCube X →
        |evalMatrixPoly ex2Poly X - tf.evalPadded X| < 4096 * ((N : ℝ) ^ L)⁻¹) ∧
      sSup { r : ℝ | ∃ X : Matrix (Fin 2) (Fin 3) ℝ, InUnitCube X ∧
          r = |evalMatrixPoly ex2Poly X - tf.evalPadded X| } < 4096 * ((N : ℝ) ^ L)⁻¹ := by
  have hMain :=
    exists_transformer_approx_colSymmetricPoly_of_posSupportCoeffs_sSup
      (by decide : 0 < 2) (by decide : 0 < 4) hN hL ex2Poly
      isColSymmetricExactDegPoly_ex2Poly hasPosSupportCoeffs_ex2Poly
      (le_of_eq sSup_abs_evalMatrixPoly_ex2Poly_eq_one)
  have hW_eq : 12 * (2 * 2) ^ 4 * N = 3072 * N := by ring
  have hDep_eq : 2 * 4 * L + 3 * 4 = 8 * L + 12 := by ring
  have h8_eq : (8 : ℝ) ^ 4 = 4096 := by norm_num
  rw [← hW_eq, ← hDep_eq]
  obtain ⟨tf, hW, hDep, hSingle, hDim, hAttn, hParam, hBound, hSup⟩ := hMain
  refine ⟨tf, hW, hDep, hSingle, hDim, hAttn, hParam, ?_, ?_⟩
  · intro X hX
    simpa [h8_eq] using hBound X hX
  · simpa [h8_eq] using hSup

end Papers.arxiv_2502_11467

end
