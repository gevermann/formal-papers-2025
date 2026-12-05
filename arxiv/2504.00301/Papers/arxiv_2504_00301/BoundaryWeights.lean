module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjay Ramassamy, Benjamin Terlat,
   "Wall-crossing phenomenon for the liquid bin model", arXiv:2504.00301,
   https://arxiv.org/abs/2504.00301, DOI: https://doi.org/10.4171/aihpd/237. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_00301.LinearSystem

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Edge Partial Sums, Boundary Inequality Conditions, and Triangular Step Solvers

This module formalizes the rational combinations and linear-in-$\underline{d}$ structure of
Section 5.1 (lines 1201–1222, 1315–1342) and the continuous upper-triangular step-system solver
used across Section 5 of `arXiv:2504.00301`, under standard Lean axioms:

1. **Interval and edge partial sums $Z_{i,j}$ and $Z_{i,j}^{(G)}$**: `zIntervalSum`, `edgeZSum`,
   `edgeZRaw`, and `edgeZFormula`, nested-edge monotonicity and strict monotonicity, location
   scaling, continuity up to $p_N = 0$, and $p_N = 0$ truncation identities.
2. **Edge-inequality conditions $(C_S^{\mathcal{R}})$**: `EdgeRelCondRaw` and `EdgeRelCond` for
   arbitrary binary relations $\mathcal{R}$, set/relation monotonicity, location-scaling
   invariance, and $p_N = 0$ lift lemmas.
3. **Modified rational functions $\tilde{Z}_{i,j}^{(G)}$ and rate-only linear coefficients**:
   `tildeEdgeZDenomRaw`, `tildeEdgeZDenom`, `tildeEdgeZRaw`, and `tildeEdgeZFormula`, sign
   equivalence with $Z_{i,j}^{(G)}$, closed
   ratio representation, rate-only linear coefficients `f1CoeffRaw`,
   `f1Coeff`, `fEdgeCoeffRaw`, and `fEdgeCoeff`, nonnegativity, strict positivity on diagonal
   indices, continuity, and
   genuine-carrier zero-coefficient witnesses.
4. **Upper-triangular $\underline{d}$-system solver**: `solveStepRaw`, proving unique solvability
   and joint continuity in $(p, c_0, c, d_{\mathrm{free}})$ up to $p_N = 0$ whenever
   `DirectedEdge.src` is injective on the active edge set $A$.

## Main declarations

- `Papers.arxiv_2504_00301.zIntervalSum`, `Papers.arxiv_2504_00301.edgeZSum`,
  `Papers.arxiv_2504_00301.edgeZRaw`, `Papers.arxiv_2504_00301.edgeZFormula`
- `Papers.arxiv_2504_00301.edgeZSum_mono_of_nonneg`,
  `Papers.arxiv_2504_00301.edgeZSum_strictMono_of_pos`
- `Papers.arxiv_2504_00301.EdgeRelCondRaw`, `Papers.arxiv_2504_00301.EdgeRelCond`
- `Papers.arxiv_2504_00301.tildeEdgeZDenomRaw`, `Papers.arxiv_2504_00301.tildeEdgeZRaw`,
  `Papers.arxiv_2504_00301.tildeEdgeZFormula`, `Papers.arxiv_2504_00301.tildeEdgeZRaw_eq_div`
- `Papers.arxiv_2504_00301.f1CoeffRaw`, `Papers.arxiv_2504_00301.f1Coeff`,
  `Papers.arxiv_2504_00301.fEdgeCoeffRaw`, `Papers.arxiv_2504_00301.fEdgeCoeff`
- `Papers.arxiv_2504_00301.f1Coeff_empty_two_one`,
  `Papers.arxiv_2504_00301.fEdgeCoeff_complete_three_zero_one_two`
- `Papers.arxiv_2504_00301.solveStepRaw`, `Papers.arxiv_2504_00301.eq_solveStepRaw_iff`,
  `Papers.arxiv_2504_00301.existsUnique_step_linear_system`,
  `Papers.arxiv_2504_00301.continuousOn_solveStepRaw`

## Source correspondence

- `main.tex`:
  - Section 5.1 (lines 1201–1222): `zIntervalSum`, `edgeZSum`, `edgeZRaw`, `edgeZFormula`,
    `EdgeRelCondRaw`, `EdgeRelCond`.
  - `\label{eq:defZij}`, `\label{rem:samesign}` (lines 1315–1324): `tildeEdgeZDenomRaw`,
    `tildeEdgeZDenom`, `tildeEdgeZRaw`, `tildeEdgeZFormula`, `zRaw_zero_sub_tildeEdgeZRaw`,
    `tildeEdgeZFormula_lt_zFormula_zero_iff`, `zFormula_zero_lt_tildeEdgeZFormula_iff`,
    `tildeEdgeZFormula_eq_zFormula_zero_iff`.
  - `\label{rem:positivecoeffs}`, `\label{eq:Zfijm}`
    (lines 1326–1341): `tildeEdgeZRaw_eq_div`, `tildeEdgeZFormula_eq_div`, `f1CoeffRaw`, `f1Coeff`,
    `fEdgeCoeffRaw`, `fEdgeCoeff`, `zRaw_zero_eq_sum_f1CoeffRaw`,
    `tildeEdgeZRaw_eq_sum_fEdgeCoeffRaw`, `f1Coeff_zero_pos`, `fEdgeCoeff_succ_src_pos`.
  - `\label{proposition:interiorAndClosure}`, `\label{lemma:step3}`
    (lines 1392–1398, 1593–1613, 1633–1644): `solveStepRaw`, `eq_solveStepRaw_iff`,
    `existsUnique_step_linear_system`, `continuousOn_solveStepRaw`.

## Formalization Notes

In Remark 5.7 (`\label{rem:positivecoeffs}`, line 1340), the linear coefficients
$f_{1,l}^{(G)}(\underline{p})$ and $f_{i,j,l}^{(G)}(\underline{p})$ are stated in prose to be
positive for all $l$ and $\underline{p}$. Formally, they are nonnegative for all $l$
(`f1Coeff_nonneg`, `fEdgeCoeff_nonneg`) and strictly positive on the diagonal indices $l = 1$ and
$l = i + 1$ (`f1Coeff_zero_pos`, `fEdgeCoeff_succ_src_pos`), while off-diagonal entries can vanish
on genuine downward closed graphs — both on disconnected graphs (`f1Coeff_empty_two_one`) and on
connected graphs such as $K_3$ (`fEdgeCoeff_complete_three_zero_one_two`). Nonnegativity plus
strict diagonal positivity is the exact property used in all triangularity arguments in Section 5.
-/

public section

namespace Papers.arxiv_2504_00301

open Function Set Topology

/-! ### 1. Interval and edge partial sums $Z_{i,j}$ and $Z_{i,j}^{(G)}$ -/

noncomputable section EdgePartialSums

/-- Interval sum $\sum_{i \le k < j} z_k$ of a vector `z : Fin N → ℝ` over `ℕ` bounds `i, j`
(corresponding in 1-indexed notation to $Z_{i,j} = z_{i+1} + \dots + z_j$, vanishing when
$j \le i$). -/
def zIntervalSum {N : ℕ} (z : Fin N → ℝ) (i j : ℕ) : ℝ :=
  ∑ k : Fin N with i ≤ k.val ∧ k.val < j, z k

/-- Definitional formula for `zIntervalSum`. -/
theorem zIntervalSum_def {N : ℕ} (z : Fin N → ℝ) (i j : ℕ) :
    zIntervalSum z i j = ∑ k : Fin N with i ≤ k.val ∧ k.val < j, z k := by rfl

/-- When `j ≤ i`, the interval sum `zIntervalSum z i j` vanishes. -/
theorem zIntervalSum_of_ge {N : ℕ} (z : Fin N → ℝ) {i j : ℕ} (h : j ≤ i) :
    zIntervalSum z i j = 0 := by
  rw [zIntervalSum_def]
  exact Finset.sum_eq_zero fun k hk ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    omega

@[simp, grind =]
theorem zIntervalSum_self {N : ℕ} (z : Fin N → ℝ) (i : ℕ) : zIntervalSum z i i = 0 :=
  zIntervalSum_of_ge z le_rfl

@[simp, grind =]
theorem zIntervalSum_succ {N : ℕ} (z : Fin N → ℝ) (k : Fin N) :
    zIntervalSum z k.val (k.val + 1) = z k := by
  rw [zIntervalSum_def, show (Finset.univ.filter fun l : Fin N ↦ k.val ≤ l.val ∧
      l.val < k.val + 1) = {k} by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
    omega, Finset.sum_singleton]

/-- Prefix interval sum `zIntervalSum z 0 (k.val + 1)` equals $\sum_{l \le k} z_l$. -/
theorem zIntervalSum_zero_succ {N : ℕ} (z : Fin N → ℝ) (k : Fin N) :
    zIntervalSum z 0 (k.val + 1) = ∑ l : Fin N with l ≤ k, z l := by
  rw [zIntervalSum_def]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext l
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
  omega

/-- Adjacent interval additivity of `zIntervalSum` for `i ≤ m ≤ j`. -/
theorem zIntervalSum_add_adjacent {N : ℕ} (z : Fin N → ℝ) {i m j : ℕ} (him : i ≤ m)
    (hmj : m ≤ j) : zIntervalSum z i m + zIntervalSum z m j = zIntervalSum z i j := by
  rw [zIntervalSum_def, zIntervalSum_def, zIntervalSum_def, ← Finset.sum_union]
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · refine Finset.disjoint_left.mpr fun k hk1 hk2 ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
    omega

/-- Nonnegativity of `zIntervalSum` when all entries of `z` are nonnegative. -/
theorem zIntervalSum_nonneg {N : ℕ} {z : Fin N → ℝ} (hz : ∀ k, 0 ≤ z k) (i j : ℕ) :
    0 ≤ zIntervalSum z i j :=
  Finset.sum_nonneg fun k _ ↦ hz k

/-- Partial sum $\sum_{e.\mathrm{src} < k \le e.\mathrm{dst}} z_k$ of a vector `z : Fin N → ℝ`
along a directed edge `e : DirectedEdge N`. -/
def edgeZSum {N : ℕ} (z : Fin N → ℝ) (e : DirectedEdge N) : ℝ :=
  ∑ k : Fin N with e.src < k ∧ k ≤ e.dst, z k

/-- Definitional formula for `edgeZSum`. -/
theorem edgeZSum_def {N : ℕ} (z : Fin N → ℝ) (e : DirectedEdge N) :
    edgeZSum z e = ∑ k : Fin N with e.src < k ∧ k ≤ e.dst, z k := by rfl

/-- Compatibility between `edgeZSum` and `zIntervalSum`. -/
theorem edgeZSum_eq_zIntervalSum {N : ℕ} (z : Fin N → ℝ) (e : DirectedEdge N) :
    edgeZSum z e = zIntervalSum z (e.src.val + 1) (e.dst.val + 1) := by
  rw [edgeZSum_def, zIntervalSum_def]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def]
  omega

/-- On a consecutive edge `(i, i + 1)`, `edgeZSum z e` reduces to `z e.dst`. -/
theorem edgeZSum_of_dst_eq_succ {N : ℕ} (z : Fin N → ℝ) {e : DirectedEdge N}
    (h : e.dst.val = e.src.val + 1) : edgeZSum z e = z e.dst := by
  rw [edgeZSum_eq_zIntervalSum, ← h, zIntervalSum_succ]

/-- Extending the destination of an edge from `j` to `j + 1` adds `z e₂.dst` to `edgeZSum`. -/
theorem edgeZSum_of_src_eq_of_dst_eq_succ {N : ℕ} (z : Fin N → ℝ) {e₁ e₂ : DirectedEdge N}
    (hsrc : e₂.src = e₁.src) (hdst : e₂.dst.val = e₁.dst.val + 1) :
    edgeZSum z e₂ = edgeZSum z e₁ + z e₂.dst := by
  have hlt := Fin.lt_def.mp e₁.src_lt_dst
  rw [edgeZSum_eq_zIntervalSum, edgeZSum_eq_zIntervalSum, hsrc,
    ← zIntervalSum_add_adjacent z (m := e₁.dst.val + 1) (by omega) (by omega),
    show e₂.dst.val + 1 = (e₂.dst.val) + 1 from rfl, hdst]
  rw [show e₁.dst.val + 1 = e₂.dst.val from hdst.symm, zIntervalSum_succ]

/-- Monotonicity of `edgeZSum` under the nesting order `e₁ ≤ e₂` when `z` is nonnegative. -/
theorem edgeZSum_mono_of_nonneg {N : ℕ} {z : Fin N → ℝ} (hz : ∀ k, 0 ≤ z k)
    {e₁ e₂ : DirectedEdge N} (hle : e₁ ≤ e₂) : edgeZSum z e₁ ≤ edgeZSum z e₂ := by
  rw [edgeZSum_def, edgeZSum_def]
  rw [DirectedEdge.le_iff] at hle
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) fun k _ _ ↦ hz k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  exact ⟨hle.1.trans_lt hk.1, hk.2.trans hle.2⟩

/-- Strict monotonicity of `edgeZSum` under strict nesting `e₁ < e₂` when `z` is strictly
positive. -/
theorem edgeZSum_strictMono_of_pos {N : ℕ} {z : Fin N → ℝ} (hz : ∀ k, 0 < z k)
    {e₁ e₂ : DirectedEdge N} (hlt : e₁ < e₂) : edgeZSum z e₁ < edgeZSum z e₂ := by
  rw [edgeZSum_def, edgeZSum_def]
  rw [DirectedEdge.lt_iff] at hlt
  have hsub : (Finset.univ.filter fun k : Fin N ↦ e₁.src < k ∧ k ≤ e₁.dst) ⊆
      (Finset.univ.filter fun k : Fin N ↦ e₂.src < k ∧ k ≤ e₂.dst) := fun k hk ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact ⟨hlt.1.1.trans_lt hk.1, hk.2.trans hlt.1.2⟩
  rcases hlt.2 with hsrc_lt | hdst_lt
  · exact Finset.sum_lt_sum_of_subset hsub
      (i := e₁.src)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsrc_lt, e₁.src_lt_dst.le.trans hlt.1.2⟩)
      (by simp)
      (hz e₁.src)
      (fun k _ _ ↦ (hz k).le)
  · exact Finset.sum_lt_sum_of_subset hsub
      (i := e₂.dst)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hlt.1.1.trans_lt e₁.src_lt_dst).trans hdst_lt, le_rfl⟩)
      (by simp [not_le.mpr hdst_lt])
      (hz e₂.dst)
      (fun k _ _ ↦ (hz k).le)

/-- Raw edge partial sum $Z_{i,j}^{(G)}(a, p) = \sum_{e.\mathrm{src} < k \le e.\mathrm{dst}}
z_k^{(G)}(a, p)$. -/
def edgeZRaw {N : ℕ} (G : DCGraph N) (hN : 0 < N) (a p : Fin N → ℝ) (e : DirectedEdge N) : ℝ :=
  ∑ k : Fin N with e.src < k ∧ k ≤ e.dst, zRaw G hN a p k

/-- Definitional formula for `edgeZRaw`. -/
theorem edgeZRaw_def {N : ℕ} (G : DCGraph N) (hN : 0 < N) (a p : Fin N → ℝ)
    (e : DirectedEdge N) :
    edgeZRaw G hN a p e = ∑ k : Fin N with e.src < k ∧ k ≤ e.dst, zRaw G hN a p k := by rfl

/-- `edgeZRaw` equals `edgeZSum (zRaw G hN a p) e`. -/
theorem edgeZRaw_eq_edgeZSum {N : ℕ} (G : DCGraph N) (hN : 0 < N) (a p : Fin N → ℝ)
    (e : DirectedEdge N) : edgeZRaw G hN a p e = edgeZSum (zRaw G hN a p) e := by rfl

/-- Edge partial sum $Z_{i,j}^{(G)}(\underline{a}, \underline{p})$ on `ParamSpace N`. -/
def edgeZFormula {N : ℕ} (G : DCGraph N) (w : ParamSpace N) (hN : 0 < N)
    (e : DirectedEdge N) : ℝ :=
  edgeZRaw G hN w.loc w.rate e

/-- Definitional formula for `edgeZFormula`. -/
theorem edgeZFormula_def {N : ℕ} (G : DCGraph N) (w : ParamSpace N) (hN : 0 < N)
    (e : DirectedEdge N) : edgeZFormula G w hN e = edgeZRaw G hN w.loc w.rate e := by rfl

/-- `edgeZFormula` equals `edgeZSum (zFormula G w hN) e`. -/
theorem edgeZFormula_eq_edgeZSum {N : ℕ} (G : DCGraph N) (w : ParamSpace N) (hN : 0 < N)
    (e : DirectedEdge N) : edgeZFormula G w hN e = edgeZSum (zFormula G w hN) e := by
  rw [edgeZFormula_def, edgeZRaw_def, edgeZSum_def]
  exact Finset.sum_congr rfl fun k _ ↦ (zFormula_def G w hN k).symm

/-- Explicit sum representation of `edgeZFormula`. -/
theorem edgeZFormula_eq_sum {N : ℕ} (G : DCGraph N) (w : ParamSpace N) (hN : 0 < N)
    (e : DirectedEdge N) :
    edgeZFormula G w hN e = ∑ k : Fin N with e.src < k ∧ k ≤ e.dst, zFormula G w hN k := by
  rw [edgeZFormula_eq_edgeZSum, edgeZSum_def]

/-- Monotonicity of `edgeZFormula` under nesting `e₁ ≤ e₂` whenever `zFormula G w hN` is
nonnegative. -/
theorem edgeZFormula_mono_of_nonneg {N : ℕ} {G : DCGraph N} {w : ParamSpace N} {hN : 0 < N}
    (hz : ∀ k, 0 ≤ zFormula G w hN k) {e₁ e₂ : DirectedEdge N} (hle : e₁ ≤ e₂) :
    edgeZFormula G w hN e₁ ≤ edgeZFormula G w hN e₂ := by
  rw [edgeZFormula_eq_edgeZSum, edgeZFormula_eq_edgeZSum]
  exact edgeZSum_mono_of_nonneg hz hle

/-- Strict monotonicity of `edgeZFormula` under strict nesting `e₁ < e₂` whenever
`zFormula G w hN` is strictly positive. -/
theorem edgeZFormula_strictMono_of_pos {N : ℕ} {G : DCGraph N} {w : ParamSpace N} {hN : 0 < N}
    (hz : ∀ k, 0 < zFormula G w hN k) {e₁ e₂ : DirectedEdge N} (hlt : e₁ < e₂) :
    edgeZFormula G w hN e₁ < edgeZFormula G w hN e₂ := by
  rw [edgeZFormula_eq_edgeZSum, edgeZFormula_eq_edgeZSum]
  exact edgeZSum_strictMono_of_pos hz hlt

/-- Linear homogeneity of `edgeZRaw` under location rescaling $a \mapsto c \cdot a$. -/
theorem edgeZRaw_smul_loc {N : ℕ} (G : DCGraph N) (hN : 0 < N) (c : ℝ) (a p : Fin N → ℝ)
    (e : DirectedEdge N) : edgeZRaw G hN (c • a) p e = c * edgeZRaw G hN a p e := by
  rw [edgeZRaw_def, edgeZRaw_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ zRaw_smul_loc G hN c a p k

@[simp, grind =]
theorem edgeZFormula_scaleLoc {N : ℕ} (G : DCGraph N) (c : ℝ) (hc : 0 < c) (w : ParamSpace N)
    (hN : 0 < N) (e : DirectedEdge N) :
    edgeZFormula G (w.scaleLoc c hc) hN e = c * edgeZFormula G w hN e := by
  rw [edgeZFormula_def, ParamSpace.scaleLoc_loc, ParamSpace.scaleLoc_rate, edgeZRaw_smul_loc,
    edgeZFormula_def]

@[simp, grind =]
theorem edgeZFormula_ofStepRate {N : ℕ} (G : DCGraph N) (d p : Fin N → ℝ) (hd : ∀ k, 0 < d k)
    (hp : ∀ k, 0 < p k) (hN : 0 < N) (e : DirectedEdge N) :
    edgeZFormula G (ParamSpace.ofStepRate d p hd hp) hN e =
      edgeZRaw G hN (partialSumDist d) p e := by
  rw [edgeZFormula_def, ParamSpace.ofStepRate_loc, ParamSpace.ofStepRate_rate]

/-- Continuity of `edgeZRaw` on
$\{(a, p) \in \mathbb{R}^N \times \mathbb{R}^N \mid p_0 > 0 \land \forall k, p_k \ge 0\}$. -/
theorem continuousOn_edgeZRaw {N : ℕ} (G : DCGraph N) (hN : 0 < N) (e : DirectedEdge N) :
    ContinuousOn (fun ap : (Fin N → ℝ) × (Fin N → ℝ) ↦ edgeZRaw G hN ap.1 ap.2 e)
      {ap | 0 < ap.2 ⟨0, hN⟩ ∧ ∀ k, 0 ≤ ap.2 k} :=
  continuousOn_finsetSum _ fun k _ ↦ continuousOn_zRaw G hN k

/-- Continuity of `edgeZRaw` up to the $p_N = 0$ boundary ($1 < N$). -/
theorem continuousOn_edgeZRaw_boundary {N : ℕ} (G : DCGraph N) (hN1 : 1 < N)
    (e : DirectedEdge N) :
    ContinuousOn
      (fun ap : (Fin N → ℝ) × (Fin N → ℝ) ↦ edgeZRaw G (Nat.zero_lt_of_lt hN1) ap.1 ap.2 e)
      {ap | ∀ j : Fin N, if j.val + 1 < N then 0 < ap.2 j else 0 ≤ ap.2 j} :=
  continuousOn_finsetSum _ fun k _ ↦ continuousOn_zRaw_boundary G hN1 k

/-- Continuity of `edgeZFormula` on `ParamSpace N`. -/
theorem continuous_edgeZFormula {N : ℕ} (G : DCGraph N) (hN : 0 < N) (e : DirectedEdge N) :
    Continuous (fun w : ParamSpace N ↦ edgeZFormula G w hN e) := by
  simp_rw [edgeZFormula_eq_sum]
  exact continuous_finsetSum _ fun k _ ↦ continuous_zFormula G hN k

/-- Truncation of `edgeZRaw` on edges in the first $N$ vertices when $p_{N+1} = 0$ ($0 < N$). -/
theorem edgeZRaw_castSucc_of_last_eq_zero {N : ℕ} (G : DCGraph (N + 1)) (hN : 0 < N)
    (a : Fin (N + 1) → ℝ) {p : Fin (N + 1) → ℝ} (hp_last : p (Fin.last N) = 0)
    (e : DirectedEdge N) :
    edgeZRaw G (Nat.succ_pos N) a p e.castSucc =
      edgeZRaw G.restrictInit hN (initVec a) (initVec p) e := by
  rw [edgeZRaw_def, edgeZRaw_def, Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_castSucc]
  simp only [DirectedEdge.src_castSucc, DirectedEdge.dst_castSucc,
    Fin.castSucc_lt_castSucc_iff, Fin.castSucc_le_castSucc_iff]
  rw [ite_eq_right (fun h ↦ (Fin.castSucc_lt_last e.dst).not_ge h.2), add_zero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs
  · exact zRaw_castSucc_of_last_eq_zero G hN a hp_last k
  · rfl

/-- Decomposition of `edgeZRaw` on an edge `(i.castSucc, Fin.last N)` when $p_{N+1} = 0$
($0 < N$). -/
theorem edgeZRaw_last_of_last_eq_zero {N : ℕ} (G : DCGraph (N + 1)) (hN : 0 < N)
    (a : Fin (N + 1) → ℝ) {p : Fin (N + 1) → ℝ} (hp_last : p (Fin.last N) = 0) (i : Fin N) :
    edgeZRaw G (Nat.succ_pos N) a p
        (DirectedEdge.mk' i.castSucc (Fin.last N) (Fin.castSucc_lt_last i)) =
      (∑ k : Fin N with i < k, zRaw G.restrictInit hN (initVec a) (initVec p) k) +
        stepDist a (Fin.last N) / cumRate (initVec p) ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ := by
  rw [edgeZRaw_def, Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_castSucc]
  simp only [DirectedEdge.src_mk', DirectedEdge.dst_mk', Fin.castSucc_lt_last, le_rfl, and_self,
    ↓reduceIte, Fin.le_last, and_true, Fin.castSucc_lt_castSucc_iff,
    zRaw_last_of_last_eq_zero G hN a hp_last]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs
  · exact zRaw_castSucc_of_last_eq_zero G hN a hp_last k
  · rfl

end EdgePartialSums

/-! ### 2. Edge-inequality conditions $(C_S^{\mathcal{R}})$ -/

section EdgeRelationConditions

/-- Raw edge-inequality condition $(C_S^{\mathcal{R}})$ on $a, p : \mathrm{Fin}\,N \to \mathbb{R}$:
for every $e \in S$, $\mathcal{R}(z_1^{(G)}(a, p), Z_e^{(G)}(a, p))$ holds. -/
def EdgeRelCondRaw {N : ℕ} (G : DCGraph N) (hN : 0 < N) (a p : Fin N → ℝ)
    (S : Finset (DirectedEdge N)) (R : ℝ → ℝ → Prop) : Prop :=
  ∀ e ∈ S, R (zRaw G hN a p ⟨0, hN⟩) (edgeZRaw G hN a p e)

/-- Definitional formula for `EdgeRelCondRaw`. -/
theorem edgeRelCondRaw_def {N : ℕ} (G : DCGraph N) (hN : 0 < N) (a p : Fin N → ℝ)
    (S : Finset (DirectedEdge N)) (R : ℝ → ℝ → Prop) :
    EdgeRelCondRaw G hN a p S R =
      ∀ e ∈ S, R (zRaw G hN a p ⟨0, hN⟩) (edgeZRaw G hN a p e) := by rfl

@[simp, grind =]
theorem edgeRelCondRaw_iff {N : ℕ} {G : DCGraph N} {hN : 0 < N} {a p : Fin N → ℝ}
    {S : Finset (DirectedEdge N)} {R : ℝ → ℝ → Prop} :
    EdgeRelCondRaw G hN a p S R ↔
      ∀ e ∈ S, R (zRaw G hN a p ⟨0, hN⟩) (edgeZRaw G hN a p e) := Iff.rfl

/-- Edge-inequality condition $(C_S^{\mathcal{R}})$ on `ParamSpace N`: for every $e \in S$,
$\mathcal{R}(z_1^{(G)}(w), Z_e^{(G)}(w))$ holds. -/
def EdgeRelCond {N : ℕ} (G : DCGraph N) (w : ParamSpace N) (hN : 0 < N)
    (S : Finset (DirectedEdge N)) (R : ℝ → ℝ → Prop) : Prop :=
  ∀ e ∈ S, R (zFormula G w hN ⟨0, hN⟩) (edgeZFormula G w hN e)

/-- Definitional formula for `EdgeRelCond`. -/
theorem edgeRelCond_def {N : ℕ} (G : DCGraph N) (w : ParamSpace N) (hN : 0 < N)
    (S : Finset (DirectedEdge N)) (R : ℝ → ℝ → Prop) :
    EdgeRelCond G w hN S R =
      ∀ e ∈ S, R (zFormula G w hN ⟨0, hN⟩) (edgeZFormula G w hN e) := by rfl

@[simp, grind =]
theorem edgeRelCond_iff {N : ℕ} {G : DCGraph N} {w : ParamSpace N} {hN : 0 < N}
    {S : Finset (DirectedEdge N)} {R : ℝ → ℝ → Prop} :
    EdgeRelCond G w hN S R ↔
      ∀ e ∈ S, R (zFormula G w hN ⟨0, hN⟩) (edgeZFormula G w hN e) := Iff.rfl

/-- Compatibility between `EdgeRelCond` and `EdgeRelCondRaw`. -/
theorem edgeRelCond_iff_raw {N : ℕ} (G : DCGraph N) (w : ParamSpace N) (hN : 0 < N)
    (S : Finset (DirectedEdge N)) (R : ℝ → ℝ → Prop) :
    EdgeRelCond G w hN S R ↔ EdgeRelCondRaw G hN w.loc w.rate S R := by
  simp only [edgeRelCond_iff, edgeRelCondRaw_iff, zFormula_def, edgeZFormula_def]

/-- Every graph and parameter point satisfies `EdgeRelCond` on the empty edge set. -/
theorem edgeRelCond_empty {N : ℕ} (G : DCGraph N) (w : ParamSpace N) (hN : 0 < N)
    (R : ℝ → ℝ → Prop) : EdgeRelCond G w hN ∅ R := by simp

/-- Union decomposition of `EdgeRelCond`. -/
theorem edgeRelCond_union {N : ℕ} (G : DCGraph N) (w : ParamSpace N) (hN : 0 < N)
    (S₁ S₂ : Finset (DirectedEdge N)) (R : ℝ → ℝ → Prop) :
    EdgeRelCond G w hN (S₁ ∪ S₂) R ↔
      EdgeRelCond G w hN S₁ R ∧ EdgeRelCond G w hN S₂ R := by
  simp only [edgeRelCond_iff, Finset.mem_union, or_imp, forall_and]

/-- Antitonicity of `EdgeRelCond` in the edge set `S`. -/
theorem edgeRelCond_mono_set {N : ℕ} {G : DCGraph N} {w : ParamSpace N} {hN : 0 < N}
    {S₁ S₂ : Finset (DirectedEdge N)} {R : ℝ → ℝ → Prop} (hsub : S₁ ⊆ S₂)
    (h : EdgeRelCond G w hN S₂ R) : EdgeRelCond G w hN S₁ R :=
  fun e he ↦ h e (hsub he)

/-- Monotonicity of `EdgeRelCond` in the binary relation `R`. -/
theorem edgeRelCond_mono_rel {N : ℕ} {G : DCGraph N} {w : ParamSpace N} {hN : 0 < N}
    {S : Finset (DirectedEdge N)} {R₁ R₂ : ℝ → ℝ → Prop}
    (hrel : ∀ x y, R₁ x y → R₂ x y) (h : EdgeRelCond G w hN S R₁) :
    EdgeRelCond G w hN S R₂ :=
  fun e he ↦ hrel _ _ (h e he)

/-- Unfolding of $(C_S^>)$ (`(· > ·)`). -/
theorem edgeRelCond_gt_iff {N : ℕ} (G : DCGraph N) (w : ParamSpace N) (hN : 0 < N)
    (S : Finset (DirectedEdge N)) :
    EdgeRelCond G w hN S (· > ·) ↔
      ∀ e ∈ S, edgeZFormula G w hN e < zFormula G w hN ⟨0, hN⟩ := Iff.rfl

/-- Unfolding of $(C_S^<)$ (`(· < ·)`). -/
theorem edgeRelCond_lt_iff {N : ℕ} (G : DCGraph N) (w : ParamSpace N) (hN : 0 < N)
    (S : Finset (DirectedEdge N)) :
    EdgeRelCond G w hN S (· < ·) ↔
      ∀ e ∈ S, zFormula G w hN ⟨0, hN⟩ < edgeZFormula G w hN e := Iff.rfl

/-- Unfolding of $(C_S^\ge)$ (`(· ≥ ·)`). -/
theorem edgeRelCond_ge_iff {N : ℕ} (G : DCGraph N) (w : ParamSpace N) (hN : 0 < N)
    (S : Finset (DirectedEdge N)) :
    EdgeRelCond G w hN S (· ≥ ·) ↔
      ∀ e ∈ S, edgeZFormula G w hN e ≤ zFormula G w hN ⟨0, hN⟩ := Iff.rfl

/-- Unfolding of $(C_S^\le)$ (`(· ≤ ·)`). -/
theorem edgeRelCond_le_iff {N : ℕ} (G : DCGraph N) (w : ParamSpace N) (hN : 0 < N)
    (S : Finset (DirectedEdge N)) :
    EdgeRelCond G w hN S (· ≤ ·) ↔
      ∀ e ∈ S, zFormula G w hN ⟨0, hN⟩ ≤ edgeZFormula G w hN e := Iff.rfl

/-- Unfolding of $(C_S^=)$ (`(· = ·)`). -/
theorem edgeRelCond_eq_iff {N : ℕ} (G : DCGraph N) (w : ParamSpace N) (hN : 0 < N)
    (S : Finset (DirectedEdge N)) :
    EdgeRelCond G w hN S (· = ·) ↔
      ∀ e ∈ S, zFormula G w hN ⟨0, hN⟩ = edgeZFormula G w hN e := Iff.rfl

/-- Positive location rescaling preserves `EdgeRelCond` for any positively homogeneous relation. -/
theorem edgeRelCond_scaleLoc_iff {N : ℕ} (G : DCGraph N) (c : ℝ) (hc : 0 < c) (w : ParamSpace N)
    (hN : 0 < N) (S : Finset (DirectedEdge N)) {R : ℝ → ℝ → Prop}
    (hR : ∀ x y : ℝ, R (c * x) (c * y) ↔ R x y) :
    EdgeRelCond G (w.scaleLoc c hc) hN S R ↔ EdgeRelCond G w hN S R := by
  simp only [edgeRelCond_iff, zFormula_scaleLoc, edgeZFormula_scaleLoc, hR]

/-- Positive location rescaling preserves `EdgeRelCond ... (· > ·)`. -/
theorem edgeRelCond_scaleLoc_gt {N : ℕ} (G : DCGraph N) (c : ℝ) (hc : 0 < c) (w : ParamSpace N)
    (hN : 0 < N) (S : Finset (DirectedEdge N)) :
    EdgeRelCond G (w.scaleLoc c hc) hN S (· > ·) ↔ EdgeRelCond G w hN S (· > ·) :=
  edgeRelCond_scaleLoc_iff G c hc w hN S fun _ _ ↦ mul_lt_mul_iff_right₀ hc

/-- Positive location rescaling preserves `EdgeRelCond ... (· < ·)`. -/
theorem edgeRelCond_scaleLoc_lt {N : ℕ} (G : DCGraph N) (c : ℝ) (hc : 0 < c) (w : ParamSpace N)
    (hN : 0 < N) (S : Finset (DirectedEdge N)) :
    EdgeRelCond G (w.scaleLoc c hc) hN S (· < ·) ↔ EdgeRelCond G w hN S (· < ·) :=
  edgeRelCond_scaleLoc_iff G c hc w hN S fun _ _ ↦ mul_lt_mul_iff_right₀ hc

/-- Positive location rescaling preserves `EdgeRelCond ... (· ≥ ·)`. -/
theorem edgeRelCond_scaleLoc_ge {N : ℕ} (G : DCGraph N) (c : ℝ) (hc : 0 < c) (w : ParamSpace N)
    (hN : 0 < N) (S : Finset (DirectedEdge N)) :
    EdgeRelCond G (w.scaleLoc c hc) hN S (· ≥ ·) ↔ EdgeRelCond G w hN S (· ≥ ·) :=
  edgeRelCond_scaleLoc_iff G c hc w hN S fun _ _ ↦ mul_le_mul_iff_right₀ hc

/-- Positive location rescaling preserves `EdgeRelCond ... (· ≤ ·)`. -/
theorem edgeRelCond_scaleLoc_le {N : ℕ} (G : DCGraph N) (c : ℝ) (hc : 0 < c) (w : ParamSpace N)
    (hN : 0 < N) (S : Finset (DirectedEdge N)) :
    EdgeRelCond G (w.scaleLoc c hc) hN S (· ≤ ·) ↔ EdgeRelCond G w hN S (· ≤ ·) :=
  edgeRelCond_scaleLoc_iff G c hc w hN S fun _ _ ↦ mul_le_mul_iff_right₀ hc

/-- Positive location rescaling preserves `EdgeRelCond ... (· = ·)`. -/
theorem edgeRelCond_scaleLoc_eq {N : ℕ} (G : DCGraph N) (c : ℝ) (hc : 0 < c) (w : ParamSpace N)
    (hN : 0 < N) (S : Finset (DirectedEdge N)) :
    EdgeRelCond G (w.scaleLoc c hc) hN S (· = ·) ↔ EdgeRelCond G w hN S (· = ·) :=
  edgeRelCond_scaleLoc_iff G c hc w hN S fun _ _ ↦ mul_right_inj' hc.ne'

/-- When $p_{N+1} = 0$ ($0 < N$), `EdgeRelCondRaw` on lifted edges `S.image DirectedEdge.castSucc`
coincides with `EdgeRelCondRaw` on `G.restrictInit` with truncated parameters. -/
theorem edgeRelCondRaw_castSucc_iff_of_last_eq_zero {N : ℕ} (G : DCGraph (N + 1)) (hN : 0 < N)
    (a : Fin (N + 1) → ℝ) {p : Fin (N + 1) → ℝ} (hp_last : p (Fin.last N) = 0)
    (S : Finset (DirectedEdge N)) (R : ℝ → ℝ → Prop) :
    EdgeRelCondRaw G (Nat.succ_pos N) a p (S.image DirectedEdge.castSucc) R ↔
      EdgeRelCondRaw G.restrictInit hN (initVec a) (initVec p) S R := by
  have h0_eq : (⟨0, Nat.succ_pos N⟩ : Fin (N + 1)) = (⟨0, hN⟩ : Fin N).castSucc := rfl
  simp only [edgeRelCondRaw_iff, Finset.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, h0_eq, zRaw_castSucc_of_last_eq_zero G hN a hp_last ⟨0, hN⟩,
    edgeZRaw_castSucc_of_last_eq_zero G hN a hp_last]

end EdgeRelationConditions

/-! ### 3. Modified rational functions $\tilde{Z}_{i,j}^{(G)}$ and rate-only coefficients -/

noncomputable section ModifiedEdgeWeights

/-- Raw denominator
$1 + \sum_{e.\mathrm{src} < k \le e.\mathrm{dst}} \sum_{k \le l} \Gamma^{(G)}_{k,l}(p)
(q_{b_G(l)} - q_{b_G(l-1)}) / q_{b_G(l-1)}$ of $\tilde{Z}_{i,j}^{(G)}$. -/
def tildeEdgeZDenomRaw {N : ℕ} (G : DCGraph N) (p : Fin N → ℝ) (e : DirectedEdge N) : ℝ :=
  1 + ∑ k : Fin N with e.src < k ∧ k ≤ e.dst,
    ∑ l : Fin N with k ≤ l,
      pathWeightRaw G p k l *
        ((cumRate p (G.rightEnd l) - cumRate p (G.prevRightEnd l)) / cumRate p (G.prevRightEnd l))

/-- Definitional formula for `tildeEdgeZDenomRaw`. -/
theorem tildeEdgeZDenomRaw_def {N : ℕ} (G : DCGraph N) (p : Fin N → ℝ) (e : DirectedEdge N) :
    tildeEdgeZDenomRaw G p e =
      1 + ∑ k : Fin N with e.src < k ∧ k ≤ e.dst,
        ∑ l : Fin N with k ≤ l,
          pathWeightRaw G p k l *
            ((cumRate p (G.rightEnd l) - cumRate p (G.prevRightEnd l)) /
              cumRate p (G.prevRightEnd l)) := by rfl

/-- Denominator of $\tilde{Z}_{i,j}^{(G)}$ on `ParamSpace N`. -/
def tildeEdgeZDenom {N : ℕ} (G : DCGraph N) (w : ParamSpace N) (e : DirectedEdge N) : ℝ :=
  tildeEdgeZDenomRaw G w.rate e

/-- Definitional formula for `tildeEdgeZDenom`. -/
theorem tildeEdgeZDenom_def {N : ℕ} (G : DCGraph N) (w : ParamSpace N) (e : DirectedEdge N) :
    tildeEdgeZDenom G w e = tildeEdgeZDenomRaw G w.rate e := by rfl

/-- Lower bound `1 ≤ tildeEdgeZDenomRaw G p e` whenever $p_0 > 0$ and all rates $p_m \ge 0$. -/
theorem one_le_tildeEdgeZDenomRaw {N : ℕ} (G : DCGraph N) {p : Fin N → ℝ} (hN : 0 < N)
    (hp0 : 0 < p ⟨0, hN⟩) (hp : ∀ m, 0 ≤ p m) (e : DirectedEdge N) :
    1 ≤ tildeEdgeZDenomRaw G p e := by
  rw [tildeEdgeZDenomRaw_def, le_add_iff_nonneg_right]
  refine Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦
    mul_nonneg (pathWeightRaw_nonneg G hN hp0 hp k l) ?_
  exact div_nonneg (sub_nonneg.mpr (cumRate_mono hp (G.prevRightEnd_le_rightEnd l)))
    (cumRate_pos_of_zero_pos hN hp0 hp (G.prevRightEnd l)).le

/-- Strict positivity of `tildeEdgeZDenomRaw G p e` whenever $p_0 > 0$ and all rates $p_m \ge 0$.
-/
theorem tildeEdgeZDenomRaw_pos {N : ℕ} (G : DCGraph N) {p : Fin N → ℝ} (hN : 0 < N)
    (hp0 : 0 < p ⟨0, hN⟩) (hp : ∀ m, 0 ≤ p m) (e : DirectedEdge N) :
    0 < tildeEdgeZDenomRaw G p e :=
  lt_of_lt_of_le zero_lt_one (one_le_tildeEdgeZDenomRaw G hN hp0 hp e)

/-- Lower bound `1 ≤ tildeEdgeZDenom G w e` on `ParamSpace N`. -/
theorem one_le_tildeEdgeZDenom {N : ℕ} (G : DCGraph N) (w : ParamSpace N) (e : DirectedEdge N) :
    1 ≤ tildeEdgeZDenom G w e :=
  one_le_tildeEdgeZDenomRaw G (Nat.zero_lt_of_lt e.src.isLt) (w.rate_pos _)
    (fun m ↦ (w.rate_pos m).le) e

/-- Strict positivity of `tildeEdgeZDenom G w e` on `ParamSpace N`. -/
theorem tildeEdgeZDenom_pos {N : ℕ} (G : DCGraph N) (w : ParamSpace N) (e : DirectedEdge N) :
    0 < tildeEdgeZDenom G w e :=
  lt_of_lt_of_le zero_lt_one (one_le_tildeEdgeZDenom G w e)

/-- Continuity of `tildeEdgeZDenomRaw` on
$\{p \in \mathbb{R}^N \mid p_0 > 0 \land \forall m, p_m \ge 0\}$. -/
theorem continuousOn_tildeEdgeZDenomRaw {N : ℕ} (G : DCGraph N) (hN : 0 < N)
    (e : DirectedEdge N) :
    ContinuousOn (fun p : Fin N → ℝ ↦ tildeEdgeZDenomRaw G p e)
      {p | 0 < p ⟨0, hN⟩ ∧ ∀ m, 0 ≤ p m} := by
  refine continuousOn_const.add (continuousOn_finsetSum _ fun k _ ↦
    continuousOn_finsetSum _ fun l _ ↦ (continuousOn_pathWeightRaw G hN k l).mul ?_)
  refine ContinuousOn.div ?_ ?_ fun p hp ↦
    (cumRate_pos_of_zero_pos hN hp.1 hp.2 (G.prevRightEnd l)).ne'
  · exact (((continuous_apply _).comp continuous_cumRate).sub
      ((continuous_apply _).comp continuous_cumRate)).continuousOn
  · exact ((continuous_apply _).comp continuous_cumRate).continuousOn

/-- Raw modified edge rational function $\tilde{Z}_{i,j}^{(G)}(a, p) = z_1^{(G)}(a, p) +
(Z_{i,j}^{(G)}(a, p) - z_1^{(G)}(a, p)) / \mathrm{tildeEdgeZDenomRaw}\,G\,p\,e$. -/
def tildeEdgeZRaw {N : ℕ} (G : DCGraph N) (hN : 0 < N) (a p : Fin N → ℝ)
    (e : DirectedEdge N) : ℝ :=
  zRaw G hN a p ⟨0, hN⟩ + (edgeZRaw G hN a p e - zRaw G hN a p ⟨0, hN⟩) / tildeEdgeZDenomRaw G p e

/-- Definitional formula for `tildeEdgeZRaw`. -/
theorem tildeEdgeZRaw_def {N : ℕ} (G : DCGraph N) (hN : 0 < N) (a p : Fin N → ℝ)
    (e : DirectedEdge N) :
    tildeEdgeZRaw G hN a p e =
      zRaw G hN a p ⟨0, hN⟩ +
        (edgeZRaw G hN a p e - zRaw G hN a p ⟨0, hN⟩) / tildeEdgeZDenomRaw G p e := by rfl

/-- Modified edge rational function $\tilde{Z}_{i,j}^{(G)}(\underline{a}, \underline{p})$ on
`ParamSpace N`. -/
def tildeEdgeZFormula {N : ℕ} (G : DCGraph N) (w : ParamSpace N) (hN : 0 < N)
    (e : DirectedEdge N) : ℝ :=
  tildeEdgeZRaw G hN w.loc w.rate e

/-- Definitional formula for `tildeEdgeZFormula`. -/
theorem tildeEdgeZFormula_def {N : ℕ} (G : DCGraph N) (w : ParamSpace N) (hN : 0 < N)
    (e : DirectedEdge N) :
    tildeEdgeZFormula G w hN e = tildeEdgeZRaw G hN w.loc w.rate e := by rfl

/-- Explicit defining formula for `tildeEdgeZFormula` on `ParamSpace N`. -/
theorem tildeEdgeZFormula_eq {N : ℕ} (G : DCGraph N) (w : ParamSpace N) (hN : 0 < N)
    (e : DirectedEdge N) :
    tildeEdgeZFormula G w hN e =
      zFormula G w hN ⟨0, hN⟩ +
        (edgeZFormula G w hN e - zFormula G w hN ⟨0, hN⟩) / tildeEdgeZDenom G w e := by
  rw [tildeEdgeZFormula_def, tildeEdgeZRaw_def, zFormula_def, edgeZFormula_def,
    tildeEdgeZDenom_def]

/-- Exact ratio identity relating $z_1^{(G)} - \tilde{Z}_{i,j}^{(G)}$ and
$z_1^{(G)} - Z_{i,j}^{(G)}$. -/
theorem zRaw_zero_sub_tildeEdgeZRaw {N : ℕ} (G : DCGraph N) (hN : 0 < N) (a p : Fin N → ℝ)
    (e : DirectedEdge N) :
    zRaw G hN a p ⟨0, hN⟩ - tildeEdgeZRaw G hN a p e =
      (zRaw G hN a p ⟨0, hN⟩ - edgeZRaw G hN a p e) / tildeEdgeZDenomRaw G p e := by
  rw [tildeEdgeZRaw_def]
  ring

/-- Exact ratio identity relating $z_1^{(G)}(w) - \tilde{Z}_{i,j}^{(G)}(w)$ and
$z_1^{(G)}(w) - Z_{i,j}^{(G)}(w)$ on `ParamSpace N`. -/
theorem zFormula_zero_sub_tildeEdgeZFormula {N : ℕ} (G : DCGraph N) (w : ParamSpace N)
    (hN : 0 < N) (e : DirectedEdge N) :
    zFormula G w hN ⟨0, hN⟩ - tildeEdgeZFormula G w hN e =
      (zFormula G w hN ⟨0, hN⟩ - edgeZFormula G w hN e) / tildeEdgeZDenom G w e := by
  rw [zFormula_def, tildeEdgeZFormula_def, edgeZFormula_def, tildeEdgeZDenom_def]
  exact zRaw_zero_sub_tildeEdgeZRaw G hN w.loc w.rate e

/-- Strict positivity sign equivalence between $z_1^{(G)} - \tilde{Z}_e^{(G)}$ and
$z_1^{(G)} - Z_e^{(G)}$ for raw parameters with $p_0 > 0$ and $p \ge 0$. -/
theorem tildeEdgeZRaw_lt_zRaw_zero_iff {N : ℕ} (G : DCGraph N) (hN : 0 < N) (a : Fin N → ℝ)
    {p : Fin N → ℝ} (hp0 : 0 < p ⟨0, hN⟩) (hp : ∀ m, 0 ≤ p m) (e : DirectedEdge N) :
    tildeEdgeZRaw G hN a p e < zRaw G hN a p ⟨0, hN⟩ ↔
      edgeZRaw G hN a p e < zRaw G hN a p ⟨0, hN⟩ := by
  rw [← sub_pos, zRaw_zero_sub_tildeEdgeZRaw,
    lt_div_iff₀ (tildeEdgeZDenomRaw_pos G hN hp0 hp e), zero_mul, sub_pos]

/-- Strict negativity sign equivalence between $z_1^{(G)} - \tilde{Z}_e^{(G)}$ and
$z_1^{(G)} - Z_e^{(G)}$ for raw parameters with $p_0 > 0$ and $p \ge 0$. -/
theorem zRaw_zero_lt_tildeEdgeZRaw_iff {N : ℕ} (G : DCGraph N) (hN : 0 < N) (a : Fin N → ℝ)
    {p : Fin N → ℝ} (hp0 : 0 < p ⟨0, hN⟩) (hp : ∀ m, 0 ≤ p m) (e : DirectedEdge N) :
    zRaw G hN a p ⟨0, hN⟩ < tildeEdgeZRaw G hN a p e ↔
      zRaw G hN a p ⟨0, hN⟩ < edgeZRaw G hN a p e := by
  rw [← sub_neg, zRaw_zero_sub_tildeEdgeZRaw,
    div_lt_iff₀ (tildeEdgeZDenomRaw_pos G hN hp0 hp e), zero_mul, sub_neg]

/-- Zero-locus equivalence between $z_1^{(G)} - \tilde{Z}_e^{(G)}$ and $z_1^{(G)} - Z_e^{(G)}$
for raw parameters with $p_0 > 0$ and $p \ge 0$. -/
theorem tildeEdgeZRaw_eq_zRaw_zero_iff {N : ℕ} (G : DCGraph N) (hN : 0 < N) (a : Fin N → ℝ)
    {p : Fin N → ℝ} (hp0 : 0 < p ⟨0, hN⟩) (hp : ∀ m, 0 ≤ p m) (e : DirectedEdge N) :
    tildeEdgeZRaw G hN a p e = zRaw G hN a p ⟨0, hN⟩ ↔
      edgeZRaw G hN a p e = zRaw G hN a p ⟨0, hN⟩ := by
  rw [eq_comm (a := tildeEdgeZRaw G hN a p e), ← sub_eq_zero,
    zRaw_zero_sub_tildeEdgeZRaw, div_eq_zero_iff,
    or_iff_left (tildeEdgeZDenomRaw_pos G hN hp0 hp e).ne', sub_eq_zero, eq_comm]

/-- Strict positivity sign equivalence between $z_1^{(G)} - \tilde{Z}_e^{(G)}$ and
$z_1^{(G)} - Z_e^{(G)}$ on `ParamSpace N`. -/
theorem tildeEdgeZFormula_lt_zFormula_zero_iff {N : ℕ} (G : DCGraph N) (w : ParamSpace N)
    (hN : 0 < N) (e : DirectedEdge N) :
    tildeEdgeZFormula G w hN e < zFormula G w hN ⟨0, hN⟩ ↔
      edgeZFormula G w hN e < zFormula G w hN ⟨0, hN⟩ := by
  rw [tildeEdgeZFormula_def, zFormula_def, edgeZFormula_def]
  exact tildeEdgeZRaw_lt_zRaw_zero_iff G hN w.loc (w.rate_pos ⟨0, hN⟩)
    (fun m ↦ (w.rate_pos m).le) e

/-- Strict negativity sign equivalence between $z_1^{(G)} - \tilde{Z}_e^{(G)}$ and
$z_1^{(G)} - Z_e^{(G)}$ on `ParamSpace N`. -/
theorem zFormula_zero_lt_tildeEdgeZFormula_iff {N : ℕ} (G : DCGraph N) (w : ParamSpace N)
    (hN : 0 < N) (e : DirectedEdge N) :
    zFormula G w hN ⟨0, hN⟩ < tildeEdgeZFormula G w hN e ↔
      zFormula G w hN ⟨0, hN⟩ < edgeZFormula G w hN e := by
  rw [tildeEdgeZFormula_def, zFormula_def, edgeZFormula_def]
  exact zRaw_zero_lt_tildeEdgeZRaw_iff G hN w.loc (w.rate_pos ⟨0, hN⟩)
    (fun m ↦ (w.rate_pos m).le) e

/-- Nonnegativity equivalence between $z_1^{(G)} - \tilde{Z}_e^{(G)}$ and $z_1^{(G)} - Z_e^{(G)}$
on `ParamSpace N`. -/
theorem tildeEdgeZFormula_le_zFormula_zero_iff {N : ℕ} (G : DCGraph N) (w : ParamSpace N)
    (hN : 0 < N) (e : DirectedEdge N) :
    tildeEdgeZFormula G w hN e ≤ zFormula G w hN ⟨0, hN⟩ ↔
      edgeZFormula G w hN e ≤ zFormula G w hN ⟨0, hN⟩ := by
  rw [← sub_nonneg, zFormula_zero_sub_tildeEdgeZFormula,
    le_div_iff₀ (tildeEdgeZDenom_pos G w e), zero_mul, sub_nonneg]

/-- Nonpositivity equivalence between $z_1^{(G)} - \tilde{Z}_e^{(G)}$ and $z_1^{(G)} - Z_e^{(G)}$
on `ParamSpace N`. -/
theorem zFormula_zero_le_tildeEdgeZFormula_iff {N : ℕ} (G : DCGraph N) (w : ParamSpace N)
    (hN : 0 < N) (e : DirectedEdge N) :
    zFormula G w hN ⟨0, hN⟩ ≤ tildeEdgeZFormula G w hN e ↔
      zFormula G w hN ⟨0, hN⟩ ≤ edgeZFormula G w hN e := by
  rw [← sub_nonpos, zFormula_zero_sub_tildeEdgeZFormula,
    div_le_iff₀ (tildeEdgeZDenom_pos G w e), zero_mul, sub_nonpos]

/-- Zero-locus equivalence between $z_1^{(G)} - \tilde{Z}_e^{(G)}$ and $z_1^{(G)} - Z_e^{(G)}$
on `ParamSpace N`. -/
theorem tildeEdgeZFormula_eq_zFormula_zero_iff {N : ℕ} (G : DCGraph N) (w : ParamSpace N)
    (hN : 0 < N) (e : DirectedEdge N) :
    tildeEdgeZFormula G w hN e = zFormula G w hN ⟨0, hN⟩ ↔
      edgeZFormula G w hN e = zFormula G w hN ⟨0, hN⟩ := by
  rw [tildeEdgeZFormula_def, zFormula_def, edgeZFormula_def]
  exact tildeEdgeZRaw_eq_zRaw_zero_iff G hN w.loc (w.rate_pos ⟨0, hN⟩)
    (fun m ↦ (w.rate_pos m).le) e

/-- Closed ratio formula for `tildeEdgeZRaw` whenever `tildeEdgeZDenomRaw G p e ≠ 0`. -/
theorem tildeEdgeZRaw_eq_div_of_ne_zero {N : ℕ} (G : DCGraph N) (hN : 0 < N) (a p : Fin N → ℝ)
    (e : DirectedEdge N) (hden : tildeEdgeZDenomRaw G p e ≠ 0) :
    tildeEdgeZRaw G hN a p e =
      (∑ k : Fin N with e.src < k ∧ k ≤ e.dst,
        ∑ l : Fin N with k ≤ l,
          pathWeightRaw G p k l * (stepDist a l / cumRate p (G.prevRightEnd l))) /
        tildeEdgeZDenomRaw G p e := by
  have hZ : edgeZRaw G hN a p e =
      (∑ k : Fin N with e.src < k ∧ k ≤ e.dst,
        ∑ l : Fin N with k ≤ l,
          pathWeightRaw G p k l * (stepDist a l / cumRate p (G.prevRightEnd l))) -
        zRaw G hN a p ⟨0, hN⟩ * ∑ k : Fin N with e.src < k ∧ k ≤ e.dst,
          ∑ l : Fin N with k ≤ l,
            pathWeightRaw G p k l *
              ((cumRate p (G.rightEnd l) - cumRate p (G.prevRightEnd l)) /
                cumRate p (G.prevRightEnd l)) := by
    rw [edgeZRaw_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hk_pos : 0 < k.val := Nat.zero_lt_of_lt (Fin.lt_def.mp hk.1)
    exact zRaw_of_pos G hN a p hk_pos
  rw [tildeEdgeZRaw_def, hZ]
  set N_sum := ∑ k : Fin N with e.src < k ∧ k ≤ e.dst,
    ∑ l : Fin N with k ≤ l,
      pathWeightRaw G p k l * (stepDist a l / cumRate p (G.prevRightEnd l))
  set M_sum := ∑ k : Fin N with e.src < k ∧ k ≤ e.dst,
    ∑ l : Fin N with k ≤ l,
      pathWeightRaw G p k l *
        ((cumRate p (G.rightEnd l) - cumRate p (G.prevRightEnd l)) / cumRate p (G.prevRightEnd l))
  have hD : tildeEdgeZDenomRaw G p e = 1 + M_sum := rfl
  rw [hD] at hden ⊢
  field_simp [hden]
  ring

/-- Closed ratio formula for `tildeEdgeZRaw` when $p_0 > 0$ and all rates $p_m \ge 0$. -/
theorem tildeEdgeZRaw_eq_div {N : ℕ} (G : DCGraph N) (hN : 0 < N) (a : Fin N → ℝ)
    {p : Fin N → ℝ} (hp0 : 0 < p ⟨0, hN⟩) (hp : ∀ m, 0 ≤ p m) (e : DirectedEdge N) :
    tildeEdgeZRaw G hN a p e =
      (∑ k : Fin N with e.src < k ∧ k ≤ e.dst,
        ∑ l : Fin N with k ≤ l,
          pathWeightRaw G p k l * (stepDist a l / cumRate p (G.prevRightEnd l))) /
        tildeEdgeZDenomRaw G p e :=
  tildeEdgeZRaw_eq_div_of_ne_zero G hN a p e (tildeEdgeZDenomRaw_pos G hN hp0 hp e).ne'

/-- Closed ratio formula for `tildeEdgeZFormula` on `ParamSpace N`. -/
theorem tildeEdgeZFormula_eq_div {N : ℕ} (G : DCGraph N) (w : ParamSpace N) (hN : 0 < N)
    (e : DirectedEdge N) :
    tildeEdgeZFormula G w hN e =
      (∑ k : Fin N with e.src < k ∧ k ≤ e.dst,
        ∑ l : Fin N with k ≤ l,
          pathWeight G w k l * (w.step l / w.cum (G.prevRightEnd l))) /
        (1 + ∑ k : Fin N with e.src < k ∧ k ≤ e.dst,
          ∑ l : Fin N with k ≤ l,
            pathWeight G w k l *
              ((w.cum (G.rightEnd l) - w.cum (G.prevRightEnd l)) /
                w.cum (G.prevRightEnd l))) := by
  have h := tildeEdgeZRaw_eq_div G hN w.loc (w.rate_pos ⟨0, hN⟩) (fun m ↦ (w.rate_pos m).le) e
  simpa only [tildeEdgeZFormula_def, tildeEdgeZDenomRaw_def, pathWeight_def, w.stepDist_loc,
    w.cumRate_rate] using h

/-- Continuity of `tildeEdgeZRaw` on
$\{(a, p) \in \mathbb{R}^N \times \mathbb{R}^N \mid p_0 > 0 \land \forall m, p_m \ge 0\}$. -/
theorem continuousOn_tildeEdgeZRaw {N : ℕ} (G : DCGraph N) (hN : 0 < N) (e : DirectedEdge N) :
    ContinuousOn (fun ap : (Fin N → ℝ) × (Fin N → ℝ) ↦ tildeEdgeZRaw G hN ap.1 ap.2 e)
      {ap | 0 < ap.2 ⟨0, hN⟩ ∧ ∀ m, 0 ≤ ap.2 m} := by
  refine (continuousOn_zRaw G hN ⟨0, hN⟩).add <|
    ContinuousOn.div ((continuousOn_edgeZRaw G hN e).sub (continuousOn_zRaw G hN ⟨0, hN⟩))
      ((continuousOn_tildeEdgeZDenomRaw G hN e).comp continuous_snd.continuousOn fun _ h ↦ h)
      fun ap hap ↦ (tildeEdgeZDenomRaw_pos G hN hap.1 hap.2 e).ne'

/-- Continuity of `tildeEdgeZFormula` on `ParamSpace N`. -/
theorem continuous_tildeEdgeZFormula {N : ℕ} (G : DCGraph N) (hN : 0 < N) (e : DirectedEdge N) :
    Continuous (fun w : ParamSpace N ↦ tildeEdgeZFormula G w hN e) :=
  (continuousOn_tildeEdgeZRaw G hN e).comp_continuous
    (ParamSpace.continuous_loc.prodMk ParamSpace.continuous_rate)
    fun w ↦ ⟨w.rate_pos ⟨0, hN⟩, fun m ↦ (w.rate_pos m).le⟩

/-- Raw rate-only linear coefficient $f_{1,l}^{(G)}(p)$ of $d_l$ in $z_1^{(G)}(a, p)$. -/
def f1CoeffRaw {N : ℕ} (G : DCGraph N) (hN : 0 < N) (p : Fin N → ℝ) (l : Fin N) : ℝ :=
  (pathWeightRaw G p ⟨0, hN⟩ l / cumRate p (G.prevRightEnd l)) / zDenomRaw G hN p

/-- Definitional formula for `f1CoeffRaw`. -/
theorem f1CoeffRaw_def {N : ℕ} (G : DCGraph N) (hN : 0 < N) (p : Fin N → ℝ) (l : Fin N) :
    f1CoeffRaw G hN p l =
      (pathWeightRaw G p ⟨0, hN⟩ l / cumRate p (G.prevRightEnd l)) / zDenomRaw G hN p := by rfl

/-- Rate-only linear coefficient $f_{1,l}^{(G)}(\underline{p})$ of $d_l$ in $z_1^{(G)}(w)$ on
`ParamSpace N`. -/
def f1Coeff {N : ℕ} (G : DCGraph N) (w : ParamSpace N) (hN : 0 < N) (l : Fin N) : ℝ :=
  f1CoeffRaw G hN w.rate l

/-- Definitional formula for `f1Coeff`. -/
theorem f1Coeff_def {N : ℕ} (G : DCGraph N) (w : ParamSpace N) (hN : 0 < N) (l : Fin N) :
    f1Coeff G w hN l = f1CoeffRaw G hN w.rate l := by rfl

/-- Linear decomposition $z_1^{(G)}(a, p) = \sum_l f_{1,l}^{(G)}(p) d_l$ on raw vectors. -/
theorem zRaw_zero_eq_sum_f1CoeffRaw {N : ℕ} (G : DCGraph N) (hN : 0 < N) (a p : Fin N → ℝ) :
    zRaw G hN a p ⟨0, hN⟩ = ∑ l : Fin N, f1CoeffRaw G hN p l * stepDist a l := by
  rw [zRaw_zero, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [f1CoeffRaw_def]; ring

/-- Linear decomposition $z_1^{(G)}(w) = \sum_l f_{1,l}^{(G)}(\underline{p}) d_l$ on
`ParamSpace N`. -/
theorem zFormula_zero_eq_sum_f1Coeff {N : ℕ} (G : DCGraph N) (w : ParamSpace N) (hN : 0 < N) :
    zFormula G w hN ⟨0, hN⟩ = ∑ l : Fin N, f1Coeff G w hN l * w.step l := by
  simpa only [zFormula_def, f1Coeff_def, w.stepDist_loc] using
    zRaw_zero_eq_sum_f1CoeffRaw G hN w.loc w.rate

/-- Nonnegativity of `f1CoeffRaw` whenever $p_0 > 0$ and all rates $p_m \ge 0$. -/
theorem f1CoeffRaw_nonneg {N : ℕ} (G : DCGraph N) (hN : 0 < N) {p : Fin N → ℝ}
    (hp0 : 0 < p ⟨0, hN⟩) (hp : ∀ m, 0 ≤ p m) (l : Fin N) :
    0 ≤ f1CoeffRaw G hN p l := by
  rw [f1CoeffRaw_def]
  exact div_nonneg
    (div_nonneg (pathWeightRaw_nonneg G hN hp0 hp ⟨0, hN⟩ l)
      (cumRate_pos_of_zero_pos hN hp0 hp (G.prevRightEnd l)).le)
    (zDenomRaw_pos G hN hp0 hp).le

/-- Nonnegativity of `f1Coeff` on `ParamSpace N`. -/
theorem f1Coeff_nonneg {N : ℕ} (G : DCGraph N) (w : ParamSpace N) (hN : 0 < N) (l : Fin N) :
    0 ≤ f1Coeff G w hN l :=
  f1CoeffRaw_nonneg G hN (w.rate_pos ⟨0, hN⟩) (fun m ↦ (w.rate_pos m).le) l

/-- Strict positivity of the diagonal coefficient `f1CoeffRaw G hN p ⟨0, hN⟩` ($l = 1$) whenever
$p_0 > 0$ and $p \ge 0$. -/
theorem f1CoeffRaw_zero_pos {N : ℕ} (G : DCGraph N) (hN : 0 < N) {p : Fin N → ℝ}
    (hp0 : 0 < p ⟨0, hN⟩) (hp : ∀ m, 0 ≤ p m) :
    0 < f1CoeffRaw G hN p ⟨0, hN⟩ := by
  rw [f1CoeffRaw_def, pathWeightRaw_self]
  exact div_pos (div_pos zero_lt_one (cumRate_pos_of_zero_pos hN hp0 hp _))
    (zDenomRaw_pos G hN hp0 hp)

/-- Strict positivity of `f1Coeff G w hN ⟨0, hN⟩` ($l = 1$) on `ParamSpace N`. -/
theorem f1Coeff_zero_pos {N : ℕ} (G : DCGraph N) (w : ParamSpace N) (hN : 0 < N) :
    0 < f1Coeff G w hN ⟨0, hN⟩ :=
  f1CoeffRaw_zero_pos G hN (w.rate_pos ⟨0, hN⟩) fun m ↦ (w.rate_pos m).le

/-- Continuity of `f1CoeffRaw` on
$\{p \in \mathbb{R}^N \mid p_0 > 0 \land \forall m, p_m \ge 0\}$. -/
theorem continuousOn_f1CoeffRaw {N : ℕ} (G : DCGraph N) (hN : 0 < N) (l : Fin N) :
    ContinuousOn (fun p : Fin N → ℝ ↦ f1CoeffRaw G hN p l)
      {p | 0 < p ⟨0, hN⟩ ∧ ∀ m, 0 ≤ p m} := by
  refine ContinuousOn.div ?_ (continuousOn_zDenomRaw G hN) fun p hp ↦
    (zDenomRaw_pos G hN hp.1 hp.2).ne'
  refine ContinuousOn.div (continuousOn_pathWeightRaw G hN ⟨0, hN⟩ l)
    (((continuous_apply _).comp continuous_cumRate).continuousOn) fun p hp ↦
    (cumRate_pos_of_zero_pos hN hp.1 hp.2 (G.prevRightEnd l)).ne'

/-- Continuity of `f1CoeffRaw` up to the $p_N = 0$ boundary ($1 < N$). -/
theorem continuousOn_f1CoeffRaw_boundary {N : ℕ} (G : DCGraph N) (hN1 : 1 < N) (l : Fin N) :
    ContinuousOn (fun p : Fin N → ℝ ↦ f1CoeffRaw G (Nat.zero_lt_of_lt hN1) p l)
      {p | ∀ j : Fin N, if j.val + 1 < N then 0 < p j else 0 ≤ p j} := by
  refine (continuousOn_f1CoeffRaw G (Nat.zero_lt_of_lt hN1) l).mono fun p hp ↦ ⟨?_, fun m ↦ ?_⟩
  · have h0 := hp ⟨0, Nat.zero_lt_of_lt hN1⟩
    simpa [hN1] using h0
  · have hm := hp m
    split_ifs at hm <;> [exact hm.le; exact hm]

/-- Continuity of `f1Coeff` on `ParamSpace N`. -/
theorem continuous_f1Coeff {N : ℕ} (G : DCGraph N) (hN : 0 < N) (l : Fin N) :
    Continuous (fun w : ParamSpace N ↦ f1Coeff G w hN l) :=
  (continuousOn_f1CoeffRaw G hN l).comp_continuous ParamSpace.continuous_rate
    fun w : ParamSpace N ↦ ⟨w.rate_pos ⟨0, hN⟩, fun m ↦ (w.rate_pos m).le⟩

/-- Raw rate-only linear coefficient $f_{i,j,l}^{(G)}(p)$ of $d_l$ in $\tilde{Z}_{i,j}^{(G)}(a, p)$.
-/
def fEdgeCoeffRaw {N : ℕ} (G : DCGraph N) (p : Fin N → ℝ) (e : DirectedEdge N) (l : Fin N) : ℝ :=
  ((∑ k : Fin N with e.src < k ∧ k ≤ e.dst ∧ k ≤ l, pathWeightRaw G p k l) /
    cumRate p (G.prevRightEnd l)) / tildeEdgeZDenomRaw G p e

/-- Definitional formula for `fEdgeCoeffRaw`. -/
theorem fEdgeCoeffRaw_def {N : ℕ} (G : DCGraph N) (p : Fin N → ℝ) (e : DirectedEdge N)
    (l : Fin N) :
    fEdgeCoeffRaw G p e l =
      ((∑ k : Fin N with e.src < k ∧ k ≤ e.dst ∧ k ≤ l, pathWeightRaw G p k l) /
        cumRate p (G.prevRightEnd l)) / tildeEdgeZDenomRaw G p e := by rfl

/-- Rate-only linear coefficient $f_{i,j,l}^{(G)}(\underline{p})$ of $d_l$ in
$\tilde{Z}_{i,j}^{(G)}(w)$ on `ParamSpace N`. -/
def fEdgeCoeff {N : ℕ} (G : DCGraph N) (w : ParamSpace N) (e : DirectedEdge N) (l : Fin N) : ℝ :=
  fEdgeCoeffRaw G w.rate e l

/-- Definitional formula for `fEdgeCoeff`. -/
theorem fEdgeCoeff_def {N : ℕ} (G : DCGraph N) (w : ParamSpace N) (e : DirectedEdge N)
    (l : Fin N) : fEdgeCoeff G w e l = fEdgeCoeffRaw G w.rate e l := by rfl

/-- Vanishing of `fEdgeCoeffRaw G p e l` for `l ≤ e.src` (in particular for $l = 1$). -/
theorem fEdgeCoeffRaw_of_le_src {N : ℕ} (G : DCGraph N) (p : Fin N → ℝ) (e : DirectedEdge N)
    {l : Fin N} (hl : l ≤ e.src) : fEdgeCoeffRaw G p e l = 0 := by
  rw [fEdgeCoeffRaw_def]
  have hempty : (Finset.univ.filter fun k : Fin N ↦ e.src < k ∧ k ≤ e.dst ∧ k ≤ l) = ∅ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    rintro ⟨h1, _, h3⟩
    exact (h1.trans_le (h3.trans hl)).false
  rw [hempty, Finset.sum_empty, zero_div, zero_div]

/-- Vanishing of `fEdgeCoeff G w e l` for `l ≤ e.src`. -/
theorem fEdgeCoeff_of_le_src {N : ℕ} (G : DCGraph N) (w : ParamSpace N) (e : DirectedEdge N)
    {l : Fin N} (hl : l ≤ e.src) : fEdgeCoeff G w e l = 0 :=
  fEdgeCoeffRaw_of_le_src G w.rate e hl

/-- Linear decomposition $\tilde{Z}_e^{(G)}(a, p) = \sum_{e.\mathrm{src} < l}
f_{e,l}^{(G)}(p) d_l$ when `tildeEdgeZDenomRaw G p e ≠ 0`. -/
theorem tildeEdgeZRaw_eq_sum_fEdgeCoeffRaw_of_ne_zero {N : ℕ} (G : DCGraph N) (hN : 0 < N)
    (a p : Fin N → ℝ) (e : DirectedEdge N) (hden : tildeEdgeZDenomRaw G p e ≠ 0) :
    tildeEdgeZRaw G hN a p e =
      ∑ l : Fin N with e.src < l, fEdgeCoeffRaw G p e l * stepDist a l := by
  rw [tildeEdgeZRaw_eq_div_of_ne_zero G hN a p e hden]
  have hswap : (∑ k : Fin N with e.src < k ∧ k ≤ e.dst,
        ∑ l : Fin N with k ≤ l,
          pathWeightRaw G p k l * (stepDist a l / cumRate p (G.prevRightEnd l))) =
      ∑ l : Fin N with e.src < l,
        (∑ k : Fin N with e.src < k ∧ k ≤ e.dst ∧ k ≤ l, pathWeightRaw G p k l) *
          (stepDist a l / cumRate p (G.prevRightEnd l)) := by
    simp_rw [Finset.sum_filter]
    have hite : ∀ k : Fin N,
        (if e.src < k ∧ k ≤ e.dst then
            ∑ l : Fin N,
              if k ≤ l then pathWeightRaw G p k l * (stepDist a l / cumRate p (G.prevRightEnd l))
              else 0
          else 0) =
          ∑ l : Fin N,
            if e.src < l ∧ (e.src < k ∧ k ≤ e.dst ∧ k ≤ l) then
              pathWeightRaw G p k l * (stepDist a l / cumRate p (G.prevRightEnd l))
            else 0 := fun k ↦ by
      split_ifs with hk
      · refine Finset.sum_congr rfl fun l _ ↦ ?_
        by_cases h1 : k ≤ l
        · have h2 : e.src < l ∧ (e.src < k ∧ k ≤ e.dst ∧ k ≤ l) :=
            ⟨hk.1.trans_le h1, hk.1, hk.2, h1⟩
          rw [ite_eq_left h1, ite_eq_left h2]
        · have h2 : ¬ (e.src < l ∧ (e.src < k ∧ k ≤ e.dst ∧ k ≤ l)) := by
            rintro ⟨_, _, _, hkl⟩
            exact h1 hkl
          rw [ite_eq_right h1, ite_eq_right h2]
      · symm
        refine Finset.sum_eq_zero fun l _ ↦ ite_eq_right_iff.mpr fun h ↦
          absurd ⟨h.2.1, h.2.2.1⟩ hk
    rw [Finset.sum_congr rfl fun k _ ↦ hite k, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    split_ifs with hl
    · rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [hl]
    · exact Finset.sum_eq_zero fun k _ ↦ by simp [hl]
  rw [hswap, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [fEdgeCoeffRaw_def]; ring

/-- Linear decomposition $\tilde{Z}_e^{(G)}(a, p) = \sum_{e.\mathrm{src} < l}
f_{e,l}^{(G)}(p) d_l$ when $p_0 > 0$ and $p \ge 0$. -/
theorem tildeEdgeZRaw_eq_sum_fEdgeCoeffRaw {N : ℕ} (G : DCGraph N) (hN : 0 < N) (a : Fin N → ℝ)
    {p : Fin N → ℝ} (hp0 : 0 < p ⟨0, hN⟩) (hp : ∀ m, 0 ≤ p m) (e : DirectedEdge N) :
    tildeEdgeZRaw G hN a p e =
      ∑ l : Fin N with e.src < l, fEdgeCoeffRaw G p e l * stepDist a l :=
  tildeEdgeZRaw_eq_sum_fEdgeCoeffRaw_of_ne_zero G hN a p e
    (tildeEdgeZDenomRaw_pos G hN hp0 hp e).ne'

/-- Linear decomposition $\tilde{Z}_e^{(G)}(w) = \sum_{e.\mathrm{src} < l}
f_{e,l}^{(G)}(\underline{p}) d_l$ on `ParamSpace N`. -/
theorem tildeEdgeZFormula_eq_sum_fEdgeCoeff {N : ℕ} (G : DCGraph N) (w : ParamSpace N)
    (hN : 0 < N) (e : DirectedEdge N) :
    tildeEdgeZFormula G w hN e = ∑ l : Fin N with e.src < l, fEdgeCoeff G w e l * w.step l := by
  simpa only [tildeEdgeZFormula_def, fEdgeCoeff_def, w.stepDist_loc] using
    tildeEdgeZRaw_eq_sum_fEdgeCoeffRaw G hN w.loc (w.rate_pos ⟨0, hN⟩)
      (fun m ↦ (w.rate_pos m).le) e

/-- Nonnegativity of `fEdgeCoeffRaw` whenever $p_0 > 0$ and all rates $p_m \ge 0$. -/
theorem fEdgeCoeffRaw_nonneg {N : ℕ} (G : DCGraph N) {p : Fin N → ℝ} (hN : 0 < N)
    (hp0 : 0 < p ⟨0, hN⟩) (hp : ∀ m, 0 ≤ p m) (e : DirectedEdge N) (l : Fin N) :
    0 ≤ fEdgeCoeffRaw G p e l := by
  rw [fEdgeCoeffRaw_def]
  exact div_nonneg
    (div_nonneg (Finset.sum_nonneg fun k _ ↦ pathWeightRaw_nonneg G hN hp0 hp k l)
      (cumRate_pos_of_zero_pos hN hp0 hp (G.prevRightEnd l)).le)
    (tildeEdgeZDenomRaw_pos G hN hp0 hp e).le

/-- Nonnegativity of `fEdgeCoeff` on `ParamSpace N`. -/
theorem fEdgeCoeff_nonneg {N : ℕ} (G : DCGraph N) (w : ParamSpace N) (e : DirectedEdge N)
    (l : Fin N) : 0 ≤ fEdgeCoeff G w e l :=
  fEdgeCoeffRaw_nonneg G (Nat.zero_lt_of_lt e.src.isLt) (w.rate_pos _)
    (fun m ↦ (w.rate_pos m).le) e l

/-- Strict positivity of the diagonal coefficient `fEdgeCoeffRaw G p e ⟨e.src.val + 1, _⟩`
($l = i + 1$) whenever $p_0 > 0$ and all rates $p_m \ge 0$. -/
theorem fEdgeCoeffRaw_succ_src_pos {N : ℕ} (G : DCGraph N) {p : Fin N → ℝ} (hN : 0 < N)
    (hp0 : 0 < p ⟨0, hN⟩) (hp : ∀ m, 0 ≤ p m) (e : DirectedEdge N)
    (hs : e.src.val + 1 < N := Nat.lt_of_le_of_lt (Fin.lt_def.mp e.src_lt_dst) e.dst.isLt) :
    0 < fEdgeCoeffRaw G p e ⟨e.src.val + 1, hs⟩ := by
  let l₀ : Fin N := ⟨e.src.val + 1, hs⟩
  have hset : (Finset.univ.filter fun k : Fin N ↦ e.src < k ∧ k ≤ e.dst ∧ k ≤ l₀) = {l₀} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.lt_def,
      Fin.le_def, Fin.ext_iff, l₀]
    have := Fin.lt_def.mp e.src_lt_dst
    omega
  change 0 < fEdgeCoeffRaw G p e l₀
  rw [fEdgeCoeffRaw_def, hset, Finset.sum_singleton, pathWeightRaw_self]
  exact div_pos (div_pos zero_lt_one (cumRate_pos_of_zero_pos hN hp0 hp _))
    (tildeEdgeZDenomRaw_pos G hN hp0 hp e)

/-- Strict positivity of `fEdgeCoeff G w e ⟨e.src.val + 1, _⟩` ($l = i + 1$) on `ParamSpace N`. -/
theorem fEdgeCoeff_succ_src_pos {N : ℕ} (G : DCGraph N) (w : ParamSpace N) (e : DirectedEdge N)
    (hs : e.src.val + 1 < N := Nat.lt_of_le_of_lt (Fin.lt_def.mp e.src_lt_dst) e.dst.isLt) :
    0 < fEdgeCoeff G w e ⟨e.src.val + 1, hs⟩ :=
  fEdgeCoeffRaw_succ_src_pos G (Nat.zero_lt_of_lt e.src.isLt) (w.rate_pos _)
    (fun m ↦ (w.rate_pos m).le) e hs

/-- Continuity of `fEdgeCoeffRaw` on
$\{p \in \mathbb{R}^N \mid p_0 > 0 \land \forall m, p_m \ge 0\}$. -/
theorem continuousOn_fEdgeCoeffRaw {N : ℕ} (G : DCGraph N) (hN : 0 < N) (e : DirectedEdge N)
    (l : Fin N) :
    ContinuousOn (fun p : Fin N → ℝ ↦ fEdgeCoeffRaw G p e l)
      {p | 0 < p ⟨0, hN⟩ ∧ ∀ m, 0 ≤ p m} := by
  refine ContinuousOn.div ?_ (continuousOn_tildeEdgeZDenomRaw G hN e) fun p hp ↦
    (tildeEdgeZDenomRaw_pos G hN hp.1 hp.2 e).ne'
  refine ContinuousOn.div (continuousOn_finsetSum _ fun k _ ↦ continuousOn_pathWeightRaw G hN k l)
    (((continuous_apply _).comp continuous_cumRate).continuousOn) fun p hp ↦
    (cumRate_pos_of_zero_pos hN hp.1 hp.2 (G.prevRightEnd l)).ne'

/-- Continuity of `fEdgeCoeffRaw` up to the $p_N = 0$ boundary ($1 < N$). -/
theorem continuousOn_fEdgeCoeffRaw_boundary {N : ℕ} (G : DCGraph N) (hN1 : 1 < N)
    (e : DirectedEdge N) (l : Fin N) :
    ContinuousOn (fun p : Fin N → ℝ ↦ fEdgeCoeffRaw G p e l)
      {p | ∀ j : Fin N, if j.val + 1 < N then 0 < p j else 0 ≤ p j} := by
  refine (continuousOn_fEdgeCoeffRaw G (Nat.zero_lt_of_lt hN1) e l).mono fun p hp ↦
    ⟨?_, fun m ↦ ?_⟩
  · have h0 := hp ⟨0, Nat.zero_lt_of_lt hN1⟩
    simpa [hN1] using h0
  · have hm := hp m
    split_ifs at hm <;> [exact hm.le; exact hm]

/-- Continuity of `fEdgeCoeff` on `ParamSpace N`. -/
theorem continuous_fEdgeCoeff {N : ℕ} (G : DCGraph N) (e : DirectedEdge N) (l : Fin N) :
    Continuous (fun w : ParamSpace N ↦ fEdgeCoeff G w e l) :=
  (continuousOn_fEdgeCoeffRaw G (Nat.zero_lt_of_lt e.src.isLt) e l).comp_continuous
    ParamSpace.continuous_rate fun w : ParamSpace N ↦ ⟨w.rate_pos _, fun m ↦ (w.rate_pos m).le⟩

/-- Genuine-carrier witness that off-diagonal coefficients $f_{1,l}^{(G)}(\underline{p})$ can
vanish: on `DCGraph.empty 2`, `f1Coeff (DCGraph.empty 2) w _ 1 = 0` for every $w \in P^4$. -/
theorem f1Coeff_empty_two_one (w : ParamSpace 2) :
    f1Coeff (DCGraph.empty 2) w Nat.zero_lt_two 1 = 0 := by
  rw [f1Coeff_def, f1CoeffRaw_def, pathWeightRaw_empty]
  have hne : (⟨0, Nat.zero_lt_two⟩ : Fin 2) ≠ 1 := by decide
  rw [ite_eq_right hne, zero_div, zero_div]

/-- Genuine-carrier witness on the connected complete graph `DCGraph.complete 3` that off-diagonal
coefficients $f_{i,j,l}^{(G)}(\underline{p})$ ($l > i + 1$) can vanish: for edge $(0, 1)$ and
$l = 2$, `fEdgeCoeff (DCGraph.complete 3) w _ 2 = 0` for every $w \in P^6$. -/
theorem fEdgeCoeff_complete_three_zero_one_two (w : ParamSpace 3) :
    fEdgeCoeff (DCGraph.complete 3) w (DirectedEdge.mk' 0 1 (by decide)) 2 = 0 := by
  let e : DirectedEdge 3 := DirectedEdge.mk' 0 1 (by decide)
  change fEdgeCoeff (DCGraph.complete 3) w e 2 = 0
  rw [fEdgeCoeff_def, fEdgeCoeffRaw_def]
  have hset : (Finset.univ.filter fun k : Fin 3 ↦ e.src < k ∧ k ≤ e.dst ∧ k ≤ 2) = {1} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      DirectedEdge.src_mk', DirectedEdge.dst_mk', e]
    fin_cases k <;> decide
  rw [hset, Finset.sum_singleton,
    pathWeightRaw_complete_of_lt w.rate (by decide : (1 : Fin 3) < 2),
    ite_eq_right (by decide : ¬ (1 : Fin 3).val = 0), zero_div, zero_div]

end ModifiedEdgeWeights

/-! ### 4. Continuous upper-triangular $\underline{d}$-system solver -/

noncomputable section TriangularStepSolver

private def activeDsts {N : ℕ} (A : Finset (DirectedEdge N)) (l : Fin N) : Finset (Fin N) :=
  Finset.univ.filter fun j : Fin N ↦ ∃ e ∈ A, e.src.val + 1 = l.val ∧ e.dst = j

private def pickActiveEdge {N : ℕ} (A : Finset (DirectedEdge N)) (l : Fin N) (hl : 0 < l.val)
    (hne : (activeDsts A l).Nonempty) : DirectedEdge N :=
  have hj : ∃ e ∈ A, e.src.val + 1 = l.val ∧ e.dst = (activeDsts A l).min' hne :=
    (Finset.mem_filter.mp (Finset.min'_mem (activeDsts A l) hne)).2
  DirectedEdge.mk' ⟨l.val - 1, by omega⟩ ((activeDsts A l).min' hne) (by
    rcases hj with ⟨e, _, hs, hdst⟩
    have hlt := Fin.lt_def.mp e.src_lt_dst
    have hdst_val : ((activeDsts A l).min' hne).val = e.dst.val := congrArg Fin.val hdst.symm
    exact Fin.lt_def.mpr (by dsimp; omega))

private lemma pickActiveEdge_mem {N : ℕ} (A : Finset (DirectedEdge N)) (l : Fin N)
    (hl : 0 < l.val) (hne : (activeDsts A l).Nonempty) :
    pickActiveEdge A l hl hne ∈ A ∧ (pickActiveEdge A l hl hne).src.val + 1 = l.val := by
  have hj : ∃ e ∈ A, e.src.val + 1 = l.val ∧ e.dst = (activeDsts A l).min' hne :=
    (Finset.mem_filter.mp (Finset.min'_mem (activeDsts A l) hne)).2
  rcases hj with ⟨e, heA, hs, hdst⟩
  have heq : pickActiveEdge A l hl hne = e := by
    refine DirectedEdge.ext (Fin.ext ?_) ?_
    · dsimp [pickActiveEdge]
      rw [DirectedEdge.src_mk']
      dsimp; omega
    · dsimp [pickActiveEdge]
      rw [DirectedEdge.dst_mk']
      exact hdst.symm
  exact ⟨heq ▸ heA, heq ▸ hs⟩

private lemma pickActiveEdge_eq_of_injOn {N : ℕ} {A : Finset (DirectedEdge N)}
    (hInj : Set.InjOn DirectedEdge.src (A : Set (DirectedEdge N))) {e : DirectedEdge N}
    (heA : e ∈ A) {l : Fin N} (hl : 0 < l.val) (hne : (activeDsts A l).Nonempty)
    (hs : e.src.val + 1 = l.val) :
    pickActiveEdge A l hl hne = e := by
  rcases pickActiveEdge_mem A l hl hne with ⟨hpA, hps⟩
  exact hInj hpA heA (Fin.ext (by omega))

private def solveStepUpperAux {N : ℕ} (G : DCGraph N) (A : Finset (DirectedEdge N))
    (p : Fin N → ℝ) (c : DirectedEdge N → ℝ) (dFree : Fin N → ℝ) :
    ℕ → Fin N → ℝ
  | 0, l =>
    if hl : 0 < l.val then
      if hne : (activeDsts A l).Nonempty then
        let e := pickActiveEdge A l hl hne
        c e / fEdgeCoeffRaw G p e l
      else dFree l
    else dFree l
  | fuel + 1, l =>
    if hl : 0 < l.val then
      if hne : (activeDsts A l).Nonempty then
        let e := pickActiveEdge A l hl hne
        (c e - ∑ k : Fin N with l < k,
            fEdgeCoeffRaw G p e k * solveStepUpperAux G A p c dFree fuel k) /
          fEdgeCoeffRaw G p e l
      else dFree l
    else dFree l

private lemma solveStepUpperAux_congr_fuel {N : ℕ} (G : DCGraph N) (A : Finset (DirectedEdge N))
    (p : Fin N → ℝ) (c : DirectedEdge N → ℝ) (dFree : Fin N → ℝ) :
    ∀ (fuel₁ fuel₂ : ℕ) (l : Fin N), N - 1 - l.val ≤ fuel₁ → N - 1 - l.val ≤ fuel₂ →
      solveStepUpperAux G A p c dFree fuel₁ l = solveStepUpperAux G A p c dFree fuel₂ l
  | 0, 0, _, _, _ => rfl
  | 0, fuel₂ + 1, l, h1, _ => by
    have hempty : (Finset.univ.filter fun k : Fin N ↦ l < k) = ∅ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        Fin.lt_def]
      have hk := k.isLt
      omega
    simp only [solveStepUpperAux]
    split_ifs <;> simp [hempty]
  | fuel₁ + 1, 0, l, _, h2 => by
    have hempty : (Finset.univ.filter fun k : Fin N ↦ l < k) = ∅ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        Fin.lt_def]
      have hk := k.isLt
      omega
    simp only [solveStepUpperAux]
    split_ifs <;> simp [hempty]
  | fuel₁ + 1, fuel₂ + 1, l, h1, h2 => by
    simp only [solveStepUpperAux]
    split_ifs with hl hne
    · congr 2
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have hlt := Fin.lt_def.mp hk
      rw [solveStepUpperAux_congr_fuel G A p c dFree fuel₁ fuel₂ k (by omega) (by omega)]
    · rfl
    · rfl

/-- Explicit back-substitution solver returning the unique step vector `d : Fin N → ℝ` matching
`dFree` on non-active positive indices, solving $\sum_l f_{1,l}^{(G)}(p) d_l = c_0$ at index `0`,
and solving $\sum_{e.\mathrm{src} < l} f_{e,l}^{(G)}(p) d_l = c(e)$ for every $e \in A$. -/
def solveStepRaw {N : ℕ} (G : DCGraph N) (hN : 0 < N) (A : Finset (DirectedEdge N))
    (p : Fin N → ℝ) (c₀ : ℝ) (c : DirectedEdge N → ℝ) (dFree : Fin N → ℝ) (l : Fin N) : ℝ :=
  if l.val = 0 then
    (c₀ - ∑ k : Fin N with 0 < k.val,
        f1CoeffRaw G hN p k * solveStepUpperAux G A p c dFree (N - 1 - k.val) k) /
      f1CoeffRaw G hN p ⟨0, hN⟩
  else
    solveStepUpperAux G A p c dFree (N - 1 - l.val) l

private lemma solveStepRaw_of_pos_step {N : ℕ} (G : DCGraph N) (hN : 0 < N)
    (A : Finset (DirectedEdge N)) (p : Fin N → ℝ) (c₀ : ℝ) (c : DirectedEdge N → ℝ)
    (dFree : Fin N → ℝ) {l : Fin N} (hl : 0 < l.val) :
    solveStepRaw G hN A p c₀ c dFree l =
      if hne : (activeDsts A l).Nonempty then
        let e := pickActiveEdge A l hl hne
        (c e - ∑ k : Fin N with l < k,
            fEdgeCoeffRaw G p e k * solveStepRaw G hN A p c₀ c dFree k) /
          fEdgeCoeffRaw G p e l
      else dFree l := by
  rw [solveStepRaw, ite_eq_right hl.ne', solveStepUpperAux_congr_fuel G A p c dFree
    (N - 1 - l.val) (N - 1 - l.val + 1) l le_rfl (Nat.le_succ _)]
  simp only [solveStepUpperAux, hl, ↓reduceDIte]
  split_ifs with hne
  · congr 2
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hlt := Fin.lt_def.mp hk
    have hk_pos : 0 < k.val := Nat.lt_trans hl hlt
    rw [solveStepRaw, ite_eq_right hk_pos.ne',
      solveStepUpperAux_congr_fuel G A p c dFree (N - 1 - l.val) (N - 1 - k.val) k
        (by omega) le_rfl]
  · rfl

/-- Characterization of the upper-triangular linear system in `d : Fin N → ℝ`: when
`DirectedEdge.src` is injective on `A`, $p_0 > 0$, and $p \ge 0$, a vector `d` satisfies the free
coordinate constraints, the $z_1^{(G)}$ equation, and the $\tilde{Z}_e^{(G)}$ equations on `A` if
and only if `d = solveStepRaw G hN A p c₀ c dFree`. -/
theorem eq_solveStepRaw_iff {N : ℕ} (G : DCGraph N) (hN : 0 < N) {A : Finset (DirectedEdge N)}
    (hInj : Set.InjOn DirectedEdge.src (A : Set (DirectedEdge N))) {p : Fin N → ℝ}
    (hp0 : 0 < p ⟨0, hN⟩) (hp : ∀ m, 0 ≤ p m) (c₀ : ℝ) (c : DirectedEdge N → ℝ)
    (dFree d : Fin N → ℝ) :
    ((∀ l : Fin N, l.val ≠ 0 → (∀ e ∈ A, l.val ≠ e.src.val + 1) → d l = dFree l) ∧
      (∑ l : Fin N, f1CoeffRaw G hN p l * d l = c₀) ∧
      (∀ e ∈ A, ∑ l : Fin N with e.src < l, fEdgeCoeffRaw G p e l * d l = c e)) ↔
      d = solveStepRaw G hN A p c₀ c dFree := by
  set d₀ := solveStepRaw G hN A p c₀ c dFree
  have hf1_ne : f1CoeffRaw G hN p ⟨0, hN⟩ ≠ 0 := (f1CoeffRaw_zero_pos G hN hp0 hp).ne'
  have hd₀_free : ∀ l : Fin N, l.val ≠ 0 → (∀ e ∈ A, l.val ≠ e.src.val + 1) → d₀ l = dFree l := by
    intro l hl hno
    have hl_pos : 0 < l.val := Nat.pos_of_ne_zero hl
    have hnot_ne : ¬ (activeDsts A l).Nonempty := by
      rintro ⟨j, hj⟩
      rcases (Finset.mem_filter.mp hj).2 with ⟨e, heA, hs, _⟩
      exact hno e heA hs.symm
    dsimp only [d₀]
    rw [solveStepRaw_of_pos_step G hN A p c₀ c dFree hl_pos, dite_eq_right hnot_ne]
  have hd₀_edge : ∀ e ∈ A, ∑ l : Fin N with e.src < l, fEdgeCoeffRaw G p e l * d₀ l = c e := by
    intro e heA
    have hs_lt : e.src.val + 1 < N :=
      Nat.lt_of_le_of_lt (Fin.lt_def.mp e.src_lt_dst) e.dst.isLt
    let l_diag : Fin N := ⟨e.src.val + 1, hs_lt⟩
    have hl_pos : 0 < l_diag.val := Nat.succ_pos _
    have hne : (activeDsts A l_diag).Nonempty :=
      ⟨e.dst, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, heA, rfl, rfl⟩⟩
    have hpick : pickActiveEdge A l_diag hl_pos hne = e :=
      pickActiveEdge_eq_of_injOn hInj heA hl_pos hne rfl
    have hf_ne : fEdgeCoeffRaw G p e l_diag ≠ 0 :=
      (fEdgeCoeffRaw_succ_src_pos G hN hp0 hp e hs_lt).ne'
    have hval : d₀ l_diag =
        (c e - ∑ k : Fin N with l_diag < k, fEdgeCoeffRaw G p e k * d₀ k) /
          fEdgeCoeffRaw G p e l_diag := by
      dsimp only [d₀]
      rw [solveStepRaw_of_pos_step G hN A p c₀ c dFree hl_pos, dite_eq_left hne]
      simp only [hpick]
    have hins : (Finset.univ.filter fun l : Fin N ↦ e.src < l) =
        insert l_diag (Finset.univ.filter fun k : Fin N ↦ l_diag < k) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def,
        Fin.ext_iff, l_diag]
      omega
    have hnot : l_diag ∉ Finset.univ.filter (fun k : Fin N ↦ l_diag < k) := by simp
    rw [hins, Finset.sum_insert hnot, hval, mul_div_cancel₀ _ hf_ne]
    ring
  have hd₀_f1 : ∑ l : Fin N, f1CoeffRaw G hN p l * d₀ l = c₀ := by
    have hins : (Finset.univ : Finset (Fin N)) =
        insert ⟨0, hN⟩ (Finset.univ.filter fun k : Fin N ↦ 0 < k.val) := by
      ext k
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, Fin.ext_iff,
        true_iff]
      omega
    have hnot : (⟨0, hN⟩ : Fin N) ∉ Finset.univ.filter (fun k : Fin N ↦ 0 < k.val) := by simp
    have h0_val : d₀ ⟨0, hN⟩ =
        (c₀ - ∑ k : Fin N with 0 < k.val, f1CoeffRaw G hN p k * d₀ k) /
          f1CoeffRaw G hN p ⟨0, hN⟩ := by
      dsimp only [d₀]
      rw [solveStepRaw, ite_eq_left rfl]
      congr 2
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rw [solveStepRaw, ite_eq_right hk.ne']
    conv_lhs => rw [hins]
    rw [Finset.sum_insert hnot, h0_val, mul_div_cancel₀ _ hf1_ne]
    ring
  refine ⟨fun ⟨hfree, hf1, hedge⟩ ↦ ?_, ?_⟩
  · have hpos_eq : ∀ (fuel : ℕ) (l : Fin N), 0 < l.val → N - 1 - l.val ≤ fuel → d l = d₀ l := by
      intro fuel
      induction fuel with
      | zero =>
        intro l hl hfuel
        by_cases hne : (activeDsts A l).Nonempty
        · rcases pickActiveEdge_mem A l hl hne with ⟨heA, hs⟩
          set e := pickActiveEdge A l hl hne
          have hs_lt : e.src.val + 1 < N :=
            Nat.lt_of_le_of_lt (Fin.lt_def.mp e.src_lt_dst) e.dst.isLt
          have hl_eq : (⟨e.src.val + 1, hs_lt⟩ : Fin N) = l := Fin.ext hs
          have hf_ne : fEdgeCoeffRaw G p e l ≠ 0 := by
            have hpos := (fEdgeCoeffRaw_succ_src_pos G hN hp0 hp e hs_lt).ne'
            rwa [hl_eq] at hpos
          have hset : (Finset.univ.filter fun k : Fin N ↦ e.src < k) = {l} := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Fin.lt_def, Fin.ext_iff]
            have hk := k.isLt
            have hl_lt := l.isLt
            omega
          have h1 := hedge e heA
          have h2 := hd₀_edge e heA
          rw [hset, Finset.sum_singleton] at h1 h2
          exact mul_left_cancel₀ hf_ne (h1.trans h2.symm)
        · have hno : ∀ e ∈ A, l.val ≠ e.src.val + 1 := by
            intro e heA hs
            exact hne ⟨e.dst, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, heA, hs.symm, rfl⟩⟩
          rw [hfree l hl.ne' hno, hd₀_free l hl.ne' hno]
      | succ fuel ih =>
        intro l hl hfuel
        by_cases hne : (activeDsts A l).Nonempty
        · rcases pickActiveEdge_mem A l hl hne with ⟨heA, hs⟩
          set e := pickActiveEdge A l hl hne
          have hs_lt : e.src.val + 1 < N :=
            Nat.lt_of_le_of_lt (Fin.lt_def.mp e.src_lt_dst) e.dst.isLt
          have hl_eq : (⟨e.src.val + 1, hs_lt⟩ : Fin N) = l := Fin.ext hs
          have hf_ne : fEdgeCoeffRaw G p e l ≠ 0 := by
            have hpos := (fEdgeCoeffRaw_succ_src_pos G hN hp0 hp e hs_lt).ne'
            rwa [hl_eq] at hpos
          have hins : (Finset.univ.filter fun k : Fin N ↦ e.src < k) =
              insert l (Finset.univ.filter fun k : Fin N ↦ l < k) := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.lt_def, Fin.ext_iff]
            omega
          have hnot : l ∉ Finset.univ.filter (fun k : Fin N ↦ l < k) := by simp
          have h1 := hedge e heA
          have h2 := hd₀_edge e heA
          rw [hins, Finset.sum_insert hnot] at h1 h2
          have htail : (∑ k : Fin N with l < k, fEdgeCoeffRaw G p e k * d k) =
              ∑ k : Fin N with l < k, fEdgeCoeffRaw G p e k * d₀ k := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
            have hlt := Fin.lt_def.mp hk
            rw [ih k (Nat.lt_trans hl hlt) (by omega)]
          rw [htail] at h1
          exact mul_left_cancel₀ hf_ne (by linarith)
        · have hno : ∀ e ∈ A, l.val ≠ e.src.val + 1 := by
            intro e heA hs
            exact hne ⟨e.dst, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, heA, hs.symm, rfl⟩⟩
          rw [hfree l hl.ne' hno, hd₀_free l hl.ne' hno]
    ext l
    by_cases hl0 : l.val = 0
    · have hl_eq : l = ⟨0, hN⟩ := Fin.ext hl0
      subst hl_eq
      have hins : (Finset.univ : Finset (Fin N)) =
          insert ⟨0, hN⟩ (Finset.univ.filter fun k : Fin N ↦ 0 < k.val) := by
        ext k
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, Fin.ext_iff,
          true_iff]
        omega
      have hnot : (⟨0, hN⟩ : Fin N) ∉ Finset.univ.filter (fun k : Fin N ↦ 0 < k.val) := by simp
      have h1 := hf1
      have h2 := hd₀_f1
      rw [hins, Finset.sum_insert hnot] at h1 h2
      have htail : (∑ k : Fin N with 0 < k.val, f1CoeffRaw G hN p k * d k) =
          ∑ k : Fin N with 0 < k.val, f1CoeffRaw G hN p k * d₀ k := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        rw [hpos_eq (N - 1 - k.val) k hk le_rfl]
      rw [htail] at h1
      exact mul_left_cancel₀ hf1_ne (by linarith)
    · exact hpos_eq (N - 1 - l.val) l (Nat.pos_of_ne_zero hl0) le_rfl
  · rintro rfl
    exact ⟨hd₀_free, hd₀_f1, hd₀_edge⟩

/-- Unique solvability of the upper-triangular linear system in `d : Fin N → ℝ` whenever
`DirectedEdge.src` is injective on `A`, $p_0 > 0$, and all rates $p_m \ge 0$. -/
theorem existsUnique_step_linear_system {N : ℕ} (G : DCGraph N) (hN : 0 < N)
    {A : Finset (DirectedEdge N)} (hInj : Set.InjOn DirectedEdge.src (A : Set (DirectedEdge N)))
    {p : Fin N → ℝ} (hp0 : 0 < p ⟨0, hN⟩) (hp : ∀ m, 0 ≤ p m) (c₀ : ℝ)
    (c : DirectedEdge N → ℝ) (dFree : Fin N → ℝ) :
    ∃! d : Fin N → ℝ,
      (∀ l : Fin N, l.val ≠ 0 → (∀ e ∈ A, l.val ≠ e.src.val + 1) → d l = dFree l) ∧
        (∑ l : Fin N, f1CoeffRaw G hN p l * d l = c₀) ∧
        (∀ e ∈ A, ∑ l : Fin N with e.src < l, fEdgeCoeffRaw G p e l * d l = c e) := by
  refine ⟨solveStepRaw G hN A p c₀ c dFree,
    (eq_solveStepRaw_iff G hN hInj hp0 hp c₀ c dFree _).mpr rfl,
    fun d hd ↦ (eq_solveStepRaw_iff G hN hInj hp0 hp c₀ c dFree d).mp hd⟩

/-- Reconstructing locations `partialSumDist (solveStepRaw ...)` evaluates `zRaw` at `⟨0, hN⟩` to
`c₀` and `tildeEdgeZRaw` at every `e ∈ A` to `c e`. -/
theorem zRaw_and_tildeEdgeZRaw_solveStepRaw {N : ℕ} (G : DCGraph N) (hN : 0 < N)
    {A : Finset (DirectedEdge N)} (hInj : Set.InjOn DirectedEdge.src (A : Set (DirectedEdge N)))
    {p : Fin N → ℝ} (hp0 : 0 < p ⟨0, hN⟩) (hp : ∀ m, 0 ≤ p m) (c₀ : ℝ)
    (c : DirectedEdge N → ℝ) (dFree : Fin N → ℝ) :
    let d := solveStepRaw G hN A p c₀ c dFree
    zRaw G hN (partialSumDist d) p ⟨0, hN⟩ = c₀ ∧
      ∀ e ∈ A, tildeEdgeZRaw G hN (partialSumDist d) p e = c e := by
  rcases (eq_solveStepRaw_iff G hN hInj hp0 hp c₀ c dFree
      (solveStepRaw G hN A p c₀ c dFree)).mpr rfl with ⟨_, hf1, hedge⟩
  refine ⟨?_, fun e heA ↦ ?_⟩
  · rw [zRaw_zero_eq_sum_f1CoeffRaw, stepDist_partialSumDist, hf1]
  · rw [tildeEdgeZRaw_eq_sum_fEdgeCoeffRaw G hN _ hp0 hp e, stepDist_partialSumDist, hedge e heA]

private lemma continuousOn_solveStepUpperAux {N : ℕ} (G : DCGraph N) (hN : 0 < N)
    (A : Finset (DirectedEdge N)) :
    ∀ (fuel : ℕ) (l : Fin N),
      ContinuousOn
        (fun x : (Fin N → ℝ) × ℝ × (DirectedEdge N → ℝ) × (Fin N → ℝ) ↦
          solveStepUpperAux G A x.1 x.2.2.1 x.2.2.2 fuel l)
        {x | 0 < x.1 ⟨0, hN⟩ ∧ ∀ m, 0 ≤ x.1 m}
  | 0, l => by
    simp only [solveStepUpperAux]
    split_ifs with hl hne
    · set e := pickActiveEdge A l hl hne
      have hs := (pickActiveEdge_mem A l hl hne).2
      have hs_lt : e.src.val + 1 < N :=
        Nat.lt_of_le_of_lt (Fin.lt_def.mp e.src_lt_dst) e.dst.isLt
      have hl_eq : (⟨e.src.val + 1, hs_lt⟩ : Fin N) = l := Fin.ext hs
      refine ContinuousOn.div
        (((continuous_apply e).comp
          (continuous_fst.comp (continuous_snd.comp continuous_snd))).continuousOn)
        ((continuousOn_fEdgeCoeffRaw G hN e l).comp continuous_fst.continuousOn fun _ h ↦ h)
        fun x hx ↦ ?_
      have hpos := fEdgeCoeffRaw_succ_src_pos G hN hx.1 hx.2 e hs_lt
      rw [hl_eq] at hpos
      exact hpos.ne'
    · exact ((continuous_apply l).comp
        (continuous_snd.comp (continuous_snd.comp continuous_snd))).continuousOn
    · exact ((continuous_apply l).comp
        (continuous_snd.comp (continuous_snd.comp continuous_snd))).continuousOn
  | fuel + 1, l => by
    simp only [solveStepUpperAux]
    split_ifs with hl hne
    · set e := pickActiveEdge A l hl hne
      have hs := (pickActiveEdge_mem A l hl hne).2
      have hs_lt : e.src.val + 1 < N :=
        Nat.lt_of_le_of_lt (Fin.lt_def.mp e.src_lt_dst) e.dst.isLt
      have hl_eq : (⟨e.src.val + 1, hs_lt⟩ : Fin N) = l := Fin.ext hs
      refine ContinuousOn.div ?_
        ((continuousOn_fEdgeCoeffRaw G hN e l).comp continuous_fst.continuousOn fun _ h ↦ h)
        fun x hx ↦ ?_
      · refine (((continuous_apply e).comp
            (continuous_fst.comp (continuous_snd.comp continuous_snd))).continuousOn).sub
          (continuousOn_finsetSum _ fun k _ ↦
            ((continuousOn_fEdgeCoeffRaw G hN e k).comp continuous_fst.continuousOn
              fun _ h ↦ h).mul
            (continuousOn_solveStepUpperAux G hN A fuel k))
      · have hpos := fEdgeCoeffRaw_succ_src_pos G hN hx.1 hx.2 e hs_lt
        rw [hl_eq] at hpos
        exact hpos.ne'
    · exact ((continuous_apply l).comp
        (continuous_snd.comp (continuous_snd.comp continuous_snd))).continuousOn
    · exact ((continuous_apply l).comp
        (continuous_snd.comp (continuous_snd.comp continuous_snd))).continuousOn

/-- Joint continuity of `solveStepRaw` in `(p, c₀, c, dFree)` on
$\{(p, c_0, c, d_{\mathrm{free}}) \mid p_0 > 0 \land \forall m, p_m \ge 0\}$. -/
theorem continuousOn_solveStepRaw {N : ℕ} (G : DCGraph N) (hN : 0 < N)
    (A : Finset (DirectedEdge N)) :
    ContinuousOn
      (fun x : (Fin N → ℝ) × ℝ × (DirectedEdge N → ℝ) × (Fin N → ℝ) ↦
        solveStepRaw G hN A x.1 x.2.1 x.2.2.1 x.2.2.2)
      {x | 0 < x.1 ⟨0, hN⟩ ∧ ∀ m, 0 ≤ x.1 m} := by
  refine continuousOn_pi.mpr fun l ↦ ?_
  by_cases hl0 : l.val = 0
  · simp only [solveStepRaw, hl0, ↓reduceIte]
    refine ContinuousOn.div ?_
      ((continuousOn_f1CoeffRaw G hN ⟨0, hN⟩).comp continuous_fst.continuousOn fun _ h ↦ h)
      fun x hx ↦ (f1CoeffRaw_zero_pos G hN hx.1 hx.2).ne'
    exact ((continuous_fst.comp continuous_snd).continuousOn).sub
      (continuousOn_finsetSum _ fun k _ ↦
        ((continuousOn_f1CoeffRaw G hN k).comp continuous_fst.continuousOn fun _ h ↦ h).mul
          (continuousOn_solveStepUpperAux G hN A (N - 1 - k.val) k))
  · simp only [solveStepRaw, hl0, ↓reduceIte]
    exact continuousOn_solveStepUpperAux G hN A (N - 1 - l.val) l

/-- Joint continuity of `solveStepRaw` up to the $p_N = 0$ boundary ($1 < N$). -/
theorem continuousOn_solveStepRaw_boundary {N : ℕ} (G : DCGraph N) (hN1 : 1 < N)
    (A : Finset (DirectedEdge N)) :
    ContinuousOn
      (fun x : (Fin N → ℝ) × ℝ × (DirectedEdge N → ℝ) × (Fin N → ℝ) ↦
        solveStepRaw G (Nat.zero_lt_of_lt hN1) A x.1 x.2.1 x.2.2.1 x.2.2.2)
      {x | ∀ j : Fin N, if j.val + 1 < N then 0 < x.1 j else 0 ≤ x.1 j} := by
  refine (continuousOn_solveStepRaw G (Nat.zero_lt_of_lt hN1) A).mono fun x hx ↦ ⟨?_, fun m ↦ ?_⟩
  · have h0 := hx ⟨0, Nat.zero_lt_of_lt hN1⟩
    simpa [hN1] using h0
  · have hm := hx m
    split_ifs at hm <;> [exact hm.le; exact hm]

end TriangularStepSolver

end Papers.arxiv_2504_00301

end
