module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Köhldorfer and Peter Balazs,
   "On the inverse-closedness of operator-valued matrices with polynomial off-diagonal decay",
   arXiv:2501.09603 (v1), https://arxiv.org/abs/2501.09603 (2025-01-16). Original paper copyright
   (c) 2025 Lukas Köhldorfer and Peter Balazs, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.Normed.Lp.Basic

import Mathlib.Topology.Algebra.InfiniteSum.ContinuousEval

/-!
# Operator-Valued Matrix Calculus and Entry Norm Estimates on $\ell^p(X; E)$

This module develops the coordinate-operator infrastructure and operator-valued matrix calculus
for bounded linear operators on the Bochner sequence spaces `lp (fun _ : ι ↦ E) p`
($1 \le p \le \infty$) and Hilbert direct sums `lp (fun _ : ι ↦ H) 2`, without imposing syntactic
`DecidableEq` hypotheses on the index type `ι` (allowing direct instantiation on subsets
$X \subseteq \mathbb{R}^d$). All declarations live in `namespace Papers.arxiv_2501_09603`.

## Main declarations

* **Coordinate inclusions, evaluations, and projections**:
  - `lpSingleCLM`: isometric coordinate inclusion $E \to \ell^p(\iota; E)$ at index $l \in \iota$,
    together with `lpSingleCLM_apply_self`, `lpSingleCLM_apply_ne`, `norm_lpSingleCLM_apply`,
    `norm_lpSingleCLM_le`, `norm_evalCLM_le_one`, `evalCLM_comp_lpSingleCLM_self`, and
    `evalCLM_comp_lpSingleCLM_ne` (reusing `lp.evalCLM` and `lp.evalCLM_apply`).
  - `lpCoordProjCLM`: single-coordinate projection
    $P_l^p : \ell^p(\iota; E) \to \ell^p(\iota; E)$ sending $(f_k)_{k \in \iota}$ to
    $(\delta_{k,l} f_k)_{k \in \iota}$, with `lpCoordProjCLM_def`,
    `lpCoordProjCLM_eq_lpSingleCLM`, `lpCoordProjCLM_apply_self`, `lpCoordProjCLM_apply_ne`,
    `norm_lpCoordProjCLM_apply`, `norm_lpCoordProjCLM_le`, `lpCoordProjCLM_lpSingleCLM_self`, and
    `lpCoordProjCLM_idem`.
  - `hasSum_lpSingleCLM`: unconditional coordinate expansion
    $g = \sum_{l \in \iota} \iota_l(g_l)$ in $\ell^p(\iota; E)$ for $1 \le p < \infty$.
  - `inner_lpSingleCLM_left`, `inner_lpSingleCLM_right`, `adjoint_lpSingleCLM`: inner-product
    and Hilbert-adjoint identities $\iota_l^* = \mathrm{eval}_l$ on $\ell^2(\iota; \mathcal{H})$.
* **Operator-valued matrix calculus**:
  - `lpMatrixEntry`: the $(k, l)$ operator-matrix entry
    $T_{k,l} = \mathrm{eval}_k \circ T \circ \iota_l \in \mathcal{B}(E)$ of a bounded linear
    operator $T \in \mathcal{B}(\ell^p(\iota; E))$, together with `lpMatrixEntry_def`,
    `lpMatrixEntry_apply`, linearity (`lpMatrixEntry_zero`, `lpMatrixEntry_add`,
    `lpMatrixEntry_neg`, `lpMatrixEntry_sub`, `lpMatrixEntry_smul`), and identity laws
    (`lpMatrixEntry_one_self`, `lpMatrixEntry_one_of_ne`).
  - `hasSum_lpMatrixEntry_apply`, `apply_eq_tsum_lpMatrixEntry`, `lpMatrixEntry_injective`,
    `lpMatrixEntry_ext_iff`: column-vector action $(T g)_k = \sum_{l \in \iota} T_{k,l} g_l$ and
    unique determination of $T$ by its matrix $[T_{k,l}]_{k,l \in \iota}$ for $1 \le p < \infty$.
  - `hasSum_lpMatrixEntry_mul`, `lpMatrixEntry_mul_eq_tsum`: compatibility of operator composition
    with matrix multiplication $[S T]_{k,l} = \sum_{n \in \iota} S_{k,n} T_{n,l}$ for
    $1 \le p < \infty$.
  - `matrixStar`, `matrixStar_def`, `matrixStar_apply`, `matrixStar_matrixStar`,
    `norm_matrixStar_apply`, `lpMatrixEntry_star`, `lpMatrixEntry_star_eq_matrixStar`:
    compatibility of the Hilbert-space adjoint on $\mathcal{B}(\ell^2(\iota; \mathcal{H}))$ with
    conjugate-transpose involution $([T_{k,l}]^*)_{k,l} = (T_{l,k}^*)$.
* **Operator-norm inequalities for matrix entries**:
  - `summable_norm_lpMatrixEntry_rpow`, `rpow_tsum_norm_lpMatrixEntry_le`,
    `sSup_tsum_norm_lpMatrixEntry_unit_le`, `ciSup_sSup_tsum_norm_lpMatrixEntry_unit_le`: $\ell^p$
    column-norm bounds
    $\sup_{l \in \iota} \sup_{\|f\| = 1} (\sum_{k \in \iota} \|T_{k,l} f\|^p)^{1/p} \le \|T\|$
    for $1 \le p < \infty$.
  - `norm_lpMatrixEntry_le`, `sSup_norm_lpMatrixEntry_le`, `ciSup_norm_lpMatrixEntry_le`: uniform
    entrywise operator-norm bounds $\sup_{k, l \in \iota} \|T_{k,l}\| \le \|T\|$ for
    $1 \le p \le \infty$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2501.09603v1`):
- Section 1 (`lines 127–133`): matrix calculus on
  $\mathcal{B}(\ell^2(X; \mathcal{H}))$ (`lpMatrixEntry`, `apply_eq_tsum_lpMatrixEntry`,
  `lpMatrixEntry_injective`, `hasSum_lpMatrixEntry_mul`, `lpMatrixEntry_mul_eq_tsum`,
  `matrixStar`, `lpMatrixEntry_star`, `lpMatrixEntry_star_eq_matrixStar`).
- Section 2.2 (`lines 312–333`): coordinate projections $P_l^p$
  (`lpCoordProjCLM`), column $\ell^p$-norm bound (`sSup_tsum_norm_lpMatrixEntry_unit_le`,
  `ciSup_sSup_tsum_norm_lpMatrixEntry_unit_le`), and uniform entrywise operator-norm bound
  (`norm_lpMatrixEntry_le`, `sSup_norm_lpMatrixEntry_le`, `ciSup_norm_lpMatrixEntry_le`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_09603

open scoped ENNReal InnerProductSpace

/-! ### Coordinate inclusion, evaluation, and projection on `lp` -/

/-- Single-coordinate inclusion `v ↦ (δ_{k,l} v)_{k ∈ ι}` into `lp (fun _ : ι ↦ E) p` as a
continuous `𝕜`-linear map, defined without requiring a `DecidableEq` instance on `ι`. -/
noncomputable def lpSingleCLM (𝕜 : Type*) [NormedField 𝕜] {ι : Type*} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (p : ℝ≥0∞) [Fact (1 ≤ p)] (l : ι) :
    E →L[𝕜] lp (fun _ : ι ↦ E) p := by
  classical
  exact lp.singleContinuousLinearMap 𝕜 (fun _ : ι ↦ E) p l

/-- Single-coordinate projection `f ↦ (δ_{k,l} f_k)_{k ∈ ι}` on `lp (fun _ : ι ↦ E) p` as a
continuous `𝕜`-linear map, defined as
`(lpSingleCLM 𝕜 p l).comp (lp.evalCLM 𝕜 (fun _ : ι ↦ E) p l)`. -/
noncomputable def lpCoordProjCLM (𝕜 : Type*) [NormedField 𝕜] {ι : Type*} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (p : ℝ≥0∞) [Fact (1 ≤ p)] (l : ι) :
    lp (fun _ : ι ↦ E) p →L[𝕜] lp (fun _ : ι ↦ E) p :=
  (lpSingleCLM 𝕜 p l).comp (lp.evalCLM 𝕜 (fun _ : ι ↦ E) p l)

section NormedField

variable {𝕜 : Type*} [NormedField 𝕜] {ι : Type*} {E : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Definitional unfolding of `lpCoordProjCLM` as the composition of coordinate evaluation and
single-coordinate inclusion. -/
theorem lpCoordProjCLM_def (l : ι) :
    lpCoordProjCLM 𝕜 (E := E) p l =
      (lpSingleCLM 𝕜 p l).comp (lp.evalCLM 𝕜 (fun _ : ι ↦ E) p l) := by
  rfl

/-- Evaluating `lpSingleCLM 𝕜 p l v` at the supported index `l` recovers `v`. -/
@[simp, grind =]
theorem lpSingleCLM_apply_self (l : ι) (v : E) :
    lpSingleCLM 𝕜 p l v l = v := by
  classical
  change lp.singleContinuousLinearMap 𝕜 (fun _ : ι ↦ E) p l v l = v
  simp

/-- Evaluating `lpSingleCLM 𝕜 p l v` away from `l` gives `0`. -/
@[simp, grind =]
theorem lpSingleCLM_apply_ne {k l : ι} (hkl : k ≠ l) (v : E) :
    lpSingleCLM 𝕜 p l v k = 0 := by
  classical
  change lp.singleContinuousLinearMap 𝕜 (fun _ : ι ↦ E) p l v k = 0
  simp [Pi.single_eq_of_ne hkl]

/-- Single-coordinate inclusion into `lp (fun _ : ι ↦ E) p` is an isometry. -/
@[simp, grind =]
theorem norm_lpSingleCLM_apply (l : ι) (v : E) :
    ‖lpSingleCLM 𝕜 p l v‖ = ‖v‖ := by
  classical
  have hp : 0 < p := zero_lt_one.trans_le Fact.out
  change ‖lp.singleContinuousLinearMap 𝕜 (fun _ : ι ↦ E) p l v‖ = ‖v‖
  simp [lp.norm_single hp]

/-- Composing coordinate evaluation at `l` with single-coordinate inclusion at `l` yields the
identity continuous linear map on `E`. -/
@[simp, grind =]
theorem evalCLM_comp_lpSingleCLM_self (l : ι) :
    (lp.evalCLM 𝕜 (fun _ : ι ↦ E) p l).comp (lpSingleCLM 𝕜 p l) =
      ContinuousLinearMap.id 𝕜 E := by
  ext v
  simp

/-- Composing coordinate evaluation at `k` with single-coordinate inclusion at `l ≠ k` yields `0`.
-/
@[simp, grind =]
theorem evalCLM_comp_lpSingleCLM_ne {k l : ι} (hkl : k ≠ l) :
    (lp.evalCLM 𝕜 (fun _ : ι ↦ E) p k).comp (lpSingleCLM 𝕜 (E := E) p l) = 0 := by
  ext v
  simp [hkl]

/-- Action of `lpCoordProjCLM 𝕜 p l` in terms of `lpSingleCLM 𝕜 p l`. -/
theorem lpCoordProjCLM_eq_lpSingleCLM (l : ι) (f : lp (fun _ : ι ↦ E) p) :
    lpCoordProjCLM 𝕜 p l f = lpSingleCLM 𝕜 p l (f l) := by
  rfl

/-- Evaluating `lpCoordProjCLM 𝕜 p l f` at index `l` returns `f l`. -/
@[simp, grind =]
theorem lpCoordProjCLM_apply_self (l : ι) (f : lp (fun _ : ι ↦ E) p) :
    lpCoordProjCLM 𝕜 p l f l = f l := by
  rw [lpCoordProjCLM_eq_lpSingleCLM, lpSingleCLM_apply_self]

/-- Evaluating `lpCoordProjCLM 𝕜 p l f` at any index `k ≠ l` returns `0`. -/
@[simp, grind =]
theorem lpCoordProjCLM_apply_ne {k l : ι} (hkl : k ≠ l) (f : lp (fun _ : ι ↦ E) p) :
    lpCoordProjCLM 𝕜 p l f k = 0 := by
  rw [lpCoordProjCLM_eq_lpSingleCLM, lpSingleCLM_apply_ne hkl]

/-- The `lp` norm of `lpCoordProjCLM 𝕜 p l f` equals the norm of the `l`-th coordinate `f l`. -/
@[simp, grind =]
theorem norm_lpCoordProjCLM_apply (l : ι) (f : lp (fun _ : ι ↦ E) p) :
    ‖lpCoordProjCLM 𝕜 p l f‖ = ‖f l‖ := by
  rw [lpCoordProjCLM_eq_lpSingleCLM, norm_lpSingleCLM_apply]

/-- Single-coordinate vectors at index `l` are fixed by `lpCoordProjCLM 𝕜 p l`. -/
@[simp, grind =]
theorem lpCoordProjCLM_lpSingleCLM_self (l : ι) (v : E) :
    lpCoordProjCLM 𝕜 p l (lpSingleCLM 𝕜 p l v) = lpSingleCLM 𝕜 p l v := by
  rw [lpCoordProjCLM_eq_lpSingleCLM, lpSingleCLM_apply_self]

/-- The coordinate projection `lpCoordProjCLM 𝕜 p l` is idempotent. -/
@[simp, grind =]
theorem lpCoordProjCLM_idem (l : ι) (f : lp (fun _ : ι ↦ E) p) :
    lpCoordProjCLM 𝕜 p l (lpCoordProjCLM 𝕜 p l f) = lpCoordProjCLM 𝕜 p l f := by
  rw [lpCoordProjCLM_eq_lpSingleCLM l f, lpCoordProjCLM_lpSingleCLM_self]

/-- For finite exponent `1 ≤ p < ∞`, every element `g` of `lp (fun _ : ι ↦ E) p` is the
unconditional sum of its single-coordinate inclusions `lpSingleCLM 𝕜 p l (g l)`. -/
theorem hasSum_lpSingleCLM (hp : p ≠ ∞) (g : lp (fun _ : ι ↦ E) p) :
    HasSum (fun l : ι ↦ lpSingleCLM 𝕜 p l (g l)) g := by
  classical
  exact lp.hasSum_single hp g

end NormedField

section OpNorm

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {ι : Type*} {E : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Coordinate evaluation on `lp (fun _ : ι ↦ E) p` has operator norm at most `1`. -/
theorem norm_evalCLM_le_one (k : ι) :
    ‖lp.evalCLM 𝕜 (fun _ : ι ↦ E) p k‖ ≤ 1 := by
  have hp : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  simpa only [lp.evalCLM_apply, one_mul] using lp.norm_apply_le_norm hp f k

/-- Single-coordinate inclusion into `lp (fun _ : ι ↦ E) p` has operator norm at most `1`. -/
theorem norm_lpSingleCLM_le (l : ι) :
    ‖lpSingleCLM 𝕜 (E := E) p l‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [norm_lpSingleCLM_apply, one_mul]

/-- The single-coordinate projection `lpCoordProjCLM 𝕜 p l` has operator norm at most `1`. -/
theorem norm_lpCoordProjCLM_le (l : ι) :
    ‖lpCoordProjCLM 𝕜 (E := E) p l‖ ≤ 1 := by
  have hp : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  simpa only [norm_lpCoordProjCLM_apply, one_mul] using lp.norm_apply_le_norm hp f l

end OpNorm

section Hilbert

variable {ι : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Inner product of a single-coordinate inclusion `lpSingleCLM ℂ 2 l v` on the left with any
element `g` of `lp (fun _ : ι ↦ H) 2`. -/
@[simp, grind =]
theorem inner_lpSingleCLM_left (l : ι) (v : H) (g : lp (fun _ : ι ↦ H) 2) :
    ⟪lpSingleCLM ℂ 2 l v, g⟫_ℂ = ⟪v, g l⟫_ℂ := by
  classical
  exact lp.inner_single_left (𝕜 := ℂ) l v g

/-- Inner product of any element `g` of `lp (fun _ : ι ↦ H) 2` on the left with a
single-coordinate inclusion `lpSingleCLM ℂ 2 l v` on the right. -/
@[simp, grind =]
theorem inner_lpSingleCLM_right (l : ι) (v : H) (g : lp (fun _ : ι ↦ H) 2) :
    ⟪g, lpSingleCLM ℂ 2 l v⟫_ℂ = ⟪g l, v⟫_ℂ := by
  classical
  exact lp.inner_single_right (𝕜 := ℂ) l v g

variable [CompleteSpace H]

/-- On a Hilbert direct sum `lp (fun _ : ι ↦ H) 2`, the adjoint of the `l`-th coordinate
inclusion `lpSingleCLM ℂ 2 l` is the `l`-th coordinate evaluation
`lp.evalCLM ℂ (fun _ : ι ↦ H) 2 l`. -/
@[simp, grind =]
theorem adjoint_lpSingleCLM (l : ι) :
    ContinuousLinearMap.adjoint (lpSingleCLM ℂ (E := H) 2 l) =
      lp.evalCLM ℂ (fun _ : ι ↦ H) 2 l := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro g v
  rw [lp.evalCLM_apply, inner_lpSingleCLM_right]

end Hilbert

/-! ### Operator-valued matrix calculus and entry norm bounds -/

section MatrixCalculus

variable {𝕜 : Type*} [NormedField 𝕜] {ι : Type*} {E : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The `(k, l)` operator-matrix entry `T_{k,l} : E →L[𝕜] E` of a bounded linear operator `T` on
`lp (fun _ : ι ↦ E) p`, obtained by composing inclusion at `l`, `T`, and evaluation at `k`. -/
noncomputable def lpMatrixEntry
    (T : lp (fun _ : ι ↦ E) p →L[𝕜] lp (fun _ : ι ↦ E) p) (k l : ι) : E →L[𝕜] E :=
  (lp.evalCLM 𝕜 (fun _ : ι ↦ E) p k).comp (T.comp (lpSingleCLM 𝕜 p l))

/-- Definitional unfolding of `lpMatrixEntry`. -/
theorem lpMatrixEntry_def
    (T : lp (fun _ : ι ↦ E) p →L[𝕜] lp (fun _ : ι ↦ E) p) (k l : ι) :
    lpMatrixEntry T k l =
      (lp.evalCLM 𝕜 (fun _ : ι ↦ E) p k).comp (T.comp (lpSingleCLM 𝕜 p l)) := by
  rfl

/-- Applying the `(k, l)` matrix entry of `T` to `v : E` evaluates `T (lpSingleCLM 𝕜 p l v)` at
coordinate `k`. -/
@[simp, grind =]
theorem lpMatrixEntry_apply
    (T : lp (fun _ : ι ↦ E) p →L[𝕜] lp (fun _ : ι ↦ E) p) (k l : ι) (v : E) :
    lpMatrixEntry T k l v = T (lpSingleCLM 𝕜 p l v) k := by
  rfl

/-- Every matrix entry of the zero operator on `lp (fun _ : ι ↦ E) p` is `0`. -/
@[simp, grind =]
theorem lpMatrixEntry_zero (k l : ι) :
    lpMatrixEntry (0 : lp (fun _ : ι ↦ E) p →L[𝕜] lp (fun _ : ι ↦ E) p) k l = 0 := by
  ext v
  simp

/-- Taking the `(k, l)` matrix entry of a sum of operators distributes over addition. -/
@[simp, grind =]
theorem lpMatrixEntry_add
    (S T : lp (fun _ : ι ↦ E) p →L[𝕜] lp (fun _ : ι ↦ E) p) (k l : ι) :
    lpMatrixEntry (S + T) k l = lpMatrixEntry S k l + lpMatrixEntry T k l := by
  ext v
  simp

/-- Taking the `(k, l)` matrix entry commutes with negation. -/
@[simp, grind =]
theorem lpMatrixEntry_neg
    (T : lp (fun _ : ι ↦ E) p →L[𝕜] lp (fun _ : ι ↦ E) p) (k l : ι) :
    lpMatrixEntry (-T) k l = -lpMatrixEntry T k l := by
  ext v
  simp

/-- Taking the `(k, l)` matrix entry distributes over subtraction. -/
@[simp, grind =]
theorem lpMatrixEntry_sub
    (S T : lp (fun _ : ι ↦ E) p →L[𝕜] lp (fun _ : ι ↦ E) p) (k l : ι) :
    lpMatrixEntry (S - T) k l = lpMatrixEntry S k l - lpMatrixEntry T k l := by
  ext v
  simp

/-- Taking the `(k, l)` matrix entry commutes with scalar multiplication. -/
@[simp, grind =]
theorem lpMatrixEntry_smul (c : 𝕜)
    (T : lp (fun _ : ι ↦ E) p →L[𝕜] lp (fun _ : ι ↦ E) p) (k l : ι) :
    lpMatrixEntry (c • T) k l = c • lpMatrixEntry T k l := by
  ext v
  simp

/-- Diagonal matrix entries of the identity operator `1` on `lp (fun _ : ι ↦ E) p` equal the
identity operator on `E`. -/
@[simp, grind =]
theorem lpMatrixEntry_one_self (l : ι) :
    lpMatrixEntry (1 : lp (fun _ : ι ↦ E) p →L[𝕜] lp (fun _ : ι ↦ E) p) l l =
      ContinuousLinearMap.id 𝕜 E := by
  ext v
  simp

/-- Off-diagonal matrix entries of the identity operator `1` on `lp (fun _ : ι ↦ E) p` vanish. -/
@[simp, grind =]
theorem lpMatrixEntry_one_of_ne {k l : ι} (hkl : k ≠ l) :
    lpMatrixEntry (1 : lp (fun _ : ι ↦ E) p →L[𝕜] lp (fun _ : ι ↦ E) p) k l = 0 := by
  ext v
  simp [hkl]

/-- Column-vector action in `HasSum` form: for `1 ≤ p < ∞`, the `k`-th coordinate `(T g) k` is the
unconditional sum of `lpMatrixEntry T k l (g l)` over `l : ι`. -/
theorem hasSum_lpMatrixEntry_apply (hp : p ≠ ∞)
    (T : lp (fun _ : ι ↦ E) p →L[𝕜] lp (fun _ : ι ↦ E) p)
    (g : lp (fun _ : ι ↦ E) p) (k : ι) :
    HasSum (fun l : ι ↦ lpMatrixEntry T k l (g l)) (T g k) :=
  (hasSum_lpSingleCLM (𝕜 := 𝕜) hp g).mapL ((lp.evalCLM 𝕜 (fun _ : ι ↦ E) p k).comp T)

/-- Column-vector action in `tsum` form: for `1 ≤ p < ∞`, `(T g) k = ∑' l, T_{k,l} (g l)`. -/
theorem apply_eq_tsum_lpMatrixEntry (hp : p ≠ ∞)
    (T : lp (fun _ : ι ↦ E) p →L[𝕜] lp (fun _ : ι ↦ E) p)
    (g : lp (fun _ : ι ↦ E) p) (k : ι) :
    T g k = ∑' l : ι, lpMatrixEntry T k l (g l) :=
  (hasSum_lpMatrixEntry_apply hp T g k).tsum_eq.symm

/-- Unique matrix identification: for `1 ≤ p < ∞`, a bounded linear operator on
`lp (fun _ : ι ↦ E) p` is uniquely determined by its operator-valued matrix entries. -/
theorem lpMatrixEntry_injective (hp : p ≠ ∞)
    {T₁ T₂ : lp (fun _ : ι ↦ E) p →L[𝕜] lp (fun _ : ι ↦ E) p}
    (h : ∀ k l : ι, lpMatrixEntry T₁ k l = lpMatrixEntry T₂ k l) :
    T₁ = T₂ := by
  ext g k
  rw [apply_eq_tsum_lpMatrixEntry hp T₁ g k, apply_eq_tsum_lpMatrixEntry hp T₂ g k]
  simp_rw [h k]

/-- Two bounded linear operators on `lp (fun _ : ι ↦ E) p` with `1 ≤ p < ∞` are equal if and only
if all of their operator-valued matrix entries coincide. -/
theorem lpMatrixEntry_ext_iff (hp : p ≠ ∞)
    {T₁ T₂ : lp (fun _ : ι ↦ E) p →L[𝕜] lp (fun _ : ι ↦ E) p} :
    T₁ = T₂ ↔ ∀ k l : ι, lpMatrixEntry T₁ k l = lpMatrixEntry T₂ k l :=
  ⟨fun h _ _ ↦ h ▸ rfl, lpMatrixEntry_injective hp⟩

/-- Operator composition corresponds to pointwise-convergent matrix multiplication for
`1 ≤ p < ∞`: `lpMatrixEntry (S * T) k l v` is the unconditional sum of `S_{k,n} (T_{n,l} v)` over
`n : ι`. -/
theorem hasSum_lpMatrixEntry_mul (hp : p ≠ ∞)
    (S T : lp (fun _ : ι ↦ E) p →L[𝕜] lp (fun _ : ι ↦ E) p)
    (k l : ι) (v : E) :
    HasSum (fun n : ι ↦ lpMatrixEntry S k n (lpMatrixEntry T n l v))
      (lpMatrixEntry (S * T) k l v) :=
  hasSum_lpMatrixEntry_apply hp S (T (lpSingleCLM 𝕜 p l v)) k

/-- When the operator series `∑' n, (lpMatrixEntry S k n).comp (lpMatrixEntry T n l)` is summable
in `E →L[𝕜] E`, it equals the `(k, l)` matrix entry of the product `S * T` for `1 ≤ p < ∞`. -/
theorem lpMatrixEntry_mul_eq_tsum (hp : p ≠ ∞)
    (S T : lp (fun _ : ι ↦ E) p →L[𝕜] lp (fun _ : ι ↦ E) p) (k l : ι)
    (hsum : Summable fun n : ι ↦ (lpMatrixEntry S k n).comp (lpMatrixEntry T n l)) :
    lpMatrixEntry (S * T) k l =
      ∑' n : ι, (lpMatrixEntry S k n).comp (lpMatrixEntry T n l) := by
  ext v
  rw [tsum_apply hsum]
  exact (hasSum_lpMatrixEntry_mul hp S T k l v).tsum_eq.symm

/-- For `1 ≤ p < ∞`, every column `(lpMatrixEntry T k l f)_{k ∈ ι}` of an operator `T` on
`lp (fun _ : ι ↦ E) p` applied to `f : E` has `p`-summable norms. -/
theorem summable_norm_lpMatrixEntry_rpow (hp : p ≠ ∞)
    (T : lp (fun _ : ι ↦ E) p →L[𝕜] lp (fun _ : ι ↦ E) p) (l : ι) (f : E) :
    Summable fun k : ι ↦ ‖lpMatrixEntry T k l f‖ ^ p.toReal := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  exact (lp.memℓp (T (lpSingleCLM 𝕜 p l f))).summable hp_pos

end MatrixCalculus

/-! ### Conjugate-transpose involution on operator-valued matrices -/

section Involution

variable {ι : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Conjugate-transpose involution `([M_{k,l}])^* := [(M_{l,k})†]` on `H →L[ℂ] H`-valued matrices
indexed by `ι`. -/
noncomputable def matrixStar (M : ι → ι → (H →L[ℂ] H)) : ι → ι → (H →L[ℂ] H) :=
  fun k l ↦ ContinuousLinearMap.adjoint (M l k)

/-- Definitional unfolding of `matrixStar`. -/
theorem matrixStar_def (M : ι → ι → (H →L[ℂ] H)) :
    matrixStar M = fun k l ↦ ContinuousLinearMap.adjoint (M l k) := by
  rfl

/-- The `(k, l)` entry of `matrixStar M` is the Hilbert-space adjoint of `M l k`. -/
@[simp, grind =]
theorem matrixStar_apply (M : ι → ι → (H →L[ℂ] H)) (k l : ι) :
    matrixStar M k l = ContinuousLinearMap.adjoint (M l k) := by
  rfl

/-- The conjugate-transpose involution `matrixStar` is involutive. -/
@[simp, grind =]
theorem matrixStar_matrixStar (M : ι → ι → (H →L[ℂ] H)) :
    matrixStar (matrixStar M) = M := by
  funext k l
  simp [matrixStar_apply]

/-- Each entry `(matrixStar M) k l` has the same operator norm as `M l k`. -/
@[grind =]
theorem norm_matrixStar_apply (M : ι → ι → (H →L[ℂ] H)) (k l : ι) :
    ‖matrixStar M k l‖ = ‖M l k‖ :=
  ContinuousLinearMap.adjoint.norm_map (M l k)

/-- Taking the Hilbert-space adjoint (`star`) in `lp (fun _ : ι ↦ H) 2 →L[ℂ] lp (fun _ : ι ↦ H) 2`
corresponds entrywise to taking the adjoint of the transposed entry `lpMatrixEntry T l k`. -/
@[simp, grind =]
theorem lpMatrixEntry_star
    (T : lp (fun _ : ι ↦ H) 2 →L[ℂ] lp (fun _ : ι ↦ H) 2) (k l : ι) :
    lpMatrixEntry (star T) k l = ContinuousLinearMap.adjoint (lpMatrixEntry T l k) := by
  have hadj_eval :
      ContinuousLinearMap.adjoint (lp.evalCLM ℂ (fun _ : ι ↦ H) 2 l) =
        lpSingleCLM ℂ (E := H) 2 l := by
    rw [← adjoint_lpSingleCLM (H := H) l, ContinuousLinearMap.adjoint_adjoint]
  rw [lpMatrixEntry_def, lpMatrixEntry_def, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, adjoint_lpSingleCLM, hadj_eval,
    ← ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.comp_assoc]

/-- The matrix representation of `star T` on `lp (fun _ : ι ↦ H) 2` equals `matrixStar` of the
matrix representation of `T`. -/
theorem lpMatrixEntry_star_eq_matrixStar
    (T : lp (fun _ : ι ↦ H) 2 →L[ℂ] lp (fun _ : ι ↦ H) 2) :
    lpMatrixEntry (star T) = matrixStar (lpMatrixEntry T) := by
  funext k l
  exact lpMatrixEntry_star T k l

end Involution

/-! ### Operator-norm bounds for columns and entries -/

section OpNormInequalities

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {ι : Type*} {E : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- For `1 ≤ p < ∞`, the `ℓ^p` norm `(∑' k, ‖T_{k,l} f‖ ^ p) ^ (1 / p)` of the `l`-th column of
`T` applied to `f : E` is bounded by `‖T‖ * ‖f‖`. -/
theorem rpow_tsum_norm_lpMatrixEntry_le (hp : p ≠ ∞)
    (T : lp (fun _ : ι ↦ E) p →L[𝕜] lp (fun _ : ι ↦ E) p) (l : ι) (f : E) :
    (∑' k : ι, ‖lpMatrixEntry T k l f‖ ^ p.toReal) ^ (1 / p.toReal) ≤ ‖T‖ * ‖f‖ := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  calc
    (∑' k : ι, ‖lpMatrixEntry T k l f‖ ^ p.toReal) ^ (1 / p.toReal)
      = ‖T (lpSingleCLM 𝕜 p l f)‖ := (lp.norm_eq_tsum_rpow hp_pos _).symm
    _ ≤ ‖T‖ * ‖lpSingleCLM 𝕜 p l f‖ := T.le_opNorm _
    _ = ‖T‖ * ‖f‖ := by rw [norm_lpSingleCLM_apply]

/-- Column `ℓ^p` operator-norm inequality in joint `sSup` form: for `1 ≤ p < ∞`, the supremum over
all `l : ι` and unit vectors `f : E` (`‖f‖ = 1`) of `(∑' k, ‖T_{k,l} f‖ ^ p) ^ (1 / p)` is at most
`‖T‖`. -/
theorem sSup_tsum_norm_lpMatrixEntry_unit_le (hp : p ≠ ∞)
    (T : lp (fun _ : ι ↦ E) p →L[𝕜] lp (fun _ : ι ↦ E) p) :
    sSup {r : ℝ | ∃ (l : ι) (f : E), ‖f‖ = 1 ∧
      r = (∑' k : ι, ‖lpMatrixEntry T k l f‖ ^ p.toReal) ^ (1 / p.toReal)} ≤ ‖T‖ := by
  refine Real.sSup_le ?_ (norm_nonneg T)
  rintro r ⟨l, f, hf, rfl⟩
  simpa only [hf, mul_one] using rpow_tsum_norm_lpMatrixEntry_le hp T l f

/-- Column `ℓ^p` operator-norm inequality in nested supremum form: for `1 ≤ p < ∞`,
`⨆ l, sSup { (∑' k, ‖T_{k,l} f‖ ^ p) ^ (1 / p) | ‖f‖ = 1 } ≤ ‖T‖`. -/
theorem ciSup_sSup_tsum_norm_lpMatrixEntry_unit_le (hp : p ≠ ∞)
    (T : lp (fun _ : ι ↦ E) p →L[𝕜] lp (fun _ : ι ↦ E) p) :
    (⨆ l : ι, sSup {r : ℝ | ∃ f : E, ‖f‖ = 1 ∧
      r = (∑' k : ι, ‖lpMatrixEntry T k l f‖ ^ p.toReal) ^ (1 / p.toReal)}) ≤ ‖T‖ := by
  refine Real.iSup_le (fun l ↦ Real.sSup_le ?_ (norm_nonneg T)) (norm_nonneg T)
  rintro r ⟨f, hf, rfl⟩
  simpa only [hf, mul_one] using rpow_tsum_norm_lpMatrixEntry_le hp T l f

/-- For any `1 ≤ p ≤ ∞` (including `p = ∞`), every matrix entry `lpMatrixEntry T k l` has operator
norm bounded by `‖T‖`. -/
theorem norm_lpMatrixEntry_le
    (T : lp (fun _ : ι ↦ E) p →L[𝕜] lp (fun _ : ι ↦ E) p) (k l : ι) :
    ‖lpMatrixEntry T k l‖ ≤ ‖T‖ := by
  have hp : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun v ↦ ?_
  calc
    ‖lpMatrixEntry T k l v‖
      = ‖T (lpSingleCLM 𝕜 p l v) k‖ := rfl
    _ ≤ ‖T (lpSingleCLM 𝕜 p l v)‖ := lp.norm_apply_le_norm hp _ k
    _ ≤ ‖T‖ * ‖lpSingleCLM 𝕜 p l v‖ := T.le_opNorm _
    _ = ‖T‖ * ‖v‖ := by rw [norm_lpSingleCLM_apply]

/-- Uniform entrywise operator-norm inequality in `sSup` form: for `1 ≤ p ≤ ∞`, the supremum of
`‖lpMatrixEntry T k l‖` over all `k, l : ι` is at most `‖T‖`. -/
theorem sSup_norm_lpMatrixEntry_le
    (T : lp (fun _ : ι ↦ E) p →L[𝕜] lp (fun _ : ι ↦ E) p) :
    sSup {r : ℝ | ∃ k l : ι, r = ‖lpMatrixEntry T k l‖} ≤ ‖T‖ := by
  refine Real.sSup_le ?_ (norm_nonneg T)
  rintro r ⟨k, l, rfl⟩
  exact norm_lpMatrixEntry_le T k l

/-- Uniform entrywise operator-norm inequality in indexed `iSup` form: for `1 ≤ p ≤ ∞`,
`⨆ k, ⨆ l, ‖lpMatrixEntry T k l‖ ≤ ‖T‖`. -/
theorem ciSup_norm_lpMatrixEntry_le
    (T : lp (fun _ : ι ↦ E) p →L[𝕜] lp (fun _ : ι ↦ E) p) :
    (⨆ (k : ι) (l : ι), ‖lpMatrixEntry T k l‖) ≤ ‖T‖ :=
  Real.iSup_le (fun k ↦ Real.iSup_le (fun l ↦ norm_lpMatrixEntry_le T k l) (norm_nonneg T))
    (norm_nonneg T)

end OpNormInequalities

end Papers.arxiv_2501_09603
