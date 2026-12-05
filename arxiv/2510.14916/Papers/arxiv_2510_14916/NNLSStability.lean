module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip Bělík, Jesse Chan, Akil Narayan,
   "Efficient and Robust Carathéodory-Steinitz Pruning of Positive Discrete Measures",
   arXiv:2510.14916 (v3), https://arxiv.org/abs/2510.14916v3. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.Analysis.InnerProductSpace.MoorePenrose
public import Papers.arxiv_2510_14916.DiscreteMeasures

import Mathlib.Data.Finset.Max
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.Basic

/-!
# Full Lawson-Hanson Non-Negative Least Squares Algorithm and KKT Optimality

This module formalizes the non-negative least squares (NNLS) formulation of positive quadrature
pruning and the constructive full Lawson-Hanson active-set algorithm (`\bs{w} \gets \bs{w} +
\alpha(\bs{s} - \bs{w})`) with unconditional finite termination ($2^M$ outer-iteration bound) and
Karush-Kuhn-Tucker global optimality, following Section 2.3, Table 1, and Supplementary Section S4
(`supp_content.tex:171`) of `arXiv:2510.14916` (v3). (The simplified Lawson-Hanson variant of
Algorithm 4 `alg:nnls` is formalized in `SimplifiedNNLS`.)

## Main declarations

* `nnlsObjective`, `nnlsDualVec`, `nnlsSubproblemVec`: squared $\ell_2$ moment residual
  $\lVert \mathbf{V}^T \mathbf{v} - \boldsymbol{\eta} \rVert_2^2$, negative half-gradient dual
  vector $\mathbf{d} = \mathbf{V}(\boldsymbol{\eta} - \mathbf{V}^T \mathbf{w})$, and active-set
  Moore-Penrose least-squares vector $(\mathbf{V}_{P*}^T)^\dagger \boldsymbol{\eta}$.
* `nnlsDualVec_nnlsSubproblemVec_eq_zero`, `linearIndependent_insert_of_nnlsDualVec_pos`,
  `nnlsDualVec_nnlsSubproblemVec_eq_zero_of_card_eq`: normal-equation orthogonality on the active
  set, preservation of active-row linear independence, and zero dual residual at full rank $|P|=N$.
* `lawsonHansonNNLS`, `lawsonHansonOuterIters_le_two_pow`, `lawsonHansonNNLS_isGlobalMin`:
  constructive full Lawson-Hanson NNLS algorithm with worst-case $2^M$ outer-iteration bound and
  KKT global optimality on $\mathbb{R}^M_+$.

## Source correspondence

* `contents.tex` (`arXiv:2510.14916` v3):
  - Section `\label{ssec:alternatives}`, `\eqref{eq:nnls}`: `nnlsObjective`,
    `lawsonHansonNNLS_isGlobalMin`.
  - Table `\label{tab:asymptotics}`: `lawsonHansonOuterIters_le_two_pow`.
* `supp_content.tex` (`arXiv:2510.14916` v3):
  - Section `\label{app:nnls_stability}`, full Lawson-Hanson note (`supp_content.tex:171`):
    `nnlsDualVec`, `nnlsSubproblemVec`, `nnlsInnerLoop`, `lawsonHansonNNLS`.
-/

public section

open MeasureTheory InnerProductSpace
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2510_14916

section SubproblemAndNormalEquations

/-- Squared $\ell_2$ moment residual $\lVert \mathbf{V}^T \mathbf{v} - \boldsymbol{\eta} \rVert_2^2$
minimized over nonnegative weights $\mathbf{v} \geq 0$ in NNLS quadrature pruning. -/
def nnlsObjective {ι : Type*} [Fintype ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) (v : ι → ℝ) : ℝ :=
  ∑ n : Fin N, ((Vᵀ *ᵥ v) n - η n) ^ 2

/-- Definitional unfolding of `nnlsObjective`. -/
theorem nnlsObjective_def {ι : Type*} [Fintype ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) (v : ι → ℝ) :
    nnlsObjective V η v = ∑ n : Fin N, ((Vᵀ *ᵥ v) n - η n) ^ 2 := by rfl

/-- Dual vector $\mathbf{d} = \mathbf{V}(\boldsymbol{\eta} - \mathbf{V}^T \mathbf{w}) =
-\frac{1}{2}\nabla_{\mathbf{w}} \lVert \mathbf{V}^T \mathbf{w} - \boldsymbol{\eta} \rVert_2^2$
guiding active-set selection in Lawson-Hanson NNLS. -/
def nnlsDualVec {ι : Type*} [Fintype ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) (w : ι → ℝ) : ι → ℝ :=
  V *ᵥ (η - Vᵀ *ᵥ w)

/-- Definitional unfolding of `nnlsDualVec`. -/
theorem nnlsDualVec_def {ι : Type*} [Fintype ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) (w : ι → ℝ) :
    nnlsDualVec V η w = V *ᵥ (η - Vᵀ *ᵥ w) := by rfl

/-- Componentwise expansion of `nnlsDualVec`. -/
@[simp, grind =]
theorem nnlsDualVec_apply {ι : Type*} [Fintype ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) (w : ι → ℝ) (i : ι) :
    nnlsDualVec V η w i = ∑ n : Fin N, V i n * (η n - (Vᵀ *ᵥ w) n) := by
  simp [nnlsDualVec, Matrix.mulVec, dotProduct]

private noncomputable def subproblemOp {ι : Type*} {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (P : Finset ι) :
    EuclideanSpace ℝ P →ₗ[ℝ] EuclideanSpace ℝ (Fin N) := by
  classical
  exact (V.submatrix (Subtype.val : P → ι) id)ᵀ.toEuclideanLin

private lemma subproblemOp_apply_ofLp {ι : Type*} {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (P : Finset ι) (x : EuclideanSpace ℝ P) (n : Fin N) :
    (subproblemOp V P x).ofLp n = ∑ p : P, V p.1 n * x.ofLp p := by
  classical
  change ((V.submatrix (Subtype.val : P → ι) id)ᵀ *ᵥ x.ofLp) n = _
  simp [Matrix.mulVec, dotProduct]

private lemma inner_moorePenrose_residual {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (A : E →ₗ[ℝ] F) (y : F) (z : E) :
    inner ℝ (A z) (y - A (A.moorePenroseInverse y)) = 0 := by
  have hMP := A.isMoorePenroseInverse_moorePenroseInverse
  have h1 : inner ℝ (A z) y = inner ℝ (A z) (A (A.moorePenroseInverse y)) := by
    calc inner ℝ (A z) y
        = inner ℝ ((A ∘ₗ A.moorePenroseInverse) (A z)) y := by
            rw [LinearMap.comp_apply, hMP.apply_apply_apply]
      _ = inner ℝ (A z) ((A ∘ₗ A.moorePenroseInverse) y) := hMP.isSymmetric_comp (A z) y
      _ = inner ℝ (A z) (A (A.moorePenroseInverse y)) := rfl
  rw [inner_sub_right, h1, sub_self]

/-- Unconstrained least-squares vector $\mathbf{s}(P)$ supported on `P`, equal on `P` to the
Moore-Penrose pseudoinverse solution $(\mathbf{V}_{P*}^T)^\dagger \boldsymbol{\eta}$ and `0`
outside `P`. -/
noncomputable def nnlsSubproblemVec {ι : Type*} {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (P : Finset ι) (η : Fin N → ℝ) : ι → ℝ := by
  classical
  exact fun i ↦
    if hi : i ∈ P then
      ((subproblemOp V P).moorePenroseInverse (WithLp.toLp 2 η)).ofLp ⟨i, hi⟩
    else 0

/-- Outside the active set `P`, `nnlsSubproblemVec V P η` vanishes. -/
@[simp, grind =]
theorem nnlsSubproblemVec_outside {ι : Type*} {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (P : Finset ι) (η : Fin N → ℝ) {i : ι} (hi : i ∉ P) :
    nnlsSubproblemVec V P η i = 0 := by
  classical
  simp [nnlsSubproblemVec, hi]

/-- On the empty active set, `nnlsSubproblemVec` is identically zero. -/
@[simp]
theorem nnlsSubproblemVec_empty {ι : Type*} {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) :
    nnlsSubproblemVec V ∅ η = 0 := by
  ext i
  exact nnlsSubproblemVec_outside V ∅ η (Finset.notMem_empty i)

/-- On `p ∈ P`, `nnlsSubproblemVec` agrees with `LinearMap.moorePenroseInverse` of the transposed
active-row submatrix. -/
theorem nnlsSubproblemVec_mem_eq {ι : Type*} [DecidableEq ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (P : Finset ι) (η : Fin N → ℝ) {p : ι} (hp : p ∈ P) :
    nnlsSubproblemVec V P η p =
      (((V.submatrix (Subtype.val : P → ι) id)ᵀ.toEuclideanLin).moorePenroseInverse
        (WithLp.toLp 2 η)).ofLp ⟨p, hp⟩ := by
  have h_op : subproblemOp V P = (V.submatrix (Subtype.val : P → ι) id)ᵀ.toEuclideanLin := by
    ext x n
    rw [subproblemOp_apply_ofLp]
    change _ = ((V.submatrix (Subtype.val : P → ι) id)ᵀ *ᵥ x.ofLp) n
    simp [Matrix.mulVec, dotProduct]
  classical
  simp only [nnlsSubproblemVec, hp, ↓reduceDIte, h_op]

private lemma moorePenroseInverse_comp_equiv {α β : Type*} [Fintype α] [Fintype β]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (e : α ≃ β) (A : EuclideanSpace ℝ β →ₗ[ℝ] F) :
    let U : EuclideanSpace ℝ α ≃ₗ[ℝ] EuclideanSpace ℝ β :=
      { toFun := fun x ↦ WithLp.toLp 2 (x.ofLp ∘ e.symm)
        invFun := fun y ↦ WithLp.toLp 2 (y.ofLp ∘ e)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun x ↦ by ext i; simp
        right_inv := fun y ↦ by ext j; simp }
    (A ∘ₗ U.toLinearMap).moorePenroseInverse = U.symm.toLinearMap ∘ₗ A.moorePenroseInverse := by
  intro U
  have hMP := A.isMoorePenroseInverse_moorePenroseInverse
  have hU_inner : ∀ (x : EuclideanSpace ℝ α) (y : EuclideanSpace ℝ β),
      inner ℝ (U x) y = inner ℝ x (U.symm y) := by
    intro x y
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    change (∑ j : β, y.ofLp j * x.ofLp (e.symm j)) = ∑ i : α, y.ofLp (e i) * x.ofLp i
    rw [← Equiv.sum_comp e fun j ↦ y.ofLp j * x.ofLp (e.symm j)]
    exact Finset.sum_congr rfl fun i _ ↦ by simp
  symm
  rw [← LinearMap.isMoorePenroseInverse_iff_eq_moorePenroseInverse]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext x
    simp [LinearMap.comp_apply, hMP.apply_apply_apply]
  · ext y
    simp [LinearMap.comp_apply, hMP.apply_apply_apply']
  · intro y₁ y₂
    have hcomp : (A ∘ₗ U.toLinearMap) ∘ₗ (U.symm.toLinearMap ∘ₗ A.moorePenroseInverse) =
        A ∘ₗ A.moorePenroseInverse := by
      ext z
      simp [LinearMap.comp_apply]
    rw [hcomp]
    exact hMP.isSymmetric_comp y₁ y₂
  · intro x₁ x₂
    have hsym := hMP.isSymmetric_comp' (U x₁) (U x₂)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hsym ⊢
    calc inner ℝ (U.symm (A.moorePenroseInverse (A (U x₁)))) x₂
        = inner ℝ x₂ (U.symm (A.moorePenroseInverse (A (U x₁)))) := real_inner_comm _ _
      _ = inner ℝ (U x₂) (A.moorePenroseInverse (A (U x₁))) := (hU_inner x₂ _).symm
      _ = inner ℝ (A.moorePenroseInverse (A (U x₁))) (U x₂) := real_inner_comm _ _
      _ = inner ℝ (U x₁) (A.moorePenroseInverse (A (U x₂))) := hsym
      _ = inner ℝ x₁ (U.symm (A.moorePenroseInverse (A (U x₂)))) := hU_inner x₁ _

/-- Representation of `nnlsSubproblemVec` on `Fin M` via the canonical order embedding
`P.orderEmbOfFin rfl : Fin P.card ↪o Fin M`. -/
theorem nnlsSubproblemVec_orderEmbOfFin {M N : ℕ}
    (V : Matrix (Fin M) (Fin N) ℝ) (P : Finset (Fin M)) (η : Fin N → ℝ) (k : Fin P.card) :
    nnlsSubproblemVec V P η (P.orderEmbOfFin rfl k) =
      (((V.submatrix (P.orderEmbOfFin rfl) id)ᵀ.toEuclideanLin).moorePenroseInverse
        (WithLp.toLp 2 η)).ofLp k := by
  let e : Fin P.card ≃ P := (P.orderIsoOfFin rfl).toEquiv
  have hk : P.orderEmbOfFin rfl k ∈ P := P.orderEmbOfFin_mem rfl k
  rw [nnlsSubproblemVec_mem_eq V P η hk]
  set A := (V.submatrix (Subtype.val : P → Fin M) id)ᵀ.toEuclideanLin
  set B := (V.submatrix (P.orderEmbOfFin rfl) id)ᵀ.toEuclideanLin
  have hB : B = A ∘ₗ
      ({ toFun := fun x : EuclideanSpace ℝ (Fin P.card) ↦ WithLp.toLp 2 (x.ofLp ∘ e.symm)
         invFun := fun y : EuclideanSpace ℝ P ↦ WithLp.toLp 2 (y.ofLp ∘ e)
         map_add' := fun _ _ ↦ rfl
         map_smul' := fun _ _ ↦ rfl
         left_inv := fun x ↦ by ext i; simp
         right_inv := fun y ↦ by ext j; simp } :
          EuclideanSpace ℝ (Fin P.card) ≃ₗ[ℝ] EuclideanSpace ℝ P).toLinearMap := by
    ext x n
    change ((V.submatrix (P.orderEmbOfFin rfl) id)ᵀ *ᵥ x.ofLp) n =
      ((V.submatrix (Subtype.val : P → Fin M) id)ᵀ *ᵥ (x.ofLp ∘ e.symm)) n
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Function.comp_apply]
    exact ((Equiv.sum_comp e fun q ↦ V q.1 n * x.ofLp (e.symm q)).symm.trans
      (Finset.sum_congr rfl fun j _ ↦ by simp [e])).symm
  rw [hB, moorePenroseInverse_comp_equiv e A]
  rfl

/-- Linear dependence of `nnlsSubproblemVec V P η` on the moment vector `η`. -/
noncomputable def nnlsSubproblemLinearMap {ι : Type*} {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (P : Finset ι) : (Fin N → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun := nnlsSubproblemVec V P
  map_add' η₁ η₂ := by
    classical
    ext i
    by_cases hi : i ∈ P
    · have hadd : WithLp.toLp 2 (η₁ + η₂) = WithLp.toLp 2 η₁ + WithLp.toLp 2 η₂ := rfl
      simp [nnlsSubproblemVec, hi, hadd, map_add]
    · simp [nnlsSubproblemVec, hi]
  map_smul' c η := by
    classical
    ext i
    by_cases hi : i ∈ P
    · have hsmul : WithLp.toLp 2 (c • η) = c • WithLp.toLp 2 η := rfl
      simp [nnlsSubproblemVec, hi, hsmul, map_smul]
    · simp [nnlsSubproblemVec, hi]

/-- Application of `nnlsSubproblemLinearMap` reduces to `nnlsSubproblemVec`. -/
@[simp]
theorem nnlsSubproblemLinearMap_apply {ι : Type*} {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (P : Finset ι) (η : Fin N → ℝ) :
    nnlsSubproblemLinearMap V P η = nnlsSubproblemVec V P η := by rfl

private lemma mulVec_transpose_eq_subproblemOp {ι : Type*} [Fintype ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (P : Finset ι) {v : ι → ℝ} (hv : ∀ i ∉ P, v i = 0) (n : Fin N) :
    (Vᵀ *ᵥ v) n = (subproblemOp V P (WithLp.toLp 2 fun p : P ↦ v p.1)).ofLp n := by
  classical
  rw [subproblemOp_apply_ofLp, Matrix.mulVec, dotProduct]
  have hsub : ∑ i : ι, Vᵀ n i * v i = ∑ i ∈ P, V i n * v i := by
    rw [← Finset.sum_subset (Finset.subset_univ P)]
    · exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.transpose_apply]
    · intro i _ hi
      simp [hv i hi]
  rw [hsub, ← Finset.sum_attach P]
  rfl

/-- Normal-equation orthogonality: for $\mathbf{s} = \mathrm{nnlsSubproblemVec}(\mathbf{V}, P,
\boldsymbol{\eta})$, the dual vector $\mathbf{d} = \mathbf{V}(\boldsymbol{\eta} -
\mathbf{V}^T \mathbf{s})$ vanishes on every active index $p \in P$. -/
theorem nnlsDualVec_nnlsSubproblemVec_eq_zero {ι : Type*} [Fintype ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (P : Finset ι) (η : Fin N → ℝ) {p : ι} (hp : p ∈ P) :
    nnlsDualVec V η (nnlsSubproblemVec V P η) p = 0 := by
  classical
  let A := subproblemOp V P
  let sP : EuclideanSpace ℝ P := A.moorePenroseInverse (WithLp.toLp 2 η)
  have hs : (WithLp.toLp 2 fun q : P ↦ nnlsSubproblemVec V P η q.1) = sP := by
    ext q
    simp [nnlsSubproblemVec, q.2, sP, A]
  have hmul : ∀ n : Fin N, (Vᵀ *ᵥ nnlsSubproblemVec V P η) n = (A sP).ofLp n := fun n ↦ by
    rw [mulVec_transpose_eq_subproblemOp V P (fun i hi ↦ nnlsSubproblemVec_outside V P η hi) n, hs]
  let ep : EuclideanSpace ℝ P := WithLp.toLp 2 fun q : P ↦ if q.1 = p then (1 : ℝ) else 0
  have hep : ∀ n : Fin N, (A ep).ofLp n = V p n := fun n ↦ by
    rw [subproblemOp_apply_ofLp]
    have hp_mem : (⟨p, hp⟩ : P) ∈ (Finset.univ : Finset P) := Finset.mem_univ _
    rw [Finset.sum_eq_single ⟨p, hp⟩ (fun q _ hq ↦ ?_) (fun h ↦ False.elim (h hp_mem))]
    · simp [ep]
    · have hne : q.1 ≠ p := fun h ↦ hq (Subtype.ext h)
      simp [ep, hne]
  have horth := inner_moorePenrose_residual A (WithLp.toLp 2 η) ep
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at horth
  rw [nnlsDualVec_apply, ← horth]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hsub : (WithLp.toLp 2 η - A sP).ofLp n = η n - (A sP).ofLp n := rfl
  rw [hmul n, hep n, hsub, mul_comm]

private lemma dot_residual_eq_sum_mul_dual {ι : Type*} [Fintype ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) (u w : ι → ℝ) :
    (∑ n : Fin N, (Vᵀ *ᵥ u) n * (η n - (Vᵀ *ᵥ w) n)) =
      ∑ i : ι, u i * nnlsDualVec V η w i := by
  simp only [nnlsDualVec_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  ring

/-- Pythagorean identity for `nnlsObjective` around `nnlsSubproblemVec V P η` on any vector `v`
supported in `P`. -/
theorem nnlsObjective_eq_add_sq_of_support_subset {ι : Type*} [Fintype ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (P : Finset ι) (η : Fin N → ℝ) {v : ι → ℝ}
    (hv : ∀ i ∉ P, v i = 0) :
    nnlsObjective V η v =
      nnlsObjective V η (nnlsSubproblemVec V P η) +
        ∑ n : Fin N, ((Vᵀ *ᵥ (v - nnlsSubproblemVec V P η)) n) ^ 2 := by
  classical
  let s := nnlsSubproblemVec V P η
  have hcross : ∑ n : Fin N, (Vᵀ *ᵥ (v - s)) n * (η n - (Vᵀ *ᵥ s) n) = 0 := by
    rw [dot_residual_eq_sum_mul_dual]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : i ∈ P
    · rw [nnlsDualVec_nnlsSubproblemVec_eq_zero V P η hi, mul_zero]
    · simp [s, hv i hi, nnlsSubproblemVec_outside V P η hi]
  have hlin : ∀ n : Fin N, (Vᵀ *ᵥ v) n - η n =
      ((Vᵀ *ᵥ s) n - η n) + (Vᵀ *ᵥ (v - s)) n := fun n ↦ by
    have hsub := congrFun (Matrix.mulVec_sub Vᵀ v s) n
    simp only [Pi.sub_apply] at hsub
    linarith
  simp only [nnlsObjective_def]
  calc ∑ n : Fin N, ((Vᵀ *ᵥ v) n - η n) ^ 2
      = ∑ n : Fin N, (((Vᵀ *ᵥ s) n - η n) ^ 2 + ((Vᵀ *ᵥ (v - s)) n) ^ 2 -
          2 * ((Vᵀ *ᵥ (v - s)) n * (η n - (Vᵀ *ᵥ s) n))) := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [hlin n]
          ring
    _ = (∑ n : Fin N, ((Vᵀ *ᵥ s) n - η n) ^ 2) +
          (∑ n : Fin N, ((Vᵀ *ᵥ (v - s)) n) ^ 2) -
          2 * ∑ n : Fin N, (Vᵀ *ᵥ (v - s)) n * (η n - (Vᵀ *ᵥ s) n) := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    _ = (∑ n : Fin N, ((Vᵀ *ᵥ s) n - η n) ^ 2) +
          ∑ n : Fin N, ((Vᵀ *ᵥ (v - s)) n) ^ 2 := by
          rw [hcross, mul_zero, sub_zero]

/-- Subproblem optimality: `nnlsSubproblemVec V P η` minimizes `nnlsObjective V η` over all
vectors vanishing outside `P`. -/
theorem nnlsObjective_nnlsSubproblemVec_le {ι : Type*} [Fintype ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (P : Finset ι) (η : Fin N → ℝ) {v : ι → ℝ}
    (hv : ∀ i ∉ P, v i = 0) :
    nnlsObjective V η (nnlsSubproblemVec V P η) ≤ nnlsObjective V η v := by
  rw [nnlsObjective_eq_add_sq_of_support_subset V P η hv]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Any index `m` with strictly positive dual value lies outside the current active set `P`. -/
theorem notMem_of_nnlsDualVec_pos {ι : Type*} [Fintype ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (P : Finset ι) (η : Fin N → ℝ) {m : ι}
    (hm : 0 < nnlsDualVec V η (nnlsSubproblemVec V P η) m) :
    m ∉ P := by
  intro hmP
  exact hm.ne' (nnlsDualVec_nnlsSubproblemVec_eq_zero V P η hmP)

/-- Active-set linear independence preservation: if the rows `{V p | p ∈ P}` are linearly
independent and `nnlsDualVec V η (nnlsSubproblemVec V P η) m > 0`, then inserting `m` into `P`
preserves linear independence of the active rows. -/
theorem linearIndependent_insert_of_nnlsDualVec_pos {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (P : Finset ι) (η : Fin N → ℝ) {m : ι}
    (hLI : LinearIndependent ℝ (fun p : P ↦ V p.1))
    (hm : 0 < nnlsDualVec V η (nnlsSubproblemVec V P η) m) :
    LinearIndependent ℝ (fun p : ↥(insert m P) ↦ V p.1) := by
  have hmP : m ∉ P := notMem_of_nnlsDualVec_pos V P η hm
  let s := nnlsSubproblemVec V P η
  rw [Fintype.linearIndependent_iff] at hLI ⊢
  intro c hc
  have h_eval : ∀ n : Fin N, ∑ q : ↥(insert m P), c q * V q.1 n = 0 := fun n ↦ by
    have := congrFun hc n
    simpa [Finset.sum_apply, Pi.smul_apply] using this
  have h_dual : ∑ q : ↥(insert m P), c q * nnlsDualVec V η s q.1 = 0 := by
    calc ∑ q : ↥(insert m P), c q * nnlsDualVec V η s q.1
        = ∑ q : ↥(insert m P), ∑ n : Fin N, c q * V q.1 n * (η n - (Vᵀ *ᵥ s) n) := by
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            rw [nnlsDualVec_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun n _ ↦ by ring
      _ = ∑ n : Fin N, (∑ q : ↥(insert m P), c q * V q.1 n) * (η n - (Vᵀ *ᵥ s) n) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun n _ ↦ (Finset.sum_mul _ _ _).symm
      _ = 0 := Finset.sum_eq_zero fun n _ ↦ by rw [h_eval n, zero_mul]
  let qm : ↥(insert m P) := ⟨m, Finset.mem_insert_self m P⟩
  have hcm_mul : c qm * nnlsDualVec V η s m = 0 := by
    rw [← h_dual]
    symm
    refine Finset.sum_eq_single qm (fun q _ hq ↦ ?_) (fun h ↦ False.elim (h (Finset.mem_univ qm)))
    have hqP : q.1 ∈ P := by
      rcases Finset.mem_insert.mp q.2 with hqm | hqP
      · exact False.elim (hq (Subtype.ext hqm))
      · exact hqP
    rw [nnlsDualVec_nnlsSubproblemVec_eq_zero V P η hqP, mul_zero]
  have hcm : c qm = 0 := (mul_eq_zero.mp hcm_mul).resolve_right hm.ne'
  have hc_sub : ∑ p : P, c ⟨p.1, Finset.mem_insert_of_mem p.2⟩ • V p.1 = 0 := by
    ext n
    have hsum := h_eval n
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ qm), hcm, zero_mul, zero_add] at hsum
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [← hsum]
    refine Finset.sum_bij (fun (p : P) _ ↦ (⟨p.1, Finset.mem_insert_of_mem p.2⟩ : ↥(insert m P)))
      (fun p _ ↦ Finset.mem_erase.mpr ⟨fun h ↦ by
        have hp_eq : p.1 = m := Subtype.mk.inj h
        exact hmP (hp_eq ▸ p.2), Finset.mem_univ _⟩)
      (fun a _ b _ hab ↦ Subtype.ext (Subtype.mk.inj hab))
      (fun q hq ↦ ?_) (fun _ _ ↦ rfl)
    have hq_ne : q.1 ≠ m := fun h ↦ (Finset.mem_erase.mp hq).1 (Subtype.ext h)
    exact ⟨⟨q.1, (Finset.mem_insert.mp q.2).resolve_left hq_ne⟩, Finset.mem_univ _, rfl⟩
  have hcP := hLI (fun p : P ↦ c ⟨p.1, Finset.mem_insert_of_mem p.2⟩) hc_sub
  intro q
  rcases Finset.mem_insert.mp q.2 with hqm | hqP
  · have hqq : q = qm := Subtype.ext hqm
    rw [hqq, hcm]
  · exact hcP ⟨q.1, hqP⟩

/-- Full-rank invertibility: when $|P| = N$ on `Fin M` and the active rows are linearly
independent, the square submatrix $\mathbf{V}_{P*} \in \mathbb{R}^{N \times N}$ is invertible. -/
theorem isUnit_submatrix_of_card_eq {M N : ℕ}
    (V : Matrix (Fin M) (Fin N) ℝ) (P : Finset (Fin M))
    (hLI : LinearIndependent ℝ (fun p : P ↦ V p.1)) (hcard : P.card = N) :
    IsUnit (V.submatrix (P.orderEmbOfFin hcard) id) := by
  let B := V.submatrix (P.orderEmbOfFin hcard) id
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet0
  have hdetT : Bᵀ.det = 0 := by rwa [Matrix.det_transpose]
  obtain ⟨c, hc_ne, hc0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
  let e : Fin N ≃ P := (P.orderIsoOfFin hcard).toEquiv
  have hsum : ∑ p : P, c (e.symm p) • V p.1 = 0 := by
    ext n
    have hn := congrFun hc0 n
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, B, Matrix.submatrix_apply,
      id_eq, Pi.zero_apply] at hn
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [← hn, ← Equiv.sum_comp e fun p ↦ c (e.symm p) * V p.1 n]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [e, mul_comm]
  have hc_all := Fintype.linearIndependent_iff.mp hLI (fun p ↦ c (e.symm p)) hsum
  apply hc_ne
  ext k
  simpa using hc_all (e k)

/-- Exact moment recovery when $|P| = N$ and the active rows are linearly independent:
$\mathbf{V}^T \mathrm{nnlsSubproblemVec}(\mathbf{V}, P, \boldsymbol{\eta}') = \boldsymbol{\eta}'$
for every right-hand side $\boldsymbol{\eta}' \in \mathbb{R}^N$. -/
theorem mulVec_nnlsSubproblemVec_eq_of_card_eq {ι : Type*} [Fintype ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (P : Finset ι)
    (hLI : LinearIndependent ℝ (fun p : P ↦ V p.1)) (hcard : P.card = N)
    (η' : Fin N → ℝ) :
    Vᵀ *ᵥ nnlsSubproblemVec V P η' = η' := by
  classical
  let A := subproblemOp V P
  have hinj : Function.Injective A := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    have hsum : ∑ p : P, x.ofLp p • V p.1 = 0 := by
      ext n
      have hn : (A x).ofLp n = 0 := by rw [hx]; rfl
      rw [subproblemOp_apply_ofLp] at hn
      simpa [Finset.sum_apply, Pi.smul_apply, mul_comm] using hn
    have hx0 := Fintype.linearIndependent_iff.mp hLI x.ofLp hsum
    ext p
    exact hx0 p
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ P) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) := by
    rw [finrank_euclideanSpace, finrank_euclideanSpace, Fintype.card_coe, Fintype.card_fin, hcard]
  have hsurj : Function.Surjective A :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
  have hright := LinearMap.congr_fun (A.comp_moorePenroseInverse_of_surjective hsurj)
    (WithLp.toLp 2 η')
  ext n
  rw [mulVec_transpose_eq_subproblemOp V P (fun i hi ↦ nnlsSubproblemVec_outside V P η' hi) n]
  have hs : (WithLp.toLp 2 fun p : P ↦ nnlsSubproblemVec V P η' p.1) =
      A.moorePenroseInverse (WithLp.toLp 2 η') := by
    ext p
    simp [nnlsSubproblemVec, p.2, A]
  rw [hs]
  exact congrFun (congrArg WithLp.ofLp hright) n

/-- When $|P| = N$ and the active rows are linearly independent, the dual vector vanishes
identically across all indices for every right-hand side $\boldsymbol{\eta}' \in \mathbb{R}^N$. -/
theorem nnlsDualVec_nnlsSubproblemVec_eq_zero_of_card_eq {ι : Type*} [Fintype ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (P : Finset ι)
    (hLI : LinearIndependent ℝ (fun p : P ↦ V p.1)) (hcard : P.card = N)
    (η' : Fin N → ℝ) :
    nnlsDualVec V η' (nnlsSubproblemVec V P η') = 0 := by
  rw [nnlsDualVec_def, mulVec_nnlsSubproblemVec_eq_of_card_eq V P hLI hcard η', sub_self,
    Matrix.mulVec_zero]

end SubproblemAndNormalEquations

section LawsonHansonAlgorithm

private noncomputable def finsetArgmax {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hS : S.Nonempty) : ι :=
  (S.exists_max_image f hS).choose

private lemma finsetArgmax_mem {ι : Type*} (S : Finset ι) (f : ι → ℝ) (hS : S.Nonempty) :
    finsetArgmax S f hS ∈ S := by
  exact (S.exists_max_image f hS).choose_spec.1

private lemma le_finsetArgmax {ι : Type*} (S : Finset ι) (f : ι → ℝ) (hS : S.Nonempty)
    {j : ι} (hj : j ∈ S) :
    f j ≤ f (finsetArgmax S f hS) := by
  exact (S.exists_max_image f hS).choose_spec.2 j hj

private lemma finsetArgmax_eq_of_unique {ι : Type*} (S : Finset ι) (f : ι → ℝ) (hS : S.Nonempty)
    {m₀ : ι} (hm₀ : m₀ ∈ S) (huniq : ∀ j ∈ S, j ≠ m₀ → f j < f m₀) :
    finsetArgmax S f hS = m₀ := by
  by_contra hne
  exact (huniq _ (finsetArgmax_mem S f hS) hne).not_ge (le_finsetArgmax S f hS hm₀)

private noncomputable def finsetArgmin {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hS : S.Nonempty) : ι :=
  (S.exists_min_image f hS).choose

private lemma finsetArgmin_mem {ι : Type*} (S : Finset ι) (f : ι → ℝ) (hS : S.Nonempty) :
    finsetArgmin S f hS ∈ S := by
  exact (S.exists_min_image f hS).choose_spec.1

private lemma finsetArgmin_le {ι : Type*} (S : Finset ι) (f : ι → ℝ) (hS : S.Nonempty)
    {j : ι} (hj : j ∈ S) :
    f (finsetArgmin S f hS) ≤ f j := by
  exact (S.exists_min_image f hS).choose_spec.2 j hj

private lemma finsetArgmin_eq_of_unique {ι : Type*} (S : Finset ι) (f : ι → ℝ) (hS : S.Nonempty)
    {i₀ : ι} (hi₀ : i₀ ∈ S) (huniq : ∀ j ∈ S, j ≠ i₀ → f i₀ < f j) :
    finsetArgmin S f hS = i₀ := by
  by_contra hne
  exact (huniq _ (finsetArgmin_mem S f hS) hne).not_ge (finsetArgmin_le S f hS hi₀)

/-- Step-length ratio $-w_i / (s_i - w_i)$ minimized over $Q = \{i \in P \mid s_i \leq 0\}$ in the
inner loop of Lawson-Hanson NNLS. -/
noncomputable def nnlsStepRatio {ι : Type*} (w s : ι → ℝ) (i : ι) : ℝ :=
  -w i / (s i - w i)

/-- Componentwise unfolding of `nnlsStepRatio`. -/
@[simp, grind =]
theorem nnlsStepRatio_apply {ι : Type*} (w s : ι → ℝ) (i : ι) :
    nnlsStepRatio w s i = -w i / (s i - w i) := by rfl

private lemma nnlsStepRatio_eq_div_sub {ι : Type*} (w s : ι → ℝ) (i : ι) :
    nnlsStepRatio w s i = w i / (w i - s i) := by
  rw [nnlsStepRatio_apply]
  have hneg : s i - w i = -(w i - s i) := by ring
  rw [hneg, neg_div_neg_eq]

private lemma nnlsStepRatio_mem_Icc {ι : Type*} {w s : ι → ℝ} {i : ι}
    (hw : 0 ≤ w i) (hs : s i ≤ 0) :
    0 ≤ nnlsStepRatio w s i ∧ nnlsStepRatio w s i ≤ 1 := by
  rw [nnlsStepRatio_eq_div_sub]
  rcases hw.eq_or_lt with hw0 | hw_pos
  · simp [← hw0]
  · have hden : 0 < w i - s i := by linarith
    exact ⟨div_nonneg hw hden.le, (div_le_one hden).mpr (by linarith)⟩

private lemma nnlsStepRatio_pos {ι : Type*} {w s : ι → ℝ} {i : ι}
    (hw : 0 < w i) (hs : s i ≤ 0) :
    0 < nnlsStepRatio w s i := by
  rw [nnlsStepRatio_eq_div_sub]
  exact div_pos hw (by linarith)

/-- Inner downdate loop of Lawson-Hanson NNLS: while $Q = \{i \in P \mid s_i \leq 0\}$ is nonempty,
selects $i_{\mathrm{rem}} \in \arg\min_{i \in Q} \frac{-w_i}{s_i - w_i}$, updates $\mathbf{w}$
along $\mathbf{s} - \mathbf{w}$ zeroing $w_{i_{\mathrm{rem}}}$, removes $i_{\mathrm{rem}}$ from $P$,
and recomputes $\mathbf{s} = (\mathbf{V}_{P*}^T)^\dagger \boldsymbol{\eta}$. -/
noncomputable def nnlsInnerLoop {ι : Type*} {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) (P : Finset ι) (w : ι → ℝ) :
    Finset ι × (ι → ℝ) := by
  classical
  let s := nnlsSubproblemVec V P η
  let Q := P.filter (fun i ↦ s i ≤ 0)
  exact if hQ : Q.Nonempty then
    let iRem := finsetArgmin Q (nnlsStepRatio w s) hQ
    let α := nnlsStepRatio w s iRem
    let w' : ι → ℝ := fun i ↦ if i = iRem then 0 else w i + α * (s i - w i)
    nnlsInnerLoop V η (P.erase iRem) w'
  else
    (P, s)
termination_by P.card
decreasing_by
  classical
  exact Finset.card_erase_lt_of_mem (Finset.mem_of_mem_filter _ (finsetArgmin_mem _ _ hQ))

private lemma nnlsObjective_convex {ι : Type*} [Fintype ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) (w s : ι → ℝ) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    nnlsObjective V η (fun i ↦ w i + α * (s i - w i)) ≤
      (1 - α) * nnlsObjective V η w + α * nnlsObjective V η s := by
  have hvec : (fun i ↦ w i + α * (s i - w i)) = (1 - α) • w + α • s := by
    ext i
    simp [Pi.add_apply, Pi.smul_apply]
    ring
  rw [hvec, nnlsObjective_def, nnlsObjective_def, nnlsObjective_def, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  have hmv : (Vᵀ *ᵥ ((1 - α) • w + α • s)) n - η n =
      (1 - α) * ((Vᵀ *ᵥ w) n - η n) + α * ((Vᵀ *ᵥ s) n - η n) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  rw [hmv]
  have hdiff : (1 - α) * ((Vᵀ *ᵥ w) n - η n) ^ 2 + α * ((Vᵀ *ᵥ s) n - η n) ^ 2 -
      ((1 - α) * ((Vᵀ *ᵥ w) n - η n) + α * ((Vᵀ *ᵥ s) n - η n)) ^ 2 =
      α * (1 - α) * (((Vᵀ *ᵥ w) n - η n) - ((Vᵀ *ᵥ s) n - η n)) ^ 2 := by ring
  have hnn : 0 ≤ α * (1 - α) * (((Vᵀ *ᵥ w) n - η n) - ((Vᵀ *ᵥ s) n - η n)) ^ 2 :=
    mul_nonneg (mul_nonneg hα0 (by linarith)) (sq_nonneg _)
  linarith

private lemma innerStep_vec_eq_convex {ι : Type*} [DecidableEq ι]
    {P : Finset ι} {w s : ι → ℝ} (hw_nn : ∀ i ∈ P, 0 ≤ w i)
    (hQ : (P.filter (fun i ↦ s i ≤ 0)).Nonempty) :
    let Q := P.filter (fun i ↦ s i ≤ 0)
    let iRem := finsetArgmin Q (nnlsStepRatio w s) hQ
    let α := nnlsStepRatio w s iRem
    (fun i ↦ if i = iRem then 0 else w i + α * (s i - w i)) =
      fun i ↦ w i + α * (s i - w i) := by
  intro Q iRem α
  have hiQ : iRem ∈ Q := finsetArgmin_mem Q (nnlsStepRatio w s) hQ
  have hiP : iRem ∈ P := (Finset.mem_filter.mp hiQ).1
  have hsi : s iRem ≤ 0 := (Finset.mem_filter.mp hiQ).2
  have hwi : 0 ≤ w iRem := hw_nn iRem hiP
  ext i
  by_cases h : i = iRem
  · subst h
    simp only [↓reduceIte]
    rcases hwi.eq_or_lt with hw0 | hw_pos
    · simp [α, ← hw0]
    · have hden : w iRem - s iRem ≠ 0 := by linarith
      dsimp [α]
      rw [nnlsStepRatio_eq_div_sub]
      have hmul : w iRem / (w iRem - s iRem) * (s iRem - w iRem) =
          -(w iRem / (w iRem - s iRem) * (w iRem - s iRem)) := by ring
      rw [hmul, div_mul_cancel₀ _ hden]
      ring
  · simp [h]

private lemma innerStep_invariants {ι : Type*} [DecidableEq ι]
    {P : Finset ι} {w s : ι → ℝ}
    (hw_out : ∀ i ∉ P, w i = 0) (hs_out : ∀ i ∉ P, s i = 0)
    (hw_nn : ∀ i ∈ P, 0 ≤ w i)
    (hQ : (P.filter (fun i ↦ s i ≤ 0)).Nonempty) :
    let Q := P.filter (fun i ↦ s i ≤ 0)
    let iRem := finsetArgmin Q (nnlsStepRatio w s) hQ
    let α := nnlsStepRatio w s iRem
    let w' : ι → ℝ := fun i ↦ if i = iRem then 0 else w i + α * (s i - w i)
    (∀ i ∉ P.erase iRem, w' i = 0) ∧ (∀ i ∈ P.erase iRem, 0 ≤ w' i) := by
  intro Q iRem α w'
  have hiQ : iRem ∈ Q := finsetArgmin_mem Q (nnlsStepRatio w s) hQ
  have hα_Icc := nnlsStepRatio_mem_Icc (hw_nn iRem (Finset.mem_filter.mp hiQ).1)
    (Finset.mem_filter.mp hiQ).2
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · by_cases h : i = iRem
    · simp [w', h]
    · have hiP : i ∉ P := fun hp ↦ hi (Finset.mem_erase.mpr ⟨h, hp⟩)
      simp [w', h, hw_out i hiP, hs_out i hiP]
  · obtain ⟨hne, hiP⟩ := Finset.mem_erase.mp hi
    simp only [w', hne, ↓reduceIte]
    by_cases hsi : s i ≤ 0
    · have hjQ : i ∈ Q := Finset.mem_filter.mpr ⟨hiP, hsi⟩
      have hle : α ≤ nnlsStepRatio w s i := finsetArgmin_le Q (nnlsStepRatio w s) hQ hjQ
      rcases (hw_nn i hiP).eq_or_lt with hw0 | hw_pos
      · have hα0 : α = 0 := le_antisymm (by simpa [← hw0] using hle) hα_Icc.1
        simp [← hw0, hα0]
      · have hden : 0 < w i - s i := by linarith
        rw [nnlsStepRatio_eq_div_sub, le_div_iff₀ hden] at hle
        linarith
    · push Not at hsi
      have : w i + α * (s i - w i) = (1 - α) * w i + α * s i := by ring
      rw [this]
      exact add_nonneg (mul_nonneg (by linarith [hα_Icc.2]) (hw_nn i hiP))
        (mul_nonneg hα_Icc.1 hsi.le)

/-- Properties of `nnlsInnerLoop`: returns a subset `P' ⊆ P` with `w' = nnlsSubproblemVec V P' η`
strictly positive on `P'`. -/
theorem nnlsInnerLoop_spec {ι : Type*} {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) (P : Finset ι) (w : ι → ℝ) :
    (nnlsInnerLoop V η P w).1 ⊆ P ∧
      (nnlsInnerLoop V η P w).2 = nnlsSubproblemVec V (nnlsInnerLoop V η P w).1 η ∧
      ∀ i ∈ (nnlsInnerLoop V η P w).1, 0 < (nnlsInnerLoop V η P w).2 i := by
  classical
  suffices ∀ k : ℕ, ∀ (P : Finset ι) (w : ι → ℝ), P.card = k →
      (nnlsInnerLoop V η P w).1 ⊆ P ∧
        (nnlsInnerLoop V η P w).2 = nnlsSubproblemVec V (nnlsInnerLoop V η P w).1 η ∧
        ∀ i ∈ (nnlsInnerLoop V η P w).1, 0 < (nnlsInnerLoop V η P w).2 i from
    this P.card P w rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro P w hk
    rw [nnlsInnerLoop]
    dsimp only
    split_ifs with hQ
    · let s := nnlsSubproblemVec V P η
      let Q := P.filter (fun i ↦ s i ≤ 0)
      let iRem := finsetArgmin Q (nnlsStepRatio w s) hQ
      have hiP : iRem ∈ P := (Finset.mem_filter.mp (finsetArgmin_mem Q _ hQ)).1
      have hcard : (P.erase iRem).card < k := hk ▸ Finset.card_erase_lt_of_mem hiP
      obtain ⟨hsub, heq, hpos⟩ := ih (P.erase iRem).card hcard (P.erase iRem) _ rfl
      exact ⟨hsub.trans (Finset.erase_subset iRem P), heq, hpos⟩
    · refine ⟨Finset.Subset.refl P, rfl, fun i hi ↦ ?_⟩
      by_contra hle
      push Not at hle
      exact hQ ⟨i, Finset.mem_filter.mpr ⟨hi, hle⟩⟩

/-- Termination equation for `nnlsInnerLoop` when all active-set subproblem weights are
strictly positive. -/
theorem nnlsInnerLoop_eq_self_of_pos {ι : Type*} {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) (P : Finset ι) (w : ι → ℝ)
    (hpos : ∀ i ∈ P, 0 < nnlsSubproblemVec V P η i) :
    nnlsInnerLoop V η P w = (P, nnlsSubproblemVec V P η) := by
  classical
  rw [nnlsInnerLoop]
  have hQ : ¬ (P.filter (fun i ↦ nnlsSubproblemVec V P η i ≤ 0)).Nonempty := by
    rintro ⟨i, hi⟩
    exact (hpos i (Finset.mem_filter.mp hi).1).not_ge (Finset.mem_filter.mp hi).2
  simp [hQ]

/-- One-step unfolding equation for `nnlsInnerLoop` when `iRem` is the unique minimizer of
`nnlsStepRatio w (nnlsSubproblemVec V P η)` over $Q = \{i \in P \mid s_i \leq 0\}$. -/
theorem nnlsInnerLoop_eq_step_of_unique {ι : Type*} {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) (P : Finset ι) (w : ι → ℝ) {iRem : ι}
    (hiRemP : iRem ∈ P) (hiRem_le : nnlsSubproblemVec V P η iRem ≤ 0)
    (huniq : ∀ j ∈ P, nnlsSubproblemVec V P η j ≤ 0 → j ≠ iRem →
      nnlsStepRatio w (nnlsSubproblemVec V P η) iRem <
        nnlsStepRatio w (nnlsSubproblemVec V P η) j) :
    let s := nnlsSubproblemVec V P η
    let α := nnlsStepRatio w s iRem
    let w' : ι → ℝ := fun i ↦ @ite ℝ (i = iRem) (Classical.propDecidable _) 0
      (w i + α * (s i - w i))
    nnlsInnerLoop V η P w =
      nnlsInnerLoop V η (@Finset.erase ι (Classical.decEq ι) P iRem) w' := by
  classical
  let s := nnlsSubproblemVec V P η
  let Q := P.filter (fun i ↦ s i ≤ 0)
  have hQ : Q.Nonempty := ⟨iRem, Finset.mem_filter.mpr ⟨hiRemP, hiRem_le⟩⟩
  dsimp only
  rw [nnlsInnerLoop]
  dsimp only
  split_ifs with hQ'
  · have harg : finsetArgmin (P.filter (fun i ↦ s i ≤ 0)) (nnlsStepRatio w s) hQ' = iRem :=
      finsetArgmin_eq_of_unique _ (nnlsStepRatio w s) hQ'
        (Finset.mem_filter.mpr ⟨hiRemP, hiRem_le⟩) fun j hj hne ↦
        huniq j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2 hne
    rw [harg]
  · exact False.elim (hQ' hQ)

private lemma nnlsInnerLoop_objective_le {ι : Type*} [Fintype ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) (P : Finset ι) (w : ι → ℝ)
    (hw_out : ∀ i ∉ P, w i = 0) (hw_nn : ∀ i ∈ P, 0 ≤ w i) :
    nnlsObjective V η (nnlsInnerLoop V η P w).2 ≤ nnlsObjective V η w := by
  classical
  suffices ∀ k : ℕ, ∀ (P : Finset ι) (w : ι → ℝ), P.card = k →
      (∀ i ∉ P, w i = 0) → (∀ i ∈ P, 0 ≤ w i) →
      nnlsObjective V η (nnlsInnerLoop V η P w).2 ≤ nnlsObjective V η w from
    this P.card P w rfl hw_out hw_nn
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro P w hk hw_out hw_nn
    rw [nnlsInnerLoop]
    dsimp only
    let s := nnlsSubproblemVec V P η
    have hs_le : nnlsObjective V η s ≤ nnlsObjective V η w :=
      nnlsObjective_nnlsSubproblemVec_le V P η hw_out
    split_ifs with hQ
    · set Q := P.filter (fun i ↦ s i ≤ 0)
      set iRem := finsetArgmin Q (nnlsStepRatio w s) hQ
      set α := nnlsStepRatio w s iRem
      set w' : ι → ℝ := fun i ↦ if i = iRem then 0 else w i + α * (s i - w i)
      have hiQ : iRem ∈ Q := finsetArgmin_mem Q (nnlsStepRatio w s) hQ
      have hiP : iRem ∈ P := (Finset.mem_filter.mp hiQ).1
      have hα := nnlsStepRatio_mem_Icc (hw_nn iRem hiP) (Finset.mem_filter.mp hiQ).2
      have hinv := innerStep_invariants hw_out (fun i hi ↦ nnlsSubproblemVec_outside V P η hi)
        hw_nn hQ
      have hcard : (P.erase iRem).card < k := hk ▸ Finset.card_erase_lt_of_mem hiP
      have hrec := ih (P.erase iRem).card hcard (P.erase iRem) w' rfl hinv.1 hinv.2
      have hw'_eq : w' = fun i ↦ w i + α * (s i - w i) := innerStep_vec_eq_convex hw_nn hQ
      have hw'_le : nnlsObjective V η w' ≤ nnlsObjective V η w := by
        rw [hw'_eq]
        have hconv := nnlsObjective_convex V η w s hα.1 hα.2
        have hmul := mul_le_mul_of_nonneg_left hs_le hα.1
        linarith
      exact hrec.trans hw'_le
    · exact hs_le

private lemma nnlsSubproblemVec_insert_descent {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (P : Finset ι) (η : Fin N → ℝ) {m : ι}
    (hm : 0 < nnlsDualVec V η (nnlsSubproblemVec V P η) m) :
    nnlsObjective V η (nnlsSubproblemVec V (insert m P) η) <
      nnlsObjective V η (nnlsSubproblemVec V P η) ∧
    0 < nnlsSubproblemVec V (insert m P) η m := by
  let w := nnlsSubproblemVec V P η
  let s₁ := nnlsSubproblemVec V (insert m P) η
  let d := nnlsDualVec V η w
  have hmP : m ∉ P := notMem_of_nnlsDualVec_pos V P η hm
  have hcol_ne : ∃ n : Fin N, V m n ≠ 0 := by
    by_contra hall
    push Not at hall
    have : d m = 0 := by simp [d, hall]
    exact hm.ne' this
  let c : ℝ := ∑ n : Fin N, (V m n) ^ 2
  have hc_pos : 0 < c := by
    obtain ⟨n₀, hn₀⟩ := hcol_ne
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hn₀)
      (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ n₀))
  let t : ℝ := d m / c
  let v : ι → ℝ := fun i ↦ w i + (if i = m then t else 0)
  have hv_out : ∀ i ∉ insert m P, v i = 0 := fun i hi ↦ by
    have him : i ≠ m := fun h ↦ hi (h ▸ Finset.mem_insert_self m P)
    have hiP : i ∉ P := fun hp ↦ hi (Finset.mem_insert_of_mem hp)
    simp [v, him, w, nnlsSubproblemVec_outside V P η hiP]
  have hv_obj : nnlsObjective V η v = nnlsObjective V η w - (d m) ^ 2 / c := by
    have hmv : ∀ n : Fin N, (Vᵀ *ᵥ v) n - η n = ((Vᵀ *ᵥ w) n - η n) + t * V m n := fun n ↦ by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, v, mul_add,
        Finset.sum_add_distrib]
      have hsingle : (∑ i : ι, V i n * (if i = m then t else 0)) = t * V m n := by
        rw [Finset.sum_eq_single m (fun j _ hj ↦ by simp [hj])
          (fun h ↦ False.elim (h (Finset.mem_univ m)))]
        simp [mul_comm]
      linarith
    have hdm : ∑ n : Fin N, V m n * ((Vᵀ *ᵥ w) n - η n) = -d m := by
      have := nnlsDualVec_apply V η w m
      calc ∑ n : Fin N, V m n * ((Vᵀ *ᵥ w) n - η n)
          = -∑ n : Fin N, V m n * (η n - (Vᵀ *ᵥ w) n) := by
              rw [← Finset.sum_neg_distrib]
              exact Finset.sum_congr rfl fun n _ ↦ by ring
        _ = -d m := by rw [← this]
    simp only [nnlsObjective_def]
    calc ∑ n : Fin N, ((Vᵀ *ᵥ v) n - η n) ^ 2
        = ∑ n : Fin N, (((Vᵀ *ᵥ w) n - η n) ^ 2 + 2 * t * (V m n * ((Vᵀ *ᵥ w) n - η n)) +
            t ^ 2 * (V m n) ^ 2) := by
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [hmv n]
            ring
      _ = nnlsObjective V η w + 2 * t * (-d m) + t ^ 2 * c := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
              hdm]
            rfl
      _ = nnlsObjective V η w - (d m) ^ 2 / c := by
            dsimp [t]
            field_simp [hc_pos.ne']
            ring
  have hobj_lt : nnlsObjective V η s₁ < nnlsObjective V η w := by
    have hle := nnlsObjective_nnlsSubproblemVec_le V (insert m P) η hv_out
    have hpos_div : 0 < (d m) ^ 2 / c := div_pos (sq_pos_of_pos hm) hc_pos
    linarith
  refine ⟨hobj_lt, ?_⟩
  have h1 : ∑ n : Fin N, (Vᵀ *ᵥ (s₁ - w)) n * (η n - (Vᵀ *ᵥ s₁) n) = 0 := by
    rw [dot_residual_eq_sum_mul_dual]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : i ∈ insert m P
    · rw [nnlsDualVec_nnlsSubproblemVec_eq_zero V (insert m P) η hi, mul_zero]
    · have hiP : i ∉ P := fun hp ↦ hi (Finset.mem_insert_of_mem hp)
      simp [s₁, w, nnlsSubproblemVec_outside V (insert m P) η hi,
        nnlsSubproblemVec_outside V P η hiP]
  have h2 : ∑ n : Fin N, (Vᵀ *ᵥ (s₁ - w)) n * (η n - (Vᵀ *ᵥ w) n) = s₁ m * d m := by
    rw [dot_residual_eq_sum_mul_dual]
    rw [Finset.sum_eq_single m]
    · simp [w, nnlsSubproblemVec_outside V P η hmP, d]
    · intro i _ him
      by_cases hiP : i ∈ P
      · rw [nnlsDualVec_nnlsSubproblemVec_eq_zero V P η hiP, mul_zero]
      · have hi_ins : i ∉ insert m P := fun h ↦ by
          rcases Finset.mem_insert.mp h with rfl | hp
          · exact him rfl
          · exact hiP hp
        simp [s₁, w, nnlsSubproblemVec_outside V (insert m P) η hi_ins,
          nnlsSubproblemVec_outside V P η hiP]
    · intro h
      exact False.elim (h (Finset.mem_univ m))
  have hsq : ∑ n : Fin N, ((Vᵀ *ᵥ (s₁ - w)) n) ^ 2 = s₁ m * d m := by
    calc ∑ n : Fin N, ((Vᵀ *ᵥ (s₁ - w)) n) ^ 2
        = ∑ n : Fin N, (Vᵀ *ᵥ (s₁ - w)) n * ((η n - (Vᵀ *ᵥ w) n) - (η n - (Vᵀ *ᵥ s₁) n)) := by
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            have hsub := congrFun (Matrix.mulVec_sub Vᵀ s₁ w) n
            simp only [Pi.sub_apply] at hsub
            rw [hsub]
            ring
      _ = (∑ n : Fin N, (Vᵀ *ᵥ (s₁ - w)) n * (η n - (Vᵀ *ᵥ w) n)) -
            ∑ n : Fin N, (Vᵀ *ᵥ (s₁ - w)) n * (η n - (Vᵀ *ᵥ s₁) n) := by
            simp only [mul_sub, Finset.sum_sub_distrib]
      _ = s₁ m * d m := by rw [h2, h1, sub_zero]
  by_contra hs_nonpos
  push Not at hs_nonpos
  have hprod_le : s₁ m * d m ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hs_nonpos hm.le
  have hsum_zero : ∑ n : Fin N, ((Vᵀ *ᵥ (s₁ - w)) n) ^ 2 = 0 :=
    le_antisymm (hsq ▸ hprod_le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hall_zero : ∀ n : Fin N, (Vᵀ *ᵥ s₁) n = (Vᵀ *ᵥ w) n := fun n ↦ by
    have hsq0 : ((Vᵀ *ᵥ (s₁ - w)) n) ^ 2 = 0 :=
      le_antisymm
        (hsum_zero ▸ Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ n))
        (sq_nonneg _)
    have h0 : (Vᵀ *ᵥ (s₁ - w)) n = 0 := sq_eq_zero_iff.mp hsq0
    have hsub := congrFun (Matrix.mulVec_sub Vᵀ s₁ w) n
    simp only [Pi.sub_apply] at hsub
    linarith
  have heq_obj : nnlsObjective V η s₁ = nnlsObjective V η w := by
    simp only [nnlsObjective_def]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [hall_zero n]
  exact hobj_lt.ne heq_obj

private lemma outerStep_strict_descent {ι : Type*} [Fintype ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (P : Finset ι) (η : Fin N → ℝ)
    (hpos : ∀ i ∈ P, 0 < nnlsSubproblemVec V P η i) {m : ι}
    (hm : 0 < nnlsDualVec V η (nnlsSubproblemVec V P η) m) :
    nnlsObjective V η
      (nnlsSubproblemVec V
        (nnlsInnerLoop V η (by classical exact insert m P) (nnlsSubproblemVec V P η)).1 η) <
      nnlsObjective V η (nnlsSubproblemVec V P η) := by
  classical
  set w := nnlsSubproblemVec V P η
  set P₁ := insert m P
  set s₁ := nnlsSubproblemVec V P₁ η
  obtain ⟨hs₁_lt, hs₁_pos⟩ := nnlsSubproblemVec_insert_descent V P η hm
  rw [← (nnlsInnerLoop_spec V η P₁ w).2.1]
  rw [nnlsInnerLoop]
  dsimp only
  split_ifs with hQ
  · set Q := P₁.filter (fun i ↦ nnlsSubproblemVec V P₁ η i ≤ 0)
    set iRem := finsetArgmin Q (nnlsStepRatio w (nnlsSubproblemVec V P₁ η)) hQ
    set α := nnlsStepRatio w (nnlsSubproblemVec V P₁ η) iRem
    set w' : ι → ℝ :=
      fun i ↦ if i = iRem then 0 else w i + α * (nnlsSubproblemVec V P₁ η i - w i)
    have hiQ : iRem ∈ Q := finsetArgmin_mem Q _ hQ
    have hiP₁ : iRem ∈ P₁ := (Finset.mem_filter.mp hiQ).1
    have hsi : s₁ iRem ≤ 0 := (Finset.mem_filter.mp hiQ).2
    have him : iRem ≠ m := by
      intro h
      rw [h] at hsi
      exact hs₁_pos.not_ge hsi
    have hiP : iRem ∈ P := (Finset.mem_insert.mp hiP₁).resolve_left him
    have hwi_pos : 0 < w iRem := hpos iRem hiP
    have hα_pos : 0 < α := nnlsStepRatio_pos hwi_pos hsi
    have hα_le : α ≤ 1 := (nnlsStepRatio_mem_Icc hwi_pos.le hsi).2
    have hw_out : ∀ i ∉ P₁, w i = 0 := fun i hi ↦
      nnlsSubproblemVec_outside V P η (fun hp ↦ hi (Finset.mem_insert_of_mem hp))
    have hw_nn : ∀ i ∈ P₁, 0 ≤ w i := fun i hi ↦ by
      rcases Finset.mem_insert.mp hi with rfl | hip
      · simp [w, nnlsSubproblemVec_outside V P η (notMem_of_nnlsDualVec_pos V P η hm)]
      · exact (hpos i hip).le
    have hinv := innerStep_invariants hw_out (fun i hi ↦ nnlsSubproblemVec_outside V P₁ η hi)
      hw_nn hQ
    have hrec_le := nnlsInnerLoop_objective_le V η (P₁.erase iRem) w' hinv.1 hinv.2
    have hw'_eq : w' = fun i ↦ w i + α * (s₁ i - w i) := innerStep_vec_eq_convex hw_nn hQ
    have hw'_lt : nnlsObjective V η w' < nnlsObjective V η w := by
      rw [hw'_eq]
      have hconv := nnlsObjective_convex V η w s₁ hα_pos.le hα_le
      have hmul := mul_lt_mul_of_pos_left hs₁_lt hα_pos
      linarith
    exact lt_of_le_of_lt hrec_le hw'_lt
  · exact hs₁_lt

/-- Newly entered dual-positive index `m` always receives a strictly positive least-squares weight
in the enlarged subproblem `insert m P`. -/
theorem nnlsSubproblemVec_insert_pos_of_dual_pos {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (P : Finset ι) (η : Fin N → ℝ) {m : ι}
    (hm : 0 < nnlsDualVec V η (nnlsSubproblemVec V P η) m) :
    0 < nnlsSubproblemVec V (insert m P) η m := by
  exact (nnlsSubproblemVec_insert_descent V P η hm).2

private lemma card_lower_activeSets_lt {ι : Type*} [Fintype ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) {P P' : Finset ι}
    (hlt : nnlsObjective V η (nnlsSubproblemVec V P' η) <
      nnlsObjective V η (nnlsSubproblemVec V P η)) :
    (Finset.univ.filter (fun S : Finset ι ↦
      nnlsObjective V η (nnlsSubproblemVec V S η) <
        nnlsObjective V η (nnlsSubproblemVec V P' η))).card <
    (Finset.univ.filter (fun S : Finset ι ↦
      nnlsObjective V η (nnlsSubproblemVec V S η) <
        nnlsObjective V η (nnlsSubproblemVec V P η))).card := by
  classical
  refine Finset.card_lt_card ⟨fun S hS ↦ ?_, fun hsub ↦ ?_⟩
  · rw [Finset.mem_filter] at hS ⊢
    exact ⟨Finset.mem_univ S, lt_trans hS.2 hlt⟩
  · have hmem : P' ∈ Finset.univ.filter (fun S : Finset ι ↦
        nnlsObjective V η (nnlsSubproblemVec V S η) <
          nnlsObjective V η (nnlsSubproblemVec V P η)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ P', hlt⟩
    exact (Finset.mem_filter.mp (hsub hmem)).2.false

/-- Outer active-set loop of Lawson-Hanson NNLS: starting from active set `P` whose subproblem
weights are strictly positive, terminates when `d ≤ 0` or inserts the dual-maximizing index `m`
and runs `nnlsInnerLoop`. -/
noncomputable def nnlsOuterLoop {ι : Type*} [Fintype ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) (P : Finset ι)
    (_hpos : ∀ i ∈ P, 0 < nnlsSubproblemVec V P η i) : Finset ι × (ι → ℝ) := by
  classical
  let w := nnlsSubproblemVec V P η
  let d := nnlsDualVec V η w
  exact if hD : (Finset.univ.filter (fun i : ι ↦ 0 < d i)).Nonempty then
    let hUniv : (Finset.univ : Finset ι).Nonempty := ⟨hD.choose, Finset.mem_univ _⟩
    let m := finsetArgmax Finset.univ d hUniv
    let res := nnlsInnerLoop V η (insert m P) w
    have hspec := nnlsInnerLoop_spec V η (insert m P) w
    nnlsOuterLoop V η res.1 (fun i hi ↦ hspec.2.1 ▸ hspec.2.2 i hi)
  else
    (P, w)
termination_by
  (Finset.univ.filter (fun S : Finset ι ↦
    nnlsObjective V η (nnlsSubproblemVec V S η) <
      nnlsObjective V η (nnlsSubproblemVec V P η))).card
decreasing_by
  classical
  have hd_pos : 0 < d (finsetArgmax Finset.univ d ⟨hD.choose, Finset.mem_univ _⟩) :=
    lt_of_lt_of_le (Finset.mem_filter.mp hD.choose_spec).2
      (le_finsetArgmax Finset.univ d _ (Finset.mem_univ _))
  exact card_lower_activeSets_lt V η (outerStep_strict_descent V P η _hpos hd_pos)

/-- Termination equation for `nnlsOuterLoop` when the dual vector is nonpositive everywhere. -/
theorem nnlsOuterLoop_eq_self_of_dual_nonpos {ι : Type*} [Fintype ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) (P : Finset ι)
    (hpos : ∀ i ∈ P, 0 < nnlsSubproblemVec V P η i)
    (hd : ∀ i : ι, nnlsDualVec V η (nnlsSubproblemVec V P η) i ≤ 0) :
    nnlsOuterLoop V η P hpos = (P, nnlsSubproblemVec V P η) := by
  classical
  let d := nnlsDualVec V η (nnlsSubproblemVec V P η)
  have hD : ¬ (Finset.univ.filter (fun i : ι ↦ 0 < d i)).Nonempty := by
    rintro ⟨i, hi⟩
    exact (hd i).not_gt (Finset.mem_filter.mp hi).2
  rw [nnlsOuterLoop]
  simp only [d, hD, ↓reduceDIte]

private lemma nnlsOuterLoop_congr {ι : Type*} [Fintype ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) {P₁ P₂ : Finset ι} (hP : P₁ = P₂)
    (h₁ : ∀ i ∈ P₁, 0 < nnlsSubproblemVec V P₁ η i)
    (h₂ : ∀ i ∈ P₂, 0 < nnlsSubproblemVec V P₂ η i) :
    nnlsOuterLoop V η P₁ h₁ = nnlsOuterLoop V η P₂ h₂ := by
  subst hP
  rfl

/-- One-step unfolding equation for `nnlsOuterLoop` when `m` is the unique positive maximizer of
the dual vector `nnlsDualVec V η (nnlsSubproblemVec V P η)`. -/
theorem nnlsOuterLoop_eq_step_of_unique {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) (P : Finset ι)
    (hpos : ∀ i ∈ P, 0 < nnlsSubproblemVec V P η i) {m : ι}
    (hm_pos : 0 < nnlsDualVec V η (nnlsSubproblemVec V P η) m)
    (huniq : ∀ j : ι, j ≠ m →
      nnlsDualVec V η (nnlsSubproblemVec V P η) j <
        nnlsDualVec V η (nnlsSubproblemVec V P η) m) :
    let res := nnlsInnerLoop V η (insert m P) (nnlsSubproblemVec V P η)
    let hspec := nnlsInnerLoop_spec V η (insert m P) (nnlsSubproblemVec V P η)
    nnlsOuterLoop V η P hpos =
      nnlsOuterLoop V η res.1 (fun i hi ↦ hspec.2.1 ▸ hspec.2.2 i hi) := by
  classical
  let d := nnlsDualVec V η (nnlsSubproblemVec V P η)
  have hD : (Finset.univ.filter (fun i : ι ↦ 0 < d i)).Nonempty :=
    ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm_pos⟩⟩
  dsimp only
  rw [nnlsOuterLoop]
  dsimp only
  split_ifs with hD'
  · have hm_eq : finsetArgmax Finset.univ (nnlsDualVec V η (nnlsSubproblemVec V P η))
        ⟨hD'.choose, Finset.mem_univ _⟩ = m :=
      finsetArgmax_eq_of_unique Finset.univ (nnlsDualVec V η (nnlsSubproblemVec V P η))
        ⟨hD'.choose, Finset.mem_univ _⟩ (Finset.mem_univ m) (fun j _ hj ↦ huniq j hj)
    refine nnlsOuterLoop_congr V η ?_ _ _
    rw [hm_eq]
    congr 2
    exact congrArg (fun d ↦ @insert ι (Finset ι) (@Finset.instInsert ι d) m P)
      (Subsingleton.elim _ _)
  · exact False.elim (hD' hD)

/-- Constructive Lawson-Hanson non-negative least squares algorithm returning `(P, w)` with active
set `P` and optimal nonnegative $P$-sparse weight vector `w`. -/
noncomputable def lawsonHansonNNLS {ι : Type*} [Fintype ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) : Finset ι × (ι → ℝ) :=
  nnlsOuterLoop V η ∅ (fun _ hi ↦ False.elim (Finset.notMem_empty _ hi))

/-- Definitional characterization of `lawsonHansonNNLS` as `nnlsOuterLoop` initialized at `∅`. -/
theorem lawsonHansonNNLS_eq_nnlsOuterLoop {ι : Type*} [Fintype ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) :
    lawsonHansonNNLS V η =
      nnlsOuterLoop V η ∅ (fun _ hi ↦ False.elim (Finset.notMem_empty _ hi)) := by
  rfl

private noncomputable def nnlsOuterLoopIters {ι : Type*} [Fintype ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) (P : Finset ι)
    (_hpos : ∀ i ∈ P, 0 < nnlsSubproblemVec V P η i) : ℕ := by
  classical
  let w := nnlsSubproblemVec V P η
  let d := nnlsDualVec V η w
  exact if hD : (Finset.univ.filter (fun i : ι ↦ 0 < d i)).Nonempty then
    let hUniv : (Finset.univ : Finset ι).Nonempty := ⟨hD.choose, Finset.mem_univ _⟩
    let m := finsetArgmax Finset.univ d hUniv
    let res := nnlsInnerLoop V η (insert m P) w
    have hspec := nnlsInnerLoop_spec V η (insert m P) w
    1 + nnlsOuterLoopIters V η res.1 (fun i hi ↦ hspec.2.1 ▸ hspec.2.2 i hi)
  else
    0
termination_by
  (Finset.univ.filter (fun S : Finset ι ↦
    nnlsObjective V η (nnlsSubproblemVec V S η) <
      nnlsObjective V η (nnlsSubproblemVec V P η))).card
decreasing_by
  classical
  have hd_pos : 0 < d (finsetArgmax Finset.univ d ⟨hD.choose, Finset.mem_univ _⟩) :=
    lt_of_lt_of_le (Finset.mem_filter.mp hD.choose_spec).2
      (le_finsetArgmax Finset.univ d _ (Finset.mem_univ _))
  exact card_lower_activeSets_lt V η (outerStep_strict_descent V P η _hpos hd_pos)

/-- Total number of outer-loop iterations executed by `lawsonHansonNNLS V η`. -/
noncomputable def lawsonHansonOuterIters {ι : Type*} [Fintype ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) : ℕ :=
  nnlsOuterLoopIters V η ∅ (fun _ hi ↦ False.elim (Finset.notMem_empty _ hi))

/-- Worst-case $2^M$ outer-iteration bound for Lawson-Hanson NNLS: since `nnlsObjective` strictly
decreases on distinct subsets of `ι`, at most `2 ^ Fintype.card ι` outer iterations occur. -/
theorem lawsonHansonOuterIters_le_two_pow {ι : Type*} [Fintype ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) :
    lawsonHansonOuterIters V η ≤ 2 ^ Fintype.card ι := by
  classical
  let rem (P : Finset ι) : ℕ :=
    (Finset.univ.filter (fun S : Finset ι ↦
      nnlsObjective V η (nnlsSubproblemVec V S η) <
        nnlsObjective V η (nnlsSubproblemVec V P η))).card
  suffices ∀ k : ℕ, ∀ (P : Finset ι) (hpos : ∀ i ∈ P, 0 < nnlsSubproblemVec V P η i),
      rem P = k → nnlsOuterLoopIters V η P hpos ≤ k by
    have h0 := this (rem ∅) ∅ (fun _ hi ↦ False.elim (Finset.notMem_empty _ hi)) rfl
    have hle : rem ∅ ≤ (Finset.univ : Finset (Finset ι)).card := Finset.card_filter_le _ _
    rw [Finset.card_univ, Fintype.card_finset] at hle
    exact h0.trans hle
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro P hpos hk
    set d := nnlsDualVec V η (nnlsSubproblemVec V P η)
    by_cases hD : (Finset.univ.filter (fun i : ι ↦ 0 < d i)).Nonempty
    · set m := finsetArgmax Finset.univ d ⟨hD.choose, Finset.mem_univ _⟩
      set res := nnlsInnerLoop V η (insert m P) (nnlsSubproblemVec V P η)
      have hspec := nnlsInnerLoop_spec V η (insert m P) (nnlsSubproblemVec V P η)
      have hunfold : nnlsOuterLoopIters V η P hpos =
          1 + nnlsOuterLoopIters V η res.1 (fun i hi ↦ hspec.2.1 ▸ hspec.2.2 i hi) := by
        rw [nnlsOuterLoopIters]
        simp only [d, hD, ↓reduceDIte, m, res]
      rw [hunfold]
      have hd_pos : 0 < d m :=
        lt_of_lt_of_le (Finset.mem_filter.mp hD.choose_spec).2
          (le_finsetArgmax Finset.univ d _ (Finset.mem_univ _))
      have hlt : rem res.1 < k :=
        hk ▸ card_lower_activeSets_lt V η (outerStep_strict_descent V P η hpos hd_pos)
      have hrec := ih (rem res.1) hlt res.1 (fun i hi ↦ hspec.2.1 ▸ hspec.2.2 i hi) rfl
      omega
    · have hunfold : nnlsOuterLoopIters V η P hpos = 0 := by
        rw [nnlsOuterLoopIters]
        simp only [d, hD, ↓reduceDIte]
      rw [hunfold]
      exact Nat.zero_le k

private lemma nnlsOuterLoop_kkt {ι : Type*} [Fintype ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) (P : Finset ι)
    (hpos : ∀ i ∈ P, 0 < nnlsSubproblemVec V P η i)
    (hLI : LinearIndependent ℝ (fun p : P ↦ V p.1)) :
    (nnlsOuterLoop V η P hpos).2 = nnlsSubproblemVec V (nnlsOuterLoop V η P hpos).1 η ∧
      (∀ i ∈ (nnlsOuterLoop V η P hpos).1, 0 < (nnlsOuterLoop V η P hpos).2 i) ∧
      (∀ i, nnlsDualVec V η (nnlsOuterLoop V η P hpos).2 i ≤ 0) ∧
      LinearIndependent ℝ (fun p : (nnlsOuterLoop V η P hpos).1 ↦ V p.1) := by
  classical
  let rem (S : Finset ι) : ℕ :=
    (Finset.univ.filter (fun T : Finset ι ↦
      nnlsObjective V η (nnlsSubproblemVec V T η) <
        nnlsObjective V η (nnlsSubproblemVec V S η))).card
  suffices ∀ k : ℕ, ∀ (P : Finset ι) (hpos : ∀ i ∈ P, 0 < nnlsSubproblemVec V P η i),
      LinearIndependent ℝ (fun p : P ↦ V p.1) → rem P = k →
      (nnlsOuterLoop V η P hpos).2 = nnlsSubproblemVec V (nnlsOuterLoop V η P hpos).1 η ∧
        (∀ i ∈ (nnlsOuterLoop V η P hpos).1, 0 < (nnlsOuterLoop V η P hpos).2 i) ∧
        (∀ i, nnlsDualVec V η (nnlsOuterLoop V η P hpos).2 i ≤ 0) ∧
        LinearIndependent ℝ (fun p : (nnlsOuterLoop V η P hpos).1 ↦ V p.1) from
    this (rem P) P hpos hLI rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro P hpos hLI hk
    set d := nnlsDualVec V η (nnlsSubproblemVec V P η)
    by_cases hD : (Finset.univ.filter (fun i : ι ↦ 0 < d i)).Nonempty
    · set m := finsetArgmax Finset.univ d ⟨hD.choose, Finset.mem_univ _⟩
      set res := nnlsInnerLoop V η (insert m P) (nnlsSubproblemVec V P η)
      have hspec := nnlsInnerLoop_spec V η (insert m P) (nnlsSubproblemVec V P η)
      have hunfold : nnlsOuterLoop V η P hpos =
          nnlsOuterLoop V η res.1 (fun i hi ↦ hspec.2.1 ▸ hspec.2.2 i hi) := by
        rw [nnlsOuterLoop]
        simp only [d, hD, ↓reduceDIte, m, res]
      rw [hunfold]
      have hd_pos : 0 < d m :=
        lt_of_lt_of_le (Finset.mem_filter.mp hD.choose_spec).2
          (le_finsetArgmax Finset.univ d _ (Finset.mem_univ _))
      have hLI_ins : LinearIndependent ℝ (fun p : ↥(insert m P) ↦ V p.1) :=
        linearIndependent_insert_of_nnlsDualVec_pos V P η hLI hd_pos
      have hLI_res : LinearIndependent ℝ (fun p : res.1 ↦ V p.1) := by
        let emb : res.1 → ↥(insert m P) := fun p ↦ ⟨p.1, hspec.1 p.2⟩
        have hemb : Function.Injective emb := fun a b hab ↦ Subtype.ext (Subtype.mk.inj hab)
        exact hLI_ins.comp emb hemb
      have hlt : rem res.1 < k :=
        hk ▸ card_lower_activeSets_lt V η (outerStep_strict_descent V P η hpos hd_pos)
      exact ih (rem res.1) hlt res.1 (fun i hi ↦ hspec.2.1 ▸ hspec.2.2 i hi) hLI_res rfl
    · have hunfold : nnlsOuterLoop V η P hpos = (P, nnlsSubproblemVec V P η) := by
        rw [nnlsOuterLoop]
        simp only [d, hD, ↓reduceDIte]
      rw [hunfold]
      refine ⟨rfl, hpos, fun i ↦ ?_, hLI⟩
      by_contra hpos_d
      push Not at hpos_d
      exact hD ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos_d⟩⟩

/-- The weight vector returned by `lawsonHansonNNLS` equals `nnlsSubproblemVec` on its returned
active set (and hence is $P$-sparse). -/
theorem lawsonHansonNNLS_snd_eq {ι : Type*} [Fintype ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) :
    (lawsonHansonNNLS V η).2 = nnlsSubproblemVec V (lawsonHansonNNLS V η).1 η := by
  have hLI0 : LinearIndependent ℝ (fun p : (∅ : Finset ι) ↦ V p.1) :=
    Fintype.linearIndependent_iff.mpr fun _ _ p ↦ False.elim (Finset.notMem_empty p.1 p.2)
  exact (nnlsOuterLoop_kkt V η ∅ _ hLI0).1

/-- Every index in the active set returned by `lawsonHansonNNLS` carries strictly positive
weight. -/
theorem lawsonHansonNNLS_pos_on_active {ι : Type*} [Fintype ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) {i : ι} (hi : i ∈ (lawsonHansonNNLS V η).1) :
    0 < (lawsonHansonNNLS V η).2 i := by
  have hLI0 : LinearIndependent ℝ (fun p : (∅ : Finset ι) ↦ V p.1) :=
    Fintype.linearIndependent_iff.mpr fun _ _ p ↦ False.elim (Finset.notMem_empty p.1 p.2)
  exact (nnlsOuterLoop_kkt V η ∅ _ hLI0).2.1 i hi

/-- Primal feasibility: `lawsonHansonNNLS` returns a nonnegative weight vector. -/
theorem lawsonHansonNNLS_nonneg {ι : Type*} [Fintype ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) (i : ι) :
    0 ≤ (lawsonHansonNNLS V η).2 i := by
  classical
  by_cases hi : i ∈ (lawsonHansonNNLS V η).1
  · exact (lawsonHansonNNLS_pos_on_active V η hi).le
  · rw [lawsonHansonNNLS_snd_eq, nnlsSubproblemVec_outside V _ η hi]

/-- Dual feasibility: at termination of `lawsonHansonNNLS`, the dual vector is nonpositive. -/
theorem lawsonHansonNNLS_dual_nonpos {ι : Type*} [Fintype ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) (i : ι) :
    nnlsDualVec V η (lawsonHansonNNLS V η).2 i ≤ 0 := by
  have hLI0 : LinearIndependent ℝ (fun p : (∅ : Finset ι) ↦ V p.1) :=
    Fintype.linearIndependent_iff.mpr fun _ _ p ↦ False.elim (Finset.notMem_empty p.1 p.2)
  exact (nnlsOuterLoop_kkt V η ∅ _ hLI0).2.2.1 i

/-- Complementary slackness: every positive-weight index of `lawsonHansonNNLS` has zero dual
gradient. -/
theorem lawsonHansonNNLS_complementary_slackness {ι : Type*} [Fintype ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) {i : ι}
    (hi : 0 < (lawsonHansonNNLS V η).2 i) :
    nnlsDualVec V η (lawsonHansonNNLS V η).2 i = 0 := by
  classical
  have hiP : i ∈ (lawsonHansonNNLS V η).1 := by
    by_contra hnot
    rw [lawsonHansonNNLS_snd_eq, nnlsSubproblemVec_outside V _ η hnot] at hi
    exact lt_irrefl 0 hi
  rw [lawsonHansonNNLS_snd_eq]
  exact nnlsDualVec_nnlsSubproblemVec_eq_zero V (lawsonHansonNNLS V η).1 η hiP

/-- The active rows selected by `lawsonHansonNNLS` are linearly independent, so $|P| \leq N$. -/
theorem lawsonHansonNNLS_linearIndependent {ι : Type*} [Fintype ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) :
    LinearIndependent ℝ (fun p : (lawsonHansonNNLS V η).1 ↦ V p.1) := by
  have hLI0 : LinearIndependent ℝ (fun p : (∅ : Finset ι) ↦ V p.1) :=
    Fintype.linearIndependent_iff.mpr fun _ _ p ↦ False.elim (Finset.notMem_empty p.1 p.2)
  exact (nnlsOuterLoop_kkt V η ∅ _ hLI0).2.2.2

/-- Cardinality bound $|P| \leq N$ on the active set returned by `lawsonHansonNNLS`. -/
theorem lawsonHansonNNLS_card_le {ι : Type*} [Fintype ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) :
    (lawsonHansonNNLS V η).1.card ≤ N := by
  have hLI := lawsonHansonNNLS_linearIndependent V η
  have hle := hLI.fintype_card_le_finrank
  simpa [Fintype.card_coe, Module.finrank_fin_fun] using hle

/-- Global optimality of `lawsonHansonNNLS`: the returned vector `w` minimizes `nnlsObjective V η`
over all nonnegative weight vectors `v ≥ 0`. -/
theorem lawsonHansonNNLS_isGlobalMin {ι : Type*} [Fintype ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) :
    nnlsObjective V η (lawsonHansonNNLS V η).2 ≤ nnlsObjective V η v := by
  classical
  let P := (lawsonHansonNNLS V η).1
  let w := (lawsonHansonNNLS V η).2
  have hcross : ∑ n : Fin N, (Vᵀ *ᵥ (v - w)) n * (η n - (Vᵀ *ᵥ w) n) ≤ 0 := by
    rw [dot_residual_eq_sum_mul_dual]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    by_cases hi : i ∈ P
    · have hd0 : nnlsDualVec V η w i = 0 := by
        dsimp [w]
        rw [lawsonHansonNNLS_snd_eq]
        exact nnlsDualVec_nnlsSubproblemVec_eq_zero V P η hi
      rw [hd0, mul_zero]
    · have hw0 : w i = 0 := by
        dsimp [w]
        rw [lawsonHansonNNLS_snd_eq, nnlsSubproblemVec_outside V P η hi]
      rw [Pi.sub_apply, hw0, sub_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (hv i) (lawsonHansonNNLS_dual_nonpos V η i)
  have hlin : ∀ n : Fin N, (Vᵀ *ᵥ v) n - η n =
      ((Vᵀ *ᵥ w) n - η n) + (Vᵀ *ᵥ (v - w)) n := fun n ↦ by
    have hsub := congrFun (Matrix.mulVec_sub Vᵀ v w) n
    simp only [Pi.sub_apply] at hsub
    linarith
  have hexp : nnlsObjective V η v = nnlsObjective V η w +
      (∑ n : Fin N, ((Vᵀ *ᵥ (v - w)) n) ^ 2) -
      2 * ∑ n : Fin N, (Vᵀ *ᵥ (v - w)) n * (η n - (Vᵀ *ᵥ w) n) := by
    simp only [nnlsObjective_def]
    calc ∑ n : Fin N, ((Vᵀ *ᵥ v) n - η n) ^ 2
        = ∑ n : Fin N, (((Vᵀ *ᵥ w) n - η n) ^ 2 + ((Vᵀ *ᵥ (v - w)) n) ^ 2 -
            2 * ((Vᵀ *ᵥ (v - w)) n * (η n - (Vᵀ *ᵥ w) n))) := by
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [hlin n]
            ring
      _ = (∑ n : Fin N, ((Vᵀ *ᵥ w) n - η n) ^ 2) +
            (∑ n : Fin N, ((Vᵀ *ᵥ (v - w)) n) ^ 2) -
            2 * ∑ n : Fin N, (Vᵀ *ᵥ (v - w)) n * (η n - (Vᵀ *ᵥ w) n) := by
            rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  have hsq : 0 ≤ ∑ n : Fin N, ((Vᵀ *ᵥ (v - w)) n) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

end LawsonHansonAlgorithm

end Papers.arxiv_2510_14916
