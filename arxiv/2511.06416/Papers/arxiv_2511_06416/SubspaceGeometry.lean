module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dian Jin, Jeremy Coulson, "Online Subspace
   Learning on Flag Manifolds for System Identification", arXiv:2511.06416,
   https://arxiv.org/abs/2511.06416. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.FlagChart
public import PaperLib.Geometry.Riemannian.GrassmannianExt
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.LinearAlgebra.TensorProduct.ModeProduct
public import PaperLib.Topology.Grassmannian.ChordalMetric
public import Mathlib.Algebra.Order.Star.Real
public import TauCeti.Analysis.InnerProductSpace.Projection.PrincipalAngle
public import TauCeti.Geometry.Manifold.Instances.Stiefel

import TauCeti.Analysis.InnerProductSpace.Orthonormal.Overlap

/-!
# Section 2: Matrix Preliminaries, Subspace Geometry, and Flag Manifolds

Formalizes Section 2 (`v2/paper_v2.tex`, lines 28–58) of Jin and Coulson, *Online Subspace
Learning on Flag Manifolds for System Identification* (`arXiv:2511.06416`), under standard Lean
axioms inside `namespace Papers.«arxiv-2511.06416»`.

## Main declarations

* **Section 2 preliminaries (lines 29–35)**: `rectIdentity`, `trajWindow`,
  `isOrthonormalCols_rectIdentity`, `isOrthonormalCols_iff_mem_stiefel`, `stiefelProjector`,
  `stiefelProjector_eq_grassmannProjector`, and `pinv_mul_orthogonal` (right-orthogonal
  equivariance of `Matrix.pinv`).
* **Section 2.1 subspace & flag geometry (lines 38–52)**: `IsValidFlagSignature`,
  `extendedFlagDims`, `IsValidFlagSignature.strictMono_subspace`, `IsStiefelFlagRep`,
  `exists_stiefelFlagRep`, `stiefelSlice`, `stiefelFlagBlock`, `subspacePrincipalAngle`,
  `subspaceChordalDist`, `grassmannChordalDist`, `grassmannChordalDist_eq_chordalDist`, and
  `subspaceChordalDist_eq_zero_iff` (Ye and Lim 2016, Theorem 12).
* **Example 1 (lines 54–57, line 48 remark)**: `exampleStiefelU`, `exampleStiefelV`,
  `exampleStiefelU_isOrthonormalCols`, `exampleStiefelV_isOrthonormalCols`, `exampleFlagU`,
  `exampleFlagV`, `exampleFlagV_subspace_two_eq`, `exampleFlagV_subspace_one_ne`,
  `exampleFlagV_ne_exampleFlagU`, and `exampleFlagU_subspace_one_ne_span_slice`.
-/

public section

namespace Papers.arxiv_2511_06416

noncomputable section

open Module Set
open scoped InnerProductSpace Matrix RealInnerProductSpace

/-! ### 1. Matrix & Trajectory Preliminaries (Section 2, lines 29–35) -/

section Preliminaries

/-- Rectangular identity matrix $I_{p \times m}$ with ones on the main diagonal. -/
def rectIdentity (p m : ℕ) : Matrix (Fin p) (Fin m) ℝ :=
  Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0

theorem rectIdentity_def (p m : ℕ) :
    rectIdentity p m = Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0 := by rfl

@[simp]
theorem rectIdentity_apply (p m : ℕ) (i : Fin p) (j : Fin m) :
    rectIdentity p m i j = if i.1 = j.1 then 1 else 0 := by rfl

@[simp]
theorem rectIdentity_self (p : ℕ) : rectIdentity p p = 1 := by
  ext i j; simp [Matrix.one_apply, Fin.ext_iff]

@[simp]
theorem rectIdentity_transpose (p m : ℕ) : (rectIdentity p m)ᵀ = rectIdentity m p := by
  ext i j; simp [eq_comm]

/-- When `m ≤ p`, $I_{p \times m}^\top I_{p \times m} = I_m$. -/
theorem rectIdentity_transpose_mul_self {p m : ℕ} (h : m ≤ p) :
    (rectIdentity p m)ᵀ * rectIdentity p m = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, rectIdentity_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single ⟨i.1, lt_of_lt_of_le i.isLt h⟩]
  · simp [Fin.ext_iff]
  · intro k _ hk; have hki : k.1 ≠ i.1 := fun hval ↦ hk (Fin.ext hval); simp [hki]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Stacked trajectory window $v_{[i, j]} = (v(i), \dots, v(j)) \in \mathbb{R}^{q(j - i + 1)}$.
-/
def trajWindow {q : ℕ} (v : ℕ → Fin q → ℝ) (i j : ℕ) : Fin ((j - i + 1) * q) → ℝ :=
  fun idx ↦ let kr := finProdFinEquiv.symm idx; v (i + kr.1.1) kr.2

theorem trajWindow_def {q : ℕ} (v : ℕ → Fin q → ℝ) (i j : ℕ) :
    trajWindow v i j =
      fun idx ↦ v (i + (finProdFinEquiv.symm idx).1.1) (finProdFinEquiv.symm idx).2 := by rfl

@[simp]
theorem trajWindow_block {q : ℕ} (v : ℕ → Fin q → ℝ) {i j : ℕ}
    (k : Fin (j - i + 1)) (r : Fin q) :
    trajWindow v i j (finProdFinEquiv (k, r)) = v (i + k.1) r := by simp [trajWindow_def]

theorem trajWindow_last {q : ℕ} (v : ℕ → Fin q → ℝ) {i j : ℕ} (hij : i ≤ j) (r : Fin q) :
    trajWindow v i j (finProdFinEquiv (⟨j - i, Nat.lt_succ_self _⟩, r)) = v j r := by
  simp [Nat.add_sub_of_le hij]

theorem isOrthonormalCols_rectIdentity {p m : ℕ} (h : m ≤ p) :
    (rectIdentity p m).IsOrthonormalCols :=
  Matrix.isOrthonormalCols_iff.mpr (rectIdentity_transpose_mul_self h)

/-- Equivalence between `U.IsOrthonormalCols` and membership of `U`'s columns in
`TauCeti.stiefel (EuclideanSpace ℝ (Fin p)) q`. -/
theorem isOrthonormalCols_iff_mem_stiefel {p q : ℕ} {U : Matrix (Fin p) (Fin q) ℝ} :
    U.IsOrthonormalCols ↔
      (fun j : Fin q ↦ (WithLp.toLp 2 (fun i ↦ U i j) : EuclideanSpace ℝ (Fin p))) ∈
        TauCeti.stiefel (EuclideanSpace ℝ (Fin p)) q := by
  rw [Matrix.isOrthonormalCols_iff, TauCeti.mem_stiefel_iff, orthonormal_iff_ite,
    ← Matrix.ext_iff]
  refine forall₂_congr fun j₁ j₂ ↦ ?_
  rw [PiLp.inner_apply, Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.transpose_apply, RCLike.inner_apply, conj_trivial, mul_comm, eq_comm]

/-- Orthogonal projector matrix $\Pi_U = U U^\top$. -/
def stiefelProjector {p q : ℕ} (U : Matrix (Fin p) (Fin q) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  U * Uᵀ

theorem stiefelProjector_def {p q : ℕ} (U : Matrix (Fin p) (Fin q) ℝ) :
    stiefelProjector U = U * Uᵀ := by rfl

theorem stiefelProjector_isSymm {p q : ℕ} (U : Matrix (Fin p) (Fin q) ℝ) :
    (stiefelProjector U).IsSymm := by
  simp [stiefelProjector_def, Matrix.IsSymm, Matrix.transpose_mul]

@[simp]
theorem stiefelProjector_transpose {p q : ℕ} (U : Matrix (Fin p) (Fin q) ℝ) :
    (stiefelProjector U)ᵀ = stiefelProjector U := stiefelProjector_isSymm U

theorem stiefelProjector_mul_self {p q : ℕ} {U : Matrix (Fin p) (Fin q) ℝ}
    (hU : U.IsOrthonormalCols) :
    stiefelProjector U * stiefelProjector U = stiefelProjector U := by
  rw [stiefelProjector_def]
  calc (U * Uᵀ) * (U * Uᵀ) = U * (Uᵀ * U) * Uᵀ := by simp [Matrix.mul_assoc]
    _ = U * Uᵀ := by rw [Matrix.isOrthonormalCols_iff.mp hU, Matrix.mul_one]

/-- When `U.IsOrthonormalCols` and `U` spans `W.submodule`,
`stiefelProjector U = W.projectorMatrix`. -/
theorem stiefelProjector_eq_grassmannProjector {p q : ℕ} {U : Matrix (Fin p) (Fin q) ℝ}
    (hU : U.IsOrthonormalCols) {W : Manifold.RealGrassmannian p q}
    (hW : Submodule.span ℝ (Set.range fun j : Fin q ↦
        (WithLp.toLp 2 (fun i ↦ U i j) : EuclideanSpace ℝ (Fin p))) = W.submodule) :
    stiefelProjector U = W.projectorMatrix := by
  rw [stiefelProjector_def]
  exact (W.projectorMatrix_eq_mul_transpose_of_orthonormal
    (Matrix.isOrthonormalCols_iff.mp hU) hW).symm

/-- For `U.IsOrthonormalCols`, `Matrix.toEuclideanCLM (stiefelProjector U)` is the orthogonal
projection onto the column span of `U`. -/
theorem toEuclideanCLM_stiefelProjector {p q : ℕ} {U : Matrix (Fin p) (Fin q) ℝ}
    (hU : U.IsOrthonormalCols) :
    Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ) (stiefelProjector U) =
      (Submodule.span ℝ (Set.range fun j : Fin q ↦
        (WithLp.toLp 2 (fun i ↦ U i j) : EuclideanSpace ℝ (Fin p)))).starProjection := by
  have hUc : Uᴴ * U = 1 := by simpa using Matrix.isOrthonormalCols_iff.mp hU
  have h1 := TauCeti.finiteGrassmannian.starProjectionMap_ofOrthonormalCols U hUc
  rw [TauCeti.finiteGrassmannian.starProjectionMap_def,
    TauCeti.finiteGrassmannian.toEuclidean_ofOrthonormalCols] at h1
  have hcol : (fun j : Fin q ↦ (WithLp.toLp 2 (U.col j) : EuclideanSpace ℝ (Fin p))) =
      fun j ↦ WithLp.toLp 2 (fun i ↦ U i j) := rfl
  rw [hcol] at h1
  simpa [stiefelProjector_def] using h1.symm

/-- Any two orthonormal-column matrices `U, V : Matrix (Fin p) (Fin r) ℝ` spanning the same
subspace differ by right multiplication by an orthogonal matrix `Q : Matrix (Fin r) (Fin r) ℝ`.
-/
theorem exists_orthogonal_of_orthonormal_span_eq {p r : ℕ} {U V : Matrix (Fin p) (Fin r) ℝ}
    (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols)
    (hspan : Submodule.span ℝ (Set.range fun j : Fin r ↦
        (WithLp.toLp 2 (fun i ↦ U i j) : EuclideanSpace ℝ (Fin p))) =
      Submodule.span ℝ (Set.range fun j : Fin r ↦
        (WithLp.toLp 2 (fun i ↦ V i j) : EuclideanSpace ℝ (Fin p)))) :
    ∃ Q : Matrix (Fin r) (Fin r) ℝ, Q.IsOrthonormalCols ∧ V = U * Q := by
  have hproj : U * Uᵀ = V * Vᵀ := by
    apply (Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ)).injective
    have h1 := toEuclideanCLM_stiefelProjector hU
    rw [hspan, ← toEuclideanCLM_stiefelProjector hV] at h1
    simpa [stiefelProjector_def] using h1
  refine ⟨Uᵀ * V, ?_, ?_⟩
  · rw [Matrix.isOrthonormalCols_iff, Matrix.transpose_mul, Matrix.transpose_transpose]
    calc (Vᵀ * U) * (Uᵀ * V) = Vᵀ * (U * Uᵀ) * V := by simp only [Matrix.mul_assoc]
      _ = Vᵀ * (V * Vᵀ) * V := by rw [hproj]
      _ = (Vᵀ * V) * (Vᵀ * V) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.isOrthonormalCols_iff.mp hV, Matrix.mul_one]
  · calc V = V * (Vᵀ * V) := by rw [Matrix.isOrthonormalCols_iff.mp hV, Matrix.mul_one]
      _ = (V * Vᵀ) * V := (Matrix.mul_assoc _ _ _).symm
      _ = (U * Uᵀ) * V := by rw [hproj]
      _ = U * (Uᵀ * V) := Matrix.mul_assoc _ _ _

/-- Right-orthogonal equivariance of `Matrix.pinv`: for `Q.IsOrthonormalCols` (`Qᵀ * Q = 1`),
$(A Q)^\dagger = Q^\top A^\dagger$. -/
theorem pinv_mul_orthogonal {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    {Q : Matrix (Fin q) (Fin q) ℝ} (hQ : Q.IsOrthonormalCols) :
    (A * Q).pinv = Qᵀ * A.pinv := by
  have hQ' : Q * Qᵀ = 1 := mul_eq_one_comm.mp (Matrix.isOrthonormalCols_iff.mp hQ)
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · calc (A * Q) * (Qᵀ * A.pinv) * (A * Q)
        = A * (Q * Qᵀ) * A.pinv * A * Q := by simp only [Matrix.mul_assoc]
      _ = (A * A.pinv * A) * Q := by simp [hQ', Matrix.mul_assoc]
      _ = A * Q := by rw [Matrix.mul_pinv_mul_self]
  · calc (Qᵀ * A.pinv) * (A * Q) * (Qᵀ * A.pinv)
        = Qᵀ * A.pinv * A * (Q * Qᵀ) * A.pinv := by simp only [Matrix.mul_assoc]
      _ = Qᵀ * (A.pinv * A * A.pinv) := by simp [hQ', Matrix.mul_assoc]
      _ = Qᵀ * A.pinv := by rw [Matrix.pinv_mul_self_mul_pinv]
  · have heq : (A * Q) * (Qᵀ * A.pinv) = A * A.pinv := by
      calc (A * Q) * (Qᵀ * A.pinv) = A * (Q * Qᵀ) * A.pinv := by simp only [Matrix.mul_assoc]
        _ = A * A.pinv := by simp [hQ']
    rw [heq]; exact Matrix.isHermitian_mul_pinv A
  · have hsym : (A.pinv * A)ᵀ = A.pinv * A := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (Matrix.isHermitian_pinv_mul A).eq
    change ((Qᵀ * A.pinv) * (A * Q))ᴴ = (Qᵀ * A.pinv) * (A * Q)
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    calc ((Qᵀ * A.pinv) * (A * Q))ᵀ
        = Qᵀ * (A.pinv * A)ᵀ * (Qᵀ)ᵀ := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (Qᵀ * A.pinv) * (A * Q) := by
          simp only [hsym, Matrix.transpose_transpose, Matrix.mul_assoc]

end Preliminaries

/-! ### 2. Subspace & Flag Geometry (Section 2.1, lines 38–52) -/

section FlagGeometry

/-- Valid strict partial-flag signature: `2 ≤ p` and `0 < q₀ < ⋯ < q_{d-1} < p`. -/
def IsValidFlagSignature (p : ℕ) {d : ℕ} (q : Fin d → ℕ) : Prop :=
  2 ≤ p ∧ StrictMono q ∧ ∀ j : Fin d, 0 < q j ∧ q j < p

@[simp]
theorem isValidFlagSignature_iff (p : ℕ) {d : ℕ} (q : Fin d → ℕ) :
    IsValidFlagSignature p q ↔ 2 ≤ p ∧ StrictMono q ∧ ∀ j : Fin d, 0 < q j ∧ q j < p := by rfl

theorem IsValidFlagSignature.monotone {p d : ℕ} {q : Fin d → ℕ}
    (hq : IsValidFlagSignature p q) : Monotone q := hq.2.1.monotone

theorem IsValidFlagSignature.le_ambient {p d : ℕ} {q : Fin d → ℕ}
    (hq : IsValidFlagSignature p q) (j : Fin d) : q j ≤ p := (hq.2.2 j).2.le

theorem IsValidFlagSignature.nonempty_realFlagManifold {p d : ℕ} {q : Fin d → ℕ}
    (hq : IsValidFlagSignature p q) : Nonempty (Manifold.RealFlagManifold p q) :=
  Manifold.RealFlagManifold.nonempty_iff.mpr ⟨hq.monotone, hq.le_ambient⟩

/-- Boundary-extended flag dimensions `q₀ = 0`, `q_{j+1} = q j`, `q_{d+1} = p`. -/
def extendedFlagDims (p : ℕ) {d : ℕ} (q : Fin d → ℕ) (k : Fin (d + 2)) : ℕ :=
  if _h0 : k.1 = 0 then 0 else if _hlast : k.1 = d + 1 then p else q ⟨k.1 - 1, by omega⟩

theorem extendedFlagDims_def (p : ℕ) {d : ℕ} (q : Fin d → ℕ) (k : Fin (d + 2)) :
    extendedFlagDims p q k =
      if _h0 : k.1 = 0 then 0 else
        if _hlast : k.1 = d + 1 then p else q ⟨k.1 - 1, by omega⟩ := by rfl

@[simp]
theorem extendedFlagDims_zero (p : ℕ) {d : ℕ} (q : Fin d → ℕ) :
    extendedFlagDims p q 0 = 0 := by simp [extendedFlagDims_def]

@[simp]
theorem extendedFlagDims_succ_castSucc (p : ℕ) {d : ℕ} (q : Fin d → ℕ) (j : Fin d) :
    extendedFlagDims p q j.castSucc.succ = q j := by
  rw [extendedFlagDims_def]
  split_ifs with h0 hlast
  · exact absurd h0 (by simp)
  · simp at hlast; omega
  · rfl

@[simp]
theorem extendedFlagDims_last (p : ℕ) {d : ℕ} (q : Fin d → ℕ) :
    extendedFlagDims p q (Fin.last (d + 1)) = p := by simp [extendedFlagDims_def]

private lemma extendedFlagDims_lt_of_eq_zero {p d : ℕ} {q : Fin d → ℕ}
    (hq : IsValidFlagSignature p q) {b : Fin (d + 2)} (hb0 : b.1 ≠ 0) :
    0 < extendedFlagDims p q b := by
  rw [extendedFlagDims_def]
  split_ifs with h0
  · exact absurd h0 hb0
  · have := hq.1; omega
  · exact (hq.2.2 ⟨b.1 - 1, by have := b.isLt; omega⟩).1

private lemma extendedFlagDims_lt_last {p d : ℕ} {q : Fin d → ℕ}
    (hq : IsValidFlagSignature p q) {a : Fin (d + 2)} (ha0 : a.1 ≠ 0) (hal : a.1 ≠ d + 1) :
    extendedFlagDims p q a < p := by
  rw [extendedFlagDims_def]
  split_ifs with h0
  · exact absurd h0 ha0
  · exact (hq.2.2 ⟨a.1 - 1, by have := a.isLt; omega⟩).2

/-- Under `IsValidFlagSignature p q`, `extendedFlagDims p q` is strictly monotone. -/
theorem IsValidFlagSignature.strictMono_extendedFlagDims {p d : ℕ} {q : Fin d → ℕ}
    (hq : IsValidFlagSignature p q) : StrictMono (extendedFlagDims p q) := by
  intro a b hab
  have ha_lt : a.1 < b.1 := hab
  have hb_le : b.1 ≤ d + 1 := Nat.le_of_lt_succ b.isLt
  rcases eq_or_ne a.1 0 with ha0 | ha0
  · have hfa : extendedFlagDims p q a = 0 := by rw [extendedFlagDims_def]; split_ifs; omega
    rw [hfa]; exact extendedFlagDims_lt_of_eq_zero hq (by omega)
  · have hal : a.1 ≠ d + 1 := by omega
    rcases eq_or_ne b.1 (d + 1) with hbl | hbl
    · have hfb : extendedFlagDims p q b = p := by
        rw [extendedFlagDims_def]
        split_ifs with h0
        · exact absurd h0 (by omega)
        · rfl
      rw [hfb]; exact extendedFlagDims_lt_last hq ha0 hal
    · rw [extendedFlagDims_def, extendedFlagDims_def]
      split_ifs <;> try omega
      exact hq.2.1 (by change a.1 - 1 < b.1 - 1; omega)

theorem IsValidFlagSignature.bot_lt_subspace {p d : ℕ} {q : Fin d → ℕ}
    (hq : IsValidFlagSignature p q) (F : Manifold.RealFlagManifold p q) (j : Fin d) :
    ⊥ < F.subspace j := by
  refine lt_of_le_of_ne bot_le fun hbot ↦ ?_
  have hdim : 0 = q j := by
    simpa [F.finrank_subspace j] using congrArg (fun S : Submodule ℝ _ ↦ Module.finrank ℝ S) hbot
  exact absurd hdim.symm (Nat.pos_iff_ne_zero.mp (hq.2.2 j).1)

/-- Strict subspace nesting `U_i < U_j` (`i < j`) under a valid flag signature. -/
theorem IsValidFlagSignature.strictMono_subspace {p d : ℕ} {q : Fin d → ℕ}
    (hq : IsValidFlagSignature p q) (F : Manifold.RealFlagManifold p q) :
    StrictMono F.subspace := fun i j hij ↦ by
  refine lt_of_le_of_ne (F.subspace_mono hij.le) fun heq ↦ ?_
  exact (hq.2.1 hij).ne (by rw [← F.finrank_subspace i, ← F.finrank_subspace j, heq])

theorem IsValidFlagSignature.subspace_lt_top {p d : ℕ} {q : Fin d → ℕ}
    (hq : IsValidFlagSignature p q) (F : Manifold.RealFlagManifold p q) (j : Fin d) :
    F.subspace j < ⊤ := by
  refine lt_of_le_of_ne le_top fun htop ↦ ?_
  have hdim : q j = p := by
    simpa [F.finrank_subspace j, finrank_euclideanSpace_fin] using
      congrArg (fun S : Submodule ℝ _ ↦ Module.finrank ℝ S) htop
  exact (hq.2.2 j).2.ne hdim

/-- `U : Matrix (Fin p) (Fin r) ℝ` with orthonormal columns is a Stiefel representative of
`F : RealFlagManifold p q`. -/
def IsStiefelFlagRep {p d r : ℕ} {q : Fin d → ℕ}
    (U : Matrix (Fin p) (Fin r) ℝ) (F : Manifold.RealFlagManifold p q) : Prop :=
  U.IsOrthonormalCols ∧ (∀ j : Fin d, q j ≤ r) ∧
    ∀ (j : Fin d) (hj : q j ≤ r), F.subspace j = Submodule.span ℝ
      (Set.range fun l : Fin (q j) ↦
        (WithLp.toLp 2 (fun i ↦ U i (Fin.castLE hj l)) : EuclideanSpace ℝ (Fin p)))

@[simp]
theorem isStiefelFlagRep_iff {p d r : ℕ} {q : Fin d → ℕ}
    {U : Matrix (Fin p) (Fin r) ℝ} {F : Manifold.RealFlagManifold p q} :
    IsStiefelFlagRep U F ↔ U.IsOrthonormalCols ∧ (∀ j : Fin d, q j ≤ r) ∧
      ∀ (j : Fin d) (hj : q j ≤ r), F.subspace j = Submodule.span ℝ
        (Set.range fun l : Fin (q j) ↦
          (WithLp.toLp 2 (fun i ↦ U i (Fin.castLE hj l)) : EuclideanSpace ℝ (Fin p))) := by rfl

theorem isStiefelFlagRep_ofOrthonormalMatrix {p d r : ℕ} {q : Fin d → ℕ}
    (U : Matrix (Fin p) (Fin r) ℝ) (hU : U.IsOrthonormalCols)
    (hq_mono : Monotone q) (hq_le : ∀ j : Fin d, q j ≤ r) :
    IsStiefelFlagRep U
      (Manifold.RealFlagManifold.ofOrthonormalMatrix U (Matrix.isOrthonormalCols_iff.mp hU)
        hq_mono hq_le) := by
  refine ⟨hU, hq_le, fun j hj ↦ ?_⟩
  rw [Manifold.RealFlagManifold.ofOrthonormalMatrix_subspace_eq_span]

theorem IsStiefelFlagRep.projectorMatrix {p d r : ℕ} {q : Fin d → ℕ}
    {U : Matrix (Fin p) (Fin r) ℝ} {F : Manifold.RealFlagManifold p q}
    (hrep : IsStiefelFlagRep U F) (j : Fin d) (hj : q j ≤ r) :
    F.projectorMatrix j = stiefelProjector (U.submatrix id (Fin.castLE hj)) := by
  let Uj : Matrix (Fin p) (Fin (q j)) ℝ := U.submatrix id (Fin.castLE hj)
  have hUj : Uj.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext a b
    have h := congrFun (congrFun (Matrix.isOrthonormalCols_iff.mp hrep.1)
      (Fin.castLE hj a)) (Fin.castLE hj b)
    simpa [Uj, Matrix.mul_apply, Matrix.one_apply, Fin.castLE_inj] using h
  apply EquivLike.injective (Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ))
  rw [Manifold.RealFlagManifold.toEuclideanCLM_projectorMatrix,
    Manifold.RealFlagManifold.starProjection_def, hrep.2.2 j hj,
    toEuclideanCLM_stiefelProjector hUj]
  rfl

/-- Every flag `F : Manifold.RealFlagManifold p q` with `d ≥ 1` admits a Stiefel
representative `U ∈ St(p, q_{d-1})`. -/
theorem exists_stiefelFlagRep {p d : ℕ} {q : Fin d → ℕ} (hd : 0 < d)
    (F : Manifold.RealFlagManifold p q) :
    ∃ U : Matrix (Fin p) (Fin (q ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩)) ℝ,
      IsStiefelFlagRep U F := by
  obtain ⟨U₀, hU₀, hF₀, _⟩ := F.exists_orthonormalMatrix
  let ilast : Fin d := ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩
  have hle : q ilast ≤ p := F.le_ambient ilast
  let U : Matrix (Fin p) (Fin (q ilast)) ℝ := U₀.submatrix id (Fin.castLE hle)
  have hU : U.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext a b
    have h := congrFun (congrFun hU₀ (Fin.castLE hle a)) (Fin.castLE hle b)
    simpa [U, Matrix.mul_apply, Matrix.one_apply, Fin.castLE_inj] using h
  refine ⟨U, hU, fun j ↦ F.monotone_profile (Nat.le_sub_one_of_lt j.isLt), fun j hj ↦ ?_⟩
  rw [← hF₀, Manifold.RealFlagManifold.ofOrthonormalMatrix_subspace_eq_span]; rfl

/-- Contiguous column slice `[a, b)` of a `p × r` matrix `U`. -/
def stiefelSlice {p r : ℕ} (U : Matrix (Fin p) (Fin r) ℝ)
    (a b : ℕ) (hab : a ≤ b) (hbr : b ≤ r) : Matrix (Fin p) (Fin (b - a)) ℝ :=
  U.submatrix id fun s ↦ ⟨a + s.1, by omega⟩

theorem stiefelSlice_def {p r : ℕ} (U : Matrix (Fin p) (Fin r) ℝ)
    (a b : ℕ) (hab : a ≤ b) (hbr : b ≤ r) :
    stiefelSlice U a b hab hbr = U.submatrix id fun s ↦ ⟨a + s.1, by omega⟩ := by rfl

@[simp]
theorem stiefelSlice_apply {p r : ℕ} (U : Matrix (Fin p) (Fin r) ℝ)
    (a b : ℕ) (hab : a ≤ b) (hbr : b ≤ r) (i : Fin p) (s : Fin (b - a)) :
    stiefelSlice U a b hab hbr i s = U i ⟨a + s.1, by omega⟩ := by rfl

theorem isOrthonormalCols_stiefelSlice {p r : ℕ} {U : Matrix (Fin p) (Fin r) ℝ}
    (hU : U.IsOrthonormalCols) (a b : ℕ) (hab : a ≤ b) (hbr : b ≤ r) :
    (stiefelSlice U a b hab hbr).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff] at hU ⊢; ext s₁ s₂
  have h := congrFun (congrFun hU ⟨a + s₁.1, by omega⟩) ⟨a + s₂.1, by omega⟩
  simpa [Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using h

/-- Previous flag dimension $q_{k-1}$ (`0` when `k = 0`). -/
def prevFlagDim {d : ℕ} (q : Fin d → ℕ) (k : Fin d) : ℕ :=
  if _h : k.1 = 0 then 0 else q ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩

theorem prevFlagDim_def {d : ℕ} (q : Fin d → ℕ) (k : Fin d) :
    prevFlagDim q k =
      if _h : k.1 = 0 then 0 else q ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩ :=
  by rfl

theorem prevFlagDim_le {d : ℕ} {q : Fin d → ℕ} (hq : Monotone q) (k : Fin d) :
    prevFlagDim q k ≤ q k := by
  rw [prevFlagDim_def]; split_ifs; · exact Nat.zero_le _
  · exact hq (Nat.sub_le k.1 1)

/-- Incremental Stiefel slice $U_k \in \mathrm{St}(p, q_k - q_{k-1})$. -/
def stiefelFlagBlock {p d r : ℕ} {q : Fin d → ℕ} (U : Matrix (Fin p) (Fin r) ℝ)
    (hq_mono : Monotone q) (hq_le : ∀ j : Fin d, q j ≤ r) (k : Fin d) :
    Matrix (Fin p) (Fin (q k - prevFlagDim q k)) ℝ :=
  stiefelSlice U (prevFlagDim q k) (q k) (prevFlagDim_le hq_mono k) (hq_le k)

theorem stiefelFlagBlock_def {p d r : ℕ} {q : Fin d → ℕ} (U : Matrix (Fin p) (Fin r) ℝ)
    (hq_mono : Monotone q) (hq_le : ∀ j : Fin d, q j ≤ r) (k : Fin d) :
    stiefelFlagBlock U hq_mono hq_le k =
      stiefelSlice U (prevFlagDim q k) (q k) (prevFlagDim_le hq_mono k) (hq_le k) := by rfl

/-- Each incremental block $U_k$ lies in $\mathrm{St}(p, q_k - q_{k-1})$. -/
theorem isOrthonormalCols_stiefelFlagBlock {p d r : ℕ} {q : Fin d → ℕ}
    {U : Matrix (Fin p) (Fin r) ℝ} (hU : U.IsOrthonormalCols)
    (hq_mono : Monotone q) (hq_le : ∀ j : Fin d, q j ≤ r) (k : Fin d) :
    (stiefelFlagBlock U hq_mono hq_le k).IsOrthonormalCols :=
  isOrthonormalCols_stiefelSlice hU _ _ _ _

end FlagGeometry

/-! ### 3. Principal Angles & Unequal-Dimension Chordal Distance (Section 2.1, line 51) -/

section ChordalDistance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `i`-th principal angle $\theta_i(A, B) = \arccos(\sigma_i(P_B P_A)) \in [0, \pi/2]$,
nondecreasing in `i` and symmetric for arbitrary dimensions. -/
def subspacePrincipalAngle (A B : Submodule ℝ E) (i : ℕ) : ℝ :=
  Real.arccos (A.principalCosines B i)

theorem subspacePrincipalAngle_def (A B : Submodule ℝ E) (i : ℕ) :
    subspacePrincipalAngle A B i = Real.arccos (A.principalCosines B i) := by rfl

theorem subspacePrincipalAngle_comm (A B : Submodule ℝ E) (i : ℕ) :
    subspacePrincipalAngle A B i = subspacePrincipalAngle B A i := by
  rw [subspacePrincipalAngle_def, subspacePrincipalAngle_def, A.principalCosines_comm B]

theorem subspacePrincipalAngle_nonneg (A B : Submodule ℝ E) (i : ℕ) :
    0 ≤ subspacePrincipalAngle A B i := Real.arccos_nonneg _

theorem subspacePrincipalAngle_le_pi_div_two (A B : Submodule ℝ E) (i : ℕ) :
    subspacePrincipalAngle A B i ≤ Real.pi / 2 := by
  rw [subspacePrincipalAngle_def, ← Real.arccos_zero]
  exact Real.arccos_le_arccos (A.principalCosines_nonneg B i)

theorem subspacePrincipalAngle_mono (A B : Submodule ℝ E) :
    Monotone (subspacePrincipalAngle A B) := fun _ _ hij ↦
  Real.arccos_le_arccos ((A.principalCosines_antitone B) hij)

@[simp]
theorem cos_subspacePrincipalAngle (A B : Submodule ℝ E) (i : ℕ) :
    Real.cos (subspacePrincipalAngle A B i) = A.principalCosines B i :=
  Real.cos_arccos (by linarith [A.principalCosines_nonneg B i]) (A.principalCosines_le_one B i)

theorem sin_sq_subspacePrincipalAngle (A B : Submodule ℝ E) (i : ℕ) :
    Real.sin (subspacePrincipalAngle A B i) ^ 2 = 1 - A.principalCosines B i ^ 2 := by
  have hnonneg : 0 ≤ 1 - A.principalCosines B i ^ 2 :=
    sub_nonneg.mpr (pow_le_one₀ (A.principalCosines_nonneg B i) (A.principalCosines_le_one B i))
  rw [subspacePrincipalAngle_def, Real.sin_arccos, Real.sq_sqrt hnonneg]

/-- Chordal distance $d(\bm{A}, \bm{B}) = (\sum_{i=1}^{\min(m, n)} \sin^2 \theta_i)^{1/2}$
for subspaces of possibly unequal dimensions. -/
def subspaceChordalDist (A B : Submodule ℝ E) : ℝ :=
  Real.sqrt (∑ i ∈ Finset.range (min (Module.finrank ℝ A) (Module.finrank ℝ B)),
    Real.sin (subspacePrincipalAngle A B i) ^ 2)

theorem subspaceChordalDist_def (A B : Submodule ℝ E) :
    subspaceChordalDist A B = Real.sqrt (∑ i ∈ Finset.range
      (min (Module.finrank ℝ A) (Module.finrank ℝ B)),
      Real.sin (subspacePrincipalAngle A B i) ^ 2) := by rfl

theorem subspaceChordalDist_nonneg (A B : Submodule ℝ E) :
    0 ≤ subspaceChordalDist A B := Real.sqrt_nonneg _

theorem subspaceChordalDist_comm (A B : Submodule ℝ E) :
    subspaceChordalDist A B = subspaceChordalDist B A := by
  rw [subspaceChordalDist_def, subspaceChordalDist_def, min_comm]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [subspacePrincipalAngle_comm]

theorem sq_subspaceChordalDist (A B : Submodule ℝ E) :
    subspaceChordalDist A B ^ 2 = ∑ i ∈ Finset.range
      (min (Module.finrank ℝ A) (Module.finrank ℝ B)),
      Real.sin (subspacePrincipalAngle A B i) ^ 2 := by
  rw [subspaceChordalDist_def, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

/-- Orthonormal-frame overlap formula:
$d(\bm{A}, \bm{B})^2 = \min(m, n) - \sum_{i, j} \langle u_i, v_j \rangle^2$. -/
theorem sq_subspaceChordalDist_eq_min_sub_sum_inner_sq {A B : Submodule ℝ E} {m n : ℕ}
    {u : Fin m → E} {v : Fin n → E} (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v)
    (hA : Submodule.span ℝ (Set.range u) = A) (hB : Submodule.span ℝ (Set.range v) = B) :
    subspaceChordalDist A B ^ 2 =
      ((min m n : ℕ) : ℝ) - ∑ i : Fin m, ∑ j : Fin n, ⟪u i, v j⟫_ℝ ^ 2 := by
  have hm : Module.finrank ℝ A = m := by
    rw [← hA, finrank_span_eq_card hu.linearIndependent, Fintype.card_fin]
  have hn : Module.finrank ℝ B = n := by
    rw [← hB, finrank_span_eq_card hv.linearIndependent, Fintype.card_fin]
  rw [sq_subspaceChordalDist, hm, hn]
  have hsin : ∑ i ∈ Finset.range (min m n), Real.sin (subspacePrincipalAngle A B i) ^ 2 =
      ∑ i ∈ Finset.range (min m n), (1 - TauCeti.cosPrincipalAngles hu hv i ^ 2) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [sin_sq_subspacePrincipalAngle, hu.principalCosines_eq_cosPrincipalAngles hv hA hB]
  rw [hsin, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hcos : ∑ i ∈ Finset.range (min m n), TauCeti.cosPrincipalAngles hu hv i ^ 2 =
      ∑ i ∈ Finset.range n, TauCeti.cosPrincipalAngles hu hv i ^ 2 := by
    rcases le_total m n with hmn | hnm
    · rw [min_eq_left hmn]
      refine Finset.sum_subset (f := fun i ↦ TauCeti.cosPrincipalAngles hu hv i ^ 2)
        (Finset.range_mono hmn) fun k _ hkn ↦ ?_
      have hk' : m ≤ k := Nat.le_of_not_lt (by simpa [Finset.mem_range] using hkn)
      simp [TauCeti.cosPrincipalAngles_of_card_le_left hu hv (by simpa using hk')]
    · rw [min_eq_right hnm]
  rw [hcos]
  have hsum := TauCeti.sum_range_sq_cosPrincipalAngles hu hv
  simp only [Fintype.card_fin, Real.norm_eq_abs, sq_abs] at hsum
  rw [hsum, Finset.sum_comm]

private lemma orthonormal_basis_of_submodule (A : Submodule ℝ E) :
    ∃ u : Fin (Module.finrank ℝ A) → E,
      Orthonormal ℝ u ∧ Submodule.span ℝ (Set.range u) = A := by
  let b := stdOrthonormalBasis ℝ A
  let u : Fin (Module.finrank ℝ A) → E := fun i ↦ (b i : E)
  refine ⟨u, ?_, ?_⟩
  · rw [orthonormal_iff_ite]; intro i j; simpa [u] using orthonormal_iff_ite.mp b.orthonormal i j
  · have hrange : Set.range u = A.subtype '' Set.range b.toBasis := by ext x; simp [u]
    rw [hrange, ← Submodule.map_span, b.toBasis.span_eq, Submodule.map_top, Submodule.range_subtype]

@[simp]
theorem subspaceChordalDist_self (A : Submodule ℝ E) : subspaceChordalDist A A = 0 := by
  obtain ⟨u, hu, hA⟩ := orthonormal_basis_of_submodule A
  have hsq := sq_subspaceChordalDist_eq_min_sub_sum_inner_sq hu hu hA hA
  have hsum : ∑ i, ∑ j, ⟪u i, u j⟫_ℝ ^ 2 = (Module.finrank ℝ A : ℝ) := by
    classical
    simp [orthonormal_iff_ite.mp hu]
  rw [hsum, min_self, sub_self, sq_eq_zero_iff] at hsq; exact hsq

private lemma subspaceChordalDist_eq_zero_iff_le_of_finrank_le {A B : Submodule ℝ E}
    (hdim : Module.finrank ℝ A ≤ Module.finrank ℝ B) :
    subspaceChordalDist A B = 0 ↔ A ≤ B := by
  obtain ⟨u, hu, hA⟩ := orthonormal_basis_of_submodule A
  obtain ⟨v, hv, hB⟩ := orthonormal_basis_of_submodule B
  have hsq := sq_subspaceChordalDist_eq_min_sub_sum_inner_sq hu hv hA hB
  rw [min_eq_left hdim] at hsq
  have hproj : (Module.finrank ℝ A : ℝ) -
      ∑ i : Fin (Module.finrank ℝ A), ∑ j : Fin (Module.finrank ℝ B), ⟪u i, v j⟫_ℝ ^ 2 =
      ∑ i : Fin (Module.finrank ℝ A), ‖Bᗮ.starProjection (u i)‖ ^ 2 := by
    have hcard : (Module.finrank ℝ A : ℝ) = ∑ _i : Fin (Module.finrank ℝ A), (1 : ℝ) := by simp
    rw [hcard, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hparseval := hv.norm_starProjection_sq_eq_sum hB (u i)
    simp only [Real.norm_eq_abs, sq_abs, real_inner_comm] at hparseval
    have hpyth := B.norm_sq_eq_add_norm_sq_starProjection (u i)
    rw [hu.1 i, one_pow, hparseval] at hpyth; linarith
  rw [hproj] at hsq
  rw [← sq_eq_zero_iff (a := subspaceChordalDist A B), hsq,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff, norm_eq_zero,
    Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]
  exact ⟨fun h ↦ hA ▸ Submodule.span_le.mpr (Set.range_subset_iff.mpr h),
    fun hAB i ↦ hAB (hA ▸ Submodule.subset_span ⟨i, rfl⟩)⟩

/-- **Ye and Lim (2016), Theorem 12**: $d(\bm{A}, \bm{B}) = 0 \iff \bm{A} \subseteq \bm{B}
\lor \bm{B} \subseteq \bm{A}$. -/
theorem subspaceChordalDist_eq_zero_iff (A B : Submodule ℝ E) :
    subspaceChordalDist A B = 0 ↔ A ≤ B ∨ B ≤ A := by
  rcases le_total (Module.finrank ℝ A) (Module.finrank ℝ B) with hAB | hBA
  · rw [subspaceChordalDist_eq_zero_iff_le_of_finrank_le hAB]
    exact ⟨Or.inl, fun h ↦ h.elim id fun hle ↦
      (Submodule.eq_of_le_of_finrank_eq hle
        (le_antisymm (Submodule.finrank_mono hle) hAB)).symm.le⟩
  · rw [subspaceChordalDist_comm, subspaceChordalDist_eq_zero_iff_le_of_finrank_le hBA, or_comm]
    exact ⟨Or.inl, fun h ↦ h.elim id fun hle ↦
      (Submodule.eq_of_le_of_finrank_eq hle
        (le_antisymm (Submodule.finrank_mono hle) hBA)).symm.le⟩

/-- Unequal-dimension chordal distance on `Manifold.RealGrassmannian`. -/
def grassmannChordalDist {p m n : ℕ}
    (A : Manifold.RealGrassmannian p m) (B : Manifold.RealGrassmannian p n) : ℝ :=
  subspaceChordalDist A.submodule B.submodule

theorem grassmannChordalDist_def {p m n : ℕ}
    (A : Manifold.RealGrassmannian p m) (B : Manifold.RealGrassmannian p n) :
    grassmannChordalDist A B = subspaceChordalDist A.submodule B.submodule := by rfl

theorem grassmannChordalDist_nonneg {p m n : ℕ}
    (A : Manifold.RealGrassmannian p m) (B : Manifold.RealGrassmannian p n) :
    0 ≤ grassmannChordalDist A B := subspaceChordalDist_nonneg _ _

theorem grassmannChordalDist_comm {p m n : ℕ}
    (A : Manifold.RealGrassmannian p m) (B : Manifold.RealGrassmannian p n) :
    grassmannChordalDist A B = grassmannChordalDist B A := subspaceChordalDist_comm _ _

@[simp]
theorem grassmannChordalDist_self {p m : ℕ} (A : Manifold.RealGrassmannian p m) :
    grassmannChordalDist A A = 0 := subspaceChordalDist_self _

/-- For `m = n`, `grassmannChordalDist` agrees with `TauCeti.finiteGrassmannian.chordalDist`. -/
theorem grassmannChordalDist_eq_chordalDist {p m : ℕ}
    (A B : Manifold.RealGrassmannian p m) :
    grassmannChordalDist A B = TauCeti.finiteGrassmannian.chordalDist A.val B.val := by
  obtain ⟨u0, hu0, hA0⟩ := orthonormal_basis_of_submodule A.submodule
  obtain ⟨v0, hv0, hB0⟩ := orthonormal_basis_of_submodule B.submodule
  let eA := finCongr A.finrank_submodule.symm
  let eB := finCongr B.finrank_submodule.symm
  let u : Fin m → EuclideanSpace ℝ (Fin p) := u0 ∘ eA
  let v : Fin m → EuclideanSpace ℝ (Fin p) := v0 ∘ eB
  have hu : Orthonormal ℝ u := hu0.comp _ eA.injective
  have hv : Orthonormal ℝ v := hv0.comp _ eB.injective
  have hA : Submodule.span ℝ (Set.range u) = A.val.toEuclidean := by
    rw [← A.submodule_def, ← hA0, Set.range_comp, eA.surjective.range_eq, Set.image_univ]
  have hB : Submodule.span ℝ (Set.range v) = B.val.toEuclidean := by
    rw [← B.submodule_def, ← hB0, Set.range_comp, eB.surjective.range_eq, Set.image_univ]
  have h1 : grassmannChordalDist A B ^ 2 =
      (m : ℝ) - ∑ i : Fin m, ∑ j : Fin m, ⟪u i, v j⟫_ℝ ^ 2 := by
    simpa [grassmannChordalDist_def, A.submodule_def, B.submodule_def] using
      sq_subspaceChordalDist_eq_min_sub_sum_inner_sq hu hv hA hB
  have h2 := TauCeti.finiteGrassmannian.sq_chordalDist_eq_rank_sub_sum_norm_inner_sq hu hv hA hB
  simp only [Real.norm_eq_abs, sq_abs] at h2
  exact (sq_eq_sq₀ (grassmannChordalDist_nonneg A B)
    (TauCeti.finiteGrassmannian.chordalDist_nonneg A.val B.val)).mp (h1.trans h2.symm)

theorem grassmannChordalDist_eq_zero_iff {p m n : ℕ}
    (A : Manifold.RealGrassmannian p m) (B : Manifold.RealGrassmannian p n) :
    grassmannChordalDist A B = 0 ↔ A.submodule ≤ B.submodule ∨ B.submodule ≤ A.submodule :=
  subspaceChordalDist_eq_zero_iff _ _

end ChordalDistance

/-! ### 4. Example 1 (Section 2.1, lines 54–57 and line 48 remark) -/

section Example1

/-- Stiefel matrix $U = [e_1 \; e_2 \; e_3]$ in $\mathrm{St}(4, 3)$. -/
def exampleStiefelU : Matrix (Fin 4) (Fin 3) ℝ := rectIdentity 4 3

/-- Permuted Stiefel matrix $V = [e_1 \; e_3 \; e_2]$ in $\mathrm{St}(4, 3)$. -/
def exampleStiefelV : Matrix (Fin 4) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0], ![0, 0, 0]]

theorem example_isValidFlagSignature : IsValidFlagSignature 4 ![1, 2, 3] := by
  refine ⟨by norm_num, fun i j hij ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all
  · fin_cases j <;> simp

private lemma example_profile_mono : Monotone (![1, 2, 3] : Fin 3 → ℕ) :=
  example_isValidFlagSignature.monotone

private lemma example_profile_le_three : ∀ j : Fin 3, ![1, 2, 3] j ≤ 3 := fun j ↦ by
  fin_cases j <;> simp

theorem exampleStiefelU_isOrthonormalCols : exampleStiefelU.IsOrthonormalCols :=
  isOrthonormalCols_rectIdentity (by norm_num)

theorem exampleStiefelV_isOrthonormalCols : exampleStiefelV.IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [exampleStiefelV, Matrix.mul_apply, Fin.sum_univ_four]

/-- Flag $\bm{U}_{1:3} \in \mathrm{Fl}(4, (1, 2, 3))$ represented by `exampleStiefelU`. -/
def exampleFlagU : Manifold.RealFlagManifold 4 ![1, 2, 3] :=
  Manifold.RealFlagManifold.ofOrthonormalMatrix exampleStiefelU
    (Matrix.isOrthonormalCols_iff.mp exampleStiefelU_isOrthonormalCols)
    example_profile_mono example_profile_le_three

/-- Flag $\bm{V}_{1:3} \in \mathrm{Fl}(4, (1, 2, 3))$ represented by `exampleStiefelV`. -/
def exampleFlagV : Manifold.RealFlagManifold 4 ![1, 2, 3] :=
  Manifold.RealFlagManifold.ofOrthonormalMatrix exampleStiefelV
    (Matrix.isOrthonormalCols_iff.mp exampleStiefelV_isOrthonormalCols)
    example_profile_mono example_profile_le_three

theorem exampleStiefelU_isStiefelFlagRep : IsStiefelFlagRep exampleStiefelU exampleFlagU :=
  isStiefelFlagRep_ofOrthonormalMatrix _ exampleStiefelU_isOrthonormalCols _ _

theorem exampleStiefelV_isStiefelFlagRep : IsStiefelFlagRep exampleStiefelV exampleFlagV :=
  isStiefelFlagRep_ofOrthonormalMatrix _ exampleStiefelV_isOrthonormalCols _ _

private lemma exampleStiefelU_col (j : Fin 3) :
    (WithLp.toLp 2 (fun i ↦ exampleStiefelU i j) : EuclideanSpace ℝ (Fin 4)) =
      EuclideanSpace.single ⟨j.1, by omega⟩ (1 : ℝ) := by
  ext i; fin_cases i <;> fin_cases j <;> simp [exampleStiefelU, EuclideanSpace.single]

private lemma exampleStiefelV_col (j : Fin 3) :
    (WithLp.toLp 2 (fun i ↦ exampleStiefelV i j) : EuclideanSpace ℝ (Fin 4)) =
      if j = 0 then EuclideanSpace.single (0 : Fin 4) (1 : ℝ)
      else if j = 1 then EuclideanSpace.single (2 : Fin 4) (1 : ℝ)
      else EuclideanSpace.single (1 : Fin 4) (1 : ℝ) := by
  ext i; fin_cases i <;> fin_cases j <;> simp [exampleStiefelV, EuclideanSpace.single]

theorem exampleFlagU_subspace_zero :
    exampleFlagU.subspace 0 =
      Submodule.span ℝ {EuclideanSpace.single (0 : Fin 4) (1 : ℝ)} := by
  rw [exampleFlagU, Manifold.RealFlagManifold.ofOrthonormalMatrix_subspace_eq_span]
  congr 1; ext x; simp [exampleStiefelU_col, eq_comm]

theorem exampleFlagU_subspace_one :
    exampleFlagU.subspace 1 = Submodule.span ℝ
      {EuclideanSpace.single (0 : Fin 4) (1 : ℝ), EuclideanSpace.single (1 : Fin 4) (1 : ℝ)} := by
  rw [exampleFlagU, Manifold.RealFlagManifold.ofOrthonormalMatrix_subspace_eq_span]
  congr 1; ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun h ↦ ?_⟩
  · fin_cases k <;> simp [exampleStiefelU_col, ← hk]
  · rcases h with rfl | rfl
    · refine ⟨⟨0, by decide⟩, ?_⟩; simpa using exampleStiefelU_col 0
    · refine ⟨⟨1, by decide⟩, ?_⟩; simpa using exampleStiefelU_col 1

theorem exampleFlagU_subspace_two :
    exampleFlagU.subspace 2 = Submodule.span ℝ
      {EuclideanSpace.single (0 : Fin 4) (1 : ℝ),
        EuclideanSpace.single (1 : Fin 4) (1 : ℝ), EuclideanSpace.single (2 : Fin 4) (1 : ℝ)} := by
  rw [exampleFlagU, Manifold.RealFlagManifold.ofOrthonormalMatrix_subspace_eq_span]
  congr 1; ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun h ↦ ?_⟩
  · fin_cases k <;> simp [exampleStiefelU_col, ← hk]
  · rcases h with rfl | rfl | rfl
    · refine ⟨⟨0, by decide⟩, ?_⟩; simpa using exampleStiefelU_col 0
    · refine ⟨⟨1, by decide⟩, ?_⟩; simpa using exampleStiefelU_col 1
    · refine ⟨⟨2, by decide⟩, ?_⟩; simpa using exampleStiefelU_col 2

theorem exampleFlagV_subspace_zero :
    exampleFlagV.subspace 0 =
      Submodule.span ℝ {EuclideanSpace.single (0 : Fin 4) (1 : ℝ)} := by
  rw [exampleFlagV, Manifold.RealFlagManifold.ofOrthonormalMatrix_subspace_eq_span]
  congr 1; ext x; simp [exampleStiefelV_col, eq_comm]

theorem exampleFlagV_subspace_one :
    exampleFlagV.subspace 1 = Submodule.span ℝ
      {EuclideanSpace.single (0 : Fin 4) (1 : ℝ), EuclideanSpace.single (2 : Fin 4) (1 : ℝ)} := by
  rw [exampleFlagV, Manifold.RealFlagManifold.ofOrthonormalMatrix_subspace_eq_span]
  congr 1; ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun h ↦ ?_⟩
  · fin_cases k <;> simp [exampleStiefelV_col, ← hk]
  · rcases h with rfl | rfl
    · refine ⟨⟨0, by decide⟩, ?_⟩; simpa using exampleStiefelV_col 0
    · refine ⟨⟨1, by decide⟩, ?_⟩; simpa using exampleStiefelV_col 1

theorem exampleFlagV_subspace_two :
    exampleFlagV.subspace 2 = Submodule.span ℝ
      {EuclideanSpace.single (0 : Fin 4) (1 : ℝ),
        EuclideanSpace.single (1 : Fin 4) (1 : ℝ), EuclideanSpace.single (2 : Fin 4) (1 : ℝ)} := by
  rw [exampleFlagV, Manifold.RealFlagManifold.ofOrthonormalMatrix_subspace_eq_span]
  congr 1; ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun h ↦ ?_⟩
  · fin_cases k <;> simp [exampleStiefelV_col, ← hk]
  · rcases h with rfl | rfl | rfl
    · refine ⟨⟨0, by decide⟩, ?_⟩; simpa using exampleStiefelV_col 0
    · refine ⟨⟨2, by decide⟩, ?_⟩; simpa using exampleStiefelV_col 2
    · refine ⟨⟨1, by decide⟩, ?_⟩; simpa using exampleStiefelV_col 1

/-- Equality of column images $\mathrm{im}\, V = \mathrm{im}\, U$. -/
theorem exampleFlagV_range_eq :
    LinearMap.range exampleStiefelV.toEuclideanLin =
      LinearMap.range exampleStiefelU.toEuclideanLin := by
  have hU : LinearMap.range exampleStiefelU.toEuclideanLin = exampleFlagU.subspace 2 := by
    rw [exampleFlagU, Manifold.RealFlagManifold.ofOrthonormalMatrix_subspace]; rfl
  have hV : LinearMap.range exampleStiefelV.toEuclideanLin = exampleFlagV.subspace 2 := by
    rw [exampleFlagV, Manifold.RealFlagManifold.ofOrthonormalMatrix_subspace]; rfl
  rw [hU, hV, exampleFlagU_subspace_two, exampleFlagV_subspace_two]

theorem exampleFlagV_subspace_two_eq :
    exampleFlagV.subspace 2 = exampleFlagU.subspace 2 := by
  rw [exampleFlagV_subspace_two, exampleFlagU_subspace_two]

/-- Strict inequality of intermediate subspaces $\bm{V}_2 \neq \bm{U}_2$. -/
theorem exampleFlagV_subspace_one_ne : exampleFlagV.subspace 1 ≠ exampleFlagU.subspace 1 := by
  intro h
  have hmem : EuclideanSpace.single (2 : Fin 4) (1 : ℝ) ∈ exampleFlagV.subspace 1 := by
    rw [exampleFlagV_subspace_one]; exact Submodule.subset_span (by simp)
  rw [h, exampleFlagU_subspace_one] at hmem
  have hzero : ∀ x ∈ Submodule.span ℝ ({EuclideanSpace.single (0 : Fin 4) (1 : ℝ),
      EuclideanSpace.single (1 : Fin 4) (1 : ℝ)} : Set (EuclideanSpace ℝ (Fin 4))),
      x.ofLp (2 : Fin 4) = 0 := fun x hx ↦ by
    induction hx using Submodule.span_induction with
    | mem y hy => rcases hy with rfl | rfl <;> simp [EuclideanSpace.single]
    | zero => simp
    | add _ _ _ _ hx hy => simp [hx, hy]
    | smul _ _ _ hx => simp [hx]
  have hbad := hzero _ hmem; simp [EuclideanSpace.single] at hbad

/-- Although $\mathrm{im}\, V = \mathrm{im}\, U$, the flags differ:
$\bm{V}_{1:3} \neq \bm{U}_{1:3}$. -/
theorem exampleFlagV_ne_exampleFlagU : exampleFlagV ≠ exampleFlagU := fun h ↦
  exampleFlagV_subspace_one_ne (congrArg (fun F ↦ F.subspace 1) h)

/-- $\bm{U}_2$ is not spanned by the second incremental slice $U_2 = [e_2]$ alone. -/
theorem exampleFlagU_subspace_one_ne_span_slice :
    exampleFlagU.subspace 1 ≠ Submodule.span ℝ {EuclideanSpace.single (1 : Fin 4) (1 : ℝ)} := by
  intro h
  have hmem : EuclideanSpace.single (0 : Fin 4) (1 : ℝ) ∈ exampleFlagU.subspace 1 := by
    rw [exampleFlagU_subspace_one]; exact Submodule.subset_span (by simp)
  rw [h] at hmem
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) ↦ x.ofLp (0 : Fin 4)) hc
  simp [EuclideanSpace.single] at h0

end Example1

end

end Papers.arxiv_2511_06416
