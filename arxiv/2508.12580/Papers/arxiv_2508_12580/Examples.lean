module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kuan-Cheng Chien, Ming-Hsuan Kang,
   "Spherical 2-Designs from Finite Group Orbits", arXiv:2508.12580,
   https://arxiv.org/abs/2508.12580. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_12580.IsotypicClassification
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.GroupTheory.SpecificGroups.Quaternion

/-!
# Concrete Intended-Domain Witnesses and Counterexamples (`arXiv:2508.12580`)

Concrete instantiations of the classification framework on finite group representations over
$\mathbb{R}$ and $\mathbb{H}$, together with the compiling counterexample to literal
block-diagonality of right multiplication in the real fiber basis `\label{realtrace}`:

1. **Counterexample to literal block-diagonality in `\label{realtrace}`**:
   `erratum1_offDiag_block_counterexample` showing that for $D = \mathbb{C}$, $n = 1$, and
   $\lambda = \mathbf{i}$, the $(1, 0)$ off-diagonal block of $R_{\mathbf{i}}$ in
   `realFiberBasis` equals $I_1 \ne 0$.
2. **Quaternion group $Q_8$ representations of types $\mathbb{R}$ and $\mathbb{H}$**:
   The sign character `signOfQ8` ($D = \mathbb{R}$, $n = 1$, $m = 1$) and the faithful
   quaternionic representation `quatOfQ8` ($D = \mathbb{H}$, $n = 1$, $m = 1$), proving
   $D$-unitarity, Schur endomorphism structure, absence of fixed vectors, and the spherical
   2-design property of unit orbits on $S^0 \subset \mathbb{R}$ and $S^3 \subset \mathbb{H}$.
3. **Joint multi-component witness for Theorem 1.1 (`q8MixedModel`)**:
   Explicit instantiation of `IsotypicComponentModel` on
   $V = \mathbb{R} \times \mathbb{H} \cong \mathbb{R}^5$ ($D_0 = \mathbb{R}$, $D_1 = \mathbb{H}$),
   constructing the dimension-weighted spherical 2-design orbit of
   $(\sqrt{1/5}, \sqrt{4/5} \cdot 1_{\mathbb{H}}) \in S^4$ via
   `main_classification_twoDesign` and showing that unscaled $(1, 0) \in S^4$ is not a 2-design.

## Main declarations

* `Papers.arxiv_2508_12580.erratum1_offDiag_block_counterexample`.
* `Papers.arxiv_2508_12580.signOfQ8`, `Papers.arxiv_2508_12580.quatOfQ8`.
* `Papers.arxiv_2508_12580.q8MixedRep`, `Papers.arxiv_2508_12580.q8MixedModel`,
  `Papers.arxiv_2508_12580.q8Mixed_twoDesign_witness`,
  `Papers.arxiv_2508_12580.q8Mixed_unscaled_not_twoDesign`.

## Source correspondence

* `main.tex` (`arXiv:2508.12580`, Section 1, Section 2.2, Section 3):
  * Erratum counterexample for `\label{realtrace}` (Section 2.2, lines 144–153):
    `erratum1_offDiag_block_counterexample`.
  * Concrete multi-component witness for Theorem 1.1 (`\label{thm:main2}`, lines 80–100) and
    Theorem 3.6 (`\label{thm:isotypic-2design}`, lines 544–560):
    `q8MixedModel`, `q8Mixed_twoDesign_witness`, `q8Mixed_unscaled_not_twoDesign`.

## Formalization Notes

* `erratum1_offDiag_block_counterexample` provides a concrete compiling witness in
  $\mathbb{C}^1$ showing that in the real basis $\mathcal{B} = \{e_j^{(X)}\}$, off-diagonal
  $n \times n$ blocks of $R_\lambda$ can be nonzero when $\lambda \notin \mathbb{R}$.
-/

@[expose] public section

noncomputable section

open Finset Matrix QuaternionGroup
open scoped ComplexConjugate InnerProductSpace Quaternion RealInnerProductSpace

namespace Papers.arxiv_2508_12580

/-! ### 1. Compiling Counterexample to Literal Block-Diagonality in `\label{realtrace}` -/

/-- Compiling counterexample for `\label{realtrace}`: in `realFiberBasis .complex 1`,
the $(1, 0)$ off-diagonal $1 \times 1$ block of $R_{\mathbf{i}}$ is $I_1 \ne 0$. -/
theorem erratum1_offDiag_block_counterexample :
    (LinearMap.toMatrix (realFiberBasis .complex 1) (realFiberBasis .complex 1)
      (rightMulLinear .complex 1 Complex.I)).submatrix
        (Prod.mk ⟨1, by decide⟩) (Prod.mk ⟨0, by decide⟩) = 1 := by
  rw [toMatrix_realFiberBasis_rightMulLinear]
  have hre : FrobeniusSchurType.complex.rePart
      (star (FrobeniusSchurType.complex.stdBasis ⟨1, by decide⟩) *
        FrobeniusSchurType.complex.stdBasis ⟨0, by decide⟩ * Complex.I) = 1 := by
    rw [FrobeniusSchurType.stdBasis_zero, mul_one, FrobeniusSchurType.stdBasis_apply]
    change (star Complex.I * Complex.I).re = 1
    simp
  rw [hre, one_smul]

/-! ### 2. Concrete Representations of $Q_8$ of Types $\mathbb{R}$ and $\mathbb{H}$ -/

/-- Real sign character $\chi : Q_8 \to \{\pm 1\}$ sending $a^k \mapsto 1$ and
$x a^k \mapsto -1$. -/
def signOfQ8 : QuaternionGroup 2 →* ℝ where
  toFun
    | .a _ => 1
    | .xa _ => -1
  map_one' := rfl
  map_mul' g₁ g₂ := by
    cases g₁ <;> cases g₂ <;> simp [QuaternionGroup.a_mul_a, QuaternionGroup.a_mul_xa,
      QuaternionGroup.xa_mul_a, QuaternionGroup.xa_mul_xa]

/-- Quaternionic imaginary unit $\mathbf{i} \in \mathbb{H}$. -/
def quatUnitI : Quaternion ℝ := ⟨0, 1, 0, 0⟩

/-- Quaternionic imaginary unit $\mathbf{j} \in \mathbb{H}$. -/
def quatUnitJ : Quaternion ℝ := ⟨0, 0, 1, 0⟩

/-- Cyclic powers $\mathbf{i}^k \in \mathbb{H}$ indexed by $k \in \mathbb{Z}/4\mathbb{Z}$. -/
def quatPowI : ZMod 4 → Quaternion ℝ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => quatUnitI
  | ⟨2, _⟩ => -1
  | ⟨3, _⟩ => -quatUnitI

private lemma zmod4_cases (z : ZMod 4) : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by
  fin_cases z <;>
    first
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr (Or.inl rfl))
    | exact Or.inr (Or.inr (Or.inr rfl))

private lemma quatPowI_eval (z : ZMod 4) :
    quatPowI z = if z = 0 then 1 else if z = 1 then quatUnitI else
      if z = 2 then -1 else -quatUnitI := by
  fin_cases z <;> rfl

/-- Faithful quaternionic representation $\rho_{\mathbb{H}} : Q_8 \to \mathbb{H}^\times$
sending $a^k \mapsto \mathbf{i}^k$ and $x a^k \mapsto \mathbf{j} \mathbf{i}^k$. -/
def quatOfQ8 : QuaternionGroup 2 →* Quaternion ℝ where
  toFun
    | .a k => quatPowI k
    | .xa k => quatUnitJ * quatPowI k
  map_one' := rfl
  map_mul' g₁ g₂ := by
    cases g₁ with
    | a i =>
      cases g₂ with
      | a j =>
        rw [QuaternionGroup.a_mul_a]
        rcases zmod4_cases i with rfl | rfl | rfl | rfl <;>
          rcases zmod4_cases j with rfl | rfl | rfl | rfl <;>
          (dsimp only; rw [quatPowI_eval]; split_ifs with h0 h1 h2 <;>
            first
            | exact absurd h0 (by decide)
            | exact absurd h1 (by decide)
            | exact absurd h2 (by decide)
            | (ext <;> simp [quatPowI, quatUnitI]))
      | xa j =>
        rw [QuaternionGroup.a_mul_xa]
        rcases zmod4_cases i with rfl | rfl | rfl | rfl <;>
          rcases zmod4_cases j with rfl | rfl | rfl | rfl <;>
          (dsimp only; rw [quatPowI_eval]; split_ifs with h0 h1 h2 <;>
            first
            | exact absurd h0 (by decide)
            | exact absurd h1 (by decide)
            | exact absurd h2 (by decide)
            | (ext <;> simp [quatPowI, quatUnitI, quatUnitJ]))
    | xa i =>
      cases g₂ with
      | a j =>
        rw [QuaternionGroup.xa_mul_a]
        rcases zmod4_cases i with rfl | rfl | rfl | rfl <;>
          rcases zmod4_cases j with rfl | rfl | rfl | rfl <;>
          (dsimp only; rw [quatPowI_eval]; split_ifs with h0 h1 h2 <;>
            first
            | exact absurd h0 (by decide)
            | exact absurd h1 (by decide)
            | exact absurd h2 (by decide)
            | (ext <;> simp [quatPowI, quatUnitI, quatUnitJ]))
      | xa j =>
        rw [QuaternionGroup.xa_mul_xa]
        rcases zmod4_cases i with rfl | rfl | rfl | rfl <;>
          rcases zmod4_cases j with rfl | rfl | rfl | rfl <;>
          (dsimp only; rw [quatPowI_eval]; split_ifs with h0 h1 h2 <;>
            first
            | exact absurd h0 (by decide)
            | exact absurd h1 (by decide)
            | exact absurd h2 (by decide)
            | (ext <;> simp [quatPowI, quatUnitI, quatUnitJ]))

private lemma sum_fin_one {M : Type*} [AddCommMonoid M] (f : Fin 1 → M) :
    (∑ k : Fin 1, f k) = f 0 :=
  Fin.sum_univ_one f

/-- Underlying $1 \times 1$ real matrix for `q8RealMatrixRep`. -/
def q8RealMat (g : QuaternionGroup 2) : Matrix (Fin 1) (Fin 1) ℝ :=
  fun _ _ ↦ signOfQ8 g

/-- Underlying $1 \times 1$ quaternionic matrix for `q8QuatMatrixRep`. -/
def q8QuatMat (g : QuaternionGroup 2) : Matrix (Fin 1) (Fin 1) (Quaternion ℝ) :=
  fun _ _ ↦ quatOfQ8 g

/-- $1 \times 1$ matrix representation of $Q_8$ over $\mathbb{R}$ via `signOfQ8`. -/
def q8RealMatrixRep : QuaternionGroup 2 →* Matrix (Fin 1) (Fin 1) ℝ where
  toFun := q8RealMat
  map_one' := by
    refine Matrix.ext fun i j ↦ ?_
    rw [Fin.eq_zero i, Fin.eq_zero j]
    exact map_one signOfQ8
  map_mul' g₁ g₂ := by
    refine Matrix.ext fun i j ↦ ?_
    rw [Fin.eq_zero i, Fin.eq_zero j]
    calc q8RealMat (g₁ * g₂) 0 0 = signOfQ8 g₁ * signOfQ8 g₂ := map_mul signOfQ8 g₁ g₂
      _ = ∑ k : Fin 1, q8RealMat g₁ 0 k * q8RealMat g₂ k 0 :=
        (sum_fin_one fun k ↦ q8RealMat g₁ 0 k * q8RealMat g₂ k 0).symm

/-- $1 \times 1$ matrix representation of $Q_8$ over $\mathbb{H}$ via `quatOfQ8`. -/
def q8QuatMatrixRep : QuaternionGroup 2 →* Matrix (Fin 1) (Fin 1) (Quaternion ℝ) where
  toFun := q8QuatMat
  map_one' := by
    refine Matrix.ext fun i j ↦ ?_
    rw [Fin.eq_zero i, Fin.eq_zero j]
    exact map_one quatOfQ8
  map_mul' g₁ g₂ := by
    refine Matrix.ext fun i j ↦ ?_
    rw [Fin.eq_zero i, Fin.eq_zero j]
    calc q8QuatMat (g₁ * g₂) 0 0 = quatOfQ8 g₁ * quatOfQ8 g₂ := map_mul quatOfQ8 g₁ g₂
      _ = ∑ k : Fin 1, q8QuatMat g₁ 0 k * q8QuatMat g₂ k 0 :=
        (sum_fin_one fun k ↦ q8QuatMat g₁ 0 k * q8QuatMat g₂ k 0).symm

/-- Every matrix in `q8RealMatrixRep` is orthogonal (`1 × 1` real unitary). -/
theorem q8RealMatrixRep_isDUnitary (g : QuaternionGroup 2) :
    IsDUnitary .real (q8RealMatrixRep g) := by
  refine Matrix.ext fun i j ↦ ?_
  rw [Fin.eq_zero i, Fin.eq_zero j]
  have h1 : star (signOfQ8 g) * signOfQ8 g = 1 := by
    cases g with
    | a _ => change star (1 : ℝ) * 1 = 1; norm_num
    | xa _ => change star (-1 : ℝ) * -1 = 1; norm_num
  calc ((q8RealMatrixRep g)ᴴ * q8RealMatrixRep g) 0 0
      = ∑ k : Fin 1, star (q8RealMatrixRep g k 0) * q8RealMatrixRep g k 0 := rfl
    _ = star (signOfQ8 g) * signOfQ8 g :=
        sum_fin_one fun k ↦ star (q8RealMatrixRep g k 0) * q8RealMatrixRep g k 0
    _ = 1 := h1

/-- Every matrix in `q8QuatMatrixRep` is quaternionic unitary (`1 × 1` `Sp(1)` matrix). -/
theorem q8QuatMatrixRep_isDUnitary (g : QuaternionGroup 2) :
    IsDUnitary .quat (q8QuatMatrixRep g) := by
  refine Matrix.ext fun i j ↦ ?_
  rw [Fin.eq_zero i, Fin.eq_zero j]
  have h1 : star (quatOfQ8 g) * quatOfQ8 g = 1 := by
    cases g with
    | a k =>
      fin_cases k <;> ext <;> simp [quatOfQ8, quatPowI, quatUnitI]
    | xa k =>
      fin_cases k <;> ext <;> simp [quatOfQ8, quatPowI, quatUnitI, quatUnitJ]
  calc ((q8QuatMatrixRep g)ᴴ * q8QuatMatrixRep g) 0 0
      = ∑ k : Fin 1, star (q8QuatMatrixRep g k 0) * q8QuatMatrixRep g k 0 := rfl
    _ = star (quatOfQ8 g) * quatOfQ8 g :=
        sum_fin_one fun k ↦ star (q8QuatMatrixRep g k 0) * q8QuatMatrixRep g k 0
    _ = 1 := h1

/-- The 1-dimensional real sign representation `q8RealMatrixRep` has no nonzero fixed vectors. -/
theorem q8RealMatrixRep_no_trivial (v : WithLp 2 (Fin 1 → ℝ))
    (hv : ∀ g : QuaternionGroup 2, leftMulRep .real q8RealMatrixRep g v = v) :
    v = 0 := by
  have hxa : -1 * v.ofLp 0 = v.ofLp 0 := by
    calc -1 * v.ofLp 0 = q8RealMatrixRep (.xa 0) 0 0 * v.ofLp 0 := rfl
      _ = ∑ k : Fin 1, q8RealMatrixRep (.xa 0) 0 k * v.ofLp k :=
          (sum_fin_one fun k ↦ q8RealMatrixRep (.xa 0) 0 k * v.ofLp k).symm
      _ = (leftMulRep .real q8RealMatrixRep (.xa 0) v).ofLp 0 := rfl
      _ = v.ofLp 0 := congrFun (congrArg WithLp.ofLp (hv (.xa 0))) 0
  apply WithLp.ofLp_injective 2
  refine funext fun i ↦ ?_
  rw [Fin.eq_zero i]
  change v.ofLp 0 = 0
  linarith

/-- The 4-dimensional quaternionic representation `q8QuatMatrixRep` has no nonzero fixed
vectors. -/
theorem q8QuatMatrixRep_no_trivial (v : WithLp 2 (Fin 1 → Quaternion ℝ))
    (hv : ∀ g : QuaternionGroup 2, leftMulRep .quat q8QuatMatrixRep g v = v) :
    v = 0 := by
  have ha2 : -1 * v.ofLp 0 = v.ofLp 0 := by
    calc -1 * v.ofLp 0 = q8QuatMatrixRep (.a 2) 0 0 * v.ofLp 0 := rfl
      _ = ∑ k : Fin 1, q8QuatMatrixRep (.a 2) 0 k * v.ofLp k :=
          (sum_fin_one fun k ↦ q8QuatMatrixRep (.a 2) 0 k * v.ofLp k).symm
      _ = (leftMulRep .quat q8QuatMatrixRep (.a 2) v).ofLp 0 := rfl
      _ = v.ofLp 0 := congrFun (congrArg WithLp.ofLp (hv (.a 2))) 0
  rw [neg_one_mul] at ha2
  apply WithLp.ofLp_injective 2
  refine funext fun i ↦ ?_
  rw [Fin.eq_zero i]
  change v.ofLp 0 = 0
  have h2 : v.ofLp 0 + v.ofLp 0 = 0 := by
    calc v.ofLp 0 + v.ofLp 0 = v.ofLp 0 + (-v.ofLp 0) := by nth_rw 2 [← ha2]
      _ = 0 := add_neg_cancel _
  have hre : (v.ofLp 0).re = 0 := by
    have := congrArg QuaternionAlgebra.re h2; simp at this; linarith
  have himI : (v.ofLp 0).imI = 0 := by
    have := congrArg QuaternionAlgebra.imI h2; simp at this; linarith
  have himJ : (v.ofLp 0).imJ = 0 := by
    have := congrArg QuaternionAlgebra.imJ h2; simp at this; linarith
  have himK : (v.ofLp 0).imK = 0 := by
    have := congrArg QuaternionAlgebra.imK h2; simp at this; linarith
  ext <;> simp [hre, himI, himJ, himK]

/-- Every $Q_8$-equivariant $\mathbb{R}$-linear endomorphism of `q8RealMatrixRep` is right
multiplication by a real scalar. -/
theorem q8RealMatrixRep_end
    (f : WithLp 2 (Fin 1 → ℝ) →ₗ[ℝ] WithLp 2 (Fin 1 → ℝ))
    (_hf : ∀ g : QuaternionGroup 2,
      f ∘ₗ leftMulRep .real q8RealMatrixRep g = leftMulRep .real q8RealMatrixRep g ∘ₗ f) :
    ∃ lam : ℝ, f = rightMulLinearLp .real 1 lam := by
  let e0 : WithLp 2 (Fin 1 → ℝ) := WithLp.toLp 2 fun _ ↦ 1
  refine ⟨(f e0).ofLp 0, ?_⟩
  refine LinearMap.ext fun v ↦ ?_
  have hv : v = (v.ofLp 0) • e0 := by
    apply WithLp.ofLp_injective 2
    refine funext fun j ↦ ?_
    rw [Fin.eq_zero j]
    change v.ofLp 0 = v.ofLp 0 * 1
    rw [mul_one]
  apply WithLp.ofLp_injective 2
  refine funext fun i ↦ ?_
  rw [Fin.eq_zero i]
  conv_lhs => rw [hv]
  rw [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, rightMulLinearLp_apply]

/-- Every $Q_8$-equivariant $\mathbb{R}$-linear endomorphism of `q8QuatMatrixRep` is right
multiplication by a quaternion. -/
theorem q8QuatMatrixRep_end
    (f : WithLp 2 (Fin 1 → Quaternion ℝ) →ₗ[ℝ] WithLp 2 (Fin 1 → Quaternion ℝ))
    (hf : ∀ g : QuaternionGroup 2,
      f ∘ₗ leftMulRep .quat q8QuatMatrixRep g = leftMulRep .quat q8QuatMatrixRep g ∘ₗ f) :
    ∃ lam : Quaternion ℝ, f = rightMulLinearLp .quat 1 lam := by
  let e0 : WithLp 2 (Fin 1 → Quaternion ℝ) := WithLp.toLp 2 fun _ ↦ 1
  refine ⟨(f e0).ofLp 0, ?_⟩
  have hcomm_q : ∀ (g : QuaternionGroup 2),
      f (WithLp.toLp 2 fun _ ↦ quatOfQ8 g) =
        WithLp.toLp 2 fun _ ↦ quatOfQ8 g * (f e0).ofLp 0 := by
    intro g
    have hg := DFunLike.congr_fun (hf g) e0
    have hl : leftMulRep .quat q8QuatMatrixRep g e0 = WithLp.toLp 2 fun _ ↦ quatOfQ8 g := by
      apply WithLp.ofLp_injective 2
      refine funext fun j ↦ ?_
      rw [Fin.eq_zero j]
      calc (leftMulRep .quat q8QuatMatrixRep g e0).ofLp 0
          = ∑ k : Fin 1, q8QuatMatrixRep g 0 k * e0.ofLp k := rfl
        _ = quatOfQ8 g * 1 := sum_fin_one fun k ↦ q8QuatMatrixRep g 0 k * e0.ofLp k
        _ = quatOfQ8 g := mul_one _
    have hr : leftMulRep .quat q8QuatMatrixRep g (f e0) =
        WithLp.toLp 2 fun _ ↦ quatOfQ8 g * (f e0).ofLp 0 := by
      apply WithLp.ofLp_injective 2
      refine funext fun j ↦ ?_
      rw [Fin.eq_zero j]
      calc (leftMulRep .quat q8QuatMatrixRep g (f e0)).ofLp 0
          = ∑ k : Fin 1, q8QuatMatrixRep g 0 k * (f e0).ofLp k := rfl
        _ = quatOfQ8 g * (f e0).ofLp 0 :=
            sum_fin_one fun k ↦ q8QuatMatrixRep g 0 k * (f e0).ofLp k
    change f (leftMulRep .quat q8QuatMatrixRep g e0) =
      leftMulRep .quat q8QuatMatrixRep g (f e0) at hg
    rw [hl, hr] at hg
    exact hg
  have hi : (f (WithLp.toLp 2 fun _ ↦ quatUnitI)).ofLp 0 = quatUnitI * (f e0).ofLp 0 :=
    congrFun (congrArg WithLp.ofLp (hcomm_q (.a 1))) 0
  have hj : (f (WithLp.toLp 2 fun _ ↦ quatUnitJ)).ofLp 0 = quatUnitJ * (f e0).ofLp 0 := by
    have hj_eq : quatOfQ8 (.xa 0) = quatUnitJ := mul_one quatUnitJ
    have h0 := congrFun (congrArg WithLp.ofLp (hcomm_q (.xa 0))) 0
    simpa only [hj_eq, WithLp.ofLp_toLp] using h0
  have hk : (f (WithLp.toLp 2 fun _ ↦ ⟨0, 0, 0, 1⟩)).ofLp 0 =
      (⟨0, 0, 0, 1⟩ : Quaternion ℝ) * (f e0).ofLp 0 := by
    have hk_eq : (⟨0, 0, 0, 1⟩ : Quaternion ℝ) = quatOfQ8 (.xa 3) := by
      ext <;> simp [quatOfQ8, quatPowI, quatUnitI, quatUnitJ]
    rw [hk_eq]
    exact congrFun (congrArg WithLp.ofLp (hcomm_q (.xa 3))) 0
  have hv_decomp : ∀ v : WithLp 2 (Fin 1 → Quaternion ℝ), v =
      (v.ofLp 0).re • e0 +
      (v.ofLp 0).imI • (WithLp.toLp 2 fun _ ↦ quatUnitI) +
      (v.ofLp 0).imJ • (WithLp.toLp 2 fun _ ↦ quatUnitJ) +
      (v.ofLp 0).imK • (WithLp.toLp 2 fun _ ↦ ⟨0, 0, 0, 1⟩) := by
    intro v
    apply WithLp.ofLp_injective 2
    refine funext fun j ↦ ?_
    rw [Fin.eq_zero j]
    ext <;> simp [e0, quatUnitI, quatUnitJ]
  refine LinearMap.ext fun v ↦ ?_
  apply WithLp.ofLp_injective 2
  refine funext fun i ↦ ?_
  rw [Fin.eq_zero i]
  conv_lhs => rw [hv_decomp v]
  rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
    WithLp.ofLp_add, WithLp.ofLp_add, WithLp.ofLp_add,
    WithLp.ofLp_smul, WithLp.ofLp_smul, WithLp.ofLp_smul, WithLp.ofLp_smul,
    Pi.add_apply, Pi.add_apply, Pi.add_apply,
    Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply]
  change (v.ofLp 0).re • (f e0).ofLp 0 +
      (v.ofLp 0).imI • (f (WithLp.toLp 2 fun _ ↦ quatUnitI)).ofLp 0 +
      (v.ofLp 0).imJ • (f (WithLp.toLp 2 fun _ ↦ quatUnitJ)).ofLp 0 +
      (v.ofLp 0).imK • (f (WithLp.toLp 2 fun _ ↦ ⟨0, 0, 0, 1⟩)).ofLp 0 =
    v.ofLp 0 * (f e0).ofLp 0
  rw [hi, hj, hk]
  have hv_q : v.ofLp 0 =
      algebraMap ℝ (Quaternion ℝ) (v.ofLp 0).re +
      algebraMap ℝ (Quaternion ℝ) (v.ofLp 0).imI * quatUnitI +
      algebraMap ℝ (Quaternion ℝ) (v.ofLp 0).imJ * quatUnitJ +
      algebraMap ℝ (Quaternion ℝ) (v.ofLp 0).imK * ⟨0, 0, 0, 1⟩ := by
    ext <;> simp [quatUnitI, quatUnitJ]
  have h1 : (v.ofLp 0).re • (f e0).ofLp 0 =
      algebraMap ℝ (Quaternion ℝ) (v.ofLp 0).re * (f e0).ofLp 0 := by
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  have h2 : (v.ofLp 0).imI • (quatUnitI * (f e0).ofLp 0) =
      algebraMap ℝ (Quaternion ℝ) (v.ofLp 0).imI * quatUnitI * (f e0).ofLp 0 := by
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_mul_assoc]
  have h3 : (v.ofLp 0).imJ • (quatUnitJ * (f e0).ofLp 0) =
      algebraMap ℝ (Quaternion ℝ) (v.ofLp 0).imJ * quatUnitJ * (f e0).ofLp 0 := by
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_mul_assoc]
  have h4 : (v.ofLp 0).imK • ((⟨0, 0, 0, 1⟩ : Quaternion ℝ) * (f e0).ofLp 0) =
      algebraMap ℝ (Quaternion ℝ) (v.ofLp 0).imK * ⟨0, 0, 0, 1⟩ * (f e0).ofLp 0 := by
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_mul_assoc]
  rw [h1, h2, h3, h4, ← add_mul, ← add_mul, ← add_mul, ← hv_q]

/-! ### 3. Joint Multi-Component Witness on $\mathbb{R} \times \mathbb{H} \cong \mathbb{R}^5$ -/

/-- Orthogonal representation of $Q_8$ on $V = \mathbb{R} \times \mathbb{H} \cong \mathbb{R}^5$
combining the 1-dimensional real sign representation and the 4-dimensional quaternionic
representation. -/
def q8MixedRep : Representation ℝ (QuaternionGroup 2) (WithLp 2 (ℝ × Quaternion ℝ)) where
  toFun g :=
    { toFun := fun p ↦ WithLp.toLp 2 (signOfQ8 g * p.ofLp.1, quatOfQ8 g * p.ofLp.2)
      map_add' := fun p q ↦ by
        apply WithLp.ofLp_injective 2
        refine Prod.ext (mul_add _ _ _) (mul_add _ _ _)
      map_smul' := fun r p ↦ by
        apply WithLp.ofLp_injective 2
        refine Prod.ext ?_ ?_
        · change signOfQ8 g * (r * p.ofLp.1) = r * (signOfQ8 g * p.ofLp.1); ring
        · change quatOfQ8 g * (r • p.ofLp.2) = r • (quatOfQ8 g * p.ofLp.2)
          exact mul_smul_comm r (quatOfQ8 g) p.ofLp.2 }
  map_one' := by
    refine LinearMap.ext fun p ↦ ?_
    apply WithLp.ofLp_injective 2
    refine Prod.ext (one_mul _) (one_mul _)
  map_mul' g₁ g₂ := by
    refine LinearMap.ext fun p ↦ ?_
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ ?_
    · change signOfQ8 (g₁ * g₂) * p.ofLp.1 = signOfQ8 g₁ * (signOfQ8 g₂ * p.ofLp.1)
      rw [map_mul, mul_assoc]
    · change quatOfQ8 (g₁ * g₂) * p.ofLp.2 = quatOfQ8 g₁ * (quatOfQ8 g₂ * p.ofLp.2)
      rw [map_mul, mul_assoc]

/-- The mixed representation `q8MixedRep` preserves the Euclidean inner product on
$\mathbb{R} \times \mathbb{H}$. -/
theorem q8MixedRep_isOrthogonal : IsOrthogonalRep q8MixedRep := by
  intro g u v
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  have h1 : ⟪(q8MixedRep g u).fst, (q8MixedRep g v).fst⟫_ℝ = ⟪u.fst, v.fst⟫_ℝ := by
    change signOfQ8 g * v.ofLp.1 * (signOfQ8 g * u.ofLp.1) = v.ofLp.1 * u.ofLp.1
    cases g with
    | a _ => change 1 * v.ofLp.1 * (1 * u.ofLp.1) = v.ofLp.1 * u.ofLp.1; ring
    | xa _ => change -1 * v.ofLp.1 * (-1 * u.ofLp.1) = v.ofLp.1 * u.ofLp.1; ring
  have h2 : ⟪(q8MixedRep g u).snd, (q8MixedRep g v).snd⟫_ℝ = ⟪u.snd, v.snd⟫_ℝ := by
    change ⟪quatOfQ8 g * u.ofLp.2, quatOfQ8 g * v.ofLp.2⟫_ℝ = ⟪u.ofLp.2, v.ofLp.2⟫_ℝ
    rw [FrobeniusSchurType.inner_carrier_eq_rePart .quat,
      FrobeniusSchurType.inner_carrier_eq_rePart .quat, star_mul, mul_assoc,
      ← mul_assoc (star (quatOfQ8 g))]
    have hunit : star (quatOfQ8 g) * quatOfQ8 g = 1 := by
      have h := congrFun (congrFun (q8QuatMatrixRep_isDUnitary g) 0) 0
      rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply, Matrix.one_apply,
        ite_eq_left rfl] at h
      exact h
    rw [hunit, one_mul]
  exact congrArg₂ (· + ·) h1 h2

/-- First isotypic subspace $V_0 = \mathbb{R} \times \{0\} \subset \mathbb{R} \times \mathbb{H}$. -/
def q8SubspaceReal : Submodule ℝ (WithLp 2 (ℝ × Quaternion ℝ)) where
  carrier := { p | p.ofLp.2 = 0 }
  zero_mem' := rfl
  add_mem' {a b} ha hb := by
    change a.ofLp.2 + b.ofLp.2 = 0
    rw [ha, hb, add_zero]
  smul_mem' r {a} ha := by
    change r • a.ofLp.2 = 0
    rw [ha, smul_zero]

/-- Second isotypic subspace
$V_1 = \{0\} \times \mathbb{H} \subset \mathbb{R} \times \mathbb{H}$. -/
def q8SubspaceQuat : Submodule ℝ (WithLp 2 (ℝ × Quaternion ℝ)) where
  carrier := { p | p.ofLp.1 = 0 }
  zero_mem' := rfl
  add_mem' {a b} ha hb := by
    change a.ofLp.1 + b.ofLp.1 = 0
    rw [ha, hb, add_zero]
  smul_mem' r {a} ha := by
    change r • a.ofLp.1 = 0
    rw [ha, smul_zero]

/-- Indexed family of the two isotypic subspaces $V_0 = \mathbb{R} \times \{0\}$ and
$V_1 = \{0\} \times \mathbb{H}$. -/
def q8Subspace : Fin 2 → Submodule ℝ (WithLp 2 (ℝ × Quaternion ℝ))
  | 0 => q8SubspaceReal
  | 1 => q8SubspaceQuat

lemma q8Subspace_invariant (i : Fin 2) : IsInvariantSubspace q8MixedRep (q8Subspace i) := by
  fin_cases i
  · intro g p
    change quatOfQ8 g * p.1.ofLp.2 = 0
    rw [p.2, mul_zero]
  · intro g p
    change signOfQ8 g * p.1.ofLp.1 = 0
    rw [p.2, mul_zero]

lemma q8Subspace_orthogonal (i j : Fin 2) (hij : i ≠ j)
    (x : WithLp 2 (ℝ × Quaternion ℝ)) (hx : x ∈ q8Subspace i)
    (y : WithLp 2 (ℝ × Quaternion ℝ)) (hy : y ∈ q8Subspace j) :
    ⟪x, y⟫_ℝ = 0 := by
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · rw [WithLp.prod_inner_apply]
    have hx2 : x.ofLp.2 = 0 := hx
    have hy1 : y.ofLp.1 = 0 := hy
    change ⟪x.ofLp.1, y.ofLp.1⟫_ℝ + ⟪x.ofLp.2, y.ofLp.2⟫_ℝ = 0
    rw [hx2, hy1]
    simp
  · rw [WithLp.prod_inner_apply]
    have hx1 : x.ofLp.1 = 0 := hx
    have hy2 : y.ofLp.2 = 0 := hy
    change ⟪x.ofLp.1, y.ofLp.1⟫_ℝ + ⟪x.ofLp.2, y.ofLp.2⟫_ℝ = 0
    rw [hx1, hy2]
    simp
  · exact absurd rfl hij

lemma q8Subspace_iSup_eq_top : iSup q8Subspace = ⊤ := by
  rw [eq_top_iff]
  intro p _
  have hp : p = WithLp.toLp 2 (p.ofLp.1, 0) + WithLp.toLp 2 (0, p.ofLp.2) := by
    apply WithLp.ofLp_injective 2
    refine Prod.ext (add_zero _).symm (zero_add _).symm
  have hm0 : WithLp.toLp 2 (p.ofLp.1, (0 : Quaternion ℝ)) ∈ q8Subspace 0 := rfl
  have hm1 : WithLp.toLp 2 ((0 : ℝ), p.ofLp.2) ∈ q8Subspace 1 := rfl
  rw [hp]
  exact (iSup q8Subspace).add_mem
    (Submodule.mem_iSup_of_mem (0 : Fin 2) hm0)
    (Submodule.mem_iSup_of_mem (1 : Fin 2) hm1)

/-- Isometric identification $V_0 \simeq_{\mathbb{R}} \mathrm{Mat}_{1 \times 1}(\mathbb{R})$. -/
def q8IsoReal : q8SubspaceReal ≃ₗᵢ[ℝ] DMatrix .real 1 1 where
  toFun p := DMatrix.ofFn fun _ _ ↦ p.1.ofLp.1
  invFun M := ⟨WithLp.toLp 2 (DMatrix.entry M 0 0, 0), rfl⟩
  left_inv p := by
    apply Subtype.ext
    apply WithLp.ofLp_injective 2
    exact Prod.ext rfl p.2.symm
  right_inv M := by
    refine DMatrix.ext fun i j ↦ ?_
    fin_cases i; fin_cases j; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' p := by
    have h1 : ‖DMatrix.ofFn (t := .real) (n := 1) (m := 1) fun _ _ ↦ p.1.ofLp.1‖ ^ 2 =
        p.1.ofLp.1 ^ 2 := by
      rw [DMatrix.norm_sq_eq_sum_rePart, Fin.sum_univ_one, Fin.sum_univ_one]
      change p.1.ofLp.1 * p.1.ofLp.1 = p.1.ofLp.1 ^ 2
      ring
    have h2 : ‖p‖ ^ 2 = p.1.ofLp.1 ^ 2 := by
      change ‖p.1‖ ^ 2 = p.1.ofLp.1 ^ 2
      rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
      have hp2 : p.1.ofLp.2 = 0 := p.2
      change ⟪p.1.ofLp.1, p.1.ofLp.1⟫_ℝ + ⟪p.1.ofLp.2, p.1.ofLp.2⟫_ℝ = p.1.ofLp.1 ^ 2
      rw [hp2, inner_zero_right, add_zero, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h1.trans h2.symm)

/-- Isometric identification $V_1 \simeq_{\mathbb{R}} \mathrm{Mat}_{1 \times 1}(\mathbb{H})$. -/
def q8IsoQuat : q8SubspaceQuat ≃ₗᵢ[ℝ] DMatrix .quat 1 1 where
  toFun p := DMatrix.ofFn fun _ _ ↦ p.1.ofLp.2
  invFun M := ⟨WithLp.toLp 2 (0, DMatrix.entry M 0 0), rfl⟩
  left_inv p := by
    apply Subtype.ext
    apply WithLp.ofLp_injective 2
    exact Prod.ext p.2.symm rfl
  right_inv M := by
    refine DMatrix.ext fun i j ↦ ?_
    fin_cases i; fin_cases j; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' p := by
    have h1 : ‖DMatrix.ofFn (t := .quat) (n := 1) (m := 1) fun _ _ ↦ p.1.ofLp.2‖ ^ 2 =
        ‖p.1.ofLp.2‖ ^ 2 := by
      rw [DMatrix.norm_sq_eq_sum_rePart, Fin.sum_univ_one, Fin.sum_univ_one,
        ← FrobeniusSchurType.inner_carrier_eq_rePart .quat, real_inner_self_eq_norm_sq]
      rfl
    have h2 : ‖p‖ ^ 2 = ‖p.1.ofLp.2‖ ^ 2 := by
      change ‖p.1‖ ^ 2 = ‖p.1.ofLp.2‖ ^ 2
      rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
      have hp1 : p.1.ofLp.1 = 0 := p.2
      change ⟪p.1.ofLp.1, p.1.ofLp.1⟫_ℝ + ⟪p.1.ofLp.2, p.1.ofLp.2⟫_ℝ = ‖p.1.ofLp.2‖ ^ 2
      rw [hp1, inner_zero_right, zero_add, real_inner_self_eq_norm_sq]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h1.trans h2.symm)

lemma q8Subspace_disjoint (i j : Fin 2) (hij : i ≠ j) :
    DisjointSubreps q8MixedRep (q8Subspace i) (q8Subspace j)
      (q8Subspace_invariant i) (q8Subspace_invariant j) := by
  have : FiniteDimensional ℝ (WithLp 2 (ℝ × Quaternion ℝ)) := inferInstance
  have : FiniteDimensional ℝ
      (subrep q8MixedRep q8SubspaceReal (q8Subspace_invariant 0)).asModule :=
    (subrep q8MixedRep q8SubspaceReal (q8Subspace_invariant 0)).asModuleEquiv.symm.finiteDimensional
  have : FiniteDimensional ℝ
      (subrep q8MixedRep q8SubspaceQuat (q8Subspace_invariant 1)).asModule :=
    (subrep q8MixedRep q8SubspaceQuat (q8Subspace_invariant 1)).asModuleEquiv.symm.finiteDimensional
  intro S₁ S₂ hS₁ hS₂ ⟨e⟩
  have hfin_real : Module.finrank ℝ q8SubspaceReal = 1 := by
    rw [LinearEquiv.finrank_eq q8IsoReal.toLinearEquiv, DMatrix.finrank_eq]; rfl
  have hfin_quat : Module.finrank ℝ q8SubspaceQuat = 4 := by
    rw [LinearEquiv.finrank_eq q8IsoQuat.toLinearEquiv, DMatrix.finrank_eq]; rfl
  have hS₁_top_real : ∀ S : Submodule (MonoidAlgebra ℝ (QuaternionGroup 2))
      (subrep q8MixedRep q8SubspaceReal (q8Subspace_invariant 0)).asModule,
      IsSimpleModule (MonoidAlgebra ℝ (QuaternionGroup 2)) S →
      Module.finrank ℝ S = 1 := by
    intro S hS
    have : Nontrivial (S.restrictScalars ℝ) :=
      IsSimpleModule.nontrivial (MonoidAlgebra ℝ (QuaternionGroup 2)) S
    have : FiniteDimensional ℝ (S.restrictScalars ℝ) :=
      FiniteDimensional.finiteDimensional_submodule (S.restrictScalars ℝ)
    have hpos : 0 < Module.finrank ℝ (S.restrictScalars ℝ) := Module.finrank_pos
    have hle : Module.finrank ℝ (S.restrictScalars ℝ) ≤ 1 := by
      calc Module.finrank ℝ (S.restrictScalars ℝ)
          ≤ Module.finrank ℝ
              (subrep q8MixedRep q8SubspaceReal (q8Subspace_invariant 0)).asModule :=
            Submodule.finrank_le (S.restrictScalars ℝ)
        _ = Module.finrank ℝ q8SubspaceReal :=
            LinearEquiv.finrank_eq
              (subrep q8MixedRep q8SubspaceReal (q8Subspace_invariant 0)).asModuleEquiv
        _ = 1 := hfin_real
    change Module.finrank ℝ (S.restrictScalars ℝ) = 1
    omega
  have hS_quat_four : ∀ S : Submodule (MonoidAlgebra ℝ (QuaternionGroup 2))
      (subrep q8MixedRep q8SubspaceQuat (q8Subspace_invariant 1)).asModule,
      IsSimpleModule (MonoidAlgebra ℝ (QuaternionGroup 2)) S →
      Module.finrank ℝ S = 4 := by
    intro S hS
    by_contra hne4
    have hnt : Nontrivial ↥S := IsSimpleModule.nontrivial (MonoidAlgebra ℝ (QuaternionGroup 2)) S
    have : Nontrivial (S.restrictScalars ℝ) := hnt
    have : FiniteDimensional ℝ (S.restrictScalars ℝ) :=
      FiniteDimensional.finiteDimensional_submodule (S.restrictScalars ℝ)
    have hpos : 0 < Module.finrank ℝ (S.restrictScalars ℝ) := Module.finrank_pos
    have hle4 : Module.finrank ℝ (S.restrictScalars ℝ) ≤ 4 := by
      calc Module.finrank ℝ (S.restrictScalars ℝ)
          ≤ Module.finrank ℝ
              (subrep q8MixedRep q8SubspaceQuat (q8Subspace_invariant 1)).asModule :=
            Submodule.finrank_le (S.restrictScalars ℝ)
        _ = Module.finrank ℝ q8SubspaceQuat :=
            LinearEquiv.finrank_eq
              (subrep q8MixedRep q8SubspaceQuat (q8Subspace_invariant 1)).asModuleEquiv
        _ = 4 := hfin_quat
    obtain ⟨v0, hv0_ne⟩ := @exists_ne ↥S hnt 0
    have hv0_val_ne : (v0.1.1 : WithLp 2 (ℝ × Quaternion ℝ)).ofLp.2 ≠ 0 := by
      intro h0
      apply hv0_ne
      apply Subtype.ext
      apply Subtype.ext
      apply WithLp.ofLp_injective 2
      exact Prod.ext v0.1.2 h0
    let w : Quaternion ℝ := (v0.1.1 : WithLp 2 (ℝ × Quaternion ℝ)).ofLp.2
    let pI : S := MonoidAlgebra.single (QuaternionGroup.a 1 : QuaternionGroup 2) (1 : ℝ) • v0
    let pJ : S := MonoidAlgebra.single (QuaternionGroup.xa 0 : QuaternionGroup 2) (1 : ℝ) • v0
    let pK : S := MonoidAlgebra.single (QuaternionGroup.xa 3 : QuaternionGroup 2) (1 : ℝ) • v0
    let φ : Quaternion ℝ →ₗ[ℝ] (S.restrictScalars ℝ) :=
      { toFun := fun q ↦ q.re • v0 + q.imI • pI + q.imJ • pJ + q.imK • pK
        map_add' := fun q₁ q₂ ↦ by
          change (q₁.re + q₂.re) • v0 + (q₁.imI + q₂.imI) • pI +
            (q₁.imJ + q₂.imJ) • pJ + (q₁.imK + q₂.imK) • pK = _
          simp only [add_smul]
          abel
        map_smul' := fun r q ↦ Subtype.ext <| by
          simp only [Submodule.coe_add]
          change (r * q.re) • v0.1 + (r * q.imI) • pI.1 +
            (r * q.imJ) • pJ.1 + (r * q.imK) • pK.1 =
            (RingHom.id ℝ r) • (q.re • v0.1 + q.imI • pI.1 + q.imJ • pJ.1 + q.imK • pK.1)
          simp only [mul_smul, smul_add, RingHom.id_apply] }
    have hsingle_act : ∀ g : QuaternionGroup 2,
        ((MonoidAlgebra.single g (1 : ℝ) • v0).1.1 : WithLp 2 (ℝ × Quaternion ℝ)).ofLp.2 =
          quatOfQ8 g * w := by
      intro g
      have hact : (subrep q8MixedRep q8SubspaceQuat (q8Subspace_invariant 1)).asModuleEquiv
          (MonoidAlgebra.single g (1 : ℝ) • v0.1) =
          (1 : ℝ) • (subrep q8MixedRep q8SubspaceQuat (q8Subspace_invariant 1)) g
            ((subrep q8MixedRep q8SubspaceQuat (q8Subspace_invariant 1)).asModuleEquiv v0.1) := by
        change Representation.asAlgebraHom
            (subrep q8MixedRep q8SubspaceQuat (q8Subspace_invariant 1))
            (MonoidAlgebra.single g (1 : ℝ))
            ((subrep q8MixedRep q8SubspaceQuat (q8Subspace_invariant 1)).asModuleEquiv v0.1) = _
        rw [Representation.asAlgebraHom_single]
        rfl
      have hact1 := congrArg (fun x ↦ (x.1 : WithLp 2 (ℝ × Quaternion ℝ)).ofLp.2) hact
      change ((MonoidAlgebra.single g (1 : ℝ) • v0).1.1 : WithLp 2 (ℝ × Quaternion ℝ)).ofLp.2 =
        (1 : ℝ) • (quatOfQ8 g * w) at hact1
      rwa [one_smul] at hact1
    have hφ_val : ∀ q : Quaternion ℝ,
        ((φ q).1.1 : WithLp 2 (ℝ × Quaternion ℝ)).ofLp.2 = q * w := by
      intro q
      have hpI : (pI.1.1 : WithLp 2 (ℝ × Quaternion ℝ)).ofLp.2 = quatUnitI * w :=
        hsingle_act (.a 1)
      have hpJ : (pJ.1.1 : WithLp 2 (ℝ × Quaternion ℝ)).ofLp.2 = quatUnitJ * w := by
        have hj_eq : quatOfQ8 (QuaternionGroup.xa 0) = quatUnitJ := mul_one quatUnitJ
        rw [← hj_eq]
        exact hsingle_act (.xa 0)
      have hpK : (pK.1.1 : WithLp 2 (ℝ × Quaternion ℝ)).ofLp.2 =
          (⟨0, 0, 0, 1⟩ : Quaternion ℝ) * w := by
        have hk_eq : quatOfQ8 (QuaternionGroup.xa 3) = (⟨0, 0, 0, 1⟩ : Quaternion ℝ) := by
          ext <;> simp [quatOfQ8, quatPowI, quatUnitI, quatUnitJ]
        rw [← hk_eq]
        exact hsingle_act (.xa 3)
      change (q.re • v0.1.1 + q.imI • pI.1.1 + q.imJ • pJ.1.1 + q.imK • pK.1.1).ofLp.2 = q * w
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Prod.snd_add, Prod.smul_snd, hpI, hpJ, hpK]
      have hq_decomp : q =
          algebraMap ℝ (Quaternion ℝ) q.re +
          algebraMap ℝ (Quaternion ℝ) q.imI * quatUnitI +
          algebraMap ℝ (Quaternion ℝ) q.imJ * quatUnitJ +
          algebraMap ℝ (Quaternion ℝ) q.imK * ⟨0, 0, 0, 1⟩ := by
        ext <;> simp [quatUnitI, quatUnitJ]
      conv_rhs => rw [hq_decomp]
      simp only [add_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, w]
    have hφ_inj : Function.Injective φ := by
      rw [injective_iff_map_eq_zero]
      intro q hq
      have h0 := hφ_val q
      rw [hq] at h0
      simp only [ZeroMemClass.coe_zero] at h0
      exact (mul_eq_zero.mp h0.symm).resolve_right hv0_val_ne
    have hge4 : 4 ≤ Module.finrank ℝ (S.restrictScalars ℝ) := by
      calc 4 = Module.finrank ℝ (Quaternion ℝ) := Quaternion.finrank_eq_four.symm
        _ ≤ Module.finrank ℝ (S.restrictScalars ℝ) := by
          rw [(LinearEquiv.ofInjective φ hφ_inj).finrank_eq]
          exact Submodule.finrank_le _
    exact hne4 (by change Module.finrank ℝ (S.restrictScalars ℝ) = 4; omega)
  have hi_cases : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  have hj_cases : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  rcases hi_cases with rfl | rfl <;> rcases hj_cases with rfl | rfl
  · exact absurd rfl hij
  · have hfin_eq : Module.finrank ℝ S₁ = Module.finrank ℝ S₂ :=
      LinearEquiv.finrank_eq (e.restrictScalars ℝ)
    have h1 := hS₁_top_real S₁ hS₁
    have h4 := hS_quat_four S₂ hS₂
    exact absurd (h1.symm.trans (hfin_eq.trans h4)) (by decide)
  · have hfin_eq : Module.finrank ℝ S₁ = Module.finrank ℝ S₂ :=
      LinearEquiv.finrank_eq (e.restrictScalars ℝ)
    have h4 := hS_quat_four S₁ hS₁
    have h1 := hS₁_top_real S₂ hS₂
    exact absurd (h4.symm.trans (hfin_eq.trans h1)) (by decide)
  · exact absurd rfl hij

/-- Complete instantiation of `IsotypicComponentModel` on the 5-dimensional mixed-type
$Q_8$-representation $V = \mathbb{R} \times \mathbb{H}$ ($D_0 = \mathbb{R}$, $D_1 = \mathbb{H}$). -/
def q8MixedModel : IsotypicComponentModel (ι := Fin 2) q8MixedRep where
  subspace := q8Subspace
  invariant := q8Subspace_invariant
  orthogonal := q8Subspace_orthogonal
  iSup_eq_top := q8Subspace_iSup_eq_top
  disjoint := q8Subspace_disjoint
  fsType
    | 0 => .real
    | 1 => .quat
  irredDim _ := 1
  mult _ := 1
  irredDim_pos _ := Nat.one_pos
  mult_pos _ := Nat.one_pos
  mult_le_irredDim _ := le_rfl
  rep
    | 0 => q8RealMatrixRep
    | 1 => q8QuatMatrixRep
  rep_isDUnitary
    | 0, g => q8RealMatrixRep_isDUnitary g
    | 1, g => q8QuatMatrixRep_isDUnitary g
  rep_end
    | 0, f, hf => q8RealMatrixRep_end f hf
    | 1, f, hf => q8QuatMatrixRep_end f hf
  rep_no_trivial
    | 0, v, hv => q8RealMatrixRep_no_trivial v hv
    | 1, v, hv => q8QuatMatrixRep_no_trivial v hv
  iso
    | 0 => q8IsoReal
    | 1 => q8IsoQuat
  iso_equivariant
    | 0, g, p => by
      refine DMatrix.ext fun i j ↦ ?_
      rw [Fin.eq_zero i, Fin.eq_zero j]
      exact (sum_fin_one fun k ↦ q8RealMatrixRep g 0 k * p.1.ofLp.1).symm
    | 1, g, p => by
      refine DMatrix.ext fun i j ↦ ?_
      rw [Fin.eq_zero i, Fin.eq_zero j]
      exact (sum_fin_one fun k ↦ q8QuatMatrixRep g 0 k * p.1.ofLp.2).symm

/-- **Concrete mixed-type witness**: in $V = \mathbb{R} \times \mathbb{H} \cong \mathbb{R}^5$,
the dimension-weighted vector $v = (\sqrt{1/5}, \sqrt{4/5} \cdot 1_{\mathbb{H}}) \in S^4$
generates an 8-point $Q_8$-orbit that forms a spherical 2-design. -/
theorem q8Mixed_twoDesign_witness :
    let v : WithLp 2 (ℝ × Quaternion ℝ) :=
      WithLp.toLp 2 (Real.sqrt (1 / 5), Real.sqrt (4 / 5) • (1 : Quaternion ℝ))
    ‖v‖ = 1 ∧ IsOrbitTwoDesign q8MixedRep v := by
  intro v
  have hfin_V : Module.finrank ℝ (WithLp 2 (ℝ × Quaternion ℝ)) = 5 := by
    rw [LinearEquiv.finrank_eq (WithLp.linearEquiv 2 ℝ (ℝ × Quaternion ℝ)),
      Module.finrank_prod, Module.finrank_self, Quaternion.finrank_eq_four]
  have hfin_0 : Module.finrank ℝ q8SubspaceReal = 1 := by
    rw [LinearEquiv.finrank_eq q8IsoReal.toLinearEquiv, DMatrix.finrank_eq]; rfl
  have hfin_1 : Module.finrank ℝ q8SubspaceQuat = 4 := by
    rw [LinearEquiv.finrank_eq q8IsoQuat.toLinearEquiv, DMatrix.finrank_eq]; rfl
  have hnorm : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
      change ⟪v.ofLp.1, v.ofLp.1⟫_ℝ + ⟪v.ofLp.2, v.ofLp.2⟫_ℝ = 1
      simp only [v, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 5),
        norm_smul, norm_one, mul_one, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 4 / 5)]
      norm_num
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg v])
  refine ⟨hnorm, ?_⟩
  rw [main_classification_twoDesign q8MixedRep q8MixedRep_isOrthogonal q8MixedModel v hnorm]
  let M : ∀ i : Fin 2, DMatrix (q8MixedModel.fsType i)
      (q8MixedModel.irredDim i) (q8MixedModel.mult i)
    | 0 => DMatrix.ofFn fun _ _ ↦ (1 : ℝ)
    | 1 => DMatrix.ofFn fun _ _ ↦ (1 : Quaternion ℝ)
  refine ⟨M, ?_, ?_, ?_⟩
  · intro i
    have hi_cases : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi_cases with rfl | rfl
    · refine Matrix.ext fun a b ↦ ?_
      rw [Fin.eq_zero a, Fin.eq_zero b]
      change ∑ k : Fin 1, (1 : ℝ) * (1 : ℝ) = ((1 : ℕ) : ℝ)⁻¹ * 1
      rw [sum_fin_one]
      norm_num
    · refine Matrix.ext fun a b ↦ ?_
      rw [Fin.eq_zero a, Fin.eq_zero b]
      change ∑ k : Fin 1, star (1 : Quaternion ℝ) * (1 : Quaternion ℝ) =
        ((1 : ℕ) : ℝ)⁻¹ • (1 : Quaternion ℝ)
      rw [sum_fin_one]
      simp
  · intro i
    have hi_cases : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi_cases with rfl | rfl
    · dsimp only [q8MixedModel, q8Subspace, q8IsoReal]
      refine DMatrix.ext fun a b ↦ ?_
      rw [Fin.eq_zero a, Fin.eq_zero b]
      have hproj : (q8SubspaceReal.orthogonalProjectionOnto v :
          WithLp 2 (ℝ × Quaternion ℝ)) = WithLp.toLp 2 (Real.sqrt (1 / 5), 0) := by
        have hmem : WithLp.toLp 2 (Real.sqrt (1 / 5), (0 : Quaternion ℝ)) ∈
            q8SubspaceReal := rfl
        refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem fun u hu ↦ ?_
        rw [WithLp.prod_inner_apply]
        have hu2 : u.ofLp.2 = 0 := hu
        change ⟪v.ofLp.1 - Real.sqrt (1 / 5), u.ofLp.1⟫_ℝ +
          ⟪v.ofLp.2 - 0, u.ofLp.2⟫_ℝ = 0
        rw [hu2]
        simp [v]
      have hval : (q8SubspaceReal.orthogonalProjectionOnto v).1.ofLp.1 =
          Real.sqrt (1 / 5) := congrArg (fun x ↦ x.ofLp.1) hproj
      change (q8SubspaceReal.orthogonalProjectionOnto v).1.ofLp.1 =
        Real.sqrt ((Module.finrank ℝ q8SubspaceReal : ℝ) /
          (Module.finrank ℝ (WithLp 2 (ℝ × Quaternion ℝ)) : ℝ)) * 1
      rw [hval, hfin_0, hfin_V]
      norm_num
    · dsimp only [q8MixedModel, q8Subspace, q8IsoQuat]
      refine DMatrix.ext fun a b ↦ ?_
      rw [Fin.eq_zero a, Fin.eq_zero b]
      have hproj : (q8SubspaceQuat.orthogonalProjectionOnto v :
          WithLp 2 (ℝ × Quaternion ℝ)) =
          WithLp.toLp 2 (0, Real.sqrt (4 / 5) • (1 : Quaternion ℝ)) := by
        have hmem : WithLp.toLp 2 ((0 : ℝ), Real.sqrt (4 / 5) • (1 : Quaternion ℝ)) ∈
            q8SubspaceQuat := rfl
        refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem fun u hu ↦ ?_
        rw [WithLp.prod_inner_apply]
        have hu1 : u.ofLp.1 = 0 := hu
        change ⟪v.ofLp.1 - 0, u.ofLp.1⟫_ℝ +
          ⟪v.ofLp.2 - Real.sqrt (4 / 5) • (1 : Quaternion ℝ), u.ofLp.2⟫_ℝ = 0
        rw [hu1]
        simp [v]
      have hval : (q8SubspaceQuat.orthogonalProjectionOnto v).1.ofLp.2 =
          Real.sqrt (4 / 5) • (1 : Quaternion ℝ) := congrArg (fun x ↦ x.ofLp.2) hproj
      change (q8SubspaceQuat.orthogonalProjectionOnto v).1.ofLp.2 =
        Real.sqrt ((Module.finrank ℝ q8SubspaceQuat : ℝ) /
          (Module.finrank ℝ (WithLp 2 (ℝ × Quaternion ℝ)) : ℝ)) • (1 : Quaternion ℝ)
      rw [hval, hfin_1, hfin_V]
      norm_num
  · rw [Fin.sum_univ_two]
    change v =
      Real.sqrt ((Module.finrank ℝ q8SubspaceReal : ℝ) /
        (Module.finrank ℝ (WithLp 2 (ℝ × Quaternion ℝ)) : ℝ)) •
        (q8IsoReal.symm (M 0) : WithLp 2 (ℝ × Quaternion ℝ)) +
      Real.sqrt ((Module.finrank ℝ q8SubspaceQuat : ℝ) /
        (Module.finrank ℝ (WithLp 2 (ℝ × Quaternion ℝ)) : ℝ)) •
        (q8IsoQuat.symm (M 1) : WithLp 2 (ℝ × Quaternion ℝ))
    rw [hfin_0, hfin_1, hfin_V]
    simp only [Nat.cast_one, Nat.cast_ofNat]
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ ?_
    · change Real.sqrt (1 / 5) = Real.sqrt (1 / 5) * 1 + Real.sqrt (4 / 5) * 0
      ring
    · change Real.sqrt (4 / 5) • (1 : Quaternion ℝ) =
        Real.sqrt (1 / 5) • (0 : Quaternion ℝ) + Real.sqrt (4 / 5) • (1 : Quaternion ℝ)
      simp

/-- Non-triviality check: the unscaled unit vector
$(1, 0) \in S^4 \subset \mathbb{R} \times \mathbb{H}$ is a spherical 1-design orbit under $Q_8$,
but fails the spherical 2-design condition. -/
theorem q8Mixed_unscaled_not_twoDesign :
    let v : WithLp 2 (ℝ × Quaternion ℝ) := WithLp.toLp 2 (1, 0)
    ‖v‖ = 1 ∧ IsOrbitOneDesign q8MixedRep v ∧ ¬ IsOrbitTwoDesign q8MixedRep v := by
  intro v
  have hnorm : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
      change ⟪v.ofLp.1, v.ofLp.1⟫_ℝ + ⟪v.ofLp.2, v.ofLp.2⟫_ℝ = 1
      simp [v]
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg v])
  refine ⟨hnorm, ?_, ?_⟩
  · rw [isOrbitOneDesign_iff]
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ ?_
    · have hsum : (∑ g : QuaternionGroup 2, q8MixedRep g v).ofLp.1 =
          ∑ g : QuaternionGroup 2, signOfQ8 g := by
        have h : ∀ s : Finset (QuaternionGroup 2),
            (∑ g ∈ s, q8MixedRep g v).ofLp.1 = ∑ g ∈ s, signOfQ8 g := by
          classical
          intro s
          induction s using Finset.induction_on with
          | empty => rfl
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, WithLp.ofLp_add, Prod.fst_add, ih]
            change signOfQ8 a * 1 + _ = _
            rw [mul_one]
        exact h Finset.univ
      rw [hsum]
      have h0 : (∑ g : QuaternionGroup 2, signOfQ8 g) = 0 := by
        have hinv :
            (∑ g : QuaternionGroup 2, signOfQ8 (QuaternionGroup.xa 0 * g)) =
              ∑ g : QuaternionGroup 2, signOfQ8 g :=
          Fintype.sum_bijective (fun g ↦ QuaternionGroup.xa 0 * g)
            (Group.mulLeft_bijective (QuaternionGroup.xa 0)) _ _ fun _ ↦ rfl
        have hneg : ∀ g : QuaternionGroup 2,
            signOfQ8 (QuaternionGroup.xa 0 * g) = -signOfQ8 g := fun g ↦ by
          rw [map_mul]; change -1 * signOfQ8 g = -signOfQ8 g; ring
        simp_rw [hneg, Finset.sum_neg_distrib] at hinv
        linarith
      exact h0
    · have h : ∀ s : Finset (QuaternionGroup 2),
          (∑ g ∈ s, q8MixedRep g v).ofLp.2 = 0 := by
        classical
        intro s
        induction s using Finset.induction_on with
        | empty => rfl
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, WithLp.ofLp_add, Prod.snd_add, ih, add_zero]
          change quatOfQ8 a * 0 = 0
          exact mul_zero _
      exact h Finset.univ
  · intro h2
    have hsq := norm_sq_orthogonalProjection_of_isOrbitTwoDesign q8MixedRep q8MixedRep_isOrthogonal
      q8SubspaceQuat (q8Subspace_invariant 1) hnorm h2
    have hproj0 :
        (q8SubspaceQuat.orthogonalProjectionOnto v : WithLp 2 (ℝ × Quaternion ℝ)) = 0 := by
      refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (zero_mem _) fun u hu ↦ ?_
      rw [WithLp.prod_inner_apply]
      have hu1 : u.ofLp.1 = 0 := hu
      change ⟪v.ofLp.1 - 0, u.ofLp.1⟫_ℝ + ⟪v.ofLp.2 - 0, u.ofLp.2⟫_ℝ = 0
      rw [hu1]
      simp [v]
    rw [hproj0] at hsq
    have hfin_quat : Module.finrank ℝ q8SubspaceQuat = 4 := by
      rw [LinearEquiv.finrank_eq q8IsoQuat.toLinearEquiv, DMatrix.finrank_eq]; rfl
    have hfin_V : Module.finrank ℝ (WithLp 2 (ℝ × Quaternion ℝ)) = 5 := by
      rw [LinearEquiv.finrank_eq (WithLp.linearEquiv 2 ℝ (ℝ × Quaternion ℝ)),
        Module.finrank_prod, Module.finrank_self, Quaternion.finrank_eq_four]
    rw [hfin_quat, hfin_V] at hsq
    norm_num at hsq

end Papers.arxiv_2508_12580

end
