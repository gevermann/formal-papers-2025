module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André Pedroso Kowacs, "Global
   hypoellipticity of systems of Fourier multipliers on compact Lie groups", arXiv:2505.16958,
   https://arxiv.org/abs/2505.16958. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_16958.GlobalHypoellipticity
public import Papers.arxiv_2505_16958.TorusModel

/-!
# Fourier Multiplier Systems on the $r$-Torus $\mathbb{T}^r$ (Section 3 Corollaries)

This module specializes the compact Lie group global hypoellipticity framework of
`GlobalHypoellipticity` to the $r$-torus $\mathbb{T}^r = (\mathbb{S}^1)^r$ (`Torus r`):

1. **Bracket equivalence on $\widehat{\mathbb{T}^r} \simeq \mathbb{Z}^r$**: identifies the
   quadratic Casimir / Laplace–Beltrami eigenvalue of `(torusDualEquiv r ξ).model` with that of
   `torusCharModel r ξ`, computes the coordinate-basis Casimir value $\sum_{a=1}^r \xi_a^2$, and
   establishes two-sided polynomial equivalence between `japaneseBracket (torusDualEquiv r ξ)` and
   `torusBracket ξ` for all real exponents $s \in \mathbb{R}$.
2. **Scalar torus symbol `torusSymbol`**: extracts the scalar Fourier multiplier symbol
   $D_0(\xi) \in \mathbb{C}$ (`main.tex:628`), proves $1 \times 1$ singular-value and operator-norm
   identities, reduces block-matrix smallest singular values to scalar matrix smallest singular
   values, evaluates `torusSymbol` on standard operators and coordinate derivations
   (`torusPartial`), and proves symbol multiplicativity under composition.
3. **Corollary 3.4 (`coro_torus_systems`, `main.tex:619–629`)**: necessary and sufficient
   smallest-singular-value condition for $m \times n$ ($n \ge 1$) systems on $\mathbb{T}^r$.
4. **Corollary 3.7 (`coro_torus_det_sufficient`, `main.tex:745–755`)**: determinant lower-bound
   sufficiency for square $m \times m$ systems on $\mathbb{T}^r$.
5. **Corollary 3.9 (`coro_toro_diag`, `\label{coro_toro_diag}`, `main.tex:879–891`)**: strict
   row/column diagonal dominance (`IsTorusDiagDominant`, `\label{diag_dom}`) and sufficiency of
   diagonal dominance / strict order gaps for $m \times m$ systems on $\mathbb{T}^r$. (Example 3.2
   and concrete non-diagonal $\mathbb{T}^2$ witness systems live in `TorusExamples`.)
6. **Overdetermined ($n = 1$) torus characterization (`coro_torus_overdetSystem_iff`,
   `main.tex:1000–1012`)**: exact Euclidean norm formula $\sqrt{\sum_j |P_j(\xi)|^2}$ and
   equivalence with $\max_j |P_j(\xi)| \ge C \langle\xi\rangle^k$.

## Main declarations

* `Papers.«arxiv-2505.16958».laplaceEigenvalue_torusDualEquiv`,
  `Papers.«arxiv-2505.16958».exists_japaneseBracket_torusDualEquiv_equiv`,
  `Papers.«arxiv-2505.16958».exists_rpow_japaneseBracket_torusDualEquiv_equiv`.
* `Papers.«arxiv-2505.16958».torusSymbol`,
  `Papers.«arxiv-2505.16958».torusPartial`,
  `Papers.«arxiv-2505.16958».minSingularValue_scalarOpMatrixSymbol_torus`,
  `Papers.«arxiv-2505.16958».l2OpNorm_scalarOpMatrixSymbol_torus`,
  `Papers.«arxiv-2505.16958».minSingularValue_blockMatrix_torus`.
* `Papers.«arxiv-2505.16958».coro_torus_systems`,
  `Papers.«arxiv-2505.16958».HasTorusSymbolOrder`,
  `Papers.«arxiv-2505.16958».coro_torus_det_sufficient`.
* `Papers.«arxiv-2505.16958».IsTorusDiagDominant`,
  `Papers.«arxiv-2505.16958».exists_isTorusDiagDominant_of_order_gap`,
  `Papers.«arxiv-2505.16958».coro_toro_diag`.
* `Papers.«arxiv-2505.16958».minSingularValue_torus_overdetSystem`,
  `Papers.«arxiv-2505.16958».coro_torus_overdetSystem_iff`.

## Source correspondence

* `main.tex`, Section 3 (lines 619–629, 745–755, 879–891, and
  1000–1012).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2505_16958

open Filter Finset Function Manifold MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace Matrix NNReal Matrix.Norms.Frobenius
  TauCeti.ManifoldWeakWhitney

/-! ### 1. Casimir Eigenvalues and Japanese Bracket Equivalence on $\mathbb{T}^r$ -/

section TorusBracketEquiv

/-- Coordinate basis of left-invariant derivations on `Torus r`. -/
noncomputable def torusLieBasis (r : ℕ) :
    Module.Basis (Fin r) ℝ (LeftInvariantDerivation 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) (Torus r)) :=
  let _ : BoundarylessManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) (Torus r) :=
    ContMDiffMul.boundarylessManifold
  (torusTangentBasis r).map
    (leftInvariantDerivationEquivGroupLieAlgebra
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin r))) (G := Torus r)
      BoundarylessManifold.isInteriorPoint).symm

private noncomputable def torusCharSmooth (r : ℕ) (ξ : Fin r → ℤ) :
    SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r) :=
  ⟨torusChar r ξ, contMDiff_torusChar r ξ⟩

private lemma lieDerivC_torusLieBasis_torusChar_one (r : ℕ) (ξ : Fin r → ℤ) (a : Fin r) :
    lieDerivC (torusLieBasis r a) (torusCharSmooth r ξ) 1 = Complex.I * (ξ a : ℂ) := by
  have hX_eq : torusLieBasis r a =
      tangentToLeftInvariantDerivation (torusTangentBasis r a) := by
    simp [torusLieBasis, leftInvariantDerivationEquivGroupLieAlgebra_symm_apply]
  rw [lieDerivC_def, hX_eq]
  erw [tangentToLeftInvariantDerivation_apply, tangentToLeftInvariantDerivation_apply]
  rw [mulInvariantVectorField_one]
  have hmd : MDifferentiableAt (𝓡 r) 𝓘(ℝ, ℂ) (torusChar r ξ) 1 :=
    (contMDiff_torusChar r ξ (m := ∞) 1).mdifferentiableAt (by simp)
  have hre_mf :=
    (Complex.reCLM.hasFDerivAt.hasMFDerivAt.comp (1 : Torus r) hmd.hasMFDerivAt).mfderiv
  have him_mf :=
    (Complex.imCLM.hasFDerivAt.hasMFDerivAt.comp (1 : Torus r) hmd.hasMFDerivAt).mfderiv
  have hmf : NormedSpace.fromTangentSpace (torusChar r ξ 1)
      (mfderiv (𝓡 r) 𝓘(ℝ, ℂ) (torusChar r ξ) 1 (torusTangentVec r a)) =
      Complex.I * (ξ a : ℂ) := by
    have h0 := mfderiv_torusChar_leftMul_torusTangentVec r ξ 1 a
    have hid : ((1 : Torus r) * ·) = id := funext one_mul
    have h_id : mfderiv (𝓡 r) (𝓡 r) ((1 : Torus r) * ·) 1 (torusTangentVec r a) =
        torusTangentVec r a := by
      convert congrArg (fun L : TangentSpace (𝓡 r) 1 →L[ℝ] TangentSpace (𝓡 r) 1 ↦
          L (torusTangentVec r a))
        (by rw [hid, mfderiv_id] :
          mfderiv (𝓡 r) (𝓡 r) ((1 : Torus r) * ·) 1 =
            ContinuousLinearMap.id ℝ (TangentSpace (𝓡 r) 1))
      rfl
    erw [h_id] at h0
    rw [h0, torusChar_one, mul_one]
  change (NormedSpace.fromTangentSpace ((torusChar r ξ 1).re)
      (mfderiv (𝓡 r) 𝓘(ℝ, ℝ) (Complex.reCLM ∘ torusChar r ξ) 1
        (torusTangentBasis r a)) : ℂ) +
    Complex.I * (NormedSpace.fromTangentSpace ((torusChar r ξ 1).im)
      (mfderiv (𝓡 r) 𝓘(ℝ, ℝ) (Complex.imCLM ∘ torusChar r ξ) 1
        (torusTangentBasis r a)) : ℂ) =
    Complex.I * (ξ a : ℂ)
  rw [hre_mf, him_mf, torusTangentBasis_apply]
  change ((NormedSpace.fromTangentSpace (torusChar r ξ 1)
      (mfderiv (𝓡 r) 𝓘(ℝ, ℂ) (torusChar r ξ) 1 (torusTangentVec r a))).re : ℂ) +
    Complex.I * ((NormedSpace.fromTangentSpace (torusChar r ξ 1)
      (mfderiv (𝓡 r) 𝓘(ℝ, ℂ) (torusChar r ξ) 1 (torusTangentVec r a))).im : ℂ) =
    Complex.I * (ξ a : ℂ)
  rw [mul_comm Complex.I, Complex.re_add_im]
  exact hmf

private lemma infinitesimalRep_torusCharModel_torusLieBasis (r : ℕ) (ξ : Fin r → ℤ) (a : Fin r)
    (v : EuclideanSpace ℂ (Fin (torusCharModel r ξ).dim)) :
    infinitesimalRep (E := EuclideanSpace ℝ (Fin r)) (torusCharModel r ξ) (torusLieBasis r a) v =
      (Complex.I * (ξ a : ℂ)) • v := by
  have : T2Space (Torus r) := (𝓘(ℝ, EuclideanSpace ℝ (Fin r))).t2Space_of_lieGroup ∞
  have : BoundarylessManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) (Torus r) :=
    ContMDiffMul.boundarylessManifold
  let evalV :
      (EuclideanSpace ℂ (Fin (torusCharModel r ξ).dim) →L[ℂ]
        EuclideanSpace ℂ (Fin (torusCharModel r ξ).dim)) →L[ℝ]
      EuclideanSpace ℂ (Fin (torusCharModel r ξ).dim) :=
    (ContinuousLinearMap.apply ℂ _ v).restrictScalars ℝ
  have hd_op := hasDerivAt_rep_lieExp_smul_zero
    (E := EuclideanSpace ℝ (Fin r)) (torusCharModel r ξ) (torusLieBasis r a)
  have hd_v := evalV.hasFDerivAt.comp_hasDerivAt 0 hd_op
  have hcurve : (evalV ∘ fun t : ℝ ↦ (torusCharModel r ξ).rep (lieExp (t • torusLieBasis r a))) =
      fun t : ℝ ↦ torusChar r ξ (lieExp (t • torusLieBasis r a)) • v := by
    funext t; change (torusCharModel r ξ).rep (lieExp (t • torusLieBasis r a)) v = _
    rw [torusCharModel_rep_apply]
  rw [hcurve] at hd_v
  let smulV : ℂ →L[ℝ] EuclideanSpace ℂ (Fin (torusCharModel r ξ).dim) :=
    ((ContinuousLinearMap.lsmul ℂ ℂ).flip v).restrictScalars ℝ
  have hchar_deriv : HasDerivAt (fun t : ℝ ↦ torusChar r ξ (lieExp (t • torusLieBasis r a)))
      (Complex.I * (ξ a : ℂ)) 0 := by
    have hlie := hasDerivAt_lieDerivC_mul_lieExp_smul
      (torusLieBasis r a) (torusCharSmooth r ξ) 1 0
    simp only [zero_smul, lieExp_zero, mul_one, one_mul] at hlie
    rwa [lieDerivC_torusLieBasis_torusChar_one r ξ a] at hlie
  have hd_smul := smulV.hasFDerivAt.comp_hasDerivAt 0 hchar_deriv
  exact hd_v.unique hd_smul

private lemma casimirValueOfBasis_torusCharModel (r : ℕ) (ξ : Fin r → ℤ) :
    casimirValueOfBasis (E := EuclideanSpace ℝ (Fin r)) (torusCharModel r ξ) (torusLieBasis r) =
      ∑ a : Fin r, (ξ a : ℝ) ^ 2 := by
  rw [casimirValueOfBasis_def]
  have hinv : ((torusCharModel r ξ).dim : ℝ)⁻¹ = 1 := by
    rw [torusCharModel_dim, Nat.cast_one, inv_one]
  rw [hinv, one_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  let i₀ : Fin (torusCharModel r ξ).dim := ⟨0, (torusCharModel r ξ).dim_pos⟩
  rw [Finset.sum_eq_single i₀]
  · set b0 := (torusCharModel r ξ).basis i₀
    have hb0 : ‖b0‖ = 1 := (torusCharModel r ξ).basis.orthonormal.1 i₀
    rw [infinitesimalRep_torusCharModel_torusLieBasis, norm_smul, hb0, mul_one,
      norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, sq_abs]
  · intro j _ hj; exfalso; apply hj; ext
    have h1 := j.isLt; have h2 := torusCharModel_dim r ξ; dsimp [i₀]; omega
  · intro hi; exact absurd (Finset.mem_univ i₀) hi

private lemma casimirValueOfBasis_torusDualEquiv {r : ℕ} (ξ : Fin r → ℤ)
    {ι : Type*} [Fintype ι]
    (Y : ι → LeftInvariantDerivation 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) (Torus r)) :
    casimirValueOfBasis (E := EuclideanSpace ℝ (Fin r)) (torusDualEquiv r ξ).model Y =
      casimirValueOfBasis (E := EuclideanSpace ℝ (Fin r)) (torusCharModel r ξ) Y := by
  have : T2Space (Torus r) := (𝓘(ℝ, EuclideanSpace ℝ (Fin r))).t2Space_of_lieGroup ∞
  let m₁ := torusCharModel r ξ
  let m₂ := (torusDualEquiv r ξ).model
  let eIdx : Fin m₁.dim ≃ Fin m₂.dim :=
    finCongr (by rw [torusCharModel_dim, dim_torusDualEquiv])
  let U : EuclideanSpace ℂ (Fin m₁.dim) ≃L[ℂ] EuclideanSpace ℂ (Fin m₂.dim) :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ eIdx).toContinuousLinearEquiv
  have hrep : ∀ z : Torus r,
      m₂.rep z = U.toContinuousLinearMap ∘L m₁.rep z ∘L U.symm.toContinuousLinearMap := by
    intro z; apply ContinuousLinearMap.ext; intro v
    simp [m₁, m₂, rep_torusDualEquiv_eq_smul_id, torusCharModel_rep_apply]
  have hinf : ∀ k : ι, infinitesimalRep (E := EuclideanSpace ℝ (Fin r)) m₂ (Y k) =
      U.toContinuousLinearMap ∘L infinitesimalRep (E := EuclideanSpace ℝ (Fin r)) m₁ (Y k) ∘L
        U.symm.toContinuousLinearMap := fun k ↦ by
    let Φ : (EuclideanSpace ℂ (Fin m₁.dim) →L[ℂ] EuclideanSpace ℂ (Fin m₁.dim)) →L[ℝ]
        (EuclideanSpace ℂ (Fin m₂.dim) →L[ℂ] EuclideanSpace ℂ (Fin m₂.dim)) :=
      ((ContinuousLinearMap.compL ℂ _ _ _ U.toContinuousLinearMap).comp
        ((ContinuousLinearMap.compL ℂ _ _ _).flip U.symm.toContinuousLinearMap)).restrictScalars ℝ
    have hd1 := hasDerivAt_rep_lieExp_smul_zero (E := EuclideanSpace ℝ (Fin r)) m₁ (Y k)
    have hd2 := hasDerivAt_rep_lieExp_smul_zero (E := EuclideanSpace ℝ (Fin r)) m₂ (Y k)
    have hΦ := Φ.hasFDerivAt.comp_hasDerivAt 0 hd1
    have hfun : (Φ ∘ fun t : ℝ ↦ m₁.rep (lieExp (t • Y k))) =
        fun t : ℝ ↦ m₂.rep (lieExp (t • Y k)) := funext fun t ↦ (hrep _).symm
    rw [hfun] at hΦ
    exact hd2.unique hΦ
  have hcas_eq : casimirOpOfBasis (E := EuclideanSpace ℝ (Fin r)) m₂ Y =
      U.toContinuousLinearMap ∘L casimirOpOfBasis (E := EuclideanSpace ℝ (Fin r)) m₁ Y ∘L
        U.symm.toContinuousLinearMap := by
    rw [casimirOpOfBasis_eq_neg_sum_sq, casimirOpOfBasis_eq_neg_sum_sq]
    apply ContinuousLinearMap.ext; intro v
    simp only [neg_apply, sum_apply, ContinuousLinearMap.comp_apply, map_neg, map_sum, hinf]
    congr 1
  have htr_val : ∀ (m : TauCeti.IrrepModel ℂ (Torus r)),
      ((casimirValueOfBasis (E := EuclideanSpace ℝ (Fin r)) m Y : ℝ) : ℂ) =
        (m.dim : ℂ)⁻¹ * LinearMap.trace ℂ (EuclideanSpace ℂ (Fin m.dim))
          (casimirOpOfBasis (E := EuclideanSpace ℝ (Fin r)) m Y).toLinearMap := fun m ↦ by
    have htr : LinearMap.trace ℂ (EuclideanSpace ℂ (Fin m.dim))
        (casimirOpOfBasis (E := EuclideanSpace ℝ (Fin r)) m Y).toLinearMap =
        ∑ i : Fin m.dim,
          ⟪m.basis i, casimirOpOfBasis (E := EuclideanSpace ℝ (Fin r)) m Y (m.basis i)⟫_ℂ :=
      (LinearMap.trace_eq_matrix_trace ℂ m.basis.toBasis _).trans <| by
        simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
          OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
          OrthonormalBasis.repr_apply_apply, ContinuousLinearMap.coe_coe]
    rw [htr]
    simp only [casimirOpOfBasis_def, sum_apply, ContinuousLinearMap.comp_apply, inner_sum,
      ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    rw [Finset.sum_comm]; simp [casimirValueOfBasis_def]
  apply Complex.ofReal_injective
  rw [htr_val m₂, htr_val m₁, hcas_eq]
  have hdim : (m₂.dim : ℂ) = (m₁.dim : ℂ) := by
    simp [m₁, m₂, dim_torusDualEquiv, torusCharModel_dim]
  rw [hdim]
  congr 1
  have htr_conj := LinearMap.trace_conj'
    (casimirOpOfBasis (E := EuclideanSpace ℝ (Fin r)) m₁ Y).toLinearMap U.toLinearEquiv
  rw [← htr_conj]; rfl

/-- The Laplace–Beltrami Schur eigenvalue of `(torusDualEquiv r ξ).model` coincides with that
of `torusCharModel r ξ`. -/
theorem laplaceEigenvalue_torusDualEquiv (r : ℕ) (ξ : Fin r → ℤ) :
    laplaceEigenvalue (E := EuclideanSpace ℝ (Fin r)) (torusDualEquiv r ξ).model =
      laplaceEigenvalue (E := EuclideanSpace ℝ (Fin r)) (torusCharModel r ξ) := by
  have h := casimirValueOfBasis_torusDualEquiv ξ
    (lieOrthoBasis (EuclideanSpace ℝ (Fin r)) (Torus r))
  rw [casimirValueOfBasis_def, casimirValueOfBasis_def] at h
  rw [laplaceEigenvalue_def, laplaceEigenvalue_def]
  exact h

/-- Two-sided equivalence between `japaneseBracket (torusDualEquiv r ξ)` and `torusBracket ξ`
on $\mathbb{Z}^r \simeq \widehat{\mathbb{T}^r}$ (`main.tex:626`). -/
theorem exists_japaneseBracket_torusDualEquiv_equiv (r : ℕ) :
    ∃ (c₁ c₂ : ℝ), 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ ξ : Fin r → ℤ,
      c₁ * torusBracket ξ ≤
        japaneseBracket (E := EuclideanSpace ℝ (Fin r)) (torusDualEquiv r ξ) ∧
      japaneseBracket (E := EuclideanSpace ℝ (Fin r)) (torusDualEquiv r ξ) ≤
        c₂ * torusBracket ξ := by
  obtain ⟨a₁, a₂, ha₁_pos, ha₁₂, ha⟩ :=
    exists_casimirValueOfBasis_equiv (E := EuclideanSpace ℝ (Fin r)) (G := Torus r)
      (torusLieBasis r)
  have ha₂_pos : 0 < a₂ := lt_of_lt_of_le ha₁_pos ha₁₂
  refine ⟨Real.sqrt (a₂⁻¹), Real.sqrt (a₁⁻¹), Real.sqrt_pos.mpr (inv_pos.mpr ha₂_pos),
    Real.sqrt_le_sqrt ((inv_le_inv₀ ha₂_pos ha₁_pos).mpr ha₁₂), fun ξ ↦ ?_⟩
  obtain ⟨hlb, hub⟩ := ha (torusDualEquiv r ξ).model
  rw [casimirValueOfBasis_torusDualEquiv ξ (torusLieBasis r),
    casimirValueOfBasis_torusCharModel, ← sq_torusBracket, ← sq_japaneseBracket] at hlb hub
  have h1 : a₂⁻¹ * torusBracket ξ ^ 2 ≤
      japaneseBracket (E := EuclideanSpace ℝ (Fin r)) (torusDualEquiv r ξ) ^ 2 :=
    (inv_mul_le_iff₀ ha₂_pos).mpr hub
  have h2 : japaneseBracket (E := EuclideanSpace ℝ (Fin r)) (torusDualEquiv r ξ) ^ 2 ≤
      a₁⁻¹ * torusBracket ξ ^ 2 := by
    rw [inv_mul_eq_div, le_div_iff₀' ha₁_pos]; exact hlb
  refine ⟨?_, ?_⟩
  · have hs := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_mul (inv_nonneg.mpr ha₂_pos.le),
      Real.sqrt_sq (torusBracket_nonneg ξ), Real.sqrt_sq (japaneseBracket_pos _).le] at hs
    exact hs
  · have hs := Real.sqrt_le_sqrt h2
    rw [Real.sqrt_mul (inv_nonneg.mpr ha₁_pos.le),
      Real.sqrt_sq (torusBracket_nonneg ξ), Real.sqrt_sq (japaneseBracket_pos _).le] at hs
    exact hs

/-- Two-sided equivalence between `japaneseBracket (torusDualEquiv r ξ) ^ s` and
`torusBracket ξ ^ s` for every real exponent `s : ℝ`. -/
theorem exists_rpow_japaneseBracket_torusDualEquiv_equiv (r : ℕ) (s : ℝ) :
    ∃ (c₁ c₂ : ℝ), 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ ξ : Fin r → ℤ,
      c₁ * torusBracket ξ ^ s ≤
        japaneseBracket (E := EuclideanSpace ℝ (Fin r)) (torusDualEquiv r ξ) ^ s ∧
      japaneseBracket (E := EuclideanSpace ℝ (Fin r)) (torusDualEquiv r ξ) ^ s ≤
        c₂ * torusBracket ξ ^ s := by
  obtain ⟨a₁, a₂, ha₁_pos, ha₁₂, ha⟩ := exists_japaneseBracket_torusDualEquiv_equiv r
  have ha₂_pos : 0 < a₂ := lt_of_lt_of_le ha₁_pos ha₁₂
  rcases le_or_gt 0 s with hs | hs
  · refine ⟨a₁ ^ s, a₂ ^ s, Real.rpow_pos_of_pos ha₁_pos s,
      Real.rpow_le_rpow ha₁_pos.le ha₁₂ hs, fun ξ ↦ ?_⟩
    obtain ⟨hlb, hub⟩ := ha ξ
    have h1 := Real.rpow_le_rpow (mul_nonneg ha₁_pos.le (torusBracket_nonneg ξ)) hlb hs
    have h2 := Real.rpow_le_rpow (japaneseBracket_pos _).le hub hs
    rw [Real.mul_rpow ha₁_pos.le (torusBracket_nonneg ξ)] at h1
    rw [Real.mul_rpow ha₂_pos.le (torusBracket_nonneg ξ)] at h2
    exact ⟨h1, h2⟩
  · have hs' : 0 ≤ -s := by linarith
    refine ⟨a₂ ^ s, a₁ ^ s, Real.rpow_pos_of_pos ha₂_pos s,
      Real.rpow_le_rpow_of_nonpos ha₁_pos ha₁₂ hs.le, fun ξ ↦ ?_⟩
    obtain ⟨hlb, hub⟩ := ha ξ
    have hj_pos : 0 < japaneseBracket (E := EuclideanSpace ℝ (Fin r)) (torusDualEquiv r ξ) :=
      japaneseBracket_pos _
    have ht_pos : 0 < torusBracket ξ := torusBracket_pos ξ
    have h1 := Real.rpow_le_rpow (mul_nonneg ha₁_pos.le ht_pos.le) hlb hs'
    have h2 := Real.rpow_le_rpow hj_pos.le hub hs'
    rw [Real.mul_rpow ha₁_pos.le ht_pos.le] at h1
    rw [Real.mul_rpow ha₂_pos.le ht_pos.le] at h2
    have h1' : japaneseBracket (E := EuclideanSpace ℝ (Fin r)) (torusDualEquiv r ξ) ^ s ≤
        a₁ ^ s * torusBracket ξ ^ s := by
      rw [← neg_neg s, Real.rpow_neg hj_pos.le, Real.rpow_neg ha₁_pos.le,
        Real.rpow_neg ht_pos.le, ← mul_inv]
      exact (inv_le_inv₀ (Real.rpow_pos_of_pos hj_pos _)
        (mul_pos (Real.rpow_pos_of_pos ha₁_pos _) (Real.rpow_pos_of_pos ht_pos _))).mpr h1
    have h2' : a₂ ^ s * torusBracket ξ ^ s ≤
        japaneseBracket (E := EuclideanSpace ℝ (Fin r)) (torusDualEquiv r ξ) ^ s := by
      rw [← neg_neg s, Real.rpow_neg hj_pos.le, Real.rpow_neg ha₂_pos.le,
        Real.rpow_neg ht_pos.le, ← mul_inv]
      exact (inv_le_inv₀
        (mul_pos (Real.rpow_pos_of_pos ha₂_pos _) (Real.rpow_pos_of_pos ht_pos _))
        (Real.rpow_pos_of_pos hj_pos _)).mpr h2
    exact ⟨h2', h1'⟩

end TorusBracketEquiv

/-! ### 2. Scalar Torus Fourier Multiplier Symbol `torusSymbol` -/

section TorusSymbol

/-- Scalar Fourier multiplier symbol $\xi \mapsto D_0(\xi) \in \mathbb{C}$ of a continuous linear
operator $D_0 : C^\infty(\mathbb{T}^r, \mathbb{C}) \to C^\infty(\mathbb{T}^r, \mathbb{C})$
(`main.tex:628`). -/
noncomputable def torusSymbol {r : ℕ}
    (D₀ : SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r) →L[ℂ]
      SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r))
    (ξ : Fin r → ℤ) : ℂ :=
  scalarOpMatrixSymbol D₀ 1 (torusDualEquiv r ξ) ⟨0, by simp⟩ ⟨0, by simp⟩

theorem torusSymbol_def {r : ℕ}
    (D₀ : SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r) →L[ℂ]
      SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r))
    (ξ : Fin r → ℤ) :
    torusSymbol D₀ ξ =
      scalarOpMatrixSymbol D₀ 1 (torusDualEquiv r ξ) ⟨0, by simp⟩ ⟨0, by simp⟩ := by
  rfl

@[grind =]
theorem scalarOpMatrixSymbol_torus_apply {r : ℕ}
    (D₀ : SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r) →L[ℂ]
      SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r))
    (ξ : Fin r → ℤ) (α β : Fin (torusDualEquiv r ξ).model.dim) :
    scalarOpMatrixSymbol D₀ 1 (torusDualEquiv r ξ) α β = torusSymbol D₀ ξ := by
  have hα : α = ⟨0, by simp⟩ := Fin.ext (by have := α.isLt; simp at this; omega)
  have hβ : β = ⟨0, by simp⟩ := Fin.ext (by have := β.isLt; simp at this; omega)
  subst hα; subst hβ; rfl

/-- On the $1$-dimensional torus representation `(torusDualEquiv r ξ).model`, the smallest
singular value of `scalarOpMatrixSymbol D₀ 1 (torusDualEquiv r ξ)` equals `‖torusSymbol D₀ ξ‖`. -/
theorem minSingularValue_scalarOpMatrixSymbol_torus {r : ℕ}
    (D₀ : SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r) →L[ℂ]
      SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r))
    (ξ : Fin r → ℤ) :
    Matrix.minSingularValue (scalarOpMatrixSymbol D₀ 1 (torusDualEquiv r ξ)) =
      ‖torusSymbol D₀ ξ‖ := by
  let e : Fin 1 ≃ Fin (torusDualEquiv r ξ).model.dim :=
    finCongr (dim_torusDualEquiv r ξ).symm
  rw [← minSingularValue_submatrix_equiv e e, minSingularValue_fin_one]
  simp only [Matrix.submatrix_apply, scalarOpMatrixSymbol_torus_apply]

/-- On the $1$-dimensional torus representation `(torusDualEquiv r ξ).model`, the Euclidean
operator norm of `scalarOpMatrixSymbol D₀ 1 (torusDualEquiv r ξ)` equals `‖torusSymbol D₀ ξ‖`. -/
@[simp]
theorem l2OpNorm_scalarOpMatrixSymbol_torus {r : ℕ}
    (D₀ : SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r) →L[ℂ]
      SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r))
    (ξ : Fin r → ℤ) :
    ‖Matrix.toEuclideanCLM (n := Fin (torusDualEquiv r ξ).model.dim) (𝕜 := ℂ)
      (scalarOpMatrixSymbol D₀ 1 (torusDualEquiv r ξ))‖ = ‖torusSymbol D₀ ξ‖ := by
  let i₀ : Fin (torusDualEquiv r ξ).model.dim := ⟨0, by simp⟩
  have hnorm_v : ∀ v : EuclideanSpace ℂ (Fin (torusDualEquiv r ξ).model.dim),
      ‖v‖ = ‖v i₀‖ := fun v ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single i₀]
    · intro j _ hj; exfalso; apply hj; ext; have := j.isLt; simp at this; simp [i₀]; omega
    · intro hi; exact absurd (Finset.mem_univ i₀) hi
  set T := Matrix.toEuclideanCLM (n := Fin (torusDualEquiv r ξ).model.dim) (𝕜 := ℂ)
    (scalarOpMatrixSymbol D₀ 1 (torusDualEquiv r ξ))
  have hTv : ∀ v : EuclideanSpace ℂ (Fin (torusDualEquiv r ξ).model.dim),
      ‖T v‖ = ‖torusSymbol D₀ ξ‖ * ‖v‖ := fun v ↦ by
    rw [hnorm_v (T v), hnorm_v v]
    have hcoord : (T v) i₀ = torusSymbol D₀ ξ * v i₀ := by
      simp only [T, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single i₀]
      · simp [i₀, torusSymbol_def]
      · intro j _ hj; exfalso; apply hj; ext; have := j.isLt; simp at this; simp [i₀]; omega
      · intro hi; exact absurd (Finset.mem_univ i₀) hi
    rw [hcoord, norm_mul]
  refine le_antisymm (T.opNorm_le_bound (norm_nonneg _) fun v ↦ (hTv v).le) ?_
  let e₀ : EuclideanSpace ℂ (Fin (torusDualEquiv r ξ).model.dim) := PiLp.single 2 i₀ (1 : ℂ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  simpa [hTv e₀, he₀] using T.le_opNorm e₀

/-- For an $m \times n$ system on $\mathbb{T}^r$, `Matrix.minSingularValue` of the block symbol
matrix reduces to `Matrix.minSingularValue` of the scalar $m \times n$ symbol matrix
`(torusSymbol (P j i) ξ)`. -/
theorem minSingularValue_blockMatrix_torus {r n m : ℕ}
    (P : Fin m → Fin n →
      (SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r) →L[ℂ]
        SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r)))
    (ξ : Fin r → ℤ) :
    Matrix.minSingularValue
        (blockMatrix fun j i ↦ scalarOpMatrixSymbol (P j i) 1 (torusDualEquiv r ξ)) =
      Matrix.minSingularValue (Matrix.of fun j i ↦ torusSymbol (P j i) ξ) := by
  let eR : Fin m ≃ Fin m × Fin (torusDualEquiv r ξ).model.dim :=
    { toFun := fun j ↦ (j, ⟨0, by simp⟩)
      invFun := fun p ↦ p.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨j, α⟩ ↦ Prod.ext rfl
        (Fin.ext (by have hα := α.isLt; have hd := dim_torusDualEquiv r ξ; dsimp; omega)) }
  let eS : Fin n ≃ Fin n × Fin (torusDualEquiv r ξ).model.dim :=
    { toFun := fun i ↦ (i, ⟨0, by simp⟩)
      invFun := fun p ↦ p.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨i, β⟩ ↦ Prod.ext rfl
        (Fin.ext (by have hβ := β.isLt; have hd := dim_torusDualEquiv r ξ; dsimp; omega)) }
  have hsub :
      (blockMatrix fun j i ↦ scalarOpMatrixSymbol (P j i) 1 (torusDualEquiv r ξ)).submatrix
        eR eS = Matrix.of fun j i ↦ torusSymbol (P j i) ξ := by
    ext j i; simp [eR, eS, torusSymbol_def]
  rw [← hsub, minSingularValue_submatrix_equiv]

@[simp]
theorem torusSymbol_id (r : ℕ) (ξ : Fin r → ℤ) :
    torusSymbol
      (ContinuousLinearMap.id ℂ (SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r))) ξ = 1 := by
  let i₀ : Fin (torusDualEquiv r ξ).model.dim := ⟨0, by simp⟩
  rw [torusSymbol_def, scalarOpMatrixSymbol_apply, Finset.sum_eq_single i₀]
  · simp [i₀]
  · intro γ _ hγ; exfalso; apply hγ; ext; have := γ.isLt; simp at this; simp [i₀]; omega
  · intro hi; exact absurd (Finset.mem_univ i₀) hi

@[simp]
theorem torusSymbol_posLaplaceBeltrami (r : ℕ) (ξ : Fin r → ℤ) :
    torusSymbol (posLaplaceBeltrami (E := EuclideanSpace ℝ (Fin r)) (G := Torus r)) ξ =
      (laplaceEigenvalue (E := EuclideanSpace ℝ (Fin r)) (torusDualEquiv r ξ).model : ℂ) := by
  let i₀ : Fin (torusDualEquiv r ξ).model.dim := ⟨0, by simp⟩
  rw [torusSymbol_def, scalarOpMatrixSymbol_apply, Finset.sum_eq_single i₀]
  · simp [i₀, posLaplaceBeltrami_repEntrySmooth]
  · intro γ _ hγ; exfalso; apply hγ; ext; have := γ.isLt; simp at this; simp [i₀]; omega
  · intro hi; exact absurd (Finset.mem_univ i₀) hi

@[simp]
theorem torusSymbol_add {r : ℕ}
    (D₁ D₂ : SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r) →L[ℂ]
      SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r))
    (ξ : Fin r → ℤ) :
    torusSymbol (D₁ + D₂) ξ = torusSymbol D₁ ξ + torusSymbol D₂ ξ := by
  rw [torusSymbol_def, scalarOpMatrixSymbol_apply, torusSymbol_def, scalarOpMatrixSymbol_apply,
    torusSymbol_def, scalarOpMatrixSymbol_apply]
  simp only [add_apply, ContMDiffMap.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]

@[simp]
theorem torusSymbol_smul {r : ℕ} (c : ℂ)
    (D₀ : SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r) →L[ℂ]
      SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r))
    (ξ : Fin r → ℤ) :
    torusSymbol (c • D₀) ξ = c * torusSymbol D₀ ξ := by
  rw [torusSymbol_def, scalarOpMatrixSymbol_apply, torusSymbol_def, scalarOpMatrixSymbol_apply]
  simp only [smul_apply, complex_smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun γ _ ↦ by ring

@[simp]
theorem torusSymbol_neg {r : ℕ}
    (D₀ : SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r) →L[ℂ]
      SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r))
    (ξ : Fin r → ℤ) :
    torusSymbol (-D₀) ξ = -torusSymbol D₀ ξ := by
  simpa using torusSymbol_smul (-1 : ℂ) D₀ ξ

@[simp]
theorem torusSymbol_sub {r : ℕ}
    (D₁ D₂ : SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r) →L[ℂ]
      SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r))
    (ξ : Fin r → ℤ) :
    torusSymbol (D₁ - D₂) ξ = torusSymbol D₁ ξ - torusSymbol D₂ ξ := by
  rw [sub_eq_add_neg, torusSymbol_add, torusSymbol_neg, sub_eq_add_neg]

@[simp]
theorem torusSymbol_sum {r : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r) →L[ℂ]
      SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r))
    (ξ : Fin r → ℤ) :
    torusSymbol (∑ a ∈ s, F a) ξ = ∑ a ∈ s, torusSymbol (F a) ξ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [torusSymbol_def, scalarOpMatrixSymbol_apply]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, torusSymbol_add, ih, Finset.sum_insert ha]

private lemma repEntrySmooth_torusDualEquiv_eq_torusChar (r : ℕ) (ξ : Fin r → ℤ) :
    repEntrySmooth (E := EuclideanSpace ℝ (Fin r))
      (torusDualEquiv r ξ).model ⟨0, by simp⟩ ⟨0, by simp⟩ =
      torusCharSmooth r ξ := by
  apply ContMDiffMap.ext; intro z
  rw [repEntrySmooth_apply, rep_torusDualEquiv_apply, inner_smul_right]
  have hb : ⟪(torusDualEquiv r ξ).model.basis ⟨0, by simp⟩,
      (torusDualEquiv r ξ).model.basis ⟨0, by simp⟩⟫_ℂ = 1 :=
    (orthonormal_iff_ite.mp (torusDualEquiv r ξ).model.basis.orthonormal _ _).trans
      (ite_eq_left_iff.mpr fun h ↦ (h rfl).elim)
  rw [hb, mul_one]; rfl

private lemma torusSymbol_apply_one {r : ℕ}
    (D₀ : SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r) →L[ℂ]
      SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r))
    (ξ : Fin r → ℤ) :
    torusSymbol D₀ ξ = D₀ (torusCharSmooth r ξ) 1 := by
  let i₀ : Fin (torusDualEquiv r ξ).model.dim := ⟨0, by simp⟩
  rw [torusSymbol_def, scalarOpMatrixSymbol_apply, Finset.sum_eq_single i₀]
  · simp [i₀, repEntrySmooth_torusDualEquiv_eq_torusChar]
  · intro γ _ hγ; exfalso; apply hγ; ext; have := γ.isLt; simp at this; simp [i₀]; omega
  · intro hi; exact absurd (Finset.mem_univ i₀) hi

theorem torusSymbol_comp_of_isScalarLeftInvariant {r : ℕ}
    (D₁ : SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r) →L[ℂ]
      SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r))
    {D₂ : SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r) →L[ℂ]
      SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r)}
    (hD₂ : IsScalarLeftInvariant D₂) (ξ : Fin r → ℤ) :
    torusSymbol (D₁.comp D₂) ξ = torusSymbol D₁ ξ * torusSymbol D₂ ξ := by
  have hfξ : D₂ (torusCharSmooth r ξ) = torusSymbol D₂ ξ • torusCharSmooth r ξ := by
    apply ContMDiffMap.ext; intro y
    let φy : SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r) :=
      ⟨fun z ↦ torusCharSmooth r ξ (y * z),
        (torusCharSmooth r ξ).contMDiff.comp (contMDiff_const.mul contMDiff_id)⟩
    have hy_eq : φy = torusChar r ξ y • torusCharSmooth r ξ := by
      apply ContMDiffMap.ext; intro z
      change torusChar r ξ (y * z) = (torusChar r ξ y • torusCharSmooth r ξ) z
      rw [complex_smul_apply, smul_eq_mul, torusChar_mul]
      rfl
    rw [isScalarLeftInvariant_def] at hD₂
    have hinv : D₂ φy 1 = D₂ (torusCharSmooth r ξ) (y * 1) := hD₂ y (torusCharSmooth r ξ) 1
    rw [hy_eq, map_smul, complex_smul_apply, smul_eq_mul, mul_one] at hinv
    rw [complex_smul_apply, smul_eq_mul, ← hinv, torusSymbol_apply_one, mul_comm]
    rfl
  rw [torusSymbol_apply_one, ContinuousLinearMap.comp_apply, hfξ, map_smul,
    complex_smul_apply, smul_eq_mul, ← torusSymbol_apply_one, mul_comm]

/-- Coordinate directional derivation operator $\partial_{x_a} = \mathrm{lieDerivC}(X_a)$ on
`Torus r`. -/
noncomputable def torusPartial (r : ℕ) (a : Fin r) :
    SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r) →L[ℂ]
      SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r) :=
  lieDerivC (torusLieBasis r a)

theorem torusPartial_def (r : ℕ) (a : Fin r) :
    torusPartial r a = lieDerivC (torusLieBasis r a) := by
  rfl

@[simp]
theorem torusSymbol_torusPartial (r : ℕ) (a : Fin r) (ξ : Fin r → ℤ) :
    torusSymbol (torusPartial r a) ξ = Complex.I * (ξ a : ℂ) := by
  rw [torusPartial_def, torusSymbol_apply_one]
  exact lieDerivC_torusLieBasis_torusChar_one r ξ a

theorem isScalarLeftInvariant_torusPartial (r : ℕ) (a : Fin r) :
    IsScalarLeftInvariant (torusPartial r a) := by
  rw [isScalarLeftInvariant_def, torusPartial_def]; intro _ y φ x
  have hcomp : (⟨fun z ↦ φ (y * z), φ.contMDiff.comp (contMDiff_const.mul contMDiff_id)⟩ :
      SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r)) =
      φ.comp (smoothLeftMul 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) y) := by ext z; rfl
  rw [hcomp, lieDerivC_comp_smoothLeftMul]; rfl

end TorusSymbol

/-! ### 3. Corollary 3.4, Symbol Order Bounds, and Corollary 3.7 -/

section CoroSystemsAndDet

/-- **Corollary 3.4** (`main.tex:619–629`): an $m \times n$ ($n \ge 1$) system $(P_{ji})$ of
Fourier multipliers on $\mathbb{T}^r$ is globally hypoelliptic if and only if there exist
$k \in \mathbb{R}$, $C > 0$, and a finite set $V \subset \mathbb{Z}^r$ such that
$\lambda_{\min}[(P_{ji}(\xi))] \ge C (1 + \|\xi\|_2^2)^{k/2}$ for all $\xi \notin V$. -/
theorem coro_torus_systems {r n m : ℕ} (hn : 0 < n)
    {P : Fin m → Fin n →
      (SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r) →L[ℂ]
        SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r))}
    (hP : ∀ (j : Fin m) (i : Fin n), IsScalarLeftInvariant (P j i)) :
    IsSystemGloballyHypoelliptic P ↔
      ∃ (k : ℝ) (C : ℝ) (V : Finset (Fin r → ℤ)),
        0 < C ∧ ∀ ξ : Fin r → ℤ, ξ ∉ V →
          C * torusBracket ξ ^ k ≤
            Matrix.minSingularValue (Matrix.of fun j i ↦ torusSymbol (P j i) ξ) := by
  rw [theo_systems hn hP]
  constructor
  · rintro ⟨k, C, V_G, hC, hbound⟩
    obtain ⟨a₁, _, ha₁_pos, _, ha⟩ := exists_rpow_japaneseBracket_torusDualEquiv_equiv r k
    refine ⟨k, C * a₁, V_G.preimage (torusDualEquiv r) (torusDualEquiv r).injective.injOn,
      mul_pos hC ha₁_pos, fun ξ hξ ↦ ?_⟩
    have hc : torusDualEquiv r ξ ∉ V_G := fun hmem ↦ hξ (Finset.mem_preimage.mpr hmem)
    rw [← minSingularValue_blockMatrix_torus]
    calc (C * a₁) * torusBracket ξ ^ k
        = C * (a₁ * torusBracket ξ ^ k) := by ring
      _ ≤ C * japaneseBracket (E := EuclideanSpace ℝ (Fin r)) (torusDualEquiv r ξ) ^ k :=
          mul_le_mul_of_nonneg_left (ha ξ).1 hC.le
      _ ≤ Matrix.minSingularValue
            (blockMatrix fun j i ↦ scalarOpMatrixSymbol (P j i) 1 (torusDualEquiv r ξ)) :=
          hbound (torusDualEquiv r ξ) hc
  · rintro ⟨k, C, V_Z, hC, hbound⟩
    obtain ⟨_, a₂, ha₁_pos, ha₁₂, ha⟩ := exists_rpow_japaneseBracket_torusDualEquiv_equiv r k
    have ha₂_pos : 0 < a₂ := lt_of_lt_of_le ha₁_pos ha₁₂
    refine ⟨k, C * a₂⁻¹, V_Z.map (torusDualEquiv r).toEmbedding,
      mul_pos hC (inv_pos.mpr ha₂_pos), fun c hc ↦ ?_⟩
    let ξ : Fin r → ℤ := (torusDualEquiv r).symm c
    have hc_eq : torusDualEquiv r ξ = c := (torusDualEquiv r).apply_symm_apply c
    have hξ : ξ ∉ V_Z := fun hmem ↦ hc (Finset.mem_map.mpr ⟨ξ, hmem, hc_eq⟩)
    rw [← hc_eq]
    calc (C * a₂⁻¹) * japaneseBracket (E := EuclideanSpace ℝ (Fin r)) (torusDualEquiv r ξ) ^ k
        = C * (a₂⁻¹ *
            japaneseBracket (E := EuclideanSpace ℝ (Fin r)) (torusDualEquiv r ξ) ^ k) := by
          ring
      _ ≤ C * torusBracket ξ ^ k :=
          mul_le_mul_of_nonneg_left ((inv_mul_le_iff₀ ha₂_pos).mpr (ha ξ).2) hC.le
      _ ≤ Matrix.minSingularValue (Matrix.of fun j i ↦ torusSymbol (P j i) ξ) := hbound ξ hξ
      _ = Matrix.minSingularValue
            (blockMatrix fun j i ↦ scalarOpMatrixSymbol (P j i) 1 (torusDualEquiv r ξ)) :=
          (minSingularValue_blockMatrix_torus P ξ).symm

/-- Symbol order bound `‖torusSymbol D₀ ξ‖ ≤ C * torusBracket ξ ^ τ` for all `ξ : Fin r → ℤ`
(`main.tex:885`). -/
def HasTorusSymbolOrder {r : ℕ}
    (D₀ : SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r) →L[ℂ]
      SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r))
    (τ : ℝ) : Prop :=
  ∃ C > (0 : ℝ), ∀ ξ : Fin r → ℤ, ‖torusSymbol D₀ ξ‖ ≤ C * torusBracket ξ ^ τ

theorem hasTorusSymbolOrder_def {r : ℕ}
    (D₀ : SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r) →L[ℂ]
      SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r))
    (τ : ℝ) :
    HasTorusSymbolOrder D₀ τ ↔
      ∃ C > (0 : ℝ), ∀ ξ : Fin r → ℤ, ‖torusSymbol D₀ ξ‖ ≤ C * torusBracket ξ ^ τ := by
  exact Iff.rfl

/-- Every continuous linear operator on $C^\infty(\mathbb{T}^r, \mathbb{C})$ has finite symbol
order on $\mathbb{Z}^r$ (`\label{ineq-symbol-class}`, `main.tex:646–649`). -/
theorem exists_hasTorusSymbolOrder {r : ℕ}
    (D₀ : SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r) →L[ℂ]
      SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r)) :
    ∃ τ : ℝ, HasTorusSymbolOrder D₀ τ := by
  obtain ⟨C₀, hC₀_pos, τ, hgrowth⟩ :=
    exists_opMatrixSymbol_poly_growth (scalarToVecOne D₀) 0 0
  obtain ⟨_, a₂, ha₁_pos, ha₁₂, ha⟩ := exists_rpow_japaneseBracket_torusDualEquiv_equiv r τ
  have ha₂_pos : 0 < a₂ := lt_of_lt_of_le ha₁_pos ha₁₂
  refine ⟨τ, C₀ * a₂, mul_pos hC₀_pos ha₂_pos, fun ξ ↦ ?_⟩
  have h1 := hgrowth (torusDualEquiv r ξ)
  change ‖Matrix.toEuclideanCLM (n := Fin (torusDualEquiv r ξ).model.dim) (𝕜 := ℂ)
    (scalarOpMatrixSymbol D₀ 1 (torusDualEquiv r ξ))‖ ≤ _ at h1
  rw [l2OpNorm_scalarOpMatrixSymbol_torus] at h1
  calc ‖torusSymbol D₀ ξ‖
      ≤ C₀ * japaneseBracket (E := EuclideanSpace ℝ (Fin r)) (torusDualEquiv r ξ) ^ τ := h1
    _ ≤ C₀ * (a₂ * torusBracket ξ ^ τ) := mul_le_mul_of_nonneg_left (ha ξ).2 hC₀_pos.le
    _ = (C₀ * a₂) * torusBracket ξ ^ τ := by ring

/-- **Corollary 3.7** (`main.tex:745–755`): a square $m \times m$ system $(P_{ji})$ of Fourier
multipliers on $\mathbb{T}^r$ is globally hypoelliptic if there exist $C > 0$, $k \in \mathbb{R}$,
and a finite set $V \subset \mathbb{Z}^r$ such that
$|\det(P_{ji}(\xi))| \ge C (1 + \|\xi\|_2^2)^{k/2}$ for all $\xi \notin V$. -/
theorem coro_torus_det_sufficient {r m : ℕ}
    {P : Fin m → Fin m →
      (SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r) →L[ℂ]
        SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r))}
    (hP : ∀ (j : Fin m) (i : Fin m), IsScalarLeftInvariant (P j i))
    (hdet : ∃ (C : ℝ) (k : ℝ) (V : Finset (Fin r → ℤ)),
      0 < C ∧ ∀ ξ : Fin r → ℤ, ξ ∉ V →
        C * torusBracket ξ ^ k ≤ ‖(Matrix.of fun j i ↦ torusSymbol (P j i) ξ).det‖) :
    IsSystemGloballyHypoelliptic P := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [isSystemGloballyHypoelliptic_def]
    exact ⟨fun j ↦ Fin.elim0 j, fun _ _ _ i ↦ Fin.elim0 i⟩
  · obtain ⟨C, k, V, hC_pos, hdet_bound⟩ := hdet
    have hord := fun j i ↦ exists_hasTorusSymbolOrder (P j i)
    choose τ hτ using hord
    choose C_ord hC_ord_pos hC_ord using hτ
    let p₀ : Fin m × Fin m := (⟨0, hm⟩, ⟨0, hm⟩)
    let τ_max : ℝ := Finset.univ.sup' ⟨p₀, Finset.mem_univ p₀⟩
      (fun p : Fin m × Fin m ↦ max (τ p.1 p.2) 0)
    have hτ_max_nn : 0 ≤ τ_max :=
      (le_max_right _ _).trans (Finset.le_sup' (fun p : Fin m × Fin m ↦ max (τ p.1 p.2) 0)
        (Finset.mem_univ p₀))
    let C_hs : ℝ := ∑ j : Fin m, ∑ i : Fin m, (C_ord j i) ^ 2
    have hC_hs_pos : 0 < C_hs :=
      Finset.sum_pos (fun j _ ↦ Finset.sum_pos (fun i _ ↦ sq_pos_of_pos (hC_ord_pos j i))
        ⟨⟨0, hm⟩, Finset.mem_univ _⟩) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    let exp_m : ℝ := -(((m : ℝ) - 1) / 2)
    have hexp_m_nonpos : exp_m ≤ 0 := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      dsimp [exp_m]; linarith
    let C_tot : ℝ := Real.exp (-1 / (2 * Real.exp 1)) * C * C_hs ^ exp_m
    have hC_tot_pos : 0 < C_tot :=
      mul_pos (mul_pos (Real.exp_pos _) hC_pos) (Real.rpow_pos_of_pos hC_hs_pos exp_m)
    refine (coro_torus_systems hm hP).mpr
      ⟨k + 2 * τ_max * exp_m, C_tot, V, hC_tot_pos, fun ξ hξ ↦ ?_⟩
    set M : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun j i ↦ torusSymbol (P j i) ξ
    have hdet_pos : 0 < ‖M.det‖ :=
      lt_of_lt_of_le (mul_pos hC_pos (Real.rpow_pos_of_pos (torusBracket_pos ξ) k))
        (hdet_bound ξ hξ)
    let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    have hM_ne : M ≠ 0 := fun h0 ↦ by
      have : M.det = 0 := by rw [h0, Matrix.det_zero]
      simp [this] at hdet_pos
    have hhs_pos : 0 < ‖M‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hM_ne)
    have hhs_le : ‖M‖ ^ 2 ≤ C_hs * torusBracket ξ ^ (2 * τ_max) := by
      rw [frobenius_norm_sq_eq_sum]
      calc ∑ j : Fin m, ∑ i : Fin m, ‖torusSymbol (P j i) ξ‖ ^ 2
          ≤ ∑ j : Fin m, ∑ i : Fin m, ((C_ord j i) ^ 2 * torusBracket ξ ^ (2 * τ_max)) := by
            refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
            have hle1 : ‖torusSymbol (P j i) ξ‖ ≤ C_ord j i * torusBracket ξ ^ τ_max :=
              (hC_ord j i ξ).trans <| mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le (one_le_torusBracket ξ)
                  ((le_max_left _ _).trans
                    (Finset.le_sup' (fun p : Fin m × Fin m ↦ max (τ p.1 p.2) 0)
                      (Finset.mem_univ (j, i))))) (hC_ord_pos j i).le
            calc ‖torusSymbol (P j i) ξ‖ ^ 2
                ≤ (C_ord j i * torusBracket ξ ^ τ_max) ^ 2 :=
                  pow_le_pow_left₀ (norm_nonneg _) hle1 2
              _ = (C_ord j i) ^ 2 * (torusBracket ξ ^ τ_max) ^ 2 := mul_pow _ _ 2
              _ = (C_ord j i) ^ 2 * torusBracket ξ ^ (2 * τ_max) := by
                  rw [← Real.rpow_natCast (torusBracket ξ ^ τ_max),
                    ← Real.rpow_mul (torusBracket_nonneg ξ), Nat.cast_ofNat, mul_comm τ_max 2]
        _ = C_hs * torusBracket ξ ^ (2 * τ_max) := by
            dsimp [C_hs]; simp_rw [Finset.sum_mul]
    have hrpow_hs : (C_hs * torusBracket ξ ^ (2 * τ_max)) ^ exp_m ≤ (‖M‖ ^ 2) ^ exp_m :=
      Real.rpow_le_rpow_of_nonpos hhs_pos hhs_le hexp_m_nonpos
    have hgu := exp_mul_norm_det_mul_rpow_le_minSingularValue M
    rw [Fintype.card_fin] at hgu
    calc C_tot * torusBracket ξ ^ (k + 2 * τ_max * exp_m)
        = (Real.exp (-1 / (2 * Real.exp 1)) * (C * torusBracket ξ ^ k)) *
            (C_hs ^ exp_m * (torusBracket ξ ^ (2 * τ_max)) ^ exp_m) := by
          dsimp [C_tot]
          rw [Real.rpow_add (torusBracket_pos ξ),
            ← Real.rpow_mul (torusBracket_nonneg ξ)]
          ring
      _ = (Real.exp (-1 / (2 * Real.exp 1)) * (C * torusBracket ξ ^ k)) *
            (C_hs * torusBracket ξ ^ (2 * τ_max)) ^ exp_m := by
          rw [Real.mul_rpow hC_hs_pos.le (Real.rpow_nonneg (torusBracket_nonneg ξ) _)]
      _ ≤ (Real.exp (-1 / (2 * Real.exp 1)) * ‖M.det‖) * (‖M‖ ^ 2) ^ exp_m :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hdet_bound ξ hξ) (Real.exp_pos _).le)
            hrpow_hs (Real.rpow_nonneg (mul_nonneg hC_hs_pos.le
              (Real.rpow_nonneg (torusBracket_nonneg ξ) _)) _) (by positivity)
      _ ≤ Matrix.minSingularValue M := hgu

end CoroSystemsAndDet

/-! ### 4. Corollary 3.9 (Diagonal Dominance) -/

section CoroDiag

/-- Strict diagonal dominance by rows and columns for a complex matrix (`\label{diag_dom}`,
`main.tex:881–883`). -/
def IsTorusDiagDominant {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) : Prop :=
  (∀ ℓ : Fin m, ∑ i ∈ Finset.univ.erase ℓ, ‖M ℓ i‖ < ‖M ℓ ℓ‖) ∧
    (∀ ℓ : Fin m, ∑ j ∈ Finset.univ.erase ℓ, ‖M j ℓ‖ < ‖M ℓ ℓ‖)

theorem isTorusDiagDominant_def {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) :
    IsTorusDiagDominant M ↔
      (∀ ℓ : Fin m, ∑ i ∈ Finset.univ.erase ℓ, ‖M ℓ i‖ < ‖M ℓ ℓ‖) ∧
        (∀ ℓ : Fin m, ∑ j ∈ Finset.univ.erase ℓ, ‖M j ℓ‖ < ‖M ℓ ℓ‖) := by
  exact Iff.rfl

private lemma l2OpNorm_fin_one (A : Matrix (Fin 1) (Fin 1) ℂ) :
    ‖Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℂ) A‖ = ‖A 0 0‖ := by
  have hnorm_v : ∀ v : EuclideanSpace ℂ (Fin 1), ‖v‖ = ‖v 0‖ := fun v ↦
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
  set T := Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℂ) A
  have hTv : ∀ v : EuclideanSpace ℂ (Fin 1), ‖T v‖ = ‖A 0 0‖ * ‖v‖ := fun v ↦ by
    rw [hnorm_v (T v), hnorm_v v]
    simp [T, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
  refine le_antisymm (T.opNorm_le_bound (norm_nonneg _) fun v ↦ (hTv v).le) ?_
  let e₀ : EuclideanSpace ℂ (Fin 1) := PiLp.single 2 0 (1 : ℂ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  simpa [hTv e₀, he₀] using T.le_opNorm e₀

private lemma exists_torusDiagDom_and_margins_of_order_gap {r m : ℕ} (hm : 1 ≤ m)
    {P : Fin m → Fin m →
      (SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r) →L[ℂ]
        SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r))}
    (hdiag : ∀ ℓ : Fin m, ∃ (τ_ℓ : ℝ),
      (∀ i : Fin m, i ≠ ℓ → HasTorusSymbolOrder (P ℓ i) τ_ℓ) ∧
      (∀ j : Fin m, j ≠ ℓ → HasTorusSymbolOrder (P j ℓ) τ_ℓ) ∧
      ∃ (C_ℓ : ℝ) (k_ℓ : ℝ) (V_ℓ : Finset (Fin r → ℤ)),
        0 < C_ℓ ∧ τ_ℓ < k_ℓ ∧ ∀ ξ : Fin r → ℤ, ξ ∉ V_ℓ →
          C_ℓ * torusBracket ξ ^ k_ℓ ≤ ‖torusSymbol (P ℓ ℓ) ξ‖) :
    ∃ (C_min k_min : ℝ) (V_tot : Finset (Fin r → ℤ)),
      0 < C_min ∧ ∀ ξ : Fin r → ℤ, ξ ∉ V_tot →
        IsTorusDiagDominant (Matrix.of fun j i ↦ torusSymbol (P j i) ξ) ∧
        ∀ ℓ : Fin m,
          (1 / 2 : ℝ) * C_min * torusBracket ξ ^ k_min ≤
            ‖torusSymbol (P ℓ ℓ) ξ‖ - ∑ i ∈ Finset.univ.erase ℓ, ‖torusSymbol (P ℓ i) ξ‖ ∧
          (1 / 2 : ℝ) * C_min * torusBracket ξ ^ k_min ≤
            ‖torusSymbol (P ℓ ℓ) ξ‖ -
              ∑ j ∈ Finset.univ.erase ℓ, ‖torusSymbol (P j ℓ) ξ‖ := by
  have hℓ_step : ∀ ℓ : Fin m, ∃ (C_ℓ k_ℓ : ℝ) (W_ℓ : Finset (Fin r → ℤ)),
      0 < C_ℓ ∧ ∀ ξ : Fin r → ℤ, ξ ∉ W_ℓ →
        (1 / 2 : ℝ) * C_ℓ * torusBracket ξ ^ k_ℓ ≤
          ‖torusSymbol (P ℓ ℓ) ξ‖ - ∑ i ∈ Finset.univ.erase ℓ, ‖torusSymbol (P ℓ i) ξ‖ ∧
        (1 / 2 : ℝ) * C_ℓ * torusBracket ξ ^ k_ℓ ≤
          ‖torusSymbol (P ℓ ℓ) ξ‖ - ∑ j ∈ Finset.univ.erase ℓ, ‖torusSymbol (P j ℓ) ξ‖ := by
    intro ℓ
    obtain ⟨τ_ℓ, hrow_ord, hcol_ord, C_ℓ, k_ℓ, V_ℓ, hC_ℓ, hτk_ℓ, hdiag_ℓ⟩ := hdiag ℓ
    have hrow_ex : ∀ i : Fin m, ∃ c : ℝ, 0 < c ∧
        (i ≠ ℓ → ∀ ξ : Fin r → ℤ, ‖torusSymbol (P ℓ i) ξ‖ ≤ c * torusBracket ξ ^ τ_ℓ) := fun i ↦ by
      by_cases hi : i = ℓ
      · exact ⟨1, zero_lt_one, fun h ↦ absurd hi h⟩
      · obtain ⟨c, hc_pos, hc⟩ := hrow_ord i hi
        exact ⟨c, hc_pos, fun _ ↦ hc⟩
    have hcol_ex : ∀ j : Fin m, ∃ c : ℝ, 0 < c ∧
        (j ≠ ℓ → ∀ ξ : Fin r → ℤ, ‖torusSymbol (P j ℓ) ξ‖ ≤ c * torusBracket ξ ^ τ_ℓ) := fun j ↦ by
      by_cases hj : j = ℓ
      · exact ⟨1, zero_lt_one, fun h ↦ absurd hj h⟩
      · obtain ⟨c, hc_pos, hc⟩ := hcol_ord j hj
        exact ⟨c, hc_pos, fun _ ↦ hc⟩
    choose c_row _ hc_row using hrow_ex
    choose c_col _ hc_col using hcol_ex
    let C'_ℓ : ℝ := 1 + ∑ i ∈ Finset.univ.erase ℓ, c_row i + ∑ j ∈ Finset.univ.erase ℓ, c_col j
    have hC'_ℓ : 0 < C'_ℓ := by
      have h1 : 0 ≤ ∑ i ∈ Finset.univ.erase ℓ, c_row i :=
        Finset.sum_nonneg fun i _ ↦ (‹∀ i, 0 < c_row i› i).le
      have h2 : 0 ≤ ∑ j ∈ Finset.univ.erase ℓ, c_col j :=
        Finset.sum_nonneg fun j _ ↦ (‹∀ j, 0 < c_col j› j).le
      dsimp [C'_ℓ]; linarith
    have hdiff_pos : 0 < k_ℓ - τ_ℓ := sub_pos.mpr hτk_ℓ
    let Λ_ℓ : ℝ := max 1 ((2 * C'_ℓ / C_ℓ) ^ (k_ℓ - τ_ℓ)⁻¹)
    have hΛ_ge_one : 1 ≤ Λ_ℓ := le_max_left _ _
    let W_ℓ : Finset (Fin r → ℤ) := V_ℓ ∪ (finite_torusBracket_le Λ_ℓ).toFinset
    refine ⟨C_ℓ, k_ℓ, W_ℓ, hC_ℓ, fun ξ hξ ↦ ?_⟩
    have hξ_V : ξ ∉ V_ℓ := fun hmem ↦ hξ (Finset.mem_union_left _ hmem)
    have hξ_Λ : Λ_ℓ < torusBracket ξ := by
      by_contra hle; push Not at hle
      exact hξ (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr hle))
    have hpow_ge : 2 * C'_ℓ / C_ℓ ≤ torusBracket ξ ^ (k_ℓ - τ_ℓ) := by
      have hbase_nn : 0 ≤ (2 * C'_ℓ / C_ℓ) ^ (k_ℓ - τ_ℓ)⁻¹ := by positivity
      calc 2 * C'_ℓ / C_ℓ
          = ((2 * C'_ℓ / C_ℓ) ^ (k_ℓ - τ_ℓ)⁻¹) ^ (k_ℓ - τ_ℓ) := by
            rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hdiff_pos.ne', Real.rpow_one]
        _ ≤ Λ_ℓ ^ (k_ℓ - τ_ℓ) := Real.rpow_le_rpow hbase_nn (le_max_right _ _) hdiff_pos.le
        _ ≤ torusBracket ξ ^ (k_ℓ - τ_ℓ) :=
            Real.rpow_le_rpow (zero_le_one.trans hΛ_ge_one) hξ_Λ.le hdiff_pos.le
    have hhalf_le : C'_ℓ * torusBracket ξ ^ τ_ℓ ≤ (1 / 2 : ℝ) * C_ℓ * torusBracket ξ ^ k_ℓ := by
      have hmul := (div_le_iff₀ hC_ℓ).mp hpow_ge
      have hpos_τ : 0 < torusBracket ξ ^ τ_ℓ := Real.rpow_pos_of_pos (torusBracket_pos ξ) τ_ℓ
      have hsplit : torusBracket ξ ^ k_ℓ =
          torusBracket ξ ^ (k_ℓ - τ_ℓ) * torusBracket ξ ^ τ_ℓ := by
        rw [← Real.rpow_add (torusBracket_pos ξ), sub_add_cancel]
      rw [hsplit]
      nlinarith
    have hrow_sum : ∑ i ∈ Finset.univ.erase ℓ, ‖torusSymbol (P ℓ i) ξ‖ ≤
        C'_ℓ * torusBracket ξ ^ τ_ℓ := by
      have hle_sum : ∑ i ∈ Finset.univ.erase ℓ, ‖torusSymbol (P ℓ i) ξ‖ ≤
          (∑ i ∈ Finset.univ.erase ℓ, c_row i) * torusBracket ξ ^ τ_ℓ := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun i hi ↦ hc_row i (Finset.ne_of_mem_erase hi) ξ
      have hcoeff : ∑ i ∈ Finset.univ.erase ℓ, c_row i ≤ C'_ℓ := by
        have h2 : 0 ≤ ∑ j ∈ Finset.univ.erase ℓ, c_col j :=
          Finset.sum_nonneg fun j _ ↦ (‹∀ j, 0 < c_col j› j).le
        dsimp [C'_ℓ]; linarith
      exact hle_sum.trans
        (mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg (torusBracket_nonneg ξ) _))
    have hcol_sum : ∑ j ∈ Finset.univ.erase ℓ, ‖torusSymbol (P j ℓ) ξ‖ ≤
        C'_ℓ * torusBracket ξ ^ τ_ℓ := by
      have hle_sum : ∑ j ∈ Finset.univ.erase ℓ, ‖torusSymbol (P j ℓ) ξ‖ ≤
          (∑ j ∈ Finset.univ.erase ℓ, c_col j) * torusBracket ξ ^ τ_ℓ := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun j hj ↦ hc_col j (Finset.ne_of_mem_erase hj) ξ
      have hcoeff : ∑ j ∈ Finset.univ.erase ℓ, c_col j ≤ C'_ℓ := by
        have h1 : 0 ≤ ∑ i ∈ Finset.univ.erase ℓ, c_row i :=
          Finset.sum_nonneg fun i _ ↦ (‹∀ i, 0 < c_row i› i).le
        dsimp [C'_ℓ]; linarith
      exact hle_sum.trans
        (mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg (torusBracket_nonneg ξ) _))
    have hd := hdiag_ℓ ξ hξ_V
    exact ⟨by linarith, by linarith⟩
  choose C_ℓ k_ℓ W_ℓ hC_ℓ hW_ℓ using hℓ_step
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let C_min : ℝ := Finset.univ.inf' hne C_ℓ
  have hC_min_pos : 0 < C_min := (Finset.lt_inf'_iff hne).mpr fun ℓ _ ↦ hC_ℓ ℓ
  let k_min : ℝ := Finset.univ.inf' hne k_ℓ
  let V_tot : Finset (Fin r → ℤ) := Finset.univ.biUnion W_ℓ
  refine ⟨C_min, k_min, V_tot, hC_min_pos, fun ξ hξ ↦ ?_⟩
  have hmargins : ∀ ℓ : Fin m,
      (1 / 2 : ℝ) * C_min * torusBracket ξ ^ k_min ≤
        ‖torusSymbol (P ℓ ℓ) ξ‖ - ∑ i ∈ Finset.univ.erase ℓ, ‖torusSymbol (P ℓ i) ξ‖ ∧
      (1 / 2 : ℝ) * C_min * torusBracket ξ ^ k_min ≤
        ‖torusSymbol (P ℓ ℓ) ξ‖ - ∑ j ∈ Finset.univ.erase ℓ, ‖torusSymbol (P j ℓ) ξ‖ := by
    intro ℓ
    have hξ_W : ξ ∉ W_ℓ ℓ := fun hmem ↦
      hξ (Finset.mem_biUnion.mpr ⟨ℓ, Finset.mem_univ ℓ, hmem⟩)
    obtain ⟨hr, hc⟩ := hW_ℓ ℓ ξ hξ_W
    have hle_ℓ : (1 / 2 : ℝ) * C_min * torusBracket ξ ^ k_min ≤
        (1 / 2 : ℝ) * C_ℓ ℓ * torusBracket ξ ^ k_ℓ ℓ :=
      mul_le_mul
        (mul_le_mul_of_nonneg_left (Finset.inf'_le C_ℓ (Finset.mem_univ ℓ)) (by positivity))
        (Real.rpow_le_rpow_of_exponent_le (one_le_torusBracket ξ)
          (Finset.inf'_le k_ℓ (Finset.mem_univ ℓ)))
        (Real.rpow_nonneg (torusBracket_nonneg ξ) _) (mul_nonneg (by norm_num) (hC_ℓ ℓ).le)
    exact ⟨hle_ℓ.trans hr, hle_ℓ.trans hc⟩
  have hdom : IsTorusDiagDominant (Matrix.of fun j i ↦ torusSymbol (P j i) ξ) := by
    rw [isTorusDiagDominant_def]
    have hpos_m : 0 < (1 / 2 : ℝ) * C_min * torusBracket ξ ^ k_min :=
      mul_pos (by positivity) (Real.rpow_pos_of_pos (torusBracket_pos ξ) k_min)
    refine ⟨fun ℓ ↦ ?_, fun ℓ ↦ ?_⟩
    · simp only [Matrix.of_apply]; linarith [(hmargins ℓ).1]
    · simp only [Matrix.of_apply]; linarith [(hmargins ℓ).2]
  exact ⟨hdom, hmargins⟩

/-- Order-gap diagonal dominance lemma on $\mathbb{T}^r$: off-diagonal symbol order bounds
together with the diagonal lower bound $|P_{\ell\ell}(\xi)| \ge C_\ell (1 + \|\xi\|_2^2)^{k_\ell/2}$
($k_\ell > \tau_\ell$) automatically imply cofinal strict diagonal dominance `IsTorusDiagDominant`.
-/
theorem exists_isTorusDiagDominant_of_order_gap {r m : ℕ} (hm : 1 ≤ m)
    {P : Fin m → Fin m →
      (SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r) →L[ℂ]
        SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r))}
    (hdiag : ∀ ℓ : Fin m, ∃ (τ_ℓ : ℝ),
      (∀ i : Fin m, i ≠ ℓ → HasTorusSymbolOrder (P ℓ i) τ_ℓ) ∧
      (∀ j : Fin m, j ≠ ℓ → HasTorusSymbolOrder (P j ℓ) τ_ℓ) ∧
      ∃ (C_ℓ : ℝ) (k_ℓ : ℝ) (V_ℓ : Finset (Fin r → ℤ)),
        0 < C_ℓ ∧ τ_ℓ < k_ℓ ∧ ∀ ξ : Fin r → ℤ, ξ ∉ V_ℓ →
          C_ℓ * torusBracket ξ ^ k_ℓ ≤ ‖torusSymbol (P ℓ ℓ) ξ‖) :
    ∃ V₀ : Finset (Fin r → ℤ), ∀ ξ : Fin r → ℤ, ξ ∉ V₀ →
      IsTorusDiagDominant (Matrix.of fun j i ↦ torusSymbol (P j i) ξ) := by
  obtain ⟨_, _, V_tot, _, hgap⟩ := exists_torusDiagDom_and_margins_of_order_gap hm hdiag
  exact ⟨V_tot, fun ξ hξ ↦ (hgap ξ hξ).1⟩

/-- **Corollary 3.9** (`\label{coro_toro_diag}`, `main.tex:879–891`): if an $m \times m$
($m \ge 1$) system $(P_{ji})$ of Fourier multipliers on $\mathbb{T}^r$ has off-diagonal entries
$P_{\ell i}, P_{j\ell}$ ($i, j \ne \ell$) of order at most $\tau_\ell$ and diagonal entries
satisfying $|P_{\ell\ell}(\xi)| \ge C_\ell (1 + \|\xi\|_2^2)^{k_\ell/2}$ cofinally with
$k_\ell > \tau_\ell$ (which automatically forces cofinal diagonal dominance `IsTorusDiagDominant`,
see `exists_isTorusDiagDominant_of_order_gap`), then $(P_{ji})$ is globally hypoelliptic. -/
theorem coro_toro_diag {r m : ℕ} (hm : 1 ≤ m)
    {P : Fin m → Fin m →
      (SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r) →L[ℂ]
        SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r))}
    (hP : ∀ (j : Fin m) (i : Fin m), IsScalarLeftInvariant (P j i))
    (hdiag : ∀ ℓ : Fin m, ∃ (τ_ℓ : ℝ),
      (∀ i : Fin m, i ≠ ℓ → HasTorusSymbolOrder (P ℓ i) τ_ℓ) ∧
      (∀ j : Fin m, j ≠ ℓ → HasTorusSymbolOrder (P j ℓ) τ_ℓ) ∧
      ∃ (C_ℓ : ℝ) (k_ℓ : ℝ) (V_ℓ : Finset (Fin r → ℤ)),
        0 < C_ℓ ∧ τ_ℓ < k_ℓ ∧ ∀ ξ : Fin r → ℤ, ξ ∉ V_ℓ →
          C_ℓ * torusBracket ξ ^ k_ℓ ≤ ‖torusSymbol (P ℓ ℓ) ξ‖) :
    IsSystemGloballyHypoelliptic P := by
  obtain ⟨C_min, k_min, V_tot, hC_min_pos, hgap⟩ :=
    exists_torusDiagDom_and_margins_of_order_gap hm hdiag
  refine (coro_torus_systems hm hP).mpr ⟨k_min, (1 / 2 : ℝ) * C_min, V_tot, by positivity, ?_⟩
  intro ξ hξ
  let B : Fin m → Fin m → Matrix (Fin 1) (Fin 1) ℂ :=
    fun j i ↦ Matrix.of fun _ _ : Fin 1 ↦ torusSymbol (P j i) ξ
  have hsub : (blockMatrix B).submatrix (fun j : Fin m ↦ (j, (0 : Fin 1)))
      (fun i : Fin m ↦ (i, (0 : Fin 1))) = Matrix.of fun j i ↦ torusSymbol (P j i) ξ := by
    ext j i; simp [B]
  let eR : Fin m ≃ Fin m × Fin 1 :=
    { toFun := fun j ↦ (j, 0), invFun := fun p ↦ p.1, left_inv := fun _ ↦ rfl,
      right_inv := fun ⟨j, a⟩ ↦ Prod.ext rfl (Fin.eq_zero a).symm }
  have hmin_eq : Matrix.minSingularValue (blockMatrix B) =
      Matrix.minSingularValue (Matrix.of fun j i ↦ torusSymbol (P j i) ξ) := by
    rw [← hsub, ← minSingularValue_submatrix_equiv eR eR]; rfl
  rw [← hmin_eq]
  have hmargin : ∀ ℓ : Fin m,
      (1 / 2 : ℝ) * C_min * torusBracket ξ ^ k_min ≤
        Matrix.minSingularValue (B ℓ ℓ) -
          ∑ i ∈ Finset.univ.erase ℓ, ‖Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℂ) (B ℓ i)‖ ∧
      (1 / 2 : ℝ) * C_min * torusBracket ξ ^ k_min ≤
        Matrix.minSingularValue (B ℓ ℓ) -
          ∑ j ∈ Finset.univ.erase ℓ,
            ‖Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℂ) (B j ℓ)‖ := fun ℓ ↦ by
    simp only [B, minSingularValue_fin_one, l2OpNorm_fin_one, Matrix.of_apply]
    exact (hgap ξ hξ).2 ℓ
  have havg := add_div_two_le_minSingularValue_blockMatrix hm (le_refl 1) B
    (fun ℓ ↦ (hmargin ℓ).1) (fun ℓ ↦ (hmargin ℓ).2)
  linarith

theorem HasTorusSymbolOrder.mono {r : ℕ}
    {D₀ : SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r) →L[ℂ]
      SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r)}
    {τ τ' : ℝ} (h : HasTorusSymbolOrder D₀ τ) (hτ : τ ≤ τ') :
    HasTorusSymbolOrder D₀ τ' := by
  obtain ⟨C, hC, hb⟩ := h
  exact ⟨C, hC, fun ξ ↦ (hb ξ).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (one_le_torusBracket ξ) hτ) hC.le)⟩

end CoroDiag

/-! ### 5. Overdetermined ($n = 1$) Torus Characterization -/

section OverdeterminedTorus

/-- Exact Euclidean smallest singular value of the symbol of an $m \times 1$ overdetermined
system of Fourier multipliers on $\mathbb{T}^r$ (`main.tex:1002`):
$\lambda_{\min}[\sigma_P(\xi)] = \sqrt{\sum_{j=1}^m |P_j(\xi)|^2}$. -/
theorem minSingularValue_torus_overdetSystem {r m : ℕ}
    (P : Fin m →
      (SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r) →L[ℂ]
        SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r)))
    (ξ : Fin r → ℤ) :
    Matrix.minSingularValue
        (blockMatrix fun j (_ : Fin 1) ↦ scalarOpMatrixSymbol (P j) 1 (torusDualEquiv r ξ)) =
      Real.sqrt (∑ j : Fin m, ‖torusSymbol (P j) ξ‖ ^ 2) := by
  rw [minSingularValue_blockMatrix_torus (fun j (_ : Fin 1) ↦ P j) ξ]
  let eR : Fin m ≃ Fin m × Fin 1 :=
    { toFun := fun j ↦ (j, 0), invFun := fun p ↦ p.1, left_inv := fun _ ↦ rfl,
      right_inv := fun ⟨j, a⟩ ↦ Prod.ext rfl (Fin.eq_zero a).symm }
  let eS : Fin 1 ≃ Fin 1 × Fin 1 :=
    { toFun := fun _ ↦ (0, 0), invFun := fun _ ↦ 0,
      left_inv := fun a ↦ (Fin.eq_zero a).symm,
      right_inv := fun ⟨a, b⟩ ↦ Prod.ext (Fin.eq_zero a).symm (Fin.eq_zero b).symm }
  have hsub :
      (blockMatrix fun j (_ : Fin 1) ↦ Matrix.of fun _ _ : Fin 1 ↦ torusSymbol (P j) ξ).submatrix
        eR eS = Matrix.of fun j (_ : Fin 1) ↦ torusSymbol (P j) ξ := by
    ext j i; simp [eR, eS]
  rw [← hsub, minSingularValue_submatrix_equiv, minSingularValue_scalar_blockMatrix_col]

/-- **Overdetermined ($n = 1$) torus characterization** (`main.tex:1005–1012`): an $m \times 1$
($m \ge 1$) system $(P_j)_{j=1}^m$ of Fourier multipliers on $\mathbb{T}^r$ is globally
hypoelliptic if and only if there exist $k \in \mathbb{R}$, $C > 0$, and a finite set
$V \subset \mathbb{Z}^r$ such that $\max_{1 \le j \le m} |P_j(\xi)| \ge C (1 + \|\xi\|_2^2)^{k/2}$
for all $\xi \notin V$. -/
theorem coro_torus_overdetSystem_iff {r m : ℕ} (hm : 1 ≤ m)
    {P : Fin m →
      (SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r) →L[ℂ]
        SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r))}
    (hP : ∀ j : Fin m, IsScalarLeftInvariant (P j)) :
    IsSystemGloballyHypoelliptic (fun j (_ : Fin 1) ↦ P j) ↔
      ∃ (k : ℝ) (C : ℝ) (V : Finset (Fin r → ℤ)),
        0 < C ∧ ∀ ξ : Fin r → ℤ, ξ ∉ V →
          C * torusBracket ξ ^ k ≤
            Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
              (fun j ↦ ‖torusSymbol (P j) ξ‖) := by
  rw [coro_torus_systems (n := 1) zero_lt_one (fun j _ ↦ hP j)]
  have hcmp : ∀ ξ : Fin r → ℤ,
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) (fun j ↦ ‖torusSymbol (P j) ξ‖) ≤
        Matrix.minSingularValue (Matrix.of fun j (_ : Fin 1) ↦ torusSymbol (P j) ξ) ∧
      Matrix.minSingularValue (Matrix.of fun j (_ : Fin 1) ↦ torusSymbol (P j) ξ) ≤
        Real.sqrt m *
          Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
            (fun j ↦ ‖torusSymbol (P j) ξ‖) := fun ξ ↦ by
    have h := sup_norm_le_minSingularValue_scalar_blockMatrix_col_and_le_sqrt_mul_sup_norm
      hm (fun j ↦ torusSymbol (P j) ξ)
    have hmsv : Matrix.minSingularValue
        (blockMatrix fun j (_ : Fin 1) ↦ Matrix.of fun _ _ : Fin 1 ↦ torusSymbol (P j) ξ) =
        Matrix.minSingularValue (Matrix.of fun j (_ : Fin 1) ↦ torusSymbol (P j) ξ) := by
      let eR : Fin m ≃ Fin m × Fin 1 :=
        { toFun := fun j ↦ (j, 0), invFun := fun p ↦ p.1, left_inv := fun _ ↦ rfl,
          right_inv := fun ⟨j, a⟩ ↦ Prod.ext rfl (Fin.eq_zero a).symm }
      let eS : Fin 1 ≃ Fin 1 × Fin 1 :=
        { toFun := fun _ ↦ (0, 0), invFun := fun _ ↦ 0,
          left_inv := fun a ↦ (Fin.eq_zero a).symm,
          right_inv := fun ⟨a, b⟩ ↦ Prod.ext (Fin.eq_zero a).symm (Fin.eq_zero b).symm }
      have hsub : (blockMatrix fun j (_ : Fin 1) ↦
          Matrix.of fun _ _ : Fin 1 ↦ torusSymbol (P j) ξ).submatrix eR eS =
          Matrix.of fun j (_ : Fin 1) ↦ torusSymbol (P j) ξ := by
        ext j i; simp [eR, eS]
      rw [← hsub, minSingularValue_submatrix_equiv]
    rwa [hmsv] at h
  have hsqrt_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr (by exact_mod_cast hm)
  constructor
  · rintro ⟨k, C, V, hC, hbound⟩
    refine ⟨k, C / Real.sqrt m, V, div_pos hC hsqrt_pos, fun ξ hξ ↦ ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀' hsqrt_pos]
    exact (hbound ξ hξ).trans (hcmp ξ).2
  · rintro ⟨k, C, V, hC, hbound⟩
    exact ⟨k, C, V, hC, fun ξ hξ ↦ (hbound ξ hξ).trans (hcmp ξ).1⟩

end OverdeterminedTorus

end Papers.arxiv_2505_16958
