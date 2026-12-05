module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinghai Huo, Guangbin Ren, Irene Sabadini,
   "Octonionic Para-linear Self-Adjoint Operators and Spectral Decomposition",
   arXiv:2512.04707 (v1), https://arxiv.org/abs/2512.04707. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Papers.arxiv_2512_04707.FunctionalCalculusProperties
public import TauCeti.Analysis.InnerProductSpace.Projection.Completeness
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Basis Independence and Left Real-Part Multiplicativity of the Functional Calculi

This module formalizes Subsection 11.4 of Qinghai Huo, Guangbin Ren, and Irene Sabadini,
*Octonionic Para-linear Self-Adjoint Operators and Spectral Decomposition* (`arXiv:2512.04707v1`),
and completes the forward-order left real-part multiplicativity identity
`reProj (Ψ (f * g)) = reProj (Ψ f ⊚ Ψ g)` under standard Lean axioms. Subsection 11.5
(Remark 11.4 non-associative witnesses) and Errata #10–#11 appear in
`Papers.«arxiv-2512.04707».FunctionalCalculusCounterexamples`.

## Main declarations

- `Papers.«arxiv-2512.04707».spectralSet_eq_of_spectralDecomp`: invariance of the spectral set
  `σ(T) = insert 0 (Set.range lam)` across any two spectral decompositions of `T`.
- `Papers.«arxiv-2512.04707».transportBoundedOctFun`: isometric `ℝ`-linear transport
  `BoundedOctFun S₁ →ₗ[ℝ] BoundedOctFun S₂` along a set equality `S₁ = S₂`.
- `Papers.«arxiv-2512.04707».rightFuncCalc_eq_of_spectralDecomp_continuousOn`,
  `Papers.«arxiv-2512.04707».leftFuncCalc_eq_of_spectralDecomp_continuousOn`: **Theorem 11.3** via
  Stone–Weierstrass polynomial approximation on compact `σ(T)` for continuous functions
  `C(σ(T), 𝕆)`.
- `Papers.«arxiv-2512.04707».sum_sliceProj_fiber_eq_starProjection`,
  `Papers.«arxiv-2512.04707».kerProj_eq_starProjection`,
  `Papers.«arxiv-2512.04707».rightFuncCalc_eq_of_spectralDecomp`,
  `Papers.«arxiv-2512.04707».leftFuncCalc_eq_of_spectralDecomp`: **Theorem 11.3** in full
  generality for every bounded function `f ∈ BoundedOctFun (spectralSet lam)` (whether continuous or
  not), proved by identifying each spectral eigenspace projection and the kernel projection with the
  canonical real Hilbert-space orthogonal projection `Submodule.starProjection`.
- `Papers.«arxiv-2512.04707».reProj_leftFuncCalc_octMul_left`: **Theorem 11.2(3)** forward-order
  real-part multiplicativity `reProj (Ψ (f * g)) = reProj (Ψ f ⊚ Ψ g)` for `f ∈ Re ℛ` and
  `g ∈ ℛ`.

## Source correspondence (`arXiv:2512.04707v1`)

- Subsection 11.4 (`251103Oselfadjoint.tex:2090-2113`, `\label{thm:independence}`):
  `spectralSet_eq_of_spectralDecomp`, `rightFuncCalc_eq_of_spectralDecomp_continuousOn`,
  `leftFuncCalc_eq_of_spectralDecomp_continuousOn`, `rightFuncCalc_eq_of_spectralDecomp`,
  `leftFuncCalc_eq_of_spectralDecomp`.
- Subsection 11.3, part (3) (`251103Oselfadjoint.tex:2003-2007,2017`):
  `reProj_leftFuncCalc_octMul_left`.
-/

public section

namespace Papers.arxiv_2512_04707

open Filter TauCeti
open scoped InnerProductSpace Polynomial Topology

/-! ### Subsection 11.4: Spectral-Set Invariance, Stone–Weierstrass & Eigenspace Projections -/

section SpectralInvariance

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [OctBimodule H] [PreHilbertRightOctModule H]

private theorem sliceProj_vPos_apply_vPos_octSMulRight {κPos κKer : Type*}
    {vPos : κPos → H} (hvPos_slice : ∀ i, vPos i ∈ sliceCone H)
    {vKer : κKer → H} (hbasis : IsWeakAssocOrthonormalBasis (Sum.elim vPos vKer))
    [DecidableEq κPos] (i j : κPos) (q : DivisionOctonionReal) :
    sliceProj (vPos i) (hvPos_slice i) (vPos j ◃ q) = if i = j then vPos j ◃ q else 0 := by
  have hvPos_wao : IsWeakAssocOrthonormal vPos :=
    hbasis.isWeakAssocOrthonormal.comp Sum.inl Sum.inl_injective
  rw [sliceProj_apply, hvPos_wao.octInner_octSMulRight_right]
  split_ifs with hij
  · subst hij
    rw [hvPos_wao.isOctOrthonormal.octInner_self i, one_mul]
  · rw [hvPos_wao.isOctOrthonormal.octInner_eq_zero hij, zero_mul, octSMulRight_zero_right]

private theorem sliceProj_vPos_apply_vKer_octSMulRight {κPos κKer : Type*}
    {vPos : κPos → H} (hvPos_slice : ∀ i, vPos i ∈ sliceCone H)
    {vKer : κKer → H} (hbasis : IsWeakAssocOrthonormalBasis (Sum.elim vPos vKer))
    (i : κPos) (α : κKer) (q : DivisionOctonionReal) :
    sliceProj (vPos i) (hvPos_slice i) (vKer α ◃ q) = 0 := by
  have horth := hbasis.isWeakAssocOrthonormal.octInner_octSMulRight_right
    (Sum.inl i) (Sum.inr α) q
  have h0 : octInner (Sum.elim vPos vKer (Sum.inl i)) (Sum.elim vPos vKer (Sum.inr α)) = 0 :=
    hbasis.isWeakAssocOrthonormal.isOctOrthonormal.octInner_eq_zero (by simp)
  rw [sliceProj_apply]
  change vPos i ◃ octInner (Sum.elim vPos vKer (Sum.inl i))
      (Sum.elim vPos vKer (Sum.inr α) ◃ q) = 0
  rw [horth, h0, zero_mul, octSMulRight_zero_right]

private theorem T_vPos_octSMulRight_eq {κPos κKer : Type*}
    {T : ContinuousRightParaLinearMap H H}
    {vPos : κPos → H} (hvPos_slice : ∀ i, vPos i ∈ sliceCone H) (lam : κPos → ℝ)
    {vKer : κKer → H} (hbasis : IsWeakAssocOrthonormalBasis (Sum.elim vPos vKer))
    (hT_sum : ∀ x : H, HasSum (fun i : κPos ↦ lam i • sliceProj (vPos i) (hvPos_slice i) x) (T x))
    (j : κPos) (q : DivisionOctonionReal) :
    T (vPos j ◃ q) = lam j • (vPos j ◃ q) := by
  classical
  have hs := hT_sum (vPos j ◃ q)
  have hterm : (fun i : κPos ↦ lam i • sliceProj (vPos i) (hvPos_slice i) (vPos j ◃ q)) =
      fun i : κPos ↦ if i = j then lam j • (vPos j ◃ q) else 0 := by
    funext i
    rw [sliceProj_vPos_apply_vPos_octSMulRight hvPos_slice hbasis i j q]
    split_ifs with hij
    · subst hij; rfl
    · rw [smul_zero]
  rw [hterm] at hs
  exact hs.unique (hasSum_ite_eq j (lam j • (vPos j ◃ q)))

private theorem T_vKer_octSMulRight_eq {κPos κKer : Type*}
    {T : ContinuousRightParaLinearMap H H}
    {vPos : κPos → H} (hvPos_slice : ∀ i, vPos i ∈ sliceCone H) (lam : κPos → ℝ)
    {vKer : κKer → H} (hbasis : IsWeakAssocOrthonormalBasis (Sum.elim vPos vKer))
    (hT_sum : ∀ x : H, HasSum (fun i : κPos ↦ lam i • sliceProj (vPos i) (hvPos_slice i) x) (T x))
    (α : κKer) (q : DivisionOctonionReal) :
    T (vKer α ◃ q) = 0 := by
  have hs := hT_sum (vKer α ◃ q)
  have hterm : (fun i : κPos ↦ lam i • sliceProj (vPos i) (hvPos_slice i) (vKer α ◃ q)) =
      fun _ ↦ 0 := by
    funext i
    rw [sliceProj_vPos_apply_vKer_octSMulRight hvPos_slice hbasis i α q, smul_zero]
  rw [hterm] at hs
  exact hs.unique hasSum_zero

private theorem T_sliceProj_eq_smul {κPos κKer : Type*}
    {T : ContinuousRightParaLinearMap H H}
    {vPos : κPos → H} (hvPos_slice : ∀ i, vPos i ∈ sliceCone H) (lam : κPos → ℝ)
    {vKer : κKer → H} (hbasis : IsWeakAssocOrthonormalBasis (Sum.elim vPos vKer))
    (hT_sum : ∀ x : H, HasSum (fun i : κPos ↦ lam i • sliceProj (vPos i) (hvPos_slice i) x) (T x))
    (j : κPos) (x : H) :
    T (sliceProj (vPos j) (hvPos_slice j) x) = lam j • sliceProj (vPos j) (hvPos_slice j) x := by
  rw [sliceProj_apply]
  exact T_vPos_octSMulRight_eq hvPos_slice lam hbasis hT_sum j (octInner (vPos j) x)

variable [CompleteSpace H]

private theorem T_kerProj_eq_zero {κPos κKer : Type*}
    {T : ContinuousRightParaLinearMap H H}
    {vPos : κPos → H} (hvPos_slice : ∀ i, vPos i ∈ sliceCone H) (lam : κPos → ℝ)
    {vKer : κKer → H} (hvKer_slice : ∀ α, vKer α ∈ sliceCone H)
    (hbasis : IsWeakAssocOrthonormalBasis (Sum.elim vPos vKer))
    (hvKer_wao : IsWeakAssocOrthonormal vKer)
    (hT_sum : ∀ x : H, HasSum (fun i : κPos ↦ lam i • sliceProj (vPos i) (hvPos_slice i) x) (T x))
    (x : H) :
    T (kerProj vKer hvKer_slice hvKer_wao x) = 0 := by
  have hs := hasSum_kerProj_apply vKer hvKer_slice hvKer_wao x
  have hTs := T.toContinuousLinearMap.hasSum hs
  have hterm : (fun α : κKer ↦
      T.toContinuousLinearMap (sliceProj (vKer α) (hvKer_slice α) x)) = fun _ ↦ 0 := by
    funext α
    rw [ContinuousRightParaLinearMap.coe_toContinuousLinearMap_apply, sliceProj_apply]
    exact T_vKer_octSMulRight_eq hvPos_slice lam hbasis hT_sum α (octInner (vKer α) x)
  rw [hterm] at hTs
  exact hTs.unique hasSum_zero

private theorem sliceProj_apply_eq_zero_of_T_eq_smul {κPos κKer : Type*}
    {T : ContinuousRightParaLinearMap H H} (hsa : IsParaSelfAdjoint T)
    {vPos : κPos → H} (hvPos_slice : ∀ i, vPos i ∈ sliceCone H) (lam : κPos → ℝ)
    {vKer : κKer → H} (hbasis : IsWeakAssocOrthonormalBasis (Sum.elim vPos vKer))
    (hT_sum : ∀ x : H, HasSum (fun i : κPos ↦ lam i • sliceProj (vPos i) (hvPos_slice i) x) (T x))
    (i : κPos) {r : ℝ} {x : H} (hx_eig : T x = r • x) (hne : lam i ≠ r) :
    sliceProj (vPos i) (hvPos_slice i) x = 0 := by
  have hvPos_wao : IsWeakAssocOrthonormal vPos :=
    hbasis.isWeakAssocOrthonormal.comp Sum.inl Sum.inl_injective
  have hnorm : ‖vPos i‖ = 1 := hvPos_wao.isOctOrthonormal.norm_eq_one i
  have hL : ⟪T (sliceProj (vPos i) (hvPos_slice i) x), x⟫_ℝ =
      lam i * ⟪sliceProj (vPos i) (hvPos_slice i) x, x⟫_ℝ := by
    rw [T_sliceProj_eq_smul hvPos_slice lam hbasis hT_sum i x, real_inner_smul_left]
  have hR : ⟪T (sliceProj (vPos i) (hvPos_slice i) x), x⟫_ℝ =
      r * ⟪sliceProj (vPos i) (hvPos_slice i) x, x⟫_ℝ := by
    rw [isParaSelfAdjoint_iff_real_inner_eq.mp hsa, hx_eig, real_inner_smul_right]
  have hmul : (lam i - r) * ⟪sliceProj (vPos i) (hvPos_slice i) x, x⟫_ℝ = 0 := by linarith
  have hinner0 : ⟪sliceProj (vPos i) (hvPos_slice i) x, x⟫_ℝ = 0 :=
    (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)
  have hstar := isStarProjection_sliceProj (hvPos_slice i) hnorm
  have hnorm_sq : ‖sliceProj (vPos i) (hvPos_slice i) x‖ ^ 2 =
      ⟪sliceProj (vPos i) (hvPos_slice i) x, x⟫_ℝ := by
    rw [(real_inner_self_eq_norm_sq _).symm]
    have hproj : ⟪sliceProj (vPos i) (hvPos_slice i) x, sliceProj (vPos i) (hvPos_slice i) x⟫_ℝ =
        ⟪x, (sliceProj (vPos i) (hvPos_slice i)).toContinuousLinearMap
          ((sliceProj (vPos i) (hvPos_slice i)).toContinuousLinearMap x)⟫_ℝ :=
      isParaSelfAdjoint_iff_real_inner_eq.mp
        (isParaSelfAdjoint_sliceProj (vPos i) (hvPos_slice i)) x _
    have hidemp :
        (sliceProj (vPos i) (hvPos_slice i)).toContinuousLinearMap
          ((sliceProj (vPos i) (hvPos_slice i)).toContinuousLinearMap x) =
        sliceProj (vPos i) (hvPos_slice i) x :=
      congr_arg (fun L : H →L[ℝ] H ↦ L x) hstar.isIdempotentElem.eq
    rw [hproj, hidemp, real_inner_comm]
  rw [hinner0, sq_eq_zero_iff] at hnorm_sq
  exact norm_eq_zero.mp hnorm_sq

private theorem eigenvalue_iff_mem_range_of_spectralDecomp {κPos κKer : Type*}
    {T : ContinuousRightParaLinearMap H H}
    {vPos : κPos → H} (hvPos_slice : ∀ i, vPos i ∈ sliceCone H) (lam : κPos → ℝ)
    {vKer : κKer → H} (hvKer_slice : ∀ α, vKer α ∈ sliceCone H)
    (hbasis : IsWeakAssocOrthonormalBasis (Sum.elim vPos vKer))
    (hsa : IsParaSelfAdjoint T)
    (hT_sum : ∀ x : H, HasSum (fun i : κPos ↦ lam i • sliceProj (vPos i) (hvPos_slice i) x) (T x))
    {r : ℝ} (hr : r ≠ 0) :
    Module.End.HasEigenvalue T.toContinuousLinearMap.toLinearMap r ↔ r ∈ Set.range lam := by
  classical
  have hvPos_wao : IsWeakAssocOrthonormal vPos :=
    hbasis.isWeakAssocOrthonormal.comp Sum.inl Sum.inl_injective
  have hvKer_wao : IsWeakAssocOrthonormal vKer :=
    hbasis.isWeakAssocOrthonormal.comp Sum.inr Sum.inr_injective
  constructor
  · intro hEig
    obtain ⟨x, hx⟩ := hEig.exists_hasEigenvector
    have hx_ne : x ≠ 0 := hx.right
    have hTx : T x = r • x := hx.apply_eq_smul
    by_contra hnot_mem
    have hproj0 : ∀ i : κPos, sliceProj (vPos i) (hvPos_slice i) x = 0 := fun i ↦
      sliceProj_apply_eq_zero_of_T_eq_smul hsa hvPos_slice lam hbasis hT_sum i hTx
        (fun hlam ↦ hnot_mem ⟨i, hlam⟩)
    have hsum := kerProj_add_tsum_sliceProj hvPos_slice hvKer_slice hbasis hvKer_wao x
    have htsum0 : (∑' i : κPos, sliceProj (vPos i) (hvPos_slice i) x) = 0 := by
      simp [hproj0]
    rw [htsum0, add_zero] at hsum
    have hT0 : T x = 0 := by
      rw [← hsum]
      exact T_kerProj_eq_zero hvPos_slice lam hvKer_slice hbasis hvKer_wao hT_sum x
    rw [hT0] at hTx
    exact hx_ne ((smul_eq_zero.mp hTx.symm).resolve_left hr)
  · rintro ⟨i, rfl⟩
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hvPos_wao.isOctOrthonormal.ne_zero i⟩
    rw [Module.End.mem_eigenspace_iff]
    change T (vPos i) = lam i • vPos i
    simpa only [octSMulRight_one] using
      T_vPos_octSMulRight_eq hvPos_slice lam hbasis hT_sum i 1

/-- Spectral-set invariance (`251103Oselfadjoint.tex:1944,2095-2113`): any two spectral
decompositions of a para-linear self-adjoint operator `T` have the exact same spectral set
`spectralSet lam₁ = spectralSet lam₂`. -/
theorem spectralSet_eq_of_spectralDecomp {κPos₁ κKer₁ κPos₂ κKer₂ : Type*}
    {T : ContinuousRightParaLinearMap H H} (hsa : IsParaSelfAdjoint T)
    {vPos₁ : κPos₁ → H} (hvPos₁_slice : ∀ i, vPos₁ i ∈ sliceCone H) (lam₁ : κPos₁ → ℝ)
    {vKer₁ : κKer₁ → H} (hvKer₁_slice : ∀ α, vKer₁ α ∈ sliceCone H)
    (hbasis₁ : IsWeakAssocOrthonormalBasis (Sum.elim vPos₁ vKer₁))
    (hT_sum₁ : ∀ x : H, HasSum (fun i : κPos₁ ↦ lam₁ i • sliceProj (vPos₁ i) (hvPos₁_slice i) x)
      (T x))
    {vPos₂ : κPos₂ → H} (hvPos₂_slice : ∀ i, vPos₂ i ∈ sliceCone H) (lam₂ : κPos₂ → ℝ)
    {vKer₂ : κKer₂ → H} (hvKer₂_slice : ∀ α, vKer₂ α ∈ sliceCone H)
    (hbasis₂ : IsWeakAssocOrthonormalBasis (Sum.elim vPos₂ vKer₂))
    (hT_sum₂ : ∀ x : H, HasSum (fun i : κPos₂ ↦ lam₂ i • sliceProj (vPos₂ i) (hvPos₂_slice i) x)
      (T x)) :
    spectralSet lam₁ = spectralSet lam₂ := by
  ext r
  rw [mem_spectralSet_iff, mem_spectralSet_iff]
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · simp only [hr, false_or]
    rw [← eigenvalue_iff_mem_range_of_spectralDecomp hvPos₁_slice lam₁ hvKer₁_slice hbasis₁
        hsa hT_sum₁ hr,
      eigenvalue_iff_mem_range_of_spectralDecomp hvPos₂_slice lam₂ hvKer₂_slice hbasis₂
        hsa hT_sum₂ hr]

/-! ### Theorem 11.3 on `C(σ(T), 𝕆)` via Stone–Weierstrass Polynomial Approximation -/

/-- Canonical isometric `ℝ`-linear transport `BoundedOctFun S₁ →ₗ[ℝ] BoundedOctFun S₂` along
a set equality `hS : S₁ = S₂`. -/
@[expose] noncomputable def transportBoundedOctFun {S₁ S₂ : Set ℝ} (hS : S₁ = S₂) :
    BoundedOctFun S₁ →ₗ[ℝ] BoundedOctFun S₂ where
  toFun f := BoundedOctFun.mkOfBound (fun q ↦ f ⟨q.1, hS ▸ q.2⟩) ‖f‖ fun q ↦
    BoundedOctFun.norm_apply_le f ⟨q.1, hS ▸ q.2⟩
  map_add' f₁ f₂ := lp.ext (funext fun q ↦ by
    simp only [BoundedOctFun.coe_mkOfBound, lp.coeFn_add, Pi.add_apply])
  map_smul' r f := lp.ext (funext fun q ↦ by
    simp only [BoundedOctFun.coe_mkOfBound, lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply])

@[simp] theorem coe_transportBoundedOctFun {S₁ S₂ : Set ℝ} (hS : S₁ = S₂)
    (f : BoundedOctFun S₁) (q : S₂) :
    transportBoundedOctFun hS f q = f ⟨q.1, hS ▸ q.2⟩ := rfl

theorem norm_transportBoundedOctFun {S₁ S₂ : Set ℝ} (hS : S₁ = S₂)
    (f : BoundedOctFun S₁) :
    ‖transportBoundedOctFun hS f‖ = ‖f‖ := by
  refine le_antisymm ?_ ?_
  · exact BoundedOctFun.norm_le_of_forall (norm_nonneg f) fun q ↦ by
      rw [coe_transportBoundedOctFun]
      exact BoundedOctFun.norm_apply_le f _
  · exact BoundedOctFun.norm_le_of_forall (norm_nonneg _) fun q ↦ by
      have h := BoundedOctFun.norm_apply_le (transportBoundedOctFun hS f) ⟨q.1, hS ▸ q.2⟩
      simpa [coe_transportBoundedOctFun] using h

private theorem transportBoundedOctFun_mem_reSubmodule {S₁ S₂ : Set ℝ} (hS : S₁ = S₂)
    {f : BoundedOctFun S₁} (hf : f ∈ reSubmodule (BoundedOctFun S₁)) :
    transportBoundedOctFun hS f ∈ reSubmodule (BoundedOctFun S₂) := by
  rw [BoundedOctFun.mem_reSubmodule_iff] at hf ⊢
  intro q
  rw [coe_transportBoundedOctFun]
  exact hf ⟨q.1, hS ▸ q.2⟩

private theorem transportBoundedOctFun_coord {S₁ S₂ : Set ℝ} (hS : S₁ = S₂)
    (f : BoundedOctFun S₁) (k : Fin 8) :
    transportBoundedOctFun hS (BoundedOctFun.coord f k) =
      BoundedOctFun.coord (transportBoundedOctFun hS f) k :=
  lp.ext (funext fun q ↦ by
    simp only [coe_transportBoundedOctFun, BoundedOctFun.coe_coord])

private theorem rightFuncCalc_eq_of_spectralDecomp_continuousReal {κPos₁ κKer₁ κPos₂ κKer₂ : Type*}
    {T : ContinuousRightParaLinearMap H H} (hsa : IsParaSelfAdjoint T)
    {vPos₁ : κPos₁ → H} (hvPos₁_slice : ∀ i, vPos₁ i ∈ sliceCone H) (lam₁ : κPos₁ → ℝ)
    {vKer₁ : κKer₁ → H} (hvKer₁_slice : ∀ α, vKer₁ α ∈ sliceCone H)
    (hbasis₁ : IsWeakAssocOrthonormalBasis (Sum.elim vPos₁ vKer₁))
    (hvKer₁_wao : IsWeakAssocOrthonormal vKer₁ :=
      hbasis₁.isWeakAssocOrthonormal.comp Sum.inr Sum.inr_injective)
    (htend₁ : Tendsto lam₁ cofinite (𝓝 0))
    (hvPos₁_eig : ∀ i, T (vPos₁ i) = lam₁ i • vPos₁ i)
    (hT_sum₁ : ∀ x : H, HasSum (fun i : κPos₁ ↦ lam₁ i • sliceProj (vPos₁ i) (hvPos₁_slice i) x)
      (T x))
    {vPos₂ : κPos₂ → H} (hvPos₂_slice : ∀ i, vPos₂ i ∈ sliceCone H) (lam₂ : κPos₂ → ℝ)
    {vKer₂ : κKer₂ → H} (hvKer₂_slice : ∀ α, vKer₂ α ∈ sliceCone H)
    (hbasis₂ : IsWeakAssocOrthonormalBasis (Sum.elim vPos₂ vKer₂))
    (hvKer₂_wao : IsWeakAssocOrthonormal vKer₂ :=
      hbasis₂.isWeakAssocOrthonormal.comp Sum.inr Sum.inr_injective)
    (htend₂ : Tendsto lam₂ cofinite (𝓝 0))
    (hvPos₂_eig : ∀ i, T (vPos₂ i) = lam₂ i • vPos₂ i)
    (hT_sum₂ : ∀ x : H, HasSum (fun i : κPos₂ ↦ lam₂ i • sliceProj (vPos₂ i) (hvPos₂_slice i) x)
      (T x))
    (hS : spectralSet lam₁ = spectralSet lam₂)
    (f : BoundedOctFun (spectralSet lam₁))
    (hf_re : f ∈ reSubmodule (BoundedOctFun (spectralSet lam₁)))
    (gfn : ℝ → ℝ)
    (hg_eq : ∀ q : spectralSet lam₁, gfn q.1 = octRe (f q))
    (hf_cont : ContinuousOn gfn (spectralSet lam₁)) :
    rightFuncCalc hvPos₁_slice lam₁ hvKer₁_slice hbasis₁ hvKer₁_wao f =
      rightFuncCalc hvPos₂_slice lam₂ hvKer₂_slice hbasis₂ hvKer₂_wao
        (transportBoundedOctFun hS f) := by
  have hcomp₁ : IsCompact (spectralSet lam₁) := isCompact_spectralSet htend₁
  have : CompactSpace (spectralSet lam₁) := isCompact_iff_compactSpace.mp hcomp₁
  have hg_cont : Continuous ((spectralSet lam₁).domRestrict gfn) :=
    continuousOn_iff_continuous_domRestrict.mp hf_cont
  let Φ₁ := rightFuncCalc hvPos₁_slice lam₁ hvKer₁_slice hbasis₁ hvKer₁_wao
  let Φ₂ := rightFuncCalc hvPos₂_slice lam₂ hvKer₂_slice hbasis₂ hvKer₂_wao
  have hbd₁ : Bornology.IsBounded (spectralSet lam₁) := isBounded_spectralSet htend₁
  have hbd₂ : Bornology.IsBounded (spectralSet lam₂) := isBounded_spectralSet htend₂
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨pg, hpg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    (polynomialFunctions (spectralSet lam₁))
    (polynomialFunctions_separatesPoints (spectralSet lam₁))
    ((spectralSet lam₁).domRestrict gfn) hg_cont (ε / 2) hε2
  have hpg_mem : (pg : C(spectralSet lam₁, ℝ)) ∈ (polynomialFunctions (spectralSet lam₁) : Set _) :=
    pg.2
  rw [polynomialFunctions_coe, Set.mem_range] at hpg_mem
  obtain ⟨P, hP⟩ := hpg_mem
  have hP_eval : ∀ q : spectralSet lam₁, |P.eval q.1 - octRe (f q)| < ε / 2 := fun q ↦ by
    have hq := hpg q
    have hPq : (Polynomial.toContinuousMapOnAlgHom (spectralSet lam₁) P) q = P.eval q.1 := rfl
    have h1 : (pg : C(spectralSet lam₁, ℝ)) q = P.eval q.1 := by
      have hc := ContinuousMap.congr_fun hP q
      simpa [hPq] using hc.symm
    have h2 : (spectralSet lam₁).domRestrict gfn q = octRe (f q) := hg_eq q
    rwa [h1, h2, Real.norm_eq_abs] at hq
  let C₁ : ℝ := ‖f‖ + ε / 2
  have hC₁ : ∀ q : spectralSet lam₁, |P.eval q.1| ≤ C₁ := fun q ↦ by
    have hfq : |octRe (f q)| ≤ ‖f‖ :=
      (Real.norm_eq_abs _).symm.trans_le ((norm_octRe_le _).trans (BoundedOctFun.norm_apply_le f q))
    calc |P.eval q.1|
        = |(P.eval q.1 - octRe (f q)) + octRe (f q)| := by ring_nf
      _ ≤ |P.eval q.1 - octRe (f q)| + |octRe (f q)| := abs_add_le _ _
      _ ≤ ε / 2 + ‖f‖ := add_le_add (hP_eval q).le hfq
      _ = C₁ := add_comm _ _
  have hC₂ : ∀ q : spectralSet lam₂, |P.eval q.1| ≤ C₁ := fun q ↦ hC₁ ⟨q.1, hS.symm ▸ q.2⟩
  let p₁ : BoundedOctFun (spectralSet lam₁) :=
    BoundedOctFun.ofRealFun (fun q : spectralSet lam₁ ↦ P.eval q.1) C₁ hC₁
  let p₂ : BoundedOctFun (spectralSet lam₂) :=
    BoundedOctFun.ofRealFun (fun q : spectralSet lam₂ ↦ P.eval q.1) C₁ hC₂
  have hp₁_re : p₁ ∈ reSubmodule (BoundedOctFun (spectralSet lam₁)) :=
    BoundedOctFun.mem_reSubmodule_ofRealFun _ _ _
  have hp₂_re : p₂ ∈ reSubmodule (BoundedOctFun (spectralSet lam₂)) :=
    BoundedOctFun.mem_reSubmodule_ofRealFun _ _ _
  have hp_tr : transportBoundedOctFun hS p₁ = p₂ := lp.ext (funext fun q ↦ by
    simp only [coe_transportBoundedOctFun, BoundedOctFun.coe_ofRealFun, p₁, p₂])
  have hΦ_poly : Φ₁ p₁ = Φ₂ p₂ := by
    rw [rightFuncCalc_poly hvPos₁_slice lam₁ hvKer₁_slice hbasis₁ hvKer₁_wao hsa hvPos₁_eig
        hT_sum₁ hbd₁ P C₁ hC₁,
      rightFuncCalc_poly hvPos₂_slice lam₂ hvKer₂_slice hbasis₂ hvKer₂_wao hsa hvPos₂_eig
        hT_sum₂ hbd₂ P C₁ hC₂]
  have hp_dist₁ : ‖p₁ - f‖ ≤ ε / 2 := by
    refine BoundedOctFun.norm_le_of_forall hε2.le fun q ↦ ?_
    have h1 : ‖(1 : DivisionOctonionReal)‖ = 1 := by rw [← octBasis_zero]; exact norm_octBasis 0
    rw [lp.coeFn_sub, Pi.sub_apply, BoundedOctFun.coe_ofRealFun,
      BoundedOctFun.apply_eq_octRe_smul_one_of_mem_reSubmodule hf_re q,
      ← sub_smul, norm_smul, Real.norm_eq_abs, h1, mul_one]
    exact (hP_eval q).le
  have hp_dist₂ : ‖p₂ - transportBoundedOctFun hS f‖ ≤ ε / 2 := by
    rw [← hp_tr, ← map_sub, norm_transportBoundedOctFun]
    exact hp_dist₁
  have hf_tr_re : transportBoundedOctFun hS f ∈ reSubmodule (BoundedOctFun (spectralSet lam₂)) :=
    transportBoundedOctFun_mem_reSubmodule hS hf_re
  have hΦ₁_le : ‖Φ₁ p₁ - Φ₁ f‖ ≤ ε / 2 := by
    rw [← map_sub]
    exact (norm_rightFuncCalc_le_of_mem_reSubmodule hvPos₁_slice lam₁ hvKer₁_slice hbasis₁
      hvKer₁_wao (Submodule.sub_mem _ hp₁_re hf_re)).trans hp_dist₁
  have hΦ₂_le : ‖Φ₂ p₂ - Φ₂ (transportBoundedOctFun hS f)‖ ≤ ε / 2 := by
    rw [← map_sub]
    exact (norm_rightFuncCalc_le_of_mem_reSubmodule hvPos₂_slice lam₂ hvKer₂_slice hbasis₂
      hvKer₂_wao (Submodule.sub_mem _ hp₂_re hf_tr_re)).trans hp_dist₂
  rw [dist_eq_norm]
  calc ‖Φ₁ f - Φ₂ (transportBoundedOctFun hS f)‖
      = ‖(Φ₁ f - Φ₁ p₁) + (Φ₂ p₂ - Φ₂ (transportBoundedOctFun hS f))‖ := by
          rw [hΦ_poly]; abel_nf
    _ ≤ ‖Φ₁ f - Φ₁ p₁‖ + ‖Φ₂ p₂ - Φ₂ (transportBoundedOctFun hS f)‖ := norm_add_le _ _
    _ = ‖Φ₁ p₁ - Φ₁ f‖ + ‖Φ₂ p₂ - Φ₂ (transportBoundedOctFun hS f)‖ := by rw [norm_sub_rev]
    _ ≤ ε / 2 + ε / 2 := add_le_add hΦ₁_le hΦ₂_le
    _ = ε := add_halves ε

/-- **Theorem 11.3 (Stone–Weierstrass continuous specialization)**
(`251103Oselfadjoint.tex:2095-2113`, `\label{thm:independence}`): for any continuous
octonion-valued function `f ∈ C(σ(T), 𝕆)`, `Φ(f)` is independent of the choice of spectral
decomposition of `T` via Stone–Weierstrass polynomial approximation on the compact spectral set
`σ(T)`. -/
theorem rightFuncCalc_eq_of_spectralDecomp_continuousOn {κPos₁ κKer₁ κPos₂ κKer₂ : Type*}
    {T : ContinuousRightParaLinearMap H H} (hsa : IsParaSelfAdjoint T)
    {vPos₁ : κPos₁ → H} (hvPos₁_slice : ∀ i, vPos₁ i ∈ sliceCone H) (lam₁ : κPos₁ → ℝ)
    {vKer₁ : κKer₁ → H} (hvKer₁_slice : ∀ α, vKer₁ α ∈ sliceCone H)
    (hbasis₁ : IsWeakAssocOrthonormalBasis (Sum.elim vPos₁ vKer₁))
    (hvKer₁_wao : IsWeakAssocOrthonormal vKer₁ :=
      hbasis₁.isWeakAssocOrthonormal.comp Sum.inr Sum.inr_injective)
    (htend₁ : Tendsto lam₁ cofinite (𝓝 0))
    (hvPos₁_eig : ∀ i, T (vPos₁ i) = lam₁ i • vPos₁ i)
    (hT_sum₁ : ∀ x : H, HasSum (fun i : κPos₁ ↦ lam₁ i • sliceProj (vPos₁ i) (hvPos₁_slice i) x)
      (T x))
    {vPos₂ : κPos₂ → H} (hvPos₂_slice : ∀ i, vPos₂ i ∈ sliceCone H) (lam₂ : κPos₂ → ℝ)
    {vKer₂ : κKer₂ → H} (hvKer₂_slice : ∀ α, vKer₂ α ∈ sliceCone H)
    (hbasis₂ : IsWeakAssocOrthonormalBasis (Sum.elim vPos₂ vKer₂))
    (hvKer₂_wao : IsWeakAssocOrthonormal vKer₂ :=
      hbasis₂.isWeakAssocOrthonormal.comp Sum.inr Sum.inr_injective)
    (htend₂ : Tendsto lam₂ cofinite (𝓝 0))
    (hvPos₂_eig : ∀ i, T (vPos₂ i) = lam₂ i • vPos₂ i)
    (hT_sum₂ : ∀ x : H, HasSum (fun i : κPos₂ ↦ lam₂ i • sliceProj (vPos₂ i) (hvPos₂_slice i) x)
      (T x))
    (hS : spectralSet lam₁ = spectralSet lam₂ :=
      spectralSet_eq_of_spectralDecomp hsa hvPos₁_slice lam₁ hvKer₁_slice hbasis₁ hT_sum₁
        hvPos₂_slice lam₂ hvKer₂_slice hbasis₂ hT_sum₂)
    (f : ℝ → DivisionOctonionReal)
    (hf_cont₁ : ContinuousOn f (spectralSet lam₁)) :
    rightFuncCalc hvPos₁_slice lam₁ hvKer₁_slice hbasis₁ hvKer₁_wao
        (BoundedOctFun.ofContinuousOn (isCompact_spectralSet htend₁) f hf_cont₁) =
      rightFuncCalc hvPos₂_slice lam₂ hvKer₂_slice hbasis₂ hvKer₂_wao
        (BoundedOctFun.ofContinuousOn (isCompact_spectralSet htend₂) f (hS ▸ hf_cont₁)) := by
  let f₁ := BoundedOctFun.ofContinuousOn (isCompact_spectralSet htend₁) f hf_cont₁
  let f₂ := BoundedOctFun.ofContinuousOn (isCompact_spectralSet htend₂) f (hS ▸ hf_cont₁)
  have hf_tr : transportBoundedOctFun hS f₁ = f₂ := lp.ext (funext fun q ↦ by
    simp only [coe_transportBoundedOctFun, f₁, f₂, BoundedOctFun.coe_ofContinuousOn])
  change rightFuncCalc hvPos₁_slice lam₁ hvKer₁_slice hbasis₁ hvKer₁_wao f₁ =
    rightFuncCalc hvPos₂_slice lam₂ hvKer₂_slice hbasis₂ hvKer₂_wao f₂
  rw [← hf_tr]
  rw [rightFuncCalc_eq_sum_coord hvPos₁_slice lam₁ hvKer₁_slice hbasis₁ hvKer₁_wao f₁,
    rightFuncCalc_eq_sum_coord hvPos₂_slice lam₂ hvKer₂_slice hbasis₂ hvKer₂_wao
      (transportBoundedOctFun hS f₁)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← transportBoundedOctFun_coord hS f₁ k]
  refine congrArg (· ◃ octBasis k) ?_
  exact rightFuncCalc_eq_of_spectralDecomp_continuousReal hsa hvPos₁_slice lam₁ hvKer₁_slice
    hbasis₁ hvKer₁_wao htend₁ hvPos₁_eig hT_sum₁ hvPos₂_slice lam₂ hvKer₂_slice hbasis₂
    hvKer₂_wao htend₂ hvPos₂_eig hT_sum₂ hS (BoundedOctFun.coord f₁ k)
    (BoundedOctFun.mem_reSubmodule_coord f₁ k)
    (fun q : ℝ ↦ octRe (f q * star (octBasis k)))
    (fun q ↦ by simp only [BoundedOctFun.coe_coord, octRe_smul_one, f₁,
      BoundedOctFun.coe_ofContinuousOn])
    (continuous_octRe.comp_continuousOn (hf_cont₁.mul continuousOn_const))

/-- **Theorem 11.3 (Stone–Weierstrass continuous specialization for `Ψ`)**
(`251103Oselfadjoint.tex:2095-2113`, `\label{thm:independence}`). -/
theorem leftFuncCalc_eq_of_spectralDecomp_continuousOn {κPos₁ κKer₁ κPos₂ κKer₂ : Type*}
    {T : ContinuousRightParaLinearMap H H} (hsa : IsParaSelfAdjoint T)
    {vPos₁ : κPos₁ → H} (hvPos₁_slice : ∀ i, vPos₁ i ∈ sliceCone H) (lam₁ : κPos₁ → ℝ)
    {vKer₁ : κKer₁ → H} (hvKer₁_slice : ∀ α, vKer₁ α ∈ sliceCone H)
    (hbasis₁ : IsWeakAssocOrthonormalBasis (Sum.elim vPos₁ vKer₁))
    (hvKer₁_wao : IsWeakAssocOrthonormal vKer₁ :=
      hbasis₁.isWeakAssocOrthonormal.comp Sum.inr Sum.inr_injective)
    (htend₁ : Tendsto lam₁ cofinite (𝓝 0))
    (hvPos₁_eig : ∀ i, T (vPos₁ i) = lam₁ i • vPos₁ i)
    (hT_sum₁ : ∀ x : H, HasSum (fun i : κPos₁ ↦ lam₁ i • sliceProj (vPos₁ i) (hvPos₁_slice i) x)
      (T x))
    {vPos₂ : κPos₂ → H} (hvPos₂_slice : ∀ i, vPos₂ i ∈ sliceCone H) (lam₂ : κPos₂ → ℝ)
    {vKer₂ : κKer₂ → H} (hvKer₂_slice : ∀ α, vKer₂ α ∈ sliceCone H)
    (hbasis₂ : IsWeakAssocOrthonormalBasis (Sum.elim vPos₂ vKer₂))
    (hvKer₂_wao : IsWeakAssocOrthonormal vKer₂ :=
      hbasis₂.isWeakAssocOrthonormal.comp Sum.inr Sum.inr_injective)
    (htend₂ : Tendsto lam₂ cofinite (𝓝 0))
    (hvPos₂_eig : ∀ i, T (vPos₂ i) = lam₂ i • vPos₂ i)
    (hT_sum₂ : ∀ x : H, HasSum (fun i : κPos₂ ↦ lam₂ i • sliceProj (vPos₂ i) (hvPos₂_slice i) x)
      (T x))
    (hS : spectralSet lam₁ = spectralSet lam₂ :=
      spectralSet_eq_of_spectralDecomp hsa hvPos₁_slice lam₁ hvKer₁_slice hbasis₁ hT_sum₁
        hvPos₂_slice lam₂ hvKer₂_slice hbasis₂ hT_sum₂)
    (f : ℝ → DivisionOctonionReal)
    (hf_cont₁ : ContinuousOn f (spectralSet lam₁)) :
    leftFuncCalc hvPos₁_slice lam₁ hvKer₁_slice hbasis₁ hvKer₁_wao
        (BoundedOctFun.ofContinuousOn (isCompact_spectralSet htend₁) f hf_cont₁) =
      leftFuncCalc hvPos₂_slice lam₂ hvKer₂_slice hbasis₂ hvKer₂_wao
        (BoundedOctFun.ofContinuousOn (isCompact_spectralSet htend₂) f (hS ▸ hf_cont₁)) := by
  let f₁ := BoundedOctFun.ofContinuousOn (isCompact_spectralSet htend₁) f hf_cont₁
  let f₂ := BoundedOctFun.ofContinuousOn (isCompact_spectralSet htend₂) f (hS ▸ hf_cont₁)
  have hf_tr : transportBoundedOctFun hS f₁ = f₂ := lp.ext (funext fun q ↦ by
    simp only [coe_transportBoundedOctFun, f₁, f₂, BoundedOctFun.coe_ofContinuousOn])
  change leftFuncCalc hvPos₁_slice lam₁ hvKer₁_slice hbasis₁ hvKer₁_wao f₁ =
    leftFuncCalc hvPos₂_slice lam₂ hvKer₂_slice hbasis₂ hvKer₂_wao f₂
  rw [← hf_tr]
  rw [leftFuncCalc_eq_sum_coord hvPos₁_slice lam₁ hvKer₁_slice hbasis₁ hvKer₁_wao f₁,
    leftFuncCalc_eq_sum_coord hvPos₂_slice lam₂ hvKer₂_slice hbasis₂ hvKer₂_wao
      (transportBoundedOctFun hS f₁)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← transportBoundedOctFun_coord hS f₁ k]
  refine congrArg (octBasis k ▹ ·) ?_
  rw [← rightFuncCalc_eq_leftFuncCalc_of_mem_reSubmodule hvPos₁_slice lam₁ hvKer₁_slice hbasis₁
      hvKer₁_wao (BoundedOctFun.mem_reSubmodule_coord f₁ k),
    ← rightFuncCalc_eq_leftFuncCalc_of_mem_reSubmodule hvPos₂_slice lam₂ hvKer₂_slice hbasis₂
      hvKer₂_wao
      (transportBoundedOctFun_mem_reSubmodule hS (BoundedOctFun.mem_reSubmodule_coord f₁ k))]
  exact rightFuncCalc_eq_of_spectralDecomp_continuousReal hsa hvPos₁_slice lam₁ hvKer₁_slice
    hbasis₁ hvKer₁_wao htend₁ hvPos₁_eig hT_sum₁ hvPos₂_slice lam₂ hvKer₂_slice hbasis₂
    hvKer₂_wao htend₂ hvPos₂_eig hT_sum₂ hS (BoundedOctFun.coord f₁ k)
    (BoundedOctFun.mem_reSubmodule_coord f₁ k)
    (fun q : ℝ ↦ octRe (f q * star (octBasis k)))
    (fun q ↦ by simp only [BoundedOctFun.coe_coord, octRe_smul_one, f₁,
      BoundedOctFun.coe_ofContinuousOn])
    (continuous_octRe.comp_continuousOn (hf_cont₁.mul continuousOn_const))

/-! ### Full Theorem 11.3 via Canonical Eigenspace Projections `Submodule.starProjection` -/

private theorem hasSum_sliceProj_add_kerProj {κPos κKer : Type*}
    {vPos : κPos → H} (hvPos_slice : ∀ i, vPos i ∈ sliceCone H)
    {vKer : κKer → H} (hvKer_slice : ∀ α, vKer α ∈ sliceCone H)
    (hbasis : IsWeakAssocOrthonormalBasis (Sum.elim vPos vKer))
    (hvKer_wao : IsWeakAssocOrthonormal vKer) (x : H) :
    HasSum (fun i : κPos ↦ sliceProj (vPos i) (hvPos_slice i) x)
      (x - kerProj vKer hvKer_slice hvKer_wao x) := by
  have hsum_one := hasSum_rightFuncCalc hvPos_slice (fun _ : κPos ↦ (1 : ℝ)) hvKer_slice
    hbasis hvKer_wao BoundedOctFun.one x
  have h1 : rightFuncCalc hvPos_slice (fun _ : κPos ↦ (1 : ℝ)) hvKer_slice hbasis hvKer_wao
      BoundedOctFun.one = ContinuousRightParaLinearMap.id H :=
    rightFuncCalc_one hvPos_slice _ hvKer_slice hbasis hvKer_wao
  simpa only [h1, BoundedOctFun.coe_one, octSMulRight_one,
    ContinuousRightParaLinearMap.id_apply] using hsum_one

private theorem kerProj_apply_T {κPos κKer : Type*}
    {T : ContinuousRightParaLinearMap H H} (hsa : IsParaSelfAdjoint T)
    {vPos : κPos → H} (hvPos_slice : ∀ i, vPos i ∈ sliceCone H) (lam : κPos → ℝ)
    {vKer : κKer → H} (hvKer_slice : ∀ α, vKer α ∈ sliceCone H)
    (hbasis : IsWeakAssocOrthonormalBasis (Sum.elim vPos vKer))
    (hvKer_wao : IsWeakAssocOrthonormal vKer)
    (hT_sum : ∀ x : H, HasSum (fun i : κPos ↦ lam i • sliceProj (vPos i) (hvPos_slice i) x) (T x))
    (x : H) :
    kerProj vKer hvKer_slice hvKer_wao (T x) = 0 := by
  refine ext_inner_right ℝ fun y ↦ ?_
  calc ⟪kerProj vKer hvKer_slice hvKer_wao (T x), y⟫_ℝ
      = ⟪T x, kerProj vKer hvKer_slice hvKer_wao y⟫_ℝ :=
          isParaSelfAdjoint_iff_real_inner_eq.mp
            ((isParaSelfAdjoint_def _).mpr (kerProj_adjoint vKer hvKer_slice hvKer_wao)) (T x) y
    _ = ⟪x, T (kerProj vKer hvKer_slice hvKer_wao y)⟫_ℝ :=
          isParaSelfAdjoint_iff_real_inner_eq.mp hsa x _
    _ = ⟪x, 0⟫_ℝ := by rw [T_kerProj_eq_zero hvPos_slice lam hvKer_slice hbasis hvKer_wao hT_sum y]
    _ = ⟪0, y⟫_ℝ := by simp

private theorem sliceProj_apply_eq_zero_of_mem_ker {κPos κKer : Type*}
    {T : ContinuousRightParaLinearMap H H} (hsa : IsParaSelfAdjoint T)
    {vPos : κPos → H} (hvPos_slice : ∀ i, vPos i ∈ sliceCone H) (lam : κPos → ℝ)
    (hlam_ne : ∀ i, lam i ≠ 0)
    {vKer : κKer → H} (hbasis : IsWeakAssocOrthonormalBasis (Sum.elim vPos vKer))
    (hT_sum : ∀ x : H, HasSum (fun i : κPos ↦ lam i • sliceProj (vPos i) (hvPos_slice i) x) (T x))
    (i : κPos) {x : H} (hx_ker : T x = 0) :
    sliceProj (vPos i) (hvPos_slice i) x = 0 :=
  sliceProj_apply_eq_zero_of_T_eq_smul hsa hvPos_slice lam hbasis hT_sum i
    (by rw [hx_ker, zero_smul]) (hlam_ne i)

/-- Canonical identification of the kernel projection `kerProj vKer ... x` with Mathlib's
orthogonal projection `(octEigenspace T 0).starProjection x` onto `ker T`. -/
theorem kerProj_eq_starProjection {κPos κKer : Type*}
    {T : ContinuousRightParaLinearMap H H} (hsa : IsParaSelfAdjoint T)
    {vPos : κPos → H} (hvPos_slice : ∀ i, vPos i ∈ sliceCone H) (lam : κPos → ℝ)
    (hlam_ne : ∀ i, lam i ≠ 0)
    {vKer : κKer → H} (hvKer_slice : ∀ α, vKer α ∈ sliceCone H)
    (hbasis : IsWeakAssocOrthonormalBasis (Sum.elim vPos vKer))
    (hvKer_wao : IsWeakAssocOrthonormal vKer :=
      hbasis.isWeakAssocOrthonormal.comp Sum.inr Sum.inr_injective)
    (hT_sum : ∀ x : H, HasSum (fun i : κPos ↦ lam i • sliceProj (vPos i) (hvPos_slice i) x) (T x))
    (x : H) :
    let : (octEigenspace T 0).HasOrthogonalProjection :=
      (Submodule.hasOrthogonalProjection_iff_isClosed).mpr (isClosed_octEigenspace T 0)
    kerProj vKer hvKer_slice hvKer_wao x = (octEigenspace T 0).starProjection x := by
  have : (octEigenspace T 0).HasOrthogonalProjection :=
    (Submodule.hasOrthogonalProjection_iff_isClosed).mpr (isClosed_octEigenspace T 0)
  let P0x := kerProj vKer hvKer_slice hvKer_wao x
  have hP0_mem : P0x ∈ octEigenspace T 0 := by
    rw [mem_octEigenspace_iff, octSMulRight_zero_right]
    exact T_kerProj_eq_zero hvPos_slice lam hvKer_slice hbasis hvKer_wao hT_sum x
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero hP0_mem fun w hw ↦ ?_).symm
  rw [mem_octEigenspace_iff, octSMulRight_zero_right] at hw
  have hPw : kerProj vKer hvKer_slice hvKer_wao w = w := by
    have hs := hasSum_sliceProj_add_kerProj hvPos_slice hvKer_slice hbasis hvKer_wao w
    have hterm : (fun i : κPos ↦ sliceProj (vPos i) (hvPos_slice i) w) = fun _ ↦ 0 :=
      funext fun i ↦ sliceProj_apply_eq_zero_of_mem_ker hsa hvPos_slice lam hlam_ne hbasis
        hT_sum i hw
    rw [hterm] at hs
    have h0 := hs.unique hasSum_zero
    exact (eq_of_sub_eq_zero h0).symm
  have hker_sa : IsParaSelfAdjoint (kerProj vKer hvKer_slice hvKer_wao) :=
    (isParaSelfAdjoint_def _).mpr (kerProj_adjoint vKer hvKer_slice hvKer_wao)
  have hP0_idemp : kerProj vKer hvKer_slice hvKer_wao (x - P0x) = 0 := by
    rw [map_sub]
    have hP0x : kerProj vKer hvKer_slice hvKer_wao P0x = P0x := by
      have hs := hasSum_sliceProj_add_kerProj hvPos_slice hvKer_slice hbasis hvKer_wao P0x
      have hterm : (fun i : κPos ↦ sliceProj (vPos i) (hvPos_slice i) P0x) = fun _ ↦ 0 :=
        funext fun i ↦ sliceProj_apply_eq_zero_of_mem_ker hsa hvPos_slice lam hlam_ne hbasis
          hT_sum i (T_kerProj_eq_zero hvPos_slice lam hvKer_slice hbasis hvKer_wao hT_sum x)
      rw [hterm] at hs
      exact (eq_of_sub_eq_zero (hs.unique hasSum_zero)).symm
    rw [hP0x, sub_self]
  calc ⟪x - P0x, w⟫_ℝ
      = ⟪x - P0x, kerProj vKer hvKer_slice hvKer_wao w⟫_ℝ := by rw [hPw]
    _ = ⟪kerProj vKer hvKer_slice hvKer_wao (x - P0x), w⟫_ℝ :=
          (isParaSelfAdjoint_iff_real_inner_eq.mp hker_sa (x - P0x) w).symm
    _ = 0 := by rw [hP0_idemp, inner_zero_left]

/-- Canonical identification of each nonzero eigenvalue fiber sum
`∑' i : {i // lam i = r}, P_{vPos i} x` with Mathlib's orthogonal projection
`(octEigenspace T (r • 1)).starProjection x`. -/
theorem sum_sliceProj_fiber_eq_starProjection {κPos κKer : Type*}
    {T : ContinuousRightParaLinearMap H H} (hsa : IsParaSelfAdjoint T)
    {vPos : κPos → H} (hvPos_slice : ∀ i, vPos i ∈ sliceCone H) (lam : κPos → ℝ)
    {vKer : κKer → H} (hvKer_slice : ∀ α, vKer α ∈ sliceCone H)
    (hbasis : IsWeakAssocOrthonormalBasis (Sum.elim vPos vKer))
    (hvKer_wao : IsWeakAssocOrthonormal vKer :=
      hbasis.isWeakAssocOrthonormal.comp Sum.inr Sum.inr_injective)
    (hT_sum : ∀ x : H, HasSum (fun i : κPos ↦ lam i • sliceProj (vPos i) (hvPos_slice i) x) (T x))
    {r : ℝ} (hr : r ≠ 0) (x : H) :
    let : (octEigenspace T (r • (1 : DivisionOctonionReal))).HasOrthogonalProjection :=
      (Submodule.hasOrthogonalProjection_iff_isClosed).mpr
        (isClosed_octEigenspace T (r • (1 : DivisionOctonionReal)))
    (∑' i : (lam ⁻¹' {r} : Set κPos), sliceProj (vPos i.1) (hvPos_slice i.1) x) =
      (octEigenspace T (r • (1 : DivisionOctonionReal))).starProjection x := by
  have : (octEigenspace T (r • (1 : DivisionOctonionReal))).HasOrthogonalProjection :=
    (Submodule.hasOrthogonalProjection_iff_isClosed).mpr
      (isClosed_octEigenspace T (r • (1 : DivisionOctonionReal)))
  have hs_all := hasSum_sliceProj_add_kerProj hvPos_slice hvKer_slice hbasis hvKer_wao x
  have hfib : Summable fun i : (lam ⁻¹' {r} : Set κPos) ↦
      sliceProj (vPos i.1) (hvPos_slice i.1) x :=
    hs_all.summable.subtype (fun i ↦ lam i ∈ ({r} : Set ℝ))
  let Prx := ∑' i : (lam ⁻¹' {r} : Set κPos), sliceProj (vPos i.1) (hvPos_slice i.1) x
  have hPr_mem : Prx ∈ octEigenspace T (r • (1 : DivisionOctonionReal)) := by
    rw [mem_octEigenspace_iff, octSMulRight_smul_one]
    have h1 := T.toContinuousLinearMap.hasSum hfib.hasSum
    have h2 : HasSum (fun i : (lam ⁻¹' {r} : Set κPos) ↦
        r • sliceProj (vPos i.1) (hvPos_slice i.1) x) (r • Prx) :=
      (r • ContinuousLinearMap.id ℝ H).hasSum hfib.hasSum
    have hterm : (fun i : (lam ⁻¹' {r} : Set κPos) ↦
        T.toContinuousLinearMap (sliceProj (vPos i.1) (hvPos_slice i.1) x)) =
        fun i ↦ r • sliceProj (vPos i.1) (hvPos_slice i.1) x := funext fun i ↦ by
      rw [ContinuousRightParaLinearMap.coe_toContinuousLinearMap_apply,
        T_sliceProj_eq_smul hvPos_slice lam hbasis hT_sum i.1 x,
        show lam i.1 = r from i.2]
    rw [hterm] at h1
    exact h1.unique h2
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero hPr_mem fun w hw ↦ ?_).symm
  rw [mem_octEigenspace_iff, octSMulRight_smul_one] at hw
  have hs_w := hasSum_sliceProj_add_kerProj hvPos_slice hvKer_slice hbasis hvKer_wao w
  have hw_ker0 : kerProj vKer hvKer_slice hvKer_wao w = 0 := by
    have hTw := kerProj_apply_T hsa hvPos_slice lam hvKer_slice hbasis hvKer_wao hT_sum w
    rw [hw, map_smul] at hTw
    exact (smul_eq_zero.mp hTw).resolve_left hr
  have hker_inner : ⟪kerProj vKer hvKer_slice hvKer_wao x, w⟫_ℝ = 0 := by
    calc ⟪kerProj vKer hvKer_slice hvKer_wao x, w⟫_ℝ
        = ⟪x, kerProj vKer hvKer_slice hvKer_wao w⟫_ℝ :=
            isParaSelfAdjoint_iff_real_inner_eq.mp
              ((isParaSelfAdjoint_def _).mpr (kerProj_adjoint vKer hvKer_slice hvKer_wao)) x w
      _ = 0 := by rw [hw_ker0, inner_zero_right]
  have horth_c : ∀ c : ℝ, c ≠ r →
      ⟪∑' b : (lam ⁻¹' {c} : Set κPos), sliceProj (vPos b.1) (hvPos_slice b.1) x, w⟫_ℝ = 0 :=
    fun c hcr ↦ by
      have hsumm_c : Summable fun b : (lam ⁻¹' {c} : Set κPos) ↦
          sliceProj (vPos b.1) (hvPos_slice b.1) x :=
        hs_all.summable.subtype _
      have hi := (innerSL ℝ w).hasSum hsumm_c.hasSum
      have h0 : (fun b : (lam ⁻¹' {c} : Set κPos) ↦
          ((innerSL ℝ w) (sliceProj (vPos b.1) (hvPos_slice b.1) x))) = fun _ ↦ 0 :=
        funext fun b ↦ by
          rw [innerSL_apply_apply, real_inner_comm]
          have hbw : sliceProj (vPos b.1) (hvPos_slice b.1) w = 0 :=
            sliceProj_apply_eq_zero_of_T_eq_smul hsa hvPos_slice lam hbasis hT_sum b.1 hw
              (fun hbr ↦ hcr ((show lam b.1 = c from b.2).symm.trans hbr))
          rw [isParaSelfAdjoint_iff_real_inner_eq.mp
            (isParaSelfAdjoint_sliceProj (vPos b.1) (hvPos_slice b.1)) x w, hbw, inner_zero_right]
      rw [h0] at hi
      simpa only [innerSL_apply_apply, real_inner_comm] using hi.unique hasSum_zero
  have hfib_x := hs_all.tsum_fiberwise lam
  have hfib_x_inner := (innerSL ℝ w).hasSum hfib_x
  have hterm_x : (fun c : ℝ ↦ (innerSL ℝ w) (∑' b : (lam ⁻¹' {c} : Set κPos),
      sliceProj (vPos b.1) (hvPos_slice b.1) x)) =
      fun c : ℝ ↦ if c = r then ⟪Prx, w⟫_ℝ else 0 := by
    classical
    funext c
    split_ifs with hc
    · subst hc; rw [innerSL_apply_apply, real_inner_comm]
    · rw [innerSL_apply_apply, real_inner_comm, horth_c c hc]
  rw [hterm_x] at hfib_x_inner
  have hx_eq : ⟪x - kerProj vKer hvKer_slice hvKer_wao x, w⟫_ℝ = ⟪Prx, w⟫_ℝ := by
    have hu := hfib_x_inner.unique (hasSum_ite_eq r ⟪Prx, w⟫_ℝ)
    simpa only [innerSL_apply_apply, real_inner_comm] using hu
  rw [inner_sub_left, hker_inner, sub_zero] at hx_eq
  rw [inner_sub_left, hx_eq, sub_self]

/-- **Theorem 11.3** (`251103Oselfadjoint.tex:2095-2113`, `\label{thm:independence}`) in full
generality for arbitrary (not necessarily continuous) bounded functions `f : BoundedOctFun (σ(T))`:
`Φ(f)` is completely independent of the choice of spectral decomposition `(vPos, lam, vKer)` of `T`.
-/
theorem rightFuncCalc_eq_of_spectralDecomp {κPos₁ κKer₁ κPos₂ κKer₂ : Type*}
    {T : ContinuousRightParaLinearMap H H} (hsa : IsParaSelfAdjoint T)
    {vPos₁ : κPos₁ → H} (hvPos₁_slice : ∀ i, vPos₁ i ∈ sliceCone H) (lam₁ : κPos₁ → ℝ)
    {vKer₁ : κKer₁ → H} (hvKer₁_slice : ∀ α, vKer₁ α ∈ sliceCone H)
    (hbasis₁ : IsWeakAssocOrthonormalBasis (Sum.elim vPos₁ vKer₁))
    (hvKer₁_wao : IsWeakAssocOrthonormal vKer₁ :=
      hbasis₁.isWeakAssocOrthonormal.comp Sum.inr Sum.inr_injective)
    (hlam₁_ne : ∀ i, lam₁ i ≠ 0)
    (hT_sum₁ : ∀ x : H, HasSum (fun i : κPos₁ ↦ lam₁ i • sliceProj (vPos₁ i) (hvPos₁_slice i) x)
      (T x))
    {vPos₂ : κPos₂ → H} (hvPos₂_slice : ∀ i, vPos₂ i ∈ sliceCone H) (lam₂ : κPos₂ → ℝ)
    {vKer₂ : κKer₂ → H} (hvKer₂_slice : ∀ α, vKer₂ α ∈ sliceCone H)
    (hbasis₂ : IsWeakAssocOrthonormalBasis (Sum.elim vPos₂ vKer₂))
    (hvKer₂_wao : IsWeakAssocOrthonormal vKer₂ :=
      hbasis₂.isWeakAssocOrthonormal.comp Sum.inr Sum.inr_injective)
    (hlam₂_ne : ∀ i, lam₂ i ≠ 0)
    (hT_sum₂ : ∀ x : H, HasSum (fun i : κPos₂ ↦ lam₂ i • sliceProj (vPos₂ i) (hvPos₂_slice i) x)
      (T x))
    (hS : spectralSet lam₁ = spectralSet lam₂ :=
      spectralSet_eq_of_spectralDecomp hsa hvPos₁_slice lam₁ hvKer₁_slice hbasis₁ hT_sum₁
        hvPos₂_slice lam₂ hvKer₂_slice hbasis₂ hT_sum₂)
    (f : BoundedOctFun (spectralSet lam₁)) :
    rightFuncCalc hvPos₁_slice lam₁ hvKer₁_slice hbasis₁ hvKer₁_wao f =
      rightFuncCalc hvPos₂_slice lam₂ hvKer₂_slice hbasis₂ hvKer₂_wao
        (transportBoundedOctFun hS f) := by
  have hreal : ∀ (h : BoundedOctFun (spectralSet lam₁))
      (hh : h ∈ reSubmodule (BoundedOctFun (spectralSet lam₁))),
      rightFuncCalc hvPos₁_slice lam₁ hvKer₁_slice hbasis₁ hvKer₁_wao h =
        rightFuncCalc hvPos₂_slice lam₂ hvKer₂_slice hbasis₂ hvKer₂_wao
          (transportBoundedOctFun hS h) := by
    intro h hh
    ext x
    have hs₁ := hasSum_rightFuncCalc_of_mem_reSubmodule hvPos₁_slice lam₁ hvKer₁_slice hbasis₁
      hvKer₁_wao hh x
    have hs₂ := hasSum_rightFuncCalc_of_mem_reSubmodule hvPos₂_slice lam₂ hvKer₂_slice hbasis₂
      hvKer₂_wao (transportBoundedOctFun_mem_reSubmodule hS hh) x
    have hfib₁ := hs₁.tsum_fiberwise lam₁
    have hfib₂ := hs₂.tsum_fiberwise lam₂
    have hfib_eq : (fun c : ℝ ↦ ∑' i : (lam₁ ⁻¹' {c} : Set κPos₁),
        octRe (h ⟨lam₁ i.1, mem_spectralSet_apply lam₁ i.1⟩) •
          sliceProj (vPos₁ i.1) (hvPos₁_slice i.1) x) =
        fun c : ℝ ↦ ∑' i : (lam₂ ⁻¹' {c} : Set κPos₂),
          octRe ((transportBoundedOctFun hS h) ⟨lam₂ i.1, mem_spectralSet_apply lam₂ i.1⟩) •
            sliceProj (vPos₂ i.1) (hvPos₂_slice i.1) x := by
      funext c
      by_cases hc0 : c = 0
      · subst hc0
        have he1 : ∀ i : (lam₁ ⁻¹' {0} : Set κPos₁), False := fun i ↦ hlam₁_ne i.1 i.2
        have he2 : ∀ i : (lam₂ ⁻¹' {0} : Set κPos₂), False := fun i ↦ hlam₂_ne i.1 i.2
        have : IsEmpty (lam₁ ⁻¹' {0} : Set κPos₁) := ⟨he1⟩
        have : IsEmpty (lam₂ ⁻¹' {0} : Set κPos₂) := ⟨he2⟩
        simp
      · have : (octEigenspace T (c • (1 : DivisionOctonionReal))).HasOrthogonalProjection :=
          (Submodule.hasOrthogonalProjection_iff_isClosed).mpr
            (isClosed_octEigenspace T (c • (1 : DivisionOctonionReal)))
        by_cases hc_mem₁ : c ∈ spectralSet lam₁
        · have hc_mem₂ : c ∈ spectralSet lam₂ := hS ▸ hc_mem₁
          have hlhs :
              (∑' i : (lam₁ ⁻¹' {c} : Set κPos₁),
                octRe (h ⟨lam₁ i.1, mem_spectralSet_apply lam₁ i.1⟩) •
                  sliceProj (vPos₁ i.1) (hvPos₁_slice i.1) x) =
              octRe (h ⟨c, hc_mem₁⟩) •
                (octEigenspace T (c • (1 : DivisionOctonionReal))).starProjection x := by
            have h1 : (fun i : (lam₁ ⁻¹' {c} : Set κPos₁) ↦
                octRe (h ⟨lam₁ i.1, mem_spectralSet_apply lam₁ i.1⟩) •
                  sliceProj (vPos₁ i.1) (hvPos₁_slice i.1) x) =
                fun i : (lam₁ ⁻¹' {c} : Set κPos₁) ↦
                  octRe (h ⟨c, hc_mem₁⟩) • sliceProj (vPos₁ i.1) (hvPos₁_slice i.1) x :=
              funext fun i ↦ by
                have hi : lam₁ i.1 = c := i.2
                have hsub : (⟨lam₁ i.1, mem_spectralSet_apply lam₁ i.1⟩ : spectralSet lam₁) =
                    ⟨c, hc_mem₁⟩ := Subtype.ext hi
                rw [hsub]
            have hsumm₁ : Summable fun i : (lam₁ ⁻¹' {c} : Set κPos₁) ↦
                sliceProj (vPos₁ i.1) (hvPos₁_slice i.1) x :=
              (hasSum_sliceProj_add_kerProj hvPos₁_slice hvKer₁_slice hbasis₁
                hvKer₁_wao x).summable.subtype _
            have hmap₁ :
                (octRe (h ⟨c, hc_mem₁⟩) • ContinuousLinearMap.id ℝ H)
                  (∑' i : (lam₁ ⁻¹' {c} : Set κPos₁), sliceProj (vPos₁ i.1) (hvPos₁_slice i.1) x) =
                ∑' i : (lam₁ ⁻¹' {c} : Set κPos₁),
                  (octRe (h ⟨c, hc_mem₁⟩) • ContinuousLinearMap.id ℝ H)
                    (sliceProj (vPos₁ i.1) (hvPos₁_slice i.1) x) :=
              ContinuousLinearMap.map_tsum _ hsumm₁
            simp only [smul_apply, ContinuousLinearMap.id_apply] at hmap₁
            rw [h1, ← hmap₁, sum_sliceProj_fiber_eq_starProjection hsa hvPos₁_slice lam₁
              hvKer₁_slice hbasis₁ hvKer₁_wao hT_sum₁ hc0 x]
          have hrhs :
              (∑' i : (lam₂ ⁻¹' {c} : Set κPos₂),
                octRe ((transportBoundedOctFun hS h) ⟨lam₂ i.1, mem_spectralSet_apply lam₂ i.1⟩) •
                  sliceProj (vPos₂ i.1) (hvPos₂_slice i.1) x) =
              octRe (h ⟨c, hc_mem₁⟩) •
                (octEigenspace T (c • (1 : DivisionOctonionReal))).starProjection x := by
            have h2 : (fun i : (lam₂ ⁻¹' {c} : Set κPos₂) ↦
                octRe ((transportBoundedOctFun hS h) ⟨lam₂ i.1, mem_spectralSet_apply lam₂ i.1⟩) •
                  sliceProj (vPos₂ i.1) (hvPos₂_slice i.1) x) =
                fun i : (lam₂ ⁻¹' {c} : Set κPos₂) ↦
                  octRe (h ⟨c, hc_mem₁⟩) • sliceProj (vPos₂ i.1) (hvPos₂_slice i.1) x :=
              funext fun i ↦ by
                have hi : lam₂ i.1 = c := i.2
                have hsub : (⟨lam₂ i.1, hS ▸ mem_spectralSet_apply lam₂ i.1⟩ :
                    spectralSet lam₁) = ⟨c, hc_mem₁⟩ := Subtype.ext hi
                rw [coe_transportBoundedOctFun, hsub]
            have hsumm₂ : Summable fun i : (lam₂ ⁻¹' {c} : Set κPos₂) ↦
                sliceProj (vPos₂ i.1) (hvPos₂_slice i.1) x :=
              (hasSum_sliceProj_add_kerProj hvPos₂_slice hvKer₂_slice hbasis₂
                hvKer₂_wao x).summable.subtype _
            have hmap₂ :
                (octRe (h ⟨c, hc_mem₁⟩) • ContinuousLinearMap.id ℝ H)
                  (∑' i : (lam₂ ⁻¹' {c} : Set κPos₂), sliceProj (vPos₂ i.1) (hvPos₂_slice i.1) x) =
                ∑' i : (lam₂ ⁻¹' {c} : Set κPos₂),
                  (octRe (h ⟨c, hc_mem₁⟩) • ContinuousLinearMap.id ℝ H)
                    (sliceProj (vPos₂ i.1) (hvPos₂_slice i.1) x) :=
              ContinuousLinearMap.map_tsum _ hsumm₂
            simp only [smul_apply, ContinuousLinearMap.id_apply] at hmap₂
            rw [h2, ← hmap₂, sum_sliceProj_fiber_eq_starProjection hsa hvPos₂_slice lam₂
              hvKer₂_slice hbasis₂ hvKer₂_wao hT_sum₂ hc0 x]
          rw [hlhs, hrhs]
        · have he1 : ∀ i : (lam₁ ⁻¹' {c} : Set κPos₁), False := fun i ↦
            hc_mem₁ (by rw [← show lam₁ i.1 = c from i.2]; exact mem_spectralSet_apply lam₁ i.1)
          have he2 : ∀ i : (lam₂ ⁻¹' {c} : Set κPos₂), False := fun i ↦
            hc_mem₁ (hS ▸ by
              rw [← show lam₂ i.1 = c from i.2]; exact mem_spectralSet_apply lam₂ i.1)
          have : IsEmpty (lam₁ ⁻¹' {c} : Set κPos₁) := ⟨he1⟩
          have : IsEmpty (lam₂ ⁻¹' {c} : Set κPos₂) := ⟨he2⟩
          simp
    rw [hfib_eq] at hfib₁
    have heq := hfib₁.unique hfib₂
    have hker₁ := kerProj_eq_starProjection hsa hvPos₁_slice lam₁ hlam₁_ne hvKer₁_slice hbasis₁
      hvKer₁_wao hT_sum₁ x
    have hker₂ := kerProj_eq_starProjection hsa hvPos₂_slice lam₂ hlam₂_ne hvKer₂_slice hbasis₂
      hvKer₂_wao hT_sum₂ x
    have hker_tr :
        octRe (h ⟨0, zero_mem_spectralSet lam₁⟩) • kerProj vKer₁ hvKer₁_slice hvKer₁_wao x =
          octRe ((transportBoundedOctFun hS h) ⟨0, zero_mem_spectralSet lam₂⟩) •
            kerProj vKer₂ hvKer₂_slice hvKer₂_wao x := by
      rw [coe_transportBoundedOctFun, hker₁, hker₂]
    rw [hker_tr] at heq
    exact sub_left_inj.mp heq
  rw [rightFuncCalc_eq_sum_coord hvPos₁_slice lam₁ hvKer₁_slice hbasis₁ hvKer₁_wao f,
    rightFuncCalc_eq_sum_coord hvPos₂_slice lam₂ hvKer₂_slice hbasis₂ hvKer₂_wao
      (transportBoundedOctFun hS f)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← transportBoundedOctFun_coord hS f k]
  refine congrArg (· ◃ octBasis k) ?_
  exact hreal (BoundedOctFun.coord f k) (BoundedOctFun.mem_reSubmodule_coord f k)

/-- **Theorem 11.3** (`251103Oselfadjoint.tex:2095-2113`, `\label{thm:independence}`) for `Ψ`:
for every bounded function `f : BoundedOctFun (σ(T))`, `Ψ(f)` is independent of the choice of
spectral decomposition of `T`. -/
theorem leftFuncCalc_eq_of_spectralDecomp {κPos₁ κKer₁ κPos₂ κKer₂ : Type*}
    {T : ContinuousRightParaLinearMap H H} (hsa : IsParaSelfAdjoint T)
    {vPos₁ : κPos₁ → H} (hvPos₁_slice : ∀ i, vPos₁ i ∈ sliceCone H) (lam₁ : κPos₁ → ℝ)
    {vKer₁ : κKer₁ → H} (hvKer₁_slice : ∀ α, vKer₁ α ∈ sliceCone H)
    (hbasis₁ : IsWeakAssocOrthonormalBasis (Sum.elim vPos₁ vKer₁))
    (hvKer₁_wao : IsWeakAssocOrthonormal vKer₁ :=
      hbasis₁.isWeakAssocOrthonormal.comp Sum.inr Sum.inr_injective)
    (hlam₁_ne : ∀ i, lam₁ i ≠ 0)
    (hT_sum₁ : ∀ x : H, HasSum (fun i : κPos₁ ↦ lam₁ i • sliceProj (vPos₁ i) (hvPos₁_slice i) x)
      (T x))
    {vPos₂ : κPos₂ → H} (hvPos₂_slice : ∀ i, vPos₂ i ∈ sliceCone H) (lam₂ : κPos₂ → ℝ)
    {vKer₂ : κKer₂ → H} (hvKer₂_slice : ∀ α, vKer₂ α ∈ sliceCone H)
    (hbasis₂ : IsWeakAssocOrthonormalBasis (Sum.elim vPos₂ vKer₂))
    (hvKer₂_wao : IsWeakAssocOrthonormal vKer₂ :=
      hbasis₂.isWeakAssocOrthonormal.comp Sum.inr Sum.inr_injective)
    (hlam₂_ne : ∀ i, lam₂ i ≠ 0)
    (hT_sum₂ : ∀ x : H, HasSum (fun i : κPos₂ ↦ lam₂ i • sliceProj (vPos₂ i) (hvPos₂_slice i) x)
      (T x))
    (hS : spectralSet lam₁ = spectralSet lam₂ :=
      spectralSet_eq_of_spectralDecomp hsa hvPos₁_slice lam₁ hvKer₁_slice hbasis₁ hT_sum₁
        hvPos₂_slice lam₂ hvKer₂_slice hbasis₂ hT_sum₂)
    (f : BoundedOctFun (spectralSet lam₁)) :
    leftFuncCalc hvPos₁_slice lam₁ hvKer₁_slice hbasis₁ hvKer₁_wao f =
      leftFuncCalc hvPos₂_slice lam₂ hvKer₂_slice hbasis₂ hvKer₂_wao
        (transportBoundedOctFun hS f) := by
  rw [leftFuncCalc_eq_sum_coord hvPos₁_slice lam₁ hvKer₁_slice hbasis₁ hvKer₁_wao f,
    leftFuncCalc_eq_sum_coord hvPos₂_slice lam₂ hvKer₂_slice hbasis₂ hvKer₂_wao
      (transportBoundedOctFun hS f)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← transportBoundedOctFun_coord hS f k]
  refine congrArg (octBasis k ▹ ·) ?_
  rw [← rightFuncCalc_eq_leftFuncCalc_of_mem_reSubmodule hvPos₁_slice lam₁ hvKer₁_slice hbasis₁
      hvKer₁_wao (BoundedOctFun.mem_reSubmodule_coord f k),
    ← rightFuncCalc_eq_leftFuncCalc_of_mem_reSubmodule hvPos₂_slice lam₂ hvKer₂_slice hbasis₂
      hvKer₂_wao
      (transportBoundedOctFun_mem_reSubmodule hS (BoundedOctFun.mem_reSubmodule_coord f k))]
  exact rightFuncCalc_eq_of_spectralDecomp hsa hvPos₁_slice lam₁ hvKer₁_slice hbasis₁ hvKer₁_wao
    hlam₁_ne hT_sum₁ hvPos₂_slice lam₂ hvKer₂_slice hbasis₂ hvKer₂_wao hlam₂_ne hT_sum₂ hS
    (BoundedOctFun.coord f k)

end SpectralInvariance

/-! ### Forward-Order Real-Part Multiplicativity `reProj (Ψ (f * g)) = reProj (Ψ f ⊚ Ψ g)` -/

section LeftFuncCalcOrder

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [OctBimodule H] [PreHilbertRightOctModule H]

private theorem inner_mul_J_one_and_J (p : DivisionOctonionReal)
    {J : DivisionOctonionReal} (hJ : J ∈ unitImaginarySphere) (c₀ c₁ : ℝ) :
    let a := c₀ • (1 : DivisionOctonionReal) - c₁ • J
    ⟪p * (J * a), (1 : DivisionOctonionReal)⟫_ℝ = -⟪p * a, J⟫_ℝ ∧
      ⟪p * (J * a), J⟫_ℝ = ⟪p * a, (1 : DivisionOctonionReal)⟫_ℝ := by
  have hJ_sq : J * J = -1 := sq_eq_neg_one_of_mem_unitImaginarySphere hJ
  have hJ_star : star J = -J := star_eq_neg_of_mem_unitImaginarySphere hJ
  have hJ_norm : ‖J‖ = 1 := (mem_unitImaginarySphere_iff.mp hJ).2
  have hpJ_1 : ⟪p * J, (1 : DivisionOctonionReal)⟫_ℝ = -⟪p, J⟫_ℝ := by
    rw [real_inner_oct_eq, star_one, mul_one, real_inner_oct_eq, hJ_star, mul_neg, map_neg, neg_neg]
  have hpJ_J : ⟪p * J, J⟫_ℝ = ⟪p, (1 : DivisionOctonionReal)⟫_ℝ := by
    have h1 : ⟪p ◃ J, J⟫_ℝ = ⟪p, J ◃ star J⟫_ℝ := real_inner_octSMulRight p J J
    simp only [octSMulRight_oct_apply] at h1
    rw [h1, CayleyDickson.self_mul_star, ← CayleyDickson.norm_sq_eq_normSq, hJ_norm, one_pow,
      one_smul]
  have hJa : J * (c₀ • (1 : DivisionOctonionReal) - c₁ • J) = c₀ • J + c₁ • 1 := by
    rw [mul_sub, mul_smul_comm, mul_one, mul_smul_comm, hJ_sq, smul_neg, sub_neg_eq_add]
  have hpJa : p * (J * (c₀ • (1 : DivisionOctonionReal) - c₁ • J)) = c₀ • (p * J) + c₁ • p := by
    rw [hJa, mul_add, mul_smul_comm, mul_smul_comm, mul_one]
  have hpa : p * (c₀ • (1 : DivisionOctonionReal) - c₁ • J) = c₀ • p - c₁ • (p * J) := by
    rw [mul_sub, mul_smul_comm, mul_one, mul_smul_comm]
  dsimp only
  constructor <;>
    · rw [hpJa, hpa, inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_left, hpJ_1, hpJ_J]
      ring

private theorem real_inner_slice_expand {x₁ y₁ x₂ y₂ : H}
    (hx₁ : x₁ ∈ reSubmodule H) (hy₁ : y₁ ∈ reSubmodule H)
    (hx₂ : x₂ ∈ reSubmodule H) (hy₂ : y₂ ∈ reSubmodule H) (p₁ p₂ q₁ q₂ : DivisionOctonionReal) :
    ⟪x₂ ◃ p₁ + y₂ ◃ p₂, x₁ ◃ q₁ + y₁ ◃ q₂⟫_ℝ =
      ⟪x₂, x₁⟫_ℝ * ⟪p₁, q₁⟫_ℝ + ⟪x₂, y₁⟫_ℝ * ⟪p₁, q₂⟫_ℝ +
        ⟪y₂, x₁⟫_ℝ * ⟪p₂, q₁⟫_ℝ + ⟪y₂, y₁⟫_ℝ * ⟪p₂, q₂⟫_ℝ := by
  have h4 : ∀ (w₁ w₂ : H) (_ : w₁ ∈ reSubmodule H) (_ : w₂ ∈ reSubmodule H)
      (r s : DivisionOctonionReal), ⟪w₁ ◃ r, w₂ ◃ s⟫_ℝ = ⟪w₁, w₂⟫_ℝ * ⟪r, s⟫_ℝ :=
    fun w₁ w₂ hw₁ hw₂ r s ↦ by
      rw [real_inner_eq_octRe, octInner_octSMulRight_of_mem_reSubmodule hw₁ hw₂ r s,
        map_smul, smul_eq_mul, ← real_inner_oct_eq_star_mul]
  rw [inner_add_left, inner_add_right, inner_add_right,
    h4 x₂ x₁ hx₂ hx₁, h4 x₂ y₁ hx₂ hy₁, h4 y₂ x₁ hy₂ hx₁, h4 y₂ y₁ hy₂ hy₁]
  ring

private theorem real_inner_leftSMul_sliceProj_sameJ_eq {x₁ y₁ x₂ y₂ u v : H}
    (hx₁ : x₁ ∈ reSubmodule H) (hy₁ : y₁ ∈ reSubmodule H)
    (hx₂ : x₂ ∈ reSubmodule H) (hy₂ : y₂ ∈ reSubmodule H)
    (hu : u ∈ reSubmodule H) (hv : v ∈ reSubmodule H)
    {J : DivisionOctonionReal} (hJ : J ∈ unitImaginarySphere) (p : DivisionOctonionReal) :
    ⟪p ▹ (sliceProj (x₂ + y₂ ◃ J) (add_octSMulRight_mem_sliceCone hx₂ hy₂ hJ) u),
      sliceProj (x₁ + y₁ ◃ J) (add_octSMulRight_mem_sliceCone hx₁ hy₁ hJ) v⟫_ℝ =
      (⟪x₂, x₁⟫_ℝ + ⟪y₂, y₁⟫_ℝ) *
          (⟪x₁, v⟫_ℝ * ⟪p * octInner (x₂ + y₂ ◃ J) u, (1 : DivisionOctonionReal)⟫_ℝ -
            ⟪y₁, v⟫_ℝ * ⟪p * octInner (x₂ + y₂ ◃ J) u, J⟫_ℝ) +
        (⟪x₂, y₁⟫_ℝ - ⟪y₂, x₁⟫_ℝ) *
          (⟪y₁, v⟫_ℝ * ⟪p * octInner (x₂ + y₂ ◃ J) u, (1 : DivisionOctonionReal)⟫_ℝ +
            ⟪x₁, v⟫_ℝ * ⟪p * octInner (x₂ + y₂ ◃ J) u, J⟫_ℝ) := by
  set z₁ := x₁ + y₁ ◃ J; set z₂ := x₂ + y₂ ◃ J
  set a : DivisionOctonionReal := octInner z₂ u; set b : DivisionOctonionReal := octInner z₁ v
  have hJ_sq : J * J = -1 := sq_eq_neg_one_of_mem_unitImaginarySphere hJ
  have hJ_star : star J = -J := star_eq_neg_of_mem_unitImaginarySphere hJ
  have ha_eq : a = ⟪x₂, u⟫_ℝ • (1 : DivisionOctonionReal) - ⟪y₂, u⟫_ℝ • J := by
    dsimp [a, z₂]
    rw [map_add octInner, LinearMap.add_apply, octInner_eq_real_inner_smul_one hx₂ hu,
      octInner_octSMulRight_left_of_mem_reSubmodule_right hu y₂ J,
      octInner_eq_real_inner_smul_one hy₂ hu, hJ_star, mul_smul_comm, mul_one, smul_neg,
      sub_eq_add_neg]
  have hb_eq : b = ⟪x₁, v⟫_ℝ • (1 : DivisionOctonionReal) - ⟪y₁, v⟫_ℝ • J := by
    dsimp [b, z₁]
    rw [map_add octInner, LinearMap.add_apply, octInner_eq_real_inner_smul_one hx₁ hv,
      octInner_octSMulRight_left_of_mem_reSubmodule_right hv y₁ J,
      octInner_eq_real_inner_smul_one hy₁ hv, hJ_star, mul_smul_comm, mul_one, smul_neg,
      sub_eq_add_neg]
  have hJb : J * b = ⟪x₁, v⟫_ℝ • J + ⟪y₁, v⟫_ℝ • (1 : DivisionOctonionReal) := by
    rw [hb_eq, mul_sub, mul_smul_comm, mul_one, mul_smul_comm, hJ_sq, smul_neg, sub_neg_eq_add]
  have hPz₂ : p ▹ (z₂ ◃ a) = x₂ ◃ (p * a) + y₂ ◃ (p * (J * a)) := by
    rw [show z₂ = x₂ + y₂ ◃ J from rfl, octSMulRight_add_left,
      sub_eq_zero.mp (rightAssoc_eq_zero_of_mem_reSubmodule hy₂ J a), octSMulLeft_add_right,
      octSMulLeft_octSMulRight_of_mem_reSubmodule hx₂ p a,
      octSMulLeft_octSMulRight_of_mem_reSubmodule hy₂ p (J * a)]
  have hPz₁ : z₁ ◃ b = x₁ ◃ b + y₁ ◃ (J * b) := by
    rw [show z₁ = x₁ + y₁ ◃ J from rfl, octSMulRight_add_left,
      sub_eq_zero.mp (rightAssoc_eq_zero_of_mem_reSubmodule hy₁ J b)]
  obtain ⟨h1, hJ_id⟩ := inner_mul_J_one_and_J p hJ ⟪x₂, u⟫_ℝ ⟪y₂, u⟫_ℝ
  have h1' : ⟪p * (J * a), (1 : DivisionOctonionReal)⟫_ℝ = -⟪p * a, J⟫_ℝ := by rw [ha_eq]; exact h1
  have hJ' : ⟪p * (J * a), J⟫_ℝ = ⟪p * a, (1 : DivisionOctonionReal)⟫_ℝ := by
    rw [ha_eq]; exact hJ_id
  rw [sliceProj_apply, sliceProj_apply]
  change ⟪p ▹ (z₂ ◃ a), z₁ ◃ b⟫_ℝ = _
  rw [hPz₂, hPz₁, real_inner_slice_expand hx₁ hy₁ hx₂ hy₂, hJb, hb_eq]
  simp only [inner_sub_right, inner_add_right, real_inner_smul_right, h1', hJ']
  ring

private theorem real_inner_leftSMul_sliceProj_eq_of_ortho {z₁ z₂ u v : H}
    (hz₁ : z₁ ∈ sliceCone H) (hz₂ : z₂ ∈ sliceCone H)
    (hu : u ∈ reSubmodule H) (hv : v ∈ reSubmodule H)
    (horth : octInner z₁ z₂ = 0) (p : DivisionOctonionReal) :
    ⟪p ▹ sliceProj z₂ hz₂ u, sliceProj z₁ hz₁ v⟫_ℝ = 0 := by
  rcases mem_sliceCone_iff.mp hz₁ with ⟨J₁, hJ₁, hz₁J⟩
  rcases mem_sliceSubspace_iff_octSMulRight.mp hz₁J with ⟨x₁, hx₁, y₁, hy₁, rfl⟩
  rcases mem_sliceCone_iff.mp hz₂ with ⟨J₂, hJ₂, hz₂J⟩
  rcases mem_sliceSubspace_iff_octSMulRight.mp hz₂J with ⟨x₂, hx₂, y₂, hy₂, rfl⟩
  have hJ₁_re : octRe J₁ = 0 := (mem_unitImaginarySphere_iff.mp hJ₁).1
  have hJ₁_norm : ‖J₁‖ = 1 := (mem_unitImaginarySphere_iff.mp hJ₁).2
  have hJ₂_re : octRe J₂ = 0 := (mem_unitImaginarySphere_iff.mp hJ₂).1
  have hJ₂_norm : ‖J₂‖ = 1 := (mem_unitImaginarySphere_iff.mp hJ₂).2
  have hJ₁_sq : J₁ * J₁ = -1 := sq_eq_neg_one_of_mem_unitImaginarySphere hJ₁
  have hJ₁_star : star J₁ = -J₁ := star_eq_neg_of_mem_unitImaginarySphere hJ₁
  have horth_re :
      ⟪x₁, x₂⟫_ℝ • (1 : DivisionOctonionReal) - ⟪y₁, x₂⟫_ℝ • J₁ +
        ⟪x₁, y₂⟫_ℝ • J₂ - ⟪y₁, y₂⟫_ℝ • (J₁ * J₂) = 0 := by
    have hexp : octInner (x₁ + y₁ ◃ J₁) (x₂ + y₂ ◃ J₂) = 0 := horth
    rw [map_add octInner, LinearMap.add_apply, map_add, map_add,
      octInner_eq_real_inner_smul_one hx₁ hx₂,
      octInner_octSMulRight_left_of_mem_reSubmodule_right hx₂ y₁ J₁,
      octInner_eq_real_inner_smul_one hy₁ hx₂, hJ₁_star,
      mul_smul_comm, mul_one, smul_neg,
      octInner_octSMulRight_right_of_mem_reSubmodule hy₂ x₁ J₂,
      octInner_eq_real_inner_smul_one hx₁ hy₂, smul_mul_assoc, one_mul,
      octInner_octSMulRight_of_mem_reSubmodule hy₁ hy₂ J₁ J₂,
      hJ₁_star, neg_mul, smul_neg] at hexp
    rw [← hexp]
    abel
  have h1_1 : ⟪(1 : DivisionOctonionReal), 1⟫_ℝ = 1 := by
    rw [← octRe_eq_real_inner_one, octRe_one]
  have h1_J1 : ⟪(1 : DivisionOctonionReal), J₁⟫_ℝ = 0 := by
    rw [← octRe_eq_real_inner_one, hJ₁_re]
  have hJ1_1 : ⟪J₁, (1 : DivisionOctonionReal)⟫_ℝ = 0 := by
    rw [real_inner_comm, h1_J1]
  have hJ1_J1 : ⟪J₁, J₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hJ₁_norm, one_pow]
  by_cases hJ_eq : J₂ = J₁
  · have hhor := horth_re
    rw [hJ_eq, hJ₁_sq, smul_neg, sub_neg_eq_add] at hhor
    have h1_eq : ⟪x₁, x₂⟫_ℝ + ⟪y₁, y₂⟫_ℝ = 0 := by
      have hin := congr_arg (fun q : DivisionOctonionReal ↦ ⟪(1 : DivisionOctonionReal), q⟫_ℝ) hhor
      simp only [inner_zero_right, inner_add_right, inner_sub_right, real_inner_smul_right,
        h1_1, h1_J1] at hin
      linarith
    have hJ_eq0 : ⟪x₁, y₂⟫_ℝ - ⟪y₁, x₂⟫_ℝ = 0 := by
      have hin := congr_arg (fun q : DivisionOctonionReal ↦ ⟪J₁, q⟫_ℝ) hhor
      simp only [inner_zero_right, inner_add_right, inner_sub_right, real_inner_smul_right,
        hJ1_1, hJ1_J1] at hin
      linarith
    have hsum1 : ⟪x₂, x₁⟫_ℝ + ⟪y₂, y₁⟫_ℝ = 0 := by
      rw [real_inner_comm x₁ x₂, real_inner_comm y₁ y₂]; exact h1_eq
    have hsub1 : ⟪x₂, y₁⟫_ℝ - ⟪y₂, x₁⟫_ℝ = 0 := by
      rw [real_inner_comm y₁ x₂, real_inner_comm x₁ y₂]; linarith
    have hcast :
        ⟪p ▹ sliceProj (x₂ + y₂ ◃ J₂) hz₂ u, sliceProj (x₁ + y₁ ◃ J₁) hz₁ v⟫_ℝ =
          ⟪p ▹ sliceProj (x₂ + y₂ ◃ J₁) (add_octSMulRight_mem_sliceCone hx₂ hy₂ hJ₁) u,
            sliceProj (x₁ + y₁ ◃ J₁) (add_octSMulRight_mem_sliceCone hx₁ hy₁ hJ₁) v⟫_ℝ := by
      simp only [sliceProj_apply, hJ_eq]
    rw [hcast, real_inner_leftSMul_sliceProj_sameJ_eq hx₁ hy₁ hx₂ hy₂ hu hv hJ₁ p, hsum1, hsub1]
    simp
  · by_cases hJ_neg : J₂ = -J₁
    · have hsub_eq : x₂ + y₂ ◃ J₂ = x₂ + (-y₂) ◃ J₁ := by
        rw [hJ_neg, octSMulRight_neg_right, octSMulRight_neg_left]
      have hy₂_neg : -y₂ ∈ reSubmodule H := Submodule.neg_mem _ hy₂
      have hhor := horth_re
      rw [hJ_neg, mul_neg, hJ₁_sq, neg_neg, smul_neg, sub_add_eq_add_sub, add_sub_assoc] at hhor
      have h1_eq : ⟪x₁, x₂⟫_ℝ - ⟪y₁, y₂⟫_ℝ = 0 := by
        have hin :=
          congr_arg (fun q : DivisionOctonionReal ↦ ⟪(1 : DivisionOctonionReal), q⟫_ℝ) hhor
        simp only [inner_zero_right, inner_add_right, inner_sub_right, inner_neg_right,
          real_inner_smul_right, h1_1, h1_J1] at hin
        linarith
      have hJ_eq0 : ⟪x₁, y₂⟫_ℝ + ⟪y₁, x₂⟫_ℝ = 0 := by
        have hin := congr_arg (fun q : DivisionOctonionReal ↦ ⟪J₁, q⟫_ℝ) hhor
        simp only [inner_zero_right, inner_add_right, inner_sub_right, inner_neg_right,
          real_inner_smul_right, hJ1_1, hJ1_J1] at hin
        linarith
      have hsum1 : ⟪x₂, x₁⟫_ℝ + ⟪-y₂, y₁⟫_ℝ = 0 := by
        rw [inner_neg_left, real_inner_comm x₁ x₂, real_inner_comm y₁ y₂]; linarith
      have hsub1 : ⟪x₂, y₁⟫_ℝ - ⟪-y₂, x₁⟫_ℝ = 0 := by
        rw [inner_neg_left, real_inner_comm y₁ x₂, real_inner_comm x₁ y₂]; linarith
      have hcast :
          ⟪p ▹ sliceProj (x₂ + y₂ ◃ J₂) hz₂ u, sliceProj (x₁ + y₁ ◃ J₁) hz₁ v⟫_ℝ =
            ⟪p ▹ sliceProj (x₂ + (-y₂) ◃ J₁) (add_octSMulRight_mem_sliceCone hx₂ hy₂_neg hJ₁) u,
              sliceProj (x₁ + y₁ ◃ J₁) (add_octSMulRight_mem_sliceCone hx₁ hy₁ hJ₁) v⟫_ℝ := by
        simp only [sliceProj_apply, hsub_eq]
      rw [hcast, real_inner_leftSMul_sliceProj_sameJ_eq hx₁ hy₁ hx₂ hy₂_neg hu hv hJ₁ p,
        hsum1, hsub1]
      simp
    · set c := ⟪J₁, J₂⟫_ℝ
      set w := J₂ - c • J₁
      have hw_re : octRe w = 0 := by
        rw [map_sub, map_smul, hJ₂_re, hJ₁_re, smul_zero, sub_zero]
      have h1_w : ⟪(1 : DivisionOctonionReal), w⟫_ℝ = 0 := by
        rw [← octRe_eq_real_inner_one, hw_re]
      have hw_1 : ⟪w, (1 : DivisionOctonionReal)⟫_ℝ = 0 := by rw [real_inner_comm, h1_w]
      have hw_orth : ⟪J₁, w⟫_ℝ = 0 := by
        rw [inner_sub_right, real_inner_smul_right, hJ1_J1, mul_one, sub_self]
      have hw_J1 : ⟪w, J₁⟫_ℝ = 0 := by rw [real_inner_comm, hw_orth]
      have hw_ne : w ≠ 0 := by
        intro hw0
        have hJ₂_eq : J₂ = c • J₁ := sub_eq_zero.mp hw0
        have hnorm : |c| = 1 := by
          have hn := congr_arg norm hJ₂_eq
          rwa [hJ₂_norm, norm_smul, hJ₁_norm, mul_one, Real.norm_eq_abs, eq_comm] at hn
        rcases abs_eq (zero_le_one' ℝ) |>.mp hnorm with hc | hc
        · rw [hc, one_smul] at hJ₂_eq; exact hJ_eq hJ₂_eq
        · rw [hc, neg_one_smul] at hJ₂_eq; exact hJ_neg hJ₂_eq
      have hJw_one : ⟪J₁ * w, (1 : DivisionOctonionReal)⟫_ℝ = 0 := by
        have hadj : ⟪J₁ * w, (1 : DivisionOctonionReal)⟫_ℝ = ⟪w, star J₁ * 1⟫_ℝ := by
          simpa only [octSMulLeft_oct_apply] using (real_inner_octSMulLeft J₁ w 1).symm
        rw [hadj, mul_one, hJ₁_star, inner_neg_right, real_inner_comm, hw_orth, neg_zero]
      have hJw_J₁ : ⟪J₁ * w, J₁⟫_ℝ = 0 := by
        have hadj : ⟪J₁ * w, J₁⟫_ℝ = ⟪w, star J₁ * J₁⟫_ℝ := by
          simpa only [octSMulLeft_oct_apply] using (real_inner_octSMulLeft J₁ w J₁).symm
        rw [hadj, CayleyDickson.star_mul_self, ← CayleyDickson.norm_sq_eq_normSq, hJ₁_norm,
          one_pow, one_smul, real_inner_comm, ← octRe_eq_real_inner_one, hw_re]
      have hJw_w : ⟪J₁ * w, w⟫_ℝ = 0 := by
        have hadj : ⟪J₁ * w, w⟫_ℝ = ⟪J₁, w * star w⟫_ℝ := by
          simpa only [octSMulRight_oct_apply] using real_inner_octSMulRight J₁ w w
        rw [hadj, CayleyDickson.self_mul_star, ← CayleyDickson.norm_sq_eq_normSq,
          real_inner_smul_right, real_inner_comm, ← octRe_eq_real_inner_one, hJ₁_re, mul_zero]
      have hJw_J₂ : ⟪J₁ * w, J₂⟫_ℝ = 0 := by
        have hJ₂_dec : J₂ = c • J₁ + w := by simp [w]
        rw [hJ₂_dec, inner_add_right, real_inner_smul_right, hJw_J₁, hJw_w, mul_zero, add_zero]
      have hJw_J₁J₂ : ⟪J₁ * w, J₁ * J₂⟫_ℝ = ‖w‖ ^ 2 := by
        have hprod : J₁ * J₂ = (-c) • (1 : DivisionOctonionReal) + J₁ * w := by
          have hJ₂_dec : J₂ = c • J₁ + w := by simp [w]
          conv_lhs => rw [hJ₂_dec]
          rw [mul_add, mul_smul_comm, hJ₁_sq, smul_neg, neg_smul]
        rw [hprod, inner_add_right, real_inner_smul_right, hJw_one, mul_zero, zero_add,
          real_inner_self_eq_norm_sq, ← octSMulLeft_oct_apply, norm_octSMulLeft, hJ₁_norm, one_mul]
      have hy12 : ⟪y₁, y₂⟫_ℝ = 0 := by
        have hin := congr_arg (fun q : DivisionOctonionReal ↦ ⟪J₁ * w, q⟫_ℝ) horth_re
        simp only [inner_zero_right, inner_sub_right, inner_add_right, real_inner_smul_right,
          hJw_one, hJw_J₁, hJw_J₂, hJw_J₁J₂, mul_zero, sub_zero, zero_add, zero_sub] at hin
        exact (mul_eq_zero.mp (neg_eq_zero.mp hin)).resolve_right
          (pow_ne_zero 2 (norm_ne_zero_iff.mpr hw_ne))
      rw [hy12, zero_smul, sub_zero] at horth_re
      have hw_J₂ : ⟪w, J₂⟫_ℝ = ‖w‖ ^ 2 := by
        have hJ₂_dec : J₂ = c • J₁ + w := by simp [w]
        conv_rhs => rw [← real_inner_self_eq_norm_sq w]
        conv_lhs => rw [hJ₂_dec, inner_add_right, real_inner_smul_right, hw_J1, mul_zero, zero_add]
      have hxy12 : ⟪x₁, y₂⟫_ℝ = 0 := by
        have hin := congr_arg (fun q : DivisionOctonionReal ↦ ⟪w, q⟫_ℝ) horth_re
        simp only [inner_zero_right, inner_sub_right, inner_add_right, real_inner_smul_right,
          hw_1, hw_J1, hw_J₂] at hin
        have hin' : ⟪x₁, y₂⟫_ℝ * ‖w‖ ^ 2 = 0 := by linarith
        exact (mul_eq_zero.mp hin').resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr hw_ne))
      rw [hxy12, zero_smul, add_zero] at horth_re
      have hyx12 : ⟪y₁, x₂⟫_ℝ = 0 := by
        have hin := congr_arg (fun q : DivisionOctonionReal ↦ ⟪J₁, q⟫_ℝ) horth_re
        simp only [inner_zero_right, inner_sub_right, real_inner_smul_right, hJ1_1, hJ1_J1] at hin
        linarith
      rw [hyx12, zero_smul, sub_zero] at horth_re
      have hxx12 : ⟪x₁, x₂⟫_ℝ = 0 := by
        have hin :=
          congr_arg (fun q : DivisionOctonionReal ↦ ⟪(1 : DivisionOctonionReal), q⟫_ℝ) horth_re
        simp only [inner_zero_right, real_inner_smul_right, h1_1, mul_one] at hin
        exact hin
      have hz₁_inner : ⟪x₂, x₁⟫_ℝ = 0 ∧ ⟪x₂, y₁⟫_ℝ = 0 ∧ ⟪y₂, x₁⟫_ℝ = 0 ∧ ⟪y₂, y₁⟫_ℝ = 0 :=
        ⟨by rw [real_inner_comm]; exact hxx12, by rw [real_inner_comm]; exact hyx12,
          by rw [real_inner_comm]; exact hxy12, by rw [real_inner_comm]; exact hy12⟩
      set a := octInner (x₂ + y₂ ◃ J₂) u
      set b := octInner (x₁ + y₁ ◃ J₁) v
      have hPz₂ : p ▹ ((x₂ + y₂ ◃ J₂) ◃ a) = x₂ ◃ (p * a) + y₂ ◃ (p * (J₂ * a)) := by
        rw [octSMulRight_add_left,
          sub_eq_zero.mp (rightAssoc_eq_zero_of_mem_reSubmodule hy₂ J₂ a),
          octSMulLeft_add_right, octSMulLeft_octSMulRight_of_mem_reSubmodule hx₂ p a,
          octSMulLeft_octSMulRight_of_mem_reSubmodule hy₂ p (J₂ * a)]
      have hPz₁ : (x₁ + y₁ ◃ J₁) ◃ b = x₁ ◃ b + y₁ ◃ (J₁ * b) := by
        rw [octSMulRight_add_left,
          sub_eq_zero.mp (rightAssoc_eq_zero_of_mem_reSubmodule hy₁ J₁ b)]
      rw [sliceProj_apply, sliceProj_apply]
      change ⟪p ▹ ((x₂ + y₂ ◃ J₂) ◃ a), (x₁ + y₁ ◃ J₁) ◃ b⟫_ℝ = 0
      rw [hPz₂, hPz₁, real_inner_slice_expand hx₁ hy₁ hx₂ hy₂,
        hz₁_inner.1, hz₁_inner.2.1, hz₁_inner.2.2.1, hz₁_inner.2.2.2]
      ring

private theorem real_inner_leftSMul_sliceProj_self {z u v : H}
    (hz : z ∈ sliceCone H) (hnorm : ‖z‖ = 1) (hu : u ∈ reSubmodule H) (hv : v ∈ reSubmodule H)
    (p : DivisionOctonionReal) :
    ⟪p ▹ sliceProj z hz u, sliceProj z hz v⟫_ℝ = ⟪p ▹ sliceProj z hz u, v⟫_ℝ := by
  rcases mem_sliceCone_iff.mp hz with ⟨J, hJ, hzJ⟩
  rcases mem_sliceSubspace_iff_octSMulRight.mp hzJ with ⟨x, hx, y, hy, rfl⟩
  have hJ_star : star J = -J := star_eq_neg_of_mem_unitImaginarySphere hJ
  have hnorm_xy : ⟪x, x⟫_ℝ + ⟪y, y⟫_ℝ = 1 := by
    have hxy : ⟪x, y ◃ J⟫_ℝ = 0 := by
      rw [real_inner_eq_octRe, octInner_octSMulRight_right_of_mem_reSubmodule hy,
        octInner_eq_real_inner_smul_one hx hy, smul_mul_assoc, one_mul, map_smul,
        (mem_unitImaginarySphere_iff.mp hJ).1, smul_zero]
    have hyJ : ‖y ◃ J‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [norm_octSMulRight, (mem_unitImaginarySphere_iff.mp hJ).2, mul_one]
    have hsq := norm_add_sq_real x (y ◃ J)
    rw [hnorm, one_pow, hxy, mul_zero, add_zero, hyJ, ← real_inner_self_eq_norm_sq x,
      ← real_inner_self_eq_norm_sq y] at hsq
    linarith
  have hL :
      ⟪p ▹ sliceProj (x + y ◃ J) hz u, sliceProj (x + y ◃ J) hz v⟫_ℝ =
        ⟪x, v⟫_ℝ * ⟪p * octInner (x + y ◃ J) u, (1 : DivisionOctonionReal)⟫_ℝ -
          ⟪y, v⟫_ℝ * ⟪p * octInner (x + y ◃ J) u, J⟫_ℝ := by
    have h := real_inner_leftSMul_sliceProj_sameJ_eq hx hy hx hy hu hv hJ p
    rw [hnorm_xy, one_mul, real_inner_comm x y, sub_self, zero_mul, add_zero] at h
    exact h
  set a : DivisionOctonionReal := octInner (x + y ◃ J) u
  have ha_eq : a = ⟪x, u⟫_ℝ • (1 : DivisionOctonionReal) - ⟪y, u⟫_ℝ • J := by
    dsimp [a]
    rw [map_add octInner, LinearMap.add_apply, octInner_eq_real_inner_smul_one hx hu,
      octInner_octSMulRight_left_of_mem_reSubmodule_right hu y J,
      octInner_eq_real_inner_smul_one hy hu, hJ_star, mul_smul_comm, mul_one, smul_neg,
      sub_eq_add_neg]
  have hPz : p ▹ ((x + y ◃ J) ◃ a) = x ◃ (p * a) + y ◃ (p * (J * a)) := by
    rw [octSMulRight_add_left,
      sub_eq_zero.mp (rightAssoc_eq_zero_of_mem_reSubmodule hy J a),
      octSMulLeft_add_right, octSMulLeft_octSMulRight_of_mem_reSubmodule hx p a,
      octSMulLeft_octSMulRight_of_mem_reSubmodule hy p (J * a)]
  have h1' : ⟪p * (J * a), (1 : DivisionOctonionReal)⟫_ℝ = -⟪p * a, J⟫_ℝ := by
    rw [ha_eq]; exact (inner_mul_J_one_and_J p hJ ⟪x, u⟫_ℝ ⟪y, u⟫_ℝ).1
  have hv1 : v = v ◃ (1 : DivisionOctonionReal) := (octSMulRight_one v).symm
  have hR : ⟪p ▹ sliceProj (x + y ◃ J) hz u, v⟫_ℝ =
      ⟪x, v⟫_ℝ * ⟪p * a, (1 : DivisionOctonionReal)⟫_ℝ - ⟪y, v⟫_ℝ * ⟪p * a, J⟫_ℝ := by
    have h4 : ∀ (w : H) (_ : w ∈ reSubmodule H) (r : DivisionOctonionReal),
        ⟪w ◃ r, v⟫_ℝ = ⟪w, v⟫_ℝ * ⟪r, (1 : DivisionOctonionReal)⟫_ℝ := fun w hw r ↦ by
      conv_lhs => rw [hv1]
      rw [real_inner_eq_octRe, octInner_octSMulRight_of_mem_reSubmodule hw hv r 1,
        map_smul, smul_eq_mul, ← real_inner_oct_eq_star_mul]
    rw [sliceProj_apply]
    change ⟪p ▹ ((x + y ◃ J) ◃ a), v⟫_ℝ = _
    rw [hPz, inner_add_left, h4 x hx (p * a), h4 y hy (p * (J * a)), h1']
    ring
  rw [hL, ← hR]

variable [CompleteSpace H]

private theorem real_inner_leftSMul_sliceProj_kerProj {κPos κKer : Type*}
    {vPos : κPos → H} (hvPos_slice : ∀ i, vPos i ∈ sliceCone H)
    {vKer : κKer → H} (hvKer_slice : ∀ α, vKer α ∈ sliceCone H)
    (hbasis : IsWeakAssocOrthonormalBasis (Sum.elim vPos vKer))
    (hvKer_wao : IsWeakAssocOrthonormal vKer :=
      hbasis.isWeakAssocOrthonormal.comp Sum.inr Sum.inr_injective)
    {u v : H} (hu : u ∈ reSubmodule H) (hv : v ∈ reSubmodule H)
    (i : κPos) (p : DivisionOctonionReal) :
    ⟪p ▹ sliceProj (vPos i) (hvPos_slice i) u, kerProj vKer hvKer_slice hvKer_wao v⟫_ℝ = 0 := by
  have hsum := (innerSL ℝ (p ▹ sliceProj (vPos i) (hvPos_slice i) u)).hasSum
    (hasSum_kerProj_apply vKer hvKer_slice hvKer_wao v)
  have hterm : (fun α : κKer ↦
      ⟪p ▹ sliceProj (vPos i) (hvPos_slice i) u, sliceProj (vKer α) (hvKer_slice α) v⟫_ℝ) =
      fun _ ↦ 0 := funext fun α ↦ by
    have hne : (Sum.inr α : κPos ⊕ κKer) ≠ Sum.inl i := by simp
    have horth : octInner (vKer α) (vPos i) = 0 :=
      hbasis.isWeakAssocOrthonormal.isOctOrthonormal.octInner_eq_zero hne
    exact real_inner_leftSMul_sliceProj_eq_of_ortho (hvKer_slice α) (hvPos_slice i) hu hv horth p
  have hsum' : HasSum (fun α : κKer ↦
      (innerSL ℝ (p ▹ sliceProj (vPos i) (hvPos_slice i) u))
        (sliceProj (vKer α) (hvKer_slice α) v)) 0 := by
    convert hasSum_zero using 1
    funext α
    simp only [innerSL_apply_apply]
    exact congrFun hterm α
  exact hsum.unique hsum'

private theorem real_inner_leftSMul_sliceProj_funcCalcReal {κPos κKer : Type*}
    {vPos : κPos → H} (hvPos_slice : ∀ i, vPos i ∈ sliceCone H) (lam : κPos → ℝ)
    {vKer : κKer → H} (hvKer_slice : ∀ α, vKer α ∈ sliceCone H)
    (hbasis : IsWeakAssocOrthonormalBasis (Sum.elim vPos vKer))
    (hvKer_wao : IsWeakAssocOrthonormal vKer :=
      hbasis.isWeakAssocOrthonormal.comp Sum.inr Sum.inr_injective)
    {f : BoundedOctFun (spectralSet lam)}
    (hf : f ∈ reSubmodule (BoundedOctFun (spectralSet lam)))
    {u v : H} (hu : u ∈ reSubmodule H) (hv : v ∈ reSubmodule H)
    (j : κPos) (p : DivisionOctonionReal) :
    ⟪p ▹ sliceProj (vPos j) (hvPos_slice j) u,
        leftFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao f v⟫_ℝ =
      octRe (f ⟨lam j, mem_spectralSet_apply lam j⟩) *
        ⟪p ▹ sliceProj (vPos j) (hvPos_slice j) u, v⟫_ℝ := by
  classical
  have hvPos_wao : IsWeakAssocOrthonormal vPos :=
    hbasis.isWeakAssocOrthonormal.comp Sum.inl Sum.inl_injective
  have hf_sum :=
    hasSum_leftFuncCalc_of_mem_reSubmodule hvPos_slice lam hvKer_slice hbasis hvKer_wao hf v
  set w := p ▹ sliceProj (vPos j) (hvPos_slice j) u
  have hi := (innerSL ℝ w).hasSum hf_sum
  have hker0 : ⟪w, octRe (f ⟨0, zero_mem_spectralSet lam⟩) •
      kerProj vKer hvKer_slice hvKer_wao v⟫_ℝ = 0 := by
    rw [real_inner_smul_right,
      real_inner_leftSMul_sliceProj_kerProj hvPos_slice hvKer_slice hbasis hvKer_wao hu hv j p,
      mul_zero]
  have hterm : (fun i : κPos ↦ (innerSL ℝ w)
      (octRe (f ⟨lam i, mem_spectralSet_apply lam i⟩) • sliceProj (vPos i) (hvPos_slice i) v)) =
      fun i : κPos ↦ if i = j then
        octRe (f ⟨lam j, mem_spectralSet_apply lam j⟩) * ⟪w, v⟫_ℝ else 0 := by
    funext i
    simp only [innerSL_apply_apply, real_inner_smul_right]
    split_ifs with hij
    · subst hij
      rw [real_inner_leftSMul_sliceProj_self (hvPos_slice i)
        (hvPos_wao.isOctOrthonormal.norm_eq_one i) hu hv p]
    · have horth : octInner (vPos i) (vPos j) = 0 :=
        hvPos_wao.isOctOrthonormal.octInner_eq_zero hij
      rw [real_inner_leftSMul_sliceProj_eq_of_ortho (hvPos_slice i) (hvPos_slice j) hu hv horth p,
        mul_zero]
  rw [map_sub, innerSL_apply_apply, innerSL_apply_apply, hker0, sub_zero, hterm] at hi
  exact hi.unique (hasSum_ite_eq j _)

private theorem real_inner_leftSMul_kerProj_funcCalcReal {κPos κKer : Type*}
    {vPos : κPos → H} (hvPos_slice : ∀ i, vPos i ∈ sliceCone H) (lam : κPos → ℝ)
    {vKer : κKer → H} (hvKer_slice : ∀ α, vKer α ∈ sliceCone H)
    (hbasis : IsWeakAssocOrthonormalBasis (Sum.elim vPos vKer))
    (hvKer_wao : IsWeakAssocOrthonormal vKer :=
      hbasis.isWeakAssocOrthonormal.comp Sum.inr Sum.inr_injective)
    {f : BoundedOctFun (spectralSet lam)}
    (hf : f ∈ reSubmodule (BoundedOctFun (spectralSet lam)))
    {u v : H} (hu : u ∈ reSubmodule H) (hv : v ∈ reSubmodule H)
    (p : DivisionOctonionReal) :
    ⟪p ▹ kerProj vKer hvKer_slice hvKer_wao u,
        leftFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao f v⟫_ℝ =
      octRe (f ⟨0, zero_mem_spectralSet lam⟩) *
        ⟪p ▹ kerProj vKer hvKer_slice hvKer_wao u, v⟫_ℝ := by
  classical
  have hsum_u := (octSMulLeftCLM p).hasSum (hasSum_kerProj_apply vKer hvKer_slice hvKer_wao u)
  simp only [octSMulLeftCLM_apply] at hsum_u
  have hf_v :=
    hasSum_leftFuncCalc_of_mem_reSubmodule hvPos_slice lam hvKer_slice hbasis hvKer_wao hf v
  have hα : ∀ α : κKer,
      ⟪p ▹ sliceProj (vKer α) (hvKer_slice α) u,
          leftFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao f v⟫_ℝ =
        octRe (f ⟨0, zero_mem_spectralSet lam⟩) *
          ⟪p ▹ sliceProj (vKer α) (hvKer_slice α) u, v⟫_ℝ := fun α ↦ by
    set w := p ▹ sliceProj (vKer α) (hvKer_slice α) u
    have hi := (innerSL ℝ w).hasSum hf_v
    have hpos_0 : (fun i : κPos ↦ (innerSL ℝ w)
        (octRe (f ⟨lam i, mem_spectralSet_apply lam i⟩) •
          sliceProj (vPos i) (hvPos_slice i) v)) = fun _ ↦ 0 := funext fun i ↦ by
      simp only [innerSL_apply_apply, real_inner_smul_right]
      have hne : (Sum.inl i : κPos ⊕ κKer) ≠ Sum.inr α := by simp
      have horth : octInner (vPos i) (vKer α) = 0 :=
        hbasis.isWeakAssocOrthonormal.isOctOrthonormal.octInner_eq_zero hne
      rw [real_inner_leftSMul_sliceProj_eq_of_ortho (hvPos_slice i) (hvKer_slice α) hu hv horth p,
        mul_zero]
    rw [hpos_0, map_sub, innerSL_apply_apply, innerSL_apply_apply, real_inner_smul_right] at hi
    have hker_eq := eq_sub_of_add_eq (hi.unique hasSum_zero)
    have hker_eq' : ⟪w, leftFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao f v⟫_ℝ =
        octRe (f ⟨0, zero_mem_spectralSet lam⟩) *
          ⟪w, kerProj vKer hvKer_slice hvKer_wao v⟫_ℝ := by
      linarith
    have hk_v := (innerSL ℝ w).hasSum (hasSum_kerProj_apply vKer hvKer_slice hvKer_wao v)
    have hterm_ker : (fun β : κKer ↦ (innerSL ℝ w) (sliceProj (vKer β) (hvKer_slice β) v)) =
        fun β : κKer ↦ if β = α then ⟪w, v⟫_ℝ else 0 := funext fun β ↦ by
      simp only [innerSL_apply_apply]
      split_ifs with hβα
      · rw [hβα]
        exact real_inner_leftSMul_sliceProj_self (hvKer_slice α)
          (hvKer_wao.isOctOrthonormal.norm_eq_one α) hu hv p
      · exact real_inner_leftSMul_sliceProj_eq_of_ortho (hvKer_slice β) (hvKer_slice α) hu hv
          (hvKer_wao.isOctOrthonormal.octInner_eq_zero hβα) p
    rw [hterm_ker] at hk_v
    have hkw_eq : ⟪w, kerProj vKer hvKer_slice hvKer_wao v⟫_ℝ = ⟪w, v⟫_ℝ :=
      hk_v.unique (hasSum_ite_eq α ⟪w, v⟫_ℝ)
    rw [hker_eq', hkw_eq]
  have hsL := ((innerSL ℝ (leftFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao f v)).hasSum
    hsum_u).congr_fun fun α ↦ by rw [innerSL_apply_apply, real_inner_comm, hα α, real_inner_comm]
  have hsR := ((octRe (f ⟨0, zero_mem_spectralSet lam⟩) • innerSL ℝ v).hasSum
    hsum_u).congr_fun fun α ↦ by rw [smul_apply, innerSL_apply_apply, smul_eq_mul]
  have hu_eq := hsL.unique hsR
  rw [innerSL_apply_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, real_inner_comm,
    real_inner_comm _ v] at hu_eq
  exact hu_eq

/-- Forward-order real-part multiplicativity (**Theorem 11.2(3)**,
`251103Oselfadjoint.tex:2003-2007,2017`) for the left functional calculus `Ψ`:
for every `f ∈ Re ℛ` and `g ∈ ℛ`, `reProj (Ψ (f * g)) = reProj (Ψ f ⊚ Ψ g)`. -/
theorem reProj_leftFuncCalc_octMul_left {κPos κKer : Type*}
    {vPos : κPos → H} (hvPos_slice : ∀ i, vPos i ∈ sliceCone H) (lam : κPos → ℝ)
    {vKer : κKer → H} (hvKer_slice : ∀ α, vKer α ∈ sliceCone H)
    (hbasis : IsWeakAssocOrthonormalBasis (Sum.elim vPos vKer))
    (hvKer_wao : IsWeakAssocOrthonormal vKer :=
      hbasis.isWeakAssocOrthonormal.comp Sum.inr Sum.inr_injective)
    {f : BoundedOctFun (spectralSet lam)}
    (hf : f ∈ reSubmodule (BoundedOctFun (spectralSet lam)))
    (g : BoundedOctFun (spectralSet lam)) :
    reProj (leftFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao (OctAlgebra.octMul f g)) =
      reProj ((leftFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao f).regComp
        (leftFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao g)) := by
  refine ContinuousRightParaLinearMap.ext_reSubmodule fun u hu ↦ ?_
  rw [ContinuousRightParaLinearMap.reProj_apply_of_mem_reSubmodule _ hu,
    ContinuousRightParaLinearMap.reProj_apply_of_mem_reSubmodule _ hu,
    ContinuousRightParaLinearMap.regComp_apply_of_mem_reSubmodule _ _ hu, ← sub_eq_zero, ← map_sub,
    reProj_eq_zero_iff_real_inner_eq_zero_on_reSubmodule]
  intro v hv
  rw [inner_sub_left, sub_eq_zero]
  have hf_inv : OctInvolutiveAlgebra.octInv f = f := by
    refine lp.ext (funext fun q ↦ ?_)
    rw [BoundedOctFun.coe_octInv, BoundedOctFun.apply_eq_octRe_smul_one_of_mem_reSubmodule hf q,
      CayleyDickson.star_smul, star_one]
  have hf_sa : IsParaSelfAdjoint (leftFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao f) := by
    rw [isParaSelfAdjoint_def, ← rightFuncCalc_octInv hvPos_slice lam hvKer_slice hbasis hvKer_wao,
      hf_inv,
      rightFuncCalc_eq_leftFuncCalc_of_mem_reSubmodule hvPos_slice lam hvKer_slice hbasis
        hvKer_wao hf]
  have hadj :
      ⟪(leftFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao f)
          (leftFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao g u), v⟫_ℝ =
        ⟪leftFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao g u,
          leftFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao f v⟫_ℝ :=
    isParaSelfAdjoint_iff_real_inner_eq.mp hf_sa _ v
  rw [hadj]
  have hg_sum := hasSum_leftFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao g u
  have hfg_sum :=
    hasSum_leftFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao (OctAlgebra.octMul f g) u
  have hf_mul_g : ∀ q : spectralSet lam,
      (OctAlgebra.octMul f g) q = octRe (f q) • g q := fun q ↦ by
    rw [BoundedOctFun.coe_octMul]
    conv_lhs => arg 1; rw [BoundedOctFun.apply_eq_octRe_smul_one_of_mem_reSubmodule hf q]
    rw [smul_mul_assoc, one_mul]
  have hfg_sum_v := (innerSL ℝ v).hasSum hfg_sum
  have hg_sum_fv :=
    (innerSL ℝ (leftFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao f v)).hasSum hg_sum
  have hker_lhs :
      ⟪((OctAlgebra.octMul f g) ⟨0, zero_mem_spectralSet lam⟩ ▹
          kerProj vKer hvKer_slice hvKer_wao) u, v⟫_ℝ =
        octRe (f ⟨0, zero_mem_spectralSet lam⟩) *
          ⟪g ⟨0, zero_mem_spectralSet lam⟩ ▹ kerProj vKer hvKer_slice hvKer_wao u, v⟫_ℝ := by
    rw [ContinuousRightParaLinearMap.octSMulLeft_apply_of_mem_reSubmodule _ _ hu,
      hf_mul_g ⟨0, zero_mem_spectralSet lam⟩, octSMulLeft_smul_left, real_inner_smul_left]
  have hker_rhs :
      ⟪(g ⟨0, zero_mem_spectralSet lam⟩ ▹ kerProj vKer hvKer_slice hvKer_wao) u,
          leftFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao f v⟫_ℝ =
        octRe (f ⟨0, zero_mem_spectralSet lam⟩) *
          ⟪g ⟨0, zero_mem_spectralSet lam⟩ ▹ kerProj vKer hvKer_slice hvKer_wao u, v⟫_ℝ := by
    rw [ContinuousRightParaLinearMap.octSMulLeft_apply_of_mem_reSubmodule _ _ hu]
    exact real_inner_leftSMul_kerProj_funcCalcReal hvPos_slice lam hvKer_slice hbasis hvKer_wao hf
      hu hv (g ⟨0, zero_mem_spectralSet lam⟩)
  have hterm_eq : (fun j : κPos ↦
      (innerSL ℝ v)
        (((OctAlgebra.octMul f g) ⟨lam j, mem_spectralSet_apply lam j⟩ ▹
          sliceProj (vPos j) (hvPos_slice j)) u)) =
      fun j : κPos ↦
        (innerSL ℝ (leftFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao f v))
          ((g ⟨lam j, mem_spectralSet_apply lam j⟩ ▹
            sliceProj (vPos j) (hvPos_slice j)) u) := funext fun j ↦ by
    simp only [innerSL_apply_apply]
    have hL :
        ⟪v, ((OctAlgebra.octMul f g) ⟨lam j, mem_spectralSet_apply lam j⟩ ▹
            sliceProj (vPos j) (hvPos_slice j)) u⟫_ℝ =
          octRe (f ⟨lam j, mem_spectralSet_apply lam j⟩) *
            ⟪g ⟨lam j, mem_spectralSet_apply lam j⟩ ▹
              sliceProj (vPos j) (hvPos_slice j) u, v⟫_ℝ := by
      rw [ContinuousRightParaLinearMap.octSMulLeft_apply_of_mem_reSubmodule _ _ hu,
        hf_mul_g ⟨lam j, mem_spectralSet_apply lam j⟩, octSMulLeft_smul_left, real_inner_smul_right,
        real_inner_comm v]
    have hR :
        ⟪leftFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao f v,
            (g ⟨lam j, mem_spectralSet_apply lam j⟩ ▹
              sliceProj (vPos j) (hvPos_slice j)) u⟫_ℝ =
          octRe (f ⟨lam j, mem_spectralSet_apply lam j⟩) *
            ⟪g ⟨lam j, mem_spectralSet_apply lam j⟩ ▹
              sliceProj (vPos j) (hvPos_slice j) u, v⟫_ℝ := by
      rw [ContinuousRightParaLinearMap.octSMulLeft_apply_of_mem_reSubmodule _ _ hu, real_inner_comm]
      exact real_inner_leftSMul_sliceProj_funcCalcReal hvPos_slice lam hvKer_slice hbasis hvKer_wao
        hf hu hv j (g ⟨lam j, mem_spectralSet_apply lam j⟩)
    exact hL.trans hR.symm
  rw [hterm_eq, map_sub, innerSL_apply_apply, innerSL_apply_apply] at hfg_sum_v
  rw [map_sub, innerSL_apply_apply, innerSL_apply_apply] at hg_sum_fv
  have heq := hfg_sum_v.unique hg_sum_fv
  have hk_lhs_comm :
      ⟪v, ((OctAlgebra.octMul f g) ⟨0, zero_mem_spectralSet lam⟩ ▹
          kerProj vKer hvKer_slice hvKer_wao) u⟫_ℝ =
        ⟪((OctAlgebra.octMul f g) ⟨0, zero_mem_spectralSet lam⟩ ▹
            kerProj vKer hvKer_slice hvKer_wao) u, v⟫_ℝ := real_inner_comm _ _
  have hk_rhs_comm :
      ⟪leftFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao f v,
          (g ⟨0, zero_mem_spectralSet lam⟩ ▹ kerProj vKer hvKer_slice hvKer_wao) u⟫_ℝ =
        ⟪(g ⟨0, zero_mem_spectralSet lam⟩ ▹ kerProj vKer hvKer_slice hvKer_wao) u,
          leftFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao f v⟫_ℝ := real_inner_comm _ _
  rw [hk_lhs_comm, hk_rhs_comm, hker_lhs, hker_rhs, sub_left_inj, real_inner_comm _ v] at heq
  rw [heq, real_inner_comm]

end LeftFuncCalcOrder

end Papers.arxiv_2512_04707
