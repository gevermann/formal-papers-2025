module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shankhadeep Mondal, Deguang Han, R. N.
   Mohapatra, "Optimal K dual frames and pairs in the presence of erasures", arXiv:2508.01964
   (v1), https://arxiv.org/abs/2508.01964. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.KFrame
public import PaperLib.Analysis.InnerProductSpace.ErasureOperator
public import TauCeti.Analysis.InnerProductSpace.Positive.SquareRoot

/-!
# Preliminaries, Canonical `K`-Duals, Uniformity, and Erasure Error Functionals

Shared preliminaries, canonical `K`-dual and Moore--Penrose positivity properties on
finite-dimensional Hilbert spaces, `1`-uniform and `2`-uniform `K`-dual pairs, and worst-case
operator-norm and spectral-radius erasure error functionals for Mondal, Han, and Mohapatra
(`arXiv:2508.01964v1`).

## Main declarations

* Section 2 preliminaries: `isDual_adjoint_symm`, `opNorm_erasureErrorOp_comm`,
  `gelfandRadius_erasureErrorOp_comm`, `canonicalKDual`, `isDual_canonicalKDual`,
  `isPositive_moorePenrose_of_nonneg`, `re_inner_canonicalKDual_eq_norm_sqrt_sq`.
* Section 3 uniformity: `IsOneUniformDual`, `IsOneUniformDualPair`,
  `IsOneUniformDual.inner_eq_trace_div_card`, `IsTwoUniformDual`, `IsTwoUniformDualPair`,
  `IsOneUniformDual.sum_offDiag_inner_mul_inner_eq`, `IsTwoUniformDual.offDiag_inner_mul_inner_eq`.
* Erasure error functionals: `opNormError`, `opNormErrorOne`, `opNormErrorOne_eq_sup'`,
  `spectralError`, `spectralError_one_eq_sup'`, `spectralError_two_le_iff`.

## Source correspondence

Corresponds to `arxiv_new_Optimal_dual_k-frame_for_erasures___2_.tex`
(`arXiv:2508.01964v1`):
* Section 2 (ll. 80–129): `K`-frames, canonical `K`-dual `K^\dag F`, Remark 2.1 (ll. 112–114,
  `isDual_adjoint_symm`), and reconstruction error operators at ll. 121–128.
* Section 3 (ll. 148–250, 368, 392): Definition 3.1 (`defn3point1`, `IsOneUniformDual`,
  `IsOneUniformDualPair`), Remark 3.2 (`rem3point2`, `IsOneUniformDual.inner_eq_trace_div_card`),
  Definition 3.3 (ll. 159–161, `IsTwoUniformDualPair`, `IsTwoUniformDual`), `\mathbb{O}_1`,
  Equation (2) (`equation4`), `r_m`, Equation (3) (`equation3point1`), and Equation (7)
  (`eqation7`).

## Formalization notes

None in this module; see `Papers/arxiv_2508_01964/README.md` (`## Formalization Notes`) for
downstream statement and example notes.
-/

public section
noncomputable section

namespace Papers.arxiv_2508_01964

open Module (finrank)
open scoped InnerProductSpace InnerProduct ComplexConjugate

/-! ### Section 2: Preliminaries and Canonical `K`-Dual on Finite-Dimensional Spaces -/

section AdjointPreliminaries

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [Fintype ι]

/-- If `G` is a `K`-dual of `F`, then `F` is a `K.adjoint`-dual of `G`. -/
theorem isDual_adjoint_symm {K : E →L[𝕜] E} {F G : ι → E} (h : KFrame.IsDual 𝕜 K F G) :
    KFrame.IsDual 𝕜 K.adjoint G F :=
  h.adjoint

/-- Symmetry of the operator norm between `(Θ_F^K)* D Θ_G^K` and `(Θ_G^K)* D Θ_F^K`. -/
theorem opNorm_erasureErrorOp_comm (F G : ι → E) (Λ : Finset ι) :
    ‖ContinuousLinearMap.erasureErrorOp 𝕜 G F Λ‖ =
      ‖ContinuousLinearMap.erasureErrorOp 𝕜 F G Λ‖ := by
  rw [← ContinuousLinearMap.adjoint_erasureErrorOp F G Λ]
  exact ContinuousLinearMap.adjoint.norm_map _

/-- Symmetry of the Gelfand spectral radius between `(Θ_F^K)* D Θ_G^K` and `(Θ_G^K)* D Θ_F^K`. -/
theorem gelfandRadius_erasureErrorOp_comm (F G : ι → E) (Λ : Finset ι) :
    gelfandRadius (ContinuousLinearMap.erasureErrorOp 𝕜 G F Λ) =
      gelfandRadius (ContinuousLinearMap.erasureErrorOp 𝕜 F G Λ) := by
  rw [← ContinuousLinearMap.adjoint_erasureErrorOp F G Λ,
    ContinuousLinearMap.gelfandRadius_adjoint]

end AdjointPreliminaries

section CanonicalKDualPointwise

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [FiniteDimensional 𝕜 E]

omit [CompleteSpace E] in
private lemma isClosed_range_clm (K : E →L[𝕜] E) : IsClosed (K.range : Set E) :=
  Submodule.isClosed_of_finiteDimensional K.range

variable (𝕜) in
/-- Canonical `K`-dual `i ↦ K^\dag (F i)` of a family `F` on a finite-dimensional Hilbert space. -/
def canonicalKDual (K : E →L[𝕜] E) (F : ι → E) (i : ι) : E :=
  K.moorePenrose (Submodule.isClosed_of_finiteDimensional K.range) (F i)

variable (𝕜) in
theorem canonicalKDual_def (K : E →L[𝕜] E) (F : ι → E) (i : ι) :
    canonicalKDual 𝕜 K F i =
      K.moorePenrose (Submodule.isClosed_of_finiteDimensional K.range) (F i) := by rfl

@[simp, grind =]
theorem canonicalKDual_apply (K : E →L[𝕜] E) (F : ι → E) (i : ι) :
    canonicalKDual 𝕜 K F i =
      K.moorePenrose (Submodule.isClosed_of_finiteDimensional K.range) (F i) := by rfl

/-- `canonicalKDual` agrees with `KFrame.canonicalDual`. -/
theorem canonicalKDual_eq_canonicalDual (K : E →L[𝕜] E) (F : ι → E) :
    canonicalKDual 𝕜 K F =
      KFrame.canonicalDual 𝕜 (Submodule.isClosed_of_finiteDimensional K.range) F := by rfl

/-- If `0 ≤ K`, then its Moore--Penrose pseudoinverse `K^\dag` is also positive (`0 ≤ K^\dag`). -/
theorem isPositive_moorePenrose_of_nonneg {K : E →L[𝕜] E} (hK : 0 ≤ K) :
    (K.moorePenrose (Submodule.isClosed_of_finiteDimensional K.range)).IsPositive := by
  let hcl : IsClosed (K.range : Set E) := Submodule.isClosed_of_finiteDimensional K.range
  let Kplus := K.moorePenrose hcl
  have hKpos : K.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp hK
  have hKadj : K.adjoint = K := hKpos.isSelfAdjoint.adjoint_eq
  have hadj : Kplus.adjoint = Kplus := by
    have h1 := (K.moorePenrose_adjoint hcl).symm
    have h2 : K.adjoint.moorePenrose (K.isClosed_range_adjoint_of_isClosed_range hcl) = Kplus := by
      congr 1
    exact h1.trans h2
  have hsym_kp : Kplus.toLinearMap.IsSymmetric :=
    (ContinuousLinearMap.isSelfAdjoint_iff'.mpr hadj).isSymmetric
  refine ⟨hsym_kp, fun x ↦ ?_⟩
  have hker_orth : ⟪Kplus x, x - K (Kplus x)⟫_𝕜 = 0 := by
    have hmem : Kplus x ∈ K.kerᗮ := K.moorePenrose_apply_mem_ker_orthogonal hcl x
    have hk : x - K (Kplus x) ∈ K.rangeᗮ := by
      rw [K.apply_moorePenrose_eq_starProjection hcl]
      exact K.range.sub_starProjection_mem_orthogonal x
    have hrange_orth : K.rangeᗮ = K.ker := by
      rw [K.orthogonal_range, hKadj]
    rw [hrange_orth] at hk
    exact (Submodule.mem_orthogonal' _ _).mp hmem _ hk
  have hinner : RCLike.re ⟪Kplus x, x⟫_𝕜 = RCLike.re ⟪K (Kplus x), Kplus x⟫_𝕜 := by
    have h1 : ⟪Kplus x, K (Kplus x) + (x - K (Kplus x))⟫_𝕜 = ⟪Kplus x, x⟫_𝕜 := by
      rw [add_sub_cancel]
    have h2 : ⟪Kplus x, x⟫_𝕜 = ⟪Kplus x, K (Kplus x)⟫_𝕜 := by
      rw [← h1, inner_add_right, hker_orth, add_zero]
    rw [h2, ← inner_conj_symm, RCLike.conj_re]
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, hinner,
    ← ContinuousLinearMap.reApplyInnerSelf_apply]
  exact hKpos.2 (Kplus x)

/-- For `0 ≤ K`, `⟪K^\dag (F i), F i⟫_𝕜` has nonnegative real part. -/
theorem re_inner_canonicalKDual_nonneg {K : E →L[𝕜] E} (hK : 0 ≤ K) (F : ι → E) (i : ι) :
    0 ≤ RCLike.re ⟪canonicalKDual 𝕜 K F i, F i⟫_𝕜 := by
  rw [canonicalKDual_apply, ← ContinuousLinearMap.reApplyInnerSelf_apply]
  exact (isPositive_moorePenrose_of_nonneg hK).2 (F i)

/-- For `0 ≤ K`, `⟪K^\dag (F i), F i⟫_𝕜` has zero imaginary part. -/
theorem im_inner_canonicalKDual_eq_zero {K : E →L[𝕜] E} (hK : 0 ≤ K) (F : ι → E) (i : ι) :
    RCLike.im ⟪canonicalKDual 𝕜 K F i, F i⟫_𝕜 = 0 := by
  have hpos := isPositive_moorePenrose_of_nonneg hK
  have hsym := (hpos.isSymmetric (F i) (F i)).trans (inner_conj_symm _ _).symm
  have him := congrArg RCLike.im hsym
  simp only [ContinuousLinearMap.coe_coe, RCLike.conj_im] at him
  rw [canonicalKDual_apply]
  linarith

/-- For `0 ≤ K`, `⟪K^\dag (F i), F i⟫_𝕜` equals its real part cast to `𝕜`. -/
theorem inner_canonicalKDual_eq_ofReal_re {K : E →L[𝕜] E} (hK : 0 ≤ K) (F : ι → E) (i : ι) :
    ⟪canonicalKDual 𝕜 K F i, F i⟫_𝕜 = (RCLike.re ⟪canonicalKDual 𝕜 K F i, F i⟫_𝕜 : 𝕜) := by
  apply RCLike.ext
  · rw [RCLike.ofReal_re]
  · rw [im_inner_canonicalKDual_eq_zero hK F i, RCLike.ofReal_im]

/-- For `0 ≤ K`, `⟪F i, K^\dag (F i)⟫_𝕜` equals `RCLike.re ⟪K^\dag (F i), F i⟫_𝕜` cast to `𝕜`. -/
theorem inner_self_canonicalKDual_eq_ofReal_re {K : E →L[𝕜] E} (hK : 0 ≤ K) (F : ι → E) (i : ι) :
    ⟪F i, canonicalKDual 𝕜 K F i⟫_𝕜 = (RCLike.re ⟪canonicalKDual 𝕜 K F i, F i⟫_𝕜 : 𝕜) := by
  rw [← inner_conj_symm]
  conv_lhs => rw [inner_canonicalKDual_eq_ofReal_re hK F i]
  rw [RCLike.conj_ofReal]

/-- For `0 ≤ K`, `‖⟪K^\dag (F i), F i⟫_𝕜‖ = RCLike.re ⟪K^\dag (F i), F i⟫_𝕜`. -/
theorem norm_inner_canonicalKDual_eq_re {K : E →L[𝕜] E} (hK : 0 ≤ K) (F : ι → E) (i : ι) :
    ‖⟪canonicalKDual 𝕜 K F i, F i⟫_𝕜‖ = RCLike.re ⟪canonicalKDual 𝕜 K F i, F i⟫_𝕜 := by
  conv_lhs => rw [inner_canonicalKDual_eq_ofReal_re hK F i]
  rw [RCLike.norm_ofReal, abs_of_nonneg (re_inner_canonicalKDual_nonneg hK F i)]

/-- For `0 ≤ K`, `RCLike.re ⟪K^\dag (F i), F i⟫_𝕜` equals `‖(K^\dag)^{1/2} (F i)‖ ^ 2`. -/
theorem re_inner_canonicalKDual_eq_norm_sqrt_sq {K : E →L[𝕜] E} (hK : 0 ≤ K) (F : ι → E)
    (i : ι) :
    RCLike.re ⟪canonicalKDual 𝕜 K F i, F i⟫_𝕜 =
      ‖((isPositive_moorePenrose_of_nonneg hK).toLinearMap.sqrt (F i) : E)‖ ^ 2 := by
  let hpos := (isPositive_moorePenrose_of_nonneg hK).toLinearMap
  rw [hpos.norm_sqrt_apply_sq, canonicalKDual_apply]
  rfl

/-- For `0 ≤ K` and a Parseval `K`-frame `F`, `F i ≠ 0` implies
`0 < RCLike.re ⟪K^\dag (F i), F i⟫_𝕜`. -/
theorem re_inner_canonicalKDual_pos_of_ne_zero [Fintype ι] {K : E →L[𝕜] E} (hK : 0 ≤ K)
    {F : ι → E} (hF : KFrame.IsParseval 𝕜 K F) {i : ι} (hFi : F i ≠ 0) :
    0 < RCLike.re ⟪canonicalKDual 𝕜 K F i, F i⟫_𝕜 := by
  rw [re_inner_canonicalKDual_eq_norm_sqrt_sq hK F i]
  refine sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hFi ?_)
  let hpos := (isPositive_moorePenrose_of_nonneg hK).toLinearMap
  have hmp : K.moorePenrose (isClosed_range_clm K) (F i) = 0 := by
    change (K.moorePenrose (isClosed_range_clm K)).toLinearMap (F i) = 0
    rw [← hpos.sqrt_sq, LinearMap.comp_apply, h0, map_zero]
  rw [← K.apply_moorePenrose_of_mem_range (isClosed_range_clm K)
    (hF.mem_range (isClosed_range_clm K) i), hmp, map_zero]

end CanonicalKDualPointwise

section CanonicalKDualFintype

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [FiniteDimensional 𝕜 E] [Fintype ι]

/-- For a Parseval `K`-frame `F`, `canonicalKDual 𝕜 K F` is a `K`-dual of `F`. -/
theorem isDual_canonicalKDual {K : E →L[𝕜] E} {F : ι → E} (hF : KFrame.IsParseval 𝕜 K F) :
    KFrame.IsDual 𝕜 K F (canonicalKDual 𝕜 K F) :=
  hF.isDual_canonicalDual (isClosed_range_clm K)

/-- For a Parseval `K`-frame `F`, `(F, canonicalKDual 𝕜 K F)` is a `K`-dual pair. -/
theorem isDualPair_canonicalKDual {K : E →L[𝕜] E} {F : ι → E} (hF : KFrame.IsParseval 𝕜 K F) :
    KFrame.IsDualPair 𝕜 K F (canonicalKDual 𝕜 K F) :=
  hF.isDualPair_canonicalDual (isClosed_range_clm K)

/-- Affine biorthogonal parameterization of all `K`-duals of a Parseval `K`-frame `F`. -/
theorem isDual_iff_exists_biorthogonal_add_canonicalKDual {K : E →L[𝕜] E} {F G : ι → E}
    (hF : KFrame.IsParseval 𝕜 K F) :
    KFrame.IsDual 𝕜 K F G ↔ ∃ U : ι → E,
      (∀ x : E, ∑ i, ⟪F i, x⟫_𝕜 • U i = 0) ∧ ∀ i, G i = canonicalKDual 𝕜 K F i + U i :=
  KFrame.isDual_iff_exists_biorthogonal_add (isClosed_range_clm K) hF

/-- For a Parseval `K`-frame `F`, `K (K^\dag (F i)) = F i` for every `i`. -/
theorem apply_canonicalKDual_of_isParseval {K : E →L[𝕜] E} {F : ι → E}
    (hF : KFrame.IsParseval 𝕜 K F) (i : ι) :
    K (canonicalKDual 𝕜 K F i) = F i := by
  rw [canonicalKDual_apply]
  exact K.apply_moorePenrose_of_mem_range (isClosed_range_clm K)
    (hF.mem_range (isClosed_range_clm K) i)

/-- For a Parseval `K`-frame `F`, `K^\dag (F i) = 0 ↔ F i = 0`. -/
theorem canonicalKDual_eq_zero_iff_of_isParseval {K : E →L[𝕜] E} {F : ι → E}
    (hF : KFrame.IsParseval 𝕜 K F) (i : ι) :
    canonicalKDual 𝕜 K F i = 0 ↔ F i = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [canonicalKDual_apply, h, map_zero]⟩
  have h1 := apply_canonicalKDual_of_isParseval hF i
  rw [h, map_zero] at h1
  exact h1.symm

/-- Linear independence of `{F i}_{i ∈ s}` transfers to `{c i • K^\dag (F i)}_{i ∈ s}`. -/
theorem linearIndependent_smul_canonicalKDual_of_isParseval {K : E →L[𝕜] E} {F : ι → E}
    (hF : KFrame.IsParseval 𝕜 K F) {s : Finset ι}
    (hlin : LinearIndependent 𝕜 (fun i : s ↦ F i.1)) {c : ι → 𝕜} (hc : ∀ i ∈ s, c i ≠ 0) :
    LinearIndependent 𝕜 (fun i : s ↦ c i.1 • canonicalKDual 𝕜 K F i.1) := by
  rw [linearIndependent_iff'] at hlin ⊢
  intro t g hg j hj
  have hK := congrArg K hg
  rw [map_sum, map_zero] at hK
  have hK' : ∑ i ∈ t, (g i * c i.1) • F i.1 = 0 := by
    rw [← hK]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_smul, map_smul, apply_canonicalKDual_of_isParseval hF i.1, smul_smul]
  exact (mul_eq_zero.mp (hlin t (fun i ↦ g i * c i.1) hK' j hj)).resolve_right (hc j.1 j.2)

end CanonicalKDualFintype

/-! ### Section 3: `1`-Uniform and `2`-Uniform `K`-Dual Pairs -/

section Uniformity

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]

variable (𝕜) in
/-- A family `G` is a `1`-uniform `K`-dual of `F` if `G` is a `K`-dual of `F` and `⟪G i, F i⟫_𝕜`
is constant across `i`. -/
def IsOneUniformDual (K : E →L[𝕜] E) (F G : ι → E) : Prop :=
  KFrame.IsDual 𝕜 K F G ∧ ∃ c : 𝕜, ∀ i : ι, ⟪G i, F i⟫_𝕜 = c

variable (𝕜) in
theorem isOneUniformDual_def (K : E →L[𝕜] E) (F G : ι → E) :
    IsOneUniformDual 𝕜 K F G =
      (KFrame.IsDual 𝕜 K F G ∧ ∃ c : 𝕜, ∀ i : ι, ⟪G i, F i⟫_𝕜 = c) := by rfl

@[simp, grind =]
theorem isOneUniformDual_iff {K : E →L[𝕜] E} {F G : ι → E} :
    IsOneUniformDual 𝕜 K F G ↔ KFrame.IsDual 𝕜 K F G ∧ ∃ c : 𝕜, ∀ i : ι, ⟪G i, F i⟫_𝕜 = c := by
  rfl

/-- Equivalence of `IsOneUniformDual` with constancy of `⟪F i, G i⟫_𝕜`. -/
theorem isOneUniformDual_iff_inner_flip {K : E →L[𝕜] E} {F G : ι → E} :
    IsOneUniformDual 𝕜 K F G ↔ KFrame.IsDual 𝕜 K F G ∧ ∃ c : 𝕜, ∀ i : ι, ⟪F i, G i⟫_𝕜 = c := by
  rw [isOneUniformDual_iff]
  refine and_congr_right' ⟨fun ⟨c, hc⟩ ↦ ⟨star c, fun i ↦ ?_⟩, fun ⟨c, hc⟩ ↦ ⟨star c, fun i ↦ ?_⟩⟩
  · rw [← inner_conj_symm, hc i]; rfl
  · rw [← inner_conj_symm, hc i]; rfl

variable (𝕜) in
/-- A `1`-uniform `K`-dual `G` of `F` is `2`-uniform if `⟪G j, F i⟫_𝕜 * ⟪G i, F j⟫_𝕜` is constant
across all distinct pairs `i ≠ j`. -/
def IsTwoUniformDual (K : E →L[𝕜] E) (F G : ι → E) : Prop :=
  IsOneUniformDual 𝕜 K F G ∧ ∃ c' : 𝕜, ∀ i j : ι, i ≠ j → ⟪G j, F i⟫_𝕜 * ⟪G i, F j⟫_𝕜 = c'

variable (𝕜) in
theorem isTwoUniformDual_def (K : E →L[𝕜] E) (F G : ι → E) :
    IsTwoUniformDual 𝕜 K F G = (IsOneUniformDual 𝕜 K F G ∧
      ∃ c' : 𝕜, ∀ i j : ι, i ≠ j → ⟪G j, F i⟫_𝕜 * ⟪G i, F j⟫_𝕜 = c') := by rfl

@[simp, grind =]
theorem isTwoUniformDual_iff {K : E →L[𝕜] E} {F G : ι → E} :
    IsTwoUniformDual 𝕜 K F G ↔ IsOneUniformDual 𝕜 K F G ∧
      ∃ c' : 𝕜, ∀ i j : ι, i ≠ j → ⟪G j, F i⟫_𝕜 * ⟪G i, F j⟫_𝕜 = c' := by rfl

section CompleteUniformity

variable [CompleteSpace E]

variable (𝕜) in
/-- A pair `(F, G)` is a `1`-uniform `K`-dual pair if `(F, G)` is a `K`-dual pair and
`⟪G i, F i⟫_𝕜` is constant across `i`. -/
def IsOneUniformDualPair (K : E →L[𝕜] E) (F G : ι → E) : Prop :=
  KFrame.IsDualPair 𝕜 K F G ∧ ∃ c : 𝕜, ∀ i : ι, ⟪G i, F i⟫_𝕜 = c

variable (𝕜) in
theorem isOneUniformDualPair_def (K : E →L[𝕜] E) (F G : ι → E) :
    IsOneUniformDualPair 𝕜 K F G =
      (KFrame.IsDualPair 𝕜 K F G ∧ ∃ c : 𝕜, ∀ i : ι, ⟪G i, F i⟫_𝕜 = c) := by rfl

@[simp, grind =]
theorem isOneUniformDualPair_iff {K : E →L[𝕜] E} {F G : ι → E} :
    IsOneUniformDualPair 𝕜 K F G ↔
      KFrame.IsDualPair 𝕜 K F G ∧ ∃ c : 𝕜, ∀ i : ι, ⟪G i, F i⟫_𝕜 = c := by rfl

theorem isOneUniformDualPair_iff_isOneUniformDual {K : E →L[𝕜] E} {F G : ι → E} :
    IsOneUniformDualPair 𝕜 K F G ↔ IsOneUniformDual 𝕜 K F G := by
  rw [isOneUniformDualPair_iff, isOneUniformDual_iff, KFrame.isDualPair_iff_isDual]

variable (𝕜) in
/-- A `1`-uniform `K`-dual pair `(F, G)` is `2`-uniform if `⟪G j, F i⟫_𝕜 * ⟪G i, F j⟫_𝕜` is
constant across all distinct pairs `i ≠ j`. -/
def IsTwoUniformDualPair (K : E →L[𝕜] E) (F G : ι → E) : Prop :=
  IsOneUniformDualPair 𝕜 K F G ∧ ∃ c' : 𝕜, ∀ i j : ι, i ≠ j → ⟪G j, F i⟫_𝕜 * ⟪G i, F j⟫_𝕜 = c'

variable (𝕜) in
theorem isTwoUniformDualPair_def (K : E →L[𝕜] E) (F G : ι → E) :
    IsTwoUniformDualPair 𝕜 K F G = (IsOneUniformDualPair 𝕜 K F G ∧
      ∃ c' : 𝕜, ∀ i j : ι, i ≠ j → ⟪G j, F i⟫_𝕜 * ⟪G i, F j⟫_𝕜 = c') := by rfl

@[simp, grind =]
theorem isTwoUniformDualPair_iff {K : E →L[𝕜] E} {F G : ι → E} :
    IsTwoUniformDualPair 𝕜 K F G ↔ IsOneUniformDualPair 𝕜 K F G ∧
      ∃ c' : 𝕜, ∀ i j : ι, i ≠ j → ⟪G j, F i⟫_𝕜 * ⟪G i, F j⟫_𝕜 = c' := by rfl

theorem isTwoUniformDualPair_iff_isTwoUniformDual {K : E →L[𝕜] E} {F G : ι → E} :
    IsTwoUniformDualPair 𝕜 K F G ↔ IsTwoUniformDual 𝕜 K F G := by
  rw [isTwoUniformDualPair_iff, isTwoUniformDual_iff, isOneUniformDualPair_iff_isOneUniformDual]

end CompleteUniformity

/-- For any `1`-uniform `K`-dual `G` of `F` on a nonempty finite index type `ι`,
`⟪G i, F i⟫_𝕜 = tr(K) / Fintype.card ι`. -/
theorem IsOneUniformDual.inner_eq_trace_div_card [Nonempty ι] [FiniteDimensional 𝕜 E]
    {K : E →L[𝕜] E} {F G : ι → E} (h : IsOneUniformDual 𝕜 K F G) (i : ι) :
    ⟪G i, F i⟫_𝕜 = LinearMap.trace 𝕜 E K.toLinearMap / (Fintype.card ι : 𝕜) := by
  obtain ⟨hdual, c, hc⟩ := h
  have htr := hdual.sum_inner_eq_trace
  simp_rw [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at htr
  have hN : (Fintype.card ι : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hc i, ← htr, mul_div_cancel_left₀ c hN]

/-- For any `1`-uniform `K`-dual pair `(F, G)` on a nonempty finite index type `ι`,
`⟪G i, F i⟫_𝕜 = tr(K) / Fintype.card ι`. -/
theorem IsOneUniformDualPair.inner_eq_trace_div_card [CompleteSpace E] [Nonempty ι]
    [FiniteDimensional 𝕜 E] {K : E →L[𝕜] E} {F G : ι → E}
    (h : IsOneUniformDualPair 𝕜 K F G) (i : ι) :
    ⟪G i, F i⟫_𝕜 = LinearMap.trace 𝕜 E K.toLinearMap / (Fintype.card ι : 𝕜) :=
  IsOneUniformDual.inner_eq_trace_div_card ⟨h.1.1, h.2⟩ i

/-- Off-diagonal cyclic sum identity for any `1`-uniform `K`-dual `G` of `F`:
`∑ i, ∑ j ≠ i, ⟪G i, F j⟫_𝕜 * ⟪G j, F i⟫_𝕜 = tr(K^2) - (tr K)^2 / Fintype.card ι`. -/
theorem IsOneUniformDual.sum_offDiag_inner_mul_inner_eq [DecidableEq ι] [Nonempty ι]
    [FiniteDimensional 𝕜 E] {K : E →L[𝕜] E} {F G : ι → E} (h : IsOneUniformDual 𝕜 K F G) :
    (∑ i : ι, ∑ j ∈ Finset.univ.erase i, ⟪G i, F j⟫_𝕜 * ⟪G j, F i⟫_𝕜) =
      LinearMap.trace 𝕜 E (K ∘L K).toLinearMap -
        (LinearMap.trace 𝕜 E K.toLinearMap) ^ 2 / (Fintype.card ι : 𝕜) := by
  have hsq := h.1.sum_inner_mul_inner_eq_trace_sq
  have hsplit : (∑ i : ι, ∑ j : ι, ⟪G i, F j⟫_𝕜 * ⟪G j, F i⟫_𝕜) =
      (∑ i : ι, ⟪G i, F i⟫_𝕜 * ⟪G i, F i⟫_𝕜) +
        ∑ i : ι, ∑ j ∈ Finset.univ.erase i, ⟪G i, F j⟫_𝕜 * ⟪G j, F i⟫_𝕜 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)).symm
  have hdiag : (∑ i : ι, ⟪G i, F i⟫_𝕜 * ⟪G i, F i⟫_𝕜) =
      (LinearMap.trace 𝕜 E K.toLinearMap) ^ 2 / (Fintype.card ι : 𝕜) := by
    have hN : (Fintype.card ι : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp_rw [h.inner_eq_trace_div_card, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hN]
  rw [hsplit, hdiag] at hsq
  exact eq_sub_of_add_eq' hsq

/-- Off-diagonal cyclic product formula for any `2`-uniform `K`-dual `G` of `F` when
`2 ≤ Fintype.card ι`. -/
theorem IsTwoUniformDual.offDiag_inner_mul_inner_eq [FiniteDimensional 𝕜 E]
    (hN2 : 2 ≤ Fintype.card ι) {K : E →L[𝕜] E} {F G : ι → E} (h : IsTwoUniformDual 𝕜 K F G)
    {i j : ι} (hij : i ≠ j) :
    ⟪G j, F i⟫_𝕜 * ⟪G i, F j⟫_𝕜 =
      (LinearMap.trace 𝕜 E (K ∘L K).toLinearMap -
        (LinearMap.trace 𝕜 E K.toLinearMap) ^ 2 / (Fintype.card ι : 𝕜)) /
        ((Fintype.card ι : 𝕜) * ((Fintype.card ι - 1 : ℕ) : 𝕜)) := by
  classical
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨h1, c', hc'⟩ := h
  have hsum := h1.sum_offDiag_inner_mul_inner_eq
  have hconst : (∑ a : ι, ∑ b ∈ Finset.univ.erase a, ⟪G a, F b⟫_𝕜 * ⟪G b, F a⟫_𝕜) =
      ((Fintype.card ι : 𝕜) * ((Fintype.card ι - 1 : ℕ) : 𝕜)) * c' := by
    have hinner : ∀ a : ι, (∑ b ∈ Finset.univ.erase a, ⟪G a, F b⟫_𝕜 * ⟪G b, F a⟫_𝕜) =
        ((Fintype.card ι - 1 : ℕ) : 𝕜) * c' := fun a ↦ by
      have heq : ∀ b ∈ Finset.univ.erase a, ⟪G a, F b⟫_𝕜 * ⟪G b, F a⟫_𝕜 = c' := fun b hb ↦ by
        rw [mul_comm]; exact hc' a b (Finset.ne_of_mem_erase hb).symm
      rw [Finset.sum_congr rfl heq, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a),
        Finset.card_univ, nsmul_eq_mul]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
  rw [hconst] at hsum
  have hdenom : ((Fintype.card ι : 𝕜) * ((Fintype.card ι - 1 : ℕ) : 𝕜)) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))
  rw [hc' i j hij, ← hsum, mul_div_cancel_left₀ c' hdenom]

end Uniformity

/-! ### Erasure Error Functionals -/

section ErasureErrors

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]

variable (𝕜) in
/-- Worst-case `m`-erasure operator-norm reconstruction error `sSup {‖erasureErrorOp 𝕜 F G Λ‖}`
over erasure subsets `Λ : Finset ι` of cardinality `m`. -/
def opNormError (m : ℕ) (F G : ι → E) : ℝ :=
  sSup {r : ℝ | ∃ Λ : Finset ι, Λ.card = m ∧ r = ‖ContinuousLinearMap.erasureErrorOp 𝕜 F G Λ‖}

variable (𝕜) in
theorem opNormError_def (m : ℕ) (F G : ι → E) :
    opNormError 𝕜 m F G =
      sSup {r : ℝ | ∃ Λ : Finset ι, Λ.card = m ∧
        r = ‖ContinuousLinearMap.erasureErrorOp 𝕜 F G Λ‖} := by rfl

variable (𝕜) in
/-- Worst-case `1`-erasure operator-norm reconstruction error `opNormError 𝕜 1 F G`. -/
def opNormErrorOne (F G : ι → E) : ℝ :=
  opNormError 𝕜 1 F G

variable (𝕜) in
theorem opNormErrorOne_def (F G : ι → E) :
    opNormErrorOne 𝕜 F G = opNormError 𝕜 1 F G := by rfl

private lemma bddAbove_erasureSet {α : Type*} [Finite α] (m : ℕ) (f : Finset α → ℝ) :
    BddAbove {r : ℝ | ∃ Λ : Finset α, Λ.card = m ∧ r = f Λ} := by
  cases nonempty_fintype α
  refine Set.Finite.bddAbove ?_
  refine ((Set.finite_univ : (Set.univ : Set (Finset α)).Finite).image f).subset ?_
  rintro _ ⟨Λ, _, rfl⟩
  exact ⟨Λ, trivial, rfl⟩

private lemma nonempty_finset_card {m : ℕ} (hm : m ≤ Fintype.card ι) :
    ∃ Λ : Finset ι, Λ.card = m := by
  have hm' : m ≤ (Finset.univ : Finset ι).card := by rwa [Finset.card_univ]
  exact (Finset.exists_subset_card_eq hm').imp fun _ h ↦ h.2

/-- Nonnegativity of `opNormError`. -/
theorem opNormError_nonneg (m : ℕ) (F G : ι → E) : 0 ≤ opNormError 𝕜 m F G := by
  by_cases hm : m ≤ Fintype.card ι
  · obtain ⟨Λ, hΛ⟩ := nonempty_finset_card hm
    exact (norm_nonneg _).trans (le_csSup (bddAbove_erasureSet m _) ⟨Λ, hΛ, rfl⟩)
  · have hemp : {r : ℝ | ∃ Λ : Finset ι, Λ.card = m ∧
        r = ‖ContinuousLinearMap.erasureErrorOp 𝕜 F G Λ‖} = ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro Λ hΛ _
      exact hm (hΛ ▸ Λ.card_le_univ)
    rw [opNormError_def, hemp, Real.sSup_empty]

theorem opNormErrorOne_nonneg (F G : ι → E) : 0 ≤ opNormErrorOne 𝕜 F G :=
  opNormError_nonneg 1 F G

/-- Worst-case `1`-erasure operator-norm error equals `max_i ‖F i‖ * ‖G i‖` on a nonempty
finite index type. -/
theorem opNormErrorOne_eq_sup' [Nonempty ι] (F G : ι → E) :
    opNormErrorOne 𝕜 F G =
      Finset.univ.sup' Finset.univ_nonempty (fun i : ι ↦ ‖F i‖ * ‖G i‖) := by
  rw [opNormErrorOne_def, opNormError_def]
  apply le_antisymm
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    refine csSup_le ⟨‖ContinuousLinearMap.erasureErrorOp 𝕜 F G {i₀}‖, {i₀},
      Finset.card_singleton i₀, rfl⟩ ?_
    rintro _ ⟨Λ, hcard, rfl⟩
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard
    rw [ContinuousLinearMap.opNorm_erasureErrorOp_singleton]
    exact Finset.le_sup' (fun j : ι ↦ ‖F j‖ * ‖G j‖) (Finset.mem_univ i)
  · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    rw [← ContinuousLinearMap.opNorm_erasureErrorOp_singleton (𝕜 := 𝕜) F G i]
    exact le_csSup (bddAbove_erasureSet 1 _) ⟨{i}, Finset.card_singleton i, rfl⟩

variable (𝕜) in
theorem le_opNormErrorOne (F G : ι → E) (i : ι) :
    ‖F i‖ * ‖G i‖ ≤ opNormErrorOne 𝕜 F G := by
  have : Nonempty ι := ⟨i⟩
  rw [opNormErrorOne_eq_sup']
  exact Finset.le_sup' (fun j : ι ↦ ‖F j‖ * ‖G j‖) (Finset.mem_univ i)

theorem opNormErrorOne_le_iff [Nonempty ι] {F G : ι → E} {B : ℝ} :
    opNormErrorOne 𝕜 F G ≤ B ↔ ∀ i : ι, ‖F i‖ * ‖G i‖ ≤ B := by
  rw [opNormErrorOne_eq_sup', Finset.sup'_le_iff]
  simp

theorem opNormError_map_unitary [CompleteSpace E] (U : unitary (E →L[𝕜] E)) (m : ℕ)
    (F G : ι → E) :
    opNormError 𝕜 m (fun i ↦ (U : E →L[𝕜] E) (F i)) (fun i ↦ (U : E →L[𝕜] E) (G i)) =
      opNormError 𝕜 m F G := by
  simp only [opNormError_def, ContinuousLinearMap.opNorm_erasureErrorOp_map_unitary]

@[simp]
theorem opNormErrorOne_map_unitary [CompleteSpace E] (U : unitary (E →L[𝕜] E)) (F G : ι → E) :
    opNormErrorOne 𝕜 (fun i ↦ (U : E →L[𝕜] E) (F i)) (fun i ↦ (U : E →L[𝕜] E) (G i)) =
      opNormErrorOne 𝕜 F G :=
  opNormError_map_unitary U 1 F G

variable (𝕜) in
/-- Worst-case `m`-erasure spectral-radius reconstruction error
`sSup {gelfandRadius (erasureErrorOp 𝕜 F G Λ)}` over subsets `Λ : Finset ι` of cardinality `m`.
-/
def spectralError (m : ℕ) (F G : ι → E) : ℝ :=
  sSup {r : ℝ | ∃ Λ : Finset ι, Λ.card = m ∧
    r = gelfandRadius (ContinuousLinearMap.erasureErrorOp 𝕜 F G Λ)}

variable (𝕜) in
theorem spectralError_def (m : ℕ) (F G : ι → E) :
    spectralError 𝕜 m F G =
      sSup {r : ℝ | ∃ Λ : Finset ι, Λ.card = m ∧
        r = gelfandRadius (ContinuousLinearMap.erasureErrorOp 𝕜 F G Λ)} := by rfl

/-- Nonnegativity of `spectralError`. -/
theorem spectralError_nonneg (m : ℕ) (F G : ι → E) : 0 ≤ spectralError 𝕜 m F G := by
  by_cases hm : m ≤ Fintype.card ι
  · obtain ⟨Λ, hΛ⟩ := nonempty_finset_card hm
    exact (gelfandRadius_nonneg _).trans (le_csSup (bddAbove_erasureSet m _) ⟨Λ, hΛ, rfl⟩)
  · have hemp : {r : ℝ | ∃ Λ : Finset ι, Λ.card = m ∧
        r = gelfandRadius (ContinuousLinearMap.erasureErrorOp 𝕜 F G Λ)} = ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro Λ hΛ _
      exact hm (hΛ ▸ Λ.card_le_univ)
    rw [spectralError_def, hemp, Real.sSup_empty]

/-- Worst-case `1`-erasure spectral-radius error equals `max_i ‖⟪G i, F i⟫_𝕜‖` on a nonempty
finite index type. -/
theorem spectralError_one_eq_sup' [Nonempty ι] (F G : ι → E) :
    spectralError 𝕜 1 F G =
      Finset.univ.sup' Finset.univ_nonempty (fun i : ι ↦ ‖⟪G i, F i⟫_𝕜‖) := by
  have hnorm : ∀ i : ι, ‖⟪F i, G i⟫_𝕜‖ = ‖⟪G i, F i⟫_𝕜‖ := fun i ↦ by
    rw [← inner_conj_symm, RCLike.norm_conj]
  rw [spectralError_def]
  apply le_antisymm
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    refine csSup_le ⟨gelfandRadius (ContinuousLinearMap.erasureErrorOp 𝕜 F G {i₀}), {i₀},
      Finset.card_singleton i₀, rfl⟩ ?_
    rintro _ ⟨Λ, hcard, rfl⟩
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard
    rw [ContinuousLinearMap.gelfandRadius_erasureErrorOp_singleton, hnorm i]
    exact Finset.le_sup' (fun j : ι ↦ ‖⟪G j, F j⟫_𝕜‖) (Finset.mem_univ i)
  · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    rw [← hnorm i, ← ContinuousLinearMap.gelfandRadius_erasureErrorOp_singleton F G i]
    exact le_csSup (bddAbove_erasureSet 1 _) ⟨{i}, Finset.card_singleton i, rfl⟩

theorem le_spectralError_one (F G : ι → E) (i : ι) :
    ‖⟪G i, F i⟫_𝕜‖ ≤ spectralError 𝕜 1 F G := by
  have : Nonempty ι := ⟨i⟩
  rw [spectralError_one_eq_sup']
  exact Finset.le_sup' (fun j : ι ↦ ‖⟪G j, F j⟫_𝕜‖) (Finset.mem_univ i)

theorem spectralError_one_le_iff [Nonempty ι] {F G : ι → E} {B : ℝ} :
    spectralError 𝕜 1 F G ≤ B ↔ ∀ i : ι, ‖⟪G i, F i⟫_𝕜‖ ≤ B := by
  rw [spectralError_one_eq_sup', Finset.sup'_le_iff]
  simp

theorem le_spectralError_two [DecidableEq ι] (F G : ι → E) {i j : ι} (hij : i ≠ j) :
    gelfandRadius (ContinuousLinearMap.erasureErrorOp 𝕜 F G {i, j}) ≤ spectralError 𝕜 2 F G :=
  le_csSup (bddAbove_erasureSet 2 _) ⟨{i, j}, Finset.card_pair hij, rfl⟩

theorem spectralError_two_le_iff [DecidableEq ι] (hN2 : 2 ≤ Fintype.card ι) {F G : ι → E}
    {B : ℝ} :
    spectralError 𝕜 2 F G ≤ B ↔
      ∀ i j : ι, i ≠ j → gelfandRadius (ContinuousLinearMap.erasureErrorOp 𝕜 F G {i, j}) ≤ B := by
  refine ⟨fun h i j hij ↦ (le_spectralError_two F G hij).trans h, fun h ↦ ?_⟩
  obtain ⟨Λ₀, hΛ₀⟩ := nonempty_finset_card hN2
  rw [spectralError_def]
  refine csSup_le ⟨gelfandRadius (ContinuousLinearMap.erasureErrorOp 𝕜 F G Λ₀), Λ₀, hΛ₀, rfl⟩ ?_
  rintro _ ⟨Λ, hcard, rfl⟩
  obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hcard
  exact h i j hij

@[simp]
theorem spectralError_map_unitary [CompleteSpace E] (U : unitary (E →L[𝕜] E)) (m : ℕ)
    (F G : ι → E) :
    spectralError 𝕜 m (fun i ↦ (U : E →L[𝕜] E) (F i)) (fun i ↦ (U : E →L[𝕜] E) (G i)) =
      spectralError 𝕜 m F G := by
  simp only [spectralError_def, ContinuousLinearMap.gelfandRadius_erasureErrorOp_map_unitary]

end ErasureErrors

end Papers.arxiv_2508_01964

end
