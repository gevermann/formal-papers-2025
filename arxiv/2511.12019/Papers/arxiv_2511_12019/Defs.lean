module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jyoti, Lalit Kumar Vashisht, "On
   perturbation of Hilbert-Schmidt frames", arXiv:2511.12019 (v1),
   https://arxiv.org/abs/2511.12019v1, DOI: https://doi.org/10.1007/s40840-026-02104-7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GeneralizedFrame.Defs
public import PaperLib.Analysis.InnerProductSpace.WeavingFrame
public import PaperLib.Analysis.OperatorIdeal.MultilinearHilbertSchmidt

/-!
# Hilbert–Schmidt Frame Weaving: Core Definitions and Estimation Lemmas

Operator-valued weaving, rank-one coordinate operators, the canonical `ℕ+`-indexed orthonormal
basis of `ℓ²(ℕ+, 𝕜)`, and series, Cauchy–Schwarz, and perturbation estimation lemmas for
*On perturbation of Hilbert-Schmidt frames* (`arXiv:2511.12019v1`,
`JyotiVashisht.tex`), built over `TauCeti.HilbertSchmidtOp`,
`TauCeti.HilbertSchmidtOp.rankOne`, `InnerProductSpace.weaveFamily`, and
`InnerProductSpace.IsGFrameWithBounds`.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2511_12019`:

- Weaving: `hsWeaving`, `hsWeaving_def`, `hsWeaving_apply_mem`, `hsWeaving_apply_notMem`,
  `hsWeaving_empty`, `hsWeaving_univ`.
- Rank-one coordinate operators: `rankOneCoordCLM`, `rankOneCoordCLM_def`,
  `rankOneCoordCLM_apply`, `norm_rankOneCoordCLM_apply`, `opNorm_rankOneCoordCLM`,
  `inner_rankOneCoordCLM_apply`.
- Canonical `ℓ²(ℕ+, 𝕜)` basis: `pnatL2Basis`, `pnatL2Basis_def`, `inner_pnatL2Basis_apply`,
  `norm_pnatL2Basis`, `inner_pnatL2Basis_self`, `inner_pnatL2Basis_of_ne`,
  `inner_pnatL2Basis_eq_ite`, `pnatL2Basis_apply`, `hasSum_norm_sq_pnatL2`,
  `summable_norm_sq_pnatL2`, `tsum_norm_sq_pnatL2`, `norm_sq_apply_le_pnatL2`.
- Norm, Cauchy–Schwarz, weaving-series, and frame-stability lemmas:
  `abs_norm_sq_sub_norm_sq_le`, `norm_sub_sq_eq_add_sub_two_re_inner`, `norm_add_sq_le_two_mul`,
  `finset_sum_mul_le_sqrt_mul_sqrt`, `summable_mul_of_summable_sq`, `tsum_mul_le_sqrt_mul_sqrt`,
  `summable_hsWeaving_of_summable`, `summable_hsWeaving_of_finite`, `tsum_hsWeaving_le_add`,
  `tsum_hsWeaving_sub_eq_finset`, `summable_norm_sq_subtype`, `tsum_subtype_norm_sq_le`,
  `summable_hsWeaving_diff_bound`, `abs_tsum_hsWeaving_sub_le`,
  `isGFrameWithBounds_of_tsum_sub_le`.

## Source correspondence

From `JyotiVashisht.tex`:

- `\label{sec2}` (`Notation and Definitions`): `hsWeaving`, `rankOneCoordCLM`, together with
  `TauCeti.HilbertSchmidtOp`, `TauCeti.HilbertSchmidtOp.rankOne`,
  `InnerProductSpace.weaveFamily`, `InnerProductSpace.IsGBesselWithBound`,
  `InnerProductSpace.IsGFrameWithBounds`, `InnerProductSpace.IsGFrame`, and
  `InnerProductSpace.IsParsevalGFrame`.
- `\label{exa2}`, `\label{th5exa}`: `pnatL2Basis` and its orthonormality and Parseval API.
- `\label{thm1}`, `\label{th5}`:
  norm-difference, Cauchy–Schwarz, weaving-series, and `isGFrameWithBounds_of_tsum_sub_le`
  estimation infrastructure.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_12019

open ContinuousLinearMap Filter InnerProductSpace Set
open scoped InnerProductSpace lp

/-! ### Weaving of Hilbert–Schmidt operator families -/

section Weaving

variable {𝕜 H K ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]

/-- Pointwise weaving of two Hilbert–Schmidt operator families `F` and `G` along a subset
`σ : Set ι`: selects `F i` for `i ∈ σ` and `G i` for `i ∉ σ`, defined via the canonical
`InnerProductSpace.weaveFamily`. -/
noncomputable abbrev hsWeaving
    (F G : ι → H →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 K K) (σ : Set ι) :
    ι → H →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 K K :=
  InnerProductSpace.weaveFamily σ F G

/-- Definitional equation for `hsWeaving`. -/
theorem hsWeaving_def (F G : ι → H →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 K K) (σ : Set ι) :
    hsWeaving F G σ = fun i ↦ @ite _ (i ∈ σ) (Classical.propDecidable _) (F i) (G i) :=
  InnerProductSpace.weaveFamily_def σ F G

/-- On indices `i ∈ σ`, the weaving `hsWeaving F G σ` evaluates to `F i`. -/
theorem hsWeaving_apply_mem {F G : ι → H →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 K K} {σ : Set ι}
    {i : ι} (hi : i ∈ σ) : hsWeaving F G σ i = F i :=
  InnerProductSpace.weaveFamily_apply_of_mem F G hi

/-- On indices `i ∉ σ`, the weaving `hsWeaving F G σ` evaluates to `G i`. -/
theorem hsWeaving_apply_notMem {F G : ι → H →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 K K} {σ : Set ι}
    {i : ι} (hi : i ∉ σ) : hsWeaving F G σ i = G i :=
  InnerProductSpace.weaveFamily_apply_of_notMem F G hi

/-- Weaving along the empty set recovers the second family `G`. -/
theorem hsWeaving_empty (F G : ι → H →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 K K) :
    hsWeaving F G ∅ = G :=
  InnerProductSpace.weaveFamily_empty F G

/-- Weaving along `Set.univ` recovers the first family `F`. -/
theorem hsWeaving_univ (F G : ι → H →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 K K) :
    hsWeaving F G Set.univ = F :=
  InnerProductSpace.weaveFamily_univ F G

end Weaving

/-! ### Rank-one coordinate operators into Hilbert–Schmidt operators -/

section RankOneCoord

variable {𝕜 H K : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]

/-- The bounded linear operator `x ↦ ⟪u, x⟫_𝕜 • rankOne v w` from `H` to
`TauCeti.HilbertSchmidtOp 𝕜 K K`. -/
noncomputable def rankOneCoordCLM (u : H) (v w : K) :
    H →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 K K :=
  (innerSL 𝕜 u).smulRight (TauCeti.HilbertSchmidtOp.rankOne (𝕜 := 𝕜) v w)

/-- Definitional equation for `rankOneCoordCLM`. -/
theorem rankOneCoordCLM_def (u : H) (v w : K) :
    rankOneCoordCLM (𝕜 := 𝕜) u v w =
      (innerSL 𝕜 u).smulRight
        (TauCeti.HilbertSchmidtOp.rankOne (𝕜 := 𝕜) v w) := by rfl

/-- Pointwise evaluation of `rankOneCoordCLM`. -/
@[simp, grind =]
theorem rankOneCoordCLM_apply (u : H) (v w : K) (x : H) :
    rankOneCoordCLM (𝕜 := 𝕜) u v w x =
      ⟪u, x⟫_𝕜 • TauCeti.HilbertSchmidtOp.rankOne (𝕜 := 𝕜) v w := by rfl

/-- Hilbert–Schmidt norm of `rankOneCoordCLM u v w x`. -/
theorem norm_rankOneCoordCLM_apply (u : H) (v w : K) (x : H) :
    ‖rankOneCoordCLM (𝕜 := 𝕜) u v w x‖ = ‖⟪u, x⟫_𝕜‖ * (‖v‖ * ‖w‖) := by
  rw [rankOneCoordCLM_apply, norm_smul, TauCeti.HilbertSchmidtOp.norm_rankOne]

/-- Operator norm of `rankOneCoordCLM u v w`. -/
theorem opNorm_rankOneCoordCLM (u : H) (v w : K) :
    ‖rankOneCoordCLM (𝕜 := 𝕜) u v w‖ = ‖u‖ * (‖v‖ * ‖w‖) := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    rw [norm_rankOneCoordCLM_apply]
    calc ‖⟪u, x⟫_𝕜‖ * (‖v‖ * ‖w‖)
        ≤ (‖u‖ * ‖x‖) * (‖v‖ * ‖w‖) :=
          mul_le_mul_of_nonneg_right (norm_inner_le_norm u x) (by positivity)
      _ = ‖u‖ * (‖v‖ * ‖w‖) * ‖x‖ := by ring
  · by_cases hu : u = 0
    · subst hu
      simp [norm_nonneg]
    · have hmul : (‖u‖ * (‖v‖ * ‖w‖)) * ‖u‖ ≤ ‖rankOneCoordCLM (𝕜 := 𝕜) u v w‖ * ‖u‖ := by
        calc (‖u‖ * (‖v‖ * ‖w‖)) * ‖u‖
            = ‖u‖ * ‖u‖ * (‖v‖ * ‖w‖) := by ring
          _ = ‖rankOneCoordCLM (𝕜 := 𝕜) u v w u‖ := by
            rw [norm_rankOneCoordCLM_apply, inner_self_eq_norm_sq_to_K, norm_pow,
              RCLike.norm_coe_norm]
            ring
          _ ≤ ‖rankOneCoordCLM (𝕜 := 𝕜) u v w‖ * ‖u‖ :=
            (rankOneCoordCLM (𝕜 := 𝕜) u v w).le_opNorm u
      exact le_of_mul_le_mul_right hmul (norm_pos_iff.mpr hu)

/-- Hilbert–Schmidt inner product of two `rankOneCoordCLM` values. -/
theorem inner_rankOneCoordCLM_apply (u₁ u₂ : H) (v₁ w₁ v₂ w₂ : K) (x y : H) :
    ⟪rankOneCoordCLM (𝕜 := 𝕜) u₁ v₁ w₁ x, rankOneCoordCLM (𝕜 := 𝕜) u₂ v₂ w₂ y⟫_𝕜 =
      ⟪x, u₁⟫_𝕜 * ⟪u₂, y⟫_𝕜 * (⟪v₂, v₁⟫_𝕜 * ⟪w₁, w₂⟫_𝕜) := by
  rw [rankOneCoordCLM_apply, rankOneCoordCLM_apply, inner_smul_left, inner_smul_right,
    inner_conj_symm, TauCeti.HilbertSchmidtOp.inner_rankOne]
  ring

end RankOneCoord

/-! ### Canonical orthonormal basis of `ℓ²(ℕ+, 𝕜)` -/

section PNatL2Basis

/-- The canonical orthonormal Hilbert basis of `ℓ²(ℕ+, 𝕜)` (via Mathlib's
`HilbertBasis.instInhabited` whose representation map is `LinearIsometryEquiv.refl`). -/
noncomputable def pnatL2Basis (𝕜 : Type*) [RCLike 𝕜] : HilbertBasis ℕ+ 𝕜 ℓ²(ℕ+, 𝕜) := default

/-- Definitional equation for `pnatL2Basis`. -/
theorem pnatL2Basis_def (𝕜 : Type*) [RCLike 𝕜] : pnatL2Basis 𝕜 = default := by rfl

section

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Coordinate extraction for `ℓ²(ℕ+, 𝕜)` via `pnatL2Basis`. -/
@[simp, grind =]
theorem inner_pnatL2Basis_apply (x : ℓ²(ℕ+, 𝕜)) (i : ℕ+) :
    ⟪pnatL2Basis 𝕜 i, x⟫_𝕜 = x i := by
  rw [← (pnatL2Basis 𝕜).repr_apply_apply x i]
  rfl

/-- Every basis vector `pnatL2Basis 𝕜 i` has unit norm. -/
@[simp]
theorem norm_pnatL2Basis (i : ℕ+) : ‖pnatL2Basis 𝕜 i‖ = 1 :=
  (pnatL2Basis 𝕜).orthonormal.1 i

/-- Self inner product of `pnatL2Basis 𝕜 i` equals `1`. -/
theorem inner_pnatL2Basis_self (i : ℕ+) :
    ⟪pnatL2Basis 𝕜 i, pnatL2Basis 𝕜 i⟫_𝕜 = 1 := by
  simp

/-- Distinct vectors of `pnatL2Basis 𝕜` are orthogonal. -/
theorem inner_pnatL2Basis_of_ne {i j : ℕ+} (hij : i ≠ j) :
    ⟪pnatL2Basis 𝕜 i, pnatL2Basis 𝕜 j⟫_𝕜 = 0 := by
  simpa [hij] using orthonormal_iff_ite.mp (pnatL2Basis 𝕜).orthonormal i j

/-- Kronecker-delta formula for inner products of `pnatL2Basis 𝕜`. -/
theorem inner_pnatL2Basis_eq_ite (i j : ℕ+) :
    ⟪pnatL2Basis 𝕜 i, pnatL2Basis 𝕜 j⟫_𝕜 = if i = j then 1 else 0 :=
  orthonormal_iff_ite.mp (pnatL2Basis 𝕜).orthonormal i j

/-- Explicit coordinate formula showing `pnatL2Basis 𝕜` is the standard basis of `ℓ²(ℕ+, 𝕜)`. -/
theorem pnatL2Basis_apply (i j : ℕ+) :
    pnatL2Basis 𝕜 i j = if i = j then 1 else 0 := by
  rw [← inner_pnatL2Basis_apply, inner_pnatL2Basis_eq_ite]
  simp only [eq_comm]

/-- Parseval `HasSum` identity for `pnatL2Basis 𝕜`. -/
theorem hasSum_norm_sq_pnatL2 (x : ℓ²(ℕ+, 𝕜)) :
    HasSum (fun i : ℕ+ ↦ ‖⟪pnatL2Basis 𝕜 i, x⟫_𝕜‖ ^ 2) (‖x‖ ^ 2) :=
  (pnatL2Basis 𝕜).hasSum_norm_sq_inner x

/-- Square-summability of `pnatL2Basis 𝕜` coordinates. -/
theorem summable_norm_sq_pnatL2 (x : ℓ²(ℕ+, 𝕜)) :
    Summable (fun i : ℕ+ ↦ ‖⟪pnatL2Basis 𝕜 i, x⟫_𝕜‖ ^ 2) :=
  (pnatL2Basis 𝕜).summable_norm_sq_inner x

/-- Parseval `tsum` identity for `pnatL2Basis 𝕜`. -/
theorem tsum_norm_sq_pnatL2 (x : ℓ²(ℕ+, 𝕜)) :
    (∑' i : ℕ+, ‖⟪pnatL2Basis 𝕜 i, x⟫_𝕜‖ ^ 2) = ‖x‖ ^ 2 :=
  (pnatL2Basis 𝕜).tsum_norm_sq_inner x

/-- Each squared coordinate of `x : ℓ²(ℕ+, 𝕜)` is bounded by `‖x‖ ^ 2`. -/
theorem norm_sq_apply_le_pnatL2 (x : ℓ²(ℕ+, 𝕜)) (i : ℕ+) : ‖x i‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [← inner_pnatL2Basis_apply (𝕜 := 𝕜) x i]
  exact ((summable_norm_sq_pnatL2 x).le_tsum i (fun _ _ ↦ sq_nonneg _)).trans_eq
    (tsum_norm_sq_pnatL2 x)

end

end PNatL2Basis

/-! ### Norm inequalities, Cauchy–Schwarz series, and weaving perturbation bounds -/

section NormAndCauchySchwarz

/-- Bound on the absolute difference of squared norms:
`|‖u‖ ^ 2 - ‖v‖ ^ 2| ≤ ‖u - v‖ * (‖u‖ + ‖v‖)`. -/
theorem abs_norm_sq_sub_norm_sq_le {E : Type*} [SeminormedAddCommGroup E] (u v : E) :
    |‖u‖ ^ 2 - ‖v‖ ^ 2| ≤ ‖u - v‖ * (‖u‖ + ‖v‖) := by
  calc |‖u‖ ^ 2 - ‖v‖ ^ 2|
      = |(‖u‖ - ‖v‖) * (‖u‖ + ‖v‖)| := by ring_nf
    _ = |‖u‖ - ‖v‖| * (‖u‖ + ‖v‖) := by
        rw [abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg u) (norm_nonneg v))]
    _ ≤ ‖u - v‖ * (‖u‖ + ‖v‖) := by gcongr; exact abs_norm_sub_norm_le u v

/-- Polarized squared norm of a difference in an inner product space over `𝕜`. -/
theorem norm_sub_sq_eq_add_sub_two_re_inner (𝕜 : Type*) {E : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E] (u v : E) :
    ‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * RCLike.re ⟪u, v⟫_𝕜 := by
  rw [@norm_sub_sq 𝕜 _ _ _ _ u v]
  ring

/-- Parallelogram-style upper bound `‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2`. -/
theorem norm_add_sq_le_two_mul {E : Type*} [SeminormedAddCommGroup E] (u v : E) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  calc ‖u + v‖ ^ 2
      ≤ (‖u‖ + ‖v‖) ^ 2 := by gcongr; exact norm_add_le u v
    _ ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by nlinarith [sq_nonneg (‖u‖ - ‖v‖)]

/-- Finite-sum Cauchy–Schwarz inequality in square-root form. -/
theorem finset_sum_mul_le_sqrt_mul_sqrt {α : Type*} (s : Finset α) (f g : α → ℝ) :
    (∑ i ∈ s, f i * g i) ≤ Real.sqrt (∑ i ∈ s, f i ^ 2) * Real.sqrt (∑ i ∈ s, g i ^ 2) :=
  Real.sum_mul_le_sqrt_mul_sqrt s f g

/-- Pointwise product of two square-summable real families is summable. -/
theorem summable_mul_of_summable_sq {α : Type*} {f g : α → ℝ}
    (hf : Summable fun i ↦ f i ^ 2) (hg : Summable fun i ↦ g i ^ 2) :
    Summable fun i ↦ f i * g i := by
  refine Summable.of_norm_bounded ((hf.add hg).div_const 2) fun i ↦ ?_
  rw [Real.norm_eq_abs, abs_mul]
  nlinarith [sq_nonneg (|f i| - |g i|), sq_abs (f i), sq_abs (g i)]

/-- Infinite-series Cauchy–Schwarz inequality for square-summable real families. -/
theorem tsum_mul_le_sqrt_mul_sqrt {α : Type*} {f g : α → ℝ}
    (hf : Summable fun i ↦ f i ^ 2) (hg : Summable fun i ↦ g i ^ 2) :
    (∑' i, f i * g i) ≤ Real.sqrt (∑' i, f i ^ 2) * Real.sqrt (∑' i, g i ^ 2) := by
  refine (summable_mul_of_summable_sq hf hg).tsum_le_of_sum_le fun s ↦ ?_
  refine (finset_sum_mul_le_sqrt_mul_sqrt s f g).trans ?_
  gcongr
  · exact hf.sum_le_tsum s (fun _ _ ↦ sq_nonneg _)
  · exact hg.sum_le_tsum s (fun _ _ ↦ sq_nonneg _)

end NormAndCauchySchwarz

section WeavingSeries

variable {𝕜 H K ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]

/-- Square-summability of a weaving when both constituent families are square-summable at `x`. -/
theorem summable_hsWeaving_of_summable {F G : ι → H →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 K K}
    (σ : Set ι) {x : H} (hF : Summable fun i ↦ ‖F i x‖ ^ 2)
    (hG : Summable fun i ↦ ‖G i x‖ ^ 2) :
    Summable fun i ↦ ‖hsWeaving F G σ i x‖ ^ 2 := by
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun i ↦ ?_) (hF.add hG)
  by_cases hi : i ∈ σ
  · rw [hsWeaving_apply_mem hi]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · rw [hsWeaving_apply_notMem hi]
    exact le_add_of_nonneg_left (sq_nonneg _)

/-- Square-summability of a weaving along a finite subset `σ` when `G` is square-summable. -/
theorem summable_hsWeaving_of_finite (F : ι → H →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 K K)
    {G : ι → H →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 K K} {σ : Set ι} {x : H}
    (hσ : σ.Finite) (hG : Summable fun i ↦ ‖G i x‖ ^ 2) :
    Summable fun i ↦ ‖hsWeaving F G σ i x‖ ^ 2 := by
  refine hG.congr_cofinite ?_
  filter_upwards [hσ.compl_mem_cofinite] with i hi
  rw [hsWeaving_apply_notMem hi]

/-- Upper bound on the weaving energy by the sum of the constituent energies. -/
theorem tsum_hsWeaving_le_add {F G : ι → H →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 K K}
    (σ : Set ι) {x : H} (hF : Summable fun i ↦ ‖F i x‖ ^ 2)
    (hG : Summable fun i ↦ ‖G i x‖ ^ 2) :
    (∑' i, ‖hsWeaving F G σ i x‖ ^ 2) ≤ (∑' i, ‖F i x‖ ^ 2) + ∑' i, ‖G i x‖ ^ 2 := by
  rw [← hF.tsum_add hG]
  refine (summable_hsWeaving_of_summable σ hF hG).tsum_le_tsum (fun i ↦ ?_) (hF.add hG)
  by_cases hi : i ∈ σ
  · rw [hsWeaving_apply_mem hi]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · rw [hsWeaving_apply_notMem hi]
    exact le_add_of_nonneg_left (sq_nonneg _)

/-- Exact finite-sum formula for the energy difference between a finitely perturbed weaving
and `G`. -/
theorem tsum_hsWeaving_sub_eq_finset (F : ι → H →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 K K)
    {G : ι → H →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 K K} {σ : Set ι} {x : H}
    (hσ : σ.Finite) (hG : Summable fun i ↦ ‖G i x‖ ^ 2) :
    (∑' i, ‖hsWeaving F G σ i x‖ ^ 2) - ∑' i, ‖G i x‖ ^ 2 =
      ∑ i ∈ hσ.toFinset, (‖F i x‖ ^ 2 - ‖G i x‖ ^ 2) := by
  have hW : Summable fun i ↦ ‖hsWeaving F G σ i x‖ ^ 2 :=
    summable_hsWeaving_of_finite F hσ hG
  rw [← hW.tsum_sub hG]
  have hsupp : Function.support (fun i ↦ ‖hsWeaving F G σ i x‖ ^ 2 - ‖G i x‖ ^ 2) ⊆
      (hσ.toFinset : Set ι) := by
    intro i hi
    rw [Function.mem_support, ne_eq, sub_eq_zero] at hi
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    by_contra hnot
    exact hi (by rw [hsWeaving_apply_notMem hnot])
  rw [tsum_eq_sum fun i hi ↦ by
    by_contra hne
    exact hi (hsupp (Function.mem_support.mpr hne))]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [hsWeaving_apply_mem (hσ.mem_toFinset.mp hi)]

/-- Restriction of a square-summable operator family to a subset `σ` remains square-summable. -/
theorem summable_norm_sq_subtype {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace 𝕜 (E i)]
    {T : ∀ i : ι, H →L[𝕜] E i} (σ : Set ι) {x : H}
    (hT : Summable fun i ↦ ‖T i x‖ ^ 2) :
    Summable fun i : σ ↦ ‖T i.1 x‖ ^ 2 :=
  hT.comp_injective Subtype.coe_injective

/-- Energy over a subset `σ` is bounded by the full energy over `ι`. -/
theorem tsum_subtype_norm_sq_le {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace 𝕜 (E i)]
    {T : ∀ i : ι, H →L[𝕜] E i} (σ : Set ι) {x : H}
    (hT : Summable fun i ↦ ‖T i x‖ ^ 2) :
    (∑' i : σ, ‖T i.1 x‖ ^ 2) ≤ ∑' i, ‖T i x‖ ^ 2 :=
  (summable_norm_sq_subtype σ hT).tsum_le_tsum_of_inj Subtype.val Subtype.coe_injective
    (fun _ _ ↦ sq_nonneg _) (fun _ ↦ le_rfl) hT

/-- Summability of the difference-norm comparison majorant over `σ`. -/
theorem summable_hsWeaving_diff_bound {F G : ι → H →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 K K}
    (σ : Set ι) {x : H} (hF : Summable fun i ↦ ‖F i x‖ ^ 2)
    (hG : Summable fun i ↦ ‖G i x‖ ^ 2) :
    Summable fun i : σ ↦ ‖(F i.1 - G i.1) x‖ * (‖F i.1 x‖ + ‖G i.1 x‖) := by
  have hmaj : Summable fun i : σ ↦ 2 * ‖F i.1 x‖ ^ 2 + 2 * ‖G i.1 x‖ ^ 2 :=
    ((hF.comp_injective Subtype.coe_injective).mul_left 2).add
      ((hG.comp_injective Subtype.coe_injective).mul_left 2)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun i ↦ ?_) hmaj
  have hdiff : ‖(F i.1 - G i.1) x‖ ≤ ‖F i.1 x‖ + ‖G i.1 x‖ := by
    rw [sub_apply]
    exact norm_sub_le (F i.1 x) (G i.1 x)
  calc ‖(F i.1 - G i.1) x‖ * (‖F i.1 x‖ + ‖G i.1 x‖)
      ≤ (‖F i.1 x‖ + ‖G i.1 x‖) * (‖F i.1 x‖ + ‖G i.1 x‖) :=
        mul_le_mul_of_nonneg_right hdiff (by positivity)
    _ = (‖F i.1 x‖ + ‖G i.1 x‖) ^ 2 := (sq _).symm
    _ ≤ 2 * ‖F i.1 x‖ ^ 2 + 2 * ‖G i.1 x‖ ^ 2 := by
      nlinarith [sq_nonneg (‖F i.1 x‖ - ‖G i.1 x‖)]

/-- Energy-difference estimate between a weaving `hsWeaving F G σ` and the unperturbed family
`G` in terms of the difference norms over `σ`. -/
theorem abs_tsum_hsWeaving_sub_le {F G : ι → H →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 K K}
    (σ : Set ι) {x : H} (hF : Summable fun i ↦ ‖F i x‖ ^ 2)
    (hG : Summable fun i ↦ ‖G i x‖ ^ 2) :
    |∑' i, ‖hsWeaving F G σ i x‖ ^ 2 - ∑' i, ‖G i x‖ ^ 2| ≤
      ∑' i : σ, ‖(F i.1 - G i.1) x‖ * (‖F i.1 x‖ + ‖G i.1 x‖) := by
  have hW : Summable fun i ↦ ‖hsWeaving F G σ i x‖ ^ 2 :=
    summable_hsWeaving_of_summable σ hF hG
  rw [← hW.tsum_sub hG]
  have hsupp : Function.support (fun i ↦ ‖hsWeaving F G σ i x‖ ^ 2 - ‖G i x‖ ^ 2) ⊆ σ := by
    intro i hi
    rw [Function.mem_support, ne_eq, sub_eq_zero] at hi
    by_contra hnot
    exact hi (by rw [hsWeaving_apply_notMem hnot])
  rw [← tsum_subtype_eq_of_support_subset hsupp]
  have hsub_eq : (∑' i : σ, (‖hsWeaving F G σ i.1 x‖ ^ 2 - ‖G i.1 x‖ ^ 2)) =
      ∑' i : σ, (‖F i.1 x‖ ^ 2 - ‖G i.1 x‖ ^ 2) :=
    tsum_congr fun i ↦ by rw [hsWeaving_apply_mem i.2]
  rw [hsub_eq]
  have hbd := summable_hsWeaving_diff_bound σ hF hG
  have hpt : ∀ i : σ, |‖F i.1 x‖ ^ 2 - ‖G i.1 x‖ ^ 2| ≤
      ‖(F i.1 - G i.1) x‖ * (‖F i.1 x‖ + ‖G i.1 x‖) := fun i ↦ by
    simpa [sub_apply] using abs_norm_sq_sub_norm_sq_le (F i.1 x) (G i.1 x)
  have habs : Summable fun i : σ ↦ |‖F i.1 x‖ ^ 2 - ‖G i.1 x‖ ^ 2| :=
    Summable.of_norm_bounded hbd fun i ↦ by simpa [Real.norm_eq_abs] using hpt i
  have hnorm_sum : Summable fun i : σ ↦ ‖‖F i.1 x‖ ^ 2 - ‖G i.1 x‖ ^ 2‖ := by
    simpa only [Real.norm_eq_abs] using habs
  calc |∑' i : σ, (‖F i.1 x‖ ^ 2 - ‖G i.1 x‖ ^ 2)|
      ≤ ∑' i : σ, |‖F i.1 x‖ ^ 2 - ‖G i.1 x‖ ^ 2| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' i : σ, ‖(F i.1 - G i.1) x‖ * (‖F i.1 x‖ + ‖G i.1 x‖) :=
        habs.tsum_le_tsum hpt hbd

/-- Perturbation criterion for `IsGFrameWithBounds`: if `G` is an `(A_G, B_G)`-g-frame,
`Hfam` is square-summable with upper Bessel bound `B' ≥ A_G - η`, and the energy loss
`(∑' i, ‖G i x‖ ^ 2) - ∑' i, ‖Hfam i x‖ ^ 2` is at most `η * ‖x‖ ^ 2` with `η < A_G`, then
`Hfam` is an `(A_G - η, B')`-g-frame. -/
theorem isGFrameWithBounds_of_tsum_sub_le {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace 𝕜 (E i)]
    {G Hfam : ∀ i : ι, H →L[𝕜] E i} {A_G B_G η B' : ℝ}
    (hG : IsGFrameWithBounds G A_G B_G) (hη : η < A_G) (hAB : A_G - η ≤ B')
    (hH_sum : ∀ x, Summable fun i ↦ ‖Hfam i x‖ ^ 2)
    (hlow : ∀ x, (∑' i, ‖G i x‖ ^ 2) - ∑' i, ‖Hfam i x‖ ^ 2 ≤ η * ‖x‖ ^ 2)
    (hupp : ∀ x, (∑' i, ‖Hfam i x‖ ^ 2) ≤ B' * ‖x‖ ^ 2) :
    IsGFrameWithBounds Hfam (A_G - η) B' := by
  refine (isGFrameWithBounds_iff).mpr ⟨sub_pos.mpr hη, hAB, fun x ↦ ⟨hH_sum x, ?_, hupp x⟩⟩
  have hGx := hG.lower_le x
  have hlx := hlow x
  linarith

end WeavingSeries

end Papers.arxiv_2511_12019
