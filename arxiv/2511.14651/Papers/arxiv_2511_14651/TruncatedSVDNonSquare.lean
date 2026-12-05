module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Naumann, "Derivative of the truncated
   singular value and eigen decomposition", arXiv:2511.14651, https://arxiv.org/abs/2511.14651.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_14651.TruncatedSVDSquare

/-!
# Truncated Singular Value Decomposition: Non-Square Case

Formalization of the non-square truncated SVD setup, orthogonal-complement extension,
completeness relations (Section 2.1, Non-square case), derivative derivations for both the tall
(`n > m`) and wide (`n < m`) regimes, and the asymmetric-gauge summary formulas and full `dA`
reconstruction theorems (Section 2.4) of Jan Naumann, *Derivative of the truncated singular value
and eigen decomposition* (`arXiv:2511.14651`).

## Main declarations

- **Section 2.1**: `IsTallTruncatedSVD` (`isTallTruncatedSVD_def`, `mk_of_leftOrth`,
  `toIsTruncatedSVD`, `uTop_conjTranspose_mul`, `uTop_conjTranspose_mul_u`,
  `uTop_conjTranspose_mul_uPerp`, `u_conjTranspose_mul_uTop`, `uPerp_conjTranspose_mul_uTop`,
  `uTop_isSemiUnitary`, `u_mul_conjTranspose_add`, `v_mul_conjTranspose_add`,
  `uTop_mul_conjTranspose_eq`),
  `svdNonSquare_fromCols_mul_fromBlocks_mul_conjTranspose_fromCols`,
  `svdNonSquare_fromCols_tall_mul_conjTranspose`,
  `svdNonSquare_conjTranspose_fromCols_tall_mul_eq_one_iff`,
  `svdNonSquare_isTallTruncatedSVD_iff_fullBlock`,
  `svdNonSquare_fromCols_tall_mul_conjTranspose_eq_one_of_card`,
  `IsWideTruncatedSVD` (`isWideTruncatedSVD_def`, `mk_of_leftOrth`, `toIsTruncatedSVD`,
  `vTop_conjTranspose_mul`, `vTop_conjTranspose_mul_v`, `vTop_conjTranspose_mul_vPerp`,
  `v_conjTranspose_mul_vTop`, `vPerp_conjTranspose_mul_vTop`, `vTop_isSemiUnitary`,
  `u_mul_conjTranspose_add`, `v_mul_conjTranspose_add`, `vTop_mul_conjTranspose_eq`),
  `svdNonSquare_wide_fromCols_mul_fromBlocks_mul_conjTranspose_fromCols`,
  `svdNonSquare_isWideTruncatedSVD_iff_fullBlock`.
- **Section 2.4 Splits & projections**: `svdNonSquare_dA_split_left_tall`,
  `svdNonSquare_dU_split_tall`, `svdNonSquare_dA_split_six_blocks_tall`,
  `svdNonSquare_uTop_conjTranspose_mul_dA_mul_v` (`_of_isTallTruncatedSVD`),
  `svdNonSquare_uTop_conjTranspose_mul_dA_mul_vPerp` (`_of_isTallTruncatedSVD`),
  `svdNonSquare_dA_tall_intermediate`, `svdNonSquare_dA_tall_compact`,
  `svdNonSquare_uTop_proj_dU_eq` (`_of_isTallTruncatedSVD`),
  `svdNonSquare_uTop_proj_dU_eq_one_sub` (`_of_isTallTruncatedSVD`),
  `svdNonSquare_dA_split_right_wide`, `svdNonSquare_dV_split_wide`,
  `svdNonSquare_dA_split_six_blocks_wide`,
  `svdNonSquare_u_conjTranspose_mul_dA_mul_vTop` (`_of_isWideTruncatedSVD`),
  `svdNonSquare_uPerp_conjTranspose_mul_dA_mul_vTop` (`_of_isWideTruncatedSVD`),
  `svdNonSquare_vTop_proj_dV_eq` (`_of_isWideTruncatedSVD`),
  `svdNonSquare_vTop_proj_dV_eq_one_sub` (`_of_isWideTruncatedSVD`).
- **Section 2.4 Summary & reconstruction**:
  `svdNonSquareU1Asymm` (`_def`, `_apply`, `_isAntiHermitian`, `_eq_svdU1`),
  `svdNonSquareV1Asymm` (`_def`, `_apply`, `_isAntiHermitian`, `_eq_svdV1`),
  `svdNonSquareDUTall` (`_def`, `_apply`, `_conjTranspose_mul_add`, `_eq_dU`),
  `svdNonSquareDVTall` (`_def`, `_apply`, `_conjTranspose_mul_add`, `_eq_dV`),
  `svdNonSquareDUWide` (`_def`, `_apply`, `_conjTranspose_mul_add`, `_eq_dU`),
  `svdNonSquareDVWide` (`_def`, `_apply`, `_conjTranspose_mul_add`, `_eq_dV`),
  `svdNonSquareTall_reconstructs_dA` (`_of_isTallTruncatedSVD`),
  `svdNonSquareWide_reconstructs_dA` (`_of_isWideTruncatedSVD`).

## Source correspondence & errata

Correspondence with `main.tex`: Section 2.1 (lines 139–186) and
Section 2.4 (lines 343–445). Errata: lines 419 and 442 write `\mathbb{1}_n` inside
`(\mathbb{1}_n - V V^\dagger - V_\perp V_\perp^\dagger) \dd A^\dagger U S^{-1}`; since
`V V^\dagger, V_\perp V_\perp^\dagger \in \mathbb{C}^{m \times m}`, both are repaired to
`(1 : Matrix m m ℂ) - V₀ * V₀ᴴ - V_perp₀ * V_perp₀ᴴ`. Lines 432–433 assign the full diagonal
gauge `svdSummaryDiagGauge` to `svdNonSquareU1Asymm` and `0` to the diagonal of
`svdNonSquareV1Asymm`. -/

@[expose] public section
namespace Papers.arxiv_2511_14651

open Matrix
open scoped Matrix Filter Topology
section Section21NonSquare
section TallAndWidePredicates
variable {n m ι₁ ι₂ ι₃ : Type*} [Fintype n] [Fintype m] [Fintype ι₁] [Fintype ι₂]
  [DecidableEq ι₁] [DecidableEq ι₂]
/-- Tall (`n > m`) truncated SVD predicate with orthonormal left complement `U_top`. -/
def IsTallTruncatedSVD [DecidableEq ι₃] (A : Matrix n m ℂ) (U : Matrix n ι₁ ℂ)
    (S : Matrix ι₁ ι₁ ℝ) (V : Matrix m ι₁ ℂ) (U_perp : Matrix n ι₂ ℂ) (S_perp : Matrix ι₂ ι₂ ℝ)
    (V_perp : Matrix m ι₂ ℂ) (U_top : Matrix n ι₃ ℂ) : Prop :=
  IsTruncatedSVD A U S V U_perp S_perp V_perp ∧ U_topᴴ * U_top = 1 ∧
    U_topᴴ * U = 0 ∧ U_topᴴ * U_perp = 0 ∧ Uᴴ * U_top = 0 ∧ U_perpᴴ * U_top = 0
/-- Defining condition for `IsTallTruncatedSVD`. -/
theorem isTallTruncatedSVD_def [DecidableEq ι₃] {A : Matrix n m ℂ} {U : Matrix n ι₁ ℂ}
    {S : Matrix ι₁ ι₁ ℝ} {V : Matrix m ι₁ ℂ} {U_perp : Matrix n ι₂ ℂ}
    {S_perp : Matrix ι₂ ι₂ ℝ} {V_perp : Matrix m ι₂ ℂ} {U_top : Matrix n ι₃ ℂ} :
    IsTallTruncatedSVD A U S V U_perp S_perp V_perp U_top ↔ IsTruncatedSVD A U S V U_perp S_perp
      V_perp ∧ U_topᴴ * U_top = 1 ∧ U_topᴴ * U = 0 ∧ U_topᴴ * U_perp = 0 ∧
      Uᴴ * U_top = 0 ∧ U_perpᴴ * U_top = 0 := Iff.rfl
/-- Constructor for `IsTallTruncatedSVD` from one-sided orthogonality on `U_top`. -/
theorem IsTallTruncatedSVD.mk_of_leftOrth [DecidableEq ι₃] {A : Matrix n m ℂ}
    {U : Matrix n ι₁ ℂ} {S : Matrix ι₁ ι₁ ℝ} {V : Matrix m ι₁ ℂ} {U_perp : Matrix n ι₂ ℂ}
    {S_perp : Matrix ι₂ ι₂ ℝ} {V_perp : Matrix m ι₂ ℂ} {U_top : Matrix n ι₃ ℂ}
    (h_svd : IsTruncatedSVD A U S V U_perp S_perp V_perp) (hUtop : U_topᴴ * U_top = 1)
    (hUtopU : U_topᴴ * U = 0) (hUtopUp : U_topᴴ * U_perp = 0) :
    IsTallTruncatedSVD A U S V U_perp S_perp V_perp U_top :=
  ⟨h_svd, hUtop, hUtopU, hUtopUp, (conjTranspose_mul_eq_zero_iff U U_top).mp hUtopU,
    (conjTranspose_mul_eq_zero_iff U_perp U_top).mp hUtopUp⟩
namespace IsTallTruncatedSVD
variable {A : Matrix n m ℂ} {U : Matrix n ι₁ ℂ} {S : Matrix ι₁ ι₁ ℝ} {V : Matrix m ι₁ ℂ}
  {U_perp : Matrix n ι₂ ℂ} {S_perp : Matrix ι₂ ι₂ ℝ} {V_perp : Matrix m ι₂ ℂ}
  {U_top : Matrix n ι₃ ℂ}
/-- Underlying `IsTruncatedSVD` relation. -/
theorem toIsTruncatedSVD [DecidableEq ι₃]
    (h : IsTallTruncatedSVD A U S V U_perp S_perp V_perp U_top) :
    IsTruncatedSVD A U S V U_perp S_perp V_perp := h.1
/-- Semi-unitarity `U_topᴴ * U_top = 1`. -/
theorem uTop_conjTranspose_mul [DecidableEq ι₃]
    (h : IsTallTruncatedSVD A U S V U_perp S_perp V_perp U_top) : U_topᴴ * U_top = 1 := h.2.1
/-- Mutual orthogonality `U_topᴴ * U = 0`. -/
theorem uTop_conjTranspose_mul_u [DecidableEq ι₃]
    (h : IsTallTruncatedSVD A U S V U_perp S_perp V_perp U_top) : U_topᴴ * U = 0 := h.2.2.1
/-- Mutual orthogonality `U_topᴴ * U_perp = 0`. -/
theorem uTop_conjTranspose_mul_uPerp [DecidableEq ι₃]
    (h : IsTallTruncatedSVD A U S V U_perp S_perp V_perp U_top) : U_topᴴ * U_perp = 0 := h.2.2.2.1
/-- Mutual orthogonality `Uᴴ * U_top = 0`. -/
theorem u_conjTranspose_mul_uTop [DecidableEq ι₃]
    (h : IsTallTruncatedSVD A U S V U_perp S_perp V_perp U_top) : Uᴴ * U_top = 0 := h.2.2.2.2.1
/-- Mutual orthogonality `U_perpᴴ * U_top = 0`. -/
theorem uPerp_conjTranspose_mul_uTop [DecidableEq ι₃]
    (h : IsTallTruncatedSVD A U S V U_perp S_perp V_perp U_top) :
    U_perpᴴ * U_top = 0 := h.2.2.2.2.2
/-- Semi-unitarity predicate `IsSemiUnitary U_top`. -/
theorem uTop_isSemiUnitary [DecidableEq ι₃]
    (h : IsTallTruncatedSVD A U S V U_perp S_perp V_perp U_top) :
    IsSemiUnitary U_top := h.uTop_conjTranspose_mul
end IsTallTruncatedSVD
end TallAndWidePredicates
/-- Extended block SVD ansatz for the tall case (`n > m`). -/
theorem svdNonSquare_fromCols_mul_fromBlocks_mul_conjTranspose_fromCols {n m ι₁ ι₂ ι₃ : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] (U : Matrix n ι₁ ℂ) (S : Matrix ι₁ ι₁ ℝ)
    (V : Matrix m ι₁ ℂ) (U_perp : Matrix n ι₂ ℂ) (S_perp : Matrix ι₂ ι₂ ℝ)
    (V_perp : Matrix m ι₂ ℂ) (U_top : Matrix n ι₃ ℂ) :
    fromCols (fromCols U U_perp) U_top *
        (fromBlocks (fromBlocks S 0 0 S_perp) 0 0 (0 : Matrix ι₃ ι₃ ℝ)).map Complex.ofReal *
        (fromCols (fromCols V V_perp) (0 : Matrix m ι₃ ℂ))ᴴ =
      U * (S.map Complex.ofReal) * Vᴴ + U_perp * (S_perp.map Complex.ofReal) * V_perpᴴ := by
  simp only [fromBlocks_map, Complex.ofReal_zero, Matrix.map_zero, fromCols_mul_fromBlocks,
    Matrix.mul_zero, add_zero, zero_add, conjTranspose_fromCols_eq_fromRows_conjTranspose,
    conjTranspose_zero, fromCols_mul_fromRows]
/-- Outer product expansion for the three-block tall column concatenation. -/
theorem svdNonSquare_fromCols_tall_mul_conjTranspose {n ι₁ ι₂ ι₃ α : Type*} [Fintype ι₁]
    [Fintype ι₂] [Fintype ι₃] [Semiring α] [Star α] (U : Matrix n ι₁ α)
    (U_perp : Matrix n ι₂ α) (U_top : Matrix n ι₃ α) :
    fromCols (fromCols U U_perp) U_top * (fromCols (fromCols U U_perp) U_top)ᴴ =
      U * Uᴴ + U_perp * U_perpᴴ + U_top * U_topᴴ := by
  rw [fromCols_mul_conjTranspose_fromCols, fromCols_mul_conjTranspose_fromCols]
/-- Extended semi-unitary equivalence for `fromCols (fromCols U U_perp) U_top`. -/
theorem svdNonSquare_conjTranspose_fromCols_tall_mul_eq_one_iff {n ι₁ ι₂ ι₃ α : Type*} [Fintype n]
    [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃] [Semiring α] [Star α]
    (U : Matrix n ι₁ α) (U_perp : Matrix n ι₂ α) (U_top : Matrix n ι₃ α) :
    (fromCols (fromCols U U_perp) U_top)ᴴ * fromCols (fromCols U U_perp) U_top = 1 ↔
      (fromCols U U_perp)ᴴ * fromCols U U_perp = 1 ∧ U_topᴴ * U_top = 1 ∧
      U_topᴴ * U = 0 ∧ U_topᴴ * U_perp = 0 ∧ Uᴴ * U_top = 0 ∧ U_perpᴴ * U_top = 0 := by
  rw [conjTranspose_fromCols_mul_fromCols_eq_one_iff (fromCols U U_perp) U_top,
    mul_fromCols U_topᴴ U U_perp, conjTranspose_fromCols_eq_fromRows_conjTranspose,
    fromRows_mul Uᴴ U_perpᴴ U_top, ← fromCols_zero (R := α), fromCols_ext_iff,
    ← fromRows_zero (R := α), fromRows_ext_iff]; tauto
/-- Equivalence between `IsTallTruncatedSVD` and the extended block factorization. -/
theorem svdNonSquare_isTallTruncatedSVD_iff_fullBlock {n m ι₁ ι₂ ι₃ : Type*} [Fintype n]
    [Fintype m] [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [DecidableEq ι₁] [DecidableEq ι₂]
    [DecidableEq ι₃] {A : Matrix n m ℂ} {U : Matrix n ι₁ ℂ} {S : Matrix ι₁ ι₁ ℝ}
    {V : Matrix m ι₁ ℂ} {U_perp : Matrix n ι₂ ℂ} {S_perp : Matrix ι₂ ι₂ ℝ}
    {V_perp : Matrix m ι₂ ℂ} {U_top : Matrix n ι₃ ℂ} :
    IsTallTruncatedSVD A U S V U_perp S_perp V_perp U_top ↔
      A = fromCols (fromCols U U_perp) U_top *
          (fromBlocks (fromBlocks S 0 0 S_perp) 0 0 (0 : Matrix ι₃ ι₃ ℝ)).map Complex.ofReal *
          (fromCols (fromCols V V_perp) (0 : Matrix m ι₃ ℂ))ᴴ ∧
        (fromBlocks S 0 0 S_perp).IsDiag ∧ (∀ k, 0 ≤ fromBlocks S 0 0 S_perp k k) ∧
        (fromCols (fromCols U U_perp) U_top)ᴴ * fromCols (fromCols U U_perp) U_top = 1 ∧
        (fromCols V V_perp)ᴴ * fromCols V V_perp = 1 := by
  rw [isTallTruncatedSVD_def, isTruncatedSVD_iff_fullBlock,
    svdNonSquare_fromCols_mul_fromBlocks_mul_conjTranspose_fromCols,
    ← fromCols_mul_fromBlocks_mul_conjTranspose_fromCols U S V U_perp S_perp V_perp,
    svdNonSquare_conjTranspose_fromCols_tall_mul_eq_one_iff]; tauto
/-- Three-block completeness from total cardinality `card n = card ι₁ + card ι₂ + card ι₃`. -/
theorem svdNonSquare_fromCols_tall_mul_conjTranspose_eq_one_of_card {n ι₁ ι₂ ι₃ α : Type*}
    [Fintype n] [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [DecidableEq n] [DecidableEq ι₁]
    [DecidableEq ι₂] [DecidableEq ι₃] [CommRing α] [Star α] {U : Matrix n ι₁ α}
    {U_perp : Matrix n ι₂ α} {U_top : Matrix n ι₃ α}
    (hcard : Fintype.card n = Fintype.card ι₁ + Fintype.card ι₂ + Fintype.card ι₃)
    (hU : (fromCols (fromCols U U_perp) U_top)ᴴ * fromCols (fromCols U U_perp) U_top = 1) :
    U * Uᴴ + U_perp * U_perpᴴ + U_top * U_topᴴ = 1 := by
  have h := fromCols_mul_conjTranspose_eq_one_of_card (by rw [Fintype.card_sum, hcard]) hU
  rwa [fromCols_mul_conjTranspose_fromCols] at h
namespace IsTallTruncatedSVD
variable {n m ι₁ ι₂ ι₃ : Type*} [Fintype n] [Fintype m] [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
  [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃] {A : Matrix n m ℂ} {U : Matrix n ι₁ ℂ}
  {S : Matrix ι₁ ι₁ ℝ} {V : Matrix m ι₁ ℂ} {U_perp : Matrix n ι₂ ℂ} {S_perp : Matrix ι₂ ι₂ ℝ}
  {V_perp : Matrix m ι₂ ℂ} {U_top : Matrix n ι₃ ℂ}
/-- Tall left completeness `U * Uᴴ + U_perp * U_perpᴴ + U_top * U_topᴴ = 1`. -/
theorem u_mul_conjTranspose_add [DecidableEq n]
    (h : IsTallTruncatedSVD A U S V U_perp S_perp V_perp U_top)
    (hcardU : Fintype.card n = Fintype.card ι₁ + Fintype.card ι₂ + Fintype.card ι₃) :
    U * Uᴴ + U_perp * U_perpᴴ + U_top * U_topᴴ = 1 := by
  refine svdNonSquare_fromCols_tall_mul_conjTranspose_eq_one_of_card hcardU ?_
  rw [svdNonSquare_conjTranspose_fromCols_tall_mul_eq_one_iff,
    conjTranspose_fromCols_mul_fromCols_eq_one_iff]
  exact ⟨⟨h.toIsTruncatedSVD.u_conjTranspose_mul, h.toIsTruncatedSVD.uPerp_conjTranspose_mul,
      h.toIsTruncatedSVD.uPerp_conjTranspose_mul_u, h.toIsTruncatedSVD.u_conjTranspose_mul_uPerp⟩,
    h.uTop_conjTranspose_mul, h.uTop_conjTranspose_mul_u, h.uTop_conjTranspose_mul_uPerp,
    h.u_conjTranspose_mul_uTop, h.uPerp_conjTranspose_mul_uTop⟩
omit [Fintype ι₃] in
/-- Tall right completeness `V * Vᴴ + V_perp * V_perpᴴ = 1`. -/
theorem v_mul_conjTranspose_add [DecidableEq m]
    (h : IsTallTruncatedSVD A U S V U_perp S_perp V_perp U_top)
    (hcardV : Fintype.card m = Fintype.card ι₁ + Fintype.card ι₂) :
    V * Vᴴ + V_perp * V_perpᴴ = 1 := h.toIsTruncatedSVD.v_mul_conjTranspose_add hcardV
/-- Complementary left projector `U_top * U_topᴴ = 1 - U * Uᴴ - U_perp * U_perpᴴ`. -/
theorem uTop_mul_conjTranspose_eq [DecidableEq n]
    (h : IsTallTruncatedSVD A U S V U_perp S_perp V_perp U_top)
    (hcardU : Fintype.card n = Fintype.card ι₁ + Fintype.card ι₂ + Fintype.card ι₃) :
    U_top * U_topᴴ = 1 - U * Uᴴ - U_perp * U_perpᴴ := by
  rw [eq_sub_of_add_eq' (h.u_mul_conjTranspose_add hcardU), sub_add_eq_sub_sub]
end IsTallTruncatedSVD
section WidePredicate
variable {n m ι₁ ι₂ ι₃ : Type*} [Fintype n] [Fintype m] [Fintype ι₁] [Fintype ι₂]
  [DecidableEq ι₁] [DecidableEq ι₂]
/-- Wide (`n < m`) truncated SVD predicate with orthonormal right complement `V_top`. -/
def IsWideTruncatedSVD [DecidableEq ι₃] (A : Matrix n m ℂ) (U : Matrix n ι₁ ℂ)
    (S : Matrix ι₁ ι₁ ℝ) (V : Matrix m ι₁ ℂ) (U_perp : Matrix n ι₂ ℂ) (S_perp : Matrix ι₂ ι₂ ℝ)
    (V_perp : Matrix m ι₂ ℂ) (V_top : Matrix m ι₃ ℂ) : Prop :=
  IsTruncatedSVD A U S V U_perp S_perp V_perp ∧ V_topᴴ * V_top = 1 ∧
    V_topᴴ * V = 0 ∧ V_topᴴ * V_perp = 0 ∧ Vᴴ * V_top = 0 ∧ V_perpᴴ * V_top = 0
/-- Defining condition for `IsWideTruncatedSVD`. -/
theorem isWideTruncatedSVD_def [DecidableEq ι₃] {A : Matrix n m ℂ} {U : Matrix n ι₁ ℂ}
    {S : Matrix ι₁ ι₁ ℝ} {V : Matrix m ι₁ ℂ} {U_perp : Matrix n ι₂ ℂ}
    {S_perp : Matrix ι₂ ι₂ ℝ} {V_perp : Matrix m ι₂ ℂ} {V_top : Matrix m ι₃ ℂ} :
    IsWideTruncatedSVD A U S V U_perp S_perp V_perp V_top ↔ IsTruncatedSVD A U S V U_perp S_perp
      V_perp ∧ V_topᴴ * V_top = 1 ∧ V_topᴴ * V = 0 ∧ V_topᴴ * V_perp = 0 ∧
      Vᴴ * V_top = 0 ∧ V_perpᴴ * V_top = 0 := Iff.rfl
/-- Constructor for `IsWideTruncatedSVD` from one-sided orthogonality on `V_top`. -/
theorem IsWideTruncatedSVD.mk_of_leftOrth [DecidableEq ι₃] {A : Matrix n m ℂ}
    {U : Matrix n ι₁ ℂ} {S : Matrix ι₁ ι₁ ℝ} {V : Matrix m ι₁ ℂ} {U_perp : Matrix n ι₂ ℂ}
    {S_perp : Matrix ι₂ ι₂ ℝ} {V_perp : Matrix m ι₂ ℂ} {V_top : Matrix m ι₃ ℂ}
    (h_svd : IsTruncatedSVD A U S V U_perp S_perp V_perp) (hVtop : V_topᴴ * V_top = 1)
    (hVtopV : V_topᴴ * V = 0) (hVtopVp : V_topᴴ * V_perp = 0) :
    IsWideTruncatedSVD A U S V U_perp S_perp V_perp V_top :=
  ⟨h_svd, hVtop, hVtopV, hVtopVp, (conjTranspose_mul_eq_zero_iff V V_top).mp hVtopV,
    (conjTranspose_mul_eq_zero_iff V_perp V_top).mp hVtopVp⟩
namespace IsWideTruncatedSVD
variable {A : Matrix n m ℂ} {U : Matrix n ι₁ ℂ} {S : Matrix ι₁ ι₁ ℝ} {V : Matrix m ι₁ ℂ}
  {U_perp : Matrix n ι₂ ℂ} {S_perp : Matrix ι₂ ι₂ ℝ} {V_perp : Matrix m ι₂ ℂ}
  {V_top : Matrix m ι₃ ℂ}
/-- Underlying `IsTruncatedSVD` relation. -/
theorem toIsTruncatedSVD [DecidableEq ι₃]
    (h : IsWideTruncatedSVD A U S V U_perp S_perp V_perp V_top) :
    IsTruncatedSVD A U S V U_perp S_perp V_perp := h.1
/-- Semi-unitarity `V_topᴴ * V_top = 1`. -/
theorem vTop_conjTranspose_mul [DecidableEq ι₃]
    (h : IsWideTruncatedSVD A U S V U_perp S_perp V_perp V_top) : V_topᴴ * V_top = 1 := h.2.1
/-- Mutual orthogonality `V_topᴴ * V = 0`. -/
theorem vTop_conjTranspose_mul_v [DecidableEq ι₃]
    (h : IsWideTruncatedSVD A U S V U_perp S_perp V_perp V_top) : V_topᴴ * V = 0 := h.2.2.1
/-- Mutual orthogonality `V_topᴴ * V_perp = 0`. -/
theorem vTop_conjTranspose_mul_vPerp [DecidableEq ι₃]
    (h : IsWideTruncatedSVD A U S V U_perp S_perp V_perp V_top) : V_topᴴ * V_perp = 0 := h.2.2.2.1
/-- Mutual orthogonality `Vᴴ * V_top = 0`. -/
theorem v_conjTranspose_mul_vTop [DecidableEq ι₃]
    (h : IsWideTruncatedSVD A U S V U_perp S_perp V_perp V_top) : Vᴴ * V_top = 0 := h.2.2.2.2.1
/-- Mutual orthogonality `V_perpᴴ * V_top = 0`. -/
theorem vPerp_conjTranspose_mul_vTop [DecidableEq ι₃]
    (h : IsWideTruncatedSVD A U S V U_perp S_perp V_perp V_top) :
    V_perpᴴ * V_top = 0 := h.2.2.2.2.2
/-- Semi-unitarity predicate `IsSemiUnitary V_top`. -/
theorem vTop_isSemiUnitary [DecidableEq ι₃]
    (h : IsWideTruncatedSVD A U S V U_perp S_perp V_perp V_top) :
    IsSemiUnitary V_top := h.vTop_conjTranspose_mul
/-- Wide left completeness `U * Uᴴ + U_perp * U_perpᴴ = 1`. -/
theorem u_mul_conjTranspose_add [DecidableEq n] [DecidableEq ι₃]
    (h : IsWideTruncatedSVD A U S V U_perp S_perp V_perp V_top)
    (hcardU : Fintype.card n = Fintype.card ι₁ + Fintype.card ι₂) :
    U * Uᴴ + U_perp * U_perpᴴ = 1 := h.toIsTruncatedSVD.u_mul_conjTranspose_add hcardU
/-- Wide right completeness `V * Vᴴ + V_perp * V_perpᴴ + V_top * V_topᴴ = 1`. -/
theorem v_mul_conjTranspose_add [DecidableEq m] [Fintype ι₃] [DecidableEq ι₃]
    (h : IsWideTruncatedSVD A U S V U_perp S_perp V_perp V_top)
    (hcardV : Fintype.card m = Fintype.card ι₁ + Fintype.card ι₂ + Fintype.card ι₃) :
    V * Vᴴ + V_perp * V_perpᴴ + V_top * V_topᴴ = 1 := by
  refine svdNonSquare_fromCols_tall_mul_conjTranspose_eq_one_of_card hcardV ?_
  rw [svdNonSquare_conjTranspose_fromCols_tall_mul_eq_one_iff,
    conjTranspose_fromCols_mul_fromCols_eq_one_iff]
  exact ⟨⟨h.toIsTruncatedSVD.v_conjTranspose_mul, h.toIsTruncatedSVD.vPerp_conjTranspose_mul,
      h.toIsTruncatedSVD.vPerp_conjTranspose_mul_v, h.toIsTruncatedSVD.v_conjTranspose_mul_vPerp⟩,
    h.vTop_conjTranspose_mul, h.vTop_conjTranspose_mul_v, h.vTop_conjTranspose_mul_vPerp,
    h.v_conjTranspose_mul_vTop, h.vPerp_conjTranspose_mul_vTop⟩
/-- Complementary right projector `V_top * V_topᴴ = 1 - V * Vᴴ - V_perp * V_perpᴴ`. -/
theorem vTop_mul_conjTranspose_eq [DecidableEq m] [Fintype ι₃] [DecidableEq ι₃]
    (h : IsWideTruncatedSVD A U S V U_perp S_perp V_perp V_top)
    (hcardV : Fintype.card m = Fintype.card ι₁ + Fintype.card ι₂ + Fintype.card ι₃) :
    V_top * V_topᴴ = (1 : Matrix m m ℂ) - V * Vᴴ - V_perp * V_perpᴴ := by
  rw [eq_sub_of_add_eq' (h.v_mul_conjTranspose_add hcardV), sub_add_eq_sub_sub]
end IsWideTruncatedSVD
end WidePredicate

/-- Extended block SVD ansatz for the wide case (`n < m`). -/
theorem svdNonSquare_wide_fromCols_mul_fromBlocks_mul_conjTranspose_fromCols {n m ι₁ ι₂ ι₃ : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] (U : Matrix n ι₁ ℂ) (S : Matrix ι₁ ι₁ ℝ)
    (V : Matrix m ι₁ ℂ) (U_perp : Matrix n ι₂ ℂ) (S_perp : Matrix ι₂ ι₂ ℝ)
    (V_perp : Matrix m ι₂ ℂ) (V_top : Matrix m ι₃ ℂ) :
    fromCols (fromCols U U_perp) (0 : Matrix n ι₃ ℂ) *
        (fromBlocks (fromBlocks S 0 0 S_perp) 0 0 (0 : Matrix ι₃ ι₃ ℝ)).map Complex.ofReal *
        (fromCols (fromCols V V_perp) V_top)ᴴ =
      U * (S.map Complex.ofReal) * Vᴴ + U_perp * (S_perp.map Complex.ofReal) * V_perpᴴ := by
  simp only [fromBlocks_map, Complex.ofReal_zero, Matrix.map_zero, fromCols_mul_fromBlocks,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
    conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows]
/-- Equivalence between `IsWideTruncatedSVD` and the extended wide block factorization. -/
theorem svdNonSquare_isWideTruncatedSVD_iff_fullBlock {n m ι₁ ι₂ ι₃ : Type*} [Fintype n]
    [Fintype m] [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [DecidableEq ι₁] [DecidableEq ι₂]
    [DecidableEq ι₃] {A : Matrix n m ℂ} {U : Matrix n ι₁ ℂ} {S : Matrix ι₁ ι₁ ℝ}
    {V : Matrix m ι₁ ℂ} {U_perp : Matrix n ι₂ ℂ} {S_perp : Matrix ι₂ ι₂ ℝ}
    {V_perp : Matrix m ι₂ ℂ} {V_top : Matrix m ι₃ ℂ} :
    IsWideTruncatedSVD A U S V U_perp S_perp V_perp V_top ↔
      A = fromCols (fromCols U U_perp) (0 : Matrix n ι₃ ℂ) *
          (fromBlocks (fromBlocks S 0 0 S_perp) 0 0 (0 : Matrix ι₃ ι₃ ℝ)).map Complex.ofReal *
          (fromCols (fromCols V V_perp) V_top)ᴴ ∧
        (fromBlocks S 0 0 S_perp).IsDiag ∧ (∀ k, 0 ≤ fromBlocks S 0 0 S_perp k k) ∧
        (fromCols U U_perp)ᴴ * fromCols U U_perp = 1 ∧
        (fromCols (fromCols V V_perp) V_top)ᴴ * fromCols (fromCols V V_perp) V_top = 1 := by
  rw [isWideTruncatedSVD_def, isTruncatedSVD_iff_fullBlock,
    svdNonSquare_wide_fromCols_mul_fromBlocks_mul_conjTranspose_fromCols,
    ← fromCols_mul_fromBlocks_mul_conjTranspose_fromCols U S V U_perp S_perp V_perp,
    svdNonSquare_conjTranspose_fromCols_tall_mul_eq_one_iff]; tauto
end Section21NonSquare

private lemma map_ofReal_mul_inv_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.IsDiag) (hS_ne : ∀ i, S i i ≠ 0) :
    S.map Complex.ofReal * (S.map Complex.ofReal)⁻¹ = 1 := by
  rw [inv_map_ofReal_of_isDiag hS hS_ne, map_ofReal_eq_diagonal_of_isDiag hS, ← map_ofReal_diagonal]
  exact mul_diagonal_ofReal_inv hS_ne
private lemma inv_mul_map_ofReal_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.IsDiag) (hS_ne : ∀ i, S i i ≠ 0) :
    (S.map Complex.ofReal)⁻¹ * S.map Complex.ofReal = 1 := by
  rw [inv_map_ofReal_of_isDiag hS hS_ne, map_ofReal_eq_diagonal_of_isDiag hS, ← map_ofReal_diagonal]
  exact diagonal_ofReal_inv_mul hS_ne
section Section24TallDerivative
section TallSplits
variable {n ι₁ ι₂ ι₃ α : Type*} [Fintype n] [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
/-- Splitting `dA` on the left under tall completeness (line 348). -/
theorem svdNonSquare_dA_split_left_tall {m : Type*} [DecidableEq n] [Semiring α] [Star α]
    (dA : Matrix n m α) {U₀ : Matrix n ι₁ α} {U_perp₀ : Matrix n ι₂ α}
    {U_top₀ : Matrix n ι₃ α} (hU : U₀ * U₀ᴴ + U_perp₀ * U_perp₀ᴴ + U_top₀ * U_top₀ᴴ = 1) :
    dA = U₀ * U₀ᴴ * dA + U_perp₀ * U_perp₀ᴴ * dA + U_top₀ * U_top₀ᴴ * dA := by
  calc dA = (U₀ * U₀ᴴ + U_perp₀ * U_perp₀ᴴ + U_top₀ * U_top₀ᴴ) * dA := by rw [hU, Matrix.one_mul]
    _ = _ := by rw [Matrix.add_mul, Matrix.add_mul]
/-- Splitting `dU` into kept, discarded, and top-complement components in the tall case. -/
theorem svdNonSquare_dU_split_tall [DecidableEq n] {U₀ : Matrix n ι₁ ℂ}
    {U_perp₀ : Matrix n ι₂ ℂ} {U_top₀ : Matrix n ι₃ ℂ} (dU : Matrix n ι₁ ℂ)
    (hU : U₀ * U₀ᴴ + U_perp₀ * U_perp₀ᴴ + U_top₀ * U_top₀ᴴ = 1) :
    dU = U₀ * svdU1 U₀ dU + U_perp₀ * svdU2 U_perp₀ dU + U_top₀ * U_top₀ᴴ * dU := by
  rw [svdU1_def, svdU2_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.add_mul,
    ← Matrix.add_mul, hU, Matrix.one_mul]
/-- Six-block projection decomposition of `dA` in the tall case (lines 356–361). -/
theorem svdNonSquare_dA_split_six_blocks_tall {m : Type*} [Fintype m] [DecidableEq n]
    [DecidableEq m] [CommSemiring α] [Star α] (dA : Matrix n m α) {U₀ : Matrix n ι₁ α}
    {U_perp₀ : Matrix n ι₂ α} {U_top₀ : Matrix n ι₃ α} {V₀ : Matrix m ι₁ α}
    {V_perp₀ : Matrix m ι₂ α} (hU : U₀ * U₀ᴴ + U_perp₀ * U_perp₀ᴴ + U_top₀ * U_top₀ᴴ = 1)
    (hV : V₀ * V₀ᴴ + V_perp₀ * V_perp₀ᴴ = 1) :
    dA = U₀ * U₀ᴴ * dA * V₀ * V₀ᴴ + U_perp₀ * U_perp₀ᴴ * dA * V_perp₀ * V_perp₀ᴴ +
      U₀ * U₀ᴴ * dA * V_perp₀ * V_perp₀ᴴ + U_perp₀ * U_perp₀ᴴ * dA * V₀ * V₀ᴴ +
      U_top₀ * U_top₀ᴴ * dA * V₀ * V₀ᴴ + U_top₀ * U_top₀ᴴ * dA * V_perp₀ * V_perp₀ᴴ := by
  calc dA = (U₀ * U₀ᴴ * dA + U_perp₀ * U_perp₀ᴴ * dA + U_top₀ * U_top₀ᴴ * dA) *
          (V₀ * V₀ᴴ + V_perp₀ * V_perp₀ᴴ) := by
        rw [← svdNonSquare_dA_split_left_tall dA hU, hV, Matrix.mul_one]
    _ = _ := by simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
end TallSplits
section TallProjections
variable {n m ι₁ ι₂ ι₃ : Type*} [Fintype n] [Fintype m] [Fintype ι₁] [Fintype ι₂]
  [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃] {A₀ dA : Matrix n m ℂ}
  {U₀ dU : Matrix n ι₁ ℂ} {S₀ dS : Matrix ι₁ ι₁ ℝ} {V₀ dV : Matrix m ι₁ ℂ}
  {U_perp₀ dU_perp : Matrix n ι₂ ℂ} {S_perp₀ dS_perp : Matrix ι₂ ι₂ ℝ}
  {V_perp₀ dV_perp : Matrix m ι₂ ℂ} {U_top₀ : Matrix n ι₃ ℂ}
/-- Orthogonal extension projection `U_top₀ᴴ * dA * V₀ = U_top₀ᴴ * dU * S₀_ℂ` (line 392). -/
theorem svdNonSquare_uTop_conjTranspose_mul_dA_mul_v
    (h_tall : IsTallTruncatedSVD A₀ U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ U_top₀)
    (h_dA : dA = dU * S₀.map Complex.ofReal * V₀ᴴ + U₀ * dS.map Complex.ofReal * V₀ᴴ +
      U₀ * S₀.map Complex.ofReal * dVᴴ + dU_perp * S_perp₀.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * dS_perp.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * S_perp₀.map Complex.ofReal * dV_perpᴴ) :
    U_top₀ᴴ * dA * V₀ = U_top₀ᴴ * dU * S₀.map Complex.ofReal := by
  have h_svd := h_tall.toIsTruncatedSVD; rw [h_dA]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  simp only [← Matrix.mul_assoc U_top₀ᴴ U₀, h_tall.uTop_conjTranspose_mul_u, Matrix.zero_mul,
    ← Matrix.mul_assoc U_top₀ᴴ U_perp₀, h_tall.uTop_conjTranspose_mul_uPerp,
    h_svd.v_conjTranspose_mul, Matrix.mul_one, h_svd.vPerp_conjTranspose_mul_v, Matrix.mul_zero,
    add_zero]
/-- Orthogonal extension projection `U_top₀ᴴ * dA * V_perp₀ = U_top₀ᴴ * dU_perp * S_perp₀_ℂ`. -/
theorem svdNonSquare_uTop_conjTranspose_mul_dA_mul_vPerp
    (h_tall : IsTallTruncatedSVD A₀ U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ U_top₀)
    (h_dA : dA = dU * S₀.map Complex.ofReal * V₀ᴴ + U₀ * dS.map Complex.ofReal * V₀ᴴ +
      U₀ * S₀.map Complex.ofReal * dVᴴ + dU_perp * S_perp₀.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * dS_perp.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * S_perp₀.map Complex.ofReal * dV_perpᴴ) :
    U_top₀ᴴ * dA * V_perp₀ = U_top₀ᴴ * dU_perp * S_perp₀.map Complex.ofReal := by
  have h_svd := h_tall.toIsTruncatedSVD; rw [h_dA]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  simp only [← Matrix.mul_assoc U_top₀ᴴ U₀, h_tall.uTop_conjTranspose_mul_u, Matrix.zero_mul,
    ← Matrix.mul_assoc U_top₀ᴴ U_perp₀, h_tall.uTop_conjTranspose_mul_uPerp,
    h_svd.vPerp_conjTranspose_mul, Matrix.mul_one, h_svd.v_conjTranspose_mul_vPerp, Matrix.mul_zero,
    add_zero, zero_add]
/-- Twelve-term intermediate substitution of `dA` in the tall case (lines 367–372). -/
theorem svdNonSquare_dA_tall_intermediate [Fintype ι₃] [DecidableEq n] [DecidableEq m]
    (h_tall : IsTallTruncatedSVD A₀ U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ U_top₀)
    (hU_comp : U₀ * U₀ᴴ + U_perp₀ * U_perp₀ᴴ + U_top₀ * U_top₀ᴴ = 1)
    (hV_comp : V₀ * V₀ᴴ + V_perp₀ * V_perp₀ᴴ = 1)
    (h_dA : dA = dU * S₀.map Complex.ofReal * V₀ᴴ + U₀ * dS.map Complex.ofReal * V₀ᴴ +
      U₀ * S₀.map Complex.ofReal * dVᴴ + dU_perp * S_perp₀.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * dS_perp.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * S_perp₀.map Complex.ofReal * dV_perpᴴ) :
    dA = U₀ * dS.map Complex.ofReal * V₀ᴴ + U₀ * U₀ᴴ * dU * S₀.map Complex.ofReal * V₀ᴴ +
      U₀ * S₀.map Complex.ofReal * dVᴴ * V₀ * V₀ᴴ +
      U_perp₀ * dS_perp.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * U_perp₀ᴴ * dU_perp * S_perp₀.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * S_perp₀.map Complex.ofReal * dV_perpᴴ * V_perp₀ * V_perp₀ᴴ +
      U₀ * S₀.map Complex.ofReal * dVᴴ * V_perp₀ * V_perp₀ᴴ +
      U₀ * U₀ᴴ * dU_perp * S_perp₀.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * U_perp₀ᴴ * dU * S₀.map Complex.ofReal * V₀ᴴ +
      U_perp₀ * S_perp₀.map Complex.ofReal * dV_perpᴴ * V₀ * V₀ᴴ +
      U_top₀ * U_top₀ᴴ * dU * S₀.map Complex.ofReal * V₀ᴴ +
      U_top₀ * U_top₀ᴴ * dU_perp * S_perp₀.map Complex.ofReal * V_perp₀ᴴ := by
  have h_svd := h_tall.toIsTruncatedSVD
  have h12 : U₀ᴴ * dA * V_perp₀ =
      S₀.map Complex.ofReal * dVᴴ * V_perp₀ + U₀ᴴ * dU_perp * S_perp₀.map Complex.ofReal := by
    rw [h_dA]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc U₀ᴴ U₀, h_svd.u_conjTranspose_mul, Matrix.one_mul,
      h_svd.vPerp_conjTranspose_mul, Matrix.mul_one, ← Matrix.mul_assoc U₀ᴴ U_perp₀,
      h_svd.u_conjTranspose_mul_uPerp, Matrix.zero_mul, Matrix.mul_zero,
      h_svd.v_conjTranspose_mul_vPerp, add_zero, zero_add]
  have h21 : U_perp₀ᴴ * dA * V₀ =
      U_perp₀ᴴ * dU * S₀.map Complex.ofReal + S_perp₀.map Complex.ofReal * dV_perpᴴ * V₀ := by
    rw [h_dA]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc U_perp₀ᴴ U_perp₀, h_svd.uPerp_conjTranspose_mul, Matrix.one_mul,
      h_svd.v_conjTranspose_mul, Matrix.mul_one, ← Matrix.mul_assoc U_perp₀ᴴ U₀,
      h_svd.uPerp_conjTranspose_mul_u, Matrix.zero_mul, Matrix.mul_zero,
      h_svd.vPerp_conjTranspose_mul_v, add_zero]
  have h11 := svd_u_conjTranspose_mul_dA_mul_v h_svd h_dA
  rw [svdU1_def, svdV1_def, conjTranspose_mul, conjTranspose_conjTranspose] at h11
  calc dA = U₀ * (U₀ᴴ * dA * V₀) * V₀ᴴ + U_perp₀ * (U_perp₀ᴴ * dA * V_perp₀) * V_perp₀ᴴ +
          U₀ * (U₀ᴴ * dA * V_perp₀) * V_perp₀ᴴ + U_perp₀ * (U_perp₀ᴴ * dA * V₀) * V₀ᴴ +
          U_top₀ * (U_top₀ᴴ * dA * V₀) * V₀ᴴ + U_top₀ * (U_top₀ᴴ * dA * V_perp₀) * V_perp₀ᴴ := by
        simpa only [Matrix.mul_assoc] using svdNonSquare_dA_split_six_blocks_tall dA hU_comp hV_comp
    _ = _ := by rw [h11, svd_uPerp_conjTranspose_mul_dA_mul_vPerp h_svd h_dA, h12, h21,
                  svdNonSquare_uTop_conjTranspose_mul_dA_mul_v h_tall h_dA,
                  svdNonSquare_uTop_conjTranspose_mul_dA_mul_vPerp h_tall h_dA]
                simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
/-- Twelve-term compact `svdU1`/`svdU2`/`svdV1`/`svdV2` expansion of `dA` in the tall case. -/
theorem svdNonSquare_dA_tall_compact [Fintype ι₃] [DecidableEq n] [DecidableEq m]
    (h_tall : IsTallTruncatedSVD A₀ U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ U_top₀)
    (hU_comp : U₀ * U₀ᴴ + U_perp₀ * U_perp₀ᴴ + U_top₀ * U_top₀ᴴ = 1)
    (hV_comp : V₀ * V₀ᴴ + V_perp₀ * V_perp₀ᴴ = 1)
    (h_dA : dA = dU * S₀.map Complex.ofReal * V₀ᴴ + U₀ * dS.map Complex.ofReal * V₀ᴴ +
      U₀ * S₀.map Complex.ofReal * dVᴴ + dU_perp * S_perp₀.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * dS_perp.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * S_perp₀.map Complex.ofReal * dV_perpᴴ)
    (h_orthU : dUᴴ * U_perp₀ + U₀ᴴ * dU_perp = 0) (h_orthV : dV_perpᴴ * V₀ + V_perp₀ᴴ * dV = 0) :
    dA = U₀ * dS.map Complex.ofReal * V₀ᴴ + U₀ * svdU1 U₀ dU * S₀.map Complex.ofReal * V₀ᴴ +
      U₀ * S₀.map Complex.ofReal * (svdV1 V₀ dV)ᴴ * V₀ᴴ +
      U_perp₀ * dS_perp.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * U_perp₀ᴴ * dU_perp * S_perp₀.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * S_perp₀.map Complex.ofReal * dV_perpᴴ * V_perp₀ * V_perp₀ᴴ +
      U₀ * S₀.map Complex.ofReal * (svdV2 V_perp₀ dV)ᴴ * V_perp₀ᴴ -
      U₀ * (svdU2 U_perp₀ dU)ᴴ * S_perp₀.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * svdU2 U_perp₀ dU * S₀.map Complex.ofReal * V₀ᴴ -
      U_perp₀ * S_perp₀.map Complex.ofReal * svdV2 V_perp₀ dV * V₀ᴴ +
      U_top₀ * U_top₀ᴴ * dU * S₀.map Complex.ofReal * V₀ᴴ +
      U_top₀ * U_top₀ᴴ * dU_perp * S_perp₀.map Complex.ofReal * V_perp₀ᴴ := by
  have h_svd := h_tall.toIsTruncatedSVD
  calc dA = U₀ * (U₀ᴴ * dA * V₀) * V₀ᴴ + U_perp₀ * (U_perp₀ᴴ * dA * V_perp₀) * V_perp₀ᴴ +
          U₀ * (U₀ᴴ * dA * V_perp₀) * V_perp₀ᴴ + U_perp₀ * (U_perp₀ᴴ * dA * V₀) * V₀ᴴ +
          U_top₀ * (U_top₀ᴴ * dA * V₀) * V₀ᴴ + U_top₀ * (U_top₀ᴴ * dA * V_perp₀) * V_perp₀ᴴ := by
        simpa only [Matrix.mul_assoc] using svdNonSquare_dA_split_six_blocks_tall dA hU_comp hV_comp
    _ = _ := by rw [svd_u_conjTranspose_mul_dA_mul_v h_svd h_dA,
                  svd_uPerp_conjTranspose_mul_dA_mul_vPerp h_svd h_dA,
                  svd_u_conjTranspose_mul_dA_mul_vPerp h_svd h_dA h_orthU,
                  svd_uPerp_conjTranspose_mul_dA_mul_v h_svd h_dA h_orthV,
                  svdNonSquare_uTop_conjTranspose_mul_dA_mul_v h_tall h_dA,
                  svdNonSquare_uTop_conjTranspose_mul_dA_mul_vPerp h_tall h_dA]
                simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
                  Matrix.mul_assoc]; abel
/-- Solving the orthogonal extension projection for `U_top₀ * U_top₀ᴴ * dU` (line 398). -/
theorem svdNonSquare_uTop_proj_dU_eq [Fintype ι₃]
    (h_tall : IsTallTruncatedSVD A₀ U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ U_top₀)
    (h_dA : dA = dU * S₀.map Complex.ofReal * V₀ᴴ + U₀ * dS.map Complex.ofReal * V₀ᴴ +
      U₀ * S₀.map Complex.ofReal * dVᴴ + dU_perp * S_perp₀.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * dS_perp.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * S_perp₀.map Complex.ofReal * dV_perpᴴ) (hS₀_ne : ∀ i, S₀ i i ≠ 0) :
    U_top₀ * U_top₀ᴴ * dU = U_top₀ * U_top₀ᴴ * dA * V₀ * (S₀.map Complex.ofReal)⁻¹ := by
  have hproj := svdNonSquare_uTop_conjTranspose_mul_dA_mul_v h_tall h_dA
  calc U_top₀ * U_top₀ᴴ * dU = U_top₀ * (U_top₀ᴴ * dU) *
        (S₀.map Complex.ofReal * (S₀.map Complex.ofReal)⁻¹) := by
          rw [map_ofReal_mul_inv_eq_one h_tall.toIsTruncatedSVD.s_isDiag hS₀_ne,
            Matrix.mul_one, Matrix.mul_assoc]
    _ = U_top₀ * (U_top₀ᴴ * dU * S₀.map Complex.ofReal) * (S₀.map Complex.ofReal)⁻¹ := by
          simp only [Matrix.mul_assoc]
    _ = _ := by rw [← hproj]; simp only [Matrix.mul_assoc]
/-- Rewriting `U_top₀ * U_top₀ᴴ * dU` without `U_top₀` (line 402). -/
theorem svdNonSquare_uTop_proj_dU_eq_one_sub [Fintype ι₃] [DecidableEq n]
    (h_tall : IsTallTruncatedSVD A₀ U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ U_top₀)
    (hcardU : Fintype.card n = Fintype.card ι₁ + Fintype.card ι₂ + Fintype.card ι₃)
    (h_dA : dA = dU * S₀.map Complex.ofReal * V₀ᴴ + U₀ * dS.map Complex.ofReal * V₀ᴴ +
      U₀ * S₀.map Complex.ofReal * dVᴴ + dU_perp * S_perp₀.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * dS_perp.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * S_perp₀.map Complex.ofReal * dV_perpᴴ) (hS₀_ne : ∀ i, S₀ i i ≠ 0) :
    U_top₀ * U_top₀ᴴ * dU =
      (1 - U₀ * U₀ᴴ - U_perp₀ * U_perp₀ᴴ) * dA * V₀ * (S₀.map Complex.ofReal)⁻¹ := by
  rw [svdNonSquare_uTop_proj_dU_eq h_tall h_dA hS₀_ne, h_tall.uTop_mul_conjTranspose_eq hcardU]
section TallCurveProjections
variable {A : ℝ → Matrix n m ℂ} {U : ℝ → Matrix n ι₁ ℂ} {S : ℝ → Matrix ι₁ ι₁ ℝ}
  {V : ℝ → Matrix m ι₁ ℂ} {U_perp : ℝ → Matrix n ι₂ ℂ} {S_perp : ℝ → Matrix ι₂ ι₂ ℝ}
  {V_perp : ℝ → Matrix m ι₂ ℂ} {U_top : ℝ → Matrix n ι₃ ℂ} {t₀ : ℝ}
private lemma tall_dA_deriv (h_tall : ∀ᶠ t in 𝓝 t₀, IsTallTruncatedSVD (A t) (U t)
      (S t) (V t) (U_perp t) (S_perp t) (V_perp t) (U_top t)) (hA : HasDerivAt A dA t₀)
    (hU : HasDerivAt U dU t₀) (hS : HasDerivAt S dS t₀) (hV : HasDerivAt V dV t₀)
    (hU_perp : HasDerivAt U_perp dU_perp t₀) (hS_perp : HasDerivAt S_perp dS_perp t₀)
    (hV_perp : HasDerivAt V_perp dV_perp t₀) :
    dA = dU * (S t₀).map Complex.ofReal * (V t₀)ᴴ + U t₀ * dS.map Complex.ofReal * (V t₀)ᴴ +
      U t₀ * (S t₀).map Complex.ofReal * dVᴴ +
      dU_perp * (S_perp t₀).map Complex.ofReal * (V_perp t₀)ᴴ +
      U_perp t₀ * dS_perp.map Complex.ofReal * (V_perp t₀)ᴴ +
      U_perp t₀ * (S_perp t₀).map Complex.ofReal * dV_perpᴴ :=
  isTruncatedSVD_hasDerivAt_eq (h_tall.mono fun _ ht ↦ ht.toIsTruncatedSVD)
    hA hU hS hV hU_perp hS_perp hV_perp
/-- Curve version of `svdNonSquare_uTop_conjTranspose_mul_dA_mul_v`. -/
theorem svdNonSquare_uTop_conjTranspose_mul_dA_mul_v_of_isTallTruncatedSVD
    (h_tall : ∀ᶠ t in 𝓝 t₀, IsTallTruncatedSVD (A t) (U t) (S t) (V t) (U_perp t) (S_perp t)
      (V_perp t) (U_top t)) (hA : HasDerivAt A dA t₀) (hU : HasDerivAt U dU t₀)
    (hS : HasDerivAt S dS t₀) (hV : HasDerivAt V dV t₀) (hU_perp : HasDerivAt U_perp dU_perp t₀)
    (hS_perp : HasDerivAt S_perp dS_perp t₀) (hV_perp : HasDerivAt V_perp dV_perp t₀) :
    (U_top t₀)ᴴ * dA * V t₀ = (U_top t₀)ᴴ * dU * (S t₀).map Complex.ofReal :=
  svdNonSquare_uTop_conjTranspose_mul_dA_mul_v h_tall.self_of_nhds
    (tall_dA_deriv h_tall hA hU hS hV hU_perp hS_perp hV_perp)
/-- Curve version of `svdNonSquare_uTop_conjTranspose_mul_dA_mul_vPerp`. -/
theorem svdNonSquare_uTop_conjTranspose_mul_dA_mul_vPerp_of_isTallTruncatedSVD
    (h_tall : ∀ᶠ t in 𝓝 t₀, IsTallTruncatedSVD (A t) (U t) (S t) (V t) (U_perp t) (S_perp t)
      (V_perp t) (U_top t)) (hA : HasDerivAt A dA t₀) (hU : HasDerivAt U dU t₀)
    (hS : HasDerivAt S dS t₀) (hV : HasDerivAt V dV t₀) (hU_perp : HasDerivAt U_perp dU_perp t₀)
    (hS_perp : HasDerivAt S_perp dS_perp t₀) (hV_perp : HasDerivAt V_perp dV_perp t₀) :
    (U_top t₀)ᴴ * dA * V_perp t₀ = (U_top t₀)ᴴ * dU_perp * (S_perp t₀).map Complex.ofReal :=
  svdNonSquare_uTop_conjTranspose_mul_dA_mul_vPerp h_tall.self_of_nhds
    (tall_dA_deriv h_tall hA hU hS hV hU_perp hS_perp hV_perp)
/-- Curve version of `svdNonSquare_uTop_proj_dU_eq` (line 398). -/
theorem svdNonSquare_uTop_proj_dU_eq_of_isTallTruncatedSVD [Fintype ι₃]
    (h_tall : ∀ᶠ t in 𝓝 t₀, IsTallTruncatedSVD (A t) (U t) (S t) (V t) (U_perp t) (S_perp t)
      (V_perp t) (U_top t)) (hA : HasDerivAt A dA t₀) (hU : HasDerivAt U dU t₀)
    (hS : HasDerivAt S dS t₀) (hV : HasDerivAt V dV t₀) (hU_perp : HasDerivAt U_perp dU_perp t₀)
    (hS_perp : HasDerivAt S_perp dS_perp t₀) (hV_perp : HasDerivAt V_perp dV_perp t₀)
    (hS₀_ne : ∀ i, S t₀ i i ≠ 0) : U_top t₀ * (U_top t₀)ᴴ * dU =
      U_top t₀ * (U_top t₀)ᴴ * dA * V t₀ * ((S t₀).map Complex.ofReal)⁻¹ :=
  svdNonSquare_uTop_proj_dU_eq h_tall.self_of_nhds
    (tall_dA_deriv h_tall hA hU hS hV hU_perp hS_perp hV_perp) hS₀_ne
/-- Curve version of `svdNonSquare_uTop_proj_dU_eq_one_sub` (line 402). -/
theorem svdNonSquare_uTop_proj_dU_eq_one_sub_of_isTallTruncatedSVD [Fintype ι₃] [DecidableEq n]
    (h_tall : ∀ᶠ t in 𝓝 t₀, IsTallTruncatedSVD (A t) (U t) (S t) (V t) (U_perp t) (S_perp t)
      (V_perp t) (U_top t)) (hA : HasDerivAt A dA t₀) (hU : HasDerivAt U dU t₀)
    (hS : HasDerivAt S dS t₀) (hV : HasDerivAt V dV t₀) (hU_perp : HasDerivAt U_perp dU_perp t₀)
    (hS_perp : HasDerivAt S_perp dS_perp t₀) (hV_perp : HasDerivAt V_perp dV_perp t₀)
    (hcardU : Fintype.card n = Fintype.card ι₁ + Fintype.card ι₂ + Fintype.card ι₃)
    (hS₀_ne : ∀ i, S t₀ i i ≠ 0) : U_top t₀ * (U_top t₀)ᴴ * dU =
      (1 - U t₀ * (U t₀)ᴴ - U_perp t₀ * (U_perp t₀)ᴴ) * dA * V t₀ *
        ((S t₀).map Complex.ofReal)⁻¹ :=
  svdNonSquare_uTop_proj_dU_eq_one_sub h_tall.self_of_nhds hcardU
    (tall_dA_deriv h_tall hA hU hS hV hU_perp hS_perp hV_perp) hS₀_ne
end TallCurveProjections
end TallProjections
end Section24TallDerivative
section Section24WideDerivative
section WideSplits
variable {m ι₁ ι₂ ι₃ α : Type*} [Fintype m] [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
/-- Splitting `dA` on the right under wide completeness (line 408). -/
theorem svdNonSquare_dA_split_right_wide {n : Type*} [DecidableEq m] [Semiring α] [Star α]
    (dA : Matrix n m α) {V₀ : Matrix m ι₁ α} {V_perp₀ : Matrix m ι₂ α}
    {V_top₀ : Matrix m ι₃ α} (hV : V₀ * V₀ᴴ + V_perp₀ * V_perp₀ᴴ + V_top₀ * V_top₀ᴴ = 1) :
    dA = dA * V₀ * V₀ᴴ + dA * V_perp₀ * V_perp₀ᴴ + dA * V_top₀ * V_top₀ᴴ := by
  calc dA = dA * (V₀ * V₀ᴴ + V_perp₀ * V_perp₀ᴴ + V_top₀ * V_top₀ᴴ) := by rw [hV, Matrix.mul_one]
    _ = _ := by simp only [Matrix.mul_add, Matrix.mul_assoc]
/-- Splitting `dV` into kept, discarded, and top-complement components in the wide case. -/
theorem svdNonSquare_dV_split_wide [DecidableEq m] {V₀ : Matrix m ι₁ ℂ}
    {V_perp₀ : Matrix m ι₂ ℂ} {V_top₀ : Matrix m ι₃ ℂ} (dV : Matrix m ι₁ ℂ)
    (hV : V₀ * V₀ᴴ + V_perp₀ * V_perp₀ᴴ + V_top₀ * V_top₀ᴴ = 1) :
    dV = V₀ * svdV1 V₀ dV + V_perp₀ * svdV2 V_perp₀ dV + V_top₀ * V_top₀ᴴ * dV := by
  rw [svdV1_def, svdV2_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.add_mul,
    ← Matrix.add_mul, hV, Matrix.one_mul]
/-- Six-block projection decomposition of `dA` in the wide case. -/
theorem svdNonSquare_dA_split_six_blocks_wide {n : Type*} [Fintype n] [DecidableEq n]
    [DecidableEq m] [CommSemiring α] [Star α] (dA : Matrix n m α) {U₀ : Matrix n ι₁ α}
    {U_perp₀ : Matrix n ι₂ α} {V₀ : Matrix m ι₁ α} {V_perp₀ : Matrix m ι₂ α}
    {V_top₀ : Matrix m ι₃ α} (hU : U₀ * U₀ᴴ + U_perp₀ * U_perp₀ᴴ = 1)
    (hV : V₀ * V₀ᴴ + V_perp₀ * V_perp₀ᴴ + V_top₀ * V_top₀ᴴ = 1) :
    dA = U₀ * U₀ᴴ * dA * V₀ * V₀ᴴ + U_perp₀ * U_perp₀ᴴ * dA * V_perp₀ * V_perp₀ᴴ +
      U₀ * U₀ᴴ * dA * V_perp₀ * V_perp₀ᴴ + U_perp₀ * U_perp₀ᴴ * dA * V₀ * V₀ᴴ +
      U₀ * U₀ᴴ * dA * V_top₀ * V_top₀ᴴ + U_perp₀ * U_perp₀ᴴ * dA * V_top₀ * V_top₀ᴴ := by
  calc dA = (U₀ * U₀ᴴ * dA + U_perp₀ * U_perp₀ᴴ * dA) *
          (V₀ * V₀ᴴ + V_perp₀ * V_perp₀ᴴ + V_top₀ * V_top₀ᴴ) := by
        rw [← dA_split_left dA hU, hV, Matrix.mul_one]
    _ = _ := by simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
end WideSplits
section WideProjections
variable {n m ι₁ ι₂ ι₃ : Type*} [Fintype n] [Fintype m] [Fintype ι₁] [Fintype ι₂]
  [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃] {A₀ dA : Matrix n m ℂ}
  {U₀ dU : Matrix n ι₁ ℂ} {S₀ dS : Matrix ι₁ ι₁ ℝ} {V₀ dV : Matrix m ι₁ ℂ}
  {U_perp₀ dU_perp : Matrix n ι₂ ℂ} {S_perp₀ dS_perp : Matrix ι₂ ι₂ ℝ}
  {V_perp₀ dV_perp : Matrix m ι₂ ℂ} {V_top₀ : Matrix m ι₃ ℂ}
/-- Wide orthogonal extension projection `U₀ᴴ * dA * V_top₀ = S₀_ℂ * dVᴴ * V_top₀` (line 414). -/
theorem svdNonSquare_u_conjTranspose_mul_dA_mul_vTop
    (h_wide : IsWideTruncatedSVD A₀ U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ V_top₀)
    (h_dA : dA = dU * S₀.map Complex.ofReal * V₀ᴴ + U₀ * dS.map Complex.ofReal * V₀ᴴ +
      U₀ * S₀.map Complex.ofReal * dVᴴ + dU_perp * S_perp₀.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * dS_perp.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * S_perp₀.map Complex.ofReal * dV_perpᴴ) :
    U₀ᴴ * dA * V_top₀ = S₀.map Complex.ofReal * dVᴴ * V_top₀ := by
  have h_svd := h_wide.toIsTruncatedSVD; rw [h_dA]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  simp only [← Matrix.mul_assoc U₀ᴴ U₀, h_svd.u_conjTranspose_mul, Matrix.one_mul,
    ← Matrix.mul_assoc U₀ᴴ U_perp₀, h_svd.u_conjTranspose_mul_uPerp, Matrix.zero_mul,
    h_wide.v_conjTranspose_mul_vTop, h_wide.vPerp_conjTranspose_mul_vTop, Matrix.mul_zero,
    add_zero, zero_add]
/-- Wide extension projection `U_perp₀ᴴ * dA * V_top₀ = S_perp₀_ℂ * dV_perpᴴ * V_top₀`
(line 415). -/
theorem svdNonSquare_uPerp_conjTranspose_mul_dA_mul_vTop
    (h_wide : IsWideTruncatedSVD A₀ U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ V_top₀)
    (h_dA : dA = dU * S₀.map Complex.ofReal * V₀ᴴ + U₀ * dS.map Complex.ofReal * V₀ᴴ +
      U₀ * S₀.map Complex.ofReal * dVᴴ + dU_perp * S_perp₀.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * dS_perp.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * S_perp₀.map Complex.ofReal * dV_perpᴴ) :
    U_perp₀ᴴ * dA * V_top₀ = S_perp₀.map Complex.ofReal * dV_perpᴴ * V_top₀ := by
  have h_svd := h_wide.toIsTruncatedSVD; rw [h_dA]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  simp only [← Matrix.mul_assoc U_perp₀ᴴ U_perp₀, h_svd.uPerp_conjTranspose_mul, Matrix.one_mul,
    ← Matrix.mul_assoc U_perp₀ᴴ U₀, h_svd.uPerp_conjTranspose_mul_u, Matrix.zero_mul,
    h_wide.v_conjTranspose_mul_vTop, h_wide.vPerp_conjTranspose_mul_vTop, Matrix.mul_zero,
    add_zero, zero_add]
/-- Solving the wide orthogonal extension projection for `V_top₀ * V_top₀ᴴ * dV` (line 419). -/
theorem svdNonSquare_vTop_proj_dV_eq [Fintype ι₃]
    (h_wide : IsWideTruncatedSVD A₀ U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ V_top₀)
    (h_dA : dA = dU * S₀.map Complex.ofReal * V₀ᴴ + U₀ * dS.map Complex.ofReal * V₀ᴴ +
      U₀ * S₀.map Complex.ofReal * dVᴴ + dU_perp * S_perp₀.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * dS_perp.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * S_perp₀.map Complex.ofReal * dV_perpᴴ) (hS₀_ne : ∀ i, S₀ i i ≠ 0) :
    V_top₀ * V_top₀ᴴ * dV = V_top₀ * V_top₀ᴴ * dAᴴ * U₀ * (S₀.map Complex.ofReal)⁻¹ := by
  have hS₀ := h_wide.toIsTruncatedSVD.s_isDiag
  have hconj := congrArg conjTranspose (svdNonSquare_u_conjTranspose_mul_dA_mul_vTop h_wide h_dA)
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    conjTranspose_map_ofReal_of_isDiag hS₀, Matrix.mul_assoc] at hconj
  calc V_top₀ * V_top₀ᴴ * dV = V_top₀ * (V_top₀ᴴ * dV) *
        (S₀.map Complex.ofReal * (S₀.map Complex.ofReal)⁻¹) := by
          rw [map_ofReal_mul_inv_eq_one hS₀ hS₀_ne, Matrix.mul_one, Matrix.mul_assoc]
    _ = V_top₀ * (V_top₀ᴴ * (dV * S₀.map Complex.ofReal)) * (S₀.map Complex.ofReal)⁻¹ := by
          simp only [Matrix.mul_assoc]
    _ = _ := by rw [← hconj]; simp only [Matrix.mul_assoc]
/-- Rewriting `V_top₀ * V_top₀ᴴ * dV` without `V_top₀`, repairing `\mathbb{1}_n` in line 419. -/
theorem svdNonSquare_vTop_proj_dV_eq_one_sub [Fintype ι₃] [DecidableEq m]
    (h_wide : IsWideTruncatedSVD A₀ U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ V_top₀)
    (hcardV : Fintype.card m = Fintype.card ι₁ + Fintype.card ι₂ + Fintype.card ι₃)
    (h_dA : dA = dU * S₀.map Complex.ofReal * V₀ᴴ + U₀ * dS.map Complex.ofReal * V₀ᴴ +
      U₀ * S₀.map Complex.ofReal * dVᴴ + dU_perp * S_perp₀.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * dS_perp.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * S_perp₀.map Complex.ofReal * dV_perpᴴ) (hS₀_ne : ∀ i, S₀ i i ≠ 0) :
    V_top₀ * V_top₀ᴴ * dV = ((1 : Matrix m m ℂ) - V₀ * V₀ᴴ - V_perp₀ * V_perp₀ᴴ) *
      dAᴴ * U₀ * (S₀.map Complex.ofReal)⁻¹ := by
  rw [svdNonSquare_vTop_proj_dV_eq h_wide h_dA hS₀_ne, h_wide.vTop_mul_conjTranspose_eq hcardV]
section WideCurveProjections
variable {A : ℝ → Matrix n m ℂ} {U : ℝ → Matrix n ι₁ ℂ} {S : ℝ → Matrix ι₁ ι₁ ℝ}
  {V : ℝ → Matrix m ι₁ ℂ} {U_perp : ℝ → Matrix n ι₂ ℂ} {S_perp : ℝ → Matrix ι₂ ι₂ ℝ}
  {V_perp : ℝ → Matrix m ι₂ ℂ} {V_top : ℝ → Matrix m ι₃ ℂ} {t₀ : ℝ}
private lemma wide_dA_deriv (h_wide : ∀ᶠ t in 𝓝 t₀, IsWideTruncatedSVD (A t) (U t)
      (S t) (V t) (U_perp t) (S_perp t) (V_perp t) (V_top t)) (hA : HasDerivAt A dA t₀)
    (hU : HasDerivAt U dU t₀) (hS : HasDerivAt S dS t₀) (hV : HasDerivAt V dV t₀)
    (hU_perp : HasDerivAt U_perp dU_perp t₀) (hS_perp : HasDerivAt S_perp dS_perp t₀)
    (hV_perp : HasDerivAt V_perp dV_perp t₀) :
    dA = dU * (S t₀).map Complex.ofReal * (V t₀)ᴴ + U t₀ * dS.map Complex.ofReal * (V t₀)ᴴ +
      U t₀ * (S t₀).map Complex.ofReal * dVᴴ +
      dU_perp * (S_perp t₀).map Complex.ofReal * (V_perp t₀)ᴴ +
      U_perp t₀ * dS_perp.map Complex.ofReal * (V_perp t₀)ᴴ +
      U_perp t₀ * (S_perp t₀).map Complex.ofReal * dV_perpᴴ :=
  isTruncatedSVD_hasDerivAt_eq (h_wide.mono fun _ ht ↦ ht.toIsTruncatedSVD)
    hA hU hS hV hU_perp hS_perp hV_perp
/-- Curve version of `svdNonSquare_u_conjTranspose_mul_dA_mul_vTop`. -/
theorem svdNonSquare_u_conjTranspose_mul_dA_mul_vTop_of_isWideTruncatedSVD
    (h_wide : ∀ᶠ t in 𝓝 t₀, IsWideTruncatedSVD (A t) (U t) (S t) (V t) (U_perp t) (S_perp t)
      (V_perp t) (V_top t)) (hA : HasDerivAt A dA t₀) (hU : HasDerivAt U dU t₀)
    (hS : HasDerivAt S dS t₀) (hV : HasDerivAt V dV t₀) (hU_perp : HasDerivAt U_perp dU_perp t₀)
    (hS_perp : HasDerivAt S_perp dS_perp t₀) (hV_perp : HasDerivAt V_perp dV_perp t₀) :
    (U t₀)ᴴ * dA * V_top t₀ = (S t₀).map Complex.ofReal * dVᴴ * V_top t₀ :=
  svdNonSquare_u_conjTranspose_mul_dA_mul_vTop h_wide.self_of_nhds
    (wide_dA_deriv h_wide hA hU hS hV hU_perp hS_perp hV_perp)
/-- Curve version of `svdNonSquare_uPerp_conjTranspose_mul_dA_mul_vTop`. -/
theorem svdNonSquare_uPerp_conjTranspose_mul_dA_mul_vTop_of_isWideTruncatedSVD
    (h_wide : ∀ᶠ t in 𝓝 t₀, IsWideTruncatedSVD (A t) (U t) (S t) (V t) (U_perp t) (S_perp t)
      (V_perp t) (V_top t)) (hA : HasDerivAt A dA t₀) (hU : HasDerivAt U dU t₀)
    (hS : HasDerivAt S dS t₀) (hV : HasDerivAt V dV t₀) (hU_perp : HasDerivAt U_perp dU_perp t₀)
    (hS_perp : HasDerivAt S_perp dS_perp t₀) (hV_perp : HasDerivAt V_perp dV_perp t₀) :
    (U_perp t₀)ᴴ * dA * V_top t₀ = (S_perp t₀).map Complex.ofReal * dV_perpᴴ * V_top t₀ :=
  svdNonSquare_uPerp_conjTranspose_mul_dA_mul_vTop h_wide.self_of_nhds
    (wide_dA_deriv h_wide hA hU hS hV hU_perp hS_perp hV_perp)
/-- Curve version of `svdNonSquare_vTop_proj_dV_eq`. -/
theorem svdNonSquare_vTop_proj_dV_eq_of_isWideTruncatedSVD [Fintype ι₃]
    (h_wide : ∀ᶠ t in 𝓝 t₀, IsWideTruncatedSVD (A t) (U t) (S t) (V t) (U_perp t) (S_perp t)
      (V_perp t) (V_top t)) (hA : HasDerivAt A dA t₀) (hU : HasDerivAt U dU t₀)
    (hS : HasDerivAt S dS t₀) (hV : HasDerivAt V dV t₀) (hU_perp : HasDerivAt U_perp dU_perp t₀)
    (hS_perp : HasDerivAt S_perp dS_perp t₀) (hV_perp : HasDerivAt V_perp dV_perp t₀)
    (hS₀_ne : ∀ i, S t₀ i i ≠ 0) : V_top t₀ * (V_top t₀)ᴴ * dV =
      V_top t₀ * (V_top t₀)ᴴ * dAᴴ * U t₀ * ((S t₀).map Complex.ofReal)⁻¹ :=
  svdNonSquare_vTop_proj_dV_eq h_wide.self_of_nhds
    (wide_dA_deriv h_wide hA hU hS hV hU_perp hS_perp hV_perp) hS₀_ne
/-- Curve version of `svdNonSquare_vTop_proj_dV_eq_one_sub` (repaired line 419). -/
theorem svdNonSquare_vTop_proj_dV_eq_one_sub_of_isWideTruncatedSVD [Fintype ι₃] [DecidableEq m]
    (h_wide : ∀ᶠ t in 𝓝 t₀, IsWideTruncatedSVD (A t) (U t) (S t) (V t) (U_perp t) (S_perp t)
      (V_perp t) (V_top t)) (hA : HasDerivAt A dA t₀) (hU : HasDerivAt U dU t₀)
    (hS : HasDerivAt S dS t₀) (hV : HasDerivAt V dV t₀) (hU_perp : HasDerivAt U_perp dU_perp t₀)
    (hS_perp : HasDerivAt S_perp dS_perp t₀) (hV_perp : HasDerivAt V_perp dV_perp t₀)
    (hcardV : Fintype.card m = Fintype.card ι₁ + Fintype.card ι₂ + Fintype.card ι₃)
    (hS₀_ne : ∀ i, S t₀ i i ≠ 0) : V_top t₀ * (V_top t₀)ᴴ * dV =
      ((1 : Matrix m m ℂ) - V t₀ * (V t₀)ᴴ - V_perp t₀ * (V_perp t₀)ᴴ) * dAᴴ * U t₀ *
        ((S t₀).map Complex.ofReal)⁻¹ :=
  svdNonSquare_vTop_proj_dV_eq_one_sub h_wide.self_of_nhds hcardV
    (wide_dA_deriv h_wide hA hU hS hV hU_perp hS_perp hV_perp) hS₀_ne
end WideCurveProjections
end WideProjections
end Section24WideDerivative

end Papers.arxiv_2511_14651
