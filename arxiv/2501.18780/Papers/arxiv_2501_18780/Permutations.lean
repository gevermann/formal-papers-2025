module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nojan Sheybani, Tengkai Gong, Anees Ahmed,
   Nges Brian Njungle, Michel Kinsy, Farinaz Koushanfar, "Gotta Hash 'Em All! Speeding Up Hash
   Functions for Zero-Knowledge Proof Applications", arXiv:2501.18780,
   https://arxiv.org/abs/2501.18780. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Matrix.Mul
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import PaperLib.InformationTheory.Coding.SingletonBound
public import Papers.arxiv_2501_18780.FastDivision
public import Papers.arxiv_2501_18780.PowerMap
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.Hamming

/-!
# ZK-Friendly Hash Permutations: MDS Layers, Rescue-Prime, Griffin, and Reinforced Concrete

Formalizes the three ZK-friendly hash permutations studied in `Section 3` (`main.tex:164-278`)
of `arXiv:2501.18780`: Rescue-Prime (`\texttt{RescuePrime}_\pi`), Griffin
(`\texttt{Griffin}_\pi`), and Reinforced Concrete (`\texttt{RC}_\pi`), over finite prime fields
`ZMod p` with superregular MDS diffusion matrices connected to `TauCeti.IsMDS`
(`PaperLib.InformationTheory.Coding.SingletonBound`).

## Main definitions

* `Papers.arxiv_2501_18780.IsMDSMatrix`: superregularity predicate (every square submatrix
  is invertible) characterizing cryptographic MDS matrices (`main.tex:195, 230, 262`).
* `Papers.arxiv_2501_18780.affineLayerPerm`: invertible MDS linear-plus-constant layer
  `x ↦ M *ᵥ x + c`.
* `Papers.arxiv_2501_18780.cauchyMDS3`: explicit `3 × 3` Cauchy MDS matrix over `ZMod p`
  for every prime `p ≥ 6` (including BN254).
* `Papers.arxiv_2501_18780.RescuePrimeParams`, `Papers.arxiv_2501_18780.rescuePrimePerm`:
  Rescue-Prime permutation (`main.tex:178-204`).
* `Papers.arxiv_2501_18780.griffinNonlinearLiteral`: literal Griffin nonlinear layer
  (`main.tex:220-228`) used to exhibit the `m ≥ 4` non-injectivity counterexample.
* `Papers.arxiv_2501_18780.GriffinParams`, `Papers.arxiv_2501_18780.griffinPerm`:
  Horst-Griffin permutation agreeing with `main.tex:220-225` for `m = 3` and repairing
  `main.tex:226` for `m ≥ 4`.
* `Papers.arxiv_2501_18780.rcBricks`, `Papers.arxiv_2501_18780.rcBar`,
  `Papers.arxiv_2501_18780.ReinforcedConcreteParams`, `Papers.arxiv_2501_18780.rcPerm`:
  7-round Reinforced Concrete permutation (`main.tex:249-278`).

## Main results

* `Papers.arxiv_2501_18780.mds_branch_number`: every `m × m` MDS matrix over a field has
  differential/linear branch number at least `m + 1`.
* `Papers.arxiv_2501_18780.mds_systematic_code_isMDS`: `[I | Mᵀ]` generates an MDS linear
  code in the sense of `TauCeti.IsMDS` (`PaperLib.InformationTheory.Coding.SingletonBound`).
* `Papers.arxiv_2501_18780.cauchyMDS3_isMDSMatrix`: `cauchyMDS3 p` is MDS for every prime
  `p ≥ 6`.
* `Papers.arxiv_2501_18780.quadratic_no_root_iff_not_isSquare_discriminant`: over any field
  of characteristic `≠ 2`, `t ^ 2 + α * t + β` has no root iff `α ^ 2 - 4 * β` is non-square.
* `Papers.arxiv_2501_18780.rescuePrimeRound_eq_squareAndMultiply`: equivalence of Rescue-Prime
  rounds with Algorithm 1 (`squareAndMultiply`).
* `Papers.arxiv_2501_18780.griffinNonlinearLiteral_not_injective`: counterexample proving
  that the literal `otherwise` branch in `main.tex:226` fails injectivity for every `m ≥ 4`.
* `Papers.arxiv_2501_18780.rcBricks_bijective_iff`: exact `↔` bijectivity characterization
  for Reinforced Concrete's `Bricks` layer.
* `Papers.arxiv_2501_18780.rescuePrime_witness`, `Papers.arxiv_2501_18780.griffin_witness`,
  `Papers.arxiv_2501_18780.rc_witness`: concrete non-degenerate witnesses at `m = 3`.
-/

public section

namespace Papers.arxiv_2501_18780

open scoped Matrix

/-! ### MDS Matrices, Affine Diffusion Layers, and Branch Number -/

/-- Superregularity (MDS) condition on a square matrix `M : Matrix (Fin m) (Fin m) F`: every
`s × s` submatrix of `M` is nonsingular (`main.tex:195, 230, 262`). -/
def IsMDSMatrix {m : ℕ} {F : Type*} [Field F] (M : Matrix (Fin m) (Fin m) F) : Prop :=
  ∀ (s : ℕ) (f g : Fin s → Fin m),
    Function.Injective f → Function.Injective g → IsUnit (M.submatrix f g).det

/-- Every square MDS matrix over a field is invertible. -/
theorem isUnit_of_isMDSMatrix {m : ℕ} {F : Type*} [Field F]
    {M : Matrix (Fin m) (Fin m) F} (hM : IsMDSMatrix M) : IsUnit M := by
  have hdet : IsUnit (M.submatrix id id).det :=
    hM m id id Function.injective_id Function.injective_id
  simpa [Matrix.isUnit_iff_isUnit_det] using hdet

/-- Every square submatrix indexed by a finite type `σ` of an MDS matrix is invertible. -/
theorem IsMDSMatrix.isUnit_submatrix {m : ℕ} {F : Type*} [Field F] {σ : Type*}
    [Fintype σ] [DecidableEq σ] {M : Matrix (Fin m) (Fin m) F} (hM : IsMDSMatrix M)
    {f g : σ → Fin m} (hf : Function.Injective f) (hg : Function.Injective g) :
    IsUnit (M.submatrix f g) := by
  let e : Fin (Fintype.card σ) ≃ σ := (Fintype.equivFin σ).symm
  have hdet : IsUnit (M.submatrix (f ∘ e) (g ∘ e)).det :=
    hM (Fintype.card σ) (f ∘ e) (g ∘ e) (hf.comp e.injective) (hg.comp e.injective)
  have heq : M.submatrix (f ∘ e) (g ∘ e) = (M.submatrix f g).submatrix e e := rfl
  rw [heq, Matrix.det_submatrix_equiv_self] at hdet
  exact (Matrix.isUnit_iff_isUnit_det _).2 hdet

/-- Invertible affine MDS diffusion layer `x ↦ M *ᵥ x + c` on `Fin m → F`. -/
noncomputable def affineLayerPerm {m : ℕ} {F : Type*} [Field F]
    {M : Matrix (Fin m) (Fin m) F} (hM : IsMDSMatrix M) (c : Fin m → F) :
    Equiv.Perm (Fin m → F) where
  toFun x := M *ᵥ x + c
  invFun y := M⁻¹ *ᵥ (y - c)
  left_inv x := by
    have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).1 (isUnit_of_isMDSMatrix hM)
    simp only [add_sub_cancel_right, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hdet,
      Matrix.one_mulVec]
  right_inv y := by
    have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).1 (isUnit_of_isMDSMatrix hM)
    simp only [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec,
      sub_add_cancel]

@[simp]
theorem affineLayerPerm_apply {m : ℕ} {F : Type*} [Field F]
    {M : Matrix (Fin m) (Fin m) F} (hM : IsMDSMatrix M) (c x : Fin m → F) :
    affineLayerPerm hM c x = M *ᵥ x + c := by
  rfl

@[simp]
theorem affineLayerPerm_symm_apply {m : ℕ} {F : Type*} [Field F]
    {M : Matrix (Fin m) (Fin m) F} (hM : IsMDSMatrix M) (c y : Fin m → F) :
    (affineLayerPerm hM c).symm y = M⁻¹ *ᵥ (y - c) := by
  rfl

/-- **MDS branch number theorem**: for any `m × m` MDS matrix `M : Matrix (Fin m) (Fin m) F`
and any nonzero state `x : Fin m → F`, the sum of input and output Hamming weights is at least
`m + 1`. -/
theorem mds_branch_number {m : ℕ} {F : Type*} [Field F] [DecidableEq F]
    {M : Matrix (Fin m) (Fin m) F} (hM : IsMDSMatrix M) {x : Fin m → F} (hx : x ≠ 0) :
    m + 1 ≤ hammingNorm x + hammingNorm (M *ᵥ x) := by
  by_contra hlt
  push Not at hlt
  set S : Finset (Fin m) := Finset.univ.filter (fun j => x j ≠ 0) with hS_def
  set Z : Finset (Fin m) := Finset.univ.filter (fun i => (M *ᵥ x) i = 0) with hZ_def
  set W : Finset (Fin m) := Finset.univ.filter (fun i => (M *ᵥ x) i ≠ 0) with hW_def
  have hScard : S.card = hammingNorm x := rfl
  have hWcard : W.card = hammingNorm (M *ᵥ x) := rfl
  have hZW : Z.card + W.card = m := by
    have hdisj : Disjoint Z W := Finset.disjoint_filter.2 (fun _ _ h1 h2 => h2 h1)
    have hunion : Z ∪ W = Finset.univ := by
      ext i
      simp only [hZ_def, hW_def, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact em _
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hSZ : S.card ≤ Z.card := by omega
  have hSpos : 0 < S.card := by
    rw [hScard]
    exact hammingNorm_pos_iff.2 hx
  let eS : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  let eZ : Z ≃ Fin Z.card := Fintype.equivFinOfCardEq (Fintype.card_coe Z)
  let f : S → Fin m := fun s => (eZ.symm (Fin.castLE hSZ (eS s))).1
  have hf : Function.Injective f := by
    intro a b hab
    have h1 : eZ.symm (Fin.castLE hSZ (eS a)) = eZ.symm (Fin.castLE hSZ (eS b)) :=
      Subtype.ext hab
    have h2 : Fin.castLE hSZ (eS a) = Fin.castLE hSZ (eS b) := eZ.symm.injective h1
    exact eS.injective (Fin.castLE_injective hSZ h2)
  let g : S → Fin m := Subtype.val
  have hg : Function.Injective g := Subtype.val_injective
  let A : Matrix S S F := M.submatrix f g
  have hA : IsUnit A := hM.isUnit_submatrix hf hg
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).1 hA
  let v : S → F := fun j => x j.1
  have hv_zero : A *ᵥ v = 0 := by
    ext s
    simp only [Matrix.mulVec, dotProduct, A, Matrix.submatrix_apply, v, g, Pi.zero_apply]
    have hsum : ∑ j : S, M (f s) j.1 * x j.1 = ∑ j : Fin m, M (f s) j * x j := by
      rw [Finset.sum_coe_sort S (fun j => M (f s) j * x j)]
      rw [Finset.sum_subset (Finset.subset_univ S)]
      intro j _ hjS
      have hxj : x j = 0 := by
        simp only [hS_def, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hjS
        exact hjS
      rw [hxj, mul_zero]
    rw [hsum]
    have hfsZ : f s ∈ Z := (eZ.symm (Fin.castLE hSZ (eS s))).2
    simp only [hZ_def, Finset.mem_filter, Finset.mem_univ, true_and] at hfsZ
    exact hfsZ
  have hv_eq0 : v = 0 := by
    calc v = (1 : Matrix S S F) *ᵥ v := (Matrix.one_mulVec v).symm
      _ = (A⁻¹ * A) *ᵥ v := by rw [Matrix.nonsing_inv_mul A hAdet]
      _ = A⁻¹ *ᵥ (A *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = A⁻¹ *ᵥ 0 := by rw [hv_zero]
      _ = 0 := Matrix.mulVec_zero _
  obtain ⟨j₀, hj₀⟩ := Finset.card_pos.1 hSpos
  have hv0 : v ⟨j₀, hj₀⟩ = 0 := congrFun hv_eq0 ⟨j₀, hj₀⟩
  simp only [hS_def, Finset.mem_filter, Finset.mem_univ, true_and] at hj₀
  exact hj₀ hv0

/-- The systematic matrix `[I | Mᵀ]` associated to an `m × m` MDS matrix `M` generates an
MDS linear code in the sense of `TauCeti.IsMDS`
(`PaperLib.InformationTheory.Coding.SingletonBound`). -/
theorem mds_systematic_code_isMDS {m : ℕ} [NeZero m] {F : Type*} [Field F] [DecidableEq F]
    {M : Matrix (Fin m) (Fin m) F} (hM : IsMDSMatrix M) :
    TauCeti.IsMDS (Matrix.fromCols (1 : Matrix (Fin m) (Fin m) F) Mᵀ).generatedBy := by
  set G : Matrix (Fin m) (Fin m ⊕ Fin m) F :=
    Matrix.fromCols (1 : Matrix (Fin m) (Fin m) F) Mᵀ with hG_def
  have hvecMul : ∀ x : Fin m → F, x ᵥ* G = Sum.elim x (M *ᵥ x) := by
    intro x
    ext k
    cases k with
    | inl i =>
      simp [hG_def, Matrix.vecMul, dotProduct, Matrix.fromCols_apply_inl, Matrix.one_apply]
    | inr j =>
      simp [hG_def, Matrix.vecMul, dotProduct, Matrix.fromCols_apply_inr, Matrix.mulVec, mul_comm]
  have hinj : Function.Injective (fun x : Fin m → F => x ᵥ* G) := by
    intro x y hxy
    dsimp only at hxy
    rw [hvecMul, hvecMul] at hxy
    ext i
    exact congrFun hxy (Sum.inl i)
  have hC_ne : G.generatedBy ≠ ⊥ := by
    intro hbot
    let e0 : Fin m → F := Pi.single 0 1
    have hmem : e0 ᵥ* G ∈ G.generatedBy := (Matrix.mem_generatedBy_iff).2 ⟨e0, rfl⟩
    rw [hbot, Submodule.mem_bot, hvecMul] at hmem
    have h0 := congrFun hmem (Sum.inl 0)
    simp only [Sum.elim_inl, Pi.zero_apply, e0, Pi.single_eq_same] at h0
    exact one_ne_zero h0
  have hdim : Module.finrank F G.generatedBy = m := by
    rw [Matrix.generatedBy_def, LinearMap.finrank_range_of_inj hinj, Module.finrank_pi,
      Fintype.card_fin]
  rw [TauCeti.isMDS_iff_forall_ncard_support_gt hC_ne]
  intro c hc hcne
  obtain ⟨x, rfl⟩ := Matrix.mem_generatedBy_iff.1 hc
  have hx : x ≠ 0 := by
    intro hx0
    apply hcne
    simp [hx0]
  have hcard : Fintype.card (Fin m ⊕ Fin m) - Module.finrank F G.generatedBy = m := by
    rw [hdim, Fintype.card_sum, Fintype.card_fin]
    omega
  rw [hcard, ← TauCeti.hammingNorm_eq_ncard_support, hvecMul, TauCeti.hammingNorm_sumElim]
  have hbn := mds_branch_number hM hx
  omega

/-- Concrete `3 × 3` Cauchy matrix `M_{i,j} = (i - (j + 3))⁻¹` over `ZMod p`. -/
noncomputable def cauchyMDS3 (p : ℕ) : Matrix (Fin 3) (Fin 3) (ZMod p) :=
  Matrix.of fun i j => ((i.val : ZMod p) - ((j.val + 3 : ℕ) : ZMod p))⁻¹

private theorem cauchy_det2_ne_zero {F : Type*} [Field F] {x₀ x₁ y₀ y₁ : F}
    (hx : x₀ ≠ x₁) (hy : y₀ ≠ y₁)
    (h00 : x₀ ≠ y₀) (h01 : x₀ ≠ y₁) (h10 : x₁ ≠ y₀) (h11 : x₁ ≠ y₁) :
    (Matrix.of fun (i j : Fin 2) =>
      ((if i = 0 then x₀ else x₁) - (if j = 0 then y₀ else y₁))⁻¹).det ≠ 0 := by
  rw [Matrix.det_fin_two]
  have h1ne0 : (1 : Fin 2) ≠ 0 := by decide
  simp only [Matrix.of_apply, ↓reduceIte, h1ne0]
  have d00 : x₀ - y₀ ≠ 0 := sub_ne_zero.2 h00
  have d01 : x₀ - y₁ ≠ 0 := sub_ne_zero.2 h01
  have d10 : x₁ - y₀ ≠ 0 := sub_ne_zero.2 h10
  have d11 : x₁ - y₁ ≠ 0 := sub_ne_zero.2 h11
  have hnum : (x₁ - x₀) * (y₀ - y₁) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.2 hx.symm) (sub_ne_zero.2 hy)
  have hiden :
      (x₀ - y₀)⁻¹ * (x₁ - y₁)⁻¹ - (x₀ - y₁)⁻¹ * (x₁ - y₀)⁻¹ =
        ((x₁ - x₀) * (y₀ - y₁)) / ((x₀ - y₀) * (x₁ - y₁) * (x₀ - y₁) * (x₁ - y₀)) := by
    field_simp
    ring
  rw [hiden]
  exact div_ne_zero hnum (mul_ne_zero (mul_ne_zero (mul_ne_zero d00 d11) d01) d10)

private theorem cauchy_det3_ne_zero {F : Type*} [Field F] {x y : Fin 3 → F}
    (hx : Function.Injective x) (hy : Function.Injective y) (hxy : ∀ i j, x i ≠ y j) :
    (Matrix.of fun (i j : Fin 3) => (x i - y j)⁻¹).det ≠ 0 := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Fin.isValue]
  have d : ∀ i j : Fin 3, x i - y j ≠ 0 := fun i j => sub_ne_zero.2 (hxy i j)
  have hx01 : x 0 - x 1 ≠ 0 := sub_ne_zero.2 (fun h => by have := hx h; omega)
  have hx02 : x 0 - x 2 ≠ 0 := sub_ne_zero.2 (fun h => by have := hx h; omega)
  have hx12 : x 1 - x 2 ≠ 0 := sub_ne_zero.2 (fun h => by have := hx h; omega)
  have hy10 : y 1 - y 0 ≠ 0 := sub_ne_zero.2 (fun h => by have := hy h; omega)
  have hy20 : y 2 - y 0 ≠ 0 := sub_ne_zero.2 (fun h => by have := hy h; omega)
  have hy21 : y 2 - y 1 ≠ 0 := sub_ne_zero.2 (fun h => by have := hy h; omega)
  have hprod_d :
      (x 0 - y 0) * (x 0 - y 1) * (x 0 - y 2) *
      (x 1 - y 0) * (x 1 - y 1) * (x 1 - y 2) *
      (x 2 - y 0) * (x 2 - y 1) * (x 2 - y 2) ≠ 0 := by
    repeat apply mul_ne_zero
    all_goals exact d _ _
  have hnum :
      (x 0 - x 1) * (x 0 - x 2) * (x 1 - x 2) *
      (y 1 - y 0) * (y 2 - y 0) * (y 2 - y 1) ≠ 0 := by
    repeat apply mul_ne_zero
    · exact hx01
    · exact hx02
    · exact hx12
    · exact hy10
    · exact hy20
    · exact hy21
  have hiden :
      (x 0 - y 0)⁻¹ * (x 1 - y 1)⁻¹ * (x 2 - y 2)⁻¹ -
      (x 0 - y 0)⁻¹ * (x 1 - y 2)⁻¹ * (x 2 - y 1)⁻¹ -
      (x 0 - y 1)⁻¹ * (x 1 - y 0)⁻¹ * (x 2 - y 2)⁻¹ +
      (x 0 - y 1)⁻¹ * (x 1 - y 2)⁻¹ * (x 2 - y 0)⁻¹ +
      (x 0 - y 2)⁻¹ * (x 1 - y 0)⁻¹ * (x 2 - y 1)⁻¹ -
      (x 0 - y 2)⁻¹ * (x 1 - y 1)⁻¹ * (x 2 - y 0)⁻¹ =
      ((x 0 - x 1) * (x 0 - x 2) * (x 1 - x 2) *
        (y 1 - y 0) * (y 2 - y 0) * (y 2 - y 1)) /
      ((x 0 - y 0) * (x 0 - y 1) * (x 0 - y 2) *
        (x 1 - y 0) * (x 1 - y 1) * (x 1 - y 2) *
        (x 2 - y 0) * (x 2 - y 1) * (x 2 - y 2)) := by
    have h00 := d 0 0; have h01 := d 0 1; have h02 := d 0 2
    have h10 := d 1 0; have h11 := d 1 1; have h12 := d 1 2
    have h20 := d 2 0; have h21 := d 2 1; have h22 := d 2 2
    field_simp
    ring
  rw [hiden]
  exact div_ne_zero hnum hprod_d

/-- For every prime `p ≥ 6` (including BN254), `cauchyMDS3 p` is a superregular MDS matrix. -/
theorem cauchyMDS3_isMDSMatrix {p : ℕ} [Fact p.Prime] (hp : 6 ≤ p) :
    IsMDSMatrix (cauchyMDS3 p) := by
  let x : Fin 3 → ZMod p := fun i => (i.val : ZMod p)
  let y : Fin 3 → ZMod p := fun j => ((j.val + 3 : ℕ) : ZMod p)
  have hx : Function.Injective x := by
    intro i₁ i₂ h
    have h1 : i₁.val < p := lt_of_lt_of_le i₁.isLt (by omega)
    have h2 : i₂.val < p := lt_of_lt_of_le i₂.isLt (by omega)
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
    exact Fin.ext hv
  have hy : Function.Injective y := by
    intro j₁ j₂ h
    have h1 : j₁.val + 3 < p := by omega
    have h2 : j₂.val + 3 < p := by omega
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
    exact Fin.ext (by omega)
  have hxy : ∀ i j, x i ≠ y j := by
    intro i j h
    have h1 : i.val < p := lt_of_lt_of_le i.isLt (by omega)
    have h2 : j.val + 3 < p := by omega
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
    omega
  intro s f g hf hg
  have hs_le : s ≤ 3 := by
    have h := Fintype.card_le_of_injective f hf
    simpa [Fintype.card_fin] using h
  interval_cases s
  · simp
  · rw [isUnit_iff_ne_zero, Matrix.det_fin_one]
    exact inv_ne_zero (sub_ne_zero.2 (hxy (f 0) (g 0)))
  · rw [isUnit_iff_ne_zero]
    have hsub : (cauchyMDS3 p).submatrix f g =
        Matrix.of fun (i j : Fin 2) =>
          ((if i = 0 then x (f 0) else x (f 1)) - (if j = 0 then y (g 0) else y (g 1)))⁻¹ := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [hsub]
    exact cauchy_det2_ne_zero
      (fun h => by have := hf (hx h); omega)
      (fun h => by have := hg (hy h); omega)
      (hxy _ _) (hxy _ _) (hxy _ _) (hxy _ _)
  · rw [isUnit_iff_ne_zero]
    have hsub : (cauchyMDS3 p).submatrix f g =
        Matrix.of fun (i j : Fin 3) => (x (f i) - y (g j))⁻¹ := by
      ext i j; rfl
    rw [hsub]
    exact cauchy_det3_ne_zero (hx.comp hf) (hy.comp hg) (fun i j => hxy (f i) (g j))

/-! ### Quadratic Irreducibility Criterion and Round Composition Helper -/

/-- Over any field of characteristic different from `2`, a monic quadratic `t^2 + α t + β`
has no roots in `F` if and only if its discriminant `α^2 - 4 β` is not a square in `F`. -/
theorem quadratic_no_root_iff_not_isSquare_discriminant {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) (α β : F) :
    (∀ t : F, t ^ 2 + α * t + β ≠ 0) ↔ ¬ IsSquare (α ^ 2 - 4 * β) := by
  have h4 : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 * 2 := by norm_num
    rw [this]
    exact mul_ne_zero h2 h2
  constructor
  · intro hno ⟨r, hr⟩
    refine hno ((r - α) / 2) ?_
    have hmul : 4 * (((r - α) / 2) ^ 2 + α * ((r - α) / 2) + β) = 0 := by
      have hsq : 4 * (((r - α) / 2) ^ 2 + α * ((r - α) / 2) + β) =
          (2 * ((r - α) / 2) + α) ^ 2 - (α ^ 2 - 4 * β) := by ring
      rw [hsq, mul_div_cancel₀ _ h2, sub_add_cancel, hr, sq, sub_self]
    exact (mul_eq_zero.1 hmul).resolve_left h4
  · intro hnsq t ht
    refine hnsq ⟨2 * t + α, ?_⟩
    have hsq : (2 * t + α) * (2 * t + α) - (α ^ 2 - 4 * β) =
        4 * (t ^ 2 + α * t + β) := by ring
    rw [ht, mul_zero] at hsq
    exact (sub_eq_zero.1 hsq).symm

/-- Sequential composition of `r` permutations indexed by `Fin r`, applying round `0` first
and round `r - 1` last. -/
def composePermFin {α : Type*} : {r : ℕ} → (Fin r → Equiv.Perm α) → Equiv.Perm α
  | 0, _ => Equiv.refl α
  | _ + 1, f => (composePermFin (fun k => f k.castSucc)).trans (f (Fin.last _))

/-! ### Rescue-Prime Permutation (`Section 3`, `main.tex:178-204`) -/

/-- Parameter bundle for an `r`-round Rescue-Prime permutation over `ZMod p` with state size `m`
(`Section 3`, `main.tex:178-204`). -/
structure RescuePrimeParams (p m r : ℕ) [Fact p.Prime] where
  /-- Power-map exponent `d` with `0 < d` and `gcd(d, p - 1) = 1`. -/
  d : ℕ
  /-- Positivity of the power-map exponent. -/
  hd : 0 < d
  /-- Coprimality ensuring `x ↦ x ^ d` is bijective on `ZMod p`. -/
  hcop : d.Coprime (p - 1)
  /-- `m × m` superregular (MDS) diffusion matrix. -/
  mds : Matrix (Fin m) (Fin m) (ZMod p)
  /-- Superregularity (MDS) condition on `mds`. -/
  hmds : IsMDSMatrix mds
  /-- Round constants added after the forward S-box and MDS layer (step 2). -/
  roundConsts1 : Fin r → (Fin m → ZMod p)
  /-- Round constants added after the inverse S-box and MDS layer (step 4). -/
  roundConsts2 : Fin r → (Fin m → ZMod p)

/-- Coordinatewise forward S-box permutation `x ↦ (x_i ^ d)_i` on `Fin m → ZMod p`. -/
def rescuePrimeSboxPerm {p m d : ℕ} [Fact p.Prime] (hd : 0 < d) (hcop : d.Coprime (p - 1)) :
    Equiv.Perm (Fin m → ZMod p) :=
  Equiv.piCongrRight fun _ => powerMapPerm hd hcop

@[simp]
theorem rescuePrimeSboxPerm_apply {p m d : ℕ} [Fact p.Prime] (hd : 0 < d)
    (hcop : d.Coprime (p - 1)) (x : Fin m → ZMod p) (i : Fin m) :
    rescuePrimeSboxPerm hd hcop x i = x i ^ d := by
  simp [rescuePrimeSboxPerm]

@[simp]
theorem rescuePrimeSboxPerm_symm_apply {p m d : ℕ} [Fact p.Prime] (hd : 0 < d)
    (hcop : d.Coprime (p - 1)) (x : Fin m → ZMod p) (i : Fin m) :
    (rescuePrimeSboxPerm hd hcop).symm x i = x i ^ invExp p d := by
  simp [rescuePrimeSboxPerm]

/-- One round of `RescuePrime_π` (`main.tex:189-194`):
1. S-box `x_i ↦ x_i ^ d`,
2. MDS multiplication & constant addition `M *ᵥ · + c₁`,
3. Inverse S-box `x_i ↦ x_i ^ (1/d)`,
4. MDS multiplication & constant addition `M *ᵥ · + c₂`. -/
noncomputable def rescuePrimeRoundPerm {p m r : ℕ} [Fact p.Prime]
    (P : RescuePrimeParams p m r) (k : Fin r) : Equiv.Perm (Fin m → ZMod p) :=
  ((rescuePrimeSboxPerm P.hd P.hcop).trans (affineLayerPerm P.hmds (P.roundConsts1 k))).trans
    ((rescuePrimeSboxPerm P.hd P.hcop).symm.trans (affineLayerPerm P.hmds (P.roundConsts2 k)))

/-- Full `r`-round `RescuePrime_π` permutation (`main.tex:188-195`). -/
noncomputable def rescuePrimePerm {p m r : ℕ} [Fact p.Prime]
    (P : RescuePrimeParams p m r) : Equiv.Perm (Fin m → ZMod p) :=
  composePermFin (rescuePrimeRoundPerm P)

/-- Explicit 4-step evaluation formula for one Rescue-Prime round (`main.tex:189-194`). -/
theorem rescuePrimeRoundPerm_apply {p m r : ℕ} [Fact p.Prime]
    (P : RescuePrimeParams p m r) (k : Fin r) (x : Fin m → ZMod p) :
    rescuePrimeRoundPerm P k x =
      P.mds *ᵥ (fun i => (P.mds *ᵥ (fun j => x j ^ P.d) + P.roundConsts1 k) i ^ invExp p P.d) +
        P.roundConsts2 k := by
  have hs1 : rescuePrimeSboxPerm P.hd P.hcop x = fun j => x j ^ P.d :=
    funext (rescuePrimeSboxPerm_apply P.hd P.hcop x)
  have hs2 : ∀ y : Fin m → ZMod p,
      (rescuePrimeSboxPerm P.hd P.hcop).symm y = fun i => y i ^ invExp p P.d :=
    fun y => funext (rescuePrimeSboxPerm_symm_apply P.hd P.hcop y)
  simp only [rescuePrimeRoundPerm, Equiv.trans_apply, affineLayerPerm_apply, hs1, hs2]

/-- Low-degree equivalence for Rescue-Prime's inverse S-box layer (`main.tex:136, 192`). -/
theorem rescuePrime_invSbox_zk_iff {p m d : ℕ} [Fact p.Prime]
    (hd : 0 < d) (hcop : d.Coprime (p - 1)) (x y : Fin m → ZMod p) :
    y = (rescuePrimeSboxPerm hd hcop).symm x ↔ ∀ i, y i ^ d = x i := by
  constructor
  · rintro rfl i
    rw [rescuePrimeSboxPerm_symm_apply]
    exact pow_invExp_pow hd hcop (x i)
  · intro h
    ext i
    rw [rescuePrimeSboxPerm_symm_apply]
    exact (lowDegreeEquiv_iff hd hcop (x i) (y i)).2 (h i)

/-- Implementing Rescue-Prime's forward and inverse S-boxes with repaired Algorithm 1
(`squareAndMultiply`) produces the exact algebraic round output (`main.tex:389`). -/
theorem rescuePrimeRound_eq_squareAndMultiply {p m r : ℕ} [Fact p.Prime]
    (P : RescuePrimeParams p m r) (k : Fin r) (x : Fin m → ZMod p) :
    rescuePrimeRoundPerm P k x =
      P.mds *ᵥ (fun i =>
        squareAndMultiply
          ((P.mds *ᵥ (fun j => squareAndMultiply (x j) P.d) + P.roundConsts1 k) i)
          (invExp p P.d)) +
        P.roundConsts2 k := by
  simp only [rescuePrimeRoundPerm_apply, squareAndMultiply_eq_pow]

/-- Non-degenerate witness for `RescuePrimeParams` at the paper's state size `m = 3` and
`r = 14` rounds (`main.tex:382`) over `ZMod 11` with `d = 3` and a Cauchy MDS matrix. -/
theorem rescuePrime_witness :
    ∃ (hp : Fact (Nat.Prime 11)) (P : @RescuePrimeParams 11 3 14 hp),
      P.d = 3 ∧ Function.Bijective (rescuePrimePerm P) := by
  have hp : Fact (Nat.Prime 11) := ⟨by decide⟩
  let P : @RescuePrimeParams 11 3 14 hp :=
    { d := 3
      hd := by decide
      hcop := by decide
      mds := cauchyMDS3 11
      hmds := cauchyMDS3_isMDSMatrix (by decide)
      roundConsts1 := fun k i => ((k.val + i.val + 1 : ℕ) : ZMod 11)
      roundConsts2 := fun k i => ((2 * k.val + i.val + 1 : ℕ) : ZMod 11) }
  exact ⟨hp, P, rfl, (rescuePrimePerm P).bijective⟩

/-! ### Griffin Permutation & Formalization Note 3 (`Section 3`, `main.tex:206-233`) -/

/-- Literal nonlinear layer `S` written in `main.tex:220-228`, where the `otherwise` branch
(`i ≥ 3`) evaluates `G(x_{i-1}, y_0, y_1)` without referencing `x_i`. -/
def griffinNonlinearLiteral (p m d : ℕ)
    (G : ZMod p → ZMod p → ZMod p → ZMod p) (x : Fin m → ZMod p) : Fin m → ZMod p :=
  fun i =>
    if h0 : i.val = 0 then x i ^ invExp p d
    else if h1 : i.val = 1 then x i ^ d
    else if h2 : i.val = 2 then
      G (x i) (x ⟨0, by omega⟩ ^ invExp p d) (x ⟨1, by omega⟩ ^ d)
    else
      G (x ⟨i.val - 1, by omega⟩) (x ⟨0, by omega⟩ ^ invExp p d) (x ⟨1, by omega⟩ ^ d)

/-- **Counterexample 3 (`main.tex:226`)**: for every prime `p`, every state size `m ≥ 4`,
every exponent `d`, and every function `G`, the literal nonlinear layer in `main.tex:220-228`
is not injective (the last coordinate `x_{m-1}` never appears in the output), and therefore
cannot define a permutation on `(ZMod p)^m`. -/
theorem griffinNonlinearLiteral_not_injective {p m : ℕ} [Fact p.Prime] (hm : 4 ≤ m) (d : ℕ)
    (G : ZMod p → ZMod p → ZMod p → ZMod p) :
    ¬ Function.Injective (griffinNonlinearLiteral p m d G) := by
  intro hinj
  let lastIdx : Fin m := ⟨m - 1, by omega⟩
  let x₀ : Fin m → ZMod p := 0
  let x₁ : Fin m → ZMod p := Pi.single lastIdx 1
  have hne : x₀ ≠ x₁ := by
    intro heq
    have hval := congrFun heq lastIdx
    simp only [x₀, x₁, Pi.zero_apply, Pi.single_eq_same] at hval
    exact zero_ne_one hval
  have heq_out : griffinNonlinearLiteral p m d G x₀ = griffinNonlinearLiteral p m d G x₁ := by
    ext i
    unfold griffinNonlinearLiteral
    have hne0 : (⟨0, by omega⟩ : Fin m) ≠ lastIdx := by
      intro h; have := congrArg Fin.val h; dsimp [lastIdx] at this; omega
    have hne1 : (⟨1, by omega⟩ : Fin m) ≠ lastIdx := by
      intro h; have := congrArg Fin.val h; dsimp [lastIdx] at this; omega
    split_ifs with h0 h1 h2
    · have hi : i ≠ lastIdx := by
        intro h; have := congrArg Fin.val h; dsimp [lastIdx] at this; omega
      simp [x₀, x₁, Pi.single_eq_of_ne hi]
    · have hi : i ≠ lastIdx := by
        intro h; have := congrArg Fin.val h; dsimp [lastIdx] at this; omega
      simp [x₀, x₁, Pi.single_eq_of_ne hi]
    · have hi : i ≠ lastIdx := by
        intro h; have := congrArg Fin.val h; dsimp [lastIdx] at this; omega
      simp [x₀, x₁, Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hne0, Pi.single_eq_of_ne hne1]
    · have hiprev : (⟨i.val - 1, by omega⟩ : Fin m) ≠ lastIdx := by
        intro h; have := congrArg Fin.val h; dsimp [lastIdx] at this; omega
      simp [x₀, x₁, Pi.single_eq_of_ne hiprev, Pi.single_eq_of_ne hne0, Pi.single_eq_of_ne hne1]
  exact hne (hinj heq_out)

/-- Horst-Griffin nonlinear layer `S` for general state size `m`: agrees verbatim with
`main.tex:220-225` at `m = 3` (`y_2 = x_2 * (L_2(y_0, y_1)^2 + α_2 L_2(y_0, y_1) + β_2)`) and
repairs `main.tex:226` for `i ≥ 3` by multiplying `x_i` by the irreducible quadratic factor
evaluated at `L_i(y_0, y_1, x_{i-1})` (Grassi et al., CRYPTO 2023). -/
def griffinNonlinear {p m : ℕ} (d : ℕ)
    (lin : Fin m → ZMod p → ZMod p → ZMod p → ZMod p)
    (α β : Fin m → ZMod p) (x : Fin m → ZMod p) : Fin m → ZMod p :=
  fun i =>
    if h0 : i.val = 0 then x i ^ invExp p d
    else if h1 : i.val = 1 then x i ^ d
    else if h2 : i.val = 2 then
      x i * ((lin i (x ⟨0, by omega⟩ ^ invExp p d) (x ⟨1, by omega⟩ ^ d) 0) ^ 2 +
        α i * lin i (x ⟨0, by omega⟩ ^ invExp p d) (x ⟨1, by omega⟩ ^ d) 0 + β i)
    else
      x i * ((lin i (x ⟨0, by omega⟩ ^ invExp p d) (x ⟨1, by omega⟩ ^ d)
          (x ⟨i.val - 1, by omega⟩)) ^ 2 +
        α i * lin i (x ⟨0, by omega⟩ ^ invExp p d) (x ⟨1, by omega⟩ ^ d)
          (x ⟨i.val - 1, by omega⟩) + β i)

/-- Sequential inverse of `griffinNonlinear`, recovering `x_0, x_1, x_2, ..., x_{m-1}` in
increasing coordinate order. -/
noncomputable def griffinNonlinearInvAt {p m : ℕ} (d : ℕ)
    (lin : Fin m → ZMod p → ZMod p → ZMod p → ZMod p)
    (α β : Fin m → ZMod p) (y : Fin m → ZMod p) (i : Fin m) : ZMod p :=
  if h0 : i.val = 0 then y i ^ d
  else if h1 : i.val = 1 then y i ^ invExp p d
  else if h2 : i.val = 2 then
    y i * ((lin i (y ⟨0, by omega⟩) (y ⟨1, by omega⟩) 0) ^ 2 +
      α i * lin i (y ⟨0, by omega⟩) (y ⟨1, by omega⟩) 0 + β i)⁻¹
  else
    y i * ((lin i (y ⟨0, by omega⟩) (y ⟨1, by omega⟩)
        (griffinNonlinearInvAt d lin α β y ⟨i.val - 1, by omega⟩)) ^ 2 +
      α i * lin i (y ⟨0, by omega⟩) (y ⟨1, by omega⟩)
        (griffinNonlinearInvAt d lin α β y ⟨i.val - 1, by omega⟩) + β i)⁻¹
termination_by i.val
decreasing_by omega

/-- Left inverse proof for `griffinNonlinearInvAt`. -/
theorem griffinNonlinearInvAt_left {p m d : ℕ} [Fact p.Prime] (hd : 0 < d)
    (hcop : d.Coprime (p - 1)) (lin : Fin m → ZMod p → ZMod p → ZMod p → ZMod p)
    (α β : Fin m → ZMod p)
    (hq : ∀ i : Fin m, 2 ≤ i.val → ∀ t : ZMod p, t ^ 2 + α i * t + β i ≠ 0)
    (x : Fin m → ZMod p) (i : Fin m) :
    griffinNonlinearInvAt d lin α β (griffinNonlinear d lin α β x) i = x i := by
  induction hn : i.val using Nat.strongRecOn generalizing i with
  | ind k ih =>
    rw [griffinNonlinearInvAt]
    split_ifs with h0 h1 h2
    · simp only [griffinNonlinear, h0, ↓reduceDIte]
      exact pow_invExp_pow hd hcop (x i)
    · simp only [griffinNonlinear, h1, Nat.one_ne_zero, ↓reduceDIte]
      exact pow_pow_invExp hd hcop (x i)
    · have hi2 : 2 ≤ i.val := by omega
      have h0eq : griffinNonlinear d lin α β x ⟨0, by omega⟩ = x ⟨0, by omega⟩ ^ invExp p d := by
        simp [griffinNonlinear]
      have h1eq : griffinNonlinear d lin α β x ⟨1, by omega⟩ = x ⟨1, by omega⟩ ^ d := by
        simp [griffinNonlinear]
      have hieq : griffinNonlinear d lin α β x i =
          x i * ((lin i (x ⟨0, by omega⟩ ^ invExp p d) (x ⟨1, by omega⟩ ^ d) 0) ^ 2 +
            α i * lin i (x ⟨0, by omega⟩ ^ invExp p d) (x ⟨1, by omega⟩ ^ d) 0 + β i) := by
        unfold griffinNonlinear
        rw [dite_eq_right h0, dite_eq_right h1, dite_eq_left h2]
      rw [h0eq, h1eq, hieq, mul_assoc, mul_inv_cancel₀ (hq i hi2 _), mul_one]
    · have hi2 : 2 ≤ i.val := by omega
      have h0eq : griffinNonlinear d lin α β x ⟨0, by omega⟩ = x ⟨0, by omega⟩ ^ invExp p d := by
        simp [griffinNonlinear]
      have h1eq : griffinNonlinear d lin α β x ⟨1, by omega⟩ = x ⟨1, by omega⟩ ^ d := by
        simp [griffinNonlinear]
      have hprev : griffinNonlinearInvAt d lin α β (griffinNonlinear d lin α β x)
          ⟨i.val - 1, by omega⟩ = x ⟨i.val - 1, by omega⟩ :=
        ih (i.val - 1) (by omega) ⟨i.val - 1, by omega⟩ rfl
      have hieq : griffinNonlinear d lin α β x i =
          x i * ((lin i (x ⟨0, by omega⟩ ^ invExp p d) (x ⟨1, by omega⟩ ^ d)
              (x ⟨i.val - 1, by omega⟩)) ^ 2 +
            α i * lin i (x ⟨0, by omega⟩ ^ invExp p d) (x ⟨1, by omega⟩ ^ d)
              (x ⟨i.val - 1, by omega⟩) + β i) := by
        unfold griffinNonlinear
        rw [dite_eq_right h0, dite_eq_right h1, dite_eq_right h2]
      rw [h0eq, h1eq, hprev, hieq, mul_assoc, mul_inv_cancel₀ (hq i hi2 _), mul_one]

/-- Right inverse proof for `griffinNonlinearInvAt`. -/
theorem griffinNonlinearInvAt_right {p m d : ℕ} [Fact p.Prime] (hd : 0 < d)
    (hcop : d.Coprime (p - 1)) (lin : Fin m → ZMod p → ZMod p → ZMod p → ZMod p)
    (α β : Fin m → ZMod p)
    (hq : ∀ i : Fin m, 2 ≤ i.val → ∀ t : ZMod p, t ^ 2 + α i * t + β i ≠ 0)
    (y : Fin m → ZMod p) (i : Fin m) :
    griffinNonlinear d lin α β (griffinNonlinearInvAt d lin α β y) i = y i := by
  simp only [griffinNonlinear]
  split_ifs with h0 h1 h2
  · rw [griffinNonlinearInvAt, dite_eq_left h0]
    exact pow_pow_invExp hd hcop (y i)
  · rw [griffinNonlinearInvAt, dite_eq_right h0, dite_eq_left h1]
    exact pow_invExp_pow hd hcop (y i)
  · have hi2 : 2 ≤ i.val := by omega
    have h0eq : griffinNonlinearInvAt d lin α β y ⟨0, by omega⟩ ^ invExp p d =
        y ⟨0, by omega⟩ := by
      rw [griffinNonlinearInvAt]
      simp only [↓reduceDIte]
      exact pow_pow_invExp hd hcop _
    have h1eq : griffinNonlinearInvAt d lin α β y ⟨1, by omega⟩ ^ d =
        y ⟨1, by omega⟩ := by
      rw [griffinNonlinearInvAt]
      simp only [Nat.one_ne_zero, ↓reduceDIte]
      exact pow_invExp_pow hd hcop _
    conv_lhs => rw [griffinNonlinearInvAt, dite_eq_right h0, dite_eq_right h1, dite_eq_left h2]
    rw [h0eq, h1eq, mul_assoc, inv_mul_cancel₀ (hq i hi2 _), mul_one]
  · have hi2 : 2 ≤ i.val := by omega
    have h0eq : griffinNonlinearInvAt d lin α β y ⟨0, by omega⟩ ^ invExp p d =
        y ⟨0, by omega⟩ := by
      rw [griffinNonlinearInvAt]
      simp only [↓reduceDIte]
      exact pow_pow_invExp hd hcop _
    have h1eq : griffinNonlinearInvAt d lin α β y ⟨1, by omega⟩ ^ d =
        y ⟨1, by omega⟩ := by
      rw [griffinNonlinearInvAt]
      simp only [Nat.one_ne_zero, ↓reduceDIte]
      exact pow_invExp_pow hd hcop _
    conv_lhs => rw [griffinNonlinearInvAt, dite_eq_right h0, dite_eq_right h1, dite_eq_right h2]
    rw [h0eq, h1eq, mul_assoc, inv_mul_cancel₀ (hq i hi2 _), mul_one]

/-- The Horst-Griffin nonlinear layer as an explicit bijection on `Fin m → ZMod p`. -/
noncomputable def griffinNonlinearPerm {p m d : ℕ} [Fact p.Prime] (hd : 0 < d)
    (hcop : d.Coprime (p - 1)) (lin : Fin m → ZMod p → ZMod p → ZMod p → ZMod p)
    (α β : Fin m → ZMod p)
    (hq : ∀ i : Fin m, 2 ≤ i.val → ∀ t : ZMod p, t ^ 2 + α i * t + β i ≠ 0) :
    Equiv.Perm (Fin m → ZMod p) where
  toFun := griffinNonlinear d lin α β
  invFun := griffinNonlinearInvAt d lin α β
  left_inv x := funext (griffinNonlinearInvAt_left hd hcop lin α β hq x)
  right_inv y := funext (griffinNonlinearInvAt_right hd hcop lin α β hq y)

/-- Sharpness of the no-root condition for Griffin's nonlinear layer at `m = 3`: if
`t^2 + α_2 t + β_2 = 0` for `t = lin 2 (x_0^{1/d}) (x_1^d) 0`, then `griffinNonlinear` is not
injective. -/
theorem griffinNonlinear_not_injective_of_root {p d : ℕ} [Fact p.Prime]
    (lin : Fin 3 → ZMod p → ZMod p → ZMod p → ZMod p) (α β : Fin 3 → ZMod p)
    {x₀ x₁ : ZMod p}
    (hroot : (lin 2 (x₀ ^ invExp p d) (x₁ ^ d) 0) ^ 2 +
      α 2 * lin 2 (x₀ ^ invExp p d) (x₁ ^ d) 0 + β 2 = 0) :
    ¬ Function.Injective (griffinNonlinear d lin α β) := by
  intro hinj
  let u : Fin 3 → ZMod p := ![x₀, x₁, 0]
  let v : Fin 3 → ZMod p := ![x₀, x₁, 1]
  have hne : u ≠ v := by
    intro h
    have h2 : u 2 = v 2 := congrFun h 2
    simp only [u, v, Matrix.cons_val] at h2
    exact zero_ne_one h2
  have heq : griffinNonlinear d lin α β u = griffinNonlinear d lin α β v := by
    ext i
    fin_cases i
    · simp [griffinNonlinear, u, v]
    · simp [griffinNonlinear, u, v]
    · simp [griffinNonlinear, u, v, hroot]
  exact hne (hinj heq)

/-- Parameter bundle for an `r`-round Griffin permutation over `ZMod p` with state size `m`
(`Section 3`, `main.tex:206-233`). -/
structure GriffinParams (p m r : ℕ) [Fact p.Prime] where
  /-- Power-map exponent `d` with `0 < d` and `gcd(d, p - 1) = 1`. -/
  d : ℕ
  /-- Positivity of `d`. -/
  hd : 0 < d
  /-- Coprimality ensuring `x ↦ x ^ d` is bijective on `ZMod p`. -/
  hcop : d.Coprime (p - 1)
  /-- Linear combination `L_i(y_0, y_1, x_{i-1})` feeding the Horst quadratic factor. -/
  lin : Fin m → ZMod p → ZMod p → ZMod p → ZMod p
  /-- Linear coefficients `α_i` of the Horst quadratic `z^2 + α_i z + β_i`. -/
  α : Fin m → ZMod p
  /-- Constant coefficients `β_i` of the Horst quadratic `z^2 + α_i z + β_i`. -/
  β : Fin m → ZMod p
  /-- Irreducibility (no roots in `ZMod p`) of every Horst quadratic for `i ≥ 2`. -/
  hq : ∀ i : Fin m, 2 ≤ i.val → ∀ t : ZMod p, t ^ 2 + α i * t + β i ≠ 0
  /-- `m × m` superregular (MDS) diffusion matrix. -/
  mds : Matrix (Fin m) (Fin m) (ZMod p)
  /-- Superregularity (MDS) condition on `mds`. -/
  hmds : IsMDSMatrix mds
  /-- Round constants added in the linear layer of each round. -/
  roundConsts : Fin r → (Fin m → ZMod p)

/-- One round of `Griffin_π`: nonlinear layer followed by MDS linear layer and round constants
(`main.tex:218-231`). -/
noncomputable def griffinRoundPerm {p m r : ℕ} [Fact p.Prime]
    (P : GriffinParams p m r) (k : Fin r) : Equiv.Perm (Fin m → ZMod p) :=
  (griffinNonlinearPerm P.hd P.hcop P.lin P.α P.β P.hq).trans
    (affineLayerPerm P.hmds (P.roundConsts k))

/-- Full `r`-round `Griffin_π` permutation, including the extra initial MDS multiplication
before round 0 (`main.tex:232`). -/
noncomputable def griffinPerm {p m r : ℕ} [Fact p.Prime]
    (P : GriffinParams p m r) : Equiv.Perm (Fin m → ZMod p) :=
  (affineLayerPerm P.hmds 0).trans (composePermFin (griffinRoundPerm P))

private theorem zmod11_sq_add_one_ne_zero : ∀ t : ZMod 11, t ^ 2 + 0 * t + 1 ≠ 0 := by
  decide

/-- Non-degenerate witness for `GriffinParams` at `m = 3`, `r = 14` (`main.tex:382`) over
`ZMod 11` with `d = 3`, irreducible quadratic `t^2 + 1`, and a Cauchy MDS matrix. -/
theorem griffin_witness :
    ∃ (hp : Fact (Nat.Prime 11)) (P : @GriffinParams 11 3 14 hp),
      P.d = 3 ∧ Function.Bijective (griffinPerm P) := by
  have hp : Fact (Nat.Prime 11) := ⟨by decide⟩
  let P : @GriffinParams 11 3 14 hp :=
    { d := 3
      hd := by decide
      hcop := by decide
      lin := fun _ y0 y1 _ => y0 + y1
      α := fun _ => 0
      β := fun _ => 1
      hq := fun _ _ => zmod11_sq_add_one_ne_zero
      mds := cauchyMDS3 11
      hmds := cauchyMDS3_isMDSMatrix (by decide)
      roundConsts := fun k i => ((k.val + i.val + 1 : ℕ) : ZMod 11) }
  exact ⟨hp, P, rfl, (griffinPerm P).bijective⟩

/-! ### Reinforced Concrete Permutation (`Section 3`, `main.tex:249-278`) -/

/-- Reinforced Concrete's `Bricks` non-linear layer on `(ZMod p)^3` (`main.tex:264-268`):
`Bricks(x_0, x_1, x_2) = (x_0^d, x_1 (x_0^2 + α_1 x_0 + β_1), x_2 (x_1^2 + α_2 x_1 + β_2))`. -/
def rcBricks {p : ℕ} (d : ℕ) (α₁ β₁ α₂ β₂ : ZMod p) (x : Fin 3 → ZMod p) : Fin 3 → ZMod p :=
  ![x 0 ^ d, x 1 * (x 0 ^ 2 + α₁ * x 0 + β₁), x 2 * (x 1 ^ 2 + α₂ * x 1 + β₂)]

/-- Explicit inverse of `rcBricks` when `gcd(d, p - 1) = 1` and both quadratics have no roots
in `ZMod p`. -/
noncomputable def rcBricksInv {p : ℕ} (d : ℕ) (α₁ β₁ α₂ β₂ : ZMod p)
    (y : Fin 3 → ZMod p) : Fin 3 → ZMod p :=
  let x₀ := y 0 ^ invExp p d
  let x₁ := y 1 * (x₀ ^ 2 + α₁ * x₀ + β₁)⁻¹
  let x₂ := y 2 * (x₁ ^ 2 + α₂ * x₁ + β₂)⁻¹
  ![x₀, x₁, x₂]

/-- `Bricks` as an explicit permutation on `(ZMod p)^3`. -/
noncomputable def rcBricksPerm {p d : ℕ} [Fact p.Prime] (hd : 0 < d) (hcop : d.Coprime (p - 1))
    {α₁ β₁ α₂ β₂ : ZMod p}
    (hq₁ : ∀ t : ZMod p, t ^ 2 + α₁ * t + β₁ ≠ 0)
    (hq₂ : ∀ t : ZMod p, t ^ 2 + α₂ * t + β₂ ≠ 0) :
    Equiv.Perm (Fin 3 → ZMod p) where
  toFun := rcBricks d α₁ β₁ α₂ β₂
  invFun := rcBricksInv d α₁ β₁ α₂ β₂
  left_inv x := by
    ext i
    have hx0 : (x 0 ^ d) ^ invExp p d = x 0 := pow_pow_invExp hd hcop (x 0)
    have hx1 : x 1 * (x 0 ^ 2 + α₁ * x 0 + β₁) * (x 0 ^ 2 + α₁ * x 0 + β₁)⁻¹ = x 1 := by
      rw [mul_assoc, mul_inv_cancel₀ (hq₁ (x 0)), mul_one]
    have hx2 : x 2 * (x 1 ^ 2 + α₂ * x 1 + β₂) * (x 1 ^ 2 + α₂ * x 1 + β₂)⁻¹ = x 2 := by
      rw [mul_assoc, mul_inv_cancel₀ (hq₂ (x 1)), mul_one]
    fin_cases i
    · simpa [rcBricks, rcBricksInv] using hx0
    · simpa [rcBricks, rcBricksInv, hx0] using hx1
    · simpa [rcBricks, rcBricksInv, hx0, hx1] using hx2
  right_inv y := by
    ext i
    set x₀ := y 0 ^ invExp p d
    set x₁ := y 1 * (x₀ ^ 2 + α₁ * x₀ + β₁)⁻¹
    have hy0 : x₀ ^ d = y 0 := pow_invExp_pow hd hcop (y 0)
    have hy1 : x₁ * (x₀ ^ 2 + α₁ * x₀ + β₁) = y 1 := by
      simp only [x₁, mul_assoc, inv_mul_cancel₀ (hq₁ x₀), mul_one]
    have hy2 : y 2 * (x₁ ^ 2 + α₂ * x₁ + β₂)⁻¹ * (x₁ ^ 2 + α₂ * x₁ + β₂) = y 2 := by
      rw [mul_assoc, inv_mul_cancel₀ (hq₂ x₁), mul_one]
    fin_cases i
    · simpa [rcBricks, rcBricksInv, x₀] using hy0
    · simpa [rcBricks, rcBricksInv, x₀, x₁] using hy1
    · simpa [rcBricks, rcBricksInv, x₀, x₁] using hy2

/-- **Exact bijectivity characterization of Reinforced Concrete's `Bricks`** (`main.tex:263-268`):
for any prime `p` and `0 < d`, `rcBricks d α₁ β₁ α₂ β₂` is a bijection on `(ZMod p)^3` if and
only if `d` is coprime to `p - 1` and neither quadratic `t^2 + α₁ t + β₁` nor
`t^2 + α₂ t + β₂` has a root in `ZMod p`. -/
theorem rcBricks_bijective_iff {p d : ℕ} [Fact p.Prime] (hd : 0 < d) (α₁ β₁ α₂ β₂ : ZMod p) :
    Function.Bijective (rcBricks d α₁ β₁ α₂ β₂) ↔
      d.Coprime (p - 1) ∧
        (∀ t : ZMod p, t ^ 2 + α₁ * t + β₁ ≠ 0) ∧
        (∀ t : ZMod p, t ^ 2 + α₂ * t + β₂ ≠ 0) := by
  constructor
  · intro hbij
    refine ⟨?_, ?_, ?_⟩
    · rw [← bijective_pow_iff (p := p) hd]
      refine Finite.injective_iff_bijective.1 ?_
      intro a b hab
      have hvec : rcBricks d α₁ β₁ α₂ β₂ ![a, 0, 0] = rcBricks d α₁ β₁ α₂ β₂ ![b, 0, 0] := by
        ext i; fin_cases i <;> simp [rcBricks, hab]
      have h0 := congrFun (hbij.1 hvec) 0
      simpa using h0
    · intro t ht
      have hvec : rcBricks d α₁ β₁ α₂ β₂ ![t, 0, 0] = rcBricks d α₁ β₁ α₂ β₂ ![t, 1, 0] := by
        ext i; fin_cases i <;> simp [rcBricks, ht]
      have h1 := congrFun (hbij.1 hvec) 1
      simp only [Fin.isValue, Matrix.cons_val_one] at h1
      exact zero_ne_one h1
    · intro t ht
      have hvec : rcBricks d α₁ β₁ α₂ β₂ ![0, t, 0] = rcBricks d α₁ β₁ α₂ β₂ ![0, t, 1] := by
        ext i; fin_cases i <;> simp [rcBricks, ht]
      have h2 := congrFun (hbij.1 hvec) 2
      simp only [Fin.isValue, Matrix.cons_val_two] at h2
      exact zero_ne_one h2
  · rintro ⟨hcop, hq₁, hq₂⟩
    exact (rcBricksPerm hd hcop hq₁ hq₂).bijective

/-- Integer-level `Comp ∘ Sbox ∘ Decomp` underlying Reinforced Concrete's `Bar` layer
(`main.tex:273-275`). -/
def rcBarRaw {n : ℕ} (s : Fin n → ℕ) (hs : ∀ i, 0 < s i)
    (sbox : (i : Fin n) → Equiv.Perm (Fin (s i))) (x : ℕ) : ℕ :=
  rcComp s (fun i => (sbox i ⟨rcDecomp s x i, rcDecomp_lt s hs x i⟩).val)

/-- `rcBarRaw` is injective on `[0, ∏ i, s i)`. -/
theorem rcBarRaw_injective_on_lt {n : ℕ} (s : Fin n → ℕ) (hs : ∀ i, 0 < s i)
    (sbox : (i : Fin n) → Equiv.Perm (Fin (s i))) {x y : ℕ}
    (hx : x < ∏ i, s i) (hy : y < ∏ i, s i)
    (heq : rcBarRaw s hs sbox x = rcBarRaw s hs sbox y) : x = y := by
  have hdec := congrArg (rcDecomp s) heq
  unfold rcBarRaw at hdec
  rw [rcDecomp_rcComp s _ (fun i => (sbox i _).isLt),
    rcDecomp_rcComp s _ (fun i => (sbox i _).isLt)] at hdec
  have hdig : rcDecomp s x = rcDecomp s y := by
    ext i
    have hi : (sbox i ⟨rcDecomp s x i, rcDecomp_lt s hs x i⟩).val =
        (sbox i ⟨rcDecomp s y i, rcDecomp_lt s hs y i⟩).val := congrFun hdec i
    have hinj := (sbox i).injective (Fin.ext hi)
    exact congrArg Fin.val hinj
  rw [← rcComp_rcDecomp s hs hx, ← rcComp_rcDecomp s hs hy, hdig]

/-- Reinforced Concrete's `Bar` function on `ZMod p` (`main.tex:273-275`). -/
def rcBar {p n : ℕ} (s : Fin n → ℕ) (hs : ∀ i, 0 < s i)
    (sbox : (i : Fin n) → Equiv.Perm (Fin (s i))) (x : ZMod p) : ZMod p :=
  (rcBarRaw s hs sbox x.val : ZMod p)

/-- Whenever `p ≤ ∏ i, s i` and `rcBarRaw` preserves `[0, p)`, `rcBar` is a bijection on
`ZMod p`. -/
theorem rcBar_bijective {p n : ℕ} [Fact p.Prime] (s : Fin n → ℕ) (hs : ∀ i, 0 < s i)
    (sbox : (i : Fin n) → Equiv.Perm (Fin (s i)))
    (hprod : p ≤ ∏ i, s i) (hrange : ∀ x < p, rcBarRaw s hs sbox x < p) :
    Function.Bijective (rcBar (p := p) s hs sbox) := by
  refine Finite.injective_iff_bijective.1 ?_
  intro x y hxy
  have hx : x.val < p := x.val_lt
  have hy : y.val < p := y.val_lt
  have hval := congrArg ZMod.val hxy
  simp only [rcBar] at hval
  rw [ZMod.val_natCast_of_lt (hrange x.val hx), ZMod.val_natCast_of_lt (hrange y.val hy)] at hval
  have heq := rcBarRaw_injective_on_lt s hs sbox (lt_of_lt_of_le hx hprod)
    (lt_of_lt_of_le hy hprod) hval
  exact ZMod.val_injective p heq

/-- `Bar` packaged as an `Equiv.Perm (ZMod p)`. -/
noncomputable def rcBarPerm {p n : ℕ} [Fact p.Prime] (s : Fin n → ℕ) (hs : ∀ i, 0 < s i)
    (sbox : (i : Fin n) → Equiv.Perm (Fin (s i)))
    (hprod : p ≤ ∏ i, s i) (hrange : ∀ x < p, rcBarRaw s hs sbox x < p) :
    Equiv.Perm (ZMod p) :=
  Equiv.ofBijective (rcBar s hs sbox) (rcBar_bijective s hs sbox hprod hrange)

/-- Coordinatewise `Bars(x_0, x_1, x_2) = (Bar(x_0), Bar(x_1), Bar(x_2))` permutation on
`(ZMod p)^3` (`main.tex:270-272`). -/
noncomputable def rcBarsPerm {p n : ℕ} [Fact p.Prime] (s : Fin n → ℕ) (hs : ∀ i, 0 < s i)
    (sbox : (i : Fin n) → Equiv.Perm (Fin (s i)))
    (hprod : p ≤ ∏ i, s i) (hrange : ∀ x < p, rcBarRaw s hs sbox x < p) :
    Equiv.Perm (Fin 3 → ZMod p) :=
  Equiv.piCongrRight fun _ => rcBarPerm s hs sbox hprod hrange

/-- Parameter bundle for the 7-round Reinforced Concrete permutation `RC_π` on `(ZMod p)^3`
(`Section 3`, `main.tex:249-278`). -/
structure ReinforcedConcreteParams (p : ℕ) [Fact p.Prime] where
  /-- Degree-`d` power map exponent in `Bricks` (`d = 5` for BN254). -/
  d : ℕ
  /-- Positivity of `d`. -/
  hd : 0 < d
  /-- Coprimality ensuring `x ↦ x ^ d` is bijective on `ZMod p`. -/
  hcop : d.Coprime (p - 1)
  /-- First quadratic linear coefficient `α₁`. -/
  α₁ : ZMod p
  /-- First quadratic constant coefficient `β₁`. -/
  β₁ : ZMod p
  /-- Second quadratic linear coefficient `α₂`. -/
  α₂ : ZMod p
  /-- Second quadratic constant coefficient `β₂`. -/
  β₂ : ZMod p
  /-- No-root condition on `t^2 + α₁ t + β₁`. -/
  hq₁ : ∀ t : ZMod p, t ^ 2 + α₁ * t + β₁ ≠ 0
  /-- No-root condition on `t^2 + α₂ t + β₂`. -/
  hq₂ : ∀ t : ZMod p, t ^ 2 + α₂ * t + β₂ ≠ 0
  /-- `3 × 3` superregular (MDS) diffusion matrix used in `Concrete`. -/
  mds : Matrix (Fin 3) (Fin 3) (ZMod p)
  /-- Superregularity (MDS) condition on `mds`. -/
  hmds : IsMDSMatrix mds
  /-- Eight round-constant vectors for the eight `Concrete` affine layers interleaving the
  7 nonlinear rounds (3 `Bricks`, 1 `Bars`, 3 `Bricks`). -/
  roundConsts : Fin 8 → (Fin 3 → ZMod p)
  /-- Number of mixed-radix decomposition buckets in `Decomp` / `Comp`. -/
  nBuckets : ℕ
  /-- Mixed-radix bucket moduli `s_i > 0`. -/
  buckets : Fin nBuckets → ℕ
  /-- Positivity of every bucket modulus. -/
  hbuckets : ∀ i, 0 < buckets i
  /-- Product bound `p ≤ ∏ i, s_i`. -/
  hprod : p ≤ ∏ i, buckets i
  /-- Lookup-table S-box permutations on each bucket `Fin (s_i)`. -/
  sbox : (i : Fin nBuckets) → Equiv.Perm (Fin (buckets i))
  /-- Range preservation ensuring `Comp ∘ Sbox ∘ Decomp` maps `[0, p)` into `[0, p)`. -/
  hrange : ∀ x < p, rcBarRaw buckets hbuckets sbox x < p

/-- Full 7-round Reinforced Concrete permutation `RC_π` on `(ZMod p)^3` (`main.tex:260, 277`):
Phase 1 (`Concrete` + 3 `Bricks`), Phase 2 (1 `Bars`), Phase 3 (`Concrete` + 3 `Bricks` + final
`Concrete`). -/
noncomputable def rcPerm {p : ℕ} [Fact p.Prime] (P : ReinforcedConcreteParams p) :
    Equiv.Perm (Fin 3 → ZMod p) :=
  let concrete (k : Fin 8) := affineLayerPerm P.hmds (P.roundConsts k)
  let bricks := rcBricksPerm P.hd P.hcop P.hq₁ P.hq₂
  let bars := rcBarsPerm P.buckets P.hbuckets P.sbox P.hprod P.hrange
  (((((((((((((concrete 0).trans bricks).trans (concrete 1)).trans bricks).trans
    (concrete 2)).trans bricks).trans (concrete 3)).trans bars).trans
    (concrete 4)).trans bricks).trans (concrete 5)).trans bricks).trans
    (concrete 6)).trans bricks |>.trans (concrete 7)

/-- Evaluating `rcBarRaw` using hardware LUT-division `rcDecompFast` produces the exact same
result as `rcBarRaw` whenever `x * (s_i - 1) < 2 ^ k` for all buckets (`main.tex:334, 342`). -/
theorem rcBarRaw_eq_fastDiv {k n : ℕ} (s : Fin n → ℕ) (hs : ∀ i, 0 < s i)
    (sbox : (i : Fin n) → Equiv.Perm (Fin (s i))) {x : ℕ}
    (hbound : ∀ i, x * (s i - 1) < 2 ^ k) :
    rcBarRaw s hs sbox x =
      rcComp s (fun i =>
        (sbox i ⟨rcDecompFast k s x i, by
          rw [rcDecompFast_eq_rcDecomp s hs hbound]
          exact rcDecomp_lt s hs x i⟩).val) := by
  unfold rcBarRaw
  congr 1
  ext i
  simp [rcDecompFast_eq_rcDecomp s hs hbound]

private def rcWitnessBuckets : Fin 2 → ℕ := ![3, 4]

private theorem rcWitnessBuckets_pos : ∀ i : Fin 2, 0 < rcWitnessBuckets i := by
  intro i; fin_cases i <;> decide

private def rcWitnessSbox : (i : Fin 2) → Equiv.Perm (Fin (rcWitnessBuckets i)) :=
  fun i => match i with
  | ⟨0, _⟩ => Equiv.swap (0 : Fin 3) (1 : Fin 3)
  | ⟨1, _⟩ => Equiv.swap (0 : Fin 4) (1 : Fin 4)

private theorem rcWitness_hrange :
    ∀ x < 11, rcBarRaw rcWitnessBuckets rcWitnessBuckets_pos rcWitnessSbox x < 11 := by
  intro x hx
  have h11 : rcBarRaw rcWitnessBuckets rcWitnessBuckets_pos rcWitnessSbox 11 = 11 := by
    simp only [rcBarRaw, rcWitnessBuckets, rcWitnessSbox, rcDecomp_succ, rcDecomp_zero,
      rcComp_succ, rcComp_zero]
    decide
  have hlt12 : rcBarRaw rcWitnessBuckets rcWitnessBuckets_pos rcWitnessSbox x < 12 := by
    have hprod : ∏ i, rcWitnessBuckets i = 12 := by
      rw [Fin.prod_univ_two]
      decide
    rw [← hprod]
    exact rcComp_lt _ _ (fun i => (rcWitnessSbox i _).isLt)
  have hne11 : rcBarRaw rcWitnessBuckets rcWitnessBuckets_pos rcWitnessSbox x ≠ 11 := by
    intro heq
    have hprod : ∏ i, rcWitnessBuckets i = 12 := by
      rw [Fin.prod_univ_two]
      decide
    have hxeq : x = 11 := rcBarRaw_injective_on_lt rcWitnessBuckets rcWitnessBuckets_pos
      rcWitnessSbox (by rw [hprod]; omega) (by rw [hprod]; omega) (heq.trans h11.symm)
    omega
  omega

/-- Non-degenerate witness for `ReinforcedConcreteParams` over `ZMod 11` with `d = 3`,
irreducible quadratics `t^2 + 1`, mixed-radix buckets `![3, 4]` (`∏ = 12 ≥ 11`), nontrivial
S-box permutations fixing the overflow element `11`, and a Cauchy MDS matrix. -/
theorem rc_witness :
    ∃ (hp : Fact (Nat.Prime 11)) (P : @ReinforcedConcreteParams 11 hp),
      P.d = 3 ∧ P.nBuckets = 2 ∧ Function.Bijective (rcPerm P) := by
  have hp : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hprod : 11 ≤ ∏ i, rcWitnessBuckets i := by
    rw [Fin.prod_univ_two]
    decide
  let P : @ReinforcedConcreteParams 11 hp :=
    { d := 3
      hd := by decide
      hcop := by decide
      α₁ := 0
      β₁ := 1
      α₂ := 0
      β₂ := 1
      hq₁ := zmod11_sq_add_one_ne_zero
      hq₂ := zmod11_sq_add_one_ne_zero
      mds := cauchyMDS3 11
      hmds := cauchyMDS3_isMDSMatrix (by decide)
      roundConsts := fun k i => ((k.val + i.val + 1 : ℕ) : ZMod 11)
      nBuckets := 2
      buckets := rcWitnessBuckets
      hbuckets := rcWitnessBuckets_pos
      hprod := hprod
      sbox := rcWitnessSbox
      hrange := rcWitness_hrange }
  exact ⟨hp, P, rfl, rfl, (rcPerm P).bijective⟩

end Papers.arxiv_2501_18780
