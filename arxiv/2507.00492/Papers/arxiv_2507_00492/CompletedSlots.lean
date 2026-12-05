module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Li, Yanyong Hong, "Infinite-dimensional
   pre-Lie bialgebras via affinization of pre-Novikov bialgebras", arXiv:2507.00492,
   https://arxiv.org/abs/2507.00492. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00492.CompletedSlotOps
public import Papers.arxiv_2507_00492.PreNovikovYangBaxter

/-!
# Completed `S`-Equation (Definition 4.3) and Bullet-Slot Factorization

Definition 4.3 (`IsCompletedSEquationSolution`, `IsCompletedSEquationSolutionMaps`), graded
transport (`isCompletedSEquationSolution_transport_iff`), finite-dimensional specialization
(`IsPreLieSEquationSolution`), and `bullet2`/`bullet3` slot factorization identities from Section 4
of `arXiv:2507.00492v1` (*Infinite-dimensional pre-Lie bialgebras via affinization of pre-Novikov
bialgebras* by Yue Li and Yanyong Hong), proved under standard Lean axioms.
-/

@[expose] public section
namespace Papers.arxiv_2507_00492

open TensorProduct PreNovikovRing PreNovikovAlgebra
open scoped TensorProduct DirectSum LaurentPolynomial

private theorem bullet3PieceEquiv_tmul {R A B : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] {ℬ : ℤ → Submodule R B} [DirectSum.Decomposition ℬ]
    (i j l : ℤ) (a₁ a₂ a₃ : A) (b₁ : ℬ i) (b₂ : ℬ j) (b₃ : ℬ l) :
    bullet3PieceEquiv A ℬ i j l ((a₁ ⊗ₜ[R] (a₂ ⊗ₜ[R] a₃)) ⊗ₜ[R] (b₁ ⊗ₜ[R] (b₂ ⊗ₜ[R] b₃))) =
      tensorGradingPieceEquiv A ℬ i (a₁ ⊗ₜ[R] b₁) ⊗ₜ[R]
        (tensorGradingPieceEquiv A ℬ j (a₂ ⊗ₜ[R] b₂) ⊗ₜ[R]
          tensorGradingPieceEquiv A ℬ l (a₃ ⊗ₜ[R] b₃)) := rfl

/-! ### 2. Completed `S`-Equation (Definition 4.3) -/

section CompletedSEquation
variable {R L L' A B : Type*} [CommRing R]

section MapsSEquation
variable [AddCommGroup L] [Module R L] {ℒ : ℤ → Submodule R L}
variable {mul : L →ₗ[R] L →ₗ[R] L}

/-- Completed leg product `r_{12} ∘ r'_{13}` for an explicit `ℤ`-graded multiplication `mul`. -/
noncomputable def completedLeg12_13Maps
    (hmul : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → mul x y ∈ ℒ (i + j))
    (r r' : CompletedTensor R ℒ ℒ) : CompletedTripleTensor R ℒ :=
  completedSlot1OfShift 0 mul (fun i j {_ _} hx hy ↦ by simpa only [add_zero] using hmul i j hx hy)
    r r'

/-- Completed leg product `r_{12} ∘ r'_{23}` for an explicit `ℤ`-graded multiplication `mul`. -/
noncomputable def completedLeg12_23Maps
    (hmul : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → mul x y ∈ ℒ (i + j))
    (r r' : CompletedTensor R ℒ ℒ) : CompletedTripleTensor R ℒ :=
  completedSlot2OfShift 0 mul (fun i j {_ _} hx hy ↦ by simpa only [add_zero] using hmul i j hx hy)
    r r'

/-- Completed leg commutator `[r_{13}, r'_{23}]` for an explicit `ℤ`-graded multiplication `mul`. -/
noncomputable def completedBracket13_23Maps
    (hmul : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → mul x y ∈ ℒ (i + j))
    (r r' : CompletedTensor R ℒ ℒ) : CompletedTripleTensor R ℒ :=
  completedSlot3OfShift 0 (mul - mul.flip)
    (fun i j {_ _} hx hy ↦ by
      simpa only [add_zero, LinearMap.sub_apply, LinearMap.flip_apply] using
        (ℒ (i + j)).sub_mem (hmul i j hx hy) (add_comm j i ▸ hmul j i hy hx))
    r r'

/-- Left-hand side `-r_{12} ∘ r_{13} + r_{12} ∘ r_{23} + [r_{13}, r_{23}]` of the completed
`S`-equation for an explicit `ℤ`-graded multiplication `mul` (Def. 4.3). -/
noncomputable def completedSEquationLHSMaps
    (hmul : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → mul x y ∈ ℒ (i + j))
    (r : CompletedTensor R ℒ ℒ) : CompletedTripleTensor R ℒ :=
  -completedLeg12_13Maps hmul r r + completedLeg12_23Maps hmul r r +
    completedBracket13_23Maps hmul r r

/-- `r ∈ L \hat⊗ L` is a completed solution of the `S`-equation for `mul` if `r` is row-and-column
finite and `completedSEquationLHSMaps hmul r = 0` (Def. 4.3). -/
def IsCompletedSEquationSolutionMaps
    (hmul : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → mul x y ∈ ℒ (i + j))
    (r : CompletedTensor R ℒ ℒ) : Prop :=
  IsRowColFinite r ∧ completedSEquationLHSMaps hmul r = 0

@[simp, grind =] theorem isCompletedSEquationSolutionMaps_iff
    (hmul : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → mul x y ∈ ℒ (i + j))
    (r : CompletedTensor R ℒ ℒ) :
    IsCompletedSEquationSolutionMaps hmul r ↔
      IsRowColFinite r ∧ completedSEquationLHSMaps hmul r = 0 := Iff.rfl
alias isCompletedSEquationSolutionMaps_def := isCompletedSEquationSolutionMaps_iff
end MapsSEquation

section BundledSEquation
variable [LeftPreLieRing L] [LeftPreLieAlgebra R L] (ℒ : ℤ → Submodule R L) [SetLike.GradedMul ℒ]

/-- Completed leg product `r_{12} ∘ r'_{13}` in a `ℤ`-graded left pre-Lie algebra. -/
noncomputable def completedLeg12_13 (r r' : CompletedTensor R ℒ ℒ) : CompletedTripleTensor R ℒ :=
  completedLeg12_13Maps (mul := LinearMap.mul R L)
    (fun _ _ {_ _} hx hy ↦ SetLike.GradedMul.mul_mem hx hy) r r'

/-- Completed leg product `r_{12} ∘ r'_{23}` in a `ℤ`-graded left pre-Lie algebra. -/
noncomputable def completedLeg12_23 (r r' : CompletedTensor R ℒ ℒ) : CompletedTripleTensor R ℒ :=
  completedLeg12_23Maps (mul := LinearMap.mul R L)
    (fun _ _ {_ _} hx hy ↦ SetLike.GradedMul.mul_mem hx hy) r r'

/-- Completed leg commutator `[r_{13}, r'_{23}]` in a `ℤ`-graded left pre-Lie algebra. -/
noncomputable def completedBracket13_23 (r r' : CompletedTensor R ℒ ℒ) :
    CompletedTripleTensor R ℒ :=
  completedBracket13_23Maps (mul := LinearMap.mul R L)
    (fun _ _ {_ _} hx hy ↦ SetLike.GradedMul.mul_mem hx hy) r r'

/-- Left-hand side `-r_{12} ∘ r_{13} + r_{12} ∘ r_{23} + [r_{13}, r_{23}]` of the completed
`S`-equation in a `ℤ`-graded left pre-Lie algebra (Def. 4.3). -/
noncomputable def completedSEquationLHS (r : CompletedTensor R ℒ ℒ) : CompletedTripleTensor R ℒ :=
  completedSEquationLHSMaps (mul := LinearMap.mul R L)
    (fun _ _ {_ _} hx hy ↦ SetLike.GradedMul.mul_mem hx hy) r

/-- `r ∈ L \hat⊗ L` is a completed solution of the `S`-equation in `(L, ℒ)` (Def. 4.3). -/
def IsCompletedSEquationSolution (r : CompletedTensor R ℒ ℒ) : Prop :=
  IsCompletedSEquationSolutionMaps (mul := LinearMap.mul R L)
    (fun _ _ {_ _} hx hy ↦ SetLike.GradedMul.mul_mem hx hy) r

@[simp, grind =] theorem isCompletedSEquationSolution_iff (r : CompletedTensor R ℒ ℒ) :
    IsCompletedSEquationSolution ℒ r ↔ IsRowColFinite r ∧ completedSEquationLHS ℒ r = 0 := Iff.rfl
alias isCompletedSEquationSolution_def := isCompletedSEquationSolution_iff
end BundledSEquation

section TransportSEquation
variable [AddCommGroup L] [Module R L] [AddCommGroup L'] [Module R L']
variable {ℒ : ℤ → Submodule R L} {ℒ' : ℤ → Submodule R L'}

private def tripleCongr (ePiece : ∀ i : ℤ, ℒ i ≃ₗ[R] ℒ' i) :
    CompletedTripleTensor R ℒ ≃ₗ[R] CompletedTripleTensor R ℒ' :=
  let e3 (i j l : ℤ) := TensorProduct.congr (ePiece i) (TensorProduct.congr (ePiece j) (ePiece l))
  { toFun := fun s i j l ↦ e3 i j l (s i j l), invFun := fun s i j l ↦ (e3 i j l).symm (s i j l)
    left_inv := fun _ ↦ funext₃ fun i j l ↦ (e3 i j l).symm_apply_apply _
    right_inv := fun _ ↦ funext₃ fun i j l ↦ (e3 i j l).apply_symm_apply _
    map_add' := fun _ _ ↦ by ext; simp [e3], map_smul' := fun _ _ ↦ by ext; simp [e3] }

private theorem completedSlot1OfShift_equiv_congr {d : ℤ} (e : L ≃ₗ[R] L')
    (ePiece : ∀ i : ℤ, ℒ i ≃ₗ[R] ℒ' i) (he : ∀ i (u : ℒ i), (ePiece i u : L') = e (u : L))
    {μ : L →ₗ[R] L →ₗ[R] L} {μ' : L' →ₗ[R] L' →ₗ[R] L'}
    (hμ_e : ∀ x y : L, e (μ x y) = μ' (e x) (e y))
    (hμ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → μ x y ∈ ℒ (i + j + d))
    (hμ' : ∀ (i j : ℤ) {x y : L'}, x ∈ ℒ' i → y ∈ ℒ' j → μ' x y ∈ ℒ' (i + j + d))
    (r r' : CompletedTensor R ℒ ℒ) :
    completedSlot1OfShift d μ' hμ' (completedTensorCongr ePiece r)
        (completedTensorCongr ePiece r') =
      tripleCongr ePiece (completedSlot1OfShift d μ hμ r r') := by
  ext p q l
  change _ = TensorProduct.congr (ePiece p) (TensorProduct.congr (ePiece q) (ePiece l)) _
  simp only [completedSlot1OfShift_apply]; rw [AddEquivClass.map_finsum]
  refine finsum_congr fun i ↦ ?_
  rw [completedTensorCongr_apply, completedTensorCongr_apply]
  induction r i q using TensorProduct.inductionOn with
  | tmul _ _ => induction r' (p - d - i) l using TensorProduct.inductionOn with
    | tmul _ _ =>
      simp only [TensorProduct.congr_tmul, completedSlot1Piece_tmul]
      congr 1; apply Subtype.ext; dsimp only; rw [he p, hμ_e, he, he]
    | add _ _ ih₁ ih₂ => simp only [map_add, tmul_add, ih₁, ih₂]
  | add _ _ ih₁ ih₂ => simp only [map_add, add_tmul, ih₁, ih₂]

private theorem completedSlot2OfShift_equiv_congr {d : ℤ} (e : L ≃ₗ[R] L')
    (ePiece : ∀ i : ℤ, ℒ i ≃ₗ[R] ℒ' i) (he : ∀ i (u : ℒ i), (ePiece i u : L') = e (u : L))
    {μ : L →ₗ[R] L →ₗ[R] L} {μ' : L' →ₗ[R] L' →ₗ[R] L'}
    (hμ_e : ∀ x y : L, e (μ x y) = μ' (e x) (e y))
    (hμ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → μ x y ∈ ℒ (i + j + d))
    (hμ' : ∀ (i j : ℤ) {x y : L'}, x ∈ ℒ' i → y ∈ ℒ' j → μ' x y ∈ ℒ' (i + j + d))
    (r r' : CompletedTensor R ℒ ℒ) :
    completedSlot2OfShift d μ' hμ' (completedTensorCongr ePiece r)
        (completedTensorCongr ePiece r') =
      tripleCongr ePiece (completedSlot2OfShift d μ hμ r r') := by
  ext p q l
  change _ = TensorProduct.congr (ePiece p) (TensorProduct.congr (ePiece q) (ePiece l)) _
  simp only [completedSlot2OfShift_apply]; rw [AddEquivClass.map_finsum]
  refine finsum_congr fun j ↦ ?_
  rw [completedTensorCongr_apply, completedTensorCongr_apply]
  induction r p j using TensorProduct.inductionOn with
  | tmul _ _ => induction r' (q - d - j) l using TensorProduct.inductionOn with
    | tmul _ _ =>
      simp only [TensorProduct.congr_tmul, completedSlot2Piece_tmul]
      congr 2; apply Subtype.ext; dsimp only; rw [he q, hμ_e, he, he]
    | add _ _ ih₁ ih₂ => simp only [map_add, tmul_add, ih₁, ih₂]
  | add _ _ ih₁ ih₂ => simp only [map_add, add_tmul, ih₁, ih₂]

private theorem completedSlot3OfShift_equiv_congr {d : ℤ} (e : L ≃ₗ[R] L')
    (ePiece : ∀ i : ℤ, ℒ i ≃ₗ[R] ℒ' i) (he : ∀ i (u : ℒ i), (ePiece i u : L') = e (u : L))
    {μ : L →ₗ[R] L →ₗ[R] L} {μ' : L' →ₗ[R] L' →ₗ[R] L'}
    (hμ_e : ∀ x y : L, e (μ x y) = μ' (e x) (e y))
    (hμ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → μ x y ∈ ℒ (i + j + d))
    (hμ' : ∀ (i j : ℤ) {x y : L'}, x ∈ ℒ' i → y ∈ ℒ' j → μ' x y ∈ ℒ' (i + j + d))
    (r r' : CompletedTensor R ℒ ℒ) :
    completedSlot3OfShift d μ' hμ' (completedTensorCongr ePiece r)
        (completedTensorCongr ePiece r') =
      tripleCongr ePiece (completedSlot3OfShift d μ hμ r r') := by
  ext p q l
  change _ = TensorProduct.congr (ePiece p) (TensorProduct.congr (ePiece q) (ePiece l)) _
  simp only [completedSlot3OfShift_apply]; rw [AddEquivClass.map_finsum]
  refine finsum_congr fun j ↦ ?_
  rw [completedTensorCongr_apply, completedTensorCongr_apply]
  induction r p j using TensorProduct.inductionOn with
  | tmul _ _ => induction r' q (l - d - j) using TensorProduct.inductionOn with
    | tmul _ _ =>
      simp only [TensorProduct.congr_tmul, completedSlot3Piece_tmul]
      congr 2; apply Subtype.ext; dsimp only; rw [he l, hμ_e, he, he]
    | add _ _ ih₁ ih₂ => simp only [map_add, tmul_add, ih₁, ih₂]
  | add _ _ ih₁ ih₂ => simp only [map_add, add_tmul, ih₁, ih₂]

/-- Transport equivalence for `IsCompletedSEquationSolutionMaps` along compatible graded linear
equivalences `e` and `ePiece`. -/
theorem isCompletedSEquationSolutionMaps_transport_iff (e : L ≃ₗ[R] L')
    (ePiece : ∀ i : ℤ, ℒ i ≃ₗ[R] ℒ' i) (he : ∀ i (u : ℒ i), (ePiece i u : L') = e (u : L))
    {mul : L →ₗ[R] L →ₗ[R] L} {mul' : L' →ₗ[R] L' →ₗ[R] L'}
    (hmul_e : ∀ x y : L, e (mul x y) = mul' (e x) (e y))
    (hmul : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → mul x y ∈ ℒ (i + j))
    (hmul' : ∀ (i j : ℤ) {x y : L'}, x ∈ ℒ' i → y ∈ ℒ' j → mul' x y ∈ ℒ' (i + j))
    (r : CompletedTensor R ℒ ℒ) :
    IsCompletedSEquationSolutionMaps hmul' (completedTensorCongr ePiece r) ↔
      IsCompletedSEquationSolutionMaps hmul r := by
  have hfin : IsRowColFinite (completedTensorCongr ePiece r) ↔ IsRowColFinite r := by
    have heq (i j : ℤ) : completedTensorCongr ePiece r i j = 0 ↔ r i j = 0 :=
      map_eq_zero_iff (TensorProduct.congr (ePiece i) (ePiece j))
        (TensorProduct.congr (ePiece i) (ePiece j)).injective
    simp only [isRowColFinite_iff, ne_eq, heq]
  have hbrack_e : ∀ x y : L, e ((mul - mul.flip) x y) = (mul' - mul'.flip) (e x) (e y) :=
    fun x y ↦ by simp [hmul_e]
  have h0 : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → mul x y ∈ ℒ (i + j + 0) :=
    fun i j {_ _} hx hy ↦ by simpa only [add_zero] using hmul i j hx hy
  have hb0 : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → (mul - mul.flip) x y ∈ ℒ (i + j + 0) :=
    fun i j {_ _} hx hy ↦ by
      simpa only [add_zero, LinearMap.sub_apply, LinearMap.flip_apply] using
        (ℒ (i + j)).sub_mem (hmul i j hx hy) (add_comm j i ▸ hmul j i hy hx)
  have hlhs : completedSEquationLHSMaps hmul' (completedTensorCongr ePiece r) =
      tripleCongr ePiece (completedSEquationLHSMaps hmul r) := by
    dsimp only [completedSEquationLHSMaps, completedLeg12_13Maps, completedLeg12_23Maps,
      completedBracket13_23Maps]
    rw [completedSlot1OfShift_equiv_congr e ePiece he hmul_e h0,
      completedSlot2OfShift_equiv_congr e ePiece he hmul_e h0,
      completedSlot3OfShift_equiv_congr e ePiece he hbrack_e hb0, map_add, map_add, map_neg]
  rw [isCompletedSEquationSolutionMaps_iff, isCompletedSEquationSolutionMaps_iff, hfin, hlhs,
    (tripleCongr ePiece).map_eq_zero_iff]
end TransportSEquation

/-- Bundled transport equivalence for `IsCompletedSEquationSolution` along compatible graded
pre-Lie linear equivalences `e` and `ePiece`. -/
theorem isCompletedSEquationSolution_transport_iff {L L' : Type*}
    [LeftPreLieRing L] [LeftPreLieAlgebra R L] [LeftPreLieRing L'] [LeftPreLieAlgebra R L']
    {ℒ : ℤ → Submodule R L} {ℒ' : ℤ → Submodule R L'}
    [SetLike.GradedMul ℒ] [SetLike.GradedMul ℒ']
    (e : L ≃ₗ[R] L') (ePiece : ∀ i : ℤ, ℒ i ≃ₗ[R] ℒ' i)
    (he : ∀ i (u : ℒ i), (ePiece i u : L') = e (u : L))
    (hmul_e : ∀ x y : L, e (x * y) = e x * e y) (r : CompletedTensor R ℒ ℒ) :
    IsCompletedSEquationSolution ℒ' (completedTensorCongr ePiece r) ↔
      IsCompletedSEquationSolution ℒ r :=
  isCompletedSEquationSolutionMaps_transport_iff e ePiece he
    (fun x y ↦ by simpa only [LinearMap.mul_apply'] using hmul_e x y)
    (fun _ _ {_ _} hx hy ↦ SetLike.GradedMul.mul_mem hx hy)
    (fun _ _ {_ _} hx hy ↦ SetLike.GradedMul.mul_mem hx hy) r

/-- Transport equivalence for `IsSymmCompletedTensor` along `completedTensorCongr`. -/
theorem isSymmCompletedTensor_completedTensorCongr_iff {C C' : Type*}
    [AddCommGroup C] [Module R C] [AddCommGroup C'] [Module R C']
    {𝒞 : ℤ → Submodule R C} {𝒞' : ℤ → Submodule R C'} (ePiece : ∀ i : ℤ, 𝒞 i ≃ₗ[R] 𝒞' i)
    (r : CompletedTensor R 𝒞 𝒞) :
    IsSymmCompletedTensor (completedTensorCongr ePiece r) ↔ IsSymmCompletedTensor r := by
  have hflip : completedFlip R 𝒞' 𝒞' (completedTensorCongr ePiece r) =
      completedTensorCongr ePiece (completedFlip R 𝒞 𝒞 r) := by
    ext i j; simp only [completedFlip_apply, completedTensorCongr_apply]
    induction r j i using TensorProduct.inductionOn <;> simp_all
  rw [isSymmCompletedTensor_iff, isSymmCompletedTensor_iff, hflip,
    (completedTensorCongr ePiece).injective.eq_iff]

section OrdSlots
variable [AddCommGroup L] [Module R L]

/-- Ordinary first-slot tensor-leg product `(x ⊗ₜ y, x' ⊗ₜ y') ↦ μ x x' ⊗ₜ (y ⊗ₜ y')`. -/
def preLieOrdSlot1 (μ : L →ₗ[R] L →ₗ[R] L) :
    (L ⊗[R] L) →ₗ[R] (L ⊗[R] L) →ₗ[R] L ⊗[R] (L ⊗[R] L) :=
  TensorProduct.curry <| (TensorProduct.lift μ).rTensor (L ⊗[R] L) ∘ₗ
    (TensorProduct.tensorTensorTensorComm R L L L L).toLinearMap

/-- Ordinary second-slot tensor-leg product `(x ⊗ₜ y, x' ⊗ₜ y') ↦ x ⊗ₜ (μ y x' ⊗ₜ y')`. -/
def preLieOrdSlot2 (μ : L →ₗ[R] L →ₗ[R] L) :
    (L ⊗[R] L) →ₗ[R] (L ⊗[R] L) →ₗ[R] L ⊗[R] (L ⊗[R] L) :=
  TensorProduct.curry <| (swap12 R L).toLinearMap ∘ₗ
    (TensorProduct.lift μ).rTensor (L ⊗[R] L) ∘ₗ
    (TensorProduct.tensorTensorTensorComm R L L L L).toLinearMap ∘ₗ
    (TensorProduct.comm R L L).toLinearMap.rTensor (L ⊗[R] L)

/-- Ordinary third-slot tensor-leg product `(x ⊗ₜ y, x' ⊗ₜ y') ↦ x ⊗ₜ (x' ⊗ₜ μ y y')`. -/
def preLieOrdSlot3 (μ : L →ₗ[R] L →ₗ[R] L) :
    (L ⊗[R] L) →ₗ[R] (L ⊗[R] L) →ₗ[R] L ⊗[R] (L ⊗[R] L) :=
  TensorProduct.curry <| (TensorProduct.assoc R L L L).toLinearMap ∘ₗ
    (TensorProduct.lift μ).lTensor (L ⊗[R] L) ∘ₗ
    (TensorProduct.tensorTensorTensorComm R L L L L).toLinearMap

@[simp] theorem preLieOrdSlot1_tmul (μ : L →ₗ[R] L →ₗ[R] L) (x₁ y₁ x₂ y₂ : L) :
    preLieOrdSlot1 μ (x₁ ⊗ₜ[R] y₁) (x₂ ⊗ₜ[R] y₂) = μ x₁ x₂ ⊗ₜ[R] (y₁ ⊗ₜ[R] y₂) := rfl

@[simp] theorem preLieOrdSlot2_tmul (μ : L →ₗ[R] L →ₗ[R] L) (x₁ y₁ x₂ y₂ : L) :
    preLieOrdSlot2 μ (x₁ ⊗ₜ[R] y₁) (x₂ ⊗ₜ[R] y₂) = x₁ ⊗ₜ[R] (μ y₁ x₂ ⊗ₜ[R] y₂) := rfl

@[simp] theorem preLieOrdSlot3_tmul (μ : L →ₗ[R] L →ₗ[R] L) (x₁ y₁ x₂ y₂ : L) :
    preLieOrdSlot3 μ (x₁ ⊗ₜ[R] y₁) (x₂ ⊗ₜ[R] y₂) = x₁ ⊗ₜ[R] (x₂ ⊗ₜ[R] μ y₁ y₂) := rfl

/-- Under `trivialGrading R L`, `completedTensorTrivialEquiv` intertwines `completedFlip` and
`TensorProduct.comm`. -/
theorem trivialEquiv_completedFlip
    (t : CompletedTensor R (trivialGrading R L) (trivialGrading R L)) :
    completedTensorTrivialEquiv R L (completedFlip R (trivialGrading R L) (trivialGrading R L) t) =
      TensorProduct.comm R L L (completedTensorTrivialEquiv R L t) := by
  rw [completedTensorTrivialEquiv_apply, completedTensorTrivialEquiv_apply, completedFlip_apply]
  induction t 0 0 using TensorProduct.inductionOn <;> simp_all

/-- Under `trivialGrading R L`, `IsSymmCompletedTensor` is equivalent to `IsSymmTensor`. -/
@[grind =] theorem isSymmCompletedTensor_trivialGrading_iff (r : L ⊗[R] L) :
    IsSymmCompletedTensor ((completedTensorTrivialEquiv R L).symm r) ↔ IsSymmTensor r := by
  rw [isSymmCompletedTensor_iff, isSymmTensor_iff,
    ← (completedTensorTrivialEquiv R L).injective.eq_iff, trivialEquiv_completedFlip,
    LinearEquiv.apply_symm_apply]
end OrdSlots

section FiniteDimSEquation
variable [LeftPreLieRing L] [LeftPreLieAlgebra R L]

/-- Ordinary left-hand side `-r_{12} ∘ r_{13} + r_{12} ∘ r_{23} + [r_{13}, r_{23}]` of the pre-Lie
`S`-equation on `L ⊗[R] L`. -/
def preLieSEquationLHS (r : L ⊗[R] L) : L ⊗[R] (L ⊗[R] L) :=
  (-preLieOrdSlot1 (LinearMap.mul R L) r r) + preLieOrdSlot2 (LinearMap.mul R L) r r +
    preLieOrdSlot3 (LinearMap.mul R L - (LinearMap.mul R L).flip) r r

/-- `r ∈ L ⊗[R] L` is a solution of the ordinary pre-Lie `S`-equation if
`preLieSEquationLHS r = 0`. -/
def IsPreLieSEquationSolution (r : L ⊗[R] L) : Prop :=
  preLieSEquationLHS r = 0

@[simp, grind =] theorem isPreLieSEquationSolution_iff (r : L ⊗[R] L) :
    IsPreLieSEquationSolution r ↔ preLieSEquationLHS r = 0 := Iff.rfl
alias isPreLieSEquationSolution_def := isPreLieSEquationSolution_iff

private theorem completedTripleTensorTrivialEquiv_completedSEquationLHS (r : L ⊗[R] L) :
    completedTripleTensorTrivialEquiv R L
      (completedSEquationLHS (trivialGrading R L) ((completedTensorTrivialEquiv R L).symm r)) =
      preLieSEquationLHS r := by
  let e0 := TensorProduct.congr (trivialGradingPieceZeroEquiv R L)
    (trivialGradingPieceZeroEquiv R L)
  let e3 := (TensorProduct.congr (trivialGradingPieceZeroEquiv R L)
    (TensorProduct.congr (trivialGradingPieceZeroEquiv R L)
      (trivialGradingPieceZeroEquiv R L))).symm
  have htriv (s : CompletedTripleTensor R (trivialGrading R L)) :
      completedTripleTensorTrivialEquiv R L s = e3 (s 0 0 0) := rfl
  have hs1 (r₁ r₂ : L ⊗[R] L) :
      e3 (completedSlot1Piece 0 (LinearMap.mul R L)
        (fun _ _ {_ _} hx hy ↦ by
          simpa only [add_zero, LinearMap.mul_apply'] using SetLike.GradedMul.mul_mem hx hy)
        0 0 0 0 (e0 r₁ ⊗ₜ[R] e0 r₂)) = preLieOrdSlot1 (LinearMap.mul R L) r₁ r₂ := by
    induction r₁ using TensorProduct.inductionOn with
    | tmul _ _ => induction r₂ using TensorProduct.inductionOn with
      | tmul _ _ => rfl
      | add _ _ ih₁ ih₂ => simp only [map_add, tmul_add, ih₁, ih₂]
    | add _ _ ih₁ ih₂ => simp only [map_add, add_tmul, LinearMap.add_apply, ih₁, ih₂]
  have hs2 (r₁ r₂ : L ⊗[R] L) :
      e3 (completedSlot2Piece 0 (LinearMap.mul R L)
        (fun _ _ {_ _} hx hy ↦ by
          simpa only [add_zero, LinearMap.mul_apply'] using SetLike.GradedMul.mul_mem hx hy)
        0 0 0 0 (e0 r₁ ⊗ₜ[R] e0 r₂)) = preLieOrdSlot2 (LinearMap.mul R L) r₁ r₂ := by
    induction r₁ using TensorProduct.inductionOn with
    | tmul _ _ => induction r₂ using TensorProduct.inductionOn with
      | tmul _ _ => rfl
      | add _ _ ih₁ ih₂ => simp only [map_add, tmul_add, ih₁, ih₂]
    | add _ _ ih₁ ih₂ => simp only [map_add, add_tmul, LinearMap.add_apply, ih₁, ih₂]
  have hs3 (r₁ r₂ : L ⊗[R] L) :
      e3 (completedSlot3Piece 0 (LinearMap.mul R L - (LinearMap.mul R L).flip)
        (fun i j {_ _} hx hy ↦ by
          simpa only [add_zero, LinearMap.sub_apply, LinearMap.flip_apply, LinearMap.mul_apply']
            using (trivialGrading R L (i + j)).sub_mem (SetLike.GradedMul.mul_mem hx hy)
              (add_comm j i ▸ SetLike.GradedMul.mul_mem hy hx))
        0 0 0 0 (e0 r₁ ⊗ₜ[R] e0 r₂)) =
      preLieOrdSlot3 (LinearMap.mul R L - (LinearMap.mul R L).flip) r₁ r₂ := by
    induction r₁ using TensorProduct.inductionOn with
    | tmul _ _ => induction r₂ using TensorProduct.inductionOn with
      | tmul _ _ => rfl
      | add _ _ ih₁ ih₂ => simp only [map_add, tmul_add, ih₁, ih₂]
    | add _ _ ih₁ ih₂ => simp only [map_add, add_tmul, LinearMap.add_apply, ih₁, ih₂]
  have h1 : completedTripleTensorTrivialEquiv R L
      (completedLeg12_13 (trivialGrading R L)
        ((completedTensorTrivialEquiv R L).symm r) ((completedTensorTrivialEquiv R L).symm r)) =
      preLieOrdSlot1 (LinearMap.mul R L) r r := by
    rw [htriv]; dsimp only [completedLeg12_13, completedLeg12_13Maps]
    rw [completedSlot1OfShift_apply]
    rw [finsum_eq_single _ 0 fun i hi ↦ by
      rw [completedTensorTrivialEquiv_symm_of_ne R L (Or.inl hi), zero_tmul, map_zero]]
    exact hs1 r r
  have h2 : completedTripleTensorTrivialEquiv R L
      (completedLeg12_23 (trivialGrading R L)
        ((completedTensorTrivialEquiv R L).symm r) ((completedTensorTrivialEquiv R L).symm r)) =
      preLieOrdSlot2 (LinearMap.mul R L) r r := by
    rw [htriv]; dsimp only [completedLeg12_23, completedLeg12_23Maps]
    rw [completedSlot2OfShift_apply]
    rw [finsum_eq_single _ 0 fun j hj ↦ by
      rw [completedTensorTrivialEquiv_symm_of_ne R L (Or.inr hj), zero_tmul, map_zero]]
    exact hs2 r r
  have h3 : completedTripleTensorTrivialEquiv R L
      (completedBracket13_23 (trivialGrading R L)
        ((completedTensorTrivialEquiv R L).symm r) ((completedTensorTrivialEquiv R L).symm r)) =
      preLieOrdSlot3 (LinearMap.mul R L - (LinearMap.mul R L).flip) r r := by
    rw [htriv]; dsimp only [completedBracket13_23, completedBracket13_23Maps]
    rw [completedSlot3OfShift_apply]
    rw [finsum_eq_single _ 0 fun j hj ↦ by
      rw [completedTensorTrivialEquiv_symm_of_ne R L (Or.inr hj), zero_tmul, map_zero]]
    exact hs3 r r
  change completedTripleTensorTrivialEquiv R L
    (-completedLeg12_13 (trivialGrading R L)
        ((completedTensorTrivialEquiv R L).symm r) ((completedTensorTrivialEquiv R L).symm r) +
      completedLeg12_23 (trivialGrading R L)
        ((completedTensorTrivialEquiv R L).symm r) ((completedTensorTrivialEquiv R L).symm r) +
      completedBracket13_23 (trivialGrading R L)
        ((completedTensorTrivialEquiv R L).symm r) ((completedTensorTrivialEquiv R L).symm r)) = _
  rw [map_add, map_add, map_neg, h1, h2, h3]; rfl

/-- Under `trivialGrading R L`, `IsCompletedSEquationSolution` on
`(completedTensorTrivialEquiv R L).symm r` is equivalent to `IsPreLieSEquationSolution r`. -/
@[grind =] theorem isCompletedSEquationSolution_trivialGrading_iff (r : L ⊗[R] L) :
    IsCompletedSEquationSolution (trivialGrading R L)
      ((completedTensorTrivialEquiv R L).symm r) ↔ IsPreLieSEquationSolution r := by
  rw [isCompletedSEquationSolution_iff, isPreLieSEquationSolution_iff]
  simp only [isRowColFinite_trivialGrading, true_and,
    ← (completedTripleTensorTrivialEquiv R L).injective.eq_iff, map_zero,
    completedTripleTensorTrivialEquiv_completedSEquationLHS]
end FiniteDimSEquation

section BulletSlotFactorization
variable [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
variable {ℬ : ℤ → Submodule R B} [DirectSum.Decomposition ℬ]

omit [DirectSum.Decomposition ℬ] in
theorem map₂_mem_tensorGrading {d : ℤ} (μA : A →ₗ[R] A →ₗ[R] A) (μB : B →ₗ[R] B →ₗ[R] B)
    (hμB : ∀ (i j : ℤ) {x y : B}, x ∈ ℬ i → y ∈ ℬ j → μB x y ∈ ℬ (i + j + d))
    (i j : ℤ) {u v : A ⊗[R] B} (hu : u ∈ tensorGrading A ℬ i) (hv : v ∈ tensorGrading A ℬ j) :
    TensorProduct.map₂ μA μB u v ∈ tensorGrading A ℬ (i + j + d) := by
  obtain ⟨w₁, rfl⟩ := hu; obtain ⟨w₂, rfl⟩ := hv
  induction w₁ using TensorProduct.inductionOn with
  | tmul a₁ b₁ => induction w₂ using TensorProduct.inductionOn with
    | tmul a₂ b₂ => exact tmul_mem_tensorGrading A ℬ (μA a₁ a₂) (hμB i j b₁.2 b₂.2)
    | add _ _ ih₁ ih₂ =>
      rw [map_add, map_add]; exact (tensorGrading A ℬ (i + j + d)).add_mem ih₁ ih₂
  | add _ _ ih₁ ih₂ =>
    rw [map_add, map_add, LinearMap.add_apply]
    exact (tensorGrading A ℬ (i + j + d)).add_mem ih₁ ih₂

/-- Factorization of `completedMapLeft` for `TensorProduct.map f g` across `bullet2`. -/
theorem completedMapLeft_map_bullet2 (f : A →ₗ[R] A) (g : B →ₗ[R] B) (u : A ⊗[R] A)
    {t : CompletedTensor R ℬ ℬ} (ht : IsRowColFinite t) :
    completedMapLeft (tensorGrading A ℬ) (tensorGrading A ℬ) (tensorGrading A ℬ)
        (TensorProduct.map f g) (bullet2 A ℬ u t) =
      bullet2 A ℬ (f.rTensor A u) (completedMapLeft ℬ ℬ ℬ g t) := by
  ext p q; simp only [completedMapLeft_apply, bullet2_apply]
  let mkL := (bullet2PieceEquiv A ℬ p q).toLinearMap ∘ₗ TensorProduct.mk R _ _ (f.rTensor A u)
  change _ = mkL (∑ᶠ i : ℤ, ((gradedProj ℬ p ∘ₗ g ∘ₗ (ℬ i).subtype).rTensor (ℬ q)) (t i q))
  rw [map_finsum mkL ((ht.1 q).subset fun _ hi h0 ↦ hi (by simp [h0]))]
  refine finsum_congr fun i ↦ ?_
  dsimp only [mkL]; simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, mk_apply]
  induction u using TensorProduct.inductionOn with
  | tmul a₁ a₂ => induction t i q using TensorProduct.inductionOn with
    | tmul b₁ b₂ =>
      simp only [bullet2PieceEquiv_tmul, LinearMap.rTensor_tmul, LinearMap.comp_apply,
        Submodule.subtype_apply, val_tensorGradingPieceEquiv_tmul, TensorProduct.map_tmul,
        gradedProj_tensorGrading_tmul]
    | add _ _ ih₁ ih₂ => simp only [tmul_add, map_add, ih₁, ih₂]
  | add _ _ ih₁ ih₂ => simp only [add_tmul, map_add, ih₁, ih₂]

/-- Factorization of `completedMapRight` for `TensorProduct.map f g` across `bullet2`. -/
theorem completedMapRight_map_bullet2 (f : A →ₗ[R] A) (g : B →ₗ[R] B) (u : A ⊗[R] A)
    {t : CompletedTensor R ℬ ℬ} (ht : IsRowColFinite t) :
    completedMapRight (tensorGrading A ℬ) (tensorGrading A ℬ) (tensorGrading A ℬ)
        (TensorProduct.map f g) (bullet2 A ℬ u t) =
      bullet2 A ℬ (f.lTensor A u) (completedMapRight ℬ ℬ ℬ g t) := by
  apply (completedFlip R (tensorGrading A ℬ) (tensorGrading A ℬ)).injective
  rw [completedFlip_completedMapRight, completedFlip_bullet2,
    completedMapLeft_map_bullet2 f g _ ht.completedFlip, completedFlip_bullet2,
    completedFlip_completedMapRight]
  congr 2; induction u using TensorProduct.inductionOn <;> simp_all

/-- Pure-tensor `bullet3` factorization of `completedSlot1OfShift` for `TensorProduct.map₂ μA μB`.
-/
theorem completedSlot1OfShift_map₂_bullet2_tmul (d : ℤ)
    (μA : A →ₗ[R] A →ₗ[R] A) (μB : B →ₗ[R] B →ₗ[R] B)
    (hμB : ∀ (i j : ℤ) {x y : B}, x ∈ ℬ i → y ∈ ℬ j → μB x y ∈ ℬ (i + j + d))
    (a₁ a₂ a₁' a₂' : A) {t₁ : CompletedTensor R ℬ ℬ} (ht₁ : IsRowColFinite t₁)
    (t₂ : CompletedTensor R ℬ ℬ) :
    completedSlot1OfShift d (TensorProduct.map₂ μA μB) (map₂_mem_tensorGrading μA μB hμB)
        (bullet2 A ℬ (a₁ ⊗ₜ[R] a₂) t₁) (bullet2 A ℬ (a₁' ⊗ₜ[R] a₂') t₂) =
      bullet3 A ℬ (μA a₁ a₁' ⊗ₜ[R] (a₂ ⊗ₜ[R] a₂'))
        (completedSlot1OfShift d μB hμB t₁ t₂) := by
  ext p q l; simp only [completedSlot1OfShift_apply, bullet3_apply]
  let mkL := (bullet3PieceEquiv A ℬ p q l).toLinearMap ∘ₗ
    TensorProduct.mk R _ _ (μA a₁ a₁' ⊗ₜ[R] (a₂ ⊗ₜ[R] a₂'))
  change _ = mkL (∑ᶠ i : ℤ, completedSlot1Piece d μB hμB p q l i (t₁ i q ⊗ₜ[R] t₂ (p - d - i) l))
  rw [map_finsum mkL (hasFiniteSupport_slot1 d μB hμB ht₁ t₂ p q l)]
  refine finsum_congr fun i ↦ ?_
  dsimp only [mkL]; simp only [bullet2_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, mk_apply]
  induction t₁ i q using TensorProduct.inductionOn with
  | tmul b₁ b₂ => induction t₂ (p - d - i) l using TensorProduct.inductionOn with
    | tmul b₁' b₂' =>
      simp only [bullet2PieceEquiv_tmul, completedSlot1Piece_tmul, bullet3PieceEquiv_tmul]; rfl
    | add _ _ ih₁ ih₂ => simp only [tmul_add, map_add, ih₁, ih₂]
  | add _ _ ih₁ ih₂ => simp only [tmul_add, add_tmul, map_add, ih₁, ih₂]

/-- Bilinear `bullet3` factorization of `completedSlot1OfShift` for `TensorProduct.map₂ μA μB`. -/
theorem completedSlot1OfShift_map₂_bullet2 (d : ℤ)
    (μA : A →ₗ[R] A →ₗ[R] A) (μB : B →ₗ[R] B →ₗ[R] B)
    (hμB : ∀ (i j : ℤ) {x y : B}, x ∈ ℬ i → y ∈ ℬ j → μB x y ∈ ℬ (i + j + d))
    (u₁ u₂ : A ⊗[R] A) {t₁ : CompletedTensor R ℬ ℬ} (ht₁ : IsRowColFinite t₁)
    (t₂ : CompletedTensor R ℬ ℬ) :
    completedSlot1OfShift d (TensorProduct.map₂ μA μB) (map₂_mem_tensorGrading μA μB hμB)
        (bullet2 A ℬ u₁ t₁) (bullet2 A ℬ u₂ t₂) =
      bullet3 A ℬ (preLieOrdSlot1 μA u₁ u₂) (completedSlot1OfShift d μB hμB t₁ t₂) := by
  let hμ := map₂_mem_tensorGrading μA μB hμB
  have haddL (v w s : A ⊗[R] A) :
      completedSlot1OfShift d _ hμ (bullet2 A ℬ (v + w) t₁) (bullet2 A ℬ s t₂) =
        completedSlot1OfShift d _ hμ (bullet2 A ℬ v t₁) (bullet2 A ℬ s t₂) +
          completedSlot1OfShift d _ hμ (bullet2 A ℬ w t₁) (bullet2 A ℬ s t₂) := by
    ext p q l; simp only [completedSlot1OfShift_apply, Pi.add_apply, map_add, LinearMap.add_apply,
      add_tmul]
    exact finsum_add_distrib (hasFiniteSupport_slot1 d _ _ (ht₁.bullet2 v) _ p q l)
      (hasFiniteSupport_slot1 d _ _ (ht₁.bullet2 w) _ p q l)
  have haddR (v s₁ s₂ : A ⊗[R] A) :
      completedSlot1OfShift d _ hμ (bullet2 A ℬ v t₁) (bullet2 A ℬ (s₁ + s₂) t₂) =
        completedSlot1OfShift d _ hμ (bullet2 A ℬ v t₁) (bullet2 A ℬ s₁ t₂) +
          completedSlot1OfShift d _ hμ (bullet2 A ℬ v t₁) (bullet2 A ℬ s₂ t₂) := by
    ext p q l; simp only [completedSlot1OfShift_apply, Pi.add_apply, map_add, LinearMap.add_apply,
      tmul_add]
    exact finsum_add_distrib (hasFiniteSupport_slot1 d _ _ (ht₁.bullet2 v) _ p q l)
      (hasFiniteSupport_slot1 d _ _ (ht₁.bullet2 v) _ p q l)
  induction u₁ using TensorProduct.inductionOn with
  | tmul a₁ a₂ => induction u₂ using TensorProduct.inductionOn with
    | tmul a₁' a₂' => exact completedSlot1OfShift_map₂_bullet2_tmul d μA μB hμB a₁ a₂ a₁' a₂' ht₁ t₂
    | add _ _ ih₁ ih₂ => rw [haddR, ih₁, ih₂]; simp only [map_add, LinearMap.add_apply]
  | add _ _ ih₁ ih₂ => rw [haddL, ih₁, ih₂]; simp only [map_add, LinearMap.add_apply]

/-- Bilinear `bullet3` factorization of `completedSlot2OfShift` for `TensorProduct.map₂ μA μB`. -/
theorem completedSlot2OfShift_map₂_bullet2 (d : ℤ)
    (μA : A →ₗ[R] A →ₗ[R] A) (μB : B →ₗ[R] B →ₗ[R] B)
    (hμB : ∀ (i j : ℤ) {x y : B}, x ∈ ℬ i → y ∈ ℬ j → μB x y ∈ ℬ (i + j + d))
    (u₁ u₂ : A ⊗[R] A) {t₁ : CompletedTensor R ℬ ℬ} (ht₁ : IsRowColFinite t₁)
    (t₂ : CompletedTensor R ℬ ℬ) :
    completedSlot2OfShift d (TensorProduct.map₂ μA μB) (map₂_mem_tensorGrading μA μB hμB)
        (bullet2 A ℬ u₁ t₁) (bullet2 A ℬ u₂ t₂) =
      bullet3 A ℬ (preLieOrdSlot2 μA u₁ u₂) (completedSlot2OfShift d μB hμB t₁ t₂) := by
  have heq : swap12 R A (preLieOrdSlot1 μA (TensorProduct.comm R A A u₁) u₂) =
      preLieOrdSlot2 μA u₁ u₂ := by
    induction u₁ using TensorProduct.inductionOn with
    | tmul _ _ => induction u₂ using TensorProduct.inductionOn <;> [rfl; simp_all]
    | add _ _ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂]
  rw [completedSlot2OfShift_eq_swap12_slot1, completedFlip_bullet2,
    completedSlot1OfShift_map₂_bullet2 d μA μB hμB _ u₂ ht₁.completedFlip t₂,
    completedSwap12_bullet3, heq, ← completedSlot2OfShift_eq_swap12_slot1]

/-- Pure-tensor `bullet3` factorization of `completedSlot2OfShift` for `TensorProduct.map₂ μA μB`.
-/
theorem completedSlot2OfShift_map₂_bullet2_tmul (d : ℤ)
    (μA : A →ₗ[R] A →ₗ[R] A) (μB : B →ₗ[R] B →ₗ[R] B)
    (hμB : ∀ (i j : ℤ) {x y : B}, x ∈ ℬ i → y ∈ ℬ j → μB x y ∈ ℬ (i + j + d))
    (a₁ a₂ a₁' a₂' : A) {t₁ : CompletedTensor R ℬ ℬ} (ht₁ : IsRowColFinite t₁)
    (t₂ : CompletedTensor R ℬ ℬ) :
    completedSlot2OfShift d (TensorProduct.map₂ μA μB) (map₂_mem_tensorGrading μA μB hμB)
        (bullet2 A ℬ (a₁ ⊗ₜ[R] a₂) t₁) (bullet2 A ℬ (a₁' ⊗ₜ[R] a₂') t₂) =
      bullet3 A ℬ (a₁ ⊗ₜ[R] (μA a₂ a₁' ⊗ₜ[R] a₂'))
        (completedSlot2OfShift d μB hμB t₁ t₂) :=
  completedSlot2OfShift_map₂_bullet2 d μA μB hμB (a₁ ⊗ₜ[R] a₂) (a₁' ⊗ₜ[R] a₂') ht₁ t₂

/-- Pure-tensor `bullet3` factorization of `completedSlot3OfShift` for `TensorProduct.map₂ μA μB`.
-/
theorem completedSlot3OfShift_map₂_bullet2_tmul (d : ℤ)
    (μA : A →ₗ[R] A →ₗ[R] A) (μB : B →ₗ[R] B →ₗ[R] B)
    (hμB : ∀ (i j : ℤ) {x y : B}, x ∈ ℬ i → y ∈ ℬ j → μB x y ∈ ℬ (i + j + d))
    (a₁ a₂ a₁' a₂' : A) {t₁ : CompletedTensor R ℬ ℬ} (ht₁ : IsRowColFinite t₁)
    (t₂ : CompletedTensor R ℬ ℬ) :
    completedSlot3OfShift d (TensorProduct.map₂ μA μB) (map₂_mem_tensorGrading μA μB hμB)
        (bullet2 A ℬ (a₁ ⊗ₜ[R] a₂) t₁) (bullet2 A ℬ (a₁' ⊗ₜ[R] a₂') t₂) =
      bullet3 A ℬ (a₁ ⊗ₜ[R] (a₁' ⊗ₜ[R] μA a₂ a₂'))
        (completedSlot3OfShift d μB hμB t₁ t₂) := by
  ext p q l; simp only [completedSlot3OfShift_apply, bullet3_apply]
  let mkL := (bullet3PieceEquiv A ℬ p q l).toLinearMap ∘ₗ
    TensorProduct.mk R _ _ (a₁ ⊗ₜ[R] (a₁' ⊗ₜ[R] μA a₂ a₂'))
  change _ = mkL (∑ᶠ j : ℤ, completedSlot3Piece d μB hμB p q l j (t₁ p j ⊗ₜ[R] t₂ q (l - d - j)))
  rw [map_finsum mkL (hasFiniteSupport_slot3 d μB hμB ht₁ t₂ p q l)]
  refine finsum_congr fun j ↦ ?_
  dsimp only [mkL]; simp only [bullet2_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, mk_apply]
  induction t₁ p j using TensorProduct.inductionOn with
  | tmul b₁ b₂ => induction t₂ q (l - d - j) using TensorProduct.inductionOn with
    | tmul b₁' b₂' =>
      simp only [bullet2PieceEquiv_tmul, completedSlot3Piece_tmul, bullet3PieceEquiv_tmul]; rfl
    | add _ _ ih₁ ih₂ => simp only [tmul_add, map_add, ih₁, ih₂]
  | add _ _ ih₁ ih₂ => simp only [tmul_add, add_tmul, map_add, ih₁, ih₂]

/-- Bilinear `bullet3` factorization of `completedSlot3OfShift` for `TensorProduct.map₂ μA μB`. -/
theorem completedSlot3OfShift_map₂_bullet2 (d : ℤ)
    (μA : A →ₗ[R] A →ₗ[R] A) (μB : B →ₗ[R] B →ₗ[R] B)
    (hμB : ∀ (i j : ℤ) {x y : B}, x ∈ ℬ i → y ∈ ℬ j → μB x y ∈ ℬ (i + j + d))
    (u₁ u₂ : A ⊗[R] A) {t₁ : CompletedTensor R ℬ ℬ} (ht₁ : IsRowColFinite t₁)
    (t₂ : CompletedTensor R ℬ ℬ) :
    completedSlot3OfShift d (TensorProduct.map₂ μA μB) (map₂_mem_tensorGrading μA μB hμB)
        (bullet2 A ℬ u₁ t₁) (bullet2 A ℬ u₂ t₂) =
      bullet3 A ℬ (preLieOrdSlot3 μA u₁ u₂) (completedSlot3OfShift d μB hμB t₁ t₂) := by
  let hμ := map₂_mem_tensorGrading μA μB hμB
  have haddL (v w s : A ⊗[R] A) :
      completedSlot3OfShift d _ hμ (bullet2 A ℬ (v + w) t₁) (bullet2 A ℬ s t₂) =
        completedSlot3OfShift d _ hμ (bullet2 A ℬ v t₁) (bullet2 A ℬ s t₂) +
          completedSlot3OfShift d _ hμ (bullet2 A ℬ w t₁) (bullet2 A ℬ s t₂) := by
    ext p q l; simp only [completedSlot3OfShift_apply, Pi.add_apply, map_add, LinearMap.add_apply,
      add_tmul]
    exact finsum_add_distrib (hasFiniteSupport_slot3 d _ _ (ht₁.bullet2 v) _ p q l)
      (hasFiniteSupport_slot3 d _ _ (ht₁.bullet2 w) _ p q l)
  have haddR (v s₁ s₂ : A ⊗[R] A) :
      completedSlot3OfShift d _ hμ (bullet2 A ℬ v t₁) (bullet2 A ℬ (s₁ + s₂) t₂) =
        completedSlot3OfShift d _ hμ (bullet2 A ℬ v t₁) (bullet2 A ℬ s₁ t₂) +
          completedSlot3OfShift d _ hμ (bullet2 A ℬ v t₁) (bullet2 A ℬ s₂ t₂) := by
    ext p q l; simp only [completedSlot3OfShift_apply, Pi.add_apply, map_add, LinearMap.add_apply,
      tmul_add]
    exact finsum_add_distrib (hasFiniteSupport_slot3 d _ _ (ht₁.bullet2 v) _ p q l)
      (hasFiniteSupport_slot3 d _ _ (ht₁.bullet2 v) _ p q l)
  induction u₁ using TensorProduct.inductionOn with
  | tmul a₁ a₂ => induction u₂ using TensorProduct.inductionOn with
    | tmul a₁' a₂' => exact completedSlot3OfShift_map₂_bullet2_tmul d μA μB hμB a₁ a₂ a₁' a₂' ht₁ t₂
    | add _ _ ih₁ ih₂ => rw [haddR, ih₁, ih₂]; simp only [map_add, LinearMap.add_apply]
  | add _ _ ih₁ ih₂ => rw [haddL, ih₁, ih₂]; simp only [map_add, LinearMap.add_apply]
end BulletSlotFactorization
end CompletedSEquation

end Papers.arxiv_2507_00492
