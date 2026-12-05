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

public import Papers.arxiv_2507_00492.CompletedBialgebra

/-!
# Symmetric & Shift-Supported Completed Tensors and Graded-Shift Slot Operations

Foundational operations on `CompletedTensor R 𝒞 𝒞` and `CompletedTripleTensor R ℒ` supporting
Section 4 of `arXiv:2507.00492v1` (*Infinite-dimensional pre-Lie bialgebras via affinization of
pre-Novikov bialgebras* by Yue Li and Yanyong Hong):

- `IsSymmCompletedTensor`, `IsShiftSupported`, and `IsShiftSupported.isRowColFinite`.
- Graded-shift slot multiplications `completedSlot1OfShift`, `completedSlot2OfShift`,
  `completedSlot3OfShift` together with additivity and `S₃`-swap compatibility lemmas.
-/

@[expose] public section
namespace Papers.arxiv_2507_00492

open TensorProduct PreNovikovRing PreNovikovAlgebra
open scoped TensorProduct DirectSum LaurentPolynomial

private theorem swap12Piece_tmul {R C : Type*} [CommRing R] [AddCommGroup C] [Module R C]
    {𝒞 : ℤ → Submodule R C} (i j l : ℤ) (x : 𝒞 j) (y : 𝒞 i) (z : 𝒞 l) :
    swap12Piece R 𝒞 i j l (x ⊗ₜ[R] (y ⊗ₜ[R] z)) = y ⊗ₜ[R] (x ⊗ₜ[R] z) := rfl

/-! ### 1. Symmetric & Shift-Supported Completed Tensors and Graded-Shift Slot Operations -/

section SlotOperations
variable {R C D L : Type*} [CommRing R] [AddCommGroup C] [Module R C]
variable [AddCommGroup D] [Module R D] [AddCommGroup L] [Module R L]

/-- A completed tensor `r ∈ C \hat⊗ C` is *symmetric* if `\hatτ(r) = r`. -/
def IsSymmCompletedTensor {𝒞 : ℤ → Submodule R C} (r : CompletedTensor R 𝒞 𝒞) : Prop :=
  completedFlip R 𝒞 𝒞 r = r

@[simp, grind =] theorem isSymmCompletedTensor_iff {𝒞 : ℤ → Submodule R C}
    (r : CompletedTensor R 𝒞 𝒞) : IsSymmCompletedTensor r ↔ completedFlip R 𝒞 𝒞 r = r := Iff.rfl
alias isSymmCompletedTensor_def := isSymmCompletedTensor_iff

/-- A completed tensor `r ∈ C \hat⊗ D` is *shift-supported of shift `s`* if `r i j = 0` whenever
`i + j + s ≠ 0` (modeling `r = ∑_{i, α} c_{i, α} ⊗ d_{-i-s, α}`). -/
def IsShiftSupported (s : ℤ) {𝒞 : ℤ → Submodule R C} {𝒟 : ℤ → Submodule R D}
    (r : CompletedTensor R 𝒞 𝒟) : Prop :=
  ∀ (i j : ℤ), i + j + s ≠ 0 → r i j = 0

@[simp, grind =] theorem isShiftSupported_iff (s : ℤ) {𝒞 : ℤ → Submodule R C}
    {𝒟 : ℤ → Submodule R D} (r : CompletedTensor R 𝒞 𝒟) :
    IsShiftSupported s r ↔ ∀ (i j : ℤ), i + j + s ≠ 0 → r i j = 0 := Iff.rfl
alias isShiftSupported_def := isShiftSupported_iff

/-- Every shift-supported completed tensor is row-and-column finite. -/
theorem IsShiftSupported.isRowColFinite {s : ℤ} {𝒞 : ℤ → Submodule R C} {𝒟 : ℤ → Submodule R D}
    {r : CompletedTensor R 𝒞 𝒟} (hr : IsShiftSupported s r) : IsRowColFinite r :=
  ⟨fun j ↦ (Set.finite_singleton (-j - s)).subset fun i hi ↦ by
      by_contra hne; rw [Set.mem_singleton_iff] at hne; exact hi (hr i j (by omega)),
    fun i ↦ (Set.finite_singleton (-i - s)).subset fun j hj ↦ by
      by_contra hne; rw [Set.mem_singleton_iff] at hne; exact hj (hr i j (by omega))⟩

/-- `completedFlip` preserves `IsShiftSupported s`. -/
theorem IsShiftSupported.completedFlip {s : ℤ} {𝒞 : ℤ → Submodule R C} {𝒟 : ℤ → Submodule R D}
    {r : CompletedTensor R 𝒞 𝒟} (hr : IsShiftSupported s r) :
    IsShiftSupported s (Papers.arxiv_2507_00492.completedFlip R 𝒞 𝒟 r) :=
  fun i j hij ↦ by rw [completedFlip_apply, hr j i (by omega), map_zero]

section GradedShiftSlots
variable {ℒ : ℤ → Submodule R L}

/-- Homogeneous piece multiplication `(ℒ i ⊗[R] ℒ k) →ₗ[R] ℒ p` for a bilinear map `μ` sending
`ℒ i × ℒ k` into `ℒ p`. -/
def μPieceTarget {i k p : ℤ} {μ : L →ₗ[R] L →ₗ[R] L}
    (h : ∀ {x y : L}, x ∈ ℒ i → y ∈ ℒ k → μ x y ∈ ℒ p) : (ℒ i ⊗[R] ℒ k) →ₗ[R] ℒ p :=
  TensorProduct.lift <| LinearMap.mk₂ R (fun (u : ℒ i) (v : ℒ k) ↦ ⟨μ u.val v.val, h u.2 v.2⟩)
    (fun _ _ _ ↦ Subtype.ext <| by simp) (fun _ _ _ ↦ Subtype.ext <| by simp)
    (fun _ _ _ ↦ Subtype.ext <| by simp) (fun _ _ _ ↦ Subtype.ext <| by simp)

/-- Homogeneous piece multiplication `(ℒ i ⊗[R] ℒ k) →ₗ[R] ℒ (i + k + d)` lifted from a degree-`d`
graded bilinear map `μ`. -/
def μPiece {d : ℤ} {μ : L →ₗ[R] L →ₗ[R] L}
    (hμ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → μ x y ∈ ℒ (i + j + d)) (i k : ℤ) :
    (ℒ i ⊗[R] ℒ k) →ₗ[R] ℒ (i + k + d) :=
  μPieceTarget (hμ i k)

@[simp] theorem val_μPieceTarget_tmul {i k p : ℤ} {μ : L →ₗ[R] L →ₗ[R] L}
    (h : ∀ {x y : L}, x ∈ ℒ i → y ∈ ℒ k → μ x y ∈ ℒ p) (u : ℒ i) (v : ℒ k) :
    (μPieceTarget h (u ⊗ₜ[R] v)).val = μ u.val v.val := rfl

@[simp] theorem val_μPiece_tmul {d : ℤ} {μ : L →ₗ[R] L →ₗ[R] L}
    (hμ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → μ x y ∈ ℒ (i + j + d))
    (i k : ℤ) (u : ℒ i) (v : ℒ k) : (μPiece hμ i k (u ⊗ₜ[R] v)).val = μ u.val v.val := rfl

private theorem μPieceTarget_zero {i k p : ℤ}
    (h : ∀ {x y : L}, x ∈ ℒ i → y ∈ ℒ k → (0 : L →ₗ[R] L →ₗ[R] L) x y ∈ ℒ p) :
    μPieceTarget h = 0 :=
  TensorProduct.ext <| LinearMap.ext₂ fun _ _ ↦ Subtype.ext rfl

private theorem μPieceTarget_add {i k p : ℤ} {μ₁ μ₂ : L →ₗ[R] L →ₗ[R] L}
    (h₁ : ∀ {x y : L}, x ∈ ℒ i → y ∈ ℒ k → μ₁ x y ∈ ℒ p)
    (h₂ : ∀ {x y : L}, x ∈ ℒ i → y ∈ ℒ k → μ₂ x y ∈ ℒ p)
    (h₁₂ : ∀ {x y : L}, x ∈ ℒ i → y ∈ ℒ k → (μ₁ + μ₂) x y ∈ ℒ p) :
    μPieceTarget h₁₂ = μPieceTarget h₁ + μPieceTarget h₂ :=
  TensorProduct.ext <| LinearMap.ext₂ fun _ _ ↦ Subtype.ext rfl

private theorem μPieceTarget_sub {i k p : ℤ} {μ₁ μ₂ : L →ₗ[R] L →ₗ[R] L}
    (h₁ : ∀ {x y : L}, x ∈ ℒ i → y ∈ ℒ k → μ₁ x y ∈ ℒ p)
    (h₂ : ∀ {x y : L}, x ∈ ℒ i → y ∈ ℒ k → μ₂ x y ∈ ℒ p)
    (h₁₂ : ∀ {x y : L}, x ∈ ℒ i → y ∈ ℒ k → (μ₁ - μ₂) x y ∈ ℒ p) :
    μPieceTarget h₁₂ = μPieceTarget h₁ - μPieceTarget h₂ :=
  TensorProduct.ext <| LinearMap.ext₂ fun _ _ ↦ Subtype.ext rfl

/-- Piece-level linear map underlying `completedSlot1OfShift`. -/
def completedSlot1Piece (d : ℤ) (μ : L →ₗ[R] L →ₗ[R] L)
    (hμ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → μ x y ∈ ℒ (i + j + d)) (p q l i : ℤ) :
    ((ℒ i ⊗[R] ℒ q) ⊗[R] (ℒ (p - d - i) ⊗[R] ℒ l)) →ₗ[R] ℒ p ⊗[R] (ℒ q ⊗[R] ℒ l) :=
  (μPieceTarget (μ := μ) (fun {_ _} hx hy ↦ by
    simpa only [show i + (p - d - i) + d = p by omega] using hμ i (p - d - i) hx hy)).rTensor
    (ℒ q ⊗[R] ℒ l) ∘ₗ
    (TensorProduct.tensorTensorTensorComm R (ℒ i) (ℒ q) (ℒ (p - d - i)) (ℒ l)).toLinearMap

/-- Piece-level linear map underlying `completedSlot2OfShift`. -/
def completedSlot2Piece (d : ℤ) (μ : L →ₗ[R] L →ₗ[R] L)
    (hμ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → μ x y ∈ ℒ (i + j + d)) (p q l j : ℤ) :
    ((ℒ p ⊗[R] ℒ j) ⊗[R] (ℒ (q - d - j) ⊗[R] ℒ l)) →ₗ[R] ℒ p ⊗[R] (ℒ q ⊗[R] ℒ l) :=
  (swap12Piece R ℒ p q l).toLinearMap ∘ₗ completedSlot1Piece d μ hμ q p l j ∘ₗ
    (TensorProduct.comm R (ℒ p) (ℒ j)).toLinearMap.rTensor (ℒ (q - d - j) ⊗[R] ℒ l)

/-- Piece-level linear map underlying `completedSlot3Piece`. -/
def completedSlot3Piece (d : ℤ) (μ : L →ₗ[R] L →ₗ[R] L)
    (hμ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → μ x y ∈ ℒ (i + j + d)) (p q l j : ℤ) :
    ((ℒ p ⊗[R] ℒ j) ⊗[R] (ℒ q ⊗[R] ℒ (l - d - j))) →ₗ[R] ℒ p ⊗[R] (ℒ q ⊗[R] ℒ l) :=
  (TensorProduct.assoc R (ℒ p) (ℒ q) (ℒ l)).toLinearMap ∘ₗ
    (μPieceTarget (μ := μ) (fun {_ _} hx hy ↦ by
      simpa only [show j + (l - d - j) + d = l by omega] using hμ j (l - d - j) hx hy)).lTensor
      (ℒ p ⊗[R] ℒ q) ∘ₗ
    (TensorProduct.tensorTensorTensorComm R (ℒ p) (ℒ j) (ℒ q) (ℒ (l - d - j))).toLinearMap

@[simp] theorem completedSlot1Piece_tmul (d : ℤ) (μ : L →ₗ[R] L →ₗ[R] L)
    (hμ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → μ x y ∈ ℒ (i + j + d)) (p q l i : ℤ)
    (u₁ : ℒ i) (v₁ : ℒ q) (u₂ : ℒ (p - d - i)) (v₂ : ℒ l) :
    completedSlot1Piece d μ hμ p q l i ((u₁ ⊗ₜ[R] v₁) ⊗ₜ[R] (u₂ ⊗ₜ[R] v₂)) =
      ⟨μ u₁.val u₂.val, by
        simpa only [show i + (p - d - i) + d = p by omega] using hμ i (p - d - i) u₁.2 u₂.2⟩ ⊗ₜ[R]
        (v₁ ⊗ₜ[R] v₂) := rfl

@[simp] theorem completedSlot2Piece_tmul (d : ℤ) (μ : L →ₗ[R] L →ₗ[R] L)
    (hμ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → μ x y ∈ ℒ (i + j + d)) (p q l j : ℤ)
    (u₁ : ℒ p) (v₁ : ℒ j) (u₂ : ℒ (q - d - j)) (v₂ : ℒ l) :
    completedSlot2Piece d μ hμ p q l j ((u₁ ⊗ₜ[R] v₁) ⊗ₜ[R] (u₂ ⊗ₜ[R] v₂)) =
      u₁ ⊗ₜ[R] (⟨μ v₁.val u₂.val, by
        simpa only [show j + (q - d - j) + d = q by omega] using hμ j (q - d - j) v₁.2 u₂.2⟩ ⊗ₜ[R]
        v₂) := rfl

@[simp] theorem completedSlot3Piece_tmul (d : ℤ) (μ : L →ₗ[R] L →ₗ[R] L)
    (hμ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → μ x y ∈ ℒ (i + j + d)) (p q l j : ℤ)
    (u₁ : ℒ p) (v₁ : ℒ j) (u₂ : ℒ q) (v₂ : ℒ (l - d - j)) :
    completedSlot3Piece d μ hμ p q l j ((u₁ ⊗ₜ[R] v₁) ⊗ₜ[R] (u₂ ⊗ₜ[R] v₂)) =
      u₁ ⊗ₜ[R] (u₂ ⊗ₜ[R] ⟨μ v₁.val v₂.val, by
        simpa only [show j + (l - d - j) + d = l by omega] using hμ j (l - d - j) v₁.2 v₂.2⟩) := rfl

/-- First-slot graded-shift completed product `(r, r') ↦ ∑ a_i * a'_k ⊗ b_j ⊗ b'_l` for `μ` of
degree shift `d`. -/
noncomputable def completedSlot1OfShift (d : ℤ) (μ : L →ₗ[R] L →ₗ[R] L)
    (hμ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → μ x y ∈ ℒ (i + j + d))
    (r r' : CompletedTensor R ℒ ℒ) : CompletedTripleTensor R ℒ :=
  fun p q l ↦ ∑ᶠ i : ℤ, completedSlot1Piece d μ hμ p q l i (r i q ⊗ₜ[R] r' (p - d - i) l)

/-- Second-slot graded-shift completed product `(r, r') ↦ ∑ a_i ⊗ (b_j * a'_k) ⊗ b'_l` for `μ` of
degree shift `d`. -/
noncomputable def completedSlot2OfShift (d : ℤ) (μ : L →ₗ[R] L →ₗ[R] L)
    (hμ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → μ x y ∈ ℒ (i + j + d))
    (r r' : CompletedTensor R ℒ ℒ) : CompletedTripleTensor R ℒ :=
  fun p q l ↦ ∑ᶠ j : ℤ, completedSlot2Piece d μ hμ p q l j (r p j ⊗ₜ[R] r' (q - d - j) l)

/-- Third-slot graded-shift completed product `(r, r') ↦ ∑ a_i ⊗ a'_k ⊗ (b_j * b'_l)` for `μ` of
degree shift `d`. -/
noncomputable def completedSlot3OfShift (d : ℤ) (μ : L →ₗ[R] L →ₗ[R] L)
    (hμ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → μ x y ∈ ℒ (i + j + d))
    (r r' : CompletedTensor R ℒ ℒ) : CompletedTripleTensor R ℒ :=
  fun p q l ↦ ∑ᶠ j : ℤ, completedSlot3Piece d μ hμ p q l j (r p j ⊗ₜ[R] r' q (l - d - j))

theorem completedSlot1OfShift_apply (d : ℤ) (μ : L →ₗ[R] L →ₗ[R] L)
    (hμ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → μ x y ∈ ℒ (i + j + d))
    (r r' : CompletedTensor R ℒ ℒ) (p q l : ℤ) :
    completedSlot1OfShift d μ hμ r r' p q l =
      ∑ᶠ i : ℤ, completedSlot1Piece d μ hμ p q l i (r i q ⊗ₜ[R] r' (p - d - i) l) := rfl

theorem completedSlot2OfShift_apply (d : ℤ) (μ : L →ₗ[R] L →ₗ[R] L)
    (hμ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → μ x y ∈ ℒ (i + j + d))
    (r r' : CompletedTensor R ℒ ℒ) (p q l : ℤ) :
    completedSlot2OfShift d μ hμ r r' p q l =
      ∑ᶠ j : ℤ, completedSlot2Piece d μ hμ p q l j (r p j ⊗ₜ[R] r' (q - d - j) l) := rfl

theorem completedSlot3OfShift_apply (d : ℤ) (μ : L →ₗ[R] L →ₗ[R] L)
    (hμ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → μ x y ∈ ℒ (i + j + d))
    (r r' : CompletedTensor R ℒ ℒ) (p q l : ℤ) :
    completedSlot3OfShift d μ hμ r r' p q l =
      ∑ᶠ j : ℤ, completedSlot3Piece d μ hμ p q l j (r p j ⊗ₜ[R] r' q (l - d - j)) := rfl

/-- Finite support for the summation in `completedSlot1OfShift`. -/
theorem hasFiniteSupport_slot1 (d : ℤ) (μ : L →ₗ[R] L →ₗ[R] L)
    (hμ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → μ x y ∈ ℒ (i + j + d))
    {r : CompletedTensor R ℒ ℒ} (hr : IsRowColFinite r) (r' : CompletedTensor R ℒ ℒ) (p q l : ℤ) :
    Function.HasFiniteSupport fun i : ℤ ↦
      completedSlot1Piece d μ hμ p q l i (r i q ⊗ₜ[R] r' (p - d - i) l) :=
  (hr.1 q).subset fun _ hi h0 ↦ hi (by dsimp only; rw [h0, zero_tmul, map_zero])

/-- Finite support for the summation in `completedSlot2OfShift`. -/
theorem hasFiniteSupport_slot2 (d : ℤ) (μ : L →ₗ[R] L →ₗ[R] L)
    (hμ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → μ x y ∈ ℒ (i + j + d))
    {r : CompletedTensor R ℒ ℒ} (hr : IsRowColFinite r) (r' : CompletedTensor R ℒ ℒ) (p q l : ℤ) :
    Function.HasFiniteSupport fun j : ℤ ↦
      completedSlot2Piece d μ hμ p q l j (r p j ⊗ₜ[R] r' (q - d - j) l) :=
  (hr.2 p).subset fun _ hj h0 ↦ hj (by dsimp only; rw [h0, zero_tmul, map_zero])

/-- Finite support for the summation in `completedSlot3OfShift`. -/
theorem hasFiniteSupport_slot3 (d : ℤ) (μ : L →ₗ[R] L →ₗ[R] L)
    (hμ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → μ x y ∈ ℒ (i + j + d))
    {r : CompletedTensor R ℒ ℒ} (hr : IsRowColFinite r) (r' : CompletedTensor R ℒ ℒ) (p q l : ℤ) :
    Function.HasFiniteSupport fun j : ℤ ↦
      completedSlot3Piece d μ hμ p q l j (r p j ⊗ₜ[R] r' q (l - d - j)) :=
  (hr.2 p).subset fun _ hj h0 ↦ hj (by dsimp only; rw [h0, zero_tmul, map_zero])

theorem completedSlot1OfShift_zero (d : ℤ)
    (h₀ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → (0 : L →ₗ[R] L →ₗ[R] L) x y ∈ ℒ (i + j + d))
    (r r' : CompletedTensor R ℒ ℒ) :
    completedSlot1OfShift d (0 : L →ₗ[R] L →ₗ[R] L) h₀ r r' = 0 := by
  ext p q l; simp [completedSlot1OfShift, completedSlot1Piece, μPieceTarget_zero]

theorem completedSlot2OfShift_zero (d : ℤ)
    (h₀ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → (0 : L →ₗ[R] L →ₗ[R] L) x y ∈ ℒ (i + j + d))
    (r r' : CompletedTensor R ℒ ℒ) :
    completedSlot2OfShift d (0 : L →ₗ[R] L →ₗ[R] L) h₀ r r' = 0 := by
  ext p q l
  simp [completedSlot2OfShift, completedSlot2Piece, completedSlot1Piece, μPieceTarget_zero]

theorem completedSlot3OfShift_zero (d : ℤ)
    (h₀ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → (0 : L →ₗ[R] L →ₗ[R] L) x y ∈ ℒ (i + j + d))
    (r r' : CompletedTensor R ℒ ℒ) :
    completedSlot3OfShift d (0 : L →ₗ[R] L →ₗ[R] L) h₀ r r' = 0 := by
  ext p q l; simp [completedSlot3OfShift, completedSlot3Piece, μPieceTarget_zero]

theorem completedSlot1OfShift_add (d : ℤ) {μ₁ μ₂ : L →ₗ[R] L →ₗ[R] L}
    (h₁ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → μ₁ x y ∈ ℒ (i + j + d))
    (h₂ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → μ₂ x y ∈ ℒ (i + j + d))
    (h₁₂ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → (μ₁ + μ₂) x y ∈ ℒ (i + j + d))
    {r : CompletedTensor R ℒ ℒ} (hr : IsRowColFinite r) (r' : CompletedTensor R ℒ ℒ) :
    completedSlot1OfShift d (μ₁ + μ₂) h₁₂ r r' =
      completedSlot1OfShift d μ₁ h₁ r r' + completedSlot1OfShift d μ₂ h₂ r r' := by
  ext p q l
  have hp (i : ℤ) : completedSlot1Piece d (μ₁ + μ₂) h₁₂ p q l i =
      completedSlot1Piece d μ₁ h₁ p q l i + completedSlot1Piece d μ₂ h₂ p q l i := by
    rw [completedSlot1Piece, completedSlot1Piece, completedSlot1Piece,
      μPieceTarget_add (μ₁ := μ₁) (μ₂ := μ₂)
        (fun {_ _} hx hy ↦ by
          simpa only [show i + (p - d - i) + d = p by omega] using h₁ i _ hx hy)
        (fun {_ _} hx hy ↦ by
          simpa only [show i + (p - d - i) + d = p by omega] using h₂ i _ hx hy),
      LinearMap.rTensor_add, LinearMap.add_comp]
  simp only [completedSlot1OfShift, Pi.add_apply, hp, LinearMap.add_apply]
  exact finsum_add_distrib (hasFiniteSupport_slot1 d μ₁ h₁ hr r' p q l)
    (hasFiniteSupport_slot1 d μ₂ h₂ hr r' p q l)

theorem completedSlot1OfShift_sub (d : ℤ) {μ₁ μ₂ : L →ₗ[R] L →ₗ[R] L}
    (h₁ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → μ₁ x y ∈ ℒ (i + j + d))
    (h₂ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → μ₂ x y ∈ ℒ (i + j + d))
    (h₁₂ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → (μ₁ - μ₂) x y ∈ ℒ (i + j + d))
    {r : CompletedTensor R ℒ ℒ} (hr : IsRowColFinite r) (r' : CompletedTensor R ℒ ℒ) :
    completedSlot1OfShift d (μ₁ - μ₂) h₁₂ r r' =
      completedSlot1OfShift d μ₁ h₁ r r' - completedSlot1OfShift d μ₂ h₂ r r' := by
  ext p q l
  have hp (i : ℤ) : completedSlot1Piece d (μ₁ - μ₂) h₁₂ p q l i =
      completedSlot1Piece d μ₁ h₁ p q l i - completedSlot1Piece d μ₂ h₂ p q l i := by
    rw [completedSlot1Piece, completedSlot1Piece, completedSlot1Piece,
      μPieceTarget_sub (μ₁ := μ₁) (μ₂ := μ₂)
        (fun {_ _} hx hy ↦ by
          simpa only [show i + (p - d - i) + d = p by omega] using h₁ i _ hx hy)
        (fun {_ _} hx hy ↦ by
          simpa only [show i + (p - d - i) + d = p by omega] using h₂ i _ hx hy),
      LinearMap.rTensor_sub, LinearMap.sub_comp]
  simp only [completedSlot1OfShift, Pi.sub_apply, hp, LinearMap.sub_apply]
  exact finsum_sub_distrib (hasFiniteSupport_slot1 d μ₁ h₁ hr r' p q l)
    (hasFiniteSupport_slot1 d μ₂ h₂ hr r' p q l)

/-- `completedSlot2OfShift` equals `completedSwap12` of `completedSlot1OfShift` on a flipped
left tensor. -/
theorem completedSlot2OfShift_eq_swap12_slot1 (d : ℤ) (μ : L →ₗ[R] L →ₗ[R] L)
    (hμ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → μ x y ∈ ℒ (i + j + d))
    (r r' : CompletedTensor R ℒ ℒ) :
    completedSlot2OfShift d μ hμ r r' =
      completedSwap12 R ℒ (completedSlot1OfShift d μ hμ (completedFlip R ℒ ℒ r) r') := by
  ext p q l
  have hsw : completedSwap12 R ℒ (completedSlot1OfShift d μ hμ (completedFlip R ℒ ℒ r) r') p q l =
      swap12Piece R ℒ p q l
        (completedSlot1OfShift d μ hμ (completedFlip R ℒ ℒ r) r' q p l) := rfl
  rw [hsw]; simp only [completedSlot2OfShift, completedSlot1OfShift, completedFlip_apply]
  rw [AddEquivClass.map_finsum]; refine finsum_congr fun j ↦ ?_
  dsimp only [completedSlot2Piece]; simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  congr 1

theorem completedSlot2OfShift_add (d : ℤ) {μ₁ μ₂ : L →ₗ[R] L →ₗ[R] L}
    (h₁ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → μ₁ x y ∈ ℒ (i + j + d))
    (h₂ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → μ₂ x y ∈ ℒ (i + j + d))
    (h₁₂ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → (μ₁ + μ₂) x y ∈ ℒ (i + j + d))
    {r : CompletedTensor R ℒ ℒ} (hr : IsRowColFinite r) (r' : CompletedTensor R ℒ ℒ) :
    completedSlot2OfShift d (μ₁ + μ₂) h₁₂ r r' =
      completedSlot2OfShift d μ₁ h₁ r r' + completedSlot2OfShift d μ₂ h₂ r r' := by
  rw [completedSlot2OfShift_eq_swap12_slot1, completedSlot1OfShift_add d h₁ h₂ h₁₂
    hr.completedFlip r', map_add, ← completedSlot2OfShift_eq_swap12_slot1,
    ← completedSlot2OfShift_eq_swap12_slot1]

theorem completedSlot2OfShift_sub (d : ℤ) {μ₁ μ₂ : L →ₗ[R] L →ₗ[R] L}
    (h₁ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → μ₁ x y ∈ ℒ (i + j + d))
    (h₂ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → μ₂ x y ∈ ℒ (i + j + d))
    (h₁₂ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → (μ₁ - μ₂) x y ∈ ℒ (i + j + d))
    {r : CompletedTensor R ℒ ℒ} (hr : IsRowColFinite r) (r' : CompletedTensor R ℒ ℒ) :
    completedSlot2OfShift d (μ₁ - μ₂) h₁₂ r r' =
      completedSlot2OfShift d μ₁ h₁ r r' - completedSlot2OfShift d μ₂ h₂ r r' := by
  rw [completedSlot2OfShift_eq_swap12_slot1, completedSlot1OfShift_sub d h₁ h₂ h₁₂
    hr.completedFlip r', map_sub, ← completedSlot2OfShift_eq_swap12_slot1,
    ← completedSlot2OfShift_eq_swap12_slot1]

theorem completedSlot3OfShift_add (d : ℤ) {μ₁ μ₂ : L →ₗ[R] L →ₗ[R] L}
    (h₁ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → μ₁ x y ∈ ℒ (i + j + d))
    (h₂ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → μ₂ x y ∈ ℒ (i + j + d))
    (h₁₂ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → (μ₁ + μ₂) x y ∈ ℒ (i + j + d))
    {r : CompletedTensor R ℒ ℒ} (hr : IsRowColFinite r) (r' : CompletedTensor R ℒ ℒ) :
    completedSlot3OfShift d (μ₁ + μ₂) h₁₂ r r' =
      completedSlot3OfShift d μ₁ h₁ r r' + completedSlot3OfShift d μ₂ h₂ r r' := by
  ext p q l
  have hp (j : ℤ) : completedSlot3Piece d (μ₁ + μ₂) h₁₂ p q l j =
      completedSlot3Piece d μ₁ h₁ p q l j + completedSlot3Piece d μ₂ h₂ p q l j := by
    rw [completedSlot3Piece, completedSlot3Piece, completedSlot3Piece,
      μPieceTarget_add (μ₁ := μ₁) (μ₂ := μ₂)
        (fun {_ _} hx hy ↦ by
          simpa only [show j + (l - d - j) + d = l by omega] using h₁ j _ hx hy)
        (fun {_ _} hx hy ↦ by
          simpa only [show j + (l - d - j) + d = l by omega] using h₂ j _ hx hy),
      LinearMap.lTensor_add, LinearMap.add_comp, LinearMap.comp_add]
  simp only [completedSlot3OfShift, Pi.add_apply, hp, LinearMap.add_apply]
  exact finsum_add_distrib (hasFiniteSupport_slot3 d μ₁ h₁ hr r' p q l)
    (hasFiniteSupport_slot3 d μ₂ h₂ hr r' p q l)

theorem completedSlot3OfShift_sub (d : ℤ) {μ₁ μ₂ : L →ₗ[R] L →ₗ[R] L}
    (h₁ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → μ₁ x y ∈ ℒ (i + j + d))
    (h₂ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → μ₂ x y ∈ ℒ (i + j + d))
    (h₁₂ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → (μ₁ - μ₂) x y ∈ ℒ (i + j + d))
    {r : CompletedTensor R ℒ ℒ} (hr : IsRowColFinite r) (r' : CompletedTensor R ℒ ℒ) :
    completedSlot3OfShift d (μ₁ - μ₂) h₁₂ r r' =
      completedSlot3OfShift d μ₁ h₁ r r' - completedSlot3OfShift d μ₂ h₂ r r' := by
  ext p q l
  have hp (j : ℤ) : completedSlot3Piece d (μ₁ - μ₂) h₁₂ p q l j =
      completedSlot3Piece d μ₁ h₁ p q l j - completedSlot3Piece d μ₂ h₂ p q l j :=
    LinearMap.ext fun w ↦ by
      rw [completedSlot3Piece, completedSlot3Piece, completedSlot3Piece,
        μPieceTarget_sub (μ₁ := μ₁) (μ₂ := μ₂)
          (fun {_ _} hx hy ↦ by
            simpa only [show j + (l - d - j) + d = l by omega] using h₁ j _ hx hy)
          (fun {_ _} hx hy ↦ by
            simpa only [show j + (l - d - j) + d = l by omega] using h₂ j _ hx hy),
        LinearMap.lTensor_sub]
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, map_sub]
  simp only [completedSlot3OfShift, Pi.sub_apply, hp, LinearMap.sub_apply]
  exact finsum_sub_distrib (hasFiniteSupport_slot3 d μ₁ h₁ hr r' p q l)
    (hasFiniteSupport_slot3 d μ₂ h₂ hr r' p q l)

theorem completedSlot1OfShift_congr (d : ℤ) {μ₁ μ₂ : L →ₗ[R] L →ₗ[R] L} (h : μ₁ = μ₂)
    (h₁ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → μ₁ x y ∈ ℒ (i + j + d))
    (h₂ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → μ₂ x y ∈ ℒ (i + j + d))
    (r r' : CompletedTensor R ℒ ℒ) :
    completedSlot1OfShift d μ₁ h₁ r r' = completedSlot1OfShift d μ₂ h₂ r r' := by
  subst h; rfl

theorem completedSlot2OfShift_congr (d : ℤ) {μ₁ μ₂ : L →ₗ[R] L →ₗ[R] L} (h : μ₁ = μ₂)
    (h₁ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → μ₁ x y ∈ ℒ (i + j + d))
    (h₂ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → μ₂ x y ∈ ℒ (i + j + d))
    (r r' : CompletedTensor R ℒ ℒ) :
    completedSlot2OfShift d μ₁ h₁ r r' = completedSlot2OfShift d μ₂ h₂ r r' := by
  subst h; rfl

theorem completedSlot3OfShift_congr (d : ℤ) {μ₁ μ₂ : L →ₗ[R] L →ₗ[R] L} (h : μ₁ = μ₂)
    (h₁ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → μ₁ x y ∈ ℒ (i + j + d))
    (h₂ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → μ₂ x y ∈ ℒ (i + j + d))
    (r r' : CompletedTensor R ℒ ℒ) :
    completedSlot3OfShift d μ₁ h₁ r r' = completedSlot3OfShift d μ₂ h₂ r r' := by
  subst h; rfl

theorem completedSlot1OfShift_neg (d : ℤ) {μ : L →ₗ[R] L →ₗ[R] L}
    (hμ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → μ x y ∈ ℒ (i + j + d))
    (hneg : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → (-μ) x y ∈ ℒ (i + j + d))
    {r : CompletedTensor R ℒ ℒ} (hr : IsRowColFinite r) (r' : CompletedTensor R ℒ ℒ) :
    completedSlot1OfShift d (-μ) hneg r r' = -completedSlot1OfShift d μ hμ r r' := by
  have hz : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j →
      (0 : L →ₗ[R] L →ₗ[R] L) x y ∈ ℒ (i + j + d) := fun _ _ {_ _} _ _ ↦ (ℒ _).zero_mem
  have hsub : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → (0 - μ) x y ∈ ℒ (i + j + d) :=
    fun i j {_ _} hx hy ↦ (zero_sub μ).symm ▸ hneg i j hx hy
  rw [completedSlot1OfShift_congr d (zero_sub μ).symm hneg hsub,
    completedSlot1OfShift_sub d hz hμ hsub hr r', completedSlot1OfShift_zero, zero_sub]

theorem completedSlot2OfShift_neg (d : ℤ) {μ : L →ₗ[R] L →ₗ[R] L}
    (hμ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → μ x y ∈ ℒ (i + j + d))
    (hneg : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → (-μ) x y ∈ ℒ (i + j + d))
    {r : CompletedTensor R ℒ ℒ} (hr : IsRowColFinite r) (r' : CompletedTensor R ℒ ℒ) :
    completedSlot2OfShift d (-μ) hneg r r' = -completedSlot2OfShift d μ hμ r r' := by
  have hz : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j →
      (0 : L →ₗ[R] L →ₗ[R] L) x y ∈ ℒ (i + j + d) := fun _ _ {_ _} _ _ ↦ (ℒ _).zero_mem
  have hsub : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → (0 - μ) x y ∈ ℒ (i + j + d) :=
    fun i j {_ _} hx hy ↦ (zero_sub μ).symm ▸ hneg i j hx hy
  rw [completedSlot2OfShift_congr d (zero_sub μ).symm hneg hsub,
    completedSlot2OfShift_sub d hz hμ hsub hr r', completedSlot2OfShift_zero, zero_sub]

theorem completedSlot3OfShift_neg (d : ℤ) {μ : L →ₗ[R] L →ₗ[R] L}
    (hμ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → μ x y ∈ ℒ (i + j + d))
    (hneg : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → (-μ) x y ∈ ℒ (i + j + d))
    {r : CompletedTensor R ℒ ℒ} (hr : IsRowColFinite r) (r' : CompletedTensor R ℒ ℒ) :
    completedSlot3OfShift d (-μ) hneg r r' = -completedSlot3OfShift d μ hμ r r' := by
  have hz : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j →
      (0 : L →ₗ[R] L →ₗ[R] L) x y ∈ ℒ (i + j + d) := fun _ _ {_ _} _ _ ↦ (ℒ _).zero_mem
  have hsub : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → (0 - μ) x y ∈ ℒ (i + j + d) :=
    fun i j {_ _} hx hy ↦ (zero_sub μ).symm ▸ hneg i j hx hy
  rw [completedSlot3OfShift_congr d (zero_sub μ).symm hneg hsub,
    completedSlot3OfShift_sub d hz hμ hsub hr r', completedSlot3OfShift_zero, zero_sub]

theorem completedSwap12_completedSlot1OfShift (d : ℤ) (μ : L →ₗ[R] L →ₗ[R] L)
    (hμ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → μ x y ∈ ℒ (i + j + d))
    {r : CompletedTensor R ℒ ℒ} (hr_symm : IsSymmCompletedTensor r) :
    completedSwap12 R ℒ (completedSlot1OfShift d μ hμ r r) =
      completedSlot2OfShift d μ hμ r r := by
  rw [completedSlot2OfShift_eq_swap12_slot1, hr_symm]

theorem completedSwap12_completedSlot2OfShift (d : ℤ) (μ : L →ₗ[R] L →ₗ[R] L)
    (hμ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → μ x y ∈ ℒ (i + j + d))
    {r : CompletedTensor R ℒ ℒ} (hr_symm : IsSymmCompletedTensor r) :
    completedSwap12 R ℒ (completedSlot2OfShift d μ hμ r r) =
      completedSlot1OfShift d μ hμ r r := by
  rw [← completedSwap12_completedSlot1OfShift d μ hμ hr_symm, completedSwap12_completedSwap12]

private def slot1Gen (d : ℤ) (μ : L →ₗ[R] L →ₗ[R] L)
    (hμ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → μ x y ∈ ℒ (i + j + d))
    (p q l i k : ℤ) (hp : i + k + d = p) :
    ((ℒ i ⊗[R] ℒ q) ⊗[R] (ℒ k ⊗[R] ℒ l)) →ₗ[R] ℒ p ⊗[R] (ℒ q ⊗[R] ℒ l) :=
  (μPieceTarget (μ := μ) (fun {_ _} hx hy ↦ by
    simpa only [hp] using hμ i k hx hy)).rTensor (ℒ q ⊗[R] ℒ l) ∘ₗ
    (TensorProduct.tensorTensorTensorComm R (ℒ i) (ℒ q) (ℒ k) (ℒ l)).toLinearMap

private def slot3Gen (d : ℤ) (μ : L →ₗ[R] L →ₗ[R] L)
    (hμ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → μ x y ∈ ℒ (i + j + d))
    (p q l j k : ℤ) (hl : j + k + d = l) :
    ((ℒ p ⊗[R] ℒ j) ⊗[R] (ℒ q ⊗[R] ℒ k)) →ₗ[R] ℒ p ⊗[R] (ℒ q ⊗[R] ℒ l) :=
  (TensorProduct.assoc R (ℒ p) (ℒ q) (ℒ l)).toLinearMap ∘ₗ
    (μPieceTarget (μ := μ) (fun {_ _} hx hy ↦ by
      simpa only [hl] using hμ j k hx hy)).lTensor (ℒ p ⊗[R] ℒ q) ∘ₗ
    (TensorProduct.tensorTensorTensorComm R (ℒ p) (ℒ j) (ℒ q) (ℒ k)).toLinearMap

theorem completedSwap12_completedSlot3OfShift (d : ℤ) (μ : L →ₗ[R] L →ₗ[R] L)
    (hμ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → μ x y ∈ ℒ (i + j + d))
    (hμ_flip : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → μ.flip x y ∈ ℒ (i + j + d))
    (r : CompletedTensor R ℒ ℒ) :
    completedSwap12 R ℒ (completedSlot3OfShift d μ hμ r r) =
      completedSlot3OfShift d μ.flip hμ_flip r r := by
  have hgen (p q l j k : ℤ) (hl : j + k + d = l) (hk : k + j + d = l)
      (w₁ : ℒ q ⊗[R] ℒ j) (w₂ : ℒ p ⊗[R] ℒ k) :
      swap12Piece R ℒ p q l (slot3Gen d μ hμ q p l j k hl (w₁ ⊗ₜ[R] w₂)) =
        slot3Gen d μ.flip hμ_flip p q l k j hk (w₂ ⊗ₜ[R] w₁) := by
    induction w₁ using TensorProduct.inductionOn with
    | tmul _ _ => induction w₂ using TensorProduct.inductionOn with
      | tmul _ _ =>
        simp only [slot3Gen, LinearMap.comp_apply, LinearEquiv.coe_coe,
          tensorTensorTensorComm_tmul, LinearMap.lTensor_tmul, TensorProduct.assoc_tmul,
          swap12Piece_tmul]; rfl
      | add _ _ ih₁ ih₂ => simp only [tmul_add, add_tmul, map_add, ih₁, ih₂]
    | add _ _ ih₁ ih₂ => simp only [add_tmul, tmul_add, map_add, ih₁, ih₂]
  ext p q l
  have hswap : completedSwap12 R ℒ (completedSlot3OfShift d μ hμ r r) p q l =
      swap12Piece R ℒ p q l (completedSlot3OfShift d μ hμ r r q p l) := rfl
  rw [hswap]; simp only [completedSlot3OfShift]
  rw [AddEquivClass.map_finsum, ← finsum_comp_equiv (Equiv.subLeft (l - d))]
  refine finsum_congr fun k ↦ ?_
  have heq : ∀ (j' : ℤ) (_ : j' = k),
      swap12Piece R ℒ p q l (slot3Gen d μ hμ q p l (l - d - k) j' (by omega)
        (r q (l - d - k) ⊗ₜ[R] r p j')) =
      slot3Gen d μ.flip hμ_flip p q l k (l - d - k) (by omega)
        (r p k ⊗ₜ[R] r q (l - d - k)) := by
    rintro j' rfl; exact hgen p q l (l - d - j') j' (by omega) (by omega) _ _
  exact heq (l - d - (l - d - k)) (by omega)

theorem completedSwap23_completedSlot1OfShift (d : ℤ) (μ : L →ₗ[R] L →ₗ[R] L)
    (hμ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → μ x y ∈ ℒ (i + j + d))
    (hμ_flip : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → μ.flip x y ∈ ℒ (i + j + d))
    (r : CompletedTensor R ℒ ℒ) :
    completedSwap23 R ℒ (completedSlot1OfShift d μ hμ r r) =
      completedSlot1OfShift d μ.flip hμ_flip r r := by
  have hgen (p q l i k : ℤ) (hp : i + k + d = p) (hk : k + i + d = p)
      (w₁ : ℒ i ⊗[R] ℒ l) (w₂ : ℒ k ⊗[R] ℒ q) :
      (TensorProduct.comm R (ℒ l) (ℒ q)).lTensor (ℒ p)
        (slot1Gen d μ hμ p l q i k hp (w₁ ⊗ₜ[R] w₂)) =
        slot1Gen d μ.flip hμ_flip p q l k i hk (w₂ ⊗ₜ[R] w₁) := by
    induction w₁ using TensorProduct.inductionOn with
    | tmul _ _ => induction w₂ using TensorProduct.inductionOn with
      | tmul _ _ =>
        simp only [slot1Gen, LinearMap.comp_apply, LinearEquiv.coe_coe,
          tensorTensorTensorComm_tmul, LinearMap.rTensor_tmul, LinearEquiv.lTensor_tmul,
          TensorProduct.comm_tmul]; rfl
      | add _ _ ih₁ ih₂ => simp only [tmul_add, add_tmul, map_add, ih₁, ih₂]
    | add _ _ ih₁ ih₂ => simp only [add_tmul, tmul_add, map_add, ih₁, ih₂]
  ext p q l; simp only [completedSwap23_apply, completedSlot1OfShift]
  rw [AddEquivClass.map_finsum, ← finsum_comp_equiv (Equiv.subLeft (p - d))]
  refine finsum_congr fun k ↦ ?_
  have heq : ∀ (i' : ℤ) (_ : i' = k),
      (TensorProduct.comm R (ℒ l) (ℒ q)).lTensor (ℒ p)
        (slot1Gen d μ hμ p l q (p - d - k) i' (by omega) (r (p - d - k) l ⊗ₜ[R] r i' q)) =
      slot1Gen d μ.flip hμ_flip p q l k (p - d - k) (by omega)
        (r k q ⊗ₜ[R] r (p - d - k) l) := by
    rintro i' rfl; exact hgen p q l (p - d - i') i' (by omega) (by omega) _ _
  exact heq (p - d - (p - d - k)) (by omega)

theorem completedSwap23_completedSlot2OfShift (d : ℤ) (μ : L →ₗ[R] L →ₗ[R] L)
    (hμ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → μ x y ∈ ℒ (i + j + d))
    {r : CompletedTensor R ℒ ℒ} (hr_symm : IsSymmCompletedTensor r) :
    completedSwap23 R ℒ (completedSlot2OfShift d μ hμ r r) =
      completedSlot3OfShift d μ hμ r r := by
  ext p q l; simp only [completedSwap23_apply, completedSlot2OfShift, completedSlot3OfShift]
  rw [AddEquivClass.map_finsum]; refine finsum_congr fun j ↦ ?_
  have hrj : r (l - d - j) q = TensorProduct.comm R (ℒ q) (ℒ (l - d - j)) (r q (l - d - j)) := by
    rw [← completedFlip_apply, hr_symm]
  rw [hrj]
  induction r p j using TensorProduct.inductionOn with
  | tmul u₁ v₁ => induction r q (l - d - j) using TensorProduct.inductionOn with
    | tmul u₂ v₂ =>
      simp only [TensorProduct.comm_tmul, completedSlot2Piece_tmul, completedSlot3Piece_tmul,
        LinearEquiv.lTensor_tmul]
    | add _ _ ih₁ ih₂ => simp only [map_add, tmul_add, ih₁, ih₂]
  | add _ _ ih₁ ih₂ => simp only [add_tmul, map_add, ih₁, ih₂]

theorem completedSwap23_completedSlot3OfShift (d : ℤ) (μ : L →ₗ[R] L →ₗ[R] L)
    (hμ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → μ x y ∈ ℒ (i + j + d))
    {r : CompletedTensor R ℒ ℒ} (hr_symm : IsSymmCompletedTensor r) :
    completedSwap23 R ℒ (completedSlot3OfShift d μ hμ r r) =
      completedSlot2OfShift d μ hμ r r := by
  rw [← completedSwap23_completedSlot2OfShift d μ hμ hr_symm, completedSwap23_completedSwap23]

end GradedShiftSlots
end SlotOperations

end Papers.arxiv_2507_00492
