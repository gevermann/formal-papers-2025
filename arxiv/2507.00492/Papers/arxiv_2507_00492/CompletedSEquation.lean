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

public import Papers.arxiv_2507_00492.CompletedSlots
import Mathlib.Tactic.Abel

/-!
# Coboundary Completed Pre-Lie Bialgebras (Proposition 4.6)

Completed coboundary coproduct `completedPreLieCoboundary`, proof that every
symmetric completed solution of the `S`-equation produces a completed pre-Lie bialgebra
(`isCompletedPreLieBialgebra_completedPreLieCoboundary`, Proposition 4.6 `\label{pL-coboundary}`),
and finite-dimensional specialization `preLieCoboundary` / `isPreLieBialgebra_preLieCoboundary`
from Section 4 of `arXiv:2507.00492v1`, proved under standard Lean axioms.
-/

@[expose] public section
namespace Papers.arxiv_2507_00492

open TensorProduct PreNovikovRing PreNovikovAlgebra
open scoped TensorProduct DirectSum LaurentPolynomial

private theorem swap12Piece_tmul {R C : Type*} [CommRing R] [AddCommGroup C] [Module R C]
    {𝒞 : ℤ → Submodule R C} (i j l : ℤ) (x : 𝒞 j) (y : 𝒞 i) (z : 𝒞 l) :
    swap12Piece R 𝒞 i j l (x ⊗ₜ[R] (y ⊗ₜ[R] z)) = y ⊗ₜ[R] (x ⊗ₜ[R] z) := rfl


/-! ### 3. Coboundary Completed Pre-Lie Bialgebras (Proposition 4.6) -/

section CoboundaryBialgebra
section HomMapHelpers
variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L] {ℒ : ℤ → Submodule R L}

private def homMapPieceEq {i p : ℤ} {f : L →ₗ[R] L}
    (hf : ∀ {x : L}, x ∈ ℒ i → f x ∈ ℒ p) : ℒ i →ₗ[R] ℒ p where
  toFun u := ⟨f u.val, hf u.2⟩
  map_add' _ _ := Subtype.ext (by simp)
  map_smul' _ _ := Subtype.ext (by simp)

@[simp] private theorem val_homMapPieceEq {i p : ℤ} {f : L →ₗ[R] L}
    (hf : ∀ {x : L}, x ∈ ℒ i → f x ∈ ℒ p) (u : ℒ i) : (homMapPieceEq hf u).val = f u.val := rfl

private def homMapPiece {d : ℤ} {f : L →ₗ[R] L}
    (hf : ∀ (i : ℤ) {x : L}, x ∈ ℒ i → f x ∈ ℒ (i + d)) (p : ℤ) : ℒ (p - d) →ₗ[R] ℒ p :=
  homMapPieceEq fun {_} hx ↦ by simpa only [show p - d + d = p by omega] using hf (p - d) hx

@[simp] private theorem val_homMapPiece {d : ℤ} {f : L →ₗ[R] L}
    (hf : ∀ (i : ℤ) {x : L}, x ∈ ℒ i → f x ∈ ℒ (i + d)) (p : ℤ) (u : ℒ (p - d)) :
    (homMapPiece hf p u).val = f u.val := rfl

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

private def slot2Gen (d : ℤ) (μ : L →ₗ[R] L →ₗ[R] L)
    (hμ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → μ x y ∈ ℒ (i + j + d))
    (p q l j k : ℤ) (hq : j + k + d = q) :
    ((ℒ p ⊗[R] ℒ j) ⊗[R] (ℒ k ⊗[R] ℒ l)) →ₗ[R] ℒ p ⊗[R] (ℒ q ⊗[R] ℒ l) :=
  (swap12Piece R ℒ p q l).toLinearMap ∘ₗ slot1Gen d μ hμ q p l j k hq ∘ₗ
    (TensorProduct.comm R (ℒ p) (ℒ j)).toLinearMap.rTensor (ℒ k ⊗[R] ℒ l)

private theorem completedSlot1Piece_eq_slot1Gen (d : ℤ) (μ : L →ₗ[R] L →ₗ[R] L)
    (hμ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → μ x y ∈ ℒ (i + j + d))
    (p q l i : ℤ) (w : (ℒ i ⊗[R] ℒ q) ⊗[R] (ℒ (p - d - i) ⊗[R] ℒ l)) :
    completedSlot1Piece d μ hμ p q l i w =
      slot1Gen d μ hμ p q l i (p - d - i) (by omega) w := by
  induction w using TensorProduct.inductionOn with
  | tmul w₁ w₂ =>
    induction w₁ using TensorProduct.inductionOn with
    | tmul _ _ =>
      induction w₂ using TensorProduct.inductionOn with
      | tmul _ _ => rfl
      | add _ _ ih₁ ih₂ => simp only [tmul_add, map_add, ih₁, ih₂]
    | add _ _ ih₁ ih₂ => simp only [add_tmul, map_add, ih₁, ih₂]
  | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]

private theorem completedSlot2Piece_eq_slot2Gen (d : ℤ) (μ : L →ₗ[R] L →ₗ[R] L)
    (hμ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → μ x y ∈ ℒ (i + j + d))
    (p q l j : ℤ) (w : (ℒ p ⊗[R] ℒ j) ⊗[R] (ℒ (q - d - j) ⊗[R] ℒ l)) :
    completedSlot2Piece d μ hμ p q l j w =
      slot2Gen d μ hμ p q l j (q - d - j) (by omega) w := by
  induction w using TensorProduct.inductionOn with
  | tmul w₁ w₂ =>
    induction w₁ using TensorProduct.inductionOn with
    | tmul _ _ =>
      induction w₂ using TensorProduct.inductionOn with
      | tmul _ _ => rfl
      | add _ _ ih₁ ih₂ => simp only [tmul_add, map_add, ih₁, ih₂]
    | add _ _ ih₁ ih₂ => simp only [add_tmul, map_add, ih₁, ih₂]
  | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]

private theorem completedSlot3Piece_eq_slot3Gen (d : ℤ) (μ : L →ₗ[R] L →ₗ[R] L)
    (hμ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → μ x y ∈ ℒ (i + j + d))
    (p q l j : ℤ) (w : (ℒ p ⊗[R] ℒ j) ⊗[R] (ℒ q ⊗[R] ℒ (l - d - j))) :
    completedSlot3Piece d μ hμ p q l j w =
      slot3Gen d μ hμ p q l j (l - d - j) (by omega) w := by
  induction w using TensorProduct.inductionOn with
  | tmul w₁ w₂ =>
    induction w₁ using TensorProduct.inductionOn with
    | tmul _ _ =>
      induction w₂ using TensorProduct.inductionOn with
      | tmul _ _ => rfl
      | add _ _ ih₁ ih₂ => simp only [tmul_add, map_add, ih₁, ih₂]
    | add _ _ ih₁ ih₂ => simp only [add_tmul, map_add, ih₁, ih₂]
  | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]

private theorem completedSlot1Piece_zero_rTensor {d : ℤ} {μ : L →ₗ[R] L →ₗ[R] L}
    (hμ0 : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → μ x y ∈ ℒ (i + j + 0))
    {f : L →ₗ[R] L} (hf : ∀ (i : ℤ) {x : L}, x ∈ ℒ i → f x ∈ ℒ (i + d))
    {ν : L →ₗ[R] L →ₗ[R] L}
    (hν : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → ν x y ∈ ℒ (i + j + d))
    (hν_eq : ∀ x y : L, f (μ x y) = ν x y)
    (p q l i : ℤ) (w₁ : ℒ i ⊗[R] ℒ q) (w₂ : ∀ k : ℤ, ℒ k ⊗[R] ℒ l) :
    (homMapPiece hf p).rTensor (ℒ q ⊗[R] ℒ l)
        (completedSlot1Piece 0 μ hμ0 (p - d) q l i (w₁ ⊗ₜ[R] w₂ (p - d - 0 - i))) =
      completedSlot1Piece d ν hν p q l i (w₁ ⊗ₜ[R] w₂ (p - d - i)) := by
  rw [completedSlot1Piece_eq_slot1Gen]
  have hk : ∀ (k : ℤ) (_ : k = p - d - i),
      (homMapPiece hf p).rTensor (ℒ q ⊗[R] ℒ l)
        (slot1Gen 0 μ hμ0 (p - d) q l i k (by omega) (w₁ ⊗ₜ[R] w₂ k)) =
      completedSlot1Piece d ν hν p q l i (w₁ ⊗ₜ[R] w₂ (p - d - i)) := by
    rintro k rfl
    induction w₁ using TensorProduct.inductionOn with
    | tmul u₁ v₁ => induction w₂ (p - d - i) using TensorProduct.inductionOn with
      | tmul u₂ v₂ =>
        simp only [slot1Gen, completedSlot1Piece_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe,
          tensorTensorTensorComm_tmul, LinearMap.rTensor_tmul]
        congr 1; apply Subtype.ext; simp only [val_homMapPiece]; exact hν_eq _ _
      | add _ _ ih₁ ih₂ => simp only [tmul_add, map_add, ih₁, ih₂]
    | add _ _ ih₁ ih₂ => simp only [add_tmul, map_add, ih₁, ih₂]
  exact hk (p - d - 0 - i) (by omega)

private theorem completedSlot3Piece_zero_sub_lTensor {d : ℤ} {μ : L →ₗ[R] L →ₗ[R] L}
    (hμ0 : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → μ x y ∈ ℒ (i + j + 0))
    {f : L →ₗ[R] L} (hf : ∀ (i : ℤ) {x : L}, x ∈ ℒ i → f x ∈ ℒ (i + d))
    {ν : L →ₗ[R] L →ₗ[R] L}
    (hν : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → ν x y ∈ ℒ (i + j + d))
    (hν_eq : ∀ x y : L, f (μ x y) = ν x y)
    (p q l j : ℤ) (w₁ : ℒ p ⊗[R] ℒ j) (w₂ : ∀ k : ℤ, ℒ q ⊗[R] ℒ k) :
    ((homMapPiece hf l).lTensor (ℒ q)).lTensor (ℒ p)
        (completedSlot3Piece 0 μ hμ0 p q (l - d) j (w₁ ⊗ₜ[R] w₂ (l - d - 0 - j))) =
      completedSlot3Piece d ν hν p q l j (w₁ ⊗ₜ[R] w₂ (l - d - j)) := by
  rw [completedSlot3Piece_eq_slot3Gen]
  have hk : ∀ (k : ℤ) (_ : k = l - d - j),
      ((homMapPiece hf l).lTensor (ℒ q)).lTensor (ℒ p)
        (slot3Gen 0 μ hμ0 p q (l - d) j k (by omega) (w₁ ⊗ₜ[R] w₂ k)) =
      completedSlot3Piece d ν hν p q l j (w₁ ⊗ₜ[R] w₂ (l - d - j)) := by
    rintro k rfl
    induction w₁ using TensorProduct.inductionOn with
    | tmul u₁ v₁ => induction w₂ (l - d - j) using TensorProduct.inductionOn with
      | tmul u₂ v₂ =>
        simp only [slot3Gen, completedSlot3Piece_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe,
          tensorTensorTensorComm_tmul, LinearMap.lTensor_tmul, TensorProduct.assoc_tmul]
        congr 2; apply Subtype.ext; simp only [val_homMapPiece]; exact hν_eq _ _
      | add _ _ ih₁ ih₂ => simp only [tmul_add, map_add, ih₁, ih₂]
    | add _ _ ih₁ ih₂ => simp only [add_tmul, map_add, ih₁, ih₂]
  exact hk (l - d - 0 - j) (by omega)

private theorem completedSlot2Piece_zero_arg (μ : L →ₗ[R] L →ₗ[R] L)
    (hμ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → μ x y ∈ ℒ (i + j + 0))
    (p q l j : ℤ) (w₁ : ℒ p ⊗[R] ℒ j) (w₂ : ∀ k : ℤ, ℒ k ⊗[R] ℒ l) :
    completedSlot2Piece 0 μ hμ p q l j (w₁ ⊗ₜ[R] w₂ (q - 0 - j)) =
      slot2Gen 0 μ hμ p q l j (q - j) (by omega) (w₁ ⊗ₜ[R] w₂ (q - j)) := by
  rw [completedSlot2Piece_eq_slot2Gen]
  have hk : ∀ (k : ℤ) (_ : k = q - j),
      slot2Gen 0 μ hμ p q l j k (by omega) (w₁ ⊗ₜ[R] w₂ k) =
        slot2Gen 0 μ hμ p q l j (q - j) (by omega) (w₁ ⊗ₜ[R] w₂ (q - j)) := by
    rintro k rfl; rfl
  exact hk (q - 0 - j) (by omega)

private theorem completedSlot3Piece_zero_arg (μ : L →ₗ[R] L →ₗ[R] L)
    (hμ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → μ x y ∈ ℒ (i + j + 0))
    (p q l j : ℤ) (w₁ : ℒ p ⊗[R] ℒ j) (w₂ : ∀ k : ℤ, ℒ q ⊗[R] ℒ k) :
    completedSlot3Piece 0 μ hμ p q l j (w₁ ⊗ₜ[R] w₂ (l - 0 - j)) =
      slot3Gen 0 μ hμ p q l j (l - j) (by omega) (w₁ ⊗ₜ[R] w₂ (l - j)) := by
  rw [completedSlot3Piece_eq_slot3Gen]
  have hk : ∀ (k : ℤ) (_ : k = l - j),
      slot3Gen 0 μ hμ p q l j k (by omega) (w₁ ⊗ₜ[R] w₂ k) =
        slot3Gen 0 μ hμ p q l j (l - j) (by omega) (w₁ ⊗ₜ[R] w₂ (l - j)) := by
    rintro k rfl; rfl
  exact hk (l - 0 - j) (by omega)

private theorem slot1Gen_eq_completedSlot1Piece (d : ℤ) (μ : L →ₗ[R] L →ₗ[R] L)
    (hμ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → μ x y ∈ ℒ (i + j + d))
    (p q l : ℤ) (w₁ : ∀ a : ℤ, ℒ a ⊗[R] ℒ q) (w₂ : ∀ b : ℤ, ℒ b ⊗[R] ℒ l)
    {a b k : ℤ} (ha : a = k) (hb : b = p - d - k) (hp : a + b + d = p) :
    slot1Gen d μ hμ p q l a b hp (w₁ a ⊗ₜ[R] w₂ b) =
      completedSlot1Piece d μ hμ p q l k (w₁ k ⊗ₜ[R] w₂ (p - d - k)) := by
  subst ha hb; rfl

private theorem slot2Gen_eq_completedSlot2Piece (d : ℤ) (μ : L →ₗ[R] L →ₗ[R] L)
    (hμ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → μ x y ∈ ℒ (i + j + d))
    (p q l : ℤ) (w₁ : ∀ a : ℤ, ℒ p ⊗[R] ℒ a) (w₂ : ∀ b : ℤ, ℒ b ⊗[R] ℒ l)
    {a b k : ℤ} (ha : a = k) (hb : b = q - d - k) (hq : a + b + d = q) :
    slot2Gen d μ hμ p q l a b hq (w₁ a ⊗ₜ[R] w₂ b) =
      completedSlot2Piece d μ hμ p q l k (w₁ k ⊗ₜ[R] w₂ (q - d - k)) := by
  subst ha hb; rfl

private theorem slot3Gen_eq_completedSlot3Piece (d : ℤ) (μ : L →ₗ[R] L →ₗ[R] L)
    (hμ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → μ x y ∈ ℒ (i + j + d))
    (p q l : ℤ) (w₁ : ∀ a : ℤ, ℒ p ⊗[R] ℒ a) (w₂ : ∀ b : ℤ, ℒ q ⊗[R] ℒ b)
    {a b k : ℤ} (ha : a = k) (hb : b = l - d - k) (hl : a + b + d = l) :
    slot3Gen d μ hμ p q l a b hl (w₁ a ⊗ₜ[R] w₂ b) =
      completedSlot3Piece d μ hμ p q l k (w₁ k ⊗ₜ[R] w₂ (l - d - k)) := by
  subst ha hb; rfl
end HomMapHelpers

section DecompositionMapHelpers
variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable (ℒ : ℤ → Submodule R L) [DirectSum.Decomposition ℒ]

private theorem eq_zero_of_hom₂ {M : Type*} [AddCommGroup M] (F : L → L → M)
    (h0L : ∀ y, F 0 y = 0) (h0R : ∀ x, F x 0 = 0)
    (haddL : ∀ x₁ x₂ y, F (x₁ + x₂) y = F x₁ y + F x₂ y)
    (haddR : ∀ x y₁ y₂, F x (y₁ + y₂) = F x y₁ + F x y₂)
    (hhom : ∀ {d₁ d₂ : ℤ} {a b : L}, a ∈ ℒ d₁ → b ∈ ℒ d₂ → F a b = 0) (a b : L) :
    F a b = 0 := by
  induction a using DirectSum.Decomposition.inductionOn ℒ with
  | zero => exact h0L b
  | @homogeneous d₁ u =>
    induction b using DirectSum.Decomposition.inductionOn ℒ with
    | zero => exact h0R u.val
    | @homogeneous d₂ v => exact hhom u.2 v.2
    | add b₁ b₂ ih₁ ih₂ => rw [haddR, ih₁, ih₂, add_zero]
  | add a₁ a₂ ih₁ ih₂ => rw [haddL, ih₁, ih₂, add_zero]

private theorem ml_zero_fn (t : CompletedTensor R ℒ ℒ) :
    completedMapLeft ℒ ℒ ℒ (0 : L →ₗ[R] L) t = 0 := by ext p q; simp [completedMapLeft_apply]

private theorem mr_zero_fn (t : CompletedTensor R ℒ ℒ) :
    completedMapRight ℒ ℒ ℒ (0 : L →ₗ[R] L) t = 0 :=
  (completedFlip R ℒ ℒ).injective <| by rw [completedFlip_completedMapRight, ml_zero_fn, map_zero]

private theorem ml_zero_t (f : L →ₗ[R] L) :
    completedMapLeft ℒ ℒ ℒ f (0 : CompletedTensor R ℒ ℒ) = 0 := by
  ext p q; simp [completedMapLeft_apply]

private theorem mr_zero_t (f : L →ₗ[R] L) :
    completedMapRight ℒ ℒ ℒ f (0 : CompletedTensor R ℒ ℒ) = 0 :=
  (completedFlip R ℒ ℒ).injective <| by rw [completedFlip_completedMapRight, map_zero, ml_zero_t]

private theorem ml_add_fn (f₁ f₂ : L →ₗ[R] L) {t : CompletedTensor R ℒ ℒ} (ht : IsRowColFinite t) :
    completedMapLeft ℒ ℒ ℒ (f₁ + f₂) t =
      completedMapLeft ℒ ℒ ℒ f₁ t + completedMapLeft ℒ ℒ ℒ f₂ t := by
  ext p q; simp only [completedMapLeft_apply, Pi.add_apply, LinearMap.comp_add, LinearMap.add_comp,
    LinearMap.rTensor_add, LinearMap.add_apply]
  exact finsum_add_distrib ((ht.1 q).subset fun _ hi h0 ↦ hi (by simp [h0]))
    ((ht.1 q).subset fun _ hi h0 ↦ hi (by simp [h0]))

private theorem ml_sub_fn (f₁ f₂ : L →ₗ[R] L) {t : CompletedTensor R ℒ ℒ} (ht : IsRowColFinite t) :
    completedMapLeft ℒ ℒ ℒ (f₁ - f₂) t =
      completedMapLeft ℒ ℒ ℒ f₁ t - completedMapLeft ℒ ℒ ℒ f₂ t := by
  ext p q; simp only [completedMapLeft_apply, Pi.sub_apply, LinearMap.comp_sub, LinearMap.sub_comp,
    LinearMap.rTensor_sub, LinearMap.sub_apply]
  exact finsum_sub_distrib ((ht.1 q).subset fun _ hi h0 ↦ hi (by simp [h0]))
    ((ht.1 q).subset fun _ hi h0 ↦ hi (by simp [h0]))

private theorem ml_smul_fn (c : R) (f : L →ₗ[R] L) {t : CompletedTensor R ℒ ℒ}
    (ht : IsRowColFinite t) :
    completedMapLeft ℒ ℒ ℒ (c • f) t = c • completedMapLeft ℒ ℒ ℒ f t := by
  ext p q; simp only [completedMapLeft_apply, Pi.smul_apply, LinearMap.comp_smul,
    LinearMap.smul_comp, LinearMap.rTensor_smul, LinearMap.smul_apply]
  exact (smul_finsum' c ((ht.1 q).subset fun _ hi h0 ↦ hi (by simp [h0]))).symm

private theorem mr_add_fn (g₁ g₂ : L →ₗ[R] L) {t : CompletedTensor R ℒ ℒ} (ht : IsRowColFinite t) :
    completedMapRight ℒ ℒ ℒ (g₁ + g₂) t =
      completedMapRight ℒ ℒ ℒ g₁ t + completedMapRight ℒ ℒ ℒ g₂ t :=
  (completedFlip R ℒ ℒ).injective <| by
    simpa only [map_add, completedFlip_completedMapRight] using ml_add_fn ℒ g₁ g₂ ht.completedFlip

private theorem mr_sub_fn (g₁ g₂ : L →ₗ[R] L) {t : CompletedTensor R ℒ ℒ} (ht : IsRowColFinite t) :
    completedMapRight ℒ ℒ ℒ (g₁ - g₂) t =
      completedMapRight ℒ ℒ ℒ g₁ t - completedMapRight ℒ ℒ ℒ g₂ t :=
  (completedFlip R ℒ ℒ).injective <| by
    simpa only [map_sub, completedFlip_completedMapRight] using ml_sub_fn ℒ g₁ g₂ ht.completedFlip

private theorem mr_smul_fn (c : R) (g : L →ₗ[R] L) {t : CompletedTensor R ℒ ℒ}
    (ht : IsRowColFinite t) :
    completedMapRight ℒ ℒ ℒ (c • g) t = c • completedMapRight ℒ ℒ ℒ g t :=
  (completedFlip R ℒ ℒ).injective <| by
    simpa only [map_smul, completedFlip_completedMapRight] using ml_smul_fn ℒ c g ht.completedFlip

variable {ℒ}

private theorem ml_of_hom_eq {d i p : ℤ} {f : L →ₗ[R] L}
    (hf : ∀ (k : ℤ) {x : L}, x ∈ ℒ k → f x ∈ ℒ (k + d)) (hi : i + d = p)
    (t : CompletedTensor R ℒ ℒ) (q : ℤ) :
    completedMapLeft ℒ ℒ ℒ f t p q =
      (homMapPieceEq (f := f) (fun {_} hx ↦ hi ▸ hf i hx)).rTensor (ℒ q) (t i q) := by
  rw [completedMapLeft_apply, finsum_eq_single _ i fun k hk ↦ by
    have h0 : gradedProj ℒ p ∘ₗ f ∘ₗ (ℒ k).subtype = 0 := LinearMap.ext fun u ↦
      gradedProj_of_mem_ne ℒ (hf k u.2) (by omega)
    rw [h0, LinearMap.rTensor_zero, LinearMap.zero_apply]]
  exact congrArg (fun g : ℒ i →ₗ[R] ℒ p ↦ g.rTensor (ℒ q) (t i q))
    (LinearMap.ext fun u ↦ gradedProj_of_mem_same ℒ (hi ▸ hf i u.2))

private theorem ml_of_hom {d : ℤ} {f : L →ₗ[R] L}
    (hf : ∀ (i : ℤ) {x : L}, x ∈ ℒ i → f x ∈ ℒ (i + d)) (t : CompletedTensor R ℒ ℒ) (p q : ℤ) :
    completedMapLeft ℒ ℒ ℒ f t p q = (homMapPiece hf p).rTensor (ℒ q) (t (p - d) q) :=
  ml_of_hom_eq hf (by omega) t q

private theorem mr_of_hom {d : ℤ} {f : L →ₗ[R] L}
    (hf : ∀ (i : ℤ) {x : L}, x ∈ ℒ i → f x ∈ ℒ (i + d)) (t : CompletedTensor R ℒ ℒ) (p q : ℤ) :
    completedMapRight ℒ ℒ ℒ f t p q = (homMapPiece hf q).lTensor (ℒ p) (t p (q - d)) := by
  have h := congrArg (TensorProduct.comm R (ℒ q) (ℒ p))
    (ml_of_hom hf (completedFlip R ℒ ℒ t) q p)
  rw [← completedFlip_apply, completedFlip_completedMapLeft, completedFlip_completedFlip] at h
  rw [h, completedFlip_apply]
  induction t p (q - d) using TensorProduct.inductionOn <;> simp_all

private theorem ml_add_of_hom {d : ℤ} {f : L →ₗ[R] L}
    (hf : ∀ (i : ℤ) {x : L}, x ∈ ℒ i → f x ∈ ℒ (i + d)) (t₁ t₂ : CompletedTensor R ℒ ℒ) :
    completedMapLeft ℒ ℒ ℒ f (t₁ + t₂) =
      completedMapLeft ℒ ℒ ℒ f t₁ + completedMapLeft ℒ ℒ ℒ f t₂ := by
  ext p q; simp [ml_of_hom hf]

private theorem ml_sub_of_hom {d : ℤ} {f : L →ₗ[R] L}
    (hf : ∀ (i : ℤ) {x : L}, x ∈ ℒ i → f x ∈ ℒ (i + d)) (t₁ t₂ : CompletedTensor R ℒ ℒ) :
    completedMapLeft ℒ ℒ ℒ f (t₁ - t₂) =
      completedMapLeft ℒ ℒ ℒ f t₁ - completedMapLeft ℒ ℒ ℒ f t₂ := by
  ext p q; simp [ml_of_hom hf]

private theorem mr_add_of_hom {d : ℤ} {f : L →ₗ[R] L}
    (hf : ∀ (i : ℤ) {x : L}, x ∈ ℒ i → f x ∈ ℒ (i + d)) (t₁ t₂ : CompletedTensor R ℒ ℒ) :
    completedMapRight ℒ ℒ ℒ f (t₁ + t₂) =
      completedMapRight ℒ ℒ ℒ f t₁ + completedMapRight ℒ ℒ ℒ f t₂ := by
  ext p q; simp [mr_of_hom hf]

private theorem mr_sub_of_hom {d : ℤ} {f : L →ₗ[R] L}
    (hf : ∀ (i : ℤ) {x : L}, x ∈ ℒ i → f x ∈ ℒ (i + d)) (t₁ t₂ : CompletedTensor R ℒ ℒ) :
    completedMapRight ℒ ℒ ℒ f (t₁ - t₂) =
      completedMapRight ℒ ℒ ℒ f t₁ - completedMapRight ℒ ℒ ℒ f t₂ := by
  ext p q; simp [mr_of_hom hf]

private theorem ml_ml_of_hom {d₁ d₂ : ℤ} {f₁ f₂ : L →ₗ[R] L}
    (hf₁ : ∀ (i : ℤ) {x : L}, x ∈ ℒ i → f₁ x ∈ ℒ (i + d₁))
    (hf₂ : ∀ (i : ℤ) {x : L}, x ∈ ℒ i → f₂ x ∈ ℒ (i + d₂)) (t : CompletedTensor R ℒ ℒ) :
    completedMapLeft ℒ ℒ ℒ f₁ (completedMapLeft ℒ ℒ ℒ f₂ t) =
      completedMapLeft ℒ ℒ ℒ (f₁ ∘ₗ f₂) t := by
  have hf₁₂ : ∀ (i : ℤ) {x : L}, x ∈ ℒ i → (f₁ ∘ₗ f₂) x ∈ ℒ (i + (d₁ + d₂)) :=
    fun i {_} hx ↦ by
      rw [LinearMap.comp_apply, show i + (d₁ + d₂) = i + d₂ + d₁ by omega]
      exact hf₁ _ (hf₂ i hx)
  ext p q; rw [ml_of_hom hf₁, ml_of_hom hf₂, ml_of_hom_eq hf₁₂ (i := p - d₁ - d₂) (by omega)]
  induction t (p - d₁ - d₂) q using TensorProduct.inductionOn with
  | tmul _ _ => simp only [LinearMap.rTensor_tmul]; congr 1
  | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]

private theorem mr_mr_of_hom {d₁ d₂ : ℤ} {f₁ f₂ : L →ₗ[R] L}
    (hf₁ : ∀ (i : ℤ) {x : L}, x ∈ ℒ i → f₁ x ∈ ℒ (i + d₁))
    (hf₂ : ∀ (i : ℤ) {x : L}, x ∈ ℒ i → f₂ x ∈ ℒ (i + d₂)) (t : CompletedTensor R ℒ ℒ) :
    completedMapRight ℒ ℒ ℒ f₁ (completedMapRight ℒ ℒ ℒ f₂ t) =
      completedMapRight ℒ ℒ ℒ (f₁ ∘ₗ f₂) t :=
  (completedFlip R ℒ ℒ).injective <| by
    rw [completedFlip_completedMapRight, completedFlip_completedMapRight,
      completedFlip_completedMapRight, ml_ml_of_hom hf₁ hf₂]

private theorem ml_mr_of_hom {d₁ d₂ : ℤ} {f g : L →ₗ[R] L}
    (hf : ∀ (i : ℤ) {x : L}, x ∈ ℒ i → f x ∈ ℒ (i + d₁))
    (hg : ∀ (i : ℤ) {x : L}, x ∈ ℒ i → g x ∈ ℒ (i + d₂)) (t : CompletedTensor R ℒ ℒ) :
    completedMapLeft ℒ ℒ ℒ f (completedMapRight ℒ ℒ ℒ g t) =
      completedMapRight ℒ ℒ ℒ g (completedMapLeft ℒ ℒ ℒ f t) := by
  ext p q; rw [ml_of_hom hf, mr_of_hom hg, mr_of_hom hg, ml_of_hom hf]
  induction t (p - d₁) (q - d₂) using TensorProduct.inductionOn <;> simp_all
end DecompositionMapHelpers

section PreLieIdentities
variable {R L : Type*} [CommRing R] [LeftPreLieRing L] [LeftPreLieAlgebra R L]

private theorem preLie_right_cocycle (a b : L) :
    LinearMap.mulRight R (a * b) - LinearMap.mulLeft R a ∘ₗ LinearMap.mulRight R b +
      LinearMap.mulRight R b ∘ₗ (LinearMap.mulLeft R a - LinearMap.mulRight R a) = 0 := by
  ext x
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.mulRight_apply, LinearMap.mulLeft_apply, LinearMap.zero_apply, sub_mul]
  have h := sub_eq_zero.mpr (LeftPreLieRing.assoc_symm a x b)
  simp only [associator_apply] at h; rw [← h]; abel

private theorem preLie_left_comm (a b : L) :
    LinearMap.mulLeft R (a * b - b * a) - LinearMap.mulLeft R a ∘ₗ LinearMap.mulLeft R b +
      LinearMap.mulLeft R b ∘ₗ LinearMap.mulLeft R a = 0 := by
  ext x
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, LinearMap.zero_apply, sub_mul]
  have h := sub_eq_zero.mpr (LeftPreLieRing.assoc_symm a b x)
  simp only [associator_apply] at h; rw [← h]; abel

private theorem preLie_jacobi (a b c : L) :
    let ad (u : L) := LinearMap.mulLeft R u - LinearMap.mulRight R u
    ad (a * b - b * a) c - ad a (ad b c) + ad b (ad a c) = 0 := by
  intro ad
  simp only [ad, LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
    sub_mul, mul_sub]
  have h1 := sub_eq_zero.mpr (LeftPreLieRing.assoc_symm a b c)
  have h2 := sub_eq_zero.mpr (LeftPreLieRing.assoc_symm b c a)
  have h3 := sub_eq_zero.mpr (LeftPreLieRing.assoc_symm c a b)
  simp only [associator_apply] at h1 h2 h3
  calc a * b * c - b * a * c - (c * (a * b) - c * (b * a)) -
        (a * (b * c) - a * (c * b) - (b * c * a - c * b * a)) +
        (b * (a * c) - b * (c * a) - (a * c * b - c * a * b))
      = (a * b * c - a * (b * c) - (b * a * c - b * (a * c))) +
        (b * c * a - b * (c * a) - (c * b * a - c * (b * a))) +
        (c * a * b - c * (a * b) - (a * c * b - a * (c * b))) := by abel
    _ = 0 := by rw [h1, h2, h3, add_zero, add_zero]

private theorem preLie_ad_comm (a b : L) :
    let ad (u : L) := LinearMap.mulLeft R u - LinearMap.mulRight R u
    ad (a * b - b * a) - ad a ∘ₗ ad b + ad b ∘ₗ ad a = 0 :=
  LinearMap.ext fun c ↦ preLie_jacobi a b c

/-- Coboundary completed coproduct `\delta(a) = (L_a \hat⊗ id + id \hat⊗ (L_a - R_a))(r)`
associated to a row-and-column finite completed tensor `r`. -/
noncomputable def completedPreLieCoboundary (ℒ : ℤ → Submodule R L) [DirectSum.Decomposition ℒ]
    {r : CompletedTensor R ℒ ℒ} (hr_fin : IsRowColFinite r) : L →ₗ[R] CompletedTensor R ℒ ℒ where
  toFun a := completedMapLeft ℒ ℒ ℒ (LinearMap.mulLeft R a) r +
    completedMapRight ℒ ℒ ℒ (LinearMap.mulLeft R a - LinearMap.mulRight R a) r
  map_add' a b := by
    have hL : LinearMap.mulLeft R (a + b) = LinearMap.mulLeft R a + LinearMap.mulLeft R b := by
      ext; simp [add_mul]
    have hR : LinearMap.mulRight R (a + b) = LinearMap.mulRight R a + LinearMap.mulRight R b := by
      ext; simp [mul_add]
    rw [hL, hR, add_sub_add_comm, ml_add_fn ℒ _ _ hr_fin, mr_add_fn ℒ _ _ hr_fin]; abel
  map_smul' c a := by
    have hL : LinearMap.mulLeft R (c • a) = c • LinearMap.mulLeft R a := by
      ext; simp [smul_mul_assoc]
    have hR : LinearMap.mulRight R (c • a) = c • LinearMap.mulRight R a := by
      ext; simp [mul_smul_comm]
    rw [hL, hR, ← smul_sub, ml_smul_fn ℒ c _ hr_fin, mr_smul_fn ℒ c _ hr_fin, RingHom.id_apply,
      smul_add]

@[simp, grind =] theorem completedPreLieCoboundary_apply (ℒ : ℤ → Submodule R L)
    [DirectSum.Decomposition ℒ] {r : CompletedTensor R ℒ ℒ} (hr_fin : IsRowColFinite r) (a : L) :
    completedPreLieCoboundary ℒ hr_fin a =
      completedMapLeft ℒ ℒ ℒ (LinearMap.mulLeft R a) r +
        completedMapRight ℒ ℒ ℒ (LinearMap.mulLeft R a - LinearMap.mulRight R a) r := rfl

section GradedMulMem
variable {ℒ : ℤ → Submodule R L} [SetLike.GradedMul ℒ]

private theorem hMulLeft_mem {d : ℤ} {a : L} (ha : a ∈ ℒ d) (i : ℤ) {x : L} (hx : x ∈ ℒ i) :
    LinearMap.mulLeft R a x ∈ ℒ (i + d) :=
  add_comm d i ▸ SetLike.GradedMul.mul_mem ha hx

private theorem hMulRight_mem {d : ℤ} {a : L} (ha : a ∈ ℒ d) (i : ℤ) {x : L} (hx : x ∈ ℒ i) :
    LinearMap.mulRight R a x ∈ ℒ (i + d) :=
  SetLike.GradedMul.mul_mem hx ha

private theorem hAd_mem {d : ℤ} {a : L} (ha : a ∈ ℒ d) (i : ℤ) {x : L} (hx : x ∈ ℒ i) :
    (LinearMap.mulLeft R a - LinearMap.mulRight R a) x ∈ ℒ (i + d) :=
  (ℒ (i + d)).sub_mem (hMulLeft_mem ha i hx) (hMulRight_mem ha i hx)
end GradedMulMem

section GradedCoboundary
variable (ℒ : ℤ → Submodule R L) [DirectSum.Decomposition ℒ] [SetLike.GradedMul ℒ]

private theorem isControlled_mulLeft (a : L) :
    IsControlledLinearMap ℒ ℒ (LinearMap.mulLeft R a) :=
  IsControlledLinearMap.of_graded_mul_left ℒ (mul := LinearMap.mul R L)
    (fun _ _ {_} hx {_} hy ↦ SetLike.GradedMul.mul_mem hx hy) a

private theorem isControlled_mulRight (a : L) :
    IsControlledLinearMap ℒ ℒ (LinearMap.mulRight R a) :=
  IsControlledLinearMap.of_graded_mul_right ℒ (mul := LinearMap.mul R L)
    (fun _ _ {_} hx {_} hy ↦ SetLike.GradedMul.mul_mem hx hy) a

/-- `completedPreLieCoboundary ℒ hr_fin` is a completed coproduct (`IsRowColFinite` in every
output). -/
theorem isCompletedCoproduct_completedPreLieCoboundary {r : CompletedTensor R ℒ ℒ}
    (hr_fin : IsRowColFinite r) :
    IsCompletedCoproduct ℒ (completedPreLieCoboundary ℒ hr_fin) :=
  fun a ↦ (hr_fin.completedMapLeft (isControlled_mulLeft ℒ a)).add
    (hr_fin.completedMapRight ((isControlled_mulLeft ℒ a).sub (isControlled_mulRight ℒ a)))

private theorem coboundary_compat1 {r : CompletedTensor R ℒ ℒ} (hr_fin : IsRowColFinite r)
    (hr_symm : IsSymmCompletedTensor r) :
    IsCompletedPreLieBialgebraCompat1 ℒ (completedPreLieCoboundary ℒ hr_fin) := by
  let δ := completedPreLieCoboundary ℒ hr_fin
  let τ := (completedFlip R ℒ ℒ).toLinearMap
  have hδ := isCompletedCoproduct_completedPreLieCoboundary ℒ hr_fin
  have hflip_δ (x : L) : completedFlip R ℒ ℒ (δ x) =
      completedMapRight ℒ ℒ ℒ (LinearMap.mulLeft R x) r +
        completedMapLeft ℒ ℒ ℒ (LinearMap.mulLeft R x - LinearMap.mulRight R x) r := by
    dsimp only [δ]; rw [completedPreLieCoboundary_apply, map_add, completedFlip_completedMapLeft,
      completedFlip_completedMapRight, hr_symm]
  have hskew (x : L) : (δ - τ ∘ₗ δ) x = completedMapLeft ℒ ℒ ℒ (LinearMap.mulRight R x) r -
      completedMapRight ℒ ℒ ℒ (LinearMap.mulRight R x) r := by
    simp only [τ, LinearMap.sub_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, hflip_δ]
    dsimp only [δ]; rw [completedPreLieCoboundary_apply, mr_sub_fn ℒ _ _ hr_fin,
      ml_sub_fn ℒ _ _ hr_fin]; abel
  refine eq_zero_of_hom₂ ℒ
    (fun x y ↦ (δ - τ ∘ₗ δ) (LinearMap.mul R L x y) -
      completedMapLeft ℒ ℒ ℒ (LinearMap.mul R L x) ((δ - τ ∘ₗ δ) y) -
      completedMapRight ℒ ℒ ℒ (LinearMap.mul R L x) ((δ - τ ∘ₗ δ) y) -
      completedMapRight ℒ ℒ ℒ ((LinearMap.mul R L).flip y) (δ x) +
      completedMapLeft ℒ ℒ ℒ ((LinearMap.mul R L).flip y) (τ (δ x)))
    (fun y ↦ by
      simp only [map_zero, LinearMap.zero_apply]
      rw [mr_zero_fn, ml_zero_fn, mr_zero_t, ml_zero_t]; simp)
    (fun x ↦ by
      simp only [map_zero]; rw [ml_zero_t, mr_zero_t, mr_zero_fn, ml_zero_fn]; simp)
    (fun x₁ x₂ y ↦ by
      have hsk : IsRowColFinite ((δ - τ ∘ₗ δ) y) := (hδ y).sub (hδ y).completedFlip
      have hfx₁ : IsRowColFinite (τ (δ x₁)) := (hδ x₁).completedFlip
      have hfx₂ : IsRowColFinite (τ (δ x₂)) := (hδ x₂).completedFlip
      simp only [map_add, LinearMap.add_apply]
      rw [ml_add_fn ℒ _ _ hsk, mr_add_fn ℒ _ _ hsk,
        completedMapRight_add_of_rowColFinite ℒ ℒ ℒ _ (hδ x₁) (hδ x₂),
        completedMapLeft_add_of_rowColFinite ℒ ℒ ℒ _ hfx₁ hfx₂]
      dsimp only [τ, δ]; abel_nf)
    (fun x y₁ y₂ ↦ by
      have hsk₁ : IsRowColFinite ((δ - τ ∘ₗ δ) y₁) := (hδ y₁).sub (hδ y₁).completedFlip
      have hsk₂ : IsRowColFinite ((δ - τ ∘ₗ δ) y₂) := (hδ y₂).sub (hδ y₂).completedFlip
      have hfx : IsRowColFinite (τ (δ x)) := (hδ x).completedFlip
      simp only [map_add]
      rw [completedMapLeft_add_of_rowColFinite ℒ ℒ ℒ _ hsk₁ hsk₂,
        completedMapRight_add_of_rowColFinite ℒ ℒ ℒ _ hsk₁ hsk₂,
        mr_add_fn ℒ _ _ (hδ x), ml_add_fn ℒ _ _ hfx]
      dsimp only [τ, δ]; abel_nf)
    fun {d₁ d₂ a b} ha hb ↦ ?_
  have hLa : LinearMap.mul R L a = LinearMap.mulLeft R a := LinearMap.ext fun _ ↦ rfl
  have hRb : (LinearMap.mul R L).flip b = LinearMap.mulRight R b := LinearMap.ext fun _ ↦ rfl
  simp only [τ, LinearMap.mul_apply', LinearEquiv.coe_coe]
  rw [hLa, hRb, hskew (a * b), hskew b, hflip_δ a]
  dsimp only [δ]; rw [completedPreLieCoboundary_apply,
    ml_sub_of_hom (hMulLeft_mem ha), mr_sub_of_hom (hMulLeft_mem ha),
    mr_add_of_hom (hMulRight_mem hb), ml_add_of_hom (hMulRight_mem hb),
    ml_ml_of_hom (hMulLeft_mem ha) (hMulRight_mem hb),
    mr_mr_of_hom (hMulLeft_mem ha) (hMulRight_mem hb),
    mr_mr_of_hom (hMulRight_mem hb) (hAd_mem ha),
    ml_ml_of_hom (hMulRight_mem hb) (hAd_mem ha),
    ml_mr_of_hom (hMulLeft_mem ha) (hMulRight_mem hb),
    ml_mr_of_hom (hMulRight_mem hb) (hMulLeft_mem ha)]
  have hrel := preLie_right_cocycle (R := R) a b
  have hL0 := congrArg (fun f ↦ completedMapLeft ℒ ℒ ℒ f r) hrel
  have hR0 := congrArg (fun f ↦ completedMapRight ℒ ℒ ℒ f r) hrel
  rw [ml_add_fn ℒ _ _ hr_fin, ml_sub_fn ℒ _ _ hr_fin, ml_zero_fn ℒ] at hL0
  rw [mr_add_fn ℒ _ _ hr_fin, mr_sub_fn ℒ _ _ hr_fin, mr_zero_fn ℒ] at hR0
  rw [show completedMapLeft ℒ ℒ ℒ (LinearMap.mulRight R (a * b)) r =
      completedMapLeft ℒ ℒ ℒ (LinearMap.mulLeft R a ∘ₗ LinearMap.mulRight R b) r -
        completedMapLeft ℒ ℒ ℒ (LinearMap.mulRight R b ∘ₗ
          (LinearMap.mulLeft R a - LinearMap.mulRight R a)) r from
      eq_of_sub_eq_zero (by rw [← hL0]; abel),
    show completedMapRight ℒ ℒ ℒ (LinearMap.mulRight R (a * b)) r =
      completedMapRight ℒ ℒ ℒ (LinearMap.mulLeft R a ∘ₗ LinearMap.mulRight R b) r -
        completedMapRight ℒ ℒ ℒ (LinearMap.mulRight R b ∘ₗ
          (LinearMap.mulLeft R a - LinearMap.mulRight R a)) r from
      eq_of_sub_eq_zero (by rw [← hR0]; abel)]
  abel

private theorem coboundary_compat2 {r : CompletedTensor R ℒ ℒ} (hr_fin : IsRowColFinite r) :
    IsCompletedPreLieBialgebraCompat2 ℒ (completedPreLieCoboundary ℒ hr_fin) := by
  let δ := completedPreLieCoboundary ℒ hr_fin
  have hδ := isCompletedCoproduct_completedPreLieCoboundary ℒ hr_fin
  let ad (u : L) := LinearMap.mulLeft R u - LinearMap.mulRight R u
  refine eq_zero_of_hom₂ ℒ
    (fun x y ↦ δ (LinearMap.mul R L x y - LinearMap.mul R L y x) -
      completedMapRight ℒ ℒ ℒ ((LinearMap.mul R L).flip y - LinearMap.mul R L y) (δ x) -
      completedMapRight ℒ ℒ ℒ (LinearMap.mul R L x - (LinearMap.mul R L).flip x) (δ y) -
      completedMapLeft ℒ ℒ ℒ (LinearMap.mul R L x) (δ y) +
      completedMapLeft ℒ ℒ ℒ (LinearMap.mul R L y) (δ x))
    (fun y ↦ by
      simp only [map_zero, LinearMap.zero_apply, sub_self]
      rw [mr_zero_t, mr_zero_fn, ml_zero_fn, ml_zero_t]; simp)
    (fun x ↦ by
      simp only [map_zero, LinearMap.zero_apply, sub_self]
      rw [mr_zero_fn, mr_zero_t, ml_zero_t, ml_zero_fn]; simp)
    (fun x₁ x₂ y ↦ by
      dsimp only [δ]
      simp only [map_add, LinearMap.add_apply, LinearMap.mul_apply']
      rw [show (LinearMap.mul R L x₁ + LinearMap.mul R L x₂) -
          ((LinearMap.mul R L).flip x₁ + (LinearMap.mul R L).flip x₂) =
          (LinearMap.mul R L x₁ - (LinearMap.mul R L).flip x₁) +
            (LinearMap.mul R L x₂ - (LinearMap.mul R L).flip x₂) by abel,
        completedMapRight_add_of_rowColFinite ℒ ℒ ℒ _ (hδ x₁) (hδ x₂),
        completedMapLeft_add_of_rowColFinite ℒ ℒ ℒ _ (hδ x₁) (hδ x₂),
        mr_add_fn ℒ _ _ (hδ y), ml_add_fn ℒ _ _ (hδ y),
        show x₁ * y + x₂ * y - (y * x₁ + y * x₂) = (x₁ * y - y * x₁) + (x₂ * y - y * x₂) by abel,
        map_add]
      abel_nf)
    (fun x y₁ y₂ ↦ by
      dsimp only [δ]
      simp only [map_add, LinearMap.add_apply, LinearMap.mul_apply']
      rw [show ((LinearMap.mul R L).flip y₁ + (LinearMap.mul R L).flip y₂) -
          (LinearMap.mul R L y₁ + LinearMap.mul R L y₂) =
          ((LinearMap.mul R L).flip y₁ - LinearMap.mul R L y₁) +
            ((LinearMap.mul R L).flip y₂ - LinearMap.mul R L y₂) by abel,
        completedMapRight_add_of_rowColFinite ℒ ℒ ℒ _ (hδ y₁) (hδ y₂),
        completedMapLeft_add_of_rowColFinite ℒ ℒ ℒ _ (hδ y₁) (hδ y₂),
        mr_add_fn ℒ _ _ (hδ x), ml_add_fn ℒ _ _ (hδ x),
        show x * y₁ + x * y₂ - (y₁ * x + y₂ * x) = (x * y₁ - y₁ * x) + (x * y₂ - y₂ * x) by abel,
        map_add]
      abel_nf)
    fun {d₁ d₂ a b} ha hb ↦ ?_
  have hneg_ad : (LinearMap.mul R L).flip b - LinearMap.mul R L b = -ad b := by ext; simp [ad]
  have had_a : LinearMap.mul R L a - (LinearMap.mul R L).flip a = ad a := rfl
  have hLa : LinearMap.mul R L a = LinearMap.mulLeft R a := LinearMap.ext fun _ ↦ rfl
  have hLb : LinearMap.mul R L b = LinearMap.mulLeft R b := LinearMap.ext fun _ ↦ rfl
  simp only [LinearMap.mul_apply']
  dsimp only [δ]
  rw [hneg_ad, had_a, hLa, hLb,
    show completedMapRight ℒ ℒ ℒ (-ad b) (completedPreLieCoboundary ℒ hr_fin a) =
      -completedMapRight ℒ ℒ ℒ (ad b) (completedPreLieCoboundary ℒ hr_fin a) from
      by rw [← neg_one_smul R (ad b), mr_smul_fn ℒ (-1) _ (hδ a), neg_one_smul R], sub_neg_eq_add]
  rw [completedPreLieCoboundary_apply, completedPreLieCoboundary_apply,
    completedPreLieCoboundary_apply,
    mr_add_of_hom (hAd_mem hb), mr_add_of_hom (hAd_mem ha),
    ml_add_of_hom (hMulLeft_mem ha), ml_add_of_hom (hMulLeft_mem hb),
    mr_mr_of_hom (hAd_mem hb) (hAd_mem ha), mr_mr_of_hom (hAd_mem ha) (hAd_mem hb),
    ml_ml_of_hom (hMulLeft_mem ha) (hMulLeft_mem hb),
    ml_ml_of_hom (hMulLeft_mem hb) (hMulLeft_mem ha),
    ml_mr_of_hom (hMulLeft_mem ha) (hAd_mem hb), ml_mr_of_hom (hMulLeft_mem hb) (hAd_mem ha)]
  have hL0 := congrArg (fun f ↦ completedMapLeft ℒ ℒ ℒ f r) (preLie_left_comm (R := R) a b)
  have hR0 := congrArg (fun f ↦ completedMapRight ℒ ℒ ℒ f r) (preLie_ad_comm (R := R) a b)
  rw [ml_add_fn ℒ _ _ hr_fin, ml_sub_fn ℒ _ _ hr_fin, ml_zero_fn ℒ] at hL0
  rw [mr_add_fn ℒ _ _ hr_fin, mr_sub_fn ℒ _ _ hr_fin, mr_zero_fn ℒ] at hR0
  rw [show completedMapLeft ℒ ℒ ℒ (LinearMap.mulLeft R (a * b - b * a)) r =
      completedMapLeft ℒ ℒ ℒ (LinearMap.mulLeft R a ∘ₗ LinearMap.mulLeft R b) r -
        completedMapLeft ℒ ℒ ℒ (LinearMap.mulLeft R b ∘ₗ LinearMap.mulLeft R a) r from
      eq_of_sub_eq_zero (by rw [← hL0]; abel),
    show completedMapRight ℒ ℒ ℒ (ad (a * b - b * a)) r =
      completedMapRight ℒ ℒ ℒ (ad a ∘ₗ ad b) r - completedMapRight ℒ ℒ ℒ (ad b ∘ₗ ad a) r from
      eq_of_sub_eq_zero (by dsimp only [ad] at hR0 ⊢; rw [← hR0]; abel)]
  abel

private theorem coboundary_coalgebra {r : CompletedTensor R ℒ ℒ} (hr_symm : IsSymmCompletedTensor r)
    (hr_sol : IsCompletedSEquationSolution ℒ r) :
    IsCompletedPreLieCoalgebra ℒ (completedPreLieCoboundary ℒ hr_sol.1) := by
  let δ := completedPreLieCoboundary ℒ hr_sol.1
  have hr_fin := hr_sol.1
  have hδ := isCompletedCoproduct_completedPreLieCoboundary ℒ hr_fin
  let Lmap : L →ₗ[R] CompletedTripleTensor R ℒ :=
    (LinearMap.id - (completedSwap12 R ℒ).toLinearMap) ∘ₗ
      (completedCoassocRightLinear δ hδ - completedCoassocLeftLinear δ hδ)
  refine ⟨hδ, fun a ↦ ?_⟩
  suffices h0 : Lmap a = 0 by
    simp only [Lmap, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      LinearEquiv.coe_coe, completedCoassocRightLinear_apply,
      completedCoassocLeftLinear_apply, map_sub] at h0
    exact eq_of_sub_eq_zero (by convert h0 using 1)
  induction a using DirectSum.Decomposition.inductionOn ℒ with
  | zero => exact map_zero Lmap
  | add _ _ ih₁ ih₂ => rw [map_add, ih₁, ih₂, add_zero]
  | @homogeneous d u =>
    have hM0 : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j →
        LinearMap.mul R L x y ∈ ℒ (i + j + 0) :=
      fun i j {_ _} hx hy ↦ by
        simpa only [add_zero, LinearMap.mul_apply'] using SetLike.GradedMul.mul_mem hx hy
    have hMf0 : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j →
        (LinearMap.mul R L).flip x y ∈ ℒ (i + j + 0) := fun i j {_ _} hx hy ↦ by
      simpa only [add_zero, LinearMap.flip_apply, LinearMap.mul_apply', add_comm i j] using
        SetLike.GradedMul.mul_mem hy hx
    have hBr0 : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j →
        (LinearMap.mul R L - (LinearMap.mul R L).flip) x y ∈ ℒ (i + j + 0) :=
      fun i j {_ _} hx hy ↦ by
        simpa only [add_zero, LinearMap.sub_apply, LinearMap.flip_apply, LinearMap.mul_apply'] using
          (ℒ (i + j)).sub_mem (SetLike.GradedMul.mul_mem hx hy)
            (add_comm j i ▸ SetLike.GradedMul.mul_mem hy hx)
    have hS_eq : completedSlot2OfShift 0 (LinearMap.mul R L) hM0 r r +
        completedSlot3OfShift 0 (LinearMap.mul R L - (LinearMap.mul R L).flip) hBr0 r r =
        completedSlot1OfShift 0 (LinearMap.mul R L) hM0 r r := by
      have h0 := hr_sol.2
      change -completedSlot1OfShift 0 (LinearMap.mul R L) hM0 r r +
        completedSlot2OfShift 0 (LinearMap.mul R L) hM0 r r +
        completedSlot3OfShift 0 (LinearMap.mul R L - (LinearMap.mul R L).flip) hBr0 r r = 0 at h0
      exact eq_of_sub_eq_zero (by convert h0 using 1; abel)
    have hS_swap : completedSlot1OfShift 0 (LinearMap.mul R L).flip hMf0 r r -
        completedSlot2OfShift 0 (LinearMap.mul R L - (LinearMap.mul R L).flip) hBr0 r r =
        completedSlot3OfShift 0 (LinearMap.mul R L) hM0 r r := by
      have h0 := congrArg (completedSwap23 R ℒ) hS_eq
      rw [map_add, completedSwap23_completedSlot2OfShift 0 _ hM0 hr_symm,
        completedSwap23_completedSlot3OfShift 0 _ hBr0 hr_symm,
        completedSwap23_completedSlot1OfShift 0 _ hM0 hMf0 r] at h0
      exact eq_of_sub_eq_zero (by rw [← h0]; abel)
    let ad_u := LinearMap.mulLeft R u.val - LinearMap.mulRight R u.val
    let B₁ := LinearMap.compr₂ (LinearMap.mul R L) (LinearMap.mulLeft R u.val)
    let B₂ := (LinearMap.mul R L).compl₁₂ ad_u LinearMap.id
    let B₃ := (LinearMap.mul R L - (LinearMap.mul R L).flip).compl₁₂ ad_u LinearMap.id
    let A₁ := ((LinearMap.mul R L).compl₁₂ (LinearMap.mulLeft R u.val) LinearMap.id).flip
    let A₂ := ((LinearMap.mul R L - (LinearMap.mul R L).flip).compl₁₂
      (LinearMap.mulLeft R u.val) LinearMap.id).flip
    let A₃ := LinearMap.compr₂ (LinearMap.mul R L) ad_u
    have hB₁ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → B₁ x y ∈ ℒ (i + j + d) :=
      fun i j {_ _} hx hy ↦ hMulLeft_mem u.2 (i + j) (SetLike.GradedMul.mul_mem hx hy)
    have hB₂ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → B₂ x y ∈ ℒ (i + j + d) :=
      fun i j {_ _} hx hy ↦ by
        simpa only [B₂, LinearMap.compl₁₂_apply, LinearMap.id_apply, LinearMap.mul_apply',
          show i + d + j = i + j + d by omega] using
          SetLike.GradedMul.mul_mem (hAd_mem u.2 i hx) hy
    have hB₃ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → B₃ x y ∈ ℒ (i + j + d) :=
      fun i j {_ _} hx hy ↦ by
        have h1 := SetLike.GradedMul.mul_mem (hAd_mem u.2 i hx) hy
        have h2 := SetLike.GradedMul.mul_mem hy (hAd_mem u.2 i hx)
        simp only [LinearMap.sub_apply] at h1 h2
        simpa only [B₃, ad_u, LinearMap.compl₁₂_apply, LinearMap.sub_apply, LinearMap.flip_apply,
          LinearMap.id_apply, LinearMap.mul_apply', show i + d + j = i + j + d by omega] using
          (ℒ (i + d + j)).sub_mem h1
            (by simpa only [show j + (i + d) = i + d + j by omega] using h2)
    have hA₁ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → A₁ x y ∈ ℒ (i + j + d) :=
      fun i j {_ _} hx hy ↦ by
        simpa only [A₁, LinearMap.flip_apply, LinearMap.compl₁₂_apply, LinearMap.id_apply,
          LinearMap.mul_apply', show j + d + i = i + j + d by omega] using
          SetLike.GradedMul.mul_mem (hMulLeft_mem u.2 j hy) hx
    have hA₂ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → A₂ x y ∈ ℒ (i + j + d) :=
      fun i j {_ _} hx hy ↦ by
        have h1 := SetLike.GradedMul.mul_mem (hMulLeft_mem u.2 j hy) hx
        have h2 := SetLike.GradedMul.mul_mem hx (hMulLeft_mem u.2 j hy)
        simpa only [A₂, LinearMap.flip_apply, LinearMap.compl₁₂_apply, LinearMap.sub_apply,
          LinearMap.id_apply, LinearMap.mul_apply', show j + d + i = i + j + d by omega] using
          (ℒ (j + d + i)).sub_mem h1 (by simpa only [show i + (j + d) = j + d + i by omega]
            using h2)
    have hA₃ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → A₃ x y ∈ ℒ (i + j + d) :=
      fun i j {_ _} hx hy ↦ hAd_mem u.2 (i + j) (SetLike.GradedMul.mul_mem hx hy)
    have hδu (w : L) (dw : ℤ) (hw : w ∈ ℒ dw) (p' q' : ℤ) : δ w p' q' =
        (homMapPiece (hMulLeft_mem hw) p').rTensor (ℒ q') (r (p' - dw) q') +
          (homMapPiece (hAd_mem hw) q').lTensor (ℒ p') (r p' (q' - dw)) := by
      change (completedMapLeft ℒ ℒ ℒ (LinearMap.mulLeft R w) r +
          completedMapRight ℒ ℒ ℒ (LinearMap.mulLeft R w - LinearMap.mulRight R w) r) p' q' = _
      rw [Pi.add_apply, Pi.add_apply, ml_of_hom (hMulLeft_mem hw), mr_of_hom (hAd_mem hw)]
    have hR : completedCoassocRight δ δ u.val =
        completedSlot1OfShift d B₁ hB₁ r r + completedSlot2OfShift d B₂ hB₂ r r +
          completedSlot3OfShift d B₃ hB₃ r r := by
      ext p q l; rw [completedCoassocRight_apply]
      let F (j : ℤ) := (completedEntry q l ∘ₗ δ ∘ₗ (ℒ j).subtype).lTensor (ℒ p)
      simp_rw [hδu u.val d u.2 p _, map_add]
      have hf1 : Function.HasFiniteSupport fun j : ℤ ↦
          F j ((homMapPiece (hMulLeft_mem u.2) p).rTensor (ℒ j) (r (p - d) j)) :=
        (hr_fin.2 (p - d)).subset fun j hj h0 ↦ hj (by dsimp only; simp only [h0, map_zero])
      have hf2 : Function.HasFiniteSupport fun j : ℤ ↦
          F j ((homMapPiece (hAd_mem u.2) j).lTensor (ℒ p) (r p (j - d))) :=
        ((hr_fin.2 p).image (· + d)).subset fun j hj ↦ by
          by_contra hmem; apply hj
          have h0 : r p (j - d) = 0 := by
            by_contra hne; exact hmem ⟨j - d, hne, by dsimp only; omega⟩
          simp only [h0, map_zero]
      rw [finsum_add_distrib hf1 hf2]
      have hp1 : (∑ᶠ j : ℤ, F j ((homMapPiece (hMulLeft_mem u.2) p).rTensor (ℒ j) (r (p - d) j))) =
          completedSlot1OfShift d B₁ hB₁ r r p q l := by
        let gL := (homMapPiece (hMulLeft_mem u.2) p).rTensor (ℒ q ⊗[R] ℒ l)
        have ht1 (j : ℤ) : F j ((homMapPiece (hMulLeft_mem u.2) p).rTensor (ℒ j) (r (p - d) j)) =
            gL (completedSlot2Piece 0 (LinearMap.mul R L) hM0 (p - d) q l j
                (r (p - d) j ⊗ₜ[R] r (q - 0 - j) l) +
              completedSlot3Piece 0 (LinearMap.mul R L - (LinearMap.mul R L).flip) hBr0
                (p - d) q l j
                (r (p - d) j ⊗ₜ[R] r q (l - 0 - j))) := by
          induction r (p - d) j using TensorProduct.inductionOn with
          | tmul u₁ v₁ =>
            simp only [F, gL, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LinearMap.comp_apply,
              completedEntry_apply, Submodule.coe_subtype, map_add, hδu v₁.val j v₁.2 q l, tmul_add]
            rw [completedSlot2Piece_zero_arg (LinearMap.mul R L) hM0 (p - d) q l j (u₁ ⊗ₜ[R] v₁)
                (fun k ↦ r k l),
              completedSlot3Piece_zero_arg (LinearMap.mul R L - (LinearMap.mul R L).flip) hBr0
                (p - d) q l j (u₁ ⊗ₜ[R] v₁) (fun k ↦ r q k)]
            congr 1
            · induction r (q - j) l using TensorProduct.inductionOn <;>
                [exact rfl; simp_all [tmul_add]]
            · induction r q (l - j) using TensorProduct.inductionOn <;>
                [exact rfl; simp_all [tmul_add]]
          | add _ _ ih₁ ih₂ => simp only [add_tmul, map_add, ih₁, ih₂]; abel
        have hs2_fin := hasFiniteSupport_slot2 0 (LinearMap.mul R L) hM0 hr_fin r (p - d) q l
        have hs3_fin := hasFiniteSupport_slot3 0 (LinearMap.mul R L - (LinearMap.mul R L).flip)
          hBr0 hr_fin r (p - d) q l
        simp_rw [ht1, map_add]
        rw [finsum_add_distrib
            (hs2_fin.subset fun _ h h0 ↦ h (by dsimp only at h0 ⊢; rw [h0, map_zero]))
            (hs3_fin.subset fun _ h h0 ↦ h (by dsimp only at h0 ⊢; rw [h0, map_zero])),
          ← map_finsum gL hs2_fin, ← map_finsum gL hs3_fin, ← map_add]
        have hsum : completedSlot2OfShift 0 (LinearMap.mul R L) hM0 r r (p - d) q l +
            completedSlot3OfShift 0 (LinearMap.mul R L - (LinearMap.mul R L).flip) hBr0
              r r (p - d) q l =
            completedSlot1OfShift 0 (LinearMap.mul R L) hM0 r r (p - d) q l :=
          congrArg (fun s ↦ s (p - d) q l) hS_eq
        rw [← completedSlot2OfShift_apply, ← completedSlot3OfShift_apply, hsum,
          completedSlot1OfShift_apply, completedSlot1OfShift_apply]
        rw [map_finsum gL (hasFiniteSupport_slot1 0 (LinearMap.mul R L) hM0 hr_fin r (p - d) q l)]
        refine finsum_congr fun i ↦ ?_
        exact completedSlot1Piece_zero_rTensor hM0 (hMulLeft_mem u.2) hB₁ (fun _ _ ↦ rfl) p q l i
          (r i q) (fun k ↦ r k l)
      have hp2 : (∑ᶠ j : ℤ, F j ((homMapPiece (hAd_mem u.2) j).lTensor (ℒ p) (r p (j - d)))) =
          completedSlot2OfShift d B₂ hB₂ r r p q l + completedSlot3OfShift d B₃ hB₃ r r p q l := by
        have ht2 (j : ℤ) : F j ((homMapPiece (hAd_mem u.2) j).lTensor (ℒ p) (r p (j - d))) =
            slot2Gen d B₂ hB₂ p q l (j - d) (q - j) (by omega) (r p (j - d) ⊗ₜ[R] r (q - j) l) +
              slot3Gen d B₃ hB₃ p q l (j - d) (l - j) (by omega)
                (r p (j - d) ⊗ₜ[R] r q (l - j)) := by
          induction r p (j - d) using TensorProduct.inductionOn with
          | tmul u₁ v₁ =>
            simp only [F, LinearMap.lTensor_tmul, LinearMap.comp_apply, completedEntry_apply,
              Submodule.coe_subtype, hδu (homMapPiece (hAd_mem u.2) j v₁).val j
                (homMapPiece (hAd_mem u.2) j v₁).2 q l, tmul_add]
            congr 1
            · induction r (q - j) l using TensorProduct.inductionOn <;>
                [exact rfl; simp_all [tmul_add]]
            · induction r q (l - j) using TensorProduct.inductionOn <;>
                [exact rfl; simp_all [tmul_add]]
          | add _ _ ih₁ ih₂ => simp only [add_tmul, map_add, ih₁, ih₂]; abel
        have hs2_fin : Function.HasFiniteSupport fun j : ℤ ↦
            slot2Gen d B₂ hB₂ p q l (j - d) (q - j) (by omega)
              (r p (j - d) ⊗ₜ[R] r (q - j) l) :=
          ((hr_fin.2 p).image (· + d)).subset fun j hj ↦ by
            by_contra hmem; apply hj
            have h0 : r p (j - d) = 0 := by
              by_contra hne; exact hmem ⟨j - d, hne, by dsimp only; omega⟩
            dsimp only; rw [h0, zero_tmul, map_zero]
        have hs3_fin : Function.HasFiniteSupport fun j : ℤ ↦
            slot3Gen d B₃ hB₃ p q l (j - d) (l - j) (by omega)
              (r p (j - d) ⊗ₜ[R] r q (l - j)) :=
          ((hr_fin.2 p).image (· + d)).subset fun j hj ↦ by
            by_contra hmem; apply hj
            have h0 : r p (j - d) = 0 := by
              by_contra hne; exact hmem ⟨j - d, hne, by dsimp only; omega⟩
            dsimp only; rw [h0, zero_tmul, map_zero]
        simp_rw [ht2]
        rw [finsum_add_distrib hs2_fin hs3_fin]
        congr 1
        · rw [← finsum_comp_equiv (Equiv.addRight d)]
          refine finsum_congr fun k ↦ ?_
          exact slot2Gen_eq_completedSlot2Piece d B₂ hB₂ p q l (fun a ↦ r p a) (fun b ↦ r b l)
            (by simp only [Equiv.coe_addRight]; omega)
            (by simp only [Equiv.coe_addRight]; omega)
            (by simp only [Equiv.coe_addRight]; omega)
        · rw [← finsum_comp_equiv (Equiv.addRight d)]
          refine finsum_congr fun k ↦ ?_
          exact slot3Gen_eq_completedSlot3Piece d B₃ hB₃ p q l (fun a ↦ r p a) (fun b ↦ r q b)
            (by simp only [Equiv.coe_addRight]; omega)
            (by simp only [Equiv.coe_addRight]; omega)
            (by simp only [Equiv.coe_addRight]; omega)
      rw [hp1, hp2]; simp only [Pi.add_apply, add_assoc]
    have hL : completedCoassocLeft δ δ u.val =
        completedSlot1OfShift d A₁ hA₁ r r + completedSlot2OfShift d A₂ hA₂ r r +
          completedSlot3OfShift d A₃ hA₃ r r := by
      ext p q l; rw [completedCoassocLeft_apply]
      let E (i : ℤ) := (TensorProduct.assoc R (ℒ p) (ℒ q) (ℒ l)).toLinearMap ∘ₗ
        (completedEntry p q ∘ₗ δ ∘ₗ (ℒ i).subtype).rTensor (ℒ l)
      have hf1 : Function.HasFiniteSupport fun i : ℤ ↦
          E i ((homMapPiece (hMulLeft_mem u.2) i).rTensor (ℒ l) (r (i - d) l)) :=
        ((hr_fin.1 l).image (· + d)).subset fun i hi ↦ by
          by_contra hmem; apply hi
          have h0 : r (i - d) l = 0 := by
            by_contra hne; exact hmem ⟨i - d, hne, by dsimp only; omega⟩
          simp only [h0, map_zero]
      have hf2 : Function.HasFiniteSupport fun i : ℤ ↦
          E i ((homMapPiece (hAd_mem u.2) l).lTensor (ℒ i) (r i (l - d))) :=
        (hr_fin.1 (l - d)).subset fun i hi h0 ↦ hi (by dsimp only; rw [h0, map_zero, map_zero])
      have hstep : (∑ᶠ i : ℤ, (TensorProduct.assoc R (ℒ p) (ℒ q) (ℒ l))
          ((completedEntry p q ∘ₗ δ ∘ₗ (ℒ i).subtype).rTensor (ℒ l) (δ u.val i l))) =
          ∑ᶠ i : ℤ, (E i ((homMapPiece (hMulLeft_mem u.2) i).rTensor (ℒ l) (r (i - d) l)) +
            E i ((homMapPiece (hAd_mem u.2) l).lTensor (ℒ i) (r i (l - d)))) :=
        finsum_congr fun i ↦ by rw [hδu u.val d u.2 i l]; exact map_add (E i) _ _
      rw [hstep, finsum_add_distrib hf1 hf2]
      have hp1 : (∑ᶠ i : ℤ, E i ((homMapPiece (hMulLeft_mem u.2) i).rTensor (ℒ l) (r (i - d) l))) =
          completedSlot1OfShift d A₁ hA₁ r r p q l + completedSlot2OfShift d A₂ hA₂ r r p q l := by
        have ht1 (i : ℤ) : E i ((homMapPiece (hMulLeft_mem u.2) i).rTensor (ℒ l) (r (i - d) l)) =
            slot1Gen d A₁ hA₁ p q l (p - i) (i - d) (by omega) (r (p - i) q ⊗ₜ[R] r (i - d) l) +
              slot2Gen d A₂ hA₂ p q l (q - i) (i - d) (by omega)
                (r p (q - i) ⊗ₜ[R] r (i - d) l) := by
          induction r (i - d) l using TensorProduct.inductionOn with
          | tmul u₁ v₁ =>
            simp only [E, LinearMap.rTensor_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe,
              completedEntry_apply, Submodule.coe_subtype,
              hδu (homMapPiece (hMulLeft_mem u.2) i u₁).val i
                (homMapPiece (hMulLeft_mem u.2) i u₁).2 p q, add_tmul, map_add]
            congr 1
            · induction r (p - i) q using TensorProduct.inductionOn <;>
                [exact rfl; simp_all [add_tmul]]
            · induction r p (q - i) using TensorProduct.inductionOn <;>
                [exact rfl; simp_all [add_tmul]]
          | add _ _ ih₁ ih₂ => simp only [tmul_add, map_add, ih₁, ih₂]; abel
        have hs1_fin : Function.HasFiniteSupport fun i : ℤ ↦
            slot1Gen d A₁ hA₁ p q l (p - i) (i - d) (by omega)
              (r (p - i) q ⊗ₜ[R] r (i - d) l) :=
          ((hr_fin.1 l).image (· + d)).subset fun i hi ↦ by
            by_contra hmem; apply hi
            have h0 : r (i - d) l = 0 := by
              by_contra hne; exact hmem ⟨i - d, hne, by dsimp only; omega⟩
            dsimp only; rw [h0, tmul_zero, map_zero]
        have hs2_fin : Function.HasFiniteSupport fun i : ℤ ↦
            slot2Gen d A₂ hA₂ p q l (q - i) (i - d) (by omega)
              (r p (q - i) ⊗ₜ[R] r (i - d) l) :=
          ((hr_fin.1 l).image (· + d)).subset fun i hi ↦ by
            by_contra hmem; apply hi
            have h0 : r (i - d) l = 0 := by
              by_contra hne; exact hmem ⟨i - d, hne, by dsimp only; omega⟩
            dsimp only; rw [h0, tmul_zero, map_zero]
        simp_rw [ht1]
        rw [finsum_add_distrib hs1_fin hs2_fin]
        congr 1
        · rw [← finsum_comp_equiv (Equiv.subLeft p)]
          refine finsum_congr fun k ↦ ?_
          exact slot1Gen_eq_completedSlot1Piece d A₁ hA₁ p q l (fun a ↦ r a q) (fun b ↦ r b l)
            (by simp only [Equiv.subLeft_apply]; omega)
            (by simp only [Equiv.subLeft_apply]; omega)
            (by simp only [Equiv.subLeft_apply]; omega)
        · rw [← finsum_comp_equiv (Equiv.subLeft q)]
          refine finsum_congr fun k ↦ ?_
          exact slot2Gen_eq_completedSlot2Piece d A₂ hA₂ p q l (fun a ↦ r p a) (fun b ↦ r b l)
            (by simp only [Equiv.subLeft_apply]; omega)
            (by simp only [Equiv.subLeft_apply]; omega)
            (by simp only [Equiv.subLeft_apply]; omega)
      have hp2 : (∑ᶠ i : ℤ, E i ((homMapPiece (hAd_mem u.2) l).lTensor (ℒ i) (r i (l - d)))) =
          completedSlot3OfShift d A₃ hA₃ r r p q l := by
        let gR := ((homMapPiece (hAd_mem u.2) l).lTensor (ℒ q)).lTensor (ℒ p)
        have ht2 (i : ℤ) : E i ((homMapPiece (hAd_mem u.2) l).lTensor (ℒ i) (r i (l - d))) =
            gR (slot1Gen 0 (LinearMap.mul R L).flip hMf0 p q (l - d) (p - i) i (by omega)
                (r (p - i) q ⊗ₜ[R] r i (l - d)) -
              slot2Gen 0 (LinearMap.mul R L - (LinearMap.mul R L).flip) hBr0 p q (l - d) (q - i) i
                (by omega) (r p (q - i) ⊗ₜ[R] r i (l - d))) := by
          induction r i (l - d) using TensorProduct.inductionOn with
          | tmul u₁ v₁ =>
            simp only [E, gR, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, LinearMap.comp_apply,
              LinearEquiv.coe_coe, completedEntry_apply, Submodule.coe_subtype,
              hδu u₁.val i u₁.2 p q, add_tmul, map_add]
            rw [map_sub, sub_eq_add_neg (gR _)]
            congr 1
            · induction r (p - i) q using TensorProduct.inductionOn <;>
                [exact rfl; simp_all [add_tmul]]
            · induction r p (q - i) using TensorProduct.inductionOn with
              | tmul u₂ v₂ =>
                simp only [slot2Gen, slot1Gen, LinearMap.comp_apply, LinearEquiv.coe_coe,
                  LinearMap.rTensor_tmul, TensorProduct.comm_tmul, tensorTensorTensorComm_tmul,
                  swap12Piece_tmul, LinearMap.lTensor_tmul, TensorProduct.assoc_tmul]
                rw [← tmul_neg, ← neg_tmul]
                congr 2; apply Subtype.ext
                simp only [Submodule.coe_neg, val_homMapPiece, LinearMap.sub_apply,
                  LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
                exact (neg_sub ((v₂ : L) * (u₁ : L)) ((u₁ : L) * (v₂ : L))).symm
              | add _ _ ih₁ ih₂ => simp only [add_tmul, map_add, neg_add, ih₁, ih₂]
          | add _ _ ih₁ ih₂ => simp only [tmul_add, map_add, map_sub, ih₁, ih₂]; abel
        have hs1 : Function.HasFiniteSupport fun i : ℤ ↦
            slot1Gen 0 (LinearMap.mul R L).flip hMf0 p q (l - d) (p - i) i (by omega)
              (r (p - i) q ⊗ₜ[R] r i (l - d)) :=
          (hr_fin.1 (l - d)).subset fun i hi h0 ↦ hi (by dsimp only; rw [h0, tmul_zero, map_zero])
        have hs2 : Function.HasFiniteSupport fun i : ℤ ↦
            slot2Gen 0 (LinearMap.mul R L - (LinearMap.mul R L).flip) hBr0 p q (l - d) (q - i) i
              (by omega) (r p (q - i) ⊗ₜ[R] r i (l - d)) :=
          (hr_fin.1 (l - d)).subset fun i hi h0 ↦ hi (by dsimp only; rw [h0, tmul_zero, map_zero])
        simp_rw [ht2, map_sub]
        rw [finsum_sub_distrib
            (hs1.subset fun _ h h0 ↦ h (by dsimp only at h0 ⊢; rw [h0, map_zero]))
            (hs2.subset fun _ h h0 ↦ h (by dsimp only at h0 ⊢; rw [h0, map_zero])),
          ← map_finsum gR hs1, ← map_finsum gR hs2, ← map_sub]
        have h1_eq : (∑ᶠ i : ℤ,
            slot1Gen 0 (LinearMap.mul R L).flip hMf0 p q (l - d) (p - i) i
            (by omega) (r (p - i) q ⊗ₜ[R] r i (l - d))) =
            completedSlot1OfShift 0 (LinearMap.mul R L).flip hMf0 r r p q (l - d) := by
          rw [← finsum_comp_equiv (Equiv.subLeft p), completedSlot1OfShift_apply]
          refine finsum_congr fun k ↦ ?_
          exact slot1Gen_eq_completedSlot1Piece 0 (LinearMap.mul R L).flip hMf0 p q (l - d)
            (fun a ↦ r a q) (fun b ↦ r b (l - d))
            (by simp only [Equiv.subLeft_apply]; omega)
            (by simp only [Equiv.subLeft_apply]; omega) (by omega)
        have h2_eq : (∑ᶠ i : ℤ, slot2Gen 0 (LinearMap.mul R L - (LinearMap.mul R L).flip) hBr0
            p q (l - d) (q - i) i (by omega) (r p (q - i) ⊗ₜ[R] r i (l - d))) =
            completedSlot2OfShift 0 (LinearMap.mul R L - (LinearMap.mul R L).flip) hBr0 r r
              p q (l - d) := by
          rw [← finsum_comp_equiv (Equiv.subLeft q), completedSlot2OfShift_apply]
          refine finsum_congr fun j ↦ ?_
          exact slot2Gen_eq_completedSlot2Piece 0 (LinearMap.mul R L - (LinearMap.mul R L).flip)
            hBr0 p q (l - d) (fun a ↦ r p a) (fun b ↦ r b (l - d))
            (by simp only [Equiv.subLeft_apply]; omega)
            (by simp only [Equiv.subLeft_apply]; omega) (by omega)
        rw [h1_eq, h2_eq,
          show completedSlot1OfShift 0 (LinearMap.mul R L).flip hMf0 r r p q (l - d) -
            completedSlot2OfShift 0 (LinearMap.mul R L - (LinearMap.mul R L).flip) hBr0 r r
              p q (l - d) = completedSlot3OfShift 0 (LinearMap.mul R L) hM0 r r p q (l - d) from
          congrArg (fun s ↦ s p q (l - d)) hS_swap]
        rw [completedSlot3OfShift_apply, completedSlot3OfShift_apply]
        rw [map_finsum gR (hasFiniteSupport_slot3 0 (LinearMap.mul R L) hM0 hr_fin r p q (l - d))]
        refine finsum_congr fun j ↦ ?_
        exact completedSlot3Piece_zero_sub_lTensor hM0 (hAd_mem u.2) hA₃ (fun _ _ ↦ rfl) p q l j
          (r p j) (r q)
      rw [hp1, hp2]; simp only [Pi.add_apply]
    have hBA₁ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → (B₁ - A₁) x y ∈ ℒ (i + j + d) :=
      fun i j {_ _} hx hy ↦ (ℒ (i + j + d)).sub_mem (hB₁ i j hx hy) (hA₁ i j hx hy)
    have hBA₂ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → (B₂ - A₂) x y ∈ ℒ (i + j + d) :=
      fun i j {_ _} hx hy ↦ (ℒ (i + j + d)).sub_mem (hB₂ i j hx hy) (hA₂ i j hx hy)
    have hBA₃ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → (B₃ - A₃) x y ∈ ℒ (i + j + d) :=
      fun i j {_ _} hx hy ↦ (ℒ (i + j + d)).sub_mem (hB₃ i j hx hy) (hA₃ i j hx hy)
    have hBA₃_fl : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j →
        (B₃ - A₃).flip x y ∈ ℒ (i + j + d) := fun i j {_ _} hx hy ↦ by
      simpa only [LinearMap.flip_apply, show j + i + d = i + j + d by omega] using hBA₃ j i hy hx
    have h12_eq : (B₁ - A₁) - (B₂ - A₂) = 0 := LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ by
      change (B₁ x y - A₁ x y) - (B₂ x y - A₂ x y) = 0
      simp only [B₁, A₁, B₂, A₂, ad_u, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply,
        LinearMap.flip_apply, LinearMap.mul_apply', LinearMap.mulLeft_apply,
        LinearMap.mulRight_apply, LinearMap.id_apply, LinearMap.sub_apply, sub_mul]
      have h := sub_eq_zero.mpr (LeftPreLieRing.assoc_symm u.val x y)
      simp only [associator_apply] at h; rw [← neg_eq_zero, ← h]; abel
    have h21_eq : (B₂ - A₂) - (B₁ - A₁) = 0 := by rw [← neg_sub, h12_eq, neg_zero]
    have h3_eq : (B₃ - A₃) - (B₃ - A₃).flip = 0 := LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ by
      change (B₃ x y - A₃ x y) - (B₃ y x - A₃ y x) = 0
      simp only [B₃, A₃, ad_u, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply,
        LinearMap.flip_apply, LinearMap.mul_apply', LinearMap.mulLeft_apply,
        LinearMap.mulRight_apply, LinearMap.id_apply, LinearMap.sub_apply, sub_mul, mul_sub]
      have h1 := sub_eq_zero.mpr (LeftPreLieRing.assoc_symm x y u.val)
      have h2 := sub_eq_zero.mpr (LeftPreLieRing.assoc_symm y u.val x)
      have h3 := sub_eq_zero.mpr (LeftPreLieRing.assoc_symm u.val x y)
      simp only [associator_apply] at h1 h2 h3
      calc u.val * x * y - x * u.val * y - (y * (u.val * x) - y * (x * u.val)) -
            (u.val * (x * y) - x * y * u.val) -
            (u.val * y * x - y * u.val * x - (x * (u.val * y) - x * (y * u.val)) -
              (u.val * (y * x) - y * x * u.val))
          = (x * y * u.val - x * (y * u.val) - (y * x * u.val - y * (x * u.val))) +
            (y * u.val * x - y * (u.val * x) - (u.val * y * x - u.val * (y * x))) +
            (u.val * x * y - u.val * (x * y) - (x * u.val * y - x * (u.val * y))) := by abel
        _ = 0 := by rw [h1, h2, h3, add_zero, add_zero]
    have hBA₁₂ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j →
        ((B₁ - A₁) - (B₂ - A₂)) x y ∈ ℒ (i + j + d) :=
      fun i j {_ _} hx hy ↦ (ℒ (i + j + d)).sub_mem (hBA₁ i j hx hy) (hBA₂ i j hx hy)
    have hBA₂₁ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j →
        ((B₂ - A₂) - (B₁ - A₁)) x y ∈ ℒ (i + j + d) :=
      fun i j {_ _} hx hy ↦ (ℒ (i + j + d)).sub_mem (hBA₂ i j hx hy) (hBA₁ i j hx hy)
    have hBA₃₃ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j →
        ((B₃ - A₃) - (B₃ - A₃).flip) x y ∈ ℒ (i + j + d) :=
      fun i j {_ _} hx hy ↦ (ℒ (i + j + d)).sub_mem (hBA₃ i j hx hy) (hBA₃_fl i j hx hy)
    have hslot1_zero {μ : L →ₗ[R] L →ₗ[R] L}
        (hμ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → μ x y ∈ ℒ (i + j + d))
        (h0 : μ = 0) : completedSlot1OfShift d μ hμ r r = 0 := by
      subst h0; exact completedSlot1OfShift_zero d hμ r r
    have hslot2_zero {μ : L →ₗ[R] L →ₗ[R] L}
        (hμ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → μ x y ∈ ℒ (i + j + d))
        (h0 : μ = 0) : completedSlot2OfShift d μ hμ r r = 0 := by
      subst h0; exact completedSlot2OfShift_zero d hμ r r
    have hslot3_zero {μ : L →ₗ[R] L →ₗ[R] L}
        (hμ : ∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → μ x y ∈ ℒ (i + j + d))
        (h0 : μ = 0) : completedSlot3OfShift d μ hμ r r = 0 := by
      subst h0; exact completedSlot3OfShift_zero d hμ r r
    have hrew : ∀ {s₁ s₂ s₃ t₁ t₂ t₃ : CompletedTripleTensor R ℒ},
        (s₁ + s₂ + s₃) - (t₁ + t₂ + t₃) = (s₁ - t₁) + (s₂ - t₂) + (s₃ - t₃) := fun {_ _ _ _ _ _} ↦
      by abel
    have hrearr : ∀ {x₁ x₂ x₃ y₂ y₁ y₃ : CompletedTripleTensor R ℒ},
        (x₁ + x₂ + x₃) - (y₂ + y₁ + y₃) = (x₁ - y₁) + (x₂ - y₂) + (x₃ - y₃) := fun {_ _ _ _ _ _} ↦
      by abel
    have h3sw := completedSwap12_completedSlot3OfShift d (B₃ - A₃) hBA₃ hBA₃_fl r
    simp only [Lmap, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      LinearEquiv.coe_coe, completedCoassocRightLinear_apply, completedCoassocLeftLinear_apply]
    rw [hR, hL, hrew, ← completedSlot1OfShift_sub d _ _ hBA₁ hr_fin r,
      ← completedSlot2OfShift_sub d _ _ hBA₂ hr_fin r,
      ← completedSlot3OfShift_sub d _ _ hBA₃ hr_fin r,
      map_add, map_add, completedSwap12_completedSlot1OfShift d _ hBA₁ hr_symm,
      completedSwap12_completedSlot2OfShift d _ hBA₂ hr_symm, h3sw, hrearr,
      ← completedSlot1OfShift_sub d hBA₁ hBA₂ hBA₁₂ hr_fin r,
      ← completedSlot2OfShift_sub d hBA₂ hBA₁ hBA₂₁ hr_fin r,
      ← completedSlot3OfShift_sub d hBA₃ hBA₃_fl hBA₃₃ hr_fin r,
      hslot1_zero hBA₁₂ h12_eq, hslot2_zero hBA₂₁ h21_eq, hslot3_zero hBA₃₃ h3_eq,
      add_zero, add_zero]

/-- **Proposition 4.6**: if `r ∈ L \hat⊗ L` is a symmetric completed
solution of the `S`-equation in `(L, ℒ)`, then `completedPreLieCoboundary ℒ hr_sol.1` makes
`(L, ℒ, δ)` a completed pre-Lie bialgebra. -/
theorem isCompletedPreLieBialgebra_completedPreLieCoboundary {r : CompletedTensor R ℒ ℒ}
    (hr_symm : IsSymmCompletedTensor r) (hr_sol : IsCompletedSEquationSolution ℒ r) :
    IsCompletedPreLieBialgebra ℒ (completedPreLieCoboundary ℒ hr_sol.1) :=
  ⟨coboundary_coalgebra ℒ hr_symm hr_sol, coboundary_compat1 ℒ hr_sol.1 hr_symm,
    coboundary_compat2 ℒ hr_sol.1⟩
end GradedCoboundary

/-- Ordinary coboundary coproduct `\delta(a) = (L_a ⊗ id + id ⊗ (L_a - R_a))(r)` on `L ⊗[R] L`. -/
def preLieCoboundary (r : L ⊗[R] L) : L →ₗ[R] L ⊗[R] L where
  toFun a := (LinearMap.mulLeft R a).rTensor L r +
    (LinearMap.mulLeft R a - LinearMap.mulRight R a).lTensor L r
  map_add' a b := by
    have hL : LinearMap.mulLeft R (a + b) = LinearMap.mulLeft R a + LinearMap.mulLeft R b := by
      ext; simp [add_mul]
    have hR : LinearMap.mulRight R (a + b) = LinearMap.mulRight R a + LinearMap.mulRight R b := by
      ext; simp [mul_add]
    rw [hL, hR, add_sub_add_comm, LinearMap.rTensor_add, LinearMap.lTensor_add,
      LinearMap.add_apply, LinearMap.add_apply]; abel
  map_smul' c a := by
    have hL : LinearMap.mulLeft R (c • a) = c • LinearMap.mulLeft R a := by
      ext; simp [smul_mul_assoc]
    have hR : LinearMap.mulRight R (c • a) = c • LinearMap.mulRight R a := by
      ext; simp [mul_smul_comm]
    rw [hL, hR, ← smul_sub, LinearMap.rTensor_smul, LinearMap.lTensor_smul, LinearMap.smul_apply,
      LinearMap.smul_apply, RingHom.id_apply, smul_add]

@[simp, grind =] theorem preLieCoboundary_apply (r : L ⊗[R] L) (a : L) :
    preLieCoboundary r a = (LinearMap.mulLeft R a).rTensor L r +
      (LinearMap.mulLeft R a - LinearMap.mulRight R a).lTensor L r := rfl

/-- Finite-dimensional specialization of Proposition 4.6: if `r ∈ L ⊗ L`
is symmetric (`TensorProduct.comm R L L r = r`) and satisfies `IsPreLieSEquationSolution r`, then
`preLieCoboundary r` makes `L` an ordinary pre-Lie bialgebra. -/
theorem isPreLieBialgebra_preLieCoboundary {r : L ⊗[R] L}
    (hr_symm : TensorProduct.comm R L L r = r) (hr_sol : IsPreLieSEquationSolution r) :
    IsPreLieBialgebra (preLieCoboundary r) := by
  let r₀ := (completedTensorTrivialEquiv R L).symm r
  have hsymm₀ : IsSymmCompletedTensor r₀ :=
    (isSymmCompletedTensor_trivialGrading_iff r).mpr hr_symm
  have hsol₀ : IsCompletedSEquationSolution (trivialGrading R L) r₀ :=
    (isCompletedSEquationSolution_trivialGrading_iff r).mpr hr_sol
  have heq : completedPreLieCoboundary (trivialGrading R L) hsol₀.1 =
      trivialCompletedCoproduct (preLieCoboundary r) := LinearMap.ext fun a ↦ by
    apply (completedTensorTrivialEquiv R L).injective
    rw [trivialCompletedCoproduct_apply, LinearEquiv.apply_symm_apply,
      completedPreLieCoboundary_apply, map_add, preLieCoboundary_apply]
    have hml (f : L →ₗ[R] L) : completedTensorTrivialEquiv R L
        (completedMapLeft (trivialGrading R L) (trivialGrading R L) (trivialGrading R L) f r₀) =
        f.rTensor L r := by
      clear hr_symm hr_sol hsymm₀ hsol₀
      rw [completedTensorTrivialEquiv_apply, completedMapLeft_apply,
        finsum_eq_single _ 0 fun i hi ↦ by
          have := subsingleton_trivialGrading_of_ne (R := R) (B := L) hi
          rw [Subsingleton.elim (r₀ i 0) 0, map_zero]]
      dsimp only [r₀]; rw [completedTensorTrivialEquiv_symm_apply]
      induction r using TensorProduct.inductionOn with
      | tmul u v =>
        have hfu : gradedProj (trivialGrading R L) 0 (f u) = ⟨f u, Submodule.mem_top⟩ :=
          gradedProj_of_mem_same (trivialGrading R L)
            (Submodule.mem_top : f u ∈ trivialGrading R L 0)
        simp only [TensorProduct.congr_tmul, LinearMap.rTensor_tmul, LinearMap.comp_apply,
          Submodule.coe_subtype, val_trivialGradingPieceZeroEquiv, TensorProduct.congr_symm,
          trivialGradingPieceZeroEquiv_symm_apply, hfu]
      | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
    have hmr (g : L →ₗ[R] L) : completedTensorTrivialEquiv R L
        (completedMapRight (trivialGrading R L) (trivialGrading R L) (trivialGrading R L) g r₀) =
        g.lTensor L r := by
      clear hr_symm hr_sol hsymm₀ hsol₀ hml
      apply (TensorProduct.comm R L L).injective
      rw [← trivialEquiv_completedFlip, completedFlip_completedMapRight,
        completedTensorTrivialEquiv_apply, completedMapLeft_apply,
        finsum_eq_single _ 0 fun i hi ↦ by
          have := subsingleton_trivialGrading_of_ne (R := R) (B := L) hi
          rw [Subsingleton.elim (completedFlip R _ _ r₀ i 0) 0, map_zero]]
      dsimp only [r₀]; rw [completedFlip_apply, completedTensorTrivialEquiv_symm_apply]
      induction r using TensorProduct.inductionOn with
      | tmul u v =>
        have hgv : gradedProj (trivialGrading R L) 0 (g v) = ⟨g v, Submodule.mem_top⟩ :=
          gradedProj_of_mem_same (trivialGrading R L)
            (Submodule.mem_top : g v ∈ trivialGrading R L 0)
        simp only [TensorProduct.congr_tmul, TensorProduct.comm_tmul, LinearMap.rTensor_tmul,
          LinearMap.comp_apply, Submodule.coe_subtype, val_trivialGradingPieceZeroEquiv,
          TensorProduct.congr_symm, trivialGradingPieceZeroEquiv_symm_apply, LinearMap.lTensor_tmul,
          hgv]
      | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
    rw [hml, hmr]
  exact (isCompletedPreLieBialgebra_trivialGrading_iff (preLieCoboundary r)).mp
    (heq ▸ isCompletedPreLieBialgebra_completedPreLieCoboundary (trivialGrading R L) hsymm₀ hsol₀)
end PreLieIdentities
end CoboundaryBialgebra


end Papers.arxiv_2507_00492
