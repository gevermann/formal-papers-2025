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
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Canonical Casimir Tensors and Quadratic Pairing Identities

Canonical Casimir completed tensors `dualBasisCasimir` and `canonicalCasimir` on piece-finite
quadratic `ℤ`-graded right Novikov algebras, explicit Laurent and 2D formulas
(`canonicalCasimir_laurentRightNovikov`, `canonicalCasimir_twoDimQuad`), and the triple-tensor and
coproduct Casimir identities supporting `\label{pro:p-NYBE}` and the commutative coboundary square
of `arXiv:2507.00492v1`, proved under standard Lean axioms.
-/

@[expose] public section
namespace Papers.arxiv_2507_00492

open TensorProduct PreNovikovRing PreNovikovAlgebra
open Module (Dual)
open scoped TensorProduct DirectSum LaurentPolynomial

/-! ### 4. Canonical Casimir Tensor and Quadratic Pairing Identities -/

section DualBasisCasimir
variable {k B : Type*} [Field k] [AddCommGroup B] [Module k B] {ℬ : ℤ → Submodule k B}

/-- Dual-basis completed tensor `∑ α, e_{p, α} ⊗ f_{p, α}` supported on `q = -p - m`. -/
noncomputable def dualBasisCasimir (m : ℤ) {κ : ℤ → Type*} [∀ p, Fintype (κ p)]
    (eb : ∀ p : ℤ, Module.Basis (κ p) k (ℬ p))
    (fb : ∀ p : ℤ, Module.Basis (κ p) k (ℬ (-p - m))) : CompletedTensor k ℬ ℬ :=
  fun p q ↦ if h : q = -p - m then
    ∑ α : κ p, eb p α ⊗ₜ[k] LinearEquiv.ofEq _ _ (congrArg ℬ h.symm) (fb p α) else 0

@[simp] theorem dualBasisCasimir_apply (m : ℤ) {κ : ℤ → Type*} [∀ p, Fintype (κ p)]
    (eb : ∀ p : ℤ, Module.Basis (κ p) k (ℬ p))
    (fb : ∀ p : ℤ, Module.Basis (κ p) k (ℬ (-p - m))) (p q : ℤ) :
    dualBasisCasimir m eb fb p q = if h : q = -p - m then
      ∑ α : κ p, eb p α ⊗ₜ[k] LinearEquiv.ofEq _ _ (congrArg ℬ h.symm) (fb p α) else 0 := rfl
end DualBasisCasimir

section CanonicalCasimir
variable {k B : Type*} [Field k] [RightNovikovRing B] [RightNovikovAlgebra k B]
variable (ℬ : ℤ → Submodule k B) [DirectSum.Decomposition ℬ] [∀ i, FiniteDimensional k (ℬ i)]
variable (form : LinearMap.BilinForm k B) (hB : IsQuadraticGradedRightNovikov ℬ form)

/-- Canonical Casimir completed tensor `Ω ∈ B \hat⊗ B` of a piece-finite quadratic `ℤ`-graded
right Novikov algebra, uniquely characterized by `(Ω, x ⊗ y)_2 = (x, y)`. -/
noncomputable def canonicalCasimir : CompletedTensor k ℬ ℬ :=
  let m := hB.2.choose; let hm := hB.2.choose_spec
  fun p q ↦
    let e2 := TensorProduct.congr (gradedPieceEquivDual hm hB.1.2.1 p)
        (gradedPieceEquivDual hm hB.1.2.1 q) ≪≫ₗ
      TensorProduct.dualDistribEquiv k (ℬ (-p - m)) (ℬ (-q - m))
    e2.symm (TensorProduct.lift (form.compl₁₂ (ℬ (-p - m)).subtype (ℬ (-q - m)).subtype))

/-- Fundamental pairing identity `(Ω, x ⊗ₜ y)_2 = form x y` for `Ω = canonicalCasimir ℬ form hB`.
-/
@[simp, grind =] theorem completedPair2_canonicalCasimir (x y : B) :
    completedPair2 ℬ form (canonicalCasimir ℬ form hB) (x ⊗ₜ[k] y) = form x y := by
  let m := hB.2.choose; have hm : IsGradedBilinFormOfShift m ℬ form := hB.2.choose_spec
  have hhom : ∀ (i j : ℤ) {b₁ b₂ : B}, b₁ ∈ ℬ i → b₂ ∈ ℬ j →
      completedPair2 ℬ form (canonicalCasimir ℬ form hB) (b₁ ⊗ₜ[k] b₂) = form b₁ b₂ :=
    fun i j {b₁ b₂} hb₁ hb₂ ↦ by
      rw [completedPair2_tmul_of_mem hm _ hb₁ hb₂]
      set p := -i - m; set q := -j - m
      have hi : i = -p - m := by omega
      have hj : j = -q - m := by omega
      let y₁ : ℬ (-p - m) := ⟨b₁, hi ▸ hb₁⟩; let y₂ : ℬ (-q - m) := ⟨b₂, hj ▸ hb₂⟩
      let e2 := TensorProduct.congr (gradedPieceEquivDual hm hB.1.2.1 p)
          (gradedPieceEquivDual hm hB.1.2.1 q) ≪≫ₗ
        TensorProduct.dualDistribEquiv k (ℬ (-p - m)) (ℬ (-q - m))
      have he2 (w : ℬ p ⊗[k] ℬ q) :
          pair2Entry ℬ form p q w (b₁ ⊗ₜ[k] b₂) = e2 w (y₁ ⊗ₜ[k] y₂) := by
        induction w using TensorProduct.inductionOn <;>
          simp_all [e2, TensorProduct.congr_tmul, mul_comm, y₁, y₂]
      rw [he2]; exact DFunLike.congr_fun (e2.apply_symm_apply _) (y₁ ⊗ₜ[k] y₂)
  rw [← completedPair2Linear_apply hB.2]
  change completedPair2Linear hB.2 (canonicalCasimir ℬ form hB) (x ⊗ₜ[k] y) =
    TensorProduct.lift form (x ⊗ₜ[k] y)
  induction x using DirectSum.Decomposition.inductionOn ℬ with
  | zero => rw [zero_tmul, map_zero, map_zero]
  | @homogeneous i u =>
    induction y using DirectSum.Decomposition.inductionOn ℬ with
    | zero => rw [tmul_zero, map_zero, map_zero]
    | @homogeneous j v => simpa only [completedPair2Linear_apply, lift.tmul] using hhom i j u.2 v.2
    | add _ _ ih₁ ih₂ => rw [tmul_add, map_add, map_add, ih₁, ih₂]
  | add _ _ ih₁ ih₂ => rw [add_tmul, map_add, map_add, ih₁, ih₂]

variable {ℬ form hB}

/-- `canonicalCasimir ℬ form hB` is shift-supported of shift `m` whenever `form` is graded of
shift `m`. -/
theorem isShiftSupported_canonicalCasimir {m : ℤ} (hm : IsGradedBilinFormOfShift m ℬ form) :
    IsShiftSupported m (canonicalCasimir ℬ form hB) := fun p q hpq ↦ by
  let m₀ := hB.2.choose; have hm₀ := hB.2.choose_spec
  let e2 := TensorProduct.congr (gradedPieceEquivDual hm₀ hB.1.2.1 p)
      (gradedPieceEquivDual hm₀ hB.1.2.1 q) ≪≫ₗ
    TensorProduct.dualDistribEquiv k (ℬ (-p - m₀)) (ℬ (-q - m₀))
  apply e2.injective; rw [map_zero]; apply TensorProduct.ext'; intro y₁ y₂
  by_cases hy₁ : y₁.val = 0
  · have : y₁ = 0 := Subtype.ext hy₁; subst this; simp
  · have hmm₀ : m = m₀ := by
      by_contra hne
      exact hy₁ (eq_zero_of_graded_bilin_eq_zero hm₀ hB.1.2.1 y₁.2
        fun y hy ↦ hm (-p - m₀) (-(-p - m₀) - m₀) y₁.2 hy (by omega))
    subst hmm₀
    have he2 (w : ℬ p ⊗[k] ℬ q) :
        e2 w (y₁ ⊗ₜ[k] y₂) = pair2Entry ℬ form p q w (y₁.val ⊗ₜ[k] y₂.val) := by
      induction w using TensorProduct.inductionOn <;>
        simp_all [e2, TensorProduct.congr_tmul, mul_comm]
    rw [he2]
    have h1 := completedPair2_tmul_of_mem hm₀ (canonicalCasimir ℬ form hB) y₁.2 y₂.2
    rw [completedPair2_canonicalCasimir, hm (-p - m₀) (-q - m₀) y₁.2 y₂.2 (by omega)] at h1
    revert h1; rw [show -(-p - m₀) - m₀ = p by omega, show -(-q - m₀) - m₀ = q by omega]; intro h1
    exact h1.symm

/-- `canonicalCasimir ℬ form hB` is row-and-column finite. -/
theorem isRowColFinite_canonicalCasimir : IsRowColFinite (canonicalCasimir ℬ form hB) :=
  (isShiftSupported_canonicalCasimir hB.2.choose_spec).isRowColFinite

/-- `canonicalCasimir ℬ form hB` is symmetric (`\hatτ(Ω) = Ω`). -/
theorem isSymmCompletedTensor_canonicalCasimir :
    IsSymmCompletedTensor (canonicalCasimir ℬ form hB) := by
  obtain ⟨m, hm⟩ := hB.2
  refine eq_of_completedPair2_eq hB.1.2.1 hB.2 fun i j {b₁ b₂} hb₁ hb₂ ↦ ?_
  rw [completedPair2_tmul_of_mem hm _ hb₁ hb₂]
  have hfl : pair2Entry ℬ form (-i - m) (-j - m)
      (completedFlip k ℬ ℬ (canonicalCasimir ℬ form hB) (-i - m) (-j - m)) (b₁ ⊗ₜ[k] b₂) =
      pair2Entry ℬ form (-j - m) (-i - m) (canonicalCasimir ℬ form hB (-j - m) (-i - m))
        (b₂ ⊗ₜ[k] b₁) := by
    rw [completedFlip_apply]
    induction canonicalCasimir ℬ form hB (-j - m) (-i - m) using TensorProduct.inductionOn <;>
      simp_all [mul_comm]
  rw [hfl, ← completedPair2_tmul_of_mem hm _ hb₂ hb₁, completedPair2_canonicalCasimir,
    completedPair2_canonicalCasimir, hB.1.1.eq]

/-- Any dual homogeneous basis expansion `∑_{p, α} e_{p, α} ⊗ f_{p, α}` equals
`canonicalCasimir ℬ form hB`. -/
theorem eq_canonicalCasimir_of_dualBasis {m : ℤ} (hm : IsGradedBilinFormOfShift m ℬ form)
    {κ : ℤ → Type*} [∀ p, Fintype (κ p)] {_ : ∀ (p : ℤ) (α β : κ p), Decidable (α = β)}
    (eb : ∀ p : ℤ, Module.Basis (κ p) k (ℬ p))
    (fb : ∀ p : ℤ, Module.Basis (κ p) k (ℬ (-p - m)))
    (hdual : ∀ (p : ℤ) (α β : κ p), form (eb p α).val (fb p β).val = if α = β then 1 else 0) :
    dualBasisCasimir m eb fb = canonicalCasimir ℬ form hB := by
  refine eq_of_completedPair2_eq hB.1.2.1 hB.2 fun i j {b₁ b₂} hb₁ hb₂ ↦ ?_
  rw [completedPair2_canonicalCasimir, completedPair2_tmul_of_mem hm _ hb₁ hb₂,
    dualBasisCasimir_apply]
  split_ifs with hq
  · let p := -i - m
    have hjp : j = p := by omega
    have hx2 : b₂ = ∑ β : κ p, (eb p).repr ⟨b₂, hjp ▸ hb₂⟩ β • (eb p β).val := by
      have hs := congrArg Subtype.val ((eb p).sum_repr ⟨b₂, hjp ▸ hb₂⟩)
      simpa only [Finset.sum_coe_sort, Submodule.coe_sum, SetLike.val_smul] using hs.symm
    have hcoeff (α β : κ p) :
        form (LinearEquiv.ofEq _ _ (congrArg ℬ hq.symm) (fb p α)).val (eb p β).val =
          if α = β then 1 else 0 := by
      have hv : (LinearEquiv.ofEq _ _ (congrArg ℬ hq.symm) (fb p α)).val = (fb p α).val := rfl
      rw [hv, hB.1.1.eq, hdual p β α]; split_ifs with h1 h2 h2 <;> [rfl; exact absurd h1.symm h2;
        exact absurd h2.symm h1; rfl]
    rw [map_sum, LinearMap.sum_apply]; simp only [pair2Entry_tmul]
    calc ∑ α : κ p, form (eb p α).val b₁ *
          form (LinearEquiv.ofEq _ _ (congrArg ℬ hq.symm) (fb p α)).val b₂
        = ∑ α : κ p, ∑ β : κ p, (eb p).repr ⟨b₂, hjp ▸ hb₂⟩ β *
            (form (eb p α).val b₁ *
              form (LinearEquiv.ofEq _ _ (congrArg ℬ hq.symm) (fb p α)).val (eb p β).val) := by
          refine Finset.sum_congr rfl fun α _ ↦ ?_; conv_lhs => rw [hx2]
          simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun β _ ↦ by ring
      _ = ∑ β : κ p, ∑ α : κ p, (eb p).repr ⟨b₂, hjp ▸ hb₂⟩ β *
            (if α = β then form (eb p α).val b₁ else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun α _ ↦ by
            rw [hcoeff α β, mul_ite, mul_one, mul_zero]
      _ = ∑ β : κ p, (eb p).repr ⟨b₂, hjp ▸ hb₂⟩ β * form (eb p β).val b₁ :=
          Finset.sum_congr rfl fun β _ ↦ by rw [← Finset.mul_sum, Finset.sum_ite_eq']; simp
      _ = form b₁ b₂ := by
          conv_rhs => rw [hx2]
          rw [map_sum]; refine Finset.sum_congr rfl fun β _ ↦ ?_
          rw [map_smul, smul_eq_mul, hB.1.1.eq]
  · rw [map_zero, LinearMap.zero_apply]
    exact (hm i j hb₁ hb₂ (by omega)).symm
end CanonicalCasimir

section ConcreteCasimir
/-- Explicit Laurent Casimir formula: at `(p, q)`, nonzero iff `p + q + 3 = 0`, equal to
`t^{p+1} ⊗ t^{q+1}`. -/
theorem canonicalCasimir_laurentRightNovikov (k : Type*) [Field k] (p q : ℤ) :
    canonicalCasimir (laurentRightNovikovGrading k) (laurentRightNovikovBilinForm k)
        (isQuadraticGradedRightNovikov_laurentRightNovikov k) p q =
      if p + q + 3 = 0 then
        laurentRightNovikovGradingEquiv k p 1 ⊗ₜ[k] laurentRightNovikovGradingEquiv k q 1
      else 0 := by
  let eb : ∀ s : ℤ, Module.Basis Unit k (laurentRightNovikovGrading k s) := fun s ↦
    (Module.Basis.singleton Unit k).map (laurentRightNovikovGradingEquiv k s)
  let fb : ∀ s : ℤ, Module.Basis Unit k (laurentRightNovikovGrading k (-s - 3)) := fun s ↦
    (Module.Basis.singleton Unit k).map (laurentRightNovikovGradingEquiv k (-s - 3))
  have hdual : ∀ (s : ℤ) (α β : Unit),
      laurentRightNovikovBilinForm k (eb s α).val (fb s β).val = if α = β then 1 else 0 :=
    fun s α β ↦ by
      dsimp only [eb, fb]
      rw [Module.Basis.map_apply, Module.Basis.map_apply]
      simp [val_laurentRightNovikovGradingEquiv, laurentRightNovikovBilinForm_T,
        Subsingleton.elim α β, show s + 1 + (-s - 3 + 1) + 1 = 0 by omega]
  have hca := congrFun (congrFun (eq_canonicalCasimir_of_dualBasis
    (hB := isQuadraticGradedRightNovikov_laurentRightNovikov k)
    (isGradedBilinFormOfShift_laurentRightNovikov k) eb fb hdual) p) q
  rw [← hca, dualBasisCasimir_apply]
  split_ifs with h1 h2
  · dsimp only [eb, fb]
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
      Module.Basis.map_apply, Module.Basis.singleton_apply]
    congr 1; apply Subtype.ext
    change (laurentRightNovikovGradingEquiv k (-p - 3) 1).val =
      (laurentRightNovikovGradingEquiv k q 1).val
    rw [val_laurentRightNovikovGradingEquiv, val_laurentRightNovikovGradingEquiv,
      show -p - 3 + 1 = q + 1 by omega]
  · omega
  · omega
  · rfl

/-- Explicit 2D `TwoDimQuadRightNovikov` Casimir formula:
`(completedTensorTrivialEquiv k _).symm (xBasis ⊗ₜ yBasis + yBasis ⊗ₜ xBasis)`. -/
theorem canonicalCasimir_twoDimQuad (k : Type*) [Field k] :
    canonicalCasimir (trivialGrading k (TwoDimQuadRightNovikov k)) (twoDimQuadBilinForm k)
        ((isQuadraticGradedRightNovikov_trivialGrading_iff _).mpr
          (isQuadraticRightNovikov_twoDimQuadBilinForm k)) =
      (completedTensorTrivialEquiv k (TwoDimQuadRightNovikov k)).symm
        (TwoDimQuadRightNovikov.xBasis k ⊗ₜ[k] TwoDimQuadRightNovikov.yBasis k +
          TwoDimQuadRightNovikov.yBasis k ⊗ₜ[k] TwoDimQuadRightNovikov.xBasis k) := by
  let hB := (isQuadraticGradedRightNovikov_trivialGrading_iff (twoDimQuadBilinForm k)).mpr
    (isQuadraticRightNovikov_twoDimQuadBilinForm k)
  refine eq_of_completedPair2_eq hB.1.2.1 hB.2 fun i j {b₁ b₂} hb₁ hb₂ ↦ ?_
  rw [completedPair2_canonicalCasimir]
  have hm := isGradedBilinFormOfShift_trivialGrading (twoDimQuadBilinForm k)
  by_cases hi : i = 0
  · by_cases hj : j = 0
    · subst hi hj; rw [completedPair2_tmul_of_mem hm _ hb₁ hb₂]
      have h0 : (-0 - 0 : ℤ) = 0 := rfl; rw [h0, completedTensorTrivialEquiv_symm_apply]
      simp only [TensorProduct.congr_tmul, map_add, pair2Entry_tmul,
        val_trivialGradingPieceZeroEquiv, LinearMap.add_apply, twoDimQuadBilinForm_apply,
        TwoDimQuadRightNovikov.xBasis_xCoord, TwoDimQuadRightNovikov.xBasis_yCoord,
        TwoDimQuadRightNovikov.yBasis_xCoord, TwoDimQuadRightNovikov.yBasis_yCoord]
      ring
    · rw [trivialGrading_of_ne k _ hj, Submodule.mem_bot] at hb₂; subst hb₂
      rw [tmul_zero, map_zero, ← completedPair2Linear_apply hB.2, map_zero]
  · rw [trivialGrading_of_ne k _ hi, Submodule.mem_bot] at hb₁; subst hb₁
    rw [zero_tmul, map_zero, LinearMap.zero_apply, ← completedPair2Linear_apply hB.2, map_zero]
end ConcreteCasimir

section GradedMulHelpers
variable {k B : Type*} [CommRing k] [NonUnitalNonAssocRing B] [Module k B]
variable [IsScalarTower k B B] [SMulCommClass k B B]
variable {ℬ : ℤ → Submodule k B} [SetLike.GradedMul ℬ]

private theorem gradedMul_mem_shift0 (i j : ℤ) {x y : B} (hx : x ∈ ℬ i) (hy : y ∈ ℬ j) :
    LinearMap.mul k B x y ∈ ℬ (i + j + 0) := by
  simpa only [add_zero, LinearMap.mul_apply'] using SetLike.GradedMul.mul_mem hx hy

private theorem gradedMulFlip_mem_shift0 (i j : ℤ) {x y : B} (hx : x ∈ ℬ i) (hy : y ∈ ℬ j) :
    (LinearMap.mul k B).flip x y ∈ ℬ (i + j + 0) := by
  simpa only [add_zero, LinearMap.flip_apply, LinearMap.mul_apply', add_comm i j] using
    SetLike.GradedMul.mul_mem hy hx
end GradedMulHelpers

section SwapPair3Loc
variable {k B : Type*} [CommRing k] [AddCommGroup B] [Module k B]

private theorem completedPair3_swap12_of_mem_loc {m : ℤ} {ℬ : ℤ → Submodule k B}
    {form : LinearMap.BilinForm k B} (hm : IsGradedBilinFormOfShift m ℬ form)
    (s : CompletedTripleTensor k ℬ) {i j l : ℤ} {a b c : B}
    (ha : a ∈ ℬ i) (hb : b ∈ ℬ j) (hc : c ∈ ℬ l) :
    completedPair3 ℬ form (completedSwap12 k ℬ s) (a ⊗ₜ[k] (b ⊗ₜ[k] c)) =
      completedPair3 ℬ form s (b ⊗ₜ[k] (a ⊗ₜ[k] c)) := by
  rw [completedPair3_tmul_of_mem hm _ ha hb hc, completedPair3_tmul_of_mem hm _ hb ha hc,
    completedSwap12_apply]
  induction s (-j - m) (-i - m) (-l - m) using tripleTensor_inductionOn <;> simp_all [mul_left_comm]

private theorem completedPair3_swap23_of_mem_loc {m : ℤ} {ℬ : ℤ → Submodule k B}
    {form : LinearMap.BilinForm k B} (hm : IsGradedBilinFormOfShift m ℬ form)
    (s : CompletedTripleTensor k ℬ) {i j l : ℤ} {a b c : B}
    (ha : a ∈ ℬ i) (hb : b ∈ ℬ j) (hc : c ∈ ℬ l) :
    completedPair3 ℬ form (completedSwap23 k ℬ s) (a ⊗ₜ[k] (b ⊗ₜ[k] c)) =
      completedPair3 ℬ form s (a ⊗ₜ[k] (c ⊗ₜ[k] b)) := by
  rw [completedPair3_tmul_of_mem hm _ ha hb hc, completedPair3_tmul_of_mem hm _ ha hc hb,
    completedSwap23_apply]
  induction s (-i - m) (-l - m) (-j - m) using tripleTensor_inductionOn <;> simp_all [mul_comm]
end SwapPair3Loc

section CasimirIdentities
variable {k B : Type*} [Field k] [RightNovikovRing B] [RightNovikovAlgebra k B]
variable {ℬ : ℤ → Submodule k B} [DirectSum.Decomposition ℬ] [∀ i, FiniteDimensional k (ℬ i)]
variable {form : LinearMap.BilinForm k B} (hB : IsQuadraticGradedRightNovikov ℬ form)

private theorem lift_compl₁₂_mul_add_left {M N : Type*} [AddCommMonoid M] [Module k M]
    [AddCommMonoid N] [Module k N] (f₁ f₂ : M →ₗ[k] k) (ψ : N →ₗ[k] k) (w : M ⊗[k] N) :
    TensorProduct.lift ((LinearMap.mul k k).compl₁₂ (f₁ + f₂) ψ) w =
      TensorProduct.lift ((LinearMap.mul k k).compl₁₂ f₁ ψ) w +
        TensorProduct.lift ((LinearMap.mul k k).compl₁₂ f₂ ψ) w := by
  induction w using TensorProduct.inductionOn with
  | tmul u v =>
    simp only [lift.tmul, LinearMap.compl₁₂_apply, LinearMap.mul_apply', LinearMap.add_apply,
      add_mul]
  | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]; abel

private theorem casimir_contract {m j : ℤ} (hm : IsGradedBilinFormOfShift m ℬ form)
    (g : ℬ j →ₗ[k] k) {b : B} (hb : b ∈ ℬ j) :
    TensorProduct.lift ((LinearMap.mul k k).compl₁₂ g (form.flip b ∘ₗ (ℬ (-j - m)).subtype))
      (canonicalCasimir ℬ form hB j (-j - m)) = g ⟨b, hb⟩ := by
  let p₀ := -j - m
  have hp₀ : -p₀ - m = j := by omega
  let w : ℬ p₀ := (gradedPieceEquivDual hm hB.1.2.1 p₀).symm
    (g ∘ₗ (LinearEquiv.ofEq _ _ (congrArg ℬ hp₀)).toLinearMap)
  have hw_eq (u : ℬ j) : form u.val w.val = g u := by
    rw [hB.1.1.eq]
    exact apply_gradedPieceEquivDual_symm hm hB.1.2.1 p₀ _
      (LinearEquiv.ofEq _ _ (congrArg ℬ hp₀.symm) u)
  have h1 := completedPair2_tmul_of_mem hm (canonicalCasimir ℬ form hB) w.2 hb
  rw [completedPair2_canonicalCasimir] at h1
  have hw_id : -p₀ - m = j := hp₀
  have hpair : pair2Entry ℬ form (-p₀ - m) (-j - m)
      (canonicalCasimir ℬ form hB (-p₀ - m) (-j - m)) (w.val ⊗ₜ[k] b) =
      TensorProduct.lift ((LinearMap.mul k k).compl₁₂ g (form.flip b ∘ₗ (ℬ (-j - m)).subtype))
        (canonicalCasimir ℬ form hB j (-j - m)) := by
    revert hw_id; generalize -p₀ - m = j'; rintro rfl
    induction canonicalCasimir ℬ form hB j' (-j' - m) using TensorProduct.inductionOn with
    | tmul u v =>
      simp only [pair2Entry_tmul, lift.tmul, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
        LinearMap.comp_apply, Submodule.coe_subtype, hw_eq u]; rfl
    | add _ _ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂]
  rw [← hpair, ← h1, hB.1.1.eq]; exact hw_eq ⟨b, hb⟩

private theorem casimir_slot1_pair3 {m i j l : ℤ} (hm : IsGradedBilinFormOfShift m ℬ form)
    (μ : B →ₗ[k] B →ₗ[k] B)
    (hμ : ∀ (p q : ℤ) {x y : B}, x ∈ ℬ p → y ∈ ℬ q → μ x y ∈ ℬ (p + q + 0))
    {a b c : B} (ha : a ∈ ℬ i) (hb : b ∈ ℬ j) (hc : c ∈ ℬ l) :
    completedPair3 ℬ form
      (completedSlot1OfShift 0 μ hμ (canonicalCasimir ℬ form hB) (canonicalCasimir ℬ form hB))
      (a ⊗ₜ[k] (b ⊗ₜ[k] c)) = form (μ b c) a := by
  rw [completedPair3_tmul_of_mem hm _ ha hb hc, completedSlot1OfShift_apply]
  by_cases hsum : i + j + l + m = 0
  · have hpi : -i - m - 0 - j = l := by omega
    rw [finsum_eq_single _ j fun idx hidx ↦ by
      rw [isShiftSupported_canonicalCasimir hm idx (-j - m) (by omega), zero_tmul, map_zero]]
    let g₁ (v₂ : ℬ (-i - m - 0 - j)) : ℬ j →ₗ[k] k :=
      { toFun := fun u₁ ↦ form (μ u₁.val v₂.val) a
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp }
    have hg₁_add (x y : ℬ (-i - m - 0 - j)) : g₁ (x + y) = g₁ x + g₁ y :=
      LinearMap.ext fun u₁ ↦ by simp [g₁, map_add]
    have hg₁_smul (r : k) (x : ℬ (-i - m - 0 - j)) : g₁ (r • x) = r • g₁ x :=
      LinearMap.ext fun u₁ ↦ by simp [g₁, map_smul]
    have hg₂_add (x y : ℬ (-i - m - 0 - j)) (w : ℬ j ⊗[k] ℬ (-j - m)) :
        TensorProduct.lift ((LinearMap.mul k k).compl₁₂ (g₁ (x + y))
            (form.flip b ∘ₗ (ℬ (-j - m)).subtype)) w =
          TensorProduct.lift ((LinearMap.mul k k).compl₁₂ (g₁ x)
            (form.flip b ∘ₗ (ℬ (-j - m)).subtype)) w +
          TensorProduct.lift ((LinearMap.mul k k).compl₁₂ (g₁ y)
            (form.flip b ∘ₗ (ℬ (-j - m)).subtype)) w := by
      rw [hg₁_add, lift_compl₁₂_mul_add_left]
    have hg₂_smul (r : k) (x : ℬ (-i - m - 0 - j)) (w : ℬ j ⊗[k] ℬ (-j - m)) :
        TensorProduct.lift ((LinearMap.mul k k).compl₁₂ (g₁ (r • x))
            (form.flip b ∘ₗ (ℬ (-j - m)).subtype)) w =
          r • TensorProduct.lift ((LinearMap.mul k k).compl₁₂ (g₁ x)
            (form.flip b ∘ₗ (ℬ (-j - m)).subtype)) w := by
      induction w using TensorProduct.inductionOn with
      | tmul u v =>
        simp only [lift.tmul, LinearMap.compl₁₂_apply, LinearMap.mul_apply', hg₁_smul,
          LinearMap.smul_apply, smul_eq_mul]; ring
      | add _ _ ih₁ ih₂ => simp only [map_add, smul_add, ih₁, ih₂]
    let g₂ (w : ℬ j ⊗[k] ℬ (-j - m)) : ℬ (-i - m - 0 - j) →ₗ[k] k :=
      { toFun := fun v₂ ↦ TensorProduct.lift
          ((LinearMap.mul k k).compl₁₂ (g₁ v₂) (form.flip b ∘ₗ (ℬ (-j - m)).subtype)) w
        map_add' := fun x y ↦ hg₂_add x y w
        map_smul' := fun r x ↦ hg₂_smul r x w }
    have hpiece_tmul (u₁ : ℬ j) (v₁ : ℬ (-j - m)) (u₂ : ℬ (-i - m - 0 - j)) (v₂ : ℬ (-l - m)) :
        pair3Entry ℬ form (-i - m) (-j - m) (-l - m)
          (completedSlot1Piece 0 μ hμ (-i - m) (-j - m) (-l - m) j
            ((u₁ ⊗ₜ[k] v₁) ⊗ₜ[k] (u₂ ⊗ₜ[k] v₂))) (a ⊗ₜ[k] (b ⊗ₜ[k] c)) =
        TensorProduct.lift ((LinearMap.mul k k).compl₁₂ (g₂ (u₁ ⊗ₜ[k] v₁))
          (form.flip c ∘ₗ (ℬ (-l - m)).subtype)) (u₂ ⊗ₜ[k] v₂) := by
      simp only [completedSlot1Piece_tmul, pair3Entry_tmul, lift.tmul, LinearMap.compl₁₂_apply,
        LinearMap.mul_apply', LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
        Submodule.coe_subtype, g₂, g₁]
      exact (mul_assoc _ _ _).symm
    have hpiece (w₁ : ℬ j ⊗[k] ℬ (-j - m)) (w₂ : ℬ (-i - m - 0 - j) ⊗[k] ℬ (-l - m)) :
        pair3Entry ℬ form (-i - m) (-j - m) (-l - m)
          (completedSlot1Piece 0 μ hμ (-i - m) (-j - m) (-l - m) j (w₁ ⊗ₜ[k] w₂))
          (a ⊗ₜ[k] (b ⊗ₜ[k] c)) =
        TensorProduct.lift ((LinearMap.mul k k).compl₁₂ (g₂ w₁)
          (form.flip c ∘ₗ (ℬ (-l - m)).subtype)) w₂ := by
      induction w₁ using TensorProduct.inductionOn with
      | tmul u₁ v₁ =>
        induction w₂ using TensorProduct.inductionOn with
        | tmul u₂ v₂ => exact hpiece_tmul u₁ v₁ u₂ v₂
        | add _ _ ih₁ ih₂ => simp only [tmul_add, map_add, LinearMap.add_apply, ih₁, ih₂]
      | add x₁ y₁ ih₁ ih₂ =>
        have hg₂_w : g₂ (x₁ + y₁) = g₂ x₁ + g₂ y₁ := LinearMap.ext fun v₂ ↦ by
          simp only [g₂, LinearMap.coe_mk, AddHom.coe_mk, map_add, LinearMap.add_apply]
        rw [add_tmul, map_add, map_add, LinearMap.add_apply, ih₁, ih₂, hg₂_w,
          lift_compl₁₂_mul_add_left]
    rw [hpiece]
    have hinner (w₂ : ℬ (-i - m - 0 - j) ⊗[k] ℬ (-l - m)) :
        TensorProduct.lift ((LinearMap.mul k k).compl₁₂
          (g₂ (canonicalCasimir ℬ form hB j (-j - m)))
          (form.flip c ∘ₗ (ℬ (-l - m)).subtype)) w₂ =
        TensorProduct.lift ((LinearMap.mul k k).compl₁₂
          ({ toFun := fun v₂ : ℬ (-i - m - 0 - j) ↦ form (μ b v₂.val) a
             map_add' := fun _ _ ↦ by simp
             map_smul' := fun _ _ ↦ by simp } : ℬ (-i - m - 0 - j) →ₗ[k] k)
          (form.flip c ∘ₗ (ℬ (-l - m)).subtype)) w₂ := by
      induction w₂ using TensorProduct.inductionOn with
      | tmul u₂ v₂ =>
        simp only [lift.tmul, LinearMap.compl₁₂_apply, LinearMap.mul_apply', LinearMap.coe_mk,
          AddHom.coe_mk]
        exact congrArg (· * _) (casimir_contract hB hm (g₁ u₂) hb)
      | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
    rw [hinner]
    subst hpi
    exact casimir_contract hB hm _ hc
  · have hzero : ∀ idx : ℤ, completedSlot1Piece 0 μ hμ (-i - m) (-j - m) (-l - m) idx
        (canonicalCasimir ℬ form hB idx (-j - m) ⊗ₜ[k]
          canonicalCasimir ℬ form hB (-i - m - 0 - idx) (-l - m)) = 0 := fun idx ↦ by
      by_cases h1 : idx + (-j - m) + m = 0
      · rw [isShiftSupported_canonicalCasimir hm (-i - m - 0 - idx) (-l - m) (by omega),
          tmul_zero, map_zero]
      · rw [isShiftSupported_canonicalCasimir hm idx (-j - m) h1, zero_tmul, map_zero]
    rw [finsum_eq_zero_of_forall_eq_zero hzero, map_zero, LinearMap.zero_apply]
    exact (hm (j + l) i (by simpa only [add_zero] using hμ j l hb hc) ha (by omega)).symm

private theorem casimir_slot2_pair3 {m i j l : ℤ} (hm : IsGradedBilinFormOfShift m ℬ form)
    (μ : B →ₗ[k] B →ₗ[k] B)
    (hμ : ∀ (p q : ℤ) {x y : B}, x ∈ ℬ p → y ∈ ℬ q → μ x y ∈ ℬ (p + q + 0))
    {a b c : B} (ha : a ∈ ℬ i) (hb : b ∈ ℬ j) (hc : c ∈ ℬ l) :
    completedPair3 ℬ form
      (completedSlot2OfShift 0 μ hμ (canonicalCasimir ℬ form hB) (canonicalCasimir ℬ form hB))
      (a ⊗ₜ[k] (b ⊗ₜ[k] c)) = form (μ a c) b := by
  rw [← completedSwap12_completedSlot1OfShift 0 μ hμ
    (isSymmCompletedTensor_canonicalCasimir (hB := hB))]
  have h1 := completedPair3_swap12_of_mem_loc hm
    (completedSlot1OfShift 0 μ hμ (canonicalCasimir ℬ form hB) (canonicalCasimir ℬ form hB))
    ha hb hc
  rw [h1, casimir_slot1_pair3 hB hm μ hμ hb ha hc]

private theorem casimir_slot3_pair3 {m i j l : ℤ} (hm : IsGradedBilinFormOfShift m ℬ form)
    (μ : B →ₗ[k] B →ₗ[k] B)
    (hμ : ∀ (p q : ℤ) {x y : B}, x ∈ ℬ p → y ∈ ℬ q → μ x y ∈ ℬ (p + q + 0))
    {a b c : B} (ha : a ∈ ℬ i) (hb : b ∈ ℬ j) (hc : c ∈ ℬ l) :
    completedPair3 ℬ form
      (completedSlot3OfShift 0 μ hμ (canonicalCasimir ℬ form hB) (canonicalCasimir ℬ form hB))
      (a ⊗ₜ[k] (b ⊗ₜ[k] c)) = form (μ a b) c := by
  rw [← completedSwap23_completedSlot2OfShift 0 μ hμ
    (isSymmCompletedTensor_canonicalCasimir (hB := hB))]
  have h1 := completedPair3_swap23_of_mem_loc hm
    (completedSlot2OfShift 0 μ hμ (canonicalCasimir ℬ form hB) (canonicalCasimir ℬ form hB))
    ha hb hc
  rw [h1, casimir_slot2_pair3 hB hm μ hμ ha hc hb]

section GradedMulCasimir
variable [SetLike.GradedMul ℬ]

/-- First Casimir triple-tensor identity (L1629–L1631):
`∑ e_p ⊗ (f_p * e_q) ⊗ f_q = -(∑ (e_p * e_q) ⊗ f_p ⊗ f_q + ∑ (e_q * e_p) ⊗ f_p ⊗ f_q)`. -/
theorem completedSlot2OfShift_mul_canonicalCasimir :
    completedSlot2OfShift 0 (LinearMap.mul k B)
        (fun _ _ {_ _} hx hy ↦ by
        simpa only [add_zero, LinearMap.mul_apply'] using SetLike.GradedMul.mul_mem hx hy)
        (canonicalCasimir ℬ form hB) (canonicalCasimir ℬ form hB) =
      -(completedSlot1OfShift 0 (LinearMap.mul k B)
          (fun _ _ {_ _} hx hy ↦ by
          simpa only [add_zero, LinearMap.mul_apply'] using SetLike.GradedMul.mul_mem hx hy)
          (canonicalCasimir ℬ form hB) (canonicalCasimir ℬ form hB) +
        completedSlot1OfShift 0 (LinearMap.mul k B).flip
          (fun _ _ {_ _} hx hy ↦ by
          simpa only [add_zero, LinearMap.flip_apply, LinearMap.mul_apply', add_comm] using
            SetLike.GradedMul.mul_mem hy hx)
          (canonicalCasimir ℬ form hB) (canonicalCasimir ℬ form hB)) := by
  obtain ⟨m, hm⟩ := hB.2
  have hgrad : IsGradedBilinForm ℬ form := ⟨m, hm⟩
  refine eq_of_completedPair3_eq hB.1.2.1 hgrad fun i j l {a b c} ha hb hc ↦ ?_
  rw [← completedPair3Linear_apply hgrad, ← completedPair3Linear_apply hgrad, map_neg, map_add,
    LinearMap.neg_apply, LinearMap.add_apply, completedPair3Linear_apply,
    completedPair3Linear_apply, completedPair3Linear_apply,
    casimir_slot2_pair3 hB hm _ gradedMul_mem_shift0 ha hb hc,
    casimir_slot1_pair3 hB hm _ gradedMul_mem_shift0 ha hb hc,
    casimir_slot1_pair3 hB hm _ gradedMulFlip_mem_shift0 ha hb hc]
  simp only [LinearMap.mul_apply', LinearMap.flip_apply]
  rw [hB.1.2.2 a c b, map_add, hB.1.1.eq a (c * b), hB.1.1.eq a (b * c), add_comm]

/-- Second Casimir triple-tensor identity (L1636–L1638):
`∑ e_p ⊗ (e_q * f_p) ⊗ f_q = ∑ (e_q * e_p) ⊗ f_p ⊗ f_q`. -/
theorem completedSlot2OfShift_mulFlip_canonicalCasimir :
    completedSlot2OfShift 0 (LinearMap.mul k B).flip
        (fun _ _ {_ _} hx hy ↦ by
        simpa only [add_zero, LinearMap.flip_apply, LinearMap.mul_apply', add_comm] using
          SetLike.GradedMul.mul_mem hy hx)
        (canonicalCasimir ℬ form hB) (canonicalCasimir ℬ form hB) =
      completedSlot1OfShift 0 (LinearMap.mul k B).flip
        (fun _ _ {_ _} hx hy ↦ by
        simpa only [add_zero, LinearMap.flip_apply, LinearMap.mul_apply', add_comm] using
          SetLike.GradedMul.mul_mem hy hx)
        (canonicalCasimir ℬ form hB) (canonicalCasimir ℬ form hB) := by
  obtain ⟨m, hm⟩ := hB.2
  have hgrad : IsGradedBilinForm ℬ form := ⟨m, hm⟩
  refine eq_of_completedPair3_eq hB.1.2.1 hgrad fun i j l {a b c} ha hb hc ↦ ?_
  rw [casimir_slot2_pair3 hB hm _ gradedMulFlip_mem_shift0 ha hb hc,
    casimir_slot1_pair3 hB hm _ gradedMulFlip_mem_shift0 ha hb hc]
  simp only [LinearMap.flip_apply, LinearMap.mul_apply']
  rw [hB.1.form_mul_left_eq c a b, hB.1.1.eq a (c * b)]

/-- Third Casimir triple-tensor identity (L1639–L1641):
`∑ e_p ⊗ e_q ⊗ (f_q * f_p) = ∑ (e_p * e_q) ⊗ f_p ⊗ f_q`. -/
theorem completedSlot3OfShift_mulFlip_canonicalCasimir :
    completedSlot3OfShift 0 (LinearMap.mul k B).flip
        (fun _ _ {_ _} hx hy ↦ by
        simpa only [add_zero, LinearMap.flip_apply, LinearMap.mul_apply', add_comm] using
          SetLike.GradedMul.mul_mem hy hx)
        (canonicalCasimir ℬ form hB) (canonicalCasimir ℬ form hB) =
      completedSlot1OfShift 0 (LinearMap.mul k B)
        (fun _ _ {_ _} hx hy ↦ by
        simpa only [add_zero, LinearMap.mul_apply'] using SetLike.GradedMul.mul_mem hx hy)
        (canonicalCasimir ℬ form hB) (canonicalCasimir ℬ form hB) := by
  obtain ⟨m, hm⟩ := hB.2
  have hgrad : IsGradedBilinForm ℬ form := ⟨m, hm⟩
  refine eq_of_completedPair3_eq hB.1.2.1 hgrad fun i j l {a b c} ha hb hc ↦ ?_
  rw [casimir_slot3_pair3 hB hm _ gradedMulFlip_mem_shift0 ha hb hc,
    casimir_slot1_pair3 hB hm _ gradedMul_mem_shift0 ha hb hc]
  simp only [LinearMap.flip_apply, LinearMap.mul_apply']
  rw [hB.1.form_mul_left_eq b a c, hB.1.1.eq a (b * c)]

/-- Fourth Casimir-triple-tensor identity (L1635):
`∑ e_p ⊗ e_q ⊗ (f_p * f_q) = -(∑ (e_q * e_p) ⊗ f_p ⊗ f_q + ∑ (e_p * e_q) ⊗ f_p ⊗ f_q)`. -/
theorem completedSlot3OfShift_mul_canonicalCasimir :
    completedSlot3OfShift 0 (LinearMap.mul k B)
        (fun _ _ {_ _} hx hy ↦ by
        simpa only [add_zero, LinearMap.mul_apply'] using SetLike.GradedMul.mul_mem hx hy)
        (canonicalCasimir ℬ form hB) (canonicalCasimir ℬ form hB) =
      -(completedSlot1OfShift 0 (LinearMap.mul k B).flip
          (fun _ _ {_ _} hx hy ↦ by
          simpa only [add_zero, LinearMap.flip_apply, LinearMap.mul_apply', add_comm] using
            SetLike.GradedMul.mul_mem hy hx)
          (canonicalCasimir ℬ form hB) (canonicalCasimir ℬ form hB) +
        completedSlot1OfShift 0 (LinearMap.mul k B)
          (fun _ _ {_ _} hx hy ↦ by
          simpa only [add_zero, LinearMap.mul_apply'] using SetLike.GradedMul.mul_mem hx hy)
          (canonicalCasimir ℬ form hB) (canonicalCasimir ℬ form hB)) := by
  obtain ⟨m, hm⟩ := hB.2
  have hgrad : IsGradedBilinForm ℬ form := ⟨m, hm⟩
  refine eq_of_completedPair3_eq hB.1.2.1 hgrad fun i j l {a b c} ha hb hc ↦ ?_
  rw [← completedPair3Linear_apply hgrad, ← completedPair3Linear_apply hgrad, map_neg, map_add,
    LinearMap.neg_apply, LinearMap.add_apply, completedPair3Linear_apply,
    completedPair3Linear_apply, completedPair3Linear_apply,
    casimir_slot3_pair3 hB hm _ gradedMul_mem_shift0 ha hb hc,
    casimir_slot1_pair3 hB hm _ gradedMulFlip_mem_shift0 ha hb hc,
    casimir_slot1_pair3 hB hm _ gradedMul_mem_shift0 ha hb hc]
  simp only [LinearMap.mul_apply', LinearMap.flip_apply]
  rw [hB.1.2.2 a b c, map_add, hB.1.1.eq a (b * c), hB.1.1.eq a (c * b), add_comm]
end GradedMulCasimir

omit [∀ (i : ℤ), FiniteDimensional k (ℬ i)] in
private theorem form_gradedProj_left_of_mem_loc {m : ℤ}
    (hm : IsGradedBilinFormOfShift m ℬ form) {i : ℤ} (w : B) {y : B} (hy : y ∈ ℬ i) :
    form (gradedProj ℬ (-i - m) w).val y = form w y := by
  induction w using DirectSum.Decomposition.inductionOn ℬ with
  | zero => simp
  | @homogeneous r u =>
    by_cases hr : r = -i - m
    · subst hr; rw [gradedProj_coe]
    · rw [gradedProj_coe_of_ne ℬ u hr, Submodule.coe_zero, map_zero, LinearMap.zero_apply,
        hm r i u.2 hy (by omega)]
  | add _ _ ih₁ ih₂ =>
    rw [map_add, Submodule.coe_add, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply,
      ih₁, ih₂]

private theorem completedPair2_completedMapLeft_canonicalCasimir {m i j : ℤ}
    (hm : IsGradedBilinFormOfShift m ℬ form) {f fStar : B →ₗ[k] B}
    (hadj : ∀ u e : B, form (f u) e = form u (fStar e)) {e d : B} (he : e ∈ ℬ i) (hd : d ∈ ℬ j) :
    completedPair2 ℬ form (completedMapLeft ℬ ℬ ℬ f (canonicalCasimir ℬ form hB)) (e ⊗ₜ[k] d) =
      form (fStar e) d := by
  rw [completedPair2_tmul_of_mem hm _ he hd, completedMapLeft_apply,
    finsum_eq_single _ j fun r hr ↦ by
      rw [isShiftSupported_canonicalCasimir hm r (-j - m) (by omega), map_zero]]
  let g : ℬ j →ₗ[k] k :=
    { toFun := fun u ↦ form (gradedProj ℬ (-i - m) (f u.val)).val e
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
  have hval : pair2Entry ℬ form (-i - m) (-j - m)
      (((gradedProj ℬ (-i - m) ∘ₗ f ∘ₗ (ℬ j).subtype).rTensor (ℬ (-j - m)))
        (canonicalCasimir ℬ form hB j (-j - m))) (e ⊗ₜ[k] d) =
      TensorProduct.lift ((LinearMap.mul k k).compl₁₂ g (form.flip d ∘ₗ (ℬ (-j - m)).subtype))
        (canonicalCasimir ℬ form hB j (-j - m)) := by
    induction canonicalCasimir ℬ form hB j (-j - m) using TensorProduct.inductionOn with
    | tmul u v =>
      simp only [LinearMap.rTensor_tmul, LinearMap.comp_apply, Submodule.coe_subtype,
        pair2Entry_tmul, lift.tmul, LinearMap.compl₁₂_apply, LinearMap.mul_apply']; rfl
    | add _ _ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂]
  rw [hval, casimir_contract hB hm g hd]
  change form (gradedProj ℬ (-i - m) (f d)).val e = form (fStar e) d
  rw [form_gradedProj_left_of_mem_loc hm _ he, hadj, hB.1.1.eq]

/-- First Casimir-coproduct identity (L1776): `(L_b \hat⊗ id)(Ω) = -(Δ(b) + \hatτ(Δ(b)))`. -/
theorem completedMapLeft_mulLeft_canonicalCasimir (b : B) :
    completedMapLeft ℬ ℬ ℬ (LinearMap.mulLeft k b) (canonicalCasimir ℬ form hB) =
      -(dualCompletedCoproduct ℬ form hB b +
        completedFlip k ℬ ℬ (dualCompletedCoproduct ℬ form hB b)) := by
  obtain ⟨m, hm⟩ := hB.2
  have hadj : ∀ u e : B,
      form (LinearMap.mulLeft k b u) e = form u (LinearMap.mulLeft k b e) :=
    hB.1.form_mul_left_eq b
  refine eq_of_completedPair2_eq hB.1.2.1 hB.2 fun i j {e d} he hd ↦ ?_
  rw [completedPair2_completedMapLeft_canonicalCasimir hB hm hadj he hd,
    ← completedPair2Linear_apply hB.2, map_neg, map_add, LinearMap.neg_apply, LinearMap.add_apply,
    completedPair2Linear_apply, completedPair2Linear_apply, completedPair2_dualCompletedCoproduct,
    completedPair2_tmul_of_mem hm _ he hd]
  have hfl : pair2Entry ℬ form (-i - m) (-j - m)
      (completedFlip k ℬ ℬ (dualCompletedCoproduct ℬ form hB b) (-i - m) (-j - m)) (e ⊗ₜ[k] d) =
      pair2Entry ℬ form (-j - m) (-i - m) (dualCompletedCoproduct ℬ form hB b (-j - m) (-i - m))
        (d ⊗ₜ[k] e) := by
    rw [completedFlip_apply]
    induction dualCompletedCoproduct ℬ form hB b (-j - m) (-i - m) using TensorProduct.inductionOn
      <;> simp_all [mul_comm]
  rw [hfl, ← completedPair2_tmul_of_mem hm _ hd he, completedPair2_dualCompletedCoproduct]
  simp only [LinearMap.mulLeft_apply]
  rw [hB.1.2.2 b e d, map_add]

/-- Second Casimir-coproduct identity (L1776): `(id \hat⊗ L_b)(Ω) = -(Δ(b) + \hatτ(Δ(b)))`. -/
theorem completedMapRight_mulLeft_canonicalCasimir (b : B) :
    completedMapRight ℬ ℬ ℬ (LinearMap.mulLeft k b) (canonicalCasimir ℬ form hB) =
      -(dualCompletedCoproduct ℬ form hB b +
        completedFlip k ℬ ℬ (dualCompletedCoproduct ℬ form hB b)) := by
  apply (completedFlip k ℬ ℬ).injective
  rw [completedFlip_completedMapRight, isSymmCompletedTensor_canonicalCasimir,
    completedMapLeft_mulLeft_canonicalCasimir, map_neg, map_add, completedFlip_completedFlip,
    add_comm]

/-- Third Casimir-coproduct identity (L1777): `(id \hat⊗ R_b)(Ω) = Δ(b)`. -/
theorem completedMapRight_mulRight_canonicalCasimir (b : B) :
    completedMapRight ℬ ℬ ℬ (LinearMap.mulRight k b) (canonicalCasimir ℬ form hB) =
      dualCompletedCoproduct ℬ form hB b := by
  obtain ⟨m, hm⟩ := hB.2
  have h1 : completedMapLeft ℬ ℬ ℬ (LinearMap.mulRight k b) (canonicalCasimir ℬ form hB) =
      completedFlip k ℬ ℬ (dualCompletedCoproduct ℬ form hB b) := by
    have hadj : ∀ u e : B, form (LinearMap.mulRight k b u) e =
        form u ((-(LinearMap.mulLeft k b + LinearMap.mulRight k b)) e) := fun u e ↦ by
      simpa only [LinearMap.mulRight_apply, LinearMap.neg_apply, LinearMap.add_apply,
        LinearMap.mulLeft_apply, map_neg] using hB.1.2.2 u b e
    refine eq_of_completedPair2_eq hB.1.2.1 hB.2 fun i j {e d} he hd ↦ ?_
    rw [completedPair2_completedMapLeft_canonicalCasimir hB hm hadj he hd,
      completedPair2_tmul_of_mem hm _ he hd]
    have hfl : pair2Entry ℬ form (-i - m) (-j - m)
        (completedFlip k ℬ ℬ (dualCompletedCoproduct ℬ form hB b) (-i - m) (-j - m))
          (e ⊗ₜ[k] d) =
        pair2Entry ℬ form (-j - m) (-i - m) (dualCompletedCoproduct ℬ form hB b (-j - m) (-i - m))
          (d ⊗ₜ[k] e) := by
      rw [completedFlip_apply]
      induction dualCompletedCoproduct ℬ form hB b (-j - m) (-i - m) using
        TensorProduct.inductionOn <;> simp_all [mul_comm]
    rw [hfl, ← completedPair2_tmul_of_mem hm _ hd he, completedPair2_dualCompletedCoproduct]
    simp only [LinearMap.neg_apply, LinearMap.add_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, map_neg]
    rw [hB.1.1.eq (b * e + e * b) d, ← hB.1.2.2 d b e, hB.1.form_mul_left_eq d b e]
  apply (completedFlip k ℬ ℬ).injective
  rw [completedFlip_completedMapRight, isSymmCompletedTensor_canonicalCasimir, h1]

/-- Fourth Casimir-coproduct identity (L1778): `(R_b \hat⊗ id)(Ω) = \hatτ(Δ(b))`. -/
theorem completedMapLeft_mulRight_canonicalCasimir (b : B) :
    completedMapLeft ℬ ℬ ℬ (LinearMap.mulRight k b) (canonicalCasimir ℬ form hB) =
      completedFlip k ℬ ℬ (dualCompletedCoproduct ℬ form hB b) := by
  apply (completedFlip k ℬ ℬ).injective
  rw [completedFlip_completedMapLeft, isSymmCompletedTensor_canonicalCasimir,
    completedMapRight_mulRight_canonicalCasimir, completedFlip_completedFlip]
end CasimirIdentities
end Papers.arxiv_2507_00492
