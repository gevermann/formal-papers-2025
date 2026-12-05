module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Te'eni, Yaron Oz, Eliahu Cohen,
   "One-Query Quantum Algorithms for the Index-$q$ Hidden Subgroup Problem", arXiv:2510.10538,
   https://arxiv.org/abs/2510.10538. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.Quantum.ValueQuery
public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.Fourier
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.GroupTheory.Index

import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Quantum Fourier Transform, Shift-to-Phase Trick, and Shor–Kitaev Algorithm

Formalization of Section 2 (including Sections 2.1 and 2.2) and the unitary shift-oracle
representation of Section 5.1 from Amit Te'eni, Yaron Oz, and Eliahu Cohen,
*One-Query Quantum Algorithms for the Index-$q$ Hidden Subgroup Problem* (`arXiv:2510.10538`).

## Main definitions

* `Papers.arxiv_2510_10538.shiftOp`: regular representation `a · |g⟩ = |a + g⟩` (Eq. 1),
  reusing `Cslib.Quantum.addStep`.
* `Papers.arxiv_2510_10538.charState`, `Papers.arxiv_2510_10538.charBasis`: character basis
  `|δ̂_χ⟩` (Eq. 3) and orthonormal basis of `EuclideanSpace ℂ G`.
* `Papers.arxiv_2510_10538.qftEquiv`: the quantum Fourier transform `F : ℂG ≃ₗᵢ[ℂ] ℂĜ` (Eq. 5–6).
* `Papers.arxiv_2510_10538.phaseOp`: diagonal phase action `D_a |χ⟩ = χ(a) |χ⟩` (Eq. 7).
* `Papers.arxiv_2510_10538.shiftOracle`, `Papers.arxiv_2510_10538.phaseOracle`: shift and phase
  oracles (Eq. 8–9).
* `Papers.arxiv_2510_10538.HidesSubgroup`, `Papers.arxiv_2510_10538.annihilator`,
  `Papers.arxiv_2510_10538.addCharKer`: subgroup hiding (Eq. 13), annihilator `H^⊥`, and
  character kernel `ker ρ`.
* `Papers.arxiv_2510_10538.skAfterInvQFT`, `Papers.arxiv_2510_10538.skAfterOracle`,
  `Papers.arxiv_2510_10538.skCosetState`: states of the Shor–Kitaev algorithm (Section 2.2).

## Main results

* `Papers.arxiv_2510_10538.shiftOp_charState`: `a · |δ̂_χ⟩ = χ(a) |δ̂_χ⟩` (Eq. 4).
* `Papers.arxiv_2510_10538.qftEquiv_shiftOp`: shift-to-phase identity `F(a · ψ) = D_a F ψ`
  (Eq. 7).
* `Papers.arxiv_2510_10538.shiftOracle_prodState_charState`: general abelian phase kickback
  (Eq. 12).
* `Papers.arxiv_2510_10538.annihilatorAddEquivQuotient`,
  `Papers.arxiv_2510_10538.natCard_annihilator`: `H^⊥ ≃+ (G ⧸ H)^` and `|H^⊥| = [G : H]`.
* `Papers.arxiv_2510_10538.qftEquiv_skCosetState_of_mem`,
  `Papers.arxiv_2510_10538.measureProb_skAfterQFT`: Shor–Kitaev post-QFT state (Eq. 14 with
  exact coset relative phase `ρ(a)`) and uniform measurement distribution on `H^⊥`.
* `Papers.arxiv_2510_10538.skAfterQFT_not_globalPhase_counterexample`: witness showing the
  coset shift in Shor–Kitaev Step 4 produces a relative phase rather than a global phase.
-/

public section

namespace Papers.arxiv_2510_10538

open Cslib.Quantum Finset
open scoped BigOperators ComplexConjugate

section QFT

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The regular representation shift operator `a · |g⟩ = |a + g⟩` on `ℂG` (Eq. 1), defined
directly via `Cslib.Quantum.addStep`. -/
noncomputable def shiftOp (a : G) : EuclideanSpace ℂ G ≃ₗᵢ[ℂ] EuclideanSpace ℂ G :=
  Cslib.Quantum.addStep a

/-- Coordinate action of `shiftOp`: `(shiftOp a ψ)_g = ψ_{g - a}`. -/
theorem shiftOp_apply (a : G) (ψ : EuclideanSpace ℂ G) (g : G) :
    (shiftOp a ψ).ofLp g = ψ.ofLp (g - a) := by
  exact addStep_apply a ψ g

/-- Action of `shiftOp` on computational basis states: `a · |g⟩ = |a + g⟩` (Eq. 1). -/
theorem shiftOp_ket [DecidableEq G] (a g : G) :
    shiftOp a (ket g) = ket (a + g) := by
  rw [shiftOp, addStep_ket, add_comm]

/-- Shifting by `0` is the identity operator. -/
theorem shiftOp_zero (ψ : EuclideanSpace ℂ G) :
    shiftOp (0 : G) ψ = ψ := by
  ext g
  simp [shiftOp_apply]

/-- Composition law of the regular representation: `(a + b) · ψ = a · (b · ψ)`. -/
theorem shiftOp_add (a b : G) (ψ : EuclideanSpace ℂ G) :
    shiftOp (a + b) ψ = shiftOp a (shiftOp b ψ) := by
  ext g
  simp [shiftOp_apply, sub_add_eq_sub_sub]

/-- The normalized character basis state `|δ̂_χ⟩ = |G|^{-1/2} ∑_{g ∈ G} χ*(g) |g⟩` (Eq. 3). -/
noncomputable def charState (χ : AddChar G ℂ) : EuclideanSpace ℂ G :=
  WithLp.toLp 2 fun g : G ↦
    (((Real.sqrt (Fintype.card G))⁻¹ : ℝ) : ℂ) * starRingEnd ℂ (χ g)

/-- Amplitude of `charState χ` at basis element `g`. -/
theorem charState_apply (χ : AddChar G ℂ) (g : G) :
    (charState χ).ofLp g = (((Real.sqrt (Fintype.card G))⁻¹ : ℝ) : ℂ) * starRingEnd ℂ (χ g) := by
  rfl

/-- Expansion of `charState χ` in the computational basis (Eq. 3). -/
theorem charState_eq_sum [DecidableEq G] (χ : AddChar G ℂ) :
    charState χ =
      (((Real.sqrt (Fintype.card G))⁻¹ : ℝ) : ℂ) • ∑ g : G, starRingEnd ℂ (χ g) • ket g := by
  ext g
  simp [charState_apply, WithLp.ofLp_sum, Finset.sum_apply, ket_apply]

/-- `charState χ` spans the one-dimensional representation `χ`: `a · |δ̂_χ⟩ = χ(a) |δ̂_χ⟩`
(Eq. 4). -/
theorem shiftOp_charState (a : G) (χ : AddChar G ℂ) :
    shiftOp a (charState χ) = χ a • charState χ := by
  ext g
  simp only [shiftOp_apply, charState_apply, PiLp.smul_apply, smul_eq_mul]
  rw [sub_eq_add_neg, χ.map_add_eq_mul, map_mul, ← AddChar.map_neg_eq_conj χ (-a), neg_neg]
  ring

/-- Inner product of character basis states: `⟨δ̂_{χ₁} | δ̂_{χ₂}⟩ = δ_{χ₁, χ₂}`. -/
theorem inner_charState (χ₁ χ₂ : AddChar G ℂ) :
    inner ℂ (charState χ₁) (charState χ₂) = if χ₁ = χ₂ then 1 else 0 := by
  have hcard_ne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have hterm : ∀ g : G,
      (charState χ₂).ofLp g * (star (charState χ₁).ofLp) g =
        (Fintype.card G : ℂ)⁻¹ * (χ₁ - χ₂) g := by
    intro g
    simp only [Pi.star_apply, charState_apply, Complex.star_def, map_mul, Complex.conj_ofReal,
      RingHomCompTriple.comp_apply, RingHom.id_apply, AddChar.sub_apply]
    rw [mul_mul_mul_comm, sqrt_inv_mul_sqrt_inv, AddChar.map_neg_eq_conj, mul_comm (χ₁ g)]
  rw [Finset.sum_congr rfl fun g _ ↦ hterm g, ← Finset.mul_sum, AddChar.sum_eq_ite]
  by_cases h : χ₁ = χ₂
  · subst h
    simp [hcard_ne]
  · have hne : χ₁ - χ₂ ≠ 0 := sub_ne_zero.mpr h
    simp [h, hne]

/-- The character states `{|δ̂_χ⟩}_{χ ∈ Ĝ}` form an orthonormal family in `ℂG`. -/
theorem orthonormal_charState : Orthonormal ℂ (charState (G := G)) := by
  rw [orthonormal_iff_ite]
  intro χ₁ χ₂
  exact inner_charState χ₁ χ₂

/-- Every character basis state `|δ̂_χ⟩` is a unit vector. -/
theorem norm_charState (χ : AddChar G ℂ) : ‖charState χ‖ = 1 :=
  orthonormal_charState.1 χ

/-- Overlap `⟨δ̂_χ | g⟩ = χ(g) / √|G|` (Eq. 5). -/
theorem inner_charState_ket [DecidableEq G] (χ : AddChar G ℂ) (g : G) :
    inner ℂ (charState χ) (ket g) =
      (((Real.sqrt (Fintype.card G))⁻¹ : ℝ) : ℂ) * χ g := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp only [ket_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Pi.star_apply, charState_apply, Complex.star_def, map_mul, Complex.conj_ofReal,
    RingHomCompTriple.comp_apply, RingHom.id_apply]

end QFT

/-- The orthonormal character basis `{|δ̂_χ⟩}_{χ ∈ Ĝ}` of `ℂG` (Section 2, Eq. 2–3). -/
noncomputable def charBasis (G : Type*) [AddCommGroup G] [Fintype G] :
    OrthonormalBasis (AddChar G ℂ) ℂ (EuclideanSpace ℂ G) :=
  OrthonormalBasis.mkOfOrthogonalEqBot orthonormal_charState <| by
    have hcard : Fintype.card (AddChar G ℂ) = Module.finrank ℂ (EuclideanSpace ℂ G) := by
      rw [AddChar.card_eq, finrank_euclideanSpace]
    have htop : Submodule.span ℂ (Set.range (charState (G := G))) = ⊤ :=
      (orthonormal_charState.linearIndependent.span_eq_top_of_card_eq_finrank hcard)
    rw [htop, Submodule.top_orthogonal_eq_bot]

/-- The quantum Fourier transform `F : ℂG ≃ₗᵢ[ℂ] ℂĜ` (Eq. 5–6), sending computational basis
vectors to their coordinates in the character basis. -/
noncomputable def qftEquiv (G : Type*) [AddCommGroup G] [Fintype G] :
    EuclideanSpace ℂ G ≃ₗᵢ[ℂ] EuclideanSpace ℂ (AddChar G ℂ) :=
  (charBasis G).repr

section QFTProperties

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Evaluation of the character basis at `χ` is `charState χ`. -/
theorem charBasis_apply (χ : AddChar G ℂ) : charBasis G χ = charState χ := by
  simp [charBasis]

/-- Coordinate formula for `qftEquiv`: `(F ψ)_χ = |G|^{-1/2} ∑_{g ∈ G} χ(g) ψ_g` (Eq. 5–6). -/
theorem qftEquiv_apply (ψ : EuclideanSpace ℂ G) (χ : AddChar G ℂ) :
    (qftEquiv G ψ).ofLp χ =
      (((Real.sqrt (Fintype.card G))⁻¹ : ℝ) : ℂ) * ∑ g : G, χ g * ψ.ofLp g := by
  rw [qftEquiv, OrthonormalBasis.repr_apply_apply, charBasis_apply,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  simp only [Pi.star_apply, charState_apply, Complex.star_def, map_mul, Complex.conj_ofReal,
    RingHomCompTriple.comp_apply, RingHom.id_apply]
  ring

/-- Action of `qftEquiv` on a computational basis state:
`F |g⟩ = |G|^{-1/2} ∑_{χ ∈ Ĝ} χ(g) |χ⟩` (Eq. 6). -/
theorem qftEquiv_ket [DecidableEq G] (g : G) :
    qftEquiv G (ket g) =
      (((Real.sqrt (Fintype.card G))⁻¹ : ℝ) : ℂ) • ∑ χ : AddChar G ℂ, χ g • ket χ := by
  ext χ
  rw [qftEquiv_apply]
  simp [ket_apply, WithLp.ofLp_sum, Finset.sum_apply]

/-- Action of the inverse QFT `F†` on a character computational basis state:
`F† |χ⟩ = |δ̂_χ⟩` (Eq. 10). -/
theorem qftEquiv_symm_ket (χ : AddChar G ℂ) :
    (qftEquiv G).symm (ket χ) = charState χ := by
  rw [qftEquiv, ket, ← charBasis_apply]
  exact (charBasis G).repr_symm_single χ

/-- Coordinate formula for the inverse QFT `F†`:
`(F† φ)_g = |G|^{-1/2} ∑_{χ ∈ Ĝ} χ*(g) φ_χ`. -/
theorem qftEquiv_symm_apply (φ : EuclideanSpace ℂ (AddChar G ℂ)) (g : G) :
    ((qftEquiv G).symm φ).ofLp g =
      (((Real.sqrt (Fintype.card G))⁻¹ : ℝ) : ℂ) *
        ∑ χ : AddChar G ℂ, starRingEnd ℂ (χ g) * φ.ofLp χ := by
  have hφ : φ = ∑ χ : AddChar G ℂ, φ.ofLp χ • ket χ := (sum_smul_ket φ).symm
  conv_lhs => rw [hφ]
  rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun χ _ ↦ ?_
  rw [map_smul, qftEquiv_symm_ket, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, charState_apply]
  ring

/-- The diagonal phase action `D_a |χ⟩ = χ(a) |χ⟩` on `ℂĜ` (Eq. 7). -/
noncomputable def phaseOp (a : G) :
    EuclideanSpace ℂ (AddChar G ℂ) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (AddChar G ℂ) where
  toFun φ := WithLp.toLp 2 fun χ ↦ χ a * φ.ofLp χ
  invFun φ := WithLp.toLp 2 fun χ ↦ starRingEnd ℂ (χ a) * φ.ofLp χ
  map_add' φ₁ φ₂ := by ext χ; simp [mul_add]
  map_smul' c φ := by ext χ; simp [mul_left_comm]
  left_inv φ := by
    ext χ
    change starRingEnd ℂ (χ a) * (χ a * φ.ofLp χ) = φ.ofLp χ
    rw [← mul_assoc, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, neg_add_cancel,
      AddChar.map_zero_eq_one, one_mul]
  right_inv φ := by
    ext χ
    change χ a * (starRingEnd ℂ (χ a) * φ.ofLp χ) = φ.ofLp χ
    rw [← mul_assoc, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, add_neg_cancel,
      AddChar.map_zero_eq_one, one_mul]
  norm_map' φ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    change ‖χ a * φ.ofLp χ‖ ^ 2 = ‖φ.ofLp χ‖ ^ 2
    rw [norm_mul, AddChar.norm_apply, one_mul]

/-- Coordinate formula for `phaseOp`. -/
theorem phaseOp_apply (a : G) (φ : EuclideanSpace ℂ (AddChar G ℂ)) (χ : AddChar G ℂ) :
    (phaseOp a φ).ofLp χ = χ a * φ.ofLp χ := by
  rfl

/-- Action of `phaseOp` on computational basis states: `D_a |χ⟩ = χ(a) |χ⟩`. -/
theorem phaseOp_ket (a : G) (χ : AddChar G ℂ) :
    phaseOp a (ket χ) = χ a • ket χ := by
  ext ρ
  simp only [phaseOp_apply, PiLp.smul_apply, smul_eq_mul, ket_apply]
  split_ifs with h
  · subst h; simp
  · simp

/-- **Shift-to-phase property of the QFT** (Eq. 7):
`F(a · ψ) = D_a (F ψ)` for all `a ∈ G` and `ψ ∈ ℂG`. -/
theorem qftEquiv_shiftOp (a : G) (ψ : EuclideanSpace ℂ G) :
    qftEquiv G (shiftOp a ψ) = phaseOp a (qftEquiv G ψ) := by
  ext χ
  rw [qftEquiv_apply, phaseOp_apply, qftEquiv_apply]
  have hsum : ∑ g : G, χ g * (shiftOp a ψ).ofLp g = χ a * ∑ h : G, χ h * ψ.ofLp h := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.subRight a) _ _ fun g ↦ ?_
    simp only [Equiv.subRight_apply, shiftOp_apply]
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul, ← mul_assoc, mul_left_comm (χ a) (χ g),
      ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one, mul_one]
  rw [hsum]
  ring

/-- Equivalent inverse form of shift-to-phase on character states (Eq. 11):
`a · (F† |χ⟩) = F† (D_a |χ⟩) = χ(a) F† |χ⟩`. -/
theorem shiftOp_qftEquiv_symm_ket (a : G) (χ : AddChar G ℂ) :
    shiftOp a ((qftEquiv G).symm (ket χ)) = (qftEquiv G).symm (phaseOp a (ket χ)) ∧
      (qftEquiv G).symm (phaseOp a (ket χ)) = χ a • (qftEquiv G).symm (ket χ) := by
  constructor
  · apply (qftEquiv G).injective
    rw [qftEquiv_shiftOp, LinearIsometryEquiv.apply_symm_apply,
      LinearIsometryEquiv.apply_symm_apply]
  · rw [phaseOp_ket, map_smul]

/-- Bridge to `Cslib.Quantum.qft`: for `G = ZMod N`, under `AddChar.zmodAddEquiv`, the matrix
entries of `qftEquiv (ZMod N)` coincide with `Cslib.Quantum.qft N`. -/
theorem qftEquiv_zmod_eq_cslib_qft (N : ℕ) [NeZero N] (j k : ZMod N) :
    (qftEquiv (ZMod N) (ket k)).ofLp (AddChar.zmodAddEquiv j) =
      (Cslib.Quantum.qft N : Matrix (ZMod N) (ZMod N) ℂ) j k := by
  rw [qftEquiv_apply, Cslib.Quantum.qft_apply]
  simp only [ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    ZMod.card]
  have h1 : (AddChar.zmodAddEquiv j) k = ((AddChar.zmod N j k : Circle) : ℂ) := rfl
  have hjk : (j * k : ZMod N) = ((j.val * k.val : ℤ) : ZMod N) := by simp
  have hj : j = ((j.val : ℤ) : ZMod N) := by simp
  have hk : k = ((k.val : ℤ) : ZMod N) := by simp
  have hval : (AddChar.zmodAddEquiv j) k = ZMod.stdAddChar (j * k) := by
    rw [h1, ZMod.stdAddChar_apply]
    conv_lhs => rw [hj, hk, AddChar.zmod_intCast]
    rw [hjk, ZMod.toCircle_intCast, Circle.coe_exp]
    push_cast
    congr 1
    ring
  rw [hval]

end QFTProperties

section ShiftToPhaseTrick

variable {S G : Type*} [Fintype S] [AddCommGroup G] [Fintype G]

/-- The shift oracle `U_f^{shift} |x⟩ ⊗ |g⟩ = |x⟩ ⊗ |f(x) + g⟩` on `ℂ(S × G)` (Eq. 8). -/
noncomputable def shiftOracle (f : S → G) :
    EuclideanSpace ℂ (S × G) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (S × G) where
  toFun Ψ := WithLp.toLp 2 fun p ↦ Ψ.ofLp (p.1, p.2 - f p.1)
  invFun Ψ := WithLp.toLp 2 fun p ↦ Ψ.ofLp (p.1, p.2 + f p.1)
  map_add' _ _ := by ext p; rfl
  map_smul' _ _ := by ext p; rfl
  left_inv Ψ := by ext ⟨x, g⟩; simp
  right_inv Ψ := by ext ⟨x, g⟩; simp
  norm_map' Ψ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    let e : S × G ≃ S × G :=
      { toFun := fun p ↦ (p.1, p.2 - f p.1)
        invFun := fun p ↦ (p.1, p.2 + f p.1)
        left_inv := fun ⟨x, g⟩ ↦ by simp
        right_inv := fun ⟨x, g⟩ ↦ by simp }
    exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

/-- Coordinate formula for `shiftOracle`. -/
theorem shiftOracle_apply (f : S → G) (Ψ : EuclideanSpace ℂ (S × G)) (x : S) (g : G) :
    (shiftOracle f Ψ).ofLp (x, g) = Ψ.ofLp (x, g - f x) := by
  rfl

/-- Action of `shiftOracle` on product basis states:
`U_f^{shift} (|x⟩ ⊗ |g⟩) = |x⟩ ⊗ |f(x) + g⟩` (Eq. 8). -/
theorem shiftOracle_prodState_ket [DecidableEq S] [DecidableEq G] (f : S → G) (x : S) (g : G) :
    shiftOracle f (prodState (ket x) (ket g)) = prodState (ket x) (ket (f x + g)) := by
  ext ⟨x', g'⟩
  simp only [shiftOracle_apply, prodState_apply, ket_apply]
  by_cases hx : x' = x
  · subst hx
    have hiff : g' - f x' = g ↔ g' = f x' + g := by
      rw [sub_eq_iff_eq_add, add_comm]
    simp [hiff]
  · simp [hx]

/-- Zhandry's unitary representation property (Section 5.1): `U_0^{shift} = I`. -/
theorem shiftOracle_zero (Ψ : EuclideanSpace ℂ (S × G)) :
    shiftOracle (0 : S → G) Ψ = Ψ := by
  ext ⟨x, g⟩
  simp [shiftOracle_apply]

/-- Zhandry's unitary representation property (Section 5.1):
`U_{f₁ + f₂}^{shift} = U_{f₁}^{shift} ∘ U_{f₂}^{shift}`. -/
theorem shiftOracle_add (f₁ f₂ : S → G) (Ψ : EuclideanSpace ℂ (S × G)) :
    shiftOracle (f₁ + f₂) Ψ = shiftOracle f₁ (shiftOracle f₂ Ψ) := by
  ext ⟨x, g⟩
  simp [shiftOracle_apply, sub_add_eq_sub_sub]

/-- The phase oracle `U_f^{phase} |x⟩ = χ(f(x)) |x⟩` on `ℂS` (Eq. 9). -/
noncomputable def phaseOracle (f : S → G) (χ : AddChar G ℂ) :
    EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S where
  toFun ψ := WithLp.toLp 2 fun x ↦ χ (f x) * ψ.ofLp x
  invFun ψ := WithLp.toLp 2 fun x ↦ starRingEnd ℂ (χ (f x)) * ψ.ofLp x
  map_add' _ _ := by ext x; simp [mul_add]
  map_smul' _ _ := by ext x; simp [mul_left_comm]
  left_inv ψ := by
    ext x
    change starRingEnd ℂ (χ (f x)) * (χ (f x) * ψ.ofLp x) = ψ.ofLp x
    rw [← mul_assoc, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, neg_add_cancel,
      AddChar.map_zero_eq_one, one_mul]
  right_inv ψ := by
    ext x
    change χ (f x) * (starRingEnd ℂ (χ (f x)) * ψ.ofLp x) = ψ.ofLp x
    rw [← mul_assoc, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, add_neg_cancel,
      AddChar.map_zero_eq_one, one_mul]
  norm_map' ψ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    change ‖χ (f x) * ψ.ofLp x‖ ^ 2 = ‖ψ.ofLp x‖ ^ 2
    rw [norm_mul, AddChar.norm_apply, one_mul]

/-- Coordinate formula for `phaseOracle`. -/
theorem phaseOracle_apply (f : S → G) (χ : AddChar G ℂ)
    (ψ : EuclideanSpace ℂ S) (x : S) :
    (phaseOracle f χ ψ).ofLp x = χ (f x) * ψ.ofLp x := by
  rfl

/-- Action of `phaseOracle` on computational basis states:
`U_f^{phase} |x⟩ = χ(f(x)) |x⟩` (Eq. 9). -/
theorem phaseOracle_ket [DecidableEq S] (f : S → G) (χ : AddChar G ℂ) (x : S) :
    phaseOracle f χ (ket x) = χ (f x) • ket x := by
  ext y
  simp only [phaseOracle_apply, PiLp.smul_apply, smul_eq_mul, ket_apply]
  split_ifs with h
  · subst h; simp
  · simp

/-- **General abelian shift-to-phase trick** (Section 2.1, Eq. 12):
applying `U_f^{shift}` with target register in the inverse-QFT character state `|δ̂_χ⟩ = F† |χ⟩`
implements `U_f^{phase}` on the first register while leaving `|δ̂_χ⟩` unchanged. -/
theorem shiftOracle_prodState_charState (f : S → G) (χ : AddChar G ℂ)
    (ψ : EuclideanSpace ℂ S) :
    shiftOracle f (prodState ψ (charState χ)) =
      prodState (phaseOracle f χ ψ) (charState χ) := by
  ext ⟨x, g⟩
  simp only [shiftOracle_apply, prodState_apply, phaseOracle_apply, charState_apply]
  rw [sub_eq_add_neg, χ.map_add_eq_mul, map_mul,
    ← AddChar.map_neg_eq_conj χ (-f x), neg_neg]
  ring

/-- Basis-vector form of the general abelian shift-to-phase trick (Eq. 12):
`U_f^{shift} (|x⟩ ⊗ F† |χ⟩) = χ(f(x)) (|x⟩ ⊗ F† |χ⟩)`. -/
theorem shiftOracle_ket_qftEquiv_symm_ket [DecidableEq S] (f : S → G)
    (χ : AddChar G ℂ) (x : S) :
    shiftOracle f (prodState (ket x) ((qftEquiv G).symm (ket χ))) =
      χ (f x) • prodState (ket x) ((qftEquiv G).symm (ket χ)) := by
  rw [qftEquiv_symm_ket, shiftOracle_prodState_charState, phaseOracle_ket, prodState_smul_left]

end ShiftToPhaseTrick

section HiddenSubgroupAlgebra

variable {G X : Type*} [AddCommGroup G]

/-- A function `f : G → X` **hides** a subgroup `H ≤ G` (Section 2.2, Eq. 13 `\label{triangle}`)
if it factors as `f = ι ∘ π` for an injective map `ι : G ⧸ H → X`, where `π : G → G ⧸ H` is the
canonical quotient projection. -/
def HidesSubgroup (f : G → X) (H : AddSubgroup G) : Prop :=
  ∃ ι : G ⧸ H → X, Function.Injective ι ∧ ∀ g : G, f g = ι (QuotientAddGroup.mk g)

/-- Factoring characterization of `HidesSubgroup f H` (Eq. 13). -/
theorem hidesSubgroup_factor_iff (f : G → X) (H : AddSubgroup G) :
    HidesSubgroup f H ↔
      ∃ ι : G ⧸ H → X, Function.Injective ι ∧ ∀ g : G, f g = ι (QuotientAddGroup.mk g) := by
  rfl

/-- Equivalence between `HidesSubgroup f H` and separating cosets of `H`. -/
theorem hidesSubgroup_iff (f : G → X) (H : AddSubgroup G) :
    HidesSubgroup f H ↔ ∀ g₁ g₂ : G, f g₁ = f g₂ ↔ g₁ - g₂ ∈ H := by
  constructor
  · rintro ⟨ι, hι, hf⟩ g₁ g₂
    rw [hf g₁, hf g₂, hι.eq_iff, QuotientAddGroup.eq, neg_add_eq_sub, ← H.neg_mem_iff, neg_sub]
  · intro h
    refine ⟨Quotient.lift f fun g₁ g₂ hrel ↦ ?_, ?_, fun g ↦ rfl⟩
    · have hsub : g₁ - g₂ ∈ H := by
        have hmem : -g₁ + g₂ ∈ H := (QuotientAddGroup.leftRel_apply).mp hrel
        have := H.neg_mem hmem
        simpa [sub_eq_add_neg, add_comm] using this
      exact (h g₁ g₂).mpr hsub
    · intro c₁ c₂ hEq
      refine Quotient.inductionOn₂ c₁ c₂ (fun g₁ g₂ heq ↦ ?_) hEq
      have hsub : g₁ - g₂ ∈ H := (h g₁ g₂).mp heq
      rw [QuotientAddGroup.eq]
      have := H.neg_mem hsub
      simpa [sub_eq_add_neg, add_comm] using this

/-- If `f` hides `H`, then `f` is invariant under translation by elements of `H`. -/
theorem HidesSubgroup.map_add_mem {f : G → X} {H : AddSubgroup G} (hf : HidesSubgroup f H)
    (g : G) {h : G} (hh : h ∈ H) : f (g + h) = f g := by
  rw [(hidesSubgroup_iff f H).mp hf]
  simpa using hh

/-- The kernel subgroup `ker ρ = {g ∈ G | ρ(g) = 1}` of an additive character `ρ : AddChar G ℂ`. -/
def addCharKer (ρ : AddChar G ℂ) : AddSubgroup G :=
  AddMonoidHom.ker ρ.toAddMonoidHom

/-- Membership in `addCharKer ρ`. -/
theorem mem_addCharKer_iff (ρ : AddChar G ℂ) (g : G) :
    g ∈ addCharKer ρ ↔ ρ g = 1 := by
  change Additive.ofMul (ρ g) = 0 ↔ ρ g = 1
  rfl

/-- The kernel of the trivial character is the whole group `G`. -/
theorem addCharKer_zero : addCharKer (0 : AddChar G ℂ) = ⊤ := by
  ext g
  simp [mem_addCharKer_iff]

/-- The inverse character `-ρ` (i.e. `ρ⁻¹ = ρ*`) has the same kernel as `ρ`. -/
theorem addCharKer_neg (ρ : AddChar G ℂ) : addCharKer (-ρ) = addCharKer ρ := by
  ext g
  simp only [mem_addCharKer_iff, AddChar.neg_apply', inv_eq_one]

/-- A character is injective if and only if its kernel is trivial. -/
theorem addCharKer_eq_bot_iff (ρ : AddChar G ℂ) :
    addCharKer ρ = ⊥ ↔ Function.Injective ρ := by
  rw [AddChar.injective_iff, AddSubgroup.eq_bot_iff_forall]
  simp [mem_addCharKer_iff]

/-- The annihilator subgroup `H^⊥ = {ρ ∈ Ĝ | ∀ h ∈ H, ρ(h) = 1}` of `H ≤ G` (Section 2.2). -/
def annihilator (H : AddSubgroup G) : AddSubgroup (AddChar G ℂ) where
  carrier := {ρ | ∀ h ∈ H, ρ h = 1}
  zero_mem' _ _ := rfl
  add_mem' {ρ₁ ρ₂} h₁ h₂ h hh := by
    simp [h₁ h hh, h₂ h hh]
  neg_mem' {ρ} hρ h hh := by
    change (-ρ) h = 1
    rw [AddChar.neg_apply', hρ h hh, inv_one]

/-- Membership in the annihilator subgroup `H^⊥`. -/
theorem mem_annihilator_iff (H : AddSubgroup G) (ρ : AddChar G ℂ) :
    ρ ∈ annihilator H ↔ ∀ h ∈ H, ρ h = 1 := by
  rfl

/-- `ρ ∈ H^⊥` if and only if `H ≤ ker ρ`. -/
theorem mem_annihilator_iff_le_ker (H : AddSubgroup G) (ρ : AddChar G ℂ) :
    ρ ∈ annihilator H ↔ H ≤ addCharKer ρ := by
  simp [mem_annihilator_iff, IsConcreteLE.le_iff, mem_addCharKer_iff]

/-- Canonical isomorphism `H^⊥ ≃+ (G ⧸ H)^` (Section 4, line 397): a character of `G` vanishes on
`H` if and only if it factors through the quotient projection `G → G ⧸ H`. -/
def annihilatorAddEquivQuotient (H : AddSubgroup G) :
    annihilator H ≃+ AddChar (G ⧸ H) ℂ where
  toFun ρ :=
    { toFun := Quotient.lift ρ.1 fun g₁ g₂ hrel ↦ by
        have hmem : -g₁ + g₂ ∈ H := (QuotientAddGroup.leftRel_apply).mp hrel
        have h1 : ρ.1 (-g₁ + g₂) = 1 := ρ.2 _ hmem
        rw [AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv] at h1
        exact (inv_mul_eq_one₀ (ρ.1.val_isUnit g₁).ne_zero).mp h1
      map_zero_eq_one' := ρ.1.map_zero_eq_one
      map_add_eq_mul' := fun c₁ c₂ ↦
        Quotient.inductionOn₂ c₁ c₂ fun g₁ g₂ ↦ ρ.1.map_add_eq_mul g₁ g₂ }
  invFun ψ :=
    ⟨ψ.compAddMonoidHom (QuotientAddGroup.mk' H), fun h hh ↦ by
      have h0 : (QuotientAddGroup.mk h : G ⧸ H) = 0 := (QuotientAddGroup.eq_zero_iff h).mpr hh
      change ψ (QuotientAddGroup.mk h) = 1
      rw [h0, ψ.map_zero_eq_one]⟩
  left_inv ρ := by ext g; rfl
  right_inv ψ := by
    ext c
    exact Quotient.inductionOn c fun g ↦ rfl
  map_add' ρ₁ ρ₂ := by
    ext c
    exact Quotient.inductionOn c fun g ↦ rfl

/-- Evaluation of `annihilatorAddEquivQuotient` on a coset `g + H`. -/
theorem annihilatorAddEquivQuotient_apply_mk (H : AddSubgroup G) (ρ : annihilator H) (g : G) :
    annihilatorAddEquivQuotient H ρ (QuotientAddGroup.mk g) = ρ.1 g := by
  rfl

/-- Evaluation of the inverse of `annihilatorAddEquivQuotient`. -/
theorem annihilatorAddEquivQuotient_symm_apply (H : AddSubgroup G) (ψ : AddChar (G ⧸ H) ℂ)
    (g : G) :
    ((annihilatorAddEquivQuotient H).symm ψ).1 g = ψ (QuotientAddGroup.mk g) := by
  rfl

/-- A character `ρ ∈ H^⊥` has `ker ρ = H` if and only if its induced character on `G ⧸ H` is
injective (faithful). -/
theorem addCharKer_eq_iff_injective_quotient (H : AddSubgroup G) (ρ : annihilator H) :
    addCharKer ρ.1 = H ↔ Function.Injective (annihilatorAddEquivQuotient H ρ) := by
  rw [← addCharKer_eq_bot_iff, AddSubgroup.eq_bot_iff_forall]
  constructor
  · intro hker c hc
    refine Quotient.inductionOn c (fun g hg ↦ ?_) hc
    rw [mem_addCharKer_iff, annihilatorAddEquivQuotient_apply_mk] at hg
    have hgH : g ∈ H := by rwa [← hker, mem_addCharKer_iff]
    exact (QuotientAddGroup.eq_zero_iff g).mpr hgH
  · intro hinj
    apply le_antisymm
    · intro g hg
      rw [mem_addCharKer_iff] at hg
      have h0 : (QuotientAddGroup.mk g : G ⧸ H) = 0 :=
        hinj (QuotientAddGroup.mk g) <| by
          rw [mem_addCharKer_iff, annihilatorAddEquivQuotient_apply_mk]
          exact hg
      exact (QuotientAddGroup.eq_zero_iff g).mp h0
    · exact (mem_annihilator_iff_le_ker H ρ.1).mp ρ.2

/-- Cardinality of the annihilator subgroup: `|H^⊥| = [G : H]` (Section 2.2 & Section 4). -/
theorem natCard_annihilator [Finite G] (H : AddSubgroup G) :
    Nat.card (annihilator H) = H.index := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have h1 : Nat.card (annihilator H) = Nat.card (AddChar (G ⧸ H) ℂ) :=
    Nat.card_congr (annihilatorAddEquivQuotient H).toEquiv
  rw [h1, Nat.card_eq_fintype_card, AddChar.card_eq, ← Nat.card_eq_fintype_card, AddSubgroup.index]

end HiddenSubgroupAlgebra

section ShorKitaev

/-- Conditional first-register state of a bipartite state `Ψ ∈ ℂ(G × X)` upon measuring outcome
`y ∈ X` on the second register. -/
noncomputable def condStateSnd {G X : Type*} (y : X) :
    EuclideanSpace ℂ (G × X) →ₗ[ℂ] EuclideanSpace ℂ G where
  toFun Ψ := WithLp.toLp 2 fun g ↦ Ψ.ofLp (g, y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Coordinate formula for `condStateSnd`. -/
theorem condStateSnd_apply {G X : Type*} (y : X) (Ψ : EuclideanSpace ℂ (G × X)) (g : G) :
    (condStateSnd y Ψ).ofLp g = Ψ.ofLp (g, y) := by
  rfl

variable {G X : Type*} [AddCommGroup G]

/-- The uniform coset superposition `|ψ̃₃(a)⟩ = |H|^{-1/2} ∑_{h ∈ H} |a + h⟩` produced after
measuring the second register in Step 3 of Shor–Kitaev (Section 2.2). -/
noncomputable def skCosetState (H : AddSubgroup G) (a : G) : EuclideanSpace ℂ G :=
  WithLp.toLp 2 fun g ↦ by
    classical
    exact if g - a ∈ H then (((Real.sqrt (Nat.card H))⁻¹ : ℝ) : ℂ) else 0

/-- Coordinate formula for `skCosetState` on elements of `a + H`. -/
theorem skCosetState_apply_of_mem {H : AddSubgroup G} {a g : G} (hg : g - a ∈ H) :
    (skCosetState H a).ofLp g = (((Real.sqrt (Nat.card H))⁻¹ : ℝ) : ℂ) := by
  classical
  change (if g - a ∈ H then _ else 0) = _
  simp [hg]

/-- Coordinate formula for `skCosetState` outside `a + H`. -/
theorem skCosetState_apply_of_notMem {H : AddSubgroup G} {a g : G} (hg : g - a ∉ H) :
    (skCosetState H a).ofLp g = 0 := by
  classical
  change (if g - a ∈ H then _ else 0) = 0
  simp [hg]

variable [Fintype G]

/-- `skCosetState H a` is the shift by `a` of the subgroup state `skCosetState H 0`
(Section 2.2, Step 3). -/
theorem skCosetState_eq_shiftOp (H : AddSubgroup G) (a : G) :
    skCosetState H a = shiftOp a (skCosetState H 0) := by
  ext g
  rw [shiftOp_apply]
  by_cases hg : g - a ∈ H
  · rw [skCosetState_apply_of_mem hg, skCosetState_apply_of_mem (by simpa using hg)]
  · rw [skCosetState_apply_of_notMem hg, skCosetState_apply_of_notMem (by simpa using hg)]

/-- `skCosetState H a` is a unit vector. -/
theorem norm_skCosetState (H : AddSubgroup G) (a : G) :
    ‖skCosetState H a‖ = 1 := by
  classical
  have hHpos : 0 < Nat.card H := Nat.card_pos
  have hsq : ‖skCosetState H a‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hcard : #{g : G | g - a ∈ H} = Nat.card H := by
      have h1 : #{g : G | g - a ∈ H} = #{h : G | h ∈ H} :=
        Finset.card_equiv (Equiv.subRight a) fun g ↦ by simp
      rw [h1, Nat.card_eq_fintype_card]
      exact (Fintype.card_subtype _).symm
    have hsum : ∑ g : G, ‖(skCosetState H a).ofLp g‖ ^ 2 =
        ∑ g ∈ Finset.univ.filter (fun g : G ↦ g - a ∈ H), (Nat.card H : ℝ)⁻¹ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      by_cases hg : g - a ∈ H
      · rw [skCosetState_apply_of_mem hg, ite_eq_left hg, Complex.norm_real, Real.norm_eq_abs,
          sq_abs, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      · rw [skCosetState_apply_of_notMem hg, ite_eq_right hg, norm_zero, zero_pow two_ne_zero]
    rw [hsum, Finset.sum_const, nsmul_eq_mul, hcard]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hHpos.ne')
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (skCosetState H a)])

/-- Step 1 state of the Shor–Kitaev algorithm: `|ψ̃₁⟩ = |δ̂_{χ₀}⟩ ⊗ |0⟩`. -/
noncomputable def skAfterInvQFT [AddCommGroup X] [DecidableEq X] : EuclideanSpace ℂ (G × X) :=
  prodState (charState 0) (ket 0)

/-- Step 2 state of the Shor–Kitaev algorithm: `|ψ̃₂⟩ = U_f^{shift} (|δ̂_{χ₀}⟩ ⊗ |0⟩)`. -/
noncomputable def skAfterOracle [AddCommGroup X] [Fintype X] [DecidableEq X] (f : G → X) :
    EuclideanSpace ℂ (G × X) :=
  shiftOracle f skAfterInvQFT

/-- Step 3 of Shor–Kitaev: when `f` hides `H`, measuring outcome `y = f a` in the second register
leaves the first register in `[G : H]^{-1/2} |ψ̃₃(a)⟩`. -/
theorem condStateSnd_skAfterOracle [AddCommGroup X] [Fintype X] [DecidableEq X] {f : G → X}
    {H : AddSubgroup G} (hf : HidesSubgroup f H) (a : G) :
    condStateSnd (f a) (skAfterOracle f) =
      (((Real.sqrt H.index)⁻¹ : ℝ) : ℂ) • skCosetState H a := by
  have hlag : Fintype.card G = H.index * Nat.card H := by
    rw [← Nat.card_eq_fintype_card, mul_comm, AddSubgroup.card_mul_index]
  ext g
  simp only [condStateSnd_apply, skAfterOracle, shiftOracle_apply, skAfterInvQFT,
    prodState_apply, charState_apply, ket_apply, PiLp.smul_apply, smul_eq_mul,
    AddChar.zero_apply, map_one, mul_one]
  have hiff : f a - f g = 0 ↔ g - a ∈ H := by
    rw [sub_eq_zero, eq_comm, (hidesSubgroup_iff f H).mp hf]
  by_cases hg : g - a ∈ H
  · have hfag : f a - f g = 0 := hiff.mpr hg
    rw [ite_eq_left hfag, mul_one, skCosetState_apply_of_mem hg, ← Complex.ofReal_mul, ← mul_inv,
      ← Real.sqrt_mul (Nat.cast_nonneg _), ← Nat.cast_mul, ← hlag]
  · have hfag : f a - f g ≠ 0 := fun h0 ↦ hg (hiff.mp h0)
    rw [ite_eq_right hfag, mul_zero, skCosetState_apply_of_notMem hg, mul_zero]

/-- Probability of measuring `f a` in the second register of `skAfterOracle f` is `1 / [G : H]`. -/
theorem norm_sq_condStateSnd_skAfterOracle [AddCommGroup X] [Fintype X] [DecidableEq X]
    {f : G → X} {H : AddSubgroup G} (hf : HidesSubgroup f H) (a : G) :
    ‖condStateSnd (f a) (skAfterOracle f)‖ ^ 2 = (H.index : ℝ)⁻¹ := by
  rw [condStateSnd_skAfterOracle hf a, norm_smul, norm_skCosetState, mul_one,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

private theorem sum_char_mul_skCosetState_zero (H : AddSubgroup G) [Fintype H]
    (ρ : AddChar G ℂ) :
    ∑ g : G, ρ g * (skCosetState H 0).ofLp g =
      (((Real.sqrt (Nat.card H))⁻¹ : ℝ) : ℂ) * ∑ h : H, (ρ.compAddMonoidHom H.subtype) h := by
  classical
  have h1 : ∑ g : G, ρ g * (skCosetState H 0).ofLp g =
      ∑ g ∈ Finset.univ.filter (· ∈ H),
        ρ g * (((Real.sqrt (Nat.card H))⁻¹ : ℝ) : ℂ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    by_cases hg : g ∈ H
    · rw [skCosetState_apply_of_mem (by simpa using hg), ite_eq_left hg]
    · rw [skCosetState_apply_of_notMem (by simpa using hg), ite_eq_right hg, mul_zero]
  rw [h1, ← Finset.sum_mul, mul_comm]
  congr 1
  refine Finset.sum_bij (fun g hg ↦ (⟨g, (Finset.mem_filter.mp hg).2⟩ : H))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun h _ ↦ ⟨h.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩, rfl⟩)
    (fun _ _ ↦ rfl)

/-- **Step 4 of Shor–Kitaev (Eq. 14 with exact coset relative phase `ρ(a)`)**:
on `ρ ∈ H^⊥`, `(F |ψ̃₃(a)⟩)_ρ = |H^⊥|^{-1/2} ρ(a)`. -/
theorem qftEquiv_skCosetState_of_mem {H : AddSubgroup G} (a : G) {ρ : AddChar G ℂ}
    (hρ : ρ ∈ annihilator H) :
    (qftEquiv G (skCosetState H a)).ofLp ρ =
      (((Real.sqrt H.index)⁻¹ : ℝ) : ℂ) * ρ a := by
  classical
  have hHpos : (0 : ℝ) < Nat.card H := Nat.cast_pos.mpr Nat.card_pos
  have hlag : Fintype.card G = H.index * Nat.card H := by
    rw [← Nat.card_eq_fintype_card, mul_comm, AddSubgroup.card_mul_index]
  rw [skCosetState_eq_shiftOp, qftEquiv_shiftOp, phaseOp_apply, qftEquiv_apply,
    sum_char_mul_skCosetState_zero, AddChar.sum_eq_ite]
  have h0 : ρ.compAddMonoidHom H.subtype = 0 := by
    ext h
    exact hρ h.1 h.2
  rw [ite_eq_left h0]
  have hcardH : (Fintype.card H : ℂ) = (Nat.card H : ℂ) := by
    rw [Nat.card_eq_fintype_card]
  rw [hcardH]
  have hcoef :
      (((Real.sqrt (Fintype.card G))⁻¹ : ℝ) : ℂ) *
        ((((Real.sqrt (Nat.card H))⁻¹ : ℝ) : ℂ) * (Nat.card H : ℂ)) =
        (((Real.sqrt H.index)⁻¹ : ℝ) : ℂ) := by
    have hreal : (Real.sqrt (Fintype.card G))⁻¹ * ((Real.sqrt (Nat.card H))⁻¹ * (Nat.card H)) =
        (Real.sqrt H.index)⁻¹ := by
      rw [hlag, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), mul_inv]
      have hsq : (Real.sqrt (Nat.card H))⁻¹ * (Real.sqrt (Nat.card H))⁻¹ * (Nat.card H) = 1 := by
        rw [← mul_inv, Real.mul_self_sqrt hHpos.le, inv_mul_cancel₀ hHpos.ne']
      calc (Real.sqrt H.index)⁻¹ * (Real.sqrt (Nat.card H))⁻¹ *
            ((Real.sqrt (Nat.card H))⁻¹ * (Nat.card H))
          = (Real.sqrt H.index)⁻¹ *
              ((Real.sqrt (Nat.card H))⁻¹ * (Real.sqrt (Nat.card H))⁻¹ * (Nat.card H)) := by
            ring
        _ = (Real.sqrt H.index)⁻¹ := by rw [hsq, mul_one]
    exact_mod_cast hreal
  calc ρ a * ((((Real.sqrt (Fintype.card G))⁻¹ : ℝ) : ℂ) *
          ((((Real.sqrt (Nat.card H))⁻¹ : ℝ) : ℂ) * (Nat.card H : ℂ)))
      = (((Real.sqrt (Fintype.card G))⁻¹ : ℝ) : ℂ) *
          ((((Real.sqrt (Nat.card H))⁻¹ : ℝ) : ℂ) * (Nat.card H : ℂ)) * ρ a := by ring
    _ = (((Real.sqrt H.index)⁻¹ : ℝ) : ℂ) * ρ a := by rw [hcoef]

/-- **Step 4 of Shor–Kitaev (Eq. 14)**: on `ρ ∉ H^⊥`, `(F |ψ̃₃(a)⟩)_ρ = 0`. -/
theorem qftEquiv_skCosetState_of_notMem {H : AddSubgroup G} (a : G) {ρ : AddChar G ℂ}
    (hρ : ρ ∉ annihilator H) :
    (qftEquiv G (skCosetState H a)).ofLp ρ = 0 := by
  classical
  rw [skCosetState_eq_shiftOp, qftEquiv_shiftOp, phaseOp_apply, qftEquiv_apply,
    sum_char_mul_skCosetState_zero, AddChar.sum_eq_ite]
  have hne : ρ.compAddMonoidHom H.subtype ≠ 0 := by
    intro h0
    apply hρ
    intro h hh
    exact DFunLike.congr_fun h0 ⟨h, hh⟩
  rw [ite_eq_right hne, mul_zero, mul_zero, mul_zero]

/-- **Witness for Shor–Kitaev Step 4 (Section 2.2, line 259)**: the coset shift `a · |ψ̃₃(0)⟩`
introduces a relative phase `D_a`, not a global phase, when `a ∉ H` and `H ≠ G`. Concretely, for
`G = ZMod 2`, `H = ⊥`, and `a = 1`, `F |ψ̃₃(1)⟩` is not a scalar multiple of `F |ψ̃₃(0)⟩`. -/
theorem skAfterQFT_not_globalPhase_counterexample :
    ∀ c : ℂ, qftEquiv (ZMod 2) (skCosetState ⊥ 1) ≠ c • qftEquiv (ZMod 2) (skCosetState ⊥ 0) := by
  intro c hc
  have h0 := congrArg (fun ψ : EuclideanSpace ℂ (AddChar (ZMod 2) ℂ) ↦ ψ.ofLp 0) hc
  have h1 := congrArg (fun ψ : EuclideanSpace ℂ (AddChar (ZMod 2) ℂ) ↦
    ψ.ofLp ZMod.stdAddChar) hc
  have hmem0 : (0 : AddChar (ZMod 2) ℂ) ∈ annihilator (⊥ : AddSubgroup (ZMod 2)) :=
    (annihilator _).zero_mem
  have hmem1 : ZMod.stdAddChar ∈ annihilator (⊥ : AddSubgroup (ZMod 2)) := by
    intro h hh
    rw [AddSubgroup.mem_bot.mp hh, AddChar.map_zero_eq_one]
  simp only [PiLp.smul_apply, smul_eq_mul, qftEquiv_skCosetState_of_mem _ hmem0,
    qftEquiv_skCosetState_of_mem _ hmem1] at h0 h1
  have hidx : (⊥ : AddSubgroup (ZMod 2)).index = 2 := by
    rw [AddSubgroup.index_bot, Nat.card_eq_fintype_card, ZMod.card]
  have hsqrt : (((Real.sqrt (⊥ : AddSubgroup (ZMod 2)).index)⁻¹ : ℝ) : ℂ) ≠ 0 := by
    rw [hidx]
    exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne')
  have hc1 : c = 1 := by
    simp only [AddChar.zero_apply, mul_one] at h0
    exact (mul_left_cancel₀ hsqrt (by simpa [mul_comm] using h0.symm)).symm
  subst hc1
  simp only [AddChar.map_zero_eq_one, mul_one, one_mul] at h1
  have hstd1 : ZMod.stdAddChar (1 : ZMod 2) = 1 := mul_left_cancel₀ hsqrt (by simpa using h1)
  have hne : (1 : ZMod 2) ≠ 0 := by decide
  exact hne (ZMod.injective_stdAddChar (hstd1.trans ZMod.stdAddChar.map_zero_eq_one.symm))

/-- **Step 5 of Shor–Kitaev**: on `ρ ∈ H^⊥`, the probability of measuring `ρ` is `1 / [G : H]`. -/
theorem measureProb_skAfterQFT_singleton_of_mem {H : AddSubgroup G} (a : G) {ρ : AddChar G ℂ}
    (hρ : ρ ∈ annihilator H) :
    measureProb (qftEquiv G (skCosetState H a)) {ρ} = (H.index : ℝ)⁻¹ := by
  rw [measureProb, Finset.sum_singleton, qftEquiv_skCosetState_of_mem a hρ, norm_mul,
    AddChar.norm_apply, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]

/-- **Step 5 of Shor–Kitaev**: on `ρ ∉ H^⊥`, the probability of measuring `ρ` is `0`. -/
theorem measureProb_skAfterQFT_singleton_of_notMem {H : AddSubgroup G} (a : G) {ρ : AddChar G ℂ}
    (hρ : ρ ∉ annihilator H) :
    measureProb (qftEquiv G (skCosetState H a)) {ρ} = 0 := by
  rw [measureProb, Finset.sum_singleton, qftEquiv_skCosetState_of_notMem a hρ, norm_zero,
    zero_pow two_ne_zero]

/-- Exact probability that one Shor–Kitaev sample lands in a subset `S ⊆ Ĝ`:
`|S ∩ H^⊥| / [G : H]`. -/
theorem measureProb_skAfterQFT (H : AddSubgroup G) (a : G) (S : Finset (AddChar G ℂ)) :
    measureProb (qftEquiv G (skCosetState H a)) S =
      (Nat.card {ρ : AddChar G ℂ // ρ ∈ S ∧ ρ ∈ annihilator H} : ℝ) / (H.index : ℝ) := by
  classical
  have hcard : Nat.card {ρ : AddChar G ℂ // ρ ∈ S ∧ ρ ∈ annihilator H} =
      #(S.filter (· ∈ annihilator H)) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext ρ
    simp
  rw [hcard, measureProb, div_eq_mul_inv, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  by_cases hρ : ρ ∈ annihilator H
  · have h := measureProb_skAfterQFT_singleton_of_mem a hρ
    simp only [measureProb, Finset.sum_singleton] at h
    rw [h, ite_eq_left hρ]
  · have h := measureProb_skAfterQFT_singleton_of_notMem a hρ
    simp only [measureProb, Finset.sum_singleton] at h
    rw [h, ite_eq_right hρ]

/-- Marginal measurement probability of `ρ ∈ H^⊥` in Shor–Kitaev (summing over all second-register
outcomes `y ∈ X`) equals `1 / [G : H]`. -/
theorem skMarginalProb_of_mem [AddCommGroup X] [Fintype X] [DecidableEq X] {f : G → X}
    {H : AddSubgroup G} (hf : HidesSubgroup f H) {ρ : AddChar G ℂ} (hρ : ρ ∈ annihilator H) :
    ∑ y : X, ‖(qftEquiv G (condStateSnd y (skAfterOracle f))).ofLp ρ‖ ^ 2 = (H.index : ℝ)⁻¹ := by
  classical
  obtain ⟨ι, hι, hfeq⟩ := hf
  have hzero : ∀ y : X, y ∉ Set.range ι →
      condStateSnd y (skAfterOracle f) = 0 := by
    intro y hy
    ext g
    simp only [condStateSnd_apply, skAfterOracle, shiftOracle_apply, skAfterInvQFT,
      prodState_apply, ket_apply, WithLp.ofLp_zero, Pi.zero_apply]
    have hne : y - f g ≠ 0 := by
      intro h0
      have hyfg : y = f g := sub_eq_zero.mp h0
      exact hy ⟨QuotientAddGroup.mk g, (hfeq g).symm.trans hyfg.symm⟩
    rw [ite_eq_right hne, mul_zero]
  have hdirect :
      ∑ y : X, ‖(qftEquiv G (condStateSnd y (skAfterOracle f))).ofLp ρ‖ ^ 2 =
        ∑ c : G ⧸ H, ‖(qftEquiv G (condStateSnd (ι c) (skAfterOracle f))).ofLp ρ‖ ^ 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image ι))]
    · exact Finset.sum_image fun c₁ _ c₂ _ h ↦ hι h
    · intro y _ hy
      have hy' : y ∉ Set.range ι := by
        rintro ⟨c, rfl⟩
        exact hy (Finset.mem_image_of_mem ι (Finset.mem_univ c))
      simp [hzero y hy']
  rw [hdirect]
  have hterm : ∀ c : G ⧸ H,
      ‖(qftEquiv G (condStateSnd (ι c) (skAfterOracle f))).ofLp ρ‖ ^ 2 =
        (H.index : ℝ)⁻¹ * (H.index : ℝ)⁻¹ := by
    intro c
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective c
    rw [← hfeq a, condStateSnd_skAfterOracle ⟨ι, hι, hfeq⟩ a, map_smul, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have h1 := measureProb_skAfterQFT_singleton_of_mem a hρ
    simp only [measureProb, Finset.sum_singleton] at h1
    rw [h1]
  rw [Finset.sum_congr rfl fun c _ ↦ hterm c, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card (G ⧸ H) : ℝ) = (H.index : ℝ) := by
    rw [← Nat.card_eq_fintype_card, AddSubgroup.index]
  have hidx_ne : (H.index : ℝ) ≠ 0 := by
    rw [← hcard]
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hcard, ← mul_assoc, mul_inv_cancel₀ hidx_ne, one_mul]

/-- Marginal measurement probability of `ρ ∉ H^⊥` in Shor–Kitaev is `0`. -/
theorem skMarginalProb_of_notMem [AddCommGroup X] [Fintype X] [DecidableEq X] {f : G → X}
    {H : AddSubgroup G} (hf : HidesSubgroup f H) {ρ : AddChar G ℂ} (hρ : ρ ∉ annihilator H) :
    ∑ y : X, ‖(qftEquiv G (condStateSnd y (skAfterOracle f))).ofLp ρ‖ ^ 2 = 0 := by
  classical
  obtain ⟨ι, hι, hfeq⟩ := hf
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  by_cases hy : y ∈ Set.range ι
  · obtain ⟨c, rfl⟩ := hy
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective c
    rw [← hfeq a, condStateSnd_skAfterOracle ⟨ι, hι, hfeq⟩ a, map_smul, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul, qftEquiv_skCosetState_of_notMem a hρ, mul_zero, norm_zero,
      zero_pow two_ne_zero]
  · have hzero : condStateSnd y (skAfterOracle f) = 0 := by
      ext g
      simp only [condStateSnd_apply, skAfterOracle, shiftOracle_apply, skAfterInvQFT,
        prodState_apply, ket_apply, WithLp.ofLp_zero, Pi.zero_apply]
      have hne : y - f g ≠ 0 := by
        intro h0
        have hyfg : y = f g := sub_eq_zero.mp h0
        exact hy ⟨QuotientAddGroup.mk g, (hfeq g).symm.trans hyfg.symm⟩
      rw [ite_eq_right hne, mul_zero]
    simp [hzero]

end ShorKitaev

end Papers.arxiv_2510_10538
