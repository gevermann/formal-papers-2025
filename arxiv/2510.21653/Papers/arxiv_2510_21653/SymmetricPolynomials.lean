module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xingyu Cheng, Reese Lance, Nikhil
   Nagabandi, Andrey Smirnov, "Quantum Difference Equations for Grassmannians", arXiv:2510.21653
   (v1), https://arxiv.org/abs/2510.21653. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.FlagVarieties.GrassmannianCell
public import Mathlib.LinearAlgebra.Vandermonde
public import Papers.arxiv_2510_21653.Combinatorics
public import TauCeti.Combinatorics.Young.VerticalStrip
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Div

/-!
# Factorial Schur and Double Grothendieck Polynomials

Polynomial definitions, exact division-free bialternant identities, low-rank examples on
`Gr(2, 4)`, nonequivariant specializations, and the algebraic rook-strip Pieri rule for double
Grothendieck polynomials from Section 2 (`Subsections 2.1` and `2.2`) of Cheng, Lance, Nagabandi,
and Smirnov (`arXiv:2510.21653v1`). All results are proved under standard Lean axioms.

## Main declarations

- **Factorial Schur polynomials**: `cohFallingFact`, `factAlternantMat`,
  `vandermondeDesc`, `factSchurPoly`, `evalFactSchur`, `evalFactSchur_mul_vandermondeDesc`,
  `evalFactSchur_eq_det_div`, `evalFactSchur_one`, `evalFactSchur_zero_eq_diagramSchurPoly`.
- **Example 2.3 (`k = 2, n = 4`)**: `diagTwo`, `evalFactSchur_two_bot`,
  `evalFactSchur_two_oneZero`, `evalFactSchur_two_oneOne`, `evalFactSchur_two_twoZero`,
  `evalFactSchur_two_twoOne`, `evalFactSchur_two_twoTwo`.
- **Double Grothendieck polynomials**: `kFallingFactInv`,
  `kFallingFact`, `grothendieckAlternantMatInv`, `grothendieckAlternantMat`, `vandermondeAsc`,
  `doubleGrothendieckPoly`, `evalDoubleGrothendieckInv`, `evalDoubleGrothendieck`,
  `evalDoubleGrothendieckInv_mul_vandermondeAsc`, `evalDoubleGrothendieck_mul_vandermondeAsc`,
  `evalDoubleGrothendieck_eq_det_div`.
- **Example 2.5 (`k = 2, n = 4`)**: `evalDoubleGrothendieck_two_bot`,
  `evalDoubleGrothendieck_two_oneZero`, `evalDoubleGrothendieck_two_oneOne`,
  `evalDoubleGrothendieck_two_twoZero`, `evalDoubleGrothendieck_two_twoOne`,
  `evalDoubleGrothendieck_two_twoTwo`.
- **Rook strips & Proposition 2.6**: `IsRookStrip`, `rookStrips`,
  `prod_mul_evalDoubleGrothendieckInv_eq_sum_rookStrips`,
  `prod_mul_evalDoubleGrothendieck_eq_sum_rookStrips`.

## Source correspondence

- `maindraft.tex` eq. `(\ref{orderings})`: `IsRookStrip`, `rookStrips`, `r_i = λ_{k - 1 - i} + i`.
- `maindraft.tex` `\label{factschur}` & Example 2.3: `factSchurPoly` to `evalFactSchur_two_twoTwo`.
- `maindraft.tex` `\label{gdetformula}`, Example 2.5 & `Proposition \ref{pierigkprop}`:
  `doubleGrothendieckPoly` through `prod_mul_evalDoubleGrothendieck_eq_sum_rookStrips`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2510_21653

open Finset MvPolynomial

/-! ### Polynomial divisibility by linear factors -/

private noncomputable def inlX (k : ℕ) (i : Fin k) : MvPolynomial (Fin k ⊕ ℕ) ℤ :=
  MvPolynomial.X (Sum.inl i)

private noncomputable def inrX (k : ℕ) (m : ℕ) : MvPolynomial (Fin k ⊕ ℕ) ℤ :=
  MvPolynomial.X (Sum.inr m)

private theorem injective_inlX (k : ℕ) : Function.Injective (inlX k) :=
  fun _ _ h ↦ Sum.inl_injective (MvPolynomial.X_injective h)

private def optionSubtypeNeEquiv {σ : Type*} [DecidableEq σ] (v : σ) :
    Option {x : σ // x ≠ v} ≃ σ where
  toFun
    | none => v
    | some x => x.1
  invFun x := if hx : x = v then none else some ⟨x, hx⟩
  left_inv
    | none => by simp
    | some x => by simp [x.2]
  right_inv x := by by_cases hx : x = v <;> simp [hx]

private theorem sub_X_dvd_of_eval₂_update_eq_zero {σ : Type*} [DecidableEq σ]
    {v₁ v₂ : σ} (hne : v₁ ≠ v₂) (g : MvPolynomial σ ℤ)
    (hg : MvPolynomial.eval₂Hom (Int.castRingHom (MvPolynomial σ ℤ))
      (Function.update MvPolynomial.X v₁ (MvPolynomial.X v₂)) g = 0) :
    MvPolynomial.X v₁ - MvPolynomial.X v₂ ∣ g := by
  let S' := {x : σ // x ≠ v₁}
  let φ : MvPolynomial σ ℤ ≃ₐ[ℤ] Polynomial (MvPolynomial S' ℤ) :=
    (MvPolynomial.renameEquiv ℤ (optionSubtypeNeEquiv v₁).symm).trans
      (MvPolynomial.optionEquivLeft ℤ S')
  have hφ_v₁ : φ (MvPolynomial.X v₁) = Polynomial.X := by
    have hv : (optionSubtypeNeEquiv v₁).symm v₁ = none := by simp [optionSubtypeNeEquiv]
    simp [φ, hv]
  have hφ_ne : ∀ x : σ, (hx : x ≠ v₁) →
      φ (MvPolynomial.X x) = Polynomial.C (MvPolynomial.X ⟨x, hx⟩) := by
    intro x hx
    have hxv : (optionSubtypeNeEquiv v₁).symm x = some ⟨x, hx⟩ := by simp [optionSubtypeNeEquiv, hx]
    simp [φ, hxv]
  let y : MvPolynomial S' ℤ := MvPolynomial.X ⟨v₂, hne.symm⟩
  have hroot : Polynomial.IsRoot (φ g) y := by
    rw [Polynomial.IsRoot]; apply MvPolynomial.rename_injective Subtype.val Subtype.val_injective
    rw [map_zero, ← hg]
    let ψ : MvPolynomial σ ℤ →+* MvPolynomial σ ℤ :=
      (MvPolynomial.rename Subtype.val).toRingHom.comp
        ((Polynomial.evalRingHom y).comp φ.toRingHom)
    have hψ : ψ = MvPolynomial.eval₂Hom (Int.castRingHom (MvPolynomial σ ℤ))
        (Function.update MvPolynomial.X v₁ (MvPolynomial.X v₂)) := by
      refine MvPolynomial.ringHom_ext (fun _ ↦ by simp [ψ, φ]) (fun x ↦ ?_)
      by_cases hx : x = v₁
      · subst hx; simp [ψ, hφ_v₁, y]
      · simp [ψ, hφ_ne x hx, hx]
    exact congrFun (congrArg DFunLike.coe hψ) g
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  refine ⟨φ.symm q, ?_⟩
  have hsub : φ (MvPolynomial.X v₁ - MvPolynomial.X v₂) = Polynomial.X - Polynomial.C y := by
    rw [map_sub, hφ_v₁, hφ_ne v₂ hne.symm]
  exact φ.injective (by rw [map_mul, hsub, hq, φ.apply_symm_apply])

private theorem prod_sub_dvd_of_eval_eq_zero {k : ℕ}
    (S : Finset (Fin k × Fin k)) (hS : ∀ p ∈ S, p.1 < p.2) (P : MvPolynomial (Fin k ⊕ ℕ) ℤ)
    (hP : ∀ p ∈ S, MvPolynomial.eval₂Hom (Int.castRingHom (MvPolynomial (Fin k ⊕ ℕ) ℤ))
      (Function.update MvPolynomial.X (Sum.inl p.1) (MvPolynomial.X (Sum.inl p.2))) P = 0) :
    (∏ p ∈ S, (inlX k p.1 - inlX k p.2)) ∣ P := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hp ih =>
    have hp_lt : p.1 < p.2 := hS p (mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.1 < q.2 := fun q hq ↦ hS q (mem_insert_of_mem hq)
    obtain ⟨g, rfl⟩ := ih hS' (fun q hq ↦ hP q (mem_insert_of_mem hq))
    let evalP : MvPolynomial (Fin k ⊕ ℕ) ℤ →+* MvPolynomial (Fin k ⊕ ℕ) ℤ :=
      MvPolynomial.eval₂Hom (Int.castRingHom (MvPolynomial (Fin k ⊕ ℕ) ℤ))
        (Function.update MvPolynomial.X (Sum.inl p.1) (MvPolynomial.X (Sum.inl p.2)))
    have h0 := hP p (mem_insert_self p S)
    change evalP _ = 0 at h0; rw [map_mul, map_prod] at h0
    have hprod_ne : ∏ q ∈ S, evalP (inlX k q.1 - inlX k q.2) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]; intro q hq
      have hq_lt : q.1 < q.2 := hS' q hq
      have hqp : q ≠ p := fun h ↦ hp (h ▸ hq)
      simp only [evalP, inlX, map_sub, eval₂Hom_X', sub_ne_zero]
      by_cases h1 : q.1 = p.1
      · have h2 : q.2 ≠ p.1 := by intro h2; omega
        simp only [h1, Function.update_self, Function.update_of_ne (Sum.inl_injective.ne h2)]
        exact MvPolynomial.X_injective.ne (Sum.inl_injective.ne fun h ↦ hqp (Prod.ext h1 h.symm))
      · rw [Function.update_of_ne (Sum.inl_injective.ne h1)]
        by_cases h2 : q.2 = p.1
        · simp only [h2, Function.update_self]
          exact MvPolynomial.X_injective.ne (Sum.inl_injective.ne (by omega))
        · rw [Function.update_of_ne (Sum.inl_injective.ne h2)]
          exact MvPolynomial.X_injective.ne (Sum.inl_injective.ne hq_lt.ne)
    obtain ⟨q₀, hq₀⟩ := sub_X_dvd_of_eval₂_update_eq_zero
      (Sum.inl_injective.ne hp_lt.ne : (Sum.inl p.1 : Fin k ⊕ ℕ) ≠ Sum.inl p.2) g
      ((mul_eq_zero.mp h0).resolve_left hprod_ne)
    exact ⟨q₀, by rw [Finset.prod_insert hp, hq₀]; dsimp only [inlX]; ring⟩

private theorem eval_polyQuot_mul {R : Type*} [CommRing R] {k : ℕ}
    (P V D : MvPolynomial (Fin k ⊕ ℕ) ℤ) (hPV : P * V = D) (x : Fin k → R) (u : ℕ → R) :
    MvPolynomial.eval (Sum.elim x u) (MvPolynomial.map (Int.castRingHom R) P) *
      MvPolynomial.eval₂Hom (Int.castRingHom R) (Sum.elim x u) V =
    MvPolynomial.eval₂Hom (Int.castRingHom R) (Sum.elim x u) D := by
  rw [MvPolynomial.eval_map]; change MvPolynomial.eval₂Hom _ _ P * _ = _; rw [← map_mul, hPV]

/-! ### Cohomological falling factorial and factorial Schur polynomials -/

/-- The cohomological falling factorial `(x | u)^b = ∏_{m < b} (x - u_m)`. -/
def cohFallingFact {R : Type*} [CommRing R] (x : R) (u : ℕ → R) (b : ℕ) : R :=
  ∏ m ∈ Finset.range b, (x - u m)

theorem cohFallingFact_def {R : Type*} [CommRing R] (x : R) (u : ℕ → R) (b : ℕ) :
    cohFallingFact x u b = ∏ m ∈ Finset.range b, (x - u m) :=
  (rfl)

@[simp] theorem cohFallingFact_zero {R : Type*} [CommRing R] (x : R) (u : ℕ → R) :
    cohFallingFact x u 0 = 1 := by simp [cohFallingFact]

@[simp] theorem cohFallingFact_succ {R : Type*} [CommRing R] (x : R) (u : ℕ → R) (b : ℕ) :
    cohFallingFact x u (b + 1) = cohFallingFact x u b * (x - u b) := by
  simp [cohFallingFact, Finset.prod_range_succ]

@[simp] theorem cohFallingFact_zero_vars {R : Type*} [CommRing R] (x : R) (b : ℕ) :
    cohFallingFact x (0 : ℕ → R) b = x ^ b := by simp [cohFallingFact]

theorem map_cohFallingFact {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (x : R) (u : ℕ → R) (b : ℕ) :
    f (cohFallingFact x u b) = cohFallingFact (f x) (f ∘ u) b := by simp [cohFallingFact, map_prod]

/-- The `k × k` factorial Schur alternant matrix with `(i, j)` entry
`(x_i | u)^{λ_j + k - 1 - j}`. -/
def factAlternantMat {R : Type*} [CommRing R] (k : ℕ) (x : Fin k → R) (u : ℕ → R)
    (lam : YoungDiagram) : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun i j : Fin k ↦ cohFallingFact (x i) u (lam.rowLen j.val + k - 1 - j.val)

@[simp] theorem factAlternantMat_apply {R : Type*} [CommRing R] (k : ℕ) (x : Fin k → R)
    (u : ℕ → R) (lam : YoungDiagram) (i j : Fin k) :
    factAlternantMat k x u lam i j =
      cohFallingFact (x i) u (lam.rowLen j.val + k - 1 - j.val) :=
  (rfl)

/-- The descending Vandermonde product `∏_{i < j} (x_i - x_j)`. -/
def vandermondeDesc {R : Type*} [CommRing R] (k : ℕ) (x : Fin k → R) : R :=
  ∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ i < j), (x i - x j)

theorem vandermondeDesc_def {R : Type*} [CommRing R] (k : ℕ) (x : Fin k → R) :
    vandermondeDesc k x =
      ∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ i < j), (x i - x j) :=
  (rfl)

theorem map_factAlternantMat_det {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (k : ℕ) (x : Fin k → R) (u : ℕ → R) (lam : YoungDiagram) :
    f (factAlternantMat k x u lam).det = (factAlternantMat k (f ∘ x) (f ∘ u) lam).det := by
  rw [RingHom.map_det]; congr 1; ext i j; simp [factAlternantMat, map_cohFallingFact]

theorem map_vandermondeDesc {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (k : ℕ) (x : Fin k → R) : f (vandermondeDesc k x) = vandermondeDesc k (f ∘ x) := by
  simp [vandermondeDesc, map_prod]

theorem vandermondeDesc_eq_sign_mul_det_vandermonde {R : Type*} [CommRing R]
    (k : ℕ) (x : Fin k → R) :
    vandermondeDesc k x = (-1 : R) ^ (k.choose 2) * (Matrix.vandermonde x).det := by
  rw [Matrix.det_vandermonde, vandermondeDesc]
  have hprod : ∀ i : Fin k,
      (∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ i < j), (x i - x j)) =
        (∏ _j ∈ Finset.Ioi i, (-1 : R)) * ∏ j ∈ Finset.Ioi i, (x j - x i) := by
    intro i
    have hfilt : Finset.univ.filter (fun j : Fin k ↦ i < j) = Finset.Ioi i := by ext j; simp
    rw [hfilt, ← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun j _ ↦ by ring
  simp_rw [hprod, Finset.prod_mul_distrib, Finset.prod_const]
  have hexp : ∑ i : Fin k, (Finset.Ioi i).card = k.choose 2 := by
    have hcard : ∀ i : Fin k, (Finset.Ioi i).card = k - 1 - i.val := fun i ↦ by
      simp [Fin.card_Ioi]
    simp_rw [hcard]; rw [Fin.sum_univ_eq_sum_range (fun i ↦ k - 1 - i) k]
    clear x hprod hcard
    induction k with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ']
      have hsub : ∀ m : ℕ, n + 1 - 1 - (m + 1) = n - 1 - m := fun m ↦ by omega
      simp_rw [hsub]; simp only [Nat.add_sub_cancel, Nat.sub_zero]
      rw [ih, Nat.choose_succ_succ]; simp [Nat.add_comm]
  rw [← hexp, ← Finset.prod_pow_eq_pow_sum]

theorem vandermondeDesc_ne_zero_of_injective {R : Type*} [CommRing R] [IsDomain R]
    {k : ℕ} {x : Fin k → R} (hx : Function.Injective x) : vandermondeDesc k x ≠ 0 := by
  rw [vandermondeDesc_eq_sign_mul_det_vandermonde]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    ((Matrix.det_vandermonde_ne_zero_iff).mpr hx)

private theorem prod_lt_eq_vandermondeDesc {R : Type*} [CommRing R] (k : ℕ) (x : Fin k → R) :
    (∏ p ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun p ↦ p.1 < p.2),
      (x p.1 - x p.2)) = vandermondeDesc k x := by
  rw [vandermondeDesc, Finset.prod_filter]; simp_rw [Finset.prod_filter]
  exact Finset.prod_product' (s := Finset.univ) (t := Finset.univ)
    (f := fun i j : Fin k ↦ if i < j then x i - x j else 1)

private theorem vandermondeDesc_dvd_factAlternant_det (k : ℕ) (lam : YoungDiagram) :
    vandermondeDesc k (inlX k) ∣ (factAlternantMat k (inlX k) (inrX k) lam).det := by
  rw [← prod_lt_eq_vandermondeDesc]
  refine prod_sub_dvd_of_eval_eq_zero _ (fun p hp ↦ (Finset.mem_filter.mp hp).2) _ (fun p hp ↦ ?_)
  rw [map_factAlternantMat_det]
  exact Matrix.det_zero_of_row_eq (Finset.mem_filter.mp hp).2.ne (funext fun j ↦ by
    simp [factAlternantMat, inlX, Function.update_apply])

private noncomputable def factSchurPolyZ (k : ℕ) (lam : YoungDiagram) :
    MvPolynomial (Fin k ⊕ ℕ) ℤ :=
  Classical.choose (vandermondeDesc_dvd_factAlternant_det k lam)

private theorem factSchurPolyZ_mul_vandermondeDesc (k : ℕ) (lam : YoungDiagram) :
    factSchurPolyZ k lam * vandermondeDesc k (inlX k) =
      (factAlternantMat k (inlX k) (inrX k) lam).det := by
  rw [mul_comm]; exact (Classical.choose_spec (vandermondeDesc_dvd_factAlternant_det k lam)).symm

/-- The factorial Schur polynomial `s_λ(x; u)` in `MvPolynomial (Fin k ⊕ ℕ) R`. -/
noncomputable def factSchurPoly (R : Type*) [CommRing R] (k : ℕ) (lam : YoungDiagram) :
    MvPolynomial (Fin k ⊕ ℕ) R :=
  MvPolynomial.map (Int.castRingHom R) (factSchurPolyZ k lam)

/-- Evaluates the factorial Schur polynomial `s_λ(x; u)` at `x : Fin k → R` and `u : ℕ → R`. -/
noncomputable def evalFactSchur {R : Type*} [CommRing R] (k : ℕ) (lam : YoungDiagram)
    (x : Fin k → R) (u : ℕ → R) : R :=
  MvPolynomial.eval (Sum.elim x u) (factSchurPoly R k lam)

/-- **Bialternant identity for factorial Schur polynomials**: holds
unconditionally for all `x : Fin k → R` and `u : ℕ → R` over any commutative ring `R`. -/
theorem evalFactSchur_mul_vandermondeDesc {R : Type*} [CommRing R] (k : ℕ) (lam : YoungDiagram)
    (x : Fin k → R) (u : ℕ → R) :
    evalFactSchur k lam x u * vandermondeDesc k x = (factAlternantMat k x u lam).det := by
  have h := eval_polyQuot_mul (factSchurPolyZ k lam) _ _
    (factSchurPolyZ_mul_vandermondeDesc k lam) x u
  rw [map_vandermondeDesc, map_factAlternantMat_det] at h
  have hx : (⇑(MvPolynomial.eval₂Hom (Int.castRingHom R) (Sum.elim x u)) ∘ inlX k) = x :=
    funext fun i ↦ by simp [inlX]
  have hu : (⇑(MvPolynomial.eval₂Hom (Int.castRingHom R) (Sum.elim x u)) ∘ inrX k) = u :=
    funext fun m ↦ by simp [inrX]
  rwa [hx, hu] at h

/-- Ring-homomorphism compatibility for `evalFactSchur`. -/
theorem map_evalFactSchur {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (k : ℕ) (lam : YoungDiagram) (x : Fin k → R) (u : ℕ → R) :
    f (evalFactSchur k lam x u) = evalFactSchur k lam (f ∘ x) (f ∘ u) := by
  dsimp only [evalFactSchur, factSchurPoly]
  rw [MvPolynomial.eval_map, MvPolynomial.eval_map, MvPolynomial.hom_eval₂,
    Subsingleton.elim (f.comp (Int.castRingHom R)) (Int.castRingHom S),
    show (fun i ↦ f (Sum.elim x u i)) = Sum.elim (f ∘ x) (f ∘ u) from funext fun v ↦ by
      cases v <;> rfl]

/-- Quotient bialternant formula over a field when `x` is injective. -/
theorem evalFactSchur_eq_det_div {K : Type*} [Field K] (k : ℕ) (lam : YoungDiagram)
    {x : Fin k → K} (hx : Function.Injective x) (u : ℕ → K) :
    evalFactSchur k lam x u = (factAlternantMat k x u lam).det / vandermondeDesc k x := by
  rw [eq_div_iff (vandermondeDesc_ne_zero_of_injective hx), evalFactSchur_mul_vandermondeDesc]

/-- For `k = 1`, `s_λ(x₀; u) = (x₀ | u)^{λ₀}`. -/
theorem evalFactSchur_one {R : Type*} [CommRing R] (lam : YoungDiagram)
    (x : Fin 1 → R) (u : ℕ → R) :
    evalFactSchur 1 lam x u = cohFallingFact (x 0) u (lam.rowLen 0) := by
  have h := evalFactSchur_mul_vandermondeDesc 1 lam x u
  have hvan : vandermondeDesc 1 x = 1 := by simp [vandermondeDesc, Fin.eq_zero]
  rw [hvan, mul_one, Matrix.det_fin_one] at h; simpa [factAlternantMat] using h

/-- Nonequivariant specialization (`u = 0`): factorial Schur polynomials specialize to
ordinary Schur polynomials `TauCeti.diagramSchurPoly` when `lam.colLen 0 ≤ k`. -/
theorem evalFactSchur_zero_eq_diagramSchurPoly {R : Type*} [CommRing R]
    (k : ℕ) {lam : YoungDiagram} (hlam : lam.colLen 0 ≤ k) (x : Fin k → R) :
    evalFactSchur k lam x 0 = MvPolynomial.eval x (TauCeti.diagramSchurPoly k R lam) := by
  let xZ : Fin k → MvPolynomial (Fin k) ℤ := MvPolynomial.X
  have hvanZ : vandermondeDesc k xZ =
      TauCeti.alternant (Fin k) ℤ (fun j : Fin k ↦ k - 1 - j.val) := by
    have h1 : (Matrix.vandermonde (xZ ∘ Fin.revPerm)).det = vandermondeDesc k xZ := by
      rw [Matrix.det_vandermonde, vandermondeDesc,
        ← Finset.prod_sigma (f := fun p : Σ _ : Fin k, Fin k ↦
          (xZ ∘ Fin.revPerm) p.2 - (xZ ∘ Fin.revPerm) p.1),
        ← Finset.prod_sigma (f := fun p : Σ _ : Fin k, Fin k ↦ xZ p.1 - xZ p.2)]
      refine Finset.prod_bij
        (fun p _ ↦ (⟨Fin.revPerm p.2, Fin.revPerm p.1⟩ : Σ _ : Fin k, Fin k))
        (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_) (fun q hq ↦ ?_) (fun _ _ ↦ rfl)
      · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, Finset.mem_filter,
          true_and, Fin.revPerm_apply, Fin.lt_def, Fin.val_rev] at hp ⊢
        have := p.1.isLt; have := p.2.isLt; omega
      · exact Sigma.ext (Fin.revPerm.injective (congrArg Sigma.snd h))
          (heq_of_eq (Fin.revPerm.injective (congrArg Sigma.fst h)))
      · refine ⟨⟨Fin.revPerm q.2, Fin.revPerm q.1⟩, ?_, by ext <;> simp⟩
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, Finset.mem_filter,
          true_and, Fin.revPerm_apply, Fin.lt_def, Fin.val_rev] at hq ⊢
        have := q.1.isLt; have := q.2.isLt; omega
    have h2 : Matrix.vandermonde (xZ ∘ Fin.revPerm) =
        (Matrix.vandermonde xZ).submatrix Fin.revPerm id := by ext i j; simp
    have h3 : TauCeti.alternant (Fin k) ℤ (fun j : Fin k ↦ k - 1 - j.val) =
        ((Matrix.vandermonde xZ).submatrix id Fin.revPerm).det := by
      rw [TauCeti.alternant_def]; congr 1; ext i j
      have hj : j.val < k := j.isLt; have hexp : k - 1 - j.val = k - (j.val + 1) := by omega
      simp [Matrix.vandermonde, xZ, Fin.revPerm, hexp]
    rw [← h1, h2, h3, Matrix.det_permute, Matrix.det_permute']
  have hnumZ : (factAlternantMat k xZ 0 lam).det =
      TauCeti.alternant (Fin k) ℤ (fun j : Fin k ↦ lam.betaNumber k j) := by
    rw [TauCeti.alternant_def]; congr 1; ext i j
    have hj : j.val < k := j.isLt
    have hexp : lam.rowLen j.val + k - 1 - j.val = lam.rowLen j.val + (k - 1 - j.val) := by omega
    simp [factAlternantMat, YoungDiagram.betaNumber_def, xZ, hexp]
  have hpoly : evalFactSchur k lam xZ 0 = TauCeti.diagramSchurPoly k ℤ lam := by
    have h1 := evalFactSchur_mul_vandermondeDesc k lam xZ 0
    rw [hvanZ, hnumZ] at h1
    exact mul_right_cancel₀ (TauCeti.alternant_ne_zero_of_injective (TauCeti.injective_staircase k))
      (h1.trans (TauCeti.diagramSchurPoly_mul_alternant (R := ℤ) k lam hlam).symm)
  have hev := congrArg (MvPolynomial.eval₂Hom (Int.castRingHom R) x) hpoly
  have hcomp : (MvPolynomial.eval₂Hom (Int.castRingHom R) x).comp
      (MvPolynomial.eval₂Hom (Int.castRingHom (MvPolynomial (Fin k) ℤ))
        (Sum.elim xZ (0 : ℕ → MvPolynomial (Fin k) ℤ))) =
      MvPolynomial.eval₂Hom (Int.castRingHom R) (Sum.elim x (0 : ℕ → R)) :=
    MvPolynomial.ringHom_ext (fun _ ↦ by simp) (fun v ↦ by cases v <;> simp [xZ])
  have hev_lhs : MvPolynomial.eval₂Hom (Int.castRingHom R) x (evalFactSchur k lam xZ 0) =
      evalFactSchur k lam x 0 := by
    dsimp only [evalFactSchur, factSchurPoly]; rw [MvPolynomial.eval_map, MvPolynomial.eval_map]
    exact congrFun (congrArg DFunLike.coe hcomp) (factSchurPolyZ k lam)
  rw [← hev_lhs, hev, ← TauCeti.map_diagramSchurPoly (Int.castRingHom R), MvPolynomial.eval_map]
  rfl

/-! ### Example 2.3: Factorial Schur polynomials for `k = 2, n = 4` -/

/-- Two-row Young diagram `(a, b)` for `b ≤ a`. -/
def diagTwo (a b : ℕ) (hab : b ≤ a) : YoungDiagram :=
  YoungDiagram.ofRowLensFin ![a, b] (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)

private theorem rowLen_diagTwo_zero (a b : ℕ) (hab : b ≤ a) : (diagTwo a b hab).rowLen 0 = a := by
  simpa [diagTwo] using YoungDiagram.rowLen_ofRowLensFin ![a, b] _ ⟨0, by omega⟩

private theorem rowLen_diagTwo_one (a b : ℕ) (hab : b ≤ a) : (diagTwo a b hab).rowLen 1 = b := by
  simpa [diagTwo] using YoungDiagram.rowLen_ofRowLensFin ![a, b] _ ⟨1, by omega⟩

private theorem vandermondeDesc_two {R : Type*} [CommRing R] (x : Fin 2 → R) :
    vandermondeDesc 2 x = x 0 - x 1 := by
  rw [vandermondeDesc_eq_sign_mul_det_vandermonde, Matrix.det_vandermonde, Fin.prod_univ_two]
  have hIoi0 : Finset.Ioi (0 : Fin 2) = {1} := by ext j; fin_cases j <;> simp
  have hIoi1 : Finset.Ioi (1 : Fin 2) = ∅ := by ext j; fin_cases j <;> simp
  simp only [Nat.choose_self, pow_one, hIoi0, hIoi1, Finset.prod_singleton, Finset.prod_empty,
    mul_one]; ring

private theorem evalFactSchur_two_of_poly {R : Type*} [CommRing R] (lam : YoungDiagram)
    (P : MvPolynomial (Fin 2 ⊕ ℕ) ℤ)
    (hP : P * (inlX 2 0 - inlX 2 1) = (factAlternantMat 2 (inlX 2) (inrX 2) lam).det)
    (x : Fin 2 → R) (u : ℕ → R) :
    evalFactSchur 2 lam x u = MvPolynomial.eval₂ (Int.castRingHom R) (Sum.elim x u) P := by
  have hZ : factSchurPolyZ 2 lam = P :=
    mul_right_cancel₀ (vandermondeDesc_ne_zero_of_injective (injective_inlX 2))
      ((factSchurPolyZ_mul_vandermondeDesc 2 lam).trans
        (by rw [vandermondeDesc_two]; exact hP.symm))
  simp [evalFactSchur, factSchurPoly, hZ, MvPolynomial.eval_map]

local notation "X₀" => inlX 2 0
local notation "X₁" => inlX 2 1
local notation "U₀" => inrX 2 0
local notation "U₁" => inrX 2 1
local notation "U₂" => inrX 2 2

/-- Example 2.3 (1): `s_{(0,0)}(x; u) = 1`. -/
theorem evalFactSchur_two_bot {R : Type*} [CommRing R] (x : Fin 2 → R) (u : ℕ → R) :
    evalFactSchur 2 ⊥ x u = 1 := by
  simpa using evalFactSchur_two_of_poly ⊥ 1 (by simp [factAlternantMat, Matrix.det_fin_two]) x u

/-- Example 2.3 (2): `s_{(1,0)}(x; u) = (x_0 - u_0) + (x_1 - u_1)`. -/
theorem evalFactSchur_two_oneZero {R : Type*} [CommRing R] (x : Fin 2 → R) (u : ℕ → R) :
    evalFactSchur 2 (diagTwo 1 0 (by omega)) x u = (x 0 - u 0) + (x 1 - u 1) := by
  simpa [inlX, inrX] using evalFactSchur_two_of_poly (diagTwo 1 0 (by omega))
    ((X₀ - U₀) + (X₁ - U₁)) (by simp [factAlternantMat, Matrix.det_fin_two,
      rowLen_diagTwo_zero, rowLen_diagTwo_one]; ring) x u

/-- Example 2.3 (3): `s_{(1,1)}(x; u) = (x_0 - u_0)(x_1 - u_0)`. -/
theorem evalFactSchur_two_oneOne {R : Type*} [CommRing R] (x : Fin 2 → R) (u : ℕ → R) :
    evalFactSchur 2 (diagTwo 1 1 le_rfl) x u = (x 0 - u 0) * (x 1 - u 0) := by
  simpa [inlX, inrX] using evalFactSchur_two_of_poly (diagTwo 1 1 le_rfl)
    ((X₀ - U₀) * (X₁ - U₀)) (by simp [factAlternantMat, Matrix.det_fin_two,
      rowLen_diagTwo_zero, rowLen_diagTwo_one]; ring) x u

/-- Example 2.3 (4):
`s_{(2,0)}(x; u) = (x_0 - u_0)(x_0 - u_1) + (x_0 - u_0)(x_1 - u_2) + (x_1 - u_1)(x_1 - u_2)`. -/
theorem evalFactSchur_two_twoZero {R : Type*} [CommRing R] (x : Fin 2 → R) (u : ℕ → R) :
    evalFactSchur 2 (diagTwo 2 0 (by omega)) x u =
      (x 0 - u 0) * (x 0 - u 1) + (x 0 - u 0) * (x 1 - u 2) + (x 1 - u 1) * (x 1 - u 2) := by
  simpa [inlX, inrX] using evalFactSchur_two_of_poly (diagTwo 2 0 (by omega))
    ((X₀ - U₀) * (X₀ - U₁) + (X₀ - U₀) * (X₁ - U₂) + (X₁ - U₁) * (X₁ - U₂)) (by
      simp [factAlternantMat, Matrix.det_fin_two, rowLen_diagTwo_zero, rowLen_diagTwo_one]
      ring) x u

/-- Example 2.3 (5): `s_{(2,1)}(x; u) = (x_0 - u_0)(x_1 - u_0)((x_0 - u_1) + (x_1 - u_2))`. -/
theorem evalFactSchur_two_twoOne {R : Type*} [CommRing R] (x : Fin 2 → R) (u : ℕ → R) :
    evalFactSchur 2 (diagTwo 2 1 (by omega)) x u =
      (x 0 - u 0) * (x 1 - u 0) * ((x 0 - u 1) + (x 1 - u 2)) := by
  simpa [inlX, inrX] using evalFactSchur_two_of_poly (diagTwo 2 1 (by omega))
    ((X₀ - U₀) * (X₁ - U₀) * ((X₀ - U₁) + (X₁ - U₂))) (by
      simp [factAlternantMat, Matrix.det_fin_two, rowLen_diagTwo_zero, rowLen_diagTwo_one]
      ring) x u

/-- Example 2.3 (6): `s_{(2,2)}(x; u) = (x_0 - u_0)(x_0 - u_1)(x_1 - u_0)(x_1 - u_1)`. -/
theorem evalFactSchur_two_twoTwo {R : Type*} [CommRing R] (x : Fin 2 → R) (u : ℕ → R) :
    evalFactSchur 2 (diagTwo 2 2 le_rfl) x u =
      (x 0 - u 0) * (x 0 - u 1) * (x 1 - u 0) * (x 1 - u 1) := by
  simpa [inlX, inrX] using evalFactSchur_two_of_poly (diagTwo 2 2 le_rfl)
    ((X₀ - U₀) * (X₀ - U₁) * (X₁ - U₀) * (X₁ - U₁)) (by
      simp [factAlternantMat, Matrix.det_fin_two, rowLen_diagTwo_zero, rowLen_diagTwo_one]
      ring) x u

/-! ### K-theoretic falling factorial and double Grothendieck polynomials -/

/-- Denominator-free K-theoretic falling factorial `∏_{m < b} (1 - x * w_m)` in inverse
equivariant parameters `w_m = u_m⁻¹`. -/
def kFallingFactInv {R : Type*} [CommRing R] (x : R) (w : ℕ → R) (b : ℕ) : R :=
  ∏ m ∈ Finset.range b, (1 - x * w m)

/-- K-theoretic falling factorial `(x | u)^b = ∏_{m < b} (1 - x / u_m)`. -/
def kFallingFact {K : Type*} [Field K] (x : K) (u : ℕ → K) (b : ℕ) : K :=
  ∏ m ∈ Finset.range b, (1 - x / u m)

@[simp] theorem kFallingFactInv_zero {R : Type*} [CommRing R] (x : R) (w : ℕ → R) :
    kFallingFactInv x w 0 = 1 := by simp [kFallingFactInv]

@[simp] theorem kFallingFactInv_succ {R : Type*} [CommRing R] (x : R) (w : ℕ → R) (b : ℕ) :
    kFallingFactInv x w (b + 1) = kFallingFactInv x w b * (1 - x * w b) := by
  simp [kFallingFactInv, Finset.prod_range_succ]

@[simp] theorem kFallingFact_zero {K : Type*} [Field K] (x : K) (u : ℕ → K) :
    kFallingFact x u 0 = 1 := by simp [kFallingFact]

@[simp] theorem kFallingFact_succ {K : Type*} [Field K] (x : K) (u : ℕ → K) (b : ℕ) :
    kFallingFact x u (b + 1) = kFallingFact x u b * (1 - x / u b) := by
  simp [kFallingFact, Finset.prod_range_succ]

theorem kFallingFact_eq_kFallingFactInv {K : Type*} [Field K] (x : K) (u : ℕ → K) (b : ℕ) :
    kFallingFact x u b = kFallingFactInv x (fun m ↦ (u m)⁻¹) b := by
  simp [kFallingFact, kFallingFactInv, div_eq_mul_inv]

theorem map_kFallingFactInv {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (x : R) (w : ℕ → R) (b : ℕ) :
    f (kFallingFactInv x w b) = kFallingFactInv (f x) (f ∘ w) b := by
  simp [kFallingFactInv, map_prod]

/-- Denominator-free `k × k` Grothendieck alternant matrix with `(i, j)` entry
`x_j^i * ∏_{m < λ_i + k - 1 - i} (1 - x_j * w_m)`. -/
def grothendieckAlternantMatInv {R : Type*} [CommRing R] (k : ℕ) (x : Fin k → R) (w : ℕ → R)
    (lam : YoungDiagram) : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun i j : Fin k ↦
    (x j) ^ i.val * kFallingFactInv (x j) w (lam.rowLen i.val + k - 1 - i.val)

@[simp] theorem grothendieckAlternantMatInv_apply {R : Type*} [CommRing R] (k : ℕ)
    (x : Fin k → R) (w : ℕ → R) (lam : YoungDiagram) (i j : Fin k) :
    grothendieckAlternantMatInv k x w lam i j =
      (x j) ^ i.val * kFallingFactInv (x j) w (lam.rowLen i.val + k - 1 - i.val) :=
  (rfl)

/-- The `k × k` Grothendieck alternant matrix with `(i, j)` entry
`x_j^i * (x_j | u)^{λ_i + k - 1 - i}`. -/
def grothendieckAlternantMat {K : Type*} [Field K] (k : ℕ) (x : Fin k → K) (u : ℕ → K)
    (lam : YoungDiagram) : Matrix (Fin k) (Fin k) K :=
  Matrix.of fun i j : Fin k ↦
    (x j) ^ i.val * kFallingFact (x j) u (lam.rowLen i.val + k - 1 - i.val)

@[simp] theorem grothendieckAlternantMat_apply {K : Type*} [Field K] (k : ℕ) (x : Fin k → K)
    (u : ℕ → K) (lam : YoungDiagram) (i j : Fin k) :
    grothendieckAlternantMat k x u lam i j =
      (x j) ^ i.val * kFallingFact (x j) u (lam.rowLen i.val + k - 1 - i.val) :=
  (rfl)

/-- The ascending Vandermonde product `∏_{i < j} (x_j - x_i)`. -/
def vandermondeAsc {R : Type*} [CommRing R] (k : ℕ) (x : Fin k → R) : R :=
  ∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ i < j), (x j - x i)

theorem vandermondeAsc_def {R : Type*} [CommRing R] (k : ℕ) (x : Fin k → R) :
    vandermondeAsc k x =
      ∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ i < j), (x j - x i) :=
  (rfl)

theorem vandermondeAsc_eq_det_vandermonde {R : Type*} [CommRing R] (k : ℕ) (x : Fin k → R) :
    vandermondeAsc k x = (Matrix.vandermonde x).det := by
  rw [Matrix.det_vandermonde, vandermondeAsc]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hfilt : Finset.univ.filter (fun j : Fin k ↦ i < j) = Finset.Ioi i := by ext j; simp
  rw [hfilt]

theorem vandermondeAsc_ne_zero_of_injective {R : Type*} [CommRing R] [IsDomain R]
    {k : ℕ} {x : Fin k → R} (hx : Function.Injective x) : vandermondeAsc k x ≠ 0 := by
  rw [vandermondeAsc_eq_det_vandermonde, Matrix.det_vandermonde_ne_zero_iff]
  exact hx

theorem map_grothendieckAlternantMatInv_det {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (k : ℕ) (x : Fin k → R) (w : ℕ → R) (lam : YoungDiagram) :
    f (grothendieckAlternantMatInv k x w lam).det =
      (grothendieckAlternantMatInv k (f ∘ x) (f ∘ w) lam).det := by
  rw [RingHom.map_det]; congr 1; ext i j
  simp [grothendieckAlternantMatInv, map_kFallingFactInv]

theorem map_vandermondeAsc {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (k : ℕ) (x : Fin k → R) : f (vandermondeAsc k x) = vandermondeAsc k (f ∘ x) := by
  simp [vandermondeAsc, map_prod]

private theorem vandermondeAsc_dvd_grothendieckAlternant_det (k : ℕ) (lam : YoungDiagram) :
    vandermondeAsc k (inlX k) ∣ (grothendieckAlternantMatInv k (inlX k) (inrX k) lam).det := by
  have hdvd : vandermondeDesc k (inlX k) ∣
      (grothendieckAlternantMatInv k (inlX k) (inrX k) lam).det := by
    rw [← prod_lt_eq_vandermondeDesc]
    refine prod_sub_dvd_of_eval_eq_zero _ (fun p hp ↦ (Finset.mem_filter.mp hp).2) _ (fun p hp ↦ ?_)
    rw [map_grothendieckAlternantMatInv_det]
    exact Matrix.det_zero_of_column_eq (Finset.mem_filter.mp hp).2.ne fun i ↦ by
      simp [grothendieckAlternantMatInv, inlX, Function.update_apply]
  rw [vandermondeDesc_eq_sign_mul_det_vandermonde, ← vandermondeAsc_eq_det_vandermonde] at hdvd
  exact dvd_of_mul_left_dvd hdvd

private noncomputable def doubleGrothendieckPolyZ (k : ℕ) (lam : YoungDiagram) :
    MvPolynomial (Fin k ⊕ ℕ) ℤ :=
  Classical.choose (vandermondeAsc_dvd_grothendieckAlternant_det k lam)

private theorem doubleGrothendieckPolyZ_mul_vandermondeAsc (k : ℕ) (lam : YoungDiagram) :
    doubleGrothendieckPolyZ k lam * vandermondeAsc k (inlX k) =
      (grothendieckAlternantMatInv k (inlX k) (inrX k) lam).det := by
  rw [mul_comm]
  exact (Classical.choose_spec (vandermondeAsc_dvd_grothendieckAlternant_det k lam)).symm

/-- The double Grothendieck polynomial `G_λ(x; u⁻¹)` in `MvPolynomial (Fin k ⊕ ℕ) R`, where
`Sum.inr m` represents `u_m⁻¹`. -/
noncomputable def doubleGrothendieckPoly (R : Type*) [CommRing R] (k : ℕ) (lam : YoungDiagram) :
    MvPolynomial (Fin k ⊕ ℕ) R :=
  MvPolynomial.map (Int.castRingHom R) (doubleGrothendieckPolyZ k lam)

/-- Evaluates `doubleGrothendieckPoly` at `x : Fin k → R` and inverse parameters
`w : ℕ → R` (`w_m = u_m⁻¹`) over any commutative ring `R`. -/
noncomputable def evalDoubleGrothendieckInv {R : Type*} [CommRing R] (k : ℕ) (lam : YoungDiagram)
    (x : Fin k → R) (w : ℕ → R) : R :=
  MvPolynomial.eval (Sum.elim x w) (doubleGrothendieckPoly R k lam)

/-- Evaluates the double Grothendieck polynomial `G_λ(x; u)` at `x : Fin k → K` and
`u : ℕ → K` over a field `K`. -/
noncomputable def evalDoubleGrothendieck {K : Type*} [Field K] (k : ℕ) (lam : YoungDiagram)
    (x : Fin k → K) (u : ℕ → K) : K :=
  evalDoubleGrothendieckInv k lam x (fun m ↦ (u m)⁻¹)

theorem evalDoubleGrothendieck_def {K : Type*} [Field K] (k : ℕ) (lam : YoungDiagram)
    (x : Fin k → K) (u : ℕ → K) :
    evalDoubleGrothendieck k lam x u = evalDoubleGrothendieckInv k lam x (fun m ↦ (u m)⁻¹) :=
  (rfl)

/-- **Division-free bialternant identity for double Grothendieck polynomials** in inverse
parameters `w_m = u_m⁻¹` over any commutative ring `R`. -/
theorem evalDoubleGrothendieckInv_mul_vandermondeAsc {R : Type*} [CommRing R]
    (k : ℕ) (lam : YoungDiagram) (x : Fin k → R) (w : ℕ → R) :
    evalDoubleGrothendieckInv k lam x w * vandermondeAsc k x =
      (grothendieckAlternantMatInv k x w lam).det := by
  have h := eval_polyQuot_mul (doubleGrothendieckPolyZ k lam) _ _
    (doubleGrothendieckPolyZ_mul_vandermondeAsc k lam) x w
  rw [map_vandermondeAsc, map_grothendieckAlternantMatInv_det] at h
  have hx : (⇑(MvPolynomial.eval₂Hom (Int.castRingHom R) (Sum.elim x w)) ∘ inlX k) = x :=
    funext fun i ↦ by simp [inlX]
  have hw : (⇑(MvPolynomial.eval₂Hom (Int.castRingHom R) (Sum.elim x w)) ∘ inrX k) = w :=
    funext fun m ↦ by simp [inrX]
  rwa [hx, hw] at h

/-- Ring-homomorphism compatibility for `evalDoubleGrothendieckInv`. -/
theorem map_evalDoubleGrothendieckInv {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (k : ℕ) (lam : YoungDiagram) (x : Fin k → R) (w : ℕ → R) :
    f (evalDoubleGrothendieckInv k lam x w) = evalDoubleGrothendieckInv k lam (f ∘ x) (f ∘ w) := by
  dsimp only [evalDoubleGrothendieckInv, doubleGrothendieckPoly]
  rw [MvPolynomial.eval_map, MvPolynomial.eval_map, MvPolynomial.hom_eval₂,
    Subsingleton.elim (f.comp (Int.castRingHom R)) (Int.castRingHom S),
    show (fun i ↦ f (Sum.elim x w i)) = Sum.elim (f ∘ x) (f ∘ w) from funext fun v ↦ by
      cases v <;> rfl]

/-- **Exact bialternant identity for double Grothendieck polynomials**:
holds for all `x : Fin k → K` and `u : ℕ → K` over any field `K`. -/
theorem evalDoubleGrothendieck_mul_vandermondeAsc {K : Type*} [Field K]
    (k : ℕ) (lam : YoungDiagram) (x : Fin k → K) (u : ℕ → K) :
    evalDoubleGrothendieck k lam x u * vandermondeAsc k x =
      (grothendieckAlternantMat k x u lam).det := by
  rw [evalDoubleGrothendieck, evalDoubleGrothendieckInv_mul_vandermondeAsc]
  congr 1; ext i j
  simp [grothendieckAlternantMatInv, grothendieckAlternantMat, kFallingFact_eq_kFallingFactInv]

/-- Quotient bialternant formula when `x` is injective. -/
theorem evalDoubleGrothendieck_eq_det_div {K : Type*} [Field K] (k : ℕ) (lam : YoungDiagram)
    {x : Fin k → K} (hx : Function.Injective x) (u : ℕ → K) :
    evalDoubleGrothendieck k lam x u =
      (grothendieckAlternantMat k x u lam).det / vandermondeAsc k x := by
  rw [eq_div_iff (vandermondeAsc_ne_zero_of_injective hx),
    evalDoubleGrothendieck_mul_vandermondeAsc]

/-! ### Example 2.5: Double Grothendieck polynomials for `k = 2, n = 4` -/

private theorem vandermondeAsc_two {R : Type*} [CommRing R] (x : Fin 2 → R) :
    vandermondeAsc 2 x = x 1 - x 0 := by
  rw [vandermondeAsc_eq_det_vandermonde, Matrix.det_vandermonde, Fin.prod_univ_two]
  have hIoi0 : Finset.Ioi (0 : Fin 2) = {1} := by ext j; fin_cases j <;> simp
  have hIoi1 : Finset.Ioi (1 : Fin 2) = ∅ := by ext j; fin_cases j <;> simp
  simp [hIoi0, hIoi1]

private theorem evalDoubleGrothendieckInv_two_of_poly {R : Type*} [CommRing R]
    (lam : YoungDiagram) (P : MvPolynomial (Fin 2 ⊕ ℕ) ℤ)
    (hP : P * (X₁ - X₀) = (grothendieckAlternantMatInv 2 (inlX 2) (inrX 2) lam).det)
    (x : Fin 2 → R) (w : ℕ → R) :
    evalDoubleGrothendieckInv 2 lam x w =
      MvPolynomial.eval₂ (Int.castRingHom R) (Sum.elim x w) P := by
  have hZ : doubleGrothendieckPolyZ 2 lam = P :=
    mul_right_cancel₀ (vandermondeAsc_ne_zero_of_injective (injective_inlX 2))
      ((doubleGrothendieckPolyZ_mul_vandermondeAsc 2 lam).trans
        (by rw [vandermondeAsc_two]; exact hP.symm))
  simp [evalDoubleGrothendieckInv, doubleGrothendieckPoly, hZ, MvPolynomial.eval_map]

/-- Example 2.5 (1): `G_{(0,0)}(x; u) = 1`. -/
theorem evalDoubleGrothendieck_two_bot {K : Type*} [Field K] (x : Fin 2 → K) (u : ℕ → K) :
    evalDoubleGrothendieck 2 ⊥ x u = 1 := by
  simpa [evalDoubleGrothendieck] using evalDoubleGrothendieckInv_two_of_poly ⊥ 1 (by
    simp [grothendieckAlternantMatInv, Matrix.det_fin_two]; ring) x (fun m ↦ (u m)⁻¹)

/-- Example 2.5 (2): `G_{(1,0)}(x; u) = 1 - x_0 x_1 / (u_0 u_1)`. -/
theorem evalDoubleGrothendieck_two_oneZero {K : Type*} [Field K] (x : Fin 2 → K) (u : ℕ → K) :
    evalDoubleGrothendieck 2 (diagTwo 1 0 (by omega)) x u = 1 - x 0 * x 1 / (u 0 * u 1) := by
  have h := evalDoubleGrothendieckInv_two_of_poly (diagTwo 1 0 (by omega))
    (1 - X₀ * X₁ * U₀ * U₁) (by
      simp [grothendieckAlternantMatInv, Matrix.det_fin_two, rowLen_diagTwo_zero,
        rowLen_diagTwo_one, kFallingFactInv, Finset.prod_range_succ]; ring) x (fun m ↦ (u m)⁻¹)
  rw [evalDoubleGrothendieck, h]; simp [inlX, inrX, div_eq_mul_inv]; ring

/-- Example 2.5 (3): `G_{(1,1)}(x; u) = ((u_0 - x_0)(u_0 - x_1)) / u_0^2`. -/
theorem evalDoubleGrothendieck_two_oneOne {K : Type*} [Field K] (x : Fin 2 → K) {u : ℕ → K}
    (hu0 : u 0 ≠ 0) :
    evalDoubleGrothendieck 2 (diagTwo 1 1 le_rfl) x u =
      ((u 0 - x 0) * (u 0 - x 1)) / (u 0) ^ 2 := by
  have h := evalDoubleGrothendieckInv_two_of_poly (diagTwo 1 1 le_rfl)
    ((1 - X₀ * U₀) * (1 - X₁ * U₀)) (by
      simp [grothendieckAlternantMatInv, Matrix.det_fin_two, rowLen_diagTwo_zero,
        rowLen_diagTwo_one]; ring) x (fun m ↦ (u m)⁻¹)
  rw [evalDoubleGrothendieck, h]; simp [inlX, inrX]; field_simp [hu0]

/-- Example 2.5 (4):
`G_{(2,0)}(x; u) = (x_0^2 x_1 - x_1 (u_0 + u_1 + u_2 - x_1) x_0 + u_0 u_1 u_2) / (u_0 u_1 u_2)`. -/
theorem evalDoubleGrothendieck_two_twoZero {K : Type*} [Field K] (x : Fin 2 → K) {u : ℕ → K}
    (hu0 : u 0 ≠ 0) (hu1 : u 1 ≠ 0) (hu2 : u 2 ≠ 0) :
    evalDoubleGrothendieck 2 (diagTwo 2 0 (by omega)) x u =
      (x 0 ^ 2 * x 1 - x 1 * (u 0 + u 1 + u 2 - x 1) * x 0 + u 0 * u 1 * u 2) /
        (u 0 * u 1 * u 2) := by
  have h := evalDoubleGrothendieckInv_two_of_poly (diagTwo 2 0 (by omega))
    (1 - X₀ * X₁ * (U₀ * U₁ + U₀ * U₂ + U₁ * U₂) + X₀ * X₁ * (X₀ + X₁) * U₀ * U₁ * U₂) (by
      simp [grothendieckAlternantMatInv, Matrix.det_fin_two, rowLen_diagTwo_zero,
        rowLen_diagTwo_one]; ring) x (fun m ↦ (u m)⁻¹)
  rw [evalDoubleGrothendieck, h]; simp [inlX, inrX]; field_simp [hu0, hu1, hu2]; ring

/-- Example 2.5 (5):
`G_{(2,1)}(x; u) = ((u_0 - x_0)(u_0 - x_1)(u_1 u_2 - x_0 x_1)) / (u_0^2 u_1 u_2)`. -/
theorem evalDoubleGrothendieck_two_twoOne {K : Type*} [Field K] (x : Fin 2 → K) {u : ℕ → K}
    (hu0 : u 0 ≠ 0) (hu1 : u 1 ≠ 0) (hu2 : u 2 ≠ 0) :
    evalDoubleGrothendieck 2 (diagTwo 2 1 (by omega)) x u =
      ((u 0 - x 0) * (u 0 - x 1) * (u 1 * u 2 - x 0 * x 1)) / (u 0 ^ 2 * u 1 * u 2) := by
  have h := evalDoubleGrothendieckInv_two_of_poly (diagTwo 2 1 (by omega))
    ((1 - X₀ * U₀) * (1 - X₁ * U₀) * (1 - X₀ * X₁ * U₁ * U₂)) (by
      simp [grothendieckAlternantMatInv, Matrix.det_fin_two, rowLen_diagTwo_zero,
        rowLen_diagTwo_one]; ring) x (fun m ↦ (u m)⁻¹)
  rw [evalDoubleGrothendieck, h]; simp [inlX, inrX]; field_simp [hu0, hu1, hu2]

/-- Example 2.5 (6):
`G_{(2,2)}(x; u) = ((u_0 - x_0)(u_1 - x_0)(u_0 - x_1)(u_1 - x_1)) / (u_0^2 u_1^2)`. -/
theorem evalDoubleGrothendieck_two_twoTwo {K : Type*} [Field K] (x : Fin 2 → K) {u : ℕ → K}
    (hu0 : u 0 ≠ 0) (hu1 : u 1 ≠ 0) :
    evalDoubleGrothendieck 2 (diagTwo 2 2 le_rfl) x u =
      ((u 0 - x 0) * (u 1 - x 0) * (u 0 - x 1) * (u 1 - x 1)) / (u 0 ^ 2 * u 1 ^ 2) := by
  have h := evalDoubleGrothendieckInv_two_of_poly (diagTwo 2 2 le_rfl)
    ((1 - X₀ * U₀) * (1 - X₀ * U₁) * (1 - X₁ * U₀) * (1 - X₁ * U₁)) (by
      simp [grothendieckAlternantMatInv, Matrix.det_fin_two, rowLen_diagTwo_zero,
        rowLen_diagTwo_one]; ring) x (fun m ↦ (u m)⁻¹)
  rw [evalDoubleGrothendieck, h]; simp [inlX, inrX]; field_simp [hu0, hu1]

/-! ### Rook strips and Proposition 2.6 -/

private theorem isRookStrip_iff' {ν lam : YoungDiagram} :
    IsRookStrip ν lam ↔ ν.IsVerticalStrip lam ∧ ν.InterlacedBy lam := by
  rw [isRookStrip_iff, YoungDiagram.isVerticalStrip_iff, YoungDiagram.interlacedBy_iff]
  exact ⟨fun h ↦ ⟨fun i ↦ ⟨(h i).1, (h i).2.1⟩, fun i ↦ ⟨(h i).2.2, (h i).1⟩⟩,
    fun ⟨h1, h2⟩ i ↦ ⟨(h1 i).1, (h1 i).2, (h2 i).1⟩⟩

private theorem mem_rookStrips {k : ℕ} {lam ν : YoungDiagram} :
    ν ∈ rookStrips k lam ↔ IsRookStrip ν lam ∧ ν.colLen 0 ≤ k :=
  mem_rookStrips_iff

private def IsValidRookSubset (k : ℕ) (lam : YoungDiagram) (S : Finset (Fin k)) : Prop :=
  ∀ i : Fin k, (h : i.val + 1 < k) → lam.rowLen i.val = lam.rowLen (i.val + 1) →
    (⟨i.val + 1, h⟩ : Fin k) ∉ S

private instance instDecidableIsValidRookSubset (k : ℕ) (lam : YoungDiagram) :
    DecidablePred (IsValidRookSubset k lam) :=
  fun _ ↦ Fintype.decidableForallFintype

private theorem antitone_of_isValidRookSubset {k : ℕ} {lam : YoungDiagram} {S : Finset (Fin k)}
    (hS : IsValidRookSubset k lam S) :
    Antitone (fun i : Fin k ↦ lam.rowLen i.val + if i ∈ S then 1 else 0) := by
  have hstep : ∀ (n : ℕ) (hn : n + 1 < k),
      lam.rowLen (n + 1) + (if (⟨n + 1, hn⟩ : Fin k) ∈ S then 1 else 0) ≤
        lam.rowLen n + (if (⟨n, Nat.lt_of_succ_lt hn⟩ : Fin k) ∈ S then 1 else 0) := by
    intro n hn
    rcases (lam.rowLen_anti n (n + 1) (Nat.le_succ n)).eq_or_lt with heq | hlt
    · have hnot := hS ⟨n, Nat.lt_of_succ_lt hn⟩ hn heq.symm
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), add_zero, ← heq]; exact Nat.le_add_right _ _
    · split_ifs <;> omega
  intro a b hab
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab; clear hab
  induction d generalizing b with
  | zero => have heq : a = b := Fin.ext (by omega); subst heq; exact le_rfl
  | succ d ih =>
    have hb1 : a.val + d < k := by have := b.isLt; omega
    have hprev := ih (b := ⟨a.val + d, hb1⟩) rfl
    have hnext := hstep (a.val + d) (by have := b.isLt; omega)
    have hb_eq : (⟨a.val + d + 1, by have := b.isLt; omega⟩ : Fin k) = b :=
      Fin.ext (show a.val + d + 1 = b.val by omega)
    rw [hb_eq] at hnext; dsimp only; rw [show b.val = a.val + d + 1 by omega]
    exact hnext.trans hprev

private theorem det_sub_rows_eq_sum {R : Type*} [CommRing R] (k : ℕ) (a b : Fin k → Fin k → R) :
    (Matrix.of fun i j : Fin k ↦ a i j - b i j).det =
      ∑ S : Finset (Fin k), (-1 : R) ^ S.card *
        (Matrix.of fun i j : Fin k ↦ if i ∈ S then b i j else a i j).det := by
  have hrow : (Matrix.of fun i j : Fin k ↦ a i j - b i j).det =
      ∑ f : Fin k → Bool,
        (Matrix.of fun i j : Fin k ↦ if f i then -b i j else a i j).det := by
    have hsum_entry : (Matrix.of fun i j : Fin k ↦ a i j - b i j) =
        Matrix.of fun i j : Fin k ↦ ∑ ε : Bool, if ε then -b i j else a i j := by
      ext i j; simp [add_comm, sub_eq_add_neg]
    rw [hsum_entry]
    have h := (Matrix.detRowAlternating (R := R) (n := Fin k)).toMultilinearMap.map_sum_finset
      (fun i (ε : Bool) j ↦ if ε then -b i j else a i j)
      (fun _ : Fin k ↦ (Finset.univ : Finset Bool))
    simp only [AlternatingMap.coe_multilinearMap, Fintype.piFinset_univ] at h
    exact h
  rw [hrow]
  let e : Finset (Fin k) ≃ (Fin k → Bool) :=
    { toFun := fun S i ↦ decide (i ∈ S)
      invFun := fun f ↦ Finset.univ.filter (fun i ↦ f i = true)
      left_inv := fun S ↦ by ext i; simp
      right_inv := fun f ↦ by funext i; cases hfi : f i <;> simp [hfi] }
  rw [← Equiv.sum_comp e]; refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hmat : (Matrix.of fun i j : Fin k ↦ if e S i then -b i j else a i j) =
      Matrix.diagonal (fun i : Fin k ↦ if i ∈ S then (-1 : R) else 1) *
        Matrix.of fun i j : Fin k ↦ if i ∈ S then b i j else a i j := by
    ext i j; by_cases hi : i ∈ S <;> simp [e, hi, Matrix.diagonal_mul]
  rw [hmat, Matrix.det_mul, Matrix.det_diagonal]; congr 1; simp

private theorem sum_invalid_rookSubsets_eq_zero {R : Type*} [CommRing R] (k : ℕ)
    (lam : YoungDiagram) (x : Fin k → R) (w : ℕ → R) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) ↦ ¬ IsValidRookSubset k lam S),
      (-1 : R) ^ S.card * (Matrix.of fun i j : Fin k ↦ (x j) ^ i.val *
        kFallingFactInv (x j) w ((lam.rowLen i.val + k - 1 - i.val) +
          if i ∈ S then 1 else 0)).det = 0 := by
  classical
  let bad := Finset.univ.filter (fun S : Finset (Fin k) ↦ ¬ IsValidRookSubset k lam S)
  let viol (S : Finset (Fin k)) : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦
    ∃ (h : i.val + 1 < k), lam.rowLen i.val = lam.rowLen (i.val + 1) ∧ (⟨i.val + 1, h⟩ : Fin k) ∈ S
  have hviol_ne : ∀ S ∈ bad, (viol S).Nonempty := by
    intro S hS; have hnot := (Finset.mem_filter.mp hS).2
    simp only [IsValidRookSubset, not_forall, not_not] at hnot
    rcases hnot with ⟨i, h, heq, hmem⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h, heq, hmem⟩⟩
  let g (S : Finset (Fin k)) (hS : S ∈ bad) : Finset (Fin k) :=
    symmDiff S {(viol S).max' (hviol_ne S hS)}
  have hg_max : ∀ S (hS : S ∈ bad) (hmem_g : g S hS ∈ bad),
      (viol (g S hS)).max' (hviol_ne (g S hS) hmem_g) = (viol S).max' (hviol_ne S hS) := by
    intro S hS hmem_g; set i₀ := (viol S).max' (hviol_ne S hS)
    rcases (Finset.mem_filter.mp (Finset.max'_mem (viol S) (hviol_ne S hS))).2 with
      ⟨hlt, heq_row, hi₁_mem⟩
    have hi₀_in_g : i₀ ∈ viol (g S hS) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hlt, heq_row, ?_⟩
      have hne : (⟨i₀.val + 1, hlt⟩ : Fin k) ≠ i₀ := Fin.ne_of_val_ne (by simp)
      simp [g, i₀, Finset.mem_symmDiff, hi₁_mem, hne]
    refine le_antisymm ?_ (Finset.le_max' (viol (g S hS)) i₀ hi₀_in_g)
    rcases (Finset.mem_filter.mp
      (Finset.max'_mem (viol (g S hS)) (hviol_ne (g S hS) hmem_g))).2 with ⟨h, heq, hmem⟩
    set j := (viol (g S hS)).max' (hviol_ne (g S hS) hmem_g); by_contra hgt
    have hj_gt : i₀ < j := lt_of_not_ge hgt
    have hne : (⟨j.val + 1, h⟩ : Fin k) ≠ i₀ :=
      Fin.ne_of_val_ne (by simp only; have := Fin.lt_def.mp hj_gt; omega)
    have hmem_S : (⟨j.val + 1, h⟩ : Fin k) ∈ S := by
      simp only [g, Finset.mem_symmDiff, Finset.mem_singleton] at hmem; tauto
    exact not_lt_of_ge (Finset.le_max' (viol S) j
      (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h, heq, hmem_S⟩)) hj_gt
  have hg_mem : ∀ S (hS : S ∈ bad), g S hS ∈ bad := by
    intro S hS; set i₀ := (viol S).max' (hviol_ne S hS)
    rcases (Finset.mem_filter.mp (Finset.max'_mem (viol S) (hviol_ne S hS))).2 with
      ⟨hlt, heq_row, hi₁_mem⟩
    have hne : (⟨i₀.val + 1, hlt⟩ : Fin k) ≠ i₀ := Fin.ne_of_val_ne (by simp)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hval ↦ hval i₀ hlt heq_row ?_⟩
    simp [g, i₀, Finset.mem_symmDiff, hi₁_mem, hne]
  refine Finset.sum_involution g ?_ ?_ hg_mem ?_
  · intro S hS; set i₀ := (viol S).max' (hviol_ne S hS)
    rcases (Finset.mem_filter.mp (Finset.max'_mem (viol S) (hviol_ne S hS))).2 with
      ⟨hlt, heq_row, hi₁_mem⟩
    let i₁ : Fin k := ⟨i₀.val + 1, hlt⟩
    have hi₀_ne_i₁ : i₀ ≠ i₁ := Fin.ne_of_val_ne (by simp [i₁])
    let c₀ := lam.rowLen i₀.val + k - 1 - i₀.val; let c₁ := lam.rowLen i₁.val + k - 1 - i₁.val
    have hc : c₁ + 1 = c₀ := by
      have hr : lam.rowLen i₀.val = lam.rowLen i₁.val := heq_row
      simp only [c₀, c₁, i₁, hr]; omega
    let M (T : Finset (Fin k)) := Matrix.of fun i j : Fin k ↦ (x j) ^ i.val *
      kFallingFactInv (x j) w ((lam.rowLen i.val + k - 1 - i.val) + if i ∈ T then 1 else 0)
    have hrow_step : ∀ T : Finset (Fin k), i₀ ∉ T → i₁ ∈ T →
        (M (insert i₀ T)).det = (M T).det := by
      intro T hi₀T hi₁T
      have hupd : M (insert i₀ T) = (M T).updateRow i₀ ((M T) i₀ + (-w c₀) • (M T) i₁) := by
        ext i j; by_cases hi : i = i₀
        · subst hi
          simp only [M, Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Matrix.of_apply, Finset.mem_insert_self, ite_true, hi₀T, ite_false, hi₁T, add_zero]
          change (x j) ^ i₀.val * kFallingFactInv (x j) w (c₀ + 1) =
            (x j) ^ i₀.val * kFallingFactInv (x j) w c₀ +
              -w c₀ * ((x j) ^ i₁.val * kFallingFactInv (x j) w (c₁ + 1))
          rw [hc, kFallingFactInv_succ, (rfl : i₁.val = i₀.val + 1), pow_succ]; ring
        · simp [M, hi]
      rw [hupd, Matrix.det_updateRow_add_smul_self _ hi₀_ne_i₁]
    by_cases hi₀S : i₀ ∈ S
    · have hsd : g S hS = S.erase i₀ := by
        ext y; simp only [g, Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
        change (y ∈ S ∧ y ≠ i₀) ∨ (y = i₀ ∧ y ∉ S) ↔ y ≠ i₀ ∧ y ∈ S
        by_cases hy : y = i₀ <;> simp [hy, hi₀S]
      have hdet : (M S).det = (M (g S hS)).det := by
        have hstep := hrow_step (S.erase i₀) (Finset.notMem_erase _ _)
          (Finset.mem_erase.mpr ⟨hi₀_ne_i₁.symm, hi₁_mem⟩)
        rwa [Finset.insert_erase hi₀S, ← hsd] at hstep
      have hcard : S.card = (g S hS).card + 1 := by rw [hsd, Finset.card_erase_add_one hi₀S]
      change (-1 : R) ^ S.card * (M S).det + (-1 : R) ^ (g S hS).card * (M (g S hS)).det = 0
      rw [hdet, hcard, pow_succ]; ring
    · have hsd : g S hS = insert i₀ S := by
        ext y; simp only [g, Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
        change (y ∈ S ∧ y ≠ i₀) ∨ (y = i₀ ∧ y ∉ S) ↔ y = i₀ ∨ y ∈ S
        by_cases hy : y = i₀ <;> simp [hy, hi₀S]
      have hdet : (M (g S hS)).det = (M S).det := by rw [hsd]; exact hrow_step S hi₀S hi₁_mem
      have hcard : (g S hS).card = S.card + 1 := by rw [hsd, Finset.card_insert_of_notMem hi₀S]
      change (-1 : R) ^ S.card * (M S).det + (-1 : R) ^ (g S hS).card * (M (g S hS)).det = 0
      rw [hdet, hcard, pow_succ]; ring
  · intro S hS _ heq
    have hmem : (viol S).max' (hviol_ne S hS) ∈ g S hS ↔ (viol S).max' (hviol_ne S hS) ∈ S := by
      rw [heq]
    simp [g, Finset.mem_symmDiff] at hmem
  · intro S hS; simp only [g, hg_max S hS (hg_mem S hS)]; ext y; simp

/-- **Denominator-free algebraic Pieri / rook-strip identity** (`Proposition \ref{pierigkprop}`):
holds over any commutative ring `R` in inverse parameters `w_m = u_m⁻¹`. -/
theorem prod_mul_evalDoubleGrothendieckInv_eq_sum_rookStrips {R : Type*} [CommRing R]
    (k : ℕ) {lam : YoungDiagram} (hlam : lam.colLen 0 ≤ k) (x : Fin k → R) (w : ℕ → R) :
    (∏ j : Fin k, x j) * (∏ i : Fin k, w (lam.rowLen (k - 1 - i.val) + i.val)) *
        evalDoubleGrothendieckInv k lam x w =
      ∑ ν ∈ rookStrips k lam,
        (-1 : R) ^ (ν.card - lam.card) * evalDoubleGrothendieckInv k ν x w := by
  classical
  have hrev_prod : (∏ i : Fin k, inrX k (lam.rowLen (k - 1 - i.val) + i.val)) =
      ∏ i : Fin k, inrX k (lam.rowLen i.val + k - 1 - i.val) := by
    rw [← Equiv.prod_comp Fin.revPerm]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hi : i.val < k := i.isLt; have hsub : k - 1 - (k - (i.val + 1)) = i.val := by omega
    simp only [Fin.revPerm_apply, Fin.val_rev, hsub]; congr 2; omega
  have hdet_lhs :
      (∏ j : Fin k, inlX k j) * (∏ i : Fin k, inrX k (lam.rowLen i.val + k - 1 - i.val)) *
        (grothendieckAlternantMatInv k (inlX k) (inrX k) lam).det =
      ∑ S : Finset (Fin k), (-1 : MvPolynomial (Fin k ⊕ ℕ) ℤ) ^ S.card *
        (Matrix.of fun i j : Fin k ↦ (inlX k j) ^ i.val * kFallingFactInv (inlX k j) (inrX k)
          ((lam.rowLen i.val + k - 1 - i.val) + if i ∈ S then 1 else 0)).det := by
    have hmat :
        (Matrix.of fun i j : Fin k ↦
          ((inlX k j) ^ i.val * kFallingFactInv (inlX k j) (inrX k)
            (lam.rowLen i.val + k - 1 - i.val)) -
          ((inlX k j) ^ i.val * kFallingFactInv (inlX k j) (inrX k)
            ((lam.rowLen i.val + k - 1 - i.val) + 1))) =
        Matrix.diagonal (fun i : Fin k ↦ inrX k (lam.rowLen i.val + k - 1 - i.val)) *
          (grothendieckAlternantMatInv k (inlX k) (inrX k) lam *
            Matrix.diagonal (inlX k)) := by
      refine Matrix.ext fun i j ↦ ?_
      simp [grothendieckAlternantMatInv, Matrix.mul_apply, Matrix.diagonal_apply]; ring
    have hcomm : (∏ j : Fin k, inlX k j) *
        (∏ i : Fin k, inrX k (lam.rowLen i.val + k - 1 - i.val)) *
        (grothendieckAlternantMatInv k (inlX k) (inrX k) lam).det =
      (∏ i : Fin k, inrX k (lam.rowLen i.val + k - 1 - i.val)) *
        ((grothendieckAlternantMatInv k (inlX k) (inrX k) lam).det * (∏ j : Fin k, inlX k j)) := by
      ring
    rw [hcomm, ← Matrix.det_diagonal, ← Matrix.det_diagonal, ← Matrix.det_mul, ← Matrix.det_mul,
      ← hmat, det_sub_rows_eq_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    congr 2; ext i j; by_cases hi : i ∈ S <;> simp [hi]
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun S : Finset (Fin k) ↦ IsValidRookSubset k lam S)
    (f := fun S : Finset (Fin k) ↦ (-1 : MvPolynomial (Fin k ⊕ ℕ) ℤ) ^ S.card *
      (Matrix.of fun i j : Fin k ↦ (inlX k j) ^ i.val * kFallingFactInv (inlX k j) (inrX k)
        ((lam.rowLen i.val + k - 1 - i.val) + if i ∈ S then 1 else 0)).det)
  rw [sum_invalid_rookSubsets_eq_zero k lam (inlX k) (inrX k), add_zero] at hsplit
  have hbij :
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) ↦ IsValidRookSubset k lam S),
        (-1 : MvPolynomial (Fin k ⊕ ℕ) ℤ) ^ S.card *
          (Matrix.of fun i j : Fin k ↦ (inlX k j) ^ i.val * kFallingFactInv (inlX k j) (inrX k)
            ((lam.rowLen i.val + k - 1 - i.val) + if i ∈ S then 1 else 0)).det) =
      ∑ ν ∈ rookStrips k lam, (-1 : MvPolynomial (Fin k ⊕ ℕ) ℤ) ^ (ν.card - lam.card) *
        (grothendieckAlternantMatInv k (inlX k) (inrX k) ν).det := by
    refine Finset.sum_bij
      (fun S hS ↦ YoungDiagram.ofRowLensFin
        (fun i : Fin k ↦ lam.rowLen i.val + if i ∈ S then 1 else 0)
        (antitone_of_isValidRookSubset (Finset.mem_filter.mp hS).2))
      (fun S hS ↦ ?_) (fun S₁ hS₁ S₂ hS₂ h ↦ ?_) (fun ν hν ↦ ?_) (fun S hS ↦ ?_)
    · have hS' := (Finset.mem_filter.mp hS).2
      have hanti := antitone_of_isValidRookSubset hS'
      rw [mem_rookStrips, isRookStrip_iff']
      refine ⟨⟨YoungDiagram.isVerticalStrip_ofRowLensFin hanti hlam,
        YoungDiagram.interlacedBy_iff.mpr fun i ↦ ⟨?_, ?_⟩⟩,
        YoungDiagram.colLen_zero_ofRowLensFin_le _ hanti⟩
      · by_cases hi1 : i + 1 < k
        · rw [YoungDiagram.rowLen_ofRowLensFin _ hanti ⟨i + 1, hi1⟩]; dsimp only
          rcases (lam.rowLen_anti i (i + 1) (Nat.le_succ i)).eq_or_lt with heq | hlt
          · by_cases hik : i < k
            · have hnot := hS' ⟨i, hik⟩ hi1 heq.symm; simp [hnot, heq]
            · omega
          · split_ifs <;> omega
        · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ hanti (not_lt.mp hi1)]
          exact Nat.zero_le _
      · exact (YoungDiagram.isVerticalStrip_ofRowLensFin hanti hlam).rowLen_le i
    · ext i
      have hrow := congrArg (fun μ : YoungDiagram ↦ μ.rowLen i.val) h
      rw [YoungDiagram.rowLen_ofRowLensFin _ _ i, YoungDiagram.rowLen_ofRowLensFin _ _ i] at hrow
      by_cases h1 : i ∈ S₁ <;> by_cases h2 : i ∈ S₂ <;> simp_all
    · obtain ⟨hrook, hcol⟩ := mem_rookStrips.mp hν
      obtain ⟨hvert, hint⟩ := isRookStrip_iff'.mp hrook
      refine ⟨YoungDiagram.lengthenedRows k ν lam,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i h heq hmem ↦ ?_⟩,
        hvert.ofRowLensFin_lengthenedRows hcol⟩
      have hlt := YoungDiagram.mem_lengthenedRows.mp hmem; dsimp only at hlt
      have hle := hint.rowLen_succ_le i.val; omega
    · have hanti := antitone_of_isValidRookSubset (Finset.mem_filter.mp hS).2
      rw [YoungDiagram.card_ofRowLensFin_add_ite (hT := hanti) hlam, Nat.add_sub_cancel_left]
      congr 2; ext i j
      simp only [grothendieckAlternantMatInv, Matrix.of_apply,
        YoungDiagram.rowLen_ofRowLensFin _ hanti i]
      have hi : i.val < k := i.isLt
      have hsub : (lam.rowLen i.val + if i ∈ S then 1 else 0) + k - 1 - i.val =
          (lam.rowLen i.val + k - 1 - i.val) + if i ∈ S then 1 else 0 := by omega
      rw [hsub]
  have hpoly :
      (∏ j : Fin k, inlX k j) * (∏ i : Fin k, inrX k (lam.rowLen (k - 1 - i.val) + i.val)) *
          doubleGrothendieckPolyZ k lam =
        ∑ ν ∈ rookStrips k lam, (-1 : MvPolynomial (Fin k ⊕ ℕ) ℤ) ^ (ν.card - lam.card) *
          doubleGrothendieckPolyZ k ν := by
    apply mul_right_cancel₀ (vandermondeAsc_ne_zero_of_injective (injective_inlX k))
    rw [mul_assoc, doubleGrothendieckPolyZ_mul_vandermondeAsc, hrev_prod, hdet_lhs, ← hsplit, hbij,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [mul_assoc, doubleGrothendieckPolyZ_mul_vandermondeAsc]
  let ev : MvPolynomial (Fin k ⊕ ℕ) ℤ →+* R :=
    MvPolynomial.eval₂Hom (Int.castRingHom R) (Sum.elim x w)
  have hev_dg : ∀ μ : YoungDiagram, ev (doubleGrothendieckPolyZ k μ) =
      evalDoubleGrothendieckInv k μ x w := fun μ ↦ by
    simp [ev, evalDoubleGrothendieckInv, doubleGrothendieckPoly, MvPolynomial.eval_map]
  have h := congrArg ev hpoly
  simp only [map_mul, map_prod, map_sum, map_pow, map_neg, map_one, hev_dg] at h
  have hev_x : ∀ j : Fin k, ev (inlX k j) = x j := fun j ↦ by simp [ev, inlX]
  have hev_w : ∀ m : ℕ, ev (inrX k m) = w m := fun m ↦ by simp [ev, inrX]
  simpa only [hev_x, hev_w] using h

/-- **Algebraic Pieri / rook-strip identity for double Grothendieck polynomials**
(`Proposition \ref{pierigkprop}`): for `λ` with at most `k` rows and nonzero `u_m`,
`(∏_{j < k} x_j) G_λ(x; u) = (∏_{i < k} u_{r_i}) ∑_{ν} (-1)^{|ν| - |λ|} G_ν(x; u)`,
where `r_i = λ_{k - 1 - i} + i` and `ν` ranges over Young diagrams with at most `k` rows such that
`ν / λ` is a rook strip. -/
theorem prod_mul_evalDoubleGrothendieck_eq_sum_rookStrips {K : Type*} [Field K]
    (k : ℕ) {lam : YoungDiagram} (hlam : lam.colLen 0 ≤ k)
    (x : Fin k → K) {u : ℕ → K} (hu : ∀ m, u m ≠ 0) :
    (∏ j : Fin k, x j) * evalDoubleGrothendieck k lam x u =
      (∏ i : Fin k, u (lam.rowLen (k - 1 - i.val) + i.val)) *
        ∑ ν ∈ rookStrips k lam,
          (-1 : K) ^ (ν.card - lam.card) * evalDoubleGrothendieck k ν x u := by
  let uProd : K := ∏ i : Fin k, u (lam.rowLen (k - 1 - i.val) + i.val)
  have huProd : uProd ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hu _
  have h := prod_mul_evalDoubleGrothendieckInv_eq_sum_rookStrips k hlam x (fun m ↦ (u m)⁻¹)
  have hev_eq : ∀ μ : YoungDiagram,
      evalDoubleGrothendieckInv k μ x (fun m ↦ (u m)⁻¹) = evalDoubleGrothendieck k μ x u :=
    fun _ ↦ rfl
  simp only [hev_eq] at h
  have hinv : (∏ i : Fin k, (u (lam.rowLen (k - 1 - i.val) + i.val))⁻¹) = uProd⁻¹ := by
    simp [uProd, Finset.prod_inv_distrib]
  rw [hinv] at h
  calc
    (∏ j : Fin k, x j) * evalDoubleGrothendieck k lam x u
      = uProd * ((∏ j : Fin k, x j) * uProd⁻¹ * evalDoubleGrothendieck k lam x u) := by
          field_simp [huProd]
    _ = uProd * ∑ ν ∈ rookStrips k lam,
          (-1 : K) ^ (ν.card - lam.card) * evalDoubleGrothendieck k ν x u := by rw [h]

end Papers.arxiv_2510_21653
