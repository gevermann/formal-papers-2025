module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramón Orive, Joaquín Sánchez-Lara,
   Daniel Seco, "Optimal polynomial approximants and orthogonal polynomials on the unit circle.
   An electrostatic approach", arXiv:2507.15488, https://arxiv.org/abs/2507.15488. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.UnitCircle
public import TauCeti.Analysis.Fourier.Hardy.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Optimal Polynomial Approximants, OPUC Reversal, and Electrostatic Equilibrium

Foundational definitions and general lemmas for *Optimal polynomial approximants and orthogonal
polynomials on the unit circle. An electrostatic approach* (`arXiv:2507.15488`), Sections 1–2:

* **Optimal Polynomial Approximants (OPA) in `TauCeti.HardySpace`**: embedding `polyToHardy` of
  complex polynomials `ℂ[X]` into `TauCeti.HardySpace`, bounded-symbol polynomial multiplication
  `hardySymbolMul`, the variational minimization predicate `IsOPA`, Hilbert-projection normal
  equations `isOPA_iff_orthog`, and the explicit representation of `opaPoly` via the reversed
  orthogonal polynomial `Polynomial.opucPhiStar` (`opaPoly_def`, `isOPA_opaPoly`, `isOPA_unique`)
  together with strict exterior zero localization (`opaPoly_eval_ne_zero_of_norm_le_one`).
* **Electrostatic equilibrium & semi-classical partners**: the logarithmic force-balance
  predicate `IsElectrostaticEquilibrium`, the split-polynomial logarithmic derivative identity
  `sum_inv_sub_eq_deriv2_div_two_deriv`, and the derivation of electrostatic balance from the
  second-order differential equation of an electrostatic partner (`electrostatic_of_partner_ode`).

## Main declarations

* `Papers.«arxiv-2507.15488».polyToHardy`: linear embedding `ℂ[X] →ₗ[ℂ] TauCeti.HardySpace`.
* `Papers.«arxiv-2507.15488».hardySymbolMul`: polynomial multiplication `ℂ[X] →ₗ[ℂ]
  TauCeti.HardySpace` against an `L∞` boundary symbol in `TauCeti.HardySpace`.
* `Papers.«arxiv-2507.15488».IsOPA`: variational optimality predicate for degree-`≤ n` polynomial
  approximants to `1 / f` in `TauCeti.HardySpace`.
* `Papers.«arxiv-2507.15488».opaPoly`: explicit closed form of the optimal polynomial approximant
  in terms of `Polynomial.opucPhiStar` and `Polynomial.opucNormSq`.
* `Papers.«arxiv-2507.15488».inner_polyToHardy_mul_eq_circlePolyInner` and
  `Papers.«arxiv-2507.15488».isOPA_polyMul_eq_opaPoly`: isometric identification of `ℂ[X]`
  multiplication in `TauCeti.HardySpace` with weighted `circlePolyInner` and `opaPoly`.
* `Papers.«arxiv-2507.15488».IsElectrostaticEquilibrium`: Stieltjes logarithmic force balance for
  `n` unit charges in an external field of `N` fixed charges.
* `Papers.«arxiv-2507.15488».electrostatic_of_partner_ode`: electrostatic force balance at simple
  zeros of a solution to `A * S * y'' + ((A' + B) * S - A * S') * y' + V * y = 0`.

## Source correspondence

`Labuena.tex` (`arXiv:2507.15488`):
* Section 1 (`\eqref{kernel}`, `\eqref{reversed}`): `IsOPA`, `isOPA_iff_orthog`, `opaPoly`,
  `isOPA_opaPoly`, `isOPA_unique`, `opaPoly_eval_ne_zero_of_norm_le_one`.
* Section 2 (`\eqref{gradient}`, `\eqref{SODE}`, `\eqref{Smodel}`): `IsElectrostaticEquilibrium`,
  `sum_inv_sub_eq_deriv2_div_two_deriv`, `electrostatic_of_partner_ode`.
-/

public section

noncomputable section

open Finset MeasureTheory Polynomial
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace Papers.arxiv_2507_15488

/-! ### Section 1: Polynomial Embedding and Optimal Polynomial Approximants in Hardy Space -/

/-- Canonical `ℂ`-linear embedding of polynomials `ℂ[X]` into `TauCeti.HardySpace` sending
`∑ a_k X^k` to `∑ a_k • TauCeti.hardyBasis k`. -/
def polyToHardy : ℂ[X] →ₗ[ℂ] TauCeti.HardySpace where
  toFun p := ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k • TauCeti.hardyBasis k
  map_add' p q := by
    have h1 : (p + q).natDegree + 1 ≤ max p.natDegree q.natDegree + 1 :=
      Nat.add_le_add_right (natDegree_add_le p q) 1
    have h2 : p.natDegree + 1 ≤ max p.natDegree q.natDegree + 1 :=
      Nat.add_le_add_right (le_max_left _ _) 1
    have h3 : q.natDegree + 1 ≤ max p.natDegree q.natDegree + 1 :=
      Nat.add_le_add_right (le_max_right _ _) 1
    rw [Finset.sum_subset (Finset.range_mono h1) (fun k _ hk ↦ by
          rw [Finset.mem_range, not_lt] at hk
          rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le hk), zero_smul]),
        Finset.sum_subset (Finset.range_mono h2) (fun k _ hk ↦ by
          rw [Finset.mem_range, not_lt] at hk
          rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le hk), zero_smul]),
        Finset.sum_subset (Finset.range_mono h3) (fun k _ hk ↦ by
          rw [Finset.mem_range, not_lt] at hk
          rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le hk), zero_smul]),
        ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [coeff_add, add_smul]
  map_smul' c p := by
    simp only [RingHom.id_apply]
    have hc : (c • p).natDegree + 1 ≤ p.natDegree + 1 :=
      Nat.add_le_add_right (natDegree_smul_le c p) 1
    rw [Finset.sum_subset (Finset.range_mono hc) (fun k _ hk ↦ by
          rw [Finset.mem_range, not_lt] at hk
          rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le hk), zero_smul]),
        Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, mul_smul]

/-- Definitional expansion of `polyToHardy`. -/
theorem polyToHardy_def (p : ℂ[X]) :
    polyToHardy p = ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k • TauCeti.hardyBasis k :=
  (rfl)

/-- Evaluation of `polyToHardy` on monomials `X ^ m`. -/
@[simp, grind =]
theorem polyToHardy_X_pow (m : ℕ) :
    polyToHardy (X ^ m) = TauCeti.hardyBasis m := by
  rw [polyToHardy_def, natDegree_X_pow, Finset.sum_eq_single m]
  · simp
  · intro k _ hkm
    rw [coeff_X_pow, ite_eq_right hkm, zero_smul]
  · intro hm
    exact False.elim (hm (Finset.mem_range.mpr (Nat.lt_succ_self m)))

/-- Evaluation of `polyToHardy` on `1 : ℂ[X]`. -/
@[simp, grind =]
theorem polyToHardy_one :
    polyToHardy 1 = TauCeti.hardyBasis 0 := by
  simpa using polyToHardy_X_pow 0

/-- Evaluation of `polyToHardy` on constant polynomials `C c`. -/
@[simp, grind =]
theorem polyToHardy_C (c : ℂ) :
    polyToHardy (C c) = c • TauCeti.hardyBasis 0 := by
  rw [polyToHardy_def, natDegree_C, Finset.range_one, Finset.sum_singleton, coeff_C_zero]

/-- The `k`-th Hardy Fourier coordinate of `polyToHardy p` is `p.coeff k`. -/
@[simp, grind =]
theorem hardyBasis_repr_polyToHardy (p : ℂ[X]) (k : ℕ) :
    TauCeti.hardyBasis.repr (polyToHardy p) k = p.coeff k := by
  rw [polyToHardy_def, map_sum]
  simp only [map_smul, HilbertBasis.repr_self, lp.coeFn_sum, lp.coeFn_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, lp.single_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hk
  · rfl
  · exact (coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le (not_lt.mp hk))).symm

/-- `polyToHardy` is injective on `ℂ[X]`. -/
theorem polyToHardy_injective : Function.Injective polyToHardy := by
  intro p q hpq
  ext k
  have hk := congrArg (fun x ↦ TauCeti.hardyBasis.repr x k) hpq
  simpa using hk

private def hardyShiftAtom (ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (hψ : (ψ • (TauCeti.hardyBasis 0 : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))) ∈
      TauCeti.hardySubmodule) (k : ℕ) : TauCeti.HardySpace :=
  ⟨fourierLp (T := 1) ∞ (k : ℤ) •
    (ψ • (TauCeti.hardyBasis 0 : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))),
   TauCeti.fourierLp_natCast_smul_mem_hardySubmodule k hψ⟩

/-- Multiplication by a polynomial `p` against an `L∞` symbol `ψ` whose boundary product
`ψ • 1` lies in `TauCeti.hardySubmodule`. -/
def hardySymbolMul (ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (hψ : (ψ • (TauCeti.hardyBasis 0 : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))) ∈
      TauCeti.hardySubmodule) :
    ℂ[X] →ₗ[ℂ] TauCeti.HardySpace where
  toFun p := ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k • hardyShiftAtom ψ hψ k
  map_add' p q := by
    have h1 : (p + q).natDegree + 1 ≤ max p.natDegree q.natDegree + 1 :=
      Nat.add_le_add_right (natDegree_add_le p q) 1
    have h2 : p.natDegree + 1 ≤ max p.natDegree q.natDegree + 1 :=
      Nat.add_le_add_right (le_max_left _ _) 1
    have h3 : q.natDegree + 1 ≤ max p.natDegree q.natDegree + 1 :=
      Nat.add_le_add_right (le_max_right _ _) 1
    rw [Finset.sum_subset (Finset.range_mono h1) (fun k _ hk ↦ by
          rw [Finset.mem_range, not_lt] at hk
          rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le hk), zero_smul]),
        Finset.sum_subset (Finset.range_mono h2) (fun k _ hk ↦ by
          rw [Finset.mem_range, not_lt] at hk
          rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le hk), zero_smul]),
        Finset.sum_subset (Finset.range_mono h3) (fun k _ hk ↦ by
          rw [Finset.mem_range, not_lt] at hk
          rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le hk), zero_smul]),
        ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [coeff_add, add_smul]
  map_smul' c p := by
    simp only [RingHom.id_apply]
    have hc : (c • p).natDegree + 1 ≤ p.natDegree + 1 :=
      Nat.add_le_add_right (natDegree_smul_le c p) 1
    rw [Finset.sum_subset (Finset.range_mono hc) (fun k _ hk ↦ by
          rw [Finset.mem_range, not_lt] at hk
          rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le hk), zero_smul]),
        Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, mul_smul]

/-- Evaluation of `hardySymbolMul` on monomials `X ^ m`. -/
@[simp, grind =]
theorem hardySymbolMul_X_pow (ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (hψ : (ψ • (TauCeti.hardyBasis 0 : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))) ∈
      TauCeti.hardySubmodule) (m : ℕ) :
    hardySymbolMul ψ hψ (X ^ m) =
      ⟨fourierLp (T := 1) ∞ (m : ℤ) •
        (ψ • (TauCeti.hardyBasis 0 : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))),
       TauCeti.fourierLp_natCast_smul_mem_hardySubmodule m hψ⟩ := by
  simp only [hardySymbolMul, LinearMap.coe_mk, AddHom.coe_mk, natDegree_X_pow]
  rw [Finset.sum_eq_single m]
  · simp [hardyShiftAtom]
  · intro k _ hkm
    rw [coeff_X_pow, ite_eq_right hkm, zero_smul]
  · intro hm
    exact False.elim (hm (Finset.mem_range.mpr (Nat.lt_succ_self m)))

/-- A polynomial `p` of degree at most `n` is an Optimal Polynomial Approximant (OPA) to `1 / f`
with respect to the polynomial multiplication operator `mulF : ℂ[X] →ₗ[ℂ] TauCeti.HardySpace` if
it minimizes `‖1 - mulF q‖` over all polynomials `q` of degree at most `n`. -/
def IsOPA (mulF : ℂ[X] →ₗ[ℂ] TauCeti.HardySpace) (n : ℕ) (p : ℂ[X]) : Prop :=
  p.degree ≤ (n : WithBot ℕ) ∧
    ∀ q : ℂ[X], q.degree ≤ (n : WithBot ℕ) →
      ‖TauCeti.hardyBasis 0 - mulF p‖ ≤ ‖TauCeti.hardyBasis 0 - mulF q‖

/-- Definitional unfolding of `IsOPA`. -/
theorem isOPA_def (mulF : ℂ[X] →ₗ[ℂ] TauCeti.HardySpace) (n : ℕ) (p : ℂ[X]) :
    IsOPA mulF n p ↔
      p.degree ≤ (n : WithBot ℕ) ∧
        ∀ q : ℂ[X], q.degree ≤ (n : WithBot ℕ) →
          ‖TauCeti.hardyBasis 0 - mulF p‖ ≤ ‖TauCeti.hardyBasis 0 - mulF q‖ :=
  Iff.rfl

private lemma poly_eq_sum_smul_X_pow (r : ℂ[X]) :
    r = ∑ j ∈ Finset.range (r.natDegree + 1), r.coeff j • (X ^ j : ℂ[X]) := by
  ext k
  rw [finsetSum_coeff]
  simp only [smul_eq_C_mul, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hk
  · rfl
  · exact coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le (not_lt.mp hk))

/-- Hilbert-space normal equations characterizing Optimal Polynomial Approximants: `p` of degree
`≤ n` minimizes `‖1 - mulF q‖` if and only if `1 - mulF p` is orthogonal in `TauCeti.HardySpace`
to `mulF (X ^ j)` for all `0 ≤ j ≤ n`. -/
theorem isOPA_iff_orthog (mulF : ℂ[X] →ₗ[ℂ] TauCeti.HardySpace) (n : ℕ) (p : ℂ[X]) :
    IsOPA mulF n p ↔
      p.degree ≤ (n : WithBot ℕ) ∧
        ∀ j ≤ n, inner ℂ (TauCeti.hardyBasis 0 - mulF p) (mulF (X ^ j)) = 0 := by
  refine ⟨fun ⟨hp, hmin⟩ ↦ ⟨hp, fun j hj ↦ ?_⟩, fun ⟨hp, horth⟩ ↦ ⟨hp, fun q hq ↦ ?_⟩⟩
  · have hxj : (X ^ j : ℂ[X]).degree ≤ (n : WithBot ℕ) :=
      (degree_X_pow_le j).trans (WithBot.coe_le_coe.mpr hj)
    have hsub : ∀ t : ℂ, (p + t • (X ^ j : ℂ[X])).degree ≤ (n : WithBot ℕ) := fun t ↦
      (degree_add_le _ _).trans (max_le hp ((degree_smul_le _ _).trans hxj))
    set u : TauCeti.HardySpace := TauCeti.hardyBasis 0 - mulF p
    set v : TauCeti.HardySpace := mulF (X ^ j)
    by_cases hv : v = 0
    · simp [hv]
    · have hv2 : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
      let t : ℂ := starRingEnd ℂ (inner ℂ u v) / (‖v‖ ^ 2 : ℝ)
      have hmin_t := hmin (p + t • X ^ j) (hsub t)
      have hdiff : TauCeti.hardyBasis 0 - mulF (p + t • X ^ j) = u - t • v := by
        simp [u, v, map_add, map_smul, sub_sub]
      rw [hdiff] at hmin_t
      have hsq : ‖u‖ ^ 2 ≤ ‖u - t • v‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hmin_t 2
      rw [norm_sub_sq (𝕜 := ℂ) u (t • v), norm_smul, inner_smul_right] at hsq
      have ht_inner : t * inner ℂ u v = (‖inner ℂ u v‖ ^ 2 : ℝ) / (‖v‖ ^ 2 : ℝ) := by
        dsimp [t]
        rw [div_mul_eq_mul_div, Complex.conj_mul']
        push_cast
        rfl
      have ht_norm : ‖t‖ = ‖inner ℂ u v‖ / ‖v‖ ^ 2 := by
        dsimp [t]
        rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [ht_inner, ht_norm] at hsq
      have hre : RCLike.re (((‖inner ℂ u v‖ ^ 2 : ℝ) / (‖v‖ ^ 2 : ℝ) : ℂ)) =
          ‖inner ℂ u v‖ ^ 2 / ‖v‖ ^ 2 := by
        norm_cast
      rw [hre] at hsq
      have hcalc : (‖inner ℂ u v‖ / ‖v‖ ^ 2 * ‖v‖) ^ 2 -
          2 * (‖inner ℂ u v‖ ^ 2 / ‖v‖ ^ 2) = -(‖inner ℂ u v‖ ^ 2 / ‖v‖ ^ 2) := by
        field_simp [hv2.ne']
        ring
      have hdiv : ‖inner ℂ u v‖ ^ 2 / ‖v‖ ^ 2 ≤ 0 := by linarith
      have hnum : ‖inner ℂ u v‖ ^ 2 ≤ 0 :=
        (div_nonpos_iff.mp hdiv).resolve_left (fun h ↦ by linarith) |>.1
      have hnorm0 : ‖inner ℂ u v‖ = 0 := by
        nlinarith [norm_nonneg (inner ℂ u v)]
      exact norm_eq_zero.mp hnorm0
  · set u : TauCeti.HardySpace := TauCeti.hardyBasis 0 - mulF p
    set w : TauCeti.HardySpace := mulF (p - q)
    have hdeg_diff : (p - q).degree ≤ (n : WithBot ℕ) :=
      (degree_sub_le _ _).trans (max_le hp hq)
    have hndeg_diff : (p - q).natDegree ≤ n := natDegree_le_of_degree_le hdeg_diff
    have huw : inner ℂ u w = 0 := by
      have hw : w = ∑ j ∈ Finset.range ((p - q).natDegree + 1),
          (p - q).coeff j • mulF (X ^ j) := by
        dsimp [w]
        conv_lhs => rw [poly_eq_sum_smul_X_pow (p - q)]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ map_smul mulF _ _
      rw [hw, inner_sum]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [inner_smul_right, horth j (by have := Finset.mem_range.mp hj; omega), mul_zero]
    have hdecomp : TauCeti.hardyBasis 0 - mulF q = u + w := by
      simp [u, w, map_sub]
    have hsq : ‖u‖ ^ 2 ≤ ‖u + w‖ ^ 2 := by
      rw [norm_add_sq (𝕜 := ℂ) u w, huw, map_zero]
      nlinarith [norm_nonneg w]
    rw [hdecomp]
    nlinarith [norm_nonneg u, norm_nonneg (u + w)]

/-- Explicit closed form of the `n`-th Optimal Polynomial Approximant in terms of the reversed
monic OPUC `Polynomial.opucPhiStar μ n`, its squared norm `Polynomial.opucNormSq μ n`, and
`f0 = f(0)` for a normalized circle measure `μ`:
`p_n(z) = (conj(f(0)) / ‖Φ_n‖_μ^2) * Φ_n^*(z)`. -/
def opaPoly (μ : Measure Circle) (f0 : ℂ) (n : ℕ) : ℂ[X] :=
  C (starRingEnd ℂ f0 / (opucNormSq μ n : ℂ)) * opucPhiStar μ n

/-- Definitional unfolding of `opaPoly`. -/
theorem opaPoly_def (μ : Measure Circle) (f0 : ℂ) (n : ℕ) :
    opaPoly μ f0 n =
      C (starRingEnd ℂ f0 / (opucNormSq μ n : ℂ)) * opucPhiStar μ n :=
  (rfl)

/-- `opaPoly μ f0 n` has degree at most `n`. -/
theorem degree_opaPoly_le (μ : Measure Circle) (f0 : ℂ) (n : ℕ) :
    (opaPoly μ f0 n).degree ≤ (n : WithBot ℕ) := by
  calc
    (opaPoly μ f0 n).degree
        ≤ (C (starRingEnd ℂ f0 / (opucNormSq μ n : ℂ))).degree +
            (opucPhiStar μ n).degree := degree_mul_le _ _
    _ ≤ 0 + (n : WithBot ℕ) := add_le_add degree_C_le (degree_opucPhiStar_le μ n)
    _ = (n : WithBot ℕ) := zero_add _

/-- Whenever `mulF` represents multiplication by `f` in `TauCeti.HardySpace` with normalized
boundary circle measure `μ` (`⟪mulF p, mulF q⟫ = circlePolyInner μ q p` and
`⟪1, mulF (X^j)⟫ = δ_{j,0} f(0)`), `opaPoly μ f0 n` is an Optimal Polynomial Approximant of
degree `≤ n`. -/
theorem isOPA_opaPoly (mulF : ℂ[X] →ₗ[ℂ] TauCeti.HardySpace) {μ : Measure Circle}
    [IsFiniteMeasure μ] (hsupp : μ.support.Infinite) (f0 : ℂ)
    (hinner : ∀ p q : ℂ[X],
      inner ℂ (mulF p) (mulF q) = circlePolyInner μ q p)
    (h0 : ∀ j : ℕ,
      inner ℂ (TauCeti.hardyBasis 0) (mulF (X ^ j)) = if j = 0 then f0 else 0)
    (n : ℕ) :
    IsOPA mulF n (opaPoly μ f0 n) := by
  rw [isOPA_iff_orthog]
  refine ⟨degree_opaPoly_le μ f0 n, fun j hj ↦ ?_⟩
  rw [inner_sub_left, h0 j]
  set c : ℂ := starRingEnd ℂ f0 / (opucNormSq μ n : ℂ)
  have hmul : mulF (opaPoly μ f0 n) = c • mulF (opucPhiStar μ n) := by
    rw [opaPoly_def, ← smul_eq_C_mul, map_smul]
  rw [hmul, inner_smul_left, hinner]
  have hnorm_ne : (opucNormSq μ n : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (opucNormSq_pos hsupp n).ne'
  rcases eq_or_ne j 0 with rfl | hj0
  · simp only [↓reduceIte, pow_zero]
    have hstar_one : circlePolyInner μ (opucPhiStar μ n) 1 = (opucNormSq μ n : ℂ) := by
      have hself_im : (circlePolyInner μ (opucPhi μ n) (opucPhi μ n)).im = 0 := by
        have hconj := circlePolyInner_conj_symm μ (opucPhi μ n) (opucPhi μ n)
        have him := congrArg Complex.im hconj
        simp only [Complex.conj_im] at him
        linarith
      have hself : circlePolyInner μ (opucPhiStar μ n) (opucPhiStar μ n) =
          (opucNormSq μ n : ℂ) := by
        rw [circlePolyInner_opucPhiStar_self, opucNormSq_def]
        exact Complex.ext rfl hself_im
      have hdiff : opucPhiStar μ n - 1 =
          ∑ k ∈ Finset.Ico 1 (n + 1), C ((opucPhiStar μ n).coeff k) * X ^ k := by
        ext k
        rw [coeff_sub, finsetSum_coeff]
        simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
          Finset.mem_Ico]
        split_ifs with hk
        · rw [coeff_one, ite_eq_right (by omega), sub_zero]
        · rcases eq_or_ne k 0 with rfl | hk0
          · rw [coeff_zero_eq_eval_zero, eval_zero_opucPhiStar,
              AddMonoidAlgebra.coeff_one_zero, sub_self]
          · have hk_gt : n < k := by omega
            have hgt : (n : WithBot ℕ) < (k : WithBot ℕ) := WithBot.coe_lt_coe.mpr hk_gt
            rw [coeff_eq_zero_of_degree_lt (lt_of_le_of_lt (degree_opucPhiStar_le μ n) hgt),
              coeff_one, ite_eq_right hk0, sub_self]
      have horth : circlePolyInner μ (opucPhiStar μ n) (opucPhiStar μ n - 1) = 0 := by
        rw [hdiff, circlePolyInner_sum_right]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hk_mem := Finset.mem_Ico.mp hk
        rw [circlePolyInner_C_mul_right,
          opucPhiStar_orthog_X_pow hsupp n hk_mem.1 (Nat.lt_succ_iff.mp hk_mem.2), mul_zero]
      rw [circlePolyInner_sub_right, sub_eq_zero] at horth
      rw [← horth, hself]
    have hone_star : circlePolyInner μ 1 (opucPhiStar μ n) = (opucNormSq μ n : ℂ) := by
      rw [← circlePolyInner_conj_symm, hstar_one, Complex.conj_ofReal]
    rw [hone_star]
    have hconj_c : starRingEnd ℂ c = f0 / (opucNormSq μ n : ℂ) := by
      dsimp [c]
      simp only [map_div₀, Complex.conj_ofReal, starRingEnd_self_apply]
    rw [hconj_c]
    field_simp [hnorm_ne]
    ring
  · have horth_j : circlePolyInner μ (X ^ j) (opucPhiStar μ n) = 0 := by
      rw [← circlePolyInner_conj_symm,
        opucPhiStar_orthog_X_pow hsupp n (Nat.pos_of_ne_zero hj0) hj, map_zero]
    rw [ite_eq_right hj0, horth_j, mul_zero, sub_zero]

/-- Uniqueness of the Optimal Polynomial Approximant when `mulF` is injective on `ℂ[X]`. -/
theorem isOPA_unique (mulF : ℂ[X] →ₗ[ℂ] TauCeti.HardySpace)
    (hinj : Function.Injective mulF) {n : ℕ} {p q : ℂ[X]}
    (hp : IsOPA mulF n p) (hq : IsOPA mulF n q) :
    p = q := by
  have hp' := (isOPA_iff_orthog mulF n p).mp hp
  have hq' := (isOPA_iff_orthog mulF n q).mp hq
  have hdeg : (p - q).degree ≤ (n : WithBot ℕ) :=
    (degree_sub_le _ _).trans (max_le hp'.1 hq'.1)
  have horth_diff : inner ℂ (mulF (p - q)) (mulF (p - q)) = 0 := by
    have hw : mulF (p - q) = ∑ j ∈ Finset.range ((p - q).natDegree + 1),
        (p - q).coeff j • mulF (X ^ j) := by
      conv_lhs => rw [poly_eq_sum_smul_X_pow (p - q)]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ map_smul mulF _ _
    conv_lhs => rhs; rw [hw]
    rw [inner_sum]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_le : j ≤ n := by
      have h1 := Finset.mem_range.mp hj
      have h2 := natDegree_le_of_degree_le hdeg
      omega
    have h1 := hp'.2 j hj_le
    have h2 := hq'.2 j hj_le
    have hsub_inner : inner ℂ (mulF (p - q)) (mulF (X ^ j)) = 0 := by
      rw [map_sub]
      have h3 : inner ℂ (TauCeti.hardyBasis 0 - mulF q - (TauCeti.hardyBasis 0 - mulF p))
          (mulF (X ^ j)) = 0 := by
        rw [inner_sub_left, h2, h1, sub_zero]
      simpa [sub_sub_sub_cancel_left] using h3
    rw [inner_smul_right, hsub_inner, mul_zero]
  have hzero : mulF (p - q) = mulF 0 := by
    rw [map_zero]
    exact inner_self_eq_zero.mp horth_diff
  exact sub_eq_zero.mp (hinj hzero)

/-- When `f(0) ≠ 0` and `μ` has infinite support, every root of `opaPoly μ f0 n` lies strictly
outside the closed unit disk (`1 < ‖z‖`). -/
theorem opaPoly_eval_ne_zero_of_norm_le_one {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) {f0 : ℂ} (hf0 : f0 ≠ 0) (n : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (opaPoly μ f0 n).eval z ≠ 0 := by
  rw [opaPoly_def, eval_mul, eval_C]
  refine mul_ne_zero ?_ (opucPhiStar_eval_ne_zero_of_norm_le_one hsupp n hz)
  refine div_ne_zero ((map_ne_zero (starRingEnd ℂ)).mpr hf0)
    (Complex.ofReal_ne_zero.mpr (opucNormSq_pos hsupp n).ne')

/-- Isometric identification of `TauCeti.HardySpace` inner products on polynomials with
`circlePolyInner` against the normalized arc-length measure `circleDensityMeasure (fun _ ↦ 1)`. -/
theorem inner_polyToHardy_eq_circlePolyInner (p q : ℂ[X]) :
    inner ℂ (polyToHardy p) (polyToHardy q) =
      circlePolyInner (TauCeti.circleDensityMeasure fun _ ↦ 1) q p := by
  have : IsFiniteMeasure (TauCeti.circleDensityMeasure fun _ ↦ (1 : ℝ)) :=
    TauCeti.isFiniteMeasure_circleDensityMeasure (circleIntegrable_const 1 0 1)
  rw [polyToHardy_def p, polyToHardy_def q, sum_inner]
  have h1 : ∀ k ∈ Finset.range (p.natDegree + 1),
      inner ℂ (p.coeff k • TauCeti.hardyBasis k)
        (∑ m ∈ Finset.range (q.natDegree + 1), q.coeff m • TauCeti.hardyBasis m) =
      ∑ m ∈ Finset.range (q.natDegree + 1),
        q.coeff m * starRingEnd ℂ (p.coeff k) * (if k = m then (1 : ℂ) else 0) := by
    intro k _
    rw [inner_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [inner_smul_left, inner_smul_right,
      orthonormal_iff_ite.mp TauCeti.hardyBasis.orthonormal k m]
    ring
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have hq : q = ∑ m ∈ Finset.range (q.natDegree + 1), C (q.coeff m) * X ^ m := by
    conv_lhs => rw [poly_eq_sum_smul_X_pow q]
    refine Finset.sum_congr rfl fun m _ ↦ smul_eq_C_mul _
  have hp : p = ∑ k ∈ Finset.range (p.natDegree + 1), C (p.coeff k) * X ^ k := by
    conv_lhs => rw [poly_eq_sum_smul_X_pow p]
    refine Finset.sum_congr rfl fun k _ ↦ smul_eq_C_mul _
  conv_rhs => rw [hq, hp, circlePolyInner_sum_left]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [circlePolyInner_sum_right]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [circlePolyInner_C_mul_left, circlePolyInner_C_mul_right,
    circlePolyInner_circleDensityMeasure_one_X_pow]
  by_cases hkm : k = m
  · subst hkm; simp
  · simp [hkm, Ne.symm hkm]

/-- Polynomial-weight density identity for `circlePolyInner`:
`circlePolyInner (circleDensityMeasure (|f|^2)) p q` equals
`circlePolyInner (circleDensityMeasure 1) (f * p) (f * q)`. -/
theorem circlePolyInner_circleDensityMeasure_normSq_eval (f p q : ℂ[X]) :
    circlePolyInner (TauCeti.circleDensityMeasure fun z ↦ ‖f.eval z‖ ^ 2) p q =
      circlePolyInner (TauCeti.circleDensityMeasure fun _ ↦ 1) (f * p) (f * q) := by
  have hφc : Continuous fun z : ℂ ↦ ‖f.eval z‖ ^ 2 := (f.continuous.norm).pow 2
  have hφ0 : ∀ z ∈ Metric.sphere (0 : ℂ) 1, 0 ≤ ‖f.eval z‖ ^ 2 := fun _ _ ↦ sq_nonneg _
  rw [circlePolyInner_def, circlePolyInner_def,
    TauCeti.integral_circleDensityMeasure (E := ℂ)
      (hφc.comp (continuous_circleMap 0 1)).aestronglyMeasurable hφ0
      (fun ζ ↦ p.eval ζ * starRingEnd ℂ (q.eval ζ)),
    TauCeti.integral_circleDensityMeasure (E := ℂ)
      continuous_const.aestronglyMeasurable (fun _ _ ↦ zero_le_one)
      (fun ζ ↦ (f * p).eval ζ * starRingEnd ℂ ((f * q).eval ζ))]
  congr 1
  ext ζ
  simp only [Complex.real_smul, Complex.ofReal_one, one_mul, eval_mul, map_mul]
  have hnorm : ((‖f.eval ζ‖ ^ 2 : ℝ) : ℂ) = f.eval ζ * starRingEnd ℂ (f.eval ζ) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  rw [hnorm]
  ring

/-- Inner product of polynomial multiples `f * p` and `f * q` in `TauCeti.HardySpace` via
`circlePolyInner` against the weighted measure `circleDensityMeasure (fun z ↦ ‖f.eval z‖ ^ 2)`. -/
theorem inner_polyToHardy_mul_eq_circlePolyInner (f p q : ℂ[X]) :
    inner ℂ (polyToHardy (f * p)) (polyToHardy (f * q)) =
      circlePolyInner (TauCeti.circleDensityMeasure fun z ↦ ‖f.eval z‖ ^ 2) q p := by
  rw [inner_polyToHardy_eq_circlePolyInner, circlePolyInner_circleDensityMeasure_normSq_eval]

/-- Inner product of `TauCeti.hardyBasis 0` with `polyToHardy (f * X ^ j)`. -/
theorem inner_hardyBasis_zero_polyToHardy_mul_X_pow (f : ℂ[X]) (j : ℕ) :
    inner ℂ (TauCeti.hardyBasis 0) (polyToHardy (f * X ^ j)) =
      if j = 0 then f.eval 0 else 0 := by
  rw [← polyToHardy_one, inner_polyToHardy_eq_circlePolyInner]
  have h0 : circlePolyInner (TauCeti.circleDensityMeasure fun _ ↦ 1) (f * X ^ j) 1 =
      (f * X ^ j).coeff 0 := by
    have : IsFiniteMeasure (TauCeti.circleDensityMeasure fun _ ↦ (1 : ℝ)) :=
      TauCeti.isFiniteMeasure_circleDensityMeasure (circleIntegrable_const 1 0 1)
    have hfX : f * X ^ j =
        ∑ k ∈ Finset.range ((f * X ^ j).natDegree + 1), C ((f * X ^ j).coeff k) * X ^ k := by
      conv_lhs => rw [poly_eq_sum_smul_X_pow (f * X ^ j)]
      refine Finset.sum_congr rfl fun k _ ↦ smul_eq_C_mul _
    conv_lhs => rw [hfX, circlePolyInner_sum_left]
    simp only [circlePolyInner_C_mul_left, ← pow_zero (X : ℂ[X]),
      circlePolyInner_circleDensityMeasure_one_X_pow, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with h
    · rfl
    · omega
  rw [h0]
  rcases eq_or_ne j 0 with rfl | hj0
  · simp [coeff_zero_eq_eval_zero]
  · rw [ite_eq_right hj0, coeff_mul_X_pow']
    simp [hj0]

/-- For every nonzero polynomial `f : ℂ[X]`, `circleDensityMeasure (fun z ↦ ‖f.eval z‖ ^ 2)` has
infinite support on `Circle`. -/
theorem infinite_support_circleDensityMeasure_normSq_eval {f : ℂ[X]} (hf : f ≠ 0) :
    (TauCeti.circleDensityMeasure fun z ↦ ‖f.eval z‖ ^ 2).support.Infinite := by
  have hφc : Continuous fun z : ℂ ↦ ‖f.eval z‖ ^ 2 := (f.continuous.norm).pow 2
  have hφ0 : ∀ z ∈ Metric.sphere (0 : ℂ) 1, 0 ≤ ‖f.eval z‖ ^ 2 := fun _ _ ↦ sq_nonneg _
  have hcirc_inf : (Set.univ : Set Circle).Infinite := by
    have h1 := infinite_support_circleDensityMeasure continuous_const
      (fun _ _ ↦ zero_lt_one)
    exact h1.mono (Set.subset_univ _)
  have hroots_fin : {z : Circle | f.eval (z : ℂ) = 0}.Finite := by
    have hsub : {z : Circle | f.eval (z : ℂ) = 0} ⊆
        Circle.coeHom ⁻¹' (f.roots.toFinset : Set ℂ) := fun z hz ↦ by
      change f.eval (z : ℂ) = 0 at hz
      rw [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset, mem_roots hf, IsRoot.def]
      exact hz
    exact (f.roots.toFinset.finite_toSet.preimage Circle.coe_injective.injOn).subset hsub
  refine (hcirc_inf.sdiff hroots_fin).mono fun z hz ↦ ?_
  have hz_ne : f.eval (z : ℂ) ≠ 0 := hz.2
  have hz_pos : 0 < ‖f.eval (z : ℂ)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz_ne)
  exact mem_support_circleDensityMeasure_of_pos hφc hφ0 hz_pos

/-- Multiplication by a nonzero polynomial `f` followed by `polyToHardy` is injective on `ℂ[X]`. -/
theorem polyToHardy_mulLeft_injective {f : ℂ[X]} (hf : f ≠ 0) :
    Function.Injective (polyToHardy.comp (LinearMap.mulLeft ℂ f)) := by
  intro p q hpq
  have hfpq : f * p = f * q := polyToHardy_injective hpq
  exact mul_left_cancel₀ hf hfpq

/-- For a nonzero polynomial `f : ℂ[X]`, `p` is the unique `n`-th Optimal Polynomial Approximant
to `1 / f` in `TauCeti.HardySpace` iff
`p = opaPoly (TauCeti.circleDensityMeasure fun z ↦ ‖f.eval z‖ ^ 2) (f.eval 0) n`. -/
theorem isOPA_polyMul_eq_opaPoly {f : ℂ[X]} (hf : f ≠ 0) (n : ℕ) (p : ℂ[X]) :
    IsOPA (polyToHardy.comp (LinearMap.mulLeft ℂ f)) n p ↔
      p = opaPoly (TauCeti.circleDensityMeasure fun z ↦ ‖f.eval z‖ ^ 2) (f.eval 0) n := by
  let μ := TauCeti.circleDensityMeasure fun z ↦ ‖f.eval z‖ ^ 2
  have hcont : Continuous fun z : ℂ ↦ ‖f.eval z‖ ^ 2 := (f.continuous.norm).pow 2
  have : IsFiniteMeasure μ := TauCeti.isFiniteMeasure_circleDensityMeasure
    ((hcont.comp (continuous_circleMap 0 1)).intervalIntegrable 0 (2 * Real.pi))
  have hsupp : μ.support.Infinite := infinite_support_circleDensityMeasure_normSq_eval hf
  have hopa : IsOPA (polyToHardy.comp (LinearMap.mulLeft ℂ f)) n (opaPoly μ (f.eval 0) n) :=
    isOPA_opaPoly (polyToHardy.comp (LinearMap.mulLeft ℂ f)) hsupp (f.eval 0)
      (fun p q ↦ inner_polyToHardy_mul_eq_circlePolyInner f p q)
      (fun j ↦ inner_hardyBasis_zero_polyToHardy_mul_X_pow f j) n
  exact ⟨fun hp ↦ isOPA_unique _ (polyToHardy_mulLeft_injective hf) hp hopa, fun h ↦ h ▸ hopa⟩

/-! ### Section 2: Electrostatic Equilibrium and Semi-Classical Partner ODE -/

/-- Stieltjes electrostatic equilibrium for `n` distinct unit charges at `z_1, ..., z_n ∈ ℂ` in
the logarithmic external field generated by `N` fixed charges `charge_l ∈ ℝ` at `a_l ∈ ℂ`:
`∑_{j ≠ k} 1 / (z_k - z_j) + ∑_{l=1}^N charge_l / (z_k - a_l) = 0` for all `k`. -/
def IsElectrostaticEquilibrium {n N : ℕ} (z : Fin n → ℂ) (a : Fin N → ℂ)
    (charge : Fin N → ℝ) : Prop :=
  Function.Injective z ∧
    (∀ (k : Fin n) (l : Fin N), z k ≠ a l) ∧
    ∀ k : Fin n,
      (∑ j ∈ Finset.univ.erase k, (z k - z j)⁻¹) +
        ∑ l : Fin N, (charge l : ℂ) / (z k - a l) = 0

/-- Definitional unfolding of `IsElectrostaticEquilibrium`. -/
theorem isElectrostaticEquilibrium_def {n N : ℕ} (z : Fin n → ℂ) (a : Fin N → ℂ)
    (charge : Fin N → ℝ) :
    IsElectrostaticEquilibrium z a charge ↔
      Function.Injective z ∧
        (∀ (k : Fin n) (l : Fin N), z k ≠ a l) ∧
        ∀ k : Fin n,
          (∑ j ∈ Finset.univ.erase k, (z k - z j)⁻¹) +
            ∑ l : Fin N, (charge l : ℂ) / (z k - a l) = 0 :=
  Iff.rfl

private lemma derivative_prod_linear {ι : Type*} [DecidableEq ι] (s : Finset ι) (z : ι → ℂ) :
    (∏ j ∈ s, (X - C (z j))).derivative =
      ∑ j ∈ s, ∏ r ∈ s.erase j, (X - C (z r)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, derivative_mul, derivative_X_sub_C, one_mul, ih,
      Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hja : j ≠ a := fun h ↦ ha (h ▸ hj)
    rw [Finset.erase_insert_of_ne hja.symm, Finset.prod_insert (by simp [ha])]

/-- For a split polynomial `P = C c * ∏ j, (X - C (z j))` (`c ≠ 0`) with distinct roots `z_j`,
the first derivative at `z_k` is `c * ∏_{j ≠ k} (z_k - z_j)`. -/
theorem eval_derivative_split_poly {n : ℕ} {c : ℂ} {z : Fin n → ℂ}
    {P : ℂ[X]} (hP : P = C c * ∏ j : Fin n, (X - C (z j))) (k : Fin n) :
    P.derivative.eval (z k) = c * ∏ j ∈ Finset.univ.erase k, (z k - z j) := by
  rw [hP, derivative_C_mul, derivative_prod_linear, eval_mul, eval_C, eval_finsetSum]
  congr 1
  rw [Finset.sum_eq_single k]
  · simp [eval_prod]
  · intro j _ hjk
    rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩)
      (by simp only [eval_sub, eval_X, eval_C, sub_self])
  · intro hk; exact False.elim (hk (Finset.mem_univ k))

/-- For a split polynomial `P = C c * ∏ j, (X - C (z j))` (`c ≠ 0`) with distinct roots `z_j`,
the second derivative at `z_k` satisfies
`P''(z_k) = 2 * P'(z_k) * ∑_{j ≠ k} (z_k - z_j)⁻¹`. -/
theorem eval_derivative2_split_poly {n : ℕ} {c : ℂ} {z : Fin n → ℂ} (hz : Function.Injective z)
    {P : ℂ[X]} (hP : P = C c * ∏ j : Fin n, (X - C (z j))) (k : Fin n) :
    P.derivative.derivative.eval (z k) =
      2 * P.derivative.eval (z k) * ∑ j ∈ Finset.univ.erase k, (z k - z j)⁻¹ := by
  rw [hP, derivative_C_mul, derivative_C_mul, derivative_prod_linear, derivative_sum,
    eval_mul, eval_C, eval_finsetSum]
  simp only [derivative_prod_linear, eval_finsetSum, eval_prod, eval_sub, eval_X, eval_C]
  have h1 : ∀ j ∈ Finset.univ,
      (∑ r ∈ Finset.univ.erase j, ∏ m ∈ (Finset.univ.erase j).erase r, (z k - z m)) =
      if j = k then
        ∑ r ∈ Finset.univ.erase k, ∏ m ∈ (Finset.univ.erase k).erase r, (z k - z m)
      else
        ∏ m ∈ (Finset.univ.erase j).erase k, (z k - z m) := by
    intro j _
    split_ifs with hjk
    · subst hjk; rfl
    · rw [Finset.sum_eq_single k]
      · intro r hr hrk
        exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hrk.symm,
          Finset.mem_erase.mpr ⟨Ne.symm hjk, Finset.mem_univ k⟩⟩) (by simp)
      · intro hk_not
        exact False.elim (hk_not (Finset.mem_erase.mpr ⟨Ne.symm hjk, Finset.mem_univ k⟩))
  rw [Finset.sum_congr rfl h1, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
    ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]
  have herase_symm : ∀ j ∈ Finset.univ.erase k,
      (Finset.univ.erase j).erase k = (Finset.univ.erase k).erase j := fun j _ ↦ by
    ext m; simp [and_comm]
  have hsum2 : (∑ j ∈ Finset.univ.erase k,
      if j = k then
        ∑ r ∈ Finset.univ.erase k, ∏ m ∈ (Finset.univ.erase k).erase r, (z k - z m)
      else
        ∏ m ∈ (Finset.univ.erase j).erase k, (z k - z m)) =
      ∑ j ∈ Finset.univ.erase k, ∏ m ∈ (Finset.univ.erase k).erase j, (z k - z m) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim ((Finset.mem_erase.mp hj).1 h)]
    exact Finset.prod_congr (herase_symm j hj) (fun _ _ ↦ rfl)
  rw [hsum2, ← two_mul]
  have hterm : ∀ j ∈ Finset.univ.erase k,
      ∏ m ∈ (Finset.univ.erase k).erase j, (z k - z m) =
        (∏ m ∈ Finset.univ.erase k, (z k - z m)) * (z k - z j)⁻¹ := by
    intro j hj
    have hne : z k - z j ≠ 0 := sub_ne_zero.mpr fun h ↦ (Finset.mem_erase.mp hj).1 (hz h).symm
    have hprod := Finset.mul_prod_erase (Finset.univ.erase k) (fun m ↦ z k - z m) hj
    calc ∏ m ∈ (Finset.univ.erase k).erase j, (z k - z m)
        = ((z k - z j) * ∏ m ∈ (Finset.univ.erase k).erase j, (z k - z m)) * (z k - z j)⁻¹ := by
          field_simp [hne]
      _ = (∏ m ∈ Finset.univ.erase k, (z k - z m)) * (z k - z j)⁻¹ := by rw [hprod]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hderiv1 : (∑ j ∈ Finset.univ, ∏ r ∈ Finset.univ.erase j, (z k - z r)) =
      ∏ r ∈ Finset.univ.erase k, (z k - z r) := by
    rw [Finset.sum_eq_single k]
    · intro j _ hjk
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩) (by simp)
    · intro hk; exact False.elim (hk (Finset.mem_univ k))
  simp only [eval_mul, eval_C, eval_finsetSum, eval_prod, eval_sub, eval_X, hderiv1]
  ring

/-- Stieltjes logarithmic-derivative identity at simple zeros (`\eqref{gradient}`):
`P''(z_k) / (2 * P'(z_k)) = ∑_{j ≠ k} (z_k - z_j)⁻¹`. -/
theorem sum_inv_sub_eq_deriv2_div_two_deriv {n : ℕ} {c : ℂ} (hc : c ≠ 0) {z : Fin n → ℂ}
    (hz : Function.Injective z) {P : ℂ[X]} (hP : P = C c * ∏ j : Fin n, (X - C (z j)))
    (k : Fin n) :
    ∑ j ∈ Finset.univ.erase k, (z k - z j)⁻¹ =
      P.derivative.derivative.eval (z k) / (2 * P.derivative.eval (z k)) := by
  have h1 := eval_derivative_split_poly hP k
  have h2 := eval_derivative2_split_poly hz hP k
  have hp_ne : P.derivative.eval (z k) ≠ 0 := by
    rw [h1]
    refine mul_ne_zero hc (Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_)
    exact sub_ne_zero.mpr fun h ↦ (Finset.mem_erase.mp hj).1 (hz h).symm
  rw [h2]
  field_simp [hp_ne]

/-- Logarithmic derivative of a split polynomial `S = C c * ∏ r, (X - C (s r))` away from its
roots: `S'(z) / S(z) = ∑ r, (z - s_r)⁻¹`. -/
theorem eval_derivative_div_eval_split_poly {M : ℕ} {c : ℂ} (hc : c ≠ 0) {s : Fin M → ℂ}
    {S : ℂ[X]} (hS : S = C c * ∏ r : Fin M, (X - C (s r))) {z : ℂ} (hzs : ∀ r, z ≠ s r) :
    S.derivative.eval z / S.eval z = ∑ r : Fin M, (z - s r)⁻¹ := by
  rw [hS, derivative_C_mul, derivative_prod_linear]
  simp only [eval_mul, eval_C, eval_finsetSum, eval_prod, eval_sub, eval_X]
  rw [mul_div_mul_left _ _ hc, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hne : z - s r ≠ 0 := sub_ne_zero.mpr (hzs r)
  have hfac := Finset.mul_prod_erase Finset.univ (fun m ↦ z - s m) (Finset.mem_univ r)
  calc (∏ m ∈ Finset.univ.erase r, (z - s m)) * (∏ m : Fin M, (z - s m))⁻¹
      = (∏ m ∈ Finset.univ.erase r, (z - s m)) *
          ((z - s r) * ∏ m ∈ Finset.univ.erase r, (z - s m))⁻¹ := by rw [hfac]
    _ = (z - s r)⁻¹ := by
          have hsub_ne : (∏ m ∈ Finset.univ.erase r, (z - s m)) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun m _ ↦ sub_ne_zero.mpr (hzs m)
          field_simp [hne, hsub_ne]

/-- Stieltjes-type electrostatic force balance (`\eqref{Smodel}`) deduced from the second-order
differential equation `A * S * y'' + ((A' + B) * S - A * S') * y' + V * y = 0` at every simple
zero `z_k` of `y` with `A(z_k) ≠ 0` and `S(z_k) ≠ 0`. -/
theorem electrostatic_of_partner_ode {n : ℕ} {c : ℂ} (hc : c ≠ 0) {z : Fin n → ℂ}
    (hz : Function.Injective z) {A B S V y : ℂ[X]}
    (hy : y = C c * ∏ j : Fin n, (X - C (z j)))
    (hode : A * S * y.derivative.derivative +
      ((A.derivative + B) * S - A * S.derivative) * y.derivative + V * y = 0)
    (k : Fin n) (hA : A.eval (z k) ≠ 0) (hS : S.eval (z k) ≠ 0) :
    (∑ j ∈ Finset.univ.erase k, (z k - z j)⁻¹) +
      (A.derivative.eval (z k) + B.eval (z k)) / (2 * A.eval (z k)) -
      S.derivative.eval (z k) / (2 * S.eval (z k)) = 0 := by
  have hy_root : y.eval (z k) = 0 := by
    rw [hy, eval_mul, eval_prod]
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ k)
      (by simp only [eval_sub, eval_X, eval_C, sub_self]))
  have hyp_ne : y.derivative.eval (z k) ≠ 0 := by
    rw [eval_derivative_split_poly hy k]
    refine mul_ne_zero hc (Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_)
    exact sub_ne_zero.mpr fun h ↦ (Finset.mem_erase.mp hj).1 (hz h).symm
  have heval := congrArg (eval (z k)) hode
  simp only [eval_add, eval_mul, eval_sub, eval_zero, hy_root, mul_zero, add_zero] at heval
  rw [sum_inv_sub_eq_deriv2_div_two_deriv hc hz hy k]
  have h2A : (2 : ℂ) * A.eval (z k) ≠ 0 := mul_ne_zero two_ne_zero hA
  have h2S : (2 : ℂ) * S.eval (z k) ≠ 0 := mul_ne_zero two_ne_zero hS
  have h2yp : (2 : ℂ) * y.derivative.eval (z k) ≠ 0 := mul_ne_zero two_ne_zero hyp_ne
  field_simp [h2A, h2S, h2yp]
  linear_combination heval

end Papers.arxiv_2507_15488
