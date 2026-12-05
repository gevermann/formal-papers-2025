module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aristides Kontogeorgis, Orestis Lygdas, "On
   the de Rham cohomology of cyclic covers", arXiv:2511.19696, https://arxiv.org/abs/2511.19696.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.IsAlgClosed.Basic.Characterization
public import Papers.arxiv_2511_19696.TwoChartSections
public import TauCeti.FieldTheory.FunctionField.Divisor.Conorm
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Basic
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
public import TauCeti.FieldTheory.Kummer.Cyclic
import TauCeti.FieldTheory.FunctionField.Different.Radical
import TauCeti.FieldTheory.FunctionField.Divisor.RatFunc
import TauCeti.FieldTheory.FunctionField.Place.Degree
import TauCeti.FieldTheory.FunctionField.Place.Extension.Fibre
import TauCeti.FieldTheory.FunctionField.Place.Extension.Fundamental
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.RatFunc.Automorphism

/-!
# Kummer Cover Parameters, Principal Divisors, and Chart Regularity

This module formalizes the Kummer cover setup, branch-point arithmetic, ramification indices,
fibre counts, principal divisors `(x)`, `(y)`, `(y^μ / g_μ(x))`, and chart regularity lemmas on
`U₀`, `U_∞`, and `U₀ ∩ U_∞` for `arXiv:2511.19696` ("On the de Rham cohomology of cyclic covers").
All theorems rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.«arxiv-2511.19696».KummerCover`: bundle for a Kummer cover `y^n = f(x)` over `k(x)`
  with `n ∣ deg f`, distinct branch points `ρ_i`, and irreducibility condition `hirr`.
* `Papers.«arxiv-2511.19696».KummerCover.gIdx`, `eIdx`, `tBase`, `lambdaIdx`, `mCoeff`,
  `upsilonCoeff`, `gPoly`, `tCoeff`: section-level ramification and exponent arithmetic.
* `Papers.«arxiv-2511.19696».KummerCover.extraEl`, `ord_extraEl_*`, `principal_x_eq`,
  `principal_y_eq`, `principal_extraEl_eq`: the element `y^μ / g_μ(x)`, its valuations and
  principal divisors, and regularity on `U₀`, `U_∞`, and `U₀ ∩ U_∞`.

## Source correspondence

* `DeRhamCohomologyCyclicCovers-Part1.tex` (§2.1 L304–364, §2.2 L371–379, §2.3 L550–612).
-/

public section

open AlgebraicGeometry Polynomial TauCeti
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.twoChartModel
open scoped IntermediateField

namespace Papers.arxiv_2511_19696

section KummerCoverBasic

universe u

/-- A Kummer cover `y^n = ∏ i, (x - ρ_i)^{l_i}` of the projective line over `k`, unramified
above `∞` (`n ∣ ∑ l_i`), with distinct branch points `ρ_i` and prime-exponent nondegeneracy. -/
structure KummerCover (k F : Type u) [Field k] [Field F]
    [Algebra k F] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] where
  /-- Degree `n ≥ 1` of the cyclic Kummer cover (`(n : k) ≠ 0`). -/
  n : ℕ
  /-- Number `r` of finite branch points in `𝔸¹(k)`. -/
  r : ℕ
  /-- Distinct finite branch points `ρ₁, …, ρ_r ∈ k`. -/
  ρ : Fin r → k
  /-- Exponents `l₁, …, l_r ≥ 1` with `n ∣ ∑ l_i`. -/
  l : Fin r → ℕ
  /-- Kummer generator `y ∈ F` satisfying `y^n = ∏ (x - ρ_i)^{l_i}`. -/
  y : F
  hn_pos : 0 < n
  hn_char : (n : k) ≠ 0
  hρ_inj : Function.Injective ρ
  hl_pos : ∀ i, 0 < l i
  hl_dvd : n ∣ ∑ i, l i
  hirr : ∀ p : ℕ, p.Prime → p ∣ n → ∃ i, ¬ p ∣ l i
  hgen : (RatFunc k)⟮y⟯ = ⊤
  hy : y ^ n = algebraMap (RatFunc k) F
    (algebraMap k[X] (RatFunc k) (∏ i, (X - C (ρ i)) ^ l i))

namespace KummerCover

variable {k F : Type u} [Field k] [Field F]
variable [Algebra k F] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
variable (K : KummerCover k F)

/-- The defining polynomial `f(X) = ∏ i, (X - ρ_i)^{l_i}` of the Kummer cover. -/
noncomputable def f : k[X] :=
  ∏ i, (X - C (K.ρ i)) ^ K.l i

theorem f_def : K.f = ∏ i, (X - C (K.ρ i)) ^ K.l i := (rfl)

/-- The rational function `u = f(X) ∈ k(X)`. -/
noncomputable def u : RatFunc k :=
  algebraMap k[X] (RatFunc k) K.f

theorem u_def : K.u = algebraMap k[X] (RatFunc k) K.f := (rfl)

/-- The base coordinate `x ∈ F` (`algebraMap (RatFunc k) F RatFunc.X`). -/
noncomputable def x (_K : KummerCover k F) : F :=
  algebraMap (RatFunc k) F RatFunc.X

theorem x_def : K.x = algebraMap (RatFunc k) F RatFunc.X := (rfl)

/-- The finite place `P_i` of `k(X)` corresponding to `X = ρ_i`. -/
noncomputable def branchPlace (i : Fin K.r) : Place k (RatFunc k) :=
  Place.adicOfIrreducible (irreducible_X_sub_C (K.ρ i))

theorem branchPlace_def (i : Fin K.r) :
    K.branchPlace i = Place.adicOfIrreducible (irreducible_X_sub_C (K.ρ i)) := (rfl)

theorem f_ne_zero : K.f ≠ 0 := by
  rw [f_def]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (X_sub_C_ne_zero _)

theorem u_ne_zero : K.u ≠ 0 :=
  RatFunc.algebraMap_ne_zero K.f_ne_zero

theorem f_natDegree : K.f.natDegree = ∑ i, K.l i := by
  rw [f_def, Polynomial.natDegree_prod _ _ fun i _ ↦ pow_ne_zero _ (X_sub_C_ne_zero _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]

theorem x_ne_zero : K.x ≠ 0 := by
  rw [x_def]
  exact (_root_.map_ne_zero _).mpr RatFunc.X_ne_zero

theorem transcendental_x : Transcendental k K.x := by
  rw [x_def]
  exact (transcendental_algebraMap_iff
    (FaithfulSMul.algebraMap_injective (RatFunc k) F)).mpr RatFunc.transcendental_X

theorem y_ne_zero : K.y ≠ 0 := by
  intro hy0
  have h1 := K.hy
  rw [hy0, zero_pow K.hn_pos.ne', ← K.f_def, ← K.u_def, eq_comm, map_eq_zero] at h1
  exact K.u_ne_zero h1

theorem hy_u : K.y ^ K.n = algebraMap (RatFunc k) F K.u := by
  rw [u_def, f_def]
  exact K.hy

theorem algebraMap_polynomial_eq_aeval_x (p : k[X]) :
    algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) p) = Polynomial.aeval K.x p := by
  rw [K.x_def, Polynomial.aeval_algebraMap_apply, RatFunc.aeval_X_left_eq_algebraMap]

theorem branchPlace_injective : Function.Injective K.branchPlace :=
  Place.adicOfIrreducible_X_sub_C_injective.comp K.hρ_inj

theorem branchPlace_ne_infty (i : Fin K.r) : K.branchPlace i ≠ Place.infty k :=
  Place.adicOfIrreducible_ne_infty _

private lemma not_associated_X_sub_C_of_ne {i j : Fin K.r} (hij : j ≠ i) :
    ¬ Associated (X - C (K.ρ i)) (X - C (K.ρ j)) := by
  intro h
  have heq := eq_of_monic_of_associated (monic_X_sub_C (K.ρ i)) (monic_X_sub_C (K.ρ j)) h
  have hev := congrArg (eval (K.ρ j)) heq
  simp only [eval_sub, eval_X, eval_C, sub_self, sub_eq_zero] at hev
  exact hij (K.hρ_inj hev)

theorem ord_branchPlace_prod_X_sub_C_pow (a : Fin K.r → ℕ) (i : Fin K.r) :
    (K.branchPlace i).ord
        (algebraMap k[X] (RatFunc k) (∏ j, (X - C (K.ρ j)) ^ a j)) = (a i : ℤ) := by
  rw [map_prod, Place.ord_prod _ _ fun j _ ↦
    RatFunc.algebraMap_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _))]
  have hterm : ∀ j : Fin K.r,
      (K.branchPlace i).ord (algebraMap k[X] (RatFunc k) ((X - C (K.ρ j)) ^ a j)) =
        if j = i then (a i : ℤ) else 0 := by
    intro j
    rw [map_pow, Place.ord_pow, branchPlace_def, map_sub, RatFunc.algebraMap_X,
      RatFunc.algebraMap_C]
    split_ifs with hij
    · subst hij
      rw [Place.ord_adicOfIrreducible_X_sub_C_self, mul_one]
    · rw [Place.ord_adicOfIrreducible_X_sub_C_of_not_associated _
        (K.not_associated_X_sub_C_of_ne hij), mul_zero]
  simp_rw [hterm]
  simp

theorem ord_ne_prod_X_sub_C_pow (a : Fin K.r → ℕ) {P : Place k (RatFunc k)}
    (hPinf : P ≠ Place.infty k) (hP : ∀ i, P ≠ K.branchPlace i) :
    P.ord (algebraMap k[X] (RatFunc k) (∏ j, (X - C (K.ρ j)) ^ a j)) = 0 := by
  rw [map_prod, Place.ord_prod _ _ fun j _ ↦
    RatFunc.algebraMap_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _))]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [map_pow, Place.ord_pow, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
    Place.ord_X_sub_C_eq_zero_of_ne (K.ρ j) (hP j) hPinf, mul_zero]

theorem ord_infty_prod_X_sub_C_pow (a : Fin K.r → ℕ) :
    (Place.infty k).ord (algebraMap k[X] (RatFunc k) (∏ j, (X - C (K.ρ j)) ^ a j)) =
      -∑ j, (a j : ℤ) := by
  have hdeg : (∏ j, (X - C (K.ρ j)) ^ a j).natDegree = ∑ j, a j := by
    rw [Polynomial.natDegree_prod _ _ fun i _ ↦ pow_ne_zero _ (X_sub_C_ne_zero _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  rw [Place.ord_infty, RatFunc.intDegree_polynomial, hdeg, Nat.cast_sum]

@[simp]
theorem ord_branchPlace_u (i : Fin K.r) : (K.branchPlace i).ord K.u = (K.l i : ℤ) := by
  rw [u_def, f_def]
  exact K.ord_branchPlace_prod_X_sub_C_pow K.l i

theorem ord_u_eq_zero_of_ne {P : Place k (RatFunc k)}
    (hPinf : P ≠ Place.infty k) (hP : ∀ i, P ≠ K.branchPlace i) :
    P.ord K.u = 0 := by
  rw [u_def, f_def]
  exact K.ord_ne_prod_X_sub_C_pow K.l hPinf hP

theorem ord_infty_u : (Place.infty k).ord K.u = -∑ i, (K.l i : ℤ) := by
  rw [u_def, f_def]
  exact K.ord_infty_prod_X_sub_C_pow K.l

theorem n_dvd_ord_u_of_ne {P : Place k (RatFunc k)} (hP : ∀ i, P ≠ K.branchPlace i) :
    (K.n : ℤ) ∣ P.ord K.u := by
  by_cases hPinf : P = Place.infty k
  · rw [hPinf, K.ord_infty_u, ← Nat.cast_sum]
    exact dvd_neg.mpr (Int.natCast_dvd_natCast.mpr K.hl_dvd)
  · rw [K.ord_u_eq_zero_of_ne hPinf hP]
    exact dvd_zero _

section FieldProperties

include K in
theorem finiteDimensional : FiniteDimensional (RatFunc k) F := by
  have hyInt : IsIntegral (RatFunc k) K.y :=
    IsIntegral.of_pow K.hn_pos (K.hy_u ▸ isIntegral_algebraMap)
  have _ := IntermediateField.adjoin.finiteDimensional hyInt
  exact ((IntermediateField.equivOfEq K.hgen).trans
    IntermediateField.topEquiv).toLinearEquiv.finiteDimensional

include K in
theorem isIntegral : Algebra.IsIntegral (RatFunc k) F :=
  have _ := K.finiteDimensional
  Algebra.IsIntegral.of_finite (RatFunc k) F

include K in
theorem finiteDimensional_adjoin_x : FiniteDimensional k⟮K.x⟯ F := by
  have _ := K.finiteDimensional
  have hpos : 0 < Module.finrank k⟮K.x⟯ F := by
    rw [K.x_def, TauCeti.finrank_adjoin_algebraMap_X]
    exact Module.finrank_pos
  exact Module.finite_of_finrank_pos hpos

include K in
theorem isFunctionField : IsFunctionField k F := by
  have _ := K.finiteDimensional
  exact (IsFunctionField.ratFunc k).finite_extension

omit K in
private lemma forall_prime_pow_ne_u_aux (K : KummerCover k F) (p : ℕ) (hp : p.Prime)
    (hpn : p ∣ K.n) (c : RatFunc k) : c ^ p ≠ K.u := by
  intro hc
  obtain ⟨i, hi⟩ := K.hirr p hp hpn
  have hord := congrArg (K.branchPlace i).ord hc
  rw [Place.ord_pow, K.ord_branchPlace_u] at hord
  exact hi (Int.natCast_dvd_natCast.mp ⟨(K.branchPlace i).ord c, hord.symm⟩)

variable [IsAlgClosed k]

theorem exists_isPrimitiveRoot : ∃ ζ : k, IsPrimitiveRoot ζ K.n := by
  have _ : NeZero (K.n : k) := ⟨K.hn_char⟩
  exact IsAlgClosed.exists_isPrimitiveRoot k K.n

theorem X_pow_sub_C_irreducible : Irreducible (X ^ K.n - C K.u) := by
  obtain ⟨ζ, hζ⟩ := K.exists_isPrimitiveRoot
  have hζ' : IsPrimitiveRoot (algebraMap k (RatFunc k) ζ) K.n :=
    hζ.map_of_injective (algebraMap k (RatFunc k)).injective
  have _ : NeZero K.n := ⟨K.hn_pos.ne'⟩
  exact TauCeti.X_pow_sub_C_irreducible_of_isPrimitiveRoot hζ' (K.forall_prime_pow_ne_u_aux)

theorem finrank_eq : Module.finrank (RatFunc k) F = K.n := by
  obtain ⟨ζ, hζ⟩ := K.exists_isPrimitiveRoot
  have hζ' : IsPrimitiveRoot (algebraMap k (RatFunc k) ζ) K.n :=
    hζ.map_of_injective (algebraMap k (RatFunc k)).injective
  exact TauCeti.finrank_eq_of_pow_eq_of_adjoin_eq_top hζ'
    (K.forall_prime_pow_ne_u_aux) K.hy_u K.hgen

include K in
theorem isGalois : IsGalois (RatFunc k) F := by
  obtain ⟨ζ, hζ⟩ := K.exists_isPrimitiveRoot
  have hζ' : IsPrimitiveRoot (algebraMap k (RatFunc k) ζ) K.n :=
    hζ.map_of_injective (algebraMap k (RatFunc k)).injective
  have _ : NeZero K.n := ⟨K.hn_pos.ne'⟩
  exact TauCeti.isGalois_of_pow_eq_of_adjoin_eq_top hζ' K.hy_u K.hgen

include K in
theorem isCyclic : IsCyclic (F ≃ₐ[RatFunc k] F) := by
  obtain ⟨ζ, hζ⟩ := K.exists_isPrimitiveRoot
  have hζ' : IsPrimitiveRoot (algebraMap k (RatFunc k) ζ) K.n :=
    hζ.map_of_injective (algebraMap k (RatFunc k)).injective
  have _ : NeZero K.n := ⟨K.hn_pos.ne'⟩
  exact TauCeti.isCyclic_of_pow_eq_of_adjoin_eq_top hζ' K.hy_u K.hgen

include K in
theorem isSeparable : Algebra.IsSeparable (RatFunc k) F := by
  have _ := K.isGalois
  exact IsGalois.to_isSeparable

theorem isSeparable_adjoin_x : Algebra.IsSeparable k⟮K.x⟯ F := by
  have _ := K.isSeparable
  rw [K.x_def]
  exact TauCeti.isSeparable_adjoin_algebraMap_X_iff.mpr inferInstance

theorem isIntegrallyClosedIn (_K : KummerCover k F) : IsIntegrallyClosedIn k F :=
  isIntegrallyClosedIn_of_isAlgClosed

end FieldProperties

end KummerCover

end KummerCoverBasic

section ArithmeticParameters

universe u

variable {k F : Type u} [Field k] [Field F]
variable [Algebra k F] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
variable (K : KummerCover k F)

namespace KummerCover

/-- `g_i = gcd(n, l_i)`, the number of places above `ρ_i`. -/
def gIdx (i : Fin K.r) : ℕ :=
  Nat.gcd K.n (K.l i)

theorem gIdx_def (i : Fin K.r) : K.gIdx i = Nat.gcd K.n (K.l i) := (rfl)

/-- `e_i = n / g_i`, the ramification index above `ρ_i`. -/
def eIdx (i : Fin K.r) : ℕ :=
  K.n / K.gIdx i

theorem eIdx_def (i : Fin K.r) : K.eIdx i = K.n / K.gIdx i := (rfl)

/-- `λ_i = l_i / g_i`. -/
def lambdaIdx (i : Fin K.r) : ℕ :=
  K.l i / K.gIdx i

theorem lambdaIdx_def (i : Fin K.r) : K.lambdaIdx i = K.l i / K.gIdx i := (rfl)

/-- `t = (∑ i, l_i) / n`. -/
def tBase : ℕ :=
  (∑ i, K.l i) / K.n

theorem tBase_def : K.tBase = (∑ i, K.l i) / K.n := (rfl)

/-- Zero-locus exponent `l_0`: `l_i` if `ρ_i = 0`, else `n`. -/
noncomputable def lZero : ℕ :=
  @dite _ (∃ i, K.ρ i = 0) (Classical.propDecidable _) (fun h ↦ K.l h.choose) fun _ ↦ K.n

/-- Number `g_0 = gcd(n, l_0)` of places above `0`. -/
noncomputable def gZero : ℕ :=
  Nat.gcd K.n K.lZero

theorem gZero_def : K.gZero = Nat.gcd K.n K.lZero := (rfl)

/-- Ramification index `e_0 = n / g_0` above `0`. -/
noncomputable def eZero : ℕ :=
  K.n / K.gZero

theorem eZero_def : K.eZero = K.n / K.gZero := (rfl)

/-- `m_i^(μ) = ⌊μ λ_i / e_i⌋`. -/
def mCoeff (μ : ℕ) (i : Fin K.r) : ℕ :=
  (μ * K.lambdaIdx i) / K.eIdx i

theorem mCoeff_def (μ : ℕ) (i : Fin K.r) :
    K.mCoeff μ i = (μ * K.lambdaIdx i) / K.eIdx i := (rfl)

/-- `υ_i^(μ) = (μ λ_i) mod e_i`. -/
def upsilonCoeff (μ : ℕ) (i : Fin K.r) : ℕ :=
  (μ * K.lambdaIdx i) % K.eIdx i

theorem upsilonCoeff_def (μ : ℕ) (i : Fin K.r) :
    K.upsilonCoeff μ i = (μ * K.lambdaIdx i) % K.eIdx i := (rfl)

/-- `g_μ(X) = ∏ i, (X - ρ_i)^{m_i^(μ)}`. -/
noncomputable def gPoly (μ : ℕ) : k[X] :=
  ∏ i, (X - C (K.ρ i)) ^ K.mCoeff μ i

theorem gPoly_def (μ : ℕ) : K.gPoly μ = ∏ i, (X - C (K.ρ i)) ^ K.mCoeff μ i := (rfl)

/-- `t^(μ) = (∑ i, g_i υ_i^(μ)) / n`. -/
def tCoeff (μ : ℕ) : ℕ :=
  (∑ i, K.gIdx i * K.upsilonCoeff μ i) / K.n

theorem tCoeff_def (μ : ℕ) : K.tCoeff μ = (∑ i, K.gIdx i * K.upsilonCoeff μ i) / K.n := (rfl)

/-- `I^(μ) = {i | υ_i^(μ) ≠ 0}`. -/
def branchSet (μ : ℕ) : Finset (Fin K.r) :=
  Finset.univ.filter fun i ↦ K.upsilonCoeff μ i ≠ 0

theorem branchSet_def (μ : ℕ) :
    K.branchSet μ = Finset.univ.filter fun i ↦ K.upsilonCoeff μ i ≠ 0 := (rfl)

@[simp]
theorem mem_branchSet_iff {μ : ℕ} {i : Fin K.r} :
    i ∈ K.branchSet μ ↔ K.upsilonCoeff μ i ≠ 0 := by
  rw [branchSet_def, Finset.mem_filter]
  simp

/-- `φ_μ(X) = ∏ i, (X - ρ_i)^{g_i υ_i^(μ)}`. -/
noncomputable def phiPoly (μ : ℕ) : k[X] :=
  ∏ i, (X - C (K.ρ i)) ^ (K.gIdx i * K.upsilonCoeff μ i)

theorem phiPoly_def (μ : ℕ) :
    K.phiPoly μ = ∏ i, (X - C (K.ρ i)) ^ (K.gIdx i * K.upsilonCoeff μ i) := (rfl)

theorem gIdx_pos (i : Fin K.r) : 0 < K.gIdx i :=
  Nat.gcd_pos_of_pos_left _ K.hn_pos

theorem gIdx_dvd_n (i : Fin K.r) : K.gIdx i ∣ K.n :=
  Nat.gcd_dvd_left _ _

theorem gIdx_dvd_l (i : Fin K.r) : K.gIdx i ∣ K.l i :=
  Nat.gcd_dvd_right _ _

theorem eIdx_mul_gIdx (i : Fin K.r) : K.eIdx i * K.gIdx i = K.n :=
  Nat.div_mul_cancel (K.gIdx_dvd_n i)

theorem gIdx_mul_eIdx (i : Fin K.r) : K.gIdx i * K.eIdx i = K.n :=
  Nat.mul_div_cancel' (K.gIdx_dvd_n i)

theorem eIdx_pos (i : Fin K.r) : 0 < K.eIdx i :=
  Nat.div_pos (Nat.le_of_dvd K.hn_pos (K.gIdx_dvd_n i)) (K.gIdx_pos i)

theorem lambdaIdx_mul_gIdx (i : Fin K.r) : K.lambdaIdx i * K.gIdx i = K.l i :=
  Nat.div_mul_cancel (K.gIdx_dvd_l i)

theorem gIdx_mul_lambdaIdx (i : Fin K.r) : K.gIdx i * K.lambdaIdx i = K.l i :=
  Nat.mul_div_cancel' (K.gIdx_dvd_l i)

theorem lambdaIdx_pos (i : Fin K.r) : 0 < K.lambdaIdx i :=
  Nat.div_pos (Nat.le_of_dvd (K.hl_pos i) (K.gIdx_dvd_l i)) (K.gIdx_pos i)

theorem coprime_eIdx_lambdaIdx (i : Fin K.r) : Nat.Coprime (K.eIdx i) (K.lambdaIdx i) :=
  Nat.coprime_div_gcd_div_gcd (K.gIdx_pos i)

theorem tBase_mul_n : K.tBase * K.n = ∑ i, K.l i :=
  Nat.div_mul_cancel K.hl_dvd

theorem eIdx_mul_l_eq (i : Fin K.r) : K.eIdx i * K.l i = K.lambdaIdx i * K.n := by
  calc
    K.eIdx i * K.l i = K.eIdx i * (K.lambdaIdx i * K.gIdx i) := by rw [K.lambdaIdx_mul_gIdx]
    _ = K.lambdaIdx i * (K.eIdx i * K.gIdx i) := by ring
    _ = K.lambdaIdx i * K.n := by rw [K.eIdx_mul_gIdx]

theorem lZero_eq_of_eq_zero {i : Fin K.r} (hρ : K.ρ i = 0) : K.lZero = K.l i := by
  rw [lZero]
  split_ifs with h
  · congr 1
    exact K.hρ_inj (h.choose_spec.trans hρ.symm)
  · exact absurd ⟨i, hρ⟩ h

theorem lZero_eq_of_forall_ne_zero (hρ : ∀ i, K.ρ i ≠ 0) : K.lZero = K.n := by
  rw [lZero]
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    exact absurd hi (hρ i)
  · rfl

theorem gZero_eq_of_eq_zero {i : Fin K.r} (hρ : K.ρ i = 0) : K.gZero = K.gIdx i := by
  rw [gZero_def, K.lZero_eq_of_eq_zero hρ, gIdx_def]

theorem gZero_eq_of_forall_ne_zero (hρ : ∀ i, K.ρ i ≠ 0) : K.gZero = K.n := by
  rw [gZero_def, K.lZero_eq_of_forall_ne_zero hρ, Nat.gcd_self]

theorem eZero_eq_of_eq_zero {i : Fin K.r} (hρ : K.ρ i = 0) : K.eZero = K.eIdx i := by
  rw [eZero_def, K.gZero_eq_of_eq_zero hρ, eIdx_def]

theorem eZero_eq_of_forall_ne_zero (hρ : ∀ i, K.ρ i ≠ 0) : K.eZero = 1 := by
  rw [eZero_def, K.gZero_eq_of_forall_ne_zero hρ, Nat.div_self K.hn_pos]

theorem gZero_pos : 0 < K.gZero := by
  rw [gZero_def]
  exact Nat.gcd_pos_of_pos_left _ K.hn_pos

theorem gZero_dvd_n : K.gZero ∣ K.n := by
  rw [gZero_def]
  exact Nat.gcd_dvd_left _ _

theorem eZero_pos : 0 < K.eZero := by
  rw [eZero_def]
  exact Nat.div_pos (Nat.le_of_dvd K.hn_pos K.gZero_dvd_n) K.gZero_pos

theorem eZero_mul_gZero : K.eZero * K.gZero = K.n := by
  rw [eZero_def]
  exact Nat.div_mul_cancel K.gZero_dvd_n

theorem mCoeff_mul_eIdx_add_upsilonCoeff (μ : ℕ) (i : Fin K.r) :
    K.mCoeff μ i * K.eIdx i + K.upsilonCoeff μ i = μ * K.lambdaIdx i := by
  rw [mCoeff_def, upsilonCoeff_def, mul_comm ( _ / _ )]
  exact Nat.div_add_mod _ _

theorem upsilonCoeff_lt_eIdx (μ : ℕ) (i : Fin K.r) : K.upsilonCoeff μ i < K.eIdx i :=
  Nat.mod_lt _ (K.eIdx_pos i)

theorem mCoeff_mul_n_add_gIdx_mul_upsilonCoeff (μ : ℕ) (i : Fin K.r) :
    K.mCoeff μ i * K.n + K.gIdx i * K.upsilonCoeff μ i = μ * K.l i := by
  calc
    K.mCoeff μ i * K.n + K.gIdx i * K.upsilonCoeff μ i
      = K.gIdx i * (K.mCoeff μ i * K.eIdx i + K.upsilonCoeff μ i) := by
          rw [← K.eIdx_mul_gIdx i]; ring
    _ = K.gIdx i * (μ * K.lambdaIdx i) := by rw [K.mCoeff_mul_eIdx_add_upsilonCoeff]
    _ = μ * (K.gIdx i * K.lambdaIdx i) := by ring
    _ = μ * K.l i := by rw [K.gIdx_mul_lambdaIdx]

theorem sum_mCoeff_mul_n_add_sum_gIdx_mul_upsilonCoeff (μ : ℕ) :
    (∑ i, K.mCoeff μ i) * K.n + ∑ i, K.gIdx i * K.upsilonCoeff μ i = μ * (K.tBase * K.n) := by
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  simp_rw [K.mCoeff_mul_n_add_gIdx_mul_upsilonCoeff, ← Finset.mul_sum, K.tBase_mul_n]

theorem n_dvd_sum_gIdx_mul_upsilonCoeff (μ : ℕ) :
    K.n ∣ ∑ i, K.gIdx i * K.upsilonCoeff μ i := by
  have h := K.sum_mCoeff_mul_n_add_sum_gIdx_mul_upsilonCoeff μ
  rw [← mul_assoc] at h
  have hsub : ∑ i, K.gIdx i * K.upsilonCoeff μ i = (μ * K.tBase - ∑ i, K.mCoeff μ i) * K.n := by
    rw [Nat.sub_mul]
    omega
  exact ⟨μ * K.tBase - ∑ i, K.mCoeff μ i, by rw [hsub, mul_comm]⟩

theorem tCoeff_mul_n (μ : ℕ) : K.tCoeff μ * K.n = ∑ i, K.gIdx i * K.upsilonCoeff μ i := by
  rw [tCoeff_def]
  exact Nat.div_mul_cancel (K.n_dvd_sum_gIdx_mul_upsilonCoeff μ)

theorem sum_mCoeff_add_tCoeff (μ : ℕ) : (∑ i, K.mCoeff μ i) + K.tCoeff μ = μ * K.tBase := by
  apply Nat.mul_right_cancel K.hn_pos
  rw [add_mul, K.tCoeff_mul_n, K.sum_mCoeff_mul_n_add_sum_gIdx_mul_upsilonCoeff, mul_assoc]

theorem tCoeff_eq_mu_mul_tBase_sub_sum_mCoeff (μ : ℕ) :
    K.tCoeff μ = μ * K.tBase - ∑ i, K.mCoeff μ i := by
  have h := K.sum_mCoeff_add_tCoeff μ
  omega

theorem tCoeff_int_eq (μ : ℕ) :
    (K.tCoeff μ : ℤ) = (μ : ℤ) * K.tBase - ∑ i, (K.mCoeff μ i : ℤ) := by
  have h := K.sum_mCoeff_add_tCoeff μ
  zify at h
  linarith

theorem exists_upsilonCoeff_ne_zero {μ : ℕ} (hμ1 : 1 ≤ μ) (hμn : μ < K.n) :
    ∃ i, K.upsilonCoeff μ i ≠ 0 := by
  by_contra h
  push Not at h
  set d := Nat.gcd K.n μ
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ K.hn_pos
  have hd_le : d ≤ μ := Nat.le_of_dvd hμ1 (Nat.gcd_dvd_right _ _)
  have hdiv_gt : 1 < K.n / d := (Nat.lt_div_iff_mul_lt' (Nat.gcd_dvd_left _ _) 1).mpr (by omega)
  let p := (K.n / d).minFac
  have hp : p.Prime := Nat.minFac_prime hdiv_gt.ne'
  have hpn : p ∣ K.n := (Nat.minFac_dvd _).trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))
  obtain ⟨i, hi⟩ := K.hirr p hp hpn
  have he_dvd_mul : K.eIdx i ∣ μ * K.lambdaIdx i :=
    Nat.dvd_of_mod_eq_zero ((K.upsilonCoeff_def μ i).symm.trans (h i))
  have he_dvd : K.eIdx i ∣ μ :=
    (K.coprime_eIdx_lambdaIdx i).dvd_of_dvd_mul_right he_dvd_mul
  have hn_dvd : K.n ∣ μ * K.gIdx i := by
    rw [← K.eIdx_mul_gIdx i]
    exact mul_dvd_mul_right he_dvd _
  have hdvd_d : K.n / d * d ∣ (μ / d * d) * K.gIdx i := by
    rwa [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _), Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)]
  rw [mul_right_comm] at hdvd_d
  have hnd_dvd : K.n / d ∣ (μ / d) * K.gIdx i :=
    (Nat.mul_dvd_mul_iff_right hd_pos).mp hdvd_d
  have hcop : Nat.Coprime (K.n / d) (μ / d) := Nat.coprime_div_gcd_div_gcd hd_pos
  have hnd_g : K.n / d ∣ K.gIdx i := hcop.dvd_of_dvd_mul_left hnd_dvd
  exact hi ((Nat.minFac_dvd _).trans (hnd_g.trans (K.gIdx_dvd_l i)))

theorem tCoeff_pos {μ : ℕ} (hμ1 : 1 ≤ μ) (hμn : μ < K.n) : 0 < K.tCoeff μ := by
  obtain ⟨i, hi⟩ := K.exists_upsilonCoeff_ne_zero hμ1 hμn
  have hpos : 0 < K.gIdx i * K.upsilonCoeff μ i :=
    Nat.mul_pos (K.gIdx_pos i) (Nat.pos_of_ne_zero hi)
  have hle : K.gIdx i * K.upsilonCoeff μ i ≤ K.tCoeff μ * K.n := by
    rw [K.tCoeff_mul_n]
    exact Finset.single_le_sum (f := fun j ↦ K.gIdx j * K.upsilonCoeff μ j)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  by_contra h0
  have ht0 : K.tCoeff μ = 0 := by omega
  rw [ht0, zero_mul] at hle
  omega

theorem upsilonCoeff_sub_eq_zero_iff {μ : ℕ} (hμ : μ ≤ K.n) (i : Fin K.r) :
    K.upsilonCoeff (K.n - μ) i = 0 ↔ K.upsilonCoeff μ i = 0 := by
  have hsum : μ * K.lambdaIdx i + (K.n - μ) * K.lambdaIdx i = K.l i * K.eIdx i := by
    rw [← add_mul, Nat.add_sub_of_le hμ, mul_comm K.n, ← K.eIdx_mul_l_eq, mul_comm]
  have hmod : ∀ a, K.upsilonCoeff a i = 0 ↔ K.eIdx i ∣ a * K.lambdaIdx i := fun a ↦ by
    rw [upsilonCoeff_def, Nat.dvd_iff_mod_eq_zero]
  rw [hmod, hmod]
  constructor <;> intro hdvd
  · exact (Nat.dvd_add_left hdvd).mp (hsum.symm ▸ dvd_mul_left _ _)
  · exact (Nat.dvd_add_right hdvd).mp (hsum.symm ▸ dvd_mul_left _ _)

theorem upsilonCoeff_add_comp {μ : ℕ} (hμ : μ ≤ K.n) (i : Fin K.r) :
    K.upsilonCoeff μ i + K.upsilonCoeff (K.n - μ) i =
      if K.upsilonCoeff μ i = 0 then 0 else K.eIdx i := by
  have h1 := K.mCoeff_mul_eIdx_add_upsilonCoeff μ i
  have h2 := K.mCoeff_mul_eIdx_add_upsilonCoeff (K.n - μ) i
  have hsum : μ * K.lambdaIdx i + (K.n - μ) * K.lambdaIdx i = K.l i * K.eIdx i := by
    rw [← add_mul, Nat.add_sub_of_le hμ, mul_comm K.n, ← K.eIdx_mul_l_eq, mul_comm]
  have hdvd : K.eIdx i ∣ K.upsilonCoeff μ i + K.upsilonCoeff (K.n - μ) i := by
    refine (Nat.dvd_add_right (dvd_mul_left (K.eIdx i) (K.mCoeff μ i + K.mCoeff (K.n - μ) i))).mp
      ?_
    have heq : (K.mCoeff μ i + K.mCoeff (K.n - μ) i) * K.eIdx i +
        (K.upsilonCoeff μ i + K.upsilonCoeff (K.n - μ) i) = K.l i * K.eIdx i := by
      linarith
    rw [heq]
    exact dvd_mul_left _ _
  have hlt1 := K.upsilonCoeff_lt_eIdx μ i
  have hlt2 := K.upsilonCoeff_lt_eIdx (K.n - μ) i
  split_ifs with h0
  · have h0' := (K.upsilonCoeff_sub_eq_zero_iff hμ i).mpr h0
    rw [h0, h0']
  · obtain ⟨q, hq⟩ := hdvd
    have hq1 : q = 1 := by
      rcases eq_or_ne q 0 with rfl | hq0
      · rw [mul_zero] at hq
        omega
      · have : q < 2 := by nlinarith
        omega
    rw [hq, hq1, mul_one]

theorem mCoeff_add_comp {μ : ℕ} (hμ : μ ≤ K.n) (i : Fin K.r) :
    K.mCoeff μ i + K.mCoeff (K.n - μ) i =
      if K.upsilonCoeff μ i = 0 then K.l i else K.l i - 1 := by
  apply Nat.mul_right_cancel (K.eIdx_pos i)
  have h1 := K.mCoeff_mul_eIdx_add_upsilonCoeff μ i
  have h2 := K.mCoeff_mul_eIdx_add_upsilonCoeff (K.n - μ) i
  have hsum : μ * K.lambdaIdx i + (K.n - μ) * K.lambdaIdx i = K.l i * K.eIdx i := by
    rw [← add_mul, Nat.add_sub_of_le hμ, mul_comm K.n, ← K.eIdx_mul_l_eq, mul_comm]
  have hu := K.upsilonCoeff_add_comp hμ i
  split_ifs with h0
  · simp only [h0, ↓reduceIte] at hu
    nlinarith
  · simp only [h0, ↓reduceIte] at hu
    rw [add_mul, Nat.sub_mul, one_mul]
    have hle : K.eIdx i ≤ K.l i * K.eIdx i := Nat.le_mul_of_pos_left _ (K.hl_pos i)
    zify [hle]
    zify [hμ] at hsum h2
    zify at h1 hu
    linarith

theorem tCoeff_add_comp {μ : ℕ} (hμ : μ ≤ K.n) :
    K.tCoeff μ + K.tCoeff (K.n - μ) = (K.branchSet μ).card := by
  apply Nat.mul_right_cancel K.hn_pos
  rw [add_mul, K.tCoeff_mul_n, K.tCoeff_mul_n, ← Finset.sum_add_distrib]
  simp_rw [← mul_add, K.upsilonCoeff_add_comp hμ, mul_ite, mul_zero, K.gIdx_mul_eIdx]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul]
  congr 1

theorem branchSet_comp {μ : ℕ} (hμ : μ ≤ K.n) :
    K.branchSet (K.n - μ) = K.branchSet μ := by
  ext i
  simp [K.upsilonCoeff_sub_eq_zero_iff hμ i]

theorem gPoly_ne_zero (μ : ℕ) : K.gPoly μ ≠ 0 := by
  rw [gPoly_def]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (X_sub_C_ne_zero _)

theorem phiPoly_ne_zero (μ : ℕ) : K.phiPoly μ ≠ 0 := by
  rw [phiPoly_def]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (X_sub_C_ne_zero _)

theorem gPoly_natDegree (μ : ℕ) : (K.gPoly μ).natDegree = ∑ i, K.mCoeff μ i := by
  rw [gPoly_def, Polynomial.natDegree_prod _ _ fun i _ ↦ pow_ne_zero _ (X_sub_C_ne_zero _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]

theorem phiPoly_natDegree (μ : ℕ) : (K.phiPoly μ).natDegree = K.tCoeff μ * K.n := by
  rw [phiPoly_def, Polynomial.natDegree_prod _ _ fun i _ ↦ pow_ne_zero _ (X_sub_C_ne_zero _),
    K.tCoeff_mul_n]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]

theorem gPoly_mul_comp {μ : ℕ} (hμ : μ ≤ K.n) :
    K.gPoly μ * K.gPoly (K.n - μ) * (∏ i ∈ K.branchSet μ, (X - C (K.ρ i))) = K.f := by
  rw [gPoly_def, gPoly_def, f_def, ← Finset.prod_mul_distrib]
  have hprod : (∏ i ∈ K.branchSet μ, (X - C (K.ρ i))) =
      ∏ i : Fin K.r, (X - C (K.ρ i)) ^ (if K.upsilonCoeff μ i = 0 then 0 else 1) := by
    rw [branchSet_def, Finset.prod_filter]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    split_ifs with h1 h2 <;> simp_all
  rw [hprod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← pow_add, ← pow_add, K.mCoeff_add_comp hμ i]
  have hl1 := K.hl_pos i
  split_ifs with h0 <;> simp [Nat.sub_add_cancel hl1]

theorem gPoly_pow_mul_phiPoly (μ : ℕ) :
    (K.gPoly μ) ^ K.n * K.phiPoly μ = K.f ^ μ := by
  rw [gPoly_def, phiPoly_def, f_def, ← Finset.prod_pow, ← Finset.prod_pow,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← pow_mul, ← pow_add, ← pow_mul, K.mCoeff_mul_n_add_gIdx_mul_upsilonCoeff, mul_comm (K.l i)]

end KummerCover

end ArithmeticParameters

section DivisorsAndRegularity

universe u

variable {k F : Type u} [Field k] [Field F]
variable [Algebra k F] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
variable (K : KummerCover k F)

namespace KummerCover

section RamificationAndFibre

include K in
theorem ramificationIdx_above_infty [IsAlgClosed k] [Algebra.IsIntegral (RatFunc k) F]
    {Q : Place k F} (hQ : Q.restrict k (RatFunc k) = Place.infty k) :
    Place.ramificationIdx (RatFunc k) Q = 1 := by
  have _ := K.finiteDimensional
  have _ := K.isSeparable
  rw [Place.ramificationIdx_eq_of_pow_eq k (RatFunc k) (P' := Q) K.hgen K.hy_u K.hn_char, hQ,
    K.ord_infty_u, ← Nat.cast_sum, Int.gcd_neg, Int.gcd_natCast_natCast,
    Nat.gcd_eq_left K.hl_dvd, Nat.div_self K.hn_pos]

theorem ramificationIdx_above_branchPlace [IsAlgClosed k] [Algebra.IsIntegral (RatFunc k) F]
    {Q : Place k F} {i : Fin K.r} (hQ : Q.restrict k (RatFunc k) = K.branchPlace i) :
    Place.ramificationIdx (RatFunc k) Q = K.eIdx i := by
  have _ := K.finiteDimensional
  have _ := K.isSeparable
  rw [Place.ramificationIdx_eq_of_pow_eq k (RatFunc k) (P' := Q) K.hgen K.hy_u K.hn_char, hQ,
    K.ord_branchPlace_u, Int.gcd_natCast_natCast, ← gIdx_def, ← eIdx_def]

theorem ramificationIdx_eq_one_of_ne [IsAlgClosed k] [Algebra.IsIntegral (RatFunc k) F]
    {Q : Place k F} (hQ : ∀ i, Q.restrict k (RatFunc k) ≠ K.branchPlace i) :
    Place.ramificationIdx (RatFunc k) Q = 1 := by
  have _ := K.finiteDimensional
  have _ := K.isSeparable
  rw [Place.ramificationIdx_eq_of_pow_eq k (RatFunc k) (P' := Q) K.hgen K.hy_u K.hn_char]
  have hdvd : (K.n : ℤ) ∣ (Q.restrict k (RatFunc k)).ord K.u := K.n_dvd_ord_u_of_ne hQ
  rw [Int.gcd_eq_natAbs_left hdvd, Int.natAbs_natCast, Nat.div_self K.hn_pos]

include K in
theorem ramificationIdx_above_zero [IsAlgClosed k] [Algebra.IsIntegral (RatFunc k) F]
    {Q : Place k F}
    (hQ : Q.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_X (R := k))) :
    Place.ramificationIdx (RatFunc k) Q = K.eZero := by
  by_cases h0 : ∃ i, K.ρ i = 0
  · obtain ⟨i, hi⟩ := h0
    have hPi : K.branchPlace i = Place.adicOfIrreducible (irreducible_X (R := k)) := by
      rw [branchPlace_def, Place.adicOfIrreducible_eq_adicOfIrreducible_iff, hi, C_0, sub_zero]
    rw [K.eZero_eq_of_eq_zero hi]
    exact K.ramificationIdx_above_branchPlace (hQ.trans hPi.symm)
  · push Not at h0
    rw [K.eZero_eq_of_forall_ne_zero h0]
    refine K.ramificationIdx_eq_one_of_ne fun i heq ↦ ?_
    have hX : Place.adicOfIrreducible (irreducible_X (R := k)) =
        Place.adicOfIrreducible (irreducible_X_sub_C (0 : k)) := by
      rw [Place.adicOfIrreducible_eq_adicOfIrreducible_iff, C_0, sub_zero]
    have h0' := hQ.symm.trans heq
    rw [hX, branchPlace_def] at h0'
    exact h0 i (Place.adicOfIrreducible_X_sub_C_injective h0'.symm)

include K in
theorem relativeDegree_eq_one [IsAlgClosed k] [Algebra.IsIntegral (RatFunc k) F]
    (Q : Place k F) : Place.relativeDegree k (RatFunc k) Q = 1 := by
  have hdeg := Place.finrank_mul_degree_eq_relativeDegree_mul_degree_restrict k (RatFunc k) Q
  rw [Module.finrank_self, one_mul,
    Q.degree_eq_one_of_isAlgClosed_of_isFunctionField K.isFunctionField,
    (Q.restrict k (RatFunc k)).degree_eq_one_of_isAlgClosed_of_isFunctionField
      (IsFunctionField.ratFunc k), mul_one] at hdeg
  exact hdeg.symm

/-- The finite fibre of places of `F` lying above `P : Place k (RatFunc k)`. -/
noncomputable def fiberFinset (P : Place k (RatFunc k)) : Finset (Place k F) := by
  classical
  have _ := K.finiteDimensional
  have _ := K.isIntegral
  exact (Place.finite_setOf_restrict_eq (k := k) (F := RatFunc k) (k' := k) (F' := F) P).toFinset

@[simp]
theorem mem_fiberFinset_iff [Algebra.IsIntegral (RatFunc k) F]
    (P : Place k (RatFunc k)) (Q : Place k F) :
    Q ∈ K.fiberFinset P ↔ Q.restrict k (RatFunc k) = P := by
  rw [fiberFinset, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

private lemma sum_ramificationIdx_fiberFinset [IsAlgClosed k] [Algebra.IsIntegral (RatFunc k) F]
    (P : Place k (RatFunc k)) :
    ∑ Q ∈ K.fiberFinset P, Place.ramificationIdx (RatFunc k) Q = K.n := by
  have _ := K.finiteDimensional
  have hsum := Place.sum_ramificationIdx_mul_relativeDegree_eq_finrank_of_isFunctionField
    (k := k) (k' := k) (F := RatFunc k) (F' := F) (IsFunctionField.ratFunc k) P
    (K.mem_fiberFinset_iff P)
  rw [K.finrank_eq] at hsum
  simp_rw [K.relativeDegree_eq_one, mul_one] at hsum
  exact hsum

theorem card_fiberFinset_above_infty [IsAlgClosed k] :
    (K.fiberFinset (Place.infty k)).card = K.n := by
  have _ := K.isIntegral
  have hsum := K.sum_ramificationIdx_fiberFinset (Place.infty k)
  have h1 : ∑ Q ∈ K.fiberFinset (Place.infty k), Place.ramificationIdx (RatFunc k) Q =
      (K.fiberFinset (Place.infty k)).card := by
    rw [Finset.sum_congr rfl fun Q hQ ↦
      K.ramificationIdx_above_infty ((K.mem_fiberFinset_iff _ _).mp hQ)]
    simp
  exact h1.symm.trans hsum

theorem card_fiberFinset_above_branchPlace [IsAlgClosed k] (i : Fin K.r) :
    (K.fiberFinset (K.branchPlace i)).card = K.gIdx i := by
  have _ := K.isIntegral
  have hsum := K.sum_ramificationIdx_fiberFinset (K.branchPlace i)
  have h1 : ∑ Q ∈ K.fiberFinset (K.branchPlace i), Place.ramificationIdx (RatFunc k) Q =
      (K.fiberFinset (K.branchPlace i)).card * K.eIdx i := by
    rw [Finset.sum_congr rfl fun Q hQ ↦
      K.ramificationIdx_above_branchPlace ((K.mem_fiberFinset_iff _ _).mp hQ),
      Finset.sum_const, smul_eq_mul]
  rw [h1, ← K.gIdx_mul_eIdx i] at hsum
  exact Nat.mul_right_cancel (K.eIdx_pos i) hsum

theorem card_fiberFinset_above_zero [IsAlgClosed k] :
    (K.fiberFinset (Place.adicOfIrreducible (irreducible_X (R := k)))).card = K.gZero := by
  have _ := K.isIntegral
  have hsum := K.sum_ramificationIdx_fiberFinset
    (Place.adicOfIrreducible (irreducible_X (R := k)))
  have h1 : ∑ Q ∈ K.fiberFinset (Place.adicOfIrreducible (irreducible_X (R := k))),
      Place.ramificationIdx (RatFunc k) Q =
      (K.fiberFinset (Place.adicOfIrreducible (irreducible_X (R := k)))).card * K.eZero := by
    rw [Finset.sum_congr rfl fun Q hQ ↦
      K.ramificationIdx_above_zero ((K.mem_fiberFinset_iff _ _).mp hQ),
      Finset.sum_const, smul_eq_mul]
  rw [h1, ← K.eZero_mul_gZero, mul_comm K.eZero] at hsum
  exact Nat.mul_right_cancel K.eZero_pos hsum

end RamificationAndFibre

section OrdersAndDivisors

theorem x_mem_integers_iff [Algebra.IsIntegral (RatFunc k) F] (Q : Place k F) :
    K.x ∈ Q.integers ↔ Q.restrict k (RatFunc k) ≠ Place.infty k := by
  rw [K.x_def, ← Place.mem_integers_restrict_iff k (RatFunc k) Q RatFunc.X,
    ne_eq, ← Place.X_notMem_integers_iff_eq_infty, not_not]

theorem inv_x_mem_integers_iff [Algebra.IsIntegral (RatFunc k) F] (Q : Place k F) :
    K.x⁻¹ ∈ Q.integers ↔
      Q.restrict k (RatFunc k) ≠ Place.adicOfIrreducible (irreducible_X (R := k)) := by
  rw [Q.mem_integers_iff_ord_nonneg, Place.ord_inv, neg_nonneg, ← not_lt,
    K.x_def, Place.ord_algebraMap_restrict k (RatFunc k) Q]
  have he : (0 : ℤ) < Place.ramificationIdx (RatFunc k) Q := by
    exact_mod_cast Place.ramificationIdx_pos (RatFunc k) Q
  rw [mul_pos_iff_of_pos_left he, Place.ord_X_pos_iff]

/-- The section element `y^μ / g_μ(x)` (`eq:extrael`). -/
noncomputable def extraEl (μ : ℕ) : F :=
  K.y ^ μ / algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) (K.gPoly μ))

theorem extraEl_def (μ : ℕ) :
    K.extraEl μ = K.y ^ μ / algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) (K.gPoly μ)) :=
  (rfl)

theorem algebraMap_gPoly_ne_zero (μ : ℕ) :
    algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) (K.gPoly μ)) ≠ 0 :=
  (_root_.map_ne_zero _).mpr (RatFunc.algebraMap_ne_zero (K.gPoly_ne_zero μ))

theorem extraEl_ne_zero (μ : ℕ) : K.extraEl μ ≠ 0 := by
  rw [extraEl_def]
  exact div_ne_zero (pow_ne_zero μ K.y_ne_zero) (K.algebraMap_gPoly_ne_zero μ)

theorem extraEl_zero : K.extraEl 0 = 1 := by
  have hg0 : K.gPoly 0 = 1 := by
    rw [gPoly_def]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    simp [mCoeff_def]
  rw [extraEl_def, pow_zero, hg0, map_one, map_one, div_one]

theorem extraEl_pow_n (μ : ℕ) :
    (K.extraEl μ) ^ K.n =
      algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) (K.phiPoly μ)) := by
  rw [extraEl_def, div_pow, ← pow_mul, mul_comm μ K.n, pow_mul, K.hy]
  rw [div_eq_iff (pow_ne_zero _ (K.algebraMap_gPoly_ne_zero μ))]
  rw [← map_pow, ← map_pow, ← map_pow, ← map_pow, ← map_mul, ← map_mul,
    ← K.f_def, mul_comm (K.phiPoly μ), K.gPoly_pow_mul_phiPoly]

theorem ord_x_eq_zero_of_ne [Algebra.IsIntegral (RatFunc k) F] {Q : Place k F}
    (hQinf : Q.restrict k (RatFunc k) ≠ Place.infty k)
    (hQ0 : Q.restrict k (RatFunc k) ≠ Place.adicOfIrreducible (irreducible_X (R := k))) :
    Q.ord K.x = 0 := by
  rw [K.x_def, Place.ord_algebraMap_restrict k (RatFunc k) Q,
    Place.ord_X_eq_zero_of_ne hQ0 hQinf, mul_zero]

theorem principal_x_eq_conorm [FiniteDimensional (RatFunc k) F] :
    Divisor.principal K.isFunctionField (Units.mk0 K.x K.x_ne_zero) =
      Divisor.conorm k F
        (WeilDivisor.ofPoint (Place.adicOfIrreducible (irreducible_X (R := k))) -
          WeilDivisor.ofPoint (Place.infty k)) := by
  rw [← Divisor.principal_X (k := k),
    Divisor.conorm_principal k F (IsFunctionField.ratFunc k) K.isFunctionField]
  congr 1
  exact Units.ext K.x_def.symm

private lemma ord_y_mul_n [Algebra.IsIntegral (RatFunc k) F] (Q : Place k F) :
    (K.n : ℤ) * Q.ord K.y =
      Place.ramificationIdx (RatFunc k) Q * (Q.restrict k (RatFunc k)).ord K.u := by
  have h := congrArg Q.ord K.hy_u
  rw [Place.ord_pow, Place.ord_algebraMap_restrict k (RatFunc k) Q] at h
  exact h

theorem ord_y_eq_zero_of_ne [Algebra.IsIntegral (RatFunc k) F] {Q : Place k F}
    (hQinf : Q.restrict k (RatFunc k) ≠ Place.infty k)
    (hQ : ∀ i, Q.restrict k (RatFunc k) ≠ K.branchPlace i) :
    Q.ord K.y = 0 := by
  have hn0 : (K.n : ℤ) ≠ 0 := by exact_mod_cast K.hn_pos.ne'
  apply Int.eq_of_mul_eq_mul_left hn0
  rw [K.ord_y_mul_n, K.ord_u_eq_zero_of_ne hQinf hQ, mul_zero, mul_zero]

private lemma ord_extraEl_eq [Algebra.IsIntegral (RatFunc k) F] (Q : Place k F) (μ : ℕ) :
    Q.ord (K.extraEl μ) =
      (μ : ℤ) * Q.ord K.y -
        Place.ramificationIdx (RatFunc k) Q *
          (Q.restrict k (RatFunc k)).ord (algebraMap k[X] (RatFunc k) (K.gPoly μ)) := by
  rw [extraEl_def, Q.ord_div (pow_ne_zero _ K.y_ne_zero) (K.algebraMap_gPoly_ne_zero μ),
    Place.ord_pow, Place.ord_algebraMap_restrict k (RatFunc k) Q]

theorem ord_extraEl_eq_zero_of_ne [Algebra.IsIntegral (RatFunc k) F] {Q : Place k F}
    (hQinf : Q.restrict k (RatFunc k) ≠ Place.infty k)
    (hQ : ∀ i, Q.restrict k (RatFunc k) ≠ K.branchPlace i) (μ : ℕ) :
    Q.ord (K.extraEl μ) = 0 := by
  rw [K.ord_extraEl_eq, K.ord_y_eq_zero_of_ne hQinf hQ, K.gPoly_def,
    K.ord_ne_prod_X_sub_C_pow _ hQinf hQ]
  ring

theorem coeff_sum_branchFiber_above [Algebra.IsIntegral (RatFunc k) F]
    (c : Fin K.r → ℤ) {Q : Place k F} {i : Fin K.r}
    (hQ : Q.restrict k (RatFunc k) = K.branchPlace i) :
    (∑ j : Fin K.r, c j • ∑ P ∈ K.fiberFinset (K.branchPlace j),
        WeilDivisor.ofPoint P).coeff Q = c i := by
  classical
  rw [WeilDivisor.coeff, Finsupp.finsetSum_apply, Finset.sum_eq_single i]
  · change (c i • ∑ P ∈ K.fiberFinset (K.branchPlace i), WeilDivisor.ofPoint P).coeff Q = c i
    rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_sum_ofPoint]
    simp [K.mem_fiberFinset_iff, hQ]
  · intro j _ hji
    change (c j • ∑ P ∈ K.fiberFinset (K.branchPlace j), WeilDivisor.ofPoint P).coeff Q = 0
    rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_sum_ofPoint]
    have hne : Q.restrict k (RatFunc k) ≠ K.branchPlace j := fun h ↦
      hji (K.branchPlace_injective (h.symm.trans hQ))
    simp [K.mem_fiberFinset_iff, hne]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

theorem coeff_sum_branchFiber_of_ne [Algebra.IsIntegral (RatFunc k) F]
    (c : Fin K.r → ℤ) {Q : Place k F}
    (hQ : ∀ i : Fin K.r, Q.restrict k (RatFunc k) ≠ K.branchPlace i) :
    (∑ j : Fin K.r, c j • ∑ P ∈ K.fiberFinset (K.branchPlace j),
        WeilDivisor.ofPoint P).coeff Q = 0 := by
  classical
  rw [WeilDivisor.coeff, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  change (c j • ∑ P ∈ K.fiberFinset (K.branchPlace j), WeilDivisor.ofPoint P).coeff Q = 0
  rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_sum_ofPoint]
  simp [K.mem_fiberFinset_iff, hQ j]

variable [IsAlgClosed k]

theorem ord_x_above_infty [Algebra.IsIntegral (RatFunc k) F] {Q : Place k F}
    (hQ : Q.restrict k (RatFunc k) = Place.infty k) : Q.ord K.x = -1 := by
  rw [K.x_def, Place.ord_algebraMap_restrict k (RatFunc k) Q,
    K.ramificationIdx_above_infty hQ, hQ, Place.ord_infty, RatFunc.intDegree_X]
  ring

theorem ord_x_above_zero [Algebra.IsIntegral (RatFunc k) F] {Q : Place k F}
    (hQ : Q.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_X (R := k))) :
    Q.ord K.x = (K.eZero : ℤ) := by
  rw [K.x_def, Place.ord_algebraMap_restrict k (RatFunc k) Q, K.ramificationIdx_above_zero hQ, hQ,
    Place.ord_adicOfIrreducible_X_self, mul_one]

theorem ord_y_above_branchPlace [Algebra.IsIntegral (RatFunc k) F] {Q : Place k F} {i : Fin K.r}
    (hQ : Q.restrict k (RatFunc k) = K.branchPlace i) :
    Q.ord K.y = (K.lambdaIdx i : ℤ) := by
  have hn0 : (K.n : ℤ) ≠ 0 := by exact_mod_cast K.hn_pos.ne'
  apply Int.eq_of_mul_eq_mul_left hn0
  rw [K.ord_y_mul_n, K.ramificationIdx_above_branchPlace hQ, hQ, K.ord_branchPlace_u]
  have h := K.eIdx_mul_l_eq i
  zify at h
  linarith

theorem ord_y_above_infty [Algebra.IsIntegral (RatFunc k) F] {Q : Place k F}
    (hQ : Q.restrict k (RatFunc k) = Place.infty k) :
    Q.ord K.y = -(K.tBase : ℤ) := by
  have hn0 : (K.n : ℤ) ≠ 0 := by exact_mod_cast K.hn_pos.ne'
  apply Int.eq_of_mul_eq_mul_left hn0
  rw [K.ord_y_mul_n, K.ramificationIdx_above_infty hQ, hQ, K.ord_infty_u, Nat.cast_one, one_mul,
    ← Nat.cast_sum, ← K.tBase_mul_n, Nat.cast_mul, mul_neg, mul_comm]

theorem ord_extraEl_above_branchPlace [Algebra.IsIntegral (RatFunc k) F] {Q : Place k F}
    {i : Fin K.r} (hQ : Q.restrict k (RatFunc k) = K.branchPlace i) (μ : ℕ) :
    Q.ord (K.extraEl μ) = (K.upsilonCoeff μ i : ℤ) := by
  rw [K.ord_extraEl_eq, K.ord_y_above_branchPlace hQ, K.ramificationIdx_above_branchPlace hQ, hQ,
    K.gPoly_def, K.ord_branchPlace_prod_X_sub_C_pow]
  have h := K.mCoeff_mul_eIdx_add_upsilonCoeff μ i
  zify at h
  linarith

theorem ord_extraEl_above_infty [Algebra.IsIntegral (RatFunc k) F] {Q : Place k F}
    (hQ : Q.restrict k (RatFunc k) = Place.infty k) (μ : ℕ) :
    Q.ord (K.extraEl μ) = -(K.tCoeff μ : ℤ) := by
  rw [K.ord_extraEl_eq, K.ord_y_above_infty hQ, K.ramificationIdx_above_infty hQ, hQ,
    K.gPoly_def, K.ord_infty_prod_X_sub_C_pow, K.tCoeff_int_eq]
  push_cast
  ring

/-- Explicit principal divisor `(x) = e₀ ∑_{P ∣ 0} P - ∑_{P ∣ ∞} P` (§2.1 L323). -/
theorem principal_x_eq :
    Divisor.principal K.isFunctionField (Units.mk0 K.x K.x_ne_zero) =
      (K.eZero : ℤ) •
          (∑ P ∈ K.fiberFinset (Place.adicOfIrreducible (irreducible_X (R := k))),
            WeilDivisor.ofPoint P) -
        ∑ P ∈ K.fiberFinset (Place.infty k), WeilDivisor.ofPoint P := by
  classical
  have _ := K.isIntegral
  refine WeilDivisor.ext fun Q ↦ ?_
  rw [Divisor.coeff_principal, Units.val_mk0, WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul,
    WeilDivisor.coeff_sum_ofPoint, WeilDivisor.coeff_sum_ofPoint]
  simp_rw [K.mem_fiberFinset_iff]
  by_cases hQinf : Q.restrict k (RatFunc k) = Place.infty k
  · have hne : Place.infty k ≠ Place.adicOfIrreducible (irreducible_X (R := k)) :=
      (Place.adicOfIrreducible_ne_infty _).symm
    simp [hQinf, hne, K.ord_x_above_infty hQinf]
  · by_cases hQ0 : Q.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_X (R := k))
    · have hne : Place.adicOfIrreducible (irreducible_X (R := k)) ≠ Place.infty k :=
        Place.adicOfIrreducible_ne_infty _
      simp [hQ0, hne, K.ord_x_above_zero hQ0]
    · simp [hQinf, hQ0, K.ord_x_eq_zero_of_ne hQinf hQ0]

/-- Explicit principal divisor `(y) = ∑_i λ_i ∑_{P ∣ ρ_i} P - t ∑_{P ∣ ∞} P` (§2.1 L325). -/
theorem principal_y_eq :
    Divisor.principal K.isFunctionField (Units.mk0 K.y K.y_ne_zero) =
      (∑ i : Fin K.r, (K.lambdaIdx i : ℤ) •
          ∑ P ∈ K.fiberFinset (K.branchPlace i), WeilDivisor.ofPoint P) -
        (K.tBase : ℤ) • ∑ P ∈ K.fiberFinset (Place.infty k), WeilDivisor.ofPoint P := by
  classical
  have _ := K.isIntegral
  refine WeilDivisor.ext fun Q ↦ ?_
  rw [Divisor.coeff_principal, Units.val_mk0, WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul,
    WeilDivisor.coeff_sum_ofPoint]
  simp_rw [K.mem_fiberFinset_iff]
  by_cases hbr : ∃ i : Fin K.r, Q.restrict k (RatFunc k) = K.branchPlace i
  · obtain ⟨i, hi⟩ := hbr
    have hQinf : Q.restrict k (RatFunc k) ≠ Place.infty k := hi ▸ K.branchPlace_ne_infty i
    rw [K.ord_y_above_branchPlace hi, K.coeff_sum_branchFiber_above _ hi]
    simp [hQinf]
  · push Not at hbr
    rw [K.coeff_sum_branchFiber_of_ne _ hbr, zero_sub]
    by_cases hQinf : Q.restrict k (RatFunc k) = Place.infty k
    · simp [hQinf, K.ord_y_above_infty hQinf]
    · simp [hQinf, K.ord_y_eq_zero_of_ne hQinf hbr]

/-- Explicit principal divisor `(y^μ / g_μ(x)) = ∑_i υ_i^(μ) ∑_{P ∣ ρ_i} P - t^(μ) ∑_{P ∣ ∞} P`
(`eq:extrael`, §2.1 L343). -/
theorem principal_extraEl_eq (μ : ℕ) :
    Divisor.principal K.isFunctionField (Units.mk0 (K.extraEl μ) (K.extraEl_ne_zero μ)) =
      (∑ i : Fin K.r, (K.upsilonCoeff μ i : ℤ) •
          ∑ P ∈ K.fiberFinset (K.branchPlace i), WeilDivisor.ofPoint P) -
        (K.tCoeff μ : ℤ) • ∑ P ∈ K.fiberFinset (Place.infty k), WeilDivisor.ofPoint P := by
  classical
  have _ := K.isIntegral
  refine WeilDivisor.ext fun Q ↦ ?_
  rw [Divisor.coeff_principal, Units.val_mk0, WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul,
    WeilDivisor.coeff_sum_ofPoint]
  simp_rw [K.mem_fiberFinset_iff]
  by_cases hbr : ∃ i : Fin K.r, Q.restrict k (RatFunc k) = K.branchPlace i
  · obtain ⟨i, hi⟩ := hbr
    have hQinf : Q.restrict k (RatFunc k) ≠ Place.infty k := hi ▸ K.branchPlace_ne_infty i
    rw [K.ord_extraEl_above_branchPlace hi μ, K.coeff_sum_branchFiber_above _ hi]
    simp [hQinf]
  · push Not at hbr
    rw [K.coeff_sum_branchFiber_of_ne _ hbr, zero_sub]
    by_cases hQinf : Q.restrict k (RatFunc k) = Place.infty k
    · simp [hQinf, K.ord_extraEl_above_infty hQinf μ]
    · simp [hQinf, K.ord_extraEl_eq_zero_of_ne hQinf hbr μ]

end OrdersAndDivisors

section Regularity

variable [IsAlgClosed k]

theorem y_mem_integers_of_x_mem_integers {Q : Place k F} (hxQ : K.x ∈ Q.integers) :
    K.y ∈ Q.integers := by
  have _ := K.isIntegral
  rw [Q.mem_integers_iff_ord_nonneg]
  have hQinf : Q.restrict k (RatFunc k) ≠ Place.infty k := (K.x_mem_integers_iff Q).mp hxQ
  by_cases hbr : ∃ i, Q.restrict k (RatFunc k) = K.branchPlace i
  · obtain ⟨i, hi⟩ := hbr
    rw [K.ord_y_above_branchPlace hi]
    exact Nat.cast_nonneg _
  · push Not at hbr
    rw [K.ord_y_eq_zero_of_ne hQinf hbr]

theorem ord_extraEl_nonneg_of_x_mem_integers {Q : Place k F} (hxQ : K.x ∈ Q.integers) (μ : ℕ) :
    0 ≤ Q.ord (K.extraEl μ) := by
  have _ := K.isIntegral
  have hQinf : Q.restrict k (RatFunc k) ≠ Place.infty k := (K.x_mem_integers_iff Q).mp hxQ
  by_cases hbr : ∃ i, Q.restrict k (RatFunc k) = K.branchPlace i
  · obtain ⟨i, hi⟩ := hbr
    rw [K.ord_extraEl_above_branchPlace hi]
    exact Nat.cast_nonneg _
  · push Not at hbr
    rw [K.ord_extraEl_eq_zero_of_ne hQinf hbr]

theorem extraEl_mem_integers_of_x_mem_integers {Q : Place k F} (hxQ : K.x ∈ Q.integers) (μ : ℕ) :
    K.extraEl μ ∈ Q.integers :=
  Q.mem_integers_iff_ord_nonneg.mpr (K.ord_extraEl_nonneg_of_x_mem_integers hxQ μ)

theorem zpow_neg_mul_extraEl_mem_integers_of_inv_x_mem_integers {Q : Place k F}
    (hxQ : K.x⁻¹ ∈ Q.integers) {μ ν : ℕ} (hν : K.tCoeff μ ≤ ν) :
    K.x ^ (-(ν : ℤ)) * K.extraEl μ ∈ Q.integers := by
  have _ := K.isIntegral
  rw [Q.mem_integers_iff_ord_nonneg,
    Q.ord_mul (zpow_ne_zero _ K.x_ne_zero) (K.extraEl_ne_zero μ), Place.ord_zpow]
  by_cases hQinf : Q.restrict k (RatFunc k) = Place.infty k
  · rw [K.ord_x_above_infty hQinf, K.ord_extraEl_above_infty hQinf]
    have hν' : (K.tCoeff μ : ℤ) ≤ ν := by exact_mod_cast hν
    linarith
  · have hQ0 : Q.restrict k (RatFunc k) ≠ Place.adicOfIrreducible (irreducible_X (R := k)) :=
      (K.inv_x_mem_integers_iff Q).mp hxQ
    rw [K.ord_x_eq_zero_of_ne hQinf hQ0, mul_zero, zero_add]
    exact K.ord_extraEl_nonneg_of_x_mem_integers ((K.x_mem_integers_iff Q).mpr hQinf) μ

theorem zpow_mul_extraEl_mem_integers_of_mem_both {Q : Place k F}
    (hx0 : K.x⁻¹ ∈ Q.integers) (hxInf : K.x ∈ Q.integers) (μ : ℕ) (ν : ℤ) :
    K.x ^ ν * K.extraEl μ ∈ Q.integers := by
  have hxord : Q.ord K.x = 0 := by
    have h1 : 0 ≤ Q.ord K.x := Q.mem_integers_iff_ord_nonneg.mp hxInf
    have h2 : Q.ord K.x ≤ 0 := by
      have h3 := Q.mem_integers_iff_ord_nonneg.mp hx0
      rwa [Place.ord_inv, neg_nonneg] at h3
    exact le_antisymm h2 h1
  rw [Q.mem_integers_iff_ord_nonneg,
    Q.ord_mul (zpow_ne_zero _ K.x_ne_zero) (K.extraEl_ne_zero μ), Place.ord_zpow, hxord,
    mul_zero, zero_add]
  exact K.ord_extraEl_nonneg_of_x_mem_integers hxInf μ

theorem extraEl_mem_range_functionOfSection_chartInfty (μ : ℕ) :
    K.extraEl μ ∈ Set.range
      (functionOfSection K.transcendental_x (chartInfty K.isFunctionField K.x_ne_zero)) :=
  (mem_range_functionOfSection_chartInfty_iff K.transcendental_x (K.extraEl μ)).mpr
    fun _ hxP ↦ K.extraEl_mem_integers_of_x_mem_integers hxP μ

theorem x_pow_mul_y_pow_mem_range_functionOfSection_chartInfty (i j : ℕ) :
    K.x ^ i * K.y ^ j ∈ Set.range
      (functionOfSection K.transcendental_x (chartInfty K.isFunctionField K.x_ne_zero)) :=
  (mem_range_functionOfSection_chartInfty_iff K.transcendental_x _).mpr fun _ hxQ ↦
    mul_mem (pow_mem hxQ i) (pow_mem (K.y_mem_integers_of_x_mem_integers hxQ) j)

theorem zpow_neg_mul_extraEl_mem_range_functionOfSection_chartZero {μ ν : ℕ}
    (hν : K.tCoeff μ ≤ ν) :
    K.x ^ (-(ν : ℤ)) * K.extraEl μ ∈ Set.range
      (functionOfSection K.transcendental_x (chartZero K.isFunctionField K.x_ne_zero)) :=
  (mem_range_functionOfSection_chartZero_iff K.transcendental_x _).mpr fun _ hxP ↦
    K.zpow_neg_mul_extraEl_mem_integers_of_inv_x_mem_integers hxP hν

omit [IsAlgClosed k] in
theorem inv_x_pow_mem_range_functionOfSection_chartZero (ν : ℕ) :
    K.x⁻¹ ^ ν ∈ Set.range
      (functionOfSection K.transcendental_x (chartZero K.isFunctionField K.x_ne_zero)) :=
  (mem_range_functionOfSection_chartZero_iff K.transcendental_x _).mpr fun _ hxP ↦
    pow_mem hxP ν

theorem zpow_mul_extraEl_mem_range_functionOfSection_chartOverlap (μ : ℕ) (ν : ℤ) :
    K.x ^ ν * K.extraEl μ ∈ Set.range
      (functionOfSection K.transcendental_x (chartOverlap K.isFunctionField K.x_ne_zero)) :=
  (mem_range_functionOfSection_chartOverlap_iff K.transcendental_x _).mpr fun _ hx0 hxInf ↦
    K.zpow_mul_extraEl_mem_integers_of_mem_both hx0 hxInf μ ν

end Regularity

end KummerCover

end DivisorsAndRegularity

end Papers.arxiv_2511_19696
