module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adriana Cardoso, António Machiavelo,
   "The Dedekind-Hasse Criterion in Quaternion Algebras", arXiv:2506.22651,
   https://arxiv.org/abs/2506.22651. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Quaternion.Basic
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.PrincipalIdealDomain
public import TauCeti.RingTheory.IntegralOrder.Basic

import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Definite Rational Quaternion Orders: Norms, Integrality, and Primitivity

Foundational definitions and arithmetic properties for orders $H$ in definite rational quaternion
algebras $\mathbb{A} = \left(\frac{-a,-b}{\mathbb{Q}}\right)$ ($a, b \in \mathbb{Q}$, $a, b > 0$),
built directly on Mathlib's `QuaternionAlgebra`, TauCeti's `QuaternionAlgebra.normForm` and
`TauCeti.IntegralOrder.IsOrder`, and `QuaternionAlgebra.reducedTrace`.

## Main declarations

* `qNorm`: reduced norm `QuaternionAlgebra.normForm (-a) 0 (-b)` on `ℍ[ℚ, -a, -b]`.
* `qNorm_pos_of_ne_zero`, `isUnit_of_ne_zero`: definiteness and division-ring property for
  `a, b > 0`.
* `reducedTrace_mem_range_int`, `qNorm_mem_range_int`: integrality of reduced trace and reduced
  norm on any `ℤ`-order `H` in `ℍ[ℚ, -a, -b]`.
* `star_mem_of_isOrder`: closure of any `ℤ`-order under quaternion conjugation.
* `intNorm`, `natNorm`: integer- and natural-valued reduced norm on an order `H`, with unit
  characterization `isUnit_iff_natNorm_eq_one` and left/right PID equivalence
  `isPrincipalIdealRing_iff_mulOpposite`.
* `IsPrimitive`: primitive elements of `H` (not divisible by any integer `n ≠ -1, 1`).
* `IsPrimeQuaternion`: irreducible (non-unit) elements of `H`.

## Source correspondence

* `OrdersPID_ArXiv.tex` (`arXiv:2506.22651`, Section 2, lines 208–266; Section 3, lines 339–345,
  367–370): ambient definite quaternion algebra
  $\mathbb{A} = \left(\frac{-a,-b}{\mathbb{Q}}\right)$, order integrality
  $\mathrm{N}(H) \subseteq \mathbb{Z}$, conjugation equivalence of left/right PIDs, primitivity,
  and prime quaternions.
-/

@[expose] public section

open scoped Quaternion

namespace Papers.arxiv_2506_22651

section DefiniteAlgebra

variable {a b : ℚ}

/-- The canonical reduced norm on the rational quaternion algebra `ℍ[ℚ,-a,-b]`, defined as
`QuaternionAlgebra.normForm (-a) 0 (-b)`. -/
def qNorm (x : ℍ[ℚ,-a,-b]) : ℚ :=
  QuaternionAlgebra.normForm (-a) 0 (-b) x

/-- Definitional formula for `qNorm`. -/
lemma qNorm_def (x : ℍ[ℚ,-a,-b]) :
    qNorm x = QuaternionAlgebra.normForm (-a) 0 (-b) x :=
  rfl

/-- Explicit coordinate expansion `x₀² + a x₁² + b x₂² + a b x₃²` of `qNorm`. -/
@[grind =]
theorem qNorm_apply (x : ℍ[ℚ,-a,-b]) :
    qNorm x = x.re ^ 2 + a * x.imI ^ 2 + b * x.imJ ^ 2 + a * b * x.imK ^ 2 := by
  simp only [qNorm_def, QuaternionAlgebra.normForm_apply_coordinates]
  ring

/-- `qNorm` vanishes at `0`. -/
@[simp, grind =]
theorem qNorm_zero : qNorm (0 : ℍ[ℚ,-a,-b]) = 0 := by simp [qNorm_apply]

/-- `qNorm` evaluates to `1` at `1`. -/
@[simp, grind =]
theorem qNorm_one : qNorm (1 : ℍ[ℚ,-a,-b]) = 1 := by simp [qNorm_apply]

/-- `qNorm` on coerced rational scalars `q : ℚ` is `q²`. -/
@[simp, grind =]
theorem qNorm_coe (q : ℚ) : qNorm (q : ℍ[ℚ,-a,-b]) = q ^ 2 := by simp [qNorm_apply]

/-- `qNorm` is invariant under quaternion conjugation. -/
@[simp, grind =]
theorem qNorm_star (x : ℍ[ℚ,-a,-b]) : qNorm (star x) = qNorm x :=
  QuaternionAlgebra.normForm_star (-a) 0 (-b) x

/-- `qNorm` is invariant under negation. -/
@[simp, grind =]
theorem qNorm_neg (x : ℍ[ℚ,-a,-b]) : qNorm (-x) = qNorm x := by simp [qNorm_apply]

/-- `qNorm` is multiplicative on `ℍ[ℚ,-a,-b]`. -/
@[simp, grind =]
theorem qNorm_mul (x y : ℍ[ℚ,-a,-b]) : qNorm (x * y) = qNorm x * qNorm y :=
  QuaternionAlgebra.normForm_mul (-a) 0 (-b) x y

/-- `qNorm` scales quadratically under rational scalar multiplication. -/
@[simp, grind =]
theorem qNorm_smul (q : ℚ) (x : ℍ[ℚ,-a,-b]) : qNorm (q • x) = q ^ 2 * qNorm x := by
  rw [← QuaternionAlgebra.coe_mul_eq_smul, qNorm_mul, qNorm_coe]

/-- `x * star x` equals the scalar `qNorm x`. -/
theorem self_mul_star_eq_qNorm (x : ℍ[ℚ,-a,-b]) :
    x * star x = (qNorm x : ℍ[ℚ,-a,-b]) :=
  QuaternionAlgebra.self_mul_star (-a) 0 (-b) x

/-- `star x * x` equals the scalar `qNorm x`. -/
theorem star_mul_self_eq_qNorm (x : ℍ[ℚ,-a,-b]) :
    star x * x = (qNorm x : ℍ[ℚ,-a,-b]) :=
  QuaternionAlgebra.star_mul_self (-a) 0 (-b) x

/-- `qNorm` is nonnegative whenever `0 ≤ a` and `0 ≤ b`. -/
theorem qNorm_nonneg (ha : 0 ≤ a) (hb : 0 ≤ b) (x : ℍ[ℚ,-a,-b]) : 0 ≤ qNorm x := by
  rw [qNorm_apply]
  positivity

/-- When `0 < a` and `0 < b`, `qNorm x = 0` if and only if `x = 0`. -/
theorem qNorm_eq_zero_iff (ha : 0 < a) (hb : 0 < b) {x : ℍ[ℚ,-a,-b]} :
    qNorm x = 0 ↔ x = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ qNorm_zero⟩
  rw [qNorm_apply] at hx
  have h0 : 0 ≤ x.re ^ 2 := sq_nonneg _
  have h1 : 0 ≤ a * x.imI ^ 2 := mul_nonneg ha.le (sq_nonneg _)
  have h2 : 0 ≤ b * x.imJ ^ 2 := mul_nonneg hb.le (sq_nonneg _)
  have h3 : 0 ≤ a * b * x.imK ^ 2 := mul_nonneg (mul_nonneg ha.le hb.le) (sq_nonneg _)
  have hre : x.re = 0 := sq_eq_zero_iff.mp (by linarith)
  have himI : x.imI = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith)).resolve_left ha.ne')
  have himJ : x.imJ = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith)).resolve_left hb.ne')
  have himK : x.imK = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith)).resolve_left (mul_pos ha hb).ne')
  ext <;> simp [hre, himI, himJ, himK]

/-- When `0 < a` and `0 < b`, every nonzero quaternion has strictly positive norm. -/
theorem qNorm_pos_of_ne_zero (ha : 0 < a) (hb : 0 < b) {x : ℍ[ℚ,-a,-b]} (hx : x ≠ 0) :
    0 < qNorm x :=
  lt_of_le_of_ne (qNorm_nonneg ha.le hb.le x) (Ne.symm ((qNorm_eq_zero_iff ha hb).not.mpr hx))

/-- When `0 < a` and `0 < b`, every nonzero element of `ℍ[ℚ,-a,-b]` is a unit. -/
theorem isUnit_of_ne_zero (ha : 0 < a) (hb : 0 < b) {x : ℍ[ℚ,-a,-b]} (hx : x ≠ 0) :
    IsUnit x :=
  (QuaternionAlgebra.isUnit_iff_normForm_isUnit (-a) 0 (-b) x).mpr
    (IsUnit.mk0 (qNorm x) (qNorm_pos_of_ne_zero ha hb hx).ne')

/-- For `0 < a` and `0 < b`, `ℍ[ℚ,-a,-b]` has no zero divisors. -/
theorem noZeroDivisors_of_pos (ha : 0 < a) (hb : 0 < b) : NoZeroDivisors ℍ[ℚ,-a,-b] where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} hxy := by
    have hnorm : qNorm x * qNorm y = 0 := by rw [← qNorm_mul, hxy, qNorm_zero]
    exact (mul_eq_zero.mp hnorm).imp (qNorm_eq_zero_iff ha hb).mp (qNorm_eq_zero_iff ha hb).mp

/-- Anisotropic definite rational quaternion algebras give a `DivisionRing` structure (kept as a
`def` so downstream code can use it explicitly without orphan global instances). -/
@[instance_reducible]
noncomputable def divisionRingOfPos (ha : 0 < a) (hb : 0 < b) : DivisionRing ℍ[ℚ,-a,-b] := by
  let _ := noZeroDivisors_of_pos ha hb
  exact DivisionRing.ofIsUnitOrEqZero fun x ↦ by
    by_cases hx : x = 0
    · exact Or.inr hx
    · exact Or.inl (isUnit_of_ne_zero ha hb hx)

end DefiniteAlgebra

section Orders

open TauCeti.IntegralOrder

variable {a b : ℚ}

/-- Coercion of an integer cast `(n : H)` to `ℍ[ℚ,-a,-b]` agrees with `(n : ℍ[ℚ,-a,-b])`. -/
theorem coe_intCast_order (H : Subalgebra ℤ ℍ[ℚ,-a,-b]) (n : ℤ) :
    ((n : H) : ℍ[ℚ,-a,-b]) = (n : ℍ[ℚ,-a,-b]) :=
  map_intCast H.val n

/-- Every element of a `ℤ`-subalgebra `H` that is a `ℤ`-order in `ℍ[ℚ,-a,-b]` has integer
reduced trace and integer reduced norm (`Reiner, Thm. 10.1`). -/
theorem reducedTrace_and_qNorm_mem_range_int {H : Subalgebra ℤ ℍ[ℚ,-a,-b]}
    (hH : IsOrder ℚ H) {x : ℍ[ℚ,-a,-b]} (hx : x ∈ H) :
    QuaternionAlgebra.reducedTrace (-a) 0 (-b) x ∈ Set.range (Int.cast : ℤ → ℚ) ∧
      qNorm x ∈ Set.range (Int.cast : ℤ → ℚ) := by
  have hint : IsIntegral ℤ x := hH.isIntegral hx
  obtain ⟨f, hf_monic, hf_eval⟩ := hint
  by_cases hscal : x ∈ Set.range (algebraMap ℚ ℍ[ℚ,-a,-b])
  · obtain ⟨q, rfl⟩ := hscal
    have hq_int : IsIntegral ℤ q := by
      refine ⟨f, hf_monic, ?_⟩
      have heval : (algebraMap ℚ ℍ[ℚ,-a,-b]) (Polynomial.aeval q f) = 0 := by
        rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
        have hcomp :
            (algebraMap ℚ ℍ[ℚ,-a,-b]).comp (algebraMap ℤ ℚ) = algebraMap ℤ ℍ[ℚ,-a,-b] :=
          RingHom.ext_int _ _
        rw [hcomp]
        exact hf_eval
      exact QuaternionAlgebra.algebraMap_injective heval
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq_int
    refine ⟨⟨2 * z, ?_⟩, ⟨z ^ 2, ?_⟩⟩
    · simp only [← hz, eq_intCast, QuaternionAlgebra.reducedTrace_algebraMap, Int.cast_mul,
        Int.cast_ofNat]
    · simp only [← hz, eq_intCast, QuaternionAlgebra.coe_algebraMap, qNorm_coe, Int.cast_pow]
  · have hmin : minpoly ℚ x = QuaternionAlgebra.reducedCharpoly (-a) 0 (-b) x :=
      QuaternionAlgebra.minpoly_eq_reducedCharpoly_of_not_mem_range hscal
    have hdvd : minpoly ℚ x ∣ f.map (algebraMap ℤ ℚ) := by
      apply minpoly.dvd ℚ x
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcomp :
          (algebraMap ℚ ℍ[ℚ,-a,-b]).comp (algebraMap ℤ ℚ) = algebraMap ℤ ℍ[ℚ,-a,-b] :=
        RingHom.ext_int _ _
      rw [hcomp]
      exact hf_eval
    obtain ⟨g, hg⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ hf_monic hdvd
    have hlc : (minpoly ℚ x).leadingCoeff = 1 :=
      (minpoly.monic (QuaternionAlgebra.isIntegral_quaternionAlgebra x)).leadingCoeff
    rw [hlc, map_one, mul_one] at hg
    have hg_eq : g.map (algebraMap ℤ ℚ) =
        QuaternionAlgebra.reducedCharpoly (-a) 0 (-b) x := hg.trans hmin
    have hcoeff1 := congrArg (fun p : Polynomial ℚ ↦ p.coeff 1) hg_eq
    have hcoeff0 := congrArg (fun p : Polynomial ℚ ↦ p.coeff 0) hg_eq
    simp only [Polynomial.coeff_map, eq_intCast, QuaternionAlgebra.coeff_reducedCharpoly_one,
      QuaternionAlgebra.coeff_reducedCharpoly_zero] at hcoeff1 hcoeff0
    refine ⟨⟨-g.coeff 1, ?_⟩, ⟨g.coeff 0, ?_⟩⟩
    · simp [hcoeff1]
    · exact hcoeff0

/-- The reduced norm of any element of a `ℤ`-order `H` in `ℍ[ℚ,-a,-b]` is an integer. -/
theorem qNorm_mem_range_int {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (hH : IsOrder ℚ H)
    {x : ℍ[ℚ,-a,-b]} (hx : x ∈ H) :
    qNorm x ∈ Set.range (Int.cast : ℤ → ℚ) :=
  (reducedTrace_and_qNorm_mem_range_int hH hx).2

/-- The reduced trace of any element of a `ℤ`-order `H` in `ℍ[ℚ,-a,-b]` is an integer. -/
theorem reducedTrace_mem_range_int {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (hH : IsOrder ℚ H)
    {x : ℍ[ℚ,-a,-b]} (hx : x ∈ H) :
    QuaternionAlgebra.reducedTrace (-a) 0 (-b) x ∈ Set.range (Int.cast : ℤ → ℚ) :=
  (reducedTrace_and_qNorm_mem_range_int hH hx).1

/-- Every `ℤ`-order `H` in `ℍ[ℚ,-a,-b]` is closed under quaternion conjugation `star`. -/
theorem star_mem_of_isOrder {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (hH : IsOrder ℚ H)
    {x : ℍ[ℚ,-a,-b]} (hx : x ∈ H) : star x ∈ H := by
  obtain ⟨t, ht⟩ := reducedTrace_mem_range_int hH hx
  have hstar : star x = algebraMap ℤ ℍ[ℚ,-a,-b] t - x := by
    rw [QuaternionAlgebra.star_eq_reducedTrace_sub, ← QuaternionAlgebra.coe_algebraMap,
      IsScalarTower.algebraMap_apply ℤ ℚ ℍ[ℚ,-a,-b], eq_intCast, ht]
  rw [hstar]
  exact H.sub_mem (H.algebraMap_mem t) hx

/-- Integer-valued reduced norm `intNorm hH α : ℤ` for an element `α` of a `ℤ`-order `H`. -/
noncomputable def intNorm {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (hH : IsOrder ℚ H) (α : H) : ℤ :=
  (qNorm_mem_range_int hH α.2).choose

/-- Defining property of `intNorm`: casting `intNorm hH α` to `ℚ` equals
`qNorm (α : ℍ[ℚ,-a,-b])`. -/
@[simp, grind =]
theorem coe_intNorm {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (hH : IsOrder ℚ H) (α : H) :
    (intNorm hH α : ℚ) = qNorm (α : ℍ[ℚ,-a,-b]) :=
  (qNorm_mem_range_int hH α.2).choose_spec

/-- `intNorm` vanishes at `0`. -/
@[simp, grind =]
theorem intNorm_zero {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (hH : IsOrder ℚ H) :
    intNorm hH 0 = 0 := by
  apply Int.cast_injective (α := ℚ)
  simp only [coe_intNorm, ZeroMemClass.coe_zero, qNorm_zero, Int.cast_zero]

/-- `intNorm` evaluates to `1` at `1`. -/
@[simp, grind =]
theorem intNorm_one {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (hH : IsOrder ℚ H) :
    intNorm hH 1 = 1 := by
  apply Int.cast_injective (α := ℚ)
  simp only [coe_intNorm, OneMemClass.coe_one, qNorm_one, Int.cast_one]

/-- `intNorm` on coerced integers `n : ℤ` is `n²`. -/
@[simp, grind =]
theorem intNorm_intCast {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (hH : IsOrder ℚ H) (n : ℤ) :
    intNorm hH (n : H) = n ^ 2 := by
  apply Int.cast_injective (α := ℚ)
  rw [coe_intNorm, coe_intCast_order, ← QuaternionAlgebra.coe_intCast, qNorm_coe, Int.cast_pow]

/-- `intNorm` on coerced natural numbers `n : ℕ` is `n²`. -/
@[simp, grind =]
theorem intNorm_natCast {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (hH : IsOrder ℚ H) (n : ℕ) :
    intNorm hH (n : H) = (n : ℤ) ^ 2 := by
  simpa using intNorm_intCast hH (n : ℤ)

/-- `intNorm` is multiplicative on `H`. -/
@[simp, grind =]
theorem intNorm_mul {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (hH : IsOrder ℚ H) (α β : H) :
    intNorm hH (α * β) = intNorm hH α * intNorm hH β := by
  apply Int.cast_injective (α := ℚ)
  simp only [coe_intNorm, Subalgebra.coe_mul, qNorm_mul, Int.cast_mul]

/-- `intNorm` is invariant under negation on `H`. -/
@[simp, grind =]
theorem intNorm_neg {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (hH : IsOrder ℚ H) (α : H) :
    intNorm hH (-α) = intNorm hH α := by
  apply Int.cast_injective (α := ℚ)
  simp only [coe_intNorm, NegMemClass.coe_neg, qNorm_neg]

/-- Quaternion conjugation restricted to an order `H` (`star_mem_of_isOrder`). -/
def starOrder {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (hH : IsOrder ℚ H) (α : H) : H :=
  ⟨star (α : ℍ[ℚ,-a,-b]), star_mem_of_isOrder hH α.2⟩

/-- Coercion of `starOrder hH α` to `ℍ[ℚ,-a,-b]` is `star (α : ℍ[ℚ,-a,-b])`. -/
@[simp, grind =]
theorem coe_starOrder {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (hH : IsOrder ℚ H) (α : H) :
    (starOrder hH α : ℍ[ℚ,-a,-b]) = star (α : ℍ[ℚ,-a,-b]) :=
  rfl

/-- `starOrder` is an involution on `H`. -/
@[simp, grind =]
theorem starOrder_starOrder {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (hH : IsOrder ℚ H) (α : H) :
    starOrder hH (starOrder hH α) = α :=
  Subtype.ext (star_star (α : ℍ[ℚ,-a,-b]))

/-- `starOrder` reverses multiplication on `H`. -/
@[simp, grind =]
theorem starOrder_mul {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (hH : IsOrder ℚ H) (α β : H) :
    starOrder hH (α * β) = starOrder hH β * starOrder hH α :=
  Subtype.ext (star_mul (α : ℍ[ℚ,-a,-b]) (β : ℍ[ℚ,-a,-b]))

/-- `starOrder` preserves addition on `H`. -/
@[simp, grind =]
theorem starOrder_add {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (hH : IsOrder ℚ H) (α β : H) :
    starOrder hH (α + β) = starOrder hH α + starOrder hH β :=
  Subtype.ext (star_add (α : ℍ[ℚ,-a,-b]) (β : ℍ[ℚ,-a,-b]))

/-- `starOrder` fixes integer casts in `H`. -/
@[simp, grind =]
theorem starOrder_intCast {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (hH : IsOrder ℚ H) (n : ℤ) :
    starOrder hH (n : H) = n :=
  Subtype.ext (by simp [← QuaternionAlgebra.coe_intCast])

/-- `α * starOrder hH α` equals `(intNorm hH α : H)` inside `H`. -/
theorem mul_starOrder_eq_intNorm {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (hH : IsOrder ℚ H) (α : H) :
    α * starOrder hH α = (intNorm hH α : H) :=
  Subtype.ext <| by
    rw [Subalgebra.coe_mul, coe_starOrder, self_mul_star_eq_qNorm, ← coe_intNorm,
      coe_intCast_order, QuaternionAlgebra.coe_intCast]

/-- `starOrder hH α * α` equals `(intNorm hH α : H)` inside `H`. -/
theorem starOrder_mul_eq_intNorm {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (hH : IsOrder ℚ H) (α : H) :
    starOrder hH α * α = (intNorm hH α : H) :=
  Subtype.ext <| by
    rw [Subalgebra.coe_mul, coe_starOrder, star_mul_self_eq_qNorm, ← coe_intNorm,
      coe_intCast_order, QuaternionAlgebra.coe_intCast]

/-- `intNorm` is invariant under `starOrder`. -/
@[simp, grind =]
theorem intNorm_starOrder {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (hH : IsOrder ℚ H) (α : H) :
    intNorm hH (starOrder hH α) = intNorm hH α := by
  apply Int.cast_injective (α := ℚ)
  simp only [coe_intNorm, coe_starOrder, qNorm_star]

/-- Bundled ring isomorphism `H ≃+* Hᵐᵒᵖ` induced by quaternion conjugation `starOrder`. -/
def orderStarEquivOp {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (hH : IsOrder ℚ H) : H ≃+* Hᵐᵒᵖ where
  toFun α := MulOpposite.op (starOrder hH α)
  invFun x := starOrder hH (MulOpposite.unop x)
  left_inv α := starOrder_starOrder hH α
  right_inv x := by simp
  map_mul' α β := by simp [MulOpposite.op_mul]
  map_add' α β := by simp

/-- Left PID (`IsPrincipalIdealRing H`) and right PID (`IsPrincipalIdealRing Hᵐᵒᵖ`) are
equivalent for any order `H` in `ℍ[ℚ,-a,-b]`, via the conjugation anti-isomorphism. -/
theorem isPrincipalIdealRing_iff_mulOpposite {H : Subalgebra ℤ ℍ[ℚ,-a,-b]}
    (hH : IsOrder ℚ H) :
    IsPrincipalIdealRing H ↔ IsPrincipalIdealRing Hᵐᵒᵖ := by
  let e := orderStarEquivOp hH
  have of_equiv : ∀ {R S : Type _} [Ring R] [Ring S],
      (R ≃+* S) → IsPrincipalIdealRing R → IsPrincipalIdealRing S := by
    intro R S _ _ f hR
    refine ⟨fun I ↦ ?_⟩
    let J : Ideal R := I.comap f.toRingHom
    obtain ⟨g, hg⟩ := hR.principal J
    refine ⟨f g, Submodule.ext fun y ↦ ?_⟩
    have hy : y ∈ I ↔ f.symm y ∈ J := by
      rw [Ideal.mem_comap]
      simp
    rw [hy, hg, Submodule.mem_span_singleton, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨r, hr⟩
      refine ⟨f r, ?_⟩
      apply f.symm.injective
      simpa using hr
    · rintro ⟨s, hs⟩
      refine ⟨f.symm s, ?_⟩
      simpa using congrArg f.symm hs
  exact ⟨of_equiv e, of_equiv e.symm⟩

section DefiniteOrder

/-- Any `ℤ`-order `H` in `ℍ[ℚ,-a,-b]` (`a, b > 0`) is a (possibly noncommutative) domain. -/
theorem isDomain_of_isOrder (ha : 0 < a) (hb : 0 < b) (H : Subalgebra ℤ ℍ[ℚ,-a,-b]) :
    IsDomain H := by
  have : NoZeroDivisors ℍ[ℚ,-a,-b] := noZeroDivisors_of_pos ha hb
  have : NoZeroDivisors H := Subtype.coe_injective.noZeroDivisors _ rfl (fun _ _ ↦ rfl)
  exact NoZeroDivisors.to_isDomain H

/-- For `0 < a` and `0 < b`, `intNorm hH α` is nonnegative for every `α : H`. -/
theorem intNorm_nonneg (ha : 0 < a) (hb : 0 < b) {H : Subalgebra ℤ ℍ[ℚ,-a,-b]}
    (hH : IsOrder ℚ H) (α : H) :
    0 ≤ intNorm hH α := by
  exact_mod_cast (coe_intNorm hH α).symm ▸ qNorm_nonneg ha.le hb.le (α : ℍ[ℚ,-a,-b])

/-- For `0 < a` and `0 < b`, `intNorm hH α = 0` if and only if `α = 0`. -/
@[simp, grind =]
theorem intNorm_eq_zero_iff (ha : 0 < a) (hb : 0 < b) {H : Subalgebra ℤ ℍ[ℚ,-a,-b]}
    (hH : IsOrder ℚ H) {α : H} :
    intNorm hH α = 0 ↔ α = 0 := by
  rw [← Int.cast_inj (α := ℚ), coe_intNorm, Int.cast_zero, qNorm_eq_zero_iff ha hb,
    ZeroMemClass.coe_eq_zero]

/-- For `0 < a` and `0 < b`, `0 < intNorm hH α` whenever `α ≠ 0`. -/
theorem intNorm_pos_of_ne_zero (ha : 0 < a) (hb : 0 < b) {H : Subalgebra ℤ ℍ[ℚ,-a,-b]}
    (hH : IsOrder ℚ H) {α : H} (hα : α ≠ 0) : 0 < intNorm hH α :=
  lt_of_le_of_ne (intNorm_nonneg ha hb hH α) (Ne.symm ((intNorm_eq_zero_iff ha hb hH).not.mpr hα))

/-- Natural-number reduced norm `natNorm hH α : ℕ` on an order `H` in a definite algebra. -/
noncomputable def natNorm {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (hH : IsOrder ℚ H) (α : H) : ℕ :=
  (intNorm hH α).toNat

/-- Casting `natNorm hH α` back to `ℤ` recovers `intNorm hH α`. -/
@[simp, grind =]
theorem coe_natNorm (ha : 0 < a) (hb : 0 < b) {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (hH : IsOrder ℚ H)
    (α : H) :
    (natNorm hH α : ℤ) = intNorm hH α :=
  Int.toNat_of_nonneg (intNorm_nonneg ha hb hH α)

/-- Casting `natNorm hH α` to `ℚ` equals `qNorm (α : ℍ[ℚ,-a,-b])`. -/
@[simp, grind =]
theorem ratCast_natNorm (ha : 0 < a) (hb : 0 < b) {H : Subalgebra ℤ ℍ[ℚ,-a,-b]}
    (hH : IsOrder ℚ H) (α : H) :
    (natNorm hH α : ℚ) = qNorm (α : ℍ[ℚ,-a,-b]) := by
  rw [← Int.cast_natCast, coe_natNorm ha hb hH α, coe_intNorm]

/-- `natNorm` vanishes at `0`. -/
@[simp, grind =]
theorem natNorm_zero {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (hH : IsOrder ℚ H) :
    natNorm hH 0 = 0 := by
  simp [natNorm]

/-- `natNorm` evaluates to `1` at `1`. -/
@[simp, grind =]
theorem natNorm_one {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (hH : IsOrder ℚ H) :
    natNorm hH 1 = 1 := by
  simp [natNorm]

/-- `natNorm` is multiplicative on `H`. -/
@[simp, grind =]
theorem natNorm_mul (ha : 0 < a) (hb : 0 < b) {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (hH : IsOrder ℚ H)
    (α β : H) :
    natNorm hH (α * β) = natNorm hH α * natNorm hH β := by
  apply Int.ofNat.inj
  simp [coe_natNorm ha hb hH]

/-- `natNorm` vanishes on `α : H` if and only if `α = 0`. -/
@[simp, grind =]
theorem natNorm_eq_zero_iff (ha : 0 < a) (hb : 0 < b) {H : Subalgebra ℤ ℍ[ℚ,-a,-b]}
    (hH : IsOrder ℚ H) {α : H} :
    natNorm hH α = 0 ↔ α = 0 := by
  rw [← Int.ofNat_inj, coe_natNorm ha hb hH]
  exact_mod_cast intNorm_eq_zero_iff ha hb hH

/-- `0 < natNorm hH α` whenever `α ≠ 0`. -/
theorem natNorm_pos_of_ne_zero (ha : 0 < a) (hb : 0 < b) {H : Subalgebra ℤ ℍ[ℚ,-a,-b]}
    (hH : IsOrder ℚ H) {α : H} (hα : α ≠ 0) : 0 < natNorm hH α :=
  Nat.pos_of_ne_zero ((natNorm_eq_zero_iff ha hb hH).not.mpr hα)

/-- Unit characterization in an order `H`: `IsUnit α ↔ natNorm hH α = 1`. -/
theorem isUnit_iff_natNorm_eq_one (ha : 0 < a) (hb : 0 < b) {H : Subalgebra ℤ ℍ[ℚ,-a,-b]}
    (hH : IsOrder ℚ H) {α : H} :
    IsUnit α ↔ natNorm hH α = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have hmul : natNorm hH (u : H) * natNorm hH (↑u⁻¹ : H) = 1 := by
      rw [← natNorm_mul ha hb hH, Units.mul_inv, natNorm_one]
    exact Nat.eq_one_of_mul_eq_one_right hmul
  · intro h1
    have hint1 : intNorm hH α = 1 := by
      rw [← coe_natNorm ha hb hH α, h1]
      rfl
    refine ⟨⟨α, starOrder hH α, ?_, ?_⟩, rfl⟩
    · rw [mul_starOrder_eq_intNorm, hint1, Int.cast_one]
    · rw [starOrder_mul_eq_intNorm, hint1, Int.cast_one]

/-- Unit characterization in terms of `intNorm`: `IsUnit α ↔ intNorm hH α = 1`. -/
theorem isUnit_iff_intNorm_eq_one (ha : 0 < a) (hb : 0 < b) {H : Subalgebra ℤ ℍ[ℚ,-a,-b]}
    (hH : IsOrder ℚ H) {α : H} :
    IsUnit α ↔ intNorm hH α = 1 := by
  rw [isUnit_iff_natNorm_eq_one ha hb hH, ← coe_natNorm ha hb hH α]
  exact ⟨fun h ↦ by simp [h], fun h ↦ by omega⟩

/-- Every element `ρ` of `ℍ[ℚ,-a,-b]` has a positive natural multiple `n • ρ` inside `H`
(and if `ρ ∉ H`, then `1 < n`). -/
theorem exists_pos_nat_smul_mem {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (hH : IsOrder ℚ H)
    (ρ : ℍ[ℚ,-a,-b]) :
    ∃ n : ℕ, 0 < n ∧ (n : ℚ) • ρ ∈ H := by
  have hmem : ρ ∈ Submodule.span ℚ (H : Set ℍ[ℚ,-a,-b]) := by
    rw [hH.span_eq_top]
    exact Submodule.mem_top
  refine Submodule.span_induction (p := fun x _ ↦ ∃ n : ℕ, 0 < n ∧ (n : ℚ) • x ∈ H)
    ?_ ?_ ?_ ?_ hmem
  · intro x hx
    exact ⟨1, Nat.one_pos, by simpa using hx⟩
  · exact ⟨1, Nat.one_pos, by simp⟩
  · rintro x y _ _ ⟨n, hn, hnx⟩ ⟨m, hm, hmy⟩
    refine ⟨n * m, Nat.mul_pos hn hm, ?_⟩
    rw [smul_add]
    have h1 : ((n * m : ℕ) : ℚ) • x = (m : ℤ) • ((n : ℚ) • x) := by
      rw [Nat.cast_mul, mul_comm, mul_smul, ← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast]
    have h2 : ((n * m : ℕ) : ℚ) • y = (n : ℤ) • ((m : ℚ) • y) := by
      rw [Nat.cast_mul, mul_smul, ← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast]
    exact H.add_mem (h1 ▸ zsmul_mem hnx _) (h2 ▸ zsmul_mem hmy _)
  · rintro q x _ ⟨n, hn, hnx⟩
    refine ⟨q.den * n, Nat.mul_pos q.pos hn, ?_⟩
    have hq : (q.den : ℚ) * q = (q.num : ℚ) := Rat.den_mul_eq_num q
    have hsmul : ((q.den * n : ℕ) : ℚ) • (q • x) = (q.num : ℤ) • ((n : ℚ) • x) := by
      rw [Nat.cast_mul, smul_smul, mul_right_comm _ _ q, hq, mul_smul,
        ← Int.cast_smul_eq_zsmul ℚ]
    exact hsmul ▸ zsmul_mem hnx _

/-- Every element `ρ ∉ H` has an integer multiplier `n > 1` with `(n : ℚ) • ρ ∈ H`. -/
theorem exists_one_lt_nat_smul_mem {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (hH : IsOrder ℚ H)
    {ρ : ℍ[ℚ,-a,-b]} (hρ : ρ ∉ H) :
    ∃ n : ℕ, 1 < n ∧ (n : ℚ) • ρ ∈ H := by
  obtain ⟨n, hn, hmem⟩ := exists_pos_nat_smul_mem hH ρ
  refine ⟨n, ?_, hmem⟩
  rcases Nat.lt_trichotomy 1 n with hlt | rfl | hgt
  · exact hlt
  · exact absurd (by simpa using hmem) hρ
  · omega

end DefiniteOrder

end Orders

section Primitivity

open TauCeti.IntegralOrder

variable {a b : ℚ}

/-- An element `α` of an order `H` is **primitive** if no integer `n ≠ -1, 1` divides `α` in `H`. -/
def IsPrimitive {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (α : H) : Prop :=
  ∀ n : ℤ, n ≠ -1 → n ≠ 1 → ¬ ((n : H) ∣ α)

/-- Definitional formula for `IsPrimitive`. -/
lemma isPrimitive_def {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (α : H) :
    IsPrimitive α = ∀ n : ℤ, n ≠ -1 → n ≠ 1 → ¬ ((n : H) ∣ α) :=
  rfl

/-- Unfolding characterization of `IsPrimitive`. -/
@[simp, grind =]
theorem isPrimitive_iff {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} {α : H} :
    IsPrimitive α ↔ ∀ n : ℤ, n ≠ -1 → n ≠ 1 → ¬ ((n : H) ∣ α) :=
  Iff.rfl

/-- Natural-number formulation of primitivity: `IsPrimitive α` iff no `n > 1` divides `α`. -/
theorem isPrimitive_iff_nat {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} {α : H} :
    IsPrimitive α ↔ ∀ n : ℕ, 1 < n → ¬ ((n : H) ∣ α) := by
  constructor
  · intro h n hn hdvd
    exact h (n : ℤ) (by omega) (by omega) (by simpa using hdvd)
  · intro h n hn1 hn2 ⟨q, hq⟩
    rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
    · rcases k with _ | _ | k
      · apply h 2 (by decide)
        exact ⟨0, by simpa using hq⟩
      · exact absurd rfl hn2
      · exact h (k + 1 + 1) (by omega) ⟨q, by simpa using hq⟩
    · rcases k with _ | _ | k
      · apply h 2 (by decide)
        exact ⟨0, by simpa using hq⟩
      · exact absurd rfl hn1
      · exact h (k + 1 + 1) (by omega) ⟨-q, by rw [hq]; push_cast; noncomm_ring⟩

/-- Every primitive element of an order `H` is nonzero. -/
theorem IsPrimitive.ne_zero {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} {α : H} (hα : IsPrimitive α) :
    α ≠ 0 := by
  intro h0
  subst h0
  exact hα 2 (by decide) (by decide) (dvd_zero _)

/-- Any right divisor of a primitive element in `H` is again primitive. -/
theorem IsPrimitive.of_mul_left {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} {α β : H}
    (h : IsPrimitive (α * β)) : IsPrimitive β := by
  intro n hn1 hn2 ⟨q, hq⟩
  refine h n hn1 hn2 ⟨α * q, ?_⟩
  rw [hq]
  have hcomm : (n : H) * α = α * (n : H) := by
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, coe_intCast_order, ← QuaternionAlgebra.coe_intCast]
    exact QuaternionAlgebra.coe_commutes (n : ℚ) (α : ℍ[ℚ,-a,-b])
  calc α * ((n : H) * q) = (α * (n : H)) * q := (mul_assoc _ _ _).symm
    _ = ((n : H) * α) * q := by rw [hcomm]
    _ = (n : H) * (α * q) := mul_assoc _ _ _

/-- Any left factor of a primitive product in `H` is primitive. -/
theorem IsPrimitive.of_mul_right {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} {α β : H}
    (h : IsPrimitive (α * β)) : IsPrimitive α := by
  intro n hn1 hn2 ⟨q, hq⟩
  refine h n hn1 hn2 ⟨q * β, ?_⟩
  rw [hq, mul_assoc]

/-- An element `π` of `H` is a **prime quaternion** if it is irreducible in `H` (not a unit,
and any factorization `π = α * β` has `α` or `β` a unit). -/
def IsPrimeQuaternion {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (π : H) : Prop :=
  Irreducible π

/-- Unfolding characterization of `IsPrimeQuaternion`. -/
@[simp, grind =]
theorem isPrimeQuaternion_iff {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} {π : H} :
    IsPrimeQuaternion π ↔ Irreducible π :=
  Iff.rfl

/-- Any element of `H` whose reduced norm is a rational prime is a prime quaternion. -/
theorem isPrimeQuaternion_of_prime_natNorm (ha : 0 < a) (hb : 0 < b)
    {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (hH : IsOrder ℚ H) {π : H}
    (hp : Nat.Prime (natNorm hH π)) : IsPrimeQuaternion π := by
  refine ⟨?_, fun {α β} hπ ↦ ?_⟩
  · rw [isUnit_iff_natNorm_eq_one ha hb hH]
    exact hp.ne_one
  · have hmul : natNorm hH α * natNorm hH β = natNorm hH π := by
      rw [← natNorm_mul ha hb hH, hπ]
    rcases hp.eq_one_or_self_of_dvd _ ⟨_, hmul.symm⟩ with hα1 | hαp
    · exact Or.inl ((isUnit_iff_natNorm_eq_one ha hb hH).mpr hα1)
    · rw [hαp] at hmul
      have hβ1 : natNorm hH β = 1 :=
        Nat.eq_of_mul_eq_mul_left hp.pos (hmul.trans (mul_one _).symm)
      exact Or.inr ((isUnit_iff_natNorm_eq_one ha hb hH).mpr hβ1)

end Primitivity

end Papers.arxiv_2506_22651
