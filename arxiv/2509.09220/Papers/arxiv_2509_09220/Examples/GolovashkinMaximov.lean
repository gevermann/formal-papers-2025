module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karol Herrera, Sebastián Higuera, Andrés
   Rubiano, "On the annihilator condition for skew PBW extensions", arXiv:2509.09220v2,
   https://arxiv.org/abs/2509.09220v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_09220.MainResults
public import PaperLib.Algebra.OreExtension.Basic
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.RingQuot
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Section 4, Example 1: Golovashkin–Maximov Quadratic Algebras

Formalization of the first example in Section 4 (`main.tex`, lines
447–463) of Herrera, Higuera, and Rubiano, *On the annihilator condition for skew PBW extensions*
(`arXiv:2509.09220v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2509_09220.GMRel`, `Papers.arxiv_2509_09220.GMAlgebra`: the quadratic
  Golovashkin–Maximov algebra `Q(a, b, c)` presented as a quotient of `FreeAlgebra k (Fin 2)`
  by `y * x = a * x^2 + b * x * y + c * y^2`, with generators `gmX`, `gmY` and universal
  `k`-algebra lift `liftGMAlgHom`.
* `Papers.arxiv_2509_09220.gmEndo`, `Papers.arxiv_2509_09220.gmDeriv`,
  `Papers.arxiv_2509_09220.gmOreEquiv`: realization of `Q(a, b, 0)` as the Ore extension
  `k[x][y; σ, δ]` with `σ(p(x)) = p(b * x)` and `δ(x^m) = a * (∑ j < m, b^j) * x^(m + 1)`.
* `Papers.arxiv_2509_09220.gmAlgebra_zero_two_zero_equiv_oreExtension`,
  `Papers.arxiv_2509_09220.not_gmAlgebra_never_skewPolynomial`: counterexample and
  refutation of the claim at `main.tex:455` that `Q(a, b, c)` is never a skew polynomial ring of
  `k[x]` when `(a, b, c) ≠ (0, 0, 0)`. Already for `(a, b, c) = (0, 2, 0)` over `ℚ`, `Q(0, 2, 0)`
  is isomorphic to the pure skew polynomial ring `ℚ[x][y; σ₂]` with zero derivation and bijective
  automorphism `σ₂(x) = 2 * x`.
* `Papers.arxiv_2509_09220.gmSPBW`,
  `Papers.arxiv_2509_09220.gmAlgebra_hasRightAnnihilatorCondition`,
  `Papers.arxiv_2509_09220.gmAlgebra_hasLeftAnnihilatorCondition`: when `c = 0` and `b ≠ 0`
  over a field `k`, `Q(a, b, 0)` is a bijective, `Σ`-rigid, `(Σ, Δ)`-compatible, `(SA1)` skew PBW
  extension of `k[x]`, and satisfies right and left Property `(a.c.)` via Theorems 3.2–3.5.
* `Papers.arxiv_2509_09220.gmAlgebra_one_two_zero_witness`: concrete noncommutative witness
  `Q(1, 2, 0)` over `ℚ` satisfying `y * x ≠ x * y` and both annihilator conditions.
-/

public section

namespace Papers.arxiv_2509_09220

open Ring SkewPBWExtension

universe u v

/-! ### 1. Presentation of the Golovashkin–Maximov algebra `Q(a, b, c)` -/

section Presentation

/-- Defining quadratic relation `y * x = a * x^2 + b * x * y + c * y^2` for the
Golovashkin–Maximov algebra `Q(a, b, c)` in `FreeAlgebra k (Fin 2)` (with `0 ↦ x`, `1 ↦ y`). -/
inductive GMRel (k : Type u) [CommRing k] (a b c : k) :
    FreeAlgebra k (Fin 2) → FreeAlgebra k (Fin 2) → Prop
  | rel : GMRel k a b c
      (FreeAlgebra.ι k 1 * FreeAlgebra.ι k 0)
      (a • (FreeAlgebra.ι k 0 ^ 2) + b • (FreeAlgebra.ι k 0 * FreeAlgebra.ι k 1) +
        c • (FreeAlgebra.ι k 1 ^ 2))

/-- The Golovashkin–Maximov quadratic algebra `Q(a, b, c)` over a commutative ring `k`. -/
abbrev GMAlgebra (k : Type u) [CommRing k] (a b c : k) : Type u :=
  RingQuot (GMRel k a b c)

/-- The first generator `x` of `GMAlgebra k a b c`. -/
def gmX {k : Type u} [CommRing k] {a b c : k} : GMAlgebra k a b c :=
  RingQuot.mkAlgHom k (GMRel k a b c) (FreeAlgebra.ι k 0)

/-- The second generator `y` of `GMAlgebra k a b c`. -/
def gmY {k : Type u} [CommRing k] {a b c : k} : GMAlgebra k a b c :=
  RingQuot.mkAlgHom k (GMRel k a b c) (FreeAlgebra.ι k 1)

/-- Definitional characterization of `gmX`. -/
theorem gmX_def {k : Type u} [CommRing k] {a b c : k} :
    (gmX : GMAlgebra k a b c) = RingQuot.mkAlgHom k (GMRel k a b c) (FreeAlgebra.ι k 0) := by
  rw [gmX]

/-- Definitional characterization of `gmY`. -/
theorem gmY_def {k : Type u} [CommRing k] {a b c : k} :
    (gmY : GMAlgebra k a b c) = RingQuot.mkAlgHom k (GMRel k a b c) (FreeAlgebra.ι k 1) := by
  rw [gmY]

/-- The defining quadratic commutation relation `y * x = a • x^2 + b • (x * y) + c • y^2` in
`GMAlgebra k a b c`. -/
theorem gmY_mul_gmX {k : Type u} [CommRing k] (a b c : k) :
    (gmY : GMAlgebra k a b c) * gmX =
      a • gmX ^ 2 + b • (gmX * gmY) + c • gmY ^ 2 := by
  have h := RingQuot.mkAlgHom_rel k (GMRel.rel (k := k) (a := a) (b := b) (c := c))
  simpa [gmX, gmY, map_mul, map_add, map_smul, map_pow] using h

/-- The canonical `k`-algebra homomorphism `k[x] →ₐ[k] Q(a, b, c)` sending `X` to `gmX`. -/
noncomputable def gmAlgHom (k : Type u) [CommRing k] (a b c : k) :
    Polynomial k →ₐ[k] GMAlgebra k a b c :=
  Polynomial.aeval gmX

/-- Evaluation formula for `gmAlgHom`. -/
theorem gmAlgHom_apply {k : Type u} [CommRing k] (a b c : k) (p : Polynomial k) :
    gmAlgHom k a b c p = Polynomial.aeval gmX p := by
  rw [gmAlgHom]

/-- `gmAlgHom` maps `Polynomial.X` to `gmX`. -/
@[simp]
theorem gmAlgHom_X {k : Type u} [CommRing k] (a b c : k) :
    gmAlgHom k a b c Polynomial.X = gmX := by
  simp [gmAlgHom]

/-- `gmAlgHom` maps constant polynomials `Polynomial.C r` to `algebraMap k _ r`. -/
@[simp]
theorem gmAlgHom_C {k : Type u} [CommRing k] (a b c r : k) :
    gmAlgHom k a b c (Polynomial.C r) = algebraMap k (GMAlgebra k a b c) r := by
  simp [gmAlgHom]

/-- Universal `k`-algebra homomorphism out of `GMAlgebra k a b c` determined by images `x, y`
satisfying `y * x = a • x^2 + b • (x * y) + c • y^2`. -/
noncomputable def liftGMAlgHom {k : Type u} [CommRing k] {a b c : k}
    {S : Type v} [Semiring S] [Algebra k S] (x y : S)
    (hrel : y * x = a • x ^ 2 + b • (x * y) + c • y ^ 2) :
    GMAlgebra k a b c →ₐ[k] S :=
  let gen : Fin 2 → S := fun i ↦ match i with | ⟨0, _⟩ => x | ⟨1, _⟩ => y
  RingQuot.liftAlgHom k
    ⟨FreeAlgebra.lift k gen, fun u v huv ↦ by
      cases huv
      simp [gen, map_mul, map_add, map_smul, map_pow, hrel]⟩

/-- `liftGMAlgHom` evaluates to `x` at `gmX`. -/
@[simp]
theorem liftGMAlgHom_gmX {k : Type u} [CommRing k] {a b c : k}
    {S : Type v} [Semiring S] [Algebra k S] (x y : S)
    (hrel : y * x = a • x ^ 2 + b • (x * y) + c • y ^ 2) :
    liftGMAlgHom x y hrel gmX = x := by
  simp [liftGMAlgHom, gmX]

/-- `liftGMAlgHom` evaluates to `y` at `gmY`. -/
@[simp]
theorem liftGMAlgHom_gmY {k : Type u} [CommRing k] {a b c : k}
    {S : Type v} [Semiring S] [Algebra k S] (x y : S)
    (hrel : y * x = a • x ^ 2 + b • (x * y) + c • y ^ 2) :
    liftGMAlgHom x y hrel gmY = y := by
  simp [liftGMAlgHom, gmY]

/-- Two `k`-algebra homomorphisms out of `GMAlgebra k a b c` agree if they agree on `gmX` and
`gmY`. -/
theorem gmAlgHom_ext {k : Type u} [CommRing k] {a b c : k}
    {S : Type v} [Semiring S] [Algebra k S] {f g : GMAlgebra k a b c →ₐ[k] S}
    (hx : f gmX = g gmX) (hy : f gmY = g gmY) : f = g := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  ext i
  rcases i with ⟨i, hi⟩
  match i with
  | 0 => exact hx
  | 1 => exact hy

end Presentation

/-! ### 2. Skew endomorphism `σ` and `σ`-derivation `δ` on `k[x]` -/

section SkewOreData

/-- The `k`-algebra endomorphism `σ` of `k[x]` given by `σ(p(x)) = p(b * x)`. -/
noncomputable def gmEndo (k : Type u) [CommRing k] (b : k) : Polynomial k →ₐ[k] Polynomial k :=
  Polynomial.aeval (Polynomial.C b * Polynomial.X)

/-- Evaluation formula for `gmEndo`. -/
theorem gmEndo_apply {k : Type u} [CommRing k] (b : k) (p : Polynomial k) :
    gmEndo k b p = Polynomial.aeval (Polynomial.C b * Polynomial.X) p := by
  rw [gmEndo]

/-- `gmEndo k b` maps `Polynomial.X` to `Polynomial.C b * Polynomial.X`. -/
@[simp]
theorem gmEndo_X {k : Type u} [CommRing k] (b : k) :
    gmEndo k b Polynomial.X = Polynomial.C b * Polynomial.X := by
  simp [gmEndo]

/-- `gmEndo k b` fixes constant polynomials `Polynomial.C r`. -/
@[simp]
theorem gmEndo_C {k : Type u} [CommRing k] (b r : k) :
    gmEndo k b (Polynomial.C r) = Polynomial.C r := by
  simp [gmEndo]

/-- Action of `gmEndo k b` on monomials `r * X^m`. -/
@[simp]
theorem gmEndo_monomial {k : Type u} [CommRing k] (b : k) (m : ℕ) (r : k) :
    gmEndo k b (Polynomial.monomial m r) = Polynomial.monomial m (r * b ^ m) := by
  rw [gmEndo_apply, Polynomial.aeval_monomial, Polynomial.algebraMap_eq, mul_pow,
    ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul, Polynomial.C_mul_X_pow_eq_monomial]

private theorem gmEndo_comp_inv {k : Type u} [Field k] (b : k) (hb : b ≠ 0) :
    (gmEndo k b).comp (gmEndo k b⁻¹) = AlgHom.id k (Polynomial k) := by
  apply Polynomial.algHom_ext
  simp [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hb]

private theorem gmEndo_inv_comp {k : Type u} [Field k] (b : k) (hb : b ≠ 0) :
    (gmEndo k b⁻¹).comp (gmEndo k b) = AlgHom.id k (Polynomial k) := by
  apply Polynomial.algHom_ext
  simp [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hb]

/-- When `b ≠ 0` over a field `k`, `gmEndo k b` is bijective with inverse `gmEndo k b⁻¹`. -/
theorem gmEndo_bijective (k : Type u) [Field k] (b : k) (hb : b ≠ 0) :
    Function.Bijective (gmEndo k b) := by
  refine ⟨fun p q h ↦ ?_, fun p ↦ ⟨gmEndo k b⁻¹ p, ?_⟩⟩
  · have h' := congrArg (gmEndo k b⁻¹) h
    have hid1 := AlgHom.congr_fun (gmEndo_inv_comp b hb) p
    have hid2 := AlgHom.congr_fun (gmEndo_inv_comp b hb) q
    simpa [AlgHom.comp_apply] using hid1.symm.trans (h'.trans hid2)
  · exact AlgHom.congr_fun (gmEndo_comp_inv b hb) p

private noncomputable def gmDerivLinear (k : Type u) [CommRing k] (a b : k) :
    Polynomial k →ₗ[k] Polynomial k where
  toFun p := p.sum fun m r ↦ Polynomial.monomial (m + 1) (r * a * ∑ j ∈ Finset.range m, b ^ j)
  map_add' p q := Polynomial.sum_add_index p q _ (fun _ ↦ by simp)
    (fun _ _ _ ↦ by simp [add_mul, map_add])
  map_smul' c p := by
    rw [RingHom.id_apply, Polynomial.sum_smul_index' _ _ _ (fun _ ↦ by simp),
      Polynomial.smul_sum]
    simp_rw [Polynomial.sum_def]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Polynomial.smul_monomial, smul_eq_mul]
    congr 1
    ring

private theorem gmDerivLinear_monomial {k : Type u} [CommRing k] (a b : k) (m : ℕ) (r : k) :
    gmDerivLinear k a b (Polynomial.monomial m r) =
      Polynomial.monomial (m + 1) (r * a * ∑ j ∈ Finset.range m, b ^ j) := by
  rw [gmDerivLinear]
  exact Polynomial.sum_monomial_index r
    (fun m r ↦ Polynomial.monomial (m + 1) (r * a * ∑ j ∈ Finset.range m, b ^ j)) (by simp)

private theorem gmDerivLinear_leibniz {k : Type u} [CommRing k] (a b : k) (p q : Polynomial k) :
    gmDerivLinear k a b (p * q) =
      gmEndo k b p * gmDerivLinear k a b q + gmDerivLinear k a b p * q := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    simp only [add_mul, map_add, hp₁, hp₂]
    ring
  | monomial m r =>
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ hq₁ hq₂ =>
      simp only [mul_add, map_add, hq₁, hq₂]
      ring
    | monomial n s =>
      rw [Polynomial.monomial_mul_monomial, gmDerivLinear_monomial, gmEndo_monomial,
        gmDerivLinear_monomial, gmDerivLinear_monomial, Polynomial.monomial_mul_monomial,
        Polynomial.monomial_mul_monomial]
      have hidx1 : m + 1 + n = m + n + 1 := by omega
      have hidx2 : m + (n + 1) = m + n + 1 := by omega
      rw [hidx1, hidx2, ← map_add (Polynomial.monomial (m + n + 1))]
      congr 1
      rw [Finset.sum_range_add (fun j ↦ b ^ j) m n, mul_add]
      have htail :
          r * b ^ m * (s * a * ∑ j ∈ Finset.range n, b ^ j) =
            r * s * a * ∑ j ∈ Finset.range n, b ^ (m + j) := by
        simp_rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [pow_add]
        ring
      rw [htail]
      ring

/-- The `gmEndo k b`-derivation `δ` on `k[x]` uniquely determined by `δ(x) = a * x^2`, explicitly
mapping `x^m ↦ a * (∑ j ∈ Finset.range m, b^j) * x^(m + 1)`. -/
noncomputable def gmDeriv (k : Type u) [CommRing k] (a b : k) :
    TauCeti.SigmaDerivation (gmEndo k b) where
  toLinearMap := gmDerivLinear k a b
  leibniz' := gmDerivLinear_leibniz a b
  map_one' := by
    rw [← Polynomial.C_1, ← Polynomial.monomial_zero_left]
    exact (gmDerivLinear_monomial a b 0 1).trans (by simp)

/-- Action of `gmDeriv k a b` on monomials `r * X^m`. -/
@[simp]
theorem gmDeriv_monomial {k : Type u} [CommRing k] (a b : k) (m : ℕ) (r : k) :
    gmDeriv k a b (Polynomial.monomial m r) =
      Polynomial.monomial (m + 1) (r * a * ∑ j ∈ Finset.range m, b ^ j) :=
  gmDerivLinear_monomial a b m r

/-- Explicit formula `δ(X^m) = C a * (∑ j ∈ Finset.range m, C (b^j)) * X^(m + 1)`. -/
theorem gmDeriv_X_pow {k : Type u} [CommRing k] (a b : k) (m : ℕ) :
    gmDeriv k a b (Polynomial.X ^ m) =
      Polynomial.C a * (∑ j ∈ Finset.range m, Polynomial.C (b ^ j)) * Polynomial.X ^ (m + 1) := by
  rw [← Polynomial.monomial_one_right_eq_X_pow, gmDeriv_monomial, one_mul,
    ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul, map_sum]

/-- `gmDeriv k a b` sends `Polynomial.X` to `Polynomial.C a * Polynomial.X ^ 2`. -/
@[simp]
theorem gmDeriv_X {k : Type u} [CommRing k] (a b : k) :
    gmDeriv k a b Polynomial.X = Polynomial.C a * Polynomial.X ^ 2 := by
  simpa using gmDeriv_X_pow a b 1

/-- `gmDeriv k a b` vanishes on constant polynomials `Polynomial.C r`. -/
@[simp]
theorem gmDeriv_C {k : Type u} [CommRing k] (a b r : k) :
    gmDeriv k a b (Polynomial.C r) = 0 := by
  rw [← Polynomial.monomial_zero_left, gmDeriv_monomial]
  simp

/-- When `a = 0`, `gmDeriv k 0 b` is the zero `σ`-derivation. -/
@[simp]
theorem gmDeriv_zero_left (k : Type u) [CommRing k] (b : k) :
    gmDeriv k 0 b = 0 := by
  ext p
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial m r => simp

end SkewOreData

/-! ### 3. Ore extension isomorphism for `c = 0` and disproof of `main.tex:455` -/

section OreRealizationAndDisproof

private theorem gm_ore_relation {k : Type u} [CommRing k] (a b : k) :
    (TauCeti.OreExtension.X :
        TauCeti.OreExtension (gmEndo k b) (gmDeriv k a b)) *
        TauCeti.OreExtension.C Polynomial.X =
      a • TauCeti.OreExtension.C Polynomial.X ^ 2 +
        b • (TauCeti.OreExtension.C Polynomial.X * TauCeti.OreExtension.X) +
        (0 : k) • TauCeti.OreExtension.X ^ 2 := by
  have hpow :
      (TauCeti.OreExtension.C (Polynomial.X ^ 2) :
          TauCeti.OreExtension (gmEndo k b) (gmDeriv k a b)) =
        TauCeti.OreExtension.C Polynomial.X ^ 2 := by
    rw [← TauCeti.OreExtension.CAlgHom_eq_C, map_pow, TauCeti.OreExtension.CAlgHom_eq_C]
  rw [TauCeti.OreExtension.X_mul_C, gmEndo_X, gmDeriv_X, zero_smul, add_zero,
    ← Polynomial.smul_eq_C_mul, map_smul, smul_mul_assoc, ← Polynomial.smul_eq_C_mul,
    map_smul, hpow, add_comm]

private theorem gm_algHom_ore_relation {k : Type u} [CommRing k] (a b : k) (p : Polynomial k) :
    (gmY : GMAlgebra k a b 0) * gmAlgHom k a b 0 p =
      gmAlgHom k a b 0 (gmEndo k b p) * gmY + gmAlgHom k a b 0 (gmDeriv k a b p) := by
  induction p using Polynomial.induction_on with
  | C r =>
    simp only [gmAlgHom_C, gmEndo_C, gmDeriv_C, map_zero, add_zero]
    exact (Algebra.commutes r gmY).symm
  | add p q hp hq =>
    simp only [map_add, mul_add, add_mul, hp, hq]
    rw [add_add_add_comm]
  | monomial n r ih =>
    have hx : (gmY : GMAlgebra k a b 0) * gmAlgHom k a b 0 Polynomial.X =
        gmAlgHom k a b 0 (gmEndo k b Polynomial.X) * gmY +
          gmAlgHom k a b 0 (gmDeriv k a b Polynomial.X) := by
      have hrel := gmY_mul_gmX (k := k) a b 0
      simp only [zero_smul, add_zero] at hrel
      simp only [gmAlgHom_X, gmEndo_X, gmDeriv_X, map_mul, map_pow, gmAlgHom_C,
        ← Algebra.smul_def, smul_mul_assoc, add_comm]
      exact hrel
    have hpow : Polynomial.C r * Polynomial.X ^ (n + 1) =
        (Polynomial.C r * Polynomial.X ^ n) * Polynomial.X := by
      rw [pow_succ, mul_assoc]
    have hσ : gmAlgHom k a b 0 (gmEndo k b (Polynomial.C r * Polynomial.X ^ (n + 1))) =
        gmAlgHom k a b 0 (gmEndo k b (Polynomial.C r * Polynomial.X ^ n)) *
          gmAlgHom k a b 0 (gmEndo k b Polynomial.X) := by
      rw [hpow, map_mul (gmEndo k b), map_mul (gmAlgHom k a b 0)]
    have hδ : gmAlgHom k a b 0 (gmDeriv k a b (Polynomial.C r * Polynomial.X ^ (n + 1))) =
        gmAlgHom k a b 0 (gmEndo k b (Polynomial.C r * Polynomial.X ^ n)) *
            gmAlgHom k a b 0 (gmDeriv k a b Polynomial.X) +
          gmAlgHom k a b 0 (gmDeriv k a b (Polynomial.C r * Polynomial.X ^ n)) *
            gmAlgHom k a b 0 Polynomial.X := by
      rw [hpow, (gmDeriv k a b).leibniz, map_add (gmAlgHom k a b 0),
        map_mul (gmAlgHom k a b 0), map_mul (gmAlgHom k a b 0)]
    rw [hσ, hδ, hpow, map_mul, ← mul_assoc, ih, add_mul, mul_assoc, hx, mul_add, mul_assoc,
      add_assoc]

/-- Explicit `k`-algebra isomorphism `Q(a, b, 0) ≃ₐ[k] k[x][y; gmEndo k b, gmDeriv k a b]`
valid over any commutative ring `k`. -/
noncomputable def gmOreEquiv (k : Type u) [CommRing k] (a b : k) :
    GMAlgebra k a b 0 ≃ₐ[k] TauCeti.OreExtension (gmEndo k b) (gmDeriv k a b) :=
  let fwd : GMAlgebra k a b 0 →ₐ[k] TauCeti.OreExtension (gmEndo k b) (gmDeriv k a b) :=
    liftGMAlgHom (TauCeti.OreExtension.C Polynomial.X) TauCeti.OreExtension.X
      (gm_ore_relation a b)
  let back : TauCeti.OreExtension (gmEndo k b) (gmDeriv k a b) →ₐ[k] GMAlgebra k a b 0 :=
    TauCeti.OreExtension.liftAlgHom (gmAlgHom k a b 0) gmY (gm_algHom_ore_relation a b)
  have hfwd_comp : fwd.comp (gmAlgHom k a b 0) = TauCeti.OreExtension.CAlgHom := by
    apply Polynomial.algHom_ext
    simp [fwd]
  AlgEquiv.ofAlgHom fwd back
    (TauCeti.OreExtension.algHom_ext
      (fun p ↦ by
        change fwd (back (TauCeti.OreExtension.C p)) = TauCeti.OreExtension.C p
        have hback : back (TauCeti.OreExtension.C p) = gmAlgHom k a b 0 p :=
          TauCeti.OreExtension.liftAlgHom_C _ _ _ p
        rw [hback]
        simpa [TauCeti.OreExtension.CAlgHom_eq_C] using AlgHom.congr_fun hfwd_comp p)
      (by
        change fwd (back TauCeti.OreExtension.X) = TauCeti.OreExtension.X
        simp [fwd, back]))
    (gmAlgHom_ext
      (by
        change back (fwd gmX) = gmX
        simp [fwd, back])
      (by
        change back (fwd gmY) = gmY
        simp [fwd, back]))

/-- `gmOreEquiv k a b` sends `gmX` to `TauCeti.OreExtension.C Polynomial.X`. -/
@[simp]
theorem gmOreEquiv_gmX {k : Type u} [CommRing k] (a b : k) :
    gmOreEquiv k a b gmX = TauCeti.OreExtension.C Polynomial.X := by
  change liftGMAlgHom (TauCeti.OreExtension.C Polynomial.X) TauCeti.OreExtension.X
    (gm_ore_relation a b) gmX = _
  simp

/-- `gmOreEquiv k a b` sends `gmY` to `TauCeti.OreExtension.X`. -/
@[simp]
theorem gmOreEquiv_gmY {k : Type u} [CommRing k] (a b : k) :
    gmOreEquiv k a b gmY = TauCeti.OreExtension.X := by
  change liftGMAlgHom (TauCeti.OreExtension.C Polynomial.X) TauCeti.OreExtension.X
    (gm_ore_relation a b) gmY = _
  simp

/-- `(gmOreEquiv k a b).symm` sends constant Ore polynomials `C p` to `gmAlgHom k a b 0 p`. -/
@[simp]
theorem gmOreEquiv_symm_C {k : Type u} [CommRing k] (a b : k) (p : Polynomial k) :
    (gmOreEquiv k a b).symm (TauCeti.OreExtension.C p) = gmAlgHom k a b 0 p := by
  change TauCeti.OreExtension.liftAlgHom (gmAlgHom k a b 0) gmY (gm_algHom_ore_relation a b)
    (TauCeti.OreExtension.C p) = _
  simp

/-- `(gmOreEquiv k a b).symm` sends `TauCeti.OreExtension.X` to `gmY`. -/
@[simp]
theorem gmOreEquiv_symm_X {k : Type u} [CommRing k] (a b : k) :
    (gmOreEquiv k a b).symm TauCeti.OreExtension.X = gmY := by
  change TauCeti.OreExtension.liftAlgHom (gmAlgHom k a b 0) gmY (gm_algHom_ore_relation a b)
    TauCeti.OreExtension.X = _
  simp

private theorem gmEndo_refl_intertwine {k : Type u} [CommRing k] (b : k) (p : Polynomial k) :
    (AlgEquiv.refl : Polynomial k ≃ₐ[k] Polynomial k) (gmEndo k b p) =
      gmEndo k b ((AlgEquiv.refl : Polynomial k ≃ₐ[k] Polynomial k) p) := by
  simp

private theorem gmDeriv_zero_refl_intertwine {k : Type u} [CommRing k] (b : k)
    (p : Polynomial k) :
    (AlgEquiv.refl : Polynomial k ≃ₐ[k] Polynomial k) (gmDeriv k 0 b p) =
      (0 : TauCeti.SigmaDerivation (gmEndo k b))
        ((AlgEquiv.refl : Polynomial k ≃ₐ[k] Polynomial k) p) := by
  simp [gmDeriv_zero_left]

/-- When `a = 0` and `c = 0`, `Q(0, b, 0)` is isomorphic as a `k`-algebra to the pure skew
polynomial ring `k[x][y; gmEndo k b]` with zero derivation (`δ = 0`). -/
noncomputable def gmZeroOreEquiv (k : Type u) [CommRing k] (b : k) :
    GMAlgebra k 0 b 0 ≃ₐ[k] TauCeti.OreExtension (gmEndo k b) 0 :=
  (gmOreEquiv k 0 b).trans
    (TauCeti.OreExtension.mapAlgEquiv (AlgEquiv.refl : Polynomial k ≃ₐ[k] Polynomial k)
      (gmEndo_refl_intertwine b) (gmDeriv_zero_refl_intertwine b))

/-- `gmZeroOreEquiv k b` sends `gmX` to `TauCeti.OreExtension.C Polynomial.X`. -/
@[simp]
theorem gmZeroOreEquiv_gmX {k : Type u} [CommRing k] (b : k) :
    gmZeroOreEquiv k b gmX = TauCeti.OreExtension.C Polynomial.X := by
  rw [gmZeroOreEquiv, AlgEquiv.trans_apply, gmOreEquiv_gmX,
    TauCeti.OreExtension.mapAlgEquiv_C, AlgEquiv.coe_refl, id_eq]

/-- `gmZeroOreEquiv k b` sends `gmY` to `TauCeti.OreExtension.X`. -/
@[simp]
theorem gmZeroOreEquiv_gmY {k : Type u} [CommRing k] (b : k) :
    gmZeroOreEquiv k b gmY = TauCeti.OreExtension.X := by
  rw [gmZeroOreEquiv, AlgEquiv.trans_apply, gmOreEquiv_gmY,
    TauCeti.OreExtension.mapAlgEquiv_X]

/-- **Counterexample (`main.tex:455`)**: `Q(0, 2, 0)` over `ℚ` (field of characteristic zero,
with `(0, 2, 0) ≠ (0, 0, 0)`) is genuinely noncommutative (`y * x ≠ x * y`) and isomorphic as a
`ℚ`-algebra to the pure skew polynomial ring `ℚ[x][y; σ₂]` (`δ = 0`) for the bijective
`ℚ`-algebra automorphism `σ₂(p(x)) = p(2 * x)`. -/
theorem gmAlgebra_zero_two_zero_equiv_oreExtension :
    ∃ (σ₂ : Polynomial ℚ →ₐ[ℚ] Polynomial ℚ),
      Function.Bijective σ₂ ∧
      ∃ e : GMAlgebra ℚ 0 2 0 ≃ₐ[ℚ] TauCeti.OreExtension σ₂ 0,
        e gmX = TauCeti.OreExtension.C Polynomial.X ∧
        e gmY = TauCeti.OreExtension.X ∧
        (gmY : GMAlgebra ℚ 0 2 0) * gmX ≠ gmX * gmY := by
  refine ⟨gmEndo ℚ 2, gmEndo_bijective ℚ 2 two_ne_zero, gmZeroOreEquiv ℚ 2,
    gmZeroOreEquiv_gmX 2, gmZeroOreEquiv_gmY 2, fun h ↦ ?_⟩
  have h1 := congrArg (fun z : GMAlgebra ℚ 0 2 0 ↦
    TauCeti.OreExtension.coeff (gmZeroOreEquiv ℚ 2 z) 1) h
  rw [map_mul, map_mul, gmZeroOreEquiv_gmX, gmZeroOreEquiv_gmY,
    TauCeti.OreExtension.X_mul_C_zero, TauCeti.OreExtension.coeff_C_mul,
    TauCeti.OreExtension.coeff_X] at h1
  simp only [↓reduceIte, mul_one, gmEndo_X] at h1
  rw [← pow_one (TauCeti.OreExtension.X : TauCeti.OreExtension (gmEndo ℚ 2) 0),
    TauCeti.OreExtension.C_mul_X_pow_eq_monomial, TauCeti.OreExtension.coeff_monomial] at h1
  simp only [↓reduceIte] at h1
  have hc := congrArg (fun p : Polynomial ℚ ↦ p.coeff 1) h1
  norm_num at hc

/-- **Refutation of `main.tex:455`**: the paper's universal claim that whenever
`(a, b, c) ≠ (0, 0, 0)` over a field of characteristic zero, `Q(a, b, c)` is not a skew
polynomial ring of `k[x]` is false, as witnessed by `Q(0, 2, 0) ≃ₐ[ℚ] ℚ[x][y; σ₂]`. -/
theorem not_gmAlgebra_never_skewPolynomial :
    ¬ (∀ (k : Type) [Field k] [CharZero k] (a b c : k),
      (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
      ∀ (σ : Polynomial k →ₐ[k] Polynomial k), Function.Bijective σ →
        IsEmpty (GMAlgebra k a b c ≃ₐ[k] TauCeti.OreExtension σ 0)) := by
  intro h
  obtain ⟨σ₂, hσ₂, e, _⟩ := gmAlgebra_zero_two_zero_equiv_oreExtension
  exact (h ℚ 0 2 0 (Or.inr (Or.inl two_ne_zero)) σ₂ hσ₂).false e

/-- Ring-isomorphism strengthening of `not_gmAlgebra_never_skewPolynomial`: even without fixing
the `k`-algebra structure, `Q(0, 2, 0)` over `ℚ` is ring-isomorphic to the pure skew polynomial
ring `ℚ[x][y; σ₂]` for the bijective `ℚ`-algebra automorphism `σ₂(p(x)) = p(2 * x)`. -/
theorem not_gmAlgebra_never_skewPolynomial_ring :
    ¬ (∀ (k : Type) [Field k] [CharZero k] (a b c : k),
      (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
      ∀ (σ : Polynomial k →ₐ[k] Polynomial k), Function.Bijective σ →
        IsEmpty (GMAlgebra k a b c ≃+* TauCeti.OreExtension σ 0)) := by
  intro h
  obtain ⟨σ₂, hσ₂, e, _⟩ := gmAlgebra_zero_two_zero_equiv_oreExtension
  exact (h ℚ 0 2 0 (Or.inr (Or.inl two_ne_zero)) σ₂ hσ₂).false e.toRingEquiv

/-- General Ore-extension strengthening of `not_gmAlgebra_never_skewPolynomial_ring`: even
allowing arbitrary ring endomorphisms `σ : Polynomial k →+* Polynomial k` and arbitrary
`σ`-derivations `δ : TauCeti.SigmaDerivation σ.toIntAlgHom`, it is false that `GMAlgebra k a b c` is
never ring-isomorphic to `TauCeti.OreExtension σ.toIntAlgHom δ` when `(a, b, c) ≠ (0, 0, 0)` over a
characteristic-zero field `k` (witnessed by `Q(0, 2, 0) ≃+* ℚ[x][y; σ₂, 0]`). -/
theorem not_gmAlgebra_never_oreExtension :
    ¬ (∀ (k : Type) [Field k] [CharZero k] (a b c : k),
      (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
      ∀ (σ : Polynomial k →+* Polynomial k) (δ : TauCeti.SigmaDerivation σ.toIntAlgHom),
        IsEmpty (GMAlgebra k a b c ≃+* TauCeti.OreExtension σ.toIntAlgHom δ)) := by
  intro h
  let σ : Polynomial ℚ →ₐ[ℚ] Polynomial ℚ := gmEndo ℚ 2
  let σZ : Polynomial ℚ →ₐ[ℤ] Polynomial ℚ := σ.toRingHom.toIntAlgHom
  let toZ : TauCeti.OreExtension σ 0 →+* TauCeti.OreExtension σZ 0 :=
    TauCeti.OreExtension.lift TauCeti.OreExtension.CRingHom TauCeti.OreExtension.X fun a ↦ by
      simp only [TauCeti.OreExtension.CRingHom_eq_C, TauCeti.OreExtension.X_mul_C_zero]
      change TauCeti.OreExtension.C (σ a) * TauCeti.OreExtension.X =
        TauCeti.OreExtension.C (σ a) * TauCeti.OreExtension.X + TauCeti.OreExtension.C 0
      simp
  let fromZ : TauCeti.OreExtension σZ 0 →+* TauCeti.OreExtension σ 0 :=
    TauCeti.OreExtension.lift TauCeti.OreExtension.CRingHom TauCeti.OreExtension.X fun a ↦ by
      simp only [TauCeti.OreExtension.CRingHom_eq_C, TauCeti.OreExtension.X_mul_C_zero]
      change TauCeti.OreExtension.C (σ a) * TauCeti.OreExtension.X =
        TauCeti.OreExtension.C (σ a) * TauCeti.OreExtension.X + TauCeti.OreExtension.C 0
      simp
  let eZ : TauCeti.OreExtension σ 0 ≃+* TauCeti.OreExtension σZ 0 :=
    RingEquiv.ofRingHom toZ fromZ
      (TauCeti.OreExtension.ringHom_ext (fun a ↦ by simp [toZ, fromZ]) (by simp [toZ, fromZ]))
      (TauCeti.OreExtension.ringHom_ext (fun a ↦ by simp [toZ, fromZ]) (by simp [toZ, fromZ]))
  exact (h ℚ 0 2 0 (Or.inr (Or.inl two_ne_zero)) σ.toRingHom 0).false
    ((gmZeroOreEquiv ℚ 2).toRingEquiv.trans eZ)

end OreRealizationAndDisproof

/-! ### 4. Skew PBW extension structure and Property `(a.c.)` for `c = 0, b ≠ 0` -/

section SkewPBWAndAnnihilator

/-- When `c = 0` and `b ≠ 0` over a field `k`, `Q(a, b, 0)` carries the structure of a `1`-variable
skew PBW extension over `k[x]`, transported from `k[x][y; gmEndo k b, gmDeriv k a b]` along
`gmOreEquiv k a b`. -/
noncomputable def gmSPBW {k : Type u} [Field k] (a b : k) (hb : b ≠ 0) :
    SkewPBWExtension (Polynomial k) (GMAlgebra k a b 0) 1 :=
  (SkewPBWExtension.ofOreExtension (gmEndo k b)
    (gmEndo_bijective k b hb).injective (gmDeriv k a b)).ringEquiv
    (RingEquiv.refl (Polynomial k)) (gmOreEquiv k a b).symm.toRingEquiv

/-- The base embedding of `gmSPBW a b hb` agrees with `gmAlgHom k a b 0`. -/
@[simp]
theorem gmSPBW_toRingHom_apply {k : Type u} [Field k] (a b : k) (hb : b ≠ 0)
    (p : Polynomial k) : (gmSPBW a b hb).toRingHom p = gmAlgHom k a b 0 p := by
  rw [gmSPBW, ringEquiv_toRingHom, RingHom.comp_apply, RingHom.comp_apply,
    ofOreExtension_toRingHom, TauCeti.OreExtension.CRingHom_eq_C]
  change (gmOreEquiv k a b).symm (TauCeti.OreExtension.C p) = gmAlgHom k a b 0 p
  rw [gmOreEquiv_symm_C]

/-- The single skew PBW variable `(gmSPBW a b hb).var 0` is `gmY`. -/
@[simp]
theorem gmSPBW_var {k : Type u} [Field k] (a b : k) (hb : b ≠ 0) (i : Fin 1) :
    (gmSPBW a b hb).var i = gmY := by
  rw [gmSPBW, ringEquiv_var, ofOreExtension_var]
  change (gmOreEquiv k a b).symm TauCeti.OreExtension.X = gmY
  rw [gmOreEquiv_symm_X]

/-- The structure endomorphism `(gmSPBW a b hb).sigma i` equals `gmEndo k b`. -/
@[simp]
theorem gmSPBW_sigma {k : Type u} [Field k] (a b : k) (hb : b ≠ 0) (i : Fin 1)
    (p : Polynomial k) : (gmSPBW a b hb).sigma i p = gmEndo k b p := by
  rw [gmSPBW, ringEquiv_sigma, ofOreExtension_sigma]
  rfl

/-- The skew derivation `(gmSPBW a b hb).delta i` equals `gmDeriv k a b`. -/
@[simp]
theorem gmSPBW_delta {k : Type u} [Field k] (a b : k) (hb : b ≠ 0) (i : Fin 1)
    (p : Polynomial k) : (gmSPBW a b hb).delta i p = gmDeriv k a b p := by
  rw [gmSPBW, ringEquiv_delta, ofOreExtension_delta]
  rfl

/-- `gmSPBW a b hb` is a bijective skew PBW extension. -/
theorem gmSPBW_isBijective {k : Type u} [Field k] (a b : k) (hb : b ≠ 0) :
    (gmSPBW a b hb).IsBijective := by
  rw [gmSPBW, ringEquiv_isBijective_iff, ofOreExtension_isBijective_iff]
  exact gmEndo_bijective k b hb

/-- `gmSPBW a b hb` is `Σ`-rigid since `k[x]` is a domain and `gmEndo k b` is injective. -/
theorem gmSPBW_isSigmaRigid {k : Type u} [Field k] (a b : k) (hb : b ≠ 0) :
    (gmSPBW a b hb).IsSigmaRigid := by
  rw [isSigmaRigid_iff_forall_index]
  intro p i hp
  rcases mul_eq_zero.mp hp with rfl | hσ
  · rfl
  · exact (gmSPBW a b hb).sigma_injective i (hσ.trans (map_zero _).symm)

/-- `gmSPBW a b hb` is `(Σ, Δ)`-compatible. -/
theorem gmSPBW_isSigmaDeltaCompatible {k : Type u} [Field k] (a b : k) (hb : b ≠ 0) :
    (gmSPBW a b hb).IsSigmaDeltaCompatible :=
  (gmSPBW_isSigmaRigid a b hb).toIsSigmaDeltaCompatible

/-- `gmSPBW a b hb` satisfies condition `(SA1)`. -/
theorem gmSPBW_isSA1 {k : Type u} [Field k] (a b : k) (hb : b ≠ 0) :
    (gmSPBW a b hb).IsSA1 :=
  (gmSPBW_isSigmaRigid a b hb).isSA1

/-- **Example 1 (`main.tex:455–462`, right)**: when `b ≠ 0` over a field `k`, `Q(a, b, 0)`
satisfies right Property `(a.c.)` via Theorem 3.3 (`abelianNIppTheorem_right`). -/
theorem gmAlgebra_hasRightAnnihilatorCondition {k : Type u} [Field k] (a b : k) (hb : b ≠ 0) :
    HasRightAnnihilatorCondition (GMAlgebra k a b 0) :=
  abelianNIppTheorem_right (gmSPBW a b hb) (gmSPBW_isSigmaDeltaCompatible a b hb)
    (gmSPBW_isSA1 a b hb)

/-- **Example 1 (`main.tex:455–462`, left)**: when `b ≠ 0` over a field `k`, `Q(a, b, 0)`
satisfies left Property `(a.c.)` via Theorem 3.3 (`abelianNIppTheorem_left`). -/
theorem gmAlgebra_hasLeftAnnihilatorCondition {k : Type u} [Field k] (a b : k) (hb : b ≠ 0) :
    HasLeftAnnihilatorCondition (GMAlgebra k a b 0) :=
  abelianNIppTheorem_left (gmSPBW a b hb) (gmSPBW_isSigmaDeltaCompatible a b hb)
    (gmSPBW_isSA1 a b hb)

/-- Right Property `(a.c.)` for `Q(a, b, 0)` derived via Theorem 3.2 (`baerSA1Theorem`). -/
theorem gmAlgebra_hasRightAnnihilatorCondition_via_baerSA1 {k : Type u} [Field k] (a b : k)
    (hb : b ≠ 0) : HasRightAnnihilatorCondition (GMAlgebra k a b 0) :=
  baerSA1Theorem (gmSPBW a b hb) (gmSPBW_isSigmaDeltaCompatible a b hb) (gmSPBW_isSA1 a b hb)

/-- Left Property `(a.c.)` for `Q(a, b, 0)` derived via Theorem 3.2 (`baerSA1Theorem_left`). -/
theorem gmAlgebra_hasLeftAnnihilatorCondition_via_baerSA1 {k : Type u} [Field k] (a b : k)
    (hb : b ≠ 0) : HasLeftAnnihilatorCondition (GMAlgebra k a b 0) :=
  baerSA1Theorem_left (gmSPBW a b hb) (gmSPBW_isSigmaDeltaCompatible a b hb)
    (gmSPBW_isSA1 a b hb)

/-- Right Property `(a.c.)` for `Q(a, b, 0)` derived via Theorem 3.4
(`bijectiveSPBWppTheorem_right`). -/
theorem gmAlgebra_hasRightAnnihilatorCondition_via_bijectivePP {k : Type u} [Field k] (a b : k)
    (hb : b ≠ 0) : HasRightAnnihilatorCondition (GMAlgebra k a b 0) :=
  bijectiveSPBWppTheorem_right (gmSPBW a b hb) (gmSPBW_isBijective a b hb)
    (gmSPBW_isSigmaRigid a b hb)

/-- Left Property `(a.c.)` for `Q(a, b, 0)` derived via Theorem 3.4
(`bijectiveSPBWppTheorem_left`). -/
theorem gmAlgebra_hasLeftAnnihilatorCondition_via_bijectivePP {k : Type u} [Field k] (a b : k)
    (hb : b ≠ 0) : HasLeftAnnihilatorCondition (GMAlgebra k a b 0) :=
  bijectiveSPBWppTheorem_left (gmSPBW a b hb) (gmSPBW_isBijective a b hb)
    (gmSPBW_isSigmaRigid a b hb)

/-- Right Property `(a.c.)` for `Q(a, b, 0)` derived via Theorem 3.5 (`pqBaerTheorem_right`). -/
theorem gmAlgebra_hasRightAnnihilatorCondition_via_pqBaer {k : Type u} [Field k] (a b : k)
    (hb : b ≠ 0) : HasRightAnnihilatorCondition (GMAlgebra k a b 0) :=
  pqBaerTheorem_right (gmSPBW a b hb) (gmSPBW_isBijective a b hb)
    (gmSPBW_isSigmaDeltaCompatible a b hb)

/-- Left Property `(a.c.)` for `Q(a, b, 0)` derived via Theorem 3.5 (`pqBaerTheorem_left`). -/
theorem gmAlgebra_hasLeftAnnihilatorCondition_via_pqBaer {k : Type u} [Field k] (a b : k)
    (hb : b ≠ 0) : HasLeftAnnihilatorCondition (GMAlgebra k a b 0) :=
  pqBaerTheorem_left (gmSPBW a b hb) (gmSPBW_isBijective a b hb)
    (gmSPBW_isSigmaDeltaCompatible a b hb)

/-- **Noncommutative witness for `Q(1, 2, 0)` over `ℚ`**: `Q(1, 2, 0)` is genuinely noncommutative
(`gmY * gmX ≠ gmX * gmY`), satisfies all hypothesis bundles of Theorems 3.2–3.5 over `ℚ[X]`, and
satisfies both right and left Property `(a.c.)`. -/
theorem gmAlgebra_one_two_zero_witness :
    IsBaer (Polynomial ℚ) ∧ IsIdempotentCentral (Polynomial ℚ) ∧ IsNI (Polynomial ℚ) ∧
      IsRightPP (Polynomial ℚ) ∧ IsLeftPP (Polynomial ℚ) ∧
      IsRightPQBaer (Polynomial ℚ) ∧ IsLeftPQBaer (Polynomial ℚ) ∧
      (gmSPBW (1 : ℚ) 2 two_ne_zero).IsBijective ∧
      (gmSPBW (1 : ℚ) 2 two_ne_zero).IsSigmaRigid ∧
      (gmSPBW (1 : ℚ) 2 two_ne_zero).IsSigmaDeltaCompatible ∧
      (gmSPBW (1 : ℚ) 2 two_ne_zero).IsSA1 ∧
      HasRightAnnihilatorCondition (GMAlgebra ℚ 1 2 0) ∧
      HasLeftAnnihilatorCondition (GMAlgebra ℚ 1 2 0) ∧
      (gmY : GMAlgebra ℚ 1 2 0) * gmX ≠ gmX * gmY := by
  have h1 : IsBaer (Polynomial ℚ) := inferInstance
  have h2 : IsIdempotentCentral (Polynomial ℚ) := inferInstance
  have h3 : IsNI (Polynomial ℚ) := inferInstance
  have h4 : IsRightPP (Polynomial ℚ) := inferInstance
  have h5 : IsLeftPP (Polynomial ℚ) := inferInstance
  have h6 : IsRightPQBaer (Polynomial ℚ) := inferInstance
  have h7 : IsLeftPQBaer (Polynomial ℚ) := inferInstance
  have hnoncomm : (gmY : GMAlgebra ℚ 1 2 0) * gmX ≠ gmX * gmY := by
    intro h
    have h0 := congrArg (fun z : GMAlgebra ℚ 1 2 0 ↦
      TauCeti.OreExtension.coeff (gmOreEquiv ℚ 1 2 z) 0) h
    rw [map_mul, map_mul, gmOreEquiv_gmX, gmOreEquiv_gmY,
      TauCeti.OreExtension.coeff_X_mul_zero, TauCeti.OreExtension.coeff_C,
      ← pow_one (TauCeti.OreExtension.X :
        TauCeti.OreExtension (gmEndo ℚ 2) (gmDeriv ℚ 1 2)),
      TauCeti.OreExtension.C_mul_X_pow_eq_monomial, TauCeti.OreExtension.coeff_monomial] at h0
    simp only [↓reduceIte] at h0
    rw [gmDeriv_X, Polynomial.C_1, one_mul] at h0
    have hc := congrArg (fun p : Polynomial ℚ ↦ p.coeff 2) h0
    norm_num at hc
  exact ⟨h1, h2, h3, h4, h5, h6, h7,
    gmSPBW_isBijective 1 2 two_ne_zero, gmSPBW_isSigmaRigid 1 2 two_ne_zero,
    gmSPBW_isSigmaDeltaCompatible 1 2 two_ne_zero, gmSPBW_isSA1 1 2 two_ne_zero,
    gmAlgebra_hasRightAnnihilatorCondition 1 2 two_ne_zero,
    gmAlgebra_hasLeftAnnihilatorCondition 1 2 two_ne_zero,
    hnoncomm⟩

end SkewPBWAndAnnihilator

end Papers.arxiv_2509_09220
