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

public import PaperLib.RingTheory.WeylAlgebra.GeneralizedWeylAlgebra.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import TauCeti.Algebra.OreExtension.Basic
public import TauCeti.RingTheory.TwoSidedIdeal.Quotient

/-!
# Example 2: Ambiskew Polynomial Rings `R(B, σ, c, p)`

Formalization of the algebraic presentations of Example 2 (`main.tex:465–474`) of Herrera,
Higuera, and Rubiano, *On the annihilator condition for skew PBW extensions* (`arXiv:2509.09220v2`),
constructing Jordan's ambiskew polynomial ring `R(B, σ, c, p) = B[x; σ⁻¹][y; σ, δ]`, its
alternate iterated Ore presentation `B[y; σ][x; σ⁻¹, δ'] ≃ₐ[k] R(B, σ, c, p)`, its
generalized Weyl algebra realization `R(B, σ, c, p) ≃ₐ[k] B[w](σ, w)` where
`σ(w) = p w + σ(c)`, and the quotient presentation of every generalized Weyl algebra
`B(σ, a)` as a factor of `R(B, σ, a - σ⁻¹(a), 1)`, formalized in Lean with standard Lean axioms.

## Main declarations

* `Papers.arxiv_2509_09220.AmbiskewInner`, `Papers.arxiv_2509_09220.ambiskewOuterEndo`,
  `Papers.arxiv_2509_09220.ambiskewOuterDeriv`, `Papers.arxiv_2509_09220.AmbiskewRing`:
  the iterated Ore extension `R(B, σ, c, p) = B[x; σ⁻¹][y; σ, δ]` together with `ambiskewEmbedB`,
  `ambiskewX`, `ambiskewY`, and the three defining ambiskew commutation relations.
* `Papers.arxiv_2509_09220.AmbiskewAltInner`, `Papers.arxiv_2509_09220.ambiskewAltEndo`,
  `Papers.arxiv_2509_09220.ambiskewAltDeriv`, `Papers.arxiv_2509_09220.AmbiskewAlt`,
  `Papers.arxiv_2509_09220.ambiskewAltEquiv`: alternate presentation `B[y; σ][x; σ⁻¹, δ']`
  and `k`-algebra isomorphism with `R(B, σ, c, p)`.
* `Papers.arxiv_2509_09220.ambiskewGWAEndo`,
  `Papers.arxiv_2509_09220.ambiskewRingEquivGWA`: extended automorphism `σ(w) = p w + σ(c)` on
  `B[w]` and `k`-algebra isomorphism `R(B, σ, c, p) ≃ₐ[k] B[w](σ, w)`.
* `Papers.arxiv_2509_09220.ambiskewToGWAHom`,
  `Papers.arxiv_2509_09220.ambiskewToGWAHom_surjective`,
  `Papers.arxiv_2509_09220.twoSidedIdeal_ker_ambiskewToGWAHom`,
  `Papers.arxiv_2509_09220.ambiskewQuotEquivGWA`: surjective `k`-algebra homomorphism from
  `R(B, σ, a - σ⁻¹(a), 1)` onto `B(σ, a)`, kernel characterization, and quotient isomorphism.
-/

public section

namespace Papers.arxiv_2509_09220

open TauCeti.OreExtension

section SharedOreExtensionHelpers

variable {k : Type*} {B : Type*} [CommRing k] [CommRing B] [Algebra k B]

private abbrev TwistedPoly (τ : B ≃ₐ[k] B) :=
  TauCeti.OreExtension (τ : B →ₐ[k] B) 0

private theorem twistedPoly_X_mul_C (τ : B ≃ₐ[k] B) (b : B) :
    (X : TwistedPoly τ) * C b = C (τ b) * X := by
  rw [X_mul_C]
  simp

private theorem twistedPoly_X_pow_mul_C (τ : B ≃ₐ[k] B) (n : ℕ) (b : B) :
    (X : TwistedPoly τ) ^ n * C b = C (τ^[n] b) * X ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      (X : TwistedPoly τ) ^ (n + 1) * C b = X * (X ^ n * C b) := by
        rw [pow_succ', mul_assoc]
      _ = X * (C (τ^[n] b) * X ^ n) := by rw [ih]
      _ = (X * C (τ^[n] b)) * X ^ n := by rw [mul_assoc]
      _ = (C (τ (τ^[n] b)) * X) * X ^ n := by rw [twistedPoly_X_mul_C]
      _ = C (τ^[n + 1] b) * X ^ (n + 1) := by
        rw [← Function.iterate_succ_apply' (f := τ) n b, mul_assoc, ← pow_succ']

private theorem twistedPoly_iterate_symm (τ : B ≃ₐ[k] B) (m : ℕ) (b : B) :
    τ^[m] (τ.symm b) = τ.symm (τ^[m] b) := by
  induction m generalizing b with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, τ.apply_symm_apply,
      τ.symm_apply_apply]

private noncomputable def twistedEndoHom (τ : B ≃ₐ[k] B) (ρ : B →ₐ[k] B)
    (hcomm : ∀ b, τ (ρ b) = ρ (τ b)) (α : k) :
    TwistedPoly τ →ₐ[k] TwistedPoly τ :=
  liftAlgHom (CAlgHom.comp ρ) (α • X) fun b ↦ by
    simp [twistedPoly_X_mul_C, hcomm b]

private noncomputable def twistedEndo (τ : B ≃ₐ[k] B) (α : kˣ) :
    TwistedPoly τ ≃ₐ[k] TwistedPoly τ :=
  AlgEquiv.ofAlgHom
    (twistedEndoHom τ (τ.symm : B →ₐ[k] B) (fun b ↦ by simp) (α : k))
    (twistedEndoHom τ (τ : B →ₐ[k] B) (fun _ ↦ rfl) ((α⁻¹ : kˣ) : k))
    (algHom_ext
      (fun b ↦ by simp [twistedEndoHom])
      (by simp [twistedEndoHom, smul_smul]))
    (algHom_ext
      (fun b ↦ by simp [twistedEndoHom])
      (by simp [twistedEndoHom, smul_smul]))

private theorem twistedEndo_C (τ : B ≃ₐ[k] B) (α : kˣ) (b : B) :
    twistedEndo τ α (C b) = C (τ.symm b) := by
  simp [twistedEndo, twistedEndoHom]

private theorem twistedEndo_X (τ : B ≃ₐ[k] B) (α : kˣ) :
    twistedEndo τ α X = (α : k) • X := by
  simp [twistedEndo, twistedEndoHom]

private theorem twistedEndo_symm_C (τ : B ≃ₐ[k] B) (α : kˣ) (b : B) :
    (twistedEndo τ α).symm (C b) = C (τ b) := by
  simp [twistedEndo, twistedEndoHom]

private theorem twistedEndo_symm_X (τ : B ≃ₐ[k] B) (α : kˣ) :
    (twistedEndo τ α).symm X = ((α⁻¹ : kˣ) : k) • X := by
  simp [twistedEndo, twistedEndoHom]

private noncomputable def twistedSeq (τ : B ≃ₐ[k] B) (α : kˣ) (d : B) : ℕ → TwistedPoly τ
  | 0 => 0
  | m + 1 => (α : k) • (X * twistedSeq τ α d m) + C d * X ^ m

private theorem twistedSeq_add (τ : B ≃ₐ[k] B) (α : kˣ) (d : B) (m n : ℕ) :
    twistedSeq τ α d (m + n) =
      ((α : k) ^ m • X ^ m) * twistedSeq τ α d n + twistedSeq τ α d m * X ^ n := by
  induction m with
  | zero => simp [twistedSeq]
  | succ m ih =>
    calc
      twistedSeq τ α d (m + 1 + n) = twistedSeq τ α d (m + n + 1) := by
        rw [Nat.add_right_comm]
      _ = (α : k) • (X * twistedSeq τ α d (m + n)) + C d * X ^ (m + n) := rfl
      _ = (α : k) • (X * (((α : k) ^ m • X ^ m) * twistedSeq τ α d n +
            twistedSeq τ α d m * X ^ n)) + C d * (X ^ m * X ^ n) := by
          rw [ih, pow_add]
      _ = ((α : k) ^ (m + 1) • X ^ (m + 1)) * twistedSeq τ α d n +
            ((α : k) • (X * twistedSeq τ α d m) + C d * X ^ m) * X ^ n := by
          simp only [mul_add, add_mul, smul_add, mul_smul_comm, smul_mul_assoc, smul_smul,
            ← mul_assoc, pow_succ', add_assoc]
      _ = ((α : k) ^ (m + 1) • X ^ (m + 1)) * twistedSeq τ α d n +
            twistedSeq τ α d (m + 1) * X ^ n := rfl

private theorem twistedSeq_succ_mul_C (τ : B ≃ₐ[k] B) (α : kˣ) (d : B) (m : ℕ) (b : B) :
    twistedSeq τ α d (m + 1) * C b = C (τ^[m] b) * twistedSeq τ α d (m + 1) := by
  induction m with
  | zero =>
    simp only [twistedSeq, mul_zero, smul_zero, zero_add, pow_zero, mul_one, Function.iterate_zero,
      id_eq, ← C_mul]
    rw [mul_comm d b]
  | succ m ih =>
    calc
      twistedSeq τ α d (m + 2) * C b
          = (α : k) • (X * (twistedSeq τ α d (m + 1) * C b)) +
              C d * (X ^ (m + 1) * C b) := by
            simp only [twistedSeq, add_mul, smul_mul_assoc, mul_assoc]
      _ = (α : k) • (X * (C (τ^[m] b) * twistedSeq τ α d (m + 1))) +
            C d * (C (τ^[m + 1] b) * X ^ (m + 1)) := by
          rw [ih, twistedPoly_X_pow_mul_C]
      _ = (α : k) • (C (τ^[m + 1] b) * (X * twistedSeq τ α d (m + 1))) +
            C (τ^[m + 1] b) * (C d * X ^ (m + 1)) := by
          rw [← mul_assoc X, twistedPoly_X_mul_C, mul_assoc, ← mul_assoc (C d), ← C_mul,
            mul_comm d, C_mul, mul_assoc, ← Function.iterate_succ_apply' (f := τ) m b]
      _ = C (τ^[m + 1] b) * twistedSeq τ α d (m + 2) := by
          simp only [twistedSeq, mul_add, mul_smul_comm]

private theorem C_symm_mul_twistedSeq_mul_C (τ : B ≃ₐ[k] B) (α : kˣ) (d : B)
    (m : ℕ) (a b : B) :
    C (τ.symm a) * twistedSeq τ α d m * C b = C (τ.symm (a * τ^[m] b)) * twistedSeq τ α d m := by
  cases m with
  | zero => simp [twistedSeq]
  | succ m =>
    rw [mul_assoc, twistedSeq_succ_mul_C, ← mul_assoc, ← C_mul, Function.iterate_succ_apply',
      map_mul τ.symm, τ.symm_apply_apply]

private noncomputable def twistedDerivLin (τ : B ≃ₐ[k] B) (α : kˣ) (d : B) :
    TwistedPoly τ →ₗ[k] TwistedPoly τ :=
  (Finsupp.lsum k fun m ↦
    (LinearMap.mul k (TwistedPoly τ)).flip (twistedSeq τ α d m) ∘ₗ
      (C.comp (τ.symm.toLinearMap))).comp
    (leftCoeffLinearEquiv.toLinearMap.restrictScalars k)

private theorem twistedDerivLin_monomial (τ : B ≃ₐ[k] B) (α : kˣ) (d : B) (m : ℕ) (a : B) :
    twistedDerivLin τ α d (monomial m a) = C (τ.symm a) * twistedSeq τ α d m := by
  simp [twistedDerivLin]

private theorem twistedDerivLin_leibniz_monomial (τ : B ≃ₐ[k] B) (α : kˣ) (d : B)
    (m n : ℕ) (a b : B) :
    twistedDerivLin τ α d (monomial m a * monomial n b) =
      twistedEndo τ α (monomial m a) * twistedDerivLin τ α d (monomial n b) +
        twistedDerivLin τ α d (monomial m a) * monomial n b := by
  have hmul : monomial (σ := (τ : B →ₐ[k] B)) (δ := 0) m a * monomial n b =
      monomial (m + n) (a * τ^[m] b) := by
    rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, mul_assoc, ← mul_assoc (X ^ m),
      twistedPoly_X_pow_mul_C, mul_assoc, ← pow_add, ← mul_assoc (C a), ← C_mul,
      C_mul_X_pow_eq_monomial]
  have hend : twistedEndo τ α (monomial m a) = C (τ.symm a) * ((α : k) ^ m • X ^ m) := by
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, twistedEndo_C, twistedEndo_X, smul_pow]
  rw [hmul, twistedDerivLin_monomial, twistedDerivLin_monomial, twistedDerivLin_monomial, hend,
    twistedSeq_add, mul_add]
  congr 1
  · have h1 : C (τ.symm (a * τ^[m] b)) * (((α : k) ^ m • X ^ m) * twistedSeq τ α d n) =
        (α : k) ^ m • (C (τ.symm a) * C (τ.symm (τ^[m] b)) * X ^ m * twistedSeq τ α d n) := by
      simp only [map_mul, C_mul, smul_mul_assoc, mul_smul_comm, mul_assoc]
    have h2 : C (τ.symm a) * ((α : k) ^ m • X ^ m) * (C (τ.symm b) * twistedSeq τ α d n) =
        (α : k) ^ m • (C (τ.symm a) * (X ^ m * C (τ.symm b)) * twistedSeq τ α d n) := by
      simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]
    rw [h1, h2, twistedPoly_X_pow_mul_C, twistedPoly_iterate_symm]
    simp only [mul_assoc]
  · rw [← C_mul_X_pow_eq_monomial b n, ← mul_assoc, ← mul_assoc, C_symm_mul_twistedSeq_mul_C,
      mul_assoc]

private theorem twistedDerivLin_leibniz_monomial_left (τ : B ≃ₐ[k] B) (α : kˣ) (d : B)
    (m : ℕ) (a : B) (q : TwistedPoly τ) :
    twistedDerivLin τ α d (monomial m a * q) =
      twistedEndo τ α (monomial m a) * twistedDerivLin τ α d q +
        twistedDerivLin τ α d (monomial m a) * q := by
  induction q using induction_on with
  | zero => simp
  | add n b q _ _ ih =>
    rw [mul_add, map_add, map_add, mul_add, mul_add, ih, twistedDerivLin_leibniz_monomial]
    abel

private noncomputable def twistedDeriv (τ : B ≃ₐ[k] B) (α : kˣ) (d : B) :
    TauCeti.SigmaDerivation (twistedEndo τ α).toAlgHom where
  toLinearMap := twistedDerivLin τ α d
  leibniz' p q := by
    induction p using induction_on with
    | zero => simp
    | add m a p _ _ ih =>
      simp only [add_mul, map_add, AlgEquiv.coe_toAlgHom, ih,
        twistedDerivLin_leibniz_monomial_left]
      abel
  map_one' := by
    rw [← C_one, ← monomial_zero_left, twistedDerivLin_monomial, twistedSeq, mul_zero]

private theorem twistedDeriv_C (τ : B ≃ₐ[k] B) (α : kˣ) (d : B) (b : B) :
    twistedDeriv τ α d (C b) = 0 := by
  change twistedDerivLin τ α d (C b) = 0
  rw [← monomial_zero_left, twistedDerivLin_monomial, twistedSeq, mul_zero]

private theorem twistedDeriv_X (τ : B ≃ₐ[k] B) (α : kˣ) (d : B) :
    twistedDeriv τ α d X = C d := by
  change twistedDerivLin τ α d X = C d
  rw [X_eq_monomial, twistedDerivLin_monomial]
  simp [twistedSeq]

private theorem liftAlgHom_iterated_rel {S : Type*} [Semiring S] [Algebra k S]
    {τ : B ≃ₐ[k] B} {σ' : TwistedPoly τ →ₐ[k] TwistedPoly τ} {δ' : TauCeti.SigmaDerivation σ'}
    (f : TwistedPoly τ →ₐ[k] S) (x : S)
    (hC : ∀ b : B, x * f (C b) = f (σ' (C b)) * x + f (δ' (C b)))
    (hX : x * f X = f (σ' X) * x + f (δ' X)) :
    ∀ s : TwistedPoly τ, x * f s = f (σ' s) * x + f (δ' s) := by
  intro s
  induction s using induction_on_mul with
  | C b => exact hC b
  | X => exact hX
  | add s₁ s₂ ih₁ ih₂ =>
    simp only [map_add, mul_add, add_mul, ih₁, ih₂]
    abel
  | mul s₁ s₂ ih₁ ih₂ =>
    calc
      x * f (s₁ * s₂) = (x * f s₁) * f s₂ := by rw [map_mul, mul_assoc]
      _ = (f (σ' s₁) * x + f (δ' s₁)) * f s₂ := by rw [ih₁]
      _ = f (σ' s₁) * (x * f s₂) + f (δ' s₁) * f s₂ := by rw [add_mul, mul_assoc]
      _ = f (σ' s₁) * (f (σ' s₂) * x + f (δ' s₂)) + f (δ' s₁) * f s₂ := by rw [ih₂]
      _ = f (σ' (s₁ * s₂)) * x + f (δ' (s₁ * s₂)) := by
        simp only [map_mul, TauCeti.SigmaDerivation.leibniz, map_add, mul_add, mul_assoc, add_assoc]

end SharedOreExtensionHelpers

section AmbiskewDefinition

variable {k : Type*} [CommRing k]

/-- The inner skew polynomial ring `S = B[x; σ⁻¹]` used to define `R(B, σ, c, p)`. -/
abbrev AmbiskewInner (B : Type*) [CommRing B] [Algebra k B] (σ : B ≃ₐ[k] B) :=
  TauCeti.OreExtension (σ.symm : B →ₐ[k] B) 0

section

variable {B : Type*} [CommRing B] [Algebra k B]

/-- The extended `k`-algebra automorphism `σ` on `AmbiskewInner B σ` sending `b ↦ σ b` and
`x ↦ p • x` (`main.tex:469`). -/
noncomputable def ambiskewOuterEndo (σ : B ≃ₐ[k] B) (p : kˣ) :
    AmbiskewInner B σ ≃ₐ[k] AmbiskewInner B σ :=
  twistedEndo σ.symm p

/-- Definitional unfolding of `ambiskewOuterEndo` on constant polynomials `C b`. -/
@[simp]
theorem ambiskewOuterEndo_C (σ : B ≃ₐ[k] B) (p : kˣ) (b : B) :
    ambiskewOuterEndo σ p (C b) = C (σ b) :=
  twistedEndo_C σ.symm p b

/-- Action of `ambiskewOuterEndo` on the inner variable `X`. -/
@[simp]
theorem ambiskewOuterEndo_X (σ : B ≃ₐ[k] B) (p : kˣ) :
    ambiskewOuterEndo σ p X = (p : k) • X :=
  twistedEndo_X σ.symm p

/-- Action of `(ambiskewOuterEndo σ p).symm` on constant polynomials `C b`. -/
@[simp]
theorem ambiskewOuterEndo_symm_C (σ : B ≃ₐ[k] B) (p : kˣ) (b : B) :
    (ambiskewOuterEndo σ p).symm (C b) = C (σ.symm b) :=
  twistedEndo_symm_C σ.symm p b

/-- Action of `(ambiskewOuterEndo σ p).symm` on the inner variable `X`. -/
@[simp]
theorem ambiskewOuterEndo_symm_X (σ : B ≃ₐ[k] B) (p : kˣ) :
    (ambiskewOuterEndo σ p).symm X = ((p⁻¹ : kˣ) : k) • X :=
  twistedEndo_symm_X σ.symm p

/-- The `ambiskewOuterEndo`-derivation `δ` on `AmbiskewInner B σ` sending `B ↦ 0` and `x ↦ c`
(`main.tex:469–470`). -/
noncomputable def ambiskewOuterDeriv (σ : B ≃ₐ[k] B) (c : B) (p : kˣ) :
    TauCeti.SigmaDerivation (ambiskewOuterEndo σ p).toAlgHom :=
  twistedDeriv σ.symm p c

/-- `ambiskewOuterDeriv` vanishes on constants `C b`. -/
@[simp]
theorem ambiskewOuterDeriv_C (σ : B ≃ₐ[k] B) (c : B) (p : kˣ) (b : B) :
    ambiskewOuterDeriv σ c p (C b) = 0 :=
  twistedDeriv_C σ.symm p c b

/-- `ambiskewOuterDeriv` sends the inner variable `X` to `C c`. -/
@[simp]
theorem ambiskewOuterDeriv_X (σ : B ≃ₐ[k] B) (c : B) (p : kˣ) :
    ambiskewOuterDeriv σ c p X = C c :=
  twistedDeriv_X σ.symm p c

end

/-- Jordan's ambiskew polynomial ring `R(B, σ, c, p) = B[x; σ⁻¹][y; σ, δ]` (`main.tex:470`). -/
abbrev AmbiskewRing (B : Type*) [CommRing B] [Algebra k B] (σ : B ≃ₐ[k] B) (c : B) (p : kˣ) :=
  TauCeti.OreExtension (ambiskewOuterEndo σ p).toAlgHom (ambiskewOuterDeriv σ c p)

section

variable {B : Type*} [CommRing B] [Algebra k B]

/-- Canonical `k`-algebra embedding `B →ₐ[k] AmbiskewRing B σ c p`. -/
noncomputable def ambiskewEmbedB (σ : B ≃ₐ[k] B) (c : B) (p : kˣ) :
    B →ₐ[k] AmbiskewRing B σ c p :=
  CAlgHom.comp CAlgHom

/-- Pointwise evaluation of `ambiskewEmbedB`. -/
theorem ambiskewEmbedB_apply (σ : B ≃ₐ[k] B) (c : B) (p : kˣ) (b : B) :
    ambiskewEmbedB σ c p b = C (C b) := by
  rw [ambiskewEmbedB, AlgHom.comp_apply, CAlgHom_eq_C, CAlgHom_eq_C]

/-- `ambiskewEmbedB` is injective. -/
theorem ambiskewEmbedB_injective (σ : B ≃ₐ[k] B) (c : B) (p : kˣ) :
    Function.Injective (ambiskewEmbedB σ c p) := by
  intro a b h
  rw [ambiskewEmbedB_apply, ambiskewEmbedB_apply] at h
  simp only [← CRingHom_eq_C] at h
  exact CRingHom_injective (CRingHom_injective h)

/-- The inner indeterminate `x` inside `AmbiskewRing B σ c p`. -/
noncomputable def ambiskewX (σ : B ≃ₐ[k] B) (c : B) (p : kˣ) : AmbiskewRing B σ c p :=
  C X

/-- Definitional unfolding of `ambiskewX`. -/
theorem ambiskewX_def (σ : B ≃ₐ[k] B) (c : B) (p : kˣ) :
    ambiskewX σ c p = C X := by
  rw [ambiskewX]

/-- The outer indeterminate `y` inside `AmbiskewRing B σ c p`. -/
noncomputable def ambiskewY (σ : B ≃ₐ[k] B) (c : B) (p : kˣ) : AmbiskewRing B σ c p :=
  X

/-- Definitional unfolding of `ambiskewY`. -/
theorem ambiskewY_def (σ : B ≃ₐ[k] B) (c : B) (p : kˣ) :
    ambiskewY σ c p = X := by
  rw [ambiskewY]

/-- First defining ambiskew relation (`main.tex:471`): `y * x - p • (x * y) = c`. -/
theorem ambiskew_rel_yx (σ : B ≃ₐ[k] B) (c : B) (p : kˣ) :
    ambiskewY σ c p * ambiskewX σ c p - (p : k) • (ambiskewX σ c p * ambiskewY σ c p) =
      ambiskewEmbedB σ c p c := by
  rw [ambiskewY_def, ambiskewX_def, ambiskewEmbedB_apply, X_mul_C]
  simp

/-- Second defining ambiskew relation (`main.tex:471`): `x * b = σ⁻¹(b) * x`. -/
theorem ambiskew_rel_xb (σ : B ≃ₐ[k] B) (c : B) (p : kˣ) (b : B) :
    ambiskewX σ c p * ambiskewEmbedB σ c p b =
      ambiskewEmbedB σ c p (σ.symm b) * ambiskewX σ c p := by
  rw [ambiskewX_def, ambiskewEmbedB_apply, ambiskewEmbedB_apply, ← C_mul, ← C_mul,
    twistedPoly_X_mul_C]

/-- Third defining ambiskew relation (`main.tex:471`): `y * b = σ(b) * y`. -/
theorem ambiskew_rel_yb (σ : B ≃ₐ[k] B) (c : B) (p : kˣ) (b : B) :
    ambiskewY σ c p * ambiskewEmbedB σ c p b = ambiskewEmbedB σ c p (σ b) * ambiskewY σ c p := by
  rw [ambiskewY_def, ambiskewEmbedB_apply, ambiskewEmbedB_apply, X_mul_C]
  simp

end

end AmbiskewDefinition

section AlternatePresentation

variable {k : Type*} [CommRing k]

/-- The inner skew polynomial ring `B[y; σ]` for the alternate presentation (`main.tex:474`). -/
abbrev AmbiskewAltInner (B : Type*) [CommRing B] [Algebra k B] (σ : B ≃ₐ[k] B) :=
  TauCeti.OreExtension (σ : B →ₐ[k] B) 0

section

variable {B : Type*} [CommRing B] [Algebra k B]

/-- The extended `k`-algebra automorphism on `AmbiskewAltInner B σ` sending `b ↦ σ⁻¹ b` and
`y ↦ p⁻¹ • y` (`main.tex:474`). -/
noncomputable def ambiskewAltEndo (σ : B ≃ₐ[k] B) (p : kˣ) :
    AmbiskewAltInner B σ ≃ₐ[k] AmbiskewAltInner B σ :=
  twistedEndo σ p⁻¹

/-- Action of `ambiskewAltEndo` on constant polynomials `C b`. -/
@[simp]
theorem ambiskewAltEndo_C (σ : B ≃ₐ[k] B) (p : kˣ) (b : B) :
    ambiskewAltEndo σ p (C b) = C (σ.symm b) :=
  twistedEndo_C σ p⁻¹ b

/-- Action of `ambiskewAltEndo` on `X` (representing `y`). -/
@[simp]
theorem ambiskewAltEndo_X (σ : B ≃ₐ[k] B) (p : kˣ) :
    ambiskewAltEndo σ p X = ((p⁻¹ : kˣ) : k) • X :=
  twistedEndo_X σ p⁻¹

/-- The `ambiskewAltEndo`-derivation `δ'` on `B[y; σ]` sending `B ↦ 0` and `y ↦ -p⁻¹ • c`
(`main.tex:474`). -/
noncomputable def ambiskewAltDeriv (σ : B ≃ₐ[k] B) (c : B) (p : kˣ) :
    TauCeti.SigmaDerivation (ambiskewAltEndo σ p).toAlgHom :=
  twistedDeriv σ p⁻¹ (-(((p⁻¹ : kˣ) : k) • c))

/-- `ambiskewAltDeriv` vanishes on constants `C b`. -/
@[simp]
theorem ambiskewAltDeriv_C (σ : B ≃ₐ[k] B) (c : B) (p : kˣ) (b : B) :
    ambiskewAltDeriv σ c p (C b) = 0 :=
  twistedDeriv_C σ p⁻¹ (-(((p⁻¹ : kˣ) : k) • c)) b

/-- `ambiskewAltDeriv` sends `X` (representing `y`) to `-(((p⁻¹ : kˣ) : k) • C c)`. -/
@[simp]
theorem ambiskewAltDeriv_X (σ : B ≃ₐ[k] B) (c : B) (p : kˣ) :
    ambiskewAltDeriv σ c p X = -(((p⁻¹ : kˣ) : k) • C c) :=
  (twistedDeriv_X σ p⁻¹ (-(((p⁻¹ : kˣ) : k) • c))).trans (by simp)

end

/-- Alternate iterated Ore presentation `B[y; σ][x; σ⁻¹, δ']` (`main.tex:474`). -/
abbrev AmbiskewAlt (B : Type*) [CommRing B] [Algebra k B] (σ : B ≃ₐ[k] B) (c : B) (p : kˣ) :=
  TauCeti.OreExtension (ambiskewAltEndo σ p).toAlgHom (ambiskewAltDeriv σ c p)

variable {B : Type*} [CommRing B] [Algebra k B]

/-- Canonical `k`-algebra embedding `B →ₐ[k] AmbiskewAlt B σ c p`. -/
noncomputable def ambiskewAltEmbedB (σ : B ≃ₐ[k] B) (c : B) (p : kˣ) :
    B →ₐ[k] AmbiskewAlt B σ c p :=
  CAlgHom.comp CAlgHom

/-- Pointwise evaluation of `ambiskewAltEmbedB`. -/
theorem ambiskewAltEmbedB_apply (σ : B ≃ₐ[k] B) (c : B) (p : kˣ) (b : B) :
    ambiskewAltEmbedB σ c p b = C (C b) := by
  rw [ambiskewAltEmbedB, AlgHom.comp_apply, CAlgHom_eq_C, CAlgHom_eq_C]

/-- The indeterminate `y` inside `AmbiskewAlt B σ c p`. -/
noncomputable def ambiskewAltY (σ : B ≃ₐ[k] B) (c : B) (p : kˣ) : AmbiskewAlt B σ c p :=
  C X

/-- Definitional unfolding of `ambiskewAltY`. -/
theorem ambiskewAltY_def (σ : B ≃ₐ[k] B) (c : B) (p : kˣ) :
    ambiskewAltY σ c p = C X := by
  rw [ambiskewAltY]

/-- The indeterminate `x` inside `AmbiskewAlt B σ c p`. -/
noncomputable def ambiskewAltX (σ : B ≃ₐ[k] B) (c : B) (p : kˣ) : AmbiskewAlt B σ c p :=
  X

/-- Definitional unfolding of `ambiskewAltX`. -/
theorem ambiskewAltX_def (σ : B ≃ₐ[k] B) (c : B) (p : kˣ) :
    ambiskewAltX σ c p = X := by
  rw [ambiskewAltX]

/-- Commutation relation `y * b = σ(b) * y` inside `AmbiskewAlt B σ c p`. -/
theorem ambiskewAlt_rel_yb (σ : B ≃ₐ[k] B) (c : B) (p : kˣ) (b : B) :
    ambiskewAltY σ c p * ambiskewAltEmbedB σ c p b =
      ambiskewAltEmbedB σ c p (σ b) * ambiskewAltY σ c p := by
  rw [ambiskewAltY_def, ambiskewAltEmbedB_apply, ambiskewAltEmbedB_apply, ← C_mul, ← C_mul,
    twistedPoly_X_mul_C]

/-- Commutation relation `x * b = σ⁻¹(b) * x` inside `AmbiskewAlt B σ c p`. -/
theorem ambiskewAlt_rel_xb (σ : B ≃ₐ[k] B) (c : B) (p : kˣ) (b : B) :
    ambiskewAltX σ c p * ambiskewAltEmbedB σ c p b =
      ambiskewAltEmbedB σ c p (σ.symm b) * ambiskewAltX σ c p := by
  rw [ambiskewAltX_def, ambiskewAltEmbedB_apply, ambiskewAltEmbedB_apply, X_mul_C]
  simp

/-- Commutation relation `x * y = p⁻¹ • (y * x) - p⁻¹ • c` inside `AmbiskewAlt B σ c p`. -/
theorem ambiskewAlt_rel_xy (σ : B ≃ₐ[k] B) (c : B) (p : kˣ) :
    ambiskewAltX σ c p * ambiskewAltY σ c p =
      ((p⁻¹ : kˣ) : k) • (ambiskewAltY σ c p * ambiskewAltX σ c p) -
        ((p⁻¹ : kˣ) : k) • ambiskewAltEmbedB σ c p c := by
  rw [ambiskewAltX_def, ambiskewAltY_def, ambiskewAltEmbedB_apply, X_mul_C]
  simp [sub_eq_add_neg]

/-- Commutation relation `y * x = p • (x * y) + c` inside `AmbiskewAlt B σ c p`. -/
theorem ambiskewAlt_rel_yx (σ : B ≃ₐ[k] B) (c : B) (p : kˣ) :
    ambiskewAltY σ c p * ambiskewAltX σ c p =
      (p : k) • (ambiskewAltX σ c p * ambiskewAltY σ c p) + ambiskewAltEmbedB σ c p c := by
  have h := congrArg ((p : k) • ·) (ambiskewAlt_rel_xy σ c p)
  simp only [smul_sub, smul_smul, Units.mul_inv, one_smul] at h
  exact (eq_add_of_sub_eq h.symm)

private noncomputable def ambiskewAltToRingHom (σ : B ≃ₐ[k] B) (c : B) (p : kˣ) :
    AmbiskewAlt B σ c p →ₐ[k] AmbiskewRing B σ c p :=
  let inner := liftAlgHom (ambiskewEmbedB σ c p) (ambiskewY σ c p) fun b ↦ by
    simpa using ambiskew_rel_yb σ c p b
  liftAlgHom inner (ambiskewX σ c p) <| liftAlgHom_iterated_rel inner (ambiskewX σ c p)
    (fun b ↦ by
      dsimp only [inner]
      rw [liftAlgHom_C]
      simpa [AlgEquiv.coe_toAlgHom] using ambiskew_rel_xb σ c p b)
    (by
      have hyx : ambiskewY σ c p * ambiskewX σ c p =
          (p : k) • (ambiskewX σ c p * ambiskewY σ c p) + ambiskewEmbedB σ c p c :=
        eq_add_of_sub_eq' (ambiskew_rel_yx σ c p)
      have h' := congrArg (((p⁻¹ : kˣ) : k) • ·) hyx
      simp only [smul_add, smul_smul, Units.inv_mul, one_smul] at h'
      have hrel : ambiskewX σ c p * ambiskewY σ c p =
          ((p⁻¹ : kˣ) : k) • (ambiskewY σ c p * ambiskewX σ c p) -
            ((p⁻¹ : kˣ) : k) • ambiskewEmbedB σ c p c :=
        eq_sub_of_add_eq h'.symm
      dsimp only [inner]
      simp only [AlgEquiv.coe_toAlgHom, liftAlgHom_X, ambiskewAltEndo_X, map_smul, smul_mul_assoc,
        ambiskewAltDeriv_X, map_neg, liftAlgHom_C, ← sub_eq_add_neg]
      exact hrel)

private noncomputable def ambiskewRingToAltHom (σ : B ≃ₐ[k] B) (c : B) (p : kˣ) :
    AmbiskewRing B σ c p →ₐ[k] AmbiskewAlt B σ c p :=
  let inner := liftAlgHom (ambiskewAltEmbedB σ c p) (ambiskewAltX σ c p) fun b ↦ by
    simpa using ambiskewAlt_rel_xb σ c p b
  liftAlgHom inner (ambiskewAltY σ c p) <| liftAlgHom_iterated_rel inner (ambiskewAltY σ c p)
    (fun b ↦ by
      dsimp only [inner]
      rw [liftAlgHom_C]
      simpa [AlgEquiv.coe_toAlgHom] using ambiskewAlt_rel_yb σ c p b)
    (by
      dsimp only [inner]
      simp only [AlgEquiv.coe_toAlgHom, liftAlgHom_X, ambiskewOuterEndo_X, map_smul,
        smul_mul_assoc, ambiskewOuterDeriv_X, liftAlgHom_C]
      exact ambiskewAlt_rel_yx σ c p)

private theorem ambiskewAltToRingHom_embedB (σ : B ≃ₐ[k] B) (c : B) (p : kˣ) (b : B) :
    ambiskewAltToRingHom σ c p (ambiskewAltEmbedB σ c p b) = ambiskewEmbedB σ c p b := by
  rw [ambiskewAltToRingHom, ambiskewAltEmbedB_apply, liftAlgHom_C, liftAlgHom_C]

private theorem ambiskewAltToRingHom_Y (σ : B ≃ₐ[k] B) (c : B) (p : kˣ) :
    ambiskewAltToRingHom σ c p (ambiskewAltY σ c p) = ambiskewY σ c p := by
  rw [ambiskewAltToRingHom, ambiskewAltY_def, liftAlgHom_C, liftAlgHom_X]

private theorem ambiskewAltToRingHom_X (σ : B ≃ₐ[k] B) (c : B) (p : kˣ) :
    ambiskewAltToRingHom σ c p (ambiskewAltX σ c p) = ambiskewX σ c p := by
  rw [ambiskewAltToRingHom, ambiskewAltX_def, liftAlgHom_X]

private theorem ambiskewRingToAltHom_embedB (σ : B ≃ₐ[k] B) (c : B) (p : kˣ) (b : B) :
    ambiskewRingToAltHom σ c p (ambiskewEmbedB σ c p b) = ambiskewAltEmbedB σ c p b := by
  rw [ambiskewRingToAltHom, ambiskewEmbedB_apply, liftAlgHom_C, liftAlgHom_C]

private theorem ambiskewRingToAltHom_X (σ : B ≃ₐ[k] B) (c : B) (p : kˣ) :
    ambiskewRingToAltHom σ c p (ambiskewX σ c p) = ambiskewAltX σ c p := by
  rw [ambiskewRingToAltHom, ambiskewX_def, liftAlgHom_C, liftAlgHom_X]

private theorem ambiskewRingToAltHom_Y (σ : B ≃ₐ[k] B) (c : B) (p : kˣ) :
    ambiskewRingToAltHom σ c p (ambiskewY σ c p) = ambiskewAltY σ c p := by
  rw [ambiskewRingToAltHom, ambiskewY_def, liftAlgHom_X]

/-- Equivalence of `k`-algebras `B[y; σ][x; σ⁻¹, δ'] ≃ₐ[k] R(B, σ, c, p)` (`main.tex:474`). -/
noncomputable def ambiskewAltEquiv (σ : B ≃ₐ[k] B) (c : B) (p : kˣ) :
    AmbiskewAlt B σ c p ≃ₐ[k] AmbiskewRing B σ c p :=
  AlgEquiv.ofAlgHom (ambiskewAltToRingHom σ c p) (ambiskewRingToAltHom σ c p)
    (algHom_ext
      (fun s ↦ by
        induction s using induction_on_mul with
        | C b =>
          simp only [AlgHom.comp_apply, AlgHom.id_apply, ← ambiskewEmbedB_apply,
            ambiskewRingToAltHom_embedB, ambiskewAltToRingHom_embedB]
        | X =>
          simp only [AlgHom.comp_apply, AlgHom.id_apply, ← ambiskewX_def,
            ambiskewRingToAltHom_X, ambiskewAltToRingHom_X]
        | add s₁ s₂ ih₁ ih₂ =>
          simp only [← CAlgHom_eq_C, map_add]
          simp only [CAlgHom_eq_C]
          rw [ih₁, ih₂]
        | mul s₁ s₂ ih₁ ih₂ => simp only [C_mul, map_mul, ih₁, ih₂])
      (by
        simp only [AlgHom.comp_apply, AlgHom.id_apply, ← ambiskewY_def,
          ambiskewRingToAltHom_Y, ambiskewAltToRingHom_Y]))
    (algHom_ext
      (fun s ↦ by
        induction s using induction_on_mul with
        | C b =>
          simp only [AlgHom.comp_apply, AlgHom.id_apply, ← ambiskewAltEmbedB_apply,
            ambiskewAltToRingHom_embedB, ambiskewRingToAltHom_embedB]
        | X =>
          simp only [AlgHom.comp_apply, AlgHom.id_apply, ← ambiskewAltY_def,
            ambiskewAltToRingHom_Y, ambiskewRingToAltHom_Y]
        | add s₁ s₂ ih₁ ih₂ =>
          simp only [← CAlgHom_eq_C, map_add]
          simp only [CAlgHom_eq_C]
          rw [ih₁, ih₂]
        | mul s₁ s₂ ih₁ ih₂ => simp only [C_mul, map_mul, ih₁, ih₂])
      (by
        simp only [AlgHom.comp_apply, AlgHom.id_apply, ← ambiskewAltX_def,
          ambiskewAltToRingHom_X, ambiskewRingToAltHom_X]))

/-- Image of `ambiskewAltEmbedB σ c p b` under `ambiskewAltEquiv`. -/
@[simp]
theorem ambiskewAltEquiv_embedB (σ : B ≃ₐ[k] B) (c : B) (p : kˣ) (b : B) :
    ambiskewAltEquiv σ c p (ambiskewAltEmbedB σ c p b) = ambiskewEmbedB σ c p b := by
  rw [ambiskewAltEquiv]
  exact ambiskewAltToRingHom_embedB σ c p b

/-- Image of `ambiskewAltY` under `ambiskewAltEquiv` is `ambiskewY`. -/
@[simp]
theorem ambiskewAltEquiv_Y (σ : B ≃ₐ[k] B) (c : B) (p : kˣ) :
    ambiskewAltEquiv σ c p (ambiskewAltY σ c p) = ambiskewY σ c p := by
  rw [ambiskewAltEquiv]
  exact ambiskewAltToRingHom_Y σ c p

/-- Image of `ambiskewAltX` under `ambiskewAltEquiv` is `ambiskewX`. -/
@[simp]
theorem ambiskewAltEquiv_X (σ : B ≃ₐ[k] B) (c : B) (p : kˣ) :
    ambiskewAltEquiv σ c p (ambiskewAltX σ c p) = ambiskewX σ c p := by
  rw [ambiskewAltEquiv]
  exact ambiskewAltToRingHom_X σ c p

end AlternatePresentation

section GeneralizedWeylAlgebraRealization

open PaperLib.RingTheory (GeneralizedWeylAlgebra IsGWATriple)

variable {k : Type*} {B : Type*} [CommRing k] [CommRing B] [Algebra k B]

section

variable (σ : B ≃ₐ[k] B) (c : B) (p : kˣ)

/-- Extended `k`-algebra automorphism `σ` on `B[w]` sending `b ↦ σ b` and `w ↦ p w + σ c`
(`main.tex:474`). -/
noncomputable def ambiskewGWAEndo : Polynomial B ≃ₐ[k] Polynomial B :=
  let fwd := Polynomial.eval₂AlgHom (Polynomial.CAlgHom.comp σ.toAlgHom)
    ((p : k) • Polynomial.X + Polynomial.C (σ c)) fun _ ↦ Commute.all _ _
  let bwd := Polynomial.eval₂AlgHom (Polynomial.CAlgHom.comp σ.symm.toAlgHom)
    (((p⁻¹ : kˣ) : k) • (Polynomial.X - Polynomial.C c)) fun _ ↦ Commute.all _ _
  have hX1 : fwd Polynomial.X = (p : k) • Polynomial.X + Polynomial.C (σ c) :=
    Polynomial.eval₂_X _ _
  have hX2 : bwd Polynomial.X = ((p⁻¹ : kˣ) : k) • (Polynomial.X - Polynomial.C c) :=
    Polynomial.eval₂_X _ _
  AlgEquiv.ofAlgHom fwd bwd
    (Polynomial.algHom_ext' (AlgHom.ext fun b ↦ by simp [fwd, bwd])
      (by simp only [AlgHom.comp_apply, AlgHom.id_apply, hX2, map_smul, map_sub, hX1]
          simp [fwd, smul_smul]))
    (Polynomial.algHom_ext' (AlgHom.ext fun b ↦ by simp [fwd, bwd])
      (by simp only [AlgHom.comp_apply, AlgHom.id_apply, hX1, map_add, map_smul, hX2]
          simp [bwd, smul_smul]))

/-- Action of `ambiskewGWAEndo` on constant polynomials `C b`. -/
@[simp] theorem ambiskewGWAEndo_C (b : B) :
    ambiskewGWAEndo σ c p (Polynomial.C b) = Polynomial.C (σ b) := by simp [ambiskewGWAEndo]

/-- Action of `ambiskewGWAEndo` on `Polynomial.X`. -/
@[simp] theorem ambiskewGWAEndo_X : ambiskewGWAEndo σ c p Polynomial.X =
    (p : k) • Polynomial.X + Polynomial.C (σ c) := by simp [ambiskewGWAEndo]

/-- Action of `(ambiskewGWAEndo σ c p).symm` on constant polynomials `C b`. -/
@[simp] theorem ambiskewGWAEndo_symm_C (b : B) : (ambiskewGWAEndo σ c p).symm
    (Polynomial.C b) = Polynomial.C (σ.symm b) := by simp [ambiskewGWAEndo]

/-- Action of `(ambiskewGWAEndo σ c p).symm` on `Polynomial.X`. -/
@[simp] theorem ambiskewGWAEndo_symm_X : (ambiskewGWAEndo σ c p).symm Polynomial.X =
    ((p⁻¹ : kˣ) : k) • (Polynomial.X - Polynomial.C c) := by simp [ambiskewGWAEndo]

section

variable {D : Type*} [CommRing D] [Algebra k D] (τ : D ≃ₐ[k] D) (w : D) (φ : B →ₐ[k] D)

private noncomputable def ambiskewLiftToGWA
    (hτ : ∀ b : B, τ (φ b) = φ (σ b)) (hw : τ w = (p : k) • w + φ (σ c)) :
    AmbiskewRing B σ c p →ₐ[k] GeneralizedWeylAlgebra k τ w :=
  let ιG := GeneralizedWeylAlgebra.ι (R := k) τ w
  let xG := GeneralizedWeylAlgebra.x (R := k) τ w
  let yG := GeneralizedWeylAlgebra.y (R := k) τ w
  let inner : AmbiskewInner B σ →ₐ[k] GeneralizedWeylAlgebra k τ w :=
    liftAlgHom (ιG.comp (φ.comp σ.toAlgHom)) yG fun b ↦ by
      have hsymm : τ.symm (φ (σ b)) = φ b := τ.symm_apply_eq.mpr (hτ b).symm
      simp [ιG, yG, GeneralizedWeylAlgebra.y_mul_ι, hsymm, TauCeti.SigmaDerivation.coe_zero]
  liftAlgHom inner xG <| liftAlgHom_iterated_rel inner xG
    (fun b ↦ by dsimp only [inner]; rw [liftAlgHom_C]
                simp [ιG, xG, GeneralizedWeylAlgebra.x_mul_ι, hτ (σ b)])
    (by dsimp only [inner]
        simp [ιG, xG, yG, GeneralizedWeylAlgebra.x_mul_y, GeneralizedWeylAlgebra.y_mul_x, hw])

private theorem ambiskewLiftToGWA_embedB {hτ : ∀ b, τ (φ b) = φ (σ b)}
    {hw : τ w = (p : k) • w + φ (σ c)} (b : B) : ambiskewLiftToGWA σ c p τ w φ hτ hw
    (ambiskewEmbedB σ c p b) = GeneralizedWeylAlgebra.ι τ w (φ (σ b)) := by
  rw [ambiskewLiftToGWA, ambiskewEmbedB_apply, liftAlgHom_C, liftAlgHom_C]; rfl

private theorem ambiskewLiftToGWA_Y {hτ : ∀ b, τ (φ b) = φ (σ b)}
    {hw : τ w = (p : k) • w + φ (σ c)} : ambiskewLiftToGWA σ c p τ w φ hτ hw
    (ambiskewY σ c p) = GeneralizedWeylAlgebra.x τ w := by
  rw [ambiskewLiftToGWA, ambiskewY_def, liftAlgHom_X]

private theorem ambiskewLiftToGWA_X {hτ : ∀ b, τ (φ b) = φ (σ b)}
    {hw : τ w = (p : k) • w + φ (σ c)} : ambiskewLiftToGWA σ c p τ w φ hτ hw
    (ambiskewX σ c p) = GeneralizedWeylAlgebra.y τ w := by
  rw [ambiskewLiftToGWA, ambiskewX_def, liftAlgHom_C, liftAlgHom_X]

end

private noncomputable def gwaBaseToAmbiskewRingHom :
    Polynomial B →ₐ[k] AmbiskewRing B σ c p :=
  Polynomial.eval₂AlgHom ((ambiskewEmbedB σ c p).comp σ.symm.toAlgHom)
    (ambiskewX σ c p * ambiskewY σ c p) fun b ↦ by
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Commute, SemiconjBy, ← mul_assoc]
      conv_lhs => rw [← ambiskew_rel_xb, mul_assoc, ← σ.apply_symm_apply b,
        ← ambiskew_rel_yb, ← mul_assoc]

private theorem gwaBaseToAmbiskewRingHom_C (b : B) :
    gwaBaseToAmbiskewRingHom σ c p (Polynomial.C b) = ambiskewEmbedB σ c p (σ.symm b) := by
  rw [gwaBaseToAmbiskewRingHom, Polynomial.eval₂AlgHom_apply, Polynomial.eval₂_C]; rfl

private theorem gwaBaseToAmbiskewRingHom_X :
    gwaBaseToAmbiskewRingHom σ c p Polynomial.X = ambiskewX σ c p * ambiskewY σ c p := by
  rw [gwaBaseToAmbiskewRingHom, Polynomial.eval₂AlgHom_apply, Polynomial.eval₂_X]

private theorem gwaBase_semiconj {A : Type*} [Ring A] [Algebra k A]
    (base : Polynomial B →ₐ[k] A) (φ : Polynomial B ≃ₐ[k] Polynomial B) (w : A)
    (hC : ∀ b : B, w * base (Polynomial.C b) = base (φ (Polynomial.C b)) * w)
    (hX : w * base Polynomial.X = base (φ Polynomial.X) * w) :
    ∀ q : Polynomial B, w * base q = base (φ q) * w := by
  intro q
  induction q using Polynomial.induction_on with
  | C b => exact hC b
  | add _ _ ih₁ ih₂ => rw [map_add, map_add, map_add, mul_add, ih₁, ih₂, add_mul]
  | monomial n b ih =>
    rw [pow_succ, ← mul_assoc, map_mul base, ← mul_assoc w, ih, mul_assoc, hX, ← mul_assoc,
      ← map_mul base, ← map_mul φ]

private theorem isGWATriple_gwaToAmbiskew : IsGWATriple (ambiskewGWAEndo σ c p) Polynomial.X
    (gwaBaseToAmbiskewRingHom σ c p) (ambiskewY σ c p) (ambiskewX σ c p) := by
  have hyx : ambiskewY σ c p * ambiskewX σ c p =
      gwaBaseToAmbiskewRingHom σ c p (ambiskewGWAEndo σ c p Polynomial.X) := by
    rw [ambiskewGWAEndo_X, map_add, map_smul, gwaBaseToAmbiskewRingHom_X,
      gwaBaseToAmbiskewRingHom_C, AlgEquiv.symm_apply_apply]
    exact eq_add_of_sub_eq' (ambiskew_rel_yx σ c p)
  refine ⟨(gwaBaseToAmbiskewRingHom_X σ c p).symm, hyx, ?_, ?_⟩
  · refine gwaBase_semiconj _ (ambiskewGWAEndo σ c p) _ (fun b ↦ ?_)
      (by rw [← hyx, gwaBaseToAmbiskewRingHom_X, mul_assoc])
    rw [ambiskewGWAEndo_C, gwaBaseToAmbiskewRingHom_C, gwaBaseToAmbiskewRingHom_C,
      AlgEquiv.symm_apply_apply, ambiskew_rel_yb, AlgEquiv.apply_symm_apply]
  · refine gwaBase_semiconj _ (ambiskewGWAEndo σ c p).symm _ (fun b ↦ ?_) ?_
    · rw [ambiskewGWAEndo_symm_C, gwaBaseToAmbiskewRingHom_C, gwaBaseToAmbiskewRingHom_C]
      exact ambiskew_rel_xb σ c p (σ.symm b)
    · rw [ambiskewGWAEndo_symm_X, map_smul, map_sub, gwaBaseToAmbiskewRingHom_X,
        gwaBaseToAmbiskewRingHom_C, smul_mul_assoc, sub_mul, ← mul_assoc (ambiskewX σ c p),
        ← ambiskew_rel_xb σ c p c, mul_assoc (ambiskewX σ c p) (ambiskewY σ c p),
        eq_add_of_sub_eq' (ambiskew_rel_yx σ c p), mul_add, mul_smul_comm, add_sub_cancel_right,
        smul_smul, Units.inv_mul, one_smul, mul_assoc]

/-- Equivalence of `k`-algebras `R(B, σ, c, p) ≃ₐ[k] B[w](σ, w)` where `σ(w) = p w + σ(c)`
(`main.tex:474`). -/
noncomputable def ambiskewRingEquivGWA : AmbiskewRing B σ c p ≃ₐ[k]
    GeneralizedWeylAlgebra k (ambiskewGWAEndo σ c p) Polynomial.X :=
  AlgEquiv.ofAlgHom
    (ambiskewLiftToGWA σ c p (ambiskewGWAEndo σ c p) Polynomial.X Polynomial.CAlgHom
      (fun _ ↦ by simp) (by simp))
    (GeneralizedWeylAlgebra.lift (isGWATriple_gwaToAmbiskew σ c p))
    (GeneralizedWeylAlgebra.algHom_ext (fun q ↦ by
        rw [AlgHom.comp_apply, AlgHom.id_apply, GeneralizedWeylAlgebra.lift_ι]
        induction q using Polynomial.induction_on with
        | C b => rw [gwaBaseToAmbiskewRingHom_C, ambiskewLiftToGWA_embedB]; simp
        | add _ _ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂]
        | monomial n b ih =>
          rw [pow_succ, ← mul_assoc]; conv_lhs => rw [map_mul, map_mul, ih]
          simp only [gwaBaseToAmbiskewRingHom_X, map_mul, ambiskewLiftToGWA_X,
            ambiskewLiftToGWA_Y, GeneralizedWeylAlgebra.y_mul_x])
      (by rw [AlgHom.comp_apply, GeneralizedWeylAlgebra.lift_x, ambiskewLiftToGWA_Y]; rfl)
      (by rw [AlgHom.comp_apply, GeneralizedWeylAlgebra.lift_y, ambiskewLiftToGWA_X]; rfl))
    (algHom_ext (fun s ↦ by
        induction s using induction_on_mul with
        | C b =>
          rw [AlgHom.comp_apply, AlgHom.id_apply, ← ambiskewEmbedB_apply,
            ambiskewLiftToGWA_embedB, GeneralizedWeylAlgebra.lift_ι]
          simp [gwaBaseToAmbiskewRingHom_C]
        | X => rw [AlgHom.comp_apply, AlgHom.id_apply, ← ambiskewX_def, ambiskewLiftToGWA_X,
                 GeneralizedWeylAlgebra.lift_y]
        | add _ _ ih₁ ih₂ =>
          simp only [← CAlgHom_eq_C, map_add]; simp only [CAlgHom_eq_C]; rw [ih₁, ih₂]
        | mul _ _ ih₁ ih₂ => simp only [C_mul, map_mul, ih₁, ih₂])
      (by rw [AlgHom.comp_apply, AlgHom.id_apply, ← ambiskewY_def, ambiskewLiftToGWA_Y,
        GeneralizedWeylAlgebra.lift_x]))

/-- Image of `ambiskewEmbedB σ c p b` under `ambiskewRingEquivGWA`. -/
@[simp] theorem ambiskewRingEquivGWA_embedB (b : B) : ambiskewRingEquivGWA σ c p
    (ambiskewEmbedB σ c p b) = GeneralizedWeylAlgebra.ι (ambiskewGWAEndo σ c p) Polynomial.X
    (Polynomial.C (σ b)) := ambiskewLiftToGWA_embedB σ c p _ _ _ b

/-- Image of `ambiskewY` under `ambiskewRingEquivGWA` is `x`. -/
@[simp] theorem ambiskewRingEquivGWA_Y : ambiskewRingEquivGWA σ c p (ambiskewY σ c p) =
    GeneralizedWeylAlgebra.x (ambiskewGWAEndo σ c p) Polynomial.X :=
  ambiskewLiftToGWA_Y σ c p _ _ _

/-- Image of `ambiskewX` under `ambiskewRingEquivGWA` is `y`. -/
@[simp] theorem ambiskewRingEquivGWA_X : ambiskewRingEquivGWA σ c p (ambiskewX σ c p) =
    GeneralizedWeylAlgebra.y (ambiskewGWAEndo σ c p) Polynomial.X :=
  ambiskewLiftToGWA_X σ c p _ _ _

/-- Image of `ι (C b)` under `(ambiskewRingEquivGWA σ c p).symm`. -/
@[simp] theorem ambiskewRingEquivGWA_symm_ι_C (b : B) : (ambiskewRingEquivGWA σ c p).symm
    (GeneralizedWeylAlgebra.ι (ambiskewGWAEndo σ c p) Polynomial.X (Polynomial.C b)) =
    ambiskewEmbedB σ c p (σ.symm b) :=
  (GeneralizedWeylAlgebra.lift_ι _ (Polynomial.C b)).trans (gwaBaseToAmbiskewRingHom_C σ c p b)

/-- Image of `ι Polynomial.X` under `(ambiskewRingEquivGWA σ c p).symm`. -/
@[simp] theorem ambiskewRingEquivGWA_symm_ι_X : (ambiskewRingEquivGWA σ c p).symm
    (GeneralizedWeylAlgebra.ι (ambiskewGWAEndo σ c p) Polynomial.X Polynomial.X) =
    ambiskewX σ c p * ambiskewY σ c p :=
  (GeneralizedWeylAlgebra.lift_ι _ Polynomial.X).trans (gwaBaseToAmbiskewRingHom_X σ c p)

/-- Image of `x` under `(ambiskewRingEquivGWA σ c p).symm` is `ambiskewY`. -/
@[simp] theorem ambiskewRingEquivGWA_symm_x : (ambiskewRingEquivGWA σ c p).symm
    (GeneralizedWeylAlgebra.x (ambiskewGWAEndo σ c p) Polynomial.X) = ambiskewY σ c p :=
  GeneralizedWeylAlgebra.lift_x _

/-- Image of `y` under `(ambiskewRingEquivGWA σ c p).symm` is `ambiskewX`. -/
@[simp] theorem ambiskewRingEquivGWA_symm_y : (ambiskewRingEquivGWA σ c p).symm
    (GeneralizedWeylAlgebra.y (ambiskewGWAEndo σ c p) Polynomial.X) = ambiskewX σ c p :=
  GeneralizedWeylAlgebra.lift_y _

end

section

variable (σ : B ≃ₐ[k] B) (a : B)

/-- Canonical `k`-algebra homomorphism `R(B, σ, a - σ⁻¹(a), 1) →ₐ[k] B(σ, a)` exhibiting every
generalized Weyl algebra `B(σ, a)` as a quotient of an ambiskew polynomial ring (`main.tex:474`).
-/
noncomputable def ambiskewToGWAHom :
    AmbiskewRing B σ (a - σ.symm a) 1 →ₐ[k] GeneralizedWeylAlgebra k σ a :=
  ambiskewLiftToGWA σ (a - σ.symm a) 1 σ a (AlgHom.id k B) (fun _ ↦ rfl) (by simp)

/-- Image of `ambiskewEmbedB` under `ambiskewToGWAHom`. -/
@[simp] theorem ambiskewToGWAHom_embedB (b : B) : ambiskewToGWAHom σ a
    (ambiskewEmbedB σ (a - σ.symm a) 1 b) = GeneralizedWeylAlgebra.ι σ a (σ b) :=
  ambiskewLiftToGWA_embedB σ (a - σ.symm a) 1 σ a _ b

/-- Image of `ambiskewY` under `ambiskewToGWAHom` is `x σ a`. -/
@[simp] theorem ambiskewToGWAHom_Y : ambiskewToGWAHom σ a (ambiskewY σ (a - σ.symm a) 1) =
    GeneralizedWeylAlgebra.x σ a := ambiskewLiftToGWA_Y σ (a - σ.symm a) 1 σ a _

/-- Image of `ambiskewX` under `ambiskewToGWAHom` is `y σ a`. -/
@[simp] theorem ambiskewToGWAHom_X : ambiskewToGWAHom σ a (ambiskewX σ (a - σ.symm a) 1) =
    GeneralizedWeylAlgebra.y σ a := ambiskewLiftToGWA_X σ (a - σ.symm a) 1 σ a _

/-- Every generalized Weyl algebra `B(σ, a)` is a homomorphic image of the ambiskew polynomial
ring `R(B, σ, a - σ⁻¹(a), 1)` (`main.tex:474`). -/
theorem ambiskewToGWAHom_surjective : Function.Surjective (ambiskewToGWAHom σ a) := by
  intro z
  induction z using GeneralizedWeylAlgebra.induction_on with
  | hι d => exact ⟨ambiskewEmbedB σ (a - σ.symm a) 1 (σ.symm d), by simp⟩
  | hx => exact ⟨ambiskewY σ (a - σ.symm a) 1, ambiskewToGWAHom_Y σ a⟩
  | hy => exact ⟨ambiskewX σ (a - σ.symm a) 1, ambiskewToGWAHom_X σ a⟩
  | hadd _ _ ih₁ ih₂ => obtain ⟨_, rfl⟩ := ih₁; obtain ⟨_, rfl⟩ := ih₂; exact ⟨_, map_add _ _ _⟩
  | hmul _ _ ih₁ ih₂ => obtain ⟨_, rfl⟩ := ih₁; obtain ⟨_, rfl⟩ := ih₂; exact ⟨_, map_mul _ _ _⟩

@[reducible] private noncomputable def ambiskewFactorIdeal :
    TwoSidedIdeal (AmbiskewRing B σ (a - σ.symm a) 1) :=
  TwoSidedIdeal.span {(ambiskewX σ (a - σ.symm a) 1 * ambiskewY σ (a - σ.symm a) 1 -
    ambiskewEmbedB σ (a - σ.symm a) 1 (σ.symm a))}

private noncomputable def ambiskewQuotMkAlgHom : AmbiskewRing B σ (a - σ.symm a) 1 →ₐ[k]
    (AmbiskewRing B σ (a - σ.symm a) 1 ⧸ ambiskewFactorIdeal σ a) :=
  { TwoSidedIdeal.Quotient.mkRingHom (ambiskewFactorIdeal σ a) with
    commutes' := fun r ↦ by
      change TwoSidedIdeal.Quotient.mkRingHom _ (algebraMap k _ r) = algebraMap k _ r
      rw [TwoSidedIdeal.Quotient.coe_mkRingHom,
        ← TwoSidedIdeal.Quotient.idealQuotientMk_asIdeal_eq_mk]
      exact Ideal.Quotient.mk_algebraMap k _ r }

private theorem ambiskewQuotMkAlgHom_apply (r : AmbiskewRing B σ (a - σ.symm a) 1) :
    ambiskewQuotMkAlgHom σ a r = TwoSidedIdeal.Quotient.mk (ambiskewFactorIdeal σ a) r := by
  rw [ambiskewQuotMkAlgHom]; exact congrFun (TwoSidedIdeal.Quotient.coe_mkRingHom _) r

private theorem isGWATriple_gwaToAmbiskewQuot :
    IsGWATriple σ a ((ambiskewQuotMkAlgHom σ a).comp
        ((ambiskewEmbedB σ (a - σ.symm a) 1).comp σ.symm.toAlgHom))
      (ambiskewQuotMkAlgHom σ a (ambiskewY σ (a - σ.symm a) 1))
      (ambiskewQuotMkAlgHom σ a (ambiskewX σ (a - σ.symm a) 1)) := by
  refine ⟨sub_eq_zero.mp ?_, sub_eq_zero.mp ?_, fun b ↦ ?_, fun b ↦ ?_⟩
  · simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ← map_mul, ← map_sub,
      ambiskewQuotMkAlgHom_apply, TwoSidedIdeal.Quotient.eq_zero_iff_mem]
    exact TwoSidedIdeal.subset_span rfl
  · have hrel := ambiskew_rel_yx σ (a - σ.symm a) 1
    simp only [Units.val_one, one_smul, map_sub] at hrel
    have hdiff : ambiskewY σ (a - σ.symm a) 1 * ambiskewX σ (a - σ.symm a) 1 -
        ambiskewEmbedB σ (a - σ.symm a) 1 a =
        ambiskewX σ (a - σ.symm a) 1 * ambiskewY σ (a - σ.symm a) 1 -
          ambiskewEmbedB σ (a - σ.symm a) 1 (σ.symm a) :=
      sub_eq_sub_iff_sub_eq_sub.mp (by rw [hrel])
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply,
      ← map_mul, ← map_sub, hdiff, ambiskewQuotMkAlgHom_apply,
      TwoSidedIdeal.Quotient.eq_zero_iff_mem]
    exact TwoSidedIdeal.subset_span rfl
  · simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ← map_mul, ambiskew_rel_yb,
      AlgEquiv.apply_symm_apply, AlgEquiv.symm_apply_apply]
  · simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ← map_mul, ambiskew_rel_xb]

private noncomputable def gwaToAmbiskewQuotHom : GeneralizedWeylAlgebra k σ a →ₐ[k]
    (AmbiskewRing B σ (a - σ.symm a) 1 ⧸ ambiskewFactorIdeal σ a) :=
  GeneralizedWeylAlgebra.lift (isGWATriple_gwaToAmbiskewQuot σ a)

private theorem gwaToAmbiskewQuotHom_comp_ambiskewToGWAHom :
    (gwaToAmbiskewQuotHom σ a).comp (ambiskewToGWAHom σ a) = ambiskewQuotMkAlgHom σ a := by
  refine algHom_ext (fun s ↦ ?_) (by rw [AlgHom.comp_apply, ← ambiskewY_def,
    ambiskewToGWAHom_Y, gwaToAmbiskewQuotHom, GeneralizedWeylAlgebra.lift_x])
  induction s using induction_on_mul with
  | C b => simp [← ambiskewEmbedB_apply, gwaToAmbiskewQuotHom]
  | X => simp [← ambiskewX_def, gwaToAmbiskewQuotHom]
  | add _ _ ih₁ ih₂ =>
    simp only [← CAlgHom_eq_C, map_add]; simp only [CAlgHom_eq_C]; rw [ih₁, ih₂]
  | mul _ _ ih₁ ih₂ => simp only [C_mul, map_mul, ih₁, ih₂]

/-- The two-sided kernel of `ambiskewToGWAHom σ a` is generated by `x * y - σ⁻¹(a)`
(`main.tex:474`). -/
theorem twoSidedIdeal_ker_ambiskewToGWAHom :
    TwoSidedIdeal.ker (ambiskewToGWAHom σ a) = TwoSidedIdeal.span
      {(ambiskewX σ (a - σ.symm a) 1 * ambiskewY σ (a - σ.symm a) 1 -
        ambiskewEmbedB σ (a - σ.symm a) 1 (σ.symm a))} := by
  change TwoSidedIdeal.ker (ambiskewToGWAHom σ a) = ambiskewFactorIdeal σ a
  refine le_antisymm (fun r hr ↦ ?_) ?_
  · rw [TwoSidedIdeal.mem_ker] at hr
    have hcomp := congrArg (gwaToAmbiskewQuotHom σ a) hr
    rw [map_zero, ← AlgHom.comp_apply, gwaToAmbiskewQuotHom_comp_ambiskewToGWAHom,
      ambiskewQuotMkAlgHom_apply] at hcomp
    exact (TwoSidedIdeal.Quotient.eq_zero_iff_mem).mp hcomp
  · rw [ambiskewFactorIdeal, TwoSidedIdeal.span_le, Set.singleton_subset_iff,
      SetLike.mem_coe, TwoSidedIdeal.mem_ker]
    simp [GeneralizedWeylAlgebra.y_mul_x]

private noncomputable def ambiskewQuotDesc :
    (AmbiskewRing B σ (a - σ.symm a) 1 ⧸ ambiskewFactorIdeal σ a) →ₐ[k]
      GeneralizedWeylAlgebra k σ a :=
  { TwoSidedIdeal.Quotient.lift (ambiskewFactorIdeal σ a)
      (ambiskewToGWAHom σ a).toNonUnitalRingHom fun r hr ↦
        (TwoSidedIdeal.mem_ker (ambiskewToGWAHom σ a)).mp
          ((twoSidedIdeal_ker_ambiskewToGWAHom σ a).ge hr) with
    map_one' := by
      rw [← TwoSidedIdeal.Quotient.mk_one (ambiskewFactorIdeal σ a)]
      exact (TwoSidedIdeal.Quotient.lift_mk _ _ _ _).trans (map_one (ambiskewToGWAHom σ a))
    commutes' := fun r ↦
      (congrArg _ ((Ideal.Quotient.mk_algebraMap k (ambiskewFactorIdeal σ a).asIdeal r).symm.trans
        (TwoSidedIdeal.Quotient.idealQuotientMk_asIdeal_eq_mk (ambiskewFactorIdeal σ a) _))).trans
        ((TwoSidedIdeal.Quotient.lift_mk _ _ _ _).trans ((ambiskewToGWAHom σ a).commutes r)) }

private theorem ambiskewQuotDesc_mk (r : AmbiskewRing B σ (a - σ.symm a) 1) :
    ambiskewQuotDesc σ a (ambiskewQuotMkAlgHom σ a r) = ambiskewToGWAHom σ a r := by
  rw [ambiskewQuotMkAlgHom_apply]
  exact TwoSidedIdeal.Quotient.lift_mk _ _ _ _

/-- Every generalized Weyl algebra `B(σ, a)` is isomorphic as a `k`-algebra (and ring) to the
quotient of `R(B, σ, a - σ⁻¹(a), 1)` by the two-sided ideal generated by `x * y - σ⁻¹(a)`
(`main.tex:474`). -/
noncomputable def ambiskewQuotEquivGWA :
    (AmbiskewRing B σ (a - σ.symm a) 1 ⧸ TwoSidedIdeal.span
      {(ambiskewX σ (a - σ.symm a) 1 * ambiskewY σ (a - σ.symm a) 1 -
        ambiskewEmbedB σ (a - σ.symm a) 1 (σ.symm a))}) ≃ₐ[k]
      GeneralizedWeylAlgebra k σ a :=
  AlgEquiv.ofAlgHom (ambiskewQuotDesc σ a) (gwaToAmbiskewQuotHom σ a)
    (GeneralizedWeylAlgebra.algHom_ext
      (fun b ↦ by rw [AlgHom.comp_apply, gwaToAmbiskewQuotHom, GeneralizedWeylAlgebra.lift_ι,
        AlgHom.comp_apply, ambiskewQuotDesc_mk]; simp)
      (by rw [AlgHom.comp_apply, gwaToAmbiskewQuotHom, GeneralizedWeylAlgebra.lift_x,
        ambiskewQuotDesc_mk, ambiskewToGWAHom_Y, AlgHom.id_apply])
      (by rw [AlgHom.comp_apply, gwaToAmbiskewQuotHom, GeneralizedWeylAlgebra.lift_y,
        ambiskewQuotDesc_mk, ambiskewToGWAHom_X, AlgHom.id_apply]))
    (AlgHom.ext fun q ↦ by
      obtain ⟨r, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective (ambiskewFactorIdeal σ a) q
      rw [AlgHom.comp_apply, AlgHom.id_apply, ← ambiskewQuotMkAlgHom_apply, ambiskewQuotDesc_mk]
      exact AlgHom.congr_fun (gwaToAmbiskewQuotHom_comp_ambiskewToGWAHom σ a) r)

end

end GeneralizedWeylAlgebraRealization

end Papers.arxiv_2509_09220
