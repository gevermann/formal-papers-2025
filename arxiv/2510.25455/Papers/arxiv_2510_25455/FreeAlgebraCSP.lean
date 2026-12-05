module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Petukhov, "Countable separation
   property for associative algebras", arXiv:2510.25455, https://arxiv.org/abs/2510.25455.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Papers.arxiv_2510_25455.Defs

import PaperLib.Algebra.FreeAlgebra.Primitive
import PaperLib.FieldTheory.IsAlgClosed.Steinitz
import PaperLib.RingTheory.SimpleModule.CountableEnd
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Rat.Encodable
import Mathlib.FieldTheory.PrimeField
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.TwoSidedIdeal.Kernel
import Papers.arxiv_2510_25455.Stabilization

/-!
# E-CSP and Stabilization for Free Associative Algebras (Theorem 2 and Corollary 1)

This module formalizes Theorem 2 (`T:free`) and Corollary 1 from Alexey Petukhov's
*Countable separation property for associative algebras* (`TStabArx.tex`, lines 83–125 and
205–214), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Prime subfield and base-change**: `countable_bot_subfield`,
  `countable_freeAlgebra_bot_subfield`, `freeAlgebraSubfieldMap`, `freeAlgebraTensorEquiv`,
  `freeAlgebraTensorEquiv_tmul_one`, and `freeAlgebraSubfieldMap_injective`.
* **Theorem 2(a) counterexamples for `n = 1`**: `counterexample_theorem_2_a_fin_one` over
  `RatFunc ℚ` and `not_hasECSP_freeAlgebra_fin_one` over an arbitrary field `F`.
* **Theorem 2(a) sharp repairs for `n ≠ 1`**: `hasECSP_freeAlgebra_of_isEmpty`,
  `hasECSP_freeAlgebra_of_countable_nontrivial`, `theorem_2_a_ecsp`, `theorem_2_a`, and
  `theorem_2_a_line95`.
* **Theorem 2(b) on countably many generators**: `theorem_2_b_ecsp`, `theorem_2_b`,
  `theorem_2_b_via_filtration`, and `theorem_2_b_line95`.
* **Corollary 1 dichotomy**: `exists_stabilizing_freeAlgebra_fin_two`, `corollary_1`,
  `corollary_1_existential`, and `non_vacuity_corollary_1`.
-/

public section

namespace Papers.arxiv_2510_25455

open scoped Cardinal Polynomial TensorProduct

universe u v w

private lemma exists_ne_zero_mem_of_ne_bot'' {R : Type*} [NonUnitalNonAssocRing R]
    {I : TwoSidedIdeal R} (hI : I ≠ ⊥) : ∃ x ∈ I, x ≠ 0 := by
  by_contra! h
  exact hI (by ext x; simpa only [TwoSidedIdeal.mem_bot] using ⟨h x, fun hx ↦ hx ▸ I.zero_mem⟩)

private lemma ne_bot_of_mem_ne_zero'' {R : Type*} [NonUnitalNonAssocRing R]
    {I : TwoSidedIdeal R} {x : R} (hxI : x ∈ I) (hx0 : x ≠ 0) : I ≠ ⊥ :=
  fun h ↦ hx0 (by simpa [h, TwoSidedIdeal.mem_bot] using hxI)

/-! ### 1. Prime Subfield, Countability, and Base-Change of `FreeAlgebra` -/

section BaseChange

/-- The prime subfield `(⊥ : Subfield K)` of any field `K` is countable. -/
theorem countable_bot_subfield (K : Type v) [Field K] : Countable (⊥ : Subfield K) := by
  by_cases h0 : ringChar K = 0
  · have hcp : CharP K 0 := h0 ▸ ringChar.charP K
    have : CharZero K := CharP.charP_to_charZero K
    exact (Subfield.botEquivRat K).toEquiv.injective.countable
  · have hp : (ringChar K).Prime := (CharP.char_is_prime_or_zero K (ringChar K)).resolve_right h0
    have : Fact (ringChar K).Prime := ⟨hp⟩
    have hcp : CharP K (ringChar K) := ringChar.charP K
    let _ : Algebra (ZMod (ringChar K)) K := ZMod.algebra K (ringChar K)
    exact (Subfield.botEquivZMod K (ringChar K)).toEquiv.injective.countable

private lemma countable_freeAlgebra {R : Type*} (ι : Type*) [CommSemiring R]
    [Countable R] [Countable ι] : Countable (FreeAlgebra R ι) := by
  have : Countable (FreeMonoid ι) := FreeMonoid.toListEquiv.injective.countable
  exact ((FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := R) (X := ι)).toEquiv.trans
    (MonoidAlgebra.coeffLinearEquiv R).toEquiv).injective.countable

/-- For any field `K` and countable alphabet `ι`, `FreeAlgebra (⊥ : Subfield K) ι` is
countable. -/
theorem countable_freeAlgebra_bot_subfield (K : Type v) [Field K] (ι : Type u) [Countable ι] :
    Countable (FreeAlgebra (⊥ : Subfield K) ι) := by
  have := countable_bot_subfield K
  exact countable_freeAlgebra ι

/-- Canonical algebra embedding of `FreeAlgebra (⊥ : Subfield K) ι` into `FreeAlgebra K ι` over
the prime subfield `(⊥ : Subfield K)`. -/
noncomputable def freeAlgebraSubfieldMap (K : Type v) [Field K] (ι : Type u) :
    FreeAlgebra (⊥ : Subfield K) ι →ₐ[(⊥ : Subfield K)] FreeAlgebra K ι :=
  FreeAlgebra.lift (⊥ : Subfield K) (FreeAlgebra.ι K)

/-- Definitional expansion of `freeAlgebraSubfieldMap`. -/
theorem freeAlgebraSubfieldMap_def (K : Type v) [Field K] (ι : Type u) :
    freeAlgebraSubfieldMap K ι = FreeAlgebra.lift (⊥ : Subfield K) (FreeAlgebra.ι K) := by
  rfl

/-- Evaluation of `freeAlgebraSubfieldMap` on generators. -/
@[simp]
theorem freeAlgebraSubfieldMap_ι (K : Type v) [Field K] (ι : Type u) (i : ι) :
    freeAlgebraSubfieldMap K ι (FreeAlgebra.ι (⊥ : Subfield K) i) = FreeAlgebra.ι K i :=
  FreeAlgebra.lift_ι_apply _ i

private noncomputable def freeAlgebraTensorFwd (F : Type v) [Field F] (Ktilde : Type w)
    [Field Ktilde] [Algebra F Ktilde] (ι : Type u) :
    FreeAlgebra F ι ⊗[F] Ktilde →ₐ[F] FreeAlgebra Ktilde ι :=
  Algebra.TensorProduct.lift (FreeAlgebra.lift F (FreeAlgebra.ι Ktilde))
    ((Algebra.ofId Ktilde (FreeAlgebra Ktilde ι)).restrictScalars F)
    (fun _ c ↦ (Algebra.commutes c _).symm)

private noncomputable def freeAlgebraTensorBwd (F : Type v) [Field F] (Ktilde : Type w)
    [Field Ktilde] [Algebra F Ktilde] (ι : Type u) :
    FreeAlgebra Ktilde ι →ₐ[F] FreeAlgebra F ι ⊗[F] Ktilde :=
  (Algebra.TensorProduct.comm F Ktilde (FreeAlgebra F ι)).toAlgHom.comp
    ((FreeAlgebra.lift Ktilde (fun i ↦ (1 : Ktilde) ⊗ₜ[F] FreeAlgebra.ι F i)).restrictScalars F)

private lemma freeAlgebraTensorFwd_tmul (F : Type v) [Field F] (Ktilde : Type w) [Field Ktilde]
    [Algebra F Ktilde] (ι : Type u) (x : FreeAlgebra F ι) (c : Ktilde) :
    freeAlgebraTensorFwd F Ktilde ι (x ⊗ₜ[F] c) =
      FreeAlgebra.lift F (FreeAlgebra.ι Ktilde) x *
        algebraMap Ktilde (FreeAlgebra Ktilde ι) c :=
  rfl

private lemma freeAlgebraTensorBwd_algebraMap (F : Type v) [Field F] (Ktilde : Type w)
    [Field Ktilde] [Algebra F Ktilde] (ι : Type u) (c : Ktilde) :
    freeAlgebraTensorBwd F Ktilde ι (algebraMap Ktilde (FreeAlgebra Ktilde ι) c) =
      (1 : FreeAlgebra F ι) ⊗ₜ[F] c := by
  dsimp only [freeAlgebraTensorBwd]
  rw [AlgHom.comp_apply, AlgHom.coe_restrictScalars', AlgHom.commutes]
  simp

private lemma freeAlgebraTensorBwd_ι (F : Type v) [Field F] (Ktilde : Type w) [Field Ktilde]
    [Algebra F Ktilde] (ι : Type u) (i : ι) :
    freeAlgebraTensorBwd F Ktilde ι (FreeAlgebra.ι Ktilde i) =
      FreeAlgebra.ι F i ⊗ₜ[F] (1 : Ktilde) := by
  simp [freeAlgebraTensorBwd]

/-- Canonical `F`-algebra equivalence `FreeAlgebra F ι ⊗[F] Ktilde ≃ₐ[F] FreeAlgebra Ktilde ι`
for any field extension `Ktilde` of `F`. -/
noncomputable def freeAlgebraTensorEquiv (F : Type v) [Field F] (Ktilde : Type w)
    [Field Ktilde] [Algebra F Ktilde] (ι : Type u) :
    FreeAlgebra F ι ⊗[F] Ktilde ≃ₐ[F] FreeAlgebra Ktilde ι :=
  AlgEquiv.ofAlgHom (freeAlgebraTensorFwd F Ktilde ι) (freeAlgebraTensorBwd F Ktilde ι)
    (AlgHom.ext fun y ↦ by
      induction y with
      | grade0 c =>
        dsimp only [AlgHom.comp_apply, AlgHom.coe_id, id_eq]
        rw [freeAlgebraTensorBwd_algebraMap, freeAlgebraTensorFwd_tmul, map_one, one_mul]
      | grade1 i =>
        dsimp only [AlgHom.comp_apply, AlgHom.coe_id, id_eq]
        rw [freeAlgebraTensorBwd_ι, freeAlgebraTensorFwd_tmul, FreeAlgebra.lift_ι_apply,
          map_one, mul_one]
      | mul a b ha hb =>
        simp [map_mul, ha, hb]
      | add a b ha hb =>
        simp [map_add, ha, hb])
    (Algebra.TensorProduct.ext
      (FreeAlgebra.hom_ext (funext fun i ↦ by
        change freeAlgebraTensorBwd F Ktilde ι
            (freeAlgebraTensorFwd F Ktilde ι (FreeAlgebra.ι F i ⊗ₜ[F] (1 : Ktilde))) =
          FreeAlgebra.ι F i ⊗ₜ[F] (1 : Ktilde)
        rw [freeAlgebraTensorFwd_tmul, FreeAlgebra.lift_ι_apply, map_one, mul_one,
          freeAlgebraTensorBwd_ι]))
      (AlgHom.ext fun c ↦ by
        change freeAlgebraTensorBwd F Ktilde ι
            (freeAlgebraTensorFwd F Ktilde ι ((1 : FreeAlgebra F ι) ⊗ₜ[F] c)) =
          (1 : FreeAlgebra F ι) ⊗ₜ[F] c
        rw [freeAlgebraTensorFwd_tmul, map_one, one_mul, freeAlgebraTensorBwd_algebraMap]))

/-- Action of `freeAlgebraTensorEquiv` on a simple tensor `x ⊗ₜ[F] c`. -/
@[simp]
theorem freeAlgebraTensorEquiv_tmul (F : Type v) [Field F] (Ktilde : Type w) [Field Ktilde]
    [Algebra F Ktilde] (ι : Type u) (x : FreeAlgebra F ι) (c : Ktilde) :
    freeAlgebraTensorEquiv F Ktilde ι (x ⊗ₜ[F] c) =
      FreeAlgebra.lift F (FreeAlgebra.ι Ktilde) x * algebraMap Ktilde (FreeAlgebra Ktilde ι) c :=
  freeAlgebraTensorFwd_tmul F Ktilde ι x c

/-- Action of `freeAlgebraTensorEquiv` on `x ⊗ₜ[F] (1 : Ktilde)`. -/
theorem freeAlgebraTensorEquiv_tmul_one (F : Type v) [Field F] (Ktilde : Type w) [Field Ktilde]
    [Algebra F Ktilde] (ι : Type u) (x : FreeAlgebra F ι) :
    freeAlgebraTensorEquiv F Ktilde ι (x ⊗ₜ[F] (1 : Ktilde)) =
      FreeAlgebra.lift F (FreeAlgebra.ι Ktilde) x := by
  simp

private lemma tmul_one_injective {F : Type v} [Field F] {A : Type u} [AddCommGroup A] [Module F A]
    (Ktilde : Type w) [Field Ktilde] [Algebra F Ktilde] :
    Function.Injective (fun x : A ↦ x ⊗ₜ[F] (1 : Ktilde)) := by
  intro x y hxy
  dsimp only at hxy
  by_contra hne
  have hsub : (x - y) ⊗ₜ[F] (1 : Ktilde) = 0 := by rw [TensorProduct.sub_tmul, hxy, sub_self]
  obtain ⟨f, hf, -⟩ :=
    Submodule.exists_le_ker_of_notMem (p := (⊥ : Submodule F A)) (v := x - y)
      (by simp [sub_ne_zero.mpr hne])
  exact hf ((map_eq_zero_iff (algebraMap F Ktilde) (algebraMap F Ktilde).injective).mp <| by
    simpa [Algebra.smul_def] using congrArg
      (fun z : A ⊗[F] Ktilde ↦ TensorProduct.lid F Ktilde (f.rTensor Ktilde z)) hsub)

/-- The canonical map `freeAlgebraSubfieldMap K ι` is injective. -/
theorem freeAlgebraSubfieldMap_injective (K : Type v) [Field K] (ι : Type u) :
    Function.Injective (freeAlgebraSubfieldMap K ι) := by
  intro x y hxy
  apply tmul_one_injective (F := (⊥ : Subfield K)) K
  apply (freeAlgebraTensorEquiv (⊥ : Subfield K) K ι).injective
  simpa only [freeAlgebraTensorEquiv_tmul_one, freeAlgebraSubfieldMap_def] using hxy

end BaseChange

/-! ### 2. Theorem 2(a): `n = 1` Counterexamples -/

section FinOneCounterexample

/-- Counterexample to Theorem 2(a) for `n = 1`: over `K := RatFunc ℚ`, the kernel of
evaluation at `RatFunc.X` is a nonzero two-sided ideal of `FreeAlgebra K (Fin 1)` whose
intersection with the image of `FreeAlgebra (⊥ : Subfield K) (Fin 1)` is zero. -/
theorem counterexample_theorem_2_a_fin_one :
    ∃ I : TwoSidedIdeal (FreeAlgebra (RatFunc ℚ) (Fin 1)),
      I ≠ ⊥ ∧ ∀ f : FreeAlgebra (⊥ : Subfield (RatFunc ℚ)) (Fin 1),
        freeAlgebraSubfieldMap (RatFunc ℚ) (Fin 1) f ∈ I → f = 0 := by
  let K := RatFunc ℚ
  let F := (⊥ : Subfield K)
  let ev : FreeAlgebra K (Fin 1) →ₐ[K] K := FreeAlgebra.lift K (fun _ ↦ RatFunc.X)
  let I : TwoSidedIdeal (FreeAlgebra K (Fin 1)) := TwoSidedIdeal.ker ev.toRingHom
  let z : FreeAlgebra K (Fin 1) := FreeAlgebra.ι K 0 - algebraMap K _ RatFunc.X
  have hzI : z ∈ I := by
    rw [TwoSidedIdeal.mem_ker]
    change ev z = 0
    simp [z, ev]
  have hz0 : z ≠ 0 := sub_ne_zero.mpr (FreeAlgebra.ι_ne_algebraMap 0 RatFunc.X)
  refine ⟨I, ne_bot_of_mem_ne_zero'' hzI hz0, fun f hfI ↦ ?_⟩
  let e₀ : F ≃+* ℚ := Subfield.botEquivRat K
  let _ : Algebra F ℚ[X] := (Polynomial.C.comp e₀.toRingHom).toAlgebra
  let toPoly : FreeAlgebra F (Fin 1) →ₐ[F] ℚ[X] := FreeAlgebra.lift F (fun _ ↦ Polynomial.X)
  let _ : Algebra ℚ (FreeAlgebra F (Fin 1)) :=
    RingHom.toAlgebra' ((algebraMap F (FreeAlgebra F (Fin 1))).comp e₀.symm.toRingHom)
      (fun r x ↦ Algebra.commutes (e₀.symm r) x)
  let ofPoly : ℚ[X] →ₐ[ℚ] FreeAlgebra F (Fin 1) :=
    Polynomial.aeval (FreeAlgebra.ι F (0 : Fin 1))
  have hof_to : ∀ g : FreeAlgebra F (Fin 1), ofPoly (toPoly g) = g := fun g ↦ by
    induction g with
    | grade0 r =>
      have hcomm : toPoly (algebraMap F (FreeAlgebra F (Fin 1)) r) = Polynomial.C (e₀ r) := by
        rw [AlgHom.commutes]
        rfl
      rw [hcomm]
      change ofPoly (algebraMap ℚ ℚ[X] (e₀ r)) = _
      rw [AlgHom.commutes]
      change algebraMap F (FreeAlgebra F (Fin 1)) (e₀.symm (e₀ r)) = _
      rw [e₀.symm_apply_apply]
    | grade1 i =>
      obtain rfl : i = 0 := Subsingleton.elim i 0
      simp [toPoly, ofPoly]
    | mul a b ha hb => simp only [map_mul, ha, hb]
    | add a b ha hb => simp only [map_add, ha, hb]
  have heval_of : ∀ p : ℚ[X],
      ev (freeAlgebraSubfieldMap K (Fin 1) (ofPoly p)) = algebraMap ℚ[X] K p := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | monomial n q =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp only [map_mul, map_pow]
      have hC : ofPoly (Polynomial.C q) =
          algebraMap F (FreeAlgebra F (Fin 1)) (e₀.symm q) := by
        change ofPoly (algebraMap ℚ ℚ[X] q) = _
        rw [AlgHom.commutes]
        rfl
      have hX : ofPoly Polynomial.X = FreeAlgebra.ι F (0 : Fin 1) := by simp [ofPoly]
      have hq : algebraMap K K ((e₀.symm q : F) : K) = RatFunc.C q := by
        let j : ℚ →+* K := F.subtype.comp e₀.symm.toRingHom
        exact RingHom.congr_fun (Subsingleton.elim j (RatFunc.C : ℚ →+* K)) q
      have hC_K : algebraMap ℚ[X] K (Polynomial.C q) = RatFunc.C q := RatFunc.algebraMap_C q
      have hX_K : algebraMap ℚ[X] K Polynomial.X = RatFunc.X := RatFunc.algebraMap_X
      rw [hC, hX, hC_K, hX_K]
      change ev (freeAlgebraSubfieldMap K (Fin 1)
            (algebraMap F (FreeAlgebra F (Fin 1)) (e₀.symm q))) *
          (ev (freeAlgebraSubfieldMap K (Fin 1) (FreeAlgebra.ι F (0 : Fin 1)))) ^ n = _
      rw [AlgHom.commutes, freeAlgebraSubfieldMap_ι]
      have hF : algebraMap F (FreeAlgebra K (Fin 1)) (e₀.symm q) =
          algebraMap K (FreeAlgebra K (Fin 1)) ((e₀.symm q : F) : K) := rfl
      rw [hF, AlgHom.commutes, hq]
      simp [ev]
  have hzero : algebraMap ℚ[X] K (toPoly f) = 0 := by
    rw [← heval_of (toPoly f), hof_to f]
    rw [TwoSidedIdeal.mem_ker] at hfI
    exact hfI
  have hp0 : toPoly f = 0 := by
    by_contra hpne
    exact RatFunc.transcendental_X (K := ℚ)
      ⟨toPoly f, hpne, (RatFunc.aeval_X_left_eq_algebraMap (toPoly f)).trans hzero⟩
  rw [← hof_to f, hp0, map_zero]

/-- For every field `F`, the univariate free algebra `FreeAlgebra F (Fin 1)` does not satisfy
E-CSP over `F`. -/
theorem not_hasECSP_freeAlgebra_fin_one (F : Type v) [Field F] :
    ¬ HasECSP F (FreeAlgebra F (Fin 1)) := by
  intro hECSP
  obtain ⟨a, ha0, haI⟩ := hasECSP_iff.mp hECSP
  let Ktilde := RatFunc F
  let θ := freeAlgebraTensorEquiv F Ktilde (Fin 1)
  let ev : FreeAlgebra Ktilde (Fin 1) →ₐ[Ktilde] Ktilde :=
    FreeAlgebra.lift Ktilde (fun _ ↦ RatFunc.X)
  let ψ : FreeAlgebra F (Fin 1) ⊗[F] Ktilde →ₐ[F] Ktilde :=
    (ev.restrictScalars F).comp θ.toAlgHom
  let I : TwoSidedIdeal (FreeAlgebra F (Fin 1) ⊗[F] Ktilde) := TwoSidedIdeal.ker ψ.toRingHom
  let z0 : FreeAlgebra Ktilde (Fin 1) :=
    FreeAlgebra.ι Ktilde 0 - algebraMap Ktilde _ RatFunc.X
  have hz0 : z0 ≠ 0 := sub_ne_zero.mpr (FreeAlgebra.ι_ne_algebraMap 0 RatFunc.X)
  let z : FreeAlgebra F (Fin 1) ⊗[F] Ktilde := θ.symm z0
  have hzI : z ∈ I := by
    rw [TwoSidedIdeal.mem_ker]
    change ψ z = 0
    simp [ψ, z, z0, ev, θ]
  have hz_ne : z ≠ 0 := fun h ↦ hz0 (by simpa [z] using congrArg θ h)
  obtain ⟨i, hi⟩ := haI Ktilde I (ne_bot_of_mem_ne_zero'' hzI hz_ne)
  rw [TwoSidedIdeal.mem_ker] at hi
  change ψ ((a i) ⊗ₜ[F] (1 : Ktilde)) = 0 at hi
  let e : FreeAlgebra F (Fin 1) ≃ₐ[F] F[X] :=
    AlgEquiv.ofAlgHom (FreeAlgebra.lift F fun _ ↦ Polynomial.X)
      (Polynomial.aeval (FreeAlgebra.ι F 0)) (Polynomial.algHom_ext (by simp))
      (FreeAlgebra.hom_ext (funext fun x ↦ by simp [Subsingleton.elim x 0]))
  let liftF : F[X] →ₐ[F] Ktilde :=
    ((ev.restrictScalars F).comp (FreeAlgebra.lift F (FreeAlgebra.ι Ktilde))).comp e.symm.toAlgHom
  have hlift : liftF = Polynomial.aeval (RatFunc.X : Ktilde) :=
    Polynomial.algHom_ext (by simp [liftF, e, ev])
  have hzero : Polynomial.aeval (RatFunc.X : Ktilde) (e (a i)) = 0 := by
    rw [← hlift]
    change ev (FreeAlgebra.lift F (FreeAlgebra.ι Ktilde) (e.symm (e (a i)))) = 0
    rw [e.symm_apply_apply]
    simpa [ψ, θ] using hi
  have hp0 : e (a i) = 0 := by
    by_contra hpne
    exact RatFunc.transcendental_X (K := F) ⟨e (a i), hpne, hzero⟩
  exact ha0 i (e.injective (by simpa using hp0))

end FinOneCounterexample

/-! ### 3. Theorem 2(a): Sharp Repairs for `n = 0` and `2 ≤ n` -/

section Theorem2a

private lemma hasECSP_self (F : Type v) [Field F] : HasECSP F F := by
  refine hasECSP_iff.mpr ⟨fun _ ↦ (1 : F), fun _ ↦ one_ne_zero, fun Ktilde _ _ I hI ↦ ⟨0, ?_⟩⟩
  obtain ⟨z, hzI, hz0⟩ := exists_ne_zero_mem_of_ne_bot'' hI
  let φ : F ⊗[F] Ktilde ≃ₐ[F] Ktilde := Algebra.TensorProduct.lid F Ktilde
  have hφz : φ z ≠ 0 := fun h ↦ hz0 (φ.injective (by simpa using h))
  have hmul : φ.symm (φ z)⁻¹ * z = (1 : F) ⊗ₜ[F] (1 : Ktilde) := by
    apply φ.injective
    simp [φ, inv_mul_cancel₀ hφz]
  exact hmul ▸ I.mul_mem_left (φ.symm (φ z)⁻¹) z hzI

/-- Over any field `F` and empty alphabet `ι`, `FreeAlgebra F ι` satisfies E-CSP over `F`. -/
theorem hasECSP_freeAlgebra_of_isEmpty (F : Type v) [Field F] (ι : Type u) [IsEmpty ι] :
    HasECSP F (FreeAlgebra F ι) := by
  let e : FreeAlgebra F ι ≃ₐ[F] F := AlgEquiv.ofAlgHom (FreeAlgebra.lift F isEmptyElim)
    (Algebra.ofId F (FreeAlgebra F ι)) (AlgHom.ext fun _ ↦ by simp)
    (FreeAlgebra.hom_ext (funext fun i ↦ isEmptyElim i))
  exact HasECSP.of_algEquiv e.symm (hasECSP_self F)

private lemma module_transport_props' {R S M : Type*} [Ring R] [Ring S] [AddCommGroup M]
    [Module S M] [IsSimpleModule S M] (hAnn : Module.annihilator S M = ⊥) (e : R ≃+* S) :
    let _ : Module R M := Module.compHom M e.toRingHom
    IsSimpleModule R M ∧ Module.annihilator R M = ⊥ := by
  let _ : Module R M := Module.compHom M e.toRingHom
  let lId : M →ₛₗ[e.toRingHom] M := { AddMonoidHom.id M with map_smul' := fun _ _ ↦ rfl }
  have : RingHomSurjective e.toRingHom := ⟨e.surjective⟩
  refine ⟨(lId.isSimpleModule_iff_of_bijective Function.bijective_id).mpr ‹_›, eq_bot_iff.mpr ?_⟩
  intro x hx
  rw [Ideal.mem_bot]
  apply e.injective
  simpa [hAnn] using show e x ∈ Module.annihilator S M from
    Module.mem_annihilator.mpr fun m ↦ (Module.mem_annihilator.mp hx) m

/-- Over any field `F` and countable nontrivial alphabet `ι`, `FreeAlgebra F ι` satisfies E-CSP
over `F`. -/
theorem hasECSP_freeAlgebra_of_countable_nontrivial (F : Type v) [Field F] (ι : Type u)
    [Countable ι] [Nontrivial ι] : HasECSP F (FreeAlgebra F ι) := by
  obtain ⟨Ktilde, _, _, _, htr⟩ := IsAlgClosed.exists_trdeg_eq F (Cardinal.aleph 1)
  have : FaithfulSMul F Ktilde :=
    (faithfulSMul_iff_algebraMap_injective F Ktilde).mpr (algebraMap F Ktilde).injective
  have hcard : Cardinal.aleph0 < #Ktilde := by
    rw [IsAlgClosed.cardinalMk_eq_max (R := F) (K := Ktilde), htr]
    have hlt : Cardinal.aleph 0 < Cardinal.aleph 1 := Cardinal.aleph_lt_aleph.mpr zero_lt_one
    rw [Cardinal.aleph_zero] at hlt
    exact lt_of_lt_of_le hlt (le_trans (le_max_right _ _) (le_max_left _ _))
  have : Uncountable Ktilde := Cardinal.aleph0_lt_mk_iff.mp hcard
  obtain ⟨M, instG, instM, hsimple, hAnn⟩ :=
    FreeAlgebra.exists_isSimpleModule_annihilator_bot (K := Ktilde) (ι := ι)
  let _ : Module Ktilde M := Module.compHom M (algebraMap Ktilde (FreeAlgebra Ktilde ι))
  have _ : IsScalarTower Ktilde (FreeAlgebra Ktilde ι) M :=
    ⟨fun c x m ↦ by
      change (algebraMap Ktilde (FreeAlgebra Ktilde ι) c * x) • m =
        (algebraMap Ktilde (FreeAlgebra Ktilde ι) c) • (x • m)
      rw [mul_smul]⟩
  have hRankK : Module.rank Ktilde (FreeAlgebra Ktilde ι) ≤ Cardinal.aleph0 :=
    FreeAlgebra.rank_le_aleph0_of_countable
  let e : FreeAlgebra F ι ⊗[F] Ktilde ≃ₐ[F] FreeAlgebra Ktilde ι :=
    freeAlgebraTensorEquiv F Ktilde ι
  let _ : Module (FreeAlgebra F ι ⊗[F] Ktilde) M := Module.compHom M e.toRingHom
  obtain ⟨_, hAnnT⟩ := module_transport_props' hAnn e.toRingEquiv
  let _ : Algebra Ktilde (FreeAlgebra F ι ⊗[F] Ktilde) := Algebra.TensorProduct.rightAlgebra
  have hScalarT : HasScalarEnd Ktilde (FreeAlgebra F ι ⊗[F] Ktilde) M := by
    rw [hasScalarEnd_iff]
    intro f
    let f' : Module.End (FreeAlgebra Ktilde ι) M :=
      { toFun := f
        map_add' := f.map_add
        map_smul' := fun X m ↦ by
          have h1 := f.map_smul (e.symm X) m
          change f (e (e.symm X) • m) = e (e.symm X) • f m at h1
          simpa using h1 }
    obtain ⟨c, hc⟩ := IsSimpleModule.exists_smul_eq_of_rank_le_aleph0 hRankK f'
    refine ⟨c, fun m ↦ ?_⟩
    have hcm : f m = c • m := by simpa [f'] using congrArg (fun g : Module.End _ M ↦ g m) hc
    rw [hcm]
    change algebraMap Ktilde (FreeAlgebra Ktilde ι) c • m =
      e (algebraMap Ktilde (FreeAlgebra F ι ⊗[F] Ktilde) c) • m
    have he : e (algebraMap Ktilde (FreeAlgebra F ι ⊗[F] Ktilde) c) =
        algebraMap Ktilde (FreeAlgebra Ktilde ι) c := by
      change e ((1 : FreeAlgebra F ι) ⊗ₜ[F] c) = _
      simp [e]
    rw [he]
  have hRankF : Module.rank F (FreeAlgebra F ι) ≤ Cardinal.aleph0 :=
    FreeAlgebra.rank_le_aleph0_of_countable
  exact theorem_1_b hRankF Ktilde M hAnnT hScalarT

/-- Sharp Theorem 2(a) (E-CSP form): for any field `K` and `n ≠ 1`, the free algebra
`FreeAlgebra (⊥ : Subfield K) (Fin n)` satisfies E-CSP over `(⊥ : Subfield K)`. -/
theorem theorem_2_a_ecsp (K : Type v) [Field K] {n : ℕ} (hn : n ≠ 1) :
    HasECSP (⊥ : Subfield K) (FreeAlgebra (⊥ : Subfield K) (Fin n)) := by
  rcases n with _ | _ | k
  · exact hasECSP_freeAlgebra_of_isEmpty (⊥ : Subfield K) (Fin 0)
  · exact absurd rfl hn
  · have : Nontrivial (Fin (k + 2)) := ⟨⟨0, 1, Fin.ext_iff.not.mpr (by simp)⟩⟩
    exact hasECSP_freeAlgebra_of_countable_nontrivial (⊥ : Subfield K) (Fin (k + 2))

private lemma separates_subfield_of_hasECSP (K : Type v) [Field K] (ι : Type u)
    (hECSP : HasECSP (⊥ : Subfield K) (FreeAlgebra (⊥ : Subfield K) ι))
    (I : TwoSidedIdeal (FreeAlgebra K ι)) (hI : I ≠ ⊥) :
    ∃ f : FreeAlgebra (⊥ : Subfield K) ι,
      f ≠ 0 ∧ freeAlgebraSubfieldMap K ι f ∈ I := by
  let F := (⊥ : Subfield K)
  obtain ⟨a, ha0, haI⟩ := hasECSP_iff.mp hECSP
  have ha : IsESeparating F (FreeAlgebra F ι) a := isESeparating_iff.mpr ⟨ha0, haI⟩
  let e := freeAlgebraTensorEquiv F K ι
  let J : TwoSidedIdeal (FreeAlgebra F ι ⊗[F] K) := I.comap e.toRingHom
  obtain ⟨z, hzI, hz0⟩ := exists_ne_zero_mem_of_ne_bot'' hI
  have hJ : J ≠ ⊥ := ne_bot_of_mem_ne_zero'' (x := e.symm z)
    (by simpa [J, TwoSidedIdeal.mem_comap] using hzI)
    fun h ↦ hz0 (by simpa using congrArg e h)
  obtain ⟨i, hi⟩ := ha.forall_universe K J hJ
  rw [TwoSidedIdeal.mem_comap] at hi
  change e ((a i) ⊗ₜ[F] (1 : K)) ∈ I at hi
  rw [freeAlgebraTensorEquiv_tmul_one] at hi
  exact ⟨a i, ha0 i, hi⟩

/-- **Theorem 2(a)** (`n ≠ 1`): for every field `K`, every `n ≠ 1`, and every nonzero two-sided
ideal `I` of `FreeAlgebra K (Fin n)`, `I` contains a nonzero element of
`FreeAlgebra (⊥ : Subfield K) (Fin n)`. -/
theorem theorem_2_a (K : Type v) [Field K] {n : ℕ} (hn : n ≠ 1)
    (I : TwoSidedIdeal (FreeAlgebra K (Fin n))) (hI : I ≠ ⊥) :
    ∃ f : FreeAlgebra (⊥ : Subfield K) (Fin n),
      f ≠ 0 ∧ freeAlgebraSubfieldMap K (Fin n) f ∈ I :=
  separates_subfield_of_hasECSP K (Fin n) (theorem_2_a_ecsp K hn) I hI

private lemma isESeparating_of_hasECSP_of_surjective {F : Type v} [Field F] {A : Type u} [Ring A]
    [Algebra F A] (hA : HasECSP F A) (e : ℕ → {x : A // x ≠ 0}) (he : Function.Surjective e) :
    IsESeparating F A (fun i ↦ (e i).1) := by
  obtain ⟨a, ha0, haI⟩ := hasECSP_iff.mp hA
  refine isESeparating_iff.mpr ⟨fun i ↦ (e i).2, fun Ktilde _ _ I hI ↦ ?_⟩
  obtain ⟨j, hj⟩ := haI Ktilde I hI
  obtain ⟨i, hi⟩ := he ⟨a j, ha0 j⟩
  exact ⟨i, by rwa [show (e i).1 = a j from congrArg Subtype.val hi]⟩

/-- Every enumeration of the nonzero elements of `FreeAlgebra (⊥ : Subfield K) (Fin n)` is
E-separating over `(⊥ : Subfield K)` whenever `n ≠ 1`. -/
theorem theorem_2_a_line95 (K : Type v) [Field K] {n : ℕ} (hn : n ≠ 1)
    (e : ℕ → {f : FreeAlgebra (⊥ : Subfield K) (Fin n) // f ≠ 0})
    (he : Function.Surjective e) :
    IsESeparating (⊥ : Subfield K) (FreeAlgebra (⊥ : Subfield K) (Fin n)) (fun i ↦ (e i).1) :=
  isESeparating_of_hasECSP_of_surjective (theorem_2_a_ecsp K hn) e he

end Theorem2a

/-! ### 4. Theorem 2(b): Countably Many Generators and Filtration -/

section Theorem2b

/-- **Theorem 2(b)** (E-CSP form): for any field `K`, `FreeAlgebra (⊥ : Subfield K) ℕ`
satisfies E-CSP over `(⊥ : Subfield K)`. -/
theorem theorem_2_b_ecsp (K : Type v) [Field K] :
    HasECSP (⊥ : Subfield K) (FreeAlgebra (⊥ : Subfield K) ℕ) :=
  hasECSP_freeAlgebra_of_countable_nontrivial (⊥ : Subfield K) ℕ

/-- **Theorem 2(b)**: for every field `K` and nonzero two-sided ideal `I` of `FreeAlgebra K ℕ`,
`I` contains a nonzero element of `FreeAlgebra (⊥ : Subfield K) ℕ`. -/
theorem theorem_2_b (K : Type v) [Field K]
    (I : TwoSidedIdeal (FreeAlgebra K ℕ)) (hI : I ≠ ⊥) :
    ∃ f : FreeAlgebra (⊥ : Subfield K) ℕ,
      f ≠ 0 ∧ freeAlgebraSubfieldMap K ℕ f ∈ I :=
  separates_subfield_of_hasECSP K ℕ (theorem_2_b_ecsp K) I hI

private noncomputable def freeAlgebraFinEmb (R : Type*) [CommSemiring R] (n : ℕ) :
    FreeAlgebra R (Fin n) →ₐ[R] FreeAlgebra R ℕ :=
  FreeAlgebra.lift R (fun i ↦ FreeAlgebra.ι R i.1)

private noncomputable def freeAlgebraFinRetract (R : Type*) [CommSemiring R] (n : ℕ) :
    FreeAlgebra R ℕ →ₐ[R] FreeAlgebra R (Fin n) :=
  FreeAlgebra.lift R (fun k ↦ if h : k < n then FreeAlgebra.ι R ⟨k, h⟩ else 0)

private lemma freeAlgebraFinEmb_injective (R : Type*) [CommSemiring R] (n : ℕ) :
    Function.Injective (freeAlgebraFinEmb R n) := by
  have hcomp : (freeAlgebraFinRetract R n).comp (freeAlgebraFinEmb R n) =
      AlgHom.id R (FreeAlgebra R (Fin n)) := by
    apply FreeAlgebra.hom_ext
    ext i
    simp [freeAlgebraFinRetract, freeAlgebraFinEmb, i.isLt]
  exact Function.HasLeftInverse.injective ⟨freeAlgebraFinRetract R n, AlgHom.congr_fun hcomp⟩

private lemma freeAlgebraFinEmb_exhaustive (R : Type*) [CommSemiring R] (z : FreeAlgebra R ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, z ∈ (freeAlgebraFinEmb R n).range := by
  induction z with
  | grade0 r =>
    exact ⟨0, fun n _ ↦ ⟨algebraMap R _ r, AlgHom.commutes _ r⟩⟩
  | grade1 k =>
    exact ⟨k + 1, fun n hn ↦ ⟨FreeAlgebra.ι R ⟨k, hn⟩, by simp [freeAlgebraFinEmb]⟩⟩
  | mul a b ha hb =>
    obtain ⟨Na, ha⟩ := ha
    obtain ⟨Nb, hb⟩ := hb
    refine ⟨max Na Nb, fun n hn ↦ ?_⟩
    exact (freeAlgebraFinEmb R n).range.mul_mem
      (ha n (le_trans (le_max_left _ _) hn)) (hb n (le_trans (le_max_right _ _) hn))
  | add a b ha hb =>
    obtain ⟨Na, ha⟩ := ha
    obtain ⟨Nb, hb⟩ := hb
    refine ⟨max Na Nb, fun n hn ↦ ?_⟩
    exact (freeAlgebraFinEmb R n).range.add_mem
      (ha n (le_trans (le_max_left _ _) hn)) (hb n (le_trans (le_max_right _ _) hn))

/-- Explicit filtration proof of Theorem 2(b): every nonzero two-sided ideal `I` of
`FreeAlgebra K ℕ` meets the finite-alphabet subalgebra `FreeAlgebra K (Fin n)` for all
sufficiently large `n ≥ 2`, and applying `theorem_2_a` yields a nonzero element of
`FreeAlgebra (⊥ : Subfield K) ℕ` inside `I`. -/
theorem theorem_2_b_via_filtration (K : Type v) [Field K]
    (I : TwoSidedIdeal (FreeAlgebra K ℕ)) (hI : I ≠ ⊥) :
    (∃ N : ℕ, 2 ≤ N ∧ ∀ n ≥ N,
      I.comap (FreeAlgebra.lift K (fun i : Fin n ↦ FreeAlgebra.ι K i.1)).toRingHom ≠ ⊥) ∧
    (∃ f : FreeAlgebra (⊥ : Subfield K) ℕ,
      f ≠ 0 ∧ freeAlgebraSubfieldMap K ℕ f ∈ I) := by
  obtain ⟨z, hzI, hz0⟩ := exists_ne_zero_mem_of_ne_bot'' hI
  obtain ⟨N₀, hN₀⟩ := freeAlgebraFinEmb_exhaustive K z
  let N := max N₀ 2
  have hN2 : 2 ≤ N := le_max_right _ _
  have hfilt : ∀ n ≥ N,
      I.comap (FreeAlgebra.lift K (fun i : Fin n ↦ FreeAlgebra.ι K i.1)).toRingHom ≠ ⊥ := by
    intro n hn
    obtain ⟨y, hy⟩ := hN₀ n (le_trans (le_max_left _ _) hn)
    have hy' : freeAlgebraFinEmb K n y = z := hy
    have hy0 : y ≠ 0 := fun h ↦ hz0 (by rw [← hy', h, map_zero])
    exact ne_bot_of_mem_ne_zero'' (x := y) (by
      rw [TwoSidedIdeal.mem_comap]
      change freeAlgebraFinEmb K n y ∈ I
      rwa [hy']) hy0
  refine ⟨⟨N, hN2, hfilt⟩, ?_⟩
  have hNne1 : N ≠ 1 := by omega
  obtain ⟨g, hg0, hgI⟩ := theorem_2_a K hNne1 _ (hfilt N le_rfl)
  let F := (⊥ : Subfield K)
  let embF := freeAlgebraFinEmb F N
  have hcomm : ∀ x : FreeAlgebra F (Fin N),
      freeAlgebraSubfieldMap K ℕ (embF x) =
        FreeAlgebra.lift K (fun i : Fin N ↦ FreeAlgebra.ι K i.1)
          (freeAlgebraSubfieldMap K (Fin N) x) := by
    have hEq : (freeAlgebraSubfieldMap K ℕ).comp embF =
        ((FreeAlgebra.lift K (fun i : Fin N ↦ FreeAlgebra.ι K i.1)).restrictScalars F).comp
          (freeAlgebraSubfieldMap K (Fin N)) := by
      apply FreeAlgebra.hom_ext
      ext i
      dsimp only [F, embF, freeAlgebraFinEmb]
      simp
    exact fun x ↦ AlgHom.congr_fun hEq x
  refine ⟨embF g, fun h ↦ hg0 (freeAlgebraFinEmb_injective F N (by simpa using h)), ?_⟩
  rw [hcomm g]
  rw [TwoSidedIdeal.mem_comap] at hgI
  exact hgI

/-- Every enumeration of the nonzero elements of `FreeAlgebra (⊥ : Subfield K) ℕ` is
E-separating over `(⊥ : Subfield K)`. -/
theorem theorem_2_b_line95 (K : Type v) [Field K]
    (e : ℕ → {f : FreeAlgebra (⊥ : Subfield K) ℕ // f ≠ 0})
    (he : Function.Surjective e) :
    IsESeparating (⊥ : Subfield K) (FreeAlgebra (⊥ : Subfield K) ℕ) (fun i ↦ (e i).1) :=
  isESeparating_of_hasECSP_of_surjective (theorem_2_b_ecsp K) e he

end Theorem2b

/-! ### 5. Corollary 1: Dichotomy for Two-Generator Algebras -/

section Corollary1

/-- Existence of an E-stabilizing (and hence stabilizing) sequence in
`FreeAlgebra (⊥ : Subfield K) (Fin 2)`. -/
theorem exists_stabilizing_freeAlgebra_fin_two (K : Type v) [Field K] :
    ∃ f : ℕ → FreeAlgebra (⊥ : Subfield K) (Fin 2),
      IsEStabilizing (⊥ : Subfield K) (FreeAlgebra (⊥ : Subfield K) (Fin 2)) f ∧
        IsStabilizing (FreeAlgebra (⊥ : Subfield K) (Fin 2)) f := by
  have hEStab : EStabilizes (⊥ : Subfield K) (FreeAlgebra (⊥ : Subfield K) (Fin 2)) :=
    hasECSP_iff_eStabilizes_of_isDomain.mp (theorem_2_a_ecsp K (n := 2) (by decide))
  obtain ⟨f, hf⟩ := eStabilizes_def.mp hEStab
  exact ⟨f, hf, hf.isStabilizing⟩

/-- **Corollary 1**: given a stabilizing sequence `f : ℕ → FreeAlgebra (⊥ : Subfield K) (Fin 2)`
and elements `a, b` of any `K`-algebra `A`, either `φ (freeAlgebraSubfieldMap K (Fin 2) (f i)) = 0`
for all sufficiently large `i`, or `φ := FreeAlgebra.lift K ![a, b]` is injective. -/
theorem corollary_1 (K : Type v) [Field K]
    (f : ℕ → FreeAlgebra (⊥ : Subfield K) (Fin 2))
    (hf : IsStabilizing (FreeAlgebra (⊥ : Subfield K) (Fin 2)) f)
    (A : Type u) [Ring A] [Algebra K A] (a b : A) :
    (∃ N : ℕ, ∀ i ≥ N,
      FreeAlgebra.lift K ![a, b] (freeAlgebraSubfieldMap K (Fin 2) (f i)) = 0) ∨
    Function.Injective (FreeAlgebra.lift K ![a, b] : FreeAlgebra K (Fin 2) →ₐ[K] A) := by
  by_cases hinj : Function.Injective (FreeAlgebra.lift K ![a, b] : FreeAlgebra K (Fin 2) →ₐ[K] A)
  · exact Or.inr hinj
  · left
    let φ : FreeAlgebra K (Fin 2) →ₐ[K] A := FreeAlgebra.lift K ![a, b]
    let I : TwoSidedIdeal (FreeAlgebra K (Fin 2)) := TwoSidedIdeal.ker φ.toRingHom
    have hI : I ≠ ⊥ := by
      have hex : ∃ x y : FreeAlgebra K (Fin 2), φ x = φ y ∧ x ≠ y := by
        by_contra! h
        exact hinj h
      obtain ⟨x, y, hxy, hne⟩ := hex
      exact ne_bot_of_mem_ne_zero''
        (by rw [TwoSidedIdeal.mem_ker]; change φ (x - y) = 0; simp [hxy])
        (sub_ne_zero.mpr hne)
    obtain ⟨g, hg0, hgI⟩ := theorem_2_a K (n := 2) (by decide) I hI
    let J : TwoSidedIdeal (FreeAlgebra (⊥ : Subfield K) (Fin 2)) :=
      I.comap (freeAlgebraSubfieldMap K (Fin 2)).toRingHom
    have hJ : J ≠ ⊥ := ne_bot_of_mem_ne_zero''
      (by rw [TwoSidedIdeal.mem_comap]; exact hgI) hg0
    obtain ⟨N, hN⟩ := hf.eventually_mem J hJ
    refine ⟨N, fun i hi ↦ ?_⟩
    have hfi : freeAlgebraSubfieldMap K (Fin 2) (f i) ∈ I := by
      simpa [J, TwoSidedIdeal.mem_comap] using hN i hi
    rw [TwoSidedIdeal.mem_ker] at hfi
    exact hfi

/-- Existential form of Corollary 1: for every field `K`, there exists a stabilizing sequence
`f : ℕ → FreeAlgebra (⊥ : Subfield K) (Fin 2)` satisfying the dichotomy for every `K`-algebra
`A` and pair `a, b : A`. -/
theorem corollary_1_existential (K : Type v) [Field K] :
    ∃ f : ℕ → FreeAlgebra (⊥ : Subfield K) (Fin 2),
      IsStabilizing (FreeAlgebra (⊥ : Subfield K) (Fin 2)) f ∧
        ∀ (A : Type u) [Ring A] [Algebra K A] (a b : A),
          (∃ N : ℕ, ∀ i ≥ N,
            FreeAlgebra.lift K ![a, b] (freeAlgebraSubfieldMap K (Fin 2) (f i)) = 0) ∨
          Function.Injective
            (FreeAlgebra.lift K ![a, b] : FreeAlgebra K (Fin 2) →ₐ[K] A) := by
  obtain ⟨f, _, hf⟩ := exists_stabilizing_freeAlgebra_fin_two K
  exact ⟨f, hf, fun A _ _ a b ↦ corollary_1 K f hf A a b⟩

/-- Non-vacuity witness for `corollary_1`, realizing both mutually exclusive branches of the
dichotomy on `ℚ` at `(1, 1)` and on `FreeAlgebra ℚ (Fin 2)` at `(ι 0, ι 1)`. -/
theorem non_vacuity_corollary_1 :
    ∃ f : ℕ → FreeAlgebra (⊥ : Subfield ℚ) (Fin 2),
      IsStabilizing (FreeAlgebra (⊥ : Subfield ℚ) (Fin 2)) f ∧
        ((∃ N : ℕ, ∀ i ≥ N,
            FreeAlgebra.lift ℚ ![(1 : ℚ), 1] (freeAlgebraSubfieldMap ℚ (Fin 2) (f i)) = 0) ∧
          ¬ Function.Injective
            (FreeAlgebra.lift ℚ ![(1 : ℚ), 1] : FreeAlgebra ℚ (Fin 2) →ₐ[ℚ] ℚ)) ∧
        (Function.Injective
            (FreeAlgebra.lift ℚ ![FreeAlgebra.ι ℚ (0 : Fin 2), FreeAlgebra.ι ℚ 1] :
              FreeAlgebra ℚ (Fin 2) →ₐ[ℚ] FreeAlgebra ℚ (Fin 2)) ∧
          ¬ ∃ N : ℕ, ∀ i ≥ N,
            FreeAlgebra.lift ℚ ![FreeAlgebra.ι ℚ (0 : Fin 2), FreeAlgebra.ι ℚ 1]
              (freeAlgebraSubfieldMap ℚ (Fin 2) (f i)) = 0) := by
  obtain ⟨f, _, hf⟩ := exists_stabilizing_freeAlgebra_fin_two ℚ
  let φ₁ : FreeAlgebra ℚ (Fin 2) →ₐ[ℚ] ℚ := FreeAlgebra.lift ℚ ![(1 : ℚ), 1]
  have hNotInj₁ : ¬ Function.Injective φ₁ := fun hinj ↦ by
    have h01 : φ₁ (FreeAlgebra.ι ℚ 0) = φ₁ (FreeAlgebra.ι ℚ 1) := by simp [φ₁]
    exact absurd (hinj h01) ((FreeAlgebra.ι_inj (R := ℚ) 0 1).not.mpr (by decide))
  have hBranch₁ := (corollary_1 ℚ f hf ℚ 1 1).resolve_right hNotInj₁
  let φ₂ : FreeAlgebra ℚ (Fin 2) →ₐ[ℚ] FreeAlgebra ℚ (Fin 2) :=
    FreeAlgebra.lift ℚ ![FreeAlgebra.ι ℚ (0 : Fin 2), FreeAlgebra.ι ℚ 1]
  have hφ₂_eq : φ₂ = AlgHom.id ℚ (FreeAlgebra ℚ (Fin 2)) := by
    apply FreeAlgebra.hom_ext
    ext i
    fin_cases i <;> simp [φ₂]
  have hInj₂ : Function.Injective φ₂ := by
    rw [hφ₂_eq]
    exact Function.injective_id
  have hNotZero₂ : ¬ ∃ N : ℕ, ∀ i ≥ N, φ₂ (freeAlgebraSubfieldMap ℚ (Fin 2) (f i)) = 0 := by
    rintro ⟨N, hN⟩
    have h0 := hN N le_rfl
    rw [hφ₂_eq, AlgHom.coe_id, id_eq] at h0
    have hfi : f N = 0 := freeAlgebraSubfieldMap_injective ℚ (Fin 2) (by simpa using h0)
    exact (isSeparating_def.mp hf.isSeparating).1 N hfi
  exact ⟨f, hf, ⟨hBranch₁, hNotInj₁⟩, ⟨hInj₂, hNotZero₂⟩⟩

end Corollary1

end Papers.arxiv_2510_25455
