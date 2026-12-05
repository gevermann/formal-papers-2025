module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ekaterina Nistiuk, Yulia Zaitseva, "Root
   monoids and active algebraic groups", arXiv:2510.16638, https://arxiv.org/abs/2510.16638.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Category.CommHopfAlgCat
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.RingTheory.Bialgebra.Equiv
public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.SemidirectProduct
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.AlgebraicallyClosed
public import TauCeti.Algebra.AlgebraicGroup.Torus.Basic

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Localization.Away.Basic
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Basic
import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Basic
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# Active Semidirect Products and Krull-Dimension Infrastructure

Canonical algebraic-group and Krull-dimension infrastructure for Section 5
(`Definition 5.1`, `Remark 5.2`, `Proposition 5.3`, `Theorem 5.5 / Theorem 1.2`, and
`Remark 5.6`) of Nistiuk and Zaitseva, *Root monoids and active algebraic groups*
(`arXiv:2510.16638`), built on `TauCeti.Algebra.AlgebraicGroup` and `Mathlib`
under standard Lean axioms.

## Main declarations

- **Krull dimensions of polynomial rings, tori, and surjective homs**:
  `ringKrullDim_mvPolynomial_field`, `ringKrullDim_mvPolynomial_fin`,
  `ringKrullDim_monoidAlgebra_free_fin`, `ringKrullDim_monoidAlgebra_free`,
  `injective_of_surjective_of_ringKrullDim_eq`.
- **Canonical Definition 5.1 and Remark 5.2**: `actionCoactAlgHom`, `actionMatrixCoeff`,
  `actionImageSubalgebra`, `actionWeightSubgroup`, `IsActiveSemidirectGroup`,
  `ringKrullDim_coordinateHopfAlgebra`, `ringKrullDim_actionImageSubalgebra_eq_finrank`,
  `remark_5_2_dim_le_of_splitTorus`, `remark_5_2_dim_le_of_isActiveSemidirectGroup`,
  `isActiveSemidirectGroup_iff_linearIndependent`.
-/

public section

open CategoryTheory Opposite
open scoped TensorProduct

namespace Papers.arxiv_2510_16638

section KrullDim

/-- The Krull dimension of a polynomial ring `MvPolynomial ι K` over a field `K` in finitely many
variables equals `Nat.card ι`. -/
theorem ringKrullDim_mvPolynomial_field {K : Type*} [Field K] (ι : Type*) [Finite ι] :
    ringKrullDim (MvPolynomial ι K) = (Nat.card ι : WithBot ℕ∞) := by
  have hint : (RingHom.id (MvPolynomial ι K)).IsIntegral := fun x =>
    ⟨Polynomial.X - Polynomial.C x, Polynomial.monic_X_sub_C x, by simp⟩
  exact TauCeti.ringKrullDim_eq_of_injective_of_isIntegral_mvPolynomial
    (k := K) (RingHom.id (MvPolynomial ι K)) Function.injective_id hint

/-- The Krull dimension of `MvPolynomial (Fin k) K` over a field `K` is `k`. -/
theorem ringKrullDim_mvPolynomial_fin (K : Type*) [Field K] (k : ℕ) :
    ringKrullDim (MvPolynomial (Fin k) K) = (k : WithBot ℕ∞) := by
  rw [ringKrullDim_mvPolynomial_field, Nat.card_fin]

private noncomputable def mvPolyToTorusAlgHom (K : Type*) [CommRing K] (r : ℕ) :
    MvPolynomial (Fin r) K →ₐ[K] MonoidAlgebra K (Multiplicative (Fin r →₀ ℤ)) :=
  MvPolynomial.aeval fun i : Fin r =>
    MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single i (1 : ℤ))) (1 : K)

private theorem mvPolyToTorusAlgHom_monomial (K : Type*) [CommRing K] (r : ℕ)
    (d : Fin r →₀ ℕ) (c : K) :
    mvPolyToTorusAlgHom K r (MvPolynomial.monomial d c) =
      MonoidAlgebra.single (Multiplicative.ofAdd (d.mapRange Int.ofNat rfl)) c := by
  classical
  rw [mvPolyToTorusAlgHom, MvPolynomial.aeval_monomial]
  have hprod :
      (d.prod fun i e =>
        (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single i (1 : ℤ))) (1 : K)) ^ e) =
      MonoidAlgebra.single (Multiplicative.ofAdd (d.mapRange Int.ofNat rfl)) (1 : K) := by
    rw [Finsupp.prod]
    have hpow : ∀ i : Fin r, ∀ e : ℕ,
        (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single i (1 : ℤ))) (1 : K)) ^ e =
        MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single i (e : ℤ))) (1 : K) := by
      intro i e
      induction e with
      | zero => simp [MonoidAlgebra.one_def]
      | succ e ih =>
        rw [pow_succ, ih, MonoidAlgebra.single_mul_single, one_mul, ← ofAdd_add,
          ← Finsupp.single_add]
        simp
    simp_rw [hpow]
    have hprod_single : ∀ s : Finset (Fin r),
        (∏ i ∈ s,
          MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single i (d i : ℤ))) (1 : K)) =
        MonoidAlgebra.single
          (Multiplicative.ofAdd (∑ i ∈ s, Finsupp.single i (d i : ℤ))) (1 : K) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [MonoidAlgebra.one_def]
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, ih, MonoidAlgebra.single_mul_single, one_mul, ← ofAdd_add,
          Finset.sum_insert ha]
    rw [hprod_single]
    congr 2
    ext j
    rw [Finsupp.mapRange_apply]
    change (Finsupp.applyAddHom j) (∑ i ∈ d.support, Finsupp.single i (d i : ℤ)) = _
    rw [map_sum]
    simp only [Finsupp.applyAddHom_apply]
    by_cases hj : j ∈ d.support
    · rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hbj; exact Finsupp.single_eq_of_ne hbj.symm
      · intro h; exact absurd hj h
    · rw [Finsupp.notMem_support_iff.mp hj]
      simp only [Int.ofNat_eq_natCast, Nat.cast_zero]
      exact Finset.sum_eq_zero fun b hb =>
        Finsupp.single_eq_of_ne fun h => hj (h.symm ▸ hb)
  rw [hprod, ← Algebra.smul_def, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

private theorem mvPolyToTorusAlgHom_injective (K : Type*) [CommRing K] (r : ℕ) :
    Function.Injective (mvPolyToTorusAlgHom K r) := by
  intro p q hpq
  have h0 : mvPolyToTorusAlgHom K r (p - q) = 0 := by rw [map_sub, hpq, sub_self]
  suffices h : p - q = 0 from sub_eq_zero.mp h
  ext d
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
  have hcoeff := congrArg (fun f : MonoidAlgebra K (Multiplicative (Fin r →₀ ℤ)) =>
      f.coeff (Multiplicative.ofAdd (d.mapRange Int.ofNat rfl))) h0
  rw [show p - q = ∑ e ∈ (p - q).support, MvPolynomial.monomial e ((p - q).coeff e) from
      (p - q).as_sum, map_sum] at hcoeff
  simp_rw [mvPolyToTorusAlgHom_monomial] at hcoeff
  rw [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_zero] at hcoeff
  change (Finsupp.applyAddHom (Multiplicative.ofAdd (d.mapRange Int.ofNat rfl)))
      (∑ e ∈ (p - q).support,
        (MonoidAlgebra.single (Multiplicative.ofAdd (e.mapRange Int.ofNat rfl))
          ((p - q).coeff e)).coeff) = 0 at hcoeff
  rw [map_sum] at hcoeff
  simp only [Finsupp.applyAddHom_apply] at hcoeff
  have hinj : ∀ e : Fin r →₀ ℕ,
      Multiplicative.ofAdd (e.mapRange Int.ofNat rfl) =
        Multiplicative.ofAdd (d.mapRange Int.ofNat rfl) ↔ e = d := by
    intro e
    constructor
    · intro h
      have h' := Multiplicative.ofAdd.injective h
      ext j
      have hj := DFunLike.congr_fun h' j
      simpa using hj
    · rintro rfl; rfl
  by_cases hd : d ∈ (p - q).support
  · rw [Finset.sum_eq_single d] at hcoeff
    · simpa [MonoidAlgebra.coeff_single, Finsupp.single_eq_same] using hcoeff
    · intro e _ hed
      rw [MonoidAlgebra.coeff_single]
      exact Finsupp.single_eq_of_ne fun h => hed ((hinj e).mp h.symm)
    · intro h; exact absurd hd h
  · exact MvPolynomial.notMem_support_iff.mp hd

private theorem isLocalization_away_monoidAlgebra_free_fin (K : Type*) [CommRing K] (r : ℕ) :
    let _ : Algebra (MvPolynomial (Fin r) K)
        (MonoidAlgebra K (Multiplicative (Fin r →₀ ℤ))) :=
      (mvPolyToTorusAlgHom K r).toRingHom.toAlgebra
    IsLocalization.Away (∏ i : Fin r, MvPolynomial.X i : MvPolynomial (Fin r) K)
      (MonoidAlgebra K (Multiplicative (Fin r →₀ ℤ))) := by
  classical
  let φ := mvPolyToTorusAlgHom K r
  let _ : Algebra (MvPolynomial (Fin r) K) (MonoidAlgebra K (Multiplicative (Fin r →₀ ℤ))) :=
    φ.toRingHom.toAlgebra
  let prodX : MvPolynomial (Fin r) K := ∏ i : Fin r, MvPolynomial.X i
  let ones : Fin r →₀ ℤ := ∑ i : Fin r, Finsupp.single i (1 : ℤ)
  have hφ_prodX : φ prodX = MonoidAlgebra.single (Multiplicative.ofAdd ones) (1 : K) := by
    simp only [prodX, map_prod]
    have hprod_single : ∀ s : Finset (Fin r),
        (∏ i ∈ s, φ (MvPolynomial.X i)) =
        MonoidAlgebra.single
          (Multiplicative.ofAdd (∑ i ∈ s, Finsupp.single i (1 : ℤ))) (1 : K) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [MonoidAlgebra.one_def]
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, ih, Finset.sum_insert ha]
        simp only [φ, mvPolyToTorusAlgHom, MvPolynomial.aeval_X, MonoidAlgebra.single_mul_single,
          mul_one, ← ofAdd_add]
    exact hprod_single Finset.univ
  have hunit : IsUnit (algebraMap (MvPolynomial (Fin r) K)
      (MonoidAlgebra K (Multiplicative (Fin r →₀ ℤ))) prodX) := by
    change IsUnit (φ prodX)
    rw [hφ_prodX]
    refine ⟨⟨MonoidAlgebra.single (Multiplicative.ofAdd ones) 1,
      MonoidAlgebra.single (Multiplicative.ofAdd (-ones)) 1, ?_, ?_⟩, rfl⟩
    · rw [MonoidAlgebra.single_mul_single, one_mul, ← ofAdd_add, add_neg_cancel]
      simp [MonoidAlgebra.one_def]
    · rw [MonoidAlgebra.single_mul_single, one_mul, ← ofAdd_add, neg_add_cancel]
      simp [MonoidAlgebra.one_def]
  refine IsLocalization.Away.mk prodX hunit ?_ ?_
  · intro x
    let n : ℕ := x.coeff.support.sup fun g => Finset.univ.sup fun i : Fin r =>
      (-(Multiplicative.toAdd g i)).toNat
    refine ⟨n, ?_⟩
    have hterm : ∀ g ∈ x.coeff.support, ∃ p : MvPolynomial (Fin r) K,
        φ p = MonoidAlgebra.single g (x.coeff g) * (φ prodX) ^ n := by
      intro g hg
      have hge : ∀ i : Fin r, 0 ≤ Multiplicative.toAdd g i + (n : ℤ) := by
        intro i
        have h1 : (-(Multiplicative.toAdd g i)).toNat ≤ n :=
          le_trans (Finset.le_sup (f := fun i : Fin r =>
            (-(Multiplicative.toAdd g i)).toNat) (Finset.mem_univ i))
            (Finset.le_sup (f := fun g => Finset.univ.sup fun i : Fin r =>
              (-(Multiplicative.toAdd g i)).toNat) hg)
        omega
      let d : Fin r →₀ ℕ :=
        Finsupp.equivFunOnFinite.symm fun i => (Multiplicative.toAdd g i + (n : ℤ)).toNat
      refine ⟨MvPolynomial.monomial d (x.coeff g), ?_⟩
      rw [mvPolyToTorusAlgHom_monomial, hφ_prodX]
      have hpow :
          (MonoidAlgebra.single (Multiplicative.ofAdd ones) (1 : K)) ^ n =
          MonoidAlgebra.single (Multiplicative.ofAdd ((n : ℤ) • ones)) (1 : K) := by
        induction n with
        | zero => simp [MonoidAlgebra.one_def]
        | succ m ih =>
          rw [pow_succ, ih, MonoidAlgebra.single_mul_single, one_mul, ← ofAdd_add]
          congr 2; push_cast; rw [add_smul, one_smul]
      rw [hpow, MonoidAlgebra.single_mul_single, mul_one]
      congr 1
      apply Multiplicative.toAdd.injective
      simp only [toAdd_mul, toAdd_ofAdd]
      ext i
      have hd : d i = (Multiplicative.toAdd g i + (n : ℤ)).toNat := by
        change (Finsupp.equivFunOnFinite d) i = _
        simp [d]
      simp only [Finsupp.mapRange_apply, hd, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      have hones : ones i = 1 := by
        change (Finsupp.applyAddHom i) (∑ j : Fin r, Finsupp.single j (1 : ℤ)) = 1
        rw [map_sum]
        simp only [Finsupp.applyAddHom_apply]
        rw [Finset.sum_eq_single i]
        · simp
        · intro b _ hbi; exact Finsupp.single_eq_of_ne hbi.symm
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hones, mul_one, Int.ofNat_eq_natCast, Int.toNat_of_nonneg (hge i)]
    choose p hp using hterm
    refine ⟨∑ g ∈ x.coeff.support.attach, p g.1 g.2, ?_⟩
    change x * (φ prodX) ^ n = φ (∑ g ∈ x.coeff.support.attach, p g.1 g.2)
    rw [map_sum]
    have hsum : (∑ g ∈ x.coeff.support.attach, φ (p g.1 g.2)) =
        (∑ g ∈ x.coeff.support, MonoidAlgebra.single g (x.coeff g)) * (φ prodX) ^ n := by
      rw [Finset.sum_mul, ← Finset.sum_attach x.coeff.support]
      exact Finset.sum_congr rfl fun g _ => hp g.1 g.2
    rw [hsum]
    congr 1
    exact (MonoidAlgebra.sum_coeff_single x).symm
  · intro a b hab
    refine ⟨0, ?_⟩
    have hab' : φ a = φ b := hab
    simp [mvPolyToTorusAlgHom_injective K r hab']

/-- The Krull dimension of the rank-`r` split torus coordinate ring
`MonoidAlgebra K (Multiplicative (Fin r →₀ ℤ))` over a field `K` is `r`. -/
theorem ringKrullDim_monoidAlgebra_free_fin (K : Type*) [Field K] (r : ℕ) :
    ringKrullDim (MonoidAlgebra K (Multiplicative (Fin r →₀ ℤ))) = (r : WithBot ℕ∞) := by
  let _ : Algebra (MvPolynomial (Fin r) K) (MonoidAlgebra K (Multiplicative (Fin r →₀ ℤ))) :=
    (mvPolyToTorusAlgHom K r).toRingHom.toAlgebra
  have hloc := isLocalization_away_monoidAlgebra_free_fin K r
  have hne : (∏ i : Fin r, MvPolynomial.X i : MvPolynomial (Fin r) K) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ => MvPolynomial.X_ne_zero i
  have hdim := TauCeti.ringKrullDim_localization_away (k := K) hne
    (MonoidAlgebra K (Multiplicative (Fin r →₀ ℤ)))
  rw [hdim, ringKrullDim_mvPolynomial_fin]

/-- The Krull dimension of `MonoidAlgebra K (Multiplicative M)` for a finite-rank free abelian
group `M` over a field `K` equals `Module.finrank ℤ M`. -/
theorem ringKrullDim_monoidAlgebra_free {K M : Type*} [Field K] [AddCommGroup M]
    [Module.Free ℤ M] [Module.Finite ℤ M] :
    ringKrullDim (MonoidAlgebra K (Multiplicative M)) = (Module.finrank ℤ M : WithBot ℕ∞) := by
  let b := Module.Free.chooseBasis ℤ M
  let _ : Fintype (Module.Free.ChooseBasisIndex ℤ M) := Fintype.ofFinite _
  let eIdx : Module.Free.ChooseBasisIndex ℤ M ≃ Fin (Module.finrank ℤ M) :=
    (Fintype.equivFin _).trans (finCongr (Module.finrank_eq_card_basis b).symm)
  let eM : M ≃+ (Fin (Module.finrank ℤ M) →₀ ℤ) :=
    b.repr.toAddEquiv.trans (Finsupp.domCongr eIdx)
  let eAlg : MonoidAlgebra K (Multiplicative M) ≃ₐ[K]
      MonoidAlgebra K (Multiplicative (Fin (Module.finrank ℤ M) →₀ ℤ)) :=
    MonoidAlgebra.domCongr K K eM.toMultiplicative
  rw [ringKrullDim_eq_of_ringEquiv eAlg.toRingEquiv, ringKrullDim_monoidAlgebra_free_fin]

/-- A surjective ring homomorphism between integral domains of the same finite Krull dimension
is injective. -/
theorem injective_of_surjective_of_ringKrullDim_eq {R S : Type*} [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] {f : R →+* S} (hsurj : Function.Surjective f) {d : ℕ}
    (hR : ringKrullDim R = (d : WithBot ℕ∞)) (hS : ringKrullDim S = (d : WithBot ℕ∞)) :
    Function.Injective f := by
  rw [RingHom.injective_iff_ker_eq_bot]
  by_contra hker
  have hcomap_strict : ∀ {p q : PrimeSpectrum S}, p < q →
      PrimeSpectrum.comap f p < PrimeSpectrum.comap f q := by
    intro p q hpq
    change Ideal.comap f p.asIdeal < Ideal.comap f q.asIdeal
    refine lt_of_le_of_ne (Ideal.comap_mono hpq.le) fun heq => hpq.ne ?_
    ext1
    have hmap := congrArg (Ideal.map f) heq
    rwa [Ideal.map_comap_of_surjective f hsurj, Ideal.map_comap_of_surjective f hsurj] at hmap
  have hlen : ∀ p : LTSeries (PrimeSpectrum S), p.length + 1 ≤ d := by
    intro p
    let pR : LTSeries (PrimeSpectrum R) :=
      { length := p.length
        toFun := fun i => PrimeSpectrum.comap f (p i)
        step := fun i => hcomap_strict (p.step i) }
    have hbot_lt : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) < pR.head := by
      change (⊥ : Ideal R) < Ideal.comap f (p.head).asIdeal
      refine lt_of_le_of_ne bot_le fun heq => hker ?_
      rw [eq_bot_iff, heq]
      intro x hx
      rw [Ideal.mem_comap, RingHom.mem_ker.mp hx]
      exact zero_mem _
    let qR : LTSeries (PrimeSpectrum R) := pR.cons ⟨⊥, Ideal.isPrime_bot⟩ hbot_lt
    have hle : ((qR.length : ℕ) : WithBot ℕ∞) ≤ ringKrullDim R :=
      le_iSup (fun s : LTSeries _ => (s.length : WithBot ℕ∞)) qR
    rw [hR, RelSeries.cons_length] at hle
    exact_mod_cast hle
  cases d with
  | zero =>
    have h0 := hlen (RelSeries.singleton _ ⟨⊥, Ideal.isPrime_bot⟩)
    omega
  | succ k =>
    have hleS : ringKrullDim S ≤ (k : WithBot ℕ∞) := by
      refine iSup_le fun p => ?_
      have hp : p.length ≤ k := by have := hlen p; omega
      exact_mod_cast hp
    rw [hS] at hleS
    have hcontra : k + 1 ≤ k := by exact_mod_cast hleS
    omega

end KrullDim

section ActiveSemidirectGroup

universe u

/-- The algebraic right coaction `U →ₐ[K] U ⊗[K] T` extracted from an internal group-object action
of `Spec T` on `Spec U`. -/
noncomputable def actionCoactAlgHom {K : Type u} [Field K]
    {U T : CommHopfAlgCat.{u} K}
    (act : TauCeti.GrpObj.Action (CommHopfAlgCat.grpObj T) (CommHopfAlgCat.grpObj U)) :
    U →ₐ[K] U ⊗[K] T :=
  (Algebra.TensorProduct.comm K T U).toAlgHom.comp act.hom.unop.hom

/-- Evaluation formula for `actionCoactAlgHom`. -/
theorem actionCoactAlgHom_apply {K : Type u} [Field K]
    {U T : CommHopfAlgCat.{u} K}
    (act : TauCeti.GrpObj.Action (CommHopfAlgCat.grpObj T) (CommHopfAlgCat.grpObj U)) (f : U) :
    actionCoactAlgHom act f = Algebra.TensorProduct.comm K T U (act.hom.unop.hom f) := by
  rfl

/-- The matrix coefficient `(φ ⊗ id)(actionCoactAlgHom act f) ∈ T` associated to a linear
functional `φ : Module.Dual K U` and an element `f : U`. -/
noncomputable def actionMatrixCoeff {K : Type u} [Field K]
    {U T : CommHopfAlgCat.{u} K}
    (act : TauCeti.GrpObj.Action (CommHopfAlgCat.grpObj T) (CommHopfAlgCat.grpObj U))
    (φ : Module.Dual K U) (f : U) : T :=
  TensorProduct.lid K T (φ.rTensor T (actionCoactAlgHom act f))

@[simp]
theorem actionMatrixCoeff_add_right {K : Type u} [Field K]
    {U T : CommHopfAlgCat.{u} K}
    (act : TauCeti.GrpObj.Action (CommHopfAlgCat.grpObj T) (CommHopfAlgCat.grpObj U))
    (φ : Module.Dual K U) (f g : U) :
    actionMatrixCoeff act φ (f + g) =
      actionMatrixCoeff act φ f + actionMatrixCoeff act φ g := by
  simp [actionMatrixCoeff]

@[simp]
theorem actionMatrixCoeff_smul_right {K : Type u} [Field K]
    {U T : CommHopfAlgCat.{u} K}
    (act : TauCeti.GrpObj.Action (CommHopfAlgCat.grpObj T) (CommHopfAlgCat.grpObj U))
    (φ : Module.Dual K U) (c : K) (f : U) :
    actionMatrixCoeff act φ (c • f) = c • actionMatrixCoeff act φ f := by
  simp [actionMatrixCoeff]

/-- The coordinate subalgebra `K[Im ψ] ≤ T` of the schematic image of the action homomorphism
`ψ : Spec T → Aut(Spec U)`, generated by all matrix coefficients `(φ ⊗ id)(actionCoactAlgHom act f)`
and their antipodes. -/
noncomputable def actionImageSubalgebra {K : Type u} [Field K]
    {U T : CommHopfAlgCat.{u} K}
    (act : TauCeti.GrpObj.Action (CommHopfAlgCat.grpObj T) (CommHopfAlgCat.grpObj U)) :
    Subalgebra K T :=
  Algebra.adjoin K
    ({t : T | ∃ (φ : Module.Dual K U) (f : U), t = actionMatrixCoeff act φ f} ∪
     {t : T | ∃ (φ : Module.Dual K U) (f : U),
       t = HopfAlgebra.antipode K (actionMatrixCoeff act φ f)})

/-- **Definition 5.1**: An internal semidirect product `G = U ⋊ T` (represented by an internal
group-object action `act : GrpObj.Action (grpObj T) (grpObj U)`) is *active* if
`dim T + dim Im(ψ) = dim G`. -/
def IsActiveSemidirectGroup {K : Type u} [Field K]
    {U T : CommHopfAlgCat.{u} K}
    (act : TauCeti.GrpObj.Action (CommHopfAlgCat.grpObj T) (CommHopfAlgCat.grpObj U)) : Prop :=
  ringKrullDim T + ringKrullDim (actionImageSubalgebra act) =
    ringKrullDim act.coordinateHopfAlgebra

/-- The Krull dimension of the coordinate Hopf algebra of a finite-type semidirect product
`U ⋊ T` over a field `K` is `ringKrullDim U + ringKrullDim T`. -/
theorem ringKrullDim_coordinateHopfAlgebra {K : Type u} [Field K]
    {U T : CommHopfAlgCat.{u} K} [Algebra.FiniteType K U] [Algebra.FiniteType K T]
    (act : TauCeti.GrpObj.Action (CommHopfAlgCat.grpObj T) (CommHopfAlgCat.grpObj U)) :
    ringKrullDim act.coordinateHopfAlgebra = ringKrullDim U + ringKrullDim T := by
  have : IsNoetherianRing U := Algebra.FiniteType.isNoetherianRing K U
  rw [ringKrullDim_eq_of_ringEquiv act.coordinateAlgEquiv.toRingEquiv,
    TauCeti.ringKrullDim_tensorProduct_of_isNoetherianRing_of_finiteType (k := K) U T]

private theorem lift_unop_hom {K : Type u} [Field K] {A B X : CommAlgCat.{u} K}
    (g : op X ⟶ op A) (n : op X ⟶ op B) :
    (CartesianMonoidalCategory.lift g n).unop.hom =
      Algebra.TensorProduct.productMap g.unop.hom n.unop.hom := by
  apply Algebra.TensorProduct.ext'
  intro a b
  have h1 := congrArg (fun f : op X ⟶ op A => f.unop.hom a)
    (CartesianMonoidalCategory.lift_fst g n)
  have h2 := congrArg (fun f : op X ⟶ op B => f.unop.hom b)
    (CartesianMonoidalCategory.lift_snd g n)
  have htmul : (a ⊗ₜ[K] b : A ⊗[K] B) =
      (Algebra.TensorProduct.includeLeft (R := K) (S := K) (A := A) (B := B) a) *
      (Algebra.TensorProduct.includeRight (R := K) (A := A) (B := B) b) := by
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  rw [Algebra.TensorProduct.productMap_apply_tmul, htmul, map_mul]
  exact congrArg₂ (· * ·) h1 h2

private theorem actionCoactAlgHom_counit {K : Type u} [Field K]
    {U T : CommHopfAlgCat.{u} K}
    (act : TauCeti.GrpObj.Action (CommHopfAlgCat.grpObj T) (CommHopfAlgCat.grpObj U)) :
    (Coalgebra.counit (R := K) (A := T)).lTensor U ∘ₗ (actionCoactAlgHom act).toLinearMap =
      (TensorProduct.mk K U K).flip 1 := by
  let _ : Group (CommHopfAlgCat.grpObj U ⟶ CommHopfAlgCat.grpObj T) :=
    CategoryTheory.Hom.group
  ext f
  have hone := congrArg (fun q : CommHopfAlgCat.grpObj U ⟶ CommHopfAlgCat.grpObj U =>
      q.unop.hom f) (act.one_act (CommHopfAlgCat.grpObj U) (𝟙 _))
  have h1 : (1 : CommHopfAlgCat.grpObj U ⟶ CommHopfAlgCat.grpObj T).unop.hom =
      (Algebra.ofId K U).comp (Bialgebra.counitAlgHom K T) := by
    ext t
    have hg := TauCeti.CommHopfAlgCat.grpObjPointsMulEquiv_apply T
      (CommHopfAlgCat.grpObj U) (1 : CommHopfAlgCat.grpObj U ⟶ CommHopfAlgCat.grpObj T)
    rw [map_one] at hg
    have hg' := congrArg (fun p => p.ofConv t) hg
    simpa [AlgHom.convOne_apply] using hg'.symm
  rw [unop_comp, CommAlgCat.hom_comp, AlgHom.comp_apply, lift_unop_hom, h1] at hone
  have hcomp :
      (TensorProduct.rid K U).toLinearMap ∘ₗ
        (Coalgebra.counit (R := K) (A := T)).lTensor U ∘ₗ
          (actionCoactAlgHom act).toLinearMap =
      (Algebra.TensorProduct.productMap
        ((Algebra.ofId K U).comp (Bialgebra.counitAlgHom K T))
        (AlgHom.id K U)).toLinearMap ∘ₗ act.hom.unop.hom.toLinearMap := by
    ext x
    change (TensorProduct.rid K U)
        ((Coalgebra.counit (R := K) (A := T)).lTensor U
          ((Algebra.TensorProduct.comm K T U) (act.hom.unop.hom x))) =
      Algebra.TensorProduct.productMap
        ((Algebra.ofId K U).comp (Bialgebra.counitAlgHom K T))
        (AlgHom.id K U) (act.hom.unop.hom x)
    induction act.hom.unop.hom x using TensorProduct.inductionOn with
    | tmul t u =>
      simp [Algebra.TensorProduct.productMap_apply_tmul, Algebra.smul_def, mul_comm]
    | add a b ha hb => simp [ha, hb]
  have hrid : (TensorProduct.rid K U)
      ((Coalgebra.counit (R := K) (A := T)).lTensor U (actionCoactAlgHom act f)) = f := by
    have hf := LinearMap.congr_fun hcomp f
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, AlgHom.toLinearMap_apply, unop_id,
      CommAlgCat.hom_id, AlgHom.id_apply] using hf.trans hone
  apply (TensorProduct.rid K U).injective
  simpa [LinearMap.comp_apply] using hrid

private theorem actionCoactAlgHom_coassoc {K : Type u} [Field K]
    {U T : CommHopfAlgCat.{u} K} [Coalgebra.IsCocomm K T]
    (act : TauCeti.GrpObj.Action (CommHopfAlgCat.grpObj T) (CommHopfAlgCat.grpObj U)) (f : U) :
    (TensorProduct.assoc K U T T)
        ((actionCoactAlgHom act).toLinearMap.rTensor T (actionCoactAlgHom act f)) =
      Coalgebra.comul.lTensor U (actionCoactAlgHom act f) := by
  let X : CommAlgCat.{u} K := CommAlgCat.of K (U ⊗[K] (T ⊗[K] T))
  let _ : Group (op X ⟶ CommHopfAlgCat.grpObj T) := CategoryTheory.Hom.group
  let pU : U →ₐ[K] X := Algebra.TensorProduct.includeLeft
  let pT₁ : T →ₐ[K] X :=
    Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeLeft
  let pT₂ : T →ₐ[K] X :=
    Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeRight
  let n : op X ⟶ CommHopfAlgCat.grpObj U := (CommAlgCat.ofHom pU).op
  let h : op X ⟶ CommHopfAlgCat.grpObj T := (CommAlgCat.ofHom pT₁).op
  let g : op X ⟶ CommHopfAlgCat.grpObj T := (CommAlgCat.ofHom pT₂).op
  have hmul_comm : g * h = h * g := by
    apply (TauCeti.CommHopfAlgCat.grpObjPointsMulEquiv T (op X)).injective
    rw [map_mul, map_mul]
    apply WithConv.ofConv_injective
    ext t
    rw [AlgHom.convMul_apply, AlgHom.convMul_apply]
    have hcocomm := LinearMap.congr_fun
      (Coalgebra.IsCocomm.comm_comp_comul (R := K) (A := T)) t
    conv_lhs => rw [← hcocomm]
    change (Algebra.TensorProduct.lift (WithConv.ofConv _) (WithConv.ofConv _) _)
        (TensorProduct.comm K T T (Coalgebra.comul (R := K) t)) = _
    induction Coalgebra.comul (R := K) t using TensorProduct.inductionOn with
    | tmul t₁ t₂ => simp [mul_comm]
    | add a b ha hb => simp [ha, hb]
  have hact0 : CartesianMonoidalCategory.lift (h * g) n ≫ act.hom =
      CartesianMonoidalCategory.lift g
        (CartesianMonoidalCategory.lift h n ≫ act.hom) ≫ act.hom := by
    rw [← hmul_comm]; exact act.mul_act (op X) g h n
  have hact := congrArg (fun q : op X ⟶ CommHopfAlgCat.grpObj U => q.unop.hom f) hact0
  have hhg : (h * g).unop.hom =
      Algebra.TensorProduct.includeRight.comp (Bialgebra.comulAlgHom K T) := by
    ext t
    have h1 := TauCeti.CommHopfAlgCat.grpObjPointsMulEquiv_apply T (op X) (h * g)
    rw [map_mul, TauCeti.CommHopfAlgCat.grpObjPointsMulEquiv_apply,
      TauCeti.CommHopfAlgCat.grpObjPointsMulEquiv_apply] at h1
    have heq := congrArg (fun p : WithConv (T →ₐ[K] X) => p.ofConv t) h1
    rw [AlgHom.convMul_apply] at heq
    rw [← heq]
    change (Algebra.TensorProduct.lift pT₁ pT₂ _) (Coalgebra.comul (R := K) t) =
      Algebra.TensorProduct.includeRight (Coalgebra.comul (R := K) t)
    induction Coalgebra.comul (R := K) t using TensorProduct.inductionOn with
    | tmul t₁ t₂ =>
      simp only [Algebra.TensorProduct.lift_tmul, pT₁, pT₂, AlgHom.comp_apply,
        Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.includeLeft_apply]
      change ((1 : U) ⊗ₜ[K] (t₁ ⊗ₜ[K] (1 : T))) * ((1 : U) ⊗ₜ[K] ((1 : T) ⊗ₜ[K] t₂)) =
        (1 : U) ⊗ₜ[K] (t₁ ⊗ₜ[K] t₂)
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, Algebra.TensorProduct.tmul_mul_tmul,
        one_mul, mul_one]
    | add a b ha hb => simp [ha, hb, TensorProduct.tmul_add]
  have hlhs : (CartesianMonoidalCategory.lift (h * g) n ≫ act.hom).unop.hom f =
      Coalgebra.comul.lTensor U (actionCoactAlgHom act f) := by
    rw [unop_comp, CommAlgCat.hom_comp, AlgHom.comp_apply, lift_unop_hom, hhg]
    change Algebra.TensorProduct.productMap
        (Algebra.TensorProduct.includeRight.comp (Bialgebra.comulAlgHom K T)) pU
        (act.hom.unop.hom f) =
      Coalgebra.comul.lTensor U ((Algebra.TensorProduct.comm K T U) (act.hom.unop.hom f))
    induction act.hom.unop.hom f using TensorProduct.inductionOn with
    | tmul t u =>
      rw [Algebra.TensorProduct.productMap_apply_tmul, AlgHom.comp_apply]
      change (1 ⊗ₜ[K] Coalgebra.comul (R := K) t) * (u ⊗ₜ[K] (1 : T ⊗[K] T)) =
        u ⊗ₜ[K] Coalgebra.comul (R := K) t
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    | add a b ha hb => simp [ha, hb]
  have hrhs : (CartesianMonoidalCategory.lift g
      (CartesianMonoidalCategory.lift h n ≫ act.hom) ≫ act.hom).unop.hom f =
      TensorProduct.assoc K U T T ((actionCoactAlgHom act).toLinearMap.rTensor T
        (actionCoactAlgHom act f)) := by
    rw [unop_comp, CommAlgCat.hom_comp, AlgHom.comp_apply, lift_unop_hom]
    have hinner : ∀ u : U,
        (CartesianMonoidalCategory.lift h n ≫ act.hom).unop.hom u =
        (TensorProduct.assoc K U T T) (actionCoactAlgHom act u ⊗ₜ[K] (1 : T)) := by
      intro u
      rw [unop_comp, CommAlgCat.hom_comp, AlgHom.comp_apply, lift_unop_hom]
      change Algebra.TensorProduct.productMap pT₁ pU (act.hom.unop.hom u) =
        (TensorProduct.assoc K U T T)
          ((Algebra.TensorProduct.comm K T U) (act.hom.unop.hom u) ⊗ₜ[K] (1 : T))
      induction act.hom.unop.hom u using TensorProduct.inductionOn with
      | tmul t u' =>
        rw [Algebra.TensorProduct.productMap_apply_tmul]
        change (1 ⊗ₜ[K] (t ⊗ₜ[K] (1 : T))) * (u' ⊗ₜ[K] (1 : T ⊗[K] T)) =
          u' ⊗ₜ[K] (t ⊗ₜ[K] (1 : T))
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
      | add a b ha hb => simp [ha, hb, TensorProduct.add_tmul]
    change Algebra.TensorProduct.productMap pT₂
        (CartesianMonoidalCategory.lift h n ≫ act.hom).unop.hom (act.hom.unop.hom f) =
      TensorProduct.assoc K U T T
        ((actionCoactAlgHom act).toLinearMap.rTensor T
          ((Algebra.TensorProduct.comm K T U) (act.hom.unop.hom f)))
    induction act.hom.unop.hom f using TensorProduct.inductionOn with
    | tmul t u =>
      rw [Algebra.TensorProduct.productMap_apply_tmul, hinner u]
      simp only [Algebra.TensorProduct.comm_tmul, LinearMap.rTensor_tmul,
        AlgHom.toLinearMap_apply]
      change (1 ⊗ₜ[K] ((1 : T) ⊗ₜ[K] t)) *
          (TensorProduct.assoc K U T T) (actionCoactAlgHom act u ⊗ₜ[K] (1 : T)) =
        (TensorProduct.assoc K U T T) (actionCoactAlgHom act u ⊗ₜ[K] t)
      induction actionCoactAlgHom act u using TensorProduct.inductionOn with
      | tmul u' t' => simp [Algebra.TensorProduct.tmul_mul_tmul]
      | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, mul_add, ha, hb]
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  rw [← hrhs, ← hlhs, hact]

@[instance_reducible]
private noncomputable def comoduleOfBialgEquiv {K : Type u} [Field K]
    {U T : CommHopfAlgCat.{u} K} {M : Type u} [AddCommGroup M]
    (act : TauCeti.GrpObj.Action (CommHopfAlgCat.grpObj T) (CommHopfAlgCat.grpObj U))
    (eT : T ≃ₐc[K] MonoidAlgebra K (Multiplicative M)) :
    TauCeti.Comodule K (MonoidAlgebra K (Multiplicative M)) U := by
  have : Coalgebra.IsCocomm K T := by
    refine ⟨?_⟩
    ext t
    apply (TensorProduct.congr eT.toLinearEquiv eT.toLinearEquiv).injective
    have h1 : (TensorProduct.congr eT.toLinearEquiv eT.toLinearEquiv)
        (Coalgebra.comul (R := K) t) = Coalgebra.comul (R := K) (eT t) :=
      LinearMap.congr_fun eT.toBialgHom.map_comp_comul t
    have h2 : (TensorProduct.congr eT.toLinearEquiv eT.toLinearEquiv)
        (TensorProduct.comm K T T (Coalgebra.comul (R := K) t)) =
        TensorProduct.comm K _ _ (Coalgebra.comul (R := K) (eT t)) := by
      rw [← h1]
      induction Coalgebra.comul (R := K) t using TensorProduct.inductionOn with
      | tmul a b => simp
      | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, h2, h1]
    exact LinearMap.congr_fun (Coalgebra.IsCocomm.comm_comp_comul (R := K)) (eT t)
  exact
    { coact := (LinearMap.lTensor U eT.toLinearMap) ∘ₗ (actionCoactAlgHom act).toLinearMap
      lTensor_counit_comp_coact := by
        have hcounit : Coalgebra.counit (R := K) (A := MonoidAlgebra K (Multiplicative M)) ∘ₗ
            eT.toLinearMap = Coalgebra.counit (R := K) (A := T) :=
          eT.toBialgHom.counit_comp
        rw [← LinearMap.comp_assoc, ← LinearMap.lTensor_comp, hcounit]
        exact actionCoactAlgHom_counit act
      coassoc := by
        ext f
        have hcomul : Coalgebra.comul ∘ₗ eT.toLinearMap =
            TensorProduct.map eT.toLinearMap eT.toLinearMap ∘ₗ Coalgebra.comul :=
          eT.toBialgHom.map_comp_comul.symm
        have hstep1 :
            (Coalgebra.comul.lTensor U) ((eT.toLinearMap.lTensor U) (actionCoactAlgHom act f)) =
            (TensorProduct.map eT.toLinearMap eT.toLinearMap).lTensor U
              (Coalgebra.comul.lTensor U (actionCoactAlgHom act f)) := by
          change (Coalgebra.comul.lTensor U ∘ₗ eT.toLinearMap.lTensor U)
            (actionCoactAlgHom act f) = _
          rw [← LinearMap.lTensor_comp, hcomul, LinearMap.lTensor_comp]; rfl
        simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
        rw [hstep1, ← actionCoactAlgHom_coassoc act f]
        change TensorProduct.assoc K U _ _
            (((eT.toLinearMap.lTensor U ∘ₗ (actionCoactAlgHom act).toLinearMap).rTensor _)
              (eT.toLinearMap.lTensor U (actionCoactAlgHom act f))) =
          (TensorProduct.map eT.toLinearMap eT.toLinearMap).lTensor U
            (TensorProduct.assoc K U T T
              ((actionCoactAlgHom act).toLinearMap.rTensor T (actionCoactAlgHom act f)))
        induction actionCoactAlgHom act f using TensorProduct.inductionOn with
        | tmul u t =>
          simp only [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, LinearMap.comp_apply,
            AlgHom.toLinearMap_apply]
          induction actionCoactAlgHom act u using TensorProduct.inductionOn with
          | tmul u' t' => simp
          | add a b ha hb =>
            rw [map_add, TensorProduct.add_tmul, map_add, TensorProduct.add_tmul, map_add,
              map_add, ha, hb]
        | add a b ha hb =>
          rw [map_add, map_add, map_add, map_add, map_add, map_add, ha, hb] }

private theorem exists_dual_eq_one {K U : Type*} [Field K] [AddCommGroup U] [Module K U]
    {v : U} (hv : v ≠ 0) : ∃ φ : Module.Dual K U, φ v = 1 := by
  let b := Module.Basis.ofVectorSpace K U
  have hne : b.repr v ≠ 0 := fun h => hv (b.repr.injective (by simpa using h))
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hne
  refine ⟨(b.repr v i)⁻¹ • b.coord i, ?_⟩
  simp [inv_mul_cancel₀ hi]

/-- The subgroup of the character lattice `M` generated by the nonzero `T`-weights occurring in
`U` under the action `act`, relative to a bialgebra equivalence
`eT : T ≃ₐc[K] MonoidAlgebra K (Multiplicative M)`. -/
noncomputable def actionWeightSubgroup {K : Type u} [Field K]
    {U T : CommHopfAlgCat.{u} K} {M : Type u} [AddCommGroup M]
    (act : TauCeti.GrpObj.Action (CommHopfAlgCat.grpObj T) (CommHopfAlgCat.grpObj U))
    (eT : T ≃ₐc[K] MonoidAlgebra K (Multiplicative M)) :
    AddSubgroup M :=
  let _ := comoduleOfBialgEquiv act eT
  AddSubgroup.closure
    {m : M | TauCeti.Comodule.weightSpace K (Multiplicative M) U (Multiplicative.ofAdd m) ≠ ⊥}

private theorem monoidAlgebra_antipode_antipode {K G : Type*} [Field K] [Group G]
    (p : MonoidAlgebra K G) :
    HopfAlgebra.antipode K (HopfAlgebra.antipode K p) = p := by
  have hK : ∀ c : K, HopfAlgebra.antipode K c = c := fun c => by
    have hc : c = c • (1 : K) := by simp
    conv_lhs => rw [hc, map_smul, HopfAlgebra.antipode_one]
    simp
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single g c =>
    rw [MonoidAlgebra.antipode_single, MonoidAlgebra.antipode_single, inv_inv, hK, hK]

private theorem actionImageSubalgebra_map_eq_monoidAlgebra_range {K : Type u} [Field K]
    {U T : CommHopfAlgCat.{u} K} {M : Type u} [AddCommGroup M]
    (act : TauCeti.GrpObj.Action (CommHopfAlgCat.grpObj T) (CommHopfAlgCat.grpObj U))
    (eT : T ≃ₐc[K] MonoidAlgebra K (Multiplicative M)) :
    (actionImageSubalgebra act).map eT.toAlgEquiv.toAlgHom =
      (MonoidAlgebra.mapDomainAlgHom K K
        (actionWeightSubgroup act eT).subtype.toMultiplicative).range := by
  let _ := comoduleOfBialgEquiv act eT
  set H : AddSubgroup M := actionWeightSubgroup act eT
  have hcoeff : ∀ (φ : Module.Dual K U) (f : U),
      eT (actionMatrixCoeff act φ f) =
        TauCeti.Comodule.matrixCoefficient (R := K)
          (C := MonoidAlgebra K (Multiplicative M)) φ f := by
    intro φ f
    rw [actionMatrixCoeff, TauCeti.Comodule.matrixCoefficient_def]
    change eT (TensorProduct.lid K T (φ.rTensor T (actionCoactAlgHom act f))) =
      TensorProduct.lid K _ (φ.rTensor _ (eT.toLinearMap.lTensor U (actionCoactAlgHom act f)))
    induction actionCoactAlgHom act f using TensorProduct.inductionOn with
    | tmul u t =>
      simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.lid_tmul, map_smul]
      rfl
    | add a b ha hb => simp [ha, hb]
  have hmc_sum : ∀ (φ : Module.Dual K U) (s : Finset (Multiplicative M))
      (g : Multiplicative M → U),
      TauCeti.Comodule.matrixCoefficient (R := K)
          (C := MonoidAlgebra K (Multiplicative M)) φ (∑ a ∈ s, g a) =
        ∑ a ∈ s, TauCeti.Comodule.matrixCoefficient (R := K)
          (C := MonoidAlgebra K (Multiplicative M)) φ (g a) := fun φ s g => by
    simp [TauCeti.Comodule.matrixCoefficient_def, map_sum]
  have hantipode : ∀ t : T,
      eT (HopfAlgebra.antipode K t) = HopfAlgebra.antipode K (eT t) := fun t =>
    BialgHomClass.map_antipode eT t
  have hanti_invol : ∀ t : T,
      HopfAlgebra.antipode K (HopfAlgebra.antipode K t) = t := by
    intro t
    apply eT.injective
    change eT (HopfAlgebra.antipode K (HopfAlgebra.antipode K t)) = eT t
    rw [hantipode, hantipode, monoidAlgebra_antipode_antipode]
  have hsingle_mem : ∀ m ∈ H,
      MonoidAlgebra.single (Multiplicative.ofAdd m) (1 : K) ∈
        (actionImageSubalgebra act).map eT.toAlgEquiv.toAlgHom := by
    intro m hm
    refine AddSubgroup.closure_induction
      (p := fun m _ => MonoidAlgebra.single (Multiplicative.ofAdd m) (1 : K) ∈
        (actionImageSubalgebra act).map eT.toAlgEquiv.toAlgHom) ?_ ?_ ?_ ?_ hm
    · intro m hm
      have hne : TauCeti.Comodule.weightSpace K (Multiplicative M) U
          (Multiplicative.ofAdd m) ≠ ⊥ := hm
      obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      obtain ⟨φ, hφ⟩ := exists_dual_eq_one (K := K) hv0
      refine ⟨actionMatrixCoeff act φ v,
        Algebra.subset_adjoin (Or.inl ⟨φ, v, rfl⟩), ?_⟩
      change eT (actionMatrixCoeff act φ v) = _
      rw [hcoeff, TauCeti.Comodule.matrixCoefficient_of_mem_weightSpace hv, hφ]
    · exact ⟨1, one_mem _, by simp [MonoidAlgebra.one_def]⟩
    · intro x y _ _ hx hy
      rw [ofAdd_add, ← one_mul (1 : K), ← MonoidAlgebra.single_mul_single]
      exact mul_mem hx hy
    · intro x _ hx
      rcases hx with ⟨t, ht, hteq⟩
      have hanti : HopfAlgebra.antipode K t ∈ actionImageSubalgebra act := by
        refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ ht
        · rintro y (⟨φ, f, rfl⟩ | ⟨φ, f, rfl⟩)
          · exact Algebra.subset_adjoin (Or.inr ⟨φ, f, rfl⟩)
          · rw [hanti_invol]; exact Algebra.subset_adjoin (Or.inl ⟨φ, f, rfl⟩)
        · intro r
          rw [Algebra.algebraMap_eq_smul_one, map_smul, HopfAlgebra.antipode_one]
          exact Subalgebra.smul_mem _ (one_mem _) r
        · intro x y _ _ hx hy; rw [map_add]; exact add_mem hx hy
        · intro x y _ _ hx hy; rw [HopfAlgebra.antipode_mul_distrib]; exact mul_mem hx hy
      refine ⟨HopfAlgebra.antipode K t, hanti, ?_⟩
      change eT (HopfAlgebra.antipode K t) = _
      change eT t = _ at hteq
      rw [hantipode, hteq, MonoidAlgebra.antipode_single, HopfAlgebra.antipode_one, ← ofAdd_neg]
  apply le_antisymm
  · rw [Subalgebra.map_le, actionImageSubalgebra, Algebra.adjoin_le_iff]
    rintro t (⟨φ, f, rfl⟩ | ⟨φ, f, rfl⟩)
    · change eT (actionMatrixCoeff act φ f) ∈
        (MonoidAlgebra.mapDomainAlgHom K K H.subtype.toMultiplicative).range
      rw [hcoeff]
      have hf := TauCeti.Comodule.weightDecomposition_sum
        (R := K) (G := Multiplicative M) (V := U) f
      rw [← hf, Finsupp.sum, hmc_sum φ _ (fun g =>
        TauCeti.Comodule.weightDecomposition K (Multiplicative M) U f g)]
      refine sum_mem fun g hg => ?_
      have hwg : TauCeti.Comodule.weightDecomposition K (Multiplicative M) U f g ∈
          TauCeti.Comodule.weightSpace K (Multiplicative M) U g := by
        rw [TauCeti.Comodule.weightDecomposition_apply]
        exact TauCeti.Comodule.weightProj_mem_weightSpace g f
      rw [TauCeti.Comodule.matrixCoefficient_of_mem_weightSpace hwg]
      have hne : TauCeti.Comodule.weightSpace K (Multiplicative M) U g ≠ ⊥ := fun hbot =>
        Finsupp.mem_support_iff.mp hg
          ((Submodule.mem_bot K).mp (hbot ▸ hwg))
      have hmH : Multiplicative.toAdd g ∈ H := AddSubgroup.subset_closure (by simpa using hne)
      refine ⟨MonoidAlgebra.single (Multiplicative.ofAdd ⟨Multiplicative.toAdd g, hmH⟩)
        (φ (TauCeti.Comodule.weightDecomposition K (Multiplicative M) U f g)), ?_⟩
      simp [MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single]
    · change eT (HopfAlgebra.antipode K (actionMatrixCoeff act φ f)) ∈
        (MonoidAlgebra.mapDomainAlgHom K K H.subtype.toMultiplicative).range
      rw [hantipode, hcoeff]
      have hf := TauCeti.Comodule.weightDecomposition_sum
        (R := K) (G := Multiplicative M) (V := U) f
      rw [← hf, Finsupp.sum, hmc_sum φ _ (fun g =>
        TauCeti.Comodule.weightDecomposition K (Multiplicative M) U f g), map_sum]
      refine sum_mem fun g hg => ?_
      have hwg : TauCeti.Comodule.weightDecomposition K (Multiplicative M) U f g ∈
          TauCeti.Comodule.weightSpace K (Multiplicative M) U g := by
        rw [TauCeti.Comodule.weightDecomposition_apply]
        exact TauCeti.Comodule.weightProj_mem_weightSpace g f
      rw [TauCeti.Comodule.matrixCoefficient_of_mem_weightSpace hwg,
        MonoidAlgebra.antipode_single]
      have hK : ∀ c : K, HopfAlgebra.antipode K c = c := fun c => by
        have hc : c = c • (1 : K) := by simp
        conv_lhs => rw [hc, map_smul, HopfAlgebra.antipode_one]
        simp
      rw [hK]
      have hne : TauCeti.Comodule.weightSpace K (Multiplicative M) U g ≠ ⊥ := fun hbot =>
        Finsupp.mem_support_iff.mp hg
          ((Submodule.mem_bot K).mp (hbot ▸ hwg))
      have hmH : -Multiplicative.toAdd g ∈ H :=
        neg_mem (AddSubgroup.subset_closure (by simpa using hne))
      refine ⟨MonoidAlgebra.single (Multiplicative.ofAdd ⟨-Multiplicative.toAdd g, hmH⟩)
        (φ (TauCeti.Comodule.weightDecomposition K (Multiplicative M) U f g)), ?_⟩
      simp [MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single]
  · rintro _ ⟨p, rfl⟩
    induction p using MonoidAlgebra.induction_linear with
    | zero => rw [map_zero]; exact zero_mem _
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | single g c =>
      change MonoidAlgebra.mapDomainAlgHom K K H.subtype.toMultiplicative
          (MonoidAlgebra.single g c) ∈ _
      rw [MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single,
        ← mul_one c, ← smul_eq_mul, ← MonoidAlgebra.smul_single]
      exact Subalgebra.smul_mem _
        (hsingle_mem (Multiplicative.toAdd g).1 (Multiplicative.toAdd g).2) c

/-- For a torus `T ≃ₐc[K] MonoidAlgebra K (Multiplicative M)` with `M` free of finite rank over
`ℤ`, the Krull dimension of `actionImageSubalgebra act` equals the `ℤ`-rank of the subgroup of `M`
generated by the nonzero `T`-weights of `U`. -/
theorem ringKrullDim_actionImageSubalgebra_eq_finrank {K : Type u} [Field K]
    {U T : CommHopfAlgCat.{u} K} {M : Type u} [AddCommGroup M]
    [Module.Free ℤ M] [Module.Finite ℤ M]
    (act : TauCeti.GrpObj.Action (CommHopfAlgCat.grpObj T) (CommHopfAlgCat.grpObj U))
    (eT : T ≃ₐc[K] MonoidAlgebra K (Multiplicative M)) :
    ringKrullDim (actionImageSubalgebra act) =
      (Module.finrank ℤ (actionWeightSubgroup act eT) : WithBot ℕ∞) := by
  let H := actionWeightSubgroup act eT
  have : Module.Finite ℤ H :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian H.toIntSubmodule)
  have : Module.IsTorsionFree ℤ H := inferInstanceAs (Module.IsTorsionFree ℤ H.toIntSubmodule)
  have : Module.Free ℤ H := Module.free_of_finite_type_torsion_free'
  let f : MonoidAlgebra K (Multiplicative H) →ₐ[K] MonoidAlgebra K (Multiplicative M) :=
    MonoidAlgebra.mapDomainAlgHom K K H.subtype.toMultiplicative
  have hfinj : Function.Injective f := by
    apply MonoidAlgebra.mapDomain_injective
    intro x y hxy
    apply Multiplicative.toAdd.injective
    exact Subtype.ext (Multiplicative.ofAdd.injective hxy)
  let e1 : actionImageSubalgebra act ≃ₐ[K]
      (actionImageSubalgebra act).map eT.toAlgEquiv.toAlgHom :=
    AlgEquiv.subalgebraMap eT.toAlgEquiv (actionImageSubalgebra act)
  let e2 : (actionImageSubalgebra act).map eT.toAlgEquiv.toAlgHom ≃ₐ[K] f.range :=
    Subalgebra.equivOfEq _ _ (actionImageSubalgebra_map_eq_monoidAlgebra_range act eT)
  let e3 : MonoidAlgebra K (Multiplicative H) ≃ₐ[K] f.range :=
    AlgEquiv.ofInjective f hfinj
  have hdim : ringKrullDim (actionImageSubalgebra act) =
      ringKrullDim (MonoidAlgebra K (Multiplicative H)) :=
    ringKrullDim_eq_of_ringEquiv ((e1.trans e2).trans e3.symm).toRingEquiv
  rw [hdim, ringKrullDim_monoidAlgebra_free]

/-- **Remark 5.2 (split torus form)**: If `G = U ⋊ T` is an active semidirect product over a field
`K` with `T` a split torus and `U, T` of finite type, then `dim U ≤ dim T`. -/
theorem remark_5_2_dim_le_of_splitTorus {K : Type u} [Field K]
    {U T : CommHopfAlgCat.{u} K} [Algebra.FiniteType K U] [Algebra.FiniteType K T]
    (hT : TauCeti.splitTorusCommHopfAlgProperty K (TauCeti.FiniteTypeCommHopfAlgCat.of K T))
    (act : TauCeti.GrpObj.Action (CommHopfAlgCat.grpObj T) (CommHopfAlgCat.grpObj U))
    (hact : IsActiveSemidirectGroup act) :
    ringKrullDim U ≤ ringKrullDim T := by
  obtain ⟨n, ⟨iso⟩⟩ := (TauCeti.splitTorusCommHopfAlgProperty_iff K _).mp hT
  let eT : T ≃ₐc[K] MonoidAlgebra K (Multiplicative (ULift.{u} (Fin n) →₀ ℤ)) :=
    CommHopfAlgCat.isoEquivBialgEquiv
      ((CategoryTheory.forget₂ (TauCeti.FiniteTypeCommHopfAlgCat K) (CommHopfAlgCat K)).mapIso
        iso.symm)
  let M := ULift.{u} (Fin n) →₀ ℤ
  have : Module.Free ℤ M := Module.Free.finsupp ℤ ℤ (ULift.{u} (Fin n))
  have : Module.Finite ℤ M := Module.Finite.finsupp
  have hdimT : ringKrullDim T = (Module.finrank ℤ M : WithBot ℕ∞) := by
    rw [ringKrullDim_eq_of_ringEquiv eT.toAlgEquiv.toRingEquiv, ringKrullDim_monoidAlgebra_free]
  have hdimImg : ringKrullDim (actionImageSubalgebra act) =
      (Module.finrank ℤ (actionWeightSubgroup act eT) : WithBot ℕ∞) :=
    ringKrullDim_actionImageSubalgebra_eq_finrank act eT
  have hle_rank : Module.finrank ℤ (actionWeightSubgroup act eT) ≤ Module.finrank ℤ M :=
    Submodule.finrank_le (actionWeightSubgroup act eT).toIntSubmodule
  have heq : ringKrullDim T + ringKrullDim (actionImageSubalgebra act) =
      ringKrullDim U + ringKrullDim T := by
    rw [hact, ringKrullDim_coordinateHopfAlgebra]
  rw [hdimT, hdimImg, add_comm (ringKrullDim U)] at heq
  have hU_eq : ringKrullDim U =
      (Module.finrank ℤ (actionWeightSubgroup act eT) : WithBot ℕ∞) := by
    cases hU : ringKrullDim U with
    | bot =>
      rw [hU] at heq
      have hne : ((Module.finrank ℤ M : WithBot ℕ∞) +
          (Module.finrank ℤ (actionWeightSubgroup act eT) : WithBot ℕ∞)) ≠ ⊥ := by
        exact_mod_cast WithBot.coe_ne_bot
      exact absurd heq hne
    | coe d =>
      rw [hU] at heq
      have heq' : ((Module.finrank ℤ M : ℕ∞) +
            (Module.finrank ℤ (actionWeightSubgroup act eT) : ℕ∞)) =
          (Module.finrank ℤ M : ℕ∞) + d := by
        exact_mod_cast heq
      have hd : d = (Module.finrank ℤ (actionWeightSubgroup act eT) : ℕ∞) :=
        (WithTop.add_left_inj (WithTop.coe_ne_top (a := Module.finrank ℤ M))).mp heq'.symm
      rw [hd]
      rfl
  rw [hU_eq, hdimT]
  exact_mod_cast hle_rank

/-- **Remark 5.2**: If `G = U ⋊ T` is an active semidirect product over an algebraically closed
field `K` with `T` a torus and `U, T` of finite type, then `dim U ≤ dim T`. -/
theorem remark_5_2_dim_le_of_isActiveSemidirectGroup {K : Type u} [Field K] [IsAlgClosed K]
    {U T : CommHopfAlgCat.{u} K} [Algebra.FiniteType K U] [Algebra.FiniteType K T]
    (hT : TauCeti.torusCommHopfAlgProperty K (TauCeti.FiniteTypeCommHopfAlgCat.of K T))
    (act : TauCeti.GrpObj.Action (CommHopfAlgCat.grpObj T) (CommHopfAlgCat.grpObj U))
    (hact : IsActiveSemidirectGroup act) :
    ringKrullDim U ≤ ringKrullDim T :=
  remark_5_2_dim_le_of_splitTorus
    (TauCeti.torusCommHopfAlgProperty.split K _ hT) act hact

private theorem monoid_fg_multiplicative_of_free_finite {M : Type u} [AddCommGroup M]
    [Module.Free ℤ M] [Module.Finite ℤ M] :
    Monoid.FG (Multiplicative M) := by
  rw [Monoid.fg_iff]
  let b := Module.Free.chooseBasis ℤ M
  let S : Set (Multiplicative M) :=
    Set.range (fun i => Multiplicative.ofAdd (b i)) ∪
    Set.range (fun i => Multiplicative.ofAdd (-b i))
  refine ⟨S, ?_, (Set.finite_range _).union (Set.finite_range _)⟩
  rw [eq_top_iff]
  intro g _
  have hm : Multiplicative.toAdd g ∈ Submodule.span ℤ (Set.range b) := by
    rw [b.span_eq]; trivial
  have hboth : ∀ x ∈ Submodule.span ℤ (Set.range b),
      Multiplicative.ofAdd x ∈ Submonoid.closure S ∧
      Multiplicative.ofAdd (-x) ∈ Submonoid.closure S := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨i, rfl⟩
      exact ⟨Submonoid.subset_closure (Or.inl ⟨i, rfl⟩),
        Submonoid.subset_closure (Or.inr ⟨i, rfl⟩)⟩
    · simp only [neg_zero]
      exact ⟨one_mem _, one_mem _⟩
    · intro x y _ _ hx hy
      rw [ofAdd_add, neg_add, ofAdd_add]
      exact ⟨mul_mem hx.1 hy.1, mul_mem hx.2 hy.2⟩
    · intro a x _ hx
      cases a with
      | ofNat n =>
        refine ⟨?_, ?_⟩
        · simpa [ofAdd_nsmul] using pow_mem hx.1 n
        · rw [Int.ofNat_eq_natCast, natCast_zsmul, ← smul_neg, ofAdd_nsmul]
          exact pow_mem hx.2 n
      | negSucc n =>
        refine ⟨?_, ?_⟩
        · rw [negSucc_zsmul, ← smul_neg, ofAdd_nsmul]
          exact pow_mem hx.2 (n + 1)
        · rw [negSucc_zsmul, neg_neg, ofAdd_nsmul]
          exact pow_mem hx.1 (n + 1)
  simpa using (hboth _ hm).1

private theorem lTensor_eq_tensorProduct_map_id {K A B C : Type*} [CommRing K]
    [Semiring A] [Algebra K A] [Semiring B] [Algebra K B] [Semiring C] [Algebra K C]
    (g : B →ₐ[K] C) (z : A ⊗[K] B) :
    g.toLinearMap.lTensor A z = Algebra.TensorProduct.map (AlgHom.id K A) g z := by
  induction z using TensorProduct.inductionOn with
  | tmul a b => simp
  | add x y hx hy => simp [hx, hy]

private theorem coact_comoduleOfBialgEquiv_mul {K : Type u} [Field K]
    {U T : CommHopfAlgCat.{u} K} {M : Type u} [AddCommGroup M]
    (act : TauCeti.GrpObj.Action (CommHopfAlgCat.grpObj T) (CommHopfAlgCat.grpObj U))
    (eT : T ≃ₐc[K] MonoidAlgebra K (Multiplicative M)) (x y : U) :
    let _ := comoduleOfBialgEquiv act eT
    TauCeti.Comodule.coact (R := K) (C := MonoidAlgebra K (Multiplicative M)) (x * y) =
      TauCeti.Comodule.coact (R := K) (C := MonoidAlgebra K (Multiplicative M)) x *
      TauCeti.Comodule.coact (R := K) (C := MonoidAlgebra K (Multiplicative M)) y := by
  let _ := comoduleOfBialgEquiv act eT
  change eT.toAlgEquiv.toAlgHom.toLinearMap.lTensor U (actionCoactAlgHom act (x * y)) =
    eT.toAlgEquiv.toAlgHom.toLinearMap.lTensor U (actionCoactAlgHom act x) *
    eT.toAlgEquiv.toAlgHom.toLinearMap.lTensor U (actionCoactAlgHom act y)
  rw [lTensor_eq_tensorProduct_map_id, lTensor_eq_tensorProduct_map_id,
    lTensor_eq_tensorProduct_map_id, map_mul, map_mul]

private theorem coact_comoduleOfBialgEquiv_one {K : Type u} [Field K]
    {U T : CommHopfAlgCat.{u} K} {M : Type u} [AddCommGroup M]
    (act : TauCeti.GrpObj.Action (CommHopfAlgCat.grpObj T) (CommHopfAlgCat.grpObj U))
    (eT : T ≃ₐc[K] MonoidAlgebra K (Multiplicative M)) :
    let _ := comoduleOfBialgEquiv act eT
    TauCeti.Comodule.coact (R := K) (C := MonoidAlgebra K (Multiplicative M)) (1 : U) =
      (1 : U) ⊗ₜ[K] (1 : MonoidAlgebra K (Multiplicative M)) := by
  let _ := comoduleOfBialgEquiv act eT
  change eT.toAlgEquiv.toAlgHom.toLinearMap.lTensor U (actionCoactAlgHom act 1) = _
  rw [lTensor_eq_tensorProduct_map_id, map_one, map_one, Algebra.TensorProduct.one_def]

private theorem actionWeightSubgroup_eq_span_of_diagonal {K : Type u} [Field K]
    {ι : Type*} {M : Type u} [AddCommGroup M]
    {U T : CommHopfAlgCat.{u} K}
    (act : TauCeti.GrpObj.Action (CommHopfAlgCat.grpObj T) (CommHopfAlgCat.grpObj U))
    (eU : U ≃ₐ[K] MvPolynomial ι K)
    (eT : T ≃ₐc[K] MonoidAlgebra K (Multiplicative M))
    (χ : ι → M)
    (hwt : ∀ i : ι,
      Algebra.TensorProduct.map eU.toAlgHom eT.toAlgEquiv.toAlgHom
        (actionCoactAlgHom act (eU.symm (MvPolynomial.X i))) =
      MvPolynomial.X i ⊗ₜ[K] MonoidAlgebra.single (Multiplicative.ofAdd (χ i)) (1 : K)) :
    actionWeightSubgroup act eT = (Submodule.span ℤ (Set.range χ)).toAddSubgroup := by
  classical
  let _ := comoduleOfBialgEquiv act eT
  have hcoact_X : ∀ i : ι,
      TauCeti.Comodule.coact (R := K) (C := MonoidAlgebra K (Multiplicative M))
        (eU.symm (MvPolynomial.X i)) =
      eU.symm (MvPolynomial.X i) ⊗ₜ[K]
        MonoidAlgebra.single (Multiplicative.ofAdd (χ i)) (1 : K) := by
    intro i
    apply (TensorProduct.congr eU.toLinearEquiv (LinearEquiv.refl K _)).injective
    have hlhs :
        (TensorProduct.congr eU.toLinearEquiv (LinearEquiv.refl K _))
          (eT.toLinearMap.lTensor U (actionCoactAlgHom act (eU.symm (MvPolynomial.X i)))) =
        Algebra.TensorProduct.map eU.toAlgHom eT.toAlgEquiv.toAlgHom
          (actionCoactAlgHom act (eU.symm (MvPolynomial.X i))) := by
      induction actionCoactAlgHom act (eU.symm (MvPolynomial.X i)) using
          TensorProduct.inductionOn with
      | tmul u t => rfl
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    have hrhs :
        (TensorProduct.congr eU.toLinearEquiv (LinearEquiv.refl K _))
          (eU.symm (MvPolynomial.X i) ⊗ₜ[K]
            MonoidAlgebra.single (Multiplicative.ofAdd (χ i)) (1 : K)) =
        MvPolynomial.X i ⊗ₜ[K] MonoidAlgebra.single (Multiplicative.ofAdd (χ i)) (1 : K) := by
      simp
    exact hlhs.trans ((hwt i).trans hrhs.symm)
  have hcoact_pow : ∀ (a : ι) (e : ℕ),
      TauCeti.Comodule.coact (R := K) (C := MonoidAlgebra K (Multiplicative M))
        (eU.symm (MvPolynomial.X a) ^ e) =
      (eU.symm (MvPolynomial.X a) ^ e) ⊗ₜ[K]
        MonoidAlgebra.single (Multiplicative.ofAdd ((e : ℤ) • χ a)) (1 : K) := by
    intro a e
    induction e with
    | zero => simpa [MonoidAlgebra.one_def] using coact_comoduleOfBialgEquiv_one act eT
    | succ e ihe =>
      rw [pow_succ, coact_comoduleOfBialgEquiv_mul act eT, ihe, hcoact_X a,
        Algebra.TensorProduct.tmul_mul_tmul, MonoidAlgebra.single_mul_single, one_mul,
        ← ofAdd_add]
      congr 2; push_cast; rw [add_smul, one_smul]
  have hcoact_monomial : ∀ (d : ι →₀ ℕ) (c : K),
      TauCeti.Comodule.coact (R := K) (C := MonoidAlgebra K (Multiplicative M))
        (eU.symm (MvPolynomial.monomial d c)) =
      eU.symm (MvPolynomial.monomial d c) ⊗ₜ[K]
        MonoidAlgebra.single (Multiplicative.ofAdd (d.sum fun i e => (e : ℤ) • χ i)) (1 : K) := by
    intro d c
    rw [MvPolynomial.monomial_eq, MvPolynomial.C_eq_algebraMap, ← Algebra.smul_def,
      map_smul, map_smul, ← TensorProduct.smul_tmul']
    congr 1
    rw [Finsupp.prod, map_prod]
    have hprod : ∀ s : Finset ι,
        TauCeti.Comodule.coact (R := K) (C := MonoidAlgebra K (Multiplicative M))
          (∏ i ∈ s, eU.symm (MvPolynomial.X i) ^ d i) =
        (∏ i ∈ s, eU.symm (MvPolynomial.X i) ^ d i) ⊗ₜ[K]
          MonoidAlgebra.single (Multiplicative.ofAdd (∑ i ∈ s, (d i : ℤ) • χ i)) (1 : K) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa [MonoidAlgebra.one_def] using coact_comoduleOfBialgEquiv_one act eT
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, coact_comoduleOfBialgEquiv_mul act eT, ih,
          Finset.sum_insert ha, hcoact_pow a (d a), Algebra.TensorProduct.tmul_mul_tmul,
          MonoidAlgebra.single_mul_single, one_mul, ← ofAdd_add]
    simpa only [map_pow, Finsupp.sum] using hprod d.support
  apply le_antisymm
  · rw [actionWeightSubgroup, AddSubgroup.closure_le]
    intro m hm
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm
    have hv_eq : v = ∑ d ∈ (eU v).support,
        eU.symm (MvPolynomial.monomial d ((eU v).coeff d)) := by
      apply eU.injective
      rw [map_sum]
      simp [AlgEquiv.apply_symm_apply]
    have hproj := TauCeti.Comodule.weightProj_of_mem hv
    rw [hv_eq, map_sum] at hproj
    have hterm_exists : ∃ d ∈ (eU v).support,
        (d.sum fun i e => (e : ℤ) • χ i) = m := by
      by_contra hall
      push Not at hall
      have hzero : v = 0 := by
        rw [hv_eq, ← hproj]
        refine Finset.sum_eq_zero fun d hd => ?_
        have hmem : eU.symm (MvPolynomial.monomial d ((eU v).coeff d)) ∈
            TauCeti.Comodule.weightSpace K (Multiplicative M) U
              (Multiplicative.ofAdd (d.sum fun i e => (e : ℤ) • χ i)) := by
          rw [TauCeti.Comodule.mem_weightSpace]
          exact hcoact_monomial d ((eU v).coeff d)
        exact TauCeti.Comodule.weightProj_of_mem_of_ne
          (fun h => hall d hd (Multiplicative.ofAdd.injective h.symm)) hmem
      exact hv0 hzero
    rcases hterm_exists with ⟨d, _, rfl⟩
    change (d.sum fun i e => (e : ℤ) • χ i) ∈ Submodule.span ℤ (Set.range χ)
    rw [Finsupp.sum]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro m hm
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
    · rintro _ ⟨i, rfl⟩
      refine AddSubgroup.subset_closure ?_
      intro hbot
      have hmem : eU.symm (MvPolynomial.X i) ∈
          TauCeti.Comodule.weightSpace K (Multiplicative M) U (Multiplicative.ofAdd (χ i)) := by
        rw [TauCeti.Comodule.mem_weightSpace]
        exact hcoact_X i
      rw [hbot, Submodule.mem_bot] at hmem
      have hX0 : (MvPolynomial.X i : MvPolynomial ι K) = 0 := by
        simpa using congrArg eU hmem
      exact MvPolynomial.X_ne_zero i hX0
    · exact zero_mem _
    · intro x y _ _ hx hy; exact add_mem hx hy
    · intro a x _ hx; exact zsmul_mem hx a

private theorem finrank_span_eq_card_iff_linearIndependent {ι M : Type*} [Fintype ι]
    [AddCommGroup M] [Module.Free ℤ M] (χ : ι → M) :
    Module.finrank ℤ (Submodule.span ℤ (Set.range χ)) = Fintype.card ι ↔
      LinearIndependent ℤ χ := by
  classical
  constructor
  · intro hrank
    let f : (ι → ℤ) →ₗ[ℤ] M := Fintype.linearCombination ℤ χ
    have hrange : LinearMap.range f = Submodule.span ℤ (Set.range χ) := by
      simp [f, Fintype.range_linearCombination]
    have : Module.Finite ℤ (LinearMap.range f) := by
      rw [hrange]; exact Module.Finite.span_of_finite ℤ (Set.finite_range χ)
    have : Module.Free ℤ (LinearMap.range f) := Module.free_of_finite_type_torsion_free'
    let g := f.rangeRestrict
    have : Module.Finite ℤ (LinearMap.ker g) :=
      Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (LinearMap.ker g))
    have : Module.Free ℤ (LinearMap.ker g) := Module.free_of_finite_type_torsion_free'
    have hadd := LinearMap.finrank_range_add_finrank_ker g
    have hrg_rank : Module.finrank ℤ (LinearMap.range g) =
        Module.finrank ℤ (Submodule.span ℤ (Set.range χ)) := by
      rw [LinearMap.range_rangeRestrict, finrank_top, hrange]
    rw [hrg_rank, hrank, Module.finrank_pi] at hadd
    have hker0 : Module.finrank ℤ (LinearMap.ker g) = 0 := by omega
    let b := Module.Free.chooseBasis ℤ (LinearMap.ker g)
    let _ : Fintype (Module.Free.ChooseBasisIndex ℤ (LinearMap.ker g)) := Fintype.ofFinite _
    have hempty : IsEmpty (Module.Free.ChooseBasisIndex ℤ (LinearMap.ker g)) :=
      Fintype.card_eq_zero_iff.mp (by rw [← Module.finrank_eq_card_basis b, hker0])
    have hinj : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro x hx
      have hxg : x ∈ LinearMap.ker g := by simpa [g, LinearMap.mem_ker] using hx
      have h0 : (⟨x, hxg⟩ : LinearMap.ker g) = 0 :=
        b.repr.injective (Finsupp.ext fun i => IsEmpty.elim hempty i)
      exact congrArg Subtype.val h0
    exact Fintype.linearIndependent_iff.mpr fun c hc => by
      have h0 : f c = 0 := by simpa [f, Fintype.linearCombination_apply] using hc
      exact congrFun (hinj (h0.trans (map_zero f).symm))
  · intro hχ; exact Module.finrank_eq_card_basis (Module.Basis.span hχ)

/-- **Activity equivalence for diagonalized torus actions**: If `U ≃ₐ[K] MvPolynomial ι K` (for
finite `ι`) and `T ≃ₐc[K] MonoidAlgebra K (Multiplicative M)` (for a finite-rank free abelian
group `M`) with the `T`-coaction scaling each coordinate generator `X i` by weight `χ i : M`, then
`IsActiveSemidirectGroup act ↔ LinearIndependent ℤ χ`. -/
theorem isActiveSemidirectGroup_iff_linearIndependent {K : Type u} [Field K]
    {ι : Type*} [Finite ι] {M : Type u} [AddCommGroup M]
    [Module.Free ℤ M] [Module.Finite ℤ M]
    {U T : CommHopfAlgCat.{u} K}
    (act : TauCeti.GrpObj.Action (CommHopfAlgCat.grpObj T) (CommHopfAlgCat.grpObj U))
    (eU : U ≃ₐ[K] MvPolynomial ι K)
    (eT : T ≃ₐc[K] MonoidAlgebra K (Multiplicative M))
    (χ : ι → M)
    (hwt : ∀ i : ι,
      Algebra.TensorProduct.map eU.toAlgHom eT.toAlgEquiv.toAlgHom
        (actionCoactAlgHom act (eU.symm (MvPolynomial.X i))) =
      MvPolynomial.X i ⊗ₜ[K] MonoidAlgebra.single (Multiplicative.ofAdd (χ i)) (1 : K)) :
    IsActiveSemidirectGroup act ↔ LinearIndependent ℤ χ := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have : Algebra.FiniteType K U := Algebra.FiniteType.equiv inferInstance eU.symm
  have : Monoid.FG (Multiplicative M) := monoid_fg_multiplicative_of_free_finite
  have : Algebra.FiniteType K T :=
    Algebra.FiniteType.equiv (MonoidAlgebra.finiteType_of_fg (R := K) (M := Multiplicative M))
      eT.symm.toAlgEquiv
  have hsub_eq := actionWeightSubgroup_eq_span_of_diagonal act eU eT χ hwt
  have hdimU : ringKrullDim U = (Fintype.card ι : WithBot ℕ∞) := by
    rw [ringKrullDim_eq_of_ringEquiv eU.toRingEquiv, ringKrullDim_mvPolynomial_field,
      Nat.card_eq_fintype_card]
  have hdimT : ringKrullDim T = (Module.finrank ℤ M : WithBot ℕ∞) := by
    rw [ringKrullDim_eq_of_ringEquiv eT.toAlgEquiv.toRingEquiv, ringKrullDim_monoidAlgebra_free]
  have hdimImg : ringKrullDim (actionImageSubalgebra act) =
      (Module.finrank ℤ (Submodule.span ℤ (Set.range χ)) : WithBot ℕ∞) := by
    rw [ringKrullDim_actionImageSubalgebra_eq_finrank act eT]
    have hfinrank : Module.finrank ℤ (actionWeightSubgroup act eT) =
        Module.finrank ℤ (Submodule.span ℤ (Set.range χ)) :=
      (LinearEquiv.ofEq (actionWeightSubgroup act eT).toIntSubmodule
        (Submodule.span ℤ (Set.range χ)) (by ext x; exact SetLike.ext_iff.mp hsub_eq x)).finrank_eq
    rw [hfinrank]
  rw [IsActiveSemidirectGroup, ringKrullDim_coordinateHopfAlgebra, hdimU, hdimT, hdimImg,
    add_comm (Fintype.card ι : WithBot ℕ∞), ← finrank_span_eq_card_iff_linearIndependent χ]
  constructor
  · intro heq; norm_cast at heq; exact Nat.add_left_cancel heq
  · intro h; rw [h]

end ActiveSemidirectGroup

end Papers.arxiv_2510_16638
