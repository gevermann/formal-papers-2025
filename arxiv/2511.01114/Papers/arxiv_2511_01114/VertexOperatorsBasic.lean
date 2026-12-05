module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Graf, "Constructing Hall-Littlewood
   Functions via a Deformation of the Bernstein Operator", arXiv:2511.01114 (v1),
   https://arxiv.org/abs/2511.01114v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2511_01114.InnerProduct

import PaperLib.Combinatorics.SymmetricFunction.SkewSchur
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.LittlewoodRichardson

/-!
# Single-Variable Plethysm, Hopf Adjoint Duality, and Propositions 4.1–4.2

Formalizes the foundational operator layer of Section 4 of
`main.tex` (`arXiv:2511.01114v1`, lines 518–618) under standard
Lean axioms:

## Main declarations
- `Papers.arxiv_2511_01114.evalAtAlgHom`, `Papers.arxiv_2511_01114.evalNegZAlgHom`:
  single-variable plethystic specializations `f ↦ f[s]` and `f ↦ f[-z]`.
- `Papers.arxiv_2511_01114.symDegBound`, `Papers.arxiv_2511_01114.symAdjointHGen`,
  `Papers.arxiv_2511_01114.symAdjointEGen`: graded degree bound and generating-series
  algebra homomorphisms for `h_m^{⊥_0}` and `e_m^{⊥_0}`.
- `Papers.arxiv_2511_01114.alphaAdjointLaur`, `Papers.arxiv_2511_01114.betaAdjointLaur`:
  deformed adjoint generating-series `F`-algebra homomorphisms `α_s^⊥` and `β_s^⊥`.

## Source correspondence
- Section 2.6 (`arXiv:2511.01114v1`, lines 354–356): `antipodeAlgEquiv_qGen`,
  `antipodeAlgEquiv_bGen`, `evalNegZAlgHom_qGen`, `evalNegZAlgHom_bGen`.
- Section 4.1 (`arXiv:2511.01114v1`, lines 520–566): `deformedInner_qGen_mul`,
  `deformedInner_bGen_mul`, `qGen_adjoint_qGen`, `bGen_adjoint_qGen`, `qGen_adjoint_bGen`,
  `bGen_adjoint_bGen`.
- Section 4.1 (`arXiv:2511.01114v1`, lines 598–616 & 721): `evalZAlgHom_qGen`, `evalZAlgHom_bGen`,
  `alphaAdjointZ_eq_plethysticAddZ`, `betaAdjointNegZ_eq_plethysticSubZ`.

## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2511_01114

open TauCeti TauCeti.SymmetricFunction Finset DirectSum MvPolynomial TensorProduct
open YoungDiagram (ofPartition card_ofPartition)

/-! ### 1. Single-variable plethysm and Proposition 4.2 -/

section SingleVarPlethysm

/-- Single-variable specialization `f ↦ f[s]` sending the single alphabet variable to `s : A`. -/
noncomputable def evalAtAlgHom (R : Type*) [CommRing R] {A : Type*} [CommRing A] [Algebra R A]
    (s : A) : SymmetricFunction R →ₐ[R] A :=
  (MvPolynomial.aeval fun _ : Fin 1 ↦ s).comp (SymmetricFunction.specialization R 1)

theorem evalAtAlgHom_def (R : Type*) [CommRing R] {A : Type*} [CommRing A] [Algebra R A]
    (s : A) : evalAtAlgHom R s =
      (MvPolynomial.aeval fun _ : Fin 1 ↦ s).comp (SymmetricFunction.specialization R 1) := (rfl)

/-- Single-variable negated-alphabet specialization `f ↦ f[-z]` into
`LaurentPolynomial (SymmetricFunction R)`. -/
noncomputable def evalNegZAlgHom (R : Type*) [CommRing R] :
    SymmetricFunction R →ₐ[R] LaurentPolynomial (SymmetricFunction R) :=
  (evalZAlgHom R).comp (antipodeAlgEquiv R).toAlgHom

theorem evalNegZAlgHom_def (R : Type*) [CommRing R] :
    evalNegZAlgHom R = (evalZAlgHom R).comp (antipodeAlgEquiv R).toAlgHom := (rfl)

section CommRingSingleVar
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

@[simp] theorem laurentCAlgHom_apply (g : SymmetricFunction R) :
    laurentCAlgHom R g = LaurentPolynomial.C g := by
  let ψ : SymmetricFunction R →ₐ[R] LaurentPolynomial (SymmetricFunction R) :=
    { LaurentPolynomial.C with commutes' := fun _ ↦ rfl }
  have h : laurentCAlgHom R = ψ := SymmetricFunction.algHom_ext_hsymm fun r ↦ by
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      have hp := plethysticAddZ_of_stableHsymm (R := R) (r + 1)
      rw [plethysticAddZ_def, plethysmAdd_of_stableHsymm_eq_sum_range,
        Finset.sum_range_succ (n := r + 1), Finset.sum_range_succ (n := r + 1)] at hp
      have hpre : (∑ x ∈ Finset.range (r + 1),
          laurentCAlgHom R (DirectSum.of _ x (stableHsymm R x)) *
            evalZAlgHom R (DirectSum.of _ (r + 1 - x) (stableHsymm R (r + 1 - x)))) =
          ∑ x ∈ Finset.range (r + 1), LaurentPolynomial.C (DirectSum.of _ x (stableHsymm R x)) *
            LaurentPolynomial.T ((r + 1 - x : ℕ) : ℤ) := Finset.sum_congr rfl fun x hx ↦ by
        rw [evalZAlgHom_of_stableHsymm]; rcases x with _ | m
        · simp [stableHsymm_zero, of_stableSymmetricOne]
        · rw [ih m (by rw [Finset.mem_range] at hx; omega)]; rfl
      rw [hpre, Nat.sub_self, evalZAlgHom_of_stableHsymm, Nat.cast_zero, LaurentPolynomial.T_zero,
        mul_one, mul_one] at hp
      exact add_left_cancel hp
  exact DFunLike.congr_fun h g

theorem evalZAlgHom_eq_evalAtAlgHom : evalZAlgHom R =
    evalAtAlgHom R (LaurentPolynomial.T 1 : LaurentPolynomial (SymmetricFunction R)) := by
  rw [evalZAlgHom_def, evalAtAlgHom_def]

@[simp, grind =] theorem evalAtAlgHom_of_stablePsum (s : A) {m : ℕ} (hm : m ≠ 0) :
    evalAtAlgHom R s (DirectSum.of _ m (stablePsum R hm)) = s ^ m := by
  rw [evalAtAlgHom_def, AlgHom.comp_apply, SymmetricFunction.specialization_of,
    coe_stableSymmetricProj_stablePsum, psum, map_sum, Fin.sum_univ_one, map_pow,
    MvPolynomial.aeval_X]

@[simp, grind =] theorem evalAtAlgHom_of_stableHsymm (s : A) (n : ℕ) :
    evalAtAlgHom R s (DirectSum.of _ n (stableHsymm R n)) = s ^ n := by
  rw [evalAtAlgHom_def, AlgHom.comp_apply, SymmetricFunction.specialization_of,
    coe_stableSymmetricProj_stableHsymm]
  simpa only [PowerSeries.coeff_mk, Fin.prod_univ_one] using
    congrArg (PowerSeries.coeff n) (mk_aeval_hsymm_eq_prod_mk_pow (R := R) (fun _ : Fin 1 ↦ s))

@[simp, grind =] theorem evalAtAlgHom_of_stableEsymm (s : A) (n : ℕ) :
    evalAtAlgHom R s (DirectSum.of _ n (stableEsymm R n)) =
      if n = 0 then 1 else if n = 1 then s else 0 := by
  rcases n with _ | _ | k
  · simp [stableEsymm_zero, of_stableSymmetricOne]
  · simp [show stableEsymm R 1 = stableHsymm R 1 from stableSymmetricSubmodule_ext fun _ ↦
      Subtype.ext (by simp [coe_stableSymmetricProj_stableEsymm,
        coe_stableSymmetricProj_stableHsymm])]
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_eq_right]
    rw [evalAtAlgHom_def, AlgHom.comp_apply, SymmetricFunction.specialization_of,
      coe_stableSymmetricProj_stableEsymm, esymm,
      Finset.powersetCard_eq_empty.mpr (by simp), Finset.sum_empty, map_zero]

@[simp, grind =] theorem evalZAlgHom_of_stableEsymm (n : ℕ) :
    evalZAlgHom R (DirectSum.of _ n (stableEsymm R n)) =
      if n = 0 then 1 else if n = 1 then LaurentPolynomial.T 1 else 0 := by
  rw [evalZAlgHom_eq_evalAtAlgHom, evalAtAlgHom_of_stableEsymm]

/-- Single-variable evaluation `q_m[s]` for `s : A`. -/
theorem evalAtAlgHom_qGen (s : A) (t : R) (m : ℤ) :
    evalAtAlgHom R s (qGen R t m) =
      if m < 0 then 0 else if m = 0 then 1 else (1 - t) • s ^ m.toNat := by
  by_cases hm_neg : m < 0
  · simp [hm_neg]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm_neg]
    by_cases hm0 : m = 0
    · subst hm0; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm0, qGen_def,
        ite_eq_left_iff.mpr fun h ↦ absurd (not_le.mp h) hm_neg, map_sum]
      have hm_pos : 1 ≤ m.toNat := by omega
      have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (m.toNat + 1) := fun k hk ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk; rw [Finset.mem_range]; omega
      rw [← Finset.sum_subset hsub (fun k _ hk ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [evalAtAlgHom_of_stableEsymm, hk.1, hk.2]), Finset.sum_pair zero_ne_one]
      simp only [pow_zero, one_smul, map_mul, evalAtAlgHom_of_stableHsymm,
        evalAtAlgHom_of_stableEsymm, ↓reduceIte, Nat.sub_zero, mul_one, pow_one, one_ne_zero,
        map_smul]
      rw [← pow_succ, Nat.sub_add_cancel hm_pos, sub_smul, one_smul, neg_smul, sub_eq_add_neg]

/-- Single-variable evaluation `b_m[s]` for `s : A`. -/
theorem evalAtAlgHom_bGen (s : A) (t : R) (m : ℤ) :
    evalAtAlgHom R s (bGen R t m) = if m < 0 then 0 else if m = 0 then 1
        else ((-t) ^ (m.toNat - 1) * (1 - t)) • s ^ m.toNat := by
  by_cases hm_neg : m < 0
  · simp [hm_neg]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm_neg]
    by_cases hm0 : m = 0
    · subst hm0; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm0, bGen_def,
        ite_eq_left_iff.mpr fun h ↦ absurd (not_le.mp h) hm_neg, map_sum]
      have hm_pos : 1 ≤ m.toNat := by omega
      have hsub : ({m.toNat - 1, m.toNat} : Finset ℕ) ⊆ Finset.range (m.toNat + 1) :=
        fun k hk ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk; rw [Finset.mem_range]; omega
      rw [← Finset.sum_subset hsub (fun k hk hnk ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnk
        rw [Finset.mem_range] at hk
        simp [evalAtAlgHom_of_stableEsymm, show m.toNat - k ≠ 0 by omega,
          show m.toNat - k ≠ 1 by omega]), Finset.sum_pair (by omega)]
      simp only [map_smul, map_mul, evalAtAlgHom_of_stableEsymm, evalAtAlgHom_of_stableHsymm,
        show m.toNat - (m.toNat - 1) = 1 by omega, one_ne_zero, ↓reduceIte, Nat.sub_self, one_mul]
      rw [mul_comm s, ← pow_succ, Nat.sub_add_cancel hm_pos, ← add_smul]; congr 1
      rw [show (-t) ^ m.toNat = (-t) ^ (m.toNat - 1) * (-t) by
        rw [← pow_succ, Nat.sub_add_cancel hm_pos]]; ring

/-- Single-variable Laurent plethysm `q_m[z]`: `1` (`m = 0`), `(1 - t) z^m` (`m > 0`), `0`
else. -/
theorem evalZAlgHom_qGen (t : R) (m : ℤ) : evalZAlgHom R (qGen R t m) =
    if m < 0 then 0 else if m = 0 then 1 else (1 - t) • LaurentPolynomial.T m := by
  rw [evalZAlgHom_eq_evalAtAlgHom, evalAtAlgHom_qGen]
  split_ifs with hm1 _ <;>
    [rfl; rfl; rw [LaurentPolynomial.T_pow, mul_one, Int.toNat_of_nonneg (not_lt.mp hm1)]]

/-- Single-variable Laurent plethysm `b_m[z]`: `1` (`m = 0`), `(-t)^{m-1} (1 - t) z^m`
(`m > 0`), `0` else. -/
theorem evalZAlgHom_bGen (t : R) (m : ℤ) : evalZAlgHom R (bGen R t m) =
    if m < 0 then 0 else if m = 0 then 1
      else ((-t) ^ (m.toNat - 1) * (1 - t)) • LaurentPolynomial.T m := by
  rw [evalZAlgHom_eq_evalAtAlgHom, evalAtAlgHom_bGen]
  split_ifs with hm1 _ <;>
    [rfl; rfl; rw [LaurentPolynomial.T_pow, mul_one, Int.toNat_of_nonneg (not_lt.mp hm1)]]

/-- Plethystic negation `q_n[-X] = (-1)^n b_n[X]` via the Hopf antipode. -/
@[simp, grind =] theorem antipodeAlgEquiv_qGen (t : R) (n : ℤ) :
    antipodeAlgEquiv R (qGen R t n) = (-1 : R) ^ n.natAbs • bGen R t n := by
  by_cases hn : n < 0
  · simp [hn]
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hn)
    rw [qGen_eq_of, antipodeAlgEquiv_of, ← SymmetricFunction.omega_of, ← qGen_eq_of, omega_qGen,
      Int.natAbs_natCast]

/-- Plethystic negation `b_n[-X] = (-1)^n q_n[X]` via the Hopf antipode. -/
@[simp, grind =] theorem antipodeAlgEquiv_bGen (t : R) (n : ℤ) :
    antipodeAlgEquiv R (bGen R t n) = (-1 : R) ^ n.natAbs • qGen R t n := by
  by_cases hn : n < 0
  · simp [hn]
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hn)
    rw [bGen_eq_of, antipodeAlgEquiv_of, ← SymmetricFunction.omega_of, ← bGen_eq_of, omega_bGen,
      Int.natAbs_natCast]

/-- Single-variable plethystic sign duality `q_m[-z] = (-1)^m b_m[z]`. -/
theorem evalNegZAlgHom_qGen (t : R) (m : ℤ) :
    evalNegZAlgHom R (qGen R t m) = (-1 : R) ^ m.natAbs • evalZAlgHom R (bGen R t m) := by
  rw [evalNegZAlgHom_def, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, antipodeAlgEquiv_qGen,
    map_smul]

/-- Single-variable plethystic sign duality `b_m[-z] = (-1)^m q_m[z]`. -/
theorem evalNegZAlgHom_bGen (t : R) (m : ℤ) :
    evalNegZAlgHom R (bGen R t m) = (-1 : R) ^ m.natAbs • evalZAlgHom R (qGen R t m) := by
  rw [evalNegZAlgHom_def, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, antipodeAlgEquiv_bGen,
    map_smul]

end CommRingSingleVar
end SingleVarPlethysm

/-! ### 2. Hopf duality for Hall adjoints and generating-series algebra homomorphisms -/

section AdjointHopfDuality
variable {R : Type*} [CommRing R]

/-- `symAdjoint` of a degree-`k` homogeneous element vanishes on degree `N < k`. -/
theorem symAdjoint_of_of_gt {k N : ℕ} (hk : N < k) (f : stableSymmetricSubmodule R k)
    (g : stableSymmetricSubmodule R N) :
    symAdjoint R (DirectSum.of _ k f) (DirectSum.of _ N g) = 0 := by
  symm; refine eq_symAdjoint_iff.mpr fun h ↦ ?_; rw [map_zero, LinearMap.zero_apply]
  induction h using DirectSum.induction_on with
  | zero => simp
  | add _ _ hh₁ hh₂ => rw [mul_add, map_add, ← hh₁, ← hh₂, add_zero]
  | of m _ => rw [DirectSum.of_mul_of, SymmetricFunction.hallInner_of_ne (by omega)]

/-- Upper degree bound of an element `g : SymmetricFunction R`. -/
noncomputable def symDegBound (g : SymmetricFunction R) : ℕ :=
  (@DFinsupp.support ℕ (fun m ↦ stableSymmetricSubmodule R m) inferInstance inferInstance
    (fun _ x ↦ Classical.dec (x ≠ 0)) g).sup id

theorem symDegBound_def (g : SymmetricFunction R) :
    symDegBound g = (@DFinsupp.support ℕ (fun m ↦ stableSymmetricSubmodule R m)
      inferInstance inferInstance (fun _ x ↦ Classical.dec (x ≠ 0)) g).sup id := (rfl)

/-- Every homogeneous component strictly above `symDegBound g` vanishes. -/
theorem symDegBound_apply_eq_zero_of_lt {g : SymmetricFunction R} {m : ℕ}
    (hm : symDegBound g < m) : g m = 0 := by
  classical
  have heq : symDegBound g = g.support.sup id := by rw [symDegBound_def]; congr 2
  by_contra hne
  have hsup : m ≤ g.support.sup id := Finset.le_sup (f := id) (DFinsupp.mem_support_iff.mpr hne)
  omega

/-- Bound criterion `symDegBound g ≤ N` when all components above `N` vanish. -/
theorem symDegBound_le_of_forall {g : SymmetricFunction R} {N : ℕ}
    (h : ∀ m, N < m → g m = 0) : symDegBound g ≤ N := by
  classical
  have heq : symDegBound g = g.support.sup id := by rw [symDegBound_def]; congr 2
  rw [heq]
  exact Finset.sup_le fun m hm ↦ not_lt.mp fun hlt ↦ (DFinsupp.mem_support_iff.mp hm) (h m hlt)

theorem symDegBound_smul_le (c : R) (g : SymmetricFunction R) :
    symDegBound (c • g) ≤ symDegBound g :=
  symDegBound_le_of_forall fun _ hm ↦ by
    rw [DirectSum.smul_apply, symDegBound_apply_eq_zero_of_lt hm, smul_zero]

theorem symDegBound_add_le (g h : SymmetricFunction R) :
    symDegBound (g + h) ≤ max (symDegBound g) (symDegBound h) :=
  symDegBound_le_of_forall fun _ hm ↦ by
    rw [DirectSum.add_apply,
      symDegBound_apply_eq_zero_of_lt (lt_of_le_of_lt (le_max_left _ _) hm),
      symDegBound_apply_eq_zero_of_lt (lt_of_le_of_lt (le_max_right _ _) hm), add_zero]

theorem symDegBound_of (n : ℕ) (f : stableSymmetricSubmodule R n) :
    symDegBound (DirectSum.of _ n f) ≤ n :=
  symDegBound_le_of_forall fun _ hm ↦ DirectSum.of_eq_of_ne _ _ _ (by omega)

/-- `symAdjoint` by a degree-`k` element vanishes on `g` for all `k > symDegBound g`. -/
theorem symAdjoint_of_eq_zero_of_degBound_lt (g : SymmetricFunction R) {k : ℕ}
    (hk : symDegBound g < k) (f : stableSymmetricSubmodule R k) :
    symAdjoint R (DirectSum.of _ k f) g = 0 := by
  classical
  have heq : symDegBound g = g.support.sup id := by rw [symDegBound_def]; congr 2
  have hsup : g.support.sup id < k := heq ▸ hk
  rw [← DirectSum.sum_support_of g, map_sum]
  exact Finset.sum_eq_zero fun N hN ↦
    symAdjoint_of_of_gt (lt_of_le_of_lt (Finset.le_sup (f := id) hN) hsup) f (g N)

/-- Extending a finite graded-adjoint sum beyond `symDegBound G` leaves its value unchanged. -/
theorem sum_symAdjoint_of_eq_of_le {A : Type*} [AddCommMonoid A] (G : SymmetricFunction R)
    (f : (m : ℕ) → stableSymmetricSubmodule R m) (φ : ℕ → SymmetricFunction R → A)
    (h0 : ∀ m, φ m 0 = 0) {N : ℕ} (hN : symDegBound G ≤ N) :
    (∑ m ∈ Finset.range (symDegBound G + 1), φ m (symAdjoint R (DirectSum.of _ m (f m)) G)) =
      ∑ m ∈ Finset.range (N + 1), φ m (symAdjoint R (DirectSum.of _ m (f m)) G) :=
  Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hN)) fun m _ hnm ↦ by
    rw [symAdjoint_of_eq_zero_of_degBound_lt G (by rw [Finset.mem_range] at hnm; omega), h0]

variable (R) in
/-- Product Hall inner product `⟨x₁ ⊗ y₁, x₂ ⊗ y₂⟩ = ⟨x₁, x₂⟩_0 ⟨y₁, y₂⟩_0` on `BiSym R`. -/
noncomputable def biHallInner : BiSym R →ₗ[R] BiSym R →ₗ[R] R :=
  TensorProduct.lift
    { toFun := fun x₁ ↦
        { toFun := fun y₁ ↦
            TensorProduct.lift
              { toFun := fun x₂ ↦
                  { toFun := fun y₂ ↦
                      SymmetricFunction.hallInner R x₁ x₂ * SymmetricFunction.hallInner R y₁ y₂
                    map_add' := fun _ _ ↦ by simp [mul_add]
                    map_smul' := fun _ _ ↦ by simp [mul_left_comm] }
                map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [add_mul]
                map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [mul_assoc] }
          map_add' := fun _ _ ↦ TensorProduct.ext' fun _ _ ↦ by simp [mul_add]
          map_smul' := fun _ _ ↦ TensorProduct.ext' fun _ _ ↦ by simp [mul_left_comm] }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ TensorProduct.ext' fun _ _ ↦ by simp [add_mul]
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ TensorProduct.ext' fun _ _ ↦ by
        simp [mul_assoc] }

/-- Evaluation of `biHallInner` on pure tensors. -/
theorem biHallInner_tmul (x₁ y₁ x₂ y₂ : SymmetricFunction R) :
    biHallInner R (x₁ ⊗ₜ[R] y₁) (x₂ ⊗ₜ[R] y₂) =
      SymmetricFunction.hallInner R x₁ x₂ * SymmetricFunction.hallInner R y₁ y₂ := by
  simp [biHallInner]

private theorem hallInner_stableSchur_mul_stableSchur_eq_zero_of_not_le {n a b : ℕ}
    (lam : n.Partition) (ρ : a.Partition) (ν : b.Partition)
    (hρ : ¬ ofPartition ρ ≤ ofPartition lam) :
    SymmetricFunction.hallInner R (DirectSum.of _ n (stableSchur R lam))
      (DirectSum.of _ a (stableSchur R ρ) * DirectSum.of _ b (stableSchur R ν)) = 0 := by
  obtain rfl | hne := eq_or_ne n (a + b)
  · rw [DirectSum.of_mul_of, SymmetricFunction.hallInner_of_same, stableHallInner_comm,
      stableHallInner_stableSchur_right, stableSchurBasis_repr_apply (le_rfl : a + b ≤ a + b)]
    have hsub : stableSymmetricProj R (a + b) (a + b)
        (GradedMonoid.GMul.mul (A := fun m ↦ stableSymmetricSubmodule R m)
          (stableSchur R ρ) (stableSchur R ν)) =
        ∑ κ : (a + b).Partition,
          (Nat.card (LRTableau (ofPartition ρ) (ofPartition κ) (ofPartition ν)) : R) •
            schurPolyBasis (Fin (a + b)) R (a + b)
              (partitionEquivSchurIndex (Fin (a + b)) (a + b) (by simp) κ) := Subtype.ext <| by
      simp only [Submodule.coe_sum, Submodule.coe_smul, gMul_mul_stableSymmetricSubmodule,
        coe_stableSymmetricProj_stableSymmetricMul, coe_stableSymmetricProj_stableSchur,
        schurPoly_eq_rename, rename_diagramSchurPoly, coe_schurPolyBasis,
        partitionEquivSchurIndex_apply]
      have hlr := diagramSchurPoly_mul_diagramSchurPoly_eq_sum_natCard_lrTableau
        (R := R) (N := a + b) (ofPartition ρ) (ofPartition ν)
      rw [card_ofPartition, card_ofPartition] at hlr; simpa [Nat.cast_smul_eq_nsmul] using hlr
    let idx := partitionEquivSchurIndex (Fin (a + b)) (a + b) (by simp) lam
    change (Finsupp.lapply idx : (_ →₀ R) →ₗ[R] R)
      ((schurPolyBasis (Fin (a + b)) R (a + b)).repr _) = 0
    rw [hsub, map_sum, map_sum, Finset.sum_eq_single lam]
    · rw [map_smul, Module.Basis.repr_self, map_smul, Finsupp.lapply_apply,
        Finsupp.single_eq_same, smul_eq_mul, mul_one]
      have : IsEmpty (LRTableau (ofPartition ρ) (ofPartition lam) (ofPartition ν)) :=
        ⟨fun T ↦ hρ T.1.le⟩
      simp
    · intro κ _ hκ
      rw [map_smul, Module.Basis.repr_self, map_smul, Finsupp.lapply_apply,
        Finsupp.single_eq_of_ne
          (fun h ↦ hκ ((partitionEquivSchurIndex _ _ _).injective h).symm), smul_zero]
    · intro hmem; exact absurd (Finset.mem_univ lam) hmem
  · rw [DirectSum.of_mul_of, SymmetricFunction.hallInner_of_ne hne]

private theorem of_shapePartition_ofPartition {n : ℕ} (μ : n.Partition) :
    (DirectSum.of (fun m ↦ stableSymmetricSubmodule R m) (ofPartition μ).card
      (stableSchur R (shapePartition (ofPartition μ))) : SymmetricFunction R) =
      DirectSum.of _ n (stableSchur R μ) :=
  SymmetricFunction.ext_specialization fun d ↦ by
    rw [SymmetricFunction.specialization_of, SymmetricFunction.specialization_of,
      coe_stableSymmetricProj_stableSchur, coe_stableSymmetricProj_stableSchur,
      schurPoly_eq_rename, schurPoly_eq_rename, ofPartition_shapePartition]

private theorem hallInner_stableSchur_comul_tmul {n a b : ℕ}
    (lam : n.Partition) (ρ : a.Partition) (ν : b.Partition) :
    SymmetricFunction.hallInner R (DirectSum.of _ n (stableSchur R lam))
      (DirectSum.of _ a (stableSchur R ρ) * DirectSum.of _ b (stableSchur R ν)) =
      biHallInner R (Bialgebra.comulAlgHom R (SymmetricFunction R)
        (DirectSum.of _ n (stableSchur R lam)))
        (DirectSum.of _ a (stableSchur R ρ) ⊗ₜ[R] DirectSum.of _ b (stableSchur R ν)) := by
  rw [Bialgebra.comulAlgHom_apply, comul_of_stableSchur, map_sum, LinearMap.sum_apply]
  simp_rw [biHallInner_tmul]
  by_cases hρ : ofPartition ρ ≤ ofPartition lam
  · rw [Finset.sum_eq_single (ofPartition ρ)]
    · rw [of_shapePartition_ofPartition, SymmetricFunction.hallInner_of_same,
        stableHallInner_stableSchur, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul,
        SymmetricFunction.hallInner_of_stableSkewSchur_left hρ,
        of_shapePartition_ofPartition, of_shapePartition_ofPartition]
    · intro μ _ hne
      have hzero : SymmetricFunction.hallInner R
          (DirectSum.of _ μ.card (stableSchur R (shapePartition μ)))
          (DirectSum.of _ a (stableSchur R ρ)) = 0 := by
        obtain rfl | hcard := eq_or_ne μ.card a
        · rw [SymmetricFunction.hallInner_of_same, stableHallInner_stableSchur]
          refine ite_eq_right_iff.mpr fun heq ↦ False.elim (hne ?_)
          have := congrArg ofPartition heq; rwa [ofPartition_shapePartition] at this
        · exact SymmetricFunction.hallInner_of_ne hcard _ _
      rw [hzero, zero_mul]
    · intro hmem; exact absurd (YoungDiagram.mem_subdiagrams.mpr hρ) hmem
  · rw [hallInner_stableSchur_mul_stableSchur_eq_zero_of_not_le lam ρ ν hρ]
    refine (Finset.sum_eq_zero fun μ hμ ↦ ?_).symm
    have hzero : SymmetricFunction.hallInner R
        (DirectSum.of _ μ.card (stableSchur R (shapePartition μ)))
        (DirectSum.of _ a (stableSchur R ρ)) = 0 := by
      obtain rfl | hcard := eq_or_ne μ.card a
      · rw [SymmetricFunction.hallInner_of_same, stableHallInner_stableSchur]
        refine ite_eq_right_iff.mpr fun heq ↦ False.elim (hρ ?_)
        have := congrArg ofPartition heq; rw [ofPartition_shapePartition] at this
        rw [← this]; exact YoungDiagram.mem_subdiagrams.mp hμ
      · exact SymmetricFunction.hallInner_of_ne hcard _ _
    rw [hzero, zero_mul]

private theorem hallInner_stableSchur_comul_of_of {n a b : ℕ} (lam : n.Partition)
    (g₀ : stableSymmetricSubmodule R a) (h₀ : stableSymmetricSubmodule R b) :
    SymmetricFunction.hallInner R (DirectSum.of _ n (stableSchur R lam))
      (DirectSum.of _ a g₀ * DirectSum.of _ b h₀) =
      biHallInner R (Bialgebra.comulAlgHom R (SymmetricFunction R)
        (DirectSum.of _ n (stableSchur R lam)))
        (DirectSum.of _ a g₀ ⊗ₜ[R] DirectSum.of _ b h₀) := by
  let s : SymmetricFunction R := DirectSum.of _ n (stableSchur R lam)
  let z : BiSym R := Bialgebra.comulAlgHom R (SymmetricFunction R) s
  change SymmetricFunction.hallInner R s (DirectSum.of _ a g₀ * DirectSum.of _ b h₀) =
    biHallInner R z (DirectSum.of _ a g₀ ⊗ₜ[R] DirectSum.of _ b h₀)
  rw [← (stableSchurBasis R a).sum_repr g₀, map_sum, Finset.sum_mul, TensorProduct.sum_tmul,
    map_sum, map_sum]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  rw [stableSchurBasis_apply, DirectSum.of_smul, smul_mul_assoc, map_smul,
    ← TensorProduct.smul_tmul', map_smul]; refine congrArg (_ • ·) ?_
  rw [← (stableSchurBasis R b).sum_repr h₀, map_sum, Finset.mul_sum, TensorProduct.tmul_sum,
    map_sum, map_sum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [stableSchurBasis_apply, DirectSum.of_smul, mul_smul_comm, map_smul,
    TensorProduct.tmul_smul, map_smul]
  exact congrArg (_ • ·) (hallInner_stableSchur_comul_tmul lam ρ ν)

private theorem hallInner_stableSchur_comul_right {n : ℕ} (lam : n.Partition)
    (g h : SymmetricFunction R) :
    SymmetricFunction.hallInner R (DirectSum.of _ n (stableSchur R lam)) (g * h) =
      biHallInner R (Bialgebra.comulAlgHom R (SymmetricFunction R)
        (DirectSum.of _ n (stableSchur R lam))) (g ⊗ₜ[R] h) := by
  induction g using DirectSum.induction_on with
  | zero => rw [zero_mul, map_zero, zero_tmul, map_zero]
  | add _ _ hg₁ hg₂ => rw [add_mul, map_add, add_tmul, map_add, hg₁, hg₂]
  | of a g₀ =>
    induction h using DirectSum.induction_on with
    | zero => rw [mul_zero, map_zero, tmul_zero, map_zero]
    | add _ _ hh₁ hh₂ => rw [mul_add, map_add, tmul_add, map_add, hh₁, hh₂]
    | of b h₀ => exact hallInner_stableSchur_comul_of_of lam g₀ h₀

/-- Hopf duality relating the Hall inner product of a product to the comultiplication pairing. -/
theorem hallInner_mul_eq_biHallInner_comul (f g h : SymmetricFunction R) :
    SymmetricFunction.hallInner R f (g * h) =
      biHallInner R (Bialgebra.comulAlgHom R (SymmetricFunction R) f) (g ⊗ₜ[R] h) := by
  induction f using DirectSum.induction_on with
  | zero => simp
  | add _ _ hf₁ hf₂ => simp only [map_add, LinearMap.add_apply, hf₁, hf₂]
  | of n f₀ =>
    rw [← (stableSchurBasis R n).sum_repr f₀, map_sum, map_sum, map_sum, map_sum,
      LinearMap.sum_apply, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    rw [stableSchurBasis_apply, DirectSum.of_smul, map_smul, LinearMap.smul_apply,
      map_smul, map_smul, LinearMap.smul_apply]
    exact congrArg (_ • ·) (hallInner_stableSchur_comul_right lam g h)

/-- Coproduct rule `⟨h_n, G * H⟩_0 = ∑_{r+s=n} ⟨h_r, G⟩_0 ⟨h_s, H⟩_0`. -/
theorem hallInner_stableHsymm_mul (n : ℕ) (G H : SymmetricFunction R) :
    SymmetricFunction.hallInner R (DirectSum.of _ n (stableHsymm R n)) (G * H) =
      ∑ p ∈ Finset.antidiagonal n,
        SymmetricFunction.hallInner R (DirectSum.of _ p.1 (stableHsymm R p.1)) G *
          SymmetricFunction.hallInner R (DirectSum.of _ p.2 (stableHsymm R p.2)) H := by
  rw [hallInner_mul_eq_biHallInner_comul, Bialgebra.comulAlgHom_apply, comul_of_stableHsymm,
    map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ biHallInner_tmul _ _ _ _

/-- Coproduct rule `⟨e_n, G * H⟩_0 = ∑_{r+s=n} ⟨e_r, G⟩_0 ⟨e_s, H⟩_0`. -/
theorem hallInner_stableEsymm_mul (n : ℕ) (G H : SymmetricFunction R) :
    SymmetricFunction.hallInner R (DirectSum.of _ n (stableEsymm R n)) (G * H) =
      ∑ p ∈ Finset.antidiagonal n,
        SymmetricFunction.hallInner R (DirectSum.of _ p.1 (stableEsymm R p.1)) G *
          SymmetricFunction.hallInner R (DirectSum.of _ p.2 (stableEsymm R p.2)) H := by
  rw [hallInner_mul_eq_biHallInner_comul, Bialgebra.comulAlgHom_apply, comul_of_stableEsymm,
    map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ biHallInner_tmul _ _ _ _

/-- Leibniz / convolution rule `h_m^{⊥_0}(G * H) = ∑_{i+j=m} h_i^{⊥_0}(G) * h_j^{⊥_0}(H)`. -/
theorem symAdjoint_of_stableHsymm_mul (m : ℕ) (G H : SymmetricFunction R) :
    symAdjoint R (DirectSum.of _ m (stableHsymm R m)) (G * H) =
      ∑ p ∈ Finset.antidiagonal m,
        symAdjoint R (DirectSum.of _ p.1 (stableHsymm R p.1)) G *
          symAdjoint R (DirectSum.of _ p.2 (stableHsymm R p.2)) H := by
  symm; refine eq_symAdjoint_iff.mpr fun K ↦ ?_
  rw [map_sum, LinearMap.sum_apply]
  have hK (p : ℕ × ℕ) : SymmetricFunction.hallInner R
      (symAdjoint R (DirectSum.of _ p.1 (stableHsymm R p.1)) G *
        symAdjoint R (DirectSum.of _ p.2 (stableHsymm R p.2)) H) K =
      biHallInner R (Bialgebra.comulAlgHom R (SymmetricFunction R) K)
        (symAdjoint R (DirectSum.of _ p.1 (stableHsymm R p.1)) G ⊗ₜ[R]
          symAdjoint R (DirectSum.of _ p.2 (stableHsymm R p.2)) H) := by
    rw [SymmetricFunction.hallInner_comm, hallInner_mul_eq_biHallInner_comul]
  simp_rw [hK]
  have hcomul (z : BiSym R) :
      (∑ p ∈ Finset.antidiagonal m, biHallInner R z
        (symAdjoint R (DirectSum.of _ p.1 (stableHsymm R p.1)) G ⊗ₜ[R]
          symAdjoint R (DirectSum.of _ p.2 (stableHsymm R p.2)) H)) =
        biHallInner R (Bialgebra.comulAlgHom R (SymmetricFunction R)
            (DirectSum.of _ m (stableHsymm R m)) * z) (G ⊗ₜ[R] H) := by
    induction z using TensorProduct.inductionOn with
    | add _ _ hz₁ hz₂ =>
      simp only [map_add, LinearMap.add_apply, mul_add, Finset.sum_add_distrib, hz₁, hz₂]
    | tmul u v =>
      rw [Bialgebra.comulAlgHom_apply, comul_of_stableHsymm, Finset.sum_mul, map_sum,
        LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Algebra.TensorProduct.tmul_mul_tmul, biHallInner_tmul, biHallInner_tmul,
        SymmetricFunction.hallInner_comm u, hallInner_symAdjoint,
        SymmetricFunction.hallInner_comm G, SymmetricFunction.hallInner_comm v,
        hallInner_symAdjoint, SymmetricFunction.hallInner_comm H]
  rw [hcomul, ← map_mul, ← hallInner_mul_eq_biHallInner_comul, SymmetricFunction.hallInner_comm]

/-- Leibniz / convolution rule `e_m^{⊥_0}(G * H) = ∑_{i+j=m} e_i^{⊥_0}(G) * e_j^{⊥_0}(H)`. -/
theorem symAdjoint_of_stableEsymm_mul (m : ℕ) (G H : SymmetricFunction R) :
    symAdjoint R (DirectSum.of _ m (stableEsymm R m)) (G * H) =
      ∑ p ∈ Finset.antidiagonal m,
        symAdjoint R (DirectSum.of _ p.1 (stableEsymm R p.1)) G *
          symAdjoint R (DirectSum.of _ p.2 (stableEsymm R p.2)) H := by
  have h := congrArg (SymmetricFunction.omega R)
    (symAdjoint_of_stableHsymm_mul m (SymmetricFunction.omega R G) (SymmetricFunction.omega R H))
  rw [← symAdjoint_omega, omega_of_stableHsymm, ← map_mul, SymmetricFunction.omega_omega,
    map_sum] at h
  refine h.trans (Finset.sum_congr rfl fun p _ ↦ ?_)
  rw [map_mul, ← symAdjoint_omega, ← symAdjoint_omega, omega_of_stableHsymm,
    omega_of_stableHsymm, SymmetricFunction.omega_omega, SymmetricFunction.omega_omega]

/-- Derivation rule `p_m^{⊥_0}(G * H) = p_m^{⊥_0}(G) * H + G * p_m^{⊥_0}(H)` for `m ≠ 0`. -/
theorem symAdjoint_of_stablePsum_mul {m : ℕ} (hm : m ≠ 0) (G H : SymmetricFunction R) :
    symAdjoint R (DirectSum.of _ m (stablePsum R hm)) (G * H) =
      symAdjoint R (DirectSum.of _ m (stablePsum R hm)) G * H +
        G * symAdjoint R (DirectSum.of _ m (stablePsum R hm)) H := by
  let pm : SymmetricFunction R := DirectSum.of _ m (stablePsum R hm)
  symm; refine eq_symAdjoint_iff.mpr fun K ↦ ?_
  change SymmetricFunction.hallInner R (symAdjoint R pm G * H + G * symAdjoint R pm H) K =
    SymmetricFunction.hallInner R (G * H) (pm * K)
  rw [map_add, LinearMap.add_apply, SymmetricFunction.hallInner_comm (symAdjoint R pm G * H),
    SymmetricFunction.hallInner_comm (G * symAdjoint R pm H),
    hallInner_mul_eq_biHallInner_comul, hallInner_mul_eq_biHallInner_comul]
  have hcomul (z : BiSym R) :
      biHallInner R z (symAdjoint R pm G ⊗ₜ[R] H) + biHallInner R z (G ⊗ₜ[R] symAdjoint R pm H) =
        biHallInner R (Bialgebra.comulAlgHom R (SymmetricFunction R) pm * z) (G ⊗ₜ[R] H) := by
    induction z using TensorProduct.inductionOn with
    | add _ _ hz₁ hz₂ =>
      simp only [map_add, LinearMap.add_apply, mul_add]; rw [← hz₁, ← hz₂]; ring
    | tmul u v =>
      have hpm : Bialgebra.comulAlgHom R (SymmetricFunction R) pm = pm ⊗ₜ[R] 1 + 1 ⊗ₜ[R] pm :=
        comul_of_stablePsum R hm
      rw [hpm, add_mul, map_add, LinearMap.add_apply, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, one_mul, biHallInner_tmul, biHallInner_tmul,
        biHallInner_tmul, biHallInner_tmul, SymmetricFunction.hallInner_comm u,
        hallInner_symAdjoint, SymmetricFunction.hallInner_comm G,
        SymmetricFunction.hallInner_comm v (symAdjoint R pm H), hallInner_symAdjoint,
        SymmetricFunction.hallInner_comm H]
  rw [hcomul, ← map_mul, ← hallInner_mul_eq_biHallInner_comul, SymmetricFunction.hallInner_comm]

/-- Action of `h_k^{⊥_0}` on `h_n`: `h_{n - k}` when `k ≤ n`, and `0` when `k > n`. -/
theorem symAdjoint_of_stableHsymm_stableHsymm (k n : ℕ) :
    symAdjoint R (DirectSum.of _ k (stableHsymm R k)) (DirectSum.of _ n (stableHsymm R n)) =
      if k ≤ n then DirectSum.of _ (n - k) (stableHsymm R (n - k)) else 0 := by
  symm; refine eq_symAdjoint_iff.mpr fun H ↦ ?_; rw [hallInner_stableHsymm_mul]
  by_cases hkn : k ≤ n
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hkn h, Finset.sum_eq_single (k, n - k)]
    · rw [SymmetricFunction.hallInner_of_same,
        show stableHsymm R k = stableSchur R (Nat.Partition.indiscrete k) from
          stableSymmetricSubmodule_ext fun _ ↦ Subtype.ext (by simp),
        stableHallInner_stableSchur]; simp
    · intro p hp hne
      rw [SymmetricFunction.hallInner_of_ne
        (fun h1 ↦ hne (Prod.ext h1 (by have := Finset.mem_antidiagonal.mp hp; omega))), zero_mul]
    · intro hmem; exact absurd (Finset.mem_antidiagonal.mpr (Nat.add_sub_of_le hkn)) hmem
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkn, map_zero, LinearMap.zero_apply]
    refine (Finset.sum_eq_zero fun p hp ↦ ?_).symm
    rw [SymmetricFunction.hallInner_of_ne (by have := Finset.mem_antidiagonal.mp hp; omega),
      zero_mul]

/-- Action of `e_k^{⊥_0}` on `e_n`: `e_{n - k}` when `k ≤ n`, and `0` when `k > n`. -/
theorem symAdjoint_of_stableEsymm_stableEsymm (k n : ℕ) :
    symAdjoint R (DirectSum.of _ k (stableEsymm R k)) (DirectSum.of _ n (stableEsymm R n)) =
      if k ≤ n then DirectSum.of _ (n - k) (stableEsymm R (n - k)) else 0 := by
  have h := congrArg (SymmetricFunction.omega R)
    (symAdjoint_of_stableHsymm_stableHsymm (R := R) k n)
  rw [← symAdjoint_omega, omega_of_stableHsymm, omega_of_stableHsymm] at h
  exact h.trans (by split_ifs <;> simp)

/-- Action of `e_k^{⊥_0}` on `h_n`: `h_n` (`k = 0`), `h_{n-1}` (`k = 1 ≤ n`), and `0` else. -/
theorem symAdjoint_of_stableEsymm_stableHsymm (k n : ℕ) :
    symAdjoint R (DirectSum.of _ k (stableEsymm R k)) (DirectSum.of _ n (stableHsymm R n)) =
      if k = 0 then DirectSum.of _ n (stableHsymm R n)
      else if k = 1 ∧ 1 ≤ n then DirectSum.of _ (n - 1) (stableHsymm R (n - 1)) else 0 := by
  rcases k with _ | _ | k
  · simp [stableEsymm_zero, of_stableSymmetricOne]
  · rw [show stableEsymm R 1 = stableHsymm R 1 from
      stableSymmetricSubmodule_ext fun _ ↦ Subtype.ext (by simp),
      symAdjoint_of_stableHsymm_stableHsymm]; simp
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_eq_right,
      false_and]
    symm; refine eq_symAdjoint_iff.mpr fun H ↦ ?_
    rw [map_zero, LinearMap.zero_apply, hallInner_stableHsymm_mul]
    refine (Finset.sum_eq_zero fun p _ ↦ ?_).symm
    by_cases hp1 : p.1 = k + 2
    · rw [hp1]
      have h0 : SymmetricFunction.hallInner R (DirectSum.of _ (k + 2) (stableHsymm R (k + 2)))
          (DirectSum.of _ (k + 2) (stableEsymm R (k + 2))) = 0 := by
        rw [SymmetricFunction.hallInner_of_same,
          show stableHsymm R (k + 2) = stableSchur R (Nat.Partition.indiscrete (k + 2)) from
            stableSymmetricSubmodule_ext fun _ ↦ Subtype.ext (by simp),
          show stableEsymm R (k + 2) = stableSchur R (Nat.Partition.ones (k + 2)) from
            stableSymmetricSubmodule_ext fun _ ↦ Subtype.ext (by simp),
          stableHallInner_stableSchur]
        refine ite_eq_right_iff.mpr fun heq ↦ ?_
        have hc := congrArg (fun μ : (k + 2).Partition ↦ μ.parts.card) heq
        rw [Nat.Partition.indiscrete_parts (by omega), Nat.Partition.ones_parts] at hc
        simp at hc
      rw [h0, zero_mul]
    · rw [SymmetricFunction.hallInner_of_ne hp1, zero_mul]

/-- Action of `h_k^{⊥_0}` on `e_n`: `e_n` (`k = 0`), `e_{n-1}` (`k = 1 ≤ n`), and `0` else. -/
theorem symAdjoint_of_stableHsymm_stableEsymm (k n : ℕ) :
    symAdjoint R (DirectSum.of _ k (stableHsymm R k)) (DirectSum.of _ n (stableEsymm R n)) =
      if k = 0 then DirectSum.of _ n (stableEsymm R n)
      else if k = 1 ∧ 1 ≤ n then DirectSum.of _ (n - 1) (stableEsymm R (n - 1)) else 0 := by
  have h := congrArg (SymmetricFunction.omega R)
    (symAdjoint_of_stableEsymm_stableHsymm (R := R) k n)
  rw [← symAdjoint_omega, omega_of_stableEsymm, omega_of_stableHsymm] at h
  exact h.trans (by split_ifs <;> simp)

private theorem cauchy_sum_eq_mul_sum {A : Type*} [CommSemiring A] (f g : ℕ → A)
    {M N K : ℕ} (hM : ∀ i, M < i → f i = 0) (hN : ∀ j, N < j → g j = 0) (hK : M + N ≤ K) :
    (∑ m ∈ Finset.range (K + 1), ∑ p ∈ Finset.antidiagonal m, f p.1 * g p.2) =
      (∑ i ∈ Finset.range (M + 1), f i) * (∑ j ∈ Finset.range (N + 1), g j) := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  let S := (Finset.range (K + 1)).sigma fun m ↦ Finset.antidiagonal m
  let P := Finset.range (M + 1) ×ˢ Finset.range (N + 1)
  let emb : (ℕ × ℕ) ↪ Σ _ : ℕ, ℕ × ℕ := ⟨fun p ↦ ⟨p.1 + p.2, p⟩, fun _ _ h ↦ by injection h⟩
  have hmap : P.map emb ⊆ S := fun ⟨m, a, b⟩ hm ↦ by
    rcases Finset.mem_map.mp hm with ⟨⟨i, j⟩, hij, h⟩; cases h
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hij
    exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp; omega),
      Finset.mem_antidiagonal.mpr rfl⟩
  rw [(Finset.sum_sigma (Finset.range (K + 1)) (fun m ↦ Finset.antidiagonal m)
      (fun x ↦ f x.2.1 * g x.2.2)).symm, ← Finset.sum_subset hmap fun ⟨m, a, b⟩ hmS hnm ↦ by
    have hm : a + b = m := Finset.mem_antidiagonal.mp (Finset.mem_sigma.mp hmS).2
    by_cases ha : a ≤ M
    · rw [hN b (by by_contra hnb; subst hm; exact hnm (Finset.mem_map.mpr
        ⟨(a, b), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
          Finset.mem_range.mpr (by omega)⟩, rfl⟩)), mul_zero]
    · rw [hM a (not_le.mp ha), zero_mul]]
  exact Finset.sum_map P emb fun x ↦ f x.2.1 * g x.2.2

variable (R) in
private noncomputable def symAdjointFamilyGen
    (fam : (m : ℕ) → stableSymmetricSubmodule R m) (hf0 : fam 0 = stableSymmetricOne R)
    (hmul : ∀ m (G H : SymmetricFunction R),
      symAdjoint R (DirectSum.of _ m (fam m)) (G * H) =
        ∑ p ∈ Finset.antidiagonal m, symAdjoint R (DirectSum.of _ p.1 (fam p.1)) G *
          symAdjoint R (DirectSum.of _ p.2 (fam p.2)) H)
    (s : LaurentPolynomial (SymmetricFunction R)) :
    SymmetricFunction R →ₐ[R] LaurentPolynomial (SymmetricFunction R) where
  toFun G := ∑ m ∈ Finset.range (symDegBound G + 1),
    LaurentPolynomial.C (symAdjoint R (DirectSum.of _ m (fam m)) G) * s ^ m
  map_one' := by
    have hb : symDegBound (1 : SymmetricFunction R) = 0 := Nat.eq_zero_of_le_zero <|
      symDegBound_le_of_forall fun m hm ↦ by
        rw [← of_stableSymmetricOne (R := R)]; exact DirectSum.of_eq_of_ne _ _ _ (by omega)
    rw [hb]; simp [hf0, of_stableSymmetricOne]
  map_mul' G H := by
    rw [sum_symAdjoint_of_eq_of_le (G * H) fam (fun m x ↦ LaurentPolynomial.C x * s ^ m)
      (fun _ ↦ by simp) (le_max_left (symDegBound (G * H)) (symDegBound G + symDegBound H))]
    have hexp (m : ℕ) :
        LaurentPolynomial.C (symAdjoint R (DirectSum.of _ m (fam m)) (G * H)) * s ^ m =
          ∑ p ∈ Finset.antidiagonal m,
            (LaurentPolynomial.C (symAdjoint R (DirectSum.of _ p.1 (fam p.1)) G) * s ^ p.1) *
              (LaurentPolynomial.C (symAdjoint R (DirectSum.of _ p.2 (fam p.2)) H) *
                s ^ p.2) := by
      rw [hmul, map_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun p hp ↦ by
        rw [← Finset.mem_antidiagonal.mp hp, pow_add, map_mul]; ring
    simp_rw [hexp]
    exact cauchy_sum_eq_mul_sum
      (fun i ↦ LaurentPolynomial.C (symAdjoint R (DirectSum.of _ i (fam i)) G) * s ^ i)
      (fun j ↦ LaurentPolynomial.C (symAdjoint R (DirectSum.of _ j (fam j)) H) * s ^ j)
      (fun i hi ↦ by rw [symAdjoint_of_eq_zero_of_degBound_lt G hi, map_zero, zero_mul])
      (fun j hj ↦ by rw [symAdjoint_of_eq_zero_of_degBound_lt H hj, map_zero, zero_mul])
      (le_max_right _ _)
  map_zero' := by
    have hb0 : symDegBound (0 : SymmetricFunction R) = 0 :=
      Nat.eq_zero_of_le_zero (symDegBound_le_of_forall fun _ _ ↦ rfl)
    rw [hb0]; simp
  map_add' G H := by
    let K := max (symDegBound (G + H)) (max (symDegBound G) (symDegBound H))
    have hK1 : symDegBound (G + H) ≤ K := le_max_left _ _
    have hK2 : symDegBound G ≤ K := (le_max_left _ _).trans (le_max_right _ _)
    have hK3 : symDegBound H ≤ K := (le_max_right _ _).trans (le_max_right _ _)
    rw [sum_symAdjoint_of_eq_of_le (G + H) fam (fun m x ↦ LaurentPolynomial.C x * s ^ m)
        (fun _ ↦ by simp) hK1,
      sum_symAdjoint_of_eq_of_le G fam (fun m x ↦ LaurentPolynomial.C x * s ^ m)
        (fun _ ↦ by simp) hK2,
      sum_symAdjoint_of_eq_of_le H fam (fun m x ↦ LaurentPolynomial.C x * s ^ m)
        (fun _ ↦ by simp) hK3, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_add, map_add, add_mul]
  commutes' r := by
    have hb : symDegBound (algebraMap R (SymmetricFunction R) r) = 0 :=
      Nat.eq_zero_of_le_zero <| symDegBound_le_of_forall fun m hm ↦ by
        rw [Algebra.algebraMap_eq_smul_one, ← of_stableSymmetricOne (R := R),
          DirectSum.smul_apply, DirectSum.of_eq_of_ne _ _ _ (by omega), smul_zero]
    rw [hb, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, hf0, of_stableSymmetricOne,
      symAdjoint_one, LinearMap.id_apply]; rfl

variable (R) in
/-- Generating-series algebra homomorphism `G ↦ ∑_{m ≥ 0} C(h_m^{⊥_0} G) * s^m`. -/
noncomputable def symAdjointHGen (s : LaurentPolynomial (SymmetricFunction R)) :
    SymmetricFunction R →ₐ[R] LaurentPolynomial (SymmetricFunction R) :=
  symAdjointFamilyGen R (stableHsymm R) (stableHsymm_zero R) symAdjoint_of_stableHsymm_mul s

variable (R) in
/-- Dual generating-series algebra homomorphism `G ↦ ∑_{m ≥ 0} C(e_m^{⊥_0} G) * s^m`. -/
noncomputable def symAdjointEGen (s : LaurentPolynomial (SymmetricFunction R)) :
    SymmetricFunction R →ₐ[R] LaurentPolynomial (SymmetricFunction R) :=
  symAdjointFamilyGen R (stableEsymm R) (stableEsymm_zero R) symAdjoint_of_stableEsymm_mul s

theorem symAdjointHGen_apply (s : LaurentPolynomial (SymmetricFunction R))
    (G : SymmetricFunction R) : symAdjointHGen R s G = ∑ m ∈ Finset.range (symDegBound G + 1),
      LaurentPolynomial.C (symAdjoint R (DirectSum.of _ m (stableHsymm R m)) G) * s ^ m := (rfl)

theorem symAdjointEGen_apply (s : LaurentPolynomial (SymmetricFunction R))
    (G : SymmetricFunction R) : symAdjointEGen R s G = ∑ m ∈ Finset.range (symDegBound G + 1),
      LaurentPolynomial.C (symAdjoint R (DirectSum.of _ m (stableEsymm R m)) G) * s ^ m := (rfl)

/-- `symAdjointHGen R s` equals plethystic addition `laurentCAlgHom R ⊞ evalAtAlgHom R s`. -/
theorem symAdjointHGen_eq_plethysmAdd (s : LaurentPolynomial (SymmetricFunction R)) :
    symAdjointHGen R s = SymmetricFunction.plethysmAdd (laurentCAlgHom R) (evalAtAlgHom R s) :=
  SymmetricFunction.algHom_ext_hsymm fun r ↦ by
    have hb : symDegBound (DirectSum.of _ (r + 1) (stableHsymm R (r + 1))) ≤ r + 1 :=
      symDegBound_le_of_forall fun m hm ↦ DirectSum.of_eq_of_ne _ _ _ (by omega)
    rw [symAdjointHGen_apply, sum_symAdjoint_of_eq_of_le _ (stableHsymm R)
      (fun m x ↦ LaurentPolynomial.C x * s ^ m) (fun _ ↦ by simp) hb,
      plethysmAdd_of_stableHsymm_eq_sum_range, ← Finset.sum_flip]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmn : m ≤ r + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [symAdjoint_of_stableHsymm_stableHsymm,
      ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.sub_le _ _) h),
      Nat.sub_sub_self hmn, evalAtAlgHom_of_stableHsymm, laurentCAlgHom_apply]

/-- `symAdjointEGen R (-s)` equals `laurentCAlgHom R ⊟ evalAtAlgHom R s`. -/
theorem symAdjointEGen_neg_eq_plethysmSub (s : LaurentPolynomial (SymmetricFunction R)) :
    symAdjointEGen R (-s) = SymmetricFunction.plethysmSub (laurentCAlgHom R) (evalAtAlgHom R s) :=
  SymmetricFunction.algHom_ext fun r ↦ by
    have hb : symDegBound (DirectSum.of _ (r + 1) (stableEsymm R (r + 1))) ≤ r + 1 :=
      symDegBound_le_of_forall fun m hm ↦ DirectSum.of_eq_of_ne _ _ _ (by omega)
    rw [symAdjointEGen_apply, sum_symAdjoint_of_eq_of_le _ (stableEsymm R)
      (fun m x ↦ LaurentPolynomial.C x * (-s) ^ m) (fun _ ↦ by simp) hb,
      plethysmSub_of_stableEsymm, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      ← Finset.sum_flip]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmn : m ≤ r + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [symAdjoint_of_stableEsymm_stableEsymm,
      ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.sub_le _ _) h), Nat.sub_sub_self hmn]
    dsimp only
    rw [evalAtAlgHom_of_stableHsymm, laurentCAlgHom_apply, neg_eq_neg_one_mul s, mul_pow,
      Algebra.smul_def, map_pow, map_neg, map_one]; ring

/-- Action of `h_k^{⊥_0}` on `q_n(X; t)` over any commutative ring `R`. -/
theorem symAdjoint_of_stableHsymm_qGen (t : R) (k : ℕ) (n : ℤ) :
    symAdjoint R (DirectSum.of _ k (stableHsymm R k)) (qGen R t n) =
      if k = 0 then qGen R t n else (1 - t) • qGen R t (n - k) := by
  by_cases hn : n < 0
  · split_ifs <;> simp [hn, show n - k < 0 by omega]
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hn)
    rcases k with _ | k
    · simp [stableHsymm_zero, of_stableSymmetricOne]
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      by_cases hkm : m < k + 1
      · have hneg : (m : ℤ) - ((k + 1 : ℕ) : ℤ) < 0 := by omega
        rw [qGen_of_neg t hneg, smul_zero, qGen_natCast, map_sum]
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        rw [map_smul, symAdjoint_of_stableHsymm_mul,
          Finset.sum_eq_zero (fun p hp ↦ ?_), smul_zero]
        by_cases hp2 : p.2 = 0
        · rw [symAdjoint_of_stableHsymm_stableHsymm,
            ite_eq_right_iff.mpr (by have := Finset.mem_antidiagonal.mp hp; omega), zero_mul]
        · by_cases hp21 : p.2 = 1
          · by_cases hr1 : 1 ≤ r
            · rw [symAdjoint_of_stableHsymm_stableHsymm, ite_eq_right_iff.mpr (by
                have := Finset.mem_antidiagonal.mp hp; have := Finset.mem_range.mp hr; omega),
                zero_mul]
            · rw [symAdjoint_of_stableHsymm_stableEsymm,
                ite_eq_right_iff.mpr (fun h ↦ absurd h hp2),
                ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hr1), mul_zero]
          · rw [symAdjoint_of_stableHsymm_stableEsymm,
              ite_eq_right_iff.mpr (fun h ↦ absurd h hp2),
              ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hp21), mul_zero]
      · have hle : k + 1 ≤ m := not_lt.mp hkm
        let term (d r : ℕ) : SymmetricFunction R :=
          (DirectSum.of _ (d - r) (stableHsymm R (d - r)) : SymmetricFunction R) *
            DirectSum.of _ r (stableEsymm R r)
        rw [show ((m : ℤ) - ↑(k + 1)) = ((m - (k + 1) : ℕ) : ℤ) by omega, qGen_natCast,
          qGen_natCast, map_sum, Finset.smul_sum]
        change (∑ r ∈ Finset.range (m + 1),
          symAdjoint R (DirectSum.of _ (k + 1) (stableHsymm R (k + 1))) ((-t) ^ r • term m r)) =
          ∑ x ∈ Finset.range (m - (k + 1) + 1), (1 - t) • ((-t) ^ x • term (m - (k + 1)) x)
        have hterm (r : ℕ) (hr : r ≤ m) :
            symAdjoint R (DirectSum.of _ (k + 1) (stableHsymm R (k + 1)))
              ((-t) ^ r • term m r) =
              (if r ≤ m - (k + 1) then (-t) ^ r • term (m - (k + 1)) r else 0) +
              (if 1 ≤ r ∧ r - 1 ≤ m - (k + 1) then
                (-t) ^ r • term (m - (k + 1)) (r - 1) else 0) := by
          rw [map_smul, symAdjoint_of_stableHsymm_mul]
          have hsub : ({(k + 1, 0), (k, 1)} : Finset (ℕ × ℕ)) ⊆ Finset.antidiagonal (k + 1) :=
            fun p hp ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hp
              rcases hp with rfl | rfl <;> exact Finset.mem_antidiagonal.mpr (by omega)
          rw [← Finset.sum_subset hsub (fun p hp hnp ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Prod.ext_iff] at hnp
            have had := Finset.mem_antidiagonal.mp hp
            rw [symAdjoint_of_stableHsymm_stableEsymm,
              ite_eq_right_iff.mpr (fun h2 ↦ False.elim (hnp.1 ⟨by omega, h2⟩)),
              ite_eq_right_iff.mpr (fun h2 ↦ False.elim (hnp.2 ⟨by omega, h2.1⟩)), mul_zero]),
            Finset.sum_pair (by simp), smul_add]
          congr 1
          · rw [symAdjoint_of_stableHsymm_stableHsymm, symAdjoint_of_stableHsymm_stableEsymm]
            simp only [↓reduceIte, term]
            by_cases h1 : k + 1 ≤ m - r
            · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
                ite_eq_left_iff.mpr fun h ↦ absurd (show r ≤ m - (k + 1) by omega) h,
                Nat.sub_right_comm]
            · simp [h1, show ¬ r ≤ m - (k + 1) by omega]
          · rw [symAdjoint_of_stableHsymm_stableHsymm, symAdjoint_of_stableHsymm_stableEsymm]
            simp only [one_ne_zero, ↓reduceIte, true_and, term]
            by_cases hr1 : 1 ≤ r
            · rw [ite_eq_left_iff.mpr fun h ↦ absurd hr1 h]
              by_cases hkr : k ≤ m - r
              · rw [ite_eq_left_iff.mpr fun h ↦ absurd hkr h,
                  ite_eq_left_iff.mpr fun h ↦ absurd ⟨hr1, by omega⟩ h,
                  show m - r - k = m - (k + 1) - (r - 1) by omega]
              · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkr, zero_mul, smul_zero,
                  ite_eq_right_iff.mpr fun h ↦ False.elim (hkr (by omega))]
            · simp [hr1]
        rw [Finset.sum_congr rfl fun r hr ↦ hterm r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)),
          Finset.sum_add_distrib]
        have hs1 : (∑ x ∈ Finset.range (m + 1),
            if x ≤ m - (k + 1) then (-t) ^ x • term (m - (k + 1)) x else 0) =
            ∑ x ∈ Finset.range (m - (k + 1) + 1), (-t) ^ x • term (m - (k + 1)) x := by
          rw [← Finset.sum_subset (Finset.range_mono (by omega : m - (k + 1) + 1 ≤ m + 1))
            fun x _ hnx ↦ ite_eq_right_iff.mpr fun hx ↦
              False.elim (hnx (Finset.mem_range.mpr (by omega)))]
          exact Finset.sum_congr rfl fun x hx ↦ ite_eq_left_iff.mpr fun h ↦
            absurd (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)) h
        have hs2 : (∑ x ∈ Finset.range (m + 1),
            if 1 ≤ x ∧ x - 1 ≤ m - (k + 1) then (-t) ^ x • term (m - (k + 1)) (x - 1) else 0) =
            ∑ x ∈ Finset.range (m - (k + 1) + 1), ((-t) * (-t) ^ x) • term (m - (k + 1)) x := by
          have h0_false : ¬ (1 ≤ (0 : ℕ) ∧ 0 - 1 ≤ m - (k + 1)) := by simp
          rw [Finset.sum_range_succ' _ m, ite_eq_right_iff.mpr (fun h ↦ absurd h h0_false),
            add_zero, ← Finset.sum_subset
              (Finset.range_mono (by omega : m - (k + 1) + 1 ≤ m)) fun x _ hnx ↦
                ite_eq_right_iff.mpr fun hx ↦
                  False.elim (hnx (Finset.mem_range.mpr (by omega)))]
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hle_x : x ≤ m - (k + 1) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by omega, by omega⟩ h), Nat.add_sub_cancel,
            pow_succ, mul_comm ((-t) ^ x)]
        rw [hs1, hs2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← add_smul, smul_smul]; congr 1; ring

/-- Action of `e_k^{⊥_0}` on `b_n(X; t)` over any commutative ring `R`. -/
theorem symAdjoint_of_stableEsymm_bGen (t : R) (k : ℕ) (n : ℤ) :
    symAdjoint R (DirectSum.of _ k (stableEsymm R k)) (bGen R t n) =
      if k = 0 then bGen R t n else (1 - t) • bGen R t (n - k) := by
  have h := congrArg (SymmetricFunction.omega R) (symAdjoint_of_stableHsymm_qGen (R := R) t k n)
  rw [← symAdjoint_omega, omega_of_stableHsymm, omega_qGen] at h
  exact h.trans (by split_ifs <;> simp)

/-- Action of `e_k^{⊥_0}` on `q_n(X; t)` over any commutative ring `R`. -/
theorem symAdjoint_of_stableEsymm_qGen (t : R) (k : ℕ) (n : ℤ) :
    symAdjoint R (DirectSum.of _ k (stableEsymm R k)) (qGen R t n) =
      if k = 0 then qGen R t n else ((-t) ^ (k - 1) * (1 - t)) • qGen R t (n - k) := by
  by_cases hn : n < 0
  · split_ifs <;> simp [hn, show n - k < 0 by omega]
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hn)
    rcases k with _ | k
    · simp [stableEsymm_zero, of_stableSymmetricOne]
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      by_cases hkm : m < k + 1
      · have hneg : (m : ℤ) - ((k + 1 : ℕ) : ℤ) < 0 := by omega
        rw [qGen_of_neg t hneg, smul_zero, qGen_natCast, map_sum]
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        rw [map_smul, symAdjoint_of_stableEsymm_mul,
          Finset.sum_eq_zero (fun p hp ↦ ?_), smul_zero]
        have had := Finset.mem_antidiagonal.mp hp
        have hr_le : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        by_cases hp1 : p.1 = 0
        · rw [symAdjoint_of_stableEsymm_stableEsymm, ite_eq_right_iff.mpr (by omega), mul_zero]
        · by_cases hp11 : p.1 = 1
          · by_cases hmr : 1 ≤ m - r
            · rw [symAdjoint_of_stableEsymm_stableEsymm,
                ite_eq_right_iff.mpr (by omega), mul_zero]
            · rw [symAdjoint_of_stableEsymm_stableHsymm,
                ite_eq_right_iff.mpr (fun h ↦ absurd h hp1),
                ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hmr), zero_mul]
          · rw [symAdjoint_of_stableEsymm_stableHsymm,
              ite_eq_right_iff.mpr (fun h ↦ absurd h hp1),
              ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hp11), zero_mul]
      · have hle : k + 1 ≤ m := not_lt.mp hkm
        let term (d r : ℕ) : SymmetricFunction R :=
          (DirectSum.of _ (d - r) (stableHsymm R (d - r)) : SymmetricFunction R) *
            DirectSum.of _ r (stableEsymm R r)
        rw [show ((m : ℤ) - ↑(k + 1)) = ((m - (k + 1) : ℕ) : ℤ) by omega, qGen_natCast,
          qGen_natCast, map_sum, Finset.smul_sum]
        change (∑ r ∈ Finset.range (m + 1),
          symAdjoint R (DirectSum.of _ (k + 1) (stableEsymm R (k + 1))) ((-t) ^ r • term m r)) =
          ∑ x ∈ Finset.range (m - (k + 1) + 1),
            ((-t) ^ k * (1 - t)) • ((-t) ^ x • term (m - (k + 1)) x)
        have hterm (r : ℕ) (hr : r ≤ m) :
            symAdjoint R (DirectSum.of _ (k + 1) (stableEsymm R (k + 1)))
              ((-t) ^ r • term m r) =
              (if k + 1 ≤ r then (-t) ^ r • term (m - (k + 1)) (r - (k + 1)) else 0) +
              (if k ≤ r ∧ r ≤ m - 1 then (-t) ^ r • term (m - (k + 1)) (r - k) else 0) := by
          rw [map_smul, symAdjoint_of_stableEsymm_mul]
          have hsub : ({(0, k + 1), (1, k)} : Finset (ℕ × ℕ)) ⊆ Finset.antidiagonal (k + 1) :=
            fun p hp ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hp
              rcases hp with rfl | rfl <;> exact Finset.mem_antidiagonal.mpr (by omega)
          rw [← Finset.sum_subset hsub (fun p hp hnp ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Prod.ext_iff] at hnp
            have had := Finset.mem_antidiagonal.mp hp
            rw [symAdjoint_of_stableEsymm_stableHsymm,
              ite_eq_right_iff.mpr (fun h1 ↦ False.elim (hnp.1 ⟨h1, by omega⟩)),
              ite_eq_right_iff.mpr (fun h1 ↦ False.elim (hnp.2 ⟨h1.1, by omega⟩)), zero_mul]),
            Finset.sum_pair (by simp), smul_add]
          congr 1
          · rw [symAdjoint_of_stableEsymm_stableHsymm, symAdjoint_of_stableEsymm_stableEsymm]
            simp only [↓reduceIte, term]
            by_cases h1 : k + 1 ≤ r
            · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
                ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
                show m - r = m - (k + 1) - (r - (k + 1)) by omega]
            · simp [h1]
          · rw [symAdjoint_of_stableEsymm_stableHsymm, symAdjoint_of_stableEsymm_stableEsymm]
            simp only [one_ne_zero, ↓reduceIte, true_and, term]
            by_cases hmr : 1 ≤ m - r
            · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmr h]
              by_cases hkr : k ≤ r
              · rw [ite_eq_left_iff.mpr fun h ↦ absurd hkr h,
                  ite_eq_left_iff.mpr fun h ↦ absurd ⟨hkr, by omega⟩ h,
                  show m - r - 1 = m - (k + 1) - (r - k) by omega]
              · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkr, mul_zero, smul_zero,
                  ite_eq_right_iff.mpr fun h : k ≤ r ∧ r ≤ m - 1 ↦ False.elim (hkr h.1)]
            · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmr, zero_mul, smul_zero,
                ite_eq_right_iff.mpr fun h : k ≤ r ∧ r ≤ m - 1 ↦ False.elim (hmr (by omega))]
        rw [Finset.sum_congr rfl fun r hr ↦ hterm r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)),
          Finset.sum_add_distrib]
        have hs1 : (∑ r ∈ Finset.range (m + 1),
            if k + 1 ≤ r then (-t) ^ r • term (m - (k + 1)) (r - (k + 1)) else 0) =
            ∑ x ∈ Finset.range (m - (k + 1) + 1),
              ((-t) ^ (k + 1) * (-t) ^ x) • term (m - (k + 1)) x := by
          have heq : m + 1 = (k + 1) + (m - (k + 1) + 1) := by omega
          rw [heq, Finset.sum_range_add, Finset.sum_eq_zero (fun r hr ↦
              ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hr) (not_lt.mpr h)),
            zero_add]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.le_add_right (k + 1) x) h),
            Nat.add_sub_cancel_left, pow_add]
        have hs2 : (∑ r ∈ Finset.range (m + 1),
            if k ≤ r ∧ r ≤ m - 1 then (-t) ^ r • term (m - (k + 1)) (r - k) else 0) =
            ∑ x ∈ Finset.range (m - (k + 1) + 1),
              ((-t) ^ k * (-t) ^ x) • term (m - (k + 1)) x := by
          have heq : m + 1 = (k + (m - (k + 1) + 1)) + 1 := by omega
          rw [heq, Finset.sum_range_succ,
            ite_eq_right_iff.mpr (fun h ↦ False.elim (by have := h.2; omega)), add_zero,
            Finset.sum_range_add, Finset.sum_eq_zero (fun r hr ↦
              ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hr) (not_lt.mpr h.1)),
            zero_add]
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hle_x : x ≤ m - (k + 1) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by omega, by omega⟩ h),
            Nat.add_sub_cancel_left, pow_add]
        rw [hs1, hs2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← add_smul, smul_smul]; congr 1; rw [pow_succ]; ring

/-- Action of `h_k^{⊥_0}` on `b_n(X; t)` over any commutative ring `R`. -/
theorem symAdjoint_of_stableHsymm_bGen (t : R) (k : ℕ) (n : ℤ) :
    symAdjoint R (DirectSum.of _ k (stableHsymm R k)) (bGen R t n) =
      if k = 0 then bGen R t n else ((-t) ^ (k - 1) * (1 - t)) • bGen R t (n - k) := by
  have h := congrArg (SymmetricFunction.omega R) (symAdjoint_of_stableEsymm_qGen (R := R) t k n)
  rw [← symAdjoint_omega, omega_of_stableEsymm, omega_qGen] at h
  exact h.trans (by split_ifs <;> simp)

end AdjointHopfDuality

/-! ### 3. Proposition 4.1, deformed adjoint homomorphisms, and shift identifications -/

section DeformedAdjointHom
variable (F : Type*) [Field F]

/-- Parametric `α^⊥` algebra homomorphism `G ↦ ∑_{m ≥ 0} C(q_m^{⊥_t} G) * s^m`. -/
noncomputable def alphaAdjointLaur (s : LaurentPolynomial (SymmetricFunction F)) :
    SymmetricFunction F →ₐ[F] LaurentPolynomial (SymmetricFunction F) := symAdjointHGen F s

/-- Parametric `β^⊥` algebra homomorphism `G ↦ ∑_{m ≥ 0} C(b_m^{⊥_t} G) * s^m`. -/
noncomputable def betaAdjointLaur (s : LaurentPolynomial (SymmetricFunction F)) :
    SymmetricFunction F →ₐ[F] LaurentPolynomial (SymmetricFunction F) := symAdjointEGen F s

/-- Adjoint generating-series homomorphism `α_z^⊥ = ∑_{m ≥ 0} z^m q_m^⊥`. -/
noncomputable def alphaAdjointZ :
    SymmetricFunction F →ₐ[F] LaurentPolynomial (SymmetricFunction F) :=
  alphaAdjointLaur F (LaurentPolynomial.T 1)

theorem alphaAdjointZ_def :
    alphaAdjointZ F = alphaAdjointLaur F (LaurentPolynomial.T 1) := (rfl)

/-- Adjoint generating-series homomorphism `α_{-z}^⊥ = ∑_{m ≥ 0} (-z)^m q_m^⊥`. -/
noncomputable def alphaAdjointNegZ :
    SymmetricFunction F →ₐ[F] LaurentPolynomial (SymmetricFunction F) :=
  alphaAdjointLaur F (-LaurentPolynomial.T 1)

theorem alphaAdjointNegZ_def :
    alphaAdjointNegZ F = alphaAdjointLaur F (-LaurentPolynomial.T 1) := (rfl)

/-- Adjoint generating-series homomorphism `α_{-1/z}^⊥ = ∑_{m ≥ 0} (-z)^{-m} q_m^⊥`. -/
noncomputable def alphaAdjointNegInvZ :
    SymmetricFunction F →ₐ[F] LaurentPolynomial (SymmetricFunction F) :=
  alphaAdjointLaur F (-LaurentPolynomial.T (-1))

theorem alphaAdjointNegInvZ_def :
    alphaAdjointNegInvZ F = alphaAdjointLaur F (-LaurentPolynomial.T (-1)) := (rfl)

/-- Dual adjoint generating-series homomorphism `β_z^⊥ = ∑_{m ≥ 0} z^m b_m^⊥`. -/
noncomputable def betaAdjointZ :
    SymmetricFunction F →ₐ[F] LaurentPolynomial (SymmetricFunction F) :=
  betaAdjointLaur F (LaurentPolynomial.T 1)

theorem betaAdjointZ_def :
    betaAdjointZ F = betaAdjointLaur F (LaurentPolynomial.T 1) := (rfl)

/-- Dual adjoint generating-series homomorphism `β_{-z}^⊥ = ∑_{m ≥ 0} (-z)^m b_m^⊥`. -/
noncomputable def betaAdjointNegZ :
    SymmetricFunction F →ₐ[F] LaurentPolynomial (SymmetricFunction F) :=
  betaAdjointLaur F (-LaurentPolynomial.T 1)

theorem betaAdjointNegZ_def :
    betaAdjointNegZ F = betaAdjointLaur F (-LaurentPolynomial.T 1) := (rfl)

/-- Dual adjoint generating-series homomorphism `β_{-1/z}^⊥ = ∑_{m ≥ 0} (-z)^{-m} b_m^⊥`. -/
noncomputable def betaAdjointNegInvZ :
    SymmetricFunction F →ₐ[F] LaurentPolynomial (SymmetricFunction F) :=
  betaAdjointLaur F (-LaurentPolynomial.T (-1))

theorem betaAdjointNegInvZ_def :
    betaAdjointNegInvZ F = betaAdjointLaur F (-LaurentPolynomial.T (-1)) := (rfl)

section FieldHomProps
variable {F}

theorem alphaAdjointLaur_eq_symAdjointHGen (s : LaurentPolynomial (SymmetricFunction F)) :
    alphaAdjointLaur F s = symAdjointHGen F s := (rfl)

theorem betaAdjointLaur_eq_symAdjointEGen (s : LaurentPolynomial (SymmetricFunction F)) :
    betaAdjointLaur F s = symAdjointEGen F s := (rfl)

/-- Shift identification `α_z^⊥ F = F[X + z]`. -/
theorem alphaAdjointZ_eq_plethysticAddZ : alphaAdjointZ F = plethysticAddZ F := by
  change alphaAdjointLaur F (LaurentPolynomial.T 1) = _
  rw [alphaAdjointLaur_eq_symAdjointHGen, symAdjointHGen_eq_plethysmAdd,
    ← evalZAlgHom_eq_evalAtAlgHom, ← plethysticAddZ_def]

/-- Shift identification `β_{-z}^⊥ F = F[X - z]`. -/
theorem betaAdjointNegZ_eq_plethysticSubZ : betaAdjointNegZ F = plethysticSubZ F := by
  change betaAdjointLaur F (-LaurentPolynomial.T 1) = _
  rw [betaAdjointLaur_eq_symAdjointEGen, symAdjointEGen_neg_eq_plethysmSub,
    ← evalZAlgHom_eq_evalAtAlgHom, ← plethysticSubZ_def]

/-- Reciprocity `α_s^⊥ ∘ β_{-s}^⊥ = id` on `SymmetricFunction F`. -/
theorem eval₂_alphaAdjointLaur_betaAdjointLaur_neg
    (sL : LaurentPolynomial (SymmetricFunction F))
    (hsL_fix : ∀ r : ℕ,
      (LaurentPolynomial.eval₂ (alphaAdjointLaur F sL).toRingHom
        (Units.mkOfMulEqOne (LaurentPolynomial.T 1) (LaurentPolynomial.T (-1))
          (by rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero])))
        (evalAtAlgHom F sL (DirectSum.of _ r (stableHsymm F r))) =
        evalAtAlgHom F sL (DirectSum.of _ r (stableHsymm F r)))
    (G : SymmetricFunction F) :
    (LaurentPolynomial.eval₂ (alphaAdjointLaur F sL).toRingHom
      (Units.mkOfMulEqOne (LaurentPolynomial.T 1) (LaurentPolynomial.T (-1))
        (by rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero])))
      (betaAdjointLaur F (-sL) G) = LaurentPolynomial.C G := by
  let uT : (LaurentPolynomial (SymmetricFunction F))ˣ :=
    Units.mkOfMulEqOne (LaurentPolynomial.T 1) (LaurentPolynomial.T (-1))
      (by rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero])
  let E : LaurentPolynomial (SymmetricFunction F) →ₐ[F]
      LaurentPolynomial (SymmetricFunction F) :=
    { LaurentPolynomial.eval₂ (alphaAdjointLaur F sL).toRingHom uT with
      commutes' := fun r ↦ by
        change LaurentPolynomial.eval₂ _ _ (LaurentPolynomial.C (algebraMap F _ r)) = _
        rw [LaurentPolynomial.eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          AlgHom.commutes] }
  have hhom : E.comp (betaAdjointLaur F (-sL)) = laurentCAlgHom F :=
    SymmetricFunction.algHom_ext fun r ↦ by
      rw [AlgHom.comp_apply, betaAdjointLaur_eq_symAdjointEGen, symAdjointEGen_neg_eq_plethysmSub,
        plethysmSub_of_stableEsymm, map_sum, laurentCAlgHom_apply]
      have hterm (p : ℕ × ℕ) :
          E ((-1 : F) ^ p.2 • (laurentCAlgHom F (DirectSum.of _ p.1 (stableEsymm F p.1)) *
            evalAtAlgHom F sL (DirectSum.of _ p.2 (stableHsymm F p.2)))) =
          (-1 : F) ^ p.2 • (alphaAdjointLaur F sL (DirectSum.of _ p.1 (stableEsymm F p.1)) *
            evalAtAlgHom F sL (DirectSum.of _ p.2 (stableHsymm F p.2))) := by
        rw [map_smul, map_mul, laurentCAlgHom_apply]
        have hEC : E (LaurentPolynomial.C (DirectSum.of _ p.1 (stableEsymm F p.1))) =
            alphaAdjointLaur F sL (DirectSum.of _ p.1 (stableEsymm F p.1)) :=
          LaurentPolynomial.eval₂_C _ _ _
        have hEs : E (evalAtAlgHom F sL (DirectSum.of _ p.2 (stableHsymm F p.2))) =
            evalAtAlgHom F sL (DirectSum.of _ p.2 (stableHsymm F p.2)) := hsL_fix p.2
        rw [hEC, hEs]
      simp_rw [hterm, alphaAdjointLaur_eq_symAdjointHGen, symAdjointHGen_eq_plethysmAdd]
      rw [← plethysmSub_of_stableEsymm, plethysmSub_plethysmAdd_cancel, laurentCAlgHom_apply]
  exact (DFunLike.congr_fun hhom G).trans (laurentCAlgHom_apply G)

/-- Specialization `α_z^⊥ (β_{-z}^⊥ G) = G`. -/
theorem alphaAdjointZ_plethysticSubZ (G : SymmetricFunction F) :
    (LaurentPolynomial.eval₂ (alphaAdjointZ F).toRingHom
      (Units.mkOfMulEqOne (LaurentPolynomial.T 1) (LaurentPolynomial.T (-1))
        (by rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero])))
      (betaAdjointNegZ F G) = LaurentPolynomial.C G :=
  eval₂_alphaAdjointLaur_betaAdjointLaur_neg (LaurentPolynomial.T 1) (fun r ↦ by
    rw [evalAtAlgHom_of_stableHsymm, LaurentPolynomial.T_pow, mul_one,
      LaurentPolynomial.eval₂_T_n]
    change (LaurentPolynomial.T 1 : LaurentPolynomial (SymmetricFunction F)) ^ r = _
    rw [LaurentPolynomial.T_pow, mul_one]) G

end FieldHomProps

section CharZeroAdjointProps
variable {F} [CharZero F] {t : F} (ht : ∀ k : ℕ, 1 ≤ k → 1 - t ^ k ≠ 0)

theorem alphaAdjointLaur_apply (s : LaurentPolynomial (SymmetricFunction F))
    (G : SymmetricFunction F) :
    alphaAdjointLaur F s G = ∑ m ∈ Finset.range (symDegBound G + 1),
      LaurentPolynomial.C (deformedAdjoint F t ht (qGen F t m) G) * s ^ m := by
  change symAdjointHGen F s G = _; rw [symAdjointHGen_apply]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [deformedAdjoint_qGen]

theorem betaAdjointLaur_apply (s : LaurentPolynomial (SymmetricFunction F))
    (G : SymmetricFunction F) :
    betaAdjointLaur F s G = ∑ m ∈ Finset.range (symDegBound G + 1),
      LaurentPolynomial.C (deformedAdjoint F t ht (bGen F t m) G) * s ^ m := by
  change symAdjointEGen F s G = _; rw [symAdjointEGen_apply]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [deformedAdjoint_bGen]

include ht in
/-- Coproduct rule `(q_n, G * H)_t = ∑_{r+s=n} (q_r, G)_t (q_s, H)_t`. -/
theorem deformedInner_qGen_mul (n : ℕ) (G H : SymmetricFunction F) :
    deformedInner F t (qGen F t n) (G * H) = ∑ p ∈ Finset.antidiagonal n,
        deformedInner F t (qGen F t p.1) G * deformedInner F t (qGen F t p.2) H := by
  rw [← plethysticMap_of_stableHsymm, deformedInner_plethysticMap_left ht,
    hallInner_stableHsymm_mul]
  exact Finset.sum_congr rfl fun p _ ↦ by
    rw [← deformedInner_plethysticMap_left ht, ← deformedInner_plethysticMap_left ht,
      plethysticMap_of_stableHsymm, plethysticMap_of_stableHsymm]

include ht in
/-- Dual coproduct rule `(b_n, G * H)_t = ∑_{r+s=n} (b_r, G)_t (b_s, H)_t`. -/
theorem deformedInner_bGen_mul (n : ℕ) (G H : SymmetricFunction F) :
    deformedInner F t (bGen F t n) (G * H) = ∑ p ∈ Finset.antidiagonal n,
        deformedInner F t (bGen F t p.1) G * deformedInner F t (bGen F t p.2) H := by
  rw [← plethysticMap_of_stableEsymm, deformedInner_plethysticMap_left ht,
    hallInner_stableEsymm_mul]
  exact Finset.sum_congr rfl fun p _ ↦ by
    rw [← deformedInner_plethysticMap_left ht, ← deformedInner_plethysticMap_left ht,
      plethysticMap_of_stableEsymm, plethysticMap_of_stableEsymm]

/-- Action of `q_k^{⊥_t}` on `q_n`: `q_n` (`k = 0`) and `(1 - t) q_{n-k}` (`k > 0`). -/
theorem qGen_adjoint_qGen (k : ℕ) (n : ℤ) :
    deformedAdjoint F t ht (qGen F t k) (qGen F t n) =
      if k = 0 then qGen F t n else (1 - t) • qGen F t (n - k) := by
  rw [deformedAdjoint_qGen, symAdjoint_of_stableHsymm_qGen]

/-- Action of `b_k^{⊥_t}` on `q_n`: `q_n` (`k = 0`) and `(-t)^{k-1} (1 - t) q_{n-k}` (`k > 0`). -/
theorem bGen_adjoint_qGen (k : ℕ) (n : ℤ) :
    deformedAdjoint F t ht (bGen F t k) (qGen F t n) =
      if k = 0 then qGen F t n else ((-t) ^ (k - 1) * (1 - t)) • qGen F t (n - k) := by
  rw [deformedAdjoint_bGen, symAdjoint_of_stableEsymm_qGen]

/-- Action of `q_k^{⊥_t}` on `b_n`: `b_n` (`k = 0`) and `(-t)^{k-1} (1 - t) b_{n-k}` (`k > 0`). -/
theorem qGen_adjoint_bGen (k : ℕ) (n : ℤ) :
    deformedAdjoint F t ht (qGen F t k) (bGen F t n) =
      if k = 0 then bGen F t n else ((-t) ^ (k - 1) * (1 - t)) • bGen F t (n - k) := by
  rw [deformedAdjoint_qGen, symAdjoint_of_stableHsymm_bGen]

/-- Action of `b_k^{⊥_t}` on `b_n`: `b_n` (`k = 0`) and `(1 - t) b_{n-k}` (`k > 0`). -/
theorem bGen_adjoint_bGen (k : ℕ) (n : ℤ) :
    deformedAdjoint F t ht (bGen F t k) (bGen F t n) =
      if k = 0 then bGen F t n else (1 - t) • bGen F t (n - k) := by
  rw [deformedAdjoint_bGen, symAdjoint_of_stableEsymm_bGen]

end CharZeroAdjointProps
end DeformedAdjointHom
end Papers.arxiv_2511_01114
