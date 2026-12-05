module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhichao Chen, Zixu Li, "A cluster theory
   approach from mutation invariants to Diophantine equations", arXiv:2501.09435,
   https://arxiv.org/abs/2501.09435v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Papers.arxiv_2501_09435.SeedEval

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bivariate Laurent Polynomials over `ℚ` and Non-Negativity API

Formalizes the bivariate Laurent polynomial ring `ℚ[x₁^{±1}, x₂^{±1}]` used throughout
Section 4 of Chen--Li, *A cluster theory approach from mutation invariants to Diophantine
equations* (`arXiv:2501.09435`):

1. `LaurentPoly2 := AddMonoidAlgebra ℚ (ℤ × ℤ)`, monomials `lmon`, coordinate generators `lx` and
   `ly`, the injective `ℚ`-algebra embedding `laurentToRatFun : LaurentPoly2 →ₐ[ℚ] RatFun 2`,
   polynomial inclusion `mvPolyToLaurent`, nonzero rational evaluation `laurentEval`, and
   variable swap `swapVars`.
2. Non-negative Laurent polynomials `IsNonnegLaurent` with closure, coefficient, support,
   difference-of-products, and positive evaluation lemmas.

## Main declarations

- `Papers.«arxiv-2501.09435».LaurentPoly2`, `Papers.«arxiv-2501.09435».lmon`,
  `Papers.«arxiv-2501.09435».lx`, `Papers.«arxiv-2501.09435».ly`
- `Papers.«arxiv-2501.09435».laurentToRatFun`,
  `Papers.«arxiv-2501.09435».laurentToRatFun_injective`,
  `Papers.«arxiv-2501.09435».laurentToRatFun_mem_seedLaurentSubalgebra`,
  `Papers.«arxiv-2501.09435».not_isConstRatFun_laurentToRatFun_of_ne`,
  `Papers.«arxiv-2501.09435».mvPolyToLaurent`,
  `Papers.«arxiv-2501.09435».laurentEval`,
  `Papers.«arxiv-2501.09435».swapVars`
- `Papers.«arxiv-2501.09435».IsNonnegLaurent`,
  `Papers.«arxiv-2501.09435».isNonnegLaurent_prod_sub_of_le`
-/

public section

namespace Papers.arxiv_2501_09435

/-! ### 1. Bivariate Laurent Polynomials, `RatFun 2` Embedding, and Evaluation -/

section LaurentAlgebra

/-- Bivariate Laurent polynomials `ℚ[x₁^{±1}, x₂^{±1}]` realized as
`AddMonoidAlgebra ℚ (ℤ × ℤ)`. -/
abbrev LaurentPoly2 : Type := AddMonoidAlgebra ℚ (ℤ × ℤ)

/-- The Laurent monomial `x₁^a x₂^b` in `LaurentPoly2`. -/
noncomputable def lmon (a b : ℤ) : LaurentPoly2 :=
  AddMonoidAlgebra.single (a, b) 1

theorem lmon_def (a b : ℤ) : lmon a b = AddMonoidAlgebra.single (a, b) 1 := by rfl

@[simp, grind =] theorem coeff_lmon (a b : ℤ) (p : ℤ × ℤ) :
    (lmon a b).coeff p = if (a, b) = p then 1 else 0 := by
  classical
  simp [lmon, Finsupp.single_apply]

@[simp, grind =] theorem lmon_zero_zero : lmon 0 0 = 1 := by rfl

@[simp, grind =] theorem lmon_mul (a₁ b₁ a₂ b₂ : ℤ) :
    lmon a₁ b₁ * lmon a₂ b₂ = lmon (a₁ + a₂) (b₁ + b₂) := by
  simp [lmon, AddMonoidAlgebra.single_mul_single]

@[simp, grind =] theorem lmon_pow (a b : ℤ) (n : ℕ) :
    lmon a b ^ n = lmon (n * a) (n * b) := by
  simp [lmon, AddMonoidAlgebra.single_pow]

@[simp] theorem lmon_ne_zero (a b : ℤ) : lmon a b ≠ 0 := by
  simp [lmon]

@[grind =] theorem lmon_mul_neg (a b : ℤ) : lmon a b * lmon (-a) (-b) = 1 := by
  simp

@[grind =] theorem lmon_neg_mul (a b : ℤ) : lmon (-a) (-b) * lmon a b = 1 := by
  simp

theorem mem_support_lmon {a b : ℤ} {p : ℤ × ℤ} :
    p ∈ (lmon a b).coeff.support ↔ p = (a, b) := by
  simp [lmon, eq_comm]

/-- The first indeterminate `x₁` in `LaurentPoly2`. -/
noncomputable def lx : LaurentPoly2 := lmon 1 0

/-- The second indeterminate `x₂` in `LaurentPoly2`. -/
noncomputable def ly : LaurentPoly2 := lmon 0 1

theorem lx_def : lx = lmon 1 0 := by rfl

theorem ly_def : ly = lmon 0 1 := by rfl

@[simp, grind =] theorem coeff_lx (p : ℤ × ℤ) : lx.coeff p = if (1, 0) = p then 1 else 0 := by
  rw [lx_def, coeff_lmon]

@[simp, grind =] theorem coeff_ly (p : ℤ × ℤ) : ly.coeff p = if (0, 1) = p then 1 else 0 := by
  rw [ly_def, coeff_lmon]

@[simp, grind =] theorem lx_pow_mul_ly_pow (a b : ℕ) :
    lx ^ a * ly ^ b = lmon a b := by
  simp [lx_def, ly_def]

theorem algebraMap_eq_single (c : ℚ) :
    algebraMap ℚ LaurentPoly2 c = AddMonoidAlgebra.single (0, 0) c := by
  rfl

@[grind =] theorem coeff_algebraMap (c : ℚ) (p : ℤ × ℤ) :
    (algebraMap ℚ LaurentPoly2 c).coeff p = if (0, 0) = p then c else 0 := by
  classical
  simp [algebraMap_eq_single, Finsupp.single_apply]

@[grind =] theorem coeff_natCast (n : ℕ) (p : ℤ × ℤ) :
    (n : LaurentPoly2).coeff p = if (0, 0) = p then (n : ℚ) else 0 := by
  classical
  have hz : (0 : ℤ × ℤ) = (0, 0) := rfl
  simp [AddMonoidAlgebra.coeff_natCast, hz, Finsupp.single_apply]

@[simp, grind =] theorem coeff_natCast_mul_lmon (n : ℕ) (a b : ℤ) (p : ℤ × ℤ) :
    ((n : LaurentPoly2) * lmon a b).coeff p = if (a, b) = p then (n : ℚ) else 0 := by
  classical
  rw [AddMonoidAlgebra.natCast_def, lmon_def, AddMonoidAlgebra.single_mul_single]
  have hz : ((0 : ℤ × ℤ) + (a, b)) = (a, b) := by simp
  rw [hz, mul_one, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

private noncomputable def toRatFunMon : Multiplicative (ℤ × ℤ) →* RatFun 2 where
  toFun p := ratVar 0 ^ p.toAdd.1 * ratVar 1 ^ p.toAdd.2
  map_one' := by simp
  map_mul' p q := by
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add,
      zpow_add₀ (ratVar_ne_zero (n := 2) 0), zpow_add₀ (ratVar_ne_zero (n := 2) 1)]
    ring

/-- The canonical `ℚ`-algebra homomorphism `LaurentPoly2 →ₐ[ℚ] RatFun 2`. -/
noncomputable def laurentToRatFun : LaurentPoly2 →ₐ[ℚ] RatFun 2 :=
  AddMonoidAlgebra.lift ℚ (RatFun 2) (ℤ × ℤ) toRatFunMon

theorem laurentToRatFun_apply (L : LaurentPoly2) :
    laurentToRatFun L =
      L.coeff.sum fun p c ↦ algebraMap ℚ (RatFun 2) c * (ratVar 0 ^ p.1 * ratVar 1 ^ p.2) := by
  rw [laurentToRatFun, AddMonoidAlgebra.lift_apply']
  rfl

theorem laurentToRatFun_def :
    ⇑laurentToRatFun = fun L : LaurentPoly2 ↦
      L.coeff.sum fun p c ↦ algebraMap ℚ (RatFun 2) c * (ratVar 0 ^ p.1 * ratVar 1 ^ p.2) :=
  funext laurentToRatFun_apply

@[simp, grind =] theorem laurentToRatFun_lmon (a b : ℤ) :
    laurentToRatFun (lmon a b) = ratVar 0 ^ a * ratVar 1 ^ b := by
  simp [laurentToRatFun, lmon, toRatFunMon]

@[simp, grind =] theorem laurentToRatFun_lx : laurentToRatFun lx = ratVar 0 := by
  simp [lx_def]

@[simp, grind =] theorem laurentToRatFun_ly : laurentToRatFun ly = ratVar 1 := by
  simp [ly_def]

/-- The canonical `ℚ`-algebra inclusion `MvPolynomial (Fin 2) ℚ →ₐ[ℚ] LaurentPoly2`. -/
noncomputable def mvPolyToLaurent : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] LaurentPoly2 :=
  MvPolynomial.aeval fun i : Fin 2 ↦ if i = 0 then lx else ly

theorem mvPolyToLaurent_def :
    mvPolyToLaurent = MvPolynomial.aeval fun i : Fin 2 ↦ if i = 0 then lx else ly := by
  rfl

theorem mvPolyToLaurent_apply (f : MvPolynomial (Fin 2) ℚ) :
    mvPolyToLaurent f = MvPolynomial.aeval (fun i : Fin 2 ↦ if i = 0 then lx else ly) f := by
  rfl

@[simp, grind =] theorem mvPolyToLaurent_X_zero :
    mvPolyToLaurent (MvPolynomial.X 0) = lx := by
  simp [mvPolyToLaurent_def]

@[simp, grind =] theorem mvPolyToLaurent_X_one :
    mvPolyToLaurent (MvPolynomial.X 1) = ly := by
  simp [mvPolyToLaurent_def]

@[grind =] theorem mvPolyToLaurent_C (c : ℚ) :
    mvPolyToLaurent (MvPolynomial.C c) = algebraMap ℚ LaurentPoly2 c := by
  simp [mvPolyToLaurent_def]

theorem mvPolyToLaurent_monomial (s : Fin 2 →₀ ℕ) (c : ℚ) :
    mvPolyToLaurent (MvPolynomial.monomial s c) =
      AddMonoidAlgebra.single ((s 0 : ℤ), (s 1 : ℤ)) c := by
  have hprod : (s.prod fun n e ↦ MvPolynomial.X n ^ e : MvPolynomial (Fin 2) ℚ) =
      MvPolynomial.X 0 ^ s 0 * MvPolynomial.X 1 ^ s 1 := by
    rw [Finsupp.prod_of_support_subset s (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
      Fin.prod_univ_two]
  have hz : ((0, 0) : ℤ × ℤ) + ((s 0 : ℤ), (s 1 : ℤ)) = ((s 0 : ℤ), (s 1 : ℤ)) := by simp
  rw [MvPolynomial.monomial_eq, map_mul, mvPolyToLaurent_C, hprod, map_mul, map_pow, map_pow,
    mvPolyToLaurent_X_zero, mvPolyToLaurent_X_one, lx_pow_mul_ly_pow, algebraMap_eq_single,
    lmon_def, AddMonoidAlgebra.single_mul_single, hz, mul_one]

theorem coeff_mvPolyToLaurent_nat (f : MvPolynomial (Fin 2) ℚ) (s : Fin 2 →₀ ℕ) :
    (mvPolyToLaurent f).coeff ((s 0 : ℤ), (s 1 : ℤ)) = f.coeff s := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial u a =>
    rw [mvPolyToLaurent_monomial, AddMonoidAlgebra.coeff_single, MvPolynomial.coeff_monomial]
    simp only [Finsupp.single_apply, Prod.mk.injEq, Int.natCast_inj]
    have hfin : u = s ↔ u 0 = s 0 ∧ u 1 = s 1 := by
      constructor
      · intro h; subst h; exact ⟨rfl, rfl⟩
      · rintro ⟨h0, h1⟩; ext i; fin_cases i <;> assumption
    simp [hfin]
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]

theorem coeff_mvPolyToLaurent_of_neg (f : MvPolynomial (Fin 2) ℚ) {a b : ℤ}
    (h : a < 0 ∨ b < 0) : (mvPolyToLaurent f).coeff (a, b) = 0 := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial u c =>
    rw [mvPolyToLaurent_monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with heq
    · have ha : (u 0 : ℤ) = a := congrArg Prod.fst heq
      have hb : (u 1 : ℤ) = b := congrArg Prod.snd heq
      omega
    · rfl
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, add_zero]

theorem coeff_mvPolyToLaurent (f : MvPolynomial (Fin 2) ℚ) (p : ℤ × ℤ) :
    (mvPolyToLaurent f).coeff p =
      if 0 ≤ p.1 ∧ 0 ≤ p.2 then
        f.coeff (Finsupp.single 0 p.1.toNat + Finsupp.single 1 p.2.toNat)
      else 0 := by
  by_cases hp : 0 ≤ p.1 ∧ 0 ≤ p.2
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hp).elim]
    let s : Fin 2 →₀ ℕ := Finsupp.single 0 p.1.toNat + Finsupp.single 1 p.2.toNat
    have hs0 : (s 0 : ℤ) = p.1 := by simp [s, Int.toNat_of_nonneg hp.1]
    have hs1 : (s 1 : ℤ) = p.2 := by simp [s, Int.toNat_of_nonneg hp.2]
    have hpair : ((s 0 : ℤ), (s 1 : ℤ)) = p := Prod.ext hs0 hs1
    have heq_coeff :
        (mvPolyToLaurent f).coeff p = (mvPolyToLaurent f).coeff ((s 0 : ℤ), (s 1 : ℤ)) := by
      rw [hpair]
    rw [heq_coeff, coeff_mvPolyToLaurent_nat]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hp h).elim]
    exact coeff_mvPolyToLaurent_of_neg f (by omega)

@[simp, grind =] theorem laurentToRatFun_mvPolyToLaurent (f : MvPolynomial (Fin 2) ℚ) :
    laurentToRatFun (mvPolyToLaurent f) = algebraMap (MvPolynomial (Fin 2) ℚ) (RatFun 2) f := by
  have h : laurentToRatFun.comp mvPolyToLaurent =
      IsScalarTower.toAlgHom ℚ (MvPolynomial (Fin 2) ℚ) (RatFun 2) := by
    ext i; fin_cases i <;> simp [ratVar_def]
  exact DFunLike.congr_fun h f

/-- Any Laurent polynomial `L` clears denominators after multiplying by `x₁^u x₂^v`. -/
theorem exists_mvPoly_shift (L : LaurentPoly2) :
    ∃ (u v : ℕ) (f : MvPolynomial (Fin 2) ℚ), mvPolyToLaurent f = L * lmon u v := by
  classical
  let u : ℕ := L.coeff.support.sup fun p ↦ (-p.1).toNat
  let v : ℕ := L.coeff.support.sup fun p ↦ (-p.2).toNat
  let L' : LaurentPoly2 := L * lmon u v
  let f : MvPolynomial (Fin 2) ℚ := ∑ q ∈ L'.coeff.support,
    MvPolynomial.monomial (Finsupp.single 0 q.1.toNat + Finsupp.single 1 q.2.toNat) (L'.coeff q)
  refine ⟨u, v, f, ?_⟩
  have hnonneg : ∀ q ∈ L'.coeff.support, 0 ≤ q.1 ∧ 0 ≤ q.2 := by
    intro q hq
    rw [Finsupp.mem_support_iff] at hq
    have hq' : L'.coeff q = L.coeff (q.1 - u, q.2 - v) := by
      simp [L', lmon_def, AddMonoidAlgebra.coeff_mul_single_apply, sub_eq_add_neg]; rfl
    have hmem : (q.1 - u, q.2 - v) ∈ L.coeff.support := by
      rw [Finsupp.mem_support_iff, ← hq']; exact hq
    have hu : (-(q.1 - u)).toNat ≤ u :=
      Finset.le_sup (f := fun p : ℤ × ℤ ↦ (-p.1).toNat) hmem
    have hv : (-(q.2 - v)).toNat ≤ v :=
      Finset.le_sup (f := fun p : ℤ × ℤ ↦ (-p.2).toNat) hmem
    omega
  rw [map_sum]
  calc ∑ q ∈ L'.coeff.support, mvPolyToLaurent
        (MvPolynomial.monomial (Finsupp.single 0 q.1.toNat + Finsupp.single 1 q.2.toNat)
          (L'.coeff q))
      = ∑ q ∈ L'.coeff.support, AddMonoidAlgebra.single q (L'.coeff q) := by
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        obtain ⟨hq1, hq2⟩ := hnonneg q hq
        rw [mvPolyToLaurent_monomial]
        simp [Int.toNat_of_nonneg hq1, Int.toNat_of_nonneg hq2]
    _ = L' := L'.sum_coeff_single

/-- The canonical embedding `laurentToRatFun : LaurentPoly2 →ₐ[ℚ] RatFun 2` is injective. -/
theorem laurentToRatFun_injective : Function.Injective laurentToRatFun := by
  rw [injective_iff_map_eq_zero]
  intro L hL
  obtain ⟨u, v, f, hf⟩ := exists_mvPoly_shift L
  have hrat : algebraMap (MvPolynomial (Fin 2) ℚ) (RatFun 2) f = 0 := by
    rw [← laurentToRatFun_mvPolyToLaurent, hf, map_mul, hL, zero_mul]
  have hf0 : f = 0 := IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) (RatFun 2)
    (hrat.trans (map_zero _).symm)
  have hmul0 : L * lmon u v = 0 := by rw [← hf, hf0, map_zero]
  calc L = L * (lmon u v * lmon (-u) (-v)) := by simp
    _ = (L * lmon u v) * lmon (-u) (-v) := by rw [mul_assoc]
    _ = 0 := by rw [hmul0, zero_mul]

/-- Every bivariate Laurent polynomial embeds into the initial Laurent polynomial subalgebra
`TauCeti.seedLaurentSubalgebra ℚ (initialSeed B).x`. -/
theorem laurentToRatFun_mem_seedLaurentSubalgebra (B : Matrix (Fin 2) (Fin 2) ℤ)
    (L : LaurentPoly2) :
    laurentToRatFun L ∈ TauCeti.seedLaurentSubalgebra ℚ (initialSeed B).x := by
  have hzpow (i : Fin 2) (k : ℤ) :
      ratVar i ^ k ∈ TauCeti.seedLaurentSubalgebra ℚ (initialSeed B).x := by
    cases k with
    | ofNat m =>
      simpa [initialSeed_x] using
        pow_mem (TauCeti.mem_seedLaurentSubalgebra_self (R := ℚ) (initialSeed B).x i) m
    | negSucc m =>
      simpa [initialSeed_x, zpow_negSucc, inv_pow] using
        pow_mem (TauCeti.inv_mem_seedLaurentSubalgebra (R := ℚ) (initialSeed B).x i) (m + 1)
  rw [laurentToRatFun_apply]
  exact Subalgebra.sum_mem _ fun p _ ↦ Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
    (Subalgebra.mul_mem _ (hzpow 0 p.1) (hzpow 1 p.2))

/-- A non-constant bivariate Laurent polynomial maps to a non-constant rational function. -/
theorem not_isConstRatFun_laurentToRatFun_of_ne {L : LaurentPoly2}
    (hnc : ∀ c : ℚ, L ≠ algebraMap ℚ LaurentPoly2 c) :
    ¬ IsConstRatFun (laurentToRatFun L) := by
  rintro ⟨c, hc⟩
  exact hnc c (laurentToRatFun_injective
    (hc.symm.trans (AlgHom.commutes laurentToRatFun c).symm))

private noncomputable def evalMon (a b : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) :
    Multiplicative (ℤ × ℤ) →* ℚ where
  toFun p := a ^ p.toAdd.1 * b ^ p.toAdd.2
  map_one' := by simp
  map_mul' p q := by
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add₀ ha, zpow_add₀ hb]
    ring

/-- Evaluation of `LaurentPoly2` at nonzero rational numbers `(a, b)`. -/
noncomputable def laurentEval (a b : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) : LaurentPoly2 →ₐ[ℚ] ℚ :=
  AddMonoidAlgebra.lift ℚ ℚ (ℤ × ℤ) (evalMon a b ha hb)

theorem laurentEval_apply_eq_sum (a b : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) (L : LaurentPoly2) :
    laurentEval a b ha hb L = ∑ p ∈ L.coeff.support, L.coeff p * (a ^ p.1 * b ^ p.2) := by
  rw [laurentEval, AddMonoidAlgebra.lift_apply']
  rfl

theorem laurentEval_def (a b : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) :
    ⇑(laurentEval a b ha hb) =
      fun L : LaurentPoly2 ↦ ∑ p ∈ L.coeff.support, L.coeff p * (a ^ p.1 * b ^ p.2) :=
  funext (laurentEval_apply_eq_sum a b ha hb)

@[simp, grind =] theorem laurentEval_lmon (a b : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) (i j : ℤ) :
    laurentEval a b ha hb (lmon i j) = a ^ i * b ^ j := by
  simp [laurentEval, lmon, evalMon]

@[simp, grind =] theorem laurentEval_lx (a b : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) :
    laurentEval a b ha hb lx = a := by
  simp [lx_def]

@[simp, grind =] theorem laurentEval_ly (a b : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) :
    laurentEval a b ha hb ly = b := by
  simp [ly_def]

theorem laurentEval_congr {a b : ℚ} (ha₁ ha₂ : a ≠ 0) (hb₁ hb₂ : b ≠ 0) (L : LaurentPoly2) :
    laurentEval a b ha₁ hb₁ L = laurentEval a b ha₂ hb₂ L := rfl

@[simp, grind =] theorem laurentEval_mvPoly (a b : ℚ) (ha : a ≠ 0) (hb : b ≠ 0)
    (f : MvPolynomial (Fin 2) ℚ) :
    laurentEval a b ha hb (mvPolyToLaurent f) =
      MvPolynomial.eval (fun i : Fin 2 ↦ if i = 0 then a else b) f := by
  have h : (laurentEval a b ha hb).comp mvPolyToLaurent =
      MvPolynomial.aeval (R := ℚ) (fun i : Fin 2 ↦ if i = 0 then a else b) := by
    ext i; fin_cases i <;> simp
  simpa using DFunLike.congr_fun h f

/-- Coordinate-swap `ℚ`-algebra automorphism `x₁ ↔ x₂` of `LaurentPoly2`. -/
noncomputable def swapVars : LaurentPoly2 ≃ₐ[ℚ] LaurentPoly2 :=
  AddMonoidAlgebra.domCongr ℚ ℚ (AddEquiv.prodComm : ℤ × ℤ ≃+ ℤ × ℤ)

theorem swapVars_def :
    swapVars = AddMonoidAlgebra.domCongr ℚ ℚ (AddEquiv.prodComm : ℤ × ℤ ≃+ ℤ × ℤ) := by rfl

@[simp, grind =] theorem coeff_swapVars (L : LaurentPoly2) (p : ℤ × ℤ) :
    (swapVars L).coeff p = L.coeff (p.2, p.1) := by
  rw [swapVars, AddMonoidAlgebra.coeff_domCongr]
  rfl

@[simp, grind =] theorem swapVars_lmon (a b : ℤ) :
    swapVars (lmon a b) = lmon b a := by
  ext p
  simp [coeff_lmon, Prod.ext_iff, and_comm]

@[simp, grind =] theorem laurentEval_swapVars (a b : ℚ) (ha : a ≠ 0) (hb : b ≠ 0)
    (L : LaurentPoly2) :
    laurentEval b a hb ha (swapVars L) = laurentEval a b ha hb L := by
  have h : (laurentEval b a hb ha).comp swapVars.toAlgHom = laurentEval a b ha hb := by
    apply AddMonoidAlgebra.algHom_ext
    · rintro ⟨i, j⟩
      change laurentEval b a hb ha (swapVars (lmon i j)) = laurentEval a b ha hb (lmon i j)
      simp [mul_comm]
    · exact AlgHom.ext fun r ↦ by simp
  exact DFunLike.congr_fun h L

end LaurentAlgebra

/-! ### 2. Non-Negative Laurent Polynomials -/

section NonnegLaurent

/-- A bivariate Laurent polynomial over `ℚ` is *non-negative* if every coefficient is `≥ 0`. -/
def IsNonnegLaurent (L : LaurentPoly2) : Prop :=
  ∀ p : ℤ × ℤ, 0 ≤ L.coeff p

theorem isNonnegLaurent_def :
    IsNonnegLaurent = fun L : LaurentPoly2 ↦ ∀ p : ℤ × ℤ, 0 ≤ L.coeff p := by rfl

@[simp, grind =] theorem isNonnegLaurent_iff (L : LaurentPoly2) :
    IsNonnegLaurent L ↔ ∀ p : ℤ × ℤ, 0 ≤ L.coeff p := by rfl

theorem isNonnegLaurent_zero : IsNonnegLaurent 0 := fun _ ↦ le_rfl

theorem isNonnegLaurent_one : IsNonnegLaurent 1 := by
  intro p; rw [← lmon_zero_zero, coeff_lmon]; split_ifs <;> norm_num

theorem isNonnegLaurent_C {c : ℚ} (hc : 0 ≤ c) :
    IsNonnegLaurent (algebraMap ℚ LaurentPoly2 c) := by
  intro p; rw [coeff_algebraMap]; split_ifs <;> [exact hc; exact le_rfl]

theorem isNonnegLaurent_lmon (a b : ℤ) : IsNonnegLaurent (lmon a b) := by
  intro p; rw [coeff_lmon]; split_ifs <;> norm_num

theorem isNonnegLaurent_lx : IsNonnegLaurent lx := by
  rw [lx_def]; exact isNonnegLaurent_lmon 1 0

theorem isNonnegLaurent_ly : IsNonnegLaurent ly := by
  rw [ly_def]; exact isNonnegLaurent_lmon 0 1

theorem IsNonnegLaurent.add {L₁ L₂ : LaurentPoly2}
    (h₁ : IsNonnegLaurent L₁) (h₂ : IsNonnegLaurent L₂) : IsNonnegLaurent (L₁ + L₂) :=
  fun p ↦ add_nonneg (h₁ p) (h₂ p)

theorem IsNonnegLaurent.smul {c : ℚ} (hc : 0 ≤ c) {L : LaurentPoly2}
    (hL : IsNonnegLaurent L) : IsNonnegLaurent (c • L) :=
  fun p ↦ mul_nonneg hc (hL p)

theorem IsNonnegLaurent.mul {L₁ L₂ : LaurentPoly2}
    (h₁ : IsNonnegLaurent L₁) (h₂ : IsNonnegLaurent L₂) : IsNonnegLaurent (L₁ * L₂) := by
  classical
  intro p
  rw [AddMonoidAlgebra.coeff_mul]
  refine Finsupp.sum_nonneg fun p₁ _ ↦ Finsupp.sum_nonneg fun p₂ _ ↦ ?_
  split_ifs
  · exact mul_nonneg (h₁ p₁) (h₂ p₂)
  · exact le_rfl

theorem isNonnegLaurent_natCast_mul_lmon (n : ℕ) (a b : ℤ) :
    IsNonnegLaurent ((n : LaurentPoly2) * lmon a b) := by
  rw [← map_natCast (algebraMap ℚ LaurentPoly2) n]
  exact IsNonnegLaurent.mul (isNonnegLaurent_C (Nat.cast_nonneg n)) (isNonnegLaurent_lmon a b)

theorem IsNonnegLaurent.pow {L : LaurentPoly2} (hL : IsNonnegLaurent L) (n : ℕ) :
    IsNonnegLaurent (L ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isNonnegLaurent_one
  | succ n ih => rw [pow_succ]; exact ih.mul hL

theorem isNonnegLaurent_sum {ι : Type*} (s : Finset ι) (f : ι → LaurentPoly2)
    (hf : ∀ i ∈ s, IsNonnegLaurent (f i)) : IsNonnegLaurent (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isNonnegLaurent_zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

theorem isNonnegLaurent_prod {ι : Type*} (s : Finset ι) (f : ι → LaurentPoly2)
    (hf : ∀ i ∈ s, IsNonnegLaurent (f i)) : IsNonnegLaurent (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact isNonnegLaurent_one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

theorem isNonnegLaurent_mvPolyToLaurent {f : MvPolynomial (Fin 2) ℚ}
    (hf : ∀ s, 0 ≤ f.coeff s) : IsNonnegLaurent (mvPolyToLaurent f) := by
  intro p; rw [coeff_mvPolyToLaurent]; split_ifs <;> [exact hf _; exact le_rfl]

theorem IsNonnegLaurent.swapVars_iff {L : LaurentPoly2} :
    IsNonnegLaurent (swapVars L) ↔ IsNonnegLaurent L := by
  refine ⟨fun h p ↦ ?_, fun h p ↦ ?_⟩
  · have := h (p.2, p.1); rw [coeff_swapVars] at this; exact this
  · rw [coeff_swapVars]; exact h (p.2, p.1)

theorem IsNonnegLaurent.coeff_add_le_left {L₁ L₂ : LaurentPoly2} (h₂ : IsNonnegLaurent L₂)
    (p : ℤ × ℤ) : L₁.coeff p ≤ (L₁ + L₂).coeff p := by
  simp [le_add_of_nonneg_right (h₂ p)]

theorem IsNonnegLaurent.coeff_add_le_right {L₁ L₂ : LaurentPoly2} (h₁ : IsNonnegLaurent L₁)
    (p : ℤ × ℤ) : L₂.coeff p ≤ (L₁ + L₂).coeff p := by
  simp [le_add_of_nonneg_left (h₁ p)]

theorem IsNonnegLaurent.coeff_mul_ge {L₁ L₂ : LaurentPoly2}
    (h₁ : IsNonnegLaurent L₁) (h₂ : IsNonnegLaurent L₂) (p₁ p₂ : ℤ × ℤ) :
    L₁.coeff p₁ * L₂.coeff p₂ ≤ (L₁ * L₂).coeff (p₁ + p₂) := by
  classical
  by_cases hp₁ : p₁ ∈ L₁.coeff.support
  · by_cases hp₂ : p₂ ∈ L₂.coeff.support
    · rw [AddMonoidAlgebra.coeff_mul]
      let g : (ℤ × ℤ) → ℚ → ℚ := fun x a ↦
        ∑ y ∈ L₂.coeff.support, if x + y = p₁ + p₂ then a * L₂.coeff y else 0
      have hterm : L₁.coeff p₁ * L₂.coeff p₂ ≤ g p₁ (L₁.coeff p₁) := by
        dsimp only [g]
        calc L₁.coeff p₁ * L₂.coeff p₂
            = if p₁ + p₂ = p₁ + p₂ then L₁.coeff p₁ * L₂.coeff p₂ else 0 := by simp
          _ ≤ ∑ y ∈ L₂.coeff.support,
                if p₁ + y = p₁ + p₂ then L₁.coeff p₁ * L₂.coeff y else 0 := by
              refine Finset.single_le_sum (f := fun y : ℤ × ℤ ↦
                if p₁ + y = p₁ + p₂ then L₁.coeff p₁ * L₂.coeff y else 0) (fun y _ ↦ ?_) hp₂
              split_ifs <;> [exact mul_nonneg (h₁ p₁) (h₂ y); exact le_rfl]
      have houter : g p₁ (L₁.coeff p₁) ≤ ∑ x ∈ L₁.coeff.support, g x (L₁.coeff x) := by
        refine Finset.single_le_sum (f := fun x ↦ g x (L₁.coeff x)) (fun x _ ↦ ?_) hp₁
        exact Finset.sum_nonneg fun y _ ↦ by
          split_ifs <;> [exact mul_nonneg (h₁ x) (h₂ y); exact le_rfl]
      exact hterm.trans houter
    · rw [Finsupp.notMem_support_iff.mp hp₂, mul_zero]
      exact h₁.mul h₂ (p₁ + p₂)
  · rw [Finsupp.notMem_support_iff.mp hp₁, zero_mul]
    exact h₁.mul h₂ (p₁ + p₂)

theorem IsNonnegLaurent.mem_support_add_left {L₁ L₂ : LaurentPoly2}
    (h₁ : IsNonnegLaurent L₁) (h₂ : IsNonnegLaurent L₂) {p : ℤ × ℤ}
    (hp : p ∈ L₁.coeff.support) : p ∈ (L₁ + L₂).coeff.support := by
  rw [Finsupp.mem_support_iff] at hp ⊢
  have hpos : 0 < L₁.coeff p := lt_of_le_of_ne (h₁ p) hp.symm
  exact (lt_of_lt_of_le hpos (h₂.coeff_add_le_left p)).ne'

theorem IsNonnegLaurent.mem_support_add_right {L₁ L₂ : LaurentPoly2}
    (h₁ : IsNonnegLaurent L₁) (h₂ : IsNonnegLaurent L₂) {p : ℤ × ℤ}
    (hp : p ∈ L₂.coeff.support) : p ∈ (L₁ + L₂).coeff.support := by
  rw [add_comm]; exact h₂.mem_support_add_left h₁ hp

theorem IsNonnegLaurent.mem_support_mul {L₁ L₂ : LaurentPoly2}
    (h₁ : IsNonnegLaurent L₁) (h₂ : IsNonnegLaurent L₂) {p₁ p₂ : ℤ × ℤ}
    (hp₁ : p₁ ∈ L₁.coeff.support) (hp₂ : p₂ ∈ L₂.coeff.support) :
    p₁ + p₂ ∈ (L₁ * L₂).coeff.support := by
  rw [Finsupp.mem_support_iff] at hp₁ hp₂ ⊢
  have h1 : 0 < L₁.coeff p₁ := lt_of_le_of_ne (h₁ p₁) hp₁.symm
  have h2 : 0 < L₂.coeff p₂ := lt_of_le_of_ne (h₂ p₂) hp₂.symm
  exact (lt_of_lt_of_le (mul_pos h1 h2) (h₁.coeff_mul_ge h₂ p₁ p₂)).ne'

theorem IsNonnegLaurent.mem_support_pow {L : LaurentPoly2} (hL : IsNonnegLaurent L)
    {p : ℤ × ℤ} (hp : p ∈ L.coeff.support) :
    ∀ n : ℕ, 0 < n → (n • p) ∈ (L ^ n).coeff.support
  | 0, hn => by omega
  | 1, _ => by simpa using hp
  | n + 2, _ => by
    rw [pow_succ, succ_nsmul]
    exact (hL.pow (n + 1)).mem_support_mul hL
      (hL.mem_support_pow hp (n + 1) (Nat.succ_pos n)) hp

theorem laurentEval_nonneg {a b : ℚ} (ha : 0 < a) (hb : 0 < b) {L : LaurentPoly2}
    (hL : IsNonnegLaurent L) : 0 ≤ laurentEval a b ha.ne' hb.ne' L := by
  rw [laurentEval_apply_eq_sum]
  refine Finset.sum_nonneg fun p _ ↦ mul_nonneg (hL p) (mul_nonneg (zpow_nonneg ha.le _)
    (zpow_nonneg hb.le _))

theorem laurentEval_term_le {a b : ℚ} (ha : 0 < a) (hb : 0 < b) {L : LaurentPoly2}
    (hL : IsNonnegLaurent L) (p : ℤ × ℤ) :
    L.coeff p * (a ^ p.1 * b ^ p.2) ≤ laurentEval a b ha.ne' hb.ne' L := by
  by_cases hp : p ∈ L.coeff.support
  · rw [laurentEval_apply_eq_sum]
    exact Finset.single_le_sum (fun q _ ↦
      mul_nonneg (hL q) (mul_nonneg (zpow_nonneg ha.le _) (zpow_nonneg hb.le _))) hp
  · rw [Finsupp.notMem_support_iff.mp hp, zero_mul]
    exact laurentEval_nonneg ha hb hL

theorem laurentEval_pos {a b : ℚ} (ha : 0 < a) (hb : 0 < b) {L : LaurentPoly2}
    (hL : IsNonnegLaurent L) (hne : L ≠ 0) : 0 < laurentEval a b ha.ne' hb.ne' L := by
  have hsup : L.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h0; exact hne (AddMonoidAlgebra.coeff_inj.mp h0)
  obtain ⟨p, hp⟩ := hsup
  have hc : 0 < L.coeff p := lt_of_le_of_ne (hL p) (Finsupp.mem_support_iff.mp hp).symm
  exact lt_of_lt_of_le (mul_pos hc (mul_pos (zpow_pos ha _) (zpow_pos hb _)))
    (laurentEval_term_le ha hb hL p)

theorem isNonnegLaurent_prod_sub_of_le {ι : Type*} (s : Finset ι) (P Q : ι → LaurentPoly2)
    (hP : ∀ i ∈ s, IsNonnegLaurent (P i)) (hQP : ∀ i ∈ s, IsNonnegLaurent (Q i - P i)) :
    IsNonnegLaurent (∏ i ∈ s, Q i - ∏ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, sub_self]
    exact isNonnegLaurent_zero
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hQa : IsNonnegLaurent (Q a) := by
      have := (hP a (Finset.mem_insert_self a s)).add (hQP a (Finset.mem_insert_self a s))
      simpa using this
    have hQs : IsNonnegLaurent (∏ i ∈ s, Q i) := isNonnegLaurent_prod s Q fun i hi ↦ by
      have := (hP i (Finset.mem_insert_of_mem hi)).add (hQP i (Finset.mem_insert_of_mem hi))
      simpa using this
    have hid : Q a * ∏ i ∈ s, Q i - P a * ∏ i ∈ s, P i =
        (Q a - P a) * ∏ i ∈ s, Q i + P a * (∏ i ∈ s, Q i - ∏ i ∈ s, P i) := by ring
    rw [hid]
    exact ((hQP a (Finset.mem_insert_self a s)).mul hQs).add
      ((hP a (Finset.mem_insert_self a s)).mul
        (ih (fun i hi ↦ hP i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hQP i (Finset.mem_insert_of_mem hi))))

end NonnegLaurent

end Papers.arxiv_2501_09435
