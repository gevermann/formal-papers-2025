module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennady Khalimov, Yevgen Kotukh,
   "Cryptographic Strengthening of MST3 cryptosystem via Automorphism Group of Suzuki Function
   Fields", arXiv:2504.07318, https://arxiv.org/abs/2504.07318. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.AdjoinRoot
public import Papers.arxiv_2504_07318.SuzukiGroup

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The Suzuki Function Field $S = K(x, y)$ and its Automorphism Group

This module formalizes the Suzuki algebraic function field $S = K(x, y)$ defined by
$y^q + y = x^{2 q_0}(x^q + x)$ over $K = \mathbb{F}_q$ ($q = 2^{2s+1} = 2 q_0^2$, $q_0 = 2^s$,
$s \ge 1$) and its automorphism group from `arXiv:2504.07318` ("The Automorphism Group of the
Suzuki Function Field", `paper.md:28-58`).

## Main definitions

* `suzukiPoly K s`: the defining polynomial $Y^q + Y - x^{2 q_0}(x^q + x) \in K(x)[Y]$.
* `SuzukiFunctionField K s`: the quotient algebra `AdjoinRoot (suzukiPoly K s)` with generators
  `suzukiX` and `suzukiY`.
* `decompAut`, `decompAutHom`: the faithful $K$-algebra automorphism action of $A(P_\infty)$ on
  $S$ given by $\sigma(x) = a x + b$ and $\sigma(y) = a^{2 q_0 + 1} y + a b^{2 q_0} x + c$
  (`paper.md:36-41`).


## Main results

* `irreducible_suzukiPoly`: proves `suzukiPoly K s` is irreducible over $K(x)$ for every
  $s \ge 1$ and $K = \mathbb{F}_q$, endowing `SuzukiFunctionField K s` with a field structure.
* `finrank_suzukiFunctionField`, `isGalois_suzukiFunctionField`: proves $[S : K(x)] = q$ and
  $S / K(x)$ is Galois (`paper.md:30`).
* `decompAutHom_injective`: proves $A(P_\infty) \hookrightarrow \mathrm{Aut}_K(S)$ is an
  injective group homomorphism matching the triple multiplication law (`paper.md:52`).

-/

public section

namespace Papers.arxiv_2504_07318

open Polynomial

section SuzukiPolyDefs

/-- The defining polynomial $Y^q + Y - x^{2 q_0}(x^q + x) \in K(x)[Y]$ of the Suzuki function
field (`paper.md:30`). -/
public noncomputable def suzukiPoly (K : Type*) (s : ℕ) [Field K] :
    Polynomial (RatFunc K) :=
  Polynomial.X ^ suzukiQ s + Polynomial.X -
    Polynomial.C (RatFunc.X ^ (2 * suzukiQ0 s) * (RatFunc.X ^ suzukiQ s + RatFunc.X))

/-- The Suzuki function field $S = K(x, y) = K(x)[Y] / (Y^q + Y - x^{2 q_0}(x^q + x))$
(`paper.md:30`). -/
public abbrev SuzukiFunctionField (K : Type*) (s : ℕ) [Field K] :=
  AdjoinRoot (suzukiPoly K s)

/-- The rational-function generator $x \in S = K(x, y)$. -/
public noncomputable def suzukiX (K : Type*) (s : ℕ) [Field K] :
    SuzukiFunctionField K s :=
  AdjoinRoot.of (suzukiPoly K s) RatFunc.X

/-- Defining identity for `suzukiX K s`. -/
public theorem suzukiX_eq (K : Type*) (s : ℕ) [Field K] :
    suzukiX K s = AdjoinRoot.of (suzukiPoly K s) RatFunc.X := by
  rw [suzukiX]

/-- The algebraic generator $y \in S = K(x, y)$ satisfying $y^q + y = x^{2 q_0}(x^q + x)$. -/
public noncomputable def suzukiY (K : Type*) (s : ℕ) [Field K] :
    SuzukiFunctionField K s :=
  AdjoinRoot.root (suzukiPoly K s)

/-- Defining identity for `suzukiY K s`. -/
public theorem suzukiY_eq (K : Type*) (s : ℕ) [Field K] :
    suzukiY K s = AdjoinRoot.root (suzukiPoly K s) := by
  rw [suzukiY]

variable {K : Type*} [Field K] {s : ℕ}

/-- The defining Suzuki curve equation $y^q + y = x^{2 q_0}(x^q + x)$ in `SuzukiFunctionField K s`
(`paper.md:30`). -/
public theorem suzuki_curve_eq :
    (suzukiY K s) ^ suzukiQ s + suzukiY K s =
      (suzukiX K s) ^ (2 * suzukiQ0 s) * ((suzukiX K s) ^ suzukiQ s + suzukiX K s) := by
  have hroot :
      Polynomial.eval₂ (AdjoinRoot.of (suzukiPoly K s)) (suzukiY K s)
        (Polynomial.X ^ suzukiQ s + Polynomial.X -
          Polynomial.C (RatFunc.X ^ (2 * suzukiQ0 s) * (RatFunc.X ^ suzukiQ s + RatFunc.X))) =
      0 := AdjoinRoot.eval₂_root (suzukiPoly K s)
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_C, map_mul, map_pow, map_add, map_pow] at hroot
  exact sub_eq_zero.mp hroot

/-- `suzukiPoly K s` is monic of degree $q = 2^{2s+1}$ for $s \ge 1$. -/
public theorem suzukiPoly_monic (hs : 1 ≤ s) : (suzukiPoly K s).Monic := by
  have hq : 2 ≤ suzukiQ s := by
    have := suzukiQ_ge_eight hs
    omega
  have hdeg1 : (Polynomial.X : Polynomial (RatFunc K)).natDegree <
      (Polynomial.X ^ suzukiQ s : Polynomial (RatFunc K)).natDegree := by
    simp only [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
    omega
  have h1 : (Polynomial.X ^ suzukiQ s + Polynomial.X : Polynomial (RatFunc K)).Monic :=
    (Polynomial.monic_X_pow (suzukiQ s)).add_of_left
      (by
        rw [Polynomial.degree_X, Polynomial.degree_X_pow]
        exact_mod_cast (show 1 < suzukiQ s by omega))
  have hdeg2 :
      (Polynomial.C (RatFunc.X ^ (2 * suzukiQ0 s) * (RatFunc.X ^ suzukiQ s + RatFunc.X)) :
          Polynomial (RatFunc K)).degree <
        (Polynomial.X ^ suzukiQ s + Polynomial.X : Polynomial (RatFunc K)).degree := by
    have hdeg_add :
        (Polynomial.X ^ suzukiQ s + Polynomial.X : Polynomial (RatFunc K)).degree =
          (suzukiQ s : WithBot ℕ) := by
      rw [Polynomial.degree_add_eq_left_of_degree_lt]
      · exact Polynomial.degree_X_pow _
      · rw [Polynomial.degree_X, Polynomial.degree_X_pow]
        exact_mod_cast (show 1 < suzukiQ s by omega)
    rw [hdeg_add]
    exact lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast (show 0 < suzukiQ s by omega))
  exact h1.sub_of_left hdeg2

/-- Degree of `suzukiPoly K s` is $q = 2^{2s+1}$ for $s \ge 1$. -/
public theorem suzukiPoly_natDegree (hs : 1 ≤ s) :
    (suzukiPoly K s).natDegree = suzukiQ s := by
  have h1 : (Polynomial.X ^ suzukiQ s + Polynomial.X : Polynomial (RatFunc K)).natDegree =
      suzukiQ s := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow _
    · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
      have := suzukiQ_ge_eight hs
      omega
  have h2 :
      (Polynomial.C (RatFunc.X ^ (2 * suzukiQ0 s) * (RatFunc.X ^ suzukiQ s + RatFunc.X)) :
          Polynomial (RatFunc K)).natDegree
        < (Polynomial.X ^ suzukiQ s + Polynomial.X : Polynomial (RatFunc K)).natDegree := by
    rw [Polynomial.natDegree_C, h1]
    have := suzukiQ_ge_eight hs
    omega
  rw [suzukiPoly, Polynomial.natDegree_sub_eq_left_of_natDegree_lt h2, h1]

/-- In characteristic $2$, the derivative of `suzukiPoly K s` is $1$, so it is separable. -/
public theorem suzukiPoly_separable [CharP K 2] : (suzukiPoly K s).Separable := by
  have hchar : CharP (RatFunc K) 2 :=
    charP_of_injective_algebraMap (algebraMap K (RatFunc K)).injective 2
  have hderiv : Polynomial.derivative (suzukiPoly K s) = 1 := by
    simp only [suzukiPoly, map_sub, map_add, Polynomial.derivative_X_pow, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero]
    have hq_even : ((suzukiQ s : ℕ) : RatFunc K) = 0 :=
      (CharP.cast_eq_zero_iff (RatFunc K) 2 _).mpr (two_dvd_suzukiQ s)
    simp [hq_even]
  rw [Polynomial.Separable, hderiv]
  exact isCoprime_one_right

/-- Evaluation characterization of `suzukiPoly K s` under any ring homomorphism. -/
public theorem eval₂_suzukiPoly_eq_zero_iff {R : Type*} [CommRing R] (f : RatFunc K →+* R) (y : R) :
    Polynomial.eval₂ f y (suzukiPoly K s) = 0 ↔
      y ^ suzukiQ s + y =
        f (RatFunc.X ^ (2 * suzukiQ0 s) * (RatFunc.X ^ suzukiQ s + RatFunc.X)) := by
  simp only [suzukiPoly, Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_X_pow,
    Polynomial.eval₂_X, Polynomial.eval₂_C, sub_eq_zero]

end SuzukiPolyDefs

section Irreducibility

variable {K : Type*} [Field K] {s : ℕ}

private lemma ratFunc_X_pow_add_X_ne_zero (hs : 1 ≤ s) :
    (Polynomial.X ^ suzukiQ s + Polynomial.X : Polynomial K) ≠ 0 := by
  intro h
  have hdeg : (Polynomial.X ^ suzukiQ s + Polynomial.X : Polynomial K).natDegree = suzukiQ s := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow _
    · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
      have := suzukiQ_ge_eight hs
      omega
  rw [h, Polynomial.natDegree_zero] at hdeg
  have := suzukiQ_ge_eight hs
  omega

/-- `suzukiPoly K s` has no root in $K(x)$ for $s \ge 1$. -/
public theorem suzukiPoly_no_root (hs : 1 ≤ s) (r : RatFunc K) :
    (suzukiPoly K s).eval r ≠ 0 := by
  intro hroot
  simp only [suzukiPoly, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hroot
  obtain ⟨u, v, hv, huv⟩ := IsFractionRing.div_surjective (A := Polynomial K) r
  have hv0 : (v : Polynomial K) ≠ 0 := nonZeroDivisors.ne_zero hv
  have hval0 : algebraMap (Polynomial K) (RatFunc K) (v : Polynomial K) ≠ 0 :=
    RatFunc.algebraMap_ne_zero hv0
  rw [← huv] at hroot
  have hq : 1 ≤ suzukiQ s := by
    have := suzukiQ_ge_eight hs
    omega
  have hclear :
      algebraMap (Polynomial K) (RatFunc K) (u ^ suzukiQ s +
        u * (v : Polynomial K) ^ (suzukiQ s - 1)) =
        algebraMap (Polynomial K) (RatFunc K)
          ((v : Polynomial K) ^ suzukiQ s *
            (Polynomial.X ^ (2 * suzukiQ0 s) * (Polynomial.X ^ suzukiQ s + Polynomial.X))) := by
    simp only [map_add, map_mul, map_pow]
    have hX : algebraMap (Polynomial K) (RatFunc K) Polynomial.X = RatFunc.X := rfl
    rw [hX]
    have hmul := congrArg
      (fun z : RatFunc K ↦ z * (algebraMap (Polynomial K) (RatFunc K) v) ^ suzukiQ s) hroot
    have hpow_ne : (algebraMap (Polynomial K) (RatFunc K) v) ^ suzukiQ s ≠ 0 :=
      pow_ne_zero _ hval0
    have hlhs :
        ((algebraMap (Polynomial K) (RatFunc K) u / algebraMap (Polynomial K) (RatFunc K) v) ^
            suzukiQ s +
          algebraMap (Polynomial K) (RatFunc K) u / algebraMap (Polynomial K) (RatFunc K) v) *
          (algebraMap (Polynomial K) (RatFunc K) v) ^ suzukiQ s =
        (algebraMap (Polynomial K) (RatFunc K) u) ^ suzukiQ s +
          algebraMap (Polynomial K) (RatFunc K) u *
            (algebraMap (Polynomial K) (RatFunc K) v) ^ (suzukiQ s - 1) := by
      rw [add_mul, div_pow, div_mul_cancel₀ _ hpow_ne]
      congr 1
      have hexp :
          (algebraMap (Polynomial K) (RatFunc K) v) ^ suzukiQ s =
            algebraMap (Polynomial K) (RatFunc K) v *
              (algebraMap (Polynomial K) (RatFunc K) v) ^ (suzukiQ s - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hq]
      rw [hexp, ← mul_assoc, div_mul_cancel₀ _ hval0]
    rw [hlhs] at hmul
    simpa only [mul_comm] using hmul
  have hpoly :
      u ^ suzukiQ s + u * (v : Polynomial K) ^ (suzukiQ s - 1) =
        (v : Polynomial K) ^ suzukiQ s *
          (Polynomial.X ^ (2 * suzukiQ0 s) * (Polynomial.X ^ suzukiQ s + Polynomial.X)) :=
    RatFunc.algebraMap_injective K hclear
  have hXq_ne : (Polynomial.X ^ suzukiQ s + Polynomial.X : Polynomial K) ≠ 0 :=
    ratFunc_X_pow_add_X_ne_zero hs
  have hXq_deg : (Polynomial.X ^ suzukiQ s + Polynomial.X : Polynomial K).natDegree =
    suzukiQ s := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow _
    · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
      have := suzukiQ_ge_eight hs
      omega
  have hrhs_ne :
      (v : Polynomial K) ^ suzukiQ s *
          (Polynomial.X ^ (2 * suzukiQ0 s) * (Polynomial.X ^ suzukiQ s + Polynomial.X)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hv0) (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hXq_ne)
  have hrhs_deg :
      ((v : Polynomial K) ^ suzukiQ s *
          (Polynomial.X ^ (2 * suzukiQ0 s) * (Polynomial.X ^ suzukiQ s + Polynomial.X))).natDegree =
        suzukiQ s * (v : Polynomial K).natDegree + 2 * suzukiQ0 s + suzukiQ s := by
    rw [Polynomial.natDegree_mul (pow_ne_zero _ hv0)
        (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hXq_ne),
      Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hXq_ne,
      Polynomial.natDegree_pow, Polynomial.natDegree_X_pow, hXq_deg]
    ring
  by_cases hu0 : u = 0
  · subst hu0
    exact hrhs_ne (by
      simpa only [zero_pow (by omega : suzukiQ s ≠ 0), zero_mul, add_zero] using hpoly.symm)
  · by_cases hle : u.natDegree ≤ (v : Polynomial K).natDegree
    · have h1 : (u ^ suzukiQ s).natDegree ≤ suzukiQ s * (v : Polynomial K).natDegree := by
        rw [Polynomial.natDegree_pow]
        exact Nat.mul_le_mul_left _ hle
      have h2 : (u * (v : Polynomial K) ^ (suzukiQ s - 1)).natDegree ≤
          suzukiQ s * (v : Polynomial K).natDegree := by
        rw [Polynomial.natDegree_mul hu0 (pow_ne_zero _ hv0), Polynomial.natDegree_pow]
        calc
          u.natDegree + (suzukiQ s - 1) * (v : Polynomial K).natDegree
              ≤ (v : Polynomial K).natDegree + (suzukiQ s - 1) * (v : Polynomial K).natDegree :=
            Nat.add_le_add_right hle _
          _ = suzukiQ s * (v : Polynomial K).natDegree := by
            have := Nat.sub_add_cancel hq
            calc
              (v : Polynomial K).natDegree + (suzukiQ s - 1) * (v : Polynomial K).natDegree
                  = (1 + (suzukiQ s - 1)) * (v : Polynomial K).natDegree := by ring
              _ = suzukiQ s * (v : Polynomial K).natDegree := by rw [add_comm, this]
      have hlhs_le :
          (u ^ suzukiQ s + u * (v : Polynomial K) ^ (suzukiQ s - 1)).natDegree ≤
            suzukiQ s * (v : Polynomial K).natDegree :=
        le_trans (Polynomial.natDegree_add_le _ _) (max_le h1 h2)
      rw [hpoly, hrhs_deg] at hlhs_le
      have := suzukiQ_ge_eight hs
      omega
    · have hlt : (v : Polynomial K).natDegree < u.natDegree := Nat.lt_of_not_ge hle
      have hlt_deg :
          (u * (v : Polynomial K) ^ (suzukiQ s - 1)).natDegree < (u ^ suzukiQ s).natDegree := by
        rw [Polynomial.natDegree_mul hu0 (pow_ne_zero _ hv0), Polynomial.natDegree_pow,
          Polynomial.natDegree_pow]
        have hq2 : 2 ≤ suzukiQ s := by
          have := suzukiQ_ge_eight hs
          omega
        nlinarith [Nat.sub_add_cancel hq]
      have hlhs_deg :
          (u ^ suzukiQ s + u * (v : Polynomial K) ^ (suzukiQ s - 1)).natDegree =
            suzukiQ s * u.natDegree := by
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt_deg, Polynomial.natDegree_pow]
      have heq_deg := congrArg Polynomial.natDegree hpoly
      rw [hlhs_deg, hrhs_deg] at heq_deg
      have hmod := congrArg (· % suzukiQ s) heq_deg
      have hlt_q : 2 * suzukiQ0 s < suzukiQ s := two_mul_suzukiQ0_lt_suzukiQ hs
      have hpos_q0 : 0 < 2 * suzukiQ0 s := by
        have := suzukiQ0_ge_two hs
        omega
      have hlhs_mod : suzukiQ s * u.natDegree % suzukiQ s = 0 := Nat.mul_mod_right _ _
      have hrhs_mod :
          (suzukiQ s * (v : Polynomial K).natDegree + 2 * suzukiQ0 s + suzukiQ s) % suzukiQ s =
            2 * suzukiQ0 s := by
        have hre :
            suzukiQ s * (v : Polynomial K).natDegree + 2 * suzukiQ0 s + suzukiQ s =
              2 * suzukiQ0 s + suzukiQ s * ((v : Polynomial K).natDegree + 1) := by ring
        rw [hre, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_q]
      rw [hlhs_mod, hrhs_mod] at hmod
      omega

/-- Affine $K$-algebra automorphism of $K[X]$ sending $X \mapsto a X + b$. -/
private noncomputable def polyAffineEquiv (a : Kˣ) (b : K) :
    Polynomial K ≃ₐ[K] Polynomial K :=
  AlgEquiv.ofAlgHom
    (Polynomial.aeval (Polynomial.C (a : K) * Polynomial.X + Polynomial.C b))
    (Polynomial.aeval (Polynomial.C (a⁻¹ : K) * Polynomial.X - Polynomial.C ((a⁻¹ : K) * b)))
    (by
      apply Polynomial.algHom_ext
      simp only [AlgHom.comp_apply, AlgHom.id_apply, Polynomial.aeval_X, map_sub,
        map_mul, Polynomial.aeval_C, Polynomial.algebraMap_eq]
      calc
        Polynomial.C (a⁻¹ : K) * (Polynomial.C (a : K) * Polynomial.X + Polynomial.C b) -
            Polynomial.C (a⁻¹ : K) * Polynomial.C b
            = Polynomial.C ((a⁻¹ : K) * (a : K)) * Polynomial.X +
                Polynomial.C (a⁻¹ : K) * Polynomial.C b -
                Polynomial.C (a⁻¹ : K) * Polynomial.C b := by
                  simp only [map_mul]; ring
        _ = Polynomial.X := by simp)
    (by
      apply Polynomial.algHom_ext
      simp only [AlgHom.comp_apply, AlgHom.id_apply, Polynomial.aeval_X, map_add,
        map_mul, Polynomial.aeval_C, Polynomial.algebraMap_eq]
      calc
        Polynomial.C (a : K) *
            (Polynomial.C (a⁻¹ : K) * Polynomial.X - Polynomial.C (a⁻¹ : K) * Polynomial.C b) +
          Polynomial.C b
            = Polynomial.C ((a : K) * (a⁻¹ : K)) * Polynomial.X -
                Polynomial.C ((a : K) * (a⁻¹ : K)) * Polynomial.C b + Polynomial.C b := by
                  simp only [map_mul]; ring
        _ = Polynomial.X := by simp)

/-- Affine $K$-algebra automorphism of $K(x) = \mathrm{RatFunc}\, K$ sending $x \mapsto a x + b$. -/
public noncomputable def ratFuncAffineEquiv (a : Kˣ) (b : K) :
    RatFunc K ≃ₐ[K] RatFunc K :=
  IsFractionRing.algEquivOfAlgEquiv (polyAffineEquiv a b)

/-- Action of `ratFuncAffineEquiv a b` on `RatFunc.X`. -/
@[simp]
public theorem ratFuncAffineEquiv_X (a : Kˣ) (b : K) :
    ratFuncAffineEquiv a b RatFunc.X = RatFunc.C (a : K) * RatFunc.X + RatFunc.C b := by
  have hX : (RatFunc.X : RatFunc K) = algebraMap (Polynomial K) (RatFunc K) Polynomial.X := rfl
  rw [hX, ratFuncAffineEquiv, IsFractionRing.algEquivOfAlgEquiv_algebraMap]
  have hpolyX : (polyAffineEquiv a b) Polynomial.X =
      Polynomial.C (a : K) * Polynomial.X + Polynomial.C b := by
    dsimp only [polyAffineEquiv]
    rw [AlgEquiv.ofAlgHom_apply, Polynomial.aeval_X]
  rw [hpolyX, map_add, map_mul]
  rfl

/-- Action of `ratFuncAffineEquiv a b` on constants `RatFunc.C c`. -/
@[simp]
public theorem ratFuncAffineEquiv_C (a : Kˣ) (b c : K) :
    ratFuncAffineEquiv a b (RatFunc.C c) = RatFunc.C c :=
  (ratFuncAffineEquiv a b).commutes c

/-- Irreducibility of the Suzuki defining polynomial $Y^q + Y - x^{2 q_0}(x^q + x)$ over $K(x)$
for every $s \ge 1$ and finite field $K$ of order $q = 2^{2s+1}$ (`paper.md:30`). -/
public theorem irreducible_suzukiPoly [Fintype K] [CharP K 2]
    (hs : 1 ≤ s) (hcard : Fintype.card K = suzukiQ s) :
    Irreducible (suzukiPoly K s) := by
  classical
  have hP_monic : (suzukiPoly K s).Monic := suzukiPoly_monic hs
  have hP_deg : (suzukiPoly K s).natDegree = suzukiQ s := suzukiPoly_natDegree hs
  have hP_ne_zero : suzukiPoly K s ≠ 0 := hP_monic.ne_zero
  have hP_not_unit : ¬IsUnit (suzukiPoly K s) := by
    rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hP_ne_zero, hP_deg]
    have := suzukiQ_ge_eight hs
    exact_mod_cast (show suzukiQ s ≠ 0 by omega)
  obtain ⟨p₀, hp₀_irr, hp₀_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hP_not_unit hP_ne_zero
  -- Normalize p₀ to a monic irreducible factor p ∣ suzukiPoly K s.
  let p : Polynomial (RatFunc K) := p₀ * Polynomial.C p₀.leadingCoeff⁻¹
  have hp_assoc : Associated p₀ p :=
    associated_mul_unit_right p₀ _
      (Polynomial.isUnit_C.mpr
        (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp₀_irr.ne_zero)).isUnit)
  have hp_irr : Irreducible p := hp_assoc.irreducible hp₀_irr
  have hp_dvd : p ∣ suzukiPoly K s := hp_assoc.symm.dvd.trans hp₀_dvd
  have hp_monic : p.Monic := Polynomial.monic_mul_leadingCoeff_inv hp₀_irr.ne_zero
  have hp_deg_pos : 1 ≤ p.natDegree := by
    have h0 : p.natDegree ≠ 0 := by
      intro hz
      exact hp_irr.not_isUnit (Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree hp_monic.ne_zero, hz]; rfl))
    omega
  -- We show p.natDegree = suzukiQ s, so p = suzukiPoly K s.
  have hp_deg_ne_one : p.natDegree ≠ 1 := by
    intro h1
    have hroot : p.eval (-p.coeff 0) = 0 := by
      have hp_eq : p = Polynomial.X + Polynomial.C (p.coeff 0) := by
        ext n
        rcases n with _ | _ | n
        · simp
        · rw [Polynomial.coeff_add, Polynomial.coeff_X_one, Polynomial.coeff_C_succ, add_zero,
            zero_add, ← h1]
          exact hp_monic.leadingCoeff
        · rw [Polynomial.coeff_add, Polynomial.coeff_X_of_ne_one (by omega),
            Polynomial.coeff_C_succ, add_zero]
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hp_eq]
      simp
    rcases hp_dvd with ⟨q, hq⟩
    have hProot : (suzukiPoly K s).eval (-p.coeff 0) = 0 := by
      rw [hq, Polynomial.eval_mul, hroot, zero_mul]
    exact suzukiPoly_no_root hs (-p.coeff 0) hProot
  have hp_deg_ge_two : 2 ≤ p.natDegree := by omega
  -- Work inside the field L = AdjoinRoot p with root y₀.
  have : Fact (Irreducible p) := ⟨hp_irr⟩
  let L := AdjoinRoot p
  let i : RatFunc K →+* L := AdjoinRoot.of p
  let y₀ : L := AdjoinRoot.root p
  have hi_inj : Function.Injective i := i.injective
  have hcharL : CharP L 2 :=
    charP_of_injective_algebraMap (i.comp (algebraMap K (RatFunc K))).injective 2
  have hy₀_P : Polynomial.eval₂ i y₀ (suzukiPoly K s) = 0 := by
    rcases hp_dvd with ⟨q, hq⟩
    rw [hq, Polynomial.eval₂_mul, AdjoinRoot.eval₂_root, zero_mul]
  -- Every y₀ + c (c ∈ K) is a root of suzukiPoly K s in L.
  have hroots_P : ∀ c : K, Polynomial.IsRoot ((suzukiPoly K s).map i) (y₀ + i (RatFunc.C c)) := by
    intro c
    rw [Polynomial.IsRoot, Polynomial.eval_map]
    have hadd_q :
        (y₀ + i (RatFunc.C c)) ^ suzukiQ s = y₀ ^ suzukiQ s + (i (RatFunc.C c)) ^ suzukiQ s :=
      add_pow_suzukiQ_charTwo s y₀ (i (RatFunc.C c))
    have hc_q : (i (RatFunc.C c)) ^ suzukiQ s = i (RatFunc.C c) := by
      rw [← map_pow, ← map_pow, pow_suzukiQ_eq_self hcard]
    have hy₀_eq :
        y₀ ^ suzukiQ s + y₀ =
          i (RatFunc.X ^ (2 * suzukiQ0 s) * (RatFunc.X ^ suzukiQ s + RatFunc.X)) := by
      simp only [suzukiPoly, Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_X_pow,
        Polynomial.eval₂_X, Polynomial.eval₂_C] at hy₀_P
      exact sub_eq_zero.mp hy₀_P
    simp only [suzukiPoly, Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_X_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C]
    rw [hadd_q, hc_q]
    calc
      y₀ ^ suzukiQ s + i (RatFunc.C c) + (y₀ + i (RatFunc.C c)) -
          i (RatFunc.X ^ (2 * suzukiQ0 s) * (RatFunc.X ^ suzukiQ s + RatFunc.X))
          = (y₀ ^ suzukiQ s + y₀) + (i (RatFunc.C c) + i (RatFunc.C c)) -
              i (RatFunc.X ^ (2 * suzukiQ0 s) * (RatFunc.X ^ suzukiQ s + RatFunc.X)) := by ring
      _ = 0 := by rw [hy₀_eq, CharTwo.add_self_eq_zero, add_zero, sub_self]
  -- Exact factorization / root set of (suzukiPoly K s).map i in L.
  let emb : K → L := fun c ↦ y₀ + i (RatFunc.C c)
  have hemb_inj : Function.Injective emb := by
    intro c₁ c₂ h
    have h1 : i (RatFunc.C c₁) = i (RatFunc.C c₂) := add_left_cancel h
    exact (algebraMap K (RatFunc K)).injective (hi_inj h1)
  have hPmap_ne : (suzukiPoly K s).map i ≠ 0 := (hP_monic.map i).ne_zero
  have hS_le_roots :
      (Finset.univ.image emb).val ≤ ((suzukiPoly K s).map i).roots := by
    rw [Multiset.le_iff_count]
    intro r
    by_cases hr : r ∈ (Finset.univ.image emb).val
    · have hcnt1 : Multiset.count r (Finset.univ.image emb).val = 1 :=
        Multiset.count_eq_one_of_mem (Finset.nodup _) hr
      rw [hcnt1]
      have hr' : r ∈ Finset.univ.image emb := hr
      rcases Finset.mem_image.mp hr' with ⟨c, -, rfl⟩
      exact Nat.succ_le_of_lt (Multiset.count_pos.mpr
        ((Polynomial.mem_roots hPmap_ne).mpr (hroots_P c)))
    · rw [Multiset.count_eq_zero.mpr hr]
      exact Nat.zero_le _
  have hP_roots_eq :
      ((suzukiPoly K s).map i).roots = (Finset.univ.image emb).val := by
    symm
    apply Multiset.eq_of_le_of_card_le hS_le_roots
    calc
      ((suzukiPoly K s).map i).roots.card ≤ ((suzukiPoly K s).map i).natDegree :=
        Polynomial.card_roots' _
      _ = suzukiQ s := by rw [hP_monic.natDegree_map i, hP_deg]
      _ = Fintype.card K := hcard.symm
      _ = (Finset.univ.image emb).val.card := by
        change Fintype.card K = (Finset.univ.image emb).card
        rw [Finset.card_image_of_injective _ hemb_inj, Finset.card_univ]
  have hP_splits : Polynomial.Splits ((suzukiPoly K s).map i) := by
    rw [Polynomial.splits_iff_card_roots, hP_roots_eq]
    change (Finset.univ.image emb).card = _
    rw [Finset.card_image_of_injective _ hemb_inj, Finset.card_univ, hcard,
      hP_monic.natDegree_map i, hP_deg]
  -- Define the translation stabilizer H = { c ∈ K | p(Y + c) = p(Y) }.
  let H : Finset K :=
    Finset.univ.filter fun c : K ↦ p.comp (Polynomial.X + Polynomial.C (RatFunc.C c)) = p
  have hmem_H : ∀ c : K, c ∈ H ↔ Polynomial.IsRoot (p.map i) (emb c) := by
    intro c
    simp only [H, Finset.mem_filter, Finset.mem_univ, true_and, Polynomial.IsRoot,
      Polynomial.eval_map, emb]
    constructor
    · intro heq
      have h1 := congrArg (Polynomial.eval₂ i y₀) heq
      rw [AdjoinRoot.eval₂_root, Polynomial.eval₂_comp] at h1
      simpa only [Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_C] using h1
    · intro hroot
      let qc : Polynomial (RatFunc K) := p.comp (Polynomial.X + Polynomial.C (RatFunc.C c))
      have hqc_root : Polynomial.eval₂ i y₀ qc = 0 := by
        rw [Polynomial.eval₂_comp]
        simpa only [Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_C] using hroot
      have hdvd : p ∣ qc := AdjoinRoot.mk_eq_zero.mp (by
        rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_def]
        exact hqc_root)
      have hlin_monic : (Polynomial.X + Polynomial.C (RatFunc.C c)).Monic :=
        Polynomial.monic_X_add_C _
      have hqc_monic : qc.Monic := hp_monic.comp hlin_monic (by
        rw [Polynomial.natDegree_X_add_C]; decide)
      have hqc_deg : qc.natDegree = p.natDegree := by
        rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]
      rcases hdvd with ⟨r, hr⟩
      have hr_ne : r ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hr
        exact hqc_monic.ne_zero hr
      have hr_deg : r.natDegree = 0 := by
        have hd := congrArg Polynomial.natDegree hr
        rw [hqc_deg, Polynomial.natDegree_mul hp_monic.ne_zero hr_ne] at hd
        omega
      have hr_monic : r.Monic := by
        have hl := congrArg Polynomial.leadingCoeff hr
        rw [hqc_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hp_monic.leadingCoeff,
          one_mul] at hl
        exact hl.symm
      have hr_one : r = 1 := Polynomial.eq_one_of_monic_natDegree_zero hr_monic hr_deg
      rw [hr_one, mul_one] at hr
      exact hr
  -- Show H.card = p.natDegree.
  have hp_splits : Polynomial.Splits (p.map i) :=
    hP_splits.of_dvd (hP_monic.map i).ne_zero (Polynomial.map_dvd i hp_dvd)
  have hp_sep : (p.map i).Separable :=
    (suzukiPoly_separable.of_dvd hp_dvd).map
  have hp_roots_card : (p.map i).roots.card = p.natDegree := by
    rw [Polynomial.splits_iff_card_roots.mp hp_splits, hp_monic.natDegree_map i]
  have hp_roots_nodup : (p.map i).roots.Nodup := Polynomial.nodup_roots hp_sep
  have hp_roots_toFinset : (p.map i).roots.toFinset = H.image emb := by
    ext r
    simp only [Multiset.mem_toFinset, Polynomial.mem_roots (hp_monic.map i).ne_zero,
      Finset.mem_image]
    constructor
    · intro hr
      have hrP : r ∈ ((suzukiPoly K s).map i).roots := by
        rw [Polynomial.mem_roots hPmap_ne]
        rcases hp_dvd with ⟨q, hq⟩
        rw [Polynomial.IsRoot, hq, Polynomial.map_mul, Polynomial.eval_mul, hr, zero_mul]
      rw [hP_roots_eq] at hrP
      rcases Finset.mem_image.mp hrP with ⟨c, -, rfl⟩
      exact ⟨c, (hmem_H c).mpr hr, rfl⟩
    · rintro ⟨c, hc, rfl⟩
      exact (hmem_H c).mp hc
  have hH_card : H.card = p.natDegree := by
    have h1 : (H.image emb).card = H.card := Finset.card_image_of_injective _ hemb_inj
    rw [← h1, ← hp_roots_toFinset, Multiset.toFinset_card_of_nodup hp_roots_nodup, hp_roots_card]
  -- Pick nonzero h₀ ∈ H.
  have hH_ge_two : 2 ≤ H.card := by omega
  obtain ⟨h₀, hh₀_mem, hh₀_ne⟩ : ∃ h₀ ∈ H, h₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsub : H ⊆ {0} := fun x hx ↦ Finset.mem_singleton.mpr (hall x hx)
    have hle := Finset.card_le_card hsub
    simp only [Finset.card_singleton] at hle
    omega
  -- Show H is invariant under multiplication by λ⁻¹ for every λ = a^(2q₀ + 1), a ∈ Kˣ.
  have hH_scale : ∀ (a : Kˣ) (h : K), h ∈ H → ((a : K) ^ (2 * suzukiQ0 s + 1))⁻¹ * h ∈ H := by
    intro a h hh
    let τ : RatFunc K ≃ₐ[K] RatFunc K := ratFuncAffineEquiv a 0
    let lam : K := (a : K) ^ (2 * suzukiQ0 s + 1)
    have hlam_ne : lam ≠ 0 := pow_ne_zero _ a.ne_zero
    let d : ℕ := p.natDegree
    let g : Polynomial (RatFunc K) :=
      Polynomial.C (RatFunc.C (lam⁻¹ ^ d)) *
        (p.map τ.toRingHom).comp (Polynomial.C (RatFunc.C lam) * Polynomial.X)
    have hP_scale :
        ((suzukiPoly K s).map τ.toRingHom).comp (Polynomial.C (RatFunc.C lam) * Polynomial.X) =
          Polynomial.C (RatFunc.C lam) * suzukiPoly K s := by
      have hlam_q : lam ^ suzukiQ s = lam := pow_suzukiQ_eq_self hcard lam
      have ha_q : (a : K) ^ suzukiQ s = (a : K) := pow_suzukiQ_eq_self hcard (a : K)
      have hτX : τ RatFunc.X = RatFunc.C (a : K) * RatFunc.X := by
        simp [τ]
      simp only [suzukiPoly, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_C, Polynomial.sub_comp, Polynomial.add_comp,
        Polynomial.pow_comp, Polynomial.X_comp, Polynomial.C_comp, mul_pow, ← Polynomial.C_pow]
      have hC_lam_q : (RatFunc.C lam) ^ suzukiQ s = RatFunc.C lam := by
        rw [← map_pow, hlam_q]
      have hτ_rhs :
          τ (RatFunc.X ^ (2 * suzukiQ0 s) * (RatFunc.X ^ suzukiQ s + RatFunc.X)) =
            RatFunc.C lam *
              (RatFunc.X ^ (2 * suzukiQ0 s) * (RatFunc.X ^ suzukiQ s + RatFunc.X)) := by
        rw [map_mul, map_add, map_pow, map_pow, hτX, mul_pow, mul_pow, ← map_pow, ← map_pow, ha_q]
        have hlam_C :
            RatFunc.C lam = RatFunc.C ((a : K) ^ (2 * suzukiQ0 s)) * RatFunc.C (a : K) := by
          rw [← map_mul, ← pow_succ]
        rw [hlam_C]
        ring
      change Polynomial.C ((RatFunc.C lam) ^ suzukiQ s) * Polynomial.X ^ suzukiQ s +
          Polynomial.C (RatFunc.C lam) * Polynomial.X -
          Polynomial.C (τ (RatFunc.X ^ (2 * suzukiQ0 s) * (RatFunc.X ^ suzukiQ s + RatFunc.X))) = _
      rw [hC_lam_q, hτ_rhs, map_mul]
      ring
    have hg_dvd : g ∣ suzukiPoly K s := by
      have h1 : (p.map τ.toRingHom).comp (Polynomial.C (RatFunc.C lam) * Polynomial.X) ∣
          ((suzukiPoly K s).map τ.toRingHom).comp
            (Polynomial.C (RatFunc.C lam) * Polynomial.X) := by
        rcases Polynomial.map_dvd τ.toRingHom hp_dvd with ⟨q, hq⟩
        exact ⟨q.comp (Polynomial.C (RatFunc.C lam) * Polynomial.X),
          by rw [hq, Polynomial.mul_comp]⟩
      rw [hP_scale] at h1
      rcases h1 with ⟨r, hr⟩
      refine ⟨Polynomial.C (RatFunc.C (lam ^ d * lam⁻¹)) * r, ?_⟩
      have hcancel :
          Polynomial.C (RatFunc.C (lam⁻¹ ^ d)) *
              (Polynomial.C (RatFunc.C (lam ^ d * lam⁻¹)) *
                (Polynomial.C (RatFunc.C lam) * suzukiPoly K s)) =
            suzukiPoly K s := by
        have hprod : lam⁻¹ ^ d * (lam ^ d * lam⁻¹) * lam = 1 := by
          rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hlam_ne, one_pow, one_mul,
            inv_mul_cancel₀ hlam_ne]
        calc
          Polynomial.C (RatFunc.C (lam⁻¹ ^ d)) *
              (Polynomial.C (RatFunc.C (lam ^ d * lam⁻¹)) *
                (Polynomial.C (RatFunc.C lam) * suzukiPoly K s))
              = Polynomial.C (RatFunc.C (lam⁻¹ ^ d * (lam ^ d * lam⁻¹) * lam)) *
                  suzukiPoly K s := by
                  simp only [map_mul]; ring
          _ = suzukiPoly K s := by rw [hprod, map_one, map_one, one_mul]
      calc
        suzukiPoly K s
            = Polynomial.C (RatFunc.C (lam⁻¹ ^ d)) *
                (Polynomial.C (RatFunc.C (lam ^ d * lam⁻¹)) *
                  (Polynomial.C (RatFunc.C lam) * suzukiPoly K s)) := hcancel.symm
        _ = g * (Polynomial.C (RatFunc.C (lam ^ d * lam⁻¹)) * r) := by
              rw [hr]; dsimp only [g]; ring
    have hg_monic : g.Monic := by
      have hpm : (p.map τ.toRingHom).Monic := hp_monic.map τ.toRingHom
      have hpmd : (p.map τ.toRingHom).natDegree = d :=
        hp_monic.natDegree_map τ.toRingHom
      have hlin_deg : (Polynomial.C (RatFunc.C lam) * Polynomial.X).natDegree = 1 := by
        rw [Polynomial.natDegree_C_mul_X _ (by
          intro h0
          exact hlam_ne ((algebraMap K (RatFunc K)).injective (by simpa using h0)))]
      have hlin_lc : (Polynomial.C (RatFunc.C lam) * Polynomial.X).leadingCoeff =
        RatFunc.C lam := by
        rw [Polynomial.leadingCoeff_C_mul_X]
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        Polynomial.leadingCoeff_comp (by rw [hlin_deg]; decide), hpm.leadingCoeff, one_mul,
        hlin_lc, hpmd, ← map_pow, ← map_mul, ← mul_pow, inv_mul_cancel₀ hlam_ne, one_pow, map_one]
    have hg_deg : g.natDegree = d := by
      have hpmd : (p.map τ.toRingHom).natDegree = d :=
        hp_monic.natDegree_map τ.toRingHom
      have hlamC_ne : RatFunc.C lam ≠ 0 := fun h0 ↦
        hlam_ne ((algebraMap K (RatFunc K)).injective (by simpa using h0))
      have hinvC_ne : RatFunc.C (lam⁻¹ ^ d) ≠ 0 := fun h0 ↦
        (pow_ne_zero d (inv_ne_zero hlam_ne))
          ((algebraMap K (RatFunc K)).injective (by simpa using h0))
      rw [Polynomial.natDegree_C_mul hinvC_ne, Polynomial.natDegree_comp,
        Polynomial.natDegree_C_mul_X _ hlamC_ne, mul_one, hpmd]
    -- g.map i divides (suzukiPoly K s).map i and has degree d ≥ 1, so it has a root emb c₀ in L.
    have hg_splits : Polynomial.Splits (g.map i) :=
      hP_splits.of_dvd (hP_monic.map i).ne_zero (Polynomial.map_dvd i hg_dvd)
    have hg_roots_pos : 0 < (g.map i).roots.card := by
      rw [Polynomial.splits_iff_card_roots.mp hg_splits, hg_monic.natDegree_map i, hg_deg]
      omega
    obtain ⟨r₀, hr₀⟩ := Multiset.card_pos_iff_exists_mem.mp hg_roots_pos
    have hr₀_P : r₀ ∈ ((suzukiPoly K s).map i).roots := by
      rw [Polynomial.mem_roots hPmap_ne]
      rcases hg_dvd with ⟨q, hq⟩
      rw [Polynomial.IsRoot, hq, Polynomial.map_mul, Polynomial.eval_mul,
        (Polynomial.mem_roots (hg_monic.map i).ne_zero).mp hr₀, zero_mul]
    rw [hP_roots_eq] at hr₀_P
    rcases Finset.mem_image.mp hr₀_P with ⟨c₀, -, rfl⟩
    -- Hence g(Y + c₀) has y₀ as a root, so p ∣ g(Y + c₀), hence g(Y + c₀) = p.
    have hg_shift : g.comp (Polynomial.X + Polynomial.C (RatFunc.C c₀)) = p := by
      let gs := g.comp (Polynomial.X + Polynomial.C (RatFunc.C c₀))
      have hgs_root : Polynomial.eval₂ i y₀ gs = 0 := by
        rw [Polynomial.eval₂_comp]
        have hr₀_eval : Polynomial.eval₂ i (emb c₀) g = 0 := by
          rw [← Polynomial.eval_map]
          exact (Polynomial.mem_roots (hg_monic.map i).ne_zero).mp hr₀
        simpa only [Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_C] using hr₀_eval
      have hdvd : p ∣ gs := AdjoinRoot.mk_eq_zero.mp (by
        rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_def]
        exact hgs_root)
      have hgs_monic : gs.Monic :=
        hg_monic.comp (Polynomial.monic_X_add_C _) (by rw [Polynomial.natDegree_X_add_C]; decide)
      have hgs_deg : gs.natDegree = d := by
        rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one, hg_deg]
      rcases hdvd with ⟨q, hq⟩
      have hq_ne : q ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hq
        exact hgs_monic.ne_zero hq
      have hq_deg : q.natDegree = 0 := by
        have hd := congrArg Polynomial.natDegree hq
        rw [hgs_deg, Polynomial.natDegree_mul hp_monic.ne_zero hq_ne] at hd
        omega
      have hq_monic : q.Monic := by
        have hl := congrArg Polynomial.leadingCoeff hq
        rw [hgs_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hp_monic.leadingCoeff,
          one_mul] at hl
        exact hl.symm
      rw [Polynomial.eq_one_of_monic_natDegree_zero hq_monic hq_deg, mul_one] at hq
      exact hq
    -- Now check p(Y + lam⁻¹ * h) = p(Y).
    rw [Finset.mem_filter] at hh ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hcomp_inner :
        (Polynomial.C (RatFunc.C lam) * Polynomial.X).comp
            ((Polynomial.X + Polynomial.C (RatFunc.C c₀)).comp
              (Polynomial.X + Polynomial.C (RatFunc.C (lam⁻¹ * h)))) =
          (Polynomial.X + Polynomial.C (RatFunc.C h)).comp
            ((Polynomial.C (RatFunc.C lam) * Polynomial.X).comp
              (Polynomial.X + Polynomial.C (RatFunc.C c₀))) := by
      simp only [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
        mul_add, ← map_mul]
      have hmul_inv : lam * (lam⁻¹ * h) = h := by
        rw [← mul_assoc, mul_inv_cancel₀ hlam_ne, one_mul]
      rw [hmul_inv]
      ring
    have hmap_shift :
        (p.map τ.toRingHom).comp (Polynomial.X + Polynomial.C (RatFunc.C h)) =
          p.map τ.toRingHom := by
      have h1 := congrArg (Polynomial.map τ.toRingHom) hh.2
      rw [Polynomial.map_comp, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C] at h1
      have hτh : τ.toRingHom (RatFunc.C h) = RatFunc.C h := ratFuncAffineEquiv_C a 0 h
      rw [hτh] at h1
      exact h1
    calc
      p.comp (Polynomial.X + Polynomial.C (RatFunc.C (lam⁻¹ * h)))
          = (g.comp (Polynomial.X + Polynomial.C (RatFunc.C c₀))).comp
              (Polynomial.X + Polynomial.C (RatFunc.C (lam⁻¹ * h))) := by rw [hg_shift]
      _ = g.comp ((Polynomial.X + Polynomial.C (RatFunc.C c₀)).comp
              (Polynomial.X + Polynomial.C (RatFunc.C (lam⁻¹ * h)))) := by
            rw [Polynomial.comp_assoc]
      _ = Polynomial.C (RatFunc.C (lam⁻¹ ^ d)) *
            ((p.map τ.toRingHom).comp
              ((Polynomial.C (RatFunc.C lam) * Polynomial.X).comp
                ((Polynomial.X + Polynomial.C (RatFunc.C c₀)).comp
                  (Polynomial.X + Polynomial.C (RatFunc.C (lam⁻¹ * h)))))) := by
            simp only [g, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.comp_assoc]
      _ = Polynomial.C (RatFunc.C (lam⁻¹ ^ d)) *
            (((p.map τ.toRingHom).comp (Polynomial.X + Polynomial.C (RatFunc.C h))).comp
              ((Polynomial.C (RatFunc.C lam) * Polynomial.X).comp
                (Polynomial.X + Polynomial.C (RatFunc.C c₀)))) := by
            rw [hcomp_inner, Polynomial.comp_assoc]
      _ = g.comp (Polynomial.X + Polynomial.C (RatFunc.C c₀)) := by
            rw [hmap_shift]
            simp only [g, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.comp_assoc]
      _ = p := hg_shift
  -- Every element of K belongs to H, so p.natDegree = H.card = suzukiQ s.
  have hH_univ : H = Finset.univ := by
    ext u
    simp only [Finset.mem_univ, iff_true]
    by_cases hu0 : u = 0
    · subst hu0
      simp [H]
    · let μ : K := h₀ * u⁻¹
      have hμ0 : μ ≠ 0 := mul_ne_zero hh₀_ne (inv_ne_zero hu0)
      let a : Kˣ := Units.mk0 (μ ^ (2 * suzukiQ0 s - 1)) (pow_ne_zero _ hμ0)
      have hlam_eq : (a : K) ^ (2 * suzukiQ0 s + 1) = μ := by
        simpa only [Units.val_mk0, a] using
          pow_two_mul_suzukiQ0_sub_one_pow_add_one hs hcard μ
      have hmem := hH_scale a h₀ hh₀_mem
      rw [hlam_eq] at hmem
      have hu_eq : μ⁻¹ * h₀ = u := by
        dsimp only [μ]
        rw [mul_inv, inv_inv, mul_comm h₀⁻¹ u, mul_assoc, inv_mul_cancel₀ hh₀_ne, mul_one]
      rwa [hu_eq] at hmem
  have hp_deg_eq : p.natDegree = suzukiQ s := by
    rw [← hH_card, hH_univ, Finset.card_univ, hcard]
  rcases hp_dvd with ⟨q, hq⟩
  have hq_ne : q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hq
    exact hP_ne_zero hq
  have hq_deg : q.natDegree = 0 := by
    have hd := congrArg Polynomial.natDegree hq
    rw [hP_deg, Polynomial.natDegree_mul hp_monic.ne_zero hq_ne, hp_deg_eq] at hd
    omega
  have hq_monic : q.Monic := by
    have hl := congrArg Polynomial.leadingCoeff hq
    rw [hP_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hp_monic.leadingCoeff,
      one_mul] at hl
    exact hl.symm
  have hp_eq_P : p = suzukiPoly K s := by
    rw [hq, Polynomial.eq_one_of_monic_natDegree_zero hq_monic hq_deg, mul_one]
  exact hp_eq_P ▸ hp_irr

/-- Field structure on `SuzukiFunctionField K s` for $s \ge 1$ and $K = \mathbb{F}_q$. -/
@[expose, instance_reducible]
public noncomputable def suzukiFunctionFieldField [Fintype K] [CharP K 2]
    (hs : 1 ≤ s) (hcard : Fintype.card K = suzukiQ s) :
    Field (SuzukiFunctionField K s) :=
  have : Fact (Irreducible (suzukiPoly K s)) := ⟨irreducible_suzukiPoly hs hcard⟩
  inferInstance

/-- The extension degree $[S : K(x)] = q$ (`paper.md:30`). -/
public theorem finrank_suzukiFunctionField (hs : 1 ≤ s) :
    Module.finrank (RatFunc K) (SuzukiFunctionField K s) = suzukiQ s := by
  have hne : suzukiPoly K s ≠ 0 := (suzukiPoly_monic hs).ne_zero
  rw [(AdjoinRoot.powerBasis hne).finrank, AdjoinRoot.powerBasis_dim, suzukiPoly_natDegree hs]

/-- $S / K(x)$ is a Galois extension (`paper.md:30`). -/
public theorem isGalois_suzukiFunctionField [Fintype K] [CharP K 2]
    (hs : 1 ≤ s) (hcard : Fintype.card K = suzukiQ s) :
    let _ : Field (SuzukiFunctionField K s) := suzukiFunctionFieldField hs hcard
    IsGalois (RatFunc K) (SuzukiFunctionField K s) := by
  let _ : Field (SuzukiFunctionField K s) := suzukiFunctionFieldField hs hcard
  have hP_monic : (suzukiPoly K s).Monic := suzukiPoly_monic hs
  have hP_deg : (suzukiPoly K s).natDegree = suzukiQ s := suzukiPoly_natDegree hs
  have hcharS : CharP (SuzukiFunctionField K s) 2 :=
    charP_of_injective_algebraMap (algebraMap K (SuzukiFunctionField K s)).injective 2
  have hsplits : Polynomial.Splits ((suzukiPoly K s).map
      (algebraMap (RatFunc K) (SuzukiFunctionField K s))) := by
    let i := algebraMap (RatFunc K) (SuzukiFunctionField K s)
    let emb : K → SuzukiFunctionField K s := fun c ↦ suzukiY K s + i (RatFunc.C c)
    have hemb_inj : Function.Injective emb := by
      intro c₁ c₂ h
      have h1 : i (RatFunc.C c₁) = i (RatFunc.C c₂) := add_left_cancel h
      exact (algebraMap K (RatFunc K)).injective (i.injective h1)
    have hroots : ∀ c : K, Polynomial.IsRoot ((suzukiPoly K s).map i) (emb c) := by
      intro c
      rw [Polynomial.IsRoot, Polynomial.eval_map]
      have hadd_q :
          (suzukiY K s + i (RatFunc.C c)) ^ suzukiQ s =
            (suzukiY K s) ^ suzukiQ s + (i (RatFunc.C c)) ^ suzukiQ s :=
        add_pow_suzukiQ_charTwo s (suzukiY K s) (i (RatFunc.C c))
      have hc_q : (i (RatFunc.C c)) ^ suzukiQ s = i (RatFunc.C c) := by
        rw [← map_pow, ← map_pow, pow_suzukiQ_eq_self hcard]
      have hcurve := suzuki_curve_eq (K := K) (s := s)
      change Polynomial.eval₂ i (emb c)
        (Polynomial.X ^ suzukiQ s + Polynomial.X -
          Polynomial.C (RatFunc.X ^ (2 * suzukiQ0 s) * (RatFunc.X ^ suzukiQ s + RatFunc.X))) = 0
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_X,
        Polynomial.eval₂_C]
      dsimp only [emb]
      rw [hadd_q, hc_q]
      have hXeq :
          i (RatFunc.X ^ (2 * suzukiQ0 s) * (RatFunc.X ^ suzukiQ s + RatFunc.X)) =
            (suzukiX K s) ^ (2 * suzukiQ0 s) * ((suzukiX K s) ^ suzukiQ s + suzukiX K s) := by
        simp [i, suzukiX, AdjoinRoot.algebraMap_eq]
      rw [hXeq]
      calc
        (suzukiY K s) ^ suzukiQ s + i (RatFunc.C c) + (suzukiY K s + i (RatFunc.C c)) -
            (suzukiX K s) ^ (2 * suzukiQ0 s) * ((suzukiX K s) ^ suzukiQ s + suzukiX K s)
            = ((suzukiY K s) ^ suzukiQ s + suzukiY K s) +
                (i (RatFunc.C c) + i (RatFunc.C c)) -
                (suzukiX K s) ^ (2 * suzukiQ0 s) * ((suzukiX K s) ^ suzukiQ s + suzukiX K s) := by
                  ring
        _ = 0 := by rw [hcurve, CharTwo.add_self_eq_zero, add_zero, sub_self]
    have hPmap_ne : (suzukiPoly K s).map i ≠ 0 := (hP_monic.map i).ne_zero
    have hle : (Finset.univ.image emb).val ≤ ((suzukiPoly K s).map i).roots := by
      rw [Multiset.le_iff_count]
      intro r
      by_cases hr : r ∈ (Finset.univ.image emb).val
      · rw [Multiset.count_eq_one_of_mem (Finset.nodup _) hr]
        rcases Finset.mem_image.mp hr with ⟨c, -, rfl⟩
        exact Nat.succ_le_of_lt (Multiset.count_pos.mpr
          ((Polynomial.mem_roots hPmap_ne).mpr (hroots c)))
      · rw [Multiset.count_eq_zero.mpr hr]
        exact Nat.zero_le _
    rw [Polynomial.splits_iff_card_roots]
    apply le_antisymm (Polynomial.card_roots' _)
    calc
      ((suzukiPoly K s).map i).natDegree = suzukiQ s := by
        rw [hP_monic.natDegree_map i, hP_deg]
      _ = Fintype.card K := hcard.symm
      _ = (Finset.univ.image emb).val.card := by
        change Fintype.card K = (Finset.univ.image emb).card
        rw [Finset.card_image_of_injective _ hemb_inj, Finset.card_univ]
      _ ≤ ((suzukiPoly K s).map i).roots.card := Multiset.card_le_card hle
  have : Polynomial.IsSplittingField (RatFunc K) (SuzukiFunctionField K s) (suzukiPoly K s) := by
    refine ⟨hsplits, ?_⟩
    rw [← top_le_iff, ← AdjoinRoot.adjoinRoot_eq_top (f := suzukiPoly K s)]
    apply Algebra.adjoin_mono
    rw [Set.singleton_subset_iff, Polynomial.mem_rootSet_of_ne hP_monic.ne_zero,
      AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  exact IsGalois.of_separable_splitting_field (p := suzukiPoly K s) suzukiPoly_separable

end Irreducibility

section DecompositionAutomorphisms

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {s : ℕ}

/-- Helper: the curve relation holds for the image of $(x, y)$ under $[a, b, c] \in A(P_\infty)$. -/
private lemma decompAlgHom_eval_zero (hcard : Fintype.card K = suzukiQ s)
    (g : SuzukiDecomp K s) :
    Polynomial.eval₂
      ((AdjoinRoot.of (suzukiPoly K s)).comp (ratFuncAffineEquiv g.a g.b).toRingHom)
      (algebraMap K (SuzukiFunctionField K s) ((g.a : K) ^ (2 * suzukiQ0 s + 1)) * suzukiY K s +
        algebraMap K (SuzukiFunctionField K s) ((g.a : K) * g.b ^ (2 * suzukiQ0 s)) * suzukiX K s +
        algebraMap K (SuzukiFunctionField K s) g.c)
      (suzukiPoly K s) = 0 := by
  let baseHom : RatFunc K →+* SuzukiFunctionField K s :=
    (AdjoinRoot.of (suzukiPoly K s)).comp (ratFuncAffineEquiv g.a g.b).toRingHom
  let imgY : SuzukiFunctionField K s :=
    algebraMap K (SuzukiFunctionField K s) ((g.a : K) ^ (2 * suzukiQ0 s + 1)) * suzukiY K s +
      algebraMap K (SuzukiFunctionField K s) ((g.a : K) * g.b ^ (2 * suzukiQ0 s)) * suzukiX K s +
      algebraMap K (SuzukiFunctionField K s) g.c
  have hcharS : CharP (SuzukiFunctionField K s) 2 := by
    have hinj : Function.Injective (algebraMap K (SuzukiFunctionField K s)) := by
      intro c₁ c₂ h
      by_contra hne
      have h0 : algebraMap K (SuzukiFunctionField K s) (c₁ - c₂) = 0 := by
        rw [map_sub, h, sub_self]
      have h1 : (1 : SuzukiFunctionField K s) = 0 := by
        have := congrArg (· * algebraMap K (SuzukiFunctionField K s) (c₁ - c₂)⁻¹) h0
        simpa only [← map_mul, mul_inv_cancel₀ (sub_ne_zero.mpr hne), map_one, zero_mul] using this
      have hnt : Nontrivial (SuzukiFunctionField K s) := by
        have hdeg : (suzukiPoly K s).natDegree ≠ 0 := by
          have hq : 2 ≤ suzukiQ s := suzukiQ_ge_two s
          have h1 : (Polynomial.X ^ suzukiQ s + Polynomial.X : Polynomial (RatFunc K)).natDegree =
              suzukiQ s := by
            rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
            · exact Polynomial.natDegree_X_pow _
            · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; omega
          rw [suzukiPoly, Polynomial.natDegree_sub_eq_left_of_natDegree_lt
            (by rw [Polynomial.natDegree_C, h1]; omega), h1]
          omega
        exact Ideal.Quotient.nontrivial_iff.mpr fun htop ↦ by
          rw [Ideal.span_singleton_eq_top] at htop
          have := Polynomial.natDegree_eq_zero_of_isUnit htop
          exact hdeg this
      exact zero_ne_one h1.symm
    exact charP_of_injective_algebraMap hinj 2
  have hX : baseHom RatFunc.X =
      algebraMap K (SuzukiFunctionField K s) (g.a : K) * suzukiX K s +
        algebraMap K (SuzukiFunctionField K s) g.b := by
    change (AdjoinRoot.of (suzukiPoly K s)) (ratFuncAffineEquiv g.a g.b RatFunc.X) = _
    rw [ratFuncAffineEquiv_X, map_add, map_mul, AdjoinRoot.algebraMap_eq']
    rfl
  have ha_q : (g.a : K) ^ suzukiQ s = (g.a : K) := pow_suzukiQ_eq_self hcard _
  have hb_q : g.b ^ suzukiQ s = g.b := pow_suzukiQ_eq_self hcard _
  have hc_q : g.c ^ suzukiQ s = g.c := pow_suzukiQ_eq_self hcard _
  have hpow_q_add : ∀ u v : SuzukiFunctionField K s,
      (u + v) ^ suzukiQ s = u ^ suzukiQ s + v ^ suzukiQ s :=
    add_pow_suzukiQ_charTwo s
  have hpow_2q0_add : ∀ u v : SuzukiFunctionField K s,
      (u + v) ^ (2 * suzukiQ0 s) = u ^ (2 * suzukiQ0 s) + v ^ (2 * suzukiQ0 s) :=
    add_pow_two_mul_suzukiQ0_charTwo s
  have ha2q01_q : ((g.a : K) ^ (2 * suzukiQ0 s + 1)) ^ suzukiQ s =
    (g.a : K) ^ (2 * suzukiQ0 s + 1) :=
    pow_suzukiQ_eq_self hcard _
  have hab2q0_q : ((g.a : K) * g.b ^ (2 * suzukiQ0 s)) ^ suzukiQ s =
    (g.a : K) * g.b ^ (2 * suzukiQ0 s) :=
    pow_suzukiQ_eq_self hcard _
  have hY_lhs :
      imgY ^ suzukiQ s + imgY =
        algebraMap K (SuzukiFunctionField K s) ((g.a : K) ^ (2 * suzukiQ0 s + 1)) *
          ((suzukiY K s) ^ suzukiQ s + suzukiY K s) +
        algebraMap K (SuzukiFunctionField K s) ((g.a : K) * g.b ^ (2 * suzukiQ0 s)) *
          ((suzukiX K s) ^ suzukiQ s + suzukiX K s) := by
    dsimp only [imgY]
    rw [hpow_q_add, hpow_q_add, mul_pow, mul_pow, ← map_pow, ← map_pow, ← map_pow,
      ha2q01_q, hab2q0_q, hc_q]
    calc
      algebraMap K (SuzukiFunctionField K s) ((g.a : K) ^ (2 * suzukiQ0 s + 1)) *
            (suzukiY K s) ^ suzukiQ s +
          algebraMap K (SuzukiFunctionField K s) ((g.a : K) * g.b ^ (2 * suzukiQ0 s)) *
            (suzukiX K s) ^ suzukiQ s +
          algebraMap K (SuzukiFunctionField K s) g.c +
          (algebraMap K (SuzukiFunctionField K s) ((g.a : K) ^ (2 * suzukiQ0 s + 1)) *
              suzukiY K s +
            algebraMap K (SuzukiFunctionField K s) ((g.a : K) * g.b ^ (2 * suzukiQ0 s)) *
              suzukiX K s +
            algebraMap K (SuzukiFunctionField K s) g.c)
          = algebraMap K (SuzukiFunctionField K s) ((g.a : K) ^ (2 * suzukiQ0 s + 1)) *
                ((suzukiY K s) ^ suzukiQ s + suzukiY K s) +
              algebraMap K (SuzukiFunctionField K s) ((g.a : K) * g.b ^ (2 * suzukiQ0 s)) *
                ((suzukiX K s) ^ suzukiQ s + suzukiX K s) +
              (algebraMap K (SuzukiFunctionField K s) g.c +
                algebraMap K (SuzukiFunctionField K s) g.c) := by ring
      _ = _ := by rw [CharTwo.add_self_eq_zero, add_zero]
  have hX_rhs :
      (baseHom RatFunc.X) ^ (2 * suzukiQ0 s) *
          ((baseHom RatFunc.X) ^ suzukiQ s + baseHom RatFunc.X) =
        algebraMap K (SuzukiFunctionField K s) ((g.a : K) ^ (2 * suzukiQ0 s + 1)) *
          ((suzukiX K s) ^ (2 * suzukiQ0 s) * ((suzukiX K s) ^ suzukiQ s + suzukiX K s)) +
        algebraMap K (SuzukiFunctionField K s) ((g.a : K) * g.b ^ (2 * suzukiQ0 s)) *
          ((suzukiX K s) ^ suzukiQ s + suzukiX K s) := by
    rw [hX, hpow_2q0_add, hpow_q_add, mul_pow, mul_pow, ← map_pow, ← map_pow, ← map_pow,
      ← map_pow, ha_q, hb_q]
    have hbb :
        algebraMap K (SuzukiFunctionField K s) (g.a : K) * (suzukiX K s) ^ suzukiQ s +
            algebraMap K (SuzukiFunctionField K s) g.b +
            (algebraMap K (SuzukiFunctionField K s) (g.a : K) * suzukiX K s +
              algebraMap K (SuzukiFunctionField K s) g.b) =
          algebraMap K (SuzukiFunctionField K s) (g.a : K) *
            ((suzukiX K s) ^ suzukiQ s + suzukiX K s) := by
      calc
        _ = algebraMap K (SuzukiFunctionField K s) (g.a : K) *
              ((suzukiX K s) ^ suzukiQ s + suzukiX K s) +
            (algebraMap K (SuzukiFunctionField K s) g.b +
              algebraMap K (SuzukiFunctionField K s) g.b) := by ring
        _ = _ := by rw [CharTwo.add_self_eq_zero, add_zero]
    rw [hbb]
    have ha_exp :
        algebraMap K (SuzukiFunctionField K s) ((g.a : K) ^ (2 * suzukiQ0 s + 1)) =
          algebraMap K (SuzukiFunctionField K s) ((g.a : K) ^ (2 * suzukiQ0 s)) *
            algebraMap K (SuzukiFunctionField K s) (g.a : K) := by
      rw [pow_succ, map_mul]
    rw [ha_exp, map_mul]
    ring
  change Polynomial.eval₂ baseHom imgY
    (Polynomial.X ^ suzukiQ s + Polynomial.X -
      Polynomial.C (RatFunc.X ^ (2 * suzukiQ0 s) * (RatFunc.X ^ suzukiQ s + RatFunc.X))) = 0
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_X_pow,
    Polynomial.eval₂_X, Polynomial.eval₂_C, map_mul, map_pow, map_add, map_pow, hY_lhs,
    suzuki_curve_eq, hX_rhs, sub_self]

/-- Helper: $K$-algebra endomorphism of `SuzukiFunctionField K s` induced by $g = [a, b, c] \in
A(P_\infty)$ (`paper.md:36-41`). -/
private noncomputable def decompAlgHom (hcard : Fintype.card K = suzukiQ s)
    (g : SuzukiDecomp K s) :
    SuzukiFunctionField K s →ₐ[K] SuzukiFunctionField K s :=
  let baseHom : RatFunc K →+* SuzukiFunctionField K s :=
    (AdjoinRoot.of (suzukiPoly K s)).comp (ratFuncAffineEquiv g.a g.b).toRingHom
  let imgY : SuzukiFunctionField K s :=
    algebraMap K (SuzukiFunctionField K s) ((g.a : K) ^ (2 * suzukiQ0 s + 1)) * suzukiY K s +
      algebraMap K (SuzukiFunctionField K s) ((g.a : K) * g.b ^ (2 * suzukiQ0 s)) * suzukiX K s +
      algebraMap K (SuzukiFunctionField K s) g.c
  let rh : SuzukiFunctionField K s →+* SuzukiFunctionField K s :=
    AdjoinRoot.lift baseHom imgY (decompAlgHom_eval_zero hcard g)
  { rh with
    commutes' := fun c ↦ by
      change AdjoinRoot.lift baseHom imgY (decompAlgHom_eval_zero hcard g)
        (algebraMap K (SuzukiFunctionField K s) c) = _
      rw [AdjoinRoot.algebraMap_eq']
      change AdjoinRoot.lift baseHom imgY (decompAlgHom_eval_zero hcard g)
        (AdjoinRoot.of (suzukiPoly K s) (RatFunc.C c)) = _
      rw [AdjoinRoot.lift_of]
      change (AdjoinRoot.of (suzukiPoly K s)) (ratFuncAffineEquiv g.a g.b (RatFunc.C c)) = _
      rw [ratFuncAffineEquiv_C]
      rfl }

private lemma decompAlgHom_suzukiX (hcard : Fintype.card K = suzukiQ s) (g : SuzukiDecomp K s) :
    decompAlgHom hcard g (suzukiX K s) =
      algebraMap K (SuzukiFunctionField K s) (g.a : K) * suzukiX K s +
        algebraMap K (SuzukiFunctionField K s) g.b := by
  change AdjoinRoot.lift _ _ (decompAlgHom_eval_zero hcard g)
    (AdjoinRoot.of (suzukiPoly K s) RatFunc.X) = _
  rw [AdjoinRoot.lift_of]
  change (AdjoinRoot.of (suzukiPoly K s)) (ratFuncAffineEquiv g.a g.b RatFunc.X) = _
  rw [ratFuncAffineEquiv_X, map_add, map_mul, AdjoinRoot.algebraMap_eq']
  rfl

private lemma decompAlgHom_suzukiY (hcard : Fintype.card K = suzukiQ s) (g : SuzukiDecomp K s) :
    decompAlgHom hcard g (suzukiY K s) =
      algebraMap K (SuzukiFunctionField K s) ((g.a : K) ^ (2 * suzukiQ0 s + 1)) * suzukiY K s +
        algebraMap K (SuzukiFunctionField K s) ((g.a : K) * g.b ^ (2 * suzukiQ0 s)) * suzukiX K s +
        algebraMap K (SuzukiFunctionField K s) g.c := by
  change AdjoinRoot.lift _ _ (decompAlgHom_eval_zero hcard g) (AdjoinRoot.root (suzukiPoly K s)) = _
  exact AdjoinRoot.lift_root _

/-- Two $K$-algebra homomorphisms on `SuzukiFunctionField K s` that agree on $x$ and $y$ are
equal (when $S$ is a field). -/
public theorem suzukiFunctionField_algHom_ext
    (hs : 1 ≤ s) (hcard : Fintype.card K = suzukiQ s)
    {φ₁ φ₂ : SuzukiFunctionField K s →ₐ[K] SuzukiFunctionField K s}
    (hx : φ₁ (suzukiX K s) = φ₂ (suzukiX K s))
    (hy : φ₁ (suzukiY K s) = φ₂ (suzukiY K s)) :
    φ₁ = φ₂ := by
  let _ : Field (SuzukiFunctionField K s) := suzukiFunctionFieldField hs hcard
  have hrat : ∀ r : RatFunc K,
      φ₁ (AdjoinRoot.of (suzukiPoly K s) r) = φ₂ (AdjoinRoot.of (suzukiPoly K s) r) := by
    have hpoly : ∀ p : Polynomial K,
        φ₁ (AdjoinRoot.of (suzukiPoly K s) (algebraMap (Polynomial K) (RatFunc K) p)) =
          φ₂ (AdjoinRoot.of (suzukiPoly K s) (algebraMap (Polynomial K) (RatFunc K) p)) := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ ih₁ ih₂ =>
        rw [map_add, map_add, map_add, map_add, ih₁, ih₂]
      | monomial n c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow, map_mul,
          map_pow, map_mul, map_pow]
        have hC : AdjoinRoot.of (suzukiPoly K s) (algebraMap (Polynomial K) (RatFunc K)
            (Polynomial.C c)) = algebraMap K (SuzukiFunctionField K s) c := rfl
        have hX : AdjoinRoot.of (suzukiPoly K s) (algebraMap (Polynomial K) (RatFunc K)
            Polynomial.X) = suzukiX K s := rfl
        rw [hC, hX, φ₁.commutes, φ₂.commutes, hx]
    intro r
    obtain ⟨u, v, -, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial K) r
    rw [map_div₀, map_div₀, map_div₀, hpoly u, hpoly v]
  apply AlgHom.ext
  intro z
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective z
  rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_mul, map_pow, map_mul, map_pow,
    show algebraMap (RatFunc K) (SuzukiFunctionField K s) (f.coeff k) =
      AdjoinRoot.of (suzukiPoly K s) (f.coeff k) from rfl, hrat,
    show AdjoinRoot.root (suzukiPoly K s) = suzukiY K s from rfl, hy]

private lemma decompAlgHom_comp (hs : 1 ≤ s) (hcard : Fintype.card K = suzukiQ s)
    (g₁ g₂ : SuzukiDecomp K s) :
    (decompAlgHom hcard g₁).comp (decompAlgHom hcard g₂) = decompAlgHom hcard (g₁ * g₂) := by
  apply suzukiFunctionField_algHom_ext hs hcard
  · simp only [AlgHom.comp_apply, decompAlgHom_suzukiX, map_add, map_mul, AlgHom.commutes,
      mul_a, mul_b, Units.val_mul]
    ring
  · simp only [AlgHom.comp_apply, decompAlgHom_suzukiY, decompAlgHom_suzukiX, map_add, map_mul,
      map_pow, AlgHom.commutes, mul_a, mul_b, mul_c, Units.val_mul,
      add_pow_two_mul_suzukiQ0 s ((g₂.a : K) * g₁.b) g₂.b, mul_pow, pow_succ]
    ring

private lemma decompAlgHom_one (hs : 1 ≤ s) (hcard : Fintype.card K = suzukiQ s) :
    decompAlgHom hcard (1 : SuzukiDecomp K s) = AlgHom.id K (SuzukiFunctionField K s) := by
  apply suzukiFunctionField_algHom_ext hs hcard
  · simp [decompAlgHom_suzukiX]
  · simp [decompAlgHom_suzukiY, zero_pow (two_mul_suzukiQ0_ne_zero s)]

/-- The $K$-algebra automorphism $\sigma_{a, b, c} \in \mathrm{Aut}_K(S)$ associated to
$g = [a, b, c] \in A(P_\infty)$ (`paper.md:36-41`). -/
public noncomputable def decompAut (hs : 1 ≤ s) (hcard : Fintype.card K = suzukiQ s)
    (g : SuzukiDecomp K s) :
    SuzukiFunctionField K s ≃ₐ[K] SuzukiFunctionField K s :=
  AlgEquiv.ofAlgHom (decompAlgHom hcard g) (decompAlgHom hcard g⁻¹)
    (by rw [decompAlgHom_comp hs hcard, mul_inv_cancel, decompAlgHom_one hs hcard])
    (by rw [decompAlgHom_comp hs hcard, inv_mul_cancel, decompAlgHom_one hs hcard])

/-- Action of $\sigma_{a,b,c}$ on $x$: $\sigma(x) = a x + b$ (`paper.md:37`). -/
@[simp]
public theorem decompAut_suzukiX (hs : 1 ≤ s) (hcard : Fintype.card K = suzukiQ s)
    (g : SuzukiDecomp K s) :
    decompAut hs hcard g (suzukiX K s) =
      algebraMap K (SuzukiFunctionField K s) (g.a : K) * suzukiX K s +
        algebraMap K (SuzukiFunctionField K s) g.b :=
  decompAlgHom_suzukiX hcard g

/-- Action of $\sigma_{a,b,c}$ on $y$:
$\sigma(y) = a^{2 q_0 + 1} y + a b^{2 q_0} x + c$ (`paper.md:38`). -/
@[simp]
public theorem decompAut_suzukiY (hs : 1 ≤ s) (hcard : Fintype.card K = suzukiQ s)
    (g : SuzukiDecomp K s) :
    decompAut hs hcard g (suzukiY K s) =
      algebraMap K (SuzukiFunctionField K s) ((g.a : K) ^ (2 * suzukiQ0 s + 1)) * suzukiY K s +
        algebraMap K (SuzukiFunctionField K s) ((g.a : K) * g.b ^ (2 * suzukiQ0 s)) * suzukiX K s +
        algebraMap K (SuzukiFunctionField K s) g.c :=
  decompAlgHom_suzukiY hcard g

/-- The group homomorphism $A(P_\infty) \to \mathrm{Aut}_K(S)$ matching the triple product law
(`paper.md:52`). -/
public noncomputable def decompAutHom (hs : 1 ≤ s) (hcard : Fintype.card K = suzukiQ s) :
    SuzukiDecomp K s →* (SuzukiFunctionField K s ≃ₐ[K] SuzukiFunctionField K s) where
  toFun g := decompAut hs hcard g
  map_one' := by
    ext z
    exact congrArg (fun f : SuzukiFunctionField K s →ₐ[K] SuzukiFunctionField K s ↦ f z)
      (decompAlgHom_one hs hcard)
  map_mul' g₁ g₂ := by
    ext z
    exact (congrArg (fun f : SuzukiFunctionField K s →ₐ[K] SuzukiFunctionField K s ↦ f z)
      (decompAlgHom_comp hs hcard g₁ g₂)).symm

/-- Value of `decompAutHom` at a triple `g ∈ A(P_∞)`. -/
@[simp]
public theorem decompAutHom_apply (hs : 1 ≤ s) (hcard : Fintype.card K = suzukiQ s)
    (g : SuzukiDecomp K s) :
    decompAutHom hs hcard g = decompAut hs hcard g := by
  rw [decompAutHom]
  rfl

/-- Faithfulness of $A(P_\infty) \hookrightarrow \mathrm{Aut}_K(S)$ (`paper.md:52`). -/
public theorem decompAutHom_injective (hs : 1 ≤ s) (hcard : Fintype.card K = suzukiQ s) :
    Function.Injective (decompAutHom (K := K) (s := s) hs hcard) := by
  let _ : Field (SuzukiFunctionField K s) := suzukiFunctionFieldField hs hcard
  intro g₁ g₂ heq
  have hx : decompAut hs hcard g₁ (suzukiX K s) = decompAut hs hcard g₂ (suzukiX K s) :=
    congrArg (fun e : SuzukiFunctionField K s ≃ₐ[K] SuzukiFunctionField K s ↦ e (suzukiX K s)) heq
  have hy : decompAut hs hcard g₁ (suzukiY K s) = decompAut hs hcard g₂ (suzukiY K s) :=
    congrArg (fun e : SuzukiFunctionField K s ≃ₐ[K] SuzukiFunctionField K s ↦ e (suzukiY K s)) heq
  rw [decompAut_suzukiX, decompAut_suzukiX] at hx
  rw [decompAut_suzukiY, decompAut_suzukiY] at hy
  have hof_inj : Function.Injective (AdjoinRoot.of (suzukiPoly K s)) :=
    (AdjoinRoot.of (suzukiPoly K s)).injective
  have hx_rat :
      algebraMap K (RatFunc K) (g₁.a : K) * RatFunc.X + algebraMap K (RatFunc K) g₁.b =
        algebraMap K (RatFunc K) (g₂.a : K) * RatFunc.X + algebraMap K (RatFunc K) g₂.b := by
    apply hof_inj
    rw [map_add, map_mul, map_add, map_mul]
    simpa only [AdjoinRoot.algebraMap_eq', RingHom.comp_apply, suzukiX] using hx
  have hx_poly :
      Polynomial.C (g₁.a : K) * Polynomial.X + Polynomial.C g₁.b =
        Polynomial.C (g₂.a : K) * Polynomial.X + Polynomial.C g₂.b := by
    apply RatFunc.algebraMap_injective K
    rw [map_add, map_mul, map_add, map_mul]
    exact hx_rat
  have ha_val : (g₁.a : K) = (g₂.a : K) := by
    have := congrArg (fun p : Polynomial K ↦ p.coeff 1) hx_poly
    simpa using this
  have ha : g₁.a = g₂.a := Units.ext ha_val
  have hb : g₁.b = g₂.b := by
    have := congrArg (fun p : Polynomial K ↦ p.coeff 0) hx_poly
    simpa using this
  rw [ha, hb] at hy
  have hc_alg :
      algebraMap K (SuzukiFunctionField K s) g₁.c = algebraMap K (SuzukiFunctionField K s) g₂.c :=
    add_left_cancel hy
  have hc : g₁.c = g₂.c :=
    (algebraMap K (SuzukiFunctionField K s)).injective hc_alg
  exact SuzukiDecomp.ext ha hb hc

end DecompositionAutomorphisms

end Papers.arxiv_2504_07318

end
