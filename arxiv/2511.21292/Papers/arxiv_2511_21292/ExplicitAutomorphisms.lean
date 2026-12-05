module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xubin Hu, Liming Ma, "The automorphism
   groups of a maximal function field with the second largest genus and its algebraic geometry
   codes", arXiv:2511.21292 (v1), https://arxiv.org/abs/2511.21292. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Papers.arxiv_2511_21292.Defs
public import TauCeti.FieldTheory.FunctionField.Place.Extension.RamificationGroup

import Mathlib.RingTheory.AdjoinRoot
import TauCeti.FieldTheory.FunctionField.Different.Galois
import TauCeti.FieldTheory.FunctionField.Different.Tame

/-!
# Explicit Automorphisms, Semidirect Product Structure, and Conductor of the Abdón–Torres Curve

Constructs the explicit $\mathbb{F}_{q^2}$-automorphisms $[a, b, c]$ ($q = 2^n \ge 4$) of the
Abdón–Torres function field $h(y) = x^{q + 1}$, proves their composition, inversion, and rational
place actions, establishes the subgroups $C$, $N$, $N_0$, and $N \rtimes C$, proves the non-abelian
exponent-$4$ structure of $N$, computes the uniformizer valuation jumps at $P_\infty$, proves the
uniformizer criterion for higher ramification groups, and computes $\mathrm{Cond}(F / k(x))$.

## Main declarations

- `IsAbdonTorresCoordinates.autOfTriple` (`autTripleMul_fst_pow`, `autTripleInv_fst_pow`),
  `cyclicAutSubgroup`, `translationAutSubgroup`, `verticalAutSubgroup`, `explicitAutSubgroup`,
  `semidirectProductEquivExplicitAutSubgroup`.
- `IsAbdonTorresCoordinates.exists_mem_translationAutSubgroup_sq_ne_one` and
  `exists_galoisField_two_four_translationAutSubgroup_counterexample`.
- `IsAbdonTorresCoordinates.ord_inftyPlace_autOfTriple_sq_div_y`,
  `mem_ramificationGroup_iff_le_ord_of_degree_eq_one`, `ramificationJumpBound`,
  `conductorExponent`, `abelianConductor`, `IsAbdonTorresCoordinates.abelianConductor_adjoin_x`.

## Source correspondence

- `Automorphism_group_of_Abdon-Torres_curve.tex`
  (`arXiv:2511.21292v1`): Section 2.1 conductor (`L254–260`), Proposition
  `\label{prop:semiproduct}` (`L544–579`), uniformizer valuation jumps in Proposition
  `\label{prop:ram_Aut_Y2}` (`L610–621`), and Proposition `\label{prop:cond}` (`L645–657`).

## Formalization Notes

1. Proposition `\label{prop:semiproduct}` (`arXiv:2511.21292v1`, `L559`): $N = \{[1, b, c] :
   h(c) = b^{q+1}\}$ of order $q^3 / 2$ is called an elementary $2$-group, whereas
   $[1, b, c]^2 = [1, 0, (b^{q+1})^2 + b^{q+1}]$ makes $N$ a non-abelian $2$-group of exponent $4$
   for every $n \ge 2$ (proved generally and instantiated over $\mathbb{F}_{16}$).
2. Proof of Proposition `\label{prop:ram_Aut_Y2}` (`arXiv:2511.21292v1`, `L615`): expanding the
   numerator of $\sigma(t) - t$ also yields $b^2 y$, whose $P_\infty$-order $-(q + 1)$ exceeds $-2q$
   for $q \ge 4$, leaving the jump $2$ in the case $a = 1$, $b \ne 0$ unchanged.
-/

public section

namespace Papers.arxiv_2511_21292

open Polynomial TauCeti TauCeti.AlgebraicGeometry
open scoped IntermediateField WithZero

/-! ### 1. Parameter Arithmetic and Explicit Automorphisms `[a, b, c]` -/

private theorem pow_two_pow_sq_eq_self {k : Type*} [Field k] [Finite k] {n : ℕ}
    (hk : Nat.card k = (2 ^ n) ^ 2) (z : k) : z ^ (2 ^ n) ^ 2 = z := by
  let _ : Fintype k := Fintype.ofFinite k
  rw [← hk, ← Fintype.card_eq_nat_card]; exact FiniteField.pow_card z
private theorem pow_two_pow_pow_two_pow {k : Type*} [Field k] [Finite k] {n : ℕ}
    (hk : Nat.card k = (2 ^ n) ^ 2) (z : k) : (z ^ (2 ^ n)) ^ (2 ^ n) = z := by
  rw [← pow_mul, ← sq, pow_two_pow_sq_eq_self hk]
private theorem pow_two_pow_eq_inv_of_pow_succ {k : Type*} [Field k] {n : ℕ} {a : k}
    (ha : a ^ (2 ^ n + 1) = 1) : a ^ (2 ^ n) = a⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rwa [← pow_succ])
private theorem inv_pow_two_pow_of_pow_succ {k : Type*} [Field k] {n : ℕ} {a : k}
    (ha : a ^ (2 ^ n + 1) = 1) : (a⁻¹) ^ (2 ^ n) = a := by
  rw [inv_pow, pow_two_pow_eq_inv_of_pow_succ ha, inv_inv]

/-- Closure of the condition $a^{2^n + 1} = 1$ under multiplication. -/
theorem autTripleMul_fst_pow {k : Type*} [CommMonoid k] {n : ℕ} {a₁ a₂ : k}
    (ha₁ : a₁ ^ (2 ^ n + 1) = 1) (ha₂ : a₂ ^ (2 ^ n + 1) = 1) :
    (a₁ * a₂) ^ (2 ^ n + 1) = 1 := by rw [mul_pow, ha₁, ha₂, one_mul]

/-- Closure of $h(c) = b^{2^n + 1}$ under composition $[a_2, b_2, c_2] \cdot [a_1, b_1, c_1]$. -/
theorem eval_abdonTorresPoly_autTripleMul {k : Type*} [Field k] [Finite k] [CharP k 2] {n : ℕ}
    (hn : 1 ≤ n) (hk : Nat.card k = (2 ^ n) ^ 2) {a₁ b₁ c₁ b₂ c₂ : k}
    (ha₁ : a₁ ^ (2 ^ n + 1) = 1) (hbc₁ : (abdonTorresPoly k n).eval c₁ = b₁ ^ (2 ^ n + 1))
    (hbc₂ : (abdonTorresPoly k n).eval c₂ = b₂ ^ (2 ^ n + 1)) :
    (abdonTorresPoly k n).eval ((a₁ * b₂ * b₁ ^ (2 ^ n)) ^ 2 + a₁ * b₂ * b₁ ^ (2 ^ n) + c₁ + c₂) =
      (a₁ * b₂ + b₁) ^ (2 ^ n + 1) := by
  rw [show (a₁ * b₂ * b₁ ^ (2 ^ n)) ^ 2 + a₁ * b₂ * b₁ ^ (2 ^ n) + c₁ + c₂ =
      ((a₁ * b₂ * b₁ ^ (2 ^ n)) ^ 2 + a₁ * b₂ * b₁ ^ (2 ^ n)) + (c₁ + c₂) by ring,
    eval_abdonTorresPoly_add, eval_abdonTorresPoly_sq_add_self hn, eval_abdonTorresPoly_add,
    hbc₁, hbc₂, mul_pow, mul_pow, pow_two_pow_pow_two_pow hk b₁, pow_succ (a₁ * b₂ + b₁),
    add_pow_expChar_pow _ _ 2 n, mul_pow,
    show (a₁ ^ (2 ^ n) * b₂ ^ (2 ^ n) + b₁ ^ (2 ^ n)) * (a₁ * b₂ + b₁) =
      a₁ ^ (2 ^ n + 1) * b₂ ^ (2 ^ n + 1) + a₁ ^ (2 ^ n) * b₂ ^ (2 ^ n) * b₁ +
        a₁ * b₂ * b₁ ^ (2 ^ n) + b₁ ^ (2 ^ n + 1) by simp only [pow_succ]; ring,
    ha₁, one_mul]; ring

/-- Closure of the condition $a^{2^n + 1} = 1$ under inversion. -/
theorem autTripleInv_fst_pow {k : Type*} [DivisionCommMonoid k] {n : ℕ} {a : k}
    (ha : a ^ (2 ^ n + 1) = 1) : (a⁻¹) ^ (2 ^ n + 1) = 1 := by rw [inv_pow, ha, inv_one]

private theorem eval_abdonTorresPoly_pow_two_pow {R : Type*} [CommRing R] [CharP R 2]
    (n m : ℕ) (c : R) :
    (abdonTorresPoly R n).eval (c ^ (2 ^ m)) = ((abdonTorresPoly R n).eval c) ^ (2 ^ m) := by
  induction n with
  | zero => simp [zero_pow (Nat.two_pow_pos m).ne']
  | succ n ih =>
      rw [abdonTorresPoly_succ, eval_add, eval_X_pow, ih, eval_add, eval_X_pow,
        add_pow_expChar_pow _ _ 2 m, ← pow_mul, mul_comm, pow_mul]

/-- Closure of $h(c) = b^{2^n + 1}$ under inversion
$[a, b, c]^{-1} = [a^{-1}, a^{-1} b, c^{2^n}]$. -/
theorem eval_abdonTorresPoly_autTripleInv {k : Type*} [Field k] [Finite k] [CharP k 2] {n : ℕ}
    (hk : Nat.card k = (2 ^ n) ^ 2) {a b c : k} (ha : a ^ (2 ^ n + 1) = 1)
    (hbc : (abdonTorresPoly k n).eval c = b ^ (2 ^ n + 1)) :
    (abdonTorresPoly k n).eval (c ^ (2 ^ n)) = (a⁻¹ * b) ^ (2 ^ n + 1) := by
  rw [eval_abdonTorresPoly_pow_two_pow, hbc, mul_pow, autTripleInv_fst_pow ha, one_mul,
    pow_succ, mul_pow, pow_two_pow_pow_two_pow hk b, mul_comm]

/-- Defining relation for the image of an affine rational place $P_{u, v}$ under $[a, b, c]$. -/
theorem eval_abdonTorresPoly_smul_affinePlace {k : Type*} [Field k] [Finite k] [CharP k 2]
    {n : ℕ} (hn : 1 ≤ n) (hk : Nat.card k = (2 ^ n) ^ 2) {a b c u v : k}
    (ha : a ^ (2 ^ n + 1) = 1) (hbc : (abdonTorresPoly k n).eval c = b ^ (2 ^ n + 1))
    (huv : (abdonTorresPoly k n).eval v = u ^ (2 ^ n + 1)) :
    (abdonTorresPoly k n).eval (v + (b ^ (2 ^ n) * u) ^ 2 + b ^ (2 ^ n) * u + c ^ (2 ^ n)) =
      (a⁻¹ * (u + b)) ^ (2 ^ n + 1) := by
  rw [show v + (b ^ (2 ^ n) * u) ^ 2 + b ^ (2 ^ n) * u + c ^ (2 ^ n) =
      v + ((b ^ (2 ^ n) * u) ^ 2 + b ^ (2 ^ n) * u) + c ^ (2 ^ n) by ring,
    eval_abdonTorresPoly_add, eval_abdonTorresPoly_add, huv, eval_abdonTorresPoly_sq_add_self hn,
    eval_abdonTorresPoly_autTripleInv hk ha hbc, mul_pow a⁻¹, mul_pow a⁻¹,
    autTripleInv_fst_pow ha, one_mul, one_mul, mul_pow, pow_two_pow_pow_two_pow hk b,
    pow_succ (u + b), add_pow_expChar_pow _ _ 2 n]; simp only [pow_succ]; ring

private theorem ne_zero_of_pow_succ_eq_one {k : Type*} [Field k] {n : ℕ} {a : k}
    (ha : a ^ (2 ^ n + 1) = 1) : a ≠ 0 := by
  rintro rfl; rw [zero_pow (by positivity)] at ha; exact zero_ne_one ha
private theorem valuation_algebraMap_mul_lt_one {k F : Type*} [Field k] [Field F] [Algebra k F]
    (P : Place k F) (r : k) {w : F} (hw : P.valuation w < 1) :
    P.valuation (algebraMap k F r * w) < 1 := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · rw [map_mul, P.valuation_eq_one_of_isAlgebraic (isAlgebraic_algebraMap r)
      ((_root_.map_ne_zero _).mpr hr), one_mul]; exact hw

theorem eval_abdonTorresPoly_zero_eq_zero_pow (R : Type*) [Semiring R] (n : ℕ) :
    (abdonTorresPoly R n).eval (0 : R) = (0 : R) ^ (2 ^ n + 1) := by
  simp [zero_pow (by positivity : 2 ^ n + 1 ≠ 0)]

private theorem pow_eq_one_of_mem_ker {k : Type*} [Field k] {n : ℕ}
    (u : (powMonoidHom (2 ^ n + 1) : kˣ →* kˣ).ker) : ((u : kˣ) : k) ^ (2 ^ n + 1) = 1 := by
  have hk0 : (u : kˣ) ^ (2 ^ n + 1) = 1 := by simpa [powMonoidHom] using MonoidHom.mem_ker.mp u.2
  simpa only [Units.val_pow_eq_pow_val, Units.val_one] using congrArg Units.val hk0

namespace IsAbdonTorresCoordinates
variable {k F : Type*} [Field k] [Field F] [Algebra k F] {n : ℕ} {x y : F}
  (h : IsAbdonTorresCoordinates k n x y)
include h

private noncomputable def adjoinRootEquiv : AdjoinRoot (minpoly k⟮x⟯ y) ≃ₐ[k⟮x⟯] F :=
  (IntermediateField.adjoinRootEquivAdjoin k⟮x⟯ h.isIntegral_adjoin_x).trans
    ((IntermediateField.equivOfEq h.adjoin_adjoin_eq_top).trans IntermediateField.topEquiv)
private theorem adjoinRootEquiv_root : adjoinRootEquiv h (AdjoinRoot.root _) = y := by
  simp [adjoinRootEquiv, IntermediateField.adjoinRootEquivAdjoin_apply_root]
private theorem transcendental_mul_add {a : k} (ha0 : a ≠ 0) (b : k) :
    Transcendental k (algebraMap k F a * x + algebraMap k F b) :=
  fun halg ↦ h.transcendental_x <| by
    rw [← mem_algebraicClosure_iff] at halg ⊢
    have h1 : algebraMap k F a * x ∈ algebraicClosure k F := by
      simpa using sub_mem halg (mem_algebraicClosure_iff.mpr (isAlgebraic_algebraMap b))
    have h2 := mul_mem (mem_algebraicClosure_iff.mpr (isAlgebraic_algebraMap a⁻¹)) h1
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha0, map_one, one_mul] at h2

section ExplicitAut
variable [Finite k] (hk : Nat.card k = (2 ^ n) ^ 2)
include hk

private theorem eval_abdonTorresPoly_autImage {a b c : k} (ha : a ^ (2 ^ n + 1) = 1)
    (hbc : (abdonTorresPoly k n).eval c = b ^ (2 ^ n + 1)) :
    (abdonTorresPoly F n).eval (y + algebraMap k F ((a * b ^ (2 ^ n)) ^ 2) * x ^ 2 +
      algebraMap k F (a * b ^ (2 ^ n)) * x + algebraMap k F c) =
      (algebraMap k F a * x + algebraMap k F b) ^ (2 ^ n + 1) := by
  have := h.char_two; have := h.charP_top; set u : F := algebraMap k F (a * b ^ (2 ^ n)) * x
  rw [show algebraMap k F ((a * b ^ (2 ^ n)) ^ 2) * x ^ 2 = u ^ 2 by dsimp [u]; rw [map_pow]; ring,
    show y + u ^ 2 + u + algebraMap k F c = y + (u ^ 2 + u) + algebraMap k F c by ring,
    eval_abdonTorresPoly_add, eval_abdonTorresPoly_add, h.eval_equation,
    eval_abdonTorresPoly_sq_add_self h.one_le,
    show (abdonTorresPoly F n).eval (algebraMap k F c) = algebraMap k F (b ^ (2 ^ n + 1)) by
      rw [← map_abdonTorresPoly (algebraMap k F), eval_map_apply, hbc],
    show u ^ (2 ^ n) = algebraMap k F (a ^ (2 ^ n) * b) * x ^ (2 ^ n) by
      dsimp [u]; rw [mul_pow, ← map_pow, mul_pow, pow_two_pow_pow_two_pow hk b],
    pow_succ (algebraMap k F a * x + algebraMap k F b), add_pow_expChar_pow _ _ 2 n,
    mul_pow, ← map_pow, ← map_pow]
  have haF : algebraMap k F a ^ (2 ^ n + 1) = 1 := by rw [← map_pow, ha, map_one]
  calc x ^ (2 ^ n + 1) + (algebraMap k F (a ^ (2 ^ n) * b) * x ^ (2 ^ n) + u) +
        algebraMap k F (b ^ (2 ^ n + 1))
      = algebraMap k F a ^ (2 ^ n + 1) * x ^ (2 ^ n + 1) +
          algebraMap k F (a ^ (2 ^ n)) * x ^ (2 ^ n) * algebraMap k F b +
          algebraMap k F a * x * algebraMap k F (b ^ (2 ^ n)) + algebraMap k F b ^ (2 ^ n + 1) := by
        dsimp [u]; rw [haF, one_mul]; simp only [map_mul, map_pow]; ring
    _ = (algebraMap k F (a ^ (2 ^ n)) * x ^ (2 ^ n) + algebraMap k F (b ^ (2 ^ n))) *
          (algebraMap k F a * x + algebraMap k F b) := by simp only [pow_succ, map_pow]; ring

private theorem eval₂_minpoly_autImage {a b c : k} (ha : a ^ (2 ^ n + 1) = 1)
    (hbc : (abdonTorresPoly k n).eval c = b ^ (2 ^ n + 1)) :
    (minpoly k⟮x⟯ y).eval₂ (h.transcendental_x.algHomAdjoin
      (transcendental_mul_add h (ne_zero_of_pow_succ_eq_one ha) b)).toRingHom
      (y + algebraMap k F ((a * b ^ (2 ^ n)) ^ 2) * x ^ 2 +
        algebraMap k F (a * b ^ (2 ^ n)) * x + algebraMap k F c) = 0 := by
  rw [h.minpoly_adjoin_x, eval₂_sub, ← eval_map, map_abdonTorresPoly, eval₂_C]
  change (abdonTorresPoly F n).eval _ - (h.transcendental_x.algHomAdjoin
    (transcendental_mul_add h (ne_zero_of_pow_succ_eq_one ha) b))
    (IntermediateField.AdjoinSimple.gen k x ^ (2 ^ n + 1)) = 0
  rw [map_pow (h.transcendental_x.algHomAdjoin _), Transcendental.algHomAdjoin_gen,
    eval_abdonTorresPoly_autImage h hk ha hbc, sub_self]

private noncomputable def autAlgHom {a b c : k} (ha : a ^ (2 ^ n + 1) = 1)
    (hbc : (abdonTorresPoly k n).eval c = b ^ (2 ^ n + 1)) : F →ₐ[k] F :=
  (AdjoinRoot.liftAlgHom _
    (h.transcendental_x.algHomAdjoin (transcendental_mul_add h (ne_zero_of_pow_succ_eq_one ha) b))
    (y + algebraMap k F ((a * b ^ (2 ^ n)) ^ 2) * x ^ 2 +
      algebraMap k F (a * b ^ (2 ^ n)) * x + algebraMap k F c)
    (eval₂_minpoly_autImage h hk ha hbc)).comp ((adjoinRootEquiv h).symm.restrictScalars k).toAlgHom

private theorem autAlgHom_apply_x {a b c : k} (ha : a ^ (2 ^ n + 1) = 1)
    (hbc : (abdonTorresPoly k n).eval c = b ^ (2 ^ n + 1)) :
    autAlgHom h hk ha hbc x = algebraMap k F a * x + algebraMap k F b := by
  have hz : autAlgHom h hk ha hbc (algebraMap k⟮x⟯ F (IntermediateField.AdjoinSimple.gen k x)) =
      h.transcendental_x.algHomAdjoin (transcendental_mul_add h (ne_zero_of_pow_succ_eq_one ha) b)
        (IntermediateField.AdjoinSimple.gen k x) := by
    rw [← (adjoinRootEquiv h).commutes (IntermediateField.AdjoinSimple.gen k x)]
    simp [autAlgHom, AdjoinRoot.algebraMap_eq]
  rwa [IntermediateField.AdjoinSimple.algebraMap_gen, Transcendental.algHomAdjoin_gen] at hz

private theorem autAlgHom_apply_y {a b c : k} (ha : a ^ (2 ^ n + 1) = 1)
    (hbc : (abdonTorresPoly k n).eval c = b ^ (2 ^ n + 1)) :
    autAlgHom h hk ha hbc y = y + algebraMap k F ((a * b ^ (2 ^ n)) ^ 2) * x ^ 2 +
      algebraMap k F (a * b ^ (2 ^ n)) * x + algebraMap k F c :=
  (congrArg (autAlgHom h hk ha hbc) (adjoinRootEquiv_root h).symm).trans (by simp [autAlgHom])

/-- The explicit $k$-automorphism $[a, b, c]$ of the Abdón–Torres function field sending
$x \mapsto a x + b$ and $y \mapsto y + (a b^{2^n})^2 x^2 + a b^{2^n} x + c$. -/
noncomputable def autOfTriple {a b c : k} (ha : a ^ (2 ^ n + 1) = 1)
    (hbc : (abdonTorresPoly k n).eval c = b ^ (2 ^ n + 1)) : F ≃ₐ[k] F :=
  AlgEquiv.ofBijective (autAlgHom h hk ha hbc) ⟨(autAlgHom h hk ha hbc).injective, by
    rw [← AlgHom.fieldRange_eq_top, eq_top_iff, ← h.adjoin_eq_top, IntermediateField.adjoin_le_iff]
    set R := (autAlgHom h hk ha hbc).fieldRange; have ha0 := ne_zero_of_pow_succ_eq_one ha
    have hx : x ∈ R := by
      have h1 := sub_mem (AlgHom.mem_fieldRange.mpr ⟨x, rfl⟩) (R.algebraMap_mem b)
      rw [autAlgHom_apply_x h hk ha hbc, add_sub_cancel_right] at h1
      have h2 := mul_mem (R.algebraMap_mem a⁻¹) h1
      rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha0, map_one, one_mul] at h2
    have hy : y ∈ R := by
      have h1 := sub_mem (AlgHom.mem_fieldRange.mpr ⟨y, rfl⟩) (R.algebraMap_mem c)
      rw [autAlgHom_apply_y h hk ha hbc, add_sub_cancel_right] at h1
      have h2 := sub_mem h1 (mul_mem (R.algebraMap_mem (a * b ^ (2 ^ n))) hx)
      rw [add_sub_cancel_right] at h2
      have h3 := sub_mem h2 (mul_mem (R.algebraMap_mem ((a * b ^ (2 ^ n)) ^ 2)) (pow_mem hx 2))
      rwa [add_sub_cancel_right] at h3
    rintro z (rfl | rfl); exacts [hx, hy]⟩

@[simp] theorem autOfTriple_apply_x {a b c : k} (ha : a ^ (2 ^ n + 1) = 1)
    (hbc : (abdonTorresPoly k n).eval c = b ^ (2 ^ n + 1)) :
    h.autOfTriple hk ha hbc x = algebraMap k F a * x + algebraMap k F b :=
  autAlgHom_apply_x h hk ha hbc

@[simp] theorem autOfTriple_apply_y {a b c : k} (ha : a ^ (2 ^ n + 1) = 1)
    (hbc : (abdonTorresPoly k n).eval c = b ^ (2 ^ n + 1)) :
    h.autOfTriple hk ha hbc y = y + algebraMap k F ((a * b ^ (2 ^ n)) ^ 2) * x ^ 2 +
      algebraMap k F (a * b ^ (2 ^ n)) * x + algebraMap k F c := autAlgHom_apply_y h hk ha hbc

/-- Faithfulness of $[a, b, c]$:
$[a_1, b_1, c_1] = [a_2, b_2, c_2] \iff (a_1, b_1, c_1) = (a_2, b_2, c_2)$. -/
@[simp] theorem autOfTriple_inj {a₁ b₁ c₁ a₂ b₂ c₂ : k}
    (ha₁ : a₁ ^ (2 ^ n + 1) = 1) (hbc₁ : (abdonTorresPoly k n).eval c₁ = b₁ ^ (2 ^ n + 1))
    (ha₂ : a₂ ^ (2 ^ n + 1) = 1) (hbc₂ : (abdonTorresPoly k n).eval c₂ = b₂ ^ (2 ^ n + 1)) :
    h.autOfTriple hk ha₁ hbc₁ = h.autOfTriple hk ha₂ hbc₂ ↔ a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  refine ⟨fun heq ↦ ?_, fun ⟨ha, hb, hc⟩ ↦ by subst ha hb hc; rfl⟩
  have hx := congrArg (· x) heq; simp only [autOfTriple_apply_x] at hx
  have ha_eq : a₁ = a₂ := by
    by_contra hne
    have hsub : algebraMap k F (a₁ - a₂) * x = algebraMap k F (b₂ - b₁) := by
      simp only [map_sub]; linear_combination hx
    exact h.transcendental_x ((by rw [map_mul, ← hsub, ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ (sub_ne_zero.mpr hne), map_one, one_mul] :
        x = algebraMap k F ((a₁ - a₂)⁻¹ * (b₂ - b₁))) ▸ isAlgebraic_algebraMap _)
  subst ha_eq; have hb_eq : b₁ = b₂ := (algebraMap k F).injective (add_left_cancel hx); subst hb_eq
  have hy := congrArg (· y) heq; simp only [autOfTriple_apply_y] at hy
  exact ⟨rfl, rfl, (algebraMap k F).injective (add_left_cancel hy)⟩

/-- The triple $[1, 0, 0]$ represents the identity automorphism. -/
@[simp] theorem autOfTriple_one (ha : (1 : k) ^ (2 ^ n + 1) = 1)
    (hbc : (abdonTorresPoly k n).eval (0 : k) = (0 : k) ^ (2 ^ n + 1)) :
    h.autOfTriple hk ha hbc = 1 := by
  refine IntermediateField.algEquiv_ext_of_adjoin_eq_top h.adjoin_eq_top ?_
  rintro z (rfl | rfl) <;> simp [zero_pow (Nat.two_pow_pos n).ne']

/-- Composition law for explicit automorphisms $[a_2, b_2, c_2] \cdot [a_1, b_1, c_1]$. -/
theorem autOfTriple_mul {a₁ b₁ c₁ a₂ b₂ c₂ : k}
    (ha₁ : a₁ ^ (2 ^ n + 1) = 1) (hbc₁ : (abdonTorresPoly k n).eval c₁ = b₁ ^ (2 ^ n + 1))
    (ha₂ : a₂ ^ (2 ^ n + 1) = 1) (hbc₂ : (abdonTorresPoly k n).eval c₂ = b₂ ^ (2 ^ n + 1)) :
    h.autOfTriple hk ha₂ hbc₂ * h.autOfTriple hk ha₁ hbc₁ = h.autOfTriple hk
      (autTripleMul_fst_pow ha₁ ha₂)
      (@eval_abdonTorresPoly_autTripleMul k _ _ h.char_two n h.one_le hk _ _ _ _ _ ha₁ hbc₁ hbc₂) :=
    by
  have := h.char_two; have := h.charP_top
  refine IntermediateField.algEquiv_ext_of_adjoin_eq_top h.adjoin_eq_top ?_
  rintro z (rfl | rfl)
  · simp only [AlgEquiv.mul_apply, autOfTriple_apply_x, map_add, map_mul, AlgEquiv.commutes]; ring
  · have hlin : a₁ * a₂ * (a₁ * b₂ + b₁) ^ (2 ^ n) = a₂ * b₂ ^ (2 ^ n) + a₁ * a₂ * b₁ ^ (2 ^ n) :=
      calc a₁ * a₂ * (a₁ * b₂ + b₁) ^ (2 ^ n)
          = a₁ ^ (2 ^ n + 1) * a₂ * b₂ ^ (2 ^ n) + a₁ * a₂ * b₁ ^ (2 ^ n) := by
              rw [add_pow_expChar_pow _ _ 2 n, mul_pow, pow_succ']; ring
        _ = a₂ * b₂ ^ (2 ^ n) + a₁ * a₂ * b₁ ^ (2 ^ n) := by rw [ha₁, one_mul]
    simp only [AlgEquiv.mul_apply, autOfTriple_apply_y, autOfTriple_apply_x, map_add, map_mul,
      map_pow, AlgEquiv.commutes, hlin]
    simp only [← map_pow, ← map_mul, ← map_add, add_pow_expChar _ _ 2, mul_pow]
    simp only [map_add, map_mul, map_pow]; ring

/-- Inversion law $[a, b, c]^{-1} = [a^{-1}, a^{-1} b, c^{2^n}]$. -/
theorem autOfTriple_inv {a b c : k} (ha : a ^ (2 ^ n + 1) = 1)
    (hbc : (abdonTorresPoly k n).eval c = b ^ (2 ^ n + 1)) :
    (h.autOfTriple hk ha hbc)⁻¹ = h.autOfTriple hk (autTripleInv_fst_pow ha)
      (@eval_abdonTorresPoly_autTripleInv k _ _ h.char_two n hk _ _ _ ha hbc) := by
  have := h.char_two; have ha0 : a ≠ 0 := ne_zero_of_pow_succ_eq_one ha
  rw [inv_eq_iff_mul_eq_one, autOfTriple_mul]
  refine (h.autOfTriple_one hk (one_pow _) (eval_abdonTorresPoly_zero_eq_zero_pow k n)).symm ▸ ?_
  rw [h.autOfTriple_inj]; refine ⟨inv_mul_cancel₀ ha0, CharTwo.add_self_eq_zero _, ?_⟩
  have hprod : a⁻¹ * b * (a⁻¹ * b) ^ (2 ^ n) = (abdonTorresPoly k n).eval c := by
    rw [mul_pow, inv_pow_two_pow_of_pow_succ ha, hbc, pow_succ',
      show a⁻¹ * b * (a * b ^ (2 ^ n)) = (a⁻¹ * a) * (b * b ^ (2 ^ n)) by ring,
      inv_mul_cancel₀ ha0, one_mul]
  rw [hprod, sq_add_eval_abdonTorresPoly h.one_le c,
    show c ^ (2 ^ n) + c + c ^ (2 ^ n) + c = (c ^ (2 ^ n) + c ^ (2 ^ n)) + (c + c) by ring,
    CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero]

@[simp] theorem autOfTriple_symm_apply_x {a b c : k} (ha : a ^ (2 ^ n + 1) = 1)
    (hbc : (abdonTorresPoly k n).eval c = b ^ (2 ^ n + 1)) :
    (h.autOfTriple hk ha hbc).symm x = algebraMap k F a⁻¹ * x + algebraMap k F (a⁻¹ * b) := by
  change (h.autOfTriple hk ha hbc)⁻¹ x = _; rw [h.autOfTriple_inv hk ha hbc, autOfTriple_apply_x]

@[simp] theorem autOfTriple_symm_apply_y {a b c : k} (ha : a ^ (2 ^ n + 1) = 1)
    (hbc : (abdonTorresPoly k n).eval c = b ^ (2 ^ n + 1)) :
    (h.autOfTriple hk ha hbc).symm y = y + algebraMap k F ((b ^ (2 ^ n)) ^ 2) * x ^ 2 +
      algebraMap k F (b ^ (2 ^ n)) * x + algebraMap k F (c ^ (2 ^ n)) := by
  have := h.char_two; have ha0 : a ≠ 0 := ne_zero_of_pow_succ_eq_one ha
  change (h.autOfTriple hk ha hbc)⁻¹ y = _; rw [h.autOfTriple_inv hk ha hbc, autOfTriple_apply_y]
  rw [show a⁻¹ * (a⁻¹ * b) ^ (2 ^ n) = b ^ (2 ^ n) by
    rw [mul_pow, inv_pow_two_pow_of_pow_succ ha, ← mul_assoc, inv_mul_cancel₀ ha0, one_mul]]

/-- Every explicit automorphism $[a, b, c]$ fixes the infinity place $P_\infty$. -/
theorem autOfTriple_smul_inftyPlace {a b c : k} (ha : a ^ (2 ^ n + 1) = 1)
    (hbc : (abdonTorresPoly k n).eval c = b ^ (2 ^ n + 1)) :
    h.autOfTriple hk ha hbc • h.inftyPlace = h.inftyPlace := by
  by_contra hne
  have hnn := (h.autOfTriple hk ha hbc • h.inftyPlace).mem_integers_iff_ord_nonneg.mp
    (h.x_mem_integers_of_ne_inftyPlace hne)
  rw [Place.ord_smul, h.autOfTriple_symm_apply_x] at hnn
  have ha0 := inv_ne_zero (ne_zero_of_pow_succ_eq_one ha); have hx0 := h.transcendental_x.ne_zero
  have hax0 := mul_ne_zero ((_root_.map_ne_zero (algebraMap k F)).mpr ha0) hx0
  have hax_ord : h.inftyPlace.ord (algebraMap k F a⁻¹ * x) = -(2 ^ (n - 1) : ℤ) := by
    rw [h.inftyPlace.ord_mul ((_root_.map_ne_zero _).mpr ha0) hx0,
      h.inftyPlace.ord_eq_zero_of_isAlgebraic (isAlgebraic_algebraMap _), zero_add,
      h.ord_inftyPlace_x]
  have hneg : h.inftyPlace.ord (algebraMap k F a⁻¹ * x + algebraMap k F (a⁻¹ * b)) < 0 := by
    by_cases hb0 : a⁻¹ * b = 0
    · rw [hb0, map_zero, add_zero, hax_ord]; exact neg_neg_of_pos (by positivity)
    · have hcb := h.inftyPlace.ord_eq_zero_of_isAlgebraic (isAlgebraic_algebraMap (a⁻¹ * b))
      rw [h.inftyPlace.ord_add_eq_min_of_ord_ne hax0 ((_root_.map_ne_zero _).mpr hb0)
        (by rw [hax_ord, hcb]; exact (neg_neg_of_pos (by positivity)).ne), hax_ord, hcb,
        min_eq_left (neg_neg_of_pos (by positivity)).le]; exact neg_neg_of_pos (by positivity)
  omega

/-- Explicit action of $[a, b, c]$ on an affine rational place $P_{u, v}$. -/
@[simp] theorem autOfTriple_smul_affinePlace {a b c u v : k} (ha : a ^ (2 ^ n + 1) = 1)
    (hbc : (abdonTorresPoly k n).eval c = b ^ (2 ^ n + 1))
    (huv : (abdonTorresPoly k n).eval v = u ^ (2 ^ n + 1)) :
    h.autOfTriple hk ha hbc • h.affinePlace huv = h.affinePlace
      (@eval_abdonTorresPoly_smul_affinePlace k _ _ h.char_two n h.one_le hk _ _ _ _ _ ha hbc huv)
      := by
  have := h.char_two; have := h.charP_top; set P := h.affinePlace huv
  have h2 : (2 : F) = 0 := by simpa using CharP.cast_eq_zero F 2
  have hxP := h.valuation_affinePlace_x_sub_C_lt_one huv
  refine h.eq_affinePlace_of_valuation_lt_one hk _ ?_ ?_
  · rw [Place.valuation_smul, map_sub, AlgEquiv.commutes, h.autOfTriple_symm_apply_x,
      show algebraMap k F a⁻¹ * x + algebraMap k F (a⁻¹ * b) - algebraMap k F (a⁻¹ * (u + b)) =
        algebraMap k F a⁻¹ * (x - algebraMap k F u) by simp only [map_mul, map_add]; ring]
    exact valuation_algebraMap_mul_lt_one P a⁻¹ hxP
  · rw [Place.valuation_smul, map_sub, AlgEquiv.commutes, h.autOfTriple_symm_apply_y,
      show y + algebraMap k F ((b ^ (2 ^ n)) ^ 2) * x ^ 2 +
          algebraMap k F (b ^ (2 ^ n)) * x + algebraMap k F (c ^ (2 ^ n)) -
          algebraMap k F (v + (b ^ (2 ^ n) * u) ^ 2 + b ^ (2 ^ n) * u + c ^ (2 ^ n)) =
        (y - algebraMap k F v) + algebraMap k F ((b ^ (2 ^ n)) ^ 2) * (x - algebraMap k F u) ^ 2 +
          algebraMap k F (b ^ (2 ^ n)) * (x - algebraMap k F u) by
        simp only [CharTwo.sub_eq_add, add_pow_expChar _ _ 2, map_add, map_mul, map_pow]
        ring_nf; simp [h2]]
    exact P.valuation.map_add_lt
      (P.valuation.map_add_lt (h.valuation_affinePlace_y_sub_C_lt_one huv)
        (valuation_algebraMap_mul_lt_one P _
          (by rw [map_pow]; exact pow_lt_one₀ zero_le hxP two_ne_zero)))
      (valuation_algebraMap_mul_lt_one P _ hxP)

/-! ### 2. Subgroups `C`, `N`, `N₀`, `explicitAutSubgroup`, and Semidirect Product `N ⋊ C` -/

/-- The cyclic scaling subgroup $C = \{[a, 0, 0] : a^{2^n + 1} = 1\}$ of $\mathrm{Aut}(F / k)$. -/
noncomputable def cyclicAutSubgroup : Subgroup (F ≃ₐ[k] F) where
  carrier := {σ | ∃ (a : k) (ha : a ^ (2 ^ n + 1) = 1),
    σ = h.autOfTriple hk ha (eval_abdonTorresPoly_zero_eq_zero_pow k n)}
  mul_mem' := by
    rintro _ _ ⟨a₂, ha₂, rfl⟩ ⟨a₁, ha₁, rfl⟩; refine ⟨a₁ * a₂, autTripleMul_fst_pow ha₁ ha₂, ?_⟩
    rw [h.autOfTriple_mul, h.autOfTriple_inj]; simp [zero_pow (Nat.two_pow_pos n).ne']
  one_mem' := ⟨1, one_pow _, (h.autOfTriple_one hk _ _).symm⟩
  inv_mem' := by
    rintro _ ⟨a, ha, rfl⟩; refine ⟨a⁻¹, autTripleInv_fst_pow ha, ?_⟩
    rw [h.autOfTriple_inv, h.autOfTriple_inj]; simp [zero_pow (Nat.two_pow_pos n).ne']

theorem mem_cyclicAutSubgroup_iff {σ : F ≃ₐ[k] F} :
    σ ∈ h.cyclicAutSubgroup hk ↔ ∃ (a : k) (ha : a ^ (2 ^ n + 1) = 1),
      σ = h.autOfTriple hk ha (eval_abdonTorresPoly_zero_eq_zero_pow k n) := by rfl

theorem mem_cyclicAutSubgroup_iff_apply {σ : F ≃ₐ[k] F} :
    σ ∈ h.cyclicAutSubgroup hk ↔
      ∃ a : k, a ^ (2 ^ n + 1) = 1 ∧ σ x = algebraMap k F a * x ∧ σ y = y := by
  refine ⟨fun ⟨a, ha, hσ⟩ ↦ ?_, fun ⟨a, ha, hσx, hσy⟩ ↦
    ⟨a, ha, IntermediateField.algEquiv_ext_of_adjoin_eq_top h.adjoin_eq_top ?_⟩⟩
  · subst hσ; exact ⟨a, ha, by simp, by simp [zero_pow (Nat.two_pow_pos n).ne']⟩
  · rintro z (rfl | rfl) <;> simp [hσx, hσy, zero_pow (Nat.two_pow_pos n).ne']

/-- The translation subgroup $N = \{[1, b, c] : h(c) = b^{2^n + 1}\}$ of $\mathrm{Aut}(F / k)$. -/
noncomputable def translationAutSubgroup : Subgroup (F ≃ₐ[k] F) where
  carrier := {σ | ∃ (b c : k) (hbc : (abdonTorresPoly k n).eval c = b ^ (2 ^ n + 1)),
    σ = h.autOfTriple hk (one_pow _) hbc}
  mul_mem' := by
    rintro _ _ ⟨b₂, c₂, hbc₂, rfl⟩ ⟨b₁, c₁, hbc₁, rfl⟩
    rw [h.autOfTriple_mul hk (one_pow _) hbc₁ (one_pow _) hbc₂]
    exact ⟨_, _, @eval_abdonTorresPoly_autTripleMul k _ _ h.char_two n h.one_le hk _ _ _ _ _
      (one_pow _) hbc₁ hbc₂, (h.autOfTriple_inj hk _ _ _ _).mpr ⟨one_mul 1, rfl, rfl⟩⟩
  one_mem' := ⟨0, 0, eval_abdonTorresPoly_zero_eq_zero_pow k n, (h.autOfTriple_one hk _ _).symm⟩
  inv_mem' := by
    rintro _ ⟨b, c, hbc, rfl⟩; rw [h.autOfTriple_inv hk (one_pow _) hbc]
    exact ⟨_, _, @eval_abdonTorresPoly_autTripleInv k _ _ h.char_two n hk _ _ _ (one_pow _) hbc,
      (h.autOfTriple_inj hk _ _ _ _).mpr ⟨inv_one, rfl, rfl⟩⟩

theorem mem_translationAutSubgroup_iff {σ : F ≃ₐ[k] F} :
    σ ∈ h.translationAutSubgroup hk ↔ ∃ (b c : k)
      (hbc : (abdonTorresPoly k n).eval c = b ^ (2 ^ n + 1)),
      σ = h.autOfTriple hk (one_pow _) hbc := by rfl

theorem mem_translationAutSubgroup_iff_apply {σ : F ≃ₐ[k] F} :
    σ ∈ h.translationAutSubgroup hk ↔
      ∃ b c : k, (abdonTorresPoly k n).eval c = b ^ (2 ^ n + 1) ∧ σ x = x + algebraMap k F b ∧
        σ y = y + algebraMap k F ((b ^ (2 ^ n)) ^ 2) * x ^ 2 +
          algebraMap k F (b ^ (2 ^ n)) * x + algebraMap k F c := by
  refine ⟨fun ⟨b, c, hbc, hσ⟩ ↦ ?_, fun ⟨b, c, hbc, hσx, hσy⟩ ↦
    ⟨b, c, hbc, IntermediateField.algEquiv_ext_of_adjoin_eq_top h.adjoin_eq_top ?_⟩⟩
  · subst hσ; exact ⟨b, c, hbc, by simp, by simp⟩
  · rintro z (rfl | rfl) <;> simp [hσx, hσy]

/-- The vertical translation subgroup $N_0 = \{[1, 0, c] : h(c) = 0\}$ fixing $x$. -/
noncomputable def verticalAutSubgroup : Subgroup (F ≃ₐ[k] F) where
  carrier := {σ | ∃ (c : k) (hc : (abdonTorresPoly k n).eval c = 0), σ = h.autOfTriple hk
    (one_pow _) (b := 0) (c := c) (by rw [hc, zero_pow (by positivity : 2 ^ n + 1 ≠ 0)])}
  mul_mem' := by
    have := h.char_two; rintro _ _ ⟨c₂, hc₂, rfl⟩ ⟨c₁, hc₁, rfl⟩
    rw [h.autOfTriple_mul hk (one_pow _) (b₁ := 0) (c₁ := c₁)
      (by rw [hc₁, zero_pow (by positivity)]) (one_pow _) (b₂ := 0) (c₂ := c₂)
      (by rw [hc₂, zero_pow (by positivity)])]
    refine ⟨c₁ + c₂, by rw [eval_abdonTorresPoly_add, hc₁, hc₂, add_zero], ?_⟩
    rw [h.autOfTriple_inj]; simp [zero_pow (Nat.two_pow_pos n).ne']
  one_mem' := ⟨0, eval_abdonTorresPoly_zero n, (h.autOfTriple_one hk _ _).symm⟩
  inv_mem' := by
    have := h.char_two; rintro _ ⟨c, hc, rfl⟩
    rw [h.autOfTriple_inv hk (one_pow _) (b := 0) (c := c) (by rw [hc, zero_pow (by positivity)])]
    refine ⟨c ^ (2 ^ n),
      by rw [eval_abdonTorresPoly_pow_two_pow, hc, zero_pow (Nat.two_pow_pos n).ne'], ?_⟩
    rw [h.autOfTriple_inj]; simp

theorem mem_verticalAutSubgroup_iff {σ : F ≃ₐ[k] F} :
    σ ∈ h.verticalAutSubgroup hk ↔ ∃ (c : k) (hc : (abdonTorresPoly k n).eval c = 0),
      σ = h.autOfTriple hk (one_pow _) (b := 0) (c := c)
        (by rw [hc, zero_pow (by positivity : 2 ^ n + 1 ≠ 0)]) := by rfl

theorem mem_verticalAutSubgroup_iff_apply {σ : F ≃ₐ[k] F} :
    σ ∈ h.verticalAutSubgroup hk ↔
      ∃ c : k, (abdonTorresPoly k n).eval c = 0 ∧ σ x = x ∧ σ y = y + algebraMap k F c := by
  refine ⟨fun ⟨c, hc, hσ⟩ ↦ ?_, fun ⟨c, hc, hσx, hσy⟩ ↦
    ⟨c, hc, IntermediateField.algEquiv_ext_of_adjoin_eq_top h.adjoin_eq_top ?_⟩⟩
  · subst hσ; exact ⟨c, hc, by simp, by simp [zero_pow (Nat.two_pow_pos n).ne']⟩
  · rintro z (rfl | rfl) <;> simp [hσx, hσy, zero_pow (Nat.two_pow_pos n).ne']

theorem verticalAutSubgroup_le_translationAutSubgroup :
    h.verticalAutSubgroup hk ≤ h.translationAutSubgroup hk := by
  rintro _ ⟨c, hc, rfl⟩; exact ⟨0, c, by rw [hc, zero_pow (by positivity)], rfl⟩

/-- The subgroup of all explicit automorphisms $[a, b, c]$ with $a^{2^n + 1} = 1$ and
$h(c) = b^{2^n + 1}$. -/
noncomputable def explicitAutSubgroup : Subgroup (F ≃ₐ[k] F) where
  carrier := {σ | ∃ (a b c : k) (ha : a ^ (2 ^ n + 1) = 1)
    (hbc : (abdonTorresPoly k n).eval c = b ^ (2 ^ n + 1)), σ = h.autOfTriple hk ha hbc}
  mul_mem' := fun ⟨_, _, _, ha₂, hbc₂, h₂⟩ ⟨_, _, _, ha₁, hbc₁, h₁⟩ ↦
    h₂ ▸ h₁ ▸ ⟨_, _, _, _, _, h.autOfTriple_mul hk ha₁ hbc₁ ha₂ hbc₂⟩
  one_mem' := ⟨1, 0, 0, one_pow _, eval_abdonTorresPoly_zero_eq_zero_pow k n,
    (h.autOfTriple_one hk _ _).symm⟩
  inv_mem' := fun ⟨_, _, _, ha, hbc, hσ⟩ ↦ hσ ▸ ⟨_, _, _, _, _, h.autOfTriple_inv hk ha hbc⟩

theorem mem_explicitAutSubgroup_iff {σ : F ≃ₐ[k] F} :
    σ ∈ h.explicitAutSubgroup hk ↔ ∃ (a b c : k) (ha : a ^ (2 ^ n + 1) = 1)
      (hbc : (abdonTorresPoly k n).eval c = b ^ (2 ^ n + 1)), σ = h.autOfTriple hk ha hbc := by rfl

theorem autOfTriple_mem_explicitAutSubgroup {a b c : k} (ha : a ^ (2 ^ n + 1) = 1)
    (hbc : (abdonTorresPoly k n).eval c = b ^ (2 ^ n + 1)) :
    h.autOfTriple hk ha hbc ∈ h.explicitAutSubgroup hk := ⟨a, b, c, ha, hbc, rfl⟩

theorem cyclicAutSubgroup_le_explicitAutSubgroup :
    h.cyclicAutSubgroup hk ≤ h.explicitAutSubgroup hk := by
  rintro _ ⟨a, ha, rfl⟩; exact ⟨a, 0, 0, ha, eval_abdonTorresPoly_zero_eq_zero_pow k n, rfl⟩

theorem translationAutSubgroup_le_explicitAutSubgroup :
    h.translationAutSubgroup hk ≤ h.explicitAutSubgroup hk := by
  rintro _ ⟨b, c, hbc, rfl⟩; exact ⟨1, b, c, one_pow _, hbc, rfl⟩

theorem smul_inftyPlace_of_mem_explicitAutSubgroup {σ : F ≃ₐ[k] F}
    (hσ : σ ∈ h.explicitAutSubgroup hk) : σ • h.inftyPlace = h.inftyPlace := by
  obtain ⟨_, _, _, ha, hbc, rfl⟩ := hσ; exact h.autOfTriple_smul_inftyPlace hk ha hbc

/-- Sharp transitivity of $N$ on the affine rational places $P \ne P_\infty$: for any two degree-$1$
places $P_1, P_2 \ne P_\infty$, there is a unique $\sigma \in N$ sending $P_1$ to $P_2$. -/
theorem existsUnique_mem_translationAutSubgroup_smul_eq {P₁ P₂ : Place k F}
    (hP₁ : P₁.degree = 1) (hne₁ : P₁ ≠ h.inftyPlace)
    (hP₂ : P₂.degree = 1) (hne₂ : P₂ ≠ h.inftyPlace) :
    ∃! σ : h.translationAutSubgroup hk, (σ : F ≃ₐ[k] F) • P₁ = P₂ := by
  have := h.char_two
  set P₀ := h.affinePlace (a := 0) (b := 0) (eval_abdonTorresPoly_zero_eq_zero_pow k n)
  have horig {u v : k} (huv : (abdonTorresPoly k n).eval v = u ^ (2 ^ n + 1)) :
      ∃! σ : h.translationAutSubgroup hk, (σ : F ≃ₐ[k] F) • P₀ = h.affinePlace huv := by
    have hvu : (abdonTorresPoly k n).eval (v ^ (2 ^ n)) = u ^ (2 ^ n + 1) := by
      simpa using eval_abdonTorresPoly_autTripleInv hk (one_pow (2 ^ n + 1)) huv
    refine ⟨⟨h.autOfTriple hk (one_pow _) hvu, u, v ^ (2 ^ n), hvu, rfl⟩, ?_, ?_⟩
    · dsimp [P₀]; rw [h.autOfTriple_smul_affinePlace, h.affinePlace_inj]
      exact ⟨by simp, by simp [pow_two_pow_pow_two_pow hk v]⟩
    · rintro ⟨_, b, c, hbc, rfl⟩ hsmul; dsimp [P₀] at hsmul
      rw [h.autOfTriple_smul_affinePlace, h.affinePlace_inj] at hsmul
      obtain ⟨hb_eq, hc_eq⟩ := hsmul
      simp only [inv_one, one_mul, zero_add, mul_zero, zero_pow two_ne_zero] at hb_eq hc_eq
      have hc' : c = v ^ (2 ^ n) := by
        rw [← pow_two_pow_pow_two_pow hk c, congrArg (· ^ (2 ^ n)) hc_eq]
      subst hb_eq hc'; rfl
  obtain ⟨u₁, v₁, huv₁, rfl⟩ := (h.eq_inftyPlace_or_exists_affinePlace hk hP₁).resolve_left hne₁
  obtain ⟨u₂, v₂, huv₂, rfl⟩ := (h.eq_inftyPlace_or_exists_affinePlace hk hP₂).resolve_left hne₂
  obtain ⟨τ₁, hτ₁, -⟩ := horig huv₁; obtain ⟨τ₂, hτ₂, hτ₂_uniq⟩ := horig huv₂
  refine ⟨τ₂ * τ₁⁻¹, ?_, fun g hg ↦ eq_mul_inv_of_mul_eq (hτ₂_uniq (g * τ₁) ?_)⟩
  · change ((τ₂ : F ≃ₐ[k] F) * (τ₁ : F ≃ₐ[k] F)⁻¹) • h.affinePlace huv₁ = h.affinePlace huv₂
    rw [← hτ₁, mul_smul, inv_smul_smul, hτ₂]
  · dsimp only at hg ⊢; rw [Subgroup.coe_mul, mul_smul, hτ₁, hg]

/-- Transitivity of the translation subgroup $N$ on the set of affine rational places. -/
theorem exists_mem_translationAutSubgroup_smul_eq {P₁ P₂ : Place k F}
    (hP₁ : P₁.degree = 1) (hne₁ : P₁ ≠ h.inftyPlace)
    (hP₂ : P₂.degree = 1) (hne₂ : P₂ ≠ h.inftyPlace) :
    ∃ σ ∈ h.translationAutSubgroup hk, σ • P₁ = P₂ :=
  let ⟨⟨σ, hσ⟩, hsmul, _⟩ := h.existsUnique_mem_translationAutSubgroup_smul_eq hk hP₁ hne₁ hP₂ hne₂
  ⟨σ, hσ, hsmul⟩

private noncomputable def cyclicAutEquivUnitsKer :
    (powMonoidHom (2 ^ n + 1) : kˣ →* kˣ).ker ≃* h.cyclicAutSubgroup hk :=
  MulEquiv.ofBijective
    ({ toFun u := ⟨h.autOfTriple hk (pow_eq_one_of_mem_ker u)
         (eval_abdonTorresPoly_zero_eq_zero_pow k n), _, _, rfl⟩
       map_one' := Subtype.ext (h.autOfTriple_one hk _ _)
       map_mul' u₁ u₂ := Subtype.ext <| by
         change h.autOfTriple hk (pow_eq_one_of_mem_ker (u₁ * u₂)) _ = h.autOfTriple hk
           (pow_eq_one_of_mem_ker u₁) _ * h.autOfTriple hk (pow_eq_one_of_mem_ker u₂) _
         rw [h.autOfTriple_mul, h.autOfTriple_inj]
         exact ⟨mul_comm _ _, by simp, by simp [zero_pow (Nat.two_pow_pos n).ne']⟩ } :
      (powMonoidHom (2 ^ n + 1) : kˣ →* kˣ).ker →* h.cyclicAutSubgroup hk)
    ⟨fun _ _ heq ↦ Subtype.ext <| Units.ext <|
        ((h.autOfTriple_inj hk _ _ _ _).mp (congrArg Subtype.val heq)).1,
     fun ⟨_, a, ha, rfl⟩ ↦
        let u₀ : (powMonoidHom (2 ^ n + 1) : kˣ →* kˣ).ker := ⟨Units.mk0 a
          (ne_zero_of_pow_succ_eq_one ha), MonoidHom.mem_ker.mpr (Units.ext (by
            simpa [powMonoidHom] using ha))⟩
        ⟨u₀, Subtype.ext <| by
          change h.autOfTriple hk (pow_eq_one_of_mem_ker u₀) _ = h.autOfTriple hk ha _
          rw [h.autOfTriple_inj]; exact ⟨rfl, rfl, rfl⟩⟩⟩

/-- The scaling subgroup $C$ is cyclic. -/
theorem isCyclic_cyclicAutSubgroup : IsCyclic (h.cyclicAutSubgroup hk) :=
  isCyclic_of_surjective (cyclicAutEquivUnitsKer h hk) (cyclicAutEquivUnitsKer h hk).surjective

/-- The scaling subgroup $C$ has cardinality $2^n + 1$. -/
theorem natCard_cyclicAutSubgroup : Nat.card (h.cyclicAutSubgroup hk) = 2 ^ n + 1 := by
  classical
  let _ : Fintype k := Fintype.ofFinite k
  rw [← Nat.card_congr (cyclicAutEquivUnitsKer h hk).toEquiv]
  set U : Subgroup kˣ := (powMonoidHom (2 ^ n + 1) : kˣ →* kˣ).ker
  have hle : Nat.card U ≤ 2 ^ n + 1 := by
    let S : Finset k := (X ^ (2 ^ n + 1) - C 1 : k[X]).roots.toFinset
    have hpoly0 := (monic_X_pow_sub_C (1 : k) (by positivity : 2 ^ n + 1 ≠ 0)).ne_zero
    let emb : U → S := fun u ↦ ⟨((u : kˣ) : k), Multiset.mem_toFinset.mpr <| by
      rw [mem_roots hpoly0, IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero]
      exact pow_eq_one_of_mem_ker u⟩
    calc Nat.card U ≤ Nat.card S := Nat.card_le_card_of_injective emb fun _ _ heq ↦
          Subtype.ext (Units.ext (congrArg Subtype.val heq))
      _ = S.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      _ ≤ (X ^ (2 ^ n + 1) - C 1 : k[X]).natDegree := (Multiset.toFinset_card_le _).trans
          (card_roots' _)
      _ = 2 ^ n + 1 := natDegree_X_pow_sub_C (n := 2 ^ n + 1) (a := (1 : k))
  have hge : 2 ^ n + 1 ≤ Nat.card U := by
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := kˣ)
    have hord_g : orderOf g = (2 ^ n - 1) * (2 ^ n + 1) := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units,
        ← Nat.card_eq_fintype_card, hk]; have := Nat.two_pow_pos n
      zify [show 1 ≤ 2 ^ n by omega, show 1 ≤ (2 ^ n) ^ 2 by nlinarith]; ring
    set u₀ : U := ⟨g ^ (2 ^ n - 1), by
      change powMonoidHom (2 ^ n + 1) (g ^ (2 ^ n - 1)) = 1
      rw [powMonoidHom_apply, ← pow_mul, ← hord_g, pow_orderOf_eq_one]⟩
    have hord_u₀ : orderOf u₀ = 2 ^ n + 1 := by
      rw [← Subgroup.orderOf_coe u₀, orderOf_pow, hord_g, Nat.gcd_mul_right_left]
      exact Nat.mul_div_right _ (Nat.sub_pos_of_lt
        (Nat.one_lt_two_pow (Nat.one_pos.trans_le h.one_le).ne'))
    exact hord_u₀ ▸ Nat.le_of_dvd Nat.card_pos (orderOf_dvd_natCard u₀)
  omega

/-- The translation subgroup $N$ has cardinality $(2^n)^3 / 2$. -/
theorem natCard_translationAutSubgroup :
    Nat.card (h.translationAutSubgroup hk) = (2 ^ n) ^ 3 / 2 := by
  classical
  let _ : Fintype k := Fintype.ofFinite k; have := h.char_two
  set S : Finset (k × k) := Finset.univ.filter fun p ↦
    (abdonTorresPoly k n).eval p.2 = p.1 ^ (2 ^ n + 1)
  let f : S → h.translationAutSubgroup hk := fun u ↦ ⟨h.autOfTriple hk (one_pow _)
    (Finset.mem_filter.mp u.2).2, u.1.1, u.1.2, (Finset.mem_filter.mp u.2).2, rfl⟩
  have hf : Function.Bijective f := ⟨fun _ _ heq ↦ Subtype.ext (Prod.ext
      ((h.autOfTriple_inj hk _ _ _ _).mp (congrArg Subtype.val heq)).2.1
      ((h.autOfTriple_inj hk _ _ _ _).mp (congrArg Subtype.val heq)).2.2),
    fun ⟨_, b, c, hbc, rfl⟩ ↦ ⟨⟨(b, c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbc⟩⟩, rfl⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card, Fintype.card_coe,
    show S = Finset.univ.biUnion fun b : k ↦
      (abdonTorresFiber k n (b ^ (2 ^ n + 1))).image fun c ↦ (b, c) by ext ⟨b, c⟩; simp [S],
    Finset.card_biUnion fun b₁ _ b₂ _ hne ↦ Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
      obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp hp₁; obtain ⟨_, -, heq⟩ := Finset.mem_image.mp hp₂
      exact hne (Prod.mk.inj heq).1.symm]
  have hterm (b : k) :
      ((abdonTorresFiber k n (b ^ (2 ^ n + 1))).image fun c ↦ (b, c)).card = 2 ^ (n - 1) := by
    rw [Finset.card_image_of_injective _ fun _ _ hpair ↦ (Prod.mk.inj hpair).2,
      card_abdonTorresFiber_pow h.one_le hk b]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card, hk, smul_eq_mul]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h.one_le
  rw [Nat.add_sub_cancel, show (2 ^ (m + 1)) ^ 2 * 2 ^ m = 4 * (2 ^ m) ^ 3 by ring,
    show (2 ^ (m + 1)) ^ 3 = 8 * (2 ^ m) ^ 3 by ring]; omega

/-- The translation subgroup $N$ is a $2$-group. -/
theorem isPGroup_translationAutSubgroup : IsPGroup 2 (h.translationAutSubgroup hk) := by
  refine IsPGroup.of_card (n := 3 * n - 1) ?_; rw [h.natCard_translationAutSubgroup hk]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h.one_le
  rw [show (2 ^ (m + 1)) ^ 3 = 2 * 2 ^ (3 * m + 2) by
      rw [← pow_mul, show (m + 1) * 3 = 1 + (3 * m + 2) by omega, pow_add, pow_one],
    show 3 * (m + 1) - 1 = 3 * m + 2 by omega]; omega

/-- Every element of the vertical subgroup $N_0$ has order dividing $2$. -/
theorem sq_eq_one_of_mem_verticalAutSubgroup {σ : F ≃ₐ[k] F}
    (hσ : σ ∈ h.verticalAutSubgroup hk) : σ ^ 2 = 1 := by
  have := h.char_two; obtain ⟨c, hc, rfl⟩ := hσ; rw [sq, h.autOfTriple_mul]
  refine (h.autOfTriple_one hk (one_pow _) (eval_abdonTorresPoly_zero_eq_zero_pow k n)).symm ▸ ?_
  rw [h.autOfTriple_inj]; simp [zero_pow (Nat.two_pow_pos n).ne', CharTwo.add_self_eq_zero]

/-- The vertical subgroup $N_0$ is abelian. -/
theorem mul_comm_of_mem_verticalAutSubgroup {σ τ : F ≃ₐ[k] F}
    (hσ : σ ∈ h.verticalAutSubgroup hk) (hτ : τ ∈ h.verticalAutSubgroup hk) : σ * τ = τ * σ := by
  obtain ⟨c₁, hc₁, rfl⟩ := hσ; obtain ⟨c₂, hc₂, rfl⟩ := hτ
  rw [h.autOfTriple_mul, h.autOfTriple_mul, h.autOfTriple_inj]
  simp [zero_pow (Nat.two_pow_pos n).ne', add_comm]

/-- The vertical subgroup $N_0$ has cardinality $2^{n - 1}$. -/
theorem natCard_verticalAutSubgroup : Nat.card (h.verticalAutSubgroup hk) = 2 ^ (n - 1) := by
  classical
  have := h.char_two
  let f : abdonTorresZeroSet k n → h.verticalAutSubgroup hk := fun c ↦ ⟨h.autOfTriple hk
    (one_pow _) (b := 0) (c := c.1)
    (by rw [mem_abdonTorresZeroSet.mp c.2, zero_pow (by positivity)]),
    c.1, mem_abdonTorresZeroSet.mp c.2, rfl⟩
  have hf : Function.Bijective f :=
    ⟨fun _ _ heq ↦ Subtype.ext (((h.autOfTriple_inj hk _ _ _ _).mp (congrArg Subtype.val heq)).2.2),
      fun ⟨_, c, hc, rfl⟩ ↦ ⟨⟨c, mem_abdonTorresZeroSet.mpr hc⟩, rfl⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card, Fintype.card_coe,
    card_abdonTorresZeroSet h.one_le hk]

/-- The vertical subgroup $N_0$ coincides with the fixing subgroup of $k(x)$ in
$\mathrm{Aut}(F / k)$. -/
theorem verticalAutSubgroup_eq_fixingSubgroup :
    h.verticalAutSubgroup hk = k⟮x⟯.fixingSubgroup := by
  have := h.char_two; have := h.charP_top; ext σ
  rw [IntermediateField.mem_fixingSubgroup_iff, h.mem_verticalAutSubgroup_iff_apply]
  refine ⟨fun ⟨_, _, hσx, _⟩ ↦ ?_, fun hfix ↦ ?_⟩
  · let L : IntermediateField k F :=
      { carrier := {z | σ z = z}
        mul_mem' := fun ha hb ↦ by dsimp at *; rw [map_mul, ha, hb]
        add_mem' := fun ha hb ↦ by dsimp at *; rw [map_add, ha, hb]
        algebraMap_mem' := σ.commutes, inv_mem' := fun _ ha ↦ by dsimp at *; rw [map_inv₀, ha] }
    exact fun z hz ↦ (IntermediateField.adjoin_simple_le_iff.mpr hσx : k⟮x⟯ ≤ L) hz
  · have hσx : σ x = x := hfix x (IntermediateField.mem_adjoin_simple_self k x)
    have heval_diff : (abdonTorresPoly F n).eval (σ y - y) = 0 := by
      rw [eval_abdonTorresPoly_sub, show (abdonTorresPoly F n).eval (σ y) =
        σ ((abdonTorresPoly F n).eval y) by simp [eval_abdonTorresPoly],
        h.eval_equation, map_pow, hσx, sub_self]
    have hfac := congrArg (Polynomial.map (algebraMap k F)) (abdonTorresPoly_sub_C_eq_prod h.one_le
      hk (e := 0) (by rw [zero_pow (by positivity), add_zero]))
    simp only [Polynomial.map_sub, map_abdonTorresPoly, Polynomial.map_C, map_zero, sub_zero,
      Polynomial.map_prod, Polynomial.map_X, ← abdonTorresZeroSet_def] at hfac
    rw [hfac, eval_prod] at heval_diff
    obtain ⟨c, hc_mem, hc_eq⟩ := Finset.prod_eq_zero_iff.mp heval_diff
    simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hc_eq
    exact ⟨c, mem_abdonTorresZeroSet.mp hc_mem, hσx, by rw [eq_add_of_sub_eq hc_eq, add_comm]⟩

/-- Multiplication isomorphism $\mathrm{Gal}(F / k(x)) \simeq N_0$. -/
noncomputable def galAdjoinXEquivVerticalAutSubgroup :
    (F ≃ₐ[k⟮x⟯] F) ≃* h.verticalAutSubgroup hk :=
  k⟮x⟯.fixingSubgroupEquiv.symm.trans
    (MulEquiv.subgroupCongr (h.verticalAutSubgroup_eq_fixingSubgroup hk).symm)

@[simp] theorem coe_galAdjoinXEquivVerticalAutSubgroup_apply (τ : F ≃ₐ[k⟮x⟯] F) :
    ((h.galAdjoinXEquivVerticalAutSubgroup hk τ : h.verticalAutSubgroup hk) : F ≃ₐ[k] F) =
      τ.restrictScalars k := by rfl

/-- Over $\mathbb{F}_{(2^n)^2}$, the extension $F / k(x)$ is Galois. -/
theorem isGalois_adjoin_x : IsGalois k⟮x⟯ F := by
  let _ := h.finiteDimensional_adjoin_x; refine IsGalois.of_card_aut_eq_finrank k⟮x⟯ F ?_
  rw [Nat.card_congr (h.galAdjoinXEquivVerticalAutSubgroup hk).toEquiv,
    h.natCard_verticalAutSubgroup hk, h.finrank_adjoin_x]

/-- Over $\mathbb{F}_{(2^n)^2}$, the Galois group $\mathrm{Gal}(F / k(x))$ is abelian. -/
theorem isMulCommutative_gal_adjoin_x : IsMulCommutative (F ≃ₐ[k⟮x⟯] F) :=
  ⟨⟨fun σ τ ↦ (h.galAdjoinXEquivVerticalAutSubgroup hk).injective <| Subtype.ext <| by
    rw [map_mul, map_mul, Subgroup.coe_mul, Subgroup.coe_mul]
    exact h.mul_comm_of_mem_verticalAutSubgroup hk (h.galAdjoinXEquivVerticalAutSubgroup hk σ).2
      (h.galAdjoinXEquivVerticalAutSubgroup hk τ).2⟩⟩

private theorem autOfTriple_mem_translationAutSubgroup_of_eq_one {a b c : k}
    (ha : a ^ (2 ^ n + 1) = 1) (hbc : (abdonTorresPoly k n).eval c = b ^ (2 ^ n + 1))
    (ha1 : a = 1) : h.autOfTriple hk ha hbc ∈ h.translationAutSubgroup hk := by
  subst ha1; exact ⟨b, c, hbc, rfl⟩

/-- The translation subgroup $N$ is normalized by every explicit automorphism $[a, b, c]$. -/
theorem explicitAutSubgroup_le_normalizer_translationAutSubgroup :
    h.explicitAutSubgroup hk ≤
      Subgroup.normalizer (h.translationAutSubgroup hk : Set (F ≃ₐ[k] F)) := by
  rintro _ ⟨a, b, c, ha, hbc, rfl⟩; rw [Subgroup.mem_normalizer_iff]; intro τ
  have hconj {a₀ b₀ c₀ u v : k} (ha₀ : a₀ ^ (2 ^ n + 1) = 1)
      (hbc₀ : (abdonTorresPoly k n).eval c₀ = b₀ ^ (2 ^ n + 1))
      (huv : (abdonTorresPoly k n).eval v = u ^ (2 ^ n + 1)) :
      h.autOfTriple hk ha₀ hbc₀ * h.autOfTriple hk (one_pow _) huv *
        (h.autOfTriple hk ha₀ hbc₀)⁻¹ ∈ h.translationAutSubgroup hk := by
    rw [h.autOfTriple_inv hk ha₀ hbc₀, h.autOfTriple_mul, h.autOfTriple_mul]
    exact autOfTriple_mem_translationAutSubgroup_of_eq_one h hk _ _
      (by rw [one_mul, inv_mul_cancel₀ (ne_zero_of_pow_succ_eq_one ha₀)])
  refine ⟨fun ⟨u, v, huv, hτ⟩ ↦ hτ ▸ hconj ha hbc huv, fun ⟨u, v, huv, hτ⟩ ↦ ?_⟩
  have hinv := hconj (autTripleInv_fst_pow ha)
    (@eval_abdonTorresPoly_autTripleInv k _ _ h.char_two n hk _ _ _ ha hbc) huv
  rw [← h.autOfTriple_inv hk ha hbc, inv_inv, ← hτ] at hinv; simpa [mul_assoc] using hinv

/-- Normality of $N$ inside `explicitAutSubgroup`. -/
theorem normal_translationAutSubgroup_subgroupOf :
    ((h.translationAutSubgroup hk).subgroupOf (h.explicitAutSubgroup hk)).Normal :=
  ⟨fun ⟨n₀, _⟩ hnh ⟨_, hg⟩ ↦ (Subgroup.mem_normalizer_iff.mp
    (h.explicitAutSubgroup_le_normalizer_translationAutSubgroup hk hg) n₀).mp hnh⟩

/-- The conjugation action homomorphism $C \to \mathrm{MulAut}(N)$. -/
noncomputable def cyclicActOnTranslationHom :
    h.cyclicAutSubgroup hk →* MulAut (h.translationAutSubgroup hk) :=
  (h.translationAutSubgroup hk).normalizerMonoidHom.comp
    (Subgroup.inclusion ((h.cyclicAutSubgroup_le_explicitAutSubgroup hk).trans
      (h.explicitAutSubgroup_le_normalizer_translationAutSubgroup hk)))

@[simp] theorem coe_cyclicActOnTranslationHom_apply
    (g : h.cyclicAutSubgroup hk) (u : h.translationAutSubgroup hk) :
    ((h.cyclicActOnTranslationHom hk g u : h.translationAutSubgroup hk) : F ≃ₐ[k] F) =
      (g : F ≃ₐ[k] F) * (u : F ≃ₐ[k] F) * (g : F ≃ₐ[k] F)⁻¹ := by rfl

/-- Explicit semidirect product decomposition $N \rtimes C \simeq \mathrm{explicitAutSubgroup}$. -/
noncomputable def semidirectProductEquivExplicitAutSubgroup :
    (h.translationAutSubgroup hk ⋊[h.cyclicActOnTranslationHom hk] h.cyclicAutSubgroup hk) ≃*
      h.explicitAutSubgroup hk :=
  MulEquiv.ofBijective
    ({ toFun p := ⟨(p.left : F ≃ₐ[k] F) * (p.right : F ≃ₐ[k] F),
        mul_mem (h.translationAutSubgroup_le_explicitAutSubgroup hk p.left.2)
          (h.cyclicAutSubgroup_le_explicitAutSubgroup hk p.right.2)⟩
       map_one' := Subtype.ext (by simp)
       map_mul' p₁ p₂ := Subtype.ext (by
        simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, Subgroup.coe_mul,
          coe_cyclicActOnTranslationHom_apply]; group) } :
      (h.translationAutSubgroup hk ⋊[h.cyclicActOnTranslationHom hk] h.cyclicAutSubgroup hk) →*
        h.explicitAutSubgroup hk)
    ⟨fun ⟨n₁, c₁⟩ ⟨n₂, c₂⟩ heq ↦ by
      have hmul : (n₁ : F ≃ₐ[k] F) * (c₁ : F ≃ₐ[k] F) = (n₂ : F ≃ₐ[k] F) * (c₂ : F ≃ₐ[k] F) :=
        congrArg Subtype.val heq
      have heq_nc : ((n₂⁻¹ * n₁ : h.translationAutSubgroup hk) : F ≃ₐ[k] F) =
          ((c₂ * c₁⁻¹ : h.cyclicAutSubgroup hk) : F ≃ₐ[k] F) := by
        simp only [Subgroup.coe_mul, Subgroup.coe_inv]
        calc (n₂ : F ≃ₐ[k] F)⁻¹ * (n₁ : F ≃ₐ[k] F) =
            (n₂ : F ≃ₐ[k] F)⁻¹ * ((n₁ : F ≃ₐ[k] F) * (c₁ : F ≃ₐ[k] F)) * (c₁ : F ≃ₐ[k] F)⁻¹ := by
              group
          _ = (c₂ : F ≃ₐ[k] F) * (c₁ : F ≃ₐ[k] F)⁻¹ := by rw [hmul]; group
      obtain ⟨_, _, _, hn_eq⟩ := (n₂⁻¹ * n₁).2; obtain ⟨_, _, hc_eq⟩ := (c₂ * c₁⁻¹).2
      rw [hn_eq, hc_eq, h.autOfTriple_inj] at heq_nc; obtain ⟨rfl, rfl, rfl⟩ := heq_nc
      have hc1 : c₂ * c₁⁻¹ = 1 := Subtype.ext (hc_eq.trans (h.autOfTriple_one hk _ _))
      have hn1 : n₂⁻¹ * n₁ = 1 := Subtype.ext (hn_eq.trans (h.autOfTriple_one hk _ _))
      obtain rfl : n₁ = n₂ := inv_mul_eq_one.mp hn1 ▸ rfl
      obtain rfl : c₁ = c₂ := (mul_inv_eq_one.mp hc1).symm; rfl,
     fun ⟨_, a, b, c, ha, hbc, rfl⟩ ↦ by
      have := h.char_two
      have habc : (abdonTorresPoly k n).eval c = (a⁻¹ * b) ^ (2 ^ n + 1) := by
        rw [mul_pow, autTripleInv_fst_pow ha, one_mul, hbc]
      refine ⟨⟨⟨h.autOfTriple hk (one_pow _) habc, a⁻¹ * b, c, habc, rfl⟩,
        ⟨h.autOfTriple hk ha (eval_abdonTorresPoly_zero_eq_zero_pow k n), a, ha, rfl⟩⟩,
        Subtype.ext ?_⟩
      change h.autOfTriple hk (one_pow _) habc * h.autOfTriple hk ha _ = h.autOfTriple hk ha hbc
      rw [h.autOfTriple_mul, h.autOfTriple_inj]
      refine ⟨mul_one a, ?_, by simp [zero_pow (Nat.two_pow_pos n).ne']⟩
      rw [← mul_assoc, mul_inv_cancel₀ (ne_zero_of_pow_succ_eq_one ha), one_mul, add_zero]⟩

/-- The group of explicit automorphisms has cardinality $(2^n + 1)(2^n)^3 / 2$. -/
theorem natCard_explicitAutSubgroup :
    Nat.card (h.explicitAutSubgroup hk) = (2 ^ n + 1) * (2 ^ n) ^ 3 / 2 := by
  rw [← Nat.card_congr (h.semidirectProductEquivExplicitAutSubgroup hk).toEquiv,
    SemidirectProduct.card, h.natCard_translationAutSubgroup hk, h.natCard_cyclicAutSubgroup hk,
    mul_comm]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h.one_le
  rw [show (2 ^ (m + 1)) ^ 3 = 2 * (4 * (2 ^ m) ^ 3) by ring, Nat.mul_div_cancel_left _ two_pos,
    show (2 ^ (m + 1) + 1) * (2 * (4 * (2 ^ m) ^ 3)) =
      ((2 ^ (m + 1) + 1) * (4 * (2 ^ m) ^ 3)) * 2 by ring, Nat.mul_div_cancel _ two_pos]

/-- Large-automorphism inequality $8 g(F)^2 < |\mathrm{explicitAutSubgroup}|$. -/
theorem eight_mul_genus_sq_lt_natCard_explicitAutSubgroup :
    8 * genus k F ^ 2 < Nat.card (h.explicitAutSubgroup hk) := by
  rw [h.natCard_explicitAutSubgroup hk]; have hg := h.four_mul_genus_eq
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h.two_le
  set t : ℕ := 2 ^ m; have ht_pos : 0 < t := Nat.two_pow_pos m
  have h2n : 2 ^ (m + 2) = 4 * t := by dsimp only [t]; ring
  rw [h2n] at hg ⊢; rw [show 4 * t - 2 = 2 * (2 * t - 1) by omega] at hg
  have hgen : genus k F = 2 * t * (2 * t - 1) := by nlinarith
  rw [hgen, show (4 * t + 1) * (4 * t) ^ 3 = (32 * t ^ 3 * (4 * t + 1)) * 2 by ring,
    Nat.mul_div_cancel _ two_pos]; zify [show 1 ≤ 2 * t by omega]; nlinarith [sq_nonneg (t : ℤ)]

/-! ### 3. Non-Abelian Exponent-4 Structure of `N` (Counterexample to Elementary-2 Claim) -/

/-- Squaring formula in $N$: $[1, b, c]^2 = [1, 0, (b^{2^n + 1})^2 + b^{2^n + 1}]$. -/
theorem autOfTriple_sq_translation {b c : k}
    (hbc : (abdonTorresPoly k n).eval c = b ^ (2 ^ n + 1)) :
    (h.autOfTriple hk (one_pow _) hbc) ^ 2 =
      h.autOfTriple hk (one_pow _) (b := 0) (c := (b ^ (2 ^ n + 1)) ^ 2 + b ^ (2 ^ n + 1)) (by
        have := h.char_two; rw [eval_abdonTorresPoly_sq_add_self h.one_le,
          pow_succ_two_pow_pow_add_self hk b, zero_pow (by positivity)]) := by
  have := h.char_two; rw [sq, h.autOfTriple_mul, h.autOfTriple_inj]
  refine ⟨one_mul 1, by rw [one_mul, CharTwo.add_self_eq_zero], ?_⟩
  rw [one_mul, ← pow_succ', add_assoc _ c c, CharTwo.add_self_eq_zero, add_zero]

/-- Every element of $N$ has order dividing $4$. -/
theorem pow_four_eq_one_of_mem_translationAutSubgroup {σ : F ≃ₐ[k] F}
    (hσ : σ ∈ h.translationAutSubgroup hk) : σ ^ 4 = 1 := by
  have := h.char_two; obtain ⟨b, c, hbc, rfl⟩ := hσ; rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]
  exact h.sq_eq_one_of_mem_verticalAutSubgroup hk ⟨(b ^ (2 ^ n + 1)) ^ 2 + b ^ (2 ^ n + 1),
    by rw [eval_abdonTorresPoly_sq_add_self h.one_le, pow_succ_two_pow_pow_add_self hk b],
    h.autOfTriple_sq_translation hk hbc⟩

/-- For every $n \ge 2$ over $\mathbb{F}_{(2^n)^2}$, the translation subgroup $N$ contains an
element of exact order $4$ ($\sigma^2 \ne 1$ and $\sigma^4 = 1$), refuting the claim that $N$ has
exponent $2$. -/
theorem exists_mem_translationAutSubgroup_sq_ne_one :
    ∃ σ ∈ h.translationAutSubgroup hk, σ ^ 2 ≠ 1 ∧ σ ^ 4 = 1 := by
  classical
  let _ : Fintype k := Fintype.ofFinite k; have := h.char_two
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := kˣ)
  have hq4 : 4 ≤ 2 ^ n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h.two_le
    simpa [pow_add] using Nat.mul_le_mul_left 4 (Nat.two_pow_pos m)
  have hord_g : orderOf g = (2 ^ n) ^ 2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units,
      ← Nat.card_eq_fintype_card, hk]
  set b : k := (g : k); set e : k := b ^ (2 ^ n + 1)
  have he1 : e ≠ 1 := fun he_one ↦ by
    have hg_pow : g ^ (2 ^ n + 1) = 1 := Units.ext
      (by simpa only [Units.val_pow_eq_pow_val, Units.val_one, e, b] using he_one)
    have hle := Nat.le_of_dvd (by positivity) (orderOf_dvd_of_pow_eq_one hg_pow)
    rw [hord_g] at hle; have : 2 ^ n + 2 < (2 ^ n) ^ 2 := by set q := 2 ^ n; nlinarith
    omega
  have he_sq_add : e ^ 2 + e ≠ 0 := by
    rw [show e ^ 2 + e = e * (e + 1) by ring]
    exact mul_ne_zero (pow_ne_zero _ g.ne_zero) fun h0 ↦ he1 (CharTwo.add_eq_zero.mp h0)
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (by rw [card_abdonTorresFiber_pow h.one_le hk b]; positivity)
  have hbc := mem_abdonTorresFiber.mp hc
  have hσ_mem : h.autOfTriple hk (one_pow _) hbc ∈ h.translationAutSubgroup hk := ⟨b, c, hbc, rfl⟩
  refine ⟨_, hσ_mem, fun hsq1 ↦ he_sq_add ?_,
    h.pow_four_eq_one_of_mem_translationAutSubgroup hk hσ_mem⟩
  rw [h.autOfTriple_sq_translation hk hbc,
    ← h.autOfTriple_one hk (one_pow _) (eval_abdonTorresPoly_zero_eq_zero_pow k n),
    h.autOfTriple_inj] at hsq1; exact hsq1.2.2

/-- For every $n \ge 2$ over $\mathbb{F}_{(2^n)^2}$, the translation subgroup $N$ is non-abelian. -/
theorem exists_mem_translationAutSubgroup_mul_ne_mul :
    ∃ σ ∈ h.translationAutSubgroup hk, ∃ τ ∈ h.translationAutSubgroup hk, σ * τ ≠ τ * σ := by
  classical
  let _ : Fintype k := Fintype.ofFinite k; have := h.char_two; set q := 2 ^ n
  have hq4 : 4 ≤ q := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h.two_le
    simpa [q, pow_add] using Nat.mul_le_mul_left 4 (Nat.two_pow_pos m)
  set P : k[X] := X ^ (2 * q) + (X ^ q + X ^ 2 + X)
  have hdeg_tail : ((X ^ q + X ^ 2 + X : k[X])).degree < ((2 * q : ℕ) : WithBot ℕ) :=
    (degree_add_le _ _).trans_lt (max_lt ((degree_add_le _ _).trans_lt (max_lt
      ((degree_X_pow_le _).trans_lt (by norm_cast; omega))
      ((degree_X_pow_le _).trans_lt (by norm_cast; omega))))
      (degree_X_le.trans_lt (by norm_cast; omega)))
  have hP_monic : P.Monic := monic_X_pow_add hdeg_tail
  have hlt_card : P.roots.toFinset.card < (Finset.univ : Finset k).card := by
    calc P.roots.toFinset.card ≤ P.natDegree := (Multiset.toFinset_card_le _).trans (card_roots' P)
      _ = 2 * q := by
        dsimp [P]; rw [natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
      _ < q ^ 2 := by nlinarith
      _ = (Finset.univ : Finset k).card := by rw [Finset.card_univ, Fintype.card_eq_nat_card, hk]
  obtain ⟨b, -, hb_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_card
  have hb_eval : b ^ (2 * q) + (b ^ q + b ^ 2 + b) ≠ 0 := fun h0 ↦
    hb_not (Multiset.mem_toFinset.mpr
      ((mem_roots hP_monic.ne_zero).mpr (by simpa [P, IsRoot.def] using h0)))
  have hfib (u : k) : (abdonTorresFiber k n (u ^ (2 ^ n + 1))).Nonempty :=
    Finset.card_pos.mp (by rw [card_abdonTorresFiber_pow h.one_le hk u]; positivity)
  obtain ⟨c₁, hc₁⟩ := hfib 1; obtain ⟨c₂, hc₂⟩ := hfib b
  have hbc₁ := mem_abdonTorresFiber.mp hc₁; have hbc₂ := mem_abdonTorresFiber.mp hc₂
  refine ⟨h.autOfTriple hk (one_pow _) hbc₂, ⟨b, c₂, hbc₂, rfl⟩,
    h.autOfTriple hk (one_pow _) hbc₁, ⟨1, c₁, hbc₁, rfl⟩, fun hcomm ↦ hb_eval ?_⟩
  rw [h.autOfTriple_mul, h.autOfTriple_mul, h.autOfTriple_inj] at hcomm
  have h3 := hcomm.2.2; simp only [one_mul, one_pow, mul_one] at h3
  rw [show (b ^ (2 ^ n)) ^ 2 = b ^ (2 * q) by dsimp [q]; rw [← pow_mul, mul_comm]] at h3
  have hsub : (b ^ (2 * q) + b ^ q + c₂ + c₁) + (b ^ 2 + b + c₁ + c₂) = 0 := by
    rw [← CharTwo.sub_eq_add]; exact sub_eq_zero.mpr h3.symm
  rwa [show (b ^ (2 * q) + b ^ q + c₂ + c₁) + (b ^ 2 + b + c₁ + c₂) =
      (b ^ (2 * q) + (b ^ q + b ^ 2 + b)) + (c₁ + c₁) + (c₂ + c₂) by ring,
    CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero, add_zero] at hsub

end ExplicitAut
end IsAbdonTorresCoordinates

/-- Concrete ground-field counterexample over $\mathbb{F}_{16}$ (`GaloisField 2 4`, $n = 2$,
$q = 4$): there exists an Abdón–Torres function field over $\mathbb{F}_{16}$ whose translation
subgroup $N$ contains elements $\sigma, \tau$ with $\sigma^2 \ne 1$, $\sigma^4 = 1$, and
$\sigma \tau \ne \tau \sigma$. -/
theorem exists_galoisField_two_four_translationAutSubgroup_counterexample :
    ∃ (F : Type) (_ : Field F) (_ : Algebra (GaloisField 2 4) F) (x y : F)
      (h : IsAbdonTorresCoordinates (GaloisField 2 4) 2 x y)
      (hk : Nat.card (GaloisField 2 4) = (2 ^ 2) ^ 2) (σ τ : F ≃ₐ[GaloisField 2 4] F),
      σ ∈ h.translationAutSubgroup hk ∧ τ ∈ h.translationAutSubgroup hk ∧
        σ ^ 2 ≠ 1 ∧ σ ^ 4 = 1 ∧ σ * τ ≠ τ * σ := by
  have hk : Nat.card (GaloisField 2 4) = (2 ^ 2) ^ 2 := by
    rw [GaloisField.card 2 4 (by omega)]; norm_num
  obtain ⟨F, hF, halg, x, y, h⟩ := exists_isAbdonTorresCoordinates (GaloisField 2 4) (le_refl 2)
  let _ := hF; let _ := halg
  obtain ⟨σ, hσ, hσ2, hσ4⟩ := h.exists_mem_translationAutSubgroup_sq_ne_one hk
  obtain ⟨σ', hσ', τ', hτ', hne⟩ := h.exists_mem_translationAutSubgroup_mul_ne_mul hk
  by_cases hcomm : σ * τ' = τ' * σ
  · by_cases hcomm2 : σ * σ' = σ' * σ
    · by_cases hσ'2 : σ' ^ 2 = 1
      · refine ⟨F, hF, halg, x, y, h, hk, σ * σ', τ', mul_mem hσ hσ', hτ', ?_,
          h.pow_four_eq_one_of_mem_translationAutSubgroup hk (mul_mem hσ hσ'), fun hc ↦ hne ?_⟩
        · have hsq_mul : (σ * σ') ^ 2 = σ ^ 2 * σ' ^ 2 := by
            rw [sq, sq, sq, mul_assoc σ σ', ← mul_assoc σ' σ, ← hcomm2]; simp [mul_assoc]
          rwa [hsq_mul, hσ'2, mul_one]
        · exact mul_left_cancel (a := σ) <| by
            rw [← mul_assoc, hc, ← mul_assoc, ← hcomm, mul_assoc]
      · exact ⟨F, hF, halg, x, y, h, hk, σ', τ', hσ', hτ', hσ'2,
          h.pow_four_eq_one_of_mem_translationAutSubgroup hk hσ', hne⟩
    · exact ⟨F, hF, halg, x, y, h, hk, σ, σ', hσ, hσ', hσ2, hσ4, hcomm2⟩
  · exact ⟨F, hF, halg, x, y, h, hk, σ, τ', hσ, hτ', hσ2, hσ4, hcomm⟩

/-! ### 4. Uniformizer Valuation Jump and Rational-Place Ramification Criterion -/

private theorem ord_algebraMap_mul {k F : Type*} [Field k] [Field F] [Algebra k F]
    (P : Place k F) {r : k} (hr : r ≠ 0) {w : F} (hw : w ≠ 0) :
    P.ord (algebraMap k F r * w) = P.ord w := by
  rw [P.ord_mul ((_root_.map_ne_zero _).mpr hr) hw,
    P.ord_eq_zero_of_isAlgebraic (isAlgebraic_algebraMap r), zero_add]

private theorem algebraMap_mul_mem_filtration {k F : Type*} [Field k] [Field F] [Algebra k F]
    (P : Place k F) (r : k) {a : ℤ} {w : F} (hw : w ∈ P.filtration a) :
    algebraMap k F r * w ∈ P.filtration a :=
  Algebra.smul_def r w ▸ Submodule.smul_mem _ r hw

private theorem ord_add_of_mem_filtration_succ {k F : Type*} [Field k] [Field F] [Algebra k F]
    (P : Place k F) {u v : F} {d : ℤ} (hu0 : u ≠ 0) (hu : P.ord u = d)
    (hv : v ∈ P.filtration (d + 1)) : u + v ≠ 0 ∧ P.ord (u + v) = d := by
  rcases eq_or_ne v 0 with rfl | hv0
  · exact ⟨by simpa using hu0, by simpa using hu⟩
  · have hlt : d < P.ord v := by have := (P.mem_filtration_iff_le_ord hv0).mp hv; omega
    have hsum0 : u + v ≠ 0 := fun h0 ↦ by
      have := congrArg P.ord (eq_neg_of_add_eq_zero_left h0); rw [P.ord_neg, hu] at this; omega
    rw [P.ord_add_eq_min_of_ord_ne hu0 hv0 (hu ▸ hlt.ne), hu, min_eq_left hlt.le]
    exact ⟨hsum0, rfl⟩

section RationalRamification

variable {k : Type*} (E : Type*) {F : Type*} [Field k] [Field E] [Field F]
  [Algebra k E] [Algebra k F] [Algebra E F] [IsScalarTower k E F]

/-- Uniformizer criterion for higher ramification groups at a rational place: for $\deg(P) = 1$
and $\mathrm{ord}_P(t) = 1$, $g \in G_i(P)$ if and only if $g(t) - t \in \mathfrak{m}_P^{i + 1}$. -/
theorem mem_ramificationGroup_iff_sub_mem_filtration_of_degree_eq_one
    {P : Place k F} (hP : P.degree = 1) {t : F} (ht : P.ord t = 1)
    {g : P.integers.decompositionSubgroup E} {i : ℕ} :
    g ∈ Place.ramificationGroup E P i ↔ (g : F ≃ₐ[E] F) t - t ∈ P.filtration (i + 1) := by
  refine ⟨fun hg ↦ (Place.mem_ramificationGroup_iff E P).mp hg t
    (P.mem_integers_iff_ord_nonneg.mpr (by omega)), fun hgt ↦ ?_⟩
  rw [Place.mem_ramificationGroup_iff]
  suffices ∀ j ≤ i, ∀ z ∈ P.integers, (g : F ≃ₐ[E] F) z - z ∈ P.filtration (j + 1) from
    this i le_rfl
  intro j; induction j with
  | zero =>
      intro _ z hz
      have hsmul : (g : F ≃ₐ[E] F) • P = P :=
        MulAction.mem_stabilizer_iff.mp (by rw [P.stabilizer_eq_decompositionSubgroup]; exact g.2)
      simpa using P.mem_filtration_one_iff.mpr
        (Place.valuation_apply_sub_lt_one_of_smul_eq_of_degree_eq_one (g : F ≃ₐ[E] F) P hsmul hP hz)
  | succ j ih =>
      intro hj z hz; have ht0 : t ≠ 0 := by rintro rfl; simp at ht
      set c₀ : k := P.evalAtRational hP ⟨z, hz⟩
      have hfix : (g : F ≃ₐ[E] F) (algebraMap k F c₀) = algebraMap k F c₀ := by
        rw [IsScalarTower.algebraMap_apply k E F, AlgEquiv.commutes]
      have hw : z - algebraMap k F c₀ ∈ P.filtration 1 :=
        P.mem_filtration_one_iff.mpr (P.valuation_sub_evalAtRational_lt_one hP ⟨z, hz⟩)
      have hinv : t⁻¹ ∈ P.filtration (-1) :=
        (by rw [P.ord_inv, ht] : P.ord t⁻¹ = -1) ▸ P.mem_filtration_ord t⁻¹
      set z₁ : F := t⁻¹ * (z - algebraMap k F c₀)
      have hz₁ : z₁ ∈ P.integers := P.mem_filtration_zero_iff.mp
        (by have h0 := P.mul_mem_filtration hinv hw; rwa [neg_add_cancel] at h0)
      rw [show (g : F ≃ₐ[E] F) z - z =
          ((g : F ≃ₐ[E] F) t - t) * (g : F ≃ₐ[E] F) z₁ + t * ((g : F ≃ₐ[E] F) z₁ - z₁) by
        have hz_eq : algebraMap k F c₀ + t * z₁ = z := by
          dsimp only [z₁]; rw [← mul_assoc, mul_inv_cancel₀ ht0, one_mul, add_sub_cancel]
        rw [← hz_eq, map_add, map_mul, hfix]; ring]
      refine Submodule.add_mem _ ?_ ?_
      · have h3 := P.mul_mem_filtration
          (P.filtration_antitone (a := ((j + 1 : ℕ) : ℤ) + 1) (by push_cast; omega) hgt)
          (P.mem_filtration_zero_iff.mpr ((P.mem_integers_decompositionSubgroup_apply E g).mpr hz₁))
        rwa [add_zero] at h3
      · have h3 := P.mul_mem_filtration (ht ▸ P.mem_filtration_ord t) (ih (by omega) z₁ hz₁)
        rwa [show (1 : ℤ) + ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) + 1 by push_cast; ring] at h3

/-- An automorphism fixing a rational place $P$ is uniquely determined by its image on any
uniformizer $t$ at $P$. -/
theorem decompositionSubgroup_apply_eq_self_iff_of_degree_eq_one
    {P : Place k F} (hP : P.degree = 1) {t : F} (ht : P.ord t = 1)
    {g : P.integers.decompositionSubgroup E} : (g : F ≃ₐ[E] F) t = t ↔ g = 1 := by
  refine ⟨fun hgt ↦ ?_, fun hg ↦ by subst hg; rfl⟩
  rw [← Subgroup.mem_bot, ← Place.iInf_ramificationGroup_eq_bot E P, Subgroup.mem_iInf]; intro i
  rw [mem_ramificationGroup_iff_sub_mem_filtration_of_degree_eq_one E hP ht, hgt, sub_self]
  exact Submodule.zero_mem _

/-- Additive uniformizer criterion for higher ramification groups at a rational place: for
$g \ne 1$, $g \in G_i(P)$ if and only if $i + 1 \le \mathrm{ord}_P(g(t) - t)$. -/
theorem mem_ramificationGroup_iff_le_ord_of_degree_eq_one
    {P : Place k F} (hP : P.degree = 1) {t : F} (ht : P.ord t = 1)
    {g : P.integers.decompositionSubgroup E} (hg : g ≠ 1) {i : ℕ} :
    g ∈ Place.ramificationGroup E P i ↔ (i : ℤ) + 1 ≤ P.ord ((g : F ≃ₐ[E] F) t - t) := by
  rw [mem_ramificationGroup_iff_sub_mem_filtration_of_degree_eq_one E hP ht,
    P.mem_filtration_iff_le_ord (sub_ne_zero.mpr
      (mt (decompositionSubgroup_apply_eq_self_iff_of_degree_eq_one E hP ht).mp hg))]

end RationalRamification

namespace IsAbdonTorresCoordinates

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {n : ℕ} {x y : F}
  (h : IsAbdonTorresCoordinates k n x y) [Finite k] (hk : Nat.card k = (2 ^ n) ^ 2)
include h hk

private theorem autOfTriple_y_mul_y_ne_zero {a b c : k} (ha : a ^ (2 ^ n + 1) = 1)
    (hbc : (abdonTorresPoly k n).eval c = b ^ (2 ^ n + 1)) :
    h.autOfTriple hk ha hbc y * y ≠ 0 :=
  mul_ne_zero ((_root_.map_ne_zero (h.autOfTriple hk ha hbc)).mpr h.transcendental_y.ne_zero)
    h.transcendental_y.ne_zero

private theorem autOfTriple_sq_div_y_sub {a b c : k} (ha : a ^ (2 ^ n + 1) = 1)
    (hbc : (abdonTorresPoly k n).eval c = b ^ (2 ^ n + 1)) :
    h.autOfTriple hk ha hbc (x ^ 2 / y) - x ^ 2 / y =
      (algebraMap k F (a ^ 2 + 1) * (x ^ 2 * y) + (algebraMap k F ((a * b ^ (2 ^ n)) ^ 2) * x ^ 4 +
        (algebraMap k F (a * b ^ (2 ^ n)) * x ^ 3 + algebraMap k F (b ^ 2) * y +
          algebraMap k F c * x ^ 2))) / (h.autOfTriple hk ha hbc y * y) := by
  have := h.char_two; have := h.charP_top; have hy0 := h.transcendental_y.ne_zero
  rw [map_div₀, map_pow,
    div_sub_div _ _ ((_root_.map_ne_zero (h.autOfTriple hk ha hbc)).mpr hy0) hy0,
    CharTwo.sub_eq_add]; congr 1
  simp only [h.autOfTriple_apply_x, h.autOfTriple_apply_y, add_pow_expChar _ _ 2, mul_pow,
    map_add, map_mul, map_pow, map_one]; ring

private theorem ord_inftyPlace_autOfTriple_y_mul_y {a b c : k} (ha : a ^ (2 ^ n + 1) = 1)
    (hbc : (abdonTorresPoly k n).eval c = b ^ (2 ^ n + 1)) :
    h.inftyPlace.ord (h.autOfTriple hk ha hbc y * y) = -2 * ((2 ^ n + 1 : ℕ) : ℤ) := by
  have hy0 := h.transcendental_y.ne_zero
  have hσy : h.inftyPlace.ord (h.autOfTriple hk ha hbc y) = h.inftyPlace.ord y := by
    conv_lhs => rw [← h.autOfTriple_smul_inftyPlace hk ha hbc]
    exact Place.ord_smul_apply _ _ y
  rw [h.inftyPlace.ord_mul ((_root_.map_ne_zero (h.autOfTriple hk ha hbc)).mpr hy0) hy0, hσy,
    h.ord_inftyPlace_y]; ring

omit [Finite k] hk in
private theorem tail_mem_filtration (a b c : k) :
    algebraMap k F (a * b ^ (2 ^ n)) * x ^ 3 + algebraMap k F (b ^ 2) * y +
      algebraMap k F c * x ^ 2 ∈ h.inftyPlace.filtration (-4 * (2 ^ (n - 1) : ℤ) + 1) := by
  have hm2 : (2 : ℤ) ≤ (2 ^ (n - 1) : ℤ) := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h.two_le
    exact_mod_cast (by simpa [pow_add] using Nat.mul_le_mul_left 2 (Nat.two_pow_pos r))
  have h2n : (2 ^ n : ℤ) = 2 * (2 ^ (n - 1) : ℤ) := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h.one_le; simp [pow_succ, mul_comm]
  refine Submodule.add_mem _ (Submodule.add_mem _
    (algebraMap_mul_mem_filtration h.inftyPlace _ (h.inftyPlace.filtration_antitone
      (by rw [h.inftyPlace.ord_pow, h.ord_inftyPlace_x]; push_cast; linarith)
      (h.inftyPlace.mem_filtration_ord _)))
    (algebraMap_mul_mem_filtration h.inftyPlace _ (h.inftyPlace.filtration_antitone
      (by rw [h.ord_inftyPlace_y]; push_cast; linarith) (h.inftyPlace.mem_filtration_ord _))))
    (algebraMap_mul_mem_filtration h.inftyPlace _ (h.inftyPlace.filtration_antitone
      (by rw [h.inftyPlace.ord_pow, h.ord_inftyPlace_x]; push_cast; linarith)
      (h.inftyPlace.mem_filtration_ord _)))

/-- For $a \ne 1$, the uniformizer $t = x^2 / y$ has valuation jump
$\mathrm{ord}_{P_\infty}(\sigma(t) - t) = 1$ under $\sigma = [a, b, c]$. -/
theorem ord_inftyPlace_autOfTriple_sq_div_y_of_ne_one {a b c : k}
    (ha : a ^ (2 ^ n + 1) = 1) (hbc : (abdonTorresPoly k n).eval c = b ^ (2 ^ n + 1))
    (ha1 : a ≠ 1) : h.inftyPlace.ord (h.autOfTriple hk ha hbc (x ^ 2 / y) - x ^ 2 / y) = 1 := by
  have := h.char_two; set m : ℤ := 2 ^ (n - 1)
  have h2n : (2 ^ n : ℤ) = 2 * m := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h.one_le; simp [m, pow_succ, mul_comm]
  have hx0 := h.transcendental_x.ne_zero; have hy0 := h.transcendental_y.ne_zero
  have ha2 : a ^ 2 + 1 ≠ 0 := by
    rw [← one_pow 2, ← add_pow_expChar _ _ 2]
    exact pow_ne_zero 2 fun h0 ↦ ha1 (CharTwo.add_eq_zero.mp h0)
  have hu0 := mul_ne_zero ((_root_.map_ne_zero (algebraMap k F)).mpr ha2)
    (mul_ne_zero (pow_ne_zero 2 hx0) hy0)
  have hu_ord : h.inftyPlace.ord (algebraMap k F (a ^ 2 + 1) * (x ^ 2 * y)) = -(4 * m + 1) := by
    rw [ord_algebraMap_mul h.inftyPlace ha2 (mul_ne_zero (pow_ne_zero 2 hx0) hy0),
      h.inftyPlace.ord_mul (pow_ne_zero 2 hx0) hy0, h.inftyPlace.ord_pow, h.ord_inftyPlace_x,
      h.ord_inftyPlace_y]; push_cast; linarith
  have hv_mem := Submodule.add_mem _ (algebraMap_mul_mem_filtration h.inftyPlace
    ((a * b ^ (2 ^ n)) ^ 2) (h.inftyPlace.filtration_antitone (a := -(4 * m + 1) + 1)
      (by rw [h.inftyPlace.ord_pow, h.ord_inftyPlace_x]; dsimp [m]; linarith)
      (h.inftyPlace.mem_filtration_ord (x ^ 4))))
    (h.inftyPlace.filtration_antitone (a := -(4 * m + 1) + 1) (by dsimp [m]; omega)
      (tail_mem_filtration h a b c))
  obtain ⟨hnum0, hnum_ord⟩ := ord_add_of_mem_filtration_succ h.inftyPlace hu0 hu_ord hv_mem
  rw [autOfTriple_sq_div_y_sub h hk ha hbc,
    h.inftyPlace.ord_div hnum0 (autOfTriple_y_mul_y_ne_zero h hk ha hbc),
    hnum_ord, ord_inftyPlace_autOfTriple_y_mul_y h hk ha hbc]; push_cast; linarith

/-- For $a = 1$ and $b \ne 0$, the uniformizer $t = x^2 / y$ has valuation jump
$\mathrm{ord}_{P_\infty}(\sigma(t) - t) = 2$ under $\sigma = [1, b, c]$. -/
theorem ord_inftyPlace_autOfTriple_sq_div_y_of_eq_one_of_ne_zero {a b c : k}
    (ha : a ^ (2 ^ n + 1) = 1) (hbc : (abdonTorresPoly k n).eval c = b ^ (2 ^ n + 1))
    (ha1 : a = 1) (hb0 : b ≠ 0) :
    h.inftyPlace.ord (h.autOfTriple hk ha hbc (x ^ 2 / y) - x ^ 2 / y) = 2 := by
  subst ha1; have := h.char_two; set m : ℤ := 2 ^ (n - 1)
  have h2n : (2 ^ n : ℤ) = 2 * m := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h.one_le; simp [m, pow_succ, mul_comm]
  have hbpow0 : ((1 * b ^ (2 ^ n)) ^ 2 : k) ≠ 0 := by
    rw [one_mul]; exact pow_ne_zero 2 (pow_ne_zero _ hb0)
  have hx40 := pow_ne_zero 4 h.transcendental_x.ne_zero
  have hu0 := mul_ne_zero ((_root_.map_ne_zero (algebraMap k F)).mpr hbpow0) hx40
  have hu_ord : h.inftyPlace.ord (algebraMap k F ((1 * b ^ (2 ^ n)) ^ 2) * x ^ 4) = -4 * m := by
    rw [ord_algebraMap_mul h.inftyPlace hbpow0 hx40, h.inftyPlace.ord_pow, h.ord_inftyPlace_x]
    dsimp [m]; ring
  obtain ⟨hnum0, hnum_ord⟩ := ord_add_of_mem_filtration_succ h.inftyPlace hu0 hu_ord
    (tail_mem_filtration h 1 b c)
  rw [autOfTriple_sq_div_y_sub h hk ha hbc, one_pow, CharTwo.add_self_eq_zero, map_zero, zero_mul,
    zero_add, h.inftyPlace.ord_div hnum0 (autOfTriple_y_mul_y_ne_zero h hk ha hbc),
    hnum_ord, ord_inftyPlace_autOfTriple_y_mul_y h hk ha hbc]; push_cast; linarith

/-- For $a = 1$, $b = 0$, and $c \ne 0$, the uniformizer $t = x^2 / y$ has valuation jump
$\mathrm{ord}_{P_\infty}(\sigma(t) - t) = 2^n + 2$ under $\sigma = [1, 0, c]$. -/
theorem ord_inftyPlace_autOfTriple_sq_div_y_of_eq_one_of_eq_zero_of_ne_zero {a b c : k}
    (ha : a ^ (2 ^ n + 1) = 1) (hbc : (abdonTorresPoly k n).eval c = b ^ (2 ^ n + 1))
    (ha1 : a = 1) (hb0 : b = 0) (hc0 : c ≠ 0) :
    h.inftyPlace.ord (h.autOfTriple hk ha hbc (x ^ 2 / y) - x ^ 2 / y) = ((2 ^ n + 2 : ℕ) : ℤ) := by
  subst ha1 hb0; have := h.char_two
  have h2n : (2 ^ n : ℤ) = 2 * (2 ^ (n - 1) : ℤ) := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h.one_le; simp [pow_succ, mul_comm]
  have hx20 := pow_ne_zero 2 h.transcendental_x.ne_zero
  rw [autOfTriple_sq_div_y_sub h hk ha hbc,
    show algebraMap k F ((1 : k) ^ 2 + 1) * (x ^ 2 * y) +
      (algebraMap k F ((1 * (0 : k) ^ (2 ^ n)) ^ 2) * x ^ 4 +
        (algebraMap k F (1 * (0 : k) ^ (2 ^ n)) * x ^ 3 +
          algebraMap k F ((0 : k) ^ 2) * y + algebraMap k F c * x ^ 2)) =
      algebraMap k F c * x ^ 2 by simp [zero_pow (Nat.two_pow_pos n).ne', CharTwo.add_self_eq_zero],
    h.inftyPlace.ord_div (mul_ne_zero ((_root_.map_ne_zero _).mpr hc0) hx20)
      (autOfTriple_y_mul_y_ne_zero h hk ha hbc),
    ord_algebraMap_mul h.inftyPlace hc0 hx20, h.inftyPlace.ord_pow,
    h.ord_inftyPlace_x, ord_inftyPlace_autOfTriple_y_mul_y h hk ha hbc]; push_cast; linarith

/-- Piecewise valuation jump of the uniformizer $t = x^2 / y$ at $P_\infty$ under any non-identity
explicit automorphism $\sigma = [a, b, c]$. -/
theorem ord_inftyPlace_autOfTriple_sq_div_y [DecidableEq k] {a b c : k}
    (ha : a ^ (2 ^ n + 1) = 1) (hbc : (abdonTorresPoly k n).eval c = b ^ (2 ^ n + 1))
    (hne : h.autOfTriple hk ha hbc ≠ 1) :
    h.inftyPlace.ord (h.autOfTriple hk ha hbc (x ^ 2 / y) - x ^ 2 / y) =
      if a ≠ 1 then 1 else if b ≠ 0 then 2 else ((2 ^ n + 2 : ℕ) : ℤ) := by
  split_ifs with ha1 hb0
  · exact h.ord_inftyPlace_autOfTriple_sq_div_y_of_ne_one hk ha hbc ha1
  · exact h.ord_inftyPlace_autOfTriple_sq_div_y_of_eq_one_of_ne_zero hk ha hbc (not_not.mp ha1) hb0
  · have ha1' := not_not.mp ha1; have hb0' := not_not.mp hb0
    refine h.ord_inftyPlace_autOfTriple_sq_div_y_of_eq_one_of_eq_zero_of_ne_zero hk ha hbc
      ha1' hb0' fun hc ↦ hne ?_
    subst ha1' hb0' hc; exact h.autOfTriple_one hk ha hbc

end IsAbdonTorresCoordinates

/-! ### 5. Abelian Conductor and the Conductor of `F / k(x)` -/

/-- Least nonnegative integer $a(Q \mid P)$ from which all higher ramification groups
$G_j(Q \mid P)$ ($j \ge a$) are trivial. -/
noncomputable def ramificationJumpBound {k : Type*} (K : Type*) {E : Type*}
    [Field k] [Field K] [Field E] [Algebra k E] [Algebra K E] (Q : Place k E) : ℕ :=
  sInf {a : ℕ | ∀ j ≥ a, Place.ramificationGroup K Q j = ⊥}

theorem ramificationJumpBound_def {k : Type*} (K : Type*) {E : Type*}
    [Field k] [Field K] [Field E] [Algebra k E] [Algebra K E] (Q : Place k E) :
    ramificationJumpBound K Q = sInf {a : ℕ | ∀ j ≥ a, Place.ramificationGroup K Q j = ⊥} := by
  rw [ramificationJumpBound]

section ConductorTower

variable {k K E : Type*} [Field k] [Field K] [Field E]
  [Algebra k K] [Algebra k E] [Algebra K E] [IsScalarTower k K E]

private theorem ramificationGroup_smul_eq_bot_iff (σ : E ≃ₐ[K] E) (Q : Place k E) (j : ℕ) :
    Place.ramificationGroup K (σ • Q) j = ⊥ ↔ Place.ramificationGroup K Q j = ⊥ := by
  have himp : ∀ {L₁ L₂ : Place k E} (τ : E ≃ₐ[K] E), τ • L₁ = L₂ →
      Place.ramificationGroup K L₁ j = ⊥ → Place.ramificationGroup K L₂ j = ⊥ := by
    rintro L₁ L₂ τ rfl hbot; rw [eq_bot_iff]; rintro g hg
    have hg_stab : (g : E ≃ₐ[K] E) • (τ • L₁) = τ • L₁ := MulAction.mem_stabilizer_iff.mp
      (by rw [(τ • L₁).stabilizer_eq_decompositionSubgroup]; exact g.2)
    set g' : L₁.integers.decompositionSubgroup K := ⟨τ⁻¹ * (g : E ≃ₐ[K] E) * τ, by
      rw [← L₁.stabilizer_eq_decompositionSubgroup, MulAction.mem_stabilizer_iff,
        mul_smul, mul_smul, hg_stab, inv_smul_smul]⟩
    have hg'_ram : g' ∈ Place.ramificationGroup K L₁ j :=
      (Place.mem_ramificationGroup_iff K L₁).mpr fun z hz ↦ by
        have hsub := (Place.mem_ramificationGroup_iff K (τ • L₁)).mp hg (τ z)
          (by rw [Place.mem_integers_smul_iff, AlgEquiv.symm_apply_apply]; exact hz)
        rw [Place.mem_filtration_iff, Place.valuation_smul, map_sub,
          AlgEquiv.symm_apply_apply] at hsub
        exact L₁.mem_filtration_iff.mpr hsub
    have hval1 : τ⁻¹ * (g : E ≃ₐ[K] E) * τ = 1 :=
      congrArg Subtype.val (by rwa [hbot, Subgroup.mem_bot] at hg'_ram : g' = 1)
    rw [Subgroup.mem_bot]; refine Subtype.ext ?_
    calc (g : E ≃ₐ[K] E) = τ * (τ⁻¹ * (g : E ≃ₐ[K] E) * τ) * τ⁻¹ := by group
      _ = 1 := by rw [hval1, mul_one, mul_inv_cancel]
  exact ⟨himp σ⁻¹ (inv_smul_smul σ Q), himp σ rfl⟩

@[simp] theorem ramificationJumpBound_smul (σ : E ≃ₐ[K] E) (Q : Place k E) :
    ramificationJumpBound K (σ • Q) = ramificationJumpBound K Q := by
  simp only [ramificationJumpBound, ramificationGroup_smul_eq_bot_iff]

theorem ramificationJumpBound_eq_of_restrict_eq [FiniteDimensional K E] [IsGalois K E]
    {P Q : Place k E} (h : P.restrict k K = Q.restrict k K) :
    ramificationJumpBound K P = ramificationJumpBound K Q := by
  obtain ⟨σ, rfl⟩ := Place.exists_smul_eq_of_restrict_eq h
  exact (ramificationJumpBound_smul σ P).symm

theorem ramificationJumpBound_eq_zero_of_differentExponent_eq_zero
    [FiniteDimensional K E] [IsGalois K E] {Q : Place k E}
    (hd : Place.differentExponent k K Q = 0) : ramificationJumpBound K Q = 0 := by
  obtain ⟨he1, hsep⟩ := (Place.ramificationIdx_eq_one_and_isSeparable_iff_isUnramifiedAt k K Q).mpr
    ((Place.differentExponent_eq_zero_iff k K Q).mp hd)
  let _ := hsep
  have hbot : Place.ramificationGroup K Q 0 = ⊥ := by
    rw [Place.ramificationGroup_zero, ← Subgroup.card_eq_one, Place.card_inertiaSubgroup K Q, he1]
  exact Nat.sInf_eq_zero.mpr (Or.inl fun j _ ↦ eq_bot_iff.mpr
    (hbot ▸ Place.ramificationGroup_antitone K Q (Nat.zero_le j)))

end ConductorTower

/-- Conductor exponent ratio $(d(Q \mid P) + a(Q \mid P)) / e(Q \mid P)$ at an upstairs place $Q$
of $E$ over $K$. -/
noncomputable def upperConductorExponent (k K : Type*) {E : Type*}
    [Field k] [Field K] [Field E] [Algebra k K] [Algebra k E] [Algebra K E] [IsScalarTower k K E]
    [FiniteDimensional K E] [Algebra.IsSeparable K E] (Q : Place k E) : ℕ :=
  (Place.differentExponent k K Q + ramificationJumpBound K Q) / Place.ramificationIdx K Q

theorem upperConductorExponent_def (k K : Type*) {E : Type*}
    [Field k] [Field K] [Field E] [Algebra k K] [Algebra k E] [Algebra K E] [IsScalarTower k K E]
    [FiniteDimensional K E] [Algebra.IsSeparable K E] (Q : Place k E) :
    upperConductorExponent k K Q =
      (Place.differentExponent k K Q + ramificationJumpBound K Q) / Place.ramificationIdx K Q := by
  rw [upperConductorExponent]

section UpperConductorProps

variable {k K E : Type*} [Field k] [Field K] [Field E]
  [Algebra k K] [Algebra k E] [Algebra K E] [IsScalarTower k K E]
  [FiniteDimensional K E] [IsGalois K E]

theorem upperConductorExponent_eq_of_restrict_eq {P Q : Place k E}
    (h : P.restrict k K = Q.restrict k K) :
    upperConductorExponent k K P = upperConductorExponent k K Q := by
  rw [upperConductorExponent, upperConductorExponent, Place.differentExponent_eq_of_restrict_eq h,
    ramificationJumpBound_eq_of_restrict_eq h, Place.ramificationIdx_eq_of_restrict_eq h]

theorem upperConductorExponent_eq_zero_of_differentExponent_eq_zero {Q : Place k E}
    (hd : Place.differentExponent k K Q = 0) : upperConductorExponent k K Q = 0 := by
  rw [upperConductorExponent, hd, ramificationJumpBound_eq_zero_of_differentExponent_eq_zero hd,
    zero_add, Nat.zero_div]

end UpperConductorProps

section AbelianConductor

variable {k K : Type*} (E : Type*) [Field k] [Field K] [Field E]
  [Algebra k K] [Algebra k E] [Algebra K E] [IsScalarTower k K E] [FiniteDimensional K E]

/-- Conductor exponent $c_R(E / K) = (d(Q \mid R) + a(Q \mid R)) / e(Q \mid R)$ of a place $R$
of $K$ in a finite separable extension $E / K$ of function fields. -/
noncomputable def conductorExponent [Algebra.IsSeparable K E]
    (hK : IsFunctionField k K) (hE : IsFunctionField k E) (R : Place k K) : ℕ :=
  upperConductorExponent k K
    (Classical.choose (Place.restrict_surjective_of_finiteDimensional hK hE R))

/-- The conductor divisor $\mathrm{Cond}(E / K) = \sum_{R} c_R(E / K) R$ of a finite Galois
extension $E / K$ of function fields. -/
noncomputable def abelianConductor [IsGalois K E]
    (hK : IsFunctionField k K) (hE : IsFunctionField k E) : Divisor k K :=
  Finsupp.ofSupportFinite (fun R ↦ (conductorExponent E hK hE R : ℤ))
    ((Place.finite_setOf_exists_differentExponent_ne_zero (k' := k) (F' := E) k K hK).subset
      fun R hR ↦ by
        simp only [Function.mem_support, ne_eq, Nat.cast_eq_zero] at hR
        exact ⟨Classical.choose (Place.restrict_surjective_of_finiteDimensional hK hE R),
          Classical.choose_spec (Place.restrict_surjective_of_finiteDimensional hK hE R),
          fun hd ↦ hR (upperConductorExponent_eq_zero_of_differentExponent_eq_zero hd)⟩)

@[simp] theorem coeff_abelianConductor [IsGalois K E]
    (hK : IsFunctionField k K) (hE : IsFunctionField k E) (R : Place k K) :
    (abelianConductor E hK hE).coeff R = conductorExponent E hK hE R := by
  rw [abelianConductor]; rfl

end AbelianConductor

theorem conductorExponent_eq_upperConductorExponent {k K E : Type*}
    [Field k] [Field K] [Field E] [Algebra k K] [Algebra k E] [Algebra K E] [IsScalarTower k K E]
    [FiniteDimensional K E] [IsGalois K E] (hK : IsFunctionField k K) (hE : IsFunctionField k E)
    {R : Place k K} {Q : Place k E} (hQ : Q.restrict k K = R) :
    conductorExponent E hK hE R = upperConductorExponent k K Q :=
  upperConductorExponent_eq_of_restrict_eq
    ((Classical.choose_spec (Place.restrict_surjective_of_finiteDimensional hK hE R)).trans hQ.symm)

namespace IsAbdonTorresCoordinates

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {n : ℕ} {x y : F}
  (h : IsAbdonTorresCoordinates k n x y) [Finite k] (hk : Nat.card k = (2 ^ n) ^ 2)
include h hk

private theorem ord_inftyPlace_gal_adjoin_x_sq_div_y {τ : F ≃ₐ[k⟮x⟯] F} (hτ : τ ≠ 1) :
    h.inftyPlace.ord (τ (x ^ 2 / y) - x ^ 2 / y) = ((2 ^ n + 2 : ℕ) : ℤ) := by
  obtain ⟨c, hc, h_eq⟩ := (h.galAdjoinXEquivVerticalAutSubgroup hk τ).2
  rw [h.coe_galAdjoinXEquivVerticalAutSubgroup_apply] at h_eq
  have hc0 : c ≠ 0 := fun hc0 ↦ hτ <| AlgEquiv.restrictScalars_injective k <| by
    rw [h_eq]; subst hc0; exact h.autOfTriple_one hk _ _
  rw [show τ (x ^ 2 / y) = h.autOfTriple hk (one_pow _) (b := 0) (c := c)
      (by rw [hc, zero_pow (by positivity)]) (x ^ 2 / y) from congrArg (· (x ^ 2 / y)) h_eq]
  exact h.ord_inftyPlace_autOfTriple_sq_div_y_of_eq_one_of_eq_zero_of_ne_zero hk _ _ rfl rfl hc0

@[simp] theorem decompositionSubgroup_adjoin_x_inftyPlace :
    h.inftyPlace.integers.decompositionSubgroup k⟮x⟯ = ⊤ := by
  rw [← h.inftyPlace.stabilizer_eq_decompositionSubgroup, eq_top_iff]; rintro τ -
  rw [MulAction.mem_stabilizer_iff, ← Place.restrictScalars_smul k⟮x⟯ τ]
  exact h.smul_inftyPlace_of_mem_explicitAutSubgroup hk <|
    h.translationAutSubgroup_le_explicitAutSubgroup hk <|
      h.verticalAutSubgroup_le_translationAutSubgroup hk <|
        h.coe_galAdjoinXEquivVerticalAutSubgroup_apply hk τ ▸
          (h.galAdjoinXEquivVerticalAutSubgroup hk τ).2

/-- For $0 \le j \le 2^n + 1$, the higher ramification group $G_j(P_\infty \mid \infty)$ of
$F / k(x)$ equals the full decomposition group $\mathrm{Gal}(F / k(x))$. -/
theorem ramificationGroup_adjoin_x_inftyPlace_of_le {j : ℕ} (hj : j ≤ 2 ^ n + 1) :
    Place.ramificationGroup k⟮x⟯ h.inftyPlace j = ⊤ := by
  rw [eq_top_iff]; rintro g -; rcases eq_or_ne g 1 with rfl | hg
  · exact one_mem _
  · rw [mem_ramificationGroup_iff_le_ord_of_degree_eq_one k⟮x⟯ h.degree_inftyPlace
      h.ord_inftyPlace_sq_div_y hg,
      ord_inftyPlace_gal_adjoin_x_sq_div_y h hk (fun h1 ↦ hg (Subtype.ext h1))]; omega

/-- For $j \ge 2^n + 2$, the higher ramification group $G_j(P_\infty \mid \infty)$ of $F / k(x)$
is trivial. -/
theorem ramificationGroup_adjoin_x_inftyPlace_of_ge {j : ℕ} (hj : 2 ^ n + 2 ≤ j) :
    Place.ramificationGroup k⟮x⟯ h.inftyPlace j = ⊥ := by
  rw [eq_bot_iff]; intro g hg; by_contra hg1
  have hle := (mem_ramificationGroup_iff_le_ord_of_degree_eq_one k⟮x⟯ h.degree_inftyPlace
    h.ord_inftyPlace_sq_div_y hg1).mp hg
  rw [ord_inftyPlace_gal_adjoin_x_sq_div_y h hk (fun h1 ↦ hg1 (Subtype.ext h1))] at hle; omega

/-- The ramification jump bound at $P_\infty$ in $F / k(x)$ is
$a(P_\infty \mid \infty) = 2^n + 2$. -/
@[simp] theorem ramificationJumpBound_adjoin_x_inftyPlace :
    ramificationJumpBound k⟮x⟯ h.inftyPlace = 2 ^ n + 2 := by
  have hge : ∀ j ≥ 2 ^ n + 2, Place.ramificationGroup k⟮x⟯ h.inftyPlace j = ⊥ :=
    fun _ hj ↦ h.ramificationGroup_adjoin_x_inftyPlace_of_ge hk hj
  refine le_antisymm (csInf_le ⟨0, fun _ _ ↦ Nat.zero_le _⟩ hge) (le_csInf ⟨2 ^ n + 2, hge⟩ ?_)
  intro a ha; by_contra! hlt; have hbot := ha (2 ^ n + 1) (by omega)
  rw [h.ramificationGroup_adjoin_x_inftyPlace_of_le hk le_rfl] at hbot
  have hcard : 1 < Nat.card (F ≃ₐ[k⟮x⟯] F) := by
    rw [Nat.card_congr (h.galAdjoinXEquivVerticalAutSubgroup hk).toEquiv,
      h.natCard_verticalAutSubgroup hk]
    exact Nat.one_lt_two_pow (by have := h.two_le; omega)
  have h1 : ∀ τ : F ≃ₐ[k⟮x⟯] F, τ = 1 := fun τ ↦ by
    have hm : τ ∈ h.inftyPlace.integers.decompositionSubgroup k⟮x⟯ := by
      rw [h.decompositionSubgroup_adjoin_x_inftyPlace hk]; trivial
    exact congrArg Subtype.val <| Subgroup.mem_bot.mp <| by
      rw [← hbot]; exact Subgroup.mem_top ⟨τ, hm⟩
  have : Subsingleton (F ≃ₐ[k⟮x⟯] F) := ⟨fun a b ↦ (h1 a).trans (h1 b).symm⟩
  rw [Nat.card_unique] at hcard; exact absurd hcard (by omega)

private theorem differentExponent_add_ramificationJumpBound_inftyPlace :
    let _ := h.finiteDimensional_adjoin_x; let _ := h.isSeparable_adjoin_x
    Place.differentExponent k k⟮x⟯ h.inftyPlace + ramificationJumpBound k⟮x⟯ h.inftyPlace =
      (2 ^ n + 2) * 2 ^ (n - 1) := by
  dsimp only; let _ := h.finiteDimensional_adjoin_x; let _ := h.isSeparable_adjoin_x
  rw [h.differentExponent_inftyPlace, h.ramificationJumpBound_adjoin_x_inftyPlace hk]
  set m := 2 ^ (n - 1)
  have hm2 : 2 ≤ m := Nat.le_self_pow (by have := h.two_le; omega) 2
  have h2n : 2 ^ n = 2 * m := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h.one_le; simp [m, pow_succ, mul_comm]
  rw [h2n, show (2 * m) ^ 2 = 4 * m ^ 2 by ring, show (4 * m ^ 2 - 4) / 2 = 2 * m ^ 2 - 2 by omega]
  zify [show 2 ≤ 2 * m ^ 2 by nlinarith]; ring

/-- Hasse–Arf integrality at $P_\infty$ for $F / k(x)$: $e(P_\infty \mid \infty)$ divides
$d(P_\infty \mid \infty) + a(P_\infty \mid \infty)$ with quotient $2^n + 2$. -/
theorem ramificationIdx_dvd_differentExponent_add_ramificationJumpBound_inftyPlace :
    let _ := h.finiteDimensional_adjoin_x; let _ := h.isSeparable_adjoin_x
    Place.ramificationIdx k⟮x⟯ h.inftyPlace ∣
      Place.differentExponent k k⟮x⟯ h.inftyPlace + ramificationJumpBound k⟮x⟯ h.inftyPlace := by
  dsimp only; let _ := h.finiteDimensional_adjoin_x; let _ := h.isSeparable_adjoin_x
  rw [h.ramificationIdx_inftyPlace, h.differentExponent_add_ramificationJumpBound_inftyPlace hk]
  exact ⟨2 ^ n + 2, mul_comm _ _⟩

@[simp] theorem upperConductorExponent_adjoin_x_inftyPlace :
    let _ := h.finiteDimensional_adjoin_x; let _ := h.isSeparable_adjoin_x
    upperConductorExponent k k⟮x⟯ h.inftyPlace = 2 ^ n + 2 := by
  dsimp only; let _ := h.finiteDimensional_adjoin_x; let _ := h.isSeparable_adjoin_x
  rw [upperConductorExponent, h.differentExponent_add_ramificationJumpBound_inftyPlace hk,
    h.ramificationIdx_inftyPlace, Nat.mul_div_cancel _ (by positivity)]

/-- The conductor exponent of the infinity place of $k(x)$ in $F / k(x)$ is $2^n + 2$. -/
theorem conductorExponent_adjoin_x_baseInftyPlace :
    let _ := h.finiteDimensional_adjoin_x; let _ := h.isSeparable_adjoin_x
    conductorExponent F h.transcendental_x.isFunctionField_adjoin h.isFunctionField
      h.baseInftyPlace = 2 ^ n + 2 := by
  dsimp only; let _ := h.finiteDimensional_adjoin_x; let _ := h.isGalois_adjoin_x hk
  rw [conductorExponent_eq_upperConductorExponent _ _ h.restrict_inftyPlace,
    h.upperConductorExponent_adjoin_x_inftyPlace hk]

/-- Every place $R \ne \infty$ of $k(x)$ has conductor exponent $0$ in $F / k(x)$. -/
theorem conductorExponent_adjoin_x_of_ne_baseInftyPlace {R : Place k k⟮x⟯}
    (hR : R ≠ h.baseInftyPlace) :
    let _ := h.finiteDimensional_adjoin_x; let _ := h.isSeparable_adjoin_x
    conductorExponent F h.transcendental_x.isFunctionField_adjoin h.isFunctionField R = 0 := by
  dsimp only; let _ := h.finiteDimensional_adjoin_x; let _ := h.isGalois_adjoin_x hk
  obtain ⟨Q, hQ⟩ := Place.restrict_surjective_of_finiteDimensional
    h.transcendental_x.isFunctionField_adjoin h.isFunctionField R
  rw [conductorExponent_eq_upperConductorExponent _ _ hQ]
  exact upperConductorExponent_eq_zero_of_differentExponent_eq_zero
    (h.differentExponent_eq_zero_of_ne_inftyPlace fun hQi ↦ hR (hQ ▸ hQi ▸ h.restrict_inftyPlace))

/-- Conductor formula for the abelian extension $F / k(x)$:
$\mathrm{Cond}(F / k(x)) = (2^n + 2) \cdot \infty$. -/
theorem abelianConductor_adjoin_x :
    let _ := h.finiteDimensional_adjoin_x; let _ := h.isGalois_adjoin_x hk
    abelianConductor F h.transcendental_x.isFunctionField_adjoin h.isFunctionField =
      ((2 ^ n + 2 : ℕ) : ℤ) • WeilDivisor.ofPoint h.baseInftyPlace := by
  dsimp only; let _ := h.finiteDimensional_adjoin_x; let _ := h.isGalois_adjoin_x hk
  refine WeilDivisor.ext fun R ↦ ?_; rw [coeff_abelianConductor, WeilDivisor.coeff_zsmul]
  rcases eq_or_ne R h.baseInftyPlace with rfl | hR
  · rw [WeilDivisor.coeff_ofPoint_self, mul_one, h.conductorExponent_adjoin_x_baseInftyPlace hk]
  · rw [WeilDivisor.coeff_ofPoint_of_ne hR, mul_zero,
      h.conductorExponent_adjoin_x_of_ne_baseInftyPlace hk hR, Nat.cast_zero]

end IsAbdonTorresCoordinates
end Papers.arxiv_2511_21292
