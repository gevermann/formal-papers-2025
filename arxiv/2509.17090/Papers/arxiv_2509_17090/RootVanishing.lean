/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oksana Bezushchak, "Jordan homomorphisms of
   triangular algebras over noncommutative algebras", arXiv:2509.17090 (v1),
   https://arxiv.org/abs/2509.17090. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_17090.TriangularAlgebra
public import Papers.arxiv_2509_17090.JordanHom

import Mathlib.Tactic.NoncommRing

/-!
# Root Vanishing and Cubic Envelope Generation for `T_n^0(R)` (`arXiv:2509.17090v1`, Section 2)

Characteristic-free formalization of Lemmas 1–2 from Section 2 of `arXiv:2509.17090v1` (Oksana
Bezushchak, *Jordan homomorphisms of triangular algebras over noncommutative algebras*):

1. **Positive roots `\Delta` and root-product vanishing**:
   if `\alpha, \beta \in \Delta` satisfy `\alpha + \beta \notin \Delta \cup \{0\}`, then
   `u(A_\alpha) u(A_\beta) = 0` inside
   `UniversalSpecialEnvelope Φ (upperTriangularSubalgebra Φ n R)`.
2. **The subalgebra `U^0(A)` and cubic generation**:
   `uZeroSubalgebra Φ n R = ⟨u(T_n^0(R))⟩` equals the `Φ`-linear span of triple products
   `u(a) u(b) u(c)` (`a, b, c ∈ T_n^0(R)`), and hence `x + star x ∈ u(T_n^0(R))` for every
   `x ∈ U^0(A)`.

## Main declarations

* `Papers.arxiv_2509_17090.positiveRoots`, `Papers.arxiv_2509_17090.positiveRoots_def`,
  `Papers.arxiv_2509_17090.mem_positiveRoots`,
  `Papers.arxiv_2509_17090.add_mem_positiveRoots_union_zero_iff`: the positive root system
  `\Delta = \{\omega_i - \omega_j \mid i < j\}` and closure criterion for root sums.
* `Papers.arxiv_2509_17090.u_mul_mem_center_of_mul_eq_zero`,
  `Papers.arxiv_2509_17090.u_rootPiece_mul_u_rootPiece_eq_zero`: orthogonally multiplying pairs
  map to the center of `U(A)`, and `u(A_\alpha) u(A_\beta) = 0` when `\alpha, \beta \in \Delta`
  and `\alpha + \beta \notin \Delta \cup \{0\}`.
* `Papers.arxiv_2509_17090.uZeroSubalgebra`, `Papers.arxiv_2509_17090.TriZeroGen`,
  `Papers.arxiv_2509_17090.span_range_triZeroGen_eq_top`,
  `Papers.arxiv_2509_17090.uTriZeroTripleSubmodule`,
  `Papers.arxiv_2509_17090.uZeroSubalgebra_toSubmodule_eq_tripleSpan`,
  `Papers.arxiv_2509_17090.eq_sum_u_triple_of_mem_uZeroSubalgebra`,
  `Papers.arxiv_2509_17090.add_star_mem_u_triZero_of_mem_uZeroSubalgebra`: the non-unital
  subalgebra `U^0(A) = \langle u(A^0) \rangle`, cubic span `U^0(A) = u(A^0)^3`, and
  `x + x^* ∈ u(A^0)`.

## Source correspondence

* `Jordan_hom_triangular_alg.tex` (Section 2, lines 247–375):
  * `\label{L1}`: `Papers.arxiv_2509_17090.positiveRoots`,
    `Papers.arxiv_2509_17090.add_mem_positiveRoots_union_zero_iff`,
    `Papers.arxiv_2509_17090.u_mul_mem_center_of_mul_eq_zero`,
    `Papers.arxiv_2509_17090.u_rootPiece_mul_u_rootPiece_eq_zero`.
  * `\label{L2}`: `Papers.arxiv_2509_17090.uZeroSubalgebra`,
    `Papers.arxiv_2509_17090.uTriZeroTripleSubmodule`,
    `Papers.arxiv_2509_17090.uZeroSubalgebra_toSubmodule_eq_tripleSpan`,
    `Papers.arxiv_2509_17090.eq_sum_u_triple_of_mem_uZeroSubalgebra`,
    `Papers.arxiv_2509_17090.add_star_mem_u_triZero_of_mem_uZeroSubalgebra`.

## Formalization Notes

None for Lemmas 1–2. See `README.md#formalization-notes` for
`Φ`-linearity of Jordan homomorphisms in Section 1.
-/

@[expose] public section

namespace Papers.arxiv_2509_17090

open Matrix UniversalSpecialEnvelope
open scoped UniversalSpecialEnvelope

/-! ### 1. Positive roots `\Delta` and Lemma 1 -/

section PositiveRoots

/-- The set of positive roots `\Delta = \{\omega_i - \omega_j \mid i < j\}` in `n → ℤ`. -/
def positiveRoots (n : Type*) [DecidableEq n] [LinearOrder n] : Set (n → ℤ) :=
  {α | ∃ i j : n, i < j ∧ α = rootWeight i j}

/-- Explicit characterization of `Papers.arxiv_2509_17090.positiveRoots`. -/
theorem positiveRoots_def (n : Type*) [DecidableEq n] [LinearOrder n] :
    positiveRoots n = {α | ∃ i j : n, i < j ∧ α = rootWeight i j} := rfl

@[simp, grind =]
theorem mem_positiveRoots {n : Type*} [DecidableEq n] [LinearOrder n] {α : n → ℤ} :
    α ∈ positiveRoots n ↔ ∃ i j : n, i < j ∧ α = rootWeight i j := Iff.rfl

/-- For positive roots `i < j` and `p < q`, the sum `(\omega_i - \omega_j) + (\omega_p - \omega_q)`
lies in `\Delta \cup \{0\}` if and only if `j = p` or `q = i`. -/
theorem add_mem_positiveRoots_union_zero_iff {n : Type*} [DecidableEq n] [LinearOrder n]
    {i j p q : n} (hij : i < j) (hpq : p < q) :
    rootWeight i j + rootWeight p q ∈ positiveRoots n ∪ ({0} : Set (n → ℤ)) ↔ j = p ∨ q = i := by
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inl ?_⟩
  · by_contra hne
    rw [not_or] at hne
    rcases hne with ⟨hjp, hqi⟩
    by_cases hip : i = p
    · subst hip
      have hval : (rootWeight i j + rootWeight i q) i = 2 := by
        simp [rootWeight_apply, hij.ne, hpq.ne]
      rcases h with ⟨u, v, _, heq⟩ | h0
      · rw [heq, rootWeight_apply] at hval; split_ifs at hval <;> omega
      · rw [Set.mem_singleton_iff] at h0
        have hi0 := congr_fun h0 i
        simp only [Pi.zero_apply] at hi0; omega
    · have hvali : (rootWeight i j + rootWeight p q) i = 1 := by
        simp [rootWeight_apply, hij.ne, hip, Ne.symm hqi]
      have hvalp : (rootWeight i j + rootWeight p q) p = 1 := by
        simp [rootWeight_apply, Ne.symm hip, Ne.symm hjp, hpq.ne]
      rcases h with ⟨u, v, _, heq⟩ | h0
      · rw [heq, rootWeight_apply] at hvali hvalp
        have hiu : i = u := by split_ifs at hvali <;> first | assumption | omega
        have hpu : p = u := by split_ifs at hvalp <;> first | assumption | omega
        exact hip (hiu.trans hpu.symm)
      · rw [Set.mem_singleton_iff] at h0
        have hi0 := congr_fun h0 i
        simp only [Pi.zero_apply] at hi0; omega
  · rcases h with rfl | rfl
    · exact ⟨i, q, hij.trans hpq, rootWeight_add i j q⟩
    · exact ⟨p, j, hpq.trans hij, by rw [add_comm, rootWeight_add]⟩

end PositiveRoots

section Lemma1

/-- If `x * y = 0` and `y * x = 0` in a `Φ`-algebra `A`, then `u Φ A x * u Φ A y` belongs to the
center of `UniversalSpecialEnvelope Φ A`. -/
theorem u_mul_mem_center_of_mul_eq_zero {Φ A : Type*} [CommRing Φ] [Ring A] [Algebra Φ A]
    {x y : A} (hxy : x * y = 0) (hyx : y * x = 0) :
    u Φ A x * u Φ A y ∈ Subalgebra.center Φ (UniversalSpecialEnvelope Φ A) := by
  have hanti : u Φ A y * u Φ A x = -(u Φ A x * u Φ A y) :=
    eq_neg_of_add_eq_zero_right (by rw [← u_jordanMul, hxy, hyx, add_zero, map_zero])
  let S : Subalgebra Φ (UniversalSpecialEnvelope Φ A) :=
    Subalgebra.centralizer Φ {u Φ A x * u Φ A y}
  have hu_mem : ∀ z : A, u Φ A z ∈ S := by
    intro z
    rw [Subalgebra.mem_centralizer_iff]
    intro c hc
    rw [Set.mem_singleton_iff] at hc
    subst hc
    have h3 : u Φ A x * u Φ A y * u Φ A z + u Φ A z * u Φ A y * u Φ A x = 0 := by
      rw [← u_mul_add_mul, hxy, zero_mul, mul_assoc z y x, hyx, mul_zero, add_zero, map_zero]
    rw [mul_assoc (u Φ A z), hanti, mul_neg, ← sub_eq_add_neg, sub_eq_zero] at h3
    exact h3
  let φ : NonUnitalJordanAlgHom Φ A S :=
    { toFun := fun z ↦ ⟨u Φ A z, hu_mem z⟩
      map_add' := fun a b ↦ Subtype.ext (map_add (u Φ A) a b)
      map_smul' := fun r a ↦ Subtype.ext (map_smul (u Φ A) r a)
      map_sq' := fun a ↦ Subtype.ext ((u Φ A).map_sq a)
      map_mul_mul_self' := fun a b ↦ Subtype.ext ((u Φ A).map_mul_mul_self a b) }
  have hcomp : S.val.comp (lift Φ φ) = AlgHom.id Φ (UniversalSpecialEnvelope Φ A) :=
    hom_ext fun z ↦ by simp only [AlgHom.comp_apply, lift_u, AlgHom.coe_id, id_eq]; rfl
  rw [Subalgebra.mem_center_iff]
  intro w
  have hw : w ∈ S := by
    have hweq : S.val (lift Φ φ w) = w := DFunLike.congr_fun hcomp w
    rw [← hweq]; exact (lift Φ φ w).2
  rw [Subalgebra.mem_centralizer_iff] at hw
  exact (hw _ (Set.mem_singleton _)).symm

private def innerDeriv {S : Type*} [Ring S] (c : S) : S →+ S where
  toFun z := c * z - z * c
  map_zero' := by simp
  map_add' _ _ := by noncomm_ring

private lemma innerDeriv_apply {S : Type*} [Ring S] (c z : S) :
    innerDeriv c z = c * z - z * c := rfl

private lemma innerDeriv_mul {S : Type*} [Ring S] (c x y : S) :
    innerDeriv c (x * y) = innerDeriv c x * y + x * innerDeriv c y := by
  simp only [innerDeriv_apply]; noncomm_ring

private lemma innerDeriv_two_mul {S : Type*} [Ring S] (c x y : S) :
    innerDeriv c (innerDeriv c (x * y)) =
      innerDeriv c (innerDeriv c x) * y +
        (innerDeriv c x * innerDeriv c y + innerDeriv c x * innerDeriv c y) +
        x * innerDeriv c (innerDeriv c y) := by
  rw [innerDeriv_mul, map_add, innerDeriv_mul, innerDeriv_mul]; abel

private lemma innerDeriv_two_u_of_idem {Φ A : Type*} [CommRing Φ] [Ring A] [Algebra Φ A]
    {e : A} (he : e * e = e) (x : A) :
    innerDeriv (u Φ A e) (innerDeriv (u Φ A e) (u Φ A x)) =
      u Φ A (e * x + x * e) - (u Φ A (e * x * e) + u Φ A (e * x * e)) := by
  have hee : u Φ A e * u Φ A e = u Φ A e := by rw [u_mul_self, he]
  have hsq : u Φ A e * u Φ A x * u Φ A e = u Φ A (e * x * e) := u_mul_mul_self e x
  simp only [innerDeriv_apply]
  calc
    u Φ A e * (u Φ A e * u Φ A x - u Φ A x * u Φ A e) -
        (u Φ A e * u Φ A x - u Φ A x * u Φ A e) * u Φ A e
      = (u Φ A e * u Φ A e) * u Φ A x + u Φ A x * (u Φ A e * u Φ A e) -
          (u Φ A e * u Φ A x * u Φ A e + u Φ A e * u Φ A x * u Φ A e) := by noncomm_ring
    _ = u Φ A (e * x + x * e) - (u Φ A (e * x * e) + u Φ A (e * x * e)) := by
        rw [hee, hsq, u_jordanMul]

/-- Root-product vanishing within the same positive root space (`u(e_{ij}(r)) u(e_{ij}(s)) = 0`).
-/
theorem u_rootPiece_mul_self_eq_zero {Φ n R : Type*} [CommRing Φ] [Fintype n]
    [LinearOrder n] [Ring R] [Algebra Φ R] {i j : n} (hij : i < j) (r s : R) :
    u Φ (upperTriangularSubalgebra Φ n R) (triSingle Φ hij.le r) *
      u Φ (upperTriangularSubalgebra Φ n R) (triSingle Φ hij.le s) = 0 := by
  let A := upperTriangularSubalgebra Φ n R
  let E : A := triSingle Φ hij.le (1 : R)
  let X : A := triSingle Φ (le_refl i) r
  let Y : A := triSingle Φ (le_refl j) s
  have hEX : E * X = 0 := triSingle_mul_triSingle_of_ne hij.le (le_refl i) hij.ne.symm 1 r
  have hXE : X * E = triSingle Φ hij.le r := by
    simpa [X, E, one_mul] using triSingle_mul_triSingle_same (Φ := Φ) (le_refl i) hij.le r (1 : R)
  have hEY : E * Y = triSingle Φ hij.le s := by
    simpa [E, Y, one_mul] using triSingle_mul_triSingle_same (Φ := Φ) hij.le (le_refl j) (1 : R) s
  have hYE : Y * E = 0 := triSingle_mul_triSingle_of_ne (le_refl j) hij.le hij.ne.symm s 1
  have huX : u Φ A (triSingle Φ hij.le r) = u Φ A E * u Φ A X + u Φ A X * u Φ A E := by
    rw [← u_jordanMul, hEX, hXE, zero_add]
  have huY : u Φ A (triSingle Φ hij.le s) = u Φ A E * u Φ A Y + u Φ A Y * u Φ A E := by
    rw [← u_jordanMul, hEY, hYE, add_zero]
  have hEXE : u Φ A E * u Φ A X * u Φ A E = 0 := by
    rw [u_mul_mul_self, hEX, zero_mul, map_zero]
  have hEYE : u Φ A E * u Φ A Y * u Φ A E = 0 := by
    rw [u_mul_mul_self, hEY, triSingle_mul_triSingle_of_ne hij.le hij.le hij.ne.symm s 1,
      map_zero]
  have hEE : u Φ A E * u Φ A E = 0 := by
    rw [u_mul_self, triSingle_mul_triSingle_of_ne hij.le hij.le hij.ne.symm 1 1, map_zero]
  have hXY : u Φ A X * u Φ A Y = 0 := by
    have hXid : diagIdem Φ R i * X * diagIdem Φ R i = X := by
      dsimp only [X]; rw [diagIdem_mul_triSingle_same, triSingle_mul_diagIdem_same]
    have hYid : diagIdem Φ R j * Y * diagIdem Φ R j = Y := by
      dsimp only [Y]; rw [diagIdem_mul_triSingle_same, triSingle_mul_diagIdem_same]
    have hid0 : u Φ A (diagIdem Φ R i) * u Φ A (diagIdem Φ R j) = 0 :=
      (u Φ A).map_idempotent_mul_zero (diagIdem_mul_diagIdem_same i)
        (diagIdem_mul_diagIdem_of_ne hij.ne) (diagIdem_mul_diagIdem_of_ne hij.ne.symm)
    have hprod : u Φ A X * u Φ A Y =
        (u Φ A (diagIdem Φ R i) * u Φ A X) *
          (u Φ A (diagIdem Φ R i) * u Φ A (diagIdem Φ R j)) *
          (u Φ A Y * u Φ A (diagIdem Φ R j)) := by
      conv_lhs => rw [← hXid, ← hYid]
      rw [← u_mul_mul_self, ← u_mul_mul_self]
      noncomm_ring
    rw [hprod, hid0, mul_zero, zero_mul]
  rw [huX, huY]
  calc
    (u Φ A E * u Φ A X + u Φ A X * u Φ A E) * (u Φ A E * u Φ A Y + u Φ A Y * u Φ A E)
      = (u Φ A E * u Φ A X * u Φ A E) * u Φ A Y +
          u Φ A E * (u Φ A X * u Φ A Y) * u Φ A E +
          u Φ A X * (u Φ A E * u Φ A E) * u Φ A Y +
          u Φ A X * (u Φ A E * u Φ A Y * u Φ A E) := by noncomm_ring
    _ = 0 := by rw [hEXE, hXY, hEE, hEYE]; simp

/-- Positive-root vanishing in `U(T_n(R))`: if `\alpha, \beta \in \Delta` satisfy
`\alpha + \beta \notin \Delta \cup \{0\}`, then `u(a) u(b) = 0` for all `a \in A_\alpha` and
`b \in A_\beta` in `U(T_n(R))`. -/
theorem u_rootPiece_mul_u_rootPiece_eq_zero {Φ n R : Type*} [CommRing Φ] [Fintype n]
    [LinearOrder n] [Ring R] [Algebra Φ R] {α β : n → ℤ} (hα : α ∈ positiveRoots n)
    (hβ : β ∈ positiveRoots n) (hsum : α + β ∉ positiveRoots n ∪ ({0} : Set (n → ℤ)))
    {a b : upperTriangularSubalgebra Φ n R} (ha : a ∈ rootPiece Φ n R α)
    (hb : b ∈ rootPiece Φ n R β) :
    u Φ (upperTriangularSubalgebra Φ n R) a * u Φ (upperTriangularSubalgebra Φ n R) b = 0 := by
  let A := upperTriangularSubalgebra Φ n R
  rcases mem_positiveRoots.mp hα with ⟨i, j, hij, rfl⟩
  rcases mem_positiveRoots.mp hβ with ⟨p, q, hpq, rfl⟩
  have hne_sum := mt (add_mem_positiveRoots_union_zero_iff hij hpq).mpr hsum
  rw [not_or] at hne_sum
  rcases hne_sum with ⟨hjp, hqi⟩
  rw [rootPiece_rootWeight_of_ne hij.ne, peircePiece_of_le hij.le] at ha
  rw [rootPiece_rootWeight_of_ne hpq.ne, peircePiece_of_le hpq.le] at hb
  rcases ha with ⟨r, rfl⟩; rcases hb with ⟨s, rfl⟩
  by_cases heq : i = p ∧ j = q
  · rcases heq with ⟨rfl, rfl⟩; exact u_rootPiece_mul_self_eq_zero hij r s
  · let t : n := if i ≠ p then i else j
    let e : A := diagIdem Φ R t
    let a' : A := triSingle Φ hij.le r
    let b' : A := triSingle Φ hpq.le s
    have hab : a' * b' = 0 := triSingle_mul_triSingle_of_ne hij.le hpq.le hjp r s
    have hba : b' * a' = 0 := triSingle_mul_triSingle_of_ne hpq.le hij.le hqi s r
    have hcenter := (Subalgebra.mem_center_iff (R := Φ)).mp
      (u_mul_mem_center_of_mul_eq_zero hab hba) (u Φ A e)
    have hea : e * a' + a' * e = a' := by
      dsimp only [e, t, a']
      split_ifs with hip
      · rw [diagIdem_mul_triSingle_same, triSingle_mul_diagIdem_of_ne hij.le hij.ne.symm, add_zero]
      · rw [diagIdem_mul_triSingle_of_ne hij.ne.symm hij.le, triSingle_mul_diagIdem_same, zero_add]
    have heae : e * a' * e = 0 := by
      dsimp only [e, t, a']
      split_ifs with hip
      · rw [diagIdem_mul_triSingle_same, triSingle_mul_diagIdem_of_ne hij.le hij.ne.symm]
      · rw [diagIdem_mul_triSingle_of_ne hij.ne.symm hij.le, zero_mul]
    have heb : e * b' = 0 := by
      dsimp only [e, t, b']
      split_ifs with hip
      · exact diagIdem_mul_triSingle_of_ne hip hpq.le s
      · exact diagIdem_mul_triSingle_of_ne hjp hpq.le s
    have hbe : b' * e = 0 := by
      dsimp only [e, t, b']
      split_ifs with hip
      · exact triSingle_mul_diagIdem_of_ne hpq.le hqi s
      · exact triSingle_mul_diagIdem_of_ne hpq.le (fun h ↦ heq ⟨not_ne_iff.mp hip, h.symm⟩) s
    let D := innerDeriv (u Φ A e)
    have hDuv : D (u Φ A a' * u Φ A b') = 0 := sub_eq_zero.mpr hcenter
    have hD2a : D (D (u Φ A a')) = u Φ A a' := by
      change innerDeriv (u Φ A e) (innerDeriv (u Φ A e) (u Φ A a')) = u Φ A a'
      rw [innerDeriv_two_u_of_idem (diagIdem_mul_diagIdem_same t) a', hea, heae, map_zero,
        add_zero, sub_zero]
    have hD2b : D (D (u Φ A b')) = 0 := by
      change innerDeriv (u Φ A e) (innerDeriv (u Φ A e) (u Φ A b')) = 0
      rw [innerDeriv_two_u_of_idem (diagIdem_mul_diagIdem_same t) b', heb, hbe, add_zero, zero_mul,
        map_zero, add_zero, sub_zero]
    have hEq1 : u Φ A a' * u Φ A b' + (D (u Φ A a') * D (u Φ A b') +
        D (u Φ A a') * D (u Φ A b')) = 0 := by
      have h0 : D (D (u Φ A a' * u Φ A b')) = 0 := by rw [hDuv, map_zero]
      rw [innerDeriv_two_mul, hD2a, hD2b, mul_zero, add_zero] at h0; exact h0
    have hD2_DD : D (D (D (u Φ A a') * D (u Φ A b'))) = D (u Φ A a') * D (u Φ A b') := by
      have hD3a : D (D (D (u Φ A a'))) = D (u Φ A a') := by rw [hD2a]
      have hD3b : D (D (D (u Φ A b'))) = 0 := by rw [hD2b, map_zero]
      rw [innerDeriv_two_mul, hD3a, hD3b, hD2a, hD2b]; noncomm_ring
    have hEq2 : D (u Φ A a') * D (u Φ A b') + D (u Φ A a') * D (u Φ A b') = 0 := by
      have h0 := congrArg (fun z ↦ D (D z)) hEq1
      simp only [map_add] at h0
      rw [hDuv, map_zero, map_zero, hD2_DD, zero_add] at h0; exact h0
    rw [hEq2, add_zero] at hEq1; exact hEq1

end Lemma1

/-! ### 2. The subalgebra `U^0(A)` and Lemma 2 -/

section UZeroSubalgebra

/-- The non-unital `Φ`-subalgebra `U^0(A) = \langle u(A^0) \rangle` generated by `u(T_n^0(R))`
inside `U(T_n(R))`. -/
def uZeroSubalgebra (Φ n R : Type*) [CommRing Φ] [Fintype n] [LinearOrder n]
    [Ring R] [Algebra Φ R] :
    NonUnitalSubalgebra Φ (UniversalSpecialEnvelope Φ (upperTriangularSubalgebra Φ n R)) :=
  NonUnitalAlgebra.adjoin Φ
    (u Φ (upperTriangularSubalgebra Φ n R) '' (triZeroSubalgebra Φ n R))

/-- Explicit definition of `Papers.arxiv_2509_17090.uZeroSubalgebra`. -/
theorem uZeroSubalgebra_def (Φ n R : Type*) [CommRing Φ] [Fintype n] [LinearOrder n]
    [Ring R] [Algebra Φ R] :
    uZeroSubalgebra Φ n R = NonUnitalAlgebra.adjoin Φ
      (u Φ (upperTriangularSubalgebra Φ n R) '' (triZeroSubalgebra Φ n R)) := rfl

section Basic
variable {Φ n R : Type*} [CommRing Φ] [Fintype n] [LinearOrder n] [Ring R] [Algebra Φ R]

/-- Membership characterization for `Papers.arxiv_2509_17090.uZeroSubalgebra`. -/
theorem mem_uZeroSubalgebra_iff
    {x : UniversalSpecialEnvelope Φ (upperTriangularSubalgebra Φ n R)} :
    x ∈ uZeroSubalgebra Φ n R ↔
      x ∈ NonUnitalAlgebra.adjoin Φ
        (u Φ (upperTriangularSubalgebra Φ n R) '' (triZeroSubalgebra Φ n R)) := Iff.rfl

/-- Every element `a ∈ T_n^0(R)` satisfies `u a ∈ U^0(A)`. -/
theorem u_mem_uZeroSubalgebra {a : upperTriangularSubalgebra Φ n R}
    (ha : a ∈ triZeroSubalgebra Φ n R) :
    u Φ (upperTriangularSubalgebra Φ n R) a ∈ uZeroSubalgebra Φ n R :=
  NonUnitalAlgebra.subset_adjoin Φ ⟨a, ha, rfl⟩

/-- `u 1 ∈ U^0(A)`. -/
theorem u_one_mem_uZeroSubalgebra :
    u Φ (upperTriangularSubalgebra Φ n R) 1 ∈ uZeroSubalgebra Φ n R :=
  u_mem_uZeroSubalgebra (triZeroSubalgebra Φ n R).one_mem

/-- `U^0(A) ≤ U(A)` as non-unital subalgebras of `UniversalSpecialEnvelope Φ (T_n(R))`. -/
theorem uZeroSubalgebra_le_uSubalgebra :
    uZeroSubalgebra Φ n R ≤ uSubalgebra Φ (upperTriangularSubalgebra Φ n R) :=
  NonUnitalAlgebra.adjoin_le fun _ ⟨a, _, ha⟩ ↦ ha ▸ u_mem_uSubalgebra a

private theorem adjoin_range_uZeroSubalgebra :
    NonUnitalAlgebra.adjoin Φ (Set.range fun a : triZeroSubalgebra Φ n R ↦
      (⟨u Φ _ a.1, u_mem_uZeroSubalgebra a.2⟩ : uZeroSubalgebra Φ n R)) = ⊤ := by
  rw [eq_top_iff]; rintro ⟨x, hx⟩ -
  suffices h : ∀ y (hy : y ∈ NonUnitalAlgebra.adjoin Φ
      (u Φ (upperTriangularSubalgebra Φ n R) '' (triZeroSubalgebra Φ n R))),
      (⟨y, hy⟩ : uZeroSubalgebra Φ n R) ∈ NonUnitalAlgebra.adjoin Φ
        (Set.range fun a : triZeroSubalgebra Φ n R ↦
          (⟨u Φ _ a.1, u_mem_uZeroSubalgebra a.2⟩ : uZeroSubalgebra Φ n R)) from
    h x (mem_uZeroSubalgebra_iff.mp hx)
  intro y hy
  induction hy using NonUnitalAlgebra.adjoin_induction with
  | mem _ hu =>
    rcases hu with ⟨a, ha, rfl⟩
    exact NonUnitalAlgebra.subset_adjoin Φ ⟨⟨a, ha⟩, rfl⟩
  | add _ _ _ _ ih1 ih2 => exact add_mem ih1 ih2
  | zero => exact zero_mem _
  | mul _ _ _ _ ih1 ih2 => exact mul_mem ih1 ih2
  | smul r _ _ ih => exact SMulMemClass.smul_mem r ih

/-- Two `NonUnitalAlgHom`s out of `uZeroSubalgebra Φ n R` agree when they agree on `u(A^0)`. -/
theorem uZeroSubalgebra_hom_ext {C : Type*} [NonUnitalNonAssocRing C] [Module Φ C]
    {ψ₁ ψ₂ : uZeroSubalgebra Φ n R →ₙₐ[Φ] C}
    (h : ∀ a : triZeroSubalgebra Φ n R,
      ψ₁ ⟨u Φ (upperTriangularSubalgebra Φ n R) a.1, u_mem_uZeroSubalgebra a.2⟩ =
        ψ₂ ⟨u Φ (upperTriangularSubalgebra Φ n R) a.1, u_mem_uZeroSubalgebra a.2⟩) :
    ψ₁ = ψ₂ := by
  refine NonUnitalAlgHom.ext fun x ↦ ?_
  have hx : x ∈ NonUnitalAlgebra.adjoin Φ (Set.range fun a : triZeroSubalgebra Φ n R ↦
      (⟨u Φ _ a.1, u_mem_uZeroSubalgebra a.2⟩ : uZeroSubalgebra Φ n R)) := by
    rw [adjoin_range_uZeroSubalgebra]; trivial
  induction hx using NonUnitalAlgebra.adjoin_induction with
  | mem _ hu => rcases hu with ⟨a, rfl⟩; exact h a
  | add _ _ _ _ ih1 ih2 => rw [map_add, map_add, ih1, ih2]
  | zero => exact (map_zero ψ₁).trans (map_zero ψ₂).symm
  | mul _ _ _ _ ih1 ih2 => rw [map_mul, map_mul, ih1, ih2]
  | smul _ _ _ ih => rw [NonUnitalAlgHom.map_smul, NonUnitalAlgHom.map_smul, ih]

/-- `uZeroSubalgebra Φ n R` is closed under `star`. -/
theorem star_mem_uZeroSubalgebra
    {x : UniversalSpecialEnvelope Φ (upperTriangularSubalgebra Φ n R)}
    (hx : x ∈ uZeroSubalgebra Φ n R) : star x ∈ uZeroSubalgebra Φ n R := by
  rw [mem_uZeroSubalgebra_iff] at hx
  induction hx using NonUnitalAlgebra.adjoin_induction with
  | mem _ hu => rcases hu with ⟨a, ha, rfl⟩; rw [star_u]; exact u_mem_uZeroSubalgebra ha
  | add _ _ _ _ ih1 ih2 => rw [star_add]; exact add_mem ih1 ih2
  | zero => rw [star_zero]; exact zero_mem _
  | mul _ _ _ _ ih1 ih2 => rw [star_mul]; exact mul_mem ih2 ih1
  | smul r _ _ ih => rw [UniversalSpecialEnvelope.star_smul]; exact SMulMemClass.smul_mem r ih

/-- `u 1` is a left identity on `uZeroSubalgebra Φ n R`. -/
theorem u_one_mul_mem_uZero
    {x : UniversalSpecialEnvelope Φ (upperTriangularSubalgebra Φ n R)}
    (hx : x ∈ uZeroSubalgebra Φ n R) :
    u Φ (upperTriangularSubalgebra Φ n R) 1 * x = x :=
  u_one_mul_mem (uZeroSubalgebra_le_uSubalgebra hx)

/-- `u 1` is a right identity on `uZeroSubalgebra Φ n R`. -/
theorem mul_u_one_mem_uZero
    {x : UniversalSpecialEnvelope Φ (upperTriangularSubalgebra Φ n R)}
    (hx : x ∈ uZeroSubalgebra Φ n R) :
    x * u Φ (upperTriangularSubalgebra Φ n R) 1 = x :=
  mul_u_one_mem (uZeroSubalgebra_le_uSubalgebra hx)

end Basic

section Lemma2

/-- Canonical generators of `T_n^0(R)` as a `Φ`-module: diagonal idempotents `e_i` and
strictly upper-triangular matrix units `e_{ij}(r)` (`i < j`). -/
inductive TriZeroGen (n R : Type*) [LinearOrder n] : Type _
  | diag (i : n) : TriZeroGen n R
  | strict {i j : n} (hij : i < j) (r : R) : TriZeroGen n R

namespace TriZeroGen

/-- The element of `T_n^0(R)` represented by a `TriZeroGen`. -/
def val (Φ : Type*) {n R : Type*} [CommRing Φ] [Fintype n] [LinearOrder n]
    [Ring R] [Algebra Φ R] : TriZeroGen n R → triZeroSubalgebra Φ n R
  | .diag i => ⟨diagIdem Φ R i, diagIdem_mem_triZeroSubalgebra i⟩
  | .strict hij r => ⟨triSingle Φ hij.le r, triSingle_mem_triZeroSubalgebra_of_lt hij r⟩

@[simp, grind =]
theorem val_diag (Φ : Type*) {n R : Type*} [CommRing Φ] [Fintype n] [LinearOrder n]
    [Ring R] [Algebra Φ R] (i : n) :
    ((diag i : TriZeroGen n R).val Φ : upperTriangularSubalgebra Φ n R) = diagIdem Φ R i := rfl

@[simp, grind =]
theorem val_strict (Φ : Type*) {n R : Type*} [CommRing Φ] [Fintype n] [LinearOrder n]
    [Ring R] [Algebra Φ R] {i j : n} (hij : i < j) (r : R) :
    ((strict hij r : TriZeroGen n R).val Φ : upperTriangularSubalgebra Φ n R) =
      triSingle Φ hij.le r := rfl

/-- Predicate distinguishing strictly upper-triangular generators from diagonal idempotents. -/
def IsStrict {n R : Type*} [LinearOrder n] : TriZeroGen n R → Prop
  | .diag _ => False
  | .strict _ _ => True

@[simp] theorem isStrict_diag {n R : Type*} [LinearOrder n] (i : n) :
    (diag i : TriZeroGen n R).IsStrict ↔ False := Iff.rfl

@[simp] theorem isStrict_strict {n R : Type*} [LinearOrder n] {i j : n} (hij : i < j)
    (r : R) : (strict hij r : TriZeroGen n R).IsStrict ↔ True := Iff.rfl

end TriZeroGen

private lemma coe_sum_triZero {Φ n R : Type*} [CommRing Φ] [Fintype n] [LinearOrder n]
    [Ring R] [Algebra Φ R] {ι : Type*} (s : Finset ι) (g : ι → triZeroSubalgebra Φ n R) :
    ((∑ i ∈ s, g i : triZeroSubalgebra Φ n R) : upperTriangularSubalgebra Φ n R) =
      ∑ i ∈ s, (g i : upperTriangularSubalgebra Φ n R) :=
  map_sum (triZeroSubalgebra Φ n R).val g s

/-- `T_n^0(R)` is spanned as a `Φ`-module by the `TriZeroGen` generators. -/
theorem span_range_triZeroGen_eq_top {Φ n R : Type*} [CommRing Φ] [Fintype n] [LinearOrder n]
    [Ring R] [Algebra Φ R] :
    Submodule.span Φ (Set.range (TriZeroGen.val Φ (n := n) (R := R))) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨a, ha⟩ -
  rcases triZeroSubalgebra_eq_diagPhi_add_strictUpper.mp ha with ⟨d, ⟨f, hf⟩, s, hs, rfl⟩
  have ha_eq : (⟨d + s, ha⟩ : triZeroSubalgebra Φ n R) =
      (∑ i : n, f i • (TriZeroGen.diag i : TriZeroGen n R).val Φ) +
        ∑ i : n, ∑ j : n, if h : i < j then
          (TriZeroGen.strict h (s.1 i j) : TriZeroGen n R).val Φ else 0 := by
    apply Subtype.ext; change d + s = _
    conv_lhs => rw [diagPhiSubalgebra_eq_sum_diagIdem hf, strictUpperIdeal_eq_sum_triSingle hs]
    rw [Subalgebra.coe_add, coe_sum_triZero, coe_sum_triZero]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Subalgebra.coe_smul, TriZeroGen.val_diag]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [coe_sum_triZero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> rfl
  rw [ha_eq]
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
    (Submodule.subset_span ⟨.diag i, rfl⟩)) (Submodule.sum_mem _ fun i _ ↦
      Submodule.sum_mem _ fun j _ ↦ ?_)
  split_ifs
  · exact Submodule.subset_span ⟨.strict _ _, rfl⟩
  · exact Submodule.zero_mem _

/-- The `Φ`-submodule `u(A^0)^3` spanned by triple products of elements of `u(T_n^0(R))`. -/
def uTriZeroTripleSubmodule (Φ n R : Type*) [CommRing Φ] [Fintype n] [LinearOrder n]
    [Ring R] [Algebra Φ R] :
    Submodule Φ (UniversalSpecialEnvelope Φ (upperTriangularSubalgebra Φ n R)) :=
  Submodule.span Φ
    {x | ∃ a b c : triZeroSubalgebra Φ n R,
      x = u Φ (upperTriangularSubalgebra Φ n R) a.1 *
        u Φ (upperTriangularSubalgebra Φ n R) b.1 *
        u Φ (upperTriangularSubalgebra Φ n R) c.1}

/-- Explicit characterization of `Papers.arxiv_2509_17090.uTriZeroTripleSubmodule`. -/
theorem uTriZeroTripleSubmodule_def (Φ n R : Type*) [CommRing Φ] [Fintype n] [LinearOrder n]
    [Ring R] [Algebra Φ R] :
    uTriZeroTripleSubmodule Φ n R = Submodule.span Φ
      {x | ∃ a b c : triZeroSubalgebra Φ n R,
        x = u Φ (upperTriangularSubalgebra Φ n R) a.1 *
          u Φ (upperTriangularSubalgebra Φ n R) b.1 *
          u Φ (upperTriangularSubalgebra Φ n R) c.1} := rfl

section TripleProofHelpers
variable {Φ n R : Type*} [CommRing Φ] [Fintype n] [LinearOrder n] [Ring R] [Algebra Φ R]

/-- A `Φ`-submodule containing all triple products of `TriZeroGen` images contains all triple
products `u(a) u(b) u(c)` with `a, b, c ∈ T_n^0(R)`. -/
theorem triple_u_mem_of_gen
    {S : Submodule Φ (UniversalSpecialEnvelope Φ (upperTriangularSubalgebra Φ n R))}
    (hgen : ∀ g₁ g₂ g₃ : TriZeroGen n R,
      u Φ _ (g₁.val Φ).1 * u Φ _ (g₂.val Φ).1 * u Φ _ (g₃.val Φ).1 ∈ S)
    (a b c : triZeroSubalgebra Φ n R) :
    u Φ _ a.1 * u Φ _ b.1 * u Φ _ c.1 ∈ S := by
  have hmem : ∀ x : triZeroSubalgebra Φ n R,
      x ∈ Submodule.span Φ (Set.range (TriZeroGen.val Φ (n := n) (R := R))) := fun x ↦ by
    rw [span_range_triZeroGen_eq_top]; trivial
  have h1 : ∀ (g₁ g₂ : TriZeroGen n R) (c' : triZeroSubalgebra Φ n R),
      u Φ _ (g₁.val Φ).1 * u Φ _ (g₂.val Φ).1 * u Φ _ c'.1 ∈ S := fun g₁ g₂ c' ↦ by
    induction hmem c' using Submodule.span_induction with
    | mem _ hc => rcases hc with ⟨g₃, rfl⟩; exact hgen g₁ g₂ g₃
    | zero => simp
    | add _ _ _ _ ih1 ih2 =>
      rw [Subalgebra.coe_add, map_add, mul_add]; exact S.add_mem ih1 ih2
    | smul r _ _ ih =>
      rw [Subalgebra.coe_smul, map_smul, mul_smul_comm]; exact S.smul_mem r ih
  have h2 : ∀ (g₁ : TriZeroGen n R) (b' c' : triZeroSubalgebra Φ n R),
      u Φ _ (g₁.val Φ).1 * u Φ _ b'.1 * u Φ _ c'.1 ∈ S := fun g₁ b' c' ↦ by
    induction hmem b' using Submodule.span_induction with
    | mem _ hb => rcases hb with ⟨g₂, rfl⟩; exact h1 g₁ g₂ c'
    | zero => simp
    | add _ _ _ _ ih1 ih2 =>
      rw [Subalgebra.coe_add, map_add, mul_add, add_mul]; exact S.add_mem ih1 ih2
    | smul r _ _ ih =>
      rw [Subalgebra.coe_smul, map_smul, mul_smul_comm, smul_mul_assoc]; exact S.smul_mem r ih
  induction hmem a using Submodule.span_induction with
  | mem _ ha => rcases ha with ⟨g₁, rfl⟩; exact h2 g₁ b c
  | zero => simp
  | add _ _ _ _ ih1 ih2 =>
    rw [Subalgebra.coe_add, map_add, add_mul, add_mul]; exact S.add_mem ih1 ih2
  | smul r _ _ ih =>
    rw [Subalgebra.coe_smul, map_smul, smul_mul_assoc, smul_mul_assoc]; exact S.smul_mem r ih

private lemma u_triple_mem_tripleSpan (a b c : triZeroSubalgebra Φ n R) :
    u Φ _ a.1 * u Φ _ b.1 * u Φ _ c.1 ∈ uTriZeroTripleSubmodule Φ n R := by
  rw [uTriZeroTripleSubmodule_def]; exact Submodule.subset_span ⟨a, b, c, rfl⟩

private lemma mem_triple_iff_of_add
    {x y : UniversalSpecialEnvelope Φ (upperTriangularSubalgebra Φ n R)}
    (h : x + y ∈ uTriZeroTripleSubmodule Φ n R) :
    x ∈ uTriZeroTripleSubmodule Φ n R ↔ y ∈ uTriZeroTripleSubmodule Φ n R :=
  ⟨fun hx ↦ by simpa using (uTriZeroTripleSubmodule Φ n R).sub_mem h hx,
    fun hy ↦ by simpa using (uTriZeroTripleSubmodule Φ n R).sub_mem h hy⟩

private lemma quad_swap_12 (a b c d : triZeroSubalgebra Φ n R) :
    u Φ _ a.1 * u Φ _ b.1 * u Φ _ c.1 * u Φ _ d.1 ∈ uTriZeroTripleSubmodule Φ n R ↔
      u Φ _ b.1 * u Φ _ a.1 * u Φ _ c.1 * u Φ _ d.1 ∈ uTriZeroTripleSubmodule Φ n R :=
  mem_triple_iff_of_add <| by
    have heq : u Φ _ a.1 * u Φ _ b.1 * u Φ _ c.1 * u Φ _ d.1 +
        u Φ _ b.1 * u Φ _ a.1 * u Φ _ c.1 * u Φ _ d.1 =
        u Φ _ (a * b + b * a).1 * u Φ _ c.1 * u Φ _ d.1 := by
      rw [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_mul, u_jordanMul]; noncomm_ring
    rw [heq]; exact u_triple_mem_tripleSpan (a * b + b * a) c d

private lemma quad_swap_23 (a b c d : triZeroSubalgebra Φ n R) :
    u Φ _ a.1 * u Φ _ b.1 * u Φ _ c.1 * u Φ _ d.1 ∈ uTriZeroTripleSubmodule Φ n R ↔
      u Φ _ a.1 * u Φ _ c.1 * u Φ _ b.1 * u Φ _ d.1 ∈ uTriZeroTripleSubmodule Φ n R :=
  mem_triple_iff_of_add <| by
    have heq : u Φ _ a.1 * u Φ _ b.1 * u Φ _ c.1 * u Φ _ d.1 +
        u Φ _ a.1 * u Φ _ c.1 * u Φ _ b.1 * u Φ _ d.1 =
        u Φ _ a.1 * u Φ _ (b * c + c * b).1 * u Φ _ d.1 := by
      rw [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_mul, u_jordanMul]; noncomm_ring
    rw [heq]; exact u_triple_mem_tripleSpan a (b * c + c * b) d

private lemma quad_swap_34 (a b c d : triZeroSubalgebra Φ n R) :
    u Φ _ a.1 * u Φ _ b.1 * u Φ _ c.1 * u Φ _ d.1 ∈ uTriZeroTripleSubmodule Φ n R ↔
      u Φ _ a.1 * u Φ _ b.1 * u Φ _ d.1 * u Φ _ c.1 ∈ uTriZeroTripleSubmodule Φ n R :=
  mem_triple_iff_of_add <| by
    have heq : u Φ _ a.1 * u Φ _ b.1 * u Φ _ c.1 * u Φ _ d.1 +
        u Φ _ a.1 * u Φ _ b.1 * u Φ _ d.1 * u Φ _ c.1 =
        u Φ _ a.1 * u Φ _ b.1 * u Φ _ (c * d + d * c).1 := by
      rw [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_mul, u_jordanMul]; noncomm_ring
    rw [heq]; exact u_triple_mem_tripleSpan a b (c * d + d * c)

private lemma u_strict_triple_zero {i₁ j₁ i₂ j₂ i₃ j₃ : n}
    (h₁ : i₁ < j₁) (h₂ : i₂ < j₂) (h₃ : i₃ < j₃) (r₁ r₂ r₃ : R) :
    u Φ _ (triSingle Φ h₁.le r₁) * u Φ _ (triSingle Φ h₂.le r₂) = 0 ∨
    u Φ _ (triSingle Φ h₁.le r₁) * u Φ _ (triSingle Φ h₃.le r₃) = 0 ∨
    u Φ _ (triSingle Φ h₂.le r₂) * u Φ _ (triSingle Φ h₃.le r₃) = 0 := by
  have hm := fun {u₁ v₁ u₂ v₂} (hu : u₁ < v₁) (hv : u₂ < v₂) s₁ s₂ hnot ↦
    u_rootPiece_mul_u_rootPiece_eq_zero (Φ := Φ) (n := n) (R := R) ⟨u₁, v₁, hu, rfl⟩
      ⟨u₂, v₂, hv, rfl⟩ hnot (peircePiece_le_rootPiece u₁ v₁ (triSingle_mem_peircePiece hu.le s₁))
      (peircePiece_le_rootPiece u₂ v₂ (triSingle_mem_peircePiece hv.le s₂))
  by_cases h12 : rootWeight i₁ j₁ + rootWeight i₂ j₂ ∈ positiveRoots n ∪ ({0} : Set (n → ℤ))
  · by_cases h13 : rootWeight i₁ j₁ + rootWeight i₃ j₃ ∈ positiveRoots n ∪ ({0} : Set (n → ℤ))
    · by_cases h23 : rootWeight i₂ j₂ + rootWeight i₃ j₃ ∈ positiveRoots n ∪ ({0} : Set (n → ℤ))
      · exfalso
        rw [add_mem_positiveRoots_union_zero_iff h₁ h₂] at h12
        rw [add_mem_positiveRoots_union_zero_iff h₁ h₃] at h13
        rw [add_mem_positiveRoots_union_zero_iff h₂ h₃] at h23
        rcases h12 with rfl | rfl <;> rcases h13 with rfl | rfl <;> rcases h23 with rfl | rfl <;>
          first | exact lt_irrefl _ h₁ | exact lt_irrefl _ h₂ | exact lt_irrefl _ h₃ |
            exact lt_irrefl _ ((h₁.trans h₂).trans h₃) |
            exact lt_irrefl _ ((h₂.trans h₁).trans h₃)
      · exact Or.inr (Or.inr (hm h₂ h₃ r₂ r₃ h23))
    · exact Or.inr (Or.inl (hm h₁ h₃ r₁ r₃ h13))
  · exact Or.inl (hm h₁ h₂ r₁ r₂ h12)
/-- In `UniversalSpecialEnvelope Φ (T_n(R))`, `u(e_i)^2 = u(e_i)`. -/
theorem u_diagIdem_mul_self (i : n) :
    u Φ (upperTriangularSubalgebra Φ n R) (diagIdem Φ R i) *
      u Φ (upperTriangularSubalgebra Φ n R) (diagIdem Φ R i) =
      u Φ (upperTriangularSubalgebra Φ n R) (diagIdem Φ R i) := by
  rw [u_mul_self, diagIdem_mul_diagIdem_same]

/-- In `UniversalSpecialEnvelope Φ (T_n(R))`, `u(e_i) * u(e_j) = 0` for `i ≠ j`. -/
theorem u_diagIdem_mul_of_ne {i j : n} (hij : i ≠ j) :
    u Φ (upperTriangularSubalgebra Φ n R) (diagIdem Φ R i) *
      u Φ (upperTriangularSubalgebra Φ n R) (diagIdem Φ R j) = 0 :=
  (u Φ _).map_idempotent_mul_zero (diagIdem_mul_diagIdem_same i)
    (diagIdem_mul_diagIdem_of_ne hij) (diagIdem_mul_diagIdem_of_ne hij.symm)

/-- In `UniversalSpecialEnvelope Φ (T_n(R))`, `u(e_a) * (u(e_b) * z) = 0` when `a ≠ b`. -/
theorem u_diagIdem_mul_mul_of_ne {a b : n} (hab : a ≠ b)
    (z : UniversalSpecialEnvelope Φ (upperTriangularSubalgebra Φ n R)) :
    u Φ (upperTriangularSubalgebra Φ n R) (diagIdem Φ R a) *
      (u Φ (upperTriangularSubalgebra Φ n R) (diagIdem Φ R b) * z) = 0 := by
  rw [← mul_assoc, u_diagIdem_mul_of_ne hab, zero_mul]

private lemma u_diag_diag_quad_mem (i j : n) (c d : triZeroSubalgebra Φ n R) :
    u Φ _ (diagIdem Φ R i) * u Φ _ (diagIdem Φ R j) * u Φ _ c.1 * u Φ _ d.1 ∈
      uTriZeroTripleSubmodule Φ n R := by
  by_cases hij : i = j
  · subst hij; rw [u_diagIdem_mul_self]
    exact u_triple_mem_tripleSpan ⟨diagIdem Φ R i, diagIdem_mem_triZeroSubalgebra i⟩ c d
  · rw [u_diagIdem_mul_of_ne hij, zero_mul, zero_mul]; exact Submodule.zero_mem _

private lemma u_strict_triple_quad_mem {i₁ j₁ i₂ j₂ i₃ j₃ : n}
    (h₁ : i₁ < j₁) (h₂ : i₂ < j₂) (h₃ : i₃ < j₃) (r₁ r₂ r₃ : R)
    (d : triZeroSubalgebra Φ n R) :
    u Φ _ (triSingle Φ h₁.le r₁) * u Φ _ (triSingle Φ h₂.le r₂) *
      u Φ _ (triSingle Φ h₃.le r₃) * u Φ _ d.1 ∈ uTriZeroTripleSubmodule Φ n R := by
  rcases u_strict_triple_zero (Φ := Φ) h₁ h₂ h₃ r₁ r₂ r₃ with h12 | h13 | h23
  · simp [h12]
  · let g₁ := (TriZeroGen.strict h₁ r₁).val Φ
    let g₂ := (TriZeroGen.strict h₂ r₂).val Φ
    let g₃ := (TriZeroGen.strict h₃ r₃).val Φ
    change u Φ _ g₁.1 * u Φ _ g₂.1 * u Φ _ g₃.1 * u Φ _ d.1 ∈ uTriZeroTripleSubmodule Φ n R
    rw [quad_swap_23 g₁ g₂ g₃ d]; simp [g₁, g₃, h13]
  · rw [mul_assoc (u Φ _ (triSingle Φ h₁.le r₁)), h23, mul_zero, zero_mul]
    exact Submodule.zero_mem _

private lemma u_diag_any_quad_mem (i : n) (g₂ g₃ g₄ : TriZeroGen n R) :
    u Φ _ (diagIdem Φ R i) * u Φ _ (g₂.val Φ).1 * u Φ _ (g₃.val Φ).1 * u Φ _ (g₄.val Φ).1 ∈
      uTriZeroTripleSubmodule Φ n R := by
  cases g₂ with
  | diag j => exact u_diag_diag_quad_mem i j (g₃.val Φ) (g₄.val Φ)
  | strict h₂ r₂ =>
    change u Φ _ ((TriZeroGen.diag i).val Φ).1 * u Φ _ ((TriZeroGen.strict h₂ r₂).val Φ).1 *
      u Φ _ (g₃.val Φ).1 * u Φ _ (g₄.val Φ).1 ∈ uTriZeroTripleSubmodule Φ n R
    cases g₃ with
    | diag j =>
      rw [quad_swap_23]
      exact u_diag_diag_quad_mem i j ((TriZeroGen.strict h₂ r₂).val Φ) (g₄.val Φ)
    | strict h₃ r₃ =>
      cases g₄ with
      | diag j =>
        rw [quad_swap_34, quad_swap_23]
        exact u_diag_diag_quad_mem i j ((TriZeroGen.strict h₂ r₂).val Φ)
          ((TriZeroGen.strict h₃ r₃).val Φ)
      | strict h₄ r₄ =>
        rw [quad_swap_12, quad_swap_23, quad_swap_34]
        exact u_strict_triple_quad_mem h₂ h₃ h₄ r₂ r₃ r₄ ((TriZeroGen.diag i).val Φ)

private lemma u_quad_gen_mem_tripleSpan (g₁ g₂ g₃ g₄ : TriZeroGen n R) :
    u Φ _ (g₁.val Φ).1 * u Φ _ (g₂.val Φ).1 * u Φ _ (g₃.val Φ).1 * u Φ _ (g₄.val Φ).1 ∈
      uTriZeroTripleSubmodule Φ n R := by
  cases g₁ with
  | diag i₁ => exact u_diag_any_quad_mem i₁ g₂ g₃ g₄
  | strict h₁ r₁ =>
    cases g₂ with
    | diag i₂ => rw [quad_swap_12]; exact u_diag_any_quad_mem i₂ (.strict h₁ r₁) g₃ g₄
    | strict h₂ r₂ =>
      cases g₃ with
      | diag i₃ =>
        rw [quad_swap_23, quad_swap_12]
        exact u_diag_any_quad_mem i₃ (.strict h₁ r₁) (.strict h₂ r₂) g₄
      | strict h₃ r₃ =>
        cases g₄ with
        | diag i₄ =>
          rw [quad_swap_34, quad_swap_23, quad_swap_12]
          exact u_diag_any_quad_mem i₄ (.strict h₁ r₁) (.strict h₂ r₂) (.strict h₃ r₃)
        | strict h₄ r₄ =>
          exact u_strict_triple_quad_mem h₁ h₂ h₃ r₁ r₂ r₃ ((TriZeroGen.strict h₄ r₄).val Φ)

private lemma uTriZeroTripleSubmodule_eq_span_gen :
    uTriZeroTripleSubmodule Φ n R = Submodule.span Φ
      {x | ∃ g₁ g₂ g₃ : TriZeroGen n R,
        x = u Φ _ (g₁.val Φ).1 * u Φ _ (g₂.val Φ).1 * u Φ _ (g₃.val Φ).1} := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rw [uTriZeroTripleSubmodule_def, Submodule.span_le]
    rintro _ ⟨a, b, c, rfl⟩
    exact triple_u_mem_of_gen
      (S := Submodule.span Φ {x | ∃ g₁ g₂ g₃ : TriZeroGen n R,
        x = u Φ _ (g₁.val Φ).1 * u Φ _ (g₂.val Φ).1 * u Φ _ (g₃.val Φ).1})
      (fun g₁ g₂ g₃ ↦ Submodule.subset_span ⟨g₁, g₂, g₃, rfl⟩) a b c
  · rintro _ ⟨g₁, g₂, g₃, rfl⟩
    exact u_triple_mem_tripleSpan (g₁.val Φ) (g₂.val Φ) (g₃.val Φ)

private lemma uTriZeroTripleSubmodule_mul_u
    {x : UniversalSpecialEnvelope Φ (upperTriangularSubalgebra Φ n R)}
    (hx : x ∈ uTriZeroTripleSubmodule Φ n R) (a : triZeroSubalgebra Φ n R) :
    x * u Φ _ a.1 ∈ uTriZeroTripleSubmodule Φ n R := by
  have ha : a ∈ Submodule.span Φ (Set.range (TriZeroGen.val Φ (n := n) (R := R))) := by
    rw [span_range_triZeroGen_eq_top]; trivial
  induction ha using Submodule.span_induction with
  | mem _ ha' =>
    rcases ha' with ⟨g₄, rfl⟩
    rw [uTriZeroTripleSubmodule_eq_span_gen] at hx
    induction hx using Submodule.span_induction with
    | mem _ hx' =>
      rcases hx' with ⟨g₁, g₂, g₃, rfl⟩; exact u_quad_gen_mem_tripleSpan g₁ g₂ g₃ g₄
    | zero => simp
    | add _ _ _ _ ih1 ih2 => rw [add_mul]; exact (uTriZeroTripleSubmodule Φ n R).add_mem ih1 ih2
    | smul r _ _ ih =>
      rw [smul_mul_assoc]; exact (uTriZeroTripleSubmodule Φ n R).smul_mem r ih
  | zero => simp
  | add _ _ _ _ ih1 ih2 =>
    rw [Subalgebra.coe_add, map_add, mul_add]
    exact (uTriZeroTripleSubmodule Φ n R).add_mem ih1 ih2
  | smul r _ _ ih =>
    rw [Subalgebra.coe_smul, map_smul, mul_smul_comm]
    exact (uTriZeroTripleSubmodule Φ n R).smul_mem r ih

private lemma uTriZeroTripleSubmodule_mul_mem
    {x y : UniversalSpecialEnvelope Φ (upperTriangularSubalgebra Φ n R)}
    (hx : x ∈ uTriZeroTripleSubmodule Φ n R) (hy : y ∈ uTriZeroTripleSubmodule Φ n R) :
    x * y ∈ uTriZeroTripleSubmodule Φ n R := by
  rw [uTriZeroTripleSubmodule_def] at hy
  induction hy using Submodule.span_induction with
  | mem _ hz =>
    rcases hz with ⟨a, b, c, rfl⟩; rw [← mul_assoc, ← mul_assoc]
    exact uTriZeroTripleSubmodule_mul_u
      (uTriZeroTripleSubmodule_mul_u (uTriZeroTripleSubmodule_mul_u hx a) b) c
  | zero => simp
  | add _ _ _ _ ih1 ih2 => rw [mul_add]; exact (uTriZeroTripleSubmodule Φ n R).add_mem ih1 ih2
  | smul r _ _ ih => rw [mul_smul_comm]; exact (uTriZeroTripleSubmodule Φ n R).smul_mem r ih

end TripleProofHelpers

/-- Cubic generation of the `T_n^0(R)` envelope subalgebra:
`U^0(T_n(R)) = u(T_n^0(R))^3` as `Φ`-submodules of `U(T_n(R))`. -/
theorem uZeroSubalgebra_toSubmodule_eq_tripleSpan (Φ n R : Type*) [CommRing Φ] [Fintype n]
    [LinearOrder n] [Ring R] [Algebra Φ R] :
    (uZeroSubalgebra Φ n R).toSubmodule = uTriZeroTripleSubmodule Φ n R := by
  let A := upperTriangularSubalgebra Φ n R
  refine le_antisymm ?_ ?_
  · intro x (hx : x ∈ uZeroSubalgebra Φ n R)
    rw [mem_uZeroSubalgebra_iff] at hx
    change x ∈ uTriZeroTripleSubmodule Φ n R
    induction hx using NonUnitalAlgebra.adjoin_induction with
    | mem _ ha =>
      rcases ha with ⟨a, ha, rfl⟩
      have h1 : u Φ A 1 * u Φ A a * u Φ A 1 = u Φ A a := by
        rw [(u Φ A).map_one_mul_apply a, (u Φ A).apply_mul_map_one a]
      rw [← h1]; exact u_triple_mem_tripleSpan (1 : triZeroSubalgebra Φ n R) ⟨a, ha⟩ 1
    | add _ _ _ _ ih1 ih2 => exact (uTriZeroTripleSubmodule Φ n R).add_mem ih1 ih2
    | zero => exact (uTriZeroTripleSubmodule Φ n R).zero_mem
    | mul _ _ _ _ ih1 ih2 => exact uTriZeroTripleSubmodule_mul_mem ih1 ih2
    | smul r _ _ ih => exact (uTriZeroTripleSubmodule Φ n R).smul_mem r ih
  · rw [uTriZeroTripleSubmodule_def, Submodule.span_le]
    rintro x ⟨a, b, c, rfl⟩
    exact (uZeroSubalgebra Φ n R).mul_mem
      ((uZeroSubalgebra Φ n R).mul_mem (u_mem_uZeroSubalgebra a.2) (u_mem_uZeroSubalgebra b.2))
      (u_mem_uZeroSubalgebra c.2)

/-- Every element of `U^0(A)` is a finite sum of triple products `u(a_k) u(b_k) u(c_k)` with
`a_k, b_k, c_k ∈ T_n^0(R)`. -/
theorem eq_sum_u_triple_of_mem_uZeroSubalgebra {Φ n R : Type*} [CommRing Φ] [Fintype n]
    [LinearOrder n] [Ring R] [Algebra Φ R]
    {x : UniversalSpecialEnvelope Φ (upperTriangularSubalgebra Φ n R)}
    (hx : x ∈ uZeroSubalgebra Φ n R) :
    ∃ (m : ℕ) (a b c : Fin m → triZeroSubalgebra Φ n R),
      x = ∑ k : Fin m,
        u Φ (upperTriangularSubalgebra Φ n R) (a k).1 *
          u Φ (upperTriangularSubalgebra Φ n R) (b k).1 *
          u Φ (upperTriangularSubalgebra Φ n R) (c k).1 := by
  have hx' : x ∈ uTriZeroTripleSubmodule Φ n R := by
    rw [← uZeroSubalgebra_toSubmodule_eq_tripleSpan]; exact hx
  clear hx
  rw [uTriZeroTripleSubmodule_def] at hx'
  induction hx' using Submodule.span_induction with
  | mem _ hy => rcases hy with ⟨a, b, c, rfl⟩; exact ⟨1, fun _ ↦ a, fun _ ↦ b, fun _ ↦ c, by simp⟩
  | zero => exact ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, by simp⟩
  | add _ _ _ _ ih1 ih2 =>
    rcases ih1 with ⟨m₁, a₁, b₁, c₁, hx₁⟩; rcases ih2 with ⟨m₂, a₂, b₂, c₂, hx₂⟩
    refine ⟨m₁ + m₂, Fin.append a₁ a₂, Fin.append b₁ b₂, Fin.append c₁ c₂, ?_⟩
    rw [hx₁, hx₂, Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right]
  | smul r _ _ ih =>
    rcases ih with ⟨m, a, b, c, hx₁⟩
    refine ⟨m, fun k ↦ r • a k, b, c, ?_⟩
    rw [hx₁, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Subalgebra.coe_smul, map_smul, smul_mul_assoc, smul_mul_assoc]

/-- For every `x ∈ U^0(A)`, `x + star x` lies in `u(T_n^0(R))`. -/
theorem add_star_mem_u_triZero_of_mem_uZeroSubalgebra {Φ n R : Type*} [CommRing Φ] [Fintype n]
    [LinearOrder n] [Ring R] [Algebra Φ R]
    {x : UniversalSpecialEnvelope Φ (upperTriangularSubalgebra Φ n R)}
    (hx : x ∈ uZeroSubalgebra Φ n R) :
    ∃ a ∈ triZeroSubalgebra Φ n R, x + star x = u Φ (upperTriangularSubalgebra Φ n R) a := by
  obtain ⟨m, a, b, c, rfl⟩ := eq_sum_u_triple_of_mem_uZeroSubalgebra hx
  refine ⟨∑ k : Fin m, ((a k).1 * (b k).1 * (c k).1 + (c k).1 * (b k).1 * (a k).1),
    (triZeroSubalgebra Φ n R).sum_mem fun k _ ↦
      (triZeroSubalgebra Φ n R).add_mem (mul_mem (mul_mem (a k).2 (b k).2) (c k).2)
        (mul_mem (mul_mem (c k).2 (b k).2) (a k).2), ?_⟩
  rw [map_sum, star_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [star_mul, star_mul, star_u, star_u, star_u, ← mul_assoc, u_mul_add_mul]

end Lemma2

end UZeroSubalgebra

end Papers.arxiv_2509_17090
