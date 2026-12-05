module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Vidya Sagar, Shikha Patel, and Shayan Srinivasa
Garani, "Decoding Algorithms for Two-dimensional Constacyclic Codes over $\mathbb{F}_q$",
arXiv:2505.06201 (v1), https://arxiv.org/abs/2505.06201. Original paper copyright (c) 2025 the
author(s), licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2505_06201/README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.AdjoinRoot
public import Papers.arxiv_2505_06201.ConstacyclicStructure
public import Papers.arxiv_2505_06201.LinearSystemRank
public import Papers.arxiv_2505_06201.SpectralNulls
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Worked $\mathbb{F}_3$ and $\mathbb{F}_{81}$ Constacyclic Examples (Examples 1 & 2)

This module formalizes the explicit $\mathbb{F}_{81}$ field models, Example 1 (common zero set
$V_c$, essential common zero set $\widehat{V}_c$, and counterexample to Eq. (5)), and Example 2
(2-D FFFT and IFFFT over $\mathbb{F}_3[x]/\langle x^4 + 2x^3 + 2 \rangle$) of `arXiv:2505.06201v1`,
using standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_06201.GF81`, `Papers.arxiv_2505_06201.α81`,
  `Papers.arxiv_2505_06201.γ81`, `Papers.arxiv_2505_06201.β81`,
  `Papers.arxiv_2505_06201.ζ1_81`, `Papers.arxiv_2505_06201.ζ2_81` (with definitional
  equations `γ81_def`, `β81_def`, `ζ1_81_def`, `ζ2_81_def`), and
  `Papers.arxiv_2505_06201.card_gf81`: explicit field
  $\mathbb{F}_{81} = \mathbb{F}_3[x]/\langle x^4 + x + 2 \rangle$ and roots of
  $\lambda_1 = \lambda_2 = 2$.
* `Papers.arxiv_2505_06201.exampleVcSet`, `Papers.arxiv_2505_06201.exampleVcHat`,
  `Papers.arxiv_2505_06201.exampleVcSet_subset_commonRootGrid`,
  `Papers.arxiv_2505_06201.card_exampleVcSet`,
  `Papers.arxiv_2505_06201.card_commonRootGrid_gf81`, and
  `Papers.arxiv_2505_06201.eq5_rootGrid_counterexample`: Example 1 CZ/ECZ sets and Eq. (5)
  root-grid counterexample.
* `Papers.arxiv_2505_06201.GF81_Ex2`, `Papers.arxiv_2505_06201.example2Array`,
  `Papers.arxiv_2505_06201.ffft2D_example2Array_eq`,
  `Papers.arxiv_2505_06201.ffft2D_example2Array_00`, and
  `Papers.arxiv_2505_06201.iffft2D_ffft2D_example2Array`: Example 2 2-D FFFT/IFFFT verification.

## Source correspondence

* Section 2, Example 1 (`\label{Eg1}`, lines 204–211) & Eq. (5) (line 201): `exampleVcSet`,
  `exampleVcHat`, `eq5_rootGrid_counterexample`.
* Section 4.1, Example 2 (lines 498–520): `GF81_Ex2`, `example2Array`, `ffft2D_example2Array_*`,
  `iffft2D_ffft2D_example2Array`.

## Formalization notes

`eq5_rootGrid_counterexample` refutes the Eq. (5) / Example 1 claim that the full $20$-element
root grid $V_\circ$ is exhausted by Frobenius conjugates $(\gamma^{3^i}, \beta^{3^j})$.
-/

public section

namespace Papers.arxiv_2505_06201

open Matrix Polynomial

/-! ### Helper: Irreducibility of Monic Quartics over $\mathbb{F}_3$ and $\mathbb{F}_{81}$ -/

section QuarticIrreducible

private lemma irreducible_monic_quartic_zmod3 {f : (ZMod 3)[X]} (hf : f.Monic)
    (hdeg : f.natDegree = 4) (hroot : ∀ x : ZMod 3, f.eval x ≠ 0)
    (hquad : ∀ a b c d : ZMod 3,
      f ≠ (X ^ 2 + C a * X + C b) * (X ^ 2 + C c * X + C d)) :
    Irreducible f := by
  have hf0 : f ≠ 0 := hf.ne_zero
  have hfu : ¬ IsUnit f := by
    intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  rw [Polynomial.irreducible_iff_lt_natDegree_lt hf0 hfu]
  intro q hqMon hqDeg hdvd
  rw [hdeg] at hqDeg
  simp only [Finset.mem_Ioc] at hqDeg
  have hqMem : q.natDegree ∈ ({1, 2} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  rcases hdvd with ⟨r, hfr⟩
  have hdeg_r : q.natDegree + r.natDegree = 4 := by
    have hr0 : r ≠ 0 := by
      intro hr0
      rw [hr0, mul_zero] at hfr
      exact hf0 hfr
    have hmul := Polynomial.natDegree_mul hqMon.ne_zero hr0
    rw [← hfr, hdeg] at hmul
    omega
  have hrMon : r.Monic := by
    have hmul := congrArg Polynomial.leadingCoeff hfr
    rw [hf.leadingCoeff, Polynomial.leadingCoeff_mul, hqMon.leadingCoeff, one_mul] at hmul
    exact hmul.symm
  rcases Finset.mem_insert.mp hqMem with hq1 | hq2
  · have hlin : q = X - C (-q.coeff 0) := by
      ext n
      rcases n with _ | _ | n
      · simp
      · have h1 := hqMon.coeff_natDegree
        rw [hq1] at h1
        simp [h1]
      · simp [Polynomial.coeff_X,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < n + 2)]
    have hrt : f.eval (-q.coeff 0) = 0 := by
      rw [hfr, Polynomial.eval_mul, mul_eq_zero]
      left
      nth_rw 2 [hlin]
      simp
    exact hroot (-q.coeff 0) hrt
  · have hq2' : q.natDegree = 2 := Finset.mem_singleton.mp hq2
    have hr2 : r.natDegree = 2 := by omega
    have hqForm : q = X ^ 2 + C (q.coeff 1) * X + C (q.coeff 0) := by
      ext n
      rcases n with _ | _ | _ | n
      · simp
      · simp
      · have h2 := hqMon.coeff_natDegree
        rw [hq2'] at h2
        simp [h2]
      · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < n + 3)]
    have hrForm : r = X ^ 2 + C (r.coeff 1) * X + C (r.coeff 0) := by
      ext n
      rcases n with _ | _ | _ | n
      · simp
      · simp
      · have h2 := hrMon.coeff_natDegree
        rw [hr2] at h2
        simp [h2]
      · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : r.natDegree < n + 3)]
    rw [hqForm, hrForm] at hfr
    exact hquad (q.coeff 1) (q.coeff 0) (r.coeff 1) (r.coeff 0) hfr

end QuarticIrreducible

/-! ### Explicit Field $\mathbb{F}_{81} = \mathbb{F}_3(\alpha)$ for Examples 1, 3, 4, 5 -/

section FieldGF81

/-- The primitive quartic $x^4 + x + 2 \in \mathbb{F}_3[x]$ used in Examples 1, 3, 4, 5. -/
noncomputable def primPoly81 : (ZMod 3)[X] :=
  X ^ 4 + X + 2

theorem primPoly81_def : primPoly81 = (X ^ 4 + X + 2 : (ZMod 3)[X]) := by
  rfl

theorem monic_primPoly81 : primPoly81.Monic := by
  rw [primPoly81_def]
  have h1 : (X + 2 : (ZMod 3)[X]).degree < (X ^ 4 : (ZMod 3)[X]).degree := by
    compute_degree!
  rw [add_assoc]
  exact (Polynomial.monic_X_pow 4).add_of_left h1

theorem natDegree_primPoly81 : primPoly81.natDegree = 4 := by
  rw [primPoly81_def]
  compute_degree!

theorem irreducible_primPoly81 : Irreducible primPoly81 := by
  refine irreducible_monic_quartic_zmod3 monic_primPoly81 natDegree_primPoly81 ?_ ?_
  · intro x
    rw [primPoly81_def]
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]
    fin_cases x <;> decide
  · intro a b c d heq
    have hexp : (X ^ 2 + C a * X + C b) * (X ^ 2 + C c * X + C d) =
        X ^ 4 + C (a + c) * X ^ 3 + C (b + a * c + d) * X ^ 2 +
          C (a * d + b * c) * X + C (b * d) := by
      simp only [map_add, map_mul]
      ring
    rw [primPoly81_def, hexp] at heq
    have hc : ∀ n : ℕ, (X ^ 4 + X + (2 : (ZMod 3)[X])).coeff n =
        (X ^ 4 + C (a + c) * X ^ 3 + C (b + a * c + d) * X ^ 2 +
          C (a * d + b * c) * X + C (b * d)).coeff n :=
      fun n ↦ congrArg (fun p : (ZMod 3)[X] ↦ p.coeff n) heq
    have hc3 := hc 3
    have hc2 := hc 2
    have hc1 := hc 1
    have hc0 := hc 0
    simp only [coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_X,
      coeff_C, coeff_ofNat_zero] at hc3 hc2 hc1 hc0
    norm_num at hc3 hc2 hc1 hc0
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      revert hc3 hc2 hc1 hc0 <;> decide

/-- The concrete 81-element finite field
$\mathbb{F}_{81} = \mathbb{F}_3[x]/\langle x^4 + x + 2 \rangle$ for Examples 1, 3, 4, and 5. -/
noncomputable abbrev GF81 : Type :=
  AdjoinRoot primPoly81

/-- Primitive element $\alpha \in \mathbb{F}_{81}$ satisfying $\alpha^4 + \alpha + 2 = 0$. -/
noncomputable def α81 : GF81 :=
  AdjoinRoot.root primPoly81

/-- Primitive 4th root $\gamma = \alpha^{10}$ of $\lambda_1 = 2$ in $\mathbb{F}_{81}$. -/
noncomputable def γ81 : GF81 :=
  α81 ^ 10

/-- Primitive 5th root $\beta = \alpha^8$ of $\lambda_2 = 2$ in $\mathbb{F}_{81}$. -/
noncomputable def β81 : GF81 :=
  α81 ^ 8

/-- Primitive 4th root of unity $\zeta_1 = \alpha^{20}$ in $\mathbb{F}_{81}$. -/
noncomputable def ζ1_81 : GF81 :=
  α81 ^ 20

/-- Primitive 5th root of unity $\zeta_2 = \alpha^{16}$ in $\mathbb{F}_{81}$. -/
noncomputable def ζ2_81 : GF81 :=
  α81 ^ 16

theorem α81_def : α81 = AdjoinRoot.root primPoly81 := by rfl

theorem γ81_def : γ81 = α81 ^ 10 := by rfl

theorem β81_def : β81 = α81 ^ 8 := by rfl

theorem ζ1_81_def : ζ1_81 = α81 ^ 20 := by rfl

theorem ζ2_81_def : ζ2_81 = α81 ^ 16 := by rfl

theorem gf81_two_eq : (2 : GF81) = algebraMap (ZMod 3) GF81 2 :=
  (map_ofNat _ 2).symm

/-- The constant $\lambda = 2 \in \mathbb{F}_3^\times$ for the $(2, 2)$-constacyclic code. -/
def twoUnitF3 : (ZMod 3)ˣ :=
  Units.mk0 2 (by decide)

@[simp, grind =]
theorem coe_twoUnitF3 : (twoUnitF3 : ZMod 3) = 2 := by
  rfl

theorem α81_pow_four : α81 ^ 4 = 2 * α81 + 1 := by
  have hroot : (X ^ 4 + X + 2 : (ZMod 3)[X]).eval₂ (AdjoinRoot.of primPoly81) α81 = 0 :=
    AdjoinRoot.eval₂_root primPoly81
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_ofNat] at hroot
  have hchar : (3 : GF81) = 0 := by
    simpa [map_ofNat] using congrArg (algebraMap (ZMod 3) GF81) (by decide : (3 : ZMod 3) = 0)
  calc
    α81 ^ 4 = α81 ^ 4 + 2 * (α81 ^ 4 + α81 + 2) := by rw [hroot, mul_zero, add_zero]
    _ = 3 * α81 ^ 4 + 2 * α81 + 4 := by ring
    _ = 2 * α81 + 1 := by
      rw [hchar, zero_mul, zero_add]
      have h4 : (4 : GF81) = 3 + 1 := by norm_num
      rw [h4, hchar, zero_add]

theorem gf81_char3 (x : GF81) : 3 * x = 0 := by
  have h3 : (3 : GF81) = 0 := by
    simpa [map_ofNat] using congrArg (algebraMap (ZMod 3) GF81) (by decide : (3 : ZMod 3) = 0)
  rw [h3, zero_mul]

end FieldGF81

/-! ### Computable $\mathbb{F}_3[x]/\langle x^4 - m(x) \rangle$ Vector Engine -/

section PolyVecEngine

/-- Zero polynomial coefficient vector in $\mathbb{F}_3^4$. -/
@[expose] def vecZero : Fin 4 → ZMod 3 := fun _ ↦ 0

/-- Unit polynomial coefficient vector $[1, 0, 0, 0]$ in $\mathbb{F}_3^4$. -/
@[expose] def vecOne : Fin 4 → ZMod 3
  | 0 => 1
  | _ => 0

/-- Constant polynomial coefficient vector $[c, 0, 0, 0]$ in $\mathbb{F}_3^4$. -/
@[expose] def vecConst (c : ZMod 3) : Fin 4 → ZMod 3
  | 0 => c
  | _ => 0

/-- Componentwise addition of length-$4$ coefficient vectors over $\mathbb{F}_3$. -/
@[expose] def vecAdd (u v : Fin 4 → ZMod 3) : Fin 4 → ZMod 3 :=
  fun i ↦ u i + v i

/-- Scalar multiplication of a length-$4$ coefficient vector over $\mathbb{F}_3$. -/
@[expose] def vecSmul (c : ZMod 3) (v : Fin 4 → ZMod 3) : Fin 4 → ZMod 3 :=
  fun i ↦ c * v i

/-- Multiplication by $x$ modulo $x^4 - m(x)$ on length-$4$ coefficient vectors. -/
@[expose] def vecMulX (m v : Fin 4 → ZMod 3) : Fin 4 → ZMod 3
  | 0 => v 3 * m 0
  | 1 => v 0 + v 3 * m 1
  | 2 => v 1 + v 3 * m 2
  | 3 => v 2 + v 3 * m 3

/-- Power $x^k \bmod (x^4 - m(x))$ represented as a length-$4$ coefficient vector. -/
@[expose] def vecPow (m : Fin 4 → ZMod 3) : ℕ → Fin 4 → ZMod 3
  | 0 => vecOne
  | k + 1 => vecMulX m (vecPow m k)

/-- Sum of $4$ length-$4$ coefficient vectors over $\mathbb{F}_3$. -/
@[expose] def vecSum4 (f : Fin 4 → Fin 4 → ZMod 3) : Fin 4 → ZMod 3 :=
  vecAdd (vecAdd (f 0) (f 1)) (vecAdd (f 2) (f 3))

/-- Sum of $5$ length-$4$ coefficient vectors over $\mathbb{F}_3$. -/
@[expose] def vecSum5 (f : Fin 5 → Fin 4 → ZMod 3) : Fin 4 → ZMod 3 :=
  vecAdd (vecAdd (f 0) (f 1)) (vecAdd (vecAdd (f 2) (f 3)) (f 4))

/-- Vector representation of $c(\alpha^{e_1}, \alpha^{e_2})$ modulo $x^4 - m(x)$ and
$x^{80} - 1$. -/
@[expose] def vecEvalArray (m : Fin 4 → ZMod 3) (e₁ e₂ : ℕ)
    (c : Matrix (Fin 4) (Fin 5) (ZMod 3)) : Fin 4 → ZMod 3 :=
  vecSum4 fun i ↦ vecSum5 fun j ↦
    vecSmul (c i j) (vecPow m ((e₁ * i.1 + e₂ * j.1) % 80))

/-- Evaluation of a length-$4$ coefficient vector at $a \in E$. -/
@[expose] def vecEval {E : Type*} [CommRing E] [Algebra (ZMod 3) E] (a : E)
    (v : Fin 4 → ZMod 3) : E :=
  algebraMap (ZMod 3) E (v 0) + algebraMap (ZMod 3) E (v 1) * a +
    algebraMap (ZMod 3) E (v 2) * a ^ 2 + algebraMap (ZMod 3) E (v 3) * a ^ 3

theorem vecEval_def {E : Type*} [CommRing E] [Algebra (ZMod 3) E] (a : E)
    (v : Fin 4 → ZMod 3) :
    vecEval a v =
      algebraMap (ZMod 3) E (v 0) + algebraMap (ZMod 3) E (v 1) * a +
        algebraMap (ZMod 3) E (v 2) * a ^ 2 + algebraMap (ZMod 3) E (v 3) * a ^ 3 := by
  rfl

theorem vecEval_vecZero {E : Type*} [CommRing E] [Algebra (ZMod 3) E] (a : E) :
    vecEval a vecZero = 0 := by
  simp [vecEval, vecZero]

theorem vecEval_vecOne {E : Type*} [CommRing E] [Algebra (ZMod 3) E] (a : E) :
    vecEval a vecOne = 1 := by
  simp [vecEval, vecOne]

theorem vecEval_vecConst {E : Type*} [CommRing E] [Algebra (ZMod 3) E] (a : E)
    (c : ZMod 3) : vecEval a (vecConst c) = algebraMap (ZMod 3) E c := by
  simp [vecEval, vecConst]

theorem vecEval_vecAdd {E : Type*} [CommRing E] [Algebra (ZMod 3) E] (a : E)
    (u v : Fin 4 → ZMod 3) : vecEval a (vecAdd u v) = vecEval a u + vecEval a v := by
  simp only [vecEval, vecAdd, map_add]
  ring

theorem vecEval_vecSmul {E : Type*} [CommRing E] [Algebra (ZMod 3) E] (a : E)
    (c : ZMod 3) (v : Fin 4 → ZMod 3) :
    vecEval a (vecSmul c v) = algebraMap (ZMod 3) E c * vecEval a v := by
  simp only [vecEval, vecSmul, map_mul]
  ring

private lemma vecEval_vecMulX {E : Type*} [CommRing E] [Algebra (ZMod 3) E] {a : E}
    {m : Fin 4 → ZMod 3} (ha : a ^ 4 = vecEval a m) (v : Fin 4 → ZMod 3) :
    vecEval a (vecMulX m v) = vecEval a v * a := by
  dsimp only [vecEval, vecMulX]
  simp only [map_add, map_mul]
  calc algebraMap (ZMod 3) E (v 3) * algebraMap (ZMod 3) E (m 0) +
        (algebraMap (ZMod 3) E (v 0) +
          algebraMap (ZMod 3) E (v 3) * algebraMap (ZMod 3) E (m 1)) * a +
        (algebraMap (ZMod 3) E (v 1) +
          algebraMap (ZMod 3) E (v 3) * algebraMap (ZMod 3) E (m 2)) * a ^ 2 +
        (algebraMap (ZMod 3) E (v 2) +
          algebraMap (ZMod 3) E (v 3) * algebraMap (ZMod 3) E (m 3)) * a ^ 3
      = (algebraMap (ZMod 3) E (v 0) * a + algebraMap (ZMod 3) E (v 1) * a ^ 2 +
          algebraMap (ZMod 3) E (v 2) * a ^ 3) +
          algebraMap (ZMod 3) E (v 3) * vecEval a m := by
        dsimp only [vecEval]
        ring
    _ = vecEval a v * a := by
        rw [← ha]
        dsimp only [vecEval]
        ring

theorem vecEval_vecPow {E : Type*} [CommRing E] [Algebra (ZMod 3) E] {a : E}
    {m : Fin 4 → ZMod 3} (ha : a ^ 4 = vecEval a m) (k : ℕ) :
    vecEval a (vecPow m k) = a ^ k := by
  induction k with
  | zero => simp [vecPow, vecEval_vecOne]
  | succ k ih => rw [vecPow, vecEval_vecMulX ha, ih, pow_succ]

theorem vecEval_vecPow_mod {E : Type*} [CommRing E] [Algebra (ZMod 3) E] {a : E}
    {m : Fin 4 → ZMod 3} (ha : a ^ 4 = vecEval a m) (ha80 : a ^ 80 = 1) (k : ℕ) :
    vecEval a (vecPow m (k % 80)) = a ^ k := by
  rw [vecEval_vecPow ha]
  have hdiv : 80 * (k / 80) + k % 80 = k := Nat.div_add_mod k 80
  conv_rhs => rw [← hdiv, pow_add, pow_mul, ha80, one_pow, one_mul]

private lemma vecEval_vecSum4 {E : Type*} [CommRing E] [Algebra (ZMod 3) E] (a : E)
    (f : Fin 4 → Fin 4 → ZMod 3) :
    vecEval a (vecSum4 f) = ∑ i : Fin 4, vecEval a (f i) := by
  rw [Fin.sum_univ_four, vecSum4, vecEval_vecAdd, vecEval_vecAdd, vecEval_vecAdd]
  ring

private lemma vecEval_vecSum5 {E : Type*} [CommRing E] [Algebra (ZMod 3) E] (a : E)
    (f : Fin 5 → Fin 4 → ZMod 3) :
    vecEval a (vecSum5 f) = ∑ j : Fin 5, vecEval a (f j) := by
  rw [Fin.sum_univ_five, vecSum5, vecEval_vecAdd, vecEval_vecAdd, vecEval_vecAdd,
    vecEval_vecAdd]
  ring

theorem vecEval_vecEvalArray {E : Type*} [CommRing E] [Algebra (ZMod 3) E] {a : E}
    {m : Fin 4 → ZMod 3} (ha : a ^ 4 = vecEval a m) (ha80 : a ^ 80 = 1) (e₁ e₂ : ℕ)
    (c : Matrix (Fin 4) (Fin 5) (ZMod 3)) :
    vecEval a (vecEvalArray m e₁ e₂ c) = evalArray c (a ^ e₁) (a ^ e₂) := by
  rw [vecEvalArray, vecEval_vecSum4, evalArray_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [vecEval_vecSum5]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [vecEval_vecSmul, vecEval_vecPow_mod ha ha80, pow_add, ← pow_mul, ← pow_mul, mul_assoc]

private lemma adjoinRoot_quartic_linear_indep {f : (ZMod 3)[X]} (hf : f.Monic)
    (hdeg : f.natDegree = 4) (c₀ c₁ c₂ c₃ : ZMod 3)
    (h : algebraMap (ZMod 3) (AdjoinRoot f) c₀ +
        algebraMap (ZMod 3) (AdjoinRoot f) c₁ * AdjoinRoot.root f +
        algebraMap (ZMod 3) (AdjoinRoot f) c₂ * AdjoinRoot.root f ^ 2 +
        algebraMap (ZMod 3) (AdjoinRoot f) c₃ * AdjoinRoot.root f ^ 3 = 0) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 := by
  set pb := AdjoinRoot.powerBasis' hf
  have hdim : pb.dim = 4 := hdeg
  let v : Fin pb.dim → ZMod 3 := fun i ↦ ![c₀, c₁, c₂, c₃] (Fin.cast hdim i)
  have hsum : (∑ i : Fin pb.dim, v i • pb.basis i) = 0 := by
    rw [Fintype.sum_equiv (Fin.castOrderIso hdim).toEquiv (fun i ↦ v i • pb.basis i)
      (fun j ↦ ![c₀, c₁, c₂, c₃] j • pb.basis ((Fin.castOrderIso hdim).symm j))]
    · rw [Fin.sum_univ_four]
      have hb : ∀ j : Fin 4,
          pb.basis ((Fin.castOrderIso hdim).symm j) = AdjoinRoot.root f ^ (j : ℕ) := by
        intro j
        rw [pb.basis_eq_pow, AdjoinRoot.powerBasis'_gen]
        rfl
      simp only [hb, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
        Algebra.smul_def, mul_one]
      simpa [add_assoc] using h
    · intro i
      congr 2
  have hv := (Fintype.linearIndependent_iff.mp pb.basis.linearIndependent) v hsum
  have hcast : ∀ j : Fin 4, ![c₀, c₁, c₂, c₃] j = 0 := by
    intro j
    have h0 := hv ((Fin.castOrderIso hdim).symm j)
    simpa [v] using h0
  exact ⟨hcast 0, hcast 1, hcast 2, hcast 3⟩

private lemma vecEval_adjoinRoot_inj {f : (ZMod 3)[X]} (hf : f.Monic) (hdeg : f.natDegree = 4) :
    Function.Injective (vecEval (AdjoinRoot.root f)) := by
  intro u v huv
  have hdiff : vecEval (AdjoinRoot.root f) (fun i ↦ u i - v i) = 0 := by
    have hsub : vecEval (AdjoinRoot.root f) u - vecEval (AdjoinRoot.root f) v = 0 :=
      sub_eq_zero.mpr huv
    simp only [vecEval, map_sub] at hsub ⊢
    linear_combination hsub
  obtain ⟨h0, h1, h2, h3⟩ := adjoinRoot_quartic_linear_indep hf hdeg _ _ _ _ hdiff
  ext i
  fin_cases i
  · exact sub_eq_zero.mp h0
  · exact sub_eq_zero.mp h1
  · exact sub_eq_zero.mp h2
  · exact sub_eq_zero.mp h3

private lemma isPrimitiveRoot_of_pow_ne_one {E : Type*} [CommMonoid E] {M : ℕ} (hM : 0 < M)
    {ζ : E} (hpow : ζ ^ M = 1) (hne : ∀ k : ℕ, 0 < k → k < M → ζ ^ k ≠ 1) :
    IsPrimitiveRoot ζ M := by
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨hpow, fun l hl ↦ ?_⟩
  rw [Nat.dvd_iff_mod_eq_zero]
  by_contra hmod
  have hk : ζ ^ (l % M) = 1 := by
    have hdiv : M * (l / M) + l % M = l := Nat.div_add_mod l M
    rw [← hdiv, pow_add, pow_mul, hpow, one_pow, one_mul] at hl
    exact hl
  exact hne (l % M) (Nat.pos_of_ne_zero hmod) (Nat.mod_lt l hM) hk

end PolyVecEngine

/-! ### $\mathbb{F}_{81}$ Field Order and Root Properties -/

section FieldGF81Props

scoped instance instFactIrredPrimPoly81_gf81 : Fact (Irreducible primPoly81) :=
  ⟨irreducible_primPoly81⟩

/-- Polynomial coefficient vector $[1, 2, 0, 0]$ representing $\alpha^4 = 2\alpha + 1$ in
$\mathbb{F}_{81}$. -/
@[expose] def m81 : Fin 4 → ZMod 3
  | 0 => 1
  | 1 => 2
  | 2 => 0
  | 3 => 0

theorem α81_pow_four_vecEval : α81 ^ 4 = vecEval α81 m81 := by
  rw [α81_pow_four]
  simp only [vecEval, m81, map_zero, zero_mul, add_zero, map_one, map_ofNat]
  ring

theorem vecEval_α81_inj : Function.Injective (vecEval α81) :=
  vecEval_adjoinRoot_inj monic_primPoly81 natDegree_primPoly81

/-- The cardinality of $\mathbb{F}_{81}$ is $81$. -/
theorem card_gf81 : Nat.card GF81 = 81 := by
  set pb := AdjoinRoot.powerBasis' monic_primPoly81
  have : Module.Finite (ZMod 3) GF81 := pb.finite
  have hdim : pb.dim = 4 := natDegree_primPoly81
  rw [Module.natCard_eq_pow_finrank (K := ZMod 3) (V := GF81), pb.finrank, hdim]
  norm_num

/-- $\gamma = \alpha^{10}$ satisfies $\gamma^4 = 2$ in $\mathbb{F}_{81}$. -/
theorem γ81_pow_four : γ81 ^ 4 = algebraMap (ZMod 3) GF81 2 := by
  have hdec : vecPow m81 40 = vecConst 2 := by decide
  rw [γ81, ← pow_mul, ← vecEval_vecPow α81_pow_four_vecEval 40, hdec, vecEval_vecConst]

theorem α81_pow_40 : α81 ^ 40 = algebraMap (ZMod 3) GF81 2 := by
  rw [← γ81_pow_four, γ81, ← pow_mul]

/-- The primitive element $\alpha \in \mathbb{F}_{81}$ satisfies $\alpha^{80} = 1$. -/
theorem α81_pow_80 : α81 ^ 80 = 1 := by
  calc α81 ^ 80 = (α81 ^ 40) ^ 2 := by ring
    _ = algebraMap (ZMod 3) GF81 (2 ^ 2) := by rw [α81_pow_40, map_pow]
    _ = 1 := by rw [(by decide : (2 : ZMod 3) ^ 2 = 1), map_one]

/-- $\beta = \alpha^8$ satisfies $\beta^5 = 2$ in $\mathbb{F}_{81}$. -/
theorem β81_pow_five : β81 ^ 5 = algebraMap (ZMod 3) GF81 2 := by
  have hdec : vecPow m81 40 = vecConst 2 := by decide
  rw [β81, ← pow_mul, ← vecEval_vecPow α81_pow_four_vecEval 40, hdec, vecEval_vecConst]

/-- $\zeta_1 = \alpha^{20}$ is a primitive $4$-th root of unity in $\mathbb{F}_{81}$. -/
theorem isPrimitiveRoot_ζ1_81 : IsPrimitiveRoot ζ1_81 4 := by
  refine isPrimitiveRoot_of_pow_ne_one (by decide) ?_ ?_
  · rw [ζ1_81, ← pow_mul]
    exact α81_pow_80
  · intro k hk0 hk4 h
    rw [ζ1_81, ← pow_mul, ← vecEval_vecPow α81_pow_four_vecEval (20 * k),
      ← vecEval_vecOne α81] at h
    have heq := vecEval_α81_inj h
    have hfalse : ¬ (0 < k ∧ k < 4 ∧ vecPow m81 (20 * k) = vecOne) := by
      rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl <;> decide
    exact hfalse ⟨hk0, hk4, heq⟩

/-- $\zeta_2 = \alpha^{16}$ is a primitive $5$-th root of unity in $\mathbb{F}_{81}$. -/
theorem isPrimitiveRoot_ζ2_81 : IsPrimitiveRoot ζ2_81 5 := by
  refine isPrimitiveRoot_of_pow_ne_one (by decide) ?_ ?_
  · rw [ζ2_81, ← pow_mul]
    exact α81_pow_80
  · intro k hk0 hk5 h
    rw [ζ2_81, ← pow_mul, ← vecEval_vecPow α81_pow_four_vecEval (16 * k),
      ← vecEval_vecOne α81] at h
    have heq := vecEval_α81_inj h
    have hfalse : ¬ (0 < k ∧ k < 5 ∧ vecPow m81 (16 * k) = vecOne) := by
      rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl <;> decide
    exact hfalse ⟨hk0, hk5, heq⟩

theorem α81_ne_zero : α81 ≠ 0 :=
  pow_ne_zero_iff (by decide : 80 ≠ 0) |>.mp (by rw [α81_pow_80]; exact one_ne_zero)

theorem γ81_ne_zero : γ81 ≠ 0 :=
  pow_ne_zero 10 α81_ne_zero

theorem β81_ne_zero : β81 ≠ 0 :=
  pow_ne_zero 8 α81_ne_zero

theorem ζ1_81_ne_zero : ζ1_81 ≠ 0 :=
  isPrimitiveRoot_ζ1_81.ne_zero (by decide)

theorem ζ2_81_ne_zero : ζ2_81 ≠ 0 :=
  isPrimitiveRoot_ζ2_81.ne_zero (by decide)

theorem γ81_pow_9 : γ81 ^ 9 = γ81 := by
  calc γ81 ^ 9 = γ81 ^ 4 * γ81 ^ 4 * γ81 := by ring
    _ = algebraMap (ZMod 3) GF81 (2 * 2) * γ81 := by rw [γ81_pow_four, map_mul]
    _ = γ81 := by rw [(by decide : (2 : ZMod 3) * 2 = 1), map_one, one_mul]

end FieldGF81Props

/-! ### Section 2, Example 1 and Disproof of Eq. (5) -/

section Example1

/-- The $8$-element common zero set $V_c \subseteq \mathbb{F}_{81}^2$ of Examples 1 and 3. -/
noncomputable def exampleVcSet : Set (GF81 × GF81) :=
  {(γ81, β81), (γ81 ^ 3, β81 ^ 3), (γ81, 2 * β81 ^ 4), (γ81 ^ 3, 2 * β81 ^ 2),
    (γ81, β81 ^ 3), (γ81 ^ 3, 2 * β81 ^ 4), (γ81, 2 * β81 ^ 2), (γ81 ^ 3, β81)}

theorem exampleVcSet_def :
    exampleVcSet =
      {(γ81, β81), (γ81 ^ 3, β81 ^ 3), (γ81, 2 * β81 ^ 4), (γ81 ^ 3, 2 * β81 ^ 2),
        (γ81, β81 ^ 3), (γ81 ^ 3, 2 * β81 ^ 4), (γ81, 2 * β81 ^ 2), (γ81 ^ 3, β81)} := by
  rfl

/-- The $2$-element essential common zero set
$\widehat{V}_c = \{(\gamma, \beta), (\gamma, \beta^3)\}$. -/
noncomputable def exampleVcHat : Set (GF81 × GF81) :=
  {(γ81, β81), (γ81, β81 ^ 3)}

theorem exampleVcHat_def : exampleVcHat = {(γ81, β81), (γ81, β81 ^ 3)} := by
  rfl

/-- Exponent pairs $(e_1, e_2)$ representing the $8$ points of $V_c$ as
$(\alpha^{e_1}, \alpha^{e_2})$. -/
@[expose] def vcExpPairs : Fin 8 → ℕ × ℕ
  | 0 => (10, 8)
  | 1 => (30, 24)
  | 2 => (10, 72)
  | 3 => (30, 56)
  | 4 => (10, 24)
  | 5 => (30, 72)
  | 6 => (10, 56)
  | 7 => (30, 8)

/-- Indexed enumeration of the $8$ points of `exampleVcSet` in $\mathbb{F}_{81}^2$. -/
@[expose] noncomputable def exampleVcList (k : Fin 8) : GF81 × GF81 :=
  (α81 ^ (vcExpPairs k).1, α81 ^ (vcExpPairs k).2)

theorem exampleVcList_apply (k : Fin 8) :
    exampleVcList k = (α81 ^ (vcExpPairs k).1, α81 ^ (vcExpPairs k).2) := by
  rfl

theorem α81_two_mul_β_pow_four : 2 * β81 ^ 4 = α81 ^ 72 := by
  have h2 : (2 : GF81) = algebraMap (ZMod 3) GF81 2 := (map_ofNat _ 2).symm
  rw [h2, ← α81_pow_40, β81, ← pow_mul, ← pow_add]

theorem α81_two_mul_β_pow_two : 2 * β81 ^ 2 = α81 ^ 56 := by
  have h2 : (2 : GF81) = algebraMap (ZMod 3) GF81 2 := (map_ofNat _ 2).symm
  rw [h2, ← α81_pow_40, β81, ← pow_mul, ← pow_add]

theorem exampleVcList_eq_table :
    exampleVcList 0 = (γ81, β81) ∧
    exampleVcList 1 = (γ81 ^ 3, β81 ^ 3) ∧
    exampleVcList 2 = (γ81, 2 * β81 ^ 4) ∧
    exampleVcList 3 = (γ81 ^ 3, 2 * β81 ^ 2) ∧
    exampleVcList 4 = (γ81, β81 ^ 3) ∧
    exampleVcList 5 = (γ81 ^ 3, 2 * β81 ^ 4) ∧
    exampleVcList 6 = (γ81, 2 * β81 ^ 2) ∧
    exampleVcList 7 = (γ81 ^ 3, β81) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [exampleVcList, vcExpPairs, γ81, β81]
  · simp [exampleVcList, vcExpPairs, γ81, β81, ← pow_mul]
  · simp [exampleVcList, vcExpPairs, γ81, α81_two_mul_β_pow_four]
  · simp [exampleVcList, vcExpPairs, γ81, α81_two_mul_β_pow_two, ← pow_mul]
  · simp [exampleVcList, vcExpPairs, γ81, β81, ← pow_mul]
  · simp [exampleVcList, vcExpPairs, γ81, α81_two_mul_β_pow_four, ← pow_mul]
  · simp [exampleVcList, vcExpPairs, γ81, α81_two_mul_β_pow_two]
  · simp [exampleVcList, vcExpPairs, γ81, β81, ← pow_mul]

theorem mem_exampleVcSet_iff_exists_fin8 (p : GF81 × GF81) :
    p ∈ exampleVcSet ↔ ∃ k : Fin 8, exampleVcList k = p := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := exampleVcList_eq_table
  rw [exampleVcSet_def]
  constructor
  · intro hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩
    · exact ⟨3, h3⟩
    · exact ⟨4, h4⟩
    · exact ⟨5, h5⟩
    · exact ⟨6, h6⟩
    · exact ⟨7, h7⟩
  · rintro ⟨k, rfl⟩
    fin_cases k <;> simp [h0, h1, h2, h3, h4, h5, h6, h7]

theorem exampleVcList_injective : Function.Injective exampleVcList := by
  intro k₁ k₂ h
  have hfst := congrArg Prod.fst h
  have hsnd := congrArg Prod.snd h
  simp only [exampleVcList, ← vecEval_vecPow α81_pow_four_vecEval] at hfst hsnd
  have hf := vecEval_α81_inj hfst
  have hs := vecEval_α81_inj hsnd
  fin_cases k₁ <;> fin_cases k₂ <;> first | rfl | (revert hf hs; decide)

/-- Every point of `exampleVcSet` lies in the $4 \times 5$ root grid $V_\circ$ for $(2, 2)$. -/
theorem exampleVcSet_subset_commonRootGrid :
    exampleVcSet ⊆ commonRootGrid GF81 4 5 (2 : ZMod 3) (2 : ZMod 3) := by
  have hodd : ∀ m : ℕ, α81 ^ (40 * (2 * m + 1)) = algebraMap (ZMod 3) GF81 2 := by
    intro m
    rw [pow_mul, α81_pow_40, ← map_pow]
    congr 1
    induction m with
    | zero => decide
    | succ m ih =>
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, pow_add, ih]
      decide
  intro p hp
  obtain ⟨k, rfl⟩ := (mem_exampleVcSet_iff_exists_fin8 p).mp hp
  rw [mem_commonRootGrid_iff, exampleVcList, ← pow_mul, ← pow_mul]
  have h1 : (vcExpPairs k).1 * 4 = 40 * (2 * ((vcExpPairs k).1 * 4 / 80) + 1) := by
    fin_cases k <;> decide
  have h2 : (vcExpPairs k).2 * 5 = 40 * (2 * ((vcExpPairs k).2 * 5 / 80) + 1) := by
    fin_cases k <;> decide
  refine ⟨?_, ?_⟩
  · rw [h1]; exact hodd _
  · rw [h2]; exact hodd _

/-- `exampleVcSet` has cardinality $8$. -/
theorem card_exampleVcSet : Nat.card exampleVcSet = 8 := by
  have heq : exampleVcSet = Set.range exampleVcList := by
    ext p
    exact mem_exampleVcSet_iff_exists_fin8 p
  rw [heq, Nat.card_congr (Equiv.ofInjective exampleVcList exampleVcList_injective).symm,
    Nat.card_fin]

/-- The full root grid $V_\circ$ of $x^4 = 2$ and $y^5 = 2$ in $\mathbb{F}_{81}$ has size $20$. -/
theorem card_commonRootGrid_gf81 :
    Nat.card (commonRootGrid GF81 4 5 (2 : ZMod 3) (2 : ZMod 3)) = 20 := by
  have hγ : γ81 ^ 4 = algebraMap (ZMod 3) GF81 (twoUnitF3 : ZMod 3) := γ81_pow_four
  have hβ : β81 ^ 5 = algebraMap (ZMod 3) GF81 (twoUnitF3 : ZMod 3) := β81_pow_five
  have he := commonRootGridEquiv γ81 β81 ζ1_81 ζ2_81 hγ hβ isPrimitiveRoot_ζ1_81
    isPrimitiveRoot_ζ2_81
  simpa [coe_twoUnitF3] using (Nat.card_congr he).symm

/-- Counterexample refuting Eq. (5) / Example 1's claim that $V_\circ$ is exhausted by
$(\gamma^{3^i}, \beta^{3^j})$: $(2\gamma, \beta) \in V_\circ$ has first coordinate outside the
Frobenius orbit of $\gamma$. -/
theorem eq5_rootGrid_counterexample :
    (2 * γ81, β81) ∈ commonRootGrid GF81 4 5 (2 : ZMod 3) (2 : ZMod 3) ∧
      (2 * γ81, β81) ∉ {p : GF81 × GF81 | ∃ i j : ℕ, p = (γ81 ^ (3 ^ i), β81 ^ (3 ^ j))} := by
  refine ⟨?_, ?_⟩
  · rw [mem_commonRootGrid_iff]
    refine ⟨?_, β81_pow_five⟩
    calc (2 * γ81) ^ 4 = (2 ^ 4 : GF81) * γ81 ^ 4 := by ring
      _ = algebraMap (ZMod 3) GF81 (2 ^ 4) * algebraMap (ZMod 3) GF81 2 := by
          rw [γ81_pow_four, map_pow, map_ofNat]
      _ = algebraMap (ZMod 3) GF81 2 := by
          rw [← map_mul, (by decide : (2 : ZMod 3) ^ 4 * 2 = 2)]
  · rintro ⟨i, j, hij⟩
    have hfst : 2 * γ81 = γ81 ^ (3 ^ i) := congrArg Prod.fst hij
    have horbit : ∀ n : ℕ, γ81 ^ (3 ^ n) = γ81 ∨ γ81 ^ (3 ^ n) = γ81 ^ 3 := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        rcases n with _ | _ | k
        · left; simp
        · right; simp
        · have hk : γ81 ^ (3 ^ (k + 2)) = γ81 ^ (3 ^ k) := by
            calc γ81 ^ (3 ^ (k + 2)) = γ81 ^ (9 * 3 ^ k) := by ring_nf
              _ = (γ81 ^ 9) ^ (3 ^ k) := by rw [pow_mul]
              _ = γ81 ^ (3 ^ k) := by rw [γ81_pow_9]
          rw [hk]
          exact ih k (by omega)
    have h2γ : 2 * γ81 = α81 ^ 50 := by
      have h2 : (2 : GF81) = algebraMap (ZMod 3) GF81 2 := (map_ofNat _ 2).symm
      rw [h2, ← α81_pow_40, γ81, ← pow_add]
    have hne0 : 2 * γ81 ≠ γ81 := by
      intro h
      rw [h2γ, γ81, ← vecEval_vecPow α81_pow_four_vecEval 50,
        ← vecEval_vecPow α81_pow_four_vecEval 10] at h
      exact absurd (vecEval_α81_inj h) (by decide)
    have hne1 : 2 * γ81 ≠ γ81 ^ 3 := by
      intro h
      rw [h2γ, γ81, ← pow_mul, ← vecEval_vecPow α81_pow_four_vecEval 50,
        ← vecEval_vecPow α81_pow_four_vecEval 30] at h
      exact absurd (vecEval_α81_inj h) (by decide)
    rcases horbit i with hi | hi
    · exact hne0 (hfst.trans hi)
    · exact hne1 (hfst.trans hi)

end Example1

/-! ### Section 4.1,
  Example 2: 2-D FFFT and IFFFT over $\mathbb{F}_3[x]/\langle x^4+2x^3+2\rangle$ -/

section Example2

/-- The primitive quartic $x^4 + 2x^3 + 2 \in \mathbb{F}_3[x]$ used in Example 2. -/
noncomputable def primPoly81_Ex2 : (ZMod 3)[X] :=
  X ^ 4 + 2 * X ^ 3 + 2

theorem primPoly81_Ex2_def : primPoly81_Ex2 = (X ^ 4 + 2 * X ^ 3 + 2 : (ZMod 3)[X]) := by
  rfl

theorem monic_primPoly81_Ex2 : primPoly81_Ex2.Monic := by
  rw [primPoly81_Ex2_def]
  have h1 : (2 * X ^ 3 + 2 : (ZMod 3)[X]).degree < (X ^ 4 : (ZMod 3)[X]).degree := by
    compute_degree!
  rw [add_assoc]
  exact (Polynomial.monic_X_pow 4).add_of_left h1

theorem natDegree_primPoly81_Ex2 : primPoly81_Ex2.natDegree = 4 := by
  rw [primPoly81_Ex2_def]
  compute_degree!

theorem irreducible_primPoly81_Ex2 : Irreducible primPoly81_Ex2 := by
  refine irreducible_monic_quartic_zmod3 monic_primPoly81_Ex2 natDegree_primPoly81_Ex2 ?_ ?_
  · intro x
    rw [primPoly81_Ex2_def]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_ofNat]
    fin_cases x <;> decide
  · intro a b c d heq
    have hexp : (X ^ 2 + C a * X + C b) * (X ^ 2 + C c * X + C d) =
        X ^ 4 + C (a + c) * X ^ 3 + C (b + a * c + d) * X ^ 2 +
          C (a * d + b * c) * X + C (b * d) := by
      simp only [map_add, map_mul]
      ring
    rw [primPoly81_Ex2_def, hexp] at heq
    have hc : ∀ n : ℕ, (X ^ 4 + 2 * X ^ 3 + (2 : (ZMod 3)[X])).coeff n =
        (X ^ 4 + C (a + c) * X ^ 3 + C (b + a * c + d) * X ^ 2 +
          C (a * d + b * c) * X + C (b * d)).coeff n :=
      fun n ↦ congrArg (fun p : (ZMod 3)[X] ↦ p.coeff n) heq
    have hc3 := hc 3
    have hc2 := hc 2
    have hc1 := hc 1
    have hc0 := hc 0
    simp only [coeff_add, coeff_ofNat_mul, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X,
      coeff_C, coeff_ofNat_zero] at hc3 hc2 hc1 hc0
    norm_num at hc3 hc2 hc1 hc0
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      revert hc3 hc2 hc1 hc0 <;> decide

scoped instance instFactIrredPrimPoly81Ex2 : Fact (Irreducible primPoly81_Ex2) :=
  ⟨irreducible_primPoly81_Ex2⟩

/-- The concrete 81-element field
$\mathbb{F}_{81} = \mathbb{F}_3[x]/\langle x^4 + 2x^3 + 2 \rangle$. -/
noncomputable abbrev GF81_Ex2 : Type :=
  AdjoinRoot primPoly81_Ex2

/-- Primitive element $\alpha \in \mathrm{GF}(81)$ satisfying $\alpha^4 + 2\alpha^3 + 2 = 0$. -/
noncomputable def α81_Ex2 : GF81_Ex2 :=
  AdjoinRoot.root primPoly81_Ex2

/-- Primitive $4$-th root $\gamma = \alpha^{10}$ of $2$ in `GF81_Ex2`. -/
noncomputable def γ81_Ex2 : GF81_Ex2 :=
  α81_Ex2 ^ 10

/-- Primitive $5$-th root $\beta = \alpha^8$ of $2$ in `GF81_Ex2`. -/
noncomputable def β81_Ex2 : GF81_Ex2 :=
  α81_Ex2 ^ 8

/-- Primitive $4$-th root of unity $\zeta_1 = \alpha^{20}$ in `GF81_Ex2`. -/
noncomputable def ζ1_81_Ex2 : GF81_Ex2 :=
  α81_Ex2 ^ 20

/-- Primitive $5$-th root of unity $\zeta_2 = \alpha^{16}$ in `GF81_Ex2`. -/
noncomputable def ζ2_81_Ex2 : GF81_Ex2 :=
  α81_Ex2 ^ 16

private def m81Ex2 : Fin 4 → ZMod 3
  | 0 => 1
  | 1 => 0
  | 2 => 0
  | 3 => 1

/-- $\alpha^4 = \alpha^3 + 1$ in `GF81_Ex2`. -/
theorem α81_Ex2_pow_four : α81_Ex2 ^ 4 = α81_Ex2 ^ 3 + 1 := by
  have hroot : (X ^ 4 + 2 * X ^ 3 + 2 : (ZMod 3)[X]).eval₂ (AdjoinRoot.of primPoly81_Ex2)
      α81_Ex2 = 0 :=
    AdjoinRoot.eval₂_root primPoly81_Ex2
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_ofNat] at hroot
  have hchar : (3 : GF81_Ex2) = 0 := by
    simpa [map_ofNat] using congrArg (algebraMap (ZMod 3) GF81_Ex2)
      (by decide : (3 : ZMod 3) = 0)
  calc
    α81_Ex2 ^ 4 = α81_Ex2 ^ 4 + 2 * (α81_Ex2 ^ 4 + 2 * α81_Ex2 ^ 3 + 2) := by
        rw [hroot, mul_zero, add_zero]
    _ = 3 * α81_Ex2 ^ 4 + 3 * α81_Ex2 ^ 3 + α81_Ex2 ^ 3 + 3 + 1 := by ring
    _ = α81_Ex2 ^ 3 + 1 := by rw [hchar]; ring

private lemma α81_Ex2_pow_four_vecEval : α81_Ex2 ^ 4 = vecEval α81_Ex2 m81Ex2 := by
  rw [α81_Ex2_pow_four]
  simp only [vecEval, m81Ex2, map_zero, zero_mul, add_zero, map_one, one_mul]
  ring

private lemma vecEval_α81_Ex2_inj : Function.Injective (vecEval α81_Ex2) :=
  vecEval_adjoinRoot_inj monic_primPoly81_Ex2 natDegree_primPoly81_Ex2

/-- $\gamma^4 = 2$ in `GF81_Ex2`. -/
theorem γ81_Ex2_pow_four : γ81_Ex2 ^ 4 = algebraMap (ZMod 3) GF81_Ex2 2 := by
  have hdec : vecPow m81Ex2 40 = vecConst 2 := by decide
  rw [γ81_Ex2, ← pow_mul, ← vecEval_vecPow α81_Ex2_pow_four_vecEval 40, hdec, vecEval_vecConst]

/-- $\alpha^{80} = 1$ in `GF81_Ex2`. -/
theorem α81_Ex2_pow_80 : α81_Ex2 ^ 80 = 1 := by
  calc α81_Ex2 ^ 80 = (γ81_Ex2 ^ 4) ^ 2 := by rw [γ81_Ex2]; ring
    _ = algebraMap (ZMod 3) GF81_Ex2 (2 ^ 2) := by rw [γ81_Ex2_pow_four, map_pow]
    _ = 1 := by rw [(by decide : (2 : ZMod 3) ^ 2 = 1), map_one]

/-- $\beta^5 = 2$ in `GF81_Ex2`. -/
theorem β81_Ex2_pow_five : β81_Ex2 ^ 5 = algebraMap (ZMod 3) GF81_Ex2 2 := by
  have hdec : vecPow m81Ex2 40 = vecConst 2 := by decide
  rw [β81_Ex2, ← pow_mul, ← vecEval_vecPow α81_Ex2_pow_four_vecEval 40, hdec, vecEval_vecConst]

/-- $\zeta_1 = \alpha^{20}$ is a primitive $4$-th root of unity in `GF81_Ex2`. -/
theorem isPrimitiveRoot_ζ1_81_Ex2 : IsPrimitiveRoot ζ1_81_Ex2 4 := by
  refine isPrimitiveRoot_of_pow_ne_one (by decide) ?_ ?_
  · rw [ζ1_81_Ex2, ← pow_mul]
    exact α81_Ex2_pow_80
  · intro k hk0 hk4 h
    rw [ζ1_81_Ex2, ← pow_mul, ← vecEval_vecPow α81_Ex2_pow_four_vecEval (20 * k),
      ← vecEval_vecOne α81_Ex2] at h
    have heq := vecEval_α81_Ex2_inj h
    have hfalse : ¬ (0 < k ∧ k < 4 ∧ vecPow m81Ex2 (20 * k) = vecOne) := by
      rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl <;> decide
    exact hfalse ⟨hk0, hk4, heq⟩

/-- $\zeta_2 = \alpha^{16}$ is a primitive $5$-th root of unity in `GF81_Ex2`. -/
theorem isPrimitiveRoot_ζ2_81_Ex2 : IsPrimitiveRoot ζ2_81_Ex2 5 := by
  refine isPrimitiveRoot_of_pow_ne_one (by decide) ?_ ?_
  · rw [ζ2_81_Ex2, ← pow_mul]
    exact α81_Ex2_pow_80
  · intro k hk0 hk5 h
    rw [ζ2_81_Ex2, ← pow_mul, ← vecEval_vecPow α81_Ex2_pow_four_vecEval (16 * k),
      ← vecEval_vecOne α81_Ex2] at h
    have heq := vecEval_α81_Ex2_inj h
    have hfalse : ¬ (0 < k ∧ k < 5 ∧ vecPow m81Ex2 (16 * k) = vecOne) := by
      rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl <;> decide
    exact hfalse ⟨hk0, hk5, heq⟩

/-- The $4 \times 5$ array $c$ over $\mathbb{F}_3$ for the 2-D FFFT calculation. -/
def example2Array : Matrix (Fin 4) (Fin 5) (ZMod 3) :=
  !![2, 0, 2, 0, 0;
     1, 2, 0, 0, 0;
     0, 0, 0, 0, 0;
     0, 0, 0, 0, 0]

theorem example2Array_def :
    example2Array =
      !![2, 0, 2, 0, 0;
         1, 2, 0, 0, 0;
         0, 0, 0, 0, 0;
         0, 0, 0, 0, 0] := by
  rfl

private def example2Exps : Matrix (Fin 4) (Fin 5) ℕ :=
  !![33, 17, 30, 73, 57;
     59, 19, 10, 11, 51;
     12, 50, 20, 50, 28;
     70, 36, 60,  4, 70]

private lemma ffft2D_example2Array_apply (θ : Fin 4) (φ : Fin 5) :
    ffft2D γ81_Ex2 β81_Ex2 ζ1_81_Ex2 ζ2_81_Ex2 example2Array θ φ =
      α81_Ex2 ^ example2Exps θ φ := by
  have hffft : ffft2D γ81_Ex2 β81_Ex2 ζ1_81_Ex2 ζ2_81_Ex2 example2Array θ φ =
      evalArray example2Array (α81_Ex2 ^ (10 + 20 * θ.1)) (α81_Ex2 ^ (8 + 16 * φ.1)) := by
    rw [← evalArray_eq_ffft2D]
    congr 1
    · rw [γ81_Ex2, ζ1_81_Ex2, pow_add, pow_mul]
    · rw [β81_Ex2, ζ2_81_Ex2, pow_add, pow_mul]
  have hdec : ∀ (θ : Fin 4) (φ : Fin 5),
      vecEvalArray m81Ex2 (10 + 20 * θ.1) (8 + 16 * φ.1) example2Array =
        vecPow m81Ex2 (example2Exps θ φ) := by
    decide
  rw [hffft, ← vecEval_vecEvalArray α81_Ex2_pow_four_vecEval α81_Ex2_pow_80, hdec θ φ,
    vecEval_vecPow α81_Ex2_pow_four_vecEval]

/-- Verification of all $20$ entries of
`ffft2D γ81_Ex2 β81_Ex2 ζ1_81_Ex2 ζ2_81_Ex2 example2Array`. -/
theorem ffft2D_example2Array_eq :
    ffft2D γ81_Ex2 β81_Ex2 ζ1_81_Ex2 ζ2_81_Ex2 example2Array =
      !![α81_Ex2 ^ 33, α81_Ex2 ^ 17, α81_Ex2 ^ 30, α81_Ex2 ^ 73, α81_Ex2 ^ 57;
         α81_Ex2 ^ 59, α81_Ex2 ^ 19, α81_Ex2 ^ 10, α81_Ex2 ^ 11, α81_Ex2 ^ 51;
         α81_Ex2 ^ 12, α81_Ex2 ^ 50, α81_Ex2 ^ 20, α81_Ex2 ^ 50, α81_Ex2 ^ 28;
         α81_Ex2 ^ 70, α81_Ex2 ^ 36, α81_Ex2 ^ 60, α81_Ex2 ^ 4,  α81_Ex2 ^ 70] := by
  ext θ φ
  rw [ffft2D_example2Array_apply]
  fin_cases θ <;> fin_cases φ <;> rfl

/-- The $(0, 0)$ spectral entry of `example2Array` is $\alpha^{33}$. -/
theorem ffft2D_example2Array_00 :
    ffft2D γ81_Ex2 β81_Ex2 ζ1_81_Ex2 ζ2_81_Ex2 example2Array 0 0 = α81_Ex2 ^ 33 := by
  simpa [example2Exps] using ffft2D_example2Array_apply 0 0

/-- 2-D IFFFT recovers `example2Array` from its 2-D FFFT. -/
theorem iffft2D_ffft2D_example2Array :
    iffft2D γ81_Ex2 β81_Ex2 ζ1_81_Ex2 ζ2_81_Ex2
        (ffft2D γ81_Ex2 β81_Ex2 ζ1_81_Ex2 ζ2_81_Ex2 example2Array) =
      example2Array.map (algebraMap (ZMod 3) GF81_Ex2) := by
  have hα0 : α81_Ex2 ≠ 0 :=
    pow_ne_zero_iff (by decide : 80 ≠ 0) |>.mp (by rw [α81_Ex2_pow_80]; exact one_ne_zero)
  have h4 : (4 : GF81_Ex2) ≠ 0 := by
    simpa [map_ofNat] using fun h ↦ (by decide : (4 : ZMod 3) ≠ 0)
      ((algebraMap (ZMod 3) GF81_Ex2).injective (h.trans (map_zero _).symm))
  have h5 : (5 : GF81_Ex2) ≠ 0 := by
    simpa [map_ofNat] using fun h ↦ (by decide : (5 : ZMod 3) ≠ 0)
      ((algebraMap (ZMod 3) GF81_Ex2).injective (h.trans (map_zero _).symm))
  exact iffft2D_ffft2D (pow_ne_zero 10 hα0) (pow_ne_zero 8 hα0)
    isPrimitiveRoot_ζ1_81_Ex2 isPrimitiveRoot_ζ2_81_Ex2 h4 h5 example2Array

end Example2

end Papers.arxiv_2505_06201
end
