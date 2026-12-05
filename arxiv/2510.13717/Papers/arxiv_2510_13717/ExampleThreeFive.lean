module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen-Yu Chi, Ming Hsuan Kang, Yu Hsuan
   Hsieh, "Algebraic Constructions of Universal Cycles on Grassmannians G_q(2,n)",
   arXiv:2510.13717v1, https://arxiv.org/abs/2510.13717v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_13717.UniversalCycle
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.AdjoinRoot

import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Trace

/-!
# Explicit Dual-Universal Cycle on $G_3(2, 5)$ and $G_3(3, 5)$

Formalization of the $(q, n) = (3, 5)$ dual-universal construction from the Additional Remark of
`arXiv:2510.13717` under standard Lean axioms. Proves irreducibility of
$f_{3,5}(x) = 1 + 2x + x^5 \in \mathbb{F}_3[x]$, constructs $E_{3,5} = \mathbb{F}_3[x]/(f_{3,5})$
with root $\alpha_{3,5}$, builds an $\mathbb{F}_3^5$ coordinate model for any degree-$5$
extension $(E, \alpha)$ satisfying $1 + 2\alpha + \alpha^5 = 0$, and proves that
$(1, 54, 82, 18, 2, 3, 9, 162, 6, 27)$ generates a cycle of period $1210$ simultaneously universal
on $\mathrm{Gr}_{\mathbb{F}_3}(2, E)$ and $\mathrm{Gr}_{\mathbb{F}_3}(3, E)$.

## Main declarations

* `Papers.«arxiv-2510.13717».f35`, `Papers.«arxiv-2510.13717».irreducible_f35`,
  `Papers.«arxiv-2510.13717».E35`, `Papers.«arxiv-2510.13717».α35`: canonical field
  $\mathbb{F}_{3^5}$.
* `Papers.«arxiv-2510.13717».c35`, `Papers.«arxiv-2510.13717».c35_ratioOrbit_bijective`,
  `Papers.«arxiv-2510.13717».ratioOrbitMk_pow_81_eq_82`,
  `Papers.«arxiv-2510.13717».frobeniusRatioOrbit_orbits_three_five`: explicit $10$-element
  representative system and Frobenius orbits.
* `Papers.«arxiv-2510.13717».betaSeq_c35_periodic`,
  `Papers.«arxiv-2510.13717».isUniversalCycle_c35_primal`,
  `Papers.«arxiv-2510.13717».isUniversalCycle_c35_dual`,
  `Papers.«arxiv-2510.13717».exampleThreeFive_dualUniversal`: simultaneous period-$1210$ universal
  cycle on $G_3(2, 5)$ and $G_3(3, 5)$.

## Source correspondence

* Additional Remark ($(q, n) = (3, 5)$) of `arXiv:2510.13717`.
-/

public section

namespace Papers.arxiv_2510_13717

open scoped MatrixGroups
open Polynomial (X C)

section CanonicalField

/-- The primitive quintic polynomial $f_{3,5}(x) = 1 + 2x + x^5 \in \mathbb{F}_3[x]$. -/
noncomputable def f35 : Polynomial (ZMod 3) := 1 + 2 * X + X ^ 5
/-- Unfolding characterization of `f35`. -/
theorem f35_def : f35 = 1 + 2 * X + X ^ 5 := by rfl
/-- The polynomial `f35` is monic. -/
theorem f35_monic : f35.Monic := by
  rw [f35_def]
  have h1 : (1 + 2 * X : Polynomial (ZMod 3)).degree ≤ 1 :=
    (Polynomial.degree_add_le _ _).trans <| max_le (by simp) <| by
      rw [show (2 : Polynomial (ZMod 3)) = C 2 from (map_ofNat C 2).symm]
      exact (Polynomial.degree_mul_le _ _).trans
        (by simpa using add_le_add (Polynomial.degree_C_le (a := (2 : ZMod 3))) le_rfl)
  exact (Polynomial.monic_X_pow 5).add_of_right (lt_of_le_of_lt h1 (by simp))
/-- The polynomial `f35` has degree $5$. -/
theorem f35_natDegree : f35.natDegree = 5 := by
  rw [f35_def]
  have h1 : (1 + 2 * X : Polynomial (ZMod 3)).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans <| max_le (by simp) <| by
      rw [show (2 : Polynomial (ZMod 3)) = C 2 from (map_ofNat C 2).symm]
      exact Polynomial.natDegree_mul_le.trans (by simp)
  have hlt : (1 + 2 * X : Polynomial (ZMod 3)).natDegree <
      (X ^ 5 : Polynomial (ZMod 3)).natDegree := by simp only [Polynomial.natDegree_X_pow]; omega
  simpa using Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt
private lemma f35_div_quad (a b : ZMod 3) :
    f35 = (X ^ 3 - C a * X ^ 2 + C (a ^ 2 - b) * X + C (2 * a * b - a ^ 3)) *
        (X ^ 2 + C a * X + C b) +
      (C (2 - 3 * a ^ 2 * b + b ^ 2 + a ^ 4) * X + C (1 - 2 * a * b ^ 2 + a ^ 3 * b)) := by
  rw [f35_def]
  have h2 : (2 : Polynomial (ZMod 3)) = C 2 := (map_ofNat C 2).symm
  have h3 : (3 : Polynomial (ZMod 3)) = C 3 := (map_ofNat C 3).symm
  simp only [map_sub, map_add, map_mul, map_pow, map_one, ← h2, ← h3]; ring
/-- The polynomial $f_{3,5}(x) = 1 + 2x + x^5$ is irreducible over $\mathbb{F}_3$. -/
theorem irreducible_f35 : Irreducible f35 := by
  have hf1 : f35 ≠ 1 := fun h ↦ by
    have := congr_arg Polynomial.natDegree h; rw [f35_natDegree] at this; simp at this
  rw [f35_monic.irreducible_iff_lt_natDegree_lt hf1, f35_natDegree]
  intro q hqm hqdeg hdvd; rw [show (5 / 2 : ℕ) = 2 by rfl, Finset.mem_Ioc] at hqdeg
  rcases (by omega : q.natDegree = 1 ∨ q.natDegree = 2) with hq1 | hq2
  · have hq : q = X - C (-q.coeff 0) := by
      have h := Polynomial.eq_X_add_C_of_natDegree_le_one hq1.le
      rw [← hq1, Polynomial.coeff_natDegree, hqm.leadingCoeff, map_one, one_mul] at h
      simpa [sub_neg_eq_add] using h
    rw [hq, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, f35_def] at hdvd
    simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_pow] at hdvd
    exact (by decide : ∀ x : ZMod 3, (1 + 2 * x + x ^ 5 : ZMod 3) ≠ 0) _ hdvd
  · have hc2 : q.coeff 2 = 1 := by rw [← hq2, Polynomial.coeff_natDegree]; exact hqm.leadingCoeff
    have hq : q = X ^ 2 + C (q.coeff 1) * X + C (q.coeff 0) := by
      ext k; rcases k with _ | _ | _ | k
      · simp [Polynomial.coeff_X_pow]
      · simp [Polynomial.coeff_X_pow]
      · simp [hc2, Polynomial.coeff_X_pow]
      · simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
          Polynomial.coeff_X_pow, Nat.reduceEqDiff, ↓reduceIte, Polynomial.coeff_mul_X,
          Polynomial.coeff_C_succ, add_zero]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    set a := q.coeff 1; set b := q.coeff 0
    let r1 : ZMod 3 := 2 - 3 * a ^ 2 * b + b ^ 2 + a ^ 4
    let r0 : ZMod 3 := 1 - 2 * a * b ^ 2 + a ^ 3 * b
    have hrem : q ∣ C r1 * X + C r0 := by
      rw [show C r1 * X + C r0 =
          f35 - (X ^ 3 - C a * X ^ 2 + C (a ^ 2 - b) * X + C (2 * a * b - a ^ 3)) * q from by
        rw [hq, f35_div_quad a b]; ring]
      exact dvd_sub hdvd (dvd_mul_left _ _)
    have hno9 : ∀ x y : ZMod 3, ¬ (2 - 3 * x ^ 2 * y + y ^ 2 + x ^ 4 = 0 ∧
        1 - 2 * x * y ^ 2 + x ^ 3 * y = 0) := by decide
    have hc1 : (C r1 * X + C r0).coeff 1 = r1 := by simp
    have hc0 : (C r1 * X + C r0).coeff 0 = r0 := by simp
    have hne0 : C r1 * X + C r0 ≠ 0 := fun hz ↦ by
      rw [hz, Polynomial.coeff_zero] at hc1 hc0; exact hno9 a b ⟨hc1.symm, hc0.symm⟩
    have hr : (C r1 * X + C r0).natDegree ≤ 1 := (Polynomial.natDegree_add_le _ _).trans
      (max_le (Polynomial.natDegree_mul_le.trans (by simp)) (by simp))
    exact hqm.not_dvd_of_natDegree_lt hne0 (by omega) hrem
/-- Canonical field $E_{3,5} = \mathbb{F}_3[x]/(1 + 2x + x^5) \cong \mathbb{F}_{3^5}$. -/
def E35 : Type := AdjoinRoot f35
/-- Field instance on `E35` from irreducibility of `f35`. -/
noncomputable instance instFieldE35 : Field E35 :=
  let _ : Fact (Irreducible f35) := ⟨irreducible_f35⟩
  inferInstanceAs (Field (AdjoinRoot f35))
/-- $\mathbb{F}_3$-algebra instance on `E35`. -/
noncomputable instance instAlgebraE35 : Algebra (ZMod 3) E35 :=
  inferInstanceAs (Algebra (ZMod 3) (AdjoinRoot f35))
/-- Finiteness of `E35`. -/
instance instFiniteE35 : Finite E35 :=
  let _ : Module.Finite (ZMod 3) E35 := f35_monic.finite_adjoinRoot
  Module.finite_of_finite (ZMod 3)
/-- Dimension $[E_{3,5} : \mathbb{F}_3] = 5$. -/
theorem finrank_E35 : Module.finrank (ZMod 3) E35 = 5 := by
  change Module.finrank (ZMod 3) (AdjoinRoot f35) = 5
  rw [(AdjoinRoot.powerBasis' f35_monic).finrank, AdjoinRoot.powerBasis'_dim, f35_natDegree]
/-- Canonical primitive element $\alpha_{3,5} = x \bmod f_{3,5} \in E_{3,5}$. -/
noncomputable def α35 : E35 := AdjoinRoot.root f35
/-- Defining relation $1 + 2\alpha_{3,5} + \alpha_{3,5}^5 = 0$ in `E35`. -/
theorem α35_root : 1 + 2 * α35 + α35 ^ 5 = 0 := by
  have h : Polynomial.aeval α35 f35 = 0 := by
    change Polynomial.aeval (AdjoinRoot.root f35) f35 = 0
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  rw [f35_def] at h
  simpa [map_add, map_one, map_mul, map_ofNat, Polynomial.aeval_X, map_pow] using h

end CanonicalField

section CoordinateModel

private def one3 : Fin 5 → ZMod 3 := ![1, 0, 0, 0, 0]
private def alphaVec3 : Fin 5 → ZMod 3 := ![0, 1, 0, 0, 0]
private def force3 {α : Type} (x : ZMod 3) (k : ZMod 3 → α) : α :=
  match x.val with | 0 => k 0 | 1 => k 1 | _ => k 2
private lemma force3_eq {α : Type} (x : ZMod 3) (k : ZMod 3 → α) : force3 x k = k x := by
  fin_cases x <;> rfl
private def forceVec3 {α : Type} (v : Fin 5 → ZMod 3) (k : (Fin 5 → ZMod 3) → α) : α :=
  force3 (v 0) fun b0 ↦ force3 (v 1) fun b1 ↦ force3 (v 2) fun b2 ↦
    force3 (v 3) fun b3 ↦ force3 (v 4) fun b4 ↦ k ![b0, b1, b2, b3, b4]
private lemma forceVec3_eq {α : Type} (v : Fin 5 → ZMod 3) (k : (Fin 5 → ZMod 3) → α) :
    forceVec3 v k = k v := by
  simp only [forceVec3, force3_eq]; congr 1; ext i; fin_cases i <;> rfl
/-- Multiplication in $\mathbb{F}_3[x]/(1 + 2x + x^5)$ on $\mathbb{F}_3^5$ ($x^5 = x + 2$). -/
def vecMul3 (u v : Fin 5 → ZMod 3) : Fin 5 → ZMod 3 :=
  let c5 := u 1 * v 4 + u 2 * v 3 + u 3 * v 2 + u 4 * v 1
  let c6 := u 2 * v 4 + u 3 * v 3 + u 4 * v 2
  let c7 := u 3 * v 4 + u 4 * v 3; let c8 := u 4 * v 4
  ![u 0 * v 0 + 2 * c5, u 0 * v 1 + u 1 * v 0 + c5 + 2 * c6,
    u 0 * v 2 + u 1 * v 1 + u 2 * v 0 + c6 + 2 * c7,
    u 0 * v 3 + u 1 * v 2 + u 2 * v 1 + u 3 * v 0 + c7 + 2 * c8,
    u 0 * v 4 + u 1 * v 3 + u 2 * v 2 + u 3 * v 1 + u 4 * v 0 + c8]
/-- Unfolding characterization of `vecMul3`. -/
theorem vecMul3_def (u v : Fin 5 → ZMod 3) : vecMul3 u v =
    ![u 0 * v 0 + 2 * (u 1 * v 4 + u 2 * v 3 + u 3 * v 2 + u 4 * v 1),
      u 0 * v 1 + u 1 * v 0 + (u 1 * v 4 + u 2 * v 3 + u 3 * v 2 + u 4 * v 1) +
        2 * (u 2 * v 4 + u 3 * v 3 + u 4 * v 2),
      u 0 * v 2 + u 1 * v 1 + u 2 * v 0 + (u 2 * v 4 + u 3 * v 3 + u 4 * v 2) +
        2 * (u 3 * v 4 + u 4 * v 3),
      u 0 * v 3 + u 1 * v 2 + u 2 * v 1 + u 3 * v 0 + (u 3 * v 4 + u 4 * v 3) + 2 * (u 4 * v 4),
      u 0 * v 4 + u 1 * v 3 + u 2 * v 2 + u 3 * v 1 + u 4 * v 0 + u 4 * v 4] := by rfl
private def vecPow3Aux : ℕ → ℕ → Fin 5 → ZMod 3
  | 0, _ => one3 | _ + 1, 0 => one3
  | fuel + 1, n => forceVec3 (vecPow3Aux fuel (n / 2)) fun h ↦
      forceVec3 (vecMul3 h h) fun sq ↦
        if n % 2 = 0 then sq else forceVec3 (vecMul3 sq alphaVec3) id
/-- Fast structural binary-squaring power of $x$ in $\mathbb{F}_3[x]/(1 + 2x + x^5)$. -/
def vecPow3 (n : ℕ) : Fin 5 → ZMod 3 := vecPow3Aux n n
/-- Base case `vecPow3 0 = ![1, 0, 0, 0, 0]`. -/
@[simp] theorem vecPow3_zero : vecPow3 0 = ![1, 0, 0, 0, 0] := by rfl
/-- Coordinate trace functional $\mathrm{Tr}(v_0, v_1, v_2, v_3, v_4) = 2v_0 + v_4$. -/
def vecTr3 (v : Fin 5 → ZMod 3) : ZMod 3 := 2 * v 0 + v 4
/-- Unfolding characterization of `vecTr3`. -/
theorem vecTr3_def : vecTr3 = fun v : Fin 5 → ZMod 3 ↦ 2 * v 0 + v 4 := by rfl
/-- Evaluation of `vecTr3`. -/
@[simp] theorem vecTr3_apply (v : Fin 5 → ZMod 3) : vecTr3 v = 2 * v 0 + v 4 := by rfl
private def traceCoeff3 (k : Fin 5) : ZMod 3 := ![2, 0, 0, 0, 1] k

variable (E : Type*) [Field E] [Algebra (ZMod 3) E] (α : E)

/-- Minimal polynomial of $\alpha$ over $\mathbb{F}_3$ is `f35`. -/
theorem minpoly_eq_f35 (hα : 1 + 2 * α + α ^ 5 = 0) : minpoly (ZMod 3) α = f35 := by
  refine (minpoly.eq_of_irreducible_of_monic irreducible_f35 ?_ f35_monic).symm
  rw [f35_def]
  simpa only [map_add, map_one, map_mul, map_ofNat, Polynomial.aeval_X, map_pow] using hα
/-- Coordinate embedding $(v_0, \dots, v_4) \mapsto \sum_{i = 0}^4 v_i \alpha^i$ into $E$. -/
def vecToField3 (v : Fin 5 → ZMod 3) : E :=
  ∑ i : Fin 5, algebraMap (ZMod 3) E (v i) * α ^ i.1
/-- Unfolding characterization of `vecToField3`. -/
theorem vecToField3_def : vecToField3 E α = fun v : Fin 5 → ZMod 3 ↦
    ∑ i : Fin 5, algebraMap (ZMod 3) E (v i) * α ^ i.1 := by rfl
/-- Evaluation of `vecToField3`. -/
@[simp] theorem vecToField3_apply (v : Fin 5 → ZMod 3) :
    vecToField3 E α v = ∑ i : Fin 5, algebraMap (ZMod 3) E (v i) * α ^ i.1 := by rfl
private lemma vecToField3_add (u v : Fin 5 → ZMod 3) :
    vecToField3 E α (u + v) = vecToField3 E α u + vecToField3 E α v := by
  simp only [vecToField3_apply, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
private lemma vecToField3_smul (c : ZMod 3) (v : Fin 5 → ZMod 3) :
    vecToField3 E α (c • v) = c • vecToField3 E α v := by
  rw [vecToField3_apply, vecToField3_apply,
    Algebra.smul_def (R := ZMod 3) (A := E), Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]
private lemma vecToField3_sum {ι : Type*} (s : Finset ι) (f : ι → Fin 5 → ZMod 3) :
    vecToField3 E α (∑ j ∈ s, f j) = ∑ j ∈ s, vecToField3 E α (f j) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, vecToField3_add, ih]
private lemma vecToField3_one3 : vecToField3 E α one3 = 1 := by simp [one3, Fin.sum_univ_five]
private lemma vecToField3_alphaVec3 : vecToField3 E α alphaVec3 = α := by
  simp [alphaVec3, Fin.sum_univ_five]
/-- Linear equivalence $\mathbb{F}_3^5 \simeq_{\mathbb{F}_3} E$. -/
noncomputable def vecToField3LinearEquiv [Finite E]
    (hfin : Module.finrank (ZMod 3) E = 5) (hα : 1 + 2 * α + α ^ 5 = 0) :
    (Fin 5 → ZMod 3) ≃ₗ[ZMod 3] E := by
  have hli : LinearIndependent (ZMod 3) (fun i : Fin 5 ↦ α ^ i.1) := by
    have h := linearIndependent_pow (K := ZMod 3) α
    rwa [minpoly_eq_f35 E α hα, f35_natDegree] at h
  let f : (Fin 5 → ZMod 3) →ₗ[ZMod 3] E :=
    { toFun := vecToField3 E α, map_add' := vecToField3_add E α
      map_smul' := vecToField3_smul E α }
  have hinj : Function.Injective f := (injective_iff_map_eq_zero f).mpr fun v hv ↦ funext <|
    Fintype.linearIndependent_iff.mp hli v (by simpa [f, Algebra.smul_def] using hv)
  let _ := Fintype.ofFinite E
  refine LinearEquiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, ?_⟩)
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card, Fintype.card_eq_nat_card,
    Module.natCard_eq_pow_finrank (K := ZMod 3) (V := E), hfin, Nat.card_zmod]
/-- Evaluation of `vecToField3LinearEquiv`. -/
@[simp] theorem vecToField3LinearEquiv_apply [Finite E]
    (hfin : Module.finrank (ZMod 3) E = 5) (hα : 1 + 2 * α + α ^ 5 = 0) (v : Fin 5 → ZMod 3) :
    vecToField3LinearEquiv E α hfin hα v = vecToField3 E α v := by simp [vecToField3LinearEquiv]
/-- Injectivity of `vecToField3 E α`. -/
theorem vecToField3_injective [Finite E] (hfin : Module.finrank (ZMod 3) E = 5)
    (hα : 1 + 2 * α + α ^ 5 = 0) : Function.Injective (vecToField3 E α) :=
  (vecToField3LinearEquiv E α hfin hα).injective
/-- `vecToField3 E α` preserves and reflects $\mathbb{F}_3$-linear independence. -/
theorem vecToField3_linearIndependent_iff [Finite E] (hfin : Module.finrank (ZMod 3) E = 5)
    (hα : 1 + 2 * α + α ^ 5 = 0) {ι : Type*} (u : ι → Fin 5 → ZMod 3) :
    LinearIndependent (ZMod 3) (fun j ↦ vecToField3 E α (u j)) ↔ LinearIndependent (ZMod 3) u :=
  LinearMap.linearIndependent_iff
    (vecToField3LinearEquiv E α hfin hα : (Fin 5 → ZMod 3) →ₗ[ZMod 3] E) (LinearEquiv.ker _)
/-- Criterion for `vecToField3 E α v` to lie outside $\mathbb{F}_3 \subseteq E$. -/
theorem vecToField3_notMem_range_iff [Finite E] (hfin : Module.finrank (ZMod 3) E = 5)
    (hα : 1 + 2 * α + α ^ 5 = 0) (v : Fin 5 → ZMod 3) :
    vecToField3 E α v ∉ Set.range (algebraMap (ZMod 3) E) ↔
      v 1 ≠ 0 ∨ v 2 ≠ 0 ∨ v 3 ≠ 0 ∨ v 4 ≠ 0 := by
  have hmem : vecToField3 E α v ∈ Set.range (algebraMap (ZMod 3) E) ↔
      v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0 ∧ v 4 = 0 := by
    refine ⟨fun ⟨c, hc⟩ ↦ ?_,
      fun ⟨h1, h2, h3, h4⟩ ↦ ⟨v 0, by simp [Fin.sum_univ_five, h1, h2, h3, h4]⟩⟩
    have heq : c • one3 = v := vecToField3_injective E α hfin hα
      (by rw [vecToField3_smul, vecToField3_one3, Algebra.smul_def, mul_one, hc])
    exact ⟨by simpa [one3] using (congr_fun heq 1).symm,
      by simpa [one3] using (congr_fun heq 2).symm,
      by simpa [one3] using (congr_fun heq 3).symm, by simpa [one3] using (congr_fun heq 4).symm⟩
  rw [hmem]; tauto
private lemma mul_deg4_eq {R : Type*} [CommRing R] {r : R} (h5 : r ^ 5 = 2 + r)
    (x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 : R) :
    (x0 + x1 * r + x2 * r ^ 2 + x3 * r ^ 3 + x4 * r ^ 4) *
      (y0 + y1 * r + y2 * r ^ 2 + y3 * r ^ 3 + y4 * r ^ 4) =
    (x0 * y0 + 2 * (x1 * y4 + x2 * y3 + x3 * y2 + x4 * y1)) + (x0 * y1 + x1 * y0 +
      (x1 * y4 + x2 * y3 + x3 * y2 + x4 * y1) + 2 * (x2 * y4 + x3 * y3 + x4 * y2)) * r +
    (x0 * y2 + x1 * y1 + x2 * y0 + (x2 * y4 + x3 * y3 + x4 * y2) +
      2 * (x3 * y4 + x4 * y3)) * r ^ 2 +
    (x0 * y3 + x1 * y2 + x2 * y1 + x3 * y0 + (x3 * y4 + x4 * y3) + 2 * (x4 * y4)) * r ^ 3 +
    (x0 * y4 + x1 * y3 + x2 * y2 + x3 * y1 + x4 * y0 + x4 * y4) * r ^ 4 := by
  have h6 : r ^ 6 = 2 * r + r ^ 2 := by rw [pow_succ, h5]; ring
  have h7 : r ^ 7 = 2 * r ^ 2 + r ^ 3 := by rw [pow_succ, h6]; ring
  have h8 : r ^ 8 = 2 * r ^ 3 + r ^ 4 := by rw [pow_succ, h7]; ring
  linear_combination (x1 * y4 + x2 * y3 + x3 * y2 + x4 * y1) * h5 +
    (x2 * y4 + x3 * y3 + x4 * y2) * h6 + (x3 * y4 + x4 * y3) * h7 + (x4 * y4) * h8
/-- `vecToField3 E α` turns `vecMul3` into multiplication in $E$. -/
theorem vecToField3_vecMul3 (hα : 1 + 2 * α + α ^ 5 = 0) (u v : Fin 5 → ZMod 3) :
    vecToField3 E α (vecMul3 u v) = vecToField3 E α u * vecToField3 E α v := by
  have h3 : (3 : E) = 0 := by
    rw [← map_ofNat (algebraMap (ZMod 3) E) 3, show (3 : ZMod 3) = 0 by decide, map_zero]
  have h5 : α ^ 5 = 2 + α := by linear_combination hα - h3 * (1 + α)
  have hsum : ∀ w : Fin 5 → ZMod 3, vecToField3 E α w = algebraMap (ZMod 3) E (w 0) +
      algebraMap (ZMod 3) E (w 1) * α + algebraMap (ZMod 3) E (w 2) * α ^ 2 +
      algebraMap (ZMod 3) E (w 3) * α ^ 3 + algebraMap (ZMod 3) E (w 4) * α ^ 4 :=
    fun w ↦ by simp [Fin.sum_univ_five]
  rw [hsum (vecMul3 u v), hsum u, hsum v, vecMul3_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    map_add, map_mul, map_ofNat]
  exact (mul_deg4_eq h5 _ _ _ _ _ _ _ _ _ _).symm
/-- `vecToField3 E α` evaluates `vecPow3 n` to $\alpha^n$. -/
theorem vecToField3_vecPow3 (hα : 1 + 2 * α + α ^ 5 = 0) (n : ℕ) :
    vecToField3 E α (vecPow3 n) = α ^ n := by
  have haux : ∀ fuel k : ℕ, k < 2 ^ fuel → vecToField3 E α (vecPow3Aux fuel k) = α ^ k := by
    intro fuel; induction fuel with
    | zero => intro k hk; obtain rfl : k = 0 := by simp at hk; omega
              rw [vecPow3Aux, vecToField3_one3, pow_zero]
    | succ fuel ih =>
      intro k hk; rcases k with _ | m
      · rw [vecPow3Aux, vecToField3_one3, pow_zero]
      · rw [vecPow3Aux, forceVec3_eq, forceVec3_eq]
        · have hsq := ih ((m + 1) / 2) (by rw [pow_succ'] at hk; omega)
          have h2 : vecToField3 E α (vecMul3 (vecPow3Aux fuel ((m + 1) / 2))
              (vecPow3Aux fuel ((m + 1) / 2))) = α ^ (2 * ((m + 1) / 2)) := by
            rw [vecToField3_vecMul3 E α hα, hsq, ← pow_add, two_mul]
          by_cases he : (m + 1) % 2 = 0
          · simp only [he, ↓reduceIte, h2]; congr 1; omega
          · simp only [he, ↓reduceIte, forceVec3_eq, id_eq]
            rw [vecToField3_vecMul3 E α hα, h2, vecToField3_alphaVec3, ← pow_succ]; congr 1; omega
        · exact Nat.succ_ne_zero m
  exact haux n n Nat.lt_two_pow_self
/-- Exact trace formula $\mathrm{Tr}_{E/\mathbb{F}_3}(\mathrm{vecToField3}(v)) = 2v_0 + v_4$. -/
theorem trace_vecToField3 [Finite E] (hfin : Module.finrank (ZMod 3) E = 5)
    (hα : 1 + 2 * α + α ^ 5 = 0) (v : Fin 5 → ZMod 3) :
    Algebra.trace (ZMod 3) E (vecToField3 E α v) = vecTr3 v := by
  have htr_pow : ∀ k : Fin 5, Algebra.trace (ZMod 3) E (α ^ k.1) = traceCoeff3 k := fun k ↦ by
    have hvec : ∀ k : Fin 5,
        ∑ i ∈ Finset.range 5, vecPow3 (k.1 * 3 ^ i) = traceCoeff3 k • one3 := by decide
    refine (algebraMap (ZMod 3) E).injective ?_
    rw [FiniteField.algebraMap_trace_eq_sum_pow (ZMod 3) E, hfin, Nat.card_zmod]
    calc ∑ i ∈ Finset.range 5, (α ^ k.1) ^ (3 ^ i)
        = ∑ i ∈ Finset.range 5, vecToField3 E α (vecPow3 (k.1 * 3 ^ i)) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [← pow_mul, vecToField3_vecPow3 E α hα]
      _ = vecToField3 E α (traceCoeff3 k • one3) := by rw [← vecToField3_sum, hvec k]
      _ = algebraMap (ZMod 3) E (traceCoeff3 k) := by
            rw [vecToField3_smul, vecToField3_one3, Algebra.smul_def, mul_one]
  rw [vecToField3_apply, map_sum]
  calc ∑ k : Fin 5, Algebra.trace (ZMod 3) E (algebraMap (ZMod 3) E (v k) * α ^ k.1)
      = ∑ k : Fin 5, v k * traceCoeff3 k := Finset.sum_congr rfl fun k _ ↦ by
          rw [← Algebra.smul_def, map_smul, smul_eq_mul, htr_pow]
    _ = vecTr3 v := by simp [traceCoeff3, Fin.sum_univ_five, mul_comm]

omit [Algebra (ZMod 3) E] in
/-- The root $\alpha$ is nonzero in $E$. -/
theorem alpha_ne_zero_threeFive (hα : 1 + 2 * α + α ^ 5 = 0) : α ≠ 0 := fun hz ↦ by
  rw [hz, mul_zero, add_zero, zero_pow (by decide), add_zero] at hα; exact one_ne_zero hα
/-- Order relation $\alpha^{242} = 1$. -/
theorem alpha_pow_242 (hα : 1 + 2 * α + α ^ 5 = 0) : α ^ 242 = 1 := by
  have h : vecPow3 242 = one3 := by decide
  rw [← vecToField3_vecPow3 E α hα 242, h, vecToField3_one3]
/-- Half-order identity $\alpha^{121} = 2 = -1 \in \mathbb{F}_3^\times$. -/
theorem alpha_pow_121 (hα : 1 + 2 * α + α ^ 5 = 0) : α ^ 121 = algebraMap (ZMod 3) E 2 := by
  have h : vecPow3 121 = (2 : ZMod 3) • one3 := by decide
  rw [← vecToField3_vecPow3 E α hα 121, h, vecToField3_smul, vecToField3_one3,
    Algebra.smul_def, mul_one]
/-- The unit $\alpha \in E^\times$ is primitive of order $242 = 3^5 - 1$. -/
theorem orderOf_unit_alpha [Finite E] (hfin : Module.finrank (ZMod 3) E = 5)
    (hα : 1 + 2 * α + α ^ 5 = 0) :
    orderOf (Units.mk0 α (alpha_ne_zero_threeFive E α hα)) = 242 := by
  let u := Units.mk0 α (alpha_ne_zero_threeFive E α hα)
  have hdvd : orderOf u ∣ 242 := orderOf_dvd_of_pow_eq_one (Units.ext (alpha_pow_242 E α hα))
  have hproper : ∀ d ∈ Nat.divisors 242, d < 242 → d ∣ 121 ∨ d ∣ 22 := by decide
  have hne1 : vecPow3 121 ≠ one3 ∧ vecPow3 22 ≠ one3 := by decide
  have hpow : ∀ k, vecPow3 k ≠ one3 → ¬ orderOf u ∣ k := fun k hk hdiv ↦
    (vecToField3_injective E α hfin hα).ne hk <| by
      rw [vecToField3_vecPow3 E α hα, vecToField3_one3]
      exact congr_arg Units.val (orderOf_dvd_iff_pow_eq_one.mp hdiv)
  by_contra hne
  rcases hproper (orderOf u) (Nat.mem_divisors.mpr ⟨hdvd, by decide⟩)
      (lt_of_le_of_ne (Nat.le_of_dvd (by decide) hdvd) hne) with hdiv | hdiv
  · exact hpow 121 hne1.1 hdiv
  · exact hpow 22 hne1.2 hdiv
/-- Cardinality $|\Gamma| = |E^\times / \mathbb{F}_3^\times| = 121$. -/
theorem card_gammaGroup_three_five [Finite E] (hfin : Module.finrank (ZMod 3) E = 5) :
    Nat.card (GammaGroup (ZMod 3) E) = 121 := by rw [card_gammaGroup, Nat.card_zmod, hfin]; decide
/-- Cardinality $|\mathcal{C}| = 10$ for $(q, n) = (3, 5)$. -/
theorem card_ratioOrbit_three_five [Finite E] (hfin : Module.finrank (ZMod 3) E = 5) :
    Nat.card (RatioOrbit (ZMod 3) E) = 10 := by
  rw [card_ratioOrbit_of_odd_finrank (ZMod 3) E (by rw [hfin]; exact ⟨2, rfl⟩),
    Nat.card_zmod, hfin]; decide
/-- Cardinality $|\mathrm{Gr}_{\mathbb{F}_3}(2, E)| = 1210$. -/
theorem card_grassmannian_two_three_five [Finite E] (hfin : Module.finrank (ZMod 3) E = 5) :
    Nat.card (Grassmannian (ZMod 3) 2 E) = 1210 := by
  rw [card_grassmannian_two_eq_card_gammaGroup_mul_ratioOrbit (ZMod 3) E
      (by rw [hfin]; exact ⟨2, rfl⟩),
    card_gammaGroup_three_five E hfin, card_ratioOrbit_three_five E hfin]
/-- Cardinality $|\mathrm{Gr}_{\mathbb{F}_3}(3, E)| = 1210$. -/
theorem card_grassmannian_three_three_five [Finite E] (hfin : Module.finrank (ZMod 3) E = 5) :
    Nat.card (Grassmannian (ZMod 3) 3 E) = 1210 := by
  rw [Nat.card_congr (traceDualThreeToTwo (ZMod 3) E hfin),
    card_grassmannian_two_three_five E hfin]
/-- The class $\gamma(\alpha)$ generates $\Gamma = E^\times / \mathbb{F}_3^\times$. -/
theorem zpowers_gammaMk_alpha [Finite E] (hfin : Module.finrank (ZMod 3) E = 5)
    (hα : 1 + 2 * α + α ^ 5 = 0) :
    Subgroup.zpowers
      (gammaMk (ZMod 3) E (Units.mk0 α (alpha_ne_zero_threeFive E α hα))) = ⊤ := by
  let u := Units.mk0 α (alpha_ne_zero_threeFive E α hα); let γ := gammaMk (ZMod 3) E u
  have hpow121 : γ ^ 121 = 1 := by
    rw [← map_pow, gammaMk_eq_one_iff]; exact ⟨2, by simp [u, alpha_pow_121 E α hα]⟩
  have h242_dvd : 242 ∣ 2 * orderOf γ := by
    rw [← orderOf_unit_alpha E α hfin hα, orderOf_dvd_iff_pow_eq_one, mul_comm, pow_mul]
    obtain ⟨c, hc⟩ := (gammaMk_eq_one_iff (ZMod 3) E).mp
      (by rw [map_pow]; exact pow_orderOf_eq_one γ)
    have hc0 : c ≠ 0 := fun h ↦ (u ^ orderOf γ).ne_zero (by rw [h, map_zero] at hc; exact hc.symm)
    have hcu : u ^ orderOf γ = baseUnitsHom (ZMod 3) E (Units.mk0 c hc0) :=
      Units.ext (by rw [coe_baseUnitsHom_apply]; exact hc.symm)
    have hc2 : (Units.mk0 c hc0) ^ 2 = 1 :=
      Units.ext ((by decide : ∀ x : ZMod 3, x ≠ 0 → x ^ 2 = 1) c hc0)
    rw [hcu, ← map_pow, hc2, map_one]
  have hord : orderOf γ = 121 := Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hpow121) (by omega)
  have : Finite (GammaGroup (ZMod 3) E) := Finite.of_surjective _ (gammaMk_surjective _ _)
  exact Subgroup.eq_top_of_card_eq _
    (by rw [Nat.card_zpowers, hord, card_gammaGroup_three_five E hfin])

end CoordinateModel

section PrimalCycleThreeFive

private lemma eq_zero_of_mul_ne {a d : ZMod 3} (hd : d ≠ 0) (h : a * d = 0) : a = 0 :=
  (mul_eq_zero.mp h).resolve_right hd
private lemma one3_ne_zero {j : Fin 5} (hj : j ≠ 0) : one3 j = 0 := by
  fin_cases j <;> simp_all [one3]
private lemma linearIndependent_pair_of_det2_ne_zero {u v : Fin 5 → ZMod 3}
    {j₁ j₂ : Fin 5} (hdet : u j₁ * v j₂ - u j₂ * v j₁ ≠ 0) :
    LinearIndependent (ZMod 3) ![u, v] := by
  rw [Fintype.linearIndependent_iff]; intro f hsum i
  have h1 := congr_fun hsum j₁; have h2 := congr_fun hsum j₂
  simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 h2
  have hf0 := eq_zero_of_mul_ne hdet (by linear_combination v j₂ * h1 - v j₁ * h2 :
    f 0 * (u j₁ * v j₂ - u j₂ * v j₁) = 0)
  have hf1 := eq_zero_of_mul_ne hdet (by linear_combination -u j₂ * h1 + u j₁ * h2 :
    f 1 * (u j₁ * v j₂ - u j₂ * v j₁) = 0)
  fin_cases i <;> assumption
private lemma linearIndependent_one_pair_of_det2_ne_zero {u v : Fin 5 → ZMod 3}
    {j₁ j₂ : Fin 5} (hj₁ : j₁ ≠ 0) (hj₂ : j₂ ≠ 0)
    (hdet : u j₁ * v j₂ - u j₂ * v j₁ ≠ 0) : LinearIndependent (ZMod 3) ![one3, u, v] := by
  rw [Fintype.linearIndependent_iff]; intro f hsum i
  have h0 := congr_fun hsum 0; have h1 := congr_fun hsum j₁; have h2 := congr_fun hsum j₂
  simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0 h1 h2
  rw [one3_ne_zero hj₁, mul_zero, zero_add] at h1; rw [one3_ne_zero hj₂, mul_zero, zero_add] at h2
  have hf1 := eq_zero_of_mul_ne hdet (by linear_combination v j₂ * h1 - v j₁ * h2 :
    f 1 * (u j₁ * v j₂ - u j₂ * v j₁) = 0)
  have hf2 := eq_zero_of_mul_ne hdet (by linear_combination -u j₂ * h1 + u j₁ * h2 :
    f 2 * (u j₁ * v j₂ - u j₂ * v j₁) = 0)
  have hf0 : f 0 = 0 := by rw [hf1, hf2] at h0; simpa [one3] using h0
  fin_cases i <;> assumption
private def det3 (a b c : Fin 5 → ZMod 3) (j₁ j₂ j₃ : Fin 5) : ZMod 3 :=
  a j₁ * (b j₂ * c j₃ - b j₃ * c j₂) - a j₂ * (b j₁ * c j₃ - b j₃ * c j₁) +
    a j₃ * (b j₁ * c j₂ - b j₂ * c j₁)
private def triples4 : Fin 4 → Fin 5 × Fin 5 × Fin 5 :=
  ![(1, 2, 3), (1, 2, 4), (1, 3, 4), (2, 3, 4)]
private lemma linearIndependent_one_triple_of_det3_ne_zero {u v w : Fin 5 → ZMod 3}
    {j₁ j₂ j₃ : Fin 5} (hj₁ : j₁ ≠ 0) (hj₂ : j₂ ≠ 0) (hj₃ : j₃ ≠ 0)
    (hdet : det3 u v w j₁ j₂ j₃ ≠ 0) : LinearIndependent (ZMod 3) ![one3, u, v, w] := by
  rw [Fintype.linearIndependent_iff]; intro f hsum i
  have h0 := congr_fun hsum 0; have h1 := congr_fun hsum j₁
  have h2 := congr_fun hsum j₂; have h3 := congr_fun hsum j₃
  simp only [Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0 h1 h2 h3
  rw [one3_ne_zero hj₁, mul_zero, zero_add] at h1; rw [one3_ne_zero hj₂, mul_zero, zero_add] at h2
  rw [one3_ne_zero hj₃, mul_zero, zero_add] at h3
  have hf1 := eq_zero_of_mul_ne hdet <| show f 1 * det3 u v w j₁ j₂ j₃ = 0 by
    dsimp only [det3]; linear_combination (v j₂ * w j₃ - v j₃ * w j₂) * h1 -
      (v j₁ * w j₃ - v j₃ * w j₁) * h2 + (v j₁ * w j₂ - v j₂ * w j₁) * h3
  have hf2 := eq_zero_of_mul_ne hdet <| show f 2 * det3 u v w j₁ j₂ j₃ = 0 by
    dsimp only [det3]; linear_combination -(u j₂ * w j₃ - u j₃ * w j₂) * h1 +
      (u j₁ * w j₃ - u j₃ * w j₁) * h2 - (u j₁ * w j₂ - u j₂ * w j₁) * h3
  have hf3 := eq_zero_of_mul_ne hdet <| show f 3 * det3 u v w j₁ j₂ j₃ = 0 by
    dsimp only [det3]; linear_combination (u j₂ * v j₃ - u j₃ * v j₂) * h1 -
      (u j₁ * v j₃ - u j₃ * v j₁) * h2 + (u j₁ * v j₂ - u j₂ * v j₁) * h3
  have hf0 : f 0 = 0 := by rw [hf1, hf2, hf3] at h0; simpa [one3] using h0
  fin_cases i <;> assumption
private def checkDistinctDet3 (exps : Fin 10 → ℕ) : Bool :=
  (List.finRange 10).all fun i ↦ (List.finRange 10).all fun j ↦ !(i < j) ||
    forceVec3 (vecPow3 (exps i)) fun u ↦ forceVec3 (vecPow3 (exps j)) fun v ↦
      forceVec3 (vecMul3 u v) fun w ↦ (List.finRange 4).any fun t ↦
        decide (det3 u v w (triples4 t).1 (triples4 t).2.1 (triples4 t).2.2 ≠ 0)
private lemma of_checkDistinctDet3 {exps : Fin 10 → ℕ}
    (hchk : checkDistinctDet3 exps = true) {i j : Fin 10} (hij : i < j) :
    ∃ t : Fin 4, det3 (vecPow3 (exps i)) (vecPow3 (exps j))
      (vecMul3 (vecPow3 (exps i)) (vecPow3 (exps j)))
      (triples4 t).1 (triples4 t).2.1 (triples4 t).2.2 ≠ 0 := by
  simp only [checkDistinctDet3, List.all_eq_true, List.mem_finRange, Bool.or_eq_true,
    Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, forceVec3_eq,
    List.any_eq_true, decide_eq_true_eq, true_and, true_implies] at hchk
  exact (hchk i j).resolve_left (not_not_intro hij)
/-- Explicit exponent tuple $(1, 54, 82, 18, 2, 3, 9, 162, 6, 27)$ for $(q, n) = (3, 5)$. -/
def exps35 : Fin 10 → ℕ := ![1, 54, 82, 18, 2, 3, 9, 162, 6, 27]
/-- Unfolding characterization of `exps35`. -/
theorem exps35_def : exps35 = ![1, 54, 82, 18, 2, 3, 9, 162, 6, 27] := by rfl
private lemma exps35_nonBase :
    ∀ i : Fin 10, ∃ j : Fin 5, j ≠ 0 ∧ vecPow3 (exps35 i) j ≠ 0 := by decide
private lemma exps35_distinct_check : checkDistinctDet3 exps35 = true := by decide

variable (E : Type*) [Field E] [Algebra (ZMod 3) E] [Finite E]
  (hfin : Module.finrank (ZMod 3) E = 5) (α : E) (hα : 1 + 2 * α + α ^ 5 = 0)

include hfin hα in
/-- Construct $\alpha^k \in E \setminus \mathbb{F}_3$ from a nonzero coordinate check. -/
theorem alpha_pow_notMem_of_vecPow3 {k : ℕ} (hk : ∃ j : Fin 5, j ≠ 0 ∧ vecPow3 k j ≠ 0) :
    α ^ k ∉ Set.range (algebraMap (ZMod 3) E) := by
  rw [← vecToField3_vecPow3 E α hα k, vecToField3_notMem_range_iff E α hfin hα]
  obtain ⟨j, hj0, hj⟩ := hk
  fin_cases j <;> first | exact absurd rfl hj0 | exact Or.inl hj | exact Or.inr (Or.inl hj) |
    exact Or.inr (Or.inr (Or.inl hj)) | exact Or.inr (Or.inr (Or.inr hj))
include hfin hα in
private lemma ratioOrbitMk_ne_of_triples4 {a b : ℕ}
    {ha : α ^ a ∉ Set.range (algebraMap (ZMod 3) E)}
    {hb : α ^ b ∉ Set.range (algebraMap (ZMod 3) E)}
    (hdet : ∃ t : Fin 4, det3 (vecPow3 a) (vecPow3 b) (vecMul3 (vecPow3 a) (vecPow3 b))
      (triples4 t).1 (triples4 t).2.1 (triples4 t).2.2 ≠ 0) :
    ratioOrbitMk (ZMod 3) E ⟨α ^ a, ha⟩ ≠ ratioOrbitMk (ZMod 3) E ⟨α ^ b, hb⟩ := by
  intro heq; obtain ⟨t, ht⟩ := hdet
  have hnz : (triples4 t).1 ≠ 0 ∧ (triples4 t).2.1 ≠ 0 ∧ (triples4 t).2.2 ≠ 0 := by
    fin_cases t <;> decide
  have hcomp : ![(1 : E), α ^ a, α ^ b, α ^ a * α ^ b] = fun m ↦ vecToField3 E α
      (![one3, vecPow3 a, vecPow3 b, vecMul3 (vecPow3 a) (vecPow3 b)] m) := by
    ext m; fin_cases m
    · exact (vecToField3_one3 E α).symm
    · exact (vecToField3_vecPow3 E α hα _).symm
    · exact (vecToField3_vecPow3 E α hα _).symm
    · change α ^ a * α ^ b = vecToField3 E α (vecMul3 (vecPow3 a) (vecPow3 b))
      rw [vecToField3_vecMul3 E α hα, vecToField3_vecPow3 E α hα, vecToField3_vecPow3 E α hα]
  exact ((ratioOrbitMk_eq_iff_not_linearIndependent (ZMod 3) E _ _).mp heq) (hcomp ▸
    (vecToField3_linearIndependent_iff E α hfin hα _).mpr
      (linearIndependent_one_triple_of_det3_ne_zero hnz.1 hnz.2.1 hnz.2.2 ht))
/-- Non-base representative system $c_j = \alpha^{\mathrm{exps35}(j)}$ for $(q, n) = (3, 5)$. -/
def c35 (i : Fin 10) : NonBaseField (ZMod 3) E :=
  ⟨α ^ exps35 i, alpha_pow_notMem_of_vecPow3 E hfin α hα (exps35_nonBase i)⟩
/-- Underlying value of `c35` in $E$. -/
@[simp] theorem coe_c35 (i : Fin 10) : (c35 E hfin α hα i : E) = α ^ exps35 i := by rfl
include hfin hα in
/-- The 10 representatives `c35` map bijectively onto $\mathcal{C}$. -/
theorem c35_ratioOrbit_bijective :
    Function.Bijective (fun i : Fin 10 ↦ ratioOrbitMk (ZMod 3) E (c35 E hfin α hα i)) := by
  have : Finite (RatioOrbit (ZMod 3) E) := Finite.of_surjective _ (ratioOrbitMk_surjective _ _)
  let _ := Fintype.ofFinite (RatioOrbit (ZMod 3) E)
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i₁ i₂ heq ↦ ?_, by
    rw [Fintype.card_fin, Fintype.card_eq_nat_card, card_ratioOrbit_three_five E hfin]⟩
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · exact absurd heq (ratioOrbitMk_ne_of_triples4 E hfin α hα
      (of_checkDistinctDet3 exps35_distinct_check hlt))
  · rfl
  · exact absurd heq.symm (ratioOrbitMk_ne_of_triples4 E hfin α hα
      (of_checkDistinctDet3 exps35_distinct_check hgt))
/-- Explicit $\mathrm{PGL}_2(\mathbb{F}_3)$-equivalence $[\alpha^{81}] = [\alpha^{82}]$. -/
theorem ratioOrbitMk_pow_81_eq_82 :
    ratioOrbitMk (ZMod 3) E ⟨α ^ 81, alpha_pow_notMem_of_vecPow3 E hfin α hα (by decide)⟩ =
      ratioOrbitMk (ZMod 3) E ⟨α ^ 82, alpha_pow_notMem_of_vecPow3 E hfin α hα (by decide)⟩ := by
  let A : GL (Fin 2) (ZMod 3) := Matrix.GeneralLinearGroup.mkOfDetNeZero
    (Matrix.of ![![1, 2], ![1, 0]]) (by rw [Matrix.det_fin_two]; decide)
  rw [ratioOrbitMk_eq_iff]; refine ⟨Matrix.ProjGenLinGroup.mk A, ?_⟩
  ext; simp only [coe_pglMobius_mk, mobiusEval_def]
  have h163 : α ^ 163 = α ^ 81 + algebraMap (ZMod 3) E 2 := by
    have hvec : vecPow3 163 = vecPow3 81 + (2 : ZMod 3) • one3 := by decide
    rw [← vecToField3_vecPow3 E α hα 163, hvec, vecToField3_add, vecToField3_vecPow3 E α hα,
      vecToField3_smul, vecToField3_one3, Algebra.smul_def, mul_one]
  change (algebraMap (ZMod 3) E 1 * α ^ 81 + algebraMap (ZMod 3) E 2) /
      (algebraMap (ZMod 3) E 1 * α ^ 81 + algebraMap (ZMod 3) E 0) = α ^ 82
  simp only [map_one, one_mul, map_zero, add_zero]
  rw [div_eq_iff (pow_ne_zero 81 (alpha_ne_zero_threeFive E α hα)),
    show α ^ 82 * α ^ 81 = α ^ 163 by ring, h163]
/-- The two Frobenius orbits $\{1, 3, 9, 27, 81\}$ and $\{2, 6, 18, 54, 162\}$ of size $5$. -/
theorem frobeniusRatioOrbit_orbits_three_five :
    let e1 : Fin 5 → ℕ := ![1, 3, 9, 27, 81]; let e2 : Fin 5 → ℕ := ![2, 6, 18, 54, 162]
    let orb1 : Fin 5 → RatioOrbit (ZMod 3) E := fun k ↦ ratioOrbitMk (ZMod 3) E
      ⟨α ^ e1 k, alpha_pow_notMem_of_vecPow3 E hfin α hα (by fin_cases k <;> decide)⟩
    let orb2 : Fin 5 → RatioOrbit (ZMod 3) E := fun k ↦ ratioOrbitMk (ZMod 3) E
      ⟨α ^ e2 k, alpha_pow_notMem_of_vecPow3 E hfin α hα (by fin_cases k <;> decide)⟩
    (∀ k : Fin 5, frobeniusRatioOrbit (ZMod 3) E (orb1 k) =
        orb1 ⟨(k.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩) ∧
      (∀ k : Fin 5, frobeniusRatioOrbit (ZMod 3) E (orb2 k) =
        orb2 ⟨(k.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩) ∧
      Function.Injective orb1 ∧ Function.Injective orb2 ∧
      ∀ i j : Fin 5, orb1 i ≠ orb2 j := by
  intro e1 e2 orb1 orb2; have h242 : α ^ 242 = 1 := alpha_pow_242 E α hα
  have hinj := (c35_ratioOrbit_bijective E hfin α hα).injective
  have h1_idx : ∀ k : Fin 5,
      orb1 k = ratioOrbitMk (ZMod 3) E (c35 E hfin α hα (![0, 5, 6, 9, 2] k)) := fun k ↦ by
    fin_cases k <;> first | rfl |
      simpa [orb1, e1, c35, exps35] using ratioOrbitMk_pow_81_eq_82 E hfin α hα
  have h2_idx : ∀ k : Fin 5,
      orb2 k = ratioOrbitMk (ZMod 3) E (c35 E hfin α hα (![4, 8, 3, 1, 7] k)) :=
    fun k ↦ by fin_cases k <;> rfl
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun i₁ i₂ hi ↦ ?_, fun j₁ j₂ hj ↦ ?_, fun i j hij ↦ ?_⟩
  · simp only [orb1, frobeniusRatioOrbit_mk]; congr 1; ext
    simp only [coe_frobeniusNonBase, Nat.card_zmod, ← pow_mul]
    fin_cases k <;> first | rfl |
      (change α ^ (81 * 3) = α ^ 1; rw [show 81 * 3 = 242 + 1 by decide, pow_add, h242, one_mul])
  · simp only [orb2, frobeniusRatioOrbit_mk]; congr 1; ext
    simp only [coe_frobeniusNonBase, Nat.card_zmod, ← pow_mul]
    fin_cases k <;> first | rfl |
      (change α ^ (162 * 3) = α ^ 2
       rw [show 162 * 3 = 242 * 2 + 2 by decide, pow_add, pow_mul, h242, one_pow, one_mul])
  · rw [h1_idx i₁, h1_idx i₂] at hi; have := hinj hi; fin_cases i₁ <;> fin_cases i₂ <;> simp_all
  · rw [h2_idx j₁, h2_idx j₂] at hj; have := hinj hj; fin_cases j₁ <;> fin_cases j₂ <;> simp_all
  · rw [h1_idx i, h2_idx j] at hij; have := hinj hij; fin_cases i <;> fin_cases j <;> simp_all
/-- Product identity $\prod_{j = 0}^9 c_j = 2\alpha = -\alpha$ in $E^\times$. -/
theorem prodUnits_c35 : prodUnits (ZMod 3) E (c35 E hfin α hα) =
    baseUnitsHom (ZMod 3) E (Units.mk0 2 (by decide)) *
      Units.mk0 α (alpha_ne_zero_threeFive E α hα) := by
  apply Units.ext; rw [prodUnits_def, Units.val_mul, coe_baseUnitsHom_apply]
  change (Units.coeHom E) (∏ j : Fin 10, nonBaseFieldToUnit (ZMod 3) E (c35 E hfin α hα j)) = _
  rw [map_prod]; simp only [Units.coeHom_apply, coe_nonBaseFieldToUnit, coe_c35,
    Finset.prod_pow_eq_pow_sum]
  rw [show (∑ j : Fin 10, exps35 j) = 242 + (121 + 1) by decide, pow_add,
    alpha_pow_242 E α hα, one_mul, pow_add, pow_one, alpha_pow_121 E α hα]; rfl
/-- In $\Gamma = E^\times / \mathbb{F}_3^\times$, $\gamma(\prod c) = \gamma(\alpha)$ generates
$\Gamma$. -/
theorem zpowers_gammaMk_prodUnits_c35 :
    Subgroup.zpowers (gammaMk (ZMod 3) E (prodUnits (ZMod 3) E (c35 E hfin α hα))) = ⊤ := by
  rw [prodUnits_c35 E hfin α hα, map_mul,
    (gammaMk_eq_one_iff (ZMod 3) E).mpr ⟨2, by simp⟩, one_mul]
  exact zpowers_gammaMk_alpha E α hfin hα
/-- Strict periodicity identity $(\prod_{j = 0}^9 c_j)^{121} = 1$ in $E^\times$. -/
theorem prodUnits_c35_pow_121 : prodUnits (ZMod 3) E (c35 E hfin α hα) ^ 121 = 1 := by
  rw [prodUnits_c35 E hfin α hα, mul_pow, ← map_pow]
  have hu2 : (Units.mk0 (2 : ZMod 3) (by decide)) ^ 121 = Units.mk0 2 (by decide) := by
    ext; decide
  have huα : (Units.mk0 α (alpha_ne_zero_threeFive E α hα)) ^ 121 =
      baseUnitsHom (ZMod 3) E (Units.mk0 2 (by decide)) :=
    Units.ext (by rw [coe_baseUnitsHom_apply]; exact alpha_pow_121 E α hα)
  have hu4 : Units.mk0 (2 : ZMod 3) (by decide) * Units.mk0 2 (by decide) = 1 := by ext; decide
  rw [hu2, huα, ← map_mul, hu4, map_one]
/-- Strict $1210$-periodicity of the cyclic product sequence $\beta_i$ for `c35`. -/
theorem betaSeq_c35_periodic (i : ℕ) :
    betaSeq (ZMod 3) E (by decide : 0 < 10) (c35 E hfin α hα) (i + 1210) =
      betaSeq (ZMod 3) E (by decide : 0 < 10) (c35 E hfin α hα) i := by
  rw [Nat.add_comm, show (1210 : ℕ) = 121 * 10 by rfl, betaSeq_mul_r_add,
    prodUnits_c35_pow_121 E hfin α hα, one_mul]
/-- Primal universality: `cyclePlane` for `c35` is universal of period $1210$ on
$\mathrm{Gr}_{\mathbb{F}_3}(2, E)$. -/
theorem isUniversalCycle_c35_primal :
    IsUniversalCycle (ZMod 3) E 1210
      (cyclePlane (ZMod 3) E (by decide : 0 < 10) (c35 E hfin α hα)) := by
  have hodd : Odd (Module.finrank (ZMod 3) E) := by rw [hfin]; exact ⟨2, rfl⟩
  rw [← card_grassmannian_two_three_five E hfin]
  exact universalCycle_of_ratioCover (ZMod 3) E (by decide : 0 < 10) (c35 E hfin α hα) hodd
    (card_ratioOrbit_three_five E hfin).symm (c35_ratioOrbit_bijective E hfin α hα)
    (zpowers_gammaMk_prodUnits_c35 E hfin α hα)
/-- Canonical specialization on $(E_{3,5}, \alpha_{3,5})$: primal universal cycle on
$G_3(2, 5)$ of period $1210$. -/
theorem exampleThreeFive_primalUniversal :
    IsUniversalCycle (ZMod 3) E35 1210
      (cyclePlane (ZMod 3) E35 (by decide : 0 < 10) (c35 E35 finrank_E35 α35 α35_root)) :=
  isUniversalCycle_c35_primal E35 finrank_E35 α35 α35_root

end PrimalCycleThreeFive

section DualCycleThreeFive

private lemma exps35_triple_det2 :
    ∀ j : Fin 10, ∃ j₁ j₂ : Fin 5, j₁ ≠ 0 ∧ j₂ ≠ 0 ∧
      let u := vecPow3 (exps35 j)
      let v := vecMul3 u (vecPow3 (exps35 ⟨(j.1 + 1) % 10, Nat.mod_lt _ (by decide)⟩))
      u j₁ * v j₂ - u j₂ * v j₁ ≠ 0 := by decide
/-- Explicit trace-dual basis pairs $(a_j, b_j)$ for
$\mathrm{span}_{\mathbb{F}_3}\{1, c_j, c_j c_{j + 1}\}^\perp$. -/
def dualPairs35 : Fin 10 → ℕ × ℕ :=
  ![(1, 20), (6, 38), (41, 59), (7, 38), (1, 53), (6, 41), (9, 18), (6, 34), (1, 21), (6, 27)]
/-- Unfolding characterization of `dualPairs35`. -/
theorem dualPairs35_def : dualPairs35 = ![(1, 20), (6, 38), (41, 59), (7, 38), (1, 53),
    (6, 41), (9, 18), (6, 34), (1, 21), (6, 27)] := by rfl
/-- Dual projective-ratio exponents $(223, 210, 224, 211, 190, 207, 233, 214, 222, 221)$. -/
def dualExps35 : Fin 10 → ℕ := ![223, 210, 224, 211, 190, 207, 233, 214, 222, 221]
/-- Unfolding characterization of `dualExps35`. -/
theorem dualExps35_def :
    dualExps35 = ![223, 210, 224, 211, 190, 207, 233, 214, 222, 221] := by rfl
private lemma dualPairs35_det2 : ∀ j : Fin 10, ∃ k₁ k₂ : Fin 5,
    vecPow3 (dualPairs35 j).1 k₁ * vecPow3 (dualPairs35 j).2 k₂ -
      vecPow3 (dualPairs35 j).1 k₂ * vecPow3 (dualPairs35 j).2 k₁ ≠ 0 := by decide
private def checkDualTraceZero : Bool :=
  (List.finRange 10).all fun j ↦
    forceVec3 (vecPow3 (dualPairs35 j).1) fun u ↦ forceVec3 (vecPow3 (dualPairs35 j).2) fun v ↦
      forceVec3 (vecPow3 (exps35 j)) fun c0 ↦ forceVec3 (vecMul3 c0
        (vecPow3 (exps35 ⟨(j.1 + 1) % 10, Nat.mod_lt _ (by decide)⟩))) fun c01 ↦
        decide (vecTr3 u = 0 ∧ vecTr3 (vecMul3 c0 u) = 0 ∧ vecTr3 (vecMul3 c01 u) = 0 ∧
          vecTr3 v = 0 ∧ vecTr3 (vecMul3 c0 v) = 0 ∧ vecTr3 (vecMul3 c01 v) = 0)
private lemma dualPairs35_trace_zero_check : checkDualTraceZero = true := by decide
private lemma dualPairs35_ratio_exp :
    ∀ j : Fin 10, (dualPairs35 j).2 ≤ 242 + (dualPairs35 j).1 ∧
      242 + (dualPairs35 j).1 - (dualPairs35 j).2 = dualExps35 j := by decide
/-- Every dual ratio exponent yields a non-base element in $E \setminus \mathbb{F}_3$. -/
theorem dualExps35_nonBase :
    ∀ i : Fin 10, ∃ j : Fin 5, j ≠ 0 ∧ vecPow3 (dualExps35 i) j ≠ 0 := by decide
private lemma dualExps35_distinct_check : checkDistinctDet3 dualExps35 = true := by decide

variable (E : Type*) [Field E] [Algebra (ZMod 3) E] [Finite E]
  (hfin : Module.finrank (ZMod 3) E = 5) (α : E) (hα : 1 + 2 * α + α ^ 5 = 0)

include hfin hα in
/-- Each local triple $(1, c_j, c_j c_{j + 1})$ is $\mathbb{F}_3$-linearly independent in $E$. -/
theorem c35_triple_linearIndependent (j : Fin 10) :
    LinearIndependent (ZMod 3) ![(1 : E), (c35 E hfin α hα j).1,
      (c35 E hfin α hα j).1 * (c35 E hfin α hα (nextIdx (by decide : 0 < 10) j)).1] := by
  obtain ⟨j₁, j₂, hj₁, hj₂, hdet⟩ := exps35_triple_det2 j
  have hcomp : ![(1 : E), (c35 E hfin α hα j).1, (c35 E hfin α hα j).1 *
        (c35 E hfin α hα (nextIdx (by decide : 0 < 10) j)).1] =
      fun m ↦ vecToField3 E α (![one3, vecPow3 (exps35 j), vecMul3 (vecPow3 (exps35 j))
        (vecPow3 (exps35 ⟨(j.1 + 1) % 10, Nat.mod_lt _ (by decide)⟩))] m) := by
    ext m; fin_cases m
    · exact (vecToField3_one3 E α).symm
    · exact (vecToField3_vecPow3 E α hα _).symm
    · change (c35 E hfin α hα j).1 * (c35 E hfin α hα (nextIdx (by decide : 0 < 10) j)).1 =
        vecToField3 E α (vecMul3 (vecPow3 (exps35 j))
          (vecPow3 (exps35 ⟨(j.1 + 1) % 10, Nat.mod_lt _ (by decide)⟩)))
      simp only [coe_c35, nextIdx_def, vecToField3_vecMul3 E α hα, vecToField3_vecPow3 E α hα]
  exact hcomp ▸ (vecToField3_linearIndependent_iff E α hfin hα _).mpr
    (linearIndependent_one_pair_of_det2_ne_zero hj₁ hj₂ hdet)
include hfin hα in
private lemma pow_mem_traceOrthogonal_of_vecTr3 (j : Fin 10) (k : ℕ)
    (ht0 : vecTr3 (vecPow3 k) = 0) (ht1 : vecTr3 (vecMul3 (vecPow3 (exps35 j)) (vecPow3 k)) = 0)
    (ht2 : vecTr3 (vecMul3 (vecMul3 (vecPow3 (exps35 j))
      (vecPow3 (exps35 ⟨(j.1 + 1) % 10, Nat.mod_lt _ (by decide)⟩))) (vecPow3 k)) = 0) :
    α ^ k ∈ traceOrthogonal (ZMod 3) E (localTriplePlane (ZMod 3) E (by decide : 0 < 10)
      (c35 E hfin α hα) (c35_triple_linearIndependent E hfin α hα) j).submodule := by
  rw [submodule_localTriplePlane, mem_traceOrthogonal_span_iff]
  rintro w (rfl | rfl | rfl)
  · rw [one_mul, ← vecToField3_vecPow3 E α hα k, trace_vecToField3 E α hfin hα, ht0]
  · simp only [coe_c35]; rw [← vecToField3_vecPow3 E α hα (exps35 j),
      ← vecToField3_vecPow3 E α hα k, ← vecToField3_vecMul3 E α hα,
      trace_vecToField3 E α hfin hα, ht1]
  · simp only [coe_c35, nextIdx_def]; rw [← vecToField3_vecPow3 E α hα (exps35 j),
      ← vecToField3_vecPow3 E α hα (exps35 ⟨(j.1 + 1) % 10, Nat.mod_lt _ (by decide)⟩),
      ← vecToField3_vecMul3 E α hα, ← vecToField3_vecPow3 E α hα k,
      ← vecToField3_vecMul3 E α hα, trace_vecToField3 E α hfin hα, ht2]
include hfin hα in
/-- The trace-dual $2$-plane of `localTriplePlane` at $j$ has projective ratio class
$[\alpha^{\mathrm{dualExps35}(j)}]$. -/
theorem ratioProj_traceDual_localTriplePlane (j : Fin 10) :
    ratioProj (ZMod 3) E (traceDualThreeToTwo (ZMod 3) E hfin (localTriplePlane (ZMod 3) E
      (by decide : 0 < 10) (c35 E hfin α hα) (c35_triple_linearIndependent E hfin α hα) j)) =
      ratioOrbitMk (ZMod 3) E ⟨α ^ dualExps35 j,
        alpha_pow_notMem_of_vecPow3 E hfin α hα (dualExps35_nonBase j)⟩ := by
  let u : E := α ^ (dualPairs35 j).1; let v : E := α ^ (dualPairs35 j).2
  obtain ⟨k₁, k₂, hdet⟩ := dualPairs35_det2 j
  have hli_uv : LinearIndependent (ZMod 3) ![u, v] := by
    have hcomp : ![u, v] = fun m ↦ vecToField3 E α
        (![vecPow3 (dualPairs35 j).1, vecPow3 (dualPairs35 j).2] m) := by
      ext m; fin_cases m <;> exact (vecToField3_vecPow3 E α hα _).symm
    exact hcomp ▸ (vecToField3_linearIndependent_iff E α hfin hα _).mpr
      (linearIndependent_pair_of_det2_ne_zero hdet)
  have htr := dualPairs35_trace_zero_check
  simp only [checkDualTraceZero, List.all_eq_true, List.mem_finRange, forceVec3_eq,
    decide_eq_true_eq, true_implies] at htr
  obtain ⟨ht0, ht1, ht2, hv0, hv1, hv2⟩ := htr j
  have hplane : traceDualThreeToTwo (ZMod 3) E hfin (localTriplePlane (ZMod 3) E
      (by decide : 0 < 10) (c35 E hfin α hα) (c35_triple_linearIndependent E hfin α hα) j) =
      spanPairGrassmannian (ZMod 3) E hli_uv := Grassmannian.ext <| by
    rw [traceDualThreeToTwo_eq_spanPair (ZMod 3) E hfin _ hli_uv
        (pow_mem_traceOrthogonal_of_vecTr3 E hfin α hα j (dualPairs35 j).1 ht0 ht1 ht2)
        (pow_mem_traceOrthogonal_of_vecTr3 E hfin α hα j (dualPairs35 j).2 hv0 hv1 hv2),
      submodule_spanPairGrassmannian]
  rw [hplane, ratioProj_spanPairGrassmannian, pairRatioOrbit_def]; congr 1; ext
  obtain ⟨hle, heq⟩ := dualPairs35_ratio_exp j
  rw [div_eq_iff (pow_ne_zero _ (alpha_ne_zero_threeFive E α hα)), ← pow_add, ← heq,
    Nat.sub_add_cancel hle, pow_add, alpha_pow_242 E α hα, one_mul]
include hfin hα in
/-- Dual universality: `cycleThreePlane` for `c35` is universal of period $1210$ on
$\mathrm{Gr}_{\mathbb{F}_3}(3, E)$. -/
theorem isUniversalCycle_c35_dual :
    IsUniversalCycle (ZMod 3) E 1210 (cycleThreePlane (ZMod 3) E (by decide : 0 < 10)
      (c35 E hfin α hα) (c35_triple_linearIndependent E hfin α hα)) := by
  let P := localTriplePlane (ZMod 3) E (by decide : 0 < 10) (c35 E hfin α hα)
    (c35_triple_linearIndependent E hfin α hα)
  rw [← card_grassmannian_three_three_five E hfin,
    isUniversalCycle_cycleThreePlane_iff (ZMod 3) E hfin (by decide : 0 < 10)
      (c35 E hfin α hα) (card_ratioOrbit_three_five E hfin).symm
      (zpowers_gammaMk_prodUnits_c35 E hfin α hα) (c35_triple_linearIndependent E hfin α hα)]
  have hne : ∀ i₁ i₂ : Fin 10, i₁ < i₂ →
      ratioProj (ZMod 3) E (traceDualThreeToTwo (ZMod 3) E hfin (P i₁)) ≠
        ratioProj (ZMod 3) E (traceDualThreeToTwo (ZMod 3) E hfin (P i₂)) := fun i₁ i₂ hlt ↦ by
    dsimp only [P]
    rw [ratioProj_traceDual_localTriplePlane E hfin α hα i₁,
      ratioProj_traceDual_localTriplePlane E hfin α hα i₂]
    exact ratioOrbitMk_ne_of_triples4 E hfin α hα
      (of_checkDistinctDet3 dualExps35_distinct_check hlt)
  intro i₁ i₂ heq; rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · exact absurd heq (hne i₁ i₂ hlt)
  · rfl
  · exact absurd heq.symm (hne i₂ i₁ hgt)
/-- Canonical specialization on $(E_{3,5}, \alpha_{3,5})$: simultaneous universal cycle of
period $1210$ on both $G_3(2, 5)$ and $G_3(3, 5)$. -/
theorem exampleThreeFive_dualUniversal :
    IsUniversalCycle (ZMod 3) E35 1210
      (cyclePlane (ZMod 3) E35 (by decide : 0 < 10) (c35 E35 finrank_E35 α35 α35_root)) ∧
    IsUniversalCycle (ZMod 3) E35 1210
      (cycleThreePlane (ZMod 3) E35 (by decide : 0 < 10) (c35 E35 finrank_E35 α35 α35_root)
        (c35_triple_linearIndependent E35 finrank_E35 α35 α35_root)) :=
  ⟨exampleThreeFive_primalUniversal, isUniversalCycle_c35_dual E35 finrank_E35 α35 α35_root⟩

end DualCycleThreeFive

end Papers.arxiv_2510_13717
